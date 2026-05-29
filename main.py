import sys
import itertools
import re

from PySide6.QtWidgets import (QApplication, QMainWindow, QWidget, QVBoxLayout, 
                             QHBoxLayout, QLabel, QLineEdit, QPushButton, 
                             QTextEdit, QTableWidget, QTableWidgetItem, QMessageBox, 
                             QHeaderView, QAbstractItemView)
from PySide6.QtGui import QFont, QBrush, QColor, QAction, QIcon
from PySide6.QtCore import Qt

# 1. МАТЕМАТИЧЕСКИЙ ПАРСЕР (AST)


class LargeBooleanParser:
    def __init__(self, expr_str):
        self.expr = expr_str
        self.tokens = self._tokenize(expr_str)
        self.pos = 0

    def _tokenize(self, s):
        s = s.replace('<->', ' eq ').replace('=', ' eq ')
        s = s.replace('->', ' impl ')
        s = s.replace('⊕', ' xor ').replace('^', ' xor ')
        s = s.replace('¬', ' not ').replace('~', ' not ')
        s = s.replace('&', ' and ').replace('*', ' and ')
        s = s.replace('|', ' or ').replace('+', ' or ')
        
        token_specification = [
            ('OP',       r'eq|impl|xor|and|or|not'), 
            ('CONST',    r'\b[01]\b'),
            ('VAR',      r'[a-zA-Z_][a-zA-Z0-9_]*'),
            ('LPAREN',   r'\('),
            ('RPAREN',   r'\)'),
            ('SKIP',     r'[ \t\n\r]+'),
            ('MISMATCH', r'.'),
        ]
        tok_regex = '|'.join(f'(?P<{name}>{pattern})' for name, pattern in token_specification)
        tokens = []
        for mo in re.finditer(tok_regex, s, re.IGNORECASE):
            kind = mo.lastgroup
            value = mo.group()
            if kind == 'SKIP': continue
            elif kind == 'MISMATCH': raise ValueError(f"Неизвестный символ: {value}")
            else:
                if kind in ('OP', 'VAR'): value = value.lower()
                tokens.append((kind, value))
        return tokens

    def _match(self, kind, value=None):
        if self.pos < len(self.tokens):
            t_kind, t_val = self.tokens[self.pos]
            if t_kind == kind and (value is None or t_val == value):
                self.pos += 1
                return t_val
        return None

    def parse(self):
        if not self.tokens: raise ValueError("Выражение пустое")
        res = self._parse_eq()
        if self.pos < len(self.tokens): raise ValueError(f"Ошибка возле '{self.tokens[self.pos][1]}'")
        return res

    def _parse_eq(self):
        node = self._parse_impl()
        while self._match('OP', 'eq'):
            node = ('eq', node, self._parse_impl())
        return node

    def _parse_impl(self):
        node = self._parse_or_xor()
        while self._match('OP', 'impl'):
            node = ('impl', node, self._parse_or_xor())
        return node

    def _parse_or_xor(self):
        node = self._parse_and()
        while True:
            if self._match('OP', 'or'): node = ('or', node, self._parse_and())
            elif self._match('OP', 'xor'): node = ('xor', node, self._parse_and())
            else: break
        return node

    def _parse_and(self):
        node = self._parse_not()
        while self._match('OP', 'and'):
            node = ('and', node, self._parse_not())
        return node

    def _parse_not(self):
        if self._match('OP', 'not'):
            return ('not', self._parse_not())
        return self._parse_atom()

    def _parse_atom(self):
        if self._match('LPAREN'):
            node = self._parse_eq()
            if not self._match('RPAREN'): raise ValueError("Пропущена ')'")
            return node
        const_val = self._match('CONST')
        if const_val is not None: return ('const', int(const_val))
        var_name = self._match('VAR')
        if var_name: return ('var', var_name.upper())
        raise ValueError("Ожидалась переменная или скобка")

def evaluate_ast(node, env):
    kind = node[0]
    if kind == 'const': return bool(node[1])
    elif kind == 'var': return env[node[1]]
    elif kind == 'not': return not evaluate_ast(node[1], env)
    elif kind == 'and': return evaluate_ast(node[1], env) and evaluate_ast(node[2], env)
    elif kind == 'or': return evaluate_ast(node[1], env) or evaluate_ast(node[2], env)
    elif kind == 'xor': return evaluate_ast(node[1], env) != evaluate_ast(node[2], env)
    elif kind == 'impl': return (not evaluate_ast(node[1], env)) or evaluate_ast(node[2], env)
    elif kind == 'eq': return evaluate_ast(node[1], env) == evaluate_ast(node[2], env)
    return False

# ==========================================
# 2. МАТЕМАТИЧЕСКАЯ МИНИМИЗАЦИЯ ПО СЕТКЕ
# ==========================================

def get_variables(expr_str):
    parser = LargeBooleanParser(expr_str)
    vars_list = []
    for kind, val in parser.tokens:
        if kind == 'VAR':
            v_upper = val.upper()
            if v_upper not in vars_list: vars_list.append(v_upper)
    return sorted(vars_list) if vars_list else ['X']

def fast_zhegalkin(results):
    a = list(results)
    n = len(a)
    step = 1
    while step < n:
        for i in range(0, n, step * 2):
            for j in range(step): a[i + step + j] ^= a[i + j]
        step *= 2
    return a

def build_large_sdnf_sknf(variables, results):
    num_vars = len(variables)
    sdnf_terms, sknf_terms = [], []
    for m_idx, res in enumerate(results):
        if res == 1:
            term = [variables[i] if (m_idx >> (num_vars - 1 - i)) & 1 else f"¬{variables[i]}" for i in range(num_vars)]
            sdnf_terms.append(f"({' & '.join(term)})")
        else:
            term = [f"¬{variables[i]}" if (m_idx >> (num_vars - 1 - i)) & 1 else variables[i] for i in range(num_vars)]
            sknf_terms.append(f"({' | '.join(term)})")
    return (" | \n  ".join(sdnf_terms) if sdnf_terms else "0", 
            " & \n  ".join(sknf_terms) if sknf_terms else "1")

def minimize_via_grid(variables, results, target_val):
    """
    Минимизация по сетке Карно с корректной обработкой констант 0 и 1.
    """
    # --- ДОБАВЛЕНО: Жесткая проверка на тождественные константы ---
    if all(r == 0 for r in results):
        return "0"
    if all(r == 1 for r in results):
        return "1"
        
    num_vars = len(variables)
    gray_2, gray_1 = ["00", "01", "11", "10"], ["0", "1"]
    
    if num_vars == 2:
        rows, cols = gray_1, gray_1
    elif num_vars == 3:
        rows, cols = gray_1, gray_2
    elif num_vars == 4:
        rows, cols = gray_2, gray_2
    else:
        return "0" if target_val == 1 else "1"

    H, W = len(rows), len(cols)
    grid = [[0]*W for _ in range(H)]
    all_target_cells = set()

    for r in range(H):
        for c in range(W):
            full_bin = rows[r] + cols[c]
            idx = int(full_bin, 2)
            if results[idx] == target_val:
                grid[r][c] = 1
                all_target_cells.add((r, c))

    if not all_target_cells: 
        return "0" if target_val == 1 else "1"
    if len(all_target_cells) == H * W: 
        return "1" if target_val == 1 else "0"

    possible_blocks = []
    for bh in [4, 2, 1]:
        for bw in [4, 2, 1]:
            if bh <= H and bw <= W and (bh * bw) in [16, 8, 4, 2, 1]:
                possible_blocks.append((bh, bw))

    prime_implicants = []
    
    for bh, bw in possible_blocks:
        for r in range(H):
            for c in range(W):
                match = True
                block_cells = []
                for dh in range(bh):
                    for dw in range(bw):
                        nr = (r + dh) % H
                        nc = (c + dw) % W
                        block_cells.append((nr, nc))
                        if grid[nr][nc] != 1:
                            match = False
                            break
                    if not match: break
                
                if match:
                    mask = ['-'] * num_vars
                    for v_idx in range(num_vars):
                        values_in_block = set()
                        for br, bc in block_cells:
                            b_str = rows[br] + cols[bc]
                            values_in_block.add(b_str[v_idx])
                        if len(values_in_block) == 1:
                            mask[v_idx] = list(values_in_block)[0]
                    
                    mask_str = "".join(mask)
                    if mask_str not in [p[0] for p in prime_implicants]:
                        prime_implicants.append((mask_str, set(block_cells)))

    filtered_primes = []
    for mask, cells in prime_implicants:
        is_sub_block = False
        for other_mask, other_cells in prime_implicants:
            if mask != other_mask and cells.issubset(other_cells):
                is_sub_block = True
                break
        if not is_sub_block:
            filtered_primes.append((mask, cells))

    uncovered = set(all_target_cells)
    final_implicants = []
    
    filtered_primes.sort(key=lambda x: (len(x[1]), -x[0].count('-')), reverse=True)

    while uncovered:
        best_imp = None
        best_covers = set()
        for mask_str, cells in filtered_primes:
            covers = uncovered & cells
            if len(covers) > len(best_covers):
                best_covers = covers
                best_imp = mask_str
            elif len(covers) == len(best_covers) and len(best_covers) > 0:
                if best_imp and mask_str.count('-') > best_imp.count('-'):
                    best_imp = mask_str
                    best_covers = covers
                    
        if not best_imp: break
        final_implicants.append(best_imp)
        uncovered -= best_covers

    terms = []
    for mask in final_implicants:
        term = []
        for j, char in enumerate(mask):
            if target_val == 1:
                if char == '1': term.append(variables[j])
                elif char == '0': term.append(f"¬{variables[j]}")
            else:
                if char == '0': term.append(variables[j])
                elif char == '1': term.append(f"¬{variables[j]}")
        
        if term:
            glue = " & " if target_val == 1 else " | "
            terms.append(f"({glue.join(term)})")
            
    res_glue = " | " if target_val == 1 else " & "
    return res_glue.join(terms) if terms else ("0" if target_val == 1 else "1")

# ==========================================
# 3. ИНТЕРФЕЙС ПРИЛОЖЕНИЯ
# ==========================================

class BooleanCalculator(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle("Инженерный калькулятор булевых функций")
        self.resize(1250, 850)
        self.setWindowIcon(QIcon('icon.ico'))
        self._create_menu_bar()

        main_widget = QWidget()
        self.setCentralWidget(main_widget)
        main_layout = QHBoxLayout(main_widget)
        
        left_panel = QWidget()
        left_layout = QVBoxLayout(left_panel)
        left_layout.setContentsMargins(0, 0, 0, 0)
        
        input_layout = QHBoxLayout()
        self.input_expr = QLineEdit()
        self.input_expr.setPlaceholderText("Введите выражение...")
        self.input_expr.setFont(QFont("Consolas", 12))
        self.btn_calc = QPushButton("Рассчитать")
        self.btn_calc.clicked.connect(self.calculate)
        input_layout.addWidget(QLabel("Функция:"))
        input_layout.addWidget(self.input_expr)
        input_layout.addWidget(self.btn_calc)
        left_layout.addLayout(input_layout)
        
        self.result_output = QTextEdit()
        self.result_output.setReadOnly(True)
        self.result_output.setFont(QFont("Consolas", 10))
        left_layout.addWidget(QLabel("Аналитические формы и минимизация:"))
        left_layout.addWidget(self.result_output)
        
        karnaugh_container = QWidget()
        karnaugh_layout = QHBoxLayout(karnaugh_container)
        karnaugh_layout.setContentsMargins(0, 0, 0, 0)
        
        dnf_box = QVBoxLayout()
        self.karnaugh_dnf_output = QTextEdit()
        self.karnaugh_dnf_output.setReadOnly(True)
        self.karnaugh_dnf_output.setFont(QFont("Consolas", 11))
        dnf_box.addWidget(QLabel("Карта Карно для ДНФ (Группы [1]):"))
        dnf_box.addWidget(self.karnaugh_dnf_output)
        
        knf_box = QVBoxLayout()
        self.karnaugh_knf_output = QTextEdit()
        self.karnaugh_knf_output.setReadOnly(True)
        self.karnaugh_knf_output.setFont(QFont("Consolas", 11))
        knf_box.addWidget(QLabel("Карта Карно для СКНФ (Группы [0]):"))
        knf_box.addWidget(self.karnaugh_knf_output)
        
        karnaugh_layout.addLayout(dnf_box)
        karnaugh_layout.addLayout(knf_box)
        left_layout.addWidget(karnaugh_container)
        
        right_panel = QWidget()
        right_layout = QVBoxLayout(right_panel)
        right_layout.setContentsMargins(0, 0, 0, 0)
        self.truth_table = QTableWidget()
        self.truth_table.setEditTriggers(QAbstractItemView.NoEditTriggers)
        right_layout.addWidget(QLabel("Таблица истинности:"))
        right_layout.addWidget(self.truth_table)
        
        main_layout.addWidget(left_panel, stretch=6)
        main_layout.addWidget(right_panel, stretch=4)

    def calculate(self):
        expr_str = self.input_expr.text().strip()
        if not expr_str: return
            
        try:
            parser = LargeBooleanParser(expr_str)
            ast_root = parser.parse()
            variables = get_variables(expr_str)
            num_vars = len(variables)
            
            if num_vars > 10:
                QMessageBox.warning(self, "Предупреждение", "Максимум 10 переменных.")
                return
                
            combinations = list(itertools.product([0, 1], repeat=num_vars))
            results = [1 if evaluate_ast(ast_root, {v: k for v, k in zip(variables, combo)}) else 0 for combo in combinations]
                
            # Отрисовка таблицы истинности
            if num_vars <= 6:
                self.truth_table.setVisible(True)
                self.truth_table.clear()
                self.truth_table.setColumnCount(num_vars + 1)
                self.truth_table.setRowCount(len(combinations))
                self.truth_table.setHorizontalHeaderLabels(variables + ["F"])
                self.truth_table.horizontalHeader().setSectionResizeMode(QHeaderView.Stretch)
                
                for row_idx, (combo, res) in enumerate(zip(combinations, results)):
                    for col_idx, val in enumerate(combo):
                        item = QTableWidgetItem(str(val))
                        item.setTextAlignment(Qt.AlignCenter)
                        self.truth_table.setItem(row_idx, col_idx, item)
                    
                    res_item = QTableWidgetItem(str(res))
                    res_item.setTextAlignment(Qt.AlignCenter)
                    res_item.setFont(QFont("Arial", 10, QFont.Bold))
                    res_item.setForeground(QBrush(QColor("#000000")))
                    if res == 1:
                        res_item.setBackground(QBrush(QColor("#e2f0d9")))
                    else:
                        res_item.setBackground(QBrush(QColor("#fce4d6")))
                    self.truth_table.setItem(row_idx, num_vars, res_item)
            else:
                self.truth_table.clear()

            # Получение аналитических форм
            sdnf_str, sknf_str = build_large_sdnf_sknf(variables, results)
            zhegalkin_coefs = fast_zhegalkin(results)
            
            zhegalkin_terms = ["1"] if zhegalkin_coefs[0] == 1 else []
            for m_idx, coef in enumerate(zhegalkin_coefs):
                if m_idx == 0 or coef == 0: continue
                zhegalkin_terms.append("".join([variables[i] for i in range(num_vars) if (m_idx >> (num_vars - 1 - i)) & 1]))
            zhegalkin_str = " ⊕ ".join(zhegalkin_terms) if zhegalkin_terms else "0"
            
            mdnf = minimize_via_grid(variables, results, target_val=1)
            mknf = minimize_via_grid(variables, results, target_val=0)
            
            # === НОВАЯ ЛОГИКА ФОРМИРОВАНИЯ ВЫВОДА ===
            text_res = f"ПЕРЕМЕННЫЕ: {', '.join(variables)}\n\n"
            
            is_all_ones = all(r == 1 for r in results)
            is_all_zeros = all(r == 0 for r in results)
            
            if is_all_ones:
                text_res += "ОПИСАНИЕ:\n  Функция является тождественно истинной (всегда 1).\n\n"
                text_res += f"СДНФ:\n  {sdnf_str}\n\n"
                text_res += f"ПОЛИНОМ ЖЕГАЛКИНА:\n  {zhegalkin_str}\n\n"
            elif is_all_zeros:
                text_res += "ОПИСАНИЕ:\n  Функция является тождественно ложной (всегда 0).\n\n"
                text_res += f"СКНФ:\n  {sknf_str}\n\n"
                text_res += f"ПОЛИНОМ ЖЕГАЛКИНА:\n  {zhegalkin_str}\n\n"
            else:
                # Значения функции 1
                text_res += "=== ЗНАЧЕНИЯ ФУНКЦИИ 1 ===\n"
                text_res += f"СДНФ:\n  {sdnf_str}\n\n"
                if num_vars <= 5:
                    text_res += f"МИНИМИЗИРОВАННАЯ ДНФ:\n  {mdnf}\n\n"
                text_res += f"ПОЛИНОМ ЖЕГАЛКИНА:\n  {zhegalkin_str}\n\n"
                
                # Значения функции 0
                text_res += "=== ЗНАЧЕНИЯ ФУНКЦИИ 0 ===\n"
                text_res += f"СКНФ:\n  {sknf_str}\n\n"
                if num_vars <= 5:
                    text_res += f"МИНИМИЗИРОВАННАЯ КНФ:\n  {mknf}\n\n"
                text_res += f"ПОЛИНОМ ЖЕГАЛКИНА:\n  {zhegalkin_str}\n\n"
            
            self.result_output.setText(text_res)
            
            # Отрисовка карт Карно
            if is_all_ones:
                self.karnaugh_dnf_output.setText(self.get_txt_karnaugh(variables, results, target_val=1))
                self.karnaugh_knf_output.setText("Не строится: функция тождественно истинна (нет нулей).")
            elif is_all_zeros:
                self.karnaugh_dnf_output.setText("Не строится: функция тождественно ложна (нет единиц).")
                self.karnaugh_knf_output.setText(self.get_txt_karnaugh(variables, results, target_val=0))
            else:
                self.karnaugh_dnf_output.setText(self.get_txt_karnaugh(variables, results, target_val=1))
                self.karnaugh_knf_output.setText(self.get_txt_karnaugh(variables, results, target_val=0))
            
        except Exception as e:
            QMessageBox.critical(self, "Ошибка", str(e))

    def get_txt_karnaugh(self, variables, results, target_val):
        num_vars = len(variables)
        if num_vars < 2 or num_vars > 4:
            return f"Карта недоступна для N={num_vars}."
            
        gray_2, gray_1 = ["00", "01", "11", "10"], ["0", "1"]
        
        def format_txt_cell(full_bin, val):
            if val == target_val:
                return f"[{val}]"
            return f" {val} "

        map_str = ""
        if num_vars == 2:
            map_str += f"      {variables[1]}=0  {variables[1]}=1\n"
            for r in gray_1:
                map_str += f"{variables[0]}={r} | "
                for c in gray_1:
                    fb = r + c
                    map_str += format_txt_cell(fb, results[int(fb, 2)]) + " "
                map_str += "\n"
        elif num_vars == 3:
            map_str += f"      {variables[1]}{variables[2]} ->\n      00   01   11   10\n---------------------\n"
            for r in gray_1:
                map_str += f"{variables[0]}={r} |"
                for c in gray_2:
                    fb = r + c
                    map_str += format_txt_cell(fb, results[int(fb, 2)]) + " "
                map_str += "\n"
        elif num_vars == 4:
            map_str += f"          {variables[2]}{variables[3]} ->\n          00   01   11   10\n-------------------------\n"
            for r in gray_2:
                map_str += f" {variables[0]}{variables[1]}={r} |"
                for c in gray_2:
                    fb = r + c
                    map_str += format_txt_cell(fb, results[int(fb, 2)]) + " "
                map_str += "\n"
        return map_str
    
    # ==========================================
    # ВЕРХНЕЕ МЕНЮ И ДОПОЛНИТЕЛЬНЫЕ ФУНКЦИИ
    # ==========================================

    def _create_menu_bar(self):
        menubar = self.menuBar()
        
        # --- Меню "Файл" ---
        file_menu = menubar.addMenu("Файл")
        
        exit_action = QAction("Выход", self)
        exit_action.setShortcut("Ctrl+Q")
        exit_action.triggered.connect(self.close)
        file_menu.addAction(exit_action)
        
        # --- Меню "Действия" ---
        action_menu = menubar.addMenu("Действия")
        
        calc_action = QAction("Рассчитать", self)
        calc_action.setShortcut("Return") # Enter тоже будет запускать расчет
        calc_action.triggered.connect(self.calculate)
        action_menu.addAction(calc_action)
        
        clear_action = QAction("Очистить всё", self)
        clear_action.setShortcut("Ctrl+Del")
        clear_action.triggered.connect(self.clear_all)
        action_menu.addAction(clear_action)
        
        # --- Меню "Справка" ---
        help_menu = menubar.addMenu("Справка")
        
        syntax_action = QAction("Синтаксис ввода", self)
        syntax_action.triggered.connect(self.show_syntax)
        help_menu.addAction(syntax_action)
        
        about_action = QAction("О программе", self)
        about_action.setShortcut("F1")
        about_action.triggered.connect(self.show_about)
        help_menu.addAction(about_action)

    def clear_all(self):
        """Очищает все поля ввода и вывода."""
        self.input_expr.clear()
        self.result_output.clear()
        self.karnaugh_dnf_output.clear()
        self.karnaugh_knf_output.clear()
        self.truth_table.clear()
        self.truth_table.setRowCount(0)
        self.truth_table.setColumnCount(0)

    def show_syntax(self):
        """Показывает справку по синтаксису."""
        QMessageBox.information(self, "Синтаксис ввода",
            "Поддерживаемые логические операции:\n\n"
            "• И (AND):  &  или  *\n"
            "• ИЛИ (OR):  |  или  +\n"
            "• ИСКЛ. ИЛИ (XOR):  ⊕  или  ^\n"
            "• ОТРИЦАНИЕ (NOT):  ¬  или  ~\n"
            "• ИМПЛИКАЦИЯ:  ->\n"
            "• ЭКВИВАЛЕНТНОСТЬ:  <->  или  =\n\n"
            "Приоритет операций можно регулировать скобками ( ).")

    def show_about(self):
        """Показывает информацию о программе."""
        QMessageBox.about(self, "О программе",
            "<b>Инженерный калькулятор булевых функций</b><br><br>"
            "<b>Версия:</b> 1.2<br><br>"
            "Программа предназначена для анализа логических выражений: "
            "построения таблиц истинности, карт Карно, вычисления СДНФ, СКНФ, "
            "полинома Жегалкина и минимизации логических функций.<br><br>"
            "<b>Используемые технологии:</b><br>"
            "• Язык программирования: Python<br>"
            "• Графический интерфейс: PySide6 (Qt for Python)<br>"
            "• Модули и алгоритмы: Системный парсинг (AST-дерево), itertools, регулярные выражения (re), алгоритм быстрого преобразования Жегалкина<br><br>"
            "<b>Разработчики:</b> Росляков Максим Александрович, Романов Даниил Витальевич<br>"
            "<b>Руководитель:</b> Шнякина Елена Александровна<br><br>"
            "<i>Поддерживает до 10 переменных для аналитики и до 6 для таблиц истинности.</i>")

if __name__ == "__main__":
    app = QApplication(sys.argv)
    calc = BooleanCalculator()
    calc.show()
    sys.exit(app.exec())