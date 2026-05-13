import { Token } from './types'; 

function tokenizer(expr : string) {
    let tokens: string[] = [];
    for (let i = 0; i < expr.length; i++) {
        tokens.push(expr[i]);
    }
    return tokens;
}