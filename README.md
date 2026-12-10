# Exact Barrier Reserve and Availability Premium under Cooldown-Constrained Bit Loss

Formalized in Lean 4 (`leanprover/lean4:v4.36.0`) by **Vladimir Kulanov**.

## Statement
\text{Let } S=((a_1,b_1),\ldots,(a_n,b_n))\in(\mathbb Z^2)^n\text{ be a schedule of net bit debits. At step }i\text{ choose }d_i=a_i\text{ (ordinary) or }d_i=b_i\text{ (burst).}\quad\text{A burst requires availability and makes the next step unavailable; an ordinary step restores availability. Let }r\in\{0,1\}\text{ be initial availability. Define }R_0([])=R_1([])=0\text{ and, for }S=(a,b)::T,\quad R_0(S)=\max(0,a+R_1(T)),\qquad R_1(S)=\max(R_0(S),b+R_0(T)).\quad\text{Then, for every }x\in\mathbb Z,\qquad \left[\forall\text{ admissible choices from }r,\ \forall k\in\{0,\ldots,n\},\ x-\sum_{i=1}^{k}d_i\ge0\right]\iff R_r(S)\le x.\qquad\text{Moreover, for }S=(a,b)::T,\qquad 0\le R_1(S)-R_0(S)\le\max(0,b-a).

## Verify
```bash
lake build
```
