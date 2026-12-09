# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Agyingi–Gaba Problem 8.5 on complete lattices realized as specialization orders

## Original statement

    Which complete lattices occur, up to lattice isomorphism, as the specialization order of a bounded $q$-hyperconvex $T_0$-quasi-metric space?
    
    Prove the following characterization. A complete lattice $L$ occurs exactly when there are maps $F_r:L\to L$ for every $r\ge 0$ and a finite $D\ge 0$ with all of these properties.
    
    1. $F_0(x)=x$ and $F_D(x)=\bot$ for all $x\in L$.
    2. $F_{r+s}(x)=F_r(F_s(x))$ for all $r,s\ge 0$ and $x\in L$.
    3. Every $F_r$ is a left adjoint for the lattice order. In other words, there is a map $G_r:L\to L$ with $F_r(x)\le y$ if and only if $x\le G_r(y)$ for all $x,y\in L$. Equivalently, $F_r$ preserves arbitrary joins.
    4. $F_r(x)=\bigvee_{t>r}F_t(x)$ for all $r\ge 0$ and $x\in L$.

## Source or original work

    Collins Amburo Agyingi and Yaé Ulrich Gaba, Smyth completeness and nonexpansive iteration in q-hyperconvex T₀-quasi-metric spaces, arXiv:2611.32417v2 (30 November 2026). §8, Problem 8.5, printed and PDF p. 18. Definitions of the distance, order and ball intersection are in §2.

## Definitions and assumptions

    A $T_0$-quasi-metric has finite nonnegative real values, vanishes on the diagonal, obeys the directed triangle inequality, and separates points when both directed distances vanish. Boundedness is a finite uniform bound on the distances. Its specialization order is $x\le_d y$ if and only if $d(x,y)=0$. In the $q$-hyperconvexity condition, every family $(x_i,r_i,s_i)$ with nonnegative real radii and $d(x_i,x_j)\le r_i+s_j$ for all ordered pairs has a point $z$ with $d(x_i,z)\le r_i$ and $d(z,x_i)\le s_i$ for every $i$. Arbitrary families and joins include the empty cases.
