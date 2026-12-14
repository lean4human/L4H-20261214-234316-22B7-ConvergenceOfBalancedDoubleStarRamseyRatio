# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Convergence of the three-color balanced double-star Ramsey ratio

## Original statement

    Prove that the ratio $R(a)/a$ converges in $\mathbb R$ as the positive integer $a$ tends to infinity. Show that its limit lies in $[2,3]$ and is given by
    $$
    \lim_{a\to\infty}\frac{R(a)}{a}
    =\sup_{m\in\mathbb N,\ m\ge 2}\frac{R(m-1)-1}{m}.
    $$
    The subtractions in the numerator are taken in $\mathbb N$ before coercion to $\mathbb R$. Determining the exact value of the limit remains a separate open question.

## Source or original work

    Amir Khamseh and Mohammad Hassan Safareh, December 2026 preprint, version one, Section Nine, Problem Nine dot Two, first sentence on page eight. This entry answers the existence part of the first question and includes the Trureturing team's characterization of the limit as the supremum of the shifted ratios. Determining the exact value remains a separate open question.

## Definitions and assumptions

    For each positive integer $a$, the balanced double star $D(a,a)$ consists of two adjacent centers with $a$ pendant leaves at each center. Let $R(a)=R^3_2(D(a,a))$ be the least $n$ such that every edge coloring of the complete graph $K_n$ with three available colors contains a copy of $D(a,a)$ whose edges omit a common color. A coloring may leave colors unused. The copy is an ordinary subgraph, so additional edges between its vertices are allowed.
