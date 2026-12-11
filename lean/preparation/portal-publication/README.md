# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Brown and Mol’s Conjecture on the Modulus of Subtree Roots

## Original statement

    Let $T$ be a finite tree of order $n\ge 2$. For $1\le k\le n$, let $s_k(T)$ count the connected induced subgraphs of $T$ on $k$ vertices. Its subtree polynomial is
    $$\Phi_T(x)=\sum_{k=1}^{n}s_k(T)x^k.$$
    Brown and Mol’s conjecture asserts that for every such $T$ and every $z\in\mathbb{C}$ with $\Phi_T(z)=0$,
    $$|z|\le 1+\sqrt[n-1]{n-1}.$$

## Source or original work

    Jason I. Brown and Lucas Mol, On the roots of the subtree polynomial, first arXiv version, 2018. Section Four, page thirteen, Conjecture Four dot One. The definition is in Section One, page one.

## Definitions and assumptions

    The tree is a finite undirected simple graph. Its order $n$ is the number of vertices. Every complex root is included, including $z=0$.
