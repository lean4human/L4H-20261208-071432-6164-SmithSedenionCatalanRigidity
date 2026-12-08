# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Universal Rigidity for Catalan-Averaged Products in the Real Sedenions (Smith 7.3)

## Original statement

    Does the Universal Rigidity Theorem extend to the real sedenions $\mathbb S$? For every integer $N\geq 1$ and every ordered tuple $x_1,\ldots,x_N\in\mathbb S\setminus\{0\}$, is the following equivalence valid?
    
    $$
    \|\mathcal A_N(x_1,\ldots,x_N)\|_2=\prod_{i=1}^N\|x_i\|_2
    \quad\Longleftrightarrow\quad
    \bigl[\forall\,u,v,w\in G_{\mathbb R}(x_1,\ldots,x_N),\ (uv)w=u(vw)\bigr].
    $$

## Source or original work

    Terence R. Smith asks in Open Problem 7.3 whether the Universal Rigidity Theorem fails in the real sedenions. The criterion being extended is the equivalence in Theorem 4.2, with the uniform average of Definition 2.1. [Open Problem 7.3](https://arxiv.org/html/2611.38059v1#S7.Thmtheorem3)

## Definitions and assumptions

    Use the real Cayley–Dickson algebra $\mathbb S=\mathbb O\oplus\mathbb O$. In the orthonormal octonion basis $e_0=1,e_1,\ldots,e_7$, each imaginary basis element squares to $-1$. For the oriented Fano lines $(1,2,4),(2,3,5),(3,4,6),(4,5,7),(5,6,1),(6,7,2),(7,1,3)$ and their cyclic rotations, $e_i e_j=e_k$ for the indicated triple $(i,j,k)$. Reversing the factors changes the sign. Extend these rules by real bilinearity. Conjugation fixes $e_0$ and sends $e_j$ to $-e_j$ for $j\geq 1$. The sedenion product is
    
    $$
    (a,b)(c,d)=(ac-\bar d\,b,\ da+b\bar c).
    $$
    
    Use the Euclidean norm of the sixteen real coordinates.
    
    $$
    \|(a,b)\|_2=\left(\sum_{j=0}^7 a_j^2+\sum_{j=0}^7 b_j^2\right)^{1/2}.
    $$
    
    Write $\mathcal B_N$ for the rooted, ordered full binary trees with $N$ leaves. Its size is the Catalan number $C_{N-1}=\frac{1}{N}\binom{2N-2}{N-1}$. Place the factors at the leaves from left to right. Define $\operatorname{prod}_T$ by multiplying the values of the left and right subtrees in that order at every internal node. The uniform average is
    
    $$
    \mathcal A_N(x_1,\ldots,x_N)=\frac{1}{C_{N-1}}
      \sum_{T\in\mathcal B_N}\operatorname{prod}_T(x_1,\ldots,x_N).
    $$
    
    Here $G_{\mathbb R}(x_1,\ldots,x_N)$ is the smallest real linear subspace of $\mathbb S$ that contains $(e_0,0)$ and all the factors and is closed under the sedenion product above.
