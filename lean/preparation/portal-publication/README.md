# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Liu–Takagi–Lloyd conjecture on the monotonicity of diagonal discord under local qubit channels

## Original statement

    For every finite-dimensional bipartite density operator $\rho_{AB}$ and every discord-nongenerating channel $\Phi$ on the qubit $A$, let $\rho'_{AB}=(\Phi\otimes\operatorname{id}_B)(\rho_{AB})$. Under the input marginal assumption below, the conjecture asserts that
    $$
    \overline D_A(\rho'_{AB})\leq \overline D_A(\rho_{AB}).
    $$
    
    For a bipartite state $\sigma_{AB}$, put $\sigma_A=\operatorname{Tr}_B\sigma_{AB}$. For each orthonormal eigenbasis of $\sigma_A$, let $P_0,P_1$ be the rank-one orthogonal projectors onto its basis vectors. Define
    $$
    \pi_{(P_0,P_1)}(\sigma_{AB})=\sum_{i=0}^{1}(P_i\otimes I_B)\sigma_{AB}(P_i\otimes I_B),
    \qquad
    \overline D_A(\sigma_{AB})=\min_{(P_0,P_1)} S\bigl(\pi_{(P_0,P_1)}(\sigma_{AB})\bigr)-S(\sigma_{AB}).
    $$
    The minimum ranges over the projectors of all orthonormal eigenbases of the marginal of the state being evaluated. This applies also when the output marginal is degenerate. The von Neumann entropy is $S(\tau)=-\sum_j\lambda_j(\tau)\log\lambda_j(\tau)$, with eigenvalues counted with multiplicity and $0\log 0=0$.

## Source or original work

    Zi-Wen Liu, Ryuji Takagi and Seth Lloyd, Diagonal quantum discord, 2019. Conjecture One appears on page six in the qubit case of part two of Section Three, subsection B. Section Two, page two, defines diagonal discord in Equation Two. Part one of Section Three, subsection B, page four, gives the input marginal convention and the channel class.

## Definitions and assumptions

    The measured system $A$ has Hilbert space $\mathbb C^2$. The unmeasured system $B$ has any positive finite dimension. The input $\rho_{AB}$ is positive semidefinite with trace one and its marginal $\rho_A=\operatorname{Tr}_B\rho_{AB}$ has two distinct eigenvalues.
    
    The map $\Phi$ is a complex-linear, completely positive, trace-preserving map on the two-by-two matrices. It preserves commutativity of states. For every pair of qubit density operators $X,Y$, the equality $XY=YX$ implies $\Phi(X)\Phi(Y)=\Phi(Y)\Phi(X)$. The paper identifies this property of local channels with being discord-nongenerating.
