# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mayer–Knill question on the transition in quantum process infidelity

## Original statement

    Let $H=\mathbb{C}^d$ with $d\ge 2$, and fix a finite indexed family $S=(\psi_k)_{k=1}^N$ of unit vectors spanning $H$. Assume that the graph on the indices with edges given by $\langle\psi_i,\psi_j\rangle\ne 0$ is connected. Write $P_k=\lvert\psi_k\rangle\langle\psi_k\rvert$ and
    $$
    \mathcal{A}_S=\{A\in\operatorname{End}_{\mathbb{C}}(H): (I-P_k)A\psi_k=0\text{ for every }k\}.
    $$
    Thus $\mathcal{A}_S$ consists of all complex linear operators preserving each tested line.
    
    For a completely positive trace-preserving map $\Phi$ on the matrices on $H$, set $F(\Phi)=\langle\Omega,\chi_\Phi\Omega\rangle$, where $\Omega=d^{-1/2}\sum_{j=1}^d e_j\otimes e_j$ and $\chi_\Phi=(\mathrm{id}\otimes\Phi)(\lvert\Omega\rangle\langle\Omega\rvert)$ is the normalized Choi matrix. When the same upper error bound $\epsilon$ applies to every input, define
    $$
    f_S(\epsilon)=1-\inf\{F(\Phi):\Phi\text{ is CPTP and }\langle\psi_k,\Phi(P_k)\psi_k\rangle\ge 1-\epsilon\text{ for every }k\}.
    $$
    Prove the following classification as $\epsilon\downarrow 0$.
    $$
    \begin{aligned}
    \mathcal{A}_S=\mathbb{C}I &\iff f_S(\epsilon)=\Theta(\epsilon),\\
    \mathcal{A}_S\ne\mathbb{C}I &\iff f_S(\epsilon)=\Theta(\sqrt{\epsilon}).
    \end{aligned}
    $$
    Here $f_S(\epsilon)=\Theta(g(\epsilon))$ means that there are $c,C,\delta>0$ such that $c\,g(\epsilon)\le f_S(\epsilon)\le C\,g(\epsilon)$ whenever $0<\epsilon<\delta$. The constants may depend on the fixed family $S$.

## Source or original work

    Karl Mayer and Emanuel Knill, Quantum Process Fidelity Bounds from Sets of Input States, arXiv:1805.04491v1 (2018). § VI, p. 4, the paragraph beginning “A few comments are in order” and continuing into the right column after Theorem 2. Restated in § IX, p. 7, as the question about the vanishing square-root term.

## Definitions and assumptions

    The dimension is finite with $d\ge 2$. The indexed inputs are unit vectors, span $\mathbb{C}^d$, and have connected nonorthogonality graph. Each survival infidelity is bounded above by the same $\epsilon$, and the worst process infidelity is taken over all CPTP maps with those bounds.
