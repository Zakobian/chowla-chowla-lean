# Unconditional Joint Differential-Algebraic Independence of Higher-Power Lacunary Series (`chowla-chowla-lean`)

> **[Paper PDF](paper/chowla_chowla_unconditional.pdf)** · **[AMS-LaTeX Source](paper/chowla_chowla_unconditional.tex)** · **[Markdown Manuscript](PAPER_01_CHOWLA_CHOWLA_UNCONDITIONAL.md)** · **Lean `4.36.0` / Mathlib `v4.36.0`** (`fc4f59e`)

## Problem and Main Theorem

For $d = 1$, $H_1(q) = \sum_{n=1}^{\infty} q^n = \frac{q}{1 - q}$ is rational; for $d = 2$, $H_2(q) = \sum_{n=1}^{\infty} q^{n^2} = \frac{1}{2}(\theta_3(q) - 1)$ satisfies Jacobi's third-order algebraic differential equation. In 1984, Paromita Chowla and Sarvadaman Chowla (*Hardy–Ramanujan J.* **7**, 13–16) conjectured that for every integer $d \ge 3$,
$$H_d(q) := \sum_{n=1}^{\infty} q^{n^d} \qquad (|q| < 1)$$
satisfies no nontrivial algebraic differential equation over $\mathbb{C}(q)$.

**Main Theorem (Unconditional):** Letting $\theta = q\,\frac{d}{dq}$ denote the Euler derivation, we formalize unconditionally in Lean `4.36.0` that the entire two-parameter family of Euler $\theta$-jets
$$\{\theta^j H_d(q) : d \ge 3,\; j \ge 0\}$$
is **jointly algebraically independent over $\mathbb{C}(q)$** in the ring of complex function germs as $q \to 1^-$ along $(0, 1)$ (`AlgebraicIndependent (RatFunc ℂ)` in `GermOneMinus`), and equivalently that for every nonzero multivariate polynomial $P \in \mathbb{C}[q][Y_{d,j} : d \ge 3, j \ge 0]$ there exists a real point $t \in (0, 1)$ at which $P(t; \{(\theta^j H_d)(t)\}) \neq 0$. By two standard paper-level equivalences proved in Section 1.1 of the manuscript (not formalized in Lean) — the identity theorem on the connected open unit disk $\mathbb{D}$, and the invertible lower-triangular Stirling-number change of basis between Euler $\theta$-jets and ordinary derivatives $d^k/dq^k$ over $\mathbb{C}(q)$ — it follows that the family is jointly algebraically independent as holomorphic functions on $\mathbb{D}$ and that $H_d(q)$ is differentially transcendental over $\mathbb{C}(q)$ for every integer $d \ge 3$.

## Prior Work and Scope

- The cubic case $d = 3$ (highlighted as an explicit open problem by Lipshitz–Rubel, 1986) was previously proved and formalized in Lean `4.36.0` by **J. Helminen** ([`jounih/pak-cubic-theta`](https://github.com/jounih/pak-cubic-theta), November 24, 2026, DOI `10.5281/zenodo.24988113`).
- The quartic case $d = 4$ was previously proved by **I. Pak** (*Differential Transcendence of Cubic and Quartic Polynomial Series*, HexagonMath preprint `2611.01088v2`, November 26, 2026, crediting $d = 3$ and its Lean formalization to Helminen).
- Our Stage 1 prime-marking and minimal-degree elimination closely follow Helminen's method, while our proof is completely self-contained and does not depend on any result from either work.
- **What is new:** To our knowledge, the cases $d \ge 5$, joint differential-algebraic independence across all $d \ge 3$, and a single uniform proof and Lean `4.36.0` formalization covering all $d \ge 3$ are new.

## Building and Checking Axioms

Prerequisites: [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`; Mathlib `v4.36.0` commit `fc4f59e` is pinned in `lake-manifest.json`).

```bash
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Expected output of `lake env lean CheckAxioms.lean` (every flagship theorem depends strictly on Lean's three standard foundational axioms, with zero custom axioms and zero `sorry`s):

```text
'ChowlaChowla.chowla_chowla_joint_algebraicIndependent_ratFunc' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChowlaChowla.chowla_chowla_joint_poly_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChowlaChowla.chowla_chowla_single_degree_algebraicIndependent_ratFunc' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChowlaChowla.chowla_chowla_single_degree_poly_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChowlaChowla.chowla_chowla_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChowlaChowla.chowla_chowla_quartic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

*Note for external restatements:* To restate the `RatFunc ℂ` germ-form theorems in a separate Lean file, activate the local algebra instance with `attribute [local instance] ChowlaChowla.instAlgebraRatFuncGermOneMinus` (as in `src/ChowlaChowlaUnconditional.lean`); the pointwise theorems `chowla_chowla_joint_poly_ne_zero` and `chowla_chowla_single_degree_poly_ne_zero` require no custom instances.

To recompile the AMS-LaTeX manuscript from source:

```bash
pdflatex paper/chowla_chowla_unconditional.tex
pdflatex paper/chowla_chowla_unconditional.tex
```

## AI Disclosure and License

- **AI Disclosure:** The mathematical proofs, Lean `4.36.0` formalization, and manuscript drafts in this work were generated and audited using a mixture of Gemini, OpenAI, and Anthropic AI agents directed by the author. The entire proof has been independently machine-checked in Lean `4.36.0` (Mathlib `v4.36.0`) with zero `sorry`s and relying solely on `[propext, Classical.choice, Quot.sound]`.
- **License:** Original Lean `4.36.0` code is licensed under the MIT License ([`LICENSE`](LICENSE)). The manuscript (`paper/chowla_chowla_unconditional.tex`, `paper/chowla_chowla_unconditional.pdf`, `PAPER_01_CHOWLA_CHOWLA_UNCONDITIONAL.md`) is shared under the Creative Commons Attribution 4.0 International License ([CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/)).
- **Author:** Zakhar Shumaylov (`zs334@cam.ac.uk`, ORCID `0000-0001-7087-4393`), Department of Applied Mathematics and Theoretical Physics & Jesus College, University of Cambridge.
