# Unconditional Joint Differential-Algebraic Independence of Higher-Power Lacunary Series (`chowla-chowla-lean`)

> **[Paper PDF](paper/chowla_chowla_unconditional.pdf)** · **[AMS-LaTeX Source](paper/chowla_chowla_unconditional.tex)** · **[Markdown Manuscript](PAPER_01_CHOWLA_CHOWLA_UNCONDITIONAL.md)** · **Lean `4.36.0` / Mathlib `v4.36.0`** (`fc4f59e`)

## Problem and Main Theorem

For $d = 1$, $H_1(q) = \sum_{n=1}^{\infty} q^n = \frac{q}{1 - q}$ is rational; for $d = 2$, $H_2(q) = \sum_{n=1}^{\infty} q^{n^2} = \frac{1}{2}(\theta_3(q) - 1)$ satisfies Jacobi's third-order algebraic differential equation. In 1984, Paromita Chowla and Sarvadaman Chowla (*Hardy–Ramanujan J.* **7**, 13–16) conjectured that for every integer $d \ge 3$,
$$H_d(q) := \sum_{n=1}^{\infty} q^{n^d} \qquad (|q| < 1)$$
satisfies no nontrivial algebraic differential equation over $\mathbb{C}(q)$.

**Main Theorem (Unconditional):** Letting $\theta = q\,\frac{d}{dq}$ denote the Euler derivation, we formalize unconditionally in Lean `4.36.0` that the entire two-parameter family of Euler $\theta$-jets
$$\{\theta^j H_d(q) : d \ge 3,\; j \ge 0\}$$
is **jointly algebraically independent over $\mathbb{C}(q)$** in the ring of complex function germs as $q \to 1^-$ along $(0, 1)$ (`AlgebraicIndependent (RatFunc ℂ)` in `GermOneMinus`), and equivalently satisfies **non-identical vanishing on $(0, 1)$**: for every nonzero multivariate polynomial $P \in \mathbb{C}[q][Y_{d,j} : d \ge 3, j \ge 0]$, there exists a real point $t \in (0, 1)$ at which $P(t; \{(\theta^j H_d)(t)\}) \neq 0$. The passage to the classical form of the conjecture is also formalized (`src/ChowlaChowlaClassicalForm.lean`): the invertible lower-triangular Stirling-number change of basis $\theta^k = \sum_{j \le k} S(k,j)\, q^j\, d^j/dq^j$ between Euler $\theta$-jets and ordinary derivatives (`thetaOp_iterate_eq_sum`, proved on the open unit disk $\mathbb{D}$, where $H_d$ is holomorphic: `chowlaH_differentiableOn`) transfers algebraic independence over $\mathbb{C}(q)$ to the ordinary-derivative jets $\{d^k H_d/dq^k : d \ge 3,\ k \ge 0\}$ (`chowla_chowla_joint_algebraicIndependent_deriv`, `chowla_chowla_joint_no_algebraic_ODE`). In particular, for every $d \ge 3$, no nonzero $P \in \mathbb{C}[q][Y_0, \dots, Y_n]$ satisfies $P(z, H_d(z), H_d'(z), \dots, H_d^{(n)}(z)) = 0$ for all $z \in \mathbb{D}$ (`chowla_chowla_no_algebraic_ODE_on_disk`): $H_d(q)$ is differentially transcendental over $\mathbb{C}(q)$, which is the 1984 conjecture as stated.

## Prior Work and Scope

- The cubic case $d = 3$ (highlighted as an explicit open question by Lipshitz–Rubel, 1991, p. 212) was previously proved and formalized in Lean `4.36.0` by **J. Helminen** ([`jounih/pak-cubic-theta`](https://github.com/jounih/pak-cubic-theta): initial Lean proof release `v1.0.1`, November 24, 2026; revised manuscript dated December 8, 2026 in the `v2.0.0` Zenodo archive, DOI `10.5281/zenodo.24988113`).
- The quartic case $d = 4$ (together with broader integer-valued polynomial and residue-class extensions) was previously presented in **I. Pak**'s AI-generated preprint (*Differential Transcendence of Cubic and Quartic Polynomial Series*, HexagonMath preprint `2611.01088v2`, November 26, 2026, crediting $d = 3$ and its Lean formalization to Helminen; see p. 2 of that preprint for the author's disclaimer).
- Natural-boundary Borel-summable expansions for power-type lacunary series were previously studied by **O. Costin and M. Huang** (*Adv. Math.* **222**, 2009, 1370–1404, Thm. 4); our Stage 2B gives a self-contained, covering-free sectorial Poisson–saddle expansion with uniform Gevrey-$K(d)$ amplitude fields and rotated-lexicographic rate separation tailored to multi-degree algebraic independence.
- Our Stage 1 prime-marking and minimal-degree elimination closely follow Helminen's method, while our proof is completely self-contained and does not depend on any result from prior preprints.
- **What is new:** To our knowledge, the cases $d \ge 5$, joint differential-algebraic independence across all $d \ge 3$, and a single uniform proof and Lean `4.36.0` formalization covering all $d \ge 3$ are new.

## Building and Checking Axioms

Prerequisites: [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`; Mathlib `v4.36.0` commit `fc4f59e` is pinned in `lake-manifest.json`).

```bash
lake exe cache get
lake build
lake env lean CheckAxioms.lean
python3 scripts/check_all_axioms.py
```

Expected output of `lake env lean CheckAxioms.lean` (every flagship theorem depends on no axioms outside Lean's three standard foundational axioms, with zero custom axioms and zero `sorry`s):

```text
'ChowlaChowla.chowla_chowla_joint_algebraicIndependent_ratFunc' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChowlaChowla.chowla_chowla_joint_poly_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChowlaChowla.chowla_chowla_single_degree_algebraicIndependent_ratFunc' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChowlaChowla.chowla_chowla_single_degree_poly_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChowlaChowla.chowla_chowla_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChowlaChowla.chowla_chowla_quartic' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChowlaChowla.chowla_chowla_joint_algebraicIndependent_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChowlaChowla.chowla_chowla_joint_no_algebraic_ODE' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChowlaChowla.chowla_chowla_no_algebraic_ODE' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChowlaChowla.chowla_chowla_no_algebraic_ODE_on_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChowlaChowla.chowla_chowla_cubic_classical' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Running `python3 scripts/check_all_axioms.py` audits all `288` public declarations across all `16` modules (`287` public theorems/lemmas plus `def chowla_poisson_saddle_expansion`), failing with a non-zero exit code if any axiom outside `{propext, Classical.choice, Quot.sound}` is detected.

*Note for external restatements:* To restate the `RatFunc ℂ` germ-form theorems in a separate Lean file, activate the local algebra instance with `attribute [local instance] ChowlaChowla.instAlgebraRatFuncGermOneMinus` (as in `src/ChowlaChowlaUnconditional.lean`); the polynomial non-vanishing theorems `chowla_chowla_joint_poly_ne_zero` and `chowla_chowla_single_degree_poly_ne_zero` require no custom instances.

To recompile the AMS-LaTeX manuscript in place from source:

```bash
cd paper && pdflatex chowla_chowla_unconditional.tex && pdflatex chowla_chowla_unconditional.tex
```

## AI Disclosure and License

- **AI Disclosure:** The mathematical proofs, Lean `4.36.0` formalization, and manuscript drafts in this work were generated and audited using a mixture of Gemini, OpenAI, and Anthropic AI agents directed by the author. The Euler $\theta$-jet germ-independence and polynomial non-vanishing theorems (Theorem 1 and Corollary 2), together with their classical ordinary-derivative and unit-disk forms, have been machine-checked in Lean `4.36.0` (Mathlib `v4.36.0`) with zero `sorry`s and relying on no axioms outside the standard three `[propext, Classical.choice, Quot.sound]`. The change of basis to ordinary derivatives $d^k/dq^k$ and the restriction to the unit disk $\mathbb{D}$ (Section 1.1 of the manuscript) are formalized in `src/ChowlaChowlaClassicalForm.lean`.
- **License:** Original Lean `4.36.0` code, Lake configuration, and verification scripts (excluding the three manuscript files) are licensed under the MIT License ([`LICENSE`](LICENSE)). The manuscript (`paper/chowla_chowla_unconditional.tex`, `paper/chowla_chowla_unconditional.pdf`, `PAPER_01_CHOWLA_CHOWLA_UNCONDITIONAL.md`) is licensed separately under the Creative Commons Attribution 4.0 International License ([CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/)).
- **Author:** Zakhar Shumaylov (`zs334@cam.ac.uk`, ORCID `0000-0001-7087-4393`), Department of Applied Mathematics and Theoretical Physics & Jesus College, University of Cambridge.
