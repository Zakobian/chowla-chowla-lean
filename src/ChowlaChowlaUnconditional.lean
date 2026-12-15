/-
  ChowlaChowlaUnconditional.lean — Lean 4.36.0 + Mathlib v4.36.0
  Unconditional Formalization of Joint Differential-Algebraic Independence of
  Higher-Power Lacunary Series H_d(q) = ∑_{n ≥ 1} q^(n^d) (d ≥ 3) and the
  1984 Chowla–Chowla Conjecture.

  Combines three modular components sharing a single interface (`ChowlaChowlaDiffIndep.lean`):
    - Algebraic reduction (`ChowlaChowlaDiffIndep`): formal Hahn-series elimination,
      étale prime-marking (following J. Helminen, `jounih/pak-cubic-theta`, Nov. 2026),
      Kronecker determinant transfer, and reduction to analytic obligations A and B.
    - Analytic uniqueness (`ChowlaAnalyticUniqueness`): unconditional discharge of Obligation A
      (`analyticRateExpansionUniqueness_proved : AnalyticRateExpansionUniqueness`, Borel–Laplace
      multisummation uniqueness for general exponential-rate expansions; paper Section 3).
    - Poisson–saddle expansion (`ChowlaPoissonSaddle`): unconditional discharge of Obligation B
      (`chowla_poisson_saddle_expansion : ∀ d (hd : 3 ≤ d), ChowlaPoissonSaddleExpansion d hd`,
      Poisson summation and steepest-descent saddle expansion for all `H_d(q)`; paper Section 4).

  Every theorem below has no extra hypotheses, no custom axioms, and no `sorry`s;
  `#print axioms` reports no axioms outside the standard three `[propext, Classical.choice, Quot.sound]`.
-/

import ChowlaChowlaDiffIndep
import ChowlaAnalyticUniqueness
import ChowlaPoissonSaddle

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Polynomial

namespace ChowlaChowla

attribute [local instance] instAlgebraRatFuncGermOneMinus

/--
Joint differential-algebraic independence (`RatFunc ℂ` form):
the entire two-parameter family `{(q d/dq)^j (∑_{n ≥ 1} q^(n^d)) : d ≥ 3, j ≥ 0}` is jointly
algebraically independent over `ℂ(q) = RatFunc ℂ` in `GermOneMinus`.
-/
theorem chowla_chowla_joint_algebraicIndependent_ratFunc :
    AlgebraicIndependent (RatFunc ℂ)
      (fun p : {d : ℕ // 3 ≤ d} × ℕ => chowlaJetGerm p.1.val p.2) :=
  chowla_joint_algebraicIndependent_ratFunc
    analyticRateExpansionUniqueness_proved
    (fun d => chowla_poisson_saddle_expansion d.val d.property)

/--
Joint differential-algebraic independence (instance-free pointwise form on `(0, 1)`):
for every nonzero multivariate polynomial `P ∈ ℂ[q][X_{d, j} : d ≥ 3, j ≥ 0]`, there exists
`t ∈ (0, 1)` where `P(t; ((q d/dq)^j H_d)(t)) ≠ 0`.
-/
theorem chowla_chowla_joint_poly_ne_zero
    (P : MvPolynomial ({d : ℕ // 3 ≤ d} × ℕ) ℂ[X]) (hP : P ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      MvPolynomial.eval₂ (Polynomial.evalRingHom (t : ℂ))
        (fun p => (thetaOp^[p.2]) (chowlaH p.1.val) (t : ℂ)) P ≠ 0 :=
  chowla_joint_poly_ne_zero
    analyticRateExpansionUniqueness_proved
    (fun d => chowla_poisson_saddle_expansion d.val d.property)
    P hP

/-- Single-degree Chowla–Chowla theorem (`∀ d ≥ 3`, `RatFunc ℂ` form). -/
theorem chowla_chowla_single_degree_algebraicIndependent_ratFunc (d : ℕ) (hd : 3 ≤ d) :
    AlgebraicIndependent (RatFunc ℂ) (fun j : ℕ => chowlaJetGerm d j) :=
  chowla_single_degree_algebraicIndependent_ratFunc
    analyticRateExpansionUniqueness_proved
    d hd
    (chowla_poisson_saddle_expansion d hd)

/-- Single-degree Chowla–Chowla theorem (pointwise form on `(0, 1)`, `∀ d ≥ 3`). -/
theorem chowla_chowla_single_degree_poly_ne_zero (d : ℕ) (hd : 3 ≤ d)
    (P : MvPolynomial ℕ ℂ[X]) (hP : P ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      MvPolynomial.eval₂ (Polynomial.evalRingHom (t : ℂ))
        (fun j => (thetaOp^[j]) (chowlaH d) (t : ℂ)) P ≠ 0 :=
  chowla_single_degree_poly_ne_zero
    analyticRateExpansionUniqueness_proved
    d hd
    (chowla_poisson_saddle_expansion d hd)
    P hP

/-- Cubic specialization (`d = 3`, `H_3(q) = ∑_{n ≥ 1} q^(n^3)`, highlighted as an open question by
Lipshitz–Rubel (1991) and previously proved and formalized in Lean 4 by J. Helminen, `jounih/pak-cubic-theta`, Nov. 2026). -/
theorem chowla_chowla_cubic :
    AlgebraicIndependent (RatFunc ℂ) (fun j : ℕ => chowlaJetGerm 3 j) :=
  chowla_cubic_algebraicIndependent_ratFunc
    analyticRateExpansionUniqueness_proved
    (chowla_poisson_saddle_expansion 3 (le_refl 3))

/-- Quartic specialization (`d = 4`, `H_4(q) = ∑_{n ≥ 1} q^(n^4)`, previously presented in
I. Pak's AI-generated preprint *Differential Transcendence of Cubic and Quartic Polynomial Series*, Nov. 2026). -/
theorem chowla_chowla_quartic :
    AlgebraicIndependent (RatFunc ℂ) (fun j : ℕ => chowlaJetGerm 4 j) :=
  chowla_single_degree_algebraicIndependent_ratFunc
    analyticRateExpansionUniqueness_proved
    4 (by decide)
    (chowla_poisson_saddle_expansion 4 (by decide))

end ChowlaChowla
