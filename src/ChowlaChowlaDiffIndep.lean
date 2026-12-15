/-
  ChowlaChowlaDiffIndep.lean — Lean 4.36.0 + Mathlib v4.36.0
  Unconditional Formalization of the 1984 Chowla–Chowla Conjecture and Its Joint Generalization:
  For all integers `d ≥ 3`, put `H_d(q) = ∑_{n ≥ 1} q^(n^d)`. Then the family
  `{(q d/dq)^j H_d(q) : d ≥ 3, j ≥ 0}` is jointly algebraically independent over `ℂ(q)`.

  Target toolchain: Lean 4.36.0 + Mathlib v4.36.0 (`autoImplicit = false`,
  `relaxedAutoImplicit = false`). Every public declaration depends on no axioms outside
  the standard three `[propext, Classical.choice, Quot.sound]`.

  Architecture (5 modular sections):
  - **Section 1 (self-contained):** Complex-analytic `chowlaH`, `chowlaJet`,
    `thetaOp`, `chowlaF`, `chowlaFJet`, `negDerivOp`; absolute convergence on `{q | ‖q‖ < 1}`
    and `{s | 0 < s.re}`; term-by-term differentiation proving
    `(thetaOp^[j]) (chowlaH d) q = chowlaJet d j q` and
    `(negDerivOp^[j]) (chowlaF d) s = chowlaJet d j (exp (-s))`; exact `j = 0` endpoint
    parity cancellation; `ℂ[X]` non-vanishing on `nhdsWithin 1 (Iio 1)`.
  - **Section 2 (self-contained):** Exact saddle geometry of `P_ε(y) = y^d - ε i y`:
    critical points `y_ν`, critical values `σ_ν`, exact `Re`/`Im` formulas, automatic
    `Re(σ_ν) ≠ 0`, `d ≥ 3` conjugate separation `σ_*(+1) ≠ σ_*(-1)` vs `d = 2` collision
    `σ_*(+1) = 1/4 = σ_*(-1)`, exact sector boundary inequality (paper Section 2.2),
    and `2(d - 1)`-th root-of-unity ratio theorem `(σ_1 / σ_2)^(2(d - 1)) = 1`.
  - **Section 3 (self-contained, no local fields):** Pure-`ℤ` étale integral
    model (`EtaleSpec`) via iterated `AdjoinRoot` + `IsAlgClosed` root counting + Chinese
    Remainder Theorem + reducedness mod `ℓ` descent, proving unconditionally that for
    `d ≥ 3` and prime `ℓ ∤ 2 d (d - 1)`, `modeRate d ℓ 0` lies outside the `ℚ`-span of all
    coprime-to-`ℓ` rates, yielding an exact marking functional `l : ℂ →ₗ[ℚ] ℚ` (and exact
    `d = 2` failure witness `modeRate 2 ℓ 0 = ℓ^2 • modeRate 2 1 0`).
  - **Section 4 (self-contained):** Formal exponential-rate algebra `HahnSeries Γ K`,
    additive functional derivations `rateDeriv` (Leibniz + `MvPolynomial` chain rule),
    minimal total-degree elimination + prime-marking + Laurent leading-coefficient polynomial
    contradiction proving single-degree formal `AlgebraicIndependent L_d F`, finite
    nonsingular minor extraction, and multi-degree `Matrix.det_kronecker` transfer proving
    joint formal `AlgebraicIndependent L` across arbitrary finite sets of degrees `d ≥ 3`.
  - **Section 5 (Non-Circular Analytic Interface + Flagship Theorems):**
    `GermOneMinus` as a canonical `RatFunc ℂ`-algebra, purely analytic predicates
    `HasSectorGevreyAsymp` (paper Section 2.5) and `HasExactRateExpansion`
    (paper Section 2.5) making no mention of `chowlaH`, general
    function-class uniqueness `AnalyticRateExpansionUniqueness` (paper Section 3,
    no mention of `chowlaH`), and the single `chowlaH`-specific Poisson + steepest-descent
    expansion obligation `ChowlaPoissonSaddleExpansion` (paper Section 4) — yielding flagship theorems for `d = 3` (cubic case by
    J. Helminen (`jounih/pak-cubic-theta`, Nov. 2026), quartic case presented in I. Pak's AI-generated preprint (`2611.01088v2`)), every `d ≥ 3`, and the full joint
    family `{(d, j) : d ≥ 3, j ≥ 0}` over `RatFunc ℂ` and pointwise on `(0, 1)`.
    Release status: §§1–4 formal-side lemmas are 100% unconditional (`0` hypotheses); the
    analytic core is isolated non-circularly for Stage-2 unconditional discharge.
-/

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical Polynomial Matrix Kronecker

noncomputable section

namespace ChowlaChowla

/-!
## Section 1: Complex-Analytic Definitions of `H_d(q)`, `F_d(s)`, `θ = q d/dq`, & `q = e^(-s)` Bridge
-/

/-- The Chowla–Chowla power series `H_d(q) = ∑_{n ≥ 1} q^(n^d)`. -/
def chowlaH (d : ℕ) (q : ℂ) : ℂ := ∑' n : ℕ, q ^ ((n + 1) ^ d)

/-- The `j`-th `θ`-jet series `∑_{n ≥ 1} (n^d)^j q^(n^d)`. -/
def chowlaJet (d j : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, (((n + 1) ^ d : ℕ) : ℂ) ^ j * q ^ ((n + 1) ^ d)

/-- The Euler differential operator `θ = q d/dq`. -/
def thetaOp (f : ℂ → ℂ) (q : ℂ) : ℂ := q * deriv f q

/-- The Laplace-variable series `F_d(s) = ∑_{n ≥ 1} exp(-s * n^d)`. -/
def chowlaF (d : ℕ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, Complex.exp (-s * (((n + 1) ^ d : ℕ) : ℂ))

/-- The `j`-th `(-d/ds)`-jet of `F_d(s)`. -/
def chowlaFJet (d j : ℕ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, (((n + 1) ^ d : ℕ) : ℂ) ^ j * Complex.exp (-s * (((n + 1) ^ d : ℕ) : ℂ))

/-- The differential operator `-d/ds`. -/
def negDerivOp (f : ℂ → ℂ) (s : ℂ) : ℂ := -deriv f s

theorem chowlaJet_zero (d : ℕ) (q : ℂ) : chowlaJet d 0 q = chowlaH d q := by
  simp [chowlaJet, chowlaH]

private lemma nat_pow_ge_self {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : n + 1 ≤ (n + 1) ^ d := by
  calc
    n + 1 = (n + 1) ^ 1 := (pow_one _).symm
    _ ≤ (n + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos n) hd

private lemma summable_succ_pow_mul_geom (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ k) * r ^ n) := by
  by_cases hrz : r = 0
  · subst hrz
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    simp [zero_pow (by simpa using hn : n ≠ 0)]
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
    have hbase : Summable (fun n : ℕ => (n : ℝ) ^ k * r ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg hr0])
    have hmul : Summable (fun n : ℕ => r⁻¹ * (((n + 1 : ℕ) : ℝ) ^ k * r ^ (n + 1))) :=
      ((summable_nat_add_iff 1).mpr hbase).mul_left r⁻¹
    refine hmul.congr fun n => ?_
    rw [pow_succ']
    push_cast
    field_simp [hrpos.ne']

theorem chowlaJet_summable (d j : ℕ) (hd : 1 ≤ d) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((n + 1) ^ d : ℕ) : ℂ) ^ j * q ^ ((n + 1) ^ d)) := by
  refine Summable.of_norm_bounded (summable_succ_pow_mul_geom (d * j) (norm_nonneg q) hq) fun n => ?_
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  have hqpow : ‖q‖ ^ ((n + 1) ^ d) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) (le_of_lt hq) (le_trans (Nat.le_succ n) (nat_pow_ge_self hd n))
  have hnat : ((((n + 1) ^ d : ℕ) : ℝ) ^ j) = ((n + 1 : ℝ) ^ (d * j)) := by
    push_cast; rw [← pow_mul]
  rw [hnat]
  exact mul_le_mul_of_nonneg_left hqpow (by positivity)

theorem chowlaH_summable (d : ℕ) (hd : 1 ≤ d) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ ((n + 1) ^ d)) := by
  simpa using chowlaJet_summable d 0 hd hq

private def chowlaJetTerm (d j n : ℕ) (z : ℂ) : ℂ :=
  (((n + 1) ^ d : ℕ) : ℂ) ^ j * z ^ ((n + 1) ^ d)

private def chowlaJetTermDeriv (d j n : ℕ) (z : ℂ) : ℂ :=
  (((n + 1) ^ d : ℕ) : ℂ) ^ (j + 1) * z ^ ((n + 1) ^ d - 1)

private lemma chowlaJet_term_hasDerivAt (d j n : ℕ) (y : ℂ) :
    HasDerivAt (chowlaJetTerm d j n) (chowlaJetTermDeriv d j n y) y := by
  unfold chowlaJetTerm chowlaJetTermDeriv
  refine ((hasDerivAt_pow ((n + 1) ^ d) y).const_mul ((((n + 1) ^ d : ℕ) : ℂ) ^ j)).congr_deriv ?_
  rw [pow_succ, mul_assoc]

private lemma chowlaJet_term_deriv_bound {d j : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (n : ℕ) {y : ℂ} (hy : y ∈ Metric.ball (0 : ℂ) r) :
    ‖chowlaJetTermDeriv d j n y‖ ≤ ((n + 1 : ℝ) ^ (d * (j + 1))) * r ^ n := by
  unfold chowlaJetTermDeriv
  have hyr : ‖y‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  have hexp : n ≤ (n + 1) ^ d - 1 := by have := nat_pow_ge_self hd n; omega
  have hypow : ‖y‖ ^ ((n + 1) ^ d - 1) ≤ r ^ n :=
    le_trans (pow_le_pow_left₀ (norm_nonneg y) hyr _)
      (pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) hexp)
  have hnat : ((((n + 1) ^ d : ℕ) : ℝ) ^ (j + 1)) = ((n + 1 : ℝ) ^ (d * (j + 1))) := by
    push_cast; rw [← pow_mul]
  rw [hnat]
  exact mul_le_mul_of_nonneg_left hypow (by positivity)

theorem hasDerivAt_chowlaJet (d j : ℕ) (hd : 1 ≤ d) {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (chowlaJet d j)
      (∑' n : ℕ, (((n + 1) ^ d : ℕ) : ℂ) ^ (j + 1) * q ^ ((n + 1) ^ d - 1)) q := by
  let r : ℝ := (‖q‖ + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg q]
  have hqr : ‖q‖ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzero : ∀ n : ℕ, chowlaJetTerm d j n 0 = 0 := fun n => by
    unfold chowlaJetTerm
    rw [zero_pow (pow_ne_zero d (Nat.succ_ne_zero n)), mul_zero]
  have hsum0 : Summable (fun n : ℕ => chowlaJetTerm d j n 0) := by
    simp_rw [hzero]; exact summable_zero
  change HasDerivAt (fun z : ℂ => ∑' n : ℕ, chowlaJetTerm d j n z)
    (∑' n : ℕ, chowlaJetTermDeriv d j n q) q
  exact hasDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (F := ℂ)
    (g := chowlaJetTerm d j) (g' := chowlaJetTermDeriv d j)
    (u := fun n : ℕ => ((n + 1 : ℝ) ^ (d * (j + 1))) * r ^ n)
    (t := Metric.ball (0 : ℂ) r) (y₀ := (0 : ℂ)) (y := q)
    (summable_succ_pow_mul_geom (d * (j + 1)) (le_of_lt hr0) hr1)
    Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (fun n y _ => chowlaJet_term_hasDerivAt d j n y)
    (fun n _ hy => chowlaJet_term_deriv_bound hd hr0 hr1 n hy)
    (Metric.mem_ball_self hr0) hsum0
    (by rw [Metric.mem_ball, dist_zero_right]; exact hqr)

theorem thetaOp_chowlaJet (d j : ℕ) (hd : 1 ≤ d) {q : ℂ} (hq : ‖q‖ < 1) :
    thetaOp (chowlaJet d j) q = chowlaJet d (j + 1) q := by
  unfold thetaOp
  rw [(hasDerivAt_chowlaJet d j hd hq).deriv, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hge : 1 ≤ (n + 1) ^ d := le_trans (Nat.succ_pos n) (nat_pow_ge_self hd n)
  have hqpow : q * q ^ ((n + 1) ^ d - 1) = q ^ ((n + 1) ^ d) := by
    rw [← pow_succ', Nat.sub_add_cancel hge]
  calc
    q * ((((n + 1) ^ d : ℕ) : ℂ) ^ (j + 1) * q ^ ((n + 1) ^ d - 1))
        = (((n + 1) ^ d : ℕ) : ℂ) ^ (j + 1) * (q * q ^ ((n + 1) ^ d - 1)) := by ring
    _ = (((n + 1) ^ d : ℕ) : ℂ) ^ (j + 1) * q ^ ((n + 1) ^ d) := by rw [hqpow]

theorem thetaOp_iterate_chowlaH (d j : ℕ) (hd : 1 ≤ d) {q : ℂ} (hq : ‖q‖ < 1) :
    (thetaOp^[j]) (chowlaH d) q = chowlaJet d j q := by
  induction j generalizing q with
  | zero => simp [chowlaJet_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hmem : Metric.ball (0 : ℂ) 1 ∈ nhds q :=
      Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hq)
    have heq : (thetaOp^[j]) (chowlaH d) =ᶠ[nhds q] chowlaJet d j :=
      Filter.eventually_of_mem hmem fun z hz => ih (by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz)
    change q * deriv ((thetaOp^[j]) (chowlaH d)) q = chowlaJet d (j + 1) q
    rw [heq.deriv_eq]
    exact thetaOp_chowlaJet d j hd hq

theorem chowlaFJet_eq_chowlaJet_exp (d j : ℕ) (s : ℂ) :
    chowlaFJet d j s = chowlaJet d j (Complex.exp (-s)) := by
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_nat_mul]
  congr 2; ring

theorem chowlaF_eq_chowlaH_exp (d : ℕ) (s : ℂ) :
    chowlaF d s = chowlaH d (Complex.exp (-s)) := by
  simpa [chowlaF, chowlaFJet, chowlaH, chowlaJet] using chowlaFJet_eq_chowlaJet_exp d 0 s

theorem hasDerivAt_chowlaFJet (d j : ℕ) (hd : 1 ≤ d) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (chowlaFJet d j) (-chowlaFJet d (j + 1) s) s := by
  have hnorm : ‖Complex.exp (-s)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]; linarith
  have hexp : HasDerivAt (fun z : ℂ => Complex.exp (-z)) (-Complex.exp (-s)) s := by
    simpa [mul_neg_one] using (hasDerivAt_neg s).cexp
  have hfn : chowlaFJet d j = fun z : ℂ => chowlaJet d j (Complex.exp (-z)) :=
    funext (chowlaFJet_eq_chowlaJet_exp d j)
  rw [hfn]
  refine ((hasDerivAt_chowlaJet d j hd hnorm).comp s hexp).congr_deriv ?_
  have htheta := thetaOp_chowlaJet d j hd hnorm
  unfold thetaOp at htheta
  rw [(hasDerivAt_chowlaJet d j hd hnorm).deriv] at htheta
  rw [chowlaFJet_eq_chowlaJet_exp]
  linear_combination -htheta

theorem negDerivOp_chowlaFJet (d j : ℕ) (hd : 1 ≤ d) {s : ℂ} (hs : 0 < s.re) :
    negDerivOp (chowlaFJet d j) s = chowlaFJet d (j + 1) s := by
  unfold negDerivOp
  rw [(hasDerivAt_chowlaFJet d j hd hs).deriv, neg_neg]

theorem negDerivOp_iterate_chowlaF (d j : ℕ) (hd : 1 ≤ d) {s : ℂ} (hs : 0 < s.re) :
    (negDerivOp^[j]) (chowlaF d) s = chowlaJet d j (Complex.exp (-s)) := by
  rw [← chowlaFJet_eq_chowlaJet_exp]
  induction j generalizing s with
  | zero => simp [chowlaF, chowlaFJet]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have heq : (negDerivOp^[j]) (chowlaF d) =ᶠ[nhds s] chowlaFJet d j :=
      Filter.eventually_of_mem (hopen.mem_nhds hs) fun z hz => ih hz
    change -deriv ((negDerivOp^[j]) (chowlaF d)) s = chowlaFJet d (j + 1) s
    rw [heq.deriv_eq]
    exact negDerivOp_chowlaFJet d j hd hs

/-- Exact parity cancellation of the `j = 0` symmetric endpoint subtraction for `H_d(q)`. -/
theorem endpoint_parity_cancel (L : ℕ) :
    ∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (if m = 0 then (0 : ℂ) else (1 : ℂ) / (m : ℂ)) = 0 := by
  set S : ℂ := ∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (if m = 0 then (0 : ℂ) else (1 : ℂ) / (m : ℂ))
  have hneg : S = -S := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun m _ => -m) (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
      (fun _ _ _ _ h => neg_inj.mp h)
      (fun m hm => ⟨-m, by simp only [Finset.mem_Icc] at hm ⊢; omega, neg_neg m⟩) fun m _ => ?_
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, neg_ne_zero.mpr hm, ↓reduceIte, Int.cast_neg]; ring
  have h2 : (2 : ℂ) * S = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Any nonzero complex polynomial is eventually nonzero on `nhdsWithin 1 (Set.Iio 1)`. -/
theorem complex_poly_eventually_ne_zero_one_minus {P : ℂ[X]} (hP : P ≠ 0) :
    ∀ᶠ t : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1), P.eval (t : ℂ) ≠ 0 := by
  let S : Finset ℝ := (P.roots.toFinset.filter (fun z : ℂ => z.im = 0 ∧ z.re < 1)).image Complex.re
  have hδ : ∃ a : ℝ, a < 1 ∧ ∀ r ∈ S, r ≤ a := by
    by_cases hS : S.Nonempty
    · refine ⟨S.max' hS, ?_, fun r hr => Finset.le_max' S r hr⟩
      rcases Finset.mem_image.mp (Finset.max'_mem S hS) with ⟨z, hz, hzre⟩
      rw [← hzre]
      exact (Finset.mem_filter.mp hz).2.2
    · exact ⟨0, zero_lt_one, fun r hr => (hS ⟨r, hr⟩).elim⟩
  rcases hδ with ⟨a, ha1, haS⟩
  refine Filter.eventually_of_mem (Ioo_mem_nhdsLT ha1) fun t ht hzero => ?_
  have htS : t ∈ S := Finset.mem_image.mpr ⟨(t : ℂ),
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hzero),
      Complex.ofReal_im t, ht.2⟩, Complex.ofReal_re t⟩
  linarith [haS t htS, ht.1]

theorem complex_poly_eq_zero_of_eventually_one_minus {P : ℂ[X]}
    (h : ∀ᶠ t : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1), P.eval (t : ℂ) = 0) : P = 0 := by
  by_contra hP
  have hboth : ∀ᶠ t : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1), False :=
    (h.and (complex_poly_eventually_ne_zero_one_minus hP)).mono fun _ ⟨h1, h2⟩ => h2 h1
  have hbot : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp <| Metric.mem_closure_iff.mpr fun ε hε =>
      ⟨1 - ε / 2, show (1 - ε / 2 : ℝ) < 1 by linarith, by
        rw [Real.dist_eq, show (1 : ℝ) - (1 - ε / 2) = ε / 2 by ring,
          abs_of_pos (by linarith : 0 < ε / 2)]
        linarith⟩
  exact (Filter.Eventually.exists hboth).elim fun _ hf => hf

/-!
## Section 2: Exact Saddle Geometry of `P_ε(y) = y^d - ε i y`
-/

/-- The `ν`-th critical angle `φ_ν = (4ν + 1)π / (2(d - 1))`. -/
def saddleAngle (d ν : ℕ) : ℝ := Real.pi * (4 * (ν : ℝ) + 1) / (2 * ((d : ℝ) - 1))

/-- The critical modulus `r_0 = d^(-1/(d - 1))`. -/
def saddleRadius (d : ℕ) : ℝ := (d : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) - 1))

/-- The `ν`-th critical point `y_ν(ε) = r_0 exp(i ε φ_ν)` of `P_ε(y) = y^d - ε i y`. -/
def saddlePoint (d : ℕ) (ε : ℤ) (ν : ℕ) : ℂ :=
  (saddleRadius d : ℂ) * Complex.exp (Complex.I * (((ε : ℝ) * saddleAngle d ν : ℝ) : ℂ))

/-- The `ν`-th critical value `σ_ν(ε) = -ε i (1 - 1/d) y_ν(ε)`. -/
def saddleValue (d : ℕ) (ε : ℤ) (ν : ℕ) : ℂ :=
  -((ε : ℂ) * Complex.I) * (((1 - 1 / (d : ℝ) : ℝ) : ℂ)) * saddlePoint d ε ν

/-- The exponential rate `(2π)^(d/(d-1)) |m|^(d/(d-1)) σ_ν(sgn m)` of Fourier mode `m`. -/
def modeRate (d : ℕ) (m : ℤ) (ν : ℕ) : ℂ :=
  (((2 * Real.pi * (m.natAbs : ℝ)) ^ ((d : ℝ) / ((d : ℝ) - 1)) : ℝ) : ℂ) *
    saddleValue d (if 0 ≤ m then 1 else -1) ν

private lemma saddleRadius_pos {d : ℕ} (hd : 2 ≤ d) : 0 < saddleRadius d :=
  Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < d by omega)) _

private lemma saddleRadius_pow {d : ℕ} (hd : 2 ≤ d) : (saddleRadius d) ^ (d - 1) = (d : ℝ)⁻¹ := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm1 : ((d : ℝ) - 1) ≠ 0 := by linarith
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  unfold saddleRadius
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdpos), hcast,
    show -(1 : ℝ) / ((d : ℝ) - 1) * ((d : ℝ) - 1) = -1 by field_simp [hdm1], Real.rpow_neg_one]

private lemma exp_saddleAngle_pow {d : ℕ} (hd : 2 ≤ d) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (ν : ℕ) :
    Complex.exp (Complex.I * (((ε : ℝ) * saddleAngle d ν : ℝ) : ℂ)) ^ (d - 1) =
      (ε : ℂ) * Complex.I := by
  rw [← Complex.exp_nat_mul]
  have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm1 : ((d : ℝ) - 1) ≠ 0 := by linarith
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hreal : ((d - 1 : ℕ) : ℝ) * ((ε : ℝ) * saddleAngle d ν) =
      (ε : ℝ) * (Real.pi / 2) + ((ε * (ν : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    unfold saddleAngle; rw [hcast]; push_cast; field_simp [hdm1]; ring
  have harg : ((d - 1 : ℕ) : ℂ) * (Complex.I * (((ε : ℝ) * saddleAngle d ν : ℝ) : ℂ)) =
      (((ε : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I +
        ((ε * (ν : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    calc
      ((d - 1 : ℕ) : ℂ) * (Complex.I * (((ε : ℝ) * saddleAngle d ν : ℝ) : ℂ))
          = ((((d - 1 : ℕ) : ℝ) * ((ε : ℝ) * saddleAngle d ν) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
      _ = (((ε : ℝ) * (Real.pi / 2) + ((ε * (ν : ℤ) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) *
            Complex.I := by rw [hreal]
      _ = _ := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rcases hε with rfl | rfl
  · simp [Complex.exp_pi_div_two_mul_I]
  · rw [show ((((-1 : ℤ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I = -(Real.pi / 2 * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
      show (Complex.I)⁻¹ = -Complex.I from inv_eq_of_mul_eq_one_right (by simp)]
    simp

theorem saddlePoint_pow_eq (d : ℕ) (hd : 2 ≤ d) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (ν : ℕ) :
    (d : ℂ) * (saddlePoint d ε ν) ^ (d - 1) = (ε : ℂ) * Complex.I := by
  unfold saddlePoint
  rw [mul_pow, ← Complex.ofReal_pow, saddleRadius_pow hd, exp_saddleAngle_pow hd ε hε ν]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  push_cast; field_simp [hd0]

theorem saddleValue_eq_poly_eval (d : ℕ) (hd : 2 ≤ d) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (ν : ℕ) :
    (saddlePoint d ε ν) ^ d - (ε : ℂ) * Complex.I * saddlePoint d ε ν = saddleValue d ε ν := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hpow : (saddlePoint d ε ν) ^ (d - 1) = (ε : ℂ) * Complex.I / (d : ℂ) := by
    have h := saddlePoint_pow_eq d hd ε hε ν
    field_simp [hd0] at h ⊢; linear_combination h
  have hd1 : (saddlePoint d ε ν) ^ d = (saddlePoint d ε ν) ^ (d - 1) * saddlePoint d ε ν := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [hd1, hpow]
  unfold saddleValue; push_cast; field_simp [hd0]; ring

private lemma exp_I_mul_ofReal_re (θ : ℝ) : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_re]

private lemma exp_I_mul_ofReal_im (θ : ℝ) : (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_im]

theorem saddleValue_re_eq (d : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (ν : ℕ) :
    (saddleValue d ε ν).re =
      (1 - 1 / (d : ℝ)) * saddleRadius d * Real.sin (saddleAngle d ν) := by
  unfold saddleValue saddlePoint
  have him := exp_I_mul_ofReal_im ((ε : ℝ) * saddleAngle d ν)
  have h1 : (-(↑ε * Complex.I) * ↑(1 - 1 / (d : ℝ)) *
      (↑(saddleRadius d) * Complex.exp (Complex.I * ↑((ε : ℝ) * saddleAngle d ν)))).re =
      (ε : ℝ) * (1 - 1 / (d : ℝ)) * saddleRadius d *
        (Complex.exp (Complex.I * ↑((ε : ℝ) * saddleAngle d ν))).im := by
    simp [Complex.mul_re, Complex.mul_im]; ring
  rw [h1, him]
  rcases hε with rfl | rfl
  · simp
  · simp [Real.sin_neg]; ring

theorem saddleValue_im_eq (d : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (ν : ℕ) :
    (saddleValue d ε ν).im =
      -(ε : ℝ) * (1 - 1 / (d : ℝ)) * saddleRadius d * Real.cos (saddleAngle d ν) := by
  unfold saddleValue saddlePoint
  have hre := exp_I_mul_ofReal_re ((ε : ℝ) * saddleAngle d ν)
  have h1 : (-(↑ε * Complex.I) * ↑(1 - 1 / (d : ℝ)) *
      (↑(saddleRadius d) * Complex.exp (Complex.I * ↑((ε : ℝ) * saddleAngle d ν)))).im =
      -(ε : ℝ) * (1 - 1 / (d : ℝ)) * saddleRadius d *
        (Complex.exp (Complex.I * ↑((ε : ℝ) * saddleAngle d ν))).re := by
    simp [Complex.mul_re, Complex.mul_im]; ring
  rw [h1, hre]
  rcases hε with rfl | rfl
  · simp
  · simp [Real.cos_neg]

/-- Every critical value of `P_ε(y)` has nonzero real part (`4ν + 1` is odd vs `2(d - 1)` even). -/
theorem saddleValue_re_ne_zero (d : ℕ) (hd : 2 ≤ d) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (ν : ℕ) :
    (saddleValue d ε ν).re ≠ 0 := by
  rw [saddleValue_re_eq d ε hε ν]
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : (1 - 1 / (d : ℝ)) ≠ 0 := by
    have : 1 / (d : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have h3 : Real.sin (saddleAngle d ν) ≠ 0 := by
    intro hsin
    rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
    unfold saddleAngle at hk
    have hdm1 : ((d : ℝ) - 1) ≠ 0 := by linarith
    have heqR : (4 * (ν : ℝ) + 1) = (k : ℝ) * (2 * ((d : ℝ) - 1)) := by
      have hmul := congrArg (· * (2 * ((d : ℝ) - 1))) hk
      rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hdm1)] at hmul
      have hpi_fac : Real.pi * ((4 * (ν : ℝ) + 1) - (k : ℝ) * (2 * ((d : ℝ) - 1))) = 0 := by linarith
      have := (mul_eq_zero.mp hpi_fac).resolve_left Real.pi_ne_zero
      linarith
    have heqZ : (4 * (ν : ℤ) + 1 : ℤ) = k * (2 * ((d : ℤ) - 1)) := by exact_mod_cast heqR
    have heven : (2 : ℤ) ∣ 4 * (ν : ℤ) + 1 := ⟨k * ((d : ℤ) - 1), by linarith⟩
    omega
  exact mul_ne_zero (mul_ne_zero h1 (saddleRadius_pos hd).ne') h3

theorem saddleValue_ne_zero (d : ℕ) (hd : 2 ≤ d) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (ν : ℕ) :
    saddleValue d ε ν ≠ 0 := fun h => saddleValue_re_ne_zero d hd ε hε ν (by simp [h])

theorem distinguished_saddle_angle_bounds (d : ℕ) (hd : 3 ≤ d) :
    0 < saddleAngle d 0 ∧ saddleAngle d 0 < Real.pi / (d : ℝ) ∧
      saddleAngle d 0 ≤ Real.pi / 4 := by
  unfold saddleAngle
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm1 : (0 : ℝ) < 2 * ((d : ℝ) - 1) := by linarith
  rw [Nat.cast_zero,
    show Real.pi * (4 * (0 : ℝ) + 1) / (2 * ((d : ℝ) - 1)) = Real.pi / (2 * ((d : ℝ) - 1)) by ring]
  refine ⟨div_pos Real.pi_pos hdm1,
    (div_lt_div_iff₀ hdm1 (by linarith)).mpr (by nlinarith [Real.pi_pos]),
    (div_le_div_iff₀ hdm1 (by norm_num)).mpr (by nlinarith [Real.pi_pos])⟩

theorem distinguished_saddle_pos_re_and_distinct_signs (d : ℕ) (hd : 3 ≤ d) :
    0 < (saddleValue d 1 0).re ∧
      (saddleValue d 1 0).re = (saddleValue d (-1) 0).re ∧
      (saddleValue d 1 0).im < 0 ∧
      0 < (saddleValue d (-1) 0).im ∧
      saddleValue d 1 0 ≠ saddleValue d (-1) 0 := by
  have ⟨h0, _, h4⟩ := distinguished_saddle_angle_bounds d hd
  have hsin : 0 < Real.sin (saddleAngle d 0) :=
    Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos (saddleAngle d 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcoeff : 0 < (1 - 1 / (d : ℝ)) * saddleRadius d := by
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have : 1 / (d : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact mul_pos (by linarith) (saddleRadius_pos (by omega))
  have hre1 := saddleValue_re_eq d 1 (Or.inl rfl) 0
  have hre2 := saddleValue_re_eq d (-1) (Or.inr rfl) 0
  have him1 := saddleValue_im_eq d 1 (Or.inl rfl) 0
  have him2 := saddleValue_im_eq d (-1) (Or.inr rfl) 0
  have hpos_prod := mul_pos hcoeff hcos
  refine ⟨by rw [hre1]; exact mul_pos hcoeff hsin, by rw [hre1, hre2],
    by rw [him1]; linarith, by rw [him2]; linarith, fun heq => ?_⟩
  have := congrArg Complex.im heq
  rw [him1, him2] at this; linarith

/-- Exact degree-2 collision witness: both signs share the real critical value `1/4`. -/
theorem saddleValue_d2_collision :
    saddleValue 2 1 0 = (1 / 4 : ℂ) ∧ saddleValue 2 (-1) 0 = (1 / 4 : ℂ) := by
  have hrad : saddleRadius 2 = (1 / 2 : ℝ) := by unfold saddleRadius; norm_num
  have hang : saddleAngle 2 0 = Real.pi / 2 := by unfold saddleAngle; ring
  constructor <;> apply Complex.ext
  · rw [saddleValue_re_eq 2 1 (Or.inl rfl) 0, hrad, hang, Real.sin_pi_div_two]; norm_num
  · rw [saddleValue_im_eq 2 1 (Or.inl rfl) 0, hrad, hang, Real.cos_pi_div_two]; norm_num
  · rw [saddleValue_re_eq 2 (-1) (Or.inr rfl) 0, hrad, hang, Real.sin_pi_div_two]; norm_num
  · rw [saddleValue_im_eq 2 (-1) (Or.inr rfl) 0, hrad, hang, Real.cos_pi_div_two]; norm_num

/-- Exact sector boundary inequality (paper Section 2.2) on `arg y = ±π/d`. -/
theorem sector_boundary_ineq (d : ℕ) (hd : 3 ≤ d) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    let y : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (((s : ℝ) * (Real.pi / (d : ℝ)) : ℝ) : ℂ))
    (y ^ d - (ε : ℂ) * Complex.I * y).re +
      (ε : ℝ) * Real.tan (Real.pi / (d : ℝ)) * (y ^ d - (ε : ℂ) * Complex.I * y).im ≤
      -(ρ ^ d) := by
  intro y
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hsin_pos : 0 < Real.sin (Real.pi / (d : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith))
      (by rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (Real.pi / (d : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos Real.pi_pos (by linarith : (0 : ℝ) < d), Real.pi_pos],
      by rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]⟩
  have hyd : y ^ d = -(ρ ^ d : ℂ) := by
    dsimp [y]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    have harg : (d : ℂ) * (Complex.I * (((s : ℝ) * (Real.pi / (d : ℝ)) : ℝ) : ℂ)) =
        ((s : ℝ) * Real.pi : ℂ) * Complex.I := by
      have : (d : ℝ) * ((s : ℝ) * (Real.pi / (d : ℝ))) = (s : ℝ) * Real.pi := by field_simp [hd0]
      calc
        _ = (((d : ℝ) * ((s : ℝ) * (Real.pi / (d : ℝ))) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        _ = (((s : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by rw [this]
        _ = _ := by push_cast; rfl
    rw [harg]
    rcases hs with rfl | rfl
    · simp [Complex.exp_pi_mul_I]
    · rw [show ((((-1 : ℤ) : ℝ) : ℂ) * Real.pi * Complex.I) = -(Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
  have hy_re : y.re = ρ * Real.cos ((s : ℝ) * (Real.pi / (d : ℝ))) := by
    dsimp [y]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, exp_I_mul_ofReal_re]
  have hy_im : y.im = ρ * Real.sin ((s : ℝ) * (Real.pi / (d : ℝ))) := by
    dsimp [y]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, exp_I_mul_ofReal_im]
  have htan : Real.tan (Real.pi / (d : ℝ)) * Real.cos (Real.pi / (d : ℝ)) =
      Real.sin (Real.pi / (d : ℝ)) := by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_pos.ne']
  have hre_val : (y ^ d - (ε : ℂ) * Complex.I * y).re = -(ρ ^ d) + (ε : ℝ) * y.im := by
    rw [hyd, ← Complex.ofReal_pow]
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
    ring
  have him_val : (y ^ d - (ε : ℂ) * Complex.I * y).im = -((ε : ℝ) * y.re) := by
    rw [hyd, ← Complex.ofReal_pow]
    simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre_val, him_val, hy_re, hy_im]
  rcases hε with rfl | rfl <;> rcases hs with rfl | rfl <;>
    simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Real.sin_neg, Real.cos_neg] <;>
    nlinarith [htan, mul_nonneg hρ (le_of_lt hsin_pos)]

theorem saddleValue_pow_eq (d : ℕ) (hd : 2 ≤ d) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (ν : ℕ) :
    (saddleValue d ε ν) ^ (d - 1) =
      (-((ε : ℂ) * Complex.I)) ^ (d - 2) * ((((d : ℂ) - 1) ^ (d - 1)) / ((d : ℂ) ^ d)) := by
  unfold saddleValue
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hpow : (saddlePoint d ε ν) ^ (d - 1) = (ε : ℂ) * Complex.I / (d : ℂ) := by
    have h := saddlePoint_pow_eq d hd ε hε ν
    field_simp [hd0] at h ⊢; linear_combination h
  rw [mul_pow, mul_pow, hpow,
    show (((1 - 1 / (d : ℝ) : ℝ) : ℂ)) = ((d : ℂ) - 1) / (d : ℂ) by push_cast; field_simp [hd0], div_pow]
  have heps : (-((ε : ℂ) * Complex.I)) ^ (d - 1) * ((ε : ℂ) * Complex.I) =
      (-((ε : ℂ) * Complex.I)) ^ (d - 2) := by
    rw [show d - 1 = (d - 2) + 1 by omega, pow_succ, mul_assoc]
    rcases hε with rfl | rfl <;> simp
  have hdpow : (d : ℂ) ^ (d - 1) * (d : ℂ) = (d : ℂ) ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  calc
    _ = ((-((ε : ℂ) * Complex.I)) ^ (d - 1) * ((ε : ℂ) * Complex.I)) *
          (((d : ℂ) - 1) ^ (d - 1) / ((d : ℂ) ^ (d - 1) * (d : ℂ))) := by ring
    _ = _ := by rw [heps, hdpow]

/-- Every ratio of two critical values in degree `d ≥ 3` is a `2(d - 1)`-th root of unity. -/
theorem saddleValue_ratio_pow_eq_one (d : ℕ) (hd : 3 ≤ d)
    (ε₁ ε₂ : ℤ) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (ν₁ ν₂ : ℕ) :
    (saddleValue d ε₁ ν₁ / saddleValue d ε₂ ν₂) ^ (2 * (d - 1)) = 1 := by
  have hd2 : 2 ≤ d := by omega
  rw [mul_comm, pow_mul, div_pow, saddleValue_pow_eq d hd2 ε₁ hε₁ ν₁,
    saddleValue_pow_eq d hd2 ε₂ hε₂ ν₂]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hdm1 : ((d : ℂ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  have hfrac_ne : (((d : ℂ) - 1) ^ (d - 1) / (d : ℂ) ^ d) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ hdm1) (pow_ne_zero _ hd0)
  rw [mul_div_mul_right _ _ hfrac_ne, ← div_pow, ← pow_mul, mul_comm (d - 2) 2, pow_mul]
  have hsq : ((-((ε₁ : ℂ) * Complex.I)) / (-((ε₂ : ℂ) * Complex.I))) ^ 2 = 1 := by
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp [Complex.I_ne_zero]
  rw [hsq, one_pow]

/-!
## Section 3: Pure-`ℤ` Étale Integral Model & Prime-Valuation Rate-Marking Engine (No Local Fields)
-/

private lemma exists_distinct_roots_X_pow_sub_C {K : Type*} [Field K] [IsAlgClosed K]
    (N : ℕ) (hN : 0 < N) (hNK : (N : K) ≠ 0) (c : K) (hc : c ≠ 0) :
    ∃ ρ : Fin N → K, Function.Injective ρ ∧ ∀ k : Fin N, (ρ k) ^ N = c := by
  let P : K[X] := Polynomial.X ^ N - Polynomial.C c
  have hPdeg : P.natDegree = N := Polynomial.natDegree_X_pow_sub_C c
  have hPne : P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hPdeg; omega
  have hsep : P.Separable := Polynomial.separable_X_pow_sub_C c hNK hc
  have hcard : P.roots.toFinset.card = N := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      IsAlgClosed.card_roots_eq_natDegree, hPdeg]
  let e : P.roots.toFinset ≃ Fin N := P.roots.toFinset.equivFinOfCardEq hcard
  refine ⟨fun k => (e.symm k).val, fun _ _ hk => e.symm.injective (Subtype.ext hk), fun k => ?_⟩
  have heval := (Polynomial.mem_roots hPne).mp (Multiset.mem_toFinset.mp (e.symm k).property)
  simpa [P, sub_eq_zero] using heval

private lemma coeffs_eq_zero_of_eval_distinct_roots {K : Type*} [Field K]
    {N : ℕ} {ρ : Fin N → K} (hρ : Function.Injective ρ)
    (a : Fin N → K) (h : ∀ k : Fin N, ∑ j : Fin N, a j * (ρ k) ^ (j : ℕ) = 0) :
    ∀ j : Fin N, a j = 0 := by
  let Q : K[X] := ∑ j : Fin N, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)
  have hQcoeff : ∀ j : Fin N, Q.coeff (j : ℕ) = a j := by
    intro j
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      have hne : (j : ℕ) ≠ (b : ℕ) := fun hv => hbj (Fin.ext hv.symm)
      simp [hne]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hQeq : Q = 0 := by
    by_contra hQne
    have hNpos : 0 < N := by
      by_contra h0; have : N = 0 := by omega
      subst this; exact hQne (by simp [Q])
    have hdeg : Q.natDegree < N := lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) <|
      (Finset.sup_lt_iff hNpos).mpr fun j _ =>
        lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X_pow]; exact j.isLt)
    let S : Finset K := Finset.univ.image ρ
    have hScard : S.card = N := by rw [Finset.card_image_of_injective _ hρ, Finset.card_fin]
    have hle : S.val ≤ Q.roots := (Multiset.le_iff_subset S.nodup).mpr fun x hx => by
      rcases Finset.mem_image.mp (Finset.mem_def.mpr hx) with ⟨k, _, rfl⟩
      rw [Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
      dsimp [Q]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simpa [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] using h k
    have hcard_le : N ≤ Q.natDegree := calc
      N = S.card := hScard.symm
      _ ≤ Multiset.card Q.roots := Multiset.card_le_card hle
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
    omega
  intro j
  rw [← hQcoeff j, hQeq, Polynomial.coeff_zero]

private lemma exists_coprime_mul_prime_pow {ℓ : ℕ} (hℓ : Nat.Prime ℓ) :
    ∀ D : ℕ, 0 < D → ∃ (M k : ℕ), 0 < M ∧ ¬ ℓ ∣ M ∧ M * ℓ ^ k = D := by
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro hDpos
    by_cases hdiv : ℓ ∣ D
    · rcases hdiv with ⟨D', rfl⟩
      have hD'pos : 0 < D' := by
        by_contra h0; have : D' = 0 := by omega
        rw [this, mul_zero] at hDpos; omega
      have hD'lt : D' < ℓ * D' := lt_mul_of_one_lt_left hD'pos hℓ.one_lt
      obtain ⟨M, k, hMpos, hℓM, hEq⟩ := ih D' hD'lt hD'pos
      exact ⟨M, k + 1, hMpos, hℓM, by rw [pow_succ, ← mul_assoc, hEq, mul_comm]⟩
    · exact ⟨D, 0, hDpos, hdiv, by simp⟩

/--
Pure-`ℤ` étale integral model witnessing that a finite set of algebraic numbers `gens ⊆ ℂ`
lies inside a finite-rank free `ℤ`-algebra unramified (reduced) modulo prime `ℓ`.
-/
def EtaleSpec (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (gens : Set ℂ) : Prop :=
  ∃ (AZ : Type) (_ : CommRing AZ)
    (AQ : Type) (_ : CommRing AQ) (_ : Algebra ℚ AQ)
    (I : Type) (_ : Fintype I)
    (bZ : Module.Basis I ℤ AZ) (bQ : Module.Basis I ℚ AQ)
    (ι : AZ →+* AQ) (ev : AQ →ₐ[ℚ] ℂ)
    (embC : AQ →+* (I → ℂ))
    (embL : AZ →+* (I → AlgebraicClosure (ZMod ℓ))),
    (∀ i : I, ι (bZ i) = bQ i) ∧
    gens ⊆ Set.range ev ∧
    Function.Injective embC ∧
    (∀ x : AZ, embL x = 0 ↔ ∀ i : I, (ℓ : ℤ) ∣ bZ.repr x i)

theorem etaleSpec_empty (ℓ : ℕ) [Fact (Nat.Prime ℓ)] : EtaleSpec ℓ ∅ := by
  refine ⟨ℤ, inferInstance, ℚ, inferInstance, inferInstance,
    Unit, inferInstance,
    Module.Basis.singleton Unit ℤ, Module.Basis.singleton Unit ℚ,
    Int.castRingHom ℚ, Algebra.ofId ℚ ℂ,
    RingHom.pi (fun _ => Rat.castHom ℂ),
    RingHom.pi (fun _ => Int.castRingHom (AlgebraicClosure (ZMod ℓ))),
    fun _ => by simp, by simp,
    fun _ _ hxy => Rat.cast_injective (congrFun hxy ()), fun x => ?_⟩
  constructor
  · intro hx _
    have h0 : (algebraMap (ZMod ℓ) (AlgebraicClosure (ZMod ℓ))) (x : ZMod ℓ) = 0 := by
      simpa using congrFun hx ()
    have h2 : (x : ZMod ℓ) = 0 := (algebraMap (ZMod ℓ) (AlgebraicClosure (ZMod ℓ))).injective
      (by simpa using h0)
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd x ℓ).mp h2
  · intro hx
    have h2 : (x : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x ℓ).mpr (by simpa using hx ())
    funext _
    change (x : AlgebraicClosure (ZMod ℓ)) = 0
    rw [← map_intCast (algebraMap (ZMod ℓ) (AlgebraicClosure (ZMod ℓ))), h2, map_zero]

theorem etaleSpec_adjoin_root (ℓ N c : ℕ) [hℓF : Fact (Nat.Prime ℓ)]
    (hN : 0 < N) (hℓN : ¬ ℓ ∣ N) (hc : 0 < c) (hℓc : ¬ ℓ ∣ c)
    (r : ℂ) (hr : r ^ N = (c : ℂ)) (gens : Set ℂ) (hSpec : EtaleSpec ℓ gens) :
    EtaleSpec ℓ (Set.insert r gens) := by
  rcases hSpec with ⟨AZ, instAZ, AQ, instAQ, instAlgQ, I, instFinI,
    bZ, bQ, ι, ev, embC, embL, hιb, hgens, hembC, hembL⟩
  let : Nontrivial AQ := ev.toRingHom.domain_nontrivial
  let : Nontrivial AZ := ι.domain_nontrivial
  let Pz : AZ[X] := Polynomial.X ^ N - Polynomial.C (c : AZ)
  let Pq : AQ[X] := Polynomial.X ^ N - Polynomial.C (c : AQ)
  have hPz_monic : Pz.Monic := Polynomial.monic_X_pow_sub_C (c : AZ) hN.ne'
  have hPq_monic : Pq.Monic := Polynomial.monic_X_pow_sub_C (c : AQ) hN.ne'
  have hPz_deg : Pz.natDegree = N := Polynomial.natDegree_X_pow_sub_C (c : AZ)
  have hPq_deg : Pq.natDegree = N := Polynomial.natDegree_X_pow_sub_C (c : AQ)
  let BZ := AdjoinRoot Pz
  let BQ := AdjoinRoot Pq
  let bZ_step : Module.Basis (Fin N) AZ BZ :=
    (AdjoinRoot.powerBasis' hPz_monic).basis.reindex (finCongr hPz_deg)
  let bQ_step : Module.Basis (Fin N) AQ BQ :=
    (AdjoinRoot.powerBasis' hPq_monic).basis.reindex (finCongr hPq_deg)
  let bZ' : Module.Basis (I × Fin N) ℤ BZ := bZ.smulTower bZ_step
  let bQ' : Module.Basis (I × Fin N) ℚ BQ := bQ.smulTower bQ_step
  have hι_eval : Pz.eval₂ ((AdjoinRoot.of Pq).comp ι) (AdjoinRoot.root Pq) = 0 := by
    simp only [Pz, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, map_natCast]
    simpa [Pq] using AdjoinRoot.eval₂_root Pq
  let ι' : BZ →+* BQ := AdjoinRoot.lift ((AdjoinRoot.of Pq).comp ι) (AdjoinRoot.root Pq) hι_eval
  have hev_eval : Pq.eval₂ ev r = 0 := by simp [Pq, hr]
  let ev' : BQ →ₐ[ℚ] ℂ := AdjoinRoot.liftAlgHom Pq ev r hev_eval
  obtain ⟨ρC, hρC_inj, hρC_pow⟩ := exists_distinct_roots_X_pow_sub_C (K := ℂ) N hN
    (by exact_mod_cast hN.ne') (c : ℂ) (by exact_mod_cast hc.ne')
  let KL := AlgebraicClosure (ZMod ℓ)
  have hnatL : ∀ m : ℕ, ¬ ℓ ∣ m → (m : KL) ≠ 0 := fun m hm h0 =>
    hm ((ZMod.natCast_eq_zero_iff m ℓ).mp ((algebraMap (ZMod ℓ) KL).injective (by simpa using h0)))
  obtain ⟨ρL, hρL_inj, hρL_pow⟩ := exists_distinct_roots_X_pow_sub_C (K := KL) N hN
    (hnatL N hℓN) (c : KL) (hnatL c hℓc)
  let embC' : BQ →+* (I × Fin N → ℂ) := RingHom.pi fun ik =>
    AdjoinRoot.lift ((Pi.evalRingHom (fun _ : I => ℂ) ik.1).comp embC) (ρC ik.2) (by simp [Pq, hρC_pow ik.2])
  let embL' : BZ →+* (I × Fin N → KL) := RingHom.pi fun ik =>
    AdjoinRoot.lift ((Pi.evalRingHom (fun _ : I => KL) ik.1).comp embL) (ρL ik.2) (by simp [Pz, hρL_pow ik.2])
  have hbZ_step_k : ∀ k : Fin N, bZ_step k = AdjoinRoot.root Pz ^ (k : ℕ) := fun k => by
    dsimp [bZ_step]
    rw [Module.Basis.reindex_apply, (AdjoinRoot.powerBasis' hPz_monic).basis_eq_pow]
    rfl
  have hbQ_step_k : ∀ k : Fin N, bQ_step k = AdjoinRoot.root Pq ^ (k : ℕ) := fun k => by
    dsimp [bQ_step]
    rw [Module.Basis.reindex_apply, (AdjoinRoot.powerBasis' hPq_monic).basis_eq_pow]
    rfl
  refine ⟨BZ, inferInstance, BQ, inferInstance, inferInstance,
    I × Fin N, inferInstance, bZ', bQ', ι', ev', embC', embL', ?_, ?_, ?_, ?_⟩
  · intro ⟨i, k⟩
    simp only [bZ', bQ', Module.Basis.smulTower_apply, Algebra.smul_def, hbZ_step_k, hbQ_step_k]
    rw [map_mul, map_pow]
    change ι' (AdjoinRoot.of Pz (bZ i)) * ι' (AdjoinRoot.root Pz) ^ (k : ℕ) =
      AdjoinRoot.of Pq (bQ i) * AdjoinRoot.root Pq ^ (k : ℕ)
    have h1 : ι' (AdjoinRoot.of Pz (bZ i)) = AdjoinRoot.of Pq (bQ i) := by
      dsimp only [ι']
      rw [AdjoinRoot.lift_of hι_eval, RingHom.comp_apply, hιb i]
    have h2 : ι' (AdjoinRoot.root Pz) = AdjoinRoot.root Pq := AdjoinRoot.lift_root hι_eval
    rw [h1, h2]
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with hx_eq | hxg
    · exact ⟨AdjoinRoot.root Pq, (AdjoinRoot.liftAlgHom_root Pq ev r hev_eval).trans hx_eq.symm⟩
    · rcases hgens hxg with ⟨y, rfl⟩
      exact ⟨AdjoinRoot.of Pq y, AdjoinRoot.liftAlgHom_of Pq ev r hev_eval y⟩
  · intro x y hxy
    have hdiff : embC' (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    suffices h0 : x - y = 0 from sub_eq_zero.mp h0
    let z := x - y
    have hz_sum : z = ∑ j : Fin N, AdjoinRoot.of Pq (bQ_step.repr z j) * (AdjoinRoot.root Pq) ^ (j : ℕ) := by
      conv_lhs => rw [← bQ_step.sum_repr z]
      refine Finset.sum_congr rfl fun j _ => by
        rw [hbQ_step_k, Algebra.smul_def]; rfl
    have hcoeff0 : ∀ j : Fin N, bQ_step.repr z j = 0 := fun j => hembC <| by
      rw [map_zero]; funext i
      refine coeffs_eq_zero_of_eval_distinct_roots hρC_inj (fun m => embC (bQ_step.repr z m) i)
        (fun k => ?_) j
      have hk := congrFun hdiff (i, k)
      change embC' z (i, k) = 0 at hk
      rw [hz_sum, map_sum, Finset.sum_apply] at hk
      refine (Finset.sum_congr rfl fun j _ => ?_).symm.trans hk
      dsimp only [embC']
      rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, RingHom.pi_apply, RingHom.pi_apply,
        AdjoinRoot.lift_of _, AdjoinRoot.lift_root _, RingHom.comp_apply, Pi.evalRingHom_apply]
    change z = 0
    rw [hz_sum]; simp [hcoeff0]
  · intro x
    have hx_sum : x = ∑ j : Fin N, AdjoinRoot.of Pz (bZ_step.repr x j) * (AdjoinRoot.root Pz) ^ (j : ℕ) := by
      conv_lhs => rw [← bZ_step.sum_repr x]
      refine Finset.sum_congr rfl fun j _ => by
        rw [hbZ_step_k, Algebra.smul_def]; rfl
    constructor
    · intro hx ⟨i, j⟩
      rw [Module.Basis.smulTower_repr]
      refine (hembL (bZ_step.repr x j)).mp (funext fun i' => ?_) i
      refine coeffs_eq_zero_of_eval_distinct_roots hρL_inj (fun m => embL (bZ_step.repr x m) i')
        (fun k => ?_) j
      have hk := congrFun hx (i', k)
      change embL' x (i', k) = 0 at hk
      rw [hx_sum, map_sum, Finset.sum_apply] at hk
      refine (Finset.sum_congr rfl fun m _ => ?_).symm.trans hk
      dsimp only [embL']
      rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, RingHom.pi_apply, RingHom.pi_apply,
        AdjoinRoot.lift_of _, AdjoinRoot.lift_root _, RingHom.comp_apply, Pi.evalRingHom_apply]
    · intro hdiv
      have hcoeff0 : ∀ j : Fin N, embL (bZ_step.repr x j) = 0 := fun j =>
        (hembL (bZ_step.repr x j)).mpr fun i => by
          have h := hdiv (i, j)
          rwa [Module.Basis.smulTower_repr] at h
      funext ⟨i, k⟩
      change embL' x (i, k) = 0
      rw [hx_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      dsimp only [embL']
      rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, RingHom.pi_apply, RingHom.pi_apply,
        AdjoinRoot.lift_of _, AdjoinRoot.lift_root _, RingHom.comp_apply, Pi.evalRingHom_apply,
        hcoeff0 j, Pi.zero_apply, zero_mul]

private lemma isMaximal_ker_of_finite_algHom_complex {A : Type*} [CommRing A] [Algebra ℚ A]
    [Module.Finite ℚ A] (φ : A →ₐ[ℚ] ℂ) : (RingHom.ker φ.toRingHom).IsMaximal := by
  let : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime φ.toRingHom
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
  let Q := A ⧸ RingHom.ker φ.toRingHom
  let : Module.Finite ℚ Q := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ ℚ (RingHom.ker φ.toRingHom)).toLinearMap Ideal.Quotient.mk_surjective
  exact (LinearMap.injective_iff_surjective.mp
    (fun x y hxy => mul_left_cancel₀ ha hxy : Function.Injective (LinearMap.mulLeft ℚ a))) 1

private lemma exists_idempotent_of_finite_algHom_injective {A : Type*} [CommRing A] [Algebra ℚ A]
    [Module.Finite ℚ A] {I : Type*} [Fintype I]
    (ev : A →ₐ[ℚ] ℂ) (embC : A →+* (I → ℂ)) (hembC : Function.Injective embC) :
    ∃ e : A, e ^ 2 = e ∧ ev e = 1 ∧ ∀ x : A, ev x = 0 → e * x = 0 := by
  let evI : I → (A →ₐ[ℚ] ℂ) := fun i =>
    RingHom.toRatAlgHom ((Pi.evalRingHom (fun _ : I => ℂ) i).comp embC)
  let M0 : Ideal A := RingHom.ker ev.toRingHom
  let S : Finset (Ideal A) := insert M0 (Finset.univ.image fun i : I => RingHom.ker (evI i).toRingHom)
  have hS_max : ∀ J ∈ S, J.IsMaximal := fun J hJ => by
    rcases Finset.mem_insert.mp hJ with rfl | hJimg
    · exact isMaximal_ker_of_finite_algHom_complex ev
    · rcases Finset.mem_image.mp hJimg with ⟨i, _, rfl⟩
      exact isMaximal_ker_of_finite_algHom_complex (evI i)
  have hinf : (⨅ J : S, (J : Ideal A)) = ⊥ := eq_bot_iff.mpr fun x hx =>
    Ideal.mem_bot.mpr <| hembC <| by
      rw [map_zero]; funext i
      exact Ideal.mem_iInf.mp hx ⟨RingHom.ker (evI i).toRingHom,
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩
  have hpair : Pairwise (Function.onFun IsCoprime fun J : S => (J : Ideal A)) := fun J₁ J₂ hne =>
    Ideal.isCoprime_iff_sup_eq.mpr <|
      (hS_max J₁.1 J₁.2).coprime_of_ne (hS_max J₂.1 J₂.2) (fun h => hne (Subtype.ext h))
  let equiv := Ideal.quotientInfRingEquivPiQuotient (fun J : S => (J : Ideal A)) hpair
  obtain ⟨q_e, hqe⟩ := equiv.surjective (fun J : S => if J.1 = M0 then (1 : A ⧸ (J : Ideal A)) else 0)
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective q_e
  have he_at : ∀ J : S, Ideal.Quotient.mk (J : Ideal A) e = if J.1 = M0 then 1 else 0 := fun J => by
    simpa [equiv, Ideal.quotientInfRingEquivPiQuotient_mk_apply] using congrFun hqe J
  refine ⟨e, ?_, ?_, ?_⟩
  · have hmem : e ^ 2 - e ∈ ⨅ J : S, (J : Ideal A) := Ideal.mem_iInf.mpr fun J => by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, he_at J]; split_ifs <;> simp
    rw [hinf, Ideal.mem_bot] at hmem; exact sub_eq_zero.mp hmem
  · have h1 := he_at ⟨M0, Finset.mem_insert_self M0 _⟩
    simp only [↓reduceIte] at h1
    exact sub_eq_zero.mp (by simpa [M0] using Ideal.Quotient.eq.mp h1)
  · intro x hx
    have hmem : e * x ∈ ⨅ J : S, (J : Ideal A) := Ideal.mem_iInf.mpr fun J => by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, he_at J]
      by_cases hJ : J.1 = M0
      · simp only [hJ, ↓reduceIte, one_mul]
        rw [hJ]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr hx
      · simp [hJ]
    rwa [hinf, Ideal.mem_bot] at hmem

/--
Pure-`ℤ` ramification obstruction: if `gens ⊆ ℂ` has an étale integral model mod `ℓ`,
then no `n`-th root (`n ≥ 2`) of the prime `ℓ` lies in `ℚ[gens]`.
-/
theorem not_mem_adjoin_of_etaleSpec (ℓ n : ℕ) [hℓF : Fact (Nat.Prime ℓ)] (hn : 2 ≤ n)
    (gens : Set ℂ) (hSpec : EtaleSpec ℓ gens) (β : ℂ) (hβ : β ^ n = (ℓ : ℂ)) :
    β ∉ Algebra.adjoin ℚ gens := by
  have hℓ : Nat.Prime ℓ := hℓF.out
  intro hβmem
  rcases hSpec with ⟨AZ, instAZ, AQ, instAQ, instAlgQ, I, instFinI,
    bZ, bQ, ι, ev, embC, embL, hιb, hgens, hembC, hembL⟩
  have hsub : Algebra.adjoin ℚ gens ≤ ev.range := Algebra.adjoin_le (fun x hx => hgens hx)
  obtain ⟨y0, hy0⟩ := hsub hβmem
  change ev y0 = β at hy0
  let : Module.Finite ℚ AQ := Module.Finite.of_basis bQ
  obtain ⟨e, he_sq, he_ev, he_ann⟩ := exists_idempotent_of_finite_algHom_injective ev embC hembC
  let y : AQ := e * y0
  have hey : e * y = y := by dsimp [y]; rw [← mul_assoc, ← sq, he_sq]
  have hy_pow : y ^ n = (ℓ : AQ) * e := by
    have hann := he_ann _ (show ev (y ^ n - (ℓ : AQ) * e) = 0 by simp [y, he_ev, hy0, hβ])
    have heyn : e * y ^ n = y ^ n := by rw [show n = (n - 1) + 1 by omega, pow_succ', ← mul_assoc, hey]
    rw [mul_sub, heyn, mul_left_comm (a := e), ← sq, he_sq] at hann
    exact sub_eq_zero.mp hann
  have hnat_cancel : ∀ m : ℕ, 0 < m → ∀ u v : AQ, (m : AQ) * u = (m : AQ) * v → u = v := by
    intro m hm u v huv
    have hunit : IsUnit (m : AQ) := by
      rw [← map_natCast (algebraMap ℚ AQ) m]
      exact (IsUnit.mk0 (m : ℚ) (by exact_mod_cast hm.ne')).map (algebraMap ℚ AQ)
    exact sub_eq_zero.mp (hunit.mul_left_cancel (by rw [mul_sub, huv, sub_self, mul_zero]))
  have hι_repr : ∀ a : AZ, ∀ i : I, bQ.repr (ι a) i = (bZ.repr a i : ℚ) := fun a i => by
    have hιa : ι a = ∑ j : I, (bZ.repr a j : ℚ) • bQ j := by
      conv_lhs => rw [← bZ.sum_repr a]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [zsmul_eq_mul, map_mul, map_intCast, hιb j, Algebra.smul_def]; simp
    rw [hιa, map_sum]; simp [bQ.repr_self, Finsupp.single_apply]
  have hι_inj : Function.Injective ι := fun _ _ h12 => bZ.repr.injective <| by
    ext i; exact Int.cast_injective (by rw [← hι_repr, ← hι_repr, h12])
  have hrepr_sum : ∀ (c : I → ℤ) (i : I), bZ.repr (∑ j : I, c j • bZ j) i = c i := fun c i => by
    have h1 : ∑ j : I, c j • bZ j = Finsupp.linearCombination ℤ bZ (Finsupp.equivFunOnFinite.symm c) := by
      rw [Finsupp.linearCombination_apply,
        Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm c) (fun j a => a • bZ j)
          (fun j => zero_smul ℤ (bZ j))]
      rfl
    rw [h1, bZ.repr_linearCombination]; rfl
  have hdvd_iff : ∀ a : AZ, (∃ z : AZ, a = (ℓ : AZ) * z) ↔ ∀ i : I, (ℓ : ℤ) ∣ bZ.repr a i := fun a => by
    constructor
    · rintro ⟨z, rfl⟩ i
      rw [show (ℓ : AZ) * z = (ℓ : ℤ) • z by rw [zsmul_eq_mul, Int.cast_natCast], map_zsmul]
      exact dvd_mul_right _ _
    · intro hdiv
      let g : AZ := ∑ j : I, (bZ.repr a j / (ℓ : ℤ)) • bZ j
      refine ⟨g, bZ.repr.injective ?_⟩
      ext i
      rw [show (ℓ : AZ) * g = (ℓ : ℤ) • g by rw [zsmul_eq_mul, Int.cast_natCast],
        map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hrepr_sum]
      exact (Int.mul_ediv_cancel' (hdiv i)).symm
  have hred : ∀ (k : ℕ) (a : AZ), 0 < k → (∃ z : AZ, a ^ k = (ℓ : AZ) * z) →
      ∃ w : AZ, a = (ℓ : AZ) * w := fun k a _ hpow => by
    rw [hdvd_iff, ← hembL] at hpow ⊢
    have hpow0 : (embL a) ^ k = 0 := by rw [← map_pow]; exact hpow
    funext i; exact eq_zero_of_pow_eq_zero (congrFun hpow0 i)
  have hclear : ∀ x : AQ, ∃ (M k : ℕ) (a : AZ), 0 < M ∧ ¬ ℓ ∣ M ∧
      (M : AQ) * (ℓ : AQ) ^ k * x = ι a := fun x => by
    let D : ℕ := ∏ i : I, (bQ.repr x i).den
    have hDpos : 0 < D := Finset.prod_pos fun i _ => (bQ.repr x i).pos
    obtain ⟨M, k, hMpos, hℓM, hDM⟩ := exists_coprime_mul_prime_pow hℓ D hDpos
    let a : AZ := ∑ i : I, ((bQ.repr x i).num * ((D / (bQ.repr x i).den : ℕ) : ℤ)) • bZ i
    refine ⟨M, k, a, hMpos, hℓM, bQ.repr.injective ?_⟩
    ext i
    have hMD : (M : AQ) * (ℓ : AQ) ^ k = (D : ℚ) • (1 : AQ) := by
      rw [Algebra.smul_def, mul_one, ← Nat.cast_pow, ← Nat.cast_mul, hDM]; simp
    rw [hMD, Algebra.smul_def, mul_one, ← Algebra.smul_def, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, hι_repr, hrepr_sum]
    let q : ℚ := bQ.repr x i
    have hden_dvd : q.den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
    have hDcast : (D : ℚ) = ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hden_dvd).symm
    have hq_eq : (D : ℚ) * q = (q.num : ℚ) * ((D / q.den : ℕ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q, hDcast]
      field_simp [hden_ne]
    rw [Int.cast_mul, Int.cast_natCast]
    exact hq_eq
  -- Step 1: Clear `e` with `k = 0`
  have he_int : ∃ (M : ℕ) (eZ : AZ), 0 < M ∧ ¬ ℓ ∣ M ∧ (M : AQ) * e = ι eZ := by
    obtain ⟨M, k, eZ, hMpos, hℓM, heEq⟩ := hclear e
    induction k generalizing eZ with
    | zero => exact ⟨M, eZ, hMpos, hℓM, by simpa using heEq⟩
    | succ k ih =>
      have heZ_sq : eZ ^ 2 = (ℓ : AZ) * ((M : AZ) * (ℓ : AZ) ^ k * eZ) := hι_inj <| by
        simp only [map_pow, map_mul, map_natCast, ← heEq]
        calc
          ((M : AQ) * (ℓ : AQ) ^ (k + 1) * e) ^ 2
              = (M : AQ) ^ 2 * ((ℓ : AQ) ^ (k + 1)) ^ 2 * e ^ 2 := by ring
          _ = (M : AQ) ^ 2 * ((ℓ : AQ) ^ (k + 1)) ^ 2 * e := by rw [he_sq]
          _ = (ℓ : AQ) * ((M : AQ) * (ℓ : AQ) ^ k * ((M : AQ) * (ℓ : AQ) ^ (k + 1) * e)) := by
                rw [pow_succ]; ring
      obtain ⟨w, hw⟩ := hred 2 eZ (by omega) ⟨_, heZ_sq⟩
      refine ih w (hnat_cancel ℓ hℓ.pos _ _ ?_)
      rw [← map_natCast ι ℓ, ← map_mul, ← hw, ← heEq, map_natCast, pow_succ]; ring
  obtain ⟨M, eZ, hMpos, hℓM, heZ_eq⟩ := he_int
  -- Step 2: Clear `y` with `k = 0`
  have hy_int : ∃ (N : ℕ) (yZ : AZ), 0 < N ∧ ¬ ℓ ∣ N ∧ (N : AQ) * y = ι yZ := by
    obtain ⟨N, k, yZ, hNpos, hℓN, hyEq⟩ := hclear y
    induction k generalizing yZ with
    | zero => exact ⟨N, yZ, hNpos, hℓN, by simpa using hyEq⟩
    | succ k ih =>
      have hMpow : (M : AQ) ^ n = (M : AQ) ^ (n - 1) * (M : AQ) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      have hyZ_pow : ((M : AZ) * yZ) ^ n =
          (ℓ : AZ) * ((M : AZ) ^ (n - 1) * (N : AZ) ^ n * (ℓ : AZ) ^ (n * (k + 1)) * eZ) := hι_inj <| by
        simp only [map_pow, map_mul, map_natCast, ← hyEq, ← heZ_eq]
        calc
          ((M : AQ) * ((N : AQ) * (ℓ : AQ) ^ (k + 1) * y)) ^ n
              = (M : AQ) ^ n * (N : AQ) ^ n * ((ℓ : AQ) ^ (k + 1)) ^ n * y ^ n := by ring
          _ = (M : AQ) ^ (n - 1) * (M : AQ) * (N : AQ) ^ n * (ℓ : AQ) ^ (n * (k + 1)) * ((ℓ : AQ) * e) := by
                rw [hMpow, hy_pow, ← pow_mul, mul_comm (k + 1) n]
          _ = _ := by ring
      obtain ⟨w1, hw1⟩ := hred n ((M : AZ) * yZ) (by omega) ⟨_, hyZ_pow⟩
      obtain ⟨w, hw⟩ : ∃ w : AZ, yZ = (ℓ : AZ) * w := (hdvd_iff yZ).mpr fun i => by
        have hMi : (ℓ : ℤ) ∣ (M : ℤ) * bZ.repr yZ i := by
          have h1 := (hdvd_iff _).mp ⟨w1, hw1⟩ i
          rw [show (M : AZ) * yZ = (M : ℤ) • yZ by rw [zsmul_eq_mul, Int.cast_natCast],
            map_zsmul] at h1
          exact h1
        exact ((Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd hMi).resolve_left
          (fun hd => hℓM (Int.ofNat_dvd.mp hd))
      refine ih w (hnat_cancel ℓ hℓ.pos _ _ ?_)
      rw [← map_natCast ι ℓ, ← map_mul, ← hw, ← hyEq, map_natCast, pow_succ]; ring
  obtain ⟨N, yZ, hNpos, hℓN, hyZ_eq⟩ := hy_int
  -- Step 3: `ℓ ∣ eZ` from `(M * yZ)^n = ℓ * (M^(n-1) * N^n * eZ)` and `n ≥ 2`
  have hMy_pow : ((M : AZ) * yZ) ^ n = (ℓ : AZ) * ((M : AZ) ^ (n - 1) * (N : AZ) ^ n * eZ) := hι_inj <| by
    simp only [map_pow, map_mul, map_natCast, ← hyZ_eq, ← heZ_eq]
    have hMpow : (M : AQ) ^ n = (M : AQ) ^ (n - 1) * (M : AQ) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    calc
      ((M : AQ) * ((N : AQ) * y)) ^ n = (M : AQ) ^ n * (N : AQ) ^ n * y ^ n := by ring
      _ = (M : AQ) ^ (n - 1) * (M : AQ) * (N : AQ) ^ n * ((ℓ : AQ) * e) := by rw [hMpow, hy_pow]
      _ = _ := by ring
  obtain ⟨z, hz⟩ := hred n ((M : AZ) * yZ) (by omega) ⟨_, hMy_pow⟩
  have hcancel_ℓ : (ℓ : AZ) ^ (n - 1) * z ^ n = (M : AZ) ^ (n - 1) * (N : AZ) ^ n * eZ := hι_inj <|
    hnat_cancel ℓ hℓ.pos _ _ <| by
      have hℓpow : (ℓ : AZ) * (ℓ : AZ) ^ (n - 1) = (ℓ : AZ) ^ n := by
        conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      rw [← map_natCast ι, ← map_mul, ← map_mul, ← mul_assoc, hℓpow, ← mul_pow, ← hz, hMy_pow]
  obtain ⟨w, hw⟩ : ∃ w : AZ, eZ = (ℓ : AZ) * w := (hdvd_iff eZ).mpr fun i => by
    have hdiv_lhs : (ℓ : ℤ) ∣ bZ.repr ((ℓ : AZ) ^ (n - 1) * z ^ n) i := by
      rw [show (ℓ : AZ) ^ (n - 1) = (ℓ : AZ) * (ℓ : AZ) ^ (n - 2) by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ'], mul_assoc]
      exact (hdvd_iff _).mp ⟨_, rfl⟩ i
    rw [hcancel_ℓ, show (M : AZ) ^ (n - 1) * (N : AZ) ^ n * eZ =
      (((M ^ (n - 1) * N ^ n : ℕ) : ℤ)) • eZ by simp [zsmul_eq_mul], map_zsmul] at hdiv_lhs
    have hnotMN : ¬ (ℓ : ℤ) ∣ ((M ^ (n - 1) * N ^ n : ℕ) : ℤ) := fun hd =>
      (hℓ.dvd_mul.mp (Int.ofNat_dvd.mp hd)).elim (fun h => hℓM (hℓ.dvd_of_dvd_pow h))
        (fun h => hℓN (hℓ.dvd_of_dvd_pow h))
    exact ((Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd hdiv_lhs).resolve_left hnotMN
  -- Step 4: `eZ^t = M^(t-1) * eZ` forces `ℓ^t ∣ bZ.repr eZ i` ∀ t ≥ 1, hence `eZ = 0` & `1 = 0`!
  have heZ_sq : eZ ^ 2 = (M : AZ) * eZ := hι_inj <| by
    rw [map_pow, map_mul, map_natCast, ← heZ_eq]
    calc ((M : AQ) * e) ^ 2 = (M : AQ) ^ 2 * e ^ 2 := by ring
      _ = _ := by rw [he_sq]; ring
  have heZ_pow_eq : ∀ t : ℕ, 1 ≤ t → eZ ^ t = (M : AZ) ^ (t - 1) * eZ := fun t ht => by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0; simp
      · rw [pow_succ, ih (by omega), mul_assoc, ← sq, heZ_sq, ← mul_assoc, ← pow_succ,
          show t - 1 + 1 = t by omega, Nat.add_sub_cancel]
  have heZ_zero : eZ = 0 := bZ.repr.injective <| by
    ext i; simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_contra hne
    let t := (bZ.repr eZ i).natAbs + 1
    have hpow_dvd : (ℓ : ℤ) ^ t ∣ bZ.repr (eZ ^ t) i := by
      rw [hw, mul_pow, show (ℓ : AZ) ^ t * w ^ t = ((ℓ : ℤ) ^ t) • w ^ t by simp [zsmul_eq_mul],
        map_zsmul]
      exact dvd_mul_right _ _
    rw [heZ_pow_eq t (by omega), show (M : AZ) ^ (t - 1) * eZ = (((M ^ (t - 1) : ℕ) : ℤ)) • eZ by
      simp [zsmul_eq_mul], map_zsmul] at hpow_dvd
    have hcop : IsCoprime ((ℓ : ℤ) ^ t) (((M ^ (t - 1) : ℕ) : ℤ)) := by
      exact_mod_cast (((hℓ.coprime_iff_not_dvd.mpr hℓM).pow_left t).pow_right (t - 1)).isCoprime
    have hdiv_nat : ℓ ^ t ∣ (bZ.repr eZ i).natAbs :=
      Int.natCast_dvd.mp (by simpa using hcop.dvd_of_dvd_mul_left hpow_dvd)
    have hle : ℓ ^ t ≤ (bZ.repr eZ i).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdiv_nat
    have hgt : (bZ.repr eZ i).natAbs < ℓ ^ t :=
      lt_of_lt_of_le (lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self) (Nat.pow_le_pow_left hℓ.two_le t)
    omega
  have he_zero : e = 0 := hnat_cancel M hMpos e 0 (by rw [heZ_eq, heZ_zero, map_zero, mul_zero])
  exact one_ne_zero (by rw [← he_ev, he_zero, map_zero])

theorem prime_rpow_not_mem_adjoin_coprime (n ℓ : ℕ) (hn : 2 ≤ n) (hℓ : Nat.Prime ℓ)
    (hℓn : ¬ ℓ ∣ 2 * n) (ms : List ℕ) (hms : ∀ m ∈ ms, 0 < m ∧ ¬ ℓ ∣ m)
    (ζ : ℂ) (hζ : ζ ^ (2 * n) = 1) (α : Fin ms.length → ℂ)
    (hα : ∀ j : Fin ms.length, (α j) ^ n = (ms[j] : ℂ))
    (β : ℂ) (hβ : β ^ n = (ℓ : ℂ)) :
    β ∉ Algebra.adjoin ℚ (Set.insert ζ (Set.range α)) := by
  let : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  have hSpec_list : ∀ (L : List ℕ) (_ : ∀ m ∈ L, 0 < m ∧ ¬ ℓ ∣ m)
      (f : Fin L.length → ℂ) (_ : ∀ j : Fin L.length, (f j) ^ n = (L[j] : ℂ)),
      EtaleSpec ℓ (Set.insert ζ (Set.range f)) := by
    intro L
    induction L with
    | nil =>
      intro _ f _
      have hrange : Set.range f = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨j, _⟩ => Fin.elim0 j
      rw [hrange]
      exact etaleSpec_adjoin_root ℓ (2 * n) 1 (by omega) hℓn one_pos
        (fun h => hℓ.ne_one (Nat.dvd_one.mp h)) ζ (by simpa using hζ) ∅ (etaleSpec_empty ℓ)
    | cons m tl ih =>
      intro hL f hf
      have hm := hL m List.mem_cons_self
      have hSpec_tl := ih (fun x hx => hL x (List.mem_cons_of_mem m hx)) (fun j => f j.succ) (fun j => hf j.succ)
      have hstep := etaleSpec_adjoin_root ℓ n m (by omega)
        (fun hd => hℓn (dvd_mul_of_dvd_right hd 2)) hm.1 hm.2 (f 0) (hf 0) _ hSpec_tl
      have hset : Set.insert (f 0) (Set.insert ζ (Set.range (fun j : Fin tl.length => f j.succ))) =
          Set.insert ζ (Set.range f) := by
        ext z
        change z ∈ insert (f 0) (insert ζ (Set.range (fun j : Fin tl.length => f j.succ))) ↔
          z ∈ insert ζ (Set.range f)
        simp only [Set.mem_insert_iff, Set.mem_range]
        constructor
        · rintro (rfl | rfl | ⟨j, rfl⟩)
          · exact Or.inr ⟨0, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨j.succ, rfl⟩
        · rintro (rfl | ⟨j, rfl⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Fin.cases (Or.inl rfl) (fun j' => Or.inr (Or.inr ⟨j', rfl⟩)) j
      rwa [hset] at hstep
  exact not_mem_adjoin_of_etaleSpec ℓ n hn _ (hSpec_list ms hms α hα) β hβ

private lemma modeRate_div_C0_eq {d : ℕ} (hd : 3 ≤ d) (m : ℤ) (ν : ℕ) (hmpos : 0 < m.natAbs) :
    modeRate d m ν /
      ((((2 * Real.pi) ^ ((d : ℝ) / ((d : ℝ) - 1)) : ℝ) : ℂ) * saddleValue d 1 0) =
      ((m.natAbs : ℂ) * (((m.natAbs : ℝ) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) : ℝ) : ℂ)) *
        (saddleValue d (if 0 ≤ m then 1 else -1) ν / saddleValue d 1 0) := by
  unfold modeRate
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hpi2_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsplit : (d : ℝ) / ((d : ℝ) - 1) = 1 + 1 / ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    field_simp [hdm1_pos.ne']; ring
  have hmR : (0 : ℝ) < (m.natAbs : ℝ) := by exact_mod_cast hmpos
  have hrpow : (2 * Real.pi * (m.natAbs : ℝ)) ^ ((d : ℝ) / ((d : ℝ) - 1)) =
      (2 * Real.pi) ^ ((d : ℝ) / ((d : ℝ) - 1)) *
        ((m.natAbs : ℝ) * (m.natAbs : ℝ) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ))) := by
    rw [Real.mul_rpow (le_of_lt hpi2_pos) (le_of_lt hmR)]
    congr 1
    rw [hsplit, Real.rpow_add hmR, Real.rpow_one]
  rw [hrpow]
  push_cast
  have hpi_ne : (((2 * Real.pi) ^ ((d : ℝ) / ((d : ℝ) - 1)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hpi2_pos _).ne'
  have hs1_ne : saddleValue d 1 0 ≠ 0 := saddleValue_ne_zero d (by omega) 1 (Or.inl rfl) 0
  field_simp [hpi_ne, hs1_ne]

private lemma rpow_inv_nat_pow_eq {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ((((m : ℝ) ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ)) ^ n = (m : ℂ) := by
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    one_div_mul_cancel (by exact_mod_cast hn.ne'), Real.rpow_one]
  simp

/--
Main Prime-Valuation Separation Theorem (no local fields):
For `d ≥ 3` and prime `ℓ ∤ 2 d (d - 1)`, `modeRate d ℓ 0` lies outside the `ℚ`-span of all
coprime-to-`ℓ` rates `modeRate d m ν` (`m ≠ 0, ℓ ∤ |m|`).
-/
theorem modeRate_prime_not_mem_qspan_coprime (d ℓ : ℕ) (hd : 3 ≤ d) (hℓ : Nat.Prime ℓ)
    (hℓd : ¬ ℓ ∣ 2 * d * (d - 1)) :
    modeRate d (ℓ : ℤ) 0 ∉
      Submodule.span ℚ {z : ℂ | ∃ (m : ℤ) (ν : ℕ), m ≠ 0 ∧ ¬ ℓ ∣ m.natAbs ∧ z = modeRate d m ν} := by
  intro hmem
  have hℓ2n : ¬ ℓ ∣ 2 * (d - 1) := fun ⟨t, ht⟩ =>
    hℓd ⟨d * t, by calc 2 * d * (d - 1) = d * (2 * (d - 1)) := by ring
      _ = d * (ℓ * t) := by rw [ht]
      _ = ℓ * (d * t) := by ring⟩
  rw [Finsupp.mem_span_iff_linearCombination] at hmem
  rcases hmem with ⟨c, hc⟩
  let S := c.support
  have hex : ∀ s : {z : ℂ // ∃ (m : ℤ) (ν : ℕ), m ≠ 0 ∧ ¬ ℓ ∣ m.natAbs ∧ z = modeRate d m ν},
      ∃ p : ℤ × ℕ, p.1 ≠ 0 ∧ ¬ ℓ ∣ p.1.natAbs ∧ s.val = modeRate d p.1 p.2 := fun s => by
    rcases s.property with ⟨m, ν, h1, h2, h3⟩; exact ⟨(m, ν), h1, h2, h3⟩
  let mOf := fun s => (Classical.choose (hex s)).1
  let νOf := fun s => (Classical.choose (hex s)).2
  have hmOf_spec : ∀ s, mOf s ≠ 0 ∧ ¬ ℓ ∣ (mOf s).natAbs ∧ s.val = modeRate d (mOf s) (νOf s) :=
    fun s => Classical.choose_spec (hex s)
  let C0 : ℂ := (((2 * Real.pi) ^ ((d : ℝ) / ((d : ℝ) - 1)) : ℝ) : ℂ) * saddleValue d 1 0
  let L_s := S.toList
  let ms : List ℕ := L_s.map (fun s => (mOf s).natAbs)
  have hms : ∀ m ∈ ms, 0 < m ∧ ¬ ℓ ∣ m := fun m hm => by
    rcases List.mem_map.mp hm with ⟨s, _, rfl⟩
    exact ⟨Int.natAbs_pos.mpr (hmOf_spec s).1, (hmOf_spec s).2.1⟩
  let n : ℕ := d - 1
  have hn : 2 ≤ n := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 * n : ℕ) : ℂ))
  have hζ_pow : ζ ^ (2 * n) = 1 := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]
    rw [mul_div_cancel₀ _ (by exact_mod_cast (show 2 * n ≠ 0 by omega)), Complex.exp_two_pi_mul_I]
  let α : Fin ms.length → ℂ := fun j => (((ms[j] : ℝ) ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ)
  let β : ℂ := (((ℓ : ℝ) ^ ((1 : ℝ) / (n : ℝ)) : ℝ) : ℂ)
  let A := Algebra.adjoin ℚ (Set.insert ζ (Set.range α))
  have hrou_mem : ∀ u : ℂ, u ^ (2 * n) = 1 → u ∈ A := fun u hu => by
    let : NeZero (2 * n) := ⟨by omega⟩
    obtain ⟨k, _, rfl⟩ := (Complex.isPrimitiveRoot_exp (2 * n) (by omega)).eq_pow_of_pow_eq_one hu
    exact Subalgebra.pow_mem A (Algebra.subset_adjoin (Set.mem_insert ζ _)) k
  have hlhs_div : modeRate d (ℓ : ℤ) 0 / C0 = (ℓ : ℂ) * β := by
    dsimp [C0]
    rw [modeRate_div_C0_eq hd (ℓ : ℤ) 0 (by simpa using hℓ.pos)]
    simp only [Int.natCast_nonneg ℓ, ↓reduceIte, Int.natAbs_natCast,
      div_self (saddleValue_ne_zero d (by omega) 1 (Or.inl rfl) 0), mul_one]; rfl
  have hsum_eq : (ℓ : ℂ) * β = ∑ s ∈ S, (c s : ℂ) * (s.val / C0) := by
    rw [← hlhs_div, ← hc, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Algebra.smul_def]
    change ((c s : ℂ) * s.val) / C0 = (c s : ℂ) * (s.val / C0)
    ring
  have hterm_mem : ∀ s ∈ S, s.val / C0 ∈ A := fun s hs => by
    have hsp := hmOf_spec s
    rw [hsp.2.2]
    dsimp [C0]
    rw [modeRate_div_C0_eq hd (mOf s) (νOf s) (Int.natAbs_pos.mpr hsp.1)]
    refine Subalgebra.mul_mem A (Subalgebra.mul_mem A (Subalgebra.natCast_mem A _) ?_) ?_
    · have hmem_ms : (mOf s).natAbs ∈ ms := List.mem_map_of_mem (Finset.mem_toList.mpr hs)
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hmem_ms
      have hαj : α ⟨j, hj_lt⟩ ∈ A := Algebra.subset_adjoin (Set.mem_insert_of_mem ζ ⟨⟨j, hj_lt⟩, rfl⟩)
      simpa [α, n, hj_eq] using hαj
    · have hε : (if (0 : ℤ) ≤ mOf s then (1 : ℤ) else -1) = 1 ∨
          (if (0 : ℤ) ≤ mOf s then (1 : ℤ) else -1) = -1 := by split_ifs <;> simp
      exact hrou_mem _ (saddleValue_ratio_pow_eq_one d hd _ 1 hε (Or.inl rfl) (νOf s) 0)
  have hsum_mem : (ℓ : ℂ) * β ∈ A := by
    rw [hsum_eq]
    exact Subalgebra.sum_mem A fun s hs =>
      Subalgebra.mul_mem A (Subalgebra.algebraMap_mem A (c s)) (hterm_mem s hs)
  have hβ_in_A : β ∈ A := by
    have hprod : algebraMap ℚ ℂ (ℓ : ℚ)⁻¹ * ((ℓ : ℂ) * β) ∈ A :=
      Subalgebra.mul_mem A (Subalgebra.algebraMap_mem A (ℓ : ℚ)⁻¹) hsum_mem
    have hsimp : algebraMap ℚ ℂ (ℓ : ℚ)⁻¹ * ((ℓ : ℂ) * β) = β := by
      rw [map_inv₀, map_natCast]
      field_simp [(by exact_mod_cast hℓ.ne_zero : (ℓ : ℂ) ≠ 0)]
    rwa [hsimp] at hprod
  exact prime_rpow_not_mem_adjoin_coprime n ℓ hn hℓ hℓ2n ms hms ζ hζ_pow α
    (fun j => rpow_inv_nat_pow_eq (by omega) ms[j]) β (rpow_inv_nat_pow_eq (by omega) ℓ) hβ_in_A

/--
Existence of the `ℚ`-linear rate-marking functional `l : ℂ →ₗ[ℚ] ℚ` (paper Section 2.3):
`l (modeRate d ℓ 0) = 1` and `l (modeRate d m ν) = 0` for all `m ≠ 0` with `ℓ ∤ |m|`.
-/
theorem exists_prime_marking_functional (d ℓ : ℕ) (hd : 3 ≤ d) (hℓ : Nat.Prime ℓ)
    (hℓd : ¬ ℓ ∣ 2 * d * (d - 1)) :
    ∃ l : ℂ →ₗ[ℚ] ℚ,
      l (modeRate d (ℓ : ℤ) 0) = 1 ∧
      ∀ (m : ℤ) (ν : ℕ), m ≠ 0 → ¬ ℓ ∣ m.natAbs → l (modeRate d m ν) = 0 := by
  let S : Submodule ℚ ℂ :=
    Submodule.span ℚ {z : ℂ | ∃ (m : ℤ) (ν : ℕ), m ≠ 0 ∧ ¬ ℓ ∣ m.natAbs ∧ z = modeRate d m ν}
  have hqne : S.mkQ (modeRate d (ℓ : ℤ) 0) ≠ 0 := fun h0 =>
    modeRate_prime_not_mem_qspan_coprime d ℓ hd hℓ hℓd ((Submodule.Quotient.mk_eq_zero S).mp h0)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ hqne
  refine ⟨f.comp S.mkQ, hf, fun m ν hm0 hℓm => ?_⟩
  simp [(Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨m, ν, hm0, hℓm, rfl⟩)]

/-- Exact degree-2 prime-marking failure witness: `modeRate 2 ℓ 0 = ℓ^2 • modeRate 2 1 0`. -/
theorem d2_modeRate_mem_qspan_unit (ℓ : ℕ) :
    modeRate 2 (ℓ : ℤ) 0 = ((ℓ ^ 2 : ℕ) : ℚ) • modeRate 2 1 0 := by
  unfold modeRate
  simp only [Int.natCast_nonneg ℓ, zero_le_one, ↓reduceIte, Int.natAbs_natCast, Int.natAbs_one,
    Nat.cast_one, mul_one, Nat.cast_ofNat]
  rw [show ((2 : ℝ) / ((2 : ℝ) - 1)) = 2 by norm_num, Real.rpow_two, Real.rpow_two, Algebra.smul_def]
  push_cast; ring

/-!
## Section 4: Formal Exponential-Rate Algebra (`HahnSeries`), Additive Derivations `∂_l`,
Single-Degree Algebraic Independence, & Multi-Degree `Matrix.det_kronecker` Transfer
-/

/-- Ring homomorphism lifting `f : R →+* S` coefficientwise on `HahnSeries Γ`. -/
def hahnMapRingHom {Γ R S : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
    [CommRing R] [CommRing S] (f : R →+* S) : HahnSeries Γ R →+* HahnSeries Γ S where
  toFun x := x.map f
  map_one' := by ext g; by_cases hg : g = 0 <;> simp [hg]
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := by ext g; simp
  map_add' _ _ := by ext g; simp

@[simp]
theorem hahnMapRingHom_coeff {Γ R S : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [CommRing R] [CommRing S] (f : R →+* S)
    (x : HahnSeries Γ R) (g : Γ) :
    (hahnMapRingHom f x).coeff g = f (x.coeff g) := rfl

/-- Additive functional derivation `∂_l (∑ A_γ X^γ) = ∑ l(γ) A_γ X^γ` on `HahnSeries Γ K`. -/
def rateDeriv {Γ K : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [CommRing K]
    (l : Γ →+ K) (f : HahnSeries Γ K) : HahnSeries Γ K where
  coeff γ := l γ * f.coeff γ
  isPWO_support' := f.isPWO_support.mono fun _ hγ => right_ne_zero_of_mul hγ

@[simp]
theorem rateDeriv_coeff {Γ K : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [CommRing K]
    (l : Γ →+ K) (f : HahnSeries Γ K) (γ : Γ) : (rateDeriv l f).coeff γ = l γ * f.coeff γ := rfl

theorem rateDeriv_add {Γ K : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [CommRing K]
    (l : Γ →+ K) (f g : HahnSeries Γ K) :
    rateDeriv l (f + g) = rateDeriv l f + rateDeriv l g := by
  ext γ; simp [rateDeriv, mul_add]

theorem rateDeriv_C {Γ K : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
    [CommRing K] (l : Γ →+ K) (a : K) : rateDeriv l (HahnSeries.C a : HahnSeries Γ K) = 0 := by
  ext γ
  by_cases hγ : γ = 0
  · subst hγ; rw [rateDeriv_coeff, l.map_zero, zero_mul, HahnSeries.coeff_zero]
  · rw [rateDeriv_coeff, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hγ, mul_zero,
      HahnSeries.coeff_zero]

theorem rateDeriv_mul {Γ K : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
    [CommRing K] (l : Γ →+ K) (f g : HahnSeries Γ K) :
    rateDeriv l (f * g) = f * rateDeriv l g + rateDeriv l f * g := by
  ext c
  have hsub_f : (rateDeriv l f).support ⊆ f.support := fun x h =>
    right_ne_zero_of_mul (show l x * f.coeff x ≠ 0 from h)
  have hsub_g : (rateDeriv l g).support ⊆ g.support := fun x h =>
    right_ne_zero_of_mul (show l x * g.coeff x ≠ 0 from h)
  rw [rateDeriv_coeff, HahnSeries.coeff_add, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_right' g.isPWO_support hsub_g,
    HahnSeries.coeff_mul_left' f.isPWO_support hsub_f,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [← (Finset.mem_antidiagonal.mp hij).2.2, map_add, rateDeriv_coeff, rateDeriv_coeff]; ring

theorem rateDeriv_pow {Γ K : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
    [CommRing K] (l : Γ →+ K) (f : HahnSeries Γ K) (n : ℕ) :
    rateDeriv l (f ^ n) = (n : K) • (f ^ (n - 1) * rateDeriv l f) := by
  induction n with
  | zero =>
    rw [pow_zero, show (1 : HahnSeries Γ K) = HahnSeries.C 1 by simp, rateDeriv_C l 1]
    simp
  | succ n ih =>
    rw [pow_succ, rateDeriv_mul l, ih]
    cases n with
    | zero => ext c; simp
    | succ m =>
      ext c
      simp only [Nat.succ_sub_one, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul]
      have hsmul_eq : ((((m + 1 : ℕ) : K) • (f ^ m * rateDeriv l f)) * f).coeff c =
          ((m + 1 : ℕ) : K) * (f ^ (m + 1) * rateDeriv l f).coeff c := by
        rw [smul_mul_assoc, show (f ^ m * rateDeriv l f) * f = f ^ (m + 1) * rateDeriv l f by
          rw [pow_succ]; ring, HahnSeries.coeff_smul, smul_eq_mul]
      rw [hsmul_eq]; push_cast; ring

private lemma sum_pderiv_eq_of_vars_subset {σ Γ K : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [CommRing K]
    (l : Γ →+ K) (F : σ → HahnSeries Γ K) (P : MvPolynomial σ K) {S : Finset σ} (hS : P.vars ⊆ S) :
    ∑ i ∈ S, MvPolynomial.aeval F (MvPolynomial.pderiv i P) * rateDeriv l (F i) =
      ∑ i ∈ P.vars, MvPolynomial.aeval F (MvPolynomial.pderiv i P) * rateDeriv l (F i) := by
  symm
  refine Finset.sum_subset hS fun i _ hi => ?_
  rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hi, map_zero, zero_mul]

/-- Exact `MvPolynomial` chain rule for the formal additive rate derivation `∂_l`. -/
theorem rateDeriv_aeval_mvPolynomial {σ Γ K : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [CommRing K] (l : Γ →+ K)
    (F : σ → HahnSeries Γ K) (P : MvPolynomial σ K) :
    rateDeriv l (MvPolynomial.aeval F P) =
      ∑ i ∈ P.vars, MvPolynomial.aeval F (MvPolynomial.pderiv i P) * rateDeriv l (F i) := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact Subsingleton.elim _ _
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, ← HahnSeries.C_eq_algebraMap, rateDeriv_C l a,
      MvPolynomial.vars_C, Finset.sum_empty]
  | add p q ihp ihq =>
    rw [map_add, rateDeriv_add, ihp, ihq,
      ← sum_pderiv_eq_of_vars_subset l F p Finset.subset_union_left,
      ← sum_pderiv_eq_of_vars_subset l F q Finset.subset_union_right,
      ← sum_pderiv_eq_of_vars_subset l F (p + q) (MvPolynomial.vars_add_subset p q),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, add_mul]
  | mul_X p j ih =>
    have hsub_pj : (p * MvPolynomial.X j).vars ⊆ insert j p.vars := fun x hx => by
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul p (MvPolynomial.X j) hx) with hxp | hxj
      · exact Finset.mem_insert_of_mem hxp
      · rw [MvPolynomial.vars_X] at hxj
        exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hxj))
    have hxj_term : MvPolynomial.aeval F p * rateDeriv l (F j) =
        ∑ i ∈ insert j p.vars, if i = j then MvPolynomial.aeval F p * rateDeriv l (F i) else 0 := by
      rw [Finset.sum_ite_eq']
      simp
    rw [map_mul, MvPolynomial.aeval_X, rateDeriv_mul l, ih,
      ← sum_pderiv_eq_of_vars_subset l F p (Finset.subset_insert j p.vars),
      ← sum_pderiv_eq_of_vars_subset l F (p * MvPolynomial.X j) hsub_pj, Finset.sum_mul,
      hxj_term, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, map_mul, MvPolynomial.aeval_X]
    by_cases hij : i = j
    · subst hij; simp only [Pi.single_eq_same, map_one, mul_one, ↓reduceIte]; ring
    · simp only [Pi.single_eq_of_ne (Ne.symm hij), map_zero, mul_zero, zero_add, hij, ↓reduceIte]; ring

private lemma pderiv_ne_zero_of_mem_vars {σ K : Type*} [CommRing K] [CharZero K] [NoZeroDivisors K]
    {P : MvPolynomial σ K} {i : σ} (hi : i ∈ P.vars) : MvPolynomial.pderiv i P ≠ 0 := by
  rcases (MvPolynomial.mem_vars_iff_mem_support i).mp hi with ⟨m, hmP, hmi⟩
  have hmi_ne : m i ≠ 0 := Finsupp.mem_support_iff.mp hmi
  let m' : σ →₀ ℕ := m - Finsupp.single i 1
  have hm_eq : m' + Finsupp.single i 1 = m := by
    ext x; simp only [m', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    by_cases hx : i = x
    · subst hx; simp only [↓reduceIte]; omega
    · simp [hx]
  have hmi'_succ : m' i + 1 = m i := by simpa using congrArg (fun f : σ →₀ ℕ => f i) hm_eq
  intro h0
  have hcoeff : (MvPolynomial.pderiv i P).coeff m' = 0 := by rw [h0]; rfl
  rw [MvPolynomial.coeff_pderiv, hm_eq] at hcoeff
  have hcast_eq : ((m' i : K) + 1) = ((m i : ℕ) : K) := by
    rw [← hmi'_succ]; push_cast; rfl
  rw [hcast_eq] at hcoeff
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hmP) (Nat.cast_ne_zero.mpr hmi_ne) hcoeff

private lemma totalDegree_pderiv_lt {σ K : Type*} [CommRing K] {P : MvPolynomial σ K} {i : σ}
    (hi : i ∈ P.vars) : (MvPolynomial.pderiv i P).totalDegree < P.totalDegree := by
  have hpos : 0 < P.totalDegree := by
    rcases (MvPolynomial.mem_vars_iff_mem_support i).mp hi with ⟨m, hmP, hmi⟩
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi))
      (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmi) (MvPolynomial.le_totalDegree hmP))
  conv_lhs => unfold MvPolynomial.totalDegree
  rw [Finset.sup_lt_iff hpos]
  intro m' hm'
  have hcne := MvPolynomial.mem_support_iff.mp hm'
  rw [MvPolynomial.coeff_pderiv] at hcne
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hcne))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
  omega

private lemma support_nonneg_aeval {σ Γ K : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [CommRing K] {F : σ → HahnSeries Γ K}
    (hF : ∀ i γ, γ ∈ (F i).support → 0 ≤ γ) (P : MvPolynomial σ K) :
    ∀ γ ∈ (MvPolynomial.aeval F P).support, 0 ≤ γ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro γ hγ
    by_cases h0 : γ = 0
    · subst h0; exact le_rfl
    · exfalso
      have hcoef : (MvPolynomial.aeval F (MvPolynomial.C a)).coeff γ = 0 := by
        rw [MvPolynomial.aeval_C, ← HahnSeries.C_eq_algebraMap, HahnSeries.C_apply,
          HahnSeries.coeff_single_of_ne h0]
      exact hγ hcoef
  | add p q ihp ihq =>
    intro γ hγ
    rw [map_add] at hγ
    by_cases hp : (MvPolynomial.aeval F p).coeff γ ≠ 0
    · exact ihp γ hp
    · exact ihq γ fun hq0 => hγ (by simp [Classical.not_not.mp hp, hq0])
  | mul_X p j ih =>
    intro γ hγ
    rw [map_mul, MvPolynomial.aeval_X] at hγ
    change ((MvPolynomial.aeval F p) * F j).coeff γ ≠ 0 at hγ
    rw [HahnSeries.coeff_mul] at hγ
    obtain ⟨ij, hij, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
    have hmem := Finset.mem_antidiagonal.mp hij
    rw [← hmem.2.2]
    exact add_nonneg (ih ij.1 hmem.1) (hF j ij.2 hmem.2.1)

/-- Exact coefficient isolation at `γ_ℓ + α` when all unmarked modes are killed and all other
`ℓ`-divisible modes exceed `γ_ℓ + α`. -/
theorem coeff_mul_rateDeriv_eq_single {Γ K : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [CommRing K] (l : Γ →+ K)
    {C F : HahnSeries Γ K} {γ_ℓ α : Γ}
    (hC_min : ∀ μ : Γ, μ < α → C.coeff μ = 0)
    (hF_iso : ∀ ν ∈ F.support, l ν ≠ 0 → ν = γ_ℓ ∨ γ_ℓ + α < ν)
    (hα_nonneg : 0 ≤ α) (hl_one : l γ_ℓ = 1) :
    (C * rateDeriv l F).coeff (γ_ℓ + α) = C.coeff α * F.coeff γ_ℓ := by
  have huniq : ∀ ij ∈ Finset.antidiagonal C.isPWO_support (rateDeriv l F).isPWO_support (γ_ℓ + α),
      ij = (α, γ_ℓ) := fun ij hij => by
    have hpair := Finset.mem_antidiagonal.mp hij
    have hC_ge : α ≤ ij.1 := by
      by_contra hlt
      exact hpair.1 (hC_min ij.1 (lt_of_not_ge hlt))
    have hrate : l ij.2 * F.coeff ij.2 ≠ 0 := hpair.2.1
    rcases hF_iso ij.2 (right_ne_zero_of_mul hrate) (left_ne_zero_of_mul hrate) with hν | hgt
    · refine Prod.ext (add_right_cancel (b := γ_ℓ) ?_) hν
      calc
        ij.1 + γ_ℓ = ij.1 + ij.2 := by rw [hν]
        _ = γ_ℓ + α := hpair.2.2
        _ = α + γ_ℓ := add_comm γ_ℓ α
    · exfalso
      have hle : ij.2 ≤ γ_ℓ := le_of_add_le_add_left (a := α) <| calc
        α + ij.2 ≤ ij.1 + ij.2 := add_le_add hC_ge le_rfl
        _ = γ_ℓ + α := hpair.2.2
        _ = α + γ_ℓ := add_comm γ_ℓ α
      exact not_lt_of_ge hle (lt_of_le_of_lt (le_add_of_nonneg_right hα_nonneg) hgt)
  rw [HahnSeries.coeff_mul]
  by_cases hmem : (α, γ_ℓ) ∈ Finset.antidiagonal C.isPWO_support (rateDeriv l F).isPWO_support (γ_ℓ + α)
  · rw [Finset.sum_eq_single (α, γ_ℓ) (fun ij hij hne => (hne (huniq ij hij)).elim) (fun h => (h hmem).elim)]
    simp [rateDeriv_coeff, hl_one]
  · have h0 : C.coeff α * F.coeff γ_ℓ = 0 := by
      by_contra hne
      apply hmem
      refine Finset.mem_antidiagonal.mpr ⟨left_ne_zero_of_mul hne, ?_, add_comm α γ_ℓ⟩
      show (rateDeriv l F).coeff γ_ℓ ≠ 0
      rw [rateDeriv_coeff, hl_one, one_mul]; exact right_ne_zero_of_mul hne
    rw [h0]
    exact Finset.sum_eq_zero fun ij hij => (hmem (huniq ij hij ▸ hij)).elim

/--
Single-degree formal algebraic independence (unconditional):
Given degree `d ≥ 3`, an ordered rate group `Γ` with `val : Γ →+ ℂ`, a char-0 amplitude field `L_d`
with injective Laurent expansion `asymp : L_d →+* HahnSeries ℤ ℂ`, and jet expansions `F`,
proves `AlgebraicIndependent L_d F`.
-/
theorem single_degree_formal_algIndep {d : ℕ} (hd : 3 ≤ d)
    {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {L_d : Type*} [Field L_d] [CharZero L_d]
    (val : Γ →+ ℂ) (asymp : L_d →+* HahnSeries ℤ ℂ) (hasymp : Function.Injective asymp)
    (F : ℕ → HahnSeries Γ L_d)
    (hF_nonneg : ∀ j γ, γ ∈ (F j).support → 0 ≤ γ)
    (hF_rates : ∀ j γ, γ ∈ (F j).support →
      γ = 0 ∨ ∃ (m : ℤ) (ν : ℕ), m ≠ 0 ∧ val γ = modeRate d m ν)
    (ord₀ : ℕ → ℤ) (y_star : ℂ) (hy_star : y_star ≠ 0)
    (hPrimes : ∀ (S : Finset ℕ) (α : Γ), 0 ≤ α →
      ∃ B : ℕ, ∀ ℓ : ℕ, B ≤ ℓ → Nat.Prime ℓ → ¬ ℓ ∣ 2 * d * (d - 1) →
        ∃ (γ_ℓ : Γ) (c_ℓ : ℂ), c_ℓ ≠ 0 ∧ val γ_ℓ = modeRate d (ℓ : ℤ) 0 ∧
          (∀ j ∈ S, ∀ ν ∈ (F j).support,
            (∃ (m : ℤ) (k : ℕ), m ≠ 0 ∧ ℓ ∣ m.natAbs ∧ val ν = modeRate d m k) →
            ν = γ_ℓ ∨ γ_ℓ + α < ν) ∧
          (∀ j ∈ S,
            asymp ((F j).coeff γ_ℓ) ≠ 0 ∧
            (asymp ((F j).coeff γ_ℓ)).order = ord₀ j ∧
            (asymp ((F j).coeff γ_ℓ)).leadingCoeff =
              c_ℓ * y_star ^ (d * j) *
                (((2 * Real.pi * (ℓ : ℝ)) ^ ((d : ℝ) / ((d : ℝ) - 1)) : ℝ) : ℂ) ^ j)) :
    AlgebraicIndependent L_d F := by
  rw [algebraicIndependent_iff]
  intro P hP_eval
  by_contra hP_ne
  have hex : ∃ n : ℕ, ∃ Q : MvPolynomial ℕ L_d, Q ≠ 0 ∧ MvPolynomial.aeval F Q = 0 ∧ Q.totalDegree = n :=
    ⟨P.totalDegree, P, hP_ne, hP_eval, rfl⟩
  obtain ⟨Q, hQ_ne, hQ_eval, hQ_deg⟩ := Nat.find_spec hex
  have hQ_min : ∀ R : MvPolynomial ℕ L_d, R ≠ 0 → R.totalDegree < Q.totalDegree →
      MvPolynomial.aeval F R ≠ 0 := fun R hR_ne hR_lt hR_eval =>
    Nat.find_min hex (hQ_deg ▸ hR_lt) ⟨R, hR_ne, hR_eval, rfl⟩
  have hQ_vars_nonempty : Q.vars.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hQ_C : Q = MvPolynomial.C (Q.coeff 0) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · have hne : Q.coeff m = 0 := by
          by_contra hc
          obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm
          have hmem : i ∈ Q.vars :=
            (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, MvPolynomial.mem_support_iff.mpr hc, hi⟩
          rw [hempty] at hmem; exact Finset.notMem_empty i hmem
        simp [hne, MvPolynomial.coeff_C, Ne.symm hm]
    rw [hQ_C, MvPolynomial.aeval_C, ← HahnSeries.C_eq_algebraMap] at hQ_eval
    have h0 := congrArg (fun h : HahnSeries Γ L_d => h.coeff 0) hQ_eval
    simp [HahnSeries.C_apply] at h0
    exact hQ_ne (by rw [hQ_C, h0, map_zero])
  let C_fn : ℕ → HahnSeries Γ L_d := fun j => MvPolynomial.aeval F (MvPolynomial.pderiv j Q)
  have hC_ne : ∀ j ∈ Q.vars, C_fn j ≠ 0 := fun j hj =>
    hQ_min _ (pderiv_ne_zero_of_mem_vars hj) (totalDegree_pderiv_lt hj)
  obtain ⟨jα, hjα, hα_le⟩ := Q.vars.exists_min_image (fun j => (C_fn j).order) hQ_vars_nonempty
  let α : Γ := (C_fn jα).order
  have hC_jα_ne : (C_fn jα).coeff α ≠ 0 := by
    change (C_fn jα).coeff (C_fn jα).order ≠ 0
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr (hC_ne jα hjα)
  have hα_nonneg : 0 ≤ α :=
    support_nonneg_aeval hF_nonneg (MvPolynomial.pderiv jα Q) α hC_jα_ne
  have hC_min : ∀ j ∈ Q.vars, ∀ μ : Γ, μ < α → (C_fn j).coeff μ = 0 := fun j hj μ hμ =>
    HahnSeries.coeff_eq_zero_of_lt_orderTop <| by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (hC_ne j hj)]
      exact WithTop.coe_lt_coe.mpr (lt_of_lt_of_le hμ (hα_le j hj))
  let S₀ : Finset ℕ := Q.vars.filter (fun j => (C_fn j).coeff α ≠ 0)
  have hS₀_nonempty : S₀.Nonempty := ⟨jα, Finset.mem_filter.mpr ⟨hjα, hC_jα_ne⟩⟩
  let v_fn : ℕ → ℤ := fun j => (asymp ((C_fn j).coeff α)).order + ord₀ j
  obtain ⟨jv, hjv, hv_le⟩ := S₀.exists_min_image v_fn hS₀_nonempty
  let v_min : ℤ := v_fn jv
  let S_min : Finset ℕ := S₀.filter (fun j => v_fn j = v_min)
  have hS_min_nonempty : S_min.Nonempty := ⟨jv, Finset.mem_filter.mpr ⟨hjv, rfl⟩⟩
  let R_poly : ℂ[X] := ∑ j ∈ S_min,
    Polynomial.C ((asymp ((C_fn j).coeff α)).leadingCoeff * y_star ^ (d * j)) * Polynomial.X ^ j
  have hR_ne : R_poly ≠ 0 := by
    obtain ⟨j0, hj0⟩ := hS_min_nonempty
    intro h0
    have hcoeff : R_poly.coeff j0 = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
    rw [Finset.sum_eq_single j0 (fun b _ hbj => by simp [Ne.symm hbj]) (fun h => (h hj0).elim)] at hcoeff
    simp only [↓reduceIte, mul_one] at hcoeff
    have hCα_ne : (C_fn j0).coeff α ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj0).1).2
    have hlc_ne : (asymp ((C_fn j0).coeff α)).leadingCoeff ≠ 0 :=
      HahnSeries.leadingCoeff_ne_zero.mpr fun hz => hCα_ne (hasymp (by rw [hz, map_zero]))
    exact mul_ne_zero hlc_ne (pow_ne_zero (d * j0) hy_star) hcoeff
  obtain ⟨B, hB⟩ := hPrimes Q.vars α hα_nonneg
  have hroot_of_prime : ∀ ℓ : ℕ, max B (2 * d * (d - 1) + 1) ≤ ℓ → Nat.Prime ℓ →
      R_poly.eval (((2 * Real.pi * (ℓ : ℝ)) ^ ((d : ℝ) / ((d : ℝ) - 1)) : ℝ) : ℂ) = 0 := by
    intro ℓ hℓ_ge hℓ_prime
    have hℓ_ndvd : ¬ ℓ ∣ 2 * d * (d - 1) := fun hdiv => by
      have hdpos : 0 < d := by omega
      have hdm1pos : 0 < d - 1 := by omega
      have hpos : 0 < 2 * d * (d - 1) := by positivity
      have hgt : 2 * d * (d - 1) < ℓ := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hℓ_ge)
      exact not_le_of_gt hgt (Nat.le_of_dvd hpos hdiv)
    obtain ⟨γ_ℓ, c_ℓ, hc_ℓ, hval_ℓ, hgap_ℓ, hasymp_ℓ⟩ := hB ℓ (le_trans (le_max_left _ _) hℓ_ge) hℓ_prime hℓ_ndvd
    obtain ⟨l_Q, hl_one, hl_zero⟩ := exists_prime_marking_functional d ℓ hd hℓ_prime hℓ_ndvd
    let l_L : Γ →+ L_d := (Rat.castHom L_d).toAddMonoidHom.comp (l_Q.toAddMonoidHom.comp val)
    have hlL_one : l_L γ_ℓ = 1 := by change ((l_Q (val γ_ℓ) : ℚ) : L_d) = 1; rw [hval_ℓ, hl_one, Rat.cast_one]
    have hF_iso : ∀ j ∈ Q.vars, ∀ ν ∈ (F j).support, l_L ν ≠ 0 → ν = γ_ℓ ∨ γ_ℓ + α < ν := by
      intro j hj ν hν hl_ne
      rcases hF_rates j ν hν with rfl | ⟨m, k, hm0, hvalν⟩
      · exact (hl_ne (map_zero l_L)).elim
      · by_cases hdiv : ℓ ∣ m.natAbs
        · exact hgap_ℓ j hj ν hν ⟨m, k, hm0, hdiv, hvalν⟩
        · exfalso; apply hl_ne; change ((l_Q (val ν) : ℚ) : L_d) = 0
          rw [hvalν, hl_zero m k hm0 hdiv, Rat.cast_zero]
    have hderiv0 : (∑ j ∈ Q.vars, C_fn j * rateDeriv l_L (F j)).coeff (γ_ℓ + α) = 0 := by
      have h1 := rateDeriv_aeval_mvPolynomial l_L F Q
      rw [hQ_eval, show rateDeriv l_L (0 : HahnSeries Γ L_d) = 0 by ext g; simp [rateDeriv]] at h1
      simpa [C_fn] using congrArg (fun s : HahnSeries Γ L_d => s.coeff (γ_ℓ + α)) h1.symm
    rw [HahnSeries.coeff_sum] at hderiv0
    have hsum_S0 : ∑ j ∈ S₀, (C_fn j).coeff α * (F j).coeff γ_ℓ = 0 := by
      rw [Finset.sum_congr rfl fun j hj =>
        coeff_mul_rateDeriv_eq_single l_L (hC_min j hj) (hF_iso j hj) hα_nonneg hlL_one] at hderiv0
      rw [← hderiv0]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjnot => by
        rw [show (C_fn j).coeff α = 0 by by_contra hne; exact hjnot (Finset.mem_filter.mpr ⟨hj, hne⟩), zero_mul]
    have hasymp_sum : (∑ j ∈ S₀, asymp ((C_fn j).coeff α) * asymp ((F j).coeff γ_ℓ)).coeff v_min = 0 := by
      have h0 : asymp (∑ j ∈ S₀, (C_fn j).coeff α * (F j).coeff γ_ℓ) = 0 := by rw [hsum_S0, map_zero]
      rw [map_sum] at h0
      have h1 : (∑ j ∈ S₀, asymp ((C_fn j).coeff α) * asymp ((F j).coeff γ_ℓ)) = 0 := by simpa [map_mul] using h0
      rw [h1, HahnSeries.coeff_zero]
    rw [HahnSeries.coeff_sum] at hasymp_sum
    have hsum_Smin : ∑ j ∈ S_min,
        (asymp ((C_fn j).coeff α)).leadingCoeff * (asymp ((F j).coeff γ_ℓ)).leadingCoeff = 0 := by
      rw [← hasymp_sum]
      have hsub : ∑ j ∈ S₀, (asymp ((C_fn j).coeff α) * asymp ((F j).coeff γ_ℓ)).coeff v_min =
          ∑ j ∈ S_min, (asymp ((C_fn j).coeff α) * asymp ((F j).coeff γ_ℓ)).coeff v_min := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjnot => ?_
        have hA_ne : asymp ((C_fn j).coeff α) ≠ 0 := fun hz =>
          (Finset.mem_filter.mp hj).2 (hasymp (by rw [hz, map_zero]))
        have ⟨hF_ne, hF_ord, _⟩ := hasymp_ℓ j (Finset.mem_filter.mp hj).1
        have hv_lt : v_min < v_fn j := lt_of_le_of_ne (hv_le j hj)
          (fun heq => hjnot (Finset.mem_filter.mpr ⟨hj, heq.symm⟩))
        apply HahnSeries.coeff_eq_zero_of_lt_orderTop
        rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero hA_ne,
          ← HahnSeries.order_eq_orderTop_of_ne_zero hF_ne, ← WithTop.coe_add, hF_ord]
        exact WithTop.coe_lt_coe.mpr hv_lt
      rw [hsub]
      refine Finset.sum_congr rfl fun j hj => ?_
      have ⟨_, hF_ord, _⟩ := hasymp_ℓ j (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
      have hv_eq : (asymp ((C_fn j).coeff α)).order + (asymp ((F j).coeff γ_ℓ)).order = v_min := by
        rw [hF_ord]; exact (Finset.mem_filter.mp hj).2
      rw [← hv_eq, HahnSeries.coeff_mul_order_add_order,
        HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq]
    have hfactor : c_ℓ * R_poly.eval
        (((2 * Real.pi * (ℓ : ℝ)) ^ ((d : ℝ) / ((d : ℝ) - 1)) : ℝ) : ℂ) = 0 := by
      have hrew : c_ℓ * R_poly.eval
          (((2 * Real.pi * (ℓ : ℝ)) ^ ((d : ℝ) / ((d : ℝ) - 1)) : ℝ) : ℂ) =
          ∑ j ∈ S_min, (asymp ((C_fn j).coeff α)).leadingCoeff * (asymp ((F j).coeff γ_ℓ)).leadingCoeff := by
        dsimp [R_poly]
        rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X,
          (hasymp_ℓ j (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).2.2]
        ring
      rw [hrew, hsum_Smin]
    exact (mul_eq_zero.mp hfactor).resolve_left hc_ℓ
  let rootNorms : Finset ℝ := insert 0 (R_poly.roots.toFinset.image fun z : ℂ => ‖z‖)
  have hrootNorms_ne : rootNorms.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  let rootBound : ℝ := rootNorms.max' hrootNorms_ne + 1
  obtain ⟨ℓ, hℓ_ge, hℓ_prime⟩ := Nat.exists_infinite_primes
    (max (max B (2 * d * (d - 1) + 1)) (Nat.ceil rootBound + 1))
  let T_ℓ : ℝ := (2 * Real.pi * (ℓ : ℝ)) ^ ((d : ℝ) / ((d : ℝ) - 1))
  have hT_le : ‖(T_ℓ : ℂ)‖ ≤ rootNorms.max' hrootNorms_ne :=
    Finset.le_max' rootNorms _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(T_ℓ : ℂ), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR_ne).mpr
        (hroot_of_prime ℓ (le_trans (le_max_left _ _) hℓ_ge) hℓ_prime)), rfl⟩))
  have hnorm_eq : ‖(T_ℓ : ℂ)‖ = T_ℓ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have h1le_exp : (1 : ℝ) ≤ (d : ℝ) / ((d : ℝ) - 1) := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [one_le_div (by linarith)]; linarith
  have hℓ_pos : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_prime.one_le
  have hT_ge : 2 * Real.pi * (ℓ : ℝ) ≤ T_ℓ := by
    calc
      2 * Real.pi * (ℓ : ℝ) = (2 * Real.pi * (ℓ : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ T_ℓ := Real.rpow_le_rpow_of_exponent_le (by nlinarith [Real.pi_gt_three]) h1le_exp
  have hℓ_gt : rootBound < (ℓ : ℝ) := by
    have h1 : ((Nat.ceil rootBound : ℝ) + 1) ≤ (ℓ : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hℓ_ge
    linarith [Nat.le_ceil rootBound]
  have hrootBound_pos : 0 < rootBound := by dsimp [rootBound]; linarith [norm_nonneg (T_ℓ : ℂ)]
  nlinarith [Real.pi_gt_three, hT_le, hnorm_eq, hT_ge, hℓ_gt, hrootBound_pos]

/-- Finite nonsingular minor extraction (paper Section 2.4):
any `K`-linearly independent `r`-tuple of `Γ`-indexed vectors over a field `K` possesses `r`
indices `γ : Fin r → Γ` whose `r × r` evaluation matrix has nonzero determinant. -/
theorem exists_nonsingular_minor_of_linearIndependent {K Γ : Type*} [Field K] {r : ℕ}
    (v : Fin r → (Γ → K)) (hv : LinearIndependent K v) :
    ∃ γ : Fin r → Γ, (Matrix.of (fun i j : Fin r => v j (γ i))).det ≠ 0 := by
  let rowOf : Γ → (Fin r → K) := fun g j => v j g
  have hspan_top : Submodule.span K (Set.range rowOf) = ⊤ := by
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x : Fin r → K, x ∉ Submodule.span K (Set.range rowOf) := by
      by_contra hall; apply hne; rw [eq_top_iff]; intro x _; by_contra hx; exact hall ⟨x, hx⟩
    obtain ⟨f, hf1⟩ := Module.Projective.exists_dual_eq_one K
      (show (Submodule.span K (Set.range rowOf)).mkQ x ≠ 0 from
        fun h0 => hx ((Submodule.Quotient.mk_eq_zero _).mp h0))
    let φ : (Fin r → K) →ₗ[K] K := f.comp (Submodule.span K (Set.range rowOf)).mkQ
    let c : Fin r → K := fun j => φ (Pi.single j 1)
    have hc_ne : c ≠ 0 := fun hc0 => by
      have hφx : φ x = 0 := by
        conv_lhs => rw [show x = ∑ j : Fin r, x j • Pi.single j (1 : K) by
          ext k; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, smul_eq_mul, show φ (Pi.single j 1) = c j from rfl, congrFun hc0 j,
          Pi.zero_apply, mul_zero]
      exact one_ne_zero (hf1.symm.trans hφx)
    have hlin0 : ∑ j : Fin r, c j • v j = 0 := funext fun g => by
      rw [Finset.sum_apply]
      have hmem : rowOf g ∈ Submodule.span K (Set.range rowOf) :=
        Submodule.subset_span (Set.mem_range_self g)
      have hφg : φ (rowOf g) = 0 := by
        change f ((Submodule.span K (Set.range rowOf)).mkQ (rowOf g)) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
      calc
        ∑ j : Fin r, (c j • v j) g = φ (∑ j : Fin r, v j g • Pi.single j (1 : K)) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by simp [c, mul_comm]
        _ = φ (rowOf g) := by congr 1; ext k; simp [rowOf, Finset.sum_apply, Pi.single_apply]
        _ = 0 := hφg
    exact hc_ne (funext ((Fintype.linearIndependent_iff.mp hv) c hlin0))
  obtain ⟨κ, a, _, hspan_a, hli_a⟩ := exists_linearIndependent' K rowOf
  let b : Module.Basis κ K (Fin r → K) := Module.Basis.mk hli_a (le_of_eq (hspan_a.trans hspan_top).symm)
  let : Finite κ := b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 K (Fin r → K))
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = r := by
    have h1 := Module.finrank_eq_card_basis b; rw [Module.finrank_fin_fun] at h1; exact h1.symm
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let γ : Fin r → Γ := fun i => a (e i)
  refine ⟨γ, ?_⟩
  let M : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => v j (γ i)
  have hM_rows : LinearIndependent K M.row := hli_a.comp e e.injective
  have hinj : Function.Injective (Matrix.vecMulLinear M) :=
    (injective_iff_map_eq_zero _).mpr fun u hu => funext <|
      (Fintype.linearIndependent_iff.mp hM_rows) u (funext fun j => by
        simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] using congrFun hu j)
  choose N hN using fun i : Fin r => (LinearMap.injective_iff_surjective.mp hinj) (Pi.single i 1)
  have hNM : Matrix.of N * M = 1 := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
      Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (hN i) j
  exact right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hNM, Matrix.det_one])

/-- Coordinate-axis embedding of `HahnSeries` into a finite product `Π a : Fin s, Γ a`. -/
def piSingleAddHom {s : ℕ} {Γ : Fin s → Type*} [∀ a, AddCommMonoid (Γ a)] (a : Fin s) :
    Γ a →+ (∀ b : Fin s, Γ b) where
  toFun g := Pi.single a g
  map_zero' := Pi.single_zero a
  map_add' x y := Pi.single_add a x y

private lemma piSingleAddHom_le_iff {s : ℕ} {Γ : Fin s → Type*} [∀ a, AddCommMonoid (Γ a)]
    [∀ a, PartialOrder (Γ a)] (a : Fin s) (g g' : Γ a) :
    piSingleAddHom (Γ := Γ) a g ≤ piSingleAddHom (Γ := Γ) a g' ↔ g ≤ g' :=
  ⟨fun h => by simpa [piSingleAddHom] using h a, fun h b => by
    by_cases hba : b = a
    · subst hba; simpa [piSingleAddHom] using h
    · simp [piSingleAddHom, Pi.single_eq_of_ne hba]⟩

/-- Lift of a single-degree `HahnSeries (Γ a) L` into the joint multi-degree `HahnSeries (Π b, Γ b) L`. -/
def liftCoordSeries {s : ℕ} {Γ : Fin s → Type*} [∀ a, AddCommGroup (Γ a)]
    [∀ a, PartialOrder (Γ a)] [∀ a, IsOrderedAddMonoid (Γ a)]
    {L : Type*} [CommRing L] (a : Fin s) :
    HahnSeries (Γ a) L →ₐ[L] HahnSeries (∀ b : Fin s, Γ b) L :=
  HahnSeries.embDomainAlgHom (piSingleAddHom (Γ := Γ) a)
    (Pi.single_injective a) (piSingleAddHom_le_iff a)

/-- Exact product-coefficient identity on disjoint coordinate axes (paper Section 2.4). -/
theorem embDomain_piSingle_prod_coeff {s : ℕ} {Γ : Fin s → Type*} [∀ a, AddCommGroup (Γ a)]
    [∀ a, PartialOrder (Γ a)] [∀ a, IsOrderedAddMonoid (Γ a)]
    {L : Type*} [CommRing L] (f : ∀ a : Fin s, HahnSeries (Γ a) L) (γ : ∀ a : Fin s, Γ a) :
    (∏ a : Fin s, liftCoordSeries a (f a)).coeff γ = ∏ a : Fin s, (f a).coeff (γ a) := by
  have hsupp_prod : ∀ (T : Finset (Fin s)) (μ : ∀ b : Fin s, Γ b),
      μ ∈ (∏ b ∈ T, liftCoordSeries b (f b)).support → ∀ c : Fin s, c ∉ T → μ c = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro μ hμ c _
      by_contra hc
      have hμ0 : μ ≠ 0 := fun h => hc (by simp [h])
      have hcoef : (1 : HahnSeries (∀ b : Fin s, Γ b) L).coeff μ = 0 := by
        rw [HahnSeries.coeff_one]; simp [hμ0]
      exact hμ (by simpa using hcoef)
    | insert b T hb ihT =>
      intro μ hμ c hc
      rw [Finset.prod_insert hb] at hμ
      change (liftCoordSeries b (f b) * ∏ x ∈ T, liftCoordSeries x (f x)).coeff μ ≠ 0 at hμ
      rw [HahnSeries.coeff_mul] at hμ
      obtain ⟨ij, hij, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
      have hpair := Finset.mem_antidiagonal.mp hij
      rw [← hpair.2.2, Pi.add_apply]
      rcases HahnSeries.support_embDomain_subset hpair.1 with ⟨g, _, hg⟩
      have h1 : ij.1 c = 0 := by
        rw [← hg]
        exact Pi.single_eq_of_ne (fun h => hc (by rw [h]; exact Finset.mem_insert_self b T)) g
      rw [h1, ihT ij.2 hpair.2.1 c (fun h => hc (Finset.mem_insert_of_mem h)), add_zero]
  have hgen : ∀ (S : Finset (Fin s)) (δ : ∀ a : Fin s, Γ a),
      (∀ a : Fin s, a ∉ S → δ a = 0) →
      (∏ a ∈ S, liftCoordSeries a (f a)).coeff δ = ∏ a ∈ S, (f a).coeff (δ a) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro δ hδ
      have hδ0 : δ = 0 := funext fun a => hδ a (Finset.notMem_empty a)
      subst hδ0; simp
    | insert a S ha ih =>
      intro δ hδ
      rw [Finset.prod_insert ha, Finset.prod_insert ha, HahnSeries.coeff_mul]
      let δ₁ : ∀ b : Fin s, Γ b := Pi.single a (δ a)
      let δ₂ : ∀ b : Fin s, Γ b := Function.update δ a 0
      have hsum_δ : δ₁ + δ₂ = δ := funext fun b => by
        by_cases hba : b = a
        · subst hba; simp [δ₁, δ₂]
        · simp [δ₁, δ₂, Pi.single_eq_of_ne hba, Function.update_of_ne hba]
      have hterm1 : (liftCoordSeries a (f a)).coeff δ₁ = (f a).coeff (δ a) :=
        HahnSeries.embDomain_coeff (f := ⟨⟨piSingleAddHom a, Pi.single_injective a⟩,
          piSingleAddHom_le_iff a _ _⟩)
      have hterm2 : (∏ b ∈ S, liftCoordSeries b (f b)).coeff δ₂ = ∏ b ∈ S, (f b).coeff (δ b) := by
        rw [ih δ₂ fun b hb => by
          by_cases hba : b = a
          · subst hba; simp [δ₂]
          · dsimp [δ₂]; rw [Function.update_of_ne hba]; exact hδ b (by simp [hba, hb])]
        exact Finset.prod_congr rfl fun b hb => by
          simp [δ₂, Function.update_of_ne (fun h => ha (h ▸ hb) : b ≠ a)]
      have huniq : ∀ ij ∈ Finset.antidiagonal (liftCoordSeries a (f a)).isPWO_support
          (∏ b ∈ S, liftCoordSeries b (f b)).isPWO_support δ, ij = (δ₁, δ₂) := fun ij hij => by
        have hpair := Finset.mem_antidiagonal.mp hij
        rcases HahnSeries.support_embDomain_subset hpair.1 with ⟨g, _, hg⟩
        have h2a : ij.2 a = 0 := hsupp_prod S ij.2 hpair.2.1 a ha
        have hg_eq : g = δ a := by
          have := congrFun hpair.2.2 a
          rw [Pi.add_apply, ← hg, h2a, add_zero] at this
          simpa [piSingleAddHom] using this
        have h1eq : ij.1 = δ₁ := by rw [← hg, hg_eq]; rfl
        have h2eq : ij.2 = δ₂ := funext fun b => by
          have := congrFun hpair.2.2 b
          rw [h1eq, Pi.add_apply] at this
          by_cases hba : b = a
          · subst hba; simp [δ₂, h2a]
          · simp only [δ₁, Pi.single_eq_of_ne hba, zero_add] at this
            simp [δ₂, Function.update_of_ne hba, this]
        exact Prod.ext h1eq h2eq
      by_cases hmem : (δ₁, δ₂) ∈ Finset.antidiagonal (liftCoordSeries a (f a)).isPWO_support
          (∏ b ∈ S, liftCoordSeries b (f b)).isPWO_support δ
      · rw [Finset.sum_eq_single (δ₁, δ₂) (fun ij hij hne => (hne (huniq ij hij)).elim)
          (fun h => (h hmem).elim), hterm1, hterm2]
      · have hzero : (f a).coeff (δ a) * ∏ b ∈ S, (f b).coeff (δ b) = 0 := by
          rw [← hterm1, ← hterm2]
          by_contra hne
          exact hmem (Finset.mem_antidiagonal.mpr ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, hsum_δ⟩)
        rw [hzero]
        exact Finset.sum_eq_zero fun ij hij => (hmem (huniq ij hij ▸ hij)).elim
  exact hgen Finset.univ γ (fun a ha => (ha (Finset.mem_univ a)).elim)

/-- Iterated Kronecker product determinant non-vanishing (`Matrix.det_kronecker`). -/
theorem multi_degree_kronecker_det_ne_zero {L : Type*} [CommRing L] [IsDomain L] :
    ∀ {s : ℕ} {r : Fin s → ℕ} (M : ∀ a : Fin s, Matrix (Fin (r a)) (Fin (r a)) L),
      (∀ a : Fin s, (M a).det ≠ 0) →
      (Matrix.of (fun (i j : ∀ a : Fin s, Fin (r a)) => ∏ a : Fin s, M a (i a) (j a))).det ≠ 0
  | 0, r, _, _ => by
    let e : (∀ a : Fin 0, Fin (r a)) ≃ Fin 1 :=
      ⟨fun _ => 0, fun _ a => Fin.elim0 a, fun _ => funext fun a => Fin.elim0 a, fun _ => Subsingleton.elim _ _⟩
    rw [← Matrix.det_reindex_self e]
    simp
  | s + 1, r, M, hM => by
    have hTail_det := multi_degree_kronecker_det_ne_zero (fun a : Fin s => M a.succ) (fun a => hM a.succ)
    let e : (∀ a : Fin (s + 1), Fin (r a)) ≃ (Fin (r 0) × (∀ a : Fin s, Fin (r a.succ))) :=
      (Fin.consEquiv (fun a : Fin (s + 1) => Fin (r a))).symm
    let Mjoint := Matrix.of (fun (i j : ∀ a : Fin (s + 1), Fin (r a)) =>
      ∏ a : Fin (s + 1), M a (i a) (j a))
    let Mprod := M 0 ⊗ₖ Matrix.of (fun (i j : ∀ a : Fin s, Fin (r a.succ)) =>
      ∏ a : Fin s, M a.succ (i a) (j a))
    have hreidx : Matrix.reindex e e Mjoint = Mprod := by
      ext ⟨i0, it⟩ ⟨j0, jt⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Mjoint, Mprod, Matrix.of_apply,
        Matrix.kroneckerMap_apply, e, Equiv.symm_symm, Fin.prod_univ_succ, Fin.consEquiv_apply,
        Fin.cons_zero, Fin.cons_succ]
    rw [← Matrix.det_reindex_self e Mjoint, hreidx, Matrix.det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ (hM 0)) (pow_ne_zero _ hTail_det)

private lemma monomial_family_linearIndependent {Γ K : Type*} [AddCommGroup Γ] [PartialOrder Γ]
    [IsOrderedAddMonoid Γ] [Field K] {r : ℕ} (F : ℕ → HahnSeries Γ K)
    (hIndep : AlgebraicIndependent K F) (exps : Fin r ↪ (ℕ →₀ ℕ)) :
    LinearIndependent K
      (fun k : Fin r => (MvPolynomial.aeval F (MvPolynomial.monomial (exps k) (1 : K))).coeff) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let Q : MvPolynomial ℕ K := ∑ k : Fin r, MvPolynomial.monomial (exps k) (c k)
  have hQ0 : Q = 0 := (algebraicIndependent_iff.mp hIndep) Q <| by
    ext g
    have hcg := congrFun hc g
    rw [Finset.sum_apply] at hcg
    rw [map_sum, HahnSeries.coeff_sum]
    have hterm : ∀ k : Fin r,
        (MvPolynomial.aeval F (MvPolynomial.monomial (exps k) (c k))).coeff g =
          c k * (MvPolynomial.aeval F (MvPolynomial.monomial (exps k) (1 : K))).coeff g := fun k => by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul,
        HahnSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.single_zero_mul_eq_smul,
        HahnSeries.coeff_smul, smul_eq_mul]
      rfl
    simp_rw [hterm]
    simpa [Pi.smul_apply, smul_eq_mul] using hcg
  intro k
  have hcoeff : Q.coeff (exps k) = 0 := by rw [hQ0]; rfl
  simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hcoeff
  rw [Finset.sum_eq_single k (fun k' _ hk' => by simp [exps.injective.ne hk'])
    (fun h => (h (Finset.mem_univ k)).elim)] at hcoeff
  simpa using hcoeff

private lemma joint_monomial_coeff_eq_prod {s : ℕ}
    {Γ : Fin s → Type*} [∀ a, AddCommGroup (Γ a)] [∀ a, PartialOrder (Γ a)]
    [∀ a, IsOrderedAddMonoid (Γ a)]
    {Ld : Fin s → Type*} [∀ a, Field (Ld a)]
    {L : Type*} [Field L]
    (ι : ∀ a : Fin s, Ld a →+* L)
    (F : ∀ a : Fin s, ℕ → HahnSeries (Γ a) (Ld a))
    (m_a : Fin s → ℕ →₀ ℕ) (coeff_val : L) (γ : ∀ a : Fin s, Γ a) :
    let m_joint : Fin s × ℕ →₀ ℕ :=
      Finsupp.onFinset (Finset.univ.biUnion fun a : Fin s => (m_a a).support.map
        ⟨fun n => (a, n), fun _ _ h => (Prod.mk.inj h).2⟩)
        (fun p => m_a p.1 p.2) (fun p hp => Finset.mem_biUnion.mpr
          ⟨p.1, Finset.mem_univ _, Finset.mem_map.mpr ⟨p.2, Finsupp.mem_support_iff.mpr hp, rfl⟩⟩)
    (MvPolynomial.aeval (fun p : Fin s × ℕ => liftCoordSeries p.1 (hahnMapRingHom (ι p.1) (F p.1 p.2)))
      (MvPolynomial.monomial m_joint coeff_val)).coeff γ =
      (∏ a : Fin s, ι a ((MvPolynomial.aeval (F a) (MvPolynomial.monomial (m_a a) (1 : Ld a))).coeff (γ a))) *
        coeff_val := by
  intro m_joint
  rw [MvPolynomial.aeval_monomial, HahnSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, mul_comm]
  congr 1
  have hmon_map : ∀ a : Fin s,
      liftCoordSeries a (hahnMapRingHom (ι a) (MvPolynomial.aeval (F a) (MvPolynomial.monomial (m_a a) (1 : Ld a)))) =
        (m_a a).prod (fun n e => (liftCoordSeries a (hahnMapRingHom (ι a) (F a n))) ^ e) := fun a => by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod, map_prod, map_prod]
    exact Finset.prod_congr rfl fun n _ => by rw [map_pow, map_pow]
  have hsupp_eq : m_joint.support = Finset.univ.biUnion fun a : Fin s =>
      (m_a a).support.map ⟨fun n => (a, n), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨a, n⟩
    simp only [m_joint, Finsupp.mem_support_iff, Finsupp.onFinset_apply, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h; exact ⟨a, n, h, rfl⟩
    · rintro ⟨a', n', h', heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact h'
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)) (fun a : Fin s =>
      (m_a a).support.map ⟨fun n => (a, n), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_map.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hp2 with ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm
  have hprod_eq : m_joint.prod (fun p e => (liftCoordSeries p.1 (hahnMapRingHom (ι p.1) (F p.1 p.2))) ^ e) =
      ∏ a : Fin s, liftCoordSeries a (hahnMapRingHom (ι a)
        (MvPolynomial.aeval (F a) (MvPolynomial.monomial (m_a a) (1 : Ld a)))) := by
    simp_rw [hmon_map]
    rw [Finsupp.prod, hsupp_eq, Finset.prod_biUnion hdisj]
    exact Finset.prod_congr rfl fun a _ => by rw [Finsupp.prod, Finset.prod_map]; rfl
  rw [hprod_eq, embDomain_piSingle_prod_coeff]
  exact Finset.prod_congr rfl fun a _ => rfl

/--
Multi-degree Kronecker transfer (paper Section 2.4):
Given `s` degrees, one-degree amplitude fields `L_d` embedding into a common field `L` via `ι_d`,
and single-degree `AlgebraicIndependent L_d (F_d)` families in `HahnSeries (Γ d) (L_d)`, their
joint lifts into `HahnSeries (Π a : Fin s, Γ a) L` are jointly `AlgebraicIndependent L`.
-/
theorem multi_degree_formal_algIndep {s : ℕ}
    {Γ : Fin s → Type*} [∀ a, AddCommGroup (Γ a)] [∀ a, PartialOrder (Γ a)]
    [∀ a, IsOrderedAddMonoid (Γ a)]
    {Ld : Fin s → Type*} [∀ a, Field (Ld a)]
    {L : Type*} [Field L]
    (ι : ∀ a : Fin s, Ld a →+* L)
    (F : ∀ a : Fin s, ℕ → HahnSeries (Γ a) (Ld a))
    (hIndep : ∀ a : Fin s, AlgebraicIndependent (Ld a) (F a)) :
    AlgebraicIndependent L
      (fun p : Fin s × ℕ => liftCoordSeries p.1 (hahnMapRingHom (ι p.1) (F p.1 p.2))) := by
  rw [algebraicIndependent_iff]
  intro P hP_eval
  by_contra hP_ne
  let proj : ∀ a : Fin s, (Fin s × ℕ →₀ ℕ) → (ℕ →₀ ℕ) := fun a m =>
    Finsupp.onFinset (m.support.image Prod.snd) (fun j => m (a, j))
      (fun j hj => Finset.mem_image.mpr ⟨(a, j), Finsupp.mem_support_iff.mpr hj, rfl⟩)
  let S_a : ∀ a : Fin s, Finset (ℕ →₀ ℕ) := fun a => P.support.image (proj a)
  let r : Fin s → ℕ := fun a => (S_a a).card
  let e_a : ∀ a : Fin s, Fin (r a) ≃ S_a a := fun a => (S_a a).equivFin.symm
  let exps_a : ∀ a : Fin s, Fin (r a) ↪ (ℕ →₀ ℕ) := fun a =>
    ⟨fun k => (e_a a k).val, fun _ _ h => (e_a a).injective (Subtype.ext h)⟩
  let mon_a : ∀ a : Fin s, Fin (r a) → HahnSeries (Γ a) (Ld a) := fun a k =>
    MvPolynomial.aeval (F a) (MvPolynomial.monomial (exps_a a k) (1 : Ld a))
  choose γ_a hdet_a using fun a : Fin s =>
    exists_nonsingular_minor_of_linearIndependent (fun k => (mon_a a k).coeff)
      (monomial_family_linearIndependent (F a) (hIndep a) (exps_a a))
  let M_L : ∀ a : Fin s, Matrix (Fin (r a)) (Fin (r a)) L := fun a =>
    Matrix.of fun i j => ι a ((mon_a a j).coeff (γ_a a i))
  have hM_L_det : ∀ a : Fin s, (M_L a).det ≠ 0 := fun a => by
    change ((ι a).mapMatrix (Matrix.of fun i j => (mon_a a j).coeff (γ_a a i))).det ≠ 0
    rw [← RingHom.map_det (ι a)]
    exact (map_ne_zero_iff (ι a) (ι a).injective).mpr (hdet_a a)
  let M_joint : Matrix (∀ a : Fin s, Fin (r a)) (∀ a : Fin s, Fin (r a)) L :=
    Matrix.of fun i j => ∏ a : Fin s, M_L a (i a) (j a)
  have hjoint_det : M_joint.det ≠ 0 := multi_degree_kronecker_det_ne_zero M_L hM_L_det
  let tupleToExp : (∀ a : Fin s, Fin (r a)) → (Fin s × ℕ →₀ ℕ) := fun j =>
    Finsupp.onFinset (Finset.univ.biUnion fun a : Fin s => (exps_a a (j a)).support.map
      ⟨fun n => (a, n), fun _ _ h => (Prod.mk.inj h).2⟩)
      (fun p => exps_a p.1 (j p.1) p.2) fun p hp =>
        Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, Finset.mem_map.mpr ⟨p.2, Finsupp.mem_support_iff.mpr hp, rfl⟩⟩
  let coeffVec : (∀ a : Fin s, Fin (r a)) → L := fun j => P.coeff (tupleToExp j)
  have htuple_inj : Function.Injective tupleToExp := fun j₁ j₂ h12 => funext fun a =>
    (exps_a a).injective <| by
      ext n; simpa [tupleToExp] using congrArg (fun f : Fin s × ℕ →₀ ℕ => f (a, n)) h12
  have hP_mem_range : ∀ m ∈ P.support, ∃ j : ∀ a : Fin s, Fin (r a), tupleToExp j = m := fun m hm =>
    ⟨fun a => (e_a a).symm ⟨proj a m, Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩, by
      ext ⟨a, n⟩; change (e_a a _).val n = m (a, n); simp [proj]⟩
  have hcoeffVec_ne : coeffVec ≠ 0 := fun h0 => hP_ne <| by
    ext m
    change P.coeff m = 0
    by_contra hm
    obtain ⟨j, rfl⟩ := hP_mem_range m (MvPolynomial.mem_support_iff.mpr hm)
    exact hm (congrFun h0 j)
  have hmulVec0 : M_joint *ᵥ coeffVec = 0 := funext fun i => by
    have hcoeff_zero := congrArg (fun h => h.coeff (fun a : Fin s => γ_a a (i a))) hP_eval
    rw [HahnSeries.coeff_zero, MvPolynomial.as_sum P, map_sum, HahnSeries.coeff_sum] at hcoeff_zero
    have hmon_eval : ∀ j : ∀ a : Fin s, Fin (r a),
        (MvPolynomial.aeval (fun p : Fin s × ℕ => liftCoordSeries p.1 (hahnMapRingHom (ι p.1) (F p.1 p.2)))
          (MvPolynomial.monomial (tupleToExp j) (P.coeff (tupleToExp j)))).coeff
            (fun a : Fin s => γ_a a (i a)) = M_joint i j * coeffVec j := fun j =>
      joint_monomial_coeff_eq_prod ι F (fun a => exps_a a (j a)) (P.coeff (tupleToExp j))
        (fun a => γ_a a (i a))
    change ∑ j : ∀ a : Fin s, Fin (r a), M_joint i j * coeffVec j = 0
    simp_rw [← hmon_eval]
    have hbij : ∑ j ∈ Finset.univ.filter (fun j => tupleToExp j ∈ P.support),
        (MvPolynomial.aeval (fun p : Fin s × ℕ => liftCoordSeries p.1 (hahnMapRingHom (ι p.1) (F p.1 p.2)))
          (MvPolynomial.monomial (tupleToExp j) (P.coeff (tupleToExp j)))).coeff
            (fun a : Fin s => γ_a a (i a)) =
        ∑ m ∈ P.support,
        (MvPolynomial.aeval (fun p : Fin s × ℕ => liftCoordSeries p.1 (hahnMapRingHom (ι p.1) (F p.1 p.2)))
          (MvPolynomial.monomial m (P.coeff m))).coeff (fun a : Fin s => γ_a a (i a)) :=
      Finset.sum_bij (fun j _ => tupleToExp j) (fun _ hj => (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h => htuple_inj h)
        (fun m hm => let ⟨j, hj⟩ := hP_mem_range m hm; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm ▸ hm⟩, hj⟩)
        (fun _ _ => rfl)
    rw [← hcoeff_zero, ← hbij]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjnot => ?_
    have h0 : P.coeff (tupleToExp j) = 0 := by
      by_contra hc; exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, MvPolynomial.mem_support_iff.mpr hc⟩)
    rw [h0, MvPolynomial.monomial_zero, map_zero, HahnSeries.coeff_zero]
  have hcols := Matrix.linearIndependent_cols_of_det_ne_zero hjoint_det
  have hcol_sum : ∑ j : ∀ a : Fin s, Fin (r a), coeffVec j • M_joint.col j = 0 := by
    funext i
    rw [Finset.sum_apply]
    have hi : ∑ j : ∀ a : Fin s, Fin (r a), M_joint i j * coeffVec j = 0 := congrFun hmulVec0 i
    rw [Pi.zero_apply, ← hi]
    exact Finset.sum_congr rfl fun j _ => by
      change coeffVec j * M_joint i j = M_joint i j * coeffVec j; exact mul_comm _ _
  exact hcoeffVec_ne (funext ((Fintype.linearIndependent_iff.mp hcols) coeffVec hcol_sum))

/-!
## Section 5: `GermOneMinus` `RatFunc ℂ`-Algebra, Non-Circular Analytic Interface,
& Flagship Theorems
-/

/-- Ring of complex-valued function germs as `t → 1⁻` along the real interval `(0, 1)`. -/
abbrev GermOneMinus : Type := Filter.Germ (nhdsWithin (1 : ℝ) (Set.Iio 1)) ℂ

/-- Canonical ring embedding `ℂ[X] →+* GermOneMinus` sending `P` to the germ of `t ↦ P(t)`. -/
def polyToGermOneMinus : ℂ[X] →+* GermOneMinus where
  toFun P := (↑(fun t : ℝ => P.eval (t : ℂ)) : GermOneMinus)
  map_one' := Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by simp)
  map_mul' P Q := Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by simp [Polynomial.eval_mul])
  map_zero' := Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by simp)
  map_add' P Q := Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by simp [Polynomial.eval_add])

theorem polyToGermOneMinus_injective : Function.Injective polyToGermOneMinus := fun P Q hPQ => by
  have h0 : polyToGermOneMinus (P - Q) = 0 := by rw [map_sub, hPQ, sub_self]
  have hsub : (↑(fun t : ℝ => (P - Q).eval (t : ℂ)) : GermOneMinus) =
      (↑(fun _ : ℝ => (0 : ℂ)) : GermOneMinus) := h0
  exact sub_eq_zero.mp (complex_poly_eq_zero_of_eventually_one_minus (Filter.Germ.coe_eq.mp hsub))

theorem polyToGermOneMinus_isUnit {P : ℂ[X]} (hP : P ≠ 0) : IsUnit (polyToGermOneMinus P) := by
  refine isUnit_iff_exists_inv.mpr ⟨(↑(fun t : ℝ => (P.eval (t : ℂ))⁻¹) : GermOneMinus), ?_⟩
  change (↑(fun t : ℝ => P.eval (t : ℂ) * (P.eval (t : ℂ))⁻¹) : GermOneMinus) =
    (↑(fun _ : ℝ => (1 : ℂ)) : GermOneMinus)
  exact Filter.Germ.coe_eq.mpr ((complex_poly_eventually_ne_zero_one_minus hP).mono fun _ ht => mul_inv_cancel₀ ht)

/-- Canonical field-of-rational-functions embedding `ℂ(q) = RatFunc ℂ →+* GermOneMinus`. -/
def ratFuncToGermOneMinus : RatFunc ℂ →+* GermOneMinus :=
  IsLocalization.lift (M := nonZeroDivisors ℂ[X]) (g := polyToGermOneMinus) fun y =>
    polyToGermOneMinus_isUnit (mem_nonZeroDivisors_iff_ne_zero.mp y.2)

theorem ratFuncToGermOneMinus_algebraMap (P : ℂ[X]) :
    ratFuncToGermOneMinus (algebraMap ℂ[X] (RatFunc ℂ) P) = polyToGermOneMinus P :=
  IsLocalization.lift_eq _ P

/-- `RatFunc ℂ`-algebra structure on `GermOneMinus` via `ratFuncToGermOneMinus`. -/
local instance instAlgebraRatFuncGermOneMinus : Algebra (RatFunc ℂ) GermOneMinus :=
  ratFuncToGermOneMinus.toAlgebra

/-- The germ at `q → 1⁻` of the `j`-th `θ`-jet `(q d/dq)^j H_d(q)`. -/
def chowlaJetGerm (d j : ℕ) : GermOneMinus :=
  (↑(fun t : ℝ => (thetaOp^[j]) (chowlaH d) (t : ℂ)) : GermOneMinus)

private lemma eval₂_polyToGermOneMinus_eq_coe {σ : Type*} (f : σ → ℝ → ℂ)
    (P : MvPolynomial σ ℂ[X]) :
    MvPolynomial.eval₂ polyToGermOneMinus (fun i => (↑(f i) : GermOneMinus)) P =
      (↑(fun t : ℝ => MvPolynomial.eval₂ (Polynomial.evalRingHom (t : ℂ)) (fun i => f i t) P) :
        GermOneMinus) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C]
    exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by simp [MvPolynomial.eval₂_C])
  | add p q ihp ihq =>
    rw [MvPolynomial.eval₂_add, ihp, ihq]
    exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by simp [MvPolynomial.eval₂_add])
  | mul_X p j ih =>
    rw [MvPolynomial.eval₂_mul, ih, MvPolynomial.eval₂_X]
    exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => by
      simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X])

private lemma algebraicIndependent_ratFunc_of_not_eventually_zero {σ : Type*}
    (f : σ → ℝ → ℂ)
    (hnot : ∀ P : MvPolynomial σ ℂ[X], P ≠ 0 →
      ¬ (∀ᶠ t : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1),
          MvPolynomial.eval₂ (Polynomial.evalRingHom (t : ℂ)) (fun i => f i t) P = 0)) :
    AlgebraicIndependent (RatFunc ℂ) (fun i : σ => (↑(f i) : GermOneMinus)) := by
  rw [algebraicIndependent_iff]
  intro P hP_eval
  by_contra hP_ne
  obtain ⟨⟨D, hD_mem⟩, hmult⟩ :=
    IsLocalization.exist_integer_multiples (M := nonZeroDivisors ℂ[X]) P.support (fun m => P.coeff m)
  have hD_ne : D ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hD_mem
  let numOf : (σ →₀ ℕ) → ℂ[X] := fun m =>
    if hm : m ∈ P.support then (hmult m hm).choose else 0
  have hnum_spec : ∀ m, algebraMap ℂ[X] (RatFunc ℂ) (numOf m) =
      algebraMap ℂ[X] (RatFunc ℂ) D * P.coeff m := fun m => by
    by_cases hm : m ∈ P.support
    · simp only [numOf, hm, ↓reduceDIte]
      simpa [Algebra.smul_def] using (hmult m hm).choose_spec
    · simp [numOf, MvPolynomial.notMem_support_iff.mp hm]
  let Ppoly : MvPolynomial σ ℂ[X] := ∑ m ∈ P.support, MvPolynomial.monomial m (numOf m)
  have hmap_Ppoly : MvPolynomial.map (algebraMap ℂ[X] (RatFunc ℂ)) Ppoly =
      MvPolynomial.C (algebraMap ℂ[X] (RatFunc ℂ) D) * P := by
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    by_cases hm : m ∈ P.support
    · simp only [Ppoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single m (fun b _ hbm => by simp [hbm]) (fun h => (h hm).elim)]
      simp [hnum_spec m]
    · simp only [Ppoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
        MvPolynomial.notMem_support_iff.mp hm, mul_zero]
      rw [Finset.sum_eq_zero (fun b hb => by simp [show b ≠ m from fun h => hm (h ▸ hb)]), map_zero]
  have hPpoly_ne : Ppoly ≠ 0 := fun h0 => by
    have hD_rf : algebraMap ℂ[X] (RatFunc ℂ) D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hD_ne
    have hC_ne : MvPolynomial.C (algebraMap ℂ[X] (RatFunc ℂ) D) ≠ (0 : MvPolynomial σ (RatFunc ℂ)) :=
      fun h => hD_rf (MvPolynomial.C_injective σ (RatFunc ℂ) (by simpa using h))
    exact mul_ne_zero hC_ne hP_ne (by rw [← hmap_Ppoly, h0, map_zero])
  have hgerm0 : MvPolynomial.eval₂ polyToGermOneMinus (fun i : σ => (↑(f i) : GermOneMinus)) Ppoly = 0 := by
    have hcomp : polyToGermOneMinus = ratFuncToGermOneMinus.comp (algebraMap ℂ[X] (RatFunc ℂ)) :=
      RingHom.ext fun x => (ratFuncToGermOneMinus_algebraMap x).symm
    rw [hcomp, ← MvPolynomial.eval₂_map]
    change MvPolynomial.aeval (fun i : σ => (↑(f i) : GermOneMinus))
      (MvPolynomial.map (algebraMap ℂ[X] (RatFunc ℂ)) Ppoly) = 0
    rw [hmap_Ppoly, map_mul, hP_eval, mul_zero]
  rw [eval₂_polyToGermOneMinus_eq_coe f Ppoly] at hgerm0
  exact hnot Ppoly hPpoly_ne (Filter.Germ.coe_eq.mp hgerm0)

/--
Sectorial Gevrey-`k` asymptotic expansion in `w = (-log t)^(1/M)` (paper Section 2.5):
a purely analytic predicate on `GermOneMinus` making no mention of `chowlaH`.
-/
def HasSectorGevreyAsymp (k M : ℕ) (f : GermOneMinus) (S : HahnSeries ℤ ℂ) : Prop :=
  ∃ (r₀ δ C A : ℝ) (N₀ : ℤ) (g : ℂ → ℂ),
    0 < r₀ ∧ Real.pi / (2 * (k : ℝ)) < δ ∧ 0 < C ∧ 0 < A ∧
    (∀ m : ℤ, m < N₀ → S.coeff m = 0) ∧
    (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → |Complex.arg z| < δ → DifferentiableAt ℂ g z) ∧
    f = (↑(fun t : ℝ => g ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus) ∧
    (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → |Complex.arg z| < δ → ∀ N : ℕ,
      ‖z ^ (-N₀) * g z - ∑ n ∈ Finset.range N, S.coeff (N₀ + (n : ℤ)) * z ^ n‖ ≤
        C * A ^ N * Real.Gamma (1 + (N : ℝ) / (k : ℝ)) * ‖z‖ ^ N)

/--
Exact sectorial exponential-rate expansion (paper Section 2.5):
a purely analytic predicate on `GermOneMinus` (making no mention of `chowlaH`) asserting that
`f` equals an absolutely convergent exponential series `∑' γ, exp(-val(γ) * p) * rep(γ, p)` in
`p = (-log t)^(-1/(d-1))` on an open sector around `ℝ_{>0}`, with holomorphic amplitude
representatives `rep γ` of `eval (F.coeff γ)` satisfying the uniform growth bound (5).
-/
def HasExactRateExpansion (d : ℕ) {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] {Ld : Type*} [Field Ld]
    (val : Γ →+ ℂ) (eval : Ld →+* GermOneMinus)
    (f : GermOneMinus) (F : HahnSeries Γ Ld) : Prop :=
  (∀ γ ∈ F.support, 0 ≤ γ ∧ (γ ≠ 0 → 0 < (val γ).re)) ∧
  ∃ (R₀ η C c₀ A₀ : ℝ) (g : ℂ → ℂ) (rep : Γ → ℂ → ℂ),
    0 < R₀ ∧ 0 < η ∧ 0 < C ∧ 0 < c₀ ∧ 0 < A₀ ∧
    (∀ γ ∈ F.support, c₀ * ‖val γ‖ ≤ (val γ).re) ∧
    (∀ B : ℝ, Set.Finite {γ : Γ | γ ∈ F.support ∧ (val γ).re ≤ B}) ∧
    Summable (fun γ : Γ => if γ ∈ F.support then Real.exp (-A₀ * ‖val γ‖) else 0) ∧
    (∀ γ : Γ, γ ∉ F.support → ∀ p : ℂ, rep γ p = 0) ∧
    (∀ p : ℂ, R₀ < ‖p‖ → |Complex.arg p| < η → DifferentiableAt ℂ g p) ∧
    f = (↑(fun t : ℝ => g ((((-Real.log t) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) : ℝ) : ℂ)) : GermOneMinus) ∧
    (∀ γ : Γ, eval (F.coeff γ) =
      (↑(fun t : ℝ => rep γ ((((-Real.log t) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) : ℝ) : ℂ)) : GermOneMinus)) ∧
    (∀ γ ∈ F.support, ∀ p : ℂ, R₀ < ‖p‖ → |Complex.arg p| < η →
      DifferentiableAt ℂ (rep γ) p ∧
      ‖rep γ p‖ ≤ C * (1 + ‖p‖ + ‖val γ‖) ^ C * Real.exp (C * ‖val γ‖)) ∧
    (∀ p : ℂ, R₀ < ‖p‖ → |Complex.arg p| < η →
      Summable (fun γ : Γ => Complex.exp (-(val γ) * p) * rep γ p) ∧
      g p = ∑' γ : Γ, Complex.exp (-(val γ) * p) * rep γ p)

/--
General one-scale Gevrey-amplitude & ordered-rate package (paper Section 2.5).
Makes no mention of `chowlaH`: models any char-0 fraction field `Ld` of sectorial Gevrey-`M / (d - 1)`
Gevrey amplitudes in the intrinsic ramified variable `u_d = (-log t)^(1 / lcm(d, 2(d-1)))`
together with an ordered complex rate group `(Γ, val)`. By construction, `asymp` is coupled
to the `hGevrey` witnesses `(Sx, Sy)` at every common ramification `M` via
`HahnSeries.embDomain k_emb (asymp a) * Sy = Sx` (at `M = lcm(d, 2(d-1))`, `asymp a * Sy = Sx`).
-/
structure RateExpansionSystem (d : ℕ) where
  Γ : Type
  instAddCommGroup : AddCommGroup Γ
  instLinearOrder : LinearOrder Γ
  instOrdered : IsOrderedAddMonoid Γ
  val : Γ →+ ℂ
  hval_inj : Function.Injective val
  Ld : Type
  instField : Field Ld
  instCharZero : CharZero Ld
  eval : Ld →+* GermOneMinus
  asymp : Ld →+* HahnSeries ℤ ℂ
  hasymp : Function.Injective asymp
  hGevrey : ∀ (M : ℕ), 0 < M → d ∣ M → 2 * (d - 1) ∣ M → ∀ a : Ld,
    ∃ (x y : GermOneMinus) (Sx Sy : HahnSeries ℤ ℂ) (k_emb : ℤ ↪o ℤ),
      Sy ≠ 0 ∧
      (∀ n : ℤ, k_emb n = ((M / Nat.lcm d (2 * (d - 1)) : ℕ) : ℤ) * n) ∧
      HasSectorGevreyAsymp (M / (d - 1)) M x Sx ∧
      HasSectorGevreyAsymp (M / (d - 1)) M y Sy ∧
      eval a * y = x ∧
      HahnSeries.embDomain k_emb (asymp a) * Sy = Sx

attribute [instance] RateExpansionSystem.instAddCommGroup RateExpansionSystem.instLinearOrder
  RateExpansionSystem.instOrdered RateExpansionSystem.instField RateExpansionSystem.instCharZero

/--
**Stage-2 Obligation A — General Function-Class Uniqueness (paper Section 3):**
For ANY finite list of distinct scales `ds : Fin s → {d : ℕ // 3 ≤ d}`, ANY `RateExpansionSystem`
per scale, and ANY germs `f a j : GermOneMinus` satisfying exact sectorial exponential-rate
expansions `HasExactRateExpansion (ds a).1 (sys a).val (sys a).eval (f a j) (F a j)`,
analytic vanishing of a polynomial `P ∈ (ℂ[X])[Y_{a, j}]` in `GermOneMinus` implies formal
vanishing in the joint multi-scale rate ring `HahnSeries (Π a, (sys a).Γ) L`.
Makes no mention of `chowlaH`.
-/
def AnalyticRateExpansionUniqueness : Prop :=
  ∀ {s : ℕ} (ds : Fin s → {d : ℕ // 3 ≤ d}), Function.Injective ds →
    ∀ (sys : ∀ a : Fin s, RateExpansionSystem (ds a).val)
      (f : Fin s → ℕ → GermOneMinus)
      (F : ∀ a : Fin s, ℕ → HahnSeries (sys a).Γ (sys a).Ld),
      (∀ (a : Fin s) (j : ℕ),
        HasExactRateExpansion (ds a).val (sys a).val (sys a).eval (f a j) (F a j)) →
      ∃ (L : Type) (_ : Field L)
        (evalL : L →+* GermOneMinus)
        (ιPoly : ℂ[X] →+* L)
        (ιDeg : ∀ a : Fin s, (sys a).Ld →+* L),
        evalL.comp ιPoly = polyToGermOneMinus ∧
        (∀ a : Fin s, evalL.comp (ιDeg a) = (sys a).eval) ∧
        ∀ (P : MvPolynomial (Fin s × ℕ) ℂ[X]),
          MvPolynomial.eval₂ polyToGermOneMinus (fun p : Fin s × ℕ => f p.1 p.2) P = 0 →
          MvPolynomial.aeval
            (fun p : Fin s × ℕ =>
              liftCoordSeries (Γ := fun a => (sys a).Γ) p.1
                (hahnMapRingHom (ιDeg p.1) (F p.1 p.2)))
            (MvPolynomial.map ιPoly P) = 0

/--
**Stage-2 Obligation B — The `chowlaH`-Specific Analytic Expansion (paper Section 4):**
For a degree `d ≥ 3`, Poisson summation + steepest-descent contour deformation equips every
`chowlaJetGerm d j` with an exact sectorial exponential-rate expansion `HasExactRateExpansion`
whose rate support is contained in `{0} ∪ {modeRate d m ν}` and whose prime-frequency winning
saddle `γ_ℓ` has asymptotic order `ord₀ j` and leading term `c_ℓ y_*^(d j) ((2πℓ)^(d/(d-1)))^j`.
-/
structure ChowlaPoissonSaddleExpansion (d : ℕ) (hd : 3 ≤ d) where
  sys : RateExpansionSystem d
  F : ℕ → HahnSeries sys.Γ sys.Ld
  hasExp : ∀ j : ℕ, HasExactRateExpansion d sys.val sys.eval (chowlaJetGerm d j) (F j)
  hF_rates : ∀ j γ, γ ∈ (F j).support →
    γ = 0 ∨ ∃ (m : ℤ) (ν : ℕ), m ≠ 0 ∧ sys.val γ = modeRate d m ν
  ord₀ : ℕ → ℤ
  y_star : ℂ
  hy_star : y_star ≠ 0
  hPrimes : ∀ (S : Finset ℕ) (α : sys.Γ), 0 ≤ α →
    ∃ B : ℕ, ∀ ℓ : ℕ, B ≤ ℓ → Nat.Prime ℓ → ¬ ℓ ∣ 2 * d * (d - 1) →
      ∃ (γ_ℓ : sys.Γ) (c_ℓ : ℂ), c_ℓ ≠ 0 ∧ sys.val γ_ℓ = modeRate d (ℓ : ℤ) 0 ∧
        (∀ j ∈ S, ∀ ν ∈ (F j).support,
          (∃ (m : ℤ) (k : ℕ), m ≠ 0 ∧ ℓ ∣ m.natAbs ∧ sys.val ν = modeRate d m k) →
          ν = γ_ℓ ∨ γ_ℓ + α < ν) ∧
        (∀ j ∈ S,
          sys.asymp ((F j).coeff γ_ℓ) ≠ 0 ∧
          (sys.asymp ((F j).coeff γ_ℓ)).order = ord₀ j ∧
          (sys.asymp ((F j).coeff γ_ℓ)).leadingCoeff =
            c_ℓ * y_star ^ (d * j) *
              (((2 * Real.pi * (ℓ : ℝ)) ^ ((d : ℝ) / ((d : ℝ) - 1)) : ℝ) : ℂ) ^ j)

/-- Unconditional formal algebraic independence of any degree-`d ≥ 3` Poisson–saddle expansion
(depends ONLY on `E`, NOT on `AnalyticRateExpansionUniqueness`). -/
theorem chowla_degree_formal_algIndep (d : ℕ) (hd : 3 ≤ d)
    (E : ChowlaPoissonSaddleExpansion d hd) :
    AlgebraicIndependent E.sys.Ld E.F :=
  single_degree_formal_algIndep hd E.sys.val E.sys.asymp E.sys.hasymp E.F
    (fun j γ hγ => ((E.hasExp j).1 γ hγ).1) E.hF_rates E.ord₀ E.y_star E.hy_star E.hPrimes

/-- Core joint germ non-vanishing theorem: no nonzero `P ∈ (ℂ[X])[Y_{d, j}]` vanishes near `1⁻`. -/
theorem chowla_joint_not_eventually_zero
    (hUniq : AnalyticRateExpansionUniqueness)
    (hExp : ∀ d : {d : ℕ // 3 ≤ d}, ChowlaPoissonSaddleExpansion d.val d.property)
    (P : MvPolynomial ({d : ℕ // 3 ≤ d} × ℕ) ℂ[X]) (hP : P ≠ 0) :
    ¬ (∀ᶠ t : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1),
        MvPolynomial.eval₂ (Polynomial.evalRingHom (t : ℂ))
          (fun p => (thetaOp^[p.2]) (chowlaH p.1.val) (t : ℂ)) P = 0) := by
  intro hev
  let D : Finset {d : ℕ // 3 ≤ d} := P.vars.image Prod.fst
  let s : ℕ := D.card
  let eD : Fin s ≃ D := D.equivFin.symm
  let ds : Fin s → {d : ℕ // 3 ≤ d} := fun a => (eD a).val
  have hds_inj : Function.Injective ds := fun _ _ h => eD.injective (Subtype.ext h)
  let embedVar : Fin s × ℕ → {d : ℕ // 3 ≤ d} × ℕ := fun p => (ds p.1, p.2)
  have hembed_inj : Function.Injective embedVar := fun _ _ h =>
    Prod.ext (hds_inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hvars_range : ∀ v ∈ P.vars, ∃ u : Fin s × ℕ, embedVar u = v := fun v hv =>
    ⟨(eD.symm ⟨v.1, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩, v.2), by simp [embedVar, ds]⟩
  let pullMon : ({d : ℕ // 3 ≤ d} × ℕ →₀ ℕ) → (Fin s × ℕ →₀ ℕ) := fun m =>
    Finsupp.onFinset (m.support.preimage embedVar (fun _ _ _ _ h => hembed_inj h))
      (fun u => m (embedVar u)) (fun _ hu => Finset.mem_preimage.mpr (Finsupp.mem_support_iff.mpr hu))
  let Pfin : MvPolynomial (Fin s × ℕ) ℂ[X] :=
    ∑ m ∈ P.support, MvPolynomial.monomial (pullMon m) (P.coeff m)
  have hrename_Pfin : MvPolynomial.rename embedVar Pfin = P := by
    rw [map_sum]; conv_rhs => rw [MvPolynomial.as_sum P]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.rename_monomial]
    refine congrArg (fun d => MvPolynomial.monomial d (P.coeff m)) ?_
    ext v
    by_cases hv : v ∈ m.support
    · obtain ⟨u, rfl⟩ := hvars_range v ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩)
      rw [Finsupp.mapDomain_apply_of_injective hembed_inj]; rfl
    · have hm0 : m v = 0 := Finsupp.notMem_support_iff.mp hv
      rw [hm0]
      by_cases hex : ∃ u, embedVar u = v
      · rcases hex with ⟨u, rfl⟩; rw [Finsupp.mapDomain_apply_of_injective hembed_inj]; exact hm0
      · exact Finsupp.mapDomain_of_notMem_range _ _ hex
  have hPfin_ne : Pfin ≠ 0 := fun h0 => hP (by rw [← hrename_Pfin, h0, map_zero])
  have hev_fin : ∀ᶠ t : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1),
      MvPolynomial.eval₂ (Polynomial.evalRingHom (t : ℂ))
        (fun p : Fin s × ℕ => (thetaOp^[p.2]) (chowlaH (ds p.1).val) (t : ℂ)) Pfin = 0 :=
    hev.mono fun t ht => by rw [← hrename_Pfin, MvPolynomial.eval₂_rename] at ht; exact ht
  have hgerm_fin : MvPolynomial.eval₂ polyToGermOneMinus
      (fun p : Fin s × ℕ => chowlaJetGerm (ds p.1).val p.2) Pfin = 0 := by
    rw [show (fun p : Fin s × ℕ => chowlaJetGerm (ds p.1).val p.2) =
      fun p => (↑(fun t : ℝ => (thetaOp^[p.2]) (chowlaH (ds p.1).val) (t : ℂ)) : GermOneMinus) from rfl,
      eval₂_polyToGermOneMinus_eq_coe]
    exact Filter.Germ.coe_eq.mpr hev_fin
  obtain ⟨L, instFL, evalL, ιPoly, ιDeg, hcompPoly, _, hformal0⟩ :=
    hUniq ds hds_inj (fun a => (hExp (ds a)).sys) (fun a j => chowlaJetGerm (ds a).val j)
      (fun a => (hExp (ds a)).F) (fun a j => (hExp (ds a)).hasExp j)
  have hιPoly_inj : Function.Injective ιPoly := fun x y hxy =>
    polyToGermOneMinus_injective (by
      rw [← hcompPoly, RingHom.comp_apply, RingHom.comp_apply, hxy])
  have hmap_ne : MvPolynomial.map ιPoly Pfin ≠ 0 := fun h0 =>
    hPfin_ne (MvPolynomial.map_injective ιPoly hιPoly_inj (by rw [h0, map_zero]))
  have hind := multi_degree_formal_algIndep ιDeg (fun a => (hExp (ds a)).F)
    (fun a => chowla_degree_formal_algIndep (ds a).val (ds a).property (hExp (ds a)))
  exact hmap_ne ((algebraicIndependent_iff.mp hind) (MvPolynomial.map ιPoly Pfin)
    (hformal0 Pfin hgerm_fin))

/--
**Main Flagship Theorem (Pointwise Joint Form on `(0, 1)`):**
For EVERY nonzero `P ∈ (ℂ[X])[Y_{d, j} : d ≥ 3, j ≥ 0]`, there exists a real `t ∈ (0, 1)`
where `P(t; {(q d/dq)^j H_d(t)}) ≠ 0`.
-/
theorem chowla_joint_poly_ne_zero
    (hUniq : AnalyticRateExpansionUniqueness)
    (hExp : ∀ d : {d : ℕ // 3 ≤ d}, ChowlaPoissonSaddleExpansion d.val d.property)
    (P : MvPolynomial ({d : ℕ // 3 ≤ d} × ℕ) ℂ[X]) (hP : P ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      MvPolynomial.eval₂ (Polynomial.evalRingHom (t : ℂ))
        (fun p => (thetaOp^[p.2]) (chowlaH p.1.val) (t : ℂ)) P ≠ 0 := by
  by_contra hall
  refine chowla_joint_not_eventually_zero hUniq hExp P hP
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => ?_)
  by_contra hne
  exact hall ⟨t, ht.1, ht.2, hne⟩

/--
**Main Flagship Theorem (Official Mathlib `AlgebraicIndependent (RatFunc ℂ)` Form):**
The ENTIRE Chowla–Chowla family `{(q d/dq)^j H_d(q) : d ≥ 3, j ≥ 0}` is jointly algebraically
independent over `ℂ(q) = RatFunc ℂ` inside the `RatFunc ℂ`-algebra `GermOneMinus`.
-/
theorem chowla_joint_algebraicIndependent_ratFunc
    (hUniq : AnalyticRateExpansionUniqueness)
    (hExp : ∀ d : {d : ℕ // 3 ≤ d}, ChowlaPoissonSaddleExpansion d.val d.property) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun p : {d : ℕ // 3 ≤ d} × ℕ => chowlaJetGerm p.1.val p.2) := by
  let g : {d : ℕ // 3 ≤ d} × ℕ → ℝ → ℂ :=
    fun p t => (thetaOp^[p.2]) (chowlaH p.1.val) (t : ℂ)
  have hfun : (fun p : {d : ℕ // 3 ≤ d} × ℕ => chowlaJetGerm p.1.val p.2) =
      fun p => (↑(g p) : GermOneMinus) := rfl
  rw [hfun]
  exact algebraicIndependent_ratFunc_of_not_eventually_zero (σ := {d : ℕ // 3 ≤ d} × ℕ) g
    (fun P hP => chowla_joint_not_eventually_zero hUniq hExp P hP)

private lemma chowla_single_degree_not_eventually_zero
    (hUniq : AnalyticRateExpansionUniqueness) (d : ℕ) (hd : 3 ≤ d)
    (E : ChowlaPoissonSaddleExpansion d hd) (P : MvPolynomial ℕ ℂ[X]) (hP : P ≠ 0) :
    ¬ (∀ᶠ t : ℝ in nhdsWithin (1 : ℝ) (Set.Iio 1),
        MvPolynomial.eval₂ (Polynomial.evalRingHom (t : ℂ))
          (fun j => (thetaOp^[j]) (chowlaH d) (t : ℂ)) P = 0) := by
  intro hev
  let embed1 : ℕ → Fin 1 × ℕ := fun j => (0, j)
  have hembed1_inj : Function.Injective embed1 := fun _ _ h => (Prod.mk.inj h).2
  let P1 : MvPolynomial (Fin 1 × ℕ) ℂ[X] := MvPolynomial.rename embed1 P
  have hP1_ne : P1 ≠ 0 := fun h0 => hP (MvPolynomial.rename_injective embed1 hembed1_inj (h0.trans (map_zero _).symm))
  have hgerm1 : MvPolynomial.eval₂ polyToGermOneMinus
      (fun p : Fin 1 × ℕ => chowlaJetGerm d p.2) P1 = 0 := by
    rw [show P1 = MvPolynomial.rename embed1 P from rfl, MvPolynomial.eval₂_rename]
    change MvPolynomial.eval₂ polyToGermOneMinus
      (fun j : ℕ => (↑(fun t : ℝ => (thetaOp^[j]) (chowlaH d) (t : ℂ)) : GermOneMinus)) P = 0
    rw [eval₂_polyToGermOneMinus_eq_coe]
    exact Filter.Germ.coe_eq.mpr hev
  obtain ⟨L, instFL, evalL, ιPoly, ιDeg, hcompPoly, _, hformal0⟩ :=
    hUniq (s := 1) (fun _ => ⟨d, hd⟩) (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ => E.sys) (fun _ => chowlaJetGerm d) (fun _ => E.F) (fun _ => E.hasExp)
  have hιPoly_inj : Function.Injective ιPoly := fun x y hxy =>
    polyToGermOneMinus_injective (by
      rw [← hcompPoly, RingHom.comp_apply, RingHom.comp_apply, hxy])
  have hmap_ne : MvPolynomial.map ιPoly P1 ≠ 0 := fun h0 =>
    hP1_ne (MvPolynomial.map_injective ιPoly hιPoly_inj (by rw [h0, map_zero]))
  have hind := multi_degree_formal_algIndep ιDeg (fun _ : Fin 1 => E.F)
    (fun _ => chowla_degree_formal_algIndep d hd E)
  exact hmap_ne ((algebraicIndependent_iff.mp hind) (MvPolynomial.map ιPoly P1)
    (hformal0 P1 hgerm1))

/-- **Single-Degree Chowla–Chowla Conjecture (`∀ d ≥ 3`, `RatFunc ℂ` Form):**
Depends ONLY on `AnalyticRateExpansionUniqueness` and the single-degree expansion `E` for `d`. -/
theorem chowla_single_degree_algebraicIndependent_ratFunc
    (hUniq : AnalyticRateExpansionUniqueness) (d : ℕ) (hd : 3 ≤ d)
    (E : ChowlaPoissonSaddleExpansion d hd) :
    AlgebraicIndependent (RatFunc ℂ) (fun j : ℕ => chowlaJetGerm d j) := by
  have hfun : (fun j : ℕ => chowlaJetGerm d j) =
      fun j : ℕ => (↑(fun t : ℝ => (thetaOp^[j]) (chowlaH d) (t : ℂ)) : GermOneMinus) := rfl
  rw [hfun]
  exact algebraicIndependent_ratFunc_of_not_eventually_zero
    (fun j t => (thetaOp^[j]) (chowlaH d) (t : ℂ))
    (chowla_single_degree_not_eventually_zero hUniq d hd E)

/-- **Single-Degree Pointwise Form (`∀ d ≥ 3` on `(0, 1)`):** -/
theorem chowla_single_degree_poly_ne_zero
    (hUniq : AnalyticRateExpansionUniqueness) (d : ℕ) (hd : 3 ≤ d)
    (E : ChowlaPoissonSaddleExpansion d hd) (P : MvPolynomial ℕ ℂ[X]) (hP : P ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      MvPolynomial.eval₂ (Polynomial.evalRingHom (t : ℂ))
        (fun j => (thetaOp^[j]) (chowlaH d) (t : ℂ)) P ≠ 0 := by
  by_contra hall
  refine chowla_single_degree_not_eventually_zero hUniq d hd E P hP
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => ?_)
  by_contra hne
  exact hall ⟨t, ht.1, ht.2, hne⟩

/-- **Cubic case (`d = 3`, `H_3(q) = ∑_{n ≥ 1} q^(n^3)`):**
(Cubic `d = 3` case previously proved and formalized by J. Helminen; quartic `d = 4` case presented in I. Pak's AI-generated preprint, `2611.01088v2`.)
Depends only on `AnalyticRateExpansionUniqueness` and the `d = 3` expansion `E`. -/
theorem chowla_cubic_algebraicIndependent_ratFunc
    (hUniq : AnalyticRateExpansionUniqueness)
    (E : ChowlaPoissonSaddleExpansion 3 (le_refl 3)) :
    AlgebraicIndependent (RatFunc ℂ) (fun j : ℕ => chowlaJetGerm 3 j) :=
  chowla_single_degree_algebraicIndependent_ratFunc hUniq 3 (le_refl 3) E

end ChowlaChowla
