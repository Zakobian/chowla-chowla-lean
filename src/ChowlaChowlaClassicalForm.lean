/-
  ChowlaChowlaClassicalForm.lean — Lean 4.36.0 + Mathlib v4.36.0

  The classical form of the Chowla–Chowla theorem: `H_d(q) = ∑_{n ≥ 1} q^(n^d)` satisfies no
  algebraic differential equation (in the ordinary derivative `d/dq`) over `ℂ(q)`, for every
  `d ≥ 3`, jointly in `d`.

  `ChowlaChowlaUnconditional.lean` states the theorem for the Euler jets `θ^j H_d`, `θ = q d/dq`,
  as germs at `1⁻`. This file formalizes the two paper-level steps that pass to the classical form:
    * the Stirling change of basis `θ^k f = ∑_{j ≤ k} S(k, j) q^j f^{(j)}` on the open unit disk
      (`thetaOp_iterate_eq_sum`), which is triangular with unit-diagonal `q^k` invertible in
      `ℂ(q)`, so algebraic independence over `ℂ(q)` transfers from θ-jets to ordinary derivatives
      (`algebraicIndependent_derivGerm_of_thetaGerm`);
    * restriction from the disk to `(0, 1)` (the pointwise and disk forms below).
-/

import ChowlaChowlaUnconditional

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Polynomial
open Finset

namespace ChowlaChowla

attribute [local instance] instAlgebraRatFuncGermOneMinus

/-! ### Stirling numbers of the second kind -/

/-- Stirling numbers of the second kind `S(k, j)`, via `S(k+1, j+1) = (j+1) S(k, j+1) + S(k, j)`. -/
def thetaStirling : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | k + 1, j + 1 => (j + 1) * thetaStirling k (j + 1) + thetaStirling k j

theorem thetaStirling_eq_zero_of_lt : ∀ {k j : ℕ}, k < j → thetaStirling k j = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, j + 1, h => by
      have h1 : k < j + 1 := by omega
      have h2 : k < j := by omega
      simp [thetaStirling, thetaStirling_eq_zero_of_lt h1, thetaStirling_eq_zero_of_lt h2]

theorem thetaStirling_self : ∀ k : ℕ, thetaStirling k k = 1
  | 0 => rfl
  | k + 1 => by
      simp [thetaStirling, thetaStirling_eq_zero_of_lt (Nat.lt_succ_self k), thetaStirling_self k]

/-! ### The change of basis `θ^k = ∑ S(k, j) q^j (d/dq)^j` -/

private theorem mul_natCast_mul_pow_pred (z : ℂ) (j : ℕ) :
    z * ((j : ℂ) * z ^ (j - 1)) = (j : ℂ) * z ^ j := by
  rcases j with _ | m
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; ring

private theorem theta_sum_step (k : ℕ) (z : ℂ) (D : ℕ → ℂ) :
    z * ∑ j ∈ range (k + 1), (thetaStirling k j : ℂ) *
        ((j : ℂ) * z ^ (j - 1) * D j + z ^ j * D (j + 1)) =
      ∑ j ∈ range (k + 2), (thetaStirling (k + 1) j : ℂ) * z ^ j * D j := by
  rw [Finset.mul_sum]
  have hterm : ∀ j, z * ((thetaStirling k j : ℂ) * ((j : ℂ) * z ^ (j - 1) * D j + z ^ j * D (j + 1)))
      = (thetaStirling k j : ℂ) * (j : ℂ) * z ^ j * D j +
          (thetaStirling k j : ℂ) * z ^ (j + 1) * D (j + 1) := by
    intro j
    calc _ = (thetaStirling k j : ℂ) * (z * ((j : ℂ) * z ^ (j - 1))) * D j +
          (thetaStirling k j : ℂ) * (z ^ j * z) * D (j + 1) := by ring
      _ = _ := by rw [mul_natCast_mul_pow_pred, ← pow_succ]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun j => (thetaStirling (k + 1) j : ℂ) * z ^ j * D j),
    Finset.sum_range_succ' (fun j => (thetaStirling k j : ℂ) * (j : ℂ) * z ^ j * D j)]
  have hext : ∑ j ∈ range k, (thetaStirling k (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) * z ^ (j + 1) * D (j + 1)
      = ∑ j ∈ range (k + 1),
          (thetaStirling k (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) * z ^ (j + 1) * D (j + 1) := by
    rw [Finset.sum_range_succ, thetaStirling_eq_zero_of_lt (Nat.lt_succ_self k)]; simp
  rw [hext]
  simp only [thetaStirling, Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, mul_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem differentiableOn_iteratedDeriv_of_isOpen {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) : ∀ j : ℕ, DifferentiableOn ℂ (iteratedDeriv j g) U
  | 0 => by simpa [iteratedDeriv_zero] using hg
  | j + 1 => by
      rw [iteratedDeriv_succ]
      exact (differentiableOn_iteratedDeriv_of_isOpen hU hg j).deriv hU

/-- **Stirling change of basis.** On an open set where `g` is holomorphic,
`θ^k g = ∑_{j ≤ k} S(k, j) q^j g^{(j)}` with `θ = q d/dq`. -/
theorem thetaOp_iterate_eq_sum {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (k : ℕ) :
    ∀ z ∈ U, (thetaOp^[k]) g z =
      ∑ j ∈ range (k + 1), (thetaStirling k j : ℂ) * z ^ j * iteratedDeriv j g z := by
  induction k with
  | zero => intro z _; simp [thetaStirling]
  | succ k ih =>
    intro z hz
    have hD := differentiableOn_iteratedDeriv_of_isOpen hU hg
    have hev : (thetaOp^[k]) g =ᶠ[nhds z]
        (fun w => ∑ j ∈ range (k + 1), (thetaStirling k j : ℂ) * w ^ j * iteratedDeriv j g w) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) ih
    have hderiv : HasDerivAt
        (fun w => ∑ j ∈ range (k + 1), (thetaStirling k j : ℂ) * w ^ j * iteratedDeriv j g w)
        (∑ j ∈ range (k + 1), (thetaStirling k j : ℂ) *
          ((j : ℂ) * z ^ (j - 1) * iteratedDeriv j g z + z ^ j * iteratedDeriv (j + 1) g z)) z := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have h1 : HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g z) z := by
        rw [iteratedDeriv_succ]
        exact ((hD j).differentiableAt (hU.mem_nhds hz)).hasDerivAt
      have h2 := ((hasDerivAt_pow j z).mul h1).const_mul (thetaStirling k j : ℂ)
      convert h2 using 1
      · funext w; simp only [Pi.mul_apply]; ring
    rw [Function.iterate_succ_apply', thetaOp, hev.deriv_eq, hderiv.deriv]
    exact theta_sum_step k z (fun j => iteratedDeriv j g z)

/-! ### Holomorphy of `H_d` on the unit disk -/

theorem chowlaH_differentiableOn (d : ℕ) (hd : 1 ≤ d) :
    DifferentiableOn ℂ (chowlaH d) (Metric.ball 0 1) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := by simpa using hz
  set r : ℝ := (‖z‖ + 1) / 2 with hr_def
  have hr1 : r < 1 := by rw [hr_def, div_lt_iff₀ two_pos]; linarith
  have hzr : ‖z‖ < r := by rw [hr_def, lt_div_iff₀ two_pos]; linarith
  have hr0 : 0 ≤ r := le_trans (norm_nonneg z) hzr.le
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, w ^ ((n + 1) ^ d)) (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun n : ℕ => r ^ (n + 1)) ?_
      (fun n => (differentiable_pow _).differentiableOn) Metric.isOpen_ball ?_
    · simpa [pow_succ] using (summable_geometric_of_lt_one hr0 hr1).mul_right r
    · intro n w hw
      rw [norm_pow]
      have hw' : ‖w‖ ≤ r := le_of_lt (by simpa using hw)
      calc ‖w‖ ^ ((n + 1) ^ d) ≤ r ^ ((n + 1) ^ d) := pow_le_pow_left₀ (norm_nonneg _) hw' _
        _ ≤ r ^ (n + 1) := pow_le_pow_of_le_one hr0 hr1.le (Nat.le_self_pow (by omega) _)
  have hat : DifferentiableAt ℂ (fun w : ℂ => ∑' n : ℕ, w ^ ((n + 1) ^ d)) z :=
    hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa using hzr))
  exact hat.differentiableWithinAt

/-! ### Transfer of algebraic independence from θ-jets to ordinary derivatives -/

/-- The germ at `1⁻` of the `k`-th ordinary complex derivative `(d/dq)^k H_d`. -/
noncomputable def chowlaDerivGerm (d k : ℕ) : GermOneMinus :=
  (↑(fun t : ℝ => iteratedDeriv k (chowlaH d) (t : ℂ)) : GermOneMinus)

private theorem germ_finset_sum' {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ) :
    (∑ i ∈ S, (↑(f i) : GermOneMinus)) = (↑(fun t => ∑ i ∈ S, f i t) : GermOneMinus) := by
  classical
  induction S using Finset.induction with
  | empty => rfl
  | insert a S ha ih => rw [Finset.sum_insert ha, ih]; simp_rw [Finset.sum_insert ha]; rfl

private theorem eval₂_polyToGerm_coe {σ : Type*} (f : σ → ℝ → ℂ) (P : MvPolynomial σ ℂ[X]) :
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

/-- **Transfer.** For any family of functions holomorphic on the unit disk, joint algebraic
independence over `ℂ(q)` of the θ-jet germs at `1⁻` implies joint algebraic independence over
`ℂ(q)` of the ordinary-derivative germs at `1⁻`. -/
theorem algebraicIndependent_derivGerm_of_thetaGerm {ι : Type*} (g : ι → ℂ → ℂ)
    (hg : ∀ i, DifferentiableOn ℂ (g i) (Metric.ball 0 1))
    (hθ : AlgebraicIndependent (RatFunc ℂ)
      (fun p : ι × ℕ => (↑(fun t : ℝ => (thetaOp^[p.2]) (g p.1) (t : ℂ)) : GermOneMinus))) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun p : ι × ℕ => (↑(fun t : ℝ => iteratedDeriv p.2 (g p.1) (t : ℂ)) : GermOneMinus)) := by
  classical
  let cf : ℕ → ℕ → RatFunc ℂ := fun k j =>
    algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C (thetaStirling k j : ℂ) * Polynomial.X ^ j)
  let σ : MvPolynomial (ι × ℕ) (RatFunc ℂ) →ₐ[RatFunc ℂ] MvPolynomial (ι × ℕ) (RatFunc ℂ) :=
    MvPolynomial.aeval fun p => ∑ j ∈ range (p.2 + 1),
      MvPolynomial.C (cf p.2 j) * MvPolynomial.X (p.1, j)
  -- (1) evaluating derivative germs after `σ` gives the θ-jet germs
  have hcomp : (MvPolynomial.aeval (fun p : ι × ℕ =>
        (↑(fun t : ℝ => iteratedDeriv p.2 (g p.1) (t : ℂ)) : GermOneMinus))).comp σ =
      MvPolynomial.aeval (fun p : ι × ℕ =>
        (↑(fun t : ℝ => (thetaOp^[p.2]) (g p.1) (t : ℂ)) : GermOneMinus)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, k⟩
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, σ, map_sum, map_mul, MvPolynomial.aeval_C]
    have hcoef : ∀ j, algebraMap (RatFunc ℂ) GermOneMinus (cf k j) =
        (↑(fun t : ℝ => (thetaStirling k j : ℂ) * (t : ℂ) ^ j) : GermOneMinus) := by
      intro j
      change ratFuncToGermOneMinus (algebraMap ℂ[X] (RatFunc ℂ) _) = _
      rw [ratFuncToGermOneMinus_algebraMap]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun t => by simp)
    simp_rw [hcoef, ← Filter.Germ.coe_mul]
    rw [germ_finset_sum']
    refine Filter.Germ.coe_eq.mpr
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => ?_)
    have htU : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht.1]
      exact ht.2
    show (∑ j ∈ range (k + 1), ((fun t : ℝ => (thetaStirling k j : ℂ) * (t : ℂ) ^ j) *
        fun t : ℝ => iteratedDeriv j (g i) (t : ℂ)) t) = (thetaOp^[k]) (g i) (t : ℂ)
    rw [thetaOp_iterate_eq_sum Metric.isOpen_ball (hg i) k _ htU]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Pi.mul_apply]
  -- (2) `σ` is surjective: it is triangular with invertible diagonal `q^k`
  have hXmem : ∀ i k, MvPolynomial.X (i, k) ∈ σ.range := by
    intro i k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hrest : ∑ j ∈ range k, MvPolynomial.C (cf k j) * MvPolynomial.X (i, j) ∈ σ.range := by
        refine Subalgebra.sum_mem _ fun j hj => Subalgebra.mul_mem _ ?_ (ih j (mem_range.mp hj))
        rw [← MvPolynomial.algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _
      have hu : cf k k ≠ 0 := by
        simp only [cf, thetaStirling_self, Nat.cast_one, map_one, one_mul]
        exact (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr
          (pow_ne_zero _ Polynomial.X_ne_zero)
      have hσX : σ (MvPolynomial.X (i, k)) =
          (∑ j ∈ range k, MvPolynomial.C (cf k j) * MvPolynomial.X (i, j)) +
            MvPolynomial.C (cf k k) * MvPolynomial.X (i, k) := by
        simp only [σ, MvPolynomial.aeval_X]
        rw [Finset.sum_range_succ]
      have hX : MvPolynomial.X (i, k) = MvPolynomial.C (cf k k)⁻¹ *
          (σ (MvPolynomial.X (i, k)) -
            ∑ j ∈ range k, MvPolynomial.C (cf k j) * MvPolynomial.X (i, j)) := by
        rw [hσX, add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
      rw [hX]
      refine Subalgebra.mul_mem _ ?_ (Subalgebra.sub_mem _ (AlgHom.mem_range_self _ _) hrest)
      rw [← MvPolynomial.algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _
  have hsurj : Function.Surjective σ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
    rintro _ ⟨⟨i, k⟩, rfl⟩
    exact hXmem i k
  -- (3) conclude
  intro a b hab
  obtain ⟨a', rfl⟩ := hsurj a
  obtain ⟨b', rfl⟩ := hsurj b
  have h' : MvPolynomial.aeval (fun p : ι × ℕ =>
        (↑(fun t : ℝ => (thetaOp^[p.2]) (g p.1) (t : ℂ)) : GermOneMinus)) a' =
      MvPolynomial.aeval (fun p : ι × ℕ =>
        (↑(fun t : ℝ => (thetaOp^[p.2]) (g p.1) (t : ℂ)) : GermOneMinus)) b' := by
    rw [← hcomp, AlgHom.comp_apply, AlgHom.comp_apply]; exact hab
  rw [hθ h']

/-! ### The classical Chowla–Chowla theorem -/

/-- **Chowla–Chowla, ordinary-derivative germ form.** The family `{(d/dq)^k H_d : d ≥ 3, k ≥ 0}`
is jointly algebraically independent over `ℂ(q)` as germs at `1⁻`. -/
theorem chowla_chowla_joint_algebraicIndependent_deriv :
    AlgebraicIndependent (RatFunc ℂ)
      (fun p : {d : ℕ // 3 ≤ d} × ℕ => chowlaDerivGerm p.1.val p.2) :=
  algebraicIndependent_derivGerm_of_thetaGerm (fun d : {d : ℕ // 3 ≤ d} => chowlaH d.val)
    (fun d => chowlaH_differentiableOn d.val (by have := d.property; omega))
    chowla_chowla_joint_algebraicIndependent_ratFunc

/-- **Chowla–Chowla, classical pointwise form (joint).** For every nonzero polynomial
`P ∈ ℂ[q][Y_{d,k} : d ≥ 3, k ≥ 0]` there is `t ∈ (0, 1)` with
`P(t; (d/dq)^k H_d (t)) ≠ 0`. In particular no nontrivial algebraic differential equation with
coefficients in `ℂ[q]` (equivalently in `ℂ(q)`) is satisfied by the `H_d`, `d ≥ 3`. -/
theorem chowla_chowla_joint_no_algebraic_ODE
    (P : MvPolynomial ({d : ℕ // 3 ≤ d} × ℕ) ℂ[X]) (hP : P ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      MvPolynomial.eval₂ (Polynomial.evalRingHom (t : ℂ))
        (fun p => iteratedDeriv p.2 (chowlaH p.1.val) (t : ℂ)) P ≠ 0 := by
  by_contra hall
  push Not at hall
  have hgerm : MvPolynomial.eval₂ polyToGermOneMinus
      (fun p : {d : ℕ // 3 ≤ d} × ℕ => chowlaDerivGerm p.1.val p.2) P = 0 := by
    unfold chowlaDerivGerm
    rw [eval₂_polyToGerm_coe (fun p : {d : ℕ // 3 ≤ d} × ℕ => fun t : ℝ =>
      iteratedDeriv p.2 (chowlaH p.1.val) (t : ℂ)) P]
    exact Filter.Germ.coe_eq.mpr
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => hall t ht.1 ht.2)
  have hcompR : polyToGermOneMinus = ratFuncToGermOneMinus.comp (algebraMap ℂ[X] (RatFunc ℂ)) :=
    RingHom.ext fun x => (ratFuncToGermOneMinus_algebraMap x).symm
  rw [hcompR, ← MvPolynomial.eval₂_map] at hgerm
  have hmap : MvPolynomial.map (algebraMap ℂ[X] (RatFunc ℂ)) P = 0 :=
    chowla_chowla_joint_algebraicIndependent_deriv.eq_zero_of_aeval_eq_zero _ hgerm
  exact hP (MvPolynomial.map_injective _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))
    (by rw [hmap, map_zero]))

/-- **Chowla–Chowla, classical pointwise form (single degree).** For every `d ≥ 3` and every
nonzero `P ∈ ℂ[q][Y_0, Y_1, …]` there is `t ∈ (0, 1)` with `P(t; H_d(t), H_d'(t), …) ≠ 0`. -/
theorem chowla_chowla_no_algebraic_ODE (d : ℕ) (hd : 3 ≤ d)
    (P : MvPolynomial ℕ ℂ[X]) (hP : P ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      MvPolynomial.eval₂ (Polynomial.evalRingHom (t : ℂ))
        (fun k => iteratedDeriv k (chowlaH d) (t : ℂ)) P ≠ 0 := by
  have hinj : Function.Injective (fun k : ℕ => ((⟨d, hd⟩ : {d : ℕ // 3 ≤ d}), k)) :=
    fun a b h => (Prod.mk.inj h).2
  obtain ⟨t, ht0, ht1, hne⟩ := chowla_chowla_joint_no_algebraic_ODE
    (MvPolynomial.rename (fun k : ℕ => ((⟨d, hd⟩ : {d : ℕ // 3 ≤ d}), k)) P)
    (fun h0 => hP (MvPolynomial.rename_injective _ hinj (by rw [h0, map_zero])))
  refine ⟨t, ht0, ht1, ?_⟩
  rwa [MvPolynomial.eval₂_rename] at hne

/-- **Chowla–Chowla, classical disk form (the 1984 conjecture).** For every `d ≥ 3`, `H_d` is
differentially transcendental over `ℂ(q)`: no nonzero `P ∈ ℂ[q][Y_0, …, Y_n]` satisfies
`P(z, H_d(z), H_d'(z), …, H_d^{(n)}(z)) = 0` for all `z` in the open unit disk. -/
theorem chowla_chowla_no_algebraic_ODE_on_disk (d : ℕ) (hd : 3 ≤ d)
    (P : MvPolynomial ℕ ℂ[X]) (hP : P ≠ 0) :
    ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      MvPolynomial.eval₂ (Polynomial.evalRingHom z) (fun k => iteratedDeriv k (chowlaH d) z) P = 0 := by
  intro hall
  obtain ⟨t, ht0, ht1, hne⟩ := chowla_chowla_no_algebraic_ODE d hd P hP
  apply hne (hall (t : ℂ) _)
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  exact ht1

/-- The cubic case (`d = 3`), classical form (first proved and formalized by J. Helminen). -/
theorem chowla_chowla_cubic_classical (P : MvPolynomial ℕ ℂ[X]) (hP : P ≠ 0) :
    ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      MvPolynomial.eval₂ (Polynomial.evalRingHom z) (fun k => iteratedDeriv k (chowlaH 3) z) P = 0 :=
  chowla_chowla_no_algebraic_ODE_on_disk 3 le_rfl P hP

end ChowlaChowla
