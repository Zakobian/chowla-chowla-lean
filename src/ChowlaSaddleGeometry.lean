/-
  ChowlaSaddleGeometry.lean — Lean 4.36.0 + Mathlib v4.36.0
  Exact Critical-Value Geometry of `P_+(y) = y^d - i y`, Universal Ray-ODE Analytic Continuation
  (`IsPicardLindelof` + `HasStrictDerivAt.localInverse`, without covering spaces), Global Horizontal
  Sheet `Y` on `D_+`, and the Convex-Sector `K_0` Noshiro–Warschawski Theorem proving `ν = 0` is
  active for EVERY `d ≥ 3`.

  Target toolchain: Lean 4.36.0 + Mathlib v4.36.0 (`autoImplicit = false`,
  `relaxedAutoImplicit = false`). Every public declaration depends on no axioms outside
  the standard three `[propext, Classical.choice, Quot.sound]`.
-/

import ChowlaGevreyLaplace

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical Topology Real NNReal
open MeasureTheory Filter Set

noncomputable section

namespace ChowlaChowla

/-!
## Section 1: Phase Polynomial `P_+(y) = y^d - i y` & Exact Critical-Value Geometry
-/

/-- The rescaled phase polynomial `P_+(y) = y^d - i y`. -/
def phasePoly (d : ℕ) (y : ℂ) : ℂ := y ^ d - Complex.I * y

/-- The derivative `P'_+(y) = d y^(d - 1) - i`. -/
def phasePolyDeriv (d : ℕ) (y : ℂ) : ℂ := (d : ℂ) * y ^ (d - 1) - Complex.I

/-- The second derivative `P''_+(y) = d (d - 1) y^(d - 2)`. -/
def phasePolyDeriv2 (d : ℕ) (y : ℂ) : ℂ := (d : ℂ) * ((d - 1 : ℕ) : ℂ) * y ^ (d - 2)

theorem hasStrictDerivAt_phasePoly {d : ℕ} (_hd : 1 ≤ d) (y : ℂ) :
    HasStrictDerivAt (phasePoly d) (phasePolyDeriv d y) y := by
  unfold phasePoly phasePolyDeriv
  have h1 : HasStrictDerivAt (fun z : ℂ => z ^ d) ((d : ℂ) * y ^ (d - 1)) y := hasStrictDerivAt_pow d y
  have h2 : HasStrictDerivAt (fun z : ℂ => Complex.I * z) Complex.I y := by
    simpa using (hasStrictDerivAt_id y).const_mul Complex.I
  exact h1.sub h2

theorem hasDerivAt_phasePoly {d : ℕ} (hd : 1 ≤ d) (y : ℂ) :
    HasDerivAt (phasePoly d) (phasePolyDeriv d y) y :=
  (hasStrictDerivAt_phasePoly hd y).hasDerivAt

theorem hasDerivAt_phasePolyDeriv {d : ℕ} (hd : 2 ≤ d) (y : ℂ) :
    HasDerivAt (phasePolyDeriv d) (phasePolyDeriv2 d y) y := by
  unfold phasePolyDeriv phasePolyDeriv2
  have h1 : HasDerivAt (fun z : ℂ => (d : ℂ) * z ^ (d - 1))
      ((d : ℂ) * (((d - 1 : ℕ) : ℂ) * y ^ (d - 1 - 1))) y :=
    (hasDerivAt_pow (d - 1) y).const_mul (d : ℂ)
  have hsub : d - 1 - 1 = d - 2 := by omega
  rw [hsub] at h1
  have h2 := h1.sub (hasDerivAt_const y Complex.I)
  rw [sub_zero, ← mul_assoc] at h2
  exact h2

/-- Every critical point of `P_+(y)` is `saddlePoint d 1 ν` for a unique `ν ∈ Fin (d - 1)`. -/
theorem phasePolyDeriv_eq_zero_iff {d : ℕ} (hd : 3 ≤ d) (y : ℂ) :
    phasePolyDeriv d y = 0 ↔ ∃ ν : Fin (d - 1), y = saddlePoint d 1 ν.val := by
  constructor
  · intro h0
    unfold phasePolyDeriv at h0
    have hpow : (d : ℂ) * y ^ (d - 1) = Complex.I := sub_eq_zero.mp h0
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hdm1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
    have hnorm_pow : (d : ℝ) * ‖y‖ ^ (d - 1) = 1 := by
      have hn := congrArg norm hpow
      simpa [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_I] using hn
    have hy_ne : y ≠ 0 := fun h => by
      subst h; rw [norm_zero, zero_pow (by omega : d - 1 ≠ 0), mul_zero] at hnorm_pow; linarith
    have hy_norm : ‖y‖ = saddleRadius d := by
      unfold saddleRadius
      have h1 : ‖y‖ ^ (d - 1) = (d : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hnorm_pow
      have h2 : ‖y‖ = (‖y‖ ^ (d - 1)) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg y), mul_one_div_cancel hdm1_pos.ne', Real.rpow_one]
      rw [h2, h1, ← Real.rpow_neg_one, ← Real.rpow_mul hd_pos.le]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
    let θ : ℝ := if Complex.arg y < 0 then Complex.arg y + 2 * Real.pi else Complex.arg y
    have hθ_ge : 0 ≤ θ := by
      dsimp [θ]; split_ifs with h
      · linarith [Complex.neg_pi_lt_arg y]
      · exact not_lt.mp h
    have hθ_lt : θ < 2 * Real.pi := by
      dsimp [θ]; split_ifs with h
      · linarith
      · linarith [Complex.arg_le_pi y, Real.pi_pos]
    have hy_polar : y = (saddleRadius d : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [← hy_norm]
      have hbase := (Complex.norm_mul_exp_arg_mul_I y).symm
      conv_lhs => rw [hbase]
      congr 1
      dsimp [θ]; split_ifs with h
      · rw [mul_comm Complex.I, Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          push_cast; exact Complex.exp_two_pi_mul_I
        rw [h2pi, mul_one]
      · rw [mul_comm]
    have hexp_eq : Complex.exp (Complex.I * ((((d - 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
      have h1 : (d : ℂ) * ((saddleRadius d : ℂ) ^ (d - 1) *
          Complex.exp (Complex.I * ((((d - 1 : ℕ) : ℝ) * θ : ℝ) : ℂ))) = Complex.I := by
        rw [hy_polar, mul_pow, ← Complex.exp_nat_mul] at hpow
        convert hpow using 3; push_cast; ring_nf
      have hrad : (d : ℂ) * (saddleRadius d : ℂ) ^ (d - 1) = 1 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
        have hr : (d : ℝ) * (saddleRadius d) ^ (d - 1) = 1 := by
          unfold saddleRadius
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le,
            Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
            show -(1 : ℝ) / ((d : ℝ) - 1) * ((d : ℝ) - 1) = -1 by
              have : (d : ℝ) - 1 ≠ 0 := by
                have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                linarith
              field_simp [this], Real.rpow_neg_one, mul_inv_cancel₀ hd_pos.ne']
        rw [hr, Complex.ofReal_one]
      rw [← mul_assoc, hrad, one_mul] at h1
      rw [h1, mul_comm Complex.I, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hreal : ((d - 1 : ℕ) : ℝ) * θ = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp at him
      linarith
    have hk_ge : 0 ≤ k := by
      by_contra hlt; push Not at hlt
      have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [Real.pi_pos, mul_nonneg hdm1_pos.le hθ_ge]
    have hk_lt : k < (d - 1 : ℤ) := by
      by_contra hge; push Not at hge
      have hkr : ((d - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show ((d - 1 : ℕ) : ℤ) ≤ k by omega)
      nlinarith [Real.pi_pos]
    let ν : Fin (d - 1) := ⟨Int.toNat k, by omega⟩
    have hν_eq : (ν.val : ℝ) = (k : ℝ) := by
      dsimp [ν]; exact_mod_cast (Int.toNat_of_nonneg hk_ge)
    refine ⟨ν, ?_⟩
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hreal
    have hdm1_ne : (d : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hθ_eq : θ = Real.pi * (4 * (ν.val : ℝ) + 1) / (2 * ((d : ℝ) - 1)) := by
      rw [hν_eq, eq_div_iff (mul_ne_zero two_ne_zero hdm1_ne)]
      linarith
    rw [hy_polar]; unfold saddlePoint saddleAngle
    rw [hθ_eq]; simp
  · rintro ⟨ν, rfl⟩
    unfold phasePolyDeriv
    rw [saddlePoint_pow_eq d (by omega) 1 (Or.inl rfl) ν.val]
    simp

/-- `P_+(saddlePoint d 1 ν) = saddleValue d 1 ν`. -/
theorem phasePoly_saddlePoint {d : ℕ} (hd : 2 ≤ d) (ν : ℕ) :
    phasePoly d (saddlePoint d 1 ν) = saddleValue d 1 ν := by
  simpa [phasePoly] using saddleValue_eq_poly_eval d hd 1 (Or.inl rfl) ν

/-- `P''_+(saddlePoint d 1 ν) ≠ 0` (every critical point is simple / Morse!). -/
theorem phasePolyDeriv2_saddlePoint_ne_zero {d : ℕ} (hd : 3 ≤ d) (ν : ℕ) :
    phasePolyDeriv2 d (saddlePoint d 1 ν) ≠ 0 := by
  unfold phasePolyDeriv2 saddlePoint
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hdm1 : ((d - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show d - 1 ≠ 0 by omega)
  have hrad : (saddleRadius d : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < d by omega)) _).ne'
  exact mul_ne_zero (mul_ne_zero hd0 hdm1) (pow_ne_zero _ (mul_ne_zero hrad (Complex.exp_ne_zero _)))

/-- Conjugation symmetry: `conj (saddleValue d 1 ν) = saddleValue d (-1) ν`. -/
theorem conj_saddleValue_pos {d : ℕ} (ν : ℕ) :
    starRingEnd ℂ (saddleValue d 1 ν) = saddleValue d (-1) ν := by
  apply Complex.ext
  · simp [saddleValue_re_eq d 1 (Or.inl rfl) ν, saddleValue_re_eq d (-1) (Or.inr rfl) ν]
  · simp [saddleValue_im_eq d 1 (Or.inl rfl) ν, saddleValue_im_eq d (-1) (Or.inr rfl) ν]; ring

/-- **Universal Height Separation:** for EVERY `d ≥ 3`, distinct critical values `ν₁ ≠ ν₂`
in `Fin (d - 1)` have DISTINCT imaginary parts (`4(ν₁ + ν₂) + 2 ≢ 0 (mod 4)`!). -/
theorem saddleValue_im_inj {d : ℕ} (hd : 3 ≤ d) {ν₁ ν₂ : Fin (d - 1)}
    (h : (saddleValue d 1 ν₁.val).im = (saddleValue d 1 ν₂.val).im) : ν₁ = ν₂ := by
  rw [saddleValue_im_eq d 1 (Or.inl rfl) ν₁.val, saddleValue_im_eq d 1 (Or.inl rfl) ν₂.val] at h
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hrad : 0 < saddleRadius d := Real.rpow_pos_of_pos hd_pos _
  have h1md : 0 < 1 - 1 / (d : ℝ) := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [sub_pos, div_lt_one hd_pos]; linarith
  have hfac_ne : -((1 : ℤ) : ℝ) * (1 - 1 / (d : ℝ)) * saddleRadius d ≠ 0 := by
    simp only [Int.cast_one]; nlinarith
  have hcos : Real.cos (saddleAngle d ν₁.val) = Real.cos (saddleAngle d ν₂.val) :=
    mul_left_cancel₀ hfac_ne h
  rcases Real.cos_eq_cos_iff.mp hcos with ⟨k, hk | hk⟩
  · have hdm1_ne : (d : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    unfold saddleAngle at hk
    have hmul := congrArg (fun x => x * (2 * ((d : ℝ) - 1))) hk
    have hdiv : (2 * ((d : ℝ) - 1)) ≠ 0 := mul_ne_zero two_ne_zero hdm1_ne
    rw [div_mul_cancel₀ _ hdiv, add_mul, div_mul_cancel₀ _ hdiv] at hmul
    have hpi : Real.pi * ((4 * (ν₂.val : ℝ) + 1) - (k : ℝ) * (4 * ((d : ℝ) - 1)) - (4 * (ν₁.val : ℝ) + 1)) = 0 := by
      linarith
    have hzero := (mul_eq_zero.mp hpi).resolve_left Real.pi_ne_zero
    have hZ : (ν₂.val : ℤ) - (ν₁.val : ℤ) = k * ((d : ℤ) - 1) := by
      have hR : ((ν₂.val : ℤ) - (ν₁.val : ℤ) : ℝ) = ((k * ((d : ℤ) - 1) : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hR
    have h1 := ν₁.isLt; have h2 := ν₂.isLt
    have h1Z : (ν₁.val : ℤ) < (d : ℤ) - 1 := by omega
    have h2Z : (ν₂.val : ℤ) < (d : ℤ) - 1 := by omega
    have h1nn : (0 : ℤ) ≤ (ν₁.val : ℤ) := Int.natCast_nonneg _
    have h2nn : (0 : ℤ) ≤ (ν₂.val : ℤ) := Int.natCast_nonneg _
    have hk0 : k = 0 := by nlinarith
    subst hk0
    exact Fin.ext (by omega)
  · have hdm1_ne : (d : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    unfold saddleAngle at hk
    have hmul := congrArg (fun x => x * (2 * ((d : ℝ) - 1))) hk
    have hdiv : (2 * ((d : ℝ) - 1)) ≠ 0 := mul_ne_zero two_ne_zero hdm1_ne
    rw [div_mul_cancel₀ _ hdiv, sub_mul, div_mul_cancel₀ _ hdiv] at hmul
    have hpi : Real.pi * ((4 * (ν₂.val : ℝ) + 1) + (4 * (ν₁.val : ℝ) + 1) - (k : ℝ) * (4 * ((d : ℝ) - 1))) = 0 := by
      linarith
    have hzero := (mul_eq_zero.mp hpi).resolve_left Real.pi_ne_zero
    have hZ : 4 * ((ν₁.val : ℤ) + (ν₂.val : ℤ)) + 2 = 4 * k * ((d : ℤ) - 1) := by
      have hR : ((4 * ((ν₁.val : ℤ) + (ν₂.val : ℤ)) + 2 : ℤ) : ℝ) = ((4 * k * ((d : ℤ) - 1) : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hR
    have h4 : 4 ∣ 4 * ((ν₁.val : ℤ) + (ν₂.val : ℤ)) + 2 := ⟨k * ((d : ℤ) - 1), by linarith⟩
    omega

/-- For **ODD** `d ≥ 3`, NO critical value lies on the real axis (`4ν + 1` odd vs `(2k+1)(d-1)` even). -/
theorem saddleValue_im_ne_zero_of_odd {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) (ν : ℕ) :
    (saddleValue d 1 ν).im ≠ 0 := by
  rw [saddleValue_im_eq d 1 (Or.inl rfl) ν]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hrad : 0 < saddleRadius d := Real.rpow_pos_of_pos hd_pos _
  have h1md : 0 < 1 - 1 / (d : ℝ) := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [sub_pos, div_lt_one hd_pos]; linarith
  intro h0
  have hcos : Real.cos (saddleAngle d ν) = 0 := by
    simp only [Int.cast_one, neg_mul, one_mul] at h0
    rcases mul_eq_zero.mp (neg_eq_zero.mp h0) with h | h
    · nlinarith
    · exact h
  rcases Real.cos_eq_zero_iff.mp hcos with ⟨k, hk⟩
  unfold saddleAngle at hk
  have hdm1_ne : (d : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hmul := congrArg (fun x => x * (2 * ((d : ℝ) - 1))) hk
  rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hdm1_ne)] at hmul
  have hpi : Real.pi * ((4 * (ν : ℝ) + 1) - (2 * (k : ℝ) + 1) * ((d : ℝ) - 1)) = 0 := by linarith
  have hzero := (mul_eq_zero.mp hpi).resolve_left Real.pi_ne_zero
  have hZ : 4 * (ν : ℤ) + 1 = (2 * k + 1) * ((d : ℤ) - 1) := by
    have hR : ((4 * (ν : ℤ) + 1 : ℤ) : ℝ) = (((2 * k + 1) * ((d : ℤ) - 1) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hR
  rcases hodd with ⟨m, rfl⟩
  have h2 : 2 ∣ 4 * (ν : ℤ) + 1 := ⟨(2 * k + 1) * (m : ℤ), by push_cast at hZ; linarith⟩
  omega

/-- **Universal Left-Curve Separation:** every right-half-plane critical value `σ_ν` (`Re σ_ν > 0`)
lies strictly to the right of the real-axis curve `x = |y|^d`, with factor-of-2 margin
`|(σ_ν).im|^d < (1/2) * (σ_ν).re`. -/
theorem real_curve_left_of_pos_re_saddles {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    (hre : 0 < (saddleValue d 1 ν.val).re) :
    |(saddleValue d 1 ν.val).im| ^ d < (1 / 2 : ℝ) * (saddleValue d 1 ν.val).re := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hrad : 0 < saddleRadius d := Real.rpow_pos_of_pos hd_pos _
  have h1md : 0 < 1 - 1 / (d : ℝ) := by rw [sub_pos, div_lt_one hd_pos]; linarith
  rw [saddleValue_re_eq d 1 (Or.inl rfl) ν.val] at hre ⊢
  rw [saddleValue_im_eq d 1 (Or.inl rfl) ν.val]
  have hsin_pos : 0 < Real.sin (saddleAngle d ν.val) := by
    by_contra hle; push Not at hle
    have : (1 - 1 / (d : ℝ)) * saddleRadius d * Real.sin (saddleAngle d ν.val) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos h1md hrad).le hle
    linarith
  have hφ_pos : 0 < saddleAngle d ν.val := by unfold saddleAngle; positivity
  have hφ_lt_2pi : saddleAngle d ν.val < 2 * Real.pi := by
    unfold saddleAngle
    rw [div_lt_iff₀ (by linarith)]
    have hν_le : (ν.val : ℝ) + 1 ≤ (d : ℝ) - 1 := by
      have : ν.val + 1 ≤ d - 1 := ν.isLt
      have h1 : ((ν.val + 1 : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h1
      exact h1
    nlinarith [Real.pi_pos]
  have hφ_lt_pi : saddleAngle d ν.val < Real.pi := by
    by_contra hge; push Not at hge
    have hsin_le : Real.sin (saddleAngle d ν.val) ≤ 0 := by
      have h1 : Real.sin (saddleAngle d ν.val) = -Real.sin (saddleAngle d ν.val - Real.pi) := by
        rw [Real.sin_sub_pi]; ring
      rw [h1]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi (x := saddleAngle d ν.val - Real.pi) (by linarith) (by linarith)]
    linarith
  have h4ν_lt : 4 * ν.val + 1 < 2 * (d - 1) := by
    by_contra hge; push Not at hge
    have hR : 2 * ((d : ℝ) - 1) ≤ 4 * (ν.val : ℝ) + 1 := by
      have h1 : ((2 * (d - 1) : ℕ) : ℝ) ≤ ((4 * ν.val + 1 : ℕ) : ℝ) := by exact_mod_cast hge
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h1
      push_cast at h1; exact h1
    have : Real.pi ≤ saddleAngle d ν.val := by
      unfold saddleAngle; rw [le_div_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
    linarith
  have hsin_ge : 1 / ((d : ℝ) - 1) ≤ Real.sin (saddleAngle d ν.val) := by
    let ψ : ℝ := min (saddleAngle d ν.val) (Real.pi - saddleAngle d ν.val)
    have hψ_ge : Real.pi / (2 * ((d : ℝ) - 1)) ≤ ψ := by
      refine le_min ?_ ?_
      · unfold saddleAngle
        exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) ν.val]) (by linarith)
      · unfold saddleAngle
        have hgap : (1 : ℝ) ≤ 2 * ((d : ℝ) - 1) - (4 * (ν.val : ℝ) + 1) := by
          have h1 : ((4 * ν.val + 1 : ℕ) : ℝ) + 1 ≤ ((2 * (d - 1) : ℕ) : ℝ) := by exact_mod_cast h4ν_lt
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h1
          push_cast at h1; linarith
        rw [le_sub_iff_add_le, ← add_div]
        rw [div_le_iff₀ (by linarith)]
        nlinarith [Real.pi_pos]
    have hψ_le : ψ ≤ Real.pi / 2 := by
      dsimp [ψ]
      by_cases hle : saddleAngle d ν.val ≤ Real.pi / 2
      · exact (min_le_left _ _).trans hle
      · exact (min_le_right _ _).trans (by linarith)
    have hsin_eq : Real.sin (saddleAngle d ν.val) = Real.sin ψ := by
      dsimp [ψ]; by_cases hle : saddleAngle d ν.val ≤ Real.pi - saddleAngle d ν.val
      · rw [min_eq_left hle]
      · rw [min_eq_right (le_of_not_ge hle), Real.sin_pi_sub]
    rw [hsin_eq]
    have hmul := Real.mul_le_sin (le_trans (by positivity) hψ_ge) hψ_le
    calc 1 / ((d : ℝ) - 1) = (2 / Real.pi) * (Real.pi / (2 * ((d : ℝ) - 1))) := by
          field_simp [Real.pi_pos.ne', hdm1_pos.ne']
      _ ≤ (2 / Real.pi) * ψ := mul_le_mul_of_nonneg_left hψ_ge (by positivity)
      _ ≤ Real.sin ψ := hmul
  have hrad_pow : (saddleRadius d) ^ (d - 1) = (d : ℝ)⁻¹ := by
    unfold saddleRadius
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
      show -(1 : ℝ) / ((d : ℝ) - 1) * ((d : ℝ) - 1) = -1 by field_simp [hdm1_pos.ne'],
      Real.rpow_neg_one]
  have h1md_pow : (1 - 1 / (d : ℝ)) ^ d < 1 / 2 := by
    have hexp1 : 1 - 1 / (d : ℝ) ≤ Real.exp (-(1 / (d : ℝ))) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / (d : ℝ)))
    have hpow : (1 - 1 / (d : ℝ)) ^ d ≤ Real.exp (-1) := by
      calc (1 - 1 / (d : ℝ)) ^ d ≤ (Real.exp (-(1 / (d : ℝ)))) ^ d := pow_le_pow_left₀ h1md.le hexp1 d
        _ = Real.exp ((d : ℝ) * -(1 / (d : ℝ))) := (Real.exp_nat_mul _ d).symm
        _ = Real.exp (-1) := by congr 1; field_simp [hd_pos.ne']
    have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have heinv : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ zero_lt_two he2
    exact lt_of_le_of_lt hpow heinv
  have hcos_pow : |Real.cos (saddleAngle d ν.val)| ^ d ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  have habs_im : |-((1 : ℤ) : ℝ) * (1 - 1 / (d : ℝ)) * saddleRadius d * Real.cos (saddleAngle d ν.val)| =
      (1 - 1 / (d : ℝ)) * saddleRadius d * |Real.cos (saddleAngle d ν.val)| := by
    simp only [Int.cast_one, neg_mul, one_mul, abs_neg, abs_mul, abs_of_pos h1md, abs_of_pos hrad]
  rw [habs_im, mul_pow, mul_pow]
  have hpow_split : (1 - 1 / (d : ℝ)) ^ d * (saddleRadius d) ^ d =
      ((1 - 1 / (d : ℝ)) ^ d / ((d : ℝ) - 1)) * ((1 - 1 / (d : ℝ)) * saddleRadius d) := by
    have h1md_eq : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by field_simp [hd_pos.ne']
    have hr_succ : (saddleRadius d) ^ d = (saddleRadius d) ^ (d - 1) * saddleRadius d := by
      rw [← pow_succ (saddleRadius d) (d - 1), Nat.sub_add_cancel (by omega)]
    calc (1 - 1 / (d : ℝ)) ^ d * (saddleRadius d) ^ d
        = (1 - 1 / (d : ℝ)) ^ d * ((saddleRadius d) ^ (d - 1) * saddleRadius d) := by rw [hr_succ]
      _ = (1 - 1 / (d : ℝ)) ^ d * ((d : ℝ)⁻¹ * saddleRadius d) := by rw [hrad_pow]
      _ = (1 - 1 / (d : ℝ)) ^ d * ((((d : ℝ) - 1) / (d : ℝ)) / ((d : ℝ) - 1) * saddleRadius d) := by
          field_simp [hd_pos.ne', hdm1_pos.ne']
      _ = ((1 - 1 / (d : ℝ)) ^ d / ((d : ℝ) - 1)) * ((1 - 1 / (d : ℝ)) * saddleRadius d) := by
          rw [← h1md_eq]; ring
  calc (1 - 1 / (d : ℝ)) ^ d * (saddleRadius d) ^ d * |Real.cos (saddleAngle d ν.val)| ^ d
      ≤ (1 - 1 / (d : ℝ)) ^ d * (saddleRadius d) ^ d * 1 := by gcongr
    _ = ((1 - 1 / (d : ℝ)) ^ d / ((d : ℝ) - 1)) * ((1 - 1 / (d : ℝ)) * saddleRadius d) := by
        rw [mul_one, hpow_split]
    _ < ((1 / 2 : ℝ) / ((d : ℝ) - 1)) * ((1 - 1 / (d : ℝ)) * saddleRadius d) := by
        gcongr
    _ = (1 / 2 : ℝ) * ((1 - 1 / (d : ℝ)) * saddleRadius d * (1 / ((d : ℝ) - 1))) := by ring
    _ ≤ (1 / 2 : ℝ) * ((1 - 1 / (d : ℝ)) * saddleRadius d * Real.sin (saddleAngle d ν.val)) := by
        gcongr

/-- For every `d ≥ 3`, `ν = 0` is the UNIQUE global minimum of `(saddleValue d 1 ν).im` over `Fin (d - 1)`. -/
theorem saddleValue_im_zero_strict_min {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)} (hν : ν.val ≠ 0) :
    (saddleValue d 1 0).im < (saddleValue d 1 ν.val).im := by
  rw [saddleValue_im_eq d 1 (Or.inl rfl) 0, saddleValue_im_eq d 1 (Or.inl rfl) ν.val]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hrad : 0 < saddleRadius d := Real.rpow_pos_of_pos hd_pos _
  have h1md : 0 < 1 - 1 / (d : ℝ) := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [sub_pos, div_lt_one hd_pos]; linarith
  have hcos_lt : Real.cos (saddleAngle d ν.val) < Real.cos (saddleAngle d 0) := by
    have h0_pos : 0 < saddleAngle d 0 := (distinguished_saddle_angle_bounds d hd).1
    have h0_le : saddleAngle d 0 ≤ Real.pi / 4 := (distinguished_saddle_angle_bounds d hd).2.2
    have hν_gt : saddleAngle d 0 < saddleAngle d ν.val := by
      unfold saddleAngle
      have hdm1 : (0 : ℝ) < 2 * ((d : ℝ) - 1) := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      refine div_lt_div_of_pos_right ?_ hdm1
      have hν1 : (1 : ℝ) ≤ (ν.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hν
      rw [Nat.cast_zero]; nlinarith [Real.pi_pos]
    have hν_lt : saddleAngle d ν.val < 2 * Real.pi - saddleAngle d 0 := by
      unfold saddleAngle
      have hdm1 : (0 : ℝ) < 2 * ((d : ℝ) - 1) := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hν_le : (ν.val : ℝ) + 1 ≤ (d : ℝ) - 1 := by
        have h1 : ((ν.val + 1 : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast ν.isLt
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h1
        exact h1
      rw [lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ hdm1, Nat.cast_zero]
      nlinarith [Real.pi_pos]
    by_cases hle_pi : saddleAngle d ν.val ≤ Real.pi
    · exact Real.strictAntiOn_cos ⟨h0_pos.le, by linarith⟩ ⟨by linarith, hle_pi⟩ hν_gt
    · push Not at hle_pi
      have hsym : Real.cos (saddleAngle d ν.val) = Real.cos (2 * Real.pi - saddleAngle d ν.val) := by
        rw [Real.cos_two_pi_sub]
      rw [hsym]
      exact Real.strictAntiOn_cos ⟨h0_pos.le, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  simp only [Int.cast_one, neg_mul, one_mul]
  nlinarith [mul_pos h1md hrad]

/-- Positive separation angle `α_d ∈ (0, π/4]` such that for every `ν ∈ Fin (d - 1)` the closed
cone `σ_ν + {t ≠ 0 | |arg t| ≤ α_d}` avoids every other critical value `σ_μ` (`μ ≠ ν`), and for
odd `d` the closed cone `{t ≠ 0 | |arg t| ≤ α_d}` avoids every `σ_μ`. -/
theorem exists_saddleSepAngle {d : ℕ} (hd : 3 ≤ d) :
    ∃ α : ℝ, 0 < α ∧ α ≤ Real.pi / 4 ∧
      (∀ (ν μ : Fin (d - 1)), ν ≠ μ → ∀ t : ℂ, t ≠ 0 → |Complex.arg t| ≤ α →
        saddleValue d 1 ν.val + t ≠ saddleValue d 1 μ.val) ∧
      (Odd d → ∀ μ : Fin (d - 1), ∀ t : ℂ, t ≠ 0 → |Complex.arg t| ≤ α →
        t ≠ saddleValue d 1 μ.val) := by
  let S_pair : Finset (Fin (d - 1) × Fin (d - 1)) :=
    Finset.univ.filter fun p => p.1 ≠ p.2
  have hgap_pos : ∀ p ∈ S_pair,
      0 < |(saddleValue d 1 p.2.val - saddleValue d 1 p.1.val).im| /
        ‖saddleValue d 1 p.2.val - saddleValue d 1 p.1.val‖ := fun p hp => by
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have him : (saddleValue d 1 p.1.val).im ≠ (saddleValue d 1 p.2.val).im :=
      fun heq => hne (saddleValue_im_inj hd heq)
    have hsub_im : (saddleValue d 1 p.2.val - saddleValue d 1 p.1.val).im ≠ 0 := by
      rw [Complex.sub_im]; exact sub_ne_zero.mpr (Ne.symm him)
    have hsub_ne : saddleValue d 1 p.2.val - saddleValue d 1 p.1.val ≠ 0 :=
      fun h0 => hsub_im (by simp [h0])
    exact div_pos (abs_pos.mpr hsub_im) (norm_pos_iff.mpr hsub_ne)
  let δ_pair : ℝ := if h : S_pair.Nonempty then
    S_pair.inf' h (fun p => |(saddleValue d 1 p.2.val - saddleValue d 1 p.1.val).im| /
      ‖saddleValue d 1 p.2.val - saddleValue d 1 p.1.val‖) else 1
  have hδ_pair : 0 < δ_pair := by
    dsimp [δ_pair]; split_ifs with h
    · rw [Finset.lt_inf'_iff]; exact hgap_pos
    · exact zero_lt_one
  have huniv_ne : (Finset.univ : Finset (Fin (d - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let δ_odd : ℝ := if Odd d then
    (Finset.univ : Finset (Fin (d - 1))).inf' huniv_ne
      (fun μ => |(saddleValue d 1 μ.val).im| / ‖saddleValue d 1 μ.val‖) else 1
  have hδ_odd : 0 < δ_odd := by
    dsimp [δ_odd]; split_ifs with hodd
    · rw [Finset.lt_inf'_iff]
      intro μ _
      have him := saddleValue_im_ne_zero_of_odd hd hodd μ.val
      have hne := saddleValue_ne_zero d (by omega) 1 (Or.inl rfl) μ.val
      exact div_pos (abs_pos.mpr him) (norm_pos_iff.mpr hne)
    · exact zero_lt_one
  let α : ℝ := min (Real.pi / 4) (min (δ_pair / 2) (δ_odd / 2))
  have hα_pos : 0 < α := lt_min (by positivity) (lt_min (half_pos hδ_pair) (half_pos hδ_odd))
  refine ⟨α, hα_pos, min_le_left _ _, ?_, ?_⟩
  · intro ν μ hne t ht harg heq
    have ht_eq : t = saddleValue d 1 μ.val - saddleValue d 1 ν.val := by linear_combination heq
    have hp : (ν, μ) ∈ S_pair := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hδ_le : δ_pair ≤ |t.im| / ‖t‖ := by
      have hne_pair : S_pair.Nonempty := ⟨(ν, μ), hp⟩
      rw [ht_eq]; dsimp [δ_pair]
      simp only [hne_pair, ↓reduceDIte]
      exact Finset.inf'_le _ hp
    have him_eq : |t.im| = ‖t‖ * |Real.sin (Complex.arg t)| := by
      have h1 : t.im = ‖t‖ * Real.sin (Complex.arg t) := by
        rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_pos_iff.mpr ht).ne']
      rw [h1, abs_mul, abs_of_nonneg (norm_nonneg t)]
    have hsin_le : |Real.sin (Complex.arg t)| ≤ α :=
      (Real.abs_sin_le_abs).trans harg
    have hdiv_le : |t.im| / ‖t‖ ≤ α := by
      rw [him_eq, mul_div_cancel_left₀ _ (norm_pos_iff.mpr ht).ne']; exact hsin_le
    have hα_lt : α < δ_pair := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ_pair)
    linarith
  · intro hodd μ t ht harg heq
    have hδ_le : δ_odd ≤ |t.im| / ‖t‖ := by
      rw [heq]; dsimp [δ_odd]; simp only [hodd, ↓reduceIte]
      exact Finset.inf'_le _ (Finset.mem_univ μ)
    have him_eq : |t.im| = ‖t‖ * |Real.sin (Complex.arg t)| := by
      have h1 : t.im = ‖t‖ * Real.sin (Complex.arg t) := by
        rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_pos_iff.mpr ht).ne']
      rw [h1, abs_mul, abs_of_nonneg (norm_nonneg t)]
    have hdiv_le : |t.im| / ‖t‖ ≤ α := by
      rw [him_eq, mul_div_cancel_left₀ _ (norm_pos_iff.mpr ht).ne']
      exact (Real.abs_sin_le_abs).trans harg
    have hα_lt : α < δ_odd := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hδ_odd)
    linarith

/-!
## Section 2: A Priori Root Bound & Universal Ray-ODE Analytic Continuation
-/

/-- A priori modulus bound for any solution `y` of `P_+(y) = w`: `‖y‖ ≤ max 2 ((2 * ‖w‖)^(1/d))`. -/
theorem phasePoly_root_norm_le {d : ℕ} (hd : 3 ≤ d) {y w : ℂ} (h : phasePoly d y = w) :
    ‖y‖ ≤ max 2 ((2 * ‖w‖) ^ ((1 : ℝ) / (d : ℝ))) := by
  by_cases h2 : ‖y‖ ≤ 2
  · exact le_trans h2 (le_max_left _ _)
  · push Not at h2
    have hdm1 : (4 : ℝ) ≤ ‖y‖ ^ (d - 1) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ ‖y‖ ^ (d - 1) := pow_le_pow_left₀ (by norm_num) h2.le (d - 1)
    have hpow_ge : ‖y‖ ^ d / 2 ≤ ‖w‖ := by
      rw [← h]; unfold phasePoly
      have hsub := norm_sub_norm_le (y ^ d) (Complex.I * y)
      rw [norm_pow, norm_mul, Complex.norm_I, one_mul] at hsub
      have hfactor : ‖y‖ ^ d - ‖y‖ = ‖y‖ * (‖y‖ ^ (d - 1) - 1) := by
        rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
      have hhalf : ‖y‖ ^ d / 2 ≤ ‖y‖ * (‖y‖ ^ (d - 1) - 1) := by
        have h1 : ‖y‖ ^ (d - 1) / 2 ≤ ‖y‖ ^ (d - 1) - 1 := by linarith
        have h2' := mul_le_mul_of_nonneg_left h1 (norm_nonneg y)
        have h3 : ‖y‖ * (‖y‖ ^ (d - 1) / 2) = ‖y‖ ^ d / 2 := by
          rw [mul_div_assoc', ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
        linarith
      linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hpow_le : ‖y‖ ^ d ≤ 2 * ‖w‖ := by linarith
    have hy_le : ‖y‖ ≤ (2 * ‖w‖) ^ ((1 : ℝ) / (d : ℝ)) := by
      have h1 : (‖y‖ ^ d) ^ ((1 : ℝ) / (d : ℝ)) = ‖y‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg y), mul_one_div_cancel hd_pos.ne', Real.rpow_one]
      rw [← h1]
      exact Real.rpow_le_rpow (pow_nonneg (norm_nonneg y) d) hpow_le (by positivity)
    exact le_trans hy_le (le_max_right _ _)

/-- Simplified polynomial root bound `‖y‖ ≤ 2 * (1 + ‖w‖)`. -/
theorem phasePoly_root_norm_le_linear {d : ℕ} (hd : 3 ≤ d) {y w : ℂ} (h : phasePoly d y = w) :
    ‖y‖ ≤ 2 * (1 + ‖w‖) := by
  have h1 := phasePoly_root_norm_le hd h
  refine h1.trans (max_le (by linarith [norm_nonneg w]) ?_)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hinv_le : (1 : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd1 (by positivity)
  by_cases hw : 2 * ‖w‖ ≤ 1
  · calc (2 * ‖w‖) ^ ((1 : ℝ) / (d : ℝ)) ≤ (1 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hw (by positivity)
      _ = 1 := Real.one_rpow _
      _ ≤ 2 * (1 + ‖w‖) := by linarith [norm_nonneg w]
  · push Not at hw
    calc (2 * ‖w‖) ^ ((1 : ℝ) / (d : ℝ)) ≤ (2 * ‖w‖) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hw.le hinv_le
      _ = 2 * ‖w‖ := Real.rpow_one _
      _ ≤ 2 * (1 + ‖w‖) := by linarith

/-- **Uniqueness of continuous lifts along any segment:** if two continuous curves `α₁, α₂` on
`[a, b]` satisfy `P_+(α_i(t)) = γ(t)`, agree at `t = a`, and stay off critical points of `P_+`,
then `α₁ = α₂` on ALL of `[a, b]`. -/
theorem phasePoly_lift_unique_on_Icc {d : ℕ} (hd : 3 ≤ d) {a b : ℝ} (hab : a ≤ b)
    {γ α₁ α₂ : ℝ → ℂ} (hα₁ : ContinuousOn α₁ (Icc a b)) (hα₂ : ContinuousOn α₂ (Icc a b))
    (hinit : α₁ a = α₂ a)
    (hP₁ : ∀ t ∈ Icc a b, phasePoly d (α₁ t) = γ t)
    (hP₂ : ∀ t ∈ Icc a b, phasePoly d (α₂ t) = γ t)
    (hcrit : ∀ t ∈ Icc a b, phasePolyDeriv d (α₁ t) ≠ 0) :
    ∀ t ∈ Icc a b, α₁ t = α₂ t := by
  let E : Set (Icc a b) := {t : Icc a b | α₁ t.val = α₂ t.val}
  have hE_closed : IsClosed E :=
    isClosed_eq (hα₁.domRestrict) (hα₂.domRestrict)
  have hE_open : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    have hP'_ne : phasePolyDeriv d (α₁ t₀.val) ≠ 0 := hcrit t₀.val t₀.property
    have hstrict := hasStrictDerivAt_phasePoly (by omega : 1 ≤ d) (α₁ t₀.val)
    have hleft := hstrict.eventually_left_inverse hP'_ne
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hleft
    have hc1 : ContinuousAt (fun t : Icc a b => α₁ t.val) t₀ := hα₁.domRestrict.continuousAt
    have hc2 : ContinuousAt (fun t : Icc a b => α₂ t.val) t₀ := hα₂.domRestrict.continuousAt
    have hev1 : ∀ᶠ t : Icc a b in 𝓝 t₀, dist (α₁ t.val) (α₁ t₀.val) < δ :=
      hc1.eventually (Metric.ball_mem_nhds _ hδ)
    have hev2 : ∀ᶠ t : Icc a b in 𝓝 t₀, dist (α₂ t.val) (α₁ t₀.val) < δ := by
      have ht0_eq : α₁ t₀.val = α₂ t₀.val := ht₀
      rw [ht0_eq]; exact hc2.eventually (Metric.ball_mem_nhds _ hδ)
    filter_upwards [hev1, hev2] with t h1 h2
    have hinv1 := hball h1
    have hinv2 := hball h2
    rw [hP₁ t.val t.property] at hinv1
    rw [hP₂ t.val t.property] at hinv2
    change α₁ t.val = α₂ t.val
    rw [← hinv1, ← hinv2]
  have : ConnectedSpace (Icc a b) := isConnected_iff_connectedSpace.mp (isConnected_Icc hab)
  have hE_univ : E = Set.univ :=
    IsClopen.eq_univ ⟨hE_closed, hE_open⟩ ⟨⟨a, left_mem_Icc.mpr hab⟩, hinit⟩
  intro t ht
  have : (⟨t, ht⟩ : Icc a b) ∈ E := by rw [hE_univ]; trivial
  exact this

/-- **Universal Ray-ODE Continuation Theorem (`IsPicardLindelof`):**
Along ANY straight ray `w(r) = w₀ + r * v` (`r ∈ [0, R]`) avoiding all critical values
`saddleValue d 1 ν` (`ν ∈ Fin (d - 1)`), starting from ANY `y₀` with `P_+(y₀) = w₀`, there exists a
unique `C^1` solution `α` on `[0, R]` with `α 0 = y₀`, `P_+(α r) = w₀ + r * v`, and
`HasDerivWithinAt α (v / P'_+(α r)) (Icc 0 R) r`. -/
theorem rayLift_exists {d : ℕ} (hd : 3 ≤ d) (w₀ v y₀ : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hinit : phasePoly d y₀ = w₀)
    (havoid : ∀ r ∈ Icc (0 : ℝ) R, ∀ ν : Fin (d - 1), w₀ + (r : ℂ) * v ≠ saddleValue d 1 ν.val) :
    ∃ α : ℝ → ℂ, α 0 = y₀ ∧
      (∀ r ∈ Icc (0 : ℝ) R, phasePoly d (α r) = w₀ + (r : ℂ) * v) ∧
      (∀ r ∈ Icc (0 : ℝ) R, HasDerivWithinAt α (v / phasePolyDeriv d (α r)) (Icc 0 R) r) := by
  by_cases hR0 : R = 0
  · subst hR0
    refine ⟨fun _ => y₀, rfl, fun r hr => by
      have : r = 0 := le_antisymm hr.2 hr.1
      subst this; simpa using hinit,
      fun r hr => by
        have : r = 0 := le_antisymm hr.2 hr.1
        subst this
        rw [Set.Icc_self, hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_self, nhdsWithin_empty]
        exact tendsto_bot⟩
  have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
  -- Step 1: Compact preimage set `C_ray = {y ∈ closedBall 0 B | P(y) ∈ segment}` has uniform `‖P'(y)‖ ≥ δ₀ > 0`.
  let B : ℝ := 2 * (1 + ‖w₀‖ + R * ‖v‖) + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let seg : Set ℂ := (fun r : ℝ => w₀ + (r : ℂ) * v) '' Icc 0 R
  have hseg_comp : IsCompact seg :=
    isCompact_Icc.image (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  let C_ray : Set ℂ := Metric.closedBall 0 B ∩ (phasePoly d) ⁻¹' seg
  have hP_cont : Continuous (phasePoly d) := (continuous_pow d).sub (continuous_const.mul continuous_id)
  have hP'_cont : Continuous (phasePolyDeriv d) :=
    (continuous_const.mul (continuous_pow (d - 1))).sub continuous_const
  have hP''_cont : Continuous (phasePolyDeriv2 d) :=
    continuous_const.mul (continuous_pow (d - 2))
  have hC_comp : IsCompact C_ray :=
    (isCompact_closedBall (0 : ℂ) B).inter_right (hseg_comp.isClosed.preimage hP_cont)
  have hy0_mem : y₀ ∈ C_ray := by
    refine ⟨Metric.mem_closedBall.mpr ?_, ⟨0, left_mem_Icc.mpr hR, by simpa using hinit.symm⟩⟩
    rw [dist_zero_right]
    have h1 := phasePoly_root_norm_le_linear hd hinit
    dsimp [B]; nlinarith [norm_nonneg v]
  have hP'_pos_on_C : ∀ y ∈ C_ray, 0 < ‖phasePolyDeriv d y‖ := fun y hy => by
    rw [norm_pos_iff]
    intro h0
    obtain ⟨ν, rfl⟩ := (phasePolyDeriv_eq_zero_iff hd y).mp h0
    rcases hy.2 with ⟨r, hr, hreq⟩
    exact havoid r hr ν (hreq.trans (phasePoly_saddlePoint (by omega) ν.val))
  obtain ⟨y_min, hy_min_mem, hy_min_le⟩ :=
    hC_comp.exists_isMinOn ⟨y₀, hy0_mem⟩ hP'_cont.norm.continuousOn
  let δ₀ : ℝ := ‖phasePolyDeriv d y_min‖
  have hδ₀ : 0 < δ₀ := hP'_pos_on_C y_min hy_min_mem
  -- Step 2: Uniform derivative bound on `closedBall 0 (B + 1)` gives uniform radius `r_step` & Lipschitz constant!
  let M₂ : ℝ := (d : ℝ) * ((d - 1 : ℕ) : ℝ) * (B + 1) ^ (d - 2) + 1
  have hM₂ : 0 < M₂ := by dsimp [M₂]; positivity
  have hP''_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) (B + 1), ‖phasePolyDeriv2 d z‖ ≤ M₂ := fun z hz => by
    have hz_le : ‖z‖ ≤ B + 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    unfold phasePolyDeriv2
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    have hpow : ‖z‖ ^ (d - 2) ≤ (B + 1) ^ (d - 2) := pow_le_pow_left₀ (norm_nonneg z) hz_le _
    dsimp [M₂]
    have h1 : (d : ℝ) * ((d - 1 : ℕ) : ℝ) * ‖z‖ ^ (d - 2) ≤ (d : ℝ) * ((d - 1 : ℕ) : ℝ) * (B + 1) ^ (d - 2) := by gcongr
    linarith
  let a_r : ℝ := min 1 (δ₀ / (2 * M₂))
  have ha_r : 0 < a_r := lt_min zero_lt_one (by positivity)
  have hP'_low : ∀ y ∈ C_ray, ∀ z ∈ Metric.closedBall y a_r, δ₀ / 2 ≤ ‖phasePolyDeriv d z‖ := fun y hy z hz => by
    have hz_in : z ∈ Metric.closedBall (0 : ℂ) (B + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hyB : ‖y‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hy.1
      have hzy : ‖z - y‖ ≤ a_r := dist_eq_norm z y ▸ Metric.mem_closedBall.mp hz
      have : a_r ≤ 1 := min_le_left _ _
      calc ‖z‖ = ‖(z - y) + y‖ := by ring_nf
        _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
        _ ≤ 1 + B := by linarith
        _ = B + 1 := by ring
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := phasePolyDeriv d)
      (f' := phasePolyDeriv2 d) (s := Metric.closedBall (0 : ℂ) (B + 1)) (C := M₂)
      (fun w _ => (hasDerivAt_phasePolyDeriv (by omega) w).hasDerivWithinAt)
      (fun w hw => hP''_bd w hw) (convex_closedBall _ _)
      (Metric.closedBall_subset_closedBall (by linarith : B ≤ B + 1) hy.1) hz_in
    have hzy : ‖z - y‖ ≤ δ₀ / (2 * M₂) := (dist_eq_norm z y ▸ Metric.mem_closedBall.mp hz).trans (min_le_right _ _)
    have hdiff : ‖phasePolyDeriv d z - phasePolyDeriv d y‖ ≤ δ₀ / 2 := by
      calc ‖phasePolyDeriv d z - phasePolyDeriv d y‖ ≤ M₂ * ‖z - y‖ := hlip
        _ ≤ M₂ * (δ₀ / (2 * M₂)) := mul_le_mul_of_nonneg_left hzy hM₂.le
        _ = δ₀ / 2 := by field_simp [hM₂.ne']
    have hy_ge : δ₀ ≤ ‖phasePolyDeriv d y‖ := hy_min_le hy
    have htri : ‖phasePolyDeriv d y‖ - ‖phasePolyDeriv d z‖ ≤ ‖phasePolyDeriv d z - phasePolyDeriv d y‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    linarith
  -- Step 3: One-step Picard–Lindelöf solver of uniform width `h_step > 0`!
  let L_vf : ℝ≥0 := ⟨(‖v‖ + 1) / (δ₀ / 2), by positivity⟩
  let K_vf : ℝ≥0 := ⟨(‖v‖ + 1) * M₂ / (δ₀ / 2) ^ 2, by positivity⟩
  let h_step : ℝ := a_r / (2 * ((L_vf : ℝ) + 1))
  have hh_step : 0 < h_step := div_pos ha_r (by positivity)
  have hone_step : ∀ (t₁ t₂ : ℝ) (z₁ : ℂ), t₁ ∈ Icc 0 R → t₂ ∈ Icc 0 R → t₁ ≤ t₂ → t₂ - t₁ ≤ h_step →
      phasePoly d z₁ = w₀ + (t₁ : ℂ) * v →
      ∃ β : ℝ → ℂ, β t₁ = z₁ ∧
        (∀ t ∈ Icc t₁ t₂, phasePoly d (β t) = w₀ + (t : ℂ) * v) ∧
        (∀ t ∈ Icc t₁ t₂, HasDerivWithinAt β (v / phasePolyDeriv d (β t)) (Icc t₁ t₂) t) := by
    intro t₁ t₂ z₁ ht₁ ht₂ hle hwid hz₁
    have hz₁_C : z₁ ∈ C_ray := by
      refine ⟨Metric.mem_closedBall.mpr ?_, ⟨t₁, ht₁, hz₁.symm⟩⟩
      rw [dist_zero_right]
      have h1 := phasePoly_root_norm_le_linear hd hz₁
      have hw_bd : ‖w₀ + (t₁ : ℂ) * v‖ ≤ ‖w₀‖ + R * ‖v‖ := by
        calc ‖w₀ + (t₁ : ℂ) * v‖ ≤ ‖w₀‖ + ‖(t₁ : ℂ) * v‖ := norm_add_le _ _
          _ = ‖w₀‖ + t₁ * ‖v‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₁.1]
          _ ≤ ‖w₀‖ + R * ‖v‖ := by gcongr; exact ht₁.2
      dsimp [B]; linarith
    let a_nn : ℝ≥0 := ⟨a_r, ha_r.le⟩
    have hPL : IsPicardLindelof (fun (_ : ℝ) (z : ℂ) => v / phasePolyDeriv d z)
        (⟨t₁, left_mem_Icc.mpr hle⟩ : Icc t₁ t₂) z₁ a_nn 0 L_vf K_vf := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro _ _
        refine lipschitzOnWith_iff_norm_sub_le.mpr fun z hz w hw => ?_
        have hPz_ge := hP'_low z₁ hz₁_C z hz
        have hPw_ge := hP'_low z₁ hz₁_C w hw
        have hPz_ne : phasePolyDeriv d z ≠ 0 := norm_pos_iff.mp (by linarith)
        have hPw_ne : phasePolyDeriv d w ≠ 0 := norm_pos_iff.mp (by linarith)
        have hz_in : z ∈ Metric.closedBall (0 : ℂ) (B + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have h1 : ‖z₁‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hz₁_C.1
          have h2 : ‖z - z₁‖ ≤ 1 := (dist_eq_norm z z₁ ▸ Metric.mem_closedBall.mp hz).trans (min_le_left _ _)
          calc ‖z‖ = ‖(z - z₁) + z₁‖ := by ring_nf
            _ ≤ ‖z - z₁‖ + ‖z₁‖ := norm_add_le _ _
            _ ≤ B + 1 := by linarith
        have hw_in : w ∈ Metric.closedBall (0 : ℂ) (B + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have h1 : ‖z₁‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hz₁_C.1
          have h2 : ‖w - z₁‖ ≤ 1 := (dist_eq_norm w z₁ ▸ Metric.mem_closedBall.mp hw).trans (min_le_left _ _)
          calc ‖w‖ = ‖(w - z₁) + z₁‖ := by ring_nf
            _ ≤ ‖w - z₁‖ + ‖z₁‖ := norm_add_le _ _
            _ ≤ B + 1 := by linarith
        have hlipP' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := phasePolyDeriv d)
          (f' := phasePolyDeriv2 d) (s := Metric.closedBall (0 : ℂ) (B + 1)) (C := M₂)
          (fun u _ => (hasDerivAt_phasePolyDeriv (by omega) u).hasDerivWithinAt)
          (fun u hu => hP''_bd u hu) (convex_closedBall _ _) hw_in hz_in
        have hsub_eq : v / phasePolyDeriv d z - v / phasePolyDeriv d w =
            v * (phasePolyDeriv d w - phasePolyDeriv d z) / (phasePolyDeriv d z * phasePolyDeriv d w) := by
          rw [div_sub_div _ _ hPz_ne hPw_ne, mul_comm (phasePolyDeriv d z) v, ← mul_sub]
        rw [hsub_eq, norm_div, norm_mul, norm_mul, norm_sub_rev]
        have hden : (δ₀ / 2) ^ 2 ≤ ‖phasePolyDeriv d z‖ * ‖phasePolyDeriv d w‖ := by
          rw [sq]; exact mul_le_mul hPz_ge hPw_ge (by positivity) (by positivity)
        have hnum : ‖v‖ * ‖phasePolyDeriv d z - phasePolyDeriv d w‖ ≤ (‖v‖ + 1) * M₂ * ‖z - w‖ := by
          calc ‖v‖ * ‖phasePolyDeriv d z - phasePolyDeriv d w‖
              ≤ (‖v‖ + 1) * (M₂ * ‖z - w‖) := mul_le_mul (by linarith) hlipP' (norm_nonneg _) (by positivity)
            _ = (‖v‖ + 1) * M₂ * ‖z - w‖ := by ring
        calc ‖v‖ * ‖phasePolyDeriv d z - phasePolyDeriv d w‖ / (‖phasePolyDeriv d z‖ * ‖phasePolyDeriv d w‖)
            ≤ ((‖v‖ + 1) * M₂ * ‖z - w‖) / (δ₀ / 2) ^ 2 :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = (K_vf : ℝ) * ‖z - w‖ := by
              rw [show (K_vf : ℝ) = (‖v‖ + 1) * M₂ / (δ₀ / 2) ^ 2 from rfl]; ring
      · intro _ _; exact continuousOn_const
      · intro _ _ z hz
        have hPz_ge := hP'_low z₁ hz₁_C z hz
        rw [norm_div]
        exact div_le_div₀ (by positivity) (by linarith) (by positivity) hPz_ge
      · simp only [sub_self, max_eq_left (sub_nonneg.mpr hle)]
        rw [NNReal.coe_zero, sub_zero, show (a_nn : ℝ) = a_r from rfl]
        calc (L_vf : ℝ) * (t₂ - t₁) ≤ (L_vf : ℝ) * h_step := mul_le_mul_of_nonneg_left hwid L_vf.coe_nonneg
          _ ≤ (2 * ((L_vf : ℝ) + 1)) * (a_r / (2 * ((L_vf : ℝ) + 1))) := by dsimp [h_step]; gcongr; linarith
          _ = a_r := mul_div_cancel₀ _ (by positivity)
    obtain ⟨β, hβ0, hβ_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    have hβ_cont : ContinuousOn β (Icc t₁ t₂) := fun t ht => (hβ_deriv t ht).continuousWithinAt
    -- First-exit proof that `β t ∈ closedBall z₁ a_r` for ALL `t ∈ Icc t₁ t₂`:
    have hβ_in_ball : ∀ t ∈ Icc t₁ t₂, β t ∈ Metric.closedBall z₁ a_r := by
      by_contra hnot; push Not at hnot
      let S_out : Set ℝ := {t ∈ Icc t₁ t₂ | a_r ≤ ‖β t - z₁‖}
      have hSout_ne : S_out.Nonempty := by
        rcases hnot with ⟨t, ht, hgt⟩
        exact ⟨t, ht, le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hgt)⟩
      have hSout_cl : IsClosed S_out :=
        ((hβ_cont.sub continuousOn_const).norm).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hSout_bdd : BddBelow S_out := ⟨t₁, fun _ hx => hx.1.1⟩
      let s₀ : ℝ := sInf S_out
      have hs₀_mem : s₀ ∈ S_out := hSout_cl.csInf_mem hSout_ne hSout_bdd
      have hs₀_sub : Icc t₁ s₀ ⊆ Icc t₁ t₂ := Icc_subset_Icc_right hs₀_mem.1.2
      have hball_pre : ∀ t ∈ Icc t₁ s₀, β t ∈ Metric.closedBall z₁ a_r := fun t ht => by
        rw [Metric.mem_closedBall, dist_eq_norm]
        by_cases hlt : t < s₀
        · by_contra hge; push Not at hge
          have : s₀ ≤ t := csInf_le hSout_bdd ⟨hs₀_sub ht, hge.le⟩
          linarith
        · have hteq : t = s₀ := le_antisymm ht.2 (not_lt.mp hlt)
          subst hteq
          by_cases heq1 : t₁ = s₀
          · rw [← heq1, hβ0, sub_self, norm_zero]; exact ha_r.le
          · have hlt1 : t₁ < s₀ := lt_of_le_of_ne hs₀_mem.1.1 heq1
            have hnh_sub : ∀ᶠ t in 𝓝[<] s₀, ‖β t - z₁‖ ≤ a_r := by
              filter_upwards [Ioo_mem_nhdsLT hlt1] with t ht_ioo
              by_contra hgt; push Not at hgt
              have : s₀ ≤ t := csInf_le hSout_bdd ⟨⟨ht_ioo.1.le, ht_ioo.2.le.trans hs₀_mem.1.2⟩, hgt.le⟩
              linarith [ht_ioo.2]
            have hcont_at : Tendsto (fun t => ‖β t - z₁‖) (𝓝[<] s₀) (𝓝 ‖β s₀ - z₁‖) := by
              have h1 : ContinuousWithinAt (fun t => ‖β t - z₁‖) (Icc t₁ t₂) s₀ :=
                ((hβ_cont s₀ hs₀_mem.1).sub (continuousWithinAt_const (b := z₁))).norm
              have hle_f : 𝓝[<] s₀ ≤ 𝓝[Icc t₁ t₂] s₀ := by
                rw [nhdsWithin_le_iff]
                exact Filter.mem_of_superset (Ioo_mem_nhdsLT hlt1) fun x hx =>
                  ⟨hx.1.le, hx.2.le.trans hs₀_mem.1.2⟩
              exact h1.tendsto.mono_left hle_f
            have : (𝓝[<] s₀).NeBot := nhdsLT_neBot s₀
            exact le_of_tendsto hcont_at hnh_sub
      have hlip_pre := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := β)
        (f' := fun t => v / phasePolyDeriv d (β t)) (s := Icc t₁ s₀) (C := (L_vf : ℝ))
        (fun t ht => (hβ_deriv t (hs₀_sub ht)).mono hs₀_sub)
        (fun t ht => by
          have hge := hP'_low z₁ hz₁_C (β t) (hball_pre t ht)
          rw [norm_div]; exact div_le_div₀ (by positivity) (by linarith) (by positivity) hge)
        (convex_Icc t₁ s₀) (left_mem_Icc.mpr hs₀_mem.1.1) (right_mem_Icc.mpr hs₀_mem.1.1)
      rw [hβ0, Real.norm_of_nonneg (sub_nonneg.mpr hs₀_mem.1.1)] at hlip_pre
      have hlt_a : (L_vf : ℝ) * (s₀ - t₁) < a_r := by
        calc (L_vf : ℝ) * (s₀ - t₁) ≤ (L_vf : ℝ) * (t₂ - t₁) :=
              mul_le_mul_of_nonneg_left (by linarith [hs₀_mem.1.2]) L_vf.coe_nonneg
          _ ≤ (L_vf : ℝ) * h_step := mul_le_mul_of_nonneg_left hwid L_vf.coe_nonneg
          _ ≤ ((L_vf : ℝ) + 1) * (a_r / (2 * ((L_vf : ℝ) + 1))) := by dsimp [h_step]; gcongr; linarith
          _ = a_r / 2 := by field_simp [(by positivity : ((L_vf : ℝ) + 1) ≠ 0)]
          _ < a_r := half_lt_self ha_r
      linarith [hs₀_mem.2]
    refine ⟨β, hβ0, ?_, hβ_deriv⟩
    -- Prove `g(t) := P_+(β t) - (w₀ + t * v)` has derivative `0` on `[t₁, t₂]`, hence `≡ 0`!
    let g : ℝ → ℂ := fun t => phasePoly d (β t) - (w₀ + (t : ℂ) * v)
    have hg_deriv : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt g 0 (Icc t₁ t₂) t := fun t ht => by
      have hP'_ne : phasePolyDeriv d (β t) ≠ 0 :=
        norm_pos_iff.mp (by linarith [hP'_low z₁ hz₁_C (β t) (hβ_in_ball t ht)])
      have hcomp : HasDerivWithinAt (fun s => phasePoly d (β s))
          (phasePolyDeriv d (β t) * (v / phasePolyDeriv d (β t))) (Icc t₁ t₂) t :=
        (hasDerivAt_phasePoly (by omega) (β t)).comp_hasDerivWithinAt t (hβ_deriv t ht)
      have hlin : HasDerivWithinAt (fun s : ℝ => w₀ + (s : ℂ) * v) v (Icc t₁ t₂) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v |>.const_add w₀).hasDerivWithinAt
      refine (hcomp.sub hlin).congr_deriv ?_
      rw [mul_div_cancel₀ _ hP'_ne, sub_self]
    have hg0 : g t₁ = 0 := by dsimp [g]; rw [hβ0, hz₁, sub_self]
    intro t ht
    have hzero : ‖g t - g t₁‖ ≤ 0 * ‖t - t₁‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := fun _ => (0 : ℂ))
        (s := Icc t₁ t₂) (C := 0) hg_deriv (fun _ _ => by simp) (convex_Icc t₁ t₂)
        (left_mem_Icc.mpr hle) ht
    rw [zero_mul, hg0, sub_zero] at hzero
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)
  -- Step 4: Glue `N` uniform steps of width `R / N ≤ h_step` by induction on `k ≤ N`!
  let N : ℕ := Nat.ceil (R / h_step) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_step : R / (N : ℝ) ≤ h_step := by
    have h1 : R / h_step ≤ (N : ℝ) := (Nat.le_ceil _).trans (by dsimp [N]; push_cast; linarith)
    exact (div_le_iff₀ (by exact_mod_cast hN_pos)).mpr (by rw [mul_comm]; exact (div_le_iff₀ hh_step).mp h1)
  let pt : ℕ → ℝ := fun k => (k : ℝ) * (R / (N : ℝ))
  have hpt_mono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → pt k₁ ≤ pt k₂ := fun k₁ k₂ h =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (div_nonneg hR (by exact_mod_cast hN_pos.le))
  have hpt_le_R : ∀ k ≤ N, pt k ≤ R := fun k hk => by
    dsimp [pt]
    calc (k : ℝ) * (R / (N : ℝ)) ≤ (N : ℝ) * (R / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
      _ = R := mul_div_cancel₀ _ (by exact_mod_cast hN_pos.ne')
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ α : ℝ → ℂ, α 0 = y₀ ∧
        (∀ r ∈ Icc (0 : ℝ) (pt k), phasePoly d (α r) = w₀ + (r : ℂ) * v) ∧
        (∀ r ∈ Icc (0 : ℝ) (pt k), HasDerivWithinAt α (v / phasePolyDeriv d (α r)) (Icc 0 (pt k)) r) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => y₀, rfl, fun r hr => ?_, fun r hr => ?_⟩
      · have hr0 : r = 0 := le_antisymm (by simpa [pt] using hr.2) hr.1
        subst hr0; simpa using hinit
      · have hr0 : r = 0 := le_antisymm (by simpa [pt] using hr.2) hr.1
        subst hr0
        have hIcc : Icc (0 : ℝ) (pt 0) = {0} := by simp [pt]
        rw [hIcc, hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_self, nhdsWithin_empty]
        exact tendsto_bot
    | succ k ih =>
      intro hkN
      obtain ⟨α₁, hα₁_0, hα₁_P, hα₁_d⟩ := ih (Nat.le_of_succ_le hkN)
      have htk_mem : pt k ∈ Icc 0 R := ⟨by dsimp [pt]; positivity, hpt_le_R k (Nat.le_of_succ_le hkN)⟩
      have htk1_mem : pt (k + 1) ∈ Icc 0 R := ⟨by dsimp [pt]; positivity, hpt_le_R (k + 1) hkN⟩
      have htk_le : pt k ≤ pt (k + 1) := hpt_mono k (k + 1) (Nat.le_succ k)
      have hdiff_eq : pt (k + 1) - pt k = R / (N : ℝ) := by dsimp [pt]; push_cast; ring
      obtain ⟨β, hβ_0, hβ_P, hβ_d⟩ := hone_step (pt k) (pt (k + 1)) (α₁ (pt k))
        htk_mem htk1_mem htk_le (hdiff_eq.symm ▸ hN_step)
        (hα₁_P (pt k) ⟨htk_mem.1, le_rfl⟩)
      let α : ℝ → ℂ := fun r => if r ≤ pt k then α₁ r else β r
      have hα_left : Set.EqOn α α₁ (Icc 0 (pt k)) := fun r hr => by dsimp [α]; simp only [hr.2, ↓reduceIte]
      have hα_right : Set.EqOn α β (Icc (pt k) (pt (k + 1))) := fun r hr => by
        dsimp [α]; split_ifs with h
        · have heq : r = pt k := le_antisymm h hr.1
          subst heq; exact hβ_0.symm
        · rfl
      refine ⟨α, by dsimp [α]; simp only [htk_mem.1, ↓reduceIte]; exact hα₁_0, fun r hr => ?_, fun r hr => ?_⟩
      · by_cases hle : r ≤ pt k
        · rw [hα_left ⟨hr.1, hle⟩]; exact hα₁_P r ⟨hr.1, hle⟩
        · push Not at hle
          rw [hα_right ⟨hle.le, hr.2⟩]; exact hβ_P r ⟨hle.le, hr.2⟩
      · have hunion : Icc (0 : ℝ) (pt (k + 1)) = Icc 0 (pt k) ∪ Icc (pt k) (pt (k + 1)) :=
          (Icc_union_Icc_eq_Icc htk_mem.1 htk_le).symm
        rw [hunion]
        by_cases hlt : r < pt k
        · have hd1 : HasDerivWithinAt α (v / phasePolyDeriv d (α r)) (Icc 0 (pt k)) r := by
            rw [hα_left ⟨hr.1, hlt.le⟩]
            exact (hα₁_d r ⟨hr.1, hlt.le⟩).congr hα_left (hα_left ⟨hr.1, hlt.le⟩)
          exact hd1.mono_of_mem_nhdsWithin (by
            have h1 : Iio (pt k) ∈ 𝓝[Icc 0 (pt k) ∪ Icc (pt k) (pt (k + 1))] r :=
              nhdsWithin_le_nhds (Iio_mem_nhds hlt)
            exact Filter.mem_of_superset (Filter.inter_mem h1 self_mem_nhdsWithin) fun x hx => by
              rcases hx.2 with hL | hR
              · exact hL
              · exfalso; exact not_lt_of_ge hR.1 hx.1)
        · by_cases hgt : pt k < r
          · have hd2 : HasDerivWithinAt α (v / phasePolyDeriv d (α r)) (Icc (pt k) (pt (k + 1))) r := by
              rw [hα_right ⟨hgt.le, hr.2⟩]
              exact (hβ_d r ⟨hgt.le, hr.2⟩).congr hα_right (hα_right ⟨hgt.le, hr.2⟩)
            exact hd2.mono_of_mem_nhdsWithin (by
              have h1 : Ioi (pt k) ∈ 𝓝[Icc 0 (pt k) ∪ Icc (pt k) (pt (k + 1))] r :=
                nhdsWithin_le_nhds (Ioi_mem_nhds hgt)
              exact Filter.mem_of_superset (Filter.inter_mem h1 self_mem_nhdsWithin) fun x hx => by
                rcases hx.2 with hL | hR
                · exfalso; exact not_lt_of_ge hL.2 hx.1
                · exact hR)
          · have heq : r = pt k := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            subst heq
            have hd1 : HasDerivWithinAt α (v / phasePolyDeriv d (α (pt k))) (Icc 0 (pt k)) (pt k) := by
              rw [hα_left ⟨htk_mem.1, le_rfl⟩]
              exact (hα₁_d (pt k) ⟨htk_mem.1, le_rfl⟩).congr hα_left (hα_left ⟨htk_mem.1, le_rfl⟩)
            have hd2 : HasDerivWithinAt α (v / phasePolyDeriv d (α (pt k))) (Icc (pt k) (pt (k + 1))) (pt k) := by
              rw [hα_right ⟨le_rfl, htk_le⟩]
              exact (hβ_d (pt k) ⟨le_rfl, htk_le⟩).congr hα_right (hα_right ⟨le_rfl, htk_le⟩)
            exact hd1.union hd2
  obtain ⟨α, hα0, hαP, hαd⟩ := hind N le_rfl
  have hptN : pt N = R := by dsimp [pt]; exact mul_div_cancel₀ _ (by exact_mod_cast hN_pos.ne')
  rw [hptN] at hαP hαd
  exact ⟨α, hα0, hαP, hαd⟩

/-- **Local Holomorphy of Ray Continuation:**
Whenever `w₀ + r * v` (`r ∈ [0, R]`) avoids all critical values `saddleValue d 1 ν`, the lift
`α` extends to a unique holomorphic local inverse `ψ` on a neighborhood of the entire segment:
for any `(w₀', y₀')` sufficiently close to `(w₀, y₀)` with `P_+(y₀') = w₀'`, the continuous lift
along `w₀' + r * v` agrees at `R` with a holomorphic function `ψ` at `w₀' + R * v` satisfying
`HasStrictDerivAt ψ (phasePolyDeriv d (α R))⁻¹ (w₀ + R * v)`. -/
theorem rayLift_holomorphic_end {d : ℕ} (hd : 3 ≤ d) (w₀ v y₀ : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (_hinit : phasePoly d y₀ = w₀)
    (havoid : ∀ r ∈ Icc (0 : ℝ) R, ∀ ν : Fin (d - 1), w₀ + (r : ℂ) * v ≠ saddleValue d 1 ν.val)
    {α : ℝ → ℂ} (hα0 : α 0 = y₀)
    (hαP : ∀ r ∈ Icc (0 : ℝ) R, phasePoly d (α r) = w₀ + (r : ℂ) * v)
    (hαc : ContinuousOn α (Icc 0 R)) :
    ∃ (δ₁ δ₂ : ℝ) (ψ : ℂ → ℂ), 0 < δ₁ ∧ 0 < δ₂ ∧
      HasStrictDerivAt ψ (phasePolyDeriv d (α R))⁻¹ (w₀ + (R : ℂ) * v) ∧
      (∀ w ∈ Metric.ball (w₀ + (R : ℂ) * v) δ₂, DifferentiableAt ℂ ψ w ∧ phasePoly d (ψ w) = w) ∧
      (∀ (w₀' v' y₀' : ℂ) (β : ℝ → ℂ),
        ‖w₀' - w₀‖ < δ₁ → ‖v' - v‖ < δ₁ → ‖y₀' - y₀‖ < δ₁ →
        β 0 = y₀' → ContinuousOn β (Icc 0 R) →
        (∀ r ∈ Icc (0 : ℝ) R, phasePoly d (β r) = w₀' + (r : ℂ) * v') →
        β R = ψ (w₀' + (R : ℂ) * v')) := by
  -- At every `t ∈ [0, R]`, `P'_+(α t) ≠ 0`, so `HasStrictDerivAt.localInverse` gives open biholomorphic balls!
  have hP'_ne : ∀ t ∈ Icc (0 : ℝ) R, phasePolyDeriv d (α t) ≠ 0 := fun t ht h0 => by
    obtain ⟨ν, hν⟩ := (phasePolyDeriv_eq_zero_iff hd (α t)).mp h0
    have h1 := hαP t ht
    rw [hν, phasePoly_saddlePoint (by omega) ν.val] at h1
    exact havoid t ht ν h1.symm
  -- For each `t ∈ [0, R]`, extract local inverse `ψ_t` + ball radii `ε_t, ρ_t > 0`!
  have hloc : ∀ t : Icc (0 : ℝ) R, ∃ (ε ρ : ℝ) (ψ : ℂ → ℂ), 0 < ε ∧ 0 < ρ ∧
      HasStrictDerivAt ψ (phasePolyDeriv d (α t.val))⁻¹ (w₀ + (t.val : ℂ) * v) ∧
      (∀ z ∈ Metric.ball (α t.val) ε, ψ (phasePoly d z) = z) ∧
      (∀ w ∈ Metric.ball (w₀ + (t.val : ℂ) * v) ρ,
        ψ w ∈ Metric.ball (α t.val) ε ∧ phasePoly d (ψ w) = w ∧ DifferentiableAt ℂ ψ w) := fun t => by
    have hsd := hasStrictDerivAt_phasePoly (by omega : 1 ≤ d) (α t.val)
    have hne := hP'_ne t.val t.property
    let ψ := hsd.localInverse (phasePoly d) (phasePolyDeriv d (α t.val)) (α t.val) hne
    have hψ_sd : HasStrictDerivAt ψ (phasePolyDeriv d (α t.val))⁻¹ (w₀ + (t.val : ℂ) * v) := by
      rw [← hαP t.val t.property]; exact hsd.to_localInverse hne
    have hleft := hsd.eventually_left_inverse hne
    have hright := hsd.eventually_right_inverse hne
    rw [hαP t.val t.property] at hright
    have hP'_ev : ∀ᶠ z in 𝓝 (α t.val), phasePolyDeriv d z ≠ 0 :=
      ((continuous_const.mul (continuous_pow (d - 1))).sub continuous_const).continuousAt.eventually_ne hne
    obtain ⟨ε, hε, hε_prop⟩ := Metric.eventually_nhds_iff.mp (hleft.and hP'_ev)
    have hψ_val : ψ (w₀ + (t.val : ℂ) * v) = α t.val := by
      rw [← hαP t.val t.property]; exact (hε_prop (by simpa using hε)).1
    have hψ_cont : ContinuousAt ψ (w₀ + (t.val : ℂ) * v) := hψ_sd.hasDerivAt.continuousAt
    have hball_ev : ∀ᶠ w in 𝓝 (w₀ + (t.val : ℂ) * v), ψ w ∈ Metric.ball (α t.val) ε := by
      rw [← hψ_val]; exact hψ_cont.eventually (Metric.ball_mem_nhds _ hε)
    obtain ⟨ρ, hρ, hρ_prop⟩ := Metric.eventually_nhds_iff.mp (hball_ev.and hright)
    refine ⟨ε, ρ, ψ, hε, hρ, hψ_sd, fun z hz => (hε_prop hz).1, fun w hw => ?_⟩
    obtain ⟨hmem, hr_eq⟩ := hρ_prop hw
    have hdiff_w : DifferentiableAt ℂ ψ w := by
      have hsd_z := hasStrictDerivAt_phasePoly (by omega : 1 ≤ d) (ψ w)
      have hne_z : phasePolyDeriv d (ψ w) ≠ 0 := (hε_prop hmem).2
      have hleft_z : ∀ᶠ z in 𝓝 (ψ w), ψ (phasePoly d z) = z :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmem) fun z hz => (hε_prop hz).1
      have hsd_ψ := hsd_z.to_local_left_inverse hne_z hleft_z
      rw [hr_eq] at hsd_ψ
      exact hsd_ψ.hasDerivAt.differentiableAt
    exact ⟨hmem, hr_eq, hdiff_w⟩
  -- Compactness of `[0, R]` gives a finite uniform step `M ≥ 1` where consecutive balls overlap!
  have hcov : ∀ t ∈ Icc (0 : ℝ) R, ∃ (η : ℝ) (ε ρ : ℝ) (ψ : ℂ → ℂ),
      0 < η ∧ 0 < ε ∧ 0 < ρ ∧
      (∀ s ∈ Icc (0 : ℝ) R, |s - t| ≤ η → w₀ + (s : ℂ) * v ∈ Metric.ball (w₀ + (t : ℂ) * v) (ρ / 2) ∧
        α s ∈ Metric.ball (α t) (ε / 2)) ∧
      (∀ z ∈ Metric.ball (α t) ε, ψ (phasePoly d z) = z) ∧
      (∀ w ∈ Metric.ball (w₀ + (t : ℂ) * v) ρ,
        ψ w ∈ Metric.ball (α t) ε ∧ phasePoly d (ψ w) = w ∧ DifferentiableAt ℂ ψ w) := fun t ht => by
    obtain ⟨ε, ρ, ψ, hε, hρ, _, hL, hR_p⟩ := hloc ⟨t, ht⟩
    have hcont_w : ContinuousAt (fun s : ℝ => w₀ + (s : ℂ) * v) t :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    have hev1 : ∀ᶠ (s : ℝ) in 𝓝[Icc (0 : ℝ) R] t, w₀ + (s : ℂ) * v ∈ Metric.ball (w₀ + (t : ℂ) * v) (ρ / 2) :=
      (hcont_w.eventually (Metric.ball_mem_nhds _ (half_pos hρ))).filter_mono nhdsWithin_le_nhds
    have hev2 : ∀ᶠ s in 𝓝[Icc 0 R] t, α s ∈ Metric.ball (α t) (ε / 2) :=
      (hαc t ht).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    obtain ⟨η, hη, hη_prop⟩ := Metric.mem_nhdsWithin_iff.mp (hev1.and hev2)
    refine ⟨η / 2, ε, ρ, ψ, half_pos hη, hε, hρ, fun s hs hdist => hη_prop ⟨by
      rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_le_of_lt hdist (half_lt_self hη), hs⟩, hL, hR_p⟩
  -- Pick finite subcover of `[0, R]`, extract minimum `η_min`, and build a uniform grid `0 = s_0 < ... < s_M = R`!
  let openU : Icc (0 : ℝ) R → Set ℝ := fun t => Metric.ball t.val (Classical.choose (hcov t.val t.property))
  have hU_open : ∀ t : Icc (0 : ℝ) R, IsOpen (openU t) := fun _ => Metric.isOpen_ball
  have hU_cov : Icc (0 : ℝ) R ⊆ ⋃ t : Icc (0 : ℝ) R, openU t := fun s hs =>
    Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (Classical.choose_spec (hcov s hs)).choose_spec.choose_spec.choose_spec.1⟩
  obtain ⟨F_cov, hF_cov⟩ := isCompact_Icc.elim_finite_subcover openU hU_open hU_cov
  -- Extract Lebesgue number `η₀ > 0` for the finite open cover `F_cov` of `Icc 0 R`!
  obtain ⟨η₀, hη₀, hLeb⟩ := lebesgue_number_lemma_of_metric (c := fun i : F_cov => openU i.val)
    isCompact_Icc (fun _ => Metric.isOpen_ball) (by
      intro x hx
      rcases Set.mem_iUnion₂.mp (hF_cov hx) with ⟨t, htF, hxt⟩
      exact Set.mem_iUnion.mpr ⟨⟨t, htF⟩, hxt⟩)
  -- Choose `M ≥ 1` so that `R / M < η₀ / 2`, then each segment `[s_k, s_{k+1}]` sits inside ONE cover ball!
  let M : ℕ := Nat.ceil (2 * R / η₀) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hstep_lt : R / (M : ℝ) < η₀ / 2 := by
    have h1 : 2 * R / η₀ < (M : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by dsimp [M]; push_cast; linarith)
    rw [div_lt_div_iff₀ (by exact_mod_cast hM_pos) zero_lt_two]
    have := (div_lt_iff₀ hη₀).mp h1
    linarith
  let grid : ℕ → ℝ := fun k => (k : ℝ) * (R / (M : ℝ))
  have hgrid_mem : ∀ k ≤ M, grid k ∈ Icc 0 R := fun k hk =>
    ⟨by dsimp [grid]; positivity, by
      dsimp [grid]
      calc (k : ℝ) * (R / (M : ℝ)) ≤ (M : ℝ) * (R / (M : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
        _ = R := mul_div_cancel₀ _ (by exact_mod_cast hM_pos.ne')⟩
  -- For each step `k < M`, pick a single local chart `(t_k, ε_k, ρ_k, ψ_k)` covering ALL of `[grid k, grid (k+1)]`!
  have hchart : ∀ k < M, ∃ (t_k : ℝ) (ht_k : t_k ∈ Icc 0 R) (ε_k ρ_k : ℝ) (ψ_k : ℂ → ℂ),
      0 < ε_k ∧ 0 < ρ_k ∧
      (∀ s ∈ Icc (grid k) (grid (k + 1)),
        w₀ + (s : ℂ) * v ∈ Metric.ball (w₀ + (t_k : ℂ) * v) (ρ_k / 2) ∧
        α s ∈ Metric.ball (α t_k) (ε_k / 2)) ∧
      (∀ z ∈ Metric.ball (α t_k) ε_k, ψ_k (phasePoly d z) = z) ∧
      (∀ w ∈ Metric.ball (w₀ + (t_k : ℂ) * v) ρ_k,
        ψ_k w ∈ Metric.ball (α t_k) ε_k ∧ phasePoly d (ψ_k w) = w ∧ DifferentiableAt ℂ ψ_k w) := fun k hk => by
    have hg_mem := hgrid_mem k hk.le
    obtain ⟨i, hi_sub⟩ := hLeb (grid k) hg_mem
    let t_k := i.val.val
    have ht_k : t_k ∈ Icc 0 R := i.val.property
    have hsp := hcov t_k ht_k
    let η_k := Classical.choose hsp
    let ε_k := Classical.choose (Classical.choose_spec hsp)
    let ρ_k := Classical.choose (Classical.choose_spec (Classical.choose_spec hsp))
    let ψ_k := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hsp)))
    have hprop := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hsp)))
    refine ⟨t_k, ht_k, ε_k, ρ_k, ψ_k, hprop.2.1, hprop.2.2.1, fun s hs => ?_, hprop.2.2.2.2.1, hprop.2.2.2.2.2⟩
    have hs_ball : s ∈ Metric.ball (grid k) η₀ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have hdiff : grid (k + 1) - grid k = R / (M : ℝ) := by dsimp [grid]; push_cast; ring
      linarith [hs.2, hstep_lt, hη₀]
    have hs_in_U : s ∈ openU i.val := hi_sub hs_ball
    have hs_dist : |s - t_k| ≤ η_k := le_of_lt (by simpa [openU, Metric.mem_ball, Real.dist_eq, t_k, η_k] using hs_in_U)
    have hs_Icc : s ∈ Icc 0 R := ⟨le_trans hg_mem.1 hs.1, le_trans hs.2 (hgrid_mem (k + 1) hk).2⟩
    exact hprop.2.2.2.1 s hs_Icc hs_dist
  -- Also grab the end chart at `t = R`:
  obtain ⟨ε_end, ρ_end, ψ_end, hε_end, hρ_end, hψ_end_sd, hψ_end_L, hψ_end_R⟩ := hloc ⟨R, right_mem_Icc.mpr hR⟩
  -- Backward induction on `k` (or forward induction on `k ≤ M`!):
  -- Prove by induction on `k ≤ M` that for EVERY `δ_out > 0` there exists `δ_in > 0` such that
  -- `‖w₀' - w₀‖ < δ_in ∧ ‖y₀' - y₀‖ < δ_in → ‖β (grid k) - α (grid k)‖ < δ_out`!
  have hind_close : ∀ k ≤ M, ∀ δ_out : ℝ, 0 < δ_out →
      ∃ δ_in : ℝ, 0 < δ_in ∧
        ∀ (w₀' v' y₀' : ℂ) (β : ℝ → ℂ),
          ‖w₀' - w₀‖ < δ_in → ‖v' - v‖ < δ_in → ‖y₀' - y₀‖ < δ_in →
          β 0 = y₀' → ContinuousOn β (Icc 0 R) →
          (∀ r ∈ Icc (0 : ℝ) R, phasePoly d (β r) = w₀' + (r : ℂ) * v') →
          ‖β (grid k) - α (grid k)‖ < δ_out := by
    intro k
    induction k with
    | zero =>
      intro _ δ_out hδ_out
      refine ⟨δ_out, hδ_out, fun w₀' v' y₀' β _ _ hy0 hβ0 _ _ => ?_⟩
      simpa [grid, hβ0, hα0] using hy0
    | succ k ih =>
      intro hkM δ_out hδ_out
      obtain ⟨t_k, ht_k, ε_k, ρ_k, ψ_k, hε_k, hρ_k, hseg_k, hL_k, hR_k⟩ := hchart k (Nat.lt_of_succ_le hkM)
      -- Since `ψ_k` is continuous at `w₀ + grid (k+1) * v` with value `α (grid (k+1))`, pick `r_w ≤ ρ_k / 2`!
      have hg1_in : w₀ + (grid (k + 1) : ℂ) * v ∈ Metric.ball (w₀ + (t_k : ℂ) * v) (ρ_k / 2) :=
        (hseg_k (grid (k + 1)) ⟨by dsimp [grid]; push_cast; linarith [div_nonneg hR (by exact_mod_cast hM_pos.le : (0 : ℝ) ≤ M)], le_rfl⟩).1
      have hg1_ball : w₀ + (grid (k + 1) : ℂ) * v ∈ Metric.ball (w₀ + (t_k : ℂ) * v) ρ_k :=
        Metric.ball_subset_ball (half_le_self hρ_k.le) hg1_in
      have hψk_val : ψ_k (w₀ + (grid (k + 1) : ℂ) * v) = α (grid (k + 1)) := by
        have h1 := (hseg_k (grid (k + 1)) ⟨by dsimp [grid]; push_cast; linarith [div_nonneg hR (by exact_mod_cast hM_pos.le : (0 : ℝ) ≤ M)], le_rfl⟩).2
        rw [← hαP (grid (k + 1)) (hgrid_mem (k + 1) hkM)]
        exact hL_k _ (Metric.ball_subset_ball (half_le_self hε_k.le) h1)
      have hψk_cont : ContinuousAt ψ_k (w₀ + (grid (k + 1) : ℂ) * v) := (hR_k _ hg1_ball).2.2.continuousAt
      obtain ⟨r_w, hr_w, hr_w_prop⟩ := Metric.eventually_nhds_iff.mp
        (hψk_cont.eventually (Metric.ball_mem_nhds _ hδ_out))
      -- By IH, choose `δ_prev` so `‖β (grid k) - α (grid k)‖ < ε_k / 2`!
      obtain ⟨δ_prev, hδ_prev, hprev⟩ := ih (Nat.le_of_succ_le hkM) (ε_k / 2) (half_pos hε_k)
      let δ_in : ℝ := min δ_prev (min (ρ_k / (2 * (1 + R))) (r_w / (1 + R)))
      refine ⟨δ_in, lt_min hδ_prev (lt_min (div_pos hρ_k (by linarith)) (div_pos hr_w (by linarith))),
        fun w₀' v' y₀' β hw₀' hv' hy₀' hβ0 hβc hβP => ?_⟩
      have hprev_k := hprev w₀' v' y₀' β (lt_of_lt_of_le hw₀' (min_le_left _ _))
        (lt_of_lt_of_le hv' (min_le_left _ _)) (lt_of_lt_of_le hy₀' (min_le_left _ _)) hβ0 hβc hβP
      have hshift_bd : ∀ s ∈ Icc (0 : ℝ) R, ‖(w₀' + (s : ℂ) * v') - (w₀ + (s : ℂ) * v)‖ < min (ρ_k / 2) r_w := fun s hs => by
        have hrew : (w₀' + (s : ℂ) * v') - (w₀ + (s : ℂ) * v) = (w₀' - w₀) + (s : ℂ) * (v' - v) := by ring
        rw [hrew]
        have htri : ‖(w₀' - w₀) + (s : ℂ) * (v' - v)‖ ≤ ‖w₀' - w₀‖ + s * ‖v' - v‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        have hlt_in : ‖w₀' - w₀‖ + s * ‖v' - v‖ < (1 + R) * δ_in := by
          have h1 : s * ‖v' - v‖ ≤ R * ‖v' - v‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
          nlinarith
        refine lt_of_le_of_lt htri (lt_of_lt_of_le hlt_in ?_)
        refine le_min ?_ ?_
        · calc (1 + R) * δ_in ≤ (1 + R) * (ρ_k / (2 * (1 + R))) :=
                mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
            _ = ρ_k / 2 := by field_simp [(by linarith : (1 + R) ≠ 0)]
        · calc (1 + R) * δ_in ≤ (1 + R) * (r_w / (1 + R)) :=
                mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
            _ = r_w := by field_simp [(by linarith : (1 + R) ≠ 0)]
      -- Show `β (grid k) = ψ_k (w₀' + grid k * v')` and by uniqueness on `[grid k, grid (k+1)]`, `β s = ψ_k (w₀' + s * v')`!
      have hg_le : grid k ≤ grid (k + 1) := by dsimp [grid]; push_cast; linarith [div_nonneg hR (by exact_mod_cast hM_pos.le : (0 : ℝ) ≤ M)]
      have hβ_gk_in : β (grid k) ∈ Metric.ball (α t_k) ε_k := by
        have hα_in := (hseg_k (grid k) ⟨le_rfl, hg_le⟩).2
        rw [Metric.mem_ball, dist_eq_norm] at hα_in ⊢
        calc ‖β (grid k) - α t_k‖ = ‖(β (grid k) - α (grid k)) + (α (grid k) - α t_k)‖ := by ring_nf
          _ ≤ ‖β (grid k) - α (grid k)‖ + ‖α (grid k) - α t_k‖ := norm_add_le _ _
          _ < ε_k / 2 + ε_k / 2 := add_lt_add hprev_k hα_in
          _ = ε_k := add_halves ε_k
      have hβ_init_eq : β (grid k) = ψ_k (w₀' + (grid k : ℂ) * v') := by
        rw [← hβP (grid k) (hgrid_mem k (Nat.le_of_succ_le hkM))]
        exact (hL_k _ hβ_gk_in).symm
      have hseg_in_ρ : ∀ s ∈ Icc (grid k) (grid (k + 1)),
          w₀' + (s : ℂ) * v' ∈ Metric.ball (w₀ + (t_k : ℂ) * v) ρ_k := fun s hs => by
        have hs0 := (hseg_k s hs).1
        have hsI : s ∈ Icc (0 : ℝ) R := ⟨le_trans (hgrid_mem k (Nat.le_of_succ_le hkM)).1 hs.1,
          le_trans hs.2 (hgrid_mem (k + 1) hkM).2⟩
        have hsh := lt_of_lt_of_le (hshift_bd s hsI) (min_le_left _ _)
        rw [Metric.mem_ball, dist_eq_norm] at hs0 ⊢
        calc ‖(w₀' + (s : ℂ) * v') - (w₀ + (t_k : ℂ) * v)‖
            = ‖((w₀' + (s : ℂ) * v') - (w₀ + (s : ℂ) * v)) + ((w₀ + (s : ℂ) * v) - (w₀ + (t_k : ℂ) * v))‖ := by ring_nf
          _ ≤ ‖(w₀' + (s : ℂ) * v') - (w₀ + (s : ℂ) * v)‖ + ‖(w₀ + (s : ℂ) * v) - (w₀ + (t_k : ℂ) * v)‖ := norm_add_le _ _
          _ < ρ_k / 2 + ρ_k / 2 := add_lt_add hsh hs0
          _ = ρ_k := add_halves ρ_k
      have hψ_cont_seg : ContinuousOn (fun s : ℝ => ψ_k (w₀' + (s : ℂ) * v')) (Icc (grid k) (grid (k + 1))) :=
        fun s hs => ContinuousAt.continuousWithinAt <|
          ContinuousAt.comp (g := ψ_k) (f := fun s : ℝ => w₀' + (s : ℂ) * v')
            (hR_k _ (hseg_in_ρ s hs)).2.2.continuousAt
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hP'_ne_seg : ∀ s ∈ Icc (grid k) (grid (k + 1)), phasePolyDeriv d (ψ_k (w₀' + (s : ℂ) * v')) ≠ 0 :=
        fun s hs h0 => by
          have h1 := ((hasDerivAt_phasePoly (d := d) (by omega) (ψ_k (w₀' + (s : ℂ) * v'))).comp
            (w₀' + (s : ℂ) * v') (hR_k _ (hseg_in_ρ s hs)).2.2.hasDerivAt)
          have h_id : HasDerivAt (fun w => phasePoly d (ψ_k w)) 1 (w₀' + (s : ℂ) * v') :=
            (hasDerivAt_id _).congr_of_eventuallyEq
              (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (hseg_in_ρ s hs)) fun w hw => (hR_k w hw).2.1)
          have heq := h1.unique h_id
          rw [h0, zero_mul] at heq; exact zero_ne_one heq
      have huniq := phasePoly_lift_unique_on_Icc hd hg_le hψ_cont_seg
        (hβc.mono (fun s hs => ⟨le_trans (hgrid_mem k (Nat.le_of_succ_le hkM)).1 hs.1,
          le_trans hs.2 (hgrid_mem (k + 1) hkM).2⟩))
        hβ_init_eq.symm
        (fun s hs => (hR_k _ (hseg_in_ρ s hs)).2.1)
        (fun s hs => hβP s ⟨le_trans (hgrid_mem k (Nat.le_of_succ_le hkM)).1 hs.1,
          le_trans hs.2 (hgrid_mem (k + 1) hkM).2⟩)
        hP'_ne_seg
      have hβ_end : β (grid (k + 1)) = ψ_k (w₀' + (grid (k + 1) : ℂ) * v') :=
        (huniq (grid (k + 1)) ⟨hg_le, le_rfl⟩).symm
      rw [hβ_end, ← hψk_val]
      have hdist_end : dist (w₀' + (grid (k + 1) : ℂ) * v') (w₀ + (grid (k + 1) : ℂ) * v) < r_w := by
        rw [dist_eq_norm]
        exact lt_of_lt_of_le (hshift_bd (grid (k + 1)) (hgrid_mem (k + 1) hkM)) (min_le_right _ _)
      simpa [Metric.mem_ball, dist_eq_norm] using hr_w_prop hdist_end
  -- Finish using `hind_close M le_rfl ε_end hε_end` and `hψ_end_L`!
  obtain ⟨δ₁, hδ₁, hclose_M⟩ := hind_close M le_rfl ε_end hε_end
  have hgridM : grid M = R := by dsimp [grid]; exact mul_div_cancel₀ _ (by exact_mod_cast hM_pos.ne')
  refine ⟨δ₁, ρ_end, ψ_end, hδ₁, hρ_end, hψ_end_sd,
    fun w hw => ⟨(hψ_end_R w hw).2.2, (hψ_end_R w hw).2.1⟩,
    fun w₀' v' y₀' β hw₀' hv' hy₀' hβ0 hβc hβP => ?_⟩
  have hdist := hclose_M w₀' v' y₀' β hw₀' hv' hy₀' hβ0 hβc hβP
  rw [hgridM] at hdist
  have hmem : β R ∈ Metric.ball (α R) ε_end := by rwa [Metric.mem_ball, dist_eq_norm]
  rw [← hβP R (right_mem_Icc.mpr hR)]
  exact (hψ_end_L (β R) hmem).symm

/-!
## Section 3: Global Horizontal Sheet `horizSheet` on the Slit Domain `D_+`
-/

/-- The critical heights `Im σ_ν` of all right-half-plane critical values (`Re σ_ν > 0`). -/
def posReSaddles (d : ℕ) : Finset (Fin (d - 1)) :=
  Finset.univ.filter fun ν => 0 < (saddleValue d 1 ν.val).re

/-- A real height `y` is non-critical if `y ≠ Im σ_ν` for every right-half-plane saddle `ν`. -/
def IsNonCritHeight (d : ℕ) (y : ℝ) : Prop :=
  ∀ ν : Fin (d - 1), 0 < (saddleValue d 1 ν.val).re → y ≠ (saddleValue d 1 ν.val).im

/-- Initial real abscissa `x₀(y) = |y|^d` where `P_+(-y) = |y|^d + i y` (for even `d`, all `y`;
for odd `d`, all `y ≤ 0`). -/
lemma phasePoly_neg_real {d : ℕ} (hd : 3 ≤ d) {y : ℝ} (hy : Even d ∨ y ≤ 0) :
    phasePoly d ((-y : ℝ) : ℂ) = ((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
  unfold phasePoly
  have hpow : ((-y : ℝ) : ℂ) ^ d = ((|y| ^ d : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow]; congr 1
    rcases hy with ⟨k, rfl⟩ | hle
    · rw [← two_mul, pow_mul, pow_mul, neg_sq, sq_abs]
    · rw [abs_of_nonpos hle]
  rw [hpow]; push_cast; ring

/-- Horizontal ray avoiding all critical values on `[|y|^d, R]` whenever `y` is non-critical (or
`R < Re σ_ν` at a critical height `y = Im σ_ν`). -/
lemma horizRay_avoids_saddles {d : ℕ} (hd : 3 ≤ d) {y R : ℝ}
    (havoid_y : ∀ ν : Fin (d - 1), 0 < (saddleValue d 1 ν.val).re →
      y = (saddleValue d 1 ν.val).im → R < (saddleValue d 1 ν.val).re) :
    ∀ r ∈ Icc (0 : ℝ) (R - |y| ^ d), ∀ ν : Fin (d - 1),
      (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I) + (r : ℂ) * 1 ≠ saddleValue d 1 ν.val := by
  intro r hr ν heq
  have him : y = (saddleValue d 1 ν.val).im := by
    have := congrArg Complex.im heq
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, zero_add, add_zero] at this
    exact this
  have hre : |y| ^ d + r = (saddleValue d 1 ν.val).re := by
    have := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at this
    exact this
  have hre_pos : 0 < (saddleValue d 1 ν.val).re := by
    have hne := saddleValue_re_ne_zero d (by omega) 1 (Or.inl rfl) ν.val
    have hnn : 0 ≤ (saddleValue d 1 ν.val).re := by
      rw [← hre]; exact add_nonneg (pow_nonneg (abs_nonneg y) d) hr.1
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hlt := havoid_y ν hre_pos him
  linarith [hr.2]

/-- Canonical horizontal sheet `horizSheet d w`: for `w = x + i y` with `|y|^d ≤ x` and
`(Even d ∨ y ≤ 0)`, equals the unique continuous horizontal ODE lift starting at `Y(|y|^d + i y) = -y`,
defined whenever the horizontal segment `[|y|^d, x] + i y` avoids all right-half-plane critical values. -/
def horizSheet (d : ℕ) (w : ℂ) : ℂ :=
  if h : 3 ≤ d ∧ (Even d ∨ w.im ≤ 0) ∧ |w.im| ^ d ≤ w.re ∧
      (∀ ν : Fin (d - 1), 0 < (saddleValue d 1 ν.val).re →
        w.im = (saddleValue d 1 ν.val).im → w.re < (saddleValue d 1 ν.val).re) then
    (rayLift_exists h.1 (((|w.im| ^ d : ℝ) : ℂ) + (w.im : ℂ) * Complex.I) 1 ((-w.im : ℝ) : ℂ)
      (sub_nonneg.mpr h.2.2.1) (phasePoly_neg_real h.1 h.2.1)
      (horizRay_avoids_saddles h.1 h.2.2.2)).choose (w.re - |w.im| ^ d)
  else 0

/-- Exact characterization of `horizSheet d w` by ANY continuous horizontal lift on `[|y|^d, R]` (`x ≤ R`). -/
theorem horizSheet_eq_of_lift {d : ℕ} (hd : 3 ≤ d) {y R : ℝ}
    (hy : Even d ∨ y ≤ 0) (_hR : |y| ^ d ≤ R)
    (havoid : ∀ ν : Fin (d - 1), 0 < (saddleValue d 1 ν.val).re →
      y = (saddleValue d 1 ν.val).im → R < (saddleValue d 1 ν.val).re)
    {α : ℝ → ℂ} (hα0 : α 0 = ((-y : ℝ) : ℂ))
    (hαP : ∀ r ∈ Icc (0 : ℝ) (R - |y| ^ d), phasePoly d (α r) = ((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I + (r : ℂ))
    (hαc : ContinuousOn α (Icc 0 (R - |y| ^ d)))
    {x : ℝ} (hx : x ∈ Icc (|y| ^ d) R) :
    horizSheet d ((x : ℂ) + (y : ℂ) * Complex.I) = α (x - |y| ^ d) := by
  unfold horizSheet
  split_ifs with hcond
  swap
  · exfalso; apply hcond
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    exact ⟨hd, hy, hx.1, fun ν hre him => lt_of_le_of_lt hx.2 (havoid ν hre him)⟩
  have hw_re : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  have hw_im : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  set ex := rayLift_exists hcond.1 (((|((x : ℂ) + (y : ℂ) * Complex.I).im| ^ d : ℝ) : ℂ) +
      (((x : ℂ) + (y : ℂ) * Complex.I).im : ℂ) * Complex.I) 1
      ((-((x : ℂ) + (y : ℂ) * Complex.I).im : ℝ) : ℂ)
      (sub_nonneg.mpr hcond.2.2.1) (phasePoly_neg_real hcond.1 hcond.2.1)
      (horizRay_avoids_saddles hcond.1 hcond.2.2.2)
  let β := ex.choose
  have hβ := ex.choose_spec
  have hsub : Icc (0 : ℝ) (x - |y| ^ d) ⊆ Icc 0 (R - |y| ^ d) := Icc_subset_Icc_right (by linarith [hx.2])
  have hP'_ne : ∀ r ∈ Icc (0 : ℝ) (x - |y| ^ d), phasePolyDeriv d (α r) ≠ 0 := fun r hr h0 => by
    obtain ⟨ν, hν⟩ := (phasePolyDeriv_eq_zero_iff hd (α r)).mp h0
    have h1 := hαP r (hsub hr)
    rw [hν, phasePoly_saddlePoint (by omega) ν.val] at h1
    exact horizRay_avoids_saddles hd havoid r (hsub hr) ν (by simpa using h1.symm)
  have hβ_cont : ContinuousOn β (Icc 0 (x - |y| ^ d)) := fun r hr => by
    have hr' : r ∈ Icc 0 (((x : ℂ) + (y : ℂ) * Complex.I).re - |((x : ℂ) + (y : ℂ) * Complex.I).im| ^ d) := by
      rwa [hw_re, hw_im]
    exact (hβ.2.2 r hr').continuousWithinAt.mono (by rw [hw_re, hw_im])
  have huniq := phasePoly_lift_unique_on_Icc hd (sub_nonneg.mpr hx.1) (hαc.mono hsub) hβ_cont
    (by dsimp [β]; rw [hα0, hβ.1, hw_im])
    (fun r hr => hαP r (hsub hr))
    (fun r hr => by
      have hr' : r ∈ Icc 0 (((x : ℂ) + (y : ℂ) * Complex.I).re - |((x : ℂ) + (y : ℂ) * Complex.I).im| ^ d) := by
        rwa [hw_re, hw_im]
      simpa [hw_im] using hβ.2.1 r hr')
    hP'_ne
  have hmem : x - |y| ^ d ∈ Icc (0 : ℝ) (x - |y| ^ d) := right_mem_Icc.mpr (sub_nonneg.mpr hx.1)
  change β (((x : ℂ) + (y : ℂ) * Complex.I).re - |((x : ℂ) + (y : ℂ) * Complex.I).im| ^ d) = α (x - |y| ^ d)
  rw [hw_re, hw_im]
  exact (huniq (x - |y| ^ d) hmem).symm

theorem horizSheet_phasePoly {d : ℕ} (hd : 3 ≤ d) {w : ℂ}
    (hy : Even d ∨ w.im ≤ 0) (hx : |w.im| ^ d ≤ w.re)
    (havoid : ∀ ν : Fin (d - 1), 0 < (saddleValue d 1 ν.val).re →
      w.im = (saddleValue d 1 ν.val).im → w.re < (saddleValue d 1 ν.val).re) :
    phasePoly d (horizSheet d w) = w := by
  unfold horizSheet
  split_ifs with hcond
  swap
  · exact (hcond ⟨hd, hy, hx, havoid⟩).elim
  have hspec := (rayLift_exists hcond.1 (((|w.im| ^ d : ℝ) : ℂ) + (w.im : ℂ) * Complex.I) 1 ((-w.im : ℝ) : ℂ)
    (sub_nonneg.mpr hcond.2.2.1) (phasePoly_neg_real hcond.1 hcond.2.1)
    (horizRay_avoids_saddles hcond.1 hcond.2.2.2)).choose_spec.2.1 (w.re - |w.im| ^ d)
    (right_mem_Icc.mpr (sub_nonneg.mpr hx))
  rw [hspec]
  apply Complex.ext <;> simp

theorem horizSheet_left_edge {d : ℕ} (hd : 3 ≤ d) {y : ℝ} (hy : Even d ∨ y ≤ 0) :
    horizSheet d (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I) = ((-y : ℝ) : ℂ) := by
  have havoid : ∀ ν : Fin (d - 1), 0 < (saddleValue d 1 ν.val).re →
      y = (saddleValue d 1 ν.val).im → |y| ^ d < (saddleValue d 1 ν.val).re := fun ν hre him => by
    rw [him]
    have h1 := real_curve_left_of_pos_re_saddles hd hre
    linarith
  have h := horizSheet_eq_of_lift hd hy le_rfl havoid (α := fun _ => ((-y : ℝ) : ℂ)) rfl
    (fun r hr => by
      have hr0 : r = 0 := le_antisymm (by simpa using hr.2) hr.1
      subst hr0; simpa using phasePoly_neg_real hd hy)
    continuousOn_const ⟨le_rfl, le_rfl⟩
  simpa using h

/-- **Holomorphy of `horizSheet d`:** at ANY interior point `w` of `D_+` (`|w.im|^d < w.re`,
`Even d ∨ w.im < 0`) whose horizontal segment avoids all right-half-plane critical values,
`horizSheet d` is holomorphic with `HasStrictDerivAt (horizSheet d) (phasePolyDeriv d (horizSheet d w))⁻¹ w`. -/
theorem horizSheet_hasStrictDerivAt {d : ℕ} (hd : 3 ≤ d) {w : ℂ}
    (hy : Even d ∨ w.im < 0) (hx : |w.im| ^ d < w.re)
    (havoid : ∀ ν : Fin (d - 1), 0 < (saddleValue d 1 ν.val).re →
      w.im = (saddleValue d 1 ν.val).im → w.re < (saddleValue d 1 ν.val).re) :
    HasStrictDerivAt (horizSheet d) (phasePolyDeriv d (horizSheet d w))⁻¹ w := by
  have hy_le : Even d ∨ w.im ≤ 0 := hy.imp id le_of_lt
  let w₀ : ℂ := ((|w.im| ^ d : ℝ) : ℂ) + (w.im : ℂ) * Complex.I
  let R : ℝ := w.re - |w.im| ^ d
  have hR : 0 < R := sub_pos.mpr hx
  obtain ⟨α, hα0, hαP, hαd⟩ := rayLift_exists hd w₀ 1 ((-w.im : ℝ) : ℂ) hR.le
    (phasePoly_neg_real hd hy_le) (horizRay_avoids_saddles hd havoid)
  have hαc : ContinuousOn α (Icc 0 R) := fun r hr => (hαd r hr).continuousWithinAt
  have hα_end : horizSheet d w = α R := by
    have hw_eq : w = ((w.re : ℂ) + (w.im : ℂ) * Complex.I) := (Complex.re_add_im w).symm
    conv_lhs => rw [hw_eq]
    exact horizSheet_eq_of_lift hd hy_le hx.le havoid hα0
      (fun r hr => by simpa [w₀] using hαP r hr) hαc ⟨hx.le, le_rfl⟩
  obtain ⟨δ₁, δ₂, ψ, hδ₁, hδ₂, hψ_sd, _, hψ_match⟩ :=
    rayLift_holomorphic_end hd w₀ 1 ((-w.im : ℝ) : ℂ) hR.le
      (phasePoly_neg_real hd hy_le) (horizRay_avoids_saddles hd havoid) hα0 hαP hαc
  have hw0_add : w₀ + (R : ℂ) * 1 = w := by dsimp [w₀, R]; apply Complex.ext <;> simp
  rw [hw0_add, ← hα_end] at hψ_sd
  -- Show `horizSheet d = ψ` on a small neighborhood of `w`!
  have hev : ∀ᶠ z in 𝓝 w, horizSheet d z = ψ z := by
    -- Choose `η > 0` small enough so for `‖z - w‖ < η`:
    -- 1. `Even d ∨ z.im ≤ 0` and `|z.im|^d < z.re`
    -- 2. `z` avoids all right-half-plane cuts `[Re σ_ν, ∞) + i Im σ_ν`
    -- 3. `‖w₀(z) - w₀‖ < δ₁` and `‖(-z.im) - (-w.im)‖ < δ₁`
    -- 4. `z = (w₀(z) + (z.re - |z.im|^d - R)) + R * 1` -> wait: `R` is fixed, so start the shifted segment at `w₀' := z - R`!
    -- Even better: compare `z = (z - R) + R * 1` against `w = w₀ + R * 1`!
    -- For `z` near `w`, `z - R = (z.re - R) + i z.im` is near `w₀ = |w.im|^d + i w.im`,
    -- and near `w₀`, `P'_+(-w.im) = d (-w.im)^{d-1} - i ≠ 0`, so `localInverse` at `-w.im` connects `|z.im|^d + i z.im` to `z - R`!
    have hP'_init : phasePolyDeriv d ((-w.im : ℝ) : ℂ) ≠ 0 := by
      unfold phasePolyDeriv
      intro h0
      have him := congrArg Complex.im h0
      have hpow_im : (((-w.im : ℝ) : ℂ) ^ (d - 1)).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
      rw [Complex.sub_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
        hpow_im, mul_zero, Complex.I_im, Complex.zero_im] at him
      linarith
    have hsd0 := hasStrictDerivAt_phasePoly (by omega : 1 ≤ d) ((-w.im : ℝ) : ℂ)
    let φ₀ := hsd0.localInverse (phasePoly d) (phasePolyDeriv d ((-w.im : ℝ) : ℂ)) ((-w.im : ℝ) : ℂ) hP'_init
    have hφ₀_cont : ContinuousAt φ₀ w₀ := by
      dsimp [w₀]; rw [← phasePoly_neg_real hd hy_le]
      exact (hsd0.to_localInverse hP'_init).hasDerivAt.continuousAt
    have hφ₀_left := hsd0.eventually_left_inverse hP'_init
    have hφ₀_right := hsd0.eventually_right_inverse hP'_init
    rw [phasePoly_neg_real hd hy_le] at hφ₀_right
    have hP'_init_ev : ∀ᶠ u in 𝓝 ((-w.im : ℝ) : ℂ), phasePolyDeriv d u ≠ 0 :=
      ((continuous_const.mul (continuous_pow (d - 1))).sub continuous_const).continuousAt.eventually_ne hP'_init
    obtain ⟨ε₀, hε₀, hε₀_both⟩ := Metric.eventually_nhds_iff.mp (hφ₀_left.and hP'_init_ev)
    have hε₀_L : ∀ {u : ℂ}, dist u ((-w.im : ℝ) : ℂ) < ε₀ → φ₀ (phasePoly d u) = u := fun h => (hε₀_both h).1
    have hε₀_P' : ∀ {u : ℂ}, dist u ((-w.im : ℝ) : ℂ) < ε₀ → phasePolyDeriv d u ≠ 0 := fun h => (hε₀_both h).2
    have hφ₀_val : φ₀ w₀ = ((-w.im : ℝ) : ℂ) := by
      dsimp [w₀]; rw [← phasePoly_neg_real hd hy_le]; exact hε₀_L (by simpa using hε₀)
    have hφ₀_ball : ∀ᶠ u in 𝓝 w₀, φ₀ u ∈ Metric.ball ((-w.im : ℝ) : ℂ) (min ε₀ δ₁) := by
      rw [← hφ₀_val]; exact hφ₀_cont.eventually (Metric.ball_mem_nhds _ (lt_min hε₀ hδ₁))
    obtain ⟨ρ₀, hρ₀, hρ₀_prop⟩ := Metric.eventually_nhds_iff.mp
      ((hφ₀_ball.and hφ₀_right).and (hφ₀_cont.eventually (Metric.ball_mem_nhds _ (lt_min hε₀ hδ₁))))
    -- Every `z` close to `w` has `z` avoiding all cuts, `|z.im|^d + i z.im ∈ ball w₀ ρ₀`, AND `z - R ∈ ball w₀ (min ρ₀ δ₁)`!
    have hcut_ev : ∀ᶠ z in 𝓝 w,
        (Even d ∨ z.im ≤ 0) ∧ |z.im| ^ d < z.re ∧
        (∀ ν : Fin (d - 1), 0 < (saddleValue d 1 ν.val).re →
          z.im = (saddleValue d 1 ν.val).im → z.re < (saddleValue d 1 ν.val).re) := by
      have h1 : ∀ᶠ z in 𝓝 w, Even d ∨ z.im ≤ 0 := by
        rcases hy with hev_d | hlt0
        · exact Eventually.of_forall fun _ => Or.inl hev_d
        · exact Filter.Eventually.mono ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hlt0)
            fun _ h => Or.inr (le_of_lt h)
      have h2 : ∀ᶠ z in 𝓝 w, |z.im| ^ d < z.re :=
        (isOpen_lt ((continuous_abs.comp Complex.continuous_im).pow d) Complex.continuous_re).mem_nhds hx
      have h3 : ∀ ν : Fin (d - 1), ∀ᶠ z in 𝓝 w,
          0 < (saddleValue d 1 ν.val).re → z.im = (saddleValue d 1 ν.val).im → z.re < (saddleValue d 1 ν.val).re := fun ν => by
        by_cases hre : 0 < (saddleValue d 1 ν.val).re
        · by_cases him : w.im = (saddleValue d 1 ν.val).im
          · exact Filter.Eventually.mono
              ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds (havoid ν hre him))
              fun _ h _ _ => h
          · exact Filter.Eventually.mono
              ((isOpen_ne.preimage Complex.continuous_im).mem_nhds him)
              fun _ h _ hEq => (h hEq).elim
        · exact Eventually.of_forall fun _ h => (hre h).elim
      exact h1.and (h2.and (eventually_all.mpr h3))
    have hcont_left : ContinuousAt (fun z : ℂ => ((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) w :=
      ((Complex.continuous_ofReal.comp ((continuous_abs.comp Complex.continuous_im).pow d)).add
        ((Complex.continuous_ofReal.comp Complex.continuous_im).mul continuous_const)).continuousAt
    have hcont_shift : ContinuousAt (fun z : ℂ => z - (R : ℂ)) w :=
      (continuous_id.sub continuous_const).continuousAt
    have hsub_val : w - (R : ℂ) = w₀ := by
      dsimp [w₀, R]; apply Complex.ext <;>
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, sub_zero, add_zero, zero_add]; ring
    have hev_balls : ∀ᶠ z in 𝓝 w,
        (((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) ∈ Metric.ball w₀ ρ₀ ∧
        (z - (R : ℂ)) ∈ Metric.ball w₀ (min ρ₀ δ₁) ∧
        ((-z.im : ℝ) : ℂ) ∈ Metric.ball ((-w.im : ℝ) : ℂ) ε₀ := by
      have hb1 := hcont_left.eventually (Metric.ball_mem_nhds _ hρ₀)
      have hb2 : ∀ᶠ z in 𝓝 w, (z - (R : ℂ)) ∈ Metric.ball w₀ (min ρ₀ δ₁) := by
        have hmem_s : Metric.ball w₀ (min ρ₀ δ₁) ∈ 𝓝 (w - (R : ℂ)) := by
          rw [hsub_val]; exact Metric.ball_mem_nhds _ (lt_min hρ₀ hδ₁)
        exact hcont_shift.eventually hmem_s
      have hb3 : ∀ᶠ z in 𝓝 w, ((-z.im : ℝ) : ℂ) ∈ Metric.ball ((-w.im : ℝ) : ℂ) ε₀ :=
        ((Complex.continuous_ofReal.comp Complex.continuous_im.neg).continuousAt (x := w)).eventually
          (Metric.ball_mem_nhds _ hε₀)
      exact hb1.and (hb2.and hb3)
    filter_upwards [hcut_ev, hev_balls] with z ⟨hzy, hzx, hzav⟩ ⟨hbL, hbS, hbY⟩
    -- Build horizontal lift `γ` of `z` from `|z.im|^d` to `z.re` (and also covering `z.re - R`)!
    let R_z : ℝ := z.re - |z.im| ^ d
    obtain ⟨γ, hγ0, hγP, hγd⟩ := rayLift_exists hd
      (((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) 1 ((-z.im : ℝ) : ℂ) (sub_nonneg.mpr hzx.le)
      (phasePoly_neg_real hd hzy) (horizRay_avoids_saddles hd hzav)
    have hγc : ContinuousOn γ (Icc 0 R_z) := fun r hr => (hγd r hr).continuousWithinAt
    have hhz_eq : horizSheet d z = γ R_z := by
      have hz_eq : z = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := (Complex.re_add_im z).symm
      conv_lhs => rw [hz_eq]
      exact horizSheet_eq_of_lift hd hzy hzx.le hzav hγ0
        (fun r hr => by simpa using hγP r hr) hγc ⟨hzx.le, le_rfl⟩
    -- Now build the continuous lift `β(r)` along `(z - R) + r` for `r ∈ [0, R]` starting at `φ₀ (z - R)`!
    -- On `s` between `|z.im|^d` and `z.re - R`, the straight segment lies in the convex ball `Metric.ball w₀ ρ₀`,
    -- where `φ₀` is a continuous inverse of `P_+` matching `-z.im` at `|z.im|^d + i z.im`!
    let w₀' : ℂ := z - (R : ℂ)
    let y₀' : ℂ := φ₀ w₀'
    have hw₀'_ball : w₀' ∈ Metric.ball w₀ ρ₀ := Metric.ball_subset_ball (min_le_left _ _) hbS
    have hw₀'_δ₁ : ‖w₀' - w₀‖ < δ₁ := by
      have h := Metric.ball_subset_ball (min_le_right _ _) hbS
      simpa [Metric.mem_ball, dist_eq_norm] using h
    have hy₀'_δ₁ : ‖y₀' - ((-w.im : ℝ) : ℂ)‖ < δ₁ := by
      have h := (hρ₀_prop hw₀'_ball).1.1
      simpa [Metric.mem_ball, dist_eq_norm, y₀'] using Metric.ball_subset_ball (min_le_right _ _) h
    -- Connect `γ` and `β` using `φ₀` on the convex segment inside `ball w₀ ρ₀`:
    by_cases hcase : |z.im| ^ d ≤ z.re - R
    · -- `0 ≤ z.re - R - |z.im|^d ≤ R_z`: set `β(r) := γ(r + (z.re - R - |z.im|^d))`!
      let shift : ℝ := z.re - R - |z.im| ^ d
      have hshift_nn : 0 ≤ shift := sub_nonneg.mpr hcase
      have hshift_eq : shift + R = R_z := by dsimp [shift, R_z]; ring
      let β : ℝ → ℂ := fun r => γ (r + shift)
      -- Check `β 0 = γ shift = y₀'` by uniqueness on `[0, shift]` against `r ↦ φ₀ (|z.im|^d + i z.im + r)`!
      have hseg_in : ∀ r ∈ Icc (0 : ℝ) shift,
          (((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) + (r : ℂ) ∈ Metric.ball w₀ ρ₀ := fun r hr => by
        have hconv := convex_ball w₀ ρ₀
        by_cases hs0 : shift = 0
        · have hr0 : r = 0 := le_antisymm (hs0 ▸ hr.2) hr.1
          subst hr0; simpa using hbL
        · have hs_pos : 0 < shift := lt_of_le_of_ne hshift_nn (Ne.symm hs0)
          have hdiff_w : w₀' - (((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) = (shift : ℂ) := by
            dsimp [w₀', shift]; apply Complex.ext <;>
              simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
                Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
                mul_zero, mul_one, sub_zero, add_zero, zero_add]; ring
          have hlin : (((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) + (r : ℂ) =
              ((1 - r / shift) : ℝ) • (((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) +
              (r / shift : ℝ) • w₀' := by
            rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
            have h1 : (((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) +
                ((r : ℂ) / (shift : ℂ)) * (w₀' - (((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I)) =
                (1 - (r : ℂ) / (shift : ℂ)) * (((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) +
                ((r : ℂ) / (shift : ℂ)) * w₀' := by ring
            rw [← h1, hdiff_w, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs_pos.ne')]
          rw [hlin]
          exact hconv hbL hw₀'_ball (by rw [sub_nonneg]; exact (div_le_one hs_pos).mpr hr.2)
            (div_nonneg hr.1 hs_pos.le) (by ring)
      have hφ_cont_s : ContinuousOn (fun r : ℝ => φ₀ ((((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) + (r : ℂ)))
          (Icc 0 shift) := fun r hr => by
        have hmem := hseg_in r hr
        have hsd_u := hasStrictDerivAt_phasePoly (by omega : 1 ≤ d) (φ₀ ((((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) + (r : ℂ)))
        have hmem_ε : φ₀ ((((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) + (r : ℂ)) ∈ Metric.ball ((-w.im : ℝ) : ℂ) ε₀ :=
          Metric.ball_subset_ball (min_le_left _ _) (hρ₀_prop hmem).1.1
        have hleft_u : ∀ᶠ u in 𝓝 (φ₀ _), φ₀ (phasePoly d u) = u :=
          Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmem_ε) fun u hu => hε₀_L hu
        have hP'_u : phasePolyDeriv d (φ₀ ((((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) + (r : ℂ))) ≠ 0 := by
          intro h0; obtain ⟨ν, hν⟩ := (phasePolyDeriv_eq_zero_iff hd _).mp h0
          have hP_eq : phasePoly d (φ₀ ((((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) + (r : ℂ))) =
              (((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) + (r : ℂ) := (hρ₀_prop hmem).1.2
          rw [hν, phasePoly_saddlePoint (by omega) ν.val] at hP_eq
          exact horizRay_avoids_saddles hd hzav r ⟨hr.1, by linarith [hr.2, hshift_eq, hR]⟩ ν (by simpa using hP_eq.symm)
        have hsd_φ := hsd_u.to_local_left_inverse hP'_u hleft_u
        rw [(hρ₀_prop hmem).1.2] at hsd_φ
        exact ContinuousAt.continuousWithinAt <|
          ContinuousAt.comp (g := φ₀) (f := fun r : ℝ => (((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) + (r : ℂ))
            hsd_φ.hasDerivAt.continuousAt (continuous_const.add Complex.continuous_ofReal).continuousAt
      have hinit_φ : φ₀ ((((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) + (0 : ℝ)) = ((-z.im : ℝ) : ℂ) := by
        rw [Complex.ofReal_zero, add_zero, ← phasePoly_neg_real hd hzy]
        exact hε₀_L hbY
      have hγ_eq_φ := phasePoly_lift_unique_on_Icc hd hshift_nn
        (hγc.mono (Icc_subset_Icc_right (by linarith [hshift_eq, hR]))) hφ_cont_s
        (by rw [hγ0, hinit_φ])
        (fun r hr => by simpa using hγP r ⟨hr.1, by linarith [hr.2, hshift_eq, hR]⟩)
        (fun r hr => (hρ₀_prop (hseg_in r hr)).1.2)
        (fun r hr h0 => by
          obtain ⟨ν, hν⟩ := (phasePolyDeriv_eq_zero_iff hd _).mp h0
          have h1 := hγP r ⟨hr.1, by linarith [hr.2, hshift_eq, hR]⟩
          rw [hν, phasePoly_saddlePoint (by omega) ν.val] at h1
          exact horizRay_avoids_saddles hd hzav r ⟨hr.1, by linarith [hr.2, hshift_eq, hR]⟩ ν h1.symm)
      have hβ0_eq : β 0 = y₀' := by
        dsimp [β, y₀']
        rw [zero_add, hγ_eq_φ shift ⟨hshift_nn, le_rfl⟩]
        congr 1; dsimp [w₀', shift]; apply Complex.ext <;> simp
      have hβ_cont : ContinuousOn β (Icc 0 R) :=
        hγc.comp (continuous_id.add continuous_const).continuousOn fun r hr =>
          ⟨by linarith [hr.1, hshift_nn], by linarith [hr.2, hshift_eq]⟩
      have hβ_P : ∀ r ∈ Icc (0 : ℝ) R, phasePoly d (β r) = w₀' + (r : ℂ) * 1 := fun r hr => by
        dsimp [β]
        rw [hγP (r + shift) ⟨by linarith [hr.1, hshift_nn], by linarith [hr.2, hshift_eq]⟩]
        dsimp [w₀', shift]; apply Complex.ext <;> simp; ring
      have hmatch := hψ_match w₀' 1 y₀' β hw₀'_δ₁ (by simpa using hδ₁) hy₀'_δ₁ hβ0_eq hβ_cont hβ_P
      rw [hhz_eq, ← hshift_eq, add_comm shift R]
      simpa [β, w₀'] using hmatch
    · -- `z.re - R < |z.im|^d`: glue `φ₀` on `[0, |z.im|^d - (z.re - R)]` with `γ` on `[|z.im|^d - (z.re - R), R]`!
      push Not at hcase
      let cut : ℝ := |z.im| ^ d - (z.re - R)
      have hcut_pos : 0 < cut := sub_pos.mpr hcase
      have hcut_lt_R : cut < R := by dsimp [cut]; linarith
      let β : ℝ → ℂ := fun r => if r ≤ cut then φ₀ (w₀' + (r : ℂ)) else γ (r - cut)
      have hseg_in : ∀ r ∈ Icc (0 : ℝ) cut, w₀' + (r : ℂ) ∈ Metric.ball w₀ ρ₀ := fun r hr => by
        have hconv := convex_ball w₀ ρ₀
        have hdiff_w : (((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) - w₀' = (cut : ℂ) := by
          dsimp [w₀', cut]; apply Complex.ext <;>
            simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
              mul_zero, mul_one, sub_zero, add_zero, zero_add]; ring
        have hlin : w₀' + (r : ℂ) = ((1 - r / cut) : ℝ) • w₀' +
            (r / cut : ℝ) • (((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) := by
          rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
          have h1 : w₀' + ((r : ℂ) / (cut : ℂ)) * ((((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) - w₀') =
              (1 - (r : ℂ) / (cut : ℂ)) * w₀' +
              ((r : ℂ) / (cut : ℂ)) * (((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) := by ring
          rw [← h1, hdiff_w, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hcut_pos.ne')]
        rw [hlin]
        exact hconv hw₀'_ball hbL (by rw [sub_nonneg]; exact (div_le_one hcut_pos).mpr hr.2)
          (div_nonneg hr.1 hcut_pos.le) (by ring)
      have hβ_cut : φ₀ (w₀' + (cut : ℂ)) = ((-z.im : ℝ) : ℂ) := by
        have h1 : w₀' + (cut : ℂ) = (((|z.im| ^ d : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) := by
          dsimp [w₀', cut]; apply Complex.ext <;>
            simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
              mul_zero, mul_one, sub_zero, add_zero, zero_add]; ring
        rw [h1, ← phasePoly_neg_real hd hzy]; exact hε₀_L hbY
      have hφ_cont_c : ContinuousOn (fun r : ℝ => φ₀ (w₀' + (r : ℂ))) (Icc 0 cut) := fun r hr => by
        have hmem := hseg_in r hr
        have hmem_ε : φ₀ (w₀' + (r : ℂ)) ∈ Metric.ball ((-w.im : ℝ) : ℂ) ε₀ :=
          Metric.ball_subset_ball (min_le_left _ _) (hρ₀_prop hmem).1.1
        have hsd_u := hasStrictDerivAt_phasePoly (by omega : 1 ≤ d) (φ₀ (w₀' + (r : ℂ)))
        have hleft_u : ∀ᶠ u in 𝓝 (φ₀ (w₀' + (r : ℂ))), φ₀ (phasePoly d u) = u :=
          Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmem_ε) fun u hu => hε₀_L hu
        have hP'_u : phasePolyDeriv d (φ₀ (w₀' + (r : ℂ))) ≠ 0 := hε₀_P' hmem_ε
        have hsd_φ := hsd_u.to_local_left_inverse hP'_u hleft_u
        rw [(hρ₀_prop hmem).1.2] at hsd_φ
        exact ContinuousAt.continuousWithinAt <|
          ContinuousAt.comp (g := φ₀) (f := fun r : ℝ => w₀' + (r : ℂ))
            hsd_φ.hasDerivAt.continuousAt (continuous_const.add Complex.continuous_ofReal).continuousAt
      have hβc : ContinuousOn β (Icc 0 R) := by
        have hunion : Icc (0 : ℝ) R = Icc 0 cut ∪ Icc cut R := (Icc_union_Icc_eq_Icc hcut_pos.le hcut_lt_R.le).symm
        rw [hunion]
        have hL : ContinuousOn β (Icc 0 cut) :=
          hφ_cont_c.congr fun r hr => by dsimp [β]; simp only [hr.2, ↓reduceIte]
        have hR' : ContinuousOn β (Icc cut R) := by
          have hsub_c : ContinuousOn (fun r : ℝ => r - cut) (Icc cut R) :=
            continuousOn_id.sub continuousOn_const
          refine (hγc.comp hsub_c fun r hr =>
            ⟨sub_nonneg.mpr hr.1, by dsimp [cut, R_z]; linarith [hr.2]⟩).congr fun r hr => ?_
          dsimp [β]; split_ifs with h
          · have heq : r = cut := le_antisymm h hr.1
            subst heq; rw [sub_self, hγ0, hβ_cut]
          · rfl
        exact hL.union_of_isClosed hR' isClosed_Icc isClosed_Icc
      have hβP : ∀ r ∈ Icc (0 : ℝ) R, phasePoly d (β r) = w₀' + (r : ℂ) * 1 := fun r hr => by
        dsimp [β]; split_ifs with h
        · have hP : phasePoly d (φ₀ (w₀' + (r : ℂ))) = w₀' + (r : ℂ) := (hρ₀_prop (hseg_in r ⟨hr.1, h⟩)).1.2
          rw [hP, mul_one]
        · push Not at h
          rw [hγP (r - cut) ⟨by linarith, by dsimp [cut, R_z]; linarith [hr.2]⟩]
          dsimp [w₀', cut]; apply Complex.ext <;> simp; ring
      have hmatch := hψ_match w₀' 1 y₀' β hw₀'_δ₁ (by simpa using hδ₁) hy₀'_δ₁ (by dsimp [β, y₀']; simp only [hcut_pos.le, ↓reduceIte]; simp) hβc hβP
      have hβR : β R = γ R_z := by
        dsimp [β]; simp only [not_le.mpr hcut_lt_R, ↓reduceIte]
        congr 1; dsimp [cut, R_z]; ring
      rw [hhz_eq, ← hβR]
      simpa [w₀'] using hmatch
  exact hψ_sd.congr_of_eventuallyEq (Filter.EventuallyEq.symm hev)

/-!
## Section 4: Convex-Sector `K_0` Noshiro–Warschawski Theorem (`ν = 0` Active for ALL `d ≥ 3`)
-/

/-- The compact convex circular sector `K_0 = {z | ‖z‖ ≤ r_0, 0 ≤ arg z ≤ φ_0}` bounded by
`θ = 0`, `θ = φ_0`, and `‖z‖ = r_0`. -/
def sectorK0 (d : ℕ) : Set ℂ :=
  {z : ℂ | ‖z‖ ≤ saddleRadius d ∧ 0 ≤ z.im ∧
    z.im * Real.cos (saddleAngle d 0) ≤ z.re * Real.sin (saddleAngle d 0)}

theorem isCompact_sectorK0 (d : ℕ) : IsCompact (sectorK0 d) := by
  have hsub : sectorK0 d = Metric.closedBall (0 : ℂ) (saddleRadius d) ∩
      ({z : ℂ | 0 ≤ z.im} ∩
        {z : ℂ | z.im * Real.cos (saddleAngle d 0) ≤ z.re * Real.sin (saddleAngle d 0)}) := by
    ext z; simp [sectorK0, Metric.mem_closedBall, dist_zero_right]
  rw [hsub]
  refine (isCompact_closedBall (0 : ℂ) (saddleRadius d)).inter_right ?_
  exact (isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_le (Complex.continuous_im.mul continuous_const) (Complex.continuous_re.mul continuous_const))

theorem convex_sectorK0 (d : ℕ) : Convex ℝ (sectorK0 d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · have h1 := convex_closedBall (0 : ℂ) (saddleRadius d)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hy.1) ha hb hab
    simpa [Metric.mem_closedBall, dist_zero_right] using h1
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    exact add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1)
  · simp only [Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
    nlinarith [hx.2.2, hy.2.2]

theorem saddlePoint_zero_mem_sectorK0 {d : ℕ} (hd : 3 ≤ d) :
    saddlePoint d 1 0 ∈ sectorK0 d := by
  have ⟨hφ0, _, hφ4⟩ := distinguished_saddle_angle_bounds d hd
  have hrad : 0 < saddleRadius d := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < d by omega)) _
  have hsin : 0 ≤ Real.sin (saddleAngle d 0) := (Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])).le
  unfold saddlePoint
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrad.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  · simp only [Int.cast_one, one_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    exact mul_nonneg hrad.le hsin
  · simp only [Int.cast_one, one_mul, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, sub_zero, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
    linarith

/-- Polar characterization of nonzero points of `sectorK0 d`: `0 ≤ arg z ≤ φ_0`. -/
lemma sectorK0_arg_bounds {d : ℕ} (hd : 3 ≤ d) {z : ℂ} (hz : z ∈ sectorK0 d) (hne : z ≠ 0) :
    0 ≤ Complex.arg z ∧ Complex.arg z ≤ saddleAngle d 0 := by
  have ⟨hφ0, _, hφ4⟩ := distinguished_saddle_angle_bounds d hd
  have hsinφ : 0 < Real.sin (saddleAngle d 0) := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hcosφ : 0 < Real.cos (saddleAngle d 0) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hre_nn : 0 ≤ z.re := by
    have : 0 ≤ z.re * Real.sin (saddleAngle d 0) := le_trans (mul_nonneg hz.2.1 hcosφ.le) hz.2.2
    exact nonneg_of_mul_nonneg_left this hsinφ
  have harg_nn : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr hz.2.1
  have harg_le_pi2 : Complex.arg z ≤ Real.pi / 2 := by
    by_contra hgt; push Not at hgt
    have hcos_lt : Real.cos (Complex.arg z) < 0 := by
      rw [← Real.cos_pi_div_two]
      exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨harg_nn, Complex.arg_le_pi z⟩ hgt
    rw [Complex.cos_arg hne] at hcos_lt
    have : 0 ≤ z.re / ‖z‖ := div_nonneg hre_nn (norm_nonneg z)
    linarith
  have hsin_sub : Real.sin (Complex.arg z - saddleAngle d 0) ≤ 0 := by
    rw [Real.sin_sub]
    have hre_eq : z.re = ‖z‖ * Real.cos (Complex.arg z) := by
      rw [Complex.cos_arg hne, mul_div_cancel₀ _ (norm_pos_iff.mpr hne).ne']
    have him_eq : z.im = ‖z‖ * Real.sin (Complex.arg z) := by
      rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_pos_iff.mpr hne).ne']
    have hmul := hz.2.2
    rw [hre_eq, him_eq] at hmul
    have h1 : ‖z‖ * (Real.sin (Complex.arg z) * Real.cos (saddleAngle d 0) -
        Real.cos (Complex.arg z) * Real.sin (saddleAngle d 0)) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right h1 (norm_pos_iff.mpr hne)
  have harg_le : Complex.arg z ≤ saddleAngle d 0 := by
    by_contra hgt; push Not at hgt
    have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt) (by linarith [Real.pi_pos])
    linarith
  exact ⟨harg_nn, harg_le⟩

/-- **Noshiro–Warschawski Positivity on `K_0 \ {y_0}`:** `Re(i * P'_+(z)) > 0` for every `z ∈ K_0 \ {y_0}`. -/
theorem re_I_mul_phasePolyDeriv_pos_on_sectorK0 {d : ℕ} (hd : 3 ≤ d) {z : ℂ}
    (hz : z ∈ sectorK0 d) (hne : z ≠ saddlePoint d 1 0) :
    0 < (Complex.I * phasePolyDeriv d z).re := by
  have hrew : (Complex.I * phasePolyDeriv d z).re = 1 - (d : ℝ) * (z ^ (d - 1)).im := by
    unfold phasePolyDeriv
    simp [Complex.mul_re, Complex.mul_im]
  rw [hrew]
  by_cases hz0 : z = 0
  · subst hz0; rw [zero_pow (by omega : d - 1 ≠ 0)]; simp
  obtain ⟨harg0, harg_le⟩ := sectorK0_arg_bounds hd hz hz0
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hrad : 0 < saddleRadius d := Real.rpow_pos_of_pos hd_pos _
  have hdm1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
  have hpolar : z = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  have him_pow : (z ^ (d - 1)).im = ‖z‖ ^ (d - 1) * Real.sin (((d - 1 : ℕ) : ℝ) * Complex.arg z) := by
    conv_lhs => rw [hpolar]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul,
      show ((d - 1 : ℕ) : ℂ) * ((Complex.arg z : ℂ) * Complex.I) =
        ((((d - 1 : ℕ) : ℝ) * Complex.arg z : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
  rw [him_pow]
  have hangle_eq : ((d - 1 : ℕ) : ℝ) * saddleAngle d 0 = Real.pi / 2 := by
    unfold saddleAngle
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, Nat.cast_zero]
    have hdm1_ne : (d : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    field_simp [hdm1_ne]; ring
  have hrad_pow : (d : ℝ) * (saddleRadius d) ^ (d - 1) = 1 := by
    unfold saddleRadius
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
      show -(1 : ℝ) / ((d : ℝ) - 1) * ((d : ℝ) - 1) = -1 by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        field_simp [(by linarith : (d : ℝ) - 1 ≠ 0)], Real.rpow_neg_one, mul_inv_cancel₀ hd_pos.ne']
  have hsin_le1 : Real.sin (((d - 1 : ℕ) : ℝ) * Complex.arg z) ≤ 1 := Real.sin_le_one _
  have hsin_nn : 0 ≤ Real.sin (((d - 1 : ℕ) : ℝ) * Complex.arg z) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hdm1_pos.le harg0)
      (by linarith [mul_le_mul_of_nonneg_left harg_le hdm1_pos.le, Real.pi_pos])
  -- Since `z ≠ y_0`, either `‖z‖ < r_0` OR `arg z < φ_0`!
  have hstrict : ‖z‖ < saddleRadius d ∨ Complex.arg z < saddleAngle d 0 := by
    by_contra hboth; push Not at hboth
    have hnr : ‖z‖ = saddleRadius d := le_antisymm hz.1 hboth.1
    have har : Complex.arg z = saddleAngle d 0 := le_antisymm harg_le hboth.2
    apply hne
    unfold saddlePoint
    rw [hpolar, hnr, har]; simp [mul_comm Complex.I]
  rcases hstrict with hlt_r | hlt_a
  · have hpow_lt : ‖z‖ ^ (d - 1) < (saddleRadius d) ^ (d - 1) :=
      pow_lt_pow_left₀ hlt_r (norm_nonneg z) (by omega)
    have hprod : (d : ℝ) * (‖z‖ ^ (d - 1) * Real.sin (((d - 1 : ℕ) : ℝ) * Complex.arg z)) < 1 := by
      calc (d : ℝ) * (‖z‖ ^ (d - 1) * Real.sin (((d - 1 : ℕ) : ℝ) * Complex.arg z))
          ≤ (d : ℝ) * (‖z‖ ^ (d - 1) * 1) := by gcongr
        _ = (d : ℝ) * ‖z‖ ^ (d - 1) := by ring
        _ < (d : ℝ) * (saddleRadius d) ^ (d - 1) := mul_lt_mul_of_pos_left hpow_lt hd_pos
        _ = 1 := hrad_pow
    linarith
  · have hsin_lt : Real.sin (((d - 1 : ℕ) : ℝ) * Complex.arg z) < 1 := by
      have hlt_pi2 : ((d - 1 : ℕ) : ℝ) * Complex.arg z < Real.pi / 2 := by
        rw [← hangle_eq]; exact mul_lt_mul_of_pos_left hlt_a hdm1_pos
      have h1 := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, mul_nonneg hdm1_pos.le harg0], hlt_pi2.le⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ hlt_pi2
      rwa [Real.sin_pi_div_two] at h1
    have hpow_le : ‖z‖ ^ (d - 1) ≤ (saddleRadius d) ^ (d - 1) :=
      pow_le_pow_left₀ (norm_nonneg z) hz.1 (d - 1)
    have hprod : (d : ℝ) * (‖z‖ ^ (d - 1) * Real.sin (((d - 1 : ℕ) : ℝ) * Complex.arg z)) < 1 := by
      calc (d : ℝ) * (‖z‖ ^ (d - 1) * Real.sin (((d - 1 : ℕ) : ℝ) * Complex.arg z))
          ≤ (d : ℝ) * ((saddleRadius d) ^ (d - 1) * Real.sin (((d - 1 : ℕ) : ℝ) * Complex.arg z)) := by gcongr
        _ < (d : ℝ) * ((saddleRadius d) ^ (d - 1) * 1) := by gcongr
        _ = (d : ℝ) * (saddleRadius d) ^ (d - 1) := by ring
        _ = 1 := hrad_pow
    linarith

/-- **Noshiro–Warschawski Injectivity:** `P_+` is injective on the compact convex sector `K_0`. -/
theorem phasePoly_injOn_sectorK0 {d : ℕ} (hd : 3 ≤ d) :
    Set.InjOn (phasePoly d) (sectorK0 d) := by
  intro z₁ hz₁ z₂ hz₂ hPeq
  by_contra hne
  let γ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * z₁ + (t : ℂ) * z₂
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ sectorK0 d := fun t ht => by
    have h1 := convex_sectorK0 d hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
    simpa [γ, Complex.real_smul] using h1
  let f : ℝ → ℝ := fun t => (Complex.I * phasePolyDeriv d (γ t)).re
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp (continuous_const.mul
      (((continuous_const.mul (continuous_pow (d - 1))).sub continuous_const).comp
        (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
          (Complex.continuous_ofReal.mul continuous_const))))
  -- For EVERY `t ∈ (0, 1)`, `γ t ≠ y_0` (because `z₁ ≠ z₂` implies `γ` is injective, so `γ t = y_0` at most once ->
  -- even simpler: `γ (1/3) ≠ γ (2/3)` so at least one of them is `≠ y_0`!)
  have hpos_pt : ∃ t₀ ∈ Ioo (0 : ℝ) 1, 0 < f t₀ := by
    by_cases h1 : γ (1 / 3) = saddlePoint d 1 0
    · refine ⟨2 / 3, ⟨by norm_num, by norm_num⟩,
        re_I_mul_phasePolyDeriv_pos_on_sectorK0 hd (hγ_mem _ ⟨by norm_num, by norm_num⟩) ?_⟩
      intro h2
      have hdiff : γ (2 / 3) - γ (1 / 3) = 0 := by rw [h1, h2, sub_self]
      have halg : γ (2 / 3) - γ (1 / 3) = ((1 / 3 : ℝ) : ℂ) * (z₂ - z₁) := by dsimp [γ]; push_cast; ring
      rw [halg] at hdiff
      exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by norm_num))).symm
    · exact ⟨1 / 3, ⟨by norm_num, by norm_num⟩,
        re_I_mul_phasePolyDeriv_pos_on_sectorK0 hd (hγ_mem _ ⟨by norm_num, by norm_num⟩) h1⟩
  have hf_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t := fun t ht => by
    by_cases heq : γ t = saddlePoint d 1 0
    · dsimp [f]; rw [heq, (phasePolyDeriv_eq_zero_iff hd _).mpr ⟨⟨0, by omega⟩, rfl⟩, mul_zero, Complex.zero_re]
    · exact (re_I_mul_phasePolyDeriv_pos_on_sectorK0 hd (hγ_mem t ht) heq).le
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1, f t := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    rcases hpos_pt with ⟨t₀, ht₀, hft₀⟩
    exact (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hf_nn t ⟨ht.1.le, ht.2⟩)
      hf_cont.integrableOn_Ioc).mpr (by
        have hopen : IsOpen (Ioo (0 : ℝ) 1 ∩ {t | 0 < f t}) :=
          isOpen_Ioo.inter (isOpen_lt continuous_const hf_cont)
        have hne_o : (Ioo (0 : ℝ) 1 ∩ {t | 0 < f t}).Nonempty := ⟨t₀, ht₀, hft₀⟩
        have hsub : Ioo (0 : ℝ) 1 ∩ {t | 0 < f t} ⊆ Function.support f ∩ Ioc 0 1 := fun t ht =>
          ⟨ne_of_gt ht.2, ht.1.1, ht.1.2.le⟩
        have hpos_m : 0 < volume (Ioo (0 : ℝ) 1 ∩ {t | 0 < f t}) := hopen.measure_pos volume hne_o
        rw [Measure.restrict_apply' measurableSet_Ioc]
        exact lt_of_lt_of_le hpos_m (measure_mono hsub))
  -- Compute `∫_0^1 f t dt = Re (I * (P(z₂) - P(z₁)) / (z₂ - z₁)) = 0` by FTC!
  have hint_zero : ∫ t in (0 : ℝ)..1, f t = 0 := by
    let F : ℝ → ℝ := fun t => (Complex.I * (phasePoly d (γ t) / (z₂ - z₁))).re
    have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (f t) t := fun t _ => by
      have hγ_d : HasDerivAt γ (z₂ - z₁) t := by
        have h1 : HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ) * z₁) (-z₁) t := by
          simpa using (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).ofReal_comp.mul_const z₁)
        have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * z₂) z₂ t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z₂
        refine (h1.add h2).congr_deriv (by ring)
      have hP_d : HasDerivAt (fun s => phasePoly d (γ s)) (phasePolyDeriv d (γ t) * (z₂ - z₁)) t :=
        (hasDerivAt_phasePoly (by omega) (γ t)).comp t hγ_d
      have hdiv_d : HasDerivAt (fun s => Complex.I * (phasePoly d (γ s) / (z₂ - z₁)))
          (Complex.I * phasePolyDeriv d (γ t)) t := by
        refine ((hP_d.div_const (z₂ - z₁)).const_mul Complex.I).congr_deriv ?_
        rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr (Ne.symm hne))]
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdiv_d
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hf_cont.intervalIntegrable 0 1)]
    dsimp [F, γ]; simp [hPeq]
  linarith

private lemma horizSheet_zero_not_arc {d : ℕ} (hd : 3 ≤ d) {x : ℝ} {z : ℂ}
    (hx : x ∈ Ioo (|(saddleValue d 1 0).im| ^ d) (saddleValue d 1 0).re)
    (hPx : phasePoly d z = (x : ℂ) + ((saddleValue d 1 0).im : ℂ) * Complex.I)
    (hmem : z ∈ sectorK0 d) :
    ‖z‖ < saddleRadius d := by
  let c₀ : ℝ := (saddleValue d 1 0).im
  let r₀ : ℝ := saddleRadius d
  let φ₀ : ℝ := saddleAngle d 0
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hrad_pos : 0 < r₀ := Real.rpow_pos_of_pos hd_pos _
  have ⟨hφ0, _, _⟩ := distinguished_saddle_angle_bounds d hd
  have hne_y0 : z ≠ saddlePoint d 1 0 := fun h0 => by
    rw [h0, phasePoly_saddlePoint (by omega) 0] at hPx
    have hre := congrArg Complex.re hPx; simp at hre; linarith [hx.2]
  refine lt_of_le_of_ne hmem.1 (fun hnr => ?_)
  have hne0 : z ≠ 0 := norm_pos_iff.mp (hnr.symm ▸ hrad_pos)
  obtain ⟨harg0, harg_le⟩ := sectorK0_arg_bounds hd hmem hne0
  have harg_lt : Complex.arg z < φ₀ := by
    refine lt_of_le_of_ne harg_le (fun ha => hne_y0 ?_)
    have hpol := (Complex.norm_mul_exp_arg_mul_I z).symm
    rw [hpol, hnr, ha]; unfold saddlePoint; simp [φ₀, mul_comm Complex.I]
  let h_arc : ℝ → ℝ := fun θ => r₀ ^ d * Real.sin ((d : ℝ) * θ) - r₀ * Real.cos θ
  have h_arc_val : ∀ θ : ℝ, (phasePoly d ((r₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im = h_arc θ := fun θ => by
    unfold phasePoly
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul,
      show (d : ℂ) * ((θ : ℂ) * Complex.I) = (((d : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp only [h_arc, Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  have hrad_pow : (d : ℝ) * r₀ ^ d = r₀ := by
    have h1 : r₀ ^ (d - 1) = (d : ℝ)⁻¹ := by
      dsimp [r₀]; unfold saddleRadius
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
        show -(1 : ℝ) / ((d : ℝ) - 1) * ((d : ℝ) - 1) = -1 by field_simp [(by linarith : (d : ℝ) - 1 ≠ 0)],
        Real.rpow_neg_one]
    have hr0_pow : r₀ ^ d = r₀ ^ (d - 1) * r₀ := by
      rw [← pow_succ r₀ (d - 1), Nat.sub_add_cancel (by omega)]
    rw [hr0_pow, h1, ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
  have hdm1_φ : ((d : ℝ) - 1) * φ₀ = Real.pi / 2 := by
    dsimp [φ₀]; unfold saddleAngle; rw [Nat.cast_zero]; field_simp [(by linarith : (d : ℝ) - 1 ≠ 0)]; ring
  have h_mono : StrictMonoOn h_arc (Icc 0 φ₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 φ₀)
      (((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).sub
        (continuous_const.mul Real.continuous_cos)).continuousOn) fun θ hθ => ?_
    rw [interior_Icc] at hθ
    have hd_h : HasDerivAt h_arc (r₀ * (Real.cos ((d : ℝ) * θ) + Real.sin θ)) θ := by
      have h1 : HasDerivAt (fun s => r₀ ^ d * Real.sin ((d : ℝ) * s))
          (r₀ ^ d * (Real.cos ((d : ℝ) * θ) * (d : ℝ))) θ :=
        (((Real.hasDerivAt_sin ((d : ℝ) * θ)).comp θ
          ((hasDerivAt_id θ).const_mul (d : ℝ))).const_mul (r₀ ^ d)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => r₀ * Real.cos s) (r₀ * -Real.sin θ) θ :=
        (Real.hasDerivAt_cos θ).const_mul r₀
      refine (h1.sub h2).congr_deriv ?_
      have : r₀ ^ d * (Real.cos ((d : ℝ) * θ) * (d : ℝ)) - r₀ * -Real.sin θ =
          ((d : ℝ) * r₀ ^ d) * Real.cos ((d : ℝ) * θ) + r₀ * Real.sin θ := by ring
      rw [this, hrad_pow]; ring
    rw [hd_h.deriv]
    refine mul_pos hrad_pos ?_
    have hsum_prod : Real.cos ((d : ℝ) * θ) + Real.sin θ =
        2 * Real.sin ((Real.pi / 2 - ((d : ℝ) - 1) * θ) / 2) *
            Real.cos ((Real.pi / 2 - ((d : ℝ) + 1) * θ) / 2) := by
      rw [← Real.sin_pi_div_two_sub ((d : ℝ) * θ)]
      have htrig : ∀ A B : ℝ, Real.sin A + Real.sin B =
          2 * Real.sin ((A + B) / 2) * Real.cos ((A - B) / 2) := fun A B => by
        have hA : Real.sin A = Real.sin ((A + B) / 2 + (A - B) / 2) := by congr 1; ring
        have hB : Real.sin B = Real.sin ((A + B) / 2 - (A - B) / 2) := by congr 1; ring
        rw [hA, hB, Real.sin_add, Real.sin_sub]
        ring
      rw [htrig]
      have ha1 : (Real.pi / 2 - (d : ℝ) * θ + θ) / 2 = (Real.pi / 2 - ((d : ℝ) - 1) * θ) / 2 := by ring
      have ha2 : (Real.pi / 2 - (d : ℝ) * θ - θ) / 2 = (Real.pi / 2 - ((d : ℝ) + 1) * θ) / 2 := by ring
      rw [ha1, ha2]
    rw [hsum_prod]
    have h1_pos : 0 < (Real.pi / 2 - ((d : ℝ) - 1) * θ) / 2 := by
      have : ((d : ℝ) - 1) * θ < ((d : ℝ) - 1) * φ₀ := mul_lt_mul_of_pos_left hθ.2 (by linarith)
      linarith
    have h1_lt : (Real.pi / 2 - ((d : ℝ) - 1) * θ) / 2 < Real.pi := by
      have : 0 < ((d : ℝ) - 1) * θ := mul_pos (by linarith) hθ.1
      linarith [Real.pi_pos]
    have h2_gt : -(Real.pi / 2) < (Real.pi / 2 - ((d : ℝ) + 1) * θ) / 2 := by
      have hdp1 : ((d : ℝ) + 1) * φ₀ ≤ Real.pi := by
        have hfac : ((d : ℝ) + 1) * φ₀ = (((d : ℝ) + 1) / ((d : ℝ) - 1)) * (Real.pi / 2) := by
          rw [← hdm1_φ]; field_simp [(by linarith : (d : ℝ) - 1 ≠ 0)]
        rw [hfac]
        have hle2 : ((d : ℝ) + 1) / ((d : ℝ) - 1) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        nlinarith [Real.pi_pos]
      have hlt : ((d : ℝ) + 1) * θ < ((d : ℝ) + 1) * φ₀ := mul_lt_mul_of_pos_left hθ.2 (by linarith)
      linarith [Real.pi_pos]
    have h2_lt : (Real.pi / 2 - ((d : ℝ) + 1) * θ) / 2 < Real.pi / 2 := by
      have : 0 < ((d : ℝ) + 1) * θ := mul_pos (by linarith) hθ.1
      linarith [Real.pi_pos]
    exact mul_pos (mul_pos zero_lt_two (Real.sin_pos_of_pos_of_lt_pi h1_pos h1_lt))
      (Real.cos_pos_of_mem_Ioo ⟨h2_gt, h2_lt⟩)
  have hlt_c0 : h_arc (Complex.arg z) < h_arc φ₀ := h_mono ⟨harg0, harg_lt.le⟩ ⟨hφ0.le, le_rfl⟩ harg_lt
  have h_at_x : h_arc (Complex.arg z) = c₀ := by
    have hr₀_eq : r₀ = ‖z‖ := hnr.symm
    rw [← h_arc_val, hr₀_eq, Complex.norm_mul_exp_arg_mul_I, hPx]; simp [c₀]
  have h_at_φ : h_arc φ₀ = c₀ := by
    rw [← h_arc_val]
    have hy0_eq : (r₀ : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I) = saddlePoint d 1 0 := by
      unfold saddlePoint; simp [r₀, φ₀, mul_comm Complex.I]
    rw [hy0_eq, phasePoly_saddlePoint (by omega) 0]
  linarith

private lemma horizSheet_zero_not_bdy {d : ℕ} (hd : 3 ≤ d) {x : ℝ} {z : ℂ}
    (hx : x ∈ Ioo (|(saddleValue d 1 0).im| ^ d) (saddleValue d 1 0).re)
    (hPx : phasePoly d z = (x : ℂ) + ((saddleValue d 1 0).im : ℂ) * Complex.I)
    (hmem : z ∈ sectorK0 d) :
    ‖z‖ < saddleRadius d ∧ 0 < z.im ∧
      z.im * Real.cos (saddleAngle d 0) < z.re * Real.sin (saddleAngle d 0) := by
  let c₀ : ℝ := (saddleValue d 1 0).im
  let r₀ : ℝ := saddleRadius d
  let φ₀ : ℝ := saddleAngle d 0
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hrad_pos : 0 < r₀ := Real.rpow_pos_of_pos hd_pos _
  have ⟨hφ0, _, hφ4⟩ := distinguished_saddle_angle_bounds d hd
  have hcosφ : 0 < Real.cos φ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have ⟨_, _, hc0_neg, _, _⟩ := distinguished_saddle_pos_re_and_distinct_signs d hd
  have hne_y0 : z ≠ saddlePoint d 1 0 := fun h0 => by
    rw [h0, phasePoly_saddlePoint (by omega) 0] at hPx
    have hre := congrArg Complex.re hPx; simp at hre; linarith [hx.2]
  have him_pos : 0 < z.im := by
    refine lt_of_le_of_ne hmem.2.1 (fun h0 => ?_)
    have hz_real : z = (z.re : ℂ) := by apply Complex.ext <;> simp [← h0]
    rw [hz_real, phasePoly] at hPx
    have him_eq := congrArg Complex.im hPx
    have hre_eq := congrArg Complex.re hPx
    rw [← Complex.ofReal_pow] at him_eq hre_eq
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, one_mul, zero_add, zero_sub, Complex.add_im, Complex.sub_re,
      Complex.mul_re, sub_zero, Complex.add_re, add_zero] at him_eq hre_eq
    have hre_val : z.re = -c₀ := by dsimp [c₀]; linarith
    rw [hre_val, ← abs_of_nonpos hc0_neg.le] at hre_eq
    linarith [hx.1]
  have hray_lt : z.im * Real.cos φ₀ < z.re * Real.sin φ₀ := by
    refine lt_of_le_of_ne hmem.2.2 (fun hEq => ?_)
    have hne0 : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at him_pos; linarith
    obtain ⟨harg0, harg_le⟩ := sectorK0_arg_bounds hd hmem hne0
    have harg_eq : Complex.arg z = φ₀ := by
      have hre_eq : z.re = ‖z‖ * Real.cos (Complex.arg z) := by
        rw [Complex.cos_arg hne0, mul_div_cancel₀ _ (norm_pos_iff.mpr hne0).ne']
      have him_eq : z.im = ‖z‖ * Real.sin (Complex.arg z) := by
        rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_pos_iff.mpr hne0).ne']
      rw [hre_eq, him_eq] at hEq
      have hsin0 : Real.sin (Complex.arg z - φ₀) = 0 := by
        rw [Real.sin_sub]
        have h1 : ‖z‖ * (Real.sin (Complex.arg z) * Real.cos φ₀ -
            Real.cos (Complex.arg z) * Real.sin φ₀) = 0 := by linarith
        exact (mul_eq_zero.mp h1).resolve_left (norm_pos_iff.mpr hne0).ne'
      by_contra hne_a
      have hlt_a : Complex.arg z < φ₀ := lt_of_le_of_ne harg_le hne_a
      have hneg := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt_a) (by linarith [Real.pi_pos])
      rw [← neg_sub, Real.sin_neg] at hsin0
      linarith
    have hnorm_lt : ‖z‖ < r₀ := by
      refine lt_of_le_of_ne hmem.1 (fun hnr => hne_y0 ?_)
      have hpol := (Complex.norm_mul_exp_arg_mul_I z).symm
      rw [hpol, hnr, harg_eq]; unfold saddlePoint; simp [r₀, φ₀, mul_comm Complex.I]
    have hpol : z = (‖z‖ : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I) := by
      rw [← harg_eq]; exact (Complex.norm_mul_exp_arg_mul_I z).symm
    have hed : Complex.exp ((φ₀ : ℂ) * Complex.I) ^ d = Complex.I * Complex.exp ((φ₀ : ℂ) * Complex.I) := by
      rw [show d = (d - 1) + 1 by omega, pow_succ, ← Complex.exp_nat_mul]
      have harg_dm1 : ((d - 1 : ℕ) : ℝ) * φ₀ = Real.pi / 2 := by
        dsimp [φ₀]; unfold saddleAngle
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, Nat.cast_zero]
        have : (d : ℝ) - 1 ≠ 0 := by
          have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        field_simp [this]; ring
      rw [show ((d - 1 : ℕ) : ℂ) * ((φ₀ : ℂ) * Complex.I) = (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by
        rw [← harg_dm1]; push_cast; ring, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
    have hIm_ray : (phasePoly d z).im = -(‖z‖ - ‖z‖ ^ d) * Real.cos φ₀ := by
      conv_lhs => rw [hpol]
      unfold phasePoly
      rw [mul_pow, ← Complex.ofReal_pow, hed]
      have hfac : ((‖z‖ ^ d : ℝ) : ℂ) * (Complex.I * Complex.exp ((φ₀ : ℂ) * Complex.I)) -
          Complex.I * ((‖z‖ : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I)) =
          (-(((‖z‖ - ‖z‖ ^ d : ℝ) : ℂ)) * Complex.I) * Complex.exp ((φ₀ : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hfac]
      simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
    have hinc : ‖z‖ - ‖z‖ ^ d < r₀ - r₀ ^ d := by
      have hsm : StrictMonoOn (fun r : ℝ => r - r ^ d) (Icc 0 r₀) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 r₀)
          (continuous_id.sub (continuous_pow d)).continuousOn fun r hr => by
            rw [interior_Icc] at hr
            have hd_r : HasDerivAt (fun s : ℝ => s - s ^ d) (1 - (d : ℝ) * r ^ (d - 1)) r :=
              (hasDerivAt_id r).sub (hasDerivAt_pow d r)
            rw [hd_r.deriv]
            have hrad_pow : (d : ℝ) * r₀ ^ (d - 1) = 1 := by
              dsimp [r₀]; unfold saddleRadius
              rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
                show -(1 : ℝ) / ((d : ℝ) - 1) * ((d : ℝ) - 1) = -1 by
                  have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                  field_simp [(by linarith : (d : ℝ) - 1 ≠ 0)], Real.rpow_neg_one, mul_inv_cancel₀ hd_pos.ne']
            have hlt_pow : r ^ (d - 1) < r₀ ^ (d - 1) := pow_lt_pow_left₀ hr.2 hr.1.le (by omega)
            nlinarith
      exact hsm ⟨norm_nonneg _, hnorm_lt.le⟩ ⟨hrad_pos.le, le_rfl⟩ hnorm_lt
    have hr0_val : r₀ - r₀ ^ d = (1 - 1 / (d : ℝ)) * r₀ := by
      have hrad_pow : r₀ ^ (d - 1) = (d : ℝ)⁻¹ := by
        dsimp [r₀]; unfold saddleRadius
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
          show -(1 : ℝ) / ((d : ℝ) - 1) * ((d : ℝ) - 1) = -1 by
            have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            field_simp [(by linarith : (d : ℝ) - 1 ≠ 0)], Real.rpow_neg_one]
      have hr0_pow : r₀ ^ d = r₀ ^ (d - 1) * r₀ := by
        rw [← pow_succ r₀ (d - 1), Nat.sub_add_cancel (by omega)]
      rw [hr0_pow, hrad_pow, one_div]; ring
    have hc0_eq : c₀ = -((1 - 1 / (d : ℝ)) * r₀) * Real.cos φ₀ := by
      dsimp [c₀, r₀, φ₀]; rw [saddleValue_im_eq d 1 (Or.inl rfl) 0]; simp; ring
    have him_x : (phasePoly d z).im = c₀ := by rw [hPx]; simp [c₀]
    rw [hIm_ray, hc0_eq, ← hr0_val] at him_x
    nlinarith
  exact ⟨horizSheet_zero_not_arc hd hx hPx hmem, him_pos, hray_lt⟩

private lemma hasDerivWithinAt_shift_sub {α : ℝ → ℂ} {a R x : ℝ} {f' : ℂ}
    (hα : HasDerivWithinAt α f' (Icc 0 (R - a)) (x - a)) :
    HasDerivWithinAt (fun t : ℝ => α (t - a)) f' (Icc a R) x := by
  have hsub : HasDerivWithinAt (fun t : ℝ => t - a) (1 : ℝ) (Icc a R) x :=
    ((hasDerivAt_id' x).sub_const a).hasDerivWithinAt
  have hmaps : Set.MapsTo (fun t : ℝ => t - a) (Icc a R) (Icc 0 (R - a)) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
  have h1 := (hα.hasFDerivWithinAt.comp x hsub.hasFDerivWithinAt hmaps).hasDerivWithinAt
  simpa [Function.comp_def] using h1

private lemma horizSheet_zero_hasDerivWithinAt {d : ℕ} (hd : 3 ≤ d) :
    ∀ x ∈ Ico (|(saddleValue d 1 0).im| ^ d) (saddleValue d 1 0).re,
      HasDerivWithinAt (fun t : ℝ => horizSheet d ((t : ℂ) + ((saddleValue d 1 0).im : ℂ) * Complex.I))
        (phasePolyDeriv d (horizSheet d ((x : ℂ) + ((saddleValue d 1 0).im : ℂ) * Complex.I)))⁻¹
        (Ico (|(saddleValue d 1 0).im| ^ d) (saddleValue d 1 0).re) x := by
  let c₀ : ℝ := (saddleValue d 1 0).im
  let σ₀_re : ℝ := (saddleValue d 1 0).re
  have ⟨_, _, hc0_neg, _, _⟩ := distinguished_saddle_pos_re_and_distinct_signs d hd
  have havoid_c0 : ∀ R < σ₀_re, ∀ ν : Fin (d - 1), 0 < (saddleValue d 1 ν.val).re →
      c₀ = (saddleValue d 1 ν.val).im → R < (saddleValue d 1 ν.val).re := fun R hR ν _ him => by
    have him' : (saddleValue d 1 (⟨0, by omega⟩ : Fin (d - 1)).val).im = (saddleValue d 1 ν.val).im := him
    have hν0 : (⟨0, by omega⟩ : Fin (d - 1)) = ν := saddleValue_im_inj hd him'
    rw [← hν0]; exact hR
  let γ : ℝ → ℂ := fun t => horizSheet d ((t : ℂ) + (c₀ : ℂ) * Complex.I)
  intro x hx
  let R := (x + σ₀_re) / 2
  have hR_lt : R < σ₀_re := by dsimp [R]; linarith [hx.2]
  have hx_lt_R : x < R := by dsimp [R]; linarith [hx.2]
  obtain ⟨α, hα0, hαP, hαd⟩ := rayLift_exists hd (((|c₀| ^ d : ℝ) : ℂ) + (c₀ : ℂ) * Complex.I) 1
    ((-c₀ : ℝ) : ℂ) (by linarith [hx.1, hx_lt_R]) (phasePoly_neg_real hd (Or.inr hc0_neg.le))
    (horizRay_avoids_saddles hd (havoid_c0 R hR_lt))
  have hαc : ContinuousOn α (Icc 0 (R - |c₀| ^ d)) := fun r hr => (hαd r hr).continuousWithinAt
  have heq_on : Set.EqOn γ (fun t => α (t - |c₀| ^ d)) (Icc (|c₀| ^ d) R) := fun t ht =>
    horizSheet_eq_of_lift hd (Or.inr hc0_neg.le) (by linarith [hx.1, hx_lt_R]) (havoid_c0 R hR_lt)
      hα0 (fun r hr => by simpa using hαP r hr) hαc ht
  have hd_α : HasDerivWithinAt (fun t => α (t - |c₀| ^ d)) (phasePolyDeriv d (α (x - |c₀| ^ d)))⁻¹
      (Icc (|c₀| ^ d) R) x := by
    have h1 := hasDerivWithinAt_shift_sub (a := |c₀| ^ d) (R := R) (x := x)
      (hαd (x - |c₀| ^ d) ⟨sub_nonneg.mpr hx.1, by linarith⟩)
    simpa [one_div] using h1
  have hd_γ : HasDerivWithinAt γ (phasePolyDeriv d (γ x))⁻¹ (Icc (|c₀| ^ d) R) x := by
    rw [heq_on ⟨hx.1, hx_lt_R.le⟩]
    exact hd_α.congr heq_on (heq_on ⟨hx.1, hx_lt_R.le⟩)
  exact hd_γ.mono_of_mem_nhdsWithin (Filter.mem_of_superset
    (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hx_lt_R)) self_mem_nhdsWithin)
    fun t ht => ⟨ht.2.1, ht.1.le⟩)

/-- **Winning Saddle Activity (`ν = 0`):** Along the critical height `c₀ = Im σ₀ < 0`,
`horizSheet d (x + i c₀)` stays inside `sectorK0 d` for all `x ∈ [(-c₀)^d, Re σ₀)` and converges
head-on to `saddlePoint d 1 0` as `x → (Re σ₀)⁻`. -/
theorem horizSheet_zero_tendsto_saddlePoint {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun x : ℝ => horizSheet d ((x : ℂ) + ((saddleValue d 1 0).im : ℂ) * Complex.I))
      (𝓝[<] (saddleValue d 1 0).re) (𝓝 (saddlePoint d 1 0)) := by
  let c₀ : ℝ := (saddleValue d 1 0).im
  let σ₀_re : ℝ := (saddleValue d 1 0).re
  let r₀ : ℝ := saddleRadius d
  let φ₀ : ℝ := saddleAngle d 0
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hrad_pos : 0 < r₀ := Real.rpow_pos_of_pos hd_pos _
  have ⟨hφ0, _, hφ4⟩ := distinguished_saddle_angle_bounds d hd
  have hsinφ : 0 < Real.sin φ₀ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have ⟨hσ0_re, _, hc0_neg, _, _⟩ := distinguished_saddle_pos_re_and_distinct_signs d hd
  have hx0_lt : |c₀| ^ d < σ₀_re := by
    have h1 := real_curve_left_of_pos_re_saddles hd (ν := ⟨0, by omega⟩) hσ0_re
    dsimp [c₀, σ₀_re]; linarith
  have hc0_abs_lt_r0 : -c₀ < r₀ := by
    dsimp [c₀, r₀]
    rw [saddleValue_im_eq d 1 (Or.inl rfl) 0]
    simp only [Int.cast_one, neg_mul, one_mul, neg_neg]
    have h1md : 1 - 1 / (d : ℝ) < 1 := by linarith [div_pos zero_lt_one hd_pos]
    have h1md_nn : 0 ≤ 1 - 1 / (d : ℝ) := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      rw [sub_nonneg, div_le_one hd_pos]; linarith
    have hcos_le : Real.cos (saddleAngle d 0) ≤ 1 := Real.cos_le_one _
    calc (1 - 1 / (d : ℝ)) * saddleRadius d * Real.cos (saddleAngle d 0)
        ≤ (1 - 1 / (d : ℝ)) * saddleRadius d * 1 := mul_le_mul_of_nonneg_left hcos_le (mul_nonneg h1md_nn hrad_pos.le)
      _ = (1 - 1 / (d : ℝ)) * saddleRadius d := mul_one _
      _ < 1 * saddleRadius d := mul_lt_mul_of_pos_right h1md hrad_pos
      _ = saddleRadius d := one_mul _
  have havoid_c0 : ∀ R < σ₀_re, ∀ ν : Fin (d - 1), 0 < (saddleValue d 1 ν.val).re →
      c₀ = (saddleValue d 1 ν.val).im → R < (saddleValue d 1 ν.val).re := fun R hR ν _ him => by
    have him' : (saddleValue d 1 (⟨0, by omega⟩ : Fin (d - 1)).val).im = (saddleValue d 1 ν.val).im := him
    have hν0 : (⟨0, by omega⟩ : Fin (d - 1)) = ν := saddleValue_im_inj hd him'
    rw [← hν0]; exact hR
  let γ : ℝ → ℂ := fun x => horizSheet d ((x : ℂ) + (c₀ : ℂ) * Complex.I)
  have hγ_P : ∀ x ∈ Ico (|c₀| ^ d) σ₀_re, phasePoly d (γ x) = (x : ℂ) + (c₀ : ℂ) * Complex.I := fun x hx =>
    horizSheet_phasePoly hd (Or.inr (by simpa [c₀] using hc0_neg.le)) (by simpa using hx.1)
      (by simpa using havoid_c0 x hx.2)
  have hγ_deriv : ∀ x ∈ Ico (|c₀| ^ d) σ₀_re,
      HasDerivWithinAt γ (phasePolyDeriv d (γ x))⁻¹ (Ico (|c₀| ^ d) σ₀_re) x :=
    horizSheet_zero_hasDerivWithinAt hd
  have hγ_cont : ContinuousOn γ (Ico (|c₀| ^ d) σ₀_re) := fun x hx => (hγ_deriv x hx).continuousWithinAt
  have hγ_init : γ (|c₀| ^ d) = ((-c₀ : ℝ) : ℂ) := horizSheet_left_edge hd (Or.inr hc0_neg.le)
  have hγ_init_deriv_im : 0 < ((phasePolyDeriv d (γ (|c₀| ^ d)))⁻¹).im := by
    rw [hγ_init]; unfold phasePolyDeriv
    set a : ℝ := (d : ℝ) * (-c₀) ^ (d - 1)
    have heq : (d : ℂ) * ((-c₀ : ℝ) : ℂ) ^ (d - 1) - Complex.I = (a : ℂ) - Complex.I := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    rw [heq, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, Complex.I_im, zero_sub, neg_neg]
    exact div_pos one_pos (Complex.normSq_pos.mpr fun h0 => by
      have := congrArg Complex.im h0; simp at this)
  have hinit_in : ∃ x₁ ∈ Ioo (|c₀| ^ d) σ₀_re, γ x₁ ∈ sectorK0 d := by
    have hd0 := hγ_deriv (|c₀| ^ d) ⟨le_rfl, hx0_lt⟩
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd0
    have hnh_im : ∀ᶠ x in 𝓝[>] (|c₀| ^ d), 0 < (γ x).im := by
      have h1 : Tendsto (fun x => (slope γ (|c₀| ^ d) x).im) (𝓝[>] (|c₀| ^ d))
          (𝓝 ((phasePolyDeriv d (γ (|c₀| ^ d)))⁻¹).im) :=
        Complex.continuous_im.continuousAt.tendsto.comp
          (hslope.mono_left (by
            rw [nhdsWithin_le_iff]
            exact Filter.mem_of_superset (Ioo_mem_nhdsGT hx0_lt) fun x hx =>
              ⟨⟨hx.1.le, hx.2⟩, ne_of_gt hx.1⟩))
      filter_upwards [h1.eventually (Ioi_mem_nhds hγ_init_deriv_im), self_mem_nhdsWithin] with x hpos hxgt
      have hdx : 0 < x - |c₀| ^ d := sub_pos.mpr hxgt
      have hsl : (slope γ (|c₀| ^ d) x).im = (γ x).im / (x - |c₀| ^ d) := by
        rw [slope_def_module, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.sub_im, hγ_init, Complex.ofReal_im, sub_zero, inv_mul_eq_div]
      rw [hsl, div_pos_iff_of_pos_right hdx] at hpos
      exact hpos
    have hcont0 : Tendsto γ (𝓝[>] (|c₀| ^ d)) (𝓝 ((-c₀ : ℝ) : ℂ)) := by
      rw [← hγ_init]
      exact (hγ_cont (|c₀| ^ d) ⟨le_rfl, hx0_lt⟩).tendsto.mono_left (by
        rw [nhdsWithin_le_iff]
        exact Filter.mem_of_superset (Ioo_mem_nhdsGT hx0_lt) fun x hx => ⟨hx.1.le, hx.2⟩)
    have hnh_norm : ∀ᶠ x in 𝓝[>] (|c₀| ^ d), ‖γ x‖ < r₀ :=
      (continuous_norm.continuousAt.tendsto.comp hcont0).eventually
        (Iio_mem_nhds (by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonpos hc0_neg.le]; exact hc0_abs_lt_r0))
    have hnh_ray : ∀ᶠ x in 𝓝[>] (|c₀| ^ d), (γ x).im * Real.cos φ₀ < (γ x).re * Real.sin φ₀ := by
      have hlim_ray : Tendsto (fun x => (γ x).im * Real.cos φ₀ - (γ x).re * Real.sin φ₀)
          (𝓝[>] (|c₀| ^ d)) (𝓝 (-((-c₀) * Real.sin φ₀))) := by
        have hre := Complex.continuous_re.continuousAt.tendsto.comp hcont0
        have him := Complex.continuous_im.continuousAt.tendsto.comp hcont0
        simpa using (him.mul_const (Real.cos φ₀)).sub (hre.mul_const (Real.sin φ₀))
      have hneg_val : -((-c₀) * Real.sin φ₀) < 0 := by nlinarith [neg_pos.mpr hc0_neg]
      exact (hlim_ray.eventually (Iio_mem_nhds hneg_val)).mono fun x hx => by linarith
    have : (𝓝[>] (|c₀| ^ d)).NeBot := nhdsGT_neBot _
    have hioo : ∀ᶠ x in 𝓝[>] (|c₀| ^ d), x ∈ Ioo (|c₀| ^ d) σ₀_re := Ioo_mem_nhdsGT hx0_lt
    obtain ⟨x₁, hx1_ioo, hx1_im, hx1_norm, hx1_ray⟩ :=
      (Filter.Eventually.and hioo (Filter.Eventually.and hnh_im (Filter.Eventually.and hnh_norm hnh_ray))).exists
    exact ⟨x₁, hx1_ioo, hx1_norm.le, hx1_im.le, hx1_ray.le⟩
  have hγ_in_K0 : ∀ x ∈ Ioo (|c₀| ^ d) σ₀_re, γ x ∈ sectorK0 d := by
    let E : Set (Ioo (|c₀| ^ d) σ₀_re) := {x | γ x.val ∈ sectorK0 d}
    have hγ_sub_cont : Continuous (fun x : Ioo (|c₀| ^ d) σ₀_re => γ x.val) :=
      (hγ_cont.mono Ioo_subset_Ico_self).domRestrict
    have hE_closed : IsClosed E := (isCompact_sectorK0 d).isClosed.preimage hγ_sub_cont
    have hE_open : IsOpen E := by
      rw [isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨h1, h2, h3⟩ := horizSheet_zero_not_bdy hd x.property (hγ_P x.val ⟨x.property.1.le, x.property.2⟩) hx
      have hU_open : IsOpen {z : ℂ | ‖z‖ < r₀ ∧ 0 < z.im ∧ z.im * Real.cos φ₀ < z.re * Real.sin φ₀} := by
        have hU1 : IsOpen {z : ℂ | ‖z‖ < r₀} := isOpen_lt continuous_norm continuous_const
        have hU2 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
        have hU3 : IsOpen {z : ℂ | z.im * Real.cos φ₀ < z.re * Real.sin φ₀} :=
          isOpen_lt (Complex.continuous_im.mul continuous_const) (Complex.continuous_re.mul continuous_const)
        exact hU1.inter (hU2.inter hU3)
      have hnh := hγ_sub_cont.continuousAt.preimage_mem_nhds (hU_open.mem_nhds ⟨h1, h2, h3⟩)
      exact Filter.mem_of_superset hnh fun t ht => ⟨ht.1.le, ht.2.1.le, ht.2.2.le⟩
    have : ConnectedSpace (Ioo (|c₀| ^ d) σ₀_re) :=
      isConnected_iff_connectedSpace.mp ⟨⟨(|c₀| ^ d + σ₀_re) / 2, by linarith, by linarith⟩, isPreconnected_Ioo⟩
    rcases hinit_in with ⟨x₁, hx₁, hmem₁⟩
    have hE_univ : E = Set.univ := IsClopen.eq_univ ⟨hE_closed, hE_open⟩ ⟨⟨x₁, hx₁⟩, hmem₁⟩
    intro x hx
    have : (⟨x, hx⟩ : Ioo (|c₀| ^ d) σ₀_re) ∈ E := by rw [hE_univ]; trivial
    exact this
  -- **Step 3: Compactness of `K_0` + `phasePoly_injOn_sectorK0` forces `γ x → y₀` as `x → σ₀_re⁻`!**
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot
  have hfreq : ∃ᶠ x in 𝓝[<] σ₀_re, ε ≤ dist (γ x) (saddlePoint d 1 0) :=
    Filter.Frequently.mono (Filter.not_eventually.mp hnot) fun x hx => not_lt.mp hx
  have hfreq_K0 : ∃ᶠ x in 𝓝[<] σ₀_re, γ x ∈ sectorK0 d ∩ (Metric.ball (saddlePoint d 1 0) ε)ᶜ := by
    have hev_in : ∀ᶠ x in 𝓝[<] σ₀_re, γ x ∈ sectorK0 d :=
      Filter.Eventually.mono (Ioo_mem_nhdsLT hx0_lt) fun x hx => hγ_in_K0 x hx
    exact (hfreq.and_eventually hev_in).mono fun x ⟨hge, hmem⟩ =>
      ⟨hmem, fun hb => not_lt_of_ge hge (Metric.mem_ball.mp hb)⟩
  have hK_comp : IsCompact (sectorK0 d ∩ (Metric.ball (saddlePoint d 1 0) ε)ᶜ) :=
    (isCompact_sectorK0 d).inter_right Metric.isOpen_ball.isClosed_compl
  obtain ⟨z_lim, hz_lim_mem, hclust⟩ := hK_comp.exists_mapClusterPt_of_frequently hfreq_K0
  -- Since `P_+(γ x) = x + i c₀ → σ₀ = P_+(y₀)`, continuity of `P_+` gives `P_+(z_lim) = P_+(y₀)`!
  have hP_cont : Continuous (phasePoly d) := (continuous_pow d).sub (continuous_const.mul continuous_id)
  have hP_tend : Tendsto (fun x : ℝ => phasePoly d (γ x)) (𝓝[<] σ₀_re) (𝓝 (saddleValue d 1 0)) := by
    have h1 : Tendsto (fun x : ℝ => (x : ℂ) + (c₀ : ℂ) * Complex.I) (𝓝[<] σ₀_re)
        (𝓝 ((σ₀_re : ℂ) + (c₀ : ℂ) * Complex.I)) :=
      ((Complex.continuous_ofReal.add continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hσ_eq : (σ₀_re : ℂ) + (c₀ : ℂ) * Complex.I = saddleValue d 1 0 := Complex.re_add_im _
    rw [hσ_eq] at h1
    exact h1.congr' (Filter.Eventually.mono (Ioo_mem_nhdsLT hx0_lt) fun x hx => (hγ_P x ⟨hx.1.le, hx.2⟩).symm)
  obtain ⟨seq, hseq_z, hseq_f⟩ := hclust.exists_seq_tendsto
  have hP_eq : phasePoly d z_lim = saddleValue d 1 0 :=
    tendsto_nhds_unique (hP_cont.continuousAt.tendsto.comp hseq_z) (hP_tend.comp hseq_f)
  have hz_eq : z_lim = saddlePoint d 1 0 :=
    phasePoly_injOn_sectorK0 hd hz_lim_mem.1 (saddlePoint_zero_mem_sectorK0 hd)
      (hP_eq.trans (phasePoly_saddlePoint (by omega) 0).symm)
  exact hz_lim_mem.2 (hz_eq ▸ Metric.mem_ball_self hε)

end ChowlaChowla

