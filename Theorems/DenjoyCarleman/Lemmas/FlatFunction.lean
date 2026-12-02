import Mathlib
import Theorems.DenjoyCarleman.A

/-!
# Lemma 4 (for #1): a flat function lies in `C^M([a,b])` and is not identically zero

Interface with Lemma 3 (#5).  Lemma 3 must supply, from `∑ 1/L_j < ∞`, a smooth `φ` that vanishes on
`(-∞, 0)`, is nonzero somewhere in `[0, c]`, and satisfies `|φ⁽ᵏ⁾| ≤ C · Bᵏ · ℓ_kᵏ` where `ℓ_k = L_k`
(real-valued, `0 ≤ ℓ_k ≤ k · M_k^{1/k}` for `k ≥ 1`).  Here we turn that into membership of `C^M([a,b])`
(using `k^k ≤ eᵏ k!`), rescale to `[a,b]`, and conclude `¬ QuasiAnalytic M a b`.
-/

open Set
open scoped ContDiff

namespace TuriMath.DenjoyCarleman.Lemmas

/-- Iterated derivative of an affine rescaling `x ↦ φ (s * (x - a))`. -/
lemma iteratedDeriv_rescale (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (s a : ℝ) (k : ℕ) :
    iteratedDeriv k (fun x => φ (s * (x - a))) = fun x => s ^ k * iteratedDeriv k φ (s * (x - a)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd : Differentiable ℝ (iteratedDeriv k φ) :=
      (hφ.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k)))
    rw [iteratedDeriv_succ, ih]
    funext x
    have h1 : HasDerivAt (fun x : ℝ => s * (x - a)) s x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul s
    have h2 := (hd (s * (x - a))).hasDerivAt.comp x h1
    have h3 : HasDerivAt (fun x => s ^ k * iteratedDeriv k φ (s * (x - a))) (s ^ k * (deriv (iteratedDeriv k φ) (s * (x - a)) * s)) x :=
      h2.const_mul _
    rw [h3.deriv, iteratedDeriv_succ]
    ring

/-- `k^k ≤ eᵏ · k!`. -/
lemma pow_self_le (k : ℕ) : (k : ℝ) ^ k ≤ Real.exp 1 ^ k * k.factorial := by
  have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  rw [div_le_iff₀ (by positivity)] at h
  rwa [← Real.exp_nat_mul, mul_one]

/-- Main statement of Lemma 4. -/
theorem not_quasiAnalytic_of_flat (M : ℕ → ℝ) (hM : ∀ k, 0 < M k) (a b : ℝ) (hab : a < b)
    (ℓ : ℕ → ℝ) (hℓ0 : ∀ k, 0 ≤ ℓ k) (hℓ : ∀ k, 1 ≤ k → ℓ k ≤ k * M k ^ ((1 : ℝ) / k))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (hc : 0 < c)
    (hzero : ∀ x, x < 0 → φ x = 0) (hne : ∃ x ∈ Icc (0 : ℝ) c, φ x ≠ 0)
    (C B : ℝ) (hB : 0 ≤ B) (hbd : ∀ k x, |iteratedDeriv k φ x| ≤ C * B ^ k * ℓ k ^ k) :
    ¬ A.QuasiAnalytic M a b := by
  intro hQA
  set s : ℝ := c / (b - a) with hs
  have hba : 0 < b - a := sub_pos.2 hab
  have hspos : 0 < s := div_pos hc hba
  set g : ℝ → ℝ := fun x => φ (s * (x - a)) with hg
  have hgsm : ContDiff ℝ ∞ g := by
    have : ContDiff ℝ ∞ (fun x : ℝ => s * (x - a)) := by fun_prop
    exact hφ.comp this
  have hC : 0 ≤ C := by
    have := hbd 0 0
    simp at this
    exact (abs_nonneg _).trans this
  have hder : ∀ k, ∀ x ∈ Icc a b,
      iteratedDerivWithin k g (Icc a b) x = s ^ k * iteratedDeriv k φ (s * (x - a)) := by
    intro k x hx
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) (hgsm.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) hx,
      hg, iteratedDeriv_rescale φ hφ s a k]
  -- derivatives of `φ` vanish at `0`
  have hflat : ∀ k, iteratedDeriv k φ 0 = 0 := by
    intro k
    have hcl : IsClosed {x : ℝ | iteratedDeriv k φ x = 0} :=
      isClosed_eq (hφ.continuous_iteratedDeriv k (WithTop.coe_le_coe.2 le_top)) continuous_const
    have hsub : Iio (0 : ℝ) ⊆ {x : ℝ | iteratedDeriv k φ x = 0} := by
      intro x hx
      have : φ =ᶠ[nhds x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds (show x < 0 from hx)) fun y hy => hzero y hy
      have h2 := (this.iteratedDeriv k).self_of_nhds
      show iteratedDeriv k φ x = 0
      rw [h2]
      simp
    have := hcl.closure_subset_iff.2 hsub
    rw [closure_Iio] at this
    exact this (mem_Iic.2 le_rfl)
  set A0 : ℝ := max (max C (s * B * Real.exp 1)) (C / M 0) with hA0
  have hA1 : C ≤ A0 := (le_max_left _ _).trans (le_max_left _ _)
  have hA2 : s * B * Real.exp 1 ≤ A0 := (le_max_right _ _).trans (le_max_left _ _)
  have hA3 : C / M 0 ≤ A0 := le_max_right _ _
  have hDnn : 0 ≤ s * B * Real.exp 1 := by positivity
  have hmem : A.InClass M a b g := by
    refine ⟨hgsm.contDiffOn, A0, fun k x hx => ?_⟩
    rw [hder k x hx, abs_mul, abs_of_pos (pow_pos hspos k)]
    have h1 := hbd k (s * (x - a))
    have h1' : s ^ k * |iteratedDeriv k φ (s * (x - a))| ≤ s ^ k * (C * B ^ k * ℓ k ^ k) :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg hspos.le k)
    refine h1'.trans ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero, mul_one, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
      calc C = C / M 0 * M 0 := by field_simp [(hM 0).ne']
        _ ≤ A0 * M 0 := mul_le_mul_of_nonneg_right hA3 (hM 0).le
    · have hl : ℓ k ^ k ≤ (k : ℝ) ^ k * M k := by
        have h2 := pow_le_pow_left₀ (hℓ0 k) (hℓ k hk) k
        refine h2.trans (le_of_eq ?_)
        rw [mul_pow, ← Real.rpow_natCast (M k ^ ((1 : ℝ) / k)), ← Real.rpow_mul (hM k).le]
        have : (1 : ℝ) / k * k = 1 := by
          field_simp [(Nat.cast_pos.2 hk).ne']
        rw [this, Real.rpow_one]
      have hk2 : (k : ℝ) ^ k * M k ≤ Real.exp 1 ^ k * k.factorial * M k :=
        mul_le_mul_of_nonneg_right (pow_self_le k) (hM k).le
      have hBk : 0 ≤ s ^ k * (C * B ^ k) := by positivity
      calc s ^ k * (C * B ^ k * ℓ k ^ k)
          = (s ^ k * (C * B ^ k)) * ℓ k ^ k := by ring
        _ ≤ (s ^ k * (C * B ^ k)) * (Real.exp 1 ^ k * k.factorial * M k) :=
            mul_le_mul_of_nonneg_left (hl.trans hk2) hBk
        _ = C * (s * B * Real.exp 1) ^ k * k.factorial * M k := by ring
        _ ≤ A0 * A0 ^ k * k.factorial * M k := by
            have := hM k
            gcongr
        _ = A0 ^ (k + 1) * k.factorial * M k := by ring
  have hz := hQA g hmem a ⟨le_rfl, hab.le⟩ (fun k => by
    rw [hder k a ⟨le_rfl, hab.le⟩]
    simp [hflat k])
  obtain ⟨x₁, ⟨hx0, hxc⟩, hx1⟩ := hne
  apply hx1
  have hy : a + x₁ / s ∈ Icc a b := by
    refine ⟨by have : 0 ≤ x₁ / s := div_nonneg hx0 hspos.le; linarith, ?_⟩
    have : x₁ / s ≤ c / s := div_le_div_of_nonneg_right hxc hspos.le
    have h2 : c / s = b - a := by rw [hs]; field_simp
    linarith
  have := hz _ hy
  simpa [hg, mul_div_cancel₀ _ hspos.ne', mul_comm, hspos.ne'] using this

end TuriMath.DenjoyCarleman.Lemmas
