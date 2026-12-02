import Mathlib
import Theorems.DenjoyCarleman.Lemmas.Growth
import Theorems.DenjoyCarleman.Lemmas.Sequence
import Theorems.DenjoyCarleman.Lemmas.Hull
import Theorems.DenjoyCarleman.Lemmas.Carleman

/-!
# Core of Lemma 2 (for #1, issue #4)

Bang-type argument on a derivative tower flat at the left endpoint.
-/

open Set Finset Filter Topology

namespace TuriMath.DenjoyCarleman.Lemmas

lemma sum_Icc_eq_sum_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Icc 1 N, f k = ∑ i ∈ range N, f (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- Geometric means of a positive nonincreasing sequence are nonincreasing. -/
lemma geomMean_succ_le (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (hmono : Antitone a) {k : ℕ} (hk : 1 ≤ k) :
    (∏ i ∈ Icc 1 (k + 1), a i) ^ (((k + 1 : ℕ) : ℝ)⁻¹) ≤ (∏ i ∈ Icc 1 k, a i) ^ ((k : ℝ)⁻¹) := by
  set P := ∏ i ∈ Icc 1 k, a i with hP
  have hPpos : 0 < P := prod_pos fun i _ => ha i
  have hprod : ∏ i ∈ Icc 1 (k + 1), a i = P * a (k + 1) := by
    rw [prod_Icc_succ_top (by omega)]
  have hak : a (k + 1) ^ k ≤ P := by
    have : ∏ i ∈ Icc 1 k, a (k + 1) ≤ ∏ i ∈ Icc 1 k, a i :=
      by
        gcongr with i hi
        · exact fun _ _ => (ha _).le
        · exact hmono (by have := (mem_Icc.1 hi).2; omega)
    simpa using this
  have hpow : ∀ (x : ℝ) (n : ℕ), 0 < x → n ≠ 0 → (x ^ ((n : ℝ)⁻¹)) ^ n = x := by
    intro x n hx hn
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp [inv_mul_cancel₀ this]
  rw [hprod]
  have hQ1 : 0 < (P * a (k + 1)) ^ (((k + 1 : ℕ) : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (mul_pos hPpos (ha _)) _
  have hQ2 : 0 < P ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos hPpos _
  rw [← pow_le_pow_iff_left₀ hQ1.le hQ2.le (show k * (k + 1) ≠ 0 by positivity)]
  have e1 : ((P * a (k + 1)) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) ^ (k * (k + 1)) =
      (P * a (k + 1)) ^ k := by
    rw [mul_comm k (k + 1), pow_mul, hpow _ (k + 1) (mul_pos hPpos (ha _)) (by omega)]
  have e2 : (P ^ ((k : ℝ)⁻¹)) ^ (k * (k + 1)) = P ^ (k + 1) := by
    rw [pow_mul, hpow _ k hPpos (by omega)]
  rw [e1, e2, mul_pow, pow_succ]
  exact mul_le_mul_of_nonneg_left hak (pow_nonneg hPpos.le _)

lemma geomMean_anti (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (hmono : Antitone a) {j k : ℕ} (hj : 1 ≤ j)
    (hjk : j ≤ k) :
    (∏ i ∈ Icc 1 k, a i) ^ ((k : ℝ)⁻¹) ≤ (∏ i ∈ Icc 1 j, a i) ^ ((j : ℝ)⁻¹) := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih => exact (geomMean_succ_le a ha hmono (hj.trans hjk)).trans ih

/-- **Core theorem.** On a derivative tower flat at the left endpoint with bounds `b`, either
`g 0` vanishes identically, or `b_k^{1/k}` has a positive tail-minorant `u` with `∑ 1/u < ∞`. -/
theorem core_main {α β : ℝ} (g : ℕ → ℝ → ℝ)
    (hd : ∀ k, ∀ t ∈ Icc α β, HasDerivWithinAt (g k) (g (k + 1) t) (Icc α β) t)
    (hflat : ∀ k, g k α = 0) (b : ℕ → ℝ) (hb : ∀ k, 0 < b k)
    (hbd : ∀ k, ∀ t ∈ Icc α β, |g k t| ≤ b k)
    (hsup : ∀ T : ℝ, ∃ N : ℕ, ∀ k ≥ N, T * k ≤ Real.log (b k)) :
    (∀ t ∈ Icc α β, g 0 t = 0) ∨
      ∃ u : ℕ → ℝ, (∀ j, 0 < u j) ∧ (∀ j k, 1 ≤ j → j ≤ k → u j ≤ b k ^ ((k : ℝ)⁻¹)) ∧
        Summable (fun j : ℕ => (u (j + 1))⁻¹) := by
  by_cases h : ∀ t ∈ Icc α β, g 0 t = 0
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨c, hc, hgc⟩ := h
  obtain ⟨ρ, K, hρpos, hρmono, hwle, hKmono, hKge, hKb, hKρ⟩ := hull_exists b hb hsup
  have hS := seq_summable g hd hflat hc hgc b hb hbd ρ K hρpos hρmono hKmono hKge hKb hKρ
  set a : ℕ → ℝ := fun k => (ρ k)⁻¹ with ha_def
  have ha : ∀ i, 0 < a i := fun i => inv_pos.2 (hρpos i)
  have hanti : Antitone a := fun i j hij => inv_anti₀ (hρpos i) (hρmono hij)
  set Q : ℕ → ℝ := fun j => (∏ i ∈ Icc 1 j, a i) ^ ((j : ℝ)⁻¹) with hQ
  have hQpos : ∀ j, 0 < Q j := fun j =>
    Real.rpow_pos_of_pos (prod_pos fun i _ => ha i) _
  have hQsum : Summable (fun j : ℕ => Q (j + 1)) := by
    refine summable_of_sum_range_le (c := Real.exp 1 * ∑' i : ℕ, a (i + 1)) (fun j => (hQpos _).le) (fun N => ?_)
    have h1 : ∑ j ∈ range N, Q (j + 1) = ∑ n ∈ Icc 1 N, Q n :=
      (sum_Icc_eq_sum_range Q N).symm
    rw [h1]
    refine (carleman_finite a ha N).trans ?_
    rw [sum_Icc_eq_sum_range a N]
    exact mul_le_mul_of_nonneg_left
      (hS.sum_le_tsum (s := range N) (fun i _ => (ha _).le)) (Real.exp_pos 1).le
  set m0 : ℝ := min 1 (b 0) with hm0
  have hm0pos : 0 < m0 := lt_min one_pos (hb 0)
  refine ⟨fun j => m0 * (Q j)⁻¹, fun j => mul_pos hm0pos (inv_pos.2 (hQpos j)), ?_, ?_⟩
  · intro j k hj hjk
    have hk1 : 1 ≤ k := hj.trans hjk
    have hkinv : 0 ≤ (k : ℝ)⁻¹ := by positivity
    have hprodρ : ∏ i ∈ Icc 1 k, ρ i = (∏ i ∈ Icc 1 k, a i)⁻¹ := by
      simp only [ha_def, prod_inv_distrib, inv_inv]
    have h1 : (b 0 * ∏ i ∈ Icc 1 k, ρ i) ^ ((k : ℝ)⁻¹) ≤ b k ^ ((k : ℝ)⁻¹) :=
      Real.rpow_le_rpow (mul_nonneg (hb 0).le (prod_nonneg fun i _ => (hρpos i).le)) (hwle k) hkinv
    refine le_trans ?_ h1
    rw [Real.mul_rpow (hb 0).le (prod_nonneg fun i _ => (hρpos i).le), hprodρ,
      Real.inv_rpow (prod_nonneg fun i _ => (ha i).le)]
    have h2 : m0 ≤ b 0 ^ ((k : ℝ)⁻¹) := by
      by_cases hb1 : 1 ≤ b 0
      · exact (min_le_left _ _).trans (Real.one_le_rpow hb1 hkinv)
      · push Not at hb1
        refine (min_le_right _ _).trans ?_
        have hk1' : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk1)
        have := Real.rpow_le_rpow_of_exponent_ge (hb 0) hb1.le hk1'
        simpa using this
    have h3 : (Q j)⁻¹ ≤ (Q k)⁻¹ :=
      inv_anti₀ (hQpos k) (geomMean_anti a ha hanti hj hjk)
    exact mul_le_mul h2 h3 (inv_pos.2 (hQpos j)).le (Real.rpow_nonneg (hb 0).le _)
  · have := hQsum.mul_left m0⁻¹
    refine this.congr (fun j => ?_)
    simp [mul_inv, mul_comm]

end TuriMath.DenjoyCarleman.Lemmas
