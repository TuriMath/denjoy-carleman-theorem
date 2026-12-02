import Mathlib

/-!
# Carleman's inequality (finite form), for #4 (Lemma 2 of #1)

`∑_{n=1}^N (a_1 ⋯ a_n)^{1/n} ≤ e ∑_{n=1}^N a_n` for positive `a_n`.
-/

open Finset

namespace TuriMath.DenjoyCarleman.Lemmas

lemma carleman_prod_c (n : ℕ) :
    ∏ k ∈ Icc 1 n, (((k : ℝ) + 1) ^ k / (k : ℝ) ^ (k - 1)) = ((n : ℝ) + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega), ih]
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp

lemma carleman_c_le {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1) ^ k / (k : ℝ) ^ (k - 1) ≤ Real.exp 1 * k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp (1 / (k : ℝ)) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (k : ℝ))]) k
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h2 : ((k : ℝ) + 1) ^ k / (k : ℝ) ^ (k - 1) = k * (1 + 1 / (k : ℝ)) ^ k := by
    have : (k : ℝ) ^ k = (k : ℝ) ^ (k - 1) * k := by
      rw [← pow_succ]; congr 1; omega
    rw [one_add_div hk0.ne', div_pow, mul_div_assoc', eq_div_iff (by positivity), this]
    field_simp
  rw [h2, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 hk0.le

/-- One-step AM–GM estimate. -/
lemma carleman_step (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) {n : ℕ} (hn : 1 ≤ n) :
    (∏ k ∈ Icc 1 n, a k) ^ ((n : ℝ)⁻¹) ≤
      (1 / ((n : ℝ) * (n + 1))) *
        ∑ k ∈ Icc 1 n, (((k : ℝ) + 1) ^ k / (k : ℝ) ^ (k - 1)) * a k := by
  set c : ℕ → ℝ := fun k => ((k : ℝ) + 1) ^ k / (k : ℝ) ^ (k - 1) with hc
  have hcpos : ∀ k ∈ Icc 1 n, 0 < c k := fun k hk => by
    have : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.1 hk).1
    simp only [hc]; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hprod : ∏ k ∈ Icc 1 n, (c k * a k) = ((n : ℝ) + 1) ^ n * ∏ k ∈ Icc 1 n, a k := by
    rw [prod_mul_distrib, hc, carleman_prod_c]
  have hz : ∀ k ∈ Icc 1 n, 0 ≤ c k * a k := fun k hk => (mul_pos (hcpos k hk) (ha k)).le
  have hgm : ∏ k ∈ Icc 1 n, (c k * a k) ^ ((n : ℝ)⁻¹) ≤
      ∑ k ∈ Icc 1 n, (n : ℝ)⁻¹ * (c k * a k) := by
    refine Real.geom_mean_le_arith_mean_weighted (Icc 1 n) (fun _ => (n : ℝ)⁻¹) _
      (fun _ _ => by positivity) ?_ hz
    simp [Nat.card_Icc]; field_simp
  have hpr : ∏ k ∈ Icc 1 n, (c k * a k) ^ ((n : ℝ)⁻¹) = (∏ k ∈ Icc 1 n, (c k * a k)) ^ ((n : ℝ)⁻¹) :=
    Real.finsetProd_rpow _ _ hz _
  have hA : (∏ k ∈ Icc 1 n, a k) ^ ((n : ℝ)⁻¹) * ((n : ℝ) + 1) =
      ∏ k ∈ Icc 1 n, (c k * a k) ^ ((n : ℝ)⁻¹) := by
    rw [hpr, hprod, Real.mul_rpow (by positivity) (prod_nonneg fun k _ => (ha k).le),
      Real.pow_rpow_inv_natCast (by positivity) (by omega)]
    ring
  have hsum : ∑ k ∈ Icc 1 n, (n : ℝ)⁻¹ * (c k * a k) = (n : ℝ)⁻¹ * ∑ k ∈ Icc 1 n, c k * a k := by
    rw [mul_sum]
  have h3 : (∏ k ∈ Icc 1 n, a k) ^ ((n : ℝ)⁻¹) * ((n : ℝ) + 1) ≤
      (n : ℝ)⁻¹ * ∑ k ∈ Icc 1 n, c k * a k := by rw [hA, ← hsum]; exact hgm
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc (∏ k ∈ Icc 1 n, a k) ^ ((n : ℝ)⁻¹)
      = ((∏ k ∈ Icc 1 n, a k) ^ ((n : ℝ)⁻¹) * ((n : ℝ) + 1)) / ((n : ℝ) + 1) := by field_simp
    _ ≤ ((n : ℝ)⁻¹ * ∑ k ∈ Icc 1 n, c k * a k) / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right h3 hn1.le
    _ = _ := by field_simp; simp only [hc, div_mul_eq_mul_div]

/-- Telescoping identity for the double sum. -/
lemma carleman_swap (z : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 / ((n : ℝ) * (n + 1))) * ∑ k ∈ Icc 1 n, z k =
      ∑ k ∈ Icc 1 N, z k * (1 / (k : ℝ) - 1 / ((N : ℝ) + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega) (fun k => z k * (1 / (k : ℝ) - 1 / (((N + 1 : ℕ) : ℝ) + 1))), sum_Icc_succ_top (by omega) z]
    have h1 : ∑ k ∈ Icc 1 N, z k * (1 / (k : ℝ) - 1 / ((N : ℝ) + 1)) +
        (1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1))) *
          (∑ k ∈ Icc 1 N, z k + z (N + 1)) =
        ∑ k ∈ Icc 1 N, z k * (1 / (k : ℝ) - 1 / (((N + 1 : ℕ) : ℝ) + 1)) +
          z (N + 1) * (1 / ((N + 1 : ℕ) : ℝ) - 1 / (((N + 1 : ℕ) : ℝ) + 1)) := by
      have e1 : ∀ k ∈ Icc 1 N, z k * (1 / (k : ℝ) - 1 / (((N + 1 : ℕ) : ℝ) + 1)) =
          z k * (1 / (k : ℝ) - 1 / ((N : ℝ) + 1)) + z k * (1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1))) := by
        intro k _
        push_cast
        have : (N : ℝ) + 1 ≠ 0 := by positivity
        have : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [sum_congr rfl e1, sum_add_distrib, ← sum_mul]
      push_cast
      have : (N : ℝ) + 1 ≠ 0 := by positivity
      have : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp; ring
    exact h1

/-- **Carleman's inequality** (finite form). -/
theorem carleman_finite (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (∏ k ∈ Icc 1 n, a k) ^ ((n : ℝ)⁻¹) ≤ Real.exp 1 * ∑ k ∈ Icc 1 N, a k := by
  set c : ℕ → ℝ := fun k => ((k : ℝ) + 1) ^ k / (k : ℝ) ^ (k - 1) with hc
  have step : ∀ n ∈ Icc 1 N, (∏ k ∈ Icc 1 n, a k) ^ ((n : ℝ)⁻¹) ≤
      (1 / ((n : ℝ) * (n + 1))) * ∑ k ∈ Icc 1 n, c k * a k :=
    fun n hn => carleman_step a ha (mem_Icc.1 hn).1
  refine (sum_le_sum step).trans ?_
  rw [carleman_swap (fun k => c k * a k) N]
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have h1 : c k * a k * (1 / (k : ℝ) - 1 / ((N : ℝ) + 1)) ≤ c k * a k * (1 / k) := by
    have : 0 ≤ c k * a k := (mul_pos (by simp only [hc]; positivity) (ha k)).le
    exact mul_le_mul_of_nonneg_left (by have : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
                                        linarith) this
  refine h1.trans ?_
  have h2 := carleman_c_le hk1
  calc c k * a k * (1 / (k : ℝ)) = (c k / k) * a k := by ring
    _ ≤ Real.exp 1 * a k := by
        refine mul_le_mul_of_nonneg_right ?_ (ha k).le
        rw [div_le_iff₀ hk0]; exact h2

end TuriMath.DenjoyCarleman.Lemmas
