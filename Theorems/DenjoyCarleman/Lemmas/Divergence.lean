import Mathlib
import Theorems.DenjoyCarleman.A
import Theorems.DenjoyCarleman.Lemmas.Core

/-!
# Lemma 2 (for #1, issue #4): divergence implies quasi-analytic

`∑' j, (L M (j+1))⁻¹ = ⊤ → QuasiAnalytic M a b`, for positive `M` and `a < b`.
-/

open Set Finset Filter Topology
open scoped ContDiff ENNReal

namespace TuriMath.DenjoyCarleman.Lemmas

open TuriMath.DenjoyCarleman.A

/-- If `b_k^{1/k}` does not tend to infinity (`b_k < λ^k` infinitely often), a flat tower vanishes. -/
theorem core_trivial {α β : ℝ} (g : ℕ → ℝ → ℝ)
    (hd : ∀ k, ∀ t ∈ Icc α β, HasDerivWithinAt (g k) (g (k + 1) t) (Icc α β) t)
    (hflat : ∀ k, g k α = 0) (b : ℕ → ℝ) (hb : ∀ k, 0 < b k)
    (hbd : ∀ k, ∀ t ∈ Icc α β, |g k t| ≤ b k)
    (hsup : ¬ ∀ T : ℝ, ∃ N : ℕ, ∀ k ≥ N, T * k ≤ Real.log (b k)) :
    ∀ t ∈ Icc α β, g 0 t = 0 := by
  push Not at hsup
  obtain ⟨T, hT⟩ := hsup
  intro s hs
  have hαI : α ∈ Icc α β := ⟨le_rfl, hs.1.trans hs.2⟩
  set lam : ℝ := Real.exp T with hlam
  have hlampos : 0 < lam := Real.exp_pos T
  set C : ℝ := Real.exp (Real.exp 1 * lam * (s - α)) with hC
  by_contra hne
  have hpos : 0 < |g 0 s| := abs_pos.2 hne
  have hev : ∀ᶠ k : ℕ in atTop, Real.exp (-(k : ℝ)) * C < |g 0 s| := by
    have h1 : Tendsto (fun k : ℕ => Real.exp (-(k : ℝ)) * C) atTop (𝓝 (0 * C)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).mul_const C
    rw [zero_mul] at h1
    exact h1.eventually (gt_mem_nhds hpos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨k, hkN, hk⟩ := hT N
  have hbk : b k < lam ^ k := by
    calc b k = Real.exp (Real.log (b k)) := (Real.exp_log (hb k)).symm
      _ < Real.exp (T * k) := Real.exp_lt_exp.2 hk
      _ = lam ^ k := by rw [mul_comm, Real.exp_nat_mul]
  have hlk : 0 < lam ^ k := pow_pos hlampos k
  have hG := tower_growth g hd hαI hs hs.1 (fun n => b k * lam ^ n / lam ^ k)
    (fun n => by have := hb k; positivity) lam hlampos (Real.exp (-(k : ℝ))) (Real.exp_pos _).le k
    (fun n _ => by rw [pow_succ]; field_simp; rfl)
    (fun y hy => by
      have : b k * lam ^ k / lam ^ k = b k := by field_simp
      rw [this]
      exact hbd k y ⟨hαI.1.trans hy.1, hy.2.trans hs.2⟩)
    le_rfl
    (fun n _ => by
      rw [hflat n, abs_zero]
      have := hb k
      positivity) 0 (Nat.zero_le _)
  have hw0 : b k * lam ^ 0 / lam ^ k ≤ 1 := by
    rw [pow_zero, mul_one, div_le_one hlk]; exact hbk.le
  have h2 : |g 0 s| ≤ Real.exp (-(k : ℝ)) * C := by
    refine hG.trans ?_
    simp only [Nat.cast_zero, Real.exp_zero, mul_one]
    calc Real.exp (-(k : ℝ)) * (b k * lam ^ 0 / lam ^ k) * C
        ≤ Real.exp (-(k : ℝ)) * 1 * C := by gcongr
      _ = _ := by ring
  exact absurd (hN k hkN) (not_lt.2 h2)

/-- Derivative tower of a `C^∞` function on `[a, b]`. -/
lemma tower_hasDeriv {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContDiffOn ℝ ∞ f (Icc a b)) (k : ℕ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (iteratedDerivWithin k f (Icc a b))
      (iteratedDerivWithin (k + 1) f (Icc a b) t) (Icc a b) t := by
  have hd : DifferentiableOn ℝ (iteratedDerivWithin k f (Icc a b)) (Icc a b) :=
    hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast ENat.natCast_lt_top k)
      (uniqueDiffOn_Icc hab)
  have h1 := (hd t ht).hasDerivWithinAt
  rwa [← iteratedDerivWithin_succ] at h1

lemma bound_rpow_le {A : ℝ} (hA : 1 ≤ A) (m : ℝ) (hm : 0 < m) {k : ℕ} (hk : 1 ≤ k) :
    (A ^ (k + 1) * (k.factorial : ℝ) * m) ^ ((k : ℝ)⁻¹) ≤ A ^ 2 * (k * m ^ ((k : ℝ)⁻¹)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hpow : ∀ (x : ℝ) (n : ℕ), 0 < x → n ≠ 0 → (x ^ ((n : ℝ)⁻¹)) ^ n = x := by
    intro x n hx hn
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp [inv_mul_cancel₀ this]
  have hA0 : 0 < A := by linarith
  set R : ℝ := A ^ 2 * (k * m ^ ((k : ℝ)⁻¹)) with hR
  have hRpos : 0 < R := by positivity
  have h1 : A ^ (k + 1) * (k.factorial : ℝ) * m ≤ R ^ k := by
    have e : R ^ k = (A ^ 2) ^ k * (k : ℝ) ^ k * m := by
      rw [hR, mul_pow, mul_pow, hpow m k hm (by omega)]; ring
    rw [e]
    have h2 : A ^ (k + 1) ≤ (A ^ 2) ^ k := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hA (by omega)
    have h3 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    have := hm.le
    gcongr
  calc (A ^ (k + 1) * (k.factorial : ℝ) * m) ^ ((k : ℝ)⁻¹) ≤ (R ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = R := Real.pow_rpow_inv_natCast hRpos.le (by omega)

lemma tsum_L_ne_top (M : ℕ → ℝ) (hM : ∀ k, 0 < M k) {A : ℝ} (hA : 1 ≤ A) (u : ℕ → ℝ)
    (hu : ∀ j, 0 < u j)
    (hle : ∀ j k, 1 ≤ j → j ≤ k → u j ≤ (A ^ (k + 1) * (k.factorial : ℝ) * M k) ^ ((k : ℝ)⁻¹))
    (hs : Summable (fun j : ℕ => (u (j + 1))⁻¹)) :
    ∑' j : ℕ, (L M (j + 1))⁻¹ ≠ ⊤ := by
  have hA0 : 0 < A := by linarith
  have hL : ∀ j, 1 ≤ j → ENNReal.ofReal (u j / A ^ 2) ≤ L M j := by
    intro j hj
    refine le_iInf₂ fun k hk => ENNReal.ofReal_le_ofReal ?_
    have h1 := (hle j k hj hk).trans (bound_rpow_le hA (M k) (hM k) (hj.trans hk))
    rw [one_div]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hterm : ∀ j : ℕ, (L M (j + 1))⁻¹ ≤ ENNReal.ofReal (A ^ 2 * (u (j + 1))⁻¹) := by
    intro j
    have h1 := ENNReal.inv_le_inv.2 (hL (j + 1) (by omega))
    refine h1.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_inv_of_pos (by have := hu (j + 1); positivity)]
    congr 1
    rw [inv_div, div_eq_mul_inv]
  refine ne_of_lt ?_
  calc ∑' j : ℕ, (L M (j + 1))⁻¹ ≤ ∑' j : ℕ, ENNReal.ofReal (A ^ 2 * (u (j + 1))⁻¹) :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' j : ℕ, A ^ 2 * (u (j + 1))⁻¹) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => by have := hu (j + 1); positivity)
          (hs.mul_left _)).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- A flat tower with the class bounds vanishes. -/
theorem tower_vanish (M : ℕ → ℝ) (hM : ∀ k, 0 < M k) {A : ℝ} (hA : 1 ≤ A)
    (hdiv : ∑' j : ℕ, (L M (j + 1))⁻¹ = (⊤ : ℝ≥0∞)) {α β : ℝ} (g : ℕ → ℝ → ℝ)
    (hd : ∀ k, ∀ t ∈ Icc α β, HasDerivWithinAt (g k) (g (k + 1) t) (Icc α β) t)
    (hflat : ∀ k, g k α = 0)
    (hbd : ∀ k, ∀ t ∈ Icc α β, |g k t| ≤ A ^ (k + 1) * (k.factorial : ℝ) * M k) :
    ∀ t ∈ Icc α β, g 0 t = 0 := by
  have hA0 : 0 < A := by linarith
  have hbpos : ∀ k, 0 < A ^ (k + 1) * (k.factorial : ℝ) * M k := fun k => by
    have := hM k; positivity
  by_cases hsup : ∀ T : ℝ, ∃ N : ℕ, ∀ k ≥ N, T * k ≤ Real.log (A ^ (k + 1) * (k.factorial : ℝ) * M k)
  · rcases core_main g hd hflat (fun k => A ^ (k + 1) * (k.factorial : ℝ) * M k) hbpos hbd hsup with
      h | ⟨u, hu, hle, hs⟩
    · exact h
    · exact absurd hdiv (tsum_L_ne_top M hM hA u hu hle hs)
  · exact core_trivial g hd hflat _ hbpos hbd hsup

/-- **Lemma 2.** Divergence of `∑ 1/L_j` implies quasi-analyticity. -/
theorem quasiAnalytic_of_divergence (M : ℕ → ℝ) (hM : ∀ k, 0 < M k) (a b : ℝ) (hab : a < b)
    (hdiv : ∑' j : ℕ, (L M (j + 1))⁻¹ = (⊤ : ℝ≥0∞)) : QuasiAnalytic M a b := by
  intro f hf x hx hz y hy
  obtain ⟨hdiff, A, hA⟩ := hf
  have hA0 : 0 ≤ A := by
    have := hA 0 x hx
    simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one] at this
    by_contra hneg
    push Not at hneg
    nlinarith [abs_nonneg (iteratedDerivWithin 0 f (Icc a b) x), hM 0]
  set A' : ℝ := max A 1 with hA'
  have hA'1 : 1 ≤ A' := le_max_right _ _
  have hbd : ∀ k, ∀ t ∈ Icc a b,
      |iteratedDerivWithin k f (Icc a b) t| ≤ A' ^ (k + 1) * (k.factorial : ℝ) * M k := by
    intro k t ht
    refine (hA k t ht).trans ?_
    have := hM k
    have : A ^ (k + 1) ≤ A' ^ (k + 1) := pow_le_pow_left₀ hA0 (le_max_left _ _) _
    gcongr
  have hxI : x ∈ Icc a b := hx
  have hzero : f y = 0 := by
    by_cases hyx : x ≤ y
    · have h := tower_vanish M hM hA'1 hdiv (α := x) (β := b)
        (fun k => iteratedDerivWithin k f (Icc a b))
        (fun k t ht => (tower_hasDeriv hab hdiff k ⟨hx.1.trans ht.1, ht.2⟩).mono
          (Icc_subset_Icc hx.1 le_rfl))
        hz
        (fun k t ht => hbd k t ⟨hx.1.trans ht.1, ht.2⟩) y ⟨hyx, hy.2⟩
      simpa using h
    · push Not at hyx
      have h := tower_vanish M hM hA'1 hdiv (α := -x) (β := -a)
        (fun k t => (-1) ^ k * iteratedDerivWithin k f (Icc a b) (-t))
        (fun k t ht => by
          have hmem : -t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1, hx.2]⟩
          have h1 := (tower_hasDeriv hab hdiff k hmem).mono (Icc_subset_Icc le_rfl hx.2)
          have h2 := h1.comp t (hasDerivWithinAt_neg t (Icc (-x) (-a)))
            (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
          have h3 := h2.const_mul ((-1 : ℝ) ^ k)
          convert h3 using 1
          · rfl
          · rw [pow_succ]; ring)
        (fun k => by simp [hz k])
        (fun k t ht => by
          have hmem : -t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1, hx.2]⟩
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hbd k _ hmem) (-y) ⟨by linarith, by linarith [hy.1]⟩
      simpa using h
  exact hzero

end TuriMath.DenjoyCarleman.Lemmas
