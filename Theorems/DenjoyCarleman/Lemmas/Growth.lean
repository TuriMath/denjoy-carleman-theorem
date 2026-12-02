import Mathlib

/-!
# Growth lemma for derivative towers, for #4 (Lemma 2 of #1)

A *tower* is a family `g : ℕ → ℝ → ℝ` with `g (k+1)` the derivative of `g k` on `[α, β]`
(one-sided at the endpoints). Bang's growth estimate: if `|g n t| ≤ a · w n · eⁿ` for `n ≤ l`
(with `|g l| ≤ w l` on `[t, s]`, `a ≥ e^{-l}`, `w` growing at most like `ρⁿ`), then on `s ≥ t`
`|g n s| ≤ a · w n · eⁿ · exp(e ρ (s - t))`.
-/

open Set Finset Topology

namespace TuriMath.DenjoyCarleman.Lemmas

/-- Partial sum of the exponential series. -/
noncomputable def expSum (r : ℕ) (z : ℝ) : ℝ := ∑ j ∈ range (r + 1), z ^ j / (j.factorial : ℝ)

lemma expSum_zero (z : ℝ) : expSum 0 z = 1 := by simp [expSum]

lemma expSum_nonneg (r : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ expSum r z :=
  sum_nonneg fun j _ => by positivity

lemma expSum_le_exp (r : ℕ) {z : ℝ} (hz : 0 ≤ z) : expSum r z ≤ Real.exp z :=
  Real.sum_le_exp_of_nonneg hz (r + 1)

lemma expSum_at_zero (r : ℕ) : expSum r 0 = 1 := by
  unfold expSum
  rw [sum_range_succ']
  simp

lemma hasDerivAt_expSum (r : ℕ) (z : ℝ) : HasDerivAt (expSum (r + 1)) (expSum r z) z := by
  have hfun : expSum (r + 1) =
      fun z : ℝ => ∑ j ∈ range (r + 1), z ^ (j + 1) / ((j + 1).factorial : ℝ) + 1 := by
    ext x
    unfold expSum
    rw [sum_range_succ' _ (r + 1)]
    simp
  have h0 : HasDerivAt (fun z : ℝ => ∑ j ∈ range (r + 1), z ^ (j + 1) / ((j + 1).factorial : ℝ))
      (∑ j ∈ range (r + 1), z ^ j / (j.factorial : ℝ)) z := by
    refine HasDerivAt.fun_sum (u := range (r + 1))
      (A := fun j (z : ℝ) => z ^ (j + 1) / ((j + 1).factorial : ℝ))
      (A' := fun j => z ^ j / (j.factorial : ℝ)) (x := z) (fun j _ => ?_)
    have h := ((hasDerivAt_pow (j + 1) z).div_const ((j + 1).factorial : ℝ))
    convert h using 1
    rw [Nat.factorial_succ]; push_cast
    have : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hfun]
  exact h0.add_const (1 : ℝ)

/-- The tower growth estimate. -/
theorem tower_growth {α β : ℝ} (g : ℕ → ℝ → ℝ)
    (hd : ∀ k, ∀ t ∈ Icc α β, HasDerivWithinAt (g k) (g (k + 1) t) (Icc α β) t)
    {t s : ℝ} (ht : t ∈ Icc α β) (hs : s ∈ Icc α β) (hts : t ≤ s)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (ρ : ℝ) (hρ : 0 < ρ) (a : ℝ) (ha : 0 ≤ a) (l : ℕ)
    (hwr : ∀ n, n < l → w (n + 1) ≤ w n * ρ)
    (hbl : ∀ y ∈ Icc t s, |g l y| ≤ w l)
    (hal : Real.exp (-(l : ℝ)) ≤ a)
    (ht0 : ∀ n, n ≤ l → |g n t| ≤ a * w n * Real.exp n) :
    ∀ n, n ≤ l → |g n s| ≤ a * w n * Real.exp n * Real.exp (Real.exp 1 * ρ * (s - t)) := by
  have hsub : Icc t s ⊆ Icc α β := Icc_subset_Icc ht.1 hs.2
  have hcont : ∀ k, ContinuousOn (g k) (Icc t s) := fun k y hy =>
    ((hd k y (hsub hy)).continuousWithinAt).mono hsub
  have hder : ∀ k, ∀ y ∈ Ico t s, HasDerivWithinAt (g k) (g (k + 1) y) (Ici y) y := by
    intro k y hy
    have hys : y ∈ Icc α β := hsub ⟨hy.1, hy.2.le⟩
    refine (hd k y hys).mono_of_mem_nhdsWithin ?_
    have : Icc y s ∈ 𝓝[Ici y] y := Icc_mem_nhdsGE hy.2
    exact Filter.mem_of_superset this (Icc_subset_Icc hys.1 hs.2)
  have key : ∀ r : ℕ, ∀ n : ℕ, n + r = l → ∀ y ∈ Icc t s,
      |g n y| ≤ a * w n * Real.exp n * expSum r (Real.exp 1 * ρ * (y - t)) := by
    intro r
    induction r with
    | zero =>
      intro n hn y hy
      have : n = l := by omega
      subst this
      rw [expSum_zero, mul_one]
      calc |g n y| ≤ w n := hbl y hy
        _ = 1 * w n := (one_mul _).symm
        _ ≤ a * Real.exp n * w n := by
            refine mul_le_mul_of_nonneg_right ?_ (hw n)
            have := mul_le_mul_of_nonneg_right hal (Real.exp_pos n).le
            rw [← Real.exp_add] at this; simpa using this
        _ = a * w n * Real.exp n := by ring
    | succ r ih =>
      intro n hn y hy
      have hwn : w (n + 1) ≤ w n * ρ := hwr n (by omega)
      have hfen := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
        (f := g n) (f' := fun y => g (n + 1) y) (a := t) (b := s) (hcont n) (hder n)
        (B := fun y => a * w n * Real.exp n * expSum (r + 1) (Real.exp 1 * ρ * (y - t)))
        (B' := fun y => a * w n * Real.exp n * (Real.exp 1 * ρ * expSum r (Real.exp 1 * ρ * (y - t))))
        (by
          simp only [sub_self, mul_zero, expSum_at_zero, mul_one]
          exact ht0 n (by omega))
        (by
          have : Continuous fun y : ℝ => expSum (r + 1) (Real.exp 1 * ρ * (y - t)) := by
            unfold expSum; fun_prop
          exact (continuous_const.mul this).continuousOn)
        ?_ ?_ hy
      · simpa using hfen
      · intro y hy
        have h1 := (hasDerivAt_expSum r (Real.exp 1 * ρ * (y - t)))
        have h2 : HasDerivAt (fun y : ℝ => Real.exp 1 * ρ * (y - t)) (Real.exp 1 * ρ) y := by
          simpa using ((hasDerivAt_id y).sub_const t).const_mul (Real.exp 1 * ρ)
        have h3 := (h1.comp y h2).const_mul (a * w n * Real.exp n)
        have : a * w n * Real.exp n * (expSum r (Real.exp 1 * ρ * (y - t)) * (Real.exp 1 * ρ))
            = a * w n * Real.exp n * (Real.exp 1 * ρ * expSum r (Real.exp 1 * ρ * (y - t))) := by ring
        rw [this] at h3
        exact h3.hasDerivWithinAt
      · intro y hy
        have hy' : y ∈ Icc t s := ⟨hy.1, hy.2.le⟩
        have h1 := ih (n + 1) (by omega) y hy'
        rw [Real.norm_eq_abs]
        have hE : 0 ≤ expSum r (Real.exp 1 * ρ * (y - t)) :=
          expSum_nonneg r (by have := hy.1; have := Real.exp_pos 1; nlinarith [mul_pos this hρ])
        calc |g (n + 1) y| ≤ a * w (n + 1) * Real.exp ((n + 1 : ℕ) : ℝ) *
              expSum r (Real.exp 1 * ρ * (y - t)) := h1
          _ ≤ a * (w n * ρ) * (Real.exp n * Real.exp 1) * expSum r (Real.exp 1 * ρ * (y - t)) := by
              rw [Nat.cast_succ, Real.exp_add]
              gcongr
          _ = _ := by ring
  intro n hn
  have := key (l - n) n (by omega) s ⟨hts, le_rfl⟩
  refine this.trans ?_
  have hnn : 0 ≤ a * w n * Real.exp n := by have := hw n; positivity
  exact mul_le_mul_of_nonneg_left
    (expSum_le_exp _ (by have := Real.exp_pos 1; nlinarith [mul_pos this hρ])) hnn

end TuriMath.DenjoyCarleman.Lemmas
