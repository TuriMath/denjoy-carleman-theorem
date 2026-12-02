import Mathlib

/-!
# Lemma 3 (for #1): from `∑ 1/L_j < ∞` to a flat nonzero smooth function

Averaging operator `T h f (x) = (1/h) ∫_{x-h}^{x} f` (convolution with the normalised indicator of
`[0,h]`).  We start from a smooth bump `φ₀` and put `φₙ = T h₀ (T h₁ (… (T h_{n-1} φ₀)))`; the limit
`φ` of the `φₙ` is smooth, supported in `[0, R]`, nonzero, with `|φ⁽ᵏ⁾| ≤ C 2ᵏ ∏_{j<k} (1/h_j)`.
-/

open Set MeasureTheory
open scoped ContDiff

namespace TuriMath.DenjoyCarleman.Lemmas

/-- Average of `f` over `[x - h, x]`. -/
noncomputable def T (h : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun x => (∫ t in (x - h)..x, f t) / h

lemma T_eq (h : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    T h f x = ((∫ t in (0:ℝ)..x, f t) - ∫ t in (0:ℝ)..(x - h), f t) / h := by
  unfold T
  rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

lemma T_hasDerivAt (h : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (T h f) ((f x - f (x - h)) / h) x := by
  have hΦ : ∀ y, HasDerivAt (fun u => ∫ t in (0:ℝ)..u, f t) (f y) y :=
    fun y => (hf.integral_hasStrictDerivAt 0 y).hasDerivAt
  have : T h f = fun x => ((∫ t in (0:ℝ)..x, f t) - ∫ t in (0:ℝ)..(x - h), f t) / h :=
    funext (T_eq h hf)
  rw [this]
  exact ((hΦ x).sub ((hΦ (x - h)).comp_sub_const x h)).div_const h

lemma deriv_T (h : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    deriv (T h f) = fun x => (f x - f (x - h)) / h :=
  funext fun x => (T_hasDerivAt h hf x).deriv

lemma T_contDiff (h : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (T h f) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (T_hasDerivAt h hf.continuous x).differentiableAt, ?_⟩
  rw [deriv_T h hf.continuous]
  have : ContDiff ℝ ∞ (fun x => f (x - h)) := hf.comp (contDiff_id.sub contDiff_const)
  exact (hf.sub this).div_const h

lemma T_sub (h : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    T h (f - g) = T h f - T h g := by
  funext x
  simp only [T, Pi.sub_apply]
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), sub_div]

lemma T_abs_le {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} {K : ℝ} (hK : ∀ x, |f x| ≤ K) (x : ℝ) :
    |T h f x| ≤ K := by
  unfold T
  rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x - h) (b := x) (f := f) (C := K)
    (fun t _ => by simpa using hK t)
  simp only [Real.norm_eq_abs] at this
  rw [abs_of_pos (by linarith : (0:ℝ) < x - (x - h))] at this
  nlinarith [this]

lemma iteratedDeriv_succ_T (h : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) (x : ℝ) :
    iteratedDeriv (k + 1) (T h g) x = (iteratedDeriv k g x - iteratedDeriv k g (x - h)) / h := by
  rw [iteratedDeriv_succ', deriv_T h hg.continuous]
  have e : (fun x => (g x - g (x - h)) / h) = h⁻¹ • (g - fun x => g (x - h)) := by
    funext x; simp [div_eq_inv_mul]
  have hk : ContDiff ℝ ∞ (fun x => g (x - h)) := hg.comp (contDiff_id.sub contDiff_const)
  have hg' : ContDiffAt ℝ k g x := (hg.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  have hk' : ContDiffAt ℝ k (fun x => g (x - h)) x := (hk.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  rw [e, iteratedDeriv_const_smul_field, iteratedDeriv_sub hg' hk', iteratedDeriv_comp_sub_const]
  simp [div_eq_inv_mul]

/-- `|T h f - f| ≤ h K` when `|f'| ≤ K`. -/
lemma T_sub_self_le {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {K : ℝ}
    (hK : ∀ x, |deriv f x| ≤ K) (x : ℝ) : |T h f x - f x| ≤ h * K := by
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have key : ∀ t, |f t - f x| ≤ K * |t - x| := fun t => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f) (C := K) (s := univ)
      (fun y _ => hfd y) (fun y _ => by simpa using hK y) convex_univ (mem_univ x) (mem_univ t)
    simpa [mul_comm] using this
  have : T h f x - f x = (∫ t in (x - h)..x, (f t - f x)) / h := by
    unfold T
    rw [intervalIntegral.integral_sub (hf.continuous.intervalIntegrable _ _) intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  rw [this, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x - h) (b := x)
    (f := fun t => f t - f x) (C := K * h) (fun t ht => by
      rw [uIoc_of_le (by linarith)] at ht
      simp only [Real.norm_eq_abs]
      refine (key t).trans ?_
      have : |t - x| ≤ h := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
      nlinarith)
  simp only [Real.norm_eq_abs] at this
  rw [abs_of_pos (by linarith : (0:ℝ) < x - (x - h))] at this
  nlinarith [this]

/-- Iterated averaging: `P h n g = T (h 0) (T (h 1) (… (T (h (n-1)) g)))`. -/
noncomputable def P (h : ℕ → ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, g => g
  | n + 1, g => T (h 0) (P (fun i => h (i + 1)) n g)

lemma P_contDiff (h : ℕ → ℝ) (n : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (P h n g) := by
  induction n generalizing h with
  | zero => exact hg
  | succ n ih => exact T_contDiff _ (ih _)

lemma P_abs_le {h : ℕ → ℝ} (hh : ∀ i, 0 < h i) (n : ℕ) {g : ℝ → ℝ} {K : ℝ}
    (hK : ∀ x, |g x| ≤ K) (x : ℝ) : |P h n g x| ≤ K := by
  induction n generalizing h x with
  | zero => exact hK x
  | succ n ih => exact T_abs_le (hh 0) (fun y => ih (fun i => hh (i + 1)) y) x

lemma P_sub (h : ℕ → ℝ) (n : ℕ) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    P h n (f - g) = P h n f - P h n g := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [P]
    rw [ih, T_sub _ (P_contDiff _ _ hf).continuous (P_contDiff _ _ hg).continuous]

lemma P_add (h : ℕ → ℝ) (k n : ℕ) (g : ℝ → ℝ) :
    P h (k + n) g = P h k (P (fun i => h (i + k)) n g) := by
  induction k generalizing h with
  | zero => simp [P]
  | succ k ih =>
    rw [show k + 1 + n = (k + n) + 1 by ring]
    simp only [P]
    rw [ih]
    rfl

lemma P_one (h : ℕ → ℝ) (g : ℝ → ℝ) : P h 1 g = T (h 0) g := rfl

/-- The key derivative bound: `k` derivatives of `P h k g` cost `∏ (2/h j)`. -/
lemma P_deriv_bound {h : ℕ → ℝ} (hh : ∀ i, 0 < h i) (k : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {K : ℝ} (hK : ∀ x, |g x| ≤ K) (x : ℝ) :
    |iteratedDeriv k (P h k g) x| ≤ (∏ j ∈ Finset.range k, (2 / h j)) * K := by
  induction k generalizing h x with
  | zero => simpa [P] using hK x
  | succ k ih =>
    have hG := P_contDiff (fun i => h (i + 1)) k hg
    simp only [P]
    rw [iteratedDeriv_succ_T _ hG, Finset.prod_range_succ']
    have h1 := ih (h := fun i => h (i + 1)) (fun i => hh (i + 1)) x
    have h2 := ih (h := fun i => h (i + 1)) (fun i => hh (i + 1)) (x - h 0)
    rw [abs_div, abs_of_pos (hh 0), div_le_iff₀ (hh 0)]
    have : |iteratedDeriv k (P (fun i => h (i + 1)) k g) x - iteratedDeriv k (P (fun i => h (i + 1)) k g) (x - h 0)|
        ≤ 2 * ((∏ j ∈ Finset.range k, (2 / h (j + 1))) * K) := by
      refine (abs_sub _ _).trans ?_
      linarith
    refine this.trans (le_of_eq ?_)
    generalize (∏ j ∈ Finset.range k, (2 / h (j + 1))) = Q
    have hne := (hh 0).ne'
    field_simp

/-! ### Supports -/

lemma T_zero_neg {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : ∀ x, x < 0 → f x = 0) :
    ∀ x, x < 0 → T h f x = 0 := by
  intro x hx
  unfold T
  have : ∫ t in (x - h)..x, f t = ∫ t in (x - h)..x, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    exact hf t (by linarith [ht.2])
  simp [this]

lemma T_zero_pos {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} {b : ℝ} (hf : ∀ x, b < x → f x = 0) :
    ∀ x, b + h < x → T h f x = 0 := by
  intro x hx
  unfold T
  have : ∫ t in (x - h)..x, f t = ∫ t in (x - h)..x, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    exact hf t (by linarith [ht.1])
  simp [this]

lemma P_zero_neg {h : ℕ → ℝ} (hh : ∀ i, 0 < h i) (n : ℕ) {g : ℝ → ℝ} (hg : ∀ x, x < 0 → g x = 0) :
    ∀ x, x < 0 → P h n g x = 0 := by
  induction n generalizing h with
  | zero => exact hg
  | succ n ih => exact T_zero_neg (hh 0) (ih (fun i => hh (i + 1)))

lemma P_zero_pos {h : ℕ → ℝ} (hh : ∀ i, 0 < h i) (n : ℕ) {g : ℝ → ℝ} {b : ℝ}
    (hg : ∀ x, b < x → g x = 0) :
    ∀ x, b + ∑ j ∈ Finset.range n, h j < x → P h n g x = 0 := by
  induction n generalizing h with
  | zero => simpa [P] using hg
  | succ n ih =>
    intro x hx
    rw [Finset.sum_range_succ'] at hx
    exact T_zero_pos (hh 0) (ih (fun i => hh (i + 1))) x (by linarith)

/-! ### Mass is preserved -/

lemma integral_eq_interval {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ∀ x, x ∉ Ioc a b → g x = 0) :
    ∫ x, g x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hg).symm

lemma T_mass {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ}
    (hneg : ∀ x, x < 0 → f x = 0) (hpos : ∀ x, b < x → f x = 0) :
    ∫ x, T h f x = ∫ x, f x := by
  set β : ℝ := max b 0 + h + 1 with hβ
  have hβ1 : b + h < β := by have := le_max_left b 0; linarith
  have hβ2 : 0 < β := by have := le_max_right b 0; linarith
  have hb0 : b < β - h := by have := le_max_left b 0; linarith
  set Φ : ℝ → ℝ := fun u => ∫ t in (-1:ℝ)..u, f t with hΦ
  have hΦd : ∀ y, HasDerivAt Φ (f y) y := fun y => (hf.integral_hasStrictDerivAt (-1) y).hasDerivAt
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun y => (hΦd y).continuousAt
  have hTΦ : ∀ x, T h f x = (Φ x - Φ (x - h)) / h := fun x => by
    unfold T
    rw [hΦ]
    simp only
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have hTc : Continuous (T h f) := by
    have : T h f = fun x => (Φ x - Φ (x - h)) / h := funext hTΦ
    rw [this]; exact (hΦc.sub (hΦc.comp (continuous_id.sub continuous_const))).div_const h
  have h1 : ∫ x, f x = ∫ x in (-1:ℝ)..β, f x := by
    apply integral_eq_interval (by linarith)
    intro x hx
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx
    · exact hneg x (by linarith)
    · exact hpos x (by linarith)
  have h2 : ∫ x, T h f x = ∫ x in (-1:ℝ)..β, T h f x := by
    apply integral_eq_interval (by linarith)
    intro x hx
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx
    · exact T_zero_neg hh hneg x (by linarith)
    · exact T_zero_pos hh hpos x (by linarith)
  rw [h1, h2]
  set I := ∫ x in (-1:ℝ)..β, f x with hI
  have hneg' : ∀ u, u ≤ -1 → Φ u = 0 := by
    intro u hu
    rw [hΦ]; simp only
    rw [intervalIntegral.integral_symm]
    have : ∫ t in u..(-1:ℝ), f t = ∫ t in u..(-1:ℝ), (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hu] at ht
      exact hneg t (by linarith [ht.2])
    simp [this]
  have hpos' : ∀ u, β - h ≤ u → Φ u = I := by
    intro u hu
    rw [hΦ]; simp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) β) (hf.intervalIntegrable β u)]
    have : ∫ t in β..u, f t = ∫ t in β..u, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rcases le_total β u with hβu | hβu
      · rw [uIcc_of_le hβu] at ht; exact hpos t (by linarith [ht.1])
      · rw [uIcc_of_ge hβu] at ht; exact hpos t (by linarith [ht.1])
    simp [this, hI]
  have h3 : ∫ x in (-1:ℝ)..β, T h f x = ((∫ x in (-1:ℝ)..β, Φ x) - ∫ x in (-1:ℝ)..β, Φ (x - h)) / h := by
    simp_rw [hTΦ]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (f := Φ) (g := fun x => Φ (x - h))
      (hΦc.intervalIntegrable (-1) β)
      ((hΦc.comp (continuous_id.sub continuous_const)).intervalIntegrable (-1) β)]
  rw [h3, intervalIntegral.integral_comp_sub_right (fun x => Φ x) h]
  have a1 := intervalIntegral.integral_add_adjacent_intervals (hΦc.intervalIntegrable (μ := volume) (-1 - h) (-1)) (hΦc.intervalIntegrable (μ := volume) (-1) (β - h))
  have a2 := intervalIntegral.integral_add_adjacent_intervals (hΦc.intervalIntegrable (μ := volume) (-1) (β - h)) (hΦc.intervalIntegrable (μ := volume) (β - h) β)
  have b1 : ∫ x in (-1 - h)..(-1:ℝ), Φ x = 0 := by
    have : ∫ x in (-1 - h)..(-1:ℝ), Φ x = ∫ x in (-1 - h)..(-1:ℝ), (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      exact hneg' t ht.2
    simp [this]
  have b2 : ∫ x in (β - h)..β, Φ x = h * I := by
    have : ∫ x in (β - h)..β, Φ x = ∫ x in (β - h)..β, I := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      exact hpos' t ht.1
    simp [this]
  have : (∫ x in (-1:ℝ)..β, Φ x) - ∫ x in (-1 - h)..(β - h), Φ x = h * I := by linarith
  rw [this]
  field_simp

lemma P_mass {h : ℕ → ℝ} (hh : ∀ i, 0 < h i) (n : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {b : ℝ}
    (hneg : ∀ x, x < 0 → g x = 0) (hpos : ∀ x, b < x → g x = 0) :
    ∫ x, P h n g x = ∫ x, g x := by
  induction n generalizing h b with
  | zero => rfl
  | succ n ih =>
    have hh' : ∀ i, 0 < (fun i => h (i + 1)) i := fun i => hh (i + 1)
    have hG := P_contDiff (fun i => h (i + 1)) n hg
    simp only [P]
    rw [T_mass (hh 0) hG.continuous (b := b + ∑ j ∈ Finset.range n, h (j + 1))
      (P_zero_neg hh' n hneg) (P_zero_pos hh' n hpos)]
    exact ih hh' hpos

/-- A smooth bump supported in `[0,1]`, bounded by `1`, with positive integral. -/
lemma exists_bump : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, x < 0 → g x = 0) ∧ (∀ x, 1 < x → g x = 0) ∧
    (∀ x, |g x| ≤ 1) ∧ 0 < ∫ x, g x ∧ ∃ K1 : ℝ, ∀ x, |deriv g x| ≤ K1 := by
  let f : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hsupp : ∀ x, f x ≠ 0 → x ∈ Ioo (0:ℝ) 1 := by
    intro x hx
    have : x ∈ Function.support f := hx
    rw [f.support_eq] at this
    simp only [Metric.mem_ball, Real.dist_eq, abs_lt] at this
    have hr : f.rOut = 1 / 2 := rfl
    rw [hr] at this
    constructor <;> linarith [this.1, this.2]
  refine ⟨f, f.contDiff, fun x hx => ?_, fun x hx => ?_, fun x => ?_, ?_, ?_⟩
  · by_contra hne; linarith [(hsupp x hne).1]
  · by_contra hne; linarith [(hsupp x hne).2]
  · rw [abs_of_nonneg (f.nonneg)]; exact f.le_one
  · refine f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero f.hasCompactSupport
      (fun x => f.nonneg) (x := 1 / 2) ?_
    have := f.one_of_mem_closedBall (x := (1/2 : ℝ)) (Metric.mem_closedBall_self f.rIn_pos.le)
    rw [this]; norm_num
  · have hs : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.contDiff
    have hc : Continuous (deriv (f : ℝ → ℝ)) := hs.continuous_deriv (by simp)
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support f.hasCompactSupport.deriv
    exact ⟨C, fun x => by simpa using hC x⟩

/-! ### The limit -/

section Limit

variable {h : ℕ → ℝ} (hh : ∀ i, 0 < h i) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {K1 : ℝ}
  (hK1 : ∀ x, |deriv g x| ≤ K1)

include hg in
lemma diff_eq (n : ℕ) :
    (fun x => P h (n + 1) g x - P h n g x) = P h n (T (h n) g - g) := by
  have e1 : P h (n + 1) g = P h n (T (h n) g) := by
    have := P_add h n 1 g
    simpa [P_one] using this
  rw [P_sub h n (T_contDiff _ hg) hg, e1]
  rfl

include hh hg hK1 in
lemma step_bound (m n : ℕ) (hmn : m ≤ n) (x : ℝ) :
    |iteratedDeriv m (fun x => P h (n + 1) g x - P h n g x) x|
      ≤ (∏ j ∈ Finset.range m, (2 / h j)) * (h n * K1) := by
  rw [diff_eq hg n]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [P_add]
  have hsm : ContDiff ℝ ∞ (T (h (m + r)) g - g) := (T_contDiff _ hg).sub hg
  have hG := P_contDiff (fun i => h (i + m)) r hsm
  refine P_deriv_bound hh m hG (K := h (m + r) * K1) (fun y => ?_) x
  have := P_abs_le (h := fun i => h (i + m)) (fun i => hh _) r (g := T (h (m + r)) g - g)
    (K := h (m + r) * K1) (fun y => T_sub_self_le (hh _) hg hK1 y) y
  exact this

end Limit

theorem exists_flat_aux {h : ℕ → ℝ} (hh : ∀ i, 0 < h i) (hs : Summable h) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, x < 0 → φ x = 0) ∧ (∃ R x, 0 ≤ x ∧ x ≤ R ∧ φ x ≠ 0) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k x, |iteratedDeriv k φ x| ≤ C * ∏ j ∈ Finset.range k, (2 / h j) := by
  obtain ⟨g, hg, hgneg, hgpos, hg1, hgint, K1, hK1⟩ := exists_bump
  have hK10 : 0 ≤ K1 := (abs_nonneg _).trans (hK1 0)
  set u : ℕ → ℝ → ℝ := fun n => P h n g with hu
  set fi : ℕ → ℝ → ℝ := fun n x => u (n + 1) x - u n x with hfi
  have hfism : ∀ n, ContDiff ℝ ∞ (fi n) := fun n =>
    (P_contDiff h (n + 1) hg).sub (P_contDiff h n hg)
  have hfi0 : ∀ n x, |fi n x| ≤ h n * K1 := fun n x => by
    simpa using step_bound hh hg hK1 0 n (Nat.zero_le _) x
  have hsumx : ∀ x, Summable fun i => fi i x := fun x =>
    Summable.of_norm_bounded (hs.mul_right K1) fun i => by simpa using hfi0 i x
  set φ : ℝ → ℝ := fun x => g x + ∑' i, fi i x with hφ
  have hφk : ∀ k, φ = fun x => u k x + ∑' i, fi (i + k) x := by
    intro k
    funext x
    have h1 := (hsumx x).sum_add_tsum_nat_add k
    have h2 := Finset.sum_range_sub (fun i => u i x) k
    simp only [hφ]
    have : u 0 x = g x := rfl
    simp only [hfi] at h1 ⊢
    linarith
  have hsH : ∀ k, Summable fun i => h (i + k) := fun k => (summable_nat_add_iff k).2 hs
  -- smoothness of the tail series and derivative bound
  have hB : ∀ k : ℕ, ContDiff ℝ (k : ℕ∞) (fun x => ∑' i, fi (i + k) x) ∧
      ∀ x, ‖iteratedFDeriv ℝ k (fun y => ∑' i, fi (i + k) y) x‖
        ≤ (∏ j ∈ Finset.range k, (2 / h j)) * (K1 * ∑' i, h (i + k)) := by
    intro k
    have hv : ∀ m : ℕ, (m : ℕ∞) ≤ k → Summable fun i : ℕ => (∏ j ∈ Finset.range m, (2 / h j)) * (h (i + k) * K1) :=
      fun m _ => ((hsH k).mul_right K1).mul_left _
    have hb : ∀ (m i : ℕ) (x : ℝ), (m : ℕ∞) ≤ k →
        ‖iteratedFDeriv ℝ m (fi (i + k)) x‖ ≤ (∏ j ∈ Finset.range m, (2 / h j)) * (h (i + k) * K1) := by
      intro m i x hm
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact step_bound hh hg hK1 m (i + k) (by have := Nat.cast_le (α := ℕ∞) |>.1 hm; omega) x
    have hsm : ∀ i, ContDiff ℝ (k : ℕ∞) (fi (i + k)) := fun i => (hfism _).of_le (by exact_mod_cast le_top)
    refine ⟨contDiff_tsum hsm hv (fun m i x hm => hb m i x hm), fun x => ?_⟩
    rw [iteratedFDeriv_tsum_apply hsm hv (fun m i x hm => hb m i x hm) le_rfl]
    have := tsum_of_norm_bounded (((hsH k).mul_right K1).mul_left (∏ j ∈ Finset.range k, (2 / h j))).hasSum
      (f := fun i => iteratedFDeriv ℝ k (fi (i + k)) x) (fun i => hb k i x le_rfl)
    rw [tsum_mul_left, tsum_mul_right] at this
    rw [mul_comm K1]
    simpa [mul_assoc, mul_comm K1] using this
  have hsmooth : ∀ k : ℕ, ContDiff ℝ (k : ℕ∞) φ := by
    intro k
    rw [hφk k]
    exact (P_contDiff h k hg).of_le (by exact_mod_cast le_top) |>.add (hB k).1
  have hφsm : ContDiff ℝ ∞ φ := contDiff_infty.2 hsmooth
  set Hs : ℝ := ∑' j, h j with hHs
  have hHk : ∀ k, ∑' i, h (i + k) ≤ Hs := fun k => by
    have := hs.sum_add_tsum_nat_add k
    have h0 : 0 ≤ ∑ i ∈ Finset.range k, h i := Finset.sum_nonneg fun i _ => (hh i).le
    linarith
  have hH0 : 0 ≤ Hs := tsum_nonneg fun i => (hh i).le
  refine ⟨φ, hφsm, ?_, ?_, 1 + K1 * Hs, by positivity, ?_⟩
  · intro x hx
    have hz : ∀ n, u n x = 0 := fun n => P_zero_neg hh n hgneg x hx
    have : ∀ i, fi i x = 0 := fun i => by simp [hfi, hz]
    simp [hφ, this, hgneg x hx]
  · set R : ℝ := Hs + 2 with hR
    have hRpos : (1:ℝ) < R := by linarith
    have hneg0 : ∀ x, x < 0 → φ x = 0 := by
      intro x hx
      have hz : ∀ n, u n x = 0 := fun n => P_zero_neg hh n hgneg x hx
      have : ∀ i, fi i x = 0 := fun i => by simp [hfi, hz]
      simp [hφ, this, hgneg x hx]
    have hup : ∀ n x, R < x → u n x = 0 := by
      intro n x hx
      refine P_zero_pos hh n hgpos x ?_
      have : ∑ j ∈ Finset.range n, h j ≤ Hs := hs.sum_le_tsum _ (fun i _ => (hh i).le)
      linarith
    have hucont : ∀ n, Continuous (u n) := fun n => (P_contDiff h n hg).continuous
    have hmass : ∀ n, ∫ x in (-1:ℝ)..R, u n x = ∫ x, g x := by
      intro n
      rw [← P_mass hh n hg hgneg hgpos]
      refine (integral_eq_interval (g := P h n g) (a := -1) (b := R) (by linarith) ?_).symm
      intro x hx
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hx | hx
      · exact P_zero_neg hh n hgneg x (by linarith)
      · exact hup n x hx
    have hlim : ∀ x, Filter.Tendsto (fun n => u n x) Filter.atTop (nhds (φ x)) := by
      intro x
      have := ((hsumx x).hasSum.tendsto_sum_nat).const_add (g x)
      refine this.congr fun n => ?_
      have h2 := Finset.sum_range_sub (fun i => u i x) n
      have : u 0 x = g x := rfl
      simp only [hfi]
      linarith
    have hdct : Filter.Tendsto (fun n => ∫ x in (-1:ℝ)..R, u n x) Filter.atTop
        (nhds (∫ x in (-1:ℝ)..R, φ x)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
        (Filter.Eventually.of_forall fun n => (hucont n).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun x _ => ?_)
        (by simp) (Filter.Eventually.of_forall fun x _ => hlim x)
      simpa using P_abs_le hh n hg1 x
    have hint : ∫ x in (-1:ℝ)..R, φ x = ∫ x, g x :=
      tendsto_nhds_unique hdct (by simp only [hmass]; exact tendsto_const_nhds)
    refine ⟨R, ?_⟩
    by_contra hcon
    push Not at hcon
    have hz : ∫ x in (-1:ℝ)..R, φ x = ∫ x in (-1:ℝ)..R, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      by_cases hx0 : 0 ≤ x
      · exact hcon x hx0 hx.2
      · exact hneg0 x (not_le.1 hx0)
    rw [hz] at hint
    simp at hint
    linarith
  · intro k x
    have hdk : ‖iteratedFDeriv ℝ k φ x‖ ≤ (1 + K1 * Hs) * ∏ j ∈ Finset.range k, (2 / h j) := by
      have hc : 0 ≤ ∏ j ∈ Finset.range k, (2 / h j) := Finset.prod_nonneg fun j _ => by
        have := hh j; positivity
      rw [hφk k]
      have hA : ContDiffAt ℝ k (u k) x := ((P_contDiff h k hg).of_le (by exact_mod_cast le_top)).contDiffAt
      have hBk : ContDiffAt ℝ k (fun x => ∑' i, fi (i + k) x) x := (hB k).1.contDiffAt
      rw [show (fun x => u k x + ∑' i, fi (i + k) x) = u k + fun x => ∑' i, fi (i + k) x from rfl,
        iteratedFDeriv_add_apply hA hBk]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖iteratedFDeriv ℝ k (u k) x‖ ≤ (∏ j ∈ Finset.range k, (2 / h j)) * 1 := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
        exact P_deriv_bound hh k hg hg1 x
      have h2 := (hB k).2 x
      have h3 : K1 * ∑' i, h (i + k) ≤ K1 * Hs := mul_le_mul_of_nonneg_left (hHk k) hK10
      nlinarith [mul_le_mul_of_nonneg_left h3 hc]
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ)]
    exact hdk

/-- **Lemma 3.**  Let `ℓ_k` (`k ≥ 1`) be positive and nondecreasing with `∑ 1/ℓ_k < ∞`
(for the application `ℓ_k = L_k`).  Then there is a smooth `φ`, vanishing on `(-∞, 0)`, not identically
zero on `[0, c]`, with `|φ⁽ᵏ⁾| ≤ C · 2ᵏ · ℓ_kᵏ` for all `k` (for `k = 0` the factor `ℓ₀⁰ = 1`). -/
theorem exists_flat_function (ℓ : ℕ → ℝ) (hpos : ∀ k, 1 ≤ k → 0 < ℓ k)
    (hmono : ∀ j k, 1 ≤ j → j ≤ k → ℓ j ≤ ℓ k) (hsum : Summable fun j : ℕ => 1 / ℓ (j + 1)) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, x < 0 → φ x = 0) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ x ∈ Icc (0 : ℝ) c, φ x ≠ 0) ∧
      ∃ C B : ℝ, 0 ≤ B ∧ ∀ k x, |iteratedDeriv k φ x| ≤ C * B ^ k * ℓ k ^ k := by
  have hh : ∀ j, 0 < 1 / ℓ (j + 1) := fun j => one_div_pos.2 (hpos _ (by omega))
  obtain ⟨φ, hφ, hneg, ⟨R, x, hx0, hxR, hx⟩, C, hC, hbd⟩ := exists_flat_aux hh hsum
  refine ⟨φ, hφ, hneg, ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _), x,
    ⟨hx0, hxR.trans (le_max_left _ _)⟩, hx⟩, C, 2, by norm_num, fun k y => ?_⟩
  refine (hbd k y).trans ?_
  have hprod : ∏ j ∈ Finset.range k, (2 / (1 / ℓ (j + 1))) ≤ ∏ j ∈ Finset.range k, (2 * ℓ k) := by
    refine Finset.prod_le_prod₀ (fun j hj => ?_) (fun j hj => ?_)
    · have := hpos (j + 1) (by omega); rw [div_div_eq_mul_div, div_one]; positivity
    · have hj' := Finset.mem_range.1 hj
      rw [div_div_eq_mul_div, div_one]
      exact mul_le_mul_of_nonneg_left (hmono (j + 1) k (by omega) (by omega)) (by norm_num)
  rw [Finset.prod_const, Finset.card_range, mul_pow] at hprod
  calc C * ∏ j ∈ Finset.range k, (2 / (1 / ℓ (j + 1))) ≤ C * (2 ^ k * ℓ k ^ k) :=
        mul_le_mul_of_nonneg_left hprod hC
    _ = C * 2 ^ k * ℓ k ^ k := by ring

end TuriMath.DenjoyCarleman.Lemmas
