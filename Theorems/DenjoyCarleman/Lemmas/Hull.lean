import Mathlib

/-!
# Lower convex hull of `log b`, for #4 (Lemma 2 of #1)

Given positive `b` with `b_k^{1/k} → ∞`, we build a nondecreasing sequence `ρ > 0` such that
`w n := b 0 * ∏_{j=1}^n ρ j` is a log-convex minorant of `b` which touches `b` at the vertices
`K m ≥ m` of the hull, and `ρ` is constant on each hull segment (`ρ (K m) ≤ ρ m`).
-/

open Finset

namespace TuriMath.DenjoyCarleman.Lemmas

/-- Slope of the chord from `v` to `k`. -/
noncomputable def chord (β : ℕ → ℝ) (v k : ℕ) : ℝ := (β k - β v) / ((k : ℝ) - v)

/-- Existence of a minimal-slope vertex after `v`. -/
lemma exists_min_chord (β : ℕ → ℝ) (hsup : ∀ T : ℝ, ∃ N : ℕ, ∀ k ≥ N, T * k ≤ β k) (v : ℕ) :
    ∃ k, v < k ∧ ∀ j, v < j → chord β v k * ((j : ℝ) - v) ≤ β j - β v := by
  obtain ⟨N1, hN1⟩ := hsup (chord β v (v + 1) + 1)
  set s0 := chord β v (v + 1) with hs0
  set N := max (max N1 (v + 1)) (⌈β v - s0 * v⌉₊) with hN
  have hlarge : ∀ j, N ≤ j → s0 ≤ chord β v j := by
    intro j hj
    have hjv : (v : ℝ) < j := by
      have : v + 1 ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj
      exact_mod_cast this
    have h1 := hN1 j (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj)
    have h2 : β v - s0 * v ≤ j := by
      have := Nat.le_ceil (β v - s0 * v)
      exact this.trans (by exact_mod_cast le_trans (le_max_right _ _) hj)
    unfold chord
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hN2 : v + 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_refl _)
  have hne : (Ioc v N).Nonempty := ⟨v + 1, mem_Ioc.2 ⟨by omega, hN2⟩⟩
  obtain ⟨k, hk, hkmin⟩ := exists_min_image (Ioc v N) (chord β v) hne
  have hkv : v < k := (mem_Ioc.1 hk).1
  have hslope : ∀ j, v < j → chord β v k ≤ chord β v j := by
    intro j hj
    by_cases hjN : j ≤ N
    · exact hkmin j (mem_Ioc.2 ⟨hj, hjN⟩)
    · have := hkmin (v + 1) (mem_Ioc.2 ⟨by omega, hN2⟩)
      exact this.trans (hlarge j (by omega))
  refine ⟨k, hkv, fun j hj => ?_⟩
  have hjv : (0 : ℝ) < (j : ℝ) - v := by
    have : (v : ℝ) < j := by exact_mod_cast hj
    linarith
  have := mul_le_mul_of_nonneg_right (hslope j hj) hjv.le
  refine this.trans (le_of_eq ?_)
  unfold chord; field_simp

section Hull

variable (β : ℕ → ℝ) (nxt : ℕ → ℕ)

/-- The vertices of the hull: `0`, `nxt 0`, `nxt (nxt 0)`, … -/
def vert : ℕ → ℕ
  | 0 => 0
  | i + 1 => nxt (vert i)

/-- Slope on the `i`-th hull segment. -/
noncomputable def sig (i : ℕ) : ℝ := chord β (vert nxt i) (vert nxt (i + 1))

variable {β nxt}

lemma vert_lt (hlt : ∀ v, v < nxt v) (i : ℕ) : vert nxt i < vert nxt (i + 1) := hlt _

lemma vert_strictMono (hlt : ∀ v, v < nxt v) : StrictMono (vert nxt) :=
  strictMono_nat_of_lt_succ (vert_lt hlt)

lemma le_vert (hlt : ∀ v, v < nxt v) (i : ℕ) : i ≤ vert nxt i :=
  (vert_strictMono hlt).id_le i

lemma sig_mul (hlt : ∀ v, v < nxt v) (i : ℕ) :
    sig β nxt i * (((vert nxt (i + 1) : ℕ) : ℝ) - vert nxt i) =
      β (vert nxt (i + 1)) - β (vert nxt i) := by
  have : (vert nxt i : ℝ) < vert nxt (i + 1) := by exact_mod_cast vert_lt hlt i
  unfold sig chord
  field_simp

lemma sig_min (hmin : ∀ v j, v < j → chord β v (nxt v) * ((j : ℝ) - v) ≤ β j - β v)
    (i j : ℕ) (hj : vert nxt i < j) :
    sig β nxt i * ((j : ℝ) - vert nxt i) ≤ β j - β (vert nxt i) := hmin _ _ hj

lemma sig_mono (hlt : ∀ v, v < nxt v)
    (hmin : ∀ v j, v < j → chord β v (nxt v) * ((j : ℝ) - v) ≤ β j - β v) :
    Monotone (sig β nxt) := by
  refine monotone_nat_of_le_succ fun i => ?_
  have h1 := sig_min hmin i (vert nxt (i + 2)) (lt_trans (vert_lt hlt i) (vert_lt hlt (i + 1)))
  have h2 := sig_mul (β := β) hlt i
  have h3 := sig_mul (β := β) hlt (i + 1)
  have h4 : (vert nxt (i + 1) : ℝ) < vert nxt (i + 2) := by exact_mod_cast vert_lt hlt (i + 1)
  by_contra hcon
  rw [not_le] at hcon
  nlinarith

lemma exists_seg (hlt : ∀ v, v < nxt v) (n : ℕ) : ∃ i, n ≤ vert nxt (i + 1) :=
  ⟨n, (le_vert hlt n).trans ((vert_strictMono hlt).monotone (Nat.le_succ n))⟩

open Classical in
/-- Index of the hull segment containing `n`. -/
noncomputable def seg (hlt : ∀ v, v < nxt v) (n : ℕ) : ℕ := Nat.find (exists_seg hlt n)

lemma seg_spec (hlt : ∀ v, v < nxt v) {n : ℕ} (hn : 1 ≤ n) :
    vert nxt (seg hlt n) < n ∧ n ≤ vert nxt (seg hlt n + 1) := by
  refine ⟨?_, Nat.find_spec (exists_seg hlt n)⟩
  by_cases h0 : seg hlt n = 0
  · rw [h0]; show 0 < n; omega
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have := Nat.find_min (exists_seg hlt n) (m := j) (by unfold seg at hj; omega)
    have h5 : seg hlt n = j + 1 := hj
    rw [h5]; omega

lemma seg_eq (hlt : ∀ v, v < nxt v) {n i : ℕ} (h1 : vert nxt i < n) (h2 : n ≤ vert nxt (i + 1)) :
    seg hlt n = i := by
  have hn : 1 ≤ n := by omega
  have hle : seg hlt n ≤ i := Nat.find_min' (exists_seg hlt n) h2
  by_contra hne
  have hlt' : seg hlt n < i := lt_of_le_of_ne hle hne
  have h6 : vert nxt (seg hlt n + 1) ≤ vert nxt i :=
    (vert_strictMono hlt).monotone (by omega)
  have := (seg_spec hlt hn).2
  omega

lemma seg_mono (hlt : ∀ v, v < nxt v) : Monotone (seg hlt) := by
  intro n n' h
  exact Nat.find_min' (exists_seg hlt n) (le_trans h (Nat.find_spec (exists_seg hlt n')))

/-- Cumulative log-slope. -/
noncomputable def Lam (hlt : ∀ v, v < nxt v) (β : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 n, sig β nxt (seg hlt j)

lemma Lam_between (hlt : ∀ v, v < nxt v) {i n : ℕ} (h1 : vert nxt i ≤ n) (h2 : n ≤ vert nxt (i + 1)) :
    Lam hlt β n = Lam hlt β (vert nxt i) + sig β nxt i * ((n : ℝ) - vert nxt i) := by
  unfold Lam
  rw [← sum_Ioc_consecutive _ (Nat.zero_le _) h1]
  congr 1
  rw [sum_congr rfl (g := fun _ => sig β nxt i)]
  · simp [Nat.card_Ioc]
    rw [Nat.cast_sub h1]; ring
  · intro j hj
    rw [mem_Ioc] at hj
    rw [seg_eq hlt hj.1 (hj.2.trans h2)]

lemma Lam_vert (hlt : ∀ v, v < nxt v) (hv0 : vert nxt 0 = 0) (i : ℕ) :
    β (vert nxt i) = β 0 + Lam hlt β (vert nxt i) := by
  induction i with
  | zero => simp [hv0, Lam]
  | succ i ih =>
    rw [Lam_between hlt (i := i) (vert_lt hlt i).le le_rfl]
    have := sig_mul (β := β) hlt i
    linarith

lemma Lam_zero (hlt : ∀ v, v < nxt v) : Lam hlt β 0 = 0 := by simp [Lam]

lemma Lam_le (hlt : ∀ v, v < nxt v) (hv0 : vert nxt 0 = 0)
    (hmin : ∀ v j, v < j → chord β v (nxt v) * ((j : ℝ) - v) ≤ β j - β v) (n : ℕ) :
    β 0 + Lam hlt β n ≤ β n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Lam_zero]
  · obtain ⟨h1, h2⟩ := seg_spec hlt hn
    rw [Lam_between hlt h1.le h2]
    have := Lam_vert (β := β) hlt hv0 (seg hlt n)
    have := sig_min hmin (seg hlt n) n h1
    linarith

end Hull

/-- **Hull construction.** -/
theorem hull_exists (b : ℕ → ℝ) (hb : ∀ k, 0 < b k)
    (hsup : ∀ T : ℝ, ∃ N : ℕ, ∀ k ≥ N, T * k ≤ Real.log (b k)) :
    ∃ (ρ : ℕ → ℝ) (K : ℕ → ℕ), (∀ n, 0 < ρ n) ∧ Monotone ρ ∧
      (∀ n, b 0 * ∏ j ∈ Icc 1 n, ρ j ≤ b n) ∧ Monotone K ∧ (∀ m, m ≤ K m) ∧
      (∀ m, b 0 * ∏ j ∈ Icc 1 (K m), ρ j = b (K m)) ∧ (∀ m, ρ (K m) ≤ ρ m) := by
  set β : ℕ → ℝ := fun k => Real.log (b k) with hβ
  choose nxt hlt hmin using exists_min_chord β hsup
  have hv0 : vert nxt 0 = 0 := rfl
  have hmin' : ∀ v j, v < j → chord β v (nxt v) * ((j : ℝ) - v) ≤ β j - β v := hmin
  set ρ : ℕ → ℝ := fun n => Real.exp (sig β nxt (seg hlt n)) with hρ
  have hprod : ∀ n, b 0 * ∏ j ∈ Icc 1 n, ρ j = Real.exp (β 0 + Lam hlt β n) := by
    intro n
    have : Icc 1 n = Ioc 0 n := by ext x; simp [Nat.succ_le_iff]
    rw [this, Real.exp_add, ← Real.exp_sum]
    simp only [hβ, Real.exp_log (hb 0)]
    rfl
  have hexp : ∀ k, Real.exp (β k) = b k := fun k => Real.exp_log (hb k)
  set K : ℕ → ℕ := fun m => if m = 0 then 0 else vert nxt (seg hlt m + 1) with hK
  have hKge : ∀ m, m ≤ K m := by
    intro m
    by_cases hm : m = 0
    · simp [hK, hm]
    · simp only [hK, hm, ite_false]
      exact (seg_spec hlt (Nat.one_le_iff_ne_zero.2 hm)).2
  have hKvert : ∀ m, ∃ i, K m = vert nxt i := by
    intro m
    by_cases hm : m = 0
    · exact ⟨0, by simp [hK, hm, hv0]⟩
    · exact ⟨seg hlt m + 1, by simp [hK, hm]⟩
  refine ⟨ρ, K, fun n => Real.exp_pos _, ?_, ?_, ?_, hKge, ?_, ?_⟩
  · intro n n' h
    exact Real.exp_le_exp.2 (sig_mono hlt hmin' (seg_mono hlt h))
  · intro n
    rw [hprod, ← hexp n]
    exact Real.exp_le_exp.2 (Lam_le hlt hv0 hmin' n)
  · intro m m' h
    by_cases hm : m = 0
    · simp [hK, hm]
    · have hm' : m' ≠ 0 := by omega
      simp only [hK, hm, hm', ite_false]
      exact (vert_strictMono hlt).monotone (by have := seg_mono hlt h; omega)
  · intro m
    obtain ⟨i, hi⟩ := hKvert m
    rw [hprod, hi, ← Lam_vert hlt hv0 i, hexp]
  · intro m
    by_cases hm : m = 0
    · simp [hK, hm]
    · simp only [hK, hm, ite_false, hρ]
      have h1 := seg_spec hlt (Nat.one_le_iff_ne_zero.2 hm)
      rw [seg_eq hlt (n := vert nxt (seg hlt m + 1)) (i := seg hlt m)
        (lt_of_lt_of_le h1.1 h1.2) le_rfl]

end TuriMath.DenjoyCarleman.Lemmas
