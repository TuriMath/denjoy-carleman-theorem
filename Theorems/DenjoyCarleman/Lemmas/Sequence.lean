import Mathlib
import Theorems.DenjoyCarleman.Lemmas.Growth

/-!
# The sequence argument (Bang), for #4 (Lemma 2 of #1)

If a derivative tower `g` flat at `α` is nonzero at some `c`, then the hull slopes satisfy
`∑ 1/ρ_m < ∞`.
-/

open Set Finset Filter Topology

namespace TuriMath.DenjoyCarleman.Lemmas

theorem seq_summable {α β : ℝ} (g : ℕ → ℝ → ℝ)
    (hd : ∀ k, ∀ t ∈ Icc α β, HasDerivWithinAt (g k) (g (k + 1) t) (Icc α β) t)
    (hflat : ∀ k, g k α = 0) {c : ℝ} (hc : c ∈ Icc α β) (hgc : g 0 c ≠ 0)
    (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) (hbd : ∀ k, ∀ t ∈ Icc α β, |g k t| ≤ b k)
    (ρ : ℕ → ℝ) (K : ℕ → ℕ) (hρpos : ∀ n, 0 < ρ n) (hρmono : Monotone ρ)
    (hKmono : Monotone K) (hKge : ∀ m, m ≤ K m)
    (hKb : ∀ m, b 0 * ∏ j ∈ Icc 1 (K m), ρ j = b (K m)) (hKρ : ∀ m, ρ (K m) ≤ ρ m) :
    Summable (fun m => (ρ (m + 1))⁻¹) := by
  set w : ℕ → ℝ := fun n => b 0 * ∏ j ∈ Icc 1 n, ρ j with hw
  have hwpos : ∀ n, 0 < w n := fun n =>
    mul_pos (hb 0) (prod_pos fun j _ => hρpos j)
  have hwsucc : ∀ n, w (n + 1) = w n * ρ (n + 1) := by
    intro n
    simp only [hw]
    rw [prod_Icc_succ_top (by omega)]; ring
  have hw0 : w 0 = b 0 := by simp [hw]
  have hwK : ∀ m, w (K m) = b (K m) := hKb
  have hρK : ∀ n m, n + 1 ≤ K m → ρ (n + 1) ≤ ρ m := fun n m h =>
    (hρmono h).trans (hKρ m)
  have hαc : α ≤ c := hc.1
  -- Good and U
  let Good : ℝ → ℕ → Prop := fun t m => ∀ n, n ≤ K m → |g n t| ≤ Real.exp (-(m : ℝ)) * w n * Real.exp n
  let U : ℕ → Set ℝ := fun m => {t | t ∈ Icc α c ∧ Good t m}
  have hαU : ∀ m, α ∈ U m := by
    intro m
    refine ⟨⟨le_rfl, hαc⟩, fun n _ => ?_⟩
    rw [hflat n]; simp only [abs_zero]
    exact (mul_pos (mul_pos (Real.exp_pos _) (hwpos n)) (Real.exp_pos _)).le
  have hUbdd : ∀ m, BddAbove (U m) := fun m => ⟨c, fun t ht => ht.1.2⟩
  have hUne : ∀ m, (U m).Nonempty := fun m => ⟨α, hαU m⟩
  -- c is not in U m for large m
  obtain ⟨p, hp⟩ : ∃ p : ℕ, Real.exp (-(p : ℝ)) * b 0 < |g 0 c| := by
    have hpos : 0 < |g 0 c| / b 0 := div_pos (abs_pos.2 hgc) (hb 0)
    obtain ⟨p, hp⟩ := exists_nat_gt (1 / (|g 0 c| / b 0))
    refine ⟨p, ?_⟩
    have : Real.exp (-(p : ℝ)) < |g 0 c| / b 0 := by
      have h1 : Real.exp (-(p : ℝ)) = (Real.exp p)⁻¹ := by rw [Real.exp_neg]
      rw [h1]
      have h2 : (p : ℝ) < Real.exp p := by linarith [Real.add_one_le_exp (p : ℝ)]
      have h3 : 1 / (|g 0 c| / b 0) < Real.exp p := hp.trans h2
      rw [inv_lt_comm₀ (Real.exp_pos _) hpos]
      rwa [one_div] at h3
    rwa [lt_div_iff₀ (hb 0)] at this
  have hcU : ∀ m, p ≤ m → c ∉ U m := by
    intro m hm ⟨_, hG⟩
    have := hG 0 (Nat.zero_le _)
    simp only [Nat.cast_zero, Real.exp_zero, mul_one, hw0] at this
    have h2 : Real.exp (-(m : ℝ)) ≤ Real.exp (-(p : ℝ)) :=
      Real.exp_le_exp.2 (by simp [hm])
    nlinarith [hb 0, Real.exp_pos (-(m : ℝ))]
  -- the step
  have step : ∀ m, p ≤ m → (sSup (U (m + 1))) + 1 / (Real.exp 1 * ρ (m + 1)) ≤ sSup (U m) := by
    intro m hm
    have hρm : 0 < ρ (m + 1) := hρpos _
    set d : ℝ := 1 / (Real.exp 1 * ρ (m + 1)) with hd'
    have hdpos : 0 < d := by positivity
    have hed : Real.exp 1 * ρ (m + 1) * d = 1 := by
      simp only [hd']; field_simp
    -- growth lemma from t ∈ U (m+1) to s ≥ t with s - t ≤ d
    have grow : ∀ t ∈ U (m + 1), ∀ s, t ≤ s → s ≤ c → s - t ≤ d → s ∈ U m := by
      intro t ht s hts hsc hsd
      refine ⟨⟨(ht.1.1).trans hts, hsc⟩, ?_⟩
      have htI : t ∈ Icc α β := ⟨ht.1.1, ht.1.2.trans hc.2⟩
      have hsI : s ∈ Icc α β := ⟨(ht.1.1).trans hts, hsc.trans hc.2⟩
      have hG := tower_growth g hd htI hsI hts w (fun n => (hwpos n).le) (ρ (m + 1)) hρm
        (Real.exp (-((m + 1 : ℕ) : ℝ))) (Real.exp_pos _).le (K (m + 1))
        (fun n hn => by rw [hwsucc]; exact mul_le_mul_of_nonneg_left (hρK n (m + 1) hn) (hwpos n).le)
        (fun y hy => by
          rw [hwK]
          exact hbd _ y ⟨(htI.1).trans hy.1, hy.2.trans hsI.2⟩)
        (Real.exp_le_exp.2 (by
          have := hKge (m + 1)
          have : ((m + 1 : ℕ) : ℝ) ≤ (K (m + 1) : ℝ) := by exact_mod_cast this
          linarith))
        ht.2
      intro n hn
      have hn' : n ≤ K (m + 1) := hn.trans (hKmono (Nat.le_succ m))
      refine (hG n hn').trans ?_
      have hexp : Real.exp (Real.exp 1 * ρ (m + 1) * (s - t)) ≤ Real.exp 1 := by
        calc Real.exp (Real.exp 1 * ρ (m + 1) * (s - t)) ≤ Real.exp (Real.exp 1 * ρ (m + 1) * d) :=
              Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsd (by positivity))
          _ = Real.exp 1 := by rw [hed]
      have hnn : 0 ≤ Real.exp (-((m + 1 : ℕ) : ℝ)) * w n * Real.exp n :=
        (mul_pos (mul_pos (Real.exp_pos _) (hwpos n)) (Real.exp_pos _)).le
      calc Real.exp (-((m + 1 : ℕ) : ℝ)) * w n * Real.exp n *
            Real.exp (Real.exp 1 * ρ (m + 1) * (s - t))
          ≤ Real.exp (-((m + 1 : ℕ) : ℝ)) * w n * Real.exp n * Real.exp 1 :=
            mul_le_mul_of_nonneg_left hexp hnn
        _ = Real.exp (-(m : ℝ)) * w n * Real.exp n := by
            have : Real.exp (-((m + 1 : ℕ) : ℝ)) * Real.exp 1 = Real.exp (-(m : ℝ)) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
            rw [← this]; ring
    rw [← le_sub_iff_add_le]
    refine csSup_le (hUne (m + 1)) (fun t ht => ?_)
    rw [le_sub_iff_add_le]
    by_cases htd : t + d ≤ c
    · exact le_csSup (hUbdd m) (grow t ht (t + d) (by linarith) htd (by linarith))
    · exfalso
      have htc : t ≤ c := ht.1.2
      exact hcU m hm (grow t ht c htc le_rfl (by linarith))
  -- telescoping
  have tele : ∀ N : ℕ, ∑ i ∈ range N, 1 / (Real.exp 1 * ρ (p + i + 1)) ≤
      sSup (U p) - sSup (U (p + N)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      have := step (p + N) (by omega)
      have h2 : p + (N + 1) = p + N + 1 := by ring
      rw [h2]
      linarith
  have hzb : ∀ N, sSup (U p) - sSup (U (p + N)) ≤ c - α := by
    intro N
    have h1 : sSup (U p) ≤ c := csSup_le (hUne p) (fun t ht => ht.1.2)
    have h2 : α ≤ sSup (U (p + N)) := le_csSup (hUbdd _) (hαU _)
    linarith
  have hsum : Summable (fun i : ℕ => 1 / (Real.exp 1 * ρ (p + i + 1))) := by
    refine summable_of_sum_range_le (c := c - α) (fun i => ?_) (fun N => (tele N).trans (hzb N))
    have := hρpos (p + i + 1)
    positivity
  have hsum2 : Summable (fun i : ℕ => (ρ (p + i + 1))⁻¹) := by
    have := hsum.mul_left (Real.exp 1)
    refine this.congr (fun i => ?_)
    have := hρpos (p + i + 1)
    field_simp
  have hsum3 : Summable (fun i : ℕ => (ρ (i + p + 1))⁻¹) := by
    refine hsum2.congr (fun i => ?_)
    rw [add_comm p i]
  exact (summable_nat_add_iff (f := fun m => (ρ (m + 1))⁻¹) p).1 hsum3

end TuriMath.DenjoyCarleman.Lemmas
