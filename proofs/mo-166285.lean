import OMAStatements.S_mo_166285
import Mathlib

open Filter Topology OMA.S_mo_166285

theorem OMA.solution : type_of% @OMA.S_mo_166285.main := by
  intro a L hs hL
  -- the radius itself satisfies the defining bound
  have hmem : ∀ n, ∀ k > n, |a k| * (2 * (radius a n : ℝ)) ^ k ≤ 1 := by
    intro n
    classical
    have hne : ((Finset.range (n + 1)).filter fun (r : ℕ) =>
        ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1).Nonempty := by
      refine ⟨0, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨by simp, fun k hk => ?_⟩
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
    have hri : radius a n = i := hsup
    rw [hri]
    exact (Finset.mem_filter.1 hi).2
  -- the radius is eventually at least any given natural number
  have hlow : ∀ r : ℕ, ∀ᶠ n in atTop, r ≤ radius a n := by
    intro r
    have ht := (hs (2 * (r : ℝ))).tendsto_atTop_zero
    have hev : ∀ᶠ k in atTop, |a k * (2 * (r : ℝ)) ^ k| < 1 :=
      ht.abs.eventually_lt_const (by simp)
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
    refine eventually_atTop.2 ⟨max N0 r, fun n hn => ?_⟩
    have hn1 : N0 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : r ≤ n := le_trans (le_max_right _ _) hn
    classical
    have hr : r ∈ (Finset.range (n + 1)).filter fun (r : ℕ) =>
        ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1 := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, fun k hk => ?_⟩
      have h1 := (hN0 k (by omega)).le
      rwa [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ))] at h1
    exact Finset.le_sup (f := id) hr
  have hRtop : Tendsto (fun n => (radius a n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 hlow)
  have key : ∀ n, approximation a n = (∑' k, a k * (radius a n : ℝ) ^ k) -
      ∑' k, a (k + (n + 1)) * (radius a n : ℝ) ^ (k + (n + 1)) := by
    intro n
    have h1 := (hs (radius a n : ℝ)).sum_add_tsum_nat_add (n + 1)
    unfold approximation
    linarith
  have htail : Tendsto (fun n => ∑' k, a (k + (n + 1)) * (radius a n : ℝ) ^ (k + (n + 1)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => ((1 : ℝ) / 2) ^ n) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have hg : HasSum (fun k : ℕ => ((1 : ℝ) / 2) ^ (n + 1) * ((1 : ℝ) / 2) ^ k)
        (((1 : ℝ) / 2) ^ (n + 1) * 2) := hasSum_geometric_two.mul_left _
    have hb := tsum_of_norm_bounded hg
      (f := fun k => a (k + (n + 1)) * (radius a n : ℝ) ^ (k + (n + 1))) (fun k => ?_)
    · calc ‖∑' k, a (k + (n + 1)) * (radius a n : ℝ) ^ (k + (n + 1))‖
          ≤ ((1 : ℝ) / 2) ^ (n + 1) * 2 := hb
        _ = ((1 : ℝ) / 2) ^ n := by rw [pow_succ]; ring
    · have h1 := hmem n (k + (n + 1)) (by omega)
      rw [mul_pow] at h1
      have h2 : (0 : ℝ) < 2 ^ (k + (n + 1)) := by positivity
      have h3 : (0 : ℝ) ≤ (radius a n : ℝ) := Nat.cast_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h3,
        ← pow_add, add_comm (n + 1) k, one_div_pow, le_div_iff₀ h2]
      calc |a (k + (n + 1))| * (radius a n : ℝ) ^ (k + (n + 1)) * 2 ^ (k + (n + 1))
          = |a (k + (n + 1))| * (2 ^ (k + (n + 1)) * (radius a n : ℝ) ^ (k + (n + 1))) := by ring
        _ ≤ 1 := h1
  have hfin := (hL.comp hRtop).sub htail
  rw [sub_zero] at hfin
  refine hfin.congr (fun n => ?_)
  exact (key n).symm
