import OMAStatements.S_mo_238796
import Mathlib

open Filter Topology OMA.S_mo_238796 LSeries in
theorem OMA.solution : type_of% @OMA.S_mo_238796.main := by
  intro f a
  constructor
  swap
  · intro h; exact ⟨_, h⟩
  rintro ⟨c, hc⟩
  classical
  let cut : ℕ → ℕ → ℂ := fun k m => if m ≤ k then 0 else c m
  have hcut_le : ∀ k s m, ‖term (cut k) s m‖ ≤ ‖term c s m‖ := by
    intro k s m
    by_cases hm : m = 0
    · simp [hm]
    by_cases hmk : m ≤ k
    · simp [term, hm, cut, hmk]
      positivity
    · simp [term, hm, cut, hmk]
  have hsumc : ∀ s : ℂ, a < s.re → Summable (fun m => ‖term c s m‖) :=
    fun s hs => summable_norm_iff.mpr (hc s hs).summable
  have hsumcut : ∀ k (s : ℂ), a < s.re → LSeriesSummable (cut k) s :=
    fun k s hs => Summable.of_norm_bounded (hsumc s hs) (hcut_le k s)
  have habs : ∀ k, abscissaOfAbsConv (cut k) < ⊤ := by
    intro k
    have := (hsumcut k ((a + 1 : ℝ) : ℂ) (by simp)).abscissaOfAbsConv_le
    exact lt_of_le_of_lt this (EReal.coe_lt_top _)
  have hA : ∀ n, ∀ s : ℂ, a < s.re → seriesResidual f n s = LSeries (cut n) s := by
    intro n
    induction n with
    | zero =>
      intro s hs
      simp only [seriesResidual]
      rw [← (hc s hs).LSeries_eq]
      apply LSeries_congr
      intro m hm
      simp [cut, Nat.pos_of_ne_zero hm, Nat.le_zero, hm]
    | succ n ih =>
      have hB : limUnder atTop (fun x : ℝ => ((n : ℂ) + 1) ^ (x : ℂ) * seriesResidual f n x) =
          c (n + 1) := by
        have ht := LSeries.tendsto_cpow_mul_atTop (f := cut n) (n := n)
          (fun m hm => by simp [cut, hm]) (habs n)
        have hcn : cut n (n + 1) = c (n + 1) := by simp [cut]
        rw [hcn] at ht
        apply Tendsto.limUnder_eq
        apply ht.congr'
        filter_upwards [eventually_gt_atTop a] with x hx
        rw [ih (x : ℂ) (by simpa using hx)]
      intro s hs
      show seriesResidual f n s - limUnder atTop
        (fun x : ℝ => ((n : ℂ) + 1) ^ (x : ℂ) * seriesResidual f n x) / ((n : ℂ) + 1) ^ s = _
      rw [hB, ih s hs]
      have hsplit : ∀ m, term (cut n) s m =
          term (cut (n + 1)) s m + if m = n + 1 then c (n + 1) / ((n : ℂ) + 1) ^ s else 0 := by
        intro m
        by_cases hm0 : m = 0
        · simp [hm0]
        by_cases hm : m = n + 1
        · subst hm
          simp [term, cut]
        · rw [if_neg hm, add_zero]
          simp only [term, hm0, if_false, cut]
          congr 1
          by_cases hmn : m ≤ n
          · simp [hmn, show m ≤ n + 1 by omega]
          · simp [hmn, show ¬ m ≤ n + 1 by omega]
      unfold LSeries
      rw [tsum_congr hsplit, Summable.tsum_add (hsumcut (n + 1) s hs) (summable_of_ne_finset_zero
        (s := {n + 1}) (by intro m hm; simp at hm; simp [hm])), tsum_ite_eq]
      ring
  have hB : ∀ n, coefficients f (n + 1) = c (n + 1) := by
    intro n
    show limUnder atTop (fun x : ℝ => ((n : ℂ) + 1) ^ (x : ℂ) * seriesResidual f n x) = c (n + 1)
    have ht := LSeries.tendsto_cpow_mul_atTop (f := cut n) (n := n)
      (fun m hm => by simp [cut, hm]) (habs n)
    have hcn : cut n (n + 1) = c (n + 1) := by simp [cut]
    rw [hcn] at ht
    apply Tendsto.limUnder_eq
    apply ht.congr'
    filter_upwards [eventually_gt_atTop a] with x hx
    rw [hA n (x : ℂ) (by simpa using hx)]
  intro s hs
  have hterm : term (coefficients f) s = term c s := by
    funext m
    rcases m with _ | k
    · simp
    · simp only [term, Nat.succ_ne_zero, if_false, hB k]
  unfold LSeriesHasSum
  rw [hterm]
  exact hc s hs
