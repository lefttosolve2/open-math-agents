import OMAReductions.R_Erdos942_erdos_942_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos942_erdos_942_R2.H1 := by
  classical
  rintro ⟨c, hc, hk⟩
  have hT : ∀ k : ℕ, ∃ t : ℕ, ∀ n : ℕ, t ≤ n →
      (Erdos942.erdos_942.h n : ℝ) < (Real.log n) ^ (c + 1 / ((k : ℝ) + 1)) := by
    intro k
    exact eventually_atTop.mp (hk k).1
  have hW : ∀ k : ℕ, ∃ w : ℕ, k + 3 < w ∧
      (Erdos942.erdos_942.h w : ℝ) > (Real.log w) ^ (c - 1 / ((k : ℝ) + 1)) := by
    intro k
    obtain ⟨w, hw, hlt⟩ := (hk k).2.exists_gt (k + 3)
    exact ⟨w, hlt, hw⟩
  choose t ht using hT
  choose w hwk hw using hW
  let U : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup (fun i => t i + w i) + k
  have hmem : ∀ k i, i ≤ k → i ∈ Finset.range (k + 1) := fun k i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  have hUt : ∀ k, t k ≤ U k := fun k =>
    le_trans (le_trans (Nat.le_add_right _ _)
      (Finset.le_sup (f := fun i => t i + w i) (hmem k k le_rfl))) (Nat.le_add_right _ _)
  have hUk : ∀ k, k ≤ U k := fun k => Nat.le_add_left _ _
  have hUw : ∀ k, w k < U (k + 1) := fun k => by
    have : t k + w k ≤ (Finset.range (k + 1 + 1)).sup (fun i => t i + w i) :=
      Finset.le_sup (f := fun i => t i + w i) (hmem (k + 1) k (Nat.le_succ k))
    show w k < (Finset.range (k + 1 + 1)).sup (fun i => t i + w i) + (k + 1)
    omega
  have hUmono : Monotone U := by
    intro a b hab
    show (Finset.range (a + 1)).sup (fun i => t i + w i) + a ≤
      (Finset.range (b + 1)).sup (fun i => t i + w i) + b
    have : (Finset.range (a + 1)).sup (fun i => t i + w i) ≤
        (Finset.range (b + 1)).sup (fun i => t i + w i) :=
      Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hab))
    omega
  let K : ℕ → ℕ := fun n => Nat.findGreatest (fun k => U k ≤ n) n
  refine ⟨c, hc, fun n => 1 / ((K n : ℝ) + 1), ?_, ?_, ?_⟩
  · show (fun n => 1 / ((K n : ℝ) + 1)) =o[atTop] (fun _ => (1 : ℝ))
    rw [Asymptotics.isLittleO_one_iff]
    have hK : Tendsto K atTop atTop := by
      rw [tendsto_atTop]
      intro k
      rw [eventually_atTop]
      refine ⟨U k, fun n hn => ?_⟩
      exact Nat.le_findGreatest (P := fun k => U k ≤ n) ((hUk k).trans hn) hn
    have h1 : Tendsto (fun n => (K n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hK)
    refine h1.inv_tendsto_atTop.congr (fun n => ?_)
    simp [one_div]
  · rw [eventually_atTop]
    refine ⟨U 0, fun n hn => ?_⟩
    have hspec : U (K n) ≤ n :=
      Nat.findGreatest_spec (P := fun k => U k ≤ n) (Nat.zero_le _) hn
    exact ht (K n) n ((hUt (K n)).trans hspec)
  · apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    have hKw : K (w B) ≤ B := by
      by_contra hlt
      push_neg at hlt
      have hne : K (w B) ≠ 0 := by omega
      have hspec : U (K (w B)) ≤ w B :=
        Nat.findGreatest_of_ne_zero (P := fun k => U k ≤ w B) rfl hne
      have := hUmono (show B + 1 ≤ K (w B) by omega)
      have := hUw B
      omega
    have hmemS : w B ∈ {n : ℕ | (Erdos942.erdos_942.h n : ℝ) >
        (Real.log n) ^ (c - 1 / ((K n : ℝ) + 1))} := by
      show (Erdos942.erdos_942.h (w B) : ℝ) >
        (Real.log (w B)) ^ (c - 1 / ((K (w B) : ℝ) + 1))
      have hw3 : (3 : ℝ) ≤ (w B : ℝ) := by
        have := hwk B; exact_mod_cast (show 3 ≤ w B by omega)
      have hlog1 : 1 ≤ Real.log (w B) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        have := Real.exp_one_lt_d9; linarith
      have hKB : (K (w B) : ℝ) + 1 ≤ (B : ℝ) + 1 := by
        have : (K (w B) : ℝ) ≤ B := by exact_mod_cast hKw
        linarith
      have hinv : 1 / ((B : ℝ) + 1) ≤ 1 / ((K (w B) : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hKB
      have hexp : c - 1 / ((K (w B) : ℝ) + 1) ≤ c - 1 / ((B : ℝ) + 1) := by linarith
      exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hlog1 hexp) (hw B)
    have := hB hmemS
    have := hwk B
    omega
