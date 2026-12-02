import OMAStatements.S_mo_103625
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

-- Problem: the action (x, y) ↦ (x/2, 2y) on ℝ² ∖ 0 (MathOverflow 103625)
-- Credit: @yhay81
-- Wandering: near p = (a, b) with a ≠ 0 take the window 3|a|/4 < |x| < 5|a|/4; F n scales |x| by
-- 2^-n, so the window meets its image only for n = 0 (same with y when a = 0).
-- Not properly discontinuous: (1, 2^-n) → (1, 0) and F n (1, 2^-n) = (2^-n, 1) → (0, 1).

namespace OMA.P103625

open OMA.S_mo_103625

theorem zpow_window (n : ℤ) (h1 : (3 : ℝ) / 5 < (2 : ℝ) ^ n) (h2 : (2 : ℝ) ^ n < 5 / 3) :
    n = 0 := by
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith
  · exact hn
  · have : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ n :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith

theorem wandering (p : ℝ × ℝ) (hp : p ≠ 0) : ∃ U ∈ nhds p,
    {n : ℤ | ∃ z ∈ U, z ≠ 0 ∧ F n z ∈ U}.Finite := by
  by_cases ha : p.1 ≠ 0
  · have hpa : 0 < |p.1| := abs_pos.2 ha
    refine ⟨{z | |p.1| * (3 / 4) < |z.1| ∧ |z.1| < |p.1| * (5 / 4)}, ?_, ?_⟩
    · apply IsOpen.mem_nhds
      · exact (isOpen_lt (g := fun z : ℝ × ℝ => |z.1|) continuous_const (by fun_prop)).inter
          (isOpen_lt (f := fun z : ℝ × ℝ => |z.1|) (by fun_prop) continuous_const)
      · constructor <;> nlinarith
    · apply Set.Finite.subset (Set.finite_singleton (0 : ℤ))
      rintro n ⟨z, ⟨hz1, hz2⟩, _, hF1, hF2⟩
      simp only [F, abs_div] at hF1 hF2
      have ht : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
      rw [abs_of_pos ht] at hF1 hF2
      rw [lt_div_iff₀ ht] at hF1
      rw [div_lt_iff₀ ht] at hF2
      exact zpow_window n (by nlinarith) (by nlinarith)
  · push Not at ha
    have hb : p.2 ≠ 0 := by
      intro hb; exact hp (Prod.ext ha hb)
    have hpb : 0 < |p.2| := abs_pos.2 hb
    refine ⟨{z | |p.2| * (3 / 4) < |z.2| ∧ |z.2| < |p.2| * (5 / 4)}, ?_, ?_⟩
    · apply IsOpen.mem_nhds
      · exact (isOpen_lt (g := fun z : ℝ × ℝ => |z.2|) continuous_const (by fun_prop)).inter
          (isOpen_lt (f := fun z : ℝ × ℝ => |z.2|) (by fun_prop) continuous_const)
      · constructor <;> nlinarith
    · apply Set.Finite.subset (Set.finite_singleton (0 : ℤ))
      rintro n ⟨z, ⟨hz1, hz2⟩, _, hF1, hF2⟩
      simp only [F, abs_mul] at hF1 hF2
      have ht : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
      rw [abs_of_pos ht] at hF1 hF2
      exact zpow_window n (by nlinarith) (by nlinarith)

theorem notPD : ∀ U ∈ nhds ((1 : ℝ), (0 : ℝ)), ∀ V ∈ nhds ((0 : ℝ), (1 : ℝ)),
    {n : ℤ | ∃ z ∈ U, z ≠ 0 ∧ F n z ∈ V}.Infinite := by
  intro U hU V hV
  have hs : Filter.Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h1 : Filter.Tendsto (fun n : ℕ => ((1 : ℝ), ((2 : ℝ) ^ n)⁻¹)) Filter.atTop
      (nhds ((1 : ℝ), (0 : ℝ))) := tendsto_const_nhds.prodMk_nhds hs
  have h2 : Filter.Tendsto (fun n : ℕ => (((2 : ℝ) ^ n)⁻¹, (1 : ℝ))) Filter.atTop
      (nhds ((0 : ℝ), (1 : ℝ))) := hs.prodMk_nhds tendsto_const_nhds
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((h1.eventually hU).and (h2.eventually hV))
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨((max N (a.toNat + 1) : ℕ) : ℤ), ?_, by omega⟩
  obtain ⟨hu, hv⟩ := hN (max N (a.toNat + 1)) (le_max_left _ _)
  refine ⟨_, hu, ?_, ?_⟩
  · intro h; have := congrArg Prod.fst h; simp at this
  · have : (2 : ℝ) ^ (max N (a.toNat + 1)) ≠ 0 := by positivity
    have e : F ((max N (a.toNat + 1) : ℕ) : ℤ) ((1 : ℝ), ((2 : ℝ) ^ (max N (a.toNat + 1)))⁻¹) =
        (((2 : ℝ) ^ (max N (a.toNat + 1)))⁻¹, (1 : ℝ)) := by
      simp only [F, zpow_natCast]
      ext
      · simp
      · simp [this]
    rw [e]; exact hv

end OMA.P103625

open OMA.P103625 in
theorem OMA.solution : type_of% @OMA.S_mo_103625.main :=
  ⟨wandering, (1, 0), (0, 1), by simp, by simp, notPD⟩
