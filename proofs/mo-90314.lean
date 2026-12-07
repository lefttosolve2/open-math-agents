import OMAStatements.S_mo_90314
import Mathlib
open Real
open Set MeasureTheory
open OMA.S_mo_90314
theorem OMA.solution : type_of% @OMA.S_mo_90314.main := by
  classical
  intro a b c
  have hc : (0 : ℝ) < c+1 := by positivity
  have cells (h : PP a b c) : MeasurableSet (cell h) ∧
      cell h ⊆ univ.pi (fun _ => Set.Icc (0 : ℝ) 1) ∧
      volume (cell h) = ENNReal.ofReal ((1 / (c+1 : ℝ)) ^ (a*b)) := by
    refine ⟨?_, ?_, ?_⟩
    · exact MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ico)
    · intro x hx
      rw [cell, mem_univ_pi] at hx
      rw [mem_univ_pi]
      intro i
      constructor
      · exact le_trans (div_nonneg (by positivity) hc.le) (hx i).1
      · have hn : ((h.1 i).1 : ℝ) + 1 ≤ c+1 := by exact_mod_cast (h.1 i).isLt
        exact le_trans (hx i).2.le ((div_le_one hc).2 hn)
    · rw [cell, volume_pi_Ico]
      have he (i : Grid a b) : (((h.1 i).1 : ℝ) + 1) / (c+1) - (h.1 i).1 / (c+1) = 1 / (c+1) := by ring
      simp_rw [he]
      rw [Finset.prod_const, ← ENNReal.ofReal_pow]
      · simp [Grid, Fintype.card_prod]
      · positivity
  have hd (h k : PP a b c) (hne : h ≠ k) : Disjoint (cell h) (cell k) := by
    rw [disjoint_left]
    intro x hx hy
    rw [cell, mem_univ_pi] at hx hy
    have eqh : h.1 = k.1 := by
      funext i
      apply Fin.ext
      have hx' := hx i
      have hy' := hy i
      have h1 : ((h.1 i).1 : ℝ) < (k.1 i).1 + 1 := by
        have := lt_of_le_of_lt hx'.1 hy'.2
        exact (div_lt_div_iff_of_pos_right hc).1 this
      have h2 : ((k.1 i).1 : ℝ) < (h.1 i).1 + 1 := by
        have := lt_of_le_of_lt hy'.1 hx'.2
        exact (div_lt_div_iff_of_pos_right hc).1 this
      have n1 : (h.1 i).1 < (k.1 i).1 + 1 := mod_cast h1
      have n2 : (k.1 i).1 < (h.1 i).1 + 1 := mod_cast h2
      omega
    exact hne (Subtype.ext eqh)
  let z : PP a b c := ⟨fun _ => 0, by intro i j hi hj; rfl⟩
  have hz : 0 < volume (cell z) := by rw [(cells z).2.2]; positivity
  have sub (h : PP a b c) : cell h ⊆ region a b c := by
    exact subset_iUnion (fun k : PP a b c => cell k) h
  have hp : 0 < volume (region a b c) := lt_of_lt_of_le hz (measure_mono (sub z))
  have hf : volume (region a b c) < ⊤ := by
    apply lt_of_le_of_lt (measure_mono (show region a b c ⊆ univ.pi (fun _ : Grid a b => Set.Icc (0 : ℝ) 1) from ?_))
    · rw [volume_pi, MeasureTheory.Measure.pi_pi]
      simp [volume_Icc]
    · intro x hx
      obtain ⟨h, hh⟩ := mem_iUnion.1 hx
      exact (cells h).2.1 hh
  refine ⟨cells, hd, hp, hf, ?_⟩
  intro h k
  rw [(cells h).2.2, (cells k).2.2]
