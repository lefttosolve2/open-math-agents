import OMAStatements.S_mo_218884

open OMA.S_mo_218884
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_218884.main := by
  intro n r a b hr hab hcover
  have hsub : Set.Icc (-r) r ⊆ ⋃ i, Set.Icc (a i) (b i) := by
    intro x hx
    rw [Set.mem_iUnion]
    have hx' : x^2 + 0^2 ≤ r^2 := by
      nlinarith [hr, hx.1, hx.2]
    simpa using hcover x 0 hx'
  have hfin : volume (⋃ i, Set.Icc (a i) (b i)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_
      (measure_iUnion_fintype_le volume (fun i => Set.Icc (a i) (b i)))
    rw [ENNReal.sum_ne_top]
    intro i _
    exact measure_Icc_lt_top.ne
  have hmono : volume.real (Set.Icc (-r) r) ≤
      volume.real (⋃ i, Set.Icc (a i) (b i)) :=
    measureReal_mono hsub hfin
  have hunion : volume.real (⋃ i, Set.Icc (a i) (b i)) ≤
      ∑ i, volume.real (Set.Icc (a i) (b i)) :=
    measureReal_iUnion_fintype_le (fun i => Set.Icc (a i) (b i))
  have hleft : volume.real (Set.Icc (-r) r) = 2 * r := by
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hright : (∑ i, volume.real (Set.Icc (a i) (b i))) =
      ∑ i, (b i - a i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.volume_real_Icc_of_le (hab i)]
  calc
    2 * r = volume.real (Set.Icc (-r) r) := hleft.symm
    _ ≤ volume.real (⋃ i, Set.Icc (a i) (b i)) := hmono
    _ ≤ ∑ i, volume.real (Set.Icc (a i) (b i)) := hunion
    _ = ∑ i, (b i - a i) := hright
