import PairedQuarterGrid

namespace TriLower.LatticeTable
open Fig8 TriLower.TwoUnmatched
open scoped BigOperators
open Finset

private noncomputable def sample (q : Tile) (X Y : ℤ) : ℤ := by
  classical
  exact if gridInside q X Y then 1 else 0

private theorem sample_all {n D : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T)
    {X Y : ℤ} (nx : X%4≠0) (ny : Y%4≠0) (nw : (X+Y)%4≠0) :
    (∑ i, sample (T i) X Y) = sample ⟨0,0,D⟩ X Y := by
  classical
  have enclosing {i : Fin n} (h : gridInside (T i) X Y) : gridInside ⟨0,0,D⟩ X Y := by
    have hull := grid_hull h
    have bd := C.bounded i
    unfold Bounded at bd
    simp [gridInside]
    omega
  by_cases h : gridInside ⟨0,0,D⟩ X Y
  · have host := h
    simp [gridInside] at host
    obtain ⟨i,hi⟩ := grid_cover C host.1 host.2.1 host.2.2
    rw [Finset.sum_eq_single i]
    · simp [sample,h,hi]
    · intro j _ ne
      have no : ¬gridInside (T j) X Y := fun hj => ne (grid_unique C nx ny nw hj hi)
      simp [sample,no]
    · simp
  · have no (i : Fin n) : ¬gridInside (T i) X Y := fun hi => h (enclosing hi)
    simp [sample,h,no]

private def sign (q : Tile) : ℤ := if 0≤q.d then 1 else -1

private noncomputable def col (q : Tile) := Finset.Ico (q.a+min 0 q.d) (q.a+max 0 q.d)

private theorem jump (q : Tile) (c j : ℤ) :
    sample q (4*c+2) (4*j+1) - sample q (4*c+2) (4*j-1) =
      if j=q.b then (if c∈col q then sign q else 0) else 0 := by
  classical
  by_cases ori : 0≤q.d
  · simp only [sample,gridInside,if_pos ori,col,sign,min_eq_left ori,max_eq_right ori,
      add_zero,Finset.mem_Ico]
    split_ifs <;> omega
  · have neg := le_of_not_ge ori
    simp only [sample,gridInside,if_neg ori,col,sign,min_eq_right neg,max_eq_left neg,
      add_zero,Finset.mem_Ico]
    split_ifs <;> omega

private theorem sum_jumps {D : ℕ} (q : Tile) (bound : Bounded D q) :
    (∑ c ∈ Ico (0:ℤ) D, ∑ j ∈ Icc (0:ℤ) D,
      (sample q (4*c+2) (4*j+1) - sample q (4*c+2) (4*j-1))) = q.d := by
  classical
  unfold Bounded at bound
  have row : q.b ∈ Icc (0:ℤ) D := by
    rw [Finset.mem_Icc]
    have h₁ := min_le_left (0:ℤ) q.d
    have h₂ := le_max_left (0:ℤ) q.d
    omega
  have sub : col q ⊆ Ico (0:ℤ) D := by
    intro c hc
    change c ∈ Ico (q.a+min 0 q.d) (q.a+max 0 q.d) at hc
    rw [Finset.mem_Ico] at hc ⊢
    have h := min_le_left (0:ℤ) q.d
    omega
  simp only [jump,Finset.sum_ite_eq',if_pos row]
  rw [←Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub]
  simp only [Finset.sum_const,nsmul_eq_mul,col,Int.card_Ico]
  by_cases h : 0≤q.d
  · simp [sign,h]
  · have neg := le_of_not_ge h
    simp [sign,h,min_eq_right neg,max_eq_left neg]
    omega

/-- In an integral triangular dissection the signed tile widths sum to the
outer side. The horizontal occupancy jump counts the oriented side once in
each of its unit columns. -/
theorem CertifiedTable.signed_sum {n D : ℕ} {T : Fin n → Tile} (C : CertifiedTable D T) :
    ∑ i, (T i).d = (D : ℤ) := by
  classical
  let host : Tile := ⟨0,0,D⟩
  have hb : Bounded D host := by simp [Bounded,host]
  calc
    ∑ i, (T i).d = ∑ i, ∑ c ∈ Ico (0:ℤ) D, ∑ j ∈ Icc (0:ℤ) D,
        (sample (T i) (4*c+2) (4*j+1) - sample (T i) (4*c+2) (4*j-1)) := by
      exact sum_congr rfl (fun i _ => (sum_jumps (T i) (C.bounded i)).symm)
    _ = ∑ c ∈ Ico (0:ℤ) D, ∑ j ∈ Icc (0:ℤ) D,
        (sample host (4*c+2) (4*j+1) - sample host (4*c+2) (4*j-1)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro c hc
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [sum_sub_distrib]
      have up := sample_all C (X:=4*c+2) (Y:=4*j+1) (by omega) (by omega) (by omega)
      have down := sample_all C (X:=4*c+2) (Y:=4*j-1) (by omega) (by omega) (by omega)
      rw [up,down]
    _ = (D:ℤ) := sum_jumps host hb

end TriLower.LatticeTable

#print axioms TriLower.LatticeTable.CertifiedTable.signed_sum
