import OMAStatements.S_arxiv_2509_25938
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25938.main := by
  intro n R _ _ Q₂ _ u C X P hP hPC hXP a0 ha0
  classical
  by_contra ha0C
  let SX := X.support.filter (fun a => a - a0 ∈ C)
  have hne : SX.Nonempty := ⟨a0, Finset.mem_filter.mpr ⟨ha0, by simp [C.zero_mem]⟩⟩
  set as := SX.max' hne with has
  have hasmem := Finset.mem_filter.mp (SX.max'_mem hne)
  have hPne : P.support.Nonempty := Finsupp.support_nonempty_iff.mpr hP
  set bs := P.support.max' hPne with hbs
  have hbsmem : bs ∈ P.support := P.support.max'_mem hPne
  have hbsC : bs ∈ C := hPC _ hbsmem
  set k := as + bs with hk
  have hcoef : OMA.S_arxiv_2509_25938.productCoeff Q₂ u X P k =
      X as * P bs * (↑(u ^ (∑ i, ∑ j, ofLex as i * Q₂ i j * ofLex (k - as) j)) : R) := by
    unfold OMA.S_arxiv_2509_25938.productCoeff
    rw [Finset.sum_eq_single as]
    · rw [show k - as = bs by rw [hk]; abel]
    · intro b hb hbne
      by_contra hnz
      have hPkb : k - b ∈ P.support := by
        rw [Finsupp.mem_support_iff]
        intro h0
        apply hnz
        rw [h0, mul_zero, zero_mul]
      have hC1 : k - b ∈ C := hPC _ hPkb
      have hbC : b - a0 ∈ C := by
        have : b - a0 = (as - a0) + bs - (k - b) := by rw [hk]; abel
        rw [this]
        exact C.sub_mem (C.add_mem hasmem.2 hbsC) hC1
      have hb_le : b ≤ as := SX.le_max' b (Finset.mem_filter.mpr ⟨hb, hbC⟩)
      have hkb_le : k - b ≤ bs := P.support.le_max' _ hPkb
      have : as ≤ b := by
        rw [hk, sub_le_iff_le_add, add_comm bs b] at hkb_le
        exact le_of_add_le_add_right hkb_le
      exact hbne (le_antisymm hb_le this)
    · intro hnot
      exact absurd hasmem.1 hnot
  have hnz : OMA.S_arxiv_2509_25938.productCoeff Q₂ u X P k ≠ 0 := by
    rw [hcoef]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (Units.ne_zero _)
    · exact Finsupp.mem_support_iff.mp hasmem.1
    · exact Finsupp.mem_support_iff.mp hbsmem
  have hkC := hXP k hnz
  apply ha0C
  have : a0 = k - ((as - a0) + bs) := by rw [hk]; abel
  rw [this]
  exact C.sub_mem hkC (C.add_mem hasmem.2 hbsC)
