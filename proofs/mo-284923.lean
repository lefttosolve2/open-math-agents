import OMAStatements.S_mo_284923
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_284923

theorem OMA.solution : type_of% @OMA.S_mo_284923.main := by
  intro m hm _ H S hoff hcol gap r hr i j
  have persist (k : ℤ × ℤ) (hz : IsZero ((S.page 2).X k)) : IsZero ((S.page r hr).X k) := by
    induction r, hr using Int.le_induction with
    | base => exact hz
    | succ n hn ih =>
      apply IsZero.of_iso _ (S.iso n (n+1) k).symm
      exact ((S.page n hn).sc k).isZero_homology_of_isZero_X₂ ih
  by_cases rel : (Shape r).Rel i j
  · change i + (r, 1-r) = j at rel
    subst j
    by_cases hi : i.1 ≠ 0 ∧ i.1 ≠ m
    · exact (persist i (hoff i hi)).eq_of_src _ _
    by_cases hj : i.1+r ≠ 0 ∧ i.1+r ≠ m
    · exact (persist _ (hoff _ hj)).eq_of_tgt _ _
    have h0 : i.1 = 0 := by omega
    have he : r = m := by omega
    rcases i with ⟨p,q⟩
    change p = 0 at h0
    subst p
    rcases gap q with h | h
    · exact (persist _ (h.of_iso (hcol 0 q (Or.inl rfl)).some)).eq_of_src _ _
    · have e : ((0,q) : ℤ × ℤ) + (r,1-r) = (m,q+1-m) := by ext <;> simp [he] <;> omega
      rw [e]
      exact (persist _ (h.of_iso (hcol m _ (Or.inr rfl)).some)).eq_of_tgt _ _
  · exact (S.page r hr).shape i j rel
