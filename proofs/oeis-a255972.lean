import OMAStatements.S_oeis_a255972
open OMA.S_oeis_a255972

theorem B4a255972_inv (hb : Set.BijOn a251604 (Set.Ioi 0) (Set.Ioi 0)) (m : ℕ) (hm : 0 < m) :
    a255972 (a251604 m) = m := by
  have : {x : ℕ | 0 < x ∧ a251604 x = a251604 m} = {m} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hxm⟩
      exact hb.injOn (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hm) hxm
    · rintro rfl; exact ⟨hm, rfl⟩
  unfold a255972
  rw [this, csInf_singleton]

theorem OMA.solution : type_of% @OMA.S_oeis_a255972.main := by
  intro hb n hn
  obtain ⟨m, hm, hmn⟩ := hb.surjOn (Set.mem_Ioi.2 hn)
  have hm' : 0 < m := hm
  subst hmn
  have h1 := B4a255972_inv hb m hm'
  refine ⟨?_, ?_, B4a255972_inv hb _ (Set.mem_Ioi.1 (hb.mapsTo (Set.mem_Ioi.2 hm')))⟩
  · rw [h1]; exact hm'
  · rw [h1]
