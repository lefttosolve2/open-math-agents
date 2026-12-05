import OMAStatements.S_mo_343379
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_343379.main := by
  intro n f
  classical
  constructor
  · intro h
    have hinj : Function.Injective f := by
      intro a b hab
      by_contra hne
      have ha : a ∈ (Finset.univ : Finset (Fin n)).filter (fun x => f x = f a) := by
        simp [hab]
      have hb : b ∈ (Finset.univ : Finset (Fin n)).filter (fun x => f x = f a) := by
        simp [hab]
      have hcard : ((Finset.univ : Finset (Fin n)).filter (fun x => f x = f a)).card ≤ 1 := h (f a)
      have hsub : ({a, b} : Finset (Fin n)) ⊆ (Finset.univ : Finset (Fin n)).filter (fun x => f x = f a) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hb
      have htwo : ({a, b} : Finset (Fin n)).card = 2 := by
        simp [hne]
      have hle := Finset.card_le_card hsub
      omega
    exact (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, rfl⟩
  · intro hb y
    have hsurj : Function.Surjective f := hb.2
    have hy := hsurj y
    obtain ⟨x, rfl⟩ := hy
    have hsingle : ((Finset.univ : Finset (Fin n)).filter (fun z => f z = f x)) = {x} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hz
        have hz' : z = x := hb.1 hz
        exact hz'
      · intro hz
        simpa [hz]
    simp [hsingle]
