import OMAReductions.R_Green85_green_85_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Green85_green_85_R1_H1_R1.H2 := by
  intro N S hs
  have hfst : (S : Set (ℕ × ℕ)).MapsTo Prod.fst (Finset.range N) :=
    fun _ hx => (Finset.mem_product.mp (hs hx)).1
  rw [Finset.card_eq_sum_card_fiberwise hfst]
  apply Finset.sum_congr rfl
  intro i hi
  symm
  apply Finset.card_bij (fun j _ => (i,j))
  · intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩
  · intro j _ k _ h
    exact congrArg Prod.snd h
  · rintro ⟨a,b⟩ hab
    obtain ⟨hm,rfl⟩ := Finset.mem_filter.mp hab
    refine ⟨b, Finset.mem_filter.mpr ⟨?_, hm⟩, rfl⟩
    exact (Finset.mem_product.mp (hs hm)).2
