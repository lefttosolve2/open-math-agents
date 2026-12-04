import OMAStatements.S_mo_372385
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_372385.main := by
  intro R _ I J
  have hsurj := Ideal.Quotient.mk_surjective (I := I)
  have hcm : ∀ K : Ideal R, Ideal.comap (Ideal.Quotient.mk I) (K.map (Ideal.Quotient.mk I)) = K ⊔ I := by
    intro K
    rw [Ideal.comap_map_of_surjective' _ hsurj, Ideal.mk_ker]
  have hmap : J.map (Ideal.Quotient.mk I) = (I ⊔ J).map (Ideal.Quotient.mk I) := by
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]
  have hcJ : Ideal.comap (Ideal.Quotient.mk I) (J.map (Ideal.Quotient.mk I)) = I ⊔ J := by
    rw [hcm, sup_comm]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hP
    rw [hmap]
    exact Ideal.map_isPrime_of_surjective hsurj (by rw [Ideal.mk_ker]; exact le_sup_left)
  · intro hP
    rw [← hcJ]
    exact Ideal.IsPrime.comap _
  · intro hrad
    intro x hx
    obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨n, hn⟩ := hx
    have h1 : y ^ n ∈ I ⊔ J := by
      rw [← hcJ, Ideal.mem_comap, map_pow]; exact hn
    have h2 : y ∈ I ⊔ J := hrad ⟨n, h1⟩
    rw [← hcJ, Ideal.mem_comap] at h2
    exact h2
  · intro hrad
    rw [← hcJ]
    exact Ideal.IsRadical.comap (Ideal.Quotient.mk I) hrad
