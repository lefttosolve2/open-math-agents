import OMAStatements.S_mo_372385

namespace OMA.P_mo_372385

lemma map_eq {R : Type*} [CommRing R] (I J : Ideal R) :
    (I ⊔ J).map (Ideal.Quotient.mk I) = J.map (Ideal.Quotient.mk I) := by
  rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]

lemma comap_eq {R : Type*} [CommRing R] (I J : Ideal R) :
    (J.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = I ⊔ J := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_comm]

lemma ker_le {R : Type*} [CommRing R] (I J : Ideal R) :
    RingHom.ker (Ideal.Quotient.mk I) ≤ I ⊔ J := by
  rw [Ideal.mk_ker]; exact le_sup_left

end OMA.P_mo_372385

open OMA.P_mo_372385 in
theorem OMA.solution : type_of% @OMA.S_mo_372385.main := by
  intro R _ I J
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← map_eq]
    exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (ker_le I J)
  · rw [← comap_eq]
    exact Ideal.comap_isPrime _ _
  · rw [← map_eq]
    intro x hx
    rw [← Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective (ker_le I J)] at hx
    exact Ideal.map_mono h hx
  · rw [← comap_eq]
    exact h.comap _
