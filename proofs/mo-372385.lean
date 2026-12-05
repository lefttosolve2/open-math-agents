import OMAStatements.S_mo_372385

namespace OMA.P_mo_372385

open OMA.S_mo_372385

theorem solution : ∀ (R : Type*) [CommRing R] (I J : Ideal R),
    (((I ⊔ J).IsPrime ↔ (J.map (Ideal.Quotient.mk I)).IsPrime) ∧
      ((I ⊔ J).IsRadical ↔ (J.map (Ideal.Quotient.mk I)).IsRadical)) := by
  intro R _ I J
  set f := Ideal.Quotient.mk I
  have hsurj : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hcomap : Ideal.comap f (J.map f) = I ⊔ J := by
    rw [Ideal.comap_map_of_surjective f hsurj,
      show Ideal.comap f ⊥ = RingHom.ker f from rfl, Ideal.mk_ker, sup_comm]
  have hmem : ∀ x : R, f x ∈ J.map f ↔ x ∈ I ⊔ J := fun x => by
    rw [← Ideal.mem_comap, hcomap]
  constructor
  · constructor
    · intro hP
      refine ⟨?_, ?_⟩
      · intro htop
        apply hP.ne_top
        rw [Ideal.eq_top_iff_one, ← hmem 1, map_one, htop]
        trivial
      · intro a b hab
        obtain ⟨x, rfl⟩ := hsurj a
        obtain ⟨y, rfl⟩ := hsurj b
        rw [← map_mul, hmem] at hab
        rw [hmem, hmem]
        exact hP.mem_or_mem hab
    · intro hP
      rw [← hcomap]
      exact Ideal.comap_isPrime f (J.map f)
  · constructor
    · intro hR a ⟨n, hn⟩
      obtain ⟨x, rfl⟩ := hsurj a
      rw [← map_pow, hmem] at hn
      rw [hmem]
      exact hR ⟨n, hn⟩
    · intro hR x ⟨n, hn⟩
      rw [← hmem]
      apply hR
      refine ⟨n, ?_⟩
      rw [← map_pow, hmem]
      exact hn

end OMA.P_mo_372385

theorem OMA.solution : type_of% @OMA.S_mo_372385.main := OMA.P_mo_372385.solution
