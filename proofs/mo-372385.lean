import OMAStatements.S_mo_372385

namespace Mo372385Proof

private lemma mem_map_mk_iff {R : Type*} [CommRing R] (I J : Ideal R) (x : R) :
    Ideal.Quotient.mk I x ∈ J.map (Ideal.Quotient.mk I) ↔ x ∈ I ⊔ J := by
  have h : Ideal.comap (Ideal.Quotient.mk I) (J.map (Ideal.Quotient.mk I)) = I ⊔ J := by
    rw [Ideal.comap_map_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective J,
      sup_comm]
    have hker : Ideal.comap (Ideal.Quotient.mk I) ⊥ = I := by
      simpa [RingHom.ker] using (Ideal.mk_ker (I := I))
    rw [hker]
  change x ∈ Ideal.comap (Ideal.Quotient.mk I) (J.map (Ideal.Quotient.mk I)) ↔ x ∈ I ⊔ J
  rw [h]

private lemma isPrime_iff_map_mk {R : Type*} [CommRing R] (I J : Ideal R) :
    (I ⊔ J).IsPrime ↔ (J.map (Ideal.Quotient.mk I)).IsPrime := by
  rw [Ideal.isPrime_iff, Ideal.isPrime_iff]
  constructor
  · rintro ⟨hne, hmul⟩
    refine ⟨?_, ?_⟩
    · rw [Ideal.ne_top_iff_one] at hne ⊢
      intro h1
      apply hne
      rw [← mem_map_mk_iff I J 1, map_one]
      exact h1
    · intro a b hab
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_mul, mem_map_mk_iff] at hab
      rcases hmul hab with hx | hy
      · left
        exact (mem_map_mk_iff I J x).mpr hx
      · right
        exact (mem_map_mk_iff I J y).mpr hy
  · rintro ⟨hne, hmul⟩
    refine ⟨?_, ?_⟩
    · rw [Ideal.ne_top_iff_one] at hne ⊢
      intro h1
      apply hne
      have h1' := (mem_map_mk_iff I J 1).mpr h1
      rwa [map_one] at h1'
    · intro x y hxy
      have hxy' :
          Ideal.Quotient.mk I x * Ideal.Quotient.mk I y ∈ J.map (Ideal.Quotient.mk I) := by
        rw [← map_mul]
        exact (mem_map_mk_iff I J (x * y)).mpr hxy
      rcases hmul hxy' with hx | hy
      · left
        exact (mem_map_mk_iff I J x).mp hx
      · right
        exact (mem_map_mk_iff I J y).mp hy

private lemma isRadical_iff_map_mk {R : Type*} [CommRing R] (I J : Ideal R) :
    (I ⊔ J).IsRadical ↔ (J.map (Ideal.Quotient.mk I)).IsRadical := by
  constructor
  · intro hrad a ⟨n, hn⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_pow, mem_map_mk_iff] at hn
    exact (mem_map_mk_iff I J x).mpr (hrad ⟨n, hn⟩)
  · intro hrad x ⟨n, hn⟩
    have hn' : (Ideal.Quotient.mk I x) ^ n ∈ J.map (Ideal.Quotient.mk I) := by
      rw [← map_pow]
      exact (mem_map_mk_iff I J (x ^ n)).mpr hn
    exact (mem_map_mk_iff I J x).mp (hrad ⟨n, hn'⟩)

end Mo372385Proof

theorem OMA.solution : type_of% @OMA.S_mo_372385.main :=
  fun _ _ I J => ⟨Mo372385Proof.isPrime_iff_map_mk I J, Mo372385Proof.isRadical_iff_map_mk I J⟩
