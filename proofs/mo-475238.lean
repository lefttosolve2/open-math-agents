import OMAStatements.S_mo_475238

open scoped TensorProduct
open OMA.S_mo_475238

namespace OMA.S_mo_475238

private theorem frobeniusPower_map {A B : Type*} [CommRing A] [CommRing B]
    (p : ℕ) [ExpChar A p] [ExpChar B p] (f : A →+* B) (J : Ideal A) :
    (frobeniusPower p J).map f = frobeniusPower p (J.map f) := by
  simp only [frobeniusPower, Ideal.map_map, f.frobenius_comm p]

private theorem flat_frobenius_atPrime {A : Type*} [CommRing A] (p : ℕ) [Fact p.Prime]
    [CharP A p] (Q : Ideal A) [Q.IsPrime] [CharP (Localization.AtPrime Q) p]
    (hFlat : (frobenius A p).Flat) :
    (frobenius (Localization.AtPrime Q) p).Flat := by
  have hQ : Q = Q.comap (frobenius A p) := by
    ext x
    change x ∈ Q ↔ x ^ p ∈ Q
    exact ⟨fun hx ↦ Q.pow_mem_of_mem hx p (Fact.out : p.Prime).pos,
      fun hx ↦ ‹Q.IsPrime›.mem_of_pow_mem p hx⟩
  have hLoc : Localization.localRingHom Q Q (frobenius A p) hQ =
      frobenius (Localization.AtPrime Q) p := by
    apply IsLocalization.ringHom_ext Q.primeCompl
    apply RingHom.ext
    intro x
    exact (Localization.localRingHom_to_map Q Q (frobenius A p) hQ x).trans
      ((algebraMap A (Localization.AtPrime Q)).map_frobenius p x)
  exact hLoc ▸ hFlat.localRingHom Q Q hQ

private theorem mem_map_of_mul_mem_flat {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Flat A B] (Q : Ideal A) [Q.IsPrime]
    {s : A} (hs : s ∉ Q) {x : B}
    (hx : algebraMap A B s * x ∈ Q.map (algebraMap A B)) :
    x ∈ Q.map (algebraMap A B) := by
  let f := LinearMap.lsmul A (A ⧸ Q) s
  have hf : Function.Injective f := by
    change Function.Injective (fun z : A ⧸ Q ↦ Ideal.Quotient.mk Q s * z)
    exact mul_right_injective₀ (fun h ↦ hs (Ideal.Quotient.eq_zero_iff_mem.mp h))
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B Q
  have hTensor : f.lTensor B (e (Ideal.Quotient.mk _ x)) = f.lTensor B 0 := by
    apply e.symm.injective
    rw [map_zero, map_zero]
    have hfOne : f 1 = Ideal.Quotient.mk Q s := by
      change s • (1 : A ⧸ Q) = Ideal.Quotient.mk Q s
      rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]
    change e.symm (f.lTensor B (x ⊗ₜ[A] (1 : A ⧸ Q))) = 0
    rw [LinearMap.lTensor_tmul, hfOne]
    change Ideal.Quotient.mk (Q.map (algebraMap A B)) (s • x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa [Algebra.smul_def] using hx)
  have hz := Module.Flat.lTensor_preserves_injective_linearMap f hf hTensor
  exact Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (hz.trans e.map_zero.symm))

private theorem map_colon_localization {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (M : Submonoid A) [IsLocalization M B] (I J : Ideal A) (hI : I.FG) :
    (J.colon (I : Set A)).map (algebraMap A B) =
      (J.map (algebraMap A B)).colon (I.map (algebraMap A B) : Set B) := by
  let f := algebraMap A B
  change (J.colon (I : Set A)).map f = (J.map f).colon (I.map f : Set B)
  apply le_antisymm
  · change (J.colon (I : Set A)).map f ≤
      (J.map f).colon (Ideal.span (f '' (I : Set A)) : Set B)
    rw [Ideal.colon_span, Ideal.map_le_iff_le_comap]
    intro x hx
    apply Submodule.mem_colon.mpr
    rintro _ ⟨y, hy, rfl⟩
    change f x * f y ∈ J.map f
    rw [← map_mul]
    exact Ideal.mem_map_of_mem f (Submodule.mem_colon.mp hx y hy)
  · intro z hz
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
    rw [IsLocalization.mk'_mem_iff] at hz ⊢
    obtain ⟨F, hF⟩ := hI
    have hclear (y : A) (hy : y ∈ I) : ∃ t ∈ M, t * (x * y) ∈ J := by
      apply (IsLocalization.algebraMap_mem_map_algebraMap_iff M B J (x * y)).mp
      rw [map_mul]
      exact Submodule.mem_colon.mp hz (f y) (Ideal.mem_map_of_mem f hy)
    have hcommon (G : Finset A) (hG : ∀ y ∈ G, y ∈ I) :
        ∃ t : M, ∀ y ∈ G, ((t : A) * x) * y ∈ J := by
      classical
      induction G using Finset.induction_on with
      | empty => exact ⟨1, by simp⟩
      | @insert y G hy ih =>
        obtain ⟨t, ht⟩ := ih (fun a ha ↦ hG a (Finset.mem_insert_of_mem ha))
        obtain ⟨u, hu, huy⟩ := hclear y (hG y (Finset.mem_insert_self y G))
        refine ⟨t * ⟨u, hu⟩, fun a ha ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha
        · simpa [mul_assoc] using J.mul_mem_left (t : A) huy
        · simpa [mul_comm, mul_left_comm, mul_assoc] using J.mul_mem_left u (ht a ha)
    obtain ⟨t, ht⟩ := hcommon F (fun y hy ↦
      hF ▸ Ideal.subset_span (show y ∈ (F : Set A) from hy))
    refine (IsLocalization.algebraMap_mem_map_algebraMap_iff M B
      (J.colon (I : Set A)) x).mpr ⟨t, t.property, ?_⟩
    rw [← hF, Ideal.colon_span]
    exact Submodule.mem_colon.mpr ht

end OMA.S_mo_475238

theorem OMA.solution : type_of% @OMA.S_mo_475238.main := by
  intro p hp localFedder S _ _ _ _ hFlat I Q _ hIQ
  let S_Q := Localization.AtPrime Q
  let f := algebraMap S S_Q
  let : CharP S_Q p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast f p, CharP.cast_eq_zero S p, map_zero])
  have hIProper : I.map f ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal S_Q).ne_top (by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := Q)]
      exact Ideal.map_mono hIQ)
  have hLocal := localFedder S_Q (flat_frobenius_atPrime p Q hFlat) (I.map f) hIProper
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := Q),
    ← frobeniusPower_map p f, ← frobeniusPower_map p f,
    ← map_colon_localization Q.primeCompl I (frobeniusPower p I)
      (IsNoetherian.noetherian I)] at hLocal
  refine hLocal.trans (not_congr ?_)
  refine ⟨?_, Ideal.map_mono⟩
  intro h x hx
  obtain ⟨s, hs, hsx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl S_Q
    (frobeniusPower p Q) x).mp (h (Ideal.mem_map_of_mem f hx))
  exact @mem_map_of_mul_mem_flat S S _ _ (frobenius S p).toAlgebra hFlat Q _ s hs x
    ((frobeniusPower p Q).mem_of_dvd (mul_dvd_mul_right (dvd_pow_self s hp.out.ne_zero) x) hsx)
