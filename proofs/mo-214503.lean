import OMAStatements.S_mo_214503
import Mathlib

/-!
# In how many ways can one extend the zero section of the affine line with a double origin

Source: https://mathoverflow.net/questions/214503
Credit: @marcusbuffett
-/


namespace X214
open CategoryTheory AlgebraicGeometry Set OMA.S_mo_214503

theorem uniq (X : Scheme) (j₀ j₁ : line ⟶ X) [IsOpenImmersion j₀] [IsOpenImmersion j₁]
    (hcov : range j₀ ∪ range j₁ = univ)
    (hdisj : Disjoint (range (generic ≫ origin ≫ j₀)) (range j₁))
    (s : base ⟶ X) (hs : generic ≫ s = generic ≫ origin ≫ j₀) : s = origin ≫ j₀ := by
  let q : Spec (CommRingCat.of ℚ) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ)
  have hη : ∀ x : base, generic q ⤳ x := by
    intro x
    refine (PrimeSpectrum.le_iff_specializes (R := ℤ) (generic q) x).mp ?_
    show Ideal.comap (Int.castRingHom ℚ) (⊥ : Ideal ℚ) ≤ _
    intro a ha
    simp only [Ideal.mem_comap, Ideal.mem_bot, eq_intCast, Int.cast_eq_zero] at ha
    rw [ha]
    exact Ideal.zero_mem _
  have hη2 : s (generic q) = (generic ≫ origin ≫ j₀) q := by
    rw [← hs]
    rfl
  have hsub : range s ⊆ range j₀ := by
    rintro _ ⟨x, rfl⟩
    have hx : s x ∈ range j₀ ∪ range j₁ := by rw [hcov]; trivial
    rcases hx with h | h
    · exact h
    · exfalso
      have h1 : s (generic q) ∈ range j₁ :=
        ((hη x).map s.continuous).mem_open (IsOpenImmersion.isOpen_range j₁) h
      rw [hη2] at h1
      exact Set.disjoint_left.mp hdisj ⟨q, rfl⟩ h1
  let t := IsOpenImmersion.lift j₀ s hsub
  have hts : t ≫ j₀ = s := IsOpenImmersion.lift_fac j₀ s hsub
  have hgt : generic ≫ t = generic ≫ origin := by
    rw [← cancel_mono j₀, Category.assoc, hts, hs, Category.assoc]
  have ht : t = origin := by
    rw [← Spec.map_preimage t] at hgt ⊢
    unfold generic origin at hgt
    unfold origin
    rw [← Spec.map_comp, ← Spec.map_comp] at hgt
    have h2 := Spec.map_injective hgt
    congr 1
    ext x
    · simp [Polynomial.C_eq_intCast]
    · have := congrArg (fun φ => φ.hom Polynomial.X) h2
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        eq_intCast, Int.cast_inj] at this
      exact this
  rw [← hts, ht]

end X214

open CategoryTheory AlgebraicGeometry Set in
theorem OMA.solution : type_of% @OMA.S_mo_214503.main := by
  intro X p j₀ j₁ _ _ hp hcov hdisj
  refine ⟨OMA.S_mo_214503.origin ≫ j₀, ⟨?_, rfl⟩, fun s ⟨_, hs⟩ => X214.uniq X j₀ j₁ hcov hdisj s hs⟩
  rw [Category.assoc, hp]
  unfold OMA.S_mo_214503.origin OMA.S_mo_214503.lineProjection
  rw [← Spec.map_comp]
  convert Spec.map_id (CommRingCat.of ℤ)
  ext a
  simp

