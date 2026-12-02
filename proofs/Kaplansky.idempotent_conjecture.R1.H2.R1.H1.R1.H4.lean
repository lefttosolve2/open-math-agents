import OMAReductions.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.KapH4W

open Cardinal

lemma embed (F : Type) [Field F] [CharZero F] (hF : #F ≤ ℵ₀) : Nonempty (F →+* ℂ) := by
  let P := MvPolynomial ℝ F
  let Q := FractionRing P
  let L := AlgebraicClosure Q
  let ι' : P →+* L := (algebraMap Q L).comp (algebraMap P Q)
  have hι' : Function.Injective ι' :=
    (algebraMap Q L).injective.comp (IsFractionRing.injective P Q)
  let ι : F →+* L := ι'.comp MvPolynomial.C
  have hι : Function.Injective ι := ι.injective
  have : CharZero L := charZero_of_injective_ringHom hι
  have hle : #L ≤ 𝔠 := by
    have h1 : #L ≤ max #Q ℵ₀ := Algebra.IsAlgebraic.cardinalMk_le_max Q L
    have h2 : #Q ≤ #P := IsLocalization.cardinalMk_le (nonZeroDivisors P)
    have h3 : #P ≤ #F ⊔ #ℝ ⊔ ℵ₀ := MvPolynomial.cardinalMk_le_max
    rw [Cardinal.mk_real] at h3
    have ha : ℵ₀ ≤ 𝔠 := Cardinal.aleph0_le_continuum
    refine h1.trans (max_le (h2.trans (h3.trans ?_)) ha)
    exact max_le (max_le (hF.trans ha) le_rfl) ha
  have hge : 𝔠 ≤ #L := by
    rw [← Cardinal.mk_real]
    exact Cardinal.mk_le_of_injective (f := fun r : ℝ => ι' (MvPolynomial.X r))
      (hι'.comp (MvPolynomial.X_injective))
  have heq : #L = #ℂ := by rw [Cardinal.mk_complex]; exact le_antisymm hle hge
  have hlt : ℵ₀ < #L := by rw [heq, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hlt (Cardinal.eq.mp heq)
  exact ⟨e.toRingHom.comp ι⟩

lemma map_inj {R S G : Type} [Semiring R] [Semiring S] [Monoid G] (f : R →+* S)
    (hf : Function.Injective f) : Function.Injective (MonoidAlgebra.mapRingHom G f) := by
  intro x y h
  ext g
  apply hf
  have := congrArg (fun z => z.coeff g) h
  simpa using this

lemma descend (G : Type) [Group G]
    (hC : ∀ e : MonoidAlgebra ℂ G, IsIdempotentElem e → e = 0 ∨ e = 1)
    (K : Type) [Field K] [CharZero K] (a : MonoidAlgebra K G) (ha : IsIdempotentElem a) :
    a = 0 ∨ a = 1 := by
  classical
  let S : Finset K := a.coeff.support.image a.coeff
  let F : Subfield K := Subfield.closure (S : Set K)
  have mem : ∀ g, a.coeff g ∈ F := by
    intro g
    by_cases hg : g ∈ a.coeff.support
    · exact Subfield.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg))
    · rw [Finsupp.notMem_support_iff.mp hg]; exact F.zero_mem
  let a' : MonoidAlgebra F G := MonoidAlgebra.ofCoeff
    (Finsupp.onFinset a.coeff.support (fun g => ⟨a.coeff g, mem g⟩) (by
      intro g hg
      rw [Finsupp.mem_support_iff]
      intro h0
      exact hg (Subtype.ext h0)))
  let j := MonoidAlgebra.mapRingHom G F.subtype
  have hj : Function.Injective j := map_inj _ Subtype.val_injective
  have hja : j a' = a := by
    ext g
    simp [j, a']
  have ha' : IsIdempotentElem a' := by
    apply hj
    rw [map_mul, hja]
    exact ha
  have : CharZero F := inferInstance
  have hF : #F ≤ ℵ₀ := by
    refine (Subfield.cardinalMk_closure_le_max _).trans (max_le ?_ le_rfl)
    exact (Cardinal.lt_aleph0_of_finite _).le
  obtain ⟨φ⟩ := embed F hF
  let k := MonoidAlgebra.mapRingHom G φ
  have hk : Function.Injective k := map_inj _ φ.injective
  rcases hC (k a') (ha'.map k) with h | h
  · left
    rw [← hja, show a' = 0 from hk (h.trans (map_zero k).symm), map_zero]
  · right
    rw [← hja, show a' = 1 from hk (h.trans (map_one k).symm), map_one]

end OMA.KapH4W

theorem OMA.solution : OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1.H4 :=
  fun G _ hC K _ _ a ha => OMA.KapH4W.descend G hC K a ha
