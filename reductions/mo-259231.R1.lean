import OMAStatements.S_mo_259231

/-!
The specialization follows from a Galois realization of the group over `ℚ`.
Evaluate the invariant generators at the conjugates of a primitive element.
Their values descend to `ℚ`, and the specialized polynomial is its minimal polynomial.

The connection with inverse Galois theory was noted by Gregor Kemper in the
comments on https://mathoverflow.net/questions/259231.
-/

-- Credit: @para1lel

namespace OMA.R_mo_259231_R1

open OMA.S_mo_259231 Polynomial

/-- Inverse Galois realization over the rationals. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G],
    ∃ (L : Type) (field : Field L), letI := field
      ∃ (alg : Algebra ℚ L), letI := alg
        ∃ (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L),
          Nonempty (G ≃* (L ≃ₐ[ℚ] L))

/-- A finite extension of `ℚ` has an element of full minimal-polynomial degree. -/
def H2 : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L],
    ∃ x : L, (minpoly ℚ x).natDegree = Module.finrank ℚ L

theorem primitive_element : H2 := by
  intro L _ _ _
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ L
  exact ⟨pb.gen, pb.natDegree_minpoly.trans pb.finrank.symm⟩

private theorem orbitEvaluationInvariant {G : Type*} [Group G]
    {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (e : G ≃* (L ≃ₐ[ℚ] L)) (x : L) (f : MvPolynomial G ℚ)
    (hf : f ∈ regularInvariants G) :
    ∃ a : ℚ, algebraMap ℚ L a = MvPolynomial.aeval (fun t => e t x) f := by
  apply IntermediateField.mem_bot.mp
  apply (IsGalois.mem_bot_iff_fixed _).mpr
  intro σ
  obtain ⟨b, rfl⟩ := e.surjective σ
  change (e b).toAlgHom (MvPolynomial.aeval (fun t => e t x) f) = _
  rw [MvPolynomial.comp_aeval_apply (f := fun t => e t x) (e b).toAlgHom]
  have hpoint : (fun t => (e b).toAlgHom (e t x)) =
      (fun t => e t x) ∘ Equiv.mulLeft b := by
    funext t
    change e b (e t x) = e (b * t) x
    rw [map_mul]
    rfl
  rw [hpoint, ← MvPolynomial.aeval_rename]
  have hb : f ∈ (MvPolynomial.rename (Equiv.mulLeft b)).equalizer
      (AlgHom.id ℚ (MvPolynomial G ℚ)) :=
    (iInf_le (fun t : G => (MvPolynomial.rename (Equiv.mulLeft t)).equalizer
      (AlgHom.id ℚ (MvPolynomial G ℚ))) b) hf
  apply congrArg (MvPolynomial.aeval (fun t => e t x))
  exact (AlgHom.mem_equalizer _ _ _).mp hb

private theorem vietaFin {ι : Type*} [Fintype ι] {L : Type*} [CommRing L]
    (x : ι → L) :
    (∏ i, (X - C (x i))) = X ^ Fintype.card ι +
      ∑ j : Fin (Fintype.card ι), monomial j.rev.val
        ((-1) ^ (j.val + 1) * ((Finset.univ : Finset ι).val.map x).esymm (j.val + 1)) := by
  classical
  let s := (Finset.univ : Finset ι).val.map x
  have hcard : s.card = Fintype.card ι := by simp [s]
  have hprod : (∏ i, (X - C (x i))) = (s.map fun t => X - C t).prod := by
    rw [Finset.prod_eq_multiset_prod]
    simp only [s, Multiset.map_map, Function.comp_def]
  rw [hprod, Multiset.prod_X_sub_X_eq_sum_esymm, hcard, Finset.sum_range_succ', add_comm]
  congr 1
  · have hzero : s.esymm 0 = 1 := by simp [Multiset.esymm]
    simp [hzero]
  · rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, show (-1 : L[X]) = C (-1 : L) by simp,
      ← map_pow, ← map_mul, C_mul_X_pow_eq_monomial]
    rfl

theorem main : H1 → H2 → type_of% @OMA.S_mo_259231.main := by
  classical
  intro realize primitive G _ _ m g hg s hs _
  obtain ⟨L, field, alg, finite, galois, ⟨e₀⟩⟩ := realize (Shrink.{0} G)
  let _ : Field L := field
  let _ : Algebra ℚ L := alg
  let _ : FiniteDimensional ℚ L := finite
  let _ : IsGalois ℚ L := galois
  let e : G ≃* (L ≃ₐ[ℚ] L) := Shrink.mulEquiv.symm.trans e₀
  obtain ⟨x, hx⟩ := primitive L
  let z : G → L := fun i => e i x
  have hgmem (i : Fin m) : g i ∈ regularInvariants G := by
    rw [hg]
    exact Algebra.subset_adjoin (Set.mem_range_self i)
  choose a ha using fun i => orbitEvaluationInvariant e x (g i) (hgmem i)
  have heval (f : MvPolynomial (Fin m) ℚ) :
      algebraMap ℚ L (MvPolynomial.eval a f) = MvPolynomial.aeval z (MvPolynomial.aeval g f) := by
    calc
      _ = MvPolynomial.aeval (fun i => algebraMap ℚ L (a i)) f := by
        exact MvPolynomial.comp_aeval_apply (f := a) (Algebra.ofId ℚ L) f
      _ = MvPolynomial.aeval (fun i => MvPolynomial.aeval z (g i)) f := by
        exact congrArg (fun v => MvPolynomial.aeval v f) (funext ha)
      _ = _ := (MvPolynomial.comp_aeval_apply (f := g) (MvPolynomial.aeval z) f).symm
  refine ⟨a, ?_, ?_⟩
  · intro f hf
    apply (algebraMap ℚ L).injective
    rw [heval, map_zero]
    have hker : MvPolynomial.aeval g f = 0 := hf
    rw [hker, map_zero]
  let p : ℚ[X] := (liftedPolynomial s).map (MvPolynomial.eval a)
  have hpmap : p.map (algebraMap ℚ L) = ∏ i, (X - C (z i)) := by
    rw [vietaFin]
    simp only [p, liftedPolynomial, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_monomial, map_mul, map_pow, map_neg, map_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [heval, ← hs, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have hz1 : z (1 : G) = x := by simp [z]
  have hroot : aeval x p = 0 := by
    change p.eval₂ (algebraMap ℚ L) x = 0
    rw [Polynomial.eval₂_eq_eval_map, hpmap, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : G))
    simp [hz1]
  have hdim : Fintype.card G = Module.finrank ℚ L := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e.toEquiv, IsGalois.card_aut_eq_finrank]
  have hdeg : p.natDegree = (minpoly ℚ x).natDegree := by
    rw [← Polynomial.natDegree_map (p := p) (algebraMap ℚ L), hpmap,
      Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, hx, hdim]
  have hpmonic : p.Monic := by
    apply (Polynomial.monic_map_iff (f := algebraMap ℚ L)).mp
    rw [hpmap]
    exact Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (z i)
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have heq : minpoly ℚ x = p :=
    Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff (minpoly.dvd ℚ x hroot)
      hdeg.le (by rw [(minpoly.monic hint).leadingCoeff, hpmonic.leadingCoeff])
  change Irreducible p
  rw [← heq]
  exact minpoly.irreducible hint

end OMA.R_mo_259231_R1
