import OMAStatements.S_mo_46950

namespace OMA.Mo46950

open S_mo_46950 MonoidAlgebra
open scoped TensorProduct

section
variable {K B : Type*} [CommRing K] [Ring B] [Bialgebra K B]

def germ (p : Ideal K) [p.IsPrime] : Con (GroupLike K B) where
  r x y := ∃ s : K, s ∉ p ∧ s • x.val = s • y.val
  iseqv := by
    constructor
    · intro x
      exact ⟨1, Ideal.IsPrime.one_notMem inferInstance, rfl⟩
    · rintro x y ⟨s, hs, h⟩
      exact ⟨s, hs, h.symm⟩
    · rintro x y z ⟨s, hs, h⟩ ⟨t, ht, h'⟩
      refine ⟨s * t, fun hst => (Ideal.IsPrime.mem_or_mem inferInstance hst).elim hs ht, ?_⟩
      calc
        (s * t) • x.val = t • (s • x.val) := by rw [mul_comm, mul_smul]
        _ = t • (s • y.val) := by rw [h]
        _ = s • (t • y.val) := by rw [← mul_smul, ← mul_smul, mul_comm]
        _ = (s * t) • z.val := by rw [h', mul_smul]
  mul' := by
    rintro a b c d ⟨s, hs, h⟩ ⟨t, ht, h'⟩
    refine ⟨s * t, fun hst => (Ideal.IsPrime.mem_or_mem inferInstance hst).elim hs ht, ?_⟩
    change (s * t) • (a.val * c.val) = (s * t) • (b.val * d.val)
    calc
      _ = (s • a.val) * (t • c.val) := by rw [smul_mul_assoc, mul_smul_comm, mul_smul]
      _ = (s • b.val) * (t • d.val) := by rw [h, h']
      _ = _ := by rw [smul_mul_assoc, mul_smul_comm, mul_smul]

noncomputable def pairCoeff {G : Type*} (g h : G) :
    MonoidAlgebra K G ⊗[K] MonoidAlgebra K G →ₗ[K] K :=
  let ev (i : G) := (Finsupp.lapply i).comp (coeffLinearEquiv K (S := K)).toLinearMap
  (TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map (ev g) (ev h))

lemma pairCoeff_tmul {G : Type*} (g h : G) (x y : MonoidAlgebra K G) :
    pairCoeff g h (x ⊗ₜ[K] y) = x.coeff g * y.coeff h := rfl

lemma pairCoeff_comul {G : Type*} [DecidableEq G] (g h : G) (x : MonoidAlgebra K G) :
    pairCoeff g h (Coalgebra.comul (R := K) x) = if g = h then x.coeff g else 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, coeff_add, Finsupp.add_apply]
    split <;> simp_all
  | single k a =>
    rw [comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul,
      lsingle_apply, lsingle_apply, pairCoeff_tmul]
    by_cases e : g = h
    · subst h
      by_cases f : g = k <;> simp [f]
    · by_cases f : g = k
      · subst k
        simp [e, Ne.symm e]
      · simp [Finsupp.single_apply, e, f]

lemma scale_single {G : Type*} [Group G] (p : Ideal K) [p.IsPrime]
    (x : MonoidAlgebra K G) (h : IsGroupLikeElem K x) :
    ∃ g : G, ∃ s : K, s ∉ p ∧ s • x = s • single g 1 := by
  classical
  have hc (g k : G) : (if g = k then x.coeff g else 0) = x.coeff g * x.coeff k := by
    rw [← pairCoeff_comul, h.comul_eq_tmul_self, pairCoeff_tmul]
  obtain ⟨g, hg⟩ : ∃ g, x.coeff g ∉ p := by
    by_contra! hn
    have hx : Coalgebra.counit (R := K) x ∈ p := by
      have hs : (∑ i ∈ x.coeff.support, single i (x.coeff i)) = x := sum_coeff_single x
      rw [← hs, map_sum]
      exact p.sum_mem fun i hi => by simpa using hn i
    rw [h.counit_eq_one] at hx
    exact Ideal.IsPrime.one_notMem inferInstance hx
  refine ⟨g, x.coeff g, hg, ?_⟩
  apply coeff_injective
  ext k
  have hh := hc g k
  by_cases e : g = k
  · subst k
    simpa [Finsupp.single_apply, smul_eq_mul] using hh.symm
  · simpa [Finsupp.single_apply, Ne.symm e, smul_eq_mul, e] using hh.symm

noncomputable def recover {G : Type*} [Group G] (p : Ideal K) [p.IsPrime]
    (b : BialgEquiv K (MonoidAlgebra K G) B) : G ≃* (germ (B := B) p).Quotient := by
  classical
  let f : G →* GroupLike K B :=
    { toFun := fun g => ⟨b (single g 1), (MonoidAlgebra.isGroupLikeElem_single_one g).map b.toBialgHom⟩
      map_one' := by apply GroupLike.val_injective; change b (single 1 1) = 1; simp [← MonoidAlgebra.one_def]
      map_mul' := by
        intro g h
        apply GroupLike.val_injective
        change b (single (g * h) 1) = b (single g 1) * b (single h 1)
        rw [← map_mul, single_mul_single, one_mul] }
  refine MulEquiv.ofBijective ((germ p).mk'.comp f) ⟨?_, ?_⟩
  · intro g h heq
    change (germ p).mk' (f g) = (germ p).mk' (f h) at heq
    obtain ⟨s, hs, he⟩ : germ p (f g) (f h) := Quotient.exact heq
    change s • b (single g 1) = s • b (single h 1) at he
    rw [← map_smul b, ← map_smul b] at he
    have hc := congrArg (fun x : MonoidAlgebra K G => x.coeff g) (b.injective he)
    by_contra hne
    have hz : s = 0 := by simpa [Finsupp.single_apply, hne, smul_eq_mul] using hc
    exact hs (hz.symm ▸ p.zero_mem)
  · intro q
    refine Quotient.inductionOn q ?_
    intro x
    obtain ⟨g, s, hs, he⟩ := scale_single p (b.symm x.val) (x.isGroupLikeElem_val.map b.symm.toBialgHom)
    refine ⟨g, Quotient.sound ?_⟩
    refine ⟨s, hs, ?_⟩
    change s • b (single g 1) = s • x.val
    rw [← map_smul b, ← he, map_smul, b.apply_symm_apply]

end

universe u v w

lemma construction : GroupRingConstruction.{u, v, w} := by
  classical
  intro R _ I _
  rcases subsingleton_or_nontrivial R with h | h
  · refine ⟨fun _ => RingCat.of (ULift.{max v w} R), ?_⟩
    intro G _ A hA
    let hM : Subsingleton (MonoidAlgebra R ((i : I) → G i)) :=
      ⟨fun x y => coeff_injective (Subsingleton.elim _ _)⟩
    change Nonempty (ULift.{max v w} R ≃+* MonoidAlgebra R ((i : I) → G i))
    refine ⟨?_⟩
    exact {
      toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _ }
  · let K := ↥(Subring.center R)
    have : Nontrivial K := ⟨⟨0, 1, fun he => zero_ne_one (congrArg Subtype.val he)⟩⟩
    obtain ⟨p, hp⟩ := Ideal.exists_maximal K
    have : p.IsPrime := hp.isPrime
    let M := fun A : EnrichedRing.{u, max u w} R =>
      letI := A.2.2
      (germ (B := CoefficientCentralizer A.2.1) p).Quotient
    let mMonoid (A : EnrichedRing.{u, max u w} R) : Monoid (M A) := by
      let := A.2.2
      exact inferInstanceAs (Monoid (germ (B := CoefficientCentralizer A.2.1) p).Quotient)
    refine ⟨fun A => RingCat.of (MonoidAlgebra R ((i : I) → M (A i))), ?_⟩
    intro G _ A hA
    have e (i : I) : Nonempty (G i ≃* M (A i)) := by
      let := (A i).2.2
      obtain ⟨_, b, _, _⟩ := hA i
      exact ⟨recover p b⟩
    exact ⟨MonoidAlgebra.mapDomainRingEquiv R (MulEquiv.piCongrRight fun i => (e i).some.symm)⟩

end OMA.Mo46950

theorem OMA.solution : type_of% @OMA.S_mo_46950.main := by
  exact OMA.Mo46950.construction
