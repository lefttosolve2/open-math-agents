import OMAStatements.S_mo_492722

open OMA.S_mo_492722
open MvPowerSeries TrivSqZeroExt

namespace OMA.P_mo_492722

variable {n : ℕ} {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]

lemma splitSeries (f : MvPowerSeries (Fin n) A) :
    ∃ q : Fin n → MvPowerSeries (Fin n) A,
      (∀ i, constantCoeff (q i) = coeff (Finsupp.single i 1) f) ∧
      f = C (constantCoeff f) + ∑ i, X i * q i := by
  classical
  have existsIndex (d : Fin n →₀ ℕ) (hd : d ≠ 0) : ∃ i, d i ≠ 0 := by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
    exact ⟨i, Finsupp.mem_support_iff.mp hi⟩
  let pick (d : Fin n →₀ ℕ) : Option (Fin n) :=
    if hd : d = 0 then none else some (Classical.choose (existsIndex d hd))
  have hp (d : Fin n →₀ ℕ) (hd : d ≠ 0) :
      ∃ i, pick d = some i ∧ Finsupp.single i 1 ≤ d := by
    refine ⟨Classical.choose (existsIndex d hd), by simp [pick, hd], ?_⟩
    exact Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr
      (Classical.choose_spec (existsIndex d hd)))
  let q (i : Fin n) : MvPowerSeries (Fin n) A := fun d =>
    if pick (d + Finsupp.single i 1) = some i then coeff (d + Finsupp.single i 1) f else 0
  refine ⟨q, ?_, ?_⟩
  · intro i
    obtain ⟨j, hj, hle⟩ := hp (Finsupp.single i 1) (Finsupp.single_ne_zero.mpr one_ne_zero)
    have hji : j = i := by
      by_contra h
      have hle' := Finsupp.single_le_iff.mp hle
      simpa [Finsupp.single_apply, Ne.symm h] using hle'
    subst j
    change (if pick (0 + Finsupp.single i 1) = some i then
      coeff (0 + Finsupp.single i 1) f else 0) = _
    simp [hj]
  · apply MvPowerSeries.ext
    intro d
    by_cases hd : d = 0
    · subst d
      simp [map_sum, coeff_zero_X_mul, coeff_zero_eq_constantCoeff_apply]
    · obtain ⟨i, hi, hle⟩ := hp d hd
      rw [map_add, coeff_C_of_ne_zero hd, zero_add, map_sum,
        Finset.sum_eq_single i]
      · rw [X_def, coeff_monomial_mul, if_pos hle, one_mul]
        change coeff d f =
          (if pick (d - Finsupp.single i 1 + Finsupp.single i 1) = some i then
            coeff (d - Finsupp.single i 1 + Finsupp.single i 1) f else 0)
        rw [tsub_add_cancel_of_le hle, hi, if_pos rfl]
      · intro j _ hji
        by_cases hj : Finsupp.single j 1 ≤ d
        · rw [X_def, coeff_monomial_mul, if_pos hj, one_mul]
          change (if pick (d - Finsupp.single j 1 + Finsupp.single j 1) = some j then
            coeff (d - Finsupp.single j 1 + Finsupp.single j 1) f else 0) = 0
          rw [tsub_add_cancel_of_le hj, hi, if_neg (fun h => hji (Option.some.inj h).symm)]
        · rw [X_def, coeff_monomial_mul, if_neg hj]
      · simp

lemma coeffLinearMul (i : Fin n) (f g : MvPowerSeries (Fin n) A) :
    coeff (Finsupp.single i 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single i 1) g +
      coeff (Finsupp.single i 1) f * constantCoeff g := by
  have h : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, h]
  simp [coeff_zero_eq_constantCoeff_apply, Function.Embedding.prodMap]

noncomputable def evalFirst (v : Fin n → K) : MvPowerSeries (Fin n) A →ₐ[A] DualNumbers K where
  toFun f := (algebraMap A K (constantCoeff f),
    ∑ i, algebraMap A K (coeff (Finsupp.single i 1) f) * v i)
  map_one' := by
    apply TrivSqZeroExt.ext
    · simp
    · simp [coeff_one, Finsupp.single_ne_zero.mpr one_ne_zero]
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp
  map_add' f g := by
    apply TrivSqZeroExt.ext
    · change algebraMap A K (constantCoeff (f + g)) =
        algebraMap A K (constantCoeff f) + algebraMap A K (constantCoeff g)
      simp
    · change (∑ i, algebraMap A K (coeff (Finsupp.single i 1) (f + g)) * v i) =
        (∑ i, algebraMap A K (coeff (Finsupp.single i 1) f) * v i) +
        ∑ i, algebraMap A K (coeff (Finsupp.single i 1) g) * v i
      simp [add_mul, Finset.sum_add_distrib]
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · change algebraMap A K (constantCoeff (f * g)) =
        algebraMap A K (constantCoeff f) * algebraMap A K (constantCoeff g)
      simp
    · change (∑ i, algebraMap A K (coeff (Finsupp.single i 1) (f * g)) * v i) =
        algebraMap A K (constantCoeff f) *
          (∑ i, algebraMap A K (coeff (Finsupp.single i 1) g) * v i) +
        (∑ i, algebraMap A K (coeff (Finsupp.single i 1) f) * v i) *
          algebraMap A K (constantCoeff g)
      simp only [coeffLinearMul, map_add, map_mul, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
  commutes' a := by
    apply TrivSqZeroExt.ext
    · simp [← c_eq_algebraMap, algebraMap_eq_inl']
    · simp [← c_eq_algebraMap, algebraMap_eq_inl', coeff_C_of_ne_zero
        (Finsupp.single_ne_zero.mpr one_ne_zero)]

lemma evalFirst_X (v : Fin n → K) (i : Fin n) :
    (evalFirst (A := A) v (X i)).snd = v i := by
  classical
  change (∑ j, algebraMap A K (coeff (Finsupp.single j 1) (X i)) * v j) = v i
  simp [coeff_index_single_X, apply_ite, ite_mul]

lemma snd_formula (g : MvPowerSeries (Fin n) A →ₐ[A] DualNumbers K)
    (hg : ∀ f, (g f).fst = algebraMap A K (constantCoeff f))
    (f : MvPowerSeries (Fin n) A) :
    (g f).snd = ∑ i, algebraMap A K (coeff (Finsupp.single i 1) f) * (g (X i)).snd := by
  obtain ⟨q, hq, heq⟩ := splitSeries f
  conv_lhs => rw [heq]
  simp [c_eq_algebraMap, algebraMap_eq_inl', snd_sum, hg, hq, op_smul_eq_mul, mul_comm]

end OMA.P_mo_492722

open OMA.P_mo_492722

theorem OMA.solution : type_of% @OMA.S_mo_492722.main := by
  intro Λ _ _ _ _ R _ _ point _ n m presentation surjective relations hrel origin
  let F (lift : TangentPoints point) (i : Fin n) :=
    (lift.val (presentation (X i))).snd
  have hfst (lift : TangentPoints point) (f : MvPowerSeries (Fin n) Λ) :
      ((lift.val.comp presentation) f).fst = algebraMap Λ _ (constantCoeff f) :=
    (lift.property (presentation f)).trans (origin f)
  have hzero (j : Fin m) : presentation (relations j) = 0 := by
    apply (RingHom.mem_ker (f := presentation.toRingHom)).mp
    rw [← hrel]
    exact Ideal.subset_span ⟨j, rfl⟩
  let T (lift : TangentPoints point) : {v // InJacobianKernel relations v} :=
    ⟨F lift, fun j => by
      refine (snd_formula (lift.val.comp presentation) (hfst lift) (relations j)).symm.trans ?_
      change (lift.val (presentation (relations j))).snd = 0
      rw [hzero, map_zero, snd_zero]⟩
  have hbij : Function.Bijective T := by
    constructor
    · intro a b hab
      have hv : F a = F b := congrArg Subtype.val hab
      apply Subtype.ext
      apply AlgHom.ext
      intro r
      obtain ⟨f, rfl⟩ := surjective r
      apply TrivSqZeroExt.ext
      · exact (a.property _).trans (b.property _).symm
      · change ((a.val.comp presentation) f).snd = ((b.val.comp presentation) f).snd
        rw [snd_formula _ (hfst a), snd_formula _ (hfst b)]
        exact Finset.sum_congr rfl (fun i _ => congrArg (_ * ·) (congrFun hv i))
    · intro v
      let g := evalFirst (A := Λ) v.val
      have hg : RingHom.ker presentation.toRingHom ≤ RingHom.ker g.toRingHom := by
        rw [← hrel, Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        apply (RingHom.mem_ker (f := g.toRingHom)).mpr
        apply TrivSqZeroExt.ext
        · change algebraMap Λ _ (constantCoeff (relations j)) = 0
          rw [← origin, hzero, map_zero]
        · exact v.property j
      let lift := AlgHom.liftOfSurjective presentation surjective g hg
      refine ⟨⟨lift, ?_⟩, ?_⟩
      · intro r
        obtain ⟨f, rfl⟩ := surjective r
        rw [AlgHom.liftOfSurjective_apply, origin]
        rfl
      · apply Subtype.ext
        funext i
        change (lift (presentation (X i))).snd = v.val i
        rw [AlgHom.liftOfSurjective_apply]
        exact evalFirst_X v.val i
  exact ⟨Equiv.ofBijective T hbij, fun _ _ => rfl⟩
