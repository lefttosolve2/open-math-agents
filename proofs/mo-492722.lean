import OMAStatements.S_mo_492722
import Mathlib

namespace V1Tangent

open MvPowerSeries TrivSqZeroExt

variable {Λ : Type*} [CommRing Λ] {n : ℕ}

open Classical in
noncomputable def part (i : Fin n) (f : MvPowerSeries (Fin n) Λ) : MvPowerSeries (Fin n) Λ :=
  fun m => if (∀ j, j < i → m j = 0) ∧ m i ≠ 0 then coeff m f else 0

open Classical in
lemma coeff_part (i : Fin n) (f : MvPowerSeries (Fin n) Λ) (m : Fin n →₀ ℕ) :
    coeff m (part i f) = if (∀ j, j < i → m j = 0) ∧ m i ≠ 0 then coeff m f else 0 := rfl

lemma decomp (f : MvPowerSeries (Fin n) Λ) :
    f = C (constantCoeff f) + ∑ i, part i f := by
  classical
  ext m
  rw [map_add, map_sum]
  simp only [coeff_part, coeff_C]
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [if_neg hm, zero_add]
    have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm
    set i0 := m.support.min' hne with hi0
    have hi0m : m i0 ≠ 0 := Finsupp.mem_support_iff.mp (m.support.min'_mem hne)
    have hlow : ∀ j, j < i0 → m j = 0 := by
      intro j hj
      by_contra hjm
      exact absurd (m.support.min'_le j (Finsupp.mem_support_iff.mpr hjm)) (not_le.mpr hj)
    rw [Finset.sum_eq_single i0]
    · rw [if_pos ⟨hlow, hi0m⟩]
    · intro b _ hb
      rw [if_neg]
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hb with h | h
      · exact h2 (hlow b h)
      · exact hi0m (h1 i0 h)
    · intro h
      exact absurd (Finset.mem_univ _) h

lemma X_dvd_part (i : Fin n) (f : MvPowerSeries (Fin n) Λ) : X i ∣ part i f := by
  classical
  rw [X_dvd_iff]
  intro m hm
  rw [coeff_part, if_neg]
  rintro ⟨_, h⟩
  exact h hm

noncomputable def quot (i : Fin n) (f : MvPowerSeries (Fin n) Λ) : MvPowerSeries (Fin n) Λ :=
  (X_dvd_part i f).choose

lemma part_eq (i : Fin n) (f : MvPowerSeries (Fin n) Λ) : part i f = X i * quot i f :=
  (X_dvd_part i f).choose_spec

lemma constantCoeff_quot (i : Fin n) (f : MvPowerSeries (Fin n) Λ) :
    constantCoeff (quot i f) = coeff (Finsupp.single i 1) f := by
  classical
  have h1 : coeff (Finsupp.single i 1) (part i f) = coeff (Finsupp.single i 1) f := by
    rw [coeff_part, if_pos]
    refine ⟨fun j hj => ?_, by simp⟩
    rw [Finsupp.single_apply, if_neg (ne_of_gt hj)]
  have h2 : coeff (Finsupp.single i 1) (X i * quot i f) = constantCoeff (quot i f) := by
    have h3 := coeff_add_monomial_mul (Finsupp.single i 1) 0 (quot i f) (1 : Λ)
    rw [add_zero, one_mul] at h3
    rw [X_def, h3, coeff_zero_eq_constantCoeff_apply]
  rw [← h2, ← part_eq, h1]

lemma decomp' (f : MvPowerSeries (Fin n) Λ) :
    f = algebraMap Λ _ (constantCoeff f) + ∑ i, X i * quot i f := by
  conv_lhs => rw [decomp f]
  simp only [part_eq, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

lemma coeff_single_mul (i : Fin n) (f g : MvPowerSeries (Fin n) Λ) :
    coeff (Finsupp.single i 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single i 1) g +
        coeff (Finsupp.single i 1) f * constantCoeff g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

section Hom

variable {k : Type*} [Field k] [Algebra Λ k]

lemma fst_formula (φ : MvPowerSeries (Fin n) Λ →ₐ[Λ] TrivSqZeroExt k k)
    (hX : ∀ i, (φ (X i)).fst = 0) (f : MvPowerSeries (Fin n) Λ) :
    (φ f).fst = algebraMap Λ k (constantCoeff f) := by
  conv_lhs => rw [decomp' f]
  rw [map_add, AlgHom.commutes, map_sum, fst_add, fst_sum, TrivSqZeroExt.algebraMap_eq_inl',
    fst_inl]
  simp [fst_mul, hX]

lemma snd_formula (φ : MvPowerSeries (Fin n) Λ →ₐ[Λ] TrivSqZeroExt k k)
    (hX : ∀ i, (φ (X i)).fst = 0) (f : MvPowerSeries (Fin n) Λ) :
    (φ f).snd = ∑ i, algebraMap Λ k (coeff (Finsupp.single i 1) f) * (φ (X i)).snd := by
  conv_lhs => rw [decomp' f]
  rw [map_add, AlgHom.commutes, map_sum, snd_add, snd_sum, TrivSqZeroExt.algebraMap_eq_inl',
    snd_inl, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, snd_mul, hX, zero_smul, zero_add, fst_formula φ hX, constantCoeff_quot,
    op_smul_eq_mul, mul_comm]

noncomputable def tangentHom (v : Fin n → k) :
    MvPowerSeries (Fin n) Λ →ₐ[Λ] TrivSqZeroExt k k where
  toFun f := (algebraMap Λ k (constantCoeff f),
    ∑ i, algebraMap Λ k (coeff (Finsupp.single i 1) f) * v i)
  map_one' := by
    classical
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [coeff_one]
  map_mul' f g := by
    refine TrivSqZeroExt.ext ?_ ?_
    · show algebraMap Λ k (constantCoeff (f * g)) =
        algebraMap Λ k (constantCoeff f) * algebraMap Λ k (constantCoeff g)
      simp
    · show ∑ i, algebraMap Λ k (coeff (Finsupp.single i 1) (f * g)) * v i =
        algebraMap Λ k (constantCoeff f) • (∑ i, algebraMap Λ k (coeff (Finsupp.single i 1) g) * v i) +
          MulOpposite.op (algebraMap Λ k (constantCoeff g)) •
            (∑ i, algebraMap Λ k (coeff (Finsupp.single i 1) f) * v i)
      rw [smul_eq_mul, op_smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_single_mul]
      simp only [map_add, map_mul]
      ring
  map_zero' := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp
  map_add' f g := by
    refine TrivSqZeroExt.ext ?_ ?_
    · show algebraMap Λ k (constantCoeff (f + g)) =
        algebraMap Λ k (constantCoeff f) + algebraMap Λ k (constantCoeff g)
      simp
    · show ∑ i, algebraMap Λ k (coeff (Finsupp.single i 1) (f + g)) * v i =
        ∑ i, algebraMap Λ k (coeff (Finsupp.single i 1) f) * v i +
          ∑ i, algebraMap Λ k (coeff (Finsupp.single i 1) g) * v i
      simp [add_mul, Finset.sum_add_distrib]
  commutes' r := by
    classical
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [TrivSqZeroExt.algebraMap_eq_inl', MvPowerSeries.algebraMap_apply]
    · simp [TrivSqZeroExt.algebraMap_eq_inl', MvPowerSeries.algebraMap_apply, coeff_C]

lemma tangentHom_fst (v : Fin n → k) (f : MvPowerSeries (Fin n) Λ) :
    (tangentHom (Λ := Λ) v f).fst = algebraMap Λ k (constantCoeff f) := rfl

lemma tangentHom_snd (v : Fin n → k) (f : MvPowerSeries (Fin n) Λ) :
    (tangentHom (Λ := Λ) v f).snd =
      ∑ i, algebraMap Λ k (coeff (Finsupp.single i 1) f) * v i := rfl

end Hom

theorem tangent_equiv {k : Type*} [Field k] [Algebra Λ k]
    {R : Type*} [CommRing R] [Algebra Λ R]
    (point : R →ₐ[Λ] k)
    {m : ℕ} (presentation : MvPowerSeries (Fin n) Λ →ₐ[Λ] R)
    (surjective : Function.Surjective presentation)
    (relations : Fin m → MvPowerSeries (Fin n) Λ)
    (relations_present : Ideal.span (Set.range relations) = RingHom.ker presentation.toRingHom)
    (origin : ∀ f, point (presentation f) = algebraMap Λ k (MvPowerSeries.constantCoeff f)) :
    ∃ e : OMA.S_mo_492722.TangentPoints point ≃
        { v // OMA.S_mo_492722.InJacobianKernel relations v },
      ∀ lift i, (e lift).val i = (lift.val (presentation (MvPowerSeries.X i))).snd := by
  classical
  have hrel0 : ∀ j, presentation (relations j) = 0 := fun j => by
    have hj : relations j ∈ RingHom.ker presentation.toRingHom :=
      relations_present ▸ Ideal.subset_span ⟨j, rfl⟩
    exact hj
  have hconst : ∀ j, algebraMap Λ k (constantCoeff (relations j)) = 0 := fun j => by
    rw [← origin, hrel0, map_zero]
  have fstX : ∀ (lift : OMA.S_mo_492722.TangentPoints point) i,
      ((lift.val.comp presentation) (X i)).fst = 0 := fun lift i => by
    rw [AlgHom.comp_apply, lift.2, origin, constantCoeff_X, map_zero]
  let toV : OMA.S_mo_492722.TangentPoints point →
      { v : Fin n → k // OMA.S_mo_492722.InJacobianKernel relations v } := fun lift =>
    ⟨fun i => (lift.val (presentation (X i))).snd, fun j => by
      have h := snd_formula (lift.val.comp presentation) (fstX lift) (relations j)
      rw [AlgHom.comp_apply, hrel0, map_zero, TrivSqZeroExt.snd_zero] at h
      simpa only [AlgHom.comp_apply] using h.symm⟩
  have hker : ∀ v : { v : Fin n → k // OMA.S_mo_492722.InJacobianKernel relations v },
      RingHom.ker presentation.toRingHom ≤ RingHom.ker (tangentHom (Λ := Λ) v.1).toRingHom := by
    intro v
    rw [← relations_present, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    refine TrivSqZeroExt.ext ?_ ?_
    · exact hconst j
    · exact v.2 j
  let ofV : { v : Fin n → k // OMA.S_mo_492722.InJacobianKernel relations v } →
      OMA.S_mo_492722.TangentPoints point := fun v =>
    ⟨AlgHom.liftOfSurjective presentation surjective (tangentHom v.1) (hker v), fun r => by
      obtain ⟨f, rfl⟩ := surjective r
      rw [AlgHom.liftOfSurjective_apply, origin]
      rfl⟩
  refine ⟨⟨toV, ofV, ?_, ?_⟩, fun lift i => rfl⟩
  · intro lift
    apply Subtype.ext
    apply AlgHom.ext
    intro r
    obtain ⟨f, rfl⟩ := surjective r
    show AlgHom.liftOfSurjective presentation surjective _ _ (presentation f) = _
    rw [AlgHom.liftOfSurjective_apply]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [tangentHom_fst, lift.2, origin]
    · rw [tangentHom_snd]
      have h := snd_formula (lift.val.comp presentation) (fstX lift) f
      simp only [AlgHom.comp_apply] at h
      rw [h]
  · intro v
    apply Subtype.ext
    funext i
    show (AlgHom.liftOfSurjective presentation surjective (tangentHom (Λ := Λ) v.1) (hker v)
      (presentation (X i))).snd = v.1 i
    rw [AlgHom.liftOfSurjective_apply, tangentHom_snd]
    simp [coeff_X, Finsupp.single_left_inj one_ne_zero]

end V1Tangent

theorem OMA.solution : type_of% @OMA.S_mo_492722.main := by
  intro Λ _ _ _ _ R _ _ point _ n m presentation surjective relations relations_present origin
  exact V1Tangent.tangent_equiv point presentation surjective relations relations_present origin
