import OMAStatements.S_mo_314916
import Mathlib

namespace OMA.X_mo_314916

open OMA.S_mo_314916 Polynomial TrivSqZeroExt
open scoped DirectSum

variable (k : Type) [Field k]

abbrev P := Polynomial k
abbrev Ext := TrivSqZeroExt (P k) (P k)

noncomputable def sndLinear : Ext k →ₗ[k] P k where
  toFun := TrivSqZeroExt.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def fstLinear : Ext k →ₗ[k] P k := (TrivSqZeroExt.fstHom k (P k) (P k)).toLinearMap

noncomputable def exteriorGrade (i : ℤ) : Submodule k (Ext k) :=
  if i = 0 then (sndLinear k).ker else if i = -1 then (fstLinear k).ker else ⊥

private theorem mem_grade_zero {a : Ext k} : a ∈ exteriorGrade k 0 ↔ a.snd = 0 := by
  rw [exteriorGrade, if_pos rfl, LinearMap.mem_ker]
  rfl

private theorem mem_grade_neg {a : Ext k} : a ∈ exteriorGrade k (-1) ↔ a.fst = 0 := by
  simp [exteriorGrade, fstLinear]

private theorem grade_else {i : ℤ} (h₀ : i ≠ 0) (h₁ : i ≠ -1) :
    exteriorGrade k i = ⊥ := by simp [exteriorGrade, h₀, h₁]

noncomputable def evenPart (a : Ext k) : exteriorGrade k 0 :=
  ⟨inl a.fst, (mem_grade_zero k).2 rfl⟩

noncomputable def oddPart (a : Ext k) : exteriorGrade k (-1) :=
  ⟨inr a.snd, (mem_grade_neg k).2 rfl⟩

noncomputable def splitExterior : Ext k →+ ⨁ i, exteriorGrade k i where
  toFun a := DirectSum.of (fun i => ↥(exteriorGrade k i)) 0 (evenPart k a) + DirectSum.of (fun i => ↥(exteriorGrade k i)) (-1) (oddPart k a)
  map_zero' := by
    have he : evenPart k 0 = 0 := by ext : 1; simp [evenPart]
    have ho : oddPart k 0 = 0 := by ext : 1; simp [oddPart]
    rw [he, ho, map_zero, map_zero, add_zero]
  map_add' a b := by
    have he : evenPart k (a + b) = evenPart k a + evenPart k b := by
      ext : 1
      exact inl_add (P k) a.fst b.fst
    have ho : oddPart k (a + b) = oddPart k a + oddPart k b := by
      ext : 1
      exact inr_add (P k) a.snd b.snd
    rw [he, ho, map_add, map_add]
    abel

noncomputable instance exteriorGraded : GradedAlgebra (exteriorGrade k) where
  one_mem := (mem_grade_zero k).2 rfl
  mul_mem := by
    intro i j a b ha hb
    rcases eq_or_ne i 0 with rfl | hi
    · have hz := (mem_grade_zero k).1 ha
      rcases eq_or_ne j 0 with rfl | hj
      · simp [mem_grade_zero k, snd_mul, hz, (mem_grade_zero k).1 hb]
      rcases eq_or_ne j (-1) with rfl | hj'
      · simp [mem_grade_neg k, fst_mul, (mem_grade_neg k).1 hb]
      · have hz' : b = 0 := by simpa [grade_else k hj hj'] using hb
        simp [hz']
    rcases eq_or_ne i (-1) with rfl | hi'
    · have hz := (mem_grade_neg k).1 ha
      rcases eq_or_ne j 0 with rfl | hj
      · simp [mem_grade_neg k, fst_mul, hz]
      rcases eq_or_ne j (-1) with rfl | hj'
      · have hw := (mem_grade_neg k).1 hb
        have he : a * b = 0 := by ext <;> simp [fst_mul, snd_mul, hz, hw]
        rw [he]
        exact Submodule.zero_mem _
      · have he : b = 0 := by simpa [grade_else k hj hj'] using hb
        simp [he]
    · have he : a = 0 := by simpa [grade_else k hi hi'] using ha
      simp [he]
  decompose' := splitExterior k
  left_inv := by
    intro a
    change DirectSum.coeAddMonoidHom _ (DirectSum.of (fun i => ↥(exteriorGrade k i)) 0 (evenPart k a) + DirectSum.of (fun i => ↥(exteriorGrade k i)) (-1) (oddPart k a)) = a
    simp only [map_add, DirectSum.coeAddMonoidHom_of]
    ext <;> simp [evenPart, oddPart]
  right_inv := by
    intro a
    induction a using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | of i a =>
      rw [DirectSum.coeAddMonoidHom_of]
      change DirectSum.of (fun i => ↥(exteriorGrade k i)) 0 (evenPart k a.val) + DirectSum.of (fun i => ↥(exteriorGrade k i)) (-1) (oddPart k a.val) = _
      rcases eq_or_ne i 0 with rfl | hi
      · have ha := (mem_grade_zero k).1 a.property
        have he : evenPart k a.val = a := by ext : 1; ext <;> simp [evenPart, ha]
        have ho : oddPart k a.val = 0 := by ext : 1; simp [oddPart, ha]
        rw [he, ho, map_zero, add_zero]
      rcases eq_or_ne i (-1) with rfl | hi'
      · have ha := (mem_grade_neg k).1 a.property
        have he : evenPart k a.val = 0 := by ext : 1; simp [evenPart, ha]
        have ho : oddPart k a.val = a := by ext : 1; ext <;> simp [oddPart, ha]
        rw [he, ho, map_zero, zero_add]
      · have ha : (a : Ext k) = 0 := by simpa [grade_else k hi hi'] using a.property
        have hz : a = 0 := Subtype.ext ha
        change splitExterior k a.val = _
        rw [ha, hz, map_zero, map_zero]

noncomputable def differential : Ext k →ₗ[k] Ext k where
  toFun a := inl (X ^ 2 * a.snd)
  map_add' a b := by simp [mul_add, inl_add]
  map_smul' r a := by
    apply TrivSqZeroExt.ext
    · change X ^ 2 * (r • a.snd) = r • (X ^ 2 * a.snd)
      simp [Algebra.smul_def, mul_left_comm]
    · simp

noncomputable def source : CDGA k where
  carrier := Ext k
  deg := exteriorGrade k
  d := differential k
  d_mem i a ha := by
    rcases eq_or_ne i 0 with rfl | hi
    · have hz := (mem_grade_zero k).1 ha
      simp [differential, hz]
    rcases eq_or_ne i (-1) with rfl | hi'
    · simp [mem_grade_zero k, differential]
    have hz : a = 0 := by simpa [grade_else k hi hi'] using ha
    simp [hz]
  d_d a := by simp [differential]
  leibniz i a b ha := by
    rcases eq_or_ne i 0 with rfl | hi
    · have hz := (mem_grade_zero k).1 ha
      ext <;> simp [differential, hz, fst_mul, snd_mul, smul_eq_mul, mul_left_comm]
    rcases eq_or_ne i (-1) with rfl | hi'
    · have hz := (mem_grade_neg k).1 ha
      ext <;> simp [differential, hz, fst_mul, snd_mul, smul_eq_mul, Int.negOnePow_neg,
        mul_assoc, mul_left_comm, mul_comm]
    have hz : a = 0 := by simpa [grade_else k hi hi'] using ha
    simp [hz]
  comm i j a b ha hb := by
    rcases eq_or_ne i 0 with rfl | hi
    · simp [mul_comm]
    rcases eq_or_ne j 0 with rfl | hj
    · simp [mul_comm]
    rcases eq_or_ne i (-1) with rfl | hi'
    · rcases eq_or_ne j (-1) with rfl | hj'
      · have he : a * b = 0 := by
          ext <;> simp [fst_mul, snd_mul, (mem_grade_neg k).1 ha, (mem_grade_neg k).1 hb]
        rw [mul_comm b a, he, smul_zero]
      · have he : b = 0 := by simpa [grade_else k hj hj'] using hb
        simp [he]
    · have he : a = 0 := by simpa [grade_else k hi hi'] using ha
      simp [he]
  sq_zero i a ha ho := by
    rcases eq_or_ne i 0 with rfl | hi
    · exact (by decide : ¬ Odd (0 : ℤ)) ho |>.elim
    rcases eq_or_ne i (-1) with rfl | hi'
    · ext <;> simp [fst_mul, snd_mul, (mem_grade_neg k).1 ha]
    · have he : a = 0 := by simpa [grade_else k hi hi'] using ha
      simp [he]

noncomputable def squareIdeal : Ideal (P k) := Ideal.span {(X : P k) ^ 2}

abbrev Target := P k ⧸ squareIdeal k

noncomputable def quotientGrade (i : ℤ) : Submodule k (Target k) := if i = 0 then ⊤ else ⊥

noncomputable def splitQuotient : Target k →+ ⨁ i, quotientGrade k i where
  toFun a := DirectSum.of (fun i => ↥(quotientGrade k i)) 0 ⟨a, by simp [quotientGrade]⟩
  map_zero' := by
    change DirectSum.of (fun i => ↥(quotientGrade k i)) 0 (0 : quotientGrade k 0) = 0
    rw [map_zero]
  map_add' a b := by
    change DirectSum.of (fun i => ↥(quotientGrade k i)) 0
      ((⟨a, by simp [quotientGrade]⟩ : quotientGrade k 0) + ⟨b, by simp [quotientGrade]⟩) = _
    rw [map_add]

noncomputable instance targetGraded : GradedAlgebra (quotientGrade k) where
  one_mem := by simp [quotientGrade]
  mul_mem := by
    intro i j a b ha hb
    rcases eq_or_ne i 0 with rfl | hi
    · rcases eq_or_ne j 0 with rfl | hj
      · simp [quotientGrade]
      · have he : b = 0 := by simpa [quotientGrade, hj] using hb
        simp [he]
    · have he : a = 0 := by simpa [quotientGrade, hi] using ha
      simp [he]
  decompose' := splitQuotient k
  left_inv := by
    intro a
    change DirectSum.coeAddMonoidHom _ (DirectSum.of (fun i => ↥(quotientGrade k i)) 0 ⟨a, _⟩) = a
    rw [DirectSum.coeAddMonoidHom_of]
  right_inv := by
    intro a
    induction a using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | of i a =>
      rw [DirectSum.coeAddMonoidHom_of]
      rcases eq_or_ne i 0 with rfl | hi
      · rfl
      · have ha : (a : Target k) = 0 := by simpa [quotientGrade, hi] using a.property
        have hz : a = 0 := Subtype.ext ha
        subst a
        simp

noncomputable def target : CDGA k where
  carrier := Target k
  deg := quotientGrade k
  d := 0
  d_mem := by simp
  d_d := by simp
  leibniz := by simp
  comm i j a b ha hb := by
    rcases eq_or_ne i 0 with rfl | hi
    · simp [mul_comm]
    · have he : a = 0 := by simpa [quotientGrade, hi] using ha
      simp [he]
  sq_zero i a ha ho := by
    rcases eq_or_ne i 0 with rfl | hi
    · exact (by decide : ¬ Odd (0 : ℤ)) ho |>.elim
    · have he : a = 0 := by simpa [quotientGrade, hi] using ha
      simp [he]


noncomputable def phi : Ext k →ₐ[k] Target k :=
  (Ideal.Quotient.mkₐ k (squareIdeal k)).comp (TrivSqZeroExt.fstHom k (P k) (P k))

noncomputable def augSource : Ext k →+* k :=
  constantCoeff.comp (TrivSqZeroExt.fstHom k (P k) (P k)).toRingHom

private theorem square_aug (f : P k) (hf : f ∈ squareIdeal k) : constantCoeff f = 0 := by
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
  simp

noncomputable def augTarget : Target k →+* k :=
  Ideal.Quotient.lift (squareIdeal k) constantCoeff (square_aug k)

noncomputable def m : Ideal (Ext k) := RingHom.ker (augSource k)
noncomputable def n : Ideal (Target k) := RingHom.ker (augTarget k)

private theorem mem_m {a : Ext k} : a ∈ m k ↔ constantCoeff a.fst = 0 := Iff.rfl

private theorem mem_n_mk {a : P k} :
    Ideal.Quotient.mk (squareIdeal k) a ∈ n k ↔ constantCoeff a = 0 := by
  rw [n, RingHom.mem_ker, augTarget, Ideal.Quotient.lift_mk]

private theorem m_maximal : (m k).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro r
  exact ⟨inl (C r), by change constantCoeff (C r) = r; simp⟩

private theorem n_maximal : (n k).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro r
  refine ⟨Ideal.Quotient.mk _ (C r), ?_⟩
  rw [augTarget, Ideal.Quotient.lift_mk]
  simp

private theorem m_homogeneous : Ideal.IsHomogeneous (exteriorGrade k) (m k) := by
  rw [Ideal.isHomogeneous_iff_forall_subset]
  intro i a ha
  change ((splitExterior k a i).val) ∈ m k
  change constantCoeff a.fst = 0 at ha
  rw [mem_m]
  rcases eq_or_ne i 0 with rfl | hi
  · simp [splitExterior, DirectSum.of_eq_same, DirectSum.of_eq_of_ne, evenPart, ha]
  rcases eq_or_ne i (-1) with rfl | hi'
  · simp [splitExterior, DirectSum.of_eq_same, DirectSum.of_eq_of_ne, oddPart]
  · simp [splitExterior, DirectSum.of_eq_of_ne, hi, hi']

private theorem n_homogeneous : Ideal.IsHomogeneous (quotientGrade k) (n k) := by
  rw [Ideal.isHomogeneous_iff_forall_subset]
  intro i a ha
  change ((splitQuotient k a i).val) ∈ n k
  rcases eq_or_ne i 0 with rfl | hi
  · simpa [splitQuotient, DirectSum.of_eq_same] using ha
  · simp [splitQuotient, DirectSum.of_eq_of_ne, hi]

private theorem phi_graded (i : ℤ) (a : Ext k) (ha : a ∈ exteriorGrade k i) :
    phi k a ∈ quotientGrade k i := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp [quotientGrade]
  have h : a.fst = 0 := by
    rcases eq_or_ne i (-1) with rfl | hi'
    · exact (mem_grade_neg k).1 ha
    · have ha0 : a = 0 := by simpa [grade_else k hi hi'] using ha
      rw [ha0, fst_zero]
  change Ideal.Quotient.mk (squareIdeal k) a.fst ∈ _
  rw [h, map_zero]
  exact Submodule.zero_mem _

private theorem phi_diff (a : Ext k) : phi k (differential k a) = 0 := by
  change Ideal.Quotient.mk (squareIdeal k) (X ^ 2 * a.snd) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨a.snd, rfl⟩)

private theorem phi_quasiIso :
    InducesQuasiIso (differential k) (0 : Target k →ₗ[k] Target k) (phi k).toLinearMap ⊥ ⊥ := by
  constructor
  · intro y _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨inl f, ?_, 0, ?_⟩
    · simp [differential]
    · change Ideal.Quotient.mk (squareIdeal k) f - Ideal.Quotient.mk _ f - 0 ∈ ⊥
      simp
  · rintro a ha ⟨z, hz⟩
    have hzero : (X : P k) ^ 2 * a.snd = 0 := by
      have he : differential k a = 0 := by simpa using ha
      exact congrArg TrivSqZeroExt.fst he
    have hs : a.snd = 0 := (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 X_ne_zero)
    have hz' : Ideal.Quotient.mk (squareIdeal k) a.fst = 0 := by simpa [phi] using hz
    obtain ⟨f, hf⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz')
    refine ⟨inr f, ?_⟩
    suffices he : a - differential k (inr f) = 0 by rw [he]; exact Submodule.zero_mem _
    apply sub_eq_zero.mpr
    apply TrivSqZeroExt.ext
    · exact hf
    · exact hs

private theorem sq_snd_zero (x : Ext k) (hx : x ∈ sq (k := k) (m k)) : constantCoeff x.snd = 0 := by
  let ℓ : Ext k →ₗ[k] k :=
    { toFun := fun t => constantCoeff t.snd
      map_add' a b := by simp
      map_smul' r a := by
        change constantCoeff (r • a.snd) = r * constantCoeff a.snd
        simp [Algebra.smul_def] }
  have hsub : sq (k := k) (m k) ≤ LinearMap.ker ℓ := by
    apply Submodule.span_le.mpr
    rintro r ⟨a, ha, b, hb, rfl⟩
    rw [mem_m] at ha hb
    change constantCoeff (a * b).snd = 0
    have ha' : a.fst.coeff 0 = 0 := ha
    have hb' : b.fst.coeff 0 = 0 := hb
    simp [snd_mul, smul_eq_mul, ha', hb']
  exact hsub hx

private theorem quotient_not_quasiIso :
    ¬ InducesQuasiIso (differential k) (0 : Target k →ₗ[k] Target k) (phi k).toLinearMap
      (sq (k := k) (m k)) (sq (k := k) (n k)) := by
  intro hi
  let y : Ext k := inr (1 : P k)
  have hy : differential k y ∈ sq (k := k) (m k) := by
    apply Submodule.subset_span
    have hx : inl (X : P k) ∈ m k := (mem_m k).2 (by simp)
    refine ⟨inl X, hx, inl X, hx, ?_⟩
    change inl (X : P k) * inl X = inl (X ^ 2 * (1 : P k))
    rw [inl_mul_inl, pow_two, mul_one]
  have hmap : (phi k).toLinearMap y = 0 := by
    change Ideal.Quotient.mk (squareIdeal k) (0 : P k) = 0
    rw [map_zero]
  obtain ⟨w, hw⟩ := hi.2 y hy ⟨0, by simp [hmap]⟩
  have hc := sq_snd_zero k _ hw
  have he : constantCoeff (y - differential k w).snd = (1 : k) := by
    change constantCoeff ((1 : P k) - 0) = 1
    simp
  exact one_ne_zero (he.symm.trans hc)

end OMA.X_mo_314916

open OMA.X_mo_314916 OMA.S_mo_314916

theorem OMA.solution : type_of% @OMA.S_mo_314916.main := by
  intro k _ h
  apply quotient_not_quasiIso k
  apply h (source k) (target k) (m k) (n k) (phi k)
  · intro i hi
    exact grade_else k (by omega) (by omega)
  · intro i hi
    change quotientGrade k i = ⊥
    simp [quotientGrade, hi.ne']
  · exact m_maximal k
  · change (m k).IsTwoSided
    unfold m
    infer_instance
  · exact m_homogeneous k
  · intro a ha
    exact (mem_m k).2 (by change Polynomial.constantCoeff (Polynomial.X ^ 2 * a.snd) = 0; simp)
  · exact n_maximal k
  · change (n k).IsTwoSided
    unfold n
    infer_instance
  · exact n_homogeneous k
  · intro a ha
    exact (n k).zero_mem
  · exact phi_graded k
  · exact phi_diff k
  · exact phi_quasiIso k
  · intro a ha
    exact (mem_n_mk k).2 ((mem_m k).1 ha)
