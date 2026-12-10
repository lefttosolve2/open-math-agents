import OMAStatements.S_mo_325857
import Mathlib

open OMA.S_mo_325857

namespace OMA.P_mo_325857

lemma free_maximal : part1_maximalIdeal_graded_free := by
  intro R _ _ n
  letI := Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
  infer_instance

lemma free_principal : part2_regular_principal_graded_free := by
  intro R _ x hx n
  let I : Ideal R := Ideal.span {x}
  let f : (I ^ n : Ideal R) →ₗ[R] ConormalGraded I n := Submodule.mkQ _
  have hxpow : x ^ n ∈ I ^ n := Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n
  let g : R →ₗ[R] (I ^ n : Ideal R) :=
    (LinearMap.mulRight R (x ^ n)).codRestrict _ (fun z => Ideal.mul_mem_left _ _ hxpow)
  have hk : I = LinearMap.ker (f.comp g) := by
    ext z
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, f, g, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_top_iff, LinearMap.codRestrict_apply,
      LinearMap.mulRight_apply]
    constructor
    · intro hz
      exact Submodule.mul_mem_mul hz hxpow
    · intro hz
      change z * x ^ n ∈ I * I ^ n at hz
      rw [← pow_succ', show I = Ideal.span {x} from rfl, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] at hz
      obtain ⟨y, hy⟩ := hz
      change z * x ^ n = x ^ (n+1) * y at hy
      rw [pow_succ', mul_comm x, mul_assoc] at hy
      have hn : x ^ n ∈ nonZeroDivisors R := pow_mem hx n
      rw [mul_comm z, mul_cancel_left_mem_nonZeroDivisors hn] at hy
      exact Ideal.mem_span_singleton.mpr ⟨y, hy⟩
  have hs : Function.Surjective (f.comp g) := by
    refine (Submodule.mkQ_surjective _).comp ?_
    rintro ⟨z, hz⟩
    change z ∈ (Ideal.span {x}) ^ n at hz
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz
    obtain ⟨y, hy⟩ := hz
    exact ⟨y, Subtype.ext (by change y * x ^ n = z; simpa [mul_comm] using hy.symm)⟩
  let e : (R ⧸ I) ≃ₗ[R] ConormalGraded I n :=
    (Submodule.quotEquivOfEq I _ hk).trans ((f.comp g).quotKerEquivOfSurjective hs)
  let e' : (R ⧸ I) ≃ₗ[R ⧸ I] ConormalGraded I n :=
    { e.toAddEquiv with
      map_smul' := by
        intro r m
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        exact e.map_smul r m }
  exact Module.Free.of_equiv e'

lemma local4 : IsLocalRing (ZMod 4) := by
  letI : Fact (1 < 4) := ⟨by decide⟩
  refine IsLocalRing.of_is_unit_or_is_unit_of_add_one ?_
  intro a b hab
  simp only [isUnit_iff_exists_inv]
  have h : ∀ a b : ZMod 4, a + b = 1 → (∃ c, a * c = 1) ∨ (∃ c, b * c = 1) := by decide
  exact h a b hab

lemma local8 : IsLocalRing (ZMod 8) := by
  letI : Fact (1 < 8) := ⟨by decide⟩
  refine IsLocalRing.of_is_unit_or_is_unit_of_add_one ?_
  intro a b hab
  simp only [isUnit_iff_exists_inv]
  have h : ∀ a b : ZMod 8, a + b = 1 → (∃ c, a * c = 1) ∨ (∃ c, b * c = 1) := by decide
  exact h a b hab

lemma max4 : (Ideal.span {(2 : ZMod 4)}).IsMaximal := by
  letI := local4
  rw [IsLocalRing.isMaximal_iff]
  ext a
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_exists_inv, Ideal.mem_span_singleton]
  have h : ∀ a : ZMod 4, (∃ c, a = 2 * c) ↔ ¬ ∃ c, a * c = 1 := by decide
  exact h a

lemma max8 : (Ideal.span {(2 : ZMod 8)}).IsMaximal := by
  letI := local8
  rw [IsLocalRing.isMaximal_iff]
  ext a
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_exists_inv, Ideal.mem_span_singleton]
  have h : ∀ a : ZMod 8, (∃ c, a = 2 * c) ↔ ¬ ∃ c, a * c = 1 := by decide
  exact h a

lemma part3 : part3_not_generated_by_regular_seq := by
  let I : Ideal (ZMod 4) := Ideal.span {2}
  letI := local4
  letI := max4
  change IsLocalRing (ZMod 4) ∧ IsNoetherianRing (ZMod 4) ∧ I.IsMaximal ∧
    (∀ n, Module.Free (ZMod 4 ⧸ I) (ConormalGraded I n)) ∧ _
  refine ⟨local4, inferInstance, max4, ?_, ?_⟩
  · intro n
    letI := Ideal.Quotient.field I
    infer_instance
  · rintro ⟨rs, hr, he⟩
    cases rs with
    | nil =>
      have h : (2 : ZMod 4) ∈ I := Ideal.mem_span_singleton_self _
      change (2 : ZMod 4) ∈ Ideal.span {2} at h
      rw [← he, Ideal.ofList_nil] at h
      exact (by decide : (2 : ZMod 4) ≠ 0) h
    | cons a rs =>
      have ha := ((RingTheory.Sequence.isRegular_cons_iff (ZMod 4) a rs).mp hr).1
      have hu : IsUnit a := isUnit_iff_mem_nonZeroDivisors_of_finite.mpr
        (isRegular_iff_mem_nonZeroDivisors.mp ⟨ha, fun b c h => ha (by simpa [mul_comm] using h)⟩)
      have hm : a ∈ I := by
        change a ∈ Ideal.span {(2 : ZMod 4)}
        rw [← he]
        exact Ideal.subset_span (by simp)
      exact max4.ne_top (I.eq_top_of_isUnit_mem hm hu)

lemma part4 : part4_conormal_not_always_free := by
  let I : Ideal (ZMod 8) := Ideal.span {4}
  let m : Ideal (ZMod 8) := Ideal.span {2}
  change IsLocalRing (ZMod 8) ∧ IsNoetherianRing (ZMod 8) ∧ m.IsMaximal ∧ I ≤ m ∧ _
  refine ⟨local8, inferInstance, max8, ?_, ?_⟩
  · exact (Ideal.span_singleton_le_iff_mem m).mpr (Ideal.mem_span_singleton.mpr ⟨2, by decide⟩)
  · intro hfree
    letI := hfree
    have h4 : (4 : ZMod 8) ∈ I ^ 1 := by
      rw [pow_one]
      exact Ideal.mem_span_singleton_self (4 : ZMod 8)
    have hbot : I * I = ⊥ := by
      change Ideal.span {(4 : ZMod 8)} * Ideal.span {4} = ⊥
      rw [Ideal.span_singleton_mul_span_singleton, show (4 : ZMod 8) * 4 = 0 by decide,
        Ideal.span_singleton_eq_bot]
    have hn : (Submodule.Quotient.mk ⟨4, h4⟩ : ConormalGraded I 1) ≠ 0 := by
      intro hz
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_top_iff] at hz
      change (4 : ZMod 8) ∈ I * I ^ 1 at hz
      rw [pow_one, hbot] at hz
      exact (by decide : (4 : ZMod 8) ≠ 0) hz
    letI : Nontrivial (ConormalGraded I 1) := ⟨⟨_, 0, hn⟩⟩
    have he : Ideal.Quotient.mk I (2 : ZMod 8) = 0 := by
      apply (eq_of_smul_eq_smul (α := ConormalGraded I 1))
      intro q
      obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [zero_smul]
      change (Submodule.Quotient.mk (2 • (⟨z, hz⟩ : ↥(I ^ 1))) : ConormalGraded I 1) = 0
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      rw [pow_one] at hz
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hz
      change (2 : ZMod 8) * z = 0
      rw [hy, ← mul_assoc, show (2 : ZMod 8) * 4 = 0 by decide, zero_mul]
    have hm := (Ideal.Quotient.eq_zero_iff_mem.mp he)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hm
    exact (by decide : ¬ ∃ y : ZMod 8, (2 : ZMod 8) = 4 * y) ⟨y, hy⟩

end OMA.P_mo_325857

open OMA.P_mo_325857

theorem OMA.solution : type_of% @OMA.S_mo_325857.main :=
  ⟨free_maximal, free_principal, part3, part4⟩
