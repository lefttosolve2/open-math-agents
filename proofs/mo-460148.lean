import OMAStatements.S_mo_460148

namespace OMA.S_mo_460148

open scoped TensorProduct

noncomputable section

lemma comm_mem (a b : Mat) : a * b - b * a ∈ Commutators Mat :=
  Submodule.subset_span ⟨a, b, rfl⟩

lemma decomp_eq (x : Mat) : x - ((x 0 0 + x 1 1) / 2) • (1 : Mat) =
    (Matrix.single 0 0 1 * Matrix.single 0 1 (x 0 1) - Matrix.single 0 1 (x 0 1) * Matrix.single 0 0 1)
    + (Matrix.single 1 0 (x 1 0) * Matrix.single 0 0 1 - Matrix.single 0 0 1 * Matrix.single 1 0 (x 1 0))
    + (Matrix.single 0 1 ((x 0 0 - x 1 1)/2) * Matrix.single 1 0 1
        - Matrix.single 1 0 1 * Matrix.single 0 1 ((x 0 0 - x 1 1)/2)) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.single_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

lemma decomp (x : Mat) : x - ((x 0 0 + x 1 1) / 2) • (1 : Mat) ∈ Commutators Mat := by
  rw [decomp_eq]
  exact Submodule.add_mem _ (Submodule.add_mem _ (comm_mem _ _) (comm_mem _ _)) (comm_mem _ _)

lemma ker_trace : LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℚ ℚ) = Commutators Mat := by
  apply le_antisymm
  · intro x hx
    have h := decomp x
    simp only [LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace_fin_two] at hx
    rw [hx] at h
    simpa using h
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, b, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Matrix.traceLinearMap_apply]
    rw [Matrix.trace_mul_comm a b, sub_self]


lemma mk_eq (x : Mat) : (Submodule.Quotient.mk x : HH0 Mat) =
    ((x 0 0 + x 1 1) / 2) • (Submodule.Quotient.mk 1 : HH0 Mat) := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  exact decomp x

lemma karoubiD_zero : karoubiD Mat = 0 := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [mk_eq, map_smul]
    have : karoubiD Mat (Submodule.Quotient.mk 1) = 0 := by
      change (formCommutators Mat).mkQ (universalD Mat 1) = 0
      simp [universalD]
    simp [this]

lemma karoubi_top : KaroubiH0 Mat = ⊤ := by
  change LinearMap.ker (karoubiD Mat) = ⊤
  rw [karoubiD_zero]; exact LinearMap.ker_zero

lemma trace_surj : Function.Surjective (Matrix.traceLinearMap (Fin 2) ℚ ℚ) := by
  intro c
  refine ⟨Matrix.single 0 0 c, ?_⟩
  simp

def part1 : KaroubiH0 Mat ≃ₗ[ℚ] ℚ :=
  (LinearEquiv.ofTop _ karoubi_top).trans
    ((Submodule.quotEquivOfEq _ _ ker_trace.symm).trans
      ((Matrix.traceLinearMap (Fin 2) ℚ ℚ).quotKerEquivOfSurjective trace_surj))

lemma der_one (d : Der Mat) : d.val 1 = 0 := by
  have h := d.property 1 1
  simp only [mul_one, one_mul] at h
  have : d.val 1 + d.val 1 = d.val 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel this

lemma der_comm (d : Der Mat) : Commutators Mat ≤ (Commutators Mat).comap d.val := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, b, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, map_sub]
  rw [d.property a b, d.property b a]
  have : d.val a * b + a * d.val b - (d.val b * a + b * d.val a) =
      (d.val a * b - b * d.val a) + (a * d.val b - d.val b * a) := by noncomm_ring
  rw [this]
  exact Submodule.add_mem _ (comm_mem _ _) (comm_mem _ _)

lemma part2 : ActsTrivially Mat := by
  intro d x
  have h1 := der_comm d (decomp x)
  rw [Submodule.mem_comap, map_sub, map_smul, der_one, smul_zero, sub_zero] at h1
  exact h1

def innerD (b : Mat) : Der Mat :=
  ⟨LinearMap.mulLeft ℚ b - LinearMap.mulRight ℚ b, fun x y => by
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    noncomm_ring⟩

lemma innerD_apply (b x : Mat) : (innerD b).val x = b * x - x * b := rfl

lemma der_basis (d : Der Mat) (i j : Fin 2) :
    d.val (Matrix.single i j 1) =
      (d.val (Matrix.single 0 0 1) * Matrix.single 0 0 1 + d.val (Matrix.single 1 0 1) * Matrix.single 0 1 1)
        * Matrix.single i j 1 -
      Matrix.single i j 1 *
      (d.val (Matrix.single 0 0 1) * Matrix.single 0 0 1 + d.val (Matrix.single 1 0 1) * Matrix.single 0 1 1) := by
  have key : ∀ k : Fin 2, Matrix.single i j (1:ℚ) * d.val (Matrix.single k 0 1) =
      d.val (Matrix.single i j 1 * Matrix.single k 0 1) - d.val (Matrix.single i j 1) * Matrix.single k 0 1 := by
    intro k
    rw [d.property]; abel
  rw [mul_add, add_mul, ← mul_assoc, ← mul_assoc, key 0, key 1]
  have hX : d.val (Matrix.single i j 1) * Matrix.single 0 0 1 +
      d.val (Matrix.single i j 1) * Matrix.single 1 1 1 = d.val (Matrix.single i j 1) := by
    rw [← mul_add]
    have : (Matrix.single 0 0 1 + Matrix.single 1 1 1 : Mat) = 1 := by
      rw [← Matrix.sum_single_one, Fin.sum_univ_two]
    rw [this, mul_one]
  clear key
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hX;
     simp [mul_assoc, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, sub_mul];
     nth_rewrite 1 [← hX]; abel)

lemma der_inner (d : Der Mat) : ∃ a : Mat, d = innerD a := by
  refine ⟨d.val (Matrix.single 0 0 1) * Matrix.single 0 0 1 +
    d.val (Matrix.single 1 0 1) * Matrix.single 0 1 1, ?_⟩
  apply Subtype.ext
  refine (Matrix.stdBasis ℚ (Fin 2) (Fin 2)).ext fun p => ?_
  obtain ⟨i, j⟩ := p
  rw [Matrix.stdBasis_eq_single, der_basis d i j]
  rfl

lemma inner_eq (a : Mat) : innerD a =
    bracket (innerD (Matrix.single 0 0 1)) (innerD (Matrix.single 0 1 (a 0 1))) +
    bracket (innerD (Matrix.single 1 0 (a 1 0))) (innerD (Matrix.single 0 0 1)) +
    bracket (innerD (Matrix.single 0 1 ((a 0 0 - a 1 1) / 2))) (innerD (Matrix.single 1 0 1)) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  simp only [Submodule.coe_add, LinearMap.add_apply, bracket, LinearMap.sub_apply,
    LinearMap.comp_apply, innerD_apply]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.single_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

lemma h1_zero (f : Der Mat →ₗ[ℚ] HH0 Mat) (hf : f ∈ trivialH1 Mat) : f = 0 := by
  apply LinearMap.ext
  intro d
  obtain ⟨a, rfl⟩ := der_inner d
  rw [inner_eq, map_add, map_add, hf, hf, hf]
  simp

end

end OMA.S_mo_460148

theorem OMA.solution : type_of% @OMA.S_mo_460148.main := by
  refine ⟨⟨OMA.S_mo_460148.part1⟩, OMA.S_mo_460148.part2, ?_⟩
  intro V _ _
  refine ⟨fun e => ?_⟩
  have h : e.symm (0, 1) = e.symm 0 := by
    apply Subtype.ext
    rw [OMA.S_mo_460148.h1_zero _ (e.symm (0, 1)).property,
      OMA.S_mo_460148.h1_zero _ (e.symm 0).property]
  have := congrArg Prod.snd (e.symm.injective h)
  simp at this
