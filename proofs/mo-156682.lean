import OMAStatements.S_mo_156682

namespace OMA.X_mo_156682

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups LinearAlgebra.Projectivization commutatorElement

instance : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev F := ZMod 17
abbrev G := Matrix.SpecialLinearGroup (Fin 5) F
abbrev Points := ℙ F (Fin 5 → F)

lemma diag_as_transvections {i j : Fin 5} (hij : i ≠ j) {a : F} (ha : a ≠ 0) :
    diag2n hij a ha =
      transvection hij (a - 1) * transvection hij.symm 1 *
        transvection hij (a⁻¹ - 1) * transvection hij.symm (-a) := by
  apply Subtype.ext
  simp only [diag2n_coe, coe_mul, transvection_coe, mul_add, add_mul, one_mul, mul_one,
    Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij _, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _]
  ext u v
  simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hu : u = i <;> by_cases hu' : u = j <;>
    by_cases hv : v = i <;> by_cases hv' : v = j <;> by_cases huv : u = v <;>
    simp_all [eq_comm] <;> field_simp <;> ring

lemma transvection_induction (P : G → Prop)
    (ht : ∀ (i j : Fin 5) (hij : i ≠ j) (a : F), P (transvection hij a))
    (hm : ∀ A B, P A → P B → P (A * B)) (A : G) : P A := by
  apply diagonal_transvection_induction' P A _ ht hm
  intro i j hij a ha
  rw [diag_as_transvections hij ha]
  exact hm _ _ (hm _ _ (hm _ _ (ht i j hij _) (ht j i hij.symm _)) (ht i j hij _))
    (ht j i hij.symm _)

lemma distinct_middle (i j : Fin 5) : ∃ k : Fin 5, i ≠ k ∧ k ≠ j := by
  have h : ∀ a b : Fin 5, ∃ k : Fin 5, a ≠ k ∧ k ≠ b := by decide
  exact h i j

lemma single_mul_cases (i j k l : Fin 5) (a b : F) :
    Matrix.single i j a * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else 0 := by
  by_cases h : j = k
  · subst k
    simp
  · rw [if_neg h]
    exact Matrix.single_mul_single_of_ne a i j k h b

lemma comm_eq_of_mul {H : Type} [Group H] {A B C : H} (h : A * B = C * (B * A)) :
    ⁅A, B⁆ = C := by
  rw [commutatorElement_def, h]
  simp only [← mul_assoc, mul_inv_cancel_right]

lemma transvection_commutator {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (a : F) :
    ⁅transvection hik a, transvection hkj (1 : F)⁆ = transvection hij a := by
  have h :
      transvection hik a * transvection hkj (1 : F) =
        transvection hij a * (transvection hkj (1 : F) * transvection hik a) := by
    apply Subtype.ext
    simp only [coe_mul, transvection_coe, mul_add, add_mul, one_mul, mul_one,
      single_mul_cases, if_neg hij.symm, if_neg hkj.symm, add_zero]
    ac_rfl
  exact comm_eq_of_mul h

lemma perfect_G : commutator G = ⊤ := by
  apply le_antisymm le_top
  intro A _
  apply transvection_induction (fun M => M ∈ commutator G) _ (fun _ _ => mul_mem) A
  intro i j hij a
  obtain ⟨k, hik, hkj⟩ := distinct_middle i j
  rw [← transvection_commutator hij hik hkj a]
  exact Subgroup.subset_closure
    ⟨transvection hik a, Subgroup.mem_top _, transvection hkj 1, Subgroup.mem_top _, rfl⟩

lemma lineStab_generates : (⨆ p : Points, lineStab p.submodule) = (⊤ : Subgroup G) := by
  apply le_antisymm le_top
  intro A _
  apply transvection_induction (fun M => M ∈ ⨆ p : Points, lineStab p.submodule) _
    (fun _ _ => mul_mem) A
  intro i j hij a
  let ei : Fin 5 → F := Pi.single i 1
  have hei : ei ≠ 0 := by
    intro hz
    have h := congrFun hz i
    simp [ei] at h
  let p : Points := Projectivization.mk F ei hei
  apply (le_iSup (fun p : Points => lineStab p.submodule) p)
  dsimp only [p]
  rw [Projectivization.submodule_mk]
  exact SL2Gen.transvection_mem_lineStab hij a

noncomputable def iwasawa_G : MulAction.IwasawaStructure G Points where
  T p := lineStab p.submodule
  is_comm p := by
    rw [← Projectivization.mk_rep p, Projectivization.submodule_mk]
    exact lineStab_isMulCommutative_of_span p.rep p.rep_nonzero
  is_conj g p := by
    rw [PSL.smul_submodule, lineStab_smul]
  is_generator := lineStab_generates

lemma center_G : Subgroup.center G = ⊥ := by
  apply le_antisymm _ bot_le
  intro A hA
  obtain ⟨a, ha, haA⟩ := mem_center_iff.mp hA
  have hfield : ∀ a : F, a ^ 5 = 1 → a = 1 := by decide
  have ha' : a ^ 5 = 1 := by simpa using ha
  have h1 := hfield a ha'
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  simpa [h1] using haA.symm

lemma faithful_G : FaithfulSMul G Points := by
  have hn : (MulAction.toPermHom G Points).ker = ⊥ :=
    Projectivization.SL_mulAction_ker.trans center_G
  have hi := (MonoidHom.ker_eq_bot_iff _).mp hn
  refine faithfulSMul_iff.2 fun a hab => hi (Equiv.ext fun p => ?_)
  change a • p = (1 : G) • p
  rw [one_smul]
  exact hab p

def diagEntries : Fin 5 → F := ![1, 2, 4, 4, 8]

def element : G :=
  ⟨diagonal diagEntries, by rw [det_diagonal]; decide⟩

lemma element_pow_mat (n : ℕ) : (element ^ n).val = diagonal (fun i => diagEntries i ^ n) := by
  rw [coe_pow, show element.val = diagonal diagEntries by rfl, diagonal_pow]
  rfl

lemma element_pow8 : element ^ 8 = 1 := by
  apply Subtype.ext
  rw [element_pow_mat]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [diagonal_apply_eq, coe_one, one_apply_eq]
    fin_cases i <;> decide
  · simp [h]

lemma element_pow4 : element ^ 4 ≠ 1 := by
  intro h
  have hh := congrArg (fun A : G => A.val 1 1) h
  change (element ^ 4).val 1 1 = (1 : G).val 1 1 at hh
  rw [element_pow_mat, diagonal_apply_eq, coe_one, one_apply_eq] at hh
  exact (by decide : diagEntries 1 ^ 4 ≠ (1 : F)) hh

lemma simple_G : IsSimpleGroup G := by
  have hn : element ≠ 1 := by
    intro h
    apply element_pow4
    simp [h]
  let : Nontrivial G := ⟨⟨element, 1, hn⟩⟩
  exact MulAction.IwasawaStructure.isSimpleGroup perfect_G iwasawa_G faithful_G

lemma element_order : orderOf element = 8 := by
  have hp : Nat.Prime 2 := by decide
  let : Fact (Nat.Prime 2) := ⟨hp⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 2) element_pow4 element_pow8

def swapConjugator : G :=
  transvection (by decide : (1 : Fin 5) ≠ 4) 1 *
    transvection (by decide : (4 : Fin 5) ≠ 1) (-1) *
    transvection (by decide : (1 : Fin 5) ≠ 4) 1

lemma square_conjugacy : IsConj (element ^ 2) (element ^ 2)⁻¹ := by
  have h : swapConjugator * element ^ 2 = element ^ 6 * swapConjugator := by
    apply Subtype.ext
    simp only [coe_mul, element_pow_mat]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hi : element ^ 6 = (element ^ 2)⁻¹ := by
    have hp : element ^ 6 * element ^ 2 = 1 := by
      rw [← pow_add]
      exact element_pow8
    exact (@eq_inv_iff_mul_eq_one G _ (element ^ 6) (element ^ 2)).mpr hp
  apply isConj_iff.mpr
  refine ⟨swapConjugator, ?_⟩
  rw [h, hi]
  simp [mul_assoc]

def groupTrace (A : G) : F := Matrix.trace A.val

lemma trace_invariant {A B : G} (h : IsConj A B) : groupTrace A = groupTrace B := by
  obtain ⟨U, hU⟩ := isConj_iff.mp h
  calc
    groupTrace A = groupTrace (U⁻¹ * (U * A)) := by simp
    _ = groupTrace (U * A * U⁻¹) := by
      simp only [groupTrace, coe_mul]
      exact Matrix.trace_mul_comm _ _
    _ = groupTrace B := congrArg groupTrace hU

lemma trace_pow (k : ℕ) : groupTrace (element ^ k) = ∑ i : Fin 5, diagEntries i ^ k := by
  rw [groupTrace, element_pow_mat, Matrix.trace_diagonal]

lemma trace_element : groupTrace element = 2 := by
  have h := trace_pow 1
  rw [pow_one] at h
  exact h.trans (by decide)

lemma trace_cube : groupTrace (element ^ 3) = 3 :=
  (trace_pow 3).trans (by decide)

lemma trace_fifth : groupTrace (element ^ 5) = 16 :=
  (trace_pow 5).trans (by decide)

lemma trace_seventh : groupTrace (element ^ 7) = 0 :=
  (trace_pow 7).trans (by decide)

end OMA.X_mo_156682

open OMA.X_mo_156682

theorem OMA.solution : type_of% @OMA.S_mo_156682.main := by
  refine ⟨G, inferInstance, inferInstance, simple_G, element,
    element_order, square_conjugacy, ?_, ?_, ?_⟩
  · intro h
    have h' := trace_invariant h
    rw [trace_element, trace_cube] at h'
    exact (by decide : (2 : F) ≠ 3) h'
  · intro h
    have h' := trace_invariant h
    rw [trace_element, trace_fifth] at h'
    exact (by decide : (2 : F) ≠ 16) h'
  · intro h
    have h' := trace_invariant h
    rw [trace_element, trace_seventh] at h'
    exact (by decide : (2 : F) ≠ 0) h'
