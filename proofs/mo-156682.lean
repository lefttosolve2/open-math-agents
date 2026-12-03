import OMAStatements.S_mo_156682
import Mathlib
namespace D8FusionAlgebra
instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩
open Matrix Matrix.SpecialLinearGroup
open scoped commutatorElement
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

lemma ext_action {A B : Matrix.SpecialLinearGroup ι F} (h : ∀ w : ι → F,A • w=B • w) : A=B := by
  apply Subtype.ext
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  simpa only [Matrix.SpecialLinearGroup.smul_def,Matrix.smul_eq_mulVec] using h w
lemma trans_action {i j : ι} (hij : i≠j) (c : F) (w : ι → F) (k : ι) :
    (transvection hij c • w) k=w k+if k=i then c*w j else 0 := by
  simp [Matrix.SpecialLinearGroup.smul_def,transvection_coe,Matrix.add_mulVec,
    Matrix.single_mulVec_eq,Pi.single_apply,smul_eq_mul]
lemma diag_action {i j : ι} (hij : i≠j) (a : F) (ha : a≠0) (w : ι → F) (k : ι) :
    (diag2n hij a ha • w) k=(if k=i then a else if k=j then a⁻¹ else 1)*w k := by
  simp [Matrix.SpecialLinearGroup.smul_def,diag2n_coe,Matrix.mulVec_diagonal]

lemma diag_decompose {i j : ι} (hij : i≠j) (a : F) (ha : a≠0) :
    diag2n hij a ha = transvection hij a * transvection hij.symm (-a⁻¹) *
      transvection hij a * transvection hij (-1) * transvection hij.symm 1 *
      transvection hij (-1) := by
  apply ext_action
  intro w
  funext k
  simp only [mul_smul,trans_action,diag_action]
  by_cases hki : k=i
  · subst k
    simp [hij,hij.symm]
    field_simp
    ring
  · by_cases hkj : k=j
    · subst k
      simp [hij,hij.symm]
      field_simp
      ring
    · simp [hki,hkj]

lemma diag_inv {i j : ι} (hij : i≠j) (a : F) (ha : a≠0) :
    (diag2n hij a ha)⁻¹=diag2n hij a⁻¹ (inv_ne_zero ha) := by
  apply inv_eq_of_mul_eq_one_left
  apply ext_action
  intro w
  funext k
  simp only [mul_smul,diag_action]
  by_cases hki : k=i
  · subst k; simp [hij,hij.symm,ha]
  · by_cases hkj : k=j
    · subst k; simp [hij,hij.symm,ha]
    · simp [hki,hkj]

lemma comm_diag_trans {i j : ι} (hij : i≠j) (a : F) (ha : a≠0) (t : F) :
    ⁅diag2n hij a ha,transvection hij t⁆=transvection hij (t*(a^2-1)) := by
  rw [commutatorElement_def,diag_inv,transvection_inv]
  apply ext_action
  intro w
  funext k
  simp only [mul_smul,trans_action,diag_action]
  by_cases hki : k=i
  · subst k
    simp [hij,hij.symm]
    field_simp
    ring
  · by_cases hkj : k=j
    · subst k; simp [hij,hij.symm,ha]
    · simp [hki,hkj]

lemma transvection_perfect {i j : ι} (hij : i≠j) (a : F) (ha : a≠0)
    (ha2 : a^2≠1) (t : F) :
    transvection hij t ∈ commutator (Matrix.SpecialLinearGroup ι F) := by
  have hne : a^2-1≠0 := sub_ne_zero.mpr ha2
  rw [show t=(t/(a^2-1))*(a^2-1) by exact (div_mul_cancel₀ t hne).symm,
    ← comm_diag_trans hij a ha]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

lemma transvection_induction [Nontrivial ι] (P : Matrix.SpecialLinearGroup ι F → Prop)
    (ht : ∀ i j (hij : i≠j) (t : F),P (transvection hij t))
    (hm : ∀ A B,P A→P B→P (A*B)) (A : Matrix.SpecialLinearGroup ι F) : P A := by
  apply diagonal_transvection_induction' P A
  · intro i j hij a ha
    rw [diag_decompose hij a ha]
    repeat' apply hm
    all_goals apply ht
  · exact ht
  · exact hm

lemma perfect [Nontrivial ι] (a : F) (ha : a≠0) (ha2 : a^2≠1) :
    commutator (Matrix.SpecialLinearGroup ι F)=⊤ := by
  apply le_antisymm le_top
  intro A _
  exact transvection_induction _ (fun i j hij t=>transvection_perfect hij a ha ha2 t)
    (fun A B hA hB=>Subgroup.mul_mem _ hA hB) A
end D8FusionAlgebra

namespace D8FusionSimple
open Matrix Matrix.SpecialLinearGroup D8FusionAlgebra
open scoped LinearAlgebra.Projectivization Pointwise
abbrev F := ZMod 17
abbrev G := Matrix.SpecialLinearGroup (Fin 5) F
abbrev PG := Matrix.ProjectiveSpecialLinearGroup (Fin 5) F

lemma line_gen : (⨆ p : ℙ F (Fin 5 → F),lineStab p.submodule)=(⊤ : Subgroup G) := by
  apply le_antisymm le_top
  intro A _
  apply D8FusionAlgebra.transvection_induction _ _ _ A
  · intro i j hij t
    let p : ℙ F (Fin 5 → F) := Projectivization.mk F (Pi.single i 1) (Pi.single_ne_zero_iff.mpr one_ne_zero)
    apply (le_iSup (fun p : ℙ F (Fin 5 → F)=>lineStab p.submodule) p)
    simpa only [p,Projectivization.submodule_mk] using SL2Gen.transvection_mem_lineStab hij t
  · intro A B hA hB
    exact Subgroup.mul_mem _ hA hB
lemma projective_gen : iSup (PSL.iwasawaT (F:=F) (ι:=Fin 5))=⊤ := by
  change (⨆ p : ℙ F (Fin 5 → F),Subgroup.map
    (QuotientGroup.mk' (Subgroup.center G)) (lineStab p.submodule))=⊤
  rw [← Subgroup.map_iSup,line_gen]
  exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)

noncomputable def iwasawa : MulAction.IwasawaStructure PG (ℙ F (Fin 5 → F)) where
  T := PSL.iwasawaT
  is_comm p := by
    have hSL : IsMulCommutative (lineStab (F:=F) (ι:=Fin 5) p.submodule) := by
      rw [← Projectivization.mk_rep p,Projectivization.submodule_mk]
      exact lineStab_isMulCommutative_of_span p.rep p.rep_nonzero
    exact Subgroup.map_isMulCommutative _ _
  is_conj g p := by
    obtain ⟨gSL,rfl⟩ := QuotientGroup.mk_surjective g
    rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
    change Subgroup.map _ _ = _
    rw [PSL.smul_submodule,Matrix.SpecialLinearGroup.lineStab_smul,PSL.iwasawaT_map_conj] <;> rfl
  is_generator := projective_gen

lemma projective_simple : IsSimpleGroup PG := by
  letI : Group.IsPerfect G := ⟨D8FusionAlgebra.perfect (2:F) (by decide) (by decide)⟩
  have hcomm : commutator PG=⊤ := (inferInstance : Group.IsPerfect PG).commutator_eq_top
  exact MulAction.IwasawaStructure.isSimpleGroup hcomm iwasawa inferInstance
private def scalar_fifth : ∀ a : F,a^5=1→a=1 := by decide
lemma center_trivial : Subgroup.center G=⊥ := by
  apply le_antisymm ?_ bot_le
  intro A hA
  rw [Subgroup.mem_bot]
  obtain ⟨r,hr,hscalar⟩:=Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  have hr1 : r=1 := scalar_fifth r (by simpa using hr)
  apply Subtype.ext
  simpa [hr1] using hscalar.symm
lemma simple : IsSimpleGroup G := by
  letI := projective_simple
  let e : PG ≃* G := (QuotientGroup.quotientMulEquivOfEq center_trivial).trans QuotientGroup.quotientBot
  exact e.symm.isSimpleGroup
end D8FusionSimple

namespace D8Fusion
open Matrix
abbrev F := ZMod 17
abbrev G := Matrix.SpecialLinearGroup (Fin 5) F

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def x : G := ⟨Matrix.diagonal ![1,4,4,2,8], by decide⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def b : G := ⟨!![-1,0,0,0,0; 0,1,0,0,0; 0,0,1,0,0; 0,0,0,0,1; 0,0,0,1,0],by decide⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def pow_four : x^4≠1 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def pow_eight : x^8=1 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def bb : b*b=1 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def conjugacy_six : b*(x^2)*b=x^6 := by decide
lemma conjugacy : b*(x^2)*b⁻¹=(x^2)⁻¹ := by
  have hb : b⁻¹=b := inv_eq_of_mul_eq_one_left bb
  have hx : (x^2)⁻¹=x^6 := inv_eq_of_mul_eq_one_left (by rw [← pow_add]; exact pow_eight)
  rw [hb,hx]
  exact conjugacy_six
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def tr3 : Matrix.trace (x : Matrix (Fin 5) (Fin 5) F)≠Matrix.trace ((x^3 : G) : Matrix (Fin 5) (Fin 5) F) := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def tr5 : Matrix.trace (x : Matrix (Fin 5) (Fin 5) F)≠Matrix.trace ((x^5 : G) : Matrix (Fin 5) (Fin 5) F) := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def tr7 : Matrix.trace (x : Matrix (Fin 5) (Fin 5) F)≠Matrix.trace ((x^7 : G) : Matrix (Fin 5) (Fin 5) F) := by decide

lemma trace_conjugate {a c : G} (h : IsConj a c) :
    Matrix.trace (a : Matrix (Fin 5) (Fin 5) F)=Matrix.trace (c : Matrix (Fin 5) (Fin 5) F) := by
  have hh:=(Matrix.SpecialLinearGroup.toGL).map_isConj h
  obtain ⟨u,hu⟩:=isConj_iff.mp hh
  have he:=congrArg (fun g : Matrix.GeneralLinearGroup (Fin 5) F=>Matrix.trace (g : Matrix (Fin 5) (Fin 5) F)) hu
  simpa only [Units.val_mul,Matrix.trace_units_conj,Matrix.SpecialLinearGroup.coe_GL_coe_matrix] using he
lemma properties : orderOf x=8 ∧ IsConj (x^2) (x^2)⁻¹ ∧
    ¬IsConj x (x^3) ∧ ¬IsConj x (x^5) ∧ ¬IsConj x (x^7) := by
  refine ⟨?_,isConj_iff.mpr ⟨b,conjugacy⟩,fun h=>tr3 (trace_conjugate h),
    fun h=>tr5 (trace_conjugate h),fun h=>tr7 (trace_conjugate h)⟩
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact orderOf_eq_prime_pow (p:=2) (n:=2) pow_four pow_eight
end D8Fusion

namespace D8Fusion
lemma whole : ∃ (H : Type) (_ : Group H) (_ : Finite H),IsSimpleGroup H ∧
    ∃ y : H,orderOf y=8 ∧ IsConj (y^2) (y^2)⁻¹ ∧
      ¬IsConj y (y^3) ∧ ¬IsConj y (y^5) ∧ ¬IsConj y (y^7) :=
  ⟨G,inferInstance,inferInstance,D8FusionSimple.simple,x,properties⟩
end D8Fusion

theorem OMA.solution : type_of% @OMA.S_mo_156682.main := D8Fusion.whole
