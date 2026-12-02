import OMAStatements.S_mo_127257
import Mathlib

namespace D8Hodge
open OMA.S_mo_127257
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
lemma vertical (d : Hodge V) {y : V} (hy : (0,y) ∈ d.val.1) : y=0 := by
  have hc : (0,-y) ∈ d.val.1 := by simpa using d.val.1.neg_mem hy
  have hd : (0,-y) ∈ d.val.2 := (d.property.2.2.2 0 y).mp hy
  have hz := Submodule.disjoint_def.mp d.property.1.disjoint (0,-y) hc hd
  have := congrArg Prod.snd hz
  simpa using this
noncomputable def fstMap (d : Hodge V) : d.val.1 →ₗ[ℝ] V :=
  (LinearMap.fst ℝ V V).comp d.val.1.subtype
lemma fst_bijective (d : Hodge V) : Function.Bijective (fstMap d) := by
  constructor
  · intro u v huv
    change u.val.1=v.val.1 at huv
    apply Subtype.ext
    apply Prod.ext huv
    have hm : (0,u.val.2-v.val.2) ∈ d.val.1 := by
      have hh := d.val.1.sub_mem u.property v.property
      change (u.val.1-v.val.1,u.val.2-v.val.2) ∈ d.val.1 at hh
      simpa only [huv,sub_self] using hh
    exact sub_eq_zero.mp (vertical d hm)
  · intro x
    have hm : (x,0) ∈ d.val.1 ⊔ d.val.2 := by
      rw [d.property.1.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hm
    have hvc : (v.1,-v.2) ∈ d.val.1 := by
      apply (d.property.2.2.2 v.1 (-v.2)).mpr
      simpa using hv
    refine ⟨⟨u+(v.1,-v.2),d.val.1.add_mem hu hvc⟩,?_⟩
    change u.1+v.1=x
    exact congrArg Prod.fst he
noncomputable def fstEquiv (d : Hodge V) : d.val.1 ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective (fstMap d) (fst_bijective d)
noncomputable def recoverMap (d : Hodge V) : V →ₗ[ℝ] V :=
  - ((LinearMap.snd ℝ V V).comp d.val.1.subtype).comp (fstEquiv d).symm.toLinearMap
lemma fst_inv (d : Hodge V) (x : V) : ((fstEquiv d).symm x).val.1=x :=
  (fstEquiv d).apply_symm_apply x
lemma neg_recover (d : Hodge V) (x : V) : -recoverMap d x=((fstEquiv d).symm x).val.2 := by
  simp [recoverMap]
lemma graph_recover (d : Hodge V) (x y : V) : (x,y) ∈ d.val.1 ↔ y= -recoverMap d x := by
  rw [neg_recover]
  constructor
  · intro h
    have he : (fstEquiv d).symm x=⟨(x,y),h⟩ := by
      apply (fstEquiv d).injective
      rw [(fstEquiv d).apply_symm_apply]
      rfl
    rw [he]
  · intro he
    have hh : (x,y)=((fstEquiv d).symm x).val :=
      Prod.ext (fst_inv d x).symm he
    rw [hh]
    exact ((fstEquiv d).symm x).property
lemma recover_square (d : Hodge V) (x : V) : recoverMap d (recoverMap d x)= -x := by
  have hm := (graph_recover d x (-recoverMap d x)).mpr rfl
  have hi := d.property.2.1 x (-recoverMap d x) hm
  simp only [neg_neg] at hi
  have hh := (graph_recover d (recoverMap d x) x).mp hi
  have hh' := congrArg Neg.neg hh
  simpa using hh'.symm
noncomputable def recover (d : Hodge V) : ComplexStructure V :=
  ⟨recoverMap d,recover_square d⟩
lemma graph_compl (J : ComplexStructure V) : IsCompl (-J.val).graph J.val.graph := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro ⟨x,y⟩ hp hn
    change y= -J.val x at hp
    change y=J.val x at hn
    have he : y= -y := hp.trans (congrArg Neg.neg hn.symm)
    have hy2 : (2 : ℝ) • y=0 := by
      calc
        (2 : ℝ) • y=y+y := two_smul ℝ y
        _=y+(-y) := congrArg (fun z : V => y+z) he
        _=0 := add_neg_cancel y
    have hy : y=0 := (smul_eq_zero.mp hy2).resolve_left (by norm_num)
    have hj : J.val x=0 := hn.symm.trans hy
    have hx : -x=0 := by rw [← J.property x,hj,map_zero]
    exact Prod.ext (neg_eq_zero.mp hx) hy
  · apply codisjoint_iff.mpr
    apply top_le_iff.mp
    rintro ⟨x,y⟩ _
    let a : V := (1/2 : ℝ) • (x+J.val y)
    let b : V := (1/2 : ℝ) • (x-J.val y)
    refine Submodule.mem_sup.mpr ⟨(a,-J.val a),rfl,(b,J.val b),rfl,?_⟩
    apply Prod.ext
    · change a+b=x
      dsimp [a,b]
      module
    · change -J.val a+J.val b=y
      dsimp [a,b]
      simp only [map_smul,map_add,map_sub,J.property]
      module
noncomputable def construct (J : ComplexStructure V) : Hodge V := by
  refine ⟨((-J.val).graph,J.val.graph),graph_compl J,?_,?_,?_⟩
  · intro x y hy
    change y= -J.val x at hy
    change x= -J.val (-y)
    rw [map_neg,neg_neg,hy,map_neg,J.property,neg_neg]
  · intro x y hy
    change y=J.val x at hy
    change x=J.val (-y)
    rw [map_neg,hy,J.property,neg_neg]
  · intro x y
    change (y= -J.val x) ↔ (-y=J.val x)
    constructor <;> intro h <;> simpa using congrArg Neg.neg h
lemma hodge_ext_first {d e : Hodge V} (he : d.val.1=e.val.1) : d=e := by
  apply Subtype.ext
  apply Prod.ext he
  apply Submodule.ext
  rintro ⟨x,y⟩
  have hd : (x,y) ∈ d.val.2 ↔ (x,-y) ∈ d.val.1 := by
    simpa only [neg_neg] using (d.property.2.2.2 x (-y)).symm
  have he' : (x,y) ∈ e.val.2 ↔ (x,-y) ∈ e.val.1 := by
    simpa only [neg_neg] using (e.property.2.2.2 x (-y)).symm
  rw [hd,he,he']
lemma construct_injective : Function.Injective (construct (V:=V)) := by
  intro J K he
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have hm : (x,-J.val x) ∈ (construct J).val.1 := rfl
  rw [he] at hm
  change -J.val x= -K.val x at hm
  exact neg_injective hm
lemma construct_surjective : Function.Surjective (construct (V:=V)) := by
  intro d
  refine ⟨recover d,?_⟩
  apply hodge_ext_first
  ext p
  change (p.2= -recoverMap d p.1) ↔ p ∈ d.val.1
  exact (graph_recover d p.1 p.2).symm
noncomputable def equivalence : ComplexStructure V ≃ Hodge V :=
  Equiv.ofBijective construct ⟨construct_injective,construct_surjective⟩
lemma full : type_of% @OMA.S_mo_127257.main := by
  intro H _ _ _
  exact ⟨equivalence (V:=RSpace H),fun J x y => Iff.rfl⟩
end
end D8Hodge


theorem OMA.solution : type_of% @OMA.S_mo_127257.main := D8Hodge.full
