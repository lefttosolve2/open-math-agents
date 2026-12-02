import OMAStatements.S_mo_297390
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

namespace D8Milnor
open HahnSeries
abbrev k := ZMod 2
abbrev F := LaurentSeries k
instance : CharP F 2 := charP_of_injective_algebraMap (algebraMap k F).injective 2
noncomputable abbrev O := LaurentSeries.powerSeries_as_subring k
noncomputable def residue : O →+* k :=
  PowerSeries.constantCoeff.comp (LaurentSeries.powerSeriesEquivSubring k).symm.toRingHom

lemma mem_O (x : F) : x ∈ O ↔ x=0 ∨ ∃ hx : x ≠ 0, 0 ≤ (Units.mk0 x hx : F).order := by
  constructor
  · intro hx
    by_cases hz : x=0
    · exact Or.inl hz
    refine Or.inr ⟨hz,?_⟩
    apply (HahnSeries.le_order_iff_forall hz).mpr
    intro i hi
    obtain ⟨p,_,rfl⟩ := Subring.mem_map.mp hx
    change ((p : LaurentSeries k)).coeff i=0
    simp [PowerSeries.coeff_coe,hi]
  · rintro (rfl | ⟨hx,ho⟩)
    · exact O.zero_mem
    · refine Subring.mem_map.mpr ⟨PowerSeries.X^x.order.natAbs*x.powerSeriesPart,trivial,?_⟩
      exact LaurentSeries.X_order_mul_powerSeriesPart (by
        change (x.order.natAbs : ℤ)=x.order
        exact Int.natAbs_of_nonneg ho)

lemma residue_coeff (x : O) : residue x=x.1.coeff 0 := by
  obtain ⟨p,rfl⟩ := (LaurentSeries.powerSeriesEquivSubring k).surjective x
  change PowerSeries.constantCoeff ((LaurentSeries.powerSeriesEquivSubring k).symm
    (LaurentSeries.powerSeriesEquivSubring k p)) = _
  rw [RingEquiv.symm_apply_apply,LaurentSeries.powerSeriesEquivSubring_coe_apply]
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply,Nat.cast_zero] using
    (HahnSeries.ofPowerSeries_apply_coeff (Γ:=ℤ) p 0).symm

lemma residue_surj : Function.Surjective residue := by
  intro a
  refine ⟨LaurentSeries.powerSeriesEquivSubring k (PowerSeries.C a),?_⟩
  simp [residue]

lemma residue_zero (x : O) : residue x=0 ↔
    x.1=0 ∨ ∃ hx : x.1 ≠ 0, 0 < (Units.mk0 x.1 hx : F).order := by
  rw [residue_coeff]
  by_cases hz : x.1=0
  · simp [hz]
  have ho : 0 ≤ x.1.order := by
    rcases (mem_O x.1).mp x.property with h | ⟨_,h⟩
    · exact False.elim (hz h)
    · exact h
  constructor
  · intro hc
    refine Or.inr ⟨hz,?_⟩
    have hn : x.1.order ≠ 0 := by
      intro h0
      have he : x.1.coeff x.1.order=0 := by rw [h0,hc]
      exact hz (HahnSeries.coeff_order_eq_zero.mp he)
    change 0 < x.1.order
    omega
  · rintro (h | ⟨_,hp⟩)
    · exact False.elim (hz h)
    · exact HahnSeries.coeff_eq_zero_of_lt_order hp

noncomputable def data : OMA.S_mo_297390.DVData F k where
  v u := (u : F).order
  v_one := HahnSeries.order_one
  v_mul a b := HahnSeries.order_mul a.ne_zero b.ne_zero
  v_surj z := ⟨Units.mk0 (single z 1) (by simp),by simp [HahnSeries.order_single]⟩
  v_add a b h := HahnSeries.min_order_le_order_add h
  valRing := O
  mem_valRing := mem_O
  res := residue
  res_surj := residue_surj
  res_eq_zero := residue_zero

noncomputable def phi : OMA.S_mo_297390.DVHom data data where
  toRingHom := frobenius F 2
  maps_valRing x hx := by
    change x^2 ∈ O
    exact O.pow_mem hx 2
  resRingHom := RingHom.id k
  res_comm x := by
    change O at x
    change residue x=residue (x^2)
    rw [map_pow]
    exact (show ∀ a : k, a^2=a by decide +kernel) (residue x) |>.symm

noncomputable def uniformizer : Fˣ := Units.mk0 (single 1 1) (by simp)
lemma uniformizer_v : data.v uniformizer=1 := by simp [data,uniformizer,HahnSeries.order_single]
lemma frob_uniformizer_v : data.v (Units.map phi.toRingHom.toMonoidHom uniformizer)=2 := by
  change ((uniformizer : F)^2).order=2
  simp [HahnSeries.order_pow,uniformizer,HahnSeries.order_single]
end D8Milnor

namespace D8Milnor
open OMA.S_mo_297390
variable (E : Type) [Field E]
noncomputable def rawOne : FreeAbelianGroup (Fin 1 → Eˣ) →+ Additive Eˣ :=
  FreeAbelianGroup.lift fun x => Additive.ofMul (x 0)
lemma rawOne_rel : MilnorRel 1 E ≤ (rawOne E).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro z hz
  rcases hz with ⟨x,i,a,b,rfl⟩ | ⟨x,i,j,hij,_,rfl⟩
  · have hi : i=0 := Subsingleton.elim _ _
    subst i
    change rawOne E _=0
    simp [rawOne]
  · exact False.elim (hij (Subsingleton.elim _ _))
noncomputable def oneEval : MilnorK 1 E →+ Additive Eˣ :=
  QuotientAddGroup.lift (MilnorRel 1 E) (rawOne E) (rawOne_rel E)
@[simp] lemma oneEval_symbol (x : Fin 1 → Eˣ) :
    oneEval E (milnorSymbol x)=Additive.ofMul (x 0) := by
  simp [oneEval,milnorSymbol,rawOne]

lemma symbol_mul (a b : Eˣ) :
    milnorSymbol (fun _ : Fin 1 => a*b)=
      milnorSymbol (fun _ : Fin 1 => a)+milnorSymbol (fun _ : Fin 1 => b) := by
  let x : Fin 1 → Eˣ := fun _ => 1
  have hfun (c : Eˣ) : Function.update x 0 c=(fun _ => c) := by
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    simp
  have hr : FreeAbelianGroup.of (fun _ : Fin 1 => a*b)-
      FreeAbelianGroup.of (fun _ : Fin 1 => a)-FreeAbelianGroup.of (fun _ : Fin 1 => b)
        ∈ MilnorRel 1 E := by
    apply AddSubgroup.subset_closure
    left
    exact ⟨x,0,a,b,by rw [hfun,hfun,hfun]⟩
  have he := (QuotientAddGroup.eq_zero_iff
    (FreeAbelianGroup.of (fun _ : Fin 1 => a*b)-
      FreeAbelianGroup.of (fun _ : Fin 1 => a)-FreeAbelianGroup.of (fun _ : Fin 1 => b))).mpr hr
  change milnorSymbol (fun _ : Fin 1 => a*b)-milnorSymbol (fun _ : Fin 1 => a)-
    milnorSymbol (fun _ : Fin 1 => b)=0 at he
  exact sub_eq_zero.mp (by simpa [sub_sub] using he)

noncomputable def oneSymbol : Additive Eˣ →+ MilnorK 1 E where
  toFun u := milnorSymbol (fun _ => u.toMul)
  map_zero' := by
    have h := symbol_mul E 1 1
    simp only [one_mul] at h
    have he : milnorSymbol (fun _ : Fin 1 => (1 : Eˣ))+0=
        milnorSymbol (fun _ : Fin 1 => (1 : Eˣ))+
        milnorSymbol (fun _ : Fin 1 => (1 : Eˣ)) := by simpa using h
    exact (add_left_cancel he).symm
  map_add' a b := symbol_mul E a.toMul b.toMul

lemma rel_zero : MilnorRel 0 E=⊥ := by
  apply le_antisymm _ bot_le
  apply (AddSubgroup.closure_le _).mpr
  intro z hz
  rcases hz with ⟨_,i,_,_,_⟩ | ⟨_,i,_,_,_,_⟩ <;> exact Fin.elim0 i
noncomputable def zeroDegree : MilnorK 0 E →+ ℤ :=
  QuotientAddGroup.lift (MilnorRel 0 E) (FreeAbelianGroup.lift fun _ => (1 : ℤ))
    (by rw [rel_zero]; exact bot_le)
noncomputable def generator : MilnorK 0 E := milnorSymbol fun i => Fin.elim0 i
@[simp] lemma degree_generator : zeroDegree E (generator E)=1 := by
  simp [zeroDegree,generator,milnorSymbol]
noncomputable def zeroGen : ℤ →+ MilnorK 0 E where
  toFun z := z • generator E
  map_zero' := by simp
  map_add' := by intros; simp [add_zsmul]

variable {E}
noncomputable def valAdd {l : Type} [Field l] (D : DVData E l) : Additive Eˣ →+ ℤ where
  toFun u := D.v u.toMul
  map_zero' := D.v_one
  map_add' a b := D.v_mul a.toMul b.toMul
noncomputable def boundary {l : Type} [Field l] (D : DVData E l) : MilnorK 1 E →+ MilnorK 0 l :=
  (zeroGen l).comp ((valAdd D).comp (oneEval E))
lemma boundary_spec {l : Type} [Field l] (D : DVData E l) : IsMilnorBoundary 0 D (boundary D) := by
  constructor
  · intro π hπ u hu
    have hf : (fun i : Fin 0 =>
        let mem := (D.mem_valRing (u i)).mpr (Or.inr ⟨(u i).ne_zero,by simp [hu i]⟩)
        (Units.mk0 (D.res ⟨(u i : E),mem⟩) (by
          intro h; exact Fin.elim0 i) : lˣ))=(fun i => Fin.elim0 i) := by
      funext i
      exact Fin.elim0 i
    simp [boundary,AddMonoidHom.comp_apply,oneEval_symbol,valAdd,hπ,zeroGen,generator]
    congr 1
    funext i
    exact Fin.elim0 i
  · intro u hu
    simp [boundary,AddMonoidHom.comp_apply,oneEval_symbol,valAdd,hu 0,zeroGen]

variable {E' : Type} [Field E']
noncomputable def unitsAdd (f : E →+* E') : Additive Eˣ →+ Additive E'ˣ where
  toFun u := Additive.ofMul (Units.map f.toMonoidHom u.toMul)
  map_zero' := by simp
  map_add' := by intros; simp
noncomputable def mapOne (f : E →+* E') : MilnorK 1 E →+ MilnorK 1 E' :=
  (oneSymbol E').comp ((unitsAdd f).comp (oneEval E))
lemma mapOne_spec (f : E →+* E') : IsMilnorMap f (mapOne f) := by
  intro x
  change (oneSymbol E') ((unitsAdd f) (oneEval E (milnorSymbol x))) = _
  rw [oneEval_symbol]
  change milnorSymbol (fun _ : Fin 1 => Units.map f.toMonoidHom (x 0))=
    milnorSymbol (fun i => Units.map f.toMonoidHom (x i))
  congr 1
  funext i
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  rfl
lemma mapZero_spec (f : E →+* E) : IsMilnorMap (n:=0) f (AddMonoidHom.id _) := by
  intro x
  change milnorSymbol x=milnorSymbol _
  congr 1
  funext i
  exact Fin.elim0 i
end D8Milnor


namespace D8Milnor
open OMA.S_mo_297390
lemma full : ¬ (type_of% @OMA.S_mo_297390.main) := by
  intro h
  have he := h 0 F k data F k data phi
    (mapOne phi.toRingHom) (AddMonoidHom.id _) (boundary data) (boundary data)
    (mapOne_spec phi.toRingHom) (mapZero_spec phi.resRingHom)
    (boundary_spec data) (boundary_spec data)
  have heq := DFunLike.congr_fun he (milnorSymbol (fun _ : Fin 1 => uniformizer))
  change boundary data (mapOne phi.toRingHom (milnorSymbol (fun _ : Fin 1 => uniformizer)))=
    boundary data (milnorSymbol (fun _ : Fin 1 => uniformizer)) at heq
  rw [mapOne_spec phi.toRingHom (fun _ : Fin 1 => uniformizer)] at heq
  simp only [boundary,AddMonoidHom.comp_apply,oneEval_symbol,valAdd,zeroGen] at heq
  change data.v (Units.map phi.toRingHom.toMonoidHom uniformizer) • generator k=
    data.v uniformizer • generator k at heq
  rw [frob_uniformizer_v,uniformizer_v] at heq
  have hb := congrArg (zeroDegree k) heq
  norm_num [map_zsmul,degree_generator] at hb
end D8Milnor

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297390.main) := by
  exact D8Milnor.full
