import OMAStatements.S_mo_263683
import Mathlib

open OMA.S_mo_263683

namespace OMA.P_mo_263683

abbrev groupOf (G : Grp) : Group G.carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul

abbrev toMon {G H : Grp} (f : GrpHom G H) :
    @MonoidHom G.carrier H.carrier (groupOf G).toMulOneClass.toMulOne (groupOf H).toMulOneClass.toMulOne := by
  letI := groupOf G
  letI := groupOf H
  exact { toFun := f.toFun, map_one' := f.map_one, map_mul' := f.map_mul }

noncomputable def makeIso {G H : Grp} (f : GrpHom G H)
    (hf : Function.Bijective f.toFun) : GrpIso G H := by
  let e := Equiv.ofBijective f.toFun hf
  exact ⟨f, ⟨e.symm, fun a b => by
    apply hf.1
    change e (e.symm (H.mul a b)) = f.toFun (G.mul (e.symm a) (e.symm b))
    rw [e.apply_symm_apply, f.map_mul]
    change H.mul a b = H.mul (e (e.symm a)) (e (e.symm b))
    rw [e.apply_symm_apply, e.apply_symm_apply],
    by
      apply hf.1
      change e (e.symm H.one) = f.toFun G.one
      rw [e.apply_symm_apply, f.map_one]⟩, e.symm_apply_apply, e.apply_symm_apply⟩

lemma splitBack {N G Q : Grp} {ι : GrpHom N G} {p : GrpHom G Q}
    (h : IsCompatibleSemidirect ι p) : HasGrpSection p := by
  obtain ⟨φ,e,_,he⟩ := h
  refine ⟨⟨fun q => e.toHom.toFun (N.one,q), ?_, ?_⟩, fun q => he (N.one,q)⟩
  · intro a b
    have heq : ((N.one,Q.mul a b) : (semidirectGrp N Q φ).carrier) =
        (semidirectGrp N Q φ).mul (N.one,a) (N.one,b) := by
      apply Prod.ext
      · change N.one = N.mul N.one (φ.act a N.one)
        rw [φ.act_map_one, N.one_mul]
      · rfl
    exact (congrArg e.toHom.toFun heq).trans (e.toHom.map_mul _ _)
  · exact e.toHom.map_one

lemma split {N G Q : Grp} {ι : GrpHom N G} {p : GrpHom G Q}
    (h : IsShortExact ι p) : HasGrpSection p ↔ IsCompatibleSemidirect ι p := by
  refine ⟨?_, splitBack⟩
  rintro ⟨σ, hσ⟩
  letI := groupOf G
  letI := groupOf Q
  letI := groupOf N
  let i := toMon ι
  let P := toMon p
  let s := toMon σ
  have hi : Function.Injective i := fun _ _ hab => h.1 _ _ hab
  have ker : ∀ g, P g = 1 ↔ ∃ n, i n = g := h.2.2
  have hn : ∀ n, P (i n) = 1 := fun n => (ker _).2 ⟨n,rfl⟩
  have hs : ∀ q, P (s q) = q := hσ
  have H (q : Q.carrier) (n : N.carrier) : ∃ m, i m = s q * i n * (s q)⁻¹ :=
    (ker _).1 (by simp [hn])
  choose act ha using H
  let φ : GrpAction Q N := {
    act := act
    act_one := fun n => by
      apply hi
      change i (act 1 n) = i n
      rw [ha, s.map_one]
      simp
    act_mul := fun a b n => by
      apply hi
      change i (act (a*b) n) = i (act a (act b n))
      rw [ha, ha, ha, s.map_mul, mul_inv_rev]
      group
    act_map_mul := fun q a b => by
      apply hi
      change i (act q (a*b)) = i (act q a * act q b)
      rw [ha, i.map_mul, i.map_mul, ha, ha]
      group
    act_map_one := fun q => by
      apply hi
      change i (act q 1) = i 1
      rw [ha, i.map_one]
      simp }
  let E : GrpHom (semidirectGrp N Q φ) G := {
    toFun := fun x => i x.1 * s x.2
    map_mul := fun a b => by
      change i (a.1 * act a.2 b.1) * s (a.2*b.2) = (i a.1*s a.2)*(i b.1*s b.2)
      simp only [map_mul, ha]
      group
    map_one := by
      change i 1 * s 1 = 1
      simp }
  have hp (x : N.carrier × Q.carrier) : P (E.toFun x) = x.2 := by
    change P (i x.1 * s x.2) = x.2
    simp [hn, hs]
  have hb : Function.Bijective E.toFun := by
    constructor
    · intro a b hab
      have hq : a.2 = b.2 := by rw [← hp a, ← hp b, hab]
      apply Prod.ext _ hq
      apply hi
      change i a.1 * s a.2 = i b.1 * s b.2 at hab
      rw [hq] at hab
      exact mul_right_cancel hab
    · intro g
      obtain ⟨n,hn'⟩ := (ker (g * (s (P g))⁻¹)).1 (by simp [hs])
      refine ⟨(n, P g), ?_⟩
      change i n * s (P g) = g
      simp [hn']
  refine ⟨φ, makeIso E hb, ?_, hp⟩
  intro n
  change i n * s 1 = i n
  simp

lemma forward {C : FibrationCat} {S B : C.Space} {f : C.Map S B}
    (h : HasSection f) : HasGrpSection (C.pi1Map f) ∧ HasGrpSection (C.pi2Map f) := by
  obtain ⟨s,hs⟩ := h
  exact ⟨⟨C.pi1Map s, fun q => by rw [← C.pi1_comp, hs, C.pi1_id]⟩,
    ⟨C.pi2Map s, fun q => by rw [← C.pi2_comp, hs, C.pi2_id]⟩⟩

def compH {G H K : Grp} (g : GrpHom H K) (f : GrpHom G H) : GrpHom G K :=
  ⟨fun x => g.toFun (f.toFun x), fun a b => by rw [f.map_mul, g.map_mul],
    by rw [f.map_one, g.map_one]⟩

def zeroH (G H : Grp) : GrpHom G H :=
  ⟨fun _ => H.one, fun _ _ => (H.one_mul H.one).symm, rfl⟩

abbrev cat (A D : Nat → Grp) : FibrationCat where
  Space := Nat
  Map x y := {v : GrpHom (A x) (A y) × GrpHom (D x) (D y) // x ≤ y}
  idMap x := ⟨(grpId _, grpId _), le_rfl⟩
  compMap g f := ⟨(compH g.val.1 f.val.1, compH g.val.2 f.val.2), le_trans f.property g.property⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  pi1Obj := A
  pi1Map f := f.val.1
  pi1_id := fun _ _ => rfl
  pi1_comp := fun _ _ _ => rfl
  pi2Obj := D
  pi2Map f := f.val.2
  pi2_id := fun _ _ => rfl
  pi2_comp := fun _ _ _ => rfl

lemma obstruct {C : FibrationCat} {S B : C.Space} {f : C.Map S B}
    (I : FibrationIntersectionData C S B f) (d : Nat)
    (h : HasMultisectionIndexDiv I d) : ¬ HasSection f := by
  rintro ⟨s,hs⟩
  obtain ⟨k,hk⟩ := h.2 (I.sectionClass s hs)
  rw [I.section_degF] at hk
  have hd := h.1
  change (1 : Int) = (d : Int) * k at hk
  by_cases hk0 : k ≤ 0
  · nlinarith
  · have : 1 ≤ k := by omega
    nlinarith

abbrev A : Nat → Grp
  | 1 => semidirectGrp intGrp intGrp signAction
  | _ => intGrp

abbrev H : Nat → Grp
  | 0 => int2Grp
  | 1 => intGrp
  | _ => trivialGrp

abbrev D : Nat → Grp
  | 2 => intGrp
  | _ => trivialGrp

end OMA.P_mo_263683

open OMA.P_mo_263683

theorem OMA.solution : type_of% @OMA.S_mo_263683.main := by
  refine ⟨⟨fun _ _ _ _ => forward, fun _ _ _ _ _ => split⟩,
    ⟨fun _ _ _ _ => obstruct, ?_⟩, ?_, ?_⟩
  · let C := cat A (fun _ => trivialGrp)
    let j : C.Map 0 1 := ⟨(semidirectInl _ _ signAction, grpId _), by decide⟩
    let f : C.Map 1 2 := ⟨(semidirectProj _ _ signAction, grpId _), by decide⟩
    have hn : ¬ HasSection f := fun ⟨s,_⟩ => by have := s.property; omega
    let I : FibrationIntersectionData C 1 2 f :=
      ⟨Unit, fun _ => 0, fun _ _ => (), fun s hs => False.elim (hn ⟨s,hs⟩)⟩
    have hex : IsShortExact (C.pi1Map j) (C.pi1Map f) := by
      refine ⟨fun a b h => congrArg Prod.fst h, fun q => ⟨((0 : Int),q),rfl⟩, ?_⟩
      intro g
      change g.2 = (0 : Int) ↔ ∃ n : Int, (n,(0 : Int)) = g
      exact ⟨fun h => ⟨g.1,Prod.ext rfl h.symm⟩, fun ⟨n,h⟩ => (congrArg Prod.snd h).symm⟩
    refine ⟨C,0,1,2,j,f,I,rfl,rfl,rfl,hex.2,hex,?_,⟨by decide, fun _ => ⟨0,rfl⟩⟩,hn⟩
    exact ⟨signAction, ⟨grpId _,grpId _,fun _ => rfl,fun _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩
  · let C := cat H D
    let j : C.Map 0 1 := ⟨(⟨Prod.fst,fun _ _ => rfl,rfl⟩,grpId _),by decide⟩
    let f : C.Map 1 2 := ⟨(zeroH intGrp trivialGrp, zeroH trivialGrp intGrp),by decide⟩
    have hex : IsShortExact (grpId (C.pi1Obj 1)) (C.pi1Map f) := by
      exact ⟨fun _ _ h => h, fun q => ⟨(0 : Int), by cases q; rfl⟩,fun g => ⟨fun _ => ⟨g,rfl⟩,fun _ => rfl⟩⟩
    refine ⟨C,0,1,2,j,f,rfl,rfl,rfl,rfl,rfl,?_,(split hex).1 ?_,?_,?_⟩
    · exact ⟨hex.2.1, fun g => ⟨fun _ => ⟨(g,(0 : Int)),rfl⟩,fun _ => rfl⟩⟩
    · exact ⟨zeroH _ _,fun q => by cases q; rfl⟩
    · rintro ⟨s,hs⟩
      have h := hs (1 : Int)
      change (0 : Int) = 1 at h
      omega
    · rintro ⟨s,_⟩
      have := s.property
      omega
  · intro C S B f V ι h _ hs
    obtain ⟨σ,hσ⟩ := splitBack hs
    obtain ⟨s,hs⟩ := h.1 σ
    exact ⟨s,h.2 _ _ (fun q => by rw [C.pi1_comp, hs, hσ, C.pi1_id])⟩
