import OMAStatements.S_mo_417992
import Mathlib.Tactic

open OMA.S_mo_417992

namespace OMA.P_mo_417992

theorem hom_ext {C : SmallCat} {F G : Presheaf C} {a b : PShHom F G}
    (h : ∀ U x, a.app U x = b.app U x) : a = b := by
  cases a
  cases b
  congr
  funext U x
  exact h U x

theorem desc_ext {C : SmallCat} {F : Presheaf C} {X : C.Obj}
    {K : PreHypercover C X} {a b : DescentDatum F K}
    (h : ∀ U x, a.mor.app U x = b.mor.app U x) : a = b := by
  have hm : a.mor = b.mor := hom_ext h
  cases a
  cases b
  cases hm
  rfl

theorem fam_ext {C : SmallCat} {F : Presheaf C} {X : C.Obj} {R : Sieve C X}
    {a b : MatchingFamily F R} (h : ∀ U f hf, a.sec (U := U) f hf = b.sec f hf) : a = b := by
  cases a
  cases b
  congr
  funext U f hf
  exact h U f hf

theorem separate {C : SmallCat} {J : GrothendieckTopology C} {F : Presheaf C}
    (hs : IsSheaf J F) {X : C.Obj} {R : Sieve C X} (hr : J.Covers X R)
    {x y : F.val X} (h : ∀ U f, R.mem U f → F.map f x = F.map f y) : x = y :=
  (hs X R hr).1 (fam_ext h)

theorem hyp_inj {C : SmallCat} {J : GrothendieckTopology C} {F : Presheaf C}
    {X : C.Obj} {K : PreHypercover C X} (hs : IsSheaf J F)
    (hc : J.Covers X (imageSieve0 K)) : Function.Injective (hyperRes F K) := by
  intro x y h
  apply separate hs hc
  intro U f hf
  obtain ⟨z, hz⟩ := hf
  subst f
  exact congrArg (fun d => d.mor.app U z) h

theorem pair_eq {C : SmallCat} {J : GrothendieckTopology C} {F : Presheaf C}
    {X : C.Obj} {K : PreHypercover C X} (hs : IsSheaf J F)
    (hc : IsSieveHypercover J K) (d : DescentDatum F K)
    (U : C.Obj) (a b : K.K0.val U) (h : K.aug.app U a = K.aug.app U b) :
    d.mor.app U a = d.mor.app U b := by
  apply separate hs (hc.2 U a b h)
  intro V f hf
  obtain ⟨z, hz0, hz1⟩ := hf
  rw [← d.mor.naturality, ← d.mor.naturality, ← hz0, ← hz1]
  exact d.cocycle V z

theorem general_descent {C : SmallCat} {J : GrothendieckTopology C} {F : Presheaf C}
    {X : C.Obj} {K : PreHypercover C X} (hs : IsSheaf J F)
    (hc : IsSieveHypercover J K) : Function.Bijective (hyperRes F K) := by
  classical
  refine ⟨hyp_inj hs hc.1, ?_⟩
  intro d
  let R := imageSieve0 K
  let choose0 : ∀ U f, R.mem U f → K.K0.val U := fun U f hf => Classical.choose hf
  have cho (U f) (hf : R.mem U f) : K.aug.app U (choose0 U f hf) = f :=
    Classical.choose_spec hf
  let m : MatchingFamily F R :=
    { sec := fun {U} f hf => d.mor.app U (choose0 U f hf)
      compat := by
        intro U V f g hf
        rw [← d.mor.naturality]
        apply pair_eq hs hc d
        rw [K.aug.naturality, cho, cho]
        rfl }
  obtain ⟨x, hx⟩ := (hs X R hc.1).2 m
  refine ⟨x, desc_ext ?_⟩
  intro U z
  have hf : R.mem U (K.aug.app U z) := ⟨z, rfl⟩
  have hh := congrArg (fun a : MatchingFamily F R => a.sec (K.aug.app U z) hf) hx
  change F.map (K.aug.app U z) x = d.mor.app U (choose0 U _ hf) at hh
  exact hh.trans (pair_eq hs hc d U _ z (cho U _ hf))

theorem sieve_ext {C : SmallCat} {X : C.Obj} {R S : Sieve C X}
    (h : ∀ U f, R.mem U f ↔ S.mem U f) : R = S := by
  have hh : R.mem = S.mem := by
    funext U f
    exact propext (h U f)
  cases R
  cases S
  cases hh
  rfl

theorem cech_hyper {C : SmallCat} {J : GrothendieckTopology C} {X : C.Obj}
    {K : PreHypercover C X} (hc : IsSieveHypercover J K) :
    IsSieveHypercover J (cechNerve K) := by
  refine ⟨hc.1, ?_⟩
  intro U a b h
  change K.K0.val U at a b
  change K.aug.app U a = K.aug.app U b at h
  have he : pullbackSieve1 (cechNerve K) a b = maxSieve C U := by
    apply sieve_ext
    intro V f
    constructor
    · intro _
      trivial
    · intro _
      have hh : K.aug.app V (K.K0.map f a) = K.aug.app V (K.K0.map f b) := by
        rw [K.aug.naturality, K.aug.naturality]
        exact congrArg (fun z => (yoneda C X).map f z) h
      exact ⟨⟨(_, _), hh⟩, rfl, rfl⟩
  rw [he]
  exact J.max_mem U

theorem general_refinement {C : SmallCat} {J : GrothendieckTopology C} {F : Presheaf C}
    {X : C.Obj} {K : PreHypercover C X} (hs : IsSheaf J F)
    (hc : IsSieveHypercover J K) : Function.Bijective (forgetRefinement F K) := by
  constructor
  · intro a b h
    apply desc_ext
    intro U z
    exact congrArg (fun d => d.mor.app U z) h
  · intro d
    refine ⟨⟨d.mor, ?_⟩, desc_ext (fun _ _ => rfl)⟩
    intro U z
    exact pair_eq hs hc d U z.1.1 z.1.2 z.2

theorem pullback_part (C : SmallCat) (X : C.Obj) (R : Sieve C X) :
      IsPullback (sieveIncl R) (sieveIncl R) (sieveFst R) (sieveSnd R) ∧
      pshComp (sieveDiag R) (sieveFst R) = pshId (sieveToPSh R) ∧
      pshComp (sieveFst R) (sieveDiag R) = pshId (sieveFiberProd R) := by
  refine ⟨⟨hom_ext (fun U p => p.2), ?_⟩, hom_ext (fun _ _ => rfl), ?_⟩
  · intro Q q1 q2 h
    have he U x : q1.app U x = q2.app U x :=
      Subtype.ext (congrArg (fun a => a.app U x) h)
    refine ⟨pshComp q1 (sieveDiag R), ⟨hom_ext (fun _ _ => rfl), hom_ext he⟩, ?_⟩
    intro v hv1 hv2
    apply hom_ext
    intro U x
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun a => a.app U x) hv1
    · exact (congrArg (fun a => a.app U x) hv2).trans (he U x).symm
  · apply hom_ext
    intro U p
    exact Subtype.ext (Prod.ext rfl (Subtype.ext p.2))

theorem herr_hyper {C : SmallCat} {J : GrothendieckTopology C} {X : C.Obj}
    {R : MapFamily C X} (hc : IsLocalCoverFamily J R) :
    IsSieveHypercover J (herrHypercover R) := by
  constructor
  · rw [show imageSieve0 (herrHypercover R) = genSieve R from sieve_ext (by
      intro U f
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨y.target, y.cover, y.factor, y.in_R, hy⟩
      · rintro ⟨T, u, g, hu, he⟩
        exact ⟨⟨T, u, g, hu⟩, he⟩)]
    exact hc.1
  · intro U a b h
    apply J.trans_mem (genSieve (fun W k => R W (C.comp k (C.comp a.factor a.cover)))) _
      (hc.2 a.target U a.cover a.factor a.in_R)
    intro V f hf
    obtain ⟨T, u, g, hu, he⟩ := hf
    let l := (herrK0 R).map u a
    let r := (herrK0 R).map u b
    have eq : C.comp l.factor l.cover = C.comp r.factor r.cover := by
      change C.comp (C.comp u a.factor) a.cover = C.comp (C.comp u b.factor) b.cover
      rw [C.comp_assoc, C.comp_assoc]
      exact congrArg (C.comp u) h
    have hR : R T (C.comp l.factor l.cover) := by
      change R T (C.comp (C.comp u a.factor) a.cover)
      rwa [C.comp_assoc]
    have hh : (pullbackSieve1 (herrHypercover R) a b).mem V f := by
      refine ⟨⟨T, l, r, g, eq, hR⟩, ?_, ?_⟩
      · exact ((herrK0 R).map_comp g u a).symm.trans (congrArg (fun k => (herrK0 R).map k a) he)
      · exact ((herrK0 R).map_comp g u b).symm.trans (congrArg (fun k => (herrK0 R).map k b) he)
    rw [show pullbackSieve (pullbackSieve1 (herrHypercover R) a b) f = maxSieve C V from
      sieve_ext (fun W k => ⟨fun _ => trivial, fun _ =>
        (pullbackSieve1 (herrHypercover R) a b).down_closed f k hh⟩)]
    exact J.max_mem V

def pointOpen : Bool → Open2
  | false => .left
  | true => .right

theorem point_mem (b : Bool) : (pointOpen b).contains b := by cases b <;> rfl

def toPoint (b : Bool) (U : Open2) (h : U.contains b) : Open2Cat.Hom (pointOpen b) U :=
  ⟨fun c hc => by cases b <;> cases c <;> simp_all [pointOpen, Open2.contains]⟩

theorem point_cover (b : Bool) : pointOpen b = Open2.left ∨ pointOpen b = Open2.right := by
  cases b <;> simp [pointOpen]

theorem full_cover : IsLocalCoverFamily open2Top herrCoverFull := by
  constructor
  · intro b hb
    let u := toPoint b Open2.full hb
    exact ⟨pointOpen b, u, point_mem b, pointOpen b, u, Open2Cat.id _, point_cover b, rfl⟩
  · intro T S u g hu b hb
    let f := toPoint b S hb
    exact ⟨pointOpen b, f, point_mem b, pointOpen b, f, Open2Cat.id _, point_cover b, rfl⟩

theorem nat_sheaf : IsSheaf open2Top natLocConst := by
  classical
  intro X R hc
  have pointR (b : Bool) (hb : X.contains b) : R.mem (pointOpen b) (toPoint b X hb) := by
    obtain ⟨U, f, hU, hf⟩ := hc b hb
    exact R.down_closed f (toPoint b U hU) hf
  constructor
  · intro x y h
    funext b hb
    exact congrArg (fun m : MatchingFamily natLocConst R =>
      m.sec (toPoint b X hb) (pointR b hb) b (point_mem b)) h
  · intro m
    refine ⟨fun b hb => m.sec (toPoint b X hb) (pointR b hb) b (point_mem b), ?_⟩
    apply fam_ext
    intro U f hf
    funext b hb
    exact (congrArg (fun s : natLocConst.val (pointOpen b) => s b (point_mem b))
      (m.compat f (toPoint b U hb) hf)).symm

def badValue (U : Open2) (y : HerrK0Elem herrCoverFull U) : badPresheaf.val U :=
  match U with
  | .empty => ()
  | .left => false
  | .right => true
  | .full => false

theorem no_full (y : HerrK0Elem herrCoverFull Open2.full) : False := by
  rcases y.in_R with h | h
  · exact Bool.noConfusion (h ▸ y.factor.down true trivial)
  · exact Bool.noConfusion (h ▸ y.factor.down false trivial)

def badDatum : DescentDatum badPresheaf (herrHypercover herrCoverFull) where
  mor :=
    { app := badValue
      naturality := by
        intro U V f y
        cases U <;> cases V <;> first
          | rfl
          | exact False.elim (no_full y)
          | exact False.elim (f.down false rfl)
          | exact False.elim (f.down true rfl)
          | exact False.elim (Bool.noConfusion (f.down false rfl))
          | exact False.elim (Bool.noConfusion (f.down true rfl))
          | exact False.elim (f.down false trivial)
          | exact False.elim (Bool.noConfusion (f.down false trivial))
          | exact False.elim (Bool.noConfusion (f.down true trivial)) }
  cocycle := by
    intro U z
    cases U <;> rfl

theorem bad_fail : ¬ Function.Bijective (hyperRes badPresheaf (herrHypercover herrCoverFull)) := by
  intro h
  obtain ⟨x, hx⟩ := h.2 badDatum
  let l : HerrK0Elem herrCoverFull Open2.left :=
    ⟨.left, ⟨fun _ _ => trivial⟩, Open2Cat.id _, Or.inl rfl⟩
  let r : HerrK0Elem herrCoverFull Open2.right :=
    ⟨.right, ⟨fun _ _ => trivial⟩, Open2Cat.id _, Or.inr rfl⟩
  have hl : x = false := congrArg (fun d => d.mor.app Open2.left l) hx
  have hr : x = true := congrArg (fun d => d.mor.app Open2.right r) hx
  exact Bool.noConfusion (hl.symm.trans hr)

theorem badCover_fail : ¬ IsLocalCoverFamily open2Top badCoverFull := by
  intro h
  obtain ⟨U, f, hb, T, u, g, hT, he⟩ := h.1 true trivial
  exact Bool.noConfusion (hT ▸ g.down true hb)

theorem badCover_inj : ¬ Function.Injective (hyperRes natLocConst (herrHypercover badCoverFull)) := by
  intro h
  let x : natLocConst.val Open2.full := fun _ _ => 0
  let y : natLocConst.val Open2.full := fun b _ => if b then 1 else 0
  have he : x = y := h (desc_ext (by
    intro U z
    funext b hb
    have hb' : Open2.left.contains b := z.in_R ▸ z.factor.down b hb
    change b = false at hb'
    subst b
    rfl))
  have hf : (0 : Nat) = 1 := congrArg (fun s => s true trivial) he
  omega

end OMA.P_mo_417992

open OMA.P_mo_417992

theorem OMA.solution : type_of% @OMA.S_mo_417992.main := by
  refine ⟨pullback_part, ?_, ?_, ?_, ?_, ?_⟩
  · intro C J X R D hr _
    exact ⟨fun h => J.trans_mem R D hr (fun f hf => h _ f hf),
      fun hd U f _ => J.pullback_mem D f hd⟩
  · intro C J F X K hs hc
    exact ⟨hyp_inj hs hc.1, general_refinement hs hc,
      ⟨fun _ => general_descent hs (cech_hyper hc), fun _ => general_descent hs hc⟩⟩
  · intro C J F X R D d0 d1 he K hs hc
    exact general_descent hs hc
  · exact fun C J X R => herr_hyper
  · refine ⟨?_, full_cover, nat_sheaf, general_descent nat_sheaf (herr_hyper full_cover),
      bad_fail, fun hs => bad_fail (general_descent hs (herr_hyper full_cover)),
      badCover_fail, badCover_inj⟩
    intro h
    have hh := h Open2.left Open2.empty ⟨fun _ _ => trivial⟩
      ⟨fun _ h => False.elim h⟩ (Or.inl rfl)
    rcases hh with h | h <;> contradiction
