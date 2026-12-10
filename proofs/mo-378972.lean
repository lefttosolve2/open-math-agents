import OMAStatements.S_mo_378972

open OMA.S_mo_378972

namespace OMA.P_mo_378972

theorem feq {C D : SmallCat} {G H : StrictFunctor C D} (h : StrictFunctorEq G H) : G = H := by
  rcases G with ⟨o,m,i,c⟩
  rcases H with ⟨o',m',i',c'⟩
  rcases h with ⟨ho,hm⟩
  change o = o' at ho
  subst o'
  have hmaps : @m = @m' := by
    funext a b f
    exact eq_of_heq (hm f)
  cases hmaps
  rfl

theorem fref {C D : SmallCat} (G : StrictFunctor C D) : StrictFunctorEq G G :=
  ⟨rfl, fun _ => HEq.rfl⟩

theorem ceq {F C : SmallCat} {S : Type} {N : IdLaxSpanFunctor F S}
    {K L : StrictPullbackCone N C} (h : ConeEq K L) : K = L := by
  rcases K with ⟨r,p,e,hs,ht,hi,hc⟩
  rcases L with ⟨r',p',e',hs',ht',hi',hc'⟩
  rcases h with ⟨hr,hp,he⟩
  have hr' : r = r' := feq hr
  subst r'
  change p = p' at hp
  subst p'
  have helems : @e = @e' := by
    funext a b f
    exact eq_of_heq (he f)
  cases helems
  rfl

theorem cref {F C : SmallCat} {S : Type} {N : IdLaxSpanFunctor F S}
    (K : StrictPullbackCone N C) : ConeEq K K :=
  ⟨fref K.R, rfl, fun _ => HEq.rfl⟩

theorem elheq {F : SmallCat} {S : Type} {N : IdLaxSpanFunctor F S}
    {p q p' q' : F.Obj × S} {f : ElHom N p q} {g : ElHom N p' q'}
    (hp : p = p') (hq : q = q') (hm : HEq f.mor g.mor) (he : HEq f.elem g.elem) :
    HEq f g := by
  subst p'
  subst q'
  rcases f with ⟨m,e,hs,ht⟩
  rcases g with ⟨m',e',hs',ht'⟩
  have hm' : m = m' := eq_of_heq hm
  subst m'
  have he' : e = e' := eq_of_heq he
  subst e'
  rfl

def liftCone {F C : SmallCat} {S : Type} {N : IdLaxSpanFunctor F S}
    (K : StrictPullbackCone N C) : StrictFunctor C (catOfElements N) where
  obj a := (K.R.obj a, K.pt a)
  map f := ⟨K.R.map f, K.elem f, K.elem_src f, K.elem_tgt f⟩
  map_id a := eq_of_heq (elheq rfl rfl (heq_of_eq (K.R.map_id a)) (K.elem_id a))
  map_comp g f := eq_of_heq (elheq rfl rfl (heq_of_eq (K.R.map_comp g f)) (K.elem_comp g f))

theorem lift_eq {F C : SmallCat} {S : Type} {N : IdLaxSpanFunctor F S}
    (K : StrictPullbackCone N C) : ConeEq ((elCone N).whisker (liftCone K)) K :=
  ⟨⟨rfl, fun _ => HEq.rfl⟩, rfl, fun _ => HEq.rfl⟩

theorem reflect {F C : SmallCat} {S : Type} {N : IdLaxSpanFunctor F S}
    {G H : StrictFunctor C (catOfElements N)}
    (h : ConeEq ((elCone N).whisker G) ((elCone N).whisker H)) : StrictFunctorEq G H := by
  rcases h with ⟨⟨ho,hm⟩,hp,he⟩
  have hobj : ∀ a, G.obj a = H.obj a :=
    fun a => Prod.ext (congrFun ho a) (congrFun hp a)
  exact ⟨funext hobj, fun {a b} f => elheq (hobj a) (hobj b) (hm f) (he f)⟩

theorem elUP {F : SmallCat} {S : Type} (N : IdLaxSpanFunctor F S) :
    IsStrictPullback N (catOfElements N) (elCone N) := by
  intro C K
  refine ⟨liftCone K, lift_eq K, ?_⟩
  intro G h
  apply reflect
  rw [ceq h, ceq (lift_eq K)]
  exact cref K

theorem whisk_assoc {F A B C : SmallCat} {S : Type} {N : IdLaxSpanFunctor F S}
    (K : StrictPullbackCone N C) (G : StrictFunctor B C) (H : StrictFunctor A B) :
    K.whisker (G.comp H) = (K.whisker G).whisker H := rfl

theorem whisk_id {F C : SmallCat} {S : Type} {N : IdLaxSpanFunctor F S}
    (K : StrictPullbackCone N C) : K.whisker (StrictFunctor.id C) = K := rfl

def oneCat : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := rfl

def boolSpan : IdLaxSpanFunctor oneCat Unit where
  summit _ := Bool
  src _ := ()
  tgt _ := ()
  un _ _ := true
  un_src _ _ := Subsingleton.elim _ _
  un_tgt _ _ := Subsingleton.elim _ _
  mcomp x y _ := x && y
  mcomp_src _ _ _ := rfl
  mcomp_tgt _ _ _ := rfl
  mcomp_un_left e := by cases e <;> rfl
  mcomp_un_right e := by cases e <;> rfl
  mcomp_assoc e f g _ _ := by cases e <;> cases f <;> cases g <;> rfl

end OMA.P_mo_378972

open OMA.P_mo_378972

theorem OMA.solution : type_of% @OMA.S_mo_378972.main := by
  refine ⟨fun F S N => elUP N, ?_, ?_, ?_⟩
  · intro F S N C K L G H hG hH i
    apply reflect
    rw [ceq hG, ceq hH]
    exact ⟨⟨i.obj_eq,i.mor_eq⟩,i.pt_eq,i.elem_eq⟩
  · intro F S N B K hK
    obtain ⟨G,hG,uG⟩ := elUP N B K
    obtain ⟨H,hH,uH⟩ := hK (catOfElements N) (elCone N)
    have l : StrictFunctorEq (H.comp G) (StrictFunctor.id B) := by
      obtain ⟨J,hJ,uJ⟩ := hK B K
      have ha : ConeEq (K.whisker (H.comp G)) K := by
        rw [whisk_assoc, ceq hH]
        exact hG
      have hj : ConeEq (K.whisker (StrictFunctor.id B)) K := by
        rw [whisk_id]
        exact cref K
      rw [feq (uJ _ ha), feq (uJ _ hj)]
      exact fref _
    have r : StrictFunctorEq (G.comp H) (StrictFunctor.id (catOfElements N)) := by
      apply reflect
      rw [whisk_assoc, ceq hG, ceq hH, whisk_id]
      exact cref _
    exact ⟨⟨G,H,l,r⟩,hG,hH⟩
  · refine ⟨oneCat, Unit, boolSpan, (), false, ?_, elUP boolSpan, ?_⟩
    · intro x
      change true ≠ false
      decide
    refine ⟨oneCat, StrictFunctor.id oneCat, fun _ => (), fun _ => false, (), ?_, ?_, ?_, ?_, ?_⟩
    · intros
      rfl
    · intros
      rfl
    · intros
      rfl
    · intro h
      have h' : false = true := eq_of_heq h
      cases h'
    · intro G h
      have he := congrArg ElHom.elem (G.map_id ())
      have hf : (G.map (oneCat.id ())).elem = true := he
      have hh : (G.map (oneCat.id ())).elem = false := eq_of_heq h.2
      rw [hf] at hh
      cases hh
