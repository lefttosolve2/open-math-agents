import OMAStatements.S_mo_313487

open OMA.S_mo_313487

namespace OMA.P_mo_313487

theorem ne {A : SmallCat} {P Q : Presheaf A} {f g : NatTrans P Q}
    (h : ∀ a x, f.app a x = g.app a x) : f = g := by
  cases f; cases g
  congr 1
  funext a x
  exact h a x

theorem ce {A : SmallCat} {P Q : CoPresheaf A} {f g : CoNatTrans P Q}
    (h : ∀ a x, f.app a x = g.app a x) : f = g := by
  cases f; cases g
  congr 1
  funext a x
  exact h a x

def adj (A : SmallCat) : IsbellAdjunction A where
  homEquiv F G :=
    { toFun := fun φ =>
        { app := fun a x =>
            { app := fun b y => (φ.app b y).app a x
              natural := by
                intro b c f y
                exact congrArg (fun t : NatTrans F (yoneda A c) => t.app a x) (φ.natural f y) }
          natural := by
            intro a b f x
            apply ce
            intro c y
            exact (φ.app c y).natural f x }
      invFun := fun ψ =>
        { app := fun b y =>
            { app := fun a x => (ψ.app a x).app b y
              natural := by
                intro a c f x
                exact congrArg (fun t : CoNatTrans G (coyoneda A a) => t.app b y) (ψ.natural f x) }
          natural := by
            intro b c f y
            apply ne
            intro a x
            exact (ψ.app a x).natural f y }
      left_inv := by intro φ; apply ce; intro b y; apply ne; intros; rfl
      right_inv := by intro ψ; apply ne; intro a x; apply ce; intros; rfl }
  natural_left := by intros; apply ne; intro a x; apply ce; intros; rfl
  natural_right := by intros; apply ne; intro a x; apply ce; intros; rfl

theorem ye {A : SmallCat} {a b : A.Obj} (α : NatTrans (yoneda A a) (yoneda A b)) :
    yonedaHom A (α.app a (A.id a)) = α := by
  apply ne
  intro c h
  change A.Hom c a at h
  have e := α.natural h (A.id a)
  change α.app c (A.comp h (A.id a)) = A.comp h (α.app a (A.id a)) at e
  rw [A.comp_id] at e
  exact e.symm

theorem coiso (A : SmallCat) (a : A.Obj) :
    Nonempty (CoPshIso (isbellO A (yoneda A a)) (coyoneda A a)) := by
  refine ⟨⟨⟨fun _ α => α.app a (A.id a), ?_⟩, ⟨fun _ f => yonedaHom A f, ?_⟩, ?_, ?_⟩⟩
  · intros; rfl
  · intro b c f g
    apply ne
    intro d h
    exact (A.comp_assoc h g f).symm
  · apply ce
    intro b α
    exact ye α
  · apply ce
    intro b f
    exact A.id_comp f

theorem pshiso (A : SmallCat) (a : A.Obj) :
    Nonempty (PshIso (isbellSpec A (coyoneda A a)) (yoneda A a)) := by
  refine ⟨⟨⟨fun _ α => α.app a (A.id a), ?_⟩, ⟨fun _ f => coyonedaHom A f, ?_⟩, ?_, ?_⟩⟩
  · intros; rfl
  · intro b c f g
    apply ce
    intro d h
    exact A.comp_assoc f g h
  · apply ne
    intro b α
    apply ce
    intro c h
    change CoNatTrans (coyoneda A a) (coyoneda A b) at α
    change A.Hom a c at h
    have e := α.natural h (A.id a)
    change α.app c (A.comp (A.id a) h) = A.comp (α.app a (A.id a)) h at e
    rw [A.id_comp] at e
    exact e.symm
  · apply ne
    intro b f
    exact A.comp_id f

theorem unitiso (A : SmallCat) (a : A.Obj) :
    IsPshIso (isbellUnit A (yoneda A a)) := by
  refine ⟨⟨fun _ β => β.app a (NatTrans.id (yoneda A a)), ?_⟩, ?_, ?_⟩
  · intros; rfl
  · apply ne
    intros
    rfl
  · apply ne
    intro b β
    apply ce
    intro c α
    let f := α.app a (A.id a)
    have e := β.natural f (NatTrans.id (yoneda A a))
    change β.app c (yonedaHom A f) = A.comp (β.app a (NatTrans.id (yoneda A a))) f at e
    rw [ye α] at e
    change α.app b (β.app a (NatTrans.id (yoneda A a))) = β.app c α
    have q := congrArg (fun t : NatTrans (yoneda A a) (yoneda A c) =>
      t.app b (β.app a (NatTrans.id (yoneda A a)))) (ye α)
    exact q.symm.trans e.symm

theorem repiso (A : SmallCat) (G : Presheaf A) :
    Nonempty (PshIso (restrictContraAlongYoneda A (repOnPsh A G)) G) := by
  refine ⟨⟨⟨fun a α => α.app a (A.id a), ?_⟩,
    ⟨fun a x => ⟨fun b f => G.map f x, ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · intro a b f α
    change α.app a (A.comp (A.id a) f) = G.map f (α.app b (A.id b))
    rw [A.id_comp]
    have e := α.natural f (A.id b)
    change α.app a (A.comp f (A.id b)) = _ at e
    rwa [A.comp_id] at e
  · intro b c f g
    exact G.map_comp f g _
  · intro a b f x
    apply ne
    intro c h
    exact (G.map_comp h f x).symm
  · apply ne
    intro a α
    apply ne
    intro b f
    change NatTrans (yoneda A a) G at α
    change A.Hom b a at f
    have e := α.natural f (A.id a)
    change α.app b (A.comp f (A.id a)) = _ at e
    rw [A.comp_id] at e
    exact e.symm
  · apply ne
    intro a x
    exact G.map_id x

theorem alg {K : PosetCat} (M : UnideterminedLaxIdemMonad K) (A : K.Obj)
    (a a' : K.Hom (M.T A) A) (ha : M.IsAlg a) (ha' : M.IsAlg a') :
    K.Adj (M.Tmap a) (M.μ A) ∧ K.le a a' ∧ K.le a' a := by
  have h := M.lax_idem a ha
  have h' := M.lax_idem a' ha'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have e := M.Tmap_anti h.2
    rwa [M.Tmap_id, M.Tmap_comp] at e
  · have e := M.Tmap_anti h.1
    rwa [M.Tmap_id, M.Tmap_comp] at e
  · have e := K.comp_mono (K.le_refl a) h'.1
    rw [K.comp_id, ← K.comp_assoc] at e
    have d := K.comp_mono h.2 (K.le_refl a')
    rw [K.id_comp] at d
    exact K.le_trans e d
  · have e := K.comp_mono (K.le_refl a') h.1
    rw [K.comp_id, ← K.comp_assoc] at e
    have d := K.comp_mono h'.2 (K.le_refl a)
    rw [K.id_comp] at d
    exact K.le_trans e d

end OMA.P_mo_313487

open OMA.P_mo_313487

theorem OMA.solution : type_of% @OMA.S_mo_313487.main := by
  refine ⟨fun A => ⟨adj A⟩, fun A a => ⟨coiso A a, pshiso A a, unitiso A a⟩, ?_,
    repiso, fun K => @alg K, ⟨unitiso OneCat (), ?_⟩, ?_⟩
  · intro A F
    exact ⟨⟨CoNatTrans.id _, CoNatTrans.id _, rfl, rfl⟩⟩
  · exact ⟨(0 : Int), rfl, ⟨Int.le_refl _, Int.le_refl _⟩, ⟨Int.le_refl _, Int.le_refl _⟩⟩
  · rintro ⟨β, h, _⟩
    have e : (isbellUnit OneCat boolPsh).app () true = (isbellUnit OneCat boolPsh).app () false := by
      apply ce
      intro b α
      change (α.app () true : Unit) = α.app () false
      exact @Subsingleton.elim Unit inferInstance (α.app () true) (α.app () false)
    have h₁ := congrArg (fun t : NatTrans boolPsh boolPsh => t.app () true) h
    have h₂ := congrArg (fun t : NatTrans boolPsh boolPsh => t.app () false) h
    change β.app () ((isbellUnit OneCat boolPsh).app () true) = true at h₁
    change β.app () ((isbellUnit OneCat boolPsh).app () false) = false at h₂
    rw [e, h₂] at h₁
    contradiction
