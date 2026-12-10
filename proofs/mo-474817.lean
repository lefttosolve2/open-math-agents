import OMAStatements.S_mo_474817

namespace OMA.P_mo_474817

open OMA.S_mo_474817

-- ============================================================================
-- Section 1: FiberHom & GpdFunctor Extensionality Helpers
-- ============================================================================

private theorem fiberHom_ext {X Y : Groupoid} {F : GpdFunctor X Y} {y : Y.Obj}
    {p q : HomotopyFiber F y} {u v : FiberHom p q} (h : u.hom = v.hom) : u = v := by
  cases u with
  | mk hu hcu =>
    cases v with
    | mk hv hcv =>
      cases h
      rfl

private theorem discrete_gpdFunctor_ext {X : Groupoid} {A : Type}
    {F G : GpdFunctor X (discreteGpd A)} (hobj : F.obj = G.obj) : F = G := by
  cases F with
  | mk fobj fmap fmid fmcomp =>
    cases G with
    | mk gobj gmap gmid gmcomp =>
      dsimp only at hobj
      cases hobj
      have hmap_eq : @fmap = @gmap := by
        funext a b f
        cases fmap f
        cases gmap f
        rfl
      cases hmap_eq
      rfl

-- ============================================================================
-- Section 2: Part 1 — HoTT Book 4.6.1 Equivalence (IsMono <-> IsEmbedding)
-- ============================================================================

private theorem isMono_to_isEmbedding {X Y : Groupoid} (F : GpdFunctor X Y)
    (hmono : IsMono F) : IsEmbedding F := by
  intro a b g
  let p : HomotopyFiber F (F.obj b) := ⟨a, g⟩
  let q : HomotopyFiber F (F.obj b) := ⟨b, Y.id (F.obj b)⟩
  obtain ⟨u, hu⟩ := hmono (F.obj b) p q
  refine ⟨u.hom, ?_, ?_⟩
  · have hc := u.comm
    dsimp only [p, q] at hc
    rw [Y.comp_id] at hc
    exact hc
  · intro f' hf'
    let v : FiberHom p q :=
      { hom := f'
        comm := by
          dsimp only [p, q]
          rw [Y.comp_id, hf'] }
    have hv : v = u := hu v
    exact congrArg FiberHom.hom hv

private theorem isEmbedding_to_isMono {X Y : Groupoid} (F : GpdFunctor X Y)
    (hemb : IsEmbedding F) : IsMono F := by
  intro y p q
  let target : Y.Hom (F.obj p.src) (F.obj q.src) := Y.comp p.path (Y.inv q.path)
  obtain ⟨f, hf, huniq⟩ := hemb p.src q.src target
  have hcomm : Y.comp (F.map f) q.path = p.path := by
    rw [hf]
    dsimp only [target]
    rw [Y.comp_assoc, Y.inv_comp, Y.comp_id]
  refine ⟨⟨f, hcomm⟩, ?_⟩
  intro v
  apply fiberHom_ext
  apply huniq v.hom
  have h1 := congrArg (fun k => Y.comp k (Y.inv q.path)) v.comm
  rw [Y.comp_assoc, Y.comp_inv, Y.comp_id] at h1
  exact h1

private theorem isMono_iff_isEmbedding (X Y : Groupoid) (F : GpdFunctor X Y) :
    IsMono F ↔ IsEmbedding F :=
  ⟨isMono_to_isEmbedding F, isEmbedding_to_isMono F⟩

-- ============================================================================
-- Section 3: Part 2 — HoTT Book 7.3.12 Path Characterization of 0-Truncation
-- ============================================================================

private theorem pi0Mk_eq_iff (X : Groupoid) (a b : X.Obj) :
    pi0Mk X a = pi0Mk X b ↔ Nonempty (X.Hom a b) := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

-- ============================================================================
-- Section 4: Part 3 — Left-Adjoint Universal Property of tau_{<= 0}
-- ============================================================================

private theorem tau0_universal_property (X : Groupoid) (A : Type)
    (G : GpdFunctor X (discreteGpd A)) :
    ∃ H : GpdFunctor (tau0Obj X) (discreteGpd A),
      GpdFunctor.comp (tau0Unit X) H = G ∧
      ∀ H' : GpdFunctor (tau0Obj X) (discreteGpd A),
        GpdFunctor.comp (tau0Unit X) H' = G → H' = H := by
  let liftObj : pi0 X → A :=
    Quotient.lift G.obj (fun _ _ ⟨f⟩ => (G.map f).down)
  let H : GpdFunctor (tau0Obj X) (discreteGpd A) :=
    { obj := liftObj
      map := fun h => ⟨congrArg liftObj h.down⟩
      map_id := fun _ => rfl
      map_comp := fun f g => by cases f; cases g; rfl }
  refine ⟨H, ?_, ?_⟩
  · apply discrete_gpdFunctor_ext
    funext x
    rfl
  · intro H' hH'
    apply discrete_gpdFunctor_ext
    funext q
    refine Quotient.ind (motive := fun q => H'.obj q = H.obj q) (fun x => ?_) q
    exact congrFun (congrArg GpdFunctor.obj hH') x

-- ============================================================================
-- Section 5: Part 4 — Main Affirmative Theorem (MO-474817)
-- ============================================================================

private theorem pi0Map_injective_of_isMono {X Y : Groupoid} (F : GpdFunctor X Y)
    (hmono : IsMono F) :
    ∀ x y : pi0 X, pi0Map F x = pi0Map F y → x = y := by
  have hemb := isMono_to_isEmbedding F hmono
  intro x y hxy
  refine Quotient.ind (motive := fun x => ∀ y, pi0Map F x = pi0Map F y → x = y) (fun a => ?_) x y hxy
  intro y hxy
  refine Quotient.ind (motive := fun y => pi0Map F (pi0Mk X a) = pi0Map F y → pi0Mk X a = y) (fun b h => ?_) y hxy
  have hY : Nonempty (Y.Hom (F.obj a) (F.obj b)) := (pi0Mk_eq_iff Y (F.obj a) (F.obj b)).mp h
  obtain ⟨g⟩ := hY
  obtain ⟨f, _, _⟩ := hemb a b g
  exact (pi0Mk_eq_iff X a b).mpr ⟨f⟩

private theorem discrete_isMono_of_injective {A B : Type}
    (F : GpdFunctor (discreteGpd A) (discreteGpd B))
    (hinj : ∀ a₁ a₂ : A, F.obj a₁ = F.obj a₂ → a₁ = a₂) :
    IsMono F := by
  apply isEmbedding_to_isMono
  intro a b g
  have hab : a = b := hinj a b g.down
  refine ⟨⟨hab⟩, ?_, ?_⟩
  · cases F.map ⟨hab⟩
    cases g
    rfl
  · intro f' _
    cases f'
    rfl

private theorem tau0Map_preserves_isMono (X Y : Groupoid) (F : GpdFunctor X Y)
    (hmono : IsMono F) :
    (∀ x y : pi0 X, pi0Map F x = pi0Map F y → x = y) ∧ IsMono (tau0Map F) := by
  have hinj := pi0Map_injective_of_isMono F hmono
  exact ⟨hinj, discrete_isMono_of_injective (tau0Map F) hinj⟩

-- ============================================================================
-- Section 6: Part 5 — Concrete Non-Degeneracy Witnesses
-- ============================================================================

private theorem bz2Inl_isMono : IsMono bz2InlFunctor := by
  apply isEmbedding_to_isMono
  intro a b g
  refine ⟨g, rfl, fun f' hf' => hf'⟩

private theorem bz2Inl_tau0_isMono : IsMono (tau0Map bz2InlFunctor) :=
  (tau0Map_preserves_isMono bz2Gpd bz2PlusUnitGpd bz2InlFunctor bz2Inl_isMono).2

private theorem ptToBZ2_not_isMono : ¬ IsMono ptToBZ2Functor := by
  intro hmono
  have hemb := isMono_to_isEmbedding ptToBZ2Functor hmono
  obtain ⟨f, hf, _⟩ := hemb () () true
  cases f
  exact Bool.false_ne_true hf

private theorem ptToBZ2_tau0_isMono : IsMono (tau0Map ptToBZ2Functor) := by
  apply discrete_isMono_of_injective (tau0Map ptToBZ2Functor)
  intro x y _
  refine Quotient.ind (motive := fun x => ∀ y : pi0 unitGpd, x = y) (fun a => ?_) x y
  intro y
  refine Quotient.ind (motive := fun y => pi0Mk unitGpd a = y) (fun b => ?_) y
  cases a
  cases b
  rfl

end OMA.P_mo_474817

-- ============================================================================
-- Official OMA Solution Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_474817.main :=
  ⟨OMA.P_mo_474817.isMono_iff_isEmbedding,
   OMA.P_mo_474817.pi0Mk_eq_iff,
   OMA.P_mo_474817.tau0_universal_property,
   OMA.P_mo_474817.tau0Map_preserves_isMono,
   ⟨OMA.P_mo_474817.bz2Inl_isMono,
    OMA.P_mo_474817.bz2Inl_tau0_isMono,
    OMA.P_mo_474817.ptToBZ2_not_isMono,
    OMA.P_mo_474817.ptToBZ2_tau0_isMono⟩⟩
