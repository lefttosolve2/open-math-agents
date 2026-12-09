import OMAStatements.S_mo_346012

namespace OMA.P_mo_346012

open OMA.S_mo_346012

private theorem sigma_eq_snd {α : Type} {P : α → Type} {a b : α}
    {x : P a} {y : P b} (h : a = b) (hs : (⟨a, x⟩ : Sigma P) = ⟨b, y⟩) :
    h ▸ x = y := by
  cases h
  cases hs
  rfl

private theorem sigma_mk_eq {α : Type} {P : α → Type} {a b : α}
    {x : P a} {y : P b} (h : a = b) (hxy : h ▸ x = y) :
    (⟨a, x⟩ : Sigma P) = ⟨b, y⟩ := by
  cases h
  cases hxy
  rfl

/-- Clause 1: Bijection between strict monoidal lifts on `∫ F → M` and lax monoidal
structures on the presheaf `F : M^op → Type`. -/
private def fibLiftEquivLax (M : StrictMonCat) (F : Presheaf M) :
    StrictMonoidalFibLift M F ≃ LaxMonoidalPresheaf M F where
  toFun := fun L =>
    { e := L.unitElem
      μ := fun _ _ x y => L.tensorObj x y
      μ_nat := fun f g x y => L.tensorMor_closed f g rfl rfl
      μ_assoc := fun X Y Z x y z =>
        sigma_eq_snd (M.tensor_assoc X Y Z) (L.tensor_assoc_obj X Y Z x y z)
      μ_left_unit := fun X x =>
        sigma_eq_snd (M.unit_tensor X) (L.unit_tensor_obj X x)
      μ_right_unit := fun X x =>
        sigma_eq_snd (M.tensor_unit X) (L.tensor_unit_obj X x) }
  invFun := fun L =>
    { unitElem := L.e
      tensorObj := fun {X Y} x y => L.μ X Y x y
      tensorMor_closed := fun {X' X Y' Y} {x' x y' y} f g hx hy => by
        rw [← hx, ← hy]
        exact L.μ_nat f g x y
      tensor_assoc_obj := fun X Y Z x y z =>
        sigma_mk_eq (M.tensor_assoc X Y Z) (L.μ_assoc X Y Z x y z)
      unit_tensor_obj := fun X x =>
        sigma_mk_eq (M.unit_tensor X) (L.μ_left_unit X x)
      tensor_unit_obj := fun X x =>
        sigma_mk_eq (M.tensor_unit X) (L.μ_right_unit X x) }
  left_inv := fun L => by cases L; rfl
  right_inv := fun L => by cases L; rfl

/-- Clause 2: Dual bijection between strict monoidal lifts on `∫_op F → M` and lax monoidal
structures on the covariant functor `F : M → Type`. -/
private def opFibLiftEquivLax (M : StrictMonCat) (F : CoPresheaf M) :
    StrictMonoidalOpFibLift M F ≃ LaxMonoidalCoPresheaf M F where
  toFun := fun L =>
    { e := L.unitElem
      μ := fun _ _ x y => L.tensorObj x y
      μ_nat := fun f g x y => L.tensorMor_closed f g rfl rfl
      μ_assoc := fun X Y Z x y z =>
        sigma_eq_snd (M.tensor_assoc X Y Z) (L.tensor_assoc_obj X Y Z x y z)
      μ_left_unit := fun X x =>
        sigma_eq_snd (M.unit_tensor X) (L.unit_tensor_obj X x)
      μ_right_unit := fun X x =>
        sigma_eq_snd (M.tensor_unit X) (L.tensor_unit_obj X x) }
  invFun := fun L =>
    { unitElem := L.e
      tensorObj := fun {X Y} x y => L.μ X Y x y
      tensorMor_closed := fun {X' X Y' Y} {x' x y' y} f g hx hy => by
        rw [← hx, ← hy]
        exact L.μ_nat f g x' y'
      tensor_assoc_obj := fun X Y Z x y z =>
        sigma_mk_eq (M.tensor_assoc X Y Z) (L.μ_assoc X Y Z x y z)
      unit_tensor_obj := fun X x =>
        sigma_mk_eq (M.unit_tensor X) (L.μ_left_unit X x)
      tensor_unit_obj := fun X x =>
        sigma_mk_eq (M.tensor_unit X) (L.μ_right_unit X x) }
  left_inv := fun L => by cases L; rfl
  right_inv := fun L => by cases L; rfl

/-- Clause 3: A monoidal discrete opfibration over `[C, C]` sends every monad on `C`
to a monoid in `Type`. -/
private def monadToMonoid (C : SmallCat) (F : CoPresheaf (EndMonCat C))
    (L : StrictMonoidalOpFibLift (EndMonCat C) F) (T : MonadOn C) :
    MonoidData (F.obj T.T) :=
  let lax := opFibLiftEquivLax (EndMonCat C) F L
  { one := F.map T.η lax.e
    mul := fun x y => F.map T.m (lax.μ T.T T.T x y)
    mul_assoc := fun a b c => by
      have h1 : lax.μ T.T T.T (F.map T.m (lax.μ T.T T.T a b)) c =
          F.map ((EndMonCat C).tensorMap T.m ((EndMonCat C).id T.T))
            (lax.μ ((EndMonCat C).tensor T.T T.T) T.T (lax.μ T.T T.T a b) c) :=
        (congrArg (lax.μ T.T T.T (F.map T.m (lax.μ T.T T.T a b))) (F.map_id T.T c).symm).trans
          (lax.μ_nat T.m ((EndMonCat C).id T.T) (lax.μ T.T T.T a b) c).symm
      have h2 : lax.μ T.T T.T a (F.map T.m (lax.μ T.T T.T b c)) =
          F.map ((EndMonCat C).tensorMap ((EndMonCat C).id T.T) T.m)
            (lax.μ T.T ((EndMonCat C).tensor T.T T.T) a (lax.μ T.T T.T b c)) :=
        (congrArg (fun u => lax.μ T.T T.T u (F.map T.m (lax.μ T.T T.T b c))) (F.map_id T.T a).symm).trans
          (lax.μ_nat ((EndMonCat C).id T.T) T.m a (lax.μ T.T T.T b c)).symm
      calc
        F.map T.m (lax.μ T.T T.T (F.map T.m (lax.μ T.T T.T a b)) c)
            = F.map T.m (F.map ((EndMonCat C).tensorMap T.m ((EndMonCat C).id T.T))
                (lax.μ ((EndMonCat C).tensor T.T T.T) T.T (lax.μ T.T T.T a b) c)) :=
              congrArg (F.map T.m) h1
        _   = F.map ((EndMonCat C).comp ((EndMonCat C).tensorMap T.m ((EndMonCat C).id T.T)) T.m)
                (lax.μ ((EndMonCat C).tensor T.T T.T) T.T (lax.μ T.T T.T a b) c) :=
              (F.map_comp ((EndMonCat C).tensorMap T.m ((EndMonCat C).id T.T)) T.m _).symm
        _   = F.map ((EndMonCat C).comp ((EndMonCat C).tensorMap ((EndMonCat C).id T.T) T.m) T.m)
                (lax.μ ((EndMonCat C).tensor T.T T.T) T.T (lax.μ T.T T.T a b) c) :=
              congrArg (fun f => F.map f _) T.assoc
        _   = F.map ((EndMonCat C).comp ((EndMonCat C).tensorMap ((EndMonCat C).id T.T) T.m) T.m)
                (lax.μ T.T ((EndMonCat C).tensor T.T T.T) a (lax.μ T.T T.T b c)) :=
              congrArg (F.map _) (lax.μ_assoc T.T T.T T.T a b c)
        _   = F.map T.m (F.map ((EndMonCat C).tensorMap ((EndMonCat C).id T.T) T.m)
                (lax.μ T.T ((EndMonCat C).tensor T.T T.T) a (lax.μ T.T T.T b c))) :=
              F.map_comp ((EndMonCat C).tensorMap ((EndMonCat C).id T.T) T.m) T.m _
        _   = F.map T.m (lax.μ T.T T.T a (F.map T.m (lax.μ T.T T.T b c))) :=
              congrArg (F.map T.m) h2.symm
    one_mul := fun a => by
      have h1 : lax.μ T.T T.T (F.map T.η lax.e) a =
          F.map ((EndMonCat C).tensorMap T.η ((EndMonCat C).id T.T))
            (lax.μ (EndMonCat C).unit T.T lax.e a) :=
        (congrArg (lax.μ T.T T.T (F.map T.η lax.e)) (F.map_id T.T a).symm).trans
          (lax.μ_nat T.η ((EndMonCat C).id T.T) lax.e a).symm
      have h2 := congrArg (F.map T.m) h1
      have h3 := (F.map_comp ((EndMonCat C).tensorMap T.η ((EndMonCat C).id T.T)) T.m
        (lax.μ (EndMonCat C).unit T.T lax.e a)).symm
      have h4 : F.map ((EndMonCat C).comp ((EndMonCat C).tensorMap T.η ((EndMonCat C).id T.T)) T.m)
          (lax.μ (EndMonCat C).unit T.T lax.e a) =
          F.map ((EndMonCat C).id T.T) (lax.μ (EndMonCat C).unit T.T lax.e a) :=
        congrArg (fun f : (EndMonCat C).Hom T.T T.T => F.map f (lax.μ (EndMonCat C).unit T.T lax.e a)) T.left_unit
      have h5 : F.map ((EndMonCat C).id T.T) (lax.μ (EndMonCat C).unit T.T lax.e a) =
          lax.μ (EndMonCat C).unit T.T lax.e a :=
        F.map_id T.T (lax.μ (EndMonCat C).unit T.T lax.e a)
      exact h2.trans (h3.trans (h4.trans (h5.trans (lax.μ_left_unit T.T a))))
    mul_one := fun a => by
      have h1 : lax.μ T.T T.T a (F.map T.η lax.e) =
          F.map ((EndMonCat C).tensorMap ((EndMonCat C).id T.T) T.η)
            (lax.μ T.T (EndMonCat C).unit a lax.e) :=
        (congrArg (fun u => lax.μ T.T T.T u (F.map T.η lax.e)) (F.map_id T.T a).symm).trans
          (lax.μ_nat ((EndMonCat C).id T.T) T.η a lax.e).symm
      have h2 := congrArg (F.map T.m) h1
      have h3 := (F.map_comp ((EndMonCat C).tensorMap ((EndMonCat C).id T.T) T.η) T.m
        (lax.μ T.T (EndMonCat C).unit a lax.e)).symm
      have h4 : F.map ((EndMonCat C).comp ((EndMonCat C).tensorMap ((EndMonCat C).id T.T) T.η) T.m)
          (lax.μ T.T (EndMonCat C).unit a lax.e) =
          F.map ((EndMonCat C).id T.T) (lax.μ T.T (EndMonCat C).unit a lax.e) :=
        congrArg (fun f : (EndMonCat C).Hom T.T T.T => F.map f (lax.μ T.T (EndMonCat C).unit a lax.e)) T.right_unit
      have h5 : F.map ((EndMonCat C).id T.T) (lax.μ T.T (EndMonCat C).unit a lax.e) =
          lax.μ T.T (EndMonCat C).unit a lax.e :=
        F.map_id T.T (lax.μ T.T (EndMonCat C).unit a lax.e)
      exact h2.trans (h3.trans (h4.trans (h5.trans (lax.μ_right_unit T.T a)))) }

/-- Clause 4: Dually, a monoidal discrete fibration over `[C, C]` sends every comonad on `C`
to a monoid in `Type`. -/
private def comonadToMonoid (C : SmallCat) (F : Presheaf (EndMonCat C))
    (L : StrictMonoidalFibLift (EndMonCat C) F) (W : ComonadOn C) :
    MonoidData (F.obj W.W) :=
  let lax := fibLiftEquivLax (EndMonCat C) F L
  { one := F.map W.ε lax.e
    mul := fun x y => F.map W.δ (lax.μ W.W W.W x y)
    mul_assoc := fun a b c => by
      have h1 : lax.μ W.W W.W (F.map W.δ (lax.μ W.W W.W a b)) c =
          F.map ((EndMonCat C).tensorMap W.δ ((EndMonCat C).id W.W))
            (lax.μ ((EndMonCat C).tensor W.W W.W) W.W (lax.μ W.W W.W a b) c) :=
        (congrArg (lax.μ W.W W.W (F.map W.δ (lax.μ W.W W.W a b))) (F.map_id W.W c).symm).trans
          (lax.μ_nat W.δ ((EndMonCat C).id W.W) (lax.μ W.W W.W a b) c).symm
      have h2 : lax.μ W.W W.W a (F.map W.δ (lax.μ W.W W.W b c)) =
          F.map ((EndMonCat C).tensorMap ((EndMonCat C).id W.W) W.δ)
            (lax.μ W.W ((EndMonCat C).tensor W.W W.W) a (lax.μ W.W W.W b c)) :=
        (congrArg (fun u => lax.μ W.W W.W u (F.map W.δ (lax.μ W.W W.W b c))) (F.map_id W.W a).symm).trans
          (lax.μ_nat ((EndMonCat C).id W.W) W.δ a (lax.μ W.W W.W b c)).symm
      calc
        F.map W.δ (lax.μ W.W W.W (F.map W.δ (lax.μ W.W W.W a b)) c)
            = F.map W.δ (F.map ((EndMonCat C).tensorMap W.δ ((EndMonCat C).id W.W))
                (lax.μ ((EndMonCat C).tensor W.W W.W) W.W (lax.μ W.W W.W a b) c)) :=
              congrArg (F.map W.δ) h1
        _   = F.map ((EndMonCat C).comp W.δ ((EndMonCat C).tensorMap W.δ ((EndMonCat C).id W.W)))
                (lax.μ ((EndMonCat C).tensor W.W W.W) W.W (lax.μ W.W W.W a b) c) :=
              (F.map_comp W.δ ((EndMonCat C).tensorMap W.δ ((EndMonCat C).id W.W)) _).symm
        _   = F.map ((EndMonCat C).comp W.δ ((EndMonCat C).tensorMap ((EndMonCat C).id W.W) W.δ))
                (lax.μ ((EndMonCat C).tensor W.W W.W) W.W (lax.μ W.W W.W a b) c) :=
              congrArg (fun f => F.map f _) W.coassoc
        _   = F.map ((EndMonCat C).comp W.δ ((EndMonCat C).tensorMap ((EndMonCat C).id W.W) W.δ))
                (lax.μ W.W ((EndMonCat C).tensor W.W W.W) a (lax.μ W.W W.W b c)) :=
              congrArg (F.map _) (lax.μ_assoc W.W W.W W.W a b c)
        _   = F.map W.δ (F.map ((EndMonCat C).tensorMap ((EndMonCat C).id W.W) W.δ)
                (lax.μ W.W ((EndMonCat C).tensor W.W W.W) a (lax.μ W.W W.W b c))) :=
              F.map_comp W.δ ((EndMonCat C).tensorMap ((EndMonCat C).id W.W) W.δ) _
        _   = F.map W.δ (lax.μ W.W W.W a (F.map W.δ (lax.μ W.W W.W b c))) :=
              congrArg (F.map W.δ) h2.symm
    one_mul := fun a => by
      have h1 : lax.μ W.W W.W (F.map W.ε lax.e) a =
          F.map ((EndMonCat C).tensorMap W.ε ((EndMonCat C).id W.W))
            (lax.μ (EndMonCat C).unit W.W lax.e a) :=
        (congrArg (lax.μ W.W W.W (F.map W.ε lax.e)) (F.map_id W.W a).symm).trans
          (lax.μ_nat W.ε ((EndMonCat C).id W.W) lax.e a).symm
      have h2 := congrArg (F.map W.δ) h1
      have h3 := (F.map_comp W.δ ((EndMonCat C).tensorMap W.ε ((EndMonCat C).id W.W))
        (lax.μ (EndMonCat C).unit W.W lax.e a)).symm
      have h4 : F.map ((EndMonCat C).comp W.δ ((EndMonCat C).tensorMap W.ε ((EndMonCat C).id W.W)))
          (lax.μ (EndMonCat C).unit W.W lax.e a) =
          F.map ((EndMonCat C).id W.W) (lax.μ (EndMonCat C).unit W.W lax.e a) :=
        congrArg (fun f : (EndMonCat C).Hom W.W W.W => F.map f (lax.μ (EndMonCat C).unit W.W lax.e a)) W.left_counit
      have h5 : F.map ((EndMonCat C).id W.W) (lax.μ (EndMonCat C).unit W.W lax.e a) =
          lax.μ (EndMonCat C).unit W.W lax.e a :=
        F.map_id W.W (lax.μ (EndMonCat C).unit W.W lax.e a)
      exact h2.trans (h3.trans (h4.trans (h5.trans (lax.μ_left_unit W.W a))))
    mul_one := fun a => by
      have h1 : lax.μ W.W W.W a (F.map W.ε lax.e) =
          F.map ((EndMonCat C).tensorMap ((EndMonCat C).id W.W) W.ε)
            (lax.μ W.W (EndMonCat C).unit a lax.e) :=
        (congrArg (fun u => lax.μ W.W W.W u (F.map W.ε lax.e)) (F.map_id W.W a).symm).trans
          (lax.μ_nat ((EndMonCat C).id W.W) W.ε a lax.e).symm
      have h2 := congrArg (F.map W.δ) h1
      have h3 := (F.map_comp W.δ ((EndMonCat C).tensorMap ((EndMonCat C).id W.W) W.ε)
        (lax.μ W.W (EndMonCat C).unit a lax.e)).symm
      have h4 : F.map ((EndMonCat C).comp W.δ ((EndMonCat C).tensorMap ((EndMonCat C).id W.W) W.ε))
          (lax.μ W.W (EndMonCat C).unit a lax.e) =
          F.map ((EndMonCat C).id W.W) (lax.μ W.W (EndMonCat C).unit a lax.e) :=
        congrArg (fun f : (EndMonCat C).Hom W.W W.W => F.map f (lax.μ W.W (EndMonCat C).unit a lax.e)) W.right_counit
      have h5 : F.map ((EndMonCat C).id W.W) (lax.μ W.W (EndMonCat C).unit a lax.e) =
          lax.μ W.W (EndMonCat C).unit a lax.e :=
        F.map_id W.W (lax.μ W.W (EndMonCat C).unit a lax.e)
      exact h2.trans (h3.trans (h4.trans (h5.trans (lax.μ_right_unit W.W a)))) }

/-- Positive witness: additive lax monoidal structure `(0, +)` on `natCoPresheaf`. -/
private def natLaxAdd : LaxMonoidalCoPresheaf (EndMonCat arrowCat) natCoPresheaf where
  e := (0 : Nat)
  μ := fun _ _ m n => Nat.add m n
  μ_nat := fun _ _ _ _ => rfl
  μ_assoc := fun _ _ _ a b c => Nat.add_assoc a b c
  μ_left_unit := fun _ a => Nat.zero_add a
  μ_right_unit := fun _ a => Nat.add_zero a

/-- Two endofunctors on `boolCat` whose composite lands in the empty fiber of `brokenPresheaf`. -/
private def notBoolEndo : EndoFunctor boolCat where
  obj := fun b => !b
  map := fun f => ⟨congrArg Bool.not f.down⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def constFalseBoolEndo : EndoFunctor boolCat where
  obj := fun _ => false
  map := fun _ => ⟨rfl⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private theorem broken_no_lax :
    LaxMonoidalPresheaf (EndMonCat boolCat) brokenPresheaf → False := by
  intro lax
  have hnot : brokenPresheaf.obj notBoolEndo := ⟨fun ⟨_, h⟩ => Bool.noConfusion h⟩
  have hcf : brokenPresheaf.obj constFalseBoolEndo := ⟨fun ⟨h, _⟩ => Bool.noConfusion h⟩
  exact (lax.μ notBoolEndo constFalseBoolEndo hnot hcf).down ⟨rfl, rfl⟩

private theorem concrete_witnesses :
    (constTrueMonad.T.obj false ≠ false ∧
     constFalseComonad.W.obj true ≠ true ∧
     ∃ (_ : StrictMonoidalOpFibLift (EndMonCat arrowCat) natCoPresheaf)
       (M : MonoidData (natCoPresheaf.obj constTrueMonad.T)),
       M.one ≠ (1 : Nat) ∧ M.mul (1 : Nat) (1 : Nat) ≠ (1 : Nat)) ∧
    (Nonempty (brokenPresheaf.obj (endoId boolCat)) ∧
     (StrictMonoidalFibLift (EndMonCat boolCat) brokenPresheaf → False) ∧
     (LaxMonoidalPresheaf (EndMonCat boolCat) brokenPresheaf → False)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨⟨⟨fun ⟨h, _⟩ => Bool.noConfusion h⟩⟩, ?_, broken_no_lax⟩⟩
  · intro h; exact Bool.noConfusion h
  · intro h; exact Bool.noConfusion h
  · let L := (opFibLiftEquivLax (EndMonCat arrowCat) natCoPresheaf).symm natLaxAdd
    let M := monadToMonoid arrowCat natCoPresheaf L constTrueMonad
    exact ⟨L, M, fun h => Nat.noConfusion h, fun h => Nat.noConfusion (Nat.succ.inj h)⟩
  · intro L
    exact broken_no_lax (fibLiftEquivLax (EndMonCat boolCat) brokenPresheaf L)

end OMA.P_mo_346012

theorem OMA.solution : type_of% @OMA.S_mo_346012.main :=
  ⟨fun M F => ⟨OMA.P_mo_346012.fibLiftEquivLax M F⟩,
   fun M F => ⟨OMA.P_mo_346012.opFibLiftEquivLax M F⟩,
   fun C F L T => ⟨OMA.P_mo_346012.monadToMonoid C F L T⟩,
   fun C F L W => ⟨OMA.P_mo_346012.comonadToMonoid C F L W⟩,
   OMA.P_mo_346012.concrete_witnesses⟩
