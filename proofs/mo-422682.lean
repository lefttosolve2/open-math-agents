import OMAStatements.S_mo_422682

open OMA.S_mo_422682
open CategoryTheory

def mo422682Regular (G : Type) [Group G] : Action (Type 0) G where
  V := G
  ρ :=
    { toFun := fun g => TypeCat.ofHom (fun x : G => g * x)
      map_one' := by
        change TypeCat.ofHom (fun x : G => 1 * x) = 𝟙 G
        ext x
        exact one_mul x
      map_mul' := by
        intro g h
        change TypeCat.ofHom (fun x : G => (g * h) * x) =
          TypeCat.ofHom (fun x : G => h * x) ≫ TypeCat.ofHom (fun x : G => g * x)
        ext x
        exact mul_assoc g h x }

def mo422682Point (G : Type) [Group G] : Action (Type 0) G where
  V := Unit
  ρ := 1

def mo422682Right {G : Type} [Group G] (a : G) :
    mo422682Regular G ⟶ mo422682Regular G where
  hom := TypeCat.ofHom (fun x : G => x * a)
  comm := by
    intro g
    ext x
    exact mul_assoc g (show G from x) a

lemma mo422682NoPoint {G : Type} [Group G] {a : G} (ha : a ≠ 1)
    (f : mo422682Point G ⟶ mo422682Regular G) : False := by
  have h := congrArg (fun k : Unit ⟶ G => k ()) (f.comm a)
  let x : G := f.hom ()
  change x = a * x at h
  exact ha (mul_right_cancel (h.symm.trans (one_mul _).symm))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422682.main) := by
  intro h
  let G := Multiplicative ℤ
  let a : G := Multiplicative.ofAdd 1
  have ha : a ≠ 1 := by
    intro ha
    have hh := congrArg Multiplicative.toAdd ha
    exact one_ne_zero hh
  obtain ⟨e⟩ := h G
  have hn : (𝟙 (mo422682Regular G)) ≠ mo422682Right a := by
    intro he
    have hv := congrArg (fun k : mo422682Regular G ⟶ mo422682Regular G => k.hom (1 : G)) he
    change (1 : G) = 1 * a at hv
    exact ha ((one_mul a).symm.trans hv.symm)
  have he : Nonempty (e.functor.obj (mo422682Regular G)) := by
    classical
    by_contra hh
    apply hn
    apply e.functor.map_injective
    ext x
    exact (hh ⟨x⟩).elim
  obtain ⟨x⟩ := he
  exact mo422682NoPoint ha (e.functor.preimage (TypeCat.ofHom (fun _ => x)))
