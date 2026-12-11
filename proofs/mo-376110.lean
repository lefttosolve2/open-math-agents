import OMAStatements.S_mo_376110
import Mathlib

-- Problem: mo-376110
-- Upstream: https://mathoverflow.net/questions/376110
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_376110

open CategoryTheory HomotopicalAlgebra CategoryTheory.Limits

universe u

structure Node (k : Bool) : Type u where
  val : ULift.{u} Bool

structure Edge {k : Bool} (a b : Node.{u} k) : Type u where
  le : a.val ≤ b.val
  label : Bool
  valid : k = true ∨ a.val = b.val ∨ label = false

theorem edge_ext {k : Bool} {a b : Node.{u} k} {f g : Edge a b}
    (h : f.label = g.label) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance nodeCat (k : Bool) : Category.{u} (Node.{u} k) where
  Hom := Edge
  id a := ⟨le_rfl, true, Or.inr (Or.inl rfl)⟩
  comp f g := ⟨f.le.trans g.le, f.label && g.label, by
    rcases f.valid with h | h | h
    · exact Or.inl h
    · rcases g.valid with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (by simp [h']))
    · exact Or.inr (Or.inr (by simp [h]))⟩
  id_comp f := edge_ext (by simp)
  comp_id f := edge_ext (by simp)
  assoc f g h := edge_ext (by simp [Bool.and_assoc])

def proj (k : Bool) : Node.{u} k ⥤ ULift.{u} Bool where
  obj a := a.val
  map f := homOfLE (Edge.le f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem liftOfEq (k : Bool) {a b : Node.{u} k} {R S : ULift.{u} Bool}
    (f : R ⟶ S) (φ : a ⟶ b) (ha : a.val = R) (hb : b.val = S) :
    (proj k).IsHomLift f φ :=
  IsHomLift.of_fac (proj k) f φ ha hb (Subsingleton.elim _ _)

theorem goodFibered : (proj.{u} true).IsFibered := by
  apply Functor.IsFibered.of_exists_isStronglyCartesian
  intro a R f
  let b : Node true := ⟨R⟩
  let φ : b ⟶ a := ⟨leOfHom f, true, Or.inl rfl⟩
  have : (proj true).IsHomLift f φ := liftOfEq true f φ rfl rfl
  refine ⟨b, φ, ?_⟩
  constructor
  intro a' g φ' _
  let χ : a' ⟶ b := ⟨leOfHom g, Edge.label φ', Or.inl rfl⟩
  refine ⟨χ, ⟨liftOfEq true g χ rfl rfl, edge_ext ?_⟩, ?_⟩
  · change (Edge.label φ' && true) = Edge.label φ'
    simp
  · intro ψ hψ
    apply edge_ext
    have h := congrArg Edge.label hψ.2
    change (Edge.label ψ && true) = Edge.label φ' at h
    simpa [χ] using h

theorem badNotFibered : ¬ (proj.{u} false).IsFibered := by
  intro h
  let hi : Node.{u} false := ⟨⟨true⟩⟩
  let lo : ULift.{u} Bool := ⟨false⟩
  let f : lo ⟶ (proj false).obj hi := homOfLE (by decide)
  obtain ⟨b, φ, hφ⟩ := Functor.IsPreFibered.exists_isCartesian' (p := proj false) f
  have hb : b.val = lo := IsHomLift.domain_eq (proj false) f φ
  have hne : b.val ≠ hi.val := by
    rw [hb]
    decide
  have hzero : Edge.label φ = false := by
    rcases (Edge.valid φ) with h' | h' | h'
    · contradiction
    · exact False.elim (hne h')
    · exact h'
  let χ : b ⟶ b := ⟨le_rfl, false, Or.inr (Or.inr rfl)⟩
  have : (proj false).IsHomLift (𝟙 lo) χ := liftOfEq false _ _ hb hb
  have : (proj false).IsHomLift (𝟙 lo) (𝟙 b) := liftOfEq false _ _ hb hb
  have heq : χ ≫ φ = (𝟙 b) ≫ φ := by
    apply edge_ext
    change (false && Edge.label φ) = (true && Edge.label φ)
    simp [hzero]
  have hbad := Functor.IsCartesian.ext (proj false) f φ χ (𝟙 b) heq
  have hbad' := congrArg Edge.label hbad
  change false = true at hbad'
  contradiction

def incl : Node.{u} false ⥤ Node.{u} true where
  obj a := ⟨a.val⟩
  map {a b} f := ⟨Edge.le (k := false) (a := a) (b := b) f, Edge.label f, Or.inl rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def collaps : Node.{u} true ⥤ Node.{u} false where
  obj a := ⟨a.val⟩
  map {a b} f := ⟨Edge.le (k := true) (a := a) (b := b) f, if a.val = b.val then Edge.label f else false, by
    by_cases h : a.val = b.val
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by simp [h]))⟩
  map_id a := edge_ext (by change (if a.val = a.val then true else false) = true; simp)
  map_comp {a b c} f g := by
    apply edge_ext
    change (if a.val = c.val then Edge.label f && Edge.label g else false) =
      ((if a.val = b.val then Edge.label f else false) &&
        (if b.val = c.val then Edge.label g else false))
    by_cases h : a.val = c.val
    · have hab : a.val = b.val := le_antisymm (Edge.le f) (h ▸ Edge.le g)
      have hbc : b.val = c.val := hab.symm.trans h
      simp [h, hbc]
    · by_cases hab : a.val = b.val
      · have hbc : b.val ≠ c.val := fun e => h (hab.trans e)
        simp [h, hbc]
      · simp [h, hab]

theorem incl_collaps : incl.{u} ⋙ collaps.{u} = 𝟭 (Node.{u} false) := by
  refine CategoryTheory.Functor.hext (F := incl.{u} ⋙ collaps.{u}) (G := 𝟭 (Node.{u} false)) (fun _ => rfl) ?_
  intro a b f
  change HEq (collaps.map (incl.map f) : a ⟶ b) f
  apply heq_of_eq
  apply edge_ext
  change (if a.val = b.val then Edge.label f else false) = Edge.label f
  rcases Edge.valid f with h | h | h
  · contradiction
  · simp [h]
  · simp [h]

def base : Cat.{u, u} := Cat.of (ULift.{u} Bool)

def good : Over base.{u} := Over.mk (proj.{u} true).toCatHom

def bad : Over base.{u} := Over.mk (proj.{u} false).toCatHom

def badRetract : Retract bad.{u} good.{u} where
  i := Over.homMk incl.{u}.toCatHom (by rfl)
  r := Over.homMk collaps.{u}.toCatHom (by rfl)
  retract := by
    apply Over.OverMorphism.ext
    apply Cat.ext
    exact incl_collaps

theorem fibrantRetract {C : Type u} [Category C] [ModelCategory C]
    {X Y : C} (R : Retract X Y) (hY : IsFibrant Y) : IsFibrant X := by
  let r : RetractArrow (terminal.from X) (terminal.from Y) :=
    { i := Arrow.homMk R.i (𝟙 _) (by change R.i ≫ terminal.from Y = terminal.from X ≫ 𝟙 _; exact Subsingleton.elim _ _)
      r := Arrow.homMk R.r (𝟙 _) (by change R.r ≫ terminal.from X = terminal.from Y ≫ 𝟙 _; exact Subsingleton.elim _ _)
      retract := by apply Arrow.hom_ext <;> simp [R.retract] }
  exact ⟨MorphismProperty.of_retract r hY.mem⟩

theorem counterexample :
    ¬ ∃ M : ModelCategory (Over base.{u}),
        letI := M
        ∀ X : Over base.{u}, X.hom.toFunctor.IsFibered ↔ IsFibrant X := by
  rintro ⟨M, h⟩
  let _ : ModelCategory (Over base.{u}) := M
  have hg : IsFibrant good.{u} := (h good.{u}).mp goodFibered
  have hb : IsFibrant bad.{u} := fibrantRetract badRetract hg
  exact badNotFibered ((h bad.{u}).mpr hb)

end OMA.Aux_mo_376110

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376110.main) := by
  intro h
  exact OMA.Aux_mo_376110.counterexample (h OMA.Aux_mo_376110.base)
