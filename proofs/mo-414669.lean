import OMAStatements.S_mo_414669

namespace OMA.S_mo_414669
open CategoryTheory Simplicial

universe u

def u2 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 0
def v2 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 1

theorem cases2 (t : ⦋2⦌ ⟶ ⦋1⦌) : t = (⦋2⦌ : SimplexCategory).const ⦋1⦌ 0 ∨ t = (⦋2⦌ : SimplexCategory).const ⦋1⦌ 1 ∨ t = u2 ∨ t = v2 := by
  have h01 := t.toOrderHom.monotone (show (0:Fin 3) ≤ 1 by decide)
  have h12 := t.toOrderHom.monotone (show (1:Fin 3) ≤ 2 by decide)
  have key : ∀ i : Fin 3, t.toOrderHom i = t.toOrderHom i := fun _ => rfl
  have e : ∀ s : ⦋2⦌ ⟶ ⦋1⦌, (s.toOrderHom 0 = t.toOrderHom 0 ∧ s.toOrderHom 1 = t.toOrderHom 1 ∧ s.toOrderHom 2 = t.toOrderHom 2) → t = s := by
    intro s ⟨a, b, c⟩
    ext i; fin_cases i <;> simp [a, b, c]
  generalize t.toOrderHom 0 = a at *
  generalize t.toOrderHom 1 = b at *
  generalize t.toOrderHom 2 = c at *
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at h01 h12
  all_goals first
    | exact Or.inl (e _ (by decide))
    | exact Or.inr (Or.inl (e _ (by decide)))
    | exact Or.inr (Or.inr (Or.inl (e _ (by decide))))
    | exact Or.inr (Or.inr (Or.inr (e _ (by decide))))


def Pt : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PUnit.{u+1}

def Phi (X : SSet.{u}) : Prop :=
  ∃ x : X.obj (Opposite.op ⦋2⦌),
    X.map (SimplexCategory.δ 2).op x =
      X.map (SimplexCategory.σ 0).op (X.map (SimplexCategory.δ 0).op (X.map (SimplexCategory.δ 2).op x)) ∧
    x ≠ X.map (SimplexCategory.σ 0).op (X.map (SimplexCategory.δ 1).op x) ∧
    x ≠ X.map (SimplexCategory.σ 1).op (X.map (SimplexCategory.δ 2).op x)

theorem phi_transfer {X Y : SSet.{u}} (e : X ≅ Y) (h : Phi Y) : Phi X := by
  obtain ⟨x, h1, h2, h3⟩ := h
  have nat : ∀ {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (z : Y.obj m),
      X.map f (e.inv.app m z) = e.inv.app n (Y.map f z) := fun f z =>
    (ConcreteCategory.congr_hom (e.inv.naturality f) z).symm
  have inj : ∀ n, Function.Injective (e.inv.app n) := fun n a b hab => by
    have := congrArg (e.hom.app n) hab
    simpa using this
  refine ⟨e.inv.app _ x, ?_, ?_, ?_⟩
  · simp only [nat]; exact congrArg _ h1
  · intro h; apply h2; apply inj; rw [h]; simp only [nat]
  · intro h; apply h3; apply inj; rw [h]; simp only [nat]

abbrev L : SSet.{u} := joinObj (joinObj Pt Pt) Pt
abbrev R : SSet.{u} := joinObj Pt (joinObj Pt Pt)

theorem joinObj_map {A B : SSet.{u}} {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (x : Cell A B n) :
    (joinObj A B).map f x = restrict f x := rfl


def iu : Interior ⦋2⦌ := ⟨u2, by decide, by decide⟩
def iv : Interior ⦋2⦌ := ⟨v2, by decide, by decide⟩

theorem phi_R : Phi R := by
  refine ⟨Sum.inr (Sum.inr (PUnit.unit, iu, Sum.inr (Sum.inr (PUnit.unit, iv, PUnit.unit)))), ?_, ?_, ?_⟩
  · simp +decide [joinObj_map, restrict, collapse, iu, iv]
    rfl
  · simp +decide [joinObj_map, restrict, collapse, iu, iv]
    intro h
    have := congrArg (fun z : Cell Pt (joinObj Pt Pt) (Opposite.op ⦋2⦌) => match z with
      | Sum.inr (Sum.inr (_, _, Sum.inr (Sum.inr (_, t, _)))) => t.val
      | _ => u2) h
    revert this
    decide
  · simp +decide [joinObj_map, restrict, collapse, iu, iv]
    intro h; cases h

theorem c10 : SimplexCategory.δ (n := 1) 1 ≫ u2 = 𝟙 _ := by decide
theorem c11 : SimplexCategory.δ (n := 1) 1 ≫ v2 = 𝟙 _ := by decide
theorem c21 : SimplexCategory.δ (n := 1) 2 ≫ v2 = 𝟙 _ := by decide
theorem s0 : SimplexCategory.σ (n := 1) 0 = u2 := rfl
theorem s1 : SimplexCategory.σ (n := 1) 1 = v2 := rfl

theorem not_phi_L : ¬ Phi L := by
  rintro ⟨x, h1, h2, h3⟩
  rcases x with y | (p | ⟨y, ⟨t, ht0, ht1⟩, p⟩)
  · rcases y with q | (q | ⟨q, ⟨s, hs0, hs1⟩, q'⟩)
    · exact h2 rfl
    · exact h2 rfl
    · rcases cases2 s with rfl | rfl | rfl | rfl
      · exact absurd rfl hs0
      · exact absurd rfl hs1
      all_goals simp +decide [joinObj_map, restrict, collapse, c10, c11, c21, s0, s1] at h1 h2 h3
      all_goals first
        | exact h2 rfl
        | exact h3 rfl
  · exact h2 rfl
  · rcases cases2 t with rfl | rfl | rfl | rfl
    · exact absurd rfl ht0
    · exact absurd rfl ht1
    all_goals rcases y with q | (q | ⟨q, ⟨s, hs0, hs1⟩, q'⟩)
    all_goals try rcases cases2 s with rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hs0
    all_goals try exact absurd rfl hs1
    all_goals simp +decide [joinObj_map, restrict, collapse, c10, c11, c21, s0, s1] at h1 h2 h3
    all_goals first
      | exact h2 rfl
      | exact h3 rfl
      | cases h1

end OMA.S_mo_414669


theorem OMA.solution : type_of% @OMA.S_mo_414669.main := by
  constructor
  intro e
  exact OMA.S_mo_414669.not_phi_L
    (OMA.S_mo_414669.phi_transfer (e.app (OMA.S_mo_414669.Pt, (OMA.S_mo_414669.Pt, OMA.S_mo_414669.Pt)))
      OMA.S_mo_414669.phi_R)
