import OMAStatements.S_mo_424268
open CategoryTheory
open OMA.S_mo_424268
namespace OMAAux_S_mo_424268
open CategoryTheory
theorem main_aux : ¬ ∀ (A B C : CochainComplex (ModuleCat.{0} ℤ) ℤ)
    (f f' : A ⟶ B) (g g' : B ⟶ C)
    (α : Homotopy f f') (β : Homotopy g g'),
    (α.compRight g).trans (β.compLeft f') =
      (β.compLeft f).trans (α.compRight g')  := by
  intro h
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let A : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
    CochainComplex.of (fun _ => Z) (fun _ => 0) (fun _ => Limits.zero_comp)
  let C : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
    CochainComplex.of (fun _ => Z) (fun n => if n = 0 then 𝟙 Z else 0) (fun n => by
      by_cases h0 : n = 0
      · rw [if_neg (show ¬ n + 1 = 0 by omega)]
        exact Limits.comp_zero
      · rw [if_neg h0]
        exact Limits.zero_comp)
  have dA : ∀ i j, A.d i j = 0 := by
    intro i j
    by_cases hij : i + 1 = j
    · subst hij
      exact CochainComplex.of_d (fun _ : ℤ => Z) (fun _ => 0) i
    · exact A.shape i j hij
  have dC : ∀ i : ℤ, C.d i (i + 1) = if i = 0 then 𝟙 Z else 0 := fun i => CochainComplex.of_d (fun _ : ℤ => Z) (fun n : ℤ => if n = 0 then 𝟙 Z else 0) i
  let g : A ⟶ C :=
    { f := fun i => if i = 1 then 𝟙 Z else 0
      comm' := by
        intro i j hij
        have hij' : i + 1 = j := hij
        subst hij'
        rw [dA, dC]
        by_cases h1 : i = 1
        · rw [if_neg (show ¬ i = 0 by omega)]
          exact Limits.comp_zero.trans Limits.zero_comp.symm
        · rw [if_neg h1]
          exact Limits.zero_comp.trans Limits.zero_comp.symm }
  let α : Homotopy (0 : A ⟶ A) 0 :=
    { hom := fun i j => if i = 2 ∧ j = 1 then 𝟙 Z else 0
      zero := fun i j hij => by
        rw [if_neg]
        rintro ⟨rfl, rfl⟩
        exact hij (show (1 : ℤ) + 1 = 2 by norm_num)
      comm := fun i => by
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by show i - 1 + 1 = i; omega), dA, dA]
        simp }
  let β : Homotopy g 0 :=
    { hom := fun i j => if i = 1 ∧ j = 0 then 𝟙 Z else 0
      zero := fun i j hij => by
        rw [if_neg]
        rintro ⟨rfl, rfl⟩
        exact hij (show (0 : ℤ) + 1 = 1 by norm_num)
      comm := fun i => by
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (k + 1) (k + 1 + 1) from rfl),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel k (k + 1) from rfl), dA, dC]
        show (if k + 1 = 1 then 𝟙 Z else 0) = _
        by_cases h0 : k = 0
        · subst h0
          simp
          rfl
        · rw [if_neg (show ¬ k + 1 = 1 by omega), if_neg h0]
          simp }
  have key := congrArg (fun H => H.hom 2 1) (h A A C 0 0 g 0 α β)
  simp [α, β, g, Homotopy.trans, Homotopy.compRight, Homotopy.compLeft] at key
  have := congrArg (fun φ : Z ⟶ Z => φ.hom (1 : ℤ)) key
  exact one_ne_zero (α := ℤ) this
end OMAAux_S_mo_424268

theorem OMA.solution : type_of% @OMA.S_mo_424268.main := by exact @OMAAux_S_mo_424268.main_aux
