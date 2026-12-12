import OMAStatements.S_mo_160772
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

open OMA.S_mo_160772

namespace OMA.P_mo_160772

lemma double_zero (a : ZMod 2) : a + a = 0 := by
  conv_lhs => arg 2; rw [← ZMod.neg_eq_self_mod_two a]
  exact add_neg_cancel a

lemma square_zero (X : Type) (k : ℕ) (c : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (coboundary c) = 0 := by
  funext σ
  change (∑ i : Fin (k + 3), ∑ j : Fin (k + 2), c ((σ ∘ i.succAbove) ∘ j.succAbove)) = 0
  rw [← Fintype.sum_prod_type']
  let swap : Fin (k + 3) × Fin (k + 2) → Fin (k + 3) × Fin (k + 2) :=
    fun p => (p.1.succAbove p.2, p.2.predAbove p.1)
  apply Finset.sum_ninvolution swap
  · rintro ⟨i, j⟩
    have h : (σ ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove =
        (σ ∘ i.succAbove) ∘ j.succAbove := by
      funext x
      simp only [Function.comp_apply, Fin.succAbove_succAbove_succAbove_predAbove]
    change c ((σ ∘ i.succAbove) ∘ j.succAbove) +
      c ((σ ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove) = 0
    rw [h, double_zero]
  · rintro ⟨i, j⟩ _ h
    exact Fin.succAbove_ne i j (congrArg Prod.fst h)
  · intros
    exact Finset.mem_univ _
  · rintro ⟨i, j⟩
    have h := Fin.succAbove_succAbove_predAbove i j
    refine Prod.ext h (Fin.succAbove_right_injective (p := i) ?_)
    change i.succAbove ((j.predAbove i).predAbove (i.succAbove j)) = i.succAbove j
    calc
      _ = ((i.succAbove j).succAbove (j.predAbove i)).succAbove
          ((j.predAbove i).predAbove (i.succAbove j)) :=
        congrArg (fun z => z.succAbove ((j.predAbove i).predAbove (i.succAbove j))) h.symm
      _ = _ := Fin.succAbove_succAbove_predAbove (i.succAbove j) (j.predAbove i)

lemma commute_pullback (P X : Type) (k : ℕ) (π : P → X)
    (c : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (pullback π c) = pullback π (coboundary c) := rfl

lemma cone (E : Type) (n : ℕ) (x : E) (w : (Fin (n + 2) → E) → ZMod 2)
    (hw : coboundary w = 0) : coboundary (canonTriv x w) = w := by
  funext σ
  have h := congrFun hw (Fin.cons x σ)
  rw [coboundary, Fin.sum_univ_succ] at h
  simp only [Fin.succAbove_zero, Fin.cons_comp_succ,
    Fin.cons_comp_succ_succAbove, Pi.zero_apply] at h
  exact ((eq_neg_of_add_eq_zero_left h).trans (ZMod.neg_eq_self_mod_two _)).symm

lemma delta_add {X : Type} {k : ℕ} (a b : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (a + b) = coboundary a + coboundary b := by
  funext σ
  simp only [coboundary, Pi.add_apply, Finset.sum_add_distrib]

lemma delta_sub {X : Type} {k : ℕ} (a b : (Fin (k + 1) → X) → ZMod 2) :
    coboundary (a - b) = coboundary a - coboundary b := by
  funext σ
  simp only [coboundary, Pi.sub_apply, Finset.sum_sub_distrib]

lemma bar {G : Type} [Group G] (w : G → G → ZMod 2)
    (hw : ∀ a b c, w a b + w (a * b) c = w b c + w a (b * c)) :
    coboundary (barW2 w) = 0 := by
  funext σ
  rw [coboundary, Fin.sum_univ_four]
  let a := (σ 0)⁻¹ * σ 1
  let b := (σ 1)⁻¹ * σ 2
  let c := (σ 2)⁻¹ * σ 3
  change w b c + w ((σ 0)⁻¹ * σ 2) c + w a ((σ 1)⁻¹ * σ 3) + w a b = 0
  have hab : a * b = (σ 0)⁻¹ * σ 2 := by simp [a, b, mul_assoc]
  have hbc : b * c = (σ 1)⁻¹ * σ 3 := by simp [b, c, mul_assoc]
  rw [← hab, ← hbc]
  calc
    _ = (w a b + w (a * b) c) + (w b c + w a (b * c)) := by abel
    _ = 0 := by rw [hw, double_zero]

end OMA.P_mo_160772

open OMA.P_mo_160772

theorem OMA.solution : type_of% @OMA.S_mo_160772.main := by
  refine ⟨square_zero, commute_pullback, cone, ?_, ?_, ?_, ?_⟩
  · intro G H _ _ ι s w _ addI central inj factor
    have shift (x y : H) (a : ZMod 2) : x * (ι a * y) = ι a * (x * y) := by
      rw [← mul_assoc, ← central, mul_assoc]
    constructor
    · apply bar
      intro a b c
      apply inj
      apply mul_right_cancel (b := s ((a * b) * c))
      calc
        _ = (s a * s b) * s c := by rw [addI, mul_assoc, ← factor, ← mul_assoc, ← factor]
        _ = s a * (s b * s c) := mul_assoc ..
        _ = _ := by
          rw [factor b c, shift, factor a (b * c), ← mul_assoc, ← addI,
            add_comm (w b c), mul_assoc a b c, add_comm (w a (b * c))]
    · intro η
      have h (g h : G) :
          (ι (η g) * s g) * (ι (η h) * s h) =
            ι (η g + η h + w g h) * s (g * h) := by
        rw [mul_assoc, shift, factor, ← mul_assoc (ι (η h)),
          ← addI, ← mul_assoc, ← addI, add_assoc]
      constructor
      · intro he g j
        have e := inj (mul_right_cancel ((he g j).trans (h g j)))
        calc
          η g + η j + η (g * j) = (η g + η j) + (η g + η j) + w g j := by rw [e]; abel
          _ = w g j := by rw [double_zero, zero_add]
      · intro he g j
        rw [h, ← he g j, ← add_assoc, double_zero, zero_add]
  · intro P X n π w F η hF hη
    refine ⟨?_, ?_, ?_⟩
    · rw [delta_sub, commute_pullback, hη, hF, sub_self]
    · intro hnorm σ hσ
      obtain ⟨x, hx⟩ := hσ
      have h : π ∘ σ = fun _ => x := funext hx
      have eqn : (pullback π η - F) σ = F σ := by
        simp only [Pi.sub_apply, pullback, h, hnorm, zero_sub, ZMod.neg_eq_self_mod_two]
      exact ⟨eqn, congrArg signOf eqn⟩
    · intro η₂ hη₂
      refine ⟨by rw [delta_sub, hη, hη₂, sub_self], ?_⟩
      funext σ
      simp only [pullback, Pi.sub_apply]
      abel
  · intro P X k π w F η β _ hη
    refine ⟨by rw [delta_add, hη, square_zero, add_zero], ?_⟩
    rw [commute_pullback]
    funext σ
    simp only [pullback, Pi.add_apply, Pi.sub_apply]
    abel
  · constructor
    · intro a b
      fin_cases a <;> fin_cases b <;> decide
    · intro a
      fin_cases a <;> decide
