import OMAStatements.S_mo_160772
import Mathlib

open OMA.S_mo_160772 in
/-- `δ² = 0` via the involution `(i, j) ↦ (i.succAbove j, j.predAbove i)` on pairs of faces;
the cone identity by splitting off the apex face; the group part from associativity of the section;
the rest by additivity of `δ` and `π*` and characteristic two. -/
theorem OMA.solution : type_of% @OMA.S_mo_160772.main := by
  have two : ∀ z : ZMod 2, z + z = 0 := by decide
  have dd : ∀ (X : Type) (k : ℕ) (c : (Fin (k + 1) → X) → ZMod 2),
      coboundary (coboundary c) = 0 := by
    intro X k c
    funext σ
    simp only [coboundary, Pi.zero_apply]
    rw [← Finset.sum_product']
    refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_ ?_ ?_
    · intro p _
      have e : ((σ ∘ (p.1.succAbove p.2).succAbove) ∘ (p.2.predAbove p.1).succAbove) =
          ((σ ∘ p.1.succAbove) ∘ p.2.succAbove) := by
        funext x
        simp only [Function.comp, Fin.succAbove_succAbove_succAbove_predAbove]
      simp only
      rw [e]
      exact two _
    · intro p _ _ h
      exact Fin.succAbove_ne _ _ (congrArg Prod.fst h)
    · intro p _
      simp
    · intro p _
      exact Prod.ext (Fin.succAbove_succAbove_predAbove _ _) (Fin.predAbove_predAbove_succAbove _ _)
  have pull : ∀ (P X : Type) (k : ℕ) (π : P → X) (c : (Fin (k + 1) → X) → ZMod 2),
      coboundary (pullback π c) = pullback π (coboundary c) := by
    intro P X k π c
    funext σ
    rfl
  have cadd : ∀ (X : Type) (k : ℕ) (a b : (Fin (k + 1) → X) → ZMod 2),
      coboundary (a + b) = coboundary a + coboundary b := by
    intro X k a b
    funext σ
    simp [coboundary, Finset.sum_add_distrib]
  have csub : ∀ (X : Type) (k : ℕ) (a b : (Fin (k + 1) → X) → ZMod 2),
      coboundary (a - b) = coboundary a - coboundary b := by
    intro X k a b
    funext σ
    simp [coboundary, Finset.sum_sub_distrib]
  refine ⟨dd, pull, ?_, ?_, ?_, ?_, ?_⟩
  · intro E n x₀ w hw
    funext σ
    have h := congrFun hw (Fin.cons x₀ σ)
    simp only [coboundary, Pi.zero_apply] at h
    rw [Fin.sum_univ_succ] at h
    have e0 : (Fin.cons x₀ σ : Fin (n + 3) → E) ∘ (0 : Fin (n + 3)).succAbove = σ := by
      funext j
      simp
    have e1 : ∀ i : Fin (n + 2), (Fin.cons x₀ σ : Fin (n + 3) → E) ∘ i.succ.succAbove =
        Fin.cons x₀ (σ ∘ i.succAbove) := by
      intro i
      funext j
      cases j using Fin.cases with
      | zero => simp [Fin.succ_succAbove_zero]
      | succ j => simp [Fin.succ_succAbove_succ]
    rw [e0] at h
    simp only [e1] at h
    have key : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
    exact key _ _ h
  · intro G G' _ _ ι s w h0 hadd hcen hinj hs
    have hcoc : ∀ a b c, w a b + w (a * b) c = w b c + w a (b * c) := by
      intro a b c
      apply hinj
      rw [hadd, hadd]
      have e := mul_assoc (s a) (s b) (s c)
      rw [hs a b, mul_assoc (ι (w a b)) (s (a * b)) (s c), hs (a * b) c, hs b c,
        ← mul_assoc (s a), ← hcen (w b c) (s a), mul_assoc (ι (w b c)) (s a) (s (b * c)),
        hs a (b * c), ← mul_assoc a b c, ← mul_assoc, ← mul_assoc] at e
      exact mul_right_cancel e
    refine ⟨?_, fun η => ?_⟩
    · funext σ
      rw [coboundary, Fin.sum_univ_four]
      show w ((σ 1)⁻¹ * σ 2) ((σ 2)⁻¹ * σ 3) + w ((σ 0)⁻¹ * σ 2) ((σ 2)⁻¹ * σ 3) +
        w ((σ 0)⁻¹ * σ 1) ((σ 1)⁻¹ * σ 3) + w ((σ 0)⁻¹ * σ 1) ((σ 1)⁻¹ * σ 2) = 0
      have h := hcoc ((σ 0)⁻¹ * σ 1) ((σ 1)⁻¹ * σ 2) ((σ 2)⁻¹ * σ 3)
      rw [show (σ 0)⁻¹ * σ 1 * ((σ 1)⁻¹ * σ 2) = (σ 0)⁻¹ * σ 2 by group,
        show (σ 1)⁻¹ * σ 2 * ((σ 2)⁻¹ * σ 3) = (σ 1)⁻¹ * σ 3 by group] at h
      have key : ∀ A B C D : ZMod 2, A + B = C + D → C + B + D + A = 0 := by decide
      exact key _ _ _ _ h
    · have key : ∀ g h, (ι (η g) * s g) * (ι (η h) * s h) =
          ι (η g + η h + w g h) * s (g * h) := by
        intro g h
        calc (ι (η g) * s g) * (ι (η h) * s h) = ι (η g) * (s g * ι (η h)) * s h := by
              simp only [mul_assoc]
          _ = ι (η g) * (ι (η h) * s g) * s h := by rw [← hcen (η h) (s g)]
          _ = ι (η g) * ι (η h) * (s g * s h) := by simp only [mul_assoc]
          _ = ι (η g) * ι (η h) * (ι (w g h) * s (g * h)) := by rw [hs]
          _ = ι (η g + η h + w g h) * s (g * h) := by rw [hadd, hadd]; simp only [mul_assoc]
      constructor
      · intro H g h
        have e := H g h
        rw [key] at e
        have e2 := hinj (mul_right_cancel e)
        have z : ∀ a b c d : ZMod 2, c = a + b + d → a + b + c = d := by decide
        exact z _ _ _ _ e2
      · intro H g h
        rw [key, ← H g h]
        have z : ∀ a b c : ZMod 2, a + b + (a + b + c) = c := by decide
        rw [z]
  · intro P X n π w F η hF hη
    refine ⟨?_, ?_, ?_⟩
    · rw [csub, pull, hη, hF, sub_self]
    · intro hn σ ⟨x, hx⟩
      have e : (pullback π η - F) σ = F σ := by
        have hc : π ∘ σ = fun _ => x := funext hx
        show η (π ∘ σ) - F σ = F σ
        rw [hc, hn]
        have z : ∀ a : ZMod 2, 0 - a = a := by decide
        exact z _
      exact ⟨e, by rw [e]⟩
    · intro η₂ hη₂
      refine ⟨by rw [csub, hη, hη₂, sub_self], ?_⟩
      funext σ
      simp [pullback]
  · intro P X k π w F η β hF hη
    refine ⟨by rw [cadd, hη, dd, add_zero], ?_⟩
    funext σ
    have e : coboundary (pullback π β) σ = coboundary β (π ∘ σ) := by rw [pull]; rfl
    simp only [Pi.add_apply, Pi.sub_apply, e]
    show (η (π ∘ σ) + coboundary β (π ∘ σ)) - F σ = (η (π ∘ σ) - F σ) + coboundary β (π ∘ σ)
    ring
  · constructor
    · unfold signOf; decide
    · unfold signOf; decide
