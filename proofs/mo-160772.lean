import OMAStatements.S_mo_160772
import Mathlib

-- Problem: mo-160772
-- Upstream: https://mathoverflow.net/questions/160772
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_160772
open OMA.S_mo_160772

variable {X : Type} {n : ℕ}

def d (c : (Fin n → X) → ZMod 2) (σ : Fin (n+1) → X) : ZMod 2 :=
  ∑ i : Fin (n+1), c (σ ∘ i.succAbove)

lemma cone (c : (Fin (n+1) → X) → ZMod 2) (x : X) (σ : Fin (n+1) → X) :
    d c (Fin.cons x σ) = c σ + d (fun τ => c (Fin.cons x τ)) σ := by
  unfold d
  rw [Fin.sum_univ_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply congrArg c
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.succ_succAbove_succ]

lemma twice (a : ZMod 2) : a + a = 0 := by revert a; decide

lemma square (c : (Fin n → X) → ZMod 2) : d (d c) = 0 := by
  induction n with
  | zero =>
    funext σ
    have hc (t : Fin 0 → X) : c t = c Fin.elim0 := congrArg c (Subsingleton.elim _ _)
    simp [d, hc, show (2 : ZMod 2) = 0 by decide]
  | succ n ih =>
    funext σ
    obtain ⟨x, τ, rfl⟩ : ∃ x τ, σ = Fin.cons x τ :=
      ⟨σ 0, Fin.tail σ, (Fin.cons_self_tail σ).symm⟩
    rw [cone]
    simp_rw [cone c]
    have h := congrFun (ih (fun t => c (Fin.cons x t))) τ
    unfold d at h ⊢
    rw [Finset.sum_add_distrib, h, Pi.zero_apply, add_zero, twice, Pi.zero_apply]

lemma trivialize (x : X) (w : (Fin (n+2) → X) → ZMod 2)
    (h : coboundary w = 0) : coboundary (canonTriv x w) = w := by
  funext σ
  have e : d w (Fin.cons x σ) = 0 := congrFun h _
  rw [cone] at e
  exact add_left_cancel (e.trans (twice (w σ)).symm)

lemma extension (G H : Type) [Group G] [Group H]
    (ι : ZMod 2 → H) (s : G → H) (w : G → G → ZMod 2)
    (_ : ι 0 = 1) (hm : ∀ a b, ι (a + b) = ι a * ι b)
    (hc : ∀ a g, ι a * g = g * ι a) (hi : Function.Injective ι)
    (hs : ∀ g h, s g * s h = ι (w g h) * s (g * h)) :
    coboundary (barW2 w) = 0 ∧
    (∀ η : G → ZMod 2,
      (∀ g h, ι (η (g * h)) * s (g * h) = (ι (η g) * s g) * (ι (η h) * s h)) ↔
      (∀ g h, η g + η h + η (g * h) = w g h)) := by
  constructor
  · have coc (a b c : G) : w a b + w (a*b) c = w b c + w a (b*c) := by
      apply hi
      apply mul_right_cancel (b := s (a*b*c))
      rw [hm, hm, mul_assoc, ← hs, ← mul_assoc, ← hs, mul_assoc, hs b c,
        ← mul_assoc, ← hc, mul_assoc, hs a (b*c), ← mul_assoc, mul_assoc a b c]
    funext σ
    have e := coc ((σ 0)⁻¹ * σ 1) ((σ 1)⁻¹ * σ 2) ((σ 2)⁻¹ * σ 3)
    simp only [mul_assoc, mul_inv_cancel_left] at e
    unfold coboundary
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two]
    have h : ∀ a b c d : ZMod 2, d + b = a + c → a + (b + (c + d)) = 0 := by decide
    exact h _ _ _ _ e
  · intro η
    apply forall_congr'
    intro g
    apply forall_congr'
    intro h
    rw [mul_assoc (ι (η g)), ← mul_assoc (s g), ← hc, mul_assoc (ι (η h)),
      hs, ← mul_assoc (ι (η h)), ← mul_assoc, ← hm, ← hm, mul_left_inj, hi.eq_iff]
    exact (by decide : ∀ a b c d : ZMod 2, (c = a + (b + d)) ↔ a + b + c = d) _ _ _ _

lemma diff (c b : (Fin (n+1) → X) → ZMod 2) :
    coboundary (c - b) = coboundary c - coboundary b := by
  funext σ
  simp only [coboundary, Pi.sub_apply, Finset.sum_sub_distrib]

lemma natural {P : Type} (π : P → X) (c : (Fin (n+1) → X) → ZMod 2) :
    coboundary (pullback π c) = pullback π (coboundary c) := by rfl

end OMA.Aux_mo_160772

open OMA.S_mo_160772 OMA.Aux_mo_160772

theorem OMA.solution : type_of% @OMA.S_mo_160772.main := by
  refine ⟨fun _ _ c => square c, fun _ _ _ π c => natural π c,
    fun _ _ x w => trivialize x w, extension, ?_, ?_, ?_, ?_⟩
  · intro P X n π w F η hF hη
    refine ⟨?_, ?_, ?_⟩
    · rw [diff, natural, hη, hF, sub_self]
    · rintro hn σ ⟨x, hx⟩
      have e : (pullback π η - F) σ = F σ := by
        change η (π ∘ σ) - F σ = F σ
        rw [show π ∘ σ = fun _ => x from funext hx, hn]
        exact (by decide : ∀ a : ZMod 2, 0 - a = a) _
      exact ⟨e, congrArg signOf e⟩
    · intro η₂ h₂
      rw [diff, hη, h₂, sub_self, sub_sub_sub_cancel_right]
      exact ⟨rfl, rfl⟩
  · intro P X k π w F η β _ hη
    constructor
    · have h : coboundary (coboundary β) = 0 := square β
      have e : coboundary (η + coboundary β) =
          coboundary η + coboundary (coboundary β) := by
        funext σ
        simp only [coboundary, Pi.add_apply, Finset.sum_add_distrib]
      rw [e, h, add_zero, hη]
    · rw [natural, sub_add_eq_add_sub]
      rfl
  · decide
  · decide
