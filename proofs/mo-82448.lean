import OMAStatements.S_mo_82448
import Mathlib

namespace OMA.B82448

open OMA.S_mo_82448 MvPolynomial

theorem eval_negb (h : MvPolynomial (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    eval v (bind₁ (fun i => -X i) h) = eval (fun i => -v i) h := by
  show eval₂Hom (RingHom.id ℂ) v _ = eval₂Hom (RingHom.id ℂ) _ h
  rw [eval₂Hom_bind₁]
  have e : (fun i => eval₂Hom (RingHom.id ℂ) v (-X i)) = fun i => -v i := by
    funext i
    simp
  rw [e]

theorem negb_ne (h : MvPolynomial (Fin 2) ℂ) (hh : h ≠ 0) :
    bind₁ (fun i => (-X i : MvPolynomial (Fin 2) ℂ)) h ≠ 0 := by
  intro h0
  apply hh
  apply MvPolynomial.funext
  intro w
  have := eval_negb h (fun i => -w i)
  rw [h0] at this
  simp only [map_zero, neg_neg] at this
  rw [← this]
  simp

theorem φ_neg (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) : φ (-s) (-t) = φ s t := by
  simp only [φ, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · field_simp

end OMA.B82448

open OMA.S_mo_82448 OMA.B82448 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_82448.main := by
  refine ⟨?_, ?_⟩
  · intro s t hs ht
    simp only [f, φ]
    field_simp
    ring
  · rintro h hh ⟨g, hg⟩
    set H : MvPolynomial (Fin 2) ℂ := h * bind₁ (fun i => -X i) h * (X 0 * X 1) with hH
    have hHne : H ≠ 0 :=
      mul_ne_zero (mul_ne_zero hh (negb_ne h hh)) (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
    have hex : ∃ v : Fin 2 → ℂ, eval v H ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hHne
      apply MvPolynomial.funext
      intro v
      rw [hc v]
      simp
    obtain ⟨v, hv⟩ := hex
    simp only [hH, map_mul, eval_X, eval_negb] at hv
    have h1 : eval v h ≠ 0 := fun e => hv (by rw [e]; ring)
    have h2 : eval (fun i => -v i) h ≠ 0 := fun e => hv (by rw [e]; ring)
    have h3 : v 0 ≠ 0 := fun e => hv (by rw [e]; ring)
    have h4 : v 1 ≠ 0 := fun e => hv (by rw [e]; ring)
    have ev1 : ![v 0, v 1] = v := by
      ext i
      fin_cases i <;> rfl
    have ev2 : ![-v 0, -v 1] = fun i => -v i := by
      ext i
      fin_cases i <;> rfl
    have a1 := hg (v 0) (v 1) h3 h4 (by rw [ev1]; exact h1)
    have a2 := hg (-v 0) (-v 1) (neg_ne_zero.mpr h3) (neg_ne_zero.mpr h4) (by rw [ev2]; exact h2)
    rw [φ_neg _ _ h3 h4, a1] at a2
    have := congrArg Prod.fst a2
    simp only at this
    exact h3 (by linear_combination this / 2)
