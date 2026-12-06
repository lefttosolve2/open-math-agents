import OMAStatements.S_mo_489829
import Mathlib

theorem OMA.chain_eq {A : Type*} (r : A → A → ℝ) (p : A → ℝ) (hp : ∀ a, 0 < p a)
    (hr : ∀ a b, r a b = p b / p a) :
    ∀ (xs : List A) (a b : A), OMA.S_mo_489829.chain r a xs b = p b / p a := by
  intro xs
  induction xs with
  | nil => intro a b; simp [OMA.S_mo_489829.chain, hr]
  | cons x xs ih =>
    intro a b
    simp only [OMA.S_mo_489829.chain, ih, hr]
    have h1 := (hp x).ne'
    have h2 := (hp a).ne'
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_489829.main := by
  intro A _ r hpos hinv
  constructor
  · intro h
    obtain ⟨a0⟩ := ‹Nonempty A›
    refine ⟨fun a => r a0 a, fun a => hpos a0 a, ?_⟩
    intro a b
    have h1 := h a0 [a, b]
    have h2 := h a0 [b, a]
    simp only [OMA.S_mo_489829.chain] at h1 h2
    have x0 := hpos a0 a
    have y0 := hpos a b
    have z0 := hpos a0 b
    have e1 : r b a0 = 1 / r a0 b := by
      have := hinv a0 b; field_simp; linarith
    have e2 : r b a = 1 / r a b := by
      have := hinv a b; field_simp; linarith
    have e3 : r a a0 = 1 / r a0 a := by
      have := hinv a0 a; field_simp; linarith
    rw [e1] at h1
    rw [e2, e3] at h2
    have i1 : r a0 a * r a b ≤ r a0 b := by
      have : r a0 a * (r a b * (1 / r a0 b)) = r a0 a * r a b / r a0 b := by ring
      rw [this, div_le_one z0] at h1; exact h1
    have i2 : r a0 b ≤ r a0 a * r a b := by
      have : r a0 b * (1 / r a b * (1 / r a0 a)) = r a0 b / (r a0 a * r a b) := by
        field_simp
      rw [this, div_le_one (mul_pos x0 y0)] at h2; exact h2
    rw [eq_div_iff x0.ne']
    linarith
  · rintro ⟨p, hp, hr⟩ a xs
    rw [OMA.chain_eq r p hp hr xs a a, div_self (hp a).ne']
