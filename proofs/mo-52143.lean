import OMAStatements.S_mo_52143
import Mathlib

open OMA.S_mo_52143

theorem OMA.solution : type_of% @OMA.S_mo_52143.main := by
  intro d₁ d₂ c h1 h2
  dsimp only
  have hd : d₁+d₂ ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    constructor
    · convert (((hasDerivAt_id x).pow 2).add_const (y^2-1) |>.const_mul c |>.div_const (2*(d₁+d₂))) using 1 <;> (try rfl) <;> (try { funext t }) <;> (simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]) <;> (try field_simp) <;> (try ring) <;> ext t <;> ring
    · convert (((hasDerivAt_id y).pow 2).const_add (x^2-1) |>.const_mul c |>.div_const (2*(d₁+d₂))) using 1 <;> (try rfl) <;> (try { funext t }) <;> (simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]) <;> (try field_simp) <;> (try ring) <;> ext t <;> ring
  · intro x y
    have h : d₁ * (c/(d₁+d₂)) + d₂ * (c/(d₁+d₂)) = c := by field_simp
    refine ⟨h, ?_, ?_⟩
    · convert ((hasDerivAt_id x).const_mul c).div_const (d₁+d₂) using 1 <;> (try rfl) <;> simp
    · convert ((hasDerivAt_id y).const_mul c).div_const (d₁+d₂) using 1 <;> (try rfl) <;> simp
  · intro x y hxy
    rw [hxy]
    simp