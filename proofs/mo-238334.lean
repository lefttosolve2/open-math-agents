import OMAStatements.S_mo_238334
import Mathlib

-- Problem: mo-238334
-- Upstream: https://mathoverflow.net/questions/238334
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_238334

open OMA.S_mo_238334 Polynomial

lemma kill (p : ℕ) (s : Polynomial ℤ) (hs : s.coeff 0 = 0) :
    zpRel p (C (p : ℤ) * s) 0 := by
  constructor
  · simp [hs]
  · intro n _
    simp

lemma survives (p : ℕ) (hp : 2 ≤ p) (k : ℕ) : ¬ zpRel p (X ^ k) 0 := by
  intro h
  cases k with
  | zero => simpa using h.1
  | succ n =>
    have hd := h.2 (n + 1) (by omega)
    simp only [coeff_X_pow, coeff_zero, sub_zero] at hd
    have hn : p ∣ 1 := by exact_mod_cast hd
    have := Nat.le_of_dvd Nat.one_pos hn
    omega

end OMA.Aux_mo_238334

open OMA.Aux_mo_238334 in
theorem OMA.solution : type_of% @OMA.S_mo_238334.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R A B C D _ _ _ _ _ _ _ _ _ S j f g e₁ e₂ z₁ z₂
    refine ⟨?_, ?_, ?_⟩
    · rintro a b ⟨t, ht⟩
      exact ⟨t, by simpa [OMA.S_mo_238334.locMap] using congrArg f ht⟩
    · rintro a b ⟨t, ht⟩
      obtain ⟨u, hu⟩ := (e₁ ((t : R) • ((b.2 : R) • a.1 - (a.2 : R) • b.1))).mp
        (by simpa [OMA.S_mo_238334.locMap] using ht)
      obtain ⟨s, hs⟩ := z₁ u
      refine ⟨s * t, ?_⟩
      rw [Submonoid.coe_mul, mul_smul, ← hu, ← map_smul, hs, map_zero]
    · rintro ⟨y, d⟩
      obtain ⟨s, hs⟩ := z₂ (g y)
      obtain ⟨x, hx⟩ := (e₂ ((s : R) • y)).mp (by rwa [map_smul])
      exact ⟨(x, d * s), 1, by simp [OMA.S_mo_238334.locMap, hx, mul_smul]⟩
  · intro p hp
    refine ⟨?_, by simpa using survives p hp 1, kill p _ (by simp)⟩
    intro h
    have hz := h.1
    simp at hz
    omega
  · intro p hp
    exact ⟨kill p, survives p hp⟩
  · rintro R _ p q a b hab x y hx hy S ⟨r, hr⟩ ⟨s, hs⟩
    have h : (a : R) * p + (b : R) * q = 1 := by
      simpa using congrArg (fun z : ℤ => (z : R)) hab
    have hxy : x * y = 0 := by
      calc
        x * y = ((a : R) * p + (b : R) * q) * (x * y) := by rw [h, one_mul]
        _ = a * (p * x) * y + b * (q * y) * x := by ring
        _ = 0 := by rw [hx, hy]; ring
    have hz := S.mul_mem hr hs
    rw [mul_mul_mul_comm, hxy, mul_zero] at hz
    exact ⟨hz, fun {_} _ _ m => ⟨⟨0, hz⟩, zero_smul R m⟩⟩
  · rintro R _ p u hu x hx S ⟨r, hr⟩
    have h : x = 0 := by rw [← one_mul x, ← hu, mul_assoc, hx, mul_zero]
    rw [h, mul_zero] at hr
    exact ⟨h, hr, fun {_} _ _ m => ⟨⟨0, hr⟩, zero_smul R m⟩⟩
