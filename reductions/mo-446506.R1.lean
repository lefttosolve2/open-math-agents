import OMAStatements.S_mo_446506

/-!
# A common pronic summand in the two parity cases of MathOverflow 446506

Source: https://mathoverflow.net/questions/446506
Credit: @Topgrace

In every representation of 16a+5, exactly one of the square roots is 2 mod 4.
Remove its contribution and divide by 16. The resulting index a is a sum
of j(j+1) and one of two types of residual terms, depending on whether z
is odd or even. This is an equivalence for each a, including a = 0.
The finite layer uses this additive description. The tail uses the two-square
theorem to eliminate all cases admitting any z below 64.
-/

namespace OMA.R_mo_446506_R1

set_option maxHeartbeats 2000000 in
private theorem orient {x y z a : ℕ} (h : 16*a+5 = x^2+y^2+z^4) :
    (x % 4 = 2 ∧ ((z % 2 = 1 ∧ y % 4 = 0) ∨
      (z % 2 = 0 ∧ (y % 8 = 1 ∨ y % 8 = 7)))) ∨
    (y % 4 = 2 ∧ ((z % 2 = 1 ∧ x % 4 = 0) ∨
      (z % 2 = 0 ∧ (x % 8 = 1 ∨ x % 8 = 7)))) := by
  have table : ∀ i j k : Fin 16, (i.val^2+j.val^2+k.val^4)%16 = 5 →
      (i.val % 4 = 2 ∧ ((k.val % 2 = 1 ∧ j.val % 4 = 0) ∨
        (k.val % 2 = 0 ∧ (j.val % 8 = 1 ∨ j.val % 8 = 7)))) ∨
      (j.val % 4 = 2 ∧ ((k.val % 2 = 1 ∧ i.val % 4 = 0) ∨
        (k.val % 2 = 0 ∧ (i.val % 8 = 1 ∨ i.val % 8 = 7)))) := by decide +kernel
  have hm : (x%16)^2+(y%16)^2+(z%16)^4 ≡ 16*a+5 [MOD 16] := by
    rw [h]
    exact ((Nat.mod_modEq _ _ |>.pow 2).add (Nat.mod_modEq _ _ |>.pow 2)).add
      (Nat.mod_modEq _ _ |>.pow 4)
  have r := table ⟨x%16, by omega⟩ ⟨y%16, by omega⟩ ⟨z%16, by omega⟩
    (hm.trans (show 16*a+5 ≡ 5 [MOD 16] by unfold Nat.ModEq; omega))
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 16),
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16),
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)] using r

private theorem fourth (t : ℕ) : (2*t+1)^4 = 16*((t*(t+1)/2)*(4*(t*(t+1)/2)+1))+1 := by
  have he : 2 * ((t*(t+1)) / 2) = t*(t+1) := by
    have ht : t%2 = 0 ∨ (t+1)%2 = 0 := by omega
    have hz : t*(t+1)%2 = 0 := by
      rw [Nat.mul_mod]
      rcases ht with h | h <;> simp [h]
    omega
  have hs : (2*t+1)^2 = 8*((t*(t+1)) / 2)+1 := by
    calc
      _ = 4*(t*(t+1))+1 := by ring
      _ = _ := by omega
  rw [show 4 = 2*2 by rfl, pow_mul, hs]
  ring

private theorem oddCase (j k t : ℕ) :
    (4*j+2)^2+(4*k)^2+(2*t+1)^4 = 16*(j*(j+1)+k^2+((t*(t+1)/2)*(4*(t*(t+1)/2)+1)))+5 := by
  rw [fourth]
  ring

private theorem evenPlus (j k t : ℕ) :
    (4*j+2)^2+(8*k+1)^2+(2*t)^4 = 16*(j*(j+1)+k*(4*k+1)+t^4)+5 := by
  ring

private theorem evenMinus (j k t : ℕ) :
    (4*j+2)^2+(8*k+7)^2+(2*t)^4 = 16*(j*(j+1)+(k+1)*(4*k+3)+t^4)+5 := by
  ring

private theorem extract {a x y z : ℕ} (h : 16*a+5 = x^2+y^2+z^4)
    (s : (x % 4 = 2 ∧ ((z % 2 = 1 ∧ y % 4 = 0) ∨
      (z % 2 = 0 ∧ (y % 8 = 1 ∨ y % 8 = 7))))) :
    ∃ j k t : ℕ, a = j*(j+1) + k^2 + (t*(t+1)/2)*(4*(t*(t+1)/2)+1) ∨
      a = j*(j+1) + k*(4*k+1) + t^4 ∨ a = j*(j+1) + (k+1)*(4*k+3) + t^4 := by
  obtain ⟨hx, (⟨hz, hy⟩ | ⟨hz, hy | hy⟩)⟩ := s
  · refine ⟨x/4, y/4, z/2, Or.inl ?_⟩
    have e := oddCase (x/4) (y/4) (z/2)
    rw [show 4*(x/4)+2=x by omega, show 4*(y/4)=y by omega,
      show 2*(z/2)+1=z by omega, ← h] at e
    omega
  · refine ⟨x/4, y/8, z/2, Or.inr (Or.inl ?_)⟩
    have e := evenPlus (x/4) (y/8) (z/2)
    rw [show 4*(x/4)+2=x by omega, show 8*(y/8)+1=y by omega,
      show 2*(z/2)=z by omega, ← h] at e
    omega
  · refine ⟨x/4, y/8, z/2, Or.inr (Or.inr ?_)⟩
    have e := evenMinus (x/4) (y/8) (z/2)
    rw [show 4*(x/4)+2=x by omega, show 8*(y/8)+7=y by omega,
      show 2*(z/2)=z by omega, ← h] at e
    omega

theorem equivalence (a : ℕ) :
    (∃ x y z : ℕ, 16*a+5 = x^2+y^2+z^4) ↔
    ∃ j k t : ℕ, a = j*(j+1) + k^2 + (t*(t+1)/2)*(4*(t*(t+1)/2)+1) ∨
      a = j*(j+1) + k*(4*k+1) + t^4 ∨ a = j*(j+1) + (k+1)*(4*k+3) + t^4 := by
  constructor
  · rintro ⟨x, y, z, h⟩
    rcases orient h with s | s
    · exact extract h s
    · exact extract (by rw [h, Nat.add_comm (x^2)]) s
  · rintro ⟨j, k, t, rfl | rfl | rfl⟩
    · exact ⟨_, _, _, (oddCase j k t).symm⟩
    · exact ⟨_, _, _, (evenPlus j k t).symm⟩
    · exact ⟨_, _, _, (evenMinus j k t).symm⟩

/-- The first 2^20 indices. Because 16 · 2^20 = 64^4, every representation
in this range necessarily has z < 64. -/
def H1 : Prop := ∀ a : ℕ, a < 1048576 →
    ∃ j k t : ℕ, a = j*(j+1) + k^2 + (t*(t+1)/2)*(4*(t*(t+1)/2)+1) ∨
      a = j*(j+1) + k*(4*k+1) + t^4 ∨ a = j*(j+1) + (k+1)*(4*k+3) + t^4

/-- The residual tail has a prime obstruction for every z below 64.
Only fourth powers beyond that cutoff need to be tested. -/
def H2 : Prop := ∀ a : ℕ, 1048576 ≤ a →
    (∀ z : ℕ, z < 64 → ∃ p ∈ (16*a+5-z^4).primeFactors,
      p % 4 = 3 ∧ ¬ Even (padicValNat p (16*a+5-z^4))) →
    ∃ z : ℕ, 64 ≤ z ∧ z^4 ≤ 16*a+5 ∧
      ∀ p ∈ (16*a+5-z^4).primeFactors, p % 4 = 3 → Even (padicValNat p (16*a+5-z^4))

theorem tail_iff {a : ℕ} (ha : 1048576 ≤ a) :
    (∃ x y z : ℕ, 16*a+5 = x^2+y^2+z^4) ↔
    ((∀ z : ℕ, z < 64 → ∃ p ∈ (16*a+5-z^4).primeFactors,
       p % 4 = 3 ∧ ¬ Even (padicValNat p (16*a+5-z^4))) →
     ∃ z : ℕ, 64 ≤ z ∧ z^4 ≤ 16*a+5 ∧
       ∀ p ∈ (16*a+5-z^4).primeFactors, p % 4 = 3 → Even (padicValNat p (16*a+5-z^4))) := by
  constructor
  · rintro ⟨x, y, z, h⟩ bad
    have good := (Nat.eq_sq_add_sq_iff (n := 16*a+5-z^4)).mp ⟨x, y, by omega⟩
    refine ⟨z, ?_, by omega, good⟩
    by_contra! hz
    obtain ⟨p, hp, hmod, hodd⟩ := bad z hz
    exact hodd (good p hp hmod)
  · intro h
    have make (z : ℕ) (hz : z^4 ≤ 16*a+5)
        (good : ∀ p ∈ (16*a+5-z^4).primeFactors, p % 4 = 3 →
          Even (padicValNat p (16*a+5-z^4))) : ∃ x y z : ℕ, 16*a+5 = x^2+y^2+z^4 := by
      obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.mpr good
      exact ⟨x, y, z, by omega⟩
    by_cases small : ∃ z : ℕ, z < 64 ∧ ∀ p ∈ (16*a+5-z^4).primeFactors,
        p % 4 = 3 → Even (padicValNat p (16*a+5-z^4))
    · obtain ⟨z, hz, good⟩ := small
      have := Nat.pow_le_pow_left (show z ≤ 64 by omega) 4
      exact make z (by omega) good
    · push Not at small
      obtain ⟨z, _, hz, good⟩ := h small
      exact make z hz good

theorem main : H1 → H2 → type_of% @OMA.S_mo_446506.main := by
  intro h₁ h₂ a
  rcases lt_or_ge a 1048576 with ha | ha
  · exact (equivalence a).mpr (h₁ a ha)
  · exact (tail_iff ha).mpr (h₂ a ha)

end OMA.R_mo_446506_R1
