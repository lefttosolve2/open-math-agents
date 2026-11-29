import OMAStatements.S_mo_244317
import Mathlib

theorem OMA.mo244317_prime (p y : ℕ) (hp : p.Prime) (h8 : p % 8 = 1)
    (hr : ∀ r : ℕ, r.Prime → r ≠ 2 → r < y → p % r = 1) (q : ℕ) (hq : q.Prime) (hqy : q < y) :
    IsSquare ((q : ℕ) : ZMod p) := by
  have hfp : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by intro h; rw [h] at h8; norm_num at h8
  by_cases hq2 : q = 2
  · rw [hq2, Nat.cast_ofNat]
    exact (ZMod.exists_sq_eq_two_iff hp2).2 (Or.inl h8)
  · have hfq : Fact q.Prime := ⟨hq⟩
    have hpq := hr q hq hq2 hqy
    have hp4 : p % 4 = 1 := by omega
    have hne : ((q : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast]
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff q p).1 h0
      have := (Nat.prime_dvd_prime_iff_eq hp hq).1 hdvd
      rw [this, Nat.mod_self] at hpq
      exact absurd hpq (by norm_num)
    have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := q) hp4 hq2
    have hmod : legendreSym q (p : ℤ) = 1 := by
      rw [legendreSym.mod q (p : ℤ)]
      have : (p : ℤ) % (q : ℤ) = 1 := by exact_mod_cast hpq
      rw [this, legendreSym.at_one]
    have h1 : legendreSym p (q : ℤ) = 1 := by rw [← hrec, hmod]
    have := (legendreSym.eq_one_iff p hne).1 h1
    rwa [Int.cast_natCast] at this

theorem OMA.solution : type_of% @OMA.S_mo_244317.main := by
  intro p y hp h8 hr a
  induction a using induction_on_primes with
  | zero => intro _; exact ⟨0, by simp⟩
  | one => intro _; exact ⟨1, by simp⟩
  | prime_mul q a hq ih =>
    intro hlt
    rcases Nat.eq_zero_or_pos a with ha | ha
    · rw [ha, mul_zero]; exact ⟨0, by simp⟩
    · have hq1 : q ≤ q * a := Nat.le_mul_of_pos_right q ha
      have ha1 : a ≤ q * a := Nat.le_mul_of_pos_left a hq.pos
      rw [Nat.cast_mul]
      exact (OMA.mo244317_prime p y hp h8 hr q hq (by omega)).mul (ih (by omega))
