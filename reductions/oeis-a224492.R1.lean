import OMAStatements.S_oeis_a224492

-- Reduction oeis-a224492.R1 of A224492.
-- Credit: @para1lel

namespace OMA.R_oeis_a224492_R1

open Polynomial
open OMA.S_oeis_a224492 (step)

/-- A four-polynomial form of Schinzel's hypothesis for polynomials growing at least linearly. -/
def H1 : Prop := ∀ F : Fin 4 → ℤ[X],
  (∀ i, Irreducible (F i)) →
  (∀ i (k : ℕ), 0 < k → (k : ℤ) < (F i).eval (k : ℤ)) →
  (∀ l : ℕ, l.Prime → ∃ x : ℤ, ∀ i, ¬ (l : ℤ) ∣ (F i).eval x) →
  ∃ k : ℕ, 0 < k ∧ ∀ i, ((F i).eval (k : ℤ)).natAbs.Prime

/-- Irreducibility of the three nonlinear polynomials in the four-term chain. -/
def H2 : Prop := ∀ p : ℕ, p.Prime →
  let f : ℤ[X] → ℤ[X] := fun P => C 2 * X * P ^ 2 - 1
  ∀ i : Fin 4, 0 < i.val → Irreducible (f^[i.val + 1] (C (p : ℤ)))

private theorem step_gt (k x : ℕ) (hk : 0 < k) (hx : 2 ≤ x) : k < step k x := by
  have hsq : 4 ≤ x ^ 2 := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
  have hmul : 8 * k ≤ 2 * k * x ^ 2 := calc
    8 * k = (2 * k) * 4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hsq
  unfold step
  omega

private theorem iterate_ge_two (p k j : ℕ) (hp : 2 ≤ p) (hk : 0 < k) :
    2 ≤ (step k)^[j] p := by
  induction j with
  | zero => simpa using hp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hs := step_gt k ((step k)^[j] p) hk ih
    omega

private theorem cast_step (k x : ℕ) (hk : 0 < k) (hx : 2 ≤ x) :
    (step k x : ℤ) = 2 * (k : ℤ) * (x : ℤ) ^ 2 - 1 := by
  have hx0 : 0 < x := by omega
  have hpos : 0 < 2 * k * x ^ 2 := by positivity
  simp only [step, Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- Positive natural inputs give exactly the iterates of the canonical chain. -/
theorem eval_chain (p k j : ℕ) (hp : 2 ≤ p) (hk : 0 < k) :
    (((fun P : ℤ[X] => C 2 * X * P ^ 2 - 1)^[j]) (C (p : ℤ))).eval (k : ℤ) =
      (((step k)^[j] p : ℕ) : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, ih]
    rw [cast_step k _ hk (iterate_ge_two p k j hp hk)]

/-- The zero parameter avoids every prime divisor simultaneously. -/
theorem eval_chain_zero (p j : ℕ) :
    (((fun P : ℤ[X] => C 2 * X * P ^ 2 - 1)^[j + 1]) (C (p : ℤ))).eval 0 = -1 := by
  rw [Function.iterate_succ_apply']
  simp

private theorem first_irreducible (p : ℕ) (hp : 2 ≤ p) :
    Irreducible (C 2 * X * (C (p : ℤ)) ^ 2 - 1) := by
  change Irreducible (C 2 * X * (C (p : ℤ)) ^ 2 - C 1)
  rw [← C_pow, mul_right_comm, ← C_mul, sub_eq_add_neg, ← C_neg]
  have hp' : 0 < (p : ℤ) := by exact_mod_cast (show 0 < p by omega)
  apply irreducible_C_mul_X_add_C (by positivity : 2 * (p : ℤ) ^ 2 ≠ 0)
  intro d _ hd
  exact isUnit_of_dvd_unit hd (by simp)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224492.main := by
  intro h₁ h₂ n _
  let p := Nat.nth Nat.Prime (n - 1)
  have hp : p.Prime := Nat.prime_nth_prime _
  let f : ℤ[X] → ℤ[X] := fun P => C 2 * X * P ^ 2 - 1
  let F : Fin 4 → ℤ[X] := fun i => f^[i.val + 1] (C (p : ℤ))
  have hIrred (i : Fin 4) : Irreducible (F i) := by
    by_cases hi : i.val = 0
    · change Irreducible (f^[i.val + 1] (C (p : ℤ)))
      rw [hi, zero_add, Function.iterate_one]
      exact first_irreducible p hp.two_le
    · exact h₂ p hp i (Nat.pos_of_ne_zero hi)
  have hGrowth (i : Fin 4) (k : ℕ) (hk : 0 < k) : (k : ℤ) < (F i).eval (k : ℤ) := by
    change (k : ℤ) < (f^[i.val + 1] (C (p : ℤ))).eval (k : ℤ)
    rw [eval_chain p k _ hp.two_le hk, Function.iterate_succ_apply']
    exact_mod_cast (step_gt k ((step k)^[i.val] p) hk (iterate_ge_two p k i.val hp.two_le hk))
  have hLocal (l : ℕ) (hl : l.Prime) : ∃ x : ℤ, ∀ i, ¬ (l : ℤ) ∣ (F i).eval x := by
    refine ⟨0, fun i => ?_⟩
    change ¬ (l : ℤ) ∣ (f^[i.val + 1] (C (p : ℤ))).eval 0
    rw [eval_chain_zero p i.val]
    have hl' : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    simpa using hl'.not_dvd_one
  obtain ⟨k, hk, hprimes⟩ := h₁ F hIrred hGrowth hLocal
  have hf (i : Fin 4) : ((step k)^[i.val + 1] p).Prime := by
    have hi := hprimes i
    change ((f^[i.val + 1] (C (p : ℤ))).eval (k : ℤ)).natAbs.Prime at hi
    rw [eval_chain p k _ hp.two_le hk] at hi
    simpa using hi
  exact ⟨k, hk, hf 0, hf 1, hf 2, hf 3⟩

end OMA.R_oeis_a224492_R1
