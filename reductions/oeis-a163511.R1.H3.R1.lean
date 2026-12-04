import OMAReductions.R_oeis_a163511_R1

/-!
A fifth-power counterexample can be taken to have an odd root. Its residue modulo 31
must lie in one of five classes. There is another exclusion independent of those classes:
if a root is 2^r * a + b with a ≡ 1 mod 8, b odd, b^5 < 2^r, and r ≥ 3,
the second binomial block has low bits 101. These bits cannot occur in the binary walk.

The modulo-31 restriction also appears in the public A163511 research notes.
-/

namespace OMA.R_oeis_a163511_R1_H3_R1

open Relation

private theorem stripZeroBlock {m : ℕ}
    (h : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 (32 * m)) :
    ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 m := by
  generalize heq : 32 * m = v at h
  cases h with
  | refl => omega
  | @tail u v walk edge =>
    rcases edge with e | e
    · omega
    · have he : u = m := by omega
      exact he ▸ walk

private theorem walkMod31 {m : ℕ}
    (h : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 m) :
    m % 31 ∈ [16, 2, 5, 11, 23] := by
  induction h with
  | refl => decide
  | tail _ edge ih =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ih ⊢
    rcases edge with e | e <;> rw [e]
    · rcases ih with ih | ih | ih | ih | ih <;> omega
    · omega

private theorem rootMod31 (n : ℕ) (h : n ^ 5 % 31 ∈ [16, 2, 5, 11, 23]) :
    n % 31 ∈ [7, 14, 19, 25, 28] := by
  have certificate : ∀ r : Fin 31,
      (r : ℕ) ^ 5 % 31 ∈ [16, 2, 5, 11, 23] → (r : ℕ) ∈ [7, 14, 19, 25, 28] := by decide
  let r : Fin 31 := ⟨n % 31, Nat.mod_lt _ (by decide)⟩
  apply certificate r
  change (n % 31) ^ 5 % 31 ∈ _
  rw [← Nat.pow_mod]
  exact h

/-- Neither the trailing pair 10 nor a block 101 can occur in an index of the walk. -/
private theorem walkAvoids101 {m : ℕ}
    (h : ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 m) :
    m % 4 ≠ 2 ∧ ∀ i : ℕ, (m / 2 ^ i) % 8 ≠ 5 := by
  induction h with
  | refl =>
    refine ⟨by decide, fun i => ?_⟩
    by_cases hi : i < 5
    · interval_cases i <;> decide
    · have hpow : 16 < (2 : ℕ) ^ i := by
        calc
          16 < (2 : ℕ) ^ 5 := by decide
          _ ≤ 2 ^ i := pow_le_pow_right₀ (by decide) (by omega)
      simp [Nat.div_eq_of_lt hpow]
  | @tail u v _ edge ih =>
    rcases edge with rfl | rfl
    · refine ⟨by omega, fun i => ?_⟩
      cases i with
      | zero =>
        simp only [pow_zero, Nat.div_one]
        omega
      | succ i =>
        have hdiv : (2 * u + 1) / 2 = u := by omega
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
        exact ih.2 i
    · refine ⟨by omega, fun i => ?_⟩
      by_cases hi : 5 ≤ i
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
        have hdiv : (32 * u) / 32 = u := by omega
        rw [pow_add, show (2 : ℕ) ^ 5 = 32 by decide, ← Nat.div_div_eq_div_mul, hdiv]
        exact ih.2 j
      · have hpow : (2 : ℕ) ^ (5 - i) * 2 ^ i = 32 := by
          rw [← pow_add, show 5 - i + i = 5 by omega]
          decide
        have hdiv : (32 * u) / 2 ^ i = 2 ^ (5 - i) * u := by
          rw [← hpow]
          rw [show (2 : ℕ) ^ (5 - i) * 2 ^ i * u = 2 ^ i * (2 ^ (5 - i) * u) by ac_rfl,
            Nat.mul_div_cancel_left _ (by positivity)]
        have hf : (2 : ℕ) ^ (5 - i) = 2 * 2 ^ (4 - i) := by
          rw [show 5 - i = 4 - i + 1 by omega, pow_succ']
        rw [hdiv, hf, Nat.mul_assoc]
        omega

/-- A small odd offset from a dyadic multiple forces a block 101 when its multiplier is 1 mod 8. -/
private theorem nearDyadicObstruction (r a b : ℕ) (hr : 3 ≤ r) (ha : a % 8 = 1) (hodd : Odd b)
    (hb : b ^ 5 < 2 ^ r) :
    ¬ ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 ((2 ^ r * a + b) ^ 5) := by
  intro walk
  let t : ℕ := 2 ^ r
  let c : ℕ := 10 * a ^ 2 * b ^ 3 + t * (10 * a ^ 3 * b ^ 2 + t * (5 * a ^ 4 * b + t * a ^ 5))
  have hexpand : (2 ^ r * a + b) ^ 5 = b ^ 5 + (5 * a * b ^ 4 + t * c) * t := by
    dsimp [t, c]
    ring
  have ht : 0 < t := by dsimp [t]; positivity
  have h8 : 8 ∣ t := by
    refine ⟨2 ^ (r - 3), ?_⟩
    change (2 : ℕ) ^ r = _
    conv_lhs => rw [show r = 3 + (r - 3) by omega, pow_add]
    rfl
  have hpar := Nat.odd_iff.mp hodd
  have hs : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
  have hb4 : b ^ 4 % 8 = 1 := by
    rw [Nat.pow_mod]
    rcases hs with hs | hs | hs | hs <;> rw [hs]
  have hfive : 5 * a * b ^ 4 ≡ 5 [MOD 8] := by
    have hbase : a ≡ 1 [MOD 8] := ha
    have hfour : b ^ 4 ≡ 1 [MOD 8] := hb4
    simpa using (hbase.mul_left 5).mul hfour
  have hzero : t * c ≡ 0 [MOD 8] := (h8.mul_right c).modEq_zero_nat
  apply (walkAvoids101 walk).2 r
  rw [hexpand]
  change ((b ^ 5 + (5 * a * b ^ 4 + t * c) * t) / t) % 8 = 5
  rw [Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hb, zero_add]
  simpa only [add_zero, Nat.ModEq] using hfive.add hzero

/-- The surviving root classes 7 and 14 modulo 31. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → n % 31 ∈ [7, 14] →
    (∀ r a b : ℕ, 3 ≤ r → a % 8 = 1 → Odd b → b ^ 5 < 2 ^ r → n ≠ 2 ^ r * a + b) →
    ¬ ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 (n ^ 5)

/-- The other three surviving root classes modulo 31. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → n % 31 ∈ [19, 25, 28] →
    (∀ r a b : ℕ, 3 ≤ r → a % 8 = 1 → Odd b → b ^ 5 < 2 ^ r → n ≠ 2 ^ r * a + b) →
    ¬ ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 (n ^ 5)

theorem main : H1 → H2 → OMA.R_oeis_a163511_R1.H3 := by
  intro first second
  unfold OMA.R_oeis_a163511_R1.H3
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn walk
    by_cases ho : Odd n
    · have hnotNear : ∀ r a b : ℕ, 3 ≤ r → a % 8 = 1 → Odd b → b ^ 5 < 2 ^ r →
          n ≠ 2 ^ r * a + b := by
        intro r a b hr ha hbOdd hb he
        exact nearDyadicObstruction r a b hr ha hbOdd hb (he ▸ walk)
      have hm := rootMod31 n (walkMod31 walk)
      have hsplit : n % 31 ∈ [7, 14] ∨ n % 31 ∈ [19, 25, 28] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        tauto
      rcases hsplit with hc | hc
      · exact first n ho hc hnotNear walk
      · exact second n ho hc hnotNear walk
    · have he : n = 2 * (n / 2) := by
        have hpar : n % 2 ≠ 1 := fun he => ho (Nat.odd_iff.mpr he)
        omega
      have hshape : 32 * (n / 2) ^ 5 = n ^ 5 := by
        conv_rhs => rw [he, mul_pow]
        rfl
      have hwalk := stripZeroBlock (m := (n / 2) ^ 5) (hshape.symm ▸ walk)
      exact ih (n / 2) (by omega) (by omega) hwalk

end OMA.R_oeis_a163511_R1_H3_R1
