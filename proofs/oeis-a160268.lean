import OMAStatements.S_oeis_a160268
import Mathlib

/-!
Counterexample k = 149. Modulo the primes 149 and 16651 the residue 2 is a primitive root, so
there is exactly one coset; modulo 7 there are two cosets (x -> x^3 separates 1 and 3).
Since 3*149 + 1 = 2^6 * 7, the number 149 is in the sequence (1 < 2); since
3*149^2 + 1 = 2^2 * 16651, the number 149^2 is not (the right-hand side is at most 1, the
left-hand side at least 1).
-/

namespace A160268
open OMA.S_oeis_a160268

private lemma two_pow_iff (N e : ℕ) : (2 : ZMod N) ^ e = 1 ↔ 2 ^ e % N = 1 % N := by
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rfl

/-- If `2m + 1` is a prime with primitive root 2, there is at most one coset. -/
private lemma le_one (m : ℕ) (hm : 1 ≤ m) (hp : Nat.Prime (2 * m + 1))
    (hord : orderOf (2 : ZMod (2 * m + 1)) = 2 * m) : A006694 m ≤ 1 := by
  have : Fact (Nat.Prime (2 * m + 1)) := ⟨hp⟩
  have h2 : (2 : ZMod (2 * m + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * m + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  let g : (ZMod (2 * m + 1))ˣ := Units.mk0 2 h2
  have hg : orderOf g = Nat.card (ZMod (2 * m + 1))ˣ := by
    rw [← orderOf_units, Units.val_mk0, hord, Nat.card_eq_fintype_card, ZMod.card_units]
    omega
  have htop : Subgroup.zpowers g = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hg])
  unfold A006694
  rw [Finite.card_le_one_iff_subsingleton]
  refine ⟨fun q1 q2 => ?_⟩
  induction q1 using Quot.ind with
  | _ x =>
    induction q2 using Quot.ind with
    | _ y =>
      apply Quot.sound
      let u : (ZMod (2 * m + 1))ˣ := Units.mk0 (y.1 / x.1) (div_ne_zero y.2 x.2)
      have hu : u ∈ Subgroup.zpowers g := htop ▸ Subgroup.mem_top u
      obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hu)
      refine ⟨k, ?_⟩
      have hv := congrArg Units.val hk
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0] at hv
      rw [hv, div_mul_cancel₀ _ x.2]

/-- For `m ≥ 1` there is at least one coset. -/
private lemma one_le (m : ℕ) (hm : 1 ≤ m) : 1 ≤ A006694 m := by
  unfold A006694
  have : Fact (1 < 2 * m + 1) := ⟨by omega⟩
  have : Nonempty (Quot (fun x y : {x : ZMod (2 * m + 1) // x ≠ 0} =>
      SameCoset (2 * m + 1) x.1 y.1)) := ⟨Quot.mk _ ⟨1, one_ne_zero⟩⟩
  exact Nat.card_pos

/-- Modulo 7 the residues 1 and 3 lie in different cosets. -/
private lemma two_le : 2 ≤ A006694 3 := by
  unfold A006694
  rw [Nat.succ_le_iff, Finite.one_lt_card_iff_nontrivial]
  have h8 : (2 : ZMod (2 * 3 + 1)) ^ 3 = 1 := by decide
  let f : Quot (fun x y : {x : ZMod (2 * 3 + 1) // x ≠ 0} => SameCoset (2 * 3 + 1) x.1 y.1) →
      ZMod (2 * 3 + 1) :=
    Quot.lift (fun x => x.1 ^ 3) (by
      rintro x y ⟨k, hk⟩
      show x.1 ^ 3 = y.1 ^ 3
      rw [hk, mul_pow, ← pow_mul, mul_comm k 3, pow_mul, h8, one_pow, one_mul])
  refine ⟨⟨Quot.mk _ ⟨1, by decide⟩, Quot.mk _ ⟨3, by decide⟩, fun h => ?_⟩⟩
  have hf := congrArg f h
  revert hf
  show ¬ ((1 : ZMod (2 * 3 + 1)) ^ 3 = (3 : ZMod (2 * 3 + 1)) ^ 3)
  decide

private lemma oddpart_eval (e m : ℕ) (hm : ¬ 2 ∣ m) : A000265 (2 ^ e * m) = m := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  unfold A000265
  have h : (2 ^ e * m).factorization 2 = e := by
    rw [Nat.factorization_mul (by positivity) hm0, Nat.prime_two.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd hm]
  rw [h, Nat.mul_div_cancel_left _ (by positivity)]

private lemma order149 : orderOf (2 : ZMod (2 * 74 + 1)) = 2 * 74 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
  · rw [two_pow_iff]; decide +kernel
  · intro p hp hdvd
    have h1 : p ∣ 2 ^ 2 * 37 := by
      have e : 2 * 74 = 2 ^ 2 * 37 := by norm_num
      rw [← e]; exact hdvd
    rw [Ne, two_pow_iff]
    rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
      subst this
      decide +kernel
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 37)).mp h
      subst this
      decide +kernel

private lemma order16651 : orderOf (2 : ZMod (2 * 8325 + 1)) = 2 * 8325 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
  · rw [two_pow_iff]; decide +kernel
  · intro p hp hdvd
    have h1 : p ∣ 2 * 3 ^ 2 * 5 ^ 2 * 37 := by
      have e : 2 * 8325 = 2 * 3 ^ 2 * 5 ^ 2 * 37 := by norm_num
      rw [← e]; exact hdvd
    rw [Ne, two_pow_iff]
    rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
        · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
          subst this
          decide +kernel
        · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h)
          subst this
          decide +kernel
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp.dvd_of_dvd_pow h)
        subst this
        decide +kernel
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 37)).mp h
      subst this
      decide +kernel

private theorem counter : ¬ (∀ k : ℕ, InSeq k → InSeq (k ^ 2)) := by
  intro h
  have hin : InSeq 149 := by
    refine ⟨by decide, ?_⟩
    have e1 : (149 - 1) / 2 = 74 := by norm_num
    have e2 : A000265 (3 * 149 + 1) = 7 := oddpart_eval 6 7 (by decide)
    have e3 : (7 - 1) / 2 = 3 := by norm_num
    rw [e1, e2, e3]
    have := le_one 74 (by norm_num) (by norm_num) order149
    have := two_le
    omega
  obtain ⟨-, hlt⟩ := h 149 hin
  have e1 : (149 ^ 2 - 1) / 2 = 11100 := by norm_num
  have e2 : A000265 (3 * 149 ^ 2 + 1) = 16651 := oddpart_eval 2 16651 (by decide)
  have e3 : (16651 - 1) / 2 = 8325 := by norm_num
  rw [e1, e2, e3] at hlt
  have := le_one 8325 (by norm_num) (by norm_num) order16651
  have := one_le 11100 (by norm_num)
  omega

end A160268

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a160268.main) := A160268.counter
