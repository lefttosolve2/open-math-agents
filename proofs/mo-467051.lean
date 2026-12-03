import OMAStatements.S_mo_467051
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorial.Basic

open OMA.S_mo_467051

private theorem constantWitness {n p : ℕ} (hn : 0 < n) :
    ∃ y : Fin n → ℤ, Short y ∧
      ∀ (ζ : ZMod p) (k : (ZMod (2 * n))ˣ), ntt ζ y k = 1 := by
  let first : Fin n := ⟨0, hn⟩
  let y : Fin n → ℤ := fun i => if i = first then 1 else 0
  have hfirst : y first = 1 := by simp [y]
  have hother (i : Fin n) (hi : i ≠ first) : y i = 0 := by simp [y, hi]
  refine ⟨y, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro hy
    have hzero : y first = 0 := congrFun hy first
    rw [hfirst] at hzero
    omega
  · intro i
    by_cases hi : i = first
    · simp [hi, hfirst]
    · simp [hother i hi]
  · have hsum : (∑ i : Fin n, (y i) ^ 2) = 1 := by
      rw [Finset.sum_eq_single first]
      · simp [hfirst]
      · intro i _ hi
        simp [hother i hi]
      · simp
    rw [hsum]
    omega
  · intro ζ k
    unfold ntt
    rw [Finset.sum_eq_single first]
    · simp [hfirst, first]
    · intro i _ hi
      simp [hother i hi]
    · simp

private theorem noShortWitnessAtThree (ζ : ZMod 3) :
    ¬ ∃ y : Fin 1 → ℤ, Short y ∧
      ∀ k : (ZMod (2 * 1))ˣ, HasSmallLift 4 3 (ntt ζ y k) := by
  rintro ⟨y, ⟨hne, hcoord, _⟩, hbound⟩
  have hy0 : y 0 ≠ 0 := by
    intro hz
    apply hne
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [hi] using hz
  have hy1 : y 0 = -1 ∨ y 0 = 1 := by
    have := hcoord 0
    omega
  obtain ⟨z, hz, hzbound⟩ := hbound 1
  have hz0 : z = 0 := by omega
  have hntt : ntt ζ y 1 = (y 0 : ZMod 3) := by
    unfold ntt
    rw [Finset.sum_eq_single (0 : Fin 1)]
    · simp
    · intro i _ hi
      exact (hi (Subsingleton.elim _ _)).elim
    · simp
  rw [hz0, Int.cast_zero, hntt] at hz
  rcases hy1 with h | h
  · rw [h] at hz
    exact (by decide : (0 : ZMod 3) ≠ ((-1 : ℤ) : ZMod 3)) hz
  · rw [h] at hz
    exact (by decide : (0 : ZMod 3) ≠ ((1 : ℤ) : ZMod 3)) hz

private theorem existsAdmissiblePrime (r P : ℕ) :
    ∃ p : ℕ, P < p ∧ 5 ≤ p ∧ p.Prime ∧ p ≡ 1 [MOD 2 * 2 ^ r] ∧
      ∃ ζ : ZMod p, orderOf ζ = 2 * 2 ^ r := by
  -- Modulo a prime factor of this sum, the factorial will have order `2 ^ (r + 1)`.
  let B := max P 4
  let b := B.factorial
  have hb : 0 < b := Nat.factorial_pos _
  have hn : 0 < (2 : ℕ) ^ r := pow_pos (by decide) _
  have hbpow : 0 < b ^ (2 ^ r) := pow_pos hb _
  obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd (n := b ^ (2 ^ r) + 1) (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := b
  have hzero : a ^ (2 ^ r) + 1 = 0 := by
    simpa [a, Nat.cast_add, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have hne : a ≠ 0 := by
    intro ha
    simp [ha, zero_pow hn.ne'] at hzero
  have hgt : B < p := by
    apply Decidable.byContradiction
    intro h
    have hle : p ≤ B := by omega
    exact hne ((ZMod.natCast_eq_zero_iff b p).mpr (Nat.dvd_factorial hp.pos hle))
  have hp4 : 4 < p := (le_max_right P 4).trans_lt hgt
  have hneg : a ^ (2 ^ r) = -1 := eq_neg_of_add_eq_zero_left hzero
  have hneg_ne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have htwo : (2 : ZMod p) = 0 := by
      calc
        (2 : ZMod p) = 1 + 1 := by rw [one_add_one_eq_two]
        _ = -1 + 1 := congrArg (· + 1) h.symm
        _ = 0 := neg_add_cancel 1
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp htwo)
    omega
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have horder : orderOf a = 2 ^ (r + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hneg]
      exact hneg_ne
    · rw [pow_succ, pow_mul, hneg]
      simp
  obtain ⟨u, hu⟩ := isUnit_iff_ne_zero.mpr hne
  have hunitOrder := orderOf_dvd_natCard u
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card, ← orderOf_units, hu] at hunitOrder
  have hdiv' : 2 * 2 ^ r ∣ p - 1 := by
    simpa [horder, pow_succ, Nat.mul_comm] using hunitOrder
  exact ⟨p, (le_max_left P 4).trans_lt hgt, hp4, hp,
    ((Nat.modEq_iff_dvd' (by omega)).mpr hdiv').symm,
    a, by simpa [pow_succ, Nat.mul_comm] using horder⟩

theorem OMA.solution : type_of% @OMA.S_mo_467051.main := by
  intro n hpow
  have hn : 0 < n := by
    obtain ⟨r, rfl⟩ := hpow
    exact pow_pos (by decide) r
  constructor
  · obtain ⟨r, rfl⟩ := hpow
    exact existsAdmissiblePrime r
  · intro p hp hmod
    have hp2 := hp.two_le
    have hdiv : 2 * n ∣ p - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
    obtain ⟨y, hy, hntt⟩ := constantWitness (p := p) hn
    refine ⟨⟨y, hy, fun ζ _ k => ⟨1, by rw [hntt ζ k, Int.cast_one], by decide⟩⟩, ?_⟩
    intro ζ _
    constructor
    · intro hex
      apply Decidable.byContradiction
      intro hp5
      have hle : 2 * n ≤ p - 1 := Nat.le_of_dvd (by omega) hdiv
      have hp3 : p = 3 := by
        have hp4 : p ≠ 4 := by
          intro he
          subst p
          exact (by decide : ¬ Nat.Prime 4) hp
        omega
      have hn1 : n = 1 := by omega
      subst p
      subst n
      exact noShortWitnessAtThree ζ hex
    · intro hp5
      refine ⟨y, hy, fun k => ⟨1, by rw [hntt ζ k, Int.cast_one], ?_⟩⟩
      omega
