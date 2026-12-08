import OMAStatements.S_mo_458806
import Mathlib

open OMA.S_mo_458806

lemma mo_458806_int_eq_natAbs_or_neg (z : ℤ) :
    z = (z.natAbs : ℤ) ∨ z = -(z.natAbs : ℤ) := by
  cases z with
  | ofNat n => exact Or.inl rfl
  | negSucc n => exact Or.inr rfl

lemma mo_458806_prime_int_not_dvd_one (p : ℕ) (hp : Nat.Prime p) :
    ¬ (p : ℤ) ∣ (1 : ℤ) := by
  intro h
  rcases h with ⟨k, hk⟩
  have hk_abs : (1 : ℕ) = p * k.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hk
  have hnat : p ∣ (1 : ℕ) := ⟨k.natAbs, hk_abs⟩
  have hle : p ≤ 1 := Nat.le_of_dvd (by norm_num) hnat
  have hpgt : 1 < p := hp.one_lt
  omega

lemma mo_458806_prime_int_not_dvd_neg_one (p : ℕ) (hp : Nat.Prime p) :
    ¬ (p : ℤ) ∣ (-1 : ℤ) := by
  intro h
  have h1 : (p : ℤ) ∣ (1 : ℤ) := by
    rcases h with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    calc
      (1 : ℤ) = -(-1 : ℤ) := by norm_num
      _ = -((p : ℤ) * k) := by rw [hk]
      _ = (p : ℤ) * (-k) := by ring
  exact mo_458806_prime_int_not_dvd_one p hp h1

theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  constructor
  · intro h
    by_cases hn : z.natAbs = 1
    · have hz : z = 1 ∨ z = -1 := by
        simpa [hn] using mo_458806_int_eq_natAbs_or_neg z
      exact hz
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn
      have hpz : (p : ℤ) ∣ z := by
        rcases hpdvd with ⟨k, hk⟩
        have h_abs : (p : ℤ) ∣ (z.natAbs : ℤ) := by
          refine ⟨(k : ℤ), ?_⟩
          exact_mod_cast hk
        rcases mo_458806_int_eq_natAbs_or_neg z with hz_abs | hz_abs
        · rw [hz_abs]
          exact h_abs
        · rw [hz_abs]
          rcases h_abs with ⟨a, ha⟩
          refine ⟨-a, ?_⟩
          rw [ha]
          ring
      exact (h p hp hpz).elim
  · intro hz p hp
    rcases hz with hz | hz
    · subst z
      exact mo_458806_prime_int_not_dvd_one p hp
    · subst z
      exact mo_458806_prime_int_not_dvd_neg_one p hp
