import OMAStatements.S_oeis_a340117
import Mathlib

namespace OMA.A340117Proof

open OMA.S_oeis_a340117

lemma nextPrime_twin {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : (p + 2).Prime) :
    nextPrime p = p + 2 := by
  unfold nextPrime
  apply le_antisymm (Nat.sInf_le (show p + 2 ∈ {q | p < q ∧ q.Prime} from ⟨by omega, hq⟩))
  apply le_csInf ⟨p + 2, show p + 2 ∈ {q | p < q ∧ q.Prime} from ⟨by omega, hq⟩⟩
  rintro q ⟨hlt, hqp⟩
  by_contra h
  have : q = p + 1 := by omega
  subst this
  rcases hp.eq_two_or_odd' with h2 | ⟨t, ht⟩
  · omega
  · have : 2 ∣ p + 1 := ⟨t + 1, by omega⟩
    have := (Nat.Prime.eq_one_or_self_of_dvd hqp 2 this)
    omega

lemma nextPrime_two : nextPrime 2 = 3 := by
  unfold nextPrime
  apply le_antisymm (Nat.sInf_le (show 3 ∈ {q | 2 < q ∧ q.Prime} from ⟨by norm_num, Nat.prime_three⟩))
  apply le_csInf ⟨3, show 3 ∈ {q | 2 < q ∧ q.Prime} from ⟨by norm_num, Nat.prime_three⟩⟩
  rintro q ⟨hlt, -⟩
  omega

lemma nextPrime_seven : nextPrime 7 = 11 := by
  unfold nextPrime
  apply le_antisymm (Nat.sInf_le (show 11 ∈ {q | 7 < q ∧ q.Prime} from ⟨by norm_num, by norm_num⟩))
  apply le_csInf ⟨11, show 11 ∈ {q | 7 < q ∧ q.Prime} from ⟨by norm_num, by norm_num⟩⟩
  rintro q ⟨hlt, hq⟩
  by_contra h
  interval_cases q <;> norm_num at hq

/-- Two values of one linear form `2^n k + c` at distinct `k, k' ≤ 2` cannot both be divisible by
an odd prime `ℓ`. -/
lemma not_both {ℓ n : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (c : ℤ) {k k' : ℕ} (hk : k ≤ 2) (hk' : k' ≤ 2)
    (hne : k ≠ k') (h1 : (ℓ : ℤ) ∣ (2 ^ n : ℤ) * k + c) (h1' : (ℓ : ℤ) ∣ (2 ^ n : ℤ) * k' + c) :
    False := by
  have hd : (ℓ : ℤ) ∣ (2 ^ n : ℤ) * ((k : ℤ) - k') := by
    have := dvd_sub h1 h1'
    rw [show (2 ^ n : ℤ) * k + c - ((2 ^ n : ℤ) * k' + c) = (2 ^ n : ℤ) * ((k : ℤ) - k') by ring]
      at this
    exact this
  have hpz : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  rcases hpz.dvd_or_dvd hd with h | h
  · have : (ℓ : ℤ) ∣ 2 := hpz.dvd_of_dvd_pow h
    have : ℓ ∣ 2 := by exact_mod_cast this
    have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp this
    exact h2 this
  · have hl3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
    have hn : ℓ ∣ ((k : ℤ) - k').natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr h
      simpa using this
    have hpos : 0 < ((k : ℤ) - k').natAbs := Int.natAbs_pos.mpr (by omega)
    have hle : ((k : ℤ) - k').natAbs ≤ 2 := by omega
    have := Nat.le_of_dvd hpos hn
    omega

lemma v2_mul {e m : ℕ} (hm : Odd m) : padicValNat 2 (2 ^ e * m) = e := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  rw [padicValNat.mul (by positivity) hm0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by rintro ⟨t, ht⟩; obtain ⟨u, hu⟩ := hm; omega), add_zero]

lemma admissible (N : ℕ) (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ k : ℕ, ¬ ((ℓ : ℤ) ∣ ((2 ^ (N + 2) : ℤ) * k + (2 ^ (N + 1) - 1)) *
      ((2 ^ (N + 2) : ℤ) * k + (2 ^ (N + 1) + 1))) := by
  have hpz : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  by_cases h2 : ℓ = 2
  · subst h2
    refine ⟨0, ?_⟩
    have e : (2 ^ (N + 1) : ℤ) = 2 * 2 ^ N := by ring
    rw [e]
    intro h
    rcases hpz.dvd_or_dvd h with h' | h'
    · obtain ⟨t, ht⟩ := h'; push_cast at ht; omega
    · obtain ⟨t, ht⟩ := h'; push_cast at ht; omega
  · by_contra hall
    push Not at hall
    have hk : ∀ k : ℕ, (ℓ : ℤ) ∣ (2 ^ (N + 2) : ℤ) * k + (2 ^ (N + 1) - 1) ∨
        (ℓ : ℤ) ∣ (2 ^ (N + 2) : ℤ) * k + (2 ^ (N + 1) + 1) := fun k => hpz.dvd_or_dvd (hall k)
    rcases hk 0 with h0 | h0 <;> rcases hk 1 with h1 | h1 <;> rcases hk 2 with h2' | h2'
    · exact not_both hℓ h2 _ (by norm_num) (by norm_num) (by norm_num) h0 h1
    · exact not_both hℓ h2 _ (by norm_num) (by norm_num) (by norm_num) h0 h1
    · exact not_both hℓ h2 _ (by norm_num) (by norm_num) (by norm_num) h0 h2'
    · exact not_both hℓ h2 _ (by norm_num) (by norm_num) (by norm_num) h1 h2'
    · exact not_both hℓ h2 _ (by norm_num) (by norm_num) (by norm_num) h1 h2'
    · exact not_both hℓ h2 _ (by norm_num) (by norm_num) (by norm_num) h0 h2'
    · exact not_both hℓ h2 _ (by norm_num) (by norm_num) (by norm_num) h0 h1
    · exact not_both hℓ h2 _ (by norm_num) (by norm_num) (by norm_num) h0 h1

theorem exists_p : Dickson → ∀ n : ℕ, ∃ p : ℕ, p.Prime ∧ padicValNat 2 (p + nextPrime p) = n := by
  intro hD n
  rcases n with _ | _ | N
  · refine ⟨2, Nat.prime_two, ?_⟩
    rw [nextPrime_two]
    exact padicValNat.eq_zero_of_not_dvd (by norm_num)
  · refine ⟨7, by norm_num, ?_⟩
    rw [nextPrime_seven, show (7 : ℕ) + 11 = 2 ^ 1 * 9 by norm_num]
    exact v2_mul ⟨4, by norm_num⟩
  · have hinf := hD 2 ![2 ^ (N + 2), 2 ^ (N + 2)] ![2 ^ (N + 1) - 1, 2 ^ (N + 1) + 1]
      (fun i => by fin_cases i <;> simp) (fun ℓ hℓ => by
        obtain ⟨k, hk⟩ := admissible N ℓ hℓ
        refine ⟨k, ?_⟩
        simpa [Fin.prod_univ_two] using hk)
    obtain ⟨k, hk⟩ := hinf.nonempty
    have h0 := hk 0
    have h1 := hk 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    push_cast at h0 h1
    set p := 2 ^ (N + 2) * k + 2 ^ (N + 1) - 1 with hp
    have hpos : 1 ≤ 2 ^ (N + 1) := Nat.one_le_two_pow
    have hpz : ((2 ^ (N + 2) : ℤ) * k + (2 ^ (N + 1) - 1)) = (p : ℤ) := by
      rw [hp, Nat.cast_sub (by omega)]
      push_cast; ring
    have hqz : ((2 ^ (N + 2) : ℤ) * k + (2 ^ (N + 1) + 1)) = ((p + 2 : ℕ) : ℤ) := by
      rw [hp]; push_cast; omega
    rw [hpz, Int.natAbs_natCast] at h0
    rw [hqz, Int.natAbs_natCast] at h1
    have hp3 : 3 ≤ p := by
      have : 2 ≤ 2 ^ (N + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0
        have hp' : p = 2 ^ (N + 1) - 1 := by rw [hp]; simp
        have := h0.2.two_le
        omega
      · have : 4 ≤ 2 ^ (N + 2) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (N + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 4 ≤ 2 ^ (N + 2) * k := by nlinarith
        omega
    refine ⟨p, h0.2, ?_⟩
    rw [nextPrime_twin h0.2 hp3 h1.2]
    have e : p + (p + 2) = 2 ^ (N + 2) * (2 * k + 1) := by
      rw [hp]
      have : 2 ^ (N + 2) = 2 * 2 ^ (N + 1) := by ring
      rw [this]
      zify [hpos, show 1 ≤ 2 * 2 ^ (N + 1) * k + 2 ^ (N + 1) by omega]
      ring
    rw [e]
    exact v2_mul ⟨k, rfl⟩

theorem main_proof : Dickson → ∀ n : ℕ, a n ≠ 0 := by
  intro hD n
  obtain ⟨p, hp⟩ := exists_p hD n
  have hmem := Nat.sInf_mem (s := {p | p.Prime ∧ padicValNat 2 (p + nextPrime p) = n}) ⟨p, hp⟩
  exact hmem.1.ne_zero

end OMA.A340117Proof

open OMA.A340117Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a340117.main := main_proof
