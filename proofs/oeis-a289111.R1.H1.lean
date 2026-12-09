import OMAReductions.R_oeis_a289111_R1

-- Step oeis-a289111.R1.H1: hypothesis H1 of reduction oeis-a289111.R1
-- Credit: @Jacklinge12
-- H1 := 444813635232 ∈ {m : ℕ | goodEven m}

/-! A covering-set proof.

Write m = 444813635232. The number 2^48 - 1 factors as 3^2 * 5 * 7 * 13 * 17 * 97 * 241 * 257 * 673,
so modulo each of these primes 2^k only depends on k mod 48. A check of the 48 residues shows that
m + 1 - 2^k and m - 1 - 2^k always have one of these primes as a divisor. Both quantities are
larger than 673 in absolute value for every k (2^k is far from m, since 2^38 < m < 2^39), so the
absolute values are composite. -/

namespace OMA.A289111H1

/-- The covering primes, all divisors of 2^48 - 1. -/
def P : List ℤ := [3, 5, 7, 13, 17, 97, 241, 257, 673]

lemma dvd_two_pow_48 (p : ℤ) (hp : p ∈ P) : p ∣ 2 ^ 48 - 1 := by
  simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma two_pow_modEq (k : ℕ) : (2 : ℤ) ^ k ≡ 2 ^ (k % 48) [ZMOD (2 ^ 48 - 1)] := by
  have h48 : (2 : ℤ) ^ 48 ≡ 1 [ZMOD (2 ^ 48 - 1)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩
  have h := (h48.pow (k / 48)).mul_right (2 ^ (k % 48))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at h
  exact h

lemma cover (c : ℤ) (h : ∀ r < 48, ∃ p ∈ P, p ∣ c - 2 ^ r) (k : ℕ) :
    ∃ p ∈ P, p ∣ c - 2 ^ k := by
  obtain ⟨p, hp, hd⟩ := h (k % 48) (Nat.mod_lt _ (by norm_num))
  refine ⟨p, hp, ?_⟩
  have h1 : (2 : ℤ) ^ k ≡ 2 ^ (k % 48) [ZMOD p] :=
    (two_pow_modEq k).of_dvd (dvd_two_pow_48 p hp)
  have h2 : c - 2 ^ k ≡ c - 2 ^ (k % 48) [ZMOD p] := Int.ModEq.sub_left c h1
  rw [Int.dvd_iff_emod_eq_zero] at hd ⊢
  unfold Int.ModEq at h2
  rw [h2, hd]

lemma composite_of (v : ℤ) (p : ℤ) (hp : p ∈ P) (hd : p ∣ v) (hv : 673 < v.natAbs) :
    OMA.S_oeis_a289111.Composite v.natAbs := by
  refine ⟨by omega, fun hpr => ?_⟩
  have hdn : p.natAbs ∣ v.natAbs := Int.natAbs_dvd_natAbs.mpr hd
  have hp' : 3 ≤ p.natAbs ∧ p.natAbs ≤ 673 := by
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  rcases hpr.eq_one_or_self_of_dvd _ hdn with h | h <;> omega

lemma cover_plus : ∀ r < 48, ∃ p ∈ P, p ∣ ((444813635232 : ℤ) + 1) - 2 ^ r := by
  decide

lemma cover_minus : ∀ r < 48, ∃ p ∈ P, p ∣ ((444813635232 : ℤ) - 1) - 2 ^ r := by
  decide

lemma big (k : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    673 < ((444813635232 : ℤ) + s - 2 ^ k).natAbs := by
  rcases le_or_gt k 38 with hk | hk
  · have : (2 : ℤ) ^ k ≤ 2 ^ 38 := pow_le_pow_right₀ (by norm_num) hk
    have h38 : (2 : ℤ) ^ 38 = 274877906944 := by norm_num
    omega
  · have : (2 : ℤ) ^ 39 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have h39 : (2 : ℤ) ^ 39 = 549755813888 := by norm_num
    omega

end OMA.A289111H1

open OMA.A289111H1 in
theorem OMA.solution : OMA.R_oeis_a289111_R1.H1 := by
  show OMA.S_oeis_a289111.goodEven 444813635232
  refine ⟨by decide, fun k _ => ⟨?_, ?_⟩⟩
  · obtain ⟨p, hp, hd⟩ := cover _ cover_plus k
    have e : ((444813635232 : ℕ) : ℤ) - 2 ^ k + 1 = ((444813635232 : ℤ) + 1) - 2 ^ k := by
      push_cast; ring
    rw [e]
    have hb := big k 1 (Or.inl rfl)
    exact composite_of _ p hp hd hb
  · obtain ⟨p, hp, hd⟩ := cover _ cover_minus k
    have e : ((444813635232 : ℕ) : ℤ) - 2 ^ k - 1 = ((444813635232 : ℤ) - 1) - 2 ^ k := by
      push_cast; ring
    rw [e]
    have hb := big k (-1) (Or.inr rfl)
    rw [show (444813635232 : ℤ) + -1 - 2 ^ k = ((444813635232 : ℤ) - 1) - 2 ^ k by ring] at hb
    exact composite_of _ p hp hd hb
