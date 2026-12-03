import OMAReductions.R_Erdos479_erdos_479_R1_H2_R2

-- Step Erdos479.erdos_479.R1.H2.R2.H1: hypothesis H1 of reduction Erdos479.erdos_479.R1.H2.R2
-- Credit: @ryanchard
-- Follows the construction sketched in the reduction file (seeds L, m = D * (2 ^ (2 * L) + 1)).

namespace OMA.P479_H1

def Seed (L : ℕ) : Prop := L % 4 = 2 ∧ L ∣ 2 ^ L + 2 ∧ L - 1 ∣ 2 ^ L + 1

lemma pow_four (L : ℕ) (h : 2 ≤ L) : 2 ^ L = 4 * 2 ^ (L - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, L = j + 2 := ⟨L - 2, by omega⟩
  simp [pow_add]; ring

lemma quot_odd {L c : ℕ} (h4 : L % 4 = 2) (hc : 2 ^ L + 2 = L * c) : Odd c := by
  rcases Nat.even_or_odd c with ⟨t, rfl⟩ | h
  · exfalso
    have hp := pow_four L (by omega)
    obtain ⟨u, hu⟩ : ∃ u, L = 4 * u + 2 := ⟨L / 4, by omega⟩
    have : L * (t + t) = 4 * ((2 * u + 1) * t) := by rw [hu]; ring
    omega
  · exact h

lemma step {L : ℕ} (hs : Seed L) :
    Seed (2 ^ L + 2) ∧ 2 ^ (2 * L) + 1 ∣ 2 ^ (2 * (2 ^ L + 2)) + 1 := by
  obtain ⟨h4, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hs
  have hL : 2 ≤ L := by omega
  have hp := pow_four L hL
  have co := quot_odd h4 hc
  have dodd : Odd d := by
    rcases Nat.even_or_odd d with ⟨t, rfl⟩ | h
    · exfalso
      have : (L - 1) * (t + t) = 2 * ((L - 1) * t) := by ring
      omega
    · exact h
  refine ⟨⟨by omega, ?_, ?_⟩, ?_⟩
  · have e1 : 2 ^ L + 2 = 2 * (2 ^ (L - 1) + 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, L = j + 1 := ⟨L - 1, by omega⟩
      simp [pow_succ]; ring
    have e2 : 2 ^ (2 ^ L + 2) + 2 = 2 * ((2 ^ (L - 1)) ^ d + 1 ^ d) := by
      have : 2 ^ L + 2 = (L - 1) * d + 1 := by omega
      rw [this, pow_succ, pow_mul, one_pow]; ring
    rw [e2, e1]
    exact mul_dvd_mul_left 2 (Odd.nat_add_dvd_pow_add_pow _ _ dodd)
  · have e1 : 2 ^ L + 2 - 1 = 2 ^ L + 1 ^ c := by simp
    have e2 : 2 ^ (2 ^ L + 2) + 1 = (2 ^ L) ^ c + 1 ^ c := by
      rw [hc, pow_mul, one_pow]
    rw [e1, e2]
    simpa using Odd.nat_add_dvd_pow_add_pow (2 ^ L) 1 co
  · have e2 : 2 ^ (2 * (2 ^ L + 2)) + 1 = (2 ^ (2 * L)) ^ c + 1 ^ c := by
      rw [hc, ← pow_mul, one_pow, mul_assoc]
    rw [e2]
    simpa using Odd.nat_add_dvd_pow_add_pow (2 ^ (2 * L)) 1 co

lemma chain {L D : ℕ} (hs : Seed L) (hD : D ∣ 2 ^ (2 * L) + 1) :
    ∀ k : ℕ, ∃ M, Seed M ∧ D ∣ 2 ^ (2 * M) + 1 ∧ k ≤ M := by
  intro k
  induction k with
  | zero => exact ⟨L, hs, hD, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨M, hM, hDM, hk⟩ := ih
    obtain ⟨h1, h2⟩ := step hM
    refine ⟨2 ^ M + 2, h1, hDM.trans h2, ?_⟩
    have := Nat.lt_two_pow_self (n := M)
    omega

lemma solves {L D : ℕ} (hs : Seed L) (hDo : D % 2 = 1) (hD : D ∣ 2 ^ (2 * L) + 1) :
    (2 : ℤ) ^ (D * (2 ^ (2 * L) + 1)) ≡ -(2 ^ (5 * D)) [ZMOD ((D * (2 ^ (2 * L) + 1) : ℕ) : ℤ)] := by
  obtain ⟨h4, ⟨c, hc⟩, _⟩ := hs
  have hL : 2 ≤ L := by omega
  have co := quot_odd h4 hc
  set q := (2 ^ (L - 1) - 1) * c with hq
  have qodd : Odd q := by
    refine Odd.mul ?_ co
    have : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
      obtain ⟨j, rfl⟩ : ∃ j, L = j + 2 := ⟨L - 2, by omega⟩
      simp [pow_succ]; ring
    have : 1 ≤ 2 ^ (L - 2) := Nat.one_le_two_pow
    exact ⟨2 ^ (L - 2) - 1, by omega⟩
  have key : 2 ^ (2 * L) = 4 + 2 * L * q := by
    obtain ⟨j, rfl⟩ : ∃ j, L = j + 1 := ⟨L - 1, by omega⟩
    have hy : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    obtain ⟨z, hz⟩ : ∃ z, 2 ^ j = z + 1 := ⟨2 ^ j - 1, by omega⟩
    have : 2 * (j + 1) * q = 2 * (2 ^ (j + 1 - 1) - 1) * ((j + 1) * c) := by rw [hq]; ring
    rw [this, ← hc]
    have e3 : 2 ^ (2 * (j + 1)) = 2 ^ j * 2 ^ j * 4 := by
      rw [show 2 * (j + 1) = j + j + 2 by ring, pow_add, pow_add]; norm_num
    have e4 : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    rw [Nat.add_sub_cancel, e3, e4, hz, Nat.add_sub_cancel]
    ring
  have hm : D * (2 ^ (2 * L) + 1) = 5 * D + 2 * L * (D * q) := by rw [key]; ring
  set X : ℤ := (2 : ℤ) ^ (2 * L) with hX
  have dvd1 : (D : ℤ) * (X + 1) ∣ X ^ D + 1 := by
    have h0 : ((D : ℕ) : ℤ) ∣ X - (-1) := by
      have : ((D : ℕ) : ℤ) ∣ ((2 ^ (2 * L) + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hD
      simpa [hX] using this
    have h1 := dvd_geom_sum₂_self h0
    have h2 := geom_sum₂_mul X (-1 : ℤ) D
    have hodd : Odd D := Nat.odd_iff.mpr hDo
    rw [hodd.neg_one_pow, sub_neg_eq_add] at h2
    rw [sub_neg_eq_add] at h2
    rw [← h2]
    exact mul_dvd_mul_right h1 _
  have dvd2 : X ^ D + 1 ∣ (X ^ D) ^ q + 1 := by
    have := Odd.add_dvd_pow_add_pow (X ^ D) (1 : ℤ) qodd
    simpa using this
  apply (Int.modEq_iff_dvd).mpr
  have e : -(2 : ℤ) ^ (5 * D) - 2 ^ (D * (2 ^ (2 * L) + 1)) =
      -(2 ^ (5 * D) * ((X ^ D) ^ q + 1)) := by
    rw [hm, hX, pow_add, ← pow_mul, ← pow_mul]
    ring
  rw [e, dvd_neg]
  refine dvd_mul_of_dvd_right ?_ _
  have : (((D * (2 ^ (2 * L) + 1) : ℕ) : ℤ)) = (D : ℤ) * (X + 1) := by simp [hX]
  rw [this]
  exact dvd1.trans dvd2

lemma sol : ∀ L D : ℕ, L % 4 = 2 → L ∣ 2 ^ L + 2 → L - 1 ∣ 2 ^ L + 1 →
    D % 2 = 1 → D ∣ 2 ^ (2 * L) + 1 →
    { n : ℕ | (2 : ℤ) ^ n ≡ -(2 ^ (5 * D)) [ZMOD (n : ℤ)] }.Infinite := by
  intro L D h1 h2 h3 hDo hD
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨M, hM, hDM, hk⟩ := chain ⟨h1, h2, h3⟩ hD (a + 1)
  refine ⟨D * (2 ^ (2 * M) + 1), solves hM hDo hDM, ?_⟩
  have := Nat.lt_two_pow_self (n := 2 * M)
  have hD1 : 1 ≤ D := by omega
  have : 2 ^ (2 * M) + 1 ≤ D * (2 ^ (2 * M) + 1) := Nat.le_mul_of_pos_left _ hD1
  omega

end OMA.P479_H1

theorem OMA.solution : OMA.R_Erdos479_erdos_479_R1_H2_R2.H1 := OMA.P479_H1.sol

