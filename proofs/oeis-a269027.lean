import OMAStatements.S_oeis_a269027

namespace A269027Short
open OMA.S_oeis_a269027

def D (n : ℤ) : ℕ := (negDigits n).sum

lemma D0 : D 0 = 0 := by unfold D; rw [negDigits]; simp

lemma Dsum (n : ℤ) : D n = (n % 2).toNat + D (-(n / 2)) := by
  by_cases h : n = 0
  · subst h; simp [D0]
  · unfold D; rw [negDigits, if_neg h, List.sum_cons]

def B : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | k + 1 => (1 - 2 * (B k).2, -2 * (B k).1)

lemma shift : ∀ k c r, (B k).2 ≤ r → r ≤ (B k).1 → D ((-2) ^ k * c + r) = D c + D r
  | 0, c, r, h1, h2 => by
    have : r = 0 := by simp [B] at h1 h2; omega
    subst this; simp [D0]
  | k + 1, c, r, h1, h2 => by
    simp only [B] at h1 h2
    rw [show (-2 : ℤ) ^ (k + 1) * c + r = 2 * (-((-2) ^ k * c)) + r by ring,
      Dsum (2 * (-((-2) ^ k * c)) + r), Dsum r]
    have e1 : -((2 * (-((-2) ^ k * c)) + r) / 2) = (-2) ^ k * c + -(r / 2) := by omega
    have e2 : (2 * (-((-2) ^ k * c)) + r) % 2 = r % 2 := by omega
    rw [e1, e2, shift k c (-(r / 2)) (by omega) (by omega)]; ring

lemma Beven : ∀ j, 3 * (B (2 * j)).1 = 4 ^ j - 1 ∧ 3 * (B (2 * j)).2 = -2 * (4 ^ j - 1)
  | 0 => by simp [B]
  | j + 1 => by
    obtain ⟨h1, h2⟩ := Beven j
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]; simp only [B]; rw [pow_succ]; constructor <;> linarith

lemma Dvals : D 1 = 1 ∧ D (-1) = 2 ∧ D 2 = 2 ∧ D (-2) = 1 := by
  have h1 : D 1 = 1 := by rw [Dsum]; norm_num [D0]
  have hm1 : D (-1) = 2 := by rw [Dsum]; norm_num [h1]
  exact ⟨h1, hm1, by rw [Dsum]; norm_num [hm1], by rw [Dsum]; norm_num [h1]⟩

lemma step (k m : ℕ) (s : ℤ) (hs : (-2 : ℤ) ^ k * s = 2 ^ k)
    (hL : (B k).1 < m → (B k).2 ≤ (m : ℤ) - 2 ^ k) (hU : (m : ℤ) - 2 ^ k ≤ (B k).1)
    (h0 : (B k).2 ≤ m) (hD : D (2 * s) % 2 ≠ D s % 2) :
    a (2 ^ k + m) = if (m : ℤ) ≤ (B k).1 then (D s + a m) % 2 else 1 - a m := by
  change D ((2 ^ k + m : ℕ) : ℤ) % 2 = if (m : ℤ) ≤ (B k).1 then (D s + D m % 2) % 2 else 1 - D m % 2
  push_cast; split_ifs with hc
  · have := shift k s m h0 hc; rw [hs] at this; rw [this]; omega
  · have hL' := hL (by omega)
    have s1 := shift k s (m - 2 ^ k) hL' hU
    have s2 := shift k (2 * s) (m - 2 ^ k) hL' hU
    rw [hs, add_sub_cancel] at s1
    rw [show (-2 : ℤ) ^ k * (2 * s) + (m - 2 ^ k) = 2 ^ k + m by linarith] at s2
    rw [s1, s2]; omega

end A269027Short

theorem OMA.solution : type_of% @OMA.S_oeis_a269027.main := by
  open A269027Short in
  obtain ⟨h1, hm1, h2, hm2⟩ := Dvals
  refine ⟨by change D 0 % 2 = 0; simp [D0], ?_, ?_⟩
  · rintro k ⟨j, rfl⟩ m hm
    rw [show j + j = 2 * j by ring] at hm ⊢
    obtain ⟨hU, hL⟩ := Beven j
    have h4 : (2 : ℤ) ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
    have h4n : (2 : ℕ) ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
    have hneg : (-2 : ℤ) ^ (2 * j) * 1 = 2 ^ (2 * j) := by rw [mul_one, pow_mul, pow_mul]; norm_num
    have hm' : (m : ℤ) < 4 ^ j := by exact_mod_cast (h4n ▸ hm)
    have hpos : (1 : ℤ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
    have st := step (2 * j) m 1 hneg (fun hc => by omega) (by linarith) (by linarith) (by norm_num [h1, h2])
    rw [st]; change (if (m : ℤ) ≤ (B (2 * j)).1 then (D 1 + D m % 2) % 2 else 1 - D m % 2) = 1 - D m % 2
    split_ifs <;> omega
  · rintro k ⟨j, rfl⟩ m hm
    obtain ⟨hU0, hL0⟩ := Beven j
    have hU : 3 * (B (2 * j + 1)).1 = 4 * 4 ^ j - 1 := by simp only [B]; linarith
    have hL : 3 * (B (2 * j + 1)).2 = -2 * (4 ^ j - 1) := by simp only [B]; linarith
    have h4n : (2 : ℕ) ^ (2 * j + 1) = 2 * 4 ^ j := by rw [pow_succ, pow_mul]; ring
    have h4z : (2 : ℤ) ^ (2 * j + 1) = 2 * 4 ^ j := by rw [pow_succ, pow_mul]; ring
    have hneg : (-2 : ℤ) ^ (2 * j + 1) * (-1) = 2 ^ (2 * j + 1) := by rw [pow_succ, pow_succ, pow_mul, pow_mul]; norm_num
    have hm' : (m : ℤ) < 2 * 4 ^ j := by exact_mod_cast (h4n ▸ hm)
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have hposz : (1 : ℤ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
    have st := step (2 * j + 1) m (-1) hneg (fun hc => by omega) (by linarith) (by linarith) (by norm_num [hm1, hm2])
    have hmod : 4 ^ j % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    have hsub : (2 : ℕ) ^ (2 * j + 1 - 1) = 4 ^ j := by rw [Nat.add_sub_cancel, pow_mul]; norm_num
    rw [st, h4n, hsub]
    have hiff : ((m : ℤ) ≤ (B (2 * j + 1)).1) ↔ (m < 2 * 4 ^ j - 2 * (4 ^ j - 1) / 3) := by
      have hc : ((4 ^ j : ℕ) : ℤ) = (4 : ℤ) ^ j := by push_cast; rfl
      omega
    simp only [hiff]
    split_ifs
    · change (D (-1) + D m % 2) % 2 = D m % 2; omega
    · rfl
