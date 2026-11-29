import OMAStatements.S_oeis_a239126

open OMA.S_oeis_a239126

private theorem follows_dvd (n m : ℕ) :
    followsUD n m ↔ 2 ^ (n + 1) ∣ m + 1 := by
  induction n generalizing m with
  | zero =>
    simp only [followsUD, zero_add, pow_one, Nat.dvd_iff_mod_eq_zero]
    omega
  | succ n ih =>
    simp only [followsUD, ih]
    constructor
    · rintro ⟨ho, hd⟩
      have he : 2 * ((3 * m + 1) / 2 + 1) = 3 * (m + 1) := by omega
      have hm : 2 ^ (n + 1 + 1) ∣ 3 * (m + 1) := by
        rw [← he, pow_succ']
        exact Nat.mul_dvd_mul_left 2 hd
      have hc : Nat.Coprime (2 ^ (n + 1 + 1)) 3 :=
        (by decide : Nat.Coprime 2 3).pow_left _
      exact hc.dvd_of_dvd_mul_left hm
    · intro hd
      rw [pow_succ'] at hd
      obtain ⟨k, hk⟩ := hd
      have ho : m % 2 = 1 := by rw [mul_assoc] at hk; omega
      refine ⟨ho, ⟨3 * k, ?_⟩⟩
      have he : 2 * ((3 * m + 1) / 2 + 1) = 3 * (m + 1) := by omega
      rw [hk] at he
      have hr : 3 * (2 * 2 ^ (n + 1) * k) = 2 * (2 ^ (n + 1) * (3 * k)) := by ring
      rw [hr] at he
      omega

private theorem ups_bound (n m : ℕ) : ups (2 * n) m ≤ n := by
  induction n generalizing m with
  | zero => simp [ups]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    by_cases hm : m % 2 = 1
    · have he : ¬ (3 * m + 1) % 2 = 1 := by omega
      simp only [ups, if_pos hm, if_neg he]
      simpa [Nat.add_comm] using Nat.succ_le_succ (ih ((3 * m + 1) / 2))
    · simp only [ups, if_neg hm]
      split <;> have := ih (3 * (m / 2) + 1) <;> have := ih (m / 2 / 2) <;> omega

private theorem ups_exact (n m : ℕ) (h : followsUD n m) : ups (2 * n) m = n := by
  induction n generalizing m with
  | zero => simp [ups]
  | succ n ih =>
    obtain ⟨hm, ht⟩ := h
    have he : ¬ (3 * m + 1) % 2 = 1 := by omega
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [ups, if_pos hm, if_neg he, ih _ ht]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a239126.main := by
  intro n _ m
  refine ⟨?_, fun h => ⟨ups_exact n m h, ups_bound n⟩⟩
  rw [follows_dvd]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, hk⟩
    by_contra! h
    have : k = 0 := by omega
    simp [this] at hk
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩