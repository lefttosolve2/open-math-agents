import OMAStatements.S_mo_495186

namespace OMA.X_mo_495186

open OMA.S_mo_495186

theorem key6 : ∀ b < 37, ∀ c < 42, Good 6 b c → b = 25 ∧ c = 29 := by
  unfold Good
  decide

theorem key3 : ∀ b < 14, ∀ c < 16, ¬ Good 3 b c := by
  unfold Good
  decide

theorem boundK (k K B0 : ℤ) (b c : ℤ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hk : 0 ≤ k) (hC : c ≤ b + k)
    (hob : 0 < c * c - K - b * b)
    (heq : (c * c - K - b * b) * (c * c - K - b * b) ≤ ((b + k) * (b + k) - K - b * b) *
      ((b + k) * (b + k) - K - b * b) → b < B0) : b < B0 := by
  apply heq
  have h1 : c * c ≤ (b + k) * (b + k) := Int.mul_le_mul hC hC hc (by omega)
  have h2 : c * c - K - b * b ≤ (b + k) * (b + k) - K - b * b := by omega
  exact Int.mul_le_mul h2 h2 (by omega) (by omega)

theorem bound6 (b c : ℕ) (h : Good 6 b c) : b < 37 ∧ c < 42 := by
  obtain ⟨-, hb, hc, hcab, hob, heq⟩ := h
  have hob' : (36 : ℤ) + (b : ℤ) * b < (c : ℤ) * c := by
    have := hob
    simp only [sq] at this
    exact_mod_cast this
  push_cast at heq
  simp only [sq] at heq
  have hB : (b : ℤ) < 37 := by
    apply boundK 5 36 37 b c (by omega) (by omega) (by omega) (by omega) (by omega)
    intro hle
    have e1 : ((b : ℤ) + 5) * ((b : ℤ) + 5) - 36 - (b : ℤ) * b = 10 * b - 11 := by ring
    rw [e1] at hle
    have e2 : (10 * (b : ℤ) - 11) * (10 * b - 11) = 100 * ((b : ℤ) * b) - 220 * b + 121 := by ring
    rw [e2] at hle
    have e3 : 9 * (144 * ((b : ℤ) * b) - ((c : ℤ) * c - 36 - b * b) * (c * c - 36 - b * b)) =
        518400 := by
      have := heq
      ring_nf at this ⊢
      exact this
    by_contra hcon
    have hge : (37 : ℤ) * b ≤ (b : ℤ) * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  constructor <;> omega

theorem bound3 (b c : ℕ) (h : Good 3 b c) : b < 14 ∧ c < 16 := by
  obtain ⟨-, hb, hc, hcab, hob, heq⟩ := h
  have hob' : (9 : ℤ) + (b : ℤ) * b < (c : ℤ) * c := by
    have := hob
    simp only [sq] at this
    exact_mod_cast this
  push_cast at heq
  simp only [sq] at heq
  have hB : (b : ℤ) < 14 := by
    apply boundK 2 9 14 b c (by omega) (by omega) (by omega) (by omega) (by omega)
    intro hle
    have e1 : ((b : ℤ) + 2) * ((b : ℤ) + 2) - 9 - (b : ℤ) * b = 4 * b - 5 := by ring
    rw [e1] at hle
    have e2 : (4 * (b : ℤ) - 5) * (4 * b - 5) = 16 * ((b : ℤ) * b) - 40 * b + 25 := by ring
    rw [e2] at hle
    have e3 : 9 * (36 * ((b : ℤ) * b) - ((c : ℤ) * c - 9 - b * b) * (c * c - 9 - b * b)) =
        32400 := by
      have := heq
      ring_nf at this ⊢
      exact this
    by_contra hcon
    have hge : (14 : ℤ) * b ≤ (b : ℤ) * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  constructor <;> omega

end OMA.X_mo_495186

open OMA.S_mo_495186 OMA.X_mo_495186 in
theorem OMA.solution : type_of% @OMA.S_mo_495186.main := by
  refine ⟨by unfold Good; decide, ?_, ?_⟩
  · intro a b c hG
    apply Nat.le_of_not_lt
    intro hlt
    have hG' := hG
    obtain ⟨ha, hb, hc, hcab, hob, heq⟩ := hG
    have h5 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
    rcases h5 with rfl | rfl | rfl | rfl | rfl
    · push_cast at heq; omega
    · push_cast at heq; omega
    · obtain ⟨h1, h2⟩ := bound3 b c hG'
      exact key3 b h1 c h2 hG'
    · push_cast at heq; omega
    · push_cast at heq; omega
  · intro b c hG
    obtain ⟨h1, h2⟩ := bound6 b c hG
    exact key6 b h1 c h2 hG
