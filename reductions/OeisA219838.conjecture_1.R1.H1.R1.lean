import OMAReductions.R_OeisA219838_conjecture_1_R1

/-!
Reduction `OeisA219838.conjecture_1.R1.H1.R1` of step `OeisA219838.conjecture_1.R1.H1`.
Credit: @para1lel.

Certified witnesses through 513 leave three ranges, one for each residue modulo 3.
-/

namespace OMA.R_OeisA219838_conjecture_1_R1_H1_R1

private def value (n x : ℕ) : ℕ :=
  let t := x * (n - x)
  t ^ 2 + t + 1

private theorem positive_of_witness {n x : ℕ} (hx : 1 ≤ x) (hb : x ≤ n / 2)
    (hp : (value n x).Prime) : 0 < OeisA219838.a n := by
  unfold OeisA219838.a
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx, hb⟩, hp⟩⟩

local instance (n : ℕ) : Decidable n.Prime := Nat.decidablePrime' n

private def verify : ℕ → List ℕ → Bool
  | _, [] => true
  | n, x :: xs =>
    decide (1 ≤ x ∧ x ≤ n / 2 ∧ (value n x).Prime) && verify (n + 1) xs

private theorem verify_spec {xs : List ℕ} {start n : ℕ} (h : verify start xs = true)
    (hb : start ≤ n) (he : n < start + xs.length) : 0 < OeisA219838.a n := by
  induction xs generalizing start with
  | nil => simp at he; omega
  | cons x xs ih =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases en : n = start
    · subst n
      exact positive_of_witness h.1.1 h.1.2.1 h.1.2.2
    · simp only [List.length_cons] at he
      exact ih h.2 (by omega) (by omega)

private def witnesses₂ : List ℕ := [
  1, 1, 1, 2, 1, 1, 2, 1, 3, 3, 2, 1, 2, 1, 1, 6, 1, 6, 5, 1, 1, 5, 4, 1, 3, 2, 1, 2, 7, 6, 8, 2,
  1, 2, 3, 16, 3, 1, 3, 2, 1, 19, 8, 4, 4, 2, 4, 3, 3, 1, 3, 3, 3, 1, 11, 2, 1, 3, 1, 7, 6, 1, 6, 8,
  3, 1, 9, 6, 1, 2, 1, 6, 17, 6, 1, 2, 1, 1, 3, 1, 6, 2, 2, 3, 2, 4, 4, 9, 1, 1, 5, 22, 7, 8, 2, 9,
  2, 2, 1, 11, 1, 6, 5, 2, 1, 8, 4, 10, 5, 1, 1, 5, 11, 3, 8, 3, 1, 3, 1, 7, 3, 4, 7, 2, 3, 6, 8, 3]

private def witnesses₁₃₀ : List ℕ := [
  3, 9, 1, 6, 6, 2, 10, 3, 2, 1, 12, 2, 1, 14, 1, 3, 2, 2, 1, 5, 4, 1, 3, 7, 1, 3, 1, 4, 8, 2, 4, 11,
  1, 1, 18, 1, 3, 8, 1, 1, 2, 4, 10, 2, 1, 9, 2, 1, 3, 11, 3, 9, 3, 3, 4, 6, 4, 7, 5, 1, 1, 2, 3, 1,
  9, 1, 3, 3, 2, 25, 8, 2, 4, 2, 1, 7, 3, 1, 13, 2, 1, 3, 8, 4, 7, 2, 1, 3, 5, 1, 4, 14, 7, 13, 6, 6,
  12, 14, 7, 12, 2, 5, 1, 8, 4, 3, 6, 1, 6, 8, 2, 24, 11, 3, 4, 3, 1, 1, 3, 10, 7, 5, 2, 10, 9, 6, 18, 3]

private def witnesses₂₅₈ : List ℕ := [
  2, 3, 5, 2, 6, 15, 5, 7, 6, 1, 19, 3, 3, 6, 2, 1, 9, 8, 3, 4, 3, 1, 1, 5, 2, 4, 17, 2, 9, 20, 1, 1,
  11, 1, 6, 2, 1, 7, 11, 6, 15, 12, 5, 3, 3, 4, 4, 11, 5, 6, 2, 3, 1, 14, 3, 7, 2, 1, 7, 5, 4, 4, 14, 16,
  4, 2, 2, 13, 3, 9, 6, 5, 1, 4, 3, 1, 3, 5, 2, 1, 5, 4, 3, 6, 4, 1, 5, 1, 3, 15, 7, 1, 2, 12, 1, 11,
  7, 9, 15, 7, 1, 5, 7, 3, 2, 6, 4, 2, 2, 3, 11, 3, 1, 12, 3, 7, 18, 3, 42, 12, 3, 1, 9, 7, 1, 2, 1, 3]

private def witnesses₃₈₆ : List ℕ := [
  2, 11, 4, 8, 12, 4, 12, 1, 4, 11, 1, 3, 2, 1, 3, 2, 4, 1, 17, 1, 1, 5, 2, 4, 3, 2, 4, 3, 7, 1, 18, 1,
  13, 6, 2, 3, 5, 3, 3, 2, 5, 1, 3, 4, 3, 14, 2, 4, 2, 1, 1, 24, 14, 3, 6, 2, 3, 14, 3, 10, 5, 2, 1, 2,
  7, 4, 18, 6, 1, 8, 1, 1, 3, 8, 19, 2, 2, 3, 11, 3, 4, 3, 25, 7, 3, 9, 7, 8, 5, 6, 8, 1, 7, 14, 11, 3,
  2, 3, 3, 9, 3, 4, 9, 2, 1, 5, 4, 4, 3, 5, 1, 2, 2, 7, 20, 1, 9, 2, 4, 13, 9, 18, 3, 20, 2, 6, 2, 1]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem positive_through_513 (n : ℕ) (hn : 1 < n) (hb : n ≤ 513) : 0 < OeisA219838.a n := by
  by_cases h₂ : n < 130
  · exact verify_spec (show verify 2 witnesses₂ = true by decide +kernel) hn h₂
  by_cases h₁₃₀ : n < 258
  · exact verify_spec (show verify 130 witnesses₁₃₀ = true by decide +kernel) (by omega) h₁₃₀
  by_cases h₂₅₈ : n < 386
  · exact verify_spec (show verify 258 witnesses₂₅₈ = true by decide +kernel) (by omega) h₂₅₈
  exact verify_spec (show verify 386 witnesses₃₈₆ = true by decide +kernel) (by omega)
    (show n < 514 by omega)

private theorem product_residue {n x : ℕ} (hn : 513 < n) (hx : 1 ≤ x) (hb : x ≤ n / 2)
    (hp : (value n x).Prime) : x * (n - x) % 3 ≠ 1 := by
  intro hr
  let t := x * (n - x)
  change t % 3 = 1 at hr
  have ht : 2 ≤ t := by
    have hmul := Nat.mul_le_mul_right (n - x) hx
    unfold t
    omega
  have hmod : (t ^ 2 + t + 1) % 3 = 0 := by
    rw [Nat.add_mod (t ^ 2 + t), Nat.add_mod (t ^ 2), Nat.pow_mod t 2 3, hr]
  have hd : 3 ∣ value n x := Nat.dvd_of_mod_eq_zero hmod
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · omega
  · change 3 = t ^ 2 + t + 1 at h
    omega

/-- The modulo-three search discards only partitions that give composite values. -/
theorem witness_residues {n x : ℕ} (hn : 513 < n) (hx : 1 ≤ x) (hb : x ≤ n / 2)
    (hp : ((x * (n - x)) ^ 2 + x * (n - x) + 1).Prime) :
    (n % 3 = 1 → x % 3 ≠ 2) ∧ (n % 3 = 2 → x % 3 ≠ 1) := by
  have hsum : (x % 3 + (n - x) % 3) % 3 = n % 3 := by
    rw [← Nat.add_mod, Nat.add_sub_of_le (by omega : x ≤ n)]
  have ht := product_residue hn hx hb hp
  constructor
  · intro hr hxr
    have hyr : (n - x) % 3 = 2 := by omega
    exact ht (by rw [Nat.mul_mod, hxr, hyr])
  · intro hr hxr
    have hyr : (n - x) % 3 = 1 := by omega
    exact ht (by rw [Nat.mul_mod, hxr, hyr])

/-- For multiples of three, every partition passes the modulo-three filter. -/
def H1 : Prop := ∀ n : ℕ, 513 < n → n ≤ 100000000 → n % 3 = 0 →
  ∃ x : ℕ, 1 ≤ x ∧ x ≤ n / 2 ∧ ((x * (n - x)) ^ 2 + x * (n - x) + 1).Prime

/-- For totals congruent to one, exclude parts congruent to two modulo three. -/
def H2 : Prop := ∀ n : ℕ, 513 < n → n ≤ 100000000 → n % 3 = 1 →
  ∃ x : ℕ, 1 ≤ x ∧ x ≤ n / 2 ∧ x % 3 ≠ 2 ∧ ((x * (n - x)) ^ 2 + x * (n - x) + 1).Prime

/-- For totals congruent to two, exclude parts congruent to one modulo three. -/
def H3 : Prop := ∀ n : ℕ, 513 < n → n ≤ 100000000 → n % 3 = 2 →
  ∃ x : ℕ, 1 ≤ x ∧ x ≤ n / 2 ∧ x % 3 ≠ 1 ∧ ((x * (n - x)) ^ 2 + x * (n - x) + 1).Prime

theorem main : H1 → H2 → H3 → OMA.R_OeisA219838_conjecture_1_R1.H1 := by
  intro h₀ h₁ h₂ n hn hbound
  by_cases hb : n ≤ 513
  · exact positive_through_513 n hn hb
  have htail : 513 < n := by omega
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with hr | hr | hr
  · obtain ⟨x, hx, hhalf, hp⟩ := h₀ n htail hbound hr
    exact positive_of_witness hx hhalf hp
  · obtain ⟨x, hx, hhalf, _, hp⟩ := h₁ n htail hbound hr
    exact positive_of_witness hx hhalf hp
  · obtain ⟨x, hx, hhalf, _, hp⟩ := h₂ n htail hbound hr
    exact positive_of_witness hx hhalf hp

end OMA.R_OeisA219838_conjecture_1_R1_H1_R1
