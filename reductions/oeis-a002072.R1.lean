import OMAStatements.S_oeis_a002072

-- Reduction oeis-a002072.R1 of A002072.
-- Credit: @para1lel

namespace OMA.R_oeis_a002072_R1

open OMA.S_oeis_a002072 (a)

/-- A positive smooth consecutive pair gives a Pell solution with smooth squarefree part. -/
theorem pell_of_pair {B k : ℕ} (hk : 0 < k)
    (hs : ∀ p : ℕ, p.Prime → (p ∣ k ∨ p ∣ k + 1) → p ≤ B) :
    ∃ d y : ℕ, 1 < d ∧ 0 < y ∧ Squarefree d ∧
      (∀ p : ℕ, p.Prime → (p ∣ d ∨ p ∣ y) → p ≤ B) ∧
        (2 * k + 1) ^ 2 = 4 * d * y ^ 2 + 1 := by
  obtain ⟨d, y, hd, hy, heq, hsq⟩ := Nat.sq_mul_squarefree_of_pos
    (show 0 < k * (k + 1) by positivity)
  have hd1 : 1 < d := by
    by_contra! hh
    have h1 : d = 1 := by omega
    rw [h1, mul_one] at heq
    have hL : k ^ 2 < y ^ 2 := by nlinarith
    have hU : y ^ 2 < (k + 1) ^ 2 := by nlinarith
    have hky : k < y := by
      by_contra! h
      exact (not_le_of_gt hL) (Nat.pow_le_pow_left h 2)
    have hyk : y < k + 1 := by
      by_contra! h
      exact (not_le_of_gt hU) (Nat.pow_le_pow_left h 2)
    omega
  refine ⟨d, y, hd1, hy, hsq, ?_, ?_⟩
  · intro p hp hpdy
    have hprod : p ∣ k * (k + 1) := by
      rw [← heq]
      rcases hpdy with hdvd | hdvd
      · exact dvd_mul_of_dvd_right hdvd _
      · exact dvd_mul_of_dvd_left (hdvd.trans (by rw [pow_two]; exact dvd_mul_right _ _)) _
    exact hs p hp (hp.dvd_mul.mp hprod)
  · calc
      (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      _ = 4 * d * y ^ 2 + 1 := by rw [← heq]; ring

/-- An odd Pell solution with smooth parameter and ordinate gives a smooth consecutive pair. -/
theorem pair_of_pell {B d x y : ℕ} (hx : Odd x)
    (hS : ∀ p : ℕ, p.Prime → (p ∣ d ∨ p ∣ y) → p ≤ B)
    (hP : x ^ 2 = 4 * d * y ^ 2 + 1) :
    ∀ p : ℕ, p.Prime → (p ∣ x / 2 ∨ p ∣ x / 2 + 1) → p ≤ B := by
  have hodd : x = 2 * (x / 2) + 1 := by
    obtain ⟨t, ht⟩ := hx
    omega
  have hprod : x / 2 * (x / 2 + 1) = d * y ^ 2 := by
    have he : x ^ 2 = 4 * (x / 2 * (x / 2 + 1)) + 1 := by
      conv_lhs => rw [hodd]
      ring
    nlinarith
  intro p hp hdiv
  have hdv : p ∣ d * y ^ 2 := by
    rw [← hprod]
    exact hdiv.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
  exact hS p hp ((hp.dvd_mul.mp hdv).imp id hp.dvd_of_dvd_pow)

/-- Bound the smooth Pell solutions whose squarefree parameter is even. -/
def H1 : Prop := ∀ n d x y : ℕ, 1 ≤ n → n ≠ 4 → 1 < d → Squarefree d → Even d →
  Odd x → 0 < y →
  (∀ p : ℕ, p.Prime → (p ∣ d ∨ p ∣ y) → p ≤ Nat.nth Nat.Prime (n - 1)) →
  x ^ 2 = 4 * d * y ^ 2 + 1 → n * (x / 2) < 10 ^ n

/-- Bound the smooth Pell solutions whose squarefree parameter is odd. -/
def H2 : Prop := ∀ n d x y : ℕ, 1 ≤ n → n ≠ 4 → 1 < d → Squarefree d → Odd d →
  Odd x → 0 < y →
  (∀ p : ℕ, p.Prime → (p ∣ d ∨ p ∣ y) → p ≤ Nat.nth Nat.Prime (n - 1)) →
  x ^ 2 = 4 * d * y ^ 2 + 1 → n * (x / 2) < 10 ^ n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002072.main := by
  intro h₁ h₂ n hn h4
  let cutoff := (10 ^ n - 1) / n
  let C : Set ℕ := {m | ∀ k > m, ∃ p : ℕ, p.Prime ∧ Nat.nth Nat.Prime (n - 1) < p ∧
    (p ∣ k ∨ p ∣ k + 1)}
  have hC : cutoff ∈ C := by
    intro k hk
    by_contra! hnone
    have hk0 : 0 < k := (Nat.zero_le cutoff).trans_lt hk
    have hs (p : ℕ) (hp : p.Prime) (hd : p ∣ k ∨ p ∣ k + 1) : p ≤ Nat.nth Nat.Prime (n - 1) := by
      exact le_of_not_gt (fun h => hd.elim (hnone p hp h).1 (hnone p hp h).2)
    obtain ⟨d, y, hd, hy, hsq, hS, hP⟩ := pell_of_pair hk0 hs
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hbound : n * ((2 * k + 1) / 2) < 10 ^ n := by
      rcases Nat.even_or_odd d with he | ho
      · exact h₁ n d _ y hn h4 hd hsq he hodd hy hS hP
      · exact h₂ n d _ y hn h4 hd hsq ho hodd hy hS hP
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv] at hbound
    have hle : k ≤ cutoff := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
    exact (not_le_of_gt hk) hle
  have ha : a n ≤ cutoff := Nat.sInf_le hC
  have hmult := Nat.mul_le_mul_left n ha
  have hcut : n * cutoff ≤ 10 ^ n - 1 := by
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have hpos : 0 < (10 : ℕ) ^ n := by positivity
  omega

/-- A uniform bound on the smooth pairs implies both Pell bounds. -/
theorem conditions_of_pair_bound
    (h : ∀ n k : ℕ, 1 ≤ n → n ≠ 4 →
      (∀ p : ℕ, p.Prime → (p ∣ k ∨ p ∣ k + 1) → p ≤ Nat.nth Nat.Prime (n - 1)) →
      n * k < 10 ^ n) : H1 ∧ H2 := by
  constructor <;> intro n d x y hn h4 _ _ _ hx _ hS hP <;>
    exact h n (x / 2) hn h4 (pair_of_pell hx hS hP)

/-- When a cutoff exists, the exact conjecture bounds every smooth Pell solution. -/
theorem conditions_of_target (h : type_of% @OMA.S_oeis_a002072.main)
    (hcut : ∀ n : ℕ, 1 ≤ n → n ≠ 4 → ∃ m : ℕ, ∀ k > m,
      ∃ p : ℕ, p.Prime ∧ Nat.nth Nat.Prime (n - 1) < p ∧ (p ∣ k ∨ p ∣ k + 1)) :
    H1 ∧ H2 := by
  apply conditions_of_pair_bound
  intro n k hn h4 hs
  let C : Set ℕ := {m | ∀ j > m, ∃ p : ℕ, p.Prime ∧ Nat.nth Nat.Prime (n - 1) < p ∧
    (p ∣ j ∨ p ∣ j + 1)}
  have hC : C.Nonempty := hcut n hn h4
  have ha : a n ∈ C := Nat.sInf_mem hC
  have hk : k ≤ a n := by
    by_contra! hk
    obtain ⟨p, hp, hgt, hd⟩ := ha k hk
    exact (not_le_of_gt hgt) (hs p hp hd)
  exact (Nat.mul_le_mul_left n hk).trans_lt (h n hn h4)

end OMA.R_oeis_a002072_R1
