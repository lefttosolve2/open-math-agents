import OMAStatements.S_oeis_a086711
import Mathlib

-- Credit: @para1lel

namespace OMA.R_oeis_a086711_R1

private abbrev factorSum (n : ℕ) : ℕ := n.primeFactorsList.sum

private theorem factor_sum_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    factorSum (m * n) = factorSum m + factorSum n := by
  exact (Nat.perm_primeFactorsList_mul hm hn).sum_eq.trans List.sum_append

private theorem factor_sum_two_pow (j : ℕ) : factorSum (2 ^ j) = 2 * j := by
  unfold factorSum
  rw [Nat.prime_two.primeFactorsList_pow, List.sum_replicate, nsmul_eq_mul, Nat.mul_comm]
  rfl

private theorem factor_sum_scaled (j : ℕ) {a : ℕ} (ha : 0 < a) :
    factorSum (2 ^ j * a) = 2 * j + factorSum a := by
  rw [factor_sum_mul (by positivity) ha.ne', factor_sum_two_pow]

private theorem list_sum_le_prod (l : List ℕ) (h : ∀ x ∈ l, 2 ≤ x) : l.sum ≤ l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ l, 2 ≤ y := fun y hy => h y (by simp [hy])
    have hsum := ih ht
    cases l with
    | nil => simp
    | cons y l =>
      have hy := ht y (by simp)
      have hpos : 0 < l.prod := List.prod_pos fun z hz => by have := ht z (by simp [hz]); omega
      have hprod : 2 ≤ (y :: l).prod := by
        simp only [List.prod_cons]
        have := Nat.mul_le_mul hy (show 1 ≤ l.prod by omega)
        simpa using this
      have hm : x + (y :: l).prod ≤ x * (y :: l).prod := by
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hx
        obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hprod
        rw [hv]
        nlinarith [Nat.zero_le (u * v)]
      exact (Nat.add_le_add_left hsum x).trans hm

private theorem factor_sum_le {a : ℕ} (ha : 0 < a) : factorSum a ≤ a := by
  conv_rhs => rw [← Nat.prod_primeFactorsList ha.ne']
  exact list_sum_le_prod _ fun x hx => (Nat.prime_of_mem_primeFactorsList hx).two_le

private theorem list_odd_sum (l : List ℕ) (h : ∀ x ∈ l, Odd x) : l.sum % 2 = l.length % 2 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨j, hj⟩ := h x (by simp)
    have hl := ih fun y hy => h y (by simp [hy])
    simp only [List.sum_cons, List.length_cons]
    omega

private theorem odd_factor_sum_parity {a : ℕ} (ha : Odd a) :
    factorSum a % 2 = a.primeFactorsList.length % 2 := by
  apply list_odd_sum
  intro q hq
  have hd := Nat.dvd_of_mem_primeFactorsList hq
  rcases (Nat.prime_of_mem_primeFactorsList hq).eq_two_or_odd' with he | ho
  · subst q
    obtain ⟨x, hx⟩ := hd
    obtain ⟨y, hy⟩ := ha
    omega
  · exact ho

private theorem large_power (j : ℕ) (hj : 4 ≤ j) : 2 * j + 3 ≤ 2 ^ j := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show 4 + (r + 1) = (4 + r) + 1 by omega, pow_succ]
    have h := ih (by omega)
    omega

private theorem odd_part_gap {j a b : ℕ} (hj : 0 < j) (ha : Odd a)
    (hlarge : 16 < 2 * (2 ^ j * a)) (hrel : 2 ^ j * a ≤ b + 1) :
    a + 2 * j < b := by
  obtain ⟨r, hr⟩ := ha
  by_cases hsmall : j ≤ 3
  · interval_cases j <;> norm_num at hlarge hrel ⊢ <;> omega
  · have hm := Nat.mul_le_mul_right a (large_power j (by omega))
    rw [show 2 * j + 3 = (2 * j + 2) + 1 by omega, Nat.add_mul, one_mul] at hm
    have hpos : 1 ≤ a := by omega
    have hm' := Nat.mul_le_mul_left (2 * j + 2) hpos
    rw [mul_one] at hm'
    omega

/-- For large prime candidates the neighbor with smaller 2-adic order has composite odd part. -/
theorem odd_part_restrictions {j a b : ℕ} (hj : 0 < j) (ha : Odd a) (hb : Odd b)
    (hlarge : 16 < 2 * (2 ^ j * a)) (hrel : 2 ^ j * a ≤ b + 1)
    (hs : factorSum b = 2 * j + factorSum a) :
    1 < b ∧ ¬ b.Prime ∧ a.primeFactorsList.length % 2 = b.primeFactorsList.length % 2 := by
  have ha₀ : 0 < a := by obtain ⟨r, hr⟩ := ha; omega
  have hgap := odd_part_gap hj ha hlarge hrel
  refine ⟨by omega, ?_, ?_⟩
  · intro hp
    have hsum := factor_sum_le ha₀
    have hb' : factorSum b = b := by simp [factorSum, Nat.primeFactorsList_prime hp]
    omega
  · have h₁ := odd_factor_sum_parity ha
    have h₂ := odd_factor_sum_parity hb
    omega

private theorem high_left {p : ℕ} (hp₁ : 17 < p) (hr : p % 4 = 1)
    (hs : factorSum (p - 1) = factorSum (p + 1)) :
    ∃ j a b : ℕ, 0 < j ∧ Odd a ∧ Odd b ∧ 1 < b ∧ ¬ b.Prime ∧
      p = 2 * (2 ^ j * a) + 1 ∧ b = 2 ^ j * a + 1 ∧
      factorSum b = 2 * j + factorSum a := by
  let m := (p - 1) / 2
  have hm : p - 1 = 2 * m := by dsimp [m]; omega
  have hm₀ : m ≠ 0 := by omega
  obtain ⟨j, a, ha, he⟩ := Nat.exists_eq_two_pow_mul_odd hm₀
  have hj : 0 < j := by
    by_contra! hz
    have hz' : j = 0 := by omega
    subst j
    simp at he
    obtain ⟨r, hr'⟩ := ha
    dsimp [m] at he
    omega
  have ha₀ : 0 < a := by obtain ⟨r, hr'⟩ := ha; omega
  let b := m + 1
  have hb : Odd b := ⟨m / 2, by dsimp [b, m]; omega⟩
  have hb₀ : 0 < b := by dsimp [b]; omega
  have h₁ : p - 1 = 2 ^ (j + 1) * a := by rw [hm, he, pow_succ]; ring
  have h₂ : p + 1 = 2 ^ 1 * b := by simp [b]; omega
  rw [h₁, h₂, factor_sum_scaled _ ha₀, factor_sum_scaled _ hb₀] at hs
  have hs' : factorSum b = 2 * j + factorSum a := by omega
  have hlarge : 16 < 2 * (2 ^ j * a) := by omega
  have hrel : 2 ^ j * a ≤ b + 1 := by dsimp [b]; omega
  obtain ⟨hb₁, hbn, _⟩ := odd_part_restrictions hj ha hb hlarge hrel hs'
  exact ⟨j, a, b, hj, ha, hb, hb₁, hbn, by omega, by dsimp [b]; omega, hs'⟩

private theorem high_right {p : ℕ} (hp₁ : 17 < p) (hr : p % 4 = 3)
    (hs : factorSum (p - 1) = factorSum (p + 1)) :
    ∃ j a b : ℕ, 0 < j ∧ Odd a ∧ Odd b ∧ 1 < b ∧ ¬ b.Prime ∧
      p = 2 * (2 ^ j * a) - 1 ∧ b + 1 = 2 ^ j * a ∧
      factorSum b = 2 * j + factorSum a := by
  let m := (p + 1) / 2
  have hm : p + 1 = 2 * m := by dsimp [m]; omega
  have hm₀ : m ≠ 0 := by omega
  obtain ⟨j, a, ha, he⟩ := Nat.exists_eq_two_pow_mul_odd hm₀
  have hj : 0 < j := by
    by_contra! hz
    have hz' : j = 0 := by omega
    subst j
    simp at he
    obtain ⟨r, hr'⟩ := ha
    dsimp [m] at he
    omega
  have ha₀ : 0 < a := by obtain ⟨r, hr'⟩ := ha; omega
  let b := m - 1
  have hb : Odd b := ⟨m / 2 - 1, by dsimp [b, m]; omega⟩
  have hb₀ : 0 < b := by dsimp [b]; omega
  have h₁ : p + 1 = 2 ^ (j + 1) * a := by rw [hm, he, pow_succ]; ring
  have h₂ : p - 1 = 2 ^ 1 * b := by simp [b]; omega
  rw [h₁, h₂, factor_sum_scaled _ ha₀, factor_sum_scaled _ hb₀] at hs
  have hs' : factorSum b = 2 * j + factorSum a := by omega
  have hlarge : 16 < 2 * (2 ^ j * a) := by omega
  have hrel : 2 ^ j * a ≤ b + 1 := by dsimp [b]; omega
  obtain ⟨hb₁, hbn, _⟩ := odd_part_restrictions hj ha hb hlarge hrel hs'
  exact ⟨j, a, b, hj, ha, hb, hb₁, hbn, by omega, by dsimp [b]; omega, hs'⟩

private theorem equal_sums_of_odd_parts {p j a b : ℕ} (ha : Odd a) (hb : Odd b)
    (h : (p - 1 = 2 ^ (j + 1) * a ∧ p + 1 = 2 * b) ∨
      (p + 1 = 2 ^ (j + 1) * a ∧ p - 1 = 2 * b))
    (hs : factorSum b = 2 * j + factorSum a) : factorSum (p - 1) = factorSum (p + 1) := by
  have ha₀ : 0 < a := by obtain ⟨r, hr⟩ := ha; omega
  have hb₀ : 0 < b := by obtain ⟨r, hr⟩ := hb; omega
  have h₁ := factor_sum_scaled (j + 1) ha₀
  have h₂ := factor_sum_scaled 1 hb₀
  norm_num at h₂
  rcases h with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> rw [h₃, h₄] <;> omega

/-- The first three terms, with the complete initial range through 63 certified. -/
theorem initial_terms (p : ℕ) (hp : p < 64) :
    p.Prime ∧ factorSum (p - 1) = factorSum (p + 1) ↔ p = 11 ∨ p = 17 ∨ p = 31 := by
  have h : ∀ i : Fin 64,
      i.val.Prime ∧ factorSum (i.val - 1) = factorSum (i.val + 1) ↔
      i.val = 11 ∨ i.val = 17 ∨ i.val = 31 := by
    unfold factorSum
    decide +kernel
  exact h ⟨p, hp⟩

/-- Unbounded primes with the higher 2-adic order on the left. -/
def H1 : Prop := ∀ bound : ℕ, ∃ j a b : ℕ, 0 < j ∧ Odd a ∧ Odd b ∧ 1 < b ∧ ¬ b.Prime ∧
  let p := 2 * (2 ^ j * a) + 1
  bound < p ∧ p.Prime ∧ b = 2 ^ j * a + 1 ∧ b.primeFactorsList.sum = 2 * j + a.primeFactorsList.sum

/-- Unbounded primes with the higher 2-adic order on the right. -/
def H2 : Prop := ∀ bound : ℕ, ∃ j a b : ℕ, 0 < j ∧ Odd a ∧ Odd b ∧ 1 < b ∧ ¬ b.Prime ∧
  let p := 2 * (2 ^ j * a) - 1
  bound < p ∧ p.Prime ∧ b + 1 = 2 ^ j * a ∧ b.primeFactorsList.sum = 2 * j + a.primeFactorsList.sum

theorem left_sufficient : H1 → type_of% @OMA.S_oeis_a086711.main := by
  intro h1
  apply Set.infinite_iff_exists_gt.2
  intro n
  obtain ⟨j, a, b, hj, ha, hb, _, _, hn, hp, he, hs⟩ := h1 n
  let p := 2 * (2 ^ j * a) + 1
  have hpow : 2 ^ (j + 1) * a = 2 * (2 ^ j * a) := by rw [pow_succ]; ring
  have h₁ : p - 1 = 2 ^ (j + 1) * a := by dsimp [p]; omega
  have h₂ : p + 1 = 2 * b := by dsimp [p]; omega
  exact ⟨p, ⟨hp, equal_sums_of_odd_parts ha hb (Or.inl ⟨h₁, h₂⟩) hs⟩, hn⟩

/-- The two normalized prime-families cover exactly the unboundedness question. -/
theorem residual_iff : (type_of% @OMA.S_oeis_a086711.main) ↔ H1 ∨ H2 := by
  let left : Set ℕ := {p | p.Prime ∧ factorSum (p - 1) = factorSum (p + 1) ∧ p % 4 = 1}
  let right : Set ℕ := {p | p.Prime ∧ factorSum (p - 1) = factorSum (p + 1) ∧ p % 4 = 3}
  constructor
  · intro h
    have hinf : (left ∪ right).Infinite := by
      apply Set.infinite_iff_exists_gt.2
      intro n
      obtain ⟨p, ⟨hp, hs⟩, hl⟩ := Set.infinite_iff_exists_gt.1 h (max n 17)
      have h₁ : n < p := lt_of_le_of_lt (le_max_left _ _) hl
      have h₂ : 17 < p := lt_of_le_of_lt (le_max_right _ _) hl
      have ho := hp.eq_two_or_odd.resolve_left (by omega)
      have hr : p % 4 = 1 ∨ p % 4 = 3 := by omega
      exact ⟨p, hr.elim (fun hr' => Or.inl ⟨hp, hs, hr'⟩) (fun hr' => Or.inr ⟨hp, hs, hr'⟩), h₁⟩
    rcases Set.infinite_union.1 hinf with hl | hr
    · left
      intro n
      obtain ⟨p, ⟨hp, hs, hm⟩, h⟩ := Set.infinite_iff_exists_gt.1 hl (max n 17)
      obtain ⟨j, a, b, hj, ha, hb, hb₁, hbn, he, hrel, hs'⟩ :=
        high_left (lt_of_le_of_lt (le_max_right _ _) h) hm hs
      exact ⟨j, a, b, hj, ha, hb, hb₁, hbn, he ▸ lt_of_le_of_lt (le_max_left _ _) h,
        he ▸ hp, hrel, hs'⟩
    · right
      intro n
      obtain ⟨p, ⟨hp, hs, hm⟩, h⟩ := Set.infinite_iff_exists_gt.1 hr (max n 17)
      obtain ⟨j, a, b, hj, ha, hb, hb₁, hbn, he, hrel, hs'⟩ :=
        high_right (lt_of_le_of_lt (le_max_right _ _) h) hm hs
      exact ⟨j, a, b, hj, ha, hb, hb₁, hbn, he ▸ lt_of_le_of_lt (le_max_left _ _) h,
        he ▸ hp, hrel, hs'⟩
  · rintro (h | h)
    · exact left_sufficient h
    · apply Set.infinite_iff_exists_gt.2
      intro n
      obtain ⟨j, a, b, hj, ha, hb, hb₁, _, hn, hp, he, hs⟩ := h n
      let p := 2 * (2 ^ j * a) - 1
      have hpow : 2 ^ (j + 1) * a = 2 * (2 ^ j * a) := by rw [pow_succ]; ring
      have h₁ : p + 1 = 2 ^ (j + 1) * a := by dsimp [p]; omega
      have h₂ : p - 1 = 2 * b := by dsimp [p]; omega
      exact ⟨p, ⟨hp, equal_sums_of_odd_parts ha hb (Or.inr ⟨h₁, h₂⟩) hs⟩, hn⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086711.main := by
  intro h _
  exact left_sufficient h

end OMA.R_oeis_a086711_R1
