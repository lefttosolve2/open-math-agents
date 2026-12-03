import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Erdos1206.erdos_1206.parts.i.R1.H2.R1.H1`

Lifts a dyadic family of ordered cube-Sidon subsets `A ⊆ Icc 1 (2 ^ m)` with `2 ^ m ≤ K * A.card`
to all horizons `N ≥ 1` with constant `2 * K`:
- for `N ≥ 1`, set `m = Nat.log 2 N`, so `2 ^ m ≤ N < 2 ^ (m + 1) = 2 * 2 ^ m`, giving
  `A ⊆ Icc 1 (2 ^ m) ⊆ Icc 1 N` and `N ≤ 2 * K * A.card`;
- symmetry-breaking on the pairs `(a, b)` and `(c, d)` reduces any equality `a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3`
  to the strictly ordered forbidden configuration `a < c ≤ d < b` by strict monotonicity of `x ↦ x ^ 3`.
-/

private lemma cube_le_cube {x y : ℕ} (h : x ≤ y) : x ^ 3 ≤ y ^ 3 := by
  rw [show x ^ 3 = x * (x * x) by ring, show y ^ 3 = y * (y * y) by ring]
  exact Nat.mul_le_mul h (Nat.mul_le_mul h h)

private lemma cube_lt_cube {x y : ℕ} (h : x < y) : x ^ 3 < y ^ 3 := by
  have hy : 0 < y := Nat.pos_of_ne_zero (by omega)
  have h1 : x * x ≤ y * y := Nat.mul_le_mul h.le h.le
  have h2 : x * (x * x) ≤ x * (y * y) := Nat.mul_le_mul_left x h1
  have h3 : x * (y * y) < y * (y * y) := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hy hy)
  rw [show x ^ 3 = x * (x * x) by ring, show y ^ 3 = y * (y * y) by ring]
  exact lt_of_le_of_lt h2 h3

private lemma ordered_cube_sidon
    {A : Finset ℕ}
    (hord : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a < c → c ≤ d → d < b → a ^ 3 + b ^ 3 ≠ c ^ 3 + d ^ 3)
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≤ b) (hcd : c ≤ d) (heq : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) :
    a = c ∧ b = d := by
  rcases lt_trichotomy a c with hac | rfl | hca
  · have hdb : d < b := by
      by_contra h
      have hbd : b ≤ d := Nat.le_of_not_lt h
      have h1 : a ^ 3 < c ^ 3 := cube_lt_cube hac
      have h2 : b ^ 3 ≤ d ^ 3 := cube_le_cube hbd
      omega
    exact False.elim (hord a ha b hb c hc d hd hac hcd hdb heq)
  · refine ⟨rfl, ?_⟩
    have hbd : b ^ 3 = d ^ 3 := by omega
    rcases lt_trichotomy b d with h1 | rfl | h2
    · have := cube_lt_cube h1
      omega
    · rfl
    · have := cube_lt_cube h2
      omega
  · have hbd : b < d := by
      by_contra h
      have hdb : d ≤ b := Nat.le_of_not_lt h
      have h1 : c ^ 3 < a ^ 3 := cube_lt_cube hca
      have h2 : d ^ 3 ≤ b ^ 3 := cube_le_cube hdb
      omega
    exact False.elim (hord c hc d hd a ha b hb hca hab hbd heq.symm)

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1.H1 := by
  rintro ⟨K, hK, hpow⟩
  refine ⟨2 * K, by omega, ?_⟩
  intro N hN
  let m : ℕ := Nat.log 2 N
  have hle : 2 ^ m ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hlt : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  obtain ⟨A, hAsub, hAsid, hAcard⟩ := hpow m
  refine ⟨A, ?_, ?_, ?_⟩
  · intro x hx
    have hx' := Finset.mem_Icc.mp (hAsub hx)
    exact Finset.mem_Icc.mpr ⟨hx'.1, hx'.2.trans hle⟩
  · intro a ha b hb c hc d hd heq
    rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · exact Or.inl (ordered_cube_sidon hAsid ha hb hc hd hab hcd heq)
    · have h := ordered_cube_sidon hAsid ha hb hd hc hab hdc (by rw [add_comm (d ^ 3)]; exact heq)
      exact Or.inr h
    · have h := ordered_cube_sidon hAsid hb ha hc hd hba hcd (by rw [add_comm (b ^ 3)]; exact heq)
      exact Or.inr ⟨h.2, h.1⟩
    · have h := ordered_cube_sidon hAsid hb ha hd hc hba hdc
        (by rw [add_comm (b ^ 3), add_comm (d ^ 3)]; exact heq)
      exact Or.inl ⟨h.2, h.1⟩
  · calc
      N ≤ 2 * 2 ^ m := by
        rw [pow_succ] at hlt
        omega
      _ ≤ 2 * (K * A.card) := Nat.mul_le_mul_left 2 hAcard
      _ = 2 * K * A.card := (Nat.mul_assoc 2 K A.card).symm
