import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3
import Mathlib

/-
The finite range uses three certificate families. The cyclic arrays are encoded
by two signs and independent rotation directions in each block. The five
Williamson-type cases use signed integer Gram matrices. The exceptional matrix
at order 214 is verified separately.
-/

namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3_H3_R1

open ButsonHadamardMatrix

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/03194914d81c3931f859dce4c7396ff7c3b2f8c3/reductions/ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R1.H2.R1.lean#L9-L58 (via LTS Wiki)
/-- The two real blocks of a doubled sign matrix give quaternary entries.
The real and imaginary row identities are exactly the two block Gram conditions. -/
private theorem of_blocks {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ)
    (signs : ∀ i j, (A i j = 1 ∨ A i j = -1) ∧ (B i j = 1 ∨ B i j = -1))
    (reGram : ∀ i k, (∑ j : Fin n, (A i j * A k j + B i j * B k j)) =
      if i = k then 2 * (n : ℤ) else 0)
    (imGram : ∀ i k, (∑ j : Fin n, (B i j * A k j - A i j * B k j)) = 0) :
    ∃ M, IsButsonHadamard (n := n) 4 M := by
  let phase (a b : ℤ) : ℂ := ⟨((a : ℝ) + b) / 2, ((b : ℝ) - a) / 2⟩
  have phase_root (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
      (phase a b) ^ 4 = 1 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rw [show phase 1 1 = 1 by apply Complex.ext <;> norm_num [phase]]
      norm_num
    · rw [show phase 1 (-1) = -Complex.I by apply Complex.ext <;> norm_num [phase]]
      simp [pow_succ]
    · rw [show phase (-1) 1 = Complex.I by apply Complex.ext <;> norm_num [phase]]
      exact Complex.I_pow_four
    · rw [show phase (-1) (-1) = -1 by apply Complex.ext <;> norm_num [phase]]
      norm_num
  have gram_re (a b c d : ℤ) :
      (phase a b * star (phase c d)).re = (((a * c + b * d : ℤ) : ℝ) / 2) := by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      phase, Int.cast_add, Int.cast_mul]
    ring
  have gram_im (a b c d : ℤ) :
      (phase a b * star (phase c d)).im = (((b * c - a * d : ℤ) : ℝ) / 2) := by
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      phase, Int.cast_sub, Int.cast_mul]
    ring
  let M : Matrix (Fin n) (Fin n) ℂ := fun i j => phase (A i j) (B i j)
  refine ⟨M, by decide, fun i j => phase_root _ _ (signs i j).1 (signs i j).2, ?_⟩
  ext i k
  change (∑ j, phase (A i j) (B i j) * star (phase (A k j) (B k j))) = _
  apply Complex.ext
  · simp only [Complex.re_sum, gram_re, ← Finset.sum_div, ← Int.cast_sum, reGram]
    by_cases hik : i = k
    · subst k
      simp [Matrix.smul_apply]
    · simp [Matrix.smul_apply, hik]
  · simp only [Complex.im_sum, gram_im, ← Finset.sum_div, ← Int.cast_sum, imGram]
    by_cases hik : i = k
    · subst k
      simp [Matrix.smul_apply]
    · simp [Matrix.smul_apply, hik]

private theorem of_product_blocks {m : ℕ}
    (A B : Matrix (Bool × Fin m) (Bool × Fin m) ℤ)
    (signs : ∀ i j, (A i j = 1 ∨ A i j = -1) ∧ (B i j = 1 ∨ B i j = -1))
    (reGram : ∀ i k, (∑ j, (A i j * A k j + B i j * B k j)) =
      if i = k then 2 * ((2 * m : ℕ) : ℤ) else 0)
    (imGram : ∀ i k, (∑ j, (B i j * A k j - A i j * B k j)) = 0) :
    ∃ M, IsButsonHadamard (n := 2 * m) 4 M := by
  let e : Fin (2 * m) ≃ Bool × Fin m := Fintype.equivOfCardEq (by simp)
  refine of_blocks (A.submatrix e e) (B.submatrix e e) (fun i j => signs (e i) (e j)) ?_ ?_
  · intro i k
    change (∑ j, (A (e i) (e j) * A (e k) (e j) + B (e i) (e j) * B (e k) (e j))) = _
    rw [Equiv.sum_comp e (fun j => A (e i) j * A (e k) j + B (e i) j * B (e k) j)]
    simpa only [e.injective.eq_iff] using reGram (e i) (e k)
  · intro i k
    change (∑ j, (B (e i) (e j) * A (e k) (e j) - A (e i) (e j) * B (e k) (e j))) = 0
    rw [Equiv.sum_comp e (fun j => B (e i) j * A (e k) j - A (e i) j * B (e k) j)]
    exact imGram (e i) (e k)

/-- Cyclic Szöllősi arrays specified by eight sign sequences and their rotation directions. -/
def H1 : Prop :=
  ∀ (m : ℕ) [NeZero m], m ∈ ({23, 29, 39, 43, 47, 59, 65, 67, 73, 93, 103, 113, 119, 127, 133, 151, 153, 163} : Finset ℕ) →
    ∃ (a : Bool → Bool → Bool → Fin m → ℤ) (forward : Bool → Bool → Bool → Bool),
      let block (s : Bool) (i j : Bool × Fin m) : ℤ :=
        a s i.1 j.1 (if forward s i.1 j.1 then j.2 + i.2 else j.2 - i.2)
      (∀ s r c j, a s r c j = 1 ∨ a s r c j = -1) ∧
      (∀ i k, (∑ j, (block false i j * block false k j + block true i j * block true k j)) =
        if i = k then 2 * ((2 * m : ℕ) : ℤ) else 0) ∧
      ∀ i k, (∑ j, (block true i j * block false k j - block false i j * block true k j)) = 0

/-- The signed-block Gram identities for the five Williamson-type orders. -/
def H2 : Prop :=
  ∀ m : ℕ, m ∈ ({81, 89, 101, 109, 149} : Finset ℕ) →
    ∃ A B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ,
      (∀ i j, (A i j = 1 ∨ A i j = -1) ∧ (B i j = 1 ∨ B i j = -1)) ∧
      (∀ i k, (∑ j, (A i j * A k j + B i j * B k j)) =
        if i = k then 2 * ((2 * m : ℕ) : ℤ) else 0) ∧
      ∀ i k, (∑ j, (B i j * A k j - A i j * B k j)) = 0

/-- The full quaternary certificate at order 214 does not require a cyclic presentation. -/
def H3 : Prop := ∃ M, IsButsonHadamard (n := 214) 4 M

theorem main : H1 → H2 → H3 →
    OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3.H3 := by
  intro h1 h2 h3 m hm
  have hclass : m ∈ ({23, 29, 39, 43, 47, 59, 65, 67, 73, 93, 103, 113, 119, 127, 133, 151, 153, 163} : Finset ℕ) ∨
      m ∈ ({81, 89, 101, 109, 149} : Finset ℕ) ∨ m = 107 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    tauto
  rcases hclass with hp | hw | rfl
  · let positive : NeZero m := ⟨by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      omega⟩
    obtain ⟨a, forward, ha, hr, hi⟩ := @h1 m positive hp
    let block (s : Bool) (i j : Bool × Fin m) : ℤ := by
      letI := positive
      exact a s i.1 j.1 (if forward s i.1 j.1 then j.2 + i.2 else j.2 - i.2)
    exact of_product_blocks (block false) (block true)
      (fun i j => ⟨ha false i.1 j.1 _, ha true i.1 j.1 _⟩) hr hi
  · obtain ⟨A, B, hs, hr, hi⟩ := h2 m hw
    exact of_blocks A B hs hr hi
  · exact h3

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3_H3_R1
