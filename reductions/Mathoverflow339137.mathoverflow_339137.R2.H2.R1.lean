import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R2

/- A nonbinary product factor must first become fractional at the same index as
   its partner. Orient the pair by the smaller coefficient at that index. -/

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R2_H2_R1

open Mathoverflow339137 Polynomial
open scoped Polynomial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/708d1d01a6e78cb3e3da08160b33af0f233e016f/reductions/Mathoverflow339137.mathoverflow_339137.R2.lean#L739-L743
private theorem digit {P : ℝ[X]} (binary : IsZeroOne P) (n : ℕ) :
    P.coeff n = 0 ∨ P.coeff n = 1 := by
  by_cases zero : P.coeff n = 0
  · exact Or.inl zero
  · exact Or.inr (Finset.mem_singleton.mp (binary (coeff_mem_coeffs zero)))

private theorem binary_of_digits {P : ℝ[X]} (all : ∀ n, P.coeff n = 0 ∨ P.coeff n = 1) :
    IsZeroOne P := by
  intro a ha
  obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp ha
  exact Finset.mem_singleton.mpr ((all n).resolve_left (mem_support_iff.mp hn))

private def convolution (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.HasAntidiagonal.antidiagonal k).erase (0, k)).erase (k, 0)

private theorem middle_indices {k : ℕ} {t : ℕ × ℕ}
    (ht : t ∈ convolution k) : t.1 + t.2 = k ∧ 0 < t.1 ∧ 0 < t.2 := by
  rcases t with ⟨i, j⟩
  obtain ⟨hne₂, ht⟩ := Finset.mem_erase.mp ht
  obtain ⟨hne₁, ht⟩ := Finset.mem_erase.mp ht
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
  refine ⟨hsum, Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_⟩
  · intro hi
    change i = 0 at hi
    subst i
    have hj : j = k := by simpa using hsum
    exact hne₁ (by subst j; rfl)
  · intro hj
    change j = 0 at hj
    subst j
    have hi : i = k := by simpa using hsum
    exact hne₂ (by subst i; rfl)

private theorem coeff_split {P Q : ℝ[X]} {k : ℕ} (hk : 0 < k)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) :
    (P * Q).coeff k = P.coeff k + Q.coeff k +
      ∑ t ∈ convolution k, P.coeff t.1 * Q.coeff t.2 := by
  let f (t : ℕ × ℕ) := P.coeff t.1 * Q.coeff t.2
  have h₁ : (0, k) ∈ Finset.HasAntidiagonal.antidiagonal k := by
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)
  have h₂ : (k, 0) ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k) := by
    exact Finset.mem_erase.mpr ⟨fun eq => (Nat.ne_of_gt hk) (congrArg Prod.fst eq),
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)⟩
  have s₁ := Finset.sum_erase_add _ f h₁
  have s₂ := Finset.sum_erase_add _ f h₂
  rw [coeff_mul]
  change _ = _ + ∑ t ∈ convolution k, f t
  rw [← s₁, ← s₂]
  dsimp [f, convolution]
  rw [p0, q0, one_mul, mul_one]
  ring

private def FirstFractional (P Q : ℝ[X]) (k : ℕ) : Prop :=
  0 < k ∧ k < P.natDegree ∧ k < Q.natDegree ∧
  (∀ i < k, P.coeff i = 0 ∨ P.coeff i = 1) ∧
  (∀ i < k, Q.coeff i = 0 ∨ Q.coeff i = 1) ∧
  0 < P.coeff k ∧ 0 < Q.coeff k ∧
  P.coeff k + Q.coeff k = 1 ∧ (P * Q).coeff k = 1 ∧
  (∀ i j : ℕ, i + j = k → 0 < i → 0 < j → P.coeff i * Q.coeff j = 0)

private theorem FirstFractional.swap {P Q : ℝ[X]} {k : ℕ} (h : FirstFractional P Q k) :
    FirstFractional Q P k := by
  obtain ⟨h0, hP, hQ, bp, bq, p, q, sum, c, cross⟩ := h
  refine ⟨h0, hQ, hP, bq, bp, q, p, by rwa [add_comm], by rwa [mul_comm], ?_⟩
  intro i j hij hi hj
  rw [mul_comm]
  exact cross j i (by omega) hj hi

private theorem first_fractional {P Q : ℝ[X]} (p : P.Monic) (q : Q.Monic)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (pn : ∀ n, 0 ≤ P.coeff n) (qn : ∀ n, 0 ≤ Q.coeff n)
    (bin : IsZeroOne (P * Q)) (h : ¬ (IsZeroOne P ∧ IsZeroOne Q)) :
    ∃ k, FirstFractional P Q k := by
  classical
  let bad (i : ℕ) := ¬ (P.coeff i = 0 ∨ P.coeff i = 1) ∨ ¬ (Q.coeff i = 0 ∨ Q.coeff i = 1)
  have exists_bad : ∃ i, bad i := by
    by_contra none
    apply h
    have good (i : ℕ) : ¬ bad i := fun hi => none ⟨i, hi⟩
    exact ⟨binary_of_digits fun i => not_not.mp (not_or.mp (good i)).1,
      binary_of_digits fun i => not_not.mp (not_or.mp (good i)).2⟩
  let k := Nat.find exists_bad
  have hk : bad k := Nat.find_spec exists_bad
  have pos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro eq
    simp [bad, eq, p0, q0] at hk
  have earlyP (i : ℕ) (hi : i < k) : P.coeff i = 0 ∨ P.coeff i = 1 := by
    exact not_not.mp (not_or.mp (Nat.find_min exists_bad hi)).1
  have earlyQ (i : ℕ) (hi : i < k) : Q.coeff i = 0 ∨ Q.coeff i = 1 := by
    exact not_not.mp (not_or.mp (Nat.find_min exists_bad hi)).2
  have positive_sum : 0 < P.coeff k + Q.coeff k := by
    rcases hk with hP | hQ
    · have hp := lt_of_le_of_ne (pn k) (Ne.symm fun z => hP (Or.inl z))
      linarith [qn k]
    · have hq := lt_of_le_of_ne (qn k) (Ne.symm fun z => hQ (Or.inl z))
      linarith [pn k]
  let S := convolution k
  let f (t : ℕ × ℕ) := P.coeff t.1 * Q.coeff t.2
  have nonneg (t : ℕ × ℕ) (_ : t ∈ S) : 0 ≤ f t := mul_nonneg (pn _) (qn _)
  have split : (P * Q).coeff k = P.coeff k + Q.coeff k + ∑ t ∈ S, f t := coeff_split pos p0 q0
  have c : (P * Q).coeff k = 1 := by
    exact (digit bin k).resolve_left (by
      rw [split]
      exact ne_of_gt (add_pos_of_pos_of_nonneg positive_sum (Finset.sum_nonneg nonneg)))
  have zero (t : ℕ × ℕ) (ht : t ∈ S) : f t = 0 := by
    obtain ⟨eq, hi, hj⟩ := middle_indices ht
    rcases earlyP t.1 (by omega) with z | one
    · simp [f, z]
    rcases earlyQ t.2 (by omega) with z | one'
    · simp [f, z]
    have term : f t = 1 := by simp [f, one, one']
    have lower := Finset.single_le_sum nonneg ht
    linarith
  have sum : P.coeff k + Q.coeff k = 1 := by
    rw [Finset.sum_eq_zero zero, add_zero, c] at split
    exact split.symm
  have hp : 0 < P.coeff k := by
    by_contra! no
    have ep : P.coeff k = 0 := le_antisymm no (pn k)
    have eq : Q.coeff k = 1 := by linarith
    exact (not_or.mpr ⟨not_not.mpr (Or.inl ep), not_not.mpr (Or.inr eq)⟩) hk
  have hq : 0 < Q.coeff k := by
    by_contra! no
    have eq : Q.coeff k = 0 := le_antisymm no (qn k)
    have ep : P.coeff k = 1 := by linarith
    exact (not_or.mpr ⟨not_not.mpr (Or.inr ep), not_not.mpr (Or.inl eq)⟩) hk
  have degree_pos {A : ℝ[X]} (ha : A.Monic) (lo : 0 < A.coeff k) (hi : A.coeff k < 1) :
      k < A.natDegree := by
    have le := le_natDegree_of_ne_zero (ne_of_gt lo)
    exact lt_of_le_of_ne le (fun eq => (ne_of_lt hi) (eq.symm ▸ ha.coeff_natDegree))
  refine ⟨k, pos, degree_pos p hp (by linarith), degree_pos q hq (by linarith),
    earlyP, earlyQ, hp, hq, sum, c, ?_⟩
  intro i j hij hi hj
  have mem : (i, j) ∈ S := Finset.mem_erase.mpr
    ⟨fun eq => (Nat.ne_of_gt hj) (congrArg Prod.snd eq), Finset.mem_erase.mpr
      ⟨fun eq => (Nat.ne_of_gt hi) (congrArg Prod.fst eq),
        Finset.HasAntidiagonal.mem_antidiagonal.mpr hij⟩⟩
  exact zero (i, j) mem

/-- Exclude the fractional onset when the factor with the smaller first fractional
coefficient has no larger degree. -/
def H1 : Prop :=
  ∀ (P Q : ℝ[X]) (k : ℕ), P.Monic → Q.Monic → P.coeff 0 = 1 → Q.coeff 0 = 1 →
    (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    4 ≤ P.support.card → 4 ≤ Q.support.card → IsZeroOne (P * Q) →
    FirstFractional P Q k → P.coeff k < 1 / 2 → P.natDegree ≤ Q.natDegree → False

/-- Exclude the fractional onset when the factor with the smaller first fractional
coefficient has strictly larger degree. -/
def H2 : Prop :=
  ∀ (P Q : ℝ[X]) (k : ℕ), P.Monic → Q.Monic → P.coeff 0 = 1 → Q.coeff 0 = 1 →
    (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    4 ≤ P.support.card → 4 ≤ Q.support.card → IsZeroOne (P * Q) →
    FirstFractional P Q k → P.coeff k < 1 / 2 → Q.natDegree < P.natDegree → False

theorem main : H1 → H2 → OMA.R_Mathoverflow339137_mathoverflow_339137_R2.H2 := by
  intro short long P Q p q p0 q0 pn qn ps qs bin
  by_contra h
  obtain ⟨k, onset⟩ := first_fractional p q p0 q0 pn qn bin h
  have exclude (A B : ℝ[X]) (a : A.Monic) (b : B.Monic)
      (a0 : A.coeff 0 = 1) (b0 : B.coeff 0 = 1)
      (an : ∀ n, 0 ≤ A.coeff n) (bn : ∀ n, 0 ≤ B.coeff n)
      (asize : 4 ≤ A.support.card) (bsize : 4 ≤ B.support.card)
      (ab : IsZeroOne (A * B)) (first : FirstFractional A B k) (half : A.coeff k < 1 / 2) : False := by
    rcases le_or_gt A.natDegree B.natDegree with le | gt
    · exact short A B k a b a0 b0 an bn asize bsize ab first half le
    · exact long A B k a b a0 b0 an bn asize bsize ab first half gt
  rcases lt_or_gt_of_ne (TrinomialPolynomial.factor_coefficient_ne_half p q bin k) with lt | gt
  · exact exclude P Q p q p0 q0 pn qn ps qs bin onset lt
  · have sum : P.coeff k + Q.coeff k = 1 := onset.2.2.2.2.2.2.2.1
    exact exclude Q P q p q0 p0 qn pn qs ps (mul_comm P Q ▸ bin) onset.swap (by linarith)

end OMA.R_Mathoverflow339137_mathoverflow_339137_R2_H2_R1
