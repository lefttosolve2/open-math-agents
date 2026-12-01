import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1

/-!
# Hall completion and balanced partial block systems

A family of 4k−5 balanced blocks on 4k points, with pairwise intersections k,
gives 4k−4 orthogonal sign rows after adding an all-positive row. The Hall
completion hypothesis asks to complete any such system of codimension four.
-/

open scoped BigOperators

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-- Hall's four-row completion property. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ∣ n → ∀ A : Matrix (Fin n) (Fin (n+4)) ℝ,
    (∀ i j, A i j = 1 ∨ A i j = -1) → A*A.transpose = ↑(n+4 : ℕ) →
    ∃ H : Matrix (Fin (n+4)) (Fin (n+4)) ℝ,
      Hadamard.IsHadamard' H ∧ ∀ i j, H (Fin.castAdd 4 i) j = A i j

/-- Balanced blocks with constant pairwise intersections at the residual orders. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 2 ≤ k → k ≠ 23 → k ≠ 29 →
    ¬ IsPrimePow (4*k-1) → ¬ IsPrimePow (2*k-1) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*k = q^t*(q+1)) →
    ∃ B : Fin (4*k-5) → Finset (Fin (4*k)),
      (∀ i, (B i).card = 2*k) ∧
      (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k)

/-- Balanced blocks supply the required codimension-four partial sign matrix. -/
theorem partial_of_balanced_blocks (k : ℕ) (hk : 2 ≤ k)
    (B : Fin (4*k-5) → Finset (Fin (4*k)))
    (hsize : ∀ i, (B i).card = 2*k)
    (hinter : ∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k) :
    ∃ A : Matrix (Fin (4*k-4)) (Fin ((4*k-4)+4)) ℝ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A*A.transpose = ↑((4*k-4)+4 : ℕ) := by
  classical
  let indicator (C : Finset (Fin (4*k))) (x : Fin (4*k)) : ℝ := if x ∈ C then 1 else 0
  let sign (C : Finset (Fin (4*k))) (x : Fin (4*k)) : ℝ := 2 * indicator C x - 1
  have sum_indicator (C : Finset (Fin (4*k))) : (∑ x, indicator C x) = C.card := by simp [indicator]
  have indicator_mul (C D : Finset (Fin (4*k))) (x : Fin (4*k)) :
      indicator C x * indicator D x = indicator (C ∩ D) x := by
    by_cases h : x ∈ C <;> by_cases h' : x ∈ D <;> simp [indicator, h, h']
  have sum_sign (C : Finset (Fin (4*k))) :
      (∑ x, sign C x) = 2 * (C.card : ℝ) - 4*k := by
    simp [sign, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_indicator]
  have sum_sign_mul (C D : Finset (Fin (4*k))) :
      (∑ x, sign C x * sign D x) =
        4 * ((C ∩ D).card : ℝ) - 2 * (C.card : ℝ) - 2 * (D.card : ℝ) + 4*k := by
    have h (x : Fin (4*k)) : sign C x * sign D x =
        4 * (indicator C x * indicator D x) - 2 * indicator C x - 2 * indicator D x + 1 := by
      unfold sign; ring
    simp_rw [h, indicator_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_indicator]
    simp
  let R : Option (Fin (4*k-5)) → Fin (4*k) → ℝ := fun i x =>
    match i with | none => 1 | some j => sign (B j) x
  have signs (i : Option (Fin (4*k-5))) (x : Fin (4*k)) : R i x = 1 ∨ R i x = -1 := by
    cases i with
    | none => exact Or.inl rfl
    | some i => by_cases h : x ∈ B i <;> norm_num [R, sign, indicator, h]
  have dot (i j : Option (Fin (4*k-5))) :
      (∑ x, R i x * R j x) = if i = j then ((4*k : ℕ) : ℝ) else 0 := by
    cases i with
    | none =>
      cases j with
      | none => simp [R]
      | some j => simp [R, sum_sign, hsize]; ring
    | some i =>
      cases j with
      | none => simp [R, sum_sign, hsize]; ring
      | some j =>
        simp only [R, Option.some.injEq]
        rw [sum_sign_mul, hsize, hsize]
        by_cases he : i = j
        · subst j; simp [hsize]; ring
        · rw [if_neg he, hinter _ _ he]; push_cast; ring
  have hcard : Fintype.card (Option (Fin (4*k-5))) = 4*k-4 := by simp; omega
  let e : Fin (4*k-4) ≃ Option (Fin (4*k-5)) := (Fintype.equivFinOfCardEq hcard).symm
  have hc : (4*k-4)+4 = 4*k := by omega
  let f : Fin ((4*k-4)+4) ≃ Fin (4*k) := finCongr hc
  let A : Matrix (Fin (4*k-4)) (Fin ((4*k-4)+4)) ℝ := fun i j => R (e i) (f j)
  refine ⟨A, fun i j => signs (e i) (f j), ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.natCast_apply]
  change (∑ x, R (e i) (f x) * R (e j) (f x)) = _
  rw [f.sum_comp (fun x => R (e i) x * R (e j) x), dot]
  simp [e.injective.eq_iff, hc]

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro hall blocks k odd h23 h29 h4 h2 ht
  have hk : 2 ≤ k := by
    have hp := odd.pos
    by_contra hn
    have : k = 1 := by omega
    subst k
    apply h4
    norm_num only [Nat.reduceMul, Nat.reduceSub]
    exact (by norm_num : Nat.Prime 3).isPrimePow
  obtain ⟨B, hs, hi⟩ := blocks k odd hk h23 h29 h4 h2 ht
  obtain ⟨A, ha, hg⟩ := partial_of_balanced_blocks k hk B hs hi
  have hdiv : 4 ∣ 4*k-4 := by omega
  obtain ⟨H, hH, _⟩ := hall (4*k-4) hdiv A ha hg
  have hc : (4*k-4)+4 = 4*k := by omega
  have hm : ∃ H : Matrix (Fin ((4*k-4)+4)) (Fin ((4*k-4)+4)) ℝ,
      Hadamard.IsHadamard' H := ⟨H, hH⟩
  rw [hc] at hm
  obtain ⟨H, hH⟩ := hm
  exact OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1.exists_hadamard_symmetric_design k odd.pos H hH

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1
