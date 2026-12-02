import OMAStatements.S_arxiv_1905_11841

open OMA.S_arxiv_1905_11841

namespace ReinekeCounterexample

private abbrev src : Fin 6 → Fin 7 := ![1, 2, 3, 4, 5, 2]
private abbrev dst : Fin 6 → Fin 7 := ![0, 1, 2, 3, 4, 6]

private theorem indecomp_of_entries {d : Fin 7 → ℕ} (R : Arrows ℂ src dst d)
    (p : Fin 7) (k : Fin (d p)) (hd : d p = 1)
    (scalar : ∀ (E : (v : Fin 7) → Square ℂ (d v)),
      (∀ e, E (dst e) * R e = R e * E (src e)) →
      ∀ v i j, E v i j = if i = j then E p k k else 0) : indecomposable R := by
  intro E commute idem
  have coord := scalar E commute
  have hu : ∀ l : Fin (d p), l = k := fun l => Fin.ext (by omega)
  have he := congrFun (congrFun (idem p) k) k
  simp only [Matrix.mul_apply] at he
  have hsum : (∑ l, E p k l * E p l k) = E p k k * E p k k := by
    apply Finset.sum_eq_single k
    · intro l _ h
      exact (h (hu l)).elim
    · simp
  rw [hsum] at he
  have hor : E p k k = 0 ∨ E p k k = 1 := by
    have hf : E p k k * (E p k k - 1) = 0 := by rw [mul_sub, mul_one, he, sub_self]
    exact (mul_eq_zero.mp hf).imp_right sub_eq_zero.mp
  rcases hor with h | h
  · left
    intro v
    ext i j
    simp [coord v i j, h]
  · right
    intro v
    ext i j
    simp [coord v i j, h, Matrix.one_apply]


private abbrev dim1 : Fin 7 → ℕ := ![1, 1, 2, 2, 2, 1, 1]
private abbrev sub1 : Fin 7 → ℕ := ![0, 0, 1, 1, 1, 0, 1]
private def rep1 : Arrows ℂ src dst dim1 := fun e i j =>
  if sub1 (dst e) ≤ i.val ∧ j.val < sub1 (src e) then 0 else
  match e.val, i.val, j.val with
  | 0, 0, 0 => 1
  | 1, 0, 1 => -1
  | 2, 0, 0 => 1
  | 2, 0, 1 => 1
  | 2, 1, 1 => 1
  | 3, 0, 0 => -1
  | 3, 1, 1 => 1
  | 4, 1, 0 => 1
  | 5, 0, 0 => 1
  | _, _, _ => 0

private theorem ind1 : indecomposable rep1 := by
  apply indecomp_of_entries rep1 0 ⟨0, by decide⟩ rfl
  intro E h
  have h0 := congrFun (congrFun (h 0) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 1, E 0 ⟨0, by decide⟩ k * rep1 0 k ⟨0, by decide⟩) = (∑ k : Fin 1, rep1 0 ⟨0, by decide⟩ k * E 1 k ⟨0, by decide⟩) at h0
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h0
  change E 0 (⟨0, by decide⟩) (⟨0, by decide⟩) * (1) = (1) * E 1 (⟨0, by decide⟩) (⟨0, by decide⟩) at h0
  have h1 := congrFun (congrFun (h 1) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 1, E 1 ⟨0, by decide⟩ k * rep1 1 k ⟨0, by decide⟩) = (∑ k : Fin 2, rep1 1 ⟨0, by decide⟩ k * E 2 k ⟨0, by decide⟩) at h1
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h1
  change E 1 (⟨0, by decide⟩) (⟨0, by decide⟩) * (0) = (0) * E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) + (-1) * E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) at h1
  have h2 := congrFun (congrFun (h 1) ⟨0, by decide⟩) ⟨1, by decide⟩
  change (∑ k : Fin 1, E 1 ⟨0, by decide⟩ k * rep1 1 k ⟨1, by decide⟩) = (∑ k : Fin 2, rep1 1 ⟨0, by decide⟩ k * E 2 k ⟨1, by decide⟩) at h2
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h2
  change E 1 (⟨0, by decide⟩) (⟨0, by decide⟩) * (-1) = (0) * E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) + (-1) * E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) at h2
  have h3 := congrFun (congrFun (h 2) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 2, E 2 ⟨0, by decide⟩ k * rep1 2 k ⟨0, by decide⟩) = (∑ k : Fin 2, rep1 2 ⟨0, by decide⟩ k * E 3 k ⟨0, by decide⟩) at h3
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h3
  change E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) * (1) + E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) * (0) = (1) * E 3 (⟨0, by decide⟩) (⟨0, by decide⟩) + (1) * E 3 (⟨1, by decide⟩) (⟨0, by decide⟩) at h3
  have h4 := congrFun (congrFun (h 2) ⟨0, by decide⟩) ⟨1, by decide⟩
  change (∑ k : Fin 2, E 2 ⟨0, by decide⟩ k * rep1 2 k ⟨1, by decide⟩) = (∑ k : Fin 2, rep1 2 ⟨0, by decide⟩ k * E 3 k ⟨1, by decide⟩) at h4
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h4
  change E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) * (1) + E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) * (1) = (1) * E 3 (⟨0, by decide⟩) (⟨1, by decide⟩) + (1) * E 3 (⟨1, by decide⟩) (⟨1, by decide⟩) at h4
  have h5 := congrFun (congrFun (h 2) ⟨1, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 2, E 2 ⟨1, by decide⟩ k * rep1 2 k ⟨0, by decide⟩) = (∑ k : Fin 2, rep1 2 ⟨1, by decide⟩ k * E 3 k ⟨0, by decide⟩) at h5
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h5
  change E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) * (1) + E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) * (0) = (0) * E 3 (⟨0, by decide⟩) (⟨0, by decide⟩) + (1) * E 3 (⟨1, by decide⟩) (⟨0, by decide⟩) at h5
  have h6 := congrFun (congrFun (h 2) ⟨1, by decide⟩) ⟨1, by decide⟩
  change (∑ k : Fin 2, E 2 ⟨1, by decide⟩ k * rep1 2 k ⟨1, by decide⟩) = (∑ k : Fin 2, rep1 2 ⟨1, by decide⟩ k * E 3 k ⟨1, by decide⟩) at h6
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h6
  change E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) * (1) + E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) * (1) = (0) * E 3 (⟨0, by decide⟩) (⟨1, by decide⟩) + (1) * E 3 (⟨1, by decide⟩) (⟨1, by decide⟩) at h6
  have h7 := congrFun (congrFun (h 3) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 2, E 3 ⟨0, by decide⟩ k * rep1 3 k ⟨0, by decide⟩) = (∑ k : Fin 2, rep1 3 ⟨0, by decide⟩ k * E 4 k ⟨0, by decide⟩) at h7
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h7
  change E 3 (⟨0, by decide⟩) (⟨0, by decide⟩) * (-1) + E 3 (⟨0, by decide⟩) (⟨1, by decide⟩) * (0) = (-1) * E 4 (⟨0, by decide⟩) (⟨0, by decide⟩) + (0) * E 4 (⟨1, by decide⟩) (⟨0, by decide⟩) at h7
  have h8 := congrFun (congrFun (h 3) ⟨0, by decide⟩) ⟨1, by decide⟩
  change (∑ k : Fin 2, E 3 ⟨0, by decide⟩ k * rep1 3 k ⟨1, by decide⟩) = (∑ k : Fin 2, rep1 3 ⟨0, by decide⟩ k * E 4 k ⟨1, by decide⟩) at h8
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h8
  change E 3 (⟨0, by decide⟩) (⟨0, by decide⟩) * (0) + E 3 (⟨0, by decide⟩) (⟨1, by decide⟩) * (1) = (-1) * E 4 (⟨0, by decide⟩) (⟨1, by decide⟩) + (0) * E 4 (⟨1, by decide⟩) (⟨1, by decide⟩) at h8
  have h9 := congrFun (congrFun (h 3) ⟨1, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 2, E 3 ⟨1, by decide⟩ k * rep1 3 k ⟨0, by decide⟩) = (∑ k : Fin 2, rep1 3 ⟨1, by decide⟩ k * E 4 k ⟨0, by decide⟩) at h9
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h9
  change E 3 (⟨1, by decide⟩) (⟨0, by decide⟩) * (-1) + E 3 (⟨1, by decide⟩) (⟨1, by decide⟩) * (0) = (0) * E 4 (⟨0, by decide⟩) (⟨0, by decide⟩) + (1) * E 4 (⟨1, by decide⟩) (⟨0, by decide⟩) at h9
  have h10 := congrFun (congrFun (h 3) ⟨1, by decide⟩) ⟨1, by decide⟩
  change (∑ k : Fin 2, E 3 ⟨1, by decide⟩ k * rep1 3 k ⟨1, by decide⟩) = (∑ k : Fin 2, rep1 3 ⟨1, by decide⟩ k * E 4 k ⟨1, by decide⟩) at h10
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h10
  change E 3 (⟨1, by decide⟩) (⟨0, by decide⟩) * (0) + E 3 (⟨1, by decide⟩) (⟨1, by decide⟩) * (1) = (0) * E 4 (⟨0, by decide⟩) (⟨1, by decide⟩) + (1) * E 4 (⟨1, by decide⟩) (⟨1, by decide⟩) at h10
  have h11 := congrFun (congrFun (h 4) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 2, E 4 ⟨0, by decide⟩ k * rep1 4 k ⟨0, by decide⟩) = (∑ k : Fin 1, rep1 4 ⟨0, by decide⟩ k * E 5 k ⟨0, by decide⟩) at h11
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h11
  change E 4 (⟨0, by decide⟩) (⟨0, by decide⟩) * (0) + E 4 (⟨0, by decide⟩) (⟨1, by decide⟩) * (1) = (0) * E 5 (⟨0, by decide⟩) (⟨0, by decide⟩) at h11
  have h12 := congrFun (congrFun (h 4) ⟨1, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 2, E 4 ⟨1, by decide⟩ k * rep1 4 k ⟨0, by decide⟩) = (∑ k : Fin 1, rep1 4 ⟨1, by decide⟩ k * E 5 k ⟨0, by decide⟩) at h12
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h12
  change E 4 (⟨1, by decide⟩) (⟨0, by decide⟩) * (0) + E 4 (⟨1, by decide⟩) (⟨1, by decide⟩) * (1) = (1) * E 5 (⟨0, by decide⟩) (⟨0, by decide⟩) at h12
  have h13 := congrFun (congrFun (h 5) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 1, E 6 ⟨0, by decide⟩ k * rep1 5 k ⟨0, by decide⟩) = (∑ k : Fin 2, rep1 5 ⟨0, by decide⟩ k * E 2 k ⟨0, by decide⟩) at h13
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h13
  change E 6 (⟨0, by decide⟩) (⟨0, by decide⟩) * (1) = (1) * E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) + (0) * E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) at h13
  have h14 := congrFun (congrFun (h 5) ⟨0, by decide⟩) ⟨1, by decide⟩
  change (∑ k : Fin 1, E 6 ⟨0, by decide⟩ k * rep1 5 k ⟨1, by decide⟩) = (∑ k : Fin 2, rep1 5 ⟨0, by decide⟩ k * E 2 k ⟨1, by decide⟩) at h14
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h14
  change E 6 (⟨0, by decide⟩) (⟨0, by decide⟩) * (0) = (1) * E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) + (0) * E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) at h14
  intro v i j
  fin_cases v <;> fin_cases i <;> fin_cases j
  · change E 0 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    rfl
  · change E 1 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0
  · change E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 + h2 - h6 + h1 + h14 + h4 + h8 - h11
  · change E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) = 0
    linear_combination -h14
  · change E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) = 0
    linear_combination h1
  · change E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 + h2
  · change E 3 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 + h2 - h6 - h3 + h5 + h14 + h4 + h8 - h11
  · change E 3 (⟨0, by decide⟩) (⟨1, by decide⟩) = 0
    linear_combination h8 - h11
  · change E 3 (⟨1, by decide⟩) (⟨0, by decide⟩) = 0
    linear_combination -h5 + h1
  · change E 3 (⟨1, by decide⟩) (⟨1, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 + h2 - h6 + h1
  · change E 4 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 + h2 - h6 - h3 + h7 + h5 + h14 + h4 + h8 - h11
  · change E 4 (⟨0, by decide⟩) (⟨1, by decide⟩) = 0
    linear_combination h11
  · change E 4 (⟨1, by decide⟩) (⟨0, by decide⟩) = 0
    linear_combination -h9 + h5 - h1
  · change E 4 (⟨1, by decide⟩) (⟨1, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 + h2 - h6 + h1 - h10
  · change E 5 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 + h2 - h6 + h1 - h10 - h12
  · change E 6 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 + h2 - h6 + h1 + h14 + h4 + h8 + h13 - h11

private theorem bound1 (w : Fin 7 → ℤ) (h : stable rep1 w) :
    (∑ v, w v * (sub1 v : ℤ)) * (∑ v, (dim1 v : ℤ)) <
    (∑ v, w v * (dim1 v : ℤ)) * (∑ v, (sub1 v : ℤ)) := by
  apply h sub1 (by decide) (by decide) (by decide) (fun _ => 1)
  intro e i j hi hj
  simp only [Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one]
  change rep1 e i j = 0
  simp only [rep1, if_pos (And.intro hi hj)]

private abbrev dim2 : Fin 7 → ℕ := ![0, 1, 2, 2, 1, 0, 1]
private abbrev sub2 : Fin 7 → ℕ := ![0, 1, 1, 1, 0, 0, 0]
private def rep2 : Arrows ℂ src dst dim2 := fun e i j =>
  if sub2 (dst e) ≤ i.val ∧ j.val < sub2 (src e) then 0 else
  match e.val, i.val, j.val with
  | 1, 0, 0 => 1
  | 1, 0, 1 => 1
  | 2, 0, 0 => 1
  | 2, 1, 1 => 1
  | 3, 1, 0 => 1
  | 5, 0, 1 => 1
  | _, _, _ => 0

private theorem ind2 : indecomposable rep2 := by
  apply indecomp_of_entries rep2 1 ⟨0, by decide⟩ rfl
  intro E h
  have h0 := congrFun (congrFun (h 1) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 1, E 1 ⟨0, by decide⟩ k * rep2 1 k ⟨0, by decide⟩) = (∑ k : Fin 2, rep2 1 ⟨0, by decide⟩ k * E 2 k ⟨0, by decide⟩) at h0
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h0
  change E 1 (⟨0, by decide⟩) (⟨0, by decide⟩) * (1) = (1) * E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) + (1) * E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) at h0
  have h1 := congrFun (congrFun (h 1) ⟨0, by decide⟩) ⟨1, by decide⟩
  change (∑ k : Fin 1, E 1 ⟨0, by decide⟩ k * rep2 1 k ⟨1, by decide⟩) = (∑ k : Fin 2, rep2 1 ⟨0, by decide⟩ k * E 2 k ⟨1, by decide⟩) at h1
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h1
  change E 1 (⟨0, by decide⟩) (⟨0, by decide⟩) * (1) = (1) * E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) + (1) * E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) at h1
  have h2 := congrFun (congrFun (h 2) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 2, E 2 ⟨0, by decide⟩ k * rep2 2 k ⟨0, by decide⟩) = (∑ k : Fin 2, rep2 2 ⟨0, by decide⟩ k * E 3 k ⟨0, by decide⟩) at h2
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h2
  change E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) * (1) + E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) * (0) = (1) * E 3 (⟨0, by decide⟩) (⟨0, by decide⟩) + (0) * E 3 (⟨1, by decide⟩) (⟨0, by decide⟩) at h2
  have h3 := congrFun (congrFun (h 2) ⟨0, by decide⟩) ⟨1, by decide⟩
  change (∑ k : Fin 2, E 2 ⟨0, by decide⟩ k * rep2 2 k ⟨1, by decide⟩) = (∑ k : Fin 2, rep2 2 ⟨0, by decide⟩ k * E 3 k ⟨1, by decide⟩) at h3
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h3
  change E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) * (0) + E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) * (1) = (1) * E 3 (⟨0, by decide⟩) (⟨1, by decide⟩) + (0) * E 3 (⟨1, by decide⟩) (⟨1, by decide⟩) at h3
  have h4 := congrFun (congrFun (h 2) ⟨1, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 2, E 2 ⟨1, by decide⟩ k * rep2 2 k ⟨0, by decide⟩) = (∑ k : Fin 2, rep2 2 ⟨1, by decide⟩ k * E 3 k ⟨0, by decide⟩) at h4
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h4
  change E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) * (1) + E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) * (0) = (0) * E 3 (⟨0, by decide⟩) (⟨0, by decide⟩) + (1) * E 3 (⟨1, by decide⟩) (⟨0, by decide⟩) at h4
  have h5 := congrFun (congrFun (h 2) ⟨1, by decide⟩) ⟨1, by decide⟩
  change (∑ k : Fin 2, E 2 ⟨1, by decide⟩ k * rep2 2 k ⟨1, by decide⟩) = (∑ k : Fin 2, rep2 2 ⟨1, by decide⟩ k * E 3 k ⟨1, by decide⟩) at h5
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h5
  change E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) * (0) + E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) * (1) = (0) * E 3 (⟨0, by decide⟩) (⟨1, by decide⟩) + (1) * E 3 (⟨1, by decide⟩) (⟨1, by decide⟩) at h5
  have h6 := congrFun (congrFun (h 3) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 2, E 3 ⟨0, by decide⟩ k * rep2 3 k ⟨0, by decide⟩) = (∑ k : Fin 1, rep2 3 ⟨0, by decide⟩ k * E 4 k ⟨0, by decide⟩) at h6
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h6
  change E 3 (⟨0, by decide⟩) (⟨0, by decide⟩) * (0) + E 3 (⟨0, by decide⟩) (⟨1, by decide⟩) * (1) = (0) * E 4 (⟨0, by decide⟩) (⟨0, by decide⟩) at h6
  have h7 := congrFun (congrFun (h 3) ⟨1, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 2, E 3 ⟨1, by decide⟩ k * rep2 3 k ⟨0, by decide⟩) = (∑ k : Fin 1, rep2 3 ⟨1, by decide⟩ k * E 4 k ⟨0, by decide⟩) at h7
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h7
  change E 3 (⟨1, by decide⟩) (⟨0, by decide⟩) * (0) + E 3 (⟨1, by decide⟩) (⟨1, by decide⟩) * (1) = (1) * E 4 (⟨0, by decide⟩) (⟨0, by decide⟩) at h7
  have h8 := congrFun (congrFun (h 5) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 1, E 6 ⟨0, by decide⟩ k * rep2 5 k ⟨0, by decide⟩) = (∑ k : Fin 2, rep2 5 ⟨0, by decide⟩ k * E 2 k ⟨0, by decide⟩) at h8
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h8
  change E 6 (⟨0, by decide⟩) (⟨0, by decide⟩) * (0) = (0) * E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) + (1) * E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) at h8
  have h9 := congrFun (congrFun (h 5) ⟨0, by decide⟩) ⟨1, by decide⟩
  change (∑ k : Fin 1, E 6 ⟨0, by decide⟩ k * rep2 5 k ⟨1, by decide⟩) = (∑ k : Fin 2, rep2 5 ⟨0, by decide⟩ k * E 2 k ⟨1, by decide⟩) at h9
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h9
  change E 6 (⟨0, by decide⟩) (⟨0, by decide⟩) * (1) = (0) * E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) + (1) * E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) at h9
  intro v i j
  fin_cases v <;> fin_cases i <;> fin_cases j
  · change E 1 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 1 (⟨0, by decide⟩) (⟨0, by decide⟩)
    rfl
  · change E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 1 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 + h8
  · change E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) = 0
    linear_combination h3 + h6
  · change E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) = 0
    linear_combination -h8
  · change E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) = E 1 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h1 - h3 - h6
  · change E 3 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 1 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 - h2 + h8
  · change E 3 (⟨0, by decide⟩) (⟨1, by decide⟩) = 0
    linear_combination h6
  · change E 3 (⟨1, by decide⟩) (⟨0, by decide⟩) = 0
    linear_combination -h8 - h4
  · change E 3 (⟨1, by decide⟩) (⟨1, by decide⟩) = E 1 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h1 - h3 - h5 - h6
  · change E 4 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 1 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h1 - h3 - h5 - h6 - h7
  · change E 6 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 1 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h1 - h3 - h6 + h9

private theorem bound2 (w : Fin 7 → ℤ) (h : stable rep2 w) :
    (∑ v, w v * (sub2 v : ℤ)) * (∑ v, (dim2 v : ℤ)) <
    (∑ v, w v * (dim2 v : ℤ)) * (∑ v, (sub2 v : ℤ)) := by
  apply h sub2 (by decide) (by decide) (by decide) (fun _ => 1)
  intro e i j hi hj
  simp only [Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one]
  change rep2 e i j = 0
  simp only [rep2, if_pos (And.intro hi hj)]

private abbrev dim3 : Fin 7 → ℕ := ![0, 0, 1, 1, 0, 0, 0]
private abbrev sub3 : Fin 7 → ℕ := ![0, 0, 1, 0, 0, 0, 0]
private def rep3 : Arrows ℂ src dst dim3 := fun e i j =>
  if sub3 (dst e) ≤ i.val ∧ j.val < sub3 (src e) then 0 else
  match e.val, i.val, j.val with
  | 2, 0, 0 => 1
  | _, _, _ => 0

private theorem ind3 : indecomposable rep3 := by
  apply indecomp_of_entries rep3 2 ⟨0, by decide⟩ rfl
  intro E h
  have h0 := congrFun (congrFun (h 2) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 1, E 2 ⟨0, by decide⟩ k * rep3 2 k ⟨0, by decide⟩) = (∑ k : Fin 1, rep3 2 ⟨0, by decide⟩ k * E 3 k ⟨0, by decide⟩) at h0
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h0
  change E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) * (1) = (1) * E 3 (⟨0, by decide⟩) (⟨0, by decide⟩) at h0
  intro v i j
  fin_cases v <;> fin_cases i <;> fin_cases j
  · change E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 2 (⟨0, by decide⟩) (⟨0, by decide⟩)
    rfl
  · change E 3 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 2 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0

private theorem bound3 (w : Fin 7 → ℤ) (h : stable rep3 w) :
    (∑ v, w v * (sub3 v : ℤ)) * (∑ v, (dim3 v : ℤ)) <
    (∑ v, w v * (dim3 v : ℤ)) * (∑ v, (sub3 v : ℤ)) := by
  apply h sub3 (by decide) (by decide) (by decide) (fun _ => 1)
  intro e i j hi hj
  simp only [Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one]
  change rep3 e i j = 0
  simp only [rep3, if_pos (And.intro hi hj)]

private abbrev dim4 : Fin 7 → ℕ := ![0, 1, 2, 1, 0, 0, 1]
private abbrev sub4 : Fin 7 → ℕ := ![0, 1, 1, 0, 0, 0, 0]
private def rep4 : Arrows ℂ src dst dim4 := fun e i j =>
  if sub4 (dst e) ≤ i.val ∧ j.val < sub4 (src e) then 0 else
  match e.val, i.val, j.val with
  | 1, 0, 0 => 1
  | 2, 0, 0 => 1
  | 2, 1, 0 => 1
  | 5, 0, 1 => 1
  | _, _, _ => 0

private theorem ind4 : indecomposable rep4 := by
  apply indecomp_of_entries rep4 1 ⟨0, by decide⟩ rfl
  intro E h
  have h0 := congrFun (congrFun (h 1) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 1, E 1 ⟨0, by decide⟩ k * rep4 1 k ⟨0, by decide⟩) = (∑ k : Fin 2, rep4 1 ⟨0, by decide⟩ k * E 2 k ⟨0, by decide⟩) at h0
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h0
  change E 1 (⟨0, by decide⟩) (⟨0, by decide⟩) * (1) = (1) * E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) + (0) * E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) at h0
  have h1 := congrFun (congrFun (h 1) ⟨0, by decide⟩) ⟨1, by decide⟩
  change (∑ k : Fin 1, E 1 ⟨0, by decide⟩ k * rep4 1 k ⟨1, by decide⟩) = (∑ k : Fin 2, rep4 1 ⟨0, by decide⟩ k * E 2 k ⟨1, by decide⟩) at h1
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h1
  change E 1 (⟨0, by decide⟩) (⟨0, by decide⟩) * (0) = (1) * E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) + (0) * E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) at h1
  have h2 := congrFun (congrFun (h 2) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 2, E 2 ⟨0, by decide⟩ k * rep4 2 k ⟨0, by decide⟩) = (∑ k : Fin 1, rep4 2 ⟨0, by decide⟩ k * E 3 k ⟨0, by decide⟩) at h2
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h2
  change E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) * (1) + E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) * (1) = (1) * E 3 (⟨0, by decide⟩) (⟨0, by decide⟩) at h2
  have h3 := congrFun (congrFun (h 2) ⟨1, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 2, E 2 ⟨1, by decide⟩ k * rep4 2 k ⟨0, by decide⟩) = (∑ k : Fin 1, rep4 2 ⟨1, by decide⟩ k * E 3 k ⟨0, by decide⟩) at h3
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h3
  change E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) * (1) + E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) * (1) = (1) * E 3 (⟨0, by decide⟩) (⟨0, by decide⟩) at h3
  have h4 := congrFun (congrFun (h 5) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 1, E 6 ⟨0, by decide⟩ k * rep4 5 k ⟨0, by decide⟩) = (∑ k : Fin 2, rep4 5 ⟨0, by decide⟩ k * E 2 k ⟨0, by decide⟩) at h4
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h4
  change E 6 (⟨0, by decide⟩) (⟨0, by decide⟩) * (0) = (0) * E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) + (1) * E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) at h4
  have h5 := congrFun (congrFun (h 5) ⟨0, by decide⟩) ⟨1, by decide⟩
  change (∑ k : Fin 1, E 6 ⟨0, by decide⟩ k * rep4 5 k ⟨1, by decide⟩) = (∑ k : Fin 2, rep4 5 ⟨0, by decide⟩ k * E 2 k ⟨1, by decide⟩) at h5
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h5
  change E 6 (⟨0, by decide⟩) (⟨0, by decide⟩) * (1) = (0) * E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) + (1) * E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) at h5
  intro v i j
  fin_cases v <;> fin_cases i <;> fin_cases j
  · change E 1 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 1 (⟨0, by decide⟩) (⟨0, by decide⟩)
    rfl
  · change E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 1 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0
  · change E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) = 0
    linear_combination -h1
  · change E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) = 0
    linear_combination -h4
  · change E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) = E 1 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 - h2 - h1 + h4 + h3
  · change E 3 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 1 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 - h2 - h1
  · change E 6 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 1 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 - h2 - h1 + h5 + h4 + h3

private theorem bound4 (w : Fin 7 → ℤ) (h : stable rep4 w) :
    (∑ v, w v * (sub4 v : ℤ)) * (∑ v, (dim4 v : ℤ)) <
    (∑ v, w v * (dim4 v : ℤ)) * (∑ v, (sub4 v : ℤ)) := by
  apply h sub4 (by decide) (by decide) (by decide) (fun _ => 1)
  intro e i j hi hj
  simp only [Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one]
  change rep4 e i j = 0
  simp only [rep4, if_pos (And.intro hi hj)]

private abbrev dim5 : Fin 7 → ℕ := ![1, 2, 2, 1, 1, 1, 1]
private abbrev sub5 : Fin 7 → ℕ := ![1, 1, 1, 1, 1, 1, 1]
private def rep5 : Arrows ℂ src dst dim5 := fun e i j =>
  if sub5 (dst e) ≤ i.val ∧ j.val < sub5 (src e) then 0 else
  match e.val, i.val, j.val with
  | 0, 0, 0 => 1
  | 1, 0, 0 => 1
  | 1, 0, 1 => 1
  | 1, 1, 1 => 1
  | 2, 0, 0 => 1
  | 3, 0, 0 => -1
  | 4, 0, 0 => 1
  | 5, 0, 0 => 1
  | _, _, _ => 0

private theorem ind5 : indecomposable rep5 := by
  apply indecomp_of_entries rep5 0 ⟨0, by decide⟩ rfl
  intro E h
  have h0 := congrFun (congrFun (h 0) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 1, E 0 ⟨0, by decide⟩ k * rep5 0 k ⟨0, by decide⟩) = (∑ k : Fin 2, rep5 0 ⟨0, by decide⟩ k * E 1 k ⟨0, by decide⟩) at h0
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h0
  change E 0 (⟨0, by decide⟩) (⟨0, by decide⟩) * (1) = (1) * E 1 (⟨0, by decide⟩) (⟨0, by decide⟩) + (0) * E 1 (⟨1, by decide⟩) (⟨0, by decide⟩) at h0
  have h1 := congrFun (congrFun (h 0) ⟨0, by decide⟩) ⟨1, by decide⟩
  change (∑ k : Fin 1, E 0 ⟨0, by decide⟩ k * rep5 0 k ⟨1, by decide⟩) = (∑ k : Fin 2, rep5 0 ⟨0, by decide⟩ k * E 1 k ⟨1, by decide⟩) at h1
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h1
  change E 0 (⟨0, by decide⟩) (⟨0, by decide⟩) * (0) = (1) * E 1 (⟨0, by decide⟩) (⟨1, by decide⟩) + (0) * E 1 (⟨1, by decide⟩) (⟨1, by decide⟩) at h1
  have h2 := congrFun (congrFun (h 1) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 2, E 1 ⟨0, by decide⟩ k * rep5 1 k ⟨0, by decide⟩) = (∑ k : Fin 2, rep5 1 ⟨0, by decide⟩ k * E 2 k ⟨0, by decide⟩) at h2
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h2
  change E 1 (⟨0, by decide⟩) (⟨0, by decide⟩) * (1) + E 1 (⟨0, by decide⟩) (⟨1, by decide⟩) * (0) = (1) * E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) + (1) * E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) at h2
  have h3 := congrFun (congrFun (h 1) ⟨0, by decide⟩) ⟨1, by decide⟩
  change (∑ k : Fin 2, E 1 ⟨0, by decide⟩ k * rep5 1 k ⟨1, by decide⟩) = (∑ k : Fin 2, rep5 1 ⟨0, by decide⟩ k * E 2 k ⟨1, by decide⟩) at h3
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h3
  change E 1 (⟨0, by decide⟩) (⟨0, by decide⟩) * (1) + E 1 (⟨0, by decide⟩) (⟨1, by decide⟩) * (1) = (1) * E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) + (1) * E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) at h3
  have h4 := congrFun (congrFun (h 1) ⟨1, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 2, E 1 ⟨1, by decide⟩ k * rep5 1 k ⟨0, by decide⟩) = (∑ k : Fin 2, rep5 1 ⟨1, by decide⟩ k * E 2 k ⟨0, by decide⟩) at h4
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h4
  change E 1 (⟨1, by decide⟩) (⟨0, by decide⟩) * (1) + E 1 (⟨1, by decide⟩) (⟨1, by decide⟩) * (0) = (0) * E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) + (1) * E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) at h4
  have h5 := congrFun (congrFun (h 1) ⟨1, by decide⟩) ⟨1, by decide⟩
  change (∑ k : Fin 2, E 1 ⟨1, by decide⟩ k * rep5 1 k ⟨1, by decide⟩) = (∑ k : Fin 2, rep5 1 ⟨1, by decide⟩ k * E 2 k ⟨1, by decide⟩) at h5
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h5
  change E 1 (⟨1, by decide⟩) (⟨0, by decide⟩) * (1) + E 1 (⟨1, by decide⟩) (⟨1, by decide⟩) * (1) = (0) * E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) + (1) * E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) at h5
  have h6 := congrFun (congrFun (h 2) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 2, E 2 ⟨0, by decide⟩ k * rep5 2 k ⟨0, by decide⟩) = (∑ k : Fin 1, rep5 2 ⟨0, by decide⟩ k * E 3 k ⟨0, by decide⟩) at h6
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h6
  change E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) * (1) + E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) * (0) = (1) * E 3 (⟨0, by decide⟩) (⟨0, by decide⟩) at h6
  have h7 := congrFun (congrFun (h 2) ⟨1, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 2, E 2 ⟨1, by decide⟩ k * rep5 2 k ⟨0, by decide⟩) = (∑ k : Fin 1, rep5 2 ⟨1, by decide⟩ k * E 3 k ⟨0, by decide⟩) at h7
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h7
  change E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) * (1) + E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) * (0) = (0) * E 3 (⟨0, by decide⟩) (⟨0, by decide⟩) at h7
  have h8 := congrFun (congrFun (h 3) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 1, E 3 ⟨0, by decide⟩ k * rep5 3 k ⟨0, by decide⟩) = (∑ k : Fin 1, rep5 3 ⟨0, by decide⟩ k * E 4 k ⟨0, by decide⟩) at h8
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h8
  change E 3 (⟨0, by decide⟩) (⟨0, by decide⟩) * (-1) = (-1) * E 4 (⟨0, by decide⟩) (⟨0, by decide⟩) at h8
  have h9 := congrFun (congrFun (h 4) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 1, E 4 ⟨0, by decide⟩ k * rep5 4 k ⟨0, by decide⟩) = (∑ k : Fin 1, rep5 4 ⟨0, by decide⟩ k * E 5 k ⟨0, by decide⟩) at h9
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h9
  change E 4 (⟨0, by decide⟩) (⟨0, by decide⟩) * (1) = (1) * E 5 (⟨0, by decide⟩) (⟨0, by decide⟩) at h9
  have h10 := congrFun (congrFun (h 5) ⟨0, by decide⟩) ⟨0, by decide⟩
  change (∑ k : Fin 1, E 6 ⟨0, by decide⟩ k * rep5 5 k ⟨0, by decide⟩) = (∑ k : Fin 2, rep5 5 ⟨0, by decide⟩ k * E 2 k ⟨0, by decide⟩) at h10
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h10
  change E 6 (⟨0, by decide⟩) (⟨0, by decide⟩) * (1) = (1) * E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) + (0) * E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) at h10
  have h11 := congrFun (congrFun (h 5) ⟨0, by decide⟩) ⟨1, by decide⟩
  change (∑ k : Fin 1, E 6 ⟨0, by decide⟩ k * rep5 5 k ⟨1, by decide⟩) = (∑ k : Fin 2, rep5 5 ⟨0, by decide⟩ k * E 2 k ⟨1, by decide⟩) at h11
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at h11
  change E 6 (⟨0, by decide⟩) (⟨0, by decide⟩) * (0) = (1) * E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) + (0) * E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) at h11
  intro v i j
  fin_cases v <;> fin_cases i <;> fin_cases j
  · change E 0 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    rfl
  · change E 1 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0
  · change E 1 (⟨0, by decide⟩) (⟨1, by decide⟩) = 0
    linear_combination -h1
  · change E 1 (⟨1, by decide⟩) (⟨0, by decide⟩) = 0
    linear_combination h4 + h7
  · change E 1 (⟨1, by decide⟩) (⟨1, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 + h5 - h4 - h3 - h1 - h7 + h11
  · change E 2 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 - h2 - h7
  · change E 2 (⟨0, by decide⟩) (⟨1, by decide⟩) = 0
    linear_combination -h11
  · change E 2 (⟨1, by decide⟩) (⟨0, by decide⟩) = 0
    linear_combination h7
  · change E 2 (⟨1, by decide⟩) (⟨1, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 - h3 - h1 + h11
  · change E 3 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 - h2 - h6 - h7
  · change E 4 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 - h2 - h6 - h7 + h8
  · change E 5 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 - h2 - h6 - h7 + h8 - h9
  · change E 6 (⟨0, by decide⟩) (⟨0, by decide⟩) = E 0 (⟨0, by decide⟩) (⟨0, by decide⟩)
    linear_combination -h0 - h2 - h7 + h10

private theorem bound5 (w : Fin 7 → ℤ) (h : stable rep5 w) :
    (∑ v, w v * (sub5 v : ℤ)) * (∑ v, (dim5 v : ℤ)) <
    (∑ v, w v * (dim5 v : ℤ)) * (∑ v, (sub5 v : ℤ)) := by
  apply h sub5 (by decide) (by decide) (by decide) (fun _ => 1)
  intro e i j hi hj
  simp only [Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one]
  change rep5 e i j = 0
  simp only [rep5, if_pos (And.intro hi hj)]

end ReinekeCounterexample

open ReinekeCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1905_11841.main) := by
  intro claim
  have hd : dynkin src dst := by
    right
    right
    exact ⟨by decide, by decide⟩
  obtain ⟨w, hw⟩ := claim ℂ 6 src dst hd
  have h1 := bound1 w ((hw dim1 rep1 (by decide)).2 ind1)
  have h2 := bound2 w ((hw dim2 rep2 (by decide)).2 ind2)
  have h3 := bound3 w ((hw dim3 rep3 (by decide)).2 ind3)
  have h4 := bound4 w ((hw dim4 rep4 (by decide)).2 ind4)
  have h5 := bound5 w ((hw dim5 rep5 (by decide)).2 ind5)
  simp [Fin.sum_univ_succ, dim1, sub1, dim2, sub2, dim3, sub3, dim4, sub4, dim5, sub5] at h1 h2 h3 h4 h5
  linarith
