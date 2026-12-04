import OMAStatements.S_mo_474725

namespace OMA.X_mo_474725

open OMA.S_mo_474725 Finset

private def cell (h i r t : ℕ) : ℕ :=
  if i+t = r ∧ r < h then 1 else 0

private theorem row_sum (h i r T : ℕ) :
    (∑ t ∈ range T, cell h i r t) = if i ≤ r ∧ r < i+T ∧ r < h then 1 else 0 := by
  by_cases hr : i ≤ r ∧ r < h
  · have he (t : ℕ) : (i+t = r ∧ r < h) ↔ t = r-i := by omega
    simp_rw [cell, he, sum_ite_eq', mem_range]
    split <;> split <;> omega
  · have he (t : ℕ) : ¬ (i+t = r ∧ r < h) := by omega
    simp_rw [cell, if_neg (he _), sum_const_zero]
    split <;> omega

private theorem col_sum (h i t R : ℕ) :
    (∑ r ∈ range R, cell h i r t) = if i+t < R ∧ i+t < h then 1 else 0 := by
  by_cases ht : i+t < h
  · have he (r : ℕ) : (i+t = r ∧ r < h) ↔ i+t = r := by omega
    simp [cell, he, ht]
  · have he (r : ℕ) : ¬ (i+t = r ∧ r < h) := by omega
    simp [cell, he, ht]

private theorem column_rows {h i H : ℕ} (hi : i ≤ h) (hh : h ≤ H) (r : ℕ) :
    column i r + ∑ t ∈ range H, cell h i r t = column h r := by
  rw [row_sum]
  unfold column
  split <;> split <;> split <;> omega

private theorem column_weight {h i H : ℕ} (hh : h ≤ H) (t : ℕ) :
    (∑ r ∈ range H, cell h i r t) = column (h-i) t := by
  rw [col_sum]
  unfold column
  split <;> split <;> omega

private theorem column_strict (h i r t : ℕ) :
    column i (r+1) + ∑ s ∈ range (t+1), cell h i (r+1) s ≤
      column i r + ∑ s ∈ range t, cell h i r s := by
  rw [row_sum, row_sum]
  unfold column
  split <;> split <;> split <;> split <;> omega

private theorem column_lattice (h i r t : ℕ) :
    (∑ q ∈ range (r+1), cell h i q (t+1)) ≤ ∑ q ∈ range r, cell h i q t := by
  rw [col_sum, col_sum]
  split <;> split <;> omega

private theorem split_witness {m : ℕ} (h : Fin m → ℕ) (μ ν : ℕ → ℕ)
    (hn : jackZeroCoeff h μ ν ≠ 0) :
    ∃ i : (j : Fin m) → Fin (h j+1),
      (∑ j, (column (i j).val, column (h j-(i j).val))) = (μ,ν) := by
  classical
  unfold jackZeroCoeff splitColumn at hn
  rw [Fintype.prod_sum] at hn
  simp only [AddMonoidAlgebra.prod_single, prod_const_one, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hn
  by_contra! he
  exact hn (sum_eq_zero fun i _ => if_neg (he i))

private theorem cert {m : ℕ} (h : Fin m → ℕ) (μ ν : ℕ → ℕ)
    (i : (j : Fin m) → Fin (h j+1))
    (he : (∑ j, (column (i j).val, column (h j-(i j).val))) = (μ,ν)) :
    Certificate (heightSum h) μ ν := by
  let H := ∑ j, h j
  have hi (j : Fin m) : (i j).val ≤ h j := Nat.le_of_lt_succ (i j).isLt
  have hh (j : Fin m) : h j ≤ H := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hm (r : ℕ) : μ r = ∑ j, column (i j).val r := by
    simpa only [Prod.fst_sum, Finset.sum_apply] using congrArg (fun p : (ℕ → ℕ) × (ℕ → ℕ) => p.1 r) he.symm
  have hw (t : ℕ) : ν t = ∑ j, column (h j-(i j).val) t := by
    simpa only [Prod.snd_sum, Finset.sum_apply] using congrArg (fun p : (ℕ → ℕ) × (ℕ → ℕ) => p.2 t) he.symm
  let A (r t : ℕ) := ∑ j, cell (h j) (i j).val r t
  have hx (r T : ℕ) : (∑ t ∈ range T, A r t) =
      ∑ j, ∑ t ∈ range T, cell (h j) (i j).val r t := sum_comm
  have hy (t R : ℕ) : (∑ r ∈ range R, A r t) =
      ∑ j, ∑ r ∈ range R, cell (h j) (i j).val r t := sum_comm
  refine ⟨H, H, A, ?_, ?_, ?_, ?_, ?_⟩
  · intro r t hrt
    apply sum_eq_zero
    intro j _
    unfold cell
    have hj := hh j
    split <;> omega
  · intro r
    rw [hm, hx, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => column_rows (hi j) (hh j) r
  · intro t
    rw [hw, hy]
    exact sum_congr rfl fun j _ => column_weight (hh j) t
  · intro r t
    rw [hm, hm, hx, hx, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun j _ => column_strict (h j) (i j).val r t
  · intro r t
    rw [hy, hy]
    exact sum_le_sum fun j _ => column_lattice (h j) (i j).val r t

end OMA.X_mo_474725

open OMA.X_mo_474725 in
theorem OMA.solution : type_of% @OMA.S_mo_474725.main := by
  intro m h μ ν hn
  obtain ⟨i, hi⟩ := split_witness h μ ν hn
  exact cert h μ ν i hi
