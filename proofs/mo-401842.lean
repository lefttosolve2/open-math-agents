import OMAStatements.S_mo_401842

/-!
Tony Huynh's answer constructs weighted half graphs with a single underlying
perfect matching. The subdiagonal alone suffices to supply the internal
degrees. Assign multiplicity d to those entries and the two end diagonal
entries. The only nonzero permanent term is the diagonal product.

Source: https://mathoverflow.net/questions/401842
-/

open OMA.S_mo_401842

namespace OMA.MO401842

private def multiplicities (d k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℕ :=
  fun i j =>
    if i = j then
      if i.val = 0 ∨ i.val = k + 1 then d else 1
    else if j.val + 1 = i.val then d else 0

private theorem eq_one_of_decreasing {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : ∀ i, (p i).val ≤ i.val) : p = 1 := by
  have hfix (a : ℕ) : ∀ i : Fin n, i.val = a → p i = i := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro i hi
      by_contra hn
      have hlt : (p i).val < a := by
        have hh := h i
        have hne : (p i).val ≠ i.val := fun hEq => hn (Fin.ext hEq)
        omega
      exact hn (p.injective (ih (p i).val hlt (p i) rfl))
  ext i
  exact congrArg Fin.val (hfix i.val i rfl)

private theorem row_degree (d k : ℕ) (i : Fin (k + 2)) :
    d ≤ ∑ j, multiplicities d k i j := by
  by_cases hi : i.val = 0
  · have hdiag : multiplicities d k i i = d := by simp [multiplicities, hi]
    refine hdiag.symm.le.trans ?_
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · let j : Fin (k + 2) := ⟨i.val - 1, by omega⟩
    have hstep : j.val + 1 = i.val := by dsimp [j]; omega
    have hij : i ≠ j := fun h => by
      have he := congrArg Fin.val h
      omega
    have hedge : multiplicities d k i j = d := by simp [multiplicities, hij, hstep]
    refine hedge.symm.le.trans ?_
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

private theorem column_degree (d k : ℕ) (j : Fin (k + 2)) :
    d ≤ ∑ i, multiplicities d k i j := by
  by_cases hj : j.val = k + 1
  · have hdiag : multiplicities d k j j = d := by simp [multiplicities, hj]
    refine hdiag.symm.le.trans ?_
    exact Finset.single_le_sum (f := fun i => multiplicities d k i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  · let i : Fin (k + 2) := ⟨j.val + 1, by have := j.isLt; omega⟩
    have hij : i ≠ j := fun h => by
      have he := congrArg Fin.val h
      change j.val + 1 = j.val at he
      omega
    have hedge : multiplicities d k i j = d := by simp [multiplicities, i, hij]
    refine hedge.symm.le.trans ?_
    exact Finset.single_le_sum (f := fun i => multiplicities d k i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem diagonal_product (d k : ℕ) :
    ∏ i, multiplicities d k i i = d ^ 2 := by
  let l : Fin (k + 2) := Fin.last (k + 1)
  have hl : l.val = k + 1 := rfl
  have moved :
      (∏ i ∈ ({0, l} : Finset (Fin (k+2))), multiplicities d k i i) =
        ∏ i, multiplicities d k i i := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    have h0 : i.val ≠ 0 := fun he => hi (by
      have hEq : i = 0 := Fin.ext he
      simp [hEq])
    have h1 : i.val ≠ k + 1 := fun he => hi (by
      have hEq : i = l := Fin.ext (he.trans hl.symm)
      simp [hEq])
    simp [multiplicities, h0, h1]
  have hdist : (0 : Fin (k+2)) ∉ ({l} : Finset (Fin (k+2))) := by
    intro h
    have hn : (0 : Fin (k+2)) = l := Finset.mem_singleton.1 h
    have hv := congrArg Fin.val hn
    change 0 = k + 1 at hv
    omega
  rw [← moved, Finset.prod_insert hdist, Finset.prod_singleton]
  simp [multiplicities, hl, pow_two]

private theorem count_matchings (d k : ℕ) :
    perfectMatchings (multiplicities d k) = d ^ 2 := by
  classical
  unfold perfectMatchings
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (k+2)))]
  · simpa using diagonal_product d k
  · intro p _ hp
    have h : ∃ i : Fin (k+2), i.val < (p i).val := by
      by_contra! hh
      exact hp (eq_one_of_decreasing p hh)
    obtain ⟨i, hi⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hne : i ≠ p i := fun h => (ne_of_lt hi) (congrArg Fin.val h)
    have hstep : (p i).val + 1 ≠ i.val := by omega
    simp [multiplicities, hne, hstep]
  · simp

private theorem square_lt_factorial {d : ℕ} (hd : 4 ≤ d) : d ^ 2 < d.factorial := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 4 := ⟨d-4, by omega⟩
  clear hd
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+4 = k+4+1 by omega, Nat.factorial_succ]
    have hsmall : k+4+1 ≤ (k+4)^2 := by nlinarith
    calc
      (k+4+1)^2 ≤ (k+4+1)*(k+4)^2 := by
        simpa only [pow_two] using Nat.mul_le_mul_left (k+4+1) hsmall
      _ < (k+4+1)*(k+4).factorial := Nat.mul_lt_mul_of_pos_left ih (by omega)

end OMA.MO401842

theorem OMA.solution : type_of% @OMA.S_mo_401842.main := by
  intro d hd N
  open OMA.MO401842 in
  refine ⟨N+2, by omega, multiplicities d N, row_degree d N, column_degree d N, ?_,
    count_matchings d N, square_lt_factorial hd⟩
  refine ⟨0, 0, ?_⟩
  simp [multiplicities]
  omega
