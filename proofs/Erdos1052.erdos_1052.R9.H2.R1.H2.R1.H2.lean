import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R1_H2_R1
import Mathlib.Order.WellQuasiOrder

private lemma tupleBound (ι : Type) [Fintype ι] :
    ∃ B : ℕ, ∀ x : ι → ℕ, (∀ i, 0 < x i) →
      (∏ i, (1 + x i)) = 2 * ∏ i, x i → (∏ i, x i) ≤ B := by
  classical
  let S : Set (ι → ℕ) := {x | (∀ i, 0 < x i) ∧ (∏ i, (1 + x i)) = 2 * ∏ i, x i}
  have hanti : IsAntichain (· ≤ ·) S := by
    intro x hx y hy hne hxy
    obtain ⟨px, ex⟩ := hx
    obtain ⟨py, ey⟩ := hy
    have hstrict : ∃ i, x i < y i := by
      by_contra! h
      exact hne (le_antisymm hxy h)
    obtain ⟨j, hj⟩ := hstrict
    have hprod : (∏ i, (1 + y i) * x i) < ∏ i, (1 + x i) * y i := by
      apply Finset.prod_lt_prod
      · intro i _
        exact Nat.mul_pos (by omega) (px i)
      · intro i _
        have := hxy i
        simpa only [Nat.add_mul, Nat.one_mul, Nat.mul_comm (y i) (x i), Nat.add_le_add_iff_right] using this
      · exact ⟨j, Finset.mem_univ _, by nlinarith only [hj]⟩
    simp only [Finset.prod_mul_distrib, ex, ey] at hprod
    nlinarith only [hprod]
  have hfin := WellQuasiOrderedLE.finite_of_isAntichain hanti
  exact ⟨hfin.toFinset.sup (fun x => ∏ i, x i), fun x hp he =>
    Finset.le_sup (f := fun x => ∏ i, x i) (hfin.mem_toFinset.mpr ⟨hp, he⟩)⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R9_H2_R1_H2_R1.H2 := by
  classical
  intro K
  choose B hB using fun n : ℕ => tupleBound (Option (Fin n))
  refine ⟨(Finset.range (K + 1)).sup B, ?_⟩
  intro m p hm hp hc he
  let e := (Fintype.equivFin (↥m.primeFactors)).symm
  let v (q : ↥m.primeFactors) := q.val ^ m.factorization q.val
  let x : Option (Fin (Fintype.card (↥m.primeFactors))) → ℕ :=
    fun i => i.elim p (fun j => v (e j))
  have hv : (∏ j, v (e j)) = m := by
    rw [e.prod_comp v]
    exact (Nat.prod_primeFactors_coe_pow_factorization hm.ne').symm
  have hs : (∏ j, (1 + v (e j))) = ∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q) := by
    rw [e.prod_comp (fun q => 1 + v q)]
    exact Finset.prod_coe_sort m.primeFactors (fun q => 1 + q ^ m.factorization q)
  have hx : (∏ i, x i) = p * m := by
    simp only [Fintype.prod_option, x, Option.elim, hv]
  have hpos : ∀ i, 0 < x i := by
    intro i
    cases i with
    | none => exact hp
    | some j => exact pow_pos (Nat.prime_of_mem_primeFactors (e j).property).pos _
  have h := hB _ x hpos (by
    rw [hx, Fintype.prod_option]
    change (1 + p) * (∏ j, (1 + v (e j))) = _
    rw [hs]
    nlinarith only [he])
  rw [hx] at h
  apply le_trans (Nat.le_mul_of_pos_left m hp)
  apply h.trans
  apply Finset.le_sup (f := B)
  simpa using hc
