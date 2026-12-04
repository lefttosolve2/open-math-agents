import OMAStatements.S_mo_313576
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313576.main := by
  intro d hd
  refine ⟨?_, fun z hz => ⟨fun y => ?_, ?_⟩⟩
  · show Function.Bijective (fun x : ℂ => 0 * x ^ d + x)
    simp only [zero_mul, zero_add]
    exact Function.bijective_id
  · classical
    let q : Polynomial ℂ := Polynomial.C z * Polynomial.X ^ d + Polynomial.X - Polynomial.C y
    have hcoeff : q.coeff d = z := by
      simp [q, Polynomial.coeff_X, Polynomial.coeff_C]
      rw [if_neg (show ¬(1 = d) by omega), if_neg (show ¬(d = 0) by omega)]
      ring
    have hq : q ≠ 0 := fun h => hz (by rw [← hcoeff, h, Polynomial.coeff_zero])
    have hdeg : q.natDegree ≤ d := by
      refine (Polynomial.natDegree_sub_le _ _).trans
        (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · exact Polynomial.natDegree_C_mul_X_pow_le z d
      · exact Polynomial.natDegree_X_le.trans (by omega)
      · rw [Polynomial.natDegree_C]
        omega
    have hsub : {x : ℂ | z * x ^ d + x = y} ⊆ (↑q.roots.toFinset : Set ℂ) := by
      intro x hx
      have hx' : z * x ^ d + x = y := hx
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq,
        Polynomial.IsRoot.def, q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [hx', sub_self]
    calc {x : ℂ | z * x ^ d + x = y}.ncard ≤ (↑q.roots.toFinset : Set ℂ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = q.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ ≤ d := hdeg
  · classical
    have hk : 0 < d - 1 := by omega
    have hz' : (-1/z : ℂ) ≠ 0 := div_ne_zero (by norm_num) hz
    have hζ := Complex.isPrimitiveRoot_exp (d-1) (by omega)
    have hnd := hζ.nthRoots_nodup hz'
    have hcard : Multiset.card (Polynomial.nthRoots (d-1) (-1/z)) = d - 1 := by
      rw [hζ.card_nthRoots, if_pos (IsAlgClosed.exists_pow_nat_eq _ hk)]
    have hS : {x : ℂ | z * x ^ d + x = 0} =
        insert 0 (↑(Polynomial.nthRoots (d-1) (-1/z)).toFinset : Set ℂ) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_nthRoots hk]
      have hx : z * x ^ d + x = x * (z * x ^ (d-1) + 1) := by
        obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring
      rw [hx, mul_eq_zero, eq_div_iff hz]
      apply or_congr_right
      constructor <;> intro h <;> linear_combination h
    have h0 : (0:ℂ) ∉ (↑(Polynomial.nthRoots (d-1) (-1/z)).toFinset : Set ℂ) := by
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hk,
        zero_pow hk.ne']
      exact fun h => hz' h.symm
    rw [hS, Set.ncard_insert_of_notMem h0, Set.ncard_coe_finset,
      Multiset.toFinset_card_of_nodup hnd, hcard]
    omega
