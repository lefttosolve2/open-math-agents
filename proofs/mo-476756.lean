import OMAStatements.S_mo_476756
import Mathlib

open Polynomial Matrix OMA.S_mo_476756
open scoped BigOperators Matrix

theorem OMA.solution : type_of% @OMA.S_mo_476756.main := by
  classical
  intro K _ n S hs hw
  let A : Matrix (Fin (n+1)) (Fin (n+1)) K :=
    Matrix.of (fun i j => (polynomial (S j)).coeff i)
  have hmonic (j : Fin (n+1)) : (polynomial (S j)).Monic :=
    monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hdeg (j : Fin (n+1)) : (polynomial (S j)).natDegree = n := by
    simp [polynomial, hs]
  have heval (a : K) (j : Fin (n+1)) :
      (polynomial (S j)).eval a = 0 ↔ a ∈ S j := by
    simp [polynomial, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  change A.det ≠ 0
  intro hA
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA
  have hc (i : Fin (n+1)) : ∑ j, v j * (polynomial (S j)).coeff i = 0 := by
    simpa [A, mulVec, dotProduct, mul_comm] using congrFun hv i
  have hp : ∑ j, C (v j) * polynomial (S j) = 0 := by
    apply Polynomial.ext
    intro m
    simp only [finsetSum_coeff, coeff_C_mul, coeff_zero]
    by_cases hm : m < n+1
    · exact hc ⟨m, hm⟩
    · apply Finset.sum_eq_zero
      intro j _
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega), mul_zero]
  let T := Finset.univ.filter fun i : Fin (n+1) => v i ≠ 0
  have hT : T.Nonempty := by
    by_contra hn
    apply hv0
    funext i
    by_contra hi
    exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let j := T.max' hT
  have hj : v j ≠ 0 := (Finset.mem_filter.mp (T.max'_mem hT)).2
  have hz (i : Fin (n+1)) (hi : j < i) : v i = 0 := by
    by_contra hn
    exact (not_lt_of_ge (T.le_max' i (by simp [T, hn]))) hi
  by_cases hj0 : j = 0
  · have h := hc (Fin.last n)
    rw [Finset.sum_eq_single j] at h
    · have hh : (polynomial (S j)).coeff n = 1 := by
        rw [← hdeg j]
        exact hmonic j
      exact hj (by simpa [hh] using h)
    · intro i _ hij
      have hi0 : i ≠ 0 := fun h => hij (h.trans hj0.symm)
      exact by rw [hz i (hj0.symm ▸ Fin.pos_iff_ne_zero.mpr hi0), zero_mul]
    · simp
  · obtain ⟨a, haj, ha⟩ := hw j hj0
    have h := congrArg (Polynomial.eval a) hp
    simp only [eval_finsetSum, eval_mul, eval_C, eval_zero] at h
    rw [Finset.sum_eq_single j] at h
    · exact hj ((mul_eq_zero.mp h).resolve_right (mt (heval a j).mp haj))
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with hi | hi
      · rw [(heval a i).mpr (ha i hi), mul_zero]
      · rw [hz i hi, zero_mul]
    · simp
