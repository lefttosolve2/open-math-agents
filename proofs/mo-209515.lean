import OMAStatements.S_mo_209515

open OMA.S_mo_209515
open scoped BigOperators Matrix

namespace OMA.P_mo_209515

lemma parity (n : ℕ) (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℤ)
    (h : IsConferenceMatrix C) : Even n := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro he
    have := congrArg Fin.val he
    simp [i, j] at this
  have hz := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i j) h.2.2
  have hz' : ∑ k, C i k * C j k = 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hij] using hz
  have hz2 : ∑ k, (↑(C i k * C j k) : ZMod 2) = 0 := by
    rw [← Int.cast_sum, hz']
    simp
  have hneg : (-1 : ZMod 2) = 1 := by decide
  have hsum : (∑ k : Fin n, ((↑(C i k * C j k) : ZMod 2) +
      (if k = i then 1 else 0) + (if k = j then 1 else 0))) =
      ∑ _k : Fin n, (1 : ZMod 2) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hki : k = i
    · subst k
      simp [h.1 i, hij]
    by_cases hkj : k = j
    · subst k
      simp [h.1 j, hij.symm]
    · rcases h.2.1 i k (Ne.symm hki) with hi | hi <;>
      rcases h.2.1 j k (Ne.symm hkj) with hj | hj <;>
      simp only [hi, hj, Int.cast_mul, Int.cast_one, Int.cast_neg, hneg,
        mul_one, if_neg hki, if_neg hkj, add_zero]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hz2] at hsum
  simp at hsum
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  exact ZMod.natCast_eq_zero_iff_even.mp (by simpa [htwo] using hsum.symm)

lemma preserve (n : ℕ) (C : Matrix (Fin n) (Fin n) ℤ) (s : Fin n → ℤ)
    (σ : Equiv.Perm (Fin n)) (h : IsConferenceMatrix C)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    IsConferenceMatrix (Matrix.of fun i j => s i * s j * C (σ i) (σ j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp [h.1]
  · intro i j hij
    rcases hs i with hi | hi <;> rcases hs j with hj | hj <;>
      rcases h.2.1 (σ i) (σ j) (fun he => hij (σ.injective he)) with hc | hc <;>
      simp [hi, hj, hc]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have hsquare (k : Fin n) : s k * s k = 1 := by
      rcases hs k with hk | hk <;> simp [hk]
    calc
      _ = ∑ k, (s i * s j) * (C (σ i) (σ k) * C (σ j) (σ k)) := by
        apply Finset.sum_congr rfl
        intro k _
        calc
          _ = (s k * s k) * ((s i * s j) * (C (σ i) (σ k) * C (σ j) (σ k))) := by ring
          _ = _ := by rw [hsquare, one_mul]
      _ = (s i * s j) * ∑ k, C (σ i) (σ k) * C (σ j) (σ k) := by
        rw [Finset.mul_sum]
      _ = (s i * s j) * ∑ k, C (σ i) k * C (σ j) k := by
        rw [Equiv.sum_comp (σ : Fin n ≃ Fin n) (fun k => C (σ i) k * C (σ j) k)]
      _ = _ := by
        have hC := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M (σ i) (σ j)) h.2.2
        change (∑ k, C (σ i) k * C (σ j) k) = _ at hC
        rw [hC]
        by_cases he : i = j
        · subst j
          simp [hsquare, Matrix.smul_apply]
        · have he' : σ i ≠ σ j := fun h' => he (σ.injective h')
          simp [Matrix.smul_apply, Matrix.one_apply_ne he, Matrix.one_apply_ne he']

end OMA.P_mo_209515

theorem OMA.solution : type_of% @OMA.S_mo_209515.main := by
  refine ⟨OMA.P_mo_209515.parity, OMA.P_mo_209515.preserve, ?_, ?_, ?_⟩
  · refine ⟨!![0,1;1,0], ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> decide
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Matrix.smul_apply]
  · refine ⟨!![0,1,1,1;-1,0,1,-1;-1,-1,0,1;-1,1,-1,0], ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> decide
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Matrix.smul_apply]
  · refine ⟨!![0,1,1,1,1,1;1,0,1,-1,-1,1;1,1,0,1,-1,-1;1,-1,1,0,1,-1;1,-1,-1,1,0,1;1,1,-1,-1,1,0], ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> decide
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Matrix.smul_apply]
