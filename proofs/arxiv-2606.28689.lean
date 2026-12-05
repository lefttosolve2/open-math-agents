import OMAStatements.S_arxiv_2606_28689

namespace OMA.P_arxiv_2606_28689

open OMA.S_arxiv_2606_28689

theorem solution : ∀ (n : ℕ), 1 ≤ n →
    ∀ (T : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ),
    (∀ x y, T x y = T y x) →
    (∀ ℓ : Fin (n + 1) → ℝ, 0 < ℓ 0 → mink n ℓ ℓ = 0 → T ℓ ℓ = 0) →
    ∃ c : ℝ, ∀ x y, T x y = c * mink n x y := by
  intro n _ T hsym hnull
  let e : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun k => Pi.single k 1
  let c : ℝ := -T (e 0) (e 0)
  have hT00 : T (e 0) (e 0) = -c := by simp [c]
  have hT0i_ii : ∀ i : Fin n, T (e 0) (e i.succ) = 0 ∧ T (e i.succ) (e i.succ) = c := by
    intro i
    have hplus : T (e 0 + e i.succ) (e 0 + e i.succ) = 0 := by
      apply hnull
      · simp [e]
      · simp [mink, e, Pi.single_apply]
    have hminus : T (e 0 - e i.succ) (e 0 - e i.succ) = 0 := by
      apply hnull
      · simp [e]
      · simp [mink, e, Pi.single_apply]
    have hp : T (e 0) (e 0) + 2 * T (e 0) (e i.succ) + T (e i.succ) (e i.succ) = 0 := by
      have := hplus
      simp only [map_add, LinearMap.add_apply] at this
      have hji := hsym (e i.succ) (e 0)
      linarith
    have hm : T (e 0) (e 0) - 2 * T (e 0) (e i.succ) + T (e i.succ) (e i.succ) = 0 := by
      have := hminus
      simp only [map_sub, LinearMap.sub_apply] at this
      have hji := hsym (e i.succ) (e 0)
      linarith
    constructor <;> linarith
  have hTij : ∀ i j : Fin n, i ≠ j → T (e i.succ) (e j.succ) = 0 := by
    intro i j hij
    let ℓ : Fin (n + 1) → ℝ := Real.sqrt 2 • e 0 + e i.succ + e j.succ
    have hℓ0 : 0 < ℓ 0 := by
      simp [ℓ, e]
    have hℓmink : mink n ℓ ℓ = 0 := by
      have h0 : ℓ 0 = Real.sqrt 2 := by simp [ℓ, e]
      have hsucc : ∀ k : Fin n, ℓ k.succ = (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
        intro k
        simp [ℓ, e, Pi.single_apply, Fin.succ_inj]
      have hsq : ∀ k : Fin n, ℓ k.succ * ℓ k.succ = (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
        intro k
        rw [hsucc k]
        by_cases hki : k = i
        · subst hki
          simp [hij]
        · by_cases hkj : k = j
          · subst hkj
            simp [hki]
          · simp [hki, hkj]
      simp only [mink, h0, hsq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hTℓ : T ℓ ℓ = 0 := hnull ℓ hℓ0 hℓmink
    have hexp : T ℓ ℓ = (Real.sqrt 2 * Real.sqrt 2) * T (e 0) (e 0) +
        T (e i.succ) (e i.succ) + T (e j.succ) (e j.succ) + 2 * T (e i.succ) (e j.succ) := by
      simp only [ℓ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      have h0i := (hT0i_ii i).1
      have h0j := (hT0i_ii j).1
      have hi0 : T (e i.succ) (e 0) = 0 := by rw [hsym]; exact h0i
      have hj0 : T (e j.succ) (e 0) = 0 := by rw [hsym]; exact h0j
      have hji := hsym (e j.succ) (e i.succ)
      rw [h0i, h0j, hi0, hj0, hji]
      ring
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [hexp, hsq2, hT00, (hT0i_ii i).2, (hT0i_ii j).2] at hTℓ
    linarith
  have hdecomp : ∀ x : Fin (n + 1) → ℝ, x = x 0 • e 0 + ∑ i : Fin n, x i.succ • e i.succ := by
    intro x
    ext k
    refine Fin.cases ?_ ?_ k
    · simp [e]
    · intro j
      simp [e, Pi.single_apply, Fin.succ_inj]
  have hT_e0 : ∀ y : Fin (n + 1) → ℝ, T (e 0) y = -c * y 0 := by
    intro y
    conv_lhs => rw [hdecomp y]
    rw [map_add, map_smul, map_sum, smul_eq_mul, hT00]
    have hsum0 : ∑ j : Fin n, T (e 0) (y j.succ • e j.succ) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, (hT0i_ii j).1, smul_zero]
    rw [hsum0, add_zero]
    ring
  have hT_ei : ∀ (i : Fin n) (y : Fin (n + 1) → ℝ), T (e i.succ) y = c * y i.succ := by
    intro i y
    conv_lhs => rw [hdecomp y]
    rw [map_add, map_smul, map_sum, smul_eq_mul, hsym (e i.succ) (e 0), (hT0i_ii i).1, mul_zero,
      zero_add, Finset.sum_eq_single i]
    · rw [map_smul, smul_eq_mul, (hT0i_ii i).2]; ring
    · intro j _ hji
      rw [map_smul, hTij i j hji.symm, smul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  refine ⟨c, fun x y => ?_⟩
  conv_lhs => rw [hdecomp x]
  rw [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    smul_eq_mul, hT_e0 y]
  have hsum_eq : ∑ i : Fin n, (T (x i.succ • e i.succ)) y = ∑ i : Fin n, c * (x i.succ * y i.succ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hT_ei i y]
    ring
  rw [hsum_eq, mink, mul_add, Finset.mul_sum]
  congr 1
  ring

end OMA.P_arxiv_2606_28689

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28689.main := OMA.P_arxiv_2606_28689.solution
