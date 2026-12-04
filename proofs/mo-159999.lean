import OMAStatements.S_mo_159999

namespace OMA.X_mo_159999
open MvPolynomial OMA.S_mo_159999

noncomputable def G : Fin 2 → MvPolynomial (Fin 2) ℂ :=
  ![X 1 + (X 0 - X 1 ^ 2) ^ 2, X 0 - X 1 ^ 2]

theorem GG (i : Fin 2) : eval₂Hom C G (G i) = X i := by
  fin_cases i <;> simp [G]

theorem coords (k : ℕ) : coordinates G (2 * k) = X ∧ coordinates G (2 * k + 1) = G := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    funext i
    show eval₂Hom C X (G i) = G i
    exact MvPolynomial.eval₂_eta (G i)
  | succ k ih =>
    have h1 : coordinates G (2 * (k + 1)) = X := by
      funext i
      show eval₂Hom C (coordinates G (2 * k + 1)) (G i) = X i
      rw [ih.2]; exact GG i
    refine ⟨h1, ?_⟩
    funext i
    show eval₂Hom C (coordinates G (2 * (k + 1))) (G i) = G i
    rw [h1]; exact MvPolynomial.eval₂_eta (G i)

theorem e0 : G 0 = X 1 + X 0 ^ 2 - C 2 * (X 0 * X 1 ^ 2) + X 1 ^ 4 := by
  rw [show (C 2 : MvPolynomial (Fin 2) ℂ) = 2 from map_ofNat C 2]
  simp [G]; ring

theorem c0 : coeff (Finsupp.single 1 4) (G 0) = 1 := by
  rw [e0]
  simp [coeff_X, coeff_C_mul, X_pow_eq_monomial, coeff_X_mul', Finsupp.single_eq_single_iff]

theorem c1 : coeff (Finsupp.single 1 2) (G 1) = -1 := by
  simp [G, coeff_X, coeff_X_pow, Finsupp.single_eq_single_iff]

theorem d0 : 4 ≤ totalDegree (G 0) := by
  have h : Finsupp.single (1 : Fin 2) 4 ∈ (G 0).support := by
    rw [mem_support_iff, c0]; exact one_ne_zero
  have := le_totalDegree h
  simpa using this

theorem d1 : totalDegree (G 1) = 2 := by
  apply le_antisymm
  · show totalDegree (X 0 - X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) ≤ 2
    refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
    · rw [totalDegree_X]; norm_num
    · exact le_trans (totalDegree_pow _ _) (by rw [totalDegree_X])
  · have h : Finsupp.single (1 : Fin 2) 2 ∈ (G 1).support := by
      rw [mem_support_iff, c1]; norm_num
    have := le_totalDegree h
    simpa using this

end OMA.X_mo_159999

open OMA.X_mo_159999 OMA.S_mo_159999 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159999.main) := by
  intro h
  have hn : Nonreducible G := by
    intro i
    fin_cases i
    · refine ⟨![0, 0], ![0, 1], rfl, ?_⟩
      simp [G]; norm_num
    · refine ⟨![0, 0], ![1, 0], rfl, ?_⟩
      simp [G]
  have ht := (h G hn).comp (Filter.tendsto_atTop_atTop_of_monotone
    (fun a b hab => by simp only; omega : Monotone (fun k : ℕ => 2 * k + 1))
    (fun b => ⟨b, by omega⟩))
  have hge : ∀ k : ℕ, (2 : ℝ) ≤ Real.log (MvPolynomial.totalDegree (coordinates G (2 * k + 1) 0) : ℝ) /
      Real.log (MvPolynomial.totalDegree (coordinates G (2 * k + 1) 1) : ℝ) := by
    intro k
    rw [(coords k).2, d1]
    have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    rw [le_div_iff₀ (by exact_mod_cast hl2)]
    have h4 : ((4 : ℕ) : ℝ) ≤ (MvPolynomial.totalDegree (G 0) : ℝ) := by exact_mod_cast d0
    have : Real.log 4 ≤ Real.log (MvPolynomial.totalDegree (G 0) : ℝ) :=
      Real.log_le_log (by norm_num) (by simpa using h4)
    have h42 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    push_cast
    linarith
  have := ge_of_tendsto ht (Filter.Eventually.of_forall hge)
  norm_num at this
