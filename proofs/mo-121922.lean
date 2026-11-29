import OMAStatements.S_mo_121922

open OMA.S_mo_121922

private lemma linear_nonnegative {n : ℕ} (L : Joint n →ₗ[ℝ] ℝ)
    (h : ∀ p ∈ stdSimplex ℝ (Fin n), 0 ≤ L (productLaw p)) :
    ∀ P ∈ mixtures n, 0 ≤ L P := by
  apply closure_minimal
  · apply convexHull_min
    · rintro P ⟨p, hp, rfl⟩
      exact h p hp
    · exact convex_halfSpace_ge ⟨L.map_add, L.map_smul⟩ 0
  · exact isClosed_le continuous_const L.continuous_of_finiteDimensional

private lemma expectation_nonnegative (n : ℕ) (P : Joint n) (hp : P ∈ mixtures n)
    (h : Fin n → ℝ) : 0 ≤ expectation P h := by
  let L : Joint n →ₗ[ℝ] ℝ :=
    ∑ i : Fin n, ∑ j : Fin n, (h i * h j) • LinearMap.proj (i, j)
  have hL (Q : Joint n) : L Q = expectation Q h := by
    simp [L, expectation, LinearMap.sum_apply, smul_eq_mul]
  rw [← hL]
  apply linear_nonnegative L _ P hp
  intro p _
  rw [hL]
  have he : expectation (productLaw p) h = (∑ i : Fin n, h i * p i) ^ 2 := by
    unfold expectation productLaw
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  exact sq_nonneg _

private lemma cycle_min (a b c d e : ℝ) (ha : 0 ≤ a)
    (hb : a ≤ b) (hc : a ≤ c) (hd : a ≤ d) (he : a ≤ e) :
    0 ≤ (a + b + c + d + e) ^ 2 - 4 * (a*b + b*c + c*d + d*e + e*a) := by
  have hc₁ := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr he)
  have hc₂ := mul_nonneg ha
    (add_nonneg (add_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc))
      (add_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr he)))
  nlinarith only [sq_nonneg (b + d - (c + e)), hc₁, hc₂, sq_nonneg a]

private lemma cycle_nonnegative (a b c d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ (a + b + c + d + e) ^ 2 - 4 * (a*b + b*c + c*d + d*e + e*a) := by
  let v : Fin 5 → ℝ := ![a, b, c, d, e]
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  have hv (j : Fin 5) := hi j (Finset.mem_univ j)
  fin_cases i
  · exact cycle_min a b c d e ha (hv 1) (hv 2) (hv 3) (hv 4)
  · convert cycle_min b c d e a hb (hv 2) (hv 3) (hv 4) (hv 0) using 1; ring
  · convert cycle_min c d e a b hc (hv 3) (hv 4) (hv 0) (hv 1) using 1; ring
  · convert cycle_min d e a b c hd (hv 4) (hv 0) (hv 1) (hv 2) using 1; ring
  · convert cycle_min e a b c d he (hv 0) (hv 1) (hv 2) (hv 3) using 1; ring

private lemma certificate : ∀ P ∈ mixtures 5, 0 ≤ cycleGap P := by
  let entry (i j : Fin 5) : Joint 5 →ₗ[ℝ] ℝ := LinearMap.proj (i, j)
  let L : Joint 5 →ₗ[ℝ] ℝ :=
    (∑ i : Fin 5, ∑ j : Fin 5, entry i j) -
      (4 : ℝ) • (entry 0 1 + entry 1 2 + entry 2 3 + entry 3 4 + entry 4 0)
  have hL (P : Joint 5) : L P = cycleGap P := by
    simp [L, entry, cycleGap, LinearMap.sum_apply, smul_eq_mul]
    ring
  intro P hp
  rw [← hL]
  apply linear_nonnegative L _ P hp
  intro p hp
  rw [hL]
  have he : cycleGap (productLaw p) =
      (p 0 + p 1 + p 2 + p 3 + p 4) ^ 2 -
        4 * (p 0 * p 1 + p 1 * p 2 + p 2 * p 3 + p 3 * p 4 + p 4 * p 0) := by
    simp [cycleGap, productLaw, Fin.sum_univ_succ]
    ring
  rw [he]
  exact cycle_nonnegative _ _ _ _ _ (hp.1 0) (hp.1 1) (hp.1 2) (hp.1 3) (hp.1 4)

private noncomputable def sample : Joint 5 := fun (i, j) =>
  if i.val = j.val then 7 / 75
  else if (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val then 4 / 75
  else 0

private lemma thirdSucc : Fin.succ (2 : Fin 4) = (3 : Fin 5) := by decide
private lemma fourthSucc : (Fin.succ (2 : Fin 3)).succ = (4 : Fin 5) := by decide

set_option maxHeartbeats 1000000 in
private lemma sample_positive (h : Fin 5 → ℝ) : 0 ≤ expectation sample h := by
  have h0 := mul_nonneg (show 0 ≤ (7 / 75 : ℝ) by norm_num)
    (sq_nonneg (h 0 + (4 / 7) * h 1 + (4 / 7) * h 4))
  have h1 := mul_nonneg (show 0 ≤ (33 / 525 : ℝ) by norm_num)
    (sq_nonneg (h 1 + (28 / 33) * h 2 - (16 / 33) * h 4))
  have h2 := mul_nonneg (show 0 ≤ (119 / 2475 : ℝ) by norm_num)
    (sq_nonneg (h 2 + (132 / 119) * h 3 + (64 / 119) * h 4))
  have h3 := mul_nonneg (show 0 ≤ (305 / 8925 : ℝ) by norm_num)
    (sq_nonneg (h 3 + (44 / 61) * h 4))
  have h4 := mul_nonneg (show 0 ≤ (1 / 61 : ℝ) by norm_num) (sq_nonneg (h 4))
  norm_num [sample, expectation, Fin.sum_univ_succ, thirdSucc, fourthSucc]
  nlinarith only [h0, h1, h2, h3, h4]

theorem OMA.solution : type_of% @OMA.S_mo_121922.main := by
  refine ⟨expectation_nonnegative, certificate, sample, ?_, sample_positive, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [sample]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [sample]
    · norm_num [sample, Fin.sum_univ_succ]
  · norm_num [sample, cycleGap, Fin.sum_univ_succ]
  · intro h
    have hgap := certificate sample h
    norm_num [sample, cycleGap, Fin.sum_univ_succ] at hgap
