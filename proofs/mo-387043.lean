import OMAStatements.S_mo_387043

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator BigOperators

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private noncomputable def D {n : ℕ} (a : Fin n → ℝ) (s : ℝ) : Mat n :=
  diagonal fun i => Real.exp (s * a i)

private lemma exp_spec {n : ℕ} {A : Mat n} (h : A.IsHermitian) (s : ℝ) :
    exp (s • A) = (h.eigenvectorUnitary : Mat n) * D h.eigenvalues s *
      star (h.eigenvectorUnitary : Mat n) := by
  let U := h.eigenvectorUnitary
  have hs : A = (U : Mat n) * diagonal h.eigenvalues * star (U : Mat n) := h.spectral_theorem
  conv_lhs => rw [hs, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
  have he : exp ((U : Mat n) * diagonal (s • h.eigenvalues) * star (U : Mat n)) =
      (U : Mat n) * exp (diagonal (s • h.eigenvalues)) * star (U : Mat n) :=
    Matrix.exp_units_conj (Unitary.toUnits U) _
  rw [he, Matrix.exp_diagonal]
  unfold D
  congr 2
  apply congrArg diagonal
  funext i
  simp [Real.exp_eq_exp_ℝ, exp_eq_tsum_rat, smul_eq_mul]

private lemma entry_bound {n : ℕ} (i j : Fin n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : Mat n, |M i j| ≤ K * ‖M‖ := by
  let L : Mat n →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  obtain ⟨K, hK, he⟩ := L.bound
  exact ⟨K, hK.le, he⟩

private lemma norm_bound {n : ℕ} (b : Fin n → Fin n → ℝ) :
    ∃ C : ℝ, ∀ M : Mat n, (∀ i j, |M i j| ≤ b i j) → ‖M‖ ≤ C := by
  refine ⟨∑ i, ∑ j, b i j * ‖(Matrix.single i j 1 : Mat n)‖, ?_⟩
  intro M hb
  calc
    ‖M‖ = ‖∑ i, ∑ j, single i j (M i j)‖ := congrArg _ (matrix_eq_sum_single M)
    _ ≤ _ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        have hs : single i j (M i j) = M i j • (single i j 1 : Mat n) := by
          simp [smul_single]
        rw [hs, norm_smul]
        exact mul_le_mul_of_nonneg_right (hb i j) (norm_nonneg _)))

private noncomputable def coreM {n : ℕ} (a b : Fin n → ℝ) (W : Mat n) (t : ℝ) :=
  D a (t / 2) * W * D b (t / 2)

private lemma core_entry {n : ℕ} (a b : Fin n → ℝ) (W : Mat n) (t : ℝ) (i j : Fin n) :
    coreM a b W t i j = W i j * Real.exp (t / 2 * (a i + b j)) := by
  simp only [coreM, D, mul_diagonal, diagonal_mul, mul_add, Real.exp_add]
  ring

private lemma gram {n : ℕ} {A B : Mat n} (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ) :
    ‖exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B)‖ =
    ‖coreM ha.eigenvalues hb.eigenvalues
      (star (ha.eigenvectorUnitary : Mat n) * (hb.eigenvectorUnitary : Mat n)) t‖ ^ 2 := by
  let X := exp ((t / 2) • A)
  let Y := exp ((t / 2) • B)
  have hx : star X = X := (ha.smul (show IsSelfAdjoint (t / 2) from by rfl)).exp
  have hy : star Y = Y := (hb.smul (show IsSelfAdjoint (t / 2) from by rfl)).exp
  have hxx : exp (t • A) = X * X := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]
  have hg : Y * (X * X) * Y = star (X * Y) * (X * Y) := by
    rw [star_mul, hx, hy]; simp only [mul_assoc]
  rw [hxx, hg, CStarRing.norm_star_mul_self, sq]
  congr 1 <;>
    (dsimp only [X,Y]; rw [exp_spec ha, exp_spec hb]
     have he : (ha.eigenvectorUnitary : Mat n) *
         coreM ha.eigenvalues hb.eigenvalues
          (star (ha.eigenvectorUnitary : Mat n) * (hb.eigenvectorUnitary : Mat n)) t *
         ((star hb.eigenvectorUnitary : unitary (Mat n)) : Mat n) =
         ((ha.eigenvectorUnitary : Mat n) * D ha.eigenvalues (t / 2) * star (ha.eigenvectorUnitary : Mat n)) *
         ((hb.eigenvectorUnitary : Mat n) * D hb.eigenvalues (t / 2) * star (hb.eigenvectorUnitary : Mat n)) := by
       simp only [coreM, Unitary.coe_star, mul_assoc]
     rw [← he, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul])

private lemma growth {w r C : ℝ} (hw : w ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → |w * Real.exp (t / 2 * r)| ≤ C) : r ≤ 0 := by
  by_contra! hr
  let z := |C| / |w| + 1
  have hw' := abs_pos.mpr hw
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have H := h (2 * z / r) (by positivity)
  have ht : 2 * z / r / 2 * r = z := by field_simp
  rw [ht, abs_mul, abs_of_pos (Real.exp_pos _)] at H
  have hz' : |w| * z = |C| + |w| := by dsimp [z]; field_simp
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) hw'.le
  nlinarith [le_abs_self C]

theorem OMA.solution : type_of% @OMA.S_mo_387043.main := by
  intro n A B ha hb
  let W := star (ha.eigenvectorUnitary : Mat n) * (hb.eigenvectorUnitary : Mat n)
  let F := coreM ha.eigenvalues hb.eigenvalues W
  have hg := gram ha hb
  change (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    ‖exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B)‖ ≤ C) ↔
      ∀ i j, W i j ≠ 0 → _
  constructor
  · rintro ⟨C, hc⟩ i j hw
    obtain ⟨K, hK, hk⟩ := entry_bound i j
    apply growth (C := K * (C + 1)) hw
    intro t ht
    have hsq : ‖F t‖ ^ 2 ≤ C := (hg t) ▸ hc t ht
    have hnorm : ‖F t‖ ≤ C + 1 := by nlinarith [sq_nonneg (‖F t‖ - 1 / 2)]
    rw [← core_entry ha.eigenvalues hb.eigenvalues W t i j]
    exact (hk (F t)).trans (mul_le_mul_of_nonneg_left hnorm hK)
  · intro h
    obtain ⟨C, hc⟩ := norm_bound (fun i j => |W i j|)
    refine ⟨C ^ 2, fun t ht => ?_⟩
    rw [hg]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply hc
    intro i j
    rw [core_entry, abs_mul, abs_of_pos (Real.exp_pos _)]
    by_cases hw : W i j = 0
    · simp [W] at hw ⊢
      simp [hw]
    · change |W i j| * Real.exp _ ≤ |W i j|
      apply mul_le_of_le_one_right (abs_nonneg _)
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h i j hw)
