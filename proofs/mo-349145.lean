import OMAStatements.S_mo_349145

open OMA.S_mo_349145

lemma rowsum_adj {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) : ∑ j, (if G.Adj i j then (1 : ℝ) else 0) = (G.degree i : ℝ) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
  push_cast
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp

lemma norm_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ v, 0 < G.degree v) :
    normMat G = Matrix.diagonal (fun i => Real.sqrt (G.degree i)) * walkMat G *
      Matrix.diagonal (fun i => (Real.sqrt (G.degree i))⁻¹) := by
  ext i j
  have hi : (0 : ℝ) < Real.sqrt (G.degree i) := Real.sqrt_pos.mpr (by exact_mod_cast h i)
  have hi2 : Real.sqrt (G.degree i) * Real.sqrt (G.degree i) = (G.degree i : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hj : (0 : ℝ) < Real.sqrt (G.degree j) := Real.sqrt_pos.mpr (by exact_mod_cast h j)
  simp only [normMat, walkMat, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (G.degree i) := ⟨_, rfl⟩
  rw [← hs] at hi hi2 ⊢
  rw [← hi2]
  field_simp

lemma walk_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ v, 0 < G.degree v) :
    walkMat G = Matrix.diagonal (fun i => (Real.sqrt (G.degree i))⁻¹) *
      (Matrix.diagonal (fun i => Real.sqrt (G.degree i)) * walkMat G) := by
  rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have : (fun i => (Real.sqrt (G.degree i))⁻¹ * Real.sqrt (G.degree i)) = fun _ => (1 : ℝ) := by
    funext i
    have hi : (0 : ℝ) < Real.sqrt (G.degree i) := Real.sqrt_pos.mpr (by exact_mod_cast h i)
    field_simp
  rw [this]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_349145.main := by
  intro V _ _ G _ h
  have hpos : ∀ i, (0 : ℝ) < Real.sqrt (G.degree i) :=
    fun i => Real.sqrt_pos.mpr (by exact_mod_cast h i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [normMat, Matrix.transpose_apply, Matrix.of_apply]
    rw [mul_comm (Real.sqrt (G.degree i))]
    simp [SimpleGraph.adj_comm]
  · conv_lhs => rw [norm_eq G h]
    rw [Matrix.charpoly_mul_comm]
    conv_rhs => rw [walk_eq G h]
  · funext i
    simp only [Matrix.mulVec, dotProduct, normMat, Matrix.of_apply]
    have hi : (0 : ℝ) < Real.sqrt (G.degree i) := hpos i
    have : ∀ j, (if G.Adj i j then (1 : ℝ) else 0) /
        (Real.sqrt (G.degree i) * Real.sqrt (G.degree j)) * Real.sqrt (G.degree j) =
        (if G.Adj i j then (1 : ℝ) else 0) / Real.sqrt (G.degree i) := by
      intro j
      have hj := hpos j
      field_simp
    simp_rw [this]
    rw [← Finset.sum_div, rowsum_adj]
    have hi2 : Real.sqrt (G.degree i) * Real.sqrt (G.degree i) = (G.degree i : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (G.degree i) := ⟨_, rfl⟩
    rw [← hs] at hi hi2 ⊢
    rw [← hi2]
    field_simp
  · rintro μ ⟨x, hx, hxe⟩
    -- y = S⁻¹ x is an eigenvector of the walk matrix
    set y : V → ℝ := fun i => x i / Real.sqrt (G.degree i) with hy
    have hy0 : y ≠ 0 := by
      intro h0
      apply hx
      funext i
      have := congrFun h0 i
      simp only [hy, Pi.zero_apply, div_eq_zero_iff] at this
      rcases this with h1 | h1
      · simpa using h1
      · exact absurd h1 (hpos i).ne'
    have hwalk : ∀ i, ∑ j, walkMat G i j * y j = μ * y i := by
      intro i
      have e := congrFun hxe i
      simp only [Matrix.mulVec, dotProduct, normMat, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul] at e
      have hi := hpos i
      have : ∀ j, walkMat G i j * y j =
          (if G.Adj i j then (1 : ℝ) else 0) /
            (Real.sqrt (G.degree i) * Real.sqrt (G.degree j)) * x j / Real.sqrt (G.degree i) := by
        intro j
        have hj := hpos j
        have hi2 : Real.sqrt (G.degree i) * Real.sqrt (G.degree i) = (G.degree i : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        simp only [walkMat, Matrix.of_apply, hy]
        obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (G.degree i) := ⟨_, rfl⟩
        rw [← hs] at hi hi2 ⊢
        rw [← hi2]
        field_simp
      simp_rw [this]
      rw [← Finset.sum_div, e, hy]
      field_simp
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hy0
    obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|)
      ⟨i0, Finset.mem_univ _⟩
    have hmax' : ∀ j, |y j| ≤ |y i| := fun j => hmax j (Finset.mem_univ _)
    have hyi : 0 < |y i| := lt_of_lt_of_le (abs_pos.mpr hi0) (hmax' i0)
    have hnn : ∀ j, 0 ≤ walkMat G i j := by
      intro j
      have := hpos i
      simp only [walkMat, Matrix.of_apply]
      split_ifs <;> positivity
    have hsum : ∑ j, walkMat G i j = 1 := by
      have hd : (0 : ℝ) < (G.degree i : ℝ) := by exact_mod_cast h i
      simp only [walkMat, Matrix.of_apply]
      rw [← Finset.sum_div, rowsum_adj]
      exact div_self hd.ne'
    have h1 : |μ| * |y i| = |∑ j, walkMat G i j * y j| := by
      rw [hwalk i, abs_mul]
    have h2 : |∑ j, walkMat G i j * y j| ≤ ∑ j, walkMat G i j * |y i| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_of_nonneg (hnn j)]
      exact mul_le_mul_of_nonneg_left (hmax' j) (hnn j)
    rw [← Finset.sum_mul, hsum, one_mul] at h2
    nlinarith
