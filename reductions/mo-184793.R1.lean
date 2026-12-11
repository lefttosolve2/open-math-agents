import OMAStatements.S_mo_184793

-- Reduction mo-184793.R1 of Is the kissing number in $n$ dimensions always divisible by $n$? And what is the base of exponential growth of the kissing number?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_184793_R1

open Matrix
open scoped InnerProductSpace
open OMA.S_mo_184793 (IsKissingConfiguration kissingNumber)

private theorem bddAbove_cardinalities (n : ℕ) :
    BddAbove {k : ℕ | ∃ C : Finset (EuclideanSpace ℝ (Fin n)),
      IsKissingConfiguration n C ∧ C.card = k} := by
  classical
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 2
  obtain ⟨T, _, hTfin, hcover⟩ := (isCompact_sphere _ _ : IsCompact S).finite_cover_balls
    (show (0 : ℝ) < 1 by norm_num)
  let _ : Fintype T := hTfin.fintype
  refine ⟨Fintype.card T, ?_⟩
  rintro k ⟨C, hC, rfl⟩
  have near (x : C) : ∃ y : T, dist (x : EuclideanSpace ℝ (Fin n)) y < 1 := by
    have hx : (x : EuclideanSpace ℝ (Fin n)) ∈ S := by
      simpa [S, Metric.mem_sphere, dist_zero_right] using hC.1 x x.property
    simpa only [Set.mem_iUnion, Metric.mem_ball, SetCoe.exists, exists_prop] using hcover hx
  choose center hcenter using near
  have hinj : Function.Injective center := by
    intro x y hxy
    by_contra hne
    have hsep := hC.2 x x.property y y.property (fun h => hne (Subtype.ext h))
    have htri := dist_triangle (x : EuclideanSpace ℝ (Fin n)) (center y)
      (y : EuclideanSpace ℝ (Fin n))
    have hx := hcenter x
    rw [hxy] at hx
    have hy := hcenter y
    rw [dist_comm (↑(center y) : EuclideanSpace ℝ (Fin n)) ↑y] at htri
    linarith
  simpa using Fintype.card_le_of_injective center hinj

private theorem row_gram (n k : ℕ) (v : Fin k → EuclideanSpace ℝ (Fin n)) (i j : Fin k) :
    let B : Matrix (Fin k) (Fin n) ℝ := fun i l => v i l
    (B * B.transpose) i j = ⟪v i, v j⟫_ℝ := by
  intro B
  rw [Matrix.mul_apply]
  change (∑ l, v i l * v j l) = ⟪v i, v j⟫_ℝ
  simp [PiLp.inner_apply, mul_comm]

private theorem configuration_to_gram (n : ℕ) (C : Finset (EuclideanSpace ℝ (Fin n)))
    (hC : IsKissingConfiguration n C) :
    ∃ G : Matrix (Fin C.card) (Fin C.card) ℝ,
      G.PosSemidef ∧ G.rank ≤ n ∧ (∀ i, G i i = 4) ∧
        (∀ i j, i ≠ j → G i j ≤ 2) := by
  let e : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let v (i : Fin C.card) : EuclideanSpace ℝ (Fin n) := e i
  let B : Matrix (Fin C.card) (Fin n) ℝ := fun i l => v i l
  have hnorm (i : Fin C.card) : ‖v i‖ = 2 := hC.1 _ (e i).property
  refine ⟨B * B.transpose, ?_, (rank_mul_le_left _ _).trans (rank_le_width B), ?_, ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose B
  · intro i
    rw [row_gram n C.card v i i, real_inner_self_eq_norm_sq, hnorm]
    norm_num
  · intro i j hij
    have hne : v i ≠ v j := fun h => hij (e.injective (Subtype.ext h))
    have hdist : 2 ≤ ‖v i - v j‖ := by
      simpa only [dist_eq_norm] using hC.2 _ (e i).property _ (e j).property hne
    have hsq := norm_sub_sq_real (v i) (v j)
    rw [hnorm, hnorm] at hsq
    rw [row_gram n C.card v i j]
    nlinarith

private theorem gram_to_configuration (n k : ℕ) (B : Matrix (Fin k) (Fin n) ℝ)
    (hdiag : ∀ i, (B * B.transpose) i i = 4)
    (hoff : ∀ i j, i ≠ j → (B * B.transpose) i j ≤ 2) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin n)), IsKissingConfiguration n C ∧ C.card = k := by
  classical
  let v (i : Fin k) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (B i)
  have hgram (i j : Fin k) : (B * B.transpose) i j = ⟪v i, v j⟫_ℝ := row_gram n k v i j
  have hnorm (i : Fin k) : ‖v i‖ = 2 := by
    have h := hdiag i
    rw [hgram, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (v i)]
  have hsep (i j : Fin k) (hij : i ≠ j) : 2 ≤ dist (v i) (v j) := by
    have h := hoff i j hij
    rw [hgram] at h
    have hsq := norm_sub_sq_real (v i) (v j)
    rw [hnorm, hnorm] at hsq
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (v i - v j)]
  have hinj : Function.Injective v := by
    intro i j h
    by_contra hij
    have := hsep i j hij
    rw [h, dist_self] at this
    norm_num at this
  refine ⟨Finset.univ.image v, ⟨?_, ?_⟩, by simp [Finset.card_image_of_injective _ hinj]⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hnorm i
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact hsep i j (fun hij => hxy (congrArg v hij))

/-- Rank-bounded positive semidefinite matrices have rectangular real Gram factors. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (G : Matrix (Fin k) (Fin k) ℝ), G.PosSemidef → G.rank ≤ n →
    ∃ B : Matrix (Fin k) (Fin n) ℝ, G = B * B.transpose

/-- A feasible matrix of order not divisible by the dimension can be replaced by a larger one.
The replacement need not contain the old matrix as a principal submatrix. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (_ : 1 ≤ n) (_ : ¬ n ∣ k) (G : Matrix (Fin k) (Fin k) ℝ),
    G.PosSemidef → G.rank ≤ n → (∀ i, G i i = 4) → (∀ i j, i ≠ j → G i j ≤ 2) →
      ∃ G' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
        G'.PosSemidef ∧ G'.rank ≤ n ∧ (∀ i, G' i i = 4) ∧
          (∀ i j, i ≠ j → G' i j ≤ 2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_184793.main := by
  intro realize enlarge n hn
  have hbound := bddAbove_cardinalities n
  have hnonempty : {k : ℕ | ∃ C : Finset (EuclideanSpace ℝ (Fin n)),
      IsKissingConfiguration n C ∧ C.card = k}.Nonempty :=
    ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨C, hC, hmax⟩ : ∃ C : Finset (EuclideanSpace ℝ (Fin n)),
      IsKissingConfiguration n C ∧ C.card = kissingNumber n := Nat.sSup_mem hnonempty hbound
  by_contra hnot
  rw [← hmax] at hnot
  obtain ⟨G, hpsd, hrank, hdiag, hoff⟩ := configuration_to_gram n C hC
  obtain ⟨G', hpsd', hrank', hdiag', hoff'⟩ := enlarge n C.card hn hnot G hpsd hrank hdiag hoff
  obtain ⟨B, rfl⟩ := realize n (C.card + 1) G' hpsd' hrank'
  have hmem := gram_to_configuration n (C.card + 1) B hdiag' hoff'
  have hle : C.card + 1 ≤ kissingNumber n := le_csSup hbound hmem
  omega

end OMA.R_mo_184793_R1
