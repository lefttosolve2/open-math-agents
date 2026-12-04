import OMAStatements.S_arxiv_2609_27761

open Matrix OMA.S_arxiv_2609_27761

private lemma intertwine_inv {m n : ℕ} {L : Square n} {L' : Square m}
    {T : Matrix (Fin m) (Fin n) ℂ}
    (h : T * L = L' * T) (hL : IsUnit L.det) (hL' : IsUnit L'.det) :
    T * L⁻¹ = L'⁻¹ * T := by
  calc T * L⁻¹
      = (L'⁻¹ * L') * (T * L⁻¹) := by rw [Matrix.nonsing_inv_mul _ hL', Matrix.one_mul]
    _ = L'⁻¹ * ((L' * T) * L⁻¹) := by simp only [Matrix.mul_assoc]
    _ = L'⁻¹ * ((T * L) * L⁻¹) := by rw [← h]
    _ = L'⁻¹ * (T * (L * L⁻¹)) := by simp only [Matrix.mul_assoc]
    _ = L'⁻¹ * T := by rw [Matrix.mul_nonsing_inv _ hL, Matrix.mul_one]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27761.main := by
  intro m n h A B A' B' T hA hB hML hML' hFL hFL'
  have hAB : T * (A + B) = (A' + B') * T := by
    rw [Matrix.mul_add, Matrix.add_mul, hA, hB]
  have hAmB : T * (A - B) = (A' - B') * T := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hA, hB]
  have hBAB : T * (B * (A + B)) = (B' * (A' + B')) * T := by
    calc T * (B * (A + B)) = (T * B) * (A + B) := (Matrix.mul_assoc _ _ _).symm
      _ = (B' * T) * (A + B) := by rw [hB]
      _ = B' * (T * (A + B)) := Matrix.mul_assoc _ _ _
      _ = B' * ((A' + B') * T) := by rw [hAB]
      _ = (B' * (A' + B')) * T := (Matrix.mul_assoc _ _ _).symm
  have hAAB : T * (A * (A + B)) = (A' * (A' + B')) * T := by
    calc T * (A * (A + B)) = (T * A) * (A + B) := (Matrix.mul_assoc _ _ _).symm
      _ = (A' * T) * (A + B) := by rw [hA]
      _ = A' * (T * (A + B)) := Matrix.mul_assoc _ _ _
      _ = A' * ((A' + B') * T) := by rw [hAB]
      _ = (A' * (A' + B')) * T := (Matrix.mul_assoc _ _ _).symm
  have hsmulL : ∀ (c : ℝ) (M : Square n), T * (c • M) = c • (T * M) := by
    intro c M
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hsmulR : ∀ (c : ℝ) (M : Square m), (c • M) * T = c • (M * T) := by
    intro c M
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hML_eq : T * midpointLeft h A B = midpointLeft h A' B' * T := by
    unfold midpointLeft
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, hsmulL, hsmulL, hsmulR, hsmulR, hB, hBAB]
  have hMR_eq : T * midpointRight h A B = midpointRight h A' B' * T := by
    unfold midpointRight
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, hsmulL, hsmulL, hsmulR, hsmulR, hA, hAAB]
  have hFL_eq : T * finalLeft h A B = finalLeft h A' B' * T := by
    unfold finalLeft
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, hsmulL, hsmulL, hsmulR, hsmulR, hB, hBAB]
  have hML_inv : T * (midpointLeft h A B)⁻¹ = (midpointLeft h A' B')⁻¹ * T :=
    intertwine_inv hML_eq hML hML'
  have hFL_inv : T * (finalLeft h A B)⁻¹ = (finalLeft h A' B')⁻¹ * T :=
    intertwine_inv hFL_eq hFL hFL'
  have hmid : T * OMA.S_arxiv_2609_27761.midpoint h A B = OMA.S_arxiv_2609_27761.midpoint h A' B' * T := by
    unfold OMA.S_arxiv_2609_27761.midpoint
    calc T * ((midpointLeft h A B)⁻¹ * midpointRight h A B)
        = (T * (midpointLeft h A B)⁻¹) * midpointRight h A B := (Matrix.mul_assoc _ _ _).symm
      _ = ((midpointLeft h A' B')⁻¹ * T) * midpointRight h A B := by rw [hML_inv]
      _ = (midpointLeft h A' B')⁻¹ * (T * midpointRight h A B) := Matrix.mul_assoc _ _ _
      _ = (midpointLeft h A' B')⁻¹ * (midpointRight h A' B' * T) := by rw [hMR_eq]
      _ = ((midpointLeft h A' B')⁻¹ * midpointRight h A' B') * T := (Matrix.mul_assoc _ _ _).symm
  have hterm : T * ((A - B) * (A + B) * OMA.S_arxiv_2609_27761.midpoint h A B) =
      ((A' - B') * (A' + B') * OMA.S_arxiv_2609_27761.midpoint h A' B') * T := by
    calc T * ((A - B) * (A + B) * OMA.S_arxiv_2609_27761.midpoint h A B)
        = ((T * (A - B)) * (A + B)) * OMA.S_arxiv_2609_27761.midpoint h A B := by simp only [Matrix.mul_assoc]
      _ = (((A' - B') * T) * (A + B)) * OMA.S_arxiv_2609_27761.midpoint h A B := by rw [hAmB]
      _ = ((A' - B') * (T * (A + B))) * OMA.S_arxiv_2609_27761.midpoint h A B := by simp only [Matrix.mul_assoc]
      _ = ((A' - B') * ((A' + B') * T)) * OMA.S_arxiv_2609_27761.midpoint h A B := by rw [hAB]
      _ = ((A' - B') * (A' + B')) * (T * OMA.S_arxiv_2609_27761.midpoint h A B) := by simp only [Matrix.mul_assoc]
      _ = ((A' - B') * (A' + B')) * (OMA.S_arxiv_2609_27761.midpoint h A' B' * T) := by rw [hmid]
      _ = ((A' - B') * (A' + B') * OMA.S_arxiv_2609_27761.midpoint h A' B') * T := by simp only [Matrix.mul_assoc]
  have hFR_eq :
      T * (1 + h • A + (h ^ 2 / 6) • (A * (A + B)) +
          (h ^ 2 / 3) • ((A - B) * (A + B) * OMA.S_arxiv_2609_27761.midpoint h A B)) =
      (1 + h • A' + (h ^ 2 / 6) • (A' * (A' + B')) +
          (h ^ 2 / 3) • ((A' - B') * (A' + B') * OMA.S_arxiv_2609_27761.midpoint h A' B')) * T := by
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, hsmulL, hsmulL, hsmulL, hsmulR, hsmulR, hsmulR,
      hA, hAAB, hterm]
  unfold step
  calc T * ((finalLeft h A B)⁻¹ *
          (1 + h • A + (h ^ 2 / 6) • (A * (A + B)) +
            (h ^ 2 / 3) • ((A - B) * (A + B) * OMA.S_arxiv_2609_27761.midpoint h A B)))
      = (T * (finalLeft h A B)⁻¹) *
          (1 + h • A + (h ^ 2 / 6) • (A * (A + B)) +
            (h ^ 2 / 3) • ((A - B) * (A + B) * OMA.S_arxiv_2609_27761.midpoint h A B)) := (Matrix.mul_assoc _ _ _).symm
    _ = ((finalLeft h A' B')⁻¹ * T) *
          (1 + h • A + (h ^ 2 / 6) • (A * (A + B)) +
            (h ^ 2 / 3) • ((A - B) * (A + B) * OMA.S_arxiv_2609_27761.midpoint h A B)) := by rw [hFL_inv]
    _ = (finalLeft h A' B')⁻¹ *
          (T * (1 + h • A + (h ^ 2 / 6) • (A * (A + B)) +
            (h ^ 2 / 3) • ((A - B) * (A + B) * OMA.S_arxiv_2609_27761.midpoint h A B))) := Matrix.mul_assoc _ _ _
    _ = (finalLeft h A' B')⁻¹ *
          ((1 + h • A' + (h ^ 2 / 6) • (A' * (A' + B')) +
            (h ^ 2 / 3) • ((A' - B') * (A' + B') * OMA.S_arxiv_2609_27761.midpoint h A' B')) * T) := by rw [hFR_eq]
    _ = ((finalLeft h A' B')⁻¹ *
          (1 + h • A' + (h ^ 2 / 6) • (A' * (A' + B')) +
            (h ^ 2 / 3) • ((A' - B') * (A' + B') * OMA.S_arxiv_2609_27761.midpoint h A' B'))) * T :=
        (Matrix.mul_assoc _ _ _).symm
