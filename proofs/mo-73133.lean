import OMAStatements.S_mo_73133

open OMA.S_mo_73133

namespace OMA.P_mo_73133

private lemma frobInner_rankOne {n : ℕ} (u : Fin n → ℝ) :
    frobInner (rankOne u) (rankOne u) = (∑ a : Fin n, u a ^ 2) ^ 2 := by
  unfold frobInner rankOne
  simp only [Matrix.of_apply]
  rw [sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

private lemma sum_sq_eq_one {n : ℕ} {u : Fin n → ℝ}
    (h : frobInner (rankOne u) (rankOne u) = 1) :
    ∑ a : Fin n, u a ^ 2 = 1 := by
  rw [frobInner_rankOne] at h
  have hnn : 0 ≤ ∑ a : Fin n, u a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg (u a)
  nlinarith

private lemma frobInner_kron {n : ℕ} (E₁ F₁ E₂ F₂ : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (kron E₁ F₁) (kron E₂ F₂) = frobInner E₁ E₂ * frobInner F₁ F₂ := by
  unfold frobInner kron
  simp only [Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  calc
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, (E₁ a c * F₁ b d) * (E₂ a c * F₂ b d)
      = ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ d : Fin n, (E₁ a c * E₂ a c) * (F₁ b d * F₂ b d) := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro d _
          ring
    _ = ∑ a : Fin n, (∑ c : Fin n, E₁ a c * E₂ a c) * (∑ b : Fin n, ∑ d : Fin n, F₁ b d * F₂ b d) := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro c _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.mul_sum]

private lemma quad_kron_rankOne {n : ℕ} (u v : Fin n → ℝ) (w : Fin n × Fin n → ℝ) :
    ∑ x : Fin n × Fin n, ∑ y : Fin n × Fin n,
      w x * kron (rankOne u) (rankOne v) x y * w y =
    (∑ x : Fin n × Fin n, w x * u x.1 * v x.2) ^ 2 := by
  rw [sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [kron, rankOne, Matrix.of_apply]
  ring

private lemma part1 {n : ℕ} (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (hM : IsOrthSeparable M) :
    M.transpose = M ∧
    partialTranspose M = M ∧
    (∀ w : Fin n × Fin n → ℝ, 0 ≤ ∑ x, ∑ y, w x * M x y * w y) ∧
    (∀ w : Fin n × Fin n → ℝ, 0 ≤ ∑ x, ∑ y, w x * partialTranspose M x y * w y) := by
  rcases hM with ⟨k, ⟨D⟩⟩
  have hsym : M.transpose = M := by
    ext x y
    rw [Matrix.transpose_apply, D.eq_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kron, rankOne, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hpt : partialTranspose M = M := by
    ext x y
    rw [partialTranspose, Matrix.of_apply, D.eq_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kron, rankOne, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hpsd : ∀ w : Fin n × Fin n → ℝ, 0 ≤ ∑ x, ∑ y, w x * M x y * w y := by
    intro w
    rw [D.eq_sum]
    have hrew :
        (∑ x : Fin n × Fin n, ∑ y : Fin n × Fin n,
          w x * (∑ i : Fin k, D.lam i • kron (rankOne (D.u i)) (rankOne (D.v i))) x y * w y) =
        ∑ i : Fin k, D.lam i * (∑ x : Fin n × Fin n, w x * D.u i x.1 * D.v i x.2) ^ 2 := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      calc
        ∑ x, ∑ y, w x * (∑ i, D.lam i * kron (rankOne (D.u i)) (rankOne (D.v i)) x y) * w y
          = ∑ x, ∑ y, ∑ i, D.lam i * (w x * kron (rankOne (D.u i)) (rankOne (D.v i)) x y * w y) := by
              apply Finset.sum_congr rfl; intro x _
              apply Finset.sum_congr rfl; intro y _
              rw [Finset.mul_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro i _
              ring
        _ = ∑ i, ∑ x, ∑ y, D.lam i * (w x * kron (rankOne (D.u i)) (rankOne (D.v i)) x y * w y) := by
              conv_lhs =>
                arg 2; ext x
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
        _ = ∑ i, D.lam i * (∑ x, ∑ y, w x * kron (rankOne (D.u i)) (rankOne (D.v i)) x y * w y) := by
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro x _
              rw [Finset.mul_sum]
        _ = ∑ i, D.lam i * (∑ x, w x * D.u i x.1 * D.v i x.2) ^ 2 := by
              apply Finset.sum_congr rfl; intro i _
              rw [quad_kron_rankOne]
    rw [hrew]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (D.lam_pos i)) (sq_nonneg _)
  refine ⟨hsym, hpt, hpsd, ?_⟩
  intro w
  rw [hpt]
  exact hpsd w

private lemma part2 {n k : ℕ} (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (D : OrthSepDecomp M k) :
    Matrix.trace M = (∑ i : Fin k, D.lam i) ∧
    frobInner M M = ∑ i : Fin k, (D.lam i) ^ 2 := by
  constructor
  · conv_lhs => rw [D.eq_sum]
    simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
    have htr : (∑ x : Fin n × Fin n, kron (rankOne (D.u i)) (rankOne (D.v i)) x x) = 1 := by
      simp only [kron, rankOne, Matrix.of_apply, Fintype.sum_prod_type]
      have hu : ∑ a : Fin n, D.u i a ^ 2 = 1 := sum_sq_eq_one (by simpa using D.orth_E i i)
      have hv : ∑ b : Fin n, D.v i b ^ 2 = 1 := sum_sq_eq_one (by simpa using D.orth_F i i)
      calc
        ∑ a : Fin n, ∑ b : Fin n, D.u i a * D.u i a * (D.v i b * D.v i b)
          = (∑ a : Fin n, D.u i a ^ 2) * (∑ b : Fin n, D.v i b ^ 2) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro a _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro b _
              ring
        _ = 1 := by rw [hu, hv, mul_one]
    rw [htr, mul_one]
  · conv_lhs => rw [D.eq_sum]
    unfold frobInner
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      ∑ x : Fin n × Fin n, ∑ y : Fin n × Fin n,
          (∑ i : Fin k, D.lam i * kron (rankOne (D.u i)) (rankOne (D.v i)) x y) *
          (∑ j : Fin k, D.lam j * kron (rankOne (D.u j)) (rankOne (D.v j)) x y)
        = ∑ i : Fin k, ∑ j : Fin k, D.lam i * D.lam j *
            frobInner (kron (rankOne (D.u i)) (rankOne (D.v i)))
              (kron (rankOne (D.u j)) (rankOne (D.v j))) := by
            trans (∑ x : Fin n × Fin n, ∑ y : Fin n × Fin n, ∑ i : Fin k, ∑ j : Fin k,
              D.lam i * D.lam j * (kron (rankOne (D.u i)) (rankOne (D.v i)) x y *
                kron (rankOne (D.u j)) (rankOne (D.v j)) x y))
            · apply Finset.sum_congr rfl; intro x _
              apply Finset.sum_congr rfl; intro y _
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _
              ring
            · conv_lhs =>
                arg 2; ext x
                rw [Finset.sum_comm]
              calc
                ∑ x, ∑ i, ∑ y, ∑ j, D.lam i * D.lam j *
                    (kron (rankOne (D.u i)) (rankOne (D.v i)) x y *
                      kron (rankOne (D.u j)) (rankOne (D.v j)) x y)
                  = ∑ i, ∑ x, ∑ j, ∑ y, D.lam i * D.lam j *
                      (kron (rankOne (D.u i)) (rankOne (D.v i)) x y *
                        kron (rankOne (D.u j)) (rankOne (D.v j)) x y) := by
                      rw [Finset.sum_comm]
                      apply Finset.sum_congr rfl; intro i _
                      apply Finset.sum_congr rfl; intro x _
                      rw [Finset.sum_comm]
                _ = ∑ i, ∑ j, ∑ x, ∑ y, D.lam i * D.lam j *
                      (kron (rankOne (D.u i)) (rankOne (D.v i)) x y *
                        kron (rankOne (D.u j)) (rankOne (D.v j)) x y) := by
                      apply Finset.sum_congr rfl; intro i _
                      rw [Finset.sum_comm]
                _ = ∑ i, ∑ j, D.lam i * D.lam j *
                      frobInner (kron (rankOne (D.u i)) (rankOne (D.v i)))
                        (kron (rankOne (D.u j)) (rankOne (D.v j))) := by
                      apply Finset.sum_congr rfl; intro i _
                      apply Finset.sum_congr rfl; intro j _
                      unfold frobInner
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl; intro x _
                      rw [Finset.mul_sum]
      _ = ∑ i : Fin k, (D.lam i) ^ 2 := by
            apply Finset.sum_congr rfl; intro i _
            simp only [frobInner_kron, D.orth_E, D.orth_F]
            rw [Finset.sum_eq_single i]
            · simp [sq]
            · intro j _ hji
              have hij : i ≠ j := hji.symm
              simp [hij]
            · intro hi
              exact absurd (Finset.mem_univ i) hi

private lemma part3 :
    bellMatrix.transpose = bellMatrix ∧
    (∀ w : Fin 2 × Fin 2 → ℝ, 0 ≤ ∑ x, ∑ y, w x * bellMatrix x y * w y) ∧
    ¬ IsOrthSeparable bellMatrix := by
  refine ⟨?_, ?_, ?_⟩
  · ext x y
    simp only [Matrix.transpose_apply, bellMatrix, Matrix.of_apply]
    ring
  · intro w
    have hsq : (∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2, w x * bellMatrix x y * w y) =
        (w (0, 0) + w (1, 1)) ^ 2 := by
      simp [bellMatrix, Fin.sum_univ_two, Fintype.sum_prod_type]
      ring
    rw [hsq]
    exact sq_nonneg _
  · intro hsep
    have hpt := (part1 bellMatrix hsep).2.2.2
    let w : Fin 2 × Fin 2 → ℝ := fun p =>
      if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
    have hnn := hpt w
    have hval : (∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
        w x * partialTranspose bellMatrix x y * w y) = -2 := by
      simp [w, partialTranspose, bellMatrix, Fin.sum_univ_two, Fintype.sum_prod_type]
      norm_num
    linarith

end OMA.P_mo_73133

theorem OMA.solution : type_of% @OMA.S_mo_73133.main :=
  ⟨fun M hM => OMA.P_mo_73133.part1 M hM,
   fun M D => OMA.P_mo_73133.part2 M D,
   OMA.P_mo_73133.part3⟩
