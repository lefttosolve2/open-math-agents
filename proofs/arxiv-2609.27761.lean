import OMAStatements.S_arxiv_2609_27761
import Mathlib

open OMA.S_arxiv_2609_27761

/-- Intertwining passes to inverses. -/
lemma arxiv_2609_27761_tw_inv {m n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ)
    (L' : Matrix (Fin m) (Fin m) ℂ) (T : Matrix (Fin m) (Fin n) ℂ)
    (hL : IsUnit L.det) (hL' : IsUnit L'.det) (h : T * L = L' * T) :
    T * L⁻¹ = L'⁻¹ * T := by
  calc T * L⁻¹ = (L'⁻¹ * L') * T * L⁻¹ := by
        rw [Matrix.nonsing_inv_mul L' hL', Matrix.one_mul]
    _ = L'⁻¹ * (L' * T) * L⁻¹ := by rw [Matrix.mul_assoc L'⁻¹ L' T]
    _ = L'⁻¹ * (T * L) * L⁻¹ := by rw [h]
    _ = L'⁻¹ * T * (L * L⁻¹) := by simp only [Matrix.mul_assoc]
    _ = L'⁻¹ * T := by rw [Matrix.mul_nonsing_inv L hL, Matrix.mul_one]

lemma arxiv_2609_27761_tw_mul {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℂ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) (X' Y' : Matrix (Fin m) (Fin m) ℂ)
    (hX : T * X = X' * T) (hY : T * Y = Y' * T) :
    T * (X * Y) = (X' * Y') * T := by
  rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, hY, Matrix.mul_assoc]

lemma arxiv_2609_27761_tw_add {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℂ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) (X' Y' : Matrix (Fin m) (Fin m) ℂ)
    (hX : T * X = X' * T) (hY : T * Y = Y' * T) :
    T * (X + Y) = (X' + Y') * T := by
  rw [Matrix.mul_add, Matrix.add_mul, hX, hY]

lemma arxiv_2609_27761_tw_sub {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℂ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) (X' Y' : Matrix (Fin m) (Fin m) ℂ)
    (hX : T * X = X' * T) (hY : T * Y = Y' * T) :
    T * (X - Y) = (X' - Y') * T := by
  rw [Matrix.mul_sub, Matrix.sub_mul, hX, hY]

lemma arxiv_2609_27761_tw_smul {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℂ) (c : ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (X' : Matrix (Fin m) (Fin m) ℂ)
    (hX : T * X = X' * T) :
    T * (c • X) = (c • X') * T := by
  rw [Matrix.mul_smul, Matrix.smul_mul, hX]

lemma arxiv_2609_27761_tw_one {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℂ) :
    T * (1 : Matrix (Fin n) (Fin n) ℂ) = (1 : Matrix (Fin m) (Fin m) ℂ) * T := by
  rw [Matrix.mul_one, Matrix.one_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27761.main := by
  intro m n h A B A' B' T hA hB hML hML' hFL hFL'
  have hAB : T * (A + B) = (A' + B') * T :=
    arxiv_2609_27761_tw_add T A B A' B' hA hB
  have hAmB : T * (A - B) = (A' - B') * T :=
    arxiv_2609_27761_tw_sub T A B A' B' hA hB
  have hBAB : T * (B * (A + B)) = (B' * (A' + B')) * T :=
    arxiv_2609_27761_tw_mul T _ _ _ _ hB hAB
  have hAAB : T * (A * (A + B)) = (A' * (A' + B')) * T :=
    arxiv_2609_27761_tw_mul T _ _ _ _ hA hAB
  have h1 := arxiv_2609_27761_tw_one T
  have twML : T * midpointLeft h A B = midpointLeft h A' B' * T := by
    unfold midpointLeft
    exact arxiv_2609_27761_tw_add T _ _ _ _
      (arxiv_2609_27761_tw_sub T _ _ _ _ h1 (arxiv_2609_27761_tw_smul T _ _ _ hB))
      (arxiv_2609_27761_tw_smul T _ _ _ hBAB)
  have twMR : T * midpointRight h A B = midpointRight h A' B' * T := by
    unfold midpointRight
    exact arxiv_2609_27761_tw_add T _ _ _ _
      (arxiv_2609_27761_tw_add T _ _ _ _ h1 (arxiv_2609_27761_tw_smul T _ _ _ hA))
      (arxiv_2609_27761_tw_smul T _ _ _ hAAB)
  have twFL : T * finalLeft h A B = finalLeft h A' B' * T := by
    unfold finalLeft
    exact arxiv_2609_27761_tw_add T _ _ _ _
      (arxiv_2609_27761_tw_sub T _ _ _ _ h1 (arxiv_2609_27761_tw_smul T _ _ _ hB))
      (arxiv_2609_27761_tw_smul T _ _ _ hBAB)
  have twMid : T * OMA.S_arxiv_2609_27761.midpoint h A B = OMA.S_arxiv_2609_27761.midpoint h A' B' * T := by
    unfold OMA.S_arxiv_2609_27761.midpoint
    exact arxiv_2609_27761_tw_mul T _ _ _ _
      (arxiv_2609_27761_tw_inv _ _ T hML hML' twML) twMR
  have twNum :
      T * (1 + h • A + (h ^ 2 / 6) • (A * (A + B)) +
          (h ^ 2 / 3) • ((A - B) * (A + B) * OMA.S_arxiv_2609_27761.midpoint h A B)) =
        (1 + h • A' + (h ^ 2 / 6) • (A' * (A' + B')) +
          (h ^ 2 / 3) • ((A' - B') * (A' + B') * OMA.S_arxiv_2609_27761.midpoint h A' B')) * T :=
    arxiv_2609_27761_tw_add T _ _ _ _
      (arxiv_2609_27761_tw_add T _ _ _ _
        (arxiv_2609_27761_tw_add T _ _ _ _ h1 (arxiv_2609_27761_tw_smul T _ _ _ hA))
        (arxiv_2609_27761_tw_smul T _ _ _ hAAB))
      (arxiv_2609_27761_tw_smul T _ _ _
        (arxiv_2609_27761_tw_mul T _ _ _ _
          (arxiv_2609_27761_tw_mul T _ _ _ _ hAmB hAB) twMid))
  unfold step
  exact arxiv_2609_27761_tw_mul T _ _ _ _
    (arxiv_2609_27761_tw_inv _ _ T hFL hFL' twFL) twNum
