import OMAStatements.S_arxiv_2609_27761

namespace OMA.P_arxiv_2609_27761

open OMA.S_arxiv_2609_27761

theorem solution : ∀ {m n : ℕ} (h : ℝ) (A B : Square n) (A' B' : Square m)
    (T : Matrix (Fin m) (Fin n) ℂ),
    T * A = A' * T → T * B = B' * T →
    IsUnit (midpointLeft h A B).det → IsUnit (midpointLeft h A' B').det →
    IsUnit (finalLeft h A B).det → IsUnit (finalLeft h A' B').det →
    T * step h A B = step h A' B' * T := by
  intro m n h A B A' B' T hA hB hmL hmL' hfL hfL'
  have hadd : ∀ {X Y : Square n} {X' Y' : Square m},
      T * X = X' * T → T * Y = Y' * T → T * (X + Y) = (X' + Y') * T := fun hX hY => by
    rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
  have hsub : ∀ {X Y : Square n} {X' Y' : Square m},
      T * X = X' * T → T * Y = Y' * T → T * (X - Y) = (X' - Y') * T := fun hX hY => by
    rw [Matrix.mul_sub, Matrix.sub_mul, hX, hY]
  have hmul : ∀ {X Y : Square n} {X' Y' : Square m},
      T * X = X' * T → T * Y = Y' * T → T * (X * Y) = (X' * Y') * T := fun hX hY => by
    rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, hY, ← Matrix.mul_assoc]
  have hsmul : ∀ (c : ℝ) {X : Square n} {X' : Square m},
      T * X = X' * T → T * (c • X) = (c • X') * T := fun c {X X'} hX => by
    rw [Matrix.mul_smul, Matrix.smul_mul, hX]
  have hone : T * (1 : Square n) = (1 : Square m) * T := by simp
  have hinv : ∀ {X : Square n} {X' : Square m},
      T * X = X' * T → IsUnit X.det → IsUnit X'.det → T * X⁻¹ = X'⁻¹ * T := fun {X X'} hX hu hu' => by
    have h1 : X' * (T * X⁻¹) = T := by
      rw [← Matrix.mul_assoc, ← hX, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    calc T * X⁻¹ = (X'⁻¹ * X') * (T * X⁻¹) := by rw [Matrix.nonsing_inv_mul _ hu', Matrix.one_mul]
      _ = X'⁻¹ * (X' * (T * X⁻¹)) := by rw [Matrix.mul_assoc]
      _ = X'⁻¹ * T := by rw [h1]
  have hAB : T * (A + B) = (A' + B') * T := hadd hA hB
  have hAmB : T * (A - B) = (A' - B') * T := hsub hA hB
  have hBAB : T * (B * (A + B)) = (B' * (A' + B')) * T := hmul hB hAB
  have hAAB : T * (A * (A + B)) = (A' * (A' + B')) * T := hmul hA hAB
  have hmidL : T * midpointLeft h A B = midpointLeft h A' B' * T :=
    hadd (hsub hone (hsmul _ hB)) (hsmul _ hBAB)
  have hmidR : T * midpointRight h A B = midpointRight h A' B' * T :=
    hadd (hadd hone (hsmul _ hA)) (hsmul _ hAAB)
  have hmid : T * midpoint h A B = midpoint h A' B' * T :=
    hmul (hinv hmidL hmL hmL') hmidR
  have hfinL : T * finalLeft h A B = finalLeft h A' B' * T :=
    hadd (hsub hone (hsmul _ hB)) (hsmul _ hBAB)
  have hfinR : T * (1 + h • A + (h ^ 2 / 6) • (A * (A + B)) +
      (h ^ 2 / 3) • ((A - B) * (A + B) * midpoint h A B)) =
      (1 + h • A' + (h ^ 2 / 6) • (A' * (A' + B')) +
      (h ^ 2 / 3) • ((A' - B') * (A' + B') * midpoint h A' B')) * T :=
    hadd (hadd (hadd hone (hsmul _ hA)) (hsmul _ hAAB))
      (hsmul _ (hmul (hmul hAmB hAB) hmid))
  exact hmul (hinv hfinL hfL hfL') hfinR

end OMA.P_arxiv_2609_27761

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27761.main := OMA.P_arxiv_2609_27761.solution
