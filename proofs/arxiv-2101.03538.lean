import OMAStatements.S_arxiv_2101_03538

/-!
# A matrix obstruction to the proposed looping bases

Source: https://arxiv.org/abs/2101.03538, Remark 4 in the arXiv version.
For two moving strands, send the braid generator to the scalar `q`, the
loop to a swap matrix, and the singular crossing to a coordinate projection.
Every proposed element of degree one has zero second column. The word
with its singular crossing first and loop second has a nonzero entry there.
-/

noncomputable section

namespace OMA
open S_arxiv_2101_03538

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private def swapMatrix : Mat := !![0, 1; 1, 0]
private def projection : Mat := !![1, 0; 0, 0]
private def scalar (z : ℂ) : Mat := algebraMap ℂ Mat z

private lemma swap_mul_swap : swapMatrix * swapMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private def crossingImage (q : ℂˣ) : Crossing 2 → Mat
  | .braid _ false => scalar (q : ℂ)
  | .braid _ true => scalar (↑(q⁻¹) : ℂ)
  | .singular _ => projection

private def generatorImage (q : ℂˣ) : Generator 2 → Mat
  | .loop _ => swapMatrix
  | .crossing x => crossingImage q x

private def freeImage (q : ℂˣ) : Free 2 →ₐ[ℂ] Mat :=
  FreeAlgebra.lift ℂ (generatorImage q)

private lemma swap_scalar_swap (z : ℂ) : swapMatrix * scalar z * swapMatrix = scalar z := by
  have h : scalar z * swapMatrix = swapMatrix * scalar z := Algebra.commutes z swapMatrix
  rw [← h, mul_assoc, swap_mul_swap, mul_one]

private lemma central_scalar (z : ℂ) (A : Mat) : scalar z * A = A * scalar z :=
  Algebra.commutes z A

private lemma respects (q : ℂˣ) {x y : Free 2} (h : Relations q 2 x y) :
    freeImage q x = freeImage q y := by
  cases h with
  | tInv b =>
    simpa [freeImage, t, generatorImage] using swap_mul_swap
  | gInv i b =>
    cases b <;> simp only [freeImage, g, map_mul, map_one, FreeAlgebra.lift_ι_apply,
      Bool.not_true, Bool.not_false, generatorImage, crossingImage] <;>
      simp [scalar, ← map_mul]
  | gFar i j h => simp [farApart] at h
  | braid i j h => simp [adjacent] at h
  | pFar i j h => simp [farApart] at h
  | gPFar i j h => simp [farApart] at h
  | gPSame i =>
    simpa [freeImage, g, p, generatorImage, crossingImage] using
      central_scalar (q : ℂ) projection
  | mixed i j h => simp [adjacent] at h
  | tGFar i h => simp at h
  | tPFar i h => simp at h
  | tBraid i h =>
    simp only [freeImage, t, g, map_mul, FreeAlgebra.lift_ι_apply,
      generatorImage, crossingImage]
    rw [swap_scalar_swap, mul_assoc (scalar (q : ℂ)),
      mul_assoc (scalar (q : ℂ)), swap_scalar_swap]
  | tMixed i h =>
    simp only [freeImage, t, g, p, map_mul, FreeAlgebra.lift_ι_apply,
      generatorImage, crossingImage]
    rw [swap_scalar_swap, mul_assoc projection, mul_assoc projection,
      swap_scalar_swap, central_scalar]
  | quadratic i =>
    simp only [freeImage, g, map_mul, map_add, AlgHom.commutes,
      FreeAlgebra.lift_ι_apply, generatorImage, crossingImage]
    dsimp [scalar]
    rw [← map_mul, ← map_mul, ← map_add]
    congr 1
    ring

private def representation (q : ℂˣ) : Hecke q 2 →ₐ[ℂ] Mat :=
  RingQuot.liftAlgHom ℂ ⟨freeImage q, by intro x y h; exact respects q h⟩

private lemma representation_word (q : ℂˣ) (w : List (Generator 2)) :
    representation q (word q w) = (w.map (generatorImage q)).prod := by
  induction w with
  | nil => simp [word]
  | cons x w ih =>
    simpa [word, representation, freeImage] using
      congrArg (fun A => generatorImage q x * A) ih

private def entry (q : ℂˣ) : Hecke q 2 →ₗ[ℂ] ℂ where
  toFun x := representation q x 0 1
  map_add' x y := by simp
  map_smul' a x := by simp

private lemma mul_zero (A B : Mat) (hB : ∀ i, B i 1 = 0) (i : Fin 2) :
    (A * B) i 1 = 0 := by simp [Matrix.mul_apply, hB]

private lemma typeA_word_zero (q : ℂˣ) (w : List (Crossing 2)) :
    let M := (w.map (crossingImage q)).prod
    M 0 1 = 0 ∧ (0 < (w.map crossingDegree).sum → ∀ i, M i 1 = 0) := by
  induction w with
  | nil => simp
  | cons x w ih =>
    obtain ⟨upper, zeroCol⟩ := ih
    cases x with
    | braid i b =>
      cases b <;>
        constructor
      · simp [crossingImage, scalar, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul, upper]
      · simpa [crossingImage, crossingDegree] using
          fun h i => mul_zero (scalar (q : ℂ)) _ (zeroCol h) i
      · simp [crossingImage, scalar, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul, upper]
      · simpa [crossingImage, crossingDegree] using
          fun h i => mul_zero (scalar (↑(q⁻¹) : ℂ)) _ (zeroCol h) i
    | singular i =>
      have h (j : Fin 2) : (projection * (w.map (crossingImage q)).prod) j 1 = 0 := by
        fin_cases j <;> simp [projection, Matrix.mul_apply, Fin.sum_univ_two, upper]
      exact ⟨h 0, fun _ => h⟩

private lemma typeA_has_zero_column (q : ℂˣ) {x : Hecke q 2} (hx : x ∈ typeA q 2 1) :
    ∀ i, representation q x i 1 = 0 := by
  change x ∈ Submodule.span ℂ _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [representation_word, List.map_map]
    exact (typeA_word_zero q w).2 (by omega)
  | zero => simp
  | add x y hx hy ihx ihy => simp [ihx, ihy]
  | smul a x hx ih => simp [ih]

private lemma candidate_in_kernel (q : ℂˣ) (prime : Bool) :
    Submodule.span ℂ (candidates q 2 1 prime) ≤ LinearMap.ker (entry q) := by
  apply Submodule.span_le.mpr
  rintro v ⟨ks, a, _, ha, rfl⟩
  change representation q (_ * a) 0 1 = 0
  rw [map_mul]
  exact mul_zero _ _ (typeA_has_zero_column q ha) 0

private lemma does_not_span (q : ℂˣ) (prime : Bool) :
    Submodule.span ℂ (candidates q 2 1 prime) ≠ component q 2 1 := by
  intro h
  let w : List (Generator 2) := [.crossing (.singular 0), .loop false]
  have hw : word q w ∈ component q 2 1 :=
    Submodule.subset_span ⟨w, rfl, rfl⟩
  rw [← h] at hw
  have hz := candidate_in_kernel q prime hw
  change representation q (word q w) 0 1 = 0 at hz
  rw [representation_word] at hz
  norm_num [w, generatorImage, crossingImage, projection, swapMatrix,
    Matrix.mul_apply, Fin.sum_univ_two] at hz

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2101_03538.main) := by
  intro h
  exact OMA.does_not_span 1 false (h 1 2 1 (by decide) false)
