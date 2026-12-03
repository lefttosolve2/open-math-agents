import OMAStatements.S_mo_401929

/-!
# Translating the samples of a Gram matrix

A translation leaves the Gram quadratic form unchanged on vectors perpendicular
to the translation. The difference of the two matrices factors through two
columns. Two explicit unit-sample configurations give the same shifted matrix
and different original determinants.

Proof credits

MathOverflow user rostader posed question 401929. Connor Anderson supplied
the registered statement. Starky's Lean proof in PR 29571 supplied the update
identity and the rational sample configurations used here. For @follperson,
OpenAI Codex (gpt-6.1-sol) developed and formalized the quadratic-form and
rank-factorization arguments. OpenAI Codex (gpt-6.2-astra) reviewed the full
proof, revised the presentation, and verified this version for submission.
-/
namespace TranslatedGram
open Matrix Finset OMA.S_mo_401929
open scoped Matrix
private noncomputable abbrev sampleGram {ι : Type} [Fintype ι] {n : ℕ} (x : ι → Vec n) : Mat n :=
  OMA.S_mo_401929.gram x

lemma rank_two_outer {n : ℕ} (a b c d : Vec n) :
    (vecMulVec a b + vecMulVec c d).rank ≤ 2 := by
  let U : Matrix (Fin n) (Fin 2) ℝ := fun i => ![a i, c i]
  let V : Matrix (Fin 2) (Fin n) ℝ := ![b, d]
  have h : vecMulVec a b + vecMulVec c d = U * V := by
    ext i j
    change a i * b j + c i * d j = ∑ k, U i k * V k j
    simp [U, V, Fin.sum_univ_two]
  rw [h]
  exact (rank_mul_le_left U V).trans (by simpa using rank_le_card_width U)

private lemma gram_update {T n : ℕ} (x : Fin T → Vec n) (e : Vec n) :
    sampleGram (fun t => x t + e) - sampleGram x =
      vecMulVec ((∑ t, x t) + (T : ℝ) • e) e + vecMulVec e (∑ t, x t) := by
  ext i j
  simp only [sampleGram, OMA.S_mo_401929.gram, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, vecMulVec_apply, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib, show (T : ℝ) * e i = ∑ _t : Fin T, e i by simp, add_mul, Finset.sum_mul, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

private noncomputable def xs (t : Sample) : Vec 2 :=
  let i := 6 * t.1.val + t.2.val
  if i < 2 then ![1, 0] else
    ![(if i < 4 then 3/5 else -3/5), (if i = 3 ∨ 8 ≤ i then -4/5 else 4/5)]

private noncomputable def ys (t : Sample) : Vec 2 :=
  let i := 6 * t.1.val + t.2.val
  if i < 2 then ![1, 0] else if i < 4 then ![3/5,4/5] else ![-3/5,-4/5]

lemma gram_quadratic {T n : ℕ} (x : Fin T → Vec n) (u : Vec n) :
    u ⬝ᵥ (sampleGram x *ᵥ u) = ∑ t, (x t ⬝ᵥ u) ^ 2 := by
  simp [sampleGram, OMA.S_mo_401929.gram, sum_mulVec, dotProduct_sum, vecMulVec_mulVec,
    dotProduct_smul, pow_two, dotProduct_comm]

lemma common_eigenvalue {T n : ℕ} (x : Fin T → Vec n) (e u : Vec n)
    (hu : u ≠ 0) (he : u ⬝ᵥ e = 0) (a b : ℝ)
    (ha : sampleGram x *ᵥ u = a • u) (hb : sampleGram (fun t => x t + e) *ᵥ u = b • u) : a = b := by
  have hq : u ⬝ᵥ (sampleGram x *ᵥ u) = u ⬝ᵥ (sampleGram (fun t => x t + e) *ᵥ u) := by
    simp [gram_quadratic, add_dotProduct, dotProduct_comm e u, he]
  rw [ha, hb, dotProduct_smul, dotProduct_smul] at hq
  exact mul_right_cancel₀ (fun h => hu (dotProduct_self_eq_zero.mp h)) hq

end TranslatedGram

open TranslatedGram OMA.S_mo_401929 Matrix

set_option maxRecDepth 2000 in
theorem OMA.solution : type_of% @OMA.S_mo_401929.main := by
  refine ⟨?_, ?_⟩
  · intro T n x e
    refine ⟨gram_update x e, ?_, common_eigenvalue x e⟩
    rw [gram_update]
    exact rank_two_outer _ _ _ _
  · have facts : (∀ t, xs t ⬝ᵥ xs t = 1 ∧ ys t ⬝ᵥ ys t = 1) ∧
        sampleGram (fun t => xs t + ![1, 0]) = !![72/5,0;0,32/5] ∧
        sampleGram (fun t => ys t + ![1, 0]) = !![72/5,0;0,32/5] ∧
        sampleGram xs = !![28/5,0;0,32/5] ∧ sampleGram ys = !![28/5,24/5;24/5,32/5] := by
      norm_num [funext_iff, Pi.add_apply, Matrix.ext_iff, Fin.forall_fin_succ, sampleGram, OMA.S_mo_401929.gram, xs, ys,
        dotProduct, vecMulVec, Fintype.sum_prod_type, Fin.sum_univ_succ]
    obtain ⟨unit_samples, shifted_x, shifted_y, gram_x, gram_y⟩ := facts
    refine ⟨xs, ys, unit_samples, shifted_x, shifted_y, gram_x, gram_y, ?_⟩
    intro h
    have hd := congrArg (fun P => P.coeff 0) h
    have hdet := (Matrix.det_eq_sign_charpoly_coeff (sampleGram xs)).trans
      ((congrArg (fun v : ℝ => (-1 : ℝ) ^ Fintype.card (Fin 2) * v) hd).trans
        (Matrix.det_eq_sign_charpoly_coeff (sampleGram ys)).symm)
    rw [gram_x, gram_y] at hdet
    norm_num [Matrix.det_fin_two] at hdet
