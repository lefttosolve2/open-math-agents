import OMAStatements.S_arxiv_2101_08090

namespace OMA.X_arxiv_2101_08090
open Finset
lemma parity {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (h : M.transpose = M)
    (w : Fin n → ZMod 2) (s : Finset (Fin n)) :
    (∑ i ∈ s, ∑ j ∈ s, w i * M i j * w j) = ∑ i ∈ s, w i * M i i := by
  have sym (i j) : M i j = M j i := congrFun (congrFun h j) i
  have sq (a : ZMod 2) : a*a = a := by revert a; decide
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [sum_insert ha, sum_add_distrib, ih]
    have swap : (∑ j ∈ s, w j * M j a * w a) = ∑ j ∈ s, w a * M a j * w j :=
      sum_congr rfl fun j _ => by rw [sym j a]; ring
    rw [swap,show w a*M a a*w a = w a*M a a by linear_combination M a a * sq (w a)]
    have twice (z : ZMod 2) : z+z=0 := by revert z; decide
    linear_combination twice (∑ j ∈ s, w a*M a j*w j)
end OMA.X_arxiv_2101_08090

open OMA.X_arxiv_2101_08090 Matrix Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08090.main := by
  intro n M hM _ _ _ htwo K hK i
  obtain ⟨w,hw⟩ := htwo (Pi.single i 1)
  let a (j) := -M j j-2
  let z := ∑ j, w j*a j
  have H (j) : ∑ k, M j k*w k = 2*((Pi.single i (1:ℤ) : Fin n → ℤ) j) := by
    simpa [Matrix.mulVec,dotProduct,two_smul] using congrFun hw j
  have par := parity (M.map (Int.cast : ℤ → ZMod 2)) (congrArg (fun N : Matrix _ _ ℤ =>
    N.map (Int.cast : ℤ → ZMod 2)) hM) (fun j => (w j : ZMod 2)) univ
  have two : (2 : ZMod 2) = 0 := by decide
  have Hz (j) : (∑ k, (M j k:ZMod 2)*(w k:ZMod 2)) = 0 := by
    have h := congrArg (Int.castRingHom (ZMod 2)) (H j)
    simpa [two] using h
  have zz : (z : ZMod 2) = 0 := by
    simp only [Matrix.map_apply] at par
    have hp : (∑ i, (w i : ZMod 2)*(M i i : ZMod 2)) = 0 := by
      rw [← par]
      apply sum_eq_zero
      intro j _
      simp only [mul_assoc, ← mul_sum, Hz, mul_zero]
    simp [z,a, two,hp]
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp zz
  refine ⟨t,?_⟩
  let W (j) : ℚ := w j
  let A := M.map (Int.cast : ℤ → ℚ)
  have hW : A *ᵥ W = 2 • (Pi.single i (1:ℚ) : Fin n → ℚ) := by
    funext j
    change (∑ k, (M j k:ℚ)*(w k:ℚ)) = _
    have h := congrArg (Int.castRingHom ℚ) (H j)
    by_cases hij : j = i <;> norm_num [Pi.single_apply,two_smul,Pi.add_apply,hij] at h ⊢ <;> exact h
  have e := dotProduct_transpose_mulVec A W K
  have hsym : A.transpose = A := congrArg (fun N : Matrix _ _ ℤ => N.map (Int.cast : ℤ → ℚ)) hM
  rw [hsym,hK,hW,dotProduct_smul,dotProduct_single_one] at e
  have he : ((z:ℤ):ℚ) = 2*K i := by
    simpa [z,a,W,dotProduct,two_smul,two_mul] using e
  rw [ht] at he
  push_cast at he
  linarith
