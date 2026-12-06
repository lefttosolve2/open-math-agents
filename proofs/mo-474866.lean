import OMAStatements.S_mo_474866
import Mathlib

namespace OMA.S_mo_474866.Proof

open Matrix
open scoped Matrix.Norms.Operator

/-!
Proof of `OMA.S_mo_474866.main`: any finite shear-factorization `L` of length
`m` can be refined to arbitrarily small generator norms `< ε` by splitting each
shear step `exp(h • lower a)` (resp. `exp(h • upper b)`) into `N` equal
commuting steps `(a / N, 0)` (resp. `(0, b / N)`).
-/

private def zeroCoeff {n : ℕ} : Coeff n :=
  ⟨0, fun _ _ => rfl⟩

private def smulCoeff {n : ℕ} (c : ℝ) (a : Coeff n) : Coeff n :=
  ⟨c • a.val, fun i j => by simp [a.2 i j]⟩

private lemma lower_zero {n : ℕ} : lower (zeroCoeff (n := n)) = 0 := by
  ext r c
  rcases r with r | r <;> rcases c with c | c <;> simp [lower, zeroCoeff]

private lemma upper_zero {n : ℕ} : upper (zeroCoeff (n := n)) = 0 := by
  ext r c
  rcases r with r | r <;> rcases c with c | c <;> simp [upper, zeroCoeff]

private lemma lower_smul {n : ℕ} (c : ℝ) (a : Coeff n) :
    lower (smulCoeff c a) = c • lower a := by
  ext r c'
  rcases r with r | r <;> rcases c' with c' | c' <;> simp [lower, smulCoeff]

private lemma upper_smul {n : ℕ} (c : ℝ) (b : Coeff n) :
    upper (smulCoeff c b) = c • upper b := by
  ext r c'
  rcases r with r | r <;> rcases c' with c' | c' <;> simp [upper, smulCoeff]

private lemma exp_pow_eq {n : ℕ} (X : Big n) (k : ℕ) :
    (NormedSpace.exp X) ^ k = NormedSpace.exp ((k : ℝ) • X) := by
  rw [← Matrix.exp_nsmul k X]
  congr 1
  ext r c
  simp

private lemma mem_le_map_sum {α : Type*} (g : α → ℝ) (hg : ∀ x, 0 ≤ g x)
    {a : α} {L : List α} (ha : a ∈ L) : g a ≤ (L.map g).sum := by
  induction L with
  | nil => contradiction
  | cons b L' ih =>
    have hsum_nn : 0 ≤ (L'.map g).sum := by
      refine List.sum_nonneg fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
      exact hg y
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp only [List.map_cons, List.sum_cons]
      linarith
    · simp only [List.map_cons, List.sum_cons]
      linarith [hg b, ih ha']

private lemma word_append {n : ℕ} (h : ℝ) (L₁ L₂ : List (Pair n)) :
    word h (L₁ ++ L₂) = word h L₁ * word h L₂ := by
  simp [word, List.map_append, List.prod_append]

private lemma word_step {n : ℕ} (h : ℝ) (N : ℕ) (hN : N ≠ 0) (p : Pair n) :
    word h (List.replicate N (smulCoeff (N : ℝ)⁻¹ p.1, zeroCoeff) ++
      List.replicate N (zeroCoeff, smulCoeff (N : ℝ)⁻¹ p.2)) =
      NormedSpace.exp (h • lower p.1) * NormedSpace.exp (h • upper p.2) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [word_append]
  have hleft :
      word h (List.replicate N (smulCoeff (N : ℝ)⁻¹ p.1, zeroCoeff)) =
        NormedSpace.exp (h • lower p.1) := by
    dsimp only [word]
    rw [List.map_replicate, List.prod_replicate, upper_zero, smul_zero,
      NormedSpace.exp_zero, mul_one, lower_smul, smul_comm h (N : ℝ)⁻¹ (lower p.1),
      exp_pow_eq, smul_smul, mul_inv_cancel₀ hNR, one_smul]
  have hright :
      word h (List.replicate N (zeroCoeff, smulCoeff (N : ℝ)⁻¹ p.2)) =
        NormedSpace.exp (h • upper p.2) := by
    dsimp only [word]
    rw [List.map_replicate, List.prod_replicate, lower_zero, smul_zero,
      NormedSpace.exp_zero, one_mul, upper_smul, smul_comm h (N : ℝ)⁻¹ (upper p.2),
      exp_pow_eq, smul_smul, mul_inv_cancel₀ hNR, one_smul]
  rw [hleft, hright]

private lemma main_proof :
    ∀ (n : ℕ) [NeZero n] (A B C : Coeff n) (h : ℝ)
      (_hC : C.val ≠ 0) (_hM : (fromBlocks A.val C.val C.val.transpose B.val).PosDef)
      (L : List (Pair n))
      (hf : word h L = NormedSpace.exp (h • ((fromBlocks 0 (-1) 1 0 : Big n) *
        fromBlocks A.val C.val C.val.transpose B.val))),
      ∀ ε : ℝ, 0 < ε → ∃ K : List (Pair n),
        word h K = NormedSpace.exp (h • ((fromBlocks 0 (-1) 1 0 : Big n) *
          fromBlocks A.val C.val C.val.transpose B.val)) ∧
        ∀ p ∈ K, ‖lower p.1‖ < ε ∧ ‖upper p.2‖ < ε := by
  intro n _ _ _ _ h _ _ L hf ε hε
  let S : ℝ := (L.map fun p => ‖lower p.1‖ + ‖upper p.2‖).sum
  have hS_nn : 0 ≤ S := by
    refine List.sum_nonneg ?_
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hS_mem : ∀ p ∈ L, ‖lower p.1‖ ≤ S ∧ ‖upper p.2‖ ≤ S := by
    intro p hp
    have hle := mem_le_map_sum (fun q : Pair n => ‖lower q.1‖ + ‖upper q.2‖)
      (fun q => add_nonneg (norm_nonneg _) (norm_nonneg _)) hp
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hle,
      (le_add_of_nonneg_left (norm_nonneg _)).trans hle⟩
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (S / ε)
  have hN_pos : (0 : ℝ) < N := (div_nonneg hS_nn hε.le).trans_lt hN_gt
  have hN_ne : N ≠ 0 := Nat.cast_pos.mp hN_pos |>.ne'
  let step : Pair n → List (Pair n) := fun p =>
    List.replicate N (smulCoeff (N : ℝ)⁻¹ p.1, zeroCoeff) ++
      List.replicate N (zeroCoeff, smulCoeff (N : ℝ)⁻¹ p.2)
  refine ⟨L.flatMap step, ?_, ?_⟩
  · rw [← hf]
    clear hf hS_mem hS_nn S hN_gt
    induction L with
    | nil => rfl
    | cons p L' ih =>
      rw [List.flatMap_cons, word_append, ih, word_step h N hN_ne p]
      rfl
  · intro q hq
    rcases List.mem_flatMap.mp hq with ⟨p, hpL, hqp⟩
    obtain ⟨hp1, hp2⟩ := hS_mem p hpL
    have hS_lt : (N : ℝ)⁻¹ * S < ε := by
      rw [inv_mul_lt_iff₀ hN_pos]
      exact (div_lt_iff₀ hε).mp hN_gt
    rcases List.mem_append.mp hqp with hq1 | hq2
    · rcases List.mem_replicate.mp hq1 with ⟨_, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [lower_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
        exact (mul_le_mul_of_nonneg_left hp1 (inv_nonneg.mpr hN_pos.le)).trans_lt hS_lt
      · rw [upper_zero, norm_zero]
        exact hε
    · rcases List.mem_replicate.mp hq2 with ⟨_, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [lower_zero, norm_zero]
        exact hε
      · rw [upper_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
        exact (mul_le_mul_of_nonneg_left hp2 (inv_nonneg.mpr hN_pos.le)).trans_lt hS_lt

end OMA.S_mo_474866.Proof

theorem OMA.solution : type_of% @OMA.S_mo_474866.main :=
  OMA.S_mo_474866.Proof.main_proof
