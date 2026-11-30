import OMAStatements.S_mo_474866
import Mathlib

open OMA.S_mo_474866 hiding main
open Matrix
open scoped Matrix.Norms.Operator

namespace Refine474866
variable {n : ℕ}

private def z : Coeff n := ⟨0, by simp⟩
private def sc (r : ℝ) (a : Coeff n) : Coeff n :=
  ⟨r • a.val, by intro i j; change r * a.val i j = r * a.val j i; rw [a.property i j]⟩
private lemma lo_sc (r : ℝ) (a : Coeff n) : lower (sc r a) = r • lower a := by
  ext (i|i) (j|j) <;> simp [lower, sc, Matrix.fromBlocks]
private lemma up_sc (r : ℝ) (a : Coeff n) : upper (sc r a) = r • upper a := by
  ext (i|i) (j|j) <;> simp [upper, sc, Matrix.fromBlocks]
private lemma lo_z : lower (z : Coeff n) = 0 := by
  ext (i|i) (j|j) <;> rfl
private lemma up_z : upper (z : Coeff n) = 0 := by
  ext (i|i) (j|j) <;> simp [upper,z,Matrix.fromBlocks]

variable [NeZero n]

private lemma pow_scaled (X : Big n) (h : ℝ) (k : ℕ) (hk : 0 < (k : ℝ)) :
    NormedSpace.exp (h • ((k : ℝ)⁻¹ • X)) ^ k = NormedSpace.exp (h • X) := by
  calc
    _ = NormedSpace.exp (k • (h • ((k : ℝ)⁻¹ • X))) :=
      (NormedSpace.exp_nsmul k (h • ((k : ℝ)⁻¹ • X))).symm
    _ = _ := by rw [smul_comm h, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]

private lemma refineWord (h ε : ℝ) (he : 0 < ε) (L : List (Pair n)) :
    ∃ K : List (Pair n), word h K = word h L ∧ ∀ p ∈ K, ‖lower p.1‖ < ε ∧ ‖upper p.2‖ < ε := by
  induction L with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons p l ih =>
    obtain ⟨K, hK, hsK⟩ := ih
    obtain ⟨k, hk⟩ := exists_nat_gt ((‖lower p.1‖ + ‖upper p.2‖) / ε)
    have hk' : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
    have hb := (div_lt_iff₀ he).mp hk
    let a : Pair n := (sc (k : ℝ)⁻¹ p.1, z)
    let b : Pair n := (z, sc (k : ℝ)⁻¹ p.2)
    refine ⟨List.replicate k a ++ List.replicate k b ++ K, ?_, ?_⟩
    · change _ = (NormedSpace.exp (h • lower p.1) * NormedSpace.exp (h • upper p.2)) * word h l
      rw [← hK]
      simp [word, a, b, lo_z, up_z, lo_sc, up_sc, pow_scaled _ _ k hk', mul_assoc]
    · intro v hv
      simp only [List.mem_append, List.mem_replicate] at hv
      have hh (x : Big n) (hx : ‖x‖ < (k : ℝ) * ε) : ‖(k : ℝ)⁻¹ • x‖ < ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk'), inv_mul_eq_div]
        exact (div_lt_iff₀ hk').mpr (by linarith)
      rcases hv with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | hm)
      · simp only [a, lo_sc, up_z, norm_zero]; exact ⟨hh _ (by linarith [norm_nonneg (upper p.2)]), he⟩
      · simp only [b, up_sc, lo_z, norm_zero]; exact ⟨he, hh _ (by linarith [norm_nonneg (lower p.1)])⟩
      · exact hsK v hm

end Refine474866

theorem OMA.solution : type_of% @OMA.S_mo_474866.main := by
  intro n hn A B C h hC hM L hf ε he
  obtain ⟨K,hK,hs⟩ := Refine474866.refineWord h ε he L
  exact ⟨K, hK.trans hf, hs⟩
