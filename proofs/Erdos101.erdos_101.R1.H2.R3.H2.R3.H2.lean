import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R3
import Mathlib

namespace E101W46453H2
open MvPolynomial

noncomputable def linePoly (p₀ v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : Polynomial ℝ :=
  Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X

lemma linePoly_natDegree_le (p₀ v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (linePoly p₀ v i).natDegree ≤ 1 := by
  dsimp [linePoly]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

lemma eval_subst (p₀ v : EuclideanSpace ℝ (Fin 2)) (F : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (MvPolynomial.eval₂ Polynomial.C (linePoly p₀ v) F).eval t =
      MvPolynomial.eval (fun i => p₀ i + t * v i) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, hf, map_mul, eval_X, linePoly,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    ring

lemma natDegree_subst_le (p₀ v : EuclideanSpace ℝ (Fin 2)) (F : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.eval₂ Polynomial.C (linePoly p₀ v) F).natDegree ≤ F.totalDegree := by
  classical
  rw [MvPolynomial.eval₂_eq]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun m hm => ?_⟩
  dsimp only [Function.comp_apply]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hsum : ∑ i ∈ m.support, ((linePoly p₀ v i) ^ m i).natDegree ≤ ∑ i ∈ m.support, m i := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc ((linePoly p₀ v i) ^ m i).natDegree
        ≤ m i * (linePoly p₀ v i).natDegree := Polynomial.natDegree_pow_le
      _ ≤ m i * 1 := Nat.mul_le_mul_left _ (linePoly_natDegree_le p₀ v i)
      _ = m i := mul_one _
  have hm_eq : m.sum (fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  exact hsum.trans (by rw [← hm_eq]; exact Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d.sum fun _ e => e) hm)

end E101W46453H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3.H2 := by
  classical
  intro d F hd p₀ v t₀ hne R
  let W : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C (E101W46453H2.linePoly p₀ v) F
  have hW_ne : W ≠ 0 := by
    rintro h0
    apply hne
    rw [← E101W46453H2.eval_subst]
    change W.eval t₀ = 0
    simp [h0]
  let Z := R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)
  have hval_le : Z.val ≤ W.roots := by
    rw [Multiset.le_iff_count]
    intro t
    rw [Polynomial.count_roots]
    by_cases ht : t ∈ Z
    · rw [Multiset.count_eq_one_of_mem Z.nodup ht]
      apply (Polynomial.rootMultiplicity_pos hW_ne).mpr
      change W.eval t = 0
      rw [E101W46453H2.eval_subst]
      exact (Finset.mem_filter.mp ht).2
    · simp [Multiset.count_eq_zero.mpr ht]
  calc Z.card = Z.val.card := rfl
    _ ≤ W.roots.card := Multiset.card_le_card hval_le
    _ ≤ W.natDegree := Polynomial.card_roots' W
    _ ≤ F.totalDegree := E101W46453H2.natDegree_subst_le p₀ v F
    _ ≤ d := hd
