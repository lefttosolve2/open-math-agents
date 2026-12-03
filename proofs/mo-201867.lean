import OMAStatements.S_mo_201867
open Matrix Set OMA.S_mo_201867
open scoped BigOperators

namespace OMA.X_mo_201867

lemma orth_bound {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : OMA.S_mo_201867.Orthogonal Q) (i j : Fin k) : |Q i j| ≤ 1 := by
  have h : (∑ a, (Q a j)^2) = 1 := by
    have e := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M j j) hQ
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,pow_two] using e
  apply abs_le_of_sq_le_sq ?_ zero_le_one
  rw [one_pow, ← h]
  exact Finset.single_le_sum (fun a _ => sq_nonneg (Q a j)) (Finset.mem_univ i)

end OMA.X_mo_201867

open OMA.X_mo_201867

set_option maxHeartbeats 500000 in
theorem OMA.solution : type_of% @OMA.S_mo_201867.main := by
  intro n k _ D
  let P := Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ
  let M := ∑ a, ∑ b, (D a b)^2
  let B := ∑ a, ∑ b, |D a b|
  let R := M+B+1
  have hM : 0 ≤ M := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (D a b)
  have hB : 0 ≤ B := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg (D a b)
  let F (p : P) := loss D p.1 p.2
  let Tset : Set P := {p | Toeplitz p.1}
  let Qset : Set P := {p | OMA.S_mo_201867.Orthogonal p.2}
  let Box : Set P :=
    ((Icc (-R) R).matrix : Set (Matrix (Fin n) (Fin k) ℝ)) ×ˢ
      ((Icc (-1) 1).matrix : Set (Matrix (Fin k) (Fin k) ℝ))
  have hbox (p : P) (hp : p ∈ Qset) (hL : F p ≤ M) : p ∈ Box := by
    have hQ (i j) := orth_bound hp i j
    refine ⟨?_,fun i j => abs_le.mp (hQ i j)⟩
    intro i j
    have hsingle : (p.1 i j - (D*p.2) i j)^2 ≤ F p := by
      change _ ≤ ∑ a, ∑ b, (p.1 a b - (D*p.2) a b)^2
      exact (Finset.single_le_sum (fun b _ => sq_nonneg (p.1 i b - (D*p.2) i b))
        (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun a _ =>
            Finset.sum_nonneg fun b _ => sq_nonneg (p.1 a b - (D*p.2) a b)) (Finset.mem_univ i))
    have hres : |p.1 i j - (D*p.2) i j| ≤ M+1 :=
      abs_le_of_sq_le_sq (hsingle.trans (hL.trans (by nlinarith [sq_nonneg M]))) (by positivity)
    have hdq : |(D*p.2) i j| ≤ B := by
      rw [Matrix.mul_apply]
      calc
        |∑ a, D i a * p.2 a j| ≤ ∑ a, |D i a * p.2 a j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, |D i a| := by
          apply Finset.sum_le_sum
          intro a _
          rw [abs_mul]
          calc
            _ ≤ |D i a| * 1 := mul_le_mul_of_nonneg_left (hQ a j) (abs_nonneg _)
            _ = _ := mul_one _
        _ ≤ B := Finset.single_le_sum
          (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg (D a b)) (Finset.mem_univ i)
    apply abs_le.mp
    calc
      |p.1 i j| = |(p.1 i j - (D*p.2) i j) + (D*p.2) i j| := by rw [sub_add_cancel]
      _ ≤ |p.1 i j - (D*p.2) i j| + |(D*p.2) i j| := abs_add_le _ _
      _ ≤ R := by dsimp only [R]; linarith
  have ht : IsClosed Tset := by
    change IsClosed {p : P | Toeplitz p.1}
    simp only [Toeplitz,Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun i' => isClosed_iInter fun j' => isClosed_iInter fun _ => ?_
    have hf : Continuous (fun p : P => p.1) := continuous_fst
    exact isClosed_eq (hf.matrix_elem i j) (hf.matrix_elem i' j')
  have hq : IsClosed Qset := by
    change IsClosed {p : P | p.2.transpose * p.2 = 1}
    exact isClosed_eq (continuous_snd.matrix_transpose.matrix_mul continuous_snd) continuous_const
  let K := Box ∩ (Tset ∩ Qset)
  have hK : IsCompact K := ((isCompact_Icc.matrix).prod (isCompact_Icc.matrix)).inter_right (ht.inter hq)
  have hF : Continuous F := by
    change Continuous (fun p : P => ∑ i, ∑ j, (p.1 i j - (D*p.2) i j)^2)
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have hd : Continuous (fun p : P => D*p.2) := continuous_const.matrix_mul continuous_snd
    exact (((continuous_apply_apply i j).comp continuous_fst).sub (hd.matrix_elem i j)).pow 2
  let p₀ : P := (0,1)
  have hT₀ : p₀ ∈ Tset := by simp [p₀,Tset,Toeplitz]
  have hQ₀ : p₀ ∈ Qset := by simp [p₀,Qset,OMA.S_mo_201867.Orthogonal]
  have hF₀ : F p₀ = M := by simp [F,p₀,loss,M]
  have h₀ : p₀ ∈ K := ⟨hbox p₀ hQ₀ hF₀.le, hT₀,hQ₀⟩
  obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn ⟨p₀,h₀⟩ hF.continuousOn
  refine ⟨p.1,p.2,hp.2.1,hp.2.2,fun i j => abs_le.mpr (hp.1.1 i j),
    fun i j => abs_le.mpr (hp.1.2 i j),?_⟩
  intro U V hU hV
  by_cases h : F (U,V) ≤ M
  · exact hmin ⟨hbox (U,V) hV h,hU,hV⟩
  · exact (hmin h₀).trans (hF₀.trans_le (le_of_not_ge h))
