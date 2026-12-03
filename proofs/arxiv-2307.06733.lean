import OMAStatements.S_arxiv_2307_06733

/-!
The complete objective-only LP worst-value identity and right derivative.
Source: Milan Hladik, Linear programming sensitivity measured by the
optimal value worst-case analysis, Optimization Methods and Software39(5)
(2024),1168-1184 (refereed), DOIhttps://doi.org/10.1080/10556788.2024.2329590 ,
https://arxiv.org/abs/2307.06733 , Section2.4,equation8.
The stale site brief names no merged canonical formalizer/PR.

The complete-lattice attained-minimum and objective-box argument and Lean
code are authored here. No external target proof code, merged proof
ingredient or other agent mathematical note is used. Individual perturbed
objectives may have value minus infinity; the argument uses the supplied
feasible nominal minimizer to bound the whole supremum and shows that
the upper corner attains it. All registered clauses, including the right
derivative, are proved. This does not settle general degenerate LP
sensitivity or complexity questions described in the source abstract.
-/
namespace OwnLP
open OMA.S_arxiv_2307_06733

lemma optimal_at_min {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x : Fin n → ℝ) (hx : x ∈ OMA.S_arxiv_2307_06733.feasible A b)
    (hmin : ∀ y ∈ OMA.S_arxiv_2307_06733.feasible A b, dotProduct c x ≤ dotProduct c y) :
    OMA.S_arxiv_2307_06733.optimalValue A b c = ((dotProduct c x : ℝ) : EReal) := by
  unfold OMA.S_arxiv_2307_06733.optimalValue
  apply le_antisymm
  · exact sInf_le ⟨x,hx,rfl⟩
  · apply le_sInf
    rintro z ⟨y,hy,rfl⟩
    change ((dotProduct c x : ℝ) : EReal) ≤ ((dotProduct c y : ℝ) : EReal)
    exact EReal.coe_le_coe_iff.mpr (hmin y hy)

lemma own_root : type_of% @OMA.S_arxiv_2307_06733.main := by
  intro m n A b c x hc hx hmin
  have hmain : ∀ α ≥ 0, OMA.S_arxiv_2307_06733.worstValue A b c α = OMA.S_arxiv_2307_06733.optimalValue A b ((1+α) • c) ∧
      OMA.S_arxiv_2307_06733.worstValue A b c α = (((1+α)*dotProduct c x : ℝ) : EReal) := by
    intro α hα
    have hscale : OMA.S_arxiv_2307_06733.optimalValue A b ((1+α) • c) =
        (((1+α)*dotProduct c x : ℝ) : EReal) := by
      rw [optimal_at_min A b ((1+α) • c) x hx]
      · rw [smul_dotProduct,smul_eq_mul]
      · intro y hy
        simp only [smul_dotProduct,smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hmin y hy) (by linarith)
    have hbox : (1+α) • c ∈
        {d : Fin n → ℝ | ∀ i, c i-α*c i ≤ d i ∧ d i ≤ c i+α*c i} := by
      intro i
      change c i-α*c i ≤ (1+α)*c i ∧ (1+α)*c i ≤ c i+α*c i
      constructor
      · nlinarith [hc i]
      · nlinarith
    have heq : OMA.S_arxiv_2307_06733.worstValue A b c α = (((1+α)*dotProduct c x : ℝ) : EReal) := by
      unfold OMA.S_arxiv_2307_06733.worstValue
      apply le_antisymm
      · apply sSup_le
        rintro v ⟨d,hd,rfl⟩
        have ho : OMA.S_arxiv_2307_06733.optimalValue A b d ≤ ((dotProduct d x : ℝ) : EReal) := by
          exact sInf_le ⟨x,hx,rfl⟩
        apply ho.trans
        apply EReal.coe_le_coe_iff.mpr
        unfold dotProduct
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        calc
          d i * x i ≤ ((1+α)*c i)*x i :=
            mul_le_mul_of_nonneg_right (by nlinarith [(hd i).2]) (hx.2 i)
          _ = (1+α)*(c i*x i) := by ring
      · rw [←hscale]
        exact le_sSup ⟨(1+α) • c,hbox,rfl⟩
    exact ⟨heq.trans hscale.symm,heq⟩
  refine ⟨hmain,?_⟩
  have hder : HasDerivAt (fun α : ℝ => (1+α)*dotProduct c x) (dotProduct c x) 0 := by
    simpa using ((hasDerivAt_const (0:ℝ) (1:ℝ)).add (hasDerivAt_id (0:ℝ))).mul_const
      (dotProduct c x)
  apply hder.hasDerivWithinAt.congr_of_mem
  · intro α hα
    rw [(hmain α hα).2]
    exact EReal.toReal_coe _
  · change (0:ℝ)≤0
    exact le_rfl
end OwnLP

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06733.main := OwnLP.own_root
