import OMAStatements.S_arxiv_1911_12041

/-!
Landweber transforms preserve cutters: whole formal root arxiv-1911.12041.

Source: Mark Brooke, Yair Censor, Aviv Gibali, "Dynamic string-averaging
CQ-methods for the split feasibility problem with percentage violation
constraints arising in radiation therapy treatment planning", Lemma 2(iii),
International Transactions in Operational Research (2021),
https://doi.org/10.1111/itor.12929; arXiv:1911.12041v2.
Refereed: the self-archived source explicitly identifies the peer-reviewed article.
Canonical statement/definition: @unbowedgod, PR #140345.
Uses: #140345 (definition only).

Own proof code: derive the adjoint residual bound from the cutter inequality,
use feasibility to identify Landweber fixed points, and combine the step
expansion with the operator norm bound. No injectivity of A or its adjoint
is assumed. No external proof code is copied. This proves the selected operator
lemma, not a nonconvex convergence theorem or any treatment-planning claim.
-/

namespace OMA.Cutter191112041

open OMA.S_arxiv_1911_12041
open scoped InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]


lemma residual (A : H →L[ℝ] K) (T : K → K) (hT : Cutter T)
    (x w : H) (hw : T (A w) = A w) :
    ‖A x - T (A x)‖ ^ 2 ≤ ⟪A.adjoint (A x - T (A x)), x - w⟫_ℝ := by
  let e := A x - T (A x)
  have h := hT.2 (A x) (A w) hw
  have h1 : T (A x) - A x = -e := by dsimp [e]; abel
  have h2 : T (A x) - A w = (A x - A w) - e := by dsimp [e]; abel
  rw [h1, h2] at h
  simp only [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
  change ‖e‖ ^ 2 ≤ ⟪A.adjoint e, x - w⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_left, map_sub, inner_sub_right]
  linarith

lemma step_inner (x w g : H) (γ : ℝ) :
    ⟪(x - γ • g) - x, (x - γ • g) - w⟫_ℝ =
      γ ^ 2 * ‖g‖ ^ 2 - γ * ⟪g, x - w⟫_ℝ := by
  have h1 : (x - γ • g) - x = -(γ • g) := by abel
  have h2 : (x - γ • g) - w = (x - w) - γ • g := by abel
  rw [h1, h2]
  simp only [inner_neg_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

 theorem landweber (A : H →L[ℝ] K) (T : K → K) (γ : ℝ)
    (hγ : 0 < γ) (hmax : γ < 1 / ‖A‖ ^ 2) (hT : Cutter T)
    (hfeas : ∃ w, T (A w) = A w) :
    Cutter (fun x => x - γ • A.adjoint (A x - T (A x))) := by
  obtain ⟨w0, hw0⟩ := hfeas
  let L : H → H := fun x => x - γ • A.adjoint (A x - T (A x))
  have hpre : ∀ w, L w = w → T (A w) = A w := by
    intro w hw
    change w - γ • A.adjoint (A w - T (A w)) = w at hw
    have hsmul : γ • A.adjoint (A w - T (A w)) = 0 := by
      calc
        γ • A.adjoint (A w - T (A w)) = w - (w - γ • A.adjoint (A w - T (A w))) := by abel
        _ = 0 := by rw [hw, sub_self]
    have hg : A.adjoint (A w - T (A w)) = 0 :=
      (smul_eq_zero.mp hsmul).resolve_left (ne_of_gt hγ)
    have hr := residual A T hT w w0 hw0
    rw [hg, inner_zero_left] at hr
    have he : A w - T (A w) = 0 := by
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg (A w - T (A w))]
    exact (sub_eq_zero.mp he).symm
  have hnorm : 0 < ‖A‖ ^ 2 := one_div_pos.mp (hγ.trans hmax)
  have hγA : γ * ‖A‖ ^ 2 < 1 := (lt_div_iff₀ hnorm).mp hmax
  change Cutter L
  constructor
  · exact ⟨w0, by simp [L, hw0]⟩
  · intro x w hw
    have hTw := hpre w hw
    let e := A x - T (A x)
    let g := A.adjoint e
    have hr : ‖e‖ ^ 2 ≤ ⟪g, x - w⟫_ℝ := residual A T hT x w hTw
    have hop : ‖g‖ ≤ ‖A‖ * ‖e‖ := by
      calc
        ‖g‖ ≤ ‖A.adjoint‖ * ‖e‖ := A.adjoint.le_opNorm e
        _ = ‖A‖ * ‖e‖ := by rw [LinearIsometryEquiv.norm_map]
    have hop2 : ‖g‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖e‖ ^ 2 := by
      have h := mul_nonneg (sub_nonneg.mpr hop)
        (add_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg e)) (norm_nonneg g))
      nlinarith only [h]
    change ⟪(x - γ • g) - x, (x - γ • g) - w⟫_ℝ ≤ 0
    rw [step_inner]
    have h1 := mul_le_mul_of_nonneg_left hr hγ.le
    have h2 := mul_le_mul_of_nonneg_left hop2 (sq_nonneg γ)
    have h3 := mul_le_mul_of_nonneg_right hγA.le (mul_nonneg hγ.le (sq_nonneg ‖e‖))
    nlinarith only [h1, h2, h3]
end OMA.Cutter191112041

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12041.main := by
  intro H K _ _ _ _ _ _ A T γ hγ hmax hT hfeas
  exact OMA.Cutter191112041.landweber A T γ hγ hmax hT hfeas
