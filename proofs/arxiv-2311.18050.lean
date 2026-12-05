import OMAStatements.S_arxiv_2311_18050
import Mathlib.Tactic

open scoped BigOperators Pointwise

namespace HN2311

theorem main_body {N : Type*} [AddCommGroup N] [Module ℚ N] [FiniteDimensional ℚ N]
    (B : LinearMap.BilinForm ℚ N) (_hsym : B.IsSymm)
    (hpos : ∀ x ≠ 0, 0 < B x x) (S : Finset N) (hne : S.Nonempty)
    (γ : N) (hγ : ∀ x ∈ S, B γ x = 1) :
    (0 : N) ∈ convexHull ℚ ((-(B γ γ)⁻¹ • γ) +ᵥ (S : Set N)) ↔
      ∃ c : N → ℚ, (∀ x ∈ S, 0 ≤ c x) ∧ ∑ x ∈ S, c x • x = γ := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hγ0 : γ ≠ 0 := by
    intro h
    have h1 := hγ x₀ hx₀
    rw [h, map_zero, LinearMap.zero_apply] at h1
    exact one_ne_zero h1.symm
  have hBB : 0 < B γ γ := hpos γ hγ0
  have hBB' : (B γ γ : ℚ) ≠ 0 := ne_of_gt hBB
  have vadd_mem (x : N) (s : Set N) (z : N) : z ∈ x +ᵥ s ↔ ∃ y ∈ s, x + y = z := by
    show z ∈ (fun y => x + y) '' s ↔ ∃ y ∈ s, x + y = z
    rw [Set.mem_image]
  -- the pivotal trick: applying B γ to any nonneg combination equal to γ reads off the
  -- sum of coefficients, because B γ x = 1 on S
  have key (c : N → ℚ) (hsum : ∑ x ∈ S, c x • x = γ) : ∑ x ∈ S, c x = B γ γ := by
    have h := congr_arg (B γ) hsum
    rw [map_sum] at h
    rw [Finset.sum_congr rfl (fun x _ => by rw [map_smul, smul_eq_mul])] at h
    rw [Finset.sum_congr rfl (fun x hx => by rw [hγ x hx, mul_one])] at h
    exact h
  have htrans : (0 : N) ∈ (-(B γ γ)⁻¹ • γ) +ᵥ convexHull ℚ (S : Set N) ↔
      (B γ γ)⁻¹ • γ ∈ convexHull ℚ (S : Set N) := by
    rw [vadd_mem]
    constructor
    · rintro ⟨y, hy, ha⟩
      rw [neg_smul] at ha
      have hy' : y = (B γ γ)⁻¹ • γ := by
        have h1 : (B γ γ)⁻¹ • γ + (-((B γ γ)⁻¹ • γ) + y) = (B γ γ)⁻¹ • γ + 0 := by rw [ha]
        abel_nf at h1
        exact h1
      rw [← hy']
      exact hy
    · intro hc
      refine ⟨(B γ γ)⁻¹ • γ, hc, ?_⟩
      rw [neg_smul]
      exact neg_add_cancel _
  constructor
  · intro h
    rw [convexHull_vadd] at h
    rw [htrans] at h
    rw [Finset.mem_convexHull'] at h
    obtain ⟨w, hw0, _hw1, hw2⟩ := h
    refine ⟨fun x => B γ γ * w x, fun x hx => mul_nonneg (le_of_lt hBB) (hw0 x hx), ?_⟩
    show ∑ x ∈ S, (B γ γ * w x) • x = γ
    have hsm : ∑ x ∈ S, (B γ γ * w x) • x = (B γ γ : ℚ) • ∑ x ∈ S, w x • x := by
      rw [Finset.sum_congr rfl (fun x _ => (smul_smul (B γ γ) (w x) x).symm), ← Finset.smul_sum]
    rw [hsm, hw2, smul_smul, mul_inv_cancel₀ hBB', one_smul]
  · rintro ⟨c, hc0, hcsum⟩
    have hsumc : ∑ x ∈ S, c x = B γ γ := key c hcsum
    rw [convexHull_vadd, htrans]
    rw [Finset.mem_convexHull']
    refine ⟨fun x => (B γ γ)⁻¹ * c x, fun x hx =>
      mul_nonneg (inv_nonneg.mpr (le_of_lt hBB)) (hc0 x hx), ?_, ?_⟩
    · show ∑ x ∈ S, (B γ γ)⁻¹ * c x = 1
      simp only [← smul_eq_mul, ← Finset.smul_sum]
      rw [hsumc, smul_eq_mul, inv_mul_cancel₀ hBB']
    · show ∑ x ∈ S, ((B γ γ)⁻¹ * c x) • x = (B γ γ)⁻¹ • γ
      have hsm : (fun x => ((B γ γ)⁻¹ * c x) • x) = fun x => (B γ γ)⁻¹ • (c x • x) := by
        funext x
        rw [smul_smul]
      rw [hsm, ← Finset.smul_sum, hcsum]

end HN2311

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_18050.main := by
  intro N _ _ _ B _hsym hpos S hne γ hγ
  exact HN2311.main_body B _hsym hpos S hne γ hγ
