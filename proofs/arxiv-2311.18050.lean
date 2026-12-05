import OMAStatements.S_arxiv_2311_18050
import Mathlib

/-!
γ is nonzero since B γ x = 1 on the nonempty set S, so t = B γ γ is positive. Convex hulls commute
with translation, so the condition says t⁻¹ γ is a convex combination of S. Given such weights w,
c = t w works. Conversely, applying B γ to the sum of c x x = γ gives that the c x sum to t, so
w = t⁻¹ c are convex weights with sum of w x x equal to t⁻¹ γ.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_18050.main := by
  intro N _ _ _ B _ hpos S hne γ hγ
  have hγ0 : γ ≠ 0 := by
    obtain ⟨x, hx⟩ := hne
    intro h
    have := hγ x hx
    rw [h, map_zero, LinearMap.zero_apply] at this
    exact zero_ne_one this
  have ht := hpos γ hγ0
  rw [convexHull_vadd, Set.mem_vadd_set]
  constructor
  · rintro ⟨y, hy, hyv⟩
    rw [Finset.mem_convexHull'] at hy
    obtain ⟨w, hw0, -, hwy⟩ := hy
    rw [vadd_eq_add, neg_smul] at hyv
    have hy' : y = (B γ γ)⁻¹ • γ :=
      calc y = (-((B γ γ)⁻¹ • γ) + y) + (B γ γ)⁻¹ • γ := by abel
        _ = (B γ γ)⁻¹ • γ := by rw [hyv, zero_add]
    refine ⟨fun x => B γ γ * w x, fun x hx => mul_nonneg ht.le (hw0 x hx), ?_⟩
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, hwy, hy', smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  · rintro ⟨c, hc0, hcγ⟩
    have h1 : ∑ x ∈ S, c x = B γ (∑ x ∈ S, c x • x) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun x hx => by rw [map_smul, smul_eq_mul, hγ x hx, mul_one])
    rw [hcγ] at h1
    refine ⟨(B γ γ)⁻¹ • γ, ?_, ?_⟩
    · rw [Finset.mem_convexHull']
      refine ⟨fun x => (B γ γ)⁻¹ * c x, fun x hx => mul_nonneg (inv_nonneg.2 ht.le) (hc0 x hx),
        ?_, ?_⟩
      · rw [← Finset.mul_sum, h1, inv_mul_cancel₀ ht.ne']
      · simp_rw [mul_smul]
        rw [← Finset.smul_sum, hcγ]
    · rw [vadd_eq_add, neg_smul, neg_add_cancel]
