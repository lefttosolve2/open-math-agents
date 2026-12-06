import OMAStatements.S_mo_324647
import Mathlib

namespace Aux324647
open OMA.S_mo_324647

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma pyth (t : Finset ℂ) (v : ℂ → H) (h : ∀ μ ν, μ ≠ ν → inner ℂ (v μ) (v ν) = 0) :
    inner ℂ (∑ μ ∈ t, v μ) (∑ μ ∈ t, v μ) = ∑ μ ∈ t, inner ℂ (v μ) (v μ) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [inner_sum]
  exact Finset.sum_eq_single μ (fun ν _ hne => h μ ν hne.symm) (fun hn => absurd hμ hn)

lemma ec_mem (K : H →L[ℂ] H) (μ : ℂ) (x : H) :
    eigenComponent K μ x ∈ Module.End.eigenspace K.toLinearMap μ :=
  Submodule.starProjection_apply_mem _ _

lemma ec_inner (K : H →L[ℂ] H) (μ : ℂ) (x w : H)
    (hw : w ∈ Module.End.eigenspace K.toLinearMap μ) :
    inner ℂ w (eigenComponent K μ x) = inner ℂ w x := by
  have h1 := Submodule.starProjection_inner_eq_zero
    (K := Module.End.eigenspace K.toLinearMap μ) x w hw
  have h2 : inner ℂ w (x - eigenComponent K μ x) = 0 := by
    rw [← inner_conj_symm]
    unfold eigenComponent
    rw [h1]
    simp
  rw [inner_sub_right] at h2
  exact (sub_eq_zero.mp h2).symm

lemma ec_K (K : H →L[ℂ] H) (hK : K.IsSymmetric) (μ : ℂ) (u y : H)
    (hu : u ∈ Module.End.eigenspace K.toLinearMap μ) :
    inner ℂ u (K y) = μ * inner ℂ u y := by
  have hKu : K u = μ • u := Module.End.mem_eigenspace_iff.mp hu
  by_cases h0 : u = 0
  · simp [h0]
  have hev : Module.End.HasEigenvalue K.toLinearMap μ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨hu, h0⟩
  have hc := hK.conj_eigenvalue_eq_self hev
  have h3 : inner ℂ u (K y) = inner ℂ (K u) y := (hK u y).symm
  rw [h3, hKu, inner_smul_left, hc]

lemma ec_orth (K : H →L[ℂ] H) (hK : K.IsSymmetric) (μ ν : ℂ) (hne : μ ≠ ν) (u w : H)
    (hu : u ∈ Module.End.eigenspace K.toLinearMap μ)
    (hw : w ∈ Module.End.eigenspace K.toLinearMap ν) : inner ℂ u w = 0 :=
  hK.orthogonalFamily_eigenspaces hne ⟨u, hu⟩ ⟨w, hw⟩

lemma bessel (K : H →L[ℂ] H) (hK : K.IsSymmetric) (x : H) (z : ℂ) (t : Finset ℂ) :
    ∑ μ ∈ t, ‖μ - z‖ ^ 2 * ‖eigenComponent K μ x‖ ^ 2 ≤ ‖K x - z • x‖ ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y, y = K x - z • x := ⟨_, rfl⟩
  rw [← hy]
  obtain ⟨v, hv⟩ : ∃ v : ℂ → H, v = fun μ => (μ - z) • eigenComponent K μ x := ⟨_, rfl⟩
  have hvmem : ∀ μ, v μ ∈ Module.End.eigenspace K.toLinearMap μ := fun μ => by
    rw [hv]; exact Submodule.smul_mem _ _ (ec_mem K μ x)
  have horth : ∀ μ ν, μ ≠ ν → inner ℂ (v μ) (v ν) = 0 := fun μ ν h =>
    ec_orth K hK μ ν h _ _ (hvmem μ) (hvmem ν)
  obtain ⟨w, hwd⟩ : ∃ w, w = ∑ μ ∈ t, v μ := ⟨_, rfl⟩
  have h1 : inner ℂ w w = ∑ μ ∈ t, inner ℂ (v μ) (v μ) := by rw [hwd]; exact pyth t v horth
  have h2 : inner ℂ w y = ∑ μ ∈ t, inner ℂ (v μ) (v μ) := by
    rw [hwd, sum_inner]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hy, inner_sub_right, ec_K K hK μ _ x (hvmem μ), inner_smul_right, ← sub_mul,
      ← ec_inner K μ x _ (hvmem μ), ← inner_smul_right]
    rw [hv]
  have hS : ‖w‖ ^ 2 = ∑ μ ∈ t, ‖μ - z‖ ^ 2 * ‖eigenComponent K μ x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) w, h1, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [inner_self_eq_norm_sq, hv]
    simp only [norm_smul, mul_pow]
  have hre : ‖w‖ ^ 2 ≤ ‖w‖ * ‖y‖ := by
    calc ‖w‖ ^ 2 = RCLike.re (inner ℂ w y) := by rw [h2, ← h1, inner_self_eq_norm_sq]
      _ ≤ ‖inner ℂ w y‖ := RCLike.re_le_norm _
      _ ≤ _ := norm_inner_le_norm w y
  have hwy : ‖w‖ ≤ ‖y‖ := by
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg w, norm_nonneg y]
  rw [← hS]
  exact pow_le_pow_left₀ (norm_nonneg _) hwy 2

lemma fin1 (K : H →L[ℂ] H) (hK : K.IsSymmetric) (x : H) (z : ℂ) (ε δ : ℝ) (hδ : 0 < δ)
    (hε : ‖K x - z • x‖ ≤ ε) (s : Finset ℂ) :
    ∑ μ ∈ s, (if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) ≤ (ε / δ) ^ 2 := by
  have hb := bessel K hK x z (s.filter fun μ => δ ≤ ‖μ - z‖)
  rw [← Finset.sum_filter]
  have h1 : δ ^ 2 * ∑ μ ∈ s.filter (fun μ => δ ≤ ‖μ - z‖), ‖eigenComponent K μ x‖ ^ 2
      ≤ ε ^ 2 := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun μ hμ => ?_)
      (hb.trans (pow_le_pow_left₀ (norm_nonneg _) hε 2))
    have h2 := (Finset.mem_filter.mp hμ).2
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le h2 2) (sq_nonneg _)
  rw [div_pow, le_div_iff₀ (by positivity)]
  linarith

lemma ec_perp (K : H →L[ℂ] H) (hK : K.IsSymmetric) (x : H) (i : ℂ) (u : H)
    (hui : u ∈ Module.End.eigenspace K.toLinearMap i) (t : Finset ℂ) (hi : i ∈ t) :
    inner ℂ u (x - ∑ μ ∈ t, eigenComponent K μ x) = 0 := by
  rw [inner_sub_right, inner_sum, Finset.sum_eq_single i, ec_inner K i x u hui, sub_self]
  · intro ν _ hne
    exact ec_orth K hK i ν hne.symm _ _ hui (ec_mem K ν x)
  · intro hn
    exact absurd hi hn

lemma part2 (K : H →L[ℂ] H) (hc : IsCompactOperator K) (hK : K.IsSymmetric) (x : H) (z : ℂ)
    (ε : ℝ) (hx : ‖x‖ = 1) (hε : ‖K x - z • x‖ ≤ ε) (δ : ℝ) (hδ : ε < δ) :
    ∃ (μ : ℂ) (v : H), ‖μ - z‖ < δ ∧ K v = μ • v ∧ inner ℂ v x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have hδ0 : 0 < δ := lt_of_le_of_lt hε0 hδ
  have hvan : ∀ μ, ‖μ - z‖ < δ → eigenComponent K μ x = 0 := by
    intro μ hμ
    have h1 := hcon μ (eigenComponent K μ x) hμ
      (Module.End.mem_eigenspace_iff.mp (ec_mem K μ x))
    rw [← ec_inner K μ x _ (ec_mem K μ x)] at h1
    exact inner_self_eq_zero.mp h1
  have hw : ∀ t : Finset ℂ, ‖∑ μ ∈ t, eigenComponent K μ x‖ ≤ ε / δ := by
    intro t
    have h1 := pyth t (fun μ => eigenComponent K μ x)
      (fun μ ν h => ec_orth K hK μ ν h _ _ (ec_mem K μ x) (ec_mem K ν x))
    have h2 := fin1 K hK x z ε δ hδ0 hε t
    have h3 : ‖∑ μ ∈ t, eigenComponent K μ x‖ ^ 2
        = ∑ μ ∈ t, (if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h1, map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      split_ifs with h
      · rw [inner_self_eq_norm_sq]
      · rw [hvan μ (not_le.mp h)]
        simp
    rw [← h3] at h2
    exact (abs_le_of_sq_le_sq' h2 (div_nonneg hε0 hδ0.le)).2
  have htop : (⨆ μ, Module.End.eigenspace (K : H →ₗ[ℂ] H) μ).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hK)
  have hxcl : x ∈ closure ((⨆ μ, Module.End.eigenspace (K : H →ₗ[ℂ] H) μ : Submodule ℂ H) : Set H) := by
    have h1 : x ∈ (⨆ μ, Module.End.eigenspace (K : H →ₗ[ℂ] H) μ).topologicalClosure := by
      rw [htop]; trivial
    exact h1
  obtain ⟨u, hu, hxu⟩ := Metric.mem_closure_iff.mp hxcl (1 - ε / δ)
    (sub_pos.mpr ((div_lt_one hδ0).mpr hδ))
  have hC : ∃ s : Finset ℂ, ∀ t, s ⊆ t →
      inner ℂ u (x - ∑ μ ∈ t, eigenComponent K μ x) = 0 := by
    refine Submodule.iSup_induction _ (motive := fun u => ∃ s : Finset ℂ, ∀ t, s ⊆ t →
      inner ℂ u (x - ∑ μ ∈ t, eigenComponent K μ x) = 0) hu ?_ ?_ ?_
    · intro i u hui
      exact ⟨{i}, fun t ht => ec_perp K hK x i u hui t (ht (Finset.mem_singleton_self i))⟩
    · exact ⟨∅, fun t _ => by simp⟩
    · rintro a b ⟨s1, h1⟩ ⟨s2, h2⟩
      refine ⟨s1 ∪ s2, fun t ht => ?_⟩
      rw [inner_add_left, h1 t (Finset.union_subset_left ht),
        h2 t (Finset.union_subset_right ht), add_zero]
  obtain ⟨s, hs⟩ := hC
  obtain ⟨w, hwd⟩ : ∃ w, w = ∑ μ ∈ s, eigenComponent K μ x := ⟨_, rfl⟩
  have h1 : inner ℂ u (x - w) = 0 := by rw [hwd]; exact hs s (Finset.Subset.refl _)
  have h2 : inner ℂ w (x - w) = 0 := by
    rw [hwd, sum_inner]
    exact Finset.sum_eq_zero fun μ hμ => ec_perp K hK x μ _ (ec_mem K μ x) s hμ
  have h3 : inner ℂ (x - w) (x - w) = inner ℂ (x - u) (x - w) := by
    have e : inner ℂ (x - w) (x - w) - inner ℂ (x - u) (x - w)
        = inner ℂ u (x - w) - inner ℂ w (x - w) := by
      rw [← inner_sub_left, ← inner_sub_left]
      congr 1
      abel
    rw [h1, h2, sub_zero] at e
    exact sub_eq_zero.mp e
  have h4 : ‖x - w‖ ^ 2 ≤ ‖x - u‖ * ‖x - w‖ := by
    calc ‖x - w‖ ^ 2 = RCLike.re (inner ℂ (x - u) (x - w)) := by
          rw [← h3, inner_self_eq_norm_sq]
      _ ≤ ‖inner ℂ (x - u) (x - w)‖ := RCLike.re_le_norm _
      _ ≤ _ := norm_inner_le_norm _ _
  have h5 : ‖x - w‖ ≤ ‖x - u‖ := by
    by_contra hc'
    push Not at hc'
    nlinarith [norm_nonneg (x - w), norm_nonneg (x - u)]
  have h7 : ‖x‖ ≤ ‖x - w‖ + ‖w‖ := by simpa using norm_add_le (x - w) w
  have h8 := hw s
  rw [← hwd] at h8
  rw [dist_eq_norm] at hxu
  linarith

end Aux324647

theorem OMA.solution : type_of% @OMA.S_mo_324647.main := by
  intro H _ _ _ K hc hK x z ε hx hε
  refine ⟨fun δ hδ => ?_, fun δ hδ => Aux324647.part2 K hc hK x z ε hx hε δ hδ⟩
  exact tsum_le_of_sum_le' (by positivity) (Aux324647.fin1 K hK x z ε δ hδ hε)
