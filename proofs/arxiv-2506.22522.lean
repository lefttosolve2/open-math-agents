import OMAStatements.S_arxiv_2506_22522
import Mathlib

/-!
Both directions go through the Cauchy criterion `summable_iff_vanishing_norm`. For the hard
direction, a norming functional (Hahn-Banach) reduces the weighted sum to real parts of scalar
sums; splitting by sign bounds the sum of absolute values of real parts (for the functional and
for its rotation by `I`) by twice the bound on unweighted tail sums.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_22522.main := by
  intro 𝕜 E _ _ _ _ z
  rw [summable_iff_vanishing_norm]
  constructor
  · intro H ε hε
    obtain ⟨s, hs⟩ := H (ε / 4) (by positivity)
    refine ⟨s.sup id + 1, fun A hAM c hc => ?_⟩
    have hB : ∀ ψ : StrongDual 𝕜 E, ‖ψ‖ ≤ 1 → ∀ B ⊆ A,
        |∑ m ∈ B, RCLike.re (ψ (z m))| < ε / 4 := by
      intro ψ hψ B hBA
      have hdisj : Disjoint B s := by
        rw [Finset.disjoint_left]
        intro m hmB hms
        have h1 : m ≤ s.sup id := Finset.le_sup (f := id) hms
        have h2 := hAM m (hBA hmB)
        omega
      have e : ∑ m ∈ B, RCLike.re (ψ (z m)) = RCLike.re (ψ (∑ m ∈ B, z m)) := by
        simp only [map_sum]
      rw [e]
      calc |RCLike.re (ψ (∑ m ∈ B, z m))| ≤ ‖ψ (∑ m ∈ B, z m)‖ := RCLike.abs_re_le_norm _
        _ ≤ ‖ψ‖ * ‖∑ m ∈ B, z m‖ := ψ.le_opNorm _
        _ ≤ ‖∑ m ∈ B, z m‖ := mul_le_of_le_one_left (norm_nonneg _) hψ
        _ < ε / 4 := hs B hdisj
    have split : ∀ r : ℕ → ℝ, (∀ B ⊆ A, |∑ m ∈ B, r m| < ε / 4) →
        ∑ m ∈ A, |r m| < ε / 2 := by
      intro r hr
      have hs2 : ∑ m ∈ A.filter (fun m => 0 ≤ r m), |r m| +
          ∑ m ∈ A.filter (fun m => ¬ 0 ≤ r m), |r m| = ∑ m ∈ A, |r m| :=
        Finset.sum_filter_add_sum_filter_not _ _ _
      have e1 : ∑ m ∈ A.filter (fun m => 0 ≤ r m), |r m| =
          ∑ m ∈ A.filter (fun m => 0 ≤ r m), r m :=
        Finset.sum_congr rfl (fun m hm => abs_of_nonneg (Finset.mem_filter.mp hm).2)
      have e2 : ∑ m ∈ A.filter (fun m => ¬ 0 ≤ r m), |r m| =
          ∑ m ∈ A.filter (fun m => ¬ 0 ≤ r m), -r m :=
        Finset.sum_congr rfl (fun m hm => abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hm).2))
      rw [Finset.sum_neg_distrib] at e2
      have b1 := hr _ (Finset.filter_subset (fun m => 0 ≤ r m) A)
      have b2 := hr _ (Finset.filter_subset (fun m => ¬ 0 ≤ r m) A)
      linarith [(abs_lt.mp b1).2, (abs_lt.mp b2).1]
    by_cases hy : ‖∑ m ∈ A, c m • z m‖ = 0
    · rw [hy]; exact hε
    obtain ⟨φ, hφ1, hφy⟩ := exists_dual_vector 𝕜 (∑ m ∈ A, c m • z m) hy
    have hφ : ‖φ‖ ≤ 1 := hφ1.le
    have hIφ : ‖(RCLike.I : 𝕜) • φ‖ ≤ 1 := by
      refine (norm_smul_le (RCLike.I : 𝕜) φ).trans ?_
      rw [hφ1, mul_one, RCLike.norm_I]
      split_ifs <;> norm_num
    have hre : ∑ m ∈ A, |RCLike.re (φ (z m))| < ε / 2 := split _ (hB φ hφ)
    have him : ∑ m ∈ A, |RCLike.re (((RCLike.I : 𝕜) • φ) (z m))| < ε / 2 :=
      split _ (hB _ hIφ)
    have hval : ‖∑ m ∈ A, c m • z m‖ = ∑ m ∈ A, RCLike.re (c m * φ (z m)) := by
      have h0 := congrArg RCLike.re hφy
      rw [RCLike.ofReal_re] at h0
      rw [← h0]
      simp only [map_sum, map_smul, smul_eq_mul]
    have hterm : ∀ m ∈ A, RCLike.re (c m * φ (z m)) ≤
        |RCLike.re (φ (z m))| + |RCLike.re (((RCLike.I : 𝕜) • φ) (z m))| := by
      intro m hm
      rw [_root_.smul_apply, smul_eq_mul, RCLike.I_mul_re, abs_neg, RCLike.mul_re]
      have hc1 : |RCLike.re (c m)| ≤ 1 := (RCLike.abs_re_le_norm _).trans (hc m hm)
      have hc2 : |RCLike.im (c m)| ≤ 1 := (RCLike.abs_im_le_norm _).trans (hc m hm)
      have t1 : RCLike.re (c m) * RCLike.re (φ (z m)) ≤ |RCLike.re (φ (z m))| :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hc1)
      have t2 : -(RCLike.im (c m) * RCLike.im (φ (z m))) ≤ |RCLike.im (φ (z m))| :=
        (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hc2)
      linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib] at hsum
    rw [hval]
    linarith
  · intro H ε hε
    obtain ⟨M, hM⟩ := H ε hε
    refine ⟨Finset.range M, fun t ht => ?_⟩
    have key := hM t (fun m hm => by
        have h1 := Finset.disjoint_left.mp ht hm
        rw [Finset.mem_range] at h1
        omega) (fun _ => (1 : 𝕜)) (fun m _ => by simp)
    simpa using key
