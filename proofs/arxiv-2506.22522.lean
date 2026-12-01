import OMAStatements.S_arxiv_2506_22522
import Mathlib

namespace OMA.PMultiplier

open scoped BigOperators

theorem convex_aux {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (z : ℕ → E) (K : ℝ) (t : ℕ → ℝ) (A : Finset ℕ) :
    ∀ (w : E), (∀ m ∈ A, 0 ≤ t m ∧ t m ≤ 1) →
    (∀ B ⊆ A, ‖∑ m ∈ B, z m + w‖ ≤ K) → ‖∑ m ∈ A, ((t m : ℝ) : 𝕜) • z m + w‖ ≤ K := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro w _ h
    simpa using h ∅ (Finset.empty_subset _)
  | insert a A ha ih =>
    intro w ht h
    have hta := ht a (Finset.mem_insert_self a A)
    rw [Finset.sum_insert ha]
    have key : ∀ B ⊆ A, ‖∑ m ∈ B, z m + (((t a : ℝ) : 𝕜) • z a + w)‖ ≤ K := by
      intro B hB
      have haB : a ∉ B := fun h' => ha (hB h')
      have h1 := h (insert a B) (Finset.insert_subset_insert a hB)
      have h2 := h B (hB.trans (Finset.subset_insert a A))
      rw [Finset.sum_insert haB] at h1
      have eq : ∑ m ∈ B, z m + (((t a : ℝ) : 𝕜) • z a + w)
          = ((t a : ℝ) : 𝕜) • (z a + ∑ m ∈ B, z m + w)
            + (((1 - t a : ℝ)) : 𝕜) • (∑ m ∈ B, z m + w) := by
        rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul, smul_add, smul_add,
          smul_add]
        abel
      rw [eq]
      calc ‖((t a : ℝ) : 𝕜) • (z a + ∑ m ∈ B, z m + w)
            + (((1 - t a : ℝ)) : 𝕜) • (∑ m ∈ B, z m + w)‖
          ≤ ‖((t a : ℝ) : 𝕜) • (z a + ∑ m ∈ B, z m + w)‖
            + ‖(((1 - t a : ℝ)) : 𝕜) • (∑ m ∈ B, z m + w)‖ := norm_add_le _ _
        _ = t a * ‖z a + ∑ m ∈ B, z m + w‖ + (1 - t a) * ‖∑ m ∈ B, z m + w‖ := by
          rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
            abs_of_nonneg hta.1, abs_of_nonneg (by linarith [hta.2])]
        _ ≤ t a * K + (1 - t a) * K :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hta.1)
            (mul_le_mul_of_nonneg_left h2 (by linarith [hta.2]))
        _ = K := by ring
    have := ih (((t a : ℝ) : 𝕜) • z a + w) (fun m hm => ht m (Finset.mem_insert_of_mem hm)) key
    calc ‖((t a : ℝ) : 𝕜) • z a + ∑ m ∈ A, ((t m : ℝ) : 𝕜) • z m + w‖
        = ‖∑ m ∈ A, ((t m : ℝ) : 𝕜) • z m + (((t a : ℝ) : 𝕜) • z a + w)‖ := by
          congr 1; abel
      _ ≤ K := this

theorem real_bound {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (z : ℕ → E) (K : ℝ) (A : Finset ℕ) (hA : ∀ B ⊆ A, ‖∑ m ∈ B, z m‖ ≤ K)
    (t : ℕ → ℝ) (ht : ∀ m ∈ A, |t m| ≤ 1) :
    ‖∑ m ∈ A, ((t m : ℝ) : 𝕜) • z m‖ ≤ 2 * K := by
  have hA' : ∀ B ⊆ A, ‖∑ m ∈ B, z m + 0‖ ≤ K := by simpa using hA
  have h1 := convex_aux (𝕜 := 𝕜) z K (fun m => max (t m) 0) A 0
    (fun m hm => ⟨le_max_right _ _, max_le (abs_le.1 (ht m hm)).2 zero_le_one⟩) hA'
  have h2 := convex_aux (𝕜 := 𝕜) z K (fun m => max (-t m) 0) A 0
    (fun m hm => ⟨le_max_right _ _,
      max_le (by linarith [(abs_le.1 (ht m hm)).1]) zero_le_one⟩) hA'
  simp only [add_zero] at h1 h2
  have eq : ∑ m ∈ A, ((t m : ℝ) : 𝕜) • z m
      = ∑ m ∈ A, ((max (t m) 0 : ℝ) : 𝕜) • z m
        - ∑ m ∈ A, ((max (-t m) 0 : ℝ) : 𝕜) • z m := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← sub_smul, ← RCLike.ofReal_sub, max_zero_sub_eq_self]
  rw [eq]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ K + K := add_le_add h1 h2
    _ = 2 * K := by ring

theorem complex_bound {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (z : ℕ → E) (K : ℝ) (A : Finset ℕ) (hA : ∀ B ⊆ A, ‖∑ m ∈ B, z m‖ ≤ K)
    (c : ℕ → 𝕜) (hc : ∀ m ∈ A, ‖c m‖ ≤ 1) :
    ‖∑ m ∈ A, c m • z m‖ ≤ 4 * K := by
  have h1 := real_bound (𝕜 := 𝕜) z K A hA (fun m => RCLike.re (c m))
    (fun m hm => (RCLike.abs_re_le_norm (c m)).trans (hc m hm))
  have h2 := real_bound (𝕜 := 𝕜) z K A hA (fun m => RCLike.im (c m))
    (fun m hm => (RCLike.abs_im_le_norm (c m)).trans (hc m hm))
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
    rw [RCLike.norm_I]
    split_ifs <;> norm_num
  have eq : ∑ m ∈ A, c m • z m = ∑ m ∈ A, ((RCLike.re (c m) : ℝ) : 𝕜) • z m
      + (RCLike.I : 𝕜) • ∑ m ∈ A, ((RCLike.im (c m) : ℝ) : 𝕜) • z m := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    conv_lhs => rw [← RCLike.re_add_im (c m)]
    rw [smul_smul, ← add_smul, mul_comm (RCLike.I : 𝕜)]
  rw [eq]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 2 * K + 1 * (2 * K) := by
      rw [norm_smul]
      exact add_le_add h1 (mul_le_mul hI h2 (norm_nonneg _) zero_le_one)
    _ = 4 * K := by ring

end OMA.PMultiplier

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_22522.main := by
  intro 𝕜 E _ _ _ _ z
  constructor
  · intro hz ε hε
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hz (ε / 5) (by positivity)
    refine ⟨s.sup id + 1, fun A hA c hc => ?_⟩
    have hB : ∀ B ⊆ A, ‖∑ m ∈ B, z m‖ ≤ ε / 5 := by
      intro B hBA
      refine (hs B ?_).le
      rw [Finset.disjoint_left]
      intro m hmB hms
      have h1 := hA m (hBA hmB)
      have h2 : id m ≤ s.sup id := Finset.le_sup hms
      simp only [id] at h2
      omega
    calc _ ≤ 4 * (ε / 5) := OMA.PMultiplier.complex_bound z (ε / 5) A hB c hc
      _ < ε := by linarith
  · intro h
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨M, hM⟩ := h ε hε
    refine ⟨Finset.range M, fun t ht => ?_⟩
    have := hM t (fun m hm => by
      have := Finset.disjoint_left.1 ht hm
      simpa using this) (fun _ => (1 : 𝕜)) (fun m _ => by simp)
    simpa using this
