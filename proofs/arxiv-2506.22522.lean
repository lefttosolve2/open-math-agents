import OMAStatements.S_arxiv_2506_22522
import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2506_22522

private lemma norm_sum_nonneg_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (z : ℕ → E) :
    ∀ (n : ℕ) (A : Finset ℕ), A.card ≤ n →
    ∀ (a : ℕ → ℝ), (∀ m ∈ A, 0 ≤ a m ∧ a m ≤ 1) →
    ∀ (δ : ℝ), 0 ≤ δ → (∀ B ⊆ A, ‖∑ m ∈ B, z m‖ ≤ δ) →
    ‖∑ m ∈ A, (a m : 𝕜) • z m‖ ≤ δ
  | 0, A, hcard, a, _, δ, hδ, _ => by
    have hA : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hA
    simpa using hδ
  | n + 1, A, hcard, a, ha, δ, hδ, hz => by
    by_cases hA : A.Nonempty
    · obtain ⟨m₀, hm₀, hmin⟩ := A.exists_min_image a hA
      have h0 : 0 ≤ a m₀ := (ha m₀ hm₀).1
      have h1 : a m₀ ≤ 1 := (ha m₀ hm₀).2
      by_cases hc1 : a m₀ = 1
      · have ha1 : ∀ m ∈ A, a m = 1 := fun m hm =>
          le_antisymm (ha m hm).2 (hc1 ▸ hmin m hm)
        have hsum : ∑ m ∈ A, (a m : 𝕜) • z m = ∑ m ∈ A, z m := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [ha1 m hm, RCLike.ofReal_one, one_smul]
        rw [hsum]
        exact hz A Finset.Subset.rfl
      · have hlt : a m₀ < 1 := lt_of_le_of_ne h1 hc1
        have hpos : 0 < 1 - a m₀ := sub_pos.mpr hlt
        let a' : ℕ → ℝ := fun m => (a m - a m₀) / (1 - a m₀)
        have ha' : ∀ m ∈ A.erase m₀, 0 ≤ a' m ∧ a' m ≤ 1 := by
          intro m hm
          have hmA : m ∈ A := Finset.mem_of_mem_erase hm
          constructor
          · exact div_nonneg (sub_nonneg.mpr (hmin m hmA)) hpos.le
          · exact (div_le_one hpos).mpr (sub_le_sub_right (ha m hmA).2 (a m₀))
        have hcard' : (A.erase m₀).card ≤ n := by
          have := Finset.card_erase_lt_of_mem hm₀
          omega
        have hz' : ∀ B ⊆ A.erase m₀, ‖∑ m ∈ B, z m‖ ≤ δ := fun B hB =>
          hz B (hB.trans (Finset.erase_subset m₀ A))
        have hIH := norm_sum_nonneg_le (𝕜 := 𝕜) z n (A.erase m₀) hcard' a' ha' δ hδ hz'
        have hsplit : ∑ m ∈ A, (a m : 𝕜) • z m =
            ((a m₀ : ℝ) : 𝕜) • (∑ m ∈ A, z m) +
              ((1 - a m₀ : ℝ) : 𝕜) • (∑ m ∈ A.erase m₀, (a' m : 𝕜) • z m) := by
          rw [Finset.smul_sum, Finset.smul_sum]
          have hzero : ((1 - a m₀ : ℝ) : 𝕜) • ((a' m₀ : 𝕜) • z m₀) = 0 := by
            simp [a']
          have hadd : ∑ m ∈ A.erase m₀, ((1 - a m₀ : ℝ) : 𝕜) • ((a' m : 𝕜) • z m) =
              ∑ m ∈ A, ((1 - a m₀ : ℝ) : 𝕜) • ((a' m : 𝕜) • z m) := by
            rw [← Finset.add_sum_erase A _ hm₀, hzero, zero_add]
          rw [hadd, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← smul_assoc, smul_eq_mul, ← add_smul]
          congr 1
          norm_cast
          simp [a', mul_div_cancel₀ _ hpos.ne']
        rw [hsplit]
        calc
          ‖((a m₀ : ℝ) : 𝕜) • (∑ m ∈ A, z m) +
              ((1 - a m₀ : ℝ) : 𝕜) • (∑ m ∈ A.erase m₀, (a' m : 𝕜) • z m)‖
            ≤ ‖((a m₀ : ℝ) : 𝕜) • (∑ m ∈ A, z m)‖ +
                ‖((1 - a m₀ : ℝ) : 𝕜) • (∑ m ∈ A.erase m₀, (a' m : 𝕜) • z m)‖ := norm_add_le _ _
          _ = |a m₀| * ‖∑ m ∈ A, z m‖ + |1 - a m₀| * ‖∑ m ∈ A.erase m₀, (a' m : 𝕜) • z m‖ := by
              rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal]
          _ = a m₀ * ‖∑ m ∈ A, z m‖ + (1 - a m₀) * ‖∑ m ∈ A.erase m₀, (a' m : 𝕜) • z m‖ := by
              rw [abs_of_nonneg h0, abs_of_nonneg hpos.le]
          _ ≤ a m₀ * δ + (1 - a m₀) * δ := by
              gcongr
              exact hz A Finset.Subset.rfl
          _ = δ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
      simpa using hδ

private lemma norm_sum_real_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (z : ℕ → E) (A : Finset ℕ) (b : ℕ → ℝ)
    (hb : ∀ m ∈ A, |b m| ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (hz : ∀ B ⊆ A, ‖∑ m ∈ B, z m‖ ≤ δ) :
    ‖∑ m ∈ A, (b m : 𝕜) • z m‖ ≤ 2 * δ := by
  let Apos := A.filter (fun m => 0 ≤ b m)
  let Aneg := A.filter (fun m => ¬ 0 ≤ b m)
  have hsplit : ∑ m ∈ A, (b m : 𝕜) • z m =
      (∑ m ∈ Apos, (b m : 𝕜) • z m) - (∑ m ∈ Aneg, ((-b m : ℝ) : 𝕜) • z m) := by
    have h1 := Finset.sum_filter_add_sum_filter_not A (fun m => 0 ≤ b m) (fun m => (b m : 𝕜) • z m)
    rw [← h1, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [RCLike.ofReal_neg, neg_smul]
  have hpos : ‖∑ m ∈ Apos, (b m : 𝕜) • z m‖ ≤ δ := by
    refine norm_sum_nonneg_le z Apos.card Apos le_rfl b ?_ δ hδ ?_
    · intro m hm
      rw [Finset.mem_filter] at hm
      exact ⟨hm.2, (abs_le.mp (hb m hm.1)).2⟩
    · exact fun B hB => hz B (hB.trans (Finset.filter_subset _ _))
  have hneg : ‖∑ m ∈ Aneg, ((-b m : ℝ) : 𝕜) • z m‖ ≤ δ := by
    refine norm_sum_nonneg_le z Aneg.card Aneg le_rfl (fun m => -b m) ?_ δ hδ ?_
    · intro m hm
      rw [Finset.mem_filter] at hm
      have hlt : b m < 0 := not_le.mp hm.2
      exact ⟨by linarith, by linarith [(abs_le.mp (hb m hm.1)).1]⟩
    · exact fun B hB => hz B (hB.trans (Finset.filter_subset _ _))
  rw [hsplit]
  calc
    ‖(∑ m ∈ Apos, (b m : 𝕜) • z m) - (∑ m ∈ Aneg, ((-b m : ℝ) : 𝕜) • z m)‖
      ≤ ‖∑ m ∈ Apos, (b m : 𝕜) • z m‖ + ‖∑ m ∈ Aneg, ((-b m : ℝ) : 𝕜) • z m‖ := norm_sub_le _ _
    _ ≤ δ + δ := add_le_add hpos hneg
    _ = 2 * δ := by ring

end OMA.S_arxiv_2506_22522

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_22522.main := by
  intro 𝕜 E _ _ _ _ z
  constructor
  · intro hz ε hε
    have hvan := summable_iff_vanishing_norm.mp hz (ε / 5) (by positivity)
    obtain ⟨s, hs⟩ := hvan
    refine ⟨s.sup id + 1, fun A hA c hc => ?_⟩
    have hB : ∀ B ⊆ A, ‖∑ m ∈ B, z m‖ ≤ ε / 5 := by
      intro B hB
      have hdisj : Disjoint B s := by
        rw [Finset.disjoint_left]
        intro m hmB hms
        have hmA : m ∈ A := hB hmB
        have hM : s.sup id + 1 ≤ m := hA m hmA
        have hle : m ≤ s.sup id := Finset.le_sup (f := id) hms
        omega
      exact (hs B hdisj).le
    have hsplit : ∑ m ∈ A, c m • z m =
        (∑ m ∈ A, (RCLike.re (c m) : 𝕜) • z m) +
          (RCLike.I : 𝕜) • (∑ m ∈ A, (RCLike.im (c m) : 𝕜) • z m) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← smul_assoc, smul_eq_mul, ← add_smul, mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]
    have hre : ‖∑ m ∈ A, (RCLike.re (c m) : 𝕜) • z m‖ ≤ 2 * (ε / 5) :=
      OMA.S_arxiv_2506_22522.norm_sum_real_le z A (fun m => RCLike.re (c m))
        (fun m hm => (RCLike.abs_re_le_norm (c m)).trans (hc m hm))
        (ε / 5) (by positivity) hB
    have him : ‖∑ m ∈ A, (RCLike.im (c m) : 𝕜) • z m‖ ≤ 2 * (ε / 5) :=
      OMA.S_arxiv_2506_22522.norm_sum_real_le z A (fun m => RCLike.im (c m))
        (fun m hm => (RCLike.abs_im_le_norm (c m)).trans (hc m hm))
        (ε / 5) (by positivity) hB
    have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
      by_cases h0 : (RCLike.I : 𝕜) = 0
      · simp [h0]
      · simp [RCLike.norm_I_of_ne_zero h0]
    rw [hsplit]
    calc
      ‖(∑ m ∈ A, (RCLike.re (c m) : 𝕜) • z m) +
          (RCLike.I : 𝕜) • (∑ m ∈ A, (RCLike.im (c m) : 𝕜) • z m)‖
        ≤ ‖∑ m ∈ A, (RCLike.re (c m) : 𝕜) • z m‖ +
            ‖(RCLike.I : 𝕜) • (∑ m ∈ A, (RCLike.im (c m) : 𝕜) • z m)‖ := norm_add_le _ _
      _ = ‖∑ m ∈ A, (RCLike.re (c m) : 𝕜) • z m‖ +
            ‖(RCLike.I : 𝕜)‖ * ‖∑ m ∈ A, (RCLike.im (c m) : 𝕜) • z m‖ := by
            rw [norm_smul]
      _ ≤ 2 * (ε / 5) + 1 * (2 * (ε / 5)) := by gcongr
      _ < ε := by linarith
  · intro h
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨M, hM⟩ := h ε hε
    refine ⟨Finset.range M, fun t ht => ?_⟩
    have htM : ∀ m ∈ t, M ≤ m := by
      intro m hm
      by_contra hlt
      push_neg at hlt
      exact Finset.disjoint_left.mp ht hm (Finset.mem_range.mpr hlt)
    have h1 := hM t htM (fun _ => (1 : 𝕜)) (fun _ _ => by simp)
    simpa using h1
