import OMAReductions.R_Erdos1109_erdos_1109_variants_polylog_R1
import Mathlib

/-!
If A + A is squarefree then every a in A is odd (2a is squarefree), so A splits into the classes
1 and 3 modulo 4, each bounded by the hypothesis: f N ≤ 2 K (log₂ N) ^ d, and the binary
logarithm is at most log N / log 2, giving the bound with exponent C = d.
-/

open scoped Pointwise in
theorem OMA.solution : OMA.R_Erdos1109_erdos_1109_variants_polylog_R1.H1 := by
  rintro ⟨d, K, hd, hK, h⟩
  have hbound : ∀ N : ℕ, 4 ≤ N → Erdos1109.f N ≤ 2 * (K * (Nat.log 2 N) ^ d) := by
    intro N hN
    unfold Erdos1109.f
    refine csSup_le ⟨0, ∅, by simp, by simp, by simp⟩ ?_
    rintro k ⟨A, hA, hsq, rfl⟩
    have hodd : ∀ a ∈ A, a % 4 = 1 ∨ a % 4 = 3 := by
      intro a ha
      have h2 := hsq (a + a) (Finset.add_mem_add ha ha)
      by_contra hne
      have h4 : 2 * 2 ∣ a + a := by omega
      have hu : IsUnit (2 : ℕ) := h2 2 h4
      exact absurd (Nat.isUnit_iff.mp hu) (by norm_num)
    have hcls : ∀ B : Finset ℕ, B ⊆ A →
        ((∀ a ∈ B, a % 4 = 1) ∨ (∀ a ∈ B, a % 4 = 3)) → B.card ≤ K * (Nat.log 2 N) ^ d := by
      intro B hB hc
      refine h N hN B (hB.trans hA) hc ?_
      intro a ha b hb _ p hp hdvd
      have h2 := hsq (a + b) (Finset.add_mem_add (hB ha) (hB hb))
      have hu : IsUnit p := h2 p (by rw [← sq]; exact hdvd)
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp hu)
    have h1 := hcls (A.filter (fun a => a % 4 = 1)) (Finset.filter_subset _ _)
      (Or.inl (fun a ha => (Finset.mem_filter.mp ha).2))
    have h3 := hcls (A.filter (fun a => a % 4 = 3)) (Finset.filter_subset _ _)
      (Or.inr (fun a ha => (Finset.mem_filter.mp ha).2))
    have hsub : A ⊆ A.filter (fun a => a % 4 = 1) ∪ A.filter (fun a => a % 4 = 3) := by
      intro a ha
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hodd a ha with h' | h'
      · exact Or.inl ⟨ha, h'⟩
      · exact Or.inr ⟨ha, h'⟩
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  refine ⟨d, by exact_mod_cast hd, ?_⟩
  refine Asymptotics.IsBigO.of_bound (2 * K / (Real.log 2) ^ d) ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with N hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hL : ((Nat.log 2 N : ℕ) : ℝ) ≤ Real.log N / Real.log 2 := by
    have := Real.natLog_le_logb N 2
    simpa [Real.logb] using this
  have hf : (Erdos1109.f N : ℝ) ≤ 2 * (K * ((Nat.log 2 N : ℕ) : ℝ) ^ d) := by
    exact_mod_cast hbound N hN
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg hlogN d)]
  have hpow : ((Nat.log 2 N : ℕ) : ℝ) ^ d ≤ (Real.log N / Real.log 2) ^ d :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hL d
  calc (Erdos1109.f N : ℝ) ≤ 2 * (K * ((Nat.log 2 N : ℕ) : ℝ) ^ d) := hf
    _ ≤ 2 * (K * (Real.log N / Real.log 2) ^ d) := by gcongr
    _ = 2 * K / (Real.log 2) ^ d * (Real.log N) ^ d := by
      rw [div_pow]
      field_simp
