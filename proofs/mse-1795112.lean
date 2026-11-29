import OMAStatements.S_mse_1795112

open Filter
open scoped BigOperators Topology

namespace OMA.S_mse_1795112

private lemma summable_abs_contribution
    {f : ℝ → ℝ} {l r B : ℝ}
    (hf : ∀ x ∈ Set.Icc l r, |f x| ≤ B)
    {a t : ℕ → ℝ} (hp : countablePartition l r a t) :
    Summable (fun i => |contribution f a t i|) := by
  rcases hp with ⟨ha0, hmono, htend, ht⟩
  have hale : ∀ i, a i ≤ r := fun i => hmono.ge_of_tendsto htend i
  have hge : ∀ i, l ≤ a i := fun i => ha0 ▸ hmono (Nat.zero_le i)
  have hdiff_nonneg : ∀ i, 0 ≤ a (i + 1) - a i := fun i =>
    sub_nonneg.mpr (hmono (Nat.le_succ i))
  have hdiff_hasSum : HasSum (fun i => a (i + 1) - a i) (r - l) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hdiff_nonneg]
    have hsum : ∀ n, ∑ i ∈ Finset.range n, (a (i + 1) - a i) = a n - l := by
      intro n
      rw [Finset.sum_range_sub a n, ha0]
    simp_rw [hsum]
    exact htend.sub tendsto_const_nhds
  have hB_summable : Summable (fun i => B * (a (i + 1) - a i)) :=
    hdiff_hasSum.summable.mul_left B
  refine Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => ?_) hB_summable
  have hti : t i ∈ Set.Icc l r :=
    ⟨(hge i).trans (ht i).1, (ht i).2.trans (hale (i + 1))⟩
  calc
    |contribution f a t i|
        = |f (t i)| * |a (i + 1) - a i| := abs_mul _ _
    _ = |f (t i)| * (a (i + 1) - a i) := by rw [abs_of_nonneg (hdiff_nonneg i)]
    _ ≤ B * (a (i + 1) - a i) :=
        mul_le_mul_of_nonneg_right (hf (t i) hti) (hdiff_nonneg i)

private lemma finite_to_countable
    {f : ℝ → ℝ} {l r I B : ℝ}
    (hf : ∀ x ∈ Set.Icc l r, |f x| ≤ B)
    (hfin : finiteCriterion f l r I) :
    countableCriterion f l r I := by
  intro ε hε
  rcases hfin ε hε with ⟨δ, hδ, hfinδ⟩
  refine ⟨δ, hδ, fun a t hp hmesh => ?_⟩
  have hs_abs : Summable (fun i => |contribution f a t i|) :=
    summable_abs_contribution hf hp
  have hs : Summable (fun i => contribution f a t i) := hs_abs.of_abs
  rcases hp with ⟨ha0, hmono, htend, ht⟩
  have hale : ∀ i, a i ≤ r := fun i => hmono.ge_of_tendsto htend i
  have hbound : ∀ᶠ n in atTop,
      |(∑ i ∈ Finset.range n, contribution f a t i) + f r * (r - a n) - I| ≤ ε := by
    have hlt : ∀ᶠ n in atTop, r - δ < a n :=
      htend.eventually (Ioi_mem_nhds (sub_lt_self r hδ))
    filter_upwards [hlt] with n hn
    let a' : ℕ → ℝ := fun i => if i ≤ n then a i else r
    let t' : ℕ → ℝ := fun i => if i < n then t i else r
    have ha'0 : a' 0 = l := by simp [a', ha0]
    have ha'N : a' (n + 1) = r := by simp [a']
    have hpart : ∀ i < n + 1, t' i ∈ Set.Icc (a' i) (a' (i + 1)) ∧ a' (i + 1) - a' i < δ := by
      intro i hi
      by_cases hin : i < n
      · have hi1 : i + 1 ≤ n := hin
        have hi0 : i ≤ n := le_of_lt hin
        simpa [a', t', hin, hi0, hi1] using ⟨ht i, hmesh i⟩
      · have hifeq : i = n := by omega
        subst i
        have hnot : ¬ (n + 1 ≤ n) := by omega
        simp only [a', t', le_refl, ↓reduceIte, lt_self_iff_false, hnot]
        refine ⟨⟨hale n, le_rfl⟩, ?_⟩
        linarith
    have hsum_eq :
        ∑ i ∈ Finset.range (n + 1), contribution f a' t' i =
          (∑ i ∈ Finset.range n, contribution f a t i) + f r * (r - a n) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hin : i < n := Finset.mem_range.mp hi
        have hi1 : i + 1 ≤ n := hin
        have hi0 : i ≤ n := le_of_lt hin
        simp [contribution, a', t', hin, hi0, hi1]
      · have hnot : ¬ (n + 1 ≤ n) := by omega
        simp [contribution, a', t', hnot]
    have hfin_app := hfinδ (n + 1) a' t' ha'0 ha'N hpart
    rwa [hsum_eq] at hfin_app
  have htend_sum :
      Tendsto (fun n => |(∑ i ∈ Finset.range n, contribution f a t i) + f r * (r - a n) - I|)
        atTop (𝓝 |(∑' i, contribution f a t i) - I|) := by
    have h1 : Tendsto (fun n => ∑ i ∈ Finset.range n, contribution f a t i)
        atTop (𝓝 (∑' i, contribution f a t i)) := hs.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun n => f r * (r - a n)) atTop (𝓝 0) := by
      have hr : Tendsto (fun n => r - a n) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := r)).sub htend
      simpa using hr.const_mul (f r)
    have h3 := (h1.add h2).sub (tendsto_const_nhds (x := I))
    simpa using h3.abs
  exact le_of_tendsto htend_sum hbound

private lemma countable_to_finite
    {f : ℝ → ℝ} {l r I : ℝ}
    (hcnt : countableCriterion f l r I) :
    finiteCriterion f l r I := by
  intro ε hε
  rcases hcnt ε hε with ⟨δ, hδ, hcntδ⟩
  refine ⟨δ, hδ, fun N a t ha0 haN hpart => ?_⟩
  let a' : ℕ → ℝ := fun i => if i < N then a i else r
  let t' : ℕ → ℝ := fun i => if i < N then t i else r
  have ha'i_eq : ∀ i ≤ N, a' i = a i := by
    intro i hi
    by_cases hin : i < N
    · simp [a', hin]
    · have hifeq : i = N := by omega
      subst hifeq
      simp [a', haN]
  have hp : countablePartition l r a' t' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ha'i_eq 0 (Nat.zero_le N), ha0]
    · refine monotone_nat_of_le_succ fun i => ?_
      by_cases hin : i < N
      · rw [ha'i_eq i (le_of_lt hin), ha'i_eq (i + 1) hin]
        exact (hpart i hin).1.1.trans (hpart i hin).1.2
      · have hnot1 : ¬ (i + 1 < N) := by omega
        simp [a', hin, hnot1]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with i hi
      have hnot : ¬ (i < N) := by omega
      simp [a', hnot]
    · intro i
      by_cases hin : i < N
      · rw [ha'i_eq i (le_of_lt hin), ha'i_eq (i + 1) hin]
        simpa [t', hin] using (hpart i hin).1
      · have hnot1 : ¬ (i + 1 < N) := by omega
        simp [a', t', hin, hnot1]
  have hmesh : ∀ i, a' (i + 1) - a' i < δ := by
    intro i
    by_cases hin : i < N
    · rw [ha'i_eq i (le_of_lt hin), ha'i_eq (i + 1) hin]
      exact (hpart i hin).2
    · have hnot1 : ¬ (i + 1 < N) := by omega
      simp [a', hin, hnot1, hδ]
  have htsum : ∑' i, contribution f a' t' i = ∑ i ∈ Finset.range N, contribution f a t i := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hin : i < N := Finset.mem_range.mp hi
      rw [contribution, contribution, ha'i_eq i (le_of_lt hin), ha'i_eq (i + 1) hin]
      simp [t', hin]
    · intro i hi
      have hnot : ¬ (i < N) := by simpa [Finset.mem_range] using hi
      have hnot1 : ¬ (i + 1 < N) := by omega
      simp [contribution, a', hnot, hnot1]
  have hcnt_app := hcntδ a' t' hp hmesh
  rwa [htsum] at hcnt_app

end OMA.S_mse_1795112

theorem OMA.solution : type_of% @OMA.S_mse_1795112.main := by
  intro f l r I B _hB hf
  exact ⟨fun a t hp => OMA.S_mse_1795112.summable_abs_contribution hf hp,
    ⟨OMA.S_mse_1795112.finite_to_countable hf, OMA.S_mse_1795112.countable_to_finite⟩⟩
