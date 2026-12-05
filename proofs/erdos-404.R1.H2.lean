import OMAReductions.R_erdos_404_R1
import Mathlib

/-! Compactness bridge: the indicator sequences of the finite solutions live in the compact
metrizable space `ℕ → Bool`, so a subsequence converges pointwise to a limit set `B`.
Every long truncation of `B` agrees with a truncation of some `A_k`, whose tail consists of
factorials divisible by a high power of `p`; hence `B` is infinite and its increasing
enumeration has partial factorial sums of unbounded `p`-adic valuation. -/

namespace OMASolErdos404

open Finset Filter

lemma pow_dvd_factorial_mul (p : ℕ) (hp : 1 ≤ p) : ∀ K : ℕ, p ^ K ∣ (p * K).factorial
  | 0 => by simp
  | (K+1) => by
    have ih := pow_dvd_factorial_mul p hp K
    have e : p * (K + 1) = (p * K + p - 1) + 1 := by rw [mul_add, mul_one]; omega
    rw [e, Nat.factorial_succ, pow_succ']
    refine mul_dvd_mul ?_ (ih.trans (Nat.factorial_dvd_factorial (by omega)))
    rw [← e]
    exact dvd_mul_right _ _

lemma key (p m : ℕ) (hp : p.Prime) (P : ℕ → Prop) [DecidablePred P] (hm : P m)
    (hge : ∀ i, P i → m ≤ i)
    (hdiv : ∀ K N, p * K ≤ N → p ^ K ∣ ∑ x ∈ range N, if P x then x.factorial else 0) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ a 0 = m ∧
      Tendsto (fun j : ℕ => padicValNat p (∑ i ∈ range (j + 1), (a i).factorial))
        atTop atTop := by
  have hinf : {x | P x}.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨M, hM⟩ := hfin.bddAbove
    set S0 := ∑ x ∈ range (M + 1), if P x then x.factorial else 0 with hS0
    have hpos : 0 < S0 := by
      have h1 : (if P m then m.factorial else 0) ≤ S0 :=
        Finset.single_le_sum (f := fun x => if P x then x.factorial else 0)
          (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.lt_succ_of_le (hM hm)))
      rw [if_pos hm] at h1
      exact lt_of_lt_of_le (Nat.factorial_pos m) h1
    have hd := hdiv S0 (max (M + 1) (p * S0)) (le_max_right _ _)
    have heq : ∑ x ∈ range (max (M + 1) (p * S0)), (if P x then x.factorial else 0) = S0 := by
      symm
      refine Finset.sum_subset (range_mono (le_max_left _ _)) ?_
      intro x _ hx
      rw [mem_range, not_lt] at hx
      rw [if_neg]
      intro hPx
      have := hM hPx
      omega
    rw [heq] at hd
    exact absurd (Nat.le_of_dvd hpos hd) (not_le.2 (Nat.lt_pow_self hp.one_lt))
  have hsum : ∀ N, (∑ x ∈ range N, if P x then x.factorial else 0)
      = ∑ i ∈ range (Nat.count P N), (Nat.nth P i).factorial := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, Nat.count_succ, ih]
      by_cases h : P N
      · rw [if_pos h, if_pos h, sum_range_succ, Nat.nth_count h]
      · rw [if_neg h, if_neg h]; rfl
  have hmono := Nat.nth_strictMono hinf
  refine ⟨Nat.nth P, hmono, ?_, ?_⟩
  · rw [Nat.nth_zero]
    exact le_antisymm (Nat.sInf_le hm) (hge _ (Nat.sInf_mem (s := {x | P x}) ⟨m, hm⟩))
  · rw [tendsto_atTop]
    intro K
    filter_upwards [eventually_ge_atTop (p * K)] with j hj
    have e : Nat.count P (Nat.nth P j + 1) = j + 1 := by
      rw [Nat.count_succ, Nat.count_nth_of_infinite hinf, if_pos (Nat.nth_mem_of_infinite hinf j)]
    have hjle : j ≤ Nat.nth P j := hmono.le_apply
    have hd := hdiv K (Nat.nth P j + 1) (by omega)
    rw [hsum, e] at hd
    have hne : (∑ i ∈ range (j + 1), (Nat.nth P i).factorial) ≠ 0 :=
      (Finset.sum_pos (fun i _ => Nat.factorial_pos _) nonempty_range_add_one).ne'
    have : Fact p.Prime := ⟨hp⟩
    exact (padicValNat_dvd_iff_le hne).1 hd

end OMASolErdos404

open OMASolErdos404 Finset Filter in
theorem OMA.solution : OMA.R_erdos_404_R1.H2 := by
  intro p m hp h
  choose A hA1 hA2 hA3 using h
  obtain ⟨c, φ, hφ, hlim⟩ :=
    CompactSpace.tendsto_subseq (fun k => (fun i => decide (i ∈ A k) : ℕ → Bool))
  have hev : ∀ i, ∀ᶠ n in atTop, decide (i ∈ A (φ n)) = c i := by
    intro i
    have := (tendsto_pi_nhds.1 hlim) i
    rw [nhds_discrete, tendsto_pure] at this
    exact this
  have hN : ∀ N, ∃ n0, ∀ n ≥ n0, ∀ i < N, (i ∈ A (φ n) ↔ c i = true) := by
    intro N
    have := (Filter.eventually_all_finset (Finset.range N)).2 (fun i _ => hev i)
    obtain ⟨n0, h⟩ := eventually_atTop.1 this
    refine ⟨n0, fun n hn i hi => ?_⟩
    have := h n hn i (Finset.mem_range.2 hi)
    rw [← this]
    simp
  refine key p m hp (fun i => c i = true) ?_ ?_ ?_
  · obtain ⟨n0, h⟩ := hN (m + 1)
    exact (h n0 le_rfl m (Nat.lt_succ_self m)).1 (hA2 _)
  · intro i hi
    obtain ⟨n0, h⟩ := hN (i + 1)
    exact (Finset.mem_Ico.1 (hA1 _ ((h n0 le_rfl i (Nat.lt_succ_self i)).2 hi))).1
  · intro K N hKN
    obtain ⟨n0, h⟩ := hN N
    have hk : K ≤ φ (max n0 K) := le_trans (le_max_right _ _) hφ.le_apply
    have hE : (∑ x ∈ range N, if c x = true then x.factorial else 0)
        = ∑ x ∈ (A (φ (max n0 K))).filter (· < N), x.factorial := by
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨hx, hc⟩
        exact ⟨(h _ (le_max_left _ _) x hx).2 hc, hx⟩
      · rintro ⟨hx, hlt⟩
        exact ⟨hlt, (h _ (le_max_left _ _) x hlt).1 hx⟩
    rw [hE]
    have tot : p ^ K ∣ ∑ i ∈ A (φ (max n0 K)), i.factorial := (pow_dvd_pow p hk).trans (hA3 _)
    rw [← Finset.sum_filter_add_sum_filter_not (A (φ (max n0 K))) (· < N)] at tot
    have hrest : p ^ K ∣ ∑ x ∈ (A (φ (max n0 K))).filter (fun x => ¬ x < N), x.factorial := by
      refine Finset.dvd_sum fun x hx => ?_
      have hx' := (mem_filter.1 hx).2
      exact (pow_dvd_factorial_mul p hp.one_le K).trans (Nat.factorial_dvd_factorial (by omega))
    exact (Nat.dvd_add_iff_left hrest).2 tot
