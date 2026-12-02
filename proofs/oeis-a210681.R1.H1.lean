import OMAReductions.R_oeis_a210681_R1
import Mathlib

/-!
Step H1 of reduction oeis-a210681.R1. A practical `m` has `σ(m) ≥ 2m - 1` (the number `m - 1` is a
sum of proper divisors), so `p ≤ 2m ≤ σ(m) + 1 ≤ σ(m p^e) + 1`, and Margenstern's lemma multiplies
by `p` one factor at a time.
-/

/- The lemmas complete_subsetSum, complete_divisors, practical_subsetSum_sigma, practical_mul and
practical_one below are reused from the merged reduction file reductions/oeis-a373613.R2.lean of this
repository (Apache 2.0), whose header credits @timzbinden08-afk, proofs/oeis-a373421.R1.H2.R1.H1.lean;
Margenstern's product lemma is Lemma 4 in Somu and Tran (2024). Only the namespace was changed. -/
namespace OMA.A210681H1
open OMA.S_oeis_a210681
/-- Every number up to the total of a complete finset is a sum of some of its elements. -/
lemma complete_subsetSum (S : Finset ℕ) (hS : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y)) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y) := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega

/-- The divisors of a practical number form a complete finset. -/
lemma complete_divisors {m : ℕ} (hm : IsPractical m) : (∀ x ∈ m.divisors, x ≤ 1 + ∑ y ∈ m.divisors.filter (· < x), y) := by
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm.2 (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega

/-- A practical number represents every number up to the sum of its divisors. -/
lemma practical_subsetSum_sigma {m : ℕ} (hm : IsPractical m) {N : ℕ}
    (hN : N ≤ ∑ d ∈ m.divisors, d) : ∃ T ⊆ m.divisors, ∑ d ∈ T, d = N :=
  complete_subsetSum _ (complete_divisors hm) N hN

/-- Margenstern's lemma: if `m` is practical and `0 < n ≤ σ(m) + 1` then `m * n` is practical. -/
lemma practical_mul {m n : ℕ} (hm : IsPractical m) (hn0 : 0 < n)
    (hn : n ≤ ∑ d ∈ m.divisors, d + 1) : IsPractical (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm.1 hn0
  refine ⟨hmn, ?_⟩
  intro N hN
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n < m := (Nat.div_lt_iff_lt_mul hn0).mpr hN
  obtain ⟨R, hR, hRs⟩ := practical_subsetSum_sigma hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm.2 (N / n) hq
  refine ⟨R ∪ Q.image (n * ·), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hx)) n, hmn.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, hmn.ne'⟩
      rw [Nat.mul_comm m n]
      exact Nat.mul_dvd_mul_left n (Nat.dvd_of_mem_divisors (hQ hd))
  · have hdisj : Disjoint R (Q.image (n * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxQ
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (hQ hd)
      have h1 : n * d ≤ N % n := by
        rw [← hRs]; exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hxR
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hn0 h),
      ← Finset.mul_sum, hRs, hQs]
    have := Nat.div_add_mod N n
    omega

lemma practical_one : IsPractical 1 := by
  refine ⟨by decide,?_⟩
  intro m hm
  have eq : m=0 := by omega
  exact ⟨∅,Finset.empty_subset _,by simp [eq]⟩

lemma one_le_sigma {m : ℕ} (hm : 0 < m) : 1 ≤ ∑ d ∈ m.divisors, d :=
  Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le i)
    (Nat.one_mem_divisors.mpr hm.ne')


lemma two_mul_le_sigma {m : ℕ} (hm : IsPractical m) : 2 * m ≤ ∑ d ∈ m.divisors, d + 1 := by
  have hm0 := hm.1
  obtain ⟨s, hs, hsum⟩ := hm.2 (m - 1) (by omega)
  have hsub : s ⊆ m.divisors.erase m := by
    intro d hd
    refine Finset.mem_erase.mpr ⟨?_, hs hd⟩
    intro hdm
    have : d ≤ ∑ i ∈ s, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h1 : ∑ i ∈ s, i ≤ ∑ i ∈ m.divisors.erase m, i :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  have h2 := Finset.sum_erase_add (f := fun i : ℕ => i) m.divisors
    (Nat.mem_divisors_self m hm0.ne')
  omega

lemma sigma_mono {m k : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) :
    ∑ d ∈ m.divisors, d ≤ ∑ d ∈ (m * k).divisors, d :=
  Finset.sum_le_sum_of_subset (f := fun i : ℕ => i)
    (Nat.divisors_subset_of_dvd (Nat.mul_ne_zero hm hk) (Dvd.intro k rfl))

end OMA.A210681H1

theorem OMA.solution : OMA.R_oeis_a210681_R1.H1 := by
  intro m p e hm hp _ hp2
  have hσ := OMA.A210681H1.two_mul_le_sigma hm
  induction e with
  | zero => simpa using hm
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    refine OMA.A210681H1.practical_mul ih hp.pos ?_
    have := OMA.A210681H1.sigma_mono (m := m) (k := p ^ e) (pow_ne_zero _ hp.ne_zero) hm.1.ne'
    omega
