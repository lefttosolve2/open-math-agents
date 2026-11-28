import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3
import Mathlib

/-!
Finite first-crossing transfer for the relative density reduction in PR #37344.
The interval extremizer and subadditivity lemmas come from mucoucah's merged R3.
-/
namespace Erdos142FirstCrossing

open Erdos142

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma r_mono {k : ℕ} (hk : 1 < k) : Monotone (r k) := by
  intro M N hMN
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk M
  rw [hcard]
  exact card_le_r (hS.trans (Finset.Icc_subset_Icc_right hMN)) hf

lemma r_add_le {k : ℕ} (hk : 1 < k) (M N : ℕ) :
    r k (M + N) ≤ r k M + r k N := by
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk (M + N)
  let L := S.filter (· ≤ M)
  let R := S.filter (fun x => ¬ x ≤ M)
  let U := (Finset.Icc 1 N).filter (fun x => M + x ∈ S)
  have hL : L.card ≤ r k M := by
    apply card_le_r
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
    · exact fun T hT hAP => hf T (hT.trans (Finset.filter_subset _ _)) hAP
  have hU : U.card ≤ r k N := by
    apply card_le_r (Finset.filter_subset _ _)
    rw [apFree_iff hk] at hf ⊢
    rintro ⟨a, d, hd, h⟩
    refine hf ⟨M + a, d, hd, fun i hi => ?_⟩
    change M + a + i * d ∈ S
    simpa only [add_assoc] using (Finset.mem_filter.mp (h i hi)).2
  have hR : R.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun x => x - M)
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      have hxN := (Finset.mem_Icc.mp (hS hxS)).2
      change x - M ∈ U
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by rwa [show M + (x - M) = x by omega]⟩
    · intro x hx y hy he
      have hxM := (Finset.mem_filter.mp hx).2
      have hyM := (Finset.mem_filter.mp hy).2
      change x - M = y - M at he
      omega
  calc
    r k (M + N) = L.card + R.card := hcard.trans
      (Finset.card_filter_add_card_filter_not (s := S) (· ≤ M)).symm
    _ ≤ r k M + r k N := Nat.add_le_add hL (hR.trans hU)

lemma r_mul_le {k : ℕ} (hk : 1 < k) (N q : ℕ) : r k (q * N) ≤ q * r k N := by
  induction q with
  | zero =>
    simp only [zero_mul]
    obtain ⟨S, hS, -, hcard⟩ := exists_maximizer hk 0
    rw [hcard]
    simpa using Finset.card_le_card hS
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (r_add_le hk (q * N) N).trans (Nat.add_le_add_right ih _)

private lemma one_le_r_three {n : ℕ} (hn : 0 < n) : 1 ≤ r 3 n := by
  have hsub : ({1} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro a ha
    simp only [Finset.mem_singleton] at ha
    subst a
    exact Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hf : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by
    apply (apFree_iff (by decide : 1 < 3)).mpr
    rintro ⟨a, d, hd, h⟩
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    simp at h0 h1
    omega
  simpa using card_le_r hsub hf

private lemma r_three_le (n : ℕ) : r 3 n ≤ n := by
  obtain ⟨S, hS, -, heq⟩ := exists_maximizer (by decide : 1 < 3) n
  rw [heq]
  simpa using Finset.card_le_card hS

private lemma extent_transfer {k n N : ℕ} (hn : 0 < n) (hle : n ≤ N) :
    n * r k N ≤ 2 * N * r k n := by
  by_cases hk : 1 < k
  · let q := N / n + 1
    have hq : q*n = n*(N/n)+n := by
      dsimp [q]
      rw [Nat.add_mul, one_mul, Nat.mul_comm (N / n) n]
    have hmod := Nat.mod_lt N hn
    have hdiv := Nat.mod_add_div N n
    have hnb : N ≤ q*n := by omega
    have htop : q*n ≤ 2*N := by omega
    calc
      n * r k N ≤ n * (q * r k n) :=
        Nat.mul_le_mul_left n ((r_mono hk hnb).trans (r_mul_le hk n q))
      _ = (q*n) * r k n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ htop
  · have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;>
      simp only [Set.IsAPOfLengthFree.maxCard_zero, Set.IsAPOfLengthFree.maxCard_one] <;>
      exact (Nat.mul_comm n N).le.trans (Nat.mul_le_mul_right _ (by omega))

lemma first_density_crossing :
    ∀ k N : ℕ, 0 < N → ∃ m n : ℕ, 0 < n ∧ n ≤ N ∧
      2 ^ m * r 3 n = n ∧ (∀ j, 0 < j → j < n → j < 2 ^ m * r 3 j) ∧
      N < 2 ^ (m + 1) * r 3 N ∧ n * r k N ≤ 2 * N * r k n := by
  intro k N hN
  have h3 : 0 < r 3 N := one_le_r_three hN
  have hquot : 0 < N / r 3 N := Nat.div_pos (r_three_le N) h3
  let m := Nat.log 2 (N / r 3 N)
  have hmlo : 2^m ≤ N / r 3 N := Nat.pow_log_le_self 2 hquot.ne'
  have hmhi : N / r 3 N < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hNlarge : 2^m * r 3 N ≤ N := (Nat.le_div_iff_mul_le h3).mp hmlo
  have hNsmall : N < 2^(m+1) * r 3 N := (Nat.div_lt_iff_lt_mul h3).mp hmhi
  have existsCross : ∃ n : ℕ, 0 < n ∧ 2^m * r 3 n ≤ n := ⟨N, hN, hNlarge⟩
  let n := Nat.find existsCross
  have hCross : 0 < n ∧ 2^m * r 3 n ≤ n := Nat.find_spec existsCross
  have hnN : n ≤ N := Nat.find_min' existsCross ⟨hN, hNlarge⟩
  have hfirst (j : ℕ) (hj : 0 < j) (hjn : j < n) : j < 2^m * r 3 j := by
    by_contra! h
    exact (not_le_of_gt hjn) (Nat.find_min' existsCross ⟨hj, h⟩)
  have hExact : 2^m * r 3 n = n := by
    apply le_antisymm hCross.2
    by_cases hn : n = 1
    · exact hn ▸ Nat.mul_pos (by positivity) (one_le_r_three (by decide : 0 < 1))
    · have hPrev := hfirst (n-1) (by omega) (by omega)
      have hMon := Nat.mul_le_mul_left (2^m)
        (r_mono (k := 3) (by decide) (show n-1 ≤ n by omega))
      omega
  exact ⟨m, n, hCross.1, hnN, hExact, hfirst, hNsmall, extent_transfer hCross.1 hnN⟩

end Erdos142FirstCrossing

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3.H2 :=
  Erdos142FirstCrossing.first_density_crossing
