import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R2
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R2.H2.R2.H2:
the base-3 digits `{0, 1}` construction gives a 3-AP-free subset of `{1, ..., n}` of size
`2^(Nat.log 3 n)`, yielding `r 3 n ^ 2 ≥ n / 3` and hence `n * (1 / 2^m)^(1 + δ) ≥ 1 / 3`
for all `0 < δ ≤ 1` whenever `2^m * r 3 n = n`.
-/

open Erdos142 (r)

private def base3Finset : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => (base3Finset k).image (fun x => 3 * x) ∪ (base3Finset k).image (fun x => 3 * x + 1)

private lemma base3Finset_lt : ∀ k x, x ∈ base3Finset k → x < 3 ^ k := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [base3Finset, Finset.mem_singleton] at hx
    omega
  | succ k ih =>
    intro x hx
    simp only [base3Finset, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · have := ih y hy; rw [pow_succ]; omega
    · have := ih y hy; rw [pow_succ]; omega

private lemma base3Finset_card : ∀ k, (base3Finset k).card = 2 ^ k := by
  intro k
  induction k with
  | zero => simp [base3Finset]
  | succ k ih =>
    rw [base3Finset, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun a b h => by omega),
        Finset.card_image_of_injective _ (fun a b h => by omega), ih, pow_succ]
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩
      omega

private lemma base3Finset_ap3_free : ∀ k a b c,
    a ∈ base3Finset k → b ∈ base3Finset k → c ∈ base3Finset k → a + c = 2 * b → a = b := by
  intro k
  induction k with
  | zero =>
    intro a b c ha hb _ _
    simp only [base3Finset, Finset.mem_singleton] at ha hb
    omega
  | succ k ih =>
    intro a b c ha hb hc heq
    simp only [base3Finset, Finset.mem_union, Finset.mem_image] at ha hb hc
    rcases ha with ⟨a', ha', rfl⟩ | ⟨a', ha', rfl⟩ <;>
    rcases hb with ⟨b', hb', rfl⟩ | ⟨b', hb', rfl⟩ <;>
    rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
    · have := ih a' b' c' ha' hb' hc' (by omega); omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · have := ih a' b' c' ha' hb' hc' (by omega); omega

private lemma r3_lower (n : ℕ) (hn : 0 < n) : n < 3 * (r 3 n) ^ 2 := by
  let k := Nat.log 3 n
  let S := (base3Finset k).image (fun x => x + 1)
  have hpow_le : 3 ^ k ≤ n := Nat.pow_log_le_self 3 (by omega)
  have hlt_pow : n < 3 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hsub : S ⊆ Finset.Icc 1 n := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxlt := base3Finset_lt k x hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfree : (S : Set ℕ).IsAPOfLengthFree 3 := by
    intro T hTsub hTap
    rcases hTap with ⟨a, d, hcard, hterms⟩
    have hmem (i : ℕ) (hi : i < 3) : a + i * d ∈ S := by
      have : a + i * d ∈ T := by
        rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
      exact hTsub this
    by_cases hd : d = 0
    · have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, hd]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr
          rw [hterms]; exact ⟨0, by decide, by simp⟩
      rw [hs] at hcard
      exact absurd (by simpa using hcard) (by decide : (1 : ℕ∞) ≠ 3)
    · have h0 := hmem 0 (by decide)
      have h1 := hmem 1 (by decide)
      have h2 := hmem 2 (by decide)
      rcases Finset.mem_image.mp h0 with ⟨x0, hx0, heq0⟩
      rcases Finset.mem_image.mp h1 with ⟨x1, hx1, heq1⟩
      rcases Finset.mem_image.mp h2 with ⟨x2, hx2, heq2⟩
      have heq := base3Finset_ap3_free k x0 x1 x2 hx0 hx1 hx2 (by omega)
      omega
  have hcardS : S.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), base3Finset_card]
  have hr : 2 ^ k ≤ r 3 n := by
    rw [← hcardS]
    unfold r Set.IsAPOfLengthFree.maxCard
    refine le_csSup ?_ ⟨S, hsub, hfree, rfl⟩
    refine ⟨n, ?_⟩
    rintro _ ⟨U, hU, -, rfl⟩
    simpa using Finset.card_le_card hU
  have h3le4 : 3 ^ k ≤ (2 ^ k) ^ 2 := by
    calc 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k
      _ = (2 ^ 2) ^ k := by norm_num
      _ = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
  have hsq : (2 ^ k) ^ 2 ≤ (r 3 n) ^ 2 := Nat.pow_le_pow_left hr 2
  rw [pow_succ] at hlt_pow
  nlinarith

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R2.H2 := by
  intro δ hδ hδ1
  refine ⟨18000000, by norm_num, ?_⟩
  intro m n hn hCross
  have hrpos : 0 < r 3 n := by
    by_contra h0
    have hr0 : r 3 n = 0 := by omega
    rw [hr0, mul_zero] at hCross
    omega
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr_pos : (0 : ℝ) < (r 3 n : ℝ) := by exact_mod_cast hrpos
  have hCrossR : (2 : ℝ) ^ m * (r 3 n : ℝ) = (n : ℝ) := by exact_mod_cast hCross
  have hratio : (1 : ℝ) / (2 : ℝ) ^ m = (r 3 n : ℝ) / (n : ℝ) := by
    field_simp
    linarith
  have hratio_pos : 0 < (r 3 n : ℝ) / (n : ℝ) := div_pos hr_pos hn_pos
  have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast Nat.one_le_pow m 2 (by decide)
  have hratio_le1 : (r 3 n : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    nlinarith
  have hrpow : ((r 3 n : ℝ) / (n : ℝ)) ^ (2 : ℝ) ≤ ((r 3 n : ℝ) / (n : ℝ)) ^ (1 + δ) :=
    Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 (by linarith)
  have hlowN : (n : ℝ) < 3 * (r 3 n : ℝ) ^ 2 := by
    exact_mod_cast r3_lower n hn
  have hthird : (1 : ℝ) / 3 ≤ (n : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ m) ^ (1 + δ) := by
    rw [hratio]
    have hsq : ((r 3 n : ℝ) / (n : ℝ)) ^ (2 : ℝ) = ((r 3 n : ℝ) / (n : ℝ)) ^ (2 : ℕ) := by
      exact Real.rpow_natCast _ 2
    have hmul : (n : ℝ) * (((r 3 n : ℝ) / (n : ℝ)) ^ (2 : ℕ)) ≤
        (n : ℝ) * ((r 3 n : ℝ) / (n : ℝ)) ^ (1 + δ) :=
      mul_le_mul_of_nonneg_left (hsq ▸ hrpow) hn_pos.le
    have hsimp : (n : ℝ) * (((r 3 n : ℝ) / (n : ℝ)) ^ (2 : ℕ)) = (r 3 n : ℝ) ^ 2 / (n : ℝ) := by
      field_simp
    have hge : (1 : ℝ) / 3 ≤ (r 3 n : ℝ) ^ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hn_pos]
      linarith
    linarith
  constructor
  · nlinarith
  · intro hsmall
    have hn_lt : n < 6000000 := by
      have : n / 1000000 < 6 := lt_of_le_of_lt (le_max_right 1 _) hsmall
      omega
    have hnR : (n : ℝ) + 1 ≤ 6000000 := by
      have : n + 1 ≤ 6000000 := by omega
      exact_mod_cast this
    nlinarith
