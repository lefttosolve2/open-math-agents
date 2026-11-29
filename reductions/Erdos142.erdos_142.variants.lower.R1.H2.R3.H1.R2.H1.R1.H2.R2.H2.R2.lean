import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R2.H2.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R2.H2
-- Credit: @drdedge

/-!
# Two-block dyadic interval reduction for eventual stretched-exponential r k N (k >= 5)

Reduces the eventual stretched-exponential k-AP extremal bound `r k N ≤ C * N * exp (-c * (log N) ^ ε)`
(`∀ k ≥ 5, ∀ᶠ N in atTop`) to the eventual dyadic-scale bound on `r k (2 ^ m)` (`H2`), paired with
a proved two-block interval submultiplicativity theorem `N ≤ 2 * M → r k N ≤ 2 * r k M` (`H1`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R2

open Erdos142 Filter Real

/-- Two-block interval submultiplicativity of `r k` for `k >= 2`. -/
def H1 : Prop :=
  ∀ k M N : ℕ, 2 ≤ k → N ≤ 2 * M → r k N ≤ 2 * r k M

/-- Eventual dyadic-scale stretched-exponential bound on `r k (2 ^ m)` for `k >= 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ᶠ m : ℕ in atTop, (r k (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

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
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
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
  exact ⟨S, hS, hf, he⟩

theorem prove_H1 : H1 := by
  intro k M N hk hN
  obtain ⟨S, hS, hSfree, hScard⟩ := exists_maximizer (k := k) (by omega) N
  let S₁ := S.filter (fun x => x ≤ M)
  let S₂ := S.filter (fun x => ¬ x ≤ M)
  have hpart : S₁ ∪ S₂ = S := by
    ext x
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter]
    tauto
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hsum : S₁.card + S₂.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart]
  have hB₁_sub : S₁ ⊆ Finset.Icc 1 M := by
    intro x hx
    have hxS := Finset.filter_subset _ _ hx
    have hxM := (Finset.mem_filter.mp hx).2
    have hxI := Finset.mem_Icc.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨hxI.1, hxM⟩
  have hB₁_free : (S₁ : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega : 1 < k)]
    rintro ⟨a, d, hd, hmem⟩
    exact (apFree_iff (by omega : 1 < k)).mp hSfree ⟨a, d, hd, fun i hi =>
      Finset.filter_subset _ _ (hmem i hi)⟩
  let B₂ := S₂.image (fun x => x - M)
  have hinj : Set.InjOn (fun x => x - M) (S₂ : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, S₂, Finset.mem_filter] at hx hy
    dsimp only at hxy
    omega
  have hB₂_card : B₂.card = S₂.card := Finset.card_image_of_injOn hinj
  have hB₂_sub : B₂ ⊆ Finset.Icc 1 M := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxS := (Finset.mem_filter.mp hx).1
    have hxM := (Finset.mem_filter.mp hx).2
    have hxI := Finset.mem_Icc.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hB₂_free : (B₂ : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega : 1 < k)]
    rintro ⟨a, d, hd, hmem⟩
    apply (apFree_iff (by omega : 1 < k)).mp hSfree
    refine ⟨a + M, d, hd, fun i hi => ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp (hmem i hi)) with ⟨x, hx, hsub⟩
    have hxS := (Finset.mem_filter.mp hx).1
    have hxM := (Finset.mem_filter.mp hx).2
    have heq : a + M + i * d = x := by omega
    rwa [heq]
  have h1_le : S₁.card ≤ r k M := card_le_r hB₁_sub hB₁_free
  have h2_le : B₂.card ≤ r k M := card_le_r hB₂_sub hB₂_free
  omega

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, c, ε, hC, hc, hε, hev⟩ := h2 k hk
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev
  let L : ℝ := 2 * Real.log 2
  have hLpos : 0 < L := mul_pos two_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  let c' : ℝ := c / L ^ ε
  have hc' : 0 < c' := by positivity
  refine ⟨2 * C, c', ε, by positivity, hc', hε, ?_⟩
  refine eventually_atTop.mpr ⟨max 2 (2 ^ m₀), fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNm0 : 2 ^ m₀ ≤ N := le_trans (le_max_right _ _) hN
  let m : ℕ := Nat.log 2 N
  have hm1 : 1 ≤ m := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega)
  have hmm0 : m₀ ≤ m := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hNm0
  have h2m_le : 2 ^ m ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN_lt : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  have hN_le : N ≤ 2 * 2 ^ m := by
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  have hN_pow2 : N ≤ 2 ^ (2 * m) :=
    hN_lt.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_pow2R : (N : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by exact_mod_cast hN_pow2
  have hlog_le : Real.log (N : ℝ) ≤ L * (m : ℝ) := by
    calc Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 * m)) := Real.log_le_log hNposR hN_pow2R
      _ = ((2 * m : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
      _ = L * (m : ℝ) := by push_cast; dsimp [L]; ring
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hrpow_le : Real.log (N : ℝ) ^ ε ≤ L ^ ε * (m : ℝ) ^ ε := by
    have htmp := Real.rpow_le_rpow hlog_nn hlog_le hε.le
    rwa [Real.mul_rpow hLpos.le (by positivity)] at htmp
  have hLε : L ^ ε ≠ 0 := (Real.rpow_pos_of_pos hLpos ε).ne'
  have hmul_le : c' * Real.log (N : ℝ) ^ ε ≤ c * (m : ℝ) ^ ε := by
    calc c' * Real.log (N : ℝ) ^ ε
        ≤ c' * (L ^ ε * (m : ℝ) ^ ε) := mul_le_mul_of_nonneg_left hrpow_le hc'.le
      _ = c * (m : ℝ) ^ ε := by dsimp [c']; field_simp
  have hexp_le : Real.exp (-c * (m : ℝ) ^ ε) ≤ Real.exp (-c' * Real.log (N : ℝ) ^ ε) :=
    Real.exp_le_exp.mpr (by linarith)
  have hr_sub : (r k N : ℝ) ≤ 2 * (r k (2 ^ m) : ℝ) := by
    exact_mod_cast h1 k (2 ^ m) N (by omega) hN_le
  have hr_dyad : (r k (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) :=
    hm₀ m hmm0
  have h2m_r : (2 : ℝ) ^ m ≤ (N : ℝ) := by exact_mod_cast h2m_le
  calc (r k N : ℝ)
      ≤ 2 * (r k (2 ^ m) : ℝ) := hr_sub
    _ ≤ 2 * (C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)) := by gcongr
    _ = (2 * C) * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by ring
    _ ≤ (2 * C) * (N : ℝ) * Real.exp (-c' * Real.log (N : ℝ) ^ ε) := by gcongr

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R2
