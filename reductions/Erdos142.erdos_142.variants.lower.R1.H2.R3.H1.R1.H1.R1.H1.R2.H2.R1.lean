import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R2.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R2.H2
-- Credit: @drdedge

/-!
# Dyadic interval reduction for eventual stretched-exponential k-AP bounds (k >= 5)

Reduces the eventual stretched-exponential k-AP threshold on `[1, M]` for all `k >= 5`
to the dyadic-scale threshold on `[1, 2^m]` (`H2`) paired with a proved two-block
pigeonhole and translation-lift lemma (`H1`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1

open Filter Real

/-- Two-block dyadic pigeonhole and translation lift on `[1, 2 * N]`. -/
def H1 : Prop :=
  ∀ (k N K : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 (2 * N) → 2 * K < S.card →
    ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 N ∧ K < B.card ∧
      ∀ a d : ℕ, 0 < d → (∀ i < k, a + i * d ∈ B) → ∃ b : ℕ, ∀ i < k, b + i * d ∈ S

/-- Eventual stretched-exponential k-AP existence threshold on dyadic intervals `[1, 2^m]` for `k >= 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ᶠ m : ℕ in atTop, ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 (2 ^ m) →
      C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) < (B.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ B

theorem prove_H1 : H1 := by
  intro k N K S hS hcard
  let S₁ := S.filter (fun x => x ≤ N)
  let S₂ := S.filter (fun x => ¬ x ≤ N)
  have hpart : S₁ ∪ S₂ = S := by
    ext x
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter]
    tauto
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hsum : S₁.card + S₂.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart]
  by_cases h1 : K < S₁.card
  · refine ⟨S₁, fun x hx => ?_, h1, fun a d _ hmem => ⟨a, fun i hi => Finset.filter_subset _ _ (hmem i hi)⟩⟩
    have hxS := Finset.filter_subset _ _ hx
    have hxN := (Finset.mem_filter.mp hx).2
    have hxI := Finset.mem_Icc.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨hxI.1, hxN⟩
  · have h2 : K < S₂.card := by omega
    let B := S₂.image (fun x => x - N)
    have hinj : Set.InjOn (fun x => x - N) (S₂ : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, S₂, Finset.mem_filter] at hx hy
      dsimp only at hxy
      omega
    have hBcard : K < B.card := by
      have heq : B.card = S₂.card := Finset.card_image_of_injOn hinj
      omega
    have hBsub : B ⊆ Finset.Icc 1 N := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxS := (Finset.mem_filter.mp hx).1
      have hxN := (Finset.mem_filter.mp hx).2
      have hxI := Finset.mem_Icc.mp (hS hxS)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine ⟨B, hBsub, hBcard, fun a d _ hmem => ⟨a + N, fun i hi => ?_⟩⟩
    rcases Finset.mem_image.mp (hmem i hi) with ⟨x, hx, hsub⟩
    have hxS := (Finset.mem_filter.mp hx).1
    have hxN := (Finset.mem_filter.mp hx).2
    have heq : a + N + i * d = x := by omega
    rwa [heq]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, c, ε, hC, hc, hε, hev⟩ := h2 k hk
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev
  let L : ℝ := 2 * Real.log 2
  have hLpos : 0 < L := mul_pos two_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  refine ⟨2 * C, c / L ^ ε, ε, by positivity, by positivity, hε, ?_⟩
  refine eventually_atTop.mpr ⟨max 2 (2 ^ m₀), fun M hM S hS hcard => ?_⟩
  have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hM
  have hMm₀ : 2 ^ m₀ ≤ M := le_trans (le_max_right _ _) hM
  let m : ℕ := Nat.log 2 M
  have hm1 : 1 ≤ m := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hmm₀ : m₀ ≤ m := Nat.le_log_of_pow_le (by norm_num) hMm₀
  let N : ℕ := 2 ^ m
  have hNM : N ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hM2N : M < 2 * N := by
    have hlt : M < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
    calc M < 2 ^ (m + 1) := hlt
      _ = 2 * N := by dsimp [N]; ring
  have hS2N : S ⊆ Finset.Icc 1 (2 * N) := fun x hx =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hx)).1, le_trans (Finset.mem_Icc.mp (hS hx)).2 hM2N.le⟩
  have h2le : 2 ≤ 2 ^ m := by
    simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hm1
  have hM_sq : M ≤ 2 ^ (2 * m) := by
    calc M ≤ 2 * 2 ^ m := hM2N.le
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ h2le
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_sqR : (M : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by exact_mod_cast hM_sq
  have hlog_le : Real.log (M : ℝ) ≤ L * (m : ℝ) := by
    calc Real.log (M : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 * m)) := Real.log_le_log hMposR hM_sqR
      _ = ((2 * m : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
      _ = L * (m : ℝ) := by push_cast; dsimp [L]; ring
  have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hrpow_le : Real.log (M : ℝ) ^ ε ≤ L ^ ε * (m : ℝ) ^ ε := by
    have htmp := Real.rpow_le_rpow hlog_nn hlog_le hε.le
    rwa [Real.mul_rpow hLpos.le (by positivity)] at htmp
  have hLε : L ^ ε ≠ 0 := (Real.rpow_pos_of_pos hLpos ε).ne'
  have hmul_le : (c / L ^ ε) * Real.log (M : ℝ) ^ ε ≤ c * (m : ℝ) ^ ε := by
    calc (c / L ^ ε) * Real.log (M : ℝ) ^ ε
        ≤ (c / L ^ ε) * (L ^ ε * (m : ℝ) ^ ε) := mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = c * (m : ℝ) ^ ε := by field_simp
  have hexp_le : Real.exp (-c * (m : ℝ) ^ ε) ≤ Real.exp (-(c / L ^ ε) * Real.log (M : ℝ) ^ ε) :=
    Real.exp_le_exp.mpr (by linarith)
  let X : ℝ := C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)
  have hXnn : 0 ≤ X := by positivity
  have hNMR : (2 : ℝ) ^ m ≤ (M : ℝ) := by exact_mod_cast hNM
  have h2X_lt : 2 * X < (S.card : ℝ) := by
    calc 2 * X = (2 * C) * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by dsimp [X]; ring
      _ ≤ (2 * C) * (M : ℝ) * Real.exp (-(c / L ^ ε) * Real.log (M : ℝ) ^ ε) := by gcongr
      _ < (S.card : ℝ) := hcard
  let K : ℕ := Nat.floor X
  have h2K : 2 * K < S.card := by
    have hKle : (K : ℝ) ≤ X := Nat.floor_le hXnn
    have h2KR : ((2 * K : ℕ) : ℝ) < (S.card : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h2KR
  obtain ⟨B, hBsub, hKB, hlift⟩ := h1 k N K S hS2N h2K
  have hXB : X < (B.card : ℝ) := by
    have hltK : X < (K : ℝ) + 1 := Nat.lt_floor_add_one X
    have hK1B : (K : ℝ) + 1 ≤ (B.card : ℝ) := by exact_mod_cast hKB
    exact lt_of_lt_of_le hltK hK1B
  obtain ⟨a, d, hd, hAP⟩ := hm₀ m hmm₀ B hBsub hXB
  obtain ⟨b, hb⟩ := hlift a d hd hAP
  exact ⟨b, d, hd, hb⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1
