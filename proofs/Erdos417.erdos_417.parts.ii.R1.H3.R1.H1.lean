import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1_H3_R1
import Mathlib

-- Step Erdos417.erdos_417.parts.ii.R1.H3.R1.H1: hypothesis H1 of reduction Erdos417.erdos_417.parts.ii.R1.H3.R1
-- Credit: @brunopjacob
-- H1 := (∃ M : ℕ, 1 ≤ M ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧     ((Finset.Icc 1 n).image totient).card ≤       M * ((((Finset.Icc 1 (2 * n)).image totient) \ ((Finset.Icc 1 n).image totient)).filter         (fun k => n < 2 * k ∧ k ≤ n)).card) →   (     let D (x : ℝ) := totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}     let W (x : ℝ) := {k : ℕ | (k : ℝ) ≤ x} ∩ D (2*x)     ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ x in atTop,       δ ≤ (((W x \ D x) ∩ {k : ℕ | x/2 < (k : ℝ)}).ncard : ℝ) / (D x).ncard   )
open Nat Set Filter

theorem OMA.D_eq (n : ℕ) :
    (totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ (n : ℝ)}) = ↑((Finset.Icc 1 n).image totient) := by
  ext k
  simp

theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R1.H1 := by
  rintro ⟨M, hM, h⟩
  intro D W
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨1 / (M : ℝ), by positivity, ?_⟩
  rw [Filter.frequently_atTop]
  intro a
  obtain ⟨n, hn, hn1, hcard⟩ := h ⌈a⌉₊
  refine ⟨(n : ℝ), le_trans (Nat.le_ceil a) (by exact_mod_cast hn), ?_⟩
  have hD : D (n : ℝ) = ↑((Finset.Icc 1 n).image totient) := OMA.D_eq n
  have hD2 : D (2 * (n : ℝ)) = ↑((Finset.Icc 1 (2 * n)).image totient) := by
    have h2 := OMA.D_eq (2 * n)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h2
    exact h2
  have hset : (W (n : ℝ) \ D (n : ℝ)) ∩ {k : ℕ | (n : ℝ) / 2 < (k : ℝ)} =
      ↑((((Finset.Icc 1 (2 * n)).image totient) \ ((Finset.Icc 1 n).image totient)).filter
        (fun k => n < 2 * k ∧ k ≤ n)) := by
    ext k
    simp only [W, hD, hD2, Set.mem_inter_iff, Set.mem_diff, Set.mem_setOf_eq, Finset.coe_filter,
      Finset.mem_sdiff, Finset.mem_coe, Nat.cast_le]
    constructor
    · rintro ⟨⟨⟨hk, h2⟩, h1⟩, hhalf⟩
      refine ⟨⟨h2, h1⟩, ?_, hk⟩
      have h3 : (n : ℝ) < 2 * (k : ℝ) := by linarith
      exact_mod_cast h3
    · rintro ⟨⟨h2, h1⟩, hlt, hk⟩
      refine ⟨⟨⟨hk, h2⟩, h1⟩, ?_⟩
      have h3 : (n : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hlt
      linarith
  rw [hset, hD, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hpos : 0 < ((Finset.Icc 1 n).image totient).card :=
    Finset.card_pos.mpr ⟨totient 1, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩, rfl⟩⟩
  have hpos' : (0 : ℝ) < (((Finset.Icc 1 n).image totient).card : ℝ) := by exact_mod_cast hpos
  have hc : ((((Finset.Icc 1 n).image totient).card : ℕ) : ℝ) ≤ (M : ℝ) *
      (((((Finset.Icc 1 (2 * n)).image totient) \ ((Finset.Icc 1 n).image totient)).filter
        (fun k => n < 2 * k ∧ k ≤ n)).card : ℝ) := by exact_mod_cast hcard
  rw [div_le_div_iff₀ hM0 hpos']
  linarith
