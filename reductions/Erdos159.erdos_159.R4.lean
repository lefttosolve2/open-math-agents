import FormalConjectures.ErdosProblems.«159»
import Mathlib

/-!
# Independent-set complement and Reiman cherry-counting reduction for Erdős Problem 159

Reduces `R(C₄, K_n) ≪ n^(2 - c)` to a pure-`ℕ` polynomial-saving independent-set
statement on `C₄`-free graphs that automatically come equipped with Reiman's
cherry-counting inequality `∑ v, (G.degree v).choose 2 ≤ m.choose 2`:
- `H1`: Complement-clique Ramsey bridge and Reiman's cherry-counting inequality —
  (i) if every `C₄`-free graph on `Fin m` has an `n`-element independent set, then
  `R(C₄, K_n) ≤ m`; and (ii) every `C₄`-free graph `G` on `Fin m` satisfies
  `∑ v : Fin m, (G.degree v).choose 2 ≤ m.choose 2`. (Provable.)
- `H2`: Open pure-`ℕ` power-saving core — existence of integers `1 ≤ a < 2 * b` and
  `N₀` such that for all `n ≥ N₀` and `m` with `n ^ (2 * b - a) ≤ m ^ b`, every
  `C₄`-free graph on `Fin m` satisfying Reiman's inequality has an independent set
  of size `n`.
-/

namespace OMA.R_Erdos159_erdos_159_R4

open SimpleGraph Finset
open scoped Classical

/-- Complement-clique Ramsey bridge and Reiman's cherry-counting inequality (provable). -/
def H1 : Prop :=
  (∀ m n : ℕ,
    (∀ (G : SimpleGraph (Fin m)), ¬ (cycleGraph 4).IsContained G →
      ∃ I : Finset (Fin m), I.card = n ∧ G.IsIndepSet (I : Set (Fin m))) →
    graphRamsey (cycleGraph 4) (completeGraph (Fin n)) ≤ m) ∧
  (∀ (m : ℕ) (G : SimpleGraph (Fin m)),
    ¬ (cycleGraph 4).IsContained G →
    ∑ v : Fin m, (G.degree v).choose 2 ≤ m.choose 2)

/-- Open pure-`ℕ` power-saving core with Reiman's inequality supplied on every `C₄`-free graph. -/
def H2 : Prop :=
  ∃ a b N₀ : ℕ, 1 ≤ a ∧ a < 2 * b ∧
    ∀ n : ℕ, N₀ ≤ n → ∀ m : ℕ, n ^ (2 * b - a) ≤ m ^ b →
      ∀ (G : SimpleGraph (Fin m)), ¬ (cycleGraph 4).IsContained G →
        (∑ v : Fin m, (G.degree v).choose 2 ≤ m.choose 2) →
        ∃ I : Finset (Fin m), I.card = n ∧ G.IsIndepSet (I : Set (Fin m))

theorem main : H1 → H2 → type_of% @Erdos159.erdos_159 := by
  intro h1 h2
  obtain ⟨hram, hreiman⟩ := h1
  obtain ⟨a, b, N₀, ha1, hab, hcore⟩ := h2
  have hb_pos : 0 < b := by omega
  have hb_R : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  let c : ℝ := (a : ℝ) / (b : ℝ)
  have hc_pos : 0 < c := div_pos (by exact_mod_cast ha1) hb_R
  have hexp_eq : (2 : ℝ) - c = ((2 * b - a : ℕ) : ℝ) / (b : ℝ) := by
    have hsub : ((2 * b - a : ℕ) : ℝ) = 2 * (b : ℝ) - (a : ℝ) := by
      have : a ≤ 2 * b := hab.le
      rw [Nat.cast_sub this, Nat.cast_mul, Nat.cast_ofNat]
    dsimp [c]
    rw [hsub]
    field_simp [hb_R.ne']
  have hexp_pos : 0 < (2 : ℝ) - c := by
    rw [hexp_eq]
    have hpos : (0 : ℝ) < ((2 * b - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * b - a)
    exact div_pos hpos hb_R
  let M : ℕ := (Finset.range N₀).sup (fun k =>
    graphRamsey (cycleGraph 4) (completeGraph (Fin k)))
  let C : ℝ := max 2 (M : ℝ)
  refine ⟨c, hc_pos, C, fun n hn => ?_⟩
  have hn_R1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 - c) := Real.one_le_rpow hn_R1 hexp_pos.le
  by_cases hnN0 : N₀ ≤ n
  · let m : ℕ := ⌈(n : ℝ) ^ (2 - c)⌉₊
    have hm_ge : (n : ℝ) ^ (2 - c) ≤ (m : ℝ) := Nat.le_ceil _
    have hm_pow : n ^ (2 * b - a) ≤ m ^ b := by
      have h1 : ((n : ℝ) ^ (2 - c)) ^ b ≤ (m : ℝ) ^ b :=
        pow_le_pow_left₀ (by positivity) hm_ge b
      have h2 : ((n : ℝ) ^ (2 - c)) ^ b = (n : ℝ) ^ (2 * b - a) := by
        rw [← Real.rpow_natCast _ b, ← Real.rpow_mul (Nat.cast_nonneg n), hexp_eq,
          div_mul_cancel₀ _ hb_R.ne', Real.rpow_natCast]
      rw [h2] at h1
      exact_mod_cast h1
    have hram_le : graphRamsey (cycleGraph 4) (completeGraph (Fin n)) ≤ m :=
      hram m n fun G hG => hcore n hnN0 m hm_pow G hG (hreiman m G hG)
    have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) ^ (2 - c) := by
      have hlt : (m : ℝ) < (n : ℝ) ^ (2 - c) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hC2 : (2 : ℝ) ≤ C := le_max_left _ _
    calc (graphRamsey (cycleGraph 4) (completeGraph (Fin n)) : ℝ)
        ≤ (m : ℝ) := by exact_mod_cast hram_le
      _ ≤ 2 * (n : ℝ) ^ (2 - c) := hm_le
      _ ≤ C * (n : ℝ) ^ (2 - c) := mul_le_mul_of_nonneg_right hC2 (by positivity)
  · push Not at hnN0
    have hleM : graphRamsey (cycleGraph 4) (completeGraph (Fin n)) ≤ M :=
      Finset.le_sup (f := fun k => graphRamsey (cycleGraph 4) (completeGraph (Fin k)))
        (Finset.mem_range.mpr hnN0)
    have hCM : (M : ℝ) ≤ C := le_max_right _ _
    have hC_nn : 0 ≤ C := le_trans (by norm_num) (le_max_left 2 (M : ℝ))
    calc (graphRamsey (cycleGraph 4) (completeGraph (Fin n)) : ℝ)
        ≤ (M : ℝ) := by exact_mod_cast hleM
      _ ≤ C := hCM
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (n : ℝ) ^ (2 - c) := mul_le_mul_of_nonneg_left hrpow_ge1 hC_nn

end OMA.R_Erdos159_erdos_159_R4
