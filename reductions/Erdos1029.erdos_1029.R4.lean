import FormalConjectures.ErdosProblems.«1029»
import Mathlib

/-!
# Self-complementary even-index Ramsey reduction for Erdős Problem 1029

Reduces `Erdos1029.erdos_1029` (`R(k) / (k * 2 ^ (k / 2)) → ∞`) to constructing
**self-complementary** `K_{2s}`-free graphs on `a * (2 * s) * 2 ^ s` vertices (eliminating
both the complement-clique check and irrational `2 ^ (k / 2)` scaling):

* `H1`: Any self-complementary `K_k`-free graph on `Fin n` forces `n < diagonalRamsey m` for
  all `k ≤ m`.
* `H2`: Open core: for every `a : ℕ`, eventually for all `s : ℕ` there exists a
  self-complementary `K_{2s}`-free graph on `Fin (a * (2 * s) * 2 ^ s)`.
-/

namespace OMA.R_Erdos1029_erdos_1029_R4

open Filter SimpleGraph

/-- Self-complementary Ramsey lower-bound bridge with clique-size monotonicity. -/
def H1 : Prop :=
  ∀ n k m : ℕ, k ≤ m →
    (∃ G : SimpleGraph (Fin n), Nonempty (G ≃g Gᶜ) ∧ G.CliqueFree k) →
    n < SimpleGraph.diagonalRamsey m

/-- Open core: self-complementary `K_{2s}`-free graphs on `a * (2 * s) * 2 ^ s` vertices. -/
def H2 : Prop :=
  ∀ a : ℕ, ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
    ∃ G : SimpleGraph (Fin (a * (2 * s) * 2 ^ s)),
      Nonempty (G ≃g Gᶜ) ∧ G.CliqueFree (2 * s)

lemma rpow_half_even (s : ℕ) : (2 : ℝ) ^ (((2 * s : ℕ) : ℝ) / 2) = (2 : ℝ) ^ s := by
  have hexp : (((2 * s : ℕ) : ℝ) / 2) = (s : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]

lemma denom_le_four_even {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) ≤ 4 * (((2 * (k / 2) : ℕ) : ℝ) * (2 : ℝ) ^ (k / 2)) := by
  let s := k / 2
  have hs1 : 1 ≤ s := by omega
  have hk_le1 : (k : ℝ) ≤ 2 * ((2 * s : ℕ) : ℝ) := by
    have : k ≤ 2 * (2 * s) := by omega
    exact_mod_cast this
  have hpow : (2 : ℝ) ^ ((k : ℝ) / 2) ≤ 2 * (2 : ℝ) ^ s := by
    have hk_le : (k : ℝ) / 2 ≤ (s : ℝ) + 1 := by
      have : k ≤ 2 * s + 2 := by omega
      have h' : (k : ℝ) ≤ ((2 * s + 2 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      linarith
    calc (2 : ℝ) ^ ((k : ℝ) / 2)
        ≤ (2 : ℝ) ^ ((s : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
      _ = (2 : ℝ) ^ (s : ℝ) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add (by norm_num) _ _
      _ = 2 * (2 : ℝ) ^ s := by rw [Real.rpow_natCast, Real.rpow_one]; ring
  calc (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)
      ≤ (2 * ((2 * s : ℕ) : ℝ)) * (2 * (2 : ℝ) ^ s) :=
        mul_le_mul hk_le1 hpow (by positivity) (by positivity)
    _ = 4 * (((2 * s : ℕ) : ℝ) * (2 : ℝ) ^ s) := by ring

theorem main : H1 → H2 → type_of% @Erdos1029.erdos_1029 := by
  intro h1 h2
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨a, ha⟩ := exists_nat_gt B
  obtain ⟨S, hS⟩ := h2 (4 * a)
  refine ⟨max (2 * S) 2, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  have hs_ge : S ≤ k / 2 := by
    have : 2 * S ≤ k := (le_max_left _ _).trans hk
    omega
  have hlt_nat : (4 * a) * (2 * (k / 2)) * 2 ^ (k / 2) < SimpleGraph.diagonalRamsey k :=
    h1 ((4 * a) * (2 * (k / 2)) * 2 ^ (k / 2)) (2 * (k / 2)) k (by omega) (hS (k / 2) hs_ge)
  have hlt_real : (((4 * a) * (2 * (k / 2)) * 2 ^ (k / 2) : ℕ) : ℝ) ≤
      (SimpleGraph.diagonalRamsey k : ℝ) := by exact_mod_cast hlt_nat.le
  have hden_pos : 0 < (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    positivity
  rw [le_div_iff₀ hden_pos]
  have hdenom := denom_le_four_even hk2
  have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  calc B * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))
      ≤ (a : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right ha.le hden_pos.le
    _ ≤ (a : ℝ) * (4 * (((2 * (k / 2) : ℕ) : ℝ) * (2 : ℝ) ^ (k / 2))) :=
        mul_le_mul_of_nonneg_left hdenom ha_nonneg
    _ = (((4 * a) * (2 * (k / 2)) * 2 ^ (k / 2) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (SimpleGraph.diagonalRamsey k : ℝ) := hlt_real

end OMA.R_Erdos1029_erdos_1029_R4
