import OMAReductions.R_Erdos785_erdos_785_variants_chen_conjecture_R1

-- Step Erdos785.erdos_785.variants.chen_conjecture.R1.H1: hypothesis H1 of reduction Erdos785.erdos_785.variants.chen_conjecture.R1
-- Credit: @shenxicao
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos785_erdos_785_variants_chen_conjecture_R1.H1 := by
  intro H A B hA hB h0A h0B hcomp hlim
  have hcov : ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ a ∈ A, ∃ b ∈ B, a + b = n := by
    obtain ⟨N₀, hN⟩ := eventually_atTop.mp hcomp
    refine ⟨N₀, fun n hn => ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp (hN n hn)
    exact ⟨a, ha, b, hb, hab⟩
  obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.mp hlim
  have hs32 : s < 3 / 2 := by exact_mod_cast hs2
  have hev := Filter.eventually_lt_of_limsup_lt hs1 (by isBoundedDefault)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hev
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt (1 / (3 - 2 * s))
  set q := q₀ + 1 with hqdef
  have hpos : 0 < 3 - 2 * s := by linarith
  have hqR : (1 : ℝ) ≤ q := by simp [hqdef]
  have hq1 : 1 / (3 - 2 * s) < q := by
    have : (q₀ : ℝ) < q := by simp [hqdef]
    linarith
  have hmargin : 2 * q * s < 3 * q - 1 := by
    rw [div_lt_iff₀ hpos] at hq1
    nlinarith
  have hbound : ∃ q X₀ : ℕ, 0 < q ∧ ∀ x ≥ X₀,
      2 * q * (Erdos785.counting A x * Erdos785.counting B x) ≤ (3 * q - 1) * x := by
    refine ⟨q, max X₁ 1, by omega, fun x hx => ?_⟩
    have hx1 : X₁ ≤ x := le_of_max_le_left hx
    have hx0 : 1 ≤ x := le_of_max_le_right hx
    have hxR : (0 : ℝ) < x := by exact_mod_cast hx0
    have hlt := hX₁ x hx1
    have hlt' : ((Erdos785.counting A x : ℝ) * (Erdos785.counting B x : ℝ)) / (x : ℝ) < s := by
      have h' := hlt
      rw [← EReal.coe_div] at h'
      exact EReal.coe_lt_coe_iff.mp h'
    push_cast at hlt'
    rw [div_lt_iff₀ hxR] at hlt'
    have h3 : (1 : ℕ) ≤ 3 * q := by omega
    have key : (2 * q * (Erdos785.counting A x * Erdos785.counting B x) : ℝ) ≤
        ((3 * q - 1 : ℕ) : ℝ) * x := by
      rw [Nat.cast_sub h3]
      push_cast
      have hq0 : (0 : ℝ) ≤ q := by positivity
      nlinarith
    exact_mod_cast key
  obtain ⟨N₀, hN₀⟩ := hcov
  have hgrow := H A B hA hB h0A h0B ⟨N₀, hN₀⟩ hbound
  rw [tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := hgrow ⌈b⌉₊
  filter_upwards [eventually_ge_atTop N] with x hx
  have h1 := hN x hx
  have h2 : ((x + ⌈b⌉₊ : ℕ) : ℝ) ≤ (Erdos785.counting A x * Erdos785.counting B x : ℕ) := by
    exact_mod_cast h1
  push_cast at h2
  have h3 : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
  linarith
