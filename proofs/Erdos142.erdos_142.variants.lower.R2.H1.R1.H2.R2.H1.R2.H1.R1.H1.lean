import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R1.H1

Using Mathlib's Behrend lower bound `Behrend.roth_lower_bound`, any `N > 0` admits a
3-AP-free subset `S ⊆ Finset.range N` of cardinality `rothNumberNat N ≥ N * exp(-4 * √(log N))`.
Since every element of `S` is strictly less than `N`, embedding `S` into `ZMod (2 * N + 1)`
preserves cardinality and 3-AP-freeness (no wraparound since `x + z < 2 * N < 2 * N + 1`
and `2 * y < 2 * N < 2 * N + 1`). Completing the square `32 * √t - t ≤ 256` yields an
explicit universal constant `K` satisfying `a * (2 * N + 1)^2 ≤ K * N * D.card^2`
whenever `a^4 ≤ N^3`.
-/

namespace Erdos142Proof42668H1

open Finset

theorem zmod_behrend_H1 :
    ∃ K : ℕ, ∀ N a : ℕ, 0 < N → a ^ 4 ≤ N ^ 3 →
      ∃ D : Finset (ZMod (2 * N + 1)), ThreeAPFree (D : Set (ZMod (2 * N + 1))) ∧
        a * (2 * N + 1) ^ 2 ≤ K * N * D.card ^ 2 := by
  refine ⟨⌈(9 : ℝ) * Real.exp 64⌉₊ + 1, fun N a hN ha4 => ?_⟩
  have hM : 0 < 2 * N + 1 := by omega
  have : NeZero (2 * N + 1) := ⟨by omega⟩
  obtain ⟨S, hSsub, hScard, hSfree⟩ := rothNumberNat_spec N
  let D : Finset (ZMod (2 * N + 1)) := S.image (fun x : ℕ => (x : ZMod (2 * N + 1)))
  have hSlt : ∀ x ∈ S, x < N := fun x hx => Finset.mem_range.mp (hSsub hx)
  have hval : ∀ x ∈ S, ((x : ZMod (2 * N + 1))).val = x := fun x hx => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hSlt x hx; omega)]
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod (2 * N + 1))) (S : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := congrArg ZMod.val hxy
    rw [hval x hx, hval y hy] at h1
    exact h1
  have hDcard : D.card = rothNumberNat N := by
    rw [Finset.card_image_of_injOn hinj, hScard]
  have hDfree : ThreeAPFree (D : Set (ZMod (2 * N + 1))) := by
    intro x hx y hy z hz hxyz
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    have hxlt := hSlt x₀ hx₀
    have hylt := hSlt y₀ hy₀
    have hzlt := hSlt z₀ hz₀
    have hmod : (x₀ + z₀) % (2 * N + 1) = (y₀ + y₀) % (2 * N + 1) := by
      have hv := congrArg ZMod.val hxyz
      simpa only [← Nat.cast_add, ZMod.val_natCast] using hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    have heq : x₀ = y₀ := hSfree hx₀ hy₀ hz₀ hmod
    rw [heq]
  refine ⟨D, hDfree, ?_⟩
  set K : ℕ := ⌈(9 : ℝ) * Real.exp 64⌉₊ + 1
  have hK_ge : (9 : ℝ) * Real.exp 64 ≤ (K : ℝ) := by
    have h1 : (9 : ℝ) * Real.exp 64 ≤ (⌈(9 : ℝ) * Real.exp 64⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(9 : ℝ) * Real.exp 64⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hbeh : (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) ≤ (D.card : ℝ) := by
    rw [hDcard]
    exact Behrend.roth_lower_bound
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNge1
  set s : ℝ := Real.sqrt (Real.log (N : ℝ))
  have hs_sq : s ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt hlog_nn
  have hquad : 32 * s - Real.log (N : ℝ) ≤ 256 := by
    rw [← hs_sq]
    nlinarith [sq_nonneg (s - 16)]
  have hexp_bd : (9 : ℝ) ^ 4 * (N : ℝ) ^ 7 ≤ (K : ℝ) ^ 4 * (D.card : ℝ) ^ 8 := by
    have hK4 : (9 : ℝ) ^ 4 * Real.exp 256 ≤ (K : ℝ) ^ 4 := by
      have h1 := pow_le_pow_left₀ (by positivity) hK_ge 4
      calc (9 : ℝ) ^ 4 * Real.exp 256
          = ((9 : ℝ) * Real.exp 64) ^ 4 := by
              rw [mul_pow, ← Real.exp_nat_mul]; norm_num
        _ ≤ (K : ℝ) ^ 4 := h1
    have hD8 : (N : ℝ) ^ 8 * Real.exp (-32 * s) ≤ (D.card : ℝ) ^ 8 := by
      have h1 := pow_le_pow_left₀ (by positivity) hbeh 8
      calc (N : ℝ) ^ 8 * Real.exp (-32 * s)
          = ((N : ℝ) * Real.exp (-4 * s)) ^ 8 := by
              rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        _ ≤ (D.card : ℝ) ^ 8 := h1
    have hN_exp : (N : ℝ) * Real.exp (-32 * s) ≥ Real.exp (-256) := by
      rw [show (N : ℝ) = Real.exp (Real.log (N : ℝ)) from (Real.exp_log hNpos).symm,
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hprod : (9 : ℝ) ^ 4 * (N : ℝ) ^ 7 ≤ (K : ℝ) ^ 4 * ((N : ℝ) ^ 8 * Real.exp (-32 * s)) := by
      have h1 : (1 : ℝ) ≤ Real.exp 256 * ((N : ℝ) * Real.exp (-32 * s)) := by
        calc (1 : ℝ) = Real.exp 256 * Real.exp (-256) := by rw [← Real.exp_add]; norm_num
          _ ≤ Real.exp 256 * ((N : ℝ) * Real.exp (-32 * s)) :=
              mul_le_mul_of_nonneg_left hN_exp (Real.exp_pos _).le
      have h2 : (9 : ℝ) ^ 4 ≤ (K : ℝ) ^ 4 * ((N : ℝ) * Real.exp (-32 * s)) := by
        calc (9 : ℝ) ^ 4 = (9 : ℝ) ^ 4 * 1 := (mul_one _).symm
          _ ≤ (9 : ℝ) ^ 4 * (Real.exp 256 * ((N : ℝ) * Real.exp (-32 * s))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((9 : ℝ) ^ 4 * Real.exp 256) * ((N : ℝ) * Real.exp (-32 * s)) := by ring
          _ ≤ (K : ℝ) ^ 4 * ((N : ℝ) * Real.exp (-32 * s)) :=
              mul_le_mul_of_nonneg_right hK4 (by positivity)
      calc (9 : ℝ) ^ 4 * (N : ℝ) ^ 7
          ≤ ((K : ℝ) ^ 4 * ((N : ℝ) * Real.exp (-32 * s))) * (N : ℝ) ^ 7 :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (K : ℝ) ^ 4 * ((N : ℝ) ^ 8 * Real.exp (-32 * s)) := by ring
    exact hprod.trans (mul_le_mul_of_nonneg_left hD8 (by positivity))
  have hpow4 : ((a * (2 * N + 1) ^ 2 : ℕ) : ℝ) ^ 4 ≤ ((K * N * D.card ^ 2 : ℕ) : ℝ) ^ 4 := by
    push_cast
    have ha4R : (a : ℝ) ^ 4 ≤ (N : ℝ) ^ 3 := by exact_mod_cast ha4
    have h2N : (2 * (N : ℝ) + 1) ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by nlinarith
    have h2N4 : ((2 * (N : ℝ) + 1) ^ 2) ^ 4 ≤ (9 * (N : ℝ) ^ 2) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h2N 4
    calc ((a : ℝ) * (2 * (N : ℝ) + 1) ^ 2) ^ 4
        = (a : ℝ) ^ 4 * ((2 * (N : ℝ) + 1) ^ 2) ^ 4 := mul_pow _ _ _
      _ ≤ (N : ℝ) ^ 3 * (9 * (N : ℝ) ^ 2) ^ 4 :=
          mul_le_mul ha4R h2N4 (by positivity) (by positivity)
      _ = (N : ℝ) ^ 4 * ((9 : ℝ) ^ 4 * (N : ℝ) ^ 7) := by ring
      _ ≤ (N : ℝ) ^ 4 * ((K : ℝ) ^ 4 * (D.card : ℝ) ^ 8) :=
          mul_le_mul_of_nonneg_left hexp_bd (by positivity)
      _ = ((K : ℝ) * (N : ℝ) * (D.card : ℝ) ^ 2) ^ 4 := by ring
  have hreal : ((a * (2 * N + 1) ^ 2 : ℕ) : ℝ) ≤ ((K * N * D.card ^ 2 : ℕ) : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hstrict : ((K * N * D.card ^ 2 : ℕ) : ℝ) ^ 4 < ((a * (2 * N + 1) ^ 2 : ℕ) : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    linarith
  exact_mod_cast hreal

end Erdos142Proof42668H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1.H1 := Erdos142Proof42668H1.zmod_behrend_H1
