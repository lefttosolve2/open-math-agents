import OMAStatements.S_mo_307559
import Mathlib

/-!
# Proof of mo-307559: Nonexistence of continuous equivariant maps from free irrational-alpha spaces

Given an irrational `α`, integer `p ≥ 2`, and a continuous `ℤ`-equivariant map `f : X → Y` to a
discrete `ZMod p`-space, we construct a sequence `a n = p * k n + 1` such that `a n • α → 0`
in `AddCircle 1` by Dirichlet pigeonhole on `{j * (p * α)}` and floor approximation of `-α`.
By hypothesis `a n +ᵥ x → x`, so continuity into discrete `Y` forces `(1 : ZMod p) +ᵥ f x = f x`.
-/

namespace OMA.P_mo_307559

open Filter
open scoped Topology

private lemma exists_pigeonhole_approx (θ α : ℝ) (hθ : Irrational θ) (N : ℕ) (hN : 0 < N) :
    ∃ (k r : ℤ), |((k : ℝ) * θ + α) - (r : ℝ)| < (1 : ℝ) / N := by
  let bucket : Fin (N + 1) → Fin N := fun i =>
    ⟨Int.toNat ⌊(N : ℝ) * Int.fract ((i : ℝ) * θ)⌋, by
      have h0 : 0 ≤ (N : ℝ) * Int.fract ((i : ℝ) * θ) :=
        mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _)
      have hlt : (N : ℝ) * Int.fract ((i : ℝ) * θ) < N := by
        have hfr : Int.fract ((i : ℝ) * θ) < 1 := Int.fract_lt_one _
        exact mul_lt_of_lt_one_right (Nat.cast_pos.mpr hN) hfr
      have hfl_nn : 0 ≤ ⌊(N : ℝ) * Int.fract ((i : ℝ) * θ)⌋ := Int.floor_nonneg.mpr h0
      have hfl_lt : ⌊(N : ℝ) * Int.fract ((i : ℝ) * θ)⌋ < (N : ℤ) := Int.floor_lt.mpr hlt
      omega⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt bucket hcard with ⟨i, j, hij, heq⟩
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
  have hval : ⌊(N : ℝ) * Int.fract ((i : ℝ) * θ)⌋ = ⌊(N : ℝ) * Int.fract ((j : ℝ) * θ)⌋ := by
    have hv := congrArg Fin.val heq
    dsimp [bucket] at hv
    have hi0 : 0 ≤ ⌊(N : ℝ) * Int.fract ((i : ℝ) * θ)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
    have hj0 : 0 ≤ ⌊(N : ℝ) * Int.fract ((j : ℝ) * θ)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
    omega
  let M : ℤ := ⌊(N : ℝ) * Int.fract ((i : ℝ) * θ)⌋
  have hi_lo : (M : ℝ) ≤ (N : ℝ) * Int.fract ((i : ℝ) * θ) := Int.floor_le _
  have hi_hi : (N : ℝ) * Int.fract ((i : ℝ) * θ) < (M : ℝ) + 1 := Int.lt_floor_add_one _
  have hj_lo : (M : ℝ) ≤ (N : ℝ) * Int.fract ((j : ℝ) * θ) := by
    dsimp [M]; rw [hval]; exact Int.floor_le _
  have hj_hi : (N : ℝ) * Int.fract ((j : ℝ) * θ) < (M : ℝ) + 1 := by
    dsimp [M]; rw [hval]; exact Int.lt_floor_add_one _
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiff_abs : |Int.fract ((j : ℝ) * θ) - Int.fract ((i : ℝ) * θ)| < (1 : ℝ) / N := by
    have hmul : |(N : ℝ) * Int.fract ((j : ℝ) * θ) - (N : ℝ) * Int.fract ((i : ℝ) * θ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hmul' : (N : ℝ) * |Int.fract ((j : ℝ) * θ) - Int.fract ((i : ℝ) * θ)| < 1 := by
      calc (N : ℝ) * |Int.fract ((j : ℝ) * θ) - Int.fract ((i : ℝ) * θ)|
          = |(N : ℝ) * (Int.fract ((j : ℝ) * θ) - Int.fract ((i : ℝ) * θ))| := by
              rw [abs_mul, abs_of_pos hN_pos]
        _ = |(N : ℝ) * Int.fract ((j : ℝ) * θ) - (N : ℝ) * Int.fract ((i : ℝ) * θ)| := by
              ring_nf
        _ < 1 := hmul
    exact (lt_div_iff₀' hN_pos).mpr hmul'
  let d : ℕ := (j : ℕ) - (i : ℕ)
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
  let r0 : ℤ := ⌊(j : ℝ) * θ⌋ - ⌊(i : ℝ) * θ⌋
  let δ : ℝ := (d : ℝ) * θ - (r0 : ℝ)
  have hδ_eq : δ = Int.fract ((j : ℝ) * θ) - Int.fract ((i : ℝ) * θ) := by
    have hd_cast : (d : ℝ) = (j : ℝ) - (i : ℝ) := by
      have hle : (i : ℕ) ≤ (j : ℕ) := hlt.le
      rw [Nat.cast_sub hle]
    dsimp [δ, r0]
    rw [hd_cast, Int.fract, Int.fract]
    push_cast
    ring
  have hδ_abs : |δ| < (1 : ℝ) / N := hδ_eq ▸ hdiff_abs
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hrat : θ = ((r0 : ℚ) / (d : ℚ) : ℝ) := by
      have hd0 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_pos).ne'
      dsimp [δ] at h0
      push_cast
      field_simp [hd0]
      linarith
    exact hθ.ne_rat ((r0 : ℚ) / (d : ℚ)) (by push_cast; exact hrat)
  have hδ_pos : 0 < |δ| := abs_pos.mpr hδ_ne
  let m : ℤ := ⌊-α / δ⌋
  refine ⟨m * (d : ℤ), m * r0, ?_⟩
  have hm_lo : (m : ℝ) ≤ -α / δ := Int.floor_le _
  have hm_hi : -α / δ < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiv_abs : |-α / δ - (m : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hprod_lt : |((m * (d : ℤ) : ℤ) : ℝ) * θ + α - ((m * r0 : ℤ) : ℝ)| < |δ| := by
    have heq : ((m * (d : ℤ) : ℤ) : ℝ) * θ + α - ((m * r0 : ℤ) : ℝ) =
        -(δ * (-α / δ - (m : ℝ))) := by
      have hmul : δ * (-α / δ - (m : ℝ)) = -α - (m : ℝ) * δ := by
        field_simp [hδ_ne]
      rw [hmul]
      push_cast
      dsimp [δ]
      ring
    rw [heq, abs_neg, abs_mul]
    calc |δ| * |-α / δ - (m : ℝ)| < |δ| * 1 := mul_lt_mul_of_pos_left hdiv_abs hδ_pos
      _ = |δ| := mul_one _
  exact hprod_lt.trans hδ_abs

theorem main_proof : type_of% @OMA.S_mo_307559.main := by
  intro α hα p hp X _ _ hX hcond Y _ _ _ hfree ⟨f, hcont, hequiv⟩
  rcases hX with ⟨x₀⟩
  have hp_ne : (p : ℕ) ≠ 0 := by omega
  have hθ : Irrational ((p : ℝ) * α) := by
    rw [← Rat.cast_natCast (α := ℝ) p]
    exact hα.ratCast_mul (Nat.cast_ne_zero.mpr hp_ne)
  have hseq : ∀ n : ℕ, ∃ k r : ℤ, |((k : ℝ) * ((p : ℝ) * α) + α) - (r : ℝ)| < (1 : ℝ) / (n + 1) :=
    fun n => by simpa using exists_pigeonhole_approx ((p : ℝ) * α) α hθ (n + 1) (Nat.succ_pos n)
  choose k r hkr using hseq
  let a : ℕ → ℤ := fun n => (p : ℤ) * k n + 1
  have h_tendsto_real : Tendsto (fun n : ℕ => ((k n : ℝ) * ((p : ℝ) * α) + α) - (r n : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => (hkr n).le) ?_
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h_tendsto_circle : Tendsto (fun n : ℕ => a n • (α : AddCircle (1 : ℝ))) atTop (𝓝 0) := by
    have hcont_mk : Continuous (fun t : ℝ => (t : AddCircle (1 : ℝ))) :=
      continuous_quotient_mk'
    have hlim : Tendsto (fun n : ℕ => (((((k n : ℝ) * ((p : ℝ) * α) + α) - (r n : ℝ)) : ℝ) :
        AddCircle (1 : ℝ))) atTop (𝓝 ((0 : ℝ) : AddCircle (1 : ℝ))) :=
      (hcont_mk.continuousAt.tendsto).comp h_tendsto_real
    refine hlim.congr fun n => ?_
    have hz : ((r n : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨r n, ?_⟩
      simp
    have hsub : (((((k n : ℝ) * ((p : ℝ) * α) + α) - (r n : ℝ)) : ℝ) : AddCircle (1 : ℝ)) =
        (((k n : ℝ) * ((p : ℝ) * α) + α : ℝ) : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.mk_sub, hz, sub_zero]
    rw [hsub, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    congr 1
    dsimp [a]
    push_cast
    ring
  have hx_tendsto : Tendsto (fun n : ℕ => a n +ᵥ x₀) atTop (𝓝 x₀) := (hcond x₀ a).mpr h_tendsto_circle
  have hy_tendsto : Tendsto (fun n : ℕ => f (a n +ᵥ x₀)) atTop (𝓝 (f x₀)) :=
    hcont.continuousAt.tendsto.comp hx_tendsto
  have hy_const : ∀ n : ℕ, f (a n +ᵥ x₀) = (1 : ZMod p) +ᵥ f x₀ := by
    intro n
    rw [hequiv (a n) x₀]
    dsimp [a]
    push_cast
    simp
  simp_rw [hy_const] at hy_tendsto
  have heq : (1 : ZMod p) +ᵥ f x₀ = f x₀ := tendsto_const_nhds_iff.mp hy_tendsto
  exact hfree (f x₀) heq

end OMA.P_mo_307559

theorem OMA.solution : type_of% @OMA.S_mo_307559.main := OMA.P_mo_307559.main_proof
