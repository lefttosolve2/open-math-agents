import OMAStatements.S_mo_50156
import Mathlib

/-!
# Disproof for MathOverflow 50156

For `V = ker (x ↦ x 0 + x 1 + x 2) ⊆ (Fin 3 → ℝ, ‖·‖_∞)`, `dim V = 2`.
Given any `W ⊆ Fin 3 → ℝ` with `dim W = 2`, there is a nonzero vector `c`
orthogonal to `W` (`∑ j, c j * y j = 0` for all `y ∈ W`). Picking an index `k`
with `c k ≠ 0` and setting `x j = 2` at `j = k` and `x j = -1` elsewhere gives
`x ∈ V` with `‖x‖ = 2`. However, for every `y ∈ testBall W`, the orthogonality
constraint forces `|y k| ≤ M / (|c k| + M) < 1` (where `M = ∑_{j ≠ k} |c j|`),
so `pairing x y ≤ 2 * |y k| + ∑_{j ≠ k} |y j| ≤ 1 + M / (|c k| + M) < 2`.
-/

namespace OMA.S_mo_50156_Proof

open scoped BigOperators
open OMA.S_mo_50156 (Vec testBall pairing)

private noncomputable def φV : Vec →ₗ[ℝ] ℝ where
  toFun x := x 0 + x 1 + x 2
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

private noncomputable def V0 : Submodule ℝ Vec := LinearMap.ker φV

private lemma finrank_V0 : Module.finrank ℝ V0 = 2 := by
  have hrange : LinearMap.range φV = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨![r, 0, 0], ?_⟩
    simp [φV]
  have hsum := LinearMap.finrank_range_add_finrank_ker φV
  have htop : Module.finrank ℝ (LinearMap.range φV) = 1 := by
    rw [hrange, LinearEquiv.finrank_eq Submodule.topEquiv, Module.finrank_self]
  have hvec : Module.finrank ℝ Vec = 3 := by
    rw [Module.finrank_pi]
    simp
  rw [htop, hvec] at hsum
  change 1 + Module.finrank ℝ V0 = 3 at hsum
  omega

private lemma exists_annihilator (W : Submodule ℝ Vec) (hW : Module.finrank ℝ W = 2) :
    ∃ c : Vec, c ≠ 0 ∧ ∀ y ∈ W, pairing c y = 0 := by
  have hq : Module.finrank ℝ (Vec ⧸ W) = 1 := by
    have h := W.finrank_quotient_add_finrank
    have hvec : Module.finrank ℝ Vec = 3 := by
      rw [Module.finrank_pi]
      simp
    omega
  let b := Module.finBasisOfFinrankEq ℝ (Vec ⧸ W) hq
  let f : Vec →ₗ[ℝ] ℝ := (b.coord 0).comp W.mkQ
  let c : Vec := fun i => f (Pi.single i 1)
  have hf_eq : ∀ y : Vec, f y = pairing c y := by
    intro y
    have hy : y = ∑ i : Fin 3, y i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    simp only [map_sum, map_smul, smul_eq_mul, pairing, c]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  obtain ⟨z, hz⟩ := W.mkQ_surjective (b 0)
  have hfz : f z = 1 := by
    change (b.coord 0) (W.mkQ z) = 1
    rw [hz, b.coord_apply, b.repr_self, Finsupp.single_eq_same]
  refine ⟨c, ?_, ?_⟩
  · intro hc
    have hz0 : f z = 0 := by rw [hf_eq, hc]; simp [pairing]
    linarith
  · intro y hy
    rw [← hf_eq y]
    change (b.coord 0) (W.mkQ y) = 0
    have hy0 : W.mkQ y = 0 := by simp [hy]
    rw [hy0, map_zero]

private lemma not_main :
    ¬ (∀ V : Submodule ℝ Vec, Module.finrank ℝ V = 2 →
      ∃ W : Submodule ℝ Vec, Module.finrank ℝ W = 2 ∧
        ∀ x ∈ V, ‖x‖ = sSup (pairing x '' testBall W)) := by
  intro hAll
  obtain ⟨W, hW, hnorm⟩ := hAll V0 finrank_V0
  obtain ⟨c, hc, hy_ann⟩ := exists_annihilator W hW
  obtain ⟨k, hck⟩ := Function.ne_iff.mp hc
  let x : Vec := fun j => if j = k then 2 else -1
  have hxV : x ∈ V0 := by
    show x 0 + x 1 + x 2 = 0
    fin_cases k <;> simp [x] <;> norm_num
  have hx_norm : ‖x‖ = 2 := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      intro j
      simp only [Real.norm_eq_abs, x]
      split_ifs <;> norm_num
    · have hle := norm_le_pi_norm x k
      have hxk : ‖x k‖ = 2 := by simp [x]
      linarith
  let M : ℝ := ∑ j ∈ Finset.univ.erase k, |c j|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc_pos : 0 < |c k| := abs_pos.2 hck
  have hbound : ∀ u ∈ pairing x '' testBall W, u ≤ M / (|c k| + M) + 1 := by
    rintro _ ⟨y, ⟨hyW, hy1⟩, rfl⟩
    let S : ℝ := ∑ j ∈ Finset.univ.erase k, |y j|
    have hS_eq : |y k| + S = ∑ j : Fin 3, |y j| :=
      Finset.add_sum_erase _ (fun j => |y j|) (Finset.mem_univ k)
    have hS1 : |y k| + S ≤ 1 := hS_eq.symm ▸ hy1
    have hcy_zero : c k * y k + ∑ j ∈ Finset.univ.erase k, c j * y j = 0 := by
      rw [Finset.add_sum_erase _ (fun j => c j * y j) (Finset.mem_univ k)]
      exact hy_ann y hyW
    have hcy : -(c k * y k) = ∑ j ∈ Finset.univ.erase k, c j * y j := by linarith
    have habs_cy : |c k| * |y k| ≤ M * S := by
      calc |c k| * |y k| = |-(c k * y k)| := by rw [abs_neg, abs_mul]
        _ = |∑ j ∈ Finset.univ.erase k, c j * y j| := by rw [hcy]
        _ ≤ ∑ j ∈ Finset.univ.erase k, |c j * y j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.univ.erase k, |c j| * |y j| := by simp_rw [abs_mul]
        _ ≤ ∑ j ∈ Finset.univ.erase k, M * |y j| := by
            refine Finset.sum_le_sum fun j hj => ?_
            exact mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun j => |c j|) (fun _ _ => abs_nonneg _) hj)
              (abs_nonneg _)
        _ = M * S := by rw [← Finset.mul_sum]
    have hMS : M * S ≤ M * (1 - |y k|) := mul_le_mul_of_nonneg_left (by linarith) hM_nonneg
    have hyk_bound : |y k| ≤ M / (|c k| + M) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hpair_eq : pairing x y = 2 * y k + ∑ j ∈ Finset.univ.erase k, (-1) * y j := by
      unfold pairing
      rw [← Finset.add_sum_erase _ (fun j => x j * y j) (Finset.mem_univ k)]
      have hxk : x k = 2 := by simp [x]
      rw [hxk]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ k := Finset.ne_of_mem_erase hj
      simp [x, hne]
    have hpair_le : pairing x y ≤ 2 * |y k| + S := by
      rw [hpair_eq]
      have h1 : 2 * y k ≤ 2 * |y k| := by linarith [le_abs_self (y k)]
      have h2 : ∑ j ∈ Finset.univ.erase k, (-1) * y j ≤ S := by
        refine Finset.sum_le_sum fun j _ => ?_
        have := neg_le_abs (y j)
        linarith
      linarith
    linarith
  have hne : (pairing x '' testBall W).Nonempty := by
    refine ⟨pairing x 0, 0, ⟨W.zero_mem, by simp⟩, rfl⟩
  have hsup : sSup (pairing x '' testBall W) ≤ M / (|c k| + M) + 1 := csSup_le hne hbound
  have hdiv_lt : M / (|c k| + M) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have heq := hnorm x hxV
  linarith

end OMA.S_mo_50156_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50156.main) :=
  OMA.S_mo_50156_Proof.not_main
