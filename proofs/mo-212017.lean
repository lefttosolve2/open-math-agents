import OMAStatements.S_mo_212017
import Mathlib

namespace MO212017

open OMA.S_mo_212017 MonoidAlgebra

abbrev Z := Multiplicative ℤ

/-- The parity character `k ↦ (-1)^k`. -/
noncomputable def χ : Z →* ℝ where
  toFun x := (-1 : ℝ) ^ x.toAdd
  map_one' := by simp
  map_mul' a b := by rw [toAdd_mul, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]

noncomputable def φ : MonoidAlgebra ℝ Z →ₐ[ℝ] ℝ := MonoidAlgebra.lift ℝ ℝ Z χ

lemma abs_φ_le (f : MonoidAlgebra ℝ Z) : |φ f| ≤ l1 f := by
  have h (x : Z) : |χ x| = 1 := by change |(-1 : ℝ) ^ x.toAdd| = 1; simp [abs_zpow]
  rw [φ, MonoidAlgebra.lift_apply, l1, Finsupp.sum, Finsupp.sum]
  simpa only [smul_eq_mul, abs_mul, h, mul_one] using
    (Finset.abs_sum_le_sum_abs (fun x => f.coeff x • χ x) f.coeff.support)

end MO212017

open OMA.S_mo_212017 MonoidAlgebra MO212017 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212017.main) := by
  intro h
  let g : Z := Multiplicative.ofAdd 1
  let μ := MonoidAlgebra.of ℝ Z g
  have hn (x : Z) : 0 ≤ μ.coeff x := by
    change 0 ≤ Finsupp.single g (1 : ℝ) x
    simp only [Finsupp.single_apply]
    split_ifs <;> norm_num
  have hm : (μ.coeff.sum fun _ v => v) = 1 := MonoidAlgebra.sum_single_index rfl
  have ht := h Z Group.fg_of_mul_group_fg μ hn hm g
  obtain ⟨n, hsmall⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  have hμ : φ μ = -1 := by
    change MonoidAlgebra.lift ℝ ℝ Z χ (MonoidAlgebra.of ℝ Z g) = -1
    rw [MonoidAlgebra.lift_of]
    change (-1 : ℝ) ^ (1 : ℤ) = -1
    norm_num
  have hb := abs_φ_le (μ * μ ^ n - μ ^ n)
  rw [map_sub, map_mul, map_pow, hμ, show (-1 : ℝ) * (-1)^n - (-1)^n = -2 * (-1)^n by ring,
    abs_mul, abs_pow] at hb
  norm_num at hb
  change l1 (μ * μ ^ n - μ ^ n) < 1 at hsmall
  linarith
