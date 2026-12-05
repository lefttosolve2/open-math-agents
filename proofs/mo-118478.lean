import OMAStatements.S_mo_118478
import Mathlib
open OMA.S_mo_118478
namespace OMAAux_S_mo_118478
open Fin.NatCast
theorem main_aux :
    ∀ n : ℕ,
      {s : Set ℂ | ∃ d : Fin (n + 1) → ℂ, (∀ i, ‖d i‖ = 1) ∧
          s = spec (Matrix.diagonal d * cyc n)} =
        {s : Set ℂ | ∃ a w : ℂ, ‖a‖ = 1 ∧ IsPrimitiveRoot w (n + 1) ∧
          s = {z | ∃ k ∈ Finset.Icc 1 (n + 1), z = w ^ k * a}}  := by
  intro n
  have spec_eq : ∀ d : Fin (n + 1) → ℂ, (∀ i, ‖d i‖ = 1) →
      spec (Matrix.diagonal d * cyc n) = {z | z ^ (n + 1) = ∏ i, d i} := by
    intro d hd
    have d0 : ∀ i, d i ≠ 0 := fun i h => by
      have := hd i
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have P0 : (∏ i, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => d0 i
    have act : ∀ (v : Fin (n + 1) → ℂ) i, (Matrix.diagonal d * cyc n).mulVec v i = d i * v (i - 1) := by
      intro v i
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
      congr 1
      show ∑ j, (if i = j + 1 then (1 : ℂ) else 0) * v j = v (i - 1)
      have : ∀ j : Fin (n + 1), (i = j + 1) ↔ j = i - 1 := fun j => by
        rw [eq_sub_iff_add_eq]
        exact eq_comm
      simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have shift : ∀ f : Fin (n + 1) → ℂ, ∏ i, f (i - 1) = ∏ i, f i := fun f =>
      Equiv.prod_comp (Equiv.subRight (1 : Fin (n + 1))) f
    ext z
    constructor
    · rintro ⟨v, v0, h⟩
      have eq : ∀ i, d i * v (i - 1) = z * v i := by
        intro i
        have := congrFun h i
        rw [act] at this
        simpa using this
      have back : ∀ i, v i = 0 → v (i - 1) = 0 := by
        intro i hi
        have := eq i
        rw [hi, mul_zero] at this
        exact (mul_eq_zero.mp this).resolve_left (d0 i)
      have nz : ∀ i, v i ≠ 0 := by
        intro i hi
        refine v0 (funext fun j => ?_)
        have step : ∀ k : ℕ, v (i - (k : Fin (n + 1))) = 0 := by
          intro k
          induction k with
          | zero => simpa using hi
          | succ k ih =>
            have := back _ ih
            rwa [Nat.cast_succ, ← sub_sub]
        have := step (i - j).val
        rwa [Fin.cast_val_eq_self, sub_sub_cancel] at this
      have V0 : (∏ i, v i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nz i
      have h1 := Finset.prod_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n + 1)))) => eq i)
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, shift, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] at h1
      exact (mul_right_cancel₀ V0 h1).symm
    · intro hz
      have hz' : z ^ (n + 1) = ∏ i, d i := hz
      have z0 : z ≠ 0 := by
        intro h
        rw [h, zero_pow (Nat.succ_ne_zero n)] at hz'
        exact P0 hz'.symm
      let v : Fin (n + 1) → ℂ := fun i => ∏ k ∈ Finset.Iic i, (d k / z)
      have vne : v 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => div_ne_zero (d0 k) z0
      refine ⟨v, fun h => vne (congrFun h 0), funext fun i => ?_⟩
      rw [act, Pi.smul_apply, smul_eq_mul]
      have last : v (Fin.last n) = 1 := by
        have : Finset.Iic (Fin.last n) = Finset.univ := by
          ext k
          simp [Fin.le_last]
        simp only [v, this]
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hz', div_self (pow_ne_zero _ z0)]
      induction i using Fin.cases with
      | zero =>
        have e1 : (0 : Fin (n + 1)) - 1 = Fin.last n := by
          rw [sub_eq_iff_eq_add, Fin.last_add_one]
        have e2 : Finset.Iic (0 : Fin (n + 1)) = {0} := by
          ext k
          simp
        rw [e1, last, mul_one]
        simp only [v, e2, Finset.prod_singleton]
        rw [mul_div_cancel₀ _ z0]
      | succ i =>
        have e1 : i.succ - 1 = i.castSucc := by
          rw [sub_eq_iff_eq_add, Fin.coeSucc_eq_succ]
        have e2 : Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) := by
          ext k
          simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
          omega
        have ni : i.succ ∉ Finset.Iic i.castSucc := by
          rw [Finset.mem_Iic, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
          omega
        have : v i.succ = d i.succ / z * v i.castSucc := by
          simp only [v]
          rw [e2, Finset.prod_insert ni]
        rw [e1, this, ← mul_assoc, mul_div_cancel₀ _ z0]
  have roots : ∀ a w : ℂ, a ≠ 0 → IsPrimitiveRoot w (n + 1) →
      {z : ℂ | ∃ k ∈ Finset.Icc 1 (n + 1), z = w ^ k * a} = {z | z ^ (n + 1) = a ^ (n + 1)} := by
    intro a w a0 hw
    ext z
    constructor
    · rintro ⟨k, _, rfl⟩
      show (w ^ k * a) ^ (n + 1) = a ^ (n + 1)
      rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, hw.pow_eq_one, one_pow, one_mul]
    · intro hz
      have hz' : z ^ (n + 1) = a ^ (n + 1) := hz
      have : (z / a) ^ (n + 1) = 1 := by rw [div_pow, hz', div_self (pow_ne_zero _ a0)]
      obtain ⟨i, hi, e⟩ := hw.eq_pow_of_pow_eq_one this
      have ez : z = w ^ i * a := by rw [e, div_mul_cancel₀ _ a0]
      rcases Nat.eq_zero_or_pos i with h | h
      · refine ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
        rw [ez, h, pow_zero, hw.pow_eq_one]
      · exact ⟨i, Finset.mem_Icc.mpr ⟨h, hi.le⟩, ez⟩
  have prim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ))) (n + 1) :=
    Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)
  have unit : ∀ z : ℂ, z ≠ 0 → ‖z ^ (n + 1)‖ = 1 → ‖z‖ = 1 := by
    intro z _ h
    rw [norm_pow] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (Nat.succ_ne_zero n)).mp h
  ext s
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (∏ i, d i) (Nat.succ_pos n)
    have P1 : ‖∏ i, d i‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun i _ => hd i
    have a0 : a ≠ 0 := by
      intro h
      rw [h, zero_pow (Nat.succ_ne_zero n)] at ha
      rw [← ha, norm_zero] at P1
      exact zero_ne_one P1
    refine ⟨a, _, unit a a0 (by rw [ha]; exact P1), prim, ?_⟩
    rw [spec_eq d hd, roots a _ a0 prim, ha]
  · rintro ⟨a, w, ha, hw, rfl⟩
    have a0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    let d : Fin (n + 1) → ℂ := Pi.mulSingle 0 (a ^ (n + 1))
    have hd : ∀ i, ‖d i‖ = 1 := by
      intro i
      rcases eq_or_ne i 0 with h | h
      · simp only [d, h, Pi.mulSingle_eq_same]
        rw [norm_pow, ha, one_pow]
      · simp only [d, Pi.mulSingle_eq_of_ne h, norm_one]
    refine ⟨d, hd, ?_⟩
    have P : ∏ i, d i = a ^ (n + 1) := by
      simp only [d]
      rw [Finset.prod_pi_mulSingle' (0 : Fin (n + 1)), if_pos (Finset.mem_univ _)]
    rw [spec_eq d hd, roots a w a0 hw, P]
end OMAAux_S_mo_118478

theorem OMA.solution : type_of% @OMA.S_mo_118478.main := by exact @OMAAux_S_mo_118478.main_aux
