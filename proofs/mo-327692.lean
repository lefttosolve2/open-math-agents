import OMAStatements.S_mo_327692
import Mathlib

namespace OMA.P_mo_327692
open OMA.S_mo_327692 DihedralGroup

def cnt (N : ℕ) (g : DihedralGroup 3) : ℕ :=
  (Finset.univ.filter fun w : Fin N → Fin 2 => (List.ofFn fun i => gen (w i)).prod = g).card

theorem hiff (a : Fin 2) (p g : DihedralGroup 3) : (gen a * p = g) = (p = gen a * g) := by
  apply propext
  rw [show gen a * g = (gen a)⁻¹ * g by rw [gen, inv_sr]]
  exact eq_inv_mul_iff_mul_eq.symm

theorem cnt_succ (N : ℕ) (g : DihedralGroup 3) :
    cnt (N + 1) g = cnt N (gen 0 * g) + cnt N (gen 1 * g) := by
  classical
  unfold cnt
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Fin 2)).sum_comp]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro w _ <;>
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.prod_cons, hiff]

def A0 : DihedralGroup 3 → ℚ
  | r _ => 1 / 3
  | sr _ => 0
def B0 : DihedralGroup 3 → ℚ
  | r i => if i = 0 then 2 / 3 else -1 / 3
  | sr _ => 0
def A1 : DihedralGroup 3 → ℚ
  | r _ => 0
  | sr _ => 2 / 3
def B1 : DihedralGroup 3 → ℚ
  | r _ => 0
  | sr i => if i = 2 then -2 / 3 else 1 / 3

theorem stepA0 : ∀ g : DihedralGroup 3, A0 (gen 0 * g) + A0 (gen 1 * g) = A1 g := by decide +kernel
theorem stepB0 : ∀ g : DihedralGroup 3, B0 (gen 0 * g) + B0 (gen 1 * g) = B1 g := by decide +kernel
theorem stepA1 : ∀ g : DihedralGroup 3, A1 (gen 0 * g) + A1 (gen 1 * g) = 4 * A0 g := by decide +kernel
theorem stepB1 : ∀ g : DihedralGroup 3, B1 (gen 0 * g) + B1 (gen 1 * g) = B0 g := by decide +kernel
theorem base : ∀ g : DihedralGroup 3, (cnt 0 g : ℚ) = A0 g + B0 g := by decide +kernel

theorem closed (M : ℕ) :
    (∀ g, (cnt (2 * M) g : ℚ) = A0 g * 4 ^ M + B0 g) ∧
    (∀ g, (cnt (2 * M + 1) g : ℚ) = A1 g * 4 ^ M + B1 g) := by
  induction M with
  | zero =>
    have h0 : ∀ g, (cnt (2 * 0) g : ℚ) = A0 g * 4 ^ 0 + B0 g := by
      intro g; rw [pow_zero, mul_one]; exact base g
    refine ⟨h0, fun g => ?_⟩
    rw [cnt_succ]; push_cast
    rw [h0, h0]
    linear_combination (stepA0 g) + (stepB0 g)
  | succ M ih =>
    have h0 : ∀ g, (cnt (2 * (M + 1)) g : ℚ) = A0 g * 4 ^ (M + 1) + B0 g := by
      intro g
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by ring, cnt_succ]; push_cast
      rw [ih.2, ih.2, pow_succ]
      linear_combination (4 : ℚ) ^ M * (stepA1 g) + (stepB1 g)
    refine ⟨h0, fun g => ?_⟩
    rw [cnt_succ]; push_cast
    rw [h0, h0]
    linear_combination (4 : ℚ) ^ (M + 1) * (stepA0 g) + (stepB0 g)

theorem inv1 : (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ =
    PowerSeries.mk (fun n => if Even n then (1 : ℚ) else 0) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  rcases n with _ | _ | n
  · simp
  · simp
  · simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rw [if_pos (show 2 ≤ n + 1 + 1 by omega), if_neg (show n + 1 + 1 ≠ 0 by omega),
      show n + 1 + 1 - 2 = n by omega]
    have : Even (n + 1 + 1) ↔ Even n := by
      rw [show n + 1 + 1 = n + 2 by ring, Nat.even_add]; simp
    by_cases h : Even n
    · rw [if_pos (this.mpr h), if_pos h]; ring
    · rw [if_neg (fun h' => h (this.mp h')), if_neg h]; ring

theorem inv2 : (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ =
    PowerSeries.mk (fun n => if Even n then (4 : ℚ) ^ (n / 2) else 0) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  ext n
  rw [show (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ) from (map_ofNat _ 4).symm]
  rw [mul_sub, mul_one, map_sub, mul_left_comm, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow']
  rcases n with _ | _ | n
  · simp
  · simp
  · simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rw [if_pos (show 2 ≤ n + 1 + 1 by omega), if_neg (show n + 1 + 1 ≠ 0 by omega),
      show n + 1 + 1 - 2 = n by omega]
    have : Even (n + 1 + 1) ↔ Even n := by
      rw [show n + 1 + 1 = n + 2 by ring, Nat.even_add]; simp
    have e2 : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
    by_cases h : Even n
    · rw [if_pos (this.mpr h), if_pos h, e2, pow_succ]; ring
    · rw [if_neg (fun h' => h (this.mp h')), if_neg h]; ring

end OMA.P_mo_327692

open OMA.S_mo_327692 OMA.P_mo_327692 in
theorem OMA.solution : type_of% @OMA.S_mo_327692.main := by
  rw [inv1, inv2]
  ext N
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_add,
    show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from (map_ofNat _ 2).symm,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  change (cnt N 1 : ℚ) = _
  obtain ⟨M, rfl | rfl⟩ := Nat.even_or_odd' N
  · rw [(closed M).1]
    have : Even (2 * M) := even_two_mul M
    simp only [this, if_true]
    rw [show 2 * M / 2 = M by omega]
    rw [DihedralGroup.one_def]
    simp [A0, B0]
    ring
  · rw [(closed M).2]
    have : ¬ Even (2 * M + 1) := by simp [Nat.even_add_one]
    simp only [this, if_false]
    rw [DihedralGroup.one_def]
    simp [A1, B1]
