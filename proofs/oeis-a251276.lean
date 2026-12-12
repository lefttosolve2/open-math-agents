import OMAStatements.S_oeis_a251276
import Mathlib.Tactic

namespace OMA.P_oeis_a251276

open OMA.S_oeis_a251276

private abbrev Row := Fin 4 × Fin 4

private def S (v : Row → ℤ) (r : Row) : ℤ :=
  ∑ q : Row, if validBlock q.1 q.2 r.1 r.2 then v q else 0

private lemma S_lin (a b : ℤ) (u v : Row → ℤ) (r : Row) :
    S (fun x => a * u x - b * v x) r = a * S u r - b * S v r := by
  simp only [S, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

private def V (n : ℕ) (A : Fin (n + 1) × Fin 2 → Fin 4) : Prop :=
  ∀ i : Fin n, validBlock (A (⟨i.1, by omega⟩, 0)) (A (⟨i.1, by omega⟩, 1))
    (A (⟨i.1 + 1, by omega⟩, 0)) (A (⟨i.1 + 1, by omega⟩, 1))

private instance (n : ℕ) (A : Fin (n + 1) × Fin 2 → Fin 4) : Decidable (V n A) := by
  unfold V; infer_instance

private def last (n : ℕ) (A : Fin (n + 1) × Fin 2 → Fin 4) : Row :=
  (A (⟨n, by omega⟩, 0), A (⟨n, by omega⟩, 1))

private def R (n : ℕ) (r : Row) : ℤ :=
  ∑ A : Fin (n + 1) × Fin 2 → Fin 4, if V n A ∧ last n A = r then 1 else 0

private lemma sum_R (n : ℕ) : (A251276 n : ℤ) = ∑ r, R n r := by
  change ((Finset.univ.filter (V n)).card : ℤ) = ∑ r, R n r
  unfold R; rw [Finset.sum_comm, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : V n A <;> simp [h]

private lemma R0 : R 0 = fun _ => 1 := by
  funext r; unfold R V last
  rw [Finset.sum_eq_single (fun p : Fin 1 × Fin 2 => if p.2 = 0 then r.1 else r.2)]
  · simp
  · intro A _ h; rw [if_neg]; rintro ⟨_, hr⟩; apply h; funext ⟨i, j⟩
    fin_cases i; fin_cases j <;> simp [← hr]
  · simp

private lemma R_succ (n : ℕ) : R (n + 1) = S (R n) := by
  funext r
  let e : (Fin (n + 2) × Fin 2 → Fin 4) ≃ (Fin (n + 1) × Fin 2 → Fin 4) × Row :=
    { toFun := fun A => (fun p => A (⟨p.1.1, by omega⟩, p.2), last (n + 1) A)
      invFun := fun ⟨A, q⟩ p =>
        if h : p.1.1 < n + 1 then A (⟨p.1.1, h⟩, p.2) else if p.2 = 0 then q.1 else q.2
      left_inv := fun A => by
        funext ⟨i, j⟩; by_cases h : i.1 < n + 1
        · simp [h]
        · have hi : i = ⟨n + 1, Nat.lt_succ_self _⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          subst hi; fin_cases j <;> simp [last]
      right_inv := fun ⟨A, q⟩ => Prod.ext (by funext ⟨i, j⟩; simp [i.isLt]) (by simp [last]) }
  unfold R S
  rw [Fintype.sum_equiv e _ (fun p =>
      if V n p.1 ∧ validBlock (last n p.1).1 (last n p.1).2 p.2.1 p.2.2 ∧ p.2 = r then 1 else 0)]
  · rw [Fintype.sum_prod_type]
    trans ∑ A, if V n A ∧ validBlock (last n A).1 (last n A).2 r.1 r.2 then (1 : ℤ) else 0
    · refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_eq_single r] <;> simp (config := { contextual := true })
    · symm
      trans ∑ q, ∑ A, if (V n A ∧ last n A = q) ∧ validBlock q.1 q.2 r.1 r.2 then (1 : ℤ) else 0
      · refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h : validBlock q.1 q.2 r.1 r.2 <;> simp [h]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.sum_eq_single (last n A)]
        · simp
        · intro q _ hq; simp [Ne.symm hq]
        · simp
  · intro A; congr 1; simp only [e, Equiv.coe_fn_mk, V, last, eq_iff_iff]
    constructor
    · rintro ⟨hA, hr⟩; exact ⟨fun i => hA ⟨i.1, by omega⟩, hA ⟨n, by omega⟩, hr⟩
    · rintro ⟨hA, hl, hr⟩; refine ⟨fun i => ?_, hr⟩
      by_cases hi : i.1 < n
      · exact hA ⟨i.1, hi⟩
      · have hieq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        subst hieq; exact hl

private lemma R_rec : ∀ m r, R (m + 2) r = 16 * R (m + 1) r - 26 * R m r
  | 0, r => by rw [R_succ 1, R_succ 0, R0]; revert r; decide
  | m + 1, r => by
    conv_lhs =>
      rw [R_succ (m + 2), show R (m + 2) = fun q => 16 * R (m + 1) q - 26 * R m q from funext (R_rec m),
        S_lin, ← R_succ (m + 1), ← R_succ m]

private lemma A_rec (m : ℕ) : (A251276 (m + 3) : ℤ) = 16 * A251276 (m + 2) - 26 * A251276 (m + 1) := by
  simp only [sum_R, show m + 3 = m + 1 + 2 by omega, show m + 2 = m + 1 + 1 by omega, R_rec,
    Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma A_1 : (A251276 1 : ℤ) = 230 := by rw [sum_R, R_succ 0, R0]; decide
private lemma A_2 : (A251276 2 : ℤ) = 3264 := by rw [sum_R, R_succ 1, R_succ 0, R0]; decide

private lemma gf :
    (1 - 16 * PowerSeries.X + 26 * PowerSeries.X ^ 2) *
      PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (A251276 n : ℤ)) =
      2 * PowerSeries.X * (115 - 208 * PowerSeries.X) := by
  set F : PowerSeries ℤ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (A251276 n : ℤ))
  have hL : (1 - 16 * PowerSeries.X + 26 * PowerSeries.X ^ 2) * F =
      F - PowerSeries.C 16 * (PowerSeries.X * F) + PowerSeries.C 26 * (PowerSeries.X * (PowerSeries.X * F)) := by
    change _ = F - 16 * (PowerSeries.X * F) + 26 * (PowerSeries.X * (PowerSeries.X * F)); ring
  have hR : 2 * (PowerSeries.X : PowerSeries ℤ) * (115 - 208 * PowerSeries.X) =
      PowerSeries.C 230 * PowerSeries.X - PowerSeries.C 416 * PowerSeries.X ^ 2 := by
    change _ = 230 * PowerSeries.X - 416 * PowerSeries.X ^ 2; ring
  rw [hL, hR]; ext n
  rcases n with _ | _ | _ | m
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow, F, PowerSeries.coeff_mk]; simp
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, F,
      PowerSeries.coeff_mk]; simp [A_1]
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow, F, PowerSeries.coeff_mk]; simp [A_1, A_2]
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow, F, PowerSeries.coeff_mk]
    have := A_rec m
    simp only [Nat.succ_ne_zero, ↓reduceIte, show m + 3 ≠ 1 by omega, show m + 3 ≠ 2 by omega]
    linarith

private lemma binet (n : ℕ) (hn : 1 ≤ n) :
    (A251276 n : ℝ) =
      ((8 - Real.sqrt 38) ^ n * (-51 + 8 * Real.sqrt 38) +
       (8 + Real.sqrt 38) ^ n * (51 + 8 * Real.sqrt 38)) / Real.sqrt 38 := by
  have hs : Real.sqrt 38 ^ 2 = 38 := Real.sq_sqrt (by norm_num)
  set s := Real.sqrt 38
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  rw [eq_div_iff (Real.sqrt_pos.mpr (by norm_num)).ne']
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | m
    · have : (A251276 1 : ℝ) = 230 := by exact_mod_cast A_1
      rw [show 0 + 1 = 1 from rfl, this]; ring
    · have : (A251276 2 : ℝ) = 3264 := by exact_mod_cast A_2
      rw [show 1 + 1 = 2 from rfl, this]; linear_combination -16 * s * hs
    · have hrec : (A251276 (m + 3) : ℝ) = 16 * A251276 (m + 2) - 26 * A251276 (m + 1) := by
        exact_mod_cast A_rec m
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      linear_combination hrec * s + 16 * ih1 - 26 * ih0 -
        ((8 - s) ^ (m + 1) * (-51 + 8 * s) + (8 + s) ^ (m + 1) * (51 + 8 * s)) * hs

end OMA.P_oeis_a251276

theorem OMA.solution : type_of% @OMA.S_oeis_a251276.main :=
  ⟨OMA.P_oeis_a251276.gf, OMA.P_oeis_a251276.binet⟩
