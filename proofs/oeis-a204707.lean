import OMAStatements.S_oeis_a204707
import Mathlib.Tactic


namespace OMA.P_oeis_a204707

open OMA.S_oeis_a204707
open scoped BigOperators

private def adj (r1 r2 : Bool × Bool × Bool) : Bool :=
  decide (blockPerm r1.1 r1.2.1 r2.1 r2.2.1 = 1 ∧ blockPerm r1.2.1 r1.2.2 r2.2.1 r2.2.2 = 1)

private def qe (v : Bool × Bool × Bool → ℤ) (r2 : Bool × Bool × Bool) : ℤ :=
  ∑ r1 : Bool × Bool × Bool, if adj r1 r2 then v r1 else 0

private def q8 (n : ℕ) (A : Fin (n + 1) × Fin 3 → Bool) : Prop :=
  ∀ (i : Fin n) (j : Fin 2),
    blockPerm (A (⟨i.1, by omega⟩, ⟨j.1, by omega⟩))
      (A (⟨i.1, by omega⟩, ⟨j.1 + 1, by omega⟩))
      (A (⟨i.1 + 1, by omega⟩, ⟨j.1, by omega⟩))
      (A (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩)) = 1

private instance (n : ℕ) (A : Fin (n + 1) × Fin 3 → Bool) : Decidable (q8 n A) := by
  unfold q8; infer_instance

private def q1 (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun A : Fin (n + 1) × Fin 3 → Bool => q8 n A)).card

private lemma qd (a b c d : Bool) : blockPerm a b c d ≤ 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private lemma q3 (a b c d : Bool) :
    blockPerm a b c d = 2 ↔ a = true ∧ b = true ∧ c = true ∧ d = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

open scoped Classical in
private lemma q0 (n : ℕ) (hn : 1 ≤ n) :
    A204707 n = 1 + q1 n := by
  unfold A204707 q1
  set S1 := Finset.univ.filter (fun A : Fin (n + 1) × Fin 3 → Bool => q8 n A)
  set allTrue : Fin (n + 1) × Fin 3 → Bool := fun _ => true
  have hS_eq :
      (Finset.univ.filter (fun A : Fin (n + 1) × Fin 3 → Bool =>
        ∃ p : ℕ, p ≠ 0 ∧
          ∀ (i : Fin n) (j : Fin 2),
            blockPerm (A (⟨i.1, by omega⟩, ⟨j.1, by omega⟩))
              (A (⟨i.1, by omega⟩, ⟨j.1 + 1, by omega⟩))
              (A (⟨i.1 + 1, by omega⟩, ⟨j.1, by omega⟩))
              (A (⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩)) = p)) = insert allTrue S1 := by
    ext A
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, q8]
    constructor
    · rintro ⟨p, hp0, hA⟩
      have hle : p ≤ 2 := by
        have h0 := hA ⟨0, by omega⟩ ⟨0, by omega⟩
        rw [← h0]; exact qd _ _ _ _
      have hp12 : p = 1 ∨ p = 2 := by omega
      rcases hp12 with rfl | rfl
      · exact Or.inr hA
      · left
        funext ⟨x, y⟩
        by_cases hx : x.1 < n
        · by_cases hy : y.1 < 2
          · have h := (q3 _ _ _ _).mp (hA ⟨x.1, hx⟩ ⟨y.1, hy⟩)
            exact h.1
          · have hy2 : y = ⟨2, by omega⟩ := Fin.ext (by have := y.isLt; dsimp; omega)
            rw [hy2]
            have h := (q3 _ _ _ _).mp (hA ⟨x.1, hx⟩ ⟨1, by omega⟩)
            exact h.2.1
        · have hx1 : x = ⟨n, by omega⟩ := Fin.ext (by have := x.isLt; dsimp; omega)
          rw [hx1]
          by_cases hy : y.1 < 2
          · have h := (q3 _ _ _ _).mp (hA ⟨n - 1, by omega⟩ ⟨y.1, hy⟩)
            have hidx : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            simpa [hidx] using h.2.2.1
          · have hy2 : y = ⟨2, by omega⟩ := Fin.ext (by have := y.isLt; dsimp; omega)
            rw [hy2]
            have h := (q3 _ _ _ _).mp (hA ⟨n - 1, by omega⟩ ⟨1, by omega⟩)
            have hidx : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            simpa [hidx] using h.2.2.2
    · rintro (rfl | h1)
      · exact ⟨2, by omega, fun i j => by simp [allTrue, blockPerm]⟩
      · exact ⟨1, by omega, h1⟩
  have hnotmem : allTrue ∉ S1 := by
    rw [Finset.mem_filter]
    rintro ⟨_, h⟩
    have h0 := h ⟨0, by omega⟩ ⟨0, by omega⟩
    simp [allTrue, blockPerm] at h0
  have hcard_eq := congrArg Finset.card hS_eq
  rw [hcard_eq, Finset.card_insert_of_notMem hnotmem]
  omega

private abbrev Row := Bool × Bool × Bool

private def ql : (Fin 3 → Bool) ≃ Row where
  toFun f := (f 0, f 1, f 2)
  invFun r j := ![r.1, r.2.1, r.2.2] j
  left_inv f := by funext j; fin_cases j <;> rfl
  right_inv r := rfl

private abbrev Walk {n : ℕ} (x : Fin (n + 1) → Row) : Prop :=
  ∀ i : Fin n, adj (x i.castSucc) (x i.succ) = true

private lemma qj (n : ℕ) (r : Row) (y : Fin (n + 1) → Row) :
    Walk (Fin.cons r y) ↔ adj r (y 0) = true ∧ Walk y := by
  simp only [Walk, Fin.forall_fin_succ, Fin.castSucc_zero, Fin.cons_zero,
    ← Fin.succ_castSucc, Fin.cons_succ]

private def q5 (n : ℕ) (r : Row) : ℤ :=
  ∑ y : Fin n → Row, if Walk (Fin.cons r y) then 1 else 0

private lemma q7 (n : ℕ) :
    (q1 n : ℤ) = ∑ r : Row, q5 n r := by
  simp only [q1, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  let e := (Equiv.curry (Fin (n + 1)) (Fin 3) Bool).trans (Equiv.piCongrRight fun _ => ql)
  calc
    (∑ x : Fin (n + 1) × Fin 3 → Bool, if q8 n x then (1 : ℤ) else 0) =
        ∑ y : Fin (n + 1) → Row, if Walk y then 1 else 0 := by
      refine Fintype.sum_equiv e _ _ fun A => ite_cond_congr (propext ?_)
      simp only [q8, Walk, Fin.forall_fin_two, adj, decide_eq_true_eq]
      rfl
    _ = _ := by
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Row)).sum_comp, Fintype.sum_prod_type]
      rfl

private lemma qf (r : Row) : q5 0 r = 1 := by
  simp [q5, Walk]

private lemma qm : ∀ r t : Row, adj r t = adj t r := by decide

private lemma qa (n : ℕ) (r : Row) :
    q5 (n + 1) r = qe (q5 n) r := by
  unfold q5 qe
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Row)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (∑ y : Fin n → Row, if Walk (Fin.cons r (Fin.cons t y)) then 1 else 0) = _
  simp only [qj, Fin.cons_zero, qm r t]
  by_cases h : adj t r = true
  · simp only [h, true_and, ite_true]
  · simp only [h, Bool.false_eq_true, false_and, ite_false, Finset.sum_const_zero]

private def q4 (u v : ℤ) (r : Bool × Bool × Bool) : ℤ :=
  if r.2.1 then v else if r.1 && r.2.2 then u else 0

private lemma qi (u v : ℤ) (r : Bool × Bool × Bool) :
    qe (q4 u v) r = q4 (4 * v) (u + v) r := by
  simp only [qe, Fintype.sum_prod_type, Fintype.sum_bool]
  rcases r with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;>
    simp [adj, blockPerm, q4] <;> ring

private lemma qk (u v : ℤ) : (∑ r : Bool × Bool × Bool, q4 u v r) = u + 4 * v := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [q4]
  ring

private def qb : ℕ → ℤ × ℤ
  | 0 => (4, 2)
  | m + 1 => let c := qb m; (4 * c.2, c.1 + c.2)

private lemma qc (m : ℕ) :
    q5 (m + 1) = q4 (qb m).1 (qb m).2 := by
  induction m with
  | zero =>
    funext r
    rw [qa, funext qf]
    revert r
    decide
  | succ m ih =>
    funext r
    rw [qa, ih, qi]
    rfl

private lemma q2 (m : ℕ) :
    (q1 (m + 1) : ℤ) = (qb m).1 + 4 * (qb m).2 := by
  rw [q7, qc, qk]

private lemma q6 (m : ℕ) :
    (q1 (m + 3) : ℤ) = q1 (m + 2) + 4 * q1 (m + 1) := by
  rw [q2 (m + 2), q2 (m + 1), q2 m]
  simp only [qb]
  ring

private lemma q9 : q1 1 = 12 ∧ q1 2 = 32 ∧ q1 3 = 80 := by
  have h1 := q2 0
  have h2 := q2 1
  have h3 := q2 2
  norm_num [qb] at h1 h2 h3
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

private lemma qg : A204707 1 = 13 ∧ A204707 2 = 33 ∧ A204707 3 = 81 := by
  obtain ⟨h1, h2, h3⟩ := q9
  rw [q0 1 (by omega), q0 2 (by omega),
    q0 3 (by omega), h1, h2, h3]
  exact ⟨rfl, rfl, rfl⟩

private lemma qh (m : ℕ) :
    (A204707 (m + 4) : ℤ) =
      2 * A204707 (m + 3) + 3 * A204707 (m + 2) - 4 * A204707 (m + 1) := by
  have h (k : ℕ) : (A204707 (k + 1) : ℤ) = 1 + q1 (k + 1) := by
    exact_mod_cast q0 (k + 1) (by omega)
  rw [h (m + 3), h (m + 2), h (m + 1), h m]
  linarith [q6 m, q6 (m + 1)]

private lemma A204707_gf :
    (1 - PowerSeries.X) * (1 - PowerSeries.X - 4 * PowerSeries.X ^ 2) *
      PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (A204707 n : ℤ)) =
      PowerSeries.X * (13 + 7 * PowerSeries.X - 24 * PowerSeries.X ^ 2) := by
  set F : PowerSeries ℤ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (A204707 n : ℤ))
  have hlhs : (1 - PowerSeries.X) * (1 - PowerSeries.X - 4 * PowerSeries.X ^ 2) * F =
      F - PowerSeries.C 2 * (PowerSeries.X ^ 1 * F) -
        PowerSeries.C 3 * (PowerSeries.X ^ 2 * F) + PowerSeries.C 4 * (PowerSeries.X ^ 3 * F) := by
    simp only [map_ofNat]
    ring
  have hrhs : (PowerSeries.X : PowerSeries ℤ) *
        (13 + 7 * PowerSeries.X - 24 * PowerSeries.X ^ 2) =
      PowerSeries.C 13 * PowerSeries.X + PowerSeries.C 7 * PowerSeries.X ^ 2 -
      PowerSeries.C 24 * PowerSeries.X ^ 3 := by
    simp only [map_ofNat]
    ring
  rw [hlhs, hrhs]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X]
  obtain ⟨h1, h2, h3⟩ := qg
  by_cases hn3 : n ≤ 3
  · interval_cases n <;> simp [F, h1, h2, h3]
  · have whenTrue {p : Prop} [Decidable p] {x y : ℤ} (h : p) :
        (if p then x else y) = x := by simp [h]
    have whenFalse {p : Prop} [Decidable p] {x y : ℤ} (h : ¬ p) :
        (if p then x else y) = y := by simp [h]
    simp (disch := omega) only [F, PowerSeries.coeff_mk, whenTrue, whenFalse,
      mul_zero, sub_zero, add_zero]
    have hrec := qh (n - 4)
    simp only [show n - 4 + 4 = n by omega, show n - 4 + 3 = n - 1 by omega,
      show n - 4 + 2 = n - 2 by omega, show n - 4 + 1 = n - 3 by omega] at hrec
    linarith

private lemma A204707_binet (n : ℕ) (hn : 1 ≤ n) :
    (A204707 n : ℝ) =
      1 + ((2 : ℝ) ^ (-1 - (n : ℤ)) *
        ((1 - Real.sqrt 17) ^ n * (-19 + 5 * Real.sqrt 17) +
         (1 + Real.sqrt 17) ^ n * (19 + 5 * Real.sqrt 17))) / Real.sqrt 17 := by
  have hs_pos : (0 : ℝ) < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  set s := Real.sqrt 17
  set r1 : ℝ := (1 + s) / 2
  set r2 : ℝ := (1 - s) / 2
  have hA : (A204707 n : ℝ) = 1 + (q1 n : ℝ) := by
    exact_mod_cast q0 n hn
  rw [hA]
  congr 1
  have hbinet_eq : ∀ k : ℕ,
      ((2 : ℝ) ^ (-1 - (k : ℤ)) *
        ((1 - s) ^ k * (-19 + 5 * s) + (1 + s) ^ k * (19 + 5 * s))) / s =
      ((-19 + 5 * s) * r2 ^ k + (19 + 5 * s) * r1 ^ k) / (2 * s) := by
    intro k
    have hpow : (2 : ℝ) ^ (-1 - (k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ / 2 := by
      rw [show (-1 : ℤ) - (k : ℤ) = -(k : ℤ) + (-1) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        zpow_neg, zpow_natCast]
      norm_num; ring
    have hr1k : r1 ^ k = (1 + s) ^ k * ((2 : ℝ) ^ k)⁻¹ := by
      simp only [r1, div_eq_mul_inv, mul_pow, inv_pow]
    have hr2k : r2 ^ k = (1 - s) ^ k * ((2 : ℝ) ^ k)⁻¹ := by
      simp only [r2, div_eq_mul_inv, mul_pow, inv_pow]
    rw [hpow, hr1k, hr2k]; ring
  rw [hbinet_eq n]
  suffices h : ∀ k : ℕ,
      (q1 (k + 1) : ℝ) * (2 * s) =
        (-19 + 5 * s) * r2 ^ (k + 1) + (19 + 5 * s) * r1 ^ (k + 1) by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [eq_div_iff (by positivity : (2 : ℝ) * s ≠ 0)]
    exact h k
  have hr1_sq : r1 ^ 2 = r1 + 4 := by
    have : r1 ^ 2 - (r1 + 4) = (s ^ 2 - 17) / 4 := by simp only [r1]; ring
    linarith [this, hs]
  have hr2_sq : r2 ^ 2 = r2 + 4 := by
    have : r2 ^ 2 - (r2 + 4) = (s ^ 2 - 17) / 4 := by simp only [r2]; ring
    linarith [this, hs]
  have root_rec (r : ℝ) (hr : r ^ 2 = r + 4) (m : ℕ) :
      r ^ (m + 3) = r ^ (m + 2) + 4 * r ^ (m + 1) := by
    calc
      _ = r ^ 2 * r ^ (m + 1) := by ring
      _ = (r + 4) * r ^ (m + 1) := by rw [hr]
      _ = _ := by ring
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨h1, h2, _⟩ := q9
    rcases k with _ | _ | m
    · rw [show (0 : ℕ) + 1 = 1 by rfl, h1]
      have : (-19 + 5 * s) * r2 ^ 1 + (19 + 5 * s) * r1 ^ 1 - (12 : ℝ) * (2 * s) = 0 := by
        simp only [r1, r2, pow_one]; ring
      norm_num; linarith
    · rw [show (1 : ℕ) + 1 = 2 by rfl, h2]
      have : (-19 + 5 * s) * r2 ^ 2 + (19 + 5 * s) * r1 ^ 2 - (32 : ℝ) * (2 * s) =
          (5 * (s ^ 2 - 17) / 2) * s := by
        simp only [r1, r2]; ring
      norm_num
      have h0 : (5 * (s ^ 2 - 17) / 2) * s = 0 := by rw [hs]; ring
      linarith
    · have hrec : (q1 (m + 3) : ℝ) = q1 (m + 2) + 4 * q1 (m + 1) := by
        exact_mod_cast q6 m
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      rw [show m + 2 + 1 = m + 3 by omega, hrec, root_rec r1 hr1_sq, root_rec r2 hr2_sq]
      rw [show m + 1 + 1 = m + 2 by omega] at ih1
      linarith

end OMA.P_oeis_a204707

theorem OMA.solution : type_of% @OMA.S_oeis_a204707.main :=
  ⟨OMA.P_oeis_a204707.A204707_gf, OMA.P_oeis_a204707.A204707_binet⟩
