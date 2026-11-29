import OMAStatements.S_oeis_a207020
import Mathlib

/-!
# Proof of A207020

We prove the empirical closed form, linear recurrence, and generating function for OEIS A207020
(`OMA.S_oeis_a207020.main`).

Key observation: `TriOK u v w` forbids `(0, 0, 1)` and `(1, 0, 1)` in each column `j : Fin 4`,
which does not depend on `u` and holds iff `∀ j, w j ≤ v j`. Thus for `n ≥ 2`, row `0` is an
independent valid row (9 choices) and rows `1 .. n - 1` form a weakly decreasing chain in the
9-element poset of valid rows. Explicit degree-at-most-3 polynomials give the DP counts by
induction, yielding `a n = 6 * n^3 + (27/2) * n^2 - (21/2) * n` for all `n ≥ 1`, from which the
order-4 recurrence and rational generating function follow immediately.
-/

namespace OMA.P_oeis_a207020

open OMA.S_oeis_a207020

private abbrev Row := Fin 4 → Fin 2

private instance : DecidablePred LineOK := fun u =>
  inferInstanceAs (Decidable (∀ i j l : Fin 4, (j : ℕ) = i + 1 → (l : ℕ) = j + 1 →
    (u i, u j, u l) ∉ ([(0, 0, 0), (0, 1, 1)] : List (Fin 2 × Fin 2 × Fin 2))))

private abbrev ValidRow := {u : Row // LineOK u}

private def rowLEb (v u : Row) : Bool :=
  decide (v 0 ≤ u 0) && decide (v 1 ≤ u 1) && decide (v 2 ≤ u 2) && decide (v 3 ≤ u 3)

private lemma rowLEb_eq_true_iff (v u : Row) :
    rowLEb v u = true ↔ ∀ j : Fin 4, v j ≤ u j := by
  simp only [rowLEb, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ j
    fin_cases j <;> assumption
  · intro h
    exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩

private lemma triOK_iff (u v w : Row) :
    TriOK u v w ↔ ∀ j : Fin 4, w j ≤ v j := by
  constructor
  · intro h j
    have hj := h j
    revert hj
    generalize u j = a
    generalize v j = b
    generalize w j = c
    decide +revert
  · intro h j
    have hj := h j
    revert hj
    generalize u j = a
    generalize v j = b
    generalize w j = c
    decide +revert

private def validRowsList : List Row :=
  [![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 0, 1], ![1, 0, 0, 1],
   ![1, 0, 1, 0], ![1, 1, 0, 0], ![1, 1, 0, 1], ![1, 1, 1, 0], ![1, 1, 1, 1]]

private lemma validRows_filter :
    (Finset.univ : Finset Row).filter LineOK = validRowsList.toFinset := by
  decide

private lemma validRows_nodup : validRowsList.Nodup := by
  decide

private lemma card_validRow : Fintype.card ValidRow = 9 := by
  decide

private lemma sum_validRow {α : Type*} [AddCommMonoid α] (f : Row → α) :
    ∑ u : ValidRow, f u.val = (validRowsList.map f).sum := by
  rw [← Finset.sum_subtype ((Finset.univ : Finset Row).filter LineOK)
    (fun u => by simp) (fun u => f u)]
  rw [validRows_filter]
  rw [List.sum_toFinset _ validRows_nodup]

private lemma mem_validRowsList (u : ValidRow) : u.val ∈ validRowsList := by
  have h : u.val ∈ (Finset.univ : Finset Row).filter LineOK := by
    simp [u.property]
  rw [validRows_filter, List.mem_toFinset] at h
  exact h

private def IsChain {k : ℕ} (y : Fin (k + 1) → ValidRow) : Prop :=
  ∀ i : Fin k, ∀ j : Fin 4, (y i.succ).val j ≤ (y i.castSucc).val j

private instance {k : ℕ} : DecidablePred (@IsChain k) := fun y =>
  inferInstanceAs (Decidable (∀ i : Fin k, ∀ j : Fin 4, (y i.succ).val j ≤ (y i.castSucc).val j))

private def ChainFrom (k : ℕ) (u : ValidRow) : Type :=
  {y : Fin (k + 1) → ValidRow // y 0 = u ∧ IsChain y}

private noncomputable instance (k : ℕ) (u : ValidRow) : Fintype (ChainFrom k u) :=
  Subtype.fintype _

private noncomputable def dp (k : ℕ) (u : ValidRow) : ℕ :=
  Fintype.card (ChainFrom k u)

private lemma dp_zero (u : ValidRow) : dp 0 u = 1 := by
  unfold dp
  have h : Unique (ChainFrom 0 u) :=
    { default := ⟨fun _ => u, rfl, fun i => Fin.elim0 i⟩
      uniq := fun ⟨y, hy0, _⟩ => by
        apply Subtype.ext
        funext i
        fin_cases i
        exact hy0 }
  exact Fintype.card_unique

private lemma dp_succ (k : ℕ) (u : ValidRow) :
    dp (k + 1) u = ∑ v : ValidRow, if rowLEb v.val u.val then dp k v else 0 := by
  unfold dp
  let e : ChainFrom (k + 1) u ≃ Σ v : {v : ValidRow // rowLEb v.val u.val = true}, ChainFrom k v.val :=
    { toFun := fun ⟨y, hy0, hch⟩ =>
        ⟨⟨y 1, (rowLEb_eq_true_iff _ _).2 (by
            have h0 := hch ⟨0, Nat.zero_lt_succ k⟩
            simpa [hy0] using h0)⟩,
         ⟨fun i => y i.succ, rfl, fun i => hch i.succ⟩⟩
      invFun := fun ⟨⟨v, hv⟩, ⟨y, hy0, hch⟩⟩ =>
        ⟨Fin.cons u y, rfl, fun i => by
          refine Fin.cases ?_ (fun i' => ?_) i
          · intro j
            simpa [hy0] using (rowLEb_eq_true_iff v.val u.val).1 hv j
          · intro j
            exact hch i' j⟩
      left_inv := fun ⟨y, hy0, hch⟩ => by
        apply Subtype.ext
        funext i
        refine Fin.cases ?_ (fun i' => rfl) i
        exact hy0.symm
      right_inv := by
        rintro ⟨⟨v, hv⟩, ⟨y, hy0, hch⟩⟩
        dsimp only at hy0 ⊢
        subst hy0
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun v : ValidRow => rowLEb v.val u.val = true))
    (fun _ => by simp) (fun v => Fintype.card (ChainFrom k v))]
  rw [Finset.sum_filter]

private def P (u : Row) (k : ℕ) : ℚ :=
  let m : ℚ := (k : ℚ) + 1
  match (u 0, u 1, u 2, u 3) with
  | (0, 0, 1, 0) => 1
  | (0, 1, 0, 0) => 1
  | (1, 0, 0, 1) => 1
  | (0, 1, 0, 1) => m
  | (1, 0, 1, 0) => m
  | (1, 1, 0, 0) => m
  | (1, 1, 0, 1) => m ^ 2 + m - 1
  | (1, 1, 1, 0) => m ^ 2 + m - 1
  | (1, 1, 1, 1) => (2 / 3 : ℚ) * m ^ 3 + (3 / 2 : ℚ) * m ^ 2 - (7 / 6 : ℚ) * m
  | _ => 0

private lemma P_zero (u : ValidRow) : P u.val 0 = 1 := by
  have hu := mem_validRowsList u
  simp only [validRowsList, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with h | h | h | h | h | h | h | h | h <;> (simp [h, P]; try norm_num)

private lemma P_succ (k : ℕ) (u : ValidRow) :
    P u.val (k + 1) = ∑ v : ValidRow, if rowLEb v.val u.val then P v.val k else 0 := by
  rw [sum_validRow (fun v => if rowLEb v u.val then P v k else 0)]
  have hu := mem_validRowsList u
  simp only [validRowsList, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with h | h | h | h | h | h | h | h | h <;>
    (simp [h, validRowsList, rowLEb, P]; try ring)

private lemma dp_eq_P (k : ℕ) (u : ValidRow) : (dp k u : ℚ) = P u.val k := by
  induction k generalizing u with
  | zero =>
    rw [dp_zero, Nat.cast_one, P_zero]
  | succ k ih =>
    rw [dp_succ, Nat.cast_sum, P_succ]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · exact ih v
    · simp

private lemma sum_P (k : ℕ) :
    9 * ∑ u : ValidRow, P u.val k =
      6 * ((k : ℚ) + 2) ^ 3 + (27 / 2 : ℚ) * ((k : ℚ) + 2) ^ 2 - (21 / 2 : ℚ) * ((k : ℚ) + 2) := by
  rw [sum_validRow (fun u => P u k)]
  simp [validRowsList, P]
  ring

private lemma a_one : a 1 = 9 := by
  unfold a
  have e : {x : Fin 1 → Row // Good x} ≃ ValidRow :=
    { toFun := fun ⟨x, hx⟩ => ⟨x 0, hx.1 0⟩
      invFun := fun u => ⟨fun _ => u.val, ⟨fun _ => u.property, fun i j _ hij _ => by omega⟩⟩
      left_inv := fun ⟨x, _⟩ => by
        apply Subtype.ext
        funext i
        fin_cases i
        rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_validRow]

private lemma a_add_two (k : ℕ) :
    a (k + 2) = 9 * ∑ u : ValidRow, dp k u := by
  unfold a
  have e : {x : Fin (k + 2) → Row // Good x} ≃ ValidRow × Σ u : ValidRow, ChainFrom k u :=
    { toFun := fun ⟨x, hx⟩ =>
        ⟨⟨x 0, hx.1 0⟩,
         ⟨⟨x 1, hx.1 1⟩,
          ⟨fun i => ⟨x i.succ, hx.1 i.succ⟩, rfl, fun i => by
            have htri := hx.2 i.castSucc.castSucc i.castSucc.succ i.succ.succ
              (by simp) (by simp)
            exact (triOK_iff _ _ _).1 htri⟩⟩⟩
      invFun := fun ⟨r0, ⟨u, ⟨y, hy0, hch⟩⟩⟩ =>
        ⟨Fin.cons r0.val (fun i => (y i).val),
         ⟨fun i => Fin.cases r0.property (fun i' => (y i').property) i,
          fun i j l hij hjl => by
            rw [triOK_iff]
            have hj1 : 1 ≤ j.val := by omega
            have hjlt : j.val - 1 < k := by omega
            let idx : Fin k := ⟨j.val - 1, hjlt⟩
            have hj_eq : j = idx.castSucc.succ := by
              ext; simp [idx]; omega
            have hl_eq : l = idx.succ.succ := by
              ext; simp [idx]; omega
            rw [hj_eq, hl_eq]
            simpa [Fin.cons] using hch idx⟩⟩
      left_inv := fun ⟨x, _⟩ => by
        apply Subtype.ext
        funext i
        refine Fin.cases rfl (fun i' => rfl) i
      right_inv := fun ⟨r0, ⟨u, ⟨y, hy0, hch⟩⟩⟩ => by
        subst hy0
        rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, card_validRow, Fintype.card_sigma]
  rfl

private lemma a_formula (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = 6 * (n : ℚ) ^ 3 + (27 / 2 : ℚ) * (n : ℚ) ^ 2 - (21 / 2 : ℚ) * (n : ℚ) := by
  rcases n with _ | _ | k
  · omega
  · rw [a_one]; norm_num
  · rw [a_add_two, Nat.cast_mul, Nat.cast_sum]
    simp_rw [dp_eq_P]
    push_cast
    rw [sum_P k]
    ring

private lemma a_recurrence (n : ℕ) (hn : 5 ≤ n) :
    (a n : ℤ) = 4 * (a (n - 1) : ℤ) - 6 * (a (n - 2) : ℤ) + 4 * (a (n - 3) : ℤ) - (a (n - 4) : ℤ) := by
  have h0 := a_formula n (by omega)
  have h1 := a_formula (n - 1) (by omega)
  have h2 := a_formula (n - 2) (by omega)
  have h3 := a_formula (n - 3) (by omega)
  have h4 := a_formula (n - 4) (by omega)
  have hq : (a n : ℚ) = 4 * (a (n - 1) : ℚ) - 6 * (a (n - 2) : ℚ) +
      4 * (a (n - 3) : ℚ) - (a (n - 4) : ℚ) := by
    rw [h0, h1, h2, h3, h4]
    have hn1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hn2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hn3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hn4 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hn1, hn2, hn3, hn4]
    ring
  exact_mod_cast hq

private lemma a_gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  set D : PowerSeries ℚ := (1 - PowerSeries.X) ^ 4
  set N : PowerSeries ℚ := 9 * PowerSeries.X * (1 + 5 * PowerSeries.X - 2 * PowerSeries.X ^ 2)
  have hD_ne : PowerSeries.constantCoeff D ≠ 0 := by
    simp [D]
  have hmul : F * D = N := by
    have hFD : F * D =
        F - (4 : ℚ) • (PowerSeries.X ^ 1 * F) + (6 : ℚ) • (PowerSeries.X ^ 2 * F) -
        (4 : ℚ) • (PowerSeries.X ^ 3 * F) + PowerSeries.X ^ 4 * F := by
      simp only [D, Algebra.smul_def, map_ofNat]
      ring
    have hN_exp : N =
        (9 : ℚ) • PowerSeries.X ^ 1 + (45 : ℚ) • PowerSeries.X ^ 2 -
        (18 : ℚ) • PowerSeries.X ^ 3 := by
      simp only [N, Algebra.smul_def, map_ofNat]
      ring
    rw [hFD, hN_exp]
    ext n
    simp only [map_add, map_sub, map_smul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow,
      smul_eq_mul]
    have hF : ∀ m, PowerSeries.coeff m F = if m = 0 then (0 : ℚ) else (a m : ℚ) := fun m => by
      simp [F]
    rcases n with _ | _ | _ | _ | _ | k
    · simp [hF]
    · simp [hF, a_formula 1 (by omega)]; norm_num
    · simp [hF, a_formula 1 (by omega), a_formula 2 (by omega)]; norm_num
    · simp [hF, a_formula 1 (by omega), a_formula 2 (by omega), a_formula 3 (by omega)]; norm_num
    · simp [hF, a_formula 1 (by omega), a_formula 2 (by omega), a_formula 3 (by omega),
        a_formula 4 (by omega)]; norm_num
    · have h1 : 1 ≤ k + 5 := by omega
      have h2 : 2 ≤ k + 5 := by omega
      have h3 : 3 ≤ k + 5 := by omega
      have h4 : 4 ≤ k + 5 := by omega
      have hn1 : k + 5 ≠ 1 := by omega
      have hn2 : k + 5 ≠ 2 := by omega
      have hn3 : k + 5 ≠ 3 := by omega
      simp only [h1, h2, h3, h4, hn1, hn2, hn3, ↓reduceIte, mul_zero, add_zero, sub_zero, hF]
      have hz0 : k + 5 ≠ 0 := by omega
      have hz1 : k + 5 - 1 ≠ 0 := by omega
      have hz2 : k + 5 - 2 ≠ 0 := by omega
      have hz3 : k + 5 - 3 ≠ 0 := by omega
      have hz4 : k + 5 - 4 ≠ 0 := by omega
      simp only [hz0, hz1, hz2, hz3, hz4, ↓reduceIte]
      rw [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
        show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega]
      rw [a_formula (k + 5) (by omega), a_formula (k + 4) (by omega),
        a_formula (k + 3) (by omega), a_formula (k + 2) (by omega),
        a_formula (k + 1) (by omega)]
      push_cast
      ring
  change F = N * D⁻¹
  rw [← hmul, mul_assoc, PowerSeries.mul_inv_cancel D hD_ne, mul_one]

end OMA.P_oeis_a207020

theorem OMA.solution : type_of% @OMA.S_oeis_a207020.main :=
  ⟨OMA.P_oeis_a207020.a_recurrence, OMA.P_oeis_a207020.a_gf, OMA.P_oeis_a207020.a_formula⟩
