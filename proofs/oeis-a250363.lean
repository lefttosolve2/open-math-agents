import OMAStatements.S_oeis_a250363
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace A250363

open OMA.S_oeis_a250363
open scoped Classical

private def lo (i : Fin 5) : Fin 5 := if i = 0 then 1 else 0
private def hi (i : Fin 5) : Fin 5 := if i = 4 then 3 else 4
private lemma lne : ∀ i : Fin 5, lo i ≠ i := by decide
private lemma hne : ∀ i : Fin 5, hi i ≠ i := by decide
private lemma bnd : ∀ i j : Fin 5, j ≠ i → (lo i).1 ≤ j.1 ∧ j.1 ≤ (hi i).1 := by decide
private def rm (n : ℕ) (i : Fin 5) := n + (lo i).1 + 1 - (hi i).1

private lemma ocard (n : ℕ) (i : Fin 5) :
    Fintype.card {w : ArrayChoice n // equalOutside w i} = (n + 1) * rm n i := by
  rw [Fintype.card_congr (show {w : ArrayChoice n // equalOutside w i} ≃ Fin (n+1) × Fin (rm n i) from
    { toFun := fun w => (w.1 i, ⟨value w.1 (lo i) - (hi i).1, by
        have := w.2 (lo i) (hi i) (lne i) (hne i); have := (w.1 (lo i)).2; unfold rm value at *; omega⟩)
      invFun := fun b => ⟨fun j => if h : j = i then b.1 else
        ⟨b.2.1 + (hi i).1 - j.1, by have := b.2.2; have := (bnd i j h).1; unfold rm at *; omega⟩,
        fun j k hj hk => by have := (bnd i j hj).2; have := (bnd i k hk).2; simp [value, hj, hk]; omega⟩
      left_inv := fun w => Subtype.ext <| funext fun j => by
        by_cases hj : j = i
        · subst j; simp
        · apply Fin.ext; have := w.2 (lo i) (hi i) (lne i) (hne i); have := w.2 (lo i) j (lne i) hj
          simp only [dif_neg hj, value] at *; omega
      right_inv := fun b => Prod.ext (by simp) (Fin.ext <| by
        have := (bnd i (lo i) (lne i)).2; simp only [dif_neg (lne i), value]; omega) }), Fintype.card_prod]
  simp

private def cst {n : ℕ} (w : ArrayChoice n) : Prop := ∀ i : Fin 5, value w i = value w 0

private lemma ccard (n : ℕ) : Fintype.card {w : ArrayChoice n // cst w} = n - 3 := by
  rw [Fintype.card_congr (show {w : ArrayChoice n // cst w} ≃ Fin (n-3) from
    { toFun := fun w => ⟨(w.1 0).1 - 4, by have h4 := w.2 4; have := (w.1 0).2; simp [value] at h4; omega⟩
      invFun := fun c => ⟨fun i => ⟨c.1 + 4 - i.1, by omega⟩, fun i => by simp [value]; omega⟩
      left_inv := fun w => Subtype.ext <| funext fun i => Fin.ext <| by
        have := w.2 i; have := w.2 4; simp [value] at *; omega
      right_inv := fun c => Fin.ext <| by dsimp; omega }), Fintype.card_fin]

private lemma other : ∀ i j : Fin 5, ∃ k : Fin 5, k ≠ i ∧ k ≠ j := by decide

private lemma wit {n : ℕ} (w : ArrayChoice n) :
    Fintype.card {i : Fin 5 // equalOutside w i} =
      (if bad w then 1 else 0) + (if cst w then 4 else 0) := by
  by_cases hc : cst w
  · have hw (i : Fin 5) : equalOutside w i := fun j k _ _ => (hc j).trans (hc k).symm
    have hb : bad w := ⟨0, hw 0⟩
    rw [Fintype.card_congr (show {i : Fin 5 // equalOutside w i} ≃ Fin 5 from
      ⟨Subtype.val, fun i => ⟨i, hw i⟩, fun _ => rfl, fun _ => rfl⟩), Fintype.card_fin, if_pos hb, if_pos hc]
  · by_cases hb : bad w
    · obtain ⟨i, hi⟩ := hb
      have huniq : ∀ j : {j : Fin 5 // equalOutside w j}, j = ⟨i, hi⟩ := fun j => Subtype.ext <| by
        by_contra hn; obtain ⟨k, hki, hkj⟩ := other i j.1
        have hk (r : Fin 5) : value w r = value w k := if hr : r = i then hr ▸ j.2 i k (Ne.symm hn) hkj else hi r k hr hki
        exact hc fun r => (hk r).trans (hk 0).symm
      rw [Fintype.card_congr (show {j : Fin 5 // equalOutside w j} ≃ PUnit.{1} from
        ⟨fun _ => ⟨⟩, fun _ => ⟨i, hi⟩, fun j => (huniq j).symm, fun _ => rfl⟩), Fintype.card_punit, if_pos ⟨i, hi⟩, if_neg hc]
    · rw [Fintype.card_eq_zero_iff.mpr ⟨fun i => hb ⟨i.1, i.2⟩⟩, if_neg hb, if_neg hc]

private lemma count_eq (n : ℕ) (hn : 0 < n) :
    a n + (n + 1) * (2 * (n - 2) + 3 * (n - 3)) = (n + 1)^5 + 4 * (n - 3) := by
  have hswap : (∑ i : Fin 5, Fintype.card {w : ArrayChoice n // equalOutside w i}) =
      (∑ w : ArrayChoice n, Fintype.card {i : Fin 5 // equalOutside w i}) := by
    simpa only [Fintype.card_sigma] using Fintype.card_congr
      (show (Σ i : Fin 5, {w : ArrayChoice n // equalOutside w i}) ≃
          (Σ w : ArrayChoice n, {i : Fin 5 // equalOutside w i}) from
        ⟨fun s => ⟨s.2.1, ⟨s.1, s.2.2⟩⟩, fun s => ⟨s.2.1, ⟨s.1, s.2.2⟩⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩)
  have hsum : (∑ i : Fin 5, Fintype.card {w : ArrayChoice n // equalOutside w i}) =
      (n + 1) * (2 * (n - 2) + 3 * (n - 3)) := by
    simp only [ocard, ← Finset.mul_sum]; congr 1; simp [Fin.sum_univ_succ, rm, lo, hi]; omega
  have hind (p : ArrayChoice n → Prop) : (∑ w : ArrayChoice n, if p w then 1 else 0) = Fintype.card {w // p w} := by
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  have h4 : (∑ w : ArrayChoice n, if cst w then 4 else 0) = 4 * Fintype.card {w : ArrayChoice n // cst w} := by
    rw [← hind cst, Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
  rw [hsum] at hswap
  simp only [wit, Finset.sum_add_distrib, hind, h4, ccard] at hswap
  have hcb : a n + Fintype.card {w : ArrayChoice n // bad w} = (n + 1)^5 := by
    unfold a; rw [if_neg (by omega), Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Nat.sub_add_cancel (Fintype.card_subtype_le _), Fintype.card_pi_const, Fintype.card_fin]
  omega

private lemma poly (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℤ) = ((n : ℤ) + 1)^5 - 5 * n^2 + 12 * n + 1 := by
  have h := congrArg (fun t : ℕ => (t : ℤ)) (count_eq n (by omega))
  push_cast at h; rw [Int.ofNat_sub (show 2 ≤ n by omega), Int.ofNat_sub hn] at h; norm_num at h
  have hr : ((n:ℤ)+1)^5 + 4*(n-3) - ((n:ℤ)+1)*(2*(n-2) + 3*(n-3)) = ((n:ℤ)+1)^5 - 5*n^2 + 12*n + 1 := by ring
  omega

private lemma rec6 (n : ℕ) (hn : 3 ≤ n) :
    (a (n+6) : ℤ) - 6*a (n+5) + 15*a (n+4) - 20*a (n+3) + 15*a (n+2) - 6*a (n+1) + a n = 0 := by
  rw [poly (n+6) (by omega), poly (n+5) (by omega), poly (n+4) (by omega),
    poly (n+3) (by omega), poly (n+2) (by omega), poly (n+1) (by omega), poly n hn]
  push_cast; ring

open PowerSeries in
set_option maxRecDepth 6000 in
theorem solve : type_of% @main := by
  refine ⟨?_, fun n hn => ?_⟩
  · have hden : (1 - X : ℤ⟦X⟧) ^ 6 =
        1 - C 6 * X^1 + C 15 * X^2 - C 20 * X^3 + C 15 * X^4 - C 6 * X^5 + X^6 := by norm_num; ring
    have hnum : (X : ℤ⟦X⟧) * (32 + 51*X + 38*X^2 + 3*X^3 + 8*X^4 - 29*X^5 + 22*X^6 - 5*X^7) =
        C 32 * X^1 + C 51 * X^2 + C 38 * X^3 + C 3 * X^4 + C 8 * X^5 - C 29 * X^6 + C 22 * X^7 - C 5 * X^8 := by
      norm_num; ring
    rw [hden, hnum]; ext n
    simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub,
      coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
    by_cases hn : n < 9
    · have h0 : a 0 = 0 := by simp [a]
      have hv (m : ℕ) (hm : 0 < m) : a m = (m+1)^5 + 4*(m-3) - (m+1)*(2*(m-2)+3*(m-3)) := by
        have := count_eq m hm; omega
      interval_cases n <;> simp [h0, hv]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
      have hk := rec6 k (by omega)
      simp only [if_pos (show 1 ≤ k+6 by omega), if_pos (show 2 ≤ k+6 by omega),
        if_pos (show 3 ≤ k+6 by omega), if_pos (show 4 ≤ k+6 by omega),
        if_pos (show 5 ≤ k+6 by omega), if_pos (show 6 ≤ k+6 by omega),
        if_neg (show k+6 ≠ 1 by omega), if_neg (show k+6 ≠ 2 by omega),
        if_neg (show k+6 ≠ 3 by omega), if_neg (show k+6 ≠ 4 by omega),
        if_neg (show k+6 ≠ 5 by omega), if_neg (show k+6 ≠ 6 by omega),
        if_neg (show k+6 ≠ 7 by omega), if_neg (show k+6 ≠ 8 by omega)]
      change (a (k+6) : ℤ) - 6*a (k+5) + 15*a (k+4) - 20*a (k+3) + 15*a (k+2) - 6*a (k+1) + a k = _
      omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    have hk := rec6 k (by omega)
    simp only [show k+6-1 = k+5 by omega, show k+6-2 = k+4 by omega, show k+6-3 = k+3 by omega,
      show k+6-4 = k+2 by omega, show k+6-5 = k+1 by omega, show k+6-6 = k by omega]
    omega

end A250363

theorem OMA.solution : type_of% @OMA.S_oeis_a250363.main := A250363.solve
