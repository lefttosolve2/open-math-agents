import OMAStatements.S_mo_62498
import Mathlib

open Polynomial OMA.S_mo_62498
open scoped BigOperators

private theorem sampleLength (xs : List BinaryPoly) (w : ℕ) (a : BinaryPoly) :
    (samples xs w a).length = xs.length.choose w := by
  induction xs generalizing w a with
  | nil => cases w <;> simp [samples]
  | cons x xs ih =>
      cases w with
      | zero => simp [samples, ih]
      | succ w =>
        simp only [samples, ih, List.length_append, List.length_cons]
        exact (Nat.add_comm _ _).trans (Nat.choose_succ_succ xs.length w).symm

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_62498.main := by
  classical
  intro lo hi d w F hF
  let M := ∏ p ∈ F, p
  have hprime (q : BinaryPoly) (hq : q ∈ F) : Irreducible q := ((hF q).mp hq).1
  have hc (a : BinaryPoly) : (∃ q ∈ F, q ∣ a) ↔ ¬ IsCoprime M a := by
    rw [show M = ∏ p ∈ F, p from rfl, IsCoprime.prod_left_iff]
    push Not
    exact exists_congr fun q => and_congr_right fun hq =>
      (hprime q hq).dvd_iff_not_isCoprime
  have hmod (a : BinaryPoly) : M ∣ a %ₘ M - a := dvd_modByMonic_sub _ _
  have count (xs : List BinaryPoly) (k : ℕ) (a r : BinaryPoly) (h : M ∣ r - a) :
      ((samples xs k a).filter (fun p => decide (∃ q ∈ F, q ∣ p))).length =
        countHits M xs k r := by
    induction xs generalizing k a r with
    | nil =>
      have hr (q : BinaryPoly) (hq : q ∈ F) : q ∣ r ↔ q ∣ a :=
        dvd_iff_dvd_of_dvd_sub ((Finset.dvd_prod_of_mem (fun p : BinaryPoly => p) hq).trans h)
      have he : (∃ q ∈ F, q ∣ a) ↔ (∃ q ∈ F, q ∣ r) :=
        exists_congr fun q => and_congr_right fun hq => (hr q hq).symm
      cases k with
      | zero =>
        by_cases hh : ∃ q ∈ F, q ∣ a
        · simp [samples, countHits, hh, (hc r).mp (he.mp hh)]
        · have hh' : IsCoprime M r := by
            by_contra hn
            exact hh (he.mpr ((hc r).mpr hn))
          simp [samples, countHits, hh, hh']
      | succ k => simp [samples, countHits]
    | cons x xs ih =>
      cases k with
      | zero => simpa only [samples, countHits] using ih 0 a r h
      | succ k =>
        have h' : M ∣ (r + x) %ₘ M - (a + x) := by
          have he : (r + x) %ₘ M - (a + x) = ((r + x) %ₘ M - (r + x)) + (r - a) := by ring
          rw [he]
          exact dvd_add (hmod (r + x)) h
        simp only [samples, countHits, List.filter_append, List.length_append]
        rw [ih _ _ _ h, ih _ _ _ h']
  refine ⟨by simpa using sampleLength ((List.range d).map fun i => (X : BinaryPoly)^i) w (X^d), ?_⟩
  rw [count _ _ _ _ (hmod (X^d))]
