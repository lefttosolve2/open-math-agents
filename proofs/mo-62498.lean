import OMAStatements.S_mo_62498
import Mathlib

namespace OMA.X_mo_62498
open OMA.S_mo_62498 Polynomial

theorem samples_length (xs : List BinaryPoly) :
    ∀ k a, (samples xs k a).length = xs.length.choose k := by
  induction xs with
  | nil => intro k a; cases k <;> simp [samples]
  | cons x xs ih =>
    intro k a
    cases k with
    | zero => simp [samples, ih]
    | succ k =>
      simp only [samples, List.length_append, ih, List.length_cons]
      rw [Nat.choose_succ_succ, add_comm]

theorem samples_add (xs : List BinaryPoly) :
    ∀ k a c, samples xs k (a + c) = (samples xs k a).map (· + c) := by
  induction xs with
  | nil => intro k a c; cases k <;> simp [samples]
  | cons x xs ih =>
    intro k a c
    cases k with
    | zero => simp [samples, ih]
    | succ k =>
      simp only [samples, List.map_append]
      rw [ih, show a + c + x = (a + x) + c by ring, ih]

theorem monic_of_irr (p : BinaryPoly) (hp : Irreducible p) : p.Monic := by
  have h0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp.ne_zero
  have key : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  exact key _ h0

open Classical in
theorem countP_shift (M : BinaryPoly) (L : List BinaryPoly) (t : BinaryPoly) :
    (L.map (· + M * t)).countP (fun p => decide (¬ IsCoprime M p)) =
      L.countP (fun p => decide (¬ IsCoprime M p)) := by
  rw [List.countP_map]
  congr 1
  funext p
  simp [Function.comp, IsCoprime.add_mul_left_right_iff]

open Classical in
theorem countHits_eq (M : BinaryPoly) (hM : M.Monic) (xs : List BinaryPoly) :
    ∀ k r, countHits M xs k r = (samples xs k r).countP (fun p => decide (¬ IsCoprime M p)) := by
  induction xs with
  | nil =>
    intro k r
    cases k with
    | zero => simp [countHits, samples]
    | succ k => simp [countHits, samples]
  | cons x xs ih =>
    intro k r
    cases k with
    | zero => simp [countHits, samples, ih]
    | succ k =>
      have e : r + x = (r + x) %ₘ M + M * ((r + x) /ₘ M) := (modByMonic_add_div (r + x) M).symm
      simp only [countHits, samples, List.countP_append, ih]
      congr 1
      conv_rhs => rw [e, samples_add, countP_shift]

end OMA.X_mo_62498

open OMA.S_mo_62498 OMA.X_mo_62498 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_62498.main := by
  classical
  intro lo hi d w F hF
  have hirr : ∀ q ∈ F, Irreducible q := fun q hq => ((hF q).mp hq).1
  have hMm : (∏ p ∈ F, p).Monic := monic_prod_of_monic _ _ fun q hq => monic_of_irr q (hirr q hq)
  have hcop : ∀ p : BinaryPoly, (∃ q ∈ F, q ∣ p) ↔ ¬ IsCoprime (∏ p ∈ F, p) p := by
    intro p
    constructor
    · rintro ⟨q, hq, hqp⟩ hc
      exact (hirr q hq).not_isUnit (hc.isUnit_of_dvd' (Finset.dvd_prod_of_mem _ hq) hqp)
    · intro hn
      by_contra hno
      apply hn
      apply isCoprime_of_prime_dvd (fun h => hMm.ne_zero h.1)
      intro z hz hzM hzp
      obtain ⟨q, hq, hzq⟩ := (hz.dvd_finsetProd_iff _).mp hzM
      exact hno ⟨q, hq, ((hz.irreducible).dvd_symm (hirr q hq) hzq).trans hzp⟩
  intro M powers choices
  refine ⟨by rw [samples_length]; simp [powers], ?_⟩

  congr 1
  rw [countHits_eq _ hMm, ← List.countP_eq_length_filter]
  have hch : choices = (samples powers w (X ^ d %ₘ M)).map (· + M * (X ^ d /ₘ M)) := by
    rw [← samples_add]
    show samples powers w (X ^ d) = _
    rw [modByMonic_add_div]
  have h1 : choices.countP (fun p => decide (∃ q ∈ F, q ∣ p)) =
      choices.countP (fun p => decide ¬IsCoprime M p) :=
    List.countP_congr (fun p _ => by simp only [decide_eq_true_eq]; exact hcop p)
  rw [h1, hch, countP_shift]
