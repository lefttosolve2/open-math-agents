import OMAStatements.S_mo_62498
import Mathlib

open scoped BigOperators

namespace OMA.S_mo_62498

open Polynomial

private lemma samples_length :
    ∀ (xs : List BinaryPoly) (w : ℕ) (a : BinaryPoly),
      (samples xs w a).length = xs.length.choose w
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: xs, 0, a => by simp [samples, samples_length xs 0 a]
  | x :: xs, k + 1, a => by
    simp only [samples, List.length_append, List.length_cons]
    rw [samples_length xs (k + 1) a, samples_length xs k (a + x), Nat.choose_succ_succ, add_comm]

private lemma monic_of_ne_zero_zmod2 {p : BinaryPoly} (hp : p ≠ 0) : p.Monic := by
  have hlc := leadingCoeff_ne_zero.mpr hp
  change p.leadingCoeff = 1
  generalize p.leadingCoeff = c at hlc ⊢
  fin_cases c
  · exact absurd rfl hlc
  · rfl

private lemma isCoprime_modByMonic_iff {M a : BinaryPoly} :
    IsCoprime M (a %ₘ M) ↔ IsCoprime M a := by
  simpa only [modByMonic_add_div] using
    (IsCoprime.add_mul_left_right_iff (x := M) (y := a %ₘ M) (z := a /ₘ M)).symm

private lemma add_modByMonic_modByMonic {M a x : BinaryPoly} (hM : M.Monic) :
    (a %ₘ M + x) %ₘ M = (a + x) %ₘ M := by
  rw [add_modByMonic, add_modByMonic,
    (modByMonic_eq_self_iff hM).mpr (degree_modByMonic_lt a hM)]

private lemma exists_dvd_iff_not_isCoprime {F : Finset BinaryPoly}
    (hF : ∀ p ∈ F, Irreducible p) (p : BinaryPoly) :
    (∃ q ∈ F, q ∣ p) ↔ ¬ IsCoprime (∏ q ∈ F, q) p := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [IsCoprime.prod_left_iff, not_forall, exists_prop]
  exact exists_congr fun q => and_congr_right fun hq => (hF q hq).dvd_iff_not_isCoprime

open Classical in
private lemma filter_not_isCoprime_eq_countHits {M : BinaryPoly} (hM : M.Monic) :
    ∀ (xs : List BinaryPoly) (w : ℕ) (a : BinaryPoly),
      ((samples xs w a).filter (fun p => decide (¬ IsCoprime M p))).length =
        countHits M xs w (a %ₘ M)
  | [], 0, a => by
    simp only [samples, countHits, true_and]
    rw [isCoprime_modByMonic_iff]
    by_cases h : IsCoprime M a <;> simp [h]
  | [], _ + 1, _ => by simp [samples, countHits]
  | _ :: xs, 0, a => by
    simpa only [samples, countHits] using filter_not_isCoprime_eq_countHits hM xs 0 a
  | x :: xs, k + 1, a => by
    simp only [samples, List.filter_append, List.length_append, countHits]
    rw [filter_not_isCoprime_eq_countHits hM xs (k + 1) a,
      add_modByMonic_modByMonic hM,
      filter_not_isCoprime_eq_countHits hM xs k (a + x)]

end OMA.S_mo_62498

open OMA.S_mo_62498 Polynomial Classical in
theorem OMA.solution : type_of% @OMA.S_mo_62498.main := by
  intro lo hi d w F hF
  have hirr p hp := ((hF p).mp hp).1
  have hM : (∏ p ∈ F, p).Monic :=
    monic_of_ne_zero_zmod2 (Finset.prod_ne_zero_iff.mpr fun q hq => (hirr q hq).ne_zero)
  dsimp only
  refine ⟨by rw [samples_length, List.length_map, List.length_range], ?_⟩
  congr 1
  have hpred : (fun p : BinaryPoly => decide (∃ q ∈ F, q ∣ p)) =
      (fun p : BinaryPoly => decide (¬ IsCoprime (∏ q ∈ F, q) p)) :=
    funext fun p => decide_eq_decide.mpr (exists_dvd_iff_not_isCoprime hirr p)
  rw [hpred, filter_not_isCoprime_eq_countHits hM]
