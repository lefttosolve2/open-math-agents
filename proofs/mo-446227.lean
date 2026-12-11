import OMAStatements.S_mo_446227
import Mathlib

-- Problem: mo-446227
-- Upstream: https://mathoverflow.net/questions/446227
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_446227

open OMA.S_mo_446227

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem frob_sum (A : Fin 3 → Fin 3 → F) :
    frobSq3 A = ∑ i : Fin 3, ∑ j : Fin 3, A i j ^ 2 := by
  simp only [frobSq3, Fin.sum_univ_three]
  ring

private theorem frob_nonneg (A : Fin 3 → Fin 3 → F) : 0 ≤ frobSq3 A := by
  unfold frobSq3
  positivity

private theorem frob_zero (A : Fin 3 → Fin 3 → F) :
    frobSq3 A = 0 ↔ ∀ i j, A i j = 0 := by
  rw [frob_sum, Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => sq_nonneg (A i j)))]
  simp [Finset.sum_eq_zero_iff_of_nonneg, sq_nonneg]

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem frob_weyl (A : Fin 3 → Fin 3 → F) (h3 : (3 : F) ≠ 0) :
    frobSq3 A = frobSq3 (weylPart3 A) + trace3 A ^ 2 / 3 := by
  simp [frobSq3, weylPart3, trace3]
  field_simp
  ring

private theorem einstein (Ap Am : Fin 3 → Fin 3 → F)
    (h3 : (3 : F) ≠ 0) (ht : trace3 Ap = trace3 Am) :
    0 ≤ gb4 Ap Am (fun _ _ => 0) ∧
      (gb4 Ap Am (fun _ _ => 0) = 0 ↔
        (∀ i j : Fin 3, weylPart3 Ap i j = 0) ∧
        (∀ i j : Fin 3, weylPart3 Am i j = 0) ∧ trace3 Ap = 0) := by
  have hp := frob_nonneg Ap
  have hm := frob_nonneg Am
  have hz : frobSq3 (fun _ _ => (0 : F)) = 0 := by simp [frobSq3]
  simp only [gb4, hz, mul_zero, sub_zero]
  refine ⟨add_nonneg hp hm, ?_⟩
  have hwp := frob_nonneg (weylPart3 Ap)
  have hwm := frob_nonneg (weylPart3 Am)
  have htp : 0 ≤ trace3 Ap ^ 2 / 3 := by positivity
  rw [frob_weyl Ap h3, frob_weyl Am h3, ← ht, ← frob_zero, ← frob_zero]
  constructor
  · intro hsum
    have hs : trace3 Ap ^ 2 / 3 = 0 := by linarith
    have ht0 : trace3 Ap = 0 := by simpa [div_eq_zero_iff, h3] using hs
    exact ⟨by linarith, by linarith, ht0⟩
  · rintro ⟨hp0, hm0, ht0⟩
    simp [hp0, hm0, ht0]

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem diagonal_formula (lp lm b : Fin 3 → F) :
    gb4 (diag3 lp) (diag3 lm) (diag3 b) =
      (lp 0 ^ 2 + lm 0 ^ 2 - 2 * b 0 ^ 2) +
      (lp 1 ^ 2 + lm 1 ^ 2 - 2 * b 1 ^ 2) +
      (lp 2 ^ 2 + lm 2 ^ 2 - 2 * b 2 ^ 2) := by
  simp [gb4, frobSq3, diag3]
  ring

private theorem diagonal_term (x y z : F) :
    x ^ 2 + y ^ 2 - 2 * z ^ 2 =
      ((x + y + 2 * z) * (x + y - 2 * z) + (x - y) ^ 2) / 2 := by
  ring

private theorem diagonal_nonneg (lp lm b : Fin 3 → F)
    (h : (∀ a, 0 ≤ lp a + lm a + 2 * b a ∧ 0 ≤ lp a + lm a - 2 * b a) ∨
      (∀ a, lp a + lm a + 2 * b a ≤ 0 ∧ lp a + lm a - 2 * b a ≤ 0)) :
    0 ≤ gb4 (diag3 lp) (diag3 lm) (diag3 b) := by
  have term (a : Fin 3) : 0 ≤ lp a ^ 2 + lm a ^ 2 - 2 * b a ^ 2 := by
    rw [diagonal_term]
    have product : 0 ≤ (lp a + lm a + 2 * b a) * (lp a + lm a - 2 * b a) := by
      rcases h with h | h
      · exact mul_nonneg (h a).1 (h a).2
      · exact mul_nonneg_of_nonpos_of_nonpos (h a).1 (h a).2
    positivity
  rw [diagonal_formula]
  exact add_nonneg (add_nonneg (term 0) (term 1)) (term 2)

private theorem diagonal_pos (lp lm b : Fin 3 → F)
    (h : (∀ a, 0 < lp a + lm a + 2 * b a ∧ 0 < lp a + lm a - 2 * b a) ∨
      (∀ a, lp a + lm a + 2 * b a < 0 ∧ lp a + lm a - 2 * b a < 0)) :
    0 < gb4 (diag3 lp) (diag3 lm) (diag3 b) := by
  have term (a : Fin 3) : 0 < lp a ^ 2 + lm a ^ 2 - 2 * b a ^ 2 := by
    rw [diagonal_term]
    have product : 0 < (lp a + lm a + 2 * b a) * (lp a + lm a - 2 * b a) := by
      rcases h with h | h
      · exact mul_pos (h a).1 (h a).2
      · exact mul_pos_of_neg_of_neg (h a).1 (h a).2
    positivity
  rw [diagonal_formula]
  exact add_pos (add_pos (term 0) (term 1)) (term 2)

private theorem kahler_nonneg (h : Fin 3 → F) (a b c : F)
    (hh : ∀ i, 0 ≤ h i) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ gb6KahlerCritical h a b c := by
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  unfold gb6KahlerCritical
  positivity

private theorem kahler_nonpos (h : Fin 3 → F) (a b c : F)
    (hh : ∀ i, h i ≤ 0) (ha : a ≤ 0) (hb : b ≤ 0) (hc : c ≤ 0) :
    gb6KahlerCritical h a b c ≤ 0 := by
  have hs := kahler_nonneg (fun i => -h i) (-a) (-b) (-c)
    (fun i => neg_nonneg.mpr (hh i)) (neg_nonneg.mpr ha)
    (neg_nonneg.mpr hb) (neg_nonneg.mpr hc)
  have hr : gb6KahlerCritical (fun i => -h i) (-a) (-b) (-c) =
      -gb6KahlerCritical h a b c := by
    unfold gb6KahlerCritical
    ring
  exact neg_nonneg.mp (hr ▸ hs)

end OMA.Aux_mo_446227

theorem OMA.solution : type_of% @OMA.S_mo_446227.main := by
  open OMA.S_mo_446227 OMA.Aux_mo_446227 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ _ Ap Am B h3 ht
    rw [gb4, frob_weyl Ap h3, frob_weyl Am h3, ← ht]
    ring
  · intro F _ _ _ Ap Am h3 ht
    exact einstein Ap Am h3 ht
  · intro F _ _ _ lp lm b _
    exact ⟨diagonal_nonneg lp lm b, diagonal_pos lp lm b⟩
  · intro F _ _ _ h a b c
    exact ⟨kahler_nonneg h a b c, kahler_nonpos h a b c⟩
  · intro F _ _ _ m
    constructor
    · intro hm
      exact (even_iff_two_dvd.mpr hm).neg_one_pow
    · intro hm
      have ho : Odd m := by
        exact Nat.not_even_iff_odd.mp (fun he => hm (even_iff_two_dvd.mp he))
      exact ho.neg_one_pow
  · intro F _ _ _
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 1, ?_⟩
    rw [diagonal_formula]
    norm_num
