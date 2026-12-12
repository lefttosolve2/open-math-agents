import OMAStatements.S_mo_446227
import Mathlib

-- Credit: @pankajarm

namespace OMA.X178A

open OMA.S_mo_446227

theorem p1a (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (Ap Am B : Fin 3 → Fin 3 → F) (h3 : (3 : F) ≠ 0) (ht : trace3 Ap = trace3 Am) :
    gb4 Ap Am B =
        frobSq3 (weylPart3 Ap) + frobSq3 (weylPart3 Am) -
          2 * frobSq3 B + 2 * (trace3 Ap) ^ 2 / 3 := by
  have e : ∀ A : Fin 3 → Fin 3 → F, frobSq3 (weylPart3 A) = frobSq3 A - (trace3 A) ^ 2 / 3 := by
    intro A
    simp only [frobSq3, weylPart3, trace3]
    simp
    field_simp
    ring
  rw [e, e, ← ht]
  unfold gb4
  field_simp
  ring

theorem p1b (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (Ap Am : Fin 3 → Fin 3 → F) (h3 : (3 : F) ≠ 0) (ht : trace3 Ap = trace3 Am) :
      0 ≤ gb4 Ap Am (fun _ _ => 0) ∧
      (gb4 Ap Am (fun _ _ => 0) = 0 ↔
        (∀ i j : Fin 3, weylPart3 Ap i j = 0) ∧
        (∀ i j : Fin 3, weylPart3 Am i j = 0) ∧
        trace3 Ap = 0) := by
  have hg : gb4 Ap Am (fun _ _ => 0) = frobSq3 Ap + frobSq3 Am := by
    simp [gb4, frobSq3]
  have hn : ∀ A : Fin 3 → Fin 3 → F, 0 ≤ frobSq3 A := by
    intro A; unfold frobSq3; positivity
  have hz : ∀ A : Fin 3 → Fin 3 → F, frobSq3 A = 0 → ∀ i j, A i j = 0 := by
    intro A h i j
    unfold frobSq3 at h
    have h00 := sq_nonneg (A 0 0); have h01 := sq_nonneg (A 0 1); have h02 := sq_nonneg (A 0 2)
    have h10 := sq_nonneg (A 1 0); have h11 := sq_nonneg (A 1 1); have h12 := sq_nonneg (A 1 2)
    have h20 := sq_nonneg (A 2 0); have h21 := sq_nonneg (A 2 1); have h22 := sq_nonneg (A 2 2)
    fin_cases i <;> fin_cases j <;> simp <;> apply pow_eq_zero_iff (n := 2) (by norm_num) |>.mp <;> linarith
  refine ⟨hg ▸ add_nonneg (hn _) (hn _), ?_⟩
  rw [hg]
  constructor
  · intro h
    have a0 := hz Ap (by linarith [hn Ap, hn Am])
    have b0 := hz Am (by linarith [hn Ap, hn Am])
    have t0 : trace3 Ap = 0 := by simp [trace3, a0]
    have t1 : trace3 Am = 0 := ht ▸ t0
    refine ⟨fun i j => ?_, fun i j => ?_, t0⟩
    · simp [weylPart3, t0, a0]
    · simp [weylPart3, t1, b0]
  · rintro ⟨wa, wb, t0⟩
    have t1 : trace3 Am = 0 := ht ▸ t0
    have a0 : ∀ i j, Ap i j = 0 := by
      intro i j; have := wa i j; by_cases hij : i = j <;> simp_all [weylPart3]
    have b0 : ∀ i j, Am i j = 0 := by
      intro i j; have := wb i j; by_cases hij : i = j <;> simp_all [weylPart3]
    simp [frobSq3, a0, b0]

theorem gbdiag (F : Type) [Field F] (lp lm b : Fin 3 → F) :
    gb4 (diag3 lp) (diag3 lm) (diag3 b) =
      (lp 0 ^ 2 + lm 0 ^ 2 - 2 * b 0 ^ 2) + (lp 1 ^ 2 + lm 1 ^ 2 - 2 * b 1 ^ 2) +
      (lp 2 ^ 2 + lm 2 ^ 2 - 2 * b 2 ^ 2) := by
  simp [gb4, frobSq3, diag3]
  ring

theorem p2 (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      (lp lm b : Fin 3 → F) :
      (((∀ a : Fin 3, 0 ≤ lp a + lm a + 2 * b a ∧ 0 ≤ lp a + lm a - 2 * b a) ∨
        (∀ a : Fin 3, lp a + lm a + 2 * b a ≤ 0 ∧ lp a + lm a - 2 * b a ≤ 0)) →
        0 ≤ gb4 (diag3 lp) (diag3 lm) (diag3 b)) ∧
      (((∀ a : Fin 3, 0 < lp a + lm a + 2 * b a ∧ 0 < lp a + lm a - 2 * b a) ∨
        (∀ a : Fin 3, lp a + lm a + 2 * b a < 0 ∧ lp a + lm a - 2 * b a < 0)) →
        0 < gb4 (diag3 lp) (diag3 lm) (diag3 b)) := by
  rw [gbdiag]
  have key : ∀ p m c : F, 0 ≤ (p + m + 2 * c) * (p + m - 2 * c) →
      0 ≤ p ^ 2 + m ^ 2 - 2 * c ^ 2 := by
    intro p m c h; nlinarith [sq_nonneg (p - m)]
  have keys : ∀ p m c : F, 0 < (p + m + 2 * c) * (p + m - 2 * c) →
      0 < p ^ 2 + m ^ 2 - 2 * c ^ 2 := by
    intro p m c h; nlinarith [sq_nonneg (p - m)]
  constructor
  · rintro (h | h)
    · have := fun a => key (lp a) (lm a) (b a) (mul_nonneg (h a).1 (h a).2)
      linarith [this 0, this 1, this 2]
    · have := fun a => key (lp a) (lm a) (b a) (mul_nonneg_of_nonpos_of_nonpos (h a).1 (h a).2)
      linarith [this 0, this 1, this 2]
  · rintro (h | h)
    · have := fun a => keys (lp a) (lm a) (b a) (mul_pos (h a).1 (h a).2)
      linarith [this 0, this 1, this 2]
    · have := fun a => keys (lp a) (lm a) (b a) (mul_pos_of_neg_of_neg (h a).1 (h a).2)
      linarith [this 0, this 1, this 2]

theorem p3 (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      (h : Fin 3 → F) (c01 c02 c12 : F) :
      ((∀ i : Fin 3, 0 ≤ h i) → 0 ≤ c01 → 0 ≤ c02 → 0 ≤ c12 →
        0 ≤ gb6KahlerCritical h c01 c02 c12) ∧
      ((∀ i : Fin 3, h i ≤ 0) → c01 ≤ 0 → c02 ≤ 0 → c12 ≤ 0 →
        gb6KahlerCritical h c01 c02 c12 ≤ 0) := by
  unfold gb6KahlerCritical
  constructor
  · intro hh a b c
    have := hh 0; have := hh 1; have := hh 2
    positivity
  · intro hh a b c
    have h0 := hh 0; have h1 := hh 1; have h2 := hh 2
    have e1 : h 0 * h 1 * h 2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos h0 h1) h2
    have e2 : h 0 * c12 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (sq_nonneg _)
    have e3 : h 1 * c02 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)
    have e4 : h 2 * c01 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2 (sq_nonneg _)
    have e5 : 2 * c01 * c02 * c12 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by nlinarith) c
    linarith

end OMA.X178A

theorem OMA.solution : type_of% @OMA.S_mo_446227.main := by
  refine ⟨fun F _ _ _ Ap Am B h3 ht => OMA.X178A.p1a F Ap Am B h3 ht,
    fun F _ _ _ Ap Am h3 ht => OMA.X178A.p1b F Ap Am h3 ht,
    fun F _ _ _ lp lm b _ => OMA.X178A.p2 F lp lm b,
    fun F _ _ _ h c01 c02 c12 => OMA.X178A.p3 F h c01 c02 c12, ?_, ?_⟩
  · intro F _ _ _ m
    constructor
    · intro h; exact (even_iff_two_dvd.mpr h).neg_one_pow
    · intro h; exact (Nat.odd_iff.mpr (by omega)).neg_one_pow
  · intro F _ _ _
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 1, ?_⟩
    rw [OMA.X178A.gbdiag]
    norm_num
