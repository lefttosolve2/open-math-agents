import OMAStatements.S_mo_83880
import Mathlib.Tactic

/-!
# Proof of integer lattice membership test in `ℤ × ℤ` (`mo-83880`)

We split on `det a b ≠ 0` (Cramer's rule over `ℤ`), then on whether the first
coordinates `(a.1, b.1)` are not both zero or the second coordinates `(a.2, b.2)`
are not both zero (using Bézout's identity `Int.gcd_eq_gcd_ab` and collinearity
`det a c = 0`, `det b c = 0`), and finally the degenerate zero-generators case.
-/

namespace OMA.P_mo_83880

open OMA.S_mo_83880

private lemma solve_main :
    ∀ a b c : ℤ × ℤ, (∃ x y : ℤ, x • a + y • b = c) ↔ latticeTest a b c := by
  intro a b c
  dsimp [latticeTest]
  by_cases hdet : det a b ≠ 0
  · rw [if_pos hdet]
    constructor
    · rintro ⟨x, y, hxy⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hxy
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩
      · dsimp [det]
        rw [← h1, ← h2]
        ring
      · dsimp [det]
        rw [← h1, ← h2]
        ring
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      refine ⟨x, y, Prod.ext ?_ ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        apply mul_left_cancel₀ hdet
        calc
          det a b * (x * a.1 + y * b.1) = (det a b * x) * a.1 + (det a b * y) * b.1 := by ring
          _ = det c b * a.1 + det a c * b.1 := by rw [← hx, ← hy]
          _ = det a b * c.1 := by dsimp [det]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        apply mul_left_cancel₀ hdet
        calc
          det a b * (x * a.2 + y * b.2) = (det a b * x) * a.2 + (det a b * y) * b.2 := by ring
          _ = det c b * a.2 + det a c * b.2 := by rw [← hx, ← hy]
          _ = det a b * c.2 := by dsimp [det]; ring
  · have hdet0 : det a b = 0 := not_not.mp hdet
    rw [if_neg hdet]
    by_cases h1 : a.1 ≠ 0 ∨ b.1 ≠ 0
    · rw [if_pos h1]
      constructor
      · rintro ⟨x, y, hxy⟩
        obtain ⟨h_fst, h_snd⟩ := Prod.ext_iff.mp hxy
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at h_fst h_snd
        refine ⟨?_, ?_, ?_⟩
        · dsimp [det] at hdet0 ⊢
          rw [← h_fst, ← h_snd]
          linear_combination y * hdet0
        · dsimp [det] at hdet0 ⊢
          rw [← h_fst, ← h_snd]
          linear_combination -x * hdet0
        · rw [← h_fst]
          exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left a.1 b.1) x)
            (dvd_mul_of_dvd_right (Int.gcd_dvd_right a.1 b.1) y)
      · rintro ⟨hac, hbc, k, hk⟩
        let x : ℤ := k * Int.gcdA a.1 b.1
        let y : ℤ := k * Int.gcdB a.1 b.1
        have hfst : x * a.1 + y * b.1 = c.1 := by
          rw [hk]
          linear_combination k * (Int.gcd_eq_gcd_ab a.1 b.1).symm
        have hsnd : x * a.2 + y * b.2 = c.2 := by
          dsimp [det] at hdet0 hac hbc
          rcases h1 with ha1 | hb1
          · apply mul_left_cancel₀ ha1
            linear_combination a.2 * hfst + y * hdet0 - hac
          · apply mul_left_cancel₀ hb1
            linear_combination b.2 * hfst - x * hdet0 - hbc
        refine ⟨x, y, Prod.ext ?_ ?_⟩
        · simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using hfst
        · simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using hsnd
    · rw [if_neg h1]
      obtain ⟨ha1, hb1⟩ : a.1 = 0 ∧ b.1 = 0 := by
        simpa [not_or] using h1
      by_cases h2 : a.2 ≠ 0 ∨ b.2 ≠ 0
      · rw [if_pos h2]
        constructor
        · rintro ⟨x, y, hxy⟩
          obtain ⟨h_fst, h_snd⟩ := Prod.ext_iff.mp hxy
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at h_fst h_snd
          refine ⟨?_, ?_⟩
          · simp [ha1, hb1] at h_fst
            exact h_fst.symm
          · rw [← h_snd]
            exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left a.2 b.2) x)
              (dvd_mul_of_dvd_right (Int.gcd_dvd_right a.2 b.2) y)
        · rintro ⟨hc1, k, hk⟩
          let x : ℤ := k * Int.gcdA a.2 b.2
          let y : ℤ := k * Int.gcdB a.2 b.2
          have hsnd : x * a.2 + y * b.2 = c.2 := by
            rw [hk]
            linear_combination k * (Int.gcd_eq_gcd_ab a.2 b.2).symm
          refine ⟨x, y, Prod.ext ?_ ?_⟩
          · simp [Prod.fst_add, ha1, hb1, hc1]
          · simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using hsnd
      · rw [if_neg h2]
        obtain ⟨ha2, hb2⟩ : a.2 = 0 ∧ b.2 = 0 := by
          simpa [not_or] using h2
        constructor
        · rintro ⟨x, y, hxy⟩
          obtain ⟨h_fst, h_snd⟩ := Prod.ext_iff.mp hxy
          simp [Prod.fst_add, Prod.snd_add, ha1, hb1, ha2, hb2] at h_fst h_snd
          exact Prod.ext h_fst.symm h_snd.symm
        · intro hc0
          refine ⟨0, 0, ?_⟩
          exact Prod.ext (by simp [hc0]) (by simp [hc0])

end OMA.P_mo_83880

theorem OMA.solution : type_of% @OMA.S_mo_83880.main :=
  OMA.P_mo_83880.solve_main
