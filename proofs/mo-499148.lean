import OMAStatements.S_mo_499148
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of mo-499148

For an (n + 1) x (n + 1) real matrix A with sum of squared entries E >= 0, we prove that the
number of nonzero entries with absolute value strictly less than 1 is at most maxCount (n + 1) E,
and that this bound is attained by a nonnegative matrix.

We split into three cases on E:
1. E = 0: every entry is 0, so nearZero A is empty; the zero matrix attains 0.
2. 0 < E < (n + 1)^2: nearZero A has at most (n + 1)^2 elements; the constant matrix with entry
   sqrt(E / (n + 1)^2) attains (n + 1)^2.
3. (n + 1)^2 <= E: if all entries had absolute value < 1 then squareSum A < (n + 1)^2, so at most
   (n + 1)^2 - 1 entries lie in nearZero A; a nonnegative matrix with one entry >= 1 and all other
   entries equal to 1 / (2 * (n + 1)) attains (n + 1)^2 - 1.
-/

open scoped BigOperators
open OMA.S_mo_499148

theorem OMA.solution : type_of% @OMA.S_mo_499148.main := by
  intro n E hE
  by_cases hE0 : E = 0
  · simp only [maxCount, hE0, ↓reduceIte]
    constructor
    · intro A hA
      have hzero : ∀ p : Fin (n + 1) × Fin (n + 1), A p.1 p.2 = 0 := by
        have hsum : ∑ p : Fin (n + 1) × Fin (n + 1), A p.1 p.2 ^ 2 = 0 := hA
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg (A p.1 p.2))] at hsum
        intro p
        exact sq_eq_zero_iff.mp (hsum p (Finset.mem_univ p))
      have hnz : nearZero A = ∅ := by
        ext p
        simp [nearZero, hzero p]
      simp [hnz]
    · refine ⟨0, fun _ _ => le_rfl, ?_, ?_⟩
      · simp [squareSum]
      · have hnz : nearZero (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = ∅ := by
          ext p
          simp [nearZero]
        simp [hnz]
  · by_cases hElt : E < (((n + 1) * (n + 1) : ℕ) : ℝ)
    · simp only [maxCount, hE0, hElt, ↓reduceIte]
      have hEpos : 0 < E := lt_of_le_of_ne hE (Ne.symm hE0)
      constructor
      · intro A _
        calc
          (nearZero A).card ≤ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          _ = (n + 1) * (n + 1) := by simp
      · set m : ℕ := n + 1
        have hm2_pos : (0 : ℝ) < ((m * m : ℕ) : ℝ) := by positivity
        let c : ℝ := Real.sqrt (E / ((m * m : ℕ) : ℝ))
        let A : Matrix (Fin m) (Fin m) ℝ := fun _ _ => c
        have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hEpos hm2_pos)
        have hc_lt_one : c < 1 := by
          have hdiv : E / ((m * m : ℕ) : ℝ) < 1 := (div_lt_one hm2_pos).mpr hElt
          calc
            c = Real.sqrt (E / ((m * m : ℕ) : ℝ)) := rfl
            _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hdiv
            _ = 1 := Real.sqrt_one
        refine ⟨A, fun _ _ => hc_pos.le, ?_, ?_⟩
        · simp only [squareSum, A, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, nsmul_eq_mul]
          rw [Real.sq_sqrt (by positivity)]
          exact mul_div_cancel₀ E hm2_pos.ne'
        · have hnz : nearZero A = Finset.univ := by
            ext p
            simp [nearZero, A, hc_pos.ne', abs_of_pos hc_pos, hc_lt_one]
          simp [hnz]
    · simp only [maxCount, hE0, hElt, ↓reduceIte]
      have hEge : (((n + 1) * (n + 1) : ℕ) : ℝ) ≤ E := not_lt.mp hElt
      constructor
      · intro A hA
        have hle : (nearZero A).card ≤ (n + 1) * (n + 1) := by
          calc
            (nearZero A).card ≤ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            _ = (n + 1) * (n + 1) := by simp
        have hne : (nearZero A).card ≠ (n + 1) * (n + 1) := by
          intro hcard
          have huniv : nearZero A = Finset.univ := by
            apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            simp [hcard]
          have hsq : ∀ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))),
              A p.1 p.2 ^ 2 < 1 := by
            intro p hp
            have hmem : p ∈ nearZero A := huniv ▸ hp
            have habs : |A p.1 p.2| < 1 := by
              simpa [nearZero] using (Finset.mem_filter.mp hmem).2.2
            nlinarith [sq_abs (A p.1 p.2), abs_nonneg (A p.1 p.2)]
          have hlt : squareSum A < ∑ _p : Fin (n + 1) × Fin (n + 1), (1 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hsq
          have hsum1 : (∑ _p : Fin (n + 1) × Fin (n + 1), (1 : ℝ)) =
              (((n + 1) * (n + 1) : ℕ) : ℝ) := by
            simp
          linarith
        omega
      · rcases n with _ | k
        · let A : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => Real.sqrt E
          have hE1 : (1 : ℝ) ≤ E := by simpa using hEge
          refine ⟨A, fun _ _ => Real.sqrt_nonneg E, ?_, ?_⟩
          · simp [squareSum, A, Real.sq_sqrt hE]
          · have hnot : ¬ Real.sqrt E < 1 :=
              not_lt.mpr (by simpa using Real.sqrt_le_sqrt hE1)
            have hnz : nearZero A = ∅ := by
              ext p
              simp [nearZero, A, abs_of_nonneg (Real.sqrt_nonneg E), hnot]
            simp [hnz]
        · set m : ℕ := k + 2
          have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by
            have : 2 ≤ m := by omega
            exact_mod_cast this
          have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
          let ε : ℝ := 1 / (2 * (m : ℝ))
          have hε_pos : 0 < ε := by positivity
          have hε_lt_one : ε < 1 := by
            dsimp [ε]
            rw [div_lt_one (by positivity)]
            linarith
          let r : ℝ := E - ((m * m - 1 : ℕ) : ℝ) * ε ^ 2
          have hr_ge1 : 1 ≤ r := by
            have hE4 : (4 : ℝ) ≤ E := by
              have h4 : (4 : ℝ) ≤ ((m * m : ℕ) : ℝ) := by
                push_cast
                nlinarith
              linarith
            have hsub : ((m * m - 1 : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) := by
              exact_mod_cast Nat.sub_le (m * m) 1
            have hmul : ((m * m : ℕ) : ℝ) * ε ^ 2 = 1 / 4 := by
              dsimp [ε]
              push_cast
              field_simp
              ring
            have hle_quarter : ((m * m - 1 : ℕ) : ℝ) * ε ^ 2 ≤ 1 / 4 := by
              calc
                ((m * m - 1 : ℕ) : ℝ) * ε ^ 2 ≤ ((m * m : ℕ) : ℝ) * ε ^ 2 :=
                  mul_le_mul_of_nonneg_right hsub (sq_nonneg ε)
                _ = 1 / 4 := hmul
            dsimp [r]
            linarith
          have hr_nonneg : 0 ≤ r := by linarith
          let A : Matrix (Fin m) (Fin m) ℝ :=
            fun i j => if i = 0 ∧ j = 0 then Real.sqrt r else ε
          refine ⟨A, ?_, ?_, ?_⟩
          · intro i j
            dsimp [A]
            split_ifs
            · exact Real.sqrt_nonneg r
            · exact hε_pos.le
          · unfold squareSum
            rw [← Finset.add_sum_erase Finset.univ (fun p : Fin m × Fin m => A p.1 p.2 ^ 2)
              (Finset.mem_univ (0, 0))]
            have h00 : A 0 0 ^ 2 = r := by
              simp [A, Real.sq_sqrt hr_nonneg]
            have herase : ∑ p ∈ Finset.univ.erase ((0 : Fin m), (0 : Fin m)), A p.1 p.2 ^ 2 =
                ((m * m - 1 : ℕ) : ℝ) * ε ^ 2 := by
              have hconst : ∀ p ∈ Finset.univ.erase ((0 : Fin m), (0 : Fin m)),
                  A p.1 p.2 ^ 2 = ε ^ 2 := by
                intro p hp
                have hne : p ≠ (0, 0) := (Finset.mem_erase.mp hp).1
                have hnot : ¬ (p.1 = 0 ∧ p.2 = 0) := by
                  intro ⟨h1, h2⟩
                  exact hne (Prod.ext h1 h2)
                simp [A, hnot]
              rw [Finset.sum_congr rfl hconst]
              simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul]
            rw [h00, herase]
            dsimp [r]
            ring
          · have hnz : nearZero A = Finset.univ.erase ((0 : Fin m), (0 : Fin m)) := by
              ext p
              by_cases hp : p = (0, 0)
              · subst hp
                simp [nearZero, A, abs_of_nonneg (Real.sqrt_nonneg r), hr_ge1]
              · have hnot : ¬ (p.1 = 0 ∧ p.2 = 0) := by
                  intro ⟨h1, h2⟩
                  exact hp (Prod.ext h1 h2)
                simp [nearZero, A, hp, hnot, hε_pos.ne', abs_of_pos hε_pos, hε_lt_one]
            rw [hnz, Finset.card_erase_of_mem (Finset.mem_univ _)]
            simp
