import OMAStatements.S_mo_499148
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open OMA.S_mo_499148
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_499148.main := fun n E hE => by
  classical
  let I := Fin (n + 1) × Fin (n + 1); let m := (n + 1) * (n + 1); let p₀ : I := (0, 0)
  have hc : (Finset.univ : Finset I).card = m := by simp [I, m]
  have hm : 0 < m := by dsimp [m]; positivity
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have he : ((Finset.univ : Finset I).erase p₀).card = m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), hc]
  have hb (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : (nearZero A).card ≤ m := hc ▸ Finset.card_le_card (Finset.filter_subset _ _)
  have hf (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hA : (nearZero A).card = m) : squareSum A < m := by
    have hset : nearZero A = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hA, hc])
    have hs (p : I) : A p.1 p.2 ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr (Finset.mem_filter.mp (hset.symm ▸ Finset.mem_univ p)).2.2
    simpa [squareSum, hc] using Finset.sum_lt_sum (s := (Finset.univ : Finset I)) (g := fun _ => (1 : ℝ)) (fun p _ => (hs p).le) ⟨p₀, Finset.mem_univ _, hs p₀⟩
  change (∀ A, squareSum A = E → (nearZero A).card ≤ maxCount (n + 1) E) ∧ _
  by_cases hz : E = 0
  · subst E; simp only [maxCount]
    refine ⟨fun A hA => ?_, ⟨0, fun _ _ => le_rfl, by simp [squareSum], by simp [nearZero]⟩⟩
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset I)) (f := fun p : I => A p.1 p.2 ^ 2) fun _ _ => sq_nonneg _).mp hA
    have hem : nearZero A = ∅ := by
      ext p
      have he' : A p.1 p.2 = 0 := by simpa [pow_two] using h0 p (Finset.mem_univ _)
      simp [nearZero, he']
    simp [hem]
  · by_cases hs : E < m
    · have hd : 0 < E / m := div_pos (lt_of_le_of_ne hE (Ne.symm hz)) hmR
      let r := Real.sqrt (E / m); have hr : 0 < r := Real.sqrt_pos.mpr hd; have hr2 : r ^ 2 = E / m := Real.sq_sqrt hd.le
      let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun _ _ => r
      have hr1 : r < 1 := (sq_lt_one_iff₀ hr.le).mp (by rw [hr2]; exact (div_lt_one hmR).mpr hs)
      have hcard : (nearZero A).card = m := by
        rw [show nearZero A = Finset.univ by ext p; simp [nearZero, A, hr.ne', abs_of_pos hr, hr1], hc]
      rw [show maxCount (n + 1) E = m by change (if E = 0 then 0 else if E < m then m else m - 1) = m; rw [if_neg hz, if_pos hs]]
      exact ⟨fun B _ => hb B, ⟨A, fun _ _ => hr.le, by change (∑ _ : I, r ^ 2) = E; simp [hc, hr2, mul_div_cancel₀, hmR.ne'], hcard⟩⟩
    · have := le_of_not_gt hs
      have h1 : 1 ≤ E - ((m - 1 : ℕ) : ℝ) / 4 := by
        rw [Nat.cast_sub (show 1 ≤ m by omega)]; push_cast
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      let r := Real.sqrt (E - ((m - 1 : ℕ) : ℝ) / 4)
      have hr : 1 ≤ r := Real.le_sqrt_of_sq_le (by simpa using h1); have hr2 : r ^ 2 = E - ((m - 1 : ℕ) : ℝ) / 4 := Real.sq_sqrt (by linarith)
      let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j => if (i, j) = p₀ then r else 1 / 2
      have hA : squareSum A = E := by
        change (∑ p : I, (if p = p₀ then r else 1 / 2) ^ 2) = E; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p₀)]
        rw [show (∑ p ∈ (Finset.univ : Finset I).erase p₀, (if p = p₀ then r else 1 / 2) ^ 2) = ((m - 1 : ℕ) : ℝ) / 4 by
          rw [Finset.sum_congr rfl (g := fun _ => (1 / 2 : ℝ) ^ 2) fun p hp => by rw [if_neg (Finset.mem_erase.mp hp).1]]; simp [he]; ring,
          if_pos rfl, hr2]
        ring
      have hcard : (nearZero A).card = m - 1 := by
        rw [show nearZero A = (Finset.univ : Finset I).erase p₀ by
          ext p; change p ∈ nearZero A ↔ p ∈ (Finset.univ : Finset I).erase p₀
          by_cases hp : p = p₀
          · subst p; simp [nearZero, A, abs_of_nonneg (zero_le_one.trans hr), not_lt.mpr hr]
          · norm_num [nearZero, A, hp], he]
      rw [show maxCount (n + 1) E = m - 1 by change (if E = 0 then 0 else if E < m then m else m - 1) = m - 1; rw [if_neg hz, if_neg hs]]
      exact ⟨fun B hB => by have hne : (nearZero B).card ≠ m := fun h => hs (hB ▸ hf B h); have := hb B; omega,
        ⟨A, fun _ _ => by dsimp [A]; split <;> linarith, hA, hcard⟩⟩
