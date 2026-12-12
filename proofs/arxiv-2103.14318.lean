import OMAStatements.S_arxiv_2103_14318
import Mathlib

open OMA.S_arxiv_2103_14318 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14318.main := by
  let s (a : ℕ) : K := if a % 3 = 2 then -(2 : K)⁻¹ else 1
  let η (a : ℕ) : K := z ^ ((a + 1) / 3) * oddHook a * s a * (scale (2 * a) / scale a)
  have hsc (a) : scale a ≠ 0 := by simp [scale, Nat.factorial_ne_zero]
  have hh (n) : oddHook n ≠ 0 := by induction n <;> simp [oddHook, *]
  have η0 : η 0 = 1 := by simp [η, s, oddHook, hsc]
  refine ⟨η, η0, fun a => ?_, fun xs _ _ => ?_⟩
  · simp only [η, s]; split_ifs <;> simp [z, RatFunc.X_ne_zero, hh, hsc]
  · have key (a b : ℕ) : z ^ ((a + b) / 3) * core (2 * a) (2 * b)
        = z ^ ((a + 1) / 3) * z ^ ((b + 1) / 3) * s a * s b * core a b := by
      simp only [core, s]
      rw [show 2 * a % 3 = 2 * (a % 3) % 3 by omega,
        show 2 * b % 3 = 2 * (b % 3) % 3 by omega]
      have : a % 3 < 3 := by omega
      have : b % 3 < 3 := by omega
      interval_cases ha : a % 3 <;> interval_cases hb : b % 3 <;> simp [ha, hb]
      · rw [show (a + b) / 3 = (a + 1) / 3 + (b + 1) / 3 by omega, pow_add,
          show 2 * a / 3 = 2 * (a / 3) by omega, show 2 * b / 3 = 2 * (b / 3) by omega]
        push_cast
        rw [← mul_sub, ← mul_add, mul_div_mul_left _ _ (two_ne_zero : (2 : K) ≠ 0)]
      all_goals
        rw [show (a + b) / 3 = (a + 1) / 3 + (b + 1) / 3 by omega, pow_add,
          show (↑(2 * a / 3) : K) + ↑(2 * b / 3) + 1 = 2 * (↑(a / 3) + ↑(b / 3) + 1) by
            exact_mod_cast (by omega : 2 * a / 3 + 2 * b / 3 + 1 = 2 * (a / 3 + b / 3 + 1))]
        simp only [div_eq_mul_inv, mul_inv]
        ring
    have hη (k) : η k * scale k = z ^ ((k + 1) / 3) * oddHook k * s k * scale (2 * k) := by
      dsimp only [η]; rw [mul_assoc, div_mul_cancel₀ _ (hsc k)]
    have entry (a b : ℕ) : z ^ ((a + b) / 3) * oddHook a * oddHook b * twoPart (2 * a) (2 * b)
        = η a * η b * twoPart a b := by
      rw [show η a * η b * twoPart a b = η a * scale a * (η b * scale b) * core a b by
        unfold twoPart; ring, hη, hη]
      unfold twoPart
      linear_combination (oddHook a : K) * oddHook b * scale (2 * a) * scale (2 * b) * key a b
    have pe : ∀ (l : List ℕ) (j : Fin l.length),
        η (l.get j) * ((l.eraseIdx j.val).map η).prod = (l.map η).prod := by
      intro l; induction l with
      | nil => exact Fin.elim0
      | cons x t ih => exact Fin.cases (by simp) fun i => by
        simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ,
          List.eraseIdx_cons_succ, List.map_cons, List.prod_cons]
        rw [← ih i, List.get_eq_getElem]; ring
    have ps : ∀ f l, pfAux (fun a b => η a * η b * twoPart a b) f l =
        (l.map η).prod * pfAux twoPart f l := by
      intro f; induction f with
      | zero => rintro (_ | _) <;> simp [pfAux]
      | succ f ih =>
        rintro (_ | ⟨a, t⟩)
        · simp [pfAux]
        · simp only [pfAux, List.map_cons, List.prod_cons, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ih, ← pe t j]; ring
    simp only [kw, orlov, pf, entry, ps]
    have hp : ((padded xs).map η).prod = (xs.map η).prod := by
      unfold padded; split_ifs <;> simp [η0]
    rw [hp]; ring
