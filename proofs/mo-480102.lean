import OMAStatements.S_mo_480102
import Mathlib

open scoped BigOperators
open Finset

 theorem OMA.solution : type_of% @OMA.S_mo_480102.main := by
  classical
  intro k N M c X label upper w hc hu
  dsimp
  let x : (Fin k → Fin N) → ℝ := fun a => ∏ i, ((a i).val + 1 : ℝ)
  let q : (Fin k → Fin N) → ℝ := fun a => ∏ i, upper (label (a i))
  let p : (Fin k → Fin N) → ℝ := fun a => ∏ i, w i (a i)
  have happrox :
      (∑ b : Fin k → Fin M,
        if (∏ i, upper (b i)) ≤ X then
          ∏ i, ∑ a : Fin N, if label a = b i then w i a else 0
        else 0) = ∑ a : Fin k → Fin N, if q a ≤ X then p a else 0 := by
    simp_rw [Fintype.prod_sum]
    have move (P : Prop) [Decidable P] (f : (Fin k → Fin N) → ℝ) : (if P then ∑ a, f a else 0) = ∑ a, if P then f a else 0 := by by_cases h : P <;> simp [h]
    simp_rw [move]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    let b0 : Fin k → Fin M := fun i => label (a i)
    rw [Finset.sum_eq_single b0]
    · simp [b0, q, p]
    · intro b hb hne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      have h : label (a i) ≠ b i := Ne.symm hi
      split_ifs with hh
      · apply Finset.prod_eq_zero (mem_univ i)
        simp [h]
      · rfl
    · simp
  rw [happrox]
  have hxlower : ∀ a, x a ≤ q a := by
    intro a
    dsimp [x, q]
    apply Finset.prod_le_prod
    · intro i hi
      positivity
    · intro i hi
      exact (hu (a i)).1
  have hqbound : ∀ a, q a ≤ c ^ k * x a := by
    intro a
    dsimp [q, x]
    calc
      ∏ i, upper (label (a i)) ≤ ∏ i, c * ((a i).val + 1 : ℝ) := by
        apply Finset.prod_le_prod
        · intro i hi
          have hn : (0 : ℝ) ≤ (a i).val + 1 := by positivity
          exact le_trans (by positivity) (hu (a i)).1
        · intro i hi
          exact (hu (a i)).2
      _ = c ^ k * ∏ i, ((a i).val + 1 : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        simp
  have hterm : ∀ a, |(if x a ≤ X then p a else 0) - (if q a ≤ X then p a else 0)| ≤
      if X < c ^ k * x a ∧ x a ≤ X then |p a| else 0 := by
    intro a
    by_cases hx : x a ≤ X
    · by_cases hq : q a ≤ X
      · by_cases hb : X < c ^ k * x a <;> simp [hx, hq, hb]
      · have hXq : X < q a := lt_of_not_ge hq
        have hb : X < c ^ k * x a := lt_of_lt_of_le hXq (hqbound a)
        simp [hx, hq, hb]
    · by_cases hq : q a ≤ X
      · exact False.elim (hx (le_trans (hxlower a) hq))
      · simp [hx, hq]
  calc
    |(∑ a : Fin k → Fin N, (if x a ≤ X then p a else 0)) -
        ∑ a : Fin k → Fin N, (if q a ≤ X then p a else 0)| =
      |∑ a : Fin k → Fin N, ((if x a ≤ X then p a else 0) -
        (if q a ≤ X then p a else 0))| := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ a : Fin k → Fin N, |(if x a ≤ X then p a else 0) -
        (if q a ≤ X then p a else 0)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le (Finset.univ : Finset (Fin k → Fin N))
          (fun a => (if x a ≤ X then p a else 0) - (if q a ≤ X then p a else 0)))
    _ ≤ ∑ a : Fin k → Fin N, if X < c ^ k * x a ∧ x a ≤ X then |p a| else 0 :=
      Finset.sum_le_sum (fun a ha => hterm a)
