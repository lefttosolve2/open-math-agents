import OMAStatements.S_mo_510333
import Mathlib
open OMA.S_mo_510333

theorem OMA.S_mo_510333.qBinom_zero_of_lt (q : ℕ) : ∀ n k, n < k → qBinom q n k = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, k + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    rw [qBinom, OMA.S_mo_510333.qBinom_zero_of_lt q n (k + 1) (by omega),
      OMA.S_mo_510333.qBinom_zero_of_lt q n k (by omega)]
    simp

theorem OMA.S_mo_510333.qBinom_self (q : ℕ) : ∀ n, qBinom q n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [qBinom, OMA.S_mo_510333.qBinom_zero_of_lt q n (n + 1) (by omega),
      OMA.S_mo_510333.qBinom_self q n]
    simp

theorem OMA.S_mo_510333.qBinom_one (q : ℕ) : ∀ n, qBinom q (n + 1) 1 = ∑ i : Fin (n + 1), q ^ i.val
  | 0 => by simp [qBinom]
  | n + 1 => by
    have h : ∑ i : Fin (n + 1), q ^ (i.val + 1) = q * ∑ i : Fin (n + 1), q ^ i.val := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [qBinom, OMA.S_mo_510333.qBinom_one q n,
      Fin.sum_univ_succ (f := fun i : Fin (n + 2) => q ^ i.val)]
    simp only [Fin.val_zero, Fin.val_succ, h, qBinom]
    ring

/-- Joins of non-bottom elements are non-bottom, so nestedness is just being a chain; the
Drinfeld and De Concini–Procesi conditions agree by testing singletons; the blow-up chart and
Rees identities are direct algebra, and the q-binomial counts follow from the recursion. -/
theorem OMA.solution : type_of% @OMA.S_mo_510333.main := by
  refine ⟨fun S => ?_, fun ι n v => ?_, ⟨?_, ?_, ?_⟩, ⟨?_, OMA.S_mo_510333.qBinom_one, ?_, ?_,
    OMA.S_mo_510333.qBinom_self⟩⟩
  · constructor
    · rintro ⟨hS, h⟩
      refine ⟨hS, fun x hx y hy => h x hx y hy ?_⟩
      intro hxy
      apply hS hx
      exact le_bot_iff.mp (hxy ▸ le_sup_left)
    · rintro ⟨hS, h⟩
      exact ⟨hS, fun x hx y hy _ => h x hx y hy⟩
  · constructor
    · rintro h W ⟨w, hw, hw0⟩
      exact ⟨w, hw, h w hw0⟩
    · intro h w hw0
      obtain ⟨w', hw', hne⟩ := h {w} ⟨w, rfl, hw0⟩
      rw [Set.mem_singleton_iff.mp hw'] at hne
      exact hne
  · intro K _ n i t y hy
    constructor
    · intro h
      have := congrFun h i
      simpa [bl0Map, hy] using this
    · rintro rfl
      funext j; simp [bl0Map]
  · intro K _ n c t y
    simp only [dotProd, bl0Map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  · intro K _ n j t y hy
    refine ⟨by simp [bl0Transition, hy], ?_⟩
    funext k
    simp only [bl0Transition, bl0Map]
    field_simp
  · intro R _ _ h hh
    refine ⟨fun k r s hrs => ?_, fun k m r s => ?_⟩
    · simp only [reesMap] at hrs
      exact mul_right_cancel₀ (pow_ne_zero k hh) hrs
    · simp only [reesMap, pow_add]; ring
  · intro q
    simp [boundaryDivisorCount, qBinom]
  · intro q
    simp [boundaryDivisorCount, qBinom, Fin.sum_univ_two]
    ring
