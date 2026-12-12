import OMAStatements.S_mo_510333
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_510333

namespace OMA.P_mo_510333

lemma qBinom_above (q n d : ℕ) (h : n < d) : qBinom q n d = 0 := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => omega
    | succ d => rfl
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [qBinom, ih (d + 1) (by omega), ih d (by omega), mul_zero, add_zero]

end OMA.P_mo_510333

open OMA.P_mo_510333

theorem OMA.solution : type_of% @OMA.S_mo_510333.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro L _ _ S
    constructor
    · rintro ⟨hS, h⟩
      refine ⟨hS, ?_⟩
      intro x hx y hy
      apply h x hx y hy
      intro hb
      exact hS hx (le_bot_iff.mp (hb ▸ le_sup_left))
    · rintro ⟨hS, h⟩
      exact ⟨hS, fun x hx y hy _ => h x hx y hy⟩
  · intro F K _ _ ι n v
    constructor
    · intro h W hW
      obtain ⟨w, hw, hw0⟩ := hW
      exact ⟨w, hw, h w hw0⟩
    · intro h w hw
      obtain ⟨u, hu, hdot⟩ := h {w} ⟨w, rfl, hw⟩
      have heq : u = w := hu
      exact heq ▸ hdot
  · intro K _ n i t y hy
    constructor
    · intro h
      simpa [bl0Map, hy] using congrFun h i
    · rintro rfl
      funext j
      simp [bl0Map]
  · intro K _ n c t y
    simp only [dotProd, bl0Map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro K _ n j t y hy
    change y j / y j = 1 ∧ bl0Map (t * y j) (fun k => y k / y j) = bl0Map t y
    refine ⟨div_self hy, ?_⟩
    funext k
    change (t * y j) * (y k / y j) = t * y k
    rw [mul_assoc, mul_comm (y j), div_mul_cancel₀ _ hy]
  · intro R _ _ h hh
    refine ⟨fun k => mul_left_injective₀ (pow_ne_zero k hh), ?_⟩
    intro k m r s
    simp only [reesMap, pow_add]
    ring
  · intro q n
    induction n with
    | zero => simp [qBinom, Fin.sum_univ_succ]
    | succ n ih =>
      rw [qBinom, Fin.sum_univ_succ, ih]
      simp [qBinom, pow_succ', ← Finset.mul_sum, add_comm]
  · intro q
    simp [boundaryDivisorCount, Fin.sum_univ_succ, qBinom, pow_succ] <;> ring
  · intro q
    simp [boundaryDivisorCount, Fin.sum_univ_succ, qBinom, pow_succ] <;> ring
  · intro q n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [qBinom, qBinom_above q n (n + 1) (Nat.lt_succ_self n), ih, mul_zero, zero_add]
