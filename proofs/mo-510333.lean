import OMAStatements.S_mo_510333
import Mathlib

-- Problem: mo-510333
-- Upstream: https://mathoverflow.net/questions/510333
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_510333

open OMA.S_mo_510333

theorem qBinomAbove (q n d : ℕ) (h : n < d) : qBinom q n d = 0 := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => omega
    | succ d => rfl
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [qBinom, ih (d + 1) (by omega), ih d (by omega)]
      simp

theorem qBinomDiagonal (q n : ℕ) : qBinom q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [qBinom, qBinomAbove q n (n + 1) (by omega), ih]
    simp

theorem qBinomOne (q n : ℕ) :
    qBinom q (n + 1) 1 = ∑ i : Fin (n + 1), q ^ i.val := by
  induction n with
  | zero => simp [qBinom]
  | succ n ih =>
    rw [qBinom, ih]
    simp only [qBinom]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Nat.mul_one, Finset.mul_sum]
    exact Nat.add_comm _ _

end OMA.Aux_mo_510333

theorem OMA.solution : type_of% @OMA.S_mo_510333.main := by
  open OMA.S_mo_510333 OMA.Aux_mo_510333 in
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, qBinomOne, ?_, ?_, qBinomDiagonal⟩⟩
  · intro L _ _ S
    constructor
    · rintro ⟨hS, hn⟩
      refine ⟨hS, ?_⟩
      intro x hx y hy
      apply hn x hx y hy
      change x ⊔ y ≠ ⊥
      intro h
      exact hS hx (bot_unique (h ▸ le_sup_left))
    · rintro ⟨hS, hc⟩
      exact ⟨hS, fun x hx y hy _ => hc x hx y hy⟩
  · intro F K _ _ ι n v
    constructor
    · intro hd W hW
      obtain ⟨w, hw, hw0⟩ := hW
      exact ⟨w, hw, hd w hw0⟩
    · intro hd w hw
      obtain ⟨u, hu, hu0⟩ := hd {w} ⟨w, Set.mem_singleton w, hw⟩
      rw [Set.mem_singleton_iff.mp hu] at hu0
      exact hu0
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
    constructor
    · exact div_self hy
    · funext k
      change (t * y j) * (y k / y j) = t * y k
      field_simp [hy]
  · intro R _ _ h hh
    constructor
    · intro k r s hrs
      exact mul_right_cancel₀ (pow_ne_zero k hh) hrs
    · intro k m r s
      simp only [reesMap, pow_add]
      ring
  · intro q
    norm_num [boundaryDivisorCount, Fin.sum_univ_succ, qBinom]
  · intro q
    norm_num [boundaryDivisorCount, Fin.sum_univ_succ, qBinom]
    ring
