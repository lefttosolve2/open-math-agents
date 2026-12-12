import OMAStatements.S_mo_496608
import Mathlib

-- Reduction mo-496608.R1 of Sets of vectors with pairwise differences having product of coordinates 1
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_496608_R1

open scoped BigOperators

/-- Bound families in characteristic zero with even dimension and all products equal to one. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n m : ℕ, 0 < n →
    ∀ (K : Type) [Field K], ringChar K = 0 →
      ∀ x : Fin m → Fin (n + n) → K,
        (∀ i j, i ≠ j → (∏ k, (x i k - x j k)) = 1) → m ≤ C * n

/-- Transfer a fixed product-one configuration from arbitrarily large characteristic. -/
def H2 : Prop :=
  ∀ d m : ℕ,
    (∀ p₀ : ℕ, ∃ (K : Type) (_ : Field K), p₀ < ringChar K ∧
      ∃ x : Fin m → Fin d → K, ∀ i j, i ≠ j → (∏ k, (x i k - x j k)) = 1) →
    ∃ (K : Type) (_ : Field K), ringChar K = 0 ∧
      ∃ x : Fin m → Fin d → K, ∀ i j, i ≠ j → (∏ k, (x i k - x j k)) = 1

theorem transfer : H2 := by
  classical
  intro d m h
  choose K fieldK large x hx using h
  let (p : ℕ) : Field (K p) := fieldK p
  let A := ∀ p, K p
  -- A maximal ideal extending the eventual-zero ideal retains all the equations.
  let I : Ideal A :=
    { carrier := {f | ∃ N : ℕ, ∀ p ≥ N, f p = 0}
      zero_mem' := ⟨0, fun _ _ => rfl⟩
      add_mem' := by
        rintro f g ⟨N, hN⟩ ⟨L, hL⟩
        refine ⟨max N L, fun p hp => ?_⟩
        change f p + g p = 0
        rw [hN p (le_trans (le_max_left N L) hp), hL p (le_trans (le_max_right N L) hp),
          zero_add]
      smul_mem' := by
        rintro a f ⟨N, hN⟩
        refine ⟨N, fun p hp => ?_⟩
        change a p * f p = 0
        rw [hN p hp, mul_zero] }
  have proper : I ≠ ⊤ := by
    intro hTop
    have oneMem : (1 : A) ∈ I := hTop.symm ▸ Submodule.mem_top
    obtain ⟨N, hN⟩ := oneMem
    exact one_ne_zero (hN N le_rfl)
  obtain ⟨M, maximal, included⟩ := Ideal.exists_le_maximal I proper
  let : M.IsMaximal := maximal
  let : Field (A ⧸ M) := Ideal.Quotient.field M
  let φ := Ideal.Quotient.mk M
  let point (i : Fin m) (k : Fin d) : A := fun p => x p i k
  refine ⟨A ⧸ M, inferInstance, ?_, fun i k => φ (point i k), ?_⟩
  · -- Every positive natural number is eventually invertible in the factors.
    let q := ringChar (A ⧸ M)
    change q = 0
    by_contra hq
    let a : A := fun p => (q : K p)⁻¹
    have inverseMem : (q : A) * a - 1 ∈ I := by
      refine ⟨q, fun p hp => ?_⟩
      have nonzero : (q : K p) ≠ 0 := by
        intro hz
        exact (not_le_of_gt (lt_of_le_of_lt hp (large p)))
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (ringChar.dvd hz))
      change (q : K p) * (q : K p)⁻¹ - 1 = 0
      rw [mul_inv_cancel₀ nonzero, sub_self]
    have inverseEq : φ ((q : A) * a - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (included inverseMem)
    have castZero : (q : A ⧸ M) = 0 := (ringChar.spec (A ⧸ M) q).mpr dvd_rfl
    rw [map_sub, map_mul, map_natCast, castZero, zero_mul, map_one, zero_sub, neg_eq_zero] at inverseEq
    exact one_ne_zero inverseEq
  · intro i j hij
    have product : (∏ k, (point i k - point j k)) = 1 := by
      funext p
      let eval := Pi.evalRingHom K p
      change eval (∏ k, (point i k - point j k)) = 1
      rw [map_prod]
      exact hx p i j hij
    simpa only [map_prod, map_sub, map_one] using congrArg φ product

private theorem doubleProduct {K : Type} [Field K] {n : ℕ} {x y : Fin n → K}
    (h : (∏ k, (x k - y k)) = 1 ∨ (∏ k, (x k - y k)) = -1) :
    (∏ k : Fin (n + n), (Fin.append x x k - Fin.append y y k)) = 1 := by
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rcases h with h | h <;> rw [h] <;> simp

theorem main : H1 → H2 → type_of% @OMA.S_mo_496608.main := by
  classical
  intro h1 h2
  obtain ⟨C, hC, bound⟩ := h1
  refine ⟨C, hC, fun n hn => ?_⟩
  let m := C * n + 1
  have noZero : ¬ ∃ (K : Type) (_ : Field K), ringChar K = 0 ∧
      ∃ x : Fin m → Fin (n + n) → K, ∀ i j, i ≠ j → (∏ k, (x i k - x j k)) = 1 := by
    rintro ⟨K, fieldK, hchar, x, hx⟩
    have hm := @bound n m hn K fieldK hchar x hx
    exact Nat.not_succ_le_self (C * n) hm
  obtain ⟨p₀, noLarge⟩ : ∃ p₀ : ℕ, ¬ ∃ (K : Type) (_ : Field K), p₀ < ringChar K ∧
      ∃ x : Fin m → Fin (n + n) → K, ∀ i j, i ≠ j → (∏ k, (x i k - x j k)) = 1 := by
    by_contra h
    refine noZero (h2 (n + n) m fun p => ?_)
    by_contra noAtP
    exact h ⟨p, noAtP⟩
  refine ⟨p₀, ?_⟩
  intro K fieldK hchar S hS
  by_contra hCard
  have hm : m ≤ S.card := Nat.succ_le_of_lt (Nat.lt_of_not_ge hCard)
  let e : Fin m → S := fun i => S.equivFin.symm (Fin.castLE hm i)
  have injective : Function.Injective e :=
    S.equivFin.symm.injective.comp (Fin.castLE_injective hm)
  let x : Fin m → Fin (n + n) → K := fun i => Fin.append (e i).val (e i).val
  have products : ∀ i j, i ≠ j → (∏ k, (x i k - x j k)) = 1 := by
    intro i j hij
    have distinct : (e i).val ≠ (e j).val := fun he => hij (injective (Subtype.ext he))
    exact doubleProduct (hS _ (e i).property _ (e j).property distinct)
  rcases hchar with hz | hlarge
  · exact noZero ⟨K, fieldK, hz, x, products⟩
  · exact noLarge ⟨K, fieldK, hlarge, x, products⟩

end OMA.R_mo_496608_R1
