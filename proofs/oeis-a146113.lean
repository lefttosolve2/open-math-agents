import OMAStatements.S_oeis_a146113

-- First proof in PR 25907. The factorization uses the same finite-field roots.
-- The Bell operator T sends f(x) to f(x+1) + x f(x). Evaluating a factor
-- T - x at x advances the argument by one. A full circuit gives T^p - T = 1.
namespace BellOrbit
open Finset Polynomial

variable {p : ℕ} [Fact p.Prime]

private abbrev E (p : ℕ) := Module.End (ZMod p) (ZMod p → ZMod p)

private def T : E p where
  toFun f x := f (x + 1) + x * f x
  map_add' f g := by ext x; simp; ring
  map_smul' c f := by ext x; simp; ring

private lemma act (f : ZMod p → ZMod p) (x : ZMod p) : (T : E p) f x = f (x + 1) + x * f x := rfl

-- Translating the input adds the identity, giving the binomial recurrence at zero.
private lemma translate (n : ℕ) (x : ZMod p) :
    ((T ^ n : E p) 1) (x + 1) = (((T + 1) ^ n : E p) 1) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ' (T + 1)]
    simp only [Module.End.mul_apply, LinearMap.add_apply, Pi.add_apply, Module.End.one_apply, act]
    rw [ih, ih]
    ring

private lemma bell (n : ℕ) : ((T ^ n : E p) 1) 0 = (Nat.bell n : ZMod p) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ', Module.End.mul_apply, act]
      rw [zero_mul, add_zero, translate, add_comm T, (Commute.one_left T).add_pow,
        Nat.bell_succ, ← Nat.range_succ_eq_Iic]
      simp only [LinearMap.sum_apply, Finset.sum_apply, Nat.cast_sum, Nat.cast_mul, one_pow, one_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [← ih (n - i) (by omega), (Nat.cast_commute (n.choose i) (T ^ (n - i) : E p)).eq.symm]
      simp [Module.End.mul_apply]

private lemma cycle (x : ZMod p) (k : ℕ) (f : ZMod p → ZMod p) :
    (aeval (T : E p) (∏ i ∈ range k, (X - C (x + i))) f) x = f (x + k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ', mul_comm, map_mul]
    simp only [Nat.cast_zero, add_zero, map_sub, aeval_X, aeval_C, Module.End.mul_apply,
      LinearMap.sub_apply, Pi.sub_apply, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul]
    rw [act]
    simp only [add_sub_cancel_right, Nat.cast_add, Nat.cast_one,
      show ∀ i : ZMod p, x + (i + 1) = x + 1 + i from fun i => by ring]
    exact ih (x + 1)

private lemma factors (g : ZMod p ≃ ZMod p) :
    ∏ i ∈ range p, (X - C (g i)) = (X ^ p - X : (ZMod p)[X]) := by
  have hp := (Fact.out : p.Prime).one_lt
  have roots := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [ZMod.card] at roots
  have mon : (X ^ p - X : (ZMod p)[X]).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp)
  have fac := prod_multiset_X_sub_C_of_monic_of_roots_card_eq mon
    (by rw [roots, FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp]; simp)
  rw [roots] at fac
  refine Eq.trans ?_ fac
  refine prod_nbij' (fun i => g i) (fun x => (g.symm x).val) (by simp) ?_ ?_ ?_ (by simp)
  · intro i _; simpa using ZMod.val_lt (g.symm i)
  · intro i hi; simp [ZMod.val_cast_of_lt (mem_range.mp hi)]
  · intro i _; simp

private lemma touchard : (T : E p) ^ p - T = 1 := by
  apply LinearMap.ext
  intro f
  funext x
  have h := cycle x p f
  have fac := factors (Equiv.addLeft x)
  simp only [Equiv.coe_addLeft] at fac
  rw [fac, map_sub, map_pow, aeval_X, ZMod.natCast_self, add_zero] at h
  exact h

-- Frobenius gives T^(p^i) = T+i. Multiplying over i visits the same factors.
private lemma period : (T : E p) ^ (∑ i ∈ range p, p ^ i) = 1 := by
  have frob (i : ℕ) : (T : E p) ^ (p ^ i) = (T : E p) + (i : E p) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ht : (T : E p) ^ p = 1 + T := by rw [← sub_eq_iff_eq_add, touchard]
      have h := congrArg (aeval (T : E p)) (add_pow_char_pow 1 (X : (ZMod p)[X]) p i)
      simp only [map_pow, map_add, map_one, aeval_X, one_pow] at h
      rw [pow_succ' p, pow_mul, ht, h, ih, Nat.cast_succ]
      abel
  have aux (k : ℕ) : (T : E p) ^ (∑ i ∈ range k, p ^ i) =
      aeval T (∏ i ∈ range k, (X - C (-(i : ZMod p)))) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, prod_range_succ, pow_add, ih, frob]
      simp
  have fac := factors (Equiv.neg (ZMod p))
  simp only [Equiv.neg_apply] at fac
  rw [aux, fac, map_sub, map_pow, aeval_X, touchard]

theorem result (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.bell (n + ∑ i ∈ range p, p ^ i) % p = Nat.bell n % p := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [← bell, ← bell, pow_add, period, mul_one]

end BellOrbit

theorem OMA.solution : type_of% @OMA.S_oeis_a146113.main := by
  intro n
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  exact BellOrbit.result 23 n
