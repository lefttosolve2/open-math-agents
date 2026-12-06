import OMAStatements.S_arxiv_2507_15096

-- Problem: arxiv-2507.15096 (statement written in this run, statements/arxiv-2507.15096.lean)
-- Credit: @julianibarz

open scoped BigOperators
open Polynomial

private theorem primeFieldProduct (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    (f : ZMod p →+* K) :
    (∏ a : ZMod p, (X - C (f a))) = (X ^ p - X : K[X]) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hroots : (X ^ p - X : (ZMod p)[X]).roots = (Finset.univ : Finset (ZMod p)).val := by
    simpa only [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hm : (X ^ p - X : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp)
  have h := (GaloisField.splits_zmod_X_pow_sub_X p).eq_prod_roots_of_monic hm
  rw [hroots] at h
  change (X ^ p - X : (ZMod p)[X]) = ∏ a : ZMod p, (X - C a) at h
  simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_prod] using (congrArg (Polynomial.map f) h).symm

private theorem omittedFactorSum (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [CharP K p] (f : ZMod p →+* K) (t : K) :
    (∑ a : ZMod p, ∏ b ∈ Finset.univ.erase a, (t - f b)) = -1 := by
  have h := congrArg (fun P : K[X] => (derivative P).eval t) (primeFieldProduct p f)
  change (derivative (∏ a : ZMod p, (X - C (f a)))).eval t =
    (derivative (X ^ p - X : K[X])).eval t at h
  rw [derivative_prod_finset, derivative_sub, derivative_X_pow, derivative_X,
    CharP.cast_eq_zero K p, C_0, zero_mul, zero_sub] at h
  simpa only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
    Polynomial.eval_finsetSum, eval_prod, eval_sub, eval_X, eval_C, eval_neg, eval_one] using h

private theorem translatedProduct (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    (f : ZMod p →+* K) (t : K) (i : ℕ) :
    (∏ j ∈ Finset.range (p - 1), (t + (i : K) + (j : K))) =
      ∏ b ∈ Finset.univ.erase (1 - (i : ZMod p)), (t - f b) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hlast : (((p - 1 : ℕ) : ZMod p)) = -1 := by
    rw [Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hinj {a b : ℕ} (ha : a < p) (hb : b < p) (h : (a : ZMod p) = b) : a = b := by
    simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val h
  refine Finset.prod_bij (fun j _ => -((i : ZMod p) + j)) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro he
    have he' : (j : ZMod p) = -1 := by linear_combination -he
    have hjlast := hinj (by omega : j < p) (by omega : p - 1 < p) (he'.trans hlast.symm)
    omega
  · intro j hj k hk he
    apply hinj (by have := Finset.mem_range.mp hj; omega) (by have := Finset.mem_range.mp hk; omega)
    linear_combination -he
  · intro b hb
    let a : ZMod p := -b - (i : ZMod p)
    have ha : (a.val : ZMod p) = a := ZMod.natCast_zmod_val a
    have hlt := ZMod.val_lt a
    refine ⟨a.val, Finset.mem_range.mpr ?_, ?_⟩
    · by_contra! h
      have he : a.val = p - 1 := by omega
      apply (Finset.mem_erase.mp hb).1
      have hcast : a = -1 := by rw [← ha, he, hlast]
      dsimp [a] at hcast
      linear_combination -hcast
    · rw [ha]
      dsimp [a]
      ring
  · intro j _
    rw [map_neg, map_add, map_natCast, map_natCast, sub_neg_eq_add, add_assoc]

private theorem translatedSum (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [CharP K p] (t : K) :
    (∑ i ∈ Finset.range p, ∏ j ∈ Finset.range (p - 1), (t + (i : K) + (j : K))) = -1 := by
  let f : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  rw [← omittedFactorSum p f t]
  refine Finset.sum_bij (fun i _ => 1 - (i : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro i hi j hj he
    have he' : (i : ZMod p) = j := by linear_combination -he
    simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] using congrArg ZMod.val he'
  · intro a _
    refine ⟨(1 - a).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [ZMod.natCast_zmod_val]
    ring
  · intro i _
    exact translatedProduct p f t i

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15096.main := by
  intro p hp K hK hchar x y
  have hp' : 1 < p := hp.out.one_lt
  by_cases hy : y = 0
  · subst y
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      zero_pow (show p - 1 ≠ 0 by omega)]
  · have hxy : x / y * y = x := div_mul_cancel₀ x hy
    calc
      _ = ∑ i ∈ Finset.range p,
          (∏ j ∈ Finset.range (p - 1), (x / y + (i : K) + (j : K))) * y ^ (p - 1) := by
        apply Finset.sum_congr rfl
        intro i _
        have hpow : (∏ _j ∈ Finset.range (p - 1), y) = y ^ (p - 1) := by simp
        rw [← hpow, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j _
        rw [add_mul, add_mul, hxy]
      _ = _ := by rw [← Finset.sum_mul, translatedSum p, neg_one_mul]
