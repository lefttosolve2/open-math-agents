import OMAStatements.S_mo_182939
import Mathlib

/-!
For the finite formula, polarize the product of evaluations of a Wronskian.
For the obstruction, compare a zero column list with one modified column.
On sign-valued rows the ratio is affine in the number of negative signs.
It fails the rectangular multiplicativity required of a Cauchy product.

Desk note 2283437 reports a related squarefree coefficient approach. Here all
resultants are over the complex numbers and there is no coefficient operation.
-/

open Finset Polynomial OMA.S_mo_182939

namespace OMA.P_mo_182939

variable {n : ℕ}

private lemma sign_sq (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> simp [signVal]

private lemma sign_flip (b : Bool) : signVal (!b) = - signVal b := by
  cases b <;> simp [signVal]

/-- A map missing a row gives zero after summing over signs. -/
private lemma cancelMissing (f : Fin n → Fin n) (i : Fin n) (hi : ∀ j, f j ≠ i) :
    (∑ e : Fin n → Bool, (∏ k, signVal (e k)) * ∏ j, signVal (e (f j))) = 0 := by
  let flip (e : Fin n → Bool) := Function.update e i (!e i)
  have inv : Function.Involutive flip := by
    intro e
    funext k
    by_cases h : k = i
    · subst k
      simp [flip]
    · simp [flip, h]
  let term (e : Fin n → Bool) := (∏ k, signVal (e k)) * ∏ j, signVal (e (f j))
  have neg (e : Fin n → Bool) : term (flip e) = -term e := by
    have ho : (∏ k ∈ univ.erase i, signVal (flip e k)) =
        ∏ k ∈ univ.erase i, signVal (e k) := by
      exact prod_congr rfl fun k hk => by simp [flip, (mem_erase.mp hk).1]
    have hf : (∏ j, signVal (flip e (f j))) = ∏ j, signVal (e (f j)) :=
      prod_congr rfl fun j _ => by simp [flip, hi j]
    unfold term
    rw [hf, ← mul_prod_erase _ (fun k => signVal (flip e k)) (mem_univ i),
      ← mul_prod_erase _ (fun k => signVal (e k)) (mem_univ i), ho]
    simp [flip, sign_flip]
  have h := Equiv.sum_comp (Equiv.ofBijective flip inv.bijective) term
  change (∑ e, term (flip e)) = ∑ e, term e at h
  simp_rw [neg, sum_neg_distrib] at h
  change (∑ e, term e) = 0
  linear_combination (-1 / 2 : ℂ) * h

private lemma signFilter (f : Fin n → Fin n) :
    (∑ e : Fin n → Bool, (∏ k, signVal (e k)) * ∏ j, signVal (e (f j))) =
    if Function.Bijective f then (2 : ℂ) ^ n else 0 := by
  classical
  by_cases h : Function.Bijective f
  · rw [if_pos h]
    have hh (e : Fin n → Bool) : (∏ j, signVal (e (f j))) = ∏ k, signVal (e k) :=
      (Equiv.ofBijective f h).prod_comp (fun i => signVal (e i))
    simp_rw [hh, ← prod_mul_distrib, sign_sq]
    simp
  · rw [if_neg h]
    have ht : ¬ Function.Surjective f := fun hs => h (Finite.surjective_iff_bijective.mp hs)
    obtain ⟨i, hi⟩ := not_forall.mp ht
    exact cancelMissing f i (fun j hji => hi ⟨j, hji⟩)

-- Related integer polarization (adapted to all signs, using a missing-row involution).
-- Source: https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Outside/L_lib_452.lean#L102-L155 (via LTS Wiki)
private lemma signedPermanent (M : Matrix (Fin n) (Fin n) ℂ) :
    (∑ e : Fin n → Bool, (∏ i, signVal (e i)) *
      ∏ j, ∑ i, signVal (e i) * M i j) = 2 ^ n * M.permanent := by
  classical
  have expand (e : Fin n → Bool) :
      (∏ j, ∑ i, signVal (e i) * M i j) =
      ∑ f : Fin n → Fin n, (∏ j, signVal (e (f j))) * ∏ j, M (f j) j := by
    rw [Fintype.prod_sum (fun j i => signVal (e i) * M i j)]
    exact sum_congr rfl fun f _ => prod_mul_distrib
  simp_rw [expand, mul_sum]
  rw [sum_comm]
  have coeff (f : Fin n → Fin n) :
      (∑ e : Fin n → Bool, (∏ i, signVal (e i)) *
        ((∏ j, signVal (e (f j))) * ∏ j, M (f j) j)) =
      if Function.Bijective f then 2 ^ n * ∏ j, M (f j) j else 0 := by
    simp_rw [← mul_assoc, ← sum_mul, signFilter]
    split <;> simp
  simp_rw [coeff]
  rw [← sum_filter, Matrix.permanent, mul_sum]
  symm
  refine sum_bij (fun σ _ => ⇑σ) ?_ ?_ ?_ ?_
  · exact fun σ _ => mem_filter.mpr ⟨mem_univ _, σ.bijective⟩
  · intro σ _ τ _ h
    exact Equiv.ext (congrFun h)
  · intro f hf
    exact ⟨Equiv.ofBijective f (mem_filter.mp hf).2, mem_univ _, rfl⟩
  · exact fun _ _ => rfl

private lemma resultantEval (w : Fin n → ℂ) (p : ℂ[X]) :
    resultant (rootsPoly w) p = ∏ j, p.eval (w j) := by
  unfold rootsPoly
  rw [resultant_prod_left _ _ _ _ (by simp) le_rfl]
  exact prod_congr rfl fun j _ => by simp

private lemma rootsFactor (z : Fin n → ℂ) (i : Fin n) :
    rootsPoly z = (X - C (z i)) * ∏ k ∈ univ.erase i, (X - C (z k)) :=
  (mul_prod_erase _ (fun k => X - C (z k)) (mem_univ i)).symm

private lemma kernelTerm (p : ℂ[X]) (a s : ℂ) :
    wronskian (C s * p) ((X - C a) * p) = C s * p ^ 2 := by
  simp only [wronskian, derivative_mul, derivative_sub, derivative_C, derivative_X]
  ring

private lemma wronskianEval (z : Fin n → ℂ) (e : Fin n → Bool)
    (x : ℂ) (h : ∀ i, z i ≠ x) :
    (wronskian (signedPoly z e) (rootsPoly z)).eval x =
      (rootsPoly z).eval x ^ 2 * ∑ i, signVal (e i) * (1 / (z i - x) ^ 2) := by
  have lin (u : Fin n → ℂ[X]) (p : ℂ[X]) :
      wronskian (∑ i, u i) p = ∑ i, wronskian (u i) p := by
    simp only [wronskian, map_sum, sum_mul, sum_sub_distrib]
  rw [signedPoly, lin, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [rootsFactor z i, kernelTerm]
  simp only [eval_mul, eval_pow, eval_C, eval_sub, eval_X]
  have hx := sub_ne_zero.mpr (h i)
  field_simp
  ring

private lemma formula (z w : Fin n → ℂ) (h : ∀ i j, z i ≠ w j) :
    value z w = closedForm z w := by
  let D := resultant (rootsPoly w) (rootsPoly z)
  have hd : D ≠ 0 := by
    unfold D
    rw [resultantEval]
    refine prod_ne_zero_iff.mpr fun j _ => ?_
    rw [rootsPoly, eval_prod]
    exact prod_ne_zero_iff.mpr fun i _ => by simpa [sub_ne_zero] using (h i j).symm
  have step (e : Fin n → Bool) :
      (∏ i, signVal (e i)) *
        resultant (rootsPoly w) (wronskian (signedPoly z e) (rootsPoly z)) =
      D ^ 2 * ((∏ i, signVal (e i)) *
        ∏ j, ∑ i, signVal (e i) * (1 / (z i - w j) ^ 2)) := by
    unfold D
    rw [resultantEval, resultantEval]
    simp_rw [fun j => wronskianEval z e (w j) (fun i => h i j)]
    rw [prod_mul_distrib, ← prod_pow]
    ring
  unfold closedForm
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero n (by norm_num)) (pow_ne_zero 2 hd))).mpr
  simp_rw [step, ← mul_sum]
  have hp := signedPermanent (Matrix.of fun i j => 1 / (z i - w j) ^ 2)
  simp only [Matrix.of_apply] at hp
  rw [hp]
  unfold value D
  ring

/-- Double counting the permutations with a prescribed value in one column. -/
private lemma countColumn (a : Fin n) (g : Fin n → ℂ) :
    (n : ℂ) * (∑ σ : Equiv.Perm (Fin n), g (σ a)) =
      (n.factorial : ℂ) * ∑ i, g i := by
  calc
    _ = ∑ _j : Fin n, ∑ σ : Equiv.Perm (Fin n), g (σ a) := by simp
    _ = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), g (σ j) := by
      refine sum_congr rfl fun j _ => ?_
      simpa [Equiv.Perm.mul_apply] using
        Equiv.sum_comp (Equiv.mulRight (Equiv.swap j a)) (fun σ : Equiv.Perm (Fin n) => g (σ j))
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ i, g i := by
      rw [sum_comm]
      exact sum_congr rfl fun σ _ => Equiv.sum_comp σ g
    _ = _ := by simp [Fintype.card_perm]

private def column (a : Fin n) (t : ℂ) (j : Fin n) : ℂ :=
  if j = a then t else 0

private lemma singleColumn (z : Fin n → ℂ) (hz : ∀ i, z i ^ 2 = 1)
    (a : Fin n) (t : ℂ) :
    (n : ℂ) * value z (column a t) =
      (n.factorial : ℂ) * ∑ i, 1 / (z i - t) ^ 2 := by
  rw [← countColumn a (fun i => 1 / (z i - t) ^ 2)]
  congr 1
  unfold value Matrix.permanent
  refine sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply]
  rw [← mul_prod_erase _ _ (mem_univ a)]
  have one : (∏ j ∈ univ.erase a, 1 / (z (σ j) - column a t j) ^ 2) = 1 := by
    refine prod_eq_one fun j hj => ?_
    simp [column, (mem_erase.mp hj).1, hz]
  rw [one, mul_one]
  simp [column]

private def rows (a b : Fin n) (x y : ℂ) (i : Fin n) : ℂ :=
  if i = a then x else if i = b then y else 1

private lemma squareRows (a b : Fin n) (x y : ℂ) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) :
    ∀ i, rows a b x y i ^ 2 = 1 := by
  intro i
  unfold rows
  split_ifs <;> simp [hx, hy]

private lemma twoColumns (a b : Fin n) (hab : a ≠ b)
    (x y : ℂ) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (t : ℂ) :
    (n : ℂ) * value (rows a b x y) (column a t) =
      (n.factorial : ℂ) * (((n : ℂ) - 2) * (1 / (1 - t) ^ 2) +
        1 / (x - t) ^ 2 + 1 / (y - t) ^ 2) := by
  rw [singleColumn _ (squareRows a b x y hx hy)]
  let g := fun u : ℂ => 1 / (u - t) ^ 2
  have step (i : Fin n) : 1 / (rows a b x y i - t) ^ 2 =
      g 1 + (if i = a then g x - g 1 else 0) + (if i = b then g y - g 1 else 0) := by
    by_cases ha : i = a
    · subst i
      simp [rows, hab, g]
    · by_cases hb : i = b
      · subst i
        simp [rows, ha, g]
      · simp [rows, ha, hb, g]
  congr 1
  simp_rw [step, sum_add_distrib]
  simp [g]
  ring

/-- Multiplicative rectangle identity for a product of one-row factors. -/
private lemma rectangle (a b : Fin n) (B : Fin n → ℂ → ℂ) :
    (∏ i, B i (rows a b 1 1 i)) * (∏ i, B i (rows a b (-1) (-1) i)) =
    (∏ i, B i (rows a b 1 (-1) i)) * (∏ i, B i (rows a b (-1) 1 i)) := by
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold rows
  split_ifs <;> ring

private lemma noProduct (n : ℕ) (hn : 2 ≤ n) : ¬ CauchyProduct n := by
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin n, a ≠ b :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  rintro ⟨A, B, h⟩
  let v := fun x y t : ℂ => (n : ℂ) * value (rows a b x y) (column a t)
  have factor (x y t : ℂ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
      (ht : t = 0 ∨ t = 2) :
      v x y t = n * (A (rows a b x y) * ∏ i, B (column a t) i (rows a b x y i)) := by
    unfold v
    rw [h]
    intro i j
    unfold rows column
    split_ifs <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      rcases ht with rfl | rfl <;> norm_num
  have cross :
      v 1 1 2 * v (-1) (-1) 2 * (v 1 (-1) 0 * v (-1) 1 0) =
      v 1 (-1) 2 * v (-1) 1 2 * (v 1 1 0 * v (-1) (-1) 0) := by
    simp only [factor _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inr rfl),
      factor _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inr rfl),
      factor _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl),
      factor _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inl rfl),
      factor _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inr rfl),
      factor _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inr rfl),
      factor _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl),
      factor _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)]
    have rearrange (p q r s : ℂ) : n * (p * q) * (n * (r * s)) =
        (n : ℂ) ^ 2 * (p * r) * (q * s) := by ring
    rw [rearrange, rearrange, rearrange, rearrange,
      rectangle a b (B (column a 2)), rectangle a b (B (column a 0))]
    ring
  have h1 : (1 : ℂ) ^ 2 = 1 := by norm_num
  have hm : (-1 : ℂ) ^ 2 = 1 := by norm_num
  unfold v at cross
  simp only [twoColumns a b hab 1 1 h1 h1, twoColumns a b hab (-1) (-1) hm hm,
    twoColumns a b hab 1 (-1) h1 hm, twoColumns a b hab (-1) 1 hm h1] at cross
  have impossible : (n.factorial : ℂ) ^ 4 * (n : ℂ) ^ 2 = 0 := by
    norm_num only at cross
    linear_combination (-81 / 64 : ℂ) * cross
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hn') impossible

end OMA.P_mo_182939

open OMA.P_mo_182939

theorem OMA.solution : type_of% @OMA.S_mo_182939.main :=
  ⟨fun _ z w h => formula z w h, noProduct⟩
