import OMAStatements.S_mo_404727
import Mathlib

open Finset Polynomial

namespace OMA.S_mo_404727

lemma expand {K : Type*} [Field K] [CharZero K] (p : ℕ) (hp : p.Prime) (ζ : K)
    (hζ : IsPrimitiveRoot ζ p) (n : ℕ) :
    (1 - ζ) ^ n = ∑ i ∈ range (p - 1), ((A p n i - A p n (p - 1) : ℤ) : K) * ζ ^ i := by
  have hp1 : 1 < p := hp.one_lt
  have hgeom : ∑ i ∈ range p, ζ ^ i = 0 := hζ.geom_sum_eq_zero hp1
  have hpp : p = (p - 1) + 1 := by omega
  have hsplit : ∀ f : ℕ → K, ∑ r ∈ range p, f r = ∑ r ∈ range (p - 1), f r + f (p - 1) := by
    intro f
    conv_lhs => rw [hpp]
    exact sum_range_succ f (p - 1)
  have hlast : ζ ^ (p - 1) = - ∑ i ∈ range (p - 1), ζ ^ i := by
    rw [hsplit] at hgeom
    linear_combination hgeom
  have h1 : (1 - ζ) ^ n = ∑ j ∈ range (n + 1), ((-1 : ℤ) ^ j * (n.choose j : ℤ) : ℤ) * ζ ^ (j % p) := by
    have : (1 - ζ) = (-ζ) + 1 := by ring
    rw [this, add_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [← pow_eq_pow_mod j hζ.pow_eq_one]
    push_cast
    rw [neg_pow]
    ring
  have h2 : ∑ j ∈ range (n + 1), (((-1 : ℤ) ^ j * (n.choose j : ℤ) : ℤ) : K) * ζ ^ (j % p)
      = ∑ r ∈ range p, ((A p n r : ℤ) : K) * ζ ^ r := by
    rw [← sum_fiberwise_of_maps_to (g := fun j => j % p) (t := range p)
      (fun j _ => mem_range.mpr (Nat.mod_lt j hp.pos))]
    refine sum_congr rfl fun r _ => ?_
    unfold A
    rw [Int.cast_sum, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [(mem_filter.mp hj).2]
  rw [h1, h2]
  rw [hsplit, hlast, mul_neg, mul_sum, ← sub_eq_add_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  ring

lemma unique {K : Type*} [Field K] [CharZero K] (p : ℕ) (hp : p.Prime) (ζ : K)
    (hζ : IsPrimitiveRoot ζ p) (d : ℕ → ℤ)
    (h : ∑ i ∈ range (p - 1), (d i : K) * ζ ^ i = 0) : ∀ i < p - 1, d i = 0 := by
  set q : ℚ[X] := ∑ i ∈ range (p - 1), C (d i : ℚ) * X ^ i with hq
  have hcoeff : ∀ m, q.coeff m = if m < p - 1 then (d m : ℚ) else 0 := by
    intro m
    rw [hq, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [sum_ite_eq (range (p - 1)) m]
    simp
  have haeval : aeval ζ q = 0 := by
    rw [hq, map_sum]
    rw [← h]
    refine sum_congr rfl fun i _ => ?_
    simp
  have hq0 : q = 0 := by
    by_contra hne
    have hle := minpoly.degree_le_of_ne_zero ℚ ζ hne haeval
    rw [← cyclotomic_eq_minpoly_rat hζ hp.pos, degree_cyclotomic, Nat.totient_prime hp] at hle
    have hlt : q.degree < ((p - 1 : ℕ) : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [hcoeff, if_neg (by omega)]
    exact absurd hle (not_le.mpr hlt)
  intro i hi
  have := hcoeff i
  rw [hq0, if_pos hi] at this
  simp at this
  exact_mod_cast this.symm

end OMA.S_mo_404727

theorem OMA.solution : type_of% @OMA.S_mo_404727.main := by
  intro p hp K _ _ ζ hζ n
  refine ⟨OMA.S_mo_404727.expand p hp ζ hζ n, ?_⟩
  intro c hc i hi
  have hex := OMA.S_mo_404727.expand p hp ζ hζ n
  have hd : ∑ j ∈ Finset.range (p - 1),
      (((c j - (OMA.S_mo_404727.A p n j - OMA.S_mo_404727.A p n (p - 1)) : ℤ)) : K) * ζ ^ j = 0 := by
    have : ∑ j ∈ Finset.range (p - 1), (c j : K) * ζ ^ j
        - ∑ j ∈ Finset.range (p - 1),
          ((OMA.S_mo_404727.A p n j - OMA.S_mo_404727.A p n (p - 1) : ℤ) : K) * ζ ^ j = 0 := by
      rw [← hc, ← hex, sub_self]
    rw [← this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have := OMA.S_mo_404727.unique p hp ζ hζ _ hd i hi
  linarith
