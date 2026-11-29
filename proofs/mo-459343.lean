import OMAStatements.S_mo_459343
import Mathlib

namespace OMA.P459343

theorem sol (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ (a : ℤ) * x - b * y = c := by
  have hg := Nat.gcd_eq_gcd_ab a b
  rw [hab] at hg
  set u := Nat.gcdA a b
  set v := Nat.gcdB a b
  set t : ℕ := ((c : ℤ) * u).natAbs + ((c : ℤ) * v).natAbs + 1 with ht
  have h1 : (((c : ℤ) * u).natAbs : ℤ) = |(c : ℤ) * u| := Int.natCast_natAbs _
  have h2 : (((c : ℤ) * v).natAbs : ℤ) = |(c : ℤ) * v| := Int.natCast_natAbs _
  have htz : (t : ℤ) = |(c : ℤ) * u| + |(c : ℤ) * v| + 1 := by
    rw [ht]; push_cast; first | rfl | ring | rw [h1, h2]
  have hu1 := neg_abs_le ((c : ℤ) * u)
  have hv1 := le_abs_self ((c : ℤ) * v)
  have hu2 := abs_nonneg ((c : ℤ) * u)
  have hv2 := abs_nonneg ((c : ℤ) * v)
  have hbz : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have haz : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have htpos : (0 : ℤ) ≤ t := by positivity
  have hx : 0 < (c : ℤ) * u + t * b := by nlinarith
  have hy : 0 < -((c : ℤ) * v) + t * a := by nlinarith
  obtain ⟨x, hxe⟩ : ∃ x : ℕ, (x : ℤ) = (c : ℤ) * u + t * b := ⟨_, Int.toNat_of_nonneg hx.le⟩
  obtain ⟨y, hye⟩ : ∃ y : ℕ, (y : ℤ) = -((c : ℤ) * v) + t * a :=
    ⟨_, Int.toNat_of_nonneg hy.le⟩
  refine ⟨x, y, by exact_mod_cast (hxe ▸ hx), by exact_mod_cast (hye ▸ hy), ?_⟩
  rw [hxe, hye]
  have hg' : (a : ℤ) * u + b * v = 1 := by rw [← hg]; norm_num
  linear_combination (c : ℤ) * hg'

end OMA.P459343

open OMA.P459343 in
theorem OMA.solution : type_of% @OMA.S_mo_459343.main := by
  intro a b c ha hb _ hab k
  obtain ⟨x, y, hx, hy, hxy⟩ := sol a b c ha hb hab
  refine ⟨∏ j ∈ Finset.range k, ((x + j * b) * (y + j * a)), ?_, ?_⟩
  · apply Finset.prod_pos
    intro j _
    positivity
  · set N := ∏ j ∈ Finset.range k, ((x + j * b) * (y + j * a)) with hN
    have hN0 : N ≠ 0 := by
      rw [hN, Finset.prod_ne_zero_iff]
      intro j _
      positivity
    have key : ∀ j ∈ Finset.range k,
        (x + j * b, y + j * a) ∈ (N.divisors ×ˢ N.divisors).filter
          (fun p : ℕ × ℕ => (a : ℤ) * p.1 - b * p.2 = c) := by
      intro j hj
      have hd := Finset.dvd_prod_of_mem (fun j => (x + j * b) * (y + j * a)) hj
      rw [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
      refine ⟨⟨⟨dvd_trans (dvd_mul_right _ _) hd, hN0⟩,
        ⟨dvd_trans (dvd_mul_left _ _) hd, hN0⟩⟩, ?_⟩
      push_cast
      rw [← hxy]
      ring
    have hinj : Set.InjOn (fun j : ℕ => (x + j * b, y + j * a)) (Finset.range k) := by
      intro i _ j _ hij
      simp only [Prod.mk.injEq] at hij
      exact Nat.eq_of_mul_eq_mul_right hb (by omega)
    have := Finset.card_le_card_of_injOn _ key hinj
    simpa using this
