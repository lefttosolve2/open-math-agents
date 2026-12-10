import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

open Finset Polynomial
namespace PolynomialSieve

/-- Of the p lifts of a simple root modulo p, exactly one is discarded here. -/
theorem simple_root_lifts {p a : ℕ} (hp : p.Prime) (ha : a < p) (F : ℤ[X])
    (hr : (p : ℤ) ∣ F.eval (a:ℤ)) (hd : ¬ (p : ℤ) ∣ F.derivative.eval (a:ℤ)) :
    ∃ B : Finset ℕ, B.card = p-1 ∧ ∀ b ∈ B, b < p^2 ∧ b % p = a ∧
      (p : ℤ) ∣ F.eval (b:ℤ) ∧ ¬(p : ℤ)^2 ∣ F.eval (b:ℤ) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := hr
  let D := F.derivative.eval (a:ℤ)
  have hD : (D : ZMod p) ≠ 0 := fun h => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h)
  let z : ZMod p := -(k : ZMod p) / D
  let L (i : ZMod p) := a + p*i.val
  have inj : Function.Injective L := by
    intro i j h
    have hprod : p*i.val = p*j.val := Nat.add_left_cancel h
    exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hp.pos hprod)
  refine ⟨(univ.erase z).image L, ?_, ?_⟩
  · rw [card_image_of_injective _ inj, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  intro b hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  have hil := ZMod.val_lt i
  have hlt : L i < p^2 := calc
    a + p*i.val < p + p*i.val := Nat.add_lt_add_right ha _
    _ = p*(i.val+1) := by ring
    _ ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul_left p hil
  refine ⟨hlt, by simp [L, Nat.mod_eq_of_lt ha], ?_⟩
  obtain ⟨c,hc⟩ := F.exists_mul_sq_add_linear_part_eq_eval_add (a:ℤ) (p*(i.val:ℤ))
  have expand : F.eval (L i : ℤ) = p*(c*p*(i.val:ℤ)^2 + D*i.val + k) := by
    dsimp only [L, D]
    push_cast
    rw [← hc,hk]
    ring
  refine ⟨⟨_,expand⟩,?_⟩
  rintro ⟨w,hw⟩
  have hcanc : c*p*(i.val:ℤ)^2 + D*i.val + k = p*w := by
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    rw [←expand,hw]
    ring
  have infield := congrArg (fun t : ℤ => (t : ZMod p)) hcanc
  push_cast at infield
  have hz : (D : ZMod p)*i + k = 0 := by simpa using infield
  apply (mem_erase.mp hi).1
  apply (eq_div_iff hD).mpr
  linear_combination hz

/-- The simple-root obstruction is intrinsic to residues modulo the prime square. -/
theorem simple_root_forbidden_classes {p a : ℕ} (hp : p.Prime) (ha : a < p) (F : ℤ[X])
    (hr : (p : ℤ) ∣ F.eval (a:ℤ)) (hd : ¬ (p : ℤ) ∣ F.derivative.eval (a:ℤ)) :
    ∃ H : Finset (ZMod (p^2)), H.card = p-1 ∧ ∀ n : ℕ, (n : ZMod (p^2)) ∈ H →
      p ∣ (F.eval (n:ℤ)).natAbs ∧ ¬ p^2 ∣ (F.eval (n:ℤ)).natAbs := by
  classical
  obtain ⟨B,hB,spec⟩ := simple_root_lifts hp ha F hr hd
  let e (b : ℕ) : ZMod (p^2) := b
  refine ⟨B.image e, ?_, ?_⟩
  · rw [← hB, card_image_iff]
    intro b hb c hc h
    have eq := (ZMod.natCast_eq_natCast_iff' b c (p^2)).mp h
    rwa [Nat.mod_eq_of_lt (spec b hb).1, Nat.mod_eq_of_lt (spec c hc).1] at eq
  intro n hn
  obtain ⟨b,hb,he⟩ := mem_image.mp hn
  obtain ⟨_,_,first,second⟩ := spec b hb
  have hne := Nat.modEq_iff_dvd.mp ((ZMod.natCast_eq_natCast_iff b n (p^2)).mp he)
  have hpoly := hne.trans (Polynomial.sub_dvd_eval_sub (n:ℤ) (b:ℤ) F)
  push_cast at hpoly
  have hsub : (p:ℤ) ∣ F.eval (n:ℤ) - F.eval (b:ℤ) := (dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)).trans hpoly
  constructor
  · exact Int.natCast_dvd.mp ((dvd_sub_left first).mp hsub)
  · intro h
    apply second
    apply (dvd_sub_right ?_).mp hpoly
    simpa using Int.natCast_dvd.mpr h

/-- A cyclic unit of order twice the exponent gives a simple zero of X^d+1. -/
theorem exists_simple_power_root {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hc : p % (2*d) = 1) :
    ∃ u : ZMod p, u^d = -1 ∧ (d : ZMod p) * u^(d-1) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2d : 1 < 2*d := by omega
  have congr : 1 ≡ p [MOD 2*d] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt h2d] using hc.symm
  have dvd := (Nat.modEq_iff_dvd' hp.one_lt.le).mp congr
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have order : orderOf (g : ZMod p) = p-1 := by
    rw [orderOf_units, hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have nonzero : orderOf (g : ZMod p) ≠ 0 := by rw [order]; have := hp.two_le; omega
  have dvdg : 2*d ∣ orderOf (g : ZMod p) := by rwa [order]
  let u : ZMod p := (g : ZMod p)^(orderOf (g : ZMod p)/(2*d))
  have hu : orderOf u = 2*d := orderOf_pow_orderOf_div nonzero dvdg
  have square : (u^d)^2 = 1 := by
    rw [←pow_mul, mul_comm d 2, ←hu, pow_orderOf_eq_one]
  have negative : u^d = -1 := by
    apply (sq_eq_one_iff.mp square).resolve_left
    intro one
    have small := orderOf_dvd_of_pow_eq_one one
    rw [hu] at small
    have := Nat.le_of_dvd hd small
    omega
  have hlt := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) dvd
  have dne : (d:ZMod p) ≠ 0 := by
    intro z
    have := Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d p).mp z)
    omega
  exact ⟨u, negative, mul_ne_zero dne (pow_ne_zero _ (pow_ne_zero _ g.ne_zero))⟩

/-- Exact first-power divisibility of power successors on p−1 residues modulo p². -/
theorem pow_add_one_forbidden_classes {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hc : p % (2*d) = 1) :
    ∃ H : Finset (ZMod (p^2)), H.card = p-1 ∧ ∀ n : ℕ, (n : ZMod (p^2)) ∈ H →
      p ∣ n^d+1 ∧ ¬ p^2 ∣ n^d+1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu,hdu⟩ := exists_simple_power_root hp hd hc
  let F : ℤ[X] := X^d + 1
  have base : (p : ℤ) ∣ F.eval (u.val:ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [F,hu]
  have der : ¬ (p : ℤ) ∣ F.derivative.eval (u.val:ℤ) := by
    intro h
    apply hdu
    simpa [F, Polynomial.derivative_X_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  obtain ⟨H,hH,good⟩ := simple_root_forbidden_classes hp (ZMod.val_lt u) F base der
  refine ⟨H,hH,fun n hn => ?_⟩
  have e : F.eval (n:ℤ) = ((n^d+1 : ℕ) : ℤ) := by simp [F]
  simpa only [e, Int.natAbs_natCast] using good n hn

end PolynomialSieve
