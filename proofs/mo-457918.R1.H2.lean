import OMAReductions.R_mo_457918_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Ring

namespace IncompleteKloosterman457918

open Finset

theorem sum_period_tail {A : Type*} [AddCommMonoid A] (q N : ℕ) (f : ℕ → A)
    (period : ∀ n, f (n+q) = f n) (zero_period : ∑ n ∈ range q, f n = 0) :
    ∑ n ∈ range N, f n = ∑ n ∈ range (N%q), f n := by
  have shift (n k : ℕ) : f (n+k*q) = f n := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, period, ih]
  have blocks (k : ℕ) : ∑ n ∈ range (k*q), f n = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih, zero_add, ← zero_period]
      exact sum_congr rfl fun n _ => by rw [Nat.add_comm (k*q), shift]
  calc
    _ = ∑ n ∈ range ((N/q)*q + N%q), f n := by
      rw [Nat.mul_comm (N/q), Nat.div_add_mod]
    _ = _ := by
      rw [sum_range_add, blocks, zero_add]
      exact sum_congr rfl fun n _ => by rw [Nat.add_comm ((N/q)*q), shift]

theorem sum_character_on_units_inv (q : ℕ) [Fact q.Prime] :
    ∑ a : (ZMod q)ˣ, ZMod.stdAddChar (↑(a⁻¹) : ZMod q) = (-1 : ℂ) := by
  let χ : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  have hn : χ ≠ 0 := by
    intro h
    have hχ : χ 1 = χ 0 := by rw [h]; rfl
    exact one_ne_zero (ZMod.injective_stdAddChar hχ)
  have hsum : ∑ a : ZMod q, χ a = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hn
  have hs := sum_erase_add (univ : Finset (ZMod q)) χ (mem_univ 0)
  rw [hsum, AddChar.map_zero_eq_one] at hs
  have hnonzero : ∑ a ∈ (univ : Finset (ZMod q)).erase 0, χ a = -1 :=
    eq_neg_of_add_eq_zero_left hs
  change ∑ a : (ZMod q)ˣ, χ (↑(a⁻¹) : ZMod q) = -1
  rw [← hnonzero]
  classical
  refine sum_nbij' (fun a : (ZMod q)ˣ => (↑(a⁻¹) : ZMod q))
    (fun z => if h : z ≠ 0 then (Units.mk0 z h)⁻¹ else 1) ?_ ?_ ?_ ?_ ?_
  · intro a _
    exact mem_erase.mpr ⟨Units.ne_zero (a⁻¹), mem_univ _⟩
  · simp
  · intro a _
    rw [dif_pos (Units.ne_zero _), Units.mk0_val, inv_inv]
  · intro z hz
    have hn0 := (mem_erase.mp hz).1
    rw [dif_pos hn0, inv_inv]
    rfl
  · intro a _
    rfl

theorem nonresonant (q : ℕ) [NeZero q] (p N : ℕ) (hqd : ¬ q ∣ p) :
    let K (n : ℕ) : ℂ := ∑ a : (ZMod q)ˣ,
      ZMod.stdAddChar (↑(a⁻¹) : ZMod q) * ZMod.stdAddChar ((n : ZMod q) * (a : ZMod q))
    (∑ m ∈ range N, K (p*(m+1))) = ∑ m ∈ range (N%q), K (p*(m+1)) := by
  intro K
  apply sum_period_tail
  · intro m
    have hcast : ((p*((m+q)+1) : ℕ) : ZMod q) = ((p*(m+1) : ℕ) : ZMod q) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, add_zero]
    unfold K
    rw [hcast]
  · unfold K
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    let χ : AddChar (ZMod q) ℂ := ZMod.stdAddChar
    let c : ZMod q := (p : ZMod q) * (a : ZMod q)
    let z := χ c
    have hc : c ≠ 0 := by
      intro hc0
      have h := congrArg (fun x : ZMod q => x * ↑(a⁻¹)) hc0
      exact hqd ((ZMod.natCast_eq_zero_iff p q).mp (by simpa [c, mul_assoc] using h))
    have hz : z ≠ 1 := by
      intro he
      exact hc (ZMod.injective_stdAddChar (he.trans (χ.map_zero_eq_one).symm))
    have hpow : z^q = 1 := by
      change (χ c)^q = 1
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, χ.map_zero_eq_one]
    have hgeom : ∑ m ∈ range q, z^m = 0 := by
      have h := geom_sum_mul z q
      rw [hpow, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hz)
    have hphase m : χ (((p*(m+1) : ℕ) : ZMod q) * (a : ZMod q)) = z^m*z := by
      change _ = (χ c)^m * χ c
      rw [← pow_succ, ← AddChar.map_nsmul_eq_pow]
      congr 1
      simp only [Nat.cast_mul, nsmul_eq_mul, c]
      ring
    change (∑ m ∈ range q, χ (↑(a⁻¹) : ZMod q) * χ (((p*(m+1) : ℕ) : ZMod q) * (a : ZMod q))) = 0
    simp_rw [hphase, ← mul_assoc]
    rw [← sum_mul, ← mul_sum, hgeom, mul_zero, zero_mul]

end IncompleteKloosterman457918

open Finset IncompleteKloosterman457918

theorem OMA.solution : OMA.R_mo_457918_R1.H2 := by
  intro q _ hq p N hp K
  by_cases hpq : p = q
  · subst p
    letI : Fact q.Prime := ⟨hp⟩
    have hk (m : ℕ) : K (q*(m+1)) = -1 := by
      unfold K
      simp only [Nat.cast_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one, mul_one]
      exact sum_character_on_units_inv q
    simp only [if_pos (show q = q from rfl), if_true, hk, sum_const, card_range,
      nsmul_eq_mul, mul_neg, mul_one]
  · rw [if_neg hpq]
    have hd : ¬ q ∣ p := by
      intro hd
      rcases hp.eq_one_or_self_of_dvd q hd with h | h
      · omega
      · exact hpq h.symm
    exact nonresonant q p N hd
