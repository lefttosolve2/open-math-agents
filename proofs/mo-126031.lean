import OMAStatements.S_mo_126031
import Mathlib

-- Problem: mo-126031
-- Upstream: https://mathoverflow.net/questions/126031
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_126031

open OMA.S_mo_126031

private theorem addQuotients (x y d : ℕ) (hd : 0 < d) :
    (x + y) / d = x / d + y / d + (x % d + y % d) / d := by
  calc
    (x + y) / d = (d * (x / d + y / d) + (x % d + y % d)) / d := by
      congr 1
      rw [Nat.mul_add]
      have hx := Nat.mod_add_div x d
      have hy := Nat.mod_add_div y d
      omega
    _ = _ := Nat.mul_add_div hd _ _

private theorem carryBound (x y d : ℕ) (hd : 0 < d) :
    (x % d + y % d) / d ≤ 1 := by
  have hx := Nat.mod_lt x hd
  have hy := Nat.mod_lt y hd
  have h := (Nat.div_lt_iff_lt_mul hd (y := 2)).2 (by omega :
    x % d + y % d < 2 * d)
  omega

theorem duality (d i a : ℕ) (hd : 1 ≤ d) (_ : 1 ≤ i) (hi : i < d) :
    evRem d i a < d ∧
    d * evFloor d i a + evRem d i a = i * a ∧
    inPolarDiv d (d - i) a = inPolarDiv d i a ∧
    (evRem d i a ≠ 0 → evRem d i a + evRem d (d - i) a = d) ∧
    evFloor d i a + evFloor d (d - i) a + inPolarDiv d i a = a := by
  have hsum : i * a + (d - i) * a = d * a := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hi.le]
  have hmod : ((i * a) % d + ((d - i) * a) % d) % d = 0 := by
    rw [← Nat.add_mod, hsum]
    simp
  have hdiv := addQuotients (i * a) ((d - i) * a) d hd
  rw [hsum, Nat.mul_div_cancel_left a hd] at hdiv
  have hc := carryBound (i * a) ((d - i) * a) d hd
  have hdecomp := Nat.mod_add_div ((i * a) % d + ((d - i) * a) % d) d
  rw [hmod, zero_add] at hdecomp
  have hcases : (i * a) % d + ((d - i) * a) % d = 0 ∨
      (i * a) % d + ((d - i) * a) % d = d := by
    rcases Nat.eq_zero_or_pos (((i * a) % d + ((d - i) * a) % d) / d) with h | h
    · left
      simpa only [h, mul_zero] using hdecomp.symm
    · right
      simpa only [Nat.le_antisymm hc h, mul_one] using hdecomp.symm
  have hx := Nat.mod_lt (i * a) hd
  have hy := Nat.mod_lt ((d - i) * a) hd
  have hzero : ((d - i) * a) % d = 0 ↔ (i * a) % d = 0 := by omega
  have hcomp (h : (i * a) % d ≠ 0) : (i * a) % d + ((d - i) * a) % d = d := by
    omega
  have hcarry : ((i * a) % d + ((d - i) * a) % d) / d =
      (if (i * a) % d = 0 then 0 else 1) := by
    split_ifs with h
    · rw [h, hzero.mpr h, zero_add, Nat.zero_div]
    · rw [hcomp h, Nat.div_self hd]
  refine ⟨hx, ?_, ?_, hcomp, ?_⟩
  · exact (add_comm _ _).trans (Nat.mod_add_div _ _)
  · unfold inPolarDiv evRem
    simp only [hzero]
  · unfold evFloor inPolarDiv evRem
    rw [← hcarry, ← hdiv]

private theorem wrappedRem (d i j a : ℕ) :
    evRem d ((i + j) % d) a = (evRem d i a + evRem d j a) % d := by
  unfold evRem
  calc
    ((i + j) % d * a) % d = ((i + j) * a) % d := by
      rw [Nat.mul_mod ((i + j) % d) a d, Nat.mod_mod, ← Nat.mul_mod]
    _ = _ := by rw [Nat.add_mul, Nat.add_mod]

theorem cocycle (d i j m a : ℕ) (hd : 1 ≤ d) (_ : i < d) (_ : j < d) (_ : m < d) :
    evCocycle d i j a ≤ 1 ∧
    (i + j < d → evFloor d (i + j) a = evFloor d i a + evFloor d j a + evCocycle d i j a) ∧
    (d ≤ i + j → a + evFloor d (i + j - d) a = evFloor d i a + evFloor d j a + evCocycle d i j a) ∧
    evCocycle d i j a = evCocycle d j i a ∧
    evCocycle d i j a + evCocycle d ((i + j) % d) m a =
      evCocycle d i ((j + m) % d) a + evCocycle d j m a := by
  have hfloor : evFloor d (i + j) a =
      evFloor d i a + evFloor d j a + evCocycle d i j a := by
    unfold evFloor evCocycle evRem
    rw [Nat.add_mul]
    exact addQuotients _ _ _ hd
  refine ⟨carryBound _ _ _ hd, fun _ => hfloor, ?_, ?_, ?_⟩
  · intro h
    have hsum : (i + j) * a = d * a + (i + j - d) * a := by
      rw [← Nat.add_mul, Nat.add_sub_of_le h]
    rw [← hfloor]
    unfold evFloor
    rw [hsum, Nat.mul_add_div hd]
  · unfold evCocycle
    rw [add_comm]
  · unfold evCocycle
    rw [wrappedRem, wrappedRem]
    have hi := Nat.mod_lt (i * a) hd
    have hm := Nat.mod_lt (m * a) hd
    have hleft := addQuotients (evRem d i a + evRem d j a) (evRem d m a) d hd
    have hright := addQuotients (evRem d i a) (evRem d j a + evRem d m a) d hd
    change evRem d i a < d at hi
    change evRem d m a < d at hm
    rw [Nat.div_eq_of_lt hm, add_zero, Nat.mod_eq_of_lt hm, add_assoc] at hleft
    rw [Nat.div_eq_of_lt hi, zero_add, Nat.mod_eq_of_lt hi] at hright
    rw [hleft] at hright
    exact hright.trans (add_comm _ _)

theorem residue (d i a : ℕ) (hd : 1 ≤ d) :
    (-1 : ℚ) < evResidue d i a ∧ evResidue d i a ≤ 0 ∧
    (evResidue d i a = 0 ↔ d ∣ i * a) := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hr : evRem d i a < d := Nat.mod_lt _ hd
  have hrq : (evRem d i a : ℚ) < d := by exact_mod_cast hr
  have hnonneg : (0 : ℚ) ≤ evRem d i a := Nat.cast_nonneg _
  unfold evResidue
  refine ⟨?_, neg_nonpos.mpr (div_nonneg hnonneg hdq.le), ?_⟩
  · have hlt : (evRem d i a : ℚ) / d < 1 := (div_lt_iff₀ hdq).2 (by simpa using hrq)
    linarith
  · rw [neg_eq_zero, div_eq_zero_iff, or_iff_left hdq.ne', Nat.cast_eq_zero,
      Nat.dvd_iff_mod_eq_zero]
    rfl

theorem sumEquality (m : ℕ) (f g : ℕ → ℕ) (h : ∀ t, t < m → f t ≤ g t) :
    sumNat f m = sumNat g m ↔ ∀ t, t < m → f t = g t := by
  have hmono (n : ℕ) (hn : ∀ t, t < n → f t ≤ g t) : sumNat f n ≤ sumNat g n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact Nat.add_le_add (ih (fun t ht => hn t (by omega))) (hn n (by omega))
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
    have hprev : ∀ t, t < m → f t ≤ g t := fun t ht => h t (by omega)
    have hlast : f m ≤ g m := h m (by omega)
    have hsum := hmono m hprev
    rw [sumNat, sumNat]
    constructor
    · intro heq t ht
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt
      · omega
      · exact (ih hprev).mp (by omega) t hlt
    · intro heq
      rw [(ih hprev).mpr (fun t ht => heq t (by omega)), heq m (by omega)]

end OMA.Aux_mo_126031

theorem OMA.solution : type_of% @OMA.S_mo_126031.main := by
  open OMA.S_mo_126031 OMA.Aux_mo_126031 in
  refine ⟨duality, cocycle, ⟨residue, ?_, ?_⟩, sumEquality, ?_⟩
  · intros
    unfold OMA.S_mo_126031.logCovDeriv
    ring
  · intros
    unfold OMA.S_mo_126031.logCovDeriv
    ring
  · intro ζ
    simpa only [one_pow] using (Odd.pow_inj (R := ℚ) (n := 3) (by decide) (a := ζ) (b := 1))
