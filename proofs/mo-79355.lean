import OMAStatements.S_mo_79355
import Mathlib

/-!
Euler's criterion turns each residue test into `m ^ (q / 2) % q = 1`; the resulting counts are
then compared by kernel evaluation for every q < 500 with q % 4 = 3 that has no divisor
strictly between 1 and q.
-/

namespace OMA.Q79355

theorem key (q m : ℕ) (hq : q.Prime) (hm1 : 1 ≤ m) (hm : m < q) :
    IsSquare ((m : ℕ) : ZMod q) ↔ m ^ (q / 2) % q = 1 := by
  have := Fact.mk hq
  have hne : ((m : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  rw [ZMod.euler_criterion q hne, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hq.one_lt]

def cR (q : ℕ) : ℕ :=
  ((Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ m ^ (q / 2) % q = 1)).card

def cN (q : ℕ) : ℕ :=
  ((Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ ¬ m ^ (q / 2) % q = 1)).card

theorem res_eq (q : ℕ) (hq : q.Prime) : OMA.S_mo_79355.resCount q = cR q := by
  unfold OMA.S_mo_79355.resCount cR
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hm, h3, h⟩
    exact ⟨hm, h3, (key q m hq hm.1 (by omega)).mp h⟩
  · rintro ⟨hm, h3, h⟩
    exact ⟨hm, h3, (key q m hq hm.1 (by omega)).mpr h⟩

theorem non_eq (q : ℕ) (hq : q.Prime) : OMA.S_mo_79355.nonresCount q = cN q := by
  unfold OMA.S_mo_79355.nonresCount cN
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hm, h3, h⟩
    exact ⟨hm, h3, fun h' => h ((key q m hq hm.1 (by omega)).mpr h')⟩
  · rintro ⟨hm, h3, h⟩
    exact ⟨hm, h3, fun h' => h ((key q m hq hm.1 (by omega)).mp h')⟩

theorem comp : ∀ q ∈ Finset.range 500, q % 4 = 3 → 3 < q →
    ((Finset.range q).filter (fun d => 1 < d ∧ q % d = 0)).card = 0 → cN q < cR q := by
  decide +kernel

end OMA.Q79355

theorem OMA.solution : type_of% @OMA.S_mo_79355.main := by
  intro q hq h4 h3 hlt
  rw [OMA.Q79355.res_eq q hq, OMA.Q79355.non_eq q hq]
  apply OMA.Q79355.comp q (Finset.mem_range.mpr hlt) h4 h3
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd h
  rw [Finset.mem_range] at hd
  have := hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h.2)
  omega
