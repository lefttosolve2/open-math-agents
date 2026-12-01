import OMAStatements.S_mo_79355
import Mathlib

-- By Euler's criterion, for prime q and 0 < m < q, m is a square mod q iff m^(q/2) % q = 1.
-- Both counts are rewritten with that computable test, and the 47 primes are checked by
-- kernel evaluation (decide +kernel; no native_decide).

open OMA.S_mo_79355
/-- Euler's criterion on naturals: residues are the `m` with `m ^ (q / 2) ≡ 1 (mod q)`. -/
private def R (q : ℕ) : ℕ :=
  ((Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ m ^ (q / 2) % q = 1)).card
private def N (q : ℕ) : ℕ :=
  ((Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ ¬ m ^ (q / 2) % q = 1)).card
private def ok (q : ℕ) : Bool :=
  q % 4 != 3 || q ≤ 3 || !((List.range q).all fun d => d < 2 || q % d != 0) || decide (N q < R q)

/-- The finite check, by kernel evaluation (`decide +kernel`, no `native_decide`). -/
private theorem comp : (List.range 500).all ok = true := by
  decide +kernel

private theorem sq_iff {q m : ℕ} (hq : q.Prime) (h0 : 0 < m) (hm : m < q) :
    IsSquare ((m : ℕ) : ZMod q) ↔ m ^ (q / 2) % q = 1 := by
  have := Fact.mk hq
  have hne : ((m : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact absurd (Nat.le_of_dvd h0 hd) (by omega)
  rw [ZMod.euler_criterion q hne, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hq.one_lt]

private theorem res_eq {q : ℕ} (hq : q.Prime) : resCount q = R q := by
  unfold resCount R
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, (sq_iff hq (by omega) (by omega)).1 h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, (sq_iff hq (by omega) (by omega)).2 h4⟩

private theorem nonres_eq {q : ℕ} (hq : q.Prime) : nonresCount q = N q := by
  unfold nonresCount N
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, fun h => h4 ((sq_iff hq (by omega) (by omega)).2 h)⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, fun h => h4 ((sq_iff hq (by omega) (by omega)).1 h)⟩

theorem OMA.solution : type_of% @OMA.S_mo_79355.main := by
  intro q hq h4 h3 h500
  rw [res_eq hq, nonres_eq hq]
  have hall : ((List.range q).all fun d => d < 2 || q % d != 0) = true := by
    rw [List.all_eq_true]
    intro d hd
    rw [List.mem_range] at hd
    by_cases h2 : d < 2
    · simp [h2]
    · have hmod : q % d ≠ 0 := by
        intro h0
        rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
      simp [h2, hmod]
  have hc := List.all_eq_true.1 comp q (List.mem_range.2 h500)
  have h43 : (q % 4 != 3) = false := by simp [h4]
  have hle : decide (q ≤ 3) = false := by simp; omega
  unfold ok at hc
  rw [h43, hle, hall] at hc
  simpa using hc
