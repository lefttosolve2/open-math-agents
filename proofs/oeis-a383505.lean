import OMAStatements.S_oeis_a383505
import Mathlib

open Finset
-- Marking an element of a chosen subset supplies a factor of N.
private lemma marked {d N : ℕ} (hd : d ∣ N) (i : ℕ) : d ∣ N.choose i * i := by
  cases i with
  | zero => simp
  | succ i =>
    cases N with
    | zero => simp
    | succ N => rw [← Nat.add_one_mul_choose_eq]; exact hd.mul_right _


private lemma interiorDvd {p N i : ℕ} (hp : p.Prime) (hd : p^2 ∣ N)
    (hi : 0 < i) (hi' : i < p^2) : p ∣ N.choose i := by
  by_contra h
  have hc := (hp.coprime_iff_not_dvd.mpr h).pow_left 2
  exact Nat.not_dvd_of_pos_of_lt hi hi' (hc.dvd_of_dvd_mul_left (marked hd i))

-- In Vandermonde's sum every interior summand contains two factors of p.
private lemma blocks {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a*p^2).choose (p^2) ≡ a [MOD p^2] := by
  have hq : 0 < p^2 := pow_pos hp.pos _
  induction a with
  | zero => simp [Nat.choose_eq_zero_of_lt hq, Nat.ModEq]
  | succ a ih =>
    rw [Nat.succ_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ, ← sum_range_add_sum_Ico _ (by omega : 1 ≤ p^2)]
    simp only [sum_range_one, Nat.choose_zero_right, Nat.sub_zero, Nat.choose_self,
      Nat.sub_self, mul_one]
    have hd : p^2 ∣ ∑ i ∈ Ico 1 (p^2), (a*p^2).choose i * (p^2).choose (p^2-i) := by
      refine dvd_sum fun i hi => ?_
      obtain ⟨h1, h2⟩ := mem_Ico.mp hi
      nth_rw 1 [sq]
      exact mul_dvd_mul (interiorDvd hp (dvd_mul_left _ _) h1 h2)
        (interiorDvd hp dvd_rfl (by omega) (by omega))
    simpa [add_comm, add_left_comm, add_assoc] using
      ((Nat.ModEq.refl 1).add hd.modEq_zero_nat).add ih

theorem OMA.solution : type_of% @OMA.S_oeis_a383505.main := by
  intro p hp
  refine ⟨blocks hp _, ?_⟩
  intro k hk h
  have hd := marked (dvd_mul_left (p^2) k) (k+1)
  have hnd : ¬p ∣ (k*p^2).choose (k+1) := by
    intro d
    have dp := dvd_pow_self p (by decide : 2 ≠ 0)
    have e := (h.dvd_iff dp).mp d
    have := hp.two_le
    exact hp.not_dvd_one (by simpa [Nat.sub_sub_self (by nlinarith : 1 ≤ p^2)] using Nat.dvd_sub dp e)
  have hc := (hp.coprime_iff_not_dvd.mpr hnd).pow_left 2
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) (by omega : k+1 < p^2)
    (hc.dvd_of_dvd_mul_left hd)
