import OMAStatements.S_oeis_a257744
import Mathlib

namespace OMA.P_oeis_a257744

open OMA.S_oeis_a257744

private lemma oddPart_pos {n : ℕ} (hn : 0 < n) : 0 < oddPart n := by
  have h := Nat.divMaxPow_mul_pow_padicValNat 2 n
  change oddPart n * 2 ^ padicValNat 2 n = n at h
  rcases Nat.eq_zero_or_pos (oddPart n) with hz | hpos
  · rw [hz, zero_mul] at h; omega
  · exact hpos

private lemma oddPart_eq_self_of_not_dvd {m : ℕ} (hm : ¬ 2 ∣ m) : oddPart m = m := by
  have h := Nat.pow_padicValNat_mul_divMaxPow 2 m
  change 2 ^ padicValNat 2 m * oddPart m = m at h
  have hv : padicValNat 2 m = 0 := by
    by_contra hne
    have hdvd : 2 ∣ 2 ^ padicValNat 2 m := dvd_pow_self 2 hne
    exact hm (dvd_trans hdvd ⟨oddPart m, h.symm⟩)
  rw [hv, pow_zero, one_mul] at h
  exact h

private lemma oddPart_idem {n : ℕ} (hn : 0 < n) : oddPart (oddPart n) = oddPart n :=
  oddPart_eq_self_of_not_dvd (Nat.not_dvd_divMaxPow (by decide) hn.ne')

private lemma oddStep_pos (x : ℕ) : 0 < oddStep x :=
  oddPart_pos (by omega)

private lemma oddPart_oddStep (x : ℕ) : oddPart (oddStep x) = oddStep x :=
  oddPart_idem (by omega)

private lemma iter_oddStep_pos {x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < (oddStep^[i]) x := by
  cases i with
  | zero => exact hx
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact oddStep_pos _

private lemma oddPart_iter_oddStep {x : ℕ} (hx : oddPart x = x) (i : ℕ) :
    oddPart ((oddStep^[i]) x) = (oddStep^[i]) x := by
  cases i with
  | zero => exact hx
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact oddPart_oddStep _

private lemma orbit_descent {k steps i : ℕ} (hk : 0 < k)
    (hhit : firstHit (oddPart k) steps) (hi : i ≤ steps) :
    a257743 ((oddStep^[i]) (oddPart k)) (steps - i + 1) := by
  have hpos : 0 < (oddStep^[i]) (oddPart k) :=
    iter_oddStep_pos (oddPart_pos hk) i
  have hidem : oddPart ((oddStep^[i]) (oddPart k)) = (oddStep^[i]) (oddPart k) :=
    oddPart_iter_oddStep (oddPart_idem hk) i
  refine ⟨hpos, steps - i, rfl, ?_⟩
  rw [hidem]
  refine ⟨?_, ?_⟩
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi]
    exact hhit.1
  · intro j hj
    rw [← Function.iterate_add_apply]
    exact hhit.2 (j + i) (by omega)

private lemma a257743_exists (hunb : a257743Unbounded) {n : ℕ} (hn : 0 < n) :
    ∃ k, a257743 k n := by
  obtain ⟨k0, m, hm_gt, hk0, steps, rfl, hhit⟩ := hunb n hn
  have hle : steps + 1 - n ≤ steps := by omega
  have heq : steps - (steps + 1 - n) + 1 = n := by omega
  refine ⟨(oddStep^[steps + 1 - n]) (oddPart k0), ?_⟩
  have h := orbit_descent hk0 hhit hle
  rwa [heq] at h

private lemma a257744_exists (hunb : a257743Unbounded) {n : ℕ} (hn : 0 < n) :
    ∃ k, a257744 n k := by
  classical
  have hex := a257743_exists hunb hn
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min' hex hj⟩

theorem main_proof : type_of% @OMA.S_oeis_a257744.main := by
  intro hunb
  refine ⟨fun n hn => a257744_exists hunb hn, ?_, ?_, ?_⟩
  · intro k N hN hk i hi
    rcases hk with ⟨hk0, steps, hsteps, hhit⟩
    have hsteps_eq : steps = N := by omega
    subst hsteps_eq
    exact orbit_descent hk0 hhit (by omega)
  · exact a257743_exists hunb (by decide)
  · exact a257744_exists hunb (by decide)

end OMA.P_oeis_a257744

theorem OMA.solution : type_of% @OMA.S_oeis_a257744.main :=
  OMA.P_oeis_a257744.main_proof
