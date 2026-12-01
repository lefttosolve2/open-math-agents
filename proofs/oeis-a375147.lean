import OMAStatements.S_oeis_a375147
import Mathlib

namespace OMA.A375147proof

open OMA.S_oeis_a375147

theorem walk : ∀ g x z : ℕ, z = x + g →
    (∀ w, x ≤ w → w < z → ¬ (w.divisors.card ∣ w)) → step^[g] x = z := by
  intro g
  induction g with
  | zero => intro x z h _; simp [h]
  | succ g ih =>
    intro x z hz hw
    have hx : ¬ (x.divisors.card ∣ x) := hw x le_rfl (by omega)
    have hs : step x = x + 1 := by simp [step, divisorCount, hx]
    rw [Function.iterate_succ_apply, hs]
    exact ih (x + 1) z (by omega) (fun w h1 h2 => hw w (by omega) h2)

theorem refac8p (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : (8 * p).divisors.card ∣ 8 * p := by
  have hc : Nat.Coprime 8 p := by
    have h := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h2)
    simpa using Nat.Coprime.pow_left 3 h
  rw [Nat.Coprime.card_divisors_mul hc, Nat.Prime.divisors hp, Finset.card_pair hp.one_lt.ne]
  have : (8 : ℕ).divisors.card = 4 := by decide
  rw [this]
  exact Dvd.intro p rfl

theorem two_le_card (z : ℕ) (hz : 2 ≤ z) : 2 ≤ z.divisors.card := by
  have hsub : ({1, z} : Finset ℕ) ⊆ z.divisors := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · simp; omega
    · simp; omega
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair (by omega)] at this

theorem small : ∀ x, 1 ≤ x → x ≤ 16 → ∃ k, step^[k] x = 1 := by
  intro x h1 h2
  interval_cases x
  · exact ⟨0, rfl⟩
  · exact ⟨1, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨12, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨10, by decide⟩

theorem allx : ∀ x, 1 ≤ x → ∃ k, step^[k] x = 1 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases (by omega : x ≤ 16 ∨ 17 ≤ x) with hs | hb
    · exact small x hx hs
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ((x - 1) / 8) (by omega)
    have hp2 : p ≠ 2 := by omega
    have hex : ∃ w, x ≤ w ∧ w.divisors.card ∣ w := ⟨8 * p, by omega, refac8p p hp hp2⟩
    classical
    let z := Nat.find hex
    have hz : x ≤ z ∧ z.divisors.card ∣ z := Nat.find_spec hex
    have hzle : z ≤ 8 * p := Nat.find_min' hex ⟨by omega, refac8p p hp hp2⟩
    have hmin : ∀ w, x ≤ w → w < z → ¬ (w.divisors.card ∣ w) := fun w h1 h2 h3 =>
      Nat.find_min hex h2 ⟨h1, h3⟩
    have hwalk := walk (z - x) x z (by omega) hmin
    have hd2 := two_le_card z (by omega)
    have hdz : z.divisors.card ≤ z := Nat.le_of_dvd (by omega) hz.2
    have hq1 : 1 ≤ z / z.divisors.card := (Nat.one_le_div_iff (by omega)).mpr hdz
    have hq2 : z / z.divisors.card < x := by
      calc z / z.divisors.card ≤ z / 2 := Nat.div_le_div_left hd2 (by norm_num)
        _ < x := by omega
    obtain ⟨k, hk⟩ := ih _ hq2 hq1
    refine ⟨k + (1 + (z - x)), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hwalk]
    simp only [Function.iterate_one, step]
    rw [if_pos (show divisorCount z ∣ z from hz.2)]
    exact hk

end OMA.A375147proof

theorem OMA.solution : type_of% @OMA.S_oeis_a375147.main := by
  intro _ _ x hx
  exact OMA.A375147proof.allx x (Nat.one_le_of_lt hx)
