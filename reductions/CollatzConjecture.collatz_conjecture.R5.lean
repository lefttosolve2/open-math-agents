import FormalConjectures.Wikipedia.CollatzConjecture
import Mathlib

-- Reduction CollatzConjecture.collatz_conjecture.R5 of Collatz conjecture
-- Credit: @devin

/-!
# Collatz by strong induction and the directed ninefold transfer

Every positive integer either has an elementary smaller shortcut witness, or else it has the
form `2^(k+1) * u - 1` with `u` odd.  In the remaining case the first `k` forced odd branches
turn the convergence question into the directed implication

`z reaches 1  ==>  9*z+2 reaches 1`,

where necessarily `z % 3 = 2`.  Thus the whole conjecture reduces to that single affine
transfer implication.  The arithmetic sieve and the transfer statement are kept separate:
`H1` is the directed dynamical core, while this file proves the complete strong-induction
coverage around it.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R5

open CollatzConjecture

private abbrev Good (n : ℕ) : Prop := ∃ t : ℕ, collatzStep^[t] n = 1

/-- Directed transfer on the even residue class `z % 6 = 2`. -/
def H1 : Prop :=
  ∀ z : ℕ, z % 6 = 2 → Good z → Good (9 * z + 2)

/-- Directed transfer on the odd residue class `z % 6 = 5`. -/
def H2 : Prop :=
  ∀ z : ℕ, z % 6 = 5 → Good z → Good (9 * z + 2)

lemma good_step (n : ℕ) : Good n ↔ Good (collatzStep n) := by
  constructor
  · rintro ⟨t, ht⟩
    cases t with
    | zero =>
        have hn : n = 1 := by simpa using ht
        subst n
        exact ⟨2, by decide⟩
    | succ t =>
        exact ⟨t, by simpa [Function.iterate_succ_apply] using ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t + 1, by simpa [Function.iterate_succ_apply] using ht⟩

lemma good_double (n : ℕ) : Good (2 * n) ↔ Good n := by
  have hs : collatzStep (2 * n) = n := by
    have he : Even (2 * n) := ⟨n, by omega⟩
    simp [collatzStep, he]
  simpa [hs] using good_step (2 * n)

lemma good_odd_input (n : ℕ) (hn : n % 2 = 1) : Good n ↔ Good (3 * n + 1) := by
  have hs : collatzStep n = 3 * n + 1 := by
    have ho : ¬ Even n := by rw [Nat.even_iff]; omega
    simp [collatzStep, ho]
  simpa [hs] using good_step n

lemma good_odd_pair (v : ℕ) : Good (2 * v + 1) ↔ Good (3 * v + 2) := by
  have h := good_odd_input (2 * v + 1) (by omega)
  have e : 3 * (2 * v + 1) + 1 = 2 * (3 * v + 2) := by ring
  rw [e] at h
  exact h.trans (good_double _)

lemma good_four_plus (v : ℕ) : Good (4 * v + 1) ↔ Good (3 * v + 1) := by
  have h := good_odd_pair (2 * v)
  have e1 : 2 * (2 * v) + 1 = 4 * v + 1 := by ring
  have e2 : 3 * (2 * v) + 2 = 2 * (3 * v + 1) := by ring
  rw [e1, e2] at h
  exact h.trans (good_double _)

lemma good_minus_step (v : ℕ) (hv : 0 < v) : Good (2 * v - 1) ↔ Good (3 * v - 1) := by
  have h := good_odd_pair (v - 1)
  have e1 : 2 * (v - 1) + 1 = 2 * v - 1 := by omega
  have e2 : 3 * (v - 1) + 2 = 3 * v - 1 := by omega
  simpa [e1, e2] using h

lemma good_odd_run (a u : ℕ) (hu : 0 < u) :
    Good (2 ^ a * u - 1) ↔ Good (3 ^ a * u - 1) := by
  induction a generalizing u with
  | zero => simp
  | succ a ih =>
      have h := good_minus_step (2 ^ a * u) (by positivity)
      have e1 : 2 ^ (a + 1) * u = 2 * (2 ^ a * u) := by rw [pow_succ]; ring
      have e2 : 3 * (2 ^ a * u) = 2 ^ a * (3 * u) := by ring
      have e3 : 3 ^ (a + 1) * u = 3 ^ a * (3 * u) := by rw [pow_succ]; ring
      rw [e1, e3]
      rw [e2] at h
      exact h.trans (ih (3 * u) (by positivity))

private def start (k u : ℕ) := 2 ^ (k + 1) * u - 1
private def halfStart (k u : ℕ) := 2 ^ k * u - 1

lemma good_reverse_nine (t : ℕ) : Good (8 * t + 3) ↔ Good (9 * t + 4) := by
  have h := good_odd_pair (4 * t + 1)
  have e1 : 2 * (4 * t + 1) + 1 = 8 * t + 3 := by ring
  have e2 : 3 * (4 * t + 1) + 2 = 12 * t + 5 := by ring
  rw [e1, e2] at h
  have h' := good_four_plus (3 * t + 1)
  have e3 : 4 * (3 * t + 1) + 1 = 12 * t + 5 := by ring
  have e4 : 3 * (3 * t + 1) + 1 = 9 * t + 4 := by ring
  rw [e3, e4] at h'
  exact h.trans h'

lemma easy_run {k u z : ℕ} (hu : 0 < u) (h : 3 ^ k * u = 4 * z + 3) :
    Good (start k u) ↔ Good (halfStart k u) := by
  have hn := good_odd_run (k + 1) u hu
  have hm := good_odd_run k u hu
  have ep : 3 ^ (k + 1) * u = 3 * (3 ^ k * u) := by rw [pow_succ]; ring
  rw [ep, h] at hn
  rw [h] at hm
  have e1 : 3 * (4 * z + 3) - 1 = 2 * (2 * (3 * z + 2)) := by omega
  have e2 : 4 * z + 3 - 1 = 2 * (2 * z + 1) := by omega
  rw [e1] at hn
  rw [e2] at hm
  have hn' := (hn.trans (good_double _)).trans (good_double _)
  have hm' := (hm.trans (good_double _)).trans (good_odd_pair z)
  exact hn'.trans hm'.symm

lemma remaining_run {k u z : ℕ} (hu : 0 < u) (h : 3 ^ k * u = 4 * z + 1) :
    (Good (start k u) ↔ Good (9 * z + 2)) ∧ (Good (halfStart k u) ↔ Good z) := by
  have hn := good_odd_run (k + 1) u hu
  have hm := good_odd_run k u hu
  have ep : 3 ^ (k + 1) * u = 3 * (3 ^ k * u) := by rw [pow_succ]; ring
  rw [ep, h] at hn
  rw [h] at hm
  have e1 : 3 * (4 * z + 1) - 1 = 2 * (2 * (3 * z) + 1) := by omega
  have e2 : 4 * z + 1 - 1 = 2 * (2 * z) := by omega
  rw [e1] at hn
  rw [e2] at hm
  have hn' := (hn.trans (good_double _)).trans (good_odd_pair (3 * z))
  have e3 : 3 * (3 * z) + 2 = 9 * z + 2 := by ring
  rw [e3] at hn'
  exact ⟨hn', (hm.trans (good_double _)).trans (good_double _)⟩

lemma endpoints {k u : ℕ} (hk : 1 ≤ k) (hu : 0 < u) :
    0 < halfStart k u ∧ halfStart k u < start k u := by
  have h2 : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hp : 2 ≤ 2 ^ k * u := h2.trans (by simpa using Nat.mul_le_mul_left (2 ^ k) hu)
  have e : 2 ^ (k + 1) * u = 2 * (2 ^ k * u) := by rw [pow_succ]; ring
  unfold start halfStart
  omega

lemma transfer_residue {k u z : ℕ} (hk : 1 ≤ k) (h : 3 ^ k * u = 4 * z + 1) :
    z % 3 = 2 := by
  have hd : 3 ∣ 3 ^ k * u := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) u
  omega

lemma exists_odd_factor (m : ℕ) (hm : 0 < m) :
    ∃ s u : ℕ, m = 2 ^ s * u ∧ u % 2 = 1 := by
  obtain ⟨s, u, hu, hm'⟩ := Nat.exists_eq_two_pow_mul_odd (n := m) (Nat.pos_iff_ne_zero.mp hm)
  obtain ⟨r, hr⟩ := hu
  exact ⟨s, u, hm', by omega⟩

theorem main : H1 → H2 → type_of% @CollatzConjecture.collatz_conjecture := by
  intro transferEven transferOdd n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
      have smaller {x : ℕ} (hx0 : 0 < x) (hxn : x < n) : Good x :=
        ih x hxn hx0
      by_cases h1 : n = 1
      · subst n
        exact ⟨0, rfl⟩
      by_cases heven : n % 2 = 0
      · have hnrep : n = 2 * (n / 2) := by omega
        rw [hnrep]
        exact (good_double _).mpr (smaller (by omega) (by omega))
      by_cases h4 : n % 4 = 1
      · have hnrep : n = 4 * (n / 4) + 1 := by omega
        rw [hnrep]
        exact (good_four_plus _).mpr (smaller (by omega) (by omega))
      by_cases h3 : n % 3 = 2
      · have hnrep : n = 3 * (n / 3) + 2 := by omega
        have hsmallpos : 0 < 2 * (n / 3) + 1 := by omega
        have hsmalllt : 2 * (n / 3) + 1 < n := by omega
        have hg := smaller hsmallpos hsmalllt
        have h := (good_odd_pair (n / 3)).mp hg
        rwa [hnrep]
      by_cases h9 : n % 9 = 4
      · have hnrep : n = 9 * (n / 9) + 4 := by omega
        have hsmallpos : 0 < 8 * (n / 9) + 3 := by omega
        have hsmalllt : 8 * (n / 9) + 3 < n := by omega
        have hg := smaller hsmallpos hsmalllt
        have h := (good_reverse_nine (n / 9)).mp hg
        rwa [hnrep]
      -- The remaining integers are odd and congruent to 3 modulo 4.
      have hm4 : (n + 1) % 4 = 0 := by omega
      have hpos4 : 0 < (n + 1) / 4 := by omega
      obtain ⟨s, u, hfac, huodd⟩ := exists_odd_factor ((n + 1) / 4) hpos4
      let k := s + 1
      have hk : 1 ≤ k := by dsimp [k]; omega
      have hkpow : 2 ^ (k + 1) * u = 4 * (2 ^ s * u) := by
        dsimp [k]
        rw [pow_succ, pow_succ]
        ring
      have hnstart : n = start k u := by
        unfold start
        rw [hkpow, ← hfac]
        omega
      have hupos : 0 < u := by omega
      have hu3 : u % 3 ≠ 0 := by
        intro hu30
        have : (n + 1) % 3 = 0 := by
          have hd : 3 ∣ u := by omega
          have hd4 : 3 ∣ 4 * (2 ^ s * u) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
          have eq : n + 1 = 4 * (2 ^ s * u) := by rw [← hfac]; omega
          rw [eq]
          exact Nat.dvd_iff_mod_eq_zero.mp hd4
        omega
      have hend := endpoints hk hupos
      have hendsmall := hend.2
      rw [← hnstart] at hendsmall
      have hend2 : halfStart k u < n := hendsmall
      have hgoodhalf : Good (halfStart k u) :=
        smaller hend.1 hend2
      let z := (3 ^ k * u) / 4
      have hodd3 : Odd (3 ^ k * u) := by
        have hp : Odd (3 ^ k : ℕ) := (show Odd (3 : ℕ) by decide).pow
        have hu : Odd u := ⟨u / 2, by omega⟩
        exact hp.mul hu
      have hmod2 : (3 ^ k * u) % 2 = 1 := Nat.odd_iff.mp hodd3
      by_cases hmod3 : 3 ^ k * u = 4 * z + 3
      · rw [hnstart]
        exact (easy_run hupos hmod3).mpr hgoodhalf
      · have hmod1 : 3 ^ k * u = 4 * z + 1 := by
          dsimp [z]
          omega
        have hf := remaining_run hupos hmod1
        have hgz : Good z := hf.2.mp hgoodhalf
        have hzmod : z % 3 = 2 := transfer_residue hk hmod1
        rw [hnstart]
        by_cases hz2 : z % 6 = 2
        · exact hf.1.mpr (transferEven z hz2 hgz)
        · have hz5 : z % 6 = 5 := by omega
          exact hf.1.mpr (transferOdd z hz5 hgz)

end OMA.R_CollatzConjecture_collatz_conjecture_R5
