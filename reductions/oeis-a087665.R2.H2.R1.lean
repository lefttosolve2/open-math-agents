import OMAReductions.R_oeis_a087665_R2
import Mathlib

-- Credit: @rongou

/-!
For the floor version of approximate squaring, keep the numerator over the
fixed denominator four. A positive orbit which never reaches an integer grows
strictly. Two of its states cannot have the same infinite word of residues
modulo four. Each matching nonzero digit forces another binary digit of the
states to agree. Thus the word of any exceptional orbit is aperiodic, and the
one-sided Morse–Hedlund theorem forces at least k+1 different length-k
blocks for every k. This restriction applies to every initial numerator at
least eight.

See J. C. Lagarias and N. J. A. Sloane, Approximate Squaring,
Experimental Mathematics 13 (2004), 113–128, for the arithmetic setting.
-/

namespace OMA.R_oeis_a087665_R2_H2_R1

open OMA.S_oeis_a087665 (b)

/-- Certify the bounded part of the assigned progression with an explicit
bound on the number of iterations. -/
def H1 : Prop := ∀ n : ℕ, n % 144 = 45 → n ≤ 1000000000 →
  ∃ j ≤ 40, 4 ∣ (fun a : ℕ => a * (a / 4))^[j] n

/-- The remaining arithmetic question concerns the number of distinct
finite blocks in the residue word of large starting numerators. -/
def H2 : Prop := ∀ n : ℕ, n % 144 = 45 → 1000000000 < n →
  let u : ℕ → Fin 4 := fun i =>
    ⟨(fun a : ℕ => a * (a / 4))^[i] n % 4, Nat.mod_lt _ (by decide)⟩
  ∃ k : ℕ, 0 < k ∧ (Set.range (fun i : ℕ => fun t : Fin k => u (i+t))).ncard ≤ k

/-- The one-sided Morse–Hedlund theorem for an alphabet of four symbols. -/
def H3 : Prop := ∀ (u : ℕ → Fin 4) (k : ℕ),
  (Set.range (fun i : ℕ => fun t : Fin k => u (i+t))).ncard ≤ k →
  ∃ i p : ℕ, 0 < p ∧ ∀ t, u (i+t) = u (i+p+t)

theorem congruence_lift {a b k : ℕ} (hab : a ≤ b) (hr : a % 4 = b % 4)
    (hn : a % 4 ≠ 0) (h : (fun a : ℕ => a * (a / 4)) a ≡ (fun a : ℕ => a * (a / 4)) b [MOD 2 ^ k]) :
    a ≡ b [MOD 2 ^ (k + 1)] := by
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hab).mp (show a ≡ b [MOD 4] from hr)
  have hb : b = a + 4 * t := by omega
  subst b
  let c := a + 4 * (a / 4) + 4 * t
  have diff : (fun a : ℕ => a * (a / 4)) (a + 4 * t) = (fun a : ℕ => a * (a / 4)) a + t * c := by
    dsimp [c]
    rw [show (a + 4 * t) / 4 = a / 4 + t by omega]
    ring
  rw [diff] at h
  have hd : 2 ^ k ∣ t * c := by
    simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp h
  have htwo : 2 ^ k ∣ 2 * t := by
    by_cases ho : Odd c
    · exact dvd_mul_of_dvd_right ((ho.coprime_two_left.pow_left k).dvd_of_dvd_mul_right hd) 2
    · have hc2 : c % 4 = 2 := by
        rw [Nat.odd_iff] at ho
        dsimp [c] at *
        omega
      have hu : Odd (c / 2) := by rw [Nat.odd_iff]; omega
      apply (hu.coprime_two_left.pow_left k).dvd_of_dvd_mul_right
      rwa [show 2 * t * (c / 2) = t * c by
        have he : 2 * (c / 2) = c := by omega
        calc 2 * t * (c / 2) = t * (2 * (c / 2)) := by ring
             _ = t * c := by rw [he]]
  apply (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
  obtain ⟨s, hs⟩ := htwo
  refine ⟨s, ?_⟩
  rw [Nat.add_sub_cancel_left, pow_succ]
  linarith only [hs]

theorem matching_blocks {a b : ℕ} (hab : a ≤ b) (k : ℕ)
    (hw : ∀ j < k, (fun a : ℕ => a * (a / 4))^[j] a % 4 = (fun a : ℕ => a * (a / 4))^[j] b % 4 ∧ (fun a : ℕ => a * (a / 4))^[j] a % 4 ≠ 0) :
    a ≡ b [MOD 2 ^ k] := by
  induction k generalizing a b with
  | zero => simp only [pow_zero, Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    obtain ⟨he, hn⟩ := hw 0 (Nat.zero_lt_succ _)
    apply congruence_lift hab he hn
    refine ih (Nat.mul_le_mul hab (Nat.div_le_div_right hab)) ?_
    intro j hj
    simpa only [Function.iterate_succ_apply] using hw (j+1) (by omega)

theorem growing (n : ℕ) (hn : 8 ≤ n) : StrictMono (fun k => (fun a : ℕ => a * (a / 4))^[k] n) := by
  have lower : ∀ k, 8 ≤ (fun a : ℕ => a * (a / 4))^[k] n := by
    intro k
    induction k with
    | zero => exact hn
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change 8 ≤ (fun a : ℕ => a * (a / 4))^[k] n * ((fun a : ℕ => a * (a / 4))^[k] n / 4)
      exact ih.trans (Nat.le_mul_of_pos_right _ (by omega))
  apply strictMono_nat_of_lt_succ
  intro k
  rw [Function.iterate_succ_apply']
  let m := (fun a : ℕ => a * (a / 4))^[k] n
  have hm : 8 ≤ m := lower k
  change m < m * (m / 4)
  nlinarith [show 2 ≤ m / 4 by omega, Nat.mul_le_mul_left m (show 2 ≤ m / 4 by omega)]

theorem hit_of_periodic (n : ℕ) (hn : 8 ≤ n) (i p : ℕ) (hp : 0 < p)
    (period : ∀ t, (fun a : ℕ => a * (a / 4))^[i+t] n % 4 = (fun a : ℕ => a * (a / 4))^[i+p+t] n % 4) :
    ∃ k, 4 ∣ (fun a : ℕ => a * (a / 4))^[k] n := by
  by_contra! nohit
  let a := (fun a : ℕ => a * (a / 4))^[i] n
  let b := (fun a : ℕ => a * (a / 4))^[i+p] n
  have hab : a < b := growing n hn (show i < i + p by omega)
  have hm := matching_blocks hab.le b (by
    intro j _
    have hpj := period j
    rw [Nat.add_comm i j, Nat.add_comm (i+p) j, Function.iterate_add_apply,
      Function.iterate_add_apply] at hpj
    refine ⟨hpj, ?_⟩
    intro hz
    apply nohit (j+i)
    rw [Function.iterate_add_apply]
    exact Nat.dvd_of_mod_eq_zero hz)
  exact hab.ne (hm.eq_of_lt_of_lt (hab.trans Nat.lt_two_pow_self) Nat.lt_two_pow_self)

theorem orbit_quarters (n j : ℕ) :
    b n j = (((fun a : ℕ => a * (a / 4))^[j] n : ℕ) : ℚ) / 4 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simpa only [Function.iterate_succ_apply'] using
      OMA.R_oeis_a087665_R2.b_step n j _ ih

theorem denominator_of_four_dvd {n j : ℕ}
    (h : 4 ∣ (fun a : ℕ => a * (a / 4))^[j] n) : (b n j).den = 1 := by
  obtain ⟨z, hz⟩ := h
  rw [orbit_quarters n j, hz, Nat.cast_mul, Nat.cast_ofNat,
    show (4 : ℚ) * (z : ℚ) / 4 = z by ring, Rat.den_natCast]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a087665_R2.H2 := by
  intro finiteBlocks sparseWords wordTheorem n hr
  by_cases small : n ≤ 1000000000
  · obtain ⟨j, _, hj⟩ := finiteBlocks n hr small
    exact ⟨j, denominator_of_four_dvd hj⟩
  · let u : ℕ → Fin 4 := fun i =>
      ⟨(fun a : ℕ => a * (a / 4))^[i] n % 4, Nat.mod_lt _ (by decide)⟩
    obtain ⟨k, _, hk⟩ := sparseWords n hr (by omega)
    obtain ⟨i, p, hp, he⟩ := wordTheorem u k hk
    obtain ⟨j, hj⟩ := hit_of_periodic n (by omega) i p hp
      (fun t => congrArg Fin.val (he t))
    exact ⟨j, denominator_of_four_dvd hj⟩

end OMA.R_oeis_a087665_R2_H2_R1
