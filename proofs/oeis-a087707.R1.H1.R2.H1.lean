import OMAReductions.R_oeis_a087707_R1_H1_R2
import Mathlib

/-! With `g c = ⌈5c/3⌉ = (5c+2)/3` we have `f^[i+1] n = 5/3 · g^[i] n` and
`g^[i] (3^i t + r) = 5^i t + g^[i] r`; the 32 residues are then checked by `decide`. -/

def OMA.A087707.g (c : ℕ) : ℕ := (5 * c + 2) / 3

lemma OMA.A087707.gi (i t r : ℕ) : OMA.A087707.g^[i] (3 ^ i * t + r) = 5 ^ i * t + OMA.A087707.g^[i] r := by
  induction i generalizing t r with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, show OMA.A087707.g (3 ^ (i + 1) * t + r)
      = 3 ^ i * (5 * t) + OMA.A087707.g r by
        rw [OMA.A087707.g, OMA.A087707.g, show 5 * (3 ^ (i + 1) * t + r) + 2 = 5 * r + 2 + 3 * (3 ^ i * (5 * t)) by ring,
          Nat.add_mul_div_left _ _ (by norm_num)]; ring, ih]
    ring

lemma OMA.A087707.fi (n i : ℕ) :
    OMA.S_oeis_a087707.f^[i + 1] (n : ℚ) = 5 / 3 * ((OMA.A087707.g^[i] n : ℕ) : ℚ) := by
  induction i with
  | zero => simp [OMA.S_oeis_a087707.f]
  | succ i ih =>
    rw [Function.iterate_succ_apply' OMA.S_oeis_a087707.f, ih, Function.iterate_succ_apply' OMA.A087707.g]
    generalize OMA.A087707.g^[i] n = c
    have h1 : (5 * c : ℚ) ≤ 3 * OMA.A087707.g c := by
      exact_mod_cast (show 5 * c ≤ 3 * OMA.A087707.g c by unfold OMA.A087707.g; omega)
    have h2 : (3 * OMA.A087707.g c : ℚ) ≤ 5 * c + 2 := by
      exact_mod_cast (show 3 * OMA.A087707.g c ≤ 5 * c + 2 by unfold OMA.A087707.g; omega)
    have : ⌈5 / 3 * (c : ℚ)⌉ = ((OMA.A087707.g c : ℕ) : ℤ) := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    rw [OMA.S_oeis_a087707.f, this, Int.cast_natCast]

theorem OMA.solution : OMA.R_oeis_a087707_R1_H1_R2.H1 := by
  intro n _ _ hr
  obtain ⟨k1, k2⟩ : OMA.A087707.g^[6] (n % 2187) % 3 = 0 ∧ 3 * (n % 2187) < 5 * OMA.A087707.g^[6] (n % 2187) := by
    revert hr; generalize n % 2187 = r; revert r; decide +kernel
  have h := OMA.A087707.gi 6 (3 * (n / 2187)) (n % 2187)
  simp only [Nat.reducePow] at h
  rw [show 729 * (3 * (n / 2187)) + n % 2187 = n by omega] at h
  obtain ⟨k, hk⟩ : 3 ∣ OMA.A087707.g^[6] n := by omega
  refine ⟨6 + 1, ?_⟩
  rw [OMA.A087707.fi, hk, show (5 / 3 * ((3 * k : ℕ) : ℚ)) = ((5 * k : ℕ) : ℚ) by push_cast; ring]
  exact ⟨Rat.den_natCast _, by exact_mod_cast (by omega : n < 5 * k)⟩
