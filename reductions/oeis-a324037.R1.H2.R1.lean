import OMAReductions.R_oeis_a324037_R1

/-!
A least seed that never reaches zero cannot be 2 modulo 3: every such seed
has a smaller odd predecessor. A symbolic affine calculation also certifies
strict descent on 224 of the 256 residue classes. The two remaining cases
concern only the listed residues and the remaining possibilities modulo 3.
-/

namespace OMA.R_oeis_a324037_R1_H2_R1

open OMA.S_oeis_a324037
open Function

private theorem f_odd (q : ℕ) : f (2 * q + 1) = 3 * q + 2 := by
  unfold f
  rw [if_pos (by omega)]
  omega

private theorem f_zero (q : ℕ) : f (4 * q) = 3 * q := by
  unfold f
  rw [if_neg (by omega), if_pos (by omega)]
  omega

private theorem f_two (q : ℕ) : f (4 * q + 2) = q := by
  unfold f
  rw [if_neg (by omega), if_neg (by omega)]
  omega

private theorem affine_odd {c d q : ℕ} (hc : c % 2 = 0) (hd : d % 2 = 1) :
    f (c * q + d) = (3 * c / 2) * q + (3 * d + 1) / 2 := by
  have h : c * q + d = 2 * (c / 2 * q + d / 2) + 1 := by
    conv_lhs => rw [show c = 2 * (c / 2) by omega, show d = 2 * (d / 2) + 1 by omega]
    ring
  rw [h, f_odd, show 3 * c / 2 = 3 * (c / 2) by omega,
    show (3 * d + 1) / 2 = 3 * (d / 2) + 2 by omega]
  ring

private theorem affine_zero {c d q : ℕ} (hc : c % 4 = 0) (hd : d % 4 = 0) :
    f (c * q + d) = (3 * c / 4) * q + 3 * d / 4 := by
  have h : c * q + d = 4 * (c / 4 * q + d / 4) := by
    conv_lhs => rw [show c = 4 * (c / 4) by omega, show d = 4 * (d / 4) by omega]
    ring
  rw [h, f_zero, show 3 * c / 4 = 3 * (c / 4) by omega,
    show 3 * d / 4 = 3 * (d / 4) by omega]
  ring

private theorem affine_two {c d q : ℕ} (hc : c % 4 = 0) (hd : d % 4 = 2) :
    f (c * q + d) = (c / 4) * q + (d - 2) / 4 := by
  have h : c * q + d = 4 * (c / 4 * q + d / 4) + 2 := by
    conv_lhs => rw [show c = 4 * (c / 4) by omega, show d = 4 * (d / 4) + 2 by omega]
    ring
  rw [h, f_two, show (d - 2) / 4 = d / 4 by omega]

private theorem descend_even {n : ℕ} (hn : 0 < n) (hev : n % 2 = 0) : f n < n := by
  by_cases hz : n % 4 = 0
  · conv_lhs => rw [show n = 4 * (n / 4) by omega, f_zero]
    omega
  · conv_lhs => rw [show n = 4 * (n / 4) + 2 by omega, f_two]
    omega

private theorem certificate_sound {r q : ℕ} (cert : ℕ → ℕ → ℕ → Bool)
    (hbase : ∀ c d, cert 0 c d = false)
    (hstep : ∀ k c d, cert (k + 1) c d =
      if c ≤ 256 ∧ d < r then true
      else if c % 2 = 0 ∧ d % 2 = 1 then cert k (3 * c / 2) ((3 * d + 1) / 2)
      else if c % 4 = 0 ∧ d % 4 = 0 then cert k (3 * c / 4) (3 * d / 4)
      else if c % 4 = 0 ∧ d % 4 = 2 then cert k (c / 4) ((d - 2) / 4)
      else false)
    (fuel c d : ℕ) (hc : cert fuel c d = true) :
    ∃ k, f^[k] (c * q + d) < 256 * q + r := by
  induction fuel generalizing c d with
  | zero => simp [hbase] at hc
  | succ fuel ih =>
    rw [hstep] at hc
    split at hc
    · rename_i h
      have hmul := Nat.mul_le_mul_right q h.1
      exact ⟨0, by simpa using (show c * q + d < 256 * q + r by omega)⟩
    · split at hc
      · rename_i h
        obtain ⟨k, hk⟩ := ih _ _ hc
        exact ⟨k + 1, by rwa [iterate_succ_apply, affine_odd h.1 h.2]⟩
      · split at hc
        · rename_i h
          obtain ⟨k, hk⟩ := ih _ _ hc
          exact ⟨k + 1, by rwa [iterate_succ_apply, affine_zero h.1 h.2]⟩
        · split at hc
          · rename_i h
            obtain ⟨k, hk⟩ := ih _ _ hc
            exact ⟨k + 1, by rwa [iterate_succ_apply, affine_two h.1 h.2]⟩
          · simp at hc

private theorem descent_table {n : ℕ} (hodd : n % 2 = 1) :
    n % 256 ∈ ([13, 15, 23, 31, 35, 45, 51, 55, 63, 77, 79, 83, 95, 111, 115, 119,
      125, 127, 141, 151, 159, 163, 173, 179, 191, 207, 211, 223, 239, 247, 253, 255] : List ℕ) ∨
    ∃ k, f^[k] n < n := by
  let cert (r : ℕ) : ℕ → ℕ → ℕ → Bool := fun fuel =>
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
      (fun _ check c d =>
        if c ≤ 256 ∧ d < r then true
        else if c % 2 = 0 ∧ d % 2 = 1 then check (3 * c / 2) ((3 * d + 1) / 2)
        else if c % 4 = 0 ∧ d % 4 = 0 then check (3 * c / 4) (3 * d / 4)
        else if c % 4 = 0 ∧ d % 4 = 2 then check (c / 4) ((d - 2) / 4)
        else false) fuel
  have table : ∀ r : Fin 256, r.val % 2 = 1 →
      r.val ∈ ([13, 15, 23, 31, 35, 45, 51, 55, 63, 77, 79, 83, 95, 111, 115, 119,
        125, 127, 141, 151, 159, 163, 173, 179, 191, 207, 211, 223, 239, 247, 253, 255] : List ℕ) ∨
      cert r.val 7 256 r.val = true := by
    dsimp only [cert]
    decide +kernel
  obtain hmem | hcert := table ⟨n % 256, Nat.mod_lt _ (by decide)⟩ (by change n % 256 % 2 = 1; omega)
  · exact Or.inl hmem
  · refine Or.inr ?_
    have hd := certificate_sound (q := n / 256) (cert (n % 256))
      (fun _ _ => rfl) (fun _ _ _ => rfl) 7 256 (n % 256) hcert
    have heq : 256 * (n / 256) + n % 256 = n := by omega
    rwa [heq] at hd

/-- First descent on the unresolved classes with no remainder modulo 3. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 3 = 0 →
    n % 256 ∈ ([13, 15, 23, 31, 35, 45, 51, 55, 63, 77, 79, 83, 95, 111, 115, 119,
      125, 127, 141, 151, 159, 163, 173, 179, 191, 207, 211, 223, 239, 247, 253, 255] : List ℕ) →
    ∃ k, f^[k] n < n

/-- First descent on the unresolved classes with remainder 1 modulo 3. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 1 →
    n % 256 ∈ ([13, 15, 23, 31, 35, 45, 51, 55, 63, 77, 79, 83, 95, 111, 115, 119,
      125, 127, 141, 151, 159, 163, 173, 179, 191, 207, 211, 223, 239, 247, 253, 255] : List ℕ) →
    ∃ k, f^[k] n < n

theorem main : H1 → H2 → OMA.R_oeis_a324037_R1.H2 := by
  intro hzero hone n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact ⟨0, by simpa using hn⟩
    by_cases h3 : n % 3 = 2
    · have heq : f (2 * (n / 3) + 1) = n := by rw [f_odd]; omega
      obtain ⟨k, hk⟩ := ih (2 * (n / 3) + 1) (by omega)
      cases k with
      | zero => simp at hk
      | succ k => exact ⟨k, by rwa [iterate_succ_apply, heq] at hk⟩
    have hd : ∃ k, f^[k] n < n := by
      by_cases he : n % 2 = 0
      · exact ⟨1, by simpa using descend_even (by omega) he⟩
      obtain hm | hd := descent_table (n := n) (by omega)
      · by_cases h0 : n % 3 = 0
        · exact hzero n h0 hm
        · exact hone n (by omega) hm
      · exact hd
    obtain ⟨k, hk⟩ := hd
    obtain ⟨j, hj⟩ := ih _ hk
    exact ⟨j + k, by rwa [iterate_add_apply]⟩

end OMA.R_oeis_a324037_R1_H2_R1
