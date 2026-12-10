import OMAReductions.R_oeis_a261302_R1_H2_R1

-- Reduction oeis-a261302.R1.H2.R1.H2.R1 of step oeis-a261302.R1.H2.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a261302_R1_H2_R1_H2_R1

open OMA.S_oeis_a261302 (a)
open OMA.R_oeis_a261302_R1 (step restart gcd_dvd_candidate)
open OMA.R_oeis_a261302_R1_H2_R1 (unit_stretch gap_before_full)

private def jump (n : ℕ) : ℕ := (a n).gcd (2 * n + 1)

private def candidate (n : ℕ) : ℕ := 2 * a n + (2 * n + 1)

private def bound (n : ℕ) : Prop :=
  candidate (n + 1) < 7 * (a (n + 1) + 1 - (candidate (n + 1)).minFac)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem small_indices : ∀ n : Fin 126, 1 ≤ (n : ℕ) → 0 < a n →
    1 < jump n → 0 < a ((n : ℕ) + 1) → ¬ (candidate ((n : ℕ) + 1)).Prime →
    ¬ 5 ∣ candidate ((n : ℕ) + 1) → bound n := by
  unfold bound
  decide +kernel

private theorem first_jump (n start : ℕ) (hn : 1 ≤ n) (hpos : 0 < a n) (hj : 1 < jump n)
    (hs : 1 ≤ start) (hsn : start < n) (hz : a start = 0)
    (hstart : a (start + 1) = a n + (n - (start + 1)))
    (hunit : ∀ m, start < m → m < n → a m = a n + (n - m) ∧ jump m = 1)
    (hcomp : ¬ (candidate (n + 1)).Prime) (h5 : ¬ 5 ∣ candidate (n + 1))
    (hnext : 0 < a (n + 1)) : bound n := by
  let C := 6 * start + 5
  let t := n - (start + 1)
  let g := jump n
  let q := C.minFac
  let B := C.sqrt
  have hRestart := restart start hs hz
  have htEq : n = start + 1 + t := by dsimp [t]; omega
  have hOld : candidate n = C := by
    unfold candidate
    dsimp [C]
    change a (start + 1) = a n + t at hstart
    omega
  have hgC : g ∣ C := hOld ▸ gcd_dvd_candidate (a n) n
  have hgA : g ∣ a n := Nat.gcd_dvd_left _ _
  have hgLe : g ≤ a n := Nat.gcd_le_left _ hpos
  have hgPos : 1 < g := hj
  have hNotPrime : ¬ C.Prime := by
    unfold candidate at hOld
    intro hp
    rcases (Nat.dvd_prime hp).mp hgC with h | h <;> omega
  have hqSq : q ^ 2 ≤ C := Nat.minFac_sq_le_self (by dsimp [C]; omega) hNotPrime
  have hqB : q ≤ B := Nat.le_sqrt'.mpr hqSq
  have ht : t < q := by
    have h := gap_before_full n start hsn hstart hunit
    change a (start + 1) < a n + (candidate n).minFac at h
    rw [hOld] at h
    change a (start + 1) = a n + t at hstart
    change a (start + 1) < a n + q at h
    omega
  by_cases hsmall : start < 100
  · have hB : B < 25 := Nat.sqrt_lt'.mpr (by dsimp [C]; omega)
    have hlt : n < 126 := by omega
    exact small_indices ⟨n, hlt⟩ hn hpos hj hnext hcomp h5
  have hEqu : C = 3 * a n + (3 * t + 2) := by
    change a (start + 1) = a n + t at hstart
    dsimp [C]
    omega
  have hgD : g ∣ 3 * t + 2 :=
    (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hgA 3)).mpr (hEqu ▸ hgC)
  have hgUpper := Nat.le_of_dvd (by omega : 0 < 3 * t + 2) hgD
  have hDrop : a (n + 1) + g = a n := by
    have h := step n hn hpos
    change a (n + 1) = a n - g at h
    omega
  have hNew : candidate (n + 1) ≤ C := by
    unfold candidate
    dsimp [C]
    change a (start + 1) = a n + t at hstart
    omega
  have hqNew : (candidate (n + 1)).minFac ≤ B := by
    have hsquare := Nat.minFac_sq_le_self (n := candidate (n + 1)) (by unfold candidate; omega) hcomp
    exact Nat.le_sqrt'.mpr (hsquare.trans hNew)
  have hLarge : 30 * B < 8 * start + 7 := by
    by_cases hB : B ≤ 25
    · omega
    · have h := Nat.mul_le_mul_left B (show 26 ≤ B by omega)
      have hBs : B * B ≤ C := Nat.sqrt_le C
      dsimp [C] at hBs
      omega
  unfold bound candidate
  have hqNew' : (2 * a (n + 1) + (2 * (n + 1) + 1)).minFac ≤ B := hqNew
  change a (start + 1) = a n + t at hstart
  omega

private def previous_jump (n : ℕ) : Prop :=
  ∃ k, 1 ≤ k ∧ k < n ∧ 0 < a k ∧ 1 < jump k ∧
    ∀ m, k < m → m < n → a m = a n + (n - m) ∧ jump m = 1

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → 0 < a n → 1 < jump n → 0 < a (n + 1) →
  previous_jump n → ¬ (candidate (n + 1)).Prime → ¬ 5 ∣ candidate (n + 1) →
  3 ∣ candidate (n + 1) → bound n

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → 0 < a n → 1 < jump n → 0 < a (n + 1) →
  previous_jump n → ¬ (candidate (n + 1)).Prime → ¬ 5 ∣ candidate (n + 1) →
  ¬ 3 ∣ candidate (n + 1) → bound n

theorem main : H1 → H2 → OMA.R_oeis_a261302_R1_H2_R1.H2 := by
  intro h1 h2 n hn hnPos hJump hnNext
  dsimp only
  intro hcomp h5
  change bound n
  rcases unit_stretch n hn hnPos with ⟨k, hk, hkn, hkind, hstart, _, hunit⟩ | hone
  · rcases hkind with hz | ⟨hpos, hnonunit⟩
    · exact first_jump n k hn hnPos hJump hk hkn hz hstart hunit hcomp h5 hnNext
    · have hprev : previous_jump n := ⟨k, hk, hkn, hpos, hnonunit, hunit⟩
      by_cases h3 : 3 ∣ candidate (n + 1)
      · exact h1 n hn hnPos hJump hnNext hprev hcomp h5 h3
      · exact h2 n hn hnPos hJump hnNext hprev hcomp h5 h3
  · subst n
    exact False.elim ((by decide : ¬ 1 < jump 1) hJump)

end OMA.R_oeis_a261302_R1_H2_R1_H2_R1
