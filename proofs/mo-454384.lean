import OMAStatements.S_mo_454384
import Mathlib
-- Credit: @pankajarm

namespace OMA.X454384

open OMA.S_mo_454384

theorem hpv_shift (p : ℕ) (n m : ℤ) (d : ℕ) (h : hasPadicVal p n d)
    (hd : (p : ℤ) ^ (d + 1) ∣ m - n) : hasPadicVal p m d := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have : (p : ℤ) ^ d ∣ m - n := (pow_dvd_pow _ (Nat.le_succ d)).trans hd
    have := dvd_add this h1
    simpa using this
  · intro h3
    apply h2
    have := dvd_sub h3 hd
    simpa using this

theorem isPrime_prime (p : ℕ) (hp : isPrime p) : Nat.Prime p := by
  rw [Nat.prime_iff]
  refine ⟨by have := hp.1; omega, ?_, hp.2⟩
  intro h
  have := Nat.isUnit_iff.mp h
  have := hp.1
  omega

theorem part1 : ∀ (i : ℤ) (vN vD : ℕ), i ≤ (vN : ℤ) - (vD : ℤ) →
      multCompOrder vN vD ≤ neronCompactBound i ∧
      (∀ c : ℤ, c ≤ 4 → c ≤ neronCompactBound i) := by
  intro i vN vD h
  unfold multCompOrder neronCompactBound
  refine ⟨?_, ?_⟩
  · apply max_le
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by norm_num) (le_max_right _ _)
  · intro c hc
    exact le_trans hc (le_max_right _ _)

theorem part2 : ∀ (p : ℕ), isPrime p → 5 ≤ p → ∀ (m : ℕ), 1 ≤ m →
      weierstrassDisc (-3) (2 + (p : ℤ) ^ m) = 27 * (p : ℤ) ^ m * (4 + (p : ℤ) ^ m) ∧
      weierstrassDisc (-3) (2 + (p : ℤ) ^ m) ≠ 0 ∧
      hasPadicVal p (weierstrassDisc (-3) (2 + (p : ℤ) ^ m)) m ∧
      hasPadicVal p (jNum (-3)) 0 ∧
      multCompOrder 0 m = (m : ℤ) := by
  intro p hp h5 m hm
  have hP := isPrime_prime p hp
  have key : weierstrassDisc (-3) (2 + (p : ℤ) ^ m) = 27 * (p : ℤ) ^ m * (4 + (p : ℤ) ^ m) := by
    unfold weierstrassDisc; ring
  have hpos : (0 : ℤ) < (p : ℤ) ^ m := by positivity
  refine ⟨key, ?_, ?_, ?_, ?_⟩
  · rw [key]; positivity
  · rw [key]
    have hc : (27 * (p : ℤ) ^ m * (4 + (p : ℤ) ^ m)) = ((27 * p ^ m * (4 + p ^ m) : ℕ) : ℤ) := by
      push_cast; ring
    rw [hc]
    refine ⟨?_, ?_⟩
    · have : ((p : ℤ)) ^ m = ((p ^ m : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.natCast_dvd_natCast]
      exact Dvd.intro (27 * (4 + p ^ m)) (by ring)
    · have : ((p : ℤ)) ^ (m + 1) = ((p ^ (m + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.natCast_dvd_natCast]
      intro hd
      rw [pow_succ, show 27 * p ^ m * (4 + p ^ m) = p ^ m * (27 * (4 + p ^ m)) by ring] at hd
      have hd2 := Nat.dvd_of_mul_dvd_mul_left (by positivity) hd
      rcases (Nat.Prime.dvd_mul hP).mp hd2 with h | h
      · rw [show (27 : ℕ) = 3 ^ 3 by norm_num] at h
        have := Nat.le_of_dvd (by norm_num) (hP.dvd_of_dvd_pow h)
        omega
      · have hpm : p ∣ p ^ m := dvd_pow_self p (by omega)
        have h4 : p ∣ 4 := (Nat.dvd_add_right hpm).mp (by rwa [Nat.add_comm] at h)
        have := Nat.le_of_dvd (by norm_num) h4
        omega
  · refine ⟨by simp, ?_⟩
    intro hd
    have h' : (p : ℤ) ∣ ((186624 : ℕ) : ℤ) := by
      unfold jNum at hd
      have : (6912 : ℤ) * (-3) ^ 3 = -((186624 : ℕ) : ℤ) := by norm_num
      rw [this] at hd
      simpa using hd
    rw [Int.natCast_dvd_natCast] at h'
    have e : (186624 : ℕ) = 2 ^ 8 * 3 ^ 6 := by norm_num
    rw [e] at h'
    rcases (Nat.Prime.dvd_mul hP).mp h' with h | h
    · have := Nat.le_of_dvd (by norm_num) (hP.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) (hP.dvd_of_dvd_pow h); omega
  · unfold multCompOrder
    simp only [Nat.cast_zero, sub_zero]
    exact max_eq_left (by exact_mod_cast hm)

theorem part3 : ∀ (p : ℕ) (a₀ b₀ u v : ℤ) (d r M : ℕ),
      (hasPadicVal p (weierstrassDisc a₀ b₀) d → hasPadicVal p (jNum a₀) r →
        d + 1 ≤ M → r + 1 ≤ M →
        hasPadicVal p (weierstrassDisc (a₀ + (p : ℤ) ^ M * u) (b₀ + (p : ℤ) ^ M * v)) d ∧
        hasPadicVal p (jNum (a₀ + (p : ℤ) ^ M * u)) r) ∧
      (hasPadicVal p (weierstrassDisc 0 b₀) d → d + 1 ≤ M →
        hasPadicVal p (weierstrassDisc ((p : ℤ) ^ M * u) (b₀ + (p : ℤ) ^ M * v)) d ∧
        (p : ℤ) ^ (3 * M) ∣ jNum ((p : ℤ) ^ M * u) ∧
        d < 3 * M) := by
  intro p a₀ b₀ u v d r M
  refine ⟨?_, ?_⟩
  · intro h1 h2 hd hr
    refine ⟨hpv_shift p _ _ d h1 ?_, hpv_shift p _ _ r h2 ?_⟩
    · refine (pow_dvd_pow _ hd).trans ?_
      unfold weierstrassDisc
      exact Dvd.intro (4 * (3 * a₀ ^ 2 * u + 3 * a₀ * (p : ℤ) ^ M * u ^ 2
        + (p : ℤ) ^ M * (p : ℤ) ^ M * u ^ 3) + 27 * (2 * b₀ * v + (p : ℤ) ^ M * v ^ 2)) (by ring)
    · refine (pow_dvd_pow _ hr).trans ?_
      unfold jNum
      exact Dvd.intro (6912 * (3 * a₀ ^ 2 * u + 3 * a₀ * (p : ℤ) ^ M * u ^ 2
        + (p : ℤ) ^ M * (p : ℤ) ^ M * u ^ 3)) (by ring)
  · intro h1 hd
    refine ⟨hpv_shift p _ _ d h1 ?_, ?_, by omega⟩
    · refine (pow_dvd_pow _ hd).trans ?_
      unfold weierstrassDisc
      exact Dvd.intro (4 * ((p : ℤ) ^ M * (p : ℤ) ^ M * u ^ 3)
        + 27 * (2 * b₀ * v + (p : ℤ) ^ M * v ^ 2)) (by ring)
    · unfold jNum
      exact Dvd.intro (6912 * u ^ 3) (by ring)

theorem prodNat_bounds (B : ℕ) (f : ℕ → ℕ) :
    ∀ g, (∀ k, k < g → 1 ≤ f k ∧ f k ≤ B) → 1 ≤ prodNat f g ∧ prodNat f g ≤ B ^ g := by
  intro g
  induction g with
  | zero => intro _; simp [prodNat]
  | succ g ih =>
    intro hf
    obtain ⟨h1, h2⟩ := ih (fun k hk => hf k (by omega))
    obtain ⟨h3, h4⟩ := hf g (by omega)
    simp only [prodNat, pow_succ]
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
      Nat.mul_le_mul h2 h4⟩

theorem prodNat_const (B : ℕ) : ∀ g, prodNat (fun _ => B) g = B ^ g := by
  intro g
  induction g with
  | zero => simp [prodNat]
  | succ g ih => simp [prodNat, ih, pow_succ]

theorem part4 : ((∀ (m11 m12 m22 : ℤ), 0 < m11 → 0 < monodromyDet2 m11 m12 m22 →
      0 < m22 ∧
      1 ≤ monodromyDet2 m11 m12 m22 ∧
      monodromyDet2 m11 m12 m22 ≤ m11 * m22 ∧
      (monodromyDet2 m11 m12 m22 = m11 * m22 ↔ m12 = 0) ∧
      (∀ B : ℤ, m11 ≤ B → m22 ≤ B → monodromyDet2 m11 m12 m22 ≤ B ^ 2)) ∧
     (∀ (m11 m12 m22 u11 u12 u21 u22 : ℤ),
      (u11 * u22 - u12 * u21 = 1 ∨ u11 * u22 - u12 * u21 = -1) →
      monodromyDet2 (cong11 m11 m12 m22 u11 u21)
        (cong12 m11 m12 m22 u11 u12 u21 u22)
        (cong22 m11 m12 m22 u12 u22) = monodromyDet2 m11 m12 m22) ∧
     (∀ m : ℤ, 1 ≤ m →
      monodromyDet2 m 0 m = m ^ 2 ∧
      monodromyDet2 m (m - 1) m = 2 * m - 1 ∧
      0 < monodromyDet2 m 0 m ∧
      0 < monodromyDet2 m (m - 1) m ∧
      (2 ≤ m → monodromyDet2 m (m - 1) m < monodromyDet2 m 0 m)) ∧
     (∀ (g B : ℕ) (f : ℕ → ℕ), 1 ≤ B →
      (∀ k, k < g → 1 ≤ f k ∧ f k ≤ B) →
      1 ≤ prodNat f g ∧ prodNat f g ≤ B ^ g ∧ prodNat (fun _ => B) g = B ^ g)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m11 m12 m22 h1 h2
    unfold monodromyDet2 at *
    have hsq : 0 ≤ m12 ^ 2 := sq_nonneg _
    have h22 : 0 < m22 := by
      by_contra hc
      push Not at hc
      nlinarith
    refine ⟨h22, by omega, by linarith, ?_, ?_⟩
    · constructor
      · intro h; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
      · intro h; subst h; ring
    · intro B hB1 hB2
      nlinarith
  · intro m11 m12 m22 u11 u12 u21 u22 h
    have key : monodromyDet2 (cong11 m11 m12 m22 u11 u21)
        (cong12 m11 m12 m22 u11 u12 u21 u22) (cong22 m11 m12 m22 u12 u22)
        = (u11 * u22 - u12 * u21) ^ 2 * monodromyDet2 m11 m12 m22 := by
      unfold monodromyDet2 cong11 cong12 cong22; ring
    rw [key]
    rcases h with h | h <;> rw [h] <;> ring
  · intro m hm
    unfold monodromyDet2
    refine ⟨by ring, by ring, by nlinarith, by nlinarith, ?_⟩
    intro h2
    nlinarith
  · intro g B f hB hf
    exact ⟨(prodNat_bounds B f g hf).1, (prodNat_bounds B f g hf).2, prodNat_const B g⟩

end OMA.X454384

theorem OMA.solution : type_of% @OMA.S_mo_454384.main :=
  ⟨OMA.X454384.part1, OMA.X454384.part2, OMA.X454384.part3, OMA.X454384.part4⟩
