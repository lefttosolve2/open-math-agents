import OMAStatements.S_mo_454384
import Mathlib
open OMA.S_mo_454384

theorem OMA.S_mo_454384.perturb (p : ℕ) (n e : ℤ) (d : ℕ) (h : hasPadicVal p n d)
    (he : (p : ℤ) ^ (d + 1) ∣ e) : hasPadicVal p (n + e) d := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨dvd_add h1 (dvd_trans (pow_dvd_pow _ (Nat.le_succ d)) he), fun h3 => h2 ?_⟩
  have := dvd_sub h3 he
  simpa using this

theorem OMA.S_mo_454384.prime_dvd_pow (p a : ℕ) (hp : isPrime p) : ∀ k, p ∣ a ^ k → p ∣ a
  | 0, h => by
    have := Nat.le_of_dvd one_pos (by simpa using h)
    have := hp.1; omega
  | k + 1, h => by
    rw [pow_succ] at h
    rcases hp.2 _ _ h with h' | h'
    · exact OMA.S_mo_454384.prime_dvd_pow p a hp k h'
    · exact h'

theorem OMA.S_mo_454384.not_dvd_small (p : ℕ) (hp : isPrime p) (h5 : 5 ≤ p) (i j : ℕ) :
    ¬ p ∣ 2 ^ i * 3 ^ j := by
  intro h
  rcases hp.2 _ _ h with h' | h'
  · have := Nat.le_of_dvd (by norm_num) (OMA.S_mo_454384.prime_dvd_pow p 2 hp i h'); omega
  · have := Nat.le_of_dvd (by norm_num) (OMA.S_mo_454384.prime_dvd_pow p 3 hp j h'); omega

theorem OMA.S_mo_454384.prodNat_bounds (B : ℕ) (f : ℕ → ℕ) (hB : 1 ≤ B) :
    ∀ g, (∀ k, k < g → 1 ≤ f k ∧ f k ≤ B) → 1 ≤ prodNat f g ∧ prodNat f g ≤ B ^ g
  | 0, _ => by simp [prodNat]
  | g + 1, h => by
    obtain ⟨ih1, ih2⟩ := OMA.S_mo_454384.prodNat_bounds B f hB g (fun k hk => h k (by omega))
    obtain ⟨hf1, hf2⟩ := h g (by omega)
    simp only [prodNat, pow_succ]
    exact ⟨one_le_mul ih1 hf1, Nat.mul_le_mul ih2 hf2⟩

theorem OMA.S_mo_454384.prodNat_const (B : ℕ) : ∀ g, prodNat (fun _ => B) g = B ^ g
  | 0 => rfl
  | g + 1 => by rw [prodNat, OMA.S_mo_454384.prodNat_const B g, pow_succ]

/-- Max-inequalities give the compact bound; Δ(−3, 2+pᵐ) = 27pᵐ(4+pᵐ) with p ∤ 108 gives exact
valuation m; perturbing by p^M changes Δ and j by multiples of p^M, preserving valuations below M;
the 2×2 monodromy facts are integer inequalities and det(UᵀMU) = det(U)² det M; products are
bounded factorwise. -/
theorem OMA.solution : type_of% @OMA.S_mo_454384.main := by
  refine ⟨fun i vN vD h => ⟨?_, fun c hc => ?_⟩, fun p hp h5 m hm => ?_, fun p a₀ b₀ u v d r M => ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [multCompOrder, neronCompactBound]
    exact max_le (le_max_of_le_left (by omega)) (le_max_of_le_right (by norm_num))
  · simp only [neronCompactBound]; exact le_max_of_le_right hc
  · have hD : weierstrassDisc (-3) (2 + (p : ℤ) ^ m) = 27 * (p : ℤ) ^ m * (4 + (p : ℤ) ^ m) := by
      simp only [weierstrassDisc]; ring
    have hp0 : (0 : ℤ) < p := by have := hp.1; omega
    refine ⟨hD, ?_, ?_, ?_, ?_⟩
    · rw [hD]; positivity
    · rw [hD]
      refine ⟨⟨27 * (4 + (p : ℤ) ^ m), by ring⟩, fun hdiv => ?_⟩
      rw [pow_succ] at hdiv
      have hdiv' : (p : ℤ) ∣ 27 * (4 + (p : ℤ) ^ m) := by
        have e : 27 * (p : ℤ) ^ m * (4 + (p : ℤ) ^ m) = (p : ℤ) ^ m * (27 * (4 + (p : ℤ) ^ m)) := by
          ring
        rw [e] at hdiv
        exact (mul_dvd_mul_iff_left (pow_ne_zero m hp0.ne')).mp hdiv
      have h108 : (p : ℤ) ∣ 108 := by
        have : (p : ℤ) ∣ 27 * (p : ℤ) ^ m := by
          obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
          exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
        have := dvd_sub hdiv' this
        have e : 27 * (4 + (p : ℤ) ^ m) - 27 * (p : ℤ) ^ m = 108 := by ring
        rwa [e] at this
      have : p ∣ 2 ^ 2 * 3 ^ 3 := by exact_mod_cast h108
      exact OMA.S_mo_454384.not_dvd_small p hp h5 2 3 this
    · refine ⟨by simp, fun hdiv => ?_⟩
      simp only [jNum, zero_add, pow_one] at hdiv
      have : (p : ℤ) ∣ 2 ^ 8 * 3 ^ 6 := by
        have e : (6912 : ℤ) * (-3) ^ 3 = -(2 ^ 8 * 3 ^ 6) := by norm_num
        rw [e, dvd_neg] at hdiv; exact hdiv
      have : p ∣ 2 ^ 8 * 3 ^ 6 := by exact_mod_cast this
      exact OMA.S_mo_454384.not_dvd_small p hp h5 8 6 this
    · simp only [multCompOrder, Nat.cast_zero, sub_zero]
      exact max_eq_left (by exact_mod_cast hm)
  · intro hD hj hdM hrM
    have hM1 : ((p : ℤ) ^ (d + 1)) ∣ (p : ℤ) ^ M := pow_dvd_pow _ hdM
    have hM2 : ((p : ℤ) ^ (r + 1)) ∣ (p : ℤ) ^ M := pow_dvd_pow _ hrM
    constructor
    · have e : weierstrassDisc (a₀ + (p : ℤ) ^ M * u) (b₀ + (p : ℤ) ^ M * v) =
          weierstrassDisc a₀ b₀ + (p : ℤ) ^ M * (4 * (3 * a₀ ^ 2 * u + 3 * a₀ * (p : ℤ) ^ M * u ^ 2
            + (p : ℤ) ^ (2 * M) * u ^ 3) + 27 * (2 * b₀ * v + (p : ℤ) ^ M * v ^ 2)) := by
        simp only [weierstrassDisc]; ring
      rw [e]
      exact OMA.S_mo_454384.perturb p _ _ d hD (Dvd.dvd.mul_right hM1 _)
    · have e : jNum (a₀ + (p : ℤ) ^ M * u) =
          jNum a₀ + (p : ℤ) ^ M * (6912 * (3 * a₀ ^ 2 * u + 3 * a₀ * (p : ℤ) ^ M * u ^ 2
            + (p : ℤ) ^ (2 * M) * u ^ 3)) := by
        simp only [jNum]; ring
      rw [e]
      exact OMA.S_mo_454384.perturb p _ _ r hj (Dvd.dvd.mul_right hM2 _)
  · intro hD hdM
    have hM1 : ((p : ℤ) ^ (d + 1)) ∣ (p : ℤ) ^ M := pow_dvd_pow _ hdM
    refine ⟨?_, ⟨6912 * u ^ 3, by simp only [jNum]; ring⟩, by omega⟩
    have e : weierstrassDisc ((p : ℤ) ^ M * u) (b₀ + (p : ℤ) ^ M * v) =
        weierstrassDisc 0 b₀ + (p : ℤ) ^ M * (4 * (p : ℤ) ^ (2 * M) * u ^ 3 +
          27 * (2 * b₀ * v + (p : ℤ) ^ M * v ^ 2)) := by
      simp only [weierstrassDisc]; ring
    rw [e]
    exact OMA.S_mo_454384.perturb p _ _ d hD (Dvd.dvd.mul_right hM1 _)
  · intro m11 m12 m22 h11 hdet
    simp only [monodromyDet2] at hdet ⊢
    have h22 : 0 < m22 := by nlinarith [sq_nonneg m12]
    refine ⟨h22, by omega, by nlinarith [sq_nonneg m12], ⟨fun h => ?_, fun h => by rw [h]; ring⟩,
      fun B hB1 hB2 => ?_⟩
    · have : m12 ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    · nlinarith [sq_nonneg m12, mul_le_mul hB1 hB2 h22.le (by linarith)]
  · intro m11 m12 m22 u11 u12 u21 u22 hU
    have e : monodromyDet2 (cong11 m11 m12 m22 u11 u21) (cong12 m11 m12 m22 u11 u12 u21 u22)
        (cong22 m11 m12 m22 u12 u22) =
        (u11 * u22 - u12 * u21) ^ 2 * monodromyDet2 m11 m12 m22 := by
      simp only [monodromyDet2, cong11, cong12, cong22]; ring
    rw [e]
    rcases hU with h | h <;> rw [h] <;> ring
  · intro m hm
    simp only [monodromyDet2]
    refine ⟨by ring, by ring, by nlinarith, by nlinarith, fun h2 => by nlinarith⟩
  · intro g B f hB hf
    obtain ⟨h1, h2⟩ := OMA.S_mo_454384.prodNat_bounds B f hB g hf
    exact ⟨h1, h2, OMA.S_mo_454384.prodNat_const B g⟩
