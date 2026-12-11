import OMAStatements.S_oeis_a327741
import Mathlib

namespace OMA.R_oeis_a327741_R1

open OMA.S_oeis_a327741 (IsPrimeTriple)

/-- The three positive coefficients have distinct squares in arithmetic progression. -/
theorem coefficients {s t : ℕ} (hst : t < s) (hbound : 2 * s ^ 2 < (s + t) ^ 2) :
    let a := s ^ 2 + t ^ 2
    let b := s ^ 2 + 2 * s * t - t ^ 2
    let c := 2 * s * t + t ^ 2 - s ^ 2
    0 < c ∧ c < a ∧ a < b ∧ b ^ 2 + c ^ 2 = 2 * a ^ 2 := by
  dsimp only
  have hs2 : t ^ 2 < s ^ 2 := Nat.pow_lt_pow_left hst (by decide)
  have hpos : s ^ 2 < 2 * s * t + t ^ 2 := by nlinarith
  have ht : 0 < t := by
    by_contra! ht
    have he : t = 0 := by omega
    simp [he] at hbound
    omega
  have hprod : 0 < t * (s - t) := Nat.mul_pos ht (by omega)
  have hprod' : 0 < s * (s - t) := Nat.mul_pos (by omega) (by omega)
  have hta : t * (s - t) + t ^ 2 = s * t := by
    rw [Nat.mul_sub]
    have h := Nat.mul_le_mul_left t hst.le
    rw [pow_two]
    rw [Nat.mul_comm s t]
    omega
  have hsa : s * (s - t) + s * t = s ^ 2 := by
    rw [Nat.mul_sub, pow_two]
    have h := Nat.mul_le_mul_left s hst.le
    omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [Nat.mul_assoc 2 s t] at hpos ⊢
    omega
  · rw [Nat.mul_assoc 2 s t]
    omega
  · apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub (show t ^ 2 ≤ s ^ 2 + 2 * s * t by omega), Nat.cast_sub hpos.le]
    ring

/-- The prime values, when present, are a strict arithmetic progression. -/
theorem progression {s t u : ℕ} (hst : t < s) (hbound : 2 * s ^ 2 < (s + t) ^ 2)
    (hu : 0 < u) :
    let A := u ^ 2 * (s ^ 2 + t ^ 2) ^ 2 + 1
    let B := u ^ 2 * (s ^ 2 + 2 * s * t - t ^ 2) ^ 2 + 1
    let C := u ^ 2 * (2 * s * t + t ^ 2 - s ^ 2) ^ 2 + 1
    C < A ∧ A < B ∧ C + B = 2 * A := by
  dsimp only
  obtain ⟨_, hca, hab, he⟩ := coefficients hst hbound
  have hca2 := Nat.pow_lt_pow_left hca (show 2 ≠ 0 by decide)
  have hab2 := Nat.pow_lt_pow_left hab (show 2 ≠ 0 by decide)
  have hpos := pow_pos hu 2
  have hl := Nat.mul_lt_mul_of_pos_left hca2 hpos
  have hr := Nat.mul_lt_mul_of_pos_left hab2 hpos
  have hc := congrArg (u ^ 2 * ·) he
  rw [Nat.mul_add, Nat.mul_left_comm] at hc
  omega

/-- Multiples of the product of any fixed finite prime sieve avoid all of its divisors. -/
theorem fixed_sieve (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (N : ℕ) :
    ∃ u > N, ∀ p ∈ T, ∀ c : ℕ, ¬ p ∣ u ^ 2 * c ^ 2 + 1 := by
  let D : ℕ := ∏ p ∈ T, p
  have hD : 0 < D := Finset.prod_pos fun p hp => (hT p hp).pos
  let u := D * (N + 1)
  have hu : N < u := by
    have h := Nat.mul_le_mul_right (N + 1) (show 1 ≤ D by omega)
    simp only [one_mul] at h
    omega
  refine ⟨u, hu, fun p hp c hd => ?_⟩
  have hpD : p ∣ D := Finset.dvd_prod_of_mem id hp
  have hpu : p ∣ u := dvd_mul_of_dvd_left hpD _
  have hpd : p ∣ u ^ 2 * c ^ 2 := dvd_mul_of_dvd_left (dvd_pow hpu (by decide : 2 ≠ 0)) _
  exact (hT p hp).not_dvd_one ((Nat.dvd_add_iff_right hpd).mpr hd)

/-- Every prime divisor of a square plus one is two or congruent to one modulo four. -/
theorem factor_class {p x : ℕ} (hp : p.Prime) (hdiv : p ∣ x ^ 2 + 1) :
    p = 2 ∨ p % 4 = 1 := by
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  right
  let _ : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at hz
  have hsq : (x : ZMod p) ^ 2 = -1 := eq_neg_of_add_eq_zero_left hz
  have hfour := ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  omega

private theorem no_small_dvd {p d : ℕ} (hp : p.Prime) (hd : d.Prime) (hlt : d < p) : ¬ d ∣ p := by
  intro h
  rcases (Nat.dvd_prime hp).mp h with he | he
  · have := hd.two_le
    omega
  · omega

/-- In the positive tail, the middle value enforces the parity of the scaling factor. -/
theorem scaling_parity {s t u : ℕ} (hst : t < s) (hu : 1 < u) (h : IsPrimeTriple s t u) :
    2 ∣ u * (s + t) := by
  have hs : 0 < s := by omega
  have hcoef : 0 < s ^ 2 + t ^ 2 := by have := pow_pos hs 2; omega
  have hu2 : 4 ≤ u ^ 2 := by nlinarith
  have hcoef2 : 1 ≤ (s ^ 2 + t ^ 2) ^ 2 := by have := pow_pos hcoef 2; omega
  have hmul := Nat.mul_le_mul hu2 hcoef2
  have hnd := no_small_dvd h.1 Nat.prime_two (by omega)
  have hzero : ∀ a b c : ZMod 2,
      a ^ 2 * (b ^ 2 + c ^ 2) ^ 2 + 1 ≠ 0 → a * (b + c) = 0 := by decide
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  apply hzero
  intro he
  apply hnd
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact he

private theorem five_table : ∀ x y z : ZMod 5, y ^ 2 + z ^ 2 = 0 → (y ≠ 0 ∨ z ≠ 0) →
    x ^ 2 * (y ^ 2 + 2 * y * z - z ^ 2) ^ 2 + 1 ≠ 0 →
    x ^ 2 * (2 * y * z + z ^ 2 - y ^ 2) ^ 2 + 1 ≠ 0 → x = 0 := by decide

/-- If the middle coefficient vanishes modulo five without both parameters vanishing,
then large prime endpoints force the scaling factor to be a multiple of five. -/
theorem scaling_five {s t u : ℕ} (hst : t < s) (hbound : 2 * s ^ 2 < (s + t) ^ 2)
    (hu : 2 < u) (h : IsPrimeTriple s t u)
    (ha : (s : ZMod 5) ^ 2 + (t : ZMod 5) ^ 2 = 0)
    (hn : (s : ZMod 5) ≠ 0 ∨ (t : ZMod 5) ≠ 0) : (u : ZMod 5) = 0 := by
  have hs2 : t ^ 2 ≤ s ^ 2 + 2 * s * t := by
    have := Nat.pow_lt_pow_left hst (show 2 ≠ 0 by decide)
    omega
  have ht2 : s ^ 2 ≤ 2 * s * t + t ^ 2 := by nlinarith
  obtain ⟨hCpos, hCA, hAB, _⟩ := coefficients hst hbound
  have hu2 : 9 ≤ u ^ 2 := by nlinarith
  have hB2 : 1 ≤ (s ^ 2 + 2 * s * t - t ^ 2) ^ 2 := by
    have := pow_pos (by omega : 0 < s ^ 2 + 2 * s * t - t ^ 2) 2
    omega
  have hC2 : 1 ≤ (2 * s * t + t ^ 2 - s ^ 2) ^ 2 := by have := pow_pos hCpos 2; omega
  have hmB := Nat.mul_le_mul hu2 hB2
  have hmC := Nat.mul_le_mul hu2 hC2
  have hb := no_small_dvd h.2.1 (by decide : Nat.Prime 5) (by omega)
  have hc := no_small_dvd h.2.2 (by decide : Nat.Prime 5) (by omega)
  refine five_table _ _ _ ha hn ?_ ?_
  · intro he
    apply hb
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast [Nat.cast_sub hs2]
    exact he
  · intro he
    apply hc
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast [Nat.cast_sub ht2]
    exact he

/-- The two endpoints have arbitrarily large prime pairs passing their necessary scaling sieve. -/
def H1 : Prop := ∀ s t : ℕ, t < s → 2 * s ^ 2 < (s + t) ^ 2 → ∀ N : ℕ, ∃ u > N,
  2 < u ∧ 2 ∣ u * (s + t) ∧
  (((s : ZMod 5) ^ 2 + (t : ZMod 5) ^ 2 = 0) →
    ((s : ZMod 5) ≠ 0 ∨ (t : ZMod 5) ≠ 0) → (u : ZMod 5) = 0) ∧
  (u ^ 2 * (s ^ 2 + 2 * s * t - t ^ 2) ^ 2 + 1).Prime ∧
  (u ^ 2 * (2 * s * t + t ^ 2 - s ^ 2) ^ 2 + 1).Prime

/-- At arbitrarily late cutoffs, the first eligible prime pair has a prime midpoint. -/
def H2 : Prop := ∀ s t : ℕ, t < s → 2 * s ^ 2 < (s + t) ^ 2 → ∀ N : ℕ, ∃ C ≥ N,
  let good := fun u : ℕ => 2 < u ∧ 2 ∣ u * (s + t) ∧
    (((s : ZMod 5) ^ 2 + (t : ZMod 5) ^ 2 = 0) →
      ((s : ZMod 5) ≠ 0 ∨ (t : ZMod 5) ≠ 0) → (u : ZMod 5) = 0) ∧
    (u ^ 2 * (s ^ 2 + 2 * s * t - t ^ 2) ^ 2 + 1).Prime ∧
    (u ^ 2 * (2 * s * t + t ^ 2 - s ^ 2) ^ 2 + 1).Prime
  ∀ u > C, good u → (∀ v > C, good v → u ≤ v) →
    (u ^ 2 * (s ^ 2 + t ^ 2) ^ 2 + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327741.main := by
  classical
  intro h₁ h₂ s t hst hbound
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨C, hNC, hC⟩ := h₂ s t hst hbound N
  let u := Nat.find (h₁ s t hst hbound C)
  have hu := Nat.find_spec (h₁ s t hst hbound C)
  change C < u ∧ _ at hu
  have hp := hC u hu.1 hu.2 (fun v hv hg => Nat.find_min' (h₁ s t hst hbound C) ⟨hv, hg⟩)
  exact ⟨u, ⟨by omega, hp, hu.2.2.2.2.1, hu.2.2.2.2.2⟩, by omega⟩

/-- The endpoint and midpoint obligations together are equivalent to the original conjecture. -/
theorem target_iff_progression : (type_of% @OMA.S_oeis_a327741.main) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  constructor
  · intro s t hst hbound N
    obtain ⟨u, ⟨_, hprime⟩, hu⟩ := (h s t hst hbound).exists_gt (N + 2)
    exact ⟨u, by omega, by omega, scaling_parity hst (by omega) hprime,
      scaling_five hst hbound (by omega) hprime, hprime.2.1, hprime.2.2⟩
  · intro s t hst hbound N
    obtain ⟨u, ⟨_, hprime⟩, hu⟩ := (h s t hst hbound).exists_gt (N + 2)
    refine ⟨u - 1, by omega, fun v hv _ hmin => ?_⟩
    have hle := hmin u (by omega) ⟨by omega, scaling_parity hst (by omega) hprime,
      scaling_five hst hbound (by omega) hprime, hprime.2.1, hprime.2.2⟩
    have he : v = u := by omega
    simpa only [he] using hprime.1

end OMA.R_oeis_a327741_R1
