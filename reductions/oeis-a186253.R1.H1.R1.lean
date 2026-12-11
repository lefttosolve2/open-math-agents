import OMAReductions.R_oeis_a186253_R1

/-!
A terminal decrement greater than one must be preceded, in the same countdown,
by a proper gcd drop. Within the final phase the index plus value is constant,
and all values above the terminal divisor are coprime to that sum. The remaining
conditions concern prime and composite terminal divisors after a proper drop.
-/

namespace OMA.R_oeis_a186253_R1_H1_R1

open OMA.S_oeis_a186253 (v)
open OMA.R_oeis_a186253_R1 (after_positive after_zero)

private theorem countdown_phase (k : ℕ) (hk : 0 < v k) :
    ∃ j ≤ k, (j = 0 ∨ v (j - 1) = 0 ∨ 1 < Nat.gcd (v (j - 1)) j) ∧
      (∀ i, j ≤ i → i ≤ k → i + v i = k + v k) ∧
      (∀ i, j ≤ i → i < k → Nat.gcd (v i) (i + 1) = 1) := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, Or.inl rfl, ?_, ?_⟩
    · intro i _ hi
      obtain rfl : i = 0 := by omega
      rfl
    · intro i _ hi
      omega
  | succ k ih =>
    by_cases hzero : v k = 0
    · refine ⟨k + 1, le_rfl, Or.inr (Or.inl (by simpa using hzero)), ?_, ?_⟩
      · intro i hlo hhi
        obtain rfl : i = k + 1 := by omega
        rfl
      · intro i hlo hhi
        omega
    have hpos : 0 < v k := Nat.pos_of_ne_zero hzero
    by_cases hunit : Nat.gcd (v k) (k + 1) = 1
    · obtain ⟨j, hj, hstart, hsum, hsteps⟩ := ih hpos
      have hnext := after_positive k hpos
      rw [hunit] at hnext
      have hsame : k + 1 + v (k + 1) = k + v k := by omega
      refine ⟨j, by omega, hstart, ?_, ?_⟩
      · intro i hlo hhi
        by_cases hi : i = k + 1
        · subst i
          rfl
        · rw [hsum i hlo (by omega)]
          omega
      · intro i hlo hhi
        by_cases hi : i = k
        · simpa [hi] using hunit
        · exact hsteps i hlo (by omega)
    · have hgpos : 0 < Nat.gcd (v k) (k + 1) := Nat.gcd_pos_of_pos_left _ hpos
      refine ⟨k + 1, le_rfl, Or.inr (Or.inr ?_), ?_, ?_⟩
      · simpa only [Nat.add_sub_cancel] using (show 1 < Nat.gcd (v k) (k + 1) by omega)
      · intro i hlo hhi
        obtain rfl : i = k + 1 := by omega
        rfl
      · intro i hlo hhi
        omega

private theorem phase_coprime {j k x : ℕ}
    (hsum : ∀ i, j ≤ i → i ≤ k → i + v i = k + v k)
    (hsteps : ∀ i, j ≤ i → i < k → Nat.gcd (v i) (i + 1) = 1)
    (hj : j ≤ k) (hlo : v k < x) (hhi : x ≤ v j) :
    Nat.gcd x (k + 1 + v k) = 1 := by
  have hstart := hsum j le_rfl hj
  let i := k + v k - x
  have hlo_i : j ≤ i := by dsimp [i]; omega
  have hhi_i : i < k := by dsimp [i]; omega
  have hsum_i := hsum i hlo_i hhi_i.le
  have hi : i = k + v k - x := rfl
  have hv : v i = x := by omega
  have htotal : k + 1 + v k = i + 1 + x := by dsimp [i]; omega
  rw [htotal, Nat.gcd_add_self_right]
  simpa only [hv] using hsteps i hlo_i hhi_i

private theorem no_reset_phase {j d : ℕ} (hj : 0 < j) (hreset : v (j - 1) = 0)
    (hd : 1 < d) (hle : d ≤ j) (hdiv : d ∣ 2 * j + 1)
    (hcop : ∀ x, d < x → x ≤ j → Nat.gcd x (2 * j + 1) = 1) : False := by
  obtain ⟨t, ht⟩ := hdiv
  have ht3 : 3 ≤ t := by
    by_contra! h
    have hmul : d * t ≤ d * 2 := Nat.mul_le_mul_left d (by omega)
    omega
  by_cases ht_eq : t = 3
  · have hthree : (3 : ℕ) ∣ 2 * j + 1 := by
      rw [ht, ht_eq, Nat.mul_comm]
      exact dvd_mul_right 3 d
    let x := 3 * (d / 3 + 1)
    by_cases hx : x ≤ j
    · have hg := hcop x (by dsimp [x]; omega) hx
      have hbad : (3 : ℕ) ∣ Nat.gcd x (2 * j + 1) :=
        Nat.dvd_gcd (dvd_mul_right 3 _) hthree
      rw [hg] at hbad
      exact (by decide : ¬ (3 : ℕ) ∣ 1) hbad
    · have hj4 : j = 4 := by dsimp [x] at hx; rw [ht_eq] at ht; omega
      subst j
      exact (by decide : v (4 - 1) ≠ 0) hreset
  · have ht4 : 4 ≤ t := by omega
    have hmul : d * 4 ≤ d * t := Nat.mul_le_mul_left d ht4
    have hx : 2 * d ≤ j := by omega
    have hg := hcop (2 * d) (by omega) hx
    have hbad : d ∣ Nat.gcd (2 * d) (2 * j + 1) :=
      Nat.dvd_gcd (dvd_mul_left d 2) ⟨t, ht⟩
    rw [hg] at hbad
    have := Nat.dvd_one.mp hbad
    omega

/-- The terminal prime divisor in a phase following a proper drop gives a prime landing index. -/
def H1 : Prop :=
  ∀ i d : ℕ, 0 < v i → 1 < Nat.gcd (v i) (i + 1) → d.Prime →
    d ≤ v (i + 1) → d ∣ i + 2 + v (i + 1) →
    (∀ x, d < x → x ≤ v (i + 1) → Nat.gcd x (i + 2 + v (i + 1)) = 1) →
    (i + 2 + v (i + 1) - d + 1).Prime

/-- A composite terminal divisor after a proper drop is within one least prime factor of
its starting value. Only this short final phase needs to be considered. -/
def H2 : Prop :=
  ∀ i d : ℕ, 0 < v i → 1 < Nat.gcd (v i) (i + 1) → 1 < d → ¬d.Prime →
    d ≤ v (i + 1) → v (i + 1) < d + d.minFac → d ∣ i + 2 + v (i + 1) →
    (∀ x, d < x → x ≤ v (i + 1) → Nat.gcd x (i + 2 + v (i + 1)) = 1) →
    (i + 2 + v (i + 1) - d + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a186253_R1.H1 := by
  intro hprime hcomposite k hd hdiv
  obtain ⟨j, hj, hstart, hsum, hsteps⟩ := countdown_phase k (by omega)
  have heq := hsum j le_rfl hj
  have hle : v k ≤ v j := by omega
  have hdivsum : v k ∣ k + 1 + v k := dvd_add hdiv (dvd_refl _)
  have hcop := fun x => phase_coprime hsum hsteps hj (x := x)
  have hj0 : 0 < j := by
    by_contra! h
    have hj_eq : j = 0 := by omega
    subst j
    have hv0 : v 0 = 1 := rfl
    omega
  have hnonzero : v (j - 1) ≠ 0 := by
    intro hz
    have hvj : v j = j := by
      have h := after_zero (j - 1) hz
      rwa [show j - 1 + 1 = j by omega] at h
    have htotal : k + 1 + v k = 2 * j + 1 := by omega
    rw [htotal] at hdivsum
    exact no_reset_phase hj0 hz hd (by omega) hdivsum fun x hx hbound => by
      simpa only [htotal] using hcop x hx (by omega)
  have hdrop : 1 < Nat.gcd (v (j - 1)) j :=
    (hstart.resolve_left (by omega)).resolve_left hnonzero
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hpos : 0 < v i := by simpa using Nat.pos_of_ne_zero hnonzero
  have hproper : 1 < Nat.gcd (v i) (i + 1) := by simpa using hdrop
  have htotal : i + 2 + v (i + 1) = k + 1 + v k := by omega
  have hsize : i + 2 + v (i + 1) - v k + 1 = k + 2 := by omega
  rw [← hsize]
  by_cases hp : (v k).Prime
  · exact hprime i (v k) hpos hproper hp hle (by rwa [htotal])
      (fun x hx hx' => by simpa only [htotal] using hcop x hx hx')
  · have hfac : (v k).minFac.Prime := Nat.minFac_prime (by omega)
    have hfac_dvd := Nat.minFac_dvd (v k)
    have hbound : v (i + 1) < v k + (v k).minFac := by
      by_contra! hlarge
      have hg := hcop (v k + (v k).minFac) (by have := hfac.two_le; omega) hlarge
      have hbad := Nat.dvd_gcd (dvd_add hfac_dvd (dvd_refl _)) (hfac_dvd.trans hdivsum)
      rw [hg] at hbad
      have := Nat.dvd_one.mp hbad
      exact hfac.ne_one this
    exact hcomposite i (v k) hpos hproper hd hp hle hbound (by rwa [htotal])
      (fun x hx hx' => by simpa only [htotal] using hcop x hx hx')

end OMA.R_oeis_a186253_R1_H1_R1
