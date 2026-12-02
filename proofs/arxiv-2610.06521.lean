import OMAStatements.S_arxiv_2610_06521
import Mathlib

namespace OMA.S_arxiv_2610_06521

private lemma Fns_eq_Fsp (x y : ℤ) : Fns x y = Fsp (x - 5 * y) (-2 * y) := by
  unfold Fns Fsp
  ring

private lemma Fsp_odd {x y : ℤ} (hxy : Int.gcd x y = 1) : Odd (Fsp x y) := by
  have hnot : ¬ (2 ∣ x ∧ 2 ∣ y) := by
    rintro ⟨hx, hy⟩
    have hd : 2 ∣ Int.gcd x y := Int.dvd_gcd hx hy
    rw [hxy] at hd
    norm_num at hd
  rcases Int.even_or_odd x with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases Int.even_or_odd y with ⟨b, hb⟩ | ⟨b, hb⟩
  · exfalso
    exact hnot ⟨⟨a, by linarith⟩, ⟨b, by linarith⟩⟩
  · refine ⟨4 * a ^ 3 - 8 * a ^ 2 * (2 * b + 1) + 3 * a * (2 * b + 1) ^ 2 +
        4 * b ^ 3 + 6 * b ^ 2 + 3 * b, ?_⟩
    unfold Fsp
    rw [ha, hb]
    ring
  · refine ⟨4 * a ^ 3 + 6 * a ^ 2 + 3 * a - 4 * (2 * a + 1) ^ 2 * b +
        6 * (2 * a + 1) * b ^ 2 + 4 * b ^ 3, ?_⟩
    unfold Fsp
    rw [ha, hb]
    ring
  · refine ⟨4 * a ^ 3 + 6 * a ^ 2 + 3 * a - 2 * (2 * a + 1) ^ 2 * (2 * b + 1) +
        3 * (2 * a + 1) * (2 * b ^ 2 + 2 * b) + 3 * a + 2 + 4 * b ^ 3 + 6 * b ^ 2 + 3 * b, ?_⟩
    unfold Fsp
    rw [ha, hb]
    ring

private lemma Fsp_ne_zero {x y : ℤ} (hxy : Int.gcd x y = 1) : Fsp x y ≠ 0 := by
  intro h0
  have hodd := Fsp_odd hxy
  rw [h0] at hodd
  rcases hodd with ⟨k, hk⟩
  omega

private lemma Fns_odd_or_eight_mul_odd {x y : ℤ} (hxy : Int.gcd x y = 1) :
    (Odd x ∧ Odd y → ∃ k : ℤ, Odd k ∧ Fns x y = 8 * k) ∧
    (¬ (Odd x ∧ Odd y) → Odd (Fns x y)) := by
  have hnot : ¬ (2 ∣ x ∧ 2 ∣ y) := by
    rintro ⟨hx, hy⟩
    have hd : 2 ∣ Int.gcd x y := Int.dvd_gcd hx hy
    rw [hxy] at hd
    norm_num at hd
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    set u : ℤ := a - 5 * b - 2
    set v : ℤ := -(2 * b + 1)
    have hF : Fns x y = 8 * Fsp u v := by
      rw [Fns_eq_Fsp]
      have hx : x - 5 * y = 2 * u := by dsimp [u]; linarith
      have hy : -2 * y = 2 * v := by dsimp [v]; linarith
      rw [hx, hy]
      unfold Fsp
      ring
    have hodd_Fsp : Odd (Fsp u v) := by
      rcases Int.even_or_odd u with ⟨c, hc⟩ | ⟨c, hc⟩
      · refine ⟨4 * c ^ 3 - 8 * c ^ 2 * v + 3 * c * v ^ 2 +
            (-4 * b ^ 3 - 6 * b ^ 2 - 3 * b - 1), ?_⟩
        unfold Fsp
        rw [hc]
        dsimp [v]
        ring
      · refine ⟨4 * c ^ 3 + 6 * c ^ 2 + 3 * c - 2 * (2 * c + 1) ^ 2 * v +
            3 * (2 * c + 1) * (2 * b ^ 2 + 2 * b) + 3 * c + 2 +
            (-4 * b ^ 3 - 6 * b ^ 2 - 3 * b - 1), ?_⟩
        unfold Fsp
        rw [hc]
        dsimp [v]
        ring
    exact ⟨Fsp u v, hodd_Fsp, hF⟩
  · intro hnotboth
    rcases Int.even_or_odd x with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      rcases Int.even_or_odd y with ⟨b, hb⟩ | ⟨b, hb⟩
    · exfalso
      exact hnot ⟨⟨a, by linarith⟩, ⟨b, by linarith⟩⟩
    · refine ⟨4 * a ^ 3 - 14 * a ^ 2 * (2 * b + 1) + 7 * a * (2 * b + 1) ^ 2 +
          28 * b ^ 3 + 42 * b ^ 2 + 21 * b + 3, ?_⟩
      unfold Fns
      rw [ha, hb]
      ring
    · refine ⟨4 * a ^ 3 + 6 * a ^ 2 + 3 * a - 7 * (2 * a + 1) ^ 2 * b +
          14 * (2 * a + 1) * b ^ 2 + 28 * b ^ 3, ?_⟩
      unfold Fns
      rw [ha, hb]
      ring
    · exfalso
      exact hnotboth ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

private lemma Fns_ne_zero {x y : ℤ} (hxy : Int.gcd x y = 1) : Fns x y ≠ 0 := by
  intro h0
  by_cases hboth : Odd x ∧ Odd y
  · rcases (Fns_odd_or_eight_mul_odd hxy).1 hboth with ⟨k, ⟨m, hm⟩, hk⟩
    omega
  · rcases (Fns_odd_or_eight_mul_odd hxy).2 hboth with ⟨m, hm⟩
    omega

private lemma padicValInt_two_of_odd {z : ℤ} (hz : Odd z) : padicValInt 2 z = 0 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [padicValInt, padicValNat.eq_zero_of_not_dvd]
  intro hdvd
  have h2 : (2 : ℤ) ∣ z := Int.ofNat_dvd_left.mpr hdvd
  rcases h2 with ⟨a, ha⟩
  rcases hz with ⟨b, hb⟩
  omega

private lemma padicValInt_two_Fns {x y : ℤ} (hxy : Int.gcd x y = 1) :
    (padicValInt 2 (Fns x y) = 0 ∨ padicValInt 2 (Fns x y) = 3) ∧
    (padicValInt 2 (Fns x y) = 3 ↔ Odd x ∧ Odd y) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  by_cases hboth : Odd x ∧ Odd y
  · rcases (Fns_odd_or_eight_mul_odd hxy).1 hboth with ⟨k, hk_odd, hF⟩
    have hk0 : k ≠ 0 := by rintro rfl; rcases hk_odd with ⟨m, hm⟩; omega
    have hval : padicValInt 2 (Fns x y) = 3 := by
      rw [hF, padicValInt, Int.natAbs_mul, show (8 : ℤ).natAbs = 2 ^ 3 by decide,
        padicValNat.mul (by decide) (Int.natAbs_ne_zero.mpr hk0), padicValNat.prime_pow]
      have hk2 : padicValNat 2 k.natAbs = 0 := padicValInt_two_of_odd hk_odd
      omega
    exact ⟨Or.inr hval, ⟨fun _ => hboth, fun _ => hval⟩⟩
  · have hodd := (Fns_odd_or_eight_mul_odd hxy).2 hboth
    have hval : padicValInt 2 (Fns x y) = 0 := padicValInt_two_of_odd hodd
    exact ⟨Or.inl hval, ⟨fun h3 => by omega, fun hb => absurd hb hboth⟩⟩

private lemma prime_seven_int : Prime (7 : ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by decide)

private lemma seven_dvd_Fns_iff {x y : ℤ} (hxy : Int.gcd x y = 1) :
    ((7 : ℤ) ∣ Fns x y ↔ (7 : ℤ) ∣ x) ∧ padicValInt 7 (Fns x y) ≤ 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hmod : Fns x y = x ^ 3 + 7 * (-x ^ 2 * y + x * y ^ 2 + y ^ 3) := by unfold Fns; ring
  have hiff : (7 : ℤ) ∣ Fns x y ↔ (7 : ℤ) ∣ x := by
    constructor
    · intro h7
      have hx3 : (7 : ℤ) ∣ x ^ 3 := by
        have hsub : x ^ 3 = Fns x y - 7 * (-x ^ 2 * y + x * y ^ 2 + y ^ 3) := by linarith
        rw [hsub]
        exact dvd_sub h7 (dvd_mul_right 7 _)
      exact prime_seven_int.dvd_of_dvd_pow hx3
    · intro hx
      rw [hmod]
      exact dvd_add (dvd_pow hx (by decide)) (dvd_mul_right 7 _)
  refine ⟨hiff, ?_⟩
  by_contra hgt
  push Not at hgt
  have h49 : (49 : ℤ) ∣ Fns x y := by
    have hpow : ((7 : ℕ) ^ 2 : ℕ) ∣ (Fns x y).natAbs := by
      rw [padicValInt] at hgt
      exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr (Fns_ne_zero hxy))).mpr hgt
    exact Int.ofNat_dvd_left.mpr hpow
  have h7F : (7 : ℤ) ∣ Fns x y := dvd_trans (by decide : (7 : ℤ) ∣ 49) h49
  have h7x : (7 : ℤ) ∣ x := hiff.mp h7F
  rcases h7x with ⟨k, rfl⟩
  have h7y3 : (7 : ℤ) ∣ y ^ 3 := by
    rcases h49 with ⟨m, hm⟩
    have : 7 * y ^ 3 = 49 * (m - 7 * k ^ 3 + 7 * k ^ 2 * y - k * y ^ 2) := by
      unfold Fns at hm
      linarith
    refine ⟨m - 7 * k ^ 3 + 7 * k ^ 2 * y - k * y ^ 2, ?_⟩
    linarith
  have h7y : (7 : ℤ) ∣ y := prime_seven_int.dvd_of_dvd_pow h7y3
  have hd : 7 ∣ Int.gcd (7 * k) y := Int.dvd_gcd (dvd_mul_right 7 k) h7y
  rw [hxy] at hd
  norm_num at hd

private lemma seven_dvd_Fsp_iff {x y : ℤ} (hxy : Int.gcd x y = 1) :
    ((7 : ℤ) ∣ Fsp x y ↔ (7 : ℤ) ∣ x + y) ∧ padicValInt 7 (Fsp x y) ≤ 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hmod : Fsp x y = (x + y) ^ 3 - 7 * x ^ 2 * y := by unfold Fsp; ring
  have hiff : (7 : ℤ) ∣ Fsp x y ↔ (7 : ℤ) ∣ x + y := by
    constructor
    · intro h7
      have h3 : (7 : ℤ) ∣ (x + y) ^ 3 := by
        have hsum : (x + y) ^ 3 = Fsp x y + 7 * (x ^ 2 * y) := by linarith
        rw [hsum]
        exact dvd_add h7 (dvd_mul_right 7 _)
      exact prime_seven_int.dvd_of_dvd_pow h3
    · intro hxy7
      rw [hmod]
      exact dvd_sub (dvd_pow hxy7 (by decide)) (by rw [mul_assoc]; exact dvd_mul_right 7 _)
  refine ⟨hiff, ?_⟩
  by_contra hgt
  push Not at hgt
  have h49 : (49 : ℤ) ∣ Fsp x y := by
    have hpow : ((7 : ℕ) ^ 2 : ℕ) ∣ (Fsp x y).natAbs := by
      rw [padicValInt] at hgt
      exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr (Fsp_ne_zero hxy))).mpr hgt
    exact Int.ofNat_dvd_left.mpr hpow
  have h7F : (7 : ℤ) ∣ Fsp x y := dvd_trans (by decide : (7 : ℤ) ∣ 49) h49
  have h7s : (7 : ℤ) ∣ x + y := hiff.mp h7F
  rcases h7s with ⟨k, hk⟩
  have h7x2y : (7 : ℤ) ∣ x ^ 2 * y := by
    rcases h49 with ⟨m, hm⟩
    have : 7 * (x ^ 2 * y) = 49 * (7 * k ^ 3 - m) := by
      rw [hmod, hk] at hm
      linarith
    refine ⟨7 * k ^ 3 - m, ?_⟩
    linarith
  have h7xy : (7 : ℤ) ∣ x ∨ (7 : ℤ) ∣ y := by
    rcases prime_seven_int.dvd_or_dvd h7x2y with hx2 | hy
    · exact Or.inl (prime_seven_int.dvd_of_dvd_pow hx2)
    · exact Or.inr hy
  have hboth : (7 : ℤ) ∣ x ∧ (7 : ℤ) ∣ y := by
    rcases h7xy with hx | hy
    · refine ⟨hx, ?_⟩
      have : y = 7 * k - x := by linarith
      rw [this]
      exact dvd_sub (dvd_mul_right 7 k) hx
    · refine ⟨?_, hy⟩
      have : x = 7 * k - y := by linarith
      rw [this]
      exact dvd_sub (dvd_mul_right 7 k) hy
  have hd : 7 ∣ Int.gcd x y := Int.dvd_gcd hboth.1 hboth.2
  rw [hxy] at hd
  norm_num at hd

private lemma gcd_y_Fns {x y : ℤ} (hxy : Int.gcd x y = 1) : Int.gcd y (Fns x y) = 1 := by
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  have hpy : (p : ℤ) ∣ y := dvd_trans (Int.ofNat_dvd.mpr hdvd) (Int.gcd_dvd_left y (Fns x y))
  have hpF : (p : ℤ) ∣ Fns x y :=
    dvd_trans (Int.ofNat_dvd.mpr hdvd) (Int.gcd_dvd_right y (Fns x y))
  have hpx3 : (p : ℤ) ∣ x ^ 3 := by
    have : x ^ 3 = Fns x y - y * (-7 * x ^ 2 + 7 * x * y + 7 * y ^ 2) := by unfold Fns; ring
    rw [this]
    exact dvd_sub hpF (dvd_mul_of_dvd_left hpy _)
  have hpx : (p : ℤ) ∣ x := hpZ.dvd_of_dvd_pow hpx3
  have hd : p ∣ Int.gcd x y := Int.dvd_gcd hpx hpy
  rw [hxy] at hd
  exact hp.not_dvd_one hd

private lemma gcd_y_Fsp {x y : ℤ} (hxy : Int.gcd x y = 1) : Int.gcd y (Fsp x y) = 1 := by
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  have hpy : (p : ℤ) ∣ y := dvd_trans (Int.ofNat_dvd.mpr hdvd) (Int.gcd_dvd_left y (Fsp x y))
  have hpF : (p : ℤ) ∣ Fsp x y :=
    dvd_trans (Int.ofNat_dvd.mpr hdvd) (Int.gcd_dvd_right y (Fsp x y))
  have hpx3 : (p : ℤ) ∣ x ^ 3 := by
    have : x ^ 3 = Fsp x y - y * (-4 * x ^ 2 + 3 * x * y + y ^ 2) := by unfold Fsp; ring
    rw [this]
    exact dvd_sub hpF (dvd_mul_of_dvd_left hpy _)
  have hpx : (p : ℤ) ∣ x := hpZ.dvd_of_dvd_pow hpx3
  have hd : p ∣ Int.gcd x y := Int.dvd_gcd hpx hpy
  rw [hxy] at hd
  exact hp.not_dvd_one hd

private lemma gcd_Fns_Hns_dvd {x y : ℤ} (hxy : Int.gcd x y = 1) :
    Int.gcd (Fns x y) (Hns x y) ∣ 2 ^ 21 * 7 ^ 7 := by
  set d : ℕ := Int.gcd (Fns x y) (Hns x y)
  have hd0 : d ≠ 0 := by
    intro h0
    have hF0 : Fns x y = 0 := by
      have := Int.gcd_eq_zero_iff.mp h0
      exact this.1
    exact Fns_ne_zero hxy hF0
  have hM0 : (2 ^ 21 * 7 ^ 7 : ℕ) ≠ 0 := by decide
  rw [← Nat.factorization_le_iff_dvd hd0 hM0]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · subst hp2
      have hdF : d ∣ (Fns x y).natAbs := Int.ofNat_dvd_left.mp (Int.gcd_dvd_left _ _)
      have hle1 : d.factorization 2 ≤ (Fns x y).natAbs.factorization 2 :=
        (Nat.factorization_le_iff_dvd hd0 (Int.natAbs_ne_zero.mpr (Fns_ne_zero hxy))).mpr hdF 2
      have hle2 : (Fns x y).natAbs.factorization 2 ≤ 3 := by
        rw [Nat.factorization_def _ (by decide)]
        rcases (padicValInt_two_Fns hxy).1 with h0 | h3 <;> rw [padicValInt] at * <;> omega
      have hM2 : (2 ^ 21 * 7 ^ 7 : ℕ).factorization 2 = 21 := by
        rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
        simp
      omega
    · by_cases hp7 : p = 7
      · subst hp7
        have hdF : d ∣ (Fns x y).natAbs := Int.ofNat_dvd_left.mp (Int.gcd_dvd_left _ _)
        have hle1 : d.factorization 7 ≤ (Fns x y).natAbs.factorization 7 :=
          (Nat.factorization_le_iff_dvd hd0 (Int.natAbs_ne_zero.mpr (Fns_ne_zero hxy))).mpr hdF 7
        have hle2 : (Fns x y).natAbs.factorization 7 ≤ 1 := by
          rw [Nat.factorization_def _ (by decide)]
          exact (seven_dvd_Fns_iff hxy).2
        have hM7 : (2 ^ 21 * 7 ^ 7 : ℕ).factorization 7 = 7 := by
          rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
          simp
        omega
      · suffices hnd : ¬ p ∣ d by
          rw [Nat.factorization_eq_zero_of_not_dvd hnd]
          exact Nat.zero_le _
        intro hpd
        have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
        have hpF : (p : ℤ) ∣ Fns x y :=
          dvd_trans (Int.ofNat_dvd.mpr hpd) (Int.gcd_dvd_left _ _)
        have hpH : (p : ℤ) ∣ Hns x y :=
          dvd_trans (Int.ofNat_dvd.mpr hpd) (Int.gcd_dvd_right _ _)
        have hpy_not : ¬ (p : ℤ) ∣ y := by
          intro hpy
          have h1 : p ∣ Int.gcd y (Fns x y) := Int.dvd_gcd hpy hpF
          rw [gcd_y_Fns hxy] at h1
          exact hp.not_dvd_one h1
        have hnot2 : ¬ (p : ℤ) ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (Int.ofNat_dvd.mp h))
        have hnot7 : ¬ (p : ℤ) ∣ 7 := fun h => hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (Int.ofNat_dvd.mp h))
        have hnot4 : ¬ (p : ℤ) ∣ 4 := by
          intro h4
          have : (p : ℤ) ∣ 2 ^ 2 := by simpa using h4
          exact hnot2 (hpZ.dvd_of_dvd_pow this)
        have hnot56 : ¬ (p : ℤ) ∣ 56 := by
          intro h56
          have : (p : ℤ) ∣ 2 ^ 3 * 7 := by simpa using h56
          rcases hpZ.dvd_or_dvd this with h8 | h7
          · exact hnot2 (hpZ.dvd_of_dvd_pow h8)
          · exact hnot7 h7
        have hnot112 : ¬ (p : ℤ) ∣ 112 := by
          intro h112
          have : (p : ℤ) ∣ 2 ^ 4 * 7 := by simpa using h112
          rcases hpZ.dvd_or_dvd this with h16 | h7
          · exact hnot2 (hpZ.dvd_of_dvd_pow h16)
          · exact hnot7 h7
        unfold Hns at hpH
        rcases hpZ.dvd_or_dvd hpH with h123 | hq3
        · rcases hpZ.dvd_or_dvd h123 with h12 | hq2
          · rcases hpZ.dvd_or_dvd h12 with h4x | hq1
            · rcases hpZ.dvd_or_dvd h4x with h4 | hx
              · exact hnot4 h4
              · have hid : 1 * Fns x y + (-x ^ 2 + 7 * x * y - 7 * y ^ 2) * x = 7 * y ^ 3 := by
                  unfold Fns; ring
                have h7y3 : (p : ℤ) ∣ 7 * y ^ 3 := by
                  rw [← hid]; exact dvd_add (dvd_mul_of_dvd_right hpF _) (dvd_mul_of_dvd_right hx _)
                rcases hpZ.dvd_or_dvd h7y3 with h7 | hy3
                · exact hnot7 h7
                · exact hpy_not (hpZ.dvd_of_dvd_pow hy3)
            · have hid : 1 * Fns x y + (-x + 7 * y) * (x ^ 2 + 7 * y ^ 2) = 56 * y ^ 3 := by
                unfold Fns; ring
              have h56y3 : (p : ℤ) ∣ 56 * y ^ 3 := by
                rw [← hid]; exact dvd_add (dvd_mul_of_dvd_right hpF _) (dvd_mul_of_dvd_right hq1 _)
              rcases hpZ.dvd_or_dvd h56y3 with h56 | hy3
              · exact hnot56 h56
              · exact hpy_not (hpZ.dvd_of_dvd_pow hy3)
          · have hid : (x - 6 * y) * Fns x y + (-x ^ 2 + 6 * x * y + 7 * y ^ 2) *
                (x ^ 2 - 7 * x * y + 14 * y ^ 2) = 56 * y ^ 4 := by
              unfold Fns; ring
            have h56y4 : (p : ℤ) ∣ 56 * y ^ 4 := by
              rw [← hid]; exact dvd_add (dvd_mul_of_dvd_right hpF _) (dvd_mul_of_dvd_right hq2 _)
            rcases hpZ.dvd_or_dvd h56y4 with h56 | hy4
            · exact hnot56 h56
            · exact hpy_not (hpZ.dvd_of_dvd_pow hy4)
        · have hid : (-15 * x + 37 * y) * Fns x y + (3 * x ^ 2 - 20 * x * y + 21 * y ^ 2) *
              (5 * x ^ 2 - 14 * x * y - 7 * y ^ 2) = 112 * y ^ 4 := by
            unfold Fns; ring
          have h112y4 : (p : ℤ) ∣ 112 * y ^ 4 := by
            rw [← hid]; exact dvd_add (dvd_mul_of_dvd_right hpF _) (dvd_mul_of_dvd_right hq3 _)
          rcases hpZ.dvd_or_dvd h112y4 with h112 | hy4
          · exact hnot112 h112
          · exact hpy_not (hpZ.dvd_of_dvd_pow hy4)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

private lemma gcd_xHsp_yFsp_dvd {x y : ℤ} (hxy : Int.gcd x y = 1) :
    Int.gcd (x * Hsp x y) (y * Fsp x y) ∣ 7 ^ 7 := by
  by_cases hy0 : y = 0
  · subst hy0
    have hx1 : x.natAbs = 1 := by simpa using hxy
    have hHsp_eq : Hsp x 0 = x ^ 9 := by unfold Hsp; ring
    have hgcd : Int.gcd (x * Hsp x 0) (0 * Fsp x 0) = (x * x ^ 9).natAbs := by
      rw [hHsp_eq, zero_mul, Int.gcd_zero_right]
    rw [hgcd, Int.natAbs_mul, Int.natAbs_pow, hx1]
    norm_num
  · set d : ℕ := Int.gcd (x * Hsp x y) (y * Fsp x y)
    have hd0 : d ≠ 0 := by
      intro h0
      have := (Int.gcd_eq_zero_iff.mp h0).2
      exact mul_ne_zero hy0 (Fsp_ne_zero hxy) this
    have hM0 : (7 ^ 7 : ℕ) ≠ 0 := by decide
    have hcop_y : ∀ p : ℕ, p.Prime → p ∣ d → ¬ (p : ℤ) ∣ y := by
      intro p hp hpd hpy
      have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
      have hpH : (p : ℤ) ∣ x * Hsp x y :=
        dvd_trans (Int.ofNat_dvd.mpr hpd) (Int.gcd_dvd_left _ _)
      have hpx10 : (p : ℤ) ∣ x ^ 10 := by
        have hpoly : ∃ Q : ℤ, x * Hsp x y = x ^ 10 + y * Q := by
          refine ⟨x * (-14 * x ^ 8 + 77 * x ^ 7 * y - 210 * x ^ 6 * y ^ 2 +
              280 * x ^ 5 * y ^ 3 - 126 * x ^ 4 * y ^ 4 - 91 * x ^ 3 * y ^ 5 +
              246 * x ^ 2 * y ^ 6 - 315 * x * y ^ 7 + 56 * y ^ 8), ?_⟩
          unfold Hsp; ring
        rcases hpoly with ⟨Q, hQ⟩
        have : x ^ 10 = x * Hsp x y - y * Q := by linarith
        rw [this]
        exact dvd_sub hpH (dvd_mul_of_dvd_left hpy _)
      have hpx : (p : ℤ) ∣ x := hpZ.dvd_of_dvd_pow hpx10
      have hd1 : p ∣ Int.gcd x y := Int.dvd_gcd hpx hpy
      rw [hxy] at hd1
      exact hp.not_dvd_one hd1
    rw [← Nat.factorization_le_iff_dvd hd0 hM0]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      by_cases hp7 : p = 7
      · subst hp7
        have h7_le : d.factorization 7 ≤ 1 := by
          by_cases h7d : 7 ∣ d
          · have h7y_not : ¬ (7 : ℤ) ∣ y := hcop_y 7 (by decide) h7d
            have hcop7y : Nat.Coprime (7 ^ d.factorization 7) y.natAbs := by
              apply Nat.Coprime.pow_left
              exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (fun h => h7y_not (Int.ofNat_dvd_left.mpr h))
            have hd_pow : 7 ^ d.factorization 7 ∣ (y * Fsp x y).natAbs :=
              dvd_trans (Nat.ordProj_dvd d 7) (Int.ofNat_dvd_left.mp (Int.gcd_dvd_right _ _))
            rw [Int.natAbs_mul] at hd_pow
            have h7F : 7 ^ d.factorization 7 ∣ (Fsp x y).natAbs :=
              hcop7y.dvd_of_dvd_mul_left hd_pow
            have hle : d.factorization 7 ≤ padicValNat 7 (Fsp x y).natAbs :=
              (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr (Fsp_ne_zero hxy))).mp h7F
            exact hle.trans (seven_dvd_Fsp_iff hxy).2
          · rw [Nat.factorization_eq_zero_of_not_dvd h7d]
            omega
        have hM7 : (7 ^ 7 : ℕ).factorization 7 = 7 := by
          rw [Nat.Prime.factorization_pow (by decide)]; simp
        omega
      · suffices hnd : ¬ p ∣ d by
          rw [Nat.factorization_eq_zero_of_not_dvd hnd]
          exact Nat.zero_le _
        intro hpd
        have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
        have hpy_not : ¬ (p : ℤ) ∣ y := hcop_y p hp hpd
        have hp_yF : (p : ℤ) ∣ y * Fsp x y :=
          dvd_trans (Int.ofNat_dvd.mpr hpd) (Int.gcd_dvd_right _ _)
        have hpF : (p : ℤ) ∣ Fsp x y := (hpZ.dvd_or_dvd hp_yF).resolve_left hpy_not
        have hp_xH : (p : ℤ) ∣ x * Hsp x y :=
          dvd_trans (Int.ofNat_dvd.mpr hpd) (Int.gcd_dvd_left _ _)
        have hnot7 : ¬ (p : ℤ) ∣ 7 := fun h => hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (Int.ofNat_dvd.mp h))
        rcases hpZ.dvd_or_dvd hp_xH with hx | hpH
        · have hid : 1 * Fsp x y + (-x ^ 2 + 4 * x * y - 3 * y ^ 2) * x = y ^ 3 := by
            unfold Fsp; ring
          have hy3 : (p : ℤ) ∣ y ^ 3 := by
            rw [← hid]; exact dvd_add (dvd_mul_of_dvd_right hpF _) (dvd_mul_of_dvd_right hx _)
          exact hpy_not (hpZ.dvd_of_dvd_pow hy3)
        · unfold Hsp at hpH
          rcases hpZ.dvd_or_dvd hpH with h123 | hf4
          · rcases hpZ.dvd_or_dvd h123 with h12 | hf3
            · rcases hpZ.dvd_or_dvd h12 with hf1 | hf2
              · have hid : (-1) * Fsp x y + (x ^ 2 - 5 * x * y + 8 * y ^ 2) * (x + y) = 7 * y ^ 3 := by
                  unfold Fsp; ring
                have h7y3 : (p : ℤ) ∣ 7 * y ^ 3 := by
                  rw [← hid]; exact dvd_add (dvd_mul_of_dvd_right hpF _) (dvd_mul_of_dvd_right hf1 _)
                rcases hpZ.dvd_or_dvd h7y3 with h7 | hy3
                · exact hnot7 h7
                · exact hpy_not (hpZ.dvd_of_dvd_pow hy3)
              · have hid : (-x + 5 * y) * Fsp x y + (x ^ 2 - 4 * x * y + 2 * y ^ 2) *
                    (x ^ 2 - 5 * x * y + y ^ 2) = 7 * y ^ 4 := by
                  unfold Fsp; ring
                have h7y4 : (p : ℤ) ∣ 7 * y ^ 4 := by
                  rw [← hid]; exact dvd_add (dvd_mul_of_dvd_right hpF _) (dvd_mul_of_dvd_right hf2 _)
                rcases hpZ.dvd_or_dvd h7y4 with h7 | hy4
                · exact hnot7 h7
                · exact hpy_not (hpZ.dvd_of_dvd_pow hy4)
            · have hid : (-1) * Fsp x y + (x + y) * (x ^ 2 - 5 * x * y + 8 * y ^ 2) = 7 * y ^ 3 := by
                unfold Fsp; ring
              have h7y3 : (p : ℤ) ∣ 7 * y ^ 3 := by
                rw [← hid]; exact dvd_add (dvd_mul_of_dvd_right hpF _) (dvd_mul_of_dvd_right hf3 _)
              rcases hpZ.dvd_or_dvd h7y3 with h7 | hy3
              · exact hnot7 h7
              · exact hpy_not (hpZ.dvd_of_dvd_pow hy3)
          · have hid : (-x ^ 2) * Fsp x y + (x + y) *
                (x ^ 4 - 5 * x ^ 3 * y + 8 * x ^ 2 * y ^ 2 - 7 * x * y ^ 3 + 7 * y ^ 4) = 7 * y ^ 5 := by
              unfold Fsp; ring
            have h7y5 : (p : ℤ) ∣ 7 * y ^ 5 := by
              rw [← hid]; exact dvd_add (dvd_mul_of_dvd_right hpF _) (dvd_mul_of_dvd_right hf4 _)
            rcases hpZ.dvd_or_dvd h7y5 with h7 | hy5
            · exact hnot7 h7
            · exact hpy_not (hpZ.dvd_of_dvd_pow hy5)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

private lemma solution_aux : type_of% @OMA.S_arxiv_2610_06521.main := by
  refine ⟨?_, Fns_eq_Fsp⟩
  intro x y hxy
  refine ⟨⟨gcd_Fns_Hns_dvd hxy, gcd_xHsp_yFsp_dvd hxy, gcd_y_Fns hxy, gcd_y_Fsp hxy⟩,
    ⟨(seven_dvd_Fns_iff hxy).2, (seven_dvd_Fsp_iff hxy).2,
      (seven_dvd_Fns_iff hxy).1, (seven_dvd_Fsp_iff hxy).1⟩,
    ⟨(padicValInt_two_Fns hxy).1, (padicValInt_two_Fns hxy).2, Fsp_odd hxy⟩⟩

end OMA.S_arxiv_2610_06521

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_06521.main :=
  OMA.S_arxiv_2610_06521.solution_aux
