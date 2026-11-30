import OMAReductions.R_oeis_a375345_R2

namespace A9A375345

open OMA.S_oeis_a375345

theorem gcd_one (n m : ℕ) (hm : m + 1 ≤ n) (hc : Nat.Coprime (2 * m + 1) (2 * n - 1)) :
    Nat.gcd (n + m) (n - (m + 1)) = 1 := by
  have h1 : Nat.gcd (n + m) (n - (m + 1)) ∣ 2 * n - 1 := by
    have := Nat.dvd_add (Nat.gcd_dvd_left (n + m) (n - (m + 1)))
      (Nat.gcd_dvd_right (n + m) (n - (m + 1)))
    rwa [show n + m + (n - (m + 1)) = 2 * n - 1 by omega] at this
  have h2 : Nat.gcd (n + m) (n - (m + 1)) ∣ 2 * m + 1 := by
    have := Nat.dvd_sub (Dvd.dvd.mul_left (Nat.gcd_dvd_left (n + m) (n - (m + 1))) 2) h1
    rwa [show 2 * (n + m) - (2 * n - 1) = 2 * m + 1 by omega] at this
  have := Nat.dvd_gcd h2 h1
  rw [Nat.Coprime.gcd_eq_one hc] at this
  exact Nat.dvd_one.mp this

theorem b_eq (n : ℕ) (hn : 2 ≤ n) : ∀ m : ℕ, m ≤ n - 1 →
    (∀ i < m, Nat.Coprime (2 * i + 1) (2 * n - 1)) → b n m = n + m := by
  intro m
  induction m with
  | zero =>
    intro _ _
    simp [b]
  | succ m ih =>
    intro hm hc
    have hb := ih (by omega) (fun i hi => hc i (by omega))
    show b n m + Nat.gcd (b n m) (n - (m + 1)) = n + (m + 1)
    rw [hb, gcd_one n m (by omega) (hc m (by omega))]
    omega

theorem cop (t i : ℕ) (hi : 2 * i + 1 < t.minFac) : Nat.Coprime (2 * i + 1) t := by
  by_contra h
  obtain ⟨q, hq, hq1, hq2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have h3 := Nat.minFac_le_of_dvd hq.two_le hq2
  have h4 := Nat.le_of_dvd (by omega) hq1
  omega

end A9A375345

open OMA.S_oeis_a375345 in
theorem OMA.solution : OMA.R_oeis_a375345_R2.H1 := by
  intro n hn
  dsimp only
  constructor
  · intro ht
    have hmin : (2 * n - 1).minFac = 2 * n - 1 := ht.minFac_eq
    have hb := A9A375345.b_eq n hn (n - 1) le_rfl
      (fun i hi => A9A375345.cop _ _ (by rw [hmin]; omega))
    rw [hb]
    omega
  · intro ht
    obtain ⟨p, hp⟩ : ∃ p, p = (2 * n - 1).minFac := ⟨_, rfl⟩
    rw [← hp]
    have pp : p.Prime := by
      rw [hp]
      exact Nat.minFac_prime (by omega)
    have hpd : p ∣ 2 * n - 1 := by
      rw [hp]
      exact Nat.minFac_dvd _
    have hp2 : p ≠ 2 := by
      rintro rfl
      omega
    have hodd : p % 2 = 1 := by
      rcases pp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact h
    have hsq : p * p ≤ 2 * n - 1 := by
      have := Nat.minFac_sq_le_self (by omega) ht
      rw [← hp, sq] at this
      exact this
    have h3 : 3 ≤ p := by
      have := pp.two_le
      omega
    have h3p : 3 * p ≤ p * p := Nat.mul_le_mul_right p h3
    refine ⟨by omega, ?_⟩
    have hbj : b n ((p - 1) / 2) = n + (p - 1) / 2 :=
      A9A375345.b_eq n hn _ (by omega) (fun i hi => A9A375345.cop _ _ (by rw [← hp]; omega))
    show b n ((p - 1) / 2) + Nat.gcd (b n ((p - 1) / 2)) (n - ((p - 1) / 2 + 1))
      = n + (p - 1) / 2 + p
    rw [hbj]
    obtain ⟨c, hc⟩ := hpd
    have hpnj : p ∣ n + (p - 1) / 2 := by
      have h2 : p ∣ 2 * (n + (p - 1) / 2) := Dvd.intro (c + 1) (by rw [mul_add, mul_one]; omega)
      rcases (Nat.Prime.dvd_mul pp).mp h2 with h | h
      · have := Nat.le_of_dvd (by norm_num) h
        omega
      · exact h
    have hpr : p ∣ n - ((p - 1) / 2 + 1) := by
      have := Nat.dvd_sub (Dvd.intro c hc.symm) hpnj
      rwa [show 2 * n - 1 - (n + (p - 1) / 2) = n - ((p - 1) / 2 + 1) by omega] at this
    have hg : Nat.gcd (n + (p - 1) / 2) (n - ((p - 1) / 2 + 1)) = p := by
      apply Nat.dvd_antisymm
      · have g1 : Nat.gcd (n + (p - 1) / 2) (n - ((p - 1) / 2 + 1)) ∣ 2 * n - 1 := by
          have := Nat.dvd_add (Nat.gcd_dvd_left (n + (p - 1) / 2) (n - ((p - 1) / 2 + 1)))
            (Nat.gcd_dvd_right (n + (p - 1) / 2) (n - ((p - 1) / 2 + 1)))
          rwa [show n + (p - 1) / 2 + (n - ((p - 1) / 2 + 1)) = 2 * n - 1 by omega] at this
        have := Nat.dvd_sub
          (Dvd.dvd.mul_left (Nat.gcd_dvd_left (n + (p - 1) / 2) (n - ((p - 1) / 2 + 1))) 2) g1
        rwa [show 2 * (n + (p - 1) / 2) - (2 * n - 1) = p by omega] at this
      · exact Nat.dvd_gcd hpnj hpr
    rw [hg]
