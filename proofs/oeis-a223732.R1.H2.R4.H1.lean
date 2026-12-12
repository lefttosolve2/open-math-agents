import OMAReductions.R_oeis_a223732_R1_H2_R4

namespace A223732PairedSquares

open OMA.S_oeis_a223732

private theorem primitive_of_dvd {a b t s z : ℕ}
    (hg : t.gcd (s.gcd z) = 1) (h5 : ¬ 5 ∣ z ∨ ¬ 5 ∣ a)
    (ht : ∀ d : ℕ, d ∣ a → d ∣ b → d ∣ 5*t)
    (hs : ∀ d : ℕ, d ∣ a → d ∣ b → d ∣ 5*s) :
    a.gcd (b.gcd z) = 1 := by
  by_contra h
  obtain ⟨d, hd, hgd⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨ha, hbz⟩ := Nat.dvd_gcd_iff.mp hgd
  obtain ⟨hb, hz⟩ := Nat.dvd_gcd_iff.mp hbz
  by_cases eq : d = 5
  · subst d
    exact h5.elim (fun h => h hz) (fun h => h ha)
  · have hn5 : ¬ d ∣ 5 := fun h =>
      eq (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h).resolve_left hd.ne_one)
    have hdt := (hd.dvd_mul.mp (ht d ha hb)).resolve_left hn5
    have hds := (hd.dvd_mul.mp (hs d ha hb)).resolve_left hn5
    have hD1 : d ∣ t.gcd (s.gcd z) := Nat.dvd_gcd hdt (Nat.dvd_gcd hds hz)
    rw [hg] at hD1
    exact hd.ne_one (Nat.dvd_one.mp hD1)

private theorem primitive_left {t s z : ℕ} (ht : 4*s ≤ t)
    (hg : t.gcd (s.gcd z) = 1) (h5 : ¬ 5∣z ∨ ¬ 5∣t-2*s) :
    (t-2*s).gcd ((2*t+s).gcd z) = 1 := by
  apply primitive_of_dvd hg h5
  · intro d ha hb
    have h := Nat.dvd_add ha (dvd_mul_of_dvd_right hb 2)
    rwa [show t-2*s + 2*(2*t+s) = 5*t by omega] at h
  · intro d ha hb
    have h := Nat.dvd_sub hb (dvd_mul_of_dvd_right ha 2)
    rwa [show 2*t+s - 2*(t-2*s) = 5*s by omega] at h

private theorem primitive_right {t s z : ℕ} (ht : 4*s ≤ t)
    (hg : t.gcd (s.gcd z) = 1) (h5 : ¬ 5∣z ∨ ¬ 5∣t+2*s) :
    (t+2*s).gcd ((2*t-s).gcd z) = 1 := by
  apply primitive_of_dvd hg h5
  · intro d ha hb
    have h := Nat.dvd_add ha (dvd_mul_of_dvd_right hb 2)
    rwa [show t+2*s + 2*(2*t-s) = 5*t by omega] at h
  · intro d ha hb
    have h := Nat.dvd_sub (dvd_mul_of_dvd_right ha 2) hb
    rwa [show 2*(t+2*s) - (2*t-s) = 5*s by omega] at h

private theorem no_unique (t s z : ℕ) (hs : 0 < s) (ht : 4*s ≤ t) (hz : 2*t+s ≤ z)
    (hg : t.gcd (s.gcd z) = 1)
    (h5 : ¬ 5 ∣ z ∨ (¬ 5 ∣ t-2*s) ∧ (¬ 5 ∣ t+2*s)) :
    ¬ IsTerm (5*(t^2+s^2)+z^2) := by
  let n := 5*(t^2+s^2)+z^2
  have hleft : (t-2*s, 2*t+s, z) ∈ reps n := by
    change (0 < t-2*s) ∧ (t-2*s ≤ 2*t+s) ∧ (2*t+s ≤ z) ∧
      ((t-2*s)^2 + (2*t+s)^2 + z^2 = n) ∧ ((t-2*s).gcd ((2*t+s).gcd z) = 1)
    refine ⟨by omega, by omega, hz, ?_, primitive_left ht hg (h5.imp id And.left)⟩
    dsimp [n]
    zify [show 2*s ≤ t by omega]
    ring
  have hright : (t+2*s, 2*t-s, z) ∈ reps n := by
    change (0 < t+2*s) ∧ (t+2*s ≤ 2*t-s) ∧ (2*t-s ≤ z) ∧
      ((t+2*s)^2 + (2*t-s)^2 + z^2 = n) ∧ ((t+2*s).gcd ((2*t-s).gcd z) = 1)
    refine ⟨by omega, by omega, by omega, ?_, primitive_right ht hg (h5.imp id And.right)⟩
    dsimp [n]
    zify [show s ≤ 2*t by omega]
    ring
  intro hu
  have hunique := Set.encard_le_one_iff_subsingleton.mp hu.2.le
  have h := congrArg Prod.fst (hunique hleft hright)
  change t-2*s = t+2*s at h
  omega

theorem solution : OMA.R_oeis_a223732_R1_H2_R4.H1 := no_unique

end A223732PairedSquares

theorem OMA.solution : OMA.R_oeis_a223732_R1_H2_R4.H1 :=
  A223732PairedSquares.solution
