-- Credit: @Qwer2077
import OMAReductions.R_oeis_a085758_R1_H2_R1

private lemma totient_mul_prime_of_dvd {p z : ℕ} (hp : p.Prime) (hd : p ∣ z) :
    Nat.totient (p * z) = p * Nat.totient z :=
  Nat.totient_mul_of_prime_of_dvd hp hd

private lemma totient_mul_42 {z : ℕ} (h42 : 42 ∣ z) :
    Nat.totient (42 * z) = 42 * Nat.totient z := by
  have h7 : 7 ∣ z := (show 7 ∣ 42 by decide).trans h42
  have h3 : 3 ∣ 7 * z := dvd_mul_of_dvd_right ((show 3 ∣ 42 by decide).trans h42) 7
  have h2 : 2 ∣ 3 * (7 * z) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((show 2 ∣ 42 by decide).trans h42) 7) 3
  have e42 : 42 * z = 2 * (3 * (7 * z)) := by ring
  rw [e42, totient_mul_prime_of_dvd (by decide) h2, totient_mul_prime_of_dvd (by decide) h3,
    totient_mul_prime_of_dvd (by decide) h7]
  ring

theorem OMA.solution : OMA.R_oeis_a085758_R1_H2_R1.H1 := by
  intro m x hx hφ h1764 h43sq
  have hp43 : Nat.Prime 43 := by decide
  have hφ43 : Nat.totient 43 = 42 := by
    rw [Nat.totient_prime hp43]
  by_cases h43 : 43 ∣ x
  · rcases h43 with ⟨t, rfl⟩
    have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx
    have h43nt : ¬ 43 ∣ t := fun hdt => h43sq (by
      rcases hdt with ⟨u, rfl⟩
      exact ⟨u, by ring⟩)
    have hcop : Nat.Coprime 43 t := hp43.coprime_iff_not_dvd.mpr h43nt
    have h42t : 42 ∣ t := by
      have h42x : 42 ∣ 43 * t := (show 42 ∣ 1764 by decide).trans h1764
      exact (show Nat.Coprime 42 43 by decide).dvd_of_dvd_mul_left h42x
    refine ⟨42 * t, by omega, ?_, by omega⟩
    rw [totient_mul_42 h42t, ← hφ43, ← Nat.totient_mul hcop, hφ]
  · rcases h1764 with ⟨u, rfl⟩
    have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx
    have h1764_eq : 1764 * u = 42 * (42 * u) := by ring
    have h43nu : ¬ 43 ∣ 42 * u := fun hdu => h43 (by
      rcases hdu with ⟨v, hv⟩
      exact ⟨42 * v, by linarith⟩)
    have hcop : Nat.Coprime 43 (42 * u) := hp43.coprime_iff_not_dvd.mpr h43nu
    refine ⟨43 * (42 * u), by omega, ?_, by omega⟩
    rw [Nat.totient_mul hcop, hφ43, ← totient_mul_42 (dvd_mul_right 42 u), ← h1764_eq, hφ]
