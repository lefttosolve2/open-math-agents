import OMAStatements.S_oeis_a327263

open OMA.S_oeis_a327263

private theorem halfRepresented (m : ℕ) (hm : 1 < m) :
    (∃ a b, 1 < a ∧ 1 < b ∧ U 3 a b = 2*m) ↔
      (3 ∣ m ∨ ∃ d, 1 < d ∧ d ∣ m ∧ d % 3 = 1) := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    unfold U offset at h
    split at h <;> split at h
    · left
      refine ⟨(a/2)*(b/2), ?_⟩
      nlinarith
    · right
      rename_i hae hbo
      refine ⟨3*(b/2)+1, by omega, ⟨a/2, ?_⟩, by omega⟩
      have haa : a = 2*(a/2) := by omega
      rw [haa] at h
      simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
      nlinarith
    · right
      rename_i hao hbe
      refine ⟨3*(a/2)+1, by omega, ⟨b/2, ?_⟩, by omega⟩
      have hbb : b = 2*(b/2) := by omega
      rw [hbb] at h
      simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
      nlinarith
    · have hodd : (2*3*(a/2)*(b/2)) % 2 = 0 := by
        rw [show 2*3*(a/2)*(b/2) = 2*(3*(a/2)*(b/2)) by ring]
        simp
      omega
  · rintro (⟨q, rfl⟩ | ⟨d, hd, ⟨q, rfl⟩, hmod⟩)
    · refine ⟨2*q,2,by omega,by decide,?_⟩
      simp [U, offset]
      ring
    · have hq : 0 < q := by
        by_contra! h
        have : q = 0 := by omega
        simp [this] at hm
      have hdiv : d = 3*(d/3)+1 := by omega
      refine ⟨2*q,2*(d/3)+1,by omega,by omega,?_⟩
      have hcalc : (2*(d/3)+1)/2 = d/3 := by omega
      have hodd : (2*(d/3)+1)%2 ≠ 0 := by omega
      simp only [U, offset, Nat.mul_mod_right, if_true, hodd, if_false, hcalc,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      nlinarith

private theorem halfMissing (m : ℕ) (hm : 1 < m) :
    (¬ (3 ∣ m ∨ ∃ d, 1 < d ∧ d ∣ m ∧ d % 3 = 1)) ↔ m.Prime ∧ m % 3 = 2 := by
  constructor
  · intro h
    have h3 : m % 3 ≠ 0 := fun he => h (Or.inl (Nat.dvd_of_mod_eq_zero he))
    have h1 : m % 3 ≠ 1 := fun he => h (Or.inr ⟨m,hm,dvd_rfl,he⟩)
    have h2 : m % 3 = 2 := by omega
    refine ⟨?_, h2⟩
    by_contra hn
    let d := m.minFac
    have hp : d.Prime := Nat.minFac_prime (by omega)
    have hd : d ∣ m := Nat.minFac_dvd m
    have hdlt : d < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) (fun he => hn (he ▸ hp))
    obtain ⟨q, hmq⟩ := hd
    have hq : 1 < q := by
      by_contra! hl
      interval_cases q <;> simp_all
    have hqM : q ∣ m := ⟨d, by simpa [mul_comm] using hmq⟩
    have hd0 : d % 3 ≠ 0 := fun he => h (Or.inl ((Nat.dvd_of_mod_eq_zero he).trans ⟨q,hmq⟩))
    have hd1 : d % 3 ≠ 1 := fun he => h (Or.inr ⟨d,hp.one_lt,⟨q,hmq⟩,he⟩)
    have hd2 : d % 3 = 2 := by omega
    have hqr : q % 3 = 1 := by
      rw [hmq, Nat.mul_mod, hd2] at h2
      omega
    exact h (Or.inr ⟨q,hq,hqM,hqr⟩)
  · rintro ⟨hp,hp2⟩ (h3 | ⟨d,hd,hdm,hd1⟩)
    · have := Nat.mod_eq_zero_of_dvd h3
      omega
    · obtain hd' | hd' := (Nat.dvd_prime hp).mp hdm
      · omega
      · omega

theorem OMA.solution : type_of% @OMA.S_oeis_a327263.main := by
  intro x hx he
  let m := x / 2
  have hxm : x = 2*m := by dsimp [m]; omega
  have hm : 1 < m := by omega
  have hr : Row 3 x ↔ m.Prime ∧ m % 3 = 2 := by
    rw [hxm]
    unfold Row
    rw [halfRepresented m hm]
    simp [show 1 < 2*m by omega, halfMissing m hm]
  rw [hr]
  constructor
  · rintro ⟨hp,hmod⟩
    exact ⟨by omega, 2,m,Nat.prime_two,hp,hxm⟩
  · rintro ⟨hmod,p,q,hp,hq,hprod⟩
    have htwo : 2 ∣ p*q := Nat.dvd_of_mod_eq_zero (hprod ▸ he)
    rcases Nat.prime_two.dvd_mul.mp htwo with hh | hh
    · have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hh
      have : m = q := by rw [← hp2] at hprod; omega
      exact ⟨this ▸ hq, by omega⟩
    · have hq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hh
      have : m = p := by rw [← hq2, mul_comm p 2] at hprod; omega
      exact ⟨this ▸ hp, by omega⟩
