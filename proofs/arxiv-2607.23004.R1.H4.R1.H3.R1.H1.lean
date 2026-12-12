import OMAReductions.R_arxiv_2607_23004_R1_H4_R1_H3_R1

/-!
# A minimum-width obstruction on one side of a root

Credit: @tyagishubham177
Based on the notion of a private pair in Section 5 of
https://arxiv.org/abs/2607.23004.
-/

private lemma odd_offset_coprime (k Y : ℕ) (hk : k % 2 = 1)
    (he : Y = 2 * k + 2 ∨ Y = 2 * k + 4) : Nat.gcd k Y = 1 := by
  have h : Nat.gcd k Y ∣ Y - 2 * k :=
    Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left k Y) 2)
  have h4 : Nat.gcd k Y ∣ 4 := by
    rcases he with eq | eq
    · rw [show Y - 2 * k = 2 by omega] at h
      exact dvd_trans h (by decide : 2 ∣ (4 : ℕ))
    · rwa [show Y - 2 * k = 4 by omega] at h
  have aux (b : ℕ) (hbk : b ∣ k) (hb : b ∣ 4) : b = 1 := by
    have lo : 0 < b := Nat.pos_of_dvd_of_pos hb (by decide)
    have hi : b ≤ 4 := Nat.le_of_dvd (by decide) hb
    rw [Nat.dvd_iff_mod_eq_zero] at hbk
    interval_cases b <;> norm_num at hb ⊢ <;> omega
  exact aux _ (Nat.gcd_dvd_left _ _) h4

private lemma middle_coprime (Y : ℕ) (h : 7 ≤ Y) :
    ∃ k : ℕ, Y < 6 * k ∧ 2 * k ≤ Y ∧ Nat.gcd k Y = 1 := by
  by_cases odd : Y % 2 = 1
  · let k := Y / 2
    have hd : Nat.gcd k Y ∣ Y - 2 * k :=
      Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left k Y) 2)
    rw [show Y - 2 * k = 1 by omega] at hd
    exact ⟨k, by omega, by omega, Nat.dvd_one.mp hd⟩
  by_cases four : Y % 4 = 0
  · refine ⟨Y / 2 - 1, by omega, by omega, ?_⟩
    exact odd_offset_coprime _ _ (by omega) (Or.inl (by omega))
  · refine ⟨Y / 2 - 2, by omega, by omega, ?_⟩
    exact odd_offset_coprime _ _ (by omega) (Or.inr (by omega))

theorem OMA.solution : OMA.R_arxiv_2607_23004_R1_H4_R1_H3_R1.H1 := by
  intro T u v hu hv upos wide inside fill
  obtain ⟨p, hp, hup, hpv⟩ := inside
  -- The shorter pair (p,v) supplies a grid reaching v.
  let e := Nat.gcd p v
  have ep : 0 < e := Nat.gcd_pos_of_pos_left v (by omega : 0 < p)
  have e_le : e ≤ p := Nat.le_of_dvd (by omega : 0 < p) (Nat.gcd_dvd_left p v)
  have ev : e ∣ v := Nat.gcd_dvd_right p v
  have grid : ∀ i ≤ v, e ∣ i → i ∈ T :=
    fill p hp v hv (by omega) hpv (by omega)
  have he : e ∈ T := grid e (by omega) (dvd_refl _)
  obtain ⟨m, hm⟩ := ev
  have hm2 : 2 ≤ m := by
    by_contra! low
    have := Nat.mul_le_mul_left e (show m ≤ 1 by omega)
    rw [mul_one] at this
    omega
  -- A grid point between one half and two thirds of v.
  let z := e * ((m + 1) / 2)
  have ez : e ∣ z := ⟨(m + 1) / 2, rfl⟩
  have zlo : v ≤ 2 * z := by
    calc
      v = e * m := hm
      _ ≤ e * (2 * ((m + 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * z := by unfold z; ring
  have zhi : 3 * z ≤ 2 * v := by
    calc
      3 * z = e * (3 * ((m + 1) / 2)) := by unfold z; ring
      _ ≤ e * (2 * m) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * v := by rw [hm]; ring
  have hz : z ∈ T := grid z (by omega) ez
  have ele : e ≤ z :=
    Nat.le_of_dvd (by omega : 0 < z) ez
  -- The offsets u,e force their gcd into T.
  let d := Nat.gcd u e
  have dp : 0 < d := Nat.gcd_pos_of_pos_left e upos
  have du : d ∣ u := Nat.gcd_dvd_left _ _
  have de : d ∣ e := Nat.gcd_dvd_right _ _
  have dle : d ≤ u := Nat.le_of_dvd upos du
  have hd : d ∈ T := by
    rcases lt_trichotomy u e with h | h | h
    · exact fill u hu e he upos h (by omega) d (by omega) (dvd_refl _)
    · simpa [d, h] using he
    · apply fill e he u hu ep h (by omega) d dle
      rw [Nat.gcd_comm]
      exact dvd_refl _
  have dz : d ∣ z := dvd_trans de ez
  have dv : d ∣ v := dvd_trans de (Nat.gcd_dvd_right p v)
  have prefixGrid : ∀ i ≤ z, d ∣ i → i ∈ T := by
    have g := fill d hd z hz dp (by omega) (by omega)
    rwa [Nat.gcd_eq_left dz] at g
  -- Pick a point above u with exactly gcd d against v.
  obtain ⟨Y, eq⟩ := dv
  have hY : 7 ≤ Y := by
    by_contra! low
    have hh := Nat.mul_le_mul_left d (show Y ≤ 6 by omega)
    rw [mul_comm d 6] at hh
    omega
  obtain ⟨k, hk, hk', cop⟩ := middle_coprime Y hY
  have high : u < d * k := by
    have hi := Nat.mul_lt_mul_of_pos_left hk dp
    rw [show d * (6 * k) = 6 * (d * k) by ring] at hi
    omega
  have low : d * k ≤ z := by
    have h := Nat.mul_le_mul_left d hk'
    rw [show d * (2 * k) = 2 * (d * k) by ring] at h
    omega
  have hT := prefixGrid (d * k) low ⟨k, rfl⟩
  have last := fill (d * k) hT v hv (by omega) (by omega) (by omega)
  have common : Nat.gcd (d * k) v = d := by
    rw [eq, Nat.gcd_mul_left, cop, mul_one]
  rw [common] at last
  intro i hi hdiv
  exact last i hi (dvd_trans (Nat.dvd_gcd du (show d ∣ v from ⟨Y, eq⟩)) hdiv)
