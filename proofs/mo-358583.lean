import OMAStatements.S_mo_358583

lemma mo358583_div24 (p q r c : ℕ) (hqr : p = 24*q+r) (hc : r^2 = 24*c+1) :
    (p^2 - 1) / 24 = 24*q^2 + 2*q*r + c := by
  have hmul : p^2 - 1 = 24 * (24*q^2 + 2*q*r + c) := by
    apply Nat.sub_eq_of_eq_add
    rw [hqr]
    nlinarith [hc]
  exact Nat.div_eq_of_eq_mul_right (by norm_num) hmul

lemma mo358583_coprime24 (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) : p.Coprime 24 := by
  rw [hp.coprime_iff_not_dvd]
  intro h
  have hle : p ≤ 24 := Nat.le_of_dvd (by norm_num) h
  interval_cases p <;> norm_num at hp <;> norm_num at h

lemma mo358583_minimal {p x : ℕ} (hcop : p.Coprime 24) (hxlt : x < p)
    (hxdiv : p ∣ 24*x+1) :
    ∀ y : ℕ, 1 ≤ y → y < x → ¬ p ∣ 24*y+1 := by
  intro y hy hyx hyd
  have hs : (24*x+1) - (24*y+1) = 24*(x-y) := by omega
  have hdsub : p ∣ (24*x+1) - (24*y+1) := Nat.dvd_sub hxdiv hyd
  have hd24 : p ∣ 24*(x-y) := by rwa [hs] at hdsub
  have hdiff : p ∣ x-y := hcop.dvd_of_dvd_mul_left hd24
  have hpos : 0 < x-y := by omega
  have hle : p ≤ x-y := Nat.le_of_dvd hpos hdiff
  omega

lemma mo358583_residue_case (p q r c : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hqr : p = 24*q+r) (hc : r^2 = 24*c+1)
    (hpos : 1 ≤ q*r+c) (hle : q*r+c ≤ p-1) :
    let x := (p^2 - 1) / 24 - p*q
    1 ≤ x ∧ x ≤ p-1 ∧ p ∣ 24*x+1 ∧ ∀ y : ℕ, 1 ≤ y → y < x → ¬ p ∣ 24*y+1 := by
  dsimp only
  have hdiv : (p^2 - 1) / 24 = 24*q^2 + 2*q*r + c := mo358583_div24 p q r c hqr hc
  have hx : (p^2 - 1) / 24 - p*q = q*r+c := by
    rw [hdiv, hqr]
    apply Nat.sub_eq_of_eq_add
    ring_nf
  rw [hx]
  have hcop : p.Coprime 24 := mo358583_coprime24 p hp hp5
  have hdvd : p ∣ 24*(q*r+c)+1 := by
    use r
    rw [hqr]
    nlinarith [hc]
  refine ⟨hpos, hle, hdvd, ?_⟩
  have hxlt : q*r+c < p := by omega
  exact mo358583_minimal hcop hxlt hdvd

theorem OMA.solution : type_of% @OMA.S_mo_358583.main := by
  intro p hp hp5
  dsimp only
  set q := p / 24 with hqdef
  set r := p % 24 with hrdef
  have hqr : p = 24*q+r := by
    rw [hqdef, hrdef]
    exact (Nat.div_add_mod p 24).symm
  have hr : r < 24 := by
    rw [hrdef]
    exact Nat.mod_lt p (by norm_num)
  have hp2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hp3 : p % 3 ≠ 0 := by
    intro hzero
    have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hzero
    have h31 := hp.eq_one_or_self_of_dvd 3 hdvd
    omega
  have hrset : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 := by
    omega
  rcases hrset with h | h | h | h | h | h | h | h
  · have hqrc : p = 24*q+1 := by simpa [h] using hqr
    exact mo358583_residue_case p q 1 0 hp hp5 hqrc (by norm_num)
      (by omega) (by omega)
  · have hqrc : p = 24*q+5 := by simpa [h] using hqr
    exact mo358583_residue_case p q 5 1 hp hp5 hqrc (by norm_num)
      (by omega) (by omega)
  · have hqrc : p = 24*q+7 := by simpa [h] using hqr
    exact mo358583_residue_case p q 7 2 hp hp5 hqrc (by norm_num)
      (by omega) (by omega)
  · have hqrc : p = 24*q+11 := by simpa [h] using hqr
    exact mo358583_residue_case p q 11 5 hp hp5 hqrc (by norm_num)
      (by omega) (by omega)
  · have hqrc : p = 24*q+13 := by simpa [h] using hqr
    exact mo358583_residue_case p q 13 7 hp hp5 hqrc (by norm_num)
      (by omega) (by omega)
  · have hqrc : p = 24*q+17 := by simpa [h] using hqr
    exact mo358583_residue_case p q 17 12 hp hp5 hqrc (by norm_num)
      (by omega) (by omega)
  · have hqrc : p = 24*q+19 := by simpa [h] using hqr
    exact mo358583_residue_case p q 19 15 hp hp5 hqrc (by norm_num)
      (by omega) (by omega)
  · have hqrc : p = 24*q+23 := by simpa [h] using hqr
    exact mo358583_residue_case p q 23 22 hp hp5 hqrc (by norm_num)
      (by omega) (by omega)
