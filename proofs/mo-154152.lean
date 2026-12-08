import OMAStatements.S_mo_154152

open OMA.S_mo_154152

lemma cop_of_sqfree (n : ℕ) (hn : Squarefree n) (A B u v w : ℤ) (hA : IsCoprime A (n : ℤ))
    (h : (n : ℤ) * u ^ 2 = A * v ^ 2 + B * w ^ 2)
    (hprim : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ u → (p : ℤ) ∣ v → (p : ℤ) ∣ w → False) :
    IsCoprime w (n : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpw : (p : ℤ) ∣ w :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hpd) (Int.gcd_dvd_left w n)
  have hpn : (p : ℤ) ∣ (n : ℤ) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hpd) (Int.gcd_dvd_right w n)
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpA : ¬ (p : ℤ) ∣ A := by
    intro hpa
    exact hpp.not_isUnit (hA.isUnit_of_dvd' hpa hpn)
  have hpv : (p : ℤ) ∣ v := by
    have h2 : A * v ^ 2 = n * u ^ 2 - B * w ^ 2 := by linarith
    have h3 : (p : ℤ) ∣ A * v ^ 2 := by
      rw [h2]
      exact dvd_sub (dvd_mul_of_dvd_left hpn _) (dvd_mul_of_dvd_right (dvd_pow hpw two_ne_zero) _)
    rcases hpp.dvd_or_dvd h3 with h4 | h4
    · exact absurd h4 hpA
    · exact hpp.dvd_of_dvd_pow h4
  have hpu : (p : ℤ) ∣ u := by
    obtain ⟨m, hm⟩ := (Int.natCast_dvd_natCast.mp hpn : p ∣ n)
    have hpm : ¬ p ∣ m := by
      rintro ⟨k, hk⟩
      have : p * p ∣ n := ⟨k, by rw [hm, hk]; ring⟩
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hn p this))
    obtain ⟨v', hv'⟩ := hpv
    obtain ⟨w', hw'⟩ := hpw
    have hm' : (n : ℤ) = p * m := by exact_mod_cast hm
    have hp0 : (p : ℤ) ≠ 0 := hpp.ne_zero
    have h5 : (m : ℤ) * u ^ 2 = p * (A * v' ^ 2 + B * w' ^ 2) := by
      apply mul_left_cancel₀ hp0
      rw [hm', hv', hw'] at h
      linear_combination h
    have h6 : (p : ℤ) ∣ (m : ℤ) * u ^ 2 := ⟨_, h5⟩
    rcases hpp.dvd_or_dvd h6 with h7 | h7
    · exact absurd (Int.natCast_dvd_natCast.mp h7) hpm
    · exact hpp.dvd_of_dvd_pow h7
  have hpv' : (p : ℤ) ∣ v := by
    have h2 : A * v ^ 2 = n * u ^ 2 - B * w ^ 2 := by linarith
    have h3 : (p : ℤ) ∣ A * v ^ 2 := by
      rw [h2]
      exact dvd_sub (dvd_mul_of_dvd_left hpn _) (dvd_mul_of_dvd_right (dvd_pow hpw two_ne_zero) _)
    rcases hpp.dvd_or_dvd h3 with h4 | h4
    · exact absurd h4 hpA
    · exact hpp.dvd_of_dvd_pow h4
  exact hprim p hp hpu hpv' hpw

lemma exists_root (n : ℕ) (B C v w : ℤ) (hw : IsCoprime w (n : ℤ))
    (h : (n : ℤ) ∣ B * v ^ 2 - C * w ^ 2) :
    ∃ l : ZMod n, (B : ZMod n) * l ^ 2 = C ∧ (v : ZMod n) = l * w := by
  obtain ⟨s, t, hst⟩ := hw
  have h1 : ((B * v ^ 2 - C * w ^ 2 : ℤ) : ZMod n) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr h
  have h2 : ((s : ZMod n)) * w = 1 := by
    have := congrArg (fun r : ℤ => (r : ZMod n)) hst
    simpa using this
  refine ⟨v * s, ?_, ?_⟩
  · push_cast at h1
    linear_combination (s : ZMod n) ^ 2 * h1 + (C : ZMod n) * ((s : ZMod n) * w + 1) * h2
  · linear_combination (-(v : ZMod n)) * h2

lemma one_of_mul_sq (m k : ℕ) (hm : Squarefree m) (hc : Nat.Coprime m k) (t : ℤ)
    (h : (m : ℤ) * k = t ^ 2) : m = 1 := by
  have hg : Int.gcd (m : ℤ) (k : ℤ) = 1 := by simpa using hc
  obtain ⟨a0, ha⟩ := Int.sq_of_gcd_eq_one hg h
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have hm1 : m = a0.natAbs * a0.natAbs := by
    rcases ha with ha | ha
    · have : (m : ℤ) = (a0.natAbs * a0.natAbs : ℕ) := by
        rw [ha]; push_cast; rw [abs_mul_abs_self]; ring
      exact_mod_cast this
    · exfalso
      have : (0 : ℤ) < m := by exact_mod_cast hm0
      nlinarith [sq_nonneg a0]
  have hu := hm a0.natAbs ⟨1, by rw [mul_one]; exact hm1⟩
  rw [hm1, Nat.isUnit_iff.mp hu]

lemma lattice_pt (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Nat.Coprime a b) (hbc : Nat.Coprime b c) (hac : Nat.Coprime a c)
    (l : ZMod a) (m : ZMod b) (nn : ZMod c)
    (hl : (b : ZMod a) * l ^ 2 = c) (hm : (a : ZMod b) * m ^ 2 = c)
    (hn : (a : ZMod c) * nn ^ 2 = -(b : ZMod c)) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 2 ≤ (b : ℤ) * c ∧ y ^ 2 ≤ (a : ℤ) * c ∧
      z ^ 2 ≤ (a : ℤ) * b ∧ ((a : ℤ) * b * c) ∣ (a : ℤ) * x ^ 2 + b * y ^ 2 - c * z ^ 2 := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero c := ⟨hc.ne'⟩
  set sx := Nat.sqrt (b * c) with hsx
  set sy := Nat.sqrt (a * c) with hsy
  set sz := Nat.sqrt (a * b) with hsz
  let S : Finset (ℕ × ℕ × ℕ) := Finset.Icc 0 sx ×ˢ Finset.Icc 0 sy ×ˢ Finset.Icc 0 sz
  let T : Finset (ZMod a × ZMod b × ZMod c) := Finset.univ
  let f : ℕ × ℕ × ℕ → ZMod a × ZMod b × ZMod c := fun p =>
    ((p.2.1 : ZMod a) - l * p.2.2, (p.1 : ZMod b) - m * p.2.2, (p.1 : ZMod c) - nn * p.2.1)
  have hcard : T.card < S.card := by
    simp only [S, T, Finset.card_univ, Fintype.card_prod, ZMod.card, Finset.card_product,
      Nat.card_Icc, Nat.sub_zero]
    by_contra hcon
    push Not at hcon
    have h1 : b * c < (sx + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have h2 : a * c < (sy + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have h3 : a * b < (sz + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have h4 : (b * c) * ((a * c) * (a * b)) < (sx + 1) ^ 2 * ((sy + 1) ^ 2 * (sz + 1) ^ 2) :=
      Nat.mul_lt_mul'' h1 (Nat.mul_lt_mul'' h2 h3)
    have h5 := Nat.mul_le_mul hcon hcon
    nlinarith
  obtain ⟨p, hp, q, hq, hne, hfeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := f) (by intro r _; simp [T])
  simp only [S, Finset.mem_product, Finset.mem_Icc] at hp hq
  simp only [f, Prod.mk.injEq] at hfeq
  obtain ⟨h1, h2, h3⟩ := hfeq
  have hsx2 : sx ^ 2 ≤ b * c := Nat.sqrt_le' _
  have hsy2 : sy ^ 2 ≤ a * c := Nat.sqrt_le' _
  have hsz2 : sz ^ 2 ≤ a * b := Nat.sqrt_le' _
  have hsx2' : ((sx : ℤ)) ^ 2 ≤ (b : ℤ) * c := by exact_mod_cast hsx2
  have hsy2' : ((sy : ℤ)) ^ 2 ≤ (a : ℤ) * c := by exact_mod_cast hsy2
  have hsz2' : ((sz : ℤ)) ^ 2 ≤ (a : ℤ) * b := by exact_mod_cast hsz2
  obtain ⟨⟨_, hp1⟩, ⟨_, hp2⟩, ⟨_, hp3⟩⟩ := hp
  obtain ⟨⟨_, hq1⟩, ⟨_, hq2⟩, ⟨_, hq3⟩⟩ := hq
  have hp1' : (p.1 : ℤ) ≤ sx := by exact_mod_cast hp1
  have hp2' : (p.2.1 : ℤ) ≤ sy := by exact_mod_cast hp2
  have hp3' : (p.2.2 : ℤ) ≤ sz := by exact_mod_cast hp3
  have hq1' : (q.1 : ℤ) ≤ sx := by exact_mod_cast hq1
  have hq2' : (q.2.1 : ℤ) ≤ sy := by exact_mod_cast hq2
  have hq3' : (q.2.2 : ℤ) ≤ sz := by exact_mod_cast hq3
  have hp1z : (0 : ℤ) ≤ p.1 := by positivity
  have hp2z : (0 : ℤ) ≤ p.2.1 := by positivity
  have hp3z : (0 : ℤ) ≤ p.2.2 := by positivity
  have hq1z : (0 : ℤ) ≤ q.1 := by positivity
  have hq2z : (0 : ℤ) ≤ q.2.1 := by positivity
  have hq3z : (0 : ℤ) ≤ q.2.2 := by positivity
  refine ⟨(p.1 : ℤ) - q.1, (p.2.1 : ℤ) - q.2.1, (p.2.2 : ℤ) - q.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨e1, e2, e3⟩ := hcon
    apply hne
    have e1' : p.1 = q.1 := by omega
    have e2' : p.2.1 = q.2.1 := by omega
    have e3' : p.2.2 = q.2.2 := by omega
    exact Prod.ext e1' (Prod.ext e2' e3')
  · have : ((p.1 : ℤ) - q.1) ^ 2 ≤ (sx : ℤ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    linarith
  · have : ((p.2.1 : ℤ) - q.2.1) ^ 2 ≤ (sy : ℤ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    linarith
  · have : ((p.2.2 : ℤ) - q.2.2) ^ 2 ≤ (sz : ℤ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    linarith
  · have hda : (a : ℤ) ∣ (a : ℤ) * ((p.1 : ℤ) - q.1) ^ 2 + b * ((p.2.1 : ℤ) - q.2.1) ^ 2
        - c * ((p.2.2 : ℤ) - q.2.2) ^ 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have ha0 : (a : ZMod a) = 0 := ZMod.natCast_self a
      linear_combination ((p.1 : ZMod a) - q.1) ^ 2 * ha0
        + (b : ZMod a) * (((p.2.1 : ZMod a) - q.2.1) + l * ((p.2.2 : ZMod a) - q.2.2)) * h1
        + ((p.2.2 : ZMod a) - q.2.2) ^ 2 * hl
    have hdb : (b : ℤ) ∣ (a : ℤ) * ((p.1 : ℤ) - q.1) ^ 2 + b * ((p.2.1 : ℤ) - q.2.1) ^ 2
        - c * ((p.2.2 : ℤ) - q.2.2) ^ 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hb0 : (b : ZMod b) = 0 := ZMod.natCast_self b
      linear_combination ((p.2.1 : ZMod b) - q.2.1) ^ 2 * hb0
        + (a : ZMod b) * (((p.1 : ZMod b) - q.1) + m * ((p.2.2 : ZMod b) - q.2.2)) * h2
        + ((p.2.2 : ZMod b) - q.2.2) ^ 2 * hm
    have hdc : (c : ℤ) ∣ (a : ℤ) * ((p.1 : ℤ) - q.1) ^ 2 + b * ((p.2.1 : ℤ) - q.2.1) ^ 2
        - c * ((p.2.2 : ℤ) - q.2.2) ^ 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hc0 : (c : ZMod c) = 0 := ZMod.natCast_self c
      linear_combination (-((p.2.2 : ZMod c) - q.2.2) ^ 2) * hc0
        + (a : ZMod c) * (((p.1 : ZMod c) - q.1) + nn * ((p.2.1 : ZMod c) - q.2.1)) * h3
        + ((p.2.1 : ZMod c) - q.2.1) ^ 2 * hn
    have hab' : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
    have habc : IsCoprime ((a : ℤ) * b) (c : ℤ) := by
      have : IsCoprime ((a * b : ℕ) : ℤ) (c : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.mul_left hac hbc)
      simpa using this
    exact habc.mul_dvd (hab'.mul_dvd hda hdb) hdc

lemma sq_bound (t N : ℤ) (hN : 0 ≤ N) (h : t ^ 2 ≤ N) : |t| ≤ N := by
  have h1 : N ≤ N ^ 2 := Int.le_self_sq N
  exact abs_le_of_sq_le_sq (by linarith) hN

lemma exists_prim (a b c : ℤ) (h : ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = c * z ^ 2) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = c * z ^ 2 ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x → (p : ℤ) ∣ y → (p : ℤ) ∣ z → False := by
  have key : ∀ N : ℕ, ∀ x y z : ℤ, x.natAbs + y.natAbs + z.natAbs = N → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
      a * x ^ 2 + b * y ^ 2 = c * z ^ 2 →
      ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = c * z ^ 2 ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x → (p : ℤ) ∣ y → (p : ℤ) ∣ z → False := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro x y z hN hne heq
      by_cases hex : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z
      · obtain ⟨p, hp, ⟨x', hx'⟩, ⟨y', hy'⟩, ⟨z', hz'⟩⟩ := hex
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hne' : x' ≠ 0 ∨ y' ≠ 0 ∨ z' ≠ 0 := by
          rcases hne with h | h | h
          · left; rintro rfl; simp at hx'; exact h hx'
          · right; left; rintro rfl; simp at hy'; exact h hy'
          · right; right; rintro rfl; simp at hz'; exact h hz'
        have heq' : a * x' ^ 2 + b * y' ^ 2 = c * z' ^ 2 := by
          have hpp : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hp0
          apply mul_left_cancel₀ hpp
          rw [hx', hy', hz'] at heq
          linear_combination heq
        have hlt : x'.natAbs + y'.natAbs + z'.natAbs < N := by
          rw [← hN, hx', hy', hz']
          simp only [Int.natAbs_mul, Int.natAbs_natCast]
          have h2 : 2 ≤ p := hp.two_le
          have hpos : 0 < x'.natAbs + y'.natAbs + z'.natAbs := by
            rcases hne' with h | h | h
            · have := Int.natAbs_pos.mpr h; omega
            · have := Int.natAbs_pos.mpr h; omega
            · have := Int.natAbs_pos.mpr h; omega
          nlinarith
        exact ih _ hlt x' y' z' rfl hne' heq'
      · push Not at hex
        exact ⟨x, y, z, hne, heq, fun p hp h1 h2 h3 => hex p hp h1 h2 h3⟩
  obtain ⟨x, y, z, hne, heq⟩ := h
  exact key _ x y z rfl hne heq

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_154152.main := by
  intro a b c ha hb hc hsa hsb hsc hab hbc hac h0
  obtain ⟨x0, y0, z0, hne0, heq0⟩ := h0
  obtain ⟨x, y, z, hne, heq, prim⟩ := exists_prim (a : ℤ) (b : ℤ) (c : ℤ) ⟨x0, y0, z0, hne0, heq0⟩
  have hab' : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hbc' : IsCoprime (b : ℤ) (c : ℤ) := Nat.isCoprime_iff_coprime.mpr hbc
  have hac' : IsCoprime (a : ℤ) (c : ℤ) := Nat.isCoprime_iff_coprime.mpr hac
  have hza : IsCoprime z (a : ℤ) :=
    cop_of_sqfree a hsa (-(b : ℤ)) c x y z (hab'.symm.neg_left)
      (by linarith) (fun p hp h1 h2 h3 => prim p hp h1 h2 h3)
  have hzb : IsCoprime z (b : ℤ) :=
    cop_of_sqfree b hsb (-(a : ℤ)) c y x z (hab'.neg_left)
      (by linarith) (fun p hp h1 h2 h3 => prim p hp h2 h1 h3)
  have hyc : IsCoprime y (c : ℤ) :=
    cop_of_sqfree c hsc (a : ℤ) b z x y hac'
      (by linarith) (fun p hp h1 h2 h3 => prim p hp h2 h3 h1)
  obtain ⟨l, hl1, _⟩ := exists_root a (b : ℤ) (c : ℤ) y z hza ⟨-(x ^ 2), by linarith⟩
  obtain ⟨m, hm1, _⟩ := exists_root b (a : ℤ) (c : ℤ) x z hzb ⟨-(y ^ 2), by linarith⟩
  obtain ⟨nn, hn1, _⟩ := exists_root c (a : ℤ) (-(b : ℤ)) x y hyc ⟨z ^ 2, by linarith⟩
  have hl2 : (b : ZMod a) * l ^ 2 = c := by simpa using hl1
  have hm2 : (a : ZMod b) * m ^ 2 = c := by simpa using hm1
  have hn2 : (a : ZMod c) * nn ^ 2 = -(b : ZMod c) := by simpa using hn1
  obtain ⟨X, Y, Z, hXYZ, hX, hY, hZ, hdiv⟩ :=
    lattice_pt a b c ha hb hc hab hbc hac l m nn hl2 hm2 hn2
  have hA : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hB : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have hC : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have hN : (0 : ℤ) < (a : ℤ) * b * c := by positivity
  obtain ⟨k, hk⟩ := hdiv
  have hAx : (a : ℤ) * X ^ 2 ≤ (a : ℤ) * (b * c) :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have hBy : (b : ℤ) * Y ^ 2 ≤ (b : ℤ) * (a * c) :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  have hCz : (c : ℤ) * Z ^ 2 ≤ (c : ℤ) * (a * b) :=
    mul_le_mul_of_nonneg_left hZ (by positivity)
  have hAx0 : 0 ≤ (a : ℤ) * X ^ 2 := by positivity
  have hBy0 : 0 ≤ (b : ℤ) * Y ^ 2 := by positivity
  have hCz0 : 0 ≤ (c : ℤ) * Z ^ 2 := by positivity
  have hk1 : -1 ≤ k := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hk2 : k ≤ 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hbc1 : (1 : ℤ) ≤ (b : ℤ) * c := by nlinarith
  have hac1 : (1 : ℤ) ≤ (a : ℤ) * c := by nlinarith
  have hab1 : (1 : ℤ) ≤ (a : ℤ) * b := by nlinarith
  have hXb : |X| ≤ (b : ℤ) * c := sq_bound X _ (by positivity) hX
  have hYb : |Y| ≤ (a : ℤ) * c := sq_bound Y _ (by positivity) hY
  have hZb : |Z| ≤ (a : ℤ) * b := sq_bound Z _ (by positivity) hZ
  interval_cases k
  · -- k = -1
    have hX0 : X = 0 := by
      by_contra hne0
      have h0 : 0 < X ^ 2 := by positivity
      have h1 := mul_pos (show (0 : ℤ) < a by positivity) h0
      linarith
    have hY0 : Y = 0 := by
      by_contra hne0
      have h0 : 0 < Y ^ 2 := by positivity
      have h1 := mul_pos (show (0 : ℤ) < b by positivity) h0
      linarith
    have hZe : (c : ℤ) * Z ^ 2 = c * (a * b) := by
      rw [hX0, hY0] at hk
      linear_combination (-1 : ℤ) * hk
    have hZe' : Z ^ 2 = (a : ℤ) * b := mul_left_cancel₀ (by positivity) hZe
    have ha1 : a = 1 := one_of_mul_sq a b hsa hab Z hZe'.symm
    have hb1 : b = 1 := one_of_mul_sq b a hsb hab.symm Z (by rw [mul_comm]; exact hZe'.symm)
    subst ha1 hb1
    have hsq : IsSquare (-1 : ZMod c) := ⟨nn, by
      have h3 : nn ^ 2 = -1 := by simpa using hn2
      rw [← h3]; ring⟩
    obtain ⟨u, v, huv⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hsq
    have huv' : (c : ℤ) = (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := by exact_mod_cast huv
    refine ⟨u, v, 1, Or.inr (Or.inr one_ne_zero), ?_, ?_, ?_, ?_⟩
    · push_cast; linarith
    · have := sq_bound (u : ℤ) c (by positivity) (by nlinarith [sq_nonneg (v : ℤ)])
      push_cast; nlinarith
    · have := sq_bound (v : ℤ) c (by positivity) (by nlinarith [sq_nonneg (u : ℤ)])
      push_cast; nlinarith
    · rw [abs_one]; push_cast; linarith
  · -- k = 0
    refine ⟨X, Y, Z, hXYZ, by linarith, ?_, ?_, ?_⟩
    · calc |X| ≤ (b : ℤ) * c := hXb
        _ ≤ 2 * a * b * c := by nlinarith
    · calc |Y| ≤ (a : ℤ) * c := hYb
        _ ≤ 2 * a * b * c := by nlinarith
    · calc |Z| ≤ (a : ℤ) * b := hZb
        _ ≤ 2 * a * b * c := by nlinarith
  · -- k = 1
    have hXZ : |X * Z| ≤ (a : ℤ) * b * c := by
      apply abs_le_of_sq_le_sq _ hN.le
      have h1 : (X * Z) ^ 2 ≤ ((b : ℤ) * c) * (a * b) := by
        rw [mul_pow]; exact mul_le_mul hX hZ (sq_nonneg _) (by positivity)
      have h2 : ((b : ℤ) * c) * (a * b) ≤ ((a : ℤ) * b * c) ^ 2 := by
        have : ((a : ℤ) * b * c) ^ 2 = ((b : ℤ) * c) * (a * b) * (a * c) := by ring
        rw [this]; exact le_mul_of_one_le_right (by positivity) hac1
      linarith
    have hYZ : |Y * Z| ≤ (a : ℤ) * b * c := by
      apply abs_le_of_sq_le_sq _ hN.le
      have h1 : (Y * Z) ^ 2 ≤ ((a : ℤ) * c) * (a * b) := by
        rw [mul_pow]; exact mul_le_mul hY hZ (sq_nonneg _) (by positivity)
      have h2 : ((a : ℤ) * c) * (a * b) ≤ ((a : ℤ) * b * c) ^ 2 := by
        have : ((a : ℤ) * b * c) ^ 2 = ((a : ℤ) * c) * (a * b) * (b * c) := by ring
        rw [this]; exact le_mul_of_one_le_right (by positivity) hbc1
      linarith
    have hbY : |(b : ℤ) * Y| ≤ (b : ℤ) * (a * c) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hYb (by positivity)
    have haX : |(a : ℤ) * X| ≤ (a : ℤ) * (b * c) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hXb (by positivity)
    obtain ⟨hXZ1, hXZ2⟩ := abs_le.mp hXZ
    obtain ⟨hYZ1, hYZ2⟩ := abs_le.mp hYZ
    obtain ⟨hbY1, hbY2⟩ := abs_le.mp hbY
    obtain ⟨haX1, haX2⟩ := abs_le.mp haX
    refine ⟨X * Z + b * Y, Y * Z - a * X, Z ^ 2 + a * b,
      Or.inr (Or.inr (ne_of_gt (by nlinarith [sq_nonneg Z]))), ?_, ?_, ?_, ?_⟩
    · linear_combination (Z ^ 2 + (a : ℤ) * b) * hk
    · exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · rw [abs_of_nonneg (by positivity)]
      nlinarith
  · -- k = 2
    have hxe : (a : ℤ) * X ^ 2 = a * (b * c) := by linarith
    have hye : (b : ℤ) * Y ^ 2 = b * (a * c) := by linarith
    have hYe : Y ^ 2 = (a : ℤ) * c := mul_left_cancel₀ (by positivity) hye
    have ha1 : a = 1 := one_of_mul_sq a c hsa hac Y hYe.symm
    have hc1 : c = 1 := one_of_mul_sq c a hsc hac.symm Y (by rw [mul_comm]; exact hYe.symm)
    subst ha1 hc1
    refine ⟨1, 0, 1, Or.inl one_ne_zero, by push_cast; ring, ?_, ?_, ?_⟩
    · rw [abs_one]; push_cast; linarith
    · rw [abs_zero]; push_cast; positivity
    · rw [abs_one]; push_cast; linarith
