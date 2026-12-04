import OMAReductions.R_oeis_a281312_R1_H1_R1

-- Step oeis-a281312.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a281312.R1.H1.R1
-- Credit: @walterreade

namespace OMA.P_oeis_a281312_R1_H1_R1_H1

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e == 0 then 1 % m
    else
      let half := powModFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * a) % m else sq

private lemma powModFuel_eq : ∀ (fuel a e m : ℕ), e < 2 ^ fuel → powModFuel fuel a e m = a ^ e % m
  | 0, a, e, m, he => by
    have he0 : e = 0 := by simp at he; omega
    subst he0; simp [powModFuel]
  | fuel + 1, a, e, m, he => by
    unfold powModFuel
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · simp
    · have hne : (e == 0) = false := beq_false_of_ne (by omega)
      rw [hne, if_neg (by decide)]
      have hdiv : e / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      dsimp only
      rw [powModFuel_eq fuel a (e / 2) m hdiv]
      have hsq : (a ^ (e / 2) % m * (a ^ (e / 2) % m)) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      rw [hsq]
      by_cases hodd : e % 2 = 1
      · rw [if_pos (by simp [hodd]), Nat.mod_mul_mod, ← pow_succ]; congr 2; omega
      · rw [if_neg (by simp [hodd])]; congr 2; omega

private def fermatSq : ℕ → ℕ → ℕ
  | 0, m => 2 % m
  | t + 1, m => let x := fermatSq t m; (x * x) % m

private lemma fermatSq_eq : ∀ (t m : ℕ), fermatSq t m = 2 ^ (2 ^ t) % m
  | 0, m => by simp [fermatSq]
  | t + 1, m => by
    dsimp only [fermatSq]
    rw [fermatSq_eq t m, ← Nat.mul_mod, ← pow_add, ← two_mul, ← pow_succ']

private lemma not_prime_of_fermat2 (t : ℕ) (ht : 5 ≤ t)
    (hfail : (fermatSq t (2 ^ t + 3) * 4) % (2 ^ t + 3) ≠ 1) : ¬ (2 ^ t + 3).Prime := by
  intro hp
  set m := 2 ^ t + 3
  have hm3 : 3 < m := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ht; omega
  have hodd : m % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
    obtain ⟨k, hk⟩ := h2
    dsimp only [m]; omega
  letI : Fact m.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod m) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hflt : (2 : ZMod m) ^ (m - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hm1 : m - 1 = 2 ^ t + 2 := by dsimp only [m]; omega
  rw [hm1] at hflt
  have hmod : 2 ^ (2 ^ t + 2) % m = 1 := by
    have h0 : ((2 ^ (2 ^ t + 2) : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using hflt
    have h1 := (ZMod.natCast_eq_natCast_iff' (2 ^ (2 ^ t + 2)) 1 m).mp h0
    rw [Nat.mod_eq_of_lt (show 1 < m by omega)] at h1
    exact h1
  have hsq : (fermatSq t m * 4) % m = 2 ^ (2 ^ t + 2) % m := by
    rw [fermatSq_eq t m, Nat.mod_mul_mod, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
  exact hfail (hsq.trans hmod)

private lemma not_prime_fermat_of_factor (t q : ℕ) (hq1 : 1 < q)
    (hqlt : q < 2 ^ (if t < 8 then 2 ^ t else 256))
    (hdiv : fermatSq t q = q - 1) : ¬ (2 ^ 2 ^ t + 1).Prime := by
  have hdvd : q ∣ 2 ^ 2 ^ t + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, ← fermatSq_eq t q, hdiv, Nat.mod_eq_of_lt hq1,
      show q - 1 + 1 = q by omega, Nat.mod_self]
  have hle : (if t < 8 then 2 ^ t else 256) ≤ 2 ^ t := by
    split_ifs with ht8
    · exact le_rfl
    · have : 8 ≤ t := by omega
      exact (by decide : 256 ≤ 2 ^ 8).trans (Nat.pow_le_pow_right (by decide) this)
  have hpow : 2 ^ (if t < 8 then 2 ^ t else 256) ≤ 2 ^ 2 ^ t :=
    Nat.pow_le_pow_right (by decide) hle
  exact Nat.not_prime_of_dvd_of_lt hdvd hq1 (by omega)

private def isBarredB (t : ℕ) : Bool :=
  t % 3 == 2 || t % 4 == 1 || t % 12 == 10 || t % 10 == 3 ||
    t % 18 == 4 || t % 28 == 19 || t % 60 == 36 || t % 210 == 148 || t % 1260 == 1180

private def smallFacTab : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1549, 0, 0, 4057, 0, 0, 0, 83, 0, 0, 0, 0, 0, 0, 0, 63727, 0, 0, 307, 0, 0, 0, 0, 0, 853, 0, 0, 967, 373, 0, 0, 0, 0, 0, 0, 0, 103, 0, 0, 0, 0, 0, 1669, 0, 0, 0, 0, 0, 67, 0, 0, 0, 0, 0, 1093, 59, 0, 0, 0, 0, 0, 0, 0, 0, 79, 0, 193, 97, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2251, 0, 0, 103, 0, 0, 0, 0, 0, 0, 0, 0, 56509, 0, 0, 0, 0, 0, 84061, 79, 0, 0, 0, 0, 0, 0, 0, 367, 439, 0, 67, 97, 0, 0, 0, 0, 307, 0, 0, 53, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 103, 0, 0, 0, 0, 0, 0, 0, 0, 3581, 0, 0, 0, 3851, 0, 0, 0, 0, 1021, 0, 0, 0, 0, 0, 193, 0, 0, 0, 0, 0, 991, 0, 0, 59, 4057, 0, 271, 53, 0, 0, 0, 0, 67, 0, 0, 0, 7039, 0, 0, 821, 0, 0, 0, 0, 0, 0, 0, 101, 0, 0, 727, 0, 0, 0, 0, 0, 0, 0, 0, 45121, 2383, 0, 499, 97, 0, 0, 0, 0, 661, 0, 0, 0, 79, 0, 307, 5113, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 103, 0, 0, 131, 0, 0, 67, 0, 0, 0, 0, 0, 0, 0, 0, 197, 997, 0, 193, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2803, 0, 0, 0, 0, 0, 787, 0, 0, 0, 0, 0, 0, 0, 0, 103, 12613, 0, 367, 101, 0, 0, 0, 0, 3319, 0, 0, 0, 0, 0, 0, 97, 0, 0, 0, 0, 0, 0, 0, 9343, 487, 0, 0, 0, 0, 0, 0, 0, 307, 0, 0, 67187, 0, 0, 13171, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 103, 0, 0, 0, 0, 0, 3529, 0, 0, 179, 769, 0, 193, 97, 0, 0, 0, 0, 619, 0, 0, 12923, 3889, 0, 0, 76831, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 67, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3019, 0, 0, 0, 0, 0, 613, 0, 0, 0, 373, 0, 0, 59, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4787, 6229, 0, 307, 0, 0, 0, 0, 0, 0, 0, 0, 53, 0, 0, 757, 0, 0, 0, 0, 0, 67, 0, 0, 1427, 0, 0, 193, 97, 0, 0, 0, 0, 0, 0, 0, 0, 55201, 0, 0, 5407, 0, 0, 0, 0, 0, 0, 0, 0, 463, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24793, 53, 0, 0, 0, 0, 0, 0, 0, 101, 1021, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 69847, 0, 0, 67, 0, 0, 0, 0, 0, 2269, 0, 0, 0, 0, 0, 1117, 107, 0, 0, 0, 0, 307, 0, 0, 6563, 79, 0, 523, 0, 0, 0, 0, 0, 73939, 0, 0, 0, 0, 0, 103, 97, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1783, 0, 0, 0, 0, 0, 0, 0, 0, 75289, 14071, 0, 0, 79, 0, 0, 0, 0, 67, 0, 0, 0, 60601, 0, 4969, 0, 0, 0, 0, 0, 997, 0, 0, 53, 0, 0, 7717, 97, 0, 0, 0, 0, 0, 0, 0, 3011, 10909, 0, 13879, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27943, 0, 0, 0, 0, 0, 0, 0, 0, 5483, 0, 0, 307, 0, 0, 0, 0, 0, 5059, 0, 0, 0, 0, 0, 67, 53, 0, 0, 0, 0, 103, 0, 0, 0, 0, 0, 0, 199, 0, 0, 0, 0, 367, 0, 0, 83, 0, 0, 8803, 0, 0, 0, 0, 0, 0, 0, 0, 2713, 0, 0, 547, 0, 0, 0, 0, 0, 15859, 0, 0, 15913, 79, 0, 0, 97, 0, 0, 0, 0, 439, 0, 0, 0, 0, 0, 0, 419, 0, 0, 0, 0, 67, 0, 0, 29027, 1039, 0, 271, 0, 0, 0, 0, 0, 3607, 0, 0, 0, 907, 0, 51349, 79, 0, 0, 0, 0, 0, 0, 0, 107, 0, 0, 193, 0, 0, 0, 0, 0, 20707, 0, 0, 53, 0, 0, 103, 0, 0, 0, 0, 0, 6703, 0, 0, 0, 0, 0, 0, 131, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 67, 0, 0, 0, 0, 0, 50341, 0, 0, 21803, 0, 0, 0, 97, 0, 0, 0, 0, 0, 0, 0, 101, 0, 0, 33703, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6079, 0, 0, 0, 0, 14221, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45949, 0, 0, 0, 0, 0, 193, 0, 0, 0, 0, 0, 67, 0, 0, 197, 0, 0, 4339, 5051, 0, 0, 0, 0, 0, 0, 0, 0, 1993, 0, 1597, 0, 0, 0, 0, 0, 0, 0, 0, 59, 5197, 0, 0, 0, 0, 0, 0, 0, 661, 0, 0, 0, 0, 0, 0, 79, 0, 0, 0, 0, 0, 0, 0, 0, 2683, 0, 3079, 101, 0, 0, 0, 0, 643, 0, 0, 53, 0, 0, 67, 0, 0, 0, 0, 0, 0, 0, 0, 439, 0, 0, 29287, 0, 0, 0, 0, 0, 727, 0, 0, 0, 35083, 0, 193, 97, 0, 0, 0, 0, 307, 0, 0, 0, 3583, 0, 2029, 6271, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 103, 53, 0, 0, 0, 0, 23143, 0, 0, 0, 0, 0, 21139, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7639, 0, 619, 0, 0, 0, 0, 0, 271, 0, 0, 0, 0, 0, 15391, 83, 0, 0, 0, 0, 0, 0, 0, 0]

private def fermatFacs : List (ℕ × ℕ) := [(6, 274177), (7, 59649589127497217), (12, 114689), (15, 1214251009), (16, 825753601), (18, 13631489), (28, 1766730974551267606529), (30, 640126220763137), (55, 4179340454199820289), (228, 100075322028463174917803960003016869060541080096470605049856601245089793)]

private lemma fermatFacs_ok :
    fermatFacs.all (fun tq =>
      let t := tq.1; let q := tq.2
      1 < q && q < 2 ^ (if t < 8 then 2 ^ t else 256) && fermatSq t q == q - 1) = true := by
  decide +kernel

private def checkFermat2 (t : ℕ) : Bool :=
  let m := 2 ^ t + 3
  (fermatSq t m * 4) % m != 1

private def f2C0 : List ℕ := [54, 64, 87, 99, 100, 102, 114, 115, 124, 132]
private def f2C1 : List ℕ := [150, 151, 160, 168, 172, 174, 207, 210, 252, 255]
private def f2C2 : List ℕ := [258, 259, 268, 288, 291, 294, 295, 304, 307, 312]
private def f2C3 : List ℕ := [330, 342, 352, 360, 367, 399, 408, 412, 415, 426]
private def f2C4 : List ℕ := [432, 435, 438, 444, 451, 460, 480, 486, 492, 498]
private def f2C5 : List ℕ := [499, 504, 507, 522, 528, 532, 535, 559, 567, 588]
private def f2C6 : List ℕ := [594, 624, 631, 639, 640, 648, 655, 664, 675, 676]
private def f2C7 : List ℕ := [678, 700, 714, 726, 739, 772, 786, 792, 795, 799]
private def f2C8 : List ℕ := [808, 810, 820, 828, 834, 844, 846, 847, 855, 856]
private def f2C9 : List ℕ := [879, 888, 894, 895, 906, 912, 928, 931, 951, 972]
private def f2C10 : List ℕ := [975, 987, 991, 1011, 1020]

private lemma f2C0_ok : f2C0.all checkFermat2 = true := by decide +kernel
private lemma f2C1_ok : f2C1.all checkFermat2 = true := by decide +kernel
private lemma f2C2_ok : f2C2.all checkFermat2 = true := by decide +kernel
private lemma f2C3_ok : f2C3.all checkFermat2 = true := by decide +kernel
private lemma f2C4_ok : f2C4.all checkFermat2 = true := by decide +kernel
private lemma f2C5_ok : f2C5.all checkFermat2 = true := by decide +kernel
private lemma f2C6_ok : f2C6.all checkFermat2 = true := by decide +kernel
private lemma f2C7_ok : f2C7.all checkFermat2 = true := by decide +kernel
private lemma f2C8_ok : f2C8.all checkFermat2 = true := by decide +kernel
private lemma f2C9_ok : f2C9.all checkFermat2 = true := by decide +kernel
private lemma f2C10_ok : f2C10.all checkFermat2 = true := by decide +kernel

private def f2All : List ℕ := f2C0 ++ f2C1 ++ f2C2 ++ f2C3 ++ f2C4 ++ f2C5 ++ f2C6 ++ f2C7 ++ f2C8 ++ f2C9 ++ f2C10

private lemma f2All_ok (t : ℕ) (ht : t ∈ f2All) : checkFermat2 t = true :=
  if h0 : t ∈ f2C0 then List.all_eq_true.mp f2C0_ok t h0
  else if h1 : t ∈ f2C1 then List.all_eq_true.mp f2C1_ok t h1
  else if h2 : t ∈ f2C2 then List.all_eq_true.mp f2C2_ok t h2
  else if h3 : t ∈ f2C3 then List.all_eq_true.mp f2C3_ok t h3
  else if h4 : t ∈ f2C4 then List.all_eq_true.mp f2C4_ok t h4
  else if h5 : t ∈ f2C5 then List.all_eq_true.mp f2C5_ok t h5
  else if h6 : t ∈ f2C6 then List.all_eq_true.mp f2C6_ok t h6
  else if h7 : t ∈ f2C7 then List.all_eq_true.mp f2C7_ok t h7
  else if h8 : t ∈ f2C8 then List.all_eq_true.mp f2C8_ok t h8
  else if h9 : t ∈ f2C9 then List.all_eq_true.mp f2C9_ok t h9
  else if h10 : t ∈ f2C10 then List.all_eq_true.mp f2C10_ok t h10
  else by simp only [f2All, List.mem_append] at ht; tauto

private def fnTs : List ℕ := [6, 7, 12, 15, 16, 18, 28, 30, 55, 228]

private lemma checkSmallAndCover :
    (List.range 1019).all (fun i =>
      let t := i + 5
      isBarredB t || t == 67 || t == 84 || t == 390 || t == 784 ||
        (t ∈ f2All) || (t ∈ fnTs) ||
        (let q := smallFacTab.getD t 0
         1 < q && q < 2 ^ (min t 20) + 3 && (powModFuel 11 2 t q + 3) % q == 0)) = true := by
  decide +kernel

theorem h1 : OMA.R_oeis_a281312_R1_H1_R1.H1 := by
  intro t ht5 ht1024 ⟨hF, hM⟩
  obtain ⟨hwheel, hE, _⟩ := FermatMersenne.necessary ht5 hM
  have hck := List.all_eq_true.mp checkSmallAndCover (t - 5) (List.mem_range.mpr (by omega))
  rw [show t - 5 + 5 = t by omega] at hck
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  rcases hck with (((((((hbar | rfl) | rfl) | rfl) | rfl) | hf2) | hfn) | ⟨⟨hq1, hqlt⟩, hmod⟩)
  · exfalso
    apply hwheel
    simp only [isBarredB, Bool.or_eq_true, beq_iff_eq] at hbar
    tauto
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exfalso
    have hf := f2All_ok t hf2
    simp only [checkFermat2, bne_iff_ne, ne_eq] at hf
    exact not_prime_of_fermat2 t ht5 hf hE
  · exfalso
    have hex : ∃ q, (t, q) ∈ fermatFacs := by
      simp only [fnTs, fermatFacs, List.mem_cons, List.not_mem_nil, or_false] at hfn ⊢
      rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    obtain ⟨q, hqmem⟩ := hex
    have hok := List.all_eq_true.mp fermatFacs_ok (t, q) hqmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    exact not_prime_fermat_of_factor t q hok.1.1 hok.1.2 hok.2 hF
  · exfalso
    set q := smallFacTab.getD t 0
    have hpow : powModFuel 11 2 t q = 2 ^ t % q := powModFuel_eq 11 2 t q (by omega)
    rw [hpow, ← Nat.add_mod_mod] at hmod
    have hdvd : q ∣ 2 ^ t + 3 := Nat.dvd_of_mod_eq_zero (by simpa [Nat.add_mod] using hmod)
    have hle : 2 ^ min t 20 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (Nat.min_le_left t 20)
    exact Nat.not_prime_of_dvd_of_lt hdvd hq1 (by omega) hE

end OMA.P_oeis_a281312_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a281312_R1_H1_R1.H1 :=
  OMA.P_oeis_a281312_R1_H1_R1_H1.h1
