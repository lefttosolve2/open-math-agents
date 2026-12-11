import OMAReductions.R_oeis_a354532_R1_H2_R1

-- Credit: @manolosake

/- We use power residues to turn a putative smooth factorization into
   linear congruences on the exponents. All finite tables are checked
   by the kernel. -/

private lemma cyclePower {x m s : ℕ} (h : x^s ≡ 1 [MOD m]) (n : ℕ) :
    x^n ≡ x^(n%s) [MOD m] := by
  calc
    _ = x^(s*(n/s)+n%s) := by rw [Nat.div_add_mod]
    _ = (x^s)^(n/s) * x^(n%s) := by rw [pow_add, pow_mul]
    _ ≡ 1^(n/s) * x^(n%s) [MOD m] := (h.pow _).mul_right _
    _ = _ := by simp

private lemma smallPeriod {m s : ℕ} (h : (2:ℕ)^(10*s) ≡ 1 [MOD m]) (t : ℕ) :
    2^(10*t+6)+29 ≡ 2^(10*(t%s)+6)+29 [MOD m] := by
  rw [pow_mul] at h
  rw [pow_add, pow_add (2:ℕ) (10*(t%s)), pow_mul, pow_mul]
  exact ((cyclePower h t).mul_right _).add_right _

private lemma possibleFactors (t q : ℕ) (hp : q.Prime) (hq : q ≤ 31)
    (hd : q ∣ 2^(10*t+6)+29) : q = 3 ∨ q = 5 ∨ q = 13 ∨ q = 19 ∨ q = 31 := by
  have primes : ∀ i : Fin 32, i.val.Prime →
      i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨
      i.val = 13 ∨ i.val = 17 ∨ i.val = 19 ∨ i.val = 23 ∨ i.val = 29 ∨ i.val = 31 := by
    decide
  have casesQ := primes ⟨q, by omega⟩ hp
  change q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨
    q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 at casesQ
  have hh : q = 2 ∨ q = 7 ∨ q = 11 ∨ q = 17 ∨ q = 23 ∨ q = 29 ∨
      (q = 3 ∨ q = 5 ∨ q = 13 ∨ q = 19 ∨ q = 31) := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|h
  · rw [pow_add] at hd
    omega
  · have h := smallPeriod (m := 7) (s := 3) (by decide) t
    have tab : ∀ i : Fin 3, (2^(10*i.val+6)+29) % 7 ≠ 0 := by decide
    exact (tab ⟨t%3, Nat.mod_lt _ (by decide)⟩ (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))).elim
  · have h := smallPeriod (m := 11) (s := 1) (by decide) t
    have tab : ∀ i : Fin 1, (2^(10*i.val+6)+29) % 11 ≠ 0 := by decide
    exact (tab ⟨t%1, Nat.mod_lt _ (by decide)⟩ (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))).elim
  · have h := smallPeriod (m := 17) (s := 4) (by decide) t
    have tab : ∀ i : Fin 4, (2^(10*i.val+6)+29) % 17 ≠ 0 := by decide
    exact (tab ⟨t%4, Nat.mod_lt _ (by decide)⟩ (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))).elim
  · have h := smallPeriod (m := 23) (s := 11) (by decide) t
    have tab : ∀ i : Fin 11, (2^(10*i.val+6)+29) % 23 ≠ 0 := by decide
    exact (tab ⟨t%11, Nat.mod_lt _ (by decide)⟩ (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))).elim
  · have h := smallPeriod (m := 29) (s := 14) (by decide) t
    have tab : ∀ i : Fin 14, (2^(10*i.val+6)+29) % 29 ≠ 0 := by decide
    exact (tab ⟨t%14, Nat.mod_lt _ (by decide)⟩ (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))).elim
  · exact h

private lemma splitSmooth (n : ℕ) (hn : n ≠ 0)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q = 3 ∨ q = 5 ∨ q = 13 ∨ q = 19 ∨ q = 31) :
    ∃ a b c d e : ℕ, n = 3^a * 5^b * 13^c * 19^d * 31^e := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨0,0,0,0,0,by simp [h1]⟩
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨m, rfl⟩ := hd
    have hm : m ≠ 0 := by rintro rfl; simp at hn
    have lt : m < p*m := by nlinarith [hp.two_le, Nat.pos_of_ne_zero hm]
    obtain ⟨a,b,c,d,e,h⟩ := ih m lt hm fun q hq hdiv => hs q hq (dvd_mul_of_dvd_right hdiv p)
    have hex := hs p hp (dvd_mul_right p m)
    rw [h]
    rcases hex with rfl|rfl|rfl|rfl|rfl
    · exact ⟨a+1,b,c,d,e,by ring⟩
    · exact ⟨a,b+1,c,d,e,by ring⟩
    · exact ⟨a,b,c+1,d,e,by ring⟩
    · exact ⟨a,b,c,d+1,e,by ring⟩
    · exact ⟨a,b,c,d,e+1,by ring⟩

/-- Raise the product to the r-th power modulo m. Expressing the five
    residues as powers of a common g makes their exponents add. -/
private lemma readPower {n a b c d e : ℕ}
    (he : n = 3^a * 5^b * 13^c * 19^d * 31^e)
    (m g r s A B C D E : ℕ) (h : g^s ≡ 1 [MOD m])
    (h3 : 3^r ≡ g^A [MOD m]) (h5 : 5^r ≡ g^B [MOD m])
    (h13 : 13^r ≡ g^C [MOD m]) (h19 : 19^r ≡ g^D [MOD m])
    (h31 : 31^r ≡ g^E [MOD m]) :
    g^((A*a+B*b+C*c+D*d+E*e)%s) ≡ n^r [MOD m] := by
  apply (cyclePower h _).symm.trans
  rw [he, mul_pow, mul_pow, mul_pow, mul_pow]
  simp only [pow_add, pow_mul]
  simpa only [← pow_mul, Nat.mul_comm] using
    ((((h3.pow a).mul (h5.pow b)).mul (h13.pow c)).mul (h19.pow d)).mul (h31.pow e) |>.symm

private lemma useTable {t m g s r u L : ℕ}
    (h : g^(L%s) ≡ (2^(10*t+6)+29)^r [MOD m])
    (period : (2:ℕ)^(10*u) ≡ 1 [MOD m]) (hs : 0 < s) (hu : 0 < u)
    (f : ℕ → ℕ)
    (table : ∀ i : Fin s, ∀ j : Fin u,
      g^i.val ≡ (2^(10*j.val+6)+29)^r [MOD m] → i.val = f j.val) :
    L%s = f (t%u) :=
  table ⟨_, Nat.mod_lt L hs⟩ ⟨_, Nat.mod_lt t hu⟩ (h.trans ((smallPeriod period t).pow r))

set_option maxHeartbeats 2400000 in
private lemma obstruct (t a b c d e : ℕ) (ht : 0 < t) (ha : 1 ≤ a)
    (he : 2^(10*t+6)+29 = 3^a * 5^b * 13^c * 19^d * 31^e) : False := by
  -- The orders of 6 mod 7, 13 mod 17 and 11 mod 61 divide 2, 4 and 4.
  have h7 := useTable (u := 3)
    (readPower he 7 6 3 2 1 1 1 1 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))
    (by decide) (by decide) (by decide) (fun j => if j = 0 then 0 else 1) (by decide)
  have h17 := useTable (u := 4)
    (readPower he 17 13 4 4 1 1 0 2 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))
    (by decide) (by decide) (by decide)
    (fun j => if j = 0 then 2 else if j = 3 then 3 else 0) (by decide)
  have h61 := useTable (u := 6)
    (readPower he 61 11 15 4 2 2 0 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide))
    (by decide) (by decide) (by decide)
    (fun j => if j = 2 then 2 else if j = 5 then 3 else 1) (by decide)
  -- Squaring removes signs and places the odd residues in the subgroup
  -- generated by 25 modulo 256. The target is 29 modulo 256 since t > 0.
  have h256 : (3*a+b+15*c+23*d+8*e)%32 = 27 := by
    have h := readPower he 256 25 2 32 3 1 15 23 8 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have hp : 2^(10*t+6)+29 ≡ 29 [MOD 256] := by
      have hd : 256 ∣ 2^(10*t+6) := pow_dvd_pow 2 (show 8 ≤ 10*t+6 by omega)
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hd).add_right 29
    have tab : ∀ i : Fin 32, 25^i.val ≡ 29^2 [MOD 256] → i.val = 27 := by decide
    rw [one_mul] at h
    exact tab ⟨_, Nat.mod_lt _ (by decide)⟩ (h.trans (hp.pow 2))
  simp only [one_mul, zero_mul, add_zero] at h7 h17 h61
  -- The first and third tables, together with parity from the fourth,
  -- leave only these classes. In these classes 9 never divides the target.
  have step : t%6 = 0 ∨ t%6 = 2 ∨ t%6 = 3 := by
    split_ifs at h7 h61 <;> omega
  have a1 : a = 1 := by
    by_contra hne
    have hd : 9 ∣ 2^(10*t+6)+29 := by
      rw [he]
      have h9 : 9 ∣ 3^a := pow_dvd_pow 3 (show 2 ≤ a by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _) _) _
    have tab : ∀ i : Fin 3, 2^(10*i.val+6)+29 ≡ 0 [MOD 9] → i.val = 1 := by decide
    have h := tab ⟨t%3, by omega⟩ ((smallPeriod (m := 9) (s := 3) (by decide) t).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hd))
    change t%3 = 1 at h
    omega
  have b0 : t%2 = 0 → b = 0 := by
    intro ht2
    by_contra hb
    have hd : 5 ∣ 2^(10*t+6)+29 := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 hb) _) _) _) _
    have h := (smallPeriod (m := 5) (s := 2) (by decide) t).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hd)
    rw [ht2] at h
    exact absurd h (by decide)
  have c0 : c = 0 := by
    by_contra hc
    have hd : 13 ∣ 2^(10*t+6)+29 := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self 13 hc) _) _) _
    have tab : ∀ i : Fin 6, 2^(10*i.val+6)+29 ≡ 0 [MOD 13] → i.val = 4 := by decide
    have h := tab ⟨t%6, by omega⟩ ((smallPeriod (m := 13) (s := 6) (by decide) t).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hd))
    change t%6 = 4 at h
    omega
  have d0 : t%3 = 0 → d = 0 := by
    intro ht3
    by_contra hd
    have hdv : 19 ∣ 2^(10*t+6)+29 := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 19 hd) _) _
    have tab : ∀ i : Fin 9, 2^(10*i.val+6)+29 ≡ 0 [MOD 19] → i.val = 2 := by decide
    have h := tab ⟨t%9, by omega⟩ ((smallPeriod (m := 19) (s := 9) (by decide) t).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hdv))
    change t%9 = 2 at h
    omega
  split_ifs at h7 h17 h61 <;> omega

theorem OMA.solution : OMA.R_oeis_a354532_R1_H2_R1.H2 := by
  intro k hk h5 hk15 hs
  obtain ⟨t,ht,rfl⟩ : ∃ t : ℕ, 0 < t ∧ k = 10*t+5 := by
    obtain ⟨w,hw⟩ := hk
    exact ⟨k/10, by omega, by omega⟩
  change ∀ q : ℕ, q.Prime → q ∣ 2^(10*t+6)+29 → q ≤ 31 at hs
  have hd : 3 ∣ 2^(10*t+6)+29 := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply (smallPeriod (m := 3) (s := 1) (by decide) t).trans
    rw [Nat.mod_one]
    decide
  obtain ⟨m,hm⟩ := hd
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hm
    exact (by positivity : 0 < (2:ℕ)^(10*t+6)+29).ne' hm
  obtain ⟨a,b,c,d,e,h⟩ := splitSmooth m hm0 (by
    intro q hp hq
    have hdq : q ∣ 2^(10*t+6)+29 := hm.symm ▸ dvd_mul_of_dvd_right hq 3
    exact possibleFactors t q hp (hs q hp hdq) hdq)
  exfalso
  apply obstruct t (a+1) b c d e ht (by omega)
  rw [hm,h]
  ring
