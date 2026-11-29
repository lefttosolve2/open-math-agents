import OMAReductions.R_oeis_a067523_R1
-- Every admissible digit sum 2 <= s <= 200 is the digit sum of a prime.
--
-- For each s a prime p is chosen so that p - 1 is a product of primes below 5041, and
-- primality is certified by the Lucas test (Mathlib `lucas_primality`) with base a: the
-- kernel checks the factorisation of p - 1, the small prime factors (one gcd against a
-- factorial each), the modular powers (binary exponentiation `mpow`), and the digit sum.

namespace A067523Cert

def fct : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * fct n

theorem dvd_fct : ∀ (m q : ℕ), 0 < q → q ≤ m → q ∣ fct m
  | 0, q, h0, h => by omega
  | m+1, q, h0, h => by
    rcases Nat.lt_or_ge q (m+1) with h1 | h1
    · exact Dvd.dvd.mul_left (dvd_fct m q h0 (by omega)) _
    · have : q = m+1 := by omega
      subst this
      exact Dvd.intro _ rfl

theorem prime_of_gcd (p B : ℕ) (h1 : 1 < p) (h2 : p < B*B) (h3 : Nat.gcd p (fct (B-1)) = 1) :
    p.Prime := by
  by_contra hnp
  have hq : (p.minFac).Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    nlinarith [this]
  have hlt : p.minFac < B := by
    by_contra hge
    have : B * B ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd : p.minFac ∣ Nat.gcd p (fct (B-1)) :=
    Nat.dvd_gcd (Nat.minFac_dvd p) (dvd_fct _ _ hq.pos (by omega))
  rw [h3] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

theorem blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  rw [Nat.blt_eq]

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

def small (p : ℕ) : Bool :=
  Nat.blt p 5041 && (Nat.beq p 2 || (Nat.blt 1 p && ((Nat.blt p 9 && Nat.beq (Nat.gcd p (fct 2)) 1) ||
    (Nat.blt p 81 && Nat.beq (Nat.gcd p (fct 8)) 1) || Nat.beq (Nat.gcd p (fct 70)) 1)))

theorem small_sound (p : ℕ) (h : small p = true) : p.Prime := by
  unfold small at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, blt_iff, beq_iff] at h
  obtain ⟨hp, h⟩ := h
  rcases h with h | ⟨h1, (⟨h9, hg⟩ | ⟨h81, hg⟩) | hg⟩
  · subst h; exact Nat.prime_two
  · exact prime_of_gcd p 3 h1 (by omega) hg
  · exact prime_of_gcd p 9 h1 (by omega) hg
  · exact prime_of_gcd p 71 h1 (by omega) hg

def mpow (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, e =>
    bif Nat.beq e 0 then 1
    else bif Nat.beq (e % 2) 1 then mpow a p f (e/2) * mpow a p f (e/2) % p * a % p
    else mpow a p f (e/2) * mpow a p f (e/2) % p

theorem mpow_spec (a p : ℕ) (hp : 1 < p) : ∀ (f e : ℕ), e < 2^f → mpow a p f e = a^e % p
  | 0, e, h => by
    have : e = 0 := by simpa using h
    subst this
    simp [mpow, Nat.mod_eq_of_lt hp]
  | f+1, e, h => by
    unfold mpow
    cases h0 : Nat.beq e 0 with
    | true =>
      have : e = 0 := (beq_iff _ _).mp h0
      subst this
      simp [Nat.mod_eq_of_lt hp]
    | false =>
      have ih := mpow_spec a p hp f (e/2) (by rw [pow_succ] at h; omega)
      rw [cond_false, ih]
      cases h1 : Nat.beq (e % 2) 1 with
      | true =>
        have hodd : e % 2 = 1 := (beq_iff _ _).mp h1
        have he : e = e/2 + e/2 + 1 := by omega
        rw [cond_true]
        conv_rhs => rw [he, pow_succ, pow_add]
        simp [Nat.mul_mod, Nat.mod_mod]
      | false =>
        have hev : e % 2 ≠ 1 := fun hh => by
          rw [(beq_iff _ _).mpr hh] at h1; exact Bool.noConfusion h1
        have he : e = e/2 + e/2 := by omega
        rw [cond_false]
        conv_rhs => rw [he, pow_add]
        simp [Nat.mul_mod, Nat.mod_mod]

def dsum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => bif Nat.beq n 0 then 0 else n % 10 + dsum f (n/10)

theorem dsum_spec : ∀ (f n : ℕ), n < 10^f → dsum f n = (Nat.digits 10 n).sum
  | 0, n, h => by
    have : n = 0 := by simpa using h
    subst this
    simp [dsum]
  | f+1, n, h => by
    unfold dsum
    cases h0 : Nat.beq n 0 with
    | true =>
      have : n = 0 := (beq_iff _ _).mp h0
      subst this
      simp
    | false =>
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h1 | h1
        · rw [(beq_iff _ _).mpr h1] at h0; exact Bool.noConfusion h0
        · exact h1
      rw [cond_false, Nat.digits_def' (by norm_num) hn, List.sum_cons,
        dsum_spec f (n/10) (by rw [pow_succ] at h; omega)]

def chk (s p a : ℕ) (L : List ℕ) : Bool :=
  Nat.blt 1 p && (Nat.blt p (2^200) && (Nat.blt p (10^60) && (Nat.beq (dsum 60 p) s &&
    (Nat.beq (L.prod) (p-1) && (L.all small && (Nat.beq (mpow a p 200 (p-1)) 1 &&
      L.all (fun q => !(Nat.beq (mpow a p 200 ((p-1)/q)) 1))))))))

theorem of_chk {s p a : ℕ} {L : List ℕ} (h : chk s p a L = true) :
    p.Prime ∧ (Nat.digits 10 p).sum = s := by
  unfold chk at h
  simp only [Bool.and_eq_true, blt_iff, beq_iff, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h200, h60, hds, hprod, hsmall, hpow, hne⟩ := h
  refine ⟨?_, by rw [← dsum_spec 60 p h60]; exact hds⟩
  have hlt : p - 1 < 2^200 := by omega
  apply lucas_primality p (a : ZMod p)
  · rw [mpow_spec a p h1 200 _ hlt] at hpow
    have : ((a^(p-1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, hpow, Nat.mod_eq_of_lt h1]
    simpa using this
  · intro q hq hqd
    have hqL : q ∈ L := by
      rw [← hprod] at hqd
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
      have hrp : r.Prime := small_sound r (hsmall r hr)
      rw [(Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr]
      exact hr
    have hq' := hne q hqL
    have hlt' : (p-1)/q < 2^200 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    rw [mpow_spec a p h1 200 _ hlt'] at hq'
    intro hcon
    have h2 : ((a^((p-1)/q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hcon
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt h1] at h2
    rw [(beq_iff _ _).mpr h2] at hq'
    exact Bool.noConfusion hq'

theorem w2 : chk 2 11 2 [2, 5] = true := by decide +kernel
theorem w3 : chk 3 3 2 [2] = true := by decide +kernel
theorem w4 : chk 4 13 2 [2, 2, 3] = true := by decide +kernel
theorem w5 : chk 5 5 2 [2, 2] = true := by decide +kernel
theorem w7 : chk 7 7 3 [2, 3] = true := by decide +kernel
theorem w8 : chk 8 17 3 [2, 2, 2, 2] = true := by decide +kernel
theorem w10 : chk 10 19 2 [2, 3, 3] = true := by decide +kernel
theorem w11 : chk 11 29 2 [2, 2, 7] = true := by decide +kernel
theorem w13 : chk 13 67 2 [2, 3, 11] = true := by decide +kernel
theorem w14 : chk 14 59 2 [2, 29] = true := by decide +kernel
theorem w16 : chk 16 79 3 [2, 3, 13] = true := by decide +kernel
theorem w17 : chk 17 89 3 [2, 2, 2, 11] = true := by decide +kernel
theorem w19 : chk 19 199 3 [2, 3, 3, 11] = true := by decide +kernel
theorem w20 : chk 20 389 2 [2, 2, 97] = true := by decide +kernel
theorem w22 : chk 22 499 7 [2, 3, 83] = true := by decide +kernel
theorem w23 : chk 23 599 7 [2, 13, 23] = true := by decide +kernel
theorem w25 : chk 25 997 7 [2, 2, 3, 83] = true := by decide +kernel
theorem w26 : chk 26 1889 3 [2, 2, 2, 2, 2, 59] = true := by decide +kernel
theorem w28 : chk 28 1999 3 [2, 3, 3, 3, 37] = true := by decide +kernel
theorem w29 : chk 29 2999 17 [2, 1499] = true := by decide +kernel
theorem w31 : chk 31 16639123 2 [2, 3, 37, 241, 311] = true := by decide +kernel
theorem w32 : chk 32 139941203 2 [2, 353, 379, 523] = true := by decide +kernel
theorem w34 : chk 34 671731603 2 [2, 3, 421, 431, 617] = true := by decide +kernel
theorem w35 : chk 35 366282611 2 [2, 5, 37, 71, 73, 191] = true := by decide +kernel
theorem w37 : chk 37 183509731 11 [2, 3, 3, 5, 17, 277, 433] = true := by decide +kernel
theorem w38 : chk 38 36012930167 5 [2, 179, 409, 419, 587] = true := by decide +kernel
theorem w40 : chk 40 127825267 2 [2, 3, 103, 397, 521] = true := by decide +kernel
theorem w41 : chk 41 3507128483 2 [2, 11, 13, 89, 211, 653] = true := by decide +kernel
theorem w43 : chk 43 1165737319 6 [2, 3, 37, 127, 173, 239] = true := by decide +kernel
theorem w44 : chk 44 6209771903 5 [2, 89, 139, 419, 599] = true := by decide +kernel
theorem w46 : chk 46 29226610639 3 [2, 3, 3, 59, 131, 421, 499] = true := by decide +kernel
theorem w47 : chk 47 18265782323 2 [2, 107, 293, 523, 557] = true := by decide +kernel
theorem w49 : chk 49 2610831180883 7 [2, 3, 61, 167, 241, 421, 421] = true := by decide +kernel
theorem w50 : chk 50 12143474421539 2 [2, 97, 439, 463, 547, 563] = true := by decide +kernel
theorem w52 : chk 52 257785316143 5 [2, 3, 17, 19, 419, 523, 607] = true := by decide +kernel
theorem w53 : chk 53 109030949639 23 [2, 13, 71, 239, 421, 587] = true := by decide +kernel
theorem w55 : chk 55 26161228760707 2 [2, 3, 3, 13, 73, 109, 139, 271, 373] = true := by decide +kernel
theorem w56 : chk 56 1545756390803 2 [2, 13, 431, 491, 499, 563] = true := by decide +kernel
theorem w58 : chk 58 153432755069107 2 [2, 3, 47, 113, 127, 199, 317, 601] = true := by decide +kernel
theorem w59 : chk 59 25669860446003 2 [2, 199, 409, 431, 593, 617] = true := by decide +kernel
theorem w61 : chk 61 25141762890691 3 [2, 3, 5, 53, 257, 277, 389, 571] = true := by decide +kernel
theorem w62 : chk 62 17490990527243 2 [2, 229, 269, 461, 547, 563] = true := by decide +kernel
theorem w64 : chk 64 3342169500768523 2 [2, 3, 3, 97, 101, 167, 467, 487, 499] = true := by decide +kernel
theorem w65 : chk 65 7737077612142443 2 [2, 251, 359, 397, 401, 479, 563] = true := by decide +kernel
theorem w67 : chk 67 16479540221625319 3 [2, 3, 293, 337, 359, 389, 409, 487] = true := by decide +kernel
theorem w68 : chk 68 17945023257460319 11 [2, 41, 73, 107, 127, 593, 601, 619] = true := by decide +kernel
theorem w70 : chk 70 6593166283346143 3 [2, 3, 151, 223, 311, 439, 479, 499] = true := by decide +kernel
theorem w71 : chk 71 1249064643354947 2 [2, 11, 37, 173, 223, 271, 317, 463] = true := by decide +kernel
theorem w73 : chk 73 14916387302806663 3 [2, 3, 3, 179, 191, 293, 311, 461, 577] = true := by decide +kernel
theorem w74 : chk 74 836064080243464547 2 [2, 61, 293, 397, 409, 449, 541, 593] = true := by decide +kernel
theorem w76 : chk 76 527385243544009843 2 [2, 3, 97, 113, 149, 409, 419, 509, 617] = true := by decide +kernel
theorem w77 : chk 77 8922169520440564019 2 [2, 43, 47, 193, 241, 389, 419, 491, 593] = true := by decide +kernel
theorem w79 : chk 79 165939090834234607 7 [2, 3, 7, 41, 79, 131, 193, 257, 347, 541] = true := by decide +kernel
theorem w80 : chk 80 21536166280059875303 5 [2, 31, 73, 227, 293, 383, 449, 643, 647] = true := by decide +kernel
theorem w82 : chk 82 13226460859070750719 12 [2, 3, 3, 7, 41, 233, 263, 293, 433, 509, 647] = true := by decide +kernel
theorem w83 : chk 83 69737400801070532759 11 [2, 37, 97, 131, 137, 163, 179, 193, 251, 383] = true := by decide +kernel
theorem w85 : chk 85 33487464420313607983 6 [2, 3, 17, 157, 179, 311, 353, 353, 487, 619] = true := by decide +kernel
theorem w86 : chk 86 72090553975823461703 7 [2, 13, 67, 131, 131, 157, 271, 281, 401, 503] = true := by decide +kernel
theorem w88 : chk 88 93285419640514398403 3 [2, 3, 7, 229, 331, 349, 433, 487, 631, 631] = true := by decide +kernel
theorem w89 : chk 89 19195711180163706779 2 [2, 41, 83, 197, 313, 389, 433, 443, 613] = true := by decide +kernel
theorem w91 : chk 91 177134850296455332691 2 [2, 3, 3, 5, 41, 43, 83, 113, 487, 593, 641, 643] = true := by decide +kernel
theorem w92 : chk 92 11724806568064740525407 5 [2, 43, 107, 173, 239, 317, 467, 523, 619, 643] = true := by decide +kernel
theorem w94 : chk 94 127467576554063098063 3 [2, 3, 17, 19, 71, 157, 199, 347, 401, 409, 521] = true := by decide +kernel
theorem w95 : chk 95 133905280656233533583039 7 [2, 7, 71, 137, 241, 263, 307, 307, 491, 523, 641] = true := by decide +kernel
theorem w97 : chk 97 25491632209696005814771 3 [2, 3, 5, 101, 163, 193, 199, 211, 233, 269, 307, 331] = true := by decide +kernel
theorem w98 : chk 98 234418712531445375655643 2 [2, 17, 41, 229, 257, 293, 293, 311, 337, 541, 587] = true := by decide +kernel
theorem w100 : chk 100 33501738941203864646269 2 [2, 2, 3, 3, 17, 17, 59, 67, 137, 229, 277, 331, 503, 563] = true := by decide +kernel
theorem w101 : chk 101 103505228968649923033607 5 [2, 13, 47, 73, 103, 251, 491, 499, 541, 547, 619] = true := by decide +kernel
theorem w103 : chk 103 37831030936726273389463 3 [2, 3, 11, 179, 277, 281, 439, 491, 503, 613, 619] = true := by decide +kernel
theorem w104 : chk 104 1181493354703779534162227 2 [2, 13, 97, 101, 101, 127, 131, 193, 251, 307, 313, 593] = true := by decide +kernel
theorem w106 : chk 106 1974402390449861572484023 6 [2, 3, 23, 61, 71, 223, 443, 461, 509, 521, 523, 523] = true := by decide +kernel
theorem w107 : chk 107 2289106566191210496846047 5 [2, 79, 139, 157, 181, 211, 313, 409, 499, 503, 541] = true := by decide +kernel
theorem w109 : chk 109 3342990816441658791515107 2 [2, 3, 3, 7, 11, 13, 37, 47, 103, 151, 269, 293, 317, 463, 593] = true := by decide +kernel
theorem w110 : chk 110 19327842025740585346807631 7 [2, 5, 7, 43, 71, 139, 151, 199, 293, 409, 487, 563, 659] = true := by decide +kernel
theorem w112 : chk 112 6878964976425380061704011 2 [2, 3, 5, 181, 241, 251, 421, 467, 521, 557, 557, 659] = true := by decide +kernel
theorem w113 : chk 113 42736951643606326565158703 5 [2, 23, 43, 61, 229, 269, 293, 317, 379, 463, 587, 601] = true := by decide +kernel
theorem w115 : chk 115 27915349307440893315053767 3 [2, 3, 43, 59, 79, 101, 101, 257, 263, 347, 367, 463, 571] = true := by decide +kernel
theorem w116 : chk 116 3285211792016056561347446963 2 [2, 71, 109, 179, 229, 269, 353, 509, 523, 569, 599, 601] = true := by decide +kernel
theorem w118 : chk 118 1355935413141267974408814319 3 [2, 3, 3, 47, 103, 109, 157, 193, 317, 331, 347, 401, 523, 617] = true := by decide +kernel
theorem w119 : chk 119 391196602237158806819056247 5 [2, 47, 101, 149, 181, 241, 281, 313, 467, 487, 557, 569] = true := by decide +kernel
theorem w121 : chk 121 9406007720664243845194773247 5 [2, 3, 19, 23, 37, 53, 101, 191, 211, 211, 223, 239, 307, 349, 373] = true := by decide +kernel
theorem w122 : chk 122 54632405830260726454924994261 3 [2, 2, 5, 19, 61, 97, 109, 137, 257, 257, 331, 383, 547, 563, 631] = true := by decide +kernel
theorem w124 : chk 124 16550564481838606079003069527 3 [2, 3, 43, 151, 227, 313, 367, 431, 461, 463, 467, 601, 631] = true := by decide +kernel
theorem w125 : chk 125 3731827084008508899345481037 2 [2, 2, 37, 53, 173, 269, 283, 509, 563, 569, 577, 599, 641] = true := by decide +kernel
theorem w127 : chk 127 1037398090039281016627465123579 2 [2, 3, 3, 17, 149, 157, 223, 239, 239, 397, 421, 439, 443, 571, 613] = true := by decide +kernel
theorem w128 : chk 128 332126515074393746882868321803 5 [2, 19, 53, 61, 101, 109, 113, 199, 373, 421, 461, 499, 503, 601] = true := by decide +kernel
theorem w130 : chk 130 718814863200317244889711794133 2 [2, 2, 3, 23, 43, 59, 83, 103, 193, 257, 263, 317, 359, 379, 457, 467] = true := by decide +kernel
theorem w131 : chk 131 567127886327403403776422666063 5 [2, 19, 43, 67, 113, 127, 251, 257, 277, 389, 401, 431, 487, 617] = true := by decide +kernel
theorem w133 : chk 133 294525312478374082912593256357 2 [2, 2, 3, 79, 233, 307, 367, 461, 463, 491, 503, 577, 607, 641] = true := by decide +kernel
theorem w134 : chk 134 5971864327725658215051331611749 2 [2, 2, 149, 197, 199, 293, 313, 313, 317, 397, 439, 463, 587, 593] = true := by decide +kernel
theorem w136 : chk 136 4183157630929831387816025755423 3 [2, 3, 3, 331, 347, 389, 421, 439, 487, 503, 521, 569, 599, 647] = true := by decide +kernel
theorem w137 : chk 137 201254303451350805816975761577179 2 [2, 19, 29, 71, 73, 181, 223, 269, 277, 331, 347, 503, 569, 593, 601] = true := by decide +kernel
theorem w139 : chk 139 107624514491680296111544476679063 5 [2, 3, 31, 41, 61, 79, 113, 113, 149, 223, 227, 409, 431, 439, 613, 641] = true := by decide +kernel
theorem w140 : chk 140 331510496449334765575830543422519 7 [2, 23, 59, 131, 139, 151, 163, 167, 179, 257, 389, 409, 577, 601, 643] = true := by decide +kernel
theorem w142 : chk 142 13047637317881613376296990410539 10 [2, 3, 53, 97, 211, 401, 439, 439, 457, 463, 487, 607, 641, 647] = true := by decide +kernel
theorem w143 : chk 143 625686877883022441909067341540143 5 [2, 13, 31, 73, 173, 197, 263, 281, 311, 353, 449, 487, 523, 523, 643] = true := by decide +kernel
theorem w145 : chk 145 374892851482937270810200497445309 2 [2, 2, 3, 3, 29, 41, 43, 73, 173, 199, 199, 227, 239, 241, 283, 311, 547, 647] = true := by decide +kernel
theorem w146 : chk 146 203944520331955567462762937166383 5 [2, 13, 73, 83, 107, 157, 163, 163, 227, 311, 379, 443, 613, 617, 647] = true := by decide +kernel
theorem w148 : chk 148 24046174567064778186033636724200847 3 [2, 3, 43, 53, 107, 193, 227, 239, 271, 367, 397, 409, 499, 503, 593, 653] = true := by decide +kernel
theorem w149 : chk 149 4277270070157891138748026961817119 7 [2, 19, 37, 61, 83, 113, 151, 167, 167, 191, 229, 313, 491, 557, 563, 599] = true := by decide +kernel
theorem w151 : chk 151 6880990722396119754227115015913963 2 [2, 3, 19, 43, 73, 97, 101, 103, 113, 137, 229, 263, 283, 431, 467, 599, 599] = true := by decide +kernel
theorem w152 : chk 152 1106038413847515795525181937459447 5 [2, 43, 59, 73, 73, 103, 107, 109, 157, 191, 233, 239, 251, 307, 409, 647] = true := by decide +kernel
theorem w154 : chk 154 103462461144903845574534905854449607 3 [2, 3, 3, 47, 137, 139, 163, 173, 227, 257, 383, 389, 409, 421, 467, 499, 653] = true := by decide +kernel
theorem w155 : chk 155 3271064793763511638100139084958093247 5 [2, 7, 149, 179, 191, 193, 257, 317, 373, 433, 439, 443, 449, 569, 593, 613] = true := by decide +kernel
theorem w157 : chk 157 412064763115907737537256725411843867 5 [2, 3, 11, 79, 89, 157, 167, 181, 239, 263, 293, 359, 389, 439, 503, 571, 577] = true := by decide +kernel
theorem w158 : chk 158 9718040589820116350664275343485408471 7 [2, 5, 19, 89, 101, 163, 197, 227, 281, 367, 373, 409, 449, 523, 587, 593, 607] = true := by decide +kernel
theorem w160 : chk 160 4976344331266783102051753640884824619 10 [2, 3, 67, 89, 97, 173, 173, 191, 251, 283, 347, 373, 379, 479, 503, 509, 587] = true := by decide +kernel
theorem w161 : chk 161 4327410657966331516050849478448111783 5 [2, 53, 53, 71, 211, 269, 283, 293, 293, 307, 439, 461, 563, 587, 619, 619] = true := by decide +kernel
theorem w163 : chk 163 6937470953107962509019393351251650891 2 [2, 3, 3, 5, 7, 97, 107, 107, 157, 173, 223, 233, 307, 463, 479, 499, 571, 587, 617] = true := by decide +kernel
theorem w164 : chk 164 42146539046756828637680300251862801459 2 [2, 31, 73, 97, 107, 139, 179, 227, 269, 307, 311, 313, 383, 409, 431, 487, 601] = true := by decide +kernel
theorem w166 : chk 166 1347135498523794297326015531393968333 2 [2, 2, 3, 13, 13, 47, 73, 89, 89, 139, 163, 173, 241, 347, 541, 587, 587, 607, 659] = true := by decide +kernel
theorem w167 : chk 167 12135365829443988433423636219470215579 2 [2, 17, 41, 53, 61, 107, 131, 257, 281, 353, 383, 449, 487, 487, 523, 541, 653] = true := by decide +kernel
theorem w169 : chk 169 3554755400976608604208361060994231570199 3 [2, 3, 67, 139, 163, 173, 181, 181, 251, 269, 271, 313, 349, 449, 457, 503, 541, 617] = true := by decide +kernel
theorem w170 : chk 170 184366251096882071903327157411112898687 5 [2, 59, 67, 71, 127, 139, 181, 193, 239, 353, 367, 373, 457, 491, 547, 607, 619] = true := by decide +kernel
theorem w172 : chk 172 313589575070610275205485612683942615687 6 [2, 3, 3, 31, 37, 71, 103, 163, 197, 229, 257, 269, 271, 383, 431, 487, 521, 593, 607] = true := by decide +kernel
theorem w173 : chk 173 110907561345129832247537506858524687149 2 [2, 2, 23, 29, 151, 173, 173, 191, 233, 277, 283, 307, 331, 421, 431, 479, 487, 613] = true := by decide +kernel
theorem w175 : chk 175 458634961395122844139809031278819442903 5 [2, 3, 31, 59, 89, 97, 107, 241, 241, 293, 347, 359, 457, 487, 521, 521, 541, 653] = true := by decide +kernel
theorem w176 : chk 176 1910531364616503748839498627051824263367 5 [2, 19, 19, 31, 37, 59, 67, 79, 101, 179, 313, 317, 337, 353, 431, 463, 479, 587, 617] = true := by decide +kernel
theorem w178 : chk 178 7103590517230828761839487642968139305431 7 [2, 3, 5, 29, 59, 109, 151, 167, 191, 227, 277, 337, 389, 389, 569, 571, 599, 641, 659] = true := by decide +kernel
theorem w179 : chk 179 5116029114096779008317477639319905309467 2 [2, 7, 7, 13, 23, 101, 107, 191, 199, 257, 281, 421, 439, 463, 479, 563, 619, 631, 653] = true := by decide +kernel
theorem w181 : chk 181 3208028518741546679134355028003569746516903 3 [2, 3, 3, 7, 139, 167, 229, 233, 241, 281, 313, 349, 379, 379, 421, 479, 509, 557, 563, 601] = true := by decide +kernel
theorem w182 : chk 182 57553003229364577025241788897831456618231 14 [2, 5, 7, 43, 79, 83, 97, 109, 337, 379, 389, 421, 443, 467, 503, 523, 563, 653, 659] = true := by decide +kernel
theorem w184 : chk 184 13409109928271897160769602804347045903983 5 [2, 3, 7, 7, 29, 107, 191, 193, 293, 311, 353, 421, 563, 571, 577, 601, 631, 641, 653] = true := by decide +kernel
theorem w185 : chk 185 223396005062951147896189352889702569441123 5 [2, 13, 17, 41, 61, 61, 67, 71, 109, 109, 223, 227, 241, 251, 367, 463, 541, 547, 617, 617] = true := by decide +kernel
theorem w187 : chk 187 114707337700386355973653099583946027144463 3 [2, 3, 23, 41, 71, 71, 101, 107, 113, 131, 157, 227, 277, 331, 347, 379, 433, 439, 467, 659] = true := by decide +kernel
theorem w188 : chk 188 212408747448127801861796245963194085312559 7 [2, 23, 23, 53, 67, 71, 83, 89, 89, 107, 179, 193, 199, 223, 269, 317, 419, 557, 577, 643] = true := by decide +kernel
theorem w190 : chk 190 116810461886819005849102921084197162882905803 5 [2, 3, 3, 7, 13, 31, 101, 127, 139, 181, 197, 199, 337, 347, 397, 401, 401, 443, 449, 461, 491, 541] = true := by decide +kernel
theorem w191 : chk 191 1748051208032944666474656641853665832895211 2 [2, 5, 7, 13, 19, 31, 89, 97, 103, 107, 239, 281, 283, 311, 349, 431, 467, 479, 509, 571, 593] = true := by decide +kernel
theorem w193 : chk 193 29296879973269542113534624115009014820358891 10 [2, 3, 5, 41, 47, 47, 53, 61, 73, 79, 137, 151, 193, 227, 233, 271, 283, 373, 431, 599, 601, 617] = true := by decide +kernel
theorem w194 : chk 194 94076701298437603823151061459853091553693349 2 [2, 2, 19, 53, 89, 103, 197, 251, 293, 307, 311, 311, 317, 443, 521, 547, 569, 631, 641, 643] = true := by decide +kernel
theorem w196 : chk 196 17661127955705769488941068551327250302673571 2 [2, 3, 5, 19, 29, 29, 53, 59, 59, 227, 449, 457, 461, 467, 499, 503, 557, 569, 617, 631, 643] = true := by decide +kernel
theorem w197 : chk 197 50656380086515003453027756482490939280158979 2 [2, 11, 37, 59, 59, 113, 131, 151, 199, 223, 251, 271, 277, 347, 389, 499, 577, 599, 641, 641] = true := by decide +kernel
theorem w199 : chk 199 11614276505069503155908099344046563889941200259 2 [2, 3, 3, 7, 19, 103, 167, 199, 199, 223, 233, 269, 271, 317, 359, 439, 521, 547, 563, 601, 607, 643] = true := by decide +kernel
theorem w200 : chk 200 803480391833938562805414075926494459460117741 2 [2, 2, 5, 17, 43, 43, 59, 67, 101, 101, 109, 157, 157, 173, 173, 197, 317, 367, 389, 439, 443, 463, 491] = true := by decide +kernel

end A067523Cert

open A067523Cert in
theorem OMA.solution : OMA.R_oeis_a067523_R1.H1 := by
  intro s h2 h200 hadm
  interval_cases s
  · exact ⟨11, of_chk w2⟩
  · exact ⟨3, of_chk w3⟩
  · exact ⟨13, of_chk w4⟩
  · exact ⟨5, of_chk w5⟩
  · omega
  · exact ⟨7, of_chk w7⟩
  · exact ⟨17, of_chk w8⟩
  · omega
  · exact ⟨19, of_chk w10⟩
  · exact ⟨29, of_chk w11⟩
  · omega
  · exact ⟨67, of_chk w13⟩
  · exact ⟨59, of_chk w14⟩
  · omega
  · exact ⟨79, of_chk w16⟩
  · exact ⟨89, of_chk w17⟩
  · omega
  · exact ⟨199, of_chk w19⟩
  · exact ⟨389, of_chk w20⟩
  · omega
  · exact ⟨499, of_chk w22⟩
  · exact ⟨599, of_chk w23⟩
  · omega
  · exact ⟨997, of_chk w25⟩
  · exact ⟨1889, of_chk w26⟩
  · omega
  · exact ⟨1999, of_chk w28⟩
  · exact ⟨2999, of_chk w29⟩
  · omega
  · exact ⟨16639123, of_chk w31⟩
  · exact ⟨139941203, of_chk w32⟩
  · omega
  · exact ⟨671731603, of_chk w34⟩
  · exact ⟨366282611, of_chk w35⟩
  · omega
  · exact ⟨183509731, of_chk w37⟩
  · exact ⟨36012930167, of_chk w38⟩
  · omega
  · exact ⟨127825267, of_chk w40⟩
  · exact ⟨3507128483, of_chk w41⟩
  · omega
  · exact ⟨1165737319, of_chk w43⟩
  · exact ⟨6209771903, of_chk w44⟩
  · omega
  · exact ⟨29226610639, of_chk w46⟩
  · exact ⟨18265782323, of_chk w47⟩
  · omega
  · exact ⟨2610831180883, of_chk w49⟩
  · exact ⟨12143474421539, of_chk w50⟩
  · omega
  · exact ⟨257785316143, of_chk w52⟩
  · exact ⟨109030949639, of_chk w53⟩
  · omega
  · exact ⟨26161228760707, of_chk w55⟩
  · exact ⟨1545756390803, of_chk w56⟩
  · omega
  · exact ⟨153432755069107, of_chk w58⟩
  · exact ⟨25669860446003, of_chk w59⟩
  · omega
  · exact ⟨25141762890691, of_chk w61⟩
  · exact ⟨17490990527243, of_chk w62⟩
  · omega
  · exact ⟨3342169500768523, of_chk w64⟩
  · exact ⟨7737077612142443, of_chk w65⟩
  · omega
  · exact ⟨16479540221625319, of_chk w67⟩
  · exact ⟨17945023257460319, of_chk w68⟩
  · omega
  · exact ⟨6593166283346143, of_chk w70⟩
  · exact ⟨1249064643354947, of_chk w71⟩
  · omega
  · exact ⟨14916387302806663, of_chk w73⟩
  · exact ⟨836064080243464547, of_chk w74⟩
  · omega
  · exact ⟨527385243544009843, of_chk w76⟩
  · exact ⟨8922169520440564019, of_chk w77⟩
  · omega
  · exact ⟨165939090834234607, of_chk w79⟩
  · exact ⟨21536166280059875303, of_chk w80⟩
  · omega
  · exact ⟨13226460859070750719, of_chk w82⟩
  · exact ⟨69737400801070532759, of_chk w83⟩
  · omega
  · exact ⟨33487464420313607983, of_chk w85⟩
  · exact ⟨72090553975823461703, of_chk w86⟩
  · omega
  · exact ⟨93285419640514398403, of_chk w88⟩
  · exact ⟨19195711180163706779, of_chk w89⟩
  · omega
  · exact ⟨177134850296455332691, of_chk w91⟩
  · exact ⟨11724806568064740525407, of_chk w92⟩
  · omega
  · exact ⟨127467576554063098063, of_chk w94⟩
  · exact ⟨133905280656233533583039, of_chk w95⟩
  · omega
  · exact ⟨25491632209696005814771, of_chk w97⟩
  · exact ⟨234418712531445375655643, of_chk w98⟩
  · omega
  · exact ⟨33501738941203864646269, of_chk w100⟩
  · exact ⟨103505228968649923033607, of_chk w101⟩
  · omega
  · exact ⟨37831030936726273389463, of_chk w103⟩
  · exact ⟨1181493354703779534162227, of_chk w104⟩
  · omega
  · exact ⟨1974402390449861572484023, of_chk w106⟩
  · exact ⟨2289106566191210496846047, of_chk w107⟩
  · omega
  · exact ⟨3342990816441658791515107, of_chk w109⟩
  · exact ⟨19327842025740585346807631, of_chk w110⟩
  · omega
  · exact ⟨6878964976425380061704011, of_chk w112⟩
  · exact ⟨42736951643606326565158703, of_chk w113⟩
  · omega
  · exact ⟨27915349307440893315053767, of_chk w115⟩
  · exact ⟨3285211792016056561347446963, of_chk w116⟩
  · omega
  · exact ⟨1355935413141267974408814319, of_chk w118⟩
  · exact ⟨391196602237158806819056247, of_chk w119⟩
  · omega
  · exact ⟨9406007720664243845194773247, of_chk w121⟩
  · exact ⟨54632405830260726454924994261, of_chk w122⟩
  · omega
  · exact ⟨16550564481838606079003069527, of_chk w124⟩
  · exact ⟨3731827084008508899345481037, of_chk w125⟩
  · omega
  · exact ⟨1037398090039281016627465123579, of_chk w127⟩
  · exact ⟨332126515074393746882868321803, of_chk w128⟩
  · omega
  · exact ⟨718814863200317244889711794133, of_chk w130⟩
  · exact ⟨567127886327403403776422666063, of_chk w131⟩
  · omega
  · exact ⟨294525312478374082912593256357, of_chk w133⟩
  · exact ⟨5971864327725658215051331611749, of_chk w134⟩
  · omega
  · exact ⟨4183157630929831387816025755423, of_chk w136⟩
  · exact ⟨201254303451350805816975761577179, of_chk w137⟩
  · omega
  · exact ⟨107624514491680296111544476679063, of_chk w139⟩
  · exact ⟨331510496449334765575830543422519, of_chk w140⟩
  · omega
  · exact ⟨13047637317881613376296990410539, of_chk w142⟩
  · exact ⟨625686877883022441909067341540143, of_chk w143⟩
  · omega
  · exact ⟨374892851482937270810200497445309, of_chk w145⟩
  · exact ⟨203944520331955567462762937166383, of_chk w146⟩
  · omega
  · exact ⟨24046174567064778186033636724200847, of_chk w148⟩
  · exact ⟨4277270070157891138748026961817119, of_chk w149⟩
  · omega
  · exact ⟨6880990722396119754227115015913963, of_chk w151⟩
  · exact ⟨1106038413847515795525181937459447, of_chk w152⟩
  · omega
  · exact ⟨103462461144903845574534905854449607, of_chk w154⟩
  · exact ⟨3271064793763511638100139084958093247, of_chk w155⟩
  · omega
  · exact ⟨412064763115907737537256725411843867, of_chk w157⟩
  · exact ⟨9718040589820116350664275343485408471, of_chk w158⟩
  · omega
  · exact ⟨4976344331266783102051753640884824619, of_chk w160⟩
  · exact ⟨4327410657966331516050849478448111783, of_chk w161⟩
  · omega
  · exact ⟨6937470953107962509019393351251650891, of_chk w163⟩
  · exact ⟨42146539046756828637680300251862801459, of_chk w164⟩
  · omega
  · exact ⟨1347135498523794297326015531393968333, of_chk w166⟩
  · exact ⟨12135365829443988433423636219470215579, of_chk w167⟩
  · omega
  · exact ⟨3554755400976608604208361060994231570199, of_chk w169⟩
  · exact ⟨184366251096882071903327157411112898687, of_chk w170⟩
  · omega
  · exact ⟨313589575070610275205485612683942615687, of_chk w172⟩
  · exact ⟨110907561345129832247537506858524687149, of_chk w173⟩
  · omega
  · exact ⟨458634961395122844139809031278819442903, of_chk w175⟩
  · exact ⟨1910531364616503748839498627051824263367, of_chk w176⟩
  · omega
  · exact ⟨7103590517230828761839487642968139305431, of_chk w178⟩
  · exact ⟨5116029114096779008317477639319905309467, of_chk w179⟩
  · omega
  · exact ⟨3208028518741546679134355028003569746516903, of_chk w181⟩
  · exact ⟨57553003229364577025241788897831456618231, of_chk w182⟩
  · omega
  · exact ⟨13409109928271897160769602804347045903983, of_chk w184⟩
  · exact ⟨223396005062951147896189352889702569441123, of_chk w185⟩
  · omega
  · exact ⟨114707337700386355973653099583946027144463, of_chk w187⟩
  · exact ⟨212408747448127801861796245963194085312559, of_chk w188⟩
  · omega
  · exact ⟨116810461886819005849102921084197162882905803, of_chk w190⟩
  · exact ⟨1748051208032944666474656641853665832895211, of_chk w191⟩
  · omega
  · exact ⟨29296879973269542113534624115009014820358891, of_chk w193⟩
  · exact ⟨94076701298437603823151061459853091553693349, of_chk w194⟩
  · omega
  · exact ⟨17661127955705769488941068551327250302673571, of_chk w196⟩
  · exact ⟨50656380086515003453027756482490939280158979, of_chk w197⟩
  · omega
  · exact ⟨11614276505069503155908099344046563889941200259, of_chk w199⟩
  · exact ⟨803480391833938562805414075926494459460117741, of_chk w200⟩
