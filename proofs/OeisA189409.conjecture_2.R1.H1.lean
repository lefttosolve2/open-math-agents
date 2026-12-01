import OMAReductions.R_OeisA189409_conjecture_2_R1
-- a(248) = (p_248#)^2 + 1 is prime, which serves every M <= 16.
--
-- The primorial is evaluated by a verified sweep over 0..1571 (count of primes and their
-- product, `sw_spec` and `kth_eq`). Since N - 1 = (p_248#)^2 is completely factored, the
-- Lucas test with base 14 certifies N: the kernel evaluates 14^(N-1) and 14^((N-1)/q)
-- modulo N for the 248 primes q with a verified square-and-multiply loop (`mp_spec`).

namespace A189409Cert
open Finset

def force {α : Sort u} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (m+1)) n

theorem force_eq {α : Sort u} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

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

theorem le_of_prime_dvd_fct : ∀ (m q : ℕ), q.Prime → q ∣ fct m → q ≤ m
  | 0, q, hq, h => by
    have := Nat.le_of_dvd Nat.one_pos h
    have := hq.two_le
    omega
  | m+1, q, hq, h => by
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact Nat.le_of_dvd (Nat.succ_pos m) h1
    · exact (le_of_prime_dvd_fct m q hq h1).trans (Nat.le_succ m)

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

def g (k j : ℕ) : Bool := Nat.beq (Nat.gcd k (fct j)) 1

theorem tier (k B : ℕ) (h1 : 1 < k) (hB : B ≤ k) (h : k < B*B) :
    g k (B-1) = true ↔ k.Prime := by
  unfold g
  rw [beq_iff]
  constructor
  · exact prime_of_gcd k B h1 h
  · intro hk
    apply (Nat.Prime.coprime_iff_not_dvd hk).mpr
    intro hd
    have := le_of_prime_dvd_fct _ _ hk hd
    omega

def isP (k : ℕ) : Bool :=
  bif Nat.blt k 3 then Nat.beq k 2
  else bif Nat.blt k 9 then g k 2
  else bif Nat.blt k 81 then g k 8
  else bif Nat.blt k 5041 then g k 70
  else g k 5040

theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases e : Nat.blt a b with
  | false => rfl
  | true => exact absurd ((blt_iff a b).mp e) h

theorem isP_iff (k : ℕ) (hk : k < 25000000) : isP k = true ↔ k.Prime := by
  unfold isP
  by_cases h3 : k < 3
  · rw [(blt_iff _ _).mpr h3, cond_true, beq_iff]
    constructor
    · rintro rfl; exact Nat.prime_two
    · intro hp; have := hp.two_le; omega
  rw [blt_false h3, cond_false]
  by_cases h9 : k < 9
  · rw [(blt_iff _ _).mpr h9, cond_true]
    exact tier k 3 (by omega) (by omega) (by omega)
  rw [blt_false h9, cond_false]
  by_cases h81 : k < 81
  · rw [(blt_iff _ _).mpr h81, cond_true]
    exact tier k 9 (by omega) (by omega) (by omega)
  rw [blt_false h81, cond_false]
  by_cases h5041 : k < 5041
  · rw [(blt_iff _ _).mpr h5041, cond_true]
    exact tier k 71 (by omega) (by omega) (by omega)
  rw [blt_false h5041, cond_false]
  exact tier k 5041 (by omega) (by omega) (by omega)


def F (N : ℕ) : ℕ := ∏ m ∈ (range N).filter Nat.Prime, m

theorem F_succ (N : ℕ) : F (N+1) = if N.Prime then F N * N else F N := by
  unfold F
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : N.Prime
  · rw [if_pos h, if_pos h, Finset.prod_insert (by simp), mul_comm]
  · rw [if_neg h, if_neg h]

theorem kth_eq : ∀ N, Nat.kthPrimorial (Nat.count Nat.Prime N) = F N
  | 0 => by simp [F, Nat.kthPrimorial_zero]
  | N+1 => by
    rw [Nat.count_succ, F_succ]
    by_cases h : N.Prime
    · rw [if_pos h, if_pos h, Nat.kthPrimorial_succ, kth_eq N, Nat.nth_count h]
    · rw [if_neg h, if_neg h, Nat.add_zero, kth_eq N]

def sw : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, pr, c', P' => Nat.beq c c' && Nat.beq pr P'
  | f+1, m, c, pr, c', P' =>
    bif isP m then
      force (c+1) fun c1 => force (pr*m) fun p1 => force (m+1) fun m1 => sw f m1 c1 p1 c' P'
    else force (m+1) fun m1 => sw f m1 c pr c' P'

theorem sw_spec : ∀ (f m c pr c' P' : ℕ), m + f ≤ 25000000 → sw f m c pr c' P' = true →
    c = Nat.count Nat.Prime m → pr = F m → c' = Nat.count Nat.Prime (m+f) ∧ P' = F (m+f)
  | 0, m, c, pr, c', P', _, h, hc, hp => by
    simp only [sw, Bool.and_eq_true, beq_iff] at h
    exact ⟨by rw [← h.1]; exact hc, by rw [← h.2]; exact hp⟩
  | f+1, m, c, pr, c', P', hb, h, hc, hp => by
    have e : m + (f+1) = m + 1 + f := by omega
    rw [e]
    unfold sw at h
    by_cases hm : m.Prime
    · rw [(isP_iff m (by omega)).mpr hm, cond_true] at h
      simp only [force_eq] at h
      refine sw_spec f (m+1) _ _ c' P' (by omega) h ?_ ?_
      · rw [Nat.count_succ, if_pos hm, hc]
      · rw [F_succ, if_pos hm, hp]
    · have hf : isP m = false := by
        cases e2 : isP m with
        | false => rfl
        | true => exact absurd ((isP_iff m (by omega)).mp e2) hm
      rw [hf, cond_false] at h
      simp only [force_eq] at h
      refine sw_spec f (m+1) _ _ c' P' (by omega) h ?_ ?_
      · rw [Nat.count_succ, if_neg hm, hc, Nat.add_zero]
      · rw [F_succ, if_neg hm, hp]

def PV : ℕ := 5019619443662325158940461897778893131365267259684742934965875403789407863980090822077583087433384869499961778819074322240261655016692139778621579192923896761113955923773476740429273797448944941286857907496134951125290964865956683767557870495663788292416125461383315576822589485753035010738515031199284340580793471640641045411573892054848567545139702438523853414750224590382781733462954908337582991307312114161337562602112481081958194620722653180040367156065341369035954698650545035878992796726982009699473452034401774905789838592790817779297796981564307517303664063136914514237133083198385307577556743390995445148619912015701434410880977030412087831235484350911670

def NV : ℕ := PV * PV + 1

def swOK : Bool := sw 1572 0 0 1 248 PV

set_option maxRecDepth 10000000 in
theorem swk : swOK = true := by decide +kernel

theorem kp248 : Nat.kthPrimorial 248 = PV := by
  have h := swk
  unfold swOK at h
  obtain ⟨h1, h2⟩ := sw_spec 1572 0 0 1 248 PV (by norm_num) h (by simp) (by simp [F])
  rw [h1, h2]
  exact kth_eq _

def mp (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f+1, e, b, acc =>
    bif Nat.beq e 0 then acc
    else force (bif Nat.beq (e % 2) 1 then acc * b % p else acc) fun acc' =>
      force (b * b % p) fun b' => force (e / 2) fun e' => mp p f e' b' acc'

theorem mp_spec (p : ℕ) : ∀ (f e b acc : ℕ), e < 2^f → mp p f e b acc % p = acc * b^e % p
  | 0, e, b, acc, h => by
    have : e = 0 := by simpa using h
    subst this
    simp [mp]
  | f+1, e, b, acc, h => by
    unfold mp
    cases h0 : Nat.beq e 0 with
    | true =>
      have : e = 0 := (beq_iff _ _).mp h0
      subst this
      simp
    | false =>
      rw [cond_false]
      simp only [force_eq]
      rw [mp_spec p f (e/2) _ _ (by rw [pow_succ] at h; omega)]
      have hb : (b * b % p) ^ (e/2) ≡ (b * b) ^ (e/2) [MOD p] := (Nat.mod_modEq _ _).pow _
      have hsq : (b * b) ^ (e/2) = b ^ (2 * (e/2)) := by rw [← pow_two, ← pow_mul]
      cases h1 : Nat.beq (e % 2) 1 with
      | true =>
        have hodd : e % 2 = 1 := (beq_iff _ _).mp h1
        rw [cond_true]
        have he : b ^ e = b * b ^ (2 * (e/2)) := by
          conv_lhs => rw [show e = 2 * (e/2) + 1 by omega]
          rw [pow_succ, mul_comm]
        have : acc * b % p * (b * b % p) ^ (e/2) ≡ acc * b ^ e [MOD p] := by
          rw [he, ← hsq, ← mul_assoc]
          exact ((Nat.mod_modEq _ _).mul hb)
        exact this
      | false =>
        have hev : e % 2 ≠ 1 := fun hh => by
          rw [(beq_iff _ _).mpr hh] at h1; exact Bool.noConfusion h1
        rw [cond_false]
        have he : b ^ e = b ^ (2 * (e/2)) := by
          conv_lhs => rw [show e = 2 * (e/2) by omega]
        have : acc * (b * b % p) ^ (e/2) ≡ acc * b ^ e [MOD p] := by
          rw [he, ← hsq]
          exact (Nat.ModEq.refl acc).mul hb
        exact this

def pm (e : ℕ) : ℕ := mp NV 4500 e 14 1 % NV

theorem pm_spec (e : ℕ) (h : e < 2^4500) : pm e = 14^e % NV := by
  unfold pm
  rw [mp_spec NV 4500 e 14 1 h, one_mul]

def pw (q : ℕ) : Bool :=
  Nat.blt q 25000000 && (isP q && !(Nat.beq (pm ((NV-1)/q)) 1))

def base : Bool :=
  Nat.blt 1 NV && (Nat.blt NV (2^4500) && Nat.beq (pm (NV-1)) 1)

set_option maxRecDepth 10000000 in
theorem baseOK : base = true := by decide +kernel

def ch0 : List ℕ := [2, 31, 73, 127, 179, 233, 283, 353, 419, 467, 547, 607, 661, 739, 811, 877, 947, 1019, 1087, 1153, 1229, 1297, 1381, 1453, 1523]
theorem tch0 : ch0.all pw = true := by decide +kernel
def ch1 : List ℕ := [3, 37, 79, 131, 181, 239, 293, 359, 421, 479, 557, 613, 673, 743, 821, 881, 953, 1021, 1091, 1163, 1231, 1301, 1399, 1459, 1531]
theorem tch1 : ch1.all pw = true := by decide +kernel
def ch2 : List ℕ := [5, 41, 83, 137, 191, 241, 307, 367, 431, 487, 563, 617, 677, 751, 823, 883, 967, 1031, 1093, 1171, 1237, 1303, 1409, 1471, 1543]
theorem tch2 : ch2.all pw = true := by decide +kernel
def ch3 : List ℕ := [7, 43, 89, 139, 193, 251, 311, 373, 433, 491, 569, 619, 683, 757, 827, 887, 971, 1033, 1097, 1181, 1249, 1307, 1423, 1481, 1549]
theorem tch3 : ch3.all pw = true := by decide +kernel
def ch4 : List ℕ := [11, 47, 97, 149, 197, 257, 313, 379, 439, 499, 571, 631, 691, 761, 829, 907, 977, 1039, 1103, 1187, 1259, 1319, 1427, 1483, 1553]
theorem tch4 : ch4.all pw = true := by decide +kernel
def ch5 : List ℕ := [13, 53, 101, 151, 199, 263, 317, 383, 443, 503, 577, 641, 701, 769, 839, 911, 983, 1049, 1109, 1193, 1277, 1321, 1429, 1487, 1559]
theorem tch5 : ch5.all pw = true := by decide +kernel
def ch6 : List ℕ := [17, 59, 103, 157, 211, 269, 331, 389, 449, 509, 587, 643, 709, 773, 853, 919, 991, 1051, 1117, 1201, 1279, 1327, 1433, 1489, 1567]
theorem tch6 : ch6.all pw = true := by decide +kernel
def ch7 : List ℕ := [19, 61, 107, 163, 223, 271, 337, 397, 457, 521, 593, 647, 719, 787, 857, 929, 997, 1061, 1123, 1213, 1283, 1361, 1439, 1493, 1571]
theorem tch7 : ch7.all pw = true := by decide +kernel
def ch8 : List ℕ := [23, 67, 109, 167, 227, 277, 347, 401, 461, 523, 599, 653, 727, 797, 859, 937, 1009, 1063, 1129, 1217, 1289, 1367, 1447, 1499]
theorem tch8 : ch8.all pw = true := by decide +kernel
def ch9 : List ℕ := [29, 71, 113, 173, 229, 281, 349, 409, 463, 541, 601, 659, 733, 809, 863, 941, 1013, 1069, 1151, 1223, 1291, 1373, 1451, 1511]
theorem tch9 : ch9.all pw = true := by decide +kernel

def allP : List ℕ := ch0 ++ (ch1 ++ (ch2 ++ (ch3 ++ (ch4 ++ (ch5 ++ (ch6 ++ (ch7 ++ (ch8 ++ (ch9)))))))))

def prodChk : Bool := Nat.beq allP.prod PV

theorem prodOK : prodChk = true := by decide +kernel

theorem all_pw (q : ℕ) (hq : q ∈ allP) : pw q = true := by
  unfold allP at hq
  simp only [List.mem_append] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h
  · exact (List.all_eq_true.mp tch0) q h
  · exact (List.all_eq_true.mp tch1) q h
  · exact (List.all_eq_true.mp tch2) q h
  · exact (List.all_eq_true.mp tch3) q h
  · exact (List.all_eq_true.mp tch4) q h
  · exact (List.all_eq_true.mp tch5) q h
  · exact (List.all_eq_true.mp tch6) q h
  · exact (List.all_eq_true.mp tch7) q h
  · exact (List.all_eq_true.mp tch8) q h
  · exact (List.all_eq_true.mp tch9) q h

theorem NV_prime : NV.Prime := by
  have hb := baseOK
  unfold base at hb
  simp only [Bool.and_eq_true, blt_iff, beq_iff] at hb
  obtain ⟨h1, h2, h3⟩ := hb
  have hlt : NV - 1 < 2^4500 := by omega
  have hN1 : NV - 1 = PV * PV := by unfold NV; omega
  apply lucas_primality NV ((14 : ℕ) : ZMod NV)
  · rw [pm_spec _ hlt] at h3
    have : ((14^(NV-1) : ℕ) : ZMod NV) = ((1 : ℕ) : ZMod NV) := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, h3, Nat.mod_eq_of_lt h1]
    rw [Nat.cast_pow, Nat.cast_one] at this
    exact this
  · intro q hq hqd
    rw [hN1] at hqd
    have hqP : q ∣ PV := by
      rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h <;> exact h
    have hprod : allP.prod = PV := by
      have hpk := prodOK
      unfold prodChk at hpk
      exact (beq_iff _ _).mp hpk
    have hqL : q ∈ allP := by
      rw [← hprod] at hqP
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hqP
      have hr' := all_pw r hr
      unfold pw at hr'
      simp only [Bool.and_eq_true, blt_iff] at hr'
      have hrp : r.Prime := (isP_iff r hr'.1).mp hr'.2.1
      rw [(Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr]
      exact hr
    have hq' := all_pw q hqL
    unfold pw at hq'
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq'
    have hne := hq'.2.2
    have hlt' : (NV-1)/q < 2^4500 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    intro hcon
    have h4 : ((14^((NV-1)/q) : ℕ) : ZMod NV) = ((1 : ℕ) : ZMod NV) := by
      rw [Nat.cast_pow, Nat.cast_one]
      exact hcon
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt h1] at h4
    have h5 := pm_spec ((NV-1)/q) hlt'
    rw [h4] at h5
    rw [(beq_iff _ _).mpr h5] at hne
    exact Bool.noConfusion hne

end A189409Cert

open A189409Cert in
theorem OMA.solution : OMA.R_OeisA189409_conjecture_2_R1.H1 := by
  intro M hM
  refine ⟨248, by omega, le_rfl, ?_⟩
  unfold OeisA189409.a
  rw [kp248]
  have e : PV ^ 2 + 1 = NV := by unfold NV; ring
  rw [e]
  exact NV_prime
