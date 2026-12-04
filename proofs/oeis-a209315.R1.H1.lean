import OMAReductions.R_oeis_a209315_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step oeis-a209315.R1.H1: hypothesis H1 of reduction oeis-a209315.R1
-- Credit: @green-notes

open Finset OMA.S_oeis_a209315

private def gSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => gSum p e + p ^ (e + 1)

private lemma gSum_eq_sum_range (p e : ℕ) :
    gSum p e = (Finset.range (e + 1)).sum (fun j => p ^ j) := by
  induction e with
  | zero => simp [gSum]
  | succ e ih => simp [gSum, Finset.sum_range_succ, ih]

private lemma geomSum_eq (p e : ℕ) (hp : 1 ≤ p) :
    (p - 1) * gSum p e + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [gSum]; omega
  | succ e ih =>
    change (p - 1) * (gSum p e + p ^ (e + 1)) + 1 = p ^ (e + 2)
    rw [Nat.mul_add]
    have h1 : (p - 1) * p ^ (e + 1) + p ^ (e + 1) = p ^ (e + 2) := by
      calc (p - 1) * p ^ (e + 1) + p ^ (e + 1)
          = (p - 1) * p ^ (e + 1) + 1 * p ^ (e + 1) := by rw [Nat.one_mul]
        _ = (p - 1 + 1) * p ^ (e + 1) := by rw [← Nat.add_mul]
        _ = p * p ^ (e + 1) := by rw [Nat.sub_add_cancel hp]
        _ = p ^ (e + 1) * p := Nat.mul_comm _ _
        _ = p ^ (e + 2) := (pow_succ p (e + 1)).symm
    omega

private lemma sum_divisors_mul_prime_pow {m p e : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ m) :
    ∑ d ∈ (m * p ^ e).divisors, d = (∑ d ∈ m.divisors, d) * gSum p e := by
  have hcop : Nat.Coprime m (p ^ e) := ((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right e
  have hmul := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
  simp only [ArithmeticFunction.sigma_apply, pow_one] at hmul
  rw [hmul, gSum_eq_sum_range]
  congr 1
  have hs := ArithmeticFunction.sigma_one_apply_prime_pow (i := e) hp
  simp only [ArithmeticFunction.sigma_apply, pow_one] at hs
  exact hs

private lemma cov_mul_prime_pow {m S p : ℕ} (hm : 0 < m)
    (hm_cov : ∀ k ≤ S, ∃ s ⊆ m.divisors, ∑ d ∈ s, d = k)
    (hp : p.Prime) (hndvd : ¬ p ∣ m) (hle : p ≤ S + 1) (e : ℕ) :
    ∀ k ≤ S * gSum p e, ∃ s ⊆ (m * p ^ e).divisors, ∑ d ∈ s, d = k := by
  induction e with
  | zero =>
    simpa [gSum] using hm_cov
  | succ e ih =>
    intro k hk
    have hgeom : gSum p (e + 1) = gSum p e + p ^ (e + 1) := rfl
    rw [hgeom, Nat.mul_add] at hk
    let P := p ^ (e + 1)
    have hPpos : 0 < P := pow_pos hp.pos _
    let c := min (k / P) S
    let r := k - c * P
    have hc_le_S : c ≤ S := min_le_right _ _
    have hc_mul_le : c * P ≤ k :=
      (Nat.mul_le_mul_right P (min_le_left _ _)).trans (Nat.div_mul_le_self k P)
    have hr_le : r ≤ S * gSum p e := by
      by_cases hdiv : k / P ≤ S
      · have hc_eq : c = k / P := min_eq_left hdiv
        have hr_lt : r < P := by
          have hdm := Nat.div_add_mod k P
          have hmod := Nat.mod_lt k hPpos
          have hcomm : P * (k / P) = (k / P) * P := Nat.mul_comm _ _
          dsimp [r]; rw [hc_eq]; omega
        have hgs := geomSum_eq p e hp.one_lt.le
        have hle1 : p - 1 ≤ S := by omega
        have hmul1 : (p - 1) * gSum p e ≤ S * gSum p e := Nat.mul_le_mul_right _ hle1
        omega
      · have hdiv2 : S < k / P := Nat.lt_of_not_le hdiv
        have hc_eq : c = S := min_eq_right hdiv2.le
        have hSmul : S * P ≤ k := (Nat.mul_le_mul_right P hdiv2.le).trans (Nat.div_mul_le_self k P)
        change k ≤ S * gSum p e + S * P at hk
        dsimp [r]; rw [hc_eq]; omega
    obtain ⟨s₁, hs₁_sub, hs₁_sum⟩ := ih r hr_le
    obtain ⟨s₂, hs₂_sub, hs₂_sum⟩ := hm_cov c hc_le_S
    refine ⟨s₁ ∪ s₂.image (· * P), ?_, ?_⟩
    · apply Finset.union_subset
      · intro x hx
        have hx_dvd := (Nat.mem_divisors.mp (hs₁_sub hx)).1
        exact Nat.mem_divisors.mpr ⟨hx_dvd.trans (Nat.mul_dvd_mul_left m (Nat.pow_dvd_pow p (Nat.le_succ e))), (Nat.mul_pos hm hPpos).ne'⟩
      · intro x hx
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        have hd_dvd := (Nat.mem_divisors.mp (hs₂_sub hd)).1
        exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right hd_dvd P, (Nat.mul_pos hm hPpos).ne'⟩
    · have hdisj : Disjoint s₁ (s₂.image (· * P)) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx₂
        have hx_dvd := (Nat.mem_divisors.mp (hs₁_sub hx₁)).1
        have hP_dvd : P ∣ m * p ^ e := (dvd_mul_left P d).trans hx_dvd
        have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
        have hpm : p ∣ m := by
          rw [show P = p * p ^ e from pow_succ' p e] at hP_dvd
          exact (Nat.mul_dvd_mul_iff_right hpe_pos).mp hP_dvd
        exact hndvd hpm
      rw [Finset.sum_union hdisj, hs₁_sum, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hPpos hab)]
      rw [← Finset.sum_mul, hs₂_sum]
      omega

private def PW (m S : ℕ) : Prop :=
  0 < m ∧ (∑ d ∈ m.divisors, d = S) ∧ (∀ k ≤ S, ∃ s ⊆ m.divisors, ∑ d ∈ s, d = k)

private lemma w1 : PW 1 1 := by
  refine ⟨by decide, by decide, fun k hk => ?_⟩
  interval_cases k
  · exact ⟨∅, Finset.empty_subset _, rfl⟩
  · exact ⟨{1}, by decide, by decide⟩

private lemma ws {m S p : ℕ} (e : ℕ) {m' S' : ℕ} (hm : PW m S) (hp : p.Prime)
    (hmod : m % p ≠ 0) (hle : p ≤ S + 1) (hm' : m * p ^ e = m') (hS' : S * gSum p e = S') :
    PW m' S' := by
  have hndvd : ¬ p ∣ m := fun hd => hmod (Nat.dvd_iff_mod_eq_zero.mp hd)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hm']; exact Nat.mul_pos hm.1 (pow_pos hp.pos e)
  · rw [← hm', ← hS', sum_divisors_mul_prime_pow hp hndvd, hm.2.1]
  · rw [← hm', ← hS']; exact cov_mul_prime_pow hm.1 hm.2.2 hp hndvd hle e

private lemma E {n m : ℕ} (h1 : m ≤ n) (h2 : n < m + 1) : n = m :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1

private lemma L {n r p q S : ℕ} (hn : n = r) (hq : PW q S)
    (hp : p.Prime) (hqp : (q - p).Prime) (hsum : p + q + 1 = 2 * r) : 0 < a n := by
  subst hn
  have hP : P n p q := ⟨hsum, ⟨hq.1, fun k hk => hq.2.2 k (hq.2.1 ▸ hk)⟩, hp, hqp⟩
  have hfin : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    refine (Finset.Iic (2 * n) ×ˢ Finset.Iic (2 * n)).finite_toSet.subset ?_
    rintro ⟨a, b⟩ hab
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Iic]
    have := hab.1
    omega
  exact Set.ncard_pos hfin |>.mpr ⟨(p, q), hP⟩

private abbrev G := Nat.lt_or_ge

private lemma p2 : Nat.Prime 2 := by norm_num
private lemma p3 : Nat.Prime 3 := by norm_num
private lemma p5 : Nat.Prime 5 := by norm_num
private lemma p7 : Nat.Prime 7 := by norm_num
private lemma p11 : Nat.Prime 11 := by norm_num
private lemma p13 : Nat.Prime 13 := by norm_num
private lemma p17 : Nat.Prime 17 := by norm_num
private lemma p19 : Nat.Prime 19 := by norm_num
private lemma p23 : Nat.Prime 23 := by norm_num
private lemma p29 : Nat.Prime 29 := by norm_num
private lemma p31 : Nat.Prime 31 := by norm_num
private lemma p37 : Nat.Prime 37 := by norm_num
private lemma p41 : Nat.Prime 41 := by norm_num
private lemma p43 : Nat.Prime 43 := by norm_num
private lemma p47 : Nat.Prime 47 := by norm_num
private lemma p53 : Nat.Prime 53 := by norm_num
private lemma p59 : Nat.Prime 59 := by norm_num
private lemma p61 : Nat.Prime 61 := by norm_num
private lemma p67 : Nat.Prime 67 := by norm_num
private lemma p71 : Nat.Prime 71 := by norm_num
private lemma p73 : Nat.Prime 73 := by norm_num
private lemma p79 : Nat.Prime 79 := by norm_num
private lemma p83 : Nat.Prime 83 := by norm_num
private lemma p89 : Nat.Prime 89 := by norm_num
private lemma p97 : Nat.Prime 97 := by norm_num
private lemma p101 : Nat.Prime 101 := by norm_num
private lemma p103 : Nat.Prime 103 := by norm_num
private lemma p107 : Nat.Prime 107 := by norm_num
private lemma p109 : Nat.Prime 109 := by norm_num
private lemma p113 : Nat.Prime 113 := by norm_num
private lemma p127 : Nat.Prime 127 := by norm_num
private lemma p131 : Nat.Prime 131 := by norm_num
private lemma p137 : Nat.Prime 137 := by norm_num
private lemma p139 : Nat.Prime 139 := by norm_num
private lemma p149 : Nat.Prime 149 := by norm_num
private lemma p151 : Nat.Prime 151 := by norm_num
private lemma p157 : Nat.Prime 157 := by norm_num
private lemma p163 : Nat.Prime 163 := by norm_num
private lemma p167 : Nat.Prime 167 := by norm_num
private lemma p173 : Nat.Prime 173 := by norm_num
private lemma p179 : Nat.Prime 179 := by norm_num
private lemma p181 : Nat.Prime 181 := by norm_num
private lemma p191 : Nat.Prime 191 := by norm_num
private lemma p193 : Nat.Prime 193 := by norm_num
private lemma p197 : Nat.Prime 197 := by norm_num
private lemma p199 : Nat.Prime 199 := by norm_num
private lemma p211 : Nat.Prime 211 := by norm_num
private lemma p223 : Nat.Prime 223 := by norm_num
private lemma p227 : Nat.Prime 227 := by norm_num
private lemma p229 : Nat.Prime 229 := by norm_num
private lemma p233 : Nat.Prime 233 := by norm_num
private lemma p239 : Nat.Prime 239 := by norm_num
private lemma p241 : Nat.Prime 241 := by norm_num
private lemma p251 : Nat.Prime 251 := by norm_num
private lemma p257 : Nat.Prime 257 := by norm_num
private lemma p263 : Nat.Prime 263 := by norm_num
private lemma p269 : Nat.Prime 269 := by norm_num
private lemma p271 : Nat.Prime 271 := by norm_num
private lemma p277 : Nat.Prime 277 := by norm_num
private lemma p281 : Nat.Prime 281 := by norm_num
private lemma p283 : Nat.Prime 283 := by norm_num
private lemma p293 : Nat.Prime 293 := by norm_num
private lemma p307 : Nat.Prime 307 := by norm_num
private lemma p311 : Nat.Prime 311 := by norm_num
private lemma p313 : Nat.Prime 313 := by norm_num
private lemma p317 : Nat.Prime 317 := by norm_num
private lemma p331 : Nat.Prime 331 := by norm_num
private lemma p337 : Nat.Prime 337 := by norm_num
private lemma p347 : Nat.Prime 347 := by norm_num
private lemma p349 : Nat.Prime 349 := by norm_num
private lemma p353 : Nat.Prime 353 := by norm_num
private lemma p359 : Nat.Prime 359 := by norm_num
private lemma p367 : Nat.Prime 367 := by norm_num
private lemma p373 : Nat.Prime 373 := by norm_num
private lemma p379 : Nat.Prime 379 := by norm_num
private lemma p383 : Nat.Prime 383 := by norm_num
private lemma p389 : Nat.Prime 389 := by norm_num
private lemma p397 : Nat.Prime 397 := by norm_num
private lemma p401 : Nat.Prime 401 := by norm_num
private lemma p409 : Nat.Prime 409 := by norm_num
private lemma p419 : Nat.Prime 419 := by norm_num
private lemma p421 : Nat.Prime 421 := by norm_num
private lemma p431 : Nat.Prime 431 := by norm_num
private lemma p433 : Nat.Prime 433 := by norm_num
private lemma p439 : Nat.Prime 439 := by norm_num
private lemma p443 : Nat.Prime 443 := by norm_num
private lemma p449 : Nat.Prime 449 := by norm_num
private lemma p457 : Nat.Prime 457 := by norm_num
private lemma p461 : Nat.Prime 461 := by norm_num
private lemma p463 : Nat.Prime 463 := by norm_num
private lemma p467 : Nat.Prime 467 := by norm_num
private lemma p479 : Nat.Prime 479 := by norm_num
private lemma p487 : Nat.Prime 487 := by norm_num
private lemma p491 : Nat.Prime 491 := by norm_num
private lemma p499 : Nat.Prime 499 := by norm_num
private lemma p503 : Nat.Prime 503 := by norm_num
private lemma p509 : Nat.Prime 509 := by norm_num
private lemma p521 : Nat.Prime 521 := by norm_num
private lemma p523 : Nat.Prime 523 := by norm_num
private lemma p541 : Nat.Prime 541 := by norm_num
private lemma p547 : Nat.Prime 547 := by norm_num
private lemma p557 : Nat.Prime 557 := by norm_num
private lemma p563 : Nat.Prime 563 := by norm_num
private lemma p569 : Nat.Prime 569 := by norm_num
private lemma p571 : Nat.Prime 571 := by norm_num
private lemma p577 : Nat.Prime 577 := by norm_num
private lemma p587 : Nat.Prime 587 := by norm_num
private lemma p593 : Nat.Prime 593 := by norm_num
private lemma p599 : Nat.Prime 599 := by norm_num
private lemma p601 : Nat.Prime 601 := by norm_num
private lemma p607 : Nat.Prime 607 := by norm_num
private lemma p613 : Nat.Prime 613 := by norm_num
private lemma p617 : Nat.Prime 617 := by norm_num
private lemma p619 : Nat.Prime 619 := by norm_num
private lemma p631 : Nat.Prime 631 := by norm_num
private lemma p641 : Nat.Prime 641 := by norm_num
private lemma p643 : Nat.Prime 643 := by norm_num
private lemma p653 : Nat.Prime 653 := by norm_num
private lemma p659 : Nat.Prime 659 := by norm_num
private lemma p661 : Nat.Prime 661 := by norm_num
private lemma p673 : Nat.Prime 673 := by norm_num
private lemma p677 : Nat.Prime 677 := by norm_num
private lemma p683 : Nat.Prime 683 := by norm_num
private lemma p691 : Nat.Prime 691 := by norm_num
private lemma p701 : Nat.Prime 701 := by norm_num
private lemma p709 : Nat.Prime 709 := by norm_num
private lemma p719 : Nat.Prime 719 := by norm_num
private lemma p727 : Nat.Prime 727 := by norm_num
private lemma p733 : Nat.Prime 733 := by norm_num
private lemma p739 : Nat.Prime 739 := by norm_num
private lemma p743 : Nat.Prime 743 := by norm_num
private lemma p751 : Nat.Prime 751 := by norm_num
private lemma p757 : Nat.Prime 757 := by norm_num
private lemma p761 : Nat.Prime 761 := by norm_num
private lemma p769 : Nat.Prime 769 := by norm_num
private lemma p773 : Nat.Prime 773 := by norm_num
private lemma p787 : Nat.Prime 787 := by norm_num
private lemma p797 : Nat.Prime 797 := by norm_num
private lemma p809 : Nat.Prime 809 := by norm_num
private lemma p811 : Nat.Prime 811 := by norm_num
private lemma p821 : Nat.Prime 821 := by norm_num
private lemma p823 : Nat.Prime 823 := by norm_num
private lemma p827 : Nat.Prime 827 := by norm_num
private lemma p829 : Nat.Prime 829 := by norm_num
private lemma p839 : Nat.Prime 839 := by norm_num
private lemma p853 : Nat.Prime 853 := by norm_num
private lemma p857 : Nat.Prime 857 := by norm_num
private lemma p859 : Nat.Prime 859 := by norm_num
private lemma p863 : Nat.Prime 863 := by norm_num
private lemma p877 : Nat.Prime 877 := by norm_num
private lemma p881 : Nat.Prime 881 := by norm_num
private lemma p883 : Nat.Prime 883 := by norm_num
private lemma p887 : Nat.Prime 887 := by norm_num
private lemma p907 : Nat.Prime 907 := by norm_num
private lemma p911 : Nat.Prime 911 := by norm_num
private lemma p919 : Nat.Prime 919 := by norm_num
private lemma p929 : Nat.Prime 929 := by norm_num
private lemma p937 : Nat.Prime 937 := by norm_num
private lemma p941 : Nat.Prime 941 := by norm_num
private lemma p947 : Nat.Prime 947 := by norm_num
private lemma p953 : Nat.Prime 953 := by norm_num
private lemma p967 : Nat.Prime 967 := by norm_num
private lemma p971 : Nat.Prime 971 := by norm_num
private lemma p977 : Nat.Prime 977 := by norm_num
private lemma p983 : Nat.Prime 983 := by norm_num
private lemma p991 : Nat.Prime 991 := by norm_num
private lemma p997 : Nat.Prime 997 := by norm_num
private lemma p1009 : Nat.Prime 1009 := by norm_num
private lemma p1013 : Nat.Prime 1013 := by norm_num
private lemma p1019 : Nat.Prime 1019 := by norm_num
private lemma p1021 : Nat.Prime 1021 := by norm_num
private lemma p1031 : Nat.Prime 1031 := by norm_num
private lemma p1033 : Nat.Prime 1033 := by norm_num
private lemma p1039 : Nat.Prime 1039 := by norm_num
private lemma p1049 : Nat.Prime 1049 := by norm_num
private lemma p1051 : Nat.Prime 1051 := by norm_num
private lemma p1061 : Nat.Prime 1061 := by norm_num
private lemma p1063 : Nat.Prime 1063 := by norm_num
private lemma p1069 : Nat.Prime 1069 := by norm_num
private lemma p1087 : Nat.Prime 1087 := by norm_num
private lemma p1091 : Nat.Prime 1091 := by norm_num
private lemma p1093 : Nat.Prime 1093 := by norm_num
private lemma p1097 : Nat.Prime 1097 := by norm_num
private lemma p1103 : Nat.Prime 1103 := by norm_num
private lemma p1109 : Nat.Prime 1109 := by norm_num
private lemma p1117 : Nat.Prime 1117 := by norm_num
private lemma p1123 : Nat.Prime 1123 := by norm_num
private lemma p1129 : Nat.Prime 1129 := by norm_num
private lemma p1151 : Nat.Prime 1151 := by norm_num
private lemma p1153 : Nat.Prime 1153 := by norm_num
private lemma p1163 : Nat.Prime 1163 := by norm_num
private lemma p1171 : Nat.Prime 1171 := by norm_num
private lemma p1181 : Nat.Prime 1181 := by norm_num
private lemma p1187 : Nat.Prime 1187 := by norm_num
private lemma p1193 : Nat.Prime 1193 := by norm_num
private lemma p1201 : Nat.Prime 1201 := by norm_num
private lemma p1213 : Nat.Prime 1213 := by norm_num
private lemma p1217 : Nat.Prime 1217 := by norm_num
private lemma p1223 : Nat.Prime 1223 := by norm_num
private lemma p1229 : Nat.Prime 1229 := by norm_num
private lemma p1231 : Nat.Prime 1231 := by norm_num
private lemma p1237 : Nat.Prime 1237 := by norm_num
private lemma p1249 : Nat.Prime 1249 := by norm_num
private lemma p1259 : Nat.Prime 1259 := by norm_num
private lemma p1277 : Nat.Prime 1277 := by norm_num
private lemma p1279 : Nat.Prime 1279 := by norm_num
private lemma p1283 : Nat.Prime 1283 := by norm_num
private lemma p1289 : Nat.Prime 1289 := by norm_num
private lemma p1291 : Nat.Prime 1291 := by norm_num
private lemma p1297 : Nat.Prime 1297 := by norm_num
private lemma p1301 : Nat.Prime 1301 := by norm_num
private lemma p1303 : Nat.Prime 1303 := by norm_num
private lemma p1307 : Nat.Prime 1307 := by norm_num
private lemma p1319 : Nat.Prime 1319 := by norm_num
private lemma p1321 : Nat.Prime 1321 := by norm_num
private lemma p1327 : Nat.Prime 1327 := by norm_num
private lemma p1361 : Nat.Prime 1361 := by norm_num
private lemma p1367 : Nat.Prime 1367 := by norm_num
private lemma p1373 : Nat.Prime 1373 := by norm_num
private lemma p1381 : Nat.Prime 1381 := by norm_num
private lemma p1399 : Nat.Prime 1399 := by norm_num
private lemma p1409 : Nat.Prime 1409 := by norm_num
private lemma p1423 : Nat.Prime 1423 := by norm_num
private lemma p1427 : Nat.Prime 1427 := by norm_num
private lemma p1429 : Nat.Prime 1429 := by norm_num
private lemma p1433 : Nat.Prime 1433 := by norm_num
private lemma p1439 : Nat.Prime 1439 := by norm_num
private lemma p1447 : Nat.Prime 1447 := by norm_num
private lemma p1451 : Nat.Prime 1451 := by norm_num
private lemma p1453 : Nat.Prime 1453 := by norm_num
private lemma p1459 : Nat.Prime 1459 := by norm_num
private lemma p1471 : Nat.Prime 1471 := by norm_num
private lemma p1481 : Nat.Prime 1481 := by norm_num
private lemma p1483 : Nat.Prime 1483 := by norm_num
private lemma p1487 : Nat.Prime 1487 := by norm_num
private lemma p1489 : Nat.Prime 1489 := by norm_num
private lemma p1493 : Nat.Prime 1493 := by norm_num
private lemma p1499 : Nat.Prime 1499 := by norm_num
private lemma p1511 : Nat.Prime 1511 := by norm_num
private lemma p1523 : Nat.Prime 1523 := by norm_num
private lemma p1531 : Nat.Prime 1531 := by norm_num
private lemma p1543 : Nat.Prime 1543 := by norm_num
private lemma p1549 : Nat.Prime 1549 := by norm_num
private lemma p1553 : Nat.Prime 1553 := by norm_num
private lemma p1559 : Nat.Prime 1559 := by norm_num
private lemma p1567 : Nat.Prime 1567 := by norm_num
private lemma p1571 : Nat.Prime 1571 := by norm_num
private lemma p1579 : Nat.Prime 1579 := by norm_num
private lemma p1583 : Nat.Prime 1583 := by norm_num
private lemma p1597 : Nat.Prime 1597 := by norm_num
private lemma p1601 : Nat.Prime 1601 := by norm_num
private lemma p1607 : Nat.Prime 1607 := by norm_num
private lemma p1609 : Nat.Prime 1609 := by norm_num
private lemma p1613 : Nat.Prime 1613 := by norm_num
private lemma p1619 : Nat.Prime 1619 := by norm_num
private lemma p1621 : Nat.Prime 1621 := by norm_num
private lemma p1627 : Nat.Prime 1627 := by norm_num
private lemma p1637 : Nat.Prime 1637 := by norm_num
private lemma p1657 : Nat.Prime 1657 := by norm_num
private lemma p1663 : Nat.Prime 1663 := by norm_num
private lemma p1667 : Nat.Prime 1667 := by norm_num
private lemma p1669 : Nat.Prime 1669 := by norm_num
private lemma p1693 : Nat.Prime 1693 := by norm_num
private lemma p1697 : Nat.Prime 1697 := by norm_num
private lemma p1699 : Nat.Prime 1699 := by norm_num
private lemma p1709 : Nat.Prime 1709 := by norm_num
private lemma p1721 : Nat.Prime 1721 := by norm_num
private lemma p1723 : Nat.Prime 1723 := by norm_num
private lemma p1733 : Nat.Prime 1733 := by norm_num
private lemma p1741 : Nat.Prime 1741 := by norm_num
private lemma p1747 : Nat.Prime 1747 := by norm_num
private lemma p1753 : Nat.Prime 1753 := by norm_num
private lemma p1759 : Nat.Prime 1759 := by norm_num
private lemma p1777 : Nat.Prime 1777 := by norm_num
private lemma p1783 : Nat.Prime 1783 := by norm_num
private lemma p1787 : Nat.Prime 1787 := by norm_num
private lemma p1789 : Nat.Prime 1789 := by norm_num
private lemma p1801 : Nat.Prime 1801 := by norm_num
private lemma p1811 : Nat.Prime 1811 := by norm_num
private lemma p1823 : Nat.Prime 1823 := by norm_num
private lemma p1831 : Nat.Prime 1831 := by norm_num
private lemma p1847 : Nat.Prime 1847 := by norm_num
private lemma p1861 : Nat.Prime 1861 := by norm_num
private lemma p1867 : Nat.Prime 1867 := by norm_num
private lemma p1871 : Nat.Prime 1871 := by norm_num
private lemma p1873 : Nat.Prime 1873 := by norm_num
private lemma p1877 : Nat.Prime 1877 := by norm_num
private lemma p1879 : Nat.Prime 1879 := by norm_num
private lemma p1889 : Nat.Prime 1889 := by norm_num
private lemma p1901 : Nat.Prime 1901 := by norm_num
private lemma p1907 : Nat.Prime 1907 := by norm_num
private lemma p1913 : Nat.Prime 1913 := by norm_num
private lemma p1931 : Nat.Prime 1931 := by norm_num
private lemma p1933 : Nat.Prime 1933 := by norm_num
private lemma p1949 : Nat.Prime 1949 := by norm_num
private lemma p1951 : Nat.Prime 1951 := by norm_num
private lemma p1973 : Nat.Prime 1973 := by norm_num
private lemma p1979 : Nat.Prime 1979 := by norm_num
private lemma p1987 : Nat.Prime 1987 := by norm_num
private lemma p1993 : Nat.Prime 1993 := by norm_num
private lemma p1997 : Nat.Prime 1997 := by norm_num
private lemma p1999 : Nat.Prime 1999 := by norm_num
private lemma p2003 : Nat.Prime 2003 := by norm_num
private lemma p2011 : Nat.Prime 2011 := by norm_num
private lemma p2017 : Nat.Prime 2017 := by norm_num
private lemma p2027 : Nat.Prime 2027 := by norm_num
private lemma p2029 : Nat.Prime 2029 := by norm_num
private lemma p2039 : Nat.Prime 2039 := by norm_num
private lemma p2053 : Nat.Prime 2053 := by norm_num
private lemma p2063 : Nat.Prime 2063 := by norm_num
private lemma p2069 : Nat.Prime 2069 := by norm_num
private lemma p2081 : Nat.Prime 2081 := by norm_num
private lemma p2083 : Nat.Prime 2083 := by norm_num
private lemma p2087 : Nat.Prime 2087 := by norm_num
private lemma p2089 : Nat.Prime 2089 := by norm_num
private lemma p2099 : Nat.Prime 2099 := by norm_num
private lemma p2111 : Nat.Prime 2111 := by norm_num
private lemma p2113 : Nat.Prime 2113 := by norm_num
private lemma p2129 : Nat.Prime 2129 := by norm_num
private lemma p2131 : Nat.Prime 2131 := by norm_num
private lemma p2137 : Nat.Prime 2137 := by norm_num
private lemma p2141 : Nat.Prime 2141 := by norm_num
private lemma p2143 : Nat.Prime 2143 := by norm_num
private lemma p2153 : Nat.Prime 2153 := by norm_num
private lemma p2161 : Nat.Prime 2161 := by norm_num
private lemma p2179 : Nat.Prime 2179 := by norm_num
private lemma p2203 : Nat.Prime 2203 := by norm_num
private lemma p2207 : Nat.Prime 2207 := by norm_num
private lemma p2213 : Nat.Prime 2213 := by norm_num
private lemma p2221 : Nat.Prime 2221 := by norm_num
private lemma p2237 : Nat.Prime 2237 := by norm_num
private lemma p2239 : Nat.Prime 2239 := by norm_num
private lemma p2243 : Nat.Prime 2243 := by norm_num
private lemma p2251 : Nat.Prime 2251 := by norm_num
private lemma p2267 : Nat.Prime 2267 := by norm_num
private lemma p2269 : Nat.Prime 2269 := by norm_num
private lemma p2273 : Nat.Prime 2273 := by norm_num
private lemma p2281 : Nat.Prime 2281 := by norm_num
private lemma p2287 : Nat.Prime 2287 := by norm_num
private lemma p2293 : Nat.Prime 2293 := by norm_num
private lemma p2297 : Nat.Prime 2297 := by norm_num
private lemma p2309 : Nat.Prime 2309 := by norm_num
private lemma p2311 : Nat.Prime 2311 := by norm_num
private lemma p2333 : Nat.Prime 2333 := by norm_num
private lemma p2339 : Nat.Prime 2339 := by norm_num
private lemma p2347 : Nat.Prime 2347 := by norm_num
private lemma p2351 : Nat.Prime 2351 := by norm_num
private lemma p2357 : Nat.Prime 2357 := by norm_num
private lemma p2371 : Nat.Prime 2371 := by norm_num
private lemma p2377 : Nat.Prime 2377 := by norm_num
private lemma p2381 : Nat.Prime 2381 := by norm_num
private lemma p2383 : Nat.Prime 2383 := by norm_num
private lemma p2389 : Nat.Prime 2389 := by norm_num
private lemma p2393 : Nat.Prime 2393 := by norm_num
private lemma p2399 : Nat.Prime 2399 := by norm_num
private lemma p2411 : Nat.Prime 2411 := by norm_num
private lemma p2417 : Nat.Prime 2417 := by norm_num
private lemma p2423 : Nat.Prime 2423 := by norm_num
private lemma p2437 : Nat.Prime 2437 := by norm_num
private lemma p2441 : Nat.Prime 2441 := by norm_num
private lemma p2447 : Nat.Prime 2447 := by norm_num
private lemma p2459 : Nat.Prime 2459 := by norm_num
private lemma p2467 : Nat.Prime 2467 := by norm_num
private lemma p2473 : Nat.Prime 2473 := by norm_num
private lemma p2477 : Nat.Prime 2477 := by norm_num
private lemma p2503 : Nat.Prime 2503 := by norm_num
private lemma p2521 : Nat.Prime 2521 := by norm_num
private lemma p2531 : Nat.Prime 2531 := by norm_num
private lemma p2539 : Nat.Prime 2539 := by norm_num
private lemma p2543 : Nat.Prime 2543 := by norm_num
private lemma p2549 : Nat.Prime 2549 := by norm_num
private lemma p2551 : Nat.Prime 2551 := by norm_num
private lemma p2557 : Nat.Prime 2557 := by norm_num
private lemma p2579 : Nat.Prime 2579 := by norm_num
private lemma p2591 : Nat.Prime 2591 := by norm_num
private lemma p2593 : Nat.Prime 2593 := by norm_num
private lemma p2609 : Nat.Prime 2609 := by norm_num
private lemma p2617 : Nat.Prime 2617 := by norm_num
private lemma p2621 : Nat.Prime 2621 := by norm_num
private lemma p2633 : Nat.Prime 2633 := by norm_num
private lemma p2647 : Nat.Prime 2647 := by norm_num
private lemma p2657 : Nat.Prime 2657 := by norm_num
private lemma p2659 : Nat.Prime 2659 := by norm_num
private lemma p2663 : Nat.Prime 2663 := by norm_num
private lemma p2671 : Nat.Prime 2671 := by norm_num
private lemma p2677 : Nat.Prime 2677 := by norm_num
private lemma p2683 : Nat.Prime 2683 := by norm_num
private lemma p2687 : Nat.Prime 2687 := by norm_num
private lemma p2689 : Nat.Prime 2689 := by norm_num
private lemma p2693 : Nat.Prime 2693 := by norm_num
private lemma p2699 : Nat.Prime 2699 := by norm_num
private lemma p2707 : Nat.Prime 2707 := by norm_num
private lemma p2711 : Nat.Prime 2711 := by norm_num
private lemma p2713 : Nat.Prime 2713 := by norm_num
private lemma p2719 : Nat.Prime 2719 := by norm_num
private lemma p2729 : Nat.Prime 2729 := by norm_num
private lemma p2731 : Nat.Prime 2731 := by norm_num
private lemma p2741 : Nat.Prime 2741 := by norm_num
private lemma p2749 : Nat.Prime 2749 := by norm_num
private lemma p2753 : Nat.Prime 2753 := by norm_num
private lemma p2767 : Nat.Prime 2767 := by norm_num
private lemma p2777 : Nat.Prime 2777 := by norm_num
private lemma p2789 : Nat.Prime 2789 := by norm_num
private lemma p2791 : Nat.Prime 2791 := by norm_num
private lemma p2797 : Nat.Prime 2797 := by norm_num
private lemma p2801 : Nat.Prime 2801 := by norm_num
private lemma p2803 : Nat.Prime 2803 := by norm_num
private lemma p2819 : Nat.Prime 2819 := by norm_num
private lemma p2833 : Nat.Prime 2833 := by norm_num
private lemma p2837 : Nat.Prime 2837 := by norm_num
private lemma p2843 : Nat.Prime 2843 := by norm_num
private lemma p2851 : Nat.Prime 2851 := by norm_num
private lemma p2857 : Nat.Prime 2857 := by norm_num
private lemma p2861 : Nat.Prime 2861 := by norm_num
private lemma p2879 : Nat.Prime 2879 := by norm_num
private lemma p2887 : Nat.Prime 2887 := by norm_num
private lemma p2897 : Nat.Prime 2897 := by norm_num
private lemma p2903 : Nat.Prime 2903 := by norm_num
private lemma p2909 : Nat.Prime 2909 := by norm_num
private lemma p2917 : Nat.Prime 2917 := by norm_num
private lemma p2927 : Nat.Prime 2927 := by norm_num
private lemma p2939 : Nat.Prime 2939 := by norm_num
private lemma p2953 : Nat.Prime 2953 := by norm_num
private lemma p2957 : Nat.Prime 2957 := by norm_num
private lemma p2963 : Nat.Prime 2963 := by norm_num
private lemma p2969 : Nat.Prime 2969 := by norm_num
private lemma p2971 : Nat.Prime 2971 := by norm_num
private lemma p2999 : Nat.Prime 2999 := by norm_num
private lemma p3001 : Nat.Prime 3001 := by norm_num
private lemma p3011 : Nat.Prime 3011 := by norm_num
private lemma p3019 : Nat.Prime 3019 := by norm_num
private lemma p3023 : Nat.Prime 3023 := by norm_num
private lemma p3037 : Nat.Prime 3037 := by norm_num
private lemma p3041 : Nat.Prime 3041 := by norm_num
private lemma p3049 : Nat.Prime 3049 := by norm_num
private lemma p3061 : Nat.Prime 3061 := by norm_num
private lemma p3067 : Nat.Prime 3067 := by norm_num
private lemma p3079 : Nat.Prime 3079 := by norm_num
private lemma p3083 : Nat.Prime 3083 := by norm_num
private lemma p3089 : Nat.Prime 3089 := by norm_num
private lemma p3109 : Nat.Prime 3109 := by norm_num
private lemma p3119 : Nat.Prime 3119 := by norm_num
private lemma p3121 : Nat.Prime 3121 := by norm_num
private lemma p3137 : Nat.Prime 3137 := by norm_num
private lemma p3163 : Nat.Prime 3163 := by norm_num
private lemma p3167 : Nat.Prime 3167 := by norm_num
private lemma p3181 : Nat.Prime 3181 := by norm_num
private lemma p3187 : Nat.Prime 3187 := by norm_num
private lemma p3191 : Nat.Prime 3191 := by norm_num
private lemma p3203 : Nat.Prime 3203 := by norm_num
private lemma p3217 : Nat.Prime 3217 := by norm_num
private lemma p3221 : Nat.Prime 3221 := by norm_num
private lemma p3229 : Nat.Prime 3229 := by norm_num
private lemma p3251 : Nat.Prime 3251 := by norm_num
private lemma p3253 : Nat.Prime 3253 := by norm_num
private lemma p3257 : Nat.Prime 3257 := by norm_num
private lemma p3259 : Nat.Prime 3259 := by norm_num
private lemma p3271 : Nat.Prime 3271 := by norm_num
private lemma p3299 : Nat.Prime 3299 := by norm_num
private lemma p3301 : Nat.Prime 3301 := by norm_num
private lemma p3307 : Nat.Prime 3307 := by norm_num
private lemma p3313 : Nat.Prime 3313 := by norm_num
private lemma p3319 : Nat.Prime 3319 := by norm_num
private lemma p3323 : Nat.Prime 3323 := by norm_num
private lemma p3329 : Nat.Prime 3329 := by norm_num
private lemma p3331 : Nat.Prime 3331 := by norm_num
private lemma p3343 : Nat.Prime 3343 := by norm_num
private lemma p3347 : Nat.Prime 3347 := by norm_num
private lemma p3359 : Nat.Prime 3359 := by norm_num
private lemma p3361 : Nat.Prime 3361 := by norm_num
private lemma p3371 : Nat.Prime 3371 := by norm_num
private lemma p3373 : Nat.Prime 3373 := by norm_num
private lemma p3389 : Nat.Prime 3389 := by norm_num
private lemma p3391 : Nat.Prime 3391 := by norm_num
private lemma p3407 : Nat.Prime 3407 := by norm_num
private lemma p3413 : Nat.Prime 3413 := by norm_num
private lemma p3433 : Nat.Prime 3433 := by norm_num
private lemma p3449 : Nat.Prime 3449 := by norm_num
private lemma p3457 : Nat.Prime 3457 := by norm_num
private lemma p3461 : Nat.Prime 3461 := by norm_num
private lemma p3463 : Nat.Prime 3463 := by norm_num
private lemma p3467 : Nat.Prime 3467 := by norm_num
private lemma p3469 : Nat.Prime 3469 := by norm_num
private lemma p3491 : Nat.Prime 3491 := by norm_num
private lemma p3499 : Nat.Prime 3499 := by norm_num
private lemma p3511 : Nat.Prime 3511 := by norm_num
private lemma p3517 : Nat.Prime 3517 := by norm_num
private lemma p3527 : Nat.Prime 3527 := by norm_num
private lemma p3529 : Nat.Prime 3529 := by norm_num
private lemma p3533 : Nat.Prime 3533 := by norm_num
private lemma p3539 : Nat.Prime 3539 := by norm_num
private lemma p3541 : Nat.Prime 3541 := by norm_num
private lemma p3547 : Nat.Prime 3547 := by norm_num
private lemma p3557 : Nat.Prime 3557 := by norm_num
private lemma p3559 : Nat.Prime 3559 := by norm_num
private lemma p3571 : Nat.Prime 3571 := by norm_num
private lemma p3581 : Nat.Prime 3581 := by norm_num
private lemma p3583 : Nat.Prime 3583 := by norm_num
private lemma p3593 : Nat.Prime 3593 := by norm_num
private lemma p3607 : Nat.Prime 3607 := by norm_num
private lemma p3613 : Nat.Prime 3613 := by norm_num
private lemma p3617 : Nat.Prime 3617 := by norm_num
private lemma p3623 : Nat.Prime 3623 := by norm_num
private lemma p3631 : Nat.Prime 3631 := by norm_num
private lemma p3637 : Nat.Prime 3637 := by norm_num
private lemma p3643 : Nat.Prime 3643 := by norm_num
private lemma p3659 : Nat.Prime 3659 := by norm_num
private lemma p3671 : Nat.Prime 3671 := by norm_num
private lemma p3673 : Nat.Prime 3673 := by norm_num
private lemma p3677 : Nat.Prime 3677 := by norm_num
private lemma p3691 : Nat.Prime 3691 := by norm_num
private lemma p3697 : Nat.Prime 3697 := by norm_num
private lemma p3701 : Nat.Prime 3701 := by norm_num
private lemma p3709 : Nat.Prime 3709 := by norm_num
private lemma p3719 : Nat.Prime 3719 := by norm_num
private lemma p3727 : Nat.Prime 3727 := by norm_num
private lemma p3733 : Nat.Prime 3733 := by norm_num
private lemma p3739 : Nat.Prime 3739 := by norm_num
private lemma p3761 : Nat.Prime 3761 := by norm_num
private lemma p3767 : Nat.Prime 3767 := by norm_num
private lemma p3769 : Nat.Prime 3769 := by norm_num
private lemma p3779 : Nat.Prime 3779 := by norm_num
private lemma p3793 : Nat.Prime 3793 := by norm_num
private lemma p3797 : Nat.Prime 3797 := by norm_num
private lemma p3803 : Nat.Prime 3803 := by norm_num
private lemma p3821 : Nat.Prime 3821 := by norm_num
private lemma p3823 : Nat.Prime 3823 := by norm_num
private lemma p3833 : Nat.Prime 3833 := by norm_num
private lemma p3847 : Nat.Prime 3847 := by norm_num
private lemma p3853 : Nat.Prime 3853 := by norm_num
private lemma p3863 : Nat.Prime 3863 := by norm_num
private lemma p3877 : Nat.Prime 3877 := by norm_num
private lemma p3881 : Nat.Prime 3881 := by norm_num
private lemma p3889 : Nat.Prime 3889 := by norm_num
private lemma p3907 : Nat.Prime 3907 := by norm_num
private lemma p3911 : Nat.Prime 3911 := by norm_num
private lemma p3917 : Nat.Prime 3917 := by norm_num
private lemma p3923 : Nat.Prime 3923 := by norm_num
private lemma p3929 : Nat.Prime 3929 := by norm_num
private lemma p3931 : Nat.Prime 3931 := by norm_num
private lemma p3943 : Nat.Prime 3943 := by norm_num
private lemma p3947 : Nat.Prime 3947 := by norm_num
private lemma p3967 : Nat.Prime 3967 := by norm_num
private lemma p3989 : Nat.Prime 3989 := by norm_num
private lemma p4001 : Nat.Prime 4001 := by norm_num
private lemma p4003 : Nat.Prime 4003 := by norm_num
private lemma p4007 : Nat.Prime 4007 := by norm_num
private lemma p4013 : Nat.Prime 4013 := by norm_num
private lemma p4019 : Nat.Prime 4019 := by norm_num
private lemma p4021 : Nat.Prime 4021 := by norm_num
private lemma p4027 : Nat.Prime 4027 := by norm_num
private lemma p4049 : Nat.Prime 4049 := by norm_num
private lemma p4051 : Nat.Prime 4051 := by norm_num
private lemma p4057 : Nat.Prime 4057 := by norm_num
private lemma p4073 : Nat.Prime 4073 := by norm_num
private lemma p4079 : Nat.Prime 4079 := by norm_num
private lemma p4091 : Nat.Prime 4091 := by norm_num
private lemma p4093 : Nat.Prime 4093 := by norm_num
private lemma p4099 : Nat.Prime 4099 := by norm_num
private lemma p4111 : Nat.Prime 4111 := by norm_num
private lemma p4127 : Nat.Prime 4127 := by norm_num
private lemma p4129 : Nat.Prime 4129 := by norm_num
private lemma p4133 : Nat.Prime 4133 := by norm_num
private lemma p4139 : Nat.Prime 4139 := by norm_num
private lemma p4153 : Nat.Prime 4153 := by norm_num
private lemma p4157 : Nat.Prime 4157 := by norm_num
private lemma p4159 : Nat.Prime 4159 := by norm_num
private lemma p4177 : Nat.Prime 4177 := by norm_num
private lemma p4201 : Nat.Prime 4201 := by norm_num
private lemma p4211 : Nat.Prime 4211 := by norm_num
private lemma p4217 : Nat.Prime 4217 := by norm_num
private lemma p4219 : Nat.Prime 4219 := by norm_num
private lemma p4229 : Nat.Prime 4229 := by norm_num
private lemma p4231 : Nat.Prime 4231 := by norm_num
private lemma p4241 : Nat.Prime 4241 := by norm_num
private lemma p4243 : Nat.Prime 4243 := by norm_num
private lemma p4253 : Nat.Prime 4253 := by norm_num
private lemma p4259 : Nat.Prime 4259 := by norm_num
private lemma p4261 : Nat.Prime 4261 := by norm_num
private lemma p4271 : Nat.Prime 4271 := by norm_num
private lemma p4273 : Nat.Prime 4273 := by norm_num
private lemma p4283 : Nat.Prime 4283 := by norm_num
private lemma p4289 : Nat.Prime 4289 := by norm_num
private lemma p4297 : Nat.Prime 4297 := by norm_num
private lemma p4327 : Nat.Prime 4327 := by norm_num
private lemma p4337 : Nat.Prime 4337 := by norm_num
private lemma p4339 : Nat.Prime 4339 := by norm_num
private lemma p4349 : Nat.Prime 4349 := by norm_num
private lemma p4357 : Nat.Prime 4357 := by norm_num
private lemma p4363 : Nat.Prime 4363 := by norm_num
private lemma p4373 : Nat.Prime 4373 := by norm_num
private lemma p4391 : Nat.Prime 4391 := by norm_num
private lemma p4397 : Nat.Prime 4397 := by norm_num
private lemma p4409 : Nat.Prime 4409 := by norm_num
private lemma p4421 : Nat.Prime 4421 := by norm_num
private lemma p4423 : Nat.Prime 4423 := by norm_num
private lemma p4441 : Nat.Prime 4441 := by norm_num
private lemma p4447 : Nat.Prime 4447 := by norm_num
private lemma p4451 : Nat.Prime 4451 := by norm_num
private lemma p4457 : Nat.Prime 4457 := by norm_num
private lemma p4463 : Nat.Prime 4463 := by norm_num
private lemma p4481 : Nat.Prime 4481 := by norm_num
private lemma p4483 : Nat.Prime 4483 := by norm_num
private lemma p4493 : Nat.Prime 4493 := by norm_num
private lemma p4507 : Nat.Prime 4507 := by norm_num
private lemma p4513 : Nat.Prime 4513 := by norm_num
private lemma p4517 : Nat.Prime 4517 := by norm_num
private lemma p4519 : Nat.Prime 4519 := by norm_num
private lemma p4523 : Nat.Prime 4523 := by norm_num
private lemma p4547 : Nat.Prime 4547 := by norm_num
private lemma p4549 : Nat.Prime 4549 := by norm_num
private lemma p4561 : Nat.Prime 4561 := by norm_num
private lemma p4567 : Nat.Prime 4567 := by norm_num
private lemma p4583 : Nat.Prime 4583 := by norm_num
private lemma p4591 : Nat.Prime 4591 := by norm_num
private lemma p4597 : Nat.Prime 4597 := by norm_num
private lemma p4603 : Nat.Prime 4603 := by norm_num
private lemma p4621 : Nat.Prime 4621 := by norm_num
private lemma p4637 : Nat.Prime 4637 := by norm_num
private lemma p4639 : Nat.Prime 4639 := by norm_num
private lemma p4643 : Nat.Prime 4643 := by norm_num
private lemma p4649 : Nat.Prime 4649 := by norm_num
private lemma p4651 : Nat.Prime 4651 := by norm_num
private lemma p4657 : Nat.Prime 4657 := by norm_num
private lemma p4663 : Nat.Prime 4663 := by norm_num
private lemma p4673 : Nat.Prime 4673 := by norm_num
private lemma p4679 : Nat.Prime 4679 := by norm_num
private lemma p4691 : Nat.Prime 4691 := by norm_num
private lemma p4703 : Nat.Prime 4703 := by norm_num
private lemma p4721 : Nat.Prime 4721 := by norm_num
private lemma p4723 : Nat.Prime 4723 := by norm_num
private lemma p4729 : Nat.Prime 4729 := by norm_num
private lemma p4733 : Nat.Prime 4733 := by norm_num
private lemma p4751 : Nat.Prime 4751 := by norm_num
private lemma p4759 : Nat.Prime 4759 := by norm_num
private lemma p4783 : Nat.Prime 4783 := by norm_num
private lemma p4787 : Nat.Prime 4787 := by norm_num
private lemma p4789 : Nat.Prime 4789 := by norm_num
private lemma p4793 : Nat.Prime 4793 := by norm_num
private lemma p4799 : Nat.Prime 4799 := by norm_num
private lemma p4801 : Nat.Prime 4801 := by norm_num
private lemma p4813 : Nat.Prime 4813 := by norm_num
private lemma p4817 : Nat.Prime 4817 := by norm_num
private lemma p4831 : Nat.Prime 4831 := by norm_num
private lemma p4861 : Nat.Prime 4861 := by norm_num
private lemma p4871 : Nat.Prime 4871 := by norm_num
private lemma p4877 : Nat.Prime 4877 := by norm_num
private lemma p4889 : Nat.Prime 4889 := by norm_num
private lemma p4903 : Nat.Prime 4903 := by norm_num
private lemma p4909 : Nat.Prime 4909 := by norm_num
private lemma p4919 : Nat.Prime 4919 := by norm_num
private lemma p4931 : Nat.Prime 4931 := by norm_num
private lemma p4933 : Nat.Prime 4933 := by norm_num
private lemma p4937 : Nat.Prime 4937 := by norm_num
private lemma p4943 : Nat.Prime 4943 := by norm_num
private lemma p4951 : Nat.Prime 4951 := by norm_num
private lemma p4957 : Nat.Prime 4957 := by norm_num
private lemma p4967 : Nat.Prime 4967 := by norm_num
private lemma p4969 : Nat.Prime 4969 := by norm_num
private lemma p4973 : Nat.Prime 4973 := by norm_num
private lemma p4987 : Nat.Prime 4987 := by norm_num
private lemma p4993 : Nat.Prime 4993 := by norm_num
private lemma p4999 : Nat.Prime 4999 := by norm_num
private lemma p5003 : Nat.Prime 5003 := by norm_num
private lemma p5009 : Nat.Prime 5009 := by norm_num
private lemma p5011 : Nat.Prime 5011 := by norm_num
private lemma p5021 : Nat.Prime 5021 := by norm_num
private lemma p5023 : Nat.Prime 5023 := by norm_num
private lemma p5039 : Nat.Prime 5039 := by norm_num
private lemma p5051 : Nat.Prime 5051 := by norm_num
private lemma p5059 : Nat.Prime 5059 := by norm_num
private lemma p5077 : Nat.Prime 5077 := by norm_num
private lemma p5081 : Nat.Prime 5081 := by norm_num
private lemma p5087 : Nat.Prime 5087 := by norm_num
private lemma p5099 : Nat.Prime 5099 := by norm_num
private lemma p5101 : Nat.Prime 5101 := by norm_num
private lemma p5107 : Nat.Prime 5107 := by norm_num
private lemma p5113 : Nat.Prime 5113 := by norm_num
private lemma p5119 : Nat.Prime 5119 := by norm_num
private lemma p5147 : Nat.Prime 5147 := by norm_num
private lemma p5153 : Nat.Prime 5153 := by norm_num
private lemma p5167 : Nat.Prime 5167 := by norm_num
private lemma p5171 : Nat.Prime 5171 := by norm_num
private lemma p5179 : Nat.Prime 5179 := by norm_num
private lemma p5189 : Nat.Prime 5189 := by norm_num
private lemma p5197 : Nat.Prime 5197 := by norm_num
private lemma p5209 : Nat.Prime 5209 := by norm_num
private lemma p5227 : Nat.Prime 5227 := by norm_num
private lemma p5231 : Nat.Prime 5231 := by norm_num
private lemma p5233 : Nat.Prime 5233 := by norm_num
private lemma p5237 : Nat.Prime 5237 := by norm_num
private lemma p5261 : Nat.Prime 5261 := by norm_num
private lemma p5273 : Nat.Prime 5273 := by norm_num
private lemma p5279 : Nat.Prime 5279 := by norm_num
private lemma p5281 : Nat.Prime 5281 := by norm_num
private lemma p5297 : Nat.Prime 5297 := by norm_num
private lemma p5303 : Nat.Prime 5303 := by norm_num
private lemma p5309 : Nat.Prime 5309 := by norm_num
private lemma p5323 : Nat.Prime 5323 := by norm_num
private lemma p5333 : Nat.Prime 5333 := by norm_num
private lemma p5347 : Nat.Prime 5347 := by norm_num
private lemma p5351 : Nat.Prime 5351 := by norm_num
private lemma p5381 : Nat.Prime 5381 := by norm_num
private lemma p5387 : Nat.Prime 5387 := by norm_num
private lemma p5393 : Nat.Prime 5393 := by norm_num
private lemma p5399 : Nat.Prime 5399 := by norm_num
private lemma p5407 : Nat.Prime 5407 := by norm_num
private lemma p5413 : Nat.Prime 5413 := by norm_num
private lemma p5417 : Nat.Prime 5417 := by norm_num
private lemma p5419 : Nat.Prime 5419 := by norm_num
private lemma p5431 : Nat.Prime 5431 := by norm_num
private lemma p5437 : Nat.Prime 5437 := by norm_num
private lemma p5441 : Nat.Prime 5441 := by norm_num
private lemma p5443 : Nat.Prime 5443 := by norm_num
private lemma p5449 : Nat.Prime 5449 := by norm_num
private lemma p5471 : Nat.Prime 5471 := by norm_num
private lemma p5477 : Nat.Prime 5477 := by norm_num
private lemma p5479 : Nat.Prime 5479 := by norm_num
private lemma p5483 : Nat.Prime 5483 := by norm_num
private lemma p5501 : Nat.Prime 5501 := by norm_num
private lemma p5503 : Nat.Prime 5503 := by norm_num
private lemma p5507 : Nat.Prime 5507 := by norm_num
private lemma p5519 : Nat.Prime 5519 := by norm_num
private lemma p5521 : Nat.Prime 5521 := by norm_num
private lemma p5527 : Nat.Prime 5527 := by norm_num
private lemma p5531 : Nat.Prime 5531 := by norm_num
private lemma p5557 : Nat.Prime 5557 := by norm_num
private lemma p5563 : Nat.Prime 5563 := by norm_num
private lemma p5569 : Nat.Prime 5569 := by norm_num
private lemma p5573 : Nat.Prime 5573 := by norm_num
private lemma p5581 : Nat.Prime 5581 := by norm_num
private lemma p5591 : Nat.Prime 5591 := by norm_num
private lemma p5623 : Nat.Prime 5623 := by norm_num
private lemma p5639 : Nat.Prime 5639 := by norm_num
private lemma p5641 : Nat.Prime 5641 := by norm_num
private lemma p5647 : Nat.Prime 5647 := by norm_num
private lemma p5651 : Nat.Prime 5651 := by norm_num
private lemma p5653 : Nat.Prime 5653 := by norm_num
private lemma p5657 : Nat.Prime 5657 := by norm_num
private lemma p5659 : Nat.Prime 5659 := by norm_num
private lemma p5669 : Nat.Prime 5669 := by norm_num
private lemma p5683 : Nat.Prime 5683 := by norm_num
private lemma p5689 : Nat.Prime 5689 := by norm_num
private lemma p5693 : Nat.Prime 5693 := by norm_num
private lemma p5701 : Nat.Prime 5701 := by norm_num
private lemma p5711 : Nat.Prime 5711 := by norm_num
private lemma p5717 : Nat.Prime 5717 := by norm_num
private lemma p5737 : Nat.Prime 5737 := by norm_num
private lemma p5741 : Nat.Prime 5741 := by norm_num
private lemma p5743 : Nat.Prime 5743 := by norm_num
private lemma p5749 : Nat.Prime 5749 := by norm_num
private lemma p5779 : Nat.Prime 5779 := by norm_num
private lemma p5783 : Nat.Prime 5783 := by norm_num
private lemma p5791 : Nat.Prime 5791 := by norm_num
private lemma p5801 : Nat.Prime 5801 := by norm_num
private lemma p5807 : Nat.Prime 5807 := by norm_num
private lemma p5813 : Nat.Prime 5813 := by norm_num
private lemma p5821 : Nat.Prime 5821 := by norm_num
private lemma p5827 : Nat.Prime 5827 := by norm_num
private lemma p5839 : Nat.Prime 5839 := by norm_num
private lemma p5843 : Nat.Prime 5843 := by norm_num
private lemma p5849 : Nat.Prime 5849 := by norm_num
private lemma p5851 : Nat.Prime 5851 := by norm_num
private lemma p5857 : Nat.Prime 5857 := by norm_num
private lemma p5861 : Nat.Prime 5861 := by norm_num
private lemma p5867 : Nat.Prime 5867 := by norm_num
private lemma p5869 : Nat.Prime 5869 := by norm_num
private lemma p5879 : Nat.Prime 5879 := by norm_num
private lemma p5881 : Nat.Prime 5881 := by norm_num
private lemma p5897 : Nat.Prime 5897 := by norm_num
private lemma p5903 : Nat.Prime 5903 := by norm_num
private lemma p5923 : Nat.Prime 5923 := by norm_num
private lemma p5927 : Nat.Prime 5927 := by norm_num
private lemma p5939 : Nat.Prime 5939 := by norm_num
private lemma p5953 : Nat.Prime 5953 := by norm_num
private lemma p5981 : Nat.Prime 5981 := by norm_num
private lemma p5987 : Nat.Prime 5987 := by norm_num

private lemma w4 : PW 4 7 := ws 2 w1 p2 (by norm_num) (by norm_num) rfl rfl
private lemma w12 : PW 12 28 := ws 1 w4 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w16 : PW 16 31 := ws 4 w1 p2 (by norm_num) (by norm_num) rfl rfl
private lemma w20 : PW 20 42 := ws 1 w4 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w2 : PW 2 3 := ws 1 w1 p2 (by norm_num) (by norm_num) rfl rfl
private lemma w18 : PW 18 39 := ws 2 w2 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w8 : PW 8 15 := ws 3 w1 p2 (by norm_num) (by norm_num) rfl rfl
private lemma w24 : PW 24 60 := ws 1 w8 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w28 : PW 28 56 := ws 1 w4 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w32 : PW 32 63 := ws 5 w1 p2 (by norm_num) (by norm_num) rfl rfl
private lemma w6 : PW 6 12 := ws 1 w2 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w30 : PW 30 72 := ws 1 w6 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w36 : PW 36 91 := ws 2 w4 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w40 : PW 40 90 := ws 1 w8 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w42 : PW 42 96 := ws 1 w6 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w48 : PW 48 124 := ws 1 w16 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w56 : PW 56 120 := ws 1 w8 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w54 : PW 54 120 := ws 3 w2 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w64 : PW 64 127 := ws 6 w1 p2 (by norm_num) (by norm_num) rfl rfl
private lemma w66 : PW 66 144 := ws 1 w6 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w72 : PW 72 195 := ws 2 w8 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w78 : PW 78 168 := ws 1 w6 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w80 : PW 80 186 := ws 1 w16 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w84 : PW 84 224 := ws 1 w12 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w88 : PW 88 180 := ws 1 w8 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w90 : PW 90 234 := ws 1 w18 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w100 : PW 100 217 := ws 2 w4 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w104 : PW 104 210 := ws 1 w8 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w96 : PW 96 252 := ws 1 w32 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w108 : PW 108 280 := ws 3 w4 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w112 : PW 112 248 := ws 1 w16 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w120 : PW 120 360 := ws 1 w24 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w132 : PW 132 336 := ws 1 w12 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w126 : PW 126 312 := ws 1 w18 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w140 : PW 140 336 := ws 1 w20 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w128 : PW 128 255 := ws 7 w1 p2 (by norm_num) (by norm_num) rfl rfl
private lemma w144 : PW 144 403 := ws 2 w16 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w156 : PW 156 392 := ws 1 w12 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w160 : PW 160 378 := ws 1 w32 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w162 : PW 162 363 := ws 4 w2 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w150 : PW 150 372 := ws 2 w6 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w168 : PW 168 480 := ws 1 w24 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w176 : PW 176 372 := ws 1 w16 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w180 : PW 180 546 := ws 1 w36 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w196 : PW 196 399 := ws 2 w4 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w200 : PW 200 465 := ws 2 w8 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w198 : PW 198 468 := ws 1 w18 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w204 : PW 204 504 := ws 1 w12 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w208 : PW 208 434 := ws 1 w16 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w216 : PW 216 600 := ws 3 w8 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w210 : PW 210 576 := ws 1 w30 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w228 : PW 228 560 := ws 1 w12 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w224 : PW 224 504 := ws 1 w32 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w234 : PW 234 546 := ws 1 w18 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w220 : PW 220 504 := ws 1 w20 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w240 : PW 240 744 := ws 1 w48 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w256 : PW 256 511 := ws 8 w1 p2 (by norm_num) (by norm_num) rfl rfl
private lemma w260 : PW 260 588 := ws 1 w20 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w252 : PW 252 728 := ws 1 w36 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w264 : PW 264 720 := ws 1 w24 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w272 : PW 272 558 := ws 1 w16 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w270 : PW 270 720 := ws 1 w54 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w276 : PW 276 672 := ws 1 w12 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w280 : PW 280 720 := ws 1 w40 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w288 : PW 288 819 := ws 2 w32 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w294 : PW 294 684 := ws 2 w6 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w300 : PW 300 868 := ws 2 w12 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w304 : PW 304 620 := ws 1 w16 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w312 : PW 312 840 := ws 1 w24 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w306 : PW 306 702 := ws 1 w18 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w320 : PW 320 762 := ws 1 w64 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w324 : PW 324 847 := ws 4 w4 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w308 : PW 308 672 := ws 1 w28 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w336 : PW 336 992 := ws 1 w48 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w340 : PW 340 756 := ws 1 w20 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w342 : PW 342 780 := ws 1 w18 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w330 : PW 330 864 := ws 1 w30 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w352 : PW 352 756 := ws 1 w32 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w348 : PW 348 840 := ws 1 w12 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w360 : PW 360 1170 := ws 1 w72 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w364 : PW 364 784 := ws 1 w28 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w378 : PW 378 960 := ws 1 w54 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w380 : PW 380 840 := ws 1 w20 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w384 : PW 384 1020 := ws 1 w128 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w392 : PW 392 855 := ws 2 w8 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w390 : PW 390 1008 := ws 1 w30 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w368 : PW 368 744 := ws 1 w16 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w400 : PW 400 961 := ws 2 w16 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w396 : PW 396 1092 := ws 1 w36 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w408 : PW 408 1080 := ws 1 w24 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w414 : PW 414 936 := ws 1 w18 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w416 : PW 416 882 := ws 1 w32 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w60 : PW 60 168 := ws 1 w12 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w420 : PW 420 1344 := ws 1 w60 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w432 : PW 432 1240 := ws 3 w16 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w440 : PW 440 1080 := ws 1 w40 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w448 : PW 448 1016 := ws 1 w64 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w450 : PW 450 1209 := ws 2 w18 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w460 : PW 460 1008 := ws 1 w20 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w464 : PW 464 930 := ws 1 w16 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w456 : PW 456 1200 := ws 1 w24 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w468 : PW 468 1274 := ws 1 w36 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w462 : PW 462 1152 := ws 1 w42 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w476 : PW 476 1008 := ws 1 w28 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w486 : PW 486 1092 := ws 5 w2 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w480 : PW 480 1512 := ws 1 w96 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w496 : PW 496 992 := ws 1 w16 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w504 : PW 504 1560 := ws 1 w72 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w500 : PW 500 1092 := ws 3 w4 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w512 : PW 512 1023 := ws 9 w1 p2 (by norm_num) (by norm_num) rfl rfl
private lemma w510 : PW 510 1296 := ws 1 w30 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w520 : PW 520 1260 := ws 1 w40 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w528 : PW 528 1488 := ws 1 w48 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w522 : PW 522 1170 := ws 1 w18 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w532 : PW 532 1120 := ws 1 w28 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w544 : PW 544 1134 := ws 1 w32 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w546 : PW 546 1344 := ws 1 w42 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w552 : PW 552 1440 := ws 1 w24 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w540 : PW 540 1680 := ws 1 w108 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w560 : PW 560 1488 := ws 1 w80 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w558 : PW 558 1248 := ws 1 w18 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w570 : PW 570 1440 := ws 1 w30 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w576 : PW 576 1651 := ws 2 w64 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w580 : PW 580 1260 := ws 1 w20 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w588 : PW 588 1596 := ws 2 w12 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w594 : PW 594 1440 := ws 1 w54 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w600 : PW 600 1860 := ws 2 w24 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w608 : PW 608 1260 := ws 1 w32 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w612 : PW 612 1638 := ws 1 w36 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w616 : PW 616 1440 := ws 1 w56 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w620 : PW 620 1344 := ws 1 w20 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w624 : PW 624 1736 := ws 1 w48 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w630 : PW 630 1872 := ws 1 w90 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w644 : PW 644 1344 := ws 1 w28 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w648 : PW 648 1815 := ws 4 w8 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w640 : PW 640 1530 := ws 1 w128 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w660 : PW 660 2016 := ws 1 w60 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w666 : PW 666 1482 := ws 1 w18 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w680 : PW 680 1620 := ws 1 w40 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w672 : PW 672 2016 := ws 1 w96 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w684 : PW 684 1820 := ws 1 w36 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w690 : PW 690 1728 := ws 1 w30 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w696 : PW 696 1800 := ws 1 w24 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w704 : PW 704 1524 := ws 1 w64 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w702 : PW 702 1680 := ws 1 w54 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w714 : PW 714 1728 := ws 1 w42 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w700 : PW 700 1736 := ws 1 w100 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w720 : PW 720 2418 := ws 1 w144 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w726 : PW 726 1596 := ws 2 w6 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w736 : PW 736 1512 := ws 1 w32 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w740 : PW 740 1596 := ws 1 w20 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w744 : PW 744 1920 := ws 1 w24 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w750 : PW 750 1872 := ws 3 w6 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w756 : PW 756 2240 := ws 1 w108 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w760 : PW 760 1800 := ws 1 w40 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w728 : PW 728 1680 := ws 1 w56 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w768 : PW 768 2044 := ws 1 w256 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w780 : PW 780 2352 := ws 1 w60 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w784 : PW 784 1767 := ws 2 w16 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w792 : PW 792 2340 := ws 1 w72 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w800 : PW 800 1953 := ws 2 w32 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w798 : PW 798 1920 := ws 1 w42 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w812 : PW 812 1680 := ws 1 w28 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w816 : PW 816 2232 := ws 1 w48 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w820 : PW 820 1764 := ws 1 w20 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w828 : PW 828 2184 := ws 1 w36 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w832 : PW 832 1778 := ws 1 w64 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w840 : PW 840 2880 := ws 1 w120 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w860 : PW 860 1848 := ws 1 w20 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w864 : PW 864 2520 := ws 3 w32 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w868 : PW 868 1792 := ws 1 w28 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w870 : PW 870 2160 := ws 1 w30 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w880 : PW 880 2232 := ws 1 w80 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w882 : PW 882 2223 := ws 2 w18 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w858 : PW 858 2016 := ws 1 w66 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w888 : PW 888 2280 := ws 1 w24 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w896 : PW 896 2040 := ws 1 w128 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w900 : PW 900 2821 := ws 2 w36 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w912 : PW 912 2480 := ws 1 w48 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w918 : PW 918 2160 := ws 1 w54 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w924 : PW 924 2688 := ws 1 w84 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w920 : PW 920 2160 := ws 1 w40 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w930 : PW 930 2304 := ws 1 w30 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w936 : PW 936 2730 := ws 1 w72 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w928 : PW 928 1890 := ws 1 w32 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w952 : PW 952 2160 := ws 1 w56 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w192 : PW 192 508 := ws 1 w64 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w960 : PW 960 3048 := ws 1 w192 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w972 : PW 972 2548 := ws 5 w4 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w966 : PW 966 2304 := ws 1 w42 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w980 : PW 980 2394 := ws 2 w20 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w984 : PW 984 2520 := ws 1 w24 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w990 : PW 990 2808 := ws 1 w90 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w968 : PW 968 1995 := ws 2 w8 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w1000 : PW 1000 2340 := ws 3 w8 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w1014 : PW 1014 2196 := ws 2 w6 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w1008 : PW 1008 3224 := ws 1 w144 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w1024 : PW 1024 2047 := ws 10 w1 p2 (by norm_num) (by norm_num) rfl rfl
private lemma w1026 : PW 1026 2400 := ws 1 w54 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w1036 : PW 1036 2128 := ws 1 w28 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w1032 : PW 1032 2640 := ws 1 w24 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w1040 : PW 1040 2604 := ws 1 w80 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w1044 : PW 1044 2730 := ws 1 w36 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w1056 : PW 1056 3024 := ws 1 w96 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w1064 : PW 1064 2400 := ws 1 w56 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w1050 : PW 1050 2976 := ws 1 w150 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w1080 : PW 1080 3600 := ws 1 w216 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w1092 : PW 1092 3136 := ws 1 w84 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w992 : PW 992 2016 := ws 1 w32 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w1100 : PW 1100 2604 := ws 1 w100 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w1104 : PW 1104 2976 := ws 1 w48 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w1110 : PW 1110 2736 := ws 1 w30 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w1120 : PW 1120 3024 := ws 1 w160 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w1088 : PW 1088 2286 := ws 1 w64 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w1122 : PW 1122 2592 := ws 1 w66 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w1116 : PW 1116 2912 := ws 1 w36 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w1128 : PW 1128 2880 := ws 1 w24 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w1134 : PW 1134 2904 := ws 1 w162 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w1140 : PW 1140 3360 := ws 1 w60 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w1160 : PW 1160 2700 := ws 1 w40 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w1152 : PW 1152 3315 := ws 2 w128 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w1170 : PW 1170 3276 := ws 1 w90 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w1148 : PW 1148 2352 := ws 1 w28 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w1176 : PW 1176 3420 := ws 2 w24 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w1144 : PW 1144 2520 := ws 1 w88 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w1184 : PW 1184 2394 := ws 1 w32 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w1188 : PW 1188 3360 := ws 1 w108 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w1204 : PW 1204 2464 := ws 1 w28 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w1200 : PW 1200 3844 := ws 2 w48 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w1216 : PW 1216 2540 := ws 1 w64 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w1218 : PW 1218 2880 := ws 1 w42 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w1224 : PW 1224 3510 := ws 1 w72 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w1232 : PW 1232 2976 := ws 1 w112 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w1230 : PW 1230 3024 := ws 1 w30 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w1240 : PW 1240 2880 := ws 1 w40 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w1242 : PW 1242 2880 := ws 1 w54 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w1254 : PW 1254 2880 := ws 1 w66 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w1248 : PW 1248 3528 := ws 1 w96 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w1260 : PW 1260 4368 := ws 1 w180 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w1280 : PW 1280 3066 := ws 1 w256 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w1272 : PW 1272 3240 := ws 1 w24 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w1288 : PW 1288 2880 := ws 1 w56 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w1290 : PW 1290 3168 := ws 1 w30 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w1296 : PW 1296 3751 := ws 4 w16 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w1300 : PW 1300 3038 := ws 1 w100 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w1302 : PW 1302 3072 := ws 1 w42 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w1312 : PW 1312 2646 := ws 1 w32 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w1316 : PW 1316 2688 := ws 1 w28 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w1326 : PW 1326 3024 := ws 1 w78 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w1332 : PW 1332 3458 := ws 1 w36 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w1320 : PW 1320 4320 := ws 1 w120 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w1344 : PW 1344 4064 := ws 1 w192 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w1350 : PW 1350 3720 := ws 2 w54 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w1368 : PW 1368 3900 := ws 1 w72 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w1372 : PW 1372 2800 := ws 3 w4 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w1376 : PW 1376 2772 := ws 1 w32 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w1380 : PW 1380 4032 := ws 1 w60 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w1386 : PW 1386 3744 := ws 1 w126 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w1360 : PW 1360 3348 := ws 1 w80 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w1392 : PW 1392 3720 := ws 1 w48 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w1404 : PW 1404 3920 := ws 1 w108 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w1400 : PW 1400 3720 := ws 1 w200 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w1410 : PW 1410 3456 := ws 1 w30 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w1416 : PW 1416 3600 := ws 1 w24 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w1428 : PW 1428 4032 := ws 1 w84 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w1440 : PW 1440 4914 := ws 1 w288 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w1408 : PW 1408 3060 := ws 1 w128 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w1452 : PW 1452 3724 := ws 2 w12 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w1456 : PW 1456 3472 := ws 1 w112 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w1458 : PW 1458 3279 := ws 6 w2 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w1464 : PW 1464 3720 := ws 1 w24 p61 (by norm_num) (by norm_num) rfl rfl
private lemma w1476 : PW 1476 3822 := ws 1 w36 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w1472 : PW 1472 3048 := ws 1 w64 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w1484 : PW 1484 3024 := ws 1 w28 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w1470 : PW 1470 4104 := ws 2 w30 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w1488 : PW 1488 3968 := ws 1 w48 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w1496 : PW 1496 3240 := ws 1 w88 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w1500 : PW 1500 4368 := ws 3 w12 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w1504 : PW 1504 3024 := ws 1 w32 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w1518 : PW 1518 3456 := ws 1 w66 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w1512 : PW 1512 4800 := ws 1 w216 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w1530 : PW 1530 4212 := ws 1 w90 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w1536 : PW 1536 4092 := ws 1 w512 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w1520 : PW 1520 3720 := ws 1 w80 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w1548 : PW 1548 4004 := ws 1 w36 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w1540 : PW 1540 4032 := ws 1 w140 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w1554 : PW 1554 3648 := ws 1 w42 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w1560 : PW 1560 5040 := ws 1 w120 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w1566 : PW 1566 3600 := ws 1 w54 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w1568 : PW 1568 3591 := ws 2 w32 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w1584 : PW 1584 4836 := ws 1 w144 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w1590 : PW 1590 3888 := ws 1 w30 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w1600 : PW 1600 3937 := ws 2 w64 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w1596 : PW 1596 4480 := ws 1 w84 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w1624 : PW 1624 3600 := ws 1 w56 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w1620 : PW 1620 5082 := ws 1 w324 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w1632 : PW 1632 4536 := ws 1 w96 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w1640 : PW 1640 3780 := ws 1 w40 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w1638 : PW 1638 4368 := ws 1 w126 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w1650 : PW 1650 4464 := ws 1 w150 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w1664 : PW 1664 3570 := ws 1 w128 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w1672 : PW 1672 3600 := ws 1 w88 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w1674 : PW 1674 3840 := ws 1 w54 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w1680 : PW 1680 5952 := ws 1 w240 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w1696 : PW 1696 3402 := ws 1 w32 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w1700 : PW 1700 3906 := ws 1 w100 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w1692 : PW 1692 4368 := ws 1 w36 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w1710 : PW 1710 4680 := ws 1 w90 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w1716 : PW 1716 4704 := ws 1 w132 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w1656 : PW 1656 4680 := ws 1 w72 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w1720 : PW 1720 3960 := ws 1 w40 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w1728 : PW 1728 5080 := ws 3 w64 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w1736 : PW 1736 3840 := ws 1 w56 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w1722 : PW 1722 4032 := ws 1 w42 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w1740 : PW 1740 5040 := ws 1 w60 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w1760 : PW 1760 4536 := ws 1 w160 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w1764 : PW 1764 5187 := ws 2 w36 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w1770 : PW 1770 4320 := ws 1 w30 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w1782 : PW 1782 4356 := ws 1 w162 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w1776 : PW 1776 4712 := ws 1 w48 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w1792 : PW 1792 4088 := ws 1 w256 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w1794 : PW 1794 4032 := ws 1 w78 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w1806 : PW 1806 4224 := ws 1 w42 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w1800 : PW 1800 6045 := ws 2 w72 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w1768 : PW 1768 3780 := ws 1 w104 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w1830 : PW 1830 4464 := ws 1 w30 p61 (by norm_num) (by norm_num) rfl rfl
private lemma w1820 : PW 1820 4704 := ws 1 w140 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w1836 : PW 1836 5040 := ws 1 w108 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w1824 : PW 1824 5040 := ws 1 w96 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w1840 : PW 1840 4464 := ws 1 w80 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w1848 : PW 1848 5760 := ws 1 w168 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w1860 : PW 1860 5376 := ws 1 w60 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w1872 : PW 1872 5642 := ws 1 w144 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w1880 : PW 1880 4320 := ws 1 w40 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w1888 : PW 1888 3780 := ws 1 w32 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w1890 : PW 1890 5760 := ws 1 w270 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w1904 : PW 1904 4464 := ws 1 w112 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w1900 : PW 1900 4340 := ws 1 w100 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w1908 : PW 1908 4914 := ws 1 w36 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w1914 : PW 1914 4320 := ws 1 w66 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w1920 : PW 1920 6120 := ws 1 w384 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w1936 : PW 1936 4123 := ws 2 w16 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w1932 : PW 1932 5376 := ws 1 w84 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w1952 : PW 1952 3906 := ws 1 w32 p61 (by norm_num) (by norm_num) rfl rfl
private lemma w1944 : PW 1944 5460 := ws 5 w8 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w1950 : PW 1950 5208 := ws 1 w150 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w1960 : PW 1960 5130 := ws 2 w40 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w1976 : PW 1976 4200 := ws 1 w104 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w1968 : PW 1968 5208 := ws 1 w48 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w1980 : PW 1980 6552 := ws 1 w180 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w1984 : PW 1984 4064 := ws 1 w64 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w1974 : PW 1974 4608 := ws 1 w42 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w2000 : PW 2000 4836 := ws 3 w16 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w1998 : PW 1998 4560 := ws 1 w54 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w2010 : PW 2010 4896 := ws 1 w30 p67 (by norm_num) (by norm_num) rfl rfl
private lemma w2016 : PW 2016 6552 := ws 1 w288 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w2024 : PW 2024 4320 := ws 1 w88 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w2028 : PW 2028 5124 := ws 2 w12 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w2040 : PW 2040 6480 := ws 1 w120 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w2046 : PW 2046 4608 := ws 1 w66 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w2058 : PW 2058 4800 := ws 3 w6 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w2052 : PW 2052 5600 := ws 1 w108 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w2048 : PW 2048 4095 := ws 11 w1 p2 (by norm_num) (by norm_num) rfl rfl
private lemma w2072 : PW 2072 4560 := ws 1 w56 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w2070 : PW 2070 5616 := ws 1 w90 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w2080 : PW 2080 5292 := ws 1 w160 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w2088 : PW 2088 5850 := ws 1 w72 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w2100 : PW 2100 6944 := ws 1 w300 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w2106 : PW 2106 5082 := ws 1 w162 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w2112 : PW 2112 6096 := ws 1 w192 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w2120 : PW 2120 4860 := ws 1 w40 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w2124 : PW 2124 5460 := ws 1 w36 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w2128 : PW 2128 4960 := ws 1 w112 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w2142 : PW 2142 5616 := ws 1 w126 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w2130 : PW 2130 5184 := ws 1 w30 p71 (by norm_num) (by norm_num) rfl rfl
private lemma w2156 : PW 2156 4788 := ws 1 w196 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w2160 : PW 2160 7440 := ws 1 w432 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w2184 : PW 2184 6720 := ws 1 w168 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w2178 : PW 2178 5187 := ws 2 w18 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w2176 : PW 2176 4590 := ws 1 w128 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w2190 : PW 2190 5328 := ws 1 w30 p73 (by norm_num) (by norm_num) rfl rfl
private lemma w2208 : PW 2208 6048 := ws 1 w96 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w2214 : PW 2214 5040 := ws 1 w54 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w2220 : PW 2220 6384 := ws 1 w60 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w2226 : PW 2226 5184 := ws 1 w42 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w2240 : PW 2240 6096 := ws 1 w320 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w2200 : PW 2200 5580 := ws 1 w200 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w2244 : PW 2244 6048 := ws 1 w132 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w2250 : PW 2250 6084 := ws 3 w18 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w2256 : PW 2256 5952 := ws 1 w48 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w2262 : PW 2262 5040 := ws 1 w78 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w2268 : PW 2268 6776 := ws 1 w324 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w2280 : PW 2280 7200 := ws 1 w120 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w2288 : PW 2288 5208 := ws 1 w176 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w2296 : PW 2296 5040 := ws 1 w56 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w2300 : PW 2300 5208 := ws 1 w100 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w2304 : PW 2304 6643 := ws 2 w256 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w2310 : PW 2310 6912 := ws 1 w210 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w2320 : PW 2320 5580 := ws 1 w80 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w2322 : PW 2322 5280 := ws 1 w54 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w2340 : PW 2340 7644 := ws 1 w180 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w2352 : PW 2352 7068 := ws 2 w48 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w2360 : PW 2360 5400 := ws 1 w40 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w2368 : PW 2368 4826 := ws 1 w64 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w2376 : PW 2376 7200 := ws 1 w216 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w2380 : PW 2380 6048 := ws 1 w140 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w2392 : PW 2392 5040 := ws 1 w104 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w2394 : PW 2394 6240 := ws 1 w126 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w2400 : PW 2400 7812 := ws 2 w96 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w2420 : PW 2420 5586 := ws 2 w20 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w2418 : PW 2418 5376 := ws 1 w78 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w2408 : PW 2408 5280 := ws 1 w56 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w2412 : PW 2412 6188 := ws 1 w36 p67 (by norm_num) (by norm_num) rfl rfl
private lemma w2430 : PW 2430 6552 := ws 1 w486 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w2440 : PW 2440 5580 := ws 1 w40 p61 (by norm_num) (by norm_num) rfl rfl
private lemma w2442 : PW 2442 5472 := ws 1 w66 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w2436 : PW 2436 6720 := ws 1 w84 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w2448 : PW 2448 7254 := ws 1 w144 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w2464 : PW 2464 6048 := ws 1 w224 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w2460 : PW 2460 7056 := ws 1 w60 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w2432 : PW 2432 5100 := ws 1 w128 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w2480 : PW 2480 5952 := ws 1 w80 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w2478 : PW 2478 5760 := ws 1 w42 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w2484 : PW 2484 6720 := ws 1 w108 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w2508 : PW 2508 6720 := ws 1 w132 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w2496 : PW 2496 7112 := ws 1 w192 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w2500 : PW 2500 5467 := ws 4 w4 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w2520 : PW 2520 9360 := ws 1 w360 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w2538 : PW 2538 5760 := ws 1 w54 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w2544 : PW 2544 6696 := ws 1 w48 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w2548 : PW 2548 5586 := ws 1 w196 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w2552 : PW 2552 5400 := ws 1 w88 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w2550 : PW 2550 6696 := ws 1 w150 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w2556 : PW 2556 6552 := ws 1 w36 p71 (by norm_num) (by norm_num) rfl rfl
private lemma w2560 : PW 2560 6138 := ws 1 w512 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w2562 : PW 2562 5952 := ws 1 w42 p61 (by norm_num) (by norm_num) rfl rfl
private lemma w2574 : PW 2574 6552 := ws 1 w198 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w2576 : PW 2576 5952 := ws 1 w112 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w2580 : PW 2580 7392 := ws 1 w60 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w2592 : PW 2592 7623 := ws 4 w32 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w2600 : PW 2600 6510 := ws 1 w200 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w2604 : PW 2604 7168 := ws 1 w84 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w2624 : PW 2624 5334 := ws 1 w64 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w2610 : PW 2610 7020 := ws 1 w90 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w2628 : PW 2628 6734 := ws 1 w36 p73 (by norm_num) (by norm_num) rfl rfl
private lemma w2632 : PW 2632 5760 := ws 1 w56 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w2640 : PW 2640 8928 := ws 1 w240 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w2652 : PW 2652 7056 := ws 1 w156 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w2646 : PW 2646 6840 := ws 2 w54 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w2660 : PW 2660 6720 := ws 1 w140 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w2664 : PW 2664 7410 := ws 1 w72 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w2680 : PW 2680 6120 := ws 1 w40 p67 (by norm_num) (by norm_num) rfl rfl
private lemma w2688 : PW 2688 8160 := ws 1 w384 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w2700 : PW 2700 8680 := ws 2 w108 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w2704 : PW 2704 5673 := ws 2 w16 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w2706 : PW 2706 6048 := ws 1 w66 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w2720 : PW 2720 6804 := ws 1 w160 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w2736 : PW 2736 8060 := ws 1 w144 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w2728 : PW 2728 5760 := ws 1 w88 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w2744 : PW 2744 6000 := ws 3 w8 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w2730 : PW 2730 8064 := ws 1 w210 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w2752 : PW 2752 5588 := ws 1 w64 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w2754 : PW 2754 6534 := ws 1 w162 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w2760 : PW 2760 8640 := ws 1 w120 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w2772 : PW 2772 8736 := ws 1 w252 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w2784 : PW 2784 7560 := ws 1 w96 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w2800 : PW 2800 7688 := ws 1 w400 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w2808 : PW 2808 8400 := ws 1 w216 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w2814 : PW 2814 6528 := ws 1 w42 p67 (by norm_num) (by norm_num) rfl rfl
private lemma w2816 : PW 2816 6132 := ws 1 w256 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w2820 : PW 2820 8064 := ws 1 w60 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w2840 : PW 2840 6480 := ws 1 w40 p71 (by norm_num) (by norm_num) rfl rfl
private lemma w2832 : PW 2832 7440 := ws 1 w48 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w2844 : PW 2844 7280 := ws 1 w36 p79 (by norm_num) (by norm_num) rfl rfl
private lemma w2850 : PW 2850 7440 := ws 1 w150 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w2856 : PW 2856 8640 := ws 1 w168 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w2860 : PW 2860 7056 := ws 1 w220 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w2862 : PW 2862 6480 := ws 1 w54 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w2886 : PW 2886 6384 := ws 1 w78 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w2880 : PW 2880 9906 := ws 1 w576 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w2900 : PW 2900 6510 := ws 1 w100 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w2898 : PW 2898 7488 := ws 1 w126 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w2904 : PW 2904 7980 := ws 2 w24 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w2912 : PW 2912 7056 := ws 1 w224 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w2920 : PW 2920 6660 := ws 1 w40 p73 (by norm_num) (by norm_num) rfl rfl
private lemma w2916 : PW 2916 7651 := ws 6 w4 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w2928 : PW 2928 7688 := ws 1 w48 p61 (by norm_num) (by norm_num) rfl rfl
private lemma w2944 : PW 2944 6120 := ws 1 w128 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w2940 : PW 2940 9576 := ws 2 w60 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w2960 : PW 2960 7068 := ws 1 w80 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w2952 : PW 2952 8190 := ws 1 w72 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w2964 : PW 2964 7840 := ws 1 w156 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w2968 : PW 2968 6480 := ws 1 w56 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w2970 : PW 2970 8640 := ws 1 w270 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w2976 : PW 2976 8064 := ws 1 w96 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w2982 : PW 2982 6912 := ws 1 w42 p71 (by norm_num) (by norm_num) rfl rfl
private lemma w2988 : PW 2988 7644 := ws 1 w36 p83 (by norm_num) (by norm_num) rfl rfl
private lemma w3008 : PW 3008 6096 := ws 1 w64 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w3016 : PW 3016 6300 := ws 1 w104 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w3024 : PW 3024 9920 := ws 1 w432 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w3000 : PW 3000 9360 := ws 3 w24 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w3040 : PW 3040 7560 := ws 1 w160 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w3042 : PW 3042 7137 := ws 2 w18 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w3036 : PW 3036 8064 := ws 1 w132 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w3066 : PW 3066 7104 := ws 1 w42 p73 (by norm_num) (by norm_num) rfl rfl
private lemma w3072 : PW 3072 8188 := ws 1 w1024 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w3060 : PW 3060 9828 := ws 1 w180 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w3078 : PW 3078 7260 := ws 1 w162 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w3080 : PW 3080 8640 := ws 1 w280 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w3096 : PW 3096 8580 := ws 1 w72 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w3100 : PW 3100 6944 := ws 1 w100 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w3102 : PW 3102 6912 := ws 1 w66 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w3108 : PW 3108 8512 := ws 1 w84 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w3120 : PW 3120 10416 := ws 1 w240 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w3132 : PW 3132 8400 := ws 1 w108 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w3136 : PW 3136 7239 := ws 2 w64 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w3150 : PW 3150 9672 := ws 1 w450 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w3168 : PW 3168 9828 := ws 1 w288 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w3160 : PW 3160 7200 := ws 1 w40 p79 (by norm_num) (by norm_num) rfl rfl
private lemma w3186 : PW 3186 7200 := ws 1 w54 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w3180 : PW 3180 9072 := ws 1 w60 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w3192 : PW 3192 9600 := ws 1 w168 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w3198 : PW 3198 7056 := ws 1 w78 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w3200 : PW 3200 7905 := ws 2 w128 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w3204 : PW 3204 8190 := ws 1 w36 p89 (by norm_num) (by norm_num) rfl rfl
private lemma w3220 : PW 3220 8064 := ws 1 w140 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w3224 : PW 3224 6720 := ws 1 w104 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w3216 : PW 3216 8432 := ws 1 w48 p67 (by norm_num) (by norm_num) rfl rfl
private lemma w3234 : PW 3234 8208 := ws 1 w294 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w3240 : PW 3240 10890 := ws 1 w648 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w3256 : PW 3256 6840 := ws 1 w88 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w3248 : PW 3248 7440 := ws 1 w112 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w3264 : PW 3264 9144 := ws 1 w192 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w3276 : PW 3276 10192 := ws 1 w252 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w3280 : PW 3280 7812 := ws 1 w80 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w3304 : PW 3304 7200 := ws 1 w56 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w3312 : PW 3312 9672 := ws 1 w144 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w3318 : PW 3318 7680 := ws 1 w42 p79 (by norm_num) (by norm_num) rfl rfl
private lemma w3320 : PW 3320 7560 := ws 1 w40 p83 (by norm_num) (by norm_num) rfl rfl
private lemma w3294 : PW 3294 7440 := ws 1 w54 p61 (by norm_num) (by norm_num) rfl rfl
private lemma w3328 : PW 3328 7154 := ws 1 w256 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w3332 : PW 3332 7182 := ws 1 w196 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w3330 : PW 3330 8892 := ws 1 w90 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w3300 : PW 3300 10416 := ws 1 w300 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w3348 : PW 3348 8960 := ws 1 w108 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w3344 : PW 3344 7440 := ws 1 w176 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w3354 : PW 3354 7392 := ws 1 w78 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w3366 : PW 3366 8424 := ws 1 w198 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w3360 : PW 3360 12096 := ws 1 w480 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w3380 : PW 3380 7686 := ws 2 w20 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w3392 : PW 3392 6858 := ws 1 w64 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w3384 : PW 3384 9360 := ws 1 w72 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w3388 : PW 3388 7448 := ws 2 w28 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w3400 : PW 3400 8370 := ws 1 w200 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w3402 : PW 3402 8736 := ws 1 w486 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w3416 : PW 3416 7440 := ws 1 w56 p61 (by norm_num) (by norm_num) rfl rfl
private lemma w3408 : PW 3408 8928 := ws 1 w48 p71 (by norm_num) (by norm_num) rfl rfl
private lemma w3420 : PW 3420 10920 := ws 1 w180 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w3440 : PW 3440 8184 := ws 1 w80 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w3432 : PW 3432 10080 := ws 1 w264 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w3444 : PW 3444 9408 := ws 1 w84 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w3456 : PW 3456 10200 := ws 3 w128 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w3450 : PW 3450 8928 := ws 1 w150 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w3468 : PW 3468 8596 := ws 2 w12 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w3472 : PW 3472 7936 := ws 1 w112 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w3480 : PW 3480 10800 := ws 1 w120 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w3486 : PW 3486 8064 := ws 1 w42 p83 (by norm_num) (by norm_num) rfl rfl
private lemma w3498 : PW 3498 7776 := ws 1 w66 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w3504 : PW 3504 9176 := ws 1 w48 p73 (by norm_num) (by norm_num) rfl rfl
private lemma w3510 : PW 3510 10080 := ws 1 w270 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w3520 : PW 3520 9144 := ws 1 w320 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w3500 : PW 3500 8736 := ws 1 w500 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w3536 : PW 3536 7812 := ws 1 w208 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w3528 : PW 3528 11115 := ws 2 w72 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w3540 : PW 3540 10080 := ws 1 w60 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w3552 : PW 3552 9576 := ws 1 w96 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w3560 : PW 3560 8100 := ws 1 w40 p89 (by norm_num) (by norm_num) rfl rfl
private lemma w3564 : PW 3564 10164 := ws 1 w324 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w3570 : PW 3570 10368 := ws 1 w210 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w3584 : PW 3584 8184 := ws 1 w512 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w3588 : PW 3588 9408 := ws 1 w156 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w3600 : PW 3600 12493 := ws 2 w144 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w3612 : PW 3612 9856 := ws 1 w84 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w3618 : PW 3618 8160 := ws 1 w54 p67 (by norm_num) (by norm_num) rfl rfl
private lemma w3630 : PW 3630 9576 := ws 2 w30 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w3640 : PW 3640 10080 := ws 1 w280 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w3608 : PW 3608 7560 := ws 1 w88 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w3648 : PW 3648 10160 := ws 1 w192 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w3654 : PW 3654 9360 := ws 1 w126 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w3666 : PW 3666 8064 := ws 1 w78 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w3660 : PW 3660 10416 := ws 1 w60 p61 (by norm_num) (by norm_num) rfl rfl
private lemma w3680 : PW 3680 9072 := ws 1 w160 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w3672 : PW 3672 10800 := ws 1 w216 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w3696 : PW 3696 11904 := ws 1 w336 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w3700 : PW 3700 8246 := ws 1 w100 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w3690 : PW 3690 9828 := ws 1 w90 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w3712 : PW 3712 7650 := ws 1 w128 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w3724 : PW 3724 7980 := ws 1 w196 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w3720 : PW 3720 11520 := ws 1 w120 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w3726 : PW 3726 8712 := ws 1 w162 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w3738 : PW 3738 8640 := ws 1 w42 p89 (by norm_num) (by norm_num) rfl rfl
private lemma w3740 : PW 3740 9072 := ws 1 w220 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w3744 : PW 3744 11466 := ws 1 w288 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w3750 : PW 3750 9372 := ws 4 w6 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w3752 : PW 3752 8160 := ws 1 w56 p67 (by norm_num) (by norm_num) rfl rfl
private lemma w3776 : PW 3776 7620 := ws 1 w64 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w3762 : PW 3762 9360 := ws 1 w198 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w3784 : PW 3784 7920 := ws 1 w88 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w3780 : PW 3780 13440 := ws 1 w540 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w3800 : PW 3800 9300 := ws 1 w200 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w3792 : PW 3792 9920 := ws 1 w48 p79 (by norm_num) (by norm_num) rfl rfl
private lemma w3808 : PW 3808 9072 := ws 1 w224 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w3816 : PW 3816 10530 := ws 1 w72 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w3828 : PW 3828 10080 := ws 1 w132 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w3822 : PW 3822 9576 := ws 1 w294 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w3834 : PW 3834 8640 := ws 1 w54 p71 (by norm_num) (by norm_num) rfl rfl
private lemma w3840 : PW 3840 12264 := ws 1 w768 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w3864 : PW 3864 11520 := ws 1 w168 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w3870 : PW 3870 10296 := ws 1 w90 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w3876 : PW 3876 10080 := ws 1 w204 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w3872 : PW 3872 8379 := ws 2 w32 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w3888 : PW 3888 11284 := ws 5 w16 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w3894 : PW 3894 8640 := ws 1 w66 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w3900 : PW 3900 12152 := ws 1 w300 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w3920 : PW 3920 10602 := ws 2 w80 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w3904 : PW 3904 7874 := ws 1 w64 p61 (by norm_num) (by norm_num) rfl rfl
private lemma w3906 : PW 3906 9984 := ws 1 w126 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w3936 : PW 3936 10584 := ws 1 w96 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w3948 : PW 3948 10752 := ws 1 w84 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w3942 : PW 3942 8880 := ws 1 w54 p73 (by norm_num) (by norm_num) rfl rfl
private lemma w3952 : PW 3952 8680 := ws 1 w208 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w3960 : PW 3960 14040 := ws 1 w360 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w3978 : PW 3978 9828 := ws 1 w234 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w3848 : PW 3848 7980 := ws 1 w104 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w3984 : PW 3984 10416 := ws 1 w48 p83 (by norm_num) (by norm_num) rfl rfl
private lemma w3996 : PW 3996 10640 := ws 1 w108 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w3976 : PW 3976 8640 := ws 1 w56 p71 (by norm_num) (by norm_num) rfl rfl
private lemma w4004 : PW 4004 9408 := ws 1 w308 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w4000 : PW 4000 9828 := ws 3 w32 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w3990 : PW 3990 11520 := ws 1 w210 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w4020 : PW 4020 11424 := ws 1 w60 p67 (by norm_num) (by norm_num) rfl rfl
private lemma w4026 : PW 4026 8928 := ws 1 w66 p61 (by norm_num) (by norm_num) rfl rfl
private lemma w4032 : PW 4032 13208 := ws 1 w576 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w3968 : PW 3968 8160 := ws 1 w128 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w4056 : PW 4056 10980 := ws 2 w24 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w4060 : PW 4060 10080 := ws 1 w140 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w4050 : PW 4050 11253 := ws 2 w162 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w4048 : PW 4048 8928 := ws 1 w176 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w4080 : PW 4080 13392 := ws 1 w240 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w4074 : PW 4074 9408 := ws 1 w42 p97 (by norm_num) (by norm_num) rfl rfl
private lemma w4096 : PW 4096 8191 := ws 12 w1 p2 (by norm_num) (by norm_num) rfl rfl
private lemma w4092 : PW 4092 10752 := ws 1 w132 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w4100 : PW 4100 9114 := ws 1 w100 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w4104 : PW 4104 12000 := ws 1 w216 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w4116 : PW 4116 11200 := ws 3 w12 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w4088 : PW 4088 8880 := ws 1 w56 p73 (by norm_num) (by norm_num) rfl rfl
private lemma w4136 : PW 4136 8640 := ws 1 w88 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w4134 : PW 4134 9072 := ws 1 w78 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w4128 : PW 4128 11088 := ws 1 w96 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w4140 : PW 4140 13104 := ws 1 w180 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w4144 : PW 4144 9424 := ws 1 w112 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w4160 : PW 4160 10668 := ws 1 w320 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w4158 : PW 4158 11520 := ws 1 w378 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w4180 : PW 4180 10080 := ws 1 w220 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w4176 : PW 4176 12090 := ws 1 w144 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w4212 : PW 4212 11858 := ws 1 w324 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w4224 : PW 4224 12240 := ws 1 w384 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w4230 : PW 4230 11232 := ws 1 w90 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w4240 : PW 4240 10044 := ws 1 w80 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w4248 : PW 4248 11700 := ws 1 w72 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w4256 : PW 4256 10080 := ws 1 w224 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w4200 : PW 4200 14880 := ws 1 w600 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w4264 : PW 4264 8820 := ws 1 w104 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w4266 : PW 4266 9600 := ws 1 w54 p79 (by norm_num) (by norm_num) rfl rfl
private lemma w4260 : PW 4260 12096 := ws 1 w60 p71 (by norm_num) (by norm_num) rfl rfl
private lemma w4272 : PW 4272 11160 := ws 1 w48 p89 (by norm_num) (by norm_num) rfl rfl
private lemma w4288 : PW 4288 8636 := ws 1 w64 p67 (by norm_num) (by norm_num) rfl rfl
private lemma w4284 : PW 4284 13104 := ws 1 w252 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w4290 : PW 4290 12096 := ws 1 w330 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w4300 : PW 4300 9548 := ws 1 w100 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w4312 : PW 4312 10260 := ws 1 w392 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w4332 : PW 4332 10668 := ws 2 w12 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w4340 : PW 4340 10752 := ws 1 w140 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w4320 : PW 4320 15120 := ws 1 w864 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w4352 : PW 4352 9198 := ws 1 w256 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w4350 : PW 4350 11160 := ws 1 w150 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w4356 : PW 4356 12103 := ws 2 w36 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w4368 : PW 4368 13888 := ws 1 w336 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w4374 : PW 4374 9840 := ws 7 w2 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w4380 : PW 4380 12432 := ws 1 w60 p73 (by norm_num) (by norm_num) rfl rfl
private lemma w4400 : PW 4400 11532 := ws 1 w400 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w4392 : PW 4392 12090 := ws 1 w72 p61 (by norm_num) (by norm_num) rfl rfl
private lemma w4416 : PW 4416 12192 := ws 1 w192 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w4424 : PW 4424 9600 := ws 1 w56 p79 (by norm_num) (by norm_num) rfl rfl
private lemma w4410 : PW 4410 13338 := ws 2 w90 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w4420 : PW 4420 10584 := ws 1 w260 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w4428 : PW 4428 11760 := ws 1 w108 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w4446 : PW 4446 10920 := ws 1 w234 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w4422 : PW 4422 9792 := ws 1 w66 p67 (by norm_num) (by norm_num) rfl rfl
private lemma w4452 : PW 4452 12096 := ws 1 w84 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w4440 : PW 4440 13680 := ws 1 w120 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w4464 : PW 4464 12896 := ws 1 w144 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w4488 : PW 4488 12960 := ws 1 w264 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w4480 : PW 4480 12240 := ws 1 w640 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w4482 : PW 4482 10080 := ws 1 w54 p83 (by norm_num) (by norm_num) rfl rfl
private lemma w4500 : PW 4500 14196 := ws 3 w36 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w4512 : PW 4512 12096 := ws 1 w96 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w4524 : PW 4524 11760 := ws 1 w156 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w4536 : PW 4536 14520 := ws 1 w648 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w4554 : PW 4554 11232 := ws 1 w198 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w4508 : PW 4508 9576 := ws 1 w196 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w4560 : PW 4560 14880 := ws 1 w240 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w4544 : PW 4544 9144 := ws 1 w64 p71 (by norm_num) (by norm_num) rfl rfl
private lemma w4590 : PW 4590 12960 := ws 1 w270 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w4600 : PW 4600 11160 := ws 1 w200 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w4576 : PW 4576 10584 := ws 1 w352 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w4602 : PW 4602 10080 := ws 1 w78 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w4608 : PW 4608 13299 := ws 2 w512 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w4592 : PW 4592 10416 := ws 1 w112 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w4624 : PW 4624 9517 := ws 2 w16 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w4620 : PW 4620 16128 := ws 1 w420 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w4640 : PW 4640 11340 := ws 1 w160 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w4644 : PW 4644 12320 := ws 1 w108 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w4648 : PW 4648 10080 := ws 1 w56 p83 (by norm_num) (by norm_num) rfl rfl
private lemma w4650 : PW 4650 11904 := ws 1 w150 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w4656 : PW 4656 12152 := ws 1 w48 p97 (by norm_num) (by norm_num) rfl rfl
private lemma w4662 : PW 4662 11856 := ws 1 w126 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w4664 : PW 4664 9720 := ws 1 w88 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w4680 : PW 4680 16380 := ws 1 w360 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w4686 : PW 4686 10368 := ws 1 w66 p71 (by norm_num) (by norm_num) rfl rfl
private lemma w4672 : PW 4672 9398 := ws 1 w64 p73 (by norm_num) (by norm_num) rfl rfl
private lemma w4698 : PW 4698 10890 := ws 1 w162 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w4692 : PW 4692 12096 := ws 1 w204 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w4704 : PW 4704 14364 := ws 2 w96 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w4732 : PW 4732 10248 := ws 2 w28 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w4720 : PW 4720 11160 := ws 1 w80 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w4736 : PW 4736 9690 := ws 1 w128 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w4740 : PW 4740 13440 := ws 1 w60 p79 (by norm_num) (by norm_num) rfl rfl
private lemma w4758 : PW 4758 10416 := ws 1 w78 p61 (by norm_num) (by norm_num) rfl rfl
private lemma w4752 : PW 4752 14880 := ws 1 w432 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w4700 : PW 4700 10416 := ws 1 w100 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w4770 : PW 4770 12636 := ws 1 w90 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w4760 : PW 4760 12960 := ws 1 w280 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w4788 : PW 4788 14560 := ws 1 w252 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w4800 : PW 4800 15748 := ws 2 w192 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w4806 : PW 4806 10800 := ws 1 w54 p89 (by norm_num) (by norm_num) rfl rfl
private lemma w4816 : PW 4816 10912 := ws 1 w112 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w4818 : PW 4818 10656 := ws 1 w66 p73 (by norm_num) (by norm_num) rfl rfl
private lemma w4824 : PW 4824 13260 := ws 1 w72 p67 (by norm_num) (by norm_num) rfl rfl
private lemma w4836 : PW 4836 12544 := ws 1 w156 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w4830 : PW 4830 13824 := ws 1 w210 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w4840 : PW 4840 11970 := ws 2 w40 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w4848 : PW 4848 12648 := ws 1 w48 p101 (by norm_num) (by norm_num) rfl rfl
private lemma w4864 : PW 4864 10220 := ws 1 w256 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w4880 : PW 4880 11532 := ws 1 w80 p61 (by norm_num) (by norm_num) rfl rfl
private lemma w4860 : PW 4860 15288 := ws 1 w972 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w4884 : PW 4884 12768 := ws 1 w132 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w4888 : PW 4888 10080 := ws 1 w104 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w4896 : PW 4896 14742 := ws 1 w288 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w4900 : PW 4900 12369 := ws 2 w100 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w4872 : PW 4872 14400 := ws 1 w168 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w4914 : PW 4914 13440 := ws 1 w378 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w4920 : PW 4920 15120 := ws 1 w120 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w4940 : PW 4940 11760 := ws 1 w260 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w4944 : PW 4944 12896 := ws 1 w48 p103 (by norm_num) (by norm_num) rfl rfl
private lemma w4950 : PW 4950 14508 := ws 1 w450 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w4956 : PW 4956 13440 := ws 1 w84 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w4960 : PW 4960 12096 := ws 1 w160 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w4784 : PW 4784 10416 := ws 1 w208 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w4968 : PW 4968 14400 := ws 1 w216 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w4980 : PW 4980 14112 := ws 1 w60 p83 (by norm_num) (by norm_num) rfl rfl
private lemma w4984 : PW 4984 10800 := ws 1 w56 p89 (by norm_num) (by norm_num) rfl rfl
private lemma w4992 : PW 4992 14280 := ws 1 w384 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w4998 : PW 4998 12312 := ws 1 w294 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w5000 : PW 5000 11715 := ws 4 w8 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w5016 : PW 5016 14400 := ws 1 w264 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w5022 : PW 5022 11616 := ws 1 w162 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w4928 : PW 4928 12192 := ws 1 w448 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w5040 : PW 5040 19344 := ws 1 w720 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w5056 : PW 5056 10160 := ws 1 w64 p79 (by norm_num) (by norm_num) rfl rfl
private lemma w5070 : PW 5070 13176 := ws 2 w30 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w5082 : PW 5082 12768 := ws 2 w42 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w5076 : PW 5076 13440 := ws 1 w108 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w5088 : PW 5088 13608 := ws 1 w96 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w5060 : PW 5060 12096 := ws 1 w220 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w5104 : PW 5104 11160 := ws 1 w176 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w5100 : PW 5100 15624 := ws 1 w300 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w5096 : PW 5096 11970 := ws 1 w392 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w5112 : PW 5112 14040 := ws 1 w72 p71 (by norm_num) (by norm_num) rfl rfl
private lemma w5120 : PW 5120 12282 := ws 1 w1024 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w5124 : PW 5124 13888 := ws 1 w84 p61 (by norm_num) (by norm_num) rfl rfl
private lemma w5130 : PW 5130 14400 := ws 1 w270 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w5136 : PW 5136 13392 := ws 1 w48 p107 (by norm_num) (by norm_num) rfl rfl
private lemma w5152 : PW 5152 12096 := ws 1 w224 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w5160 : PW 5160 15840 := ws 1 w120 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w5148 : PW 5148 15288 := ws 1 w396 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w5166 : PW 5166 13104 := ws 1 w126 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w5184 : PW 5184 15367 := ws 4 w64 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w5180 : PW 5180 12768 := ws 1 w140 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w5192 : PW 5192 10800 := ws 1 w88 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w5200 : PW 5200 13454 := ws 1 w400 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w5202 : PW 5202 11973 := ws 2 w18 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w5214 : PW 5214 11520 := ws 1 w66 p79 (by norm_num) (by norm_num) rfl rfl
private lemma w5208 : PW 5208 15360 := ws 1 w168 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w5220 : PW 5220 16380 := ws 1 w180 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w5168 : PW 5168 11160 := ws 1 w272 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w5232 : PW 5232 13640 := ws 1 w48 p109 (by norm_num) (by norm_num) rfl rfl
private lemma w5236 : PW 5236 12096 := ws 1 w308 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w5238 : PW 5238 11760 := ws 1 w54 p97 (by norm_num) (by norm_num) rfl rfl
private lemma w5244 : PW 5244 13440 := ws 1 w228 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w5248 : PW 5248 10710 := ws 1 w128 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w5250 : PW 5250 14976 := ws 1 w750 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w5264 : PW 5264 11904 := ws 1 w112 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w5256 : PW 5256 14430 := ws 1 w72 p73 (by norm_num) (by norm_num) rfl rfl
private lemma w5280 : PW 5280 18144 := ws 1 w480 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w5300 : PW 5300 11718 := ws 1 w100 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w5292 : PW 5292 15960 := ws 2 w108 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w5304 : PW 5304 15120 := ws 1 w312 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w5312 : PW 5312 10668 := ws 1 w64 p83 (by norm_num) (by norm_num) rfl rfl
private lemma w5310 : PW 5310 14040 := ws 1 w90 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w5320 : PW 5320 14400 := ws 1 w280 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w5328 : PW 5328 15314 := ws 1 w144 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w5340 : PW 5340 15120 := ws 1 w60 p89 (by norm_num) (by norm_num) rfl rfl
private lemma w5346 : PW 5346 13104 := ws 1 w486 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w5360 : PW 5360 12648 := ws 1 w80 p67 (by norm_num) (by norm_num) rfl rfl
private lemma w5368 : PW 5368 11160 := ws 1 w88 p61 (by norm_num) (by norm_num) rfl rfl
private lemma w5376 : PW 5376 16352 := ws 1 w768 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w5400 : PW 5400 18600 := ws 2 w216 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w5412 : PW 5412 14112 := ws 1 w132 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w5418 : PW 5418 13728 := ws 1 w126 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w5424 : PW 5424 14136 := ws 1 w48 p113 (by norm_num) (by norm_num) rfl rfl
private lemma w5440 : PW 5440 13716 := ws 1 w320 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w5432 : PW 5432 11760 := ws 1 w56 p97 (by norm_num) (by norm_num) rfl rfl
private lemma w5454 : PW 5454 12240 := ws 1 w54 p101 (by norm_num) (by norm_num) rfl rfl
private lemma w5456 : PW 5456 11904 := ws 1 w176 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w5460 : PW 5460 18816 := ws 1 w420 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w5478 : PW 5478 12096 := ws 1 w66 p83 (by norm_num) (by norm_num) rfl rfl
private lemma w5488 : PW 5488 12400 := ws 3 w16 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w5472 : PW 5472 16380 := ws 1 w288 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w5490 : PW 5490 14508 := ws 1 w90 p61 (by norm_num) (by norm_num) rfl rfl
private lemma w5504 : PW 5504 11220 := ws 1 w128 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w5508 : PW 5508 15246 := ws 1 w324 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w5512 : PW 5512 11340 := ws 1 w104 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w5500 : PW 5500 13104 := ws 1 w500 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w5520 : PW 5520 17856 := ws 1 w240 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w5538 : PW 5538 12096 := ws 1 w78 p71 (by norm_num) (by norm_num) rfl rfl
private lemma w5544 : PW 5544 18720 := ws 1 w504 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w5562 : PW 5562 12480 := ws 1 w54 p103 (by norm_num) (by norm_num) rfl rfl
private lemma w5550 : PW 5550 14136 := ws 1 w150 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w5568 : PW 5568 15240 := ws 1 w192 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w5580 : PW 5580 17472 := ws 1 w180 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w5586 : PW 5586 13680 := ws 1 w294 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w5600 : PW 5600 15624 := ws 1 w800 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w5610 : PW 5610 15552 := ws 1 w330 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w5628 : PW 5628 15232 := ws 1 w84 p67 (by norm_num) (by norm_num) rfl rfl
private lemma w5640 : PW 5640 17280 := ws 1 w120 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w5656 : PW 5656 12240 := ws 1 w56 p101 (by norm_num) (by norm_num) rfl rfl
private lemma w5616 : PW 5616 17360 := ws 1 w432 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w5664 : PW 5664 15120 := ws 1 w96 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w810 : PW 810 2178 := ws 1 w162 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w5670 : PW 5670 17424 := ws 1 w810 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w5676 : PW 5676 14784 := ws 1 w132 p43 (by norm_num) (by norm_num) rfl rfl
private lemma w5680 : PW 5680 13392 := ws 1 w80 p71 (by norm_num) (by norm_num) rfl rfl
private lemma w5688 : PW 5688 15600 := ws 1 w72 p79 (by norm_num) (by norm_num) rfl rfl
private lemma w5696 : PW 5696 11430 := ws 1 w64 p89 (by norm_num) (by norm_num) rfl rfl
private lemma w5694 : PW 5694 12432 := ws 1 w78 p73 (by norm_num) (by norm_num) rfl rfl
private lemma w5700 : PW 5700 17360 := ws 1 w300 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w5684 : PW 5684 11970 := ws 1 w196 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w5720 : PW 5720 15120 := ws 1 w440 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w5724 : PW 5724 15120 := ws 1 w108 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w5712 : PW 5712 17856 := ws 1 w336 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w5740 : PW 5740 14112 := ws 1 w140 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w5742 : PW 5742 14040 := ws 1 w198 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w5760 : PW 5760 19890 := ws 1 w1152 p5 (by norm_num) (by norm_num) rfl rfl
private lemma w5768 : PW 5768 12480 := ws 1 w56 p103 (by norm_num) (by norm_num) rfl rfl
private lemma w5772 : PW 5772 14896 := ws 1 w156 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w5796 : PW 5796 17472 := ws 1 w252 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w5778 : PW 5778 12960 := ws 1 w54 p107 (by norm_num) (by norm_num) rfl rfl
private lemma w5780 : PW 5780 12894 := ws 2 w20 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w5808 : PW 5808 16492 := ws 2 w48 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w5800 : PW 5800 13950 := ws 1 w200 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w5814 : PW 5814 14040 := ws 1 w306 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w5824 : PW 5824 14224 := ws 1 w448 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w5820 : PW 5820 16464 := ws 1 w60 p97 (by norm_num) (by norm_num) rfl rfl
private lemma w5832 : PW 5832 16395 := ws 6 w8 p3 (by norm_num) (by norm_num) rfl rfl
private lemma w5840 : PW 5840 13764 := ws 1 w80 p73 (by norm_num) (by norm_num) rfl rfl
private lemma w5852 : PW 5852 13440 := ws 1 w308 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w5850 : PW 5850 16926 := ws 1 w450 p13 (by norm_num) (by norm_num) rfl rfl
private lemma w5856 : PW 5856 15624 := ws 1 w96 p61 (by norm_num) (by norm_num) rfl rfl
private lemma w5874 : PW 5874 12960 := ws 1 w66 p89 (by norm_num) (by norm_num) rfl rfl
private lemma w5886 : PW 5886 13200 := ws 1 w54 p109 (by norm_num) (by norm_num) rfl rfl
private lemma w5888 : PW 5888 12264 := ws 1 w256 p23 (by norm_num) (by norm_num) rfl rfl
private lemma w5880 : PW 5880 20520 := ws 2 w120 p7 (by norm_num) (by norm_num) rfl rfl
private lemma w5900 : PW 5900 13020 := ws 1 w100 p59 (by norm_num) (by norm_num) rfl rfl
private lemma w5904 : PW 5904 16926 := ws 1 w144 p41 (by norm_num) (by norm_num) rfl rfl
private lemma w5896 : PW 5896 12240 := ws 1 w88 p67 (by norm_num) (by norm_num) rfl rfl
private lemma w5916 : PW 5916 15120 := ws 1 w204 p29 (by norm_num) (by norm_num) rfl rfl
private lemma w5928 : PW 5928 16800 := ws 1 w312 p19 (by norm_num) (by norm_num) rfl rfl
private lemma w5920 : PW 5920 14364 := ws 1 w160 p37 (by norm_num) (by norm_num) rfl rfl
private lemma w5922 : PW 5922 14976 := ws 1 w126 p47 (by norm_num) (by norm_num) rfl rfl
private lemma w5936 : PW 5936 13392 := ws 1 w112 p53 (by norm_num) (by norm_num) rfl rfl
private lemma w5940 : PW 5940 20160 := ws 1 w540 p11 (by norm_num) (by norm_num) rfl rfl
private lemma w5952 : PW 5952 16256 := ws 1 w192 p31 (by norm_num) (by norm_num) rfl rfl
private lemma w5964 : PW 5964 16128 := ws 1 w84 p71 (by norm_num) (by norm_num) rfl rfl
private lemma w5984 : PW 5984 13608 := ws 1 w352 p17 (by norm_num) (by norm_num) rfl rfl
private lemma w5992 : PW 5992 12960 := ws 1 w56 p107 (by norm_num) (by norm_num) rfl rfl
private lemma w5976 : PW 5976 16380 := ws 1 w72 p83 (by norm_num) (by norm_num) rfl rfl

private lemma c0 (n : ℕ) (l0 : 9 ≤ n) (r0 : n < 109) : 0 < a n := by
 rcases G n 59 with r1 | l1
 · rcases G n 34 with r2 | l2
   · rcases G n 21 with r3 | l3
     · rcases G n 15 with r4 | l4
       · rcases G n 12 with r5 | l5
         · rcases G n 10 with r6 | l6
           · exact L (E l0 r6) w12 p5 p7 rfl
           · rcases G n 11 with r7 | l7
             · exact L (E l6 r7) w16 p3 p13 rfl
             · exact L (E l7 r5) w16 p5 p11 rfl
         · rcases G n 13 with r6 | l6
           · exact L (E l5 r6) w20 p3 p17 rfl
           · rcases G n 14 with r7 | l7
             · exact L (E l6 r7) w18 p7 p11 rfl
             · exact L (E l7 r4) w20 p7 p13 rfl
       · rcases G n 18 with r5 | l5
         · rcases G n 16 with r6 | l6
           · exact L (E l4 r6) w24 p5 p19 rfl
           · rcases G n 17 with r7 | l7
             · exact L (E l6 r7) w24 p7 p17 rfl
             · exact L (E l7 r5) w28 p5 p23 rfl
         · rcases G n 19 with r6 | l6
           · exact L (E l5 r6) w32 p3 p29 rfl
           · rcases G n 20 with r7 | l7
             · exact L (E l6 r7) w30 p7 p23 rfl
             · exact L (E l7 r3) w28 p11 p17 rfl
     · rcases G n 27 with r4 | l4
       · rcases G n 24 with r5 | l5
         · rcases G n 22 with r6 | l6
           · exact L (E l3 r6) w36 p5 p31 rfl
           · rcases G n 23 with r7 | l7
             · exact L (E l6 r7) w40 p3 p37 rfl
             · exact L (E l7 r5) w32 p13 p19 rfl
         · rcases G n 25 with r6 | l6
           · exact L (E l5 r6) w42 p5 p37 rfl
           · rcases G n 26 with r7 | l7
             · exact L (E l6 r7) w36 p13 p23 rfl
             · exact L (E l7 r4) w40 p11 p29 rfl
       · rcases G n 30 with r5 | l5
         · rcases G n 28 with r6 | l6
           · exact L (E l4 r6) w48 p5 p43 rfl
           · rcases G n 29 with r7 | l7
             · exact L (E l6 r7) w48 p7 p41 rfl
             · exact L (E l7 r5) w40 p17 p23 rfl
         · rcases G n 32 with r6 | l6
           · rcases G n 31 with r7 | l7
             · exact L (E l5 r7) w56 p3 p53 rfl
             · exact L (E l7 r6) w54 p7 p47 rfl
           · rcases G n 33 with r7 | l7
             · exact L (E l6 r7) w40 p23 p17 rfl
             · exact L (E l7 r2) w54 p11 p43 rfl
   · rcases G n 46 with r3 | l3
     · rcases G n 40 with r4 | l4
       · rcases G n 37 with r5 | l5
         · rcases G n 35 with r6 | l6
           · exact L (E l2 r6) w64 p3 p61 rfl
           · rcases G n 36 with r7 | l7
             · exact L (E l6 r7) w64 p5 p59 rfl
             · exact L (E l7 r5) w66 p5 p61 rfl
         · rcases G n 38 with r6 | l6
           · exact L (E l5 r6) w66 p7 p59 rfl
           · rcases G n 39 with r7 | l7
             · exact L (E l6 r7) w64 p11 p53 rfl
             · exact L (E l7 r4) w72 p5 p67 rfl
       · rcases G n 43 with r5 | l5
         · rcases G n 41 with r6 | l6
           · exact L (E l4 r6) w66 p13 p53 rfl
           · rcases G n 42 with r7 | l7
             · exact L (E l6 r7) w64 p17 p47 rfl
             · exact L (E l7 r5) w78 p5 p73 rfl
         · rcases G n 44 with r6 | l6
           · exact L (E l5 r6) w78 p7 p71 rfl
           · rcases G n 45 with r7 | l7
             · exact L (E l6 r7) w80 p7 p73 rfl
             · exact L (E l7 r3) w84 p5 p79 rfl
     · rcases G n 52 with r4 | l4
       · rcases G n 49 with r5 | l5
         · rcases G n 47 with r6 | l6
           · exact L (E l3 r6) w72 p19 p53 rfl
           · rcases G n 48 with r7 | l7
             · exact L (E l6 r7) w88 p5 p83 rfl
             · exact L (E l7 r5) w84 p11 p73 rfl
         · rcases G n 50 with r6 | l6
           · exact L (E l5 r6) w90 p7 p83 rfl
           · rcases G n 51 with r7 | l7
             · exact L (E l6 r7) w80 p19 p61 rfl
             · exact L (E l7 r4) w90 p11 p79 rfl
       · rcases G n 55 with r5 | l5
         · rcases G n 53 with r6 | l6
           · exact L (E l4 r6) w100 p3 p97 rfl
           · rcases G n 54 with r7 | l7
             · exact L (E l6 r7) w88 p17 p71 rfl
             · exact L (E l7 r5) w104 p3 p101 rfl
         · rcases G n 57 with r6 | l6
           · rcases G n 56 with r7 | l7
             · exact L (E l5 r7) w96 p13 p83 rfl
             · exact L (E l7 r6) w104 p7 p97 rfl
           · rcases G n 58 with r7 | l7
             · exact L (E l6 r7) w108 p5 p103 rfl
             · exact L (E l7 r1) w112 p3 p109 rfl
 · rcases G n 84 with r2 | l2
   · rcases G n 71 with r3 | l3
     · rcases G n 65 with r4 | l4
       · rcases G n 62 with r5 | l5
         · rcases G n 60 with r6 | l6
           · exact L (E l1 r6) w112 p5 p107 rfl
           · rcases G n 61 with r7 | l7
             · exact L (E l6 r7) w108 p11 p97 rfl
             · exact L (E l7 r5) w90 p31 p59 rfl
         · rcases G n 63 with r6 | l6
           · exact L (E l5 r6) w112 p11 p101 rfl
           · rcases G n 64 with r7 | l7
             · exact L (E l6 r7) w96 p29 p67 rfl
             · exact L (E l7 r4) w120 p7 p113 rfl
       · rcases G n 68 with r5 | l5
         · rcases G n 66 with r6 | l6
           · exact L (E l4 r6) w100 p29 p71 rfl
           · rcases G n 67 with r7 | l7
             · exact L (E l6 r7) w120 p11 p109 rfl
             · exact L (E l7 r5) w120 p13 p107 rfl
         · rcases G n 69 with r6 | l6
           · exact L (E l5 r6) w112 p23 p89 rfl
           · rcases G n 70 with r7 | l7
             · exact L (E l6 r7) w132 p5 p127 rfl
             · exact L (E l7 r3) w126 p13 p113 rfl
     · rcases G n 77 with r4 | l4
       · rcases G n 74 with r5 | l5
         · rcases G n 72 with r6 | l6
           · exact L (E l3 r6) w112 p29 p83 rfl
           · rcases G n 73 with r7 | l7
             · exact L (E l6 r7) w140 p3 p137 rfl
             · exact L (E l7 r5) w126 p19 p107 rfl
         · rcases G n 75 with r6 | l6
           · exact L (E l5 r6) w128 p19 p109 rfl
           · rcases G n 76 with r7 | l7
             · exact L (E l6 r7) w144 p5 p139 rfl
             · exact L (E l7 r4) w144 p7 p137 rfl
       · rcases G n 80 with r5 | l5
         · rcases G n 78 with r6 | l6
           · exact L (E l4 r6) w140 p13 p127 rfl
           · rcases G n 79 with r7 | l7
             · exact L (E l6 r7) w132 p23 p109 rfl
             · exact L (E l7 r5) w144 p13 p131 rfl
         · rcases G n 82 with r6 | l6
           · rcases G n 81 with r7 | l7
             · exact L (E l5 r7) w128 p31 p97 rfl
             · exact L (E l7 r6) w156 p5 p151 rfl
           · rcases G n 83 with r7 | l7
             · exact L (E l6 r7) w160 p3 p157 rfl
             · exact L (E l7 r2) w112 p53 p59 rfl
   · rcases G n 96 with r3 | l3
     · rcases G n 90 with r4 | l4
       · rcases G n 87 with r5 | l5
         · rcases G n 85 with r6 | l6
           · exact L (E l2 r6) w162 p5 p157 rfl
           · rcases G n 86 with r7 | l7
             · exact L (E l6 r7) w150 p19 p131 rfl
             · exact L (E l7 r5) w160 p11 p149 rfl
         · rcases G n 88 with r6 | l6
           · exact L (E l5 r6) w168 p5 p163 rfl
           · rcases G n 89 with r7 | l7
             · exact L (E l6 r7) w162 p13 p149 rfl
             · exact L (E l7 r4) w140 p37 p103 rfl
       · rcases G n 93 with r5 | l5
         · rcases G n 91 with r6 | l6
           · exact L (E l4 r6) w176 p3 p173 rfl
           · rcases G n 92 with r7 | l7
             · exact L (E l6 r7) w144 p37 p107 rfl
             · exact L (E l7 r5) w160 p23 p137 rfl
         · rcases G n 94 with r6 | l6
           · exact L (E l5 r6) w168 p17 p151 rfl
           · rcases G n 95 with r7 | l7
             · exact L (E l6 r7) w180 p7 p173 rfl
             · exact L (E l7 r3) w176 p13 p163 rfl
     · rcases G n 102 with r4 | l4
       · rcases G n 99 with r5 | l5
         · rcases G n 97 with r6 | l6
           · exact L (E l3 r6) w150 p41 p109 rfl
           · rcases G n 98 with r7 | l7
             · exact L (E l6 r7) w180 p13 p167 rfl
             · exact L (E l7 r5) w176 p19 p157 rfl
         · rcases G n 100 with r6 | l6
           · exact L (E l5 r6) w180 p17 p163 rfl
           · rcases G n 101 with r7 | l7
             · exact L (E l6 r7) w196 p3 p193 rfl
             · exact L (E l7 r4) w196 p5 p191 rfl
       · rcases G n 105 with r5 | l5
         · rcases G n 103 with r6 | l6
           · exact L (E l4 r6) w200 p3 p197 rfl
           · rcases G n 104 with r7 | l7
             · exact L (E l6 r7) w198 p7 p191 rfl
             · exact L (E l7 r5) w200 p7 p193 rfl
         · rcases G n 107 with r6 | l6
           · rcases G n 106 with r7 | l7
             · exact L (E l5 r7) w204 p5 p199 rfl
             · exact L (E l7 r6) w204 p7 p197 rfl
           · rcases G n 108 with r7 | l7
             · exact L (E l6 r7) w196 p17 p179 rfl
             · exact L (E l7 r0) w204 p11 p193 rfl

private lemma c1 (n : ℕ) (l0 : 109 ≤ n) (r0 : n < 209) : 0 < a n := by
 rcases G n 159 with r1 | l1
 · rcases G n 134 with r2 | l2
   · rcases G n 121 with r3 | l3
     · rcases G n 115 with r4 | l4
       · rcases G n 112 with r5 | l5
         · rcases G n 110 with r6 | l6
           · exact L (E l0 r6) w204 p13 p191 rfl
           · rcases G n 111 with r7 | l7
             · exact L (E l6 r7) w208 p11 p197 rfl
             · exact L (E l7 r5) w216 p5 p211 rfl
         · rcases G n 113 with r6 | l6
           · exact L (E l5 r6) w210 p13 p197 rfl
           · rcases G n 114 with r7 | l7
             · exact L (E l6 r7) w208 p17 p191 rfl
             · exact L (E l7 r4) w210 p17 p193 rfl
       · rcases G n 118 with r5 | l5
         · rcases G n 116 with r6 | l6
           · exact L (E l4 r6) w210 p19 p191 rfl
           · rcases G n 117 with r7 | l7
             · exact L (E l6 r7) w160 p71 p89 rfl
             · exact L (E l7 r5) w228 p5 p223 rfl
         · rcases G n 119 with r6 | l6
           · exact L (E l5 r6) w216 p19 p197 rfl
           · rcases G n 120 with r7 | l7
             · exact L (E l6 r7) w224 p13 p211 rfl
             · exact L (E l7 r3) w234 p5 p229 rfl
     · rcases G n 127 with r4 | l4
       · rcases G n 124 with r5 | l5
         · rcases G n 122 with r6 | l6
           · exact L (E l3 r6) w234 p7 p227 rfl
           · rcases G n 123 with r7 | l7
             · exact L (E l6 r7) w220 p23 p197 rfl
             · exact L (E l7 r5) w234 p11 p223 rfl
         · rcases G n 125 with r6 | l6
           · exact L (E l5 r6) w240 p7 p233 rfl
           · rcases G n 126 with r7 | l7
             · exact L (E l6 r7) w220 p29 p191 rfl
             · exact L (E l7 r4) w240 p11 p229 rfl
       · rcases G n 130 with r5 | l5
         · rcases G n 128 with r6 | l6
           · exact L (E l4 r6) w240 p13 p227 rfl
           · rcases G n 129 with r7 | l7
             · exact L (E l6 r7) w224 p31 p193 rfl
             · exact L (E l7 r5) w240 p17 p223 rfl
         · rcases G n 132 with r6 | l6
           · rcases G n 131 with r7 | l7
             · exact L (E l5 r7) w228 p31 p197 rfl
             · exact L (E l7 r6) w256 p5 p251 rfl
           · rcases G n 133 with r7 | l7
             · exact L (E l6 r7) w260 p3 p257 rfl
             · exact L (E l7 r2) w252 p13 p239 rfl
   · rcases G n 146 with r3 | l3
     · rcases G n 140 with r4 | l4
       · rcases G n 137 with r5 | l5
         · rcases G n 135 with r6 | l6
           · exact L (E l2 r6) w224 p43 p181 rfl
           · rcases G n 136 with r7 | l7
             · exact L (E l6 r7) w240 p29 p211 rfl
             · exact L (E l7 r5) w264 p7 p257 rfl
         · rcases G n 138 with r6 | l6
           · exact L (E l5 r6) w256 p17 p239 rfl
           · rcases G n 139 with r7 | l7
             · exact L (E l6 r7) w272 p3 p269 rfl
             · exact L (E l7 r4) w270 p7 p263 rfl
       · rcases G n 143 with r5 | l5
         · rcases G n 141 with r6 | l6
           · exact L (E l4 r6) w260 p19 p241 rfl
           · rcases G n 142 with r7 | l7
             · exact L (E l6 r7) w276 p5 p271 rfl
             · exact L (E l7 r5) w280 p3 p277 rfl
         · rcases G n 144 with r6 | l6
           · exact L (E l5 r6) w256 p29 p227 rfl
           · rcases G n 145 with r7 | l7
             · exact L (E l6 r7) w264 p23 p241 rfl
             · exact L (E l7 r3) w276 p13 p263 rfl
     · rcases G n 152 with r4 | l4
       · rcases G n 149 with r5 | l5
         · rcases G n 147 with r6 | l6
           · exact L (E l3 r6) w280 p11 p269 rfl
           · rcases G n 148 with r7 | l7
             · exact L (E l6 r7) w288 p5 p283 rfl
             · exact L (E l7 r5) w288 p7 p281 rfl
         · rcases G n 150 with r6 | l6
           · exact L (E l5 r6) w280 p17 p263 rfl
           · rcases G n 151 with r7 | l7
             · exact L (E l6 r7) w288 p11 p277 rfl
             · exact L (E l7 r4) w270 p31 p239 rfl
       · rcases G n 155 with r5 | l5
         · rcases G n 153 with r6 | l6
           · exact L (E l4 r6) w280 p23 p257 rfl
           · rcases G n 154 with r7 | l7
             · exact L (E l6 r7) w294 p11 p283 rfl
             · exact L (E l7 r5) w300 p7 p293 rfl
         · rcases G n 157 with r6 | l6
           · rcases G n 156 with r7 | l7
             · exact L (E l5 r7) w280 p29 p251 rfl
             · exact L (E l7 r6) w294 p17 p277 rfl
           · rcases G n 158 with r7 | l7
             · exact L (E l6 r7) w276 p37 p239 rfl
             · exact L (E l7 r1) w304 p11 p293 rfl
 · rcases G n 184 with r2 | l2
   · rcases G n 171 with r3 | l3
     · rcases G n 165 with r4 | l4
       · rcases G n 162 with r5 | l5
         · rcases G n 160 with r6 | l6
           · exact L (E l1 r6) w312 p5 p307 rfl
           · rcases G n 161 with r7 | l7
             · exact L (E l6 r7) w306 p13 p293 rfl
             · exact L (E l7 r5) w280 p41 p239 rfl
         · rcases G n 163 with r6 | l6
           · exact L (E l5 r6) w320 p3 p317 rfl
           · rcases G n 164 with r7 | l7
             · exact L (E l6 r7) w294 p31 p263 rfl
             · exact L (E l7 r4) w320 p7 p313 rfl
       · rcases G n 168 with r5 | l5
         · rcases G n 166 with r6 | l6
           · exact L (E l4 r6) w306 p23 p283 rfl
           · rcases G n 167 with r7 | l7
             · exact L (E l6 r7) w324 p7 p317 rfl
             · exact L (E l7 r5) w320 p13 p307 rfl
         · rcases G n 169 with r6 | l6
           · exact L (E l5 r6) w324 p11 p313 rfl
           · rcases G n 170 with r7 | l7
             · exact L (E l6 r7) w324 p13 p311 rfl
             · exact L (E l7 r3) w308 p31 p277 rfl
     · rcases G n 177 with r4 | l4
       · rcases G n 174 with r5 | l5
         · rcases G n 172 with r6 | l6
           · exact L (E l3 r6) w336 p5 p331 rfl
           · rcases G n 173 with r7 | l7
             · exact L (E l6 r7) w340 p3 p337 rfl
             · exact L (E l7 r5) w308 p37 p271 rfl
         · rcases G n 175 with r6 | l6
           · exact L (E l5 r6) w342 p5 p337 rfl
           · rcases G n 176 with r7 | l7
             · exact L (E l6 r7) w330 p19 p311 rfl
             · exact L (E l7 r4) w304 p47 p257 rfl
       · rcases G n 180 with r5 | l5
         · rcases G n 178 with r6 | l6
           · exact L (E l4 r6) w342 p11 p331 rfl
           · rcases G n 179 with r7 | l7
             · exact L (E l6 r7) w352 p3 p349 rfl
             · exact L (E l7 r5) w352 p5 p347 rfl
         · rcases G n 182 with r6 | l6
           · rcases G n 181 with r7 | l7
             · exact L (E l5 r7) w348 p11 p337 rfl
             · exact L (E l7 r6) w300 p61 p239 rfl
           · rcases G n 183 with r7 | l7
             · exact L (E l6 r7) w340 p23 p317 rfl
             · exact L (E l7 r2) w348 p17 p331 rfl
   · rcases G n 196 with r3 | l3
     · rcases G n 190 with r4 | l4
       · rcases G n 187 with r5 | l5
         · rcases G n 185 with r6 | l6
           · exact L (E l2 r6) w360 p7 p353 rfl
           · rcases G n 186 with r7 | l7
             · exact L (E l6 r7) w364 p5 p359 rfl
             · exact L (E l7 r5) w360 p11 p349 rfl
         · rcases G n 188 with r6 | l6
           · exact L (E l5 r6) w360 p13 p347 rfl
           · rcases G n 189 with r7 | l7
             · exact L (E l6 r7) w364 p11 p353 rfl
             · exact L (E l7 r4) w330 p47 p283 rfl
       · rcases G n 193 with r5 | l5
         · rcases G n 191 with r6 | l6
           · exact L (E l4 r6) w348 p31 p317 rfl
           · rcases G n 192 with r7 | l7
             · exact L (E l6 r7) w364 p17 p347 rfl
             · exact L (E l7 r5) w378 p5 p373 rfl
         · rcases G n 194 with r6 | l6
           · exact L (E l5 r6) w348 p37 p311 rfl
           · rcases G n 195 with r7 | l7
             · exact L (E l6 r7) w380 p7 p373 rfl
             · exact L (E l7 r3) w384 p5 p379 rfl
     · rcases G n 202 with r4 | l4
       · rcases G n 199 with r5 | l5
         · rcases G n 197 with r6 | l6
           · exact L (E l3 r6) w330 p61 p269 rfl
           · rcases G n 198 with r7 | l7
             · exact L (E l6 r7) w380 p13 p367 rfl
             · exact L (E l7 r5) w392 p3 p389 rfl
         · rcases G n 200 with r6 | l6
           · exact L (E l5 r6) w390 p7 p383 rfl
           · rcases G n 201 with r7 | l7
             · exact L (E l6 r7) w368 p31 p337 rfl
             · exact L (E l7 r4) w390 p11 p379 rfl
       · rcases G n 205 with r5 | l5
         · rcases G n 203 with r6 | l6
           · exact L (E l4 r6) w400 p3 p397 rfl
           · rcases G n 204 with r7 | l7
             · exact L (E l6 r7) w392 p13 p379 rfl
             · exact L (E l7 r5) w390 p17 p373 rfl
         · rcases G n 207 with r6 | l6
           · rcases G n 206 with r7 | l7
             · exact L (E l5 r7) w396 p13 p383 rfl
             · exact L (E l7 r6) w400 p11 p389 rfl
           · rcases G n 208 with r7 | l7
             · exact L (E l6 r7) w396 p17 p379 rfl
             · exact L (E l7 r0) w408 p7 p401 rfl

private lemma c2 (n : ℕ) (l0 : 209 ≤ n) (r0 : n < 309) : 0 < a n := by
 rcases G n 259 with r1 | l1
 · rcases G n 234 with r2 | l2
   · rcases G n 221 with r3 | l3
     · rcases G n 215 with r4 | l4
       · rcases G n 212 with r5 | l5
         · rcases G n 210 with r6 | l6
           · exact L (E l0 r6) w400 p17 p383 rfl
           · rcases G n 211 with r7 | l7
             · exact L (E l6 r7) w414 p5 p409 rfl
             · exact L (E l7 r5) w390 p31 p359 rfl
         · rcases G n 213 with r6 | l6
           · exact L (E l5 r6) w416 p7 p409 rfl
           · rcases G n 214 with r7 | l7
             · exact L (E l6 r7) w396 p29 p367 rfl
             · exact L (E l7 r4) w414 p13 p401 rfl
       · rcases G n 218 with r5 | l5
         · rcases G n 216 with r6 | l6
           · exact L (E l4 r6) w368 p61 p307 rfl
           · rcases G n 217 with r7 | l7
             · exact L (E l6 r7) w420 p11 p409 rfl
             · exact L (E l7 r5) w396 p37 p359 rfl
         · rcases G n 219 with r6 | l6
           · exact L (E l5 r6) w416 p19 p397 rfl
           · rcases G n 220 with r7 | l7
             · exact L (E l6 r7) w408 p29 p379 rfl
             · exact L (E l7 r3) w420 p19 p401 rfl
     · rcases G n 227 with r4 | l4
       · rcases G n 224 with r5 | l5
         · rcases G n 222 with r6 | l6
           · exact L (E l3 r6) w400 p41 p359 rfl
           · rcases G n 223 with r7 | l7
             · exact L (E l6 r7) w432 p11 p421 rfl
             · exact L (E l7 r5) w432 p13 p419 rfl
         · rcases G n 225 with r6 | l6
           · exact L (E l5 r6) w440 p7 p433 rfl
           · rcases G n 226 with r7 | l7
             · exact L (E l6 r7) w408 p41 p367 rfl
             · exact L (E l7 r4) w420 p31 p389 rfl
       · rcases G n 230 with r5 | l5
         · rcases G n 228 with r6 | l6
           · exact L (E l4 r6) w448 p5 p443 rfl
           · rcases G n 229 with r7 | l7
             · exact L (E l6 r7) w432 p23 p409 rfl
             · exact L (E l7 r5) w450 p7 p443 rfl
         · rcases G n 232 with r6 | l6
           · rcases G n 231 with r7 | l7
             · exact L (E l5 r7) w440 p19 p421 rfl
             · exact L (E l7 r6) w450 p11 p439 rfl
           · rcases G n 233 with r7 | l7
             · exact L (E l6 r7) w460 p3 p457 rfl
             · exact L (E l7 r2) w448 p17 p431 rfl
   · rcases G n 246 with r3 | l3
     · rcases G n 240 with r4 | l4
       · rcases G n 237 with r5 | l5
         · rcases G n 235 with r6 | l6
           · exact L (E l2 r6) w464 p3 p461 rfl
           · rcases G n 236 with r7 | l7
             · exact L (E l6 r7) w456 p13 p443 rfl
             · exact L (E l7 r5) w464 p7 p457 rfl
         · rcases G n 238 with r6 | l6
           · exact L (E l5 r6) w468 p5 p463 rfl
           · rcases G n 239 with r7 | l7
             · exact L (E l6 r7) w468 p7 p461 rfl
             · exact L (E l7 r4) w460 p17 p443 rfl
       · rcases G n 243 with r5 | l5
         · rcases G n 241 with r6 | l6
           · exact L (E l4 r6) w468 p11 p457 rfl
           · rcases G n 242 with r7 | l7
             · exact L (E l6 r7) w462 p19 p443 rfl
             · exact L (E l7 r5) w440 p43 p397 rfl
         · rcases G n 244 with r6 | l6
           · exact L (E l5 r6) w462 p23 p439 rfl
           · rcases G n 245 with r7 | l7
             · exact L (E l6 r7) w468 p19 p449 rfl
             · exact L (E l7 r3) w476 p13 p463 rfl
     · rcases G n 252 with r4 | l4
       · rcases G n 249 with r5 | l5
         · rcases G n 247 with r6 | l6
           · exact L (E l3 r6) w462 p29 p433 rfl
           · rcases G n 248 with r7 | l7
             · exact L (E l6 r7) w486 p7 p479 rfl
             · exact L (E l7 r5) w476 p19 p457 rfl
         · rcases G n 250 with r6 | l6
           · exact L (E l5 r6) w480 p17 p463 rfl
           · rcases G n 251 with r7 | l7
             · exact L (E l6 r7) w480 p19 p461 rfl
             · exact L (E l7 r4) w496 p5 p491 rfl
       · rcases G n 255 with r5 | l5
         · rcases G n 253 with r6 | l6
           · exact L (E l4 r6) w480 p23 p457 rfl
           · rcases G n 254 with r7 | l7
             · exact L (E l6 r7) w486 p19 p467 rfl
             · exact L (E l7 r5) w464 p43 p421 rfl
         · rcases G n 257 with r6 | l6
           · rcases G n 256 with r7 | l7
             · exact L (E l5 r7) w504 p5 p499 rfl
             · exact L (E l7 r6) w480 p31 p449 rfl
           · rcases G n 258 with r7 | l7
             · exact L (E l6 r7) w500 p13 p487 rfl
             · exact L (E l7 r1) w512 p3 p509 rfl
 · rcases G n 284 with r2 | l2
   · rcases G n 271 with r3 | l3
     · rcases G n 265 with r4 | l4
       · rcases G n 262 with r5 | l5
         · rcases G n 260 with r6 | l6
           · exact L (E l1 r6) w510 p7 p503 rfl
           · rcases G n 261 with r7 | l7
             · exact L (E l6 r7) w476 p43 p433 rfl
             · exact L (E l7 r5) w510 p11 p499 rfl
         · rcases G n 263 with r6 | l6
           · exact L (E l5 r6) w486 p37 p449 rfl
           · rcases G n 264 with r7 | l7
             · exact L (E l6 r7) w512 p13 p499 rfl
             · exact L (E l7 r4) w480 p47 p433 rfl
       · rcases G n 268 with r5 | l5
         · rcases G n 266 with r6 | l6
           · exact L (E l4 r6) w510 p19 p491 rfl
           · rcases G n 267 with r7 | l7
             · exact L (E l6 r7) w520 p11 p509 rfl
             · exact L (E l7 r5) w528 p5 p523 rfl
         · rcases G n 269 with r6 | l6
           · exact L (E l5 r6) w528 p7 p521 rfl
           · rcases G n 270 with r7 | l7
             · exact L (E l6 r7) w520 p17 p503 rfl
             · exact L (E l7 r3) w486 p53 p433 rfl
     · rcases G n 277 with r4 | l4
       · rcases G n 274 with r5 | l5
         · rcases G n 272 with r6 | l6
           · exact L (E l3 r6) w522 p19 p503 rfl
           · rcases G n 273 with r7 | l7
             · exact L (E l6 r7) w532 p11 p521 rfl
             · exact L (E l7 r5) w522 p23 p499 rfl
         · rcases G n 275 with r6 | l6
           · exact L (E l5 r6) w544 p3 p541 rfl
           · rcases G n 276 with r7 | l7
             · exact L (E l6 r7) w520 p29 p491 rfl
             · exact L (E l7 r4) w546 p5 p541 rfl
       · rcases G n 280 with r5 | l5
         · rcases G n 278 with r6 | l6
           · exact L (E l4 r6) w522 p31 p491 rfl
           · rcases G n 279 with r7 | l7
             · exact L (E l6 r7) w532 p23 p509 rfl
             · exact L (E l7 r5) w552 p5 p547 rfl
         · rcases G n 282 with r6 | l6
           · rcases G n 281 with r7 | l7
             · exact L (E l5 r7) w540 p19 p521 rfl
             · exact L (E l7 r6) w532 p29 p503 rfl
           · rcases G n 283 with r7 | l7
             · exact L (E l6 r7) w560 p3 p557 rfl
             · exact L (E l7 r2) w528 p37 p491 rfl
   · rcases G n 296 with r3 | l3
     · rcases G n 290 with r4 | l4
       · rcases G n 287 with r5 | l5
         · rcases G n 285 with r6 | l6
           · exact L (E l2 r6) w544 p23 p521 rfl
           · rcases G n 286 with r7 | l7
             · exact L (E l6 r7) w558 p11 p547 rfl
             · exact L (E l7 r5) w540 p31 p509 rfl
         · rcases G n 288 with r6 | l6
           · exact L (E l5 r6) w560 p13 p547 rfl
           · rcases G n 289 with r7 | l7
             · exact L (E l6 r7) w558 p17 p541 rfl
             · exact L (E l7 r4) w570 p7 p563 rfl
       · rcases G n 293 with r5 | l5
         · rcases G n 291 with r6 | l6
           · exact L (E l4 r6) w560 p19 p541 rfl
           · rcases G n 292 with r7 | l7
             · exact L (E l6 r7) w576 p5 p571 rfl
             · exact L (E l7 r5) w580 p3 p577 rfl
         · rcases G n 294 with r6 | l6
           · exact L (E l5 r6) w544 p41 p503 rfl
           · rcases G n 295 with r7 | l7
             · exact L (E l6 r7) w504 p83 p421 rfl
             · exact L (E l7 r3) w576 p13 p563 rfl
     · rcases G n 302 with r4 | l4
       · rcases G n 299 with r5 | l5
         · rcases G n 297 with r6 | l6
           · exact L (E l3 r6) w580 p11 p569 rfl
           · rcases G n 298 with r7 | l7
             · exact L (E l6 r7) w570 p23 p547 rfl
             · exact L (E l7 r5) w576 p19 p557 rfl
         · rcases G n 300 with r6 | l6
           · exact L (E l5 r6) w580 p17 p563 rfl
           · rcases G n 301 with r7 | l7
             · exact L (E l6 r7) w588 p11 p577 rfl
             · exact L (E l7 r4) w594 p7 p587 rfl
       · rcases G n 305 with r5 | l5
         · rcases G n 303 with r6 | l6
           · exact L (E l4 r6) w580 p23 p557 rfl
           · rcases G n 304 with r7 | l7
             · exact L (E l6 r7) w588 p17 p571 rfl
             · exact L (E l7 r5) w600 p7 p593 rfl
         · rcases G n 307 with r6 | l6
           · rcases G n 306 with r7 | l7
             · exact L (E l5 r7) w520 p89 p431 rfl
             · exact L (E l7 r6) w594 p17 p577 rfl
           · rcases G n 308 with r7 | l7
             · exact L (E l6 r7) w600 p13 p587 rfl
             · exact L (E l7 r0) w608 p7 p601 rfl

private lemma c3 (n : ℕ) (l0 : 309 ≤ n) (r0 : n < 409) : 0 < a n := by
 rcases G n 359 with r1 | l1
 · rcases G n 334 with r2 | l2
   · rcases G n 321 with r3 | l3
     · rcases G n 315 with r4 | l4
       · rcases G n 312 with r5 | l5
         · rcases G n 310 with r6 | l6
           · exact L (E l0 r6) w612 p5 p607 rfl
           · rcases G n 311 with r7 | l7
             · exact L (E l6 r7) w616 p3 p613 rfl
             · exact L (E l7 r5) w560 p61 p499 rfl
         · rcases G n 313 with r6 | l6
           · exact L (E l5 r6) w620 p3 p617 rfl
           · rcases G n 314 with r7 | l7
             · exact L (E l6 r7) w612 p13 p599 rfl
             · exact L (E l7 r4) w620 p7 p613 rfl
       · rcases G n 318 with r5 | l5
         · rcases G n 316 with r6 | l6
           · exact L (E l4 r6) w624 p5 p619 rfl
           · rcases G n 317 with r7 | l7
             · exact L (E l6 r7) w624 p7 p617 rfl
             · exact L (E l7 r5) w620 p13 p607 rfl
         · rcases G n 319 with r6 | l6
           · exact L (E l5 r6) w624 p11 p613 rfl
           · rcases G n 320 with r7 | l7
             · exact L (E l6 r7) w600 p37 p563 rfl
             · exact L (E l7 r3) w620 p19 p601 rfl
     · rcases G n 327 with r4 | l4
       · rcases G n 324 with r5 | l5
         · rcases G n 322 with r6 | l6
           · exact L (E l3 r6) w630 p11 p619 rfl
           · rcases G n 323 with r7 | l7
             · exact L (E l6 r7) w630 p13 p617 rfl
             · exact L (E l7 r5) w616 p29 p587 rfl
         · rcases G n 325 with r6 | l6
           · exact L (E l5 r6) w644 p3 p641 rfl
           · rcases G n 326 with r7 | l7
             · exact L (E l6 r7) w576 p73 p503 rfl
             · exact L (E l7 r4) w580 p71 p509 rfl
       · rcases G n 330 with r5 | l5
         · rcases G n 328 with r6 | l6
           · exact L (E l4 r6) w648 p5 p643 rfl
           · rcases G n 329 with r7 | l7
             · exact L (E l6 r7) w648 p7 p641 rfl
             · exact L (E l7 r5) w644 p13 p631 rfl
         · rcases G n 332 with r6 | l6
           · rcases G n 331 with r7 | l7
             · exact L (E l5 r7) w630 p29 p601 rfl
             · exact L (E l7 r6) w630 p31 p599 rfl
           · rcases G n 333 with r7 | l7
             · exact L (E l6 r7) w640 p23 p617 rfl
             · exact L (E l7 r2) w648 p17 p631 rfl
   · rcases G n 346 with r3 | l3
     · rcases G n 340 with r4 | l4
       · rcases G n 337 with r5 | l5
         · rcases G n 335 with r6 | l6
           · exact L (E l2 r6) w660 p7 p653 rfl
           · rcases G n 336 with r7 | l7
             · exact L (E l6 r7) w616 p53 p563 rfl
             · exact L (E l7 r5) w666 p5 p661 rfl
         · rcases G n 338 with r6 | l6
           · exact L (E l5 r6) w666 p7 p659 rfl
           · rcases G n 339 with r7 | l7
             · exact L (E l6 r7) w644 p31 p613 rfl
             · exact L (E l7 r4) w660 p17 p643 rfl
       · rcases G n 343 with r5 | l5
         · rcases G n 341 with r6 | l6
           · exact L (E l4 r6) w666 p13 p653 rfl
           · rcases G n 342 with r7 | l7
             · exact L (E l6 r7) w644 p37 p607 rfl
             · exact L (E l7 r5) w680 p3 p677 rfl
         · rcases G n 344 with r6 | l6
           · exact L (E l5 r6) w672 p13 p659 rfl
           · rcases G n 345 with r7 | l7
             · exact L (E l6 r7) w680 p7 p673 rfl
             · exact L (E l7 r3) w666 p23 p643 rfl
     · rcases G n 352 with r4 | l4
       · rcases G n 349 with r5 | l5
         · rcases G n 347 with r6 | l6
           · exact L (E l3 r6) w684 p7 p677 rfl
           · rcases G n 348 with r7 | l7
             · exact L (E l6 r7) w640 p53 p587 rfl
             · exact L (E l7 r5) w684 p11 p673 rfl
         · rcases G n 350 with r6 | l6
           · exact L (E l5 r6) w690 p7 p683 rfl
           · rcases G n 351 with r7 | l7
             · exact L (E l6 r7) w680 p19 p661 rfl
             · exact L (E l7 r4) w696 p5 p691 rfl
       · rcases G n 355 with r5 | l5
         · rcases G n 353 with r6 | l6
           · exact L (E l4 r6) w690 p13 p677 rfl
           · rcases G n 354 with r7 | l7
             · exact L (E l6 r7) w532 p173 p359 rfl
             · exact L (E l7 r5) w704 p3 p701 rfl
         · rcases G n 357 with r6 | l6
           · rcases G n 356 with r7 | l7
             · exact L (E l5 r7) w696 p13 p683 rfl
             · exact L (E l7 r6) w644 p67 p577 rfl
           · rcases G n 358 with r7 | l7
             · exact L (E l6 r7) w702 p11 p691 rfl
             · exact L (E l7 r1) w696 p19 p677 rfl
 · rcases G n 384 with r2 | l2
   · rcases G n 371 with r3 | l3
     · rcases G n 365 with r4 | l4
       · rcases G n 362 with r5 | l5
         · rcases G n 360 with r6 | l6
           · exact L (E l1 r6) w704 p13 p691 rfl
           · rcases G n 361 with r7 | l7
             · exact L (E l6 r7) w714 p5 p709 rfl
             · exact L (E l7 r5) w702 p19 p683 rfl
         · rcases G n 363 with r6 | l6
           · exact L (E l5 r6) w700 p23 p677 rfl
           · rcases G n 364 with r7 | l7
             · exact L (E l6 r7) w684 p41 p643 rfl
             · exact L (E l7 r4) w714 p13 p701 rfl
       · rcases G n 368 with r5 | l5
         · rcases G n 366 with r6 | l6
           · exact L (E l4 r6) w616 p113 p503 rfl
           · rcases G n 367 with r7 | l7
             · exact L (E l6 r7) w720 p11 p709 rfl
             · exact L (E l7 r5) w726 p7 p719 rfl
         · rcases G n 369 with r6 | l6
           · exact L (E l5 r6) w704 p31 p673 rfl
           · rcases G n 370 with r7 | l7
             · exact L (E l6 r7) w714 p23 p691 rfl
             · exact L (E l7 r3) w736 p3 p733 rfl
     · rcases G n 377 with r4 | l4
       · rcases G n 374 with r5 | l5
         · rcases G n 372 with r6 | l6
           · exact L (E l3 r6) w700 p41 p659 rfl
           · rcases G n 373 with r7 | l7
             · exact L (E l6 r7) w726 p17 p709 rfl
             · exact L (E l7 r5) w714 p31 p683 rfl
         · rcases G n 375 with r6 | l6
           · exact L (E l5 r6) w740 p7 p733 rfl
           · rcases G n 376 with r7 | l7
             · exact L (E l6 r7) w744 p5 p739 rfl
             · exact L (E l7 r4) w714 p37 p677 rfl
       · rcases G n 380 with r5 | l5
         · rcases G n 378 with r6 | l6
           · exact L (E l4 r6) w740 p13 p727 rfl
           · rcases G n 379 with r7 | l7
             · exact L (E l6 r7) w744 p11 p733 rfl
             · exact L (E l7 r5) w750 p7 p743 rfl
         · rcases G n 382 with r6 | l6
           · rcases G n 381 with r7 | l7
             · exact L (E l5 r7) w700 p59 p641 rfl
             · exact L (E l7 r6) w756 p5 p751 rfl
           · rcases G n 383 with r7 | l7
             · exact L (E l6 r7) w760 p3 p757 rfl
             · exact L (E l7 r2) w728 p37 p691 rfl
   · rcases G n 396 with r3 | l3
     · rcases G n 390 with r4 | l4
       · rcases G n 387 with r5 | l5
         · rcases G n 385 with r6 | l6
           · exact L (E l2 r6) w750 p17 p733 rfl
           · rcases G n 386 with r7 | l7
             · exact L (E l6 r7) w756 p13 p743 rfl
             · exact L (E l7 r5) w740 p31 p709 rfl
         · rcases G n 388 with r6 | l6
           · exact L (E l5 r6) w756 p17 p739 rfl
           · rcases G n 389 with r7 | l7
             · exact L (E l6 r7) w768 p7 p761 rfl
             · exact L (E l7 r4) w760 p17 p743 rfl
       · rcases G n 393 with r5 | l5
         · rcases G n 391 with r6 | l6
           · exact L (E l4 r6) w768 p11 p757 rfl
           · rcases G n 392 with r7 | l7
             · exact L (E l6 r7) w750 p31 p719 rfl
             · exact L (E l7 r5) w700 p83 p617 rfl
         · rcases G n 394 with r6 | l6
           · exact L (E l5 r6) w768 p17 p751 rfl
           · rcases G n 395 with r7 | l7
             · exact L (E l6 r7) w780 p7 p773 rfl
             · exact L (E l7 r3) w736 p53 p683 rfl
     · rcases G n 402 with r4 | l4
       · rcases G n 399 with r5 | l5
         · rcases G n 397 with r6 | l6
           · exact L (E l3 r6) w780 p11 p769 rfl
           · rcases G n 398 with r7 | l7
             · exact L (E l6 r7) w756 p37 p719 rfl
             · exact L (E l7 r5) w784 p11 p773 rfl
         · rcases G n 400 with r6 | l6
           · exact L (E l5 r6) w792 p5 p787 rfl
           · rcases G n 401 with r7 | l7
             · exact L (E l6 r7) w780 p19 p761 rfl
             · exact L (E l7 r4) w760 p41 p719 rfl
       · rcases G n 405 with r5 | l5
         · rcases G n 403 with r6 | l6
           · exact L (E l4 r6) w800 p3 p797 rfl
           · rcases G n 404 with r7 | l7
             · exact L (E l6 r7) w744 p61 p683 rfl
             · exact L (E l7 r5) w784 p23 p761 rfl
         · rcases G n 407 with r6 | l6
           · rcases G n 406 with r7 | l7
             · exact L (E l5 r7) w798 p11 p787 rfl
             · exact L (E l7 r6) w792 p19 p773 rfl
           · rcases G n 408 with r7 | l7
             · exact L (E l6 r7) w800 p13 p787 rfl
             · exact L (E l7 r0) w812 p3 p809 rfl

private lemma c4 (n : ℕ) (l0 : 409 ≤ n) (r0 : n < 509) : 0 < a n := by
 rcases G n 459 with r1 | l1
 · rcases G n 434 with r2 | l2
   · rcases G n 421 with r3 | l3
     · rcases G n 415 with r4 | l4
       · rcases G n 412 with r5 | l5
         · rcases G n 410 with r6 | l6
           · exact L (E l0 r6) w780 p37 p743 rfl
           · rcases G n 411 with r7 | l7
             · exact L (E l6 r7) w760 p59 p701 rfl
             · exact L (E l7 r5) w816 p5 p811 rfl
         · rcases G n 413 with r6 | l6
           · exact L (E l5 r6) w816 p7 p809 rfl
           · rcases G n 414 with r7 | l7
             · exact L (E l6 r7) w784 p41 p743 rfl
             · exact L (E l7 r4) w798 p29 p769 rfl
       · rcases G n 418 with r5 | l5
         · rcases G n 416 with r6 | l6
           · exact L (E l4 r6) w756 p73 p683 rfl
           · rcases G n 417 with r7 | l7
             · exact L (E l6 r7) w820 p11 p809 rfl
             · exact L (E l7 r5) w828 p5 p823 rfl
         · rcases G n 419 with r6 | l6
           · exact L (E l5 r6) w832 p3 p829 rfl
           · rcases G n 420 with r7 | l7
             · exact L (E l6 r7) w832 p5 p827 rfl
             · exact L (E l7 r3) w798 p41 p757 rfl
     · rcases G n 427 with r4 | l4
       · rcases G n 424 with r5 | l5
         · rcases G n 422 with r6 | l6
           · exact L (E l3 r6) w780 p61 p719 rfl
           · rcases G n 423 with r7 | l7
             · exact L (E l6 r7) w832 p11 p821 rfl
             · exact L (E l7 r5) w828 p17 p811 rfl
         · rcases G n 425 with r6 | l6
           · exact L (E l5 r6) w828 p19 p809 rfl
           · rcases G n 426 with r7 | l7
             · exact L (E l6 r7) w740 p109 p631 rfl
             · exact L (E l7 r4) w840 p11 p829 rfl
       · rcases G n 430 with r5 | l5
         · rcases G n 428 with r6 | l6
           · exact L (E l4 r6) w840 p13 p827 rfl
           · rcases G n 429 with r7 | l7
             · exact L (E l6 r7) w832 p23 p809 rfl
             · exact L (E l7 r5) w840 p17 p823 rfl
         · rcases G n 432 with r6 | l6
           · rcases G n 431 with r7 | l7
             · exact L (E l5 r7) w840 p19 p821 rfl
             · exact L (E l7 r6) w800 p61 p739 rfl
           · rcases G n 433 with r7 | l7
             · exact L (E l6 r7) w860 p3 p857 rfl
             · exact L (E l7 r2) w792 p73 p719 rfl
   · rcases G n 446 with r3 | l3
     · rcases G n 440 with r4 | l4
       · rcases G n 437 with r5 | l5
         · rcases G n 435 with r6 | l6
           · exact L (E l2 r6) w860 p7 p853 rfl
           · rcases G n 436 with r7 | l7
             · exact L (E l6 r7) w864 p5 p859 rfl
             · exact L (E l7 r5) w864 p7 p857 rfl
         · rcases G n 438 with r6 | l6
           · exact L (E l5 r6) w868 p5 p863 rfl
           · rcases G n 439 with r7 | l7
             · exact L (E l6 r7) w864 p11 p853 rfl
             · exact L (E l7 r4) w870 p7 p863 rfl
       · rcases G n 443 with r5 | l5
         · rcases G n 441 with r6 | l6
           · exact L (E l4 r6) w868 p11 p857 rfl
           · rcases G n 442 with r7 | l7
             · exact L (E l6 r7) w870 p11 p859 rfl
             · exact L (E l7 r5) w880 p3 p877 rfl
         · rcases G n 444 with r6 | l6
           · exact L (E l5 r6) w812 p73 p739 rfl
           · rcases G n 445 with r7 | l7
             · exact L (E l6 r7) w882 p5 p877 rfl
             · exact L (E l7 r3) w858 p31 p827 rfl
     · rcases G n 452 with r4 | l4
       · rcases G n 449 with r5 | l5
         · rcases G n 447 with r6 | l6
           · exact L (E l3 r6) w860 p31 p829 rfl
           · rcases G n 448 with r7 | l7
             · exact L (E l6 r7) w888 p5 p883 rfl
             · exact L (E l7 r5) w888 p7 p881 rfl
         · rcases G n 450 with r6 | l6
           · exact L (E l5 r6) w880 p17 p863 rfl
           · rcases G n 451 with r7 | l7
             · exact L (E l6 r7) w888 p11 p877 rfl
             · exact L (E l7 r4) w882 p19 p863 rfl
       · rcases G n 455 with r5 | l5
         · rcases G n 453 with r6 | l6
           · exact L (E l4 r6) w880 p23 p857 rfl
           · rcases G n 454 with r7 | l7
             · exact L (E l6 r7) w882 p23 p859 rfl
             · exact L (E l7 r5) w864 p43 p821 rfl
         · rcases G n 457 with r6 | l6
           · rcases G n 456 with r7 | l7
             · exact L (E l5 r7) w896 p13 p883 rfl
             · exact L (E l7 r6) w882 p29 p853 rfl
           · rcases G n 458 with r7 | l7
             · exact L (E l6 r7) w900 p13 p887 rfl
             · exact L (E l7 r1) w896 p19 p877 rfl
 · rcases G n 484 with r2 | l2
   · rcases G n 471 with r3 | l3
     · rcases G n 465 with r4 | l4
       · rcases G n 462 with r5 | l5
         · rcases G n 460 with r6 | l6
           · exact L (E l1 r6) w912 p5 p907 rfl
           · rcases G n 461 with r7 | l7
             · exact L (E l6 r7) w900 p19 p881 rfl
             · exact L (E l7 r5) w880 p41 p839 rfl
         · rcases G n 463 with r6 | l6
           · exact L (E l5 r6) w900 p23 p877 rfl
           · rcases G n 464 with r7 | l7
             · exact L (E l6 r7) w918 p7 p911 rfl
             · exact L (E l7 r4) w868 p59 p809 rfl
       · rcases G n 468 with r5 | l5
         · rcases G n 466 with r6 | l6
           · exact L (E l4 r6) w924 p5 p919 rfl
           · rcases G n 467 with r7 | l7
             · exact L (E l6 r7) w870 p61 p809 rfl
             · exact L (E l7 r5) w920 p13 p907 rfl
         · rcases G n 469 with r6 | l6
           · exact L (E l5 r6) w882 p53 p829 rfl
           · rcases G n 470 with r7 | l7
             · exact L (E l6 r7) w924 p13 p911 rfl
             · exact L (E l7 r3) w896 p43 p853 rfl
     · rcases G n 477 with r4 | l4
       · rcases G n 474 with r5 | l5
         · rcases G n 472 with r6 | l6
           · exact L (E l3 r6) w930 p11 p919 rfl
           · rcases G n 473 with r7 | l7
             · exact L (E l6 r7) w936 p7 p929 rfl
             · exact L (E l7 r5) w928 p17 p911 rfl
         · rcases G n 475 with r6 | l6
           · exact L (E l5 r6) w900 p47 p853 rfl
           · rcases G n 476 with r7 | l7
             · exact L (E l6 r7) w930 p19 p911 rfl
             · exact L (E l7 r4) w880 p71 p809 rfl
       · rcases G n 480 with r5 | l5
         · rcases G n 478 with r6 | l6
           · exact L (E l4 r6) w936 p17 p919 rfl
           · rcases G n 479 with r7 | l7
             · exact L (E l6 r7) w918 p37 p881 rfl
             · exact L (E l7 r5) w952 p5 p947 rfl
         · rcases G n 482 with r6 | l6
           · rcases G n 481 with r7 | l7
             · exact L (E l5 r7) w918 p41 p877 rfl
             · exact L (E l7 r6) w924 p37 p887 rfl
           · rcases G n 483 with r7 | l7
             · exact L (E l6 r7) w952 p11 p941 rfl
             · exact L (E l7 r2) w936 p29 p907 rfl
   · rcases G n 496 with r3 | l3
     · rcases G n 490 with r4 | l4
       · rcases G n 487 with r5 | l5
         · rcases G n 485 with r6 | l6
           · exact L (E l2 r6) w960 p7 p953 rfl
           · rcases G n 486 with r7 | l7
             · exact L (E l6 r7) w928 p41 p887 rfl
             · exact L (E l7 r5) w924 p47 p877 rfl
         · rcases G n 488 with r6 | l6
           · exact L (E l5 r6) w960 p13 p947 rfl
           · rcases G n 489 with r7 | l7
             · exact L (E l6 r7) w952 p23 p929 rfl
             · exact L (E l7 r4) w972 p5 p967 rfl
       · rcases G n 493 with r5 | l5
         · rcases G n 491 with r6 | l6
           · exact L (E l4 r6) w966 p13 p953 rfl
           · rcases G n 492 with r7 | l7
             · exact L (E l6 r7) w920 p61 p859 rfl
             · exact L (E l7 r5) w980 p3 p977 rfl
         · rcases G n 494 with r6 | l6
           · exact L (E l5 r6) w966 p19 p947 rfl
           · rcases G n 495 with r7 | l7
             · exact L (E l6 r7) w920 p67 p853 rfl
             · exact L (E l7 r3) w936 p53 p883 rfl
     · rcases G n 502 with r4 | l4
       · rcases G n 499 with r5 | l5
         · rcases G n 497 with r6 | l6
           · exact L (E l3 r6) w984 p7 p977 rfl
           · rcases G n 498 with r7 | l7
             · exact L (E l6 r7) w980 p13 p967 rfl
             · exact L (E l7 r5) w966 p29 p937 rfl
         · rcases G n 500 with r6 | l6
           · exact L (E l5 r6) w990 p7 p983 rfl
           · rcases G n 501 with r7 | l7
             · exact L (E l6 r7) w968 p31 p937 rfl
             · exact L (E l7 r4) w984 p17 p967 rfl
       · rcases G n 505 with r5 | l5
         · rcases G n 503 with r6 | l6
           · exact L (E l4 r6) w1000 p3 p997 rfl
           · rcases G n 504 with r7 | l7
             · exact L (E l6 r7) w896 p109 p787 rfl
             · exact L (E l7 r5) w918 p89 p829 rfl
         · rcases G n 507 with r6 | l6
           · rcases G n 506 with r7 | l7
             · exact L (E l5 r7) w990 p19 p971 rfl
             · exact L (E l7 r6) w860 p151 p709 rfl
           · rcases G n 508 with r7 | l7
             · exact L (E l6 r7) w990 p23 p967 rfl
             · exact L (E l7 r0) w984 p31 p953 rfl

private lemma c5 (n : ℕ) (l0 : 509 ≤ n) (r0 : n < 609) : 0 < a n := by
 rcases G n 559 with r1 | l1
 · rcases G n 534 with r2 | l2
   · rcases G n 521 with r3 | l3
     · rcases G n 515 with r4 | l4
       · rcases G n 512 with r5 | l5
         · rcases G n 510 with r6 | l6
           · exact L (E l0 r6) w1000 p17 p983 rfl
           · rcases G n 511 with r7 | l7
             · exact L (E l6 r7) w1014 p5 p1009 rfl
             · exact L (E l7 r5) w984 p37 p947 rfl
         · rcases G n 513 with r6 | l6
           · exact L (E l5 r6) w1000 p23 p977 rfl
           · rcases G n 514 with r7 | l7
             · exact L (E l6 r7) w1008 p17 p991 rfl
             · exact L (E l7 r4) w1024 p3 p1021 rfl
       · rcases G n 518 with r5 | l5
         · rcases G n 516 with r6 | l6
           · exact L (E l4 r6) w1024 p5 p1019 rfl
           · rcases G n 517 with r7 | l7
             · exact L (E l6 r7) w1026 p5 p1021 rfl
             · exact L (E l7 r5) w1026 p7 p1019 rfl
         · rcases G n 519 with r6 | l6
           · exact L (E l5 r6) w1024 p11 p1013 rfl
           · rcases G n 520 with r7 | l7
             · exact L (E l6 r7) w1014 p23 p991 rfl
             · exact L (E l7 r3) w1036 p3 p1033 rfl
     · rcases G n 527 with r4 | l4
       · rcases G n 524 with r5 | l5
         · rcases G n 522 with r6 | l6
           · exact L (E l3 r6) w1036 p5 p1031 rfl
           · rcases G n 523 with r7 | l7
             · exact L (E l6 r7) w1032 p11 p1021 rfl
             · exact L (E l7 r5) w1032 p13 p1019 rfl
         · rcases G n 525 with r6 | l6
           · exact L (E l5 r6) w1040 p7 p1033 rfl
           · rcases G n 526 with r7 | l7
             · exact L (E l6 r7) w1044 p5 p1039 rfl
             · exact L (E l7 r4) w1032 p19 p1013 rfl
       · rcases G n 530 with r5 | l5
         · rcases G n 528 with r6 | l6
           · exact L (E l4 r6) w1036 p17 p1019 rfl
           · rcases G n 529 with r7 | l7
             · exact L (E l6 r7) w1044 p11 p1033 rfl
             · exact L (E l7 r5) w1044 p13 p1031 rfl
         · rcases G n 532 with r6 | l6
           · rcases G n 531 with r7 | l7
             · exact L (E l5 r7) w1040 p19 p1021 rfl
             · exact L (E l7 r6) w1056 p5 p1051 rfl
           · rcases G n 533 with r7 | l7
             · exact L (E l6 r7) w1056 p7 p1049 rfl
             · exact L (E l7 r2) w1024 p41 p983 rfl
   · rcases G n 546 with r3 | l3
     · rcases G n 540 with r4 | l4
       · rcases G n 537 with r5 | l5
         · rcases G n 535 with r6 | l6
           · exact L (E l2 r6) w1064 p3 p1061 rfl
           · rcases G n 536 with r7 | l7
             · exact L (E l6 r7) w1050 p19 p1031 rfl
             · exact L (E l7 r5) w1040 p31 p1009 rfl
         · rcases G n 538 with r6 | l6
           · exact L (E l5 r6) w1056 p17 p1039 rfl
           · rcases G n 539 with r7 | l7
             · exact L (E l6 r7) w1044 p31 p1013 rfl
             · exact L (E l7 r4) w1064 p13 p1051 rfl
       · rcases G n 543 with r5 | l5
         · rcases G n 541 with r6 | l6
           · exact L (E l4 r6) w1056 p23 p1033 rfl
           · rcases G n 542 with r7 | l7
             · exact L (E l6 r7) w1050 p31 p1019 rfl
             · exact L (E l7 r5) w1040 p43 p997 rfl
         · rcases G n 544 with r6 | l6
           · exact L (E l5 r6) w1026 p59 p967 rfl
           · rcases G n 545 with r7 | l7
             · exact L (E l6 r7) w1050 p37 p1013 rfl
             · exact L (E l7 r3) w1036 p53 p983 rfl
     · rcases G n 552 with r4 | l4
       · rcases G n 549 with r5 | l5
         · rcases G n 547 with r6 | l6
           · exact L (E l3 r6) w1080 p11 p1069 rfl
           · rcases G n 548 with r7 | l7
             · exact L (E l6 r7) w1056 p37 p1019 rfl
             · exact L (E l7 r5) w1064 p31 p1033 rfl
         · rcases G n 550 with r6 | l6
           · exact L (E l5 r6) w1092 p5 p1087 rfl
           · rcases G n 551 with r7 | l7
             · exact L (E l6 r7) w1080 p19 p1061 rfl
             · exact L (E l7 r4) w992 p109 p883 rfl
       · rcases G n 555 with r5 | l5
         · rcases G n 553 with r6 | l6
           · exact L (E l4 r6) w1100 p3 p1097 rfl
           · rcases G n 554 with r7 | l7
             · exact L (E l6 r7) w1044 p61 p983 rfl
             · exact L (E l7 r5) w1100 p7 p1093 rfl
         · rcases G n 557 with r6 | l6
           · rcases G n 556 with r7 | l7
             · exact L (E l5 r7) w1080 p29 p1051 rfl
             · exact L (E l7 r6) w1104 p7 p1097 rfl
           · rcases G n 558 with r7 | l7
             · exact L (E l6 r7) w1100 p13 p1087 rfl
             · exact L (E l7 r1) w1104 p11 p1093 rfl
 · rcases G n 584 with r2 | l2
   · rcases G n 571 with r3 | l3
     · rcases G n 565 with r4 | l4
       · rcases G n 562 with r5 | l5
         · rcases G n 560 with r6 | l6
           · exact L (E l1 r6) w1110 p7 p1103 rfl
           · rcases G n 561 with r7 | l7
             · exact L (E l6 r7) w1036 p83 p953 rfl
             · exact L (E l7 r5) w1104 p17 p1087 rfl
         · rcases G n 563 with r6 | l6
           · exact L (E l5 r6) w1120 p3 p1117 rfl
           · rcases G n 564 with r7 | l7
             · exact L (E l6 r7) w1088 p37 p1051 rfl
             · exact L (E l7 r4) w1122 p5 p1117 rfl
       · rcases G n 568 with r5 | l5
         · rcases G n 566 with r6 | l6
           · exact L (E l4 r6) w1116 p13 p1103 rfl
           · rcases G n 567 with r7 | l7
             · exact L (E l6 r7) w1120 p11 p1109 rfl
             · exact L (E l7 r5) w1128 p5 p1123 rfl
         · rcases G n 569 with r6 | l6
           · exact L (E l5 r6) w1122 p13 p1109 rfl
           · rcases G n 570 with r7 | l7
             · exact L (E l6 r7) w1120 p17 p1103 rfl
             · exact L (E l7 r3) w1134 p5 p1129 rfl
     · rcases G n 577 with r4 | l4
       · rcases G n 574 with r5 | l5
         · rcases G n 572 with r6 | l6
           · exact L (E l3 r6) w1122 p19 p1103 rfl
           · rcases G n 573 with r7 | l7
             · exact L (E l6 r7) w1120 p23 p1097 rfl
             · exact L (E l7 r5) w1134 p11 p1123 rfl
         · rcases G n 575 with r6 | l6
           · exact L (E l5 r6) w1128 p19 p1109 rfl
           · rcases G n 576 with r7 | l7
             · exact L (E l6 r7) w1120 p29 p1091 rfl
             · exact L (E l7 r4) w1140 p11 p1129 rfl
       · rcases G n 580 with r5 | l5
         · rcases G n 578 with r6 | l6
           · exact L (E l4 r6) w1122 p31 p1091 rfl
           · rcases G n 579 with r7 | l7
             · exact L (E l6 r7) w1088 p67 p1021 rfl
             · exact L (E l7 r5) w1140 p17 p1123 rfl
         · rcases G n 582 with r6 | l6
           · rcases G n 581 with r7 | l7
             · exact L (E l5 r7) w1128 p31 p1097 rfl
             · exact L (E l7 r6) w1100 p61 p1039 rfl
           · rcases G n 583 with r7 | l7
             · exact L (E l6 r7) w1140 p23 p1117 rfl
             · exact L (E l7 r2) w1134 p31 p1103 rfl
   · rcases G n 596 with r3 | l3
     · rcases G n 590 with r4 | l4
       · rcases G n 587 with r5 | l5
         · rcases G n 585 with r6 | l6
           · exact L (E l2 r6) w1160 p7 p1153 rfl
           · rcases G n 586 with r7 | l7
             · exact L (E l6 r7) w1128 p41 p1087 rfl
             · exact L (E l7 r5) w1140 p31 p1109 rfl
         · rcases G n 588 with r6 | l6
           · exact L (E l5 r6) w1000 p173 p827 rfl
           · rcases G n 589 with r7 | l7
             · exact L (E l6 r7) w1152 p23 p1129 rfl
             · exact L (E l7 r4) w1170 p7 p1163 rfl
       · rcases G n 593 with r5 | l5
         · rcases G n 591 with r6 | l6
           · exact L (E l4 r6) w1148 p31 p1117 rfl
           · rcases G n 592 with r7 | l7
             · exact L (E l6 r7) w1176 p5 p1171 rfl
             · exact L (E l7 r5) w1140 p43 p1097 rfl
         · rcases G n 594 with r6 | l6
           · exact L (E l5 r6) w1144 p41 p1103 rfl
           · rcases G n 595 with r7 | l7
             · exact L (E l6 r7) w1184 p3 p1181 rfl
             · exact L (E l7 r3) w1176 p13 p1163 rfl
     · rcases G n 602 with r4 | l4
       · rcases G n 599 with r5 | l5
         · rcases G n 597 with r6 | l6
           · exact L (E l3 r6) w1160 p31 p1129 rfl
           · rcases G n 598 with r7 | l7
             · exact L (E l6 r7) w1140 p53 p1087 rfl
             · exact L (E l7 r5) w1188 p7 p1181 rfl
         · rcases G n 600 with r6 | l6
           · exact L (E l5 r6) w1184 p13 p1171 rfl
           · rcases G n 601 with r7 | l7
             · exact L (E l6 r7) w1176 p23 p1153 rfl
             · exact L (E l7 r4) w1092 p109 p983 rfl
       · rcases G n 605 with r5 | l5
         · rcases G n 603 with r6 | l6
           · exact L (E l4 r6) w1160 p43 p1117 rfl
           · rcases G n 604 with r7 | l7
             · exact L (E l6 r7) w1188 p17 p1171 rfl
             · exact L (E l7 r5) w1204 p3 p1201 rfl
         · rcases G n 607 with r6 | l6
           · rcases G n 606 with r7 | l7
             · exact L (E l5 r7) w1148 p61 p1087 rfl
             · exact L (E l7 r6) w1170 p41 p1129 rfl
           · rcases G n 608 with r7 | l7
             · exact L (E l6 r7) w1200 p13 p1187 rfl
             · exact L (E l7 r0) w1204 p11 p1193 rfl

private lemma c6 (n : ℕ) (l0 : 609 ≤ n) (r0 : n < 709) : 0 < a n := by
 rcases G n 659 with r1 | l1
 · rcases G n 634 with r2 | l2
   · rcases G n 621 with r3 | l3
     · rcases G n 615 with r4 | l4
       · rcases G n 612 with r5 | l5
         · rcases G n 610 with r6 | l6
           · exact L (E l0 r6) w1170 p47 p1123 rfl
           · rcases G n 611 with r7 | l7
             · exact L (E l6 r7) w1216 p3 p1213 rfl
             · exact L (E l7 r5) w1204 p17 p1187 rfl
         · rcases G n 613 with r6 | l6
           · exact L (E l5 r6) w1218 p5 p1213 rfl
           · rcases G n 614 with r7 | l7
             · exact L (E l6 r7) w1188 p37 p1151 rfl
             · exact L (E l7 r4) w1204 p23 p1181 rfl
       · rcases G n 618 with r5 | l5
         · rcases G n 616 with r6 | l6
           · exact L (E l4 r6) w1200 p29 p1171 rfl
           · rcases G n 617 with r7 | l7
             · exact L (E l6 r7) w1224 p7 p1217 rfl
             · exact L (E l7 r5) w1160 p73 p1087 rfl
         · rcases G n 619 with r6 | l6
           · exact L (E l5 r6) w1232 p3 p1229 rfl
           · rcases G n 620 with r7 | l7
             · exact L (E l6 r7) w1230 p7 p1223 rfl
             · exact L (E l7 r3) w1216 p23 p1193 rfl
     · rcases G n 627 with r4 | l4
       · rcases G n 624 with r5 | l5
         · rcases G n 622 with r6 | l6
           · exact L (E l3 r6) w1152 p89 p1063 rfl
           · rcases G n 623 with r7 | l7
             · exact L (E l6 r7) w1240 p3 p1237 rfl
             · exact L (E l7 r5) w1216 p29 p1187 rfl
         · rcases G n 625 with r6 | l6
           · exact L (E l5 r6) w1242 p5 p1237 rfl
           · rcases G n 626 with r7 | l7
             · exact L (E l6 r7) w1218 p31 p1187 rfl
             · exact L (E l7 r4) w1240 p11 p1229 rfl
       · rcases G n 630 with r5 | l5
         · rcases G n 628 with r6 | l6
           · exact L (E l4 r6) w1242 p11 p1231 rfl
           · rcases G n 629 with r7 | l7
             · exact L (E l6 r7) w1242 p13 p1229 rfl
             · exact L (E l7 r5) w1240 p17 p1223 rfl
         · rcases G n 632 with r6 | l6
           · rcases G n 631 with r7 | l7
             · exact L (E l5 r7) w1254 p5 p1249 rfl
             · exact L (E l7 r6) w1242 p19 p1223 rfl
           · rcases G n 633 with r7 | l7
             · exact L (E l6 r7) w1240 p23 p1217 rfl
             · exact L (E l7 r2) w1248 p17 p1231 rfl
   · rcases G n 646 with r3 | l3
     · rcases G n 640 with r4 | l4
       · rcases G n 637 with r5 | l5
         · rcases G n 635 with r6 | l6
           · exact L (E l2 r6) w1248 p19 p1229 rfl
           · rcases G n 636 with r7 | l7
             · exact L (E l6 r7) w1216 p53 p1163 rfl
             · exact L (E l7 r5) w1260 p11 p1249 rfl
         · rcases G n 638 with r6 | l6
           · exact L (E l5 r6) w1230 p43 p1187 rfl
           · rcases G n 639 with r7 | l7
             · exact L (E l6 r7) w1148 p127 p1021 rfl
             · exact L (E l7 r4) w1254 p23 p1231 rfl
       · rcases G n 643 with r5 | l5
         · rcases G n 641 with r6 | l6
           · exact L (E l4 r6) w1248 p31 p1217 rfl
           · rcases G n 642 with r7 | l7
             · exact L (E l6 r7) w1184 p97 p1087 rfl
             · exact L (E l7 r5) w1280 p3 p1277 rfl
         · rcases G n 644 with r6 | l6
           · exact L (E l5 r6) w1272 p13 p1259 rfl
           · rcases G n 645 with r7 | l7
             · exact L (E l6 r7) w1240 p47 p1193 rfl
             · exact L (E l7 r3) w1260 p29 p1231 rfl
     · rcases G n 652 with r4 | l4
       · rcases G n 649 with r5 | l5
         · rcases G n 647 with r6 | l6
           · exact L (E l3 r6) w1260 p31 p1229 rfl
           · rcases G n 648 with r7 | l7
             · exact L (E l6 r7) w1288 p5 p1283 rfl
             · exact L (E l7 r5) w1272 p23 p1249 rfl
         · rcases G n 650 with r6 | l6
           · exact L (E l5 r6) w1290 p7 p1283 rfl
           · rcases G n 651 with r7 | l7
             · exact L (E l6 r7) w1288 p11 p1277 rfl
             · exact L (E l7 r4) w1296 p5 p1291 rfl
       · rcases G n 655 with r5 | l5
         · rcases G n 653 with r6 | l6
           · exact L (E l4 r6) w1300 p3 p1297 rfl
           · rcases G n 654 with r7 | l7
             · exact L (E l6 r7) w1204 p101 p1103 rfl
             · exact L (E l7 r5) w1302 p5 p1297 rfl
         · rcases G n 657 with r6 | l6
           · rcases G n 656 with r7 | l7
             · exact L (E l5 r7) w1296 p13 p1283 rfl
             · exact L (E l7 r6) w1300 p11 p1289 rfl
           · rcases G n 658 with r7 | l7
             · exact L (E l6 r7) w1302 p11 p1291 rfl
             · exact L (E l7 r1) w1302 p13 p1289 rfl
 · rcases G n 684 with r2 | l2
   · rcases G n 671 with r3 | l3
     · rcases G n 665 with r4 | l4
       · rcases G n 662 with r5 | l5
         · rcases G n 660 with r6 | l6
           · exact L (E l1 r6) w1312 p5 p1307 rfl
           · rcases G n 661 with r7 | l7
             · exact L (E l6 r7) w1260 p59 p1201 rfl
             · exact L (E l7 r5) w1302 p19 p1283 rfl
         · rcases G n 663 with r6 | l6
           · exact L (E l5 r6) w1312 p11 p1301 rfl
           · rcases G n 664 with r7 | l7
             · exact L (E l6 r7) w1302 p23 p1279 rfl
             · exact L (E l7 r4) w1260 p67 p1193 rfl
       · rcases G n 668 with r5 | l5
         · rcases G n 666 with r6 | l6
           · exact L (E l4 r6) w1316 p13 p1303 rfl
           · rcases G n 667 with r7 | l7
             · exact L (E l6 r7) w1326 p5 p1321 rfl
             · exact L (E l7 r5) w1326 p7 p1319 rfl
         · rcases G n 669 with r6 | l6
           · exact L (E l5 r6) w1316 p19 p1297 rfl
           · rcases G n 670 with r7 | l7
             · exact L (E l6 r7) w1332 p5 p1327 rfl
             · exact L (E l7 r3) w1320 p19 p1301 rfl
     · rcases G n 677 with r4 | l4
       · rcases G n 674 with r5 | l5
         · rcases G n 672 with r6 | l6
           · exact L (E l3 r6) w1312 p29 p1283 rfl
           · rcases G n 673 with r7 | l7
             · exact L (E l6 r7) w1332 p11 p1321 rfl
             · exact L (E l7 r5) w1332 p13 p1319 rfl
         · rcases G n 675 with r6 | l6
           · exact L (E l5 r6) w1288 p59 p1229 rfl
           · rcases G n 676 with r7 | l7
             · exact L (E l6 r7) w1326 p23 p1303 rfl
             · exact L (E l7 r4) w1320 p31 p1289 rfl
       · rcases G n 680 with r5 | l5
         · rcases G n 678 with r6 | l6
           · exact L (E l4 r6) w1316 p37 p1279 rfl
           · rcases G n 679 with r7 | l7
             · exact L (E l6 r7) w1326 p29 p1297 rfl
             · exact L (E l7 r5) w1320 p37 p1283 rfl
         · rcases G n 682 with r6 | l6
           · rcases G n 681 with r7 | l7
             · exact L (E l5 r7) w1288 p71 p1217 rfl
             · exact L (E l7 r6) w1344 p17 p1327 rfl
           · rcases G n 683 with r7 | l7
             · exact L (E l6 r7) w1332 p31 p1301 rfl
             · exact L (E l7 r2) w1312 p53 p1259 rfl
   · rcases G n 696 with r3 | l3
     · rcases G n 690 with r4 | l4
       · rcases G n 687 with r5 | l5
         · rcases G n 685 with r6 | l6
           · exact L (E l2 r6) w1344 p23 p1321 rfl
           · rcases G n 686 with r7 | l7
             · exact L (E l6 r7) w1326 p43 p1283 rfl
             · exact L (E l7 r5) w1300 p71 p1229 rfl
         · rcases G n 688 with r6 | l6
           · exact L (E l5 r6) w1350 p23 p1327 rfl
           · rcases G n 689 with r7 | l7
             · exact L (E l6 r7) w1368 p7 p1361 rfl
             · exact L (E l7 r4) w1372 p5 p1367 rfl
       · rcases G n 693 with r5 | l5
         · rcases G n 691 with r6 | l6
           · exact L (E l4 r6) w1376 p3 p1373 rfl
           · rcases G n 692 with r7 | l7
             · exact L (E l6 r7) w1350 p31 p1319 rfl
             · exact L (E l7 r5) w1372 p11 p1361 rfl
         · rcases G n 694 with r6 | l6
           · exact L (E l5 r6) w1344 p41 p1303 rfl
           · rcases G n 695 with r7 | l7
             · exact L (E l6 r7) w1380 p7 p1373 rfl
             · exact L (E l7 r3) w1288 p101 p1187 rfl
     · rcases G n 702 with r4 | l4
       · rcases G n 699 with r5 | l5
         · rcases G n 697 with r6 | l6
           · exact L (E l3 r6) w1386 p5 p1381 rfl
           · rcases G n 698 with r7 | l7
             · exact L (E l6 r7) w1380 p13 p1367 rfl
             · exact L (E l7 r5) w1316 p79 p1237 rfl
         · rcases G n 700 with r6 | l6
           · exact L (E l5 r6) w1350 p47 p1303 rfl
           · rcases G n 701 with r7 | l7
             · exact L (E l6 r7) w1386 p13 p1373 rfl
             · exact L (E l7 r4) w1360 p41 p1319 rfl
       · rcases G n 705 with r5 | l5
         · rcases G n 703 with r6 | l6
           · exact L (E l4 r6) w1392 p11 p1381 rfl
           · rcases G n 704 with r7 | l7
             · exact L (E l6 r7) w1386 p19 p1367 rfl
             · exact L (E l7 r5) w1300 p107 p1193 rfl
         · rcases G n 707 with r6 | l6
           · rcases G n 706 with r7 | l7
             · exact L (E l5 r7) w1404 p5 p1399 rfl
             · exact L (E l7 r6) w1392 p19 p1373 rfl
           · rcases G n 708 with r7 | l7
             · exact L (E l6 r7) w1360 p53 p1307 rfl
             · exact L (E l7 r0) w1368 p47 p1321 rfl

private lemma c7 (n : ℕ) (l0 : 709 ≤ n) (r0 : n < 809) : 0 < a n := by
 rcases G n 759 with r1 | l1
 · rcases G n 734 with r2 | l2
   · rcases G n 721 with r3 | l3
     · rcases G n 715 with r4 | l4
       · rcases G n 712 with r5 | l5
         · rcases G n 710 with r6 | l6
           · exact L (E l0 r6) w1350 p67 p1283 rfl
           · rcases G n 711 with r7 | l7
             · exact L (E l6 r7) w1400 p19 p1381 rfl
             · exact L (E l7 r5) w1410 p11 p1399 rfl
         · rcases G n 713 with r6 | l6
           · exact L (E l5 r6) w1416 p7 p1409 rfl
           · rcases G n 714 with r7 | l7
             · exact L (E l6 r7) w1372 p53 p1319 rfl
             · exact L (E l7 r4) w1404 p23 p1381 rfl
       · rcases G n 718 with r5 | l5
         · rcases G n 716 with r6 | l6
           · exact L (E l4 r6) w1368 p61 p1307 rfl
           · rcases G n 717 with r7 | l7
             · exact L (E l6 r7) w1360 p71 p1289 rfl
             · exact L (E l7 r5) w1428 p5 p1423 rfl
         · rcases G n 719 with r6 | l6
           · exact L (E l5 r6) w1404 p31 p1373 rfl
           · rcases G n 720 with r7 | l7
             · exact L (E l6 r7) w1300 p137 p1163 rfl
             · exact L (E l7 r3) w1410 p29 p1381 rfl
     · rcases G n 727 with r4 | l4
       · rcases G n 724 with r5 | l5
         · rcases G n 722 with r6 | l6
           · exact L (E l3 r6) w1404 p37 p1367 rfl
           · rcases G n 723 with r7 | l7
             · exact L (E l6 r7) w1372 p71 p1301 rfl
             · exact L (E l7 r5) w1386 p59 p1327 rfl
         · rcases G n 725 with r6 | l6
           · exact L (E l5 r6) w1440 p7 p1433 rfl
           · rcases G n 726 with r7 | l7
             · exact L (E l6 r7) w1408 p41 p1367 rfl
             · exact L (E l7 r4) w1440 p11 p1429 rfl
       · rcases G n 730 with r5 | l5
         · rcases G n 728 with r6 | l6
           · exact L (E l4 r6) w1440 p13 p1427 rfl
           · rcases G n 729 with r7 | l7
             · exact L (E l6 r7) w1408 p47 p1361 rfl
             · exact L (E l7 r5) w1452 p5 p1447 rfl
         · rcases G n 732 with r6 | l6
           · rcases G n 731 with r7 | l7
             · exact L (E l5 r7) w1456 p3 p1453 rfl
             · exact L (E l7 r6) w1456 p5 p1451 rfl
           · rcases G n 733 with r7 | l7
             · exact L (E l6 r7) w1458 p5 p1453 rfl
             · exact L (E l7 r2) w1458 p7 p1451 rfl
   · rcases G n 746 with r3 | l3
     · rcases G n 740 with r4 | l4
       · rcases G n 737 with r5 | l5
         · rcases G n 735 with r6 | l6
           · exact L (E l2 r6) w1288 p179 p1109 rfl
           · rcases G n 736 with r7 | l7
             · exact L (E l6 r7) w1464 p5 p1459 rfl
             · exact L (E l7 r5) w1452 p19 p1433 rfl
         · rcases G n 738 with r6 | l6
           · exact L (E l5 r6) w1456 p17 p1439 rfl
           · rcases G n 739 with r7 | l7
             · exact L (E l6 r7) w1464 p11 p1453 rfl
             · exact L (E l7 r4) w1464 p13 p1451 rfl
       · rcases G n 743 with r5 | l5
         · rcases G n 741 with r6 | l6
           · exact L (E l4 r6) w1456 p23 p1433 rfl
           · rcases G n 742 with r7 | l7
             · exact L (E l6 r7) w1476 p5 p1471 rfl
             · exact L (E l7 r5) w1386 p97 p1289 rfl
         · rcases G n 744 with r6 | l6
           · exact L (E l5 r6) w1472 p13 p1459 rfl
           · rcases G n 745 with r7 | l7
             · exact L (E l6 r7) w1484 p3 p1481 rfl
             · exact L (E l7 r3) w1470 p19 p1451 rfl
     · rcases G n 752 with r4 | l4
       · rcases G n 749 with r5 | l5
         · rcases G n 747 with r6 | l6
           · exact L (E l3 r6) w1472 p19 p1453 rfl
           · rcases G n 748 with r7 | l7
             · exact L (E l6 r7) w1488 p5 p1483 rfl
             · exact L (E l7 r5) w1488 p7 p1481 rfl
         · rcases G n 750 with r6 | l6
           · exact L (E l5 r6) w1484 p13 p1471 rfl
           · rcases G n 751 with r7 | l7
             · exact L (E l6 r7) w1496 p3 p1493 rfl
             · exact L (E l7 r4) w1470 p31 p1439 rfl
       · rcases G n 755 with r5 | l5
         · rcases G n 753 with r6 | l6
           · exact L (E l4 r6) w1496 p7 p1489 rfl
           · rcases G n 754 with r7 | l7
             · exact L (E l6 r7) w1488 p17 p1471 rfl
             · exact L (E l7 r5) w1500 p7 p1493 rfl
         · rcases G n 757 with r6 | l6
           · rcases G n 756 with r7 | l7
             · exact L (E l5 r7) w1504 p5 p1499 rfl
             · exact L (E l7 r6) w1500 p11 p1489 rfl
           · rcases G n 758 with r7 | l7
             · exact L (E l6 r7) w1500 p13 p1487 rfl
             · exact L (E l7 r1) w1504 p11 p1493 rfl
 · rcases G n 784 with r2 | l2
   · rcases G n 771 with r3 | l3
     · rcases G n 765 with r4 | l4
       · rcases G n 762 with r5 | l5
         · rcases G n 760 with r6 | l6
           · exact L (E l1 r6) w1500 p17 p1483 rfl
           · rcases G n 761 with r7 | l7
             · exact L (E l6 r7) w1500 p19 p1481 rfl
             · exact L (E l7 r5) w1504 p17 p1487 rfl
         · rcases G n 763 with r6 | l6
           · exact L (E l5 r6) w1476 p47 p1429 rfl
           · rcases G n 764 with r7 | l7
             · exact L (E l6 r7) w1518 p7 p1511 rfl
             · exact L (E l7 r4) w1504 p23 p1481 rfl
       · rcases G n 768 with r5 | l5
         · rcases G n 766 with r6 | l6
           · exact L (E l4 r6) w1500 p29 p1471 rfl
           · rcases G n 767 with r7 | l7
             · exact L (E l6 r7) w1512 p19 p1493 rfl
             · exact L (E l7 r5) w1496 p37 p1459 rfl
         · rcases G n 769 with r6 | l6
           · exact L (E l5 r6) w1512 p23 p1489 rfl
           · rcases G n 770 with r7 | l7
             · exact L (E l6 r7) w1530 p7 p1523 rfl
             · exact L (E l7 r3) w1496 p43 p1453 rfl
     · rcases G n 777 with r4 | l4
       · rcases G n 774 with r5 | l5
         · rcases G n 772 with r6 | l6
           · exact L (E l3 r6) w1536 p5 p1531 rfl
           · rcases G n 773 with r7 | l7
             · exact L (E l6 r7) w1512 p31 p1481 rfl
             · exact L (E l7 r5) w1484 p61 p1423 rfl
         · rcases G n 775 with r6 | l6
           · exact L (E l5 r6) w1518 p29 p1489 rfl
           · rcases G n 776 with r7 | l7
             · exact L (E l6 r7) w1536 p13 p1523 rfl
             · exact L (E l7 r4) w1520 p31 p1489 rfl
       · rcases G n 780 with r5 | l5
         · rcases G n 778 with r6 | l6
           · exact L (E l4 r6) w1548 p5 p1543 rfl
           · rcases G n 779 with r7 | l7
             · exact L (E l6 r7) w1518 p37 p1481 rfl
             · exact L (E l7 r5) w1540 p17 p1523 rfl
         · rcases G n 782 with r6 | l6
           · rcases G n 781 with r7 | l7
             · exact L (E l5 r7) w1554 p5 p1549 rfl
             · exact L (E l7 r6) w1530 p31 p1499 rfl
           · rcases G n 783 with r7 | l7
             · exact L (E l6 r7) w1496 p67 p1429 rfl
             · exact L (E l7 r2) w1554 p11 p1543 rfl
   · rcases G n 796 with r3 | l3
     · rcases G n 790 with r4 | l4
       · rcases G n 787 with r5 | l5
         · rcases G n 785 with r6 | l6
           · exact L (E l2 r6) w1560 p7 p1553 rfl
           · rcases G n 786 with r7 | l7
             · exact L (E l6 r7) w1540 p29 p1511 rfl
             · exact L (E l7 r5) w1560 p11 p1549 rfl
         · rcases G n 788 with r6 | l6
           · exact L (E l5 r6) w1566 p7 p1559 rfl
           · rcases G n 789 with r7 | l7
             · exact L (E l6 r7) w1504 p71 p1433 rfl
             · exact L (E l7 r4) w1560 p17 p1543 rfl
       · rcases G n 793 with r5 | l5
         · rcases G n 791 with r6 | l6
           · exact L (E l4 r6) w1566 p13 p1553 rfl
           · rcases G n 792 with r7 | l7
             · exact L (E l6 r7) w1540 p41 p1499 rfl
             · exact L (E l7 r5) w1566 p17 p1549 rfl
         · rcases G n 794 with r6 | l6
           · exact L (E l5 r6) w1554 p31 p1523 rfl
           · rcases G n 795 with r7 | l7
             · exact L (E l6 r7) w1568 p19 p1549 rfl
             · exact L (E l7 r3) w1584 p5 p1579 rfl
     · rcases G n 802 with r4 | l4
       · rcases G n 799 with r5 | l5
         · rcases G n 797 with r6 | l6
           · exact L (E l3 r6) w1512 p79 p1433 rfl
           · rcases G n 798 with r7 | l7
             · exact L (E l6 r7) w1540 p53 p1487 rfl
             · exact L (E l7 r5) w1512 p83 p1429 rfl
         · rcases G n 800 with r6 | l6
           · exact L (E l5 r6) w1590 p7 p1583 rfl
           · rcases G n 801 with r7 | l7
             · exact L (E l6 r7) w1540 p59 p1481 rfl
             · exact L (E l7 r4) w1590 p11 p1579 rfl
       · rcases G n 805 with r5 | l5
         · rcases G n 803 with r6 | l6
           · exact L (E l4 r6) w1600 p3 p1597 rfl
           · rcases G n 804 with r7 | l7
             · exact L (E l6 r7) w1568 p37 p1531 rfl
             · exact L (E l7 r5) w1548 p59 p1489 rfl
         · rcases G n 807 with r6 | l6
           · rcases G n 806 with r7 | l7
             · exact L (E l5 r7) w1596 p13 p1583 rfl
             · exact L (E l7 r6) w1360 p251 p1109 rfl
           · rcases G n 808 with r7 | l7
             · exact L (E l6 r7) w1596 p17 p1579 rfl
             · exact L (E l7 r0) w1584 p31 p1553 rfl

private lemma c8 (n : ℕ) (l0 : 809 ≤ n) (r0 : n < 909) : 0 < a n := by
 rcases G n 859 with r1 | l1
 · rcases G n 834 with r2 | l2
   · rcases G n 821 with r3 | l3
     · rcases G n 815 with r4 | l4
       · rcases G n 812 with r5 | l5
         · rcases G n 810 with r6 | l6
           · exact L (E l0 r6) w1600 p17 p1583 rfl
           · rcases G n 811 with r7 | l7
             · exact L (E l6 r7) w1536 p83 p1453 rfl
             · exact L (E l7 r5) w1590 p31 p1559 rfl
         · rcases G n 813 with r6 | l6
           · exact L (E l5 r6) w1472 p151 p1321 rfl
           · rcases G n 814 with r7 | l7
             · exact L (E l6 r7) w1596 p29 p1567 rfl
             · exact L (E l7 r4) w1624 p3 p1621 rfl
       · rcases G n 818 with r5 | l5
         · rcases G n 816 with r6 | l6
           · exact L (E l4 r6) w1624 p5 p1619 rfl
           · rcases G n 817 with r7 | l7
             · exact L (E l6 r7) w1620 p11 p1609 rfl
             · exact L (E l7 r5) w1620 p13 p1607 rfl
         · rcases G n 819 with r6 | l6
           · exact L (E l5 r6) w1624 p11 p1613 rfl
           · rcases G n 820 with r7 | l7
             · exact L (E l6 r7) w1632 p5 p1627 rfl
             · exact L (E l7 r3) w1620 p19 p1601 rfl
     · rcases G n 827 with r4 | l4
       · rcases G n 824 with r5 | l5
         · rcases G n 822 with r6 | l6
           · exact L (E l3 r6) w1624 p17 p1607 rfl
           · rcases G n 823 with r7 | l7
             · exact L (E l6 r7) w1640 p3 p1637 rfl
             · exact L (E l7 r5) w1632 p13 p1619 rfl
         · rcases G n 825 with r6 | l6
           · exact L (E l5 r6) w1624 p23 p1601 rfl
           · rcases G n 826 with r7 | l7
             · exact L (E l6 r7) w1638 p11 p1627 rfl
             · exact L (E l7 r4) w1632 p19 p1613 rfl
       · rcases G n 830 with r5 | l5
         · rcases G n 828 with r6 | l6
           · exact L (E l4 r6) w1640 p13 p1627 rfl
           · rcases G n 829 with r7 | l7
             · exact L (E l6 r7) w1638 p17 p1621 rfl
             · exact L (E l7 r5) w1638 p19 p1619 rfl
         · rcases G n 832 with r6 | l6
           · rcases G n 831 with r7 | l7
             · exact L (E l5 r7) w1640 p19 p1621 rfl
             · exact L (E l7 r6) w1620 p41 p1579 rfl
           · rcases G n 833 with r7 | l7
             · exact L (E l6 r7) w1650 p13 p1637 rfl
             · exact L (E l7 r2) w1624 p41 p1583 rfl
   · rcases G n 846 with r3 | l3
     · rcases G n 840 with r4 | l4
       · rcases G n 837 with r5 | l5
         · rcases G n 835 with r6 | l6
           · exact L (E l2 r6) w1638 p29 p1609 rfl
           · rcases G n 836 with r7 | l7
             · exact L (E l6 r7) w1638 p31 p1607 rfl
             · exact L (E l7 r5) w1664 p7 p1657 rfl
         · rcases G n 838 with r6 | l6
           · exact L (E l5 r6) w1650 p23 p1627 rfl
           · rcases G n 839 with r7 | l7
             · exact L (E l6 r7) w1672 p3 p1669 rfl
             · exact L (E l7 r4) w1672 p5 p1667 rfl
       · rcases G n 843 with r5 | l5
         · rcases G n 841 with r6 | l6
           · exact L (E l4 r6) w1674 p5 p1669 rfl
           · rcases G n 842 with r7 | l7
             · exact L (E l6 r7) w1674 p7 p1667 rfl
             · exact L (E l7 r5) w1640 p43 p1597 rfl
         · rcases G n 844 with r6 | l6
           · exact L (E l5 r6) w1674 p11 p1663 rfl
           · rcases G n 845 with r7 | l7
             · exact L (E l6 r7) w1650 p37 p1613 rfl
             · exact L (E l7 r3) w1600 p89 p1511 rfl
     · rcases G n 852 with r4 | l4
       · rcases G n 849 with r5 | l5
         · rcases G n 847 with r6 | l6
           · exact L (E l3 r6) w1680 p11 p1669 rfl
           · rcases G n 848 with r7 | l7
             · exact L (E l6 r7) w1680 p13 p1667 rfl
             · exact L (E l7 r5) w1624 p71 p1553 rfl
         · rcases G n 850 with r6 | l6
           · exact L (E l5 r6) w1680 p17 p1663 rfl
           · rcases G n 851 with r7 | l7
             · exact L (E l6 r7) w1696 p3 p1693 rfl
             · exact L (E l7 r4) w1664 p37 p1627 rfl
       · rcases G n 855 with r5 | l5
         · rcases G n 853 with r6 | l6
           · exact L (E l4 r6) w1700 p3 p1697 rfl
           · rcases G n 854 with r7 | l7
             · exact L (E l6 r7) w1638 p67 p1571 rfl
             · exact L (E l7 r5) w1700 p7 p1693 rfl
         · rcases G n 857 with r6 | l6
           · rcases G n 856 with r7 | l7
             · exact L (E l5 r7) w1638 p71 p1567 rfl
             · exact L (E l7 r6) w1674 p37 p1637 rfl
           · rcases G n 858 with r7 | l7
             · exact L (E l6 r7) w1640 p73 p1567 rfl
             · exact L (E l7 r1) w1692 p23 p1669 rfl
 · rcases G n 884 with r2 | l2
   · rcases G n 871 with r3 | l3
     · rcases G n 865 with r4 | l4
       · rcases G n 862 with r5 | l5
         · rcases G n 860 with r6 | l6
           · exact L (E l1 r6) w1650 p67 p1583 rfl
           · rcases G n 861 with r7 | l7
             · exact L (E l6 r7) w1540 p179 p1361 rfl
             · exact L (E l7 r5) w1710 p11 p1699 rfl
         · rcases G n 863 with r6 | l6
           · exact L (E l5 r6) w1716 p7 p1709 rfl
           · rcases G n 864 with r7 | l7
             · exact L (E l6 r7) w1696 p29 p1667 rfl
             · exact L (E l7 r4) w1710 p17 p1693 rfl
       · rcases G n 868 with r5 | l5
         · rcases G n 866 with r6 | l6
           · exact L (E l4 r6) w1656 p73 p1583 rfl
           · rcases G n 867 with r7 | l7
             · exact L (E l6 r7) w1720 p11 p1709 rfl
             · exact L (E l7 r5) w1728 p5 p1723 rfl
         · rcases G n 869 with r6 | l6
           · exact L (E l5 r6) w1728 p7 p1721 rfl
           · rcases G n 870 with r7 | l7
             · exact L (E l6 r7) w1700 p37 p1663 rfl
             · exact L (E l7 r3) w1736 p3 p1733 rfl
     · rcases G n 877 with r4 | l4
       · rcases G n 874 with r5 | l5
         · rcases G n 872 with r6 | l6
           · exact L (E l3 r6) w1680 p61 p1619 rfl
           · rcases G n 873 with r7 | l7
             · exact L (E l6 r7) w1720 p23 p1697 rfl
             · exact L (E l7 r5) w1722 p23 p1699 rfl
         · rcases G n 875 with r6 | l6
           · exact L (E l5 r6) w1740 p7 p1733 rfl
           · rcases G n 876 with r7 | l7
             · exact L (E l6 r7) w1736 p13 p1723 rfl
             · exact L (E l7 r4) w1722 p29 p1693 rfl
       · rcases G n 880 with r5 | l5
         · rcases G n 878 with r6 | l6
           · exact L (E l4 r6) w1710 p43 p1667 rfl
           · rcases G n 879 with r7 | l7
             · exact L (E l6 r7) w1696 p59 p1637 rfl
             · exact L (E l7 r5) w1740 p17 p1723 rfl
         · rcases G n 882 with r6 | l6
           · rcases G n 881 with r7 | l7
             · exact L (E l5 r7) w1740 p19 p1721 rfl
             · exact L (E l7 r6) w1672 p89 p1583 rfl
           · rcases G n 883 with r7 | l7
             · exact L (E l6 r7) w1716 p47 p1669 rfl
             · exact L (E l7 r2) w1692 p73 p1619 rfl
   · rcases G n 896 with r3 | l3
     · rcases G n 890 with r4 | l4
       · rcases G n 887 with r5 | l5
         · rcases G n 885 with r6 | l6
           · exact L (E l2 r6) w1760 p7 p1753 rfl
           · rcases G n 886 with r7 | l7
             · exact L (E l6 r7) w1764 p5 p1759 rfl
             · exact L (E l7 r5) w1740 p31 p1709 rfl
         · rcases G n 888 with r6 | l6
           · exact L (E l5 r6) w1760 p13 p1747 rfl
           · rcases G n 889 with r7 | l7
             · exact L (E l6 r7) w1764 p11 p1753 rfl
             · exact L (E l7 r4) w1680 p97 p1583 rfl
       · rcases G n 893 with r5 | l5
         · rcases G n 891 with r6 | l6
           · exact L (E l4 r6) w1760 p19 p1741 rfl
           · rcases G n 892 with r7 | l7
             · exact L (E l6 r7) w1770 p11 p1759 rfl
             · exact L (E l7 r5) w1740 p43 p1697 rfl
         · rcases G n 894 with r6 | l6
           · exact L (E l5 r6) w1696 p89 p1607 rfl
           · rcases G n 895 with r7 | l7
             · exact L (E l6 r7) w1782 p5 p1777 rfl
             · exact L (E l7 r3) w1728 p61 p1667 rfl
     · rcases G n 902 with r4 | l4
       · rcases G n 899 with r5 | l5
         · rcases G n 897 with r6 | l6
           · exact L (E l3 r6) w1640 p151 p1489 rfl
           · rcases G n 898 with r7 | l7
             · exact L (E l6 r7) w1776 p17 p1759 rfl
             · exact L (E l7 r5) w1792 p3 p1789 rfl
         · rcases G n 900 with r6 | l6
           · exact L (E l5 r6) w1792 p5 p1787 rfl
           · rcases G n 901 with r7 | l7
             · exact L (E l6 r7) w1794 p5 p1789 rfl
             · exact L (E l7 r4) w1794 p7 p1787 rfl
       · rcases G n 905 with r5 | l5
         · rcases G n 903 with r6 | l6
           · exact L (E l4 r6) w1736 p67 p1669 rfl
           · rcases G n 904 with r7 | l7
             · exact L (E l6 r7) w1794 p11 p1783 rfl
             · exact L (E l7 r5) w1770 p37 p1733 rfl
         · rcases G n 907 with r6 | l6
           · rcases G n 906 with r7 | l7
             · exact L (E l5 r7) w1736 p73 p1663 rfl
             · exact L (E l7 r6) w1806 p5 p1801 rfl
           · rcases G n 908 with r7 | l7
             · exact L (E l6 r7) w1800 p13 p1787 rfl
             · exact L (E l7 r0) w1768 p47 p1721 rfl

private lemma c9 (n : ℕ) (l0 : 909 ≤ n) (r0 : n < 1009) : 0 < a n := by
 rcases G n 959 with r1 | l1
 · rcases G n 934 with r2 | l2
   · rcases G n 921 with r3 | l3
     · rcases G n 915 with r4 | l4
       · rcases G n 912 with r5 | l5
         · rcases G n 910 with r6 | l6
           · exact L (E l0 r6) w1800 p17 p1783 rfl
           · rcases G n 911 with r7 | l7
             · exact L (E l6 r7) w1776 p43 p1733 rfl
             · exact L (E l7 r5) w1760 p61 p1699 rfl
         · rcases G n 913 with r6 | l6
           · exact L (E l5 r6) w1806 p17 p1789 rfl
           · rcases G n 914 with r7 | l7
             · exact L (E l6 r7) w1806 p19 p1787 rfl
             · exact L (E l7 r4) w1768 p59 p1709 rfl
       · rcases G n 918 with r5 | l5
         · rcases G n 916 with r6 | l6
           · exact L (E l4 r6) w1806 p23 p1783 rfl
           · rcases G n 917 with r7 | l7
             · exact L (E l6 r7) w1770 p61 p1709 rfl
             · exact L (E l7 r5) w1720 p113 p1607 rfl
         · rcases G n 919 with r6 | l6
           · exact L (E l5 r6) w1806 p29 p1777 rfl
           · rcases G n 920 with r7 | l7
             · exact L (E l6 r7) w1830 p7 p1823 rfl
             · exact L (E l7 r3) w1820 p19 p1801 rfl
     · rcases G n 927 with r4 | l4
       · rcases G n 924 with r5 | l5
         · rcases G n 922 with r6 | l6
           · exact L (E l3 r6) w1836 p5 p1831 rfl
           · rcases G n 923 with r7 | l7
             · exact L (E l6 r7) w1782 p61 p1721 rfl
             · exact L (E l7 r5) w1736 p109 p1627 rfl
         · rcases G n 925 with r6 | l6
           · exact L (E l5 r6) w1824 p23 p1801 rfl
           · rcases G n 926 with r7 | l7
             · exact L (E l6 r7) w1836 p13 p1823 rfl
             · exact L (E l7 r4) w1820 p31 p1789 rfl
       · rcases G n 930 with r5 | l5
         · rcases G n 928 with r6 | l6
           · exact L (E l4 r6) w1806 p47 p1759 rfl
           · rcases G n 929 with r7 | l7
             · exact L (E l6 r7) w1794 p61 p1733 rfl
             · exact L (E l7 r5) w1840 p17 p1823 rfl
         · rcases G n 932 with r6 | l6
           · rcases G n 931 with r7 | l7
             · exact L (E l5 r7) w1830 p29 p1801 rfl
             · exact L (E l7 r6) w1824 p37 p1787 rfl
           · rcases G n 933 with r7 | l7
             · exact L (E l6 r7) w1820 p43 p1777 rfl
             · exact L (E l7 r2) w1848 p17 p1831 rfl
   · rcases G n 946 with r3 | l3
     · rcases G n 940 with r4 | l4
       · rcases G n 937 with r5 | l5
         · rcases G n 935 with r6 | l6
           · exact L (E l2 r6) w1800 p67 p1733 rfl
           · rcases G n 936 with r7 | l7
             · exact L (E l6 r7) w1840 p29 p1811 rfl
             · exact L (E l7 r5) w1830 p41 p1789 rfl
         · rcases G n 938 with r6 | l6
           · exact L (E l5 r6) w1860 p13 p1847 rfl
           · rcases G n 939 with r7 | l7
             · exact L (E l6 r7) w1792 p83 p1709 rfl
             · exact L (E l7 r4) w1872 p5 p1867 rfl
       · rcases G n 943 with r5 | l5
         · rcases G n 941 with r6 | l6
           · exact L (E l4 r6) w1806 p73 p1733 rfl
           · rcases G n 942 with r7 | l7
             · exact L (E l6 r7) w1820 p61 p1759 rfl
             · exact L (E l7 r5) w1880 p3 p1877 rfl
         · rcases G n 944 with r6 | l6
           · exact L (E l5 r6) w1848 p37 p1811 rfl
           · rcases G n 945 with r7 | l7
             · exact L (E l6 r7) w1880 p7 p1873 rfl
             · exact L (E l7 r3) w1860 p29 p1831 rfl
     · rcases G n 952 with r4 | l4
       · rcases G n 949 with r5 | l5
         · rcases G n 947 with r6 | l6
           · exact L (E l3 r6) w1794 p97 p1697 rfl
           · rcases G n 948 with r7 | l7
             · exact L (E l6 r7) w1880 p13 p1867 rfl
             · exact L (E l7 r5) w1848 p47 p1801 rfl
         · rcases G n 950 with r6 | l6
           · exact L (E l5 r6) w1860 p37 p1823 rfl
           · rcases G n 951 with r7 | l7
             · exact L (E l6 r7) w1888 p11 p1877 rfl
             · exact L (E l7 r4) w1890 p11 p1879 rfl
       · rcases G n 955 with r5 | l5
         · rcases G n 953 with r6 | l6
           · exact L (E l4 r6) w1890 p13 p1877 rfl
           · rcases G n 954 with r7 | l7
             · exact L (E l6 r7) w1888 p17 p1871 rfl
             · exact L (E l7 r5) w1904 p3 p1901 rfl
         · rcases G n 957 with r6 | l6
           · rcases G n 956 with r7 | l7
             · exact L (E l5 r7) w1890 p19 p1871 rfl
             · exact L (E l7 r6) w1900 p11 p1889 rfl
           · rcases G n 958 with r7 | l7
             · exact L (E l6 r7) w1890 p23 p1867 rfl
             · exact L (E l7 r1) w1908 p7 p1901 rfl
 · rcases G n 984 with r2 | l2
   · rcases G n 971 with r3 | l3
     · rcases G n 965 with r4 | l4
       · rcases G n 962 with r5 | l5
         · rcases G n 960 with r6 | l6
           · exact L (E l1 r6) w1820 p97 p1723 rfl
           · rcases G n 961 with r7 | l7
             · exact L (E l6 r7) w1890 p29 p1861 rfl
             · exact L (E l7 r5) w1914 p7 p1907 rfl
         · rcases G n 963 with r6 | l6
           · exact L (E l5 r6) w1900 p23 p1877 rfl
           · rcases G n 964 with r7 | l7
             · exact L (E l6 r7) w1836 p89 p1747 rfl
             · exact L (E l7 r4) w1920 p7 p1913 rfl
       · rcases G n 968 with r5 | l5
         · rcases G n 966 with r6 | l6
           · exact L (E l4 r6) w1900 p29 p1871 rfl
           · rcases G n 967 with r7 | l7
             · exact L (E l6 r7) w1860 p71 p1789 rfl
             · exact L (E l7 r5) w1920 p13 p1907 rfl
         · rcases G n 969 with r6 | l6
           · exact L (E l5 r6) w1904 p31 p1873 rfl
           · rcases G n 970 with r7 | l7
             · exact L (E l6 r7) w1908 p29 p1879 rfl
             · exact L (E l7 r3) w1936 p3 p1933 rfl
     · rcases G n 977 with r4 | l4
       · rcases G n 974 with r5 | l5
         · rcases G n 972 with r6 | l6
           · exact L (E l3 r6) w1936 p5 p1931 rfl
           · rcases G n 973 with r7 | l7
             · exact L (E l6 r7) w1872 p71 p1801 rfl
             · exact L (E l7 r5) w1908 p37 p1871 rfl
         · rcases G n 975 with r6 | l6
           · exact L (E l5 r6) w1904 p43 p1861 rfl
           · rcases G n 976 with r7 | l7
             · exact L (E l6 r7) w1908 p41 p1867 rfl
             · exact L (E l7 r4) w1932 p19 p1913 rfl
       · rcases G n 980 with r5 | l5
         · rcases G n 978 with r6 | l6
           · exact L (E l4 r6) w1900 p53 p1847 rfl
           · rcases G n 979 with r7 | l7
             · exact L (E l6 r7) w1952 p3 p1949 rfl
             · exact L (E l7 r5) w1944 p13 p1931 rfl
         · rcases G n 982 with r6 | l6
           · rcases G n 981 with r7 | l7
             · exact L (E l5 r7) w1936 p23 p1913 rfl
             · exact L (E l7 r6) w1920 p41 p1879 rfl
           · rcases G n 983 with r7 | l7
             · exact L (E l6 r7) w1932 p31 p1901 rfl
             · exact L (E l7 r2) w1936 p29 p1907 rfl
   · rcases G n 996 with r3 | l3
     · rcases G n 990 with r4 | l4
       · rcases G n 987 with r5 | l5
         · rcases G n 985 with r6 | l6
           · exact L (E l2 r6) w1950 p17 p1933 rfl
           · rcases G n 986 with r7 | l7
             · exact L (E l6 r7) w1950 p19 p1931 rfl
             · exact L (E l7 r5) w1960 p11 p1949 rfl
         · rcases G n 988 with r6 | l6
           · exact L (E l5 r6) w1920 p53 p1867 rfl
           · rcases G n 989 with r7 | l7
             · exact L (E l6 r7) w1944 p31 p1913 rfl
             · exact L (E l7 r4) w1904 p73 p1831 rfl
       · rcases G n 993 with r5 | l5
         · rcases G n 991 with r6 | l6
           · exact L (E l4 r6) w1976 p3 p1973 rfl
           · rcases G n 992 with r7 | l7
             · exact L (E l6 r7) w1944 p37 p1907 rfl
             · exact L (E l7 r5) w1936 p47 p1889 rfl
         · rcases G n 994 with r6 | l6
           · exact L (E l5 r6) w1968 p17 p1951 rfl
           · rcases G n 995 with r7 | l7
             · exact L (E l6 r7) w1980 p7 p1973 rfl
             · exact L (E l7 r3) w1984 p5 p1979 rfl
     · rcases G n 1002 with r4 | l4
       · rcases G n 999 with r5 | l5
         · rcases G n 997 with r6 | l6
           · exact L (E l3 r6) w1932 p59 p1873 rfl
           · rcases G n 998 with r7 | l7
             · exact L (E l6 r7) w1950 p43 p1907 rfl
             · exact L (E l7 r5) w1984 p11 p1973 rfl
         · rcases G n 1000 with r6 | l6
           · exact L (E l5 r6) w1974 p23 p1951 rfl
           · rcases G n 1001 with r7 | l7
             · exact L (E l6 r7) w1860 p139 p1721 rfl
             · exact L (E l7 r4) w1720 p281 p1439 rfl
       · rcases G n 1005 with r5 | l5
         · rcases G n 1003 with r6 | l6
           · exact L (E l4 r6) w2000 p3 p1997 rfl
           · rcases G n 1004 with r7 | l7
             · exact L (E l6 r7) w1968 p37 p1931 rfl
             · exact L (E l7 r5) w2000 p7 p1993 rfl
         · rcases G n 1007 with r6 | l6
           · rcases G n 1006 with r7 | l7
             · exact L (E l5 r7) w1998 p11 p1987 rfl
             · exact L (E l7 r6) w1980 p31 p1949 rfl
           · rcases G n 1008 with r7 | l7
             · exact L (E l6 r7) w2000 p13 p1987 rfl
             · exact L (E l7 r0) w1974 p41 p1933 rfl

private lemma c10 (n : ℕ) (l0 : 1009 ≤ n) (r0 : n < 1109) : 0 < a n := by
 rcases G n 1059 with r1 | l1
 · rcases G n 1034 with r2 | l2
   · rcases G n 1021 with r3 | l3
     · rcases G n 1015 with r4 | l4
       · rcases G n 1012 with r5 | l5
         · rcases G n 1010 with r6 | l6
           · exact L (E l0 r6) w2010 p7 p2003 rfl
           · rcases G n 1011 with r7 | l7
             · exact L (E l6 r7) w1976 p43 p1933 rfl
             · exact L (E l7 r5) w2016 p5 p2011 rfl
         · rcases G n 1013 with r6 | l6
           · exact L (E l5 r6) w2010 p13 p1997 rfl
           · rcases G n 1014 with r7 | l7
             · exact L (E l6 r7) w1952 p73 p1879 rfl
             · exact L (E l7 r4) w2010 p17 p1993 rfl
       · rcases G n 1018 with r5 | l5
         · rcases G n 1016 with r6 | l6
           · exact L (E l4 r6) w2016 p13 p2003 rfl
           · rcases G n 1017 with r7 | l7
             · exact L (E l6 r7) w2024 p7 p2017 rfl
             · exact L (E l7 r5) w2016 p17 p1999 rfl
         · rcases G n 1019 with r6 | l6
           · exact L (E l5 r6) w2016 p19 p1997 rfl
           · rcases G n 1020 with r7 | l7
             · exact L (E l6 r7) w2024 p13 p2011 rfl
             · exact L (E l7 r3) w2028 p11 p2017 rfl
     · rcases G n 1027 with r4 | l4
       · rcases G n 1024 with r5 | l5
         · rcases G n 1022 with r6 | l6
           · exact L (E l3 r6) w2010 p31 p1979 rfl
           · rcases G n 1023 with r7 | l7
             · exact L (E l6 r7) w1960 p83 p1877 rfl
             · exact L (E l7 r5) w2028 p17 p2011 rfl
         · rcases G n 1025 with r6 | l6
           · exact L (E l5 r6) w2010 p37 p1973 rfl
           · rcases G n 1026 with r7 | l7
             · exact L (E l6 r7) w1960 p89 p1871 rfl
             · exact L (E l7 r4) w2040 p11 p2029 rfl
       · rcases G n 1030 with r5 | l5
         · rcases G n 1028 with r6 | l6
           · exact L (E l4 r6) w2046 p7 p2039 rfl
           · rcases G n 1029 with r7 | l7
             · exact L (E l6 r7) w2024 p31 p1993 rfl
             · exact L (E l7 r5) w2028 p29 p1999 rfl
         · rcases G n 1032 with r6 | l6
           · rcases G n 1031 with r7 | l7
             · exact L (E l5 r7) w2028 p31 p1997 rfl
             · exact L (E l7 r6) w2024 p37 p1987 rfl
           · rcases G n 1033 with r7 | l7
             · exact L (E l6 r7) w2058 p5 p2053 rfl
             · exact L (E l7 r2) w2052 p13 p2039 rfl
   · rcases G n 1046 with r3 | l3
     · rcases G n 1040 with r4 | l4
       · rcases G n 1037 with r5 | l5
         · rcases G n 1035 with r6 | l6
           · exact L (E l2 r6) w2048 p19 p2029 rfl
           · rcases G n 1036 with r7 | l7
             · exact L (E l6 r7) w2040 p29 p2011 rfl
             · exact L (E l7 r5) w2010 p61 p1949 rfl
         · rcases G n 1038 with r6 | l6
           · exact L (E l5 r6) w1976 p97 p1879 rfl
           · rcases G n 1039 with r7 | l7
             · exact L (E l6 r7) w2072 p3 p2069 rfl
             · exact L (E l7 r4) w2070 p7 p2063 rfl
       · rcases G n 1043 with r5 | l5
         · rcases G n 1041 with r6 | l6
           · exact L (E l4 r6) w2048 p31 p2017 rfl
           · rcases G n 1042 with r7 | l7
             · exact L (E l6 r7) w2040 p41 p1999 rfl
             · exact L (E l7 r5) w2040 p43 p1997 rfl
         · rcases G n 1044 with r6 | l6
           · exact L (E l5 r6) w2048 p37 p2011 rfl
           · rcases G n 1045 with r7 | l7
             · exact L (E l6 r7) w2070 p17 p2053 rfl
             · exact L (E l7 r3) w2058 p31 p2027 rfl
     · rcases G n 1052 with r4 | l4
       · rcases G n 1049 with r5 | l5
         · rcases G n 1047 with r6 | l6
           · exact L (E l3 r6) w2080 p11 p2069 rfl
           · rcases G n 1048 with r7 | l7
             · exact L (E l6 r7) w2088 p5 p2083 rfl
             · exact L (E l7 r5) w2088 p7 p2081 rfl
         · rcases G n 1050 with r6 | l6
           · exact L (E l5 r6) w2080 p17 p2063 rfl
           · rcases G n 1051 with r7 | l7
             · exact L (E l6 r7) w2058 p41 p2017 rfl
             · exact L (E l7 r4) w2070 p31 p2039 rfl
       · rcases G n 1055 with r5 | l5
         · rcases G n 1053 with r6 | l6
           · exact L (E l4 r6) w1952 p151 p1801 rfl
           · rcases G n 1054 with r7 | l7
             · exact L (E l6 r7) w2058 p47 p2011 rfl
             · exact L (E l7 r5) w2088 p19 p2069 rfl
         · rcases G n 1057 with r6 | l6
           · rcases G n 1056 with r7 | l7
             · exact L (E l5 r7) w2048 p61 p1987 rfl
             · exact L (E l7 r6) w2100 p11 p2089 rfl
           · rcases G n 1058 with r7 | l7
             · exact L (E l6 r7) w2106 p7 p2099 rfl
             · exact L (E l7 r1) w2072 p43 p2029 rfl
 · rcases G n 1084 with r2 | l2
   · rcases G n 1071 with r3 | l3
     · rcases G n 1065 with r4 | l4
       · rcases G n 1062 with r5 | l5
         · rcases G n 1060 with r6 | l6
           · exact L (E l1 r6) w2100 p17 p2083 rfl
           · rcases G n 1061 with r7 | l7
             · exact L (E l6 r7) w2100 p19 p2081 rfl
             · exact L (E l7 r5) w2080 p41 p2039 rfl
         · rcases G n 1063 with r6 | l6
           · exact L (E l5 r6) w2106 p17 p2089 rfl
           · rcases G n 1064 with r7 | l7
             · exact L (E l6 r7) w2112 p13 p2099 rfl
             · exact L (E l7 r4) w2120 p7 p2113 rfl
       · rcases G n 1068 with r5 | l5
         · rcases G n 1066 with r6 | l6
           · exact L (E l4 r6) w2106 p23 p2083 rfl
           · rcases G n 1067 with r7 | l7
             · exact L (E l6 r7) w2100 p31 p2069 rfl
             · exact L (E l7 r5) w2080 p53 p2027 rfl
         · rcases G n 1069 with r6 | l6
           · exact L (E l5 r6) w2124 p11 p2113 rfl
           · rcases G n 1070 with r7 | l7
             · exact L (E l6 r7) w2124 p13 p2111 rfl
             · exact L (E l7 r3) w2000 p139 p1861 rfl
     · rcases G n 1077 with r4 | l4
       · rcases G n 1074 with r5 | l5
         · rcases G n 1072 with r6 | l6
           · exact L (E l3 r6) w2112 p29 p2083 rfl
           · rcases G n 1073 with r7 | l7
             · exact L (E l6 r7) w2112 p31 p2081 rfl
             · exact L (E l7 r5) w2128 p17 p2111 rfl
         · rcases G n 1075 with r6 | l6
           · exact L (E l5 r6) w2142 p5 p2137 rfl
           · rcases G n 1076 with r7 | l7
             · exact L (E l6 r7) w2130 p19 p2111 rfl
             · exact L (E l7 r4) w2120 p31 p2089 rfl
       · rcases G n 1080 with r5 | l5
         · rcases G n 1078 with r6 | l6
           · exact L (E l4 r6) w2142 p11 p2131 rfl
           · rcases G n 1079 with r7 | l7
             · exact L (E l6 r7) w2142 p13 p2129 rfl
             · exact L (E l7 r5) w2128 p29 p2099 rfl
         · rcases G n 1082 with r6 | l6
           · rcases G n 1081 with r7 | l7
             · exact L (E l5 r7) w2156 p3 p2153 rfl
             · exact L (E l7 r6) w2130 p31 p2099 rfl
           · rcases G n 1083 with r7 | l7
             · exact L (E l6 r7) w2080 p83 p1997 rfl
             · exact L (E l7 r2) w2124 p41 p2083 rfl
   · rcases G n 1096 with r3 | l3
     · rcases G n 1090 with r4 | l4
       · rcases G n 1087 with r5 | l5
         · rcases G n 1085 with r6 | l6
           · exact L (E l2 r6) w2160 p7 p2153 rfl
           · rcases G n 1086 with r7 | l7
             · exact L (E l6 r7) w2156 p13 p2143 rfl
             · exact L (E l7 r5) w2142 p29 p2113 rfl
         · rcases G n 1088 with r6 | l6
           · exact L (E l5 r6) w2142 p31 p2111 rfl
           · rcases G n 1089 with r7 | l7
             · exact L (E l6 r7) w2156 p19 p2137 rfl
             · exact L (E l7 r4) w2160 p17 p2143 rfl
       · rcases G n 1093 with r5 | l5
         · rcases G n 1091 with r6 | l6
           · exact L (E l4 r6) w2160 p19 p2141 rfl
           · rcases G n 1092 with r7 | l7
             · exact L (E l6 r7) w2080 p101 p1979 rfl
             · exact L (E l7 r5) w2160 p23 p2137 rfl
         · rcases G n 1094 with r6 | l6
           · exact L (E l5 r6) w2142 p43 p2099 rfl
           · rcases G n 1095 with r7 | l7
             · exact L (E l6 r7) w2128 p59 p2069 rfl
             · exact L (E l7 r3) w2184 p5 p2179 rfl
     · rcases G n 1102 with r4 | l4
       · rcases G n 1099 with r5 | l5
         · rcases G n 1097 with r6 | l6
           · exact L (E l3 r6) w2160 p31 p2129 rfl
           · rcases G n 1098 with r7 | l7
             · exact L (E l6 r7) w1900 p293 p1607 rfl
             · exact L (E l7 r5) w2178 p17 p2161 rfl
         · rcases G n 1100 with r6 | l6
           · exact L (E l5 r6) w2130 p67 p2063 rfl
           · rcases G n 1101 with r7 | l7
             · exact L (E l6 r7) w2176 p23 p2153 rfl
             · exact L (E l7 r4) w2190 p11 p2179 rfl
       · rcases G n 1105 with r5 | l5
         · rcases G n 1103 with r6 | l6
           · exact L (E l4 r6) w2142 p61 p2081 rfl
           · rcases G n 1104 with r7 | l7
             · exact L (E l6 r7) w1976 p229 p1747 rfl
             · exact L (E l7 r5) w2184 p23 p2161 rfl
         · rcases G n 1107 with r6 | l6
           · rcases G n 1106 with r7 | l7
             · exact L (E l5 r7) w2106 p103 p2003 rfl
             · exact L (E l7 r6) w2080 p131 p1949 rfl
           · rcases G n 1108 with r7 | l7
             · exact L (E l6 r7) w2208 p5 p2203 rfl
             · exact L (E l7 r0) w2184 p31 p2153 rfl

private lemma c11 (n : ℕ) (l0 : 1109 ≤ n) (r0 : n < 1209) : 0 < a n := by
 rcases G n 1159 with r1 | l1
 · rcases G n 1134 with r2 | l2
   · rcases G n 1121 with r3 | l3
     · rcases G n 1115 with r4 | l4
       · rcases G n 1112 with r5 | l5
         · rcases G n 1110 with r6 | l6
           · exact L (E l0 r6) w2128 p89 p2039 rfl
           · rcases G n 1111 with r7 | l7
             · exact L (E l6 r7) w2190 p29 p2161 rfl
             · exact L (E l7 r5) w2214 p7 p2207 rfl
         · rcases G n 1113 with r6 | l6
           · exact L (E l5 r6) w2176 p47 p2129 rfl
           · rcases G n 1114 with r7 | l7
             · exact L (E l6 r7) w2214 p11 p2203 rfl
             · exact L (E l7 r4) w2220 p7 p2213 rfl
       · rcases G n 1118 with r5 | l5
         · rcases G n 1116 with r6 | l6
           · exact L (E l4 r6) w2156 p73 p2083 rfl
           · rcases G n 1117 with r7 | l7
             · exact L (E l6 r7) w2226 p5 p2221 rfl
             · exact L (E l7 r5) w2220 p13 p2207 rfl
         · rcases G n 1119 with r6 | l6
           · exact L (E l5 r6) w1984 p251 p1733 rfl
           · rcases G n 1120 with r7 | l7
             · exact L (E l6 r7) w2220 p17 p2203 rfl
             · exact L (E l7 r3) w2226 p13 p2213 rfl
     · rcases G n 1127 with r4 | l4
       · rcases G n 1124 with r5 | l5
         · rcases G n 1122 with r6 | l6
           · exact L (E l3 r6) w2000 p241 p1759 rfl
           · rcases G n 1123 with r7 | l7
             · exact L (E l6 r7) w2240 p3 p2237 rfl
             · exact L (E l7 r5) w2226 p19 p2207 rfl
         · rcases G n 1125 with r6 | l6
           · exact L (E l5 r6) w2200 p47 p2153 rfl
           · rcases G n 1126 with r7 | l7
             · exact L (E l6 r7) w2244 p5 p2239 rfl
             · exact L (E l7 r4) w2244 p7 p2237 rfl
       · rcases G n 1130 with r5 | l5
         · rcases G n 1128 with r6 | l6
           · exact L (E l4 r6) w2080 p173 p1907 rfl
           · rcases G n 1129 with r7 | l7
             · exact L (E l6 r7) w2208 p47 p2161 rfl
             · exact L (E l7 r5) w2250 p7 p2243 rfl
         · rcases G n 1132 with r6 | l6
           · rcases G n 1131 with r7 | l7
             · exact L (E l5 r7) w2240 p19 p2221 rfl
             · exact L (E l7 r6) w2256 p5 p2251 rfl
           · rcases G n 1133 with r7 | l7
             · exact L (E l6 r7) w2250 p13 p2237 rfl
             · exact L (E l7 r2) w2176 p89 p2087 rfl
   · rcases G n 1146 with r3 | l3
     · rcases G n 1140 with r4 | l4
       · rcases G n 1137 with r5 | l5
         · rcases G n 1135 with r6 | l6
           · exact L (E l2 r6) w2244 p23 p2221 rfl
           · rcases G n 1136 with r7 | l7
             · exact L (E l6 r7) w2256 p13 p2243 rfl
             · exact L (E l7 r5) w2200 p71 p2129 rfl
         · rcases G n 1138 with r6 | l6
           · exact L (E l5 r6) w2262 p11 p2251 rfl
           · rcases G n 1139 with r7 | l7
             · exact L (E l6 r7) w2256 p19 p2237 rfl
             · exact L (E l7 r4) w2240 p37 p2203 rfl
       · rcases G n 1143 with r5 | l5
         · rcases G n 1141 with r6 | l6
           · exact L (E l4 r6) w2250 p29 p2221 rfl
           · rcases G n 1142 with r7 | l7
             · exact L (E l6 r7) w2262 p19 p2243 rfl
             · exact L (E l7 r5) w2176 p107 p2069 rfl
         · rcases G n 1144 with r6 | l6
           · exact L (E l5 r6) w2268 p17 p2251 rfl
           · rcases G n 1145 with r7 | l7
             · exact L (E l6 r7) w2280 p7 p2273 rfl
             · exact L (E l7 r3) w2200 p89 p2111 rfl
     · rcases G n 1152 with r4 | l4
       · rcases G n 1149 with r5 | l5
         · rcases G n 1147 with r6 | l6
           · exact L (E l3 r6) w2280 p11 p2269 rfl
           · rcases G n 1148 with r7 | l7
             · exact L (E l6 r7) w2280 p13 p2267 rfl
             · exact L (E l7 r5) w2288 p7 p2281 rfl
         · rcases G n 1150 with r6 | l6
           · exact L (E l5 r6) w2268 p29 p2239 rfl
           · rcases G n 1151 with r7 | l7
             · exact L (E l6 r7) w2296 p3 p2293 rfl
             · exact L (E l7 r4) w2240 p61 p2179 rfl
       · rcases G n 1155 with r5 | l5
         · rcases G n 1153 with r6 | l6
           · exact L (E l4 r6) w2300 p3 p2297 rfl
           · rcases G n 1154 with r7 | l7
             · exact L (E l6 r7) w2208 p97 p2111 rfl
             · exact L (E l7 r5) w2300 p7 p2293 rfl
         · rcases G n 1157 with r6 | l6
           · rcases G n 1156 with r7 | l7
             · exact L (E l5 r7) w2280 p29 p2251 rfl
             · exact L (E l7 r6) w2304 p7 p2297 rfl
           · rcases G n 1158 with r7 | l7
             · exact L (E l6 r7) w2300 p13 p2287 rfl
             · exact L (E l7 r1) w2304 p11 p2293 rfl
 · rcases G n 1184 with r2 | l2
   · rcases G n 1171 with r3 | l3
     · rcases G n 1165 with r4 | l4
       · rcases G n 1162 with r5 | l5
         · rcases G n 1160 with r6 | l6
           · exact L (E l1 r6) w2280 p37 p2243 rfl
           · rcases G n 1161 with r7 | l7
             · exact L (E l6 r7) w2300 p19 p2281 rfl
             · exact L (E l7 r5) w2304 p17 p2287 rfl
         · rcases G n 1163 with r6 | l6
           · exact L (E l5 r6) w2310 p13 p2297 rfl
           · rcases G n 1164 with r7 | l7
             · exact L (E l6 r7) w2296 p29 p2267 rfl
             · exact L (E l7 r4) w2310 p17 p2293 rfl
       · rcases G n 1168 with r5 | l5
         · rcases G n 1166 with r6 | l6
           · exact L (E l4 r6) w2268 p61 p2207 rfl
           · rcases G n 1167 with r7 | l7
             · exact L (E l6 r7) w2320 p11 p2309 rfl
             · exact L (E l7 r5) w2322 p11 p2311 rfl
         · rcases G n 1169 with r6 | l6
           · exact L (E l5 r6) w2322 p13 p2309 rfl
           · rcases G n 1170 with r7 | l7
             · exact L (E l6 r7) w2240 p97 p2143 rfl
             · exact L (E l7 r3) w2310 p29 p2281 rfl
     · rcases G n 1177 with r4 | l4
       · rcases G n 1174 with r5 | l5
         · rcases G n 1172 with r6 | l6
           · exact L (E l3 r6) w2304 p37 p2267 rfl
           · rcases G n 1173 with r7 | l7
             · exact L (E l6 r7) w2320 p23 p2297 rfl
             · exact L (E l7 r5) w2262 p83 p2179 rfl
         · rcases G n 1175 with r6 | l6
           · exact L (E l5 r6) w2340 p7 p2333 rfl
           · rcases G n 1176 with r7 | l7
             · exact L (E l6 r7) w2296 p53 p2243 rfl
             · exact L (E l7 r4) w2322 p29 p2293 rfl
       · rcases G n 1180 with r5 | l5
         · rcases G n 1178 with r6 | l6
           · exact L (E l4 r6) w2310 p43 p2267 rfl
           · rcases G n 1179 with r7 | l7
             · exact L (E l6 r7) w2296 p59 p2237 rfl
             · exact L (E l7 r5) w2352 p5 p2347 rfl
         · rcases G n 1182 with r6 | l6
           · rcases G n 1181 with r7 | l7
             · exact L (E l5 r7) w2256 p103 p2153 rfl
             · exact L (E l7 r6) w2300 p61 p2239 rfl
           · rcases G n 1183 with r7 | l7
             · exact L (E l6 r7) w2360 p3 p2357 rfl
             · exact L (E l7 r2) w2352 p13 p2339 rfl
   · rcases G n 1196 with r3 | l3
     · rcases G n 1190 with r4 | l4
       · rcases G n 1187 with r5 | l5
         · rcases G n 1185 with r6 | l6
           · exact L (E l2 r6) w2320 p47 p2273 rfl
           · rcases G n 1186 with r7 | l7
             · exact L (E l6 r7) w2340 p29 p2311 rfl
             · exact L (E l7 r5) w2352 p19 p2333 rfl
         · rcases G n 1188 with r6 | l6
           · exact L (E l5 r6) w2360 p13 p2347 rfl
           · rcases G n 1189 with r7 | l7
             · exact L (E l6 r7) w2322 p53 p2269 rfl
             · exact L (E l7 r4) w2310 p67 p2243 rfl
       · rcases G n 1193 with r5 | l5
         · rcases G n 1191 with r6 | l6
           · exact L (E l4 r6) w2368 p11 p2357 rfl
           · rcases G n 1192 with r7 | l7
             · exact L (E l6 r7) w2376 p5 p2371 rfl
             · exact L (E l7 r5) w2380 p3 p2377 rfl
         · rcases G n 1194 with r6 | l6
           · exact L (E l5 r6) w2368 p17 p2351 rfl
           · rcases G n 1195 with r7 | l7
             · exact L (E l6 r7) w2340 p47 p2293 rfl
             · exact L (E l7 r3) w2250 p139 p2111 rfl
     · rcases G n 1202 with r4 | l4
       · rcases G n 1199 with r5 | l5
         · rcases G n 1197 with r6 | l6
           · exact L (E l3 r6) w2240 p151 p2089 rfl
           · rcases G n 1198 with r7 | l7
             · exact L (E l6 r7) w2352 p41 p2311 rfl
             · exact L (E l7 r5) w2392 p3 p2389 rfl
         · rcases G n 1200 with r6 | l6
           · exact L (E l5 r6) w2368 p29 p2339 rfl
           · rcases G n 1201 with r7 | l7
             · exact L (E l6 r7) w2394 p5 p2389 rfl
             · exact L (E l7 r4) w2322 p79 p2243 rfl
       · rcases G n 1205 with r5 | l5
         · rcases G n 1203 with r6 | l6
           · exact L (E l4 r6) w2392 p11 p2381 rfl
           · rcases G n 1204 with r7 | l7
             · exact L (E l6 r7) w2394 p11 p2383 rfl
             · exact L (E l7 r5) w2400 p7 p2393 rfl
         · rcases G n 1207 with r6 | l6
           · rcases G n 1206 with r7 | l7
             · exact L (E l5 r7) w2380 p29 p2351 rfl
             · exact L (E l7 r6) w2400 p11 p2389 rfl
           · rcases G n 1208 with r7 | l7
             · exact L (E l6 r7) w2376 p37 p2339 rfl
             · exact L (E l7 r0) w2288 p127 p2161 rfl

private lemma c12 (n : ℕ) (l0 : 1209 ≤ n) (r0 : n < 1309) : 0 < a n := by
 rcases G n 1259 with r1 | l1
 · rcases G n 1234 with r2 | l2
   · rcases G n 1221 with r3 | l3
     · rcases G n 1215 with r4 | l4
       · rcases G n 1212 with r5 | l5
         · rcases G n 1210 with r6 | l6
           · exact L (E l0 r6) w2400 p17 p2383 rfl
           · rcases G n 1211 with r7 | l7
             · exact L (E l6 r7) w2400 p19 p2381 rfl
             · exact L (E l7 r5) w2380 p41 p2339 rfl
         · rcases G n 1213 with r6 | l6
           · exact L (E l5 r6) w2420 p3 p2417 rfl
           · rcases G n 1214 with r7 | l7
             · exact L (E l6 r7) w2418 p7 p2411 rfl
             · exact L (E l7 r4) w2408 p19 p2389 rfl
       · rcases G n 1218 with r5 | l5
         · rcases G n 1216 with r6 | l6
           · exact L (E l4 r6) w2400 p29 p2371 rfl
           · rcases G n 1217 with r7 | l7
             · exact L (E l6 r7) w2412 p19 p2393 rfl
             · exact L (E l7 r5) w2392 p41 p2351 rfl
         · rcases G n 1219 with r6 | l6
           · exact L (E l5 r6) w2412 p23 p2389 rfl
           · rcases G n 1220 with r7 | l7
             · exact L (E l6 r7) w2430 p7 p2423 rfl
             · exact L (E l7 r3) w2408 p31 p2377 rfl
     · rcases G n 1227 with r4 | l4
       · rcases G n 1224 with r5 | l5
         · rcases G n 1222 with r6 | l6
           · exact L (E l3 r6) w2412 p29 p2383 rfl
           · rcases G n 1223 with r7 | l7
             · exact L (E l6 r7) w2440 p3 p2437 rfl
             · exact L (E l7 r5) w2408 p37 p2371 rfl
         · rcases G n 1225 with r6 | l6
           · exact L (E l5 r6) w2442 p5 p2437 rfl
           · rcases G n 1226 with r7 | l7
             · exact L (E l6 r7) w2436 p13 p2423 rfl
             · exact L (E l7 r4) w2420 p31 p2389 rfl
       · rcases G n 1230 with r5 | l5
         · rcases G n 1228 with r6 | l6
           · exact L (E l4 r6) w2412 p41 p2371 rfl
           · rcases G n 1229 with r7 | l7
             · exact L (E l6 r7) w2448 p7 p2441 rfl
             · exact L (E l7 r5) w2440 p17 p2423 rfl
         · rcases G n 1232 with r6 | l6
           · rcases G n 1231 with r7 | l7
             · exact L (E l5 r7) w2448 p11 p2437 rfl
             · exact L (E l7 r6) w2442 p19 p2423 rfl
           · rcases G n 1233 with r7 | l7
             · exact L (E l6 r7) w2440 p23 p2417 rfl
             · exact L (E l7 r2) w2418 p47 p2371 rfl
   · rcases G n 1246 with r3 | l3
     · rcases G n 1240 with r4 | l4
       · rcases G n 1237 with r5 | l5
         · rcases G n 1235 with r6 | l6
           · exact L (E l2 r6) w2430 p37 p2393 rfl
           · rcases G n 1236 with r7 | l7
             · exact L (E l6 r7) w2464 p5 p2459 rfl
             · exact L (E l7 r5) w2430 p41 p2389 rfl
         · rcases G n 1238 with r6 | l6
           · exact L (E l5 r6) w2460 p13 p2447 rfl
           · rcases G n 1239 with r7 | l7
             · exact L (E l6 r7) w2432 p43 p2389 rfl
             · exact L (E l7 r4) w2430 p47 p2383 rfl
       · rcases G n 1243 with r5 | l5
         · rcases G n 1241 with r6 | l6
           · exact L (E l4 r6) w2460 p19 p2441 rfl
           · rcases G n 1242 with r7 | l7
             · exact L (E l6 r7) w2464 p17 p2447 rfl
             · exact L (E l7 r5) w2480 p3 p2477 rfl
         · rcases G n 1244 with r6 | l6
           · exact L (E l5 r6) w2448 p37 p2411 rfl
           · rcases G n 1245 with r7 | l7
             · exact L (E l6 r7) w2480 p7 p2473 rfl
             · exact L (E l7 r3) w2478 p11 p2467 rfl
     · rcases G n 1252 with r4 | l4
       · rcases G n 1249 with r5 | l5
         · rcases G n 1247 with r6 | l6
           · exact L (E l3 r6) w2484 p7 p2477 rfl
           · rcases G n 1248 with r7 | l7
             · exact L (E l6 r7) w2480 p13 p2467 rfl
             · exact L (E l7 r5) w2484 p11 p2473 rfl
         · rcases G n 1250 with r6 | l6
           · exact L (E l5 r6) w2478 p19 p2459 rfl
           · rcases G n 1251 with r7 | l7
             · exact L (E l6 r7) w2440 p59 p2381 rfl
             · exact L (E l7 r4) w2484 p17 p2467 rfl
       · rcases G n 1255 with r5 | l5
         · rcases G n 1253 with r6 | l6
           · exact L (E l4 r6) w2460 p43 p2417 rfl
           · rcases G n 1254 with r7 | l7
             · exact L (E l6 r7) w2464 p41 p2423 rfl
             · exact L (E l7 r5) w2448 p59 p2389 rfl
         · rcases G n 1257 with r6 | l6
           · rcases G n 1256 with r7 | l7
             · exact L (E l5 r7) w2478 p31 p2447 rfl
             · exact L (E l7 r6) w2464 p47 p2417 rfl
           · rcases G n 1258 with r7 | l7
             · exact L (E l6 r7) w2508 p5 p2503 rfl
             · exact L (E l7 r1) w2496 p19 p2477 rfl
 · rcases G n 1284 with r2 | l2
   · rcases G n 1271 with r3 | l3
     · rcases G n 1265 with r4 | l4
       · rcases G n 1262 with r5 | l5
         · rcases G n 1260 with r6 | l6
           · exact L (E l1 r6) w2464 p53 p2411 rfl
           · rcases G n 1261 with r7 | l7
             · exact L (E l6 r7) w2496 p23 p2473 rfl
             · exact L (E l7 r5) w2484 p37 p2447 rfl
         · rcases G n 1263 with r6 | l6
           · exact L (E l5 r6) w2500 p23 p2477 rfl
           · rcases G n 1264 with r7 | l7
             · exact L (E l6 r7) w2496 p29 p2467 rfl
             · exact L (E l7 r4) w2484 p43 p2441 rfl
       · rcases G n 1268 with r5 | l5
         · rcases G n 1266 with r6 | l6
           · exact L (E l4 r6) w2440 p89 p2351 rfl
           · rcases G n 1267 with r7 | l7
             · exact L (E l6 r7) w2484 p47 p2437 rfl
             · exact L (E l7 r5) w2496 p37 p2459 rfl
         · rcases G n 1269 with r6 | l6
           · exact L (E l5 r6) w2464 p71 p2393 rfl
           · rcases G n 1270 with r7 | l7
             · exact L (E l6 r7) w2520 p17 p2503 rfl
             · exact L (E l7 r3) w2508 p31 p2477 rfl
     · rcases G n 1277 with r4 | l4
       · rcases G n 1274 with r5 | l5
         · rcases G n 1272 with r6 | l6
           · exact L (E l3 r6) w2500 p41 p2459 rfl
           · rcases G n 1273 with r7 | l7
             · exact L (E l6 r7) w2460 p83 p2377 rfl
             · exact L (E l7 r5) w2538 p7 p2531 rfl
         · rcases G n 1275 with r6 | l6
           · exact L (E l5 r6) w2464 p83 p2381 rfl
           · rcases G n 1276 with r7 | l7
             · exact L (E l6 r7) w2544 p5 p2539 rfl
             · exact L (E l7 r4) w2484 p67 p2417 rfl
       · rcases G n 1280 with r5 | l5
         · rcases G n 1278 with r6 | l6
           · exact L (E l4 r6) w2548 p5 p2543 rfl
           · rcases G n 1279 with r7 | l7
             · exact L (E l6 r7) w2552 p3 p2549 rfl
             · exact L (E l7 r5) w2550 p7 p2543 rfl
         · rcases G n 1282 with r6 | l6
           · rcases G n 1281 with r7 | l7
             · exact L (E l5 r7) w2500 p59 p2441 rfl
             · exact L (E l7 r6) w2556 p5 p2551 rfl
           · rcases G n 1283 with r7 | l7
             · exact L (E l6 r7) w2560 p3 p2557 rfl
             · exact L (E l7 r2) w2552 p13 p2539 rfl
   · rcases G n 1296 with r3 | l3
     · rcases G n 1290 with r4 | l4
       · rcases G n 1287 with r5 | l5
         · rcases G n 1285 with r6 | l6
           · exact L (E l2 r6) w2562 p5 p2557 rfl
           · rcases G n 1286 with r7 | l7
             · exact L (E l6 r7) w2556 p13 p2543 rfl
             · exact L (E l7 r5) w2560 p11 p2549 rfl
         · rcases G n 1288 with r6 | l6
           · exact L (E l5 r6) w2562 p11 p2551 rfl
           · rcases G n 1289 with r7 | l7
             · exact L (E l6 r7) w2562 p13 p2549 rfl
             · exact L (E l7 r4) w2560 p17 p2543 rfl
       · rcases G n 1293 with r5 | l5
         · rcases G n 1291 with r6 | l6
           · exact L (E l4 r6) w2550 p29 p2521 rfl
           · rcases G n 1292 with r7 | l7
             · exact L (E l6 r7) w2562 p19 p2543 rfl
             · exact L (E l7 r5) w2552 p31 p2521 rfl
         · rcases G n 1294 with r6 | l6
           · exact L (E l5 r6) w2562 p23 p2539 rfl
           · rcases G n 1295 with r7 | l7
             · exact L (E l6 r7) w2484 p103 p2381 rfl
             · exact L (E l7 r3) w2560 p29 p2531 rfl
     · rcases G n 1302 with r4 | l4
       · rcases G n 1299 with r5 | l5
         · rcases G n 1297 with r6 | l6
           · exact L (E l3 r6) w2574 p17 p2557 rfl
           · rcases G n 1298 with r7 | l7
             · exact L (E l6 r7) w2562 p31 p2531 rfl
             · exact L (E l7 r5) w2576 p19 p2557 rfl
         · rcases G n 1300 with r6 | l6
           · exact L (E l5 r6) w2574 p23 p2551 rfl
           · rcases G n 1301 with r7 | l7
             · exact L (E l6 r7) w2538 p61 p2477 rfl
             · exact L (E l7 r4) w2500 p101 p2399 rfl
       · rcases G n 1305 with r5 | l5
         · rcases G n 1303 with r6 | l6
           · exact L (E l4 r6) w2580 p23 p2557 rfl
           · rcases G n 1304 with r7 | l7
             · exact L (E l6 r7) w2592 p13 p2579 rfl
             · exact L (E l7 r5) w2600 p7 p2593 rfl
         · rcases G n 1307 with r6 | l6
           · rcases G n 1306 with r7 | l7
             · exact L (E l5 r7) w2580 p29 p2551 rfl
             · exact L (E l7 r6) w2580 p31 p2549 rfl
           · rcases G n 1308 with r7 | l7
             · exact L (E l6 r7) w2576 p37 p2539 rfl
             · exact L (E l7 r0) w2604 p11 p2593 rfl

private lemma c13 (n : ℕ) (l0 : 1309 ≤ n) (r0 : n < 1409) : 0 < a n := by
 rcases G n 1359 with r1 | l1
 · rcases G n 1334 with r2 | l2
   · rcases G n 1321 with r3 | l3
     · rcases G n 1315 with r4 | l4
       · rcases G n 1312 with r5 | l5
         · rcases G n 1310 with r6 | l6
           · exact L (E l0 r6) w2604 p13 p2591 rfl
           · rcases G n 1311 with r7 | l7
             · exact L (E l6 r7) w2548 p71 p2477 rfl
             · exact L (E l7 r5) w2580 p41 p2539 rfl
         · rcases G n 1313 with r6 | l6
           · exact L (E l5 r6) w2550 p73 p2477 rfl
           · rcases G n 1314 with r7 | l7
             · exact L (E l6 r7) w2432 p193 p2239 rfl
             · exact L (E l7 r4) w2624 p3 p2621 rfl
       · rcases G n 1318 with r5 | l5
         · rcases G n 1316 with r6 | l6
           · exact L (E l4 r6) w2610 p19 p2591 rfl
           · rcases G n 1317 with r7 | l7
             · exact L (E l6 r7) w2624 p7 p2617 rfl
             · exact L (E l7 r5) w2592 p41 p2551 rfl
         · rcases G n 1319 with r6 | l6
           · exact L (E l5 r6) w2628 p7 p2621 rfl
           · rcases G n 1320 with r7 | l7
             · exact L (E l6 r7) w2548 p89 p2459 rfl
             · exact L (E l7 r3) w2628 p11 p2617 rfl
     · rcases G n 1327 with r4 | l4
       · rcases G n 1324 with r5 | l5
         · rcases G n 1322 with r6 | l6
           · exact L (E l3 r6) w2610 p31 p2579 rfl
           · rcases G n 1323 with r7 | l7
             · exact L (E l6 r7) w2632 p11 p2621 rfl
             · exact L (E l7 r5) w2592 p53 p2539 rfl
         · rcases G n 1325 with r6 | l6
           · exact L (E l5 r6) w2640 p7 p2633 rfl
           · rcases G n 1326 with r7 | l7
             · exact L (E l6 r7) w2576 p73 p2503 rfl
             · exact L (E l7 r4) w2604 p47 p2557 rfl
       · rcases G n 1330 with r5 | l5
         · rcases G n 1328 with r6 | l6
           · exact L (E l4 r6) w2592 p61 p2531 rfl
           · rcases G n 1329 with r7 | l7
             · exact L (E l6 r7) w2632 p23 p2609 rfl
             · exact L (E l7 r5) w2652 p5 p2647 rfl
         · rcases G n 1332 with r6 | l6
           · rcases G n 1331 with r7 | l7
             · exact L (E l5 r7) w2646 p13 p2633 rfl
             · exact L (E l7 r6) w2600 p61 p2539 rfl
           · rcases G n 1333 with r7 | l7
             · exact L (E l6 r7) w2660 p3 p2657 rfl
             · exact L (E l7 r2) w2628 p37 p2591 rfl
   · rcases G n 1346 with r3 | l3
     · rcases G n 1340 with r4 | l4
       · rcases G n 1337 with r5 | l5
         · rcases G n 1335 with r6 | l6
           · exact L (E l2 r6) w2500 p167 p2333 rfl
           · rcases G n 1336 with r7 | l7
             · exact L (E l6 r7) w2664 p5 p2659 rfl
             · exact L (E l7 r5) w2664 p7 p2657 rfl
         · rcases G n 1338 with r6 | l6
           · exact L (E l5 r6) w2660 p13 p2647 rfl
           · rcases G n 1339 with r7 | l7
             · exact L (E l6 r7) w2646 p29 p2617 rfl
             · exact L (E l7 r4) w2610 p67 p2543 rfl
       · rcases G n 1343 with r5 | l5
         · rcases G n 1341 with r6 | l6
           · exact L (E l4 r6) w2600 p79 p2521 rfl
           · rcases G n 1342 with r7 | l7
             · exact L (E l6 r7) w2664 p17 p2647 rfl
             · exact L (E l7 r5) w2680 p3 p2677 rfl
         · rcases G n 1344 with r6 | l6
           · exact L (E l5 r6) w2632 p53 p2579 rfl
           · rcases G n 1345 with r7 | l7
             · exact L (E l6 r7) w2640 p47 p2593 rfl
             · exact L (E l7 r3) w2610 p79 p2531 rfl
     · rcases G n 1352 with r4 | l4
       · rcases G n 1349 with r5 | l5
         · rcases G n 1347 with r6 | l6
           · exact L (E l3 r6) w2624 p67 p2557 rfl
           · rcases G n 1348 with r7 | l7
             · exact L (E l6 r7) w2688 p5 p2683 rfl
             · exact L (E l7 r5) w2664 p31 p2633 rfl
         · rcases G n 1350 with r6 | l6
           · exact L (E l5 r6) w2680 p17 p2663 rfl
           · rcases G n 1351 with r7 | l7
             · exact L (E l6 r7) w2688 p11 p2677 rfl
             · exact L (E l7 r4) w2640 p61 p2579 rfl
       · rcases G n 1355 with r5 | l5
         · rcases G n 1353 with r6 | l6
           · exact L (E l4 r6) w2680 p23 p2657 rfl
           · rcases G n 1354 with r7 | l7
             · exact L (E l6 r7) w2688 p17 p2671 rfl
             · exact L (E l7 r5) w2700 p7 p2693 rfl
         · rcases G n 1357 with r6 | l6
           · rcases G n 1356 with r7 | l7
             · exact L (E l5 r7) w2704 p5 p2699 rfl
             · exact L (E l7 r6) w2700 p11 p2689 rfl
           · rcases G n 1358 with r7 | l7
             · exact L (E l6 r7) w2706 p7 p2699 rfl
             · exact L (E l7 r1) w2704 p11 p2693 rfl
 · rcases G n 1384 with r2 | l2
   · rcases G n 1371 with r3 | l3
     · rcases G n 1365 with r4 | l4
       · rcases G n 1362 with r5 | l5
         · rcases G n 1360 with r6 | l6
           · exact L (E l1 r6) w2700 p17 p2683 rfl
           · rcases G n 1361 with r7 | l7
             · exact L (E l6 r7) w2706 p13 p2693 rfl
             · exact L (E l7 r5) w2704 p17 p2687 rfl
         · rcases G n 1363 with r6 | l6
           · exact L (E l5 r6) w2706 p17 p2689 rfl
           · rcases G n 1364 with r7 | l7
             · exact L (E l6 r7) w2706 p19 p2687 rfl
             · exact L (E l7 r4) w2720 p7 p2713 rfl
       · rcases G n 1368 with r5 | l5
         · rcases G n 1366 with r6 | l6
           · exact L (E l4 r6) w2706 p23 p2683 rfl
           · rcases G n 1367 with r7 | l7
             · exact L (E l6 r7) w2604 p127 p2477 rfl
             · exact L (E l7 r5) w2720 p13 p2707 rfl
         · rcases G n 1369 with r6 | l6
           · exact L (E l5 r6) w2706 p29 p2677 rfl
           · rcases G n 1370 with r7 | l7
             · exact L (E l6 r7) w2700 p37 p2663 rfl
             · exact L (E l7 r3) w2680 p59 p2621 rfl
     · rcases G n 1377 with r4 | l4
       · rcases G n 1374 with r5 | l5
         · rcases G n 1372 with r6 | l6
           · exact L (E l3 r6) w2736 p5 p2731 rfl
           · rcases G n 1373 with r7 | l7
             · exact L (E l6 r7) w2736 p7 p2729 rfl
             · exact L (E l7 r5) w2728 p17 p2711 rfl
         · rcases G n 1375 with r6 | l6
           · exact L (E l5 r6) w2744 p3 p2741 rfl
           · rcases G n 1376 with r7 | l7
             · exact L (E l6 r7) w2730 p19 p2711 rfl
             · exact L (E l7 r4) w2720 p31 p2689 rfl
       · rcases G n 1380 with r5 | l5
         · rcases G n 1378 with r6 | l6
           · exact L (E l4 r6) w2736 p17 p2719 rfl
           · rcases G n 1379 with r7 | l7
             · exact L (E l6 r7) w2752 p3 p2749 rfl
             · exact L (E l7 r5) w2744 p13 p2731 rfl
         · rcases G n 1382 with r6 | l6
           · rcases G n 1381 with r7 | l7
             · exact L (E l5 r7) w2754 p5 p2749 rfl
             · exact L (E l7 r6) w2730 p31 p2699 rfl
           · rcases G n 1383 with r7 | l7
             · exact L (E l6 r7) w2752 p11 p2741 rfl
             · exact L (E l7 r2) w2736 p29 p2707 rfl
   · rcases G n 1396 with r3 | l3
     · rcases G n 1390 with r4 | l4
       · rcases G n 1387 with r5 | l5
         · rcases G n 1385 with r6 | l6
           · exact L (E l2 r6) w2760 p7 p2753 rfl
           · rcases G n 1386 with r7 | l7
             · exact L (E l6 r7) w2728 p41 p2687 rfl
             · exact L (E l7 r5) w2760 p11 p2749 rfl
         · rcases G n 1388 with r6 | l6
           · exact L (E l5 r6) w2736 p37 p2699 rfl
           · rcases G n 1389 with r7 | l7
             · exact L (E l6 r7) w2752 p23 p2729 rfl
             · exact L (E l7 r4) w2772 p5 p2767 rfl
       · rcases G n 1393 with r5 | l5
         · rcases G n 1391 with r6 | l6
           · exact L (E l4 r6) w2760 p19 p2741 rfl
           · rcases G n 1392 with r7 | l7
             · exact L (E l6 r7) w2744 p37 p2707 rfl
             · exact L (E l7 r5) w2736 p47 p2689 rfl
         · rcases G n 1394 with r6 | l6
           · exact L (E l5 r6) w2688 p97 p2591 rfl
           · rcases G n 1395 with r7 | l7
             · exact L (E l6 r7) w2704 p83 p2621 rfl
             · exact L (E l7 r3) w2760 p29 p2731 rfl
     · rcases G n 1402 with r4 | l4
       · rcases G n 1399 with r5 | l5
         · rcases G n 1397 with r6 | l6
           · exact L (E l3 r6) w2784 p7 p2777 rfl
           · rcases G n 1398 with r7 | l7
             · exact L (E l6 r7) w2752 p41 p2711 rfl
             · exact L (E l7 r5) w2772 p23 p2749 rfl
         · rcases G n 1400 with r6 | l6
           · exact L (E l5 r6) w2754 p43 p2711 rfl
           · rcases G n 1401 with r7 | l7
             · exact L (E l6 r7) w2728 p71 p2657 rfl
             · exact L (E l7 r4) w2784 p17 p2767 rfl
       · rcases G n 1405 with r5 | l5
         · rcases G n 1403 with r6 | l6
           · exact L (E l4 r6) w2800 p3 p2797 rfl
           · rcases G n 1404 with r7 | l7
             · exact L (E l6 r7) w2752 p53 p2699 rfl
             · exact L (E l7 r5) w2760 p47 p2713 rfl
         · rcases G n 1407 with r6 | l6
           · rcases G n 1406 with r7 | l7
             · exact L (E l5 r7) w2736 p73 p2663 rfl
             · exact L (E l7 r6) w2800 p11 p2789 rfl
           · rcases G n 1408 with r7 | l7
             · exact L (E l6 r7) w2808 p5 p2803 rfl
             · exact L (E l7 r0) w2808 p7 p2801 rfl

private lemma c14 (n : ℕ) (l0 : 1409 ≤ n) (r0 : n < 1509) : 0 < a n := by
 rcases G n 1459 with r1 | l1
 · rcases G n 1434 with r2 | l2
   · rcases G n 1421 with r3 | l3
     · rcases G n 1415 with r4 | l4
       · rcases G n 1412 with r5 | l5
         · rcases G n 1410 with r6 | l6
           · exact L (E l0 r6) w2744 p73 p2671 rfl
           · rcases G n 1411 with r7 | l7
             · exact L (E l6 r7) w2808 p11 p2797 rfl
             · exact L (E l7 r5) w2760 p61 p2699 rfl
         · rcases G n 1413 with r6 | l6
           · exact L (E l5 r6) w2800 p23 p2777 rfl
           · rcases G n 1414 with r7 | l7
             · exact L (E l6 r7) w2814 p11 p2803 rfl
             · exact L (E l7 r4) w2814 p13 p2801 rfl
       · rcases G n 1418 with r5 | l5
         · rcases G n 1416 with r6 | l6
           · exact L (E l4 r6) w2816 p13 p2803 rfl
           · rcases G n 1417 with r7 | l7
             · exact L (E l6 r7) w2814 p17 p2797 rfl
             · exact L (E l7 r5) w2772 p61 p2711 rfl
         · rcases G n 1419 with r6 | l6
           · exact L (E l5 r6) w2816 p19 p2797 rfl
           · rcases G n 1420 with r7 | l7
             · exact L (E l6 r7) w2820 p17 p2803 rfl
             · exact L (E l7 r3) w2820 p19 p2801 rfl
     · rcases G n 1427 with r4 | l4
       · rcases G n 1424 with r5 | l5
         · rcases G n 1422 with r6 | l6
           · exact L (E l3 r6) w2752 p89 p2663 rfl
           · rcases G n 1423 with r7 | l7
             · exact L (E l6 r7) w2840 p3 p2837 rfl
             · exact L (E l7 r5) w2832 p13 p2819 rfl
         · rcases G n 1425 with r6 | l6
           · exact L (E l5 r6) w2840 p7 p2833 rfl
           · rcases G n 1426 with r7 | l7
             · exact L (E l6 r7) w2820 p29 p2791 rfl
             · exact L (E l7 r4) w2844 p7 p2837 rfl
       · rcases G n 1430 with r5 | l5
         · rcases G n 1428 with r6 | l6
           · exact L (E l4 r6) w2660 p193 p2467 rfl
           · rcases G n 1429 with r7 | l7
             · exact L (E l6 r7) w2844 p11 p2833 rfl
             · exact L (E l7 r5) w2850 p7 p2843 rfl
         · rcases G n 1432 with r6 | l6
           · rcases G n 1431 with r7 | l7
             · exact L (E l5 r7) w2800 p59 p2741 rfl
             · exact L (E l7 r6) w2856 p5 p2851 rfl
           · rcases G n 1433 with r7 | l7
             · exact L (E l6 r7) w2860 p3 p2857 rfl
             · exact L (E l7 r2) w2728 p137 p2591 rfl
   · rcases G n 1446 with r3 | l3
     · rcases G n 1440 with r4 | l4
       · rcases G n 1437 with r5 | l5
         · rcases G n 1435 with r6 | l6
           · exact L (E l2 r6) w2862 p5 p2857 rfl
           · rcases G n 1436 with r7 | l7
             · exact L (E l6 r7) w2856 p13 p2843 rfl
             · exact L (E l7 r5) w2800 p71 p2729 rfl
         · rcases G n 1438 with r6 | l6
           · exact L (E l5 r6) w2862 p11 p2851 rfl
           · rcases G n 1439 with r7 | l7
             · exact L (E l6 r7) w2856 p19 p2837 rfl
             · exact L (E l7 r4) w2860 p17 p2843 rfl
       · rcases G n 1443 with r5 | l5
         · rcases G n 1441 with r6 | l6
           · exact L (E l4 r6) w2856 p23 p2833 rfl
           · rcases G n 1442 with r7 | l7
             · exact L (E l6 r7) w2862 p19 p2843 rfl
             · exact L (E l7 r5) w2860 p23 p2837 rfl
         · rcases G n 1444 with r6 | l6
           · exact L (E l5 r6) w2844 p41 p2803 rfl
           · rcases G n 1445 with r7 | l7
             · exact L (E l6 r7) w2844 p43 p2801 rfl
             · exact L (E l7 r3) w2800 p89 p2711 rfl
     · rcases G n 1452 with r4 | l4
       · rcases G n 1449 with r5 | l5
         · rcases G n 1447 with r6 | l6
           · exact L (E l3 r6) w2862 p29 p2833 rfl
           · rcases G n 1448 with r7 | l7
             · exact L (E l6 r7) w2886 p7 p2879 rfl
             · exact L (E l7 r5) w2744 p151 p2593 rfl
         · rcases G n 1450 with r6 | l6
           · exact L (E l5 r6) w2850 p47 p2803 rfl
           · rcases G n 1451 with r7 | l7
             · exact L (E l6 r7) w2880 p19 p2861 rfl
             · exact L (E l7 r4) w2860 p41 p2819 rfl
       · rcases G n 1455 with r5 | l5
         · rcases G n 1453 with r6 | l6
           · exact L (E l4 r6) w2900 p3 p2897 rfl
           · rcases G n 1454 with r7 | l7
             · exact L (E l6 r7) w2862 p43 p2819 rfl
             · exact L (E l7 r5) w2800 p107 p2693 rfl
         · rcases G n 1457 with r6 | l6
           · rcases G n 1456 with r7 | l7
             · exact L (E l5 r7) w2898 p11 p2887 rfl
             · exact L (E l7 r6) w2904 p7 p2897 rfl
           · rcases G n 1458 with r7 | l7
             · exact L (E l6 r7) w2900 p13 p2887 rfl
             · exact L (E l7 r1) w2912 p3 p2909 rfl
 · rcases G n 1484 with r2 | l2
   · rcases G n 1471 with r3 | l3
     · rcases G n 1465 with r4 | l4
       · rcases G n 1462 with r5 | l5
         · rcases G n 1460 with r6 | l6
           · exact L (E l1 r6) w2898 p19 p2879 rfl
           · rcases G n 1461 with r7 | l7
             · exact L (E l6 r7) w2860 p59 p2801 rfl
             · exact L (E l7 r5) w2904 p17 p2887 rfl
         · rcases G n 1463 with r6 | l6
           · exact L (E l5 r6) w2920 p3 p2917 rfl
           · rcases G n 1464 with r7 | l7
             · exact L (E l6 r7) w2816 p109 p2707 rfl
             · exact L (E l7 r4) w2880 p47 p2833 rfl
       · rcases G n 1468 with r5 | l5
         · rcases G n 1466 with r6 | l6
           · exact L (E l4 r6) w2916 p13 p2903 rfl
           · rcases G n 1467 with r7 | l7
             · exact L (E l6 r7) w2920 p11 p2909 rfl
             · exact L (E l7 r5) w2862 p71 p2791 rfl
         · rcases G n 1469 with r6 | l6
           · exact L (E l5 r6) w2916 p19 p2897 rfl
           · rcases G n 1470 with r7 | l7
             · exact L (E l6 r7) w2920 p17 p2903 rfl
             · exact L (E l7 r3) w2928 p11 p2917 rfl
     · rcases G n 1477 with r4 | l4
       · rcases G n 1474 with r5 | l5
         · rcases G n 1472 with r6 | l6
           · exact L (E l3 r6) w2880 p61 p2819 rfl
           · rcases G n 1473 with r7 | l7
             · exact L (E l6 r7) w2920 p23 p2897 rfl
             · exact L (E l7 r5) w2916 p29 p2887 rfl
         · rcases G n 1475 with r6 | l6
           · exact L (E l5 r6) w2928 p19 p2909 rfl
           · rcases G n 1476 with r7 | l7
             · exact L (E l6 r7) w2944 p5 p2939 rfl
             · exact L (E l7 r4) w2904 p47 p2857 rfl
       · rcases G n 1480 with r5 | l5
         · rcases G n 1478 with r6 | l6
           · exact L (E l4 r6) w2940 p13 p2927 rfl
           · rcases G n 1479 with r7 | l7
             · exact L (E l6 r7) w2816 p139 p2677 rfl
             · exact L (E l7 r5) w2904 p53 p2851 rfl
         · rcases G n 1482 with r6 | l6
           · rcases G n 1481 with r7 | l7
             · exact L (E l5 r7) w2928 p31 p2897 rfl
             · exact L (E l7 r6) w2944 p17 p2927 rfl
           · rcases G n 1483 with r7 | l7
             · exact L (E l6 r7) w2960 p3 p2957 rfl
             · exact L (E l7 r2) w2952 p13 p2939 rfl
   · rcases G n 1496 with r3 | l3
     · rcases G n 1490 with r4 | l4
       · rcases G n 1487 with r5 | l5
         · rcases G n 1485 with r6 | l6
           · exact L (E l2 r6) w2960 p7 p2953 rfl
           · rcases G n 1486 with r7 | l7
             · exact L (E l6 r7) w2928 p41 p2887 rfl
             · exact L (E l7 r5) w2964 p7 p2957 rfl
         · rcases G n 1488 with r6 | l6
           · exact L (E l5 r6) w2968 p5 p2963 rfl
           · rcases G n 1489 with r7 | l7
             · exact L (E l6 r7) w2964 p11 p2953 rfl
             · exact L (E l7 r4) w2970 p7 p2963 rfl
       · rcases G n 1493 with r5 | l5
         · rcases G n 1491 with r6 | l6
           · exact L (E l4 r6) w2968 p11 p2957 rfl
           · rcases G n 1492 with r7 | l7
             · exact L (E l6 r7) w2976 p5 p2971 rfl
             · exact L (E l7 r5) w2976 p7 p2969 rfl
         · rcases G n 1494 with r6 | l6
           · exact L (E l5 r6) w2944 p41 p2903 rfl
           · rcases G n 1495 with r7 | l7
             · exact L (E l6 r7) w2970 p17 p2953 rfl
             · exact L (E l7 r3) w2976 p13 p2963 rfl
     · rcases G n 1502 with r4 | l4
       · rcases G n 1499 with r5 | l5
         · rcases G n 1497 with r6 | l6
           · exact L (E l3 r6) w2944 p47 p2897 rfl
           · rcases G n 1498 with r7 | l7
             · exact L (E l6 r7) w2982 p11 p2971 rfl
             · exact L (E l7 r5) w2982 p13 p2969 rfl
         · rcases G n 1500 with r6 | l6
           · exact L (E l5 r6) w2968 p29 p2939 rfl
           · rcases G n 1501 with r7 | l7
             · exact L (E l6 r7) w2976 p23 p2953 rfl
             · exact L (E l7 r4) w2982 p19 p2963 rfl
       · rcases G n 1505 with r5 | l5
         · rcases G n 1503 with r6 | l6
           · exact L (E l4 r6) w2960 p43 p2917 rfl
           · rcases G n 1504 with r7 | l7
             · exact L (E l6 r7) w2988 p17 p2971 rfl
             · exact L (E l7 r5) w2988 p19 p2969 rfl
         · rcases G n 1507 with r6 | l6
           · rcases G n 1506 with r7 | l7
             · exact L (E l5 r7) w2968 p41 p2927 rfl
             · exact L (E l7 r6) w2982 p29 p2953 rfl
           · rcases G n 1508 with r7 | l7
             · exact L (E l6 r7) w2976 p37 p2939 rfl
             · exact L (E l7 r0) w3008 p7 p3001 rfl

private lemma c15 (n : ℕ) (l0 : 1509 ≤ n) (r0 : n < 1609) : 0 < a n := by
 rcases G n 1559 with r1 | l1
 · rcases G n 1534 with r2 | l2
   · rcases G n 1521 with r3 | l3
     · rcases G n 1515 with r4 | l4
       · rcases G n 1512 with r5 | l5
         · rcases G n 1510 with r6 | l6
           · exact L (E l0 r6) w2904 p113 p2791 rfl
           · rcases G n 1511 with r7 | l7
             · exact L (E l6 r7) w2988 p31 p2957 rfl
             · exact L (E l7 r5) w3016 p5 p3011 rfl
         · rcases G n 1513 with r6 | l6
           · exact L (E l5 r6) w2970 p53 p2917 rfl
           · rcases G n 1514 with r7 | l7
             · exact L (E l6 r7) w2982 p43 p2939 rfl
             · exact L (E l7 r4) w2968 p59 p2909 rfl
       · rcases G n 1518 with r5 | l5
         · rcases G n 1516 with r6 | l6
           · exact L (E l4 r6) w3024 p5 p3019 rfl
           · rcases G n 1517 with r7 | l7
             · exact L (E l6 r7) w3000 p31 p2969 rfl
             · exact L (E l7 r5) w3016 p17 p2999 rfl
         · rcases G n 1519 with r6 | l6
           · exact L (E l5 r6) w2976 p59 p2917 rfl
           · rcases G n 1520 with r7 | l7
             · exact L (E l6 r7) w3024 p13 p3011 rfl
             · exact L (E l7 r3) w2968 p71 p2897 rfl
     · rcases G n 1527 with r4 | l4
       · rcases G n 1524 with r5 | l5
         · rcases G n 1522 with r6 | l6
           · exact L (E l3 r6) w2904 p137 p2767 rfl
           · rcases G n 1523 with r7 | l7
             · exact L (E l6 r7) w3040 p3 p3037 rfl
             · exact L (E l7 r5) w3008 p37 p2971 rfl
         · rcases G n 1525 with r6 | l6
           · exact L (E l5 r6) w3042 p5 p3037 rfl
           · rcases G n 1526 with r7 | l7
             · exact L (E l6 r7) w3036 p13 p3023 rfl
             · exact L (E l7 r4) w2944 p107 p2837 rfl
       · rcases G n 1530 with r5 | l5
         · rcases G n 1528 with r6 | l6
           · exact L (E l4 r6) w3036 p17 p3019 rfl
           · rcases G n 1529 with r7 | l7
             · exact L (E l6 r7) w2982 p73 p2909 rfl
             · exact L (E l7 r5) w3040 p17 p3023 rfl
         · rcases G n 1532 with r6 | l6
           · rcases G n 1531 with r7 | l7
             · exact L (E l5 r7) w2988 p71 p2917 rfl
             · exact L (E l7 r6) w3042 p19 p3023 rfl
           · rcases G n 1533 with r7 | l7
             · exact L (E l6 r7) w3016 p47 p2969 rfl
             · exact L (E l7 r2) w3042 p23 p3019 rfl
   · rcases G n 1546 with r3 | l3
     · rcases G n 1540 with r4 | l4
       · rcases G n 1537 with r5 | l5
         · rcases G n 1535 with r6 | l6
           · exact L (E l2 r6) w2988 p79 p2909 rfl
           · rcases G n 1536 with r7 | l7
             · exact L (E l6 r7) w3040 p29 p3011 rfl
             · exact L (E l7 r5) w3066 p5 p3061 rfl
         · rcases G n 1538 with r6 | l6
           · exact L (E l5 r6) w3042 p31 p3011 rfl
           · rcases G n 1539 with r7 | l7
             · exact L (E l6 r7) w3016 p59 p2957 rfl
             · exact L (E l7 r4) w3072 p5 p3067 rfl
       · rcases G n 1543 with r5 | l5
         · rcases G n 1541 with r6 | l6
           · exact L (E l4 r6) w3060 p19 p3041 rfl
           · rcases G n 1542 with r7 | l7
             · exact L (E l6 r7) w3040 p41 p2999 rfl
             · exact L (E l7 r5) w3072 p11 p3061 rfl
         · rcases G n 1544 with r6 | l6
           · exact L (E l5 r6) w3042 p43 p2999 rfl
           · rcases G n 1545 with r7 | l7
             · exact L (E l6 r7) w2960 p127 p2833 rfl
             · exact L (E l7 r3) w3078 p11 p3067 rfl
     · rcases G n 1552 with r4 | l4
       · rcases G n 1549 with r5 | l5
         · rcases G n 1547 with r6 | l6
           · exact L (E l3 r6) w3024 p67 p2957 rfl
           · rcases G n 1548 with r7 | l7
             · exact L (E l6 r7) w3080 p13 p3067 rfl
             · exact L (E l7 r5) w3078 p17 p3061 rfl
         · rcases G n 1550 with r6 | l6
           · exact L (E l5 r6) w3060 p37 p3023 rfl
           · rcases G n 1551 with r7 | l7
             · exact L (E l6 r7) w3080 p19 p3061 rfl
             · exact L (E l7 r4) w3060 p41 p3019 rfl
       · rcases G n 1555 with r5 | l5
         · rcases G n 1553 with r6 | l6
           · exact L (E l4 r6) w3096 p7 p3089 rfl
           · rcases G n 1554 with r7 | l7
             · exact L (E l6 r7) w3016 p89 p2927 rfl
             · exact L (E l7 r5) w3078 p29 p3049 rfl
         · rcases G n 1557 with r6 | l6
           · rcases G n 1556 with r7 | l7
             · exact L (E l5 r7) w3096 p13 p3083 rfl
             · exact L (E l7 r6) w3100 p11 p3089 rfl
           · rcases G n 1558 with r7 | l7
             · exact L (E l6 r7) w3096 p17 p3079 rfl
             · exact L (E l7 r1) w3102 p13 p3089 rfl
 · rcases G n 1584 with r2 | l2
   · rcases G n 1571 with r3 | l3
     · rcases G n 1565 with r4 | l4
       · rcases G n 1562 with r5 | l5
         · rcases G n 1560 with r6 | l6
           · exact L (E l1 r6) w3100 p17 p3083 rfl
           · rcases G n 1561 with r7 | l7
             · exact L (E l6 r7) w3078 p41 p3037 rfl
             · exact L (E l7 r5) w3102 p19 p3083 rfl
         · rcases G n 1563 with r6 | l6
           · exact L (E l5 r6) w3080 p43 p3037 rfl
           · rcases G n 1564 with r7 | l7
             · exact L (E l6 r7) w3102 p23 p3079 rfl
             · exact L (E l7 r4) w3108 p19 p3089 rfl
       · rcases G n 1568 with r5 | l5
         · rcases G n 1566 with r6 | l6
           · exact L (E l4 r6) w3016 p113 p2903 rfl
           · rcases G n 1567 with r7 | l7
             · exact L (E l6 r7) w3120 p11 p3109 rfl
             · exact L (E l7 r5) w3072 p61 p3011 rfl
         · rcases G n 1569 with r6 | l6
           · exact L (E l5 r6) w2968 p167 p2801 rfl
           · rcases G n 1570 with r7 | l7
             · exact L (E l6 r7) w3108 p29 p3079 rfl
             · exact L (E l7 r3) w3000 p139 p2861 rfl
     · rcases G n 1577 with r4 | l4
       · rcases G n 1574 with r5 | l5
         · rcases G n 1572 with r6 | l6
           · exact L (E l3 r6) w3080 p61 p3019 rfl
           · rcases G n 1573 with r7 | l7
             · exact L (E l6 r7) w3132 p11 p3121 rfl
             · exact L (E l7 r5) w3132 p13 p3119 rfl
         · rcases G n 1575 with r6 | l6
           · exact L (E l5 r6) w2968 p179 p2789 rfl
           · rcases G n 1576 with r7 | l7
             · exact L (E l6 r7) w3108 p41 p3067 rfl
             · exact L (E l7 r4) w3120 p31 p3089 rfl
       · rcases G n 1580 with r5 | l5
         · rcases G n 1578 with r6 | l6
           · exact L (E l4 r6) w3136 p17 p3119 rfl
           · rcases G n 1579 with r7 | l7
             · exact L (E l6 r7) w3132 p23 p3109 rfl
             · exact L (E l7 r5) w3120 p37 p3083 rfl
         · rcases G n 1582 with r6 | l6
           · rcases G n 1581 with r7 | l7
             · exact L (E l5 r7) w3100 p59 p3041 rfl
             · exact L (E l7 r6) w3120 p41 p3079 rfl
           · rcases G n 1583 with r7 | l7
             · exact L (E l6 r7) w3150 p13 p3137 rfl
             · exact L (E l7 r2) w3008 p157 p2851 rfl
   · rcases G n 1596 with r3 | l3
     · rcases G n 1590 with r4 | l4
       · rcases G n 1587 with r5 | l5
         · rcases G n 1585 with r6 | l6
           · exact L (E l2 r6) w3108 p59 p3049 rfl
           · rcases G n 1586 with r7 | l7
             · exact L (E l6 r7) w3096 p73 p3023 rfl
             · exact L (E l7 r5) w3040 p131 p2909 rfl
         · rcases G n 1588 with r6 | l6
           · exact L (E l5 r6) w3168 p5 p3163 rfl
           · rcases G n 1589 with r7 | l7
             · exact L (E l6 r7) w3132 p43 p3089 rfl
             · exact L (E l7 r4) w3040 p137 p2903 rfl
       · rcases G n 1593 with r5 | l5
         · rcases G n 1591 with r6 | l6
           · exact L (E l4 r6) w3150 p29 p3121 rfl
           · rcases G n 1592 with r7 | l7
             · exact L (E l6 r7) w3150 p31 p3119 rfl
             · exact L (E l7 r5) w3160 p23 p3137 rfl
         · rcases G n 1594 with r6 | l6
           · exact L (E l5 r6) w3132 p53 p3079 rfl
           · rcases G n 1595 with r7 | l7
             · exact L (E l6 r7) w3078 p109 p2969 rfl
             · exact L (E l7 r3) w3136 p53 p3083 rfl
     · rcases G n 1602 with r4 | l4
       · rcases G n 1599 with r5 | l5
         · rcases G n 1597 with r6 | l6
           · exact L (E l3 r6) w3186 p5 p3181 rfl
           · rcases G n 1598 with r7 | l7
             · exact L (E l6 r7) w3180 p13 p3167 rfl
             · exact L (E l7 r5) w3016 p179 p2837 rfl
         · rcases G n 1600 with r6 | l6
           · exact L (E l5 r6) w3192 p5 p3187 rfl
           · rcases G n 1601 with r7 | l7
             · exact L (E l6 r7) w3168 p31 p3137 rfl
             · exact L (E l7 r4) w3160 p41 p3119 rfl
       · rcases G n 1605 with r5 | l5
         · rcases G n 1603 with r6 | l6
           · exact L (E l4 r6) w3192 p11 p3181 rfl
           · rcases G n 1604 with r7 | l7
             · exact L (E l6 r7) w3198 p7 p3191 rfl
             · exact L (E l7 r5) w3080 p127 p2953 rfl
         · rcases G n 1607 with r6 | l6
           · rcases G n 1606 with r7 | l7
             · exact L (E l5 r7) w3198 p11 p3187 rfl
             · exact L (E l7 r6) w3150 p61 p3089 rfl
           · rcases G n 1608 with r7 | l7
             · exact L (E l6 r7) w3200 p13 p3187 rfl
             · exact L (E l7 r0) w3198 p17 p3181 rfl

private lemma c16 (n : ℕ) (l0 : 1609 ≤ n) (r0 : n < 1709) : 0 < a n := by
 rcases G n 1659 with r1 | l1
 · rcases G n 1634 with r2 | l2
   · rcases G n 1621 with r3 | l3
     · rcases G n 1615 with r4 | l4
       · rcases G n 1612 with r5 | l5
         · rcases G n 1610 with r6 | l6
           · exact L (E l0 r6) w3204 p13 p3191 rfl
           · rcases G n 1611 with r7 | l7
             · exact L (E l6 r7) w3200 p19 p3181 rfl
             · exact L (E l7 r5) w3204 p17 p3187 rfl
         · rcases G n 1613 with r6 | l6
           · exact L (E l5 r6) w3220 p3 p3217 rfl
           · rcases G n 1614 with r7 | l7
             · exact L (E l6 r7) w2968 p257 p2711 rfl
             · exact L (E l7 r4) w3224 p3 p3221 rfl
       · rcases G n 1618 with r5 | l5
         · rcases G n 1616 with r6 | l6
           · exact L (E l4 r6) w3216 p13 p3203 rfl
           · rcases G n 1617 with r7 | l7
             · exact L (E l6 r7) w3224 p7 p3217 rfl
             · exact L (E l7 r5) w3150 p83 p3067 rfl
         · rcases G n 1619 with r6 | l6
           · exact L (E l5 r6) w3096 p139 p2957 rfl
           · rcases G n 1620 with r7 | l7
             · exact L (E l6 r7) w3220 p17 p3203 rfl
             · exact L (E l7 r3) w3234 p5 p3229 rfl
     · rcases G n 1627 with r4 | l4
       · rcases G n 1624 with r5 | l5
         · rcases G n 1622 with r6 | l6
           · exact L (E l3 r6) w3204 p37 p3167 rfl
           · rcases G n 1623 with r7 | l7
             · exact L (E l6 r7) w3080 p163 p2917 rfl
             · exact L (E l7 r5) w3216 p29 p3187 rfl
         · rcases G n 1625 with r6 | l6
           · exact L (E l5 r6) w3234 p13 p3221 rfl
           · rcases G n 1626 with r7 | l7
             · exact L (E l6 r7) w3220 p29 p3191 rfl
             · exact L (E l7 r4) w3240 p11 p3229 rfl
       · rcases G n 1630 with r5 | l5
         · rcases G n 1628 with r6 | l6
           · exact L (E l4 r6) w3186 p67 p3119 rfl
           · rcases G n 1629 with r7 | l7
             · exact L (E l6 r7) w3016 p239 p2777 rfl
             · exact L (E l7 r5) w3168 p89 p3079 rfl
         · rcases G n 1632 with r6 | l6
           · rcases G n 1631 with r7 | l7
             · exact L (E l5 r7) w3256 p3 p3253 rfl
             · exact L (E l7 r6) w3256 p5 p3251 rfl
           · rcases G n 1633 with r7 | l7
             · exact L (E l6 r7) w3240 p23 p3217 rfl
             · exact L (E l7 r2) w3234 p31 p3203 rfl
   · rcases G n 1646 with r3 | l3
     · rcases G n 1640 with r4 | l4
       · rcases G n 1637 with r5 | l5
         · rcases G n 1635 with r6 | l6
           · exact L (E l2 r6) w3248 p19 p3229 rfl
           · rcases G n 1636 with r7 | l7
             · exact L (E l6 r7) w3264 p5 p3259 rfl
             · exact L (E l7 r5) w3264 p7 p3257 rfl
         · rcases G n 1638 with r6 | l6
           · exact L (E l5 r6) w3220 p53 p3167 rfl
           · rcases G n 1639 with r7 | l7
             · exact L (E l6 r7) w3264 p11 p3253 rfl
             · exact L (E l7 r4) w3264 p13 p3251 rfl
       · rcases G n 1643 with r5 | l5
         · rcases G n 1641 with r6 | l6
           · exact L (E l4 r6) w3248 p31 p3217 rfl
           · rcases G n 1642 with r7 | l7
             · exact L (E l6 r7) w3276 p5 p3271 rfl
             · exact L (E l7 r5) w3186 p97 p3089 rfl
         · rcases G n 1644 with r6 | l6
           · exact L (E l5 r6) w3224 p61 p3163 rfl
           · rcases G n 1645 with r7 | l7
             · exact L (E l6 r7) w3234 p53 p3181 rfl
             · exact L (E l7 r3) w3186 p103 p3083 rfl
     · rcases G n 1652 with r4 | l4
       · rcases G n 1649 with r5 | l5
         · rcases G n 1647 with r6 | l6
           · exact L (E l3 r6) w3100 p191 p2909 rfl
           · rcases G n 1648 with r7 | l7
             · exact L (E l6 r7) w3276 p17 p3259 rfl
             · exact L (E l7 r5) w3276 p19 p3257 rfl
         · rcases G n 1650 with r6 | l6
           · exact L (E l5 r6) w3160 p137 p3023 rfl
           · rcases G n 1651 with r7 | l7
             · exact L (E l6 r7) w3276 p23 p3253 rfl
             · exact L (E l7 r4) w3234 p67 p3167 rfl
       · rcases G n 1655 with r5 | l5
         · rcases G n 1653 with r6 | l6
           · exact L (E l4 r6) w3280 p23 p3257 rfl
           · rcases G n 1654 with r7 | l7
             · exact L (E l6 r7) w3234 p71 p3163 rfl
             · exact L (E l7 r5) w3304 p3 p3301 rfl
         · rcases G n 1657 with r6 | l6
           · rcases G n 1656 with r7 | l7
             · exact L (E l5 r7) w3304 p5 p3299 rfl
             · exact L (E l7 r6) w3264 p47 p3217 rfl
           · rcases G n 1658 with r7 | l7
             · exact L (E l6 r7) w3240 p73 p3167 rfl
             · exact L (E l7 r1) w3248 p67 p3181 rfl
 · rcases G n 1684 with r2 | l2
   · rcases G n 1671 with r3 | l3
     · rcases G n 1665 with r4 | l4
       · rcases G n 1662 with r5 | l5
         · rcases G n 1660 with r6 | l6
           · exact L (E l1 r6) w3312 p5 p3307 rfl
           · rcases G n 1661 with r7 | l7
             · exact L (E l6 r7) w3180 p139 p3041 rfl
             · exact L (E l7 r5) w3220 p101 p3119 rfl
         · rcases G n 1663 with r6 | l6
           · exact L (E l5 r6) w3318 p5 p3313 rfl
           · rcases G n 1664 with r7 | l7
             · exact L (E l6 r7) w3312 p13 p3299 rfl
             · exact L (E l7 r4) w3320 p7 p3313 rfl
       · rcases G n 1668 with r5 | l5
         · rcases G n 1666 with r6 | l6
           · exact L (E l4 r6) w3318 p11 p3307 rfl
           · rcases G n 1667 with r7 | l7
             · exact L (E l6 r7) w3294 p37 p3257 rfl
             · exact L (E l7 r5) w3328 p5 p3323 rfl
         · rcases G n 1669 with r6 | l6
           · exact L (E l5 r6) w3332 p3 p3329 rfl
           · rcases G n 1670 with r7 | l7
             · exact L (E l6 r7) w3330 p7 p3323 rfl
             · exact L (E l7 r3) w3320 p19 p3301 rfl
     · rcases G n 1677 with r4 | l4
       · rcases G n 1674 with r5 | l5
         · rcases G n 1672 with r6 | l6
           · exact L (E l3 r6) w3330 p11 p3319 rfl
           · rcases G n 1673 with r7 | l7
             · exact L (E l6 r7) w3300 p43 p3257 rfl
             · exact L (E l7 r5) w3332 p13 p3319 rfl
         · rcases G n 1675 with r6 | l6
           · exact L (E l5 r6) w3330 p17 p3313 rfl
           · rcases G n 1676 with r7 | l7
             · exact L (E l6 r7) w3276 p73 p3203 rfl
             · exact L (E l7 r4) w3332 p19 p3313 rfl
       · rcases G n 1680 with r5 | l5
         · rcases G n 1678 with r6 | l6
           · exact L (E l4 r6) w3348 p5 p3343 rfl
           · rcases G n 1679 with r7 | l7
             · exact L (E l6 r7) w3198 p157 p3041 rfl
             · exact L (E l7 r5) w3344 p13 p3331 rfl
         · rcases G n 1682 with r6 | l6
           · rcases G n 1681 with r7 | l7
             · exact L (E l5 r7) w3330 p29 p3301 rfl
             · exact L (E l7 r6) w3354 p7 p3347 rfl
           · rcases G n 1683 with r7 | l7
             · exact L (E l6 r7) w3332 p31 p3301 rfl
             · exact L (E l7 r2) w3354 p11 p3343 rfl
   · rcases G n 1696 with r3 | l3
     · rcases G n 1690 with r4 | l4
       · rcases G n 1687 with r5 | l5
         · rcases G n 1685 with r6 | l6
           · exact L (E l2 r6) w3348 p19 p3329 rfl
           · rcases G n 1686 with r7 | l7
             · exact L (E l6 r7) w3280 p89 p3191 rfl
             · exact L (E l7 r5) w3366 p5 p3361 rfl
         · rcases G n 1688 with r6 | l6
           · exact L (E l5 r6) w3366 p7 p3359 rfl
           · rcases G n 1689 with r7 | l7
             · exact L (E l6 r7) w3344 p31 p3313 rfl
             · exact L (E l7 r4) w3360 p17 p3343 rfl
       · rcases G n 1693 with r5 | l5
         · rcases G n 1691 with r6 | l6
           · exact L (E l4 r6) w3318 p61 p3257 rfl
           · rcases G n 1692 with r7 | l7
             · exact L (E l6 r7) w3344 p37 p3307 rfl
             · exact L (E l7 r5) w3300 p83 p3217 rfl
         · rcases G n 1694 with r6 | l6
           · exact L (E l5 r6) w3366 p19 p3347 rfl
           · rcases G n 1695 with r7 | l7
             · exact L (E l6 r7) w3380 p7 p3373 rfl
             · exact L (E l7 r3) w3366 p23 p3343 rfl
     · rcases G n 1702 with r4 | l4
       · rcases G n 1699 with r5 | l5
         · rcases G n 1697 with r6 | l6
           · exact L (E l3 r6) w3360 p31 p3329 rfl
           · rcases G n 1698 with r7 | l7
             · exact L (E l6 r7) w3332 p61 p3271 rfl
             · exact L (E l7 r5) w3392 p3 p3389 rfl
         · rcases G n 1700 with r6 | l6
           · exact L (E l5 r6) w3384 p13 p3371 rfl
           · rcases G n 1701 with r7 | l7
             · exact L (E l6 r7) w3380 p19 p3361 rfl
             · exact L (E l7 r4) w3360 p41 p3319 rfl
       · rcases G n 1705 with r5 | l5
         · rcases G n 1703 with r6 | l6
           · exact L (E l4 r6) w3366 p37 p3329 rfl
           · rcases G n 1704 with r7 | l7
             · exact L (E l6 r7) w3388 p17 p3371 rfl
             · exact L (E l7 r5) w3384 p23 p3361 rfl
         · rcases G n 1707 with r6 | l6
           · rcases G n 1706 with r7 | l7
             · exact L (E l5 r7) w3366 p43 p3323 rfl
             · exact L (E l7 r6) w3400 p11 p3389 rfl
           · rcases G n 1708 with r7 | l7
             · exact L (E l6 r7) w3402 p11 p3391 rfl
             · exact L (E l7 r0) w3402 p13 p3389 rfl

private lemma c17 (n : ℕ) (l0 : 1709 ≤ n) (r0 : n < 1809) : 0 < a n := by
 rcases G n 1759 with r1 | l1
 · rcases G n 1734 with r2 | l2
   · rcases G n 1721 with r3 | l3
     · rcases G n 1715 with r4 | l4
       · rcases G n 1712 with r5 | l5
         · rcases G n 1710 with r6 | l6
           · exact L (E l0 r6) w3388 p29 p3359 rfl
           · rcases G n 1711 with r7 | l7
             · exact L (E l6 r7) w3416 p3 p3413 rfl
             · exact L (E l7 r5) w3384 p37 p3347 rfl
         · rcases G n 1713 with r6 | l6
           · exact L (E l5 r6) w3392 p31 p3361 rfl
           · rcases G n 1714 with r7 | l7
             · exact L (E l6 r7) w3408 p17 p3391 rfl
             · exact L (E l7 r4) w3420 p7 p3413 rfl
       · rcases G n 1718 with r5 | l5
         · rcases G n 1716 with r6 | l6
           · exact L (E l4 r6) w3400 p29 p3371 rfl
           · rcases G n 1717 with r7 | l7
             · exact L (E l6 r7) w3402 p29 p3373 rfl
             · exact L (E l7 r5) w3420 p13 p3407 rfl
         · rcases G n 1719 with r6 | l6
           · exact L (E l5 r6) w3332 p103 p3229 rfl
           · rcases G n 1720 with r7 | l7
             · exact L (E l6 r7) w3384 p53 p3331 rfl
             · exact L (E l7 r3) w3330 p109 p3221 rfl
     · rcases G n 1727 with r4 | l4
       · rcases G n 1724 with r5 | l5
         · rcases G n 1722 with r6 | l6
           · exact L (E l3 r6) w3400 p41 p3359 rfl
           · rcases G n 1723 with r7 | l7
             · exact L (E l6 r7) w3402 p41 p3361 rfl
             · exact L (E l7 r5) w3408 p37 p3371 rfl
         · rcases G n 1725 with r6 | l6
           · exact L (E l5 r6) w3440 p7 p3433 rfl
           · rcases G n 1726 with r7 | l7
             · exact L (E l6 r7) w3420 p29 p3391 rfl
             · exact L (E l7 r4) w3432 p19 p3413 rfl
       · rcases G n 1730 with r5 | l5
         · rcases G n 1728 with r6 | l6
           · exact L (E l4 r6) w3400 p53 p3347 rfl
           · rcases G n 1729 with r7 | l7
             · exact L (E l6 r7) w3444 p11 p3433 rfl
             · exact L (E l7 r5) w3354 p103 p3251 rfl
         · rcases G n 1732 with r6 | l6
           · rcases G n 1731 with r7 | l7
             · exact L (E l5 r7) w3416 p43 p3373 rfl
             · exact L (E l7 r6) w3402 p59 p3343 rfl
           · rcases G n 1733 with r7 | l7
             · exact L (E l6 r7) w3456 p7 p3449 rfl
             · exact L (E l7 r2) w3392 p73 p3319 rfl
   · rcases G n 1746 with r3 | l3
     · rcases G n 1740 with r4 | l4
       · rcases G n 1737 with r5 | l5
         · rcases G n 1735 with r6 | l6
           · exact L (E l2 r6) w3450 p17 p3433 rfl
           · rcases G n 1736 with r7 | l7
             · exact L (E l6 r7) w3408 p61 p3347 rfl
             · exact L (E l7 r5) w3400 p71 p3329 rfl
         · rcases G n 1738 with r6 | l6
           · exact L (E l5 r6) w3468 p5 p3463 rfl
           · rcases G n 1739 with r7 | l7
             · exact L (E l6 r7) w3472 p3 p3469 rfl
             · exact L (E l7 r4) w3472 p5 p3467 rfl
       · rcases G n 1743 with r5 | l5
         · rcases G n 1741 with r6 | l6
           · exact L (E l4 r6) w3468 p11 p3457 rfl
           · rcases G n 1742 with r7 | l7
             · exact L (E l6 r7) w3444 p37 p3407 rfl
             · exact L (E l7 r5) w3472 p11 p3461 rfl
         · rcases G n 1744 with r6 | l6
           · exact L (E l5 r6) w3402 p83 p3319 rfl
           · rcases G n 1745 with r7 | l7
             · exact L (E l6 r7) w3468 p19 p3449 rfl
             · exact L (E l7 r3) w3416 p73 p3343 rfl
     · rcases G n 1752 with r4 | l4
       · rcases G n 1749 with r5 | l5
         · rcases G n 1747 with r6 | l6
           · exact L (E l3 r6) w3480 p11 p3469 rfl
           · rcases G n 1748 with r7 | l7
             · exact L (E l6 r7) w3480 p13 p3467 rfl
             · exact L (E l7 r5) w3472 p23 p3449 rfl
         · rcases G n 1750 with r6 | l6
           · exact L (E l5 r6) w3480 p17 p3463 rfl
           · rcases G n 1751 with r7 | l7
             · exact L (E l6 r7) w3480 p19 p3461 rfl
             · exact L (E l7 r4) w3400 p101 p3299 rfl
       · rcases G n 1755 with r5 | l5
         · rcases G n 1753 with r6 | l6
           · exact L (E l4 r6) w3486 p17 p3469 rfl
           · rcases G n 1754 with r7 | l7
             · exact L (E l6 r7) w3498 p7 p3491 rfl
             · exact L (E l7 r5) w3440 p67 p3373 rfl
         · rcases G n 1757 with r6 | l6
           · rcases G n 1756 with r7 | l7
             · exact L (E l5 r7) w3504 p5 p3499 rfl
             · exact L (E l7 r6) w3480 p31 p3449 rfl
           · rcases G n 1758 with r7 | l7
             · exact L (E l6 r7) w3416 p97 p3319 rfl
             · exact L (E l7 r1) w3486 p29 p3457 rfl
 · rcases G n 1784 with r2 | l2
   · rcases G n 1771 with r3 | l3
     · rcases G n 1765 with r4 | l4
       · rcases G n 1762 with r5 | l5
         · rcases G n 1760 with r6 | l6
           · exact L (E l1 r6) w3504 p13 p3491 rfl
           · rcases G n 1761 with r7 | l7
             · exact L (E l6 r7) w3440 p79 p3361 rfl
             · exact L (E l7 r5) w3510 p11 p3499 rfl
         · rcases G n 1763 with r6 | l6
           · exact L (E l5 r6) w3520 p3 p3517 rfl
           · rcases G n 1764 with r7 | l7
             · exact L (E l6 r7) w3416 p109 p3307 rfl
             · exact L (E l7 r4) w3498 p29 p3469 rfl
       · rcases G n 1768 with r5 | l5
         · rcases G n 1766 with r6 | l6
           · exact L (E l4 r6) w3510 p19 p3491 rfl
           · rcases G n 1767 with r7 | l7
             · exact L (E l6 r7) w3500 p31 p3469 rfl
             · exact L (E l7 r5) w3432 p101 p3331 rfl
         · rcases G n 1769 with r6 | l6
           · exact L (E l5 r6) w3498 p37 p3461 rfl
           · rcases G n 1770 with r7 | l7
             · exact L (E l6 r7) w3500 p37 p3463 rfl
             · exact L (E l7 r3) w3536 p3 p3533 rfl
     · rcases G n 1777 with r4 | l4
       · rcases G n 1774 with r5 | l5
         · rcases G n 1772 with r6 | l6
           · exact L (E l3 r6) w3504 p37 p3467 rfl
           · rcases G n 1773 with r7 | l7
             · exact L (E l6 r7) w3536 p7 p3529 rfl
             · exact L (E l7 r5) w3528 p17 p3511 rfl
         · rcases G n 1775 with r6 | l6
           · exact L (E l5 r6) w3540 p7 p3533 rfl
           · rcases G n 1776 with r7 | l7
             · exact L (E l6 r7) w3520 p29 p3491 rfl
             · exact L (E l7 r4) w3540 p11 p3529 rfl
       · rcases G n 1780 with r5 | l5
         · rcases G n 1778 with r6 | l6
           · exact L (E l4 r6) w3540 p13 p3527 rfl
           · rcases G n 1779 with r7 | l7
             · exact L (E l6 r7) w3536 p19 p3517 rfl
             · exact L (E l7 r5) w3552 p5 p3547 rfl
         · rcases G n 1782 with r6 | l6
           · rcases G n 1781 with r7 | l7
             · exact L (E l5 r7) w3486 p73 p3413 rfl
             · exact L (E l7 r6) w3320 p241 p3079 rfl
           · rcases G n 1783 with r7 | l7
             · exact L (E l6 r7) w3560 p3 p3557 rfl
             · exact L (E l7 r2) w3552 p13 p3539 rfl
   · rcases G n 1796 with r3 | l3
     · rcases G n 1790 with r4 | l4
       · rcases G n 1787 with r5 | l5
         · rcases G n 1785 with r6 | l6
           · exact L (E l2 r6) w3500 p67 p3433 rfl
           · rcases G n 1786 with r7 | l7
             · exact L (E l6 r7) w3564 p5 p3559 rfl
             · exact L (E l7 r5) w3564 p7 p3557 rfl
         · rcases G n 1788 with r6 | l6
           · exact L (E l5 r6) w3560 p13 p3547 rfl
           · rcases G n 1789 with r7 | l7
             · exact L (E l6 r7) w3552 p23 p3529 rfl
             · exact L (E l7 r4) w3468 p109 p3359 rfl
       · rcases G n 1793 with r5 | l5
         · rcases G n 1791 with r6 | l6
           · exact L (E l4 r6) w3560 p19 p3541 rfl
           · rcases G n 1792 with r7 | l7
             · exact L (E l6 r7) w3570 p11 p3559 rfl
             · exact L (E l7 r5) w3570 p13 p3557 rfl
         · rcases G n 1794 with r6 | l6
           · exact L (E l5 r6) w3472 p113 p3359 rfl
           · rcases G n 1795 with r7 | l7
             · exact L (E l6 r7) w3584 p3 p3581 rfl
             · exact L (E l7 r3) w3528 p61 p3467 rfl
     · rcases G n 1802 with r4 | l4
       · rcases G n 1799 with r5 | l5
         · rcases G n 1797 with r6 | l6
           · exact L (E l3 r6) w3560 p31 p3529 rfl
           · rcases G n 1798 with r7 | l7
             · exact L (E l6 r7) w3588 p5 p3583 rfl
             · exact L (E l7 r5) w3588 p7 p3581 rfl
         · rcases G n 1800 with r6 | l6
           · exact L (E l5 r6) w3584 p13 p3571 rfl
           · rcases G n 1801 with r7 | l7
             · exact L (E l6 r7) w3570 p29 p3541 rfl
             · exact L (E l7 r4) w3570 p31 p3539 rfl
       · rcases G n 1805 with r5 | l5
         · rcases G n 1803 with r6 | l6
           · exact L (E l4 r6) w3560 p43 p3517 rfl
           · rcases G n 1804 with r7 | l7
             · exact L (E l6 r7) w3588 p17 p3571 rfl
             · exact L (E l7 r5) w3600 p7 p3593 rfl
         · rcases G n 1807 with r6 | l6
           · rcases G n 1806 with r7 | l7
             · exact L (E l5 r7) w3536 p73 p3463 rfl
             · exact L (E l7 r6) w3570 p41 p3529 rfl
           · rcases G n 1808 with r7 | l7
             · exact L (E l6 r7) w3570 p43 p3527 rfl
             · exact L (E l7 r0) w3536 p79 p3457 rfl

private lemma c18 (n : ℕ) (l0 : 1809 ≤ n) (r0 : n < 1909) : 0 < a n := by
 rcases G n 1859 with r1 | l1
 · rcases G n 1834 with r2 | l2
   · rcases G n 1821 with r3 | l3
     · rcases G n 1815 with r4 | l4
       · rcases G n 1812 with r5 | l5
         · rcases G n 1810 with r6 | l6
           · exact L (E l0 r6) w3612 p5 p3607 rfl
           · rcases G n 1811 with r7 | l7
             · exact L (E l6 r7) w3600 p19 p3581 rfl
             · exact L (E l7 r5) w3584 p37 p3547 rfl
         · rcases G n 1813 with r6 | l6
           · exact L (E l5 r6) w3618 p5 p3613 rfl
           · rcases G n 1814 with r7 | l7
             · exact L (E l6 r7) w3498 p127 p3371 rfl
             · exact L (E l7 r4) w3584 p43 p3541 rfl
       · rcases G n 1818 with r5 | l5
         · rcases G n 1816 with r6 | l6
           · exact L (E l4 r6) w3618 p11 p3607 rfl
           · rcases G n 1817 with r7 | l7
             · exact L (E l6 r7) w3612 p19 p3593 rfl
             · exact L (E l7 r5) w3520 p113 p3407 rfl
         · rcases G n 1819 with r6 | l6
           · exact L (E l5 r6) w3588 p47 p3541 rfl
           · rcases G n 1820 with r7 | l7
             · exact L (E l6 r7) w3630 p7 p3623 rfl
             · exact L (E l7 r3) w3536 p103 p3433 rfl
     · rcases G n 1827 with r4 | l4
       · rcases G n 1824 with r5 | l5
         · rcases G n 1822 with r6 | l6
           · exact L (E l3 r6) w3612 p29 p3583 rfl
           · rcases G n 1823 with r7 | l7
             · exact L (E l6 r7) w3640 p3 p3637 rfl
             · exact L (E l7 r5) w3608 p37 p3571 rfl
         · rcases G n 1825 with r6 | l6
           · exact L (E l5 r6) w3630 p17 p3613 rfl
           · rcases G n 1826 with r7 | l7
             · exact L (E l6 r7) w3588 p61 p3527 rfl
             · exact L (E l7 r4) w3584 p67 p3517 rfl
       · rcases G n 1830 with r5 | l5
         · rcases G n 1828 with r6 | l6
           · exact L (E l4 r6) w3648 p5 p3643 rfl
           · rcases G n 1829 with r7 | l7
             · exact L (E l6 r7) w3618 p37 p3581 rfl
             · exact L (E l7 r5) w3640 p17 p3623 rfl
         · rcases G n 1832 with r6 | l6
           · rcases G n 1831 with r7 | l7
             · exact L (E l5 r7) w3648 p11 p3637 rfl
             · exact L (E l7 r6) w3600 p61 p3539 rfl
           · rcases G n 1833 with r7 | l7
             · exact L (E l6 r7) w3640 p23 p3617 rfl
             · exact L (E l7 r2) w3654 p11 p3643 rfl
   · rcases G n 1846 with r3 | l3
     · rcases G n 1840 with r4 | l4
       · rcases G n 1837 with r5 | l5
         · rcases G n 1835 with r6 | l6
           · exact L (E l2 r6) w3630 p37 p3593 rfl
           · rcases G n 1836 with r7 | l7
             · exact L (E l6 r7) w3608 p61 p3547 rfl
             · exact L (E l7 r5) w3654 p17 p3637 rfl
         · rcases G n 1838 with r6 | l6
           · exact L (E l5 r6) w3666 p7 p3659 rfl
           · rcases G n 1839 with r7 | l7
             · exact L (E l6 r7) w3608 p67 p3541 rfl
             · exact L (E l7 r4) w3660 p17 p3643 rfl
       · rcases G n 1843 with r5 | l5
         · rcases G n 1841 with r6 | l6
           · exact L (E l4 r6) w3648 p31 p3617 rfl
           · rcases G n 1842 with r7 | l7
             · exact L (E l6 r7) w3500 p181 p3319 rfl
             · exact L (E l7 r5) w3680 p3 p3677 rfl
         · rcases G n 1844 with r6 | l6
           · exact L (E l5 r6) w3672 p13 p3659 rfl
           · rcases G n 1845 with r7 | l7
             · exact L (E l6 r7) w3680 p7 p3673 rfl
             · exact L (E l7 r3) w3666 p23 p3643 rfl
     · rcases G n 1852 with r4 | l4
       · rcases G n 1849 with r5 | l5
         · rcases G n 1847 with r6 | l6
           · exact L (E l3 r6) w3654 p37 p3617 rfl
           · rcases G n 1848 with r7 | l7
             · exact L (E l6 r7) w3520 p173 p3347 rfl
             · exact L (E l7 r5) w3666 p29 p3637 rfl
         · rcases G n 1850 with r6 | l6
           · exact L (E l5 r6) w3660 p37 p3623 rfl
           · rcases G n 1851 with r7 | l7
             · exact L (E l6 r7) w3640 p59 p3581 rfl
             · exact L (E l7 r4) w3696 p5 p3691 rfl
       · rcases G n 1855 with r5 | l5
         · rcases G n 1853 with r6 | l6
           · exact L (E l4 r6) w3700 p3 p3697 rfl
           · rcases G n 1854 with r7 | l7
             · exact L (E l6 r7) w3608 p97 p3511 rfl
             · exact L (E l7 r5) w3690 p17 p3673 rfl
         · rcases G n 1857 with r6 | l6
           · rcases G n 1856 with r7 | l7
             · exact L (E l5 r7) w3690 p19 p3671 rfl
             · exact L (E l7 r6) w3584 p127 p3457 rfl
           · rcases G n 1858 with r7 | l7
             · exact L (E l6 r7) w3672 p41 p3631 rfl
             · exact L (E l7 r1) w3712 p3 p3709 rfl
 · rcases G n 1884 with r2 | l2
   · rcases G n 1871 with r3 | l3
     · rcases G n 1865 with r4 | l4
       · rcases G n 1862 with r5 | l5
         · rcases G n 1860 with r6 | l6
           · exact L (E l1 r6) w3680 p37 p3643 rfl
           · rcases G n 1861 with r7 | l7
             · exact L (E l6 r7) w3696 p23 p3673 rfl
             · exact L (E l7 r5) w3690 p31 p3659 rfl
         · rcases G n 1863 with r6 | l6
           · exact L (E l5 r6) w3712 p11 p3701 rfl
           · rcases G n 1864 with r7 | l7
             · exact L (E l6 r7) w3666 p59 p3607 rfl
             · exact L (E l7 r4) w3660 p67 p3593 rfl
       · rcases G n 1868 with r5 | l5
         · rcases G n 1866 with r6 | l6
           · exact L (E l4 r6) w3724 p5 p3719 rfl
           · rcases G n 1867 with r7 | l7
             · exact L (E l6 r7) w3720 p11 p3709 rfl
             · exact L (E l7 r5) w3726 p7 p3719 rfl
         · rcases G n 1869 with r6 | l6
           · exact L (E l5 r6) w3584 p151 p3433 rfl
           · rcases G n 1870 with r7 | l7
             · exact L (E l6 r7) w3690 p47 p3643 rfl
             · exact L (E l7 r3) w3720 p19 p3701 rfl
     · rcases G n 1877 with r4 | l4
       · rcases G n 1874 with r5 | l5
         · rcases G n 1872 with r6 | l6
           · exact L (E l3 r6) w3700 p41 p3659 rfl
           · rcases G n 1873 with r7 | l7
             · exact L (E l6 r7) w3738 p5 p3733 rfl
             · exact L (E l7 r5) w3618 p127 p3491 rfl
         · rcases G n 1875 with r6 | l6
           · exact L (E l5 r6) w3740 p7 p3733 rfl
           · rcases G n 1876 with r7 | l7
             · exact L (E l6 r7) w3744 p5 p3739 rfl
             · exact L (E l7 r4) w3672 p79 p3593 rfl
       · rcases G n 1880 with r5 | l5
         · rcases G n 1878 with r6 | l6
           · exact L (E l4 r6) w3740 p13 p3727 rfl
           · rcases G n 1879 with r7 | l7
             · exact L (E l6 r7) w3744 p11 p3733 rfl
             · exact L (E l7 r5) w3738 p19 p3719 rfl
         · rcases G n 1882 with r6 | l6
           · rcases G n 1881 with r7 | l7
             · exact L (E l5 r7) w3608 p151 p3457 rfl
             · exact L (E l7 r6) w3750 p11 p3739 rfl
           · rcases G n 1883 with r7 | l7
             · exact L (E l6 r7) w3720 p43 p3677 rfl
             · exact L (E l7 r2) w3752 p13 p3739 rfl
   · rcases G n 1896 with r3 | l3
     · rcases G n 1890 with r4 | l4
       · rcases G n 1887 with r5 | l5
         · rcases G n 1885 with r6 | l6
           · exact L (E l2 r6) w3750 p17 p3733 rfl
           · rcases G n 1886 with r7 | l7
             · exact L (E l6 r7) w3696 p73 p3623 rfl
             · exact L (E l7 r5) w3752 p19 p3733 rfl
         · rcases G n 1888 with r6 | l6
           · exact L (E l5 r6) w3750 p23 p3727 rfl
           · rcases G n 1889 with r7 | l7
             · exact L (E l6 r7) w3738 p37 p3701 rfl
             · exact L (E l7 r4) w3724 p53 p3671 rfl
       · rcases G n 1893 with r5 | l5
         · rcases G n 1891 with r6 | l6
           · exact L (E l4 r6) w3738 p41 p3697 rfl
           · rcases G n 1892 with r7 | l7
             · exact L (E l6 r7) w3750 p31 p3719 rfl
             · exact L (E l7 r5) w3776 p7 p3769 rfl
         · rcases G n 1894 with r6 | l6
           · exact L (E l5 r6) w3762 p23 p3739 rfl
           · rcases G n 1895 with r7 | l7
             · exact L (E l6 r7) w3744 p43 p3701 rfl
             · exact L (E l7 r3) w3784 p5 p3779 rfl
     · rcases G n 1902 with r4 | l4
       · rcases G n 1899 with r5 | l5
         · rcases G n 1897 with r6 | l6
           · exact L (E l3 r6) w3780 p11 p3769 rfl
           · rcases G n 1898 with r7 | l7
             · exact L (E l6 r7) w3780 p13 p3767 rfl
             · exact L (E l7 r5) w3752 p43 p3709 rfl
         · rcases G n 1900 with r6 | l6
           · exact L (E l5 r6) w3744 p53 p3691 rfl
           · rcases G n 1901 with r7 | l7
             · exact L (E l6 r7) w3780 p19 p3761 rfl
             · exact L (E l7 r4) w3784 p17 p3767 rfl
       · rcases G n 1905 with r5 | l5
         · rcases G n 1903 with r6 | l6
           · exact L (E l4 r6) w3800 p3 p3797 rfl
           · rcases G n 1904 with r7 | l7
             · exact L (E l6 r7) w3792 p13 p3779 rfl
             · exact L (E l7 r5) w3800 p7 p3793 rfl
         · rcases G n 1907 with r6 | l6
           · rcases G n 1906 with r7 | l7
             · exact L (E l5 r7) w3750 p59 p3691 rfl
             · exact L (E l7 r6) w3744 p67 p3677 rfl
           · rcases G n 1908 with r7 | l7
             · exact L (E l6 r7) w3808 p5 p3803 rfl
             · exact L (E l7 r0) w3792 p23 p3769 rfl

private lemma c19 (n : ℕ) (l0 : 1909 ≤ n) (r0 : n < 2009) : 0 < a n := by
 rcases G n 1959 with r1 | l1
 · rcases G n 1934 with r2 | l2
   · rcases G n 1921 with r3 | l3
     · rcases G n 1915 with r4 | l4
       · rcases G n 1912 with r5 | l5
         · rcases G n 1910 with r6 | l6
           · exact L (E l0 r6) w3744 p73 p3671 rfl
           · rcases G n 1911 with r7 | l7
             · exact L (E l6 r7) w3808 p11 p3797 rfl
             · exact L (E l7 r5) w3780 p41 p3739 rfl
         · rcases G n 1913 with r6 | l6
           · exact L (E l5 r6) w3792 p31 p3761 rfl
           · rcases G n 1914 with r7 | l7
             · exact L (E l6 r7) w3724 p101 p3623 rfl
             · exact L (E l7 r4) w3780 p47 p3733 rfl
       · rcases G n 1918 with r5 | l5
         · rcases G n 1916 with r6 | l6
           · exact L (E l4 r6) w3816 p13 p3803 rfl
           · rcases G n 1917 with r7 | l7
             · exact L (E l6 r7) w3800 p31 p3769 rfl
             · exact L (E l7 r5) w3828 p5 p3823 rfl
         · rcases G n 1919 with r6 | l6
           · exact L (E l5 r6) w3828 p7 p3821 rfl
           · rcases G n 1920 with r7 | l7
             · exact L (E l6 r7) w3808 p29 p3779 rfl
             · exact L (E l7 r3) w3816 p23 p3793 rfl
     · rcases G n 1927 with r4 | l4
       · rcases G n 1924 with r5 | l5
         · rcases G n 1922 with r6 | l6
           · exact L (E l3 r6) w3822 p19 p3803 rfl
           · rcases G n 1923 with r7 | l7
             · exact L (E l6 r7) w3776 p67 p3709 rfl
             · exact L (E l7 r5) w3834 p11 p3823 rfl
         · rcases G n 1925 with r6 | l6
           · exact L (E l5 r6) w3840 p7 p3833 rfl
           · rcases G n 1926 with r7 | l7
             · exact L (E l6 r7) w3808 p41 p3767 rfl
             · exact L (E l7 r4) w3822 p29 p3793 rfl
       · rcases G n 1930 with r5 | l5
         · rcases G n 1928 with r6 | l6
           · exact L (E l4 r6) w3816 p37 p3779 rfl
           · rcases G n 1929 with r7 | l7
             · exact L (E l6 r7) w3808 p47 p3761 rfl
             · exact L (E l7 r5) w3840 p17 p3823 rfl
         · rcases G n 1932 with r6 | l6
           · rcases G n 1931 with r7 | l7
             · exact L (E l5 r7) w3840 p19 p3821 rfl
             · exact L (E l7 r6) w3800 p61 p3739 rfl
           · rcases G n 1933 with r7 | l7
             · exact L (E l6 r7) w3816 p47 p3769 rfl
             · exact L (E l7 r2) w3834 p31 p3803 rfl
   · rcases G n 1946 with r3 | l3
     · rcases G n 1940 with r4 | l4
       · rcases G n 1937 with r5 | l5
         · rcases G n 1935 with r6 | l6
           · exact L (E l2 r6) w3800 p67 p3733 rfl
           · rcases G n 1936 with r7 | l7
             · exact L (E l6 r7) w3780 p89 p3691 rfl
             · exact L (E l7 r5) w3834 p37 p3797 rfl
         · rcases G n 1938 with r6 | l6
           · exact L (E l5 r6) w3800 p73 p3727 rfl
           · rcases G n 1939 with r7 | l7
             · exact L (E l6 r7) w3864 p11 p3853 rfl
             · exact L (E l7 r4) w3870 p7 p3863 rfl
       · rcases G n 1943 with r5 | l5
         · rcases G n 1941 with r6 | l6
           · exact L (E l4 r6) w3776 p103 p3673 rfl
           · rcases G n 1942 with r7 | l7
             · exact L (E l6 r7) w3864 p17 p3847 rfl
             · exact L (E l7 r5) w3840 p43 p3797 rfl
         · rcases G n 1944 with r6 | l6
           · exact L (E l5 r6) w3712 p173 p3539 rfl
           · rcases G n 1945 with r7 | l7
             · exact L (E l6 r7) w3870 p17 p3853 rfl
             · exact L (E l7 r3) w3876 p13 p3863 rfl
     · rcases G n 1952 with r4 | l4
       · rcases G n 1949 with r5 | l5
         · rcases G n 1947 with r6 | l6
           · exact L (E l3 r6) w3872 p19 p3853 rfl
           · rcases G n 1948 with r7 | l7
             · exact L (E l6 r7) w3870 p23 p3847 rfl
             · exact L (E l7 r5) w3888 p7 p3881 rfl
         · rcases G n 1950 with r6 | l6
           · exact L (E l5 r6) w3808 p89 p3719 rfl
           · rcases G n 1951 with r7 | l7
             · exact L (E l6 r7) w3894 p5 p3889 rfl
             · exact L (E l7 r4) w3840 p61 p3779 rfl
       · rcases G n 1955 with r5 | l5
         · rcases G n 1953 with r6 | l6
           · exact L (E l4 r6) w3800 p103 p3697 rfl
           · rcases G n 1954 with r7 | l7
             · exact L (E l6 r7) w3876 p29 p3847 rfl
             · exact L (E l7 r5) w3894 p13 p3881 rfl
         · rcases G n 1957 with r6 | l6
           · rcases G n 1956 with r7 | l7
             · exact L (E l5 r7) w3800 p109 p3691 rfl
             · exact L (E l7 r6) w3900 p11 p3889 rfl
           · rcases G n 1958 with r7 | l7
             · exact L (E l6 r7) w3840 p73 p3767 rfl
             · exact L (E l7 r1) w3808 p107 p3701 rfl
 · rcases G n 1984 with r2 | l2
   · rcases G n 1971 with r3 | l3
     · rcases G n 1965 with r4 | l4
       · rcases G n 1962 with r5 | l5
         · rcases G n 1960 with r6 | l6
           · exact L (E l1 r6) w3870 p47 p3823 rfl
           · rcases G n 1961 with r7 | l7
             · exact L (E l6 r7) w3900 p19 p3881 rfl
             · exact L (E l7 r5) w3740 p181 p3559 rfl
         · rcases G n 1963 with r6 | l6
           · exact L (E l5 r6) w3920 p3 p3917 rfl
           · rcases G n 1964 with r7 | l7
             · exact L (E l6 r7) w3894 p31 p3863 rfl
             · exact L (E l7 r4) w3904 p23 p3881 rfl
       · rcases G n 1968 with r5 | l5
         · rcases G n 1966 with r6 | l6
           · exact L (E l4 r6) w3888 p41 p3847 rfl
           · rcases G n 1967 with r7 | l7
             · exact L (E l6 r7) w3864 p67 p3797 rfl
             · exact L (E l7 r5) w3920 p13 p3907 rfl
         · rcases G n 1969 with r6 | l6
           · exact L (E l5 r6) w3906 p29 p3877 rfl
           · rcases G n 1970 with r7 | l7
             · exact L (E l6 r7) w3900 p37 p3863 rfl
             · exact L (E l7 r3) w3808 p131 p3677 rfl
     · rcases G n 1977 with r4 | l4
       · rcases G n 1974 with r5 | l5
         · rcases G n 1972 with r6 | l6
           · exact L (E l3 r6) w3936 p5 p3931 rfl
           · rcases G n 1973 with r7 | l7
             · exact L (E l6 r7) w3936 p7 p3929 rfl
             · exact L (E l7 r5) w3904 p41 p3863 rfl
         · rcases G n 1975 with r6 | l6
           · exact L (E l5 r6) w3900 p47 p3853 rfl
           · rcases G n 1976 with r7 | l7
             · exact L (E l6 r7) w3936 p13 p3923 rfl
             · exact L (E l7 r4) w3920 p31 p3889 rfl
       · rcases G n 1980 with r5 | l5
         · rcases G n 1978 with r6 | l6
           · exact L (E l4 r6) w3948 p5 p3943 rfl
           · rcases G n 1979 with r7 | l7
             · exact L (E l6 r7) w3942 p13 p3929 rfl
             · exact L (E l7 r5) w3952 p5 p3947 rfl
         · rcases G n 1982 with r6 | l6
           · rcases G n 1981 with r7 | l7
             · exact L (E l5 r7) w3906 p53 p3853 rfl
             · exact L (E l7 r6) w3942 p19 p3923 rfl
           · rcases G n 1983 with r7 | l7
             · exact L (E l6 r7) w3920 p43 p3877 rfl
             · exact L (E l7 r2) w3948 p17 p3931 rfl
   · rcases G n 1996 with r3 | l3
     · rcases G n 1990 with r4 | l4
       · rcases G n 1987 with r5 | l5
         · rcases G n 1985 with r6 | l6
           · exact L (E l2 r6) w3948 p19 p3929 rfl
           · rcases G n 1986 with r7 | l7
             · exact L (E l6 r7) w3776 p193 p3583 rfl
             · exact L (E l7 r5) w3870 p101 p3769 rfl
         · rcases G n 1988 with r6 | l6
           · exact L (E l5 r6) w3960 p13 p3947 rfl
           · rcases G n 1989 with r7 | l7
             · exact L (E l6 r7) w3952 p23 p3929 rfl
             · exact L (E l7 r4) w3960 p17 p3943 rfl
       · rcases G n 1993 with r5 | l5
         · rcases G n 1991 with r6 | l6
           · exact L (E l4 r6) w3948 p31 p3917 rfl
           · rcases G n 1992 with r7 | l7
             · exact L (E l6 r7) w3952 p29 p3923 rfl
             · exact L (E l7 r5) w3936 p47 p3889 rfl
         · rcases G n 1994 with r6 | l6
           · exact L (E l5 r6) w3948 p37 p3911 rfl
           · rcases G n 1995 with r7 | l7
             · exact L (E l6 r7) w3920 p67 p3853 rfl
             · exact L (E l7 r3) w3978 p11 p3967 rfl
     · rcases G n 2002 with r4 | l4
       · rcases G n 1999 with r5 | l5
         · rcases G n 1997 with r6 | l6
           · exact L (E l3 r6) w3960 p31 p3929 rfl
           · rcases G n 1998 with r7 | l7
             · exact L (E l6 r7) w3952 p41 p3911 rfl
             · exact L (E l7 r5) w3942 p53 p3889 rfl
         · rcases G n 2000 with r6 | l6
           · exact L (E l5 r6) w3960 p37 p3923 rfl
           · rcases G n 2001 with r7 | l7
             · exact L (E l6 r7) w3848 p151 p3697 rfl
             · exact L (E l7 r4) w3984 p17 p3967 rfl
       · rcases G n 2005 with r5 | l5
         · rcases G n 2003 with r6 | l6
           · exact L (E l4 r6) w3996 p7 p3989 rfl
           · rcases G n 2004 with r7 | l7
             · exact L (E l6 r7) w3976 p29 p3947 rfl
             · exact L (E l7 r5) w4004 p3 p4001 rfl
         · rcases G n 2007 with r6 | l6
           · rcases G n 2006 with r7 | l7
             · exact L (E l5 r7) w3978 p31 p3947 rfl
             · exact L (E l7 r6) w4000 p11 p3989 rfl
           · rcases G n 2008 with r7 | l7
             · exact L (E l6 r7) w3990 p23 p3967 rfl
             · exact L (E l7 r0) w3948 p67 p3881 rfl

private lemma c20 (n : ℕ) (l0 : 2009 ≤ n) (r0 : n < 2109) : 0 < a n := by
 rcases G n 2059 with r1 | l1
 · rcases G n 2034 with r2 | l2
   · rcases G n 2021 with r3 | l3
     · rcases G n 2015 with r4 | l4
       · rcases G n 2012 with r5 | l5
         · rcases G n 2010 with r6 | l6
           · exact L (E l0 r6) w3920 p97 p3823 rfl
           · rcases G n 2011 with r7 | l7
             · exact L (E l6 r7) w3948 p71 p3877 rfl
             · exact L (E l7 r5) w3984 p37 p3947 rfl
         · rcases G n 2013 with r6 | l6
           · exact L (E l5 r6) w3976 p47 p3929 rfl
           · rcases G n 2014 with r7 | l7
             · exact L (E l6 r7) w3996 p29 p3967 rfl
             · exact L (E l7 r4) w4020 p7 p4013 rfl
       · rcases G n 2018 with r5 | l5
         · rcases G n 2016 with r6 | l6
           · exact L (E l4 r6) w3976 p53 p3923 rfl
           · rcases G n 2017 with r7 | l7
             · exact L (E l6 r7) w4026 p5 p4021 rfl
             · exact L (E l7 r5) w4026 p7 p4019 rfl
         · rcases G n 2019 with r6 | l6
           · exact L (E l5 r6) w3976 p59 p3917 rfl
           · rcases G n 2020 with r7 | l7
             · exact L (E l6 r7) w4032 p5 p4027 rfl
             · exact L (E l7 r3) w4026 p13 p4013 rfl
     · rcases G n 2027 with r4 | l4
       · rcases G n 2024 with r5 | l5
         · rcases G n 2022 with r6 | l6
           · exact L (E l3 r6) w4004 p37 p3967 rfl
           · rcases G n 2023 with r7 | l7
             · exact L (E l6 r7) w4032 p11 p4021 rfl
             · exact L (E l7 r5) w4032 p13 p4019 rfl
         · rcases G n 2025 with r6 | l6
           · exact L (E l5 r6) w3968 p79 p3889 rfl
           · rcases G n 2026 with r7 | l7
             · exact L (E l6 r7) w4026 p23 p4003 rfl
             · exact L (E l7 r4) w4032 p19 p4013 rfl
       · rcases G n 2030 with r5 | l5
         · rcases G n 2028 with r6 | l6
           · exact L (E l4 r6) w4000 p53 p3947 rfl
           · rcases G n 2029 with r7 | l7
             · exact L (E l6 r7) w3876 p179 p3697 rfl
             · exact L (E l7 r5) w3990 p67 p3923 rfl
         · rcases G n 2032 with r6 | l6
           · rcases G n 2031 with r7 | l7
             · exact L (E l5 r7) w3848 p211 p3637 rfl
             · exact L (E l7 r6) w4056 p5 p4051 rfl
           · rcases G n 2033 with r7 | l7
             · exact L (E l6 r7) w4060 p3 p4057 rfl
             · exact L (E l7 r2) w4004 p61 p3943 rfl
   · rcases G n 2046 with r3 | l3
     · rcases G n 2040 with r4 | l4
       · rcases G n 2037 with r5 | l5
         · rcases G n 2035 with r6 | l6
           · exact L (E l2 r6) w3978 p89 p3889 rfl
           · rcases G n 2036 with r7 | l7
             · exact L (E l6 r7) w3996 p73 p3923 rfl
             · exact L (E l7 r5) w4060 p11 p4049 rfl
         · rcases G n 2038 with r6 | l6
           · exact L (E l5 r6) w4050 p23 p4027 rfl
           · rcases G n 2039 with r7 | l7
             · exact L (E l6 r7) w4032 p43 p3989 rfl
             · exact L (E l7 r4) w4048 p29 p4019 rfl
       · rcases G n 2043 with r5 | l5
         · rcases G n 2041 with r6 | l6
           · exact L (E l4 r6) w4050 p29 p4021 rfl
           · rcases G n 2042 with r7 | l7
             · exact L (E l6 r7) w4050 p31 p4019 rfl
             · exact L (E l7 r5) w4000 p83 p3917 rfl
         · rcases G n 2044 with r6 | l6
           · exact L (E l5 r6) w4056 p29 p4027 rfl
           · rcases G n 2045 with r7 | l7
             · exact L (E l6 r7) w4080 p7 p4073 rfl
             · exact L (E l7 r3) w4048 p41 p4007 rfl
     · rcases G n 2052 with r4 | l4
       · rcases G n 2049 with r5 | l5
         · rcases G n 2047 with r6 | l6
           · exact L (E l3 r6) w4074 p17 p4057 rfl
           · rcases G n 2048 with r7 | l7
             · exact L (E l6 r7) w4056 p37 p4019 rfl
             · exact L (E l7 r5) w4048 p47 p4001 rfl
         · rcases G n 2050 with r6 | l6
           · exact L (E l5 r6) w4074 p23 p4051 rfl
           · rcases G n 2051 with r7 | l7
             · exact L (E l6 r7) w4096 p3 p4093 rfl
             · exact L (E l7 r4) w4096 p5 p4091 rfl
       · rcases G n 2055 with r5 | l5
         · rcases G n 2053 with r6 | l6
           · exact L (E l4 r6) w4080 p23 p4057 rfl
           · rcases G n 2054 with r7 | l7
             · exact L (E l6 r7) w4092 p13 p4079 rfl
             · exact L (E l7 r5) w4100 p7 p4093 rfl
         · rcases G n 2057 with r6 | l6
           · rcases G n 2056 with r7 | l7
             · exact L (E l5 r7) w4104 p5 p4099 rfl
             · exact L (E l7 r6) w4092 p19 p4073 rfl
           · rcases G n 2058 with r7 | l7
             · exact L (E l6 r7) w4096 p17 p4079 rfl
             · exact L (E l7 r1) w4104 p11 p4093 rfl
 · rcases G n 2084 with r2 | l2
   · rcases G n 2071 with r3 | l3
     · rcases G n 2065 with r4 | l4
       · rcases G n 2062 with r5 | l5
         · rcases G n 2060 with r6 | l6
           · exact L (E l1 r6) w4104 p13 p4091 rfl
           · rcases G n 2061 with r7 | l7
             · exact L (E l6 r7) w4096 p23 p4073 rfl
             · exact L (E l7 r5) w4116 p5 p4111 rfl
         · rcases G n 2063 with r6 | l6
           · exact L (E l5 r6) w4056 p67 p3989 rfl
           · rcases G n 2064 with r7 | l7
             · exact L (E l6 r7) w4088 p37 p4051 rfl
             · exact L (E l7 r4) w4074 p53 p4021 rfl
       · rcases G n 2068 with r5 | l5
         · rcases G n 2066 with r6 | l6
           · exact L (E l4 r6) w4026 p103 p3923 rfl
           · rcases G n 2067 with r7 | l7
             · exact L (E l6 r7) w4060 p71 p3989 rfl
             · exact L (E l7 r5) w4116 p17 p4099 rfl
         · rcases G n 2069 with r6 | l6
           · exact L (E l5 r6) w4104 p31 p4073 rfl
           · rcases G n 2070 with r7 | l7
             · exact L (E l6 r7) w4000 p137 p3863 rfl
             · exact L (E l7 r3) w4136 p3 p4133 rfl
     · rcases G n 2077 with r4 | l4
       · rcases G n 2074 with r5 | l5
         · rcases G n 2072 with r6 | l6
           · exact L (E l3 r6) w4134 p7 p4127 rfl
           · rcases G n 2073 with r7 | l7
             · exact L (E l6 r7) w4136 p7 p4129 rfl
             · exact L (E l7 r5) w4128 p17 p4111 rfl
         · rcases G n 2075 with r6 | l6
           · exact L (E l5 r6) w4140 p7 p4133 rfl
           · rcases G n 2076 with r7 | l7
             · exact L (E l6 r7) w4144 p5 p4139 rfl
             · exact L (E l7 r4) w4140 p11 p4129 rfl
       · rcases G n 2080 with r5 | l5
         · rcases G n 2078 with r6 | l6
           · exact L (E l4 r6) w4140 p13 p4127 rfl
           · rcases G n 2079 with r7 | l7
             · exact L (E l6 r7) w4144 p11 p4133 rfl
             · exact L (E l7 r5) w4134 p23 p4111 rfl
         · rcases G n 2082 with r6 | l6
           · rcases G n 2081 with r7 | l7
             · exact L (E l5 r7) w4116 p43 p4073 rfl
             · exact L (E l7 r6) w4144 p17 p4127 rfl
           · rcases G n 2083 with r7 | l7
             · exact L (E l6 r7) w4160 p3 p4157 rfl
             · exact L (E l7 r2) w4128 p37 p4091 rfl
   · rcases G n 2096 with r3 | l3
     · rcases G n 2090 with r4 | l4
       · rcases G n 2087 with r5 | l5
         · rcases G n 2085 with r6 | l6
           · exact L (E l2 r6) w4160 p7 p4153 rfl
           · rcases G n 2086 with r7 | l7
             · exact L (E l6 r7) w4140 p29 p4111 rfl
             · exact L (E l7 r5) w4092 p79 p4013 rfl
         · rcases G n 2088 with r6 | l6
           · exact L (E l5 r6) w4136 p37 p4099 rfl
           · rcases G n 2089 with r7 | l7
             · exact L (E l6 r7) w4134 p41 p4093 rfl
             · exact L (E l7 r4) w4158 p19 p4139 rfl
       · rcases G n 2093 with r5 | l5
         · rcases G n 2091 with r6 | l6
           · exact L (E l4 r6) w4136 p43 p4093 rfl
           · rcases G n 2092 with r7 | l7
             · exact L (E l6 r7) w4140 p41 p4099 rfl
             · exact L (E l7 r5) w4180 p3 p4177 rfl
         · rcases G n 2094 with r6 | l6
           · exact L (E l5 r6) w4096 p89 p4007 rfl
           · rcases G n 2095 with r7 | l7
             · exact L (E l6 r7) w4158 p29 p4129 rfl
             · exact L (E l7 r3) w4158 p31 p4127 rfl
     · rcases G n 2102 with r4 | l4
       · rcases G n 2099 with r5 | l5
         · rcases G n 2097 with r6 | l6
           · exact L (E l3 r6) w4160 p31 p4129 rfl
           · rcases G n 2098 with r7 | l7
             · exact L (E l6 r7) w4176 p17 p4159 rfl
             · exact L (E l7 r5) w4176 p19 p4157 rfl
         · rcases G n 2100 with r6 | l6
           · exact L (E l5 r6) w4144 p53 p4091 rfl
           · rcases G n 2101 with r7 | l7
             · exact L (E l6 r7) w4176 p23 p4153 rfl
             · exact L (E l7 r4) w4140 p61 p4079 rfl
       · rcases G n 2105 with r5 | l5
         · rcases G n 2103 with r6 | l6
           · exact L (E l4 r6) w4180 p23 p4157 rfl
           · rcases G n 2104 with r7 | l7
             · exact L (E l6 r7) w4158 p47 p4111 rfl
             · exact L (E l7 r5) w4140 p67 p4073 rfl
         · rcases G n 2107 with r6 | l6
           · rcases G n 2106 with r7 | l7
             · exact L (E l5 r7) w4060 p149 p3911 rfl
             · exact L (E l7 r6) w4032 p179 p3853 rfl
           · rcases G n 2108 with r7 | l7
             · exact L (E l6 r7) w4176 p37 p4139 rfl
             · exact L (E l7 r0) w4144 p71 p4073 rfl

private lemma c21 (n : ℕ) (l0 : 2109 ≤ n) (r0 : n < 2209) : 0 < a n := by
 rcases G n 2159 with r1 | l1
 · rcases G n 2134 with r2 | l2
   · rcases G n 2121 with r3 | l3
     · rcases G n 2115 with r4 | l4
       · rcases G n 2112 with r5 | l5
         · rcases G n 2110 with r6 | l6
           · exact L (E l0 r6) w4158 p59 p4099 rfl
           · rcases G n 2111 with r7 | l7
             · exact L (E l6 r7) w4176 p43 p4133 rfl
             · exact L (E l7 r5) w4180 p41 p4139 rfl
         · rcases G n 2113 with r6 | l6
           · exact L (E l5 r6) w4212 p11 p4201 rfl
           · rcases G n 2114 with r7 | l7
             · exact L (E l6 r7) w4158 p67 p4091 rfl
             · exact L (E l7 r4) w4180 p47 p4133 rfl
       · rcases G n 2118 with r5 | l5
         · rcases G n 2116 with r6 | l6
           · exact L (E l4 r6) w4224 p5 p4219 rfl
           · rcases G n 2117 with r7 | l7
             · exact L (E l6 r7) w4224 p7 p4217 rfl
             · exact L (E l7 r5) w4180 p53 p4127 rfl
         · rcases G n 2119 with r6 | l6
           · exact L (E l5 r6) w4128 p107 p4021 rfl
           · rcases G n 2120 with r7 | l7
             · exact L (E l6 r7) w4224 p13 p4211 rfl
             · exact L (E l7 r3) w4060 p179 p3881 rfl
     · rcases G n 2127 with r4 | l4
       · rcases G n 2124 with r5 | l5
         · rcases G n 2122 with r6 | l6
           · exact L (E l3 r6) w4230 p11 p4219 rfl
           · rcases G n 2123 with r7 | l7
             · exact L (E l6 r7) w4230 p13 p4217 rfl
             · exact L (E l7 r5) w4136 p109 p4027 rfl
         · rcases G n 2125 with r6 | l6
           · exact L (E l5 r6) w4224 p23 p4201 rfl
           · rcases G n 2126 with r7 | l7
             · exact L (E l6 r7) w4230 p19 p4211 rfl
             · exact L (E l7 r4) w4240 p11 p4229 rfl
       · rcases G n 2130 with r5 | l5
         · rcases G n 2128 with r6 | l6
           · exact L (E l4 r6) w4248 p5 p4243 rfl
           · rcases G n 2129 with r7 | l7
             · exact L (E l6 r7) w4248 p7 p4241 rfl
             · exact L (E l7 r5) w4100 p157 p3943 rfl
         · rcases G n 2132 with r6 | l6
           · rcases G n 2131 with r7 | l7
             · exact L (E l5 r7) w4256 p3 p4253 rfl
             · exact L (E l7 r6) w4200 p61 p4139 rfl
           · rcases G n 2133 with r7 | l7
             · exact L (E l6 r7) w4240 p23 p4217 rfl
             · exact L (E l7 r2) w4248 p17 p4231 rfl
   · rcases G n 2146 with r3 | l3
     · rcases G n 2140 with r4 | l4
       · rcases G n 2137 with r5 | l5
         · rcases G n 2135 with r6 | l6
           · exact L (E l2 r6) w4264 p3 p4261 rfl
           · rcases G n 2136 with r7 | l7
             · exact L (E l6 r7) w4264 p5 p4259 rfl
             · exact L (E l7 r5) w4266 p5 p4261 rfl
         · rcases G n 2138 with r6 | l6
           · exact L (E l5 r6) w4266 p7 p4259 rfl
           · rcases G n 2139 with r7 | l7
             · exact L (E l6 r7) w4264 p11 p4253 rfl
             · exact L (E l7 r4) w4260 p17 p4243 rfl
       · rcases G n 2143 with r5 | l5
         · rcases G n 2141 with r6 | l6
           · exact L (E l4 r6) w4266 p13 p4253 rfl
           · rcases G n 2142 with r7 | l7
             · exact L (E l6 r7) w4180 p101 p4079 rfl
             · exact L (E l7 r5) w4272 p11 p4261 rfl
         · rcases G n 2144 with r6 | l6
           · exact L (E l5 r6) w4272 p13 p4259 rfl
           · rcases G n 2145 with r7 | l7
             · exact L (E l6 r7) w4264 p23 p4241 rfl
             · exact L (E l7 r3) w4266 p23 p4243 rfl
     · rcases G n 2152 with r4 | l4
       · rcases G n 2149 with r5 | l5
         · rcases G n 2147 with r6 | l6
           · exact L (E l3 r6) w4272 p19 p4253 rfl
           · rcases G n 2148 with r7 | l7
             · exact L (E l6 r7) w4288 p5 p4283 rfl
             · exact L (E l7 r5) w4284 p11 p4273 rfl
         · rcases G n 2150 with r6 | l6
           · exact L (E l5 r6) w4290 p7 p4283 rfl
           · rcases G n 2151 with r7 | l7
             · exact L (E l6 r7) w4160 p139 p4021 rfl
             · exact L (E l7 r4) w4272 p29 p4243 rfl
       · rcases G n 2155 with r5 | l5
         · rcases G n 2153 with r6 | l6
           · exact L (E l4 r6) w4300 p3 p4297 rfl
           · rcases G n 2154 with r7 | l7
             · exact L (E l6 r7) w4288 p17 p4271 rfl
             · exact L (E l7 r5) w4290 p17 p4273 rfl
         · rcases G n 2157 with r6 | l6
           · rcases G n 2156 with r7 | l7
             · exact L (E l5 r7) w4290 p19 p4271 rfl
             · exact L (E l7 r6) w4300 p11 p4289 rfl
           · rcases G n 2158 with r7 | l7
             · exact L (E l6 r7) w4272 p41 p4231 rfl
             · exact L (E l7 r1) w4284 p31 p4253 rfl
 · rcases G n 2184 with r2 | l2
   · rcases G n 2171 with r3 | l3
     · rcases G n 2165 with r4 | l4
       · rcases G n 2162 with r5 | l5
         · rcases G n 2160 with r6 | l6
           · exact L (E l1 r6) w4300 p17 p4283 rfl
           · rcases G n 2161 with r7 | l7
             · exact L (E l6 r7) w4290 p29 p4261 rfl
             · exact L (E l7 r5) w4290 p31 p4259 rfl
         · rcases G n 2163 with r6 | l6
           · exact L (E l5 r6) w4240 p83 p4157 rfl
           · rcases G n 2164 with r7 | l7
             · exact L (E l6 r7) w4284 p41 p4243 rfl
             · exact L (E l7 r4) w4290 p37 p4253 rfl
       · rcases G n 2168 with r5 | l5
         · rcases G n 2166 with r6 | l6
           · exact L (E l4 r6) w4300 p29 p4271 rfl
           · rcases G n 2167 with r7 | l7
             · exact L (E l6 r7) w4230 p101 p4129 rfl
             · exact L (E l7 r5) w4272 p61 p4211 rfl
         · rcases G n 2169 with r6 | l6
           · exact L (E l5 r6) w4312 p23 p4289 rfl
           · rcases G n 2170 with r7 | l7
             · exact L (E l6 r7) w4332 p5 p4327 rfl
             · exact L (E l7 r3) w4176 p163 p4013 rfl
     · rcases G n 2177 with r4 | l4
       · rcases G n 2174 with r5 | l5
         · rcases G n 2172 with r6 | l6
           · exact L (E l3 r6) w4312 p29 p4283 rfl
           · rcases G n 2173 with r7 | l7
             · exact L (E l6 r7) w4340 p3 p4337 rfl
             · exact L (E l7 r5) w4134 p211 p3923 rfl
         · rcases G n 2175 with r6 | l6
           · exact L (E l5 r6) w4300 p47 p4253 rfl
           · rcases G n 2176 with r7 | l7
             · exact L (E l6 r7) w4290 p59 p4231 rfl
             · exact L (E l7 r4) w4320 p31 p4289 rfl
       · rcases G n 2180 with r5 | l5
         · rcases G n 2178 with r6 | l6
           · exact L (E l4 r6) w4340 p13 p4327 rfl
           · rcases G n 2179 with r7 | l7
             · exact L (E l6 r7) w4352 p3 p4349 rfl
             · exact L (E l7 r5) w4320 p37 p4283 rfl
         · rcases G n 2182 with r6 | l6
           · rcases G n 2181 with r7 | l7
             · exact L (E l5 r7) w4300 p59 p4241 rfl
             · exact L (E l7 r6) w4350 p11 p4339 rfl
           · rcases G n 2183 with r7 | l7
             · exact L (E l6 r7) w4356 p7 p4349 rfl
             · exact L (E l7 r2) w4352 p13 p4339 rfl
   · rcases G n 2196 with r3 | l3
     · rcases G n 2190 with r4 | l4
       · rcases G n 2187 with r5 | l5
         · rcases G n 2185 with r6 | l6
           · exact L (E l2 r6) w4320 p47 p4273 rfl
           · rcases G n 2186 with r7 | l7
             · exact L (E l6 r7) w4290 p79 p4211 rfl
             · exact L (E l7 r5) w4312 p59 p4253 rfl
         · rcases G n 2188 with r6 | l6
           · exact L (E l5 r6) w4368 p5 p4363 rfl
           · rcases G n 2189 with r7 | l7
             · exact L (E l6 r7) w4356 p19 p4337 rfl
             · exact L (E l7 r4) w4144 p233 p3911 rfl
       · rcases G n 2193 with r5 | l5
         · rcases G n 2191 with r6 | l6
           · exact L (E l4 r6) w4368 p11 p4357 rfl
           · rcases G n 2192 with r7 | l7
             · exact L (E l6 r7) w4320 p61 p4259 rfl
             · exact L (E l7 r5) w4340 p43 p4297 rfl
         · rcases G n 2194 with r6 | l6
           · exact L (E l5 r6) w4374 p11 p4363 rfl
           · rcases G n 2195 with r7 | l7
             · exact L (E l6 r7) w4380 p7 p4373 rfl
             · exact L (E l7 r3) w4300 p89 p4211 rfl
     · rcases G n 2202 with r4 | l4
       · rcases G n 2199 with r5 | l5
         · rcases G n 2197 with r6 | l6
           · exact L (E l3 r6) w4374 p17 p4357 rfl
           · rcases G n 2198 with r7 | l7
             · exact L (E l6 r7) w4332 p61 p4271 rfl
             · exact L (E l7 r5) w4312 p83 p4229 rfl
         · rcases G n 2200 with r6 | l6
           · exact L (E l5 r6) w4380 p17 p4363 rfl
           · rcases G n 2201 with r7 | l7
             · exact L (E l6 r7) w4368 p31 p4337 rfl
             · exact L (E l7 r4) w4264 p137 p4127 rfl
       · rcases G n 2205 with r5 | l5
         · rcases G n 2203 with r6 | l6
           · exact L (E l4 r6) w4400 p3 p4397 rfl
           · rcases G n 2204 with r7 | l7
             · exact L (E l6 r7) w4332 p73 p4259 rfl
             · exact L (E l7 r5) w4340 p67 p4273 rfl
         · rcases G n 2207 with r6 | l6
           · rcases G n 2206 with r7 | l7
             · exact L (E l5 r7) w4368 p41 p4327 rfl
             · exact L (E l7 r6) w4392 p19 p4373 rfl
           · rcases G n 2208 with r7 | l7
             · exact L (E l6 r7) w4312 p101 p4211 rfl
             · exact L (E l7 r0) w4356 p59 p4297 rfl

private lemma c22 (n : ℕ) (l0 : 2209 ≤ n) (r0 : n < 2309) : 0 < a n := by
 rcases G n 2259 with r1 | l1
 · rcases G n 2234 with r2 | l2
   · rcases G n 2221 with r3 | l3
     · rcases G n 2215 with r4 | l4
       · rcases G n 2212 with r5 | l5
         · rcases G n 2210 with r6 | l6
           · exact L (E l0 r6) w4350 p67 p4283 rfl
           · rcases G n 2211 with r7 | l7
             · exact L (E l6 r7) w4340 p79 p4261 rfl
             · exact L (E l7 r5) w4392 p29 p4363 rfl
         · rcases G n 2213 with r6 | l6
           · exact L (E l5 r6) w4416 p7 p4409 rfl
           · rcases G n 2214 with r7 | l7
             · exact L (E l6 r7) w4144 p281 p3863 rfl
             · exact L (E l7 r4) w4424 p3 p4421 rfl
       · rcases G n 2218 with r5 | l5
         · rcases G n 2216 with r6 | l6
           · exact L (E l4 r6) w4410 p19 p4391 rfl
           · rcases G n 2217 with r7 | l7
             · exact L (E l6 r7) w4420 p11 p4409 rfl
             · exact L (E l7 r5) w4428 p5 p4423 rfl
         · rcases G n 2219 with r6 | l6
           · exact L (E l5 r6) w4428 p7 p4421 rfl
           · rcases G n 2220 with r7 | l7
             · exact L (E l6 r7) w4400 p37 p4363 rfl
             · exact L (E l7 r3) w4368 p71 p4297 rfl
     · rcases G n 2227 with r4 | l4
       · rcases G n 2224 with r5 | l5
         · rcases G n 2222 with r6 | l6
           · exact L (E l3 r6) w4290 p151 p4139 rfl
           · rcases G n 2223 with r7 | l7
             · exact L (E l6 r7) w4420 p23 p4397 rfl
             · exact L (E l7 r5) w4392 p53 p4339 rfl
         · rcases G n 2225 with r6 | l6
           · exact L (E l5 r6) w4428 p19 p4409 rfl
           · rcases G n 2226 with r7 | l7
             · exact L (E l6 r7) w4420 p29 p4391 rfl
             · exact L (E l7 r4) w4446 p5 p4441 rfl
       · rcases G n 2230 with r5 | l5
         · rcases G n 2228 with r6 | l6
           · exact L (E l4 r6) w4422 p31 p4391 rfl
           · rcases G n 2229 with r7 | l7
             · exact L (E l6 r7) w4264 p191 p4073 rfl
             · exact L (E l7 r5) w4452 p5 p4447 rfl
         · rcases G n 2232 with r6 | l6
           · rcases G n 2231 with r7 | l7
             · exact L (E l5 r7) w4440 p19 p4421 rfl
             · exact L (E l7 r6) w4400 p61 p4339 rfl
           · rcases G n 2233 with r7 | l7
             · exact L (E l6 r7) w4452 p11 p4441 rfl
             · exact L (E l7 r2) w4428 p37 p4391 rfl
   · rcases G n 2246 with r3 | l3
     · rcases G n 2240 with r4 | l4
       · rcases G n 2237 with r5 | l5
         · rcases G n 2235 with r6 | l6
           · exact L (E l2 r6) w4420 p47 p4373 rfl
           · rcases G n 2236 with r7 | l7
             · exact L (E l6 r7) w4446 p23 p4423 rfl
             · exact L (E l7 r5) w4464 p7 p4457 rfl
         · rcases G n 2238 with r6 | l6
           · exact L (E l5 r6) w4400 p73 p4327 rfl
           · rcases G n 2239 with r7 | l7
             · exact L (E l6 r7) w4416 p59 p4357 rfl
             · exact L (E l7 r4) w4464 p13 p4451 rfl
       · rcases G n 2243 with r5 | l5
         · rcases G n 2241 with r6 | l6
           · exact L (E l4 r6) w4340 p139 p4201 rfl
           · rcases G n 2242 with r7 | l7
             · exact L (E l6 r7) w4464 p17 p4447 rfl
             · exact L (E l7 r5) w4452 p31 p4421 rfl
         · rcases G n 2244 with r6 | l6
           · exact L (E l5 r6) w4424 p61 p4363 rfl
           · rcases G n 2245 with r7 | l7
             · exact L (E l6 r7) w4464 p23 p4441 rfl
             · exact L (E l7 r3) w4380 p109 p4271 rfl
     · rcases G n 2252 with r4 | l4
       · rcases G n 2249 with r5 | l5
         · rcases G n 2247 with r6 | l6
           · exact L (E l3 r6) w4424 p67 p4357 rfl
           · rcases G n 2248 with r7 | l7
             · exact L (E l6 r7) w4488 p5 p4483 rfl
             · exact L (E l7 r5) w4488 p7 p4481 rfl
         · rcases G n 2250 with r6 | l6
           · exact L (E l5 r6) w4480 p17 p4463 rfl
           · rcases G n 2251 with r7 | l7
             · exact L (E l6 r7) w4428 p71 p4357 rfl
             · exact L (E l7 r4) w4482 p19 p4463 rfl
       · rcases G n 2255 with r5 | l5
         · rcases G n 2253 with r6 | l6
           · exact L (E l4 r6) w4480 p23 p4457 rfl
           · rcases G n 2254 with r7 | l7
             · exact L (E l6 r7) w4464 p41 p4423 rfl
             · exact L (E l7 r5) w4500 p7 p4493 rfl
         · rcases G n 2257 with r6 | l6
           · rcases G n 2256 with r7 | l7
             · exact L (E l5 r7) w4480 p29 p4451 rfl
             · exact L (E l7 r6) w4332 p179 p4153 rfl
           · rcases G n 2258 with r7 | l7
             · exact L (E l6 r7) w4482 p31 p4451 rfl
             · exact L (E l7 r1) w4264 p251 p4013 rfl
 · rcases G n 2284 with r2 | l2
   · rcases G n 2271 with r3 | l3
     · rcases G n 2265 with r4 | l4
       · rcases G n 2262 with r5 | l5
         · rcases G n 2260 with r6 | l6
           · exact L (E l1 r6) w4512 p5 p4507 rfl
           · rcases G n 2261 with r7 | l7
             · exact L (E l6 r7) w4500 p19 p4481 rfl
             · exact L (E l7 r5) w4424 p97 p4327 rfl
         · rcases G n 2263 with r6 | l6
           · exact L (E l5 r6) w4482 p41 p4441 rfl
           · rcases G n 2264 with r7 | l7
             · exact L (E l6 r7) w4488 p37 p4451 rfl
             · exact L (E l7 r4) w4400 p127 p4273 rfl
       · rcases G n 2268 with r5 | l5
         · rcases G n 2266 with r6 | l6
           · exact L (E l4 r6) w4524 p5 p4519 rfl
           · rcases G n 2267 with r7 | l7
             · exact L (E l6 r7) w4524 p7 p4517 rfl
             · exact L (E l7 r5) w4240 p293 p3947 rfl
         · rcases G n 2269 with r6 | l6
           · exact L (E l5 r6) w4524 p11 p4513 rfl
           · rcases G n 2270 with r7 | l7
             · exact L (E l6 r7) w4500 p37 p4463 rfl
             · exact L (E l7 r3) w4480 p59 p4421 rfl
     · rcases G n 2277 with r4 | l4
       · rcases G n 2274 with r5 | l5
         · rcases G n 2272 with r6 | l6
           · exact L (E l3 r6) w4524 p17 p4507 rfl
           · rcases G n 2273 with r7 | l7
             · exact L (E l6 r7) w4512 p31 p4481 rfl
             · exact L (E l7 r5) w4352 p193 p4159 rfl
         · rcases G n 2275 with r6 | l6
           · exact L (E l5 r6) w4410 p137 p4273 rfl
           · rcases G n 2276 with r7 | l7
             · exact L (E l6 r7) w4536 p13 p4523 rfl
             · exact L (E l7 r4) w4480 p71 p4409 rfl
       · rcases G n 2280 with r5 | l5
         · rcases G n 2278 with r6 | l6
           · exact L (E l4 r6) w4536 p17 p4519 rfl
           · rcases G n 2279 with r7 | l7
             · exact L (E l6 r7) w4536 p19 p4517 rfl
             · exact L (E l7 r5) w4420 p137 p4283 rfl
         · rcases G n 2282 with r6 | l6
           · rcases G n 2281 with r7 | l7
             · exact L (E l5 r7) w4554 p5 p4549 rfl
             · exact L (E l7 r6) w4554 p7 p4547 rfl
           · rcases G n 2283 with r7 | l7
             · exact L (E l6 r7) w4480 p83 p4397 rfl
             · exact L (E l7 r2) w4536 p29 p4507 rfl
   · rcases G n 2296 with r3 | l3
     · rcases G n 2290 with r4 | l4
       · rcases G n 2287 with r5 | l5
         · rcases G n 2285 with r6 | l6
           · exact L (E l2 r6) w4524 p43 p4481 rfl
           · rcases G n 2286 with r7 | l7
             · exact L (E l6 r7) w4508 p61 p4447 rfl
             · exact L (E l7 r5) w4560 p11 p4549 rfl
         · rcases G n 2288 with r6 | l6
           · exact L (E l5 r6) w4560 p13 p4547 rfl
           · rcases G n 2289 with r7 | l7
             · exact L (E l6 r7) w4544 p31 p4513 rfl
             · exact L (E l7 r4) w4410 p167 p4243 rfl
       · rcases G n 2293 with r5 | l5
         · rcases G n 2291 with r6 | l6
           · exact L (E l4 r6) w4536 p43 p4493 rfl
           · rcases G n 2292 with r7 | l7
             · exact L (E l6 r7) w4544 p37 p4507 rfl
             · exact L (E l7 r5) w4512 p71 p4441 rfl
         · rcases G n 2294 with r6 | l6
           · exact L (E l5 r6) w4554 p31 p4523 rfl
           · rcases G n 2295 with r7 | l7
             · exact L (E l6 r7) w4480 p107 p4373 rfl
             · exact L (E l7 r3) w4536 p53 p4483 rfl
     · rcases G n 2302 with r4 | l4
       · rcases G n 2299 with r5 | l5
         · rcases G n 2297 with r6 | l6
           · exact L (E l3 r6) w4554 p37 p4517 rfl
           · rcases G n 2298 with r7 | l7
             · exact L (E l6 r7) w4352 p241 p4111 rfl
             · exact L (E l7 r5) w4554 p41 p4513 rfl
         · rcases G n 2300 with r6 | l6
           · exact L (E l5 r6) w4590 p7 p4583 rfl
           · rcases G n 2301 with r7 | l7
             · exact L (E l6 r7) w4420 p179 p4241 rfl
             · exact L (E l7 r4) w4560 p41 p4519 rfl
       · rcases G n 2305 with r5 | l5
         · rcases G n 2303 with r6 | l6
           · exact L (E l4 r6) w4600 p3 p4597 rfl
           · rcases G n 2304 with r7 | l7
             · exact L (E l6 r7) w4576 p29 p4547 rfl
             · exact L (E l7 r5) w4602 p5 p4597 rfl
         · rcases G n 2307 with r6 | l6
           · rcases G n 2306 with r7 | l7
             · exact L (E l5 r7) w4536 p73 p4463 rfl
             · exact L (E l7 r6) w4480 p131 p4349 rfl
           · rcases G n 2308 with r7 | l7
             · exact L (E l6 r7) w4608 p5 p4603 rfl
             · exact L (E l7 r0) w4554 p61 p4493 rfl

private lemma c23 (n : ℕ) (l0 : 2309 ≤ n) (r0 : n < 2409) : 0 < a n := by
 rcases G n 2359 with r1 | l1
 · rcases G n 2334 with r2 | l2
   · rcases G n 2321 with r3 | l3
     · rcases G n 2315 with r4 | l4
       · rcases G n 2312 with r5 | l5
         · rcases G n 2310 with r6 | l6
           · exact L (E l0 r6) w4600 p17 p4583 rfl
           · rcases G n 2311 with r7 | l7
             · exact L (E l6 r7) w4608 p11 p4597 rfl
             · exact L (E l7 r5) w4602 p19 p4583 rfl
         · rcases G n 2313 with r6 | l6
           · exact L (E l5 r6) w4592 p31 p4561 rfl
           · rcases G n 2314 with r7 | l7
             · exact L (E l6 r7) w4608 p17 p4591 rfl
             · exact L (E l7 r4) w4624 p3 p4621 rfl
       · rcases G n 2318 with r5 | l5
         · rcases G n 2316 with r6 | l6
           · exact L (E l4 r6) w4576 p53 p4523 rfl
           · rcases G n 2317 with r7 | l7
             · exact L (E l6 r7) w4590 p41 p4549 rfl
             · exact L (E l7 r5) w4590 p43 p4547 rfl
         · rcases G n 2319 with r6 | l6
           · exact L (E l5 r6) w4592 p43 p4549 rfl
           · rcases G n 2320 with r7 | l7
             · exact L (E l6 r7) w4620 p17 p4603 rfl
             · exact L (E l7 r3) w4560 p79 p4481 rfl
     · rcases G n 2327 with r4 | l4
       · rcases G n 2324 with r5 | l5
         · rcases G n 2322 with r6 | l6
           · exact L (E l3 r6) w4544 p97 p4447 rfl
           · rcases G n 2323 with r7 | l7
             · exact L (E l6 r7) w4640 p3 p4637 rfl
             · exact L (E l7 r5) w4464 p181 p4283 rfl
         · rcases G n 2325 with r6 | l6
           · exact L (E l5 r6) w4544 p103 p4441 rfl
           · rcases G n 2326 with r7 | l7
             · exact L (E l6 r7) w4644 p5 p4639 rfl
             · exact L (E l7 r4) w4644 p7 p4637 rfl
       · rcases G n 2330 with r5 | l5
         · rcases G n 2328 with r6 | l6
           · exact L (E l4 r6) w4648 p5 p4643 rfl
           · rcases G n 2329 with r7 | l7
             · exact L (E l6 r7) w4608 p47 p4561 rfl
             · exact L (E l7 r5) w4650 p7 p4643 rfl
         · rcases G n 2332 with r6 | l6
           · rcases G n 2331 with r7 | l7
             · exact L (E l5 r7) w4648 p11 p4637 rfl
             · exact L (E l7 r6) w4656 p5 p4651 rfl
           · rcases G n 2333 with r7 | l7
             · exact L (E l6 r7) w4656 p7 p4649 rfl
             · exact L (E l7 r2) w4624 p41 p4583 rfl
   · rcases G n 2346 with r3 | l3
     · rcases G n 2340 with r4 | l4
       · rcases G n 2337 with r5 | l5
         · rcases G n 2335 with r6 | l6
           · exact L (E l2 r6) w4662 p5 p4657 rfl
           · rcases G n 2336 with r7 | l7
             · exact L (E l6 r7) w4656 p13 p4643 rfl
             · exact L (E l7 r5) w4664 p7 p4657 rfl
         · rcases G n 2338 with r6 | l6
           · exact L (E l5 r6) w4662 p11 p4651 rfl
           · rcases G n 2339 with r7 | l7
             · exact L (E l6 r7) w4662 p13 p4649 rfl
             · exact L (E l7 r4) w4664 p13 p4651 rfl
       · rcases G n 2343 with r5 | l5
         · rcases G n 2341 with r6 | l6
           · exact L (E l4 r6) w4650 p29 p4621 rfl
           · rcases G n 2342 with r7 | l7
             · exact L (E l6 r7) w4662 p19 p4643 rfl
             · exact L (E l7 r5) w4640 p43 p4597 rfl
         · rcases G n 2344 with r6 | l6
           · exact L (E l5 r6) w4662 p23 p4639 rfl
           · rcases G n 2345 with r7 | l7
             · exact L (E l6 r7) w4680 p7 p4673 rfl
             · exact L (E l7 r3) w4576 p113 p4463 rfl
     · rcases G n 2352 with r4 | l4
       · rcases G n 2349 with r5 | l5
         · rcases G n 2347 with r6 | l6
           · exact L (E l3 r6) w4644 p47 p4597 rfl
           · rcases G n 2348 with r7 | l7
             · exact L (E l6 r7) w4686 p7 p4679 rfl
             · exact L (E l7 r5) w4672 p23 p4649 rfl
         · rcases G n 2350 with r6 | l6
           · exact L (E l5 r6) w4680 p17 p4663 rfl
           · rcases G n 2351 with r7 | l7
             · exact L (E l6 r7) w4686 p13 p4673 rfl
             · exact L (E l7 r4) w4672 p29 p4643 rfl
       · rcases G n 2355 with r5 | l5
         · rcases G n 2353 with r6 | l6
           · exact L (E l4 r6) w4680 p23 p4657 rfl
           · rcases G n 2354 with r7 | l7
             · exact L (E l6 r7) w4698 p7 p4691 rfl
             · exact L (E l7 r5) w4664 p43 p4621 rfl
         · rcases G n 2357 with r6 | l6
           · rcases G n 2356 with r7 | l7
             · exact L (E l5 r7) w4686 p23 p4663 rfl
             · exact L (E l7 r6) w4692 p19 p4673 rfl
           · rcases G n 2358 with r7 | l7
             · exact L (E l6 r7) w4640 p73 p4567 rfl
             · exact L (E l7 r1) w4686 p29 p4657 rfl
 · rcases G n 2384 with r2 | l2
   · rcases G n 2371 with r3 | l3
     · rcases G n 2365 with r4 | l4
       · rcases G n 2362 with r5 | l5
         · rcases G n 2360 with r6 | l6
           · exact L (E l1 r6) w4704 p13 p4691 rfl
           · rcases G n 2361 with r7 | l7
             · exact L (E l6 r7) w4640 p79 p4561 rfl
             · exact L (E l7 r5) w4692 p29 p4663 rfl
         · rcases G n 2363 with r6 | l6
           · exact L (E l5 r6) w4686 p37 p4649 rfl
           · rcases G n 2364 with r7 | l7
             · exact L (E l6 r7) w4664 p61 p4603 rfl
             · exact L (E l7 r4) w4644 p83 p4561 rfl
       · rcases G n 2368 with r5 | l5
         · rcases G n 2366 with r6 | l6
           · exact L (E l4 r6) w4686 p43 p4643 rfl
           · rcases G n 2367 with r7 | l7
             · exact L (E l6 r7) w4664 p67 p4597 rfl
             · exact L (E l7 r5) w4692 p41 p4651 rfl
         · rcases G n 2369 with r6 | l6
           · exact L (E l5 r6) w4732 p3 p4729 rfl
           · rcases G n 2370 with r7 | l7
             · exact L (E l6 r7) w4720 p17 p4703 rfl
             · exact L (E l7 r3) w4736 p3 p4733 rfl
     · rcases G n 2377 with r4 | l4
       · rcases G n 2374 with r5 | l5
         · rcases G n 2372 with r6 | l6
           · exact L (E l3 r6) w4662 p79 p4583 rfl
           · rcases G n 2373 with r7 | l7
             · exact L (E l6 r7) w4736 p7 p4729 rfl
             · exact L (E l7 r5) w4704 p41 p4663 rfl
         · rcases G n 2375 with r6 | l6
           · exact L (E l5 r6) w4740 p7 p4733 rfl
           · rcases G n 2376 with r7 | l7
             · exact L (E l6 r7) w4736 p13 p4723 rfl
             · exact L (E l7 r4) w4740 p11 p4729 rfl
       · rcases G n 2380 with r5 | l5
         · rcases G n 2378 with r6 | l6
           · exact L (E l4 r6) w4650 p103 p4547 rfl
           · rcases G n 2379 with r7 | l7
             · exact L (E l6 r7) w4624 p131 p4493 rfl
             · exact L (E l7 r5) w4740 p17 p4723 rfl
         · rcases G n 2382 with r6 | l6
           · rcases G n 2381 with r7 | l7
             · exact L (E l5 r7) w4740 p19 p4721 rfl
             · exact L (E l7 r6) w4732 p29 p4703 rfl
           · rcases G n 2383 with r7 | l7
             · exact L (E l6 r7) w4692 p71 p4621 rfl
             · exact L (E l7 r2) w4758 p7 p4751 rfl
   · rcases G n 2396 with r3 | l3
     · rcases G n 2390 with r4 | l4
       · rcases G n 2387 with r5 | l5
         · rcases G n 2385 with r6 | l6
           · exact L (E l2 r6) w4720 p47 p4673 rfl
           · rcases G n 2386 with r7 | l7
             · exact L (E l6 r7) w4686 p83 p4603 rfl
             · exact L (E l7 r5) w4752 p19 p4733 rfl
         · rcases G n 2388 with r6 | l6
           · exact L (E l5 r6) w4732 p41 p4691 rfl
           · rcases G n 2389 with r7 | l7
             · exact L (E l6 r7) w4752 p23 p4729 rfl
             · exact L (E l7 r4) w4740 p37 p4703 rfl
       · rcases G n 2393 with r5 | l5
         · rcases G n 2391 with r6 | l6
           · exact L (E l4 r6) w4700 p79 p4621 rfl
           · rcases G n 2392 with r7 | l7
             · exact L (E l6 r7) w4770 p11 p4759 rfl
             · exact L (E l7 r5) w4752 p31 p4721 rfl
         · rcases G n 2394 with r6 | l6
           · exact L (E l5 r6) w4732 p53 p4679 rfl
           · rcases G n 2395 with r7 | l7
             · exact L (E l6 r7) w4758 p29 p4729 rfl
             · exact L (E l7 r3) w4770 p19 p4751 rfl
     · rcases G n 2402 with r4 | l4
       · rcases G n 2399 with r5 | l5
         · rcases G n 2397 with r6 | l6
           · exact L (E l3 r6) w4760 p31 p4729 rfl
           · rcases G n 2398 with r7 | l7
             · exact L (E l6 r7) w4788 p5 p4783 rfl
             · exact L (E l7 r5) w4758 p37 p4721 rfl
         · rcases G n 2400 with r6 | l6
           · exact L (E l5 r6) w4760 p37 p4723 rfl
           · rcases G n 2401 with r7 | l7
             · exact L (E l6 r7) w4698 p101 p4597 rfl
             · exact L (E l7 r4) w4740 p61 p4679 rfl
       · rcases G n 2405 with r5 | l5
         · rcases G n 2403 with r6 | l6
           · exact L (E l4 r6) w4720 p83 p4637 rfl
           · rcases G n 2404 with r7 | l7
             · exact L (E l6 r7) w4704 p101 p4603 rfl
             · exact L (E l7 r5) w4800 p7 p4793 rfl
         · rcases G n 2407 with r6 | l6
           · rcases G n 2406 with r7 | l7
             · exact L (E l5 r7) w4736 p73 p4663 rfl
             · exact L (E l7 r6) w4806 p5 p4801 rfl
           · rcases G n 2408 with r7 | l7
             · exact L (E l6 r7) w4806 p7 p4799 rfl
             · exact L (E l7 r0) w4736 p79 p4657 rfl

private lemma c24 (n : ℕ) (l0 : 2409 ≤ n) (r0 : n < 2509) : 0 < a n := by
 rcases G n 2459 with r1 | l1
 · rcases G n 2434 with r2 | l2
   · rcases G n 2421 with r3 | l3
     · rcases G n 2415 with r4 | l4
       · rcases G n 2412 with r5 | l5
         · rcases G n 2410 with r6 | l6
           · exact L (E l0 r6) w4800 p17 p4783 rfl
           · rcases G n 2411 with r7 | l7
             · exact L (E l6 r7) w4816 p3 p4813 rfl
             · exact L (E l7 r5) w4732 p89 p4643 rfl
         · rcases G n 2413 with r6 | l6
           · exact L (E l5 r6) w4818 p5 p4813 rfl
           · rcases G n 2414 with r7 | l7
             · exact L (E l6 r7) w4806 p19 p4787 rfl
             · exact L (E l7 r4) w4600 p227 p4373 rfl
       · rcases G n 2418 with r5 | l5
         · rcases G n 2416 with r6 | l6
           · exact L (E l4 r6) w4806 p23 p4783 rfl
           · rcases G n 2417 with r7 | l7
             · exact L (E l6 r7) w4824 p7 p4817 rfl
             · exact L (E l7 r5) w4816 p17 p4799 rfl
         · rcases G n 2419 with r6 | l6
           · exact L (E l5 r6) w4824 p11 p4813 rfl
           · rcases G n 2420 with r7 | l7
             · exact L (E l6 r7) w4818 p19 p4799 rfl
             · exact L (E l7 r3) w4816 p23 p4793 rfl
     · rcases G n 2427 with r4 | l4
       · rcases G n 2424 with r5 | l5
         · rcases G n 2422 with r6 | l6
           · exact L (E l3 r6) w4836 p5 p4831 rfl
           · rcases G n 2423 with r7 | l7
             · exact L (E l6 r7) w4830 p13 p4817 rfl
             · exact L (E l7 r5) w4816 p29 p4787 rfl
         · rcases G n 2425 with r6 | l6
           · exact L (E l5 r6) w4830 p17 p4813 rfl
           · rcases G n 2426 with r7 | l7
             · exact L (E l6 r7) w4818 p31 p4787 rfl
             · exact L (E l7 r4) w4700 p151 p4549 rfl
       · rcases G n 2430 with r5 | l5
         · rcases G n 2428 with r6 | l6
           · exact L (E l4 r6) w4806 p47 p4759 rfl
           · rcases G n 2429 with r7 | l7
             · exact L (E l6 r7) w4836 p19 p4817 rfl
             · exact L (E l7 r5) w4760 p97 p4663 rfl
         · rcases G n 2432 with r6 | l6
           · rcases G n 2431 with r7 | l7
             · exact L (E l5 r7) w4836 p23 p4813 rfl
             · exact L (E l7 r6) w4830 p31 p4799 rfl
           · rcases G n 2433 with r7 | l7
             · exact L (E l6 r7) w4840 p23 p4817 rfl
             · exact L (E l7 r2) w4848 p17 p4831 rfl
   · rcases G n 2446 with r3 | l3
     · rcases G n 2440 with r4 | l4
       · rcases G n 2437 with r5 | l5
         · rcases G n 2435 with r6 | l6
           · exact L (E l2 r6) w4864 p3 p4861 rfl
           · rcases G n 2436 with r7 | l7
             · exact L (E l6 r7) w4760 p109 p4651 rfl
             · exact L (E l7 r5) w4830 p41 p4789 rfl
         · rcases G n 2438 with r6 | l6
           · exact L (E l5 r6) w4836 p37 p4799 rfl
           · rcases G n 2439 with r7 | l7
             · exact L (E l6 r7) w4736 p139 p4597 rfl
             · exact L (E l7 r4) w4830 p47 p4783 rfl
       · rcases G n 2443 with r5 | l5
         · rcases G n 2441 with r6 | l6
           · exact L (E l4 r6) w4848 p31 p4817 rfl
           · rcases G n 2442 with r7 | l7
             · exact L (E l6 r7) w4840 p41 p4799 rfl
             · exact L (E l7 r5) w4880 p3 p4877 rfl
         · rcases G n 2444 with r6 | l6
           · exact L (E l5 r6) w4818 p67 p4751 rfl
           · rcases G n 2445 with r7 | l7
             · exact L (E l6 r7) w4840 p47 p4793 rfl
             · exact L (E l7 r3) w4860 p29 p4831 rfl
     · rcases G n 2452 with r4 | l4
       · rcases G n 2449 with r5 | l5
         · rcases G n 2447 with r6 | l6
           · exact L (E l3 r6) w4884 p7 p4877 rfl
           · rcases G n 2448 with r7 | l7
             · exact L (E l6 r7) w4840 p53 p4787 rfl
             · exact L (E l7 r5) w4848 p47 p4801 rfl
         · rcases G n 2450 with r6 | l6
           · exact L (E l5 r6) w4884 p13 p4871 rfl
           · rcases G n 2451 with r7 | l7
             · exact L (E l6 r7) w4888 p11 p4877 rfl
             · exact L (E l7 r4) w4830 p71 p4759 rfl
       · rcases G n 2455 with r5 | l5
         · rcases G n 2453 with r6 | l6
           · exact L (E l4 r6) w4896 p7 p4889 rfl
           · rcases G n 2454 with r7 | l7
             · exact L (E l6 r7) w4888 p17 p4871 rfl
             · exact L (E l7 r5) w4884 p23 p4861 rfl
         · rcases G n 2457 with r6 | l6
           · rcases G n 2456 with r7 | l7
             · exact L (E l5 r7) w4848 p61 p4787 rfl
             · exact L (E l7 r6) w4900 p11 p4889 rfl
           · rcases G n 2458 with r7 | l7
             · exact L (E l6 r7) w4872 p41 p4831 rfl
             · exact L (E l7 r1) w4896 p19 p4877 rfl
 · rcases G n 2484 with r2 | l2
   · rcases G n 2471 with r3 | l3
     · rcases G n 2465 with r4 | l4
       · rcases G n 2462 with r5 | l5
         · rcases G n 2460 with r6 | l6
           · exact L (E l1 r6) w4760 p157 p4603 rfl
           · rcases G n 2461 with r7 | l7
             · exact L (E l6 r7) w4914 p5 p4909 rfl
             · exact L (E l7 r5) w4860 p61 p4799 rfl
         · rcases G n 2463 with r6 | l6
           · exact L (E l5 r6) w4900 p23 p4877 rfl
           · rcases G n 2464 with r7 | l7
             · exact L (E l6 r7) w4914 p11 p4903 rfl
             · exact L (E l7 r4) w4860 p67 p4793 rfl
       · rcases G n 2468 with r5 | l5
         · rcases G n 2466 with r6 | l6
           · exact L (E l4 r6) w4900 p29 p4871 rfl
           · rcases G n 2467 with r7 | l7
             · exact L (E l6 r7) w4920 p11 p4909 rfl
             · exact L (E l7 r5) w4860 p73 p4787 rfl
         · rcases G n 2469 with r6 | l6
           · exact L (E l5 r6) w4864 p71 p4793 rfl
           · rcases G n 2470 with r7 | l7
             · exact L (E l6 r7) w4920 p17 p4903 rfl
             · exact L (E l7 r3) w4836 p103 p4733 rfl
     · rcases G n 2477 with r4 | l4
       · rcases G n 2474 with r5 | l5
         · rcases G n 2472 with r6 | l6
           · exact L (E l3 r6) w4592 p349 p4243 rfl
           · rcases G n 2473 with r7 | l7
             · exact L (E l6 r7) w4940 p3 p4937 rfl
             · exact L (E l7 r5) w4872 p73 p4799 rfl
         · rcases G n 2475 with r6 | l6
           · exact L (E l5 r6) w4940 p7 p4933 rfl
           · rcases G n 2476 with r7 | l7
             · exact L (E l6 r7) w4836 p113 p4723 rfl
             · exact L (E l7 r4) w4944 p7 p4937 rfl
       · rcases G n 2480 with r5 | l5
         · rcases G n 2478 with r6 | l6
           · exact L (E l4 r6) w4816 p137 p4679 rfl
           · rcases G n 2479 with r7 | l7
             · exact L (E l6 r7) w4944 p11 p4933 rfl
             · exact L (E l7 r5) w4950 p7 p4943 rfl
         · rcases G n 2482 with r6 | l6
           · rcases G n 2481 with r7 | l7
             · exact L (E l5 r7) w4888 p71 p4817 rfl
             · exact L (E l7 r6) w4956 p5 p4951 rfl
           · rcases G n 2483 with r7 | l7
             · exact L (E l6 r7) w4960 p3 p4957 rfl
             · exact L (E l7 r2) w4784 p181 p4603 rfl
   · rcases G n 2496 with r3 | l3
     · rcases G n 2490 with r4 | l4
       · rcases G n 2487 with r5 | l5
         · rcases G n 2485 with r6 | l6
           · exact L (E l2 r6) w4950 p17 p4933 rfl
           · rcases G n 2486 with r7 | l7
             · exact L (E l6 r7) w4956 p13 p4943 rfl
             · exact L (E l7 r5) w4940 p31 p4909 rfl
         · rcases G n 2488 with r6 | l6
           · exact L (E l5 r6) w4806 p167 p4639 rfl
           · rcases G n 2489 with r7 | l7
             · exact L (E l6 r7) w4956 p19 p4937 rfl
             · exact L (E l7 r4) w4960 p17 p4943 rfl
       · rcases G n 2493 with r5 | l5
         · rcases G n 2491 with r6 | l6
           · exact L (E l4 r6) w4968 p11 p4957 rfl
           · rcases G n 2492 with r7 | l7
             · exact L (E l6 r7) w4950 p31 p4919 rfl
             · exact L (E l7 r5) w4960 p23 p4937 rfl
         · rcases G n 2494 with r6 | l6
           · exact L (E l5 r6) w4968 p17 p4951 rfl
           · rcases G n 2495 with r7 | l7
             · exact L (E l6 r7) w4980 p7 p4973 rfl
             · exact L (E l7 r3) w4960 p29 p4931 rfl
     · rcases G n 2502 with r4 | l4
       · rcases G n 2499 with r5 | l5
         · rcases G n 2497 with r6 | l6
           · exact L (E l3 r6) w4980 p11 p4969 rfl
           · rcases G n 2498 with r7 | l7
             · exact L (E l6 r7) w4980 p13 p4967 rfl
             · exact L (E l7 r5) w4984 p11 p4973 rfl
         · rcases G n 2500 with r6 | l6
           · exact L (E l5 r6) w4992 p5 p4987 rfl
           · rcases G n 2501 with r7 | l7
             · exact L (E l6 r7) w4968 p31 p4937 rfl
             · exact L (E l7 r4) w4984 p17 p4967 rfl
       · rcases G n 2505 with r5 | l5
         · rcases G n 2503 with r6 | l6
           · exact L (E l4 r6) w4998 p5 p4993 rfl
           · rcases G n 2504 with r7 | l7
             · exact L (E l6 r7) w4968 p37 p4931 rfl
             · exact L (E l7 r5) w5000 p7 p4993 rfl
         · rcases G n 2507 with r6 | l6
           · rcases G n 2506 with r7 | l7
             · exact L (E l5 r7) w4998 p11 p4987 rfl
             · exact L (E l7 r6) w4992 p19 p4973 rfl
           · rcases G n 2508 with r7 | l7
             · exact L (E l6 r7) w5000 p13 p4987 rfl
             · exact L (E l7 r0) w4992 p23 p4969 rfl

private lemma c25 (n : ℕ) (l0 : 2509 ≤ n) (r0 : n < 2609) : 0 < a n := by
 rcases G n 2559 with r1 | l1
 · rcases G n 2534 with r2 | l2
   · rcases G n 2521 with r3 | l3
     · rcases G n 2515 with r4 | l4
       · rcases G n 2512 with r5 | l5
         · rcases G n 2510 with r6 | l6
           · exact L (E l0 r6) w4980 p37 p4943 rfl
           · rcases G n 2511 with r7 | l7
             · exact L (E l6 r7) w4940 p79 p4861 rfl
             · exact L (E l7 r5) w5016 p5 p5011 rfl
         · rcases G n 2513 with r6 | l6
           · exact L (E l5 r6) w5016 p7 p5009 rfl
           · rcases G n 2514 with r7 | l7
             · exact L (E l6 r7) w4984 p41 p4943 rfl
             · exact L (E l7 r4) w4998 p29 p4969 rfl
       · rcases G n 2518 with r5 | l5
         · rcases G n 2516 with r6 | l6
           · exact L (E l4 r6) w5016 p13 p5003 rfl
           · rcases G n 2517 with r7 | l7
             · exact L (E l6 r7) w5000 p31 p4969 rfl
             · exact L (E l7 r5) w5022 p11 p5011 rfl
         · rcases G n 2519 with r6 | l6
           · exact L (E l5 r6) w5022 p13 p5009 rfl
           · rcases G n 2520 with r7 | l7
             · exact L (E l6 r7) w4984 p53 p4931 rfl
             · exact L (E l7 r3) w5016 p23 p4993 rfl
     · rcases G n 2527 with r4 | l4
       · rcases G n 2524 with r5 | l5
         · rcases G n 2522 with r6 | l6
           · exact L (E l3 r6) w5022 p19 p5003 rfl
           · rcases G n 2523 with r7 | l7
             · exact L (E l6 r7) w5000 p43 p4957 rfl
             · exact L (E l7 r5) w5022 p23 p4999 rfl
         · rcases G n 2525 with r6 | l6
           · exact L (E l5 r6) w4968 p79 p4889 rfl
           · rcases G n 2526 with r7 | l7
             · exact L (E l6 r7) w4960 p89 p4871 rfl
             · exact L (E l7 r4) w5022 p29 p4993 rfl
       · rcases G n 2530 with r5 | l5
         · rcases G n 2528 with r6 | l6
           · exact L (E l4 r6) w4992 p61 p4931 rfl
           · rcases G n 2529 with r7 | l7
             · exact L (E l6 r7) w4928 p127 p4801 rfl
             · exact L (E l7 r5) w5040 p17 p5023 rfl
         · rcases G n 2532 with r6 | l6
           · rcases G n 2531 with r7 | l7
             · exact L (E l5 r7) w5040 p19 p5021 rfl
             · exact L (E l7 r6) w5056 p5 p5051 rfl
           · rcases G n 2533 with r7 | l7
             · exact L (E l6 r7) w5016 p47 p4969 rfl
             · exact L (E l7 r2) w4998 p67 p4931 rfl
   · rcases G n 2546 with r3 | l3
     · rcases G n 2540 with r4 | l4
       · rcases G n 2537 with r5 | l5
         · rcases G n 2535 with r6 | l6
           · exact L (E l2 r6) w5000 p67 p4933 rfl
           · rcases G n 2536 with r7 | l7
             · exact L (E l6 r7) w5040 p29 p5011 rfl
             · exact L (E l7 r5) w5040 p31 p5009 rfl
         · rcases G n 2538 with r6 | l6
           · exact L (E l5 r6) w5056 p17 p5039 rfl
           · rcases G n 2539 with r7 | l7
             · exact L (E l6 r7) w5022 p53 p4969 rfl
             · exact L (E l7 r4) w5040 p37 p5003 rfl
       · rcases G n 2543 with r5 | l5
         · rcases G n 2541 with r6 | l6
           · exact L (E l4 r6) w4940 p139 p4801 rfl
           · rcases G n 2542 with r7 | l7
             · exact L (E l6 r7) w5070 p11 p5059 rfl
             · exact L (E l7 r5) w4980 p103 p4877 rfl
         · rcases G n 2544 with r6 | l6
           · exact L (E l5 r6) w4888 p197 p4691 rfl
           · rcases G n 2545 with r7 | l7
             · exact L (E l6 r7) w5082 p5 p5077 rfl
             · exact L (E l7 r3) w5070 p19 p5051 rfl
     · rcases G n 2552 with r4 | l4
       · rcases G n 2549 with r5 | l5
         · rcases G n 2547 with r6 | l6
           · exact L (E l3 r6) w4984 p107 p4877 rfl
           · rcases G n 2548 with r7 | l7
             · exact L (E l6 r7) w5076 p17 p5059 rfl
             · exact L (E l7 r5) w5088 p7 p5081 rfl
         · rcases G n 2550 with r6 | l6
           · exact L (E l5 r6) w5060 p37 p5023 rfl
           · rcases G n 2551 with r7 | l7
             · exact L (E l6 r7) w5088 p11 p5077 rfl
             · exact L (E l7 r4) w5070 p31 p5039 rfl
       · rcases G n 2555 with r5 | l5
         · rcases G n 2553 with r6 | l6
           · exact L (E l4 r6) w5056 p47 p5009 rfl
           · rcases G n 2554 with r7 | l7
             · exact L (E l6 r7) w5082 p23 p5059 rfl
             · exact L (E l7 r5) w5104 p3 p5101 rfl
         · rcases G n 2557 with r6 | l6
           · rcases G n 2556 with r7 | l7
             · exact L (E l5 r7) w5104 p5 p5099 rfl
             · exact L (E l7 r6) w5040 p71 p4969 rfl
           · rcases G n 2558 with r7 | l7
             · exact L (E l6 r7) w5100 p13 p5087 rfl
             · exact L (E l7 r1) w5096 p19 p5077 rfl
 · rcases G n 2584 with r2 | l2
   · rcases G n 2571 with r3 | l3
     · rcases G n 2565 with r4 | l4
       · rcases G n 2562 with r5 | l5
         · rcases G n 2560 with r6 | l6
           · exact L (E l1 r6) w5112 p5 p5107 rfl
           · rcases G n 2561 with r7 | l7
             · exact L (E l6 r7) w5100 p19 p5081 rfl
             · exact L (E l7 r5) w5104 p17 p5087 rfl
         · rcases G n 2563 with r6 | l6
           · exact L (E l5 r6) w5112 p11 p5101 rfl
           · rcases G n 2564 with r7 | l7
             · exact L (E l6 r7) w5112 p13 p5099 rfl
             · exact L (E l7 r4) w5120 p7 p5113 rfl
       · rcases G n 2568 with r5 | l5
         · rcases G n 2566 with r6 | l6
           · exact L (E l4 r6) w5124 p5 p5119 rfl
           · rcases G n 2567 with r7 | l7
             · exact L (E l6 r7) w5070 p61 p5009 rfl
             · exact L (E l7 r5) w5120 p13 p5107 rfl
         · rcases G n 2569 with r6 | l6
           · exact L (E l5 r6) w5124 p11 p5113 rfl
           · rcases G n 2570 with r7 | l7
             · exact L (E l6 r7) w5070 p67 p5003 rfl
             · exact L (E l7 r3) w5120 p19 p5101 rfl
     · rcases G n 2577 with r4 | l4
       · rcases G n 2574 with r5 | l5
         · rcases G n 2572 with r6 | l6
           · exact L (E l3 r6) w5130 p11 p5119 rfl
           · rcases G n 2573 with r7 | l7
             · exact L (E l6 r7) w5112 p31 p5081 rfl
             · exact L (E l7 r5) w5056 p89 p4967 rfl
         · rcases G n 2575 with r6 | l6
           · exact L (E l5 r6) w5130 p17 p5113 rfl
           · rcases G n 2576 with r7 | l7
             · exact L (E l6 r7) w5076 p73 p5003 rfl
             · exact L (E l7 r4) w4984 p167 p4817 rfl
       · rcases G n 2580 with r5 | l5
         · rcases G n 2578 with r6 | l6
           · exact L (E l4 r6) w5136 p17 p5119 rfl
           · rcases G n 2579 with r7 | l7
             · exact L (E l6 r7) w5088 p67 p5021 rfl
             · exact L (E l7 r5) w5152 p5 p5147 rfl
         · rcases G n 2582 with r6 | l6
           · rcases G n 2581 with r7 | l7
             · exact L (E l5 r7) w5136 p23 p5113 rfl
             · exact L (E l7 r6) w5130 p31 p5099 rfl
           · rcases G n 2583 with r7 | l7
             · exact L (E l6 r7) w5120 p43 p5077 rfl
             · exact L (E l7 r2) w5136 p29 p5107 rfl
   · rcases G n 2596 with r3 | l3
     · rcases G n 2590 with r4 | l4
       · rcases G n 2587 with r5 | l5
         · rcases G n 2585 with r6 | l6
           · exact L (E l2 r6) w5160 p7 p5153 rfl
           · rcases G n 2586 with r7 | l7
             · exact L (E l6 r7) w5096 p73 p5023 rfl
             · exact L (E l7 r5) w5124 p47 p5077 rfl
         · rcases G n 2588 with r6 | l6
           · exact L (E l5 r6) w5160 p13 p5147 rfl
           · rcases G n 2589 with r7 | l7
             · exact L (E l6 r7) w4984 p191 p4793 rfl
             · exact L (E l7 r4) w5148 p29 p5119 rfl
       · rcases G n 2593 with r5 | l5
         · rcases G n 2591 with r6 | l6
           · exact L (E l4 r6) w5166 p13 p5153 rfl
           · rcases G n 2592 with r7 | l7
             · exact L (E l6 r7) w5120 p61 p5059 rfl
             · exact L (E l7 r5) w5130 p53 p5077 rfl
         · rcases G n 2594 with r6 | l6
           · exact L (E l5 r6) w5166 p19 p5147 rfl
           · rcases G n 2595 with r7 | l7
             · exact L (E l6 r7) w5104 p83 p5021 rfl
             · exact L (E l7 r3) w5184 p5 p5179 rfl
     · rcases G n 2602 with r4 | l4
       · rcases G n 2599 with r5 | l5
         · rcases G n 2597 with r6 | l6
           · exact L (E l3 r6) w5082 p109 p4973 rfl
           · rcases G n 2598 with r7 | l7
             · exact L (E l6 r7) w5180 p13 p5167 rfl
             · exact L (E l7 r5) w5192 p3 p5189 rfl
         · rcases G n 2600 with r6 | l6
           · exact L (E l5 r6) w5184 p13 p5171 rfl
           · rcases G n 2601 with r7 | l7
             · exact L (E l6 r7) w5096 p103 p4993 rfl
             · exact L (E l7 r4) w5184 p17 p5167 rfl
       · rcases G n 2605 with r5 | l5
         · rcases G n 2603 with r6 | l6
           · exact L (E l4 r6) w5200 p3 p5197 rfl
           · rcases G n 2604 with r7 | l7
             · exact L (E l6 r7) w5192 p13 p5179 rfl
             · exact L (E l7 r5) w5202 p5 p5197 rfl
         · rcases G n 2607 with r6 | l6
           · rcases G n 2606 with r7 | l7
             · exact L (E l5 r7) w5148 p61 p5087 rfl
             · exact L (E l7 r6) w5200 p11 p5189 rfl
           · rcases G n 2608 with r7 | l7
             · exact L (E l6 r7) w5166 p47 p5119 rfl
             · exact L (E l7 r0) w5202 p13 p5189 rfl

private lemma c26 (n : ℕ) (l0 : 2609 ≤ n) (r0 : n < 2709) : 0 < a n := by
 rcases G n 2659 with r1 | l1
 · rcases G n 2634 with r2 | l2
   · rcases G n 2621 with r3 | l3
     · rcases G n 2615 with r4 | l4
       · rcases G n 2612 with r5 | l5
         · rcases G n 2610 with r6 | l6
           · exact L (E l0 r6) w5120 p97 p5023 rfl
           · rcases G n 2611 with r7 | l7
             · exact L (E l6 r7) w5214 p5 p5209 rfl
             · exact L (E l7 r5) w5184 p37 p5147 rfl
         · rcases G n 2613 with r6 | l6
           · exact L (E l5 r6) w5152 p71 p5081 rfl
           · rcases G n 2614 with r7 | l7
             · exact L (E l6 r7) w5202 p23 p5179 rfl
             · exact L (E l7 r4) w5208 p19 p5189 rfl
       · rcases G n 2618 with r5 | l5
         · rcases G n 2616 with r6 | l6
           · exact L (E l4 r6) w5200 p29 p5171 rfl
           · rcases G n 2617 with r7 | l7
             · exact L (E l6 r7) w5220 p11 p5209 rfl
             · exact L (E l7 r5) w5202 p31 p5171 rfl
         · rcases G n 2619 with r6 | l6
           · exact L (E l5 r6) w5168 p67 p5101 rfl
           · rcases G n 2620 with r7 | l7
             · exact L (E l6 r7) w5232 p5 p5227 rfl
             · exact L (E l7 r3) w5236 p3 p5233 rfl
     · rcases G n 2627 with r4 | l4
       · rcases G n 2624 with r5 | l5
         · rcases G n 2622 with r6 | l6
           · exact L (E l3 r6) w5236 p5 p5231 rfl
           · rcases G n 2623 with r7 | l7
             · exact L (E l6 r7) w5238 p5 p5233 rfl
             · exact L (E l7 r5) w5238 p7 p5231 rfl
         · rcases G n 2625 with r6 | l6
           · exact L (E l5 r6) w5200 p47 p5153 rfl
           · rcases G n 2626 with r7 | l7
             · exact L (E l6 r7) w5238 p11 p5227 rfl
             · exact L (E l7 r4) w5244 p7 p5237 rfl
       · rcases G n 2630 with r5 | l5
         · rcases G n 2628 with r6 | l6
           · exact L (E l4 r6) w5200 p53 p5147 rfl
           · rcases G n 2629 with r7 | l7
             · exact L (E l6 r7) w5244 p11 p5233 rfl
             · exact L (E l7 r5) w5244 p13 p5231 rfl
         · rcases G n 2632 with r6 | l6
           · rcases G n 2631 with r7 | l7
             · exact L (E l5 r7) w5248 p11 p5237 rfl
             · exact L (E l7 r6) w5244 p17 p5227 rfl
           · rcases G n 2633 with r7 | l7
             · exact L (E l6 r7) w5250 p13 p5237 rfl
             · exact L (E l7 r2) w5248 p17 p5231 rfl
   · rcases G n 2646 with r3 | l3
     · rcases G n 2640 with r4 | l4
       · rcases G n 2637 with r5 | l5
         · rcases G n 2635 with r6 | l6
           · exact L (E l2 r6) w5264 p3 p5261 rfl
           · rcases G n 2636 with r7 | l7
             · exact L (E l6 r7) w5250 p19 p5231 rfl
             · exact L (E l7 r5) w5192 p79 p5113 rfl
         · rcases G n 2638 with r6 | l6
           · exact L (E l5 r6) w5250 p23 p5227 rfl
           · rcases G n 2639 with r7 | l7
             · exact L (E l6 r7) w5256 p19 p5237 rfl
             · exact L (E l7 r4) w5168 p109 p5059 rfl
       · rcases G n 2643 with r5 | l5
         · rcases G n 2641 with r6 | l6
           · exact L (E l4 r6) w5256 p23 p5233 rfl
           · rcases G n 2642 with r7 | l7
             · exact L (E l6 r7) w5214 p67 p5147 rfl
             · exact L (E l7 r5) w5236 p47 p5189 rfl
         · rcases G n 2644 with r6 | l6
           · exact L (E l5 r6) w5256 p29 p5227 rfl
           · rcases G n 2645 with r7 | l7
             · exact L (E l6 r7) w5280 p7 p5273 rfl
             · exact L (E l7 r3) w5096 p193 p4903 rfl
     · rcases G n 2652 with r4 | l4
       · rcases G n 2649 with r5 | l5
         · rcases G n 2647 with r6 | l6
           · exact L (E l3 r6) w5250 p41 p5209 rfl
           · rcases G n 2648 with r7 | l7
             · exact L (E l6 r7) w5232 p61 p5171 rfl
             · exact L (E l7 r5) w5264 p31 p5233 rfl
         · rcases G n 2650 with r6 | l6
           · exact L (E l5 r6) w5238 p59 p5179 rfl
           · rcases G n 2651 with r7 | l7
             · exact L (E l6 r7) w5280 p19 p5261 rfl
             · exact L (E l7 r4) w5264 p37 p5227 rfl
       · rcases G n 2655 with r5 | l5
         · rcases G n 2653 with r6 | l6
           · exact L (E l4 r6) w5300 p3 p5297 rfl
           · rcases G n 2654 with r7 | l7
             · exact L (E l6 r7) w5292 p13 p5279 rfl
             · exact L (E l7 r5) w5248 p59 p5189 rfl
         · rcases G n 2657 with r6 | l6
           · rcases G n 2656 with r7 | l7
             · exact L (E l5 r7) w5238 p71 p5167 rfl
             · exact L (E l7 r6) w5304 p7 p5297 rfl
           · rcases G n 2658 with r7 | l7
             · exact L (E l6 r7) w5200 p113 p5087 rfl
             · exact L (E l7 r1) w5312 p3 p5309 rfl
 · rcases G n 2684 with r2 | l2
   · rcases G n 2671 with r3 | l3
     · rcases G n 2665 with r4 | l4
       · rcases G n 2662 with r5 | l5
         · rcases G n 2660 with r6 | l6
           · exact L (E l1 r6) w5310 p7 p5303 rfl
           · rcases G n 2661 with r7 | l7
             · exact L (E l6 r7) w5300 p19 p5281 rfl
             · exact L (E l7 r5) w5250 p71 p5179 rfl
         · rcases G n 2663 with r6 | l6
           · exact L (E l5 r6) w5310 p13 p5297 rfl
           · rcases G n 2664 with r7 | l7
             · exact L (E l6 r7) w5236 p89 p5147 rfl
             · exact L (E l7 r4) w5304 p23 p5281 rfl
       · rcases G n 2668 with r5 | l5
         · rcases G n 2666 with r6 | l6
           · exact L (E l4 r6) w5250 p79 p5171 rfl
           · rcases G n 2667 with r7 | l7
             · exact L (E l6 r7) w5320 p11 p5309 rfl
             · exact L (E l7 r5) w5328 p5 p5323 rfl
         · rcases G n 2669 with r6 | l6
           · exact L (E l5 r6) w5304 p31 p5273 rfl
           · rcases G n 2670 with r7 | l7
             · exact L (E l6 r7) w5320 p17 p5303 rfl
             · exact L (E l7 r3) w5310 p29 p5281 rfl
     · rcases G n 2677 with r4 | l4
       · rcases G n 2674 with r5 | l5
         · rcases G n 2672 with r6 | l6
           · exact L (E l3 r6) w5310 p31 p5279 rfl
           · rcases G n 2673 with r7 | l7
             · exact L (E l6 r7) w5320 p23 p5297 rfl
             · exact L (E l7 r5) w5256 p89 p5167 rfl
         · rcases G n 2675 with r6 | l6
           · exact L (E l5 r6) w5340 p7 p5333 rfl
           · rcases G n 2676 with r7 | l7
             · exact L (E l6 r7) w5248 p101 p5147 rfl
             · exact L (E l7 r4) w5292 p59 p5233 rfl
       · rcases G n 2680 with r5 | l5
         · rcases G n 2678 with r6 | l6
           · exact L (E l4 r6) w5292 p61 p5231 rfl
           · rcases G n 2679 with r7 | l7
             · exact L (E l6 r7) w4888 p467 p4421 rfl
             · exact L (E l7 r5) w5340 p17 p5323 rfl
         · rcases G n 2682 with r6 | l6
           · rcases G n 2681 with r7 | l7
             · exact L (E l5 r7) w5346 p13 p5333 rfl
             · exact L (E l7 r6) w5320 p41 p5279 rfl
           · rcases G n 2683 with r7 | l7
             · exact L (E l6 r7) w5280 p83 p5197 rfl
             · exact L (E l7 r2) w5256 p109 p5147 rfl
   · rcases G n 2696 with r3 | l3
     · rcases G n 2690 with r4 | l4
       · rcases G n 2687 with r5 | l5
         · rcases G n 2685 with r6 | l6
           · exact L (E l2 r6) w5320 p47 p5273 rfl
           · rcases G n 2686 with r7 | l7
             · exact L (E l6 r7) w5346 p23 p5323 rfl
             · exact L (E l7 r5) w5340 p31 p5309 rfl
         · rcases G n 2688 with r6 | l6
           · exact L (E l5 r6) w5360 p13 p5347 rfl
           · rcases G n 2689 with r7 | l7
             · exact L (E l6 r7) w5328 p47 p5281 rfl
             · exact L (E l7 r4) w5340 p37 p5303 rfl
       · rcases G n 2693 with r5 | l5
         · rcases G n 2691 with r6 | l6
           · exact L (E l4 r6) w5320 p59 p5261 rfl
           · rcases G n 2692 with r7 | l7
             · exact L (E l6 r7) w5280 p101 p5179 rfl
             · exact L (E l7 r5) w5346 p37 p5309 rfl
         · rcases G n 2694 with r6 | l6
           · exact L (E l5 r6) w5368 p17 p5351 rfl
           · rcases G n 2695 with r7 | l7
             · exact L (E l6 r7) w5250 p137 p5113 rfl
             · exact L (E l7 r3) w5346 p43 p5303 rfl
     · rcases G n 2702 with r4 | l4
       · rcases G n 2699 with r5 | l5
         · rcases G n 2697 with r6 | l6
           · exact L (E l3 r6) w5312 p79 p5233 rfl
           · rcases G n 2698 with r7 | l7
             · exact L (E l6 r7) w5310 p83 p5227 rfl
             · exact L (E l7 r5) w5328 p67 p5261 rfl
         · rcases G n 2700 with r6 | l6
           · exact L (E l5 r6) w5360 p37 p5323 rfl
           · rcases G n 2701 with r7 | l7
             · exact L (E l6 r7) w5340 p59 p5281 rfl
             · exact L (E l7 r4) w5340 p61 p5279 rfl
       · rcases G n 2705 with r5 | l5
         · rcases G n 2703 with r6 | l6
           · exact L (E l4 r6) w5320 p83 p5237 rfl
           · rcases G n 2704 with r7 | l7
             · exact L (E l6 r7) w5376 p29 p5347 rfl
             · exact L (E l7 r5) w5400 p7 p5393 rfl
         · rcases G n 2707 with r6 | l6
           · rcases G n 2706 with r7 | l7
             · exact L (E l5 r7) w5320 p89 p5231 rfl
             · exact L (E l7 r6) w5310 p101 p5209 rfl
           · rcases G n 2708 with r7 | l7
             · exact L (E l6 r7) w5400 p13 p5387 rfl
             · exact L (E l7 r0) w5312 p103 p5209 rfl

private lemma c27 (n : ℕ) (l0 : 2709 ≤ n) (r0 : n < 2809) : 0 < a n := by
 rcases G n 2759 with r1 | l1
 · rcases G n 2734 with r2 | l2
   · rcases G n 2721 with r3 | l3
     · rcases G n 2715 with r4 | l4
       · rcases G n 2712 with r5 | l5
         · rcases G n 2710 with r6 | l6
           · exact L (E l0 r6) w5412 p5 p5407 rfl
           · rcases G n 2711 with r7 | l7
             · exact L (E l6 r7) w5400 p19 p5381 rfl
             · exact L (E l7 r5) w5264 p157 p5107 rfl
         · rcases G n 2713 with r6 | l6
           · exact L (E l5 r6) w5418 p5 p5413 rfl
           · rcases G n 2714 with r7 | l7
             · exact L (E l6 r7) w5412 p13 p5399 rfl
             · exact L (E l7 r4) w5368 p59 p5309 rfl
       · rcases G n 2718 with r5 | l5
         · rcases G n 2716 with r6 | l6
           · exact L (E l4 r6) w5424 p5 p5419 rfl
           · rcases G n 2717 with r7 | l7
             · exact L (E l6 r7) w5424 p7 p5417 rfl
             · exact L (E l7 r5) w5236 p197 p5039 rfl
         · rcases G n 2719 with r6 | l6
           · exact L (E l5 r6) w5424 p11 p5413 rfl
           · rcases G n 2720 with r7 | l7
             · exact L (E l6 r7) w5418 p19 p5399 rfl
             · exact L (E l7 r3) w5368 p71 p5297 rfl
     · rcases G n 2727 with r4 | l4
       · rcases G n 2724 with r5 | l5
         · rcases G n 2722 with r6 | l6
           · exact L (E l3 r6) w5424 p17 p5407 rfl
           · rcases G n 2723 with r7 | l7
             · exact L (E l6 r7) w5440 p3 p5437 rfl
             · exact L (E l7 r5) w5432 p13 p5419 rfl
         · rcases G n 2725 with r6 | l6
           · exact L (E l5 r6) w5340 p107 p5233 rfl
           · rcases G n 2726 with r7 | l7
             · exact L (E l6 r7) w5418 p31 p5387 rfl
             · exact L (E l7 r4) w5432 p19 p5413 rfl
       · rcases G n 2730 with r5 | l5
         · rcases G n 2728 with r6 | l6
           · exact L (E l4 r6) w5400 p53 p5347 rfl
           · rcases G n 2729 with r7 | l7
             · exact L (E l6 r7) w5424 p31 p5393 rfl
             · exact L (E l7 r5) w5368 p89 p5279 rfl
         · rcases G n 2732 with r6 | l6
           · rcases G n 2731 with r7 | l7
             · exact L (E l5 r7) w5454 p5 p5449 rfl
             · exact L (E l7 r6) w5424 p37 p5387 rfl
           · rcases G n 2733 with r7 | l7
             · exact L (E l6 r7) w5456 p7 p5449 rfl
             · exact L (E l7 r2) w5454 p11 p5443 rfl
   · rcases G n 2746 with r3 | l3
     · rcases G n 2740 with r4 | l4
       · rcases G n 2737 with r5 | l5
         · rcases G n 2735 with r6 | l6
           · exact L (E l2 r6) w5454 p13 p5441 rfl
           · rcases G n 2736 with r7 | l7
             · exact L (E l6 r7) w5456 p13 p5443 rfl
             · exact L (E l7 r5) w5460 p11 p5449 rfl
         · rcases G n 2738 with r6 | l6
           · exact L (E l5 r6) w5412 p61 p5351 rfl
           · rcases G n 2739 with r7 | l7
             · exact L (E l6 r7) w5456 p19 p5437 rfl
             · exact L (E l7 r4) w5460 p17 p5443 rfl
       · rcases G n 2743 with r5 | l5
         · rcases G n 2741 with r6 | l6
           · exact L (E l4 r6) w5460 p19 p5441 rfl
           · rcases G n 2742 with r7 | l7
             · exact L (E l6 r7) w5440 p41 p5399 rfl
             · exact L (E l7 r5) w5460 p23 p5437 rfl
         · rcases G n 2744 with r6 | l6
           · exact L (E l5 r6) w5478 p7 p5471 rfl
           · rcases G n 2745 with r7 | l7
             · exact L (E l6 r7) w5440 p47 p5393 rfl
             · exact L (E l7 r3) w5460 p29 p5431 rfl
     · rcases G n 2752 with r4 | l4
       · rcases G n 2749 with r5 | l5
         · rcases G n 2747 with r6 | l6
           · exact L (E l3 r6) w5454 p37 p5417 rfl
           · rcases G n 2748 with r7 | l7
             · exact L (E l6 r7) w5488 p5 p5483 rfl
             · exact L (E l7 r5) w5472 p23 p5449 rfl
         · rcases G n 2750 with r6 | l6
           · exact L (E l5 r6) w5490 p7 p5483 rfl
           · rcases G n 2751 with r7 | l7
             · exact L (E l6 r7) w5488 p11 p5477 rfl
             · exact L (E l7 r4) w5490 p11 p5479 rfl
       · rcases G n 2755 with r5 | l5
         · rcases G n 2753 with r6 | l6
           · exact L (E l4 r6) w5490 p13 p5477 rfl
           · rcases G n 2754 with r7 | l7
             · exact L (E l6 r7) w5488 p17 p5471 rfl
             · exact L (E l7 r5) w5504 p3 p5501 rfl
         · rcases G n 2757 with r6 | l6
           · rcases G n 2756 with r7 | l7
             · exact L (E l5 r7) w5490 p19 p5471 rfl
             · exact L (E l7 r6) w5360 p151 p5209 rfl
           · rcases G n 2758 with r7 | l7
             · exact L (E l6 r7) w5508 p5 p5503 rfl
             · exact L (E l7 r1) w5508 p7 p5501 rfl
 · rcases G n 2784 with r2 | l2
   · rcases G n 2771 with r3 | l3
     · rcases G n 2765 with r4 | l4
       · rcases G n 2762 with r5 | l5
         · rcases G n 2760 with r6 | l6
           · exact L (E l1 r6) w5512 p5 p5507 rfl
           · rcases G n 2761 with r7 | l7
             · exact L (E l6 r7) w5478 p41 p5437 rfl
             · exact L (E l7 r5) w5460 p61 p5399 rfl
         · rcases G n 2763 with r6 | l6
           · exact L (E l5 r6) w5512 p11 p5501 rfl
           · rcases G n 2764 with r7 | l7
             · exact L (E l6 r7) w5478 p47 p5431 rfl
             · exact L (E l7 r4) w5460 p67 p5393 rfl
       · rcases G n 2768 with r5 | l5
         · rcases G n 2766 with r6 | l6
           · exact L (E l4 r6) w5500 p29 p5471 rfl
           · rcases G n 2767 with r7 | l7
             · exact L (E l6 r7) w5490 p41 p5449 rfl
             · exact L (E l7 r5) w5520 p13 p5507 rfl
         · rcases G n 2769 with r6 | l6
           · exact L (E l5 r6) w5488 p47 p5441 rfl
           · rcases G n 2770 with r7 | l7
             · exact L (E l6 r7) w5520 p17 p5503 rfl
             · exact L (E l7 r3) w5520 p19 p5501 rfl
     · rcases G n 2777 with r4 | l4
       · rcases G n 2774 with r5 | l5
         · rcases G n 2772 with r6 | l6
           · exact L (E l3 r6) w5512 p29 p5483 rfl
           · rcases G n 2773 with r7 | l7
             · exact L (E l6 r7) w5490 p53 p5437 rfl
             · exact L (E l7 r5) w5538 p7 p5531 rfl
         · rcases G n 2775 with r6 | l6
           · exact L (E l5 r6) w5440 p107 p5333 rfl
           · rcases G n 2776 with r7 | l7
             · exact L (E l6 r7) w5538 p11 p5527 rfl
             · exact L (E l7 r4) w5472 p79 p5393 rfl
       · rcases G n 2780 with r5 | l5
         · rcases G n 2778 with r6 | l6
           · exact L (E l4 r6) w5512 p41 p5471 rfl
           · rcases G n 2779 with r7 | l7
             · exact L (E l6 r7) w5538 p17 p5521 rfl
             · exact L (E l7 r5) w5544 p13 p5531 rfl
         · rcases G n 2782 with r6 | l6
           · rcases G n 2781 with r7 | l7
             · exact L (E l5 r7) w5500 p59 p5441 rfl
             · exact L (E l7 r6) w5544 p17 p5527 rfl
           · rcases G n 2783 with r7 | l7
             · exact L (E l6 r7) w5520 p43 p5477 rfl
             · exact L (E l7 r2) w5504 p61 p5443 rfl
   · rcases G n 2796 with r3 | l3
     · rcases G n 2790 with r4 | l4
       · rcases G n 2787 with r5 | l5
         · rcases G n 2785 with r6 | l6
           · exact L (E l2 r6) w5562 p5 p5557 rfl
           · rcases G n 2786 with r7 | l7
             · exact L (E l6 r7) w5550 p19 p5531 rfl
             · exact L (E l7 r5) w5504 p67 p5437 rfl
         · rcases G n 2788 with r6 | l6
           · exact L (E l5 r6) w5568 p5 p5563 rfl
           · rcases G n 2789 with r7 | l7
             · exact L (E l6 r7) w5538 p37 p5501 rfl
             · exact L (E l7 r4) w5504 p73 p5431 rfl
       · rcases G n 2793 with r5 | l5
         · rcases G n 2791 with r6 | l6
           · exact L (E l4 r6) w5568 p11 p5557 rfl
           · rcases G n 2792 with r7 | l7
             · exact L (E l6 r7) w5550 p31 p5519 rfl
             · exact L (E l7 r5) w5512 p71 p5441 rfl
         · rcases G n 2794 with r6 | l6
           · exact L (E l5 r6) w5544 p41 p5503 rfl
           · rcases G n 2795 with r7 | l7
             · exact L (E l6 r7) w5580 p7 p5573 rfl
             · exact L (E l7 r3) w5488 p101 p5387 rfl
     · rcases G n 2802 with r4 | l4
       · rcases G n 2799 with r5 | l5
         · rcases G n 2797 with r6 | l6
           · exact L (E l3 r6) w5586 p5 p5581 rfl
           · rcases G n 2798 with r7 | l7
             · exact L (E l6 r7) w5562 p31 p5531 rfl
             · exact L (E l7 r5) w5488 p107 p5381 rfl
         · rcases G n 2800 with r6 | l6
           · exact L (E l5 r6) w5580 p17 p5563 rfl
           · rcases G n 2801 with r7 | l7
             · exact L (E l6 r7) w5586 p13 p5573 rfl
             · exact L (E l7 r4) w5504 p97 p5407 rfl
       · rcases G n 2805 with r5 | l5
         · rcases G n 2803 with r6 | l6
           · exact L (E l4 r6) w5586 p17 p5569 rfl
           · rcases G n 2804 with r7 | l7
             · exact L (E l6 r7) w5568 p37 p5531 rfl
             · exact L (E l7 r5) w5500 p107 p5393 rfl
         · rcases G n 2807 with r6 | l6
           · rcases G n 2806 with r7 | l7
             · exact L (E l5 r7) w5586 p23 p5563 rfl
             · exact L (E l7 r6) w5544 p67 p5477 rfl
           · rcases G n 2808 with r7 | l7
             · exact L (E l6 r7) w5500 p113 p5387 rfl
             · exact L (E l7 r0) w5586 p29 p5557 rfl

private lemma c28 (n : ℕ) (l0 : 2809 ≤ n) (r0 : n < 2909) : 0 < a n := by
 rcases G n 2859 with r1 | l1
 · rcases G n 2834 with r2 | l2
   · rcases G n 2821 with r3 | l3
     · rcases G n 2815 with r4 | l4
       · rcases G n 2812 with r5 | l5
         · rcases G n 2810 with r6 | l6
           · exact L (E l0 r6) w5550 p67 p5483 rfl
           · rcases G n 2811 with r7 | l7
             · exact L (E l6 r7) w5600 p19 p5581 rfl
             · exact L (E l7 r5) w5562 p59 p5503 rfl
         · rcases G n 2813 with r6 | l6
           · exact L (E l5 r6) w5562 p61 p5501 rfl
           · rcases G n 2814 with r7 | l7
             · exact L (E l6 r7) w5512 p113 p5399 rfl
             · exact L (E l7 r4) w5538 p89 p5449 rfl
       · rcases G n 2818 with r5 | l5
         · rcases G n 2816 with r6 | l6
           · exact L (E l4 r6) w5610 p19 p5591 rfl
           · rcases G n 2817 with r7 | l7
             · exact L (E l6 r7) w5600 p31 p5569 rfl
             · exact L (E l7 r5) w5628 p5 p5623 rfl
         · rcases G n 2819 with r6 | l6
           · exact L (E l5 r6) w5568 p67 p5501 rfl
           · rcases G n 2820 with r7 | l7
             · exact L (E l6 r7) w5600 p37 p5563 rfl
             · exact L (E l7 r3) w5610 p29 p5581 rfl
     · rcases G n 2827 with r4 | l4
       · rcases G n 2824 with r5 | l5
         · rcases G n 2822 with r6 | l6
           · exact L (E l3 r6) w5580 p61 p5519 rfl
           · rcases G n 2823 with r7 | l7
             · exact L (E l6 r7) w5600 p43 p5557 rfl
             · exact L (E l7 r5) w5586 p59 p5527 rfl
         · rcases G n 2825 with r6 | l6
           · exact L (E l5 r6) w5610 p37 p5573 rfl
           · rcases G n 2826 with r7 | l7
             · exact L (E l6 r7) w5500 p149 p5351 rfl
             · exact L (E l7 r4) w5610 p41 p5569 rfl
       · rcases G n 2830 with r5 | l5
         · rcases G n 2828 with r6 | l6
           · exact L (E l4 r6) w5586 p67 p5519 rfl
           · rcases G n 2829 with r7 | l7
             · exact L (E l6 r7) w5432 p223 p5209 rfl
             · exact L (E l7 r5) w5640 p17 p5623 rfl
         · rcases G n 2832 with r6 | l6
           · rcases G n 2831 with r7 | l7
             · exact L (E l5 r7) w5656 p3 p5653 rfl
             · exact L (E l7 r6) w5656 p5 p5651 rfl
           · rcases G n 2833 with r7 | l7
             · exact L (E l6 r7) w5616 p47 p5569 rfl
             · exact L (E l7 r2) w5628 p37 p5591 rfl
   · rcases G n 2846 with r3 | l3
     · rcases G n 2840 with r4 | l4
       · rcases G n 2837 with r5 | l5
         · rcases G n 2835 with r6 | l6
           · exact L (E l2 r6) w5500 p167 p5333 rfl
           · rcases G n 2836 with r7 | l7
             · exact L (E l6 r7) w5664 p5 p5659 rfl
             · exact L (E l7 r5) w5664 p7 p5657 rfl
         · rcases G n 2838 with r6 | l6
           · exact L (E l5 r6) w5656 p17 p5639 rfl
           · rcases G n 2839 with r7 | l7
             · exact L (E l6 r7) w5664 p11 p5653 rfl
             · exact L (E l7 r4) w5664 p13 p5651 rfl
       · rcases G n 2843 with r5 | l5
         · rcases G n 2841 with r6 | l6
           · exact L (E l4 r6) w5600 p79 p5521 rfl
           · rcases G n 2842 with r7 | l7
             · exact L (E l6 r7) w5670 p11 p5659 rfl
             · exact L (E l7 r5) w5676 p7 p5669 rfl
         · rcases G n 2844 with r6 | l6
           · exact L (E l5 r6) w5504 p181 p5323 rfl
           · rcases G n 2845 with r7 | l7
             · exact L (E l6 r7) w5670 p17 p5653 rfl
             · exact L (E l7 r3) w5670 p19 p5651 rfl
     · rcases G n 2852 with r4 | l4
       · rcases G n 2849 with r5 | l5
         · rcases G n 2847 with r6 | l6
           · exact L (E l3 r6) w5680 p11 p5669 rfl
           · rcases G n 2848 with r7 | l7
             · exact L (E l6 r7) w5688 p5 p5683 rfl
             · exact L (E l7 r5) w5676 p19 p5657 rfl
         · rcases G n 2850 with r6 | l6
           · exact L (E l5 r6) w5600 p97 p5503 rfl
           · rcases G n 2851 with r7 | l7
             · exact L (E l6 r7) w5696 p3 p5693 rfl
             · exact L (E l7 r4) w5670 p31 p5639 rfl
       · rcases G n 2855 with r5 | l5
         · rcases G n 2853 with r6 | l6
           · exact L (E l4 r6) w5696 p7 p5689 rfl
           · rcases G n 2854 with r7 | l7
             · exact L (E l6 r7) w5694 p11 p5683 rfl
             · exact L (E l7 r5) w5700 p7 p5693 rfl
         · rcases G n 2857 with r6 | l6
           · rcases G n 2856 with r7 | l7
             · exact L (E l5 r7) w5696 p13 p5683 rfl
             · exact L (E l7 r6) w5700 p11 p5689 rfl
           · rcases G n 2858 with r7 | l7
             · exact L (E l6 r7) w5676 p37 p5639 rfl
             · exact L (E l7 r1) w5684 p31 p5653 rfl
 · rcases G n 2884 with r2 | l2
   · rcases G n 2871 with r3 | l3
     · rcases G n 2865 with r4 | l4
       · rcases G n 2862 with r5 | l5
         · rcases G n 2860 with r6 | l6
           · exact L (E l1 r6) w5700 p17 p5683 rfl
           · rcases G n 2861 with r7 | l7
             · exact L (E l6 r7) w5688 p31 p5657 rfl
             · exact L (E l7 r5) w5684 p37 p5647 rfl
         · rcases G n 2863 with r6 | l6
           · exact L (E l5 r6) w5720 p3 p5717 rfl
           · rcases G n 2864 with r7 | l7
             · exact L (E l6 r7) w5688 p37 p5651 rfl
             · exact L (E l7 r4) w5684 p43 p5641 rfl
       · rcases G n 2868 with r5 | l5
         · rcases G n 2866 with r6 | l6
           · exact L (E l4 r6) w5688 p41 p5647 rfl
           · rcases G n 2867 with r7 | l7
             · exact L (E l6 r7) w5724 p7 p5717 rfl
             · exact L (E l7 r5) w5696 p37 p5659 rfl
         · rcases G n 2869 with r6 | l6
           · exact L (E l5 r6) w5712 p23 p5689 rfl
           · rcases G n 2870 with r7 | l7
             · exact L (E l6 r7) w5724 p13 p5711 rfl
             · exact L (E l7 r3) w5720 p19 p5701 rfl
     · rcases G n 2877 with r4 | l4
       · rcases G n 2874 with r5 | l5
         · rcases G n 2872 with r6 | l6
           · exact L (E l3 r6) w5712 p29 p5683 rfl
           · rcases G n 2873 with r7 | l7
             · exact L (E l6 r7) w5740 p3 p5737 rfl
             · exact L (E l7 r5) w5684 p61 p5623 rfl
         · rcases G n 2875 with r6 | l6
           · exact L (E l5 r6) w5742 p5 p5737 rfl
           · rcases G n 2876 with r7 | l7
             · exact L (E l6 r7) w5670 p79 p5591 rfl
             · exact L (E l7 r4) w5720 p31 p5689 rfl
       · rcases G n 2880 with r5 | l5
         · rcases G n 2878 with r6 | l6
           · exact L (E l4 r6) w5700 p53 p5647 rfl
           · rcases G n 2879 with r7 | l7
             · exact L (E l6 r7) w5724 p31 p5693 rfl
             · exact L (E l7 r5) w5720 p37 p5683 rfl
         · rcases G n 2882 with r6 | l6
           · rcases G n 2881 with r7 | l7
             · exact L (E l5 r7) w5700 p59 p5641 rfl
             · exact L (E l7 r6) w5700 p61 p5639 rfl
           · rcases G n 2883 with r7 | l7
             · exact L (E l6 r7) w5740 p23 p5717 rfl
             · exact L (E l7 r2) w5724 p41 p5683 rfl
   · rcases G n 2896 with r3 | l3
     · rcases G n 2890 with r4 | l4
       · rcases G n 2887 with r5 | l5
         · rcases G n 2885 with r6 | l6
           · exact L (E l2 r6) w5670 p97 p5573 rfl
           · rcases G n 2886 with r7 | l7
             · exact L (E l6 r7) w5740 p29 p5711 rfl
             · exact L (E l7 r5) w5760 p11 p5749 rfl
         · rcases G n 2888 with r6 | l6
           · exact L (E l5 r6) w5742 p31 p5711 rfl
           · rcases G n 2889 with r7 | l7
             · exact L (E l6 r7) w5504 p271 p5233 rfl
             · exact L (E l7 r4) w5760 p17 p5743 rfl
       · rcases G n 2893 with r5 | l5
         · rcases G n 2891 with r6 | l6
           · exact L (E l4 r6) w5760 p19 p5741 rfl
           · rcases G n 2892 with r7 | l7
             · exact L (E l6 r7) w5720 p61 p5659 rfl
             · exact L (E l7 r5) w5760 p23 p5737 rfl
         · rcases G n 2894 with r6 | l6
           · exact L (E l5 r6) w5712 p73 p5639 rfl
           · rcases G n 2895 with r7 | l7
             · exact L (E l6 r7) w5768 p19 p5749 rfl
             · exact L (E l7 r3) w5676 p113 p5563 rfl
     · rcases G n 2902 with r4 | l4
       · rcases G n 2899 with r5 | l5
         · rcases G n 2897 with r6 | l6
           · exact L (E l3 r6) w5724 p67 p5657 rfl
           · rcases G n 2898 with r7 | l7
             · exact L (E l6 r7) w5720 p73 p5647 rfl
             · exact L (E l7 r5) w5772 p23 p5749 rfl
         · rcases G n 2900 with r6 | l6
           · exact L (E l5 r6) w5724 p73 p5651 rfl
           · rcases G n 2901 with r7 | l7
             · exact L (E l6 r7) w5768 p31 p5737 rfl
             · exact L (E l7 r4) w5796 p5 p5791 rfl
       · rcases G n 2905 with r5 | l5
         · rcases G n 2903 with r6 | l6
           · exact L (E l4 r6) w5772 p31 p5741 rfl
           · rcases G n 2904 with r7 | l7
             · exact L (E l6 r7) w5656 p149 p5507 rfl
             · exact L (E l7 r5) w5778 p29 p5749 rfl
         · rcases G n 2907 with r6 | l6
           · rcases G n 2906 with r7 | l7
             · exact L (E l5 r7) w5796 p13 p5783 rfl
             · exact L (E l7 r6) w5780 p31 p5749 rfl
           · rcases G n 2908 with r7 | l7
             · exact L (E l6 r7) w5796 p17 p5779 rfl
             · exact L (E l7 r0) w5808 p7 p5801 rfl

private lemma c29 (n : ℕ) (l0 : 2909 ≤ n) (r0 : n < 3001) : 0 < a n := by
 rcases G n 2955 with r1 | l1
 · rcases G n 2932 with r2 | l2
   · rcases G n 2920 with r3 | l3
     · rcases G n 2914 with r4 | l4
       · rcases G n 2911 with r5 | l5
         · rcases G n 2910 with r6 | l6
           · exact L (E l0 r6) w5800 p17 p5783 rfl
           · exact L (E l6 r5) w5778 p41 p5737 rfl
         · rcases G n 2912 with r6 | l6
           · exact L (E l5 r6) w5814 p7 p5807 rfl
           · rcases G n 2913 with r7 | l7
             · exact L (E l6 r7) w5780 p43 p5737 rfl
             · exact L (E l7 r4) w5808 p17 p5791 rfl
       · rcases G n 2917 with r5 | l5
         · rcases G n 2915 with r6 | l6
           · exact L (E l4 r6) w5824 p3 p5821 rfl
           · rcases G n 2916 with r7 | l7
             · exact L (E l6 r7) w5740 p89 p5651 rfl
             · exact L (E l7 r5) w5760 p71 p5689 rfl
         · rcases G n 2918 with r6 | l6
           · exact L (E l5 r6) w5820 p13 p5807 rfl
           · rcases G n 2919 with r7 | l7
             · exact L (E l6 r7) w5824 p11 p5813 rfl
             · exact L (E l7 r3) w5832 p5 p5827 rfl
     · rcases G n 2926 with r4 | l4
       · rcases G n 2923 with r5 | l5
         · rcases G n 2921 with r6 | l6
           · exact L (E l3 r6) w5820 p19 p5801 rfl
           · rcases G n 2922 with r7 | l7
             · exact L (E l6 r7) w5824 p17 p5807 rfl
             · exact L (E l7 r5) w5832 p11 p5821 rfl
         · rcases G n 2924 with r6 | l6
           · exact L (E l5 r6) w5814 p31 p5783 rfl
           · rcases G n 2925 with r7 | l7
             · exact L (E l6 r7) w5824 p23 p5801 rfl
             · exact L (E l7 r4) w5820 p29 p5791 rfl
       · rcases G n 2929 with r5 | l5
         · rcases G n 2927 with r6 | l6
           · exact L (E l4 r6) w5832 p19 p5813 rfl
           · rcases G n 2928 with r7 | l7
             · exact L (E l6 r7) w5840 p13 p5827 rfl
             · exact L (E l7 r5) w5852 p3 p5849 rfl
         · rcases G n 2930 with r6 | l6
           · exact L (E l5 r6) w5850 p7 p5843 rfl
           · rcases G n 2931 with r7 | l7
             · exact L (E l6 r7) w5840 p19 p5821 rfl
             · exact L (E l7 r2) w5856 p5 p5851 rfl
   · rcases G n 2943 with r3 | l3
     · rcases G n 2937 with r4 | l4
       · rcases G n 2934 with r5 | l5
         · rcases G n 2933 with r6 | l6
           · exact L (E l2 r6) w5856 p7 p5849 rfl
           · exact L (E l6 r5) w5852 p13 p5839 rfl
         · rcases G n 2935 with r6 | l6
           · exact L (E l5 r6) w5808 p59 p5749 rfl
           · rcases G n 2936 with r7 | l7
             · exact L (E l6 r7) w5856 p13 p5843 rfl
             · exact L (E l7 r4) w5720 p151 p5569 rfl
       · rcases G n 2940 with r5 | l5
         · rcases G n 2938 with r6 | l6
           · exact L (E l4 r6) w5856 p17 p5839 rfl
           · rcases G n 2939 with r7 | l7
             · exact L (E l6 r7) w5808 p67 p5741 rfl
             · exact L (E l7 r5) w5780 p97 p5683 rfl
         · rcases G n 2941 with r6 | l6
           · exact L (E l5 r6) w5874 p5 p5869 rfl
           · rcases G n 2942 with r7 | l7
             · exact L (E l6 r7) w5874 p7 p5867 rfl
             · exact L (E l7 r3) w5852 p31 p5821 rfl
     · rcases G n 2949 with r4 | l4
       · rcases G n 2946 with r5 | l5
         · rcases G n 2944 with r6 | l6
           · exact L (E l3 r6) w5856 p29 p5827 rfl
           · rcases G n 2945 with r7 | l7
             · exact L (E l6 r7) w5874 p13 p5861 rfl
             · exact L (E l7 r5) w5800 p89 p5711 rfl
         · rcases G n 2947 with r6 | l6
           · exact L (E l5 r6) w5886 p5 p5881 rfl
           · rcases G n 2948 with r7 | l7
             · exact L (E l6 r7) w5886 p7 p5879 rfl
             · exact L (E l7 r4) w5888 p7 p5881 rfl
       · rcases G n 2952 with r5 | l5
         · rcases G n 2950 with r6 | l6
           · exact L (E l4 r6) w5874 p23 p5851 rfl
           · rcases G n 2951 with r7 | l7
             · exact L (E l6 r7) w5880 p19 p5861 rfl
             · exact L (E l7 r5) w5840 p61 p5779 rfl
         · rcases G n 2953 with r6 | l6
           · exact L (E l5 r6) w5900 p3 p5897 rfl
           · rcases G n 2954 with r7 | l7
             · exact L (E l6 r7) w5886 p19 p5867 rfl
             · exact L (E l7 r1) w5888 p19 p5869 rfl
 · rcases G n 2978 with r2 | l2
   · rcases G n 2966 with r3 | l3
     · rcases G n 2960 with r4 | l4
       · rcases G n 2957 with r5 | l5
         · rcases G n 2956 with r6 | l6
           · exact L (E l1 r6) w5880 p29 p5851 rfl
           · exact L (E l6 r5) w5904 p7 p5897 rfl
         · rcases G n 2958 with r6 | l6
           · exact L (E l5 r6) w5896 p17 p5879 rfl
           · rcases G n 2959 with r7 | l7
             · exact L (E l6 r7) w5886 p29 p5857 rfl
             · exact L (E l7 r4) w5880 p37 p5843 rfl
       · rcases G n 2963 with r5 | l5
         · rcases G n 2961 with r6 | l6
           · exact L (E l4 r6) w5900 p19 p5881 rfl
           · rcases G n 2962 with r7 | l7
             · exact L (E l6 r7) w5880 p41 p5839 rfl
             · exact L (E l7 r5) w5886 p37 p5849 rfl
         · rcases G n 2964 with r6 | l6
           · exact L (E l5 r6) w5896 p29 p5867 rfl
           · rcases G n 2965 with r7 | l7
             · exact L (E l6 r7) w5904 p23 p5881 rfl
             · exact L (E l7 r3) w5916 p13 p5903 rfl
     · rcases G n 2972 with r4 | l4
       · rcases G n 2969 with r5 | l5
         · rcases G n 2967 with r6 | l6
           · exact L (E l3 r6) w5900 p31 p5869 rfl
           · rcases G n 2968 with r7 | l7
             · exact L (E l6 r7) w5928 p5 p5923 rfl
             · exact L (E l7 r5) w5916 p19 p5897 rfl
         · rcases G n 2970 with r6 | l6
           · exact L (E l5 r6) w5920 p17 p5903 rfl
           · rcases G n 2971 with r7 | l7
             · exact L (E l6 r7) w5880 p59 p5821 rfl
             · exact L (E l7 r4) w5922 p19 p5903 rfl
       · rcases G n 2975 with r5 | l5
         · rcases G n 2973 with r6 | l6
           · exact L (E l4 r6) w5920 p23 p5897 rfl
           · rcases G n 2974 with r7 | l7
             · exact L (E l6 r7) w5886 p59 p5827 rfl
             · exact L (E l7 r5) w5904 p43 p5861 rfl
         · rcases G n 2976 with r6 | l6
           · exact L (E l5 r6) w5936 p13 p5923 rfl
           · rcases G n 2977 with r7 | l7
             · exact L (E l6 r7) w5904 p47 p5857 rfl
             · exact L (E l7 r2) w5940 p13 p5927 rfl
   · rcases G n 2989 with r3 | l3
     · rcases G n 2983 with r4 | l4
       · rcases G n 2980 with r5 | l5
         · rcases G n 2979 with r6 | l6
           · exact L (E l2 r6) w5888 p67 p5821 rfl
           · exact L (E l6 r5) w5940 p17 p5923 rfl
         · rcases G n 2981 with r6 | l6
           · exact L (E l5 r6) w5928 p31 p5897 rfl
           · rcases G n 2982 with r7 | l7
             · exact L (E l6 r7) w5920 p41 p5879 rfl
             · exact L (E l7 r4) w5922 p41 p5881 rfl
       · rcases G n 2986 with r5 | l5
         · rcases G n 2984 with r6 | l6
           · exact L (E l4 r6) w5952 p13 p5939 rfl
           · rcases G n 2985 with r7 | l7
             · exact L (E l6 r7) w5768 p199 p5569 rfl
             · exact L (E l7 r5) w5880 p89 p5791 rfl
         · rcases G n 2987 with r6 | l6
           · exact L (E l5 r6) w5832 p139 p5693 rfl
           · rcases G n 2988 with r7 | l7
             · exact L (E l6 r7) w5920 p53 p5867 rfl
             · exact L (E l7 r3) w5964 p11 p5953 rfl
     · rcases G n 2995 with r4 | l4
       · rcases G n 2992 with r5 | l5
         · rcases G n 2990 with r6 | l6
           · exact L (E l3 r6) w5940 p37 p5903 rfl
           · rcases G n 2991 with r7 | l7
             · exact L (E l6 r7) w5920 p59 p5861 rfl
             · exact L (E l7 r5) w5952 p29 p5923 rfl
         · rcases G n 2993 with r6 | l6
           · exact L (E l5 r6) w5940 p43 p5897 rfl
           · rcases G n 2994 with r7 | l7
             · exact L (E l6 r7) w5896 p89 p5807 rfl
             · exact L (E l7 r4) w5984 p3 p5981 rfl
       · rcases G n 2998 with r5 | l5
         · rcases G n 2996 with r6 | l6
           · exact L (E l4 r6) w5928 p61 p5867 rfl
           · rcases G n 2997 with r7 | l7
             · exact L (E l6 r7) w5920 p71 p5849 rfl
             · exact L (E l7 r5) w5922 p71 p5851 rfl
         · rcases G n 2999 with r6 | l6
           · exact L (E l5 r6) w5928 p67 p5861 rfl
           · rcases G n 3000 with r7 | l7
             · exact L (E l6 r7) w5992 p5 p5987 rfl
             · exact L (E l7 r0) w5976 p23 p5953 rfl

theorem OMA.solution : OMA.R_oeis_a209315_R1.H1 := by
 intro n hn1 hn2
 have l0 : 9 ≤ n := hn1
 have r0 : n < 3001 := Nat.lt_succ_of_le hn2
 rcases G n 1509 with r1 | l1
 · rcases G n 709 with r2 | l2
   · rcases G n 309 with r3 | l3
     · rcases G n 109 with r4 | l4
       · exact c0 n l0 r4
       · rcases G n 209 with r5 | l5
         · exact c1 n l4 r5
         · exact c2 n l5 r3
     · rcases G n 509 with r4 | l4
       · rcases G n 409 with r5 | l5
         · exact c3 n l3 r5
         · exact c4 n l5 r4
       · rcases G n 609 with r5 | l5
         · exact c5 n l4 r5
         · exact c6 n l5 r2
   · rcases G n 1109 with r3 | l3
     · rcases G n 909 with r4 | l4
       · rcases G n 809 with r5 | l5
         · exact c7 n l2 r5
         · exact c8 n l5 r4
       · rcases G n 1009 with r5 | l5
         · exact c9 n l4 r5
         · exact c10 n l5 r3
     · rcases G n 1309 with r4 | l4
       · rcases G n 1209 with r5 | l5
         · exact c11 n l3 r5
         · exact c12 n l5 r4
       · rcases G n 1409 with r5 | l5
         · exact c13 n l4 r5
         · exact c14 n l5 r1
 · rcases G n 2209 with r2 | l2
   · rcases G n 1809 with r3 | l3
     · rcases G n 1609 with r4 | l4
       · exact c15 n l1 r4
       · rcases G n 1709 with r5 | l5
         · exact c16 n l4 r5
         · exact c17 n l5 r3
     · rcases G n 2009 with r4 | l4
       · rcases G n 1909 with r5 | l5
         · exact c18 n l3 r5
         · exact c19 n l5 r4
       · rcases G n 2109 with r5 | l5
         · exact c20 n l4 r5
         · exact c21 n l5 r2
   · rcases G n 2609 with r3 | l3
     · rcases G n 2409 with r4 | l4
       · rcases G n 2309 with r5 | l5
         · exact c22 n l2 r5
         · exact c23 n l5 r4
       · rcases G n 2509 with r5 | l5
         · exact c24 n l4 r5
         · exact c25 n l5 r3
     · rcases G n 2809 with r4 | l4
       · rcases G n 2709 with r5 | l5
         · exact c26 n l3 r5
         · exact c27 n l5 r4
       · rcases G n 2909 with r5 | l5
         · exact c28 n l4 r5
         · exact c29 n l5 r0
