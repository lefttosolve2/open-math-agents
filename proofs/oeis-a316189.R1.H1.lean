import OMAReductions.R_oeis_a316189_R1

/-! A316189 finite lower bound. Credit: @dkkn96. Michel Lagneau proposed the
decimal value. @max-otc formalized the statement and @AndrewG179 reduced it
to finite inequalities. @sarrazola and @i-kacba computed partial sums (desk
notes 462348 and 555985). @diptobiswas proved a tighter enclosure of the full
series by rigorous computation (622392). This file formalizes H1 in Lean.
Each packed record encodes an even index gap
and two Lucas generators for the quadratic prime pair. -/


namespace A316189Prime

/-- Base-32 modular exponentiation. Each step uses natural powers with exponents at most 32. -/
def powLoop (modulus : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel+1, e, a, acc =>
    if e = 0 then acc else
      powLoop modulus fuel (e/32) (a^32 % modulus) (acc * a^(e%32) % modulus)

def powMod (modulus a e : Nat) := powLoop modulus 5 e a 1

private theorem loop_cast (m fuel e a acc : Nat) (he : e < 32 ^ fuel) :
    (powLoop m fuel e a acc : ZMod m) = (acc : ZMod m) * (a : ZMod m)^e := by
  induction fuel generalizing e a acc with
  | zero =>
    have : e=0 := by simpa using he
    simp [powLoop, this]
  | succ k ih =>
    rw [powLoop]
    split
    next h => simp [h]
    next =>
      have he' : e/32 < 32^k := by rw [pow_succ] at he; omega
      rw [ih _ _ _ he']
      simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ← pow_mul, mul_assoc,
        ← pow_add, Nat.mod_add_div]

private theorem powMod_cast (m a e : Nat) (h : e < 2^25) :
    (powMod m a e : ZMod m) = (a : ZMod m)^e := by
  simpa [powMod] using loop_cast m 5 e a 1 (by exact h)

private def bounds (p : Nat) : Nat :=
  if p < 4 then 1 else if p < 16 then 3 else if p < 256 then 15
  else if p < 65536 then 255 else 4700

private def smallPrime (p : Nat) : Bool :=
  let b := bounds p
  2 ≤ p && p < (b+1)^2 && Nat.gcd p (Nat.factorial b) == 1

private theorem smallPrime_sound {p : Nat} (h : smallPrime p) : p.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hp, hs⟩, hg⟩ := h
  apply Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro d hd hds hdp
  have hb : d ≤ bounds p := by have := Nat.sqrt_lt'.mpr hs; omega
  have hf := Nat.dvd_factorial (Nat.zero_lt_of_lt hd) hb
  have hone := Nat.dvd_gcd hdp hf
  rw [hg, Nat.dvd_one] at hone
  omega

/-- The factor list gives all prime factors of x, with multiplicity. -/
def verifyWith (x g : Nat) (f : List Nat) : Bool :=
  let n := x^2+1
  let y := powMod n g x
  0 < x && x < 2^25 && f.prod == x && powMod n y x == 1 &&
    f.eraseDups.all (fun p => smallPrime p && (powMod n y (x/p) % n != 1 % n))

theorem verifyWith_sound {x g : Nat} {f : List Nat} (h : verifyWith x g f = true) :
    (x^2+1).Prime := by
  let n := x^2+1
  let y := powMod n g x
  change (((decide (0 < x) && decide (x < 2^25) && (f.prod == x)) && (powMod n y x == 1)) &&
    f.eraseDups.all _) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_eraseDups, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨_, hbound⟩, hf⟩, hfull⟩, hparts⟩ := h
  change n.Prime
  apply lucas_primality n (g : ZMod n)
  · have eq := congrArg (fun t : Nat => (t : ZMod n)) hfull
    rw [powMod_cast _ _ _ hbound, show (y : ZMod n) = (g : ZMod n)^x from
      powMod_cast _ _ _ hbound, ← pow_mul] at eq
    simpa [n, pow_two] using eq
  · intro p hp hd
    have d : p ∣ x := hp.dvd_of_dvd_pow (by simpa [n] using hd : p ∣ x^2)
    obtain ⟨t, htf, hpt⟩ := (Prime.dvd_prod_iff hp.prime).mp (hf.symm ▸ d)
    have ht := hparts t htf
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (smallPrime_sound ht.1)).mp hpt
    intro heq
    apply ht.2
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    rw [Nat.cast_one, powMod_cast _ _ _ ((Nat.div_le_self x p).trans_lt hbound),
      show (y : ZMod n) = (g : ZMod n)^x from powMod_cast _ _ _ hbound, ← pow_mul]
    simpa [n, pow_two, Nat.mul_div_assoc _ d] using heq

private def factorGroup0 (x : Nat) : Nat :=
  (if Nat.gcd x 17017 == 1 then (if Nat.gcd x 437 == 1 then (if Nat.gcd x 29 == 1 then 31 else 29) else (if Nat.gcd x 19 == 1 then 23 else 19)) else (if Nat.gcd x 77 == 1 then (if Nat.gcd x 13 == 1 then 17 else 13) else (if Nat.gcd x 7 == 1 then 11 else 7)))

private def factorGroup1 (x : Nat) : Nat :=
  (if Nat.gcd x 3065857 == 1 then (if Nat.gcd x 3127 == 1 then (if Nat.gcd x 61 == 1 then 67 else 61) else (if Nat.gcd x 53 == 1 then 59 else 53)) else (if Nat.gcd x 1517 == 1 then (if Nat.gcd x 43 == 1 then 47 else 43) else (if Nat.gcd x 37 == 1 then 41 else 37)))

private def factorGroup2 (x : Nat) : Nat :=
  (if Nat.gcd x 33984931 == 1 then (if Nat.gcd x 8633 == 1 then (if Nat.gcd x 101 == 1 then 103 else 101) else (if Nat.gcd x 89 == 1 then 97 else 89)) else (if Nat.gcd x 5183 == 1 then (if Nat.gcd x 79 == 1 then 83 else 79) else (if Nat.gcd x 71 == 1 then 73 else 71)))

private def factorGroup3 (x : Nat) : Nat :=
  (if Nat.gcd x 167375713 == 1 then (if Nat.gcd x 17947 == 1 then (if Nat.gcd x 139 == 1 then 149 else 139) else (if Nat.gcd x 131 == 1 then 137 else 131)) else (if Nat.gcd x 11663 == 1 then (if Nat.gcd x 113 == 1 then 127 else 113) else (if Nat.gcd x 107 == 1 then 109 else 107)))

private def factorGroup4 (x : Nat) : Nat :=
  (if Nat.gcd x 645328247 == 1 then (if Nat.gcd x 30967 == 1 then (if Nat.gcd x 181 == 1 then 191 else 181) else (if Nat.gcd x 173 == 1 then 179 else 173)) else (if Nat.gcd x 23707 == 1 then (if Nat.gcd x 163 == 1 then 167 else 163) else (if Nat.gcd x 151 == 1 then 157 else 151)))

private def factorGroup5 (x : Nat) : Nat :=
  (if Nat.gcd x 1596463769 == 1 then (if Nat.gcd x 50621 == 1 then (if Nat.gcd x 229 == 1 then 233 else 229) else (if Nat.gcd x 223 == 1 then 227 else 223)) else (if Nat.gcd x 38021 == 1 then (if Nat.gcd x 199 == 1 then 211 else 199) else (if Nat.gcd x 193 == 1 then 197 else 193)))

private def factorGroup6 (x : Nat) : Nat :=
  (if Nat.gcd x 3715538693 == 1 then (if Nat.gcd x 70747 == 1 then (if Nat.gcd x 271 == 1 then 277 else 271) else (if Nat.gcd x 263 == 1 then 269 else 263)) else (if Nat.gcd x 57599 == 1 then (if Nat.gcd x 251 == 1 then 257 else 251) else (if Nat.gcd x 239 == 1 then 241 else 239)))

private def factorGroup7 (x : Nat) : Nat :=
  (if Nat.gcd x 7153173373 == 1 then (if Nat.gcd x 97343 == 1 then (if Nat.gcd x 317 == 1 then 331 else 317) else (if Nat.gcd x 311 == 1 then 313 else 311)) else (if Nat.gcd x 79523 == 1 then (if Nat.gcd x 293 == 1 then 307 else 293) else (if Nat.gcd x 281 == 1 then 283 else 281)))

private def factorGroup8 (x : Nat) : Nat :=
  (if Nat.gcd x 14406533983 == 1 then (if Nat.gcd x 131753 == 1 then (if Nat.gcd x 373 == 1 then 379 else 373) else (if Nat.gcd x 359 == 1 then 367 else 359)) else (if Nat.gcd x 116939 == 1 then (if Nat.gcd x 349 == 1 then 353 else 349) else (if Nat.gcd x 337 == 1 then 347 else 337)))

private def factorGroup9 (x : Nat) : Nat :=
  (if Nat.gcd x 23718283439 == 1 then (if Nat.gcd x 171371 == 1 then (if Nat.gcd x 421 == 1 then 431 else 421) else (if Nat.gcd x 409 == 1 then 419 else 409)) else (if Nat.gcd x 148987 == 1 then (if Nat.gcd x 397 == 1 then 401 else 397) else (if Nat.gcd x 383 == 1 then 389 else 383)))

private def factorGroup10 (x : Nat) : Nat :=
  (if Nat.gcd x 37809634909 == 1 then (if Nat.gcd x 210677 == 1 then (if Nat.gcd x 463 == 1 then 467 else 463) else (if Nat.gcd x 457 == 1 then 461 else 457)) else (if Nat.gcd x 190087 == 1 then (if Nat.gcd x 443 == 1 then 449 else 443) else (if Nat.gcd x 433 == 1 then 439 else 433)))

private def factorGroup11 (x : Nat) : Nat :=
  (if Nat.gcd x 57153984457 == 1 then (if Nat.gcd x 256027 == 1 then (if Nat.gcd x 521 == 1 then 523 else 521) else (if Nat.gcd x 503 == 1 then 509 else 503)) else (if Nat.gcd x 233273 == 1 then (if Nat.gcd x 491 == 1 then 499 else 491) else (if Nat.gcd x 479 == 1 then 487 else 479)))

private def factorGroup12 (x : Nat) : Nat :=
  (if Nat.gcd x 92800043857 == 1 then (if Nat.gcd x 324899 == 1 then (if Nat.gcd x 577 == 1 then 587 else 577) else (if Nat.gcd x 569 == 1 then 571 else 569)) else (if Nat.gcd x 295927 == 1 then (if Nat.gcd x 557 == 1 then 563 else 557) else (if Nat.gcd x 541 == 1 then 547 else 541)))

private def factorGroup13 (x : Nat) : Nat :=
  (if Nat.gcd x 129582000049 == 1 then (if Nat.gcd x 378221 == 1 then (if Nat.gcd x 619 == 1 then 631 else 619) else (if Nat.gcd x 613 == 1 then 617 else 613)) else (if Nat.gcd x 355207 == 1 then (if Nat.gcd x 601 == 1 then 607 else 601) else (if Nat.gcd x 593 == 1 then 599 else 593)))

private def factorGroup14 (x : Nat) : Nat :=
  (if Nat.gcd x 174135158033 == 1 then (if Nat.gcd x 435599 == 1 then (if Nat.gcd x 673 == 1 then 677 else 673) else (if Nat.gcd x 659 == 1 then 661 else 659)) else (if Nat.gcd x 412163 == 1 then (if Nat.gcd x 647 == 1 then 653 else 647) else (if Nat.gcd x 641 == 1 then 643 else 641)))

private def factorGroup15 (x : Nat) : Nat :=
  (if Nat.gcd x 234564888577 == 1 then (if Nat.gcd x 522713 == 1 then (if Nat.gcd x 733 == 1 then 739 else 733) else (if Nat.gcd x 719 == 1 then 727 else 719)) else (if Nat.gcd x 471953 == 1 then (if Nat.gcd x 701 == 1 then 709 else 701) else (if Nat.gcd x 683 == 1 then 691 else 683)))

private def factorGroup16 (x : Nat) : Nat :=
  (if Nat.gcd x 321446933461 == 1 then (if Nat.gcd x 594437 == 1 then (if Nat.gcd x 787 == 1 then 797 else 787) else (if Nat.gcd x 769 == 1 then 773 else 769)) else (if Nat.gcd x 557993 == 1 then (if Nat.gcd x 757 == 1 then 761 else 757) else (if Nat.gcd x 743 == 1 then 751 else 743)))

private def factorGroup17 (x : Nat) : Nat :=
  (if Nat.gcd x 443314940617 == 1 then (if Nat.gcd x 685583 == 1 then (if Nat.gcd x 839 == 1 then 853 else 839) else (if Nat.gcd x 827 == 1 then 829 else 827)) else (if Nat.gcd x 656099 == 1 then (if Nat.gcd x 821 == 1 then 823 else 821) else (if Nat.gcd x 809 == 1 then 811 else 809)))

private def factorGroup18 (x : Nat) : Nat :=
  (if Nat.gcd x 557165702713 == 1 then (if Nat.gcd x 777923 == 1 then (if Nat.gcd x 887 == 1 then 907 else 887) else (if Nat.gcd x 881 == 1 then 883 else 881)) else (if Nat.gcd x 736163 == 1 then (if Nat.gcd x 863 == 1 then 877 else 863) else (if Nat.gcd x 857 == 1 then 859 else 857)))

private def factorGroup19 (x : Nat) : Nat :=
  (if Nat.gcd x 728767829857 == 1 then (if Nat.gcd x 891127 == 1 then (if Nat.gcd x 953 == 1 then 967 else 953) else (if Nat.gcd x 941 == 1 then 947 else 941)) else (if Nat.gcd x 837209 == 1 then (if Nat.gcd x 929 == 1 then 937 else 929) else (if Nat.gcd x 911 == 1 then 919 else 911)))

private def factorGroup20 (x : Nat) : Nat :=
  (if Nat.gcd x 924146804051 == 1 then (if Nat.gcd x 1005973 == 1 then (if Nat.gcd x 1013 == 1 then 1019 else 1013) else (if Nat.gcd x 997 == 1 then 1009 else 997)) else (if Nat.gcd x 948667 == 1 then (if Nat.gcd x 983 == 1 then 991 else 983) else (if Nat.gcd x 971 == 1 then 977 else 971)))

private def factorGroup21 (x : Nat) : Nat :=
  (if Nat.gcd x 1129796633837 == 1 then (if Nat.gcd x 1102499 == 1 then (if Nat.gcd x 1061 == 1 then 1063 else 1061) else (if Nat.gcd x 1049 == 1 then 1051 else 1049)) else (if Nat.gcd x 1052651 == 1 then (if Nat.gcd x 1033 == 1 then 1039 else 1033) else (if Nat.gcd x 1021 == 1 then 1031 else 1021)))

private def factorGroup22 (x : Nat) : Nat :=
  (if Nat.gcd x 1385645583389 == 1 then (if Nat.gcd x 1209991 == 1 then (if Nat.gcd x 1109 == 1 then 1117 else 1109) else (if Nat.gcd x 1097 == 1 then 1103 else 1097)) else (if Nat.gcd x 1162003 == 1 then (if Nat.gcd x 1091 == 1 then 1093 else 1091) else (if Nat.gcd x 1069 == 1 then 1087 else 1069)))

private def factorGroup23 (x : Nat) : Nat :=
  (if Nat.gcd x 1682590099301 == 1 then (if Nat.gcd x 1361873 == 1 then (if Nat.gcd x 1181 == 1 then 1187 else 1181) else (if Nat.gcd x 1163 == 1 then 1171 else 1163)) else (if Nat.gcd x 1267867 == 1 then (if Nat.gcd x 1151 == 1 then 1153 else 1151) else (if Nat.gcd x 1123 == 1 then 1129 else 1123)))

private def factorGroup24 (x : Nat) : Nat :=
  (if Nat.gcd x 2115119115253 == 1 then (if Nat.gcd x 1503067 == 1 then (if Nat.gcd x 1231 == 1 then 1237 else 1231) else (if Nat.gcd x 1223 == 1 then 1229 else 1223)) else (if Nat.gcd x 1432793 == 1 then (if Nat.gcd x 1213 == 1 then 1217 else 1213) else (if Nat.gcd x 1193 == 1 then 1201 else 1193)))

private def factorGroup25 (x : Nat) : Nat :=
  (if Nat.gcd x 2568322817953 == 1 then (if Nat.gcd x 1653787 == 1 then (if Nat.gcd x 1291 == 1 then 1297 else 1291) else (if Nat.gcd x 1283 == 1 then 1289 else 1283)) else (if Nat.gcd x 1572491 == 1 then (if Nat.gcd x 1277 == 1 then 1279 else 1277) else (if Nat.gcd x 1249 == 1 then 1259 else 1249)))

private def factorGroup26 (x : Nat) : Nat :=
  (if Nat.gcd x 2922416393399 == 1 then (if Nat.gcd x 1752967 == 1 then (if Nat.gcd x 1361 == 1 then 1367 else 1361) else (if Nat.gcd x 1321 == 1 then 1327 else 1321)) else (if Nat.gcd x 1695203 == 1 then (if Nat.gcd x 1307 == 1 then 1319 else 1307) else (if Nat.gcd x 1301 == 1 then 1303 else 1301)))

private def factorGroup27 (x : Nat) : Nat :=
  (if Nat.gcd x 3737600880583 == 1 then (if Nat.gcd x 2030621 == 1 then (if Nat.gcd x 1429 == 1 then 1433 else 1429) else (if Nat.gcd x 1423 == 1 then 1427 else 1423)) else (if Nat.gcd x 1896113 == 1 then (if Nat.gcd x 1399 == 1 then 1409 else 1399) else (if Nat.gcd x 1373 == 1 then 1381 else 1373)))

private def factorGroup28 (x : Nat) : Nat :=
  (if Nat.gcd x 4389978080599 == 1 then (if Nat.gcd x 2146189 == 1 then (if Nat.gcd x 1481 == 1 then 1483 else 1481) else (if Nat.gcd x 1459 == 1 then 1471 else 1459)) else (if Nat.gcd x 2082233 == 1 then (if Nat.gcd x 1451 == 1 then 1453 else 1451) else (if Nat.gcd x 1439 == 1 then 1447 else 1439)))

private def factorGroup29 (x : Nat) : Nat :=
  (if Nat.gcd x 4955267533001 == 1 then (if Nat.gcd x 2301253 == 1 then (if Nat.gcd x 1531 == 1 then 1543 else 1531) else (if Nat.gcd x 1511 == 1 then 1523 else 1511)) else (if Nat.gcd x 2214143 == 1 then (if Nat.gcd x 1493 == 1 then 1499 else 1493) else (if Nat.gcd x 1487 == 1 then 1489 else 1487)))

private def factorGroup30 (x : Nat) : Nat :=
  (if Nat.gcd x 5876760407941 == 1 then (if Nat.gcd x 2480609 == 1 then (if Nat.gcd x 1583 == 1 then 1597 else 1583) else (if Nat.gcd x 1571 == 1 then 1579 else 1571)) else (if Nat.gcd x 2405597 == 1 then (if Nat.gcd x 1559 == 1 then 1567 else 1559) else (if Nat.gcd x 1549 == 1 then 1553 else 1549)))

private def factorGroup31 (x : Nat) : Nat :=
  (if Nat.gcd x 6677249744819 == 1 then (if Nat.gcd x 2624399 == 1 then (if Nat.gcd x 1627 == 1 then 1637 else 1627) else (if Nat.gcd x 1619 == 1 then 1621 else 1619)) else (if Nat.gcd x 2572807 == 1 then (if Nat.gcd x 1609 == 1 then 1613 else 1609) else (if Nat.gcd x 1601 == 1 then 1607 else 1601)))

private def factorGroup32 (x : Nat) : Nat :=
  (if Nat.gcd x 7666668658793 == 1 then (if Nat.gcd x 2873021 == 1 then (if Nat.gcd x 1699 == 1 then 1709 else 1699) else (if Nat.gcd x 1693 == 1 then 1697 else 1693)) else (if Nat.gcd x 2755591 == 1 then (if Nat.gcd x 1667 == 1 then 1669 else 1667) else (if Nat.gcd x 1657 == 1 then 1663 else 1657)))

private def factorGroup33 (x : Nat) : Nat :=
  (if Nat.gcd x 8946712499299 == 1 then (if Nat.gcd x 3062491 == 1 then (if Nat.gcd x 1759 == 1 then 1777 else 1759) else (if Nat.gcd x 1747 == 1 then 1753 else 1747)) else (if Nat.gcd x 2965283 == 1 then (if Nat.gcd x 1733 == 1 then 1741 else 1733) else (if Nat.gcd x 1721 == 1 then 1723 else 1721)))

private def factorGroup34 (x : Nat) : Nat :=
  (if Nat.gcd x 10265969013569 == 1 then (if Nat.gcd x 3301453 == 1 then (if Nat.gcd x 1831 == 1 then 1847 else 1831) else (if Nat.gcd x 1811 == 1 then 1823 else 1811)) else (if Nat.gcd x 3186221 == 1 then (if Nat.gcd x 1789 == 1 then 1801 else 1789) else (if Nat.gcd x 1783 == 1 then 1787 else 1783)))

private def factorGroup35 (x : Nat) : Nat :=
  (if Nat.gcd x 12175933176521 == 1 then (if Nat.gcd x 3526883 == 1 then (if Nat.gcd x 1889 == 1 then 1901 else 1889) else (if Nat.gcd x 1877 == 1 then 1879 else 1877)) else (if Nat.gcd x 3474487 == 1 then (if Nat.gcd x 1871 == 1 then 1873 else 1871) else (if Nat.gcd x 1861 == 1 then 1867 else 1861)))

private def factorGroup36 (x : Nat) : Nat :=
  (if Nat.gcd x 13616948372693 == 1 then (if Nat.gcd x 3802499 == 1 then (if Nat.gcd x 1973 == 1 then 1979 else 1973) else (if Nat.gcd x 1949 == 1 then 1951 else 1949)) else (if Nat.gcd x 3648091 == 1 then (if Nat.gcd x 1931 == 1 then 1933 else 1931) else (if Nat.gcd x 1907 == 1 then 1913 else 1907)))

private def factorGroup37 (x : Nat) : Nat :=
  (if Nat.gcd x 15808695152273 == 1 then (if Nat.gcd x 4028033 == 1 then (if Nat.gcd x 2017 == 1 then 2027 else 2017) else (if Nat.gcd x 2003 == 1 then 2011 else 2003)) else (if Nat.gcd x 3960091 == 1 then (if Nat.gcd x 1997 == 1 then 1999 else 1997) else (if Nat.gcd x 1987 == 1 then 1993 else 1987)))

private def factorGroup38 (x : Nat) : Nat :=
  (if Nat.gcd x 17522152272409 == 1 then (if Nat.gcd x 4305589 == 1 then (if Nat.gcd x 2083 == 1 then 2087 else 2083) else (if Nat.gcd x 2069 == 1 then 2081 else 2069)) else (if Nat.gcd x 4137131 == 1 then (if Nat.gcd x 2053 == 1 then 2063 else 2053) else (if Nat.gcd x 2029 == 1 then 2039 else 2029)))

private def factorGroup39 (x : Nat) : Nat :=
  (if Nat.gcd x 19558638012373 == 1 then (if Nat.gcd x 4536899 == 1 then (if Nat.gcd x 2137 == 1 then 2141 else 2137) else (if Nat.gcd x 2129 == 1 then 2131 else 2129)) else (if Nat.gcd x 4384811 == 1 then (if Nat.gcd x 2111 == 1 then 2113 else 2111) else (if Nat.gcd x 2089 == 1 then 2099 else 2089)))

private def factorGroup40 (x : Nat) : Nat :=
  (if Nat.gcd x 21725921098901 == 1 then (if Nat.gcd x 4862021 == 1 then (if Nat.gcd x 2213 == 1 then 2221 else 2213) else (if Nat.gcd x 2203 == 1 then 2207 else 2203)) else (if Nat.gcd x 4613879 == 1 then (if Nat.gcd x 2161 == 1 then 2179 else 2161) else (if Nat.gcd x 2143 == 1 then 2153 else 2143)))

private def factorGroup41 (x : Nat) : Nat :=
  (if Nat.gcd x 25288603446499 == 1 then (if Nat.gcd x 5143823 == 1 then (if Nat.gcd x 2273 == 1 then 2281 else 2273) else (if Nat.gcd x 2267 == 1 then 2269 else 2267)) else (if Nat.gcd x 5008643 == 1 then (if Nat.gcd x 2243 == 1 then 2251 else 2243) else (if Nat.gcd x 2237 == 1 then 2239 else 2237)))

private def factorGroup42 (x : Nat) : Nat :=
  (if Nat.gcd x 27813468255343 == 1 then (if Nat.gcd x 5391563 == 1 then (if Nat.gcd x 2339 == 1 then 2341 else 2339) else (if Nat.gcd x 2311 == 1 then 2333 else 2311)) else (if Nat.gcd x 5244091 == 1 then (if Nat.gcd x 2297 == 1 then 2309 else 2297) else (if Nat.gcd x 2287 == 1 then 2293 else 2287)))

private def factorGroup43 (x : Nat) : Nat :=
  (if Nat.gcd x 30835916091259 == 1 then (if Nat.gcd x 5659637 == 1 then (if Nat.gcd x 2383 == 1 then 2389 else 2383) else (if Nat.gcd x 2377 == 1 then 2381 else 2377)) else (if Nat.gcd x 5517797 == 1 then (if Nat.gcd x 2357 == 1 then 2371 else 2357) else (if Nat.gcd x 2347 == 1 then 2351 else 2347)))

private def factorGroup44 (x : Nat) : Nat :=
  (if Nat.gcd x 33453904081309 == 1 then (if Nat.gcd x 5904851 == 1 then (if Nat.gcd x 2441 == 1 then 2447 else 2441) else (if Nat.gcd x 2423 == 1 then 2437 else 2423)) else (if Nat.gcd x 5740807 == 1 then (if Nat.gcd x 2411 == 1 then 2417 else 2411) else (if Nat.gcd x 2393 == 1 then 2399 else 2393)))

private def factorGroup45 (x : Nat) : Nat :=
  (if Nat.gcd x 37160179330213 == 1 then (if Nat.gcd x 6310063 == 1 then (if Nat.gcd x 2531 == 1 then 2539 else 2531) else (if Nat.gcd x 2503 == 1 then 2521 else 2503)) else (if Nat.gcd x 6066353 == 1 then (if Nat.gcd x 2473 == 1 then 2477 else 2473) else (if Nat.gcd x 2459 == 1 then 2467 else 2459)))

private def factorGroup46 (x : Nat) : Nat :=
  (if Nat.gcd x 42282181125049 == 1 then (if Nat.gcd x 6682189 == 1 then (if Nat.gcd x 2593 == 1 then 2609 else 2593) else (if Nat.gcd x 2579 == 1 then 2591 else 2579)) else (if Nat.gcd x 6482107 == 1 then (if Nat.gcd x 2551 == 1 then 2557 else 2551) else (if Nat.gcd x 2543 == 1 then 2549 else 2543)))

private def factorGroup47 (x : Nat) : Nat :=
  (if Nat.gcd x 47805244528507 == 1 then (if Nat.gcd x 7064963 == 1 then (if Nat.gcd x 2663 == 1 then 2671 else 2663) else (if Nat.gcd x 2657 == 1 then 2659 else 2657)) else (if Nat.gcd x 6859157 == 1 then (if Nat.gcd x 2633 == 1 then 2647 else 2633) else (if Nat.gcd x 2617 == 1 then 2621 else 2617)))

private def factorGroup48 (x : Nat) : Nat :=
  (if Nat.gcd x 51895238535113 == 1 then (if Nat.gcd x 7268407 == 1 then (if Nat.gcd x 2707 == 1 then 2711 else 2707) else (if Nat.gcd x 2693 == 1 then 2699 else 2693)) else (if Nat.gcd x 7182391 == 1 then (if Nat.gcd x 2687 == 1 then 2689 else 2687) else (if Nat.gcd x 2677 == 1 then 2683 else 2677)))

private def factorGroup49 (x : Nat) : Nat :=
  (if Nat.gcd x 54977405049653 == 1 then (if Nat.gcd x 7535009 == 1 then (if Nat.gcd x 2753 == 1 then 2767 else 2753) else (if Nat.gcd x 2741 == 1 then 2749 else 2741)) else (if Nat.gcd x 7376647 == 1 then (if Nat.gcd x 2729 == 1 then 2731 else 2729) else (if Nat.gcd x 2713 == 1 then 2719 else 2713)))

private def factorGroup50 (x : Nat) : Nat :=
  (if Nat.gcd x 60461190855631 == 1 then (if Nat.gcd x 7851203 == 1 then (if Nat.gcd x 2819 == 1 then 2833 else 2819) else (if Nat.gcd x 2801 == 1 then 2803 else 2801)) else (if Nat.gcd x 7745053 == 1 then (if Nat.gcd x 2791 == 1 then 2797 else 2791) else (if Nat.gcd x 2777 == 1 then 2789 else 2777)))

private def factorGroup51 (x : Nat) : Nat :=
  (if Nat.gcd x 65696714831437 == 1 then (if Nat.gcd x 8236819 == 1 then (if Nat.gcd x 2887 == 1 then 2897 else 2887) else (if Nat.gcd x 2861 == 1 then 2879 else 2861)) else (if Nat.gcd x 8065591 == 1 then (if Nat.gcd x 2851 == 1 then 2857 else 2851) else (if Nat.gcd x 2837 == 1 then 2843 else 2837)))

private def factorGroup52 (x : Nat) : Nat :=
  (if Nat.gcd x 72102431170793 == 1 then (if Nat.gcd x 8678867 == 1 then (if Nat.gcd x 2957 == 1 then 2963 else 2957) else (if Nat.gcd x 2939 == 1 then 2953 else 2939)) else (if Nat.gcd x 8444827 == 1 then (if Nat.gcd x 2917 == 1 then 2927 else 2917) else (if Nat.gcd x 2903 == 1 then 2909 else 2903)))

private def factorGroup53 (x : Nat) : Nat :=
  (if Nat.gcd x 79388082179101 == 1 then (if Nat.gcd x 9090209 == 1 then (if Nat.gcd x 3023 == 1 then 3037 else 3023) else (if Nat.gcd x 3011 == 1 then 3019 else 3011)) else (if Nat.gcd x 8820899 == 1 then (if Nat.gcd x 2999 == 1 then 3001 else 2999) else (if Nat.gcd x 2969 == 1 then 2971 else 2969)))

private def factorGroup54 (x : Nat) : Nat :=
  (if Nat.gcd x 87046427156783 == 1 then (if Nat.gcd x 9492557 == 1 then (if Nat.gcd x 3089 == 1 then 3109 else 3089) else (if Nat.gcd x 3079 == 1 then 3083 else 3079)) else (if Nat.gcd x 9272009 == 1 then (if Nat.gcd x 3061 == 1 then 3067 else 3061) else (if Nat.gcd x 3041 == 1 then 3049 else 3041)))

private def factorGroup55 (x : Nat) : Nat :=
  (if Nat.gcd x 96587928964069 == 1 then (if Nat.gcd x 10036223 == 1 then (if Nat.gcd x 3181 == 1 then 3187 else 3181) else (if Nat.gcd x 3167 == 1 then 3169 else 3167)) else (if Nat.gcd x 9734399 == 1 then (if Nat.gcd x 3137 == 1 then 3163 else 3137) else (if Nat.gcd x 3119 == 1 then 3121 else 3119)))

private def factorGroup56 (x : Nat) : Nat :=
  (if Nat.gcd x 105512647611869 == 1 then (if Nat.gcd x 10400609 == 1 then (if Nat.gcd x 3251 == 1 then 3253 else 3251) else (if Nat.gcd x 3221 == 1 then 3229 else 3221)) else (if Nat.gcd x 10220773 == 1 then (if Nat.gcd x 3209 == 1 then 3217 else 3209) else (if Nat.gcd x 3191 == 1 then 3203 else 3191)))

private def factorGroup57 (x : Nat) : Nat :=
  (if Nat.gcd x 114542057155327 == 1 then (if Nat.gcd x 10916407 == 1 then (if Nat.gcd x 3313 == 1 then 3319 else 3313) else (if Nat.gcd x 3301 == 1 then 3307 else 3301)) else (if Nat.gcd x 10614563 == 1 then (if Nat.gcd x 3271 == 1 then 3299 else 3271) else (if Nat.gcd x 3257 == 1 then 3259 else 3257)))

private def factorGroup58 (x : Nat) : Nat :=
  (if Nat.gcd x 123184239233311 == 1 then (if Nat.gcd x 11242573 == 1 then (if Nat.gcd x 3361 == 1 then 3371 else 3361) else (if Nat.gcd x 3347 == 1 then 3359 else 3347)) else (if Nat.gcd x 11062267 == 1 then (if Nat.gcd x 3331 == 1 then 3343 else 3331) else (if Nat.gcd x 3323 == 1 then 3329 else 3323)))

private def factorGroup59 (x : Nat) : Nat :=
  (if Nat.gcd x 132065029701289 == 1 then (if Nat.gcd x 11716829 == 1 then (if Nat.gcd x 3449 == 1 then 3457 else 3449) else (if Nat.gcd x 3413 == 1 then 3433 else 3413)) else (if Nat.gcd x 11431097 == 1 then (if Nat.gcd x 3391 == 1 then 3407 else 3391) else (if Nat.gcd x 3373 == 1 then 3389 else 3373)))

private def factorGroup60 (x : Nat) : Nat :=
  (if Nat.gcd x 144149198626189 == 1 then (if Nat.gcd x 12215009 == 1 then (if Nat.gcd x 3511 == 1 then 3517 else 3511) else (if Nat.gcd x 3491 == 1 then 3499 else 3491)) else (if Nat.gcd x 11985443 == 1 then (if Nat.gcd x 3467 == 1 then 3469 else 3467) else (if Nat.gcd x 3461 == 1 then 3463 else 3461)))

private def factorGroup61 (x : Nat) : Nat :=
  (if Nat.gcd x 155625700075721 == 1 then (if Nat.gcd x 12559927 == 1 then (if Nat.gcd x 3557 == 1 then 3559 else 3557) else (if Nat.gcd x 3541 == 1 then 3547 else 3541)) else (if Nat.gcd x 12446783 == 1 then (if Nat.gcd x 3533 == 1 then 3539 else 3533) else (if Nat.gcd x 3527 == 1 then 3529 else 3527)))

private def factorGroup62 (x : Nat) : Nat :=
  (if Nat.gcd x 164625913015969 == 1 then (if Nat.gcd x 13032091 == 1 then (if Nat.gcd x 3617 == 1 then 3623 else 3617) else (if Nat.gcd x 3607 == 1 then 3613 else 3607)) else (if Nat.gcd x 12787751 == 1 then (if Nat.gcd x 3583 == 1 then 3593 else 3583) else (if Nat.gcd x 3571 == 1 then 3581 else 3571)))

private def factorGroup63 (x : Nat) : Nat :=
  (if Nat.gcd x 176031800345939 == 1 then (if Nat.gcd x 13483583 == 1 then (if Nat.gcd x 3677 == 1 then 3691 else 3677) else (if Nat.gcd x 3671 == 1 then 3673 else 3671)) else (if Nat.gcd x 13205947 == 1 then (if Nat.gcd x 3643 == 1 then 3659 else 3643) else (if Nat.gcd x 3631 == 1 then 3637 else 3631)))

private def factorGroup64 (x : Nat) : Nat :=
  (if Nat.gcd x 188734609703287 == 1 then (if Nat.gcd x 13912891 == 1 then (if Nat.gcd x 3739 == 1 then 3761 else 3739) else (if Nat.gcd x 3727 == 1 then 3733 else 3727)) else (if Nat.gcd x 13682597 == 1 then (if Nat.gcd x 3709 == 1 then 3719 else 3709) else (if Nat.gcd x 3697 == 1 then 3701 else 3697)))

private def factorGroup65 (x : Nat) : Nat :=
  (if Nat.gcd x 203508002832781 == 1 then (if Nat.gcd x 14439991 == 1 then (if Nat.gcd x 3821 == 1 then 3823 else 3821) else (if Nat.gcd x 3797 == 1 then 3803 else 3797)) else (if Nat.gcd x 14197823 == 1 then (if Nat.gcd x 3779 == 1 then 3793 else 3779) else (if Nat.gcd x 3767 == 1 then 3769 else 3767)))

private def factorGroup66 (x : Nat) : Nat :=
  (if Nat.gcd x 218793055419553 == 1 then (if Nat.gcd x 14976851 == 1 then (if Nat.gcd x 3881 == 1 then 3889 else 3881) else (if Nat.gcd x 3863 == 1 then 3877 else 3863)) else (if Nat.gcd x 14745551 == 1 then (if Nat.gcd x 3851 == 1 then 3853 else 3851) else (if Nat.gcd x 3833 == 1 then 3847 else 3833)))

private def factorGroup67 (x : Nat) : Nat :=
  (if Nat.gcd x 234563299590271 == 1 then (if Nat.gcd x 15413467 == 1 then (if Nat.gcd x 3931 == 1 then 3943 else 3931) else (if Nat.gcd x 3923 == 1 then 3929 else 3923)) else (if Nat.gcd x 15280277 == 1 then (if Nat.gcd x 3917 == 1 then 3919 else 3917) else (if Nat.gcd x 3907 == 1 then 3911 else 3907)))

private def factorGroup68 (x : Nat) : Nat :=
  (if Nat.gcd x 249897501804761 == 1 then (if Nat.gcd x 16040021 == 1 then (if Nat.gcd x 4013 == 1 then 4019 else 4013) else (if Nat.gcd x 4003 == 1 then 4007 else 4003)) else (if Nat.gcd x 15657749 == 1 then (if Nat.gcd x 3989 == 1 then 4001 else 3989) else (if Nat.gcd x 3947 == 1 then 3967 else 3947)))

private def factorGroup69 (x : Nat) : Nat :=
  (if Nat.gcd x 265598564024933 == 1 then (if Nat.gcd x 16524161 == 1 then (if Nat.gcd x 4079 == 1 then 4091 else 4079) else (if Nat.gcd x 4057 == 1 then 4073 else 4057)) else (if Nat.gcd x 16192567 == 1 then (if Nat.gcd x 4049 == 1 then 4051 else 4049) else (if Nat.gcd x 4021 == 1 then 4027 else 4021)))

private def factorGroup70 (x : Nat) : Nat :=
  (if Nat.gcd x 284643721351079 == 1 then (if Nat.gcd x 17065157 == 1 then (if Nat.gcd x 4139 == 1 then 4153 else 4139) else (if Nat.gcd x 4129 == 1 then 4133 else 4129)) else (if Nat.gcd x 16777207 == 1 then (if Nat.gcd x 4111 == 1 then 4127 else 4111) else (if Nat.gcd x 4093 == 1 then 4099 else 4093)))

private def factorGroup71 (x : Nat) : Nat :=
  (if Nat.gcd x 303379409492651 == 1 then (if Nat.gcd x 17757787 == 1 then (if Nat.gcd x 4219 == 1 then 4229 else 4219) else (if Nat.gcd x 4211 == 1 then 4217 else 4211)) else (if Nat.gcd x 17288963 == 1 then (if Nat.gcd x 4177 == 1 then 4201 else 4177) else (if Nat.gcd x 4157 == 1 then 4159 else 4157)))

private def factorGroup72 (x : Nat) : Nat :=
  (if Nat.gcd x 323802138213409 == 1 then (if Nat.gcd x 18147599 == 1 then (if Nat.gcd x 4271 == 1 then 4273 else 4271) else (if Nat.gcd x 4259 == 1 then 4261 else 4259)) else (if Nat.gcd x 17943671 == 1 then (if Nat.gcd x 4243 == 1 then 4253 else 4243) else (if Nat.gcd x 4231 == 1 then 4241 else 4231)))

private def factorGroup73 (x : Nat) : Nat :=
  (if Nat.gcd x 341551635695653 == 1 then (if Nat.gcd x 18818243 == 1 then (if Nat.gcd x 4349 == 1 then 4357 else 4349) else (if Nat.gcd x 4337 == 1 then 4339 else 4337)) else (if Nat.gcd x 18369787 == 1 then (if Nat.gcd x 4297 == 1 then 4327 else 4297) else (if Nat.gcd x 4283 == 1 then 4289 else 4283)))

private def factorGroup74 (x : Nat) : Nat :=
  (if Nat.gcd x 368370287516573 == 1 then (if Nat.gcd x 19492189 == 1 then (if Nat.gcd x 4423 == 1 then 4441 else 4423) else (if Nat.gcd x 4409 == 1 then 4421 else 4409)) else (if Nat.gcd x 19079399 == 1 then (if Nat.gcd x 4391 == 1 then 4397 else 4391) else (if Nat.gcd x 4363 == 1 then 4373 else 4363)))

private def factorGroup75 (x : Nat) : Nat :=
  (if Nat.gcd x 393726135942827 == 1 then (if Nat.gcd x 20088323 == 1 then (if Nat.gcd x 4493 == 1 then 4507 else 4493) else (if Nat.gcd x 4481 == 1 then 4483 else 4481)) else (if Nat.gcd x 19793597 == 1 then (if Nat.gcd x 4457 == 1 then 4463 else 4457) else (if Nat.gcd x 4447 == 1 then 4451 else 4447)))

private def factorGroup76 (x : Nat) : Nat :=
  (if Nat.gcd x 416662440360577 == 1 then (if Nat.gcd x 20684303 == 1 then (if Nat.gcd x 4561 == 1 then 4567 else 4561) else (if Nat.gcd x 4547 == 1 then 4549 else 4547)) else (if Nat.gcd x 20385221 == 1 then (if Nat.gcd x 4519 == 1 then 4523 else 4519) else (if Nat.gcd x 4513 == 1 then 4517 else 4513)))

private def factorGroup77 (x : Nat) : Nat :=
  (if Nat.gcd x 445217912115023 == 1 then (if Nat.gcd x 21427577 == 1 then (if Nat.gcd x 4639 == 1 then 4643 else 4639) else (if Nat.gcd x 4621 == 1 then 4637 else 4621)) else (if Nat.gcd x 21040553 == 1 then (if Nat.gcd x 4597 == 1 then 4603 else 4597) else (if Nat.gcd x 4583 == 1 then 4591 else 4583)))

private def factorGroup78 (x : Nat) : Nat :=
  (if Nat.gcd x 100695977843 == 1 then (if Nat.gcd x 21790199 == 1 then (if Nat.gcd x 4679 == 1 then 4691 else 4679) else (if Nat.gcd x 4663 == 1 then 4673 else 4663)) else (if Nat.gcd x 4649 == 1 then (if Nat.gcd x 4651 == 1 then 4657 else 4651) else 4649))

/-- A fixed search tree locates a small candidate divisor by gcd. The Lucas
check below verifies the factors and their product, independently of this search. -/
private def findFactor (x : Nat) : Nat :=
  (if Nat.gcd x 52098308506443439290200037863018083442142771905488127805189692796090229380661379111197273011465535079053702184823674963242303764982934042537132588168894614997527387397989267476490248218473928464582425674724685037724953163455717135439940367562135592981468008224474456426252456077439044402721103520309048817310893480885587553489902577059032843035949000896977315445169828739250343722984131824640553663979503008837690149036874548585933302989867991871224488330678796545374758251617796762882636591185264606026613656104469386060471607393556521750076021596534388149622407807715419705983577682045184625022954953649840772280133293549849756133655096852779057383513222919551227319624159183592645029198691901262478584735184649201120611903513903009098744019870412776545228038002621373136389046340365196268980787967476400787472033472363278177672434488073941057571706972253367851471264240493719843 == 1 then (if Nat.gcd x 1006468349522627879486716452290565935997371558974398398360108071149008520159827720188758161302001481089847823792117003773873829412189799057372360920040798461153808409795187311203293378514011642689720388627181657810704540937515899320430203152794833851324214077113735811727687583127797480100090915597777549543039381937204138162159687148759152951634691935881641805471042388170518991664669610763204851200219172208595285885688968384981656210695251235985415153020723339090990681108337271358807559319678696708396770159903144053016175009246076273217221572621 == 1 then (if Nat.gcd x 2553175152565930182850067776840362575069341394372426303386442342846593404521374317328619786560014157888431976756364971887542683080599134737724089997023959029476706917282612489343584770664594869951649996334983267226111049294151653635557212590765579066405968194147789116417740574141069831 == 1 then (if Nat.gcd x 7677034536821368919032326040544264425692438609587300490862200299975025115692308047428635039628168322668533942996930601715459967405823184500742769 == 1 then (if Nat.gcd x 22589406642766895725608099534709338649750476147351096261241 == 1 then (if Nat.gcd x 179521441998194656684111016297 == 1 then (if Nat.gcd x 205479617802810411970460788667 == 1 then factorGroup78 x else factorGroup77 x) else factorGroup76 x) else (if Nat.gcd x 141040201362221066129830399271 == 1 then factorGroup75 x else factorGroup74 x)) else (if Nat.gcd x 6115015744372935879463519578161306153527414829228736403457 == 1 then (if Nat.gcd x 96121857485034877442831777887 == 1 then (if Nat.gcd x 107241122417488180056695515153 == 1 then factorGroup73 x else factorGroup72 x) else factorGroup71 x) else (if Nat.gcd x 73236625503716353597347605257 == 1 then factorGroup70 x else factorGroup69 x))) else (if Nat.gcd x 8989660047676869051395510083588323754170707619401825379407770271205329211767842995579386508644339143014163001345590591297303955731265634259441 == 1 then (if Nat.gcd x 1585102967939843972311605090080861263384753488692946868399 == 1 then (if Nat.gcd x 49457895002627269934475508027 == 1 then (if Nat.gcd x 56038979769452809217509669681 == 1 then factorGroup68 x else factorGroup67 x) else factorGroup66 x) else (if Nat.gcd x 36925614264376446862033713743 == 1 then factorGroup65 x else factorGroup64 x)) else (if Nat.gcd x 401143463958933151306070703405590751160373507671459285571 == 1 then (if Nat.gcd x 24744591382186510798468202221 == 1 then (if Nat.gcd x 28114420958597088448541936989 == 1 then factorGroup63 x else factorGroup62 x) else factorGroup61 x) else (if Nat.gcd x 18449750564187956095831731133 == 1 then factorGroup60 x else factorGroup59 x)))) else (if Nat.gcd x 2620946611730485361923128277142234698636687019336960669635944743544407476837809802104039626403313477535682891254997570475574234848665767144345784820236703674628590898696888047395703744718104102803997704407965800416734167092166653776804138709491434350358239345669987439957 == 1 then (if Nat.gcd x 1966728574938714412686371413533987300228274827537041014643148486277083244706886470929183402013341038207177737333263082608144567362407208511 == 1 then (if Nat.gcd x 77985108953072829160411921765526223853694704419122300659 == 1 then (if Nat.gcd x 11605512494352246402550870163 == 1 then (if Nat.gcd x 13749071999594507707780880383 == 1 then factorGroup58 x else factorGroup57 x) else factorGroup56 x) else (if Nat.gcd x 7935472556775731656855448831 == 1 then factorGroup55 x else factorGroup54 x)) else (if Nat.gcd x 11962940341216535230984132744623655912978565369447457197 == 1 then (if Nat.gcd x 4525832272477584648434208017 == 1 then (if Nat.gcd x 5482718111999906743281425821 == 1 then factorGroup53 x else factorGroup52 x) else factorGroup51 x) else (if Nat.gcd x 3155610431777569393118943227 == 1 then factorGroup50 x else factorGroup49 x))) else (if Nat.gcd x 115975588584385110029605204600105244092797156816847552347654626363911424030604892694625327356314066361686019834195126731668083153000017 == 1 then (if Nat.gcd x 1777967597606718667390155828319860433888365654088787803 == 1 then (if Nat.gcd x 1911405068391373547522824757 == 1 then (if Nat.gcd x 2402317971398321767405402393 == 1 then factorGroup48 x else factorGroup47 x) else factorGroup46 x) else (if Nat.gcd x 1179933412818890787979411793 == 1 then factorGroup45 x else factorGroup44 x)) else (if Nat.gcd x 210787042453318153064983444089287183047987643602192547 == 1 then (if Nat.gcd x 674427985749697384638275701 == 1 then (if Nat.gcd x 821110238132562706262569291 == 1 then factorGroup43 x else factorGroup42 x) else factorGroup41 x) else (if Nat.gcd x 405993340145794993786295659 == 1 then factorGroup40 x else factorGroup39 x))))) else (if Nat.gcd x 1184231034965899012466776125647956815480532134529635409049722141842366021883374522450221356189608582274108391696848042000772172457219756919919034886491212629186180213654321622846128447769882808372346026653206229730897048355584970383509002646893810523648337202522539717241134573869729540895682689656876127744924187886073328287894709764507104880130747178968491845618016557699059 == 1 then (if Nat.gcd x 568102026292579758646908537196579197029237468296104586766547176527077020318640728964955747198292997635014308906752050942114914258329878986348356033185506652136099698800736865368622991680968934057419170964459959436936034349818229500504681236744289 == 1 then (if Nat.gcd x 253799606672325314095526560695661647636693123786035787268641035033893225041795381875785609842158138900578305264227456990944833689 == 1 then (if Nat.gcd x 17675336527358938970940881962121654901207121932976723 == 1 then (if Nat.gcd x 202172359125393543189338569 == 1 then (if Nat.gcd x 260344670445192670620867131 == 1 then factorGroup38 x else factorGroup37 x) else factorGroup36 x) else (if Nat.gcd x 114619974572975155208720749 == 1 then factorGroup35 x else factorGroup34 x)) else (if Nat.gcd x 992783892900521614501180868246547241572217779308231 == 1 then (if Nat.gcd x 46672784977034443116076619 == 1 then (if Nat.gcd x 63955947326290762651737923 == 1 then factorGroup33 x else factorGroup32 x) else factorGroup31 x) else (if Nat.gcd x 26938449247182105240620249 == 1 then factorGroup30 x else factorGroup29 x))) else (if Nat.gcd x 5382955578682036323301893051086326488179684862888246488260296497125181624035496554926327521729472110823529961448279338117 == 1 then (if Nat.gcd x 34429944683918739097159985469746752687297920768709 == 1 then (if Nat.gcd x 9531087918126155784753671 == 1 then (if Nat.gcd x 15541760630518151553377551 == 1 then factorGroup28 x else factorGroup27 x) else factorGroup26 x) else (if Nat.gcd x 4841065097969677875192397 == 1 then factorGroup25 x else factorGroup24 x)) else (if Nat.gcd x 574326810410040400508957971294408332378775222609 == 1 then (if Nat.gcd x 1404840856215302612453909 == 1 then (if Nat.gcd x 2076916426011837200704747 == 1 then factorGroup23 x else factorGroup22 x) else factorGroup21 x) else (if Nat.gcd x 598477972417681766059289 == 1 then factorGroup20 x else factorGroup19 x)))) else (if Nat.gcd x 57320670181946881116111352277251433986152521196524752014625703501944055174618753769465988382651859600333151927400818840897763543173608758560742522123137 == 1 then (if Nat.gcd x 990124759036352861275671195603820212497813018153215207989224498199663605614847374144223866560855027112140203 == 1 then (if Nat.gcd x 2295365183280899985807936250076014062294641509 == 1 then (if Nat.gcd x 119852797250907094332223 == 1 then (if Nat.gcd x 217512089424796995847237 == 1 then factorGroup18 x else factorGroup17 x) else factorGroup16 x) else (if Nat.gcd x 34560265595864823397307 == 1 then factorGroup15 x else factorGroup14 x)) else (if Nat.gcd x 1270274068687910462116988195227518358978907 == 1 then (if Nat.gcd x 3987233705786926647737 == 1 then (if Nat.gcd x 10211992108167177448657 == 1 then factorGroup13 x else factorGroup12 x) else factorGroup11 x) else (if Nat.gcd x 737530443475703704919 == 1 then factorGroup10 x else factorGroup9 x))) else (if Nat.gcd x 49739411697975977335295857887194702284919462110895484347 == 1 then (if Nat.gcd x 2979016728400558169766012863439613547 == 1 then (if Nat.gcd x 19732353028991540957 == 1 then (if Nat.gcd x 73061861614071295453 == 1 then factorGroup8 x else factorGroup7 x) else factorGroup6 x) else (if Nat.gcd x 690862709424854779 == 1 then factorGroup5 x else factorGroup4 x)) else (if Nat.gcd x 261944051702675568529303 == 1 then (if Nat.gcd x 3052156032687169 == 1 then factorGroup3 x else factorGroup2 x) else (if Nat.gcd x 6685349671 == 1 then factorGroup1 x else factorGroup0 x))))))

private def extractFactors : Nat → Nat → List Nat
  | 0, x => [x]
  | fuel+1, x =>
    if x == 1 then [] else
    if x % 2 == 0 then 2 :: extractFactors fuel (x/2) else
    if x % 3 == 0 then 3 :: extractFactors fuel (x/3) else
    if x % 5 == 0 then 5 :: extractFactors fuel (x/5) else
    if smallPrime x then [x] else
    let d := findFactor x
    d :: extractFactors fuel (x/d)

def verify (x g : Nat) : Bool := verifyWith x g (extractFactors 25 x)

theorem verify_sound {x g : Nat} (h : verify x g = true) : (x^2+1).Prime :=
  verifyWith_sound h

end A316189Prime


/-! Lower certificates for the finite inequality of @AndrewG179, using the
numerical bounds recorded by @diptobiswas (622392) and @i-kacba (555985). -/

namespace A316189Lower

def weight (D m : Nat) : Nat := D / (m^2+1) + D / ((m+2)^2+1)

def sortedIn (lo hi : Nat) : List Nat → Bool
  | [] => true
  | m :: ms => decide (lo ≤ m ∧ m < hi) && sortedIn (m+1) hi ms

def summand (m : Nat) : ℚ := 1 / ((m:ℚ)^2+1) + 1 / (((m:ℚ)+2)^2+1)

def partialSum (N : Nat) : ℚ :=
  ∑ m ∈ (Finset.range N).filter (fun m => (m^2+1).Prime ∧ ((m+2)^2+1).Prime), summand m

/-- A lower bound in units of 1/D on the difference of two exact prefix sums. -/
def Block (D lo hi s : Nat) : Prop :=
  (D:ℚ) * partialSum lo + (s:ℚ) ≤ (D:ℚ) * partialSum hi

private theorem floor_lower (D d : Nat) (hd : 0 < d) :
    ((D / d : Nat) : ℚ) ≤ (D:ℚ) * (1 / (d:ℚ)) := by
  rw [mul_one_div, le_div_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast Nat.div_mul_le_self D d

private theorem weight_lower (D m : Nat) : (weight D m : ℚ) ≤ (D:ℚ) * summand m := by
  have ha := floor_lower D (m^2+1) (by positivity)
  have hb := floor_lower D ((m+2)^2+1) (by positivity)
  unfold summand weight
  rw [mul_add, Nat.cast_add]
  push_cast at ha hb
  exact add_le_add ha hb

private theorem prefix_mono {a b : Nat} (hab : a ≤ b) : partialSum a ≤ partialSum b := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_mono hab)
  · intro m _ _
    unfold summand
    positivity

private theorem prefix_succ_of_pair {m : Nat}
    (hm : (m^2+1).Prime ∧ ((m+2)^2+1).Prime) :
    partialSum (m+1) = partialSum m + summand m := by
  unfold partialSum
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ, if_pos hm]

theorem join {D a b c s t : Nat} (h₁ : Block D a b s) (h₂ : Block D b c t) :
    Block D a c (s+t) := by
  unfold Block at *
  push_cast
  linarith

private theorem block_sum_rows {D lo hi : Nat} {xs : List Nat}
    (hlo : lo ≤ hi) (hs : sortedIn lo hi xs = true)
    (hp : ∀ m ∈ xs, (m^2+1).Prime ∧ ((m+2)^2+1).Prime) :
    Block D lo hi (xs.map (weight D)).sum := by
  induction xs generalizing lo with
  | nil =>
    simpa [Block] using
      (mul_le_mul_of_nonneg_left (prefix_mono hlo) (Nat.cast_nonneg (α:=ℚ) D))
  | cons m ms ih =>
    obtain ⟨⟨hl, hm⟩, htail⟩ : (lo ≤ m ∧ m < hi) ∧ sortedIn (m+1) hi ms = true := by
      simpa only [sortedIn, Bool.and_eq_true, decide_eq_true_eq] using hs
    have front : Block D lo (m+1) (weight D m) := by
      unfold Block
      rw [prefix_succ_of_pair (hp m (by simp)), mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left (prefix_mono hl) (Nat.cast_nonneg _))
        (weight_lower D m)
    have back := ih (lo := m+1) hm htail (fun i hi => hp i (List.mem_cons_of_mem _ hi))
    exact join front back

theorem block_of_rows {D lo hi s : Nat} {xs : List Nat}
    (hlo : lo ≤ hi) (hs : sortedIn lo hi xs = true)
    (hp : ∀ m ∈ xs, (m^2+1).Prime ∧ ((m+2)^2+1).Prime)
    (hw : s ≤ (xs.map (weight D)).sum) : Block D lo hi s := by
  have h := block_sum_rows (D := D) hlo hs hp
  unfold Block at *
  have hw' : (s:ℚ) ≤ ((xs.map (weight D)).sum : ℚ) := by exact_mod_cast hw
  exact (add_le_add le_rfl hw').trans h

private theorem prefix_zero : partialSum 0 = 0 := by simp [partialSum]

private theorem scaled_lower {v : ℚ} {s : Nat} (h : (s:ℚ) ≤ (10^30:ℚ)*v)
    (hs : 357745147 * 10^21 ≤ s) : (357745147 / 1000000000 : ℚ) ≤ v := by
  have hs' : (357745147 * 10^21 : ℚ) ≤ s := by exact_mod_cast hs
  linarith

theorem finish {s : Nat} (h : Block (10^30) 0 21826615 s)
    (hs : 357745147 * 10^21 ≤ s) : OMA.R_oeis_a316189_R1.H1 := by
  change (357745147 / 1000000000 : ℚ) ≤ partialSum 21826615
  apply scaled_lower (s := s) _ hs
  simpa only [Block, prefix_zero, mul_zero, zero_add, Nat.cast_pow, Nat.cast_ofNat] using h


end A316189Lower

namespace A316189Data

open A316189Lower

private structure Row where
  index : Nat
  leftRoot : Nat
  rightRoot : Nat

private def unpack : Nat → Nat → Nat → List Row
  | 0, _, _ => []
  | count + 1, previous, code =>
    let index := previous + 2 * (code % 67108864 / 16384)
    {index, leftRoot := code / 128 % 128, rightRoot := code % 128} ::
      unpack count index (code / 67108864)

private def valid (row : Row) : Bool :=
  A316189Prime.verify row.index row.leftRoot &&
    A316189Prime.verify (row.index + 2) row.rightRoot

private theorem all_prime (rows : List Row) (checked : rows.all valid = true) :
    ∀ x ∈ rows.map Row.index, (x^2+1).Prime ∧ ((x+2)^2+1).Prime := by
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  have h := List.all_eq_true.mp checked r hr
  have pair : A316189Prime.verify r.index r.leftRoot = true ∧
      A316189Prime.verify (r.index + 2) r.rightRoot = true := by
    simpa only [valid, Bool.and_eq_true] using h
  obtain ⟨a,b⟩ := pair
  exact ⟨A316189Prime.verify_sound a, A316189Prime.verify_sound b⟩

private def checkBlock (lo hi s count previous code : Nat) : Bool :=
  let rows := unpack count previous code
  let xs := rows.map Row.index
  decide (lo ≤ hi) && sortedIn lo hi xs && rows.all valid &&
    decide (s ≤ (xs.map (weight (10^30))).sum)

private theorem checkedBlock {lo hi s : Nat} (count previous code : Nat)
    (h : checkBlock lo hi s count previous code = true) : Block (10^30) lo hi s := by
  simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] at h
  exact block_of_rows h.1.1.1 h.1.1.2 (all_prime _ h.1.2) h.2

end A316189Data


namespace A316189Data

open A316189Lower

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b0 : Block (10^30) 0 21134 357744701312636954863038849948 :=
  checkedBlock 128 0 0x163040c26c502140040c33410706406080782820190e080c810a00f040c384282087040c4105020fa0608014282055040c44c38200a040c08c3030b406080f018308c060c0dc182028040c104103005060801410f091140814011408c040c3ac10306e0a0c17c182037041410418204b041410418500a040c1e0107028042819010311d0a0c1542820190428104182019061c2a8182028061401418202d04141e018202306080f010300a040c08c10f0a50a08050103005040c25818204b061817c10d127140802810501e040c15410302d0a0806410318b061817c103014060844c182023040c24418204b040c11828200a06180b418206e040c190105014040c078107050041401410301906080f0103005040c1e018205f0608028105041040c1f418200a040c1b8105073040c154182069040c0b4182055040c104283028040c06410309b060801428300f06080b410308c060801418501e0c0c06428305f06080781030140a0c03c103023060803c11101906082f8103023040c01418205504140a018205a140c0a0282023061403c2830050a080141030010608004103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b1 : Block (10^30) 21134 45174 286661857111602475350120 :=
  checkedBlock 128 21134 0x12c060806418201e0a0c11810302d041424418514a040c078183023040c07818500f060815410505f06082a8105028040c0a01070b4060caf0103041040c07828202d06083841030230a082bc10b06906080281030c3040c0f03820141a080c818200f060801410a10e0e08104282005040c25818704106181a410303c0a081f47820d7040c0a018200f06080781030c3040c21c18209b040c30c18219504140dc18505a0614064103041140c028103041040c0a01820640a080c818d04b0a081e058300f040c0c8282087060801410303c06081181820b406080141820050414320502023060817c1050e10a0828010300f04285001820550a0808c10a00f0a08140103005040c16818202d061438410508706081041050f50a0803c10306e060810418706e04141a410307d060817c10505a1408104282064040c280103082041425810305a040c06410302822080501820be0a0801418200a0a140c810500f0a0c384282005040c14018200f061806410505a06080641820730a0c2301820c3140805010300a040c3fc1030050a0803c103019060803c1030410a08000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b2 : Block (10^30) 45174 76074 75041910526658493909740 :=
  checkedBlock 128 45174 0x5f040c28018205f060817c1070230a0810410306906180f010a10904281041820dc04142f81030e6040c3c0103096040c2bc103019140849c10a04606080c8502041060839810a0230a0c2441820190e0c460185050060817c182050040c1b810300504281f438e0eb040c280502064060848818201e060849c182050040c01410a0500a081181830fa1e0816818216d06080f0783037040c02818205006082f818205a060808c183046043c0f01030e6040c07810504604141e0103005040c4101820320a0802818225316080b4107046060811818200f0e0c05028305a040c12c103037060801428312c06084b018205a060808c18205506142a81820fa06080a01820280a0816818201406080642820410414154282096041457810503c040c0c810302d060c2e418206e041c11810306e041455010307d04140282831400c08014282104040c0c8105037040c53c185037040c0c818201e0a082e4282023040c2a818204b0a08bf428300a0a081181820910a0821c38303c14081682820140a080b418214f040c0dc282041060c15418207d040c0c828202d0a08000583 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b3 : Block (10^30) 76074 112444 30206412474996218335566 :=
  checkedBlock 128 76074 0x37040c24450200504141682820691e081cc70306e0614244282032041466810300f060c1cc182014040c0b4103023060819010507d040c1541820c3040c14018200a06084601820960e081a4282069040c10438202d040c07818216d060826c1070371408168107032042814028306e040c80c1050a50e08014103078060852818205f060812c10502806083ac18204b040c19028202306141901030d2042c9d81050ff041420818202806085282821040a080f0182037060846028305a0a141541051450608028103041041484828201906086b810303704140781820eb060826c10311d060c1901031630a0c2bc186041040c1f41820280a0c32010a00f0c0c104e820e6040c07810501e0414320105087040c12c282203040c0781821c206082801820500e080c818208c06083fc282186040c38410301e0a0821c2820f5040c0b418211d04142bc18200f040c15450205a043432010f064040c15410506e06081b81850461e0812c18201e04283ac10503206080a018e07d0a0842410502806081045020f5040c154185028040c1041030d706080141070690e08000303 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b4 : Block (10^30) 112444 153974 14821334018999300347021 :=
  checkedBlock 128 112444 0x280a080b438204b0c0c3e828215e060810450202d040c0f018206e060848818203c0a080f028200f0e081182832cb041c2d018209606082f81830730a0825810f09104142801820410a081181031090c0c06418205a040c168103037040c1182820fa060812c182082040c1683031630a0c99c182069041c4881850190e0844c10501e0a082a8502055060857828300a040c21c3030960a08280282082060839818201e060802818b02306087a818501e060c5001030d7041403c28208c040c5b410315e060826c28201e04140141030d706086e0103019040c03c2820550c0c21c18211304145c838208206081041820fa04141901030f0040c06410309106082a81030050414280282168061435c182190040c07810501906281b818213106140a010304104142d02820e11e084d810302d042c01418209b040c0f018204b06082941030550608050103019040c2f8502096060812c18507d04142a82821630a085f0103136040c4602830c80414398103082040c15428304106181cc283091063815410303c1e0816828201e0a086cc28223f040c17c28204b043c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b5 : Block (10^30) 153974 186184 8748129560885654696305 :=
  checkedBlock 128 153974 0x140a0c1f41030190618078103064040c578103005040c05018200f0e0802828301e06140c8105055040c118182014060808c18200a0a142e41050190e0806410a18b06084101050a5040c0b42820190c0c15428204104141cc18209b040c0f018203c06143201850500e083d418308c04141901050be04140b41050aa06080b41820be042c0641050910a0802810a019040c16850208214084ec182055041407818201e06080f01820b9060801410506e0a0c2a81820be06140501830320608370382050060803c50201e0a0c30c28319a0a0853c18516804285b410a019140816810705504282d0182087060812c10304106081041050500a080281820fa0a0849c1850ff040c1041820050414384502032040c2a810306e041c16810300a040c3fc107082061c17c18208c042805010304b040c0dc18200f040c06450203c042851410a00a06086a4582019040c35c28214f040c0281820460608d84282014041c4b0303032040c4d81030ff040c1542820780414118105096040c67c1050d70a080f010600a040c1cc10314f0618118103069041411818202d0608000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b6 : Block (10^30) 186184 227164 6135075339040589775532 :=
  checkedBlock 128 186184 0xe606081a438205f040c20818207d0a081b8103122041403c5833cf14085c8103023042c8485820ff06081b810302804140b410313106081b810705a040c30c10303c0e08640282078060812c18232f041408c2820b4040c230103023042811850203c060821c182118041453c103037062c1541030320a081901821090a084101050a50a0c38458201e0c0c52810503c040c28010308704140a018505a060849c1820460a0c0c810a0690a0c3842820ff040c20828200a061835c1820a504286181820690608550107104040c12c10500a0608050183023060802810301e041419010503c040c0641031a90a08078103019040c0145820aa060c28010503c040c2441030c814083d4182122041421c2830e10a0801410300a06080502820aa0608104182131040c1a4282032040c10410d0dc0a081681851d6060835c3820af040c06428223f04141cc5020f004142441050a00a08a64502014040c118107050060c104105028260c11818205f06081f410a0230a081cc10305014083841820e1040c1041820a004342081031cc0e0c118105069040c1b818203c0608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b7 : Block (10^30) 227164 262444 4318555526562188929189 :=
  checkedBlock 128 227164 0x87061407810524e041405070307d040c0501820190e0810410505f0a086f410319f0a089c410507306082941030ff0e0821c2850050a080f0103055040c51438204b04142082850aa060867c18201e040c26c10300a0608050182046060830c18204b040c1e018213b06082081030dc040c03c10504106140141030690a084c410305a0608050182014140821c183023040c2081821040608280182118060816838201e0a08064282005041c17c283087040c08c18209604140f01050d7041c0b428218b0a0c1b818201906083481030aa040c4d810505f040c07828200506140f028301e040c08c10300506081f41050550a08a641050be0a080782820050a142bc103019062c14010308704141041820aa040c7bc103032060811818203c06080a01820be0e087a81820370608474283019140824410500f060c0641030280a080c81820280a08064182091040c21c38214a0a0c20828308204141401031a4041402810a01e040c370103028040c280105069060c2a818201406080645030a504140141821860a0c0501030cd040c1a43820a50a0c1e02821ae0a08000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b8 : Block (10^30) 262444 310104 3118298994413238141817 :=
  checkedBlock 128 262444 0x2306142a81030dc060c1401030dc040c05010309b060c05018f0c30a083fc10303714089b010a02d040c3d4282104040c03c10703c0608154182073040c474502159040c55028201e06082941820af0614230182041061438410304b14080dc30301e060801418210e0c0c3c02830c3040c1a42820a00a0c34810500504140c8282028060826c2820eb040c0645020c804142f82830aa04285f02830a5040c0dc1821d6040c190103104040c1541030910e0816810a0a0042817c10302806084741822fd040c0c818205f061811828304604140641030780a0853c7820c3040c1181820050e082f8103249040c2302823e3060850010506e0a0c8e810304b040c0f01820b906081cc10507806083c01820a0060808c2820b4040c8c01030eb04142081820823a08a14182140041411828304b041c16818203c0614104185069040c1cc3820230414dd428203c0a0c32010319f060c2d02821540e0849c185168041456410308c06085b418200f040c25828205f0a083841030870608078103050040c028185005040c0641822f8040c0782831ae040c0c81050910a0c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b9 : Block (10^30) 310104 354634 2338279768252304453115 :=
  checkedBlock 128 310104 0xe6040c16810514f04143842820b90c0c3c018208206081e028200a160885c182069040c2d018206e06082941820f004141b810500a0a0c17c1051e50e0823010500a041435c10305a06140141851090a0c21c185005041426c28211d040c244182091040c5c81820b90a0c0f010702d04142f8182019060812c6830780a085b42820eb0a0c0dc50205004141e01030b91a0c0281820870a08154303028061810428209b041437028205a0608ed818204b0a087081060550a0c0501851b30a084601052e9041430c1821bd040c0282820aa0634258282050160835c18202d043c730182055060c08c28303c060844c18220804140a0103014040c9101030a50a0c1e05020050a0810410309b060824410301906086a410312206081b83820190608190103014041c334283041061429410309b0a087801030cd040c70828207d0a083ac1032260a0803c185014041439810328a040c08c1070690a080503030af040c30c7020500a0c384103041060839810504b040c1682820050a080c8103019041c1cc1820230a0c05018200a0608398182064060864018205a1408000382 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b10 : Block (10^30) 354634 399174 1797360888977558921035 :=
  checkedBlock 128 354634 0x230428014282037040c1685030d70a0841018300504281cc28206404143c0103028040c88410307306082f810303c04281a410f02806181901821a90a0811810305a041407810305f0a0c17c28303704141cc18215e0e0c23010313b04144381820c806180dc28207d041411828224e06081682820280a084d818d069060857810303c04140641070af0608230283064040c078103325040c21c18d06e04141f41030f016080c8182078060808c18701e040cff010301e1c0c17c103064060c0dc3830e10428154182037040c33438219f041448818201e06140141820a0040c08c1050aa14080a01820500a0811818218b0a083e81030b90c0c14018214a0a145501820f506080501051090a0c370182078060812c1830c3040c2e418216d04141a42820230a0c35c182154041421c1030690a081b81030f004140b410506906087081050e6041c1e02830460a0ce4c10503c06081b81850d20a081b838301e06082801821900a080dc1820c8040c08c10501e0a082a828208706088c010320804284241031130a0815410305f0e080a010312c040c20810303c0414000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b11 : Block (10^30) 399174 444704 1447546764326211346259 :=
  checkedBlock 128 399174 0x122040c1541050e6060829418210904140dc1820460c0c3fc1051cc0a1430c1820cd040c46028201e0a081401851091408064105159060871c10308206180b4182055040c0a058214a06082a818219f140837010501e040c58c1030140a081a4182159040c92418204104140501820410a0c48810300504142a85020b90a081b81051f4040c2d01050a5040c16818202306088ac1050a506081681050460414140103055041405018205a060871c18609104142301850410a081401030b4061ca78105226040c1a410302314080c81030f0041417c1050190a080b410505f061487010300a0a0c16810504b041c1f4182041040c8701820910a08190103014041412c1030231a081541030820a080141850e6040c118103230040c140103028041c49c1830e60a0c050182028061c2801820460a080dc1860b4040c26c583019060812c10308706081e0103032040c46010506e040c5141051cc060d43c282028040c8841030870608014103028060807818204b0608104103096060826c18624e040c118103082040c30c10a1400614014282046040c16828503c1c0c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b12 : Block (10^30) 444704 492054 1176293706759482451694 :=
  checkedBlock 128 444704 0x320a0c4c410308c062c10450208c040c2d010510e04140141070370a083fc10716d06080f0103023040c17c18228a042821c1030a516081b8103005040c424185113040c0c81820230a081a41030f5060825810b073041c1e018209106081182831fe04140a010a2c6040c0b41050b906082081030cd04143e81823c50a0810410510e06084241820ff040c12c1820b4040c30c1030c806084d818211d06080641031220a083201820dc06181b818200f06141901070b9040c154182159040c88418224e06145a01030a0040c4b01850af041c4601821451a0852810a122041c06410301e061405018200f0a08410103172040c17c28319f0a081a42832671a0823068305a040c244103091140c01410a0550a0811810a05a040c0a010315e0c0c08c10302d060801410a0b40a08104282064040c528283078040c7948830f0060835c1820280414d201030a5040c21c1820b9040c2301820a0140807818201e06180c8182014140860418211d040c4b02820640a08294186069041c1cc18500a040c078103014040c0c810509b04140dc2820dc041415410306e0e08000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b13 : Block (10^30) 492054 537674 972319748437083107240 :=
  checkedBlock 128 492054 0x28f140810410505f0e081f41031c7060830c1030500a086041820be040c50010504b0a0c02828203206080dc28205a04144ec1050370608140103235041414018204b061434810504104283ac2820820428118103078040c2f828302304148983820af0608168103069060c2801820731a082d0107064041421c103032060808c18202d040c44c28205a040c3c0103267040c12c1822c6040c5dc10701406082d038204b0a080781030e6040c29410311d06082441030550a085b410503c0a08104282023040c0dc185082040c52810312c040c11810304104141e02822d5140814010309b04141b82820dc06080f02820c30a081cc30309106145b410302306084ec3831f40a0882018218614082942820cd040c1541850e6040c2e410502d0a080a030304104142582820460a0803c182028041c028103159040c7a828210e06080dc18520d040c21c182050040c0b4105064060810418200a04142bc18311316081181030370a0c6f4185050040c0f010b0cd04280a01820140a084741820a5040c1cc1820910c186e02850871c08050103032040c1a410a09b0608000383 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b14 : Block (10^30) 537674 583564 814382028901427531850 :=
  checkedBlock 128 537674 0xa06181e018200a060c1cc28215e04142d02830e10c0c1a428200a040c0b410a18b06185501030ff04441e01850be060820818212c14082bc38205504140a01820820a0807818212c06189601820a006083fc182069040c0b41820c8040c0b418505006086902820a50a080dc10300a06140c818208706082e41050f50a0841010303704140c8182014060815450200f0428334182028040c71c1030690608a8c10308206080a028222106080b410502d0a081f42830870608a8c1030910608348103032040c3341030500e08e741820af040c1e018208c06081e02820870a081e0103127040c0b418507804140281070ff040c69018209606083ac182046040c398105005040c1181820ff0a0810410309b06087d0105096040c3202830aa040c0641050be0608294502109040c0c81821900e080dc185005040c2f8182041060830c10702d06084b010507304140dc182091040c0781822a806081182820ff0608028105087040c55018200a14084b01820ff06143d410700a0e08064182131040c58c1852df040c8ac18202d040c07818308206081683820051608000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b15 : Block (10^30) 583564 629044 701838069209585991295 :=
  checkedBlock 128 583564 0x46060862c28219f040c48828216306081183032c604141b8106271040c050282131060815410b07d060862c1051590a0814010303c040c58c10314f0a0826c103127063476c1050aa1e080b4182041040c3c018204b060842410a0ff060848810305f043415450207d041421c3820d20a0c26c28300f060858c1030230a083841030e6060860418204b040c05018202306149c410307d06080b41030d20a0802838201906081041030eb06080dc10309b14081401050640414050103082043c12c1030c80608168185041061406410309606083701820e6060830c18500504145b4502073040c0a028209b060879410303206082301861c70a0802810305f040c0a01821181408078185005061430c1030190a080141850410a0819010309b040c294182091040c4603820be06084241821680c0c23010303c04144c41030eb0608078103104040c0b41050e10608488107046040c10410703c0a0c3ac2830b404141a41050d70a1401410301406081e0182073060826c1030dc06140641820be0c0c0a010502d040c5501821720a0847418201e04143201052cb040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b16 : Block (10^30) 629044 677494 602466370195940252172 :=
  checkedBlock 128 629044 0x3f20a080b41820ff040c58c182159040c19028200a06086541820c8040c1b810506904140a050211d0608140105230040c0f01830e6040c5c810a21c060c21c1030370a0830c10301e0a081b8382104060815418500f040c2801820e114081681030e10a0c1a428211d040c014282113040c3d418600a160c2f8105109040c2082830b906142a810311d040c4101820b90a085646830320a0c1f41830dc04280dc1030230e082a810505004144d828303704142f81821fe0e081542830c804149102830e104280f0182023060812c3030730a0879410705a160811828204106083c01030550a0c3ac182019040c03c282037040c3ac18219f040c244282041061c8843820d2040c2d010305a040c1e010310e040c33410303c0a081cc2820cd043c3fc2820c8040c4ec10700f0a1479410a0411a08118103091040c230185109140821c1071a406080a0182091060806410315406080281820b41e082303820b906080dc10d02d060867c1031810a140c810b019040c3341821e0040c0781030e1040c5b4182064041c08c1030dc06080a01820050a089d81030d7040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b17 : Block (10^30) 677494 727724 517956938731576846954 :=
  checkedBlock 128 677494 0x8c06146402820140a146a438205f040c35c18e05a040c70830309b040c2bc1820f5040c01418310404141e0103127040c0281820a0060802828217c06080f02820e10a082bc1030550a0862c10316806140c81820550a0810410501e0a0839838211806083ac28204b04145f028219f0a083d41050280a08104182032041444c10300f060806410f01e060c3ac182181040c690182082060861818205006080f018503c06141a41860dc041421c103041060812c1050820a081f4182087042805018211d0a08244103055060889810302d0a0c0a028202806142a818211d0a081cc10a091060835c10303206082bc1850aa040c5dc1070a506080501050aa040c4c41032a806084b028205a0e088c028218606086f4182136040c42410700506086901070f0041c0c8105159040c884282037040c8c028219f060826c28306906086cc10304606080502820c306089381030dc0414190103069040c1cc50204604282a8283023041426c502118040c640283037042821c18202d040cac818206e06080a0182109060876c10306406180c818305506182f81030460c0c00010a (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b18 : Block (10^30) 727724 774474 455979702990647924975 :=
  checkedBlock 128 727724 0x3706081a41031220a0826c18204606141b810306e041434810305f040c0501821c206085281850e6060808c382230040c55018a08c041432010a005040c050282172060826c1820140414244103082060826c1820f504142d02820a00a082301821ef0e082f810314004143d42835aa060816828202d0a080501030af040c0b4282023160c0281820190a080141051220a08320182019061492410302306081a410505f06082802832ad042909018207d0a080b410307d060819010508c040c62c1070be0a0801418516d0a0c1541821a4040c208283023043c26c28203c040c12c103023060816810a06404280f010303c040c62c103041061414010506e040c64010a05a040c1a41030c306080141030d7061808c88309106080a038306e04142941051400a0830c182186040c3841030a0060819058200506144b01030af040c53c185005040c1e018208c06082e41820d20a0c2d0103050040c41010314a0428370105037040c578282073060803c283087160842410301e06081cc182041040c06428516d040c2442820a5040c0dc18210e040c0781031310a0c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b19 : Block (10^30) 774474 822004 402227128775853177557 :=
  checkedBlock 128 774474 0x3704140f018209106083e810308c04144742830f00e081a428206e0a140641030af0a08244105046060841028205006082d01820eb06082801032c6040c0a01030c3040c6a428200a040c0501030eb040c4d828200f06185641050aa060807828206e1408410182177060801410523f0e0810410302d06188fc1050690a0812c1030eb1e0801410f0cd0a0808c1050b91408690103014040c0501050be0a0c320107019040c348185055060812c1031a9060817c1050a50a081682830140c0c1541030960e0c74428203c040ce3810305504281cc1820be040c208105023040c42418507d040c2301820dc1408550182230060802818529e060c014d0200a040c118103096041c6a41050321a0842418202d040c348282073140c258105208041412c1030a0060846028204b06081041050c30a083fc10304b1e08230285041040c0a018604b06082f81031091a0c0281850a006086902820230a0855010300a040c1e010a13104146a42821f9040c1a42820eb040c064182023040c7f818710e061408c182131040c44c1820690414474182041041c0b438205a0a0c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b20 : Block (10^30) 822004 876094 355072051483365517945 :=
  checkedBlock 128 822004 0xf006084741821b8040c2a810705a0a0c03c3031130a080a010300504141b81821d606184d83821ef06080281050fa040c07828302d040c0dc2820b404148d41050550608244103019060821c10306906082a8103078041458c1050c806081f41852b2040c6401030b4041c1e01051b3041428018511306080c810f087040c294282140040c2081032620a0c1b81070c31a141a42820320a0c7bc103050060851418209b040cac8282316060801418204b04140dc185082040c438103028040c2a810509b040c0b41820a0040c8342833930a08050103023040c014182136040c12c1050b9060810428300f060c0141030c306082bc10507306083981030d7040c104182311040c0a01821400a0810418203c041c0dc10a172060c3ac38201904146181820410608320105064040c37010707d040c02818d05a0a086041821860a0c02810301904141181820eb140850010a03c0414078103069040c0643820a5043c1e018652d0a085501030af04142d01820be060833428300f041c03c2821a404140141054601e0847430216804140dc10a12206082bc1820f5040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b21 : Block (10^30) 876094 926534 315117163127597703832 :=
  checkedBlock 128 876094 0x730a0c16818205a0618154182069040c2bc18200f040c2a850210406084ec182055041441018313606140a018212c0e080a050211306151d0683055040c3201850370a080b41070e106142e41230820a080a0182122060834818206e06081a4503028040c8ac1050aa06144d82820410608104303050060814018601e0a0870828201914082f8185096040c410103122041c2301030fa040c3201030cd040c1cc2821d604141541030230c087941030e1060855010305f040c0a01820b41c081e02820dc0a0c0dc186140040c38410524e06080b4e821c7040c71c1820af04140281821ea1a081681820500608050882064060837028204606080b41820aa040c3d41850be140899c18204104142f828202d06186f4105032060803c185082041417c10305506180b4283023060812c105195062c21c10703c0a0871c18201904142bc187064040d1bc303069060808c1050730a0815410500506081b810503c040c15430300506140c81031fe040c334103271140848810f0cd040c1e01822ad06086a4103019061408c1030fa06184101820c3061461810503c041c000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b22 : Block (10^30) 926534 977354 282926590828996706149 :=
  checkedBlock 128 926534 0x14040c0281030eb1c0c4741820230414b90382172060830c2820910a0c61818205a060806430d0c3040c0dc182032040c0a01830c304181b868215e0608c58182208060808c282023040c2d018205506145b41031d60618014502055040c6e0502082060805028228f060c08c383055060821c1031040a080f018208c06083e8182019060815410317706084c41070230a080c810301404140c81030a0040c30c2850e10a08e3828309104141541821ef040c2d028200a0a085b4182118040c42410a00f06089c41030050a080f010310e040c2081030be040c640105005040c1541851cc040c76c38315406085dc18200f040c12c18205a040c550103019040c1f418519f040c47418202304140c850203c060825818203206080641850b9040c3341850b9040c884185028040c0a0105023040c26c182145040c0a01820190a082302830c8040c03c1870a0060829418201e040c65410302d060833410318b0e0812c1830d20608014182307045c1cc1821b30a0c2a86820af0608410283019040c3e82820aa061421c38213b040c3202820fa06086b86820550614000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b23 : Block (10^30) 977354 1027724 254556585070825537153 :=
  checkedBlock 128 977354 0x11d040c21c182145040c12c28218b040c0dc18201e0a0c11810508204284b0103032040c52810519f041412c18201e040c078103055040c84850208c060858c1821ef040c2a8182032061c39828201e06084881820be06081e018213606085003820230a0837018b028040c19010319504140a018211d0608014103181060883410313106087941050870a080dc28308206141181821c20a0849c2820eb0414014282032041410410304606083342821f404140281051220414014103023060860410505f060848828508c040c1cc10302d0a08500103087040c07818207806080b418207d040c08c2870640a1416810529404147d0105118040c1b8105055040c10428206e0a0c014103082060812c282186040c10410308c061451438205a0414460105014040c5f01050a50a0c104282055040c1402820af06081401031c7040c5281851e506086041030140608208382055060817c103217060801410314006080a050229406140f02850ff060811810505f040c4ec18200f0414500182168140801450201e0a0c078103019040c3343822c1041cc441821400a0c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b24 : Block (10^30) 1027724 1082844 230147102850858443185 :=
  checkedBlock 128 1027724 0x28061847418205a040c1cc10303c0a089b028206406081542820aa04146a41030cd06082bc10302806082a81820dc060801418202804141041030be06080c81821310614e9c1030b90a084c410514a0a081683820050a081f410302806082801830780a082442821c204283fc10705006081b828204606083e8502069060807810502804140f0103019040c1042821b8040cc6c10a046061880c1822e404281e0283005040ccf8182005061424410306e06143ac682064041501810300a040c62c1050410e0871c10336106140641030b40e0808c282014040c06410524906085c81032210a0c44c182037041421c18201e040c0b41030aa06082081820eb06085c810313b04341a418509604441b828529e040c0b410a1fe06083c01820f0061806418512c040c0c810301e041492410522b06080f0105023042c07888311d0a08d341030c3060c01410314a061c62c182131040c21c182172040c0642830c30608910105014040c0c8187163160c78018204106680c8103078040c01410306e06081e02821771a080b4103019140811810504b040c0b4182069040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b25 : Block (10^30) 1082844 1135614 207779087843498905689 :=
  checkedBlock 128 1082844 0x370a0819010530c040c94c1031cc0a080b4182005041408c502019040c3fc5821d1040c80c50200f041830c182109040c0a02820960a080c81820960a084c45020af040c0dc50205f041433428207d04140782820691408320283032040c3ac105064060842428210404141b8b8306e040c41010a0af040c20828205a060c4101820e6061415478202304142087820230608050103113040c5f018500a0a0821c18536604145c8105032040c118113078040c03c10301906085641030190a080641072df060801410306406145a018200a06081682820fa0a0826c18500f040c1683821ae0a081f4182023040c9881820af0a0815410522b060847410502d06081181030960a0c21c1030e60a0839818203206085b4782041040c9b01820280a0817c182127040c2a818500f0e080781031950a0cbf42822170c0ca3c1820dc040c67c30300a061435c18204b041449c186208040c7d0303087040c2f818206e0a08064182140040c528103023040c5b418509b040c2801822b7140848818303c0428078105028041483410301906080781030eb040c38418209b0414000a02 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b26 : Block (10^30) 1135614 1198364 188089036827602967833 :=
  checkedBlock 128 1135614 0x6404180c810709b0c0c5a018208706082581030af040c03c78208c040c14010305a06142a81052f3040c23018209106087e428314014081901820780e0871c2820eb040c154282050042c2941030140a141181821090a0821c1050c306180dc10548d0608050383078040c3fc1030eb06082a8103073040c08c5021b3040cbcc1820dc04143c0103069040c0a01820371e08514105023060856410a0460a08230182019060821c10309b0608a50105262041c2bc1033200a0858c1820910a0c0f0182429060812c10509606083fc18204104389d83820050a081a410301906080785832c1041411850206906083702850cd040d018382122061423028205006084d8182163060801428301e0608d0c1820050c0c67c18204b0a0c6903830140a081401831360608f3c182339040ccd01820191e0830c10518106080641031130a0c38410307d0608d3410505a14081cc5020230428488282078060821c182014040c5781050690a0c75850317c06080281850ff06083fc10307d06080501050b9040c744182037040c3fc2820eb0c0c21c1850370414384182028040c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b27 : Block (10^30) 1198364 1249584 170498160202499026782 :=
  checkedBlock 128 1198364 0x730608668283069040c3c018204606084245020d2041403c105041060811830330c04146681051b80a0c1041030140608028282127061803c10309106080f0103005040c10418215e04140641031cc060821c1820ff040c3ac182019040c0b41820dc04145141030a50a0825838308c040c2941030d70608140105064040c28010a10e040c064103041140803c10305506088341031950a087d028303704141f478202d04142081830500e08014182140041c050105177040c62c18203c041410410a0140a0805018205f0614b68103041041c30c282069040c2d02820190a0875810b055040c2081820190608244303118063499c182046040c30c8830cd0a0830c10503206082582820f0220803c2820e10a0c58c50200504149d828219f1408668105064040c1041050231a082801030320c0c03c10304b06085f01030870414118185334060812c50207d0c1450018200a0608500182140060803c2821d1040c884282091040c0a028224906081b81050be0a0c16810507304142bc1823b10a0c82028214a0a1c21c18b069041460418507d040c3e818203c0608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b28 : Block (10^30) 1249584 1300804 157449303054562992673 :=
  checkedBlock 128 1249584 0xa04141a4103078060816818214506083ac1030ff06080dc10714506083482830780a0c974283028060c0b468202d040c154e83055041421c18203c040c2a81034ab04282d01821d6060812c18200a04146181030af040c1685822b20a082a85820a006080b428203c040c01410301406085001820cd0a081181051fe040c190103023040c0dc18204b040c2f850250006140505021d606080c818202314080641030910a081e01050f00414050105497041412c18205f040c0f018206406181cc1820910a141181820b4060808c182131041c104282159060c2a81820c306080f010503704141cc1830d7040c0281820640a083841820b9041462c28220d060c0c818204b061449c107109060807810301e040c3fc1030230a080dc1031720a084881820690a0835c10312706081901030eb0a280dc18501e040c2f810317204142581030f5040c26c18516d040c1e01820aa060869018202806084d81820f0140835c50218b040c34818215e061467c282023041405028218b06086181051a9041c1a45820320a0c3c0105087040c44c182050041c0141051720608000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b29 : Block (10^30) 1300804 1342614 146850706251769295301 :=
  checkedBlock 128 1300804 0x820c0c3d410a0870a0c14028305f040c15418207d040c5501850190608028103019041421c182302040c6cc10502306141181030aa04145dc3030140a0820818202d0a089b0103037040c41050208c06081e0182037061430c103019060803c58327b0e0835c1031b306081cc185082060c5a02820460a081402850870a08050103055040c29428200a0a0c20810503c040c20828302d040c3702820280608050182307060812c103078060821c182109040c0c828214a060802828205a0a082e4382087040c17c2820c304140f018206e0c0837038204b0608528105037041c0f01820230a083701051d6060c0c810714a040c3e8283005041446038205a06080dc185208040c0642830aa06083d4502014040c118105019040c014282005040c6f4182037040c84838204b060883410300f06082941030d206081a4182050040c07810503c042853c1070a50e080dc28307806142a818209b140812c103028060c2582820cd16080141050be0a08424182159040c1cc1820410a0c47428201e040c078103046040c17c103041060828010f109040c3482820820a08000185 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b30 : Block (10^30) 1342614 1393754 136745472471736906009 :=
  checkedBlock 128 1342614 0x1180a08154282069040c2f81820cd0a081cc18b140060823018601e0a082a828201406080c81822300e081541821db2c0c3d4186028040c64018f168040c1b81031040414af03031a904143ac282078042808c10d0ff0a0c2a81030b4040c050103014041412c1030910a080c81050be040c15410a0320608078182005061c078103122040c99c10305f06081e010500504140b45820910a0c6cc18226204146b81030550a0c30c18518b041411828204b0a08064105014060867c1860d7040c1a41820960428028105091040c104782014040c3fc10a0230608258303023040c1cc1820aa260ca64103023061405028300f040cbf4182023040c334182127040c5282820b90a082f810307d0a0c9b028224e06085282820371a088c01050190a0c4b018205a06084b0185078060810418206e040c15410304b0a082f870308204142a81034ba0614a141030a0060803c2820140a182801031ea0e0c37010a01e040c41018300a04142e410300506080781050410a0c08c18209b0414370382145060826c1030eb06081541031630a087f810709b045026c282082040c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b31 : Block (10^30) 1393754 1437934 127848544696196253302 :=
  checkedBlock 128 1393754 0xc30608c1c105005060835c10a0230a08410103023041403c2820f50a0c50018206406081a4182073040c014282087040c2f818206e0a080781821cc060817c2820a0040c61810300a04144c41052030a081cc1031130a080147031a906141681030190a144d8182037060812c1031401608014182091041426c18207d043c21c28205a040c60410300f06081e01051130428e9c582091040c2a828204b0a084b01030aa040c0b410b028061c3c018205a06082e418201e043cce41050aa061416828205a0a081e028212c0a080dc28206904143fc18215e04281a428305f140812c10500506082bc105014060862c182041040c0a018200a14081f4382181041826c1820780c0c21c1030140e0819018207d0e081901030640c0c1e01050730a140dc18202d040c5782820be06080a02820460c081181820192208410105217040c154186082040c17c10509106083d42830aa060c6cc18202d0428064182122040c4241050aa0608118182032060812c1850c306143e8182226060826c2820b4040c3981030e10614078186082065812c18200f040c51418215e040c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b32 : Block (10^30) 1437934 1489214 119451775986342486197 :=
  checkedBlock 128 1437934 0xb4061434818210e06142a81820870a080141030e606085b4185055040c1cc18500f041449c1820eb1e0c1681820c306080a0105028040c5c810305004145f0103069040c5781820a006081cc182041040c26c18212704142081820050a081f41035c806083341820050c0c0c818204606084b01820be06081f428201e040c758103078042838410505a06142d01820c30608a141070820c083fc182041040c3c0182145060847410310906080dc2831c706081cc2831c706081041030550608258103069040c4b028203c14085282830190a08028105014040c0a0111019040c21c28205f040c30c1820f5040c4101820b40e082942830d7040c140182041060801410306e060855018201e06083981822a8060829428208c0e0c5c81031ae040c118105037040c0b45020140a0c99c1031c706083c010501e042c67c1050eb06080c81030aa040c21c1870d7060820828303204142085833250414b5418218b042816828205514082301051f9040c30c18204b0414334282032040c12c1050c8066835c502163040c1f438211d040c1f41821c7043c0c87820050608000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b33 : Block (10^30) 1489214 1538964 111652900195133792223 :=
  checkedBlock 128 1489214 0x7d06083d41031b306082f81031e00a0c0f01050690c0c07838206e0a083fc18202d04185141821040a0c4d8105127040c0b41821bd06145dc182019061430c2820141c0c4b010511d040c39818203206081cc28203c04140b4105037060808c1031220608c303820a50e080dc2830f0060820818205a0a080f018202806083fc2820870c0c0c82820690608618103069041471c1820dc04140281030c30c0c6b8282050060808c28200f040c0501820a0060844c18202804141b8103019042c39818223006140782822ad26080f010f04604140f010316d040c49c1820b404140a0103096040c460283087042830c182078041c17c10502d14083fc2831a40a083e850205a06082a818509b0a081a410504106081b8105046040c6cc10a0c806081e05021e00a081cc502253043c17c182096042c2a81050e604140dc10310914089b010a0be040c0a0105032040c05010a0550a0c0141820550c0c9ec2820b9040c23018220806080f0182055060862c28312c06085141820aa0c0c2081030410c0c06418219a0a0c104103028060823018315906082f81052760414000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b34 : Block (10^30) 1538964 1599374 103961785387192935265 :=
  checkedBlock 128 1538964 0x14506086e01032b2040c24418502d0a083841030780a08064382172041c0501030cd061443818205f0608348107055041458c28223f0a0c0a018207d0e0c2a81031180414348103055040c5a028212714081a41050320a1c73028201e061471c1820050a0c1541821040c0c0c810309b04142a8502122060c4881820a51a084ec1031860e081b83820b9060812c1052e406080a028206406140dc1820fa040c668185055040c2a81820a00a085001822300a080c81821d106086a41050280a0888418220d040c5b428206e040c12c10511d0a08104105104260853c1821a9041c80c2822bc040c73010300a0428168103005040c56418204b04140281820780608b4018207306086541031e50e083ac10301e160856428200f040c3fc2821810a0c44c1850be0c0c3e810b078040c05010303c041c3fc10500a060826c282023041406428204b041c14018525d0e09234103019160816810a212043803c2832bc14080781820320a143c028208c0a0807828211806083202820230608adc10510414141cc182069040c35c3821cc040c4c43030e1060808c1031d60614000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b35 : Block (10^30) 1599374 1648064 97190650175358505185 :=
  checkedBlock 128 1599374 0xff0414064182136040c30c10302d0a082bc1030ff060821c1051a9060871c28302d060c12c1050d206082f81820b40a080505020190608050103082040c4b01030a50a0c1682821220a0832018205006085b438200f040c2082820370a0855010520d040c1542821db0a0c23018700528080f0103028040c258103087040c17c3822a3040c3341820e61c0c16810314f040c834185221042ca8c502005040c1f41820aa041c6041031f406140782820552e080141050640a082f818b03206085dc18500f04340c818520d0e0821c30303c0a0871c5051a4040c190103019040c1cc1820ff040c1b81820aa0a180c85821fe06141e01821540608014282032040c640105131040c1cc182069040c2e4182046041c07810303c040ce9c10302d06142e41050730a0824418a00a06083fc282104040c0781030eb040c564282023040c1a41820f5060c24418b122040c0b410503c060816818207d060849c1050280a081901821220a0808c18214a042830c10505a060803c18217704140a01850c306080c8103258042c1cc10a01e06082d018d13106080b4105127061c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b36 : Block (10^30) 1648064 1705314 90866585102636264597 :=
  checkedBlock 128 1648064 0x1270a0c2bc18209b040c1cc1821ea040c910103064041444c10319506080141050a50a08410103064040c26c10305f0608230105078040c1b8103055040c30c382032040c050103055061411818200f0a0830c28334d140816810307d060c1041850050e0c08c28232a0414488105343040c0501821fe0e0828050200506081b8303136040c0dc103159060862c10705a0e0807828208c14082081820d70a086681030c804142581030be040c0141050960a081b83820aa060885c18211d040c01418304604144881030c8041ca3c103131061430c28300a14084741850460434168103082040c49c1031f406082d02821c20e081cc38201e041406410f06906083d410504b06080141050c3140c17c283014060882018212c06081181820be0a0821c1821a9041462c682082040c2f82830410414cbc38201e040c67c10300a0a080dc1820f5040c0c81971450a0824410516d06081b81050ff0a0c1b828203c06080281821bd0a081cc28a02d0608d2010300a040cca810303c040c11828313b043cb7c18638e041416810319f040c3482820500e080781823fc0608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b37 : Block (10^30) 1705314 1764674 85176887060900431839 :=
  checkedBlock 128 1705314 0x41040cf3c18210904143c01820410608730105050040c17c1052850e0821c10326c0a085f018200f06081041051130a0810410303206083ac382087041403c185140041449c10301e06080c818216d0a08cf810303c04141e01050b90a3441028305506084742830e10a082e410300f06083e81031540a0c0b4105091060880c103104060803c382104040c4b01031cc040c0f0303014040c9ec1031540614a14182064040c15428305006087803820640a0924818207806082a81821cc0e0878018216306141041030dc0608050182055060812c1030be06081f4582168040c9c41050280a082e41860ff040c2f828212c06083701850f0060866818203c06089741860320e0c08c103069060820810500a040c0dc303078060866818504114080c810300504144ec2831090c144b018212706084241831f40a084b018201e06081f418223004143fc28306e0e081cc18206e040c050105055041c1e018211d060c078103154040c0c828321c040c0f01031db041808c782082040c3981030e6040c30c10504b06081e0105208041c21c1030e10608ab41030871408000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b38 : Block (10^30) 1764674 1817514 79980210019746090204 :=
  checkedBlock 128 1764674 0x6904140141850f0040c19010314a041403c1853110608064103014060835c282203040c0a0185032060947818240b0a0844c10313b060801410304606143701820ff0a0812c28312c0a082e42820e1040c2a8182087061835c18a1270e0810410504b0a083ac10308c061802850201e060828018601e0608064182109040c49c182096040c35c10305506141cc10307d0a082e41030cd0608a1410340606086cc502168040c0c8103104040c2f8105221040c7d01820eb0e0825810a055043c1681820550608320103087040c2e418310904142f81820d70a08078103028040c1e0103087040c30c282014040c1181031220a0c10410318106082941030aa060808c1820ff1a0c30c282014160c37010305a0a0c17c10304606080b45021130a0c7a818201e0e080f05020820a08140185280140899c182118041c16810307d040c35c1910280a0c47410502d060817c1050961408654282055040c51428622104148d4185046040c050283082040c11810306404141a4103082060861828207d140820810307d04180f018208c060808c186050040c1cc1031c70a08000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b39 : Block (10^30) 1817514 1883124 74909522654436247151 :=
  checkedBlock 128 1817514 0x12c040c5b428305006085dc3021ae041c690103087040c3ac1822e4041470810321c040c60410305a3a0815438300504149c450201e04147bc10a041060808c2830a006083485021f40a081901820be0e0c0f0182055061835c2832a306088ac10a456060819018202306087a8105046040c26c1030960608244182037040c2301820b40a085502820af061437010305504141f418504b040c1403820c306083ac1030e60a087301822210a082941030230608118105064040ce2410307306083c010311d0a0ca64683046040cb1810305a04143c0103037040c07828211d1a081401030a0040c870283195040c424282014042c320283104040c14010516d040c3c018218b060806410b36b06089881050eb040c078282023140816810328a040c37010511d040c140182334061c384182122040c64010505a040c08c10303706081a41030640608014282172040c7e410343806082bc182069040d194182050040ca1410508c06082bc282073042c064182069040c0f02830640a0817c1820c8040c29410307d0608294105163060812c10302806082a82820af0608000283 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b40 : Block (10^30) 1883124 1938974 70241592286580028705 :=
  checkedBlock 128 1883124 0x19a0608154182078040c26c1030b40608064186064040c05070333e040c0b4105023061429410300a14085141850fa040c6a428300506081401070730c0c1e018201906140c81830aa04145642831040e08924182285040c11818202d0a08ed8103028040c9242830e60a085001821310618208103127043cd341820f50428244282096041452810a11804287581030b906145b428209b040c20818200506081e010a00a042c0dc1030690a085a0103203040c66818228a06085f05020ff060c62c1030050608258283005041451418212c040c208283055041421c18205a040c848183064043c168103046040c0c8103046040cd201030691a0c28028206906085b410505f160839810302d041412c1850b9041430c78227b040c03c182028040c08c28300f060825818316d060cc1c18205a040c9d810303c040c3e810314a040c0a028307804140c8105154040c0c810a028040c2a8105127040c1a4182118042824410324e0a08050183055061402810307d0a0c500182028061829418204b040c26c18203c041467c10d0c806080501820eb1e0853c18501e0a08000283 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b41 : Block (10^30) 1938974 1991084 66269297310614233669 :=
  checkedBlock 128 1938974 0x7d0a0c0b4182055040c1a4282190040c2e41051f90a0830c10706e06141182821630608780103046041460410318606081a418505a043c2a81050e6040c384103023060899c10506406086681820af06081e0103032040c25810d041041411828208206140a02820190e081041052491a08a6410307306146041030d70a080c8103037040c10428201e040c2a81030640428168103019040c014282087040c294182023040c16818206e061c0782823660a080282821360608294182069040c7941820af04141cc182181040c2bc1820e1040c17c18202d041426c1820a00c0c5f010a087040c0a02820960a14190186127060819028314a041480c1070be0e0904018500a0a080dc18208c040c140105032040c6901031a9040c29418203c04280641050870608474103055060850028303c040c1cc10300f0a080dc10310906080dc10308c140838418205f040c104192159040c1cc282087041419018509106088e8103122040c3d4103393061412c10528006080b4182082040c3ac10323506189241031680a0826c18205a041430c10505006081182820550618000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b42 : Block (10^30) 1991084 2044384 62861547510177674232 :=
  checkedBlock 128 1991084 0x69061458c10515406082d05020410e0c2301030f504140b4282055040c03c2821bd04282a818205a06083fc182005041408c58215e040c424107168060850018232506180501830e10414500182168140817c3820d7040c0141820e604141681060d2040c17c1030e606082082820780a08014182064040c3ac10504106086e01070410a0c4241820eb0a0cc081820c314082bc103014060847450200a040c7581051f9040c12c182082041405010315e04140502830a0040c1901031a404141a4105032060807838208c0a08474182023040c168182082060805018203706140f010303c040c56410306e060808c1822cb040c0b418238904140f02820051e084101030320428870283078040d27010303204283201031c7042c2941852a3043411818e0eb060835c1030280608050283271060829430304b0a083c01030c80a0c1541030690a0c8c0303005040c5001870a01e087bc182087043c0a01820140a0829418213b04285a018204106082941031400a08140183087061426c10a00f0a08320103096040c0dc1831270e081a42850fa060837018226c0a08000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b43 : Block (10^30) 2044384 2089034 59937074993427323475 :=
  checkedBlock 128 2044384 0x14f06084d8105037040c02838204606080dc1820c8041499c1030c806081901860c8060830c2821220414258283005040c0a018203c0a0815428219a04140501030c3040c168182055060826c28510906083841030fa0e083fc18206904142a81821b80a080c818217c06083ac28204604280641030230a0802810312c040c87030306e0c0c10410308c064c12c7820050a0c5b41820870414190182032060810418502d040c35c282483040c3e81820141a0817c182028041c50010303704140a01821400a08294182019040c12c282019040c244185037040c014282096040c1b810305a04140641050c8060812c18200504145b4502073040c140582172060830c2821e00c0c10410309606088d41821a90e0c1181820c80e081681820eb060844c1030aa06083341820a5040c1b81820500608370502131060821c1030910a080a0107032040c118107168040c294103028060814028210406085c818e069060810410303c0608280182023060c02810a136040c12c3030f00a084d828208206380a018216d1e085641030fa060814028203c06085781821a40614000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b44 : Block (10^30) 2089034 2142384 57176517806264176873 :=
  checkedBlock 128 2089034 0x5060855010517c040c0a0105037040c08c282037040c0c868200f06085141030690e086e03031040a0c67c10509106083701030dc06281a410300f06080781032da040c05010306e040c28010705f040c99c18209b04141f42820dc040c44c283186060853c18229904384742830780a0c12c103091140806410516d060806410505a06080dc1830460a0c17c1051270e080641050190608014103064060821c282145040c25818204606145f01820b406181f41820960a0c4c410311d060829410300a060805028202d060803c10304b06087bc1030a006083fc28201e040c6403050a504140dc182091040c0f050201428080a01822e40a08528182096060c1a41820b4040c3ac1030f51a0803c103271060808c1030b906085141070460608348282122140815418204b04142f828201e063410418e0280a0c0c810a1e0040c2d0105005040c1f4182307042830c1820c8040c32010514a040c2d02830c8040c2e4103073061808c10310406181182822620614e24182122042c11810319004142441032bc140814018206414085141820aa040c2581051ae0414000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b45 : Block (10^30) 2142384 2193494 54525433358808906110 :=
  checkedBlock 128 2142384 0x1130a0821c1030c30a0889810303706280c81820e606080dc28202304140782820be0a0c0141820c80a0c29428317c06081a4182037041c1a4182005040c19028520306083fc10720306082081030ff0428d9818508206080a018200a0a087a81821090608398103118040c30c1031e50a08028103267040c05028225806080dc182014040c9d8103023040c0b418513604280141030c8060894c282195043c0b4182118041421c10312c06080dc182028040c1a410a00f0608334105118060849c2820c304141a418201e042816810508704146a41820e1040c07828206e0a081045821a404142f81050af040c14050215e06082a82850e10a080a010306404146a4103055060810410515906080c81051680a0c258383014040c17c103028063814018204606082581820d206085f01821090a0811810320d040c8d428206e041428028307806145dc10704106083e810306e04141b810305a040c71c10321706083ac10301e0e0841088215906083ac1031090a08258105113042802868201906087bc105032060807818509b0614014103028060838458204b040c000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b46 : Block (10^30) 2193494 2251964 51940565647682990845 :=
  checkedBlock 128 2193494 0x5a0a0c02810301e0414aa010a04b040d39c2822b7041411850200f061408c10a2850a080141030690608208103069040c1a438215404144d8105154060c1681030a50a0c1a4782096040c3343036310614190386041040c01418219004142f810303c040c6401030f0041c21c1052d0060880c182050040c1f410301e060814018217714083ac283195060847410a1ae06080c818230706084c41031b3060838410b00f06140c8185028040c56410503c06083d41821e0040c08c38312206083e818202d06081f418325306084ec103019062c21c30324e140808c18206e04283c01030aa040c2bc1031720a0821c1820cd04284c418203204282f81032a80414028305019041408c18201e041c280105037040c2a878204b06082f81833481a0c69030314f0a0c0dc1820cd0a0c4741850b404143d410508c14080141820d204146e0105014040c2a828304604140f0103014040c42410a04106085a0105032041c938103041040c3341860b9040c0501850370a082081050c3040c32018208706082441051cc06080f06831360a08a00185046060826c78201e040c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b47 : Block (10^30) 2251964 2316744 49088596859869827677 :=
  checkedBlock 128 2251964 0x1e040c2941030190608b5428307d06082a81070a0040c2f81141e0040dd8810326c040c5641050eb0618118103172040c0a010d082040c2443031900614168182181060838410300f0a0803c78305a14080c828322106085b41052030a0839810304b041cb7c18210404684601030dc041c0c810308204140dc10311814080f018204b06081401050f02e0c3843830230a080b410305506084247831c706082e410301e060811818201e0a0884828205a06080f018205a06083fc182087041414018207806141f418200f040c0143820be040c17c103041060826c1050a50a0c26c1030d2060826c182163041429418219f040c0b45022620a0c34818528504140b418d04b041461818504606141cc1822da040c57810a019040c334185253040c0c828211806082582823a20a0876c2820c8041c2582830820414168105041042825828239d260838410a06e061424428203204285505830c304141401820ff140858c303087060842410505f0608168105073041416818232006093601822b20614758182055060810410303206184245020a0041c94c1030aa0a0c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b48 : Block (10^30) 2316744 2368234 46671150254040272855 :=
  checkedBlock 128 2316744 0x640e0806418502d040c2f818205a14082d02830140a0808c18203204141041031b306085641030fa060802850224406143c0182069060812c1060550608104583023060892410506406149b018218606143ac185109040c564282023040c3341830dc0a0c4741050ff061810410f0500a08b401820d7060829410505a0618370182109060855010307804284b01050a004283e81033520a0d14410522b06080b410302806081a428201e0a0c15478301906081e0103005040c07818b04606144741820e6040c10410a0410a0812c10303706081f428508706086541030f00608438182037060808c2831a906084b01050dc041c14010303c041450010517c0a0c03c1030dc0608c80502087060819010300a220c410107014040c32010316d062c8fc28206e040c154105005060867c105005060849c18501406089381820140a080c818210e0608118182037060812c1030500a0808c182186041429410512c060817c182186040c140283032040c30c10f1c70614050105140040c564105037061407810305a040c41018304604140f01032cb040c1b86820dc0608000382 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b49 : Block (10^30) 2368234 2418664 44726814368500124930 :=
  checkedBlock 128 2368234 0x41040c07818224406080f050204b0e0852828301e040c668103050040c16810d07d0414320282064060849c2820370614294182028040c37010314a04141e010502304140c828205a0c083981821bd0608758103113041494c2820ff04144c41821ae040c0c810515e0c0c01410333e060825828211d0a0821c28301e0e081685021860e087e4282096041408c10a0730a0803c10a09b06080a010312204141b81030f5040c208185005060870810501e041428010508c040c10410504b0a08668103014040c0641851450608140103023040c280182131060817c1051130a080141050af0608564103028060880c2822a3040c35c1830d706140a05020a006081042821c7042c4102821400608ba4182014040c25810509b04142a82820dc060852828208c0a080641820140a0c870103014040c334105082060806428202304140f068237a0a08a001820690e08410385014040c028114087040c4601821770a080a010304b041444c185050040c26c1030f5060805010300a040c08c303019060808c10316806080c82821040608064282055041408c18223a0414000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b50 : Block (10^30) 2418664 2477774 42695818089075771782 :=
  checkedBlock 128 2418664 0x2d040c1542820eb04280f01820b9060833410704606080c85020a5060847410317206086cc28206e040c1541030730a0821c1050820608b4018203206082bc18205a040c6b8103096040c12c1031e51e085a0103177040c12c282140040c028105122040c1041050691408014103195060c2081030eb040c71c18205f040c3c01821e0060803c1821b8040c26c1050c80a0802818206e16082441820a0040d2e810501404140f010a0a0041435c1031b806145a028212c0a0857828205f060808c10a0be140c7a818504b06081181030b40c0c3ac10311306089241031b80a083e81820460a087301820550608438103064040c03c10a06e06146a4282177040c03c182145040c3fc282087040c17c282118040ce3828313104141f4282073040c30c3820370c0c5781820870a0806428337a061444c28208c040c0dc10a208060812c382091040c87018505a061820818506e0608e88182159060825810516d041452828214014081541820870e0c1b82820b4060864018202d0e080c8305181040c32028205006084741860aa041414010303c040c2a8103159041c000286 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b51 : Block (10^30) 2477774 2536324 40691234841970318495 :=
  checkedBlock 128 2477774 0x1a4040c30c10312c0a08104f8211d040c34818210e0608014182280041408c10313606141041820fa041c10410326706140a0185055040c71c383032040c1cc10b0e6060846018209106083201031db041416828208214083ac18600a04141f41031b3060805010316d061c474282159040c2a828206e06082d018204606080a01820aa16083d41820a004141cc1030b90a080f01030eb040c44c282069040c1681820af06081a41030050a088d41030aa14080f0182069060823018309604290b810a0aa040c7f8183023040c0a018605f060880c1070280a083e81850af0608cf8283091040c1685021a40a080782820e60e08294182203040c26c182046040c1401070190a0c26c18210e0a0c17c1031ae0608104382014040c21c10f05a061405018601916081e01050a506280dc182014040c07810506404280c810319506143d41851090e0cd341853700a0c16810a190041c16810305f040c24418206e040c71c1070b40a0808c3820dc040c08c10331106081cc1050a506084c41031e506081041031bd060c0c83030f0040ca2810331b041cd201820cd0608000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b52 : Block (10^30) 2536324 2592514 38915131300159232735 :=
  checkedBlock 128 2536324 0x8704140b418e0cd0414bb818200f060803c1030fa06080f0502069140858c2830cd0614028103069040c26c282069040c0281830c314082941031e0160842468207d04143c03820230a083d41031f4060819028220306081041030f5060844c10504114082d01030c8040c05010702d0a0c1a43820230a0c078182023060812c105050061408c502393040c1181820f00a08834282113040c26c28203c043412c105113060853c3032710a081401030eb040c78050204b0a080782830cd040d734185041041408c382064040c1f428300a06082f828206906080c81071a90a0c2081822120e0826c282082044c1a41030be06081a43820550e0c438182064061426c1824e706145501820230a08690103104040c4d81051c7040c1041860d70a0c97418209b04141682830410a0844c183226060821c182226040c2a8103073040c1542820be042830c10305f06089c41051b306080a01030dc040c5dc10b02306083842830dc0a082f818208c06081f428208c0a0c3701030550c0c3701820b90608730105159040c294182046040c294103122140801428202d0428000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b53 : Block (10^30) 2592514 2649084 37214566963058338024 :=
  checkedBlock 128 2592514 0xbe06085001830f506082a86830aa040c4101051ae1a0c08c10501e0a081cc282055041449c18201e040c01410318106080f030302d0a0c8349820371c0c2301820960a0807828200a0a088d4282069040c26c18233e044c1a41031db140882010501e040c0f01030cd040c08c382078040c5dc103050060801418501e1c0c2941030aa0a082081820fa0a0819018508706080f0103163040c7f83820f50e085b4103091060871c1050e606183e82830d706080c83030cd060c73028203206080a068201406082442831e504142bc28203204140dc103019064c5dc10314f060830c10a07806081401820781c0839838200f060853c1030370614348103019040c0782822ad0a081041050281e0808c1853c51a0cf6418205a040c03c1030730e080a01050c3040c39818223506181041032a3061414010504b040c4743822260a0c398105037040c14018227b0a0826c10302d061856410708206080f018203206088701822cb064c2581030d7040c2bc1860dc040c2a8103131040c2f818202d06081cc10311d0a080781030cd040c49c302177040d5f4182046040c000107 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b54 : Block (10^30) 2649084 2707364 35695902629288439568 :=
  checkedBlock 128 2649084 0x36b060807818528f041c2e4182046041c168103082040c2301030dc040c6542830be0a080c81821950a0806410305f062c0dc1030c8060844c2821e0040c0b4103037060808c1030d20608064182136040c29410a02306184743831c70a083ac10304b0a0826c1031040c08104182064040cc0810a0410a0c1181820b90a080a01033070a0c37018205a06080c8282037061453c10318606082e418500f040c48838209b06084101052030c0c5b418202804142e410309106140dc10300a14085f01850640a0c1181820e106084741031b306080141031ae0614514182145040c4741820f0041408c1051720a080f018501e0608d9818b159060806410a0b906085282850870414384182073042c244182384040c0282830a0041416810303c040c67c1051860a0891028205506083701031cc0414e241070b40a0c7f850204b0a085641031450a0803c105037061407810318b040c26c186014160c3e81030410a0c53c18201404145c81030d7041c05028208706084241030690e0c398303005040c2a81820f01408d8428208204140b410307d060842410d0be0608000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b55 : Block (10^30) 2707364 2772104 34204490115235986373 :=
  checkedBlock 128 2707364 0x299060816810b2b7041c6b8382348060817c1821d60a0c58c103019140855010506e040c2bc1050780608104182073041c0641820d2040c0c8303041040c07818207806144c418240b040c7302851fe060810418512c040c33468306906085281110640414e9c1030aa060829478208c1c0c884103118060871c182154042838410305f06081041050820a08a141850050628fc87021ae0608474282096040c9241031040a0c334182087040c5282821a40a083ac282069042803c185122041c064103050060862c282140040cb7c10510906141a41030be0608aa06820230a082e410a02d14085a0283140040d2201030ff04143341820a5060c35c18231b06280dc18502d040c1a4182055060c0502820c8060839818217216081b81821db0a0c42418a0ff06080641031040e081a4182096040c0b410304606085b4382014060c52810511d041405018200f140810410303c14085a018205a060862c182168041c0f0105055041c1a418302d040c2801821540a080501820b40e083ac282069041447418207d04140a0502023060879410314a06083201820be0a14000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b56 : Block (10^30) 2772104 2831544 32596129450616335828 :=
  checkedBlock 128 2772104 0xa506082e41050910a080b410509b06087bc2830550a0832010a0d70a0c870182091060c5a01031590e0c30c502028040c07810500a041447410310406080141820280a0c1f41050c80a0902c1820dc040c66810308c040c48810502d040c21c2820d2040c488283190040c1e02850460c0c5001050eb040c5281850d706080502830b4040c02810306e040c9d8103014040c168105014041457828308c040c60410510906080dc28337006081cc1820ff0a0c2d05021040a0880c182073062807818216306088341031590e08154106055060892410303c060830c1822a3040c26c182037041c42418209b0a0c3701820550e080f010501404146cc10300514085c81030a50a0c3ac2821a4041416810a299041435c28205a040c618105253040c12c2820af040c15418203c040c0281031bd0c0c4381870dc06142a8182082061444c18312204141a410301e0a082302823bb060c3c01030d7040c35c1821a4041c25810505004141f4103140060855018609606082f81821040e0848818209106140641031810a0837010a109040c30c502104040c0f01832df040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b57 : Block (10^30) 2831544 2893274 31151259802353420125 :=
  checkedBlock 128 2831544 0x2d040c6f418201e1c0c8ac28301e0a0839850200f060805010306404148fc10302806080a018203c14087802820870a080b42831130a0826c1030cd0a0807810301e040c2a81030be04141901030c80a0c21c1030a006081682820051408168103019040c41028214a06080f01821ae060c08c3820b9040c424182064040c0c81030eb040c02828520306081f4103073060805010302d040c5f01821c7060883428303c14080642820f004146181050ff043421c182131041c8d428204604282081051a90a0c11818200f1408e60103078040c26c1030c30a1430c10509b0c0826c10313b060823010314504143ac182226040c410107005040c5dc182299040c26c1852260a0c17c1070aa0a08294182465040c03c182177040c0141831ea04281a410319a06088d418506e040c37010a037060c29428205f040c30c182064040c3481030dc0a0c61818a12c04142a811e0460a0c05010509b0e143d4182186041462c10b04b140814030320d040c87018217206093d8282244061461818206406082f828212206088ac2820730c0c8201821810608b90103019040c000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b58 : Block (10^30) 2893274 2949044 30017900161653874284 :=
  checkedBlock 128 2893274 0x41040c30c1820e6042811828305504140c818200f0614bb810704b042c2e41820eb0c0c0781861270618618103023040c21c18208204142441830a514081047830d206083c0182082060803c282118040c3201052ad040c53c1821590a0c2805021c2060801418516d040c71c1821ef0a140a01860af06081b81030f0040cd341031db06141a4103032060841018e0230a0810410304606141f418205a041408c1070230a0820810301e040c0f02830460c0c08c1050410a082a81030d204146a41870500a0826c182370042c488103019043c21c18218b040c89818211306081cc10a24406086a438204b040c0b41820e6040c0641051cc0608014283082040c0281031e0041452810702804280dc1030a00a0869018216806083c018209b0608370103050041c1f410301e060924818216806081cc182064040c848105041040c2581820e606080781820cd060841010305a04141041051310a080b4103294060838418205a060c01410306e060807850214f0e0810410503706084241033480a0842428201e04141a410a01406082942821b8040c0141030cd0614000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b59 : Block (10^30) 2949044 3002464 28894666227679081861 :=
  checkedBlock 128 2949044 0x28040c1901030b904283e82820c8060812c28217c0a0c6041030910a081681050e6042c19010300504280dc28208c0434f3c10301414080281821a40a0801428201e040c1181030dc040c58c10500506080dc10514a0608528182087060830c1030a006083982820730608244103122060820850205f060847428303226083c018200f06080c81030410414b7c582118040c06410702806086902821a90a080a0103087040c2a828211d06080c810316d0414474282087040c3843820af1a0c1401820280a087f82861d10608f3c1051a9063c1e01031c7040c0c8282172060862c1822ee041415410b02d060829410500a06081b850205506080dc2830370608910103082040c30c10500a061401418226204281a41030b906081b81050140a0c0501031ae042855010505a04142d010300f040c17c382104040c140105087040c5b4282186060c1541030960a082bc28219a0414078103041040c244182096040c23010316d040c91028505f06080a0105136040c44c1031db060808c10322b06081681031ef040c5a01821cc0a080a028200a06183e81850500a08000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b60 : Block (10^30) 3002464 3058394 27834790384194937565 :=
  checkedBlock 128 3002464 0xcd040c1f418203c040c0f02830960a0c0c8303195041466818232f060817c28305506080282831bd043405018201e061830c18219a041449c1030b406081a41820910428320182019060815410309b0a0835c1831a406080a0182050060c02818200f06084ec10305f06086181051c204145c810a041040c064185096040c14010305a041408c10a0fa0e0811818249206081f418200a0414294103159060874410307d06080a010507d040c438182050061815428201404145dc1030550a0807810507d0414118282307060812c1050dc060811828201e06084b018202806081e018214a06080c818210406086682820aa06081541820d7040c2301850d20a08a7858205f061835c28301406080501851680a081905020d206140501850e10a0807810307d0a0c11828208714085782831e5040cac8186082060816818202306094001050eb040c1cc186091060c3202820a506087301030dc040c2a810507d0a0c1901822940a084742823a7040c0f01820690608938103087042891018503c06080a02820640a080a01824510608154103127060817c10312c0608000185 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b61 : Block (10^30) 3058394 3117074 26835143989134878602 :=
  checkedBlock 128 3058394 0x2d040c23018208706142f8105032040c01410504b0a0828010301e04140f010700a04140141030b406080a018216306087f810300a04140a010b09b040c230182005140814010310904280641820be0a0c6541051ea064428018205a0a083d428216d040c2301821400a080501821450608758103172041c4741030e10608640103046040c4b010504b0414654182032041458c10342906082bc105055060814010303c040c6181031a9040c0f01851a406080b4186159042c03c182037041c4b018216806082801820500e0802818207d0a0855010309b040c70818208c06081a4182145041c03c182127040ce742820d704155b85020640608c9418200a0a0c08c10a1040e080b41820dc040cc803830be040c4c4103140060812c18b055041c1b8182014060812c2820c3040c0dc502064041c7e41033c014082442821ef0628a641850c30a0c0142831f4040c1b81050a00a0c208105104040c2e410505a0a080c82820c8060882018230206082a81850050a081901030550a0c62c1820410a0c1b818515406080641820550a0c4101820140a0c0281820d70a08000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b62 : Block (10^30) 3117074 3184554 25823063385936704223 :=
  checkedBlock 128 3117074 0x2030414230282163060826c1031c20a080f018203206081e01820aa062c2f85020b9060835c28303c06087a8182145140835c1051cc1a0803c18506e042c8c01031e5040c30c18501e04146b8105087040c69018323f060801410709b1e081541030f03e081042820aa040c5c81050f5040c6542853c004140f01051c704142a850223006080141824c40a0cb681030c3040c0b478249c0a0c6a41070190a090cc1051a9060801410528a140862c1820aa04140a010327604140c810a0aa040c29410501906080c81033de040c0781030a5040c17c1820d70414a0038204b06082bc10705006084101821180a0830c1820af04140f018203c06083fc1822cb040c02828204106140c81030eb040c1905821950608514105032060c0dc18612c040c3d41032c60a180dc2820b904143702830b4062c7f818518b06085a14830aa0a0c07810319a040c41010a069040c43838207d0a0846010306e040c5b4103096060808c182348040c6a410300506085c8105073040c08c282023040c21c18517204140c8103186043c0f010a0c304140a018505506088c010301e040c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b63 : Block (10^30) 3184554 3237404 24834597174431962012 :=
  checkedBlock 128 3184554 0x5506142bc10305a1a082a828211306080141850820a0c4101821d10a083fc10305f0a0802810305a0a0c9c410309b0608028283078041421c10f03c060848818e0640a0848818509b0a083201030d204140141071720a085b41820aa040ce9c18314506080b410302d0a0833410311d0a082bc30305506084c4103307060862c1030be060808c18224904144881860050a080641030690a088981030aa04283c0103055040c0b41820cd04146f418200f040c988282028060810418209b04142582820730a081f41051a90a0812c1030ff06081f4183046060815418228a0a0c3341031180a080281820b9060821c10508206081f41820960414370185023040c0141861950a0c08c2831d1040c0f01820be06081e05020910e084101071bd160c2941820050414154282096042c0dc10d05006086e02820d20a08104502069040c834182096040c03c10309b06092e810a0a0040c2f810300a041424410502d0a08ff0b0319f040c1181850b906083c01070aa041403c58310e0a080dc28209b04141a42820a0040c46010a041040c0c81850410a086b8103078040c000283 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b64 : Block (10^30) 3237404 3287504 24099637885480885161 :=
  checkedBlock 128 3237404 0x1c704141f4282195040c6f418219504181682820500a08050183078060858c1852bc040c2e458300506082bc1051cc060c0f05032cb0a0835c1050050a08b0410301906091583030a5040c06450201e041423010a037040c1181860cd060815428316306080a01031b3040c24438324e041462c1030a5060801410307306183ac1030dc0a0838418d05f041c0505020b406080dc182032040c08c10306e06141183821ef06143ac10501406080141820820414fa0105186040c3fc103046060c11828210906080c8103069042808c1860280a0c2a8105019040c1f4182069040c064283028041489810317c040c0641030aa140837018200f0a0873028304104142582820640a087f8182005060855010330c04285781071f4040c0b410303c06083d41820410414140382190060823038201e06084ec1820cd040c6183820141a0843818200a060867c2820b90414334283064041426c1030d7060823010300a040c0b410314f0a0c08c10302806080641820460a0c44c10501916081f42850550a08168105046041403c10305a06081f418206404141a41030960608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b65 : Block (10^30) 3287504 3346404 23292108205397567322 :=
  checkedBlock 128 3287504 0x16d0a0842410315e14081b81823a20608a501850e1063c0f010b25304140f01820e6060841018207d1408654103050060864018206406083e850218606083341820b9040c0781850b406081cc182186040c640103019040c16818604106080a010304104140b45820af040c1901820aa060841018212714082a810a0c30a0c50050202d06094f01030c3041421c1821ef041411818238406081181821c20a084882820af06080641030be0a081f4182145041c0c81820aa060815428207d04140dc282028041428010324e040c1041030a00a185001820320614050282096060821c1820af040c140502055060857810305f040c1901820f006081cc182037160caf018205506083ac68308706081e01070f5042c3d428204b041830c18221c040c0a010309b160c5c81820370a089c41070190608140303032040c52810500a061465410305f06082441052a80a081a418e16d04142d03820b90a084241032030a0808c1030690608a00105028040c6f428508706083481051b3041c51418638e040c1b8283019040c1a4282055040c08c18205a04142081030af041c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b66 : Block (10^30) 3346404 3412784 22410084779964440296 :=
  checkedBlock 128 3346404 0x280060817c28227b040c0c8182046260837018b12c060853c18205a04146041070a506081f410301e061441018200a0e080dc186082040c1182830af042c3e818214a1a080dc2820500414b9010307d040c618182163060821c1030e1060cc801031c7041405050205506081a41030c30a081e010308c040c37010318b040c2a81821b3060821c1050910a081541030c3140847410302814084381820c30614aa0105190040c3fc1050a0060839818200506143e81030f504147d02823f206093b018206e0608e2428209b040c4d81820b9060838410a15e060803c28205a04144881030a0040c5dc1030190a14500113028040c5c810b05a040c03c10301e06081181821860a0801478230c040c3e81031cc0a0c1f41050c814082f818206414081181820ff060821c10315e0608c6c182118042808c1030b906190f42850aa060c30c18509604144c41051360e0860418624e040c53c10a0780a088202820ff06080141052d50e082081030b41a0c050283096060c280103082040c6041050320608514185082040c28030314a041c5781071630a0c0781851040608000382 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b67 : Block (10^30) 3412784 3473964 21580511792561721061 :=
  checkedBlock 128 3412784 0x17206082e4182122041417c103573060819018341a040c410103019040c0145020dc040c79410507306081b8103172040c03c28301414084c41820cd04141e018207306080dc383023061402810300504281a42820410e0c1cc182078040c11810306404286f410309614082e4503145040c10438201e041801410312206084885030a0060817c28219f060c3ac2821cc041c5c810300f040c12c2820dc040c2a810b0820c0c0a0107028040c0143030c3060835c183159060817c10732f0a08d341830a5060833410507806080281820410e082581030c8040c03c105087061411810a21704143c05020d20a0835c5820e1040c4b0182014060826c185159040c0782820500e080a01820aa140c0b418217c040c14010519f040c2941820e1041d6301860410608028105140040c370105249041403c1823a2040c89810303c040c0a028306404286901030a0040c9242831ae0a081a418510404140dc1030c30614938105005040c3c01820820608064282262041415410320d0a0810410308206087f82820280a0899c182276041426c1051270a084741050be0614000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b68 : Block (10^30) 3473964 3537104 20825199972581765261 :=
  checkedBlock 128 3473964 0xdc0a0871c1821860a0c07810328a04141a41030410608c0810514f0c0c07818205506080b428309614081182821ef060817c10518b26080781031c2040c230103082041c05010304104148702821770a0808c2831180608320502041060808c10510e0a0844c282087040c12c1820f5040c25818511806144c418203204143fc2830aa0a081181821ae0a080f018212206088c0382041060837010f028040c2d010306e0c0c24410331b0a083e830300a04153741030c30c080641030141a0808c18205a041414010511d040c2bc28201404141cc10508206084c418206904143701822b7060867c1050b9060852810a06e04288841030a006080b438214a040c2f810309b042841050202d060851410319f1408078105064043c49c10334d0a082581031e0040c03c10312706080dc683032060875828215e06083d41851ea040c83410a131061441010318b040c5b41820dc040c5a01051e0041c938105064040c910105163040c34868219f140842410505006081681862620a080501830960a14168182037061c8e8103050040c01410509b0a082a81031310434000782 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b69 : Block (10^30) 3537104 3602584 20093993442690093748 :=
  checkedBlock 128 3537104 0xd2040c08c1032300a08b181821360a0c2bc1851bd040c0782820eb140817c10b0050a0810410307306681b810306404140781030aa040c0b410509106084381030af040d14428203c04281cc10507d060821c10d145060857810301e04140641050280608d3478214a040c07810301e040c12c1030ff0609568103050042815410305a06091a81824510e082a810f0c30a0c26c282424040c1041030b9060811811306e040c0b410b08206183701820550a08f1418507d0a08230103041042850028203c0608244182113040c11818201e1a08a642821fe040c21c1830410608f00105005041442450201e041cf3c18512c06082081860fa06081182830a5060838410501e06087bc18501e041419010a19a040c1041050280e083701851720608a142821360a0c5dc10a0a506180dc10500f060841018300f0428190185109060801410309b060817c1050a00a084381820a506440dc18509106084b01030d7040c1cc182316040c1f410a04b0a08898103041041c1a45820dc0a0c2f818a11d040cc801820c30a082d01050ff04141a418226c0414d482830190414000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b70 : Block (10^30) 3602584 3656444 19406318192728120484 :=
  checkedBlock 128 3602584 0x4b0608078103055040c21c282005040c19018209b0a0817c10317206140dc18303c040c15410312c060805018205f14083fc103046060835c682005040c1f41851270c0c39818514f0a086f41050690a0803c1030b40a08050282253060826c103005060835c10504b0a08190283069041c1e0185041060812c28323a0e0812c582037040c6a4182069040c118382140061884828221706080a02830ff04142301850190a0835c10521c0a080dc28207804141541050320608a3c18205f040c12c18219f041c10418207d04141408821bd06089c410305f061821c1031cc0a08de81820aa0a0842418213b040c21d7820460a0c2a810a09b040c37018210e0a0826c282186040c15410316d0a144d8103104040c4c410306e06082085820eb06080a01030191c0c0f030208706144b010504b041412c1850b4043430c1050e606150b828200a06085f038202806081b82820be06080f02821770e088d410306906187f8105253041c1cc1821d10a0c0283820b906143981032a8040c02810f0af060c1902830c806080a02820d70614be0103118041423010300f043c000185 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b71 : Block (10^30) 3656444 3720414 18853684636501253667 :=
  checkedBlock 128 3656444 0x640c0cbe0105320040c58c1851400608244185032040c01410508c0a086401820190a082441051c706082a810b08c0c0c03c18303206087801851bd06144d81030be040c3841051a9060849c10314a06083fc1820230414bcc2820ff040c8e82821ef0608adc1030690a0820810a08c040c0f010564504146681820230a086a410302806082a818215406082301820ff061478010503c0614208105177040c154182127040d51818e13b06080f0105005042871c2820cd040c2e478207804183c028601e060c4241030960a0828028200a060812c18216d040c16818202d0a141f41050550a080f01050cd04147d0182041060812c2832670a082bc103078060819018609b0a082e410a0320a082e41830f504146182820690a0812c10300a1408474185019041441018204606083981821b306081e010d01e04284101070820a0c76c10d19006080dc28209104284381820320a0865418505a042826c10a1130a086541030b406081041820f504280f03822033a08118103131040c08c1821b306140a02820460608a2858210406088201820c306082bc1030140a08000302 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b72 : Block (10^30) 3720414 3781674 18194403255813036351 :=
  checkedBlock 128 3720414 0x7d3c0841010331604140141030c3060846010727b040c0b41860eb04144881821ea0614104182069041457818612c0e082d038206922080141030eb06086f410303c06081f4185285040c10428308c040c488105249040c028502023060826c1031630608b18283005040c1901820140608adc18205a040c46010305504280f018201e060819018204b0a080f010301e160c4381030730c0c1f4182050040c30c1830e606083fc1821590428064185172040c4c410328506083ac1030550e080641051db060c5142830b406080141820cd0c0c0141851c20a0c0dc103393060871c1051c20a0871c28200f040c1a41820aa040c3ac10f10906085f01031ef040c0f0182019060803c5831040e080c818207d06140b410501e1408ca838219f0a081a410a20d06140f0105190041c14010323a04140f01050a504143981820be0e0816818b0aa06085282820140a0843818225306080f01031a40a0c08c103267060830c10309606085a018233906081cc10503c0a0861838214a0a08294502005040c57818211306080b41030af0a08118105078060c7e41031950a08000285 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b73 : Block (10^30) 3781674 3845474 17630094887427872596 :=
  checkedBlock 128 3781674 0x2806085141820500c0c0dc1030960a088c0502014060cdfc1820aa040cf28105398060cbb810523f041c8982820e60618514282168041c26c10a0140a080c818200506080dc103050060832028217706086a41830e6060826c28201e040c12c103262060c7a8282028060808c18213604141401030b9041c1182820870609310107005040c6041820a5040c21c282041040cb7c28208c040c0f010a34804281b810511d0c0d0402820c80608028285019060866810302d040c4601821950a080c8105271040c23050209b060853c10d1f40a081cc1820780a0c1b8103109040c3e828207806081401820140a084241820140a1414018300a041c0f0103032040c2a811305f040c58c1820e1040c0a0282064060821c182046040c3fc10302d0a087d01030be040c10410333e0608cf818605f16082a810328a041c51438308206180f018228506083fc103096060c0dc182069040c24428204b04140141850410e0c294182069040c2e4282082061c01410313b060829410a16d061417c28340606081682820460a08460182078060853c182069042c34818614f0608000283 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b74 : Block (10^30) 3845474 3895344 17102026806183855382 :=
  checkedBlock 128 3845474 0x5040c0f018208706082e4105032060830c2820820a0c5001050ff0a0c2d03820f50a084ec1830cd0c081a41030c30a08910103136041c39810303204344d82830c8042830c103037140808c1050f50a081cc10308c14089101820be0a08c081821590e08ca8103028040c2f810709b040c104182041040c26c18208204142081030550a0c4c418607d040c1cc182064040c52810a06904140281825a50a08258105064041c53c1030f5060802810305f04284ec28204b040c08c28218b040c1401820870a082bc103041060825810301e040c2a8383069040c7bc1821c7040c514182195040c1901820370a0826c1050d20a084742820cd0a0c050182055140815410703c060821c18211d040c1541820aa0e0c2a81030a0041414010313104143702820730a140f01031cc040c10410302806083982821fe06081e01820320608564182168041406410506e060801418507d0a0c01418202304280783820230a08f281030fa0c0c15410501906083ac1030d706146a4103037060815410303c06140b418201404143e81031c704141a450201e040c1182831180414000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b75 : Block (10^30) 3895344 3951684 16665098077882154398 :=
  checkedBlock 128 3895344 0x122060835c282032040c5b41050aa0e082e4182046042825810301e040c190103104040c1901030640a0c3fc107122060892450214f040c0281820140a08aa01821540a180501820be06084d81821db0a08fdc1051040608f00185005061830c1032a81408168282005060833410705f06081681050a5041c1b818b05a0a092c02820371408640105087040c12c1821d6040c88410f10e1a0821c382294040c6f410345b060882010305a042815410a208060815428201904144ec18209b040c0c81821680a140f050205f0e0837010310e040cc1c2832d006084d818503206081a418604104140c85021fe06082301820a506143c0105154041433410301e0a0812c6820d70e0c07818204b06080781030dc040c2941030c80a080781850dc060808c282037040c61868205514080b410508706080a0105064040c190303023043c62c28202d041421c1820ff040c34818201e060857818208c060805028208c0608294182096041417c10506e14085f018213106140b458306e1a0c0a01820be140811818203206081f418e028040c0a010a104040c1e010f07d0428000502 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b76 : Block (10^30) 3951684 4020644 16118257956072567842 :=
  checkedBlock 128 3951684 0x352060860428209b0a0c258182041060c6b81050aa040c32010501e040c65428313614080f0182014061815450e14a04347d010528a0a0c12c10300506082d01053f2041572010303c061c15410502d060817c103023061850010323a040c2d0103055040c1a42820dc0a0c6a41050cd0a083981051220a0c49c10315e0a0826c1820640428230103023043c104282005040c4c428521c0a0c2f81030c804146b828300a041c10410310906082e41031ae06082081821ef0e08a00103122041441010301e040c0b4103249060805010321704140b4182082040c7441030870a081e0303087040c2a83821ea06080dc502244041c1a410347406081cc182186040c1402831b8040c46010b1f9040cc4450232a040c3d410303c06141e01860e106084b01050be0414348103091040c26c282104040c6541071c20a18aa02820731e0c2081051f4040c1401050460a0c2f810a186040c97410306406140281823e80a0821c18205504142581820af06082a830324e040c5a01070b9041c230382096060821c1821e0040c08c1030c80618014283064040c0f010311d0a0c000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b77 : Block (10^30) 4020644 4083944 15579318988032749705 :=
  checkedBlock 128 4020644 0x5f040c8d4182055040c668282028060853c382028040c85c2830aa06081e05020d21608aa0282320060802818208c06080c81861a40e08b4038212c0a082bc5820f0041c0a010518b040c0dc1822cb040c01428202d040c01418202304145282820c30a084c4103096060826c1821d6041470830307d040c07818208c06080501820f00a080647820410414028282136060810418228504144d818601406081f41851950a0c6f450219504140c81850ff14080281050b904141182820820a0820818202d16081f428304606081542820aa041401428305506082082831450414398282023060812c1031401e0808c1820fa041c898103005040c23018224406084241820f51e0c3ac1826c7040c2a82821860e082bc28316804141681050aa041462c103118060829450204b0a0c0f03820050a0866810302d04144101850b90a085501031fe0e0c320303082040c1cc10310906082301031db04140141821811a1c21c18219f040c03c6821630c0c4741820ff063430c1822170414c4418233404140a01030f50a1426c1824b50a140dc2821d104141681820a00608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b78 : Block (10^30) 4083944 4135834 15147549396303464252 :=
  checkedBlock 128 4083944 0x2d040c7301820690a082582830410a0c1cc1820500a0c58c10302316080c810308704284381850410608488283069040c6e0182154060803c182109040c370282041060835c283055060862c283023060810410a05a0a0835c3820690a0c17c18202d042c0781820dc0608bcc18214a0414280105041040c154182014040c258105087041419018200506080b41051540a08b04182005040c20818209b0a0810410508c0a08244182131040c0a018209b0a083ac1030730a081401051c7040c8fc1821a9041499c2820a5040c19028207d060810410306406088d42822a304742581820af061826c103041060824428302806145141821450a0c0c818516d0a0901818309b0e0c16818205006085dc1820af04142801820d20a082e43820b4040c3d410301e060888418b0e1040c1b828205a06080f018216806085dc182186040c5781030dc041408c10308706081e010a073041470828203206081b81850410a08168103140040c02810504b04181f41820b90414028283005061403c28304b14080dc1031f90a082e41033b106142a81052580a0c3701030910414000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b79 : Block (10^30) 4135834 4194634 14751796375621732083 :=
  checkedBlock 128 4135834 0xf5060c3d410d0460a0830c193325042c16818200f06081e0103050040c3841051ea06082081820190a08050107172040c50010a1e0040c01410506406140a02820e60608104282159040c1541820500c0c820103028040c0c810a014040c0c810302804282a81032c604145002830a0040cdd42850b416081542820dc041c528103019040c014282212040c208105037041458c282109041487018208706081e01030b4040c370103069040d0cc3820c80414104103028060841028204106085c810509b040c1f41820d7040c07818206406087805821a90a081e0103109040cac82820500a0841018206e0618b402820640a0825818206e060835c2820e6040c2a81051220a0c410103023041c7f828205f0a081f4103082060814018205f06387081031ea0c0c7bc10501e060899c18202304141f428203c040c1181030820a0c5b410a0dc14086401820e106085b41030aa060825838223a0a085b450202d040c3481820aa06084d818602d060880c10334d061453c103023060801410520314084241030dc0a0810418b05a040c0a01030a504144ec18503c0434000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b80 : Block (10^30) 4194634 4254664 14332431130401244899 :=
  checkedBlock 128 4194634 0x28060830c1820c8040cce410507306080a0103032040c0281030960a0c3201032710a0c6f4282041042810428214a040c32010303704147f818206906080b41030f506081401050c80a0c9601030a0040c1b810305a040c3981030870428384182087042c21c18205004144d82830aa042c168103019040c474182082041c1041030b90614050283118040c9c410313b06083fc10500f06080141050be16081e01820d706142bc10309606083fc2820c30414a78182023060824410a0410a0820810505a041482018312c040c88410305a06082f81821ae0a0861818503c061848818207d0a080c81050d704148c038218b06081f410a22b2208398103091040c21c282014040c35c1030c3060861810a172041c258103005040c08c1861b3040c4d82831db06083c0103019040ca0028231b060826c1051770a082e430304606081cc50200504143fc282087040cb048820b4040c10428300f060826c1031ef06087d01052df0c0c24428206404145141030d70a0855010318b1e0c154182064040c0781053a7041474438200a040c4d810503c040c5281030aa040c000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b81 : Block (10^30) 4254664 4317794 13936056163964940387 :=
  checkedBlock 128 4254664 0x140041c03c1030461a081f418214f0a0c618182050060828018229406080f01820fa060893828206906082bc10303c0a082d02821180a08af018223f06081682851f406281f4683113060c0641050e106084241030be0a0802818511d0a082301032e90a2862c18201e04285a010a0f00414550107109040c050282276060807818212706081542830b40618244185104040c6a4105127140873010b078040c5a0103258040c140105046041499c1030cd06085f01030a0060c06410319006142a8182096061812c18215e041c10410307306082f828309b0414104282127040c6185820fa0e085b4185019040c1541861ae040c2a8103393040c67c1820690a0c1b8282032060844c1850410a0c3fc182037040c1e05823390e08154103195061407810502d04141041860f0041419010300504140642820e604140c828311d040c0641820410a0c6901821a406084601820731e0849c10501e0634b40182064060867c5021c704140dc28206e043c5c810335c041c4382830dc040c11810d177040c35c18201e041428010532a040c9381030230414384282091040c000185 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b82 : Block (10^30) 4317794 4371264 13563387620787532603 :=
  checkedBlock 128 4317794 0x19040c2301820370a0893810b104040c07818304b040c1e018215e06081181821310608104105168140837050316306087941030a5060811810d064040c0dc103064061408c1820820414168103168040c3981030780634d4810506904141a4182109040c0643830500414578103037040cdc0502069060880c1050550e085141850a506081e0103032040c1f41051040e08078182154060830c2820f51e0c53c2821f404145c82830a504141f418201e040c2301030d7040c02818203c060858c1820e1040cb402820640a0808c18605f0a0c384183041040c48818208c4a0814018213106181f4103087060811810301e0a186181031360c0c5c8105055040c4d828202306088d4103082060834818214f06081041050eb140805010a1b80a0c08c10300a06081a418309b040c35c18214a0a0c49c1033a20608988185014060801418213b040c0b450201e1c0c500103014040c1041071310a0c1a410308206083c02820460a08258186055061458c1032530e083c0105014043c1e01032800a1401410a2440a081401860f50a080b410516806081181820051408000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b83 : Block (10^30) 4371264 4428584 13233289028664238796 :=
  checkedBlock 128 4371264 0x23060826c103145060821c2830230e081541032080a081901820a006080783820c80a085502830140a0808c18209b041458c38221c041c9d810a08704140a018211d06085f010300f0615324182064040cbb8103113040c6181820c30608668103019041420818218b1a088981030c8040c5c8103019220c0641820c8040c37010500a040c1041030b906081a410704606082e41820aa04142941030050a080b410310406081f41820f5040c05018232f060858c2832030608550283041041416828228f140805010a1180a0c0dc1050cd06085f0383230040c0dc1050b406086cc18208c040ca3c10a03c0608aa018202806086041820230a0c190182019140807810500a041c5f01030eb041470818205f06084101871bd04142081822cb060c1cc1031ea06084241820dc040c1541051a9060851418502806083fc2820a50a0c1b82830780a0808c1820a0061c17c1830050608500285096040c06410502d0a0820830300a04141901030410c0cdac18201904142801820c80a0803c182032040c38410a0c8060805038208c06080f018603c06081cc182361040c000502 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b84 : Block (10^30) 4428584 4486764 12871900045367330980 :=
  checkedBlock 128 4428584 0x6e041c21c28309b0a082941030a0060808cf020dc040c0282830be041c1f418300f0608d0c10503706080281030d2041410410d02d0a082443030050a08168383069040c0f05021bd0a0848810a0870e0c0782820820e086a41820f0040c4c410302306084d81070c3040c1e028208c0a080b4186244041493810309104141e018203706081cc1030410614c30103154160c4d81050a5040c6e0182154060820818201e0a086b838203206083e828207306186f410300a3e0817c1850a00a0c2801070b9040c03c1820cd043c1f4182087041465418506904144241821b8040c23010533e040c30c103154060830c382249040c7e428213604142e4183046060830c18202d040c4c4282046041408c10303c060821c18229e04143ac1030050a08258103410040c76c10722106080641111db06085501032b204286401050fa040c20810500a04148d41031900a081f418504b040c1042822cb040c1cc2821ae041410410329e0a08884182069041426c1860140a0c08c103037060843810303c060c02810302d0a0c02850217c0608410282028060c6185820e60a08000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b85 : Block (10^30) 4486764 4549424 12544293663812387333 :=
  checkedBlock 128 4486764 0x3250a08550105019040c0782820820a0853c1850870c0c76c282055041c5501824470a084c4283064060846028202d061420810503c040c578103028041423010325804140a01052a8040c190105005040c7081820cd06141b8183212041417c1030f006080c818201e06087d018601e1408104282082040c898303145041408c2820aa04141401031ae040c29410302814082f81821c2060862c182163041c2e41820a50414078182019060805010303204142a8103168040c2941030550608a3c103082060873018209b140807810318b040c53c18205a040c1b82830b4060c7a8103023040c3841821cc040c58c10300a06140641821ae040c0a018a0af040c2585021360e081682861860618d2018207d06382441030a506185b410713b14084881030c3040c2f81820c81408cd018223a0e085b428201e040c104103226061808c182127041417c18200f04146e028202814086a41820c8160c0dc1030b90a0812c10320806081e02820230a083ac1033c51e0835c10307806080c81851e014082f8502122060825828208c0a0801418218104141901821fe0a08000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b86 : Block (10^30) 4549424 4620064 12190082676040877179 :=
  checkedBlock 128 4549424 0x500a082a818209b060812c1035500a08258185159061542810501e04341cc10509106085b410322106083d410506e0e081541820f0040c258283028040c46010711d060c5641820c3040c1681820f50c0874410514a0618ed81825460a0c58c38204b041461818203c0c081cc182087040c3341821e5040ccd01820500a080281830550a08334105127060807828320d040c014282154040c488103104040c1b810a014040c03c1030e1060810410307d061870810305f040c424182181040c9241820ff04141cc18501e040c07810306e040c1541050f00608370182104160807818209b06083ac10524406084882822f806081682820a50a081f46830c806084101820ff0e093c410322606083fc28221c04140c8103334040c08c283311060817c10d0140a08654182005040cc8018221c1e08adc282087040ca641820dc04141b818305004144c428315406082302820d206080b41821b3040c244182163040c3201861a90a082f8103280040c49c10f02d060826c10309b06142302830e1060c0641820230c0c53c1820280414140183023041441028201e0608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b87 : Block (10^30) 4620064 4685744 11828377381207333291 :=
  checkedBlock 128 4620064 0x294060855018608c0a147581851f91408028105122040c30c1051680608820182005060826c2850910e080a0107032040c2a810528a041816810506e040c2f8107046041471c103145060802810304b04140f01820c306087e41050eb0608424303113060915828324e040c6a41033ac06080781820e606080dc28504b040c3981821040608050282136060805028202d0608140183091062871c1824ab04281cc18205a040c3ac28307806083841862ad043c3d4183005041c1402821bd06081a41030fa0a0829418201e0414dc0105041040c61828e041060849c103041061408c1030b906080a01050e1040c384182622040c2941030550a0806410d14a06080501820320a080a028201e060817c18215e040c21c10301e06083701820460a081181820aa0608154182055040c0f03820dc0a08f3c1850a004342441030dc0a0808c1853a2040c4241030690614d8410505f060865410514a06085dc18203c041402810a1fe040cd841050781e083205020c306080f0103005040c2f81820e60608a78182118060846028220306142082830f0041420810507d040c000185 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b88 : Block (10^30) 4685744 4745584 11516927126738422690 :=
  checkedBlock 128 4685744 0x28040c32010f01e040c5142830c806147802820461e0837018220d060899c1833d406082a81850a00a0817c182037040c03c1822a304281041820a0040c17c1050f50a0805010302806143e8103046040c618107140041507c2830aa06083201860281408258185032060858c2820460414668103069041407818616d06144742830c80a08154182113040c0641821090a0c1541851b3040c0a01820910a083841871860614014182023040c62c1820d7042850028205a0608af018200a0a087081820370608b7c10303c06086181820c306083841030d206080b41820c8040c474105005061421c10307d0a08078103168040c2e410304106183fc2831e00a0c5142820370415554182285040c1181822850a08488283109060c460382014060805070205f060861810a005041449c2820aa04145281030370a0c0c81820aa140c0641820af040c76c182145040c0a028205f060803c2833520e0867c1820aa040c1401050dc0a0c44c1051cc0e080141820190a0c1e018604606083fc182064040c118283145043c0641820190a0c06418502d040d18018206e1408000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b89 : Block (10^30) 4745584 4802124 11227540414649218847 :=
  checkedBlock 128 4745584 0x43306081a410305f060817c10504b0e081cc1030640608154182109040c15418239d040c3d458203c040c32018300f041426c182087040c21c3820410c0c5b418203c04141a410505a061c07818708c06081b828212c0608bb81821fe06081b81821e506080dc1030500a080c82820c8060c10418208c160c0f010317c060c15410516306084101030ff040c0641820c8040c4241030cd0a0c0a0105131041408c18205a040c17c28324906086b81032ad040c0c818208c0a0807818201906080a02861cc04140141030aa06141cc28200504141902820d706083c01030410a0c0dc1820eb040c0dc18216d040c2801820410608398105055040c1a418502d0414a14182186041c01410a1860a080f05022a80a080782821fe060862c182005041485c58211806285b41030af0608140105082041412c10302806080c828200f06086b81052e4040c23018303c041527010504b040c3d418208c04144603030640614078183082040c21c2831ea0e0817c1820550c0c8481821ef0a08104103050060815418e0c3040c9d8183177060879410310e06083d4185127040c000185 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b90 : Block (10^30) 4802124 4859154 10973032903143687997 :=
  checkedBlock 128 4802124 0xa5040c33418203c0a0c4ec1030eb0a082081050d2040c2a810302804141cc1030280a081a418213b04283981820690a083fc28317c0a081b81821a40614b04182109041414018228506083841050af06141041030d70608b4010301e1a0c08c1030aa0608a1418208704146e018500a0a0820818505506081041030cd0608668103087040c69018201906082441030c806141542821a40414190105073040c2d02821ae1408aa01861450a080dc105131060835c1050051a081181030f50a0c2441821e0040c3d430327b060807810500506340b45823340c0c1b81052cb0c0c17c196122040c3701030c80a0c1041030cd06083201030370414230182096060833418d028040c7801031ae040c3e810d005040c62c182069160c4105020aa060808c18214f040c0dc18212c0a0c4b0103019040c0dc1820cd040c30c783069040c2442822d004142a81051f40c0c5781030dc041408c1030370614280103249040c2a828205f060828010a00a040c280303014041403c1032a80e080f0182168060821c302019040c2082821090608078103019040c3202823520608000382 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b91 : Block (10^30) 4859154 4919204 10721002588263246738 :=
  checkedBlock 128 4859154 0x145043c4d818325814083d42821e0040c69010615e040c55010a01e060c208103069040ca78282019060873010314f040c2d018221706083982831a9040c06418d0c8040c3e810706e040c80c2850ff0a08b2c10307806081041825af040c16850200f0a0812c1030690a085a01030ff040c01450205a040c1041030e1062c2f810d339040c5b418202d041433418205a040c028183069040c8fc8820b9040c44c1820ff040c0782820280a082f818215e06083d41821040a0c0c810310904142301821f90614618103113040c1041850af0a0c5b418205a040c39810302d040c32018200f06080a0107005040c17c1820b9040c2a818205a06081681820dc061830c18205a040c5b4103096061405018228a0a0803c18209b040c1041820af0c0c1e01820230a143fc28305f0a08d20183195040c014182037042c0dc1820870a0c2a86820f00608b041820f5040c154182136040c6182831ea040c0141070e10a0850010329e040c5b410306906084b0103253040c2a82820690608230103023041420828203706080a0103023040c2f828214a0a0852828202d0a08000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b92 : Block (10^30) 4919204 4988234 10428608232998980556 :=
  checkedBlock 128 4919204 0x5a0618154182096040c5001032d0041447410512206081042820be040c03c10309b0a089601030aa04141b810a3430a0c03c1820f504143fc2821810c0c960182253060810410311d06140781050cd0414370182050160825818206e06082a818202d0a086e038314f040c064282221040c2d01820aa06145dc5023110a0c2e41820910414a28282235060805010305504146181821a406081181821220a081681821d6060c10418500a0a0c2081050dc040c1541030960608244182483060c2bc1821900a0c08c1051810a082a81050140a0c1a410311d0608410103267041430c1820cd04141e018218606083482820460a087f850210e0a082bc282181041c0501820370608b681050ff040c3d428207d040c2581850be06081e018201406081f418627b040c7a818201e0a087082820d714080dc1030410a083201031770414af01820eb06082441030f5060815410311d061802810a168040c294103032060843819218b06080f01030c80c0c07810322b040d01818211314090041030aa06081542820140428f3c28300f0a08a3c1031040a0847450218b0a0c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b93 : Block (10^30) 4988234 5050224 10160345358561688615 :=
  checkedBlock 128 4988234 0xa0a082e4185028040c0641050be06082a82820f006081e01821090608ba4103082060817c1820e1042807818205006080a02820550a080b41031ae060c67c2820f004141a410b0820608f3c1823cf040c1f418214004280f01030141a0c2f8103078040c0f010304b040c104282005041426c1820d70c0c5c818205514082301051cc0a0c3e81050ff040c1cc2820aa040c1401030dc042884810300f04140501820a5140821c28307d0e081f410318b060992828341504142f82831f406141b82820ff06082f81030730a0c244182078040c61810307d040c3c018207d061430c2830f00a084d828211306081542830690608744107069061c21c10509606081a4182104041cff01030a5040c02858203c06148d418202d040c71c182019041408c1820dc043411810502d160c1f458205f040c01418265404143841030af0a0821c10b0b906080dc1031ea06086e018207d0614cf85831d1040c0dc1822df04144d8282050060887028225d0a083341050a00a084d818509106080b41030050e083ac183172140801418205f0a0c064182028040c28010501e040c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b94 : Block (10^30) 5050224 5105304 9938104916875063905 :=
  checkedBlock 128 5050224 0xaa06140f06821e00a0810428206404144d81033e804281a41030550c080f0103415040c0501851040a080a01830c30a084b01030dc1c0c12c1050550608640103023040c1041820d20414be0105127040c1cc2820cd04140f018207d06081b810a0960c0c9ec10321c0a086a418227604140b41050b406086b81851b806089b01820410a08370103005040c6181820d206081f4183005041415428209b043c0b42820640a0c168105271041c4242820780c0c028305041061405038206406080dc582023041c1a42820e1040c28050204606180c81820d70608154283069061408c10526c1c082bc18228a0c0c6181030c3040c0641822c60a0c0dc1030aa0a081a4182014040c1541070c8060c154182069040c10418211804141f410310906085641032a30c080b410312206081401850af0a0803c1051c70608a7828306e04142bc1030730614050103005043cb2c2820a0041402810305f040c11818206e0a081041820aa04147a828320d0414078182014060832050204606088c0282118060821c28203c040c2581050140a0c26c10302d061835c10a0d20a08000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b95 : Block (10^30) 5105304 5174544 9697091773368268658 :=
  checkedBlock 128 5105304 0x7710e08208103131041435c502064040c4ec10302814140a018208c060835c1820ff040c0a098214a060817c182041040c2e41820410428aa0f82320060876c186131040c3fc18241004280c810322b040c3c01820c306080f01030ff040c5f01821b806143705021ea060806418208c040c280683140040c67c10302d0a086901030870c0c07850203c0a0833450203704280b4182041040cce418509b0428ff02821ea0a0871c18704b040c2a8282131060821c10504106088c01030b9040c474182190041c2a81030e604288e8103014040c0c810319004140dc1030640a0c514185041040c38418510404280dc103073061415410310e0a0858c282014041433410306406142941822e9040c0782820d20a086b82824d8061430c182014040c2d018503c041401410501e0a084882821090608b6810305504148201822e90a082a810a037040c08c1820e6040c668103136041c3701032170a0c5b4186091040c2d01850f5061428010314a04140dc105037060851410320d06081541051f906080283031db041423018213b06080a01050ff040c0781822080608000502 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b96 : Block (10^30) 5174544 5232954 9452971814214734417 :=
  checkedBlock 128 5174544 0xd7060806438304106084601030ff04283981820690a084d810303c042829410500a06083e81820320a0825818205f060c21c1050dc0c081181820aa0a0807818207d0a08500107019040c5501820b4060812c18218b040ccbc18211d040c8fc282091040cc08782082060841038205506089243030ff0a0c2bc10304606081f41820c304141041820d20c0c3fc1032850a0803c1031bd0a080a010a0e1040c39818216d06083e828307304286401820e11e08118103244061408c10316806144b018203206142a838208706080dc10305f0e0875810308704141403021f90a08af01870be040c0282830a50414d0c18202d040c26c1820c304140f01820c806084102820a006080a0382145060847410314f06081cc105294060830c2820fa040c6a43030c806080781820c806180285820fa061419018219f0a0871c10a1950a0c5c81030af041c69018219006080dc50205f04141b828221c0a0862c182050042806428304106142e410503c06081e018209b06080c81050a5040c47428204b040c7a8502267060867c1050aa060819018207806080c81820aa0608000382 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b97 : Block (10^30) 5232954 5299434 9239120240194612946 :=
  checkedBlock 128 5232954 0xf50608b1810a082040c3341231270a0819028310904140501820960608474182082041c6cc1030c8060880c1820d204140b42830f51a0803c103177060825818518b040c0281850a00608dd428202d040cadc28217c040c3ac10706406093c43820c3040c6401820501e082301820a506184c41051f4140857828202306080c810337a040c01410558c0a08104302046040c4c41050d20e081cc28200f04141041820cd1a0c83418203c04144ec10706e06086cc282118040c578105064040c41010a0f0040c1042830370608028103104041c1542830a006086a4182104041557c28306906080a010512c04180b418329e0a088c02833d906081f410307306086b810538e0414a1410301e060835c1820b904280c82820d206086401822171408aa010706e040c05010323504143ac1820c3040c3482820640a0817c285069040c0142820be040c10410301e0608050182091063c17c1030140608244282037043c4c41820aa0414104303069060811810314f040c014182262041c0141031e006140dc18d04b040c20818207d0a0820810314f040c794182104041c000703 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b98 : Block (10^30) 5299434 5373734 8999280948152732019 :=
  checkedBlock 128 5299434 0x2c6040c61810a02d041444c186073040c44c18611822144241053840608ca81821270a087082830e6040c3fc10306e0609a541821c20c0c0f038300f040d1a8282041060826c1052760a087f858209b0e08028103113040c780182019060855010306e061cf6410301e061805018202d14080a01030c8042803c2830dc0a081cc1860d704140a01860410a08e2410b0190e0803c10a00a06141e018208c060814018201e140855038325d06085b410308c060857818719a14087301821d60a082d01820870608014103235060805010332004140b41031860e080142820be041437088313104140f02820c30a08e4c2833610a08488105145040c03c18210404144b0106005040d3381823a70608370185217040c4103825c80608a0028200506081902830dc041c2941030c306086b81031d6040c168103136040c3841031090a080a010a055040c11828206406082801820821a080141820dc040c6541050410608a283030f5060c8fc18600a040c33410505a0c0825818206e06082a81850f51e0c50010318604141681050dc04140dc1050cd0a0810410f0a51408000283 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b99 : Block (10^30) 5373734 5435184 8767512312339403359 :=
  checkedBlock 128 5373734 0x82040c1681030c80c0c1541032da0a080c83020140a0c41018203c061412c1851db04140a01822350a08244105429060837010305a040c1041030b9060812c10d078061421c1820960414a6410b01e0a085a02821a40a0811838215906089d810b064042c71c10301e060830c1850230414c1c502078041c1181050a5040c4242820aa040cb9010602304144d83821ef06140781050ff041473018203706081542831a406145641820be042862c10326c0614898282091061435c1030050618078103037040c4101821b8140808c18210404342d0103131040c20818216d0a080b410306e060844c18210404143341030ff140808c70312c06083fc18228a040c44c10a1401408af01820e60a086401822ad0a084d810506e040c2e41070eb0a0823010707d040c1cc1820c3040c1a4282005040c2442821d6040c10410307306083c0103181040c2a828218606081041820b9041408c582177040c0dc1820190a0c4d818205506085641030c30a0826c1030d7060c1b81050501c0c168103073040c0782823700a081a4182073041c5501820b40a0c4382821e50a08000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b100 : Block (10^30) 5435184 5500294 8567233334509838049 :=
  checkedBlock 128 5435184 0x410608500283014040c5c810a0f0040c2441030b40a0893838200f060828010300f1a0c21c383145040c1541850af060c05050231b0608be01030550a0c33418205a040c2301030fa0414014103078061429418724e041c4c410311d060871c10344706081a41051bd060814010317704281b818213b160807830306e040cba410330c1a0850050208706085001030fa04144246831d60a081541820e6040c17c10316d0608618283203040c62c182285041c0dc1850aa040c9d81111180414168103069040c0c81820be061476c182019040c064185172040c15410305506180f02831b3040c0c818214a0614014182073040c1b81851221408848182136060808c18208204142bc1031630a085b410528a0e0880c18201404286a4103087060848810313104142a8282091060806410312c0608884186023040c17c1820e6041c43810305f040c79418218104500781820820608208982177061835c1051e50e082441030320a0c01428200504144d8282091061826c10320806082081820460a08064191474040c11810313b040c2083821a906081182830b90414000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b101 : Block (10^30) 5500294 5560334 8371021046569927124 :=
  checkedBlock 128 5500294 0x5a040c1541032760a080f05021310a081b8103195041405018201e140803c28228004142301050be040c938105032040c3fc10306906085b41030cd06080641031fe14083c038204614081b818204b0a082941030e10a083202851f4040c21c10f09606142e41823930c0c3847821ea040c62c10506e0a080f0182271060808c1030aa06085b4186208040c67c10503c0a084101821a406084881820e10e080a028303c04143c010a05f04140a0282154061412c182023040c35c182186040c67c103028060858c182014040c1cc10319514084b0103087040c0a028207d0608230105019040c12c78209b1c0c0781821fe06081681821bd06080781031ea0a0c17c1050050a080a0103055040cdc01820f506088e810e00f062c2303061e50a082d01030be040cdac1030be0c081682830230a082d01030d2040c5141030820a08c4418505f040c2441820410a0c26c18205f041416858207314081e0105082041437010311d0a0c25838223f0a0812c103131060878010a1f406141a41030820a080f018613606083fc1821c7040c5001820460a0856418612c041c000107 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b102 : Block (10^30) 5560334 5620914 8198331485229540933 :=
  checkedBlock 128 5560334 0x14504142f81821fe140834828505a0a0837038219a060832028305a0608b7c1820eb040c19038205f06140f01031b80a0c0c810312204280b430305514088341051040608ab42821810444c0818209606140c81851180a081f428242e0c0c39810329e04143ac1031900a0870818b13b06080781070c304281041820f50a0c0a01831451a0816810703704144d81821180a0c0781820c306089b01050550a0c37018204b060812c10301906084b01030af040c0b4182055041444c1850320414050103046040c6e0303253040c30c2820d7040c398182168061426c182172040c66810f08c040caf010304b0a0c02828208706142d010514a041406410506e060826c182285040c1682820c80a084b01820af060871c10316d06085c812e023040cdac18219a040c2081030280a0c62c1050f014080f02820190a0820810a041040c668182104140834818215e060812c1820eb04140dc18205a040c280103005041464028202d06082a8105023040c0141820c804140dc1030a5061488410504b0a0882010308c04149c438303206080a0283078060821c1820460414000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b103 : Block (10^30) 5620914 5675134 8030508929984702552 :=
  checkedBlock 128 5620914 0x7d040c3701820960608118182050140862c30207804142e41070460a0884818621c0e087803821db0a0858c10b0dc06086042821ef041408c18500a040c410107078040c06410337006081e018200f06080641030822e080b4182104041435c28305a06080141820d7041c03c2820280a0c0c81050281a0c398105267040c6e028211306082d010b05006142d01033200c0c398103073041462c28306e0a140f02832ee040c30c1030730e0844c10503c0a083fc5021130a0cb901820af0a083c0103023040d2c018525d06081a430606e0e1415418219a0c0c10410309606082301860370e081a410a07d062c0141030a5060867c1030c80a081cc18212c040c02810303c04283ac10701906082f81031a9041471c28200a040c104103078061407818219f06080c8103041040c1a418207804141f41050a514087a8103078041411810517c040ca8c10702d06081041050410a080b41030500608014182285040c3d428205a040c0dc10302d0a0826c1031180608870382046140835c1852580a0c3d430303c06080b418201e040c08c10302d06142441050730608000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b104 : Block (10^30) 5675134 5741974 7860036306833304168 :=
  checkedBlock 128 5675134 0x136040c2a810314f040c1401820140a0835c18218b06141905021770608c081870b4040c76c1030550608280103046040c30c10701e06080281823de0608230182127060817c18302806083701821cc0a08c3018215e063ccd02820a5060882010507d040c16818504b0608c94105023060838410505f0608cbc10304b0608550103005040c2441820dc0c0c42410505a060832018220306084ec28311d0a082582831c2040c06430305a06140f018229e061c6901820af06083e81030dc04283ac1032260a0830c182389041444c5020dc040c190383078061c11810507d040c244186122040c29410a0a50608050105140040c94c1032d0140826c282064040c2a8283078040ca2810300a04140a010309b0c0c5b4182177041c0781850b406181cc186046040cc3028305f040c4b01830460608064282069061c0c81820641408ab418509b040c29418218b04142f870212c06080a01820af0608bcc1030e106080281030870c0c1a428218b0c1410418200f041c06418246f040c514282230042c10428319a060862c182041040c44c18200f041c61818502d0608000107 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b105 : Block (10^30) 5741974 5808504 7679584825280591488 :=
  checkedBlock 128 5741974 0xf0414e4c1820280434d201031e0040c0c810315e041416828316d04146901821d10608140703073041c34818215e06092fc18505f04140dc2820af041417c18200504142e4282050040c46010501e040c05010314004280dc28303706142bc1030690a086e0583028040c1f41030af0608af01032df041c2581822f30608b2c30308206082d01821040608154182082040c578283041040c3e81821040608a8c18208704140141850230a0c0a018207314084241050e106082301031180444050103069041444c18204b0a0c3482820730e0c03c1054b006141041850870a0c8ac28218b040c3701820820a086401855b406084881860780a08c442822d5040c2f81850ff06080dc10301916080c8105104040c08c10320d06080a0105055040c0b428211d040c67c28214004142bc30316306080281033070a0c6181820fa06182441821180a0c91010a02d040c4ec18208c040c078105055041446018203c0a084602820b406181b81820550a0830c18d0dc06084b018219a060862c1820280a0c57810d082040c05010a0cd0a0c4d828509606086041820be040c00010f (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b106 : Block (10^30) 5808504 5881354 7491247325087672294 :=
  checkedBlock 128 5808504 0x5a06080f018208c060838418205a04140c810513b260ca28282203060829410503c061829418501e04144d810503c040c2bc10316d0a0806410338e1a080b41851b304141541820050414a14182104041405030305a040c1f41830b406081b81820dc0a0855018239d0608a3c10309b061939c1030c306140641050e6060821c18218604147f81050a506140a018503206084382820c3060857810a3750a0c28028201e06085a01820ff060986010710904282e41820eb04140281820eb0a081546851b306082d0103078040d1f81031bd0c0c03c18205504143ac182041220c21c182276040c2a8103168043cb2c1050fa06088ac58209b040c5dc18200f040c870182014060810418208c04180f01032cb040c3fc2820320a0c1f4103118060849c182122040c0141050410608f502830aa060c708107005041478050211814081401820143e08d481820140a080b418237a040c3e810a0dc040c20810316804141041052670a083ac70318606082941820b9041423028221c0608294182028040c1cc1033b6060852828209b1a081b810305a041c65410528a0634000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b107 : Block (10^30) 5881354 5944104 7328709976172325145 :=
  checkedBlock 128 5881354 0x500a08b901820be06085141820191c0c1401820780a0815438207804147e41050730608244103032060871c282064040c26c103019060812c5831b81a0852830206406082805021400608654282212040c67c10305f0a08d2010317c040c30c12900a0608294282276040c34810308c040c9b0105041040c71c18218b0614370382055062c5c8103050040c258103032040c03c10705506143841030aa0608154185299040c7441821e00414cbc10507314085506050af040c4c42821e50a0c604186159040c0a01822f80a0839818213b0a0843828322b040c7bc28205a040cb18283186040c10410300506144741030e10a087e430311306084d83030ff041c424182104040c1cc105267060810410304b060860410f02306083fc10514006093602820d206182e4282032040c20810308c0c0c140103019042844c183082041c64010304b040c0642820230a140282820aa06084103820c80a080b4185014042c3fc1030d20a0811828205f06080a010309604145c8107037040c39850216d060844c1870640a0841018210e1e0801438202d060c154182028040c000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b108 : Block (10^30) 5944104 6017624 7160032509332334053 :=
  checkedBlock 128 5944104 0x9606140c8105361040c8201820aa06083201821400a08104182087042c0501820aa0a083e81821683a0820828224906080781130cd041426c1821220414438103276040c5281030c3040c6b82822c606088c038234306080b428321714085c81050be040c21c10312c0a083e8282253060817c1031d606081182822170a14500103023041426c2820e6040c2bc10a18606080b4182140040c1681050af0414834182046040c320283087040c708182032060830c182096042caf0107023040c5c818203c060862c1820eb04289d8182122060820818207806081cc1820e6040c38410524906082f8103014040c4c410302306140141031f40608424185235040c5b42820b4060cbb8103046060c3701031ef043450018509b1a08460103131040c3ac1821a90a0c3201820b906147a81030e604143202830b9040c6401821fe06084241821810a0ca641820b90c0c014182037041462c1825cd04141181821fe0608820182069140808c1031d10608618103046060c140103046040ca28106096040c1b810316d041450028209b0a0816810a00a061c14010307d041c000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b109 : Block (10^30) 6017624 6075044 7003570206965772089 :=
  checkedBlock 128 6017624 0xd20e080c82820ff060830c10318106083c010330c040c42410305006080c828227606080b4182078040c20810319f0a0c26c182285040c0147821e0040c0a01030be040c1b810a1540a0c5a01070aa041c6cc10300a0a08ca8182019061430c1030050608b0410711d060803c10a04606081b818207806084241850b9040c1401820140a08384182082040c73010304604143fc10302306082f810a01e060c80c103087062c02810501e040c1f410305f060817c28326c060838418208704140f01851770a081a418a05a061c0501820dc0a081a4182122041453c1030f0060834818208206087f82820690a0c078103005040c0c81820320618fdc282037041421c182032040c44c10f0ff14085002830ff040c1a418209b060c24418618b040c514182078040c8841031ea061407818201e06080f01830d706082801051680a0c078103019040c0a0282127060842410512c0a082bc3820dc04148d41030370a086cc10500506145dc1030820a085a0182055061a0a810316304141cc1820730a0c0281860b906082f8107131040c0dc18501e040c08c10300a0608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b110 : Block (10^30) 6075044 6145984 6862919469601536057 :=
  checkedBlock 128 6075044 0x69040c1182820050608140103285040c4101821360609e8c18205f0414be05821450608e4c103401060865410523f061426c1030050608078105087042c1041820e1040c0642820d204142d01071d60414370283320041c0c81030a504180781820c3060830c103078060889818200f160888410302306083fc10700a06141541821360a0c2a81050f0040c3fc2830280a0811818201906085281030280a141cc10714f0608668105168040c30c2830050a086a4103082061816818208c06080f01850dc06141cc1820280a0cbf410f0be06147a818209b1a08028103280040c07810d190041c2301032b2041435c1050be0a08078182046061426c182398041c3fc1032cb0a0829410523006082f82822bc061435c1823de04283c010a0b904140f03820550a090f410526c160826c182131043c5002822b7060816818509b04280a050203c060807818515406082bc182109040c2301820e10a083702830d7041c0dc2820c304142d018213606082a81820690e0816810f22104141682820640a086181822a8060803c3821313a0c44c182046041c0501030190414000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b111 : Block (10^30) 6145984 6209264 6707800912790821204 :=
  checkedBlock 128 6145984 0x41040c46018211d0608014103050061c1682820640a082f81860eb06081a41030d20a0812c78219a0a0c3981030a5042838418201904148201821540a0c30c18531104280b428202d040c0a058219a06084242820d7041c02828201e060821c18206e04294b41030d2060830c182235040c08c50332f041480c1820a5040c88428201e040c2bc1031950a0834810a136040c71c1870730a08244105190060808c28219f040c23028201906080b42830870a087f8283325040c1681820c30a0810410724e0e08ec4182041040c3d41822080c0c0a0105082040c03c30501e14080145023de040c21c1031ae0608fa03820140a0830c38209b0a0c2f81820be16081681860b4061491028506e06081cc2820e6040c0501050320c0c1f41031ea06082e418208204141181030b9040c21c18203c040c03c103078060819028219f0a085641050b906185a01030820e0c2941050a5061c1f410506e0a080dc182253040c4c418d00f0a0c51428205f041446028205006083202822df060c57810313104283e838200a06085781820640609248182005060817c1051901408000185 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b112 : Block (10^30) 6209264 6277284 6569427706875855809 :=
  checkedBlock 128 6209264 0x5a0a0c064983285060842410504b060808c10337506082441050a006080f02820280a080b4182203041448828201e060842418201e040c6b81030c8041447428301914080a010d2a8040c08c1072e90a081f41070a00e0812c1850aa04142441031a9061c0f0283113040c514182019040c29418201e0414dac1051ef0a087bc1031310e08b681030f50a0c25818224906080b410343d060847410504b061405010711d0a0c2082820f50a1403c58319a16080781820be0a08eec28221c042c99c105082060821c1821c2040c17c10312706140a01030a00c0c80c1850870a082e43030a506085dc10324406090f42820190414dfc50203704149ec1822df041c44c1820dc040c1a410706e06142bc3830f004140b410518b060855010301404141181030a5041406418228a040c1b81050ff040c2bc28200504140503820780a0807818301406083201850d70a084c4103172060922018223006080dc28203c041414010f05f040c30c1820ff040c0a018514a0e081b828209b06081a418d046060808c1820c3042c3982822ad0a0816810a01404146b8103271041c000183 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b113 : Block (10^30) 6277284 6339084 6431392833636230232 :=
  checkedBlock 128 6277284 0x5060c3ac18506906080281031450a0c4ec1850af041470818207306082581030e1040c2082820ff06083701050eb040c7d02820f0060803c1821e5040c30c182041042814028217206080143821a404147301030730a0ccbc182005040c0f01823cf06086cc1030c806082f8182096060817c18202d04141f428219a040cbe01031db040c0a018518606082bc18206e040c5781031fe042812c1051ae06086b81820e6140833418209b040c190182041160842410301414080141820e106140781820c306082a8107127040c03c18206e041c168283127040c0c81820690e0862c2832710608aa0103005040c8341851b3041402818609106080c81031d1040c3d418203c044c3ac10a12206080281820b406080a01820eb0a087801051a90414014502019040c19050203c06080a018202d0608050103046043424410319f0a0c2f810a0a0040c3981030a0040c49c10303706980dc1050960a08d982820dc0a085c81820dc060c21c282005040c3fc1824c4040c6681051a40a0c2941031590a088982830eb041c5c818219514089b0103041040c03c1821c70428000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b114 : Block (10^30) 6339084 6407584 6305330935151206513 :=
  checkedBlock 128 6339084 0xb4060d018103186040c424283014065c15428201e041c0f010705504144601820a50a08ca828334d040c1a41823c0040c3ac1030191a081f410519f0a14410105258040c0a03030cd041c9c418206e040c05010300f0428c3018213b0638258105118042838410503c060821c182091040c0643820a5041c50018203c0a085505020f506080dc1030b4061417c1821f91a0c26c1825000a0c03c1030dc06087083820aa0a083e81830550a085b418505a0a084747021c7040c3e81853d40a085a018208706085dc1030ff06080641030190a0837010508c040c89810511804143fc1030aa1a081901823930a081e02831130c0c0f01821e006083d41820140a140f010302804147301070e1040c30c18200f040c334183046040c640105032040c12c1070320608924283091040c80c1851bd0a0d1d01850730608cd01030c80a0c30c103028060819028217706085dc10702306081045832bc06081a4382186040c2801030a004150cc1030a5140808c10314a06080b41820c8040c12c10a0cd061414010303204143fc1050190a083fc10507306145b41031040608000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b115 : Block (10^30) 6407584 6474904 6167553549011228511 :=
  checkedBlock 128 6407584 0x9b0608870303195040c0782821040a0807818224906081cc1030b40a082942821bd040c3ac182023040c1b8182055160842410502d06080f010300f041807818201e060808c2821e004282a81050690a0c73028223a06180dc186154040c0dc2830e606081a4282140040c1181030320a0c03c1060370608438283177040c0b428228a0a0c2f8103163040c35c18205a040c1f410317206084d8282041061458c1032a80608348382451160817c1051540a0846018206e06095901822bc06147581820cd06141681033a7040c4b0185096060815418202d040c35c18206e04140501030af040d144b8205004144d81031b304140f018220d060808c10707d0a084741030a006088202820460a1410418200f041430c185096041c39810519f0c0c3201851e00a080506820d20608078182005062c29410f4330a086a410315906081401070fa0a0c42410523a060867c182028040c1541050fa06080a028207d06083ac3031f406080643820ff04144241820f50a0cb54186014040c118103055040c258282384060808c1861720e0c5b41852f80a086b81820320608000187 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b116 : Block (10^30) 6474904 6546924 6038493743804091703 :=
  checkedBlock 128 6474904 0x3c040c1541032580e0826c2820cd040c0283820c3060832018506e0c0ca14103005060805010a096040c49c30307d061420810350f04140f058308c0a0803c1820eb040c71c2820af040c1685021540a0842418215e040c71c10f21c0a08d482820a0063810418251904142f818216306086182850460c0cd5c10a037061441010304b041416818502d06181e010b190042844c10304106186b83030c8041401410308206080dc28226204147bc10307306080501030af040c0143820eb040c5002821b80a08d8428605a040ca3c10314a22082806821810a0821c10342e060819018d07d060820810537a040c2e410507d0a081a410301e060808c1821c2042816810734d042c23050218b06081cc10502d06082bc10309b0a086a41030190608a2810314004140c8103136040c69010319f040c3c0182005061844c1031720608c8028208c060861818206906084101051c70a0c7a81823ed14086f410320d060817c1050690a0838410318b14083c0183019040c1e078209b140816810300a040c11810307d0414834282041040c21c182104040c35c2873340a08000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b117 : Block (10^30) 6546924 6605554 5927811566999381026 :=
  checkedBlock 128 6546924 0x1a406140c818e0d20a080b428220d040cadc2823b1041417c18210e041408c1050960a0862c5821ea040c2a8103163040c0dc50202304145002821f406085b41820dc040c10410522b0a0801430303706081f410300f0608c1c1031361408eec185041040c0a018241f060853c11305a0a0841028220806087f82824150a082a811419f0a0c44c1820461c0c2e41051220a0816818216d060817c1070870a080f02830eb040c4881860a014085c818503206082e418214a040c44c303019060811810501404146cc10309b0a08488103069043c26c1821a4040c3981030c3041426c182073041458c18207d0a0c424182005040c0c8183046061455018211314081cc1030f00e083482820a00a082f830204606086182820690a1435c1030af0608104103019060849c1050dc0a0806418202d040c0f02820280a081f41850fa1a0c1901050f5040c0c8186087140851410303c06084ec18514f041439828207d06080c818519f0a0c25818503c060876c182005040c514282041040c85c186082040c488103087040c08c18204104140a028302d0618028105109040c000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b118 : Block (10^30) 6605554 6662784 5814373853460463096 :=
  checkedBlock 128 6605554 0xff060824410314016083e81821130e084ec103109060c21c10306e16081b81820e606180502820a006084c428216d040c70818201e060824418204b040c7a818207d0a081b810317204141a41031ea060860488204104141a4282127040c17c1820eb0a0c46018607306082bc10320d06081a410501e06080782820050608e1010311d040c73050207d06082bc28305a06082f818209b06083481050cd041406428208c040c1541030cd140825810702304141cc282055043411828211d0a0848811304604142a810319a040c4b010509b041421c28206e040c4ec18308c060803c1821c704142302820dc0609180282050060807878214f0a0807810505a040c1b810322104142f82830280a0829418203c040c938103019041439818208c0608b185020370608b5438314a060830c182037040c2945020140a0c258103078040c230103037042803c18300f040c078182014060888428505a0a0c0dc1030dc0614a8c18219a041429410a0730608b2c1031540a081b818205f0a0803c10309b060803c1071310a08064103370060808c18200f04152702863110608000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b119 : Block (10^30) 6662784 6724884 5715100842455507032 :=
  checkedBlock 128 6662784 0xa040c258283019040c30c1820410414154502014041415430304b0608a0010502d040c3fc182127040c20828207d06088d428302306080dc103145060824410320822080c818503c0a0812c582005040c67c182122040c2f8103271040c4881821040a08b541821770414014185050040c2d010317c060c43810508c06150f4103311060841010524e0a0c69010309b040c1181860230608bf41052850c080c810a069040c3202820d70608b1810a096040c35c10304b0608208103019040c2e4182177040c9742821ae040c87010314f040c3fc1820be040cd701033e8040c21c2830821608c801870460a0808c1851040a0c014103019061821c1031630a0867c28309606140b418206e041c3fc1030410a0826c103028060807818202d060817c10307306089d8103014040c87010a20804141541030050a0810410312206080f02822df0e080c82830a0060c20810309b041c2d02820190a0803c107136060808c18221c04280141050550a080a010504b040c9101820c3220821c2830eb0a0803c1050c806084102821c206084601820460a0835c282159040c000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b120 : Block (10^30) 6724884 6792944 5597296666740154707 :=
  checkedBlock 128 6724884 0x460a087a818f25d06081041051db0e0814010a023040c3202820fa06084b01820a506080c810301906140641821bd041419018203c06080b418201e040c0f01030aa040c70810f09b041c21c2820230a0c0b41821f4040c2f810a0eb040c16898227b0a081f41031b3060806418501e060884818207d0608168103082040c1f41055460e084d828201e06080281821040608a281820641a080501820870a080641031310608780103091040c0dc1821e0040c118103064040c5781850eb0a142081820ff0608384103145060851410301906083ac103028140816818206406141e018202806083842820e60a0c0c810307d04148985020820608a8c1820c3040c08c282014041c3ac2831e00615004182181040c7301821ae06087805021270a08370105028040c0c810300f040c21c1822da060c7d0103032040c398107087040c4882820460608848282262060933878213114083e8103005040c0c81821d60608d8428222604288c0103104042879410304b06088d41032df0e0850028313b060c1b8182429061401410504b0a083705831680414708105005041c000382 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b121 : Block (10^30) 6792944 6860764 5496954746876071132 :=
  checkedBlock 128 6792944 0x24406081a418207d040c0dc182046040c21c1030870a087e410314f06081e010302d040c0b4282744040c0c8103145040dedc282023042ca8c2820910a0c424182032040c10410a0370a083201050d7040c3e81830dc0e0802818203706081a41030be1408320182073140852810b1c70428294282019040c2081821310608a7810a42904141682821a406083d41820af041c2081821270a0823018516d040ca5018229406082bc18200f0a0c11850201e06141681820ff0634a2810a2f8040c03c10505506141541034920a080c82820d20a0801418201e041429410a041060801410301906081f410307d060835c10505f0a0839810604604283e81030dc0a14078107258042861810701406149ec28311806082bc2820b90428e246821fe040c2441030410e087f810300a060c3fc2830cd0a089ec1050820a0808c18702d04140b4282032040c0f0103140040cbcc1050820a0811818503c060c53c1820b904143e828218106081b810307d042c4d838208206083ac1820aa0c0c11810350f0c0c064182069040c02828206906084ec1051900c0826c1821450414000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b122 : Block (10^30) 6860764 6921974 5387721185843296321 :=
  checkedBlock 128 6860764 0x28041420810322b042c0c81851810a0873010a005040c52818603706082a818303c04146a41071ea140869018500f06088fc18518b0a080141031950a142301850a0040c01410a0460a085783020190a082941850ff06081cc105050060808c1820a5040c578282050060835c1820b40a0cb181031e5040c0a0182073060823010507d040c12c28207804144741050c306081041050e60a0852818200a06083fc7821c20a141182830be041c17c10314506088c0103096042847410708706080a01050aa040c05010d1e5160ca1418200a040c30c1031540a080dc286190040cc30583041040c0dc1820190a0c014182131040c0f02820d70a0812c1051270614d0c1032711e0839810501e040c7a810300504143e850212706085001031a9041452828214a0a083ac2820140414104103096060821c1821b3040c05018205f06081e02830410c0c0281820a01e0801418206e040c1541830230a08f3c10318b06084241050b40a08ed818200f06086e01052620a0c1e010519f0414e74182023040c1a418309b040cbcc1820d2040c35c1030410608aa0105055040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b123 : Block (10^30) 6921974 6985144 5293707554059336900 :=
  checkedBlock 128 6921974 0x19060817c10301e060c6cc18205f040d1a81851310a0835c10300a060899c182082040c49c28316d06081a42831090a083481070f0043444c10512214082081821220a084881820cd06081541830cd0a0807810b014041435c10309b06084601050c8040cb5410505a0a0826c28201404140f01050a504140dc1823a7040c7bc182082042802818307d040c384183091040c2e428205f040c08c18203c040c83410300a0a083d428212c040c140283069040c1a418200a040c154103028060826c182055042823018202306086a428303c06083fc1821f4040c3481051c704141a42822f8040caa01050960a0c910103069042c5c818624906084ec1032da06080f02822e90e085b410a0280e0844c1820c30a0c49c2822f30414f7838211d0a0c30c28a1540e080f01820ff061402810511d040c21c18207d040c1cc18207d040c4c41851181a0cbf410500506082e410300506081181050ff040c320282050060806450212c04143ac10519006085b428201e040c4241031bd0a080f010700504145282820e61a081a4182154040c4c42832d0060847428201e040c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b124 : Block (10^30) 6985144 7046724 5203823876279425357 :=
  checkedBlock 128 6985144 0xf5040c154182208060c5dc10320d0a0c30c1030321a089601820c806083e818203c060802818201e0a08050282073060807810305a040cd981032df040c2587820a514081f428306906088201830dc040c15410f1e0060826c18200a06147e41030eb0e0861810524e04153241030dc0608244182005040c52818202806080b42820af040c6cc3050cd063c37018218b0e0805010328a041c44c1031d1060871c10303206086a4282104040c19010519f040c20838204106080641030af06085b410303206140b428205a040c02810305a0428a3c10701e060821c2821c2040c168103064040c500103069040c1901820e114082f828308704140b418203c061c67c10501406081181821c20608924182069040c9881821860a080c850207d06082bc1071400a083d418506e040d2ac1030820a081401824bf14081b8103037040c08c28226c040c28010703c040c41010306e041406428318b0a08438103082041435c1110461a081681851d1060821c18a0aa061835c283041060c0781851fe06080b418701e04142581050ff041421c18205504142441820af0414000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b125 : Block (10^30) 7046724 7104504 5112680437220017339 :=
  checkedBlock 128 7046724 0x55041471c18207d041c2f828202306143fc1030730a081e010718604149101050aa040c10410709b0a0801410318606143fc2820fa042855010310e0a0c4102830af040c14068218b0a082bc1050820608c6c50203c0c0c3e810303c041412c10a1a4060812c1820ff04140141820dc0a0c0a0105069040c0f0182014060833418b0dc040c1041031ae060851428224404140781031a4040c230103091043c3d4183096041462c10501e0a081cc2821fe041417c10b0a00e0828018539806081401851130a081cc10302d0a08500783172040c9ec1030ff060812c10307d06081f41071720e082f81851a9060c2081050c8040c12c18511d060808c1050c80a080a018319f0a085b428d1900a083ac182014040c1b8105028040cbf410505006342e438201e040c10410301e060821c1821fe041c0f010a014043c2bc1030c3060802810f0a5040c528182299060821c10a14f06146a41030dc06083485021c20a085c8502050063c8fc502398040c29410500f06081cc10503c060876c18200f040c1e02821311408168103087040c21c1821860a0c57810307d0428000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b126 : Block (10^30) 7104504 7170214 5028990690633230730 :=
  checkedBlock 128 7104504 0x2df0608e9c1030c8060829428201e040c4ec1031ae1e084741820f004141b810523a0a0c0f01032670a0d2202820c8060812c1821fe041c1541050780a08a50182055060861810305a040c618285041040c514182069040c604282023041408c282023040c3701850190a085281030230a0c41018211d06081b810f17204142581050640414438103069040c2a818236606342a818f0e60a082a81830be06082f81821b30e081181030b904351d02820780a081a42821400a182e41030aa061c5c838203706180781030cd040ce102821900a082941821cc041c3c0183028040c01410309106081b8283069040c424182091160c9b018232a0e0817c282069040c01418203c04280781051ea041415410300f0a0c2f810307d041432050218b060821c10706e0a1437028247e060916c18207304147801821130608ac810a1bd04141b81820ff06180b41050730608014103122060860428214506141181821270a084ec10506406180781820690608528103037040c02828206406083e81821ae0a140dc18205f040c0a018507d060857810500f041426c282127040c000502 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b127 : Block (10^30) 7170214 7229094 4940344384303012817 :=
  checkedBlock 128 7170214 0x91060873028311d041c65418500504282bc28226c041415428306406083341820550c0c7bc186073043c5641820c3040c1cc182069040d77038216d1e081041050500a080a07820a506149b0105055040c4c418521c040c5c810304104140c850200a06086a4282082040c05028302d040c16828200506081041070be0a0858c182294040c4601030140a0c15410303c0e080c8282131060823010f2ee0a0c488103280041408c1031ef060893810310404143d430313106083e810514f040c35c1822530a0c2d018201406180c828200506086181050e104146b81850e1060808c10308c0a142442820aa042c08c28301406083981820280a082e41820640a0c11810f0be040c334103014060801458204b040c974182005041450028202806081e028211314080141030be060821c182055040c11838203c06184c4182195040cb9050300f0608014103136060835c18223004280a028306404142801031a9040c6541821e0040c35c103172060834818204b060c5142830a00a083201850550e084101850910a1460418501e040cd481030af0a0c2a82820af0a08000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b128 : Block (10^30) 7229094 7294564 4851906152549821251 :=
  checkedBlock 128 7229094 0x104040c0b410b10e06087081820be061455018213b140819010515e04341f42832da060c014502014040c4c410a1db0e08488185041040c514182168040c0c8283096040c4c41050b9061408c2831c7060c1a41050aa062c2d02830aa0e084b018204b060862c103019060808c10306406089c41821220a0c0f010303c040c2941031d106082801031590a0c0a02830230a182e41030a5060848810300a041c3e8103064040d47810500f0c142bc2822e904140281820461e082e450200a040c2081050be040c7d0103069040c2801820640a085b418207d0a0c1e01821040608014182217040c4d8182064060821c28206e040c30c10310406080b418549c041460410305f0a0c4d81830690a0c51428200f042821c185055041421c182023040ceb028204606083842822670a0c15428211d04444d81821d106088fc10308206141a4182096040c6b810306e040c208103276040d5901030d704147bc182352040c51428306e06081a4282028040c514107087060866810304104141b85021bd061401410303c060821c182104040ca2810510e0a0c3d42832710608000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b129 : Block (10^30) 7294564 7367764 4760033974707492300 :=
  checkedBlock 128 7294564 0x1310a0c1181820370a0899c10502d0a182f8105014040c5501050f5040c154186019040c4b05020371408078105082041430c10308706083ac1031770a082bc10301e06084101821450a0830c10509b0608118103064041c48810312204141182830b904280a028219f060880c10323a061441018209b0e082301034ec04142f810512c040c74410304106083e81050fa040d8742830230a0862c18709b0a08078103064040c03c1030eb0e088c0107276040c5f0103069040c9c41820b9040caa018202314141cc1030d706140142833e8060867c28205f041c17c282069040c3201820a006080f01820050608f28107127040c35c502041040c4241820af040c4b05020281e080b41861cc04141f410314006081182821590608a501051cc04147e428309b0a08e7418308c0a0807818211d060830c103023060862c10503c0a0807828209b0a0835c1033c0061cc441820ff040c42428214f04140f028242e0a0838418214a040c58c1030870a0866810322b040c73018222b0a080f010305f040c370183055140862c10a3e31e088701030af040c15428204b041c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b130 : Block (10^30) 7367764 7434894 4673719563809631053 :=
  checkedBlock 128 7367764 0x91061426c18212204141901030230414b18f8208c06083c018208c061817c282055040c2585020dc0a090cc18209b040c21c18204604145a01030f5040c028182037060c71c10307d060826c10703c0a085dc28248d040c52818222b060869010a0be042862c10322b06141041050c30e082bc10300506143e828313b04141041820230a0c12c182091040c6b82821a906143201030b4040c9c410312c0a081042820c3040c32018209606183701820b4060876c182217040c4101821402c08294182069040c57818215e061858c28201904141b818231106081542831cc06086401821cc0a087f8182005061c3fc10308c0a089d818200a06081e028226c0a08ce418213604144381030460c0c050105064040c43810512204142941030f50a08ac8103096040c1b810319a04141cc2830690608050107096040c0c8103055040ca282820c806083fc18204104140a028222b0608d9810a08c04140dc10302d06182e41051ea0e0816818502306084101033cf040c2bc182285040c3d450206e040c08c1071cc0e081b81850140e0867c18209b040c1401820b40608000186 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b131 : Block (10^30) 7434894 7504974 4588190853831194891 :=
  checkedBlock 128 7434894 0x235060870828321c0418d482831e5041455050223006080c828200f060896010304b040c6b8282050160816818207306080a0103028041408c10305006082e4282046040c0c8383159040c3fc18202d040c1541821b30c0c050382361060c6b81036d1061432028305006081541820aa040c4ec10b0ff0608528105154041403c10308c0608460182145060c8ac2831040a084c418204104140782820a50a080781030780c0c4b010618b040c06418201e040c21c28318b0a082d01030eb040c078282140220812c1821fe040c460103078040c5281030050a0c61818205a060839818236b06084101032da040c5502830dc0414438103168040c1b810307304142441820af240c0501820910a089b01051590a0c62c282069040c3ac1821fe040c11830301e041467c10a0b90608b2c105230060c6182870b406085b418220d040c21c50216d040c0dc282208040c1cc1050ff06082f810303204181541031a40a0826c282023040c280182a78060803c5020190a0c3481820a0061408c182073041c62c18304b041426c1820c3040c06428504b0614a64182096040c000285 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b132 : Block (10^30) 7504974 7571954 4505842366149937528 :=
  checkedBlock 128 7504974 0x299060837028310404149381030be040c6cc10309b0a0848810310e041c0c810700a0a0d54010a186040c0281030690a0ca642820b4040c4101031ae043812c106118060834828205a0a0819028200506141b8283104040c370105041040cf8c18202d040c1f428218b040c70818505506082801030c8040c438103082040c0b41030140e080dc18201e040cca810300a040c6041051450608190283186042815410710906080f010310e040c6181030820c0c2441051fe06080281820190a082941070410608488103028040cdfc1033ac061439818207d0c081182830fa041433410303c0a0865438221c040c4741030140a0c0641820c30a0c2a838220806081b82821ef0a0873010302d040c5b428314f060c65418208204285f01031360414938103069042c1f418632f1c0cab4182005040c48818214506142e410305506142f8183046040c6541050af061c28010301e0a0c10410326706080781032ad060c0b428300f040c11850208706082a810511d040c03ce820550a0c76c18619f040c1cc38202304281cc28225d041430c2822cb040c16818223f0608000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b133 : Block (10^30) 7571954 7638984 4429075582811805044 :=
  checkedBlock 128 7571954 0x55060a670103258040c1f430306e0608cd0185087060821c103244060888438214f040c3fc18210906140281820320a0821c182104040c7a81072f304141401851a40a085a05020cd0a0808c10a1310a1c0a01031040a144b010313b040c3ac182249040c17c502082040c2941030460a081041821a90a0c1041821360414140103122041c15458302306085dc10302d0e085a010302d0a0ca002821c70608118103064042c2f8103366040c25810309b740c48818200a0a080c83020cd061817c1030e60a182e4282078040c0a010311d040c51450202d04281a418204604344c4103069060806410521c06080dc1820a00a0c08c1050a50e082f810302d042880c185276040ca7810307d04280c85022120a1443818203206083c05020aa0a082081820370e080f010516d04285505020c306141041050f50a080a0103050040c12c10309606082bc1822800a0c12c1052300608a142820320a14104103131063c10428317c06080a018203706080f01030f0040ca78103271041406418231b04144243822e9041403c1820f5040c24418616d040c6b818504b0608000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b134 : Block (10^30) 7638984 7712094 4347274870353365090 :=
  checkedBlock 128 7638984 0x7306082441030af0a080b41053390a082581050140414118103285041438418221704140b41820d2040c87010345b040c7802860be06084b01820aa0608af018600f060838410302806081cc2821630414e9c18221c0428d8410706906081041031b806140a03820a00608b7c182078040c30c10316306080782830d20c0c76c1032260608604182230040c50010305a04140c810a03c040c3fc1031a90a08960103172040c30c2830231408a3c10306e0a085b41820aa041caa0103276040c15410307d0a082441030e10a0801430303706081681030af041408c1820730a0c1a418e08c04146f410307306080b410316806083341823a70e0c32018223f061c50010308704140b4302069040c3701820780a0871c782032040c4101050190a140501861680a088ac383078040c0a0103082041430c103168060869018200506084241050b906080c81051400a0c2bc1030460a081041861450a0c870185028061876c1821db040ccbc182302040c2d01050d7040c0f018517706084b01070af0414f641821b80a0c10410302806081b81820a006087801821ae0608000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b135 : Block (10^30) 7712094 7777514 4269730465175646072 :=
  checkedBlock 128 7712094 0x4b06087a810505a041408c10310406080781821e006186cc1820d204143341053d4060c3fc18204b041415418205f040c0501854010e1421c1030e1060849c1831d10e0c76c1032210608190105082041401410303c060879418221c040c06410309106083d410312c0a083481821f90608780103041040c4101820910a0853c10535c0e080501821860a081901820be06084ec2820af0c0c1a418209606345dc10707d06186041050b9060821c1030ff0a0d0e0103109040c1e01851cc060857818204b0a0862c1070780a087f83820051408528103087040c078182041060816810a131041419028200506140b43032f80a081401852a30a0803c10304b0a08eb01031f904142441821680c0c2e410504b06087f810302d040c0501820320618b042822e4040c1a410304606080b478200a0c0c42410704b06084d8103005040c2801820050a0851410315e0a08500182050060816828216d0a081541031360a080c82860050a0842410303214083981820a50618488105069040ca503820f00a083fc3820aa1a0c21c1030aa0608c1c182212040c1e028508c0414000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b136 : Block (10^30) 7777514 7855064 4195508127101357401 :=
  checkedBlock 128 7777514 0x2806080f07822210a0875810305a047c064107172060970c2828f7040c2801821cc0e091441820dc040c19010305f04142302820e60608154182028040c1e010300a040cd2010714a041412c10b28a06084c4282181040c74428200f0a0c5b4282041040d2e8185104060853c18d0aa0a0cd841031400a089881822b7160801410300f06140141070aa0a0880c1820eb041c3d41820050414014282519040c0c828215406087f81820f0060826c18201e04146401050fa040c30c2832210a08168103019040d0e02821ef2208438283078040c1403030c3040c84818206e06182443833a70428a78282177060849c10a014060812c18517c04146e01030be040c05028302d040c26c1824380414ce41850c806081182820b906081b81030a5040c2d018208206088d4282096042820810500a040c0f028303c040c5b438306406080782820aa0a081cc1820960a140c87030c8040c0dc10a0cd06081a43030141408d20182109060808c283104060c08c18516d0c0c9c41831860c0c47410300f0a082d02830be040c730105113041426c1822210a0c1041820dc0414000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b137 : Block (10^30) 7855064 7925424 4111896693407714271 :=
  checkedBlock 128 7855064 0x1db0a0821c10500f06080641052a3060880c18300a0614528182005060816810a320041435c1030690608028103041040c2801820b40a083e838207d061c7a82830af045c1cc182113040c3ac1822da040c7a810a258040c83410314506083201030eb040c0642823b1042811818205f060922010a145040c53c18504b040c050282028060832028205506084c41032300a082081820d206087a81820910e0820810a0aa040c12c10703c06140501860af0a0c15410503206080a018700f06080641030320a085781823ac061437018209b0a085c81030460a0c48810a0a5040c028282087060835c1050dc0a0819030204b06083ac1031b30a0940010319a040c19010504b040c8201820ff140819028311d042c5c818205a060a7ec18209b04142d03820e60a0807818218b060830c1050e6060891028210406144602820af0614460103073040c07818208c0608a8c502159040c3482821360a0c604186154040c064303023060858c103064060879418215e04147d01030be040c62c1030e60608014182046040c0dc1850a50608bcc1031b8061432028205a0608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b138 : Block (10^30) 7925424 7982234 4045645193222468931 :=
  checkedBlock 128 7925424 0xd2042838410501906181f410317206142a818212206141902820320608028382005061446010306904140781820230a083201031db040c0142820aa040d05410d186060834818209b0608028107091040c7802820e10a0849c28316806084d818508c060867c18201e040c39810302304144b07830410a083ac1030190a08460105069040c25818218b0608938105168040c10410315906081a41030f0060817c18201404141402830be040c1cc1031d1060821c1050e606181685820be0a081041822d5040c2942820ff040c3702820640a0830c1821ea0a14078103064040c08c1030a50608f28103050040c1cc1030c30e0830c1030aa0a083ac182019040c08c28202d040c65428209b040c424182005040c7bc182050040cb40105087041407818514a060807818214006182a828202d060812c1031ae060803c3821860a0c780583091040c3d428606e040c5141031540a0c2e4182023040c514183041040c50018201906083ac1032a80e090901822710e0803c11e384060801418600f0c0c1cc2830050414014282186040c4241030fa14081cc186019040c000382 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b139 : Block (10^30) 7982234 8052174 3981574108659007695 :=
  checkedBlock 128 7982234 0x145040c6042820a504142a81820b90a08140103145041c37018215e0a082a8182055060820810320d0a0c320382087060841010301e042861810a05a043408c1051a40a0849c28212c041430c10b00a06145501820230a0848810326706142a81821f40a0830c282050040c30c10a1a9060817cb0306906084101032a804284b028319f040c17c182037040c8481852121608064182159040c03c50209b040c3341820370a0c6401820be06087303820fa0a38a8c18205a040ce9c103096061421c1820780414c5810a1c7040c58c1870eb040c0dc382253043c61818213b060862c1030230608398103181040ca3c50203c04141a410503c0608474185055043c2085020410a089ec10308706087f81053160414c941030dc0e0851418204104144d818203c06081541830af040c5a01821cc06188e818205506084c410309606083e818203c0e080a02821450c0829410303206082bc18505004140b410507d060842428311d061433410503c0608dac182136041c47410603706080b4103406160880c18622b040c3c02822800e0814018500f0a084b0103212040c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b140 : Block (10^30) 8052174 8113794 3919467364547104509 :=
  checkedBlock 128 8052174 0x37a040c1b810b181040c48818200f0a0841028309b040c2581821ef060806410501906084c428302806081682821860e0943c2822df041853c182249041401418505a040c0c810306e040c24410b0a00608794282073040c5c8282023060961c10302d0608168103082040c12c1030b40a081a42820320a0c564183087060820810332a0a1430c1030410e080c810309b04143fc28230c040c01410325d060849c107109060830c1031310a0801410300a06083e818202d0a083986830c8040c2bc105046060814050217706080281030be040c67c1050f006080c81820050608488103028040c4243030820c0835c182005041408c282023040c5501820730608668103023060c67c1821f4040c19011117c040c3341070b4060867c1820320414b2c1030370a082bc105005060885c10705a06086e018200506141681030dc160c064105037060819010308204145b410305a060817c1822850a0ca142820910a0c064182055040c2a82820e106081f41031310608320283262040c02810306e041434810304b040c67c2820b9041406428252304147f81830550608000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b141 : Block (10^30) 8113794 8179874 3856989866327843459 :=
  checkedBlock 128 8113794 0x2850a08730383348041c0781050aa041403c1030b40a0c0a028200a06081041820c3042873018207d060833410508206080c82830be06080642820d704445142820230414230882014060c5a018500a060870818203c060caa01820820a08294182122040c0a0105140040c6181050cd04148701820460608dd42821e0040cdd42831f91e08118105073040c028282078061423018201e0a081683822620a081681821e006142e41820b4040c82030305f042817c282019040c744502136040c1541051f906081541031950614208105109040c21c2823ac040c3201052e4040c4b010305a040c2801030a5040c0502820aa06080c82851771c0c0781031271e0c03c1820f504140a05021270a149d810305504148e85020050a0812c10337a06084601820d7060847418a09106084381030b40a0c1e010309b040c35c18605f040c6a41820640414078103127040cca82821c714082941030c306085281033bb040c12c2820cd04140f018200a06140dc18232f040c5141821db0a0c12c50201e04141b810719f040c4741820be04146541031cc06080dc28208c0414000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b142 : Block (10^30) 8179874 8230024 3804467343652596043 :=
  checkedBlock 128 8179874 0x550a083fc1070f5060835c1031040a0808c1822120a0c8201030af0a0c014182005040c49c18215e040cc581030c8160c2bc1030820e083c018204106141901030c304281181820c306080a01030cd0c0c7a8182069060835c1031f406181cc282190041474410300f0a081cc10307314087a8105109040c07828208214082f818203c06080b428217c040c0a0105104040c208105073040c03c2820dc0c0c0141052670a080141030230a08a00105122040c258105050041437010304604281541031181e085b41821bd040c55018207d0a080f01050a504141401821720e0819018210e06080a01821860a0826c502050040c0c81070aa040c12c10332a060808c18200a041437010316d0a14384182091040c01428200f040c0c8182005061417c1033980a0816818507d061401410322606080789822300a0805018211306080283830f0041449c1051720608050282005060815410d02d0608aa010301e041410410508c16084ec18202d040c3e81820640a0889818505006081b81820231e0829410300f060c2f810302d040c33428202304281682820411608000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b143 : Block (10^30) 8230024 8291424 3750560471527476865 :=
  checkedBlock 128 8230024 0x1680a088481820d7061403c1030731e0853c1871ea26080501820640a080b41820af04141b81820a5060807810b005042848828204b060830c103055060902c10301e0a08050282055060826c10350f06081041050c80a085a018226706080b4103122060807818206e06083fc282280040c12c18501e06081401821f40a0821c182014040c71c10514f0a0807810302d040ca6428215e041c0a030322b042844c182019040c56428508c043c0641030aa06141e02823110a081a41030dc06081f4502041040c08c18214f160c34818204b06082081050230a0c20818207d0a083ac1030a50a08488103078040c4b0103005040c85c182082040c780103041040c1cc182091040c4b028209b06082f810308704140a018509106082f82832d50414a7828204b06080dc105046060805028210e06088341820190414064282041042821c6823ca0a0c2bc1070e106084381032fd040c34818211806085b4282078040c21c18301e0a08cf8182334061405018210406085147822b7041c94c6820aa04144ec10302d0a0801410309106083d4283050060833418b1a9040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b144 : Block (10^30) 8291424 8356274 3693775122774795540 :=
  checkedBlock 128 8291424 0xcd045803c18200f040c1a41820f5040c06428505a040c654103195060861810314f040c0a01820af06080f01030e104180a03820e1061c2f810a235040c5a06820d70a080641031040a081681823610608a3c103037061408c1032b20a140781850cd06081f410315e060817c2820fa040c1cc103122061426c28201e060c97410325d060866828327b040c064182078040c1a41030e606080dc28201404140b41052da06081681820aa06081e01850a5060826c1050730a080f010705a04147441072d506081543030c306083ac1050af06085141031720618488182037060821c1032030608a281051040a0c71c103014061c1682820550a0887011d0b904140dc2821db0414514182078040c0f010307d040c76c18225d040c08c1820d204143d41050e10e0c0141030a0060833450211d043421c18225d041461828204b0e080281033890614104282163040c0642821cc04145001030640428ab41031040a08168182005060848810510e040c4c428308c06087941820050a0c8c01823890608cf828306e040c28010505f040c0a01820dc060849c2820b90414000782 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b145 : Block (10^30) 8356274 8425144 3636880297480618374 :=
  checkedBlock 128 8356274 0x2d04145781820be16081b81851220a08078182064060812c2820730a0c14018203c0a08a5028239d0e080a01050e1040c1f418201e0414b68105041040c0c81820140a087e418222b040c7d038215e060820818205006083341851d604140c81850e10a0d6585021630608230103208040c21c10528a0a0830c18215e040c76c11704b060808c1032a80614140282069060815410501914080781051a4042c7a8105186040c618105041040c74418f17704140501820411408780103041040c1a41820f0041405010503c040c4ec1030be1c082a81826360a083e828202806086cc182096040c1cc1033a70a081041030140614f3c50202d040c50028306e0608064182122040c30c10a04b06145501071a9040ca6418221c0a0c9241050c30a085141052b706083ac1030dc061c0641820280a0c4b01051ef042c98818d050060c438186014061838428217c040c0b410302d0608bcc1830eb06185b410305f061421c10504114081e01031ae040c3982831a9040c1e01820c3060819010a0e6040c2f81051d6040c0c810504b040c42438201904142f818205f0a08000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b146 : Block (10^30) 8425144 8490694 3578045482671819088 :=
  checkedBlock 128 8425144 0x23f06080c810a18b0a0c12c18204b0a0c2a81820f50608514103050060812c382285040c028282109060862c10333906080501050af040c0f018202d0608154105091060817c2831270608488103109040c2e428201e060c14010307304142bc182096041444c10321c060853c18209104141681820d2060878018209606085f018219006084c4182230041408c10303c06080501821f40608028282226061428018234d0a0849c1031400a087e41822bc040c64010a0b4040c4241030460a087442820aa041426c1050ff0a08104103096061489818608206083ac282069043c87018509b060830c2830aa0a081a418301e04151581030a5040c07818216806082081820780e0855028201406084b05020a00a0825818504606082801820050a081181032440a0c154107262060835c5824fb060c07818211806086a4282028040c6e0285096040c1f4105082060801418219f041cab41820a5040c2445820c3041441018209b0a086cc18306906081181030780a0c5a028322b040c2bc582014041432028305a040c08c10318b0645388103046045414010318b040c000302 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b147 : Block (10^30) 8490694 8557264 3521776458989944770 :=
  checkedBlock 128 8490694 0x221041c3fc5820730a0c05018e0640a0823018200f0e08b541031ef060815410309b0a0844c1030b9060862c28301e060826c2820c8042811810307304142a818212706086a410357806082082820c806081f428201e040c7d01030500414028b0301e041437011400a040cb681030c304148841850280a0c0a0105005040c5a018210406080782820552e0814010a01e040c08c10318606080dc18208c1c0c0281030550a0c83418203c041405010527b0a0c47418201e040c41018347e041c17c1030c3061446010a12c040c1a41034e706081a410304b0a0865410304b0a0885c103028060862c182104042808c1050be0608654282041040c80c182005041446028204106147081030410e0c2d01821450608b041031c714086a410309b06142e410300f06080c810304104146403821c7061833410319f0608d201030eb060caa028206906080141030d7061415410306906089b010508c0a0c0501832a80414028103190041485c10323a0a085002821450608618103014040c4c41031220c08190282037062c7a81031400e0c4d81030f5040cb541820780414000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b148 : Block (10^30) 8557264 8614994 3472827263498144167 :=
  checkedBlock 128 8557264 0x2806140c818212206084c4502104040c0c8107082040c730187154060c258103055040c06418603c040c118103186040c3481030dc040c0a010a0e6060c0f0105028041c3fc10306906080c81035a504283e85020af06181a410307d060cb181050a50a0c19028205f060829410311d0a080781030be160c0b410a0d20614424182055040c0f09820190a0c0641050af060830c1032670e0c91030308c04143fc10305f1408c441031590a1cb1810510e040c2441030eb0c142a8103271041412c1821c7060c7e4182127040c104282041040c0a018502d0608668103041045c21c28219a0a0c7801030cd060c8ac2820aa0a0c2bc1032940a0837028201e06080a018206906081cc1030870a080281030f5041ccd02820f00a083e818203c06090401820370608028103037040c2bc1820dc040c230103064040c2f810319f04445c81820a00e082f81820690608190103140040c230105096041c078105069041408c1851db040c07818500a063817c182082041437010304b04141682831720e0866818201e0a0846068203c06149ec1820ff040c10438218b040c000185 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b149 : Block (10^30) 8614994 8668084 3430003230199453655 :=
  checkedBlock 128 8614994 0x23040c80c185069040c320282271060810410313106082441050c806083c01850d206140f018508706081cc1051ef06087801030cd060c37028200a06080a01831b80a0803c182019040c1a42820780c0c0282830be041c20810638e0c0c10410a11d0a089102830b4042cb04107032061c1cc383122041421c1030550a082d01050d2062c4c410507d0a085781031900414460103005040c10418214a041420810505f040c28018207d06088ac10517206082f81820be0a0833418d34d040c0141820d2040c0b41032261e0841018503c1a080f05020460e082f818214506083341030a5060847410534d06144b01030460a0c0f010513b04143ac182050040c43810710904140c81820cd06086041030140a081e018200a06080c8282005060879410506e0a084601821180a0824418500a040c2081030d2041c2081050af040c2e4382078040c550105393040c3fc282023040c16818205f060833410a05506081a41030280a0821c1820320414320283041040c1e030702806145781820aa06082a8282037060808c3030e1060803c1030af06081f43030c30608000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b150 : Block (10^30) 8668084 8740024 3379853116272471911 :=
  checkedBlock 128 8668084 0xa004146f410300a0e08dac18238e0a0c4c41052620e0811828211d06081041030050608438103096040c488283104040c0141070b414083ac28227b04142bc2820ff041406418506e040c6cc105064060880c18201e041438428535c06091442822bc04142f81030eb040c08c1850a5040c4742820050c0c1181820320a080281820780a0c3202821c2060830c1821ae060c280283127041c61818205a060cd7018205f060817c2830b90608500107258040c2941031c70a085141030370a0807810d1ae0414154103028160c06418214f040c104186109040c474182235042c3fc1820ff040cb40182082060821c682145040c6e01850500e087301821360a082f8182361060865428305f14084b0103109040c0f050228a0a081f418202804140641050af16083201870f02e0c1041030e6060c3981820910a0837010a055040c4b02821e00a0808c2820aa040c21c10520806149742821a4041c1a410520d0a14b7c10518b06083842831271408834185078061429418b0f5041420828218106080641031ae0a084d818228a0a082f818502d06081b81031950414000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b151 : Block (10^30) 8740024 8810044 3327947635941746752 :=
  checkedBlock 128 8740024 0x11d061408c18203204149241030820609478282078060939c182032040ca78103055040cab41852fd040c3ac18205f0a0c25818211d060857810329906146682820be06082d02820730a080dc10500f06080c810300a04141041030870608028105145040c988282186060837018202806083e85020460608528182050060825818514506082d01030c3040cce4182069040c3fc1824c4040c1041050910a082f8105037040c5c850209606082301821fe0a083fc2820dc040c3c010502806145b410542e06196942850af040c9d828203c2e081b828500506087d0105028040c2d01050e1041d04018206e0e081cc18225d040c10418203c04144d8105113040c35c18605a040c050103032040c03c1053ca06086f41820820a0c2f810508c040c1e010a005041408c282186040c4d81030eb040c2301822260e0821c18b087043456418203c041441010502d0a145b42820af040c0c828215e06082e41820cd04141e018226206085501821450a081041070cd0a0808c10a0e10a0816828305f0a0c02818303c140808c28220d04141181820500e0c4381821220608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b152 : Block (10^30) 8810044 8870674 3275228470008586049 :=
  checkedBlock 128 8810044 0x6e04285b4283005060825810515e04140642830eb06145141031400e086a41820c80428500103136040c71c10304b06083ac1030280a08d7018201e0a080a02821cc06081f41820aa041462c103073060817c2830dc06080502821630608f28683046041408c10308706080dc1050780a0c1401820dc06083c018218606080dc18214f0a0c0c8182041060811810308204140f0103041040c3fc18214a044c4ec105221060814028322b040c9c418205a04149c4583064060801418205a041c280185168040c4b01030f0040c0a01030d7040c0c818201906080141050870608b0410f087061812c1050190608a781030eb040c1b818223f14089881030f00a0c3d42831b30608708103087061410418212c04141e01070c804143fc283442140820818203206080a01821f906085282830460a0c17c1070370a082d010d29904140b43820a0040c2801050a5040c25818202306081041050050a082a8103046043c65410508c060c168182181060815418311d0a083842833cf0e080282831bd04282d01820aa06084881850690a083ac10324906081cc10526c0608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b153 : Block (10^30) 8870674 8941124 3225767859556279960 :=
  checkedBlock 128 8870674 0x87041c014186307040c064182087040c1401820be060816818218606083981820a0060858c1820be0e0c43810a01e041441010d0820c0c8d4105032060814018238e160803c18502d041ca3c18200f040c618182069060830c1030ff0a0880c10300f061451410503706086f428301906089ec10316806141f41820a0040c0141070280a0817c185208160d45010a17c040c0b410503706143c0103014040c1a410d08706140f01052c1041c10418b069040c9c428228a04147e428300f060807810703c04144b010710904141cc1820cd0a0c3d41820d20e0c0b41031860e0802828203706082081050960a0c0641030eb060807810300f060c2301821680608c1c282073040c8705020960a082a8285023060c7f81052490414154186014040c5c81051cc040c6b81033d90428c581821860a08014282028040c6e0103023040c7f818604606085dc1820eb040da683832e906085141030460a0820818211306085c810504b040c16818204b06084881036d604141a41032b2060c5501820a00a085141820eb040c208282055061426c10315906081a41050ff0608000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b154 : Block (10^30) 8941124 9003124 3181310495065626465 :=
  checkedBlock 128 8941124 0xe10614c58105032060c71c10510e0a08ca8282082140820818d08706085f0103122041c08c2830eb0608c301030370a0c03c185078042810410514a0a0867c2820e104145a0182041060802810312704147d0182041060853c1030690608780103064040c9241030190a08f781052e9041c46018218616080b45050aa040c1401030f504141b85821b306080f0105019040c05028205506081b8103032040c2f818a04b040ceb018228a0a0841018215e06080b438201e040c438103104040c3fc1030d70a0832010a20d0a0c0dc282087041c1681820c30608118105064040c1a41030461608988182140060817c18213b040c7bc682041040c0c818215906085001051d10a0c0a05020c306080c810a037040c01418618b040c1181820a00e085001820870a0821c10307d1a083fc1033f206081a41820640a140f01030b4040c26c10305006140145031c7040c06418200f040c0c818231606081cc1820c3040c0a02821ea06081181820f50a084d81032ee040c0b43030050a08550103032040c56410307306086f42831ae06080781820cd0608b1830304b040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b155 : Block (10^30) 9003124 9065944 3134717604177750668 :=
  checkedBlock 128 9003124 0xa00a080f028208c061808c282055040c26c3821ef040c4d818205a0e0819028213b0614c1c1050d7060806410509606082441820dc040c87010509b041466828215e06083342860cd040c0a050212c060858c186014040c2f810b0c8040c05010530c040c05010305a060c0a0103087040c44c282041040c7d01820550a08118105235060c29428208c0a0c0f010303c040c3841030cd060830c10314a0e082d038200a1408a5018217c060871c282064040c47410507816080a038223006082e42821ea040c3d410314006083fc1820320414244103064060803c18311804146041030cd061c2581030dc060c02868303c041c2a810719f040c07818216d0614af02830820414528103005040c0281860be06083e828206e0608974382091040c21c282078160c2f81030d2042814010a069040c014502285040c64018211d0a082a8103037040c20828217c06142a82820c80608aa01820190a0842410a25d060c42410a03c0a08dd41831f9040ca785820dc061432018225806081042820550a0c10418509b040cadc1830140428d5c2832080a0c5f01861180a08000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b156 : Block (10^30) 9065944 9133124 3091082310707968620 :=
  checkedBlock 128 9065944 0xbe061435c18219a041410410304106080a0105032040c29410526706086cc10a019060823010348d04142d018202d060805010305004280641030a5061419010d014040c2581051e00415540107028040c1681030aa040c1e010304b040c21c18246f040c17c282005040c70818d03706140b41031400608c4418205f040c078182028060c2802820c3060834810513104140782820fa160834818507d0608230103276040c7d010312204151d02830140a0c028103064040c1041050690a08a28283325040c3842820fa0c149d810518b043c064282087041c3fc1850be04345c81031270a0c1cc182023040c0b418201904348c01820dc06084b018205a06082bc18203c040c3fc28308c0a08cd01820910a0841010a05f040c4241820d7040c23028222606144c418223a041448810a28a040c2a81030640414168103109040c884382073060c80c2821b3040c0501830780614b181851901a0899c18202804143e81030a00a0c5dc10506906080a01071d1040c7a818203c0a0830c282019040c49c18601e040c83410326206081b82821fe06080281820dc0e08000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b157 : Block (10^30) 9133124 9210824 3042664503576881970 :=
  checkedBlock 128 9133124 0xc3040c2081820050a080dc10526c0a08884182005041437028302d06184c41050500a0848818219a06089602821630a092481051cc041430c1030ff0608208103276040c4c41031d606085f01851271608a78187087040c12c18200a040c910303078041471c1050c8160821c1821c7040c38418d0e10614aa01820410e080a02830dc040c1f41051770a083fc1030fa14086f4182046040c258103244040c0141050af0a082a81051db0a0c62c182140040c7801050eb04140645020b904147e428205a041c1e010534d041c1cc282019041497418209b061d4782822c606085a0182127060801410302d0a141cc10a05506080141036a90a081b8103050040c1681051c704143c03820b40a0812c7820dc040c21c10705006141b8383140060867c182145040c5785021e006089c41820af04142bc18203c040c1901030780c0c1902830c3041467c185046040c56410312c0e08014383046040c4243030a5061847418559106088d4105168060832018202d06083341071e006080c8183032060865450257d040c3702850d206089241822d5060c6a4182005040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b158 : Block (10^30) 9210824 9277334 2996593875005865479 :=
  checkedBlock 128 9210824 0xb4040c08c1031e5064c3843030640a0841018e1630a0862c18516d0a0828010300f040c6e0282113060803c10a0b906140503032da04146cc10323a0a0844c50206e040c3ac1051e006084601821cc0e084ec18707d0414a642820f5060c014182064040c104105091140842410f13106080a0105028040c8846850af06082081030551a14c9418205a040c0781030870a0cbcc2820af040c1cc28201e042c53c1050ff0a081cc1031a906142082833ac0414410103230041407810341a0a0c5641030050a084c41031f406144b02821680a081cc28224e04141f41030aa060823018212c140815428216d0614014503041040c9881850640608320282028060c014382159040ca6418202d041435c18509b0a0c1541820c30a0c28028253c06085642822df0a0c0c828201906081e010328a040c2bc10322b0a0849c10301e06080c81850910a081cc10502806080b42821f90a0c6cc182050041c0a028315e04142bc2831220608294502019040c11818214506083981030ff040c064182109040c2301820781a083202822d506080b410511d06085c8105069040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b159 : Block (10^30) 9277334 9343344 2952258545031919725 :=
  checkedBlock 128 9277334 0x15406083701821720a087d018202d0a081542830190a140f010314a040c5141030b40a0c23028307d060812c1851b3060832010500f0a0c1f42820d7040c0a018222106081cc107032060829418220804141541032120a082a8182037060819010300f040c4d8382087061437010702d040c5c82820550a0c17c10507d0e081f410305a063430c1820f504147802820230a08258105136040d54010309b04148342820b9040c34818211d06084b01031680a0c26c10323006080dc2820aa041448810302d040c20828223a0a08e102823340e0862c1821c7040c2bc1821db040c71c1820d70a0c1541821310a0c26c182032043c7441030050a081a41030c806082bc182023060c0dc182140040c0501051d60a0c4101031a404280f010a1f9041c08c182177041c44c1821c70a140781820d206085dc182028040c0f0303041040c8fc1821c704145002820aa06082f81851ea06080f02820d70a080b4103046060802828314a06082081870b90608488105410040d1bc1030050a080641030e60e0820818207d0a0821c10301e060837018239d0a0882010a1fe040c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b160 : Block (10^30) 9343344 9404094 2915406585166522809 :=
  checkedBlock 128 9343344 0x7806081401823de060869018b0ff060805010521c040ce9c2830c806080a018207d0608334105050060c26c1852800a0c0dc105091060817c28305f060812c10734d06342a8103014040c0dc10545106080f02831540a0caa010505a040c320103023040c7a818212206080a018202806083343821a904146183820c80a081541821400e0c66810344c041c21c28302d0a08208283055041c2d018219006089b02821fe06087d028211d06086681850c8040c014103078060833418512c040c35c1030910608258183005040c07818212206085c82820be060817c18215e04140b410303c1408410282005060808c1051360a0c0b41820a004141cc1031e00e0c2a828200506085001851860a0c370103032044c21cb0323f1a0835c10302d060819010504604143c0103032160c384105253060820810305f065406428205f1c1433428205a0414b401050af04146f41821b8040c21c103028060835c28213604141901030d70414064502154043c21c1030140608280182172060c2a850211306083d41051130a081041030f50608154105109060808c1031040608000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b161 : Block (10^30) 9404094 9467354 2874603195782840451 :=
  checkedBlock 128 9404094 0x14041424430301e06144b01820be0614230182032060808c282014060c3201070eb0a0c0b418211d041c0f01861090a18168103041040c6a41860aa040c3841030e60a0943c18200a041470810a032041433410305a06082301850550a083ac10523006089d8182113061406438306906182e41050230e081181030e6040c06410300a0e0880c182046040c69010a25304282e4182037041470818218b060870810f02d041460418208c040c1e010a0dc041c01410320d060834810511804287081031cc040c3701034a1041411818221c06082801821220a080b4182221040c16818513106081903030dc041408c1030b90614014103091060876c28325d06143d41031fe060830c18201e040c0a01030c8040c1541031db0a082bc10506406088347820190a0c30c182113041401428202d040c21c182087040c0f01820c306082a81030a504285f018200f0a0a22410308206145dc18205f040c28018724406081b828201e0608d341821a9041421c282073040c49c18503c040c11810303c040c2bc10317206144d81821bd0a0842410d01406084242820be040c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b162 : Block (10^30) 9467354 9535034 2836020399584602067 :=
  checkedBlock 128 9467354 0x181040c4882820be060816828220d0a0c20828301e041c7e410523506084242830c306340dc10506906081681030af040c2945021bd040c0b4182145042c1e01822ee060821c182145040c21c2822c6040ca50103037040c0282822030614050103122040c12c1050b406080b4185069041435c3022a3040c0143821b3040c1f41821ae041c0641032350a084b010517704140f018506e06084c4502028040c9d81050280a0c1041850c30a0837028301404140641030be061c16818207306082a81032e9040c2942820190a0c5a0182005061430c10301e1e08334282118041483410300f0608c80103389041412c282217040c11818201e0a081401820dc062c9241820d7040c46018618106085dc1030be14083701860eb06084c41030a006083982820c30608474103069060811810306904143482830af1e0826c1050410a08e9c103096060803c185451041467c182109040c08c185069040caa0782163060803c30319f0a0807810704604280501030c304144d81850be060cdfc5822ad041410418205f041465450223f040c0a01820e61a081181821c71408000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b163 : Block (10^30) 9535034 9602164 2795246516388074595 :=
  checkedBlock 128 9535034 0xd7040c2081821720a0817c18207d040c3841820c8040c3341070b9060843818a050042871c1031090a0817c3830aa06081e01821ae06081901820eb0a080a01050aa040c07810a00f041411818213106088c010511d040c2a8282014060816818209606081541850d2040c6e0103069041408c1821d6040c0c81031cc042c88410323006152ac28204104145c828203706086a410309606085dc1852030428a3c50321704147801831180a08014282082040c55010301406140c810314f040c1181820f506081541050eb060814028305a040c9241031720608f003821181a083ac185073040c384f021c2040c30c10305f0a083701030050c0c92418214f040ca14182028041480c10301e06182e418e0aa04149881030190a0c5001820190a089c41071c2060821c1821b3040c05018309606180141850e1040ca502820370a0802810a0b4040cb7c1031310a081401054010e0c4601820aa0a080281831680a083fc38201e040c4245831a406182301850190a0817c10502d1e080143032e406088701820640608e3818205a140826c282014040cc441050410a08000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b164 : Block (10^30) 9602164 9669114 2758105821449100159 :=
  checkedBlock 128 9602164 0x2f3040c49c182050040ca2810f0c80a0c44c10301e06080501850c314081f41051e0060cc9418213b040c1182820be060812c1820a0040c7a8103078041421c1070af060923410513b0a080f02831f40a0c10410301e061833418212c040c4d81050e1040d22038202d060c58c10301e0a0849c282005061c2082830b906147941032a306086e01030ff0428c8018200f140830c2830050a0805010309b041430c3821090a0c03c1820c804140641031680614514185055040c0788820c30a08244103096060858c182244040c014103023060858c1050230608294105064061476c1821ef040c37028234d0614334303037061c51410308c0a0c71c1830cd042899c18205f040c0781822df0c08258105136042c1b81030e604147081030c3040c67c2820cd04148c01821db0608618103230040c514105087060c050103276041c6b8105118040c15410300506082a8103140040c02810519f040c1e038202d0a0806428301e06084881850320e082e428212704140dc182032040c4ec103041060849c10a2ad06081b830310e041421c10304606080b4282325040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b165 : Block (10^30) 9669114 9732914 2721221031053416846 :=
  checkedBlock 128 9669114 0x244060830c28305a040c1901030ff04291941850af041c3fc28224e040c08c10515e1408168282217060807828310e040d2c028307d040c37018200f0a08014283262060880c282046040c06430301406141cc282078041426c10717c160829418203c040c1681030be04141681030c30e0d4f028218606085281820eb06083842830eb0a081541050500608b182820190a0812c10507d064446010300504144c42820ff040cc8018228a06086b828212706143341031041e081e01820a5060841010302d04140b4182113041c384382041040c03c1820dc040c03c1030aa0a082f818208c0e081e018205f0608118105159040c03c182064040c190283659044c07850200f0a0812c1030ff0a086b8103104041408c1030a506080a010300f0414730382064060826c18232a041c3c01051ae041c1e01030c3040c8e818206e06081a41821040414a1428503c0e080782822f80a0c0781823a706080dc583046061c4c418218104140a018205a0a0849c2820cd04140502820280608384182208040c6541030550a08118107154040c5dc2830730a080dc10a0190608000583 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b166 : Block (10^30) 9732914 9795784 2684146272200149500 :=
  checkedBlock 128 9732914 0xd2040c014103078060816818219f06080141030f006084ec182028040c6041031d60608104282032040c3ac10a16d06084b01050870414104185069040c26c282041040c55018214506082d010304b0a0c0c850204b06084241031770a082a8285023040cba428608c040c190105041040c6181852df0618dfc1070780608eb01820640e082301820eb0a084241051040608154182014041450010a18b040c3701820550a0825810504104141682820690a080f0283163040c2f81820b4060846018202328086b828300a040c050105023040c078182550060826c2820c8040c1a41871b3060841018506e040c2a810306904142bc182019040c8703820aa16083201823de060807818202306086e010319f040c28028208c060867c50200f041c2581850a00a084601823200a08a1428228a040c61810a208041421c1030aa0608168185055061c118103041040c2801822210a090a418518606085c818205a0e081a438205a0c0c2301031a4040c01410305006140c83820640608370282203061812c1050410e086b810309b1e0c1541822da04142e41051e51e08000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b167 : Block (10^30) 9795784 9868194 2649156125789569255 :=
  checkedBlock 128 9795784 0x640a0882018515906086681051860414514185091060c4d8b0514504149882823890a082bc1030820a084101820820a085781860690a080b42831860a089d82820280a0826c18201e0a0cf1438314f06088ac10a00f06141541050c806081f41820f00a0c10410321206085a018507d06080281031d604440a030502d041c6f4182078040c5c8103023040c9ec18215904141b81824100e08dfc182019040c7a818204106082a81051090a0c25818505f061420810301e04293d8105037040cb54282195040c910283055140821c1051e006181041850cd0c0c16818205a0608348185082061401418203c041450010a244340c33410a1b8060847418513b04158c428500a040c47430300f0a084c4103046060853c282037040c08c28206e040c34810a0f00414078105258043830c10f04b064c0a01050a5040c384182122040c7e410508c060851418504b060c488182055060849c10308214083c028202d060861810a2e404149c410310406081a428200a04141e010a0b404140dc10b22106082a81051e00a0cbf42830fa0a082d02870c80614708282082140c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b168 : Block (10^30) 9868194 9937334 2611492145804332544 :=
  checkedBlock 128 9868194 0x22106084b010500f04155181870640608410182041060851410307306085b4103028060835c18208c04143841030320a084d81822e90e085001050d2040c2d0283037040cadc1860c3040c17c282122040c898105055040c30c2820c30a0c154282005042849c5020e1042c8fc18701e040c3ac28301906082f810347e040cab4105087060830c1033660608924182046040c2581030ff040cadc50301e040c65410313606080142820b9040c80c187276040c67c10308c06082e4282028040c6a41030cd06080f01032e40a0c0f01030cd040d658782014060808c1820640a0c0781050dc042c1a410509b0608ac810a0a00414c3010308c040c6e01050b4040c1f410306906082e41030c80a185dc282091040c3e818202806080b428209b0a0c0501820c8061479450204b040c1e018201e060862c1820230434474282046040c690107087041406418208c040caf010a00a040c8ac1031090a08140105019040c2f818605f060849c10502d060865418322b0608b7c1031cc0a080dc502109041444c1821fe04282a8105064040c26c1051db0a081401050b40a0c000303 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b169 : Block (10^30) 9937334 10004304 2574582426651249521 :=
  checkedBlock 128 9937334 0x13606141541820820a0c23010b163040c118182064060826c282046040cc303031e5040c3701820af0a0811810500f040c67c1821d6040c0c81030f504149c4282320041421c1050960a0811850211306082a810318b0418e2418206e040c11810325d0a0cac81821db0608bf428313b0a0811828302804141b810300a041c3e8103032040c9741830a50c080c810d21c040c2f8103032062c3d41030fa06080282820be061432018201e061c08c18605f040d25c182087042849c1822df04280c81820550614014103113060815428300506081b83030280a0c37010306e042879428300506080141051590a080a010507d043408c28219a040c41010503c0a0c1401033b1040c4b018203c060815418204b040c0dc2820b4041c0a010519f040c0645020ff0414a8c182258041c0141052440a0847418209b041460428300a04145b410321c06088701820b406142e41820050a0c1b81821e006081e01851360608078182168060825828214506082bc28321c060803c18523f04143fc502041040c71c18205004151a8283118040c37010543d04285a02830231608000183 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b170 : Block (10^30) 10004304 10072074 2541560483659026170 :=
  checkedBlock 128 10004304 0x38e040c0f010f046041423010316304142e418204604145c81030190e0c1041850a5040caf02820cd0608168103087040c21c18217c040c16810a16d041412c3820be0a0cfb410520d060816810514f041c58c50210404295b82830e104141901821a9060849c1071a4060807818201e06086181822d0060829418216d040c3e818204b060897410310906081a4103078060807818306406081182830f50608cd0283028045c2f810500a0c0caa01050eb040c76c182069040c5141820780a0c75810502d040c0f018209b060815410a0140a0861818211d06080c810500f0e0c80c383172040c758303073040c2a8282370060844c2820c3040c5c818222b0a0c20810308704145641821f9061c578182069060875810519f0a145641820be0428014103140060808c502050040c7801050690414a781850c306080f0103069040c94c18209b040c51418207d040c2581820730608258103064040c1cc1051f40c0825818605006080b45021770c0c1545020780414028105055040c0146820a0040c60430313b060833410e04b06086cc1832df060876c10305a0a08000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b171 : Block (10^30) 10072074 10140104 2507337163439129841 :=
  checkedBlock 128 10072074 0x294040c7f810308c040c10410b1ea1408de818200f14080c8283131040c5a018230206081a42824560c0c34810309b040c2d018211306085b41050550e082d010510e041408c10509b0a0861810318b040c17c182028040c4d810531b04142bc1821ae0a0c06458d11d060c14018308704346681860dc0a080dc182073040c0143820c8040c44c1050780a08cf850202d060805010306904146b81850050608424187073060801428315e06088e818612c06082d018264f06145dc10302d0608424103069140808c68301e060846018225d0a081681031fe040c2a8103366042853c10a19a0a080282820370a0801410500a0a085dc1820460628e4c10304606082bc28219004140f0103055040c3fc2820870a0c2bc28203c041c4b010701904140b4182186040c08c103037061403c1030dc06099f028207d06182e4103186060841018201906083e810310e040c3d41030370608a5010307d0a1803c1820a0040c1f41030c80608460187005060828010a56e040c30c2830aa0a0830c18205a040c7442830aa06082f8186019060846010313104285a02820870a08000305 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b172 : Block (10^30) 10140104 10217864 2471295458618096104 :=
  checkedBlock 128 10140104 0x26c04142bc1071ae0608c9428200f041c7a81850a006081682822f80a080142851c2040c410103082040c17c2830e10608f2810324e040c6a410310406182a85020b9060817c1050641a0873018205506083841031400a08050182073060853c10318b060847410503c0a087805020410a0805010323a0414028105203040c5f01850f526087801030ff040c1a4182082040c05010310e040c2a8103037041420818220d0a080a010304604145781031db0414870182019060c0f01031310a0c1f418238904151bc28202d041420818515406082082821450608528183140040c0a0105078040c3201031e50414d985022940a0861878328f0e082d010502d04289b01821e50a08a3c1033200a0835c182118041d6f8103136040c44c1031db060821c2831041e082f818205a1e0867c3820910414bcc182023043c2582820500e0880c18210404143841030dc0a083201820c81408320182159060812c1050c3060817c10a08c0a08c8018207d06081901030c8041412c2831180a083c018202d06080141052c614080a018243d140841010313b06140141820050a0c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b173 : Block (10^30) 10217864 10279244 2438914184768670138 :=
  checkedBlock 128 10217864 0xdc060821c282037040c1041850d7040cc801820e1060889810500a040c0f01030410a0c99c182005040c28018737006081e05023d90a0830c1050e606086b8382177062c7081050a5041461888505f0614848103073060c64028205f06087bc1030be0a0821c282046041c17c10311d0614230105032040c6541031c20608fb4182028040c1f43831b806080501820e10e0858c103023061887010302d040c6542820191a0c5141820d7040c1a4182136042805010300f04142bc186087040c6cc1820be060c168103014040c1041034ba06081f418225304283701822260a081041861bd040c118186104060820818200f06088c0103046041443818301e040c88410305006140c828211806081a428202d0418a3c28201404154f010328a040c0141050d22608104502019040c2bc28208704140dc182208040c0a028302804281041030370608028103127040c96018200a06083ac18207d0a1425818204b06081f410308c061832028205a060817c1821d1042c078182113060885c10300506140dc10301e06084381860e106081e010a041041403c28207d040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b174 : Block (10^30) 10279244 10361534 2404223043751545184 :=
  checkedBlock 128 10279244 0x73040cac818207d06082e430304106086541051310a142a810319a040c4d81053b6040c16810523f042c8342821720a0c1b810a041040c9381820050a0808c10307806087bc182140040c38410508c0608ac85020550a0826c1140870a0821c1030230e0834810321c040d43c1030b4060852818f1cc060870818214006089d818e07d060817c10328506080a01030eb0c0c0dc182091040cde828209b060824410728f06083981031cc040c168103023040c334182041040cbf4182154040c75810306e040c2bc107118060848828207806087301820aa0a082f81820640a083ac182195060cf3c182186060c3ac1030230a082f8103159040c3d4382299040c37018238e06083482821770e1420810312c041c7bc10500a060899c282267041462c1824b0043c370105046040c5141031a906144243031f90608e3810321c040cd201031090c0c1e018207d06182e42830c806088201871b306081401030dc04140a0183271160c1a41852e90a286b81820d70a083c01030be040c2f81030cd041406418201e0a0c0f010306e040c35c1030410a182943031220a08000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b175 : Block (10^30) 10361534 10429644 2369500885015300041 :=
  checkedBlock 128 10361534 0x5f506082bc103230060842438216d04142a82821c2060c424182118040c4d8105032040c32010a0050e0c26c182005041435c282410040c85c10a0f50608190105069040c118182285140878058300a040c35c18548d0a082a81050af040c0f01820f5061446010309604140c810d12c040c35c10309b060821c1050d2060803c1850c806280641030c3060846010543d040c07818224e060817c382014060c30c10513106145a01030b4040c0a01030e104146681820410a082f8183073040c0f01821cc06180b4182064040c05010300a040c08c10307d06087081050cd04143841820be040c3c0103528040c4882830c8040c30c10503206146cc2820e6040c820103136040c14010520d040c8fc282186040c0781030b4040c0b410302d06083fc10309606080141821400414050103041040c3fc1820b9041449c28208c04280a03030d2041c0141070c30a08ed8103122040c87010b04604143fc103127060853c10305f06087081051fe041c0a0105041040c4241850e1040c1901822760a091942820a00a0c24410a078060848818224906082bc10502d0a08000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b176 : Block (10^30) 10429644 10496084 2339890198400852455 :=
  checkedBlock 128 10429644 0x3c0608154182177040cbf41820c3040c0dc182005040c30c1821a9040c0b41820ff0414410182393140837010327104281541820c80c180b410302d0a0c62c10341f06086683030f0040c0f0103037040c0dc8820d704284ec2821090c0c118182046060892488209b040c3e81820f50a0803c10325306082941030320a0885c18303c04140281032bc041401410311d061c3981050ff040cb7c282276040c6041030aa0614b405030dc140819018f172060873078219a060899c502140040c2f810300f040c0f0282005140c8481030eb042812c182082040c1181030c804144243050f506082a810305a040c7a81050230a0d2ac1821ef040cc1c28200a041c47410316d06081f410a07816081a428215e040c42410308c0a082801821d60a0826c182078041410410504b1608fa010503c041492410d01e061428028209b06081b8105433040c07818209b060830c10300a0a081683020e6060808c282019040c2a828208706085501030960c0c1cc283186061812c18207d04143ac28200f04442441820c8040c0dc105023060851410505a0608154182177040c000502 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b177 : Block (10^30) 10496084 10571314 2308576819925074818 :=
  checkedBlock 128 10496084 0x5a041c53c10701e0a0838428241a0a0c2f81031720414cd01030b4040c3d428312706080642831d10608d4810b0dc040c0b41030ff0a082582834f1040c2a818206906080dc10501e06087a81822121e0c67c1822b7040c3ac182195040c12c2821c2160c5dc10341f0e080141051c706185641030050a081f410340b06085c8105104040c70810519004292fc10306e060808c18219a040c0b410323506083d4103028060806450226c04282bc1030730618140103118041c41010306e04140a030326704282a81822350a0814010a46f040c0a0182041060867c10505506080b42832350a084881052080a0c08c1050820a0847418209104341b81820820a1c6541820e1040c03c1821b8040c78010a05004281a41030050a0841010305004143702831400414410103073040c1b828202d0608d98103069040c50018206e06085b4282005040c24418518b040c1cc182046040c320383500040c0b418a104060819050228506080141052fd140812c10305f22081a418300a0a08460282226060817c1820a0043c6cc10322606085f06820cd060817c30305a0608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b178 : Block (10^30) 10571314 10641224 2276406604630885188 :=
  checkedBlock 128 10571314 0x11806087081820410a085dc10503706082e410332f06143ac103005061876c8831040614d5c5020c3040c0f02820be0a0808c182190040c384105023060828010305504288d4185096040c83468316314081b81050b4040c3341031f90608154103078140841028204106080dc10739d060c12c1031f90a09e6410506e060808c18206e0a0c2441031e00a0830c28214f040c2081822df0a085c810306904281041850780414230103113060c21c18550004140f03030f50a0c5c81820e60a08a8c18226c040c0c8105195040c1cc50218b04145005020550608280283055041425818203206080a018201906080dc10321c061452818223f061806428323506147d01030b404144881850a00a0c37010514a040c2f810300a040c08c10a2210e0808c10306e06148fc28214a040c6cc10308706082bc1030281a0835c185019040c8c01930281408eec182109040c2945820c3040c32050201906080502832fd040c7f8182005060802810504b040d0a418216d040c1a4182195041417c1861220414230103172041411810300f040c17c50211304142bc18506e040c000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b179 : Block (10^30) 10641224 10702194 2247025769895232975 :=
  checkedBlock 128 10641224 0x136040c1b8103055040c21c282140040c168105177040c2a818207d0608064283258061425818204606081901820be0a08078182172061841018204606080c828200a06181cc18200a0c0c1681071b8041c2bc103082061423018205a06080781820a5060916c10507d0a08208103014040c11810304b040c0f028216d0a0865410304106081a410504606140141822cb04283fc1824b0040c08c10311d06140141071cc16086f41820c8040cba41051ea0608014502181040c2a8282019060803c10300f0e09a681030e604142f828300a0414384103046060837028201e06181b818d0870a0816810303c0a0c73010311d0414104182037040c42418206e040d29810a19a0c0c2e4103145060826c1030730608258103104040c2a810a0780a0c03c1030411408988103154040c9d810501404142bc28301e06141401820320a081e0182019060806428301e060812c18206904140c81820be0a08e3818505a06083c018236106081b81031a9040c0f018b09b0e0812c2835aa0a0812c182041041c4382821c70a0867c10319f0a083981071a4040c0781031c7040c000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b180 : Block (10^30) 10702194 10769784 2220628285829354636 :=
  checkedBlock 128 10702194 0xa06140c818229906140b410309b0a082e410313606085dc182014040c65410519a06080c8282069060815410303c0a087085020e10e081a428300a0a082e418503c040c1042830a50608104103087060885c105159061462c10307806080dc1823d4040c6541050280a0812c18200a040c26c28500506080641071ea06080b42821fe040c7802831f40e0cd3410309b060810410305a060852818218b0608398105041040c6a41820c8041403c10323a0a081b8282091060862c2830af06086a41030e6060821c18231604280dc1030230a08078103104040cd2010508c041430c3030b90a0812c1030e106085501031e0040c4ec2831ea0a082f81820a50608eb0105082160c1f41070e10a086b810303c04280a0105587040d0f418205f041407818214f060806410f1ae06081542820f004148ac1070fa06082e418211d0414348182082060802818205f0e0838410312c060856418210e040c50018327604142f81050c8040c8d4105104060855028505f060885c107104060803c18510904140dc1821e50a0c294182050040c3fc10a05506145781030aa0414000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b181 : Block (10^30) 10769784 10836744 2194729995333188345 :=
  checkedBlock 128 10769784 0x91063462c10301906140a01030dc040c23010528a040c5f0103195042832018200f0a085a0103168040c3ac10307d06087a828316804141541050dc060862c5821d6040cc441050f5140817c10308206082a81821a906081a41030690a084241030d706083e830358c041414010307804140281051cc040c26c10301e0608294182050040c62c10a0aa0a08de81822990608ce42833250e0825810509604147301050ff040c8e818224906080141030eb06145f0103172041421c1030dc060856428219a040c0b410302d060838410304b06087e41030460e08514182109040c05028200a06080782820730a0810418502d0a0807830318b1c0c2801821090a0880c10a0be0a083ac18634d040c08c18212c04146182830b41e0c1e01032a30a0c2585021720a0830c1974fb042c14018220d0a083d410306e060871c182091040c1cc18e096040c10410306906081f41050410e08780103032040c88411703c0a0844c582096040c3c0103014040c0a01050f5040c25818e11d06142bc1070aa060812c182028041c1a41030370608118103122041c1a41030962e08000382 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b182 : Block (10^30) 10836744 10906064 2165475288393377141 :=
  checkedBlock 128 10836744 0x41040c48828201e06084101820050a08b1810312c0428668105005040c1f418205004144c42831950608168103136040c41010303c040c2e41032b20614140286050140829418205f040c08c1820d7040c5501820320e0805018203c06083fc1871c204140f010d36104281a41820af040c0f02822d00a0846028204b062c24410503706082301030b9040c99c1820dc043483410302306081a41131310608ed8283122040c08c1071040a080c81820190614050103195041451418506e040c028105087040c6f4183055040c05018205f0a08fb410308206084c4282203042c12c18211d0414104182113040c34818549c0a083d428205f040d0681854f1061c21c28312214085a018209b060821c10a0a506142e410a0be0a087bc18206e04141041030dc060865428234d04141cc1821e50a0c08c1820230414cf82820c306085b41034ec060803c18205f0434794502064040c38410317c0e0824428219a040c6e010307304282e418323504142a8182136061408c18215e041c35c10503706082442830aa0a08104282131040c4c41820b4040c6a42830be0608000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b183 : Block (10^30) 10906064 10968694 2140171728167140315 :=
  checkedBlock 128 10906064 0xc3040c12c18219504141a41820be040c6a428302306081e010502d0414564185154043c17c103145060808c1030c806084d8282005061441010305a04143d4103136060832018226c06080dc28202304341042820b9040c014182195160c1e028204b0a080641030140608028282190060871c18202d042834818602306081e01050050c0ca141820af040c2d03822da0a0870818215e060848850200f060848810312206287f810330c0c144c41034ce06082941821b8040c0141050640a0843818230c0608dd418219f042c71c18209b0a141402820aa060c0c818202314080141030ff060810410a0730a0812c10723a0608334182087040c5141820dc040c5281050d704147bc282131040c0501820320614884383041040c6681820640e0808c182190040c25810528a042801410302d06080f0103041040c21c1820ff0414280185325060c0dc1030c80a082a82820aa06089ec1860aa0a0c1181031ef041410428207d040c0dc1851c2040c33410314514087a8105069040c1f41820be041412c1030280608744282104040c7bc10300f06083201030550414000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b184 : Block (10^30) 10968694 11039144 2113547293224940648 :=
  checkedBlock 128 10968694 0x370a085dc10708206142441821e50a0c2a818203706180a01031fe0c0c0b42830190a08e241051ae0a08a3c18602d040c2301821ea061437018208c16087301820af0a080a01050a0040c42410311306081cc10328a06081402820af06082a81030a0040c1f410305506085f0103064040c19010303c04143e810f055040c87050207d0e0853c10300f06080c8185028040c2bc10504b06081901030d2040c2583030ff0a0c16828216d220817c103208060857818202d06089741071270a08af01050ff040c9881820a00e08a14185041041423028203206089601820be06080dc1820500a0c01410313b06080dc10705a0a08258183140060861818220d06140141051ef0e081cc1033340608dc01820140a092fc1820fa040c5b41030e10608b2c1030410a0830c1031c206086a418200504142e42827b7040c4b03821720a0905418200f06140a01820641a086681850d70a08258105014040c12c105087061823012f06e040c08c10309b0608f50103023040c384182415041c6a41820c804141546830be061810418204104149ec502122040c0f010701e0414000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b185 : Block (10^30) 11039144 11101934 2088870407836454391 :=
  checkedBlock 128 11039144 0x41040c12c182163040c4b038209b0e083c0103091060c320502005060815410a0a50608190103212040c1cc1030c30e086b81030a0041455010328a160c30c1030aa060826c185320040c0a010302d0a1484828208c06086041820e6040c3481050dc04285b410300506080a010319a042820810309604144ec10f023061410468321c060802818204b1e089d83032990a0c0c818208706084381050fa04140b410318606085141821ae0c0c0a0105104040c2bc1050410a087a810b145040c39828207806086181821f406084c41822d504142442821fe040c0641050c306090f41050960a082a82822ad060819010313604340f010300f040c79418205a04140501050140c0cd481030370c0c6a41850780a0c75810504b040c24418211d040c1cc5820aa04146181031310a0c0141820aa04280a010305004144d82860690414014186055040c61818202806140a01830b40a085b470215e040c0501050af040c1a41821f9042820818201e0a082d038227b140807810310e040c2081030c30a0c8c0382208060821c6830c8040cc6c10306906081041031720608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b186 : Block (10^30) 11101934 11174084 2063699918349842477 :=
  checkedBlock 128 11101934 0x280414e4c10300f0608190103375040c910282069060848810501e0a0c4881030af040c71c282145040c9c428301404380c8103186040c9601030dc040c51410306e06141e05021220a084c41820fa04340281030b4040c5141031ae06082e41821b8043488410506906083e81033cf0a0c014282019040c1a4502082040c62c1052df0a080f03030190a0c064185069040c0501820e1060835c1050871408820283005042c47428215e0a0c03c10308c06080c82851630a0812c10b249061460410500506086a41050f016087bc2821f4040c10410303c0638f28182302060856418601e061429410507306080501032b2042820810b299040c19018214006081901820fa06089b0282073060805028303c040cbf41031770a09018103177040c3703821ea06081901820190a0867c105096060c3d418200a04140c8103005041421c282195040c56428259b040d8c4182122040c028185122040c01410505a1e080f028224e0a083c018212c061434818207806081901821f40a083fc18201e040c56410304b06081a4103014060803c182186041476c1050870608000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b187 : Block (10^30) 11174084 11243044 2037736331879094659 :=
  checkedBlock 128 11174084 0xff040c3341820b9040c2a818208706085a010500a04283e8103393040c6e0282028060852858207d0a0829410307d06087a810707d040c47418213604280f0103163040c1a42821e0040c348283019040c48818203c0e08cd0382055060832010323004342801030460628078105230040c550105109040c06438200504286185020050a080dc10314a0a0844c2820fa040c488283208040c1681030af040c5505820aa06083ac182307040c2305020780608014182082041406410312214089c4182276040c0c8103078040d25c105082061476c1820f5160c5001821db06081cc1030e60a080b41824ab040c17c683023040c8ac182159041c730182055060803c10505a160830c282109040c104182429040c12c28303c040c3ac3031d606080285021680a0815418204604140b41032a30a085501030aa0614258383014040d2ac1030820a08974187096040c62c103122060853c182055040c47418205504140b4182087040c08c182276041488410509b140866810306e04148c0103069040c3fc18305f040c424182168040c3701030f0040c03c1030c80a08000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b188 : Block (10^30) 11243044 11319734 2011658585626564034 :=
  checkedBlock 128 11243044 0x136060841028201e0a080781820af0608b18783131040c3d42850500a0c96010305a040c4c410315e06142806820820608e1028205506081cc103064060808c1822260414af0103069040c57868218106085142830ff060826c10515e0a086401820410a0882010301e0a0c01428302d0a08104106037060817c10307d06180281032260428bb8103019040c10458222b040c17c28208704142f818237506080dc1031a90a083ac10323f0a0841010302d041c4ec18510e04157ac10732a06084241822ad040ca2828222b0608ba410332a0e0c5f05822da060849c2820aa04151447830f0060862c18203c040c30c1030ff0a083701031fe041c938105055040c1901860eb06080dc10301906181cc10305a0a082f850206e060932428206e04285c828316d041449c28201e041416811d361041421c182028040c30c1030d214083d42820c3040c30c182136040c410103195040cb2c18229e0a0c0b410701406082f8282267061420810a055040c35c28203c040c47410504b060835c10302d060837010514a040c21c10320d060c2441030af0a0876c1050aa0608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b189 : Block (10^30) 11319734 11382654 1986568790225950937 :=
  checkedBlock 128 11319734 0x2e4040c01410322606084b018201406087a81821d606081cc182082040c03c1030321e0824418221c0a0c20810309604145c810514a040c0a01030550a0c6cc19107d06140c828205006082f828d02306083e81051b8040c9c4105073060808c1031860608064282014040c2a810309b04281a45021220a0d2fc1031c706085001050550a0c0b418525d041c2bc283127041421c182014040c42418504606085142820fa0414410103294042856410a1ea06143ac182087040c06428210904144b01820370a083841030c80e082a81821130614118303014041402810320d042808c185050040c3d418305f0608230283140060c2f81870cd040c1b89821a9060878010a05a04146f41050b4060802818200a0a085c81820af060852810301e0a1482028316804145141050690608168103019040c1a4282028040c60410709606082801821860a0849c282005043c62c38201e040c30c103262060849c2821ae04144101051e0042838410a38e061826c5022e404141cc28300a06146e01824a606082582820280a082f818223a0608014182046041408c1030eb0608000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b190 : Block (10^30) 11382654 11452064 1963237250564448189 :=
  checkedBlock 128 11382654 0x190a0c43818225d06141682830af0c0c38418200a042835c10305f061408c10305f060c0a010a046040c0dc10301e06085c818214006084601860aa06080281821040608078182064060829418205a040c26c1031ef060861810a1e50414604282208061414010302d0414884186177040c028282163061c6a410314a06080a01851540608230382140061435c1852ad040c4ec18516d042830c282041040c4c418201e04141f410718b0e0c08c10360906143ac10713106083d41051860a0812c3820ff040c17c282307040c30c2821a4040c7bc2832760a083e828239806080c82820e106090401032cb04147d018215e0608154282041041c334283082041403c10313b060843810507d060c1b818504614080501850d70a082581030d2041432010356904143d45820d2040c6e01030b90414230282073060812c1030b4140c12c5020b4040c0c8103028040c1f41055320608550282113062c7303830f004281a41050050608050103159040c50018230c060864018203c06087d018204606082a818202d06149ec1051860a0832098218b060817c10a0a50a08000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b191 : Block (10^30) 11452064 11518194 1940365650041063078 :=
  checkedBlock 128 11452064 0xbe040c29428301414085501820c8140866818201e06141a418506404147f81050ff040c5a0182041060830c10a00a06085a0182055060841010301e040c4b010311d040c1401820410608a8c3030550e0842410516806080281830eb0a0867c10a04106086f410a0dc060801428207d040c2bc182005040c9241821bd04143d418205004280c8983073040c5282821090a0860410503706083481031451e0c1cc182014040c34810a0dc041534c1030b4060878018624406081b81822df0608348107186042815410a0640608424282181041c07818205a060841018308206080c818204106080a01030f504145f028236606086b8182131140c2bc10323a16084ec28205a040c03c10301e0a0815478203c041cc3010517704145c8182019060889810301904145b418201e041474410722b060829410505a06141541821d1040c1f41821810414014183096045d29810506e0414d341030ff06081181051f9040c4102822a806083841820be041423010310404140dc1030730608cbc1030f006081b81820190a083981051ef040c49c282055041408c1830730414000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b192 : Block (10^30) 11518194 11593544 1916110906901341288 :=
  checkedBlock 128 11518194 0x1040a0c0c810348804144741030280a0c4d818210e06143fc18200a040ce241030230608154107375060817c1030d706083e82830dc04141b810505504281901820cd14084c410a0f00a0819028217c06080f05020500e080281820731e081a41850370608104103483060803c10504106183342830140608334502019041c23018207d060835c103014060826c1822080a0c38410501e06140b41820ff041449c185258040c03c1030cd0608258103087040c7bc2821db040c1041851ef0a0c0142821b3060c6cc18226c041801418a0320a0803c182465040c154182073040c6f4185221040c5c81820230608af0105073040c0a0282159060801410503c0a0867c28221204143842833ca0a0833418232f040c60418204b040c30c1823a7040d554182023042806450227104140f01820320608eec186069040c1e01823ac060807828226c0a0817c18232f04142a858201e0a0899c18241a040c98810305a0414140103118040c104103131060861810d09b041ca8c5020690a0cce45020c3040c3702820be0a081901823700a0846018200a06080c82820af0608000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b193 : Block (10^30) 11593544 11663994 1894185904662303308 :=
  checkedBlock 128 11593544 0x2d06085f010302804140281030eb040c4101860190a0830c10b2da0c08a8c18204b040c3341820fa040c384105190061434818211d06082d01033ca040c8702830b90a0c41018204b06082d018500504145dc2822da040c1cc1052f306086b810a1b8040c0281051fe040c0281030b90a0c654183316040c7082833250c0c7a818501e060808c182046041cdfc1030aa140897418201904146f4182104040c780103334040c5f0103014040c9741050d70a0857810333404141a41030050608f3c10d2a3060834810a145041c6cc1820b4040c2441031900a08078182069061412c10b0dc06145141821a9040c4881822170608028103087040c21c582159040c1cc28209104142a818204b06086541070a0060850018206e061817c282064040c1a428307d0a0849c1050a00e081041850c3040c014282005040ca7818502d06081681030e6040c47410505506083c010318b040c49c182041040c3201822760a0874428219f040c410182087140832028305f040c0142820780a0c8341030230e080a01030d70c0c168182069060807810301e040c5c810327b040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b194 : Block (10^30) 11663994 11730664 1870765234168274907 :=
  checkedBlock 128 11663994 0x7306080b4103023060806410506e060c0141820280e0c3fc1871fe06084b01820c3060841010725d1a0c0a018203c0e084d8282203061410410301906085c8283154041423010306904144ec2821a9042c3ac28505004141b828611d040cd34182046041476c1031a90e0888410301906081a410312c06082941820fa040c12c10505f0a081b810331104146b878202806080a018200a0a081b81823ca0a080501820051e08af01033980a0cbf410312c06089b018200a06084ec1820ff040c9c41820c30c0c1f4282028040c1cc283041060885c10318106143fc10300a060897450210e040c708103041040c1a418207d04142f828202306080501030cd040c62c2820dc040c92410309b0a0c32010332f041412c2823ed0c0c01428201e04142a810303704147f818206e0a0858c18214a040c2f8103073040c4b0185221061876c10302d060821c105023060862c2831c2060819018205f0a089c410300a1c083fc186145041417c1821e5041412c28207d040c20818213b0a083e8103159041437018203c06080141820c3041c71c1851090c0c26c18230c0418000283 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b195 : Block (10^30) 11730664 11804374 1849497513853895588 :=
  checkedBlock 128 11730664 0x406040c62c10314f06082941051ae06082a82820aa06144742822a3040c1a43821d11a0c38428204b0a0c050502014060888418260e0a0c49c1030460a089ec1860c8040c1a410301e06081901830a00a0871c19111304141681820fa060806428228f042808c18204b041467c18e0c8040c898105140040c83410f055060862c10300f06183fc1051b8060833468200504342943820c30c0c1e02820820e0858c1821db040c2451820a5041473018218b0c087e410502d06081a41032da0608c44382122040c140105154040cc4410532f16082081031040c0c4d81035c3040c26c182064041c4d8103195040d0545020c8041450010307d040c02818601906080141030fa060c21c502078040c9743030f0060835c1821450414384182104041414018505a040c2081031ef041412c18507d04141a438205a0a0c05010c05a040c03c10343d06089b0107023040c1401820550608618103082040c578103262040c43828305f040c01418303c041c320187082160c24410f131060850010516d040c1cc18200a0e0c12c1050b906085a010302d0a0c7bc282361040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b196 : Block (10^30) 11804374 11874594 1826307722039599226 :=
  checkedBlock 128 11804374 0x2ad0c0c5a01821220608ff050203c0a080dc382113041411850214506081e01031f9040c5b428202d040c91018201e0a0847438200a1a0c118107046040c1cc783122060858c3820c304140281821ea06083702821c206081b81850500a095b8182037140828010b0a0040c500283069040c28018204b0a080b41030910a082081053d9040c1042820f0040c230103023042c08c282005040c5001850820a0805018204614081041820a0040c3201113ac0a0ca1410a2d5060815428508206086681820370614c1c10325816082442820c304146901820cd06083d41032b7061835c10300a060823078207d06086e01070550a0c1f41820a5040c75828212c06081cc18253c0a0c2d01031c7040c3fc1820a0041c50010312c041c4241072a306080281033a70a0c05018221c0608528182177061441010516d040c1901823930a080f02830fa04140dc10705506080142850d206080b41820050a0c0dc28223f040c2f8182069060801410307d06083d458303c060826c18209b04147bc2822e90a0ca2818200f0a08140103168040c550103285040c2805020a50608000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b197 : Block (10^30) 11874594 11951564 1804862803402341256 :=
  checkedBlock 128 11874594 0x140040c4101031f9042cc6c18211d040cc301820aa06083e830700f06081541030690a0816830315e040c1f4103055060835c10304b060814010a2120a0c488103028041467c1830690a084d81031f9043c51418240b040c7086820a00a087bc186096041e3dc10700506093ec1032a30a0805010305a040c8701030be040c0b430303216081401821f406087a85020a50608b181852a3040c41028206406080a02820e60a084602820ff0614460105078040c4ec10302d06080a010302d0c0c71c2825a5040c1e018211806081401820050a08a28103055040c3c05020280a081cc18210e040c80c10314f06082e4b853ed060899c1051450608f641032e9060826c1030c30c0874410508c060885c78206904282f81851270a083842830910a08e381050be040c014283019060825830314a040c3201030e1040c73018201e14080c82820d70608208105159040c3701821310a080a0103037040c21c182203041c21c28218b040c0dc18203c040c33428309b0614190305168041c2581050af042ca281820a5061c88410508c0a081a4182028040c30c10504b0a08000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b198 : Block (10^30) 11951564 12025264 1781080858870917538 :=
  checkedBlock 128 11951564 0x2a30e08ab41030a5060843810a0d206143c010511d041425818200f06087941050ff0a0806410304b060853c1070460a080c81820ff0a0825810307d040c3d41822170428834182055040c37038205006083d4282145040c44c282019040c7bc282046040c8701070460434960103014040c62c1052fd0a0c28010317204285281033a70a0c294182078041461810517c04144c4103168060893818203206085a02822080a0828018202d060829410311d06081b81030f0042894c1050dc060806438215e04143e82830e1061cb1818518614080282820c3061446010b055040c6b82830870608230105177040c14068216306081181030aa0428168285082040c17c1055b90a0819010a1e0060c58c1031950a083d4283299060c1041051720a0812c18705f041c28050205006085002822a806081a41860be06280c810308204142a810305a041ccbc10b2b70e08c1c1031900e080501820230a080281030d7040cce41822c1040c2081820b414084243830d70414d702820c3060cab410310e0a0837028207d06088ac10300a0a082f81820460a0807878219a0a08000183 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b199 : Block (10^30) 12025264 12097554 1760181585920499521 :=
  checkedBlock 128 12025264 0x38906097e810501e041412c105203060810428306e06081681820be06082a818209b06084741030231e080a01030c30a0c37028204b06081e010511d0614424182203040c03c28207806280a0107262040c154283159061430c1050af06084b0103005040c9b018211d0a082d01030fa0a0c1a410714006087442821fe040c1f428300506082441850690608460103159040c58c98225d06145dc5020ff040c9242820cd040c5141860a5040c26c1822c60435400583037040c0c828233906086cc103334060814028329406084601832350a081e010512c041430c10a1ea06083fc182069040c0f01820b4060853c1820230414208282028061c4d81820aa0a08c441820780414320105172040c2e410500a0a082e41821770a0c9382821ea06088c0282023060c5a010a26204341541030050e0849c10301914081041050460a08ab418205f040cc802822440a082d018b04b061419010a082040cf78105019040c3ac187316060c0141030c306083fc10300a06087e4282113041c014282055040c6185020690a0837038301e04143e81050b4040c08c1030780608000185 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b200 : Block (10^30) 12097554 12176844 1737150581851524736 :=
  checkedBlock 128 12097554 0x2ad040c4d850204b06084102850820a0c0281050fa040cac810313b040c3d4282096040c0641050461608ba41820c8040c7d01051b8040c2441030c3140830c1030eb0a08640105050040c9741050410e084101032a3041408c1821770c0c2082820c306082e410a3110a080141032a3060815410500a06085a05021950a0844c10312206085281821a4060826c1822fd040c24428210e042805010f212040c58c10307d14084b01030e6040c078105087041c1f41820a51a1415450203c042c938105023040d7e818214f060807810501e041421c10509b060811810314006140a010325d04147d0382307060871c2830c30a0817c1030aa060842428200f061458c182096040c2f81030f0040c03c1030320a08eec1820690a0c410f020ff060830c10305a06086901821ae0608168282154160835c185186040c474b830050a080a0103226040c5a010701e04145a010726704283ac1851c7040c0501821ae0e084741820cd061522018201406086b87022a306095541051540608f3c182145040c07828243d0a081e010320d040c26c182046041ccbc10309b0618000303 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b201 : Block (10^30) 12176844 12246204 1716475071298460700 :=
  checkedBlock 128 12176844 0x1900c0c41010500f040c0a028202806146e018211d06140c810503c0414140103249040c2801850ff14088702830d7040c2581820050608dac10532f0a0c5c81030aa040c5641031a406085b418203c041c17c18516d0a083fc10302d06080141030aa0608064282118041514410311d160816810313b040c16850209b0a08b901030c304280f018605506144601031220a0c23010306e04140281031d104147d01823e80e0c05018220d140803c1031b80a0c80c182203042c17c38200a040c1f410305006081f4186041040c21c182096040c1f4103087060869010514a04142081050e6040c460105046040c58c303127062c1181030190a0c30c18502304147942820cd040c06450210e041c0c81050140a0d43c103159060829410504b0608118105078040c618103078040c7301030eb0a0c5781850be0e088482821bd0a08118185041040c1181820fa06083c03821041608f8c18262c04143d4103082060849c38209604141cc10b3ca06082802822d006083841820e60428708103046040c08c10a0780a14bf4382073040c384185073041437018205a0a08000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b202 : Block (10^30) 12246204 12310814 1698349847320922457 :=
  checkedBlock 128 12246204 0x26c06081042820e6040c2e410a07322083e81071c704143841822e9041424418202d0c0c4b02820050e0815410302d0a08050103159040c0641820230e0ca28182276060843818500f06142a8105005040c3fc182096040c66810302304281e028200a0e0808c18224e040c2441030550a087081051a904145f028214a060899c1820c8040c3fc10a28a06142a878215406094145020a0041c0281830140e0c2bc10312c0a0815468337f041401418232a043406410505a060806428200f160c4c4502311040c1541822c6040d1a81050780e0c21c1030730a0808c1050230e0803c1030b906087a810f159040c21c28200f040c1b818200a06383341820b90a0c2f81822121e084741820e6040c88410a08716087943030fa06088d42821720428a6410309b061821c1050550a08af0185037040c76c28205a0414c441050370a086e010500f0a0c014982046040c5a0103014160c2941831ea060c99c38201e040c1a41030ff0e08528303082040c0f010518b041c2d07820050a144c4103127060810410500506142581030460a0c2a810f082040c0641050fa0608000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b203 : Block (10^30) 12310814 12383284 1679807965167443949 :=
  checkedBlock 128 12310814 0x1220c0c780103087040c078182127060844c303037060c6e028315404143d410319006085a05021630a081041050cd140815410523006085f018202d1408b2c1031950614988105014040c6681050c8040c74410515e0608d4818201e060841018208c06084c4b82041040c11818502806080f02821ae14080781824b50608aa01030e6040c1681050a5041c41018217c0e0803c282023040c154185082040cac8103046040c1681053930414a5018511d06089741075000a0829418236b040c1901820f5060830c10f06e060810438209b040c43818207806086a4182014040c02810316d040c65418200a040c24410301906088201830e1040c06450207306148701820c3060826c10312706085dc10303706082801110dc0415608103217040c7d02820280608064282087041c67c182050040c7581050c30a0c0285020a006143981820eb063c370103091040c8c01853bb0a080501050870a0c2942820f5040c6cc1820c8040c16810a1c706144242820dc041c5141030820a085281820d7061437068300f042862c182055040c4101850eb0a0812c10a0370608000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b204 : Block (10^30) 12383284 12452754 1660611212384131910 :=
  checkedBlock 128 12383284 0x1404140c810314a040c6a41030c8062c5785021d606081f41820af040c3ac18b08c040c550105005040c014185078040cc941030c3060871c10d0500e0802818213b0a097c0103005040d18018238906082d010504b041494c182014040c43810500f041403c18200a0414d7010311d0428a50182104062cbb828201e140812c2820ff040c52828209b0a08280103181040c01418200a0a0c0c810d0c3040c03c2824150a0c70818523f060808c1031270608410103019040c064382104041471c30319f06082e41030e106081901031e5040c0781823ac060894c28201e041cb181070cd040c154182046040c078105078040c4741030aa16080c818222106084101030be040c75810305a040c078103154040c1e010309b0a0c6cc182005040c1a418518b041462c582357040c3c018219a0608064182168040c08c10303c06080641820aa040c25810d05004140f0103271040c4881860320a0823018216d0608348103159040c5dc282046040c21c10529406080501850550a0864010507d040c12c18220804145a0103050040cc3010e05504280c818214a0608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b205 : Block (10^30) 12452754 12517154 1642518682355197172 :=
  checkedBlock 128 12452754 0x5060820810500f040c1cc182069040c2442822a3041c24418215e040c53c10a0550a086a41050af14082081070c8040c3fc1050af061403c1033070608ba42831b306084241070fa060c2942820ff040c2bc282096041c10410701414083341821450c0c1901822cb06080a010305a061407810514f04341cc2820af041403c182046060c3fc10319f0e0834810b1720414adc10309606143701820a0060803c2821310a0c01418207804142301850aa040d2d418305f060899c1030b40a088c050223506080dc28304106180a010332a042c88410e08c0a081901820730a08550105104040c91010a032160d89c105023060824410306e060826c282311040c58c1820e6040c10410501e0a082a8582280060805028209b0608aa010a122040c08c10305f06083ac10313b060830c1070be060812c18204b040c7f818204b06080a01031950a14d486820dc060826c18200f04142801820d71408208105055040c34850202d0a084742830aa0a082d018201406088e81820370614b2c10300f1a08d0c10300f060816810501e041c10410a0780a0837050209b061c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b206 : Block (10^30) 12517154 12593814 1624319074233058694 :=
  checkedBlock 128 12517154 0x1040a08b6818201906082443030eb06180781032b7040c3e8185226060862c3820fa040c49c1030aa060806428223004140501031f4040c3fc10a28a06180a02820c80a080a03820b4061c38418251e041414010304b040cc8018213106082941030ff160847410300a0e081401821040a080281851220a080141820a50414e381820b40a084741820fa040d20c1030c31408e6010300f040c5f018223f06081041031860608744182078040c03c1030af06082a8103235040c8fc28210904141e06823200e081b818203c061803c182186041461810513b042812c1853e80414ff018319a040c26c1050460a080b4185384041489818514f040cd2018514506084381030ff040c7301820370e0817c1850a03a083981850c316081cc2831fe060819018600f06081cc1030e60a087e4182046040c21c1052670608e2410501e0a081b8502023060815410d190060c4743821ef040c03c28316d0a142bc182046040c26c10502314080c810352804140f01051db0614d481820230a0c104103019060816810312c040c1681030c3040cbe01820230a080641030f50a08000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b207 : Block (10^30) 12593814 12668304 1603427763656246706 :=
  checkedBlock 128 12593814 0x9106080781030af040c1b81820910a086e0105172040c78010b07d041471c28204b040c384182127040c62c2821e5060c49c185131040c83418704604143341031040a086041821bd040c1b81822211a0823010302d042c974182131040c4b028200506082a810a11d0c0c3ac2820c3043c0b418208704280a018201e06080a018205f1408e4c10307306082941030af0e084ec1050fa06141041820910428334182032160c62c10304b0608668287127040c08c185019040c17c18505f040c08c1821a9042819028212206086542820aa0e1433410532f0a0838410302806081905021810608230103037041c064182069040c190382037060821c10323006080f01822cb06149b010306404143d410308706143fc10a0230a18078283145040d89c1824ab041451418228a0a0ce4c103082060857850201e0a0807818204606088ac28219a040c0501051f904140501820b906088341030f50e0874410313b0608c301031a9040c62c1820aa040c58c1032710a0932418532a060870818210e06083841820be040c6041030d206082081861360608dc028218b0614000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b208 : Block (10^30) 12668304 12742364 1584443716374693005 :=
  checkedBlock 128 12668304 0xbe0a0c62c1071720a0c1f41822530a0c0dc18200a040c23010502d040c1b818213106083ac10310e06140a018b0aa06087e41820e6040c0b4105041060856428320d0a0807810304b0a0c5782821ef060841018308204140501032a804281a47030b90a085c81030b40c0c0a030304604141e01830f5040c0a028508206081cc38216304287a81820140a083c01820c306085641032580608154182168040c10410320d06092481030c3040c12c182096040c3fc10309b060812c10b14f06082bc28302d0a08118105050040c8841070910a081a410703c06082e42820461a0c08c1050870a0839810304b040c26c18223f041c08c2821ef040c0dc1820aa040c3e8103091040c2801852e906086f430619006080641822bc040c0b41050a506081b810d0dc0e0c500105500040c21c1051b806081e01820b406081f418e262040c1041051f40a080a01823340a08af018e16d06081401053cf040c4885023610a087f81030730a0c2a81820dc0e08e4c18243d04144602823de060830c1822a8042830c28313b0a08a502830d20a0c4101031f90a0ca642820af0414000502 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b209 : Block (10^30) 12742364 12817074 1567269817885249732 :=
  checkedBlock 128 12742364 0xd7040c6b81820a506080dc1031860e081185021db0a085001030c80428f001032a80a0c2301030fa041453c10308206181f41820410414eec2820be04280781030c3040c30c1820a5040cf001820050c08a501050e104284741820fa04141cc1032171a081b810b27604149607830c3040c19028222606080281830280a081401820230a08410103091041c46018211d14088c0103064040c5dc5830f00a0815428204b04148981820cd0a08104103037060851410304b061407810507804285a010504104280782821180a083fc18605a0414ff010b1950e144101821e50a0834810301e040c26c10307d060850010314a040c61810304b040c12c18200f040c17c18228a042833410334806583841850f00414118105177040c1401820af06082581032fd04147bc182375040c26c28206904142f8182177060893810619504141b818204b0a082e42832f306083fc10501e06085a018600a06081e01820050608208105005040c3841821c7042c1cc28209b04147802827710a091d0103230040c3e810300f0c0c7e4282087043c28018604b0608b181030550414000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b210 : Block (10^30) 12817074 12891214 1548720137651331336 :=
  checkedBlock 128 12817074 0xbe04142d0103014040c21c10517706080a0105041040c1041850dc040c80c10b1b30a0826c28303706081a428306e16085f018200f06087bc1050aa06080c85021c206080b4182050040ceb010a0eb040ca142821e0040c8ac1030870e081681030c80a0c01410329906088201030f5041415450203c042834810b09b042c0782822ad0a089b01070c8040c2d01030c8040c12c10528a060812c2820280418244105104060c11818214506081b8383014040c47410a09b060829410305a0a081685020410a080f010502d040c974185019042826c18231b041406418605504181cc28335c04144d81032a304280a01822a306087bc10301406082bc18203c040c15410332014083d41824f6041494c1030961408bb83822e90e088c01050460e0c47410b15406080f018217206084602825f006086182821220a087301821360a084d819305a06084101820e10608b541051220a085001830690608370105046040cdac30313106085dc1071bd060846018346f040c19018209b060826c1050f00a083482820b41a082e4382019041415428205504146cc1820820414000283 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b211 : Block (10^30) 12891214 12961784 1531544231145878687 :=
  checkedBlock 128 12891214 0x24e040c2a81073200a0c12c103104060821c185122041424410310406181542820b9041407850205f0e0803c1030c806088e818d050061426c2821630414e3828213b06080501051540e0c16810514f041411898214a061416818b06406084d81820690a0c67c1030690614334105078060c4d828216d0a080641030dc14085a018205f0634488283212040c0a0105118040c258103253040c30c18205a0414cd010501e040c0f0103267040c01418222b04141cc182046040c1b82830d7040d02c18208c043c02810319f042805018215906087e410b109060833428307306342081031040a0c3c0103258040c0281050d20a0c0c8303050040cc3010501404343841030870a080c8283271040c8d43820b90414230282122060820818203706082942852670a08028303014042808c1030a50a08a2810303704280a018228f0a083c0105028041551810301e040cdac10317206080dc18215e040c41010305a041437010a037040c2d02821590e08b401030aa040c2d0103122060c01410554b0e083981031a9042894c28223504140282820e60a08a781821810a08000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b212 : Block (10^30) 12961784 13045234 1513326148974452651 :=
  checkedBlock 128 12961784 0x7d040c9c41820b9040c64018508206084242821c704142587020ff0e081cc10306906084d8105208040c37010326c042820810342904143fc2850dc04140641031590a0855068303c0a1426c10a2bc0e08b181860140a086a4182064041c1541030960a083fc2820b4040c5641030c30a083842831131a081a410508c06088fc182005040c690182005060808c10516d0a081cc10300a0a082801820aa06080b41821d104140781860eb060810410338e06080781821c7060846010a04b040c1f418221704140502824ab06080b4103203060820810505a040c6181031a9040ceb018205006084c4185032040c17c10337006085b418207304280dc1821e01a0c1543030870614bcc1050371e0878010554104144d81820be0a08adc1874f604141e0105109041432018201e062d0b81850fa0a08a3c1821b3040c15418212c040c15410315e0608bf428200f040c44c2823bb040c2f828214a06080c818200f0e08b7c103041140867c1033390a08424103014060893858305f060823018f0be0a0c08c10a3160a088d4182159040c7582831b80634b182821fe0608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b213 : Block (10^30) 13045234 13112984 1496757169014323060 :=
  checkedBlock 128 13045234 0x1e0e085a06820c80a081b818211d06081401052530a0c3ac1822da040c3341030e60a085282820f526087581032b20614348105005041430c9820d7040c1181820141a0810418200f0414fa018206906080dc10319a0a082442821220a0c7d010320804141a410306e06086b81822a30a0812c1031cc06081e028210e14083c028209b0a0876c1030691408104103122060817c185122040c1f410302d060871c10a0e10a084601053ca0428c30105073040c76c2820460414cd010316d040c0dc182145040c94c182032060c1041050cd0a0816810a172041c9881030fa0c0c1a410a14a061887018203206081a428223a040c1681052850c0c12c282073040c71c185014040c17c103023060835c103109060811810300f0414334182046040c62c1030af0608c5828301e04283d41050140a08fc818205a061453c18e01e0a0c028103177041402818227606080c81820c306083e8107104160c39810528f040c0c818b0910e081181050f0040c1cc1030c30a08488283140040c08c10d0870a086a4283014060801418538e040c5a010523f042820828204b0608000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b214 : Block (10^30) 13112984 13177904 1481329140796507661 :=
  checkedBlock 128 13112984 0x9b0608d2010a02304140642822ad04281a41820e6040c38410728a0a082a838207d06082e410505f260842410302d0a083d42830b9060c21c1050c30608708285159041438418611804141a410308706085b4103019060810410319f06142a81031a404141e01050be04141cc1031680a0c32028200f060828010520d040c12c2821590c0c21c282005040c0f01820dc06085642823841c0c12c58314514081cc10a091060814058301e040c564103041060810410513b140806410337a061417c28200f040c56418221c040c2bc1030460e080dc1820a5040c6a418213b04140dc1823a7040c9ec1820eb1c0c1e018204106083201030a0040c03c10300f0a0899c2830960a081a42820731614618185055060902c10328a060d144282073040c3fc58207d040c4b018212206081a4182177043414018217c0a0803c1820aa040c0c810509b040c50018208706181f41050870a08a6410317c060c61818522606087081822f806083202820f50608190105019040c6a450206e040c0f010523a041405010a06e040c640103041040c3201820370614460103131040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b215 : Block (10^30) 13177904 13250844 1466349614846544058 :=
  checkedBlock 128 13177904 0x28060835c38200a040c06410310906080781030dc040c2a83031c2040caa010311304283fc28205f0a0c08c1820a5041cc081820690a0812c28305a0e0887050231b0e0835c10306406082942821590a0c4c45021c7040c2a818217c0a086f41820870a0c5002820500608d341820c3040c4ec28207d040c1a4182041040c28018623506083843031040a0894c1820dc040c2e410e1ef4a087f8103055040c0f01821c2061c8fc1850af040c20818209106080641030be0a0821c1820aa040d1f8185122040c5a0105221041432050225306088701034380a0c5f0103721040c2442820b9041449c68201e0414190105307040c67c28206404287301030dc0a0c1b81050eb0a0c604182078040c6b8103069040c4ec283037040c3fc1850d704140dc70207d0414e24502073040c3ac2830730434104182005042801428202d040c780182140060811818205006084381821ae06088841820aa04140c8103069040c97418214f041408c2820c3040c1541821130a0c514182014040c1cc1030b40a08ed838201406081181820aa06082e41820f5040c5501820c80a08000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b216 : Block (10^30) 13250844 13317534 1450951747184694882 :=
  checkedBlock 128 13250844 0xcd040c10418b1360a0c4c41050140e080b4182140060c9c410503706080f01030320a0c7081031f4040c8fc1050320a0c12c1820b9040c35c182005040c7bc1820c3040c3c018224906081b81032f3041c1a42820c3040c07828202d0a08668103172040c66810303c040c9ec10322b060889810516d040c0b41860640614adc1030870608208185230040c24410503706094642830500a08244182073040c24418649c040c1541030d2060828018605506085b410305a060c0a02822030a08be0103078040c2a8103041040c1e018516d06083e8303064041c1a4103203060802810519f040c9c42820b904141042821e5040c0b418504604146181030af040c1a42820c3040c26c282230040c7941051a40e080282821040614d982820a50a088c0103005040c56418518b04141e02820690a087f82830eb0e0c1681820d706081a41031040a08154182096040c0782831ef0a0c0a028219f061817c103064060835c18215904149ec182091040c154182212040c25810502304143705020910a084101030870428b901850e60a0806418202d160c21c38200f040c000382 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b217 : Block (10^30) 13317534 13373474 1437673155944668452 :=
  checkedBlock 128 13317534 0xb90608154105154060823028206406080f02820320a0841018205006089ec9820f0040c398103532041c05010308c04143fc2830c80a0883418207304149742820dc040c08c10310e06083c018207d060816810503704141e01820f0060837018205f0e08028103069040c3fc5020e10a0c104282091040c0502820fa06086b850201e06140f01851c206080f018500a0608334182339040c41078200f06080dc1030960e08154502041041c5b478205f040c2e4182415040cbb81820a006142f81820280e08028182069060864010307d0c0c05018209b062c50010303c040c528103069040c1041823bb041421c182041040c3ac1853f2040c5dc10721c06145141850e1040c2081820410a0829410301e060c76c182091040c78018207d06084d81030b404143201050dc0a0c38410a0a50a080a011104b0414140182163061c3201032e9041412c182023040c35c182019040c0281820be060823028205f060808c10509b0a081a4103041060826c1050320a0c2d018203706085141030eb060874410b02306080f010512204140b41032172208370105028040c000303 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b218 : Block (10^30) 13373474 13439394 1424866113294001816 :=
  checkedBlock 128 13373474 0x9b0608474105014060860428207d04142a838501406083fc182055041502c1820dc040c62c2831090608c1c1030a506081e010a3340414258103109040c11828208c06082082821bd0608078103410040c21c10505f060828028323504144c4182014042c79438302306083d41073f70a080141050910e08370105019040c30c2820e1040c71c5820e1040c154282014040c6f410303716089c410713606082082821f9060808c103087064cb681851f4040c9d810a0b4041444c1050550e081041052490e086901030cd040c1541820c3040c7441820ff040c61818234d06082f8105136040c2581030190a0c4601820f5060803c10a0dc06083fc1830f0040ca0028305f040c4241820550a0c6541820af041c014182091042c91018223f0a087441030f5060820811609b040c1a41851e0041c550107005040c104185104040c1041030690a1452810720804141e0103073040c0a028312c06082301821770a0858c1032300a1419038201e060812c1850b40628118105032060ca7818505a040c3ac105096140c33428200f0428208185014060835c18506e0a0c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b219 : Block (10^30) 13439394 13528724 1408717651480266267 :=
  checkedBlock 128 13439394 0x14a06086e018200f0a08c941032c106081cc10568606082441861e0040c7801030d2040c0141030d706085b42831630608d8410313106083842831770a08bf41030be14080f01850f006144c41821db040d00418202d0a0cb185021f4060805028515e140802818215e0a08a2818200a061876c282023040ca5018239d0a08c8010315e040c7bc10a014061408c282087040c2081820e10a084742830050a080781031c7040c5781822b20e08c44282320040c94c10a38e0608208502168060819018504606082e428213b040ca3c18208c040c2801032620a0cf3c19106406083341821e0040c3e8283069042847418518b041c29428208c0a0c8ac10305a0a080641821680c0c12c10350a0a0806428208c061564410316d0a0c16810302d040c9101830190a0821c10516d0614a6410308c06082f818249c0609dec382055041457818209b06180f0103028040c2081050320414348105136041c0501030ff042c15418504b040c25818204606081902820c3061417c1050280a0871c18715e0c0cb40103005040c2581820eb06089381031a406341401052580a0c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b220 : Block (10^30) 13528724 13600704 1391405214668187957 :=
  checkedBlock 128 13528724 0xf0060814018201e0a08564f82019040cc1c1820ff040c2f81820cd0e087e41070e60608aa018714f0a0826c1030b406142f81860f50608938105140040c0501030b9041c1903821130618b2c10311806142081820f50a08028103244041408c10a0d70a08a50103122040c1a410a07806381a4186019041c2bc1822df1a0c02828201906180c810317206146181053e3040c2bc18204b040c41018214006140785021cc0a084c428509b040c3fc1820af040c7e428206404284741030230608d5c10a299060957c10313b063802810504b0418064182109040c1f41850410a0c48818210406086a42820eb04142d028204b140871c103285060803c10305a06086a41820af04142d018205f06087801050f50414514282262041c9741030af06082a810300f062843818210406142a868202d06081541031ef14085b428303206086e01821680a088c0382262060828028203706085dc10309b06081041050051408dac10306e061426c502195040cb681821360a083d41861130a0c33418214f04144882820be06080a01821220a082f81821180a081a41821630414000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b221 : Block (10^30) 13600704 13665884 1377302724274065467 :=
  checkedBlock 128 13600704 0x230a0c92410301e0a0835c18205a04288c0105037040c2081851810608ac828309b040c7301820730a0805010a032040c14010308704140f018204106082e41031ef0608208103186040c10410301e06082e418200f041405018206e0a087d0182032060808c58215e040c5a010700a04281b810307d04286182820870a08ce4103019140801410a28a0a085a0182037060812c2830370a0848810a181040c47418525d0414aa038217c06082a81820af160816810a02804143fc1032e9060873010353c04142e430318b060807810531b04143341823d9040c4d82821180608168182195060812c10314006083fc182087042860418212c040c37010305a040c98828339d0414e881820f006080281820a014080b4182104041421c2830910e0823010501e040c5a0283127040c0b41860b404287f81050eb04141e01820a506081901030cd0c0c21c18b0f504143482820500a081901820b914082a8103163041403c1820be04140f010316d040c58c1821a4040ccbc1031770a080141050c306180f010a069041c07818529e06080a01820b422082f828206e0618000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b222 : Block (10^30) 13665884 13737414 1363452077991824590 :=
  checkedBlock 128 13665884 0xaa06081a4185005043c2bc28201e041432010f1b8040c23010315e04288982830ff042811818224e060c2081930870608fc81030550428b541820c80414a143832800a089d8182267061426c10506e0a080dc28301e040c5a0103046040c06410a0aa060812c1821d604341cc10300f06081681071180414118103032040c9381832fd04141cc182050060d46410507d060821c2830500a08424182118040c5641050eb0608294103023060801410a01e140821c282181040c2941850c3042c244185109060c08c28200a040c3e810305a042810410a10e0e088fc3820c8040c244105280060864028206e060826c502140040c0c810514f040c12c18220304142d018624e061434828227b0a0c4881031e50414b6828307d060833438311d061805010572604146f43031950618b2c1050c30608280103258040c1681030370a0c53c1821180a0c10410d28a140c5b418200504144103820280608208502032060808c282145040c079b821130a081041050410608ff01031e504141a4182041040c8ac18205f04140f05020820a082a81865870a081541030aa0a08000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b223 : Block (10^30) 13737414 13815744 1348426645574180670 :=
  checkedBlock 128 13737414 0x12204140781030aa040c6a41030b9060802810303c04348481050d20c0c47410300f0a082e428304106081a418501406142582820a00a087941820c80a0c0641831400a0807818205506080dc1030730a147d010306404144741032b706080c810514a0414dd41030b90a0829410303706089601031900c0ccd010b1cc040c0a01030a506280c81850320a087bc182172040c03c1030f50a08e4c10346006081f45023c5040c91018214006086541820b90414a7828253c06085142820c8042cc5810308c04142082831400414488103217040c0b438209b040c4241820370c0c3ac182064040c91030300f041406418505f040c17c1850cd0c0cac81821db060811810309b0a0c7f81822fd060c078103041040d2201850460e0803c18218604141541050a506080141031bd061410410304b06080b410a046061516c18208704287301852da06081682820730a080641050a0060817c282285040cc301820d70608320105307040c91018513b060874410300a06081a42820050e0c39818219f06148c01033bb04140642820a0040cb6810506e040ca781050dc040c000303 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b224 : Block (10^30) 13815744 13880384 1335052631367714315 :=
  checkedBlock 128 13815744 0xf06142e41050be0a081a418203c04143981070e104145a05020c80a0862c1820f004144101050960a0c6b81030500a280dc103082061557c18201e040c0646831860638a781821540608294282258040c0f0103037040c03c18d10404143ac5830d7060838410303c8608884385127040c02828205f061447410514f14083fc10302d060c1681030c3040c17c182249042c79418263b040c1cc18208c040c4241030320a080142820be0414adc1051310614adc10314506083c02830370a0c16828209b061426c10301e06084ec18214f040c9381820960a08424b820c8043810428307d060866810a23a16142f830319a04140641030b40a088fc182136040c3e810508c040c7801050c8041447410306414081a418225d041c0a038202d06141b81070af0a0ca281850fa140808c1821950a0c0502820190a0811830314504340a01820140a084241821810c0c12c185023041426c3830fa040c53c28303706080a010314a041449c1050820608b1850207d06091e41850820a080b418205a04283e8187073040c1e02822850a0833410305506088e8103037040c000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b225 : Block (10^30) 13880384 13943514 1322316940095938470 :=
  checkedBlock 128 13880384 0x7d041c4882821810608a28103041040c35c18538e040c8701050be04146a4103050060815468306e0414140103037040c08c282145040c39850205006080c818503c0e08154682154041416810500a060c52828301e040c06428302806080a01820870a082a810302d040c0501821180608564182019040c0645020c304141e03051fe060829418200a04142a81031180414190103032040c30c10300a06084385021590a080b41031090e0885c1050c8060821c18b09104148c018317706080f010d136041449c1031220a08f64182122040c2bc1033390e0861810300a040c8481051770a0c6182820780e082442820820428c1c1031860a08280282168060812c1822fd0414a281850d20e084602820af06081541030190a08424105168060832018208706080a0105041060c0a0186217060821c1030a00a081a418216d041cd5c28201e040c2801032030414460582019061839810301e04147081050a50428a3c182005040c1cc186118040c30c38303c140801428215e040c19010521c040c9c41031c20a0808c282276040c4c410316d060830c10319a1a08000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b226 : Block (10^30) 13943514 14020894 1309584768612091574 :=
  checkedBlock 128 13943514 0xc306081041830c30a1439810529e2c142301051220a0c3fc103023060808c1052440a081042850eb0c0c5641820d7043c0c8e8206906083701030050a0c4881823200608eec58218b041c0a028221706141cc18300f0a0808c1031c206085281820280608154282578041426c1030aa06084d81821ae060812c58204b040cbf45820be040c06410548d0a0825810306e0a0c32010305004140643032e406147085026950a0841010311d041c16818502d06148d410a0f006080281820190a08578107276040c9101032620414258103055040c5b4502073040c2bc683181041433418201e0a0c3d410301406081b82820730a0857810a22b040ca28282069060871c10316306088ac103136060808c2822fd040c76c182019040c6681860ff0e08a141030b90a081f410315e061435c282046040c85c30333406081cc18200f040c2bc7820a0041435c10302d060816810515404341cc10342e0a092ac1821b3040c98828200f061401410539d0a081b81050870c0c57828203c060825818200a061c24428211d041439818214a1e080dc2821cc04140dc10300f1408000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b227 : Block (10^30) 14020894 14089284 1296595682925680217 :=
  checkedBlock 128 14020894 0xdc0a1c0502821d606080782820230a082bc1030140a0817c18207804149241050a506143e8105041040ce74186087040c168182055060920c3030dc0a0853c182019040c06428503c040c258106366040c83410307d060808c10a14a0e0900438232f040c33418200f040c3ac182352040c6181172300614ca81032e4040c43810320d040c41018214006142582820190e0820810a087040c64018210e1408474382096040c2bc10301e06084d818531606085a02832b20a0810428209b041456418610404141a410310e0a0817c38208c040c0a010518b040c0b4282145041c4b018204106085781050a5040c1b85820eb060826c30313106083c01050d704157ac28204b040c85c2820d204281cc10a078060858c1820050a0c10418307d0414064282023041d5b8283073060815410308c0a089101821220a0817c1820910414320182028060801418223504146541822bc040c0a010309b04341e05021b30e0c11838302804140c818305004144243030aa06080f078204b0e084ec1030690a080f028301e040c2bc2830dc06081541820280c0c58c10a0050608000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b228 : Block (10^30) 14089284 14160194 1283014858087446633 :=
  checkedBlock 128 14089284 0x23140853c1030c3060803c10502306147441030190e08320105082040c0a010706904142d018330c06083ac1820370a0c57818226714083fc7031590a08078303014040c03c1031cc0608208282014061c014282217040c53c2830c30a0c8981825140a085dc18202804147bc10555f060849c38306e0614780383091140847410500a060808c18202d0414d3418b032040c528103140040c7f810a14a04280501050730a0c50018504b1e082e410310406082082820be06085782820f0060853c1821cc04142bc103050140848828202d062c2a81051360a14910105104040c08c1052ad28083981050320e0c4c41030d2060843818206406186681820b406144741851900414078103019040c1907820f00608c081861a40a08014282285060c8201822490a081689831c70c0c0a01820a0140803c18519a04143fc3031b822082bc1822170a0c2e41853d9040c0501820280e081cc182046040c3ac5830af060870810314a040c2e410318606143201823110e080a018300f04140f02821040a0832018202306184b068533e040c438103280060c3341031b80614000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b229 : Block (10^30) 14160194 14240994 1269457450814556163 :=
  checkedBlock 128 14160194 0x334040c3fc103073140806410503c06081e0182050060815418236b040c34818228a060885c382131041450028304606081e028230c14082f87820e6060842450220d04147f81850aa060900458200a040c4b010307d040c16818220d06080dc1031f90a0866810704b0a0c12c28217c040c38410305a0608bb818218606080c82820dc060885c18251e0a0c07810a14f040c87018200506145b4103140060811818605006096bc18215e0414078103023040cf3c18201e040c12c1051b30a0832010304b04147801860c806146a4282032040c0141071a90a0815410314f0a083fc10303c06087bc183069040c30c18214f040ca6418e01e0c0c2f810305a042c35c1050820e08708182073060844c18308206081901821450a0828010528a040c62c1051c20a08be05021360a080a01821720a08618185019060847410334d060821c10519f06084d8103019040c03c1820d2041462c10a4420a081b818228a0a082f818201e14084242820be0414320103041042e1702822ad061826c10308706142f810a03c040c76c1032490e0825810300a040c80c10a07d1408000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b230 : Block (10^30) 14240994 14311434 1256125021288013706 :=
  checkedBlock 128 14240994 0x5140608b1838301e06082bc18212c0a0c7e428303706084381030e1040c0dc1820d20a0c2e438311306080b418507d0a5c05010306e04141401050ff040c2a82821fe0a087801821c706084381072940414a141051bd061803c10307d06080f0185046041421c1030d70608e9c10a0190e083c010a2c6061444c10301e060830c282096040c1a41031310608adc10502d0e0c514283145060851410302814082bc182087040c154182104040c2bc1030e60a082bc182546040c1a41030230a081e010308c040c488105082040c15418510406084601820f50a0821c10502806090e018203c06083e81820cd0e0815410a26c060812c185014041420810338e041412c103226060820828203c06083981820190a0987410504b0a081cc1030ff06080b41854510608370103046040c93810a145040c4881851180e080a018222606082a828205506080b42830d71a080641050730a0807810502d0a1c01418227b040c2801820a50a0810410314506082f81032d504287a828205006142082850aa060811850210406150f4383028040c3481030ff0a0c5b438229e040c000283 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b231 : Block (10^30) 14311434 14386904 1243537014976030698 :=
  checkedBlock 128 14311434 0x2030c0d07c1820dc041c1f41031a4060808c18e014040c05018328a04141541030e6060855050200f06080a01050a5040c08c28219a04142a81030b9040c3202820370a0c65410707d06081401031f4040c154105069060835c18328506142301072490c0c1e05021680a08d0c2820e1041444c1850190c0ccbc182122040c8d41030730a0861810548804144b02830cd0a0c03c18204b04502a82822850a0c28010301e04340c810735c040c2a8103078041475810a1b3040c66850223a0608154183136040c01410501e0e085142820aa041c4741030050a085001032c60414320103014040ce38105091040c5f028200a06083fc5020ff040c3348821cc041421c10317206081402821180609a682820c8060835c502118040c1681030d7040c1cc282127040c3201821180a083701820050a0821c1050e6060861828227114081b81050d20a0c578703168040c1cc1030f00a08c302821220a0871c18208704147f818214f06144741030b416083fc50214a040c1b830329e040c15410308706085001050ff040c26c502262040c0a01030550414474182064040c000283 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b232 : Block (10^30) 14386904 14461484 1230733772083716418 :=
  checkedBlock 128 14386904 0x5a04143e8105082040c2d02831f4040c08c1030e6060885c58215904747e4182316041406410308206083c018235206082bc282190041d10810310e0418e60103096040c23010303c04143fc10b1e506181a430312c14087802820140a08064182208040c35c1050870e0808c2832d00608ac8282028060848838211806080502831a9060858c1050be06080c828211d060848810328504141a4182122041411810302d0414b7c1863e8061c528103096040cc6c10309b060808c1050e10a080781030cd04148701820050608460103073042885c18219a0c0c26c1030eb06081f41031770608550105064040c03c1031450a0c3d410f0e60a085c81822f30a084d81061b3040c03c28209b0c0c0b41823e8040c0f0283168040c0282850820414a8c10505f06080f010a0eb0414654182087040cd8418203c040c3fc1031e514081541030aa16080141820dc04151d01030f5040c3d4182226040c28010707d040c52818506e06080dc2822ad04143fc18206e04140dc1052ee060807818214f0a08410105082040c3fc10a1b306080dc10b0c30608370103005040c000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b233 : Block (10^30) 14461484 14540234 1217480380557784627 :=
  checkedBlock 128 14461484 0x3c040c0641030a51608aa01030dc040c5c810316d04147e42821a9041461828220d1a080dc2831ea0618e101820c3060865410309b060819010a069040c0f01820af06081b8283050040c26c1070eb140815410b0b406081cc182037040c014182069040c190282145060993c1031270a080141052350a080dc18520d060817c1036f90a1c8e8105014041460430301e0608884185145040c1541861720a0cadc28338e06080643820c80414320103122040ca001050b4040c578103028041435c1030be06084c41820af04144c4182159043412c182005041442428201e041405010a1ae040c6041073980608104185028040c0b418a0cd060891010300f040c15428205f041417c28220d040c2f81833b60a0820818205a0a085c82820f506086b828301e041c3fc10a08c06080145021f4040c15410f1720608a6428209b040c4241851ef040c9101820460a08104182037040c53c1821e0040c4741030230a083201830a004148201030a0040c12c10511806148481821e50a0806428300506089241030b90a140a010311d040c6546820370415a901824c40a08000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b234 : Block (10^30) 14540234 14612724 1204791531114652125 :=
  checkedBlock 128 14540234 0x2d0e085001030e1040c21c1822ee040c140103005041c30c2821ea040c6a428505f0e08370103154040c70810a0e604145281031c20c0c4741030050a0838410504606085a028211d0a086903031c71c0c41018202d0608168105028041c2e4103087063426c10f1450a08140107262040c1a4185096061407818202d060990010a0d7040c19018607806082bc28209b0a0c4241821d1040c2e43820b9040cc8018e1fe0a082083821c7060978428309606085641822a3040ca2828206e060839828204b06082801031360c0cbcc1071310a082081030320a0c19010501e040c12c1030ff0e0848830345b040c38418503c043c3fc105172060876c1820cd040c3841821f404282d010318b040c23018205a06185a018e1a40608078182208060817c1820aa041421c7032df0a088701030550a0c2f818206406080a0682037060842410306e0a0806418200f0e0c1cc28207d041c2083820f00608244182104040c38410502d0a082f81050d7040c1b81860ff0a0873010314504145f01820c8061523428214a041c58c1050c80608d701821c716081cc1031e51408000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b235 : Block (10^30) 14612724 14683864 1192433405018530603 :=
  checkedBlock 128 14612724 0x8c041444c1030c30608a001031680a0c2943031040a081b81821090a1429410316d060801410a2671408460103023043c0c82830d206082301820370618730103023040c1e0182145060876c1030fa061426c1820cd041426c1820cd04142081820050a08adc103028060825818200a06083fc282069040c19118226706385281051e004281e0105046041466810317204343c01030eb040c9ec382023040c0a018206e062c46018205a0608078182091060c26c10301e060847418201e040c460103032040c6041032300a08564182311040c1901820f5060816810732a041c10410f2bc0a0826c18500f040c190285217060880c1030460608af01820411408410103140042c4b01030f0040c050103019040c6cc68300f220c6182820af0a080b410a09b061465438304b0a0808c103122060814018531b0e0ca2810314f040ce9c1820aa1e0c258103028040c6b83030fa0414898103131040c4881820910608af01031db0a0c2bc182023040c0dc18222b040c1f418215e0414af010332f041480c382082040c93828302d060ccf82820d706392e810307d0414000502 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b236 : Block (10^30) 14683864 14747864 1181974691716314545 :=
  checkedBlock 128 14683864 0xf0608028103050040c30c1031d10608280103037040ca3c182203040c49c1820cd040c58c282041041c17c282055040c0b42821720c0c37018519a040c80c10500f0a0821c1030190e088d4105032060802818530706080283830aa0414028103037041c050282159060808c1050cd140810410528a16080dc18217c040cd481030821e0c10410506e0a081041820370414528182262060808c68200a040c06410330c06181401854ce0a080dc50202304142a850209b06080f01050f50428dd4582096040c10428301e060805018204106087bc10318b0e083ac1030140a0858c18205f0a0c2bc18205a0c0c29410308c0a08c801823f206083fc382028040c578105005040c014182177041435c1820910a0ccf818211d0a0892410315e140875818217c06082e4282168040cde8103014041412c2831fe0e086a428200a040c1f41031a4060817c18249204146181050820414280103005040c1901820230a083e81030410c0c5dc1820af040c15428216d041405028217706080a0103069040c3702821ea0614294182014040c190105325040c34828300a0e08000185 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b237 : Block (10^30) 14747864 14811434 1172203258747755417 :=
  checkedBlock 128 14747864 0x2710608320103320040c0b410507d06080dc103046061408c18205f06142942820c3040c03c2821b8040c08c10318b0608eec285276060850018e1220e08c1c1820460c0c0dc107055060817c10319a0608550186122060803c1820870428d5c1850c8044c1e01030a00a0c48810516d040c5b418205a04145b41051401608c3018223a060820818210422082442820be040c0dc1050d706081541050af06080783030aa040c3e8103208040c3d41050b40a088982821220608410282014060815418e2a3040c08c18309b04285785820550608064283208060860418209b0a0c67c1820f0040c01410314f060820810a03c040c7a81030be0a0c21c10721c06140f018705a06086cc1821ea041419010300504140281820d20a0830c282028040c014105041260876c10305a16082a82820dc060803c68226c04143fc10301e06082e41820c804282441032e406083fc2820a5040c11850303706141541031130a088e81032bc040c0a0103037043cdc01821d60a0803c182023040ca641850ff040c2f8382005061407828311d040c5b4282096040c12c1030780608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b238 : Block (10^30) 14811434 14870934 1162204543065043635 :=
  checkedBlock 128 14811434 0x410a0c1e0182069060829410305f060808c10505f140c2941030870608870103069040c0641821630a0c05018202d14080b41030d70a084b01032a3040c1b81822a806181e05820d70e081cc1030410e0814010323f042820828207d061475810306e040c08c1050eb0a0869010a014042c06428315906092ac1050cd060853c10320806086185020aa0a0c0501820dc06082a818208206182f818205a1408690502203460803c1030230608cd0105082040c7d010300a040c33410309106181cc10317c0a084381820370a081181030d7041c6b828238906083ac2830190a080a01030dc0a0c2f81051ae060c58c1030050a084102830a5040c4b018202806081045022f8040c320103217040c24478218b0414a282820c806081cc18201e040c07810305504140f02820320a0821c182127040caa02820c306082441030d714081681030a5060c78018205506081042833ac06081a428206e040c9b0103109043c2a8182014060817c38203c040c23010319004142801030a50e0c48838209b0608488107145040c1b81820af0a08118105140040c4741050af0608000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b239 : Block (10^30) 14870934 14934994 1152865893298787279 :=
  checkedBlock 128 14870934 0x13b041c30c1821a4041437010a1a9040c640182055060833430338406148d4182091040c0145020c804142a81051c7040c38418208c040ccd010505a040c03c1032cb060955410304b140807810300a0a0c1041110730a080141051cc0a082d01820460a0855018203c0e0856428214a040c32010305a060c03c1030b9060806410528f0a08488303064040c3ac10307806082081820eb0a0855010313604280f0185131040c66818502316084241031720a083481820b9060830c10300f0e0826c10326c06083342820f0040c19010308c040c6f410324e260841018205a06088d41821ea040c9241050140a08078182023060833410527106081541031ae0618154182145040c514182230040c370107028040c0142832440608028282136060844c18214004140781030190a0c03c1850be04141cc1030551e081b8105014040c4d8103005040c71c18201e06140f01050aa041451438307806088ac1860af041c57818205506087801030f0040c03c1830730608528283028040c06410f10406082f81821a9060812c1054240618424182037040c1b81853390a08000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b240 : Block (10^30) 14934994 15012604 1142202303330708584 :=
  checkedBlock 128 14934994 0x2850428a3c182037040c67c2833020414f6438305a0a080781821b8060855028201e0a1888418221c040c1a49032300a088c018207d06080281031e50414104282113040ccf81852c60a0c0141821400428668383096040c2f8183064040c17c1050870e0c15438504b0608050107230040c08c10308c060815428234d061416838206e16080a018211d0a08154103591061406410500f06081b81030a004150e01030f5060c11818212206081b81860280a0c97418702d040c820382253060811810307d160c58c18204b040cdc028208706082d01050e6041ced8103109040c1e02820230a085f01031e5041c1183820e1060857810705a0a0c25830306e040c5c810344c040c4101052da041c32010303704143201831fe060871c1820a5040c0782820640a0838418212704141b828205a0608104186087040c1a428205a040c460283104041408c103073060803c7030af0a0880c1055460a0823038207d06080b410507806082d018206e06349742821e0060c0a01830c3040c6b82822e40a0867c28201e0414514105023060834810a0410414104a0253c040c000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b241 : Block (10^30) 15012604 15084084 1130834383561245405 :=
  checkedBlock 128 15012604 0xaa040c8ac1830aa06085781820370a0849c10a04b0609540103190040c460105041040cc9418235c040c708105190041c4741030aa0608654182262041466818313104146e068215406085dc282163040c08c187096040c74410304b0e081042831b3060812c10300a06081688820820a0803c18219f04141a4182082040c4241030c3060811810501e040c1181030be040d16c1050140a085141821810c0c2581820dc06141041820e604141681033b6040c48810323004287801030190a1456418206904140a01822bc0608f282820050608b7c1030640a080f01821d106080641050e106082f81030aa040c370286104040c438103023040c03c182104042821c2832f80a081681861220608028502285060861810508704140781850730608320103005041419028202806084101820d7061416810305a040c1cc1030a0060821c18205a040cdd410526c06087e41850af040c1b8282249060815410305a0a0871c282096040c30c10303206081e018210406148205032530614820103023040c0a01822490a085641030f50a0830c10321c060838428205f040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b242 : Block (10^30) 15084084 15151514 1119915488510185680 :=
  checkedBlock 128 15084084 0x36606080501820fa0a081181820be0a0808c2860690c0c3e850207306086cc10303c060853c18205a0428c5810f019040c26c78200f04140641820960a0c76c10336b06087f81030b40c0c0501032a8040c0f010a050041c1e0103145040c104182145040c19018202806085dca02028040c3841050c8060871c58203c040c3201031fe042860410531b0608168103064040c08c3030c80608104182037040c62c18203c0a0c1181030be04283ac10319f0a381041072530a0844c10a20d0a0811810310904141f418208c043c014103325060848828303c040c1041030820614294182064040c06410341a06080641820aa040c06410a10e0608d3418207304141a4282122040c2f8105244040c03c1032ad0a08050105087040c49c58200504146a46821bd060dce85021cc0a087802821cc0a0858c1820c3040c49c182005040c2f81820ff0a082f82830f504148202821c206080f018200506141181030be041432010306404141cc1031950e0871c103122060c37018208706088e8103055040c35c28200a040cfb410300a0a081f41821f40e0c0141031f40a3c000502 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b243 : Block (10^30) 15151514 15228904 1109710012297622496 :=
  checkedBlock 128 15151514 0x3c14080b42821590c0cac82822670a086901031ea0a0c17c1053c50a0803c10318b06083fc10d05a060832018200f0a08050103087040c2f81820410a080b4103104060821c1821ae041534c1032ee06087801820820634744182140040c10410509b0a0830c10303c060833418214f040c0641821e5040c7bc1821ef040c26c18200f04150e018515e06143342820500434af05830fa04141401030f504140c828209b06083ac10513b0608b541031ea06080c818204606082f81821a90a08a28103316041406410314f0a082e410331b060844c1050190a0857810a014040c05010319a0414488283154040c0c810311d040d3601820dc0e0858c1820c3040c8c018311d06088c010529e040c03c18503c060885c18513b040cfa018215e0a0812c18207d040c1a418502d04142d018514a06088981850140608168182032060802828236106083ac1030731a0841011309b040c15418225d0c0c02818217c0a0852818323006082a81820be0a081cc18204b040c41018212c0a0847418210904141cc1821d604147f8103082040c2f81031ef041421c1820dc0414000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b244 : Block (10^30) 15228904 15298664 1098797904633553084 :=
  checkedBlock 128 15228904 0x1f4040cc0810a0410a0c58c1820aa0a0c11810303c0a0c528b03023041876c1820af0c0c6cc1820d7041448838202806082e4502064040c1a43030280a088201871130608a8c10700a0618294182159040c1cc182235040c35c182055040c76c185046040c1b8103122040c4d810a041040c334186064040c01428303706084c428323a06082301820460618258182064060803c28207d040c91030303c0a082802820a506142301071a4040ce9c10324406084242820d20414b041050ff0608f64105073060c1b858308204141a41033c50a0829410311306092e810524e040c9881050d2040c0c8103104041412c3030c80e0825818205f06085141870aa060830c1820d70414eec28205f041412c50203c040c4382831f4040c52810305f041419028238406084c41830960434a5010501e041467c10a352060830c28203c040c7bc1030321608154183325040c0b418203c041458c10500f06080641030280a08410182050140808c1822ee04143c0105073041c1a4182096040c33410307314086b810504b040c2441851860a0c26c1030be060850058226c0608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b245 : Block (10^30) 15298664 15367174 1088970666610263067 :=
  checkedBlock 128 15298664 0x40b040c474502091040c30c1820be04142f81030c8040c03c1030960a080f018306e06081e018608c06083c02820d7140835c10304b0608258107235041cd8418216d040c0b4182073040c12c282366040c30c2830190a0833410a082060808c50209b040c21c1860e104149241850e6042898828302d04284ec18232f041430c28206e040c20818300f0c141a438204b0a0c76c28201906140a018226c0a083fc1821c20414730103280040c84810a140040c0a0583186040c51410322b06081181050e1040c3e81820640a0882018510e060821c183041040c3701860be060862c282140040c8201051ae040d2201035f5040c11828204106094f03030c8040c1401050230a0c08c18203c041c1a41050cd0614104103041061410428303706081cc2830dc061c0641820780a140c8103096040c1a41031bd060c08c10300506083841050190608a3c1050280a08208185014060883418205a04282301050b4040c7bc2833b60a08a501821720608294582127040c17c19632f040c08c18214004140282852490414aa01820cd0a080f0105019041c05028200a0608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b246 : Block (10^30) 15367174 15441764 1078892014974461339 :=
  checkedBlock 128 15367174 0xa5060828010a104040c4b0105163041430c18205a04143fc103159060826c1830550614a1410500a06083982821680608d5c1820f0040c0a010305f0a0c2301821e006081a41820c304280142820aa0a0c0281030690a0c85c282041041430c282005040c03c182073040c8206821130615b8010534d040c2bc18500f040c2f818201e0a091d02822bc140884818216d14081a41030af060829428308c0a089881820e114089b0283343040c118282087061408c1051860e08280282109060826c1031ea060801418219f04140a01870dc0a081b818b05f0a0a3dc10301406081b81824ba0a0808c1822ee040c6543031541c0807818b24906184101051270a0c0781821a906080641030c8061437028506e060808c383118040c1cc103208061478018212206085001822940a0899c282014040c49c1031ea0e080dc182005040c2bc1821ef040c8203020af14080b410501e06080781850410608988103050042817c103014060830c1860140414d0c1033c00608104285028040c6b811f041041408c18216d040c7081820c306084d81030eb040c30c18201e041c00010a (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b247 : Block (10^30) 15441764 15516094 1068321720985116340 :=
  checkedBlock 128 15441764 0x910a082bc1051bd060861828300f040c1682820c316088981030a50414a7818200506082301050ff040c1187822210614aa0103037040cb6838200a06081681821ae06081047020dc040c0dc7830640608294182014040c25810a500041426c1030b40a086041820a50e0c2a828228f0608064303055060830c1030f006140a01820320e088c0182393061891010a06e040c5c810502d060c0a01820910a08280105041040c1181820b9060837010500f040ceec1820af040c0c818211d0a0839830305a040c0b418331b060835c10302d0614d7010a078040c97428345106081f410309b0608154107005060824410507306084101031b3040c9c418239d0a0c89818200506084b01050ff041456418208204140501030a0041cba41030320a08564182172040c4b02830870a0c884282596040c03c10505a060841018f07d1a099141831a4060c758182069060838410526c06083d478211d040c794182073041c3341830b9040c0a018205a0a081543821c2041c2f810514a040c2081030190a1408c1820820a0c33410519a06087d01822670a0835c2830960608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b248 : Block (10^30) 15516094 15594984 1057880155992203357 :=
  checkedBlock 128 15516094 0xaf060817c1030c3060848810300504144748820be0a0c4b01050780414028105005040c3fc18613604140641030be0a0c3201850f00a081f438210e040c21c10307306081683031f90a0d0b81854510a083ac10500a0608154282163041542818228a06089d818f01e06081041851e50c144741820d7040c3fc1851900414f8c10324906080b410505a060869018207d061808c283122060871c18214a040c5dc1030190a0c7081052e904145a0182393060814010313604149d810303c040c4b010314f040c08c18225d0c0d9281823340608230182005060817c1030690a082801030a0040c5a010719504140b41820e6043447410310e0a0857828201e0608064182055040c3201820550a0821c10505f060860438304b06183fc105005060801410323a06082e418208c045c5281030be0a0cc081053981a1408c1834fb06081cc10a0e606081041852b2040c1e01030910c0c30c18205a042c58c10515406081cc28204b04280c818217214081a41820d2043cbcc1051680a081e028232f0e08320103046043c38410316d060805010d0eb040caf01824b50608000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b249 : Block (10^30) 15594984 15662864 1048084488385627919 :=
  checkedBlock 128 15594984 0x11d040c4c418217c04146041032f806080a01822fd0a087a830301e04342301050c804142441030320a081541820dc0a0c208105190040c1902830960414050105140040c7e41034e20a0832018206906182bc10703c0608aa01820aa06080785020281e081a418227604341a41050870608244105028060849c28212204140c8103037040c8fc28200a040c4881030ff040c0b4182046040cb90103037040cc585020b906085c810301904146181823700608168382032140803c18200a040c10428311306080501051b3040c1682820dc0a0897418200f040c6902820e10a0842410305f06140641031e50a181a42831ea160830c1820c3041416818200506185f01030050414014185087040d9145024920a0c21c30304b0a0860428301e061452818606406183701820af0a0862c10a1041e081cc1820690a0c3842820cd260c0f02820c806083fc28218b0a0c6cc182023040c7e41822b2060c32010303c04140641050550608190103145061c02818209b0a082441030410a0806410317c0a08d341820a004294001030c3041c0c81820ff0a0866810319f040c000682 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b250 : Block (10^30) 15662864 15729334 1039118523044716676 :=
  checkedBlock 128 15662864 0x13104289243820730a0ced81822210e09590103019040c7802821180a081b81821720a0865418205004143841030410a08500103082041c8c010304b04143d42820500c0c26c1030640a145c81821770a085a01030550a0c780182050060808c3821ae040c1b81031a9040c5b428214f04141042820fa041412c1830be06080783821040a083fc182055040c12c28201e0a0c5a02830eb040c974182046040c0141070e10a0805028318b040c154182032040c17c10d0c80a0820818209b0a081a41030d706080c81070dc040c08c1051450a083c0105041042c4103820dc060830c502249040c654282118040c5dc1050140608a8c5020231c0c064182172040c4106050dc040c2f810a159040c20818206e14083ac1820a00a0c0a0105181040c0b42821d6040c7f8103069040c58c182041040c5f018204b06080781050aa041437010313104143e85821ef06080a0105050040c58c10f1d106083201831bd06141f4182208045c14010301404141cc10328a06184d8282438061439818503c0a0830c282073040cbe01822ee06086041820c80a0c7941030be0608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b251 : Block (10^30) 15729334 15792644 1030639429717638009 :=
  checkedBlock 128 15729334 0x69040c26c182087042817c1820af0a0c2e41820a5040c0502820eb060a31410302306343841032da140825818218b060828028303704140281821090a081e010530204140641030be0e141f41820fa06143c01030aa040c3c010705504140f0182078060852818201e06083ac1820fa0a0c30c10500f060826c10501e0a081f428226c040c46010a055040c0c8282028060c5c82821c7060805028303c040c21c10309606081541820190c0c30c18205f041d554282050040c7f8103005040cb401860d706140a010304104280785030a50e08a8c1030c30a083702831540414370103055040c03c18f0370414564182091040c2bc5830b9043c3fc502271040c4241851c2040c8d41031770a0823028320d040c5f018219f061437010314a040d4dc1030a5140875810300f040c3d428209604143fc1070a006347441820fa040c2a8283028040c2e410314506081a41030820a082e4182032040c0a01030dc0c0c8c01050af0a0c5781860141a081541821220c0c07810308c040c0781130cd0414500182118060806418209b040c0b41820cd040c49c2822ee041c00010a (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b252 : Block (10^30) 15792644 15857514 1022083451473408322 :=
  checkedBlock 128 15792644 0xa04282f8103046040c2a810504b040c294502082040c064107087060832010305a04147a810a0a5040c69018208206148c028201e060833418219a0a0c06410308c0a08690182172060810428200f040c08c1820be04141401030b4041450010704b041462c282023040c0dc18218b040c6a418611d0a0ceb02820be06081cc1820fa0a0c94c10d08206087bc38209b0a0c0dc18215e040c0501030f504149b03820730608050283262040c49c2830aa06083fc5021a9040c35c182271044c0a018220314080281030460a0c3ac10500a060d0402820e10608fa01030c3040c0502821860608a141820ff040c6181820640608ab4285032041cac830504b040c2e45020a5040c41018229406140501820eb0a0812c10703c06140c818d08c0a0884818211306080641030af0608fdc1030dc0a08118182069060803c1031ae060842428206e0428258106073040c5501820e1060891010309b040c15418202d040cac828202816080b418502d04142a818205f0a08f1410314a06143981820cd0e080a010504b040c70818218b06083fc10706906140f010a2350414000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b253 : Block (10^30) 15857514 15927264 1013626207092683087 :=
  checkedBlock 128 15857514 0x17c0a0c08c1030aa06088ac283019040d68018213106085c8103145041405018206e06142582820f50a0838410316806081a418202d040c2f818214a14084c42820fa040c3341030a50608f8c10500a14081541821f4040c0641051fe06083201821a906082801031db04143fc1823d4040c2d010524904144ec182019042830c18202d040c21c182023040c6a41820320a0c168103037040c4742821450a0c0b4302005041c5dc583005040c604282023040c91018212c2208794382127040c4386820190e08078105037041442418204b040c0c850211306086041051b806083c0182172060805018204606146a418234d04141683820050a086f418308c0a081e01823980608a001850aa06083701820cd0608154103028061808c18321204140502830c8040c76c1070a5060839810300f04284c4182113040c3201822c1061407810501e04142f8105253040cd5c50225d1e0c0501820050a089c410319f060801410345606146f41850c30a0c2f86821540a08924182073041c5c818219f0a082081050c8040c014105104140853c1820dc0414140103014048c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b254 : Block (10^30) 15927264 16001884 1004664643433587259 :=
  checkedBlock 128 15927264 0x3571a0c3fc2832f8040c17c1052080a088981850a0060811828214506082d01052df040c79418201e0414168107073041c3e81820be0a08c6c1850b4042889810a041040c2301820690e080501031c7040c93818509b0a085f01031900414384103122060821c1850b9061d48c282019047462c1820af041414018209b06141541034100608078382145140835c1051450a0862c1051bd0a0843810a00a04143201030ff042c014182366040c8701031590a0c1b828200a060832028203706082f82830be0414168103028040c4c4103064060861828214a0e0c60438203704141901822bc0a080b428202d0414794185122040c4241031220a080dc182145040c3ac182014040c12c1070aa061817c2820fa040c19010314a06152981051cc040c0f010523a04143701050cd040c25828209b14080a01032b2040c67c103019060810410519f0608b9010302804141541031270a080281051f9040c7f850205a1a08064282181041429418215e040c3ac10a0a50a0c4741031a40608dfc18221c040c35c103028060821c282028040c98810a122040c6f41051360608000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b255 : Block (10^30) 16001884 16073454 995233761249947336 :=
  checkedBlock 128 16001884 0x28a041c1683030aa040c71c1031cc06083c0182032060855018207d06081b810530c0a0c8c0283145040c4102820280608028502181060805010303204146b838514f041489850200506084101030a00a0c07810326c040c3481032da040c5b4103163060808c103032060847418601404282f810310e041428010f07d040c7581820820a086cc182091041430c182078040c3481030280a0c2082830eb041c0c81824240608384182104040c1e010513104141f42820e6040c0f01050cd0414398182186060829418205504444d82821773e080781061e0040c01410302d06082a810301404142bc1030d70a080a02830b4041464010714a040c26c1830280a0913018226206082941821c7060c4ec1827710438d3418218604145dc1032d50a083201030c804140a010301404144d810315904142f8182014060826c1821590a0c050502028060823028213606080dc282087041408c1820050e0c154182136040c39810518b0a0c0b418206e040c03c1051db0614a14105221060833410516306089102830c3041429418524e0428b2c2830370608820103253040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b256 : Block (10^30) 16073454 16148934 986342273431206531 :=
  checkedBlock 128 16073454 0x4ec04157c0105005040c2bc182050040c16810319f040c15428200a041c2f8103091040c5002820460a082e418519f0a0c0c818209614084746820f0040c58c28332506080c818307304341f418210e041429410f05506085a0103064040c0dc10310e06081a418207d041450050201906084741030be0e08bf4185028041426c1030cd0608370103023040c1041822850414f64182136040d1e41050b4060888418204104143fc282122040c6181030c804147f810a230041416810303c040c1a410308c0a082e4182131041c8d428227104283c018204606081cc28217c042871c2831770a0817c10310906081181031860a0c1e01033d90a0c7581825410e0882010505f040c2a81821720a085641821770414424182177040c03c182087040c50018211d061829410548d0608d481030910a0c2e42854ce040c5b4283118060823028212206084101851271a0848810501e040c14010305a040c3ac1030370a0847410510e061817c1820b4040c11838314f041407868301e0a0880c2820c3041403c1820d7040c41018210414082081820e10a086681030fa040c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b257 : Block (10^30) 16148934 16220854 977332778267407473 :=
  checkedBlock 128 16148934 0x41040c9c41824a6040c168105203040c42418e00f040c3701820280a08d2018d05f06082f828305f04288345021a9040c5b41820b904146f428203204142581030aa0a0c7a81030820a0c2d010714f06142f83821450a081a410305f0608550105131040c08c1821680a0c03c1031b30e085281030870a0c49c2820d7041c6682821c70a082a810519f040c2a81820aa0a0858c182023040c4b01820b406080b41834b5040c06418e087040cb7c182082040cbcc10306906086a410316806082081820b406083fc1820aa040c29410a03706080c81030e104141cc18211d040c3d418200504141682820c8140817c183163041441018204b060826c1072ee0a082586823cf14085141030c306083c01051cc041457810302304345282823340a0835c18502d040c2d028214a0a0862c38206e040c2d0105113041403c2820230a0cac818223506080281030f504142bc282023041452838201e140c85c3820eb04144d81820d2160837028202d06140f01051720414780105271040c1e02822670a086e01030aa040cd3410a04b14088ac3831091a080641071630a08000303 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b258 : Block (10^30) 16220854 16290894 969062017696979288 :=
  checkedBlock 128 16220854 0x55040c8c050205f060871c10500f0a08c8010301e040c11810304b04151f8382069061450010b069040c280282131061447428350a140819028208706080781052ee04148ac10a0aa0609720702069061410410b1a41a080145020ff040c0281821770a088981030af04286901820be060c3fc28209b040c1181822440a0825818204606084c418200504280782831e00a089602820e10a0c76c10304606084b01821e50c084101050fa040c33410522b0a082a810303c041441010501904144c418503c160d130105082040c44c10305a060805018204b063c1e01050aa041c3841030b914083c01034ab04143ac6822c604282942830460a08208182037060c8c0103221040c44c182014040c49c1031090a087081850e1042c2bc182014040c30c10f0aa06081682820640a082f81851ea060810428211d040c02818201e0a0808c2822cb040c0a02821bd06147d0103046042c6f41030410a081901030d2040c320303186040c08c105041061441010300a040c26c30312c0608fdc28202d040c1b828203706080a010307d04142a82822e40a08a3c18208c040c00010a (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b259 : Block (10^30) 16290894 16363304 960295174708862218 :=
  checkedBlock 128 16290894 0x506081f4103005060847410a26c06180645021ae0414be01030730c0c7f818211d06082bc10506e06081402850280a081a4185127042876c182186040c5c810305f0414794502087040c5641820be040c9c42831b806081a4282096040c25810326c040c8981030190a140c81821590a088701030910a0c52818203c06082bc182032040c820107041040c0281820b406080b418205f040c5281860870608280105055040c0f050219f0a082d010a32f041467c582145041415418250f040c0b4182032040c1a410a00f060853c105181140815410a1c706081cc10503c06088c018221c06140c81850550e085141052670608208103069040c4ec28208c040c20810316d0a0c2bc1820500a0c488183118042844c10318b06156082831ea040c21c1853f20614e103820af0e080f01052a80428960283069040c3ac58506904143d4182104040c88410305a0608a00186041060811810507d040c74418505a041460410521706084ec3030e60a0835c18221c04144101050c8040c1cc1030370a080641051b3060849c103005140808c10307d06147f810312c0c0c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b260 : Block (10^30) 16363304 16431234 951866538153894751 :=
  checkedBlock 128 16363304 0x262040c1542830140a083983820ff06090541030460a0825818b2fd06080dc29a04b06090a410507d060835c1140af0a0817c10704b14081e010308c0a0c2f810307d040c0281820870a084b01030aa040c208103145040c1901820aa06082f818206e0608be0182023060862c10a07d0e08cbc10300f060824418f0aa0608424182014040c08c10500f16086b8103159041416818202d0618460185127040c1682820321408348182087060806410318b14082801030eb040c1901821040608154185104040ca28187091040c3701825730608028103019040c460185131060808c1051a90e08078103082040c0f010318b220c1181831f9220814010517c0a0c1901031040a0c5b41030c806081cc88200504148fc282046040c500383154040c26c28304606088c02822cb060830c103055140808c1050a00a080f01820280608c301820a50608348103041040d4b418b0b90a0c3201821c20a0837018204b06082441034560a0842428201e04151441853a706081cc107118060842428201e04345c8105186040c1cc1033700a0c06418219a040c73010500f040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b261 : Block (10^30) 16431234 16510624 943905362778961852 :=
  checkedBlock 128 16431234 0xff040c550282087060870810522104143982822c10a08f641030910a0824410a15e06088c01851681409f7c3823b1040c488183028060837018209114080dc1073e806082a8382078060805018201906080dc10301e0a0830c282055040c96018d127061803c10324906082e410318b0614b7c10315e0a08b4018210906085b4283050060825818203706086401030b9040c02818221c14083d42820b4060c1181032c6040cb40103073040c05028201e060803c182249040c2441831450a0c834185136041c12c1030a50a0839810314a04147581052e40a0c71c183019064c0a01831770a0c0a028219f0608c8010305004140f02830230c0c14018211d06142bc1051130608618105041041c26c2820eb040c1b82820af06086cc1030eb2608f50107087040c38428201e040c75810507d040c3201862c10a0801410317706080c810301e04143fc10504b060826c10521c0a0823028214f06095b81050e1040c30c182226040c0142830a00a08a142820af0c0c14018600a0a082f818216d06081541051ae060821c50205a040c08c1036bd06383841031630608000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b262 : Block (10^30) 16510624 16587114 934731032398527323 :=
  checkedBlock 128 16510624 0x8c041c89828308704145001860050a0873010512c040c25810309604140b428305a140810428305f040c2f81850f00608564182041040c53c1820e1040c6cc282069040ca6438219f040c94c28216804148fc10a3570a0902c1030cd0e0856410530c06087941821a9040c2941820e6040c7081050a5042817c1821ae040c4601070730a0c1682820820a080501820be0e080c81822300a082d02821a90608a141071d1061447428514a0614b5418557d040cb40182005061451410304106181f428314f060860410a064060806428210e041c9101050c8040c230107096040c1041030f006085642820af040c244282019041500418307804141041050aa0a081181820460a080a028200f060c0f01031ae040c258283014040c1541030be0a0889818518b060801410d08c0a08be01820a51608a2810301e040c0f010302d040c17c1831ae04141401030cd04280f0182041060865410514506088d41036f40a0c1cc182050040c1cc10700f06081a41030f506086041052a306082a8103064044ca3c10502d1408960283023040c1901825050a0880c1072620a08000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b263 : Block (10^30) 16587114 16665734 926064854464852319 :=
  checkedBlock 128 16587114 0x500a084d818312c0a081e02820870e08370103041041416828218b1a084381031bd040c0782823d41e0882018202d0e086181031ef0a0c014682087040c1a4182262040c1901032e904142e41820af041cd4818201e0a080f02820a50e080501031b8040c3e8105046040c5641030460a0850018209b0a08c6c1030a50608104103181060808c1031e00634a501821c206081401851e50a0814010322104281682821450a0887010519504140501850cd0a08500105069040c11828209b06087f8103087041449c2820050414e105021681408ab43820c804149381030eb040c0a02831f406180c8382389060812c105005060891010310e0414410105118040c38410b14f06184241030f506151d01031220a0daa410513b0e080141032a3060830c1030b406093381820ff06081cc10a2a316093ec3032080a0837018228506081042832e406080b42820550a0c5001820c30a0871c30315e06082301850eb0a082e410a05a0e0814058207d060807810702304280a050208206083481820c306082a81030aa041c2941030910a0c01410b2170a0879410a00f0a08000283 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b264 : Block (10^30) 16665734 16733584 917839707181168436 :=
  checkedBlock 128 16665734 0x50040c12c10702306080b41030781408514502145044c1901820640a080501820690a085001030be040d1f830302804285b4103159062c2e41050050a0817c10309b060823010301e040c1f4103393060820810502304140141860a0040c67c10a0aa06086a4182145040c1b81820dc0a0c0dc182019040c578782118060841028221c06087e4182037040c730186131060876c10532006081cc182069060c20818230c1408014502069040c58c18239d040c1cc185050040c34810514f041426c5020d2040c4b0183046040c01428300a06083c02822da0a092c019318b06181a428305a160830c3820960c0c2bc3030140a1435c28202d040c0501822210608078103032040cff01030aa040c01410a05a140819038211d0a1449c1051a40608c44182055041411818200f0a08618103041220c2a818201906142081030b90a0c74418209b040cfdc185082041444c1030690608aa0103122041403c2852760a08d5c2822940a0c6b810333e043c050103069040c4b018203206080501850b40a0821c282073040c12c1821ea0414014103122065ca8c2820aa040c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b265 : Block (10^30) 16733584 16802604 910333475211787242 :=
  checkedBlock 128 16733584 0x2850608f3c10305a060835c1821ef042c62c1820140c0c03c10502306081e010701e04280b41050a006085f018209106143c0103073040c6182820820a08244185069040c19018210e14085f028200a060835c382069040c3fc1821ae040c78010301e040c08c10305006081b81820d70a080c810317c04148201030af041c1541821f90a0c16818614006080b42820550a145b418b0190a0c4601871ef0608eec1030e61a083e81820960a081a4282109040ca281821810a081cc105023060852810519a04140b430313b1408078103181040c488182091140801410a13614080781820aa06082942820aa040cfdc1030050e084b01031ef040ccf818226c061416888202d1a083841030910a087e410706406084c428219a040c8c01051f90c0c0b41851ae041c80c10301e060814018206e0a083fc182208040ccbc2830a50608dc01031e0040c3202830a0040cf1410319506080781030e1040c2f81821f40a083ac182082040c06410532f060835c1050050a081a410301e060835c182023041546428224e0c0c168103005040c190185055060812c1030460a08000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b266 : Block (10^30) 16802604 16868394 902950285427977726 :=
  checkedBlock 128 16802604 0x190a0c65418b082041c2bc1030c816081a41832210414014185078040c104103109060829410300a0a08064182037040c0b428202d040c41028232506083fc10305f0a082a81031180414618103028040c08c10505a06080781820af060860428319f061423010304b047c4c41822030a0c0c818207806081041860dc040c42410503c06082a81821860614bf418209104140c818209106081cc1031540a084c41822fd0a0c820282109061408c1052c6061428028200a060808c1822260414078103014040c26c1054420a0843818213b060862c10d1630a0861810505a041419010713104145f01820230a095a4103190060812c182005040c87018200506140781030dc0c0c6181051f4043425828310e040d3382830eb040c0141822b7040c35c18201404142a81033fc040c118103069040c52828205526080f010a1db041407818201e060807818206e060876c182046040c15410306406147d01821db0608398103023042821c282091040c5b41821a90a0c7301820be0a0830c1820ff04143fc18223a04284ec10512c061480c1871270a0c0501861e00a08000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b267 : Block (10^30) 16868394 16945894 895783893113723046 :=
  checkedBlock 128 16868394 0x5f0e086cc1031c206087d0182050061841050202306082a81052da040c0b4107177060844c1072f80a080c81851a90e0817c1032490608ac810f082041444c1034d306082bc28314a06140f0182019060879410318606084381822d006087e41820eb040ca642820190a0c140502168060817c1821770414618182118061415418255a0e141a41032b706080c8107078040c8d410511d0614d7010b02d160c44c28213b040c1b81820ff0614a7810500a040cb18103276040c0a01031ae0c0c7e410513b06081b810301e041c30c10a122061406428205a041420810a05a040c85c10300a0a096a8185055060806410318606085b418506e040c35c10332506088ac10309b060856410500f0618d0c1050960608064182082040c0f010506904142582821e5061408c10305f060819010501e040c5b41030a5063406410503206086181820320a082302820af06080c828302304143e81871d606080c81820fa0e086b818201906080281030ff04143c01821400614c9428224e041421c10308216081041861a4040c4743851590a088701036810c0c0142820be040c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b268 : Block (10^30) 16945894 17014504 887942404782825070 :=
  checkedBlock 128 16945894 0xc8060820850210e061416818619a060819028201e061c44c182078040c654103055140817c10a1270a088c01050a0040c49c10511d06086cc1030d7060899c18516d06085001033ca040c6181030a5040ce605020550608168103055160c58c1851a4040c3d41030d706180641030ff060808c10a0370a08348105087041c67c185023040c424186078040c21c1030cd06080dc10323a0a0805018526714089c42830b90614bb8103014040c1b81030d204283d410e2210a0c03c1030d7060c064105172060830c282366040c0a010307804146901050c3041421c18232a041438410507d061812c1030780a0803c282019040c0c82821180a082801822440a0821c282456041416828337a040c7f8103050040c9101050b9040c1e01820460618c44182181042c1b81820c306142441051b8060803c18214a041c82018e069040cb7c182159040c2f818208c0a083481821270c0808c1030dc060811870219506082f810d122040c38410504b062c6b8105073040ca8c5820fa040c5c810509b040c43818509b060808c1030a506080a01030f0040c3ac1030a50608000107 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b269 : Block (10^30) 17014504 17090004 880482770846627825 :=
  checkedBlock 128 17014504 0x63b0a1417c28201e040c05010309104283e818206e1a084b018202d06082581030ff040cd201820ff06083ac1030e60e084c418305a041511c18d01906080a010304b040c6682822210608e8810707d041c9d828206e0a080f01821220a08c302821b30608898105064040c29428313b14086181030e6041479410312c06145001821c20a085142820410414b5458201e040c1cc1030410e0853c10304606085dc182235040c7802820280a0c1a41820780414a641051c714083c0105069040c294182122040c62c10a1a90a080b41030d706082bc1050f0060ca14182145040c0c828203c060835c2820dc04148481031a904281682822120a080dc182064040c16810504b04140281851f9060805010316d040c30c18503204146182830be0a0c3fc105005060837010308c041c4883030af040c5509822cb060817c1050af060826c1030640608780282087060894c1830c80a08c6c1821d1040c7bc183041040c5b41852cb040c4c4182055040c1cc1820aa060c0501050af0a0c4b0185032061c5005030f00608654182104040c0a0105280040c10410362c0608000185 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b270 : Block (10^30) 17090004 17166314 872623680635693493 :=
  checkedBlock 128 17090004 0x5f06082e410516d0a08168103028040c62c2830280608140382230060808c2850ff040c0f02820230a087941030a506089b010a2b20a0c60410336b06080b41032580e0883428226c040c49c10309b0a087bc10308206080dc282032041c4b010300a040c17c10514a0a087bc28205a040cbe0103091041423018205006082a82820f0060861818234306085a02831450a0c2bc182073040c33428225d04148c0282078060801418217c04144241031450608b681030b90a0c9c41820a0040c80c10501e0e0829450203c040c62c10528f0608aa0103168040c2301830ff04142801820410608780105181041c4b018201e06081401820410a089d82830af0a0c03c1850c3044c9d81854fb06146cc1070870a1803c1051bd06082a810341f041c21c2823a20a0c06410305006081a43832a80e0c1541031b828089b018206e06141682820500a081cc1822a8040d86010308c040c7e410705006080f0182005060816828605f040c0c81821d606082083820c80608a145020ff040c1a4582023040c050182019061425810318b040c1401861c70a08a281030410434000285 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b271 : Block (10^30) 17166314 17240354 864757575795022770 :=
  checkedBlock 128 17166314 0x10406081402821c7060803c1050f006182f818201e0608ac818217c0608014182073040c01418607d0a0c2a81820f0061888418218b040c57818214006141a428218b040c07818220d06082bc1030820e084101822710a085b41050820a0888418223a2e0c71c10301906085645830410a08c8010303204142941032670e083341030dc06082f82820280a08028182050060c0b418202d041437018203c0608adc182276045c30c10519f06081a410309606086cc18203c040c5c8103159040c0b42830320a0c05010314004283701030a504140641820eb040c064282168041cc6c105140060815488207304141682821680609dec18209b040c690182073060c1f430507d060862c10706e0e088d41820050e0c41018245106092341030e10a082801030e6041407810314f04148201820550a0871c1052170a081b81070820a0c10410500a0a0844c18209104148c01822e40a082bc1820fa0a0c39810b1a40a0c1183031f904142a8182136060952c18201e041c168105082061c0f0103109040c10428212c040c71c10335206087f81821860608064182230040c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b272 : Block (10^30) 17240354 17312164 857756330522612061 :=
  checkedBlock 128 17240354 0x50614028283348041453c1852210e0821c105041060875810523a0a0c5b428307d060828010728a040c4601052b7040c30c18200f04285642820d704148342823ca04188ac10b00506081681030aa0a0c0282830d7040c52818200f06083d410311806086b81821220e0820818200a0a08618182082060815418209b040c780183073060808c103271060837010329e04280a01030e6040c0781031f9040ca0028207306082bc1030230a08938103096041467c10502d0a0c21c10306406080f02820c30a081685830cd040c280185082060812c3823340a0c12c10543806087801821e5060839828303c040c0a01050af040c8fc1820a50a0cb9028212206081b81820fa1e081401820aa0e086541820ff040c8c0182055060891010306e220ccd010501e040c4742831090a0833410a1360a0874458202d0c0c01428214a040c7301030410a0c39818200f06183341050820608a642823fc0a0c258103037040c5a02820501a081181821400a0812c18203c040c12c1830320608b4018206e060891050209b0608140283384040c0dc1031770e0826c1032850a08000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b273 : Block (10^30) 17312164 17386564 850596845725269169 :=
  checkedBlock 128 17312164 0x55041485c1820be040c7a810b01e040c62c1030460608a7818245b0a081a41031ef06081a410306e0608a14182140041c0f01030230a0c1a41821400414348107276041c0a0105055040c41028200f0608e10183271040c0783821130e08f8c103262060834818205f060819010501e040c1e0186069040c16818202d06082bc1031040a088841820b404141a41050640608794182019043c48818208206080a018205f0a088ac10300506081541070dc06081a4282221040c9ec18228a043c5781031c704140a018232a06087f8182294060832018228a060889828200f060805010a1db040c1901820870a080dc10319a0e082d018215406081b8282140060835c18221c040d34c2830f00608e881831a906083981050280a0c16810511d04142a81861310a082bc1830a50a088d42830dc06081181820eb140803c105145061438410302d06088981050780a0cce42830640a0810428205a040c5643831131608320103136041412c10301e060825818200a06082f850211306082d010318b0c0d47828201e06082a81851950a085b410307d06085281050e1043c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b274 : Block (10^30) 17386564 17463094 843513724066452670 :=
  checkedBlock 128 17386564 0xc8061862c382023040e4541821ae041439810301e043c320105019040c3203020410a08d20103140060c23010526c1a0c6b8103055040c7d01825eb0a08190103285041412c1872a304149c4185131040c1cc18605f040c53c1820dc040c1681050e104141681820d706182bc10304b0608a5010724404143701030a0040c51410a4e2060830c18204106280c828206906083701032b7040c15418200f040ccf82820d206091bc1820d2040c1cc10306406185dc18200a040c02810304104141e07021400a0808c18212704144241820e1040c1e028205f140812c10335206081e05021860a08b682820eb0608a501030eb040c5f02821e006080a01820c80e0c16818218b060844c1050410a084ec10318606083fc182078040c208103212040c5f010327104141cc1820b90a0c0143020f006141cc10a02306080501050f5040c348182019060876c10305f060803c2830690a080a010303c041403c1050ff06088841051680a085283820a0140849c1820c3040c21c182014063416818702d042826c19a258040cc1c2830f0061970c1820aa040c1181031450a0c000186 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b275 : Block (10^30) 17463094 17530114 836314922101753275 :=
  checkedBlock 128 17463094 0x22606283201030af04142f81821310a0815410311d0a083701030cd041c01418208204140c810318b041417c282073040c67c28209b042838428215e040cb7c1050be060c0dc50206e061444c103050060826c18205f0a0c8c0182023060821c1031590a0998c38303c0a085b4282343040c5142820b9041405050211806085dc5020690a0c1685030fa0a0826c1820eb0a0c28018b0e106081a41030c3060817c1031c706081cc10312c06081a418505f041479428205f040c28018203c06082bc18201e0a0c3341031860608118185140060c3e81821810608258283028040c02810f2d5040ce2418d0a0041432010a05a0a0c320103122040c15410517206085a02820410a082081033d4040c99c10500f06080141030cd0608640103050040d5b8103055040c0c818217214080f018601406081cc28310404142581030640c0c0a0105041040c424185041040d054182302040c230105073040c3e8182050060c0641851a9040c1a4182082041408c1031040a086cc283046040c12c10505a06086901870c3061c0281054d8040c01410311d06082a810321c0414000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b276 : Block (10^30) 17530114 17608214 829612044410677307 :=
  checkedBlock 128 17530114 0x145040c1a41821f4043428010301404141f410314f060937410574e0614564182195040c0b4182032040ce742850ff060c7f81033de040c47418302306086f41050690608aa0103087041447418208c041482028302804141cc1030780a081042820500414398105064040c0c810a159040c9c458210e041438410a06e06081689821220e081a41821e0060c078103221040c2a81820820a086a4182087040c230382758060805018205f0e093d8103032040c10410303c060830c182285043412c1821950414078182069064c3fc10513606141cc2822030c0c3fc182096040cd4818305a040c60410513106081041030c30a08c081030fa04144c4103055061449c10328a0a08a3c183163040c11818502306083e8105104040c4b01052120428c6c1033930a082bc10307806081cc185019040c3d4282023040c67c182055040c5002820ff0608cbc10305a06147941850690c0c0f02820ff0a082581030d70a0c154182069040c078282168140819028200f060844c1053160e0825818516d0614488103023040c08c182032040c550105267040c9245020a0040c000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b277 : Block (10^30) 17608214 17685384 822016644210838660 :=
  checkedBlock 128 17608214 0xaf0c0c37018516d06085a028523f04288d498211d041c334182032040c5a010504b041444c18202d040c2a850213106086181051f90414f2818221c0a08b542821ef040c4b018200f0608410103109042c154182073040c25818203c06080b418207d061c1a428201e0c0c2bc1030960608f28182127060844c3030eb0a089c428302306081e01030050a0c80c182316041c17c103064060849c182069040c82038220d0608654105073060857810304104143fc50206e040c4c4103055061835c1030e1060839810515e0a0c438103087040cb1818220806143fc182140040ccbc1112e90a0875810f203040c3e81820c80a08a2818206906087f810a02804144381030b9040c53c18202d040c25858231b0a083c010317c040c14010300f0614064186073040c7bc2820aa040c320103208042876c103217140847410505a0608064185249040c9881820a00a086a418500a041856411106906145dc1070c8060812c5020c8040c820103104040c0b410304606082a838342e060885c182113040cec418203704141a418219f040c4382820e10a0848828321c040c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b278 : Block (10^30) 17685384 17762184 814935326496530336 :=
  checkedBlock 128 17685384 0x24e040c79410307d060885c1030e1060805018b28a040c0141031900618b04182078040c0c810301904144ec1820aa040c2301070c30a145642822760a0ca141034790a083fc10327b060824418507306084d810303704146401822080a084b01820ff061825810501e0414654105177061460410b0d706081041050190e0c07810534d04148ac3820690a0c104502244040c08c103050060816818b04106140c8103212040c98810a064040c78028305a040c35c28327b0608028105140040c8fc1070820a0c26c18203c040c98830302304143842820aa040c4601031c7040c0781820550608a64703046060825850204b0a085001030be040cac828312c040c028303050041453c2833e8060830c5020ff040c3ac2820aa04146f4303212060847450238e040c46018505a040c8d410309114085641051a906081a410305a0e0c0a028205506084b010309b040cadc182118040c4b01050960414f3c10503206081e05020320e082a8182172060821c1821ef040c5f01821090608f0010300f040c9101820780a083202820460608e4c28219a0a0c58c1030f01a08000382 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b279 : Block (10^30) 17762184 17829214 808542136027308566 :=
  checkedBlock 128 17762184 0xe6040c26c1051900a08514182136040c46028316d0428154282131041403c38228a040c94c1032b71608f641030be0a086f4185050040c5dc10703206141f4282069040c1f41820b904140f03825dc0e088ac282186040c230103019060c74450202d040c44c282087040c0b42821d6040c0141050af0a08348105073041c16818207d06080c810b02d1a0c1f458207d040c4c418214a040c2442831040614bf4382096040c20810502304141f45020be040c19010345b0414a282820e106081cc1030734608c081050f5160c2083020af0a081901050f5040c1cc185087040c1cc1821360a0c258107023042c1043821ae040c1f430307d06088ac1051a4061808c18238e040c73010f276041403c1030cd060c15410302306088e8283073040c73028500a06083c050203c0a081cc28215e061458c8830190614884103073063407810319f040c16828206e22085a01820e6060c4882821721e081f4182032040c76c1030050a0806410322616081181820190608b18283005040ccd0182186060815418206e0c0c0b4103299060808c1051c21408104282055040c000283 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b280 : Block (10^30) 17829214 17895684 802392934509664597 :=
  checkedBlock 128 17829214 0x1f9040c0503824b5060817c10700a0a082d01821180608104182019041452818202306084c410500a0a08014182104040c61810310e040c1f410302d060897418502d0a0820810327b04281a43821e00a0c578283087040c12c1820d7060c3201821860a0803c5021040c0c0641832210a0830c10309606086b81821220a08b2c182087040cb1828210e0608e88182069060808c103145060857810319004142f81030050a0c0dc182122040c6b810326c040c7f810346f040c05028202806080b43820c3040c0a028224906083fc10501906089881032b70a0c1f41821b804143e810309b041421c28201e040c0141031900a080f028202d0a089743030ff06082e410303c06089ec2820a5040c76c2820690414014185159040c294282087040c0782850550a08118107190040c01428307806087bc1822e9040c8985820a506140dc1050550608258283087040c16828200f14084b02830730c0c1681820c3060817c1050461408424186208040c6901031a4040c154103073061c3fc10335206082f85820c3060871c1052440a081a418212204142941030cd0a0800010a (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b281 : Block (10^30) 17895684 17971474 795904079946049972 :=
  checkedBlock 128 17895684 0xc8040c0501052c6160c730103087040c488282028060833428508206149d8103253040c5a0282055140853c1070870a080f01050190c0c0c818203c14088d45020050428514282154041425810345b040c190182087060814010308c041425810302d0a0d040282118060814028219f0608104105221060819010a1a9040ced81860b914084c41032c6060821c282109040cb0418507304144b018207306081b8103028040c1a42830140a080c8182299060851410306e06086cc38509b040c3fc1820ff040c2e4182050041421c2832490a085c8103190041c3fc10310406082301820140a08b4018205a06081a41820aa0419cd4107055061461810605504142082820fa061403c1823e8040c85c28314f06083ac3033b106143e81051d604180b41050c806140282821c706140c810319a040c71c1050320a142f81833ca1a085641820fa04141e0103091040c9382820c806080501820c80a0817c18207804146a41070af44085f010b5b90a0c7d01820500a081181820c80a0849c1820730c0c12c1820ff041c38418504104142302821a906082f8105343040c000382 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b282 : Block (10^30) 17971474 18044364 789146485792435399 :=
  checkedBlock 128 17971474 0x16806183ac186046040c5b4103073060835c10300f060826c18306906088fc1050230a083c01030ff040c8fc18205f041426c5020f0040c3ac1030460a080dc186032040c0b410512706147f8103082040c12c1030640a081902820a0060817c282032041437011d019040c08c502032040c0b41070410608dac30323a06088481820d206085dc18200f043476c182014040c5501052a8040cd84105073060841010301e040cb041030a506087301030e60c0c12c1032c60608e4c18201904283ac1820d7040cba41820a0040c41010a0a50c0c2f82820d206080781861c206081181850190608140103375040c03c18240b040c74418205a040c79410313b060847410516d0608e7410302306082582830500a0c06410328a1a08aa018207d0a1434810307d040c230183154060808c1821bd04140c818506906082f810705f040c37018602306083fc10514506089d8103019040cf502820eb0c088fc2830b9060802810f212040c1401050a50a0ca642820be040c51430333906180b41051e5060803c10317c0a091441823ac040c5a01050c804143e810303c0414000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b283 : Block (10^30) 18044364 18118304 783321993228042685 :=
  checkedBlock 128 18044364 0x39306080281052bc040cec42830280a081e018201e06081901850b9060856410501e06087f818212706083e81030aa040d0b8103253045c2e418219a041403c103375140812c1031950a0819058500f042c5f018201e14083fc28200a0c0c47410b0c3061421c10704606149241821fe060c2e410300f061478010b0c304144241821e5040cd201820910608690103050040c53c10532a14085b428214f040c24418512c040cc941031c70a084d8103073040c3ac18207d040c29418518604143e8105208040c3fc1030870e0894c3031630608b40103271041830c5023de040c47410302d0a0842410310406081e028214f0a0808c103131061430c1060550a0899c10513b0618190105343040c14028204b060867c1030550a084c41050eb14086041050be06081903822e4060849c28209b041425828202d0a080a010304604141a41030aa060852818202d060803c1051c706080502831c7041473018505a06084b018205a06086a41820e104140f01820af062c0a0105050040caa0103159041414028607d0a082081030d2040c9741030aa060821c1820410414000382 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b284 : Block (10^30) 18118304 18196764 776286739660173114 :=
  checkedBlock 128 18118304 0xe6040c1401030af04146a4182005042830c2821a9040c80c2820be042c7a8103087040c154282091041460418200f0a0c85c28200a041c35c103087060862c1050780a081a45020af040c03c182172041448810301404280b41031040e08e8818209106082e41030e606080a0185096060812c182041040c2941821c2041c83410509b0608ba4103230060803c2820af160c21c18208204144b0103159040c7081820050608e241051310e080641033cf0a083fc103339140825828300a040c41010a118040c6b8105055040cde828305f060814010a032040cac81030e1040dd4c1820aa040c5001050c3040c5a02823ca0a085641820f504143fc28228f0a0c2a818505a0e0c50028202306084c41053070a082301051bd1c0c28018616d0a08064105249060817c1031270618e24103023061451410362706141f41052a30a080a0103131042806428207304289c41820aa040c2e41031bd060812c1030410608f141050c80a083fc182050040c62c10b05014082802820140a088e81820e1060826c10309606088fc1822530a0c9d818215e061410458200f040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b285 : Block (10^30) 18196764 18282294 769472897128598653 :=
  checkedBlock 128 18196764 0x3206141b828218b0608410105028040c30c1071b30a0815410702806082bc2820c8041439810320d04145c81821ea1608c5818209106081a41031090a084601055a0040ce101030b4040c3841030c3060830c1032ad060820810350a041406410514f06083201051fe160c12c28310e0a080f02820190a08078105037041461818328f060802810309b041458c5020aa04142582830aa040c20810312c0414b5428318106087f8283140040c3fc10308c0c0cb181850871408ab43031720614b041824ab04443843822b7040c24418235c040c500103208042830c1031c706084241051a906080641050c306081401032da06344741030d2060821c1820fa040cab41050af06082441030e60a082801823d91e0835c1051310a08dd410305a06080641821540e0c6cc105005060849c10305a0608050182073140849c105096060855018218b0a081541031b30e08064103320060855028349206086a41820550a0c1401821220a080dc1820f50a0c67c18209b040c28018245b0a0934c1030190a081401030d20a1447410a23006084103821cc06081a42821770a0c000382 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b286 : Block (10^30) 18282294 18360604 762777540329765740 :=
  checkedBlock 128 18282294 0x87040c7581825d2060812c282230040c3341051450a082e41050d70e0847428347e06081a42820d20a0c0f0103064040c61810513104143d450200a040c1f4b0301e060866818217206485c83020af0a0841010700a040c4d81051b8040c050105113040c76c1821a92c0c03c182073040d6585020a006146a428203c040c12c103492060862c1820ff0428fc81821270a082e410519014085281850550634488103037041414018319f060810410314a06081a41820e104140a01821b306086b8103005040ca28182037061832010311804147e410664f0e089881070280418078103014040c7d010306e041471c3031bd06086b810303204141a41032a80a0802818205a16080b4582087040cc0828218106080dc103145060812c1031c7060838410527606087081850e10608a1410700a0608e1018200a06080785020f50a0812c10312706088ac28307d0a0817c1030a506086b810f00f040c1a41820b4040c06410317c0a081cc1820aa0c0c21c1032300608884186087040c38428202d040c3d4282023040c30c18203204158601030fa040caa010501e040c000383 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b287 : Block (10^30) 18360604 18425404 756596278998224581 :=
  checkedBlock 128 18360604 0x46060829468221c040c2081030f004145141070fa0608014502073040d55428202d040c08c382087040c57828205506141cc10303c0a08564502046040c6181050cd04280f018204b060892410305a060856418200a040c44c10509b060803c10b131060819010310404140c810600a040c0dc103005061405070306e040c73010a39d040c1e07821220a0830c3020f0040c15410302d0a080a02830f004140f010517204143841030aa06081f4182005040c0b418b596040c08c1072670a0810410300f06080dc1031a90a083c0103181040c1f4282177040c2d018239d060cb542830cd060810410326206082f8502087061426c1051400a082a818202806091d01820410608258105046041421c10316806081a418200f042c0b418209b040c104182172040c3e81070c8040c17c10517c0a0c1181830230a0c47410322b06089c41050eb14084741070b9061402810505f042817c2821b3040c9c4182028040c26c10b2e414082bc182064040c1041050281408014182096040c21c1033d40a0867c1825a50a0c0b4183203060c4c41850aa0e0c4881030c3041c000185 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b288 : Block (10^30) 18425404 18501654 750834572279565516 :=
  checkedBlock 128 18425404 0x29906081a41030640a0807818200506083843830aa0a082081820dc140c5001821590a080a03030e1041c8d41850aa040c3fc10a28f06091441030690a0801410306e0608294182046041424418306e0a085c818206e140c2f8182019141435c1050f00a08974283032040c15410501906083481030f50a0c26c18212704141901823ed0a0888428325806080dc18301e040c0641030dc060922018238406082a81820550a0898810505a1c0c5b41030280608a8c1820fa040c5f01032d5040c1cc182041040c26c185082040c35c10d55a0e080a01821720e08be018206906082d010304b040c834182302040c2e410a023140871c1031a406080501821400a0826c183019041c4b01822210608460105104040c1f410a11d14083fc10330c0a0811850205f061480c28329e06086542820e6040c4b01030aa040c16810515904142bc2820b9040cd5c18209604144b0105014041c5501033d9041c5b41821db04145781820a5060823010a0af040c05018e2210a0803c10313106083ac1050be060871c282109040c35c2821d1040c35c18214504148ac182131040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b289 : Block (10^30) 18501654 18578054 744805225192281490 :=
  checkedBlock 128 18501654 0x299060871c107055140c3fc10f33406148e818204606084102820c806085f01820321a0c258182041060851410a04106082f810a05a040c9881053b10a0c1682820140a08744282271040c2e428205a040c0a02835c8040c1541050aa060820818207306081042830d206080b4182398040c028105037041451428205004146cc10303c1a082a82822120608c081821cc0a0870818717206088d418216d040c29428205f040c3c018202d060801410b0460a081e01820aa0a082302820dc06083fc3820ff040c51428206e0a3c3c0283695040c1cc18207d040c1cc2821ef040ca643820f0040c35c1030280608d3418206404142e41032e406145c828209b060852828300a040c07810509b042853c28207d040c0781820640a085f018208c0608f6450203c044c0dc10510406081a4186307041426c18205004152c02830960a0c05010302d040c0b41823a7040ce2418208c040c88410308c061444c2832cb040c06450210404140a010308704141f41820820414f7810704b041c9601820a0060833418205a040c17c10324e060873018220d06081cc10302d0a08000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b290 : Block (10^30) 18578054 18649084 739009922667448831 :=
  checkedBlock 128 18578054 0x1c20a082582821900a08dc01821720608960382046160897418209b040cc6c182672040c2801030aa040c1681031b3060c140182050061820850206406183ac18306e0a0c0f010302d0a0c6cc18202d040c7d0182028060850018301906080641033610a080c810500f040c104382050040c01410a1a40a082a828213b060c01410320d0618a641071860e083345020b904142582820c80a081b818231606080281820910a083c01050b40414014107023140819010305a040c67c1030aa06144d82821720608564282113040c11818502306097d410f1c20608064182014040c6f41030280a0867c1860be040c6a428317206087e450206e04143e8283366041c42410504b06090401030be0414208103078040c2301030eb040c55028204106141541030ff0618780105064042802810315e040d14410321c14080b450302d040c0f028207d3c080c810304604280b41831ef06086b810337f040c4101820821a083fc1851c704280f05022350e0828010501e040c39810322104142805820e106141a410f0be06149d81820b9060824410509106081b82830b4040c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b291 : Block (10^30) 18649084 18735604 732681122447058012 :=
  checkedBlock 128 18649084 0x4106087d010315e040c76c10508706093741030ff06085b41030d20a084c4182014040c7301030be0a0c0141051f40a0c08c18207d04281042822a8040c370105023040c474182082041432010512c04143201071c7040caa01820fa061403c18233e040c9741050410a081a41034150608cbc103005060810410a019140909010f1db040c8c028207d0608a2810a0be0c183fc10507d062c05010311d040cd20182122060825818611806141f41822d504148c028202d0a08f281031860a0c3d4286618060846018215414081b81820aa0a08d3418204104142a828203c06083ac183069040c1045021c7040cf281820af060801430302d06087f8103073040c7802820640a080b428210404150401032cb040c33450204b04341181821bd06081901031a9041492478223f040c2081820870a082f828323004141f410332006086cc18213106143e828200a0a14654182221040c104182230040c0141030050c0867c10359b06082941030aa0a08550186163060830c1030ff0a080b42830460e0824418228f040cd482821cc06148ac182069040c1541821450c0c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b292 : Block (10^30) 18735604 18793304 727116889486298328 :=
  checkedBlock 128 18735604 0x870e08258103037040c0f018623f060803c2833b10a0837028605f04141b82820fa06080285022b70608730103217041c4242822f8040c050105014040c1181030eb040c06418217c040c6cc10501e060806418207d060c35c1851950a0c5a05820280a0826c182122040c190103064040c10410507d0a0853c10302306080141030190608064283050060803c782023040c1f418200504145f028208206086402820c3060807810b0a5041c03c1822c104140c818228f16142f81852b2040c2801030c81a0cac8103014040c42428535206080782820aa1c0830c182032040c5c81050e6040c0f010f0230414758382050060c2941850eb04140f01820c806081a41861f9042c0f018202806086e050203c06080141820a5048c9d81850a006081681820c30608028103019040c1a41860be04146f410300a0a0812c18215404145a0103190040c30c1030a00a086681850460a0810418b294040c1b8103271040c08c3821a4040c49c10301e16080c85020190608cd010319f041c4ec28228a040c12c10a0be060806418205004141b8103041041462c682005040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b293 : Block (10^30) 18793304 18865654 721966932303669950 :=
  checkedBlock 128 18793304 0x28041c3701032f3160c1b8182195061438410504106081a41032670a0817c10305a060812c18205f040c7a8185145060869010308c040c10410309b061407828315e0c0cf501030e104283481820c3060806410a0eb060830c2830ff16085281030b9040c384182168040cb2c10315e0a08bf41820aa040c1541070ff0a0817c10301406082585821f40a084381820aa060825818b217060821c1032b2060837018203c0a085282820780a08af028227606086681860d20e08410382087060826c1030d706082a8285028040c89828312c04141b81051db040c1b81820910e08410105073040c03c1854d304140c82823a7060c30c1052cb0a080b41031090608140285177040c2941820be040c33428307806141041820aa040c12c1031310a0893828705f0a0c7d01820ff061402810f104040c85c1052bc06085002820a006083705020ff0608410105064040c3ac10512206082bc18603c040c0c81031c7043c028282041060966c10328a0a0860428200a04144ec10341006080281821bd06080143030c806082e41853430c0c834182091041c0641820230414000183 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b294 : Block (10^30) 18865654 18938584 716713831959428387 :=
  checkedBlock 128 18865654 0x1810a0c3ac1073cf06082801031ef040c2f828238e060894c1821a9040c2f81820c30a0826c10306e06084c41823340a0c21c10516306152e810303c0a0c8701030d70e0c61818217706082f8183073040c5501820280608a3c2821c7041460428214a041462c10f16d0a0820810302d040cf8c282177040c32018300a06081b81832c6060823028200f0a080501030c8041c5f0283023040c3ac186154040c37010323f04287086820410e0871c1030fa061432018206e060891028210906082a810301904141681820fa060834850220d0a0826c3030dc060882038201406141543820ff04143201850190a08a281851d1040c014382041040cc801820af1e0805010505f0c0c03c18203c040c08c10307d061835c10302d060817c1030a5061407810508c041487010347e0c0c0dc1050ff060835c10303206080142820b9040c1181850be06083485020a00a0856418510404141a410318b0a0803c10306e06082a81821b30e083d41061c206088981820640a086683051130a0c39810309b04141f4982285040cff01820dc0608668502014060867c1861f4040c000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b295 : Block (10^30) 18938584 19008394 711153972668238250 :=
  checkedBlock 128 18938584 0x22b060841010317204143701030af0a0c34818205f0a1406428321206145c85020910608640103032040c07810301e040c050103073041461818200f06081541034ab0a08334185032060826c1820b9160c11818209614081b82820c8060837018227106081a41032081a083c01850a5060867c105109060862c1030a506087f81031cc060c1f4283028060c8fc282221040c1041870730a145781850a51408258283159040cc9428201e06144b01053ac04141cc1031cc0e0825818207d06080c8283140040cd8410b19a06080a01820fa06084382820640e086681820550a081041054ba0a087581821810a0833418708206082802820eb06083d41030aa0608708282087140805010521c040c5001032cb0414b7c18201e040c2441031b30a082bc103181060829410309106080c82832c6040c0f010507304145a01850ff0a0807810306e040c3fc105055060867c1030870a08154283181061430c18300506081041052b70a0956810301e04345b41050c80a082f81820e60a0846018204b0a0853c10307806080dc182055040c25818217206084601820460a08000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b296 : Block (10^30) 19008394 19094794 705307445942137972 :=
  checkedBlock 128 19008394 0xa06086cc2821d1040cb2c2822120414488103249040c4881820cd0614f00103069040c5001820a006141e018220d0608d341030cd06142d0103221040c474185041041c28028203206184d828203c06084c418505a040c6b81030c30414708282073061812c1031bd060835c103019060819038318104141cc1820af040c11818518106081b81030ff040c25818202d060838410305a0608a14182069040c35c18218b04141a4282087040c4b050229e0a088341820d704281a4382262040c1401051e0040c88410314a060820818210e0a08aa028310406083ac1860af040c4c45020d7040c96018215906084381052e9043c6181828c0060a404182041040c07818204b060885c10515906093241030280a085001853b10a080c8283253040c12c5020c3040d018702087060821c1051b80a140b4282028040c1401051ae040c3fc1050cd06188841031ae060815418208c040c1041030280608d84182226040c0a0105096040c4c41030dc0609144182023040c2581832cb06081543830d70608168283050040c01410306e061867c28205a0414eb01050e60a0c000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b297 : Block (10^30) 19094794 19171674 699614778029894229 :=
  checkedBlock 128 19094794 0x50414e1028204b0a0871c10303706080a010310e04286cc105253061c078103096060c84810349204145a01071180428de8103168041ddec105041060c1b81051b8040cd0c1030500e080641820c8040c76c1030aa0a085781822490618118105087040d38818219f0608500103109041419018301e0a081a42820960a0c49c1050f5060810438305006082e4182041040c80c18223a04145b41111d60a083c0182005060847410726c06085282820690a0867c7030aa0608c6c5021e00a0c2081030aa0428cf8103294040c12c1030190608c9428310e060848818216d0a0816810306e040c5781070640a0c1b8105104040c1401030b4041c47410b0d7060821c2830780a08104282087040c7a81820f50a0803c10301e0608168182131060875810504b040c33450202d042c12c18208c04142d0103023040c3ac182226040c25810502d06153ec185104041410428308706080c810313b061caf01820ff0608078105041040c3ac1850dc040c1e010310e040c3fc1030c30a082bc283389060841028306e040c460105064040c12c1030190a0848810a3ca040c000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b298 : Block (10^30) 19171674 19240144 694176579119233669 :=
  checkedBlock 128 19171674 0x14040e24c1030e606080a0282046061410418206e0414fdc1030a5060879410505a0a081b85023e8060819078218b061c2f8103096041c834105023061411810316d04141f4282032040c05018a0960a0c690103271040cb181821310a0817c1030c3060829410a06e06083342820c306146b8182267060858c103055140862c1050501609234182136040c370105028040c3d41031ae060847428201e0a0c0f0283082040c0dc10504b06087301030fa0a0c0501050410a0c50018205f060806410308706081cc10a43d0608b7c10a0af062c19010303c0e0c07810316d0a0c0281820140a0841028301906083c010312c040d38810305f0428e742830dc041c3ac10314a0a082d05820410a0817c1030050a0808c1030a006081682820550a085f010505a0a0c0a010303204143ac2832080614384182096040c71c1030f00a081a41821e5041c2447820c306142d0185113060876c30306406181181821e50e08690103005040c1b818202d140c2f810302d043406418534d040c514182163040c2807820e6060853c28225d060c47418218b044c55028205f0608000303 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b299 : Block (10^30) 19240144 19312864 689001188027717361 :=
  checkedBlock 128 19240144 0x244040c1182830c8041446010315904140a01820cd06087bc10326c0a084c418200a04142f810512c040c7bc28304114080501030c8042869010304104142081822440a0824418202d040c064182073040c08c182244040c0141050870a0c08c1030b906081181053ca040c10410312206080c81860190a08b6810514a040c21c18325806080b4182172040c17c3032490608384103244060808c282046040c1e01030aa040cba410d4790a0815410306e0a083fc182023040c20818205f0609748105249040c12c2820280a0c1041050be0a0821c1850f0042834810518104146e01821d606140dc2820be04141a410301e06085281820e606084601861ae060c12c2820d2040c6cc1030460a0825818241506582f810326c0c0c11810321c0a0c7441051400a0844c182005062830c282091040c9b01870230e084101031b31a141f41854c4040c244103118140821c1820f00414208105154060c4d810318604280c8105028040c4ec10a2bc06185f018302306142943830dc0a082f818500a060806428217c0414bcc103046060807828200f0a0857810325d040c000186 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b300 : Block (10^30) 19312864 19389374 683619214641260251 :=
  checkedBlock 128 19312864 0x6906082a81050ff040c4242822c1041c1e018616d06081541030f50608d981032940c0c780103172040c1e018508c0414064103181061476c1031cc0a08604185104040c85c10f073060867c10309b0a0844c58328a06082a81851a914080281030af040c42418207d040c26c182028040c2441070f5060814028f1ea0a0c03c10b10906086cc10304106081f41050050a080dc10309b0a081541031bd140808c10a1270a080f010b2ee04141f41051cc0a080b41851b8042811830301e04145a0105122041448830301e040c30c10302306083481050b9042808c5022f3040c1b82870c30a082bc58325d0a148ac1033ed0a0803c28319f0a0871c10a0820a080641860f0040c17c1032d00609a681822a3060873010325d0c0c21c18204b040c2081821311608b40103230040c9381050140a0c3481031c2040c0141031bd0608028103118040c2941050ff06389d810a3f2047915828319a040c05018306e04140a010331104146e050227106082f81031ae04141e010314f040c0dc182041040c794182032040c2a818301906281e018203c0608294183041040c000185 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b301 : Block (10^30) 19389374 19469264 678083773434489104 :=
  checkedBlock 128 19389374 0x32061406428208204140a0103005040c21c18214a040c49c1030ff0e088843032f806084b02821360a081e01820b406084101860370a080641051ae060c12c28215e040cf281030d7040c5641820be040c2941030ff14083ac10305a0608f641862a3040c08c18212204141b81030a0040cb042830410a08078283087060c0a0182451160828010e037040d0f4282019040c29450207d040c6a418214004143ac10301e0a340a018214506087bc3031f90a085a0105456041497410b0f00a087a828203c0614294182203042934c28220d040c4b018204106086e01051d6040c0dc1831c20e087082820140a0871c18206904143201822440a0824418232f040c16828229906143d410303c06082f828209b0a0803c18328f06082081051040434a7810328a0414a781031860414078107159042829428b08204141681031ae040c47410309114081e01070230414fc82822a8060823018203c0a082f8502064060812c182104040c5641052ee0c0830c1851ef04148ac1850ff041420818508206080642820e104144101820c30a083fc1031d60e0849c1822e4040c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b302 : Block (10^30) 19469264 19547504 672737800720379961 :=
  checkedBlock 128 19469264 0x18614080f028213b0a0c1a41031ea0a0821c2825500414a14103361060844c1030c806081b828213b0e0819010315e041407810300a0a0c58c10a00a06083ac282249041476c1820fa040c1901031a9041432058230206082f818502d060876c10306922081541030960609004185055040c0c818b0cd0a085c8105159060cdac18216d04140c82821a9060828010511304180a01822fd06088841030b906083ac1032ee061407818202306086181033160a0c3fc10b04606088201820410a082d010314f040cc301820e1063c2a81072440a0c80c1050d20a080a0282091060826c1032670a2c11810531b040c0c81820a00608064182032040c4ec1033fc06084881820a50a082bc10a154060839828200f0c081181030050a14d201820a50a085b4103046060835c182109041411818205f0e080f0103163040c61828214a0e081543820690a1407818200a0608334182041040c4c428220d04143201821041a08dac18252d042880c38214a040c1f410300a0608208182050140865430241a040c20810307d0c0c30c18236b040c3fc18217204144b010300f040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b303 : Block (10^30) 19547504 19615254 667743106611666285 :=
  checkedBlock 128 19547504 0x690a0826c1050640614230182069060894c10512c060c7bc18205a040c17c10301906380641031b30e080b410307d0a080b41030f006097ac1821f9040c8c028203206082941820d704143485030a00e081f418205a040c2301032c6040c74410532f0608514103014062c02828302306086f42833110608500283069040c1041820cd042830c182118040c0f030300a0a0c2e41071090a080a010a59b040ce103822c10a080f0103221040c46018209b0a0821c10508706089ec10300a06082a818225806140141820140c0c30c1830eb06083481030fa040c03c105037060874410328a06080501820690a08208283190041c050103055041475818200a06087e4182230040c348105082040c4c428318606081a418203c060dcfc1030281408564182118042826c1032f306144601031860414370105082040c2a81030f5041408c182005040c32018201406082582820910a0871c10502d14080f02830780a0c1f4103109060924810310e040c08c2830eb060876c1030c806080dc5020e6041449c28302306082e42830a50608320103096041412c10a0280608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b304 : Block (10^30) 19615254 19693764 662877742063239122 :=
  checkedBlock 128 19615254 0x168040c5c8103046042835c1030500644b9028231b060821c10322106081f41051ea160817c182082041817c10a04b0a08320103343040cc3028207d0a086041030aa0a08ba418228a0c0c0f010314f040c01418215e040c3ac1031fe1408514282168041438410508c0608c082820a50608078103235040c0502820960608064182181040c1181820be06096d05020fa06086682820820608320282037060853c1034a106084d81030b90c0ce601820be0608bf4282041040c91018215406080283821bd0614168105172040c91010300a043c85c1030dc0a084c41820d70a0c7e418212c040c4741031bd0a0823010a2a30c0c1902821ef060846010702d040c1181823610a080a010d005060c5f018510e0a081e03820be140843818246f06141041032f306083fc10315e14082f81820aa140817c1821c2041c62c1050460a0806418213b040c0641820fa040ce3810f1c2040c2441030aa0a081041821e0041c1401050f5040c03c18204b040c08c18215e04142a8103087040c71c18201406140f030305f0a0c14018209b06092981030aa040c21c10507d0608000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b305 : Block (10^30) 19693764 19773154 657302729439616204 :=
  checkedBlock 128 19693764 0x5060858c10309b061444c283131060842410505506081cc70314a0608014182055040c7a81822ee0608474182028040c3842831e50a0925c1030e606081042830c3040c924182041040c4ec18612704287a818203c14086b828212c06088fc1820910a0c0a01820f506082a810a0821c0c0f01051e0041590010a163040c30c28205f040c08c1821ef04142e4182078040c2bc28321c0a08154185014040c0a01050c3040c2bc18208c0a0c028183037040c5501820b906084881050aa040c1e01032c6040d374105087061846010a0eb040cc5828216d06085281032120e0c3d41050730608c0810327b041c3c0a820ff1e140142834ba060816850204b0e081f41030be06084102820af06085a06831f40a0c94c1050e10a0821c10320d14086b81030820428564103005060815410509606084b018208c06080f018221c0608f0018203706084c41033a20614014182230040c58c1031680a0826c28202d040c96018214f060875810519f04143fc185023041433450214004286e0103050040c16818a36b043cab428222b04281901820fa06084c428219f040c000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b306 : Block (10^30) 19773154 19845154 652443020236894235 :=
  checkedBlock 128 19773154 0x3160a081b81820dc0e084103020370a08078105028041426c10307d0608028103249042c20818214006092e818509b060860410504b0608140103276042849c10508c0608154182028040c1e01050370a0c1401822a80a084601822350a0835c1051f916086681050140a0c35c1031cc060810418219f06142081820370a087e41051540608924282028040cc9410a0d20608e10182041060844c10f1400a0816818208206083d4283041060c26c182019040c23028238e280852818239d06084b01064b004145c8103014040c0a01030d7040c0a01821bd0a08f8c1051590a080a0283096041458c10a10e06081cc18205a040c44c10316d060838410a07d06080641030b40614294186104041c25828318b0a0c35c1821db0428a781820730a086f41051f9060805010311d040c0141820370414e3818208c3c08aa02820cd0608b181831e0041c1a410503206183345020e60414690103136040c78018a032041411810301e0414910105087040c49c1820640a0c0a0105028060c30c6832490e0826c1030500c0830c1822a804141b8103050040c0a011715e040c000107 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b307 : Block (10^30) 19845154 19928094 647345367816129200 :=
  checkedBlock 128 19845154 0x1cc040c37010516d040ce4c186019041430c182118040c42428304606183fc182307040c24428214504142e41821130414474282055040c5641854a104144c418209b040c05018200a061441018208206081a41821e0060c7581030500614424283118060830c182195061453c18248d04146181820dc0a0821c282082040ca281051a9040c0781820280608604382131041633c282069040c30c18206e040c5dc10514006080782821810a0871c10b1f40e086f41820a0040c55010b15e040c10410b0a014080781820870608eec10a1fe06084ec182055040c3d4282037040c66828201906081a43030730e0830c10a2d006088481820140a08aa01820ff060834810a01904143341822da040c51410a01406080dc185078040c0c81830ff041480c1824b0040c6681031ae04141a470308c1e0841018212c06081f4185406040c21c10a573061415410a18b060812c18a00506085dc1032ee0a081905020aa06145a02821040e086041820b40c0c050283037040c0a058219f060834810302d040cc801821f906082441030690a0948c1030a5061c69010503c041c000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b308 : Block (10^30) 19928094 19999384 642238893682304055 :=
  checkedBlock 128 19928094 0x2306083841031c70e082e410316806184241820be040c2d01030aa0a0c2301031d1042826c1851ef0c0c6e028319506087e41030be0a082d018205f06082943031db0e086cc10508206141a4182131040c08c1821cc0a0c42410a0be0a084102821310608208105131040c1541821f4040c25818503704142301820af0a1874410314506080141030730608550103055041430c182172040c60410300a06144d81820370a081681050d704141903820a5060826c1050870a082802831b306285b41861e0040c4101031f4060c6cc10705a06084b0182168061415418200a040c2a828311d040c15418208c040c3d4103041060812c6831ae14085b4182145040cf0018508c060837028200506152e810320804145c810302d0e0c1f450205a04144c410343306142f81030230e0c9741820f00414c081050c80a0c01410303c061461818209b061812c28300a1e0a7ec28628f0a0c85c1821b3040c3701820c80a0823018229e0a0819018214f0a080f0103078040c5b410305506080c8103069041c0c81820d21408140283046060858c50207d04142302823070608000283 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b309 : Block (10^30) 19999384 20068744 637874810401501452 :=
  checkedBlock 128 19999384 0x19a0a0c1041833890608e88103131040c25818216d06081e010501404143ac2830aa061462c28205a040c2a81031180414028103064040cdac1050870e081cc1030b406085f01860f50a080b410308706082a8103078041421c10505506081181830550a0c5b41820d7040c21c18211d060ca003021270a0843810a11804144c41030f506180283031cc04141181031e00c0c5b42832300a085141820eb040c9ec282082040caf010308204140f0103096040c0641833f2140848818205a06089c418629e040c10410300a06083702820af06140b4103005060808c10711d0a080b4683055140936010a07d040c1a418201e04140a0105145040c3fc282136040c4d81071ae040c30c10303c0a0887028216d1a0829410301e06085a018200f0a0867c1032030a08b9010300f04144101821f9260833411e0c806084742821220414320103109040c3705021a906080dc1030cd06147f8105172040c2586830cd1a0c8481822210a0829410305f060830c10503c060825818604b061412c10f1720608424182091040c7301850280608244382078041c528105375042c000185 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b310 : Block (10^30) 20068744 20144264 633336294225940658 :=
  checkedBlock 128 20068744 0x104040c4601051e5040c44c1821e50c0c244182019040c9241850b9043406428201e04285b410a3e80a081401860870a0871c2833200a0c41018522b0a0c0dc10319006080dc182028040cf281056c7040c564502005041467c18200a040c37010500a040c07810332f040c258182069060821c10504106081f41051b30a081cc10308206081e018205a060888418238e04149b01832f8043401410305006080dc3820c80614a50103073040cab41820f0040c1041030f50614320303019040c1cc882181041421c1820d7040c3c01861f4061803c2822a304181543820aa04142a8283046040c2f810302304141e050216d1e081cc10506e0a081041820ff041c794282082160c2bc10a023060825810a1630614a3c18208c040c5dc10308c060821c18206e041412c2830b914083c01030eb040c014502019040d2483820820a08b7c18710e041c53c10f10416080c818208c0614c302821090a0830c10511d06087f8111023041c7302820c30608640105041040c50018b25d0a0807810304b040cb4018204606088705021c20a080282820e606094b4502023040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b311 : Block (10^30) 20144264 20219214 628489839581527780 :=
  checkedBlock 128 20144264 0x73040cd34186073040c0dc185023040c4ec18637a04280b410307d0e0851410301e1e082a828201406080a02851810608bf410318b0a08ac81030c8040c2f810509604144b0103172040c11810327104143701820732808140105078040c0641031d1061417c28504b160876c28341006150cc28205a041433410500f06081cc1060a50a081f42830a506081681030e6040c38410a33406080f018232006081541820fa040d6d01032ad040c6b82821bd06080a0103037040c1401820730a0812c10b1b8061837028303c0634e2418517c0a0c0281030230a0c4101821e006082081822e906082941031d60a0826c18201e04145dc105005060819010310404142302832c1040c078182050060880c185032040c12c1030fa060815428350f06144d8282041062c12c28513b0a0833428524e060833428205a04285a010502d04144101820910a0826c18a0320a082f81821bd140803c10a15406080b41820be040c0dc1030a5061430c10526706143201050500a147801053f7040dba83830461408dd41860af042c2081820aa0a081181820dc14086541851450414000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b312 : Block (10^30) 20219214 20288514 624018330537400119 :=
  checkedBlock 128 20219214 0xff0e088d42831a4060808c286005040c03c18209b040c25818206e0608014282410040c62c1050370a0846010b005040c104182050040c4101030dc04140c81030e104145001821220a082a818250f0608208103122041c8c0303087040c3d41820050428384282073040c7f818718b060811828302804142a8103221042835c2821090414154382172041c3e81030c3040c1f43825be040c3e81030460a0c834105019060812c10314006080141823ac0a0c0781050f5041402850208c0a0830c28205a040c208103069042c9ec182118040c87010708204445c81030280a0c758107177040c9605020320a086cc1820ff040c94c182078040c3d428309106087301032620434460103091040c12c18505f041499c382005040c07818205f06080781051fe04142a810508704147805021590a08050105389040c2d01860be0608564182104040c0c810a28a0e0c7f8103037040c2a82820c806081a418502804141401030e10414424182104040c1e01051d10414064182037040c4c4282181040c2945821900a0d23410501e060c4601820321608fc818205f0618000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b313 : Block (10^30) 20288514 20359504 619634222011451535 :=
  checkedBlock 128 20288514 0x190a0c2301820a50a08118283019042821c18205a040cce4103037060828010314a06142081070ff040c12c28207d040ca781820c8060811818230c060894c1820370c0c6a4185186040c258103046040c0a0105145040c0b45020f0040c12c2830f50e0825810301e060c0641032b20e0857828200a06083207020d70608078105023041421c2823b11e0c0782820c3140817c103168060871c18209104140c818209b0608ca81050eb0c0c5a018541f06082a810324e040c06410503c0608adc182221041460498216d04141a4282389040c3fc182055040c1b828204606082f8282140060806458203704142f81820a514084881031e5040c17c182131040c514182023040c0c818219a0644adc382041040c6b81860c806086f418501e060c15410306914083d410326c0608d3418203c040c1cc1030af06182f81030c3040c4747820c3040c014282140040c55010a717040cc581821040e084c418216d04142bc5021180428078103087040c30c18205f060c4101821f90a087e41050aa06085f028512c0a0810450204b040c5f018226206088d418205a040c000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b314 : Block (10^30) 20359504 20435734 615398905435999229 :=
  checkedBlock 128 20359504 0x56904141b88820460609004282087040c2e4182023041c9c42820c304140781820640614474182005040c1a41850ff041417c18229e040ca64126073140823010a037040c2d018516806087d018614a0a085a038201e0a082f82820c306084601051c7040c5dc182069061c58c182122041448810500f1a0c21c282078260cc30103591040c9242820eb0a0c1a4186384041417c10709b0a086b8103271040c2d01820eb060839810326c04144b01030b90a0c1181820550a0826c10510e14085f028311d06080b4103069060841010300504283e828203206141cc382046042cc441850af06141b810310404140b410342914084ec3034f10e080281030e1040c2587820460a0c8c018202816080b418200f042982418220d041420818526c060802818501e0a082081820370a086181050aa041c1041030ff06081cc1031590a08014283064060825850209b1408c801030dc041c26c10306e0614b7c382253040c820185005060821c10702806082581820ff0608028103028040c1a410501906185b41051b80608ed838205a06085dc182212060c4241051d60608000186 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b315 : Block (10^30) 20435734 20515884 610813722107052296 :=
  checkedBlock 128 20435734 0x16306082801031040428a3c3036db0614208105014040c21c10f0be0608564182389040c5dc18235704282941821bd04142d01820f506090181072b2040d824103050060802818516d06081cc1050be06082f82820af06085641030d20a086a41822f304145c83820e606082d05821130a08640183217040c30c18215904142e4185208040c640105032040c24410a0f5060803c1050780614a2818204b0a081cc10302d06380a0105014040c15428a2f806086a4282032040c7e41051c2060830c1821cc040c37010316d0414474282078040c65428310e14082a83830aa060caf0182037060837010300a041408c10322106083841030c80a0853c182091041c1b818203c067c67c1820c804145b41050be0a082e41820a50a0c0285021fe06090f4186208040c0641051270a082941030ff0a080f078302d040c61850202d0a08c802830ff040c98828200a0e084601852df060850010329e04143ac10319f0a091bc10500a060c19050211306142a83030dc040c014103172060855050205a061425828206e06142a82821f9060888410508c06080f01820c3061400010f (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b316 : Block (10^30) 20515884 20589424 606031014249556991 :=
  checkedBlock 128 20515884 0xaa04283702830a506142f818202d060839810302d04142081823110a083201050ff0a0c71c3820d7060c1a41820d7043c2f85020b9060812c1031cc0a080b418200f041c1e01850be06082bc183361040c5641822d0041480c11a0c814081a41820cd040c280282032060892478230c040c55010318b04145a028200a1e085501822ad060820810317c041430c1030870a08cd01030f0061c34810514504140b428246f040c15428205504142f81821360e08190182064060817c28202d04141e0182186060850018209606080dc2820c8040c154105221060803c285019061416810333e040c2a810f113040c6401822ad0e08078105064041456410300a06087082820690a0860410340b061443810a0be043426c10313106083d428311306081cc1051d6060825818203206086687820230a085a010a1e5041c53c2821540414f3c1030cd5e088201050a5040c5dc182131040c0f01850c3061448810a0050a0c5f01820ff061476c1050a006089c438213604144381032a3040c30c18218b040c30c1850410414140282014060c1cc1822ad061471c282109040c000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b317 : Block (10^30) 20589424 20660454 601933407954317975 :=
  checkedBlock 128 20589424 0x870a08be030321c042803c10735206142d01820be060819028226c06082a8282096060821c182244040c6041030dc062c3fc18214a040c0a0103104040c050103037041d48c182131260c01418212204141a41031e00a085b428205a040c30c1030eb060820810307804143981050af0a0c6901850a006081cc1820550414a781850b406080641820550a0c0a01823ac060812c28215e040c30c10514a0608ab41820f01c0c0c810328a040c2a81072c1040c2f82821a906082582831ae040caf0185073040cc085020c306081a41060410608280105140040c05010503c040c23010305a040d1d01031b8040c73010500a040c15428308206085b418214004140dc38311d06385f010a1fe040c7581030e1040c1401820eb06083701030d70a0cde818206e06185a02822801608118185168060810418205f04149602822f80a082301820be0a082f81820500608b2c1820d7040c9b01820e10a084741030320e080a01820af0a0815418a06e0608154185055040c2942821680a0c1e0103028040c1cc10f041060803c10503c16082442821fe040c67c1030dc0a08000186 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b318 : Block (10^30) 20660454 20740014 597841136497160647 :=
  checkedBlock 128 20660454 0x4106086e01072ee040c28010335704144101824560a08d8478216304282a818210906184ec10309b060873010a181040c05028228a060cf141823930a0c3705021cc06145b41820140414208103168041403c10a02d060814010f311040cce430234d040e29c18200f04140a01821090a087bc10a01e06141f4182168040c3ac28332a060887018e28f061420810312c040c6cc1030550a087d01050aa040cd9810317c040c2e41050050e081e010302d0414e4c1821fe040c30c10508206083ac50205f04145003820690a082d010300a040c3e810303204147bc3030370a0870818513b041452818704106085501030b404145281050cd04145c81822d00e08ec4283005040c26c182352041c3fc10307d0608654105145061833410303c0e081682820140a0814018200506082581032300c143981030a504140c81850af0a08398105172040c154107005060815410509b060819010a069040c168182019060862c3030cd06083e8103005047c0f02820c30a0832010301e040c21c10303c06082801823f20a080b4182078040c84810307306141181822670a08000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b319 : Block (10^30) 20740014 20803764 593358219452838713 :=
  checkedBlock 128 20740014 0x1680a083ac98233e04140a010308704142581851e006140f01850820608ba4182014040c6041031950a081043033520608c0828208c06080781851c2061456418502804143341030a50a0842458303c06141cc1820be040c668105078040c03c10341f06083d41051c70a0c2e410313b06080141070ff14085c81030aa0414168283069040c30c2850c3040c0a028208206081681822210608140105104040c15410305f0a0848810312704140501820ff06140281050ff041405018207d060826c10305a060876c18215e0c0c7bc103113060c3d41050370a087f810f01404286f410308206082d018210e06083e81820870a0891010308704140141851ea0a0c118105285040c0641850af040c3fc1821a9041423028215406081182821310a14668303041040c0501821040a081401820e60a0837028202306081a42830f00a0830c2820550a0c4601820870608ba41030780a0846050203c0c0853c185217040c1b81820c30a0876c28340106086681032e4040c21c10704606142d018201906082e410308206081f42820a5040c1681821ef060862c1030b90608000106 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b320 : Block (10^30) 20803764 20877234 589436695250814882 :=
  checkedBlock 128 20803764 0x12c060853c18210e04147e41050f006087bc1821c7040c0dc182087040c4d818218114082a810506e040c1cc1030be1408654182082041401410323f060812c1031771e084b01030c80a0c4601033cf04142082824a6060815450201e04151e410500f0a08140103005040c21c1820eb041421c1820ff040c1181820870a081e02850690c0c0b438232a040c49c28318606141e01821bd060805010316304150401820eb06140c81031cc041c1041030dc060843818202806083ac5020d7041416828230c140897428d1b8040c2581071720414c0810332f04142f8382046060864018202d0a0865410301e0e0815428206e04286b838327b041432028224406080502820fa060c5dc2821db0c0c16818d082061408c18211d041c0781820c306083ac1051e5060820810d145040c3ac88209b041414028217706080dc1030af0a0842410a1630a080781031ae040c30c1050d7060871c10300a060824428209b043c2bc282140061476c1032a80608294682041040cbe01822300a08ab41821810c0c02818214a060805018212c0608a2818201e0a085782821900a08000282 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b321 : Block (10^30) 20877234 20946534 585345773693518692 :=
  checkedBlock 128 20877234 0xfa040c410283050040c1f41070b40a081a42820411a0c2bc1820b90c0c3701822ad1408e6010503c040c53c1030b406083ac2850eb0c0c47418215e041407828309b040c0a01820191e086b8105023040c3e8182028060829428214a040c4383830af04143981851220a0862c1820e1041c0b41820b9041cc582821fe0a0830c186023041460428200a04140dc1031090a080501050dc040c140105046040c5b41131f40a083c0182221060820810a055040c9c428219f0428d701820690608334105258060820818201e0e083482821450a08e4c10703c06082f818200506085dc10534806081401820be0a086a4182127040c08c28216d041410428212c04145b41051860a084382821860e08ab428209b04281f428202d040c0b418206e040c8341051d60a082bc285163041462c18203c04141041070be140802818216306081181030dc04143841036cc060844c1821e0041435c10a0140a081cc182424040ca1410703206081cc2821a904280a02821310a08668283203040c4ec18200f04141041820c8040c4c410302306082941031220e081901820ff1408000303 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b322 : Block (10^30) 20946534 21017734 581615029157388456 :=
  checkedBlock 128 20946534 0x17c041499c10306e060897418243d0a0c500182014060823028209b060871c10b10e140810438221c040c5b410300506081b81030f0040c1f410306e06089d82820c80a081b818210406081a4502096040c6181030af040cc94182064040c0c8103091040c32028216d060814010a0640e0c28010501e060cc8010307304284b030215906082a810511d041473018216d06089c410508706083fc1030af06083ac2831c706083d410309106083e8103352041d46410315e06080a018209606089881820280a08c5818511806083fc2820730a1430c18219f04141f418211804285f010302304142a82820960a1426c1820aa041450070309b040c85c18213b040c5c81820ff0a080a01030b404141f41050aa0a0c12c183037040c26c50219a040c500105046040c62c10a0690a0852810300a0a0c0dc10a014060c7f828507d060812c2831400e090cc3020fa0c0c3201051c7040c9d81820b90a08424105019060c66810300f04151d018215906083fc1034d806082942820c8040c0641030500a081041820820428078103055040c1a4282046040c08c10502d0a08000303 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b323 : Block (10^30) 21017734 21095594 577564774738376031 :=
  checkedBlock 128 21017734 0x375040ca142820b4040c5141034240a0934c1820d2040c0a02835cd061c1f41820320c14ab41030c30a0858c1031630608078103226040c74428305a0a0850050336606081cc182023040cadc182154042c41010300504141b828208206081a428201e040c1181033b10428154186109040c49d7822cb04141a4182190040c0c828301e040c11818512c0a0c0f0283221040c3ac1820640a0c37010f271040c474282190040c0dc1050fa06086b8282230060849c28202804280c810302804141541030af14084b01050d70414ab428301e06292fc105069060825810504104746cd1820c8040c1f41030d2060882018501e06082081820550a083341052580608c1c182096040c4742851ef0a08230103019060c244502131041c24428211d041435c1870af040c014185217040c6e018201414080b4182258040cb681030c8040c47410320806084c4282262040c28028322b041c76c185104040c60410505a060866818202d063835c1052f30a081681030c3060c0781821c20a082f81822120a083ac1821450a0c1401820140a0832018204106081b81031d6040c000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b324 : Block (10^30) 21095594 21170734 573135037351508070 :=
  checkedBlock 128 21095594 0x7804285dc10503c063416818206e06145b4282019040c0f02823ac0a0830c1821e00414d5c105131061421c1050500a0820818201e0a082e42821a4040c3fc1030dc06082f828201e061466818202d1a081a410319f0a08488105659040c21c1820f0040c2081031cc040c2bc10a18606083fc182131040c3d41821bd0a0c12c1820be042c0141031cc0608438182069060806428305a0e086f42821a904144385020731e082f8105235040c1a43820f5040ca641820c304141f428e0fa040cb541050870a082d0106140040c12c103145060862c10303c060c2801820050a0806410328a2a085501821b30a0835c2830820a086903820d20a081545030b904145002821ea060802850222b060807810a07d04143fc2820c8040c1181035eb040cfc838206e06089881821a906080c810f1e00a0c5141031d606086a42821cc040c19010321c041408c10514f0a08b2c10315e0a080281820fa0a081181866d106086b810a055040c3ac2820e1041c12c18219004140641031040a080dc182082040c3841051ef060816810711804144c41030d206080dc1822580414000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b325 : Block (10^30) 21170734 21239584 569342215074240273 :=
  checkedBlock 128 21170734 0x5a043c8d41050dc060806428226c04148c0103096040c7301030a5040c4ec2821130a0c4881820780a142a8185168140825838204b0a082d0103154040c0f0105082043c0f01830e6060c5c81052c1040cb401820cd06085c81030d2041c370105064040c3d41032d506147441051f9060814010314504283701821a90a080dc1030500a0c78018204606081542820ff041421c18206e04142582831c2040c1a410309b160814010304104144d82822f3060812c1031bd0a08aa0105195040c61838214a1408578282055060866810300f040c41018202d060816810721c041421c1070f00614190182037060848810309b040c01418226c0c0ca2810302804281f41051860a088ac1820c3041437018506406086905020050a086f41032300a082d01820500a0821c182140042816810355f040c03c18503c041421c105082060835c18236604141f41052710e082941050a0060808c18203704140b4182087040c1041820b904143d4282078040c028103299040c21c182096040c2301030c80415220103087040c41028200f060847411d0ff060838410731b0608000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b326 : Block (10^30) 21239584 21310874 565630667329381639 :=
  checkedBlock 128 21239584 0x9b061507c28322106080a018d0a0040c280283064041458c1030ff0a084b0283050040cc3010315e040c5b410b0910e0cb401050be04280dc1030281a08dac18b00f0c0c0b43820280c0c4c41050f00a0820828205506087f818319f040c02838200f061433410526c06081901850b4060801418216d04140a028200506082083031db04141181823ac0a0849c182127041426c2820ff04145b41820a504143e8186032060835c1820050a0d11c1820c8040c89810512c040c55010300f0a0c53c28217c040c01410a3200a088d4182203040c7801820230a0885c10a07d0a08b401051d604146cc10301e0a0857828226c06083981851b80a083c01823a706080141052cb140802810a0e1040c10418205004283d410303c06080a01821310a085b41050b4061830c182041042c0a05820c306140a02871f9040c1e03820be0a0850018214014080c81820b9060817c1030d706080a010504b040c0281822df1c0821c1030d714080c8103221041ca505020780a082a83822a8060811818209b060830c1070e10608aa0105032040c97410318b06080f0103109040c000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b327 : Block (10^30) 21310874 21388634 561751177427050921 :=
  checkedBlock 128 21310874 0xe1040c26c1820c804146401030ff04144101853660a088342820140c0de7810301404144ec1051a406080a018200a06080a028312c062c07818210e061437018205a0608cd018211d14082a8285073040cc942821ea041c4ec1030500608208185334060806468201404280a01031e004145281050e1041c0781820aa06081043850b4040c4b010518b040c5a018204106083e81050c30414dc018206906082f8103082040c398105537040c05028305f06088c010536b0c0c08c1822e9042c08c182109043430c182028040c1f41030b406088d41820230a0c8e818214006080c81821db0a0803c1071b30608ac81051a404285a01050aa043c488103131040c0501821810e0828010541a040c01410301e06081401820690a08ba43830cd060880c103078061453c191104040c5501030960a0c2bc1033f7061972010309b040c44c18205504141901820780a08ab428202804281181030e1040c1042821ea040c0c8303046040c01410326206085a05021680a081b8282069060835c1032fd06082f8105005040cb2c18204b040c41018204606081181820410a08000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b328 : Block (10^30) 21388634 21467214 557433039143758994 :=
  checkedBlock 128 21388634 0x500a081f4182032043c12c28308726083fc28304116082801030730a0c3fc18507d041416868204b0a085781030d2040c1cc1051a40a08884282041040c2bc18211d040c01418224e043c0c8103514040c1cc28301e06143d418208c0c1834810300f040c07818208c0608c581851b806085a0185262060851418216d040c6b81820be0a08334182055040c46028205a06086e01820821e08dc0182267060885c103325140830c10a02306082e410301e060802818206914082bc2834dd061871c10a0ff0a082f828301404285783030d2040d0a410303706094dc10331b14086541050190a080c810d091040c1cc18212c040c5c8103064040c53c1050320a0871c1820aa041c46010335c041446010311d04141cc182c26040c6cc1050a006180641820410a0c93818201e06081a4182159042812c18200f041c24418203c040c03c1030d2060821c182019040c92428200a0a0c0641051b806081e01851d10608f8c10505a0a0808c38209b040cb9018507d0a0860410344c0a082441821f90c0c44c1850b90a0c3e818214f0a088fc1030a506083d41070b91608000103 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b329 : Block (10^30) 21467214 21548734 553358382739213174 :=
  checkedBlock 128 21467214 0xdc060847470200a0c0c33410528a0608bf4182127041c4101821680608334182055040c5a02820eb14080501050c8040c73010305a0a0c0781034d8040c230105262040c2581051090414294182064040c28010301904343341820ff040ca7828227606082bc1820be040ca2830318b040c25818216d060806428306e06082f82820870614280105177040cc581822260a085c8182014060826c1822f8040c564105082063c62c282064041c3ac1031a41a082a82821a40a0826c18201e043c5dc1070280a08244183384040c61810307d040c2441820a5040d09068205506085dc103384060867c18240b040c66828217706081b8103005042811828230706080a01031810a0c5c818616d06082a810b09b0c0c03c182023040ccd018606e060829418219f04145dc182195040c118182235220828010a07d060c1f41860e60a0c744103361060803c1031e00a08a7828203206084602820be060835c1820c304156081820dc0608654182064040cab41030ff060817c1051180a083c018600a0608b4018203706080f03030550a0cd34182136040cdd41070410608000283 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b330 : Block (10^30) 21548734 21630824 549143729623152336 :=
  checkedBlock 128 21548734 0x168062c3d418525d0a0c4b0182028060c384502235040c3981823200e082081820eb140878010f032043471c1031ae06085b428306e040c47410a0af0614c8010303c041438410518b06180281031040414078103028040c25818a25d041410438214a040c3fc103032060819018206e06085781852bc14081041821cc0c0c12c10503c060828018515906081b8183023041c6902821c20e081045020eb060c78028230c0a084602822e406086f43822210414014282069040c71c1825320414780103140040c460105181040c26c282159040c12c182005040c4ec28522b041c8ac18500504145f06820e606083c01821cc061416818203c06081a418224e040c1a41051c706088c01030c3040c384182023040cf5018d1090a083fc1071450608370103186040c5a01031ae040ca1410529906151441030140608064283276042876c10506906081a4105136060820828210906082a810303c0a144c41050730a0873010a1a4040c37010325d040c03c182172040c1f410304b060939c1031810a08d4810505f040c3fc1853480414028105168040c62c1030ff0608000105 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b331 : Block (10^30) 21630824 21701404 545443173018921602 :=
  checkedBlock 128 21630824 0x73140888410501416082a81820820a141a4182307040c23028203706080c81050dc040c550103019061c0b4182145040c3c02820551408a8c11415406080141820aa04140a01030af041c3fc182186040c94c10306952087441030910a0834810502304146902824420a080dc1851a4040cadc10324906081041050f50a085b41031130a084741032031e08bf410320306081a41050f506141f42830a006082a83821b30608cd01031f4040cbcc1052490608ac81050e604282301030c8040c2f8105032040c6681051b3040c76c58205504341901826310a08898105082040c25828303c040c6e0103041040c23018620d0a080c82831c7040c1b818200f14081cc10302306081183030eb0414564182032040c08c105122140943c182091041c71c182078041415410a38906083fc10510e06181a42850d20450078105122041424428301406084885020eb060819010328a041411828306904280b41910ff04141041822300a0c2f810304b040c0642820280414528103069040c1a4183005040c8841820eb0e0c37018203c06082a81820a00a086681820fa0608000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b332 : Block (10^30) 21701404 21783254 541318185554647008 :=
  checkedBlock 128 21701404 0x122040c1901030f0040ce9c2832080a082e42821cc0414078283109041858c182005040c20818212706082f810301e042c46010d19504143701820190a084c41050dc1e081f418509b040c05028224e060882028205a061430c18d3ac061426c1030b40a1444c185294040c1a41030230a083e8103028040c5a01050ff04143e818203c06083341820ff041402828204b061415410518106086cc1033d40a080c8182041060802810317204147e41032210a0851410344c0a083fc18200a040c12c1030050a083e8103005040c2d018214506080502851c7040c26c282096041461830307d0c0ca501820ff06081181030eb040c3e818605f06080a0105221040c4b018201e0608384182028041430c1032e9060867c10335206140781821ae060864050212c0634dfc2823e8040c21c2831cc0a088fc1820460c0c9ec10518b0a0815410317c0a0c5a0182041060889810a082040c938103406040c2801030320429338103131040c12c1824f6040ccbc1033f20608c801820500a086681821a906142e41031c7060814010a2940a0c7082830f50a0c10418200f0428000182 (by decide +kernel)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem b333 : Block (10^30) 21783254 21826615 344951487626436034 :=
  checkedBlock 82 21783254 0xb90a0c1a418206e040c3fc107032062c4d8282163062c06410317214080c81823110a0891010330c040c4b01030690a0c01428212c040d90010320d040c0a05030e106081401050dc040c5141050ff06080641032670a080f0103028040c3701050e6040c1b81050050a143ac1820f5040c2a818203206081e028204b16087f8103136040c1e01050230a2918028202806082301820c306147941051a90a082081030e60e0caa01030c8043442428306e06081683833610a081a4105082060841018312206180dc2820dc041405010a18b042835c282041040c0141820dc040ce6010a140220c3d41031c706180b410309b0a0c3201030a0041c58c10315414084c428206e0a0c000103 (by decide +kernel)


theorem assembled : OMA.R_oeis_a316189_R1.H1 :=
  finish (join (join (join (join (join (join (join (join (join b0 b1) (join b2 b3)) (join (join b4 b5) (join b6 b7))) (join (join (join b8 b9) (join b10 b11)) (join (join b12 b13) (join b14 b15)))) (join (join (join (join b16 b17) (join b18 b19)) (join (join b20 b21) (join b22 b23))) (join (join (join b24 b25) (join b26 b27)) (join (join b28 b29) (join b30 b31))))) (join (join (join (join (join b32 b33) (join b34 b35)) (join (join b36 b37) (join b38 b39))) (join (join (join b40 b41) (join b42 b43)) (join (join b44 b45) (join b46 b47)))) (join (join (join (join b48 b49) (join b50 b51)) (join (join b52 b53) (join b54 b55))) (join (join (join b56 b57) (join b58 b59)) (join (join b60 b61) (join b62 b63)))))) (join (join (join (join (join (join b64 b65) (join b66 b67)) (join (join b68 b69) (join b70 b71))) (join (join (join b72 b73) (join b74 b75)) (join (join b76 b77) (join b78 b79)))) (join (join (join (join b80 b81) (join b82 b83)) (join (join b84 b85) (join b86 b87))) (join (join (join b88 b89) (join b90 b91)) (join (join b92 b93) (join b94 b95))))) (join (join (join (join (join b96 b97) (join b98 b99)) (join (join b100 b101) (join b102 b103))) (join (join (join b104 b105) (join b106 b107)) (join (join b108 b109) (join b110 b111)))) (join (join (join (join b112 b113) (join b114 b115)) (join (join b116 b117) (join b118 b119))) (join (join (join b120 b121) (join b122 b123)) (join (join b124 b125) (join b126 b127))))))) (join (join (join (join (join (join (join b128 b129) (join b130 b131)) (join (join b132 b133) (join b134 b135))) (join (join (join b136 b137) (join b138 b139)) (join (join b140 b141) (join b142 b143)))) (join (join (join (join b144 b145) (join b146 b147)) (join (join b148 b149) (join b150 b151))) (join (join (join b152 b153) (join b154 b155)) (join (join b156 b157) (join b158 b159))))) (join (join (join (join (join b160 b161) (join b162 b163)) (join (join b164 b165) (join b166 b167))) (join (join (join b168 b169) (join b170 b171)) (join (join b172 b173) (join b174 b175)))) (join (join (join (join b176 b177) (join b178 b179)) (join (join b180 b181) (join b182 b183))) (join (join (join b184 b185) (join b186 b187)) (join (join b188 b189) (join b190 b191)))))) (join (join (join (join (join (join b192 b193) (join b194 b195)) (join (join b196 b197) (join b198 b199))) (join (join (join b200 b201) (join b202 b203)) (join (join b204 b205) (join b206 b207)))) (join (join (join (join b208 b209) (join b210 b211)) (join (join b212 b213) (join b214 b215))) (join (join (join b216 b217) (join b218 b219)) (join (join b220 b221) (join b222 b223))))) (join (join (join (join (join b224 b225) (join b226 b227)) (join (join b228 b229) (join b230 b231))) (join (join (join b232 b233) (join b234 b235)) (join (join b236 b237) (join b238 b239)))) (join (join (join (join b240 b241) (join b242 b243)) (join (join b244 b245) (join b246 b247))) (join (join (join b248 b249) (join b250 b251)) (join (join b252 b253) (join b254 b255)))))))) (join (join (join (join (join (join (join b256 b257) (join b258 b259)) (join (join b260 b261) (join b262 b263))) (join (join (join b264 b265) (join b266 b267)) (join (join b268 b269) (join b270 b271)))) (join (join (join (join b272 b273) (join b274 b275)) (join (join b276 b277) (join b278 b279))) (join (join (join b280 b281) (join b282 b283)) (join (join b284 b285) (join b286 b287))))) (join (join (join (join (join b288 b289) (join b290 b291)) (join (join b292 b293) (join b294 b295))) (join (join (join b296 b297) (join b298 b299)) (join (join b300 b301) (join b302 b303)))) (join (join (join (join b304 b305) (join b306 b307)) (join (join b308 b309) (join b310 b311))) (join (join (join b312 b313) (join b314 b315)) (join (join b316 b317) (join b318 b319)))))) (join (join (join (join b320 b321) (join b322 b323)) (join (join b324 b325) (join b326 b327))) (join (join (join b328 b329) (join b330 b331)) (join b332 b333))))) (by decide +kernel)

end A316189Data


theorem OMA.solution : OMA.R_oeis_a316189_R1.H1 := A316189Data.assembled
