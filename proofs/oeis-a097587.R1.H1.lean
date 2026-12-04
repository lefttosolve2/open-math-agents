import OMAReductions.R_oeis_a097587_R1

-- Step oeis-a097587.R1.H1: hypothesis H1 of reduction oeis-a097587.R1
-- Credit: @brennanmceachran
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 50 → ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (n - 1) ∧ (primorial (Nat.nth Nat.Prime (n - 1)) + m).Prime





-- The finite range of the Fortunate-number conjecture recorded in OEIS A097587.
-- @jarrettbranch formalized the statement. @goldjoshua81-dev supplied the reduction and finite computation.
namespace OMA.S_oeis_a097587

private def expBits : List Bool → ℕ
  | [] => 0
  | b :: bs => expBits bs * 2 + if b then 1 else 0

private def powBits (n g : ℕ) : List Bool → ℕ
  | [] => 1
  | b :: bs => (((powBits n g bs)^2) * if b then g else 1) % n

private theorem powBits_cast (n g : ℕ) (bs : List Bool) :
    (powBits n g bs : ZMod n) = (g : ZMod n)^(expBits bs) := by
  induction bs with
  | nil => simp [powBits, expBits]
  | cons b bs ih =>
    cases b <;> simp [powBits, expBits, ZMod.natCast_mod, pow_add, pow_mul, ih]

private def exponentBits (e : ℕ) : List Bool :=
  (List.range (e.log2 + 1)).map (Nat.testBit e)

private def powCheck (p g e : ℕ) (want : Bool) : Bool :=
  let bs := exponentBits e
  decide (expBits bs = e) && (decide ((powBits p g bs : ZMod p) = 1) == want)

private def knownFactors : List (ℕ × ℕ) → Prop
  | [] => True
  | z :: zs => Nat.Prime z.1 ∧ knownFactors zs

private def factorValue (zs : List (ℕ × ℕ)) : ℕ :=
  (zs.map fun z => z.1 ^ z.2).prod

private theorem divisor_factor {q : ℕ} (hq : q.Prime) (zs : List (ℕ × ℕ))
    (hp : knownFactors zs) (hd : q ∣ factorValue zs) : ∃ z ∈ zs, q = z.1 := by
  induction zs with
  | nil =>
    have h : q ∣ 1 := by simpa [factorValue] using hd
    exact (hq.not_dvd_one h).elim
  | cons z zs ih =>
    change z.1.Prime ∧ knownFactors zs at hp
    change q ∣ z.1 ^ z.2 * factorValue zs at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact ⟨z, by simp, (Nat.prime_dvd_prime_iff_eq hq hp.1).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨a,ha,eq⟩ := ih hp.2 h
      exact ⟨a, by simp [ha], eq⟩

private theorem lucasCert (p g : ℕ) (zs : List (ℕ × ℕ))
    (hp : knownFactors zs) (hv : factorValue zs = p-1)
    (hf : powCheck p g (p-1) true = true)
    (hd : zs.all (fun z => powCheck p g ((p-1)/z.1) false) = true) : p.Prime := by
  apply lucas_primality _ (g : ZMod p)
  · have h : expBits (exponentBits (p-1)) = p-1 ∧
        (powBits p g (exponentBits (p-1)) : ZMod p) = 1 := by simpa [powCheck] using hf
    rw [← h.1, ← powBits_cast, h.2]
  · intro q hq hdiv
    obtain ⟨z, hz, rfl⟩ := divisor_factor hq zs hp (hv.symm ▸ hdiv)
    have hc := List.all_eq_true.mp hd z hz
    let e := (p-1)/z.1
    have h : expBits (exponentBits e) = e ∧
        (powBits p g (exponentBits e) : ZMod p) ≠ 1 := by simpa [powCheck, e] using hc
    change (g : ZMod p)^e ≠ 1
    rw [← h.1, ← powBits_cast]
    exact h.2



private theorem pc_2 : Nat.Prime 2 := by norm_num

private theorem pc_3 : Nat.Prime 3 := by norm_num

private theorem pc_5 : Nat.Prime 5 := by norm_num

private theorem pc_7 : Nat.Prime 7 := by norm_num

private theorem pc_11 : Nat.Prime 11 := by norm_num

private theorem pc_13 : Nat.Prime 13 := by norm_num

private theorem pc_17 : Nat.Prime 17 := by norm_num

private theorem pc_19 : Nat.Prime 19 := by norm_num

private theorem pc_23 : Nat.Prime 23 := by norm_num

private theorem pc_29 : Nat.Prime 29 := by norm_num

private theorem pc_31 : Nat.Prime 31 := by norm_num

private theorem pc_37 : Nat.Prime 37 := by norm_num

private theorem pc_41 : Nat.Prime 41 := by norm_num

private theorem pc_43 : Nat.Prime 43 := by norm_num

private theorem pc_47 : Nat.Prime 47 := by norm_num

private theorem pc_53 : Nat.Prime 53 := by norm_num

private theorem pc_59 : Nat.Prime 59 := by norm_num

private theorem pc_61 : Nat.Prime 61 := by norm_num

private theorem pc_67 : Nat.Prime 67 := by norm_num

private theorem pc_71 : Nat.Prime 71 := by norm_num

private theorem pc_73 : Nat.Prime 73 := by norm_num

private theorem pc_79 : Nat.Prime 79 := by norm_num

private theorem pc_83 : Nat.Prime 83 := by norm_num

private theorem pc_89 : Nat.Prime 89 := by norm_num

private theorem pc_97 : Nat.Prime 97 := by norm_num

private theorem pc_101 : Nat.Prime 101 := by norm_num

private theorem pc_103 : Nat.Prime 103 := by norm_num

private theorem pc_107 : Nat.Prime 107 := by norm_num

private theorem pc_109 : Nat.Prime 109 := by norm_num

private theorem pc_113 : Nat.Prime 113 := by norm_num

private theorem pc_127 : Nat.Prime 127 := by norm_num

private theorem pc_131 : Nat.Prime 131 := by norm_num

private theorem pc_137 : Nat.Prime 137 := by norm_num

private theorem pc_139 : Nat.Prime 139 := by norm_num

private theorem pc_149 : Nat.Prime 149 := by norm_num

private theorem pc_151 : Nat.Prime 151 := by norm_num

private theorem pc_157 : Nat.Prime 157 := by norm_num

private theorem pc_163 : Nat.Prime 163 := by norm_num

private theorem pc_167 : Nat.Prime 167 := by norm_num

private theorem pc_173 : Nat.Prime 173 := by norm_num

private theorem pc_179 : Nat.Prime 179 := by norm_num

private theorem pc_181 : Nat.Prime 181 := by norm_num

private theorem pc_191 : Nat.Prime 191 := by norm_num

private theorem pc_193 : Nat.Prime 193 := by norm_num

private theorem pc_197 : Nat.Prime 197 := by norm_num

private theorem pc_199 : Nat.Prime 199 := by norm_num

private theorem pc_211 : Nat.Prime 211 := by norm_num

private theorem pc_223 : Nat.Prime 223 := by norm_num

private theorem pc_227 : Nat.Prime 227 := by norm_num

private theorem pc_229 : Nat.Prime 229 := by norm_num

private theorem pc_233 : Nat.Prime 233 := by norm_num

private theorem pc_239 : Nat.Prime 239 := by norm_num

private theorem pc_241 : Nat.Prime 241 := by norm_num

private theorem pc_251 : Nat.Prime 251 := by norm_num

private theorem pc_257 : Nat.Prime 257 := by norm_num

private theorem pc_263 : Nat.Prime 263 := by norm_num

private theorem pc_271 : Nat.Prime 271 := by norm_num

private theorem pc_281 : Nat.Prime 281 := by norm_num

private theorem pc_293 : Nat.Prime 293 := by norm_num

private theorem pc_307 : Nat.Prime 307 := by norm_num

private theorem pc_311 : Nat.Prime 311 := by norm_num

private theorem pc_317 : Nat.Prime 317 := by norm_num

private theorem pc_331 : Nat.Prime 331 := by norm_num

private theorem pc_347 : Nat.Prime 347 := by norm_num

private theorem pc_349 : Nat.Prime 349 := by norm_num

private theorem pc_367 : Nat.Prime 367 := by norm_num

private theorem pc_373 : Nat.Prime 373 := by norm_num

private theorem pc_379 : Nat.Prime 379 := by norm_num

private theorem pc_383 : Nat.Prime 383 := by norm_num

private theorem pc_389 : Nat.Prime 389 := by norm_num

private theorem pc_401 : Nat.Prime 401 := by norm_num

private theorem pc_409 : Nat.Prime 409 := by norm_num

private theorem pc_419 : Nat.Prime 419 := by norm_num

private theorem pc_433 : Nat.Prime 433 := by norm_num

private theorem pc_439 : Nat.Prime 439 := by norm_num

private theorem pc_443 : Nat.Prime 443 := by norm_num

private theorem pc_449 : Nat.Prime 449 := by norm_num

private theorem pc_457 : Nat.Prime 457 := by norm_num

private theorem pc_461 : Nat.Prime 461 := by norm_num

private theorem pc_463 : Nat.Prime 463 := by norm_num

private theorem pc_467 : Nat.Prime 467 := by norm_num

private theorem pc_479 : Nat.Prime 479 := by norm_num

private theorem pc_499 : Nat.Prime 499 := by norm_num

private theorem pc_541 : Nat.Prime 541 := by norm_num

private theorem pc_557 : Nat.Prime 557 := by norm_num

private theorem pc_571 : Nat.Prime 571 := by norm_num

private theorem pc_577 : Nat.Prime 577 := by norm_num

private theorem pc_599 : Nat.Prime 599 := by norm_num

private theorem pc_601 : Nat.Prime 601 := by norm_num

private theorem pc_607 : Nat.Prime 607 := by norm_num

private theorem pc_613 : Nat.Prime 613 := by norm_num

private theorem pc_617 : Nat.Prime 617 := by norm_num

private theorem pc_631 : Nat.Prime 631 := by norm_num

private theorem pc_643 : Nat.Prime 643 := by norm_num

private theorem pc_647 : Nat.Prime 647 := by norm_num

private theorem pc_661 : Nat.Prime 661 := by norm_num

private theorem pc_677 : Nat.Prime 677 := by norm_num

private theorem pc_683 : Nat.Prime 683 := by norm_num

private theorem pc_701 : Nat.Prime 701 := by norm_num

private theorem pc_709 : Nat.Prime 709 := by norm_num

private theorem pc_719 : Nat.Prime 719 := by norm_num

private theorem pc_727 : Nat.Prime 727 := by norm_num

private theorem pc_739 : Nat.Prime 739 := by norm_num

private theorem pc_757 : Nat.Prime 757 := by norm_num

private theorem pc_769 : Nat.Prime 769 := by norm_num

private theorem pc_797 : Nat.Prime 797 := by norm_num

private theorem pc_811 : Nat.Prime 811 := by norm_num

private theorem pc_821 : Nat.Prime 821 := by norm_num

private theorem pc_823 : Nat.Prime 823 := by norm_num

private theorem pc_827 : Nat.Prime 827 := by norm_num

private theorem pc_839 : Nat.Prime 839 := by norm_num

private theorem pc_883 : Nat.Prime 883 := by norm_num

private theorem pc_887 : Nat.Prime 887 := by norm_num

private theorem pc_911 : Nat.Prime 911 := by norm_num

private theorem pc_937 : Nat.Prime 937 := by norm_num

private theorem pc_941 : Nat.Prime 941 := by norm_num

private theorem pc_997 : Nat.Prime 997 := by norm_num

private theorem pc_1009 : Nat.Prime 1009 := by norm_num

private theorem pc_1033 : Nat.Prime 1033 := by norm_num

private theorem pc_1039 : Nat.Prime 1039 := by norm_num

private theorem pc_1091 : Nat.Prime 1091 := by norm_num

private theorem pc_1103 : Nat.Prime 1103 := by norm_num

private theorem pc_1123 : Nat.Prime 1123 := by norm_num

private theorem pc_1151 : Nat.Prime 1151 := by norm_num

private theorem pc_1181 : Nat.Prime 1181 := by norm_num

private theorem pc_1187 : Nat.Prime 1187 := by norm_num

private theorem pc_1223 : Nat.Prime 1223 := by norm_num

private theorem pc_1229 : Nat.Prime 1229 := by norm_num

private theorem pc_1231 : Nat.Prime 1231 := by norm_num

private theorem pc_1237 : Nat.Prime 1237 := by norm_num

private theorem pc_1283 : Nat.Prime 1283 := by norm_num

private theorem pc_1289 : Nat.Prime 1289 := by norm_num

private theorem pc_1327 : Nat.Prime 1327 := by norm_num

private theorem pc_1373 : Nat.Prime 1373 := by norm_num

private theorem pc_1447 : Nat.Prime 1447 := by norm_num

private theorem pc_1459 : Nat.Prime 1459 := by norm_num

private theorem pc_1487 : Nat.Prime 1487 := by norm_num

private theorem pc_1493 : Nat.Prime 1493 := by norm_num

private theorem pc_1523 : Nat.Prime 1523 := by norm_num

private theorem pc_1531 : Nat.Prime 1531 := by norm_num

private theorem pc_1553 : Nat.Prime 1553 := by norm_num

private theorem pc_1571 : Nat.Prime 1571 := by norm_num

private theorem pc_1583 : Nat.Prime 1583 := by norm_num

private theorem pc_1601 : Nat.Prime 1601 := by norm_num

private theorem pc_1613 : Nat.Prime 1613 := by norm_num

private theorem pc_1619 : Nat.Prime 1619 := by norm_num

private theorem pc_1747 : Nat.Prime 1747 := by norm_num

private theorem pc_1777 : Nat.Prime 1777 := by norm_num

private theorem pc_1801 : Nat.Prime 1801 := by norm_num

private theorem pc_1931 : Nat.Prime 1931 := by norm_num

private theorem pc_1951 : Nat.Prime 1951 := by norm_num

private theorem pc_1973 : Nat.Prime 1973 := by norm_num

private theorem pc_1987 : Nat.Prime 1987 := by norm_num

private theorem pc_2029 : Nat.Prime 2029 := by norm_num

private theorem pc_2083 : Nat.Prime 2083 := by norm_num

private theorem pc_2087 : Nat.Prime 2087 := by norm_num

private theorem pc_2131 : Nat.Prime 2131 := by norm_num

private theorem pc_2143 : Nat.Prime 2143 := by norm_num

private theorem pc_2179 : Nat.Prime 2179 := by norm_num

private theorem pc_2207 : Nat.Prime 2207 := by norm_num

private theorem pc_2221 : Nat.Prime 2221 := by norm_num

private theorem pc_2243 : Nat.Prime 2243 := by norm_num

private theorem pc_2297 : Nat.Prime 2297 := by norm_num

private theorem pc_2333 : Nat.Prime 2333 := by norm_num

private theorem pc_2659 : Nat.Prime 2659 := by norm_num

private theorem pc_2677 : Nat.Prime 2677 := by norm_num

private theorem pc_2711 : Nat.Prime 2711 := by norm_num

private theorem pc_2741 : Nat.Prime 2741 := by norm_num

private theorem pc_2749 : Nat.Prime 2749 := by norm_num

private theorem pc_2801 : Nat.Prime 2801 := by norm_num

private theorem pc_2851 : Nat.Prime 2851 := by norm_num

private theorem pc_2927 : Nat.Prime 2927 := by norm_num

private theorem pc_3083 : Nat.Prime 3083 := by norm_num

private theorem pc_3089 : Nat.Prime 3089 := by norm_num

private theorem pc_3319 : Nat.Prime 3319 := by norm_num

private theorem pc_3347 : Nat.Prime 3347 := by norm_num

private theorem pc_3359 : Nat.Prime 3359 := by norm_num

private theorem pc_3373 : Nat.Prime 3373 := by norm_num

private theorem pc_3449 : Nat.Prime 3449 := by norm_num

private theorem pc_3469 : Nat.Prime 3469 := by norm_num

private theorem pc_3511 : Nat.Prime 3511 := by norm_num

private theorem pc_3547 : Nat.Prime 3547 := by norm_num

private theorem pc_3571 : Nat.Prime 3571 := by norm_num

private theorem pc_3613 : Nat.Prime 3613 := by norm_num

private theorem pc_3643 : Nat.Prime 3643 := by norm_num

private theorem pc_3671 : Nat.Prime 3671 := by norm_num

private theorem pc_3767 : Nat.Prime 3767 := by norm_num

private theorem pc_3821 : Nat.Prime 3821 := by norm_num

private theorem pc_3863 : Nat.Prime 3863 := by norm_num

private theorem pc_3943 : Nat.Prime 3943 := by norm_num

private theorem pc_4027 : Nat.Prime 4027 := by norm_num

private theorem pc_4073 : Nat.Prime 4073 := by norm_num

private theorem pc_4093 : Nat.Prime 4093 := by norm_num

private theorem pc_4211 : Nat.Prime 4211 := by norm_num

private theorem pc_4253 : Nat.Prime 4253 := by norm_num

private theorem pc_4483 : Nat.Prime 4483 := by norm_num

private theorem pc_4507 : Nat.Prime 4507 := by norm_num

private theorem pc_4663 : Nat.Prime 4663 := by norm_num

private theorem pc_4793 : Nat.Prime 4793 := by norm_num

private theorem pc_4799 : Nat.Prime 4799 := by norm_num

private theorem pc_4951 : Nat.Prime 4951 := by norm_num

set_option maxRecDepth 4096 in
private theorem pc_5171 : Nat.Prime 5171 :=
  lucasCert 5171 2 [(2,1),(5,1),(11,1),(47,1)] ⟨pc_2,pc_5,pc_11,pc_47,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_5297 : Nat.Prime 5297 :=
  lucasCert 5297 3 [(2,4),(331,1)] ⟨pc_2,pc_331,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_5503 : Nat.Prime 5503 :=
  lucasCert 5503 3 [(2,1),(3,1),(7,1),(131,1)] ⟨pc_2,pc_3,pc_7,pc_131,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_5573 : Nat.Prime 5573 :=
  lucasCert 5573 2 [(2,2),(7,1),(199,1)] ⟨pc_2,pc_7,pc_199,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_6043 : Nat.Prime 6043 :=
  lucasCert 6043 5 [(2,1),(3,1),(19,1),(53,1)] ⟨pc_2,pc_3,pc_19,pc_53,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_6311 : Nat.Prime 6311 :=
  lucasCert 6311 7 [(2,1),(5,1),(631,1)] ⟨pc_2,pc_5,pc_631,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_6547 : Nat.Prime 6547 :=
  lucasCert 6547 2 [(2,1),(3,1),(1091,1)] ⟨pc_2,pc_3,pc_1091,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_6719 : Nat.Prime 6719 :=
  lucasCert 6719 11 [(2,1),(3359,1)] ⟨pc_2,pc_3359,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_6871 : Nat.Prime 6871 :=
  lucasCert 6871 3 [(2,1),(3,1),(5,1),(229,1)] ⟨pc_2,pc_3,pc_5,pc_229,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_6899 : Nat.Prime 6899 :=
  lucasCert 6899 2 [(2,1),(3449,1)] ⟨pc_2,pc_3449,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_7603 : Nat.Prime 7603 :=
  lucasCert 7603 2 [(2,1),(3,1),(7,1),(181,1)] ⟨pc_2,pc_3,pc_7,pc_181,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_7901 : Nat.Prime 7901 :=
  lucasCert 7901 2 [(2,2),(5,2),(79,1)] ⟨pc_2,pc_5,pc_79,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_8117 : Nat.Prime 8117 :=
  lucasCert 8117 2 [(2,2),(2029,1)] ⟨pc_2,pc_2029,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_8147 : Nat.Prime 8147 :=
  lucasCert 8147 2 [(2,1),(4073,1)] ⟨pc_2,pc_4073,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_8263 : Nat.Prime 8263 :=
  lucasCert 8263 3 [(2,1),(3,5),(17,1)] ⟨pc_2,pc_3,pc_17,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_8269 : Nat.Prime 8269 :=
  lucasCert 8269 2 [(2,2),(3,1),(13,1),(53,1)] ⟨pc_2,pc_3,pc_13,pc_53,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_8387 : Nat.Prime 8387 :=
  lucasCert 8387 2 [(2,1),(7,1),(599,1)] ⟨pc_2,pc_7,pc_599,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_8923 : Nat.Prime 8923 :=
  lucasCert 8923 2 [(2,1),(3,1),(1487,1)] ⟨pc_2,pc_3,pc_1487,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_8929 : Nat.Prime 8929 :=
  lucasCert 8929 11 [(2,5),(3,2),(31,1)] ⟨pc_2,pc_3,pc_31,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_8951 : Nat.Prime 8951 :=
  lucasCert 8951 13 [(2,1),(5,2),(179,1)] ⟨pc_2,pc_5,pc_179,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_8999 : Nat.Prime 8999 :=
  lucasCert 8999 7 [(2,1),(11,1),(409,1)] ⟨pc_2,pc_11,pc_409,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_9029 : Nat.Prime 9029 :=
  lucasCert 9029 2 [(2,2),(37,1),(61,1)] ⟨pc_2,pc_37,pc_61,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_9661 : Nat.Prime 9661 :=
  lucasCert 9661 2 [(2,2),(3,1),(5,1),(7,1),(23,1)] ⟨pc_2,pc_3,pc_5,pc_7,pc_23,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_9871 : Nat.Prime 9871 :=
  lucasCert 9871 3 [(2,1),(3,1),(5,1),(7,1),(47,1)] ⟨pc_2,pc_3,pc_5,pc_7,pc_47,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_9923 : Nat.Prime 9923 :=
  lucasCert 9923 2 [(2,1),(11,2),(41,1)] ⟨pc_2,pc_11,pc_41,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_10067 : Nat.Prime 10067 :=
  lucasCert 10067 2 [(2,1),(7,1),(719,1)] ⟨pc_2,pc_7,pc_719,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_10789 : Nat.Prime 10789 :=
  lucasCert 10789 2 [(2,2),(3,1),(29,1),(31,1)] ⟨pc_2,pc_3,pc_29,pc_31,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_11059 : Nat.Prime 11059 :=
  lucasCert 11059 10 [(2,1),(3,1),(19,1),(97,1)] ⟨pc_2,pc_3,pc_19,pc_97,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_11087 : Nat.Prime 11087 :=
  lucasCert 11087 5 [(2,1),(23,1),(241,1)] ⟨pc_2,pc_23,pc_241,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_11251 : Nat.Prime 11251 :=
  lucasCert 11251 13 [(2,1),(3,2),(5,4)] ⟨pc_2,pc_3,pc_5,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_11369 : Nat.Prime 11369 :=
  lucasCert 11369 3 [(2,3),(7,2),(29,1)] ⟨pc_2,pc_7,pc_29,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_11903 : Nat.Prime 11903 :=
  lucasCert 11903 5 [(2,1),(11,1),(541,1)] ⟨pc_2,pc_11,pc_541,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_12049 : Nat.Prime 12049 :=
  lucasCert 12049 13 [(2,4),(3,1),(251,1)] ⟨pc_2,pc_3,pc_251,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_12601 : Nat.Prime 12601 :=
  lucasCert 12601 11 [(2,3),(3,2),(5,2),(7,1)] ⟨pc_2,pc_3,pc_5,pc_7,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_12703 : Nat.Prime 12703 :=
  lucasCert 12703 3 [(2,1),(3,1),(29,1),(73,1)] ⟨pc_2,pc_3,pc_29,pc_73,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_13241 : Nat.Prime 13241 :=
  lucasCert 13241 3 [(2,3),(5,1),(331,1)] ⟨pc_2,pc_5,pc_331,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_13627 : Nat.Prime 13627 :=
  lucasCert 13627 2 [(2,1),(3,2),(757,1)] ⟨pc_2,pc_3,pc_757,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_13877 : Nat.Prime 13877 :=
  lucasCert 13877 2 [(2,2),(3469,1)] ⟨pc_2,pc_3469,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_14327 : Nat.Prime 14327 :=
  lucasCert 14327 5 [(2,1),(13,1),(19,1),(29,1)] ⟨pc_2,pc_13,pc_19,pc_29,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_14479 : Nat.Prime 14479 :=
  lucasCert 14479 3 [(2,1),(3,1),(19,1),(127,1)] ⟨pc_2,pc_3,pc_19,pc_127,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_14653 : Nat.Prime 14653 :=
  lucasCert 14653 2 [(2,2),(3,2),(11,1),(37,1)] ⟨pc_2,pc_3,pc_11,pc_37,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_15773 : Nat.Prime 15773 :=
  lucasCert 15773 2 [(2,2),(3943,1)] ⟨pc_2,pc_3943,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_15823 : Nat.Prime 15823 :=
  lucasCert 15823 3 [(2,1),(3,3),(293,1)] ⟨pc_2,pc_3,pc_293,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_16529 : Nat.Prime 16529 :=
  lucasCert 16529 3 [(2,4),(1033,1)] ⟨pc_2,pc_1033,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_16661 : Nat.Prime 16661 :=
  lucasCert 16661 10 [(2,2),(5,1),(7,2),(17,1)] ⟨pc_2,pc_5,pc_7,pc_17,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_17123 : Nat.Prime 17123 :=
  lucasCert 17123 2 [(2,1),(7,1),(1223,1)] ⟨pc_2,pc_7,pc_1223,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_17657 : Nat.Prime 17657 :=
  lucasCert 17657 3 [(2,3),(2207,1)] ⟨pc_2,pc_2207,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_17911 : Nat.Prime 17911 :=
  lucasCert 17911 3 [(2,1),(3,2),(5,1),(199,1)] ⟨pc_2,pc_3,pc_5,pc_199,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_17923 : Nat.Prime 17923 :=
  lucasCert 17923 2 [(2,1),(3,1),(29,1),(103,1)] ⟨pc_2,pc_3,pc_29,pc_103,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_18059 : Nat.Prime 18059 :=
  lucasCert 18059 2 [(2,1),(9029,1)] ⟨pc_2,pc_9029,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_19373 : Nat.Prime 19373 :=
  lucasCert 19373 2 [(2,2),(29,1),(167,1)] ⟨pc_2,pc_29,pc_167,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_20047 : Nat.Prime 20047 :=
  lucasCert 20047 3 [(2,1),(3,1),(13,1),(257,1)] ⟨pc_2,pc_3,pc_13,pc_257,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_21031 : Nat.Prime 21031 :=
  lucasCert 21031 12 [(2,1),(3,1),(5,1),(701,1)] ⟨pc_2,pc_3,pc_5,pc_701,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_21187 : Nat.Prime 21187 :=
  lucasCert 21187 2 [(2,1),(3,2),(11,1),(107,1)] ⟨pc_2,pc_3,pc_11,pc_107,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_21283 : Nat.Prime 21283 :=
  lucasCert 21283 11 [(2,1),(3,1),(3547,1)] ⟨pc_2,pc_3,pc_3547,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_21323 : Nat.Prime 21323 :=
  lucasCert 21323 5 [(2,1),(7,1),(1523,1)] ⟨pc_2,pc_7,pc_1523,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_21587 : Nat.Prime 21587 :=
  lucasCert 21587 2 [(2,1),(43,1),(251,1)] ⟨pc_2,pc_43,pc_251,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_21649 : Nat.Prime 21649 :=
  lucasCert 21649 14 [(2,4),(3,1),(11,1),(41,1)] ⟨pc_2,pc_3,pc_11,pc_41,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_22739 : Nat.Prime 22739 :=
  lucasCert 22739 2 [(2,1),(11369,1)] ⟨pc_2,pc_11369,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_23873 : Nat.Prime 23873 :=
  lucasCert 23873 3 [(2,6),(373,1)] ⟨pc_2,pc_373,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_25309 : Nat.Prime 25309 :=
  lucasCert 25309 13 [(2,2),(3,2),(19,1),(37,1)] ⟨pc_2,pc_3,pc_19,pc_37,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_25411 : Nat.Prime 25411 :=
  lucasCert 25411 7 [(2,1),(3,1),(5,1),(7,1),(11,2)] ⟨pc_2,pc_3,pc_5,pc_7,pc_11,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_25537 : Nat.Prime 25537 :=
  lucasCert 25537 10 [(2,6),(3,1),(7,1),(19,1)] ⟨pc_2,pc_3,pc_7,pc_19,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_25633 : Nat.Prime 25633 :=
  lucasCert 25633 5 [(2,5),(3,2),(89,1)] ⟨pc_2,pc_3,pc_89,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_26153 : Nat.Prime 26153 :=
  lucasCert 26153 3 [(2,3),(7,1),(467,1)] ⟨pc_2,pc_7,pc_467,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_26777 : Nat.Prime 26777 :=
  lucasCert 26777 3 [(2,3),(3347,1)] ⟨pc_2,pc_3347,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_27073 : Nat.Prime 27073 :=
  lucasCert 27073 5 [(2,6),(3,2),(47,1)] ⟨pc_2,pc_3,pc_47,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_27179 : Nat.Prime 27179 :=
  lucasCert 27179 2 [(2,1),(107,1),(127,1)] ⟨pc_2,pc_107,pc_127,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_27529 : Nat.Prime 27529 :=
  lucasCert 27529 7 [(2,3),(3,1),(31,1),(37,1)] ⟨pc_2,pc_3,pc_31,pc_37,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_28393 : Nat.Prime 28393 :=
  lucasCert 28393 15 [(2,3),(3,1),(7,1),(13,2)] ⟨pc_2,pc_3,pc_7,pc_13,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_29537 : Nat.Prime 29537 :=
  lucasCert 29537 3 [(2,5),(13,1),(71,1)] ⟨pc_2,pc_13,pc_71,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_30047 : Nat.Prime 30047 :=
  lucasCert 30047 5 [(2,1),(83,1),(181,1)] ⟨pc_2,pc_83,pc_181,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_30559 : Nat.Prime 30559 :=
  lucasCert 30559 7 [(2,1),(3,1),(11,1),(463,1)] ⟨pc_2,pc_3,pc_11,pc_463,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_31547 : Nat.Prime 31547 :=
  lucasCert 31547 2 [(2,1),(15773,1)] ⟨pc_2,pc_15773,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_32341 : Nat.Prime 32341 :=
  lucasCert 32341 2 [(2,2),(3,1),(5,1),(7,2),(11,1)] ⟨pc_2,pc_3,pc_5,pc_7,pc_11,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_32429 : Nat.Prime 32429 :=
  lucasCert 32429 3 [(2,2),(11,2),(67,1)] ⟨pc_2,pc_11,pc_67,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_33053 : Nat.Prime 33053 :=
  lucasCert 33053 2 [(2,2),(8263,1)] ⟨pc_2,pc_8263,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_33521 : Nat.Prime 33521 :=
  lucasCert 33521 6 [(2,4),(5,1),(419,1)] ⟨pc_2,pc_5,pc_419,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_34213 : Nat.Prime 34213 :=
  lucasCert 34213 2 [(2,2),(3,1),(2851,1)] ⟨pc_2,pc_3,pc_2851,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_34487 : Nat.Prime 34487 :=
  lucasCert 34487 5 [(2,1),(43,1),(401,1)] ⟨pc_2,pc_43,pc_401,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_34513 : Nat.Prime 34513 :=
  lucasCert 34513 11 [(2,4),(3,1),(719,1)] ⟨pc_2,pc_3,pc_719,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_34883 : Nat.Prime 34883 :=
  lucasCert 34883 2 [(2,1),(107,1),(163,1)] ⟨pc_2,pc_107,pc_163,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_35111 : Nat.Prime 35111 :=
  lucasCert 35111 13 [(2,1),(5,1),(3511,1)] ⟨pc_2,pc_5,pc_3511,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_36541 : Nat.Prime 36541 :=
  lucasCert 36541 10 [(2,2),(3,2),(5,1),(7,1),(29,1)] ⟨pc_2,pc_3,pc_5,pc_7,pc_29,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_39371 : Nat.Prime 39371 :=
  lucasCert 39371 2 [(2,1),(5,1),(31,1),(127,1)] ⟨pc_2,pc_5,pc_31,pc_127,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_40111 : Nat.Prime 40111 :=
  lucasCert 40111 3 [(2,1),(3,1),(5,1),(7,1),(191,1)] ⟨pc_2,pc_3,pc_5,pc_7,pc_191,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_41453 : Nat.Prime 41453 :=
  lucasCert 41453 2 [(2,2),(43,1),(241,1)] ⟨pc_2,pc_43,pc_241,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_42923 : Nat.Prime 42923 :=
  lucasCert 42923 2 [(2,1),(11,1),(1951,1)] ⟨pc_2,pc_11,pc_1951,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_44633 : Nat.Prime 44633 :=
  lucasCert 44633 3 [(2,3),(7,1),(797,1)] ⟨pc_2,pc_7,pc_797,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_45697 : Nat.Prime 45697 :=
  lucasCert 45697 10 [(2,7),(3,1),(7,1),(17,1)] ⟨pc_2,pc_3,pc_7,pc_17,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_46229 : Nat.Prime 46229 :=
  lucasCert 46229 2 [(2,2),(7,1),(13,1),(127,1)] ⟨pc_2,pc_7,pc_13,pc_127,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_46723 : Nat.Prime 46723 :=
  lucasCert 46723 2 [(2,1),(3,1),(13,1),(599,1)] ⟨pc_2,pc_3,pc_13,pc_599,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_47147 : Nat.Prime 47147 :=
  lucasCert 47147 2 [(2,1),(11,1),(2143,1)] ⟨pc_2,pc_11,pc_2143,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_48463 : Nat.Prime 48463 :=
  lucasCert 48463 5 [(2,1),(3,1),(41,1),(197,1)] ⟨pc_2,pc_3,pc_41,pc_197,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_48883 : Nat.Prime 48883 :=
  lucasCert 48883 2 [(2,1),(3,1),(8147,1)] ⟨pc_2,pc_3,pc_8147,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_49939 : Nat.Prime 49939 :=
  lucasCert 49939 7 [(2,1),(3,1),(7,1),(29,1),(41,1)] ⟨pc_2,pc_3,pc_7,pc_29,pc_41,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_52051 : Nat.Prime 52051 :=
  lucasCert 52051 2 [(2,1),(3,1),(5,2),(347,1)] ⟨pc_2,pc_3,pc_5,pc_347,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_52883 : Nat.Prime 52883 :=
  lucasCert 52883 2 [(2,1),(137,1),(193,1)] ⟨pc_2,pc_137,pc_193,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_56377 : Nat.Prime 56377 :=
  lucasCert 56377 5 [(2,3),(3,5),(29,1)] ⟨pc_2,pc_3,pc_29,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_59999 : Nat.Prime 59999 :=
  lucasCert 59999 7 [(2,1),(131,1),(229,1)] ⟨pc_2,pc_131,pc_229,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_60041 : Nat.Prime 60041 :=
  lucasCert 60041 3 [(2,3),(5,1),(19,1),(79,1)] ⟨pc_2,pc_5,pc_19,pc_79,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_61043 : Nat.Prime 61043 :=
  lucasCert 61043 2 [(2,1),(23,1),(1327,1)] ⟨pc_2,pc_23,pc_1327,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_66523 : Nat.Prime 66523 :=
  lucasCert 66523 2 [(2,1),(3,1),(11087,1)] ⟨pc_2,pc_3,pc_11087,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_67043 : Nat.Prime 67043 :=
  lucasCert 67043 2 [(2,1),(33521,1)] ⟨pc_2,pc_33521,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_67187 : Nat.Prime 67187 :=
  lucasCert 67187 2 [(2,1),(7,1),(4799,1)] ⟨pc_2,pc_7,pc_4799,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_67733 : Nat.Prime 67733 :=
  lucasCert 67733 2 [(2,2),(7,1),(41,1),(59,1)] ⟨pc_2,pc_7,pc_41,pc_59,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_69767 : Nat.Prime 69767 :=
  lucasCert 69767 5 [(2,1),(34883,1)] ⟨pc_2,pc_34883,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_70223 : Nat.Prime 70223 :=
  lucasCert 70223 5 [(2,1),(35111,1)] ⟨pc_2,pc_35111,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_70393 : Nat.Prime 70393 :=
  lucasCert 70393 5 [(2,3),(3,1),(7,1),(419,1)] ⟨pc_2,pc_3,pc_7,pc_419,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_76031 : Nat.Prime 76031 :=
  lucasCert 76031 7 [(2,1),(5,1),(7603,1)] ⟨pc_2,pc_5,pc_7603,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_78049 : Nat.Prime 78049 :=
  lucasCert 78049 7 [(2,5),(3,2),(271,1)] ⟨pc_2,pc_3,pc_271,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_81131 : Nat.Prime 81131 :=
  lucasCert 81131 2 [(2,1),(5,1),(7,1),(19,1),(61,1)] ⟨pc_2,pc_5,pc_7,pc_19,pc_61,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_83497 : Nat.Prime 83497 :=
  lucasCert 83497 10 [(2,3),(3,1),(7,2),(71,1)] ⟨pc_2,pc_3,pc_7,pc_71,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_84221 : Nat.Prime 84221 :=
  lucasCert 84221 2 [(2,2),(5,1),(4211,1)] ⟨pc_2,pc_5,pc_4211,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_85021 : Nat.Prime 85021 :=
  lucasCert 85021 7 [(2,2),(3,1),(5,1),(13,1),(109,1)] ⟨pc_2,pc_3,pc_5,pc_13,pc_109,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_88513 : Nat.Prime 88513 :=
  lucasCert 88513 10 [(2,6),(3,1),(461,1)] ⟨pc_2,pc_3,pc_461,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_89231 : Nat.Prime 89231 :=
  lucasCert 89231 14 [(2,1),(5,1),(8923,1)] ⟨pc_2,pc_5,pc_8923,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_98779 : Nat.Prime 98779 :=
  lucasCert 98779 2 [(2,1),(3,1),(101,1),(163,1)] ⟨pc_2,pc_3,pc_101,pc_163,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_102761 : Nat.Prime 102761 :=
  lucasCert 102761 6 [(2,3),(5,1),(7,1),(367,1)] ⟨pc_2,pc_5,pc_7,pc_367,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_104593 : Nat.Prime 104593 :=
  lucasCert 104593 5 [(2,4),(3,1),(2179,1)] ⟨pc_2,pc_3,pc_2179,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_105767 : Nat.Prime 105767 :=
  lucasCert 105767 5 [(2,1),(52883,1)] ⟨pc_2,pc_52883,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_106207 : Nat.Prime 106207 :=
  lucasCert 106207 6 [(2,1),(3,1),(31,1),(571,1)] ⟨pc_2,pc_3,pc_31,pc_571,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_107467 : Nat.Prime 107467 :=
  lucasCert 107467 2 [(2,1),(3,1),(17911,1)] ⟨pc_2,pc_3,pc_17911,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_113921 : Nat.Prime 113921 :=
  lucasCert 113921 3 [(2,8),(5,1),(89,1)] ⟨pc_2,pc_5,pc_89,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_118037 : Nat.Prime 118037 :=
  lucasCert 118037 2 [(2,2),(23,1),(1283,1)] ⟨pc_2,pc_23,pc_1283,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_120943 : Nat.Prime 120943 :=
  lucasCert 120943 3 [(2,1),(3,2),(6719,1)] ⟨pc_2,pc_3,pc_6719,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_127447 : Nat.Prime 127447 :=
  lucasCert 127447 3 [(2,1),(3,1),(11,1),(1931,1)] ⟨pc_2,pc_3,pc_11,pc_1931,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_128321 : Nat.Prime 128321 :=
  lucasCert 128321 3 [(2,6),(5,1),(401,1)] ⟨pc_2,pc_5,pc_401,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_134087 : Nat.Prime 134087 :=
  lucasCert 134087 5 [(2,1),(67043,1)] ⟨pc_2,pc_67043,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_138053 : Nat.Prime 138053 :=
  lucasCert 138053 2 [(2,2),(34513,1)] ⟨pc_2,pc_34513,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_144671 : Nat.Prime 144671 :=
  lucasCert 144671 7 [(2,1),(5,1),(17,1),(23,1),(37,1)] ⟨pc_2,pc_5,pc_17,pc_23,pc_37,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_151381 : Nat.Prime 151381 :=
  lucasCert 151381 6 [(2,2),(3,2),(5,1),(29,2)] ⟨pc_2,pc_3,pc_5,pc_29,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_152063 : Nat.Prime 152063 :=
  lucasCert 152063 5 [(2,1),(76031,1)] ⟨pc_2,pc_76031,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_156421 : Nat.Prime 156421 :=
  lucasCert 156421 7 [(2,2),(3,2),(5,1),(11,1),(79,1)] ⟨pc_2,pc_3,pc_5,pc_11,pc_79,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_162263 : Nat.Prime 162263 :=
  lucasCert 162263 5 [(2,1),(81131,1)] ⟨pc_2,pc_81131,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_171053 : Nat.Prime 171053 :=
  lucasCert 171053 2 [(2,2),(7,1),(41,1),(149,1)] ⟨pc_2,pc_7,pc_41,pc_149,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_180413 : Nat.Prime 180413 :=
  lucasCert 180413 3 [(2,2),(23,1),(37,1),(53,1)] ⟨pc_2,pc_23,pc_37,pc_53,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_181549 : Nat.Prime 181549 :=
  lucasCert 181549 6 [(2,2),(3,3),(41,2)] ⟨pc_2,pc_3,pc_41,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_185813 : Nat.Prime 185813 :=
  lucasCert 185813 2 [(2,2),(11,1),(41,1),(103,1)] ⟨pc_2,pc_11,pc_41,pc_103,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_190763 : Nat.Prime 190763 :=
  lucasCert 190763 11 [(2,1),(11,1),(13,1),(23,1),(29,1)] ⟨pc_2,pc_11,pc_13,pc_23,pc_29,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_192583 : Nat.Prime 192583 :=
  lucasCert 192583 3 [(2,1),(3,2),(13,1),(823,1)] ⟨pc_2,pc_3,pc_13,pc_823,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_200227 : Nat.Prime 200227 :=
  lucasCert 200227 2 [(2,1),(3,1),(13,1),(17,1),(151,1)] ⟨pc_2,pc_3,pc_13,pc_17,pc_151,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_213217 : Nat.Prime 213217 :=
  lucasCert 213217 5 [(2,5),(3,1),(2221,1)] ⟨pc_2,pc_3,pc_2221,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_213827 : Nat.Prime 213827 :=
  lucasCert 213827 2 [(2,1),(17,1),(19,1),(331,1)] ⟨pc_2,pc_17,pc_19,pc_331,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_215077 : Nat.Prime 215077 :=
  lucasCert 215077 2 [(2,2),(3,1),(17923,1)] ⟨pc_2,pc_3,pc_17923,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_218447 : Nat.Prime 218447 :=
  lucasCert 218447 5 [(2,1),(239,1),(457,1)] ⟨pc_2,pc_239,pc_457,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_244411 : Nat.Prime 244411 :=
  lucasCert 244411 2 [(2,1),(3,1),(5,1),(8147,1)] ⟨pc_2,pc_3,pc_5,pc_8147,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_251087 : Nat.Prime 251087 :=
  lucasCert 251087 5 [(2,1),(11,1),(101,1),(113,1)] ⟨pc_2,pc_11,pc_101,pc_113,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_255371 : Nat.Prime 255371 :=
  lucasCert 255371 6 [(2,1),(5,1),(25537,1)] ⟨pc_2,pc_5,pc_25537,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_256643 : Nat.Prime 256643 :=
  lucasCert 256643 2 [(2,1),(128321,1)] ⟨pc_2,pc_128321,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_260137 : Nat.Prime 260137 :=
  lucasCert 260137 5 [(2,3),(3,2),(3613,1)] ⟨pc_2,pc_3,pc_3613,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_265079 : Nat.Prime 265079 :=
  lucasCert 265079 11 [(2,1),(11,1),(12049,1)] ⟨pc_2,pc_11,pc_12049,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_286477 : Nat.Prime 286477 :=
  lucasCert 286477 5 [(2,2),(3,1),(23873,1)] ⟨pc_2,pc_3,pc_23873,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_286541 : Nat.Prime 286541 :=
  lucasCert 286541 2 [(2,2),(5,1),(14327,1)] ⟨pc_2,pc_5,pc_14327,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_289759 : Nat.Prime 289759 :=
  lucasCert 289759 3 [(2,1),(3,1),(7,1),(6899,1)] ⟨pc_2,pc_3,pc_7,pc_6899,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_304127 : Nat.Prime 304127 :=
  lucasCert 304127 5 [(2,1),(152063,1)] ⟨pc_2,pc_152063,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_317189 : Nat.Prime 317189 :=
  lucasCert 317189 2 [(2,2),(179,1),(443,1)] ⟨pc_2,pc_179,pc_443,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_336211 : Nat.Prime 336211 :=
  lucasCert 336211 13 [(2,1),(3,1),(5,1),(7,1),(1601,1)] ⟨pc_2,pc_3,pc_5,pc_7,pc_1601,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_338263 : Nat.Prime 338263 :=
  lucasCert 338263 3 [(2,1),(3,1),(56377,1)] ⟨pc_2,pc_3,pc_56377,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_342131 : Nat.Prime 342131 :=
  lucasCert 342131 2 [(2,1),(5,1),(34213,1)] ⟨pc_2,pc_5,pc_34213,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_381527 : Nat.Prime 381527 :=
  lucasCert 381527 5 [(2,1),(190763,1)] ⟨pc_2,pc_190763,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_396637 : Nat.Prime 396637 :=
  lucasCert 396637 5 [(2,2),(3,1),(33053,1)] ⟨pc_2,pc_3,pc_33053,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_409781 : Nat.Prime 409781 :=
  lucasCert 409781 13 [(2,2),(5,1),(7,1),(2927,1)] ⟨pc_2,pc_5,pc_7,pc_2927,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_457267 : Nat.Prime 457267 :=
  lucasCert 457267 2 [(2,1),(3,1),(17,1),(4483,1)] ⟨pc_2,pc_3,pc_17,pc_4483,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_469613 : Nat.Prime 469613 :=
  lucasCert 469613 2 [(2,2),(11,1),(13,1),(821,1)] ⟨pc_2,pc_11,pc_13,pc_821,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_478067 : Nat.Prime 478067 :=
  lucasCert 478067 2 [(2,1),(151,1),(1583,1)] ⟨pc_2,pc_151,pc_1583,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_499391 : Nat.Prime 499391 :=
  lucasCert 499391 7 [(2,1),(5,1),(49939,1)] ⟨pc_2,pc_5,pc_49939,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_503159 : Nat.Prime 503159 :=
  lucasCert 503159 13 [(2,1),(19,1),(13241,1)] ⟨pc_2,pc_19,pc_13241,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_510529 : Nat.Prime 510529 :=
  lucasCert 510529 11 [(2,6),(3,1),(2659,1)] ⟨pc_2,pc_3,pc_2659,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_518867 : Nat.Prime 518867 :=
  lucasCert 518867 2 [(2,1),(61,1),(4253,1)] ⟨pc_2,pc_61,pc_4253,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_535387 : Nat.Prime 535387 :=
  lucasCert 535387 3 [(2,1),(3,1),(89231,1)] ⟨pc_2,pc_3,pc_89231,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_566179 : Nat.Prime 566179 :=
  lucasCert 566179 3 [(2,1),(3,1),(197,1),(479,1)] ⟨pc_2,pc_3,pc_197,pc_479,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_572321 : Nat.Prime 572321 :=
  lucasCert 572321 3 [(2,5),(5,1),(7,2),(73,1)] ⟨pc_2,pc_5,pc_7,pc_73,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_590377 : Nat.Prime 590377 :=
  lucasCert 590377 10 [(2,3),(3,1),(17,1),(1447,1)] ⟨pc_2,pc_3,pc_17,pc_1447,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_643429 : Nat.Prime 643429 :=
  lucasCert 643429 2 [(2,2),(3,2),(61,1),(293,1)] ⟨pc_2,pc_3,pc_61,pc_293,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_644101 : Nat.Prime 644101 :=
  lucasCert 644101 2 [(2,2),(3,1),(5,2),(19,1),(113,1)] ⟨pc_2,pc_3,pc_5,pc_19,pc_113,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_687343 : Nat.Prime 687343 :=
  lucasCert 687343 3 [(2,1),(3,1),(97,1),(1181,1)] ⟨pc_2,pc_3,pc_97,pc_1181,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_733753 : Nat.Prime 733753 :=
  lucasCert 733753 7 [(2,3),(3,3),(43,1),(79,1)] ⟨pc_2,pc_3,pc_43,pc_79,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_804523 : Nat.Prime 804523 :=
  lucasCert 804523 5 [(2,1),(3,1),(134087,1)] ⟨pc_2,pc_3,pc_134087,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_844717 : Nat.Prime 844717 :=
  lucasCert 844717 2 [(2,2),(3,1),(70393,1)] ⟨pc_2,pc_3,pc_70393,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_847361 : Nat.Prime 847361 :=
  lucasCert 847361 6 [(2,9),(5,1),(331,1)] ⟨pc_2,pc_5,pc_331,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_860309 : Nat.Prime 860309 :=
  lucasCert 860309 2 [(2,2),(215077,1)] ⟨pc_2,pc_215077,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_946411 : Nat.Prime 946411 :=
  lucasCert 946411 10 [(2,1),(3,1),(5,1),(31547,1)] ⟨pc_2,pc_3,pc_5,pc_31547,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_948263 : Nat.Prime 948263 :=
  lucasCert 948263 7 [(2,1),(7,1),(67733,1)] ⟨pc_2,pc_7,pc_67733,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_962257 : Nat.Prime 962257 :=
  lucasCert 962257 5 [(2,4),(3,1),(20047,1)] ⟨pc_2,pc_3,pc_20047,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_966409 : Nat.Prime 966409 :=
  lucasCert 966409 7 [(2,3),(3,1),(67,1),(601,1)] ⟨pc_2,pc_3,pc_67,pc_601,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1006751 : Nat.Prime 1006751 :=
  lucasCert 1006751 11 [(2,1),(5,3),(4027,1)] ⟨pc_2,pc_5,pc_4027,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1012147 : Nat.Prime 1012147 :=
  lucasCert 1012147 11 [(2,1),(3,1),(17,1),(9923,1)] ⟨pc_2,pc_3,pc_17,pc_9923,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1029473 : Nat.Prime 1029473 :=
  lucasCert 1029473 3 [(2,5),(53,1),(607,1)] ⟨pc_2,pc_53,pc_607,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1148437 : Nat.Prime 1148437 :=
  lucasCert 1148437 2 [(2,2),(3,2),(19,1),(23,1),(73,1)] ⟨pc_2,pc_3,pc_19,pc_23,pc_73,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1167937 : Nat.Prime 1167937 :=
  lucasCert 1167937 5 [(2,6),(3,1),(7,1),(11,1),(79,1)] ⟨pc_2,pc_3,pc_7,pc_11,pc_79,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1189627 : Nat.Prime 1189627 :=
  lucasCert 1189627 2 [(2,1),(3,1),(17,1),(107,1),(109,1)] ⟨pc_2,pc_3,pc_17,pc_107,pc_109,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1191373 : Nat.Prime 1191373 :=
  lucasCert 1191373 6 [(2,2),(3,1),(7,1),(13,1),(1091,1)] ⟨pc_2,pc_3,pc_7,pc_13,pc_1091,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1259873 : Nat.Prime 1259873 :=
  lucasCert 1259873 3 [(2,5),(39371,1)] ⟨pc_2,pc_39371,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1272863 : Nat.Prime 1272863 :=
  lucasCert 1272863 5 [(2,1),(577,1),(1103,1)] ⟨pc_2,pc_577,pc_1103,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1317989 : Nat.Prime 1317989 :=
  lucasCert 1317989 3 [(2,2),(7,1),(103,1),(457,1)] ⟨pc_2,pc_7,pc_103,pc_457,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1457429 : Nat.Prime 1457429 :=
  lucasCert 1457429 2 [(2,2),(7,1),(52051,1)] ⟨pc_2,pc_7,pc_52051,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1539859 : Nat.Prime 1539859 :=
  lucasCert 1539859 2 [(2,1),(3,1),(256643,1)] ⟨pc_2,pc_3,pc_256643,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1673489 : Nat.Prime 1673489 :=
  lucasCert 1673489 3 [(2,4),(104593,1)] ⟨pc_2,pc_104593,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1694723 : Nat.Prime 1694723 :=
  lucasCert 1694723 2 [(2,1),(847361,1)] ⟨pc_2,pc_847361,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1718863 : Nat.Prime 1718863 :=
  lucasCert 1718863 3 [(2,1),(3,1),(286477,1)] ⟨pc_2,pc_3,pc_286477,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1813943 : Nat.Prime 1813943 :=
  lucasCert 1813943 5 [(2,1),(13,1),(69767,1)] ⟨pc_2,pc_13,pc_69767,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1815491 : Nat.Prime 1815491 :=
  lucasCert 1815491 2 [(2,1),(5,1),(181549,1)] ⟨pc_2,pc_5,pc_181549,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1827803 : Nat.Prime 1827803 :=
  lucasCert 1827803 2 [(2,1),(709,1),(1289,1)] ⟨pc_2,pc_709,pc_1289,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1858033 : Nat.Prime 1858033 :=
  lucasCert 1858033 20 [(2,4),(3,3),(11,1),(17,1),(23,1)] ⟨pc_2,pc_3,pc_11,pc_17,pc_23,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_2008697 : Nat.Prime 2008697 :=
  lucasCert 2008697 3 [(2,3),(251087,1)] ⟨pc_2,pc_251087,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_2050579 : Nat.Prime 2050579 :=
  lucasCert 2050579 3 [(2,1),(3,2),(113921,1)] ⟨pc_2,pc_3,pc_113921,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_2330021 : Nat.Prime 2330021 :=
  lucasCert 2330021 13 [(2,2),(5,1),(7,1),(11,1),(17,1),(89,1)] ⟨pc_2,pc_5,pc_7,pc_11,pc_17,pc_89,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_2444111 : Nat.Prime 2444111 :=
  lucasCert 2444111 13 [(2,1),(5,1),(244411,1)] ⟨pc_2,pc_5,pc_244411,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_2527981 : Nat.Prime 2527981 :=
  lucasCert 2527981 2 [(2,2),(3,1),(5,1),(7,1),(13,1),(463,1)] ⟨pc_2,pc_3,pc_5,pc_7,pc_13,pc_463,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_2855497 : Nat.Prime 2855497 :=
  lucasCert 2855497 5 [(2,3),(3,1),(7,1),(23,1),(739,1)] ⟨pc_2,pc_3,pc_7,pc_23,pc_739,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_3097907 : Nat.Prime 3097907 :=
  lucasCert 3097907 2 [(2,1),(7,1),(79,1),(2801,1)] ⟨pc_2,pc_7,pc_79,pc_2801,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_3301999 : Nat.Prime 3301999 :=
  lucasCert 3301999 7 [(2,1),(3,1),(7,1),(29,1),(2711,1)] ⟨pc_2,pc_3,pc_7,pc_29,pc_2711,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_3543877 : Nat.Prime 3543877 :=
  lucasCert 3543877 11 [(2,2),(3,2),(7,4),(41,1)] ⟨pc_2,pc_3,pc_7,pc_41,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_4043821 : Nat.Prime 4043821 :=
  lucasCert 4043821 2 [(2,2),(3,1),(5,1),(11,2),(557,1)] ⟨pc_2,pc_3,pc_5,pc_11,pc_557,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_4074247 : Nat.Prime 4074247 :=
  lucasCert 4074247 5 [(2,1),(3,3),(11,1),(19,3)] ⟨pc_2,pc_3,pc_11,pc_19,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_4092593 : Nat.Prime 4092593 :=
  lucasCert 4092593 3 [(2,4),(7,1),(36541,1)] ⟨pc_2,pc_7,pc_36541,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_4744423 : Nat.Prime 4744423 :=
  lucasCert 4744423 3 [(2,1),(3,2),(229,1),(1151,1)] ⟨pc_2,pc_3,pc_229,pc_1151,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_4813583 : Nat.Prime 4813583 :=
  lucasCert 4813583 5 [(2,1),(191,1),(12601,1)] ⟨pc_2,pc_191,pc_12601,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_4858081 : Nat.Prime 4858081 :=
  lucasCert 4858081 13 [(2,5),(3,1),(5,1),(29,1),(349,1)] ⟨pc_2,pc_3,pc_5,pc_29,pc_349,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_4885523 : Nat.Prime 4885523 :=
  lucasCert 4885523 2 [(2,1),(23,1),(106207,1)] ⟨pc_2,pc_23,pc_106207,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_4888223 : Nat.Prime 4888223 :=
  lucasCert 4888223 5 [(2,1),(2444111,1)] ⟨pc_2,pc_2444111,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_5206823 : Nat.Prime 5206823 :=
  lucasCert 5206823 5 [(2,1),(31,1),(137,1),(613,1)] ⟨pc_2,pc_31,pc_137,pc_613,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_6289037 : Nat.Prime 6289037 :=
  lucasCert 6289037 2 [(2,2),(13,1),(120943,1)] ⟨pc_2,pc_13,pc_120943,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_6933781 : Nat.Prime 6933781 :=
  lucasCert 6933781 2 [(2,2),(3,2),(5,1),(7,1),(5503,1)] ⟨pc_2,pc_3,pc_5,pc_7,pc_5503,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_7258067 : Nat.Prime 7258067 :=
  lucasCert 7258067 2 [(2,1),(41,1),(88513,1)] ⟨pc_2,pc_41,pc_88513,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_7469699 : Nat.Prime 7469699 :=
  lucasCert 7469699 2 [(2,1),(17,1),(19,1),(31,1),(373,1)] ⟨pc_2,pc_17,pc_19,pc_31,pc_373,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_7590031 : Nat.Prime 7590031 :=
  lucasCert 7590031 12 [(2,1),(3,1),(5,1),(7,1),(47,1),(769,1)] ⟨pc_2,pc_3,pc_5,pc_7,pc_47,pc_769,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_7747013 : Nat.Prime 7747013 :=
  lucasCert 7747013 2 [(2,2),(7,1),(13,1),(21283,1)] ⟨pc_2,pc_7,pc_13,pc_21283,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_8961311 : Nat.Prime 8961311 :=
  lucasCert 8961311 7 [(2,1),(5,1),(181,1),(4951,1)] ⟨pc_2,pc_5,pc_181,pc_4951,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_9699713 : Nat.Prime 9699713 :=
  lucasCert 9699713 5 [(2,7),(11,1),(83,2)] ⟨pc_2,pc_11,pc_83,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_10372207 : Nat.Prime 10372207 :=
  lucasCert 10372207 3 [(2,1),(3,1),(13,2),(53,1),(193,1)] ⟨pc_2,pc_3,pc_13,pc_53,pc_193,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_10705549 : Nat.Prime 10705549 :=
  lucasCert 10705549 11 [(2,2),(3,1),(7,1),(127447,1)] ⟨pc_2,pc_3,pc_7,pc_127447,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_10860547 : Nat.Prime 10860547 :=
  lucasCert 10860547 2 [(2,1),(3,1),(223,1),(8117,1)] ⟨pc_2,pc_3,pc_223,pc_8117,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_10997489 : Nat.Prime 10997489 :=
  lucasCert 10997489 3 [(2,4),(687343,1)] ⟨pc_2,pc_687343,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_11740049 : Nat.Prime 11740049 :=
  lucasCert 11740049 3 [(2,4),(733753,1)] ⟨pc_2,pc_733753,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_11876983 : Nat.Prime 11876983 :=
  lucasCert 11876983 3 [(2,1),(3,1),(13,3),(17,1),(53,1)] ⟨pc_2,pc_3,pc_13,pc_17,pc_53,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_12725093 : Nat.Prime 12725093 :=
  lucasCert 12725093 2 [(2,2),(463,1),(6871,1)] ⟨pc_2,pc_463,pc_6871,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_13998077 : Nat.Prime 13998077 :=
  lucasCert 13998077 2 [(2,2),(23,1),(71,1),(2143,1)] ⟨pc_2,pc_23,pc_71,pc_2143,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_14657431 : Nat.Prime 14657431 :=
  lucasCert 14657431 3 [(2,1),(3,1),(5,1),(311,1),(1571,1)] ⟨pc_2,pc_3,pc_5,pc_311,pc_1571,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_15424873 : Nat.Prime 15424873 :=
  lucasCert 15424873 10 [(2,3),(3,1),(683,1),(941,1)] ⟨pc_2,pc_3,pc_683,pc_941,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_15494027 : Nat.Prime 15494027 :=
  lucasCert 15494027 2 [(2,1),(7747013,1)] ⟨pc_2,pc_7747013,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_16030717 : Nat.Prime 16030717 :=
  lucasCert 16030717 2 [(2,2),(3,1),(13,1),(102761,1)] ⟨pc_2,pc_3,pc_13,pc_102761,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_17125021 : Nat.Prime 17125021 :=
  lucasCert 17125021 2 [(2,2),(3,4),(5,1),(11,1),(31,2)] ⟨pc_2,pc_3,pc_5,pc_11,pc_31,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_17922623 : Nat.Prime 17922623 :=
  lucasCert 17922623 5 [(2,1),(8961311,1)] ⟨pc_2,pc_8961311,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_19009673 : Nat.Prime 19009673 :=
  lucasCert 19009673 5 [(2,3),(11,1),(17,1),(97,1),(131,1)] ⟨pc_2,pc_11,pc_17,pc_97,pc_131,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_19308977 : Nat.Prime 19308977 :=
  lucasCert 19308977 3 [(2,4),(439,1),(2749,1)] ⟨pc_2,pc_439,pc_2749,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_19888291 : Nat.Prime 19888291 :=
  lucasCert 19888291 10 [(2,1),(3,2),(5,1),(137,1),(1613,1)] ⟨pc_2,pc_3,pc_5,pc_137,pc_1613,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_21973069 : Nat.Prime 21973069 :=
  lucasCert 21973069 6 [(2,2),(3,2),(13,1),(29,1),(1619,1)] ⟨pc_2,pc_3,pc_13,pc_29,pc_1619,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_24631051 : Nat.Prime 24631051 :=
  lucasCert 24631051 3 [(2,1),(3,1),(5,2),(31,1),(5297,1)] ⟨pc_2,pc_3,pc_5,pc_31,pc_5297,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_28616051 : Nat.Prime 28616051 :=
  lucasCert 28616051 2 [(2,1),(5,2),(572321,1)] ⟨pc_2,pc_5,pc_572321,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_28820401 : Nat.Prime 28820401 :=
  lucasCert 28820401 23 [(2,4),(3,1),(5,2),(7,1),(47,1),(73,1)] ⟨pc_2,pc_3,pc_5,pc_7,pc_47,pc_73,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_29148487 : Nat.Prime 29148487 :=
  lucasCert 29148487 5 [(2,1),(3,1),(4858081,1)] ⟨pc_2,pc_3,pc_4858081,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_30029893 : Nat.Prime 30029893 :=
  lucasCert 30029893 2 [(2,2),(3,1),(197,1),(12703,1)] ⟨pc_2,pc_3,pc_197,pc_12703,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_33576929 : Nat.Prime 33576929 :=
  lucasCert 33576929 15 [(2,5),(7,1),(11,1),(13627,1)] ⟨pc_2,pc_7,pc_11,pc_13627,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_40427011 : Nat.Prime 40427011 :=
  lucasCert 40427011 2 [(2,1),(3,2),(5,1),(13,1),(109,1),(317,1)] ⟨pc_2,pc_3,pc_5,pc_13,pc_109,pc_317,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_45251303 : Nat.Prime 45251303 :=
  lucasCert 45251303 5 [(2,1),(113,1),(200227,1)] ⟨pc_2,pc_113,pc_200227,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_49139633 : Nat.Prime 49139633 :=
  lucasCert 49139633 3 [(2,4),(113,1),(27179,1)] ⟨pc_2,pc_113,pc_27179,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_52408429 : Nat.Prime 52408429 :=
  lucasCert 52408429 2 [(2,2),(3,1),(37,1),(118037,1)] ⟨pc_2,pc_3,pc_37,pc_118037,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_56410933 : Nat.Prime 56410933 :=
  lucasCert 56410933 2 [(2,2),(3,1),(97,1),(48463,1)] ⟨pc_2,pc_3,pc_97,pc_48463,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_61010029 : Nat.Prime 61010029 :=
  lucasCert 61010029 2 [(2,2),(3,2),(1694723,1)] ⟨pc_2,pc_3,pc_1694723,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_67579933 : Nat.Prime 67579933 :=
  lucasCert 67579933 14 [(2,2),(3,1),(7,1),(804523,1)] ⟨pc_2,pc_3,pc_7,pc_804523,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_69553163 : Nat.Prime 69553163 :=
  lucasCert 69553163 2 [(2,1),(7,1),(71,1),(167,1),(419,1)] ⟨pc_2,pc_7,pc_71,pc_167,pc_419,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_74619019 : Nat.Prime 74619019 :=
  lucasCert 74619019 2 [(2,1),(3,2),(17,1),(43,1),(53,1),(107,1)] ⟨pc_2,pc_3,pc_17,pc_43,pc_53,pc_107,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_85130257 : Nat.Prime 85130257 :=
  lucasCert 85130257 5 [(2,4),(3,1),(149,1),(11903,1)] ⟨pc_2,pc_3,pc_149,pc_11903,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_91390151 : Nat.Prime 91390151 :=
  lucasCert 91390151 13 [(2,1),(5,2),(1827803,1)] ⟨pc_2,pc_5,pc_1827803,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_96184303 : Nat.Prime 96184303 :=
  lucasCert 96184303 6 [(2,1),(3,1),(16030717,1)] ⟨pc_2,pc_3,pc_16030717,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_96514351 : Nat.Prime 96514351 :=
  lucasCert 96514351 3 [(2,1),(3,1),(5,2),(643429,1)] ⟨pc_2,pc_3,pc_5,pc_643429,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_123639179 : Nat.Prime 123639179 :=
  lucasCert 123639179 2 [(2,1),(13,1),(1231,1),(3863,1)] ⟨pc_2,pc_13,pc_1231,pc_3863,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_139106327 : Nat.Prime 139106327 :=
  lucasCert 139106327 5 [(2,1),(69553163,1)] ⟨pc_2,pc_69553163,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_154107001 : Nat.Prime 154107001 :=
  lucasCert 154107001 7 [(2,3),(3,2),(5,3),(17123,1)] ⟨pc_2,pc_3,pc_5,pc_17123,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_163960837 : Nat.Prime 163960837 :=
  lucasCert 163960837 5 [(2,2),(3,1),(13,1),(23,1),(45697,1)] ⟨pc_2,pc_3,pc_13,pc_23,pc_45697,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_171696307 : Nat.Prime 171696307 :=
  lucasCert 171696307 2 [(2,1),(3,1),(28616051,1)] ⟨pc_2,pc_3,pc_28616051,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_213117859 : Nat.Prime 213117859 :=
  lucasCert 213117859 3 [(2,1),(3,3),(139,1),(28393,1)] ⟨pc_2,pc_3,pc_139,pc_28393,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_223092907 : Nat.Prime 223092907 :=
  lucasCert 223092907 2 [(2,1),(3,1),(37,1),(263,1),(3821,1)] ⟨pc_2,pc_3,pc_37,pc_263,pc_3821,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_225606187 : Nat.Prime 225606187 :=
  lucasCert 225606187 3 [(2,1),(3,2),(13,1),(173,1),(5573,1)] ⟨pc_2,pc_3,pc_13,pc_173,pc_5573,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_248128667 : Nat.Prime 248128667 :=
  lucasCert 248128667 2 [(2,1),(83,1),(1033,1),(1447,1)] ⟨pc_2,pc_83,pc_1033,pc_1447,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_253544513 : Nat.Prime 253544513 :=
  lucasCert 253544513 5 [(2,6),(13,1),(19,1),(43,1),(373,1)] ⟨pc_2,pc_13,pc_19,pc_43,pc_373,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_264022783 : Nat.Prime 264022783 :=
  lucasCert 264022783 3 [(2,1),(3,1),(47,1),(257,1),(3643,1)] ⟨pc_2,pc_3,pc_47,pc_257,pc_3643,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_283848563 : Nat.Prime 283848563 :=
  lucasCert 283848563 2 [(2,1),(19,1),(7469699,1)] ⟨pc_2,pc_19,pc_7469699,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_299250793 : Nat.Prime 299250793 :=
  lucasCert 299250793 5 [(2,3),(3,2),(23,1),(157,1),(1151,1)] ⟨pc_2,pc_3,pc_23,pc_157,pc_1151,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_305040313 : Nat.Prime 305040313 :=
  lucasCert 305040313 5 [(2,3),(3,2),(131,1),(32341,1)] ⟨pc_2,pc_3,pc_131,pc_32341,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_319583899 : Nat.Prime 319583899 :=
  lucasCert 319583899 2 [(2,1),(3,2),(31,1),(463,1),(1237,1)] ⟨pc_2,pc_3,pc_31,pc_463,pc_1237,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_339176441 : Nat.Prime 339176441 :=
  lucasCert 339176441 3 [(2,3),(5,1),(47,1),(180413,1)] ⟨pc_2,pc_5,pc_47,pc_180413,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_368119597 : Nat.Prime 368119597 :=
  lucasCert 368119597 2 [(2,2),(3,1),(13,1),(109,1),(21649,1)] ⟨pc_2,pc_3,pc_13,pc_109,pc_21649,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_370274081 : Nat.Prime 370274081 :=
  lucasCert 370274081 6 [(2,5),(5,1),(11,1),(101,1),(2083,1)] ⟨pc_2,pc_5,pc_11,pc_101,pc_2083,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_401538493 : Nat.Prime 401538493 :=
  lucasCert 401538493 5 [(2,2),(3,3),(719,1),(5171,1)] ⟨pc_2,pc_3,pc_719,pc_5171,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_469400963 : Nat.Prime 469400963 :=
  lucasCert 469400963 2 [(2,1),(197,1),(1191373,1)] ⟨pc_2,pc_197,pc_1191373,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_492827779 : Nat.Prime 492827779 :=
  lucasCert 492827779 2 [(2,1),(3,2),(1973,1),(13877,1)] ⟨pc_2,pc_3,pc_1973,pc_13877,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_501225523 : Nat.Prime 501225523 :=
  lucasCert 501225523 2 [(2,1),(3,1),(7,1),(23,1),(518867,1)] ⟨pc_2,pc_3,pc_7,pc_23,pc_518867,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_640069897 : Nat.Prime 640069897 :=
  lucasCert 640069897 10 [(2,3),(3,1),(31,1),(860309,1)] ⟨pc_2,pc_3,pc_31,pc_860309,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_645245437 : Nat.Prime 645245437 :=
  lucasCert 645245437 2 [(2,2),(3,1),(11,1),(4888223,1)] ⟨pc_2,pc_3,pc_11,pc_4888223,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_652900217 : Nat.Prime 652900217 :=
  lucasCert 652900217 3 [(2,3),(53,1),(1539859,1)] ⟨pc_2,pc_53,pc_1539859,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_675799331 : Nat.Prime 675799331 :=
  lucasCert 675799331 2 [(2,1),(5,1),(67579933,1)] ⟨pc_2,pc_5,pc_67579933,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_834637963 : Nat.Prime 834637963 :=
  lucasCert 834637963 2 [(2,1),(3,1),(139106327,1)] ⟨pc_2,pc_3,pc_139106327,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1154211637 : Nat.Prime 1154211637 :=
  lucasCert 1154211637 6 [(2,2),(3,1),(96184303,1)] ⟨pc_2,pc_3,pc_96184303,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1160943613 : Nat.Prime 1160943613 :=
  lucasCert 1160943613 2 [(2,2),(3,1),(3613,1),(26777,1)] ⟨pc_2,pc_3,pc_3613,pc_26777,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1218396583 : Nat.Prime 1218396583 :=
  lucasCert 1218396583 3 [(2,1),(3,2),(13,1),(5206823,1)] ⟨pc_2,pc_3,pc_13,pc_5206823,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1265200439 : Nat.Prime 1265200439 :=
  lucasCert 1265200439 29 [(2,1),(43,2),(342131,1)] ⟨pc_2,pc_43,pc_342131,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1273204771 : Nat.Prime 1273204771 :=
  lucasCert 1273204771 3 [(2,1),(3,1),(5,1),(107,1),(396637,1)] ⟨pc_2,pc_3,pc_5,pc_107,pc_396637,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1462038059 : Nat.Prime 1462038059 :=
  lucasCert 1462038059 2 [(2,1),(13,1),(31,1),(1813943,1)] ⟨pc_2,pc_13,pc_31,pc_1813943,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1483488961 : Nat.Prime 1483488961 :=
  lucasCert 1483488961 7 [(2,6),(3,1),(5,1),(23,1),(67187,1)] ⟨pc_2,pc_3,pc_5,pc_23,pc_67187,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1495161803 : Nat.Prime 1495161803 :=
  lucasCert 1495161803 2 [(2,1),(103,1),(7258067,1)] ⟨pc_2,pc_103,pc_7258067,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1495919629 : Nat.Prime 1495919629 :=
  lucasCert 1495919629 10 [(2,2),(3,2),(7,2),(19,1),(44633,1)] ⟨pc_2,pc_3,pc_7,pc_19,pc_44633,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1623628723 : Nat.Prime 1623628723 :=
  lucasCert 1623628723 2 [(2,1),(3,1),(4507,1),(60041,1)] ⟨pc_2,pc_3,pc_4507,pc_60041,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1635036539 : Nat.Prime 1635036539 :=
  lucasCert 1635036539 2 [(2,1),(53,1),(15424873,1)] ⟨pc_2,pc_53,pc_15424873,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_2004902093 : Nat.Prime 2004902093 :=
  lucasCert 2004902093 2 [(2,2),(501225523,1)] ⟨pc_2,pc_501225523,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_3491971393 : Nat.Prime 3491971393 :=
  lucasCert 3491971393 5 [(2,6),(3,1),(7,1),(13,1),(19,1),(67,1),(157,1)] ⟨pc_2,pc_3,pc_7,pc_13,pc_19,pc_67,pc_157,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_3733254989 : Nat.Prime 3733254989 :=
  lucasCert 3733254989 2 [(2,2),(257,1),(433,1),(8387,1)] ⟨pc_2,pc_257,pc_433,pc_8387,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_3893111107 : Nat.Prime 3893111107 :=
  lucasCert 3893111107 3 [(2,1),(3,1),(59,1),(10997489,1)] ⟨pc_2,pc_3,pc_59,pc_10997489,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_4320317917 : Nat.Prime 4320317917 :=
  lucasCert 4320317917 5 [(2,2),(3,2),(17,1),(239,1),(29537,1)] ⟨pc_2,pc_3,pc_17,pc_239,pc_29537,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_5310162397 : Nat.Prime 5310162397 :=
  lucasCert 5310162397 5 [(2,2),(3,2),(7,1),(11,1),(41,1),(46723,1)] ⟨pc_2,pc_3,pc_7,pc_11,pc_41,pc_46723,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_5355904189 : Nat.Prime 5355904189 :=
  lucasCert 5355904189 2 [(2,2),(3,1),(53,1),(61,1),(138053,1)] ⟨pc_2,pc_3,pc_53,pc_61,pc_138053,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_6054160067 : Nat.Prime 6054160067 :=
  lucasCert 6054160067 2 [(2,1),(31,1),(67,1),(1457429,1)] ⟨pc_2,pc_31,pc_67,pc_1457429,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_6371318651 : Nat.Prime 6371318651 :=
  lucasCert 6371318651 2 [(2,1),(5,2),(17,1),(89,1),(84221,1)] ⟨pc_2,pc_5,pc_17,pc_89,pc_84221,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_6469693291 : Nat.Prime 6469693291 :=
  lucasCert 6469693291 3 [(2,1),(3,3),(5,1),(2677,1),(8951,1)] ⟨pc_2,pc_3,pc_5,pc_2677,pc_8951,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_6723262367 : Nat.Prime 6723262367 :=
  lucasCert 6723262367 5 [(2,1),(19,1),(139,1),(1272863,1)] ⟨pc_2,pc_19,pc_139,pc_1272863,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_7020117007 : Nat.Prime 7020117007 :=
  lucasCert 7020117007 6 [(2,1),(3,1),(7,2),(41,1),(59,1),(9871,1)] ⟨pc_2,pc_3,pc_7,pc_41,pc_59,pc_9871,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_7318846039 : Nat.Prime 7318846039 :=
  lucasCert 7318846039 3 [(2,1),(3,1),(7,1),(2087,1),(83497,1)] ⟨pc_2,pc_3,pc_7,pc_2087,pc_83497,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_7391410547 : Nat.Prime 7391410547 :=
  lucasCert 7391410547 2 [(2,1),(13,1),(41,1),(6933781,1)] ⟨pc_2,pc_13,pc_41,pc_6933781,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_8870900023 : Nat.Prime 8870900023 :=
  lucasCert 8870900023 3 [(2,1),(3,2),(492827779,1)] ⟨pc_2,pc_3,pc_492827779,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_9612634319 : Nat.Prime 9612634319 :=
  lucasCert 9612634319 7 [(2,1),(7,1),(19,1),(31,1),(67,1),(127,1),(137,1)] ⟨pc_2,pc_7,pc_19,pc_31,pc_67,pc_127,pc_137,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_15130395803 : Nat.Prime 15130395803 :=
  lucasCert 15130395803 2 [(2,1),(227,1),(1231,1),(27073,1)] ⟨pc_2,pc_227,pc_1231,pc_27073,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_16885865063 : Nat.Prime 16885865063 :=
  lucasCert 16885865063 5 [(2,1),(11,1),(811,1),(946411,1)] ⟨pc_2,pc_11,pc_811,pc_946411,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_20069444389 : Nat.Prime 20069444389 :=
  lucasCert 20069444389 2 [(2,2),(3,1),(7,1),(139,1),(1718863,1)] ⟨pc_2,pc_3,pc_7,pc_139,pc_1718863,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_24144033973 : Nat.Prime 24144033973 :=
  lucasCert 24144033973 5 [(2,2),(3,1),(67,1),(30029893,1)] ⟨pc_2,pc_3,pc_67,pc_30029893,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_32910231839 : Nat.Prime 32910231839 :=
  lucasCert 32910231839 7 [(2,1),(11,1),(1495919629,1)] ⟨pc_2,pc_11,pc_1495919629,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_33906754487 : Nat.Prime 33906754487 :=
  lucasCert 33906754487 5 [(2,1),(11,1),(59,1),(167,1),(156421,1)] ⟨pc_2,pc_11,pc_59,pc_167,pc_156421,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_34059819347 : Nat.Prime 34059819347 :=
  lucasCert 34059819347 2 [(2,1),(7,2),(37,1),(43,1),(218447,1)] ⟨pc_2,pc_7,pc_37,pc_43,pc_218447,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_37399471903 : Nat.Prime 37399471903 :=
  lucasCert 37399471903 3 [(2,1),(3,3),(13,1),(19,1),(97,1),(137,1),(211,1)] ⟨pc_2,pc_3,pc_13,pc_19,pc_97,pc_137,pc_211,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_50094744649 : Nat.Prime 50094744649 :=
  lucasCert 50094744649 7 [(2,3),(3,1),(13,1),(23,1),(307,1),(22739,1)] ⟨pc_2,pc_3,pc_13,pc_23,pc_307,pc_22739,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_56349123143 : Nat.Prime 56349123143 :=
  lucasCert 56349123143 5 [(2,1),(13,1),(3671,1),(590377,1)] ⟨pc_2,pc_13,pc_3671,pc_590377,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_56707136483 : Nat.Prime 56707136483 :=
  lucasCert 56707136483 2 [(2,1),(577,1),(49139633,1)] ⟨pc_2,pc_577,pc_49139633,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_60398117107 : Nat.Prime 60398117107 :=
  lucasCert 60398117107 2 [(2,1),(3,1),(17,1),(4093,1),(144671,1)] ⟨pc_2,pc_3,pc_17,pc_4093,pc_144671,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_76901074553 : Nat.Prime 76901074553 :=
  lucasCert 76901074553 3 [(2,3),(9612634319,1)] ⟨pc_2,pc_9612634319,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_82400675353 : Nat.Prime 82400675353 :=
  lucasCert 82400675353 5 [(2,3),(3,1),(8999,1),(381527,1)] ⟨pc_2,pc_3,pc_8999,pc_381527,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_82452645943 : Nat.Prime 82452645943 :=
  lucasCert 82452645943 3 [(2,1),(3,1),(43,1),(319583899,1)] ⟨pc_2,pc_3,pc_43,pc_319583899,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_89823578197 : Nat.Prime 89823578197 :=
  lucasCert 89823578197 2 [(2,2),(3,1),(11,1),(661,1),(1029473,1)] ⟨pc_2,pc_3,pc_11,pc_661,pc_1029473,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_106991185981 : Nat.Prime 106991185981 :=
  lucasCert 106991185981 6 [(2,2),(3,1),(5,1),(7,1),(31,2),(265079,1)] ⟨pc_2,pc_3,pc_5,pc_7,pc_31,pc_265079,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_135826010503 : Nat.Prime 135826010503 :=
  lucasCert 135826010503 5 [(2,1),(3,1),(7,2),(13,1),(727,1),(48883,1)] ⟨pc_2,pc_3,pc_7,pc_13,pc_727,pc_48883,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_150545964367 : Nat.Prime 150545964367 :=
  lucasCert 150545964367 3 [(2,1),(3,3),(7,1),(1531,1),(260137,1)] ⟨pc_2,pc_3,pc_7,pc_1531,pc_260137,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_175051697399 : Nat.Prime 175051697399 :=
  lucasCert 175051697399 13 [(2,1),(59,1),(1483488961,1)] ⟨pc_2,pc_59,pc_1483488961,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_200560490197 : Nat.Prime 200560490197 :=
  lucasCert 200560490197 2 [(2,2),(3,1),(11,1),(311,1),(4885523,1)] ⟨pc_2,pc_3,pc_11,pc_311,pc_4885523,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_203755023803 : Nat.Prime 203755023803 :=
  lucasCert 203755023803 2 [(2,1),(11,1),(19373,1),(478067,1)] ⟨pc_2,pc_11,pc_19373,pc_478067,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_227005964161 : Nat.Prime 227005964161 :=
  lucasCert 227005964161 13 [(2,7),(3,1),(5,1),(6547,1),(18059,1)] ⟨pc_2,pc_3,pc_5,pc_6547,pc_18059,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_250112695067 : Nat.Prime 250112695067 :=
  lucasCert 250112695067 2 [(2,1),(13,1),(113,1),(85130257,1)] ⟨pc_2,pc_13,pc_113,pc_85130257,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_263613756859 : Nat.Prime 263613756859 :=
  lucasCert 263613756859 2 [(2,1),(3,1),(463,1),(883,1),(107467,1)] ⟨pc_2,pc_3,pc_463,pc_883,pc_107467,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_342321366979 : Nat.Prime 342321366979 :=
  lucasCert 342321366979 2 [(2,1),(3,2),(67,1),(283848563,1)] ⟨pc_2,pc_3,pc_67,pc_283848563,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_350103394799 : Nat.Prime 350103394799 :=
  lucasCert 350103394799 7 [(2,1),(175051697399,1)] ⟨pc_2,pc_175051697399,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_543304042013 : Nat.Prime 543304042013 :=
  lucasCert 543304042013 2 [(2,2),(135826010503,1)] ⟨pc_2,pc_135826010503,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_967555446493 : Nat.Prime 967555446493 :=
  lucasCert 967555446493 7 [(2,2),(3,1),(19,1),(26153,1),(162263,1)] ⟨pc_2,pc_3,pc_19,pc_26153,pc_162263,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1215324858247 : Nat.Prime 1215324858247 :=
  lucasCert 1215324858247 3 [(2,1),(3,1),(98779,1),(2050579,1)] ⟨pc_2,pc_3,pc_98779,pc_2050579,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1236157873123 : Nat.Prime 1236157873123 :=
  lucasCert 1236157873123 2 [(2,1),(3,1),(59,1),(3491971393,1)] ⟨pc_2,pc_3,pc_59,pc_3491971393,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1928464858787 : Nat.Prime 1928464858787 :=
  lucasCert 1928464858787 2 [(2,1),(29,1),(109,1),(305040313,1)] ⟨pc_2,pc_29,pc_109,pc_305040313,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_2019870364751 : Nat.Prime 2019870364751 :=
  lucasCert 2019870364751 7 [(2,1),(5,3),(7,1),(1154211637,1)] ⟨pc_2,pc_5,pc_7,pc_1154211637,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_2242384499783 : Nat.Prime 2242384499783 :=
  lucasCert 2242384499783 10 [(2,1),(7,1),(47,1),(199,1),(17125021,1)] ⟨pc_2,pc_7,pc_47,pc_199,pc_17125021,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_2644726849987 : Nat.Prime 2644726849987 :=
  lucasCert 2644726849987 2 [(2,1),(3,1),(13,1),(33906754487,1)] ⟨pc_2,pc_3,pc_13,pc_33906754487,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_3870221785973 : Nat.Prime 3870221785973 :=
  lucasCert 3870221785973 2 [(2,2),(967555446493,1)] ⟨pc_2,pc_967555446493,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_4075100476061 : Nat.Prime 4075100476061 :=
  lucasCert 4075100476061 2 [(2,2),(5,1),(203755023803,1)] ⟨pc_2,pc_5,pc_203755023803,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_4551121665511 : Nat.Prime 4551121665511 :=
  lucasCert 4551121665511 6 [(2,1),(3,1),(5,1),(7,2),(14479,1),(213827,1)] ⟨pc_2,pc_3,pc_5,pc_7,pc_14479,pc_213827,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_5002253901341 : Nat.Prime 5002253901341 :=
  lucasCert 5002253901341 2 [(2,2),(5,1),(250112695067,1)] ⟨pc_2,pc_5,pc_250112695067,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_7420738134871 : Nat.Prime 7420738134871 :=
  lucasCert 7420738134871 3 [(2,1),(3,2),(5,1),(82452645943,1)] ⟨pc_2,pc_3,pc_5,pc_82452645943,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_8620318765627 : Nat.Prime 8620318765627 :=
  lucasCert 8620318765627 2 [(2,1),(3,1),(1123,1),(21323,1),(59999,1)] ⟨pc_2,pc_3,pc_1123,pc_21323,pc_59999,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_9914609011189 : Nat.Prime 9914609011189 :=
  lucasCert 9914609011189 6 [(2,2),(3,1),(7,2),(887,1),(19009673,1)] ⟨pc_2,pc_3,pc_7,pc_887,pc_19009673,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_13457716227127 : Nat.Prime 13457716227127 :=
  lucasCert 13457716227127 3 [(2,1),(3,3),(677,1),(368119597,1)] ⟨pc_2,pc_3,pc_677,pc_368119597,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_14237150196539 : Nat.Prime 14237150196539 :=
  lucasCert 14237150196539 2 [(2,1),(2008697,1),(3543877,1)] ⟨pc_2,pc_2008697,pc_3543877,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_21448615567823 : Nat.Prime 21448615567823 :=
  lucasCert 21448615567823 5 [(2,1),(73,1),(83,1),(199,1),(607,1),(14653,1)] ⟨pc_2,pc_73,pc_83,pc_199,pc_607,pc_14653,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_23221330715839 : Nat.Prime 23221330715839 :=
  lucasCert 23221330715839 3 [(2,1),(3,1),(3870221785973,1)] ⟨pc_2,pc_3,pc_3870221785973,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_28310204190137 : Nat.Prime 28310204190137 :=
  lucasCert 28310204190137 5 [(2,3),(11,1),(16661,1),(19308977,1)] ⟨pc_2,pc_11,pc_16661,pc_19308977,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_31677528930689 : Nat.Prime 31677528930689 :=
  lucasCert 31677528930689 3 [(2,7),(67,1),(311,1),(11876983,1)] ⟨pc_2,pc_67,pc_311,pc_11876983,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_40616821831433 : Nat.Prime 40616821831433 :=
  lucasCert 40616821831433 3 [(2,3),(7,1),(11,1),(79,1),(834637963,1)] ⟨pc_2,pc_7,pc_11,pc_79,pc_834637963,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_57958195560649 : Nat.Prime 57958195560649 :=
  lucasCert 57958195560649 7 [(2,3),(3,1),(257,1),(32429,1),(289759,1)] ⟨pc_2,pc_3,pc_257,pc_32429,pc_289759,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_59675703581303 : Nat.Prime 59675703581303 :=
  lucasCert 59675703581303 5 [(2,1),(4744423,1),(6289037,1)] ⟨pc_2,pc_4744423,pc_6289037,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_63406455024013 : Nat.Prime 63406455024013 :=
  lucasCert 63406455024013 2 [(2,2),(3,1),(17657,1),(299250793,1)] ⟨pc_2,pc_3,pc_17657,pc_299250793,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_64510503454231 : Nat.Prime 64510503454231 :=
  lucasCert 64510503454231 7 [(2,1),(3,1),(5,1),(23,1),(185813,1),(503159,1)] ⟨pc_2,pc_3,pc_5,pc_23,pc_185813,pc_503159,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_113225098050191 : Nat.Prime 113225098050191 :=
  lucasCert 113225098050191 7 [(2,1),(5,1),(7,1),(67,1),(719,1),(33576929,1)] ⟨pc_2,pc_5,pc_7,pc_67,pc_719,pc_33576929,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_199320102751547 : Nat.Prime 199320102751547 :=
  lucasCert 199320102751547 5 [(2,1),(7,1),(14237150196539,1)] ⟨pc_2,pc_7,pc_14237150196539,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_232584025649219 : Nat.Prime 232584025649219 :=
  lucasCert 232584025649219 2 [(2,1),(443,1),(25309,1),(10372207,1)] ⟨pc_2,pc_443,pc_25309,pc_10372207,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_279642149495041 : Nat.Prime 279642149495041 :=
  lucasCert 279642149495041 13 [(2,8),(3,1),(5,1),(19,1),(31,1),(123639179,1)] ⟨pc_2,pc_3,pc_5,pc_19,pc_31,pc_123639179,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_304250263527281 : Nat.Prime 304250263527281 :=
  lucasCert 304250263527281 6 [(2,4),(5,1),(7,1),(543304042013,1)] ⟨pc_2,pc_5,pc_7,pc_543304042013,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_334255119830369 : Nat.Prime 334255119830369 :=
  lucasCert 334255119830369 3 [(2,5),(11,1),(43,1),(89,1),(248128667,1)] ⟨pc_2,pc_11,pc_43,pc_89,pc_248128667,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_437575018914611 : Nat.Prime 437575018914611 :=
  lucasCert 437575018914611 2 [(2,1),(5,1),(10067,1),(25411,1),(171053,1)] ⟨pc_2,pc_5,pc_10067,pc_25411,pc_171053,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_455856201132863 : Nat.Prime 455856201132863 :=
  lucasCert 455856201132863 5 [(2,1),(42923,1),(5310162397,1)] ⟨pc_2,pc_42923,pc_5310162397,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1569352383091963 : Nat.Prime 1569352383091963 :=
  lucasCert 1569352383091963 2 [(2,1),(3,2),(7,2),(61043,1),(29148487,1)] ⟨pc_2,pc_3,pc_7,pc_61043,pc_29148487,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1727218490417111 : Nat.Prime 1727218490417111 :=
  lucasCert 1727218490417111 23 [(2,1),(5,1),(997,1),(1009,1),(171696307,1)] ⟨pc_2,pc_5,pc_997,pc_1009,pc_171696307,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_3308077166596711 : Nat.Prime 3308077166596711 :=
  lucasCert 3308077166596711 3 [(2,1),(3,1),(5,1),(31,1),(97,1),(239,1),(271,1),(566179,1)] ⟨pc_2,pc_3,pc_5,pc_31,pc_97,pc_239,pc_271,pc_566179,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_6454726555351237 : Nat.Prime 6454726555351237 :=
  lucasCert 6454726555351237 2 [(2,2),(3,1),(19,1),(28310204190137,1)] ⟨pc_2,pc_3,pc_19,pc_28310204190137,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_10416709020617573 : Nat.Prime 10416709020617573 :=
  lucasCert 10416709020617573 2 [(2,2),(23,1),(113225098050191,1)] ⟨pc_2,pc_23,pc_113225098050191,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_13082761331670077 : Nat.Prime 13082761331670077 :=
  lucasCert 13082761331670077 2 [(2,2),(23,2),(2297,1),(34487,1),(78049,1)] ⟨pc_2,pc_23,pc_2297,pc_34487,pc_78049,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_15252817429830887 : Nat.Prime 15252817429830887 :=
  lucasCert 15252817429830887 5 [(2,1),(311,1),(11251,1),(46229,1),(47147,1)] ⟨pc_2,pc_311,pc_11251,pc_46229,pc_47147,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_27207847494824527 : Nat.Prime 27207847494824527 :=
  lucasCert 27207847494824527 3 [(2,1),(3,2),(827,1),(1006751,1),(1815491,1)] ⟨pc_2,pc_3,pc_827,pc_1006751,pc_1815491,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_27425050702509731 : Nat.Prime 27425050702509731 :=
  lucasCert 27425050702509731 2 [(2,1),(5,1),(25633,1),(106991185981,1)] ⟨pc_2,pc_5,pc_25633,pc_106991185981,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_27560481657312133 : Nat.Prime 27560481657312133 :=
  lucasCert 27560481657312133 5 [(2,2),(3,2),(23,1),(67,1),(213217,1),(2330021,1)] ⟨pc_2,pc_3,pc_23,pc_67,pc_213217,pc_2330021,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_32003707274287421 : Nat.Prime 32003707274287421 :=
  lucasCert 32003707274287421 2 [(2,2),(5,1),(7,1),(338263,1),(675799331,1)] ⟨pc_2,pc_5,pc_7,pc_338263,pc_675799331,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_33200404071935329 : Nat.Prime 33200404071935329 :=
  lucasCert 33200404071935329 14 [(2,5),(3,4),(47,1),(73,1),(3733254989,1)] ⟨pc_2,pc_3,pc_47,pc_73,pc_3733254989,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_39278044287207769 : Nat.Prime 39278044287207769 :=
  lucasCert 39278044287207769 11 [(2,3),(3,1),(7,1),(1553,1),(150545964367,1)] ⟨pc_2,pc_3,pc_7,pc_1553,pc_150545964367,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_39438815024936087 : Nat.Prime 39438815024936087 :=
  lucasCert 39438815024936087 5 [(2,1),(311,1),(63406455024013,1)] ⟨pc_2,pc_311,pc_63406455024013,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_44095120271519089 : Nat.Prime 44095120271519089 :=
  lucasCert 44095120271519089 7 [(2,4),(3,1),(29,1),(31677528930689,1)] ⟨pc_2,pc_3,pc_29,pc_31677528930689,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_59755842971954879 : Nat.Prime 59755842971954879 :=
  lucasCert 59755842971954879 7 [(2,1),(7,1),(199,1),(21448615567823,1)] ⟨pc_2,pc_7,pc_199,pc_21448615567823,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_101504616502501061 : Nat.Prime 101504616502501061 :=
  lucasCert 101504616502501061 2 [(2,2),(5,1),(19,1),(101,1),(2644726849987,1)] ⟨pc_2,pc_5,pc_19,pc_101,pc_2644726849987,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_269813103736185341 : Nat.Prime 269813103736185341 :=
  lucasCert 269813103736185341 2 [(2,2),(5,1),(17,1),(3089,1),(304127,1),(844717,1)] ⟨pc_2,pc_5,pc_17,pc_3089,pc_304127,pc_844717,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_480084225160965599 : Nat.Prime 480084225160965599 :=
  lucasCert 480084225160965599 11 [(2,1),(97,1),(179,1),(233,1),(263,1),(225606187,1)] ⟨pc_2,pc_97,pc_179,pc_233,pc_263,pc_225606187,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_614889782588491517 : Nat.Prime 614889782588491517 :=
  lucasCert 614889782588491517 2 [(2,2),(89,1),(1727218490417111,1)] ⟨pc_2,pc_89,pc_1727218490417111,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_960168450321931199 : Nat.Prime 960168450321931199 :=
  lucasCert 960168450321931199 13 [(2,1),(480084225160965599,1)] ⟨pc_2,pc_480084225160965599,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1481095075334226593 : Nat.Prime 1481095075334226593 :=
  lucasCert 1481095075334226593 3 [(2,5),(199,1),(232584025649219,1)] ⟨pc_2,pc_199,pc_232584025649219,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_4348569320621364899 : Nat.Prime 4348569320621364899 :=
  lucasCert 4348569320621364899 2 [(2,1),(1487,1),(1148437,1),(1273204771,1)] ⟨pc_2,pc_1487,pc_1148437,pc_1273204771,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_4975329508829629811 : Nat.Prime 4975329508829629811 :=
  lucasCert 4975329508829629811 2 [(2,1),(5,1),(7,1),(11740049,1),(6054160067,1)] ⟨pc_2,pc_5,pc_7,pc_11740049,pc_6054160067,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_5731024160642353637 : Nat.Prime 5731024160642353637 :=
  lucasCert 5731024160642353637 2 [(2,2),(7,1),(449,1),(455856201132863,1)] ⟨pc_2,pc_7,pc_449,pc_455856201132863,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_7882563686054313271 : Nat.Prime 7882563686054313271 :=
  lucasCert 7882563686054313271 3 [(2,1),(3,1),(5,1),(7,1),(17,1),(37,1),(59675703581303,1)] ⟨pc_2,pc_3,pc_5,pc_7,pc_17,pc_37,pc_59675703581303,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_10187077681403664809 : Nat.Prime 10187077681403664809 :=
  lucasCert 10187077681403664809 3 [(2,3),(13,1),(19,1),(56410933,1),(91390151,1)] ⟨pc_2,pc_13,pc_19,pc_56410933,pc_91390151,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_14148080697308754041 : Nat.Prime 14148080697308754041 :=
  lucasCert 14148080697308754041 3 [(2,3),(5,1),(13,1),(27207847494824527,1)] ⟨pc_2,pc_5,pc_13,pc_27207847494824527,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_32433298565759529467 : Nat.Prime 32433298565759529467 :=
  lucasCert 32433298565759529467 5 [(2,1),(7,1),(199,1),(1987,1),(15823,1),(370274081,1)] ⟨pc_2,pc_7,pc_199,pc_1987,pc_15823,pc_370274081,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_32589158477190044789 : Nat.Prime 32589158477190044789 :=
  lucasCert 32589158477190044789 2 [(2,2),(29,1),(61,1),(67,1),(10789,1),(6371318651,1)] ⟨pc_2,pc_29,pc_61,pc_67,pc_10789,pc_6371318651,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_78825636860543132711 : Nat.Prime 78825636860543132711 :=
  lucasCert 78825636860543132711 7 [(2,1),(5,1),(7882563686054313271,1)] ⟨pc_2,pc_5,pc_7882563686054313271,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_212372265922327639967 : Nat.Prime 212372265922327639967 :=
  lucasCert 212372265922327639967 5 [(2,1),(1777,1),(59755842971954879,1)] ⟨pc_2,pc_1777,pc_59755842971954879,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_261397030391404055173 : Nat.Prime 261397030391404055173 :=
  lucasCert 261397030391404055173 5 [(2,2),(3,2),(53,1),(3373,1),(40616821831433,1)] ⟨pc_2,pc_3,pc_53,pc_3373,pc_40616821831433,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_711388911358374445901 : Nat.Prime 711388911358374445901 :=
  lucasCert 711388911358374445901 3 [(2,2),(5,2),(11,1),(191,1),(257,1),(263,1),(50094744649,1)] ⟨pc_2,pc_5,pc_11,pc_191,pc_257,pc_263,pc_50094744649,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1922760350154212639131 : Nat.Prime 1922760350154212639131 :=
  lucasCert 1922760350154212639131 2 [(2,1),(3,2),(5,1),(1265200439,1),(16885865063,1)] ⟨pc_2,pc_3,pc_5,pc_1265200439,pc_16885865063,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_2148650285001393320503 : Nat.Prime 2148650285001393320503 :=
  lucasCert 2148650285001393320503 3 [(2,1),(3,1),(541,1),(74619019,1),(8870900023,1)] ⟨pc_2,pc_3,pc_541,pc_74619019,pc_8870900023,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_7587124995441457093571 : Nat.Prime 7587124995441457093571 :=
  lucasCert 7587124995441457093571 2 [(2,1),(5,1),(27529,1),(27560481657312133,1)] ⟨pc_2,pc_5,pc_27529,pc_27560481657312133,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_96114250001893032112787 : Nat.Prime 96114250001893032112787 :=
  lucasCert 96114250001893032112787 2 [(2,1),(11,1),(41,1),(469400963,1),(227005964161,1)] ⟨pc_2,pc_11,pc_41,pc_469400963,pc_227005964161,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_100913142982420526458823 : Nat.Prime 100913142982420526458823 :=
  lucasCert 100913142982420526458823 5 [(2,1),(11,1),(17,1),(47,1),(61,1),(13998077,1),(6723262367,1)] ⟨pc_2,pc_11,pc_17,pc_47,pc_61,pc_13998077,pc_6723262367,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_117288381359406970983379 : Nat.Prime 117288381359406970983379 :=
  lucasCert 117288381359406970983379 2 [(2,1),(3,1),(192583,1),(101504616502501061,1)] ⟨pc_2,pc_3,pc_192583,pc_101504616502501061,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_248988425706322964324363 : Nat.Prime 248988425706322964324363 :=
  lucasCert 248988425706322964324363 5 [(2,1),(7,1),(149,1),(1167937,1),(2527981,1),(40427011,1)] ⟨pc_2,pc_7,pc_149,pc_1167937,pc_2527981,pc_40427011,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1399619333603998131929231 : Nat.Prime 1399619333603998131929231 :=
  lucasCert 1399619333603998131929231 7 [(2,1),(5,1),(17,1),(24631051,1),(334255119830369,1)] ⟨pc_2,pc_5,pc_17,pc_24631051,pc_334255119830369,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1480776456477178384550189 : Nat.Prime 1480776456477178384550189 :=
  lucasCert 1480776456477178384550189 3 [(2,2),(23,1),(409781,1),(39278044287207769,1)] ⟨pc_2,pc_23,pc_409781,pc_39278044287207769,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1722252422271579007135199 : Nat.Prime 1722252422271579007135199 :=
  lucasCert 1722252422271579007135199 11 [(2,1),(4320317917,1),(199320102751547,1)] ⟨pc_2,pc_4320317917,pc_199320102751547,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1889608166820939977348093 : Nat.Prime 1889608166820939977348093 :=
  lucasCert 1889608166820939977348093 2 [(2,2),(13,1),(461,1),(78825636860543132711,1)] ⟨pc_2,pc_13,pc_461,pc_78825636860543132711,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_2416635343963025112235613 : Nat.Prime 2416635343963025112235613 :=
  lucasCert 2416635343963025112235613 2 [(2,2),(271,1),(389,1),(5731024160642353637,1)] ⟨pc_2,pc_271,pc_389,pc_5731024160642353637,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_6361011257003954833093961 : Nat.Prime 6361011257003954833093961 :=
  lucasCert 6361011257003954833093961 6 [(2,3),(5,1),(31,1),(37,1),(1189627,1),(4043821,1),(28820401,1)] ⟨pc_2,pc_5,pc_31,pc_37,pc_1189627,pc_4043821,pc_28820401,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_7858321551080267055879179 : Nat.Prime 7858321551080267055879179 :=
  lucasCert 7858321551080267055879179 2 [(2,1),(11,1),(644101,1),(339176441,1),(1635036539,1)] ⟨pc_2,pc_11,pc_644101,pc_339176441,pc_1635036539,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_8305478288582200200237527 : Nat.Prime 8305478288582200200237527 :=
  lucasCert 8305478288582200200237527 5 [(2,1),(71,1),(21031,1),(962257,1),(1012147,1),(2855497,1)] ⟨pc_2,pc_71,pc_21031,pc_962257,pc_1012147,pc_2855497,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_10003275339293693665476313 : Nat.Prime 10003275339293693665476313 :=
  lucasCert 10003275339293693665476313 7 [(2,3),(3,1),(11,2),(101,1),(8929,1),(17922623,1),(213117859,1)] ⟨pc_2,pc_3,pc_11,pc_101,pc_8929,pc_17922623,pc_213117859,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_12734374870529046650977631 : Nat.Prime 12734374870529046650977631 :=
  lucasCert 12734374870529046650977631 11 [(2,1),(5,1),(173,1),(6311,1),(9661,1),(457267,1),(264022783,1)] ⟨pc_2,pc_5,pc_173,pc_6311,pc_9661,pc_457267,pc_264022783,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_13588769960395679052238201 : Nat.Prime 13588769960395679052238201 :=
  lucasCert 13588769960395679052238201 11 [(2,3),(3,1),(5,2),(7,1),(1493,1),(966409,1),(2242384499783,1)] ⟨pc_2,pc_3,pc_5,pc_7,pc_1493,pc_966409,pc_2242384499783,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_77623118637820325707253209 : Nat.Prime 77623118637820325707253209 :=
  lucasCert 77623118637820325707253209 13 [(2,3),(3,1),(7391410547,1),(437575018914611,1)] ⟨pc_2,pc_3,pc_7391410547,pc_437575018914611,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_99682835956232008902942269 : Nat.Prime 99682835956232008902942269 :=
  lucasCert 99682835956232008902942269 2 [(2,2),(7,2),(103,1),(1747,1),(1801,1),(1569352383091963,1)] ⟨pc_2,pc_7,pc_103,pc_1747,pc_1801,pc_1569352383091963,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_318316035921915749441864453 : Nat.Prime 318316035921915749441864453 :=
  lucasCert 318316035921915749441864453 2 [(2,2),(13,1),(263613756859,1),(23221330715839,1)] ⟨pc_2,pc_13,pc_263613756859,pc_23221330715839,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_382267147368358876866677063 : Nat.Prime 382267147368358876866677063 :=
  lucasCert 382267147368358876866677063 5 [(2,1),(97,1),(281,1),(2131,1),(163960837,1),(20069444389,1)] ⟨pc_2,pc_97,pc_281,pc_2131,pc_163960837,pc_20069444389,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_557940830126698960967415493 : Nat.Prime 557940830126698960967415493 :=
  lucasCert 557940830126698960967415493 2 [(2,2),(3,2),(17,1),(2243,1),(1160943613,1),(350103394799,1)] ⟨pc_2,pc_3,pc_17,pc_2243,pc_1160943613,pc_350103394799,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_2220546437755582554122932639 : Nat.Prime 2220546437755582554122932639 :=
  lucasCert 2220546437755582554122932639 3 [(2,1),(3,2),(59,1),(7901,1),(8269,1),(32003707274287421,1)] ⟨pc_2,pc_3,pc_59,pc_7901,pc_8269,pc_32003707274287421,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_26813706394505607565825704619 : Nat.Prime 26813706394505607565825704619 :=
  lucasCert 26813706394505607565825704619 2 [(2,1),(3,1),(257,1),(66523,1),(261397030391404055173,1)] ⟨pc_2,pc_3,pc_257,pc_66523,pc_261397030391404055173,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_40729680599249024150621323549 : Nat.Prime 40729680599249024150621323549 :=
  lucasCert 40729680599249024150621323549 6 [(2,2),(3,1),(13,1),(107,1),(281,1),(645245437,1),(13457716227127,1)] ⟨pc_2,pc_3,pc_13,pc_107,pc_281,pc_645245437,pc_13457716227127,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_71985620631820149596307578957 : Nat.Prime 71985620631820149596307578957 :=
  lucasCert 71985620631820149596307578957 2 [(2,2),(7,1),(70223,1),(7318846039,1),(5002253901341,1)] ⟨pc_2,pc_7,pc_70223,pc_7318846039,pc_5002253901341,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_122049815837419282165390090099 : Nat.Prime 122049815837419282165390090099 :=
  lucasCert 122049815837419282165390090099 2 [(2,1),(3,4),(109,1),(911,1),(7587124995441457093571,1)] ⟨pc_2,pc_3,pc_109,pc_911,pc_7587124995441457093571,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_150947018484498281873727621311 : Nat.Prime 150947018484498281873727621311 :=
  lucasCert 150947018484498281873727621311 7 [(2,1),(5,1),(342321366979,1),(44095120271519089,1)] ⟨pc_2,pc_5,pc_342321366979,pc_44095120271519089,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1803003205921228631017417660663 : Nat.Prime 1803003205921228631017417660663 :=
  lucasCert 1803003205921228631017417660663 3 [(2,1),(3,1),(60398117107,1),(4975329508829629811,1)] ⟨pc_2,pc_3,pc_60398117107,pc_4975329508829629811,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_3155631092239667886081817960727 : Nat.Prime 3155631092239667886081817960727 :=
  lucasCert 3155631092239667886081817960727 5 [(2,1),(3319,1),(14657431,1),(32433298565759529467,1)] ⟨pc_2,pc_3319,pc_14657431,pc_32433298565759529467,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_3217644767340672907899084554281 : Nat.Prime 3217644767340672907899084554281 :=
  lucasCert 3217644767340672907899084554281 13 [(2,3),(3,1),(5,1),(26813706394505607565825704619,1)] ⟨pc_2,pc_3,pc_5,pc_26813706394505607565825704619,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_15238697562692258267413214439433 : Nat.Prime 15238697562692258267413214439433 :=
  lucasCert 15238697562692258267413214439433 10 [(2,3),(3,1),(11,1),(151,1),(382267147368358876866677063,1)] ⟨pc_2,pc_3,pc_11,pc_151,pc_382267147368358876866677063,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_62783087087225533877243123124427 : Nat.Prime 62783087087225533877243123124427 :=
  lucasCert 62783087087225533877243123124427 2 [(2,1),(3,1),(1259873,1),(8305478288582200200237527,1)] ⟨pc_2,pc_3,pc_1259873,pc_8305478288582200200237527,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_267064515689275851355624017992987 : Nat.Prime 267064515689275851355624017992987 :=
  lucasCert 267064515689275851355624017992987 2 [(2,1),(7,1),(89823578197,1),(212372265922327639967,1)] ⟨pc_2,pc_7,pc_89823578197,pc_212372265922327639967,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_4462525502145346918453138055198947 : Nat.Prime 4462525502145346918453138055198947 :=
  lucasCert 4462525502145346918453138055198947 2 [(2,1),(3,1),(11,1),(1673489,1),(4075100476061,1),(9914609011189,1)] ⟨pc_2,pc_3,pc_11,pc_1673489,pc_4075100476061,pc_9914609011189,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_23768741896345550770650537601358411 : Nat.Prime 23768741896345550770650537601358411 :=
  lucasCert 23768741896345550770650537601358411 2 [(2,1),(5,1),(433,1),(52408429,1),(1623628723,1),(64510503454231,1)] ⟨pc_2,pc_5,pc_433,pc_52408429,pc_1623628723,pc_64510503454231,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_451842220687850914653050589269181293 : Nat.Prime 451842220687850914653050589269181293 :=
  lucasCert 451842220687850914653050589269181293 2 [(2,2),(11,1),(19,1),(5355904189,1),(100913142982420526458823,1)] ⟨pc_2,pc_11,pc_19,pc_5355904189,pc_100913142982420526458823,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_464845976793817852827108083613257509 : Nat.Prime 464845976793817852827108083613257509 :=
  lucasCert 464845976793817852827108083613257509 10 [(2,2),(3,1),(617,1),(62783087087225533877243123124427,1)] ⟨pc_2,pc_3,pc_617,pc_62783087087225533877243123124427,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_903684441375701829306101178538362587 : Nat.Prime 903684441375701829306101178538362587 :=
  lucasCert 903684441375701829306101178538362587 2 [(2,1),(451842220687850914653050589269181293,1)] ⟨pc_2,pc_451842220687850914653050589269181293,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1557485598025404893321624431995317909 : Nat.Prime 1557485598025404893321624431995317909 :=
  lucasCert 1557485598025404893321624431995317909 2 [(2,2),(3083,1),(3767,1),(40111,1),(3097907,1),(269813103736185341,1)] ⟨pc_2,pc_3083,pc_3767,pc_40111,pc_3097907,pc_269813103736185341,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_2305567963945518424753102147331756173 : Nat.Prime 2305567963945518424753102147331756173 :=
  lucasCert 2305567963945518424753102147331756173 2 [(2,2),(3,2),(17,1),(839,1),(1858033,1),(2416635343963025112235613,1)] ⟨pc_2,pc_3,pc_17,pc_839,pc_1858033,pc_2416635343963025112235613,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_13409520240317157522303669083950562551 : Nat.Prime 13409520240317157522303669083950562551 :=
  lucasCert 13409520240317157522303669083950562551 3 [(2,1),(3,1),(5,2),(7020117007,1),(12734374870529046650977631,1)] ⟨pc_2,pc_3,pc_5,pc_7020117007,pc_12734374870529046650977631,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_232862364358497360900063316880507363303 : Nat.Prime 232862364358497360900063316880507363303 :=
  lucasCert 232862364358497360900063316880507363303 5 [(2,1),(29,1),(30559,1),(1317989,1),(99682835956232008902942269,1)] ⟨pc_2,pc_29,pc_30559,pc_1317989,pc_99682835956232008902942269,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_3419829671559207678220579900127302187899 : Nat.Prime 3419829671559207678220579900127302187899 :=
  lucasCert 3419829671559207678220579900127302187899 2 [(2,1),(3,2),(535387,1),(253544513,1),(1399619333603998131929231,1)] ⟨pc_2,pc_3,pc_535387,pc_253544513,pc_1399619333603998131929231,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_5628752951263813284464350697231078923127 : Nat.Prime 5628752951263813284464350697231078923127 :=
  lucasCert 5628752951263813284464350697231078923127 5 [(2,1),(13,1),(139,1),(1557485598025404893321624431995317909,1)] ⟨pc_2,pc_13,pc_139,pc_1557485598025404893321624431995317909,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_23984823528925228172706521638692258396433 : Nat.Prime 23984823528925228172706521638692258396433 :=
  lucasCert 23984823528925228172706521638692258396433 5 [(2,4),(3,2),(37,1),(1039,1),(1373,1),(3155631092239667886081817960727,1)] ⟨pc_2,pc_3,pc_37,pc_1039,pc_1373,pc_3155631092239667886081817960727,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_33772517707582879706786104183386473538763 : Nat.Prime 33772517707582879706786104183386473538763 :=
  lucasCert 33772517707582879706786104183386473538763 2 [(2,1),(3,1),(5628752951263813284464350697231078923127,1)] ⟨pc_2,pc_3,pc_5628752951263813284464350697231078923127,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_2566376117594999414479597815340071648394597 : Nat.Prime 2566376117594999414479597815340071648394597 :=
  lucasCert 2566376117594999414479597815340071648394597 5 [(2,2),(3,1),(7,1),(2004902093,1),(15238697562692258267413214439433,1)] ⟨pc_2,pc_3,pc_7,pc_2004902093,pc_15238697562692258267413214439433,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_279734996817854936178276161872067809674997453 : Nat.Prime 279734996817854936178276161872067809674997453 :=
  lucasCert 279734996817854936178276161872067809674997453 2 [(2,2),(3,1),(37,1),(85021,1),(10416709020617573,1),(711388911358374445901,1)] ⟨pc_2,pc_3,pc_37,pc_85021,pc_10416709020617573,pc_711388911358374445901,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_2536938579444956676920291313418358458672941371 : Nat.Prime 2536938579444956676920291313418358458672941371 :=
  lucasCert 2536938579444956676920291313418358458672941371 2 [(2,1),(5,1),(2749,1),(960168450321931199,1),(96114250001893032112787,1)] ⟨pc_2,pc_5,pc_2749,pc_960168450321931199,pc_96114250001893032112787,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_31610054640417607788145206291543662493274687181 : Nat.Prime 31610054640417607788145206291543662493274687181 :=
  lucasCert 31610054640417607788145206291543662493274687181 10 [(2,2),(5,1),(19,1),(8269,1),(1218396583,1),(3893111107,1),(37399471903,1),(56707136483,1)] ⟨pc_2,pc_5,pc_19,pc_8269,pc_1218396583,pc_3893111107,pc_37399471903,pc_56707136483,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_52974128052747985380553231420233997025841904259 : Nat.Prime 52974128052747985380553231420233997025841904259 :=
  lucasCert 52974128052747985380553231420233997025841904259 2 [(2,1),(7,1),(31,1),(105767,1),(640069897,1),(1803003205921228631017417660663,1)] ⟨pc_2,pc_7,pc_31,pc_105767,pc_640069897,pc_1803003205921228631017417660663,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_162629065389900548270227202530454537822770378277 : Nat.Prime 162629065389900548270227202530454537822770378277 :=
  lucasCert 162629065389900548270227202530454537822770378277 2 [(2,2),(10705549,1),(15252817429830887,1),(248988425706322964324363,1)] ⟨pc_2,pc_10705549,pc_15252817429830887,pc_248988425706322964324363,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_4014476939333036189094441199026045136645885247893 : Nat.Prime 4014476939333036189094441199026045136645885247893 :=
  lucasCert 4014476939333036189094441199026045136645885247893 2 [(2,2),(3,1),(4663,1),(948263,1),(1928464858787,1),(4551121665511,1),(8620318765627,1)] ⟨pc_2,pc_3,pc_4663,pc_948263,pc_1928464858787,pc_4551121665511,pc_8620318765627,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_466708574771447243212674010920865982696976182508287 : Nat.Prime 466708574771447243212674010920865982696976182508287 :=
  lucasCert 466708574771447243212674010920865982696976182508287 7 [(2,1),(7,1),(101,1),(96514351,1),(3419829671559207678220579900127302187899,1)] ⟨pc_2,pc_7,pc_101,pc_96514351,pc_3419829671559207678220579900127302187899,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_525896479052627740771371797072411912900610967452859 : Nat.Prime 525896479052627740771371797072411912900610967452859 :=
  lucasCert 525896479052627740771371797072411912900610967452859 2 [(2,1),(3,2),(19,1),(10187077681403664809,1),(150947018484498281873727621311,1)] ⟨pc_2,pc_3,pc_19,pc_10187077681403664809,pc_150947018484498281873727621311,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_5234379098639339046625532740645209754363687395223523 : Nat.Prime 5234379098639339046625532740645209754363687395223523 :=
  lucasCert 5234379098639339046625532740645209754363687395223523 2 [(2,1),(7,1),(11,2),(19,1),(162629065389900548270227202530454537822770378277,1)] ⟨pc_2,pc_7,pc_11,pc_19,pc_162629065389900548270227202530454537822770378277,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_7655034376952863891802215836327225585153509914521839 : Nat.Prime 7655034376952863891802215836327225585153509914521839 :=
  lucasCert 7655034376952863891802215836327225585153509914521839 11 [(2,1),(647,1),(1229,1),(39438815024936087,1),(122049815837419282165390090099,1)] ⟨pc_2,pc_647,pc_1229,pc_39438815024936087,pc_122049815837419282165390090099,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_72047817630210000485677936198920432067383702541010953 : Nat.Prime 72047817630210000485677936198920432067383702541010953 :=
  lucasCert 72047817630210000485677936198920432067383702541010953 5 [(2,3),(3,1),(107,1),(11059,1),(2536938579444956676920291313418358458672941371,1)] ⟨pc_2,pc_3,pc_107,pc_11059,pc_2536938579444956676920291313418358458672941371,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_10014646650599190067509233131649940057366334653200433329 : Nat.Prime 10014646650599190067509233131649940057366334653200433329 :=
  lucasCert 10014646650599190067509233131649940057366334653200433329 6 [(2,4),(7,1),(17,1),(286541,1),(4092593,1),(2019870364751,1),(2220546437755582554122932639,1)] ⟨pc_2,pc_7,pc_17,pc_286541,pc_4092593,pc_2019870364751,pc_2220546437755582554122932639,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1492182350939279320058875736615841068547583863326864530567 : Nat.Prime 1492182350939279320058875736615841068547583863326864530567 :=
  lucasCert 1492182350939279320058875736615841068547583863326864530567 5 [(2,1),(3,2),(13,1),(179,1),(1462038059,1),(14148080697308754041,1),(1722252422271579007135199,1)] ⟨pc_2,pc_3,pc_13,pc_179,pc_1462038059,pc_14148080697308754041,pc_1722252422271579007135199,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_5536728000844131538585094589752604201704246534753105285773 : Nat.Prime 5536728000844131538585094589752604201704246534753105285773 :=
  lucasCert 5536728000844131538585094589752604201704246534753105285773 2 [(2,2),(3,1),(1187,1),(2677,1),(2741,1),(52974128052747985380553231420233997025841904259,1)] ⟨pc_2,pc_3,pc_1187,pc_2677,pc_2741,pc_52974128052747985380553231420233997025841904259,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_175571639717518273447429174366901260736609305497121664763431 : Nat.Prime 175571639717518273447429174366901260736609305497121664763431 :=
  lucasCert 175571639717518273447429174366901260736609305497121664763431 11 [(2,1),(5,1),(3301999,1),(15494027,1),(76901074553,1),(4462525502145346918453138055198947,1)] ⟨pc_2,pc_5,pc_3301999,pc_15494027,pc_76901074553,pc_4462525502145346918453138055198947,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_225319534991831177328890236228992001350685163362356544092077 : Nat.Prime 225319534991831177328890236228992001350685163362356544092077 :=
  lucasCert 225319534991831177328890236228992001350685163362356544092077 2 [(2,2),(83,1),(379,1),(683,1),(937,1),(1480776456477178384550189,1),(1889608166820939977348093,1)] ⟨pc_2,pc_83,pc_379,pc_683,pc_937,pc_1480776456477178384550189,pc_1889608166820939977348093,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_277567056257634613875706334172016107442880812949997567784111 : Nat.Prime 277567056257634613875706334172016107442880812949997567784111 :=
  lucasCert 277567056257634613875706334172016107442880812949997567784111 3 [(2,1),(3,1),(5,1),(13,2),(47,2),(27425050702509731,1),(903684441375701829306101178538362587,1)] ⟨pc_2,pc_3,pc_5,pc_13,pc_47,pc_27425050702509731,pc_903684441375701829306101178538362587,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_287651934869698885001834225721433254537120611042853621223777 : Nat.Prime 287651934869698885001834225721433254537120611042853621223777 :=
  lucasCert 287651934869698885001834225721433254537120611042853621223777 5 [(2,5),(3,2),(2148650285001393320503,1),(464845976793817852827108083613257509,1)] ⟨pc_2,pc_3,pc_2148650285001393320503,pc_464845976793817852827108083613257509,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_7256733811141321211407806911506570509524118949907610760090691 : Nat.Prime 7256733811141321211407806911506570509524118949907610760090691 :=
  lucasCert 7256733811141321211407806911506570509524118949907610760090691 2 [(2,1),(5,1),(652900217,1),(32910231839,1),(33772517707582879706786104183386473538763,1)] ⟨pc_2,pc_5,pc_652900217,pc_32910231839,pc_33772517707582879706786104183386473538763,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_35375166993717494840635767087951744212057570647889977422430309 : Nat.Prime 35375166993717494840635767087951744212057570647889977422430309 :=
  lucasCert 35375166993717494840635767087951744212057570647889977422430309 2 [(2,2),(3,1),(73,1),(7590031,1),(82400675353,1),(6454726555351237,1),(10003275339293693665476313,1)] ⟨pc_2,pc_3,pc_73,pc_7590031,pc_82400675353,pc_6454726555351237,pc_10003275339293693665476313,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_63584038977645339670259394851066401933826546477575826201714357 : Nat.Prime 63584038977645339670259394851066401933826546477575826201714357 :=
  lucasCert 63584038977645339670259394851066401933826546477575826201714357 2 [(2,2),(34059819347,1),(466708574771447243212674010920865982696976182508287,1)] ⟨pc_2,pc_34059819347,pc_466708574771447243212674010920865982696976182508287,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_409706232249861836929236936410022942076403007626391092019263557 : Nat.Prime 409706232249861836929236936410022942076403007626391092019263557 :=
  lucasCert 409706232249861836929236936410022942076403007626391092019263557 6 [(2,2),(3,1),(13,1),(347,1),(16529,1),(6361011257003954833093961,1),(71985620631820149596307578957,1)] ⟨pc_2,pc_3,pc_13,pc_347,pc_16529,pc_6361011257003954833093961,pc_71985620631820149596307578957,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_5766152219975951659023630035336134306565384015606066319856069049 : Nat.Prime 5766152219975951659023630035336134306565384015606066319856069049 :=
  lucasCert 5766152219975951659023630035336134306565384015606066319856069049 3 [(2,3),(7,1),(17,1),(10860547,1),(1236157873123,1),(33200404071935329,1),(13588769960395679052238201,1)] ⟨pc_2,pc_7,pc_17,pc_10860547,pc_1236157873123,pc_33200404071935329,pc_13588769960395679052238201,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_38861888267273083229879302456994515264652230672912208870326372511 : Nat.Prime 38861888267273083229879302456994515264652230672912208870326372511 :=
  lucasCert 38861888267273083229879302456994515264652230672912208870326372511 7 [(2,1),(5,1),(53,1),(157,1),(61010029,1),(7655034376952863891802215836327225585153509914521839,1)] ⟨pc_2,pc_5,pc_53,pc_157,pc_61010029,pc_7655034376952863891802215836327225585153509914521839,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_962947420735983927056946215901134429196419130606213075415963491469 : Nat.Prime 962947420735983927056946215901134429196419130606213075415963491469 :=
  lucasCert 962947420735983927056946215901134429196419130606213075415963491469 7 [(2,2),(3,1),(11,1),(229,1),(1495161803,1),(3308077166596711,1),(1481095075334226593,1),(4348569320621364899,1)] ⟨pc_2,pc_3,pc_11,pc_229,pc_1495161803,pc_3308077166596711,pc_1481095075334226593,pc_4348569320621364899,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_25346159839747946261454342212385265478420399668380803509630200472741 : Nat.Prime 25346159839747946261454342212385265478420399668380803509630200472741 :=
  lucasCert 25346159839747946261454342212385265478420399668380803509630200472741 17 [(2,2),(3,1),(5,1),(11,1),(13,1),(383,1),(499,1),(19888291,1),(57958195560649,1),(13409520240317157522303669083950562551,1)] ⟨pc_2,pc_3,pc_5,pc_11,pc_13,pc_383,pc_499,pc_19888291,pc_57958195560649,pc_13409520240317157522303669083950562551,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_166589903787325219380851695350896256250980509594874862046961683989901 : Nat.Prime 166589903787325219380851695350896256250980509594874862046961683989901 :=
  lucasCert 166589903787325219380851695350896256250980509594874862046961683989901 10 [(2,2),(5,2),(19,1),(499391,1),(175571639717518273447429174366901260736609305497121664763431,1)] ⟨pc_2,pc_5,pc_19,pc_499391,pc_175571639717518273447429174366901260736609305497121664763431,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_29819592777931214269172453467810429868925511217482600306406141434158421 : Nat.Prime 29819592777931214269172453467810429868925511217482600306406141434158421 :=
  lucasCert 29819592777931214269172453467810429868925511217482600306406141434158421 6 [(2,2),(3,2),(5,1),(11,1),(433,1),(4793,1),(7256733811141321211407806911506570509524118949907610760090691,1)] ⟨pc_2,pc_3,pc_5,pc_11,pc_433,pc_4793,pc_7256733811141321211407806911506570509524118949907610760090691,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_5397346292805549782720214077673687806275517530364350655459511599582614673 : Nat.Prime 5397346292805549782720214077673687806275517530364350655459511599582614673 :=
  lucasCert 5397346292805549782720214077673687806275517530364350655459511599582614673 3 [(2,4),(1215324858247,1),(277567056257634613875706334172016107442880812949997567784111,1)] ⟨pc_2,pc_1215324858247,pc_277567056257634613875706334172016107442880812949997567784111,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_533707915842003601275841948805623323730050490719692453104758366924462616883 : Nat.Prime 533707915842003601275841948805623323730050490719692453104758366924462616883 :=
  lucasCert 533707915842003601275841948805623323730050490719692453104758366924462616883 2 [(2,1),(7,1),(11,1),(83,1),(6043,1),(279642149495041,1),(77623118637820325707253209,1),(318316035921915749441864453,1)] ⟨pc_2,pc_7,pc_11,pc_83,pc_6043,pc_279642149495041,pc_77623118637820325707253209,pc_318316035921915749441864453,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1030893141925860008499560888835674370998623848299590975192766715520279329623 : Nat.Prime 1030893141925860008499560888835674370998623848299590975192766715520279329623 :=
  lucasCert 1030893141925860008499560888835674370998623848299590975192766715520279329623 5 [(2,1),(29,1),(21187,1),(21587,1),(38861888267273083229879302456994515264652230672912208870326372511,1)] ⟨pc_2,pc_29,pc_21187,pc_21587,pc_38861888267273083229879302456994515264652230672912208870326372511,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_198962376391690981640415251545285153602734402721821058212203976095413910573289 : Nat.Prime 198962376391690981640415251545285153602734402721821058212203976095413910573289 :=
  lucasCert 198962376391690981640415251545285153602734402721821058212203976095413910573289 3 [(2,3),(233,1),(41453,1),(151381,1),(255371,1),(12725093,1),(5234379098639339046625532740645209754363687395223523,1)] ⟨pc_2,pc_233,pc_41453,pc_151381,pc_255371,pc_12725093,pc_5234379098639339046625532740645209754363687395223523,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_39195588149163123383161804554421175259738677336198748467804183290796540382737537 : Nat.Prime 39195588149163123383161804554421175259738677336198748467804183290796540382737537 :=
  lucasCert 39195588149163123383161804554421175259738677336198748467804183290796540382737537 3 [(2,7),(173,1),(3571,1),(4074247,1),(21973069,1),(5536728000844131538585094589752604201704246534753105285773,1)] ⟨pc_2,pc_173,pc_3571,pc_4074247,pc_21973069,pc_5536728000844131538585094589752604201704246534753105285773,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_7799922041683461553249199106329813876687996789903550945093032474868511536164701583 : Nat.Prime 7799922041683461553249199106329813876687996789903550945093032474868511536164701583 :=
  lucasCert 7799922041683461553249199106329813876687996789903550945093032474868511536164701583 5 [(2,1),(193,1),(1459,1),(4813583,1),(45251303,1),(63584038977645339670259394851066401933826546477575826201714357,1)] ⟨pc_2,pc_193,pc_1459,pc_4813583,pc_45251303,pc_63584038977645339670259394851066401933826546477575826201714357,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_25895531997599264776981144614976556737196233450182305708502779975431241737121049973 : Nat.Prime 25895531997599264776981144614976556737196233450182305708502779975431241737121049973 :=
  lucasCert 25895531997599264776981144614976556737196233450182305708502779975431241737121049973 6 [(2,2),(3,2),(7,3),(643,1),(469613,1),(24144033973,1),(287651934869698885001834225721433254537120611042853621223777,1)] ⟨pc_2,pc_3,pc_7,pc_643,pc_469613,pc_24144033973,pc_287651934869698885001834225721433254537120611042853621223777,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_1645783550795210387735581011435590727981167322669649249414629852197255934130751871737 : Nat.Prime 1645783550795210387735581011435590727981167322669649249414629852197255934130751871737 :=
  lucasCert 1645783550795210387735581011435590727981167322669649249414629852197255934130751871737 3 [(2,3),(7,1),(59,1),(239,1),(336211,1),(15130395803,1),(409706232249861836929236936410022942076403007626391092019263557,1)] ⟨pc_2,pc_7,pc_59,pc_239,pc_336211,pc_15130395803,pc_409706232249861836929236936410022942076403007626391092019263557,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_367009731827331916465034565550136732339800312955331782619462457039988073311157667213243 : Nat.Prime 367009731827331916465034565550136732339800312955331782619462457039988073311157667213243 :=
  lucasCert 367009731827331916465034565550136732339800312955331782619462457039988073311157667213243 2 [(2,1),(3,2),(13,1),(154107001,1),(401538493,1),(25346159839747946261454342212385265478420399668380803509630200472741,1)] ⟨pc_2,pc_3,pc_13,pc_154107001,pc_401538493,pc_25346159839747946261454342212385265478420399668380803509630200472741,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_83311209124804345037562846379881038241134671040860314654617977748077292641632790457335493 : Nat.Prime 83311209124804345037562846379881038241134671040860314654617977748077292641632790457335493 :=
  lucasCert 83311209124804345037562846379881038241134671040860314654617977748077292641632790457335493 2 [(2,2),(191,1),(4211,1),(25895531997599264776981144614976556737196233450182305708502779975431241737121049973,1)] ⟨pc_2,pc_191,pc_4211,pc_25895531997599264776981144614976556737196233450182305708502779975431241737121049973,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pc_19078266889580195013601891820992757757219839668357012055907516904309700014933909014729741683 : Nat.Prime 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729741683 :=
  lucasCert 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729741683 2 [(2,1),(317189,1),(56349123143,1),(533707915842003601275841948805623323730050490719692453104758366924462616883,1)] ⟨pc_2,pc_317189,pc_56349123143,pc_533707915842003601275841948805623323730050490719692453104758366924462616883,trivial⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem count_prime_step {n c : ℕ} (hc : Nat.count Nat.Prime n = c) (hp : n.Prime) :
    Nat.count Nat.Prime (n+1) = c+1 := by simp [Nat.count_succ, hc, hp]
private theorem count_composite_step {n c : ℕ} (hc : Nat.count Nat.Prime n = c) (hp : ¬ n.Prime) :
    Nat.count Nat.Prime (n+1) = c := by simp [Nat.count_succ, hc, hp]
private theorem counted_0 : Nat.count Nat.Prime 0 = 0 := by simp



private theorem counted_2 : Nat.count Nat.Prime 2 = 0 := by
  have h1 : Nat.count Nat.Prime 1 = 0 := count_composite_step (n := 0) counted_0 (by norm_num)
  have h2 : Nat.count Nat.Prime 2 = 0 := count_composite_step (n := 1) h1 (by norm_num)
  exact h2

private theorem counted_3 : Nat.count Nat.Prime 3 = 1 := by
  have h3 : Nat.count Nat.Prime 3 = 1 := count_prime_step (n := 2) counted_2 (by norm_num)
  exact h3

private theorem counted_5 : Nat.count Nat.Prime 5 = 2 := by
  have h4 : Nat.count Nat.Prime 4 = 2 := count_prime_step (n := 3) counted_3 (by norm_num)
  have h5 : Nat.count Nat.Prime 5 = 2 := count_composite_step (n := 4) h4 (by norm_num)
  exact h5

private theorem counted_7 : Nat.count Nat.Prime 7 = 3 := by
  have h6 : Nat.count Nat.Prime 6 = 3 := count_prime_step (n := 5) counted_5 (by norm_num)
  have h7 : Nat.count Nat.Prime 7 = 3 := count_composite_step (n := 6) h6 (by norm_num)
  exact h7

private theorem counted_11 : Nat.count Nat.Prime 11 = 4 := by
  have h8 : Nat.count Nat.Prime 8 = 4 := count_prime_step (n := 7) counted_7 (by norm_num)
  have h9 : Nat.count Nat.Prime 9 = 4 := count_composite_step (n := 8) h8 (by norm_num)
  have h10 : Nat.count Nat.Prime 10 = 4 := count_composite_step (n := 9) h9 (by norm_num)
  have h11 : Nat.count Nat.Prime 11 = 4 := count_composite_step (n := 10) h10 (by norm_num)
  exact h11

private theorem counted_13 : Nat.count Nat.Prime 13 = 5 := by
  have h12 : Nat.count Nat.Prime 12 = 5 := count_prime_step (n := 11) counted_11 (by norm_num)
  have h13 : Nat.count Nat.Prime 13 = 5 := count_composite_step (n := 12) h12 (by norm_num)
  exact h13

private theorem counted_17 : Nat.count Nat.Prime 17 = 6 := by
  have h14 : Nat.count Nat.Prime 14 = 6 := count_prime_step (n := 13) counted_13 (by norm_num)
  have h15 : Nat.count Nat.Prime 15 = 6 := count_composite_step (n := 14) h14 (by norm_num)
  have h16 : Nat.count Nat.Prime 16 = 6 := count_composite_step (n := 15) h15 (by norm_num)
  have h17 : Nat.count Nat.Prime 17 = 6 := count_composite_step (n := 16) h16 (by norm_num)
  exact h17

private theorem counted_19 : Nat.count Nat.Prime 19 = 7 := by
  have h18 : Nat.count Nat.Prime 18 = 7 := count_prime_step (n := 17) counted_17 (by norm_num)
  have h19 : Nat.count Nat.Prime 19 = 7 := count_composite_step (n := 18) h18 (by norm_num)
  exact h19

private theorem counted_23 : Nat.count Nat.Prime 23 = 8 := by
  have h20 : Nat.count Nat.Prime 20 = 8 := count_prime_step (n := 19) counted_19 (by norm_num)
  have h21 : Nat.count Nat.Prime 21 = 8 := count_composite_step (n := 20) h20 (by norm_num)
  have h22 : Nat.count Nat.Prime 22 = 8 := count_composite_step (n := 21) h21 (by norm_num)
  have h23 : Nat.count Nat.Prime 23 = 8 := count_composite_step (n := 22) h22 (by norm_num)
  exact h23

private theorem counted_29 : Nat.count Nat.Prime 29 = 9 := by
  have h24 : Nat.count Nat.Prime 24 = 9 := count_prime_step (n := 23) counted_23 (by norm_num)
  have h25 : Nat.count Nat.Prime 25 = 9 := count_composite_step (n := 24) h24 (by norm_num)
  have h26 : Nat.count Nat.Prime 26 = 9 := count_composite_step (n := 25) h25 (by norm_num)
  have h27 : Nat.count Nat.Prime 27 = 9 := count_composite_step (n := 26) h26 (by norm_num)
  have h28 : Nat.count Nat.Prime 28 = 9 := count_composite_step (n := 27) h27 (by norm_num)
  have h29 : Nat.count Nat.Prime 29 = 9 := count_composite_step (n := 28) h28 (by norm_num)
  exact h29

private theorem counted_31 : Nat.count Nat.Prime 31 = 10 := by
  have h30 : Nat.count Nat.Prime 30 = 10 := count_prime_step (n := 29) counted_29 (by norm_num)
  have h31 : Nat.count Nat.Prime 31 = 10 := count_composite_step (n := 30) h30 (by norm_num)
  exact h31

private theorem counted_37 : Nat.count Nat.Prime 37 = 11 := by
  have h32 : Nat.count Nat.Prime 32 = 11 := count_prime_step (n := 31) counted_31 (by norm_num)
  have h33 : Nat.count Nat.Prime 33 = 11 := count_composite_step (n := 32) h32 (by norm_num)
  have h34 : Nat.count Nat.Prime 34 = 11 := count_composite_step (n := 33) h33 (by norm_num)
  have h35 : Nat.count Nat.Prime 35 = 11 := count_composite_step (n := 34) h34 (by norm_num)
  have h36 : Nat.count Nat.Prime 36 = 11 := count_composite_step (n := 35) h35 (by norm_num)
  have h37 : Nat.count Nat.Prime 37 = 11 := count_composite_step (n := 36) h36 (by norm_num)
  exact h37

private theorem counted_41 : Nat.count Nat.Prime 41 = 12 := by
  have h38 : Nat.count Nat.Prime 38 = 12 := count_prime_step (n := 37) counted_37 (by norm_num)
  have h39 : Nat.count Nat.Prime 39 = 12 := count_composite_step (n := 38) h38 (by norm_num)
  have h40 : Nat.count Nat.Prime 40 = 12 := count_composite_step (n := 39) h39 (by norm_num)
  have h41 : Nat.count Nat.Prime 41 = 12 := count_composite_step (n := 40) h40 (by norm_num)
  exact h41

private theorem counted_43 : Nat.count Nat.Prime 43 = 13 := by
  have h42 : Nat.count Nat.Prime 42 = 13 := count_prime_step (n := 41) counted_41 (by norm_num)
  have h43 : Nat.count Nat.Prime 43 = 13 := count_composite_step (n := 42) h42 (by norm_num)
  exact h43

private theorem counted_47 : Nat.count Nat.Prime 47 = 14 := by
  have h44 : Nat.count Nat.Prime 44 = 14 := count_prime_step (n := 43) counted_43 (by norm_num)
  have h45 : Nat.count Nat.Prime 45 = 14 := count_composite_step (n := 44) h44 (by norm_num)
  have h46 : Nat.count Nat.Prime 46 = 14 := count_composite_step (n := 45) h45 (by norm_num)
  have h47 : Nat.count Nat.Prime 47 = 14 := count_composite_step (n := 46) h46 (by norm_num)
  exact h47

private theorem counted_53 : Nat.count Nat.Prime 53 = 15 := by
  have h48 : Nat.count Nat.Prime 48 = 15 := count_prime_step (n := 47) counted_47 (by norm_num)
  have h49 : Nat.count Nat.Prime 49 = 15 := count_composite_step (n := 48) h48 (by norm_num)
  have h50 : Nat.count Nat.Prime 50 = 15 := count_composite_step (n := 49) h49 (by norm_num)
  have h51 : Nat.count Nat.Prime 51 = 15 := count_composite_step (n := 50) h50 (by norm_num)
  have h52 : Nat.count Nat.Prime 52 = 15 := count_composite_step (n := 51) h51 (by norm_num)
  have h53 : Nat.count Nat.Prime 53 = 15 := count_composite_step (n := 52) h52 (by norm_num)
  exact h53

private theorem counted_59 : Nat.count Nat.Prime 59 = 16 := by
  have h54 : Nat.count Nat.Prime 54 = 16 := count_prime_step (n := 53) counted_53 (by norm_num)
  have h55 : Nat.count Nat.Prime 55 = 16 := count_composite_step (n := 54) h54 (by norm_num)
  have h56 : Nat.count Nat.Prime 56 = 16 := count_composite_step (n := 55) h55 (by norm_num)
  have h57 : Nat.count Nat.Prime 57 = 16 := count_composite_step (n := 56) h56 (by norm_num)
  have h58 : Nat.count Nat.Prime 58 = 16 := count_composite_step (n := 57) h57 (by norm_num)
  have h59 : Nat.count Nat.Prime 59 = 16 := count_composite_step (n := 58) h58 (by norm_num)
  exact h59

private theorem counted_61 : Nat.count Nat.Prime 61 = 17 := by
  have h60 : Nat.count Nat.Prime 60 = 17 := count_prime_step (n := 59) counted_59 (by norm_num)
  have h61 : Nat.count Nat.Prime 61 = 17 := count_composite_step (n := 60) h60 (by norm_num)
  exact h61

private theorem counted_67 : Nat.count Nat.Prime 67 = 18 := by
  have h62 : Nat.count Nat.Prime 62 = 18 := count_prime_step (n := 61) counted_61 (by norm_num)
  have h63 : Nat.count Nat.Prime 63 = 18 := count_composite_step (n := 62) h62 (by norm_num)
  have h64 : Nat.count Nat.Prime 64 = 18 := count_composite_step (n := 63) h63 (by norm_num)
  have h65 : Nat.count Nat.Prime 65 = 18 := count_composite_step (n := 64) h64 (by norm_num)
  have h66 : Nat.count Nat.Prime 66 = 18 := count_composite_step (n := 65) h65 (by norm_num)
  have h67 : Nat.count Nat.Prime 67 = 18 := count_composite_step (n := 66) h66 (by norm_num)
  exact h67

private theorem counted_71 : Nat.count Nat.Prime 71 = 19 := by
  have h68 : Nat.count Nat.Prime 68 = 19 := count_prime_step (n := 67) counted_67 (by norm_num)
  have h69 : Nat.count Nat.Prime 69 = 19 := count_composite_step (n := 68) h68 (by norm_num)
  have h70 : Nat.count Nat.Prime 70 = 19 := count_composite_step (n := 69) h69 (by norm_num)
  have h71 : Nat.count Nat.Prime 71 = 19 := count_composite_step (n := 70) h70 (by norm_num)
  exact h71

private theorem counted_73 : Nat.count Nat.Prime 73 = 20 := by
  have h72 : Nat.count Nat.Prime 72 = 20 := count_prime_step (n := 71) counted_71 (by norm_num)
  have h73 : Nat.count Nat.Prime 73 = 20 := count_composite_step (n := 72) h72 (by norm_num)
  exact h73

private theorem counted_79 : Nat.count Nat.Prime 79 = 21 := by
  have h74 : Nat.count Nat.Prime 74 = 21 := count_prime_step (n := 73) counted_73 (by norm_num)
  have h75 : Nat.count Nat.Prime 75 = 21 := count_composite_step (n := 74) h74 (by norm_num)
  have h76 : Nat.count Nat.Prime 76 = 21 := count_composite_step (n := 75) h75 (by norm_num)
  have h77 : Nat.count Nat.Prime 77 = 21 := count_composite_step (n := 76) h76 (by norm_num)
  have h78 : Nat.count Nat.Prime 78 = 21 := count_composite_step (n := 77) h77 (by norm_num)
  have h79 : Nat.count Nat.Prime 79 = 21 := count_composite_step (n := 78) h78 (by norm_num)
  exact h79

private theorem counted_83 : Nat.count Nat.Prime 83 = 22 := by
  have h80 : Nat.count Nat.Prime 80 = 22 := count_prime_step (n := 79) counted_79 (by norm_num)
  have h81 : Nat.count Nat.Prime 81 = 22 := count_composite_step (n := 80) h80 (by norm_num)
  have h82 : Nat.count Nat.Prime 82 = 22 := count_composite_step (n := 81) h81 (by norm_num)
  have h83 : Nat.count Nat.Prime 83 = 22 := count_composite_step (n := 82) h82 (by norm_num)
  exact h83

private theorem counted_89 : Nat.count Nat.Prime 89 = 23 := by
  have h84 : Nat.count Nat.Prime 84 = 23 := count_prime_step (n := 83) counted_83 (by norm_num)
  have h85 : Nat.count Nat.Prime 85 = 23 := count_composite_step (n := 84) h84 (by norm_num)
  have h86 : Nat.count Nat.Prime 86 = 23 := count_composite_step (n := 85) h85 (by norm_num)
  have h87 : Nat.count Nat.Prime 87 = 23 := count_composite_step (n := 86) h86 (by norm_num)
  have h88 : Nat.count Nat.Prime 88 = 23 := count_composite_step (n := 87) h87 (by norm_num)
  have h89 : Nat.count Nat.Prime 89 = 23 := count_composite_step (n := 88) h88 (by norm_num)
  exact h89

private theorem counted_97 : Nat.count Nat.Prime 97 = 24 := by
  have h90 : Nat.count Nat.Prime 90 = 24 := count_prime_step (n := 89) counted_89 (by norm_num)
  have h91 : Nat.count Nat.Prime 91 = 24 := count_composite_step (n := 90) h90 (by norm_num)
  have h92 : Nat.count Nat.Prime 92 = 24 := count_composite_step (n := 91) h91 (by norm_num)
  have h93 : Nat.count Nat.Prime 93 = 24 := count_composite_step (n := 92) h92 (by norm_num)
  have h94 : Nat.count Nat.Prime 94 = 24 := count_composite_step (n := 93) h93 (by norm_num)
  have h95 : Nat.count Nat.Prime 95 = 24 := count_composite_step (n := 94) h94 (by norm_num)
  have h96 : Nat.count Nat.Prime 96 = 24 := count_composite_step (n := 95) h95 (by norm_num)
  have h97 : Nat.count Nat.Prime 97 = 24 := count_composite_step (n := 96) h96 (by norm_num)
  exact h97

private theorem counted_101 : Nat.count Nat.Prime 101 = 25 := by
  have h98 : Nat.count Nat.Prime 98 = 25 := count_prime_step (n := 97) counted_97 (by norm_num)
  have h99 : Nat.count Nat.Prime 99 = 25 := count_composite_step (n := 98) h98 (by norm_num)
  have h100 : Nat.count Nat.Prime 100 = 25 := count_composite_step (n := 99) h99 (by norm_num)
  have h101 : Nat.count Nat.Prime 101 = 25 := count_composite_step (n := 100) h100 (by norm_num)
  exact h101

private theorem counted_103 : Nat.count Nat.Prime 103 = 26 := by
  have h102 : Nat.count Nat.Prime 102 = 26 := count_prime_step (n := 101) counted_101 (by norm_num)
  have h103 : Nat.count Nat.Prime 103 = 26 := count_composite_step (n := 102) h102 (by norm_num)
  exact h103

private theorem counted_107 : Nat.count Nat.Prime 107 = 27 := by
  have h104 : Nat.count Nat.Prime 104 = 27 := count_prime_step (n := 103) counted_103 (by norm_num)
  have h105 : Nat.count Nat.Prime 105 = 27 := count_composite_step (n := 104) h104 (by norm_num)
  have h106 : Nat.count Nat.Prime 106 = 27 := count_composite_step (n := 105) h105 (by norm_num)
  have h107 : Nat.count Nat.Prime 107 = 27 := count_composite_step (n := 106) h106 (by norm_num)
  exact h107

private theorem counted_109 : Nat.count Nat.Prime 109 = 28 := by
  have h108 : Nat.count Nat.Prime 108 = 28 := count_prime_step (n := 107) counted_107 (by norm_num)
  have h109 : Nat.count Nat.Prime 109 = 28 := count_composite_step (n := 108) h108 (by norm_num)
  exact h109

private theorem counted_113 : Nat.count Nat.Prime 113 = 29 := by
  have h110 : Nat.count Nat.Prime 110 = 29 := count_prime_step (n := 109) counted_109 (by norm_num)
  have h111 : Nat.count Nat.Prime 111 = 29 := count_composite_step (n := 110) h110 (by norm_num)
  have h112 : Nat.count Nat.Prime 112 = 29 := count_composite_step (n := 111) h111 (by norm_num)
  have h113 : Nat.count Nat.Prime 113 = 29 := count_composite_step (n := 112) h112 (by norm_num)
  exact h113

private theorem counted_127 : Nat.count Nat.Prime 127 = 30 := by
  have h114 : Nat.count Nat.Prime 114 = 30 := count_prime_step (n := 113) counted_113 (by norm_num)
  have h115 : Nat.count Nat.Prime 115 = 30 := count_composite_step (n := 114) h114 (by norm_num)
  have h116 : Nat.count Nat.Prime 116 = 30 := count_composite_step (n := 115) h115 (by norm_num)
  have h117 : Nat.count Nat.Prime 117 = 30 := count_composite_step (n := 116) h116 (by norm_num)
  have h118 : Nat.count Nat.Prime 118 = 30 := count_composite_step (n := 117) h117 (by norm_num)
  have h119 : Nat.count Nat.Prime 119 = 30 := count_composite_step (n := 118) h118 (by norm_num)
  have h120 : Nat.count Nat.Prime 120 = 30 := count_composite_step (n := 119) h119 (by norm_num)
  have h121 : Nat.count Nat.Prime 121 = 30 := count_composite_step (n := 120) h120 (by norm_num)
  have h122 : Nat.count Nat.Prime 122 = 30 := count_composite_step (n := 121) h121 (by norm_num)
  have h123 : Nat.count Nat.Prime 123 = 30 := count_composite_step (n := 122) h122 (by norm_num)
  have h124 : Nat.count Nat.Prime 124 = 30 := count_composite_step (n := 123) h123 (by norm_num)
  have h125 : Nat.count Nat.Prime 125 = 30 := count_composite_step (n := 124) h124 (by norm_num)
  have h126 : Nat.count Nat.Prime 126 = 30 := count_composite_step (n := 125) h125 (by norm_num)
  have h127 : Nat.count Nat.Prime 127 = 30 := count_composite_step (n := 126) h126 (by norm_num)
  exact h127

private theorem counted_131 : Nat.count Nat.Prime 131 = 31 := by
  have h128 : Nat.count Nat.Prime 128 = 31 := count_prime_step (n := 127) counted_127 (by norm_num)
  have h129 : Nat.count Nat.Prime 129 = 31 := count_composite_step (n := 128) h128 (by norm_num)
  have h130 : Nat.count Nat.Prime 130 = 31 := count_composite_step (n := 129) h129 (by norm_num)
  have h131 : Nat.count Nat.Prime 131 = 31 := count_composite_step (n := 130) h130 (by norm_num)
  exact h131

private theorem counted_137 : Nat.count Nat.Prime 137 = 32 := by
  have h132 : Nat.count Nat.Prime 132 = 32 := count_prime_step (n := 131) counted_131 (by norm_num)
  have h133 : Nat.count Nat.Prime 133 = 32 := count_composite_step (n := 132) h132 (by norm_num)
  have h134 : Nat.count Nat.Prime 134 = 32 := count_composite_step (n := 133) h133 (by norm_num)
  have h135 : Nat.count Nat.Prime 135 = 32 := count_composite_step (n := 134) h134 (by norm_num)
  have h136 : Nat.count Nat.Prime 136 = 32 := count_composite_step (n := 135) h135 (by norm_num)
  have h137 : Nat.count Nat.Prime 137 = 32 := count_composite_step (n := 136) h136 (by norm_num)
  exact h137

private theorem counted_139 : Nat.count Nat.Prime 139 = 33 := by
  have h138 : Nat.count Nat.Prime 138 = 33 := count_prime_step (n := 137) counted_137 (by norm_num)
  have h139 : Nat.count Nat.Prime 139 = 33 := count_composite_step (n := 138) h138 (by norm_num)
  exact h139

private theorem counted_149 : Nat.count Nat.Prime 149 = 34 := by
  have h140 : Nat.count Nat.Prime 140 = 34 := count_prime_step (n := 139) counted_139 (by norm_num)
  have h141 : Nat.count Nat.Prime 141 = 34 := count_composite_step (n := 140) h140 (by norm_num)
  have h142 : Nat.count Nat.Prime 142 = 34 := count_composite_step (n := 141) h141 (by norm_num)
  have h143 : Nat.count Nat.Prime 143 = 34 := count_composite_step (n := 142) h142 (by norm_num)
  have h144 : Nat.count Nat.Prime 144 = 34 := count_composite_step (n := 143) h143 (by norm_num)
  have h145 : Nat.count Nat.Prime 145 = 34 := count_composite_step (n := 144) h144 (by norm_num)
  have h146 : Nat.count Nat.Prime 146 = 34 := count_composite_step (n := 145) h145 (by norm_num)
  have h147 : Nat.count Nat.Prime 147 = 34 := count_composite_step (n := 146) h146 (by norm_num)
  have h148 : Nat.count Nat.Prime 148 = 34 := count_composite_step (n := 147) h147 (by norm_num)
  have h149 : Nat.count Nat.Prime 149 = 34 := count_composite_step (n := 148) h148 (by norm_num)
  exact h149

private theorem counted_151 : Nat.count Nat.Prime 151 = 35 := by
  have h150 : Nat.count Nat.Prime 150 = 35 := count_prime_step (n := 149) counted_149 (by norm_num)
  have h151 : Nat.count Nat.Prime 151 = 35 := count_composite_step (n := 150) h150 (by norm_num)
  exact h151

private theorem counted_157 : Nat.count Nat.Prime 157 = 36 := by
  have h152 : Nat.count Nat.Prime 152 = 36 := count_prime_step (n := 151) counted_151 (by norm_num)
  have h153 : Nat.count Nat.Prime 153 = 36 := count_composite_step (n := 152) h152 (by norm_num)
  have h154 : Nat.count Nat.Prime 154 = 36 := count_composite_step (n := 153) h153 (by norm_num)
  have h155 : Nat.count Nat.Prime 155 = 36 := count_composite_step (n := 154) h154 (by norm_num)
  have h156 : Nat.count Nat.Prime 156 = 36 := count_composite_step (n := 155) h155 (by norm_num)
  have h157 : Nat.count Nat.Prime 157 = 36 := count_composite_step (n := 156) h156 (by norm_num)
  exact h157

private theorem counted_163 : Nat.count Nat.Prime 163 = 37 := by
  have h158 : Nat.count Nat.Prime 158 = 37 := count_prime_step (n := 157) counted_157 (by norm_num)
  have h159 : Nat.count Nat.Prime 159 = 37 := count_composite_step (n := 158) h158 (by norm_num)
  have h160 : Nat.count Nat.Prime 160 = 37 := count_composite_step (n := 159) h159 (by norm_num)
  have h161 : Nat.count Nat.Prime 161 = 37 := count_composite_step (n := 160) h160 (by norm_num)
  have h162 : Nat.count Nat.Prime 162 = 37 := count_composite_step (n := 161) h161 (by norm_num)
  have h163 : Nat.count Nat.Prime 163 = 37 := count_composite_step (n := 162) h162 (by norm_num)
  exact h163

private theorem counted_167 : Nat.count Nat.Prime 167 = 38 := by
  have h164 : Nat.count Nat.Prime 164 = 38 := count_prime_step (n := 163) counted_163 (by norm_num)
  have h165 : Nat.count Nat.Prime 165 = 38 := count_composite_step (n := 164) h164 (by norm_num)
  have h166 : Nat.count Nat.Prime 166 = 38 := count_composite_step (n := 165) h165 (by norm_num)
  have h167 : Nat.count Nat.Prime 167 = 38 := count_composite_step (n := 166) h166 (by norm_num)
  exact h167

private theorem counted_173 : Nat.count Nat.Prime 173 = 39 := by
  have h168 : Nat.count Nat.Prime 168 = 39 := count_prime_step (n := 167) counted_167 (by norm_num)
  have h169 : Nat.count Nat.Prime 169 = 39 := count_composite_step (n := 168) h168 (by norm_num)
  have h170 : Nat.count Nat.Prime 170 = 39 := count_composite_step (n := 169) h169 (by norm_num)
  have h171 : Nat.count Nat.Prime 171 = 39 := count_composite_step (n := 170) h170 (by norm_num)
  have h172 : Nat.count Nat.Prime 172 = 39 := count_composite_step (n := 171) h171 (by norm_num)
  have h173 : Nat.count Nat.Prime 173 = 39 := count_composite_step (n := 172) h172 (by norm_num)
  exact h173

private theorem counted_179 : Nat.count Nat.Prime 179 = 40 := by
  have h174 : Nat.count Nat.Prime 174 = 40 := count_prime_step (n := 173) counted_173 (by norm_num)
  have h175 : Nat.count Nat.Prime 175 = 40 := count_composite_step (n := 174) h174 (by norm_num)
  have h176 : Nat.count Nat.Prime 176 = 40 := count_composite_step (n := 175) h175 (by norm_num)
  have h177 : Nat.count Nat.Prime 177 = 40 := count_composite_step (n := 176) h176 (by norm_num)
  have h178 : Nat.count Nat.Prime 178 = 40 := count_composite_step (n := 177) h177 (by norm_num)
  have h179 : Nat.count Nat.Prime 179 = 40 := count_composite_step (n := 178) h178 (by norm_num)
  exact h179

private theorem counted_181 : Nat.count Nat.Prime 181 = 41 := by
  have h180 : Nat.count Nat.Prime 180 = 41 := count_prime_step (n := 179) counted_179 (by norm_num)
  have h181 : Nat.count Nat.Prime 181 = 41 := count_composite_step (n := 180) h180 (by norm_num)
  exact h181

private theorem counted_191 : Nat.count Nat.Prime 191 = 42 := by
  have h182 : Nat.count Nat.Prime 182 = 42 := count_prime_step (n := 181) counted_181 (by norm_num)
  have h183 : Nat.count Nat.Prime 183 = 42 := count_composite_step (n := 182) h182 (by norm_num)
  have h184 : Nat.count Nat.Prime 184 = 42 := count_composite_step (n := 183) h183 (by norm_num)
  have h185 : Nat.count Nat.Prime 185 = 42 := count_composite_step (n := 184) h184 (by norm_num)
  have h186 : Nat.count Nat.Prime 186 = 42 := count_composite_step (n := 185) h185 (by norm_num)
  have h187 : Nat.count Nat.Prime 187 = 42 := count_composite_step (n := 186) h186 (by norm_num)
  have h188 : Nat.count Nat.Prime 188 = 42 := count_composite_step (n := 187) h187 (by norm_num)
  have h189 : Nat.count Nat.Prime 189 = 42 := count_composite_step (n := 188) h188 (by norm_num)
  have h190 : Nat.count Nat.Prime 190 = 42 := count_composite_step (n := 189) h189 (by norm_num)
  have h191 : Nat.count Nat.Prime 191 = 42 := count_composite_step (n := 190) h190 (by norm_num)
  exact h191

private theorem counted_193 : Nat.count Nat.Prime 193 = 43 := by
  have h192 : Nat.count Nat.Prime 192 = 43 := count_prime_step (n := 191) counted_191 (by norm_num)
  have h193 : Nat.count Nat.Prime 193 = 43 := count_composite_step (n := 192) h192 (by norm_num)
  exact h193

private theorem counted_197 : Nat.count Nat.Prime 197 = 44 := by
  have h194 : Nat.count Nat.Prime 194 = 44 := count_prime_step (n := 193) counted_193 (by norm_num)
  have h195 : Nat.count Nat.Prime 195 = 44 := count_composite_step (n := 194) h194 (by norm_num)
  have h196 : Nat.count Nat.Prime 196 = 44 := count_composite_step (n := 195) h195 (by norm_num)
  have h197 : Nat.count Nat.Prime 197 = 44 := count_composite_step (n := 196) h196 (by norm_num)
  exact h197

private theorem counted_199 : Nat.count Nat.Prime 199 = 45 := by
  have h198 : Nat.count Nat.Prime 198 = 45 := count_prime_step (n := 197) counted_197 (by norm_num)
  have h199 : Nat.count Nat.Prime 199 = 45 := count_composite_step (n := 198) h198 (by norm_num)
  exact h199

private theorem counted_211 : Nat.count Nat.Prime 211 = 46 := by
  have h200 : Nat.count Nat.Prime 200 = 46 := count_prime_step (n := 199) counted_199 (by norm_num)
  have h201 : Nat.count Nat.Prime 201 = 46 := count_composite_step (n := 200) h200 (by norm_num)
  have h202 : Nat.count Nat.Prime 202 = 46 := count_composite_step (n := 201) h201 (by norm_num)
  have h203 : Nat.count Nat.Prime 203 = 46 := count_composite_step (n := 202) h202 (by norm_num)
  have h204 : Nat.count Nat.Prime 204 = 46 := count_composite_step (n := 203) h203 (by norm_num)
  have h205 : Nat.count Nat.Prime 205 = 46 := count_composite_step (n := 204) h204 (by norm_num)
  have h206 : Nat.count Nat.Prime 206 = 46 := count_composite_step (n := 205) h205 (by norm_num)
  have h207 : Nat.count Nat.Prime 207 = 46 := count_composite_step (n := 206) h206 (by norm_num)
  have h208 : Nat.count Nat.Prime 208 = 46 := count_composite_step (n := 207) h207 (by norm_num)
  have h209 : Nat.count Nat.Prime 209 = 46 := count_composite_step (n := 208) h208 (by norm_num)
  have h210 : Nat.count Nat.Prime 210 = 46 := count_composite_step (n := 209) h209 (by norm_num)
  have h211 : Nat.count Nat.Prime 211 = 46 := count_composite_step (n := 210) h210 (by norm_num)
  exact h211

private theorem counted_223 : Nat.count Nat.Prime 223 = 47 := by
  have h212 : Nat.count Nat.Prime 212 = 47 := count_prime_step (n := 211) counted_211 (by norm_num)
  have h213 : Nat.count Nat.Prime 213 = 47 := count_composite_step (n := 212) h212 (by norm_num)
  have h214 : Nat.count Nat.Prime 214 = 47 := count_composite_step (n := 213) h213 (by norm_num)
  have h215 : Nat.count Nat.Prime 215 = 47 := count_composite_step (n := 214) h214 (by norm_num)
  have h216 : Nat.count Nat.Prime 216 = 47 := count_composite_step (n := 215) h215 (by norm_num)
  have h217 : Nat.count Nat.Prime 217 = 47 := count_composite_step (n := 216) h216 (by norm_num)
  have h218 : Nat.count Nat.Prime 218 = 47 := count_composite_step (n := 217) h217 (by norm_num)
  have h219 : Nat.count Nat.Prime 219 = 47 := count_composite_step (n := 218) h218 (by norm_num)
  have h220 : Nat.count Nat.Prime 220 = 47 := count_composite_step (n := 219) h219 (by norm_num)
  have h221 : Nat.count Nat.Prime 221 = 47 := count_composite_step (n := 220) h220 (by norm_num)
  have h222 : Nat.count Nat.Prime 222 = 47 := count_composite_step (n := 221) h221 (by norm_num)
  have h223 : Nat.count Nat.Prime 223 = 47 := count_composite_step (n := 222) h222 (by norm_num)
  exact h223

private theorem counted_227 : Nat.count Nat.Prime 227 = 48 := by
  have h224 : Nat.count Nat.Prime 224 = 48 := count_prime_step (n := 223) counted_223 (by norm_num)
  have h225 : Nat.count Nat.Prime 225 = 48 := count_composite_step (n := 224) h224 (by norm_num)
  have h226 : Nat.count Nat.Prime 226 = 48 := count_composite_step (n := 225) h225 (by norm_num)
  have h227 : Nat.count Nat.Prime 227 = 48 := count_composite_step (n := 226) h226 (by norm_num)
  exact h227

private theorem counted_229 : Nat.count Nat.Prime 229 = 49 := by
  have h228 : Nat.count Nat.Prime 228 = 49 := count_prime_step (n := 227) counted_227 (by norm_num)
  have h229 : Nat.count Nat.Prime 229 = 49 := count_composite_step (n := 228) h228 (by norm_num)
  exact h229



private noncomputable abbrev primeAt (n : ℕ) := Nat.nth Nat.Prime (n-1)
private theorem prime_at {i p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = i-1) : primeAt i = p := by
  unfold primeAt
  rw [← hc]
  exact Nat.nth_count hp
private def hasOffset (n : ℕ) : Prop :=
  ∃ m : ℕ, 1 < m ∧ m < 8 * primeAt n ∧ (primorial (primeAt n) + m).Prime

private theorem row_1 : hasOffset 1 := by
  unfold hasOffset
  rw [show primeAt 1 = 2 from prime_at (by norm_num) counted_2]
  refine ⟨3, by decide, by decide, ?_⟩
  rw [show primorial 2 = 2 by decide +kernel]
  exact pc_5

private theorem row_2 : hasOffset 2 := by
  unfold hasOffset
  rw [show primeAt 2 = 3 from prime_at (by norm_num) counted_3]
  refine ⟨5, by decide, by decide, ?_⟩
  rw [show primorial 3 = 6 by decide +kernel]
  exact pc_11

private theorem row_3 : hasOffset 3 := by
  unfold hasOffset
  rw [show primeAt 3 = 5 from prime_at (by norm_num) counted_5]
  refine ⟨7, by decide, by decide, ?_⟩
  rw [show primorial 5 = 30 by decide +kernel]
  exact pc_37

private theorem row_4 : hasOffset 4 := by
  unfold hasOffset
  rw [show primeAt 4 = 7 from prime_at (by norm_num) counted_7]
  refine ⟨13, by decide, by decide, ?_⟩
  rw [show primorial 7 = 210 by decide +kernel]
  exact pc_223

private theorem row_5 : hasOffset 5 := by
  unfold hasOffset
  rw [show primeAt 5 = 11 from prime_at (by norm_num) counted_11]
  refine ⟨23, by decide, by decide, ?_⟩
  rw [show primorial 11 = 2310 by decide +kernel]
  exact pc_2333

private theorem row_6 : hasOffset 6 := by
  unfold hasOffset
  rw [show primeAt 6 = 13 from prime_at (by norm_num) counted_13]
  refine ⟨17, by decide, by decide, ?_⟩
  rw [show primorial 13 = 30030 by decide +kernel]
  exact pc_30047

private theorem row_7 : hasOffset 7 := by
  unfold hasOffset
  rw [show primeAt 7 = 17 from prime_at (by norm_num) counted_17]
  refine ⟨19, by decide, by decide, ?_⟩
  rw [show primorial 17 = 510510 by decide +kernel]
  exact pc_510529

private theorem row_8 : hasOffset 8 := by
  unfold hasOffset
  rw [show primeAt 8 = 19 from prime_at (by norm_num) counted_19]
  refine ⟨23, by decide, by decide, ?_⟩
  rw [show primorial 19 = 9699690 by decide +kernel]
  exact pc_9699713

private theorem row_9 : hasOffset 9 := by
  unfold hasOffset
  rw [show primeAt 9 = 23 from prime_at (by norm_num) counted_23]
  refine ⟨37, by decide, by decide, ?_⟩
  rw [show primorial 23 = 223092870 by decide +kernel]
  exact pc_223092907

private theorem row_10 : hasOffset 10 := by
  unfold hasOffset
  rw [show primeAt 10 = 29 from prime_at (by norm_num) counted_29]
  refine ⟨61, by decide, by decide, ?_⟩
  rw [show primorial 29 = 6469693230 by decide +kernel]
  exact pc_6469693291

private theorem row_11 : hasOffset 11 := by
  unfold hasOffset
  rw [show primeAt 11 = 31 from prime_at (by norm_num) counted_31]
  refine ⟨67, by decide, by decide, ?_⟩
  rw [show primorial 31 = 200560490130 by decide +kernel]
  exact pc_200560490197

private theorem row_12 : hasOffset 12 := by
  unfold hasOffset
  rw [show primeAt 12 = 37 from prime_at (by norm_num) counted_37]
  refine ⟨61, by decide, by decide, ?_⟩
  rw [show primorial 37 = 7420738134810 by decide +kernel]
  exact pc_7420738134871

private theorem row_13 : hasOffset 13 := by
  unfold hasOffset
  rw [show primeAt 13 = 41 from prime_at (by norm_num) counted_41]
  refine ⟨71, by decide, by decide, ?_⟩
  rw [show primorial 41 = 304250263527210 by decide +kernel]
  exact pc_304250263527281

private theorem row_14 : hasOffset 14 := by
  unfold hasOffset
  rw [show primeAt 14 = 43 from prime_at (by norm_num) counted_43]
  refine ⟨47, by decide, by decide, ?_⟩
  rw [show primorial 43 = 13082761331670030 by decide +kernel]
  exact pc_13082761331670077

private theorem row_15 : hasOffset 15 := by
  unfold hasOffset
  rw [show primeAt 15 = 47 from prime_at (by norm_num) counted_47]
  refine ⟨107, by decide, by decide, ?_⟩
  rw [show primorial 47 = 614889782588491410 by decide +kernel]
  exact pc_614889782588491517

private theorem row_16 : hasOffset 16 := by
  unfold hasOffset
  rw [show primeAt 16 = 53 from prime_at (by norm_num) counted_53]
  refine ⟨59, by decide, by decide, ?_⟩
  rw [show primorial 53 = 32589158477190044730 by decide +kernel]
  exact pc_32589158477190044789

private theorem row_17 : hasOffset 17 := by
  unfold hasOffset
  rw [show primeAt 17 = 59 from prime_at (by norm_num) counted_59]
  refine ⟨61, by decide, by decide, ?_⟩
  rw [show primorial 59 = 1922760350154212639070 by decide +kernel]
  exact pc_1922760350154212639131

private theorem row_18 : hasOffset 18 := by
  unfold hasOffset
  rw [show primeAt 18 = 61 from prime_at (by norm_num) counted_61]
  refine ⟨109, by decide, by decide, ?_⟩
  rw [show primorial 61 = 117288381359406970983270 by decide +kernel]
  exact pc_117288381359406970983379

private theorem row_19 : hasOffset 19 := by
  unfold hasOffset
  rw [show primeAt 19 = 67 from prime_at (by norm_num) counted_67]
  refine ⟨89, by decide, by decide, ?_⟩
  rw [show primorial 67 = 7858321551080267055879090 by decide +kernel]
  exact pc_7858321551080267055879179

private theorem row_20 : hasOffset 20 := by
  unfold hasOffset
  rw [show primeAt 20 = 71 from prime_at (by norm_num) counted_71]
  refine ⟨103, by decide, by decide, ?_⟩
  rw [show primorial 71 = 557940830126698960967415390 by decide +kernel]
  exact pc_557940830126698960967415493

private theorem row_21 : hasOffset 21 := by
  unfold hasOffset
  rw [show primeAt 21 = 73 from prime_at (by norm_num) counted_73]
  refine ⟨79, by decide, by decide, ?_⟩
  rw [show primorial 73 = 40729680599249024150621323470 by decide +kernel]
  exact pc_40729680599249024150621323549

private theorem row_22 : hasOffset 22 := by
  unfold hasOffset
  rw [show primeAt 22 = 79 from prime_at (by norm_num) counted_79]
  refine ⟨151, by decide, by decide, ?_⟩
  rw [show primorial 79 = 3217644767340672907899084554130 by decide +kernel]
  exact pc_3217644767340672907899084554281

private theorem row_23 : hasOffset 23 := by
  unfold hasOffset
  rw [show primeAt 23 = 83 from prime_at (by norm_num) counted_83]
  refine ⟨197, by decide, by decide, ?_⟩
  rw [show primorial 83 = 267064515689275851355624017992790 by decide +kernel]
  exact pc_267064515689275851355624017992987

private theorem row_24 : hasOffset 24 := by
  unfold hasOffset
  rw [show primeAt 24 = 89 from prime_at (by norm_num) counted_89]
  refine ⟨101, by decide, by decide, ?_⟩
  rw [show primorial 89 = 23768741896345550770650537601358310 by decide +kernel]
  exact pc_23768741896345550770650537601358411

private theorem row_25 : hasOffset 25 := by
  unfold hasOffset
  rw [show primeAt 25 = 97 from prime_at (by norm_num) counted_97]
  refine ⟨103, by decide, by decide, ?_⟩
  rw [show primorial 97 = 2305567963945518424753102147331756070 by decide +kernel]
  exact pc_2305567963945518424753102147331756173

private theorem row_26 : hasOffset 26 := by
  unfold hasOffset
  rw [show primeAt 26 = 101 from prime_at (by norm_num) counted_101]
  refine ⟨233, by decide, by decide, ?_⟩
  rw [show primorial 101 = 232862364358497360900063316880507363070 by decide +kernel]
  exact pc_232862364358497360900063316880507363303

private theorem row_27 : hasOffset 27 := by
  unfold hasOffset
  rw [show primeAt 27 = 103 from prime_at (by norm_num) counted_103]
  refine ⟨223, by decide, by decide, ?_⟩
  rw [show primorial 103 = 23984823528925228172706521638692258396210 by decide +kernel]
  exact pc_23984823528925228172706521638692258396433

private theorem row_28 : hasOffset 28 := by
  unfold hasOffset
  rw [show primeAt 28 = 107 from prime_at (by norm_num) counted_107]
  refine ⟨127, by decide, by decide, ?_⟩
  rw [show primorial 107 = 2566376117594999414479597815340071648394470 by decide +kernel]
  exact pc_2566376117594999414479597815340071648394597

private theorem row_29 : hasOffset 29 := by
  unfold hasOffset
  rw [show primeAt 29 = 109 from prime_at (by norm_num) counted_109]
  refine ⟨223, by decide, by decide, ?_⟩
  rw [show primorial 109 = 279734996817854936178276161872067809674997230 by decide +kernel]
  exact pc_279734996817854936178276161872067809674997453

private theorem row_30 : hasOffset 30 := by
  unfold hasOffset
  rw [show primeAt 30 = 113 from prime_at (by norm_num) counted_113]
  refine ⟨191, by decide, by decide, ?_⟩
  rw [show primorial 113 = 31610054640417607788145206291543662493274686990 by decide +kernel]
  exact pc_31610054640417607788145206291543662493274687181

private theorem row_31 : hasOffset 31 := by
  unfold hasOffset
  rw [show primeAt 31 = 127 from prime_at (by norm_num) counted_127]
  refine ⟨163, by decide, by decide, ?_⟩
  rw [show primorial 127 = 4014476939333036189094441199026045136645885247730 by decide +kernel]
  exact pc_4014476939333036189094441199026045136645885247893

private theorem row_32 : hasOffset 32 := by
  unfold hasOffset
  rw [show primeAt 32 = 131 from prime_at (by norm_num) counted_131]
  refine ⟨229, by decide, by decide, ?_⟩
  rw [show primorial 131 = 525896479052627740771371797072411912900610967452630 by decide +kernel]
  exact pc_525896479052627740771371797072411912900610967452859

private theorem row_33 : hasOffset 33 := by
  unfold hasOffset
  rw [show primeAt 33 = 137 from prime_at (by norm_num) counted_137]
  refine ⟨643, by decide, by decide, ?_⟩
  rw [show primorial 137 = 72047817630210000485677936198920432067383702541010310 by decide +kernel]
  exact pc_72047817630210000485677936198920432067383702541010953

private theorem row_34 : hasOffset 34 := by
  unfold hasOffset
  rw [show primeAt 34 = 139 from prime_at (by norm_num) counted_139]
  refine ⟨239, by decide, by decide, ?_⟩
  rw [show primorial 139 = 10014646650599190067509233131649940057366334653200433090 by decide +kernel]
  exact pc_10014646650599190067509233131649940057366334653200433329

private theorem row_35 : hasOffset 35 := by
  unfold hasOffset
  rw [show primeAt 35 = 149 from prime_at (by norm_num) counted_149]
  refine ⟨157, by decide, by decide, ?_⟩
  rw [show primorial 149 = 1492182350939279320058875736615841068547583863326864530410 by decide +kernel]
  exact pc_1492182350939279320058875736615841068547583863326864530567

private theorem row_36 : hasOffset 36 := by
  unfold hasOffset
  rw [show primeAt 36 = 151 from prime_at (by norm_num) counted_151]
  refine ⟨167, by decide, by decide, ?_⟩
  rw [show primorial 151 = 225319534991831177328890236228992001350685163362356544091910 by decide +kernel]
  exact pc_225319534991831177328890236228992001350685163362356544092077

private theorem row_37 : hasOffset 37 := by
  unfold hasOffset
  rw [show primeAt 37 = 157 from prime_at (by norm_num) counted_157]
  refine ⟨439, by decide, by decide, ?_⟩
  rw [show primorial 157 = 35375166993717494840635767087951744212057570647889977422429870 by decide +kernel]
  exact pc_35375166993717494840635767087951744212057570647889977422430309

private theorem row_38 : hasOffset 38 := by
  unfold hasOffset
  rw [show primeAt 38 = 163 from prime_at (by norm_num) counted_163]
  refine ⟨239, by decide, by decide, ?_⟩
  rw [show primorial 163 = 5766152219975951659023630035336134306565384015606066319856068810 by decide +kernel]
  exact pc_5766152219975951659023630035336134306565384015606066319856069049

private theorem row_39 : hasOffset 39 := by
  unfold hasOffset
  rw [show primeAt 39 = 167 from prime_at (by norm_num) counted_167]
  refine ⟨199, by decide, by decide, ?_⟩
  rw [show primorial 167 = 962947420735983927056946215901134429196419130606213075415963491270 by decide +kernel]
  exact pc_962947420735983927056946215901134429196419130606213075415963491469

private theorem row_40 : hasOffset 40 := by
  unfold hasOffset
  rw [show primeAt 40 = 173 from prime_at (by norm_num) counted_173]
  refine ⟨191, by decide, by decide, ?_⟩
  rw [show primorial 173 = 166589903787325219380851695350896256250980509594874862046961683989710 by decide +kernel]
  exact pc_166589903787325219380851695350896256250980509594874862046961683989901

private theorem row_41 : hasOffset 41 := by
  unfold hasOffset
  rw [show primeAt 41 = 179 from prime_at (by norm_num) counted_179]
  refine ⟨331, by decide, by decide, ?_⟩
  rw [show primorial 179 = 29819592777931214269172453467810429868925511217482600306406141434158090 by decide +kernel]
  exact pc_29819592777931214269172453467810429868925511217482600306406141434158421

private theorem row_42 : hasOffset 42 := by
  unfold hasOffset
  rw [show primeAt 42 = 181 from prime_at (by norm_num) counted_181]
  refine ⟨383, by decide, by decide, ?_⟩
  rw [show primorial 181 = 5397346292805549782720214077673687806275517530364350655459511599582614290 by decide +kernel]
  exact pc_5397346292805549782720214077673687806275517530364350655459511599582614673

private theorem row_43 : hasOffset 43 := by
  unfold hasOffset
  rw [show primeAt 43 = 191 from prime_at (by norm_num) counted_191]
  refine ⟨233, by decide, by decide, ?_⟩
  rw [show primorial 191 = 1030893141925860008499560888835674370998623848299590975192766715520279329390 by decide +kernel]
  exact pc_1030893141925860008499560888835674370998623848299590975192766715520279329623

private theorem row_44 : hasOffset 44 := by
  unfold hasOffset
  rw [show primeAt 44 = 193 from prime_at (by norm_num) counted_193]
  refine ⟨1019, by decide, by decide, ?_⟩
  rw [show primorial 193 = 198962376391690981640415251545285153602734402721821058212203976095413910572270 by decide +kernel]
  exact pc_198962376391690981640415251545285153602734402721821058212203976095413910573289

private theorem row_45 : hasOffset 45 := by
  unfold hasOffset
  rw [show primeAt 45 = 197 from prime_at (by norm_num) counted_197]
  refine ⟨347, by decide, by decide, ?_⟩
  rw [show primorial 197 = 39195588149163123383161804554421175259738677336198748467804183290796540382737190 by decide +kernel]
  exact pc_39195588149163123383161804554421175259738677336198748467804183290796540382737537

private theorem row_46 : hasOffset 46 := by
  unfold hasOffset
  rw [show primeAt 46 = 199 from prime_at (by norm_num) counted_199]
  refine ⟨773, by decide, by decide, ?_⟩
  rw [show primorial 199 = 7799922041683461553249199106329813876687996789903550945093032474868511536164700810 by decide +kernel]
  exact pc_7799922041683461553249199106329813876687996789903550945093032474868511536164701583

private theorem row_47 : hasOffset 47 := by
  unfold hasOffset
  rw [show primeAt 47 = 211 from prime_at (by norm_num) counted_211]
  refine ⟨827, by decide, by decide, ?_⟩
  rw [show primorial 211 = 1645783550795210387735581011435590727981167322669649249414629852197255934130751870910 by decide +kernel]
  exact pc_1645783550795210387735581011435590727981167322669649249414629852197255934130751871737

private theorem row_48 : hasOffset 48 := by
  unfold hasOffset
  rw [show primeAt 48 = 223 from prime_at (by norm_num) counted_223]
  refine ⟨313, by decide, by decide, ?_⟩
  rw [show primorial 223 = 367009731827331916465034565550136732339800312955331782619462457039988073311157667212930 by decide +kernel]
  exact pc_367009731827331916465034565550136732339800312955331782619462457039988073311157667213243

private theorem row_49 : hasOffset 49 := by
  unfold hasOffset
  rw [show primeAt 49 = 227 from prime_at (by norm_num) counted_227]
  refine ⟨383, by decide, by decide, ?_⟩
  rw [show primorial 227 = 83311209124804345037562846379881038241134671040860314654617977748077292641632790457335110 by decide +kernel]
  exact pc_83311209124804345037562846379881038241134671040860314654617977748077292641632790457335493

private theorem row_50 : hasOffset 50 := by
  unfold hasOffset
  rw [show primeAt 50 = 229 from prime_at (by norm_num) counted_229]
  refine ⟨1493, by decide, by decide, ?_⟩
  rw [show primorial 229 = 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740190 by decide +kernel]
  exact pc_19078266889580195013601891820992757757219839668357012055907516904309700014933909014729741683

private theorem finite_range_proof (n : ℕ) (hl : 1 ≤ n) (hh : n ≤ 50) : hasOffset n := by
  interval_cases n
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5
  · exact row_6
  · exact row_7
  · exact row_8
  · exact row_9
  · exact row_10
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15
  · exact row_16
  · exact row_17
  · exact row_18
  · exact row_19
  · exact row_20
  · exact row_21
  · exact row_22
  · exact row_23
  · exact row_24
  · exact row_25
  · exact row_26
  · exact row_27
  · exact row_28
  · exact row_29
  · exact row_30
  · exact row_31
  · exact row_32
  · exact row_33
  · exact row_34
  · exact row_35
  · exact row_36
  · exact row_37
  · exact row_38
  · exact row_39
  · exact row_40
  · exact row_41
  · exact row_42
  · exact row_43
  · exact row_44
  · exact row_45
  · exact row_46
  · exact row_47
  · exact row_48
  · exact row_49
  · exact row_50

end OMA.S_oeis_a097587

theorem OMA.solution : OMA.R_oeis_a097587_R1.H1 := OMA.S_oeis_a097587.finite_range_proof
