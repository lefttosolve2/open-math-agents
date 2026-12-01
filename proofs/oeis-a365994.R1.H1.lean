import OMAReductions.R_oeis_a365994_R1

/-! Each row records the prime factors of the successive terms for one starting
value. The checker reconstructs the divisors, tests all zero-free factor pairs,
and follows the least successor until the set of successors is empty. -/

namespace OMA.MultiplyWithZero

open OMA.S_oeis_a365994
open scoped Pointwise

private abbrev Factor := {p : ℕ // p.Prime}

private def number (fs : List Factor) : ℕ := (fs.map Subtype.val).prod

private def divs : List Factor → Finset ℕ
  | [] => {1}
  | p :: ps => ({1, p.val} : Finset ℕ) * divs ps

private theorem divs_eq (fs : List Factor) : divs fs = (number fs).divisors := by
  induction fs with
  | nil => simp [number, divs]
  | cons p ps ih => simp [divs, number, Nat.divisors_mul, p.property.divisors, ih]
private def successors (fs : List Factor) (k : ℕ) : Finset ℕ :=
  ((divs fs).filter (fun d => zeroFree d ∧ zeroFree (k / d))).image
    (fun d => d * 10 ^ ((Nat.digits 10 (k / d)).length + 1) + k / d)

private def checkTrace (k : ℕ) : List (List Factor) → Bool
  | [] => false
  | fs :: rest =>
    decide (number fs = k) &&
      (let S := successors fs k
       if h : S.Nonempty then checkTrace (S.min' h) rest else true)

private theorem checkTrace_sound (trace : List (List Factor)) (k : ℕ)
    (h : checkTrace k trace = true) : ∃ m : ℕ, succs (step^[m] k) = ∅ := by
  induction trace generalizing k with
  | nil => simp [checkTrace] at h
  | cons fs rest ih =>
    simp only [checkTrace, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨he, h⟩ := h
    have hs : successors fs k = succs k := by
      simp [successors, divs_eq, he, succs]
    by_cases hn : (succs k).Nonempty
    · have hs' : (successors fs k).Nonempty := hs.symm ▸ hn
      simp only [hs', dif_pos] at h
      have hm : (successors fs k).min' hs' = step k := by simp [step, hn, hs]
      rw [hm] at h
      obtain ⟨m, hm'⟩ := ih _ h
      exact ⟨m + 1, by simpa [Function.iterate_succ_apply] using hm'⟩
    · exact ⟨0, Finset.not_nonempty_iff_eq_empty.mp hn⟩

private theorem binPow_eq {M : Type} [Monoid M] (k : ℕ) (a : M) : npowBinRec k a = a ^ k := by
  change npowBinRecAuto k a = _
  rw [← npowRec_eq_npowBinRec]
  induction k with
  | zero => simp [npowRecAuto, npowRec]
  | succ k ih => simpa [npowRecAuto, npowRec, pow_succ] using congrArg (· * a) ih

private def lucasFactor (n : ℕ) (a : ZMod n) (fs : List Factor) (hprod : number fs = n-1)
    (ha : npowBinRec (n-1) a = 1)
    (hf : ∀ z ∈ fs, npowBinRec ((n-1)/z.val) a ≠ 1) : Factor :=
  ⟨n, lucas_primality n a (by simpa only [binPow_eq] using ha) fun q hq hd => by
    have hd' : q ∣ (fs.map Subtype.val).prod := by
      change q ∣ number fs
      rwa [hprod]
    obtain ⟨r, hr, hqr⟩ := (Nat.prime_iff.1 hq).dvd_prod_iff.1 hd'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq z.property).1 hqr
    simpa only [← binPow_eq] using hf z hz⟩

private def p2 : Factor := ⟨2, by norm_num⟩
private def p3 : Factor := ⟨3, by norm_num⟩
private def p5 : Factor := ⟨5, by norm_num⟩
private def p7 : Factor := ⟨7, by norm_num⟩
private def p11 : Factor := ⟨11, by norm_num⟩
private def p13 : Factor := ⟨13, by norm_num⟩
private def p17 : Factor := ⟨17, by norm_num⟩
private def p19 : Factor := ⟨19, by norm_num⟩
private def p23 : Factor := ⟨23, by norm_num⟩
private def p29 : Factor := ⟨29, by norm_num⟩
private def p31 : Factor := ⟨31, by norm_num⟩
private def p37 : Factor := ⟨37, by norm_num⟩
private def p41 : Factor := ⟨41, by norm_num⟩
private def p43 : Factor := ⟨43, by norm_num⟩
private def p47 : Factor := ⟨47, by norm_num⟩
private def p53 : Factor := ⟨53, by norm_num⟩
private def p59 : Factor := ⟨59, by norm_num⟩
private def p61 : Factor := ⟨61, by norm_num⟩
private def p67 : Factor := ⟨67, by norm_num⟩
private def p71 : Factor := ⟨71, by norm_num⟩
private def p73 : Factor := ⟨73, by norm_num⟩
private def p79 : Factor := ⟨79, by norm_num⟩
private def p83 : Factor := ⟨83, by norm_num⟩
private def p89 : Factor := ⟨89, by norm_num⟩
private def p97 : Factor := ⟨97, by norm_num⟩
private def p101 : Factor := ⟨101, by norm_num⟩
private def p103 : Factor := ⟨103, by norm_num⟩
private def p107 : Factor := ⟨107, by norm_num⟩
private def p109 : Factor := ⟨109, by norm_num⟩
private def p113 : Factor := ⟨113, by norm_num⟩
private def p127 : Factor := ⟨127, by norm_num⟩
private def p131 : Factor := ⟨131, by norm_num⟩
private def p137 : Factor := ⟨137, by norm_num⟩
private def p139 : Factor := ⟨139, by norm_num⟩
private def p149 : Factor := ⟨149, by norm_num⟩
private def p151 : Factor := ⟨151, by norm_num⟩
private def p157 : Factor := ⟨157, by norm_num⟩
private def p163 : Factor := ⟨163, by norm_num⟩
private def p167 : Factor := ⟨167, by norm_num⟩
private def p173 : Factor := ⟨173, by norm_num⟩
private def p179 : Factor := ⟨179, by norm_num⟩
private def p181 : Factor := ⟨181, by norm_num⟩
private def p191 : Factor := ⟨191, by norm_num⟩
private def p193 : Factor := ⟨193, by norm_num⟩
private def p197 : Factor := ⟨197, by norm_num⟩
private def p199 : Factor := ⟨199, by norm_num⟩
private def p211 : Factor := ⟨211, by norm_num⟩
private def p223 : Factor := ⟨223, by norm_num⟩
private def p227 : Factor := ⟨227, by norm_num⟩
private def p229 : Factor := ⟨229, by norm_num⟩
private def p233 : Factor := ⟨233, by norm_num⟩
private def p239 : Factor := ⟨239, by norm_num⟩
private def p241 : Factor := ⟨241, by norm_num⟩
private def p251 : Factor := ⟨251, by norm_num⟩
private def p257 : Factor := ⟨257, by norm_num⟩
private def p263 : Factor := ⟨263, by norm_num⟩
private def p269 : Factor := ⟨269, by norm_num⟩
private def p271 : Factor := ⟨271, by norm_num⟩
private def p281 : Factor := ⟨281, by norm_num⟩
private def p283 : Factor := ⟨283, by norm_num⟩
private def p293 : Factor := ⟨293, by norm_num⟩
private def p307 : Factor := ⟨307, by norm_num⟩
private def p311 : Factor := ⟨311, by norm_num⟩
private def p313 : Factor := ⟨313, by norm_num⟩
private def p317 : Factor := ⟨317, by norm_num⟩
private def p331 : Factor := ⟨331, by norm_num⟩
private def p337 : Factor := ⟨337, by norm_num⟩
private def p347 : Factor := ⟨347, by norm_num⟩
private def p349 : Factor := ⟨349, by norm_num⟩
private def p353 : Factor := ⟨353, by norm_num⟩
private def p359 : Factor := ⟨359, by norm_num⟩
private def p367 : Factor := ⟨367, by norm_num⟩
private def p373 : Factor := ⟨373, by norm_num⟩
private def p379 : Factor := ⟨379, by norm_num⟩
private def p383 : Factor := ⟨383, by norm_num⟩
private def p397 : Factor := ⟨397, by norm_num⟩
private def p409 : Factor := ⟨409, by norm_num⟩
private def p421 : Factor := ⟨421, by norm_num⟩
private def p431 : Factor := ⟨431, by norm_num⟩
private def p433 : Factor := ⟨433, by norm_num⟩
private def p439 : Factor := ⟨439, by norm_num⟩
private def p443 : Factor := ⟨443, by norm_num⟩
private def p449 : Factor := ⟨449, by norm_num⟩
private def p457 : Factor := ⟨457, by norm_num⟩
private def p479 : Factor := ⟨479, by norm_num⟩
private def p491 : Factor := ⟨491, by norm_num⟩
private def p509 : Factor := ⟨509, by norm_num⟩
private def p523 : Factor := ⟨523, by norm_num⟩
private def p541 : Factor := ⟨541, by norm_num⟩
private def p547 : Factor := ⟨547, by norm_num⟩
private def p563 : Factor := ⟨563, by norm_num⟩
private def p571 : Factor := ⟨571, by norm_num⟩
private def p577 : Factor := ⟨577, by norm_num⟩
private def p599 : Factor := ⟨599, by norm_num⟩
private def p607 : Factor := ⟨607, by norm_num⟩
private def p613 : Factor := ⟨613, by norm_num⟩
private def p617 : Factor := ⟨617, by norm_num⟩
private def p619 : Factor := ⟨619, by norm_num⟩
private def p631 : Factor := ⟨631, by norm_num⟩
private def p647 : Factor := ⟨647, by norm_num⟩
private def p653 : Factor := ⟨653, by norm_num⟩
private def p683 : Factor := ⟨683, by norm_num⟩
private def p709 : Factor := ⟨709, by norm_num⟩
private def p719 : Factor := ⟨719, by norm_num⟩
private def p743 : Factor := ⟨743, by norm_num⟩
private def p761 : Factor := ⟨761, by norm_num⟩
private def p773 : Factor := ⟨773, by norm_num⟩
private def p787 : Factor := ⟨787, by norm_num⟩
private def p797 : Factor := ⟨797, by norm_num⟩
private def p809 : Factor := ⟨809, by norm_num⟩
private def p821 : Factor := ⟨821, by norm_num⟩
private def p823 : Factor := ⟨823, by norm_num⟩
private def p827 : Factor := ⟨827, by norm_num⟩
private def p853 : Factor := ⟨853, by norm_num⟩
private def p863 : Factor := ⟨863, by norm_num⟩
private def p881 : Factor := ⟨881, by norm_num⟩
private def p907 : Factor := ⟨907, by norm_num⟩
private def p919 : Factor := ⟨919, by norm_num⟩
private def p947 : Factor := ⟨947, by norm_num⟩
private def p953 : Factor := ⟨953, by norm_num⟩
private def p991 : Factor := ⟨991, by norm_num⟩
private def p1009 : Factor := ⟨1009, by norm_num⟩
private def p1013 : Factor := ⟨1013, by norm_num⟩
private def p1019 : Factor := ⟨1019, by norm_num⟩
private def p1021 : Factor := ⟨1021, by norm_num⟩
private def p1031 : Factor := ⟨1031, by norm_num⟩
private def p1033 : Factor := ⟨1033, by norm_num⟩
private def p1039 : Factor := ⟨1039, by norm_num⟩
private def p1051 : Factor := ⟨1051, by norm_num⟩
private def p1061 : Factor := ⟨1061, by norm_num⟩
private def p1063 : Factor := ⟨1063, by norm_num⟩
private def p1069 : Factor := ⟨1069, by norm_num⟩
private def p1087 : Factor := ⟨1087, by norm_num⟩
private def p1091 : Factor := ⟨1091, by norm_num⟩
private def p1093 : Factor := ⟨1093, by norm_num⟩
private def p1097 : Factor := ⟨1097, by norm_num⟩
private def p1109 : Factor := ⟨1109, by norm_num⟩
private def p1213 : Factor := ⟨1213, by norm_num⟩
private def p1217 : Factor := ⟨1217, by norm_num⟩
private def p1231 : Factor := ⟨1231, by norm_num⟩
private def p1249 : Factor := ⟨1249, by norm_num⟩
private def p1277 : Factor := ⟨1277, by norm_num⟩
private def p1279 : Factor := ⟨1279, by norm_num⟩
private def p1283 : Factor := ⟨1283, by norm_num⟩
private def p1289 : Factor := ⟨1289, by norm_num⟩
private def p1297 : Factor := ⟨1297, by norm_num⟩
private def p1301 : Factor := ⟨1301, by norm_num⟩
private def p1319 : Factor := ⟨1319, by norm_num⟩
private def p1327 : Factor := ⟨1327, by norm_num⟩
private def p1373 : Factor := ⟨1373, by norm_num⟩
private def p1399 : Factor := ⟨1399, by norm_num⟩
private def p1427 : Factor := ⟨1427, by norm_num⟩
private def p1429 : Factor := ⟨1429, by norm_num⟩
private def p1433 : Factor := ⟨1433, by norm_num⟩
private def p1451 : Factor := ⟨1451, by norm_num⟩
private def p1489 : Factor := ⟨1489, by norm_num⟩
private def p1499 : Factor := ⟨1499, by norm_num⟩
private def p1553 : Factor := ⟨1553, by norm_num⟩
private def p1559 : Factor := ⟨1559, by norm_num⟩
private def p1583 : Factor := ⟨1583, by norm_num⟩
private def p1607 : Factor := ⟨1607, by norm_num⟩
private def p1609 : Factor := ⟨1609, by norm_num⟩
private def p1613 : Factor := ⟨1613, by norm_num⟩
private def p1621 : Factor := ⟨1621, by norm_num⟩
private def p1669 : Factor := ⟨1669, by norm_num⟩
private def p1721 : Factor := ⟨1721, by norm_num⟩
private def p1723 : Factor := ⟨1723, by norm_num⟩
private def p1753 : Factor := ⟨1753, by norm_num⟩
private def p1777 : Factor := ⟨1777, by norm_num⟩
private def p1801 : Factor := ⟨1801, by norm_num⟩
private def p1993 : Factor := ⟨1993, by norm_num⟩
private def p2017 : Factor := ⟨2017, by norm_num⟩
private def p2053 : Factor := ⟨2053, by norm_num⟩
private def p2083 : Factor := ⟨2083, by norm_num⟩
private def p2089 : Factor := ⟨2089, by norm_num⟩
private def p2131 : Factor := ⟨2131, by norm_num⟩
private def p2153 : Factor := ⟨2153, by norm_num⟩
private def p2203 : Factor := ⟨2203, by norm_num⟩
private def p2251 : Factor := ⟨2251, by norm_num⟩
private def p2281 : Factor := ⟨2281, by norm_num⟩
private def p2293 : Factor := ⟨2293, by norm_num⟩
private def p2309 : Factor := ⟨2309, by norm_num⟩
private def p2339 : Factor := ⟨2339, by norm_num⟩
private def p2437 : Factor := ⟨2437, by norm_num⟩
private def p2447 : Factor := ⟨2447, by norm_num⟩
private def p2477 : Factor := ⟨2477, by norm_num⟩
private def p2549 : Factor := ⟨2549, by norm_num⟩
private def p2591 : Factor := ⟨2591, by norm_num⟩
private def p2593 : Factor := ⟨2593, by norm_num⟩
private def p2609 : Factor := ⟨2609, by norm_num⟩
private def p2657 : Factor := ⟨2657, by norm_num⟩
private def p2711 : Factor := ⟨2711, by norm_num⟩
private def p2791 : Factor := ⟨2791, by norm_num⟩
private def p2917 : Factor := ⟨2917, by norm_num⟩
private def p2927 : Factor := ⟨2927, by norm_num⟩
private def p2957 : Factor := ⟨2957, by norm_num⟩
private def p3001 : Factor := ⟨3001, by norm_num⟩
private def p3011 : Factor := ⟨3011, by norm_num⟩
private def p3079 : Factor := ⟨3079, by norm_num⟩
private def p3083 : Factor := ⟨3083, by norm_num⟩
private def p3109 : Factor := ⟨3109, by norm_num⟩
private def p3137 : Factor := ⟨3137, by norm_num⟩
private def p3299 : Factor := ⟨3299, by norm_num⟩
private def p3313 : Factor := ⟨3313, by norm_num⟩
private def p3371 : Factor := ⟨3371, by norm_num⟩
private def p3457 : Factor := ⟨3457, by norm_num⟩
private def p3461 : Factor := ⟨3461, by norm_num⟩
private def p3491 : Factor := ⟨3491, by norm_num⟩
private def p3499 : Factor := ⟨3499, by norm_num⟩
private def p3517 : Factor := ⟨3517, by norm_num⟩
private def p3547 : Factor := ⟨3547, by norm_num⟩
private def p3583 : Factor := ⟨3583, by norm_num⟩
private def p3673 : Factor := ⟨3673, by norm_num⟩
private def p3677 : Factor := ⟨3677, by norm_num⟩
private def p3769 : Factor := ⟨3769, by norm_num⟩
private def p3793 : Factor := ⟨3793, by norm_num⟩
private def p3803 : Factor := ⟨3803, by norm_num⟩
private def p3853 : Factor := ⟨3853, by norm_num⟩
private def p3881 : Factor := ⟨3881, by norm_num⟩
private def p3907 : Factor := ⟨3907, by norm_num⟩
private def p3923 : Factor := ⟨3923, by norm_num⟩
private def p3943 : Factor := ⟨3943, by norm_num⟩
private def p3947 : Factor := ⟨3947, by norm_num⟩
private def p4001 : Factor := ⟨4001, by norm_num⟩
private def p4139 : Factor := ⟨4139, by norm_num⟩
private def p4337 : Factor := ⟨4337, by norm_num⟩
private def p4567 : Factor := ⟨4567, by norm_num⟩
private def p4657 : Factor := ⟨4657, by norm_num⟩
private def p4691 : Factor := ⟨4691, by norm_num⟩
private def p4793 : Factor := ⟨4793, by norm_num⟩
private def p4831 : Factor := ⟨4831, by norm_num⟩
private def p4871 : Factor := ⟨4871, by norm_num⟩
private def p4969 : Factor := ⟨4969, by norm_num⟩
private def p4987 : Factor := ⟨4987, by norm_num⟩
private def p4999 : Factor := ⟨4999, by norm_num⟩
private def p5147 : Factor := ⟨5147, by norm_num⟩
private def p5167 : Factor := ⟨5167, by norm_num⟩
private def p5231 : Factor := ⟨5231, by norm_num⟩
private def p5323 : Factor := ⟨5323, by norm_num⟩
private def p5419 : Factor := ⟨5419, by norm_num⟩
private def p5431 : Factor := ⟨5431, by norm_num⟩
private def p5581 : Factor := ⟨5581, by norm_num⟩
private def p5843 : Factor := ⟨5843, by norm_num⟩
private def p5903 : Factor := ⟨5903, by norm_num⟩
private def p6053 : Factor := ⟨6053, by norm_num⟩
private def p6221 : Factor := ⟨6221, by norm_num⟩
private def p6271 : Factor := ⟨6271, by norm_num⟩
private def p6337 : Factor := ⟨6337, by norm_num⟩
private def p6607 : Factor := ⟨6607, by norm_num⟩
private def p6679 : Factor := ⟨6679, by norm_num⟩
private def p6733 : Factor := ⟨6733, by norm_num⟩
private def p6829 : Factor := ⟨6829, by norm_num⟩
private def p6841 : Factor := ⟨6841, by norm_num⟩
private def p6959 : Factor := ⟨6959, by norm_num⟩
private def p7109 : Factor := ⟨7109, by norm_num⟩
private def p7177 : Factor := ⟨7177, by norm_num⟩
private def p7211 : Factor := ⟨7211, by norm_num⟩
private def p7393 : Factor := ⟨7393, by norm_num⟩
private def p7417 : Factor := ⟨7417, by norm_num⟩
private def p7481 : Factor := ⟨7481, by norm_num⟩
private def p7823 : Factor := ⟨7823, by norm_num⟩
private def p8017 : Factor := ⟨8017, by norm_num⟩
private def p8101 : Factor := ⟨8101, by norm_num⟩
private def p8293 : Factor := ⟨8293, by norm_num⟩
private def p8693 : Factor := ⟨8693, by norm_num⟩
private def p8867 : Factor := ⟨8867, by norm_num⟩
private def p9277 : Factor := ⟨9277, by norm_num⟩
private def p9473 : Factor := ⟨9473, by norm_num⟩
private def p9601 : Factor := ⟨9601, by norm_num⟩
private def p9623 : Factor := ⟨9623, by norm_num⟩
private def p9631 : Factor := ⟨9631, by norm_num⟩
private def p9679 : Factor := ⟨9679, by norm_num⟩
private def p9689 : Factor := ⟨9689, by norm_num⟩
private def p10151 : Factor :=
  lucasFactor 10151 7 [p2, p5, p5, p7, p29]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p10271 : Factor :=
  lucasFactor 10271 7 [p2, p5, p13, p79]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p10313 : Factor :=
  lucasFactor 10313 3 [p2, p2, p2, p1289]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p11093 : Factor :=
  lucasFactor 11093 2 [p2, p2, p47, p59]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p11593 : Factor :=
  lucasFactor 11593 5 [p2, p2, p2, p3, p3, p7, p23]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p11783 : Factor :=
  lucasFactor 11783 5 [p2, p43, p137]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p11909 : Factor :=
  lucasFactor 11909 2 [p2, p2, p13, p229]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p12107 : Factor :=
  lucasFactor 12107 2 [p2, p6053]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p12671 : Factor :=
  lucasFactor 12671 14 [p2, p5, p7, p181]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p12799 : Factor :=
  lucasFactor 12799 13 [p2, p3, p3, p3, p3, p79]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p13093 : Factor :=
  lucasFactor 13093 6 [p2, p2, p3, p1091]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p13613 : Factor :=
  lucasFactor 13613 2 [p2, p2, p41, p83]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p14029 : Factor :=
  lucasFactor 14029 6 [p2, p2, p3, p7, p167]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p14341 : Factor :=
  lucasFactor 14341 2 [p2, p2, p3, p5, p239]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p14447 : Factor :=
  lucasFactor 14447 5 [p2, p31, p233]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p14713 : Factor :=
  lucasFactor 14713 5 [p2, p2, p2, p3, p613]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p14717 : Factor :=
  lucasFactor 14717 2 [p2, p2, p13, p283]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p14813 : Factor :=
  lucasFactor 14813 2 [p2, p2, p7, p23, p23]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p14869 : Factor :=
  lucasFactor 14869 2 [p2, p2, p3, p3, p7, p59]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p14897 : Factor :=
  lucasFactor 14897 3 [p2, p2, p2, p2, p7, p7, p19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p15073 : Factor :=
  lucasFactor 15073 5 [p2, p2, p2, p2, p2, p3, p157]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p15107 : Factor :=
  lucasFactor 15107 2 [p2, p7, p13, p83]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p15173 : Factor :=
  lucasFactor 15173 2 [p2, p2, p3793]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p15647 : Factor :=
  lucasFactor 15647 5 [p2, p7823]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p16691 : Factor :=
  lucasFactor 16691 6 [p2, p5, p1669]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p16787 : Factor :=
  lucasFactor 16787 2 [p2, p7, p11, p109]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p17047 : Factor :=
  lucasFactor 17047 3 [p2, p3, p3, p947]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p17923 : Factor :=
  lucasFactor 17923 2 [p2, p3, p29, p103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p18269 : Factor :=
  lucasFactor 18269 2 [p2, p2, p4567]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p19559 : Factor :=
  lucasFactor 19559 13 [p2, p7, p11, p127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p19603 : Factor :=
  lucasFactor 19603 2 [p2, p3, p3, p3, p3, p11, p11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p19949 : Factor :=
  lucasFactor 19949 2 [p2, p2, p4987]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p20149 : Factor :=
  lucasFactor 20149 2 [p2, p2, p3, p23, p73]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p20681 : Factor :=
  lucasFactor 20681 3 [p2, p2, p2, p5, p11, p47]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p20753 : Factor :=
  lucasFactor 20753 3 [p2, p2, p2, p2, p1297]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p21319 : Factor :=
  lucasFactor 21319 14 [p2, p3, p11, p17, p19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p21577 : Factor :=
  lucasFactor 21577 5 [p2, p2, p2, p3, p29, p31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p21751 : Factor :=
  lucasFactor 21751 3 [p2, p3, p5, p5, p5, p29]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p21893 : Factor :=
  lucasFactor 21893 2 [p2, p2, p13, p421]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p22073 : Factor :=
  lucasFactor 22073 3 [p2, p2, p2, p31, p89]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p23311 : Factor :=
  lucasFactor 23311 3 [p2, p3, p3, p5, p7, p37]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p23567 : Factor :=
  lucasFactor 23567 5 [p2, p11783]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p23917 : Factor :=
  lucasFactor 23917 2 [p2, p2, p3, p1993]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p24281 : Factor :=
  lucasFactor 24281 3 [p2, p2, p2, p5, p607]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p25097 : Factor :=
  lucasFactor 25097 3 [p2, p2, p2, p3137]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p25261 : Factor :=
  lucasFactor 25261 7 [p2, p2, p3, p5, p421]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p25999 : Factor :=
  lucasFactor 25999 7 [p2, p3, p7, p619]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p26267 : Factor :=
  lucasFactor 26267 2 [p2, p23, p571]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p28859 : Factor :=
  lucasFactor 28859 2 [p2, p47, p307]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p29021 : Factor :=
  lucasFactor 29021 2 [p2, p2, p5, p1451]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p30347 : Factor :=
  lucasFactor 30347 2 [p2, p15173]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p30977 : Factor :=
  lucasFactor 30977 3 [p2, p2, p2, p2, p2, p2, p2, p2, p11, p11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p31643 : Factor :=
  lucasFactor 31643 2 [p2, p13, p1217]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p32587 : Factor :=
  lucasFactor 32587 2 [p2, p3, p5431]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p32783 : Factor :=
  lucasFactor 32783 7 [p2, p37, p443]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p33359 : Factor :=
  lucasFactor 33359 7 [p2, p13, p1283]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p33493 : Factor :=
  lucasFactor 33493 2 [p2, p2, p3, p2791]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p35171 : Factor :=
  lucasFactor 35171 2 [p2, p5, p3517]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p35831 : Factor :=
  lucasFactor 35831 11 [p2, p5, p3583]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p36541 : Factor :=
  lucasFactor 36541 10 [p2, p2, p3, p3, p5, p7, p29]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p36551 : Factor :=
  lucasFactor 36551 7 [p2, p5, p5, p17, p43]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p37273 : Factor :=
  lucasFactor 37273 5 [p2, p2, p2, p3, p1553]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p38651 : Factor :=
  lucasFactor 38651 2 [p2, p5, p5, p773]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p39119 : Factor :=
  lucasFactor 39119 11 [p2, p19559]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p40099 : Factor :=
  lucasFactor 40099 3 [p2, p3, p41, p163]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p40351 : Factor :=
  lucasFactor 40351 3 [p2, p3, p5, p5, p269]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p40507 : Factor :=
  lucasFactor 40507 2 [p2, p3, p43, p157]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p41243 : Factor :=
  lucasFactor 41243 2 [p2, p17, p1213]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p41849 : Factor :=
  lucasFactor 41849 3 [p2, p2, p2, p5231]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p41851 : Factor :=
  lucasFactor 41851 15 [p2, p3, p3, p3, p5, p5, p31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p43951 : Factor :=
  lucasFactor 43951 6 [p2, p3, p5, p5, p293]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p43963 : Factor :=
  lucasFactor 43963 12 [p2, p3, p17, p431]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p45053 : Factor :=
  lucasFactor 45053 2 [p2, p2, p7, p1609]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p46187 : Factor :=
  lucasFactor 46187 2 [p2, p7, p3299]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p49193 : Factor :=
  lucasFactor 49193 3 [p2, p2, p2, p11, p13, p43]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p49523 : Factor :=
  lucasFactor 49523 2 [p2, p11, p2251]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p50821 : Factor :=
  lucasFactor 50821 2 [p2, p2, p3, p5, p7, p11, p11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p51137 : Factor :=
  lucasFactor 51137 3 [p2, p2, p2, p2, p2, p2, p17, p47]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p51479 : Factor :=
  lucasFactor 51479 7 [p2, p7, p3677]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p53377 : Factor :=
  lucasFactor 53377 5 [p2, p2, p2, p2, p2, p2, p2, p3, p139]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p55313 : Factor :=
  lucasFactor 55313 3 [p2, p2, p2, p2, p3457]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p55673 : Factor :=
  lucasFactor 55673 3 [p2, p2, p2, p6959]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p57529 : Factor :=
  lucasFactor 57529 7 [p2, p2, p2, p3, p3, p17, p47]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p57973 : Factor :=
  lucasFactor 57973 5 [p2, p2, p3, p4831]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p67103 : Factor :=
  lucasFactor 67103 5 [p2, p7, p4793]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p69371 : Factor :=
  lucasFactor 69371 2 [p2, p5, p7, p991]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p71663 : Factor :=
  lucasFactor 71663 5 [p2, p35831]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p75277 : Factor :=
  lucasFactor 75277 2 [p2, p2, p3, p3, p3, p17, p41]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p76103 : Factor :=
  lucasFactor 76103 5 [p2, p13, p2927]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p76831 : Factor :=
  lucasFactor 76831 29 [p2, p3, p5, p13, p197]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p77513 : Factor :=
  lucasFactor 77513 3 [p2, p2, p2, p9689]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p79087 : Factor :=
  lucasFactor 79087 3 [p2, p3, p7, p7, p269]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p81677 : Factor :=
  lucasFactor 81677 3 [p2, p2, p7, p2917]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p81967 : Factor :=
  lucasFactor 81967 5 [p2, p3, p19, p719]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p85513 : Factor :=
  lucasFactor 85513 5 [p2, p2, p2, p3, p7, p509]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p89909 : Factor :=
  lucasFactor 89909 2 [p2, p2, p7, p13, p13, p19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p96353 : Factor :=
  lucasFactor 96353 3 [p2, p2, p2, p2, p2, p3011]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p114833 : Factor :=
  lucasFactor 114833 3 [p2, p2, p2, p2, p7177]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p118669 : Factor :=
  lucasFactor 118669 2 [p2, p2, p3, p11, p29, p31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p128099 : Factor :=
  lucasFactor 128099 2 [p2, p19, p3371]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p132439 : Factor :=
  lucasFactor 132439 3 [p2, p3, p22073]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p137413 : Factor :=
  lucasFactor 137413 2 [p2, p2, p3, p3, p11, p347]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p139571 : Factor :=
  lucasFactor 139571 2 [p2, p5, p17, p821]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p144569 : Factor :=
  lucasFactor 144569 3 [p2, p2, p2, p17, p1063]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p147029 : Factor :=
  lucasFactor 147029 2 [p2, p2, p7, p59, p89]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p147089 : Factor :=
  lucasFactor 147089 3 [p2, p2, p2, p2, p29, p317]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p148091 : Factor :=
  lucasFactor 148091 2 [p2, p5, p59, p251]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p148123 : Factor :=
  lucasFactor 148123 2 [p2, p3, p3, p3, p13, p211]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p150193 : Factor :=
  lucasFactor 150193 5 [p2, p2, p2, p2, p3, p3, p7, p149]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p151241 : Factor :=
  lucasFactor 151241 7 [p2, p2, p2, p5, p19, p199]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p160201 : Factor :=
  lucasFactor 160201 7 [p2, p2, p2, p3, p3, p5, p5, p89]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p169607 : Factor :=
  lucasFactor 169607 5 [p2, p137, p619]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p170767 : Factor :=
  lucasFactor 170767 3 [p2, p3, p3, p53, p179]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p175853 : Factor :=
  lucasFactor 175853 2 [p2, p2, p43963]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p185089 : Factor :=
  lucasFactor 185089 19 [p2, p2, p2, p2, p2, p2, p2, p2, p3, p241]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p198761 : Factor :=
  lucasFactor 198761 3 [p2, p2, p2, p5, p4969]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p201491 : Factor :=
  lucasFactor 201491 2 [p2, p5, p20149]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p211501 : Factor :=
  lucasFactor 211501 2 [p2, p2, p3, p3, p5, p5, p5, p47]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p220933 : Factor :=
  lucasFactor 220933 5 [p2, p2, p3, p3, p17, p19, p19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p245177 : Factor :=
  lucasFactor 245177 3 [p2, p2, p2, p19, p1613]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p252877 : Factor :=
  lucasFactor 252877 2 [p2, p2, p3, p13, p1621]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p253919 : Factor :=
  lucasFactor 253919 7 [p2, p7, p7, p2591]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p274517 : Factor :=
  lucasFactor 274517 2 [p2, p2, p11, p17, p367]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p279143 : Factor :=
  lucasFactor 279143 5 [p2, p139571]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p287333 : Factor :=
  lucasFactor 287333 2 [p2, p2, p29, p2477]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p299393 : Factor :=
  lucasFactor 299393 3 [p2, p2, p2, p2, p2, p2, p2, p2339]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p299941 : Factor :=
  lucasFactor 299941 10 [p2, p2, p3, p5, p4999]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p306847 : Factor :=
  lucasFactor 306847 3 [p2, p3, p3, p17047]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p327869 : Factor :=
  lucasFactor 327869 2 [p2, p2, p81967]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p334793 : Factor :=
  lucasFactor 334793 3 [p2, p2, p2, p41849]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p341749 : Factor :=
  lucasFactor 341749 2 [p2, p2, p3, p3, p11, p863]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p346961 : Factor :=
  lucasFactor 346961 6 [p2, p2, p2, p2, p5, p4337]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p367739 : Factor :=
  lucasFactor 367739 2 [p2, p7, p26267]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p382729 : Factor :=
  lucasFactor 382729 11 [p2, p2, p2, p3, p37, p431]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p392389 : Factor :=
  lucasFactor 392389 2 [p2, p2, p3, p19, p1721]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p393919 : Factor :=
  lucasFactor 393919 3 [p2, p3, p7, p83, p113]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p403511 : Factor :=
  lucasFactor 403511 11 [p2, p5, p40351]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p408197 : Factor :=
  lucasFactor 408197 2 [p2, p2, p19, p41, p131]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p422689 : Factor :=
  lucasFactor 422689 26 [p2, p2, p2, p2, p2, p3, p7, p17, p37]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p423413 : Factor :=
  lucasFactor 423413 2 [p2, p2, p11, p9623]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p433679 : Factor :=
  lucasFactor 433679 7 [p2, p7, p30977]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p433967 : Factor :=
  lucasFactor 433967 5 [p2, p13, p16691]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p434237 : Factor :=
  lucasFactor 434237 2 [p2, p2, p11, p71, p139]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p436357 : Factor :=
  lucasFactor 436357 2 [p2, p2, p3, p3, p17, p23, p31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p450761 : Factor :=
  lucasFactor 450761 3 [p2, p2, p2, p5, p59, p191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p460987 : Factor :=
  lucasFactor 460987 2 [p2, p3, p76831]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p477359 : Factor :=
  lucasFactor 477359 7 [p2, p7, p7, p4871]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p552059 : Factor :=
  lucasFactor 552059 6 [p2, p13, p17, p1249]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p558287 : Factor :=
  lucasFactor 558287 5 [p2, p279143]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p558541 : Factor :=
  lucasFactor 558541 2 [p2, p2, p3, p3, p5, p29, p107]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p574667 : Factor :=
  lucasFactor 574667 2 [p2, p287333]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p598987 : Factor :=
  lucasFactor 598987 2 [p2, p3, p3, p107, p311]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p628561 : Factor :=
  lucasFactor 628561 7 [p2, p2, p2, p2, p3, p3, p3, p3, p5, p97]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p635197 : Factor :=
  lucasFactor 635197 2 [p2, p2, p3, p43, p1231]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p657661 : Factor :=
  lucasFactor 657661 2 [p2, p2, p3, p5, p97, p113]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p667801 : Factor :=
  lucasFactor 667801 11 [p2, p2, p2, p3, p3, p5, p5, p7, p53]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p672169 : Factor :=
  lucasFactor 672169 17 [p2, p2, p2, p3, p7, p4001]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p710327 : Factor :=
  lucasFactor 710327 5 [p2, p29, p37, p331]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p721783 : Factor :=
  lucasFactor 721783 5 [p2, p3, p3, p40099]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p735479 : Factor :=
  lucasFactor 735479 23 [p2, p367739]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p776201 : Factor :=
  lucasFactor 776201 6 [p2, p2, p2, p5, p5, p3881]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p799993 : Factor :=
  lucasFactor 799993 11 [p2, p2, p2, p3, p3, p41, p271]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p965401 : Factor :=
  lucasFactor 965401 31 [p2, p2, p2, p3, p5, p5, p1609]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p977611 : Factor :=
  lucasFactor 977611 2 [p2, p3, p5, p32587]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1037273 : Factor :=
  lucasFactor 1037273 3 [p2, p2, p2, p17, p29, p263]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1104119 : Factor :=
  lucasFactor 1104119 7 [p2, p552059]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1236229 : Factor :=
  lucasFactor 1236229 2 [p2, p2, p3, p7, p14717]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1265393 : Factor :=
  lucasFactor 1265393 3 [p2, p2, p2, p2, p79087]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1266157 : Factor :=
  lucasFactor 1266157 2 [p2, p2, p3, p3, p35171]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1319023 : Factor :=
  lucasFactor 1319023 3 [p2, p3, p3, p127, p577]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1366997 : Factor :=
  lucasFactor 1366997 2 [p2, p2, p341749]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1415779 : Factor :=
  lucasFactor 1415779 2 [p2, p3, p7, p13, p2593]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1602011 : Factor :=
  lucasFactor 1602011 2 [p2, p5, p160201]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1610813 : Factor :=
  lucasFactor 1610813 2 [p2, p2, p7, p57529]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1874111 : Factor :=
  lucasFactor 1874111 7 [p2, p5, p7, p41, p653]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1924081 : Factor :=
  lucasFactor 1924081 21 [p2, p2, p2, p2, p3, p5, p8017]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1970359 : Factor :=
  lucasFactor 1970359 6 [p2, p3, p13, p25261]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p2121907 : Factor :=
  lucasFactor 2121907 2 [p2, p3, p17, p71, p293]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p2332061 : Factor :=
  lucasFactor 2332061 3 [p2, p2, p5, p17, p19, p19, p19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p2401159 : Factor :=
  lucasFactor 2401159 3 [p2, p3, p157, p2549]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p2704567 : Factor :=
  lucasFactor 2704567 3 [p2, p3, p450761]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p3069551 : Factor :=
  lucasFactor 3069551 7 [p2, p5, p5, p11, p5581]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p3258707 : Factor :=
  lucasFactor 3258707 5 [p2, p11, p148123]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p3439697 : Factor :=
  lucasFactor 3439697 3 [p2, p2, p2, p2, p13, p23, p719]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p3708293 : Factor :=
  lucasFactor 3708293 2 [p2, p2, p7, p132439]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p3939191 : Factor :=
  lucasFactor 3939191 7 [p2, p5, p393919]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p3941183 : Factor :=
  lucasFactor 3941183 5 [p2, p7, p197, p1429]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p4185703 : Factor :=
  lucasFactor 4185703 3 [p2, p3, p3, p3, p77513]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p4629431 : Factor :=
  lucasFactor 4629431 7 [p2, p5, p13, p149, p239]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p4793077 : Factor :=
  lucasFactor 4793077 2 [p2, p2, p3, p3, p211, p631]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p5130547 : Factor :=
  lucasFactor 5130547 2 [p2, p3, p127, p6733]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p5147059 : Factor :=
  lucasFactor 5147059 12 [p2, p3, p7, p7, p7, p41, p61]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p6320999 : Factor :=
  lucasFactor 6320999 11 [p2, p23, p137413]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p6546689 : Factor :=
  lucasFactor 6546689 3 [p2, p2, p2, p2, p2, p2, p2, p2, p107, p239]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p6721691 : Factor :=
  lucasFactor 6721691 2 [p2, p5, p672169]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p7605853 : Factor :=
  lucasFactor 7605853 2 [p2, p2, p3, p19, p33359]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p7878383 : Factor :=
  lucasFactor 7878383 5 [p2, p3939191]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p9477233 : Factor :=
  lucasFactor 9477233 3 [p2, p2, p2, p2, p41, p14447]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p10070189 : Factor :=
  lucasFactor 10070189 2 [p2, p2, p17, p148091]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p10431647 : Factor :=
  lucasFactor 10431647 5 [p2, p19, p274517]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p14353931 : Factor :=
  lucasFactor 14353931 2 [p2, p5, p19, p31, p2437]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p14690573 : Factor :=
  lucasFactor 14690573 2 [p2, p2, p13, p19, p14869]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p17404033 : Factor :=
  lucasFactor 17404033 5 [p2, p2, p2, p2, p2, p2, p2, p3, p61, p743]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p20363957 : Factor :=
  lucasFactor 20363957 2 [p2, p2, p113, p45053]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p20830417 : Factor :=
  lucasFactor 20830417 5 [p2, p2, p2, p2, p3, p433967]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p21807901 : Factor :=
  lucasFactor 21807901 7 [p2, p2, p3, p3, p3, p5, p5, p41, p197]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p24742943 : Factor :=
  lucasFactor 24742943 5 [p2, p7, p7, p61, p4139]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p24786109 : Factor :=
  lucasFactor 24786109 6 [p2, p2, p3, p3, p3, p19, p47, p257]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p25734881 : Factor :=
  lucasFactor 25734881 3 [p2, p2, p2, p2, p2, p5, p41, p3923]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p30423413 : Factor :=
  lucasFactor 30423413 2 [p2, p2, p7605853]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p36719927 : Factor :=
  lucasFactor 36719927 5 [p2, p61, p491, p613]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p38161933 : Factor :=
  lucasFactor 38161933 2 [p2, p2, p3, p47, p71, p953]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p39959987 : Factor :=
  lucasFactor 39959987 2 [p2, p11, p43, p53, p797]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p42449117 : Factor :=
  lucasFactor 42449117 2 [p2, p2, p19, p558541]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p50337239 : Factor :=
  lucasFactor 50337239 14 [p2, p7, p17, p211501]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p55900357 : Factor :=
  lucasFactor 55900357 2 [p2, p2, p3, p19, p245177]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p64737511 : Factor :=
  lucasFactor 64737511 3 [p2, p3, p5, p83, p25999]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p65921353 : Factor :=
  lucasFactor 65921353 5 [p2, p2, p2, p3, p7, p392389]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p69409819 : Factor :=
  lucasFactor 69409819 3 [p2, p3, p3, p3, p29, p127, p349]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p74210281 : Factor :=
  lucasFactor 74210281 13 [p2, p2, p2, p3, p5, p31, p19949]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p84672307 : Factor :=
  lucasFactor 84672307 2 [p2, p3, p3, p163, p28859]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p85956691 : Factor :=
  lucasFactor 85956691 2 [p2, p3, p5, p383, p7481]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p130519847 : Factor :=
  lucasFactor 130519847 5 [p2, p17, p47, p81677]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p159216157 : Factor :=
  lucasFactor 159216157 19 [p2, p2, p3, p3, p11, p11, p36551]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p338757781 : Factor :=
  lucasFactor 338757781 2 [p2, p2, p3, p5, p379, p14897]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p374273689 : Factor :=
  lucasFactor 374273689 7 [p2, p2, p2, p3, p269, p57973]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p381025691 : Factor :=
  lucasFactor 381025691 2 [p2, p5, p73, p79, p6607]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p418258559 : Factor :=
  lucasFactor 418258559 11 [p2, p827, p252877]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p484454987 : Factor :=
  lucasFactor 484454987 2 [p2, p37, p6546689]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p642045737 : Factor :=
  lucasFactor 642045737 3 [p2, p2, p2, p23, p191, p18269]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p726524137 : Factor :=
  lucasFactor 726524137 5 [p2, p2, p2, p3, p3, p13, p776201]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p905791969 : Factor :=
  lucasFactor 905791969 14 [p2, p2, p2, p2, p2, p3, p3, p37, p167, p509]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p932820137 : Factor :=
  lucasFactor 932820137 3 [p2, p2, p2, p9631, p12107]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1014196517 : Factor :=
  lucasFactor 1014196517 3 [p2, p2, p19, p907, p14713]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1210977611 : Factor :=
  lucasFactor 1210977611 7 [p2, p5, p43, p89, p31643]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1435393103 : Factor :=
  lucasFactor 1435393103 5 [p2, p11, p13, p541, p9277]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1806091993 : Factor :=
  lucasFactor 1806091993 5 [p2, p2, p2, p3, p3, p3, p3, p31, p89909]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p3852274423 : Factor :=
  lucasFactor 3852274423 37 [p2, p3, p642045737]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p4689387793 : Factor :=
  lucasFactor 4689387793 7 [p2, p2, p2, p2, p3, p3, p41, p227, p3499]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p7462748233 : Factor :=
  lucasFactor 7462748233 5 [p2, p2, p2, p3, p3, p239, p433679]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p9367508141 : Factor :=
  lucasFactor 9367508141 2 [p2, p2, p5, p1399, p334793]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p21732264427 : Factor :=
  lucasFactor 21732264427 3 [p2, p3, p23, p37, p37, p37, p3109]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p33269991281 : Factor :=
  lucasFactor 33269991281 6 [p2, p2, p2, p2, p5, p23, p1427, p12671]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p50755370891 : Factor :=
  lucasFactor 50755370891 2 [p2, p5, p7, p19, p38161933]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p159439184963 : Factor :=
  lucasFactor 159439184963 2 [p2, p17, p4689387793]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p355508889271 : Factor :=
  lucasFactor 355508889271 7 [p2, p3, p5, p14813, p799993]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p652352770217 : Factor :=
  lucasFactor 652352770217 5 [p2, p2, p2, p7, p41, p5323, p53377]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p772211439841 : Factor :=
  lucasFactor 772211439841 23 [p2, p2, p2, p2, p2, p3, p5, p19, p84672307]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1160260170551 : Factor :=
  lucasFactor 1160260170551 11 [p2, p5, p5, p13, p41, p103, p422689]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p2011514590879 : Factor :=
  lucasFactor 2011514590879 3 [p2, p3, p13, p59, p67, p199, p32783]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p2065196793281 : Factor :=
  lucasFactor 2065196793281 11 [p2, p2, p2, p2, p2, p2, p5, p1021, p6320999]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p2627130288637 : Factor :=
  lucasFactor 2627130288637 2 [p2, p2, p3, p3, p7, p53, p8101, p24281]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p4783175548891 : Factor :=
  lucasFactor 4783175548891 3 [p2, p3, p5, p159439184963]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p8046058363517 : Factor :=
  lucasFactor 8046058363517 2 [p2, p2, p2011514590879]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p142076569757887 : Factor :=
  lucasFactor 142076569757887 5 [p2, p3, p3, p3, p3, p3, p3, p3, p51137, p635197]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p451722800929901 : Factor :=
  lucasFactor 451722800929901 2 [p2, p2, p5, p5, p89, p50755370891]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p3353501763110549 : Factor :=
  lucasFactor 3353501763110549 2 [p2, p2, p7, p7, p19, p2153, p418258559]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p6707003526221099 : Factor :=
  lucasFactor 6707003526221099 2 [p2, p3353501763110549]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def traces : Array (List (List Factor)) := #[
  [[], [p101]],
  [[p2], [p2, p3, p17], [p2, p853], [p3, p3, p7, p331], [p3, p53, p1327], [p103, p38651]],
  [[p3], [p103]],
  [[p2, p2], [p2, p2, p2, p13], [p2, p2, p3, p109], [p2, p23, p449], [p2, p3, p29, p1327], [p359, p7393], [p3, p23, p31, p16787], [p29021, p41243]],
  [[p5], [p3, p5, p7], [p11, p137], [p241, p457], [p7, p7, p49193], [p3, p3, p7, p53, p10313], [p8867, p41851], [p3, p2089, p667801]],
  [[p2, p3], [p2, p53], [p2053]],
  [[p7], [p107]],
  [[p2, p2, p2], [p2, p2, p3, p3, p3], [p3, p13, p31], [p13093]],
  [[p3, p3], [p109]],
  [[p2, p5], [p5, p41], [p5, p821], [p50821]],
  [[p11], [p3, p337], [p23, p1319], [p1319023]],
  [[p2, p2, p3], [p2, p103]],
  [[p13], [p1013]],
  [[p2, p7], [p3, p3, p23], [p2309]],
  [[p3, p5], [p5, p61], [p3, p7, p241], [p197, p359], [p1970359]],
  [[p2, p2, p2, p2], [p2, p2, p2, p2, p13], [p2, p2, p2, p2, p163], [p2, p2, p2, p2, p2, p1019], [p2, p2, p2, p163, p313], [p2, p2, p3, p3, p3, p3, p3, p3, p19, p113], [p2, p2, p3, p29, p185089], [p79, p14690573]],
  [[p17], [p3, p3, p113], [p43, p263], [p3, p3, p11, p2657], [p43, p61, p1013], [p3, p14353931], [p1435393103]],
  [[p2, p3, p3], [p11, p19], [p3, p3673], [p59, p5147], [p5147059]],
  [[p19], [p1019]],
  [[p2, p2, p5], [p3, p3, p3, p3, p5], [p3, p3, p3, p167], [p7, p107, p223], [p3, p3, p71, p3491], [p24786109]],
  [[p3, p7], [p307]],
  [[p2, p11], [p2, p7, p73], [p3, p4691], [p17, p17923], [p3, p13, p436357], [p881, p346961], [p11, p19, p23, p721783], [p13, p2657, p1265393], [p657661, p1924081]],
  [[p23], [p3, p11, p31], [p11093]],
  [[p2, p2, p2, p3], [p2, p2, p7, p11], [p3, p3, p3, p151], [p3, p11, p1373], [p1104119]],
  [[p5, p5], [p5, p101]],
  [[p2, p13], [p2, p3, p3, p3, p19], [p3, p3803]],
  [[p3, p3, p3], [p3, p103]],
  [[p2, p2, p7], [p11, p37], [p3, p13, p283], [p17, p43, p179], [p31, p31, p1777], [p13, p1366997], [p3, p3, p7, p37, p558287], [p11, p61, p1583, p13613], [p3, p131, p381025691], [p1489, p6829, p299941], [p17, p2627130288637]],
  [[p29], [p3, p7, p7, p7], [p7, p11, p191], [p109, p1753]],
  [[p2, p3, p5], [p2, p11, p23], [p2, p3, p7, p263], [p11, p12799], [p3, p7, p7, p19, p3943], [p11, p11, p977611], [p1210977611]],
  [[p31], [p1031]],
  [[p2, p2, p2, p2, p2], [p2, p2, p2, p3, p17], [p2, p2, p1277], [p2, p2, p2, p3, p17, p313], [p73, p103, p181], [p2083, p8693]],
  [[p3, p11], [p1033]],
  [[p2, p17], [p2, p11, p47], [p2, p3, p43, p43], [p2, p19, p43, p79], [p3, p7, p75277], [p83, p253919], [p11, p157, p147029], [p1993, p7878383], [p3, p743, p2447, p36541], [p67, p33269991281], [p3, p17, p652352770217]],
  [[p5, p7], [p3, p13, p13], [p13, p17, p59], [p170767]],
  [[p2, p2, p3, p3], [p409]],
  [[p37], [p17, p61], [p3, p11, p11, p47], [p43, p7109]],
  [[p2, p19], [p2, p3, p173], [p2, p17, p509], [p3, p157, p443], [p3069551]],
  [[p3, p13], [p1039]],
  [[p2, p2, p2, p5], [p2, p2, p127], [p2, p2, p2, p2, p2, p397], [p2, p2, p2, p3, p13, p509], [p2, p2, p29, p109, p157], [p2, p3, p3, p3, p11, p59, p599], [p2, p3, p53, p965401], [p2, p13, p139, p1415779], [p2, p3, p21732264427], [p2065196793281]],
  [[p41], [p3, p347], [p30347]],
  [[p2, p3, p7], [p607]],
  [[p43], [p7, p149], [p3, p4969], [p7, p19, p2293], [p199, p21893], [p3, p7, p9477233], [p293, p331, p21751], [p3, p7, p11, p29, p157, p20681], [p59, p3852274423], [p3, p3, p17, p29, p29, p47, p439, p1451], [p13, p211, p43951, p327869], [p3, p142076569757887]],
  [[p2, p2, p11], [p2, p2, p3, p3, p29], [p13, p19, p47], [p3, p7, p23, p271], [p1610813]],
  [[p3, p3, p5], [p509]],
  [[p2, p23], [p2, p523], [p3, p6841], [p37, p8293], [p3708293]],
  [[p47], [p3, p349], [p11, p31, p89], [p101, p3079]],
  [[p2, p2, p2, p2, p3], [p2, p2, p2, p2, p2, p19], [p2, p2, p2, p3, p317], [p13, p13, p479], [p3, p13, p33493], [p223, p150193]],
  [[p7, p7], [p7, p101]],
  [[p2, p5, p5], [p3, p3, p3, p3, p5, p5], [p3, p3, p41, p61], [p7, p11, p4793], [p4793077]],
  [[p3, p17], [p1051]],
  [[p2, p2, p13], [p2, p2, p263], [p2, p3, p11, p311], [p220933]],
  [[p53], [p3, p3, p3, p3, p13], [p3, p3, p1301]],
  [[p2, p3, p3, p3], [p3, p7, p29], [p19, p373], [p127, p1499], [p3, p17, p271, p919], [p7, p7, p11, p11, p23311], [p7, p59, p101, p39119], [p3, p3, p3, p1014196517], [p3, p11, p9367508141]],
  [[p5, p11], [p5, p211], [p3, p3, p5, p7, p67], [p11, p21319], [p3, p3, p3, p408197], [p3, p17, p2401159]],
  [[p2, p2, p2, p7], [p2, p2, p3, p59], [p2, p5903]],
  [[p3, p19], [p7, p151], [p15107]],
  [[p2, p29], [p2, p23, p23], [p3, p3, p2281], [p7, p32587], [p3258707]],
  [[p59], [p3, p353], [p127, p239], [p3, p423413], [p30423413]],
  [[p2, p2, p3, p5], [p5, p241], [p3, p5, p1607], [p5, p13, p7417], [p3, p3, p11, p51479], [p7, p37, p198761], [p3, p1559, p151241], [p11, p79, p17404033], [p3, p6337, p10070189], [p11, p79, p137, p25734881], [p3, p3, p3, p3, p6271, p69409819], [p7, p13, p4783175548891], [p11, p83, p7211, p726524137], [p3, p3, p9473, p772211439841], [p13, p251, p598987, p374273689], [p3, p3, p3, p43, p6707003526221099]],
  [[p61], [p1061]],
  [[p2, p31], [p2, p3, p3, p59], [p7, p7, p241], [p7, p7, p11, p313], [p3, p3, p3, p7, p11593], [p3, p17, p477359], [p13, p36719927], [p3, p7, p11, p11, p5130547], [p29, p3313, p1602011], [p13, p47, p97, p55900357], [p3, p3, p11, p19, p14341, p1266157], [p3, p3, p6221, p7462748233], [p577, p8046058363517]],
  [[p3, p3, p7], [p709]],
  [[p2, p2, p2, p2, p2, p2], [p2, p2, p2, p101]],
  [[p5, p13], [p3, p5, p71], [p7, p2153], [p3, p3, p47, p509], [p19, p37, p41, p83], [p251, p114833], [p271, p1433, p2957], [p13, p5167, p403511], [p3, p37, p67103, p69371], [p3461, p15647, p128099]],
  [[p2, p3, p11], [p2, p13, p41], [p2, p31, p211], [p3, p3, p53, p433], [p647, p3547], [p3, p3, p3941183], [p13, p13, p2332061]],
  [[p67], [p11, p97], [p3, p3, p3, p3, p137], [p3, p3, p3, p4567], [p2704567]],
  [[p2, p2, p17], [p2, p2, p3, p89], [p7, p11, p157], [p3, p3, p31, p563], [p3, p3, p3, p3, p3, p3, p7, p331], [p3, p3, p41, p181, p281], [p3, p74210281]],
  [[p3, p23], [p1069]],
  [[p2, p5, p7], [p5, p281], [p5, p7, p11, p73], [p181, p2017]],
  [[p71], [p3, p3, p7, p17], [p11909]],
  [[p2, p2, p2, p3, p3], [p809]],
  [[p73], [p29, p37], [p3, p9679], [p53, p5843], [p1721, p3083]],
  [[p2, p37], [p2, p3, p179], [p2, p7, p1279], [p3, p3, p3, p71, p109], [p3, p710327]],
  [[p3, p5, p5], [p5, p5, p43], [p5, p11, p17, p23], [p5, p46187], [p5, p7, p13, p10151], [p11, p4629431], [p71, p1109, p14029], [p181, p85956691], [p41, p67, p65921353], [p3, p3, p13, p13, p1806091993], [p13, p193, p1031, p50337239]],
  [[p2, p2, p19], [p2, p2, p269], [p2, p3, p3, p7, p163], [p2, p3, p3, p3, p3907], [p3, p7, p7, p37, p431], [p7, p7, p29, p23567], [p73, p6721691], [p3, p40507, p55313], [p7, p7, p7, p103, p3439697], [p3, p7, p3853, p20830417], [p55673, p484454987], [p19, p3947, p21577, p299393], [p211, p1236229, p21807901], [p239, p761, p1160260170551], [p3, p3, p3, p83, p3001, p355508889271], [p3, p19603, p451722800929901]],
  [[p7, p11], [p3, p359], [p7, p4337], [p3, p144569], [p23, p628561], [p3, p29, p31, p85513], [p19, p130519847]],
  [[p2, p3, p13], [p2, p7, p7, p11], [p2, p31, p179], [p2, p13, p71, p97], [p11, p11, p11, p19, p73], [p3, p3, p2121907], [p3, p17, p17, p449, p787], [p13, p3793, p71663], [p3, p7, p73, p24742943], [p25097, p20363957]],
  [[p79], [p13, p83], [p3, p7, p7, p89], [p147089]],
  [[p2, p2, p2, p2, p5], [p3, p5, p107], [p5, p31, p197], [p5, p37, p41, p41], [p3, p5, p41, p6679], [p17, p17, p175853], [p3, p797, p735479], [p118669, p201491]],
  [[p3, p3, p3, p3], [p3, p3, p101]],
  [[p2, p41], [p2, p541], [p3, p41, p167], [p306847]],
  [[p83], [p3, p19, p19], [p17, p19, p59], [p11, p43, p683], [p7, p563, p1093], [p3, p379, p49523], [p109, p10431647]],
  [[p2, p2, p3, p7], [p2, p2, p271], [p2, p10271]],
  [[p5, p17], [p5, p7, p31], [p3, p3, p1723], [p37, p4657], [p11, p11, p17, p1801], [p3, p3, p11, p523, p2131], [p7, p159216157], [p47, p338757781], [p3, p7, p7, p23917, p96353], [p3769, p932820137]],
  [[p2, p43], [p2, p3, p181], [p2, p11, p823], [p23, p9601]],
  [[p3, p29], [p1087]],
  [[p2, p2, p2, p11], [p2, p2, p2, p2, p2, p2, p17], [p2, p2, p2, p3, p3, p3, p3, p3, p7], [p2, p2, p13, p2711], [p2, p3, p434237], [p2, p7, p13, p169607], [p181, p1874111], [p3, p151, p39959987], [p7, p7, p23, p617, p574667], [p3, p3, p3, p7, p353, p64737511], [p197, p5419, p42449117]],
  [[p89], [p3, p3, p11, p11], [p11, p1009]],
  [[p2, p3, p3, p5], [p2, p3, p251], [p20753]],
  [[p7, p13], [p1091]],
  [[p2, p2, p23], [p2, p2, p3, p7, p13], [p107, p113]],
  [[p3, p31], [p1093]],
  [[p2, p47], [p2, p547], [p3, p3, p3, p761], [p3, p76103]],
  [[p5, p19], [p3, p5, p73], [p15073]],
  [[p2, p2, p2, p2, p2, p3], [p2, p2, p2, p137], [p2, p2, p23, p149], [p2, p2, p37273], [p2, p1037273]],
  [[p97], [p1097]],
  [[p2, p7, p7], [p2, p3, p3, p61], [p29, p421], [p3, p3, p23, p23, p61], [p7, p460987]],
  [[p3, p3, p11], [p7, p157], [p113, p139], [p3, p3, p3, p19, p2203], [p3, p4185703]],
  [[p2, p2, p5, p5], [p2, p2, p2, p313], [p2, p2, p3, p2609], [p7, p7, p7, p29, p41], [p19, p199, p1087], [p7, p71, p382729], [p3, p905791969]]]

set_option maxRecDepth 8192 in
private theorem verified : ∀ j : Fin 100, checkTrace (j.val + 1) traces[j.val]! = true := by
  decide +kernel

end OMA.MultiplyWithZero

open OMA.MultiplyWithZero in
theorem OMA.solution : OMA.R_oeis_a365994_R1.H1 := by
  intro n hhi hlo
  let j : Fin 100 := ⟨n - 1, by omega⟩
  have hn : j.val + 1 = n := by dsimp [j]; omega
  exact hn ▸ checkTrace_sound _ _ (verified j)
