import OMAReductions.R_oeis_a000926_R1

/-!
A certificate of 215 arithmetic progressions covers every integer from 1849
through 1000000. For each listed cofactor k, two small moduli rule out every
large idoneal k*q² with q prime. Descent along a prime square thus makes the
least unlisted idoneal squarefree. Factoring its successor leaves a prime
or twice a prime, using the classical restriction recorded by T. D. Noe
in OEIS A000926. For square descent and the factorization criterion see
E. Kani, "Idoneal Numbers and Some Generalizations", Theorem 3(4)
and Proposition 17(a).
-/

namespace OMA.R_oeis_a000926_R1_H2_R1

open OMA.S_oeis_a000926

private theorem small {n : ℕ} (hpos : 0 < n) (hn : n ≤ 1848)
    (hknown : n ∉ knownIdoneal) : ¬ IsIdoneal n := by
  have cert : ∀ i j : Fin 43, let n := 43 * i.val + j.val
      0 < n → n ∉ knownIdoneal →
        ∃ t ∈ ([(1,2), (1,3), (2,3), (1,4), (3,6), (2,6), (2,5), (3,4), (1,6),
          (2,9), (5,6), (4,7), (1,10), (3,8), (4,12), (1,12), (3,10), (4,9),
          (5,8), (6,7), (2,11), (4,19), (1,16), (6,11), (8,11), (1,18), (2,17),
          (5,14), (8,21), (17,20), (2,21), (3,14), (5,12), (5,18), (7,16),
          (9,10)] : List (ℕ × ℕ)),
          let a := t.1
          let b := t.2
          let c := (n - a * b) / (a + b)
          0 < a ∧ a < b ∧ b < c ∧ n = a * b + b * c + c * a := by
    decide +kernel
  have h := cert ⟨n / 43, by omega⟩ ⟨n % 43, by omega⟩
  dsimp only at h
  rw [Nat.div_add_mod] at h
  obtain ⟨⟨a, b⟩, _, ha, hab, hbc, heq⟩ := h hpos hknown
  exact OMA.R_oeis_a000926_R1.not_idoneal_of_rep ha hab hbc heq

private theorem no_factor_pair {n u v : ℕ} (hid : IsIdoneal n)
    (hu : 2 < u) (huv : u < v) (h : n + 1 = u * v) : False := by
  obtain ⟨a, rfl⟩ : ∃ a, u = a + 1 := ⟨u - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, v = b + 1 := ⟨v - 1, by omega⟩
  exact hid.2 ⟨1, a, b, by decide, by omega, by omega, by nlinarith⟩

private theorem prime_pair {t : ℕ} (ht : 2 ≤ t) (hc : ¬ t.Prime) :
    ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ t = p * q :=
  ⟨t.minFac, t / t.minFac, Nat.minFac_prime (by omega),
    Nat.minFac_le_div (by omega) hc, (Nat.mul_div_cancel' (Nat.minFac_dvd t)).symm⟩


private theorem extended {n : ℕ} (lo : 1848 < n) (hi : n ≤ 1000000) : ¬ IsIdoneal n := by
  -- Bit i represents 1849+i. Doubling the periodic block adds another 2ʲ positions.
  let pattern (d k : ℕ) := Nat.rec (motive := fun _ => ℕ) 1
    (fun j bits => bits ||| (bits <<< (d * 2^j))) k
  have periodic (d k i : ℕ) (hit : (pattern d k).testBit i = true) : d ∣ i := by
    induction k generalizing i with
    | zero =>
      exact (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hit) ▸ dvd_zero d
    | succ k ih =>
      change ((_ ||| ((_ : ℕ) <<< (d * 2^k))) : ℕ).testBit i = true at hit
      rw [Nat.testBit_or, Bool.or_eq_true] at hit
      rcases hit with h | h
      · exact ih i h
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
        have hh := dvd_add (dvd_mul_right d (2^k)) (ih _ h.2)
        rwa [Nat.add_sub_of_le h.1] at hh
  -- A row gives the smaller entry a, factor d, initial offset and doubling depth.
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (1,3,1,19), (1,4,2,18), (2,5,2,18), (1,5,0,18), (3,7,4,18),
    (2,7,2,18), (1,7,5,18), (2,8,3,17), (3,9,5,17), (5,11,7,17),
    (4,11,5,17), (3,11,1,17), (2,11,6,17), (1,11,9,17), (6,13,0,17),
    (5,13,11,17), (4,13,7,17), (3,13,1,17), (2,13,6,17), (1,13,9,17),
    (4,16,7,16), (8,17,8,16), (7,17,6,16), (6,17,2,16), (5,17,13,16),
    (4,17,5,16), (3,17,12,16), (2,17,0,16), (1,17,3,16), (9,19,8,16),
    (8,19,6,16), (7,19,2,16), (6,19,15,16), (5,19,7,16), (4,19,16,16),
    (3,19,4,16), (2,19,9,16), (1,19,12,16), (11,23,8,16), (10,23,6,16),
    (9,23,2,16), (8,23,19,16), (7,23,11,16), (6,23,1,16), (5,23,12,16),
    (4,23,21,16), (3,23,5,16), (2,23,10,16), (1,23,13,16), (10,25,1,16),
    (14,29,14,16), (13,29,12,16), (12,29,8,16), (11,29,2,16), (10,29,23,16),
    (9,29,13,16), (8,29,1,16), (7,29,16,16), (6,29,0,16), (5,29,11,16),
    (4,29,20,16), (3,29,27,16), (2,29,3,16), (1,29,6,16), (15,31,3,15),
    (14,31,1,15), (13,31,28,15), (12,31,22,15), (11,31,14,15), (10,31,4,15),
    (9,31,23,15), (8,31,9,15), (7,31,24,15), (6,31,6,15), (5,31,17,15),
    (4,31,26,15), (3,31,2,15), (2,31,7,15), (1,31,10,15), (18,37,10,15),
    (17,37,8,15), (16,37,4,15), (15,37,35,15), (14,37,27,15), (13,37,17,15),
    (12,37,5,15), (11,37,28,15), (10,37,12,15), (9,37,31,15), (8,37,11,15),
    (7,37,26,15), (6,37,2,15), (5,37,13,15), (4,37,22,15), (3,37,29,15),
    (2,37,34,15), (1,37,0,15), (20,41,6,15), (19,41,4,15), (18,41,0,15),
    (17,41,35,15), (16,41,27,15), (15,41,17,15), (14,41,5,15), (13,41,32,15),
    (12,41,16,15), (11,41,39,15), (10,41,19,15), (9,41,38,15), (8,41,14,15),
    (7,41,29,15), (6,41,1,15), (5,41,12,15), (4,41,21,15), (3,41,28,15),
    (2,41,33,15), (1,41,36,15), (21,43,32,15), (20,43,30,15), (19,43,26,15),
    (18,43,20,15), (17,43,12,15), (16,43,2,15), (15,43,33,15), (14,43,19,15),
    (13,43,3,15), (12,43,28,15), (11,43,8,15), (10,43,29,15), (9,43,5,15),
    (8,43,22,15), (7,43,37,15), (6,43,7,15), (5,43,18,15), (4,43,27,15),
    (3,43,34,15), (2,43,39,15), (1,43,42,15), (23,47,19,15), (22,47,17,15),
    (21,47,13,15), (20,47,7,15), (19,47,46,15), (18,47,83,15), (17,47,118,15),
    (16,47,151,15), (15,47,182,15), (14,47,211,15), (13,47,238,15), (12,47,263,15),
    (10,47,307,15), (9,47,326,15), (7,47,358,15), (6,47,371,15), (5,47,382,15),
    (4,47,391,15), (3,47,398,15), (2,47,403,15), (1,47,406,15), (26,53,337,15),
    (24,53,437,15), (23,53,484,15), (21,53,572,15), (20,53,613,15), (19,53,652,15),
    (18,53,689,15), (17,53,724,15), (16,53,757,15), (13,53,844,15), (12,53,869,15),
    (11,53,892,15), (10,53,913,15), (9,53,932,15), (7,53,964,15), (6,53,977,15),
    (5,53,988,15), (4,53,997,15), (3,53,1004,15), (2,53,1009,15), (29,59,850,15),
    (26,59,1015,15), (25,59,1066,15), (22,59,1207,15), (21,59,1250,15), (20,59,1291,15),
    (19,59,1330,15), (18,59,1367,15), (10,59,1591,15), (7,59,1642,15), (6,59,1655,15),
    (3,59,1682,15), (1,59,1690,15), (29,61,1092,14), (26,61,1257,14), (13,61,1764,14),
    (12,61,1789,14), (11,61,1812,14), (8,61,1869,14), (7,61,1884,14), (6,61,1897,14),
    (27,67,1978,14), (24,67,2131,14), (23,67,2178,14), (21,67,2266,14), (17,67,2418,14),
    (14,67,2511,14), (11,67,2586,14), (3,67,2698,14), (18,71,2939,14), (10,71,3163,14),
    (34,73,2397,14), (33,73,2464,14), (29,73,2712,14), (5,73,3528,14), (4,79,4455,14)]
  let block (r : ℕ × ℕ × ℕ × ℕ) := pattern r.2.1 r.2.2.2 <<< r.2.2.1
  let cover (rs : List (ℕ × ℕ × ℕ × ℕ)) := rs.foldr (fun r acc => block r ||| acc) 0
  have valid : ∀ r ∈ rows, let (a,d,s,_) := r
      0 < a ∧ 2*a < d ∧ d^2 < 1849+s+a^2 ∧ d ∣ 1849+s+a^2 := by
    decide +kernel
  have complete : cover rows &&& (2^998152-1) = 2^998152-1 := by decide +kernel
  let i := n - 1849
  have hi' : i < 998152 := by dsimp [i]; omega
  have htest := congrArg (fun x : ℕ => x.testBit i) complete
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi',
    Bool.and_true] at htest
  have pick (rs : List (ℕ × ℕ × ℕ × ℕ)) (hit : (cover rs).testBit i = true) :
      ∃ r ∈ rs, (block r).testBit i = true := by
    induction rs with
    | nil => simp [cover] at hit
    | cons r rs ih =>
      change (block r ||| cover rs).testBit i = true at hit
      rw [Nat.testBit_or, Bool.or_eq_true] at hit
      rcases hit with hr | ht
      · exact ⟨r,List.mem_cons_self,hr⟩
      · obtain ⟨s,hs,he⟩ := ih ht
        exact ⟨s,List.mem_cons_of_mem _ hs,he⟩
  obtain ⟨⟨a,d,s,k⟩, hmem, hit⟩ := pick rows htest
  obtain ⟨ha,had,hsq,hstart⟩ := valid _ hmem
  change (pattern d k <<< s).testBit i = true at hit
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hit
  have hdiv := dvd_add hstart (periodic d k _ hit.2)
  have hi0 : 1849+i = n := by dsimp [i]; omega
  have hn0 : 1849+s+a^2+(i-s) = n+a^2 := by omega
  rw [hn0] at hdiv
  obtain ⟨v,hv⟩ := hdiv
  have hvd : d < v := by
    by_contra! hh
    have he := Nat.mul_le_mul_left d hh
    rw [← pow_two] at he
    omega
  obtain ⟨b, rfl⟩ : ∃ b, d = a+b := ⟨d-a, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, v = a+c := ⟨v-a, by omega⟩
  apply OMA.R_oeis_a000926_R1.not_idoneal_of_rep (a:=a) (b:=b) (c:=c) ha (by omega) (by omega)
  clear * - hv
  nlinarith


private theorem no_large_listed_square_multiple {k q : ℕ} (hk : k ∈ knownIdoneal)
    (hq : q.Prime) (hbig : 3721 < k*q^2) : ¬ IsIdoneal (k*q^2) := by
  let ds : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,61]
  let usable (k d : ℕ) := 2 ≤ d ∧ d ≤ 61 ∧ ∀ t : Fin d, 0 < t.val →
    ∃ a : Fin d, 0 < a.val ∧ 2*a.val < d ∧ d ∣ k*t.val^2 + a.val^2
  have cert : ∀ k ∈ knownIdoneal, ∃ d ∈ ds, ∃ e ∈ ds,
      d ≠ e ∧ usable k d ∧ usable k e := by
    decide +kernel
  obtain ⟨d,_,e,_,hne,hd,he⟩ := cert k hk
  obtain ⟨d, hdq, hdlo, hdhi, hroot⟩ : ∃ d, d ≠ q ∧ usable k d := by
    by_cases h : d = q
    · exact ⟨e, by omega, he⟩
    · exact ⟨d, h, hd⟩
  have hnz : 0 < q % d := by
    by_contra! h
    exact hdq ((Nat.dvd_prime_two_le hq hdlo).mp (Nat.dvd_of_mod_eq_zero (by omega)))
  obtain ⟨a, ha, had, hdiv⟩ := hroot ⟨q % d, Nat.mod_lt _ (by omega)⟩ hnz
  have heq := (((Nat.mod_modEq q d).pow 2).mul_left k).add_right (a.val^2)
  obtain ⟨v, hv⟩ := Nat.modEq_zero_iff_dvd.mp
    (heq.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
  have hsq : d^2 ≤ 3721 := by
    exact Nat.pow_le_pow_left hdhi 2
  have hvd : d < v := by
    by_contra! h
    have hle := Nat.mul_le_mul_left d h
    rw [← pow_two] at hle
    omega
  obtain ⟨b, hb⟩ : ∃ b, d = a.val + b := ⟨d-a.val, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, v = a.val + c := ⟨v-a.val, by omega⟩
  apply OMA.R_oeis_a000926_R1.not_idoneal_of_rep (a:=a.val) (b:=b) (c:=c)
    ha (by omega) (by omega)
  have hh := hv.trans (congrArg₂ (· * ·) hb hc)
  clear * - hh
  nlinarith

private theorem minimal_squarefree {n : ℕ} (hn : 3721 < n) (hid : IsIdoneal n)
    (hmin : ∀ k < n, IsIdoneal k → k ∈ knownIdoneal) : Squarefree n := by
  refine Nat.squarefree_iff_prime_squarefree.2 ?_
  rintro q hq ⟨k,hk⟩
  have he : n = k*q^2 := by rw [hk]; ring
  have hkpos : 0 < k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    simp [hk0] at he
    omega
  have hq2 := hq.two_le
  have hq1 : 1 < q^2 := by nlinarith
  have hlt : k < n := by
    rw [he]
    simpa using Nat.mul_lt_mul_of_pos_left hq1 hkpos
  have hi : IsIdoneal k := by
    refine ⟨hkpos, ?_⟩
    rintro ⟨a,b,c,ha,hab,hbc,hr⟩
    apply hid.2
    refine ⟨a*q,b*q,c*q,Nat.mul_pos ha hq.pos, Nat.mul_lt_mul_of_pos_right hab hq.pos,
      Nat.mul_lt_mul_of_pos_right hbc hq.pos, ?_⟩
    rw [he,hr]
    ring
  exact no_large_listed_square_multiple (hmin k hlt hi) hq (he ▸ hn) (he ▸ hid)

private theorem least_unlisted_constraints {n : ℕ} (hid : IsIdoneal n) (hn : n ∉ knownIdoneal) :
    ∃ m ≤ n, IsIdoneal m ∧ m ∉ knownIdoneal ∧ 1000000 < m ∧ Squarefree m ∧ m % 5 ≠ 1 ∧
      (((m+1).Prime ∧ (m+1) % 4 = 3) ∨ ∃ p : ℕ, p.Prime ∧ m+1 = 2*p) := by
  classical
  let ex : ∃ t : ℕ, IsIdoneal t ∧ t ∉ knownIdoneal := ⟨n,hid,hn⟩
  let m := Nat.find ex
  obtain ⟨hm, hlist⟩ : IsIdoneal m ∧ m ∉ knownIdoneal := Nat.find_spec ex
  have hlarge : 1000000 < m := by
    by_contra! h
    by_cases hsmall : m ≤ 1848
    · exact small hm.1 hsmall hlist hm
    · exact extended (by omega) h hm
  have hsf : Squarefree m := minimal_squarefree (by omega) hm
    (fun _ hlt hi => not_not.mp (fun hh => Nat.find_min ex hlt ⟨hi,hh⟩))
  have hfour : m % 4 ≠ 0 :=
    fun h => Nat.squarefree_iff_prime_squarefree.mp hsf 2 Nat.prime_two (Nat.dvd_of_mod_eq_zero h)
  have hthree : m % 4 ≠ 3 := by
    intro h
    have heq : m = 4*((m-3)/4)+3 := by omega
    exact OMA.R_oeis_a000926_R1.not_idoneal_four_mul_add_three (c := (m-3)/4) (by omega) (heq ▸ hm)
  have hfive : m % 5 ≠ 1 := by
    intro h
    have heq : m = 5*((m-6)/5)+6 := by omega
    exact OMA.R_oeis_a000926_R1.not_idoneal_five_mul_add_six (c := (m-6)/5) (by omega) (heq ▸ hm)
  refine ⟨m, Nat.find_min' ex ⟨hid,hn⟩, hm, hlist, hlarge, hsf, hfive, ?_⟩
  by_cases he : m % 2 = 0
  · left
    refine ⟨?_, by omega⟩
    by_contra h
    obtain ⟨p,q,hp,hpq,hN⟩ := prime_pair (by omega : 2 ≤ m+1) h
    have hp3 : 2 < p := by
      have := hp.two_le
      by_contra! h
      have : p = 2 := by omega
      subst p
      omega
    rcases hpq.eq_or_lt with rfl | hlt
    · have hx : (p*p)%4 = (p%4 * (p%4))%4 := Nat.mul_mod ..
      have hp4 : p % 4 < 4 := Nat.mod_lt _ (by decide)
      have hh : (p*p)%4 = 3 := by omega
      rw [hx] at hh
      interval_cases p % 4 <;> contradiction
    · exact no_factor_pair hm hp3 hlt hN
  · let t := (m+1)/2
    have ht : m+1 = 2*t := by dsimp [t]; omega
    right
    refine ⟨t,?_,ht⟩
    by_contra h
    obtain ⟨p,q,hp,hpq,hN⟩ := prime_pair (by omega : 2 ≤ t) h
    have hp3 : 2 < p := by
      have := hp.two_le
      by_contra! h
      have : p = 2 := by omega
      subst p
      omega
    exact no_factor_pair hm hp3 (v := 2*q) (by omega) (by rw [ht,hN]; ring)

/-- Exclude the even candidates for the least missing idoneal number. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 1000000 < p - 1 → p % 4 = 3 →
    (p - 1) % 5 ≠ 1 → Squarefree (p - 1) → ¬ IsIdoneal (p - 1)

/-- Exclude the odd candidates for the least missing idoneal number. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 1000000 < 2*p - 1 →
    (2*p - 1) % 5 ≠ 1 → Squarefree (2*p - 1) → ¬ IsIdoneal (2*p - 1)

theorem main : H1 → H2 → OMA.R_oeis_a000926_R1.H2 := by
  intro hprime hdouble n _ hn _ _ _ _ hid
  obtain ⟨m,_,hm,_,hlarge,hsf,hfive,hshape⟩ := least_unlisted_constraints hid hn
  rcases hshape with ⟨hp,hfour⟩ | ⟨p,hp,ht⟩
  · exact hprime (m+1) hp (by omega) hfour (by simpa using hfive)
      (by simpa using hsf) (by simpa using hm)
  · exact hdouble p hp (by omega) (by simpa [← ht] using hfive)
      (by simpa [← ht] using hsf) (by simpa [← ht] using hm)

end OMA.R_oeis_a000926_R1_H2_R1
