import OMAReductions.R_oeis_a095017_R1

private def isPrime200 (p : ℕ) : Bool :=
  2 ≤ p && (List.range' 2 14).all (fun d => d * d > p || p % d != 0)

private theorem isPrime200_sound {p : ℕ} (hp200 : p ≤ 200) (h : isPrime200 p = true) :
    p.Prime := by
  simp only [isPrime200, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  by_contra hnp
  have hm_prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hm_dvd := Nat.minFac_dvd p
  have hm_sq : p.minFac * p.minFac ≤ p := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hm_ge2 : 2 ≤ p.minFac := hm_prime.two_le
  have hm_lt : p.minFac < 16 := by nlinarith
  have hm_mem : p.minFac ∈ List.range' 2 14 := List.mem_range'.mpr ⟨p.minFac - 2, by omega, by omega⟩
  have hc := h.2 p.minFac hm_mem
  have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
  rcases hc with hgt | hne
  · omega
  · exact hne hmod

private def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

private theorem pmf_eq (f b e m : ℕ) : pmf f b e m = b ^ e % m := by
  induction f generalizing b e with
  | zero => rfl
  | succ f ih =>
    change (if e = 0 then 1 % m else if e % 2 = 0 then
      pmf f (b * b % m) (e / 2) m else b * pmf f (b * b % m) (e / 2) m % m) = _
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

private theorem certifiedPrime (p a : ℕ) (L : List (ℕ × ℕ)) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime)
    (hprod : (L.map (fun qk => qk.1 ^ qk.2)).prod = p - 1)
    (hpow : pmf (p.log2 + 1) a (p - 1) p = 1)
    (hall : ∀ qk ∈ L, pmf (p.log2 + 1) a ((p - 1) / qk.1) p ≠ 1) : p.Prime := by
  rw [pmf_eq] at hpow
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 :=
      (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    rw [pmf_eq]
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rwa [Nat.mod_eq_of_lt hp] at h2

private def certs095 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(257, 3, [(2, 8)]), (269, 2, [(2, 2), (67, 1)]), (271, 6, [(2, 1), (3, 3), (5, 1)]), (293, 2, [(2, 2), (73, 1)]), (331, 3, [(2, 1), (3, 1), (5, 1), (11, 1)]), (347, 2, [(2, 1), (173, 1)]), (367, 6, [(2, 1), (3, 1), (61, 1)]), (431, 7, [(2, 1), (5, 1), (43, 1)]), (457, 13, [(2, 3), (3, 1), (19, 1)]), (521, 3, [(2, 3), (5, 1), (13, 1)]), (523, 2, [(2, 1), (3, 2), (29, 1)]), (587, 2, [(2, 1), (293, 1)]), (607, 3, [(2, 1), (3, 1), (101, 1)]), (863, 5, [(2, 1), (431, 1)]), (971, 6, [(2, 1), (5, 1), (97, 1)]), (1031, 14, [(2, 1), (5, 1), (103, 1)]), (1033, 5, [(2, 3), (3, 1), (43, 1)]), (1873, 10, [(2, 4), (3, 2), (13, 1)]), (2063, 5, [(2, 1), (1031, 1)]), (2081, 3, [(2, 5), (5, 1), (13, 1)]), (2083, 2, [(2, 1), (3, 1), (347, 1)]), (2203, 5, [(2, 1), (3, 1), (367, 1)]), (2297, 5, [(2, 3), (7, 1), (41, 1)]), (2731, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]), (3329, 3, [(2, 8), (13, 1)]), (4127, 5, [(2, 1), (2063, 1)]), (4129, 13, [(2, 5), (3, 1), (43, 1)]), (5827, 2, [(2, 1), (3, 1), (971, 1)]), (8219, 2, [(2, 1), (7, 1), (587, 1)]), (8221, 2, [(2, 2), (3, 1), (5, 1), (137, 1)]), (10487, 5, [(2, 1), (7, 2), (107, 1)]), (16451, 7, [(2, 1), (5, 2), (7, 1), (47, 1)]), (16453, 2, [(2, 2), (3, 2), (457, 1)]), (18397, 6, [(2, 2), (3, 2), (7, 1), (73, 1)]), (31069, 2, [(2, 2), (3, 2), (863, 1)]), (32801, 3, [(2, 5), (5, 2), (41, 1)]), (32803, 5, [(2, 1), (3, 1), (7, 1), (11, 1), (71, 1)]), (34963, 2, [(2, 1), (3, 1), (5827, 1)]), (61681, 29, [(2, 4), (3, 1), (5, 1), (257, 1)]), (65537, 3, [(2, 16)]), (65539, 2, [(2, 1), (3, 2), (11, 1), (331, 1)]), (99871, 3, [(2, 1), (3, 1), (5, 1), (3329, 1)]), (131111, 13, [(2, 1), (5, 1), (7, 1), (1873, 1)]), (131113, 5, [(2, 3), (3, 3), (607, 1)]), (199729, 7, [(2, 4), (3, 2), (19, 1), (73, 1)]), (262151, 13, [(2, 1), (5, 2), (7, 2), (107, 1)]), (262153, 10, [(2, 3), (3, 2), (11, 1), (331, 1)]), (524351, 7, [(2, 1), (5, 2), (10487, 1)]), (524353, 10, [(2, 6), (3, 1), (2731, 1)]), (559243, 5, [(2, 1), (3, 2), (31069, 1)]), (1048889, 3, [(2, 3), (131111, 1)]), (1048891, 3, [(2, 1), (3, 1), (5, 1), (34963, 1)]), (2097257, 3, [(2, 3), (7, 1), (17, 1), (2203, 1)]), (2097259, 2, [(2, 1), (3, 1), (19, 1), (18397, 1)]), (4194581, 3, [(2, 2), (5, 1), (13, 2), (17, 1), (73, 1)]), (4194583, 3, [(2, 1), (3, 1), (7, 1), (99871, 1)]), (8388617, 3, [(2, 3), (17, 1), (61681, 1)]), (8388619, 2, [(2, 1), (3, 1), (7, 1), (199729, 1)]), (16777289, 3, [(2, 3), (11, 1), (83, 1), (2297, 1)]), (16777291, 2, [(2, 1), (3, 1), (5, 1), (559243, 1)])]

private def hasCert (q : ℕ) : Bool :=
  (q ≤ 200 && isPrime200 q) || certs095.any (fun c => c.1 == q)

private def okCert (c : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  let (p, a, facs) := c
  1 < p &&
    (facs.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 &&
    pmf (p.log2 + 1) a (p - 1) p == 1 &&
    facs.all (fun qk => qk.1 < p && hasCert qk.1 &&
      pmf (p.log2 + 1) a ((p - 1) / qk.1) p != 1)

private theorem certs_ok : certs095.all okCert = true := by
  set_option maxRecDepth 4096 in
  decide +kernel

private theorem hasCert_prime {p : ℕ} (h : hasCert p = true) : p.Prime := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    simp only [hasCert, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, beq_iff_eq] at h
    rcases h with ⟨hp200, hp_ok⟩ | ⟨⟨p', a, facs⟩, hmem, rfl⟩
    · exact isPrime200_sound hp200 hp_ok
    · have hok := (List.all_eq_true.mp certs_ok) _ hmem
      simp only [okCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        List.all_eq_true, bne_iff_ne, ne_eq] at hok
      rcases hok with ⟨⟨⟨hp1, hprod⟩, hpow⟩, hall⟩
      refine certifiedPrime p' a facs hp1 (fun qk hqk => ?_) hprod hpow (fun qk hqk => (hall qk hqk).2)
      obtain ⟨⟨hlt, hc⟩, _⟩ := hall qk hqk
      exact ih qk.1 hlt hc

private def twins095 : List (ℕ × ℕ) :=
  [(1, 3), (2, 5), (3, 11), (4, 17), (5, 41), (6, 71), (7, 137), (8, 269), (9, 521), (10, 1031), (11, 2081), (12, 4127), (13, 8219), (14, 16451), (15, 32801), (16, 65537), (17, 131111), (18, 262151), (19, 524351), (20, 1048889), (21, 2097257), (22, 4194581), (23, 8388617), (24, 16777289)]

private def okTwin (t : ℕ × ℕ) : Bool :=
  let (n, p) := t
  2 ^ n < p && p ≤ 2 ^ (n + 1) && hasCert p && hasCert (p + 2)

private theorem twins_fst : twins095.map Prod.fst = List.range' 1 24 := by
  decide

private theorem twins_ok : twins095.all okTwin = true := by
  set_option maxRecDepth 4096 in
  decide

theorem OMA.solution : OMA.R_oeis_a095017_R1.H1 := by
  intro n hn1 hn2
  have hm : n ∈ List.range' 1 24 := List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩
  rw [← twins_fst, List.mem_map] at hm
  obtain ⟨⟨n', p⟩, ht, hEq⟩ := hm
  dsimp at hEq
  subst hEq
  have hok := (List.all_eq_true.mp twins_ok) _ ht
  simp only [okTwin, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨h1, h2⟩, hp⟩, hp2⟩
  exact ⟨p, h1, h2, hasCert_prime hp, hasCert_prime hp2⟩
