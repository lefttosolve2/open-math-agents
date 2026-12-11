import OMAReductions.R_oeis_a103795_R1_H2_R1

-- Step oeis-a103795.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a103795.R1.H2.R1
-- Certificate verifier (BLS cube-root test) copied from reductions/oeis-a103795.R1.H2.R1.lean;
-- factorizations of N-1 obtained with factordb.com, checked in the kernel.
-- Bases: p=107 b=6, p=131 b=48, p=137 b=89, p=139 b=30 (non-minimal bases are allowed).

namespace OMA.P_oeis_a103795_R1_H2_R1_H1
open OMA.S_oeis_a103795

/- The certificate base has multiplicative order divisible by `f` modulo each prime divisor. -/
private theorem factor_dvd_prime_sub_one {n f a : ℕ} (hn : 2 ≤ n) (hf : f ∣ n - 1)
    (ha : a ^ (n - 1) ≡ 1 [MOD n])
    (hcheck : ∀ q : ℕ, q.Prime → q ∣ f → (a ^ ((n - 1) / q) % n - 1).Coprime n)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) : f ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have ha' : (a : ZMod p) ^ (n - 1) = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ha.of_dvd hpn)
  let d := orderOf (a : ZMod p)
  obtain ⟨s, hs⟩ : d ∣ n - 1 := orderOf_dvd_of_pow_eq_one ha'
  have hcoprime : f.Coprime s := by
    by_contra hnot
    obtain ⟨q, hq, hqf, t, rfl⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hd : d ∣ (n - 1) / q := by
      refine ⟨t, ?_⟩
      rw [hs, show d * (q * t) = (d * t) * q by ac_rfl, Nat.mul_div_cancel _ hq.pos]
    have he : (a : ZMod p) ^ ((n - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have hmod : a ^ ((n - 1) / q) ≡ 1 [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_pow, Nat.cast_one] using he
    let r := a ^ ((n - 1) / q) % n
    have hrmod : r ≡ 1 [MOD p] := ((Nat.mod_modEq _ _).of_dvd hpn).trans hmod
    have hr : 1 ≤ r := by
      by_contra! h
      have hrzero : r = 0 := by omega
      simp [Nat.ModEq, hrzero, Nat.mod_eq_of_lt hp.one_lt] at hrmod
    have hdr : p ∣ r - 1 := (Nat.modEq_iff_dvd' hr).mp hrmod.symm
    have hg := Nat.dvd_gcd hdr hpn
    rw [(hcheck q hq hqf).gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have hfd : f ∣ d := hcoprime.dvd_of_dvd_mul_right (hs ▸ hf)
  have hanz : (a : ZMod p) ≠ 0 := by
    intro haz
    rw [haz, zero_pow (by omega : n - 1 ≠ 0)] at ha'
    exact zero_ne_one ha'
  exact hfd.trans (ZMod.orderOf_dvd_card_sub_one hanz)

/- With `n < f^3`, a composite `n` has exactly two prime factors `fa+1` and `fb+1`,
   counted with multiplicity. The certificate rules out the resulting quadratic. -/
private theorem prime_of_factor_bound {n f : ℕ} (hn : 2 ≤ n) (hfpos : 0 < f)
    (hsize : n < f ^ 3) (hfactor : ∀ p : ℕ, p.Prime → p ∣ n → f ∣ p - 1)
    (hdisc : let r := (n - 1) / f
      let d := (r % f) ^ 2 - 4 * (r / f)
      r / f = 0 ∨ (r % f) ^ 2 < 4 * (r / f) ∨ d.sqrt ^ 2 ≠ d) : n.Prime := by
  have lower {m : ℕ} (hm : 2 ≤ m) (hmn : m ∣ n) : f + 1 ≤ m := by
    have hpm : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpf := hfactor _ hpm ((Nat.minFac_dvd m).trans hmn)
    have hfl := Nat.le_of_dvd (by have := hpm.two_le; omega : 0 < m.minFac - 1) hpf
    exact (by omega : f + 1 ≤ m.minFac).trans (Nat.minFac_le (by omega))
  have split {m : ℕ} (hm : 2 ≤ m) (hnp : ¬ m.Prime) :
      ∃ p q : ℕ, p.Prime ∧ 2 ≤ q ∧ m = p * q := by
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨q, he⟩ := Nat.minFac_dvd m
    refine ⟨m.minFac, q, hp, ?_, he⟩
    by_contra! hq
    have h01 : q = 0 ∨ q = 1 := by omega
    rcases h01 with rfl | rfl
    · simp at he
      omega
    · rw [mul_one] at he
      exact hnp (he ▸ hp)
  by_contra hnprime
  obtain ⟨p, q, hp, hq, hnpq⟩ := split hn hnprime
  have hpn : p ∣ n := ⟨q, hnpq⟩
  have hqn : q ∣ n := ⟨p, hnpq.trans (Nat.mul_comm p q)⟩
  have hqprime : q.Prime := by
    by_contra hqnot
    obtain ⟨u, v, hu, hv, hquv⟩ := split hq hqnot
    have hun : u ∣ n := (show u ∣ q from ⟨v, hquv⟩).trans hqn
    have hvn : v ∣ n := (show v ∣ q from ⟨u, hquv.trans (Nat.mul_comm u v)⟩).trans hqn
    have hprod := Nat.mul_le_mul (lower hp.two_le hpn)
      (Nat.mul_le_mul (lower hu.two_le hun) (lower hv hvn))
    rw [← hquv, ← hnpq] at hprod
    have hpow : f ^ 3 ≤ (f + 1) * ((f + 1) * (f + 1)) := by
      have hle : f ≤ f + 1 := Nat.le_succ f
      simpa only [pow_succ', pow_zero, mul_one] using Nat.mul_le_mul hle (Nat.mul_le_mul hle hle)
    exact (not_le_of_gt hsize) (hpow.trans hprod)
  obtain ⟨a, ha⟩ := hfactor p hp hpn
  obtain ⟨b, hb⟩ := hfactor q hqprime hqn
  have hpa : p = f * a + 1 := by have := hp.two_le; omega
  have hqb : q = f * b + 1 := by omega
  have hapos : 0 < a := by
    by_contra! h
    have ha0 : a = 0 := by omega
    simp [ha0] at hpa
    exact hp.ne_one hpa
  have hbpos : 0 < b := by
    by_contra! h
    have hb0 : b = 0 := by omega
    simp [hb0] at hqb
    exact hqprime.ne_one hqb
  have hnform : n = f * ((a + b) + f * (a * b)) + 1 := by
    rw [hnpq, hpa, hqb]
    ring
  have hsum : a + b < f := by
    by_contra! hsum
    have hab : a + b ≤ a * b + 1 := by
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hapos.ne'
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hbpos.ne'
      nlinarith [Nat.zero_le (a' * b')]
    have h1 := Nat.mul_le_mul_left f (hsum.trans hab)
    rw [Nat.mul_add, Nat.mul_one] at h1
    have h2 : f * f ≤ (a + b) + f * (a * b) := by omega
    have h3 := Nat.mul_le_mul_left f h2
    have h4 : f ^ 3 ≤ f * ((a + b) + f * (a * b)) := by
      simpa only [pow_succ', pow_zero, mul_one] using h3
    omega
  have hr : (n - 1) / f = (a + b) + f * (a * b) := by
    rw [show n - 1 = f * ((a + b) + f * (a * b)) by omega, Nat.mul_div_cancel_left _ hfpos]
  have hrem : ((n - 1) / f) % f = a + b := by
    simp only [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum]
  have hquo : ((n - 1) / f) / f = a * b := by
    rw [hr, Nat.add_mul_div_left _ _ hfpos, Nat.div_eq_of_lt hsum, zero_add]
  have hsquare : (a + b) ^ 2 = 4 * (a * b) + (max a b - min a b) ^ 2 := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_left h]
      nlinarith [Nat.sub_add_cancel h]
    · rw [max_eq_left h, min_eq_right h]
      nlinarith [Nat.sub_add_cancel h]
  dsimp only at hdisc
  rw [hrem, hquo] at hdisc
  rcases hdisc with hzero | hnegative | hnot_square
  · exact (Nat.mul_pos hapos hbpos).ne' hzero
  · omega
  · rw [hsquare, Nat.add_sub_cancel_left, Nat.sqrt_eq'] at hnot_square
    exact hnot_square rfl

/- The structurally recursive modular powering strategy is also used in `proofs/oeis-a380475.lean`. -/
private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, n, _ => 1 % n
  | fuel + 1, a, n, e =>
    if e = 0 then 1 % n else
      let half := powModAux fuel a n (e / 2)
      let square := half * half % n
      if e % 2 = 0 then square else square * a % n

private theorem powModAux_eq (a n : ℕ) : ∀ fuel e, e < 2 ^ fuel →
    powModAux fuel a n e = a ^ e % n := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst e
    rfl
  | succ fuel ih =>
    intro e he
    by_cases hz : e = 0
    · simp [hz, powModAux]
    have hhalf : e / 2 < 2 ^ fuel := by
      rw [pow_succ'] at he
      omega
    simp only [powModAux, if_neg hz, ih _ hhalf]
    have hsq : (a ^ (e / 2) % n * (a ^ (e / 2) % n)) % n = a ^ (2 * (e / 2)) % n := by
      rw [← Nat.mul_mod, ← pow_add, two_mul]
    rw [hsq]
    split_ifs with hparity
    · rw [show 2 * (e / 2) = e by omega]
    · rw [Nat.mod_mul_mod, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]

private def powMod (a n e : ℕ) : ℕ := powModAux 1152 a n e

private theorem powMod_eq (a n e : ℕ) (he : e < 2 ^ 1152) : powMod a n e = a ^ e % n :=
  powModAux_eq a n 1152 e he

private def factorProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun qe => qe.1 ^ qe.2).prod

private def PrimeFactors (factors : List (ℕ × ℕ)) : Prop :=
  ∀ qe ∈ factors, (qe : ℕ × ℕ).1.Prime

private theorem noFactors : PrimeFactors [] := by simp [PrimeFactors]

private theorem factor (e : ℕ) {q : ℕ} {fs : List (ℕ × ℕ)}
    (hq : q.Prime) (hf : PrimeFactors fs) : PrimeFactors ((q, e) :: fs) := by
  intro qe hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hq
  · exact hf _ hm

private theorem factor_mem_of_prime_dvd {q : ℕ} (hq : q.Prime) {fs : List (ℕ × ℕ)}
    (hfs : PrimeFactors fs) (hd : q ∣ factorProduct fs) : ∃ qe ∈ fs, (qe : ℕ × ℕ).1 = q := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons qe fs ih =>
    change q ∣ qe.1 ^ qe.2 * factorProduct fs at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hd' := hq.dvd_of_dvd_pow hd
      have heq := (Nat.dvd_prime (hfs qe (List.mem_cons_self ..))).mp hd'
      exact ⟨qe, List.mem_cons_self .., (heq.resolve_left hq.ne_one).symm⟩
    · obtain ⟨qe', hm, heq⟩ := ih (fun qe' h => hfs qe' (List.mem_cons_of_mem _ h)) hd
      exact ⟨qe', List.mem_cons_of_mem _ hm, heq⟩

private def checkCertificate (n a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  let f := factorProduct fs
  let r := (n - 1) / f
  let d := (r % f) ^ 2 - 4 * (r / f)
  decide (2 ≤ n ∧ n < 2 ^ 1152 ∧ 0 < f ∧ (n - 1) % f = 0 ∧ n < f ^ 3 ∧
    (r / f = 0 ∨ (r % f) ^ 2 < 4 * (r / f) ∨ d.sqrt ^ 2 ≠ d) ∧
    powMod a n (n - 1) = 1) &&
    fs.all (fun qe => decide ((powMod a n ((n - 1) / qe.1) - 1).Coprime n))

private theorem certify (a : ℕ) {n : ℕ} {fs : List (ℕ × ℕ)}
    (hfactors : PrimeFactors fs) (h : checkCertificate n a fs = true) : n.Prime := by
  simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, hbound, hfpos, hfd, hs, hd, ha⟩, hcoprime⟩ := h
  have he : n - 1 < 2 ^ 1152 := (Nat.sub_le n 1).trans_lt hbound
  apply prime_of_factor_bound hn hfpos hs _ hd
  intro p hp hpn
  refine factor_dvd_prime_sub_one (a := a) hn (Nat.dvd_of_mod_eq_zero hfd) ?_ ?_ hp hpn
  · rw [powMod_eq _ _ _ he] at ha
    exact ha.trans (Nat.mod_eq_of_lt (by omega : 1 < n)).symm
  · intro q hq hqf
    obtain ⟨qe, hm, heq⟩ := factor_mem_of_prime_dvd hq hfactors hqf
    have hquotient := (Nat.div_le_self (n - 1) qe.1).trans_lt he
    have hc := hcoprime qe hm
    rw [powMod_eq _ _ _ hquotient, heq] at hc
    exact hc

private lemma s2 : Nat.Prime 2 := by norm_num

private lemma s3 : Nat.Prime 3 := by norm_num

private lemma s5 : Nat.Prime 5 := by norm_num

private lemma s7 : Nat.Prime 7 := by norm_num

private lemma s11 : Nat.Prime 11 := by norm_num

private lemma s13 : Nat.Prime 13 := by norm_num

private lemma s17 : Nat.Prime 17 := by norm_num

private lemma s19 : Nat.Prime 19 := by norm_num

private lemma s23 : Nat.Prime 23 := by norm_num

private lemma s29 : Nat.Prime 29 := by norm_num

private lemma s31 : Nat.Prime 31 := by norm_num

private lemma s41 : Nat.Prime 41 := by norm_num

private lemma s43 : Nat.Prime 43 := by norm_num

private lemma s47 : Nat.Prime 47 := by norm_num

private lemma s53 : Nat.Prime 53 := by norm_num

private lemma s67 : Nat.Prime 67 := by norm_num

private lemma s89 : Nat.Prime 89 := by norm_num

private lemma s103 : Nat.Prime 103 := by norm_num

private lemma s107 : Nat.Prime 107 := by norm_num

private lemma s109 : Nat.Prime 109 := by norm_num

private lemma s131 : Nat.Prime 131 := by norm_num

private lemma s137 : Nat.Prime 137 := by norm_num

private lemma s139 : Nat.Prime 139 := by norm_num

private lemma s173 : Nat.Prime 173 := by norm_num

private lemma s181 : Nat.Prime 181 := by norm_num

private lemma s233 : Nat.Prime 233 := by norm_num

private lemma s277 : Nat.Prime 277 := by norm_num

private lemma s281 : Nat.Prime 281 := by norm_num

private lemma s313 : Nat.Prime 313 := by norm_num

private lemma s331 : Nat.Prime 331 := by norm_num

private lemma s409 : Nat.Prime 409 := by norm_num

private lemma s461 : Nat.Prime 461 := by norm_num

private lemma s541 : Nat.Prime 541 := by norm_num

private lemma s691 : Nat.Prime 691 := by norm_num

private lemma s911 : Nat.Prime 911 := by norm_num

private lemma s1019 : Nat.Prime 1019 := by norm_num

private lemma s1933 : Nat.Prime 1933 := by norm_num

private lemma s1973 : Nat.Prime 1973 := by norm_num

private lemma s2341 : Nat.Prime 2341 := by norm_num

private lemma s5171 : Nat.Prime 5171 := by norm_num

private lemma s9283 : Nat.Prime 9283 := by norm_num

private lemma s13781 : Nat.Prime 13781 := by norm_num

private lemma s17783 : Nat.Prime 17783 := by norm_num

private lemma s34273 : Nat.Prime 34273 := by norm_num

private lemma s45289 : Nat.Prime 45289 := by norm_num

private lemma s79561 : Nat.Prime 79561 := by norm_num

private lemma s111641 : Nat.Prime 111641 := by norm_num

private lemma s281539 : Nat.Prime 281539 := by norm_num

private lemma s883871 : Nat.Prime 883871 := by norm_num

private lemma z0 : Nat.Prime 97351567 :=
  certify 3 (factor 1 s53 (factor 1 s13 (factor 1 s3 (factor 1 s2 noFactors)))) (by decide +kernel)

private lemma z1 : Nat.Prime 1499219 :=
  certify 2 (factor 1 s173 (factor 1 s7 (factor 1 s2 noFactors))) (by decide +kernel)

private lemma z2 : Nat.Prime 137928149 :=
  certify 2 (factor 1 z1 (factor 1 s23 (factor 2 s2 noFactors))) (by decide +kernel)

private lemma z3 : Nat.Prime 275856299 :=
  certify 2 (factor 1 z2 (factor 1 s2 noFactors)) (by decide +kernel)

private lemma z4 : Nat.Prime 13241102353 :=
  certify 5 (factor 1 z3 (factor 1 s3 (factor 4 s2 noFactors))) (by decide +kernel)

private lemma z5 : Nat.Prime 33685364386033 :=
  certify 7 (factor 1 z4 (factor 1 s53 (factor 1 s3 (factor 4 s2 noFactors)))) (by decide +kernel)

private lemma z6 : Nat.Prime 26126771741159407024154726661022582007126551676422442131468770568230221685230103991 :=
  certify 23 (factor 1 z5 (factor 1 z0 (factor 1 s13781 (factor 1 s107 (factor 1 s5 (factor 1 s3 (factor 1 s2 noFactors))))))) (by decide +kernel)

private lemma z7 : Nat.Prime 5200081 :=
  certify 11 (factor 1 s5 (factor 1 s3 (factor 4 s2 noFactors))) (by decide +kernel)

private lemma z8 : Nat.Prime 552210939047 :=
  certify 5 (factor 1 s181 (factor 1 s19 (factor 1 s13 (factor 1 s2 noFactors)))) (by decide +kernel)

private lemma z9 : Nat.Prime 352117439762401 :=
  certify 7 (factor 1 s13 (factor 2 s5 (factor 2 s3 (factor 5 s2 noFactors)))) (by decide +kernel)

private lemma z10 : Nat.Prime 15785256940398427 :=
  certify 5 (factor 1 s331 (factor 1 s41 (factor 1 s31 (factor 1 s13 (factor 1 s3 (factor 1 s2 noFactors)))))) (by decide +kernel)

private lemma z11 : Nat.Prime 356784530701670418834459795378908645182464160473620559021036898954379718980441951063664188093726887847520184596394888913691360086685425765775443526453291706964581810085729778498100003462206231427702548721404645365209297 :=
  certify 7 (factor 1 z10 (factor 1 z9 (factor 1 z8 (factor 1 z7 (factor 1 s883871 (factor 1 s9283 (factor 1 s2341 (factor 1 s911 (factor 1 s541 (factor 1 s313 (factor 1 s131 (factor 1 s47 (factor 1 s11 (factor 1 s3 (factor 4 s2 noFactors))))))))))))))) (by decide +kernel)

private lemma z12 : Nat.Prime 5564555201 :=
  certify 3 (factor 1 s1019 (factor 2 s5 (factor 6 s2 noFactors))) (by decide +kernel)

private lemma z13 : Nat.Prime 1702753891507 :=
  certify 2 (factor 1 z12 (factor 1 s17 (factor 2 s3 (factor 1 s2 noFactors)))) (by decide +kernel)

private lemma z14 : Nat.Prime 2738039191709 :=
  certify 2 (factor 1 s17783 (factor 1 s109 (factor 1 s17 (factor 2 s2 noFactors)))) (by decide +kernel)

private lemma z15 : Nat.Prime 13995372836850701 :=
  certify 2 (factor 1 s5171 (factor 1 s17 (factor 2 s5 (factor 2 s2 noFactors)))) (by decide +kernel)

private lemma z16 : Nat.Prime 87377275181290637 :=
  certify 2 (factor 1 s281539 (factor 1 s43 (factor 1 s17 (factor 2 s2 noFactors)))) (by decide +kernel)

private lemma z17 : Nat.Prime 12947573972242786986401818471975473609388778586888516677637836152424034970294344050190221485369175588168362207473183334694828438832189717384690699050263911998733609557366291154618108166495008349400620375944996074035601203710625831025561134906809414254552279152633697 :=
  certify 3 (factor 1 z16 (factor 1 z15 (factor 1 z14 (factor 1 z13 (factor 1 s111641 (factor 1 s79561 (factor 1 s45289 (factor 1 s34273 (factor 1 s1973 (factor 1 s409 (factor 1 s281 (factor 1 s233 (factor 1 s137 (factor 1 s103 (factor 1 s89 (factor 2 s17 (factor 1 s11 (factor 5 s2 noFactors)))))))))))))))))) (by decide +kernel)

private lemma z18 : Nat.Prime 2716117 :=
  certify 2 (factor 1 s13 (factor 1 s3 (factor 2 s2 noFactors))) (by decide +kernel)

private lemma z19 : Nat.Prime 89541163 :=
  certify 2 (factor 1 s313 (factor 1 s23 (factor 2 s3 (factor 1 s2 noFactors)))) (by decide +kernel)

private lemma z20 : Nat.Prime 1075469 :=
  certify 2 (factor 1 s313 (factor 2 s2 noFactors)) (by decide +kernel)

private lemma z21 : Nat.Prime 148414723 :=
  certify 2 (factor 1 z20 (factor 1 s23 (factor 1 s3 (factor 1 s2 noFactors)))) (by decide +kernel)

private lemma z22 : Nat.Prime 148927117 :=
  certify 2 (factor 1 s23 (factor 1 s13 (factor 1 s3 (factor 2 s2 noFactors)))) (by decide +kernel)

private lemma z23 : Nat.Prime 1733583601 :=
  certify 22 (factor 2 s5 (factor 3 s3 (factor 4 s2 noFactors))) (by decide +kernel)

private lemma z24 : Nat.Prime 1982852173 :=
  certify 2 (factor 1 s23 (factor 1 s7 (factor 2 s3 (factor 2 s2 noFactors)))) (by decide +kernel)

private lemma z25 : Nat.Prime 673740589481502191317873569284078530344805854495770459662322371053870967741935483870967741935483870967741935483870967741935483870967741935483870967741935483870967741935483870967741935483870967741935483871 :=
  certify 3 (factor 1 z24 (factor 1 z23 (factor 1 z22 (factor 1 z21 (factor 1 z19 (factor 1 z18 (factor 1 s1933 (factor 1 s691 (factor 1 s461 (factor 1 s277 (factor 1 s139 (factor 1 s67 (factor 1 s47 (factor 1 s29 (factor 1 s19 (factor 1 s13 (factor 2 s7 (factor 1 s5 (factor 1 s3 (factor 1 s2 noFactors)))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private lemma case28 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 28 + 1) ∧
      Nat.Prime ((b ^ nthPrime 28 + 1) / (b + 1)) := by
  have hx : nthPrime 28 = 107 := by
    unfold nthPrime
    rw [show 28 - 1 = Nat.count Nat.Prime 107 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨6, by decide, by decide +kernel, z6⟩

set_option maxRecDepth 8192 in
private lemma case32 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 32 + 1) ∧
      Nat.Prime ((b ^ nthPrime 32 + 1) / (b + 1)) := by
  have hx : nthPrime 32 = 131 := by
    unfold nthPrime
    rw [show 32 - 1 = Nat.count Nat.Prime 131 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨48, by decide, by decide +kernel, z11⟩

set_option maxRecDepth 8192 in
private lemma case33 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 33 + 1) ∧
      Nat.Prime ((b ^ nthPrime 33 + 1) / (b + 1)) := by
  have hx : nthPrime 33 = 137 := by
    unfold nthPrime
    rw [show 33 - 1 = Nat.count Nat.Prime 137 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨89, by decide, by decide +kernel, z17⟩

set_option maxRecDepth 8192 in
private lemma case34 : ∃ b : ℕ, 2 ≤ b ∧ (b + 1) ∣ (b ^ nthPrime 34 + 1) ∧
      Nat.Prime ((b ^ nthPrime 34 + 1) / (b + 1)) := by
  have hx : nthPrime 34 = 139 := by
    unfold nthPrime
    rw [show 34 - 1 = Nat.count Nat.Prime 139 by decide +kernel]
    exact Nat.nth_count (by norm_num)
  rw [hx]
  exact ⟨30, by decide, by decide +kernel, z25⟩

end OMA.P_oeis_a103795_R1_H2_R1_H1

open OMA.P_oeis_a103795_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a103795_R1_H2_R1.H1 := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact case28
  · exact case32
  · exact case33
  · exact case34
