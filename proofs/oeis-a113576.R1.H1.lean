import OMAReductions.R_oeis_a113576_R1

-- Credit: @minimumnz

-- Deterministic order certificates for the palindromic prime witnesses.
-- Binary modular powering follows the method in the project's Erdős 1052 reductions.
namespace PalindromeCert

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ m => 1 % m)
    (fun _ prev b e m =>
      if e == 0 then 1 % m
      else if e % 2 == 1 then ((b % m) * prev ((b * b) % m) (e / 2) m) % m
      else prev ((b * b) % m) (e / 2) m)
private theorem powModAux_eq : ∀ k b e m, e < 2 ^ k → powModAux k b e m = b ^ e % m := by
  intro k
  induction k with
  | zero =>
    intro b e m hlt
    have he0 : e = 0 := by simp at hlt; omega
    subst he0
    rfl
  | succ k ih =>
    intro b e m hlt
    change (if e == 0 then 1 % m
      else if e % 2 == 1 then ((b % m) * powModAux k ((b * b) % m) (e / 2) m) % m
      else powModAux k ((b * b) % m) (e / 2) m) = b ^ e % m
    by_cases he0 : e = 0
    · subst he0; simp
    · have hne : (e == 0) = false := beq_false_of_ne he0
      have hhalf : e / 2 < 2 ^ k := by rw [pow_succ'] at hlt; omega
      have hih := ih ((b * b) % m) (e / 2) m hhalf
      have hsq : ((b * b) % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      rw [hsq] at hih
      by_cases hodd : e % 2 = 1
      · have hodd' : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hne, hodd', Bool.false_eq_true, ↓reduceIte, hih]
        rw [← Nat.mul_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
      · have hodd' : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hne, hodd', Bool.false_eq_true, ↓reduceIte, hih]
        rw [show 2 * (e / 2) = e by omega]

private def factor (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun qe => qe.1 ^ qe.2).prod

private theorem prime_in_factor {q : ℕ} (hq : q.Prime) (fs : List (ℕ × ℕ))
    (primes : ∀ t ∈ fs, Nat.Prime t.1) (hd : q ∣ factor fs) : ∃ t ∈ fs, t.1 = q := by
  induction fs with
  | nil => exact (hq.not_dvd_one (by simpa [factor] using hd)).elim
  | cons a l ih =>
    change q ∣ a.1 ^ a.2 * factor l at hd
    rcases hq.dvd_mul.mp hd with h|h
    · exact ⟨a, List.mem_cons_self, ((Nat.prime_dvd_prime_iff_eq hq (primes a List.mem_cons_self)).mp
        (hq.dvd_of_dvd_pow h)).symm⟩
    · obtain ⟨t, ht, e⟩ := ih (fun t ht => primes t (List.mem_cons_of_mem _ ht)) h
      exact ⟨t, List.mem_cons_of_mem _ ht, e⟩

private def goodFactor (N b F k : ℕ) (t : ℕ × ℕ) : Bool :=
  let u := powModAux k b (F / t.1) N
  decide (t.1.Prime ∧ 0 < u ∧ Nat.gcd (u-1) N = 1)

private def valid (N b k : ℕ) (fs : List (ℕ × ℕ)) : Prop :=
  let F := factor fs
  1 < N ∧ 0 < F ∧ F < 2^k ∧ N < (F+1)^2 ∧ powModAux k b F N = 1 ∧
    fs.all (goodFactor N b F k) = true

private instance (N b k : ℕ) (fs : List (ℕ × ℕ)) : Decidable (valid N b k fs) := by
  unfold valid; infer_instance

private theorem prime_of_valid {N b k : ℕ} {fs : List (ℕ × ℕ)}
    (h : valid N b k fs) : N.Prime := by
  let F := factor fs
  obtain ⟨hN, hF, hlen, hbound, hpow, hgood⟩ := h
  change F < 2^k at hlen
  have hb : b^F % N = 1 := (powModAux_eq _ _ _ _ hlen).symm.trans hpow
  have htest (t) (ht : t ∈ fs) :
      t.1.Prime ∧ 0 < b^(F/t.1) % N ∧ Nat.gcd (b^(F/t.1) % N-1) N = 1 := by
    have h : goodFactor N b F k t = true := (List.all_eq_true.mp hgood) t ht
    unfold goodFactor at h
    rw [decide_eq_true_eq] at h
    simpa [powModAux_eq _ _ _ _ ((Nat.div_le_self F t.1).trans_lt hlen)] using h
  by_contra hn
  let r := N.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  let : NeZero N := ⟨by omega⟩
  let : Fact r.Prime := ⟨hr⟩
  let φ : ZMod N →+* ZMod r := ZMod.castHom (Nat.minFac_dvd N) _
  have castmod (v : ℕ) : ((v % N : ℕ) : ZMod N) = v := by
    rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]
  have hpowN : (b : ZMod N)^F = 1 := by
    rw [← Nat.cast_pow, ← castmod, hb, Nat.cast_one]
  have hpowR : (b : ZMod r)^F = 1 := by simpa using congrArg φ hpowN
  have htestR (q : ℕ) (hq : q.Prime) (hd : q ∣ F) : (b : ZMod r)^(F/q) ≠ 1 := by
    obtain ⟨t, ht, rfl⟩ := prime_in_factor hq fs (fun t ht => (htest t ht).1) hd
    obtain ⟨_, hpos, hcop⟩ := htest t ht
    have hu := (ZMod.isUnit_iff_coprime _ N).2 (show Nat.Coprime _ N from hcop)
    rw [Nat.cast_sub (by omega), castmod, Nat.cast_pow, Nat.cast_one] at hu
    have hu' := hu.map φ
    simpa using (sub_ne_zero.mp (by simpa using hu'.ne_zero) :
      (b : ZMod r)^(F/t.1) ≠ 1)
  have ho := orderOf_eq_of_pow_and_pow_div_prime hF hpowR htestR
  have hb0 : (b : ZMod r) ≠ 0 := by
    intro hz; rw [hz, zero_pow (by omega : F ≠ 0)] at hpowR
    exact zero_ne_one hpowR
  have hd := ZMod.orderOf_dvd_card_sub_one hb0
  rw [ho] at hd
  have hle := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r-1) hd
  have hs := Nat.minFac_sq_le_self (by omega : 0 < N) hn
  have hfr : F+1 ≤ r := by omega
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hfr 2).trans hs)) hbound



set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w1 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 1 p := ⟨2, by unfold OMA.S_oeis_a113576.IsOddPalindromicPrime; decide⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w2 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 2 p := by
  refine ⟨151, prime_of_valid (b := 27) (k := 6) (fs := [(2, 1), (5, 2)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w3 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 3 p := by
  refine ⟨10301, prime_of_valid (b := 2) (k := 14) (fs := [(2, 2), (5, 2), (103, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w4 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 4 p := by
  refine ⟨1008001, prime_of_valid (b := 907251) (k := 14) (fs := [(2, 7), (5, 3)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w5 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 5 p := by
  refine ⟨100161001, prime_of_valid (b := 95860509) (k := 19) (fs := [(2, 3), (5, 3), (3, 2), (31, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w6 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 6 p := by
  refine ⟨10002520001, prime_of_valid (b := 8791629481) (k := 19) (fs := [(2, 6), (5, 4), (11, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w7 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 7 p := by
  refine ⟨1000605060001, prime_of_valid (b := 680243390999) (k := 21) (fs := [(2, 5), (5, 4), (3, 2), (7, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w8 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 8 p := by
  refine ⟨100000323000001, prime_of_valid (b := 43518685958715) (k := 28) (fs := [(2, 6), (5, 6), (3, 2), (29, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w9 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 9 p := by
  refine ⟨10000007070000001, prime_of_valid (b := 4658851694910836) (k := 29) (fs := [(2, 7), (5, 7), (3, 1), (17, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w10 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 10 p := by
  refine ⟨1000000310130000001, prime_of_valid (b := 482027461731048389) (k := 31) (fs := [(2, 7), (5, 7), (3, 2), (19, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w11 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 11 p := by
  refine ⟨100000000212000000001, prime_of_valid (b := 14653664851828959645) (k := 34) (fs := [(2, 11), (5, 9), (3, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w12 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 12 p := by
  refine ⟨10000000001710000000001, prime_of_valid (b := 2613342856470531501606) (k := 38) (fs := [(2, 10), (5, 10), (23, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w13 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 13 p := by
  refine ⟨1000000000016100000000001, prime_of_valid (b := 401698931078764596852028) (k := 51) (fs := [(2, 11), (5, 11), (3, 2), (2467, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w14 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 14 p := by
  refine ⟨100000000000656000000000001, prime_of_valid (b := 79355663364148701598398024) (k := 44) (fs := [(2, 16), (5, 12)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w15 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 15 p := by
  refine ⟨10000000000004740000000000001, prime_of_valid (b := 2683388936508315900413852862) (k := 48) (fs := [(2, 14), (5, 13), (11, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w16 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 16 p := by
  refine ⟨1000000000003752573000000000001, prime_of_valid (b := 541072662338502245480210389852) (k := 58) (fs := [(2, 12), (5, 12), (3, 1), (7, 1), (31, 1), (257, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w17 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 17 p := by
  refine ⟨100000000000000848000000000000001, prime_of_valid (b := 94879187966171737247038634681029) (k := 54) (fs := [(2, 19), (5, 15)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w18 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 18 p := by
  refine ⟨10000000000000023132000000000000001, prime_of_valid (b := 681390494746845771163940270600571) (k := 65) (fs := [(2, 17), (5, 15), (3, 1), (7, 1), (19, 2)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w19 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 19 p := by
  refine ⟨1000000000000000245420000000000000001, prime_of_valid (b := 771618914187900881646923680611727258) (k := 63) (fs := [(2, 17), (5, 16), (3, 2), (37, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w20 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 20 p := by
  refine ⟨100000000000000003242300000000000000001, prime_of_valid (b := 96587258973217211796670675311746561291) (k := 67) (fs := [(2, 17), (5, 17), (3, 1), (13, 1), (23, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w21 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 21 p := by
  refine ⟨10000000000000000168086100000000000000001, prime_of_valid (b := 8350809012964282013592375046968216937271) (k := 68) (fs := [(2, 17), (5, 17), (41, 1), (67, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w22 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 22 p := by
  refine ⟨1000000000000000000496940000000000000000001, prime_of_valid (b := 921729512297012617698427830340727540683608) (k := 72) (fs := [(2, 20), (5, 19), (3, 1), (43, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w23 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 23 p := by
  refine ⟨100000000000000000007525700000000000000000001, prime_of_valid (b := 65792538685279557317028460022149661022096769) (k := 75) (fs := [(2, 20), (5, 20), (3, 2), (37, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w24 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 24 p := by
  refine ⟨10000000000000000000211111200000000000000000001, prime_of_valid (b := 7981817394381749445231050192965392371705449162) (k := 80) (fs := [(2, 23), (5, 20), (31, 1), (47, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w25 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 25 p := by
  refine ⟨1000000000000000000005449445000000000000000000001, prime_of_valid (b := 744375135441768524959376705540242138028155253407) (k := 81) (fs := [(2, 21), (5, 22), (3, 2), (7, 2)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w26 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 26 p := by
  refine ⟨100000000000000000000004999400000000000000000000001, prime_of_valid (b := 56726458822421728203021017045807603789117673389940) (k := 85) (fs := [(2, 24), (5, 23), (3, 2), (17, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w27 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 27 p := by
  refine ⟨10000000000000000000000163336100000000000000000000001, prime_of_valid (b := 2792406681654545121091225679767744796774777823214309) (k := 87) (fs := [(2, 23), (5, 23), (3, 1), (7, 1), (53, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w28 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 28 p := by
  refine ⟨1000000000000000000000000575750000000000000000000000001, prime_of_valid (b := 40290631910312369198158492230751256079927320630526888) (k := 93) (fs := [(2, 25), (5, 27), (3, 1), (11, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w29 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 29 p := by
  refine ⟨100000000000000000000000027191720000000000000000000000001, prime_of_valid (b := 6097164374304799212893382446094497183819511209995086026) (k := 95) (fs := [(2, 27), (5, 25), (3, 1), (17, 1), (19, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w30 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 30 p := by
  refine ⟨10000000000000000000000000276267200000000000000000000000001, prime_of_valid (b := 40830987863988616807781544290621526701889762124292506221) (k := 98) (fs := [(2, 30), (5, 26), (3, 1), (59, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w31 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 31 p := by
  refine ⟨1000000000000000000000000006325236000000000000000000000000001, prime_of_valid (b := 462306194364975890419556649971922009893950836864038499449558) (k := 100) (fs := [(2, 29), (5, 27), (7, 1), (43, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w32 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 32 p := by
  refine ⟨100000000000000000000000000038292830000000000000000000000000001, prime_of_valid (b := 94117815105856327673559474689181584401674648974383763723723226) (k := 104) (fs := [(2, 28), (5, 28), (3, 2), (7, 1), (29, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w33 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 33 p := by
  refine ⟨10000000000000000000000000000025152000000000000000000000000000001, prime_of_valid (b := 3498972102714081719001451444158182958866665086672476776029774645) (k := 110) (fs := [(2, 36), (5, 30), (13, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w34 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 34 p := by
  refine ⟨1000000000000000000000000000003117113000000000000000000000000000001, prime_of_valid (b := 686480810954993088048279567775962364563790199232389129352309036092) (k := 113) (fs := [(2, 30), (5, 30), (3, 2), (7, 1), (11, 2)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w35 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 35 p := by
  refine ⟨100000000000000000000000000000002202200000000000000000000000000000001, prime_of_valid (b := 92187574085355104763614669149311650145889222178314230852448219116057) (k := 120) (fs := [(2, 33), (5, 32), (3, 2), (23, 2)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w36 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 36 p := by
  refine ⟨10000000000000000000000000000000484148400000000000000000000000000000001, prime_of_valid (b := 2543090877794994137689897994344069140177328277112590625132401421664705) (k := 118) (fs := [(2, 34), (5, 32), (11, 1), (71, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w37 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 37 p := by
  refine ⟨1000000000000000000000000000000003131313000000000000000000000000000000001, prime_of_valid (b := 362053627380274506229695950993556354740767119690643544343063510495974775) (k := 123) (fs := [(2, 33), (5, 33), (73, 1), (101, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w38 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 38 p := by
  refine ⟨100000000000000000000000000000000001444100000000000000000000000000000000001, prime_of_valid (b := 88714282508144613248448095826804535956129528973644498976334480192908718748) (k := 129) (fs := [(2, 35), (5, 35), (3, 1), (2239, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w39 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 39 p := by
  refine ⟨10000000000000000000000000000000000146564100000000000000000000000000000000001, prime_of_valid (b := 2642610895530411371257866168146838279141978753606961705712021684298560045797) (k := 129) (fs := [(2, 35), (5, 35), (7, 1), (11, 1), (59, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w40 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 40 p := by
  refine ⟨1000000000000000000000000000000000000046400000000000000000000000000000000000001, prime_of_valid (b := 281971999173352870779774173236576919360637345868519419503844549566349246519989) (k := 131) (fs := [(2, 42), (5, 38)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w41 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 41 p := by
  refine ⟨100000000000000000000000000000000000049909940000000000000000000000000000000000001, prime_of_valid (b := 39401840424210364578642868841207256463645145180246238505990929548996266341081444) (k := 136) (fs := [(2, 38), (5, 37), (3, 4), (37, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w42 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 42 p := by
  refine ⟨10000000000000000000000000000000000000007370000000000000000000000000000000000000001, prime_of_valid (b := 9053884511595386594139969849253325101189704125812861236880258318977282076054330348) (k := 143) (fs := [(2, 40), (5, 40), (3, 2), (83, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w43 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 43 p := by
  refine ⟨1000000000000000000000000000000000000001380831000000000000000000000000000000000000001, prime_of_valid (b := 479209503913282165338467801505142570863021647481759350848237153685160935871922338266) (k := 144) (fs := [(2, 39), (5, 39), (11, 1), (17, 1), (83, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w44 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 44 p := by
  refine ⟨100000000000000000000000000000000000000042050240000000000000000000000000000000000000001, prime_of_valid (b := 24564698604980544534683178654731825131756584280108895537133781791696534953378483534614) (k := 145) (fs := [(2, 45), (5, 40), (3, 4)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w45 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 45 p := by
  refine ⟨10000000000000000000000000000000000000000142024100000000000000000000000000000000000000001, prime_of_valid (b := 440883382099604250037751140505223536078762679690626768320651153228928998238652245645154) (k := 153) (fs := [(2, 41), (5, 41), (3, 1), (89, 1), (277, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w46 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 46 p := by
  refine ⟨1000000000000000000000000000000000000000003483843000000000000000000000000000000000000000001, prime_of_valid (b := 917382101670934865674422253415625896169876773419111165242367650687512790977174432073995634) (k := 153) (fs := [(2, 42), (5, 42), (7, 2), (13, 1), (17, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w47 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 47 p := by
  refine ⟨100000000000000000000000000000000000000000026343620000000000000000000000000000000000000000001, prime_of_valid (b := 4217875965846790636716586624430951385442031935632970757409831730072287007641905450774925269) (k := 156) (fs := [(2, 44), (5, 43), (3, 2), (13, 1), (31, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w48 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 48 p := by
  refine ⟨10000000000000000000000000000000000000000000193139100000000000000000000000000000000000000000001, prime_of_valid (b := 5529883910071118900067873932362247898970454872776455546327578029572381859653490330108912386017) (k := 161) (fs := [(2, 44), (5, 44), (19, 1), (907, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w49 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 49 p := by
  refine ⟨1000000000000000000000000000000000000000000000758570000000000000000000000000000000000000000000001, prime_of_valid (b := 478488654833334178381709820442678034125088439015308614705545225950084496872485021675390856143485) (k := 171) (fs := [(2, 46), (5, 46), (3, 1), (7, 1), (97, 2)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w50 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 50 p := by
  refine ⟨100000000000000000000000000000000000000000000083616380000000000000000000000000000000000000000000001, prime_of_valid (b := 22026671110860340298146212823377810149669093501955774425727353145293537494561106432686622794695334) (k := 170) (fs := [(2, 47), (5, 46), (3, 2), (11, 1), (587, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w51 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 51 p := by
  refine ⟨10000000000000000000000000000000000000000000000114341100000000000000000000000000000000000000000000001, prime_of_valid (b := 5772699192293378983606723166112201345081386638724676678508911678736307989188740320979540742133471126) (k := 167) (fs := [(2, 47), (5, 47), (13, 1), (101, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w52 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 52 p := by
  refine ⟨1000000000000000000000000000000000000000000000005730375000000000000000000000000000000000000000000000001, prime_of_valid (b := 578900519347266428066937746267325679065675435392228654728664173307550946871612895809085084845551143763) (k := 174) (fs := [(2, 48), (5, 51), (103, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w53 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 53 p := by
  refine ⟨100000000000000000000000000000000000000000000000012434210000000000000000000000000000000000000000000000001, prime_of_valid (b := 27397759294149906305024886479536956052517124627798668214397490776991159337733708093897347098211290224437) (k := 180) (fs := [(2, 49), (5, 49), (3, 5), (7, 3)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w54 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 54 p := by
  refine ⟨10000000000000000000000000000000000000000000000001637773610000000000000000000000000000000000000000000000001, prime_of_valid (b := 3318776583465825549558863312728955652119421225053556618471858019314574655824851152444040642844766579971438) (k := 178) (fs := [(2, 49), (5, 49), (3, 1), (71, 1), (107, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w55 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 55 p := by
  refine ⟨1000000000000000000000000000000000000000000000000035247425300000000000000000000000000000000000000000000000001, prime_of_valid (b := 718676192352581848935428247941401606816515927994653196306092977683759113344393338258242950081660440030865781) (k := 180) (fs := [(2, 50), (5, 50), (3, 2), (11, 1), (109, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w56 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 56 p := by
  refine ⟨100000000000000000000000000000000000000000000000000201707102000000000000000000000000000000000000000000000000001, prime_of_valid (b := 95242422709471921399015870888809321660776869426174260438315254905145084983011083337768825343500409694625583421) (k := 188) (fs := [(2, 52), (5, 51), (3, 1), (7, 1), (37, 1), (131, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w57 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 57 p := by
  refine ⟨10000000000000000000000000000000000000000000000000004123332140000000000000000000000000000000000000000000000000001, prime_of_valid (b := 9260823958048629558963494189846815555086690496430744183626661908644786883542892766037268222006185462684757420525) (k := 188) (fs := [(2, 53), (5, 52), (3, 1), (7, 2), (113, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w58 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 58 p := by
  refine ⟨1000000000000000000000000000000000000000000000000000000782870000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 958304614789658465682089164283456991423748254310189369831194155791287735140859246356928024076185143132581575176764) (k := 201) (fs := [(2, 55), (5, 55), (3, 1), (23, 1), (2593, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w59 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 59 p := by
  refine ⟨100000000000000000000000000000000000000000000000000000122898221000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 23431074537471195872780912795069038150640962716576321652081352731901811373986286615462274710375072625564954779996893) (k := 202) (fs := [(2, 54), (5, 54), (3, 2), (7, 1), (13, 1), (3929, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w60 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 60 p := by
  refine ⟨10000000000000000000000000000000000000000000000000000000181418100000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 1172728470183020296241562200030205523048474131170395099480250311853218812745026061213425529349395876525197722942867108) (k := 203) (fs := [(2, 56), (5, 56), (7, 2), (17, 1), (83, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w61 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 61 p := by
  refine ⟨1000000000000000000000000000000000000000000000000064708163812183618074600000000000000000000000000000000000000000000000001, prime_of_valid (b := 762996329278272738606893019117949597467333645199095169331833478866608628145416713307434958189581710187747912670938527767) (k := 203) (fs := [(2, 51), (5, 50), (11, 2), (17, 1), (19, 2), (23, 1), (2459, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w62 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 62 p := by
  refine ⟨100000000000000000000000000000000000000000000000000000000061636160000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 36136267840878259482951010520037949744175811435996725718560516064602880072033085064745272776220765648342937185706854398267) (k := 205) (fs := [(2, 63), (5, 58), (3, 1), (41, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w63 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 63 p := by
  refine ⟨10000000000000000000000000000000000000000000000000000000000011511000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 5796271284718129243559315949391086964272250976001258487717431503024091553927712186594730013156222969298586486443317078106739) (k := 211) (fs := [(2, 60), (5, 60), (7, 1), (373, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w64 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 64 p := by
  refine ⟨1000000000000000000000000000000000000000000000000000000000007202027000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 622425007505055852657335264161431428019487868840016828012970497837717154747807161293012154328551444168900412554460744300418328) (k := 214) (fs := [(2, 60), (5, 60), (3, 1), (47, 1), (127, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w65 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 65 p := by
  refine ⟨100000000000000000000000000000000000000000000000000000000000225626522000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 78369747451051725306116249833827474121513964466277396630954368140957382014376183156878345543560356134970869465539147882064007551) (k := 215) (fs := [(2, 61), (5, 60), (3, 1), (13, 2), (43, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w66 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 66 p := by
  refine ⟨10000000000000000000000000000000000000000000000000000000000000395759300000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 5155489453583284070319077459112516722127279029498614440508408139831798096029485922261733044097106916811158975516226319737088050919) (k := 224) (fs := [(2, 62), (5, 62), (3, 1), (131, 1), (419, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w67 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 67 p := by
  refine ⟨1000000000000000000000000000000000000000000000000000000000000014888884100000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 646918341544606535830677349562686423174780092690054274206147771429005394379481076524334605050725767087254457254593430501360656978459) (k := 224) (fs := [(2, 62), (5, 62), (3, 1), (7, 1), (13, 1), (19, 1), (31, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w68 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 68 p := by
  refine ⟨100000000000000000000000000000000000000000000000000000000000000033050330000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 81041136711085839083735661285225439543184265751717188571830683219481900982641379745486040908202740212664054279980416787462970770705126) (k := 227) (fs := [(2, 64), (5, 64), (3, 3), (769, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w69 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 69 p := by
  refine ⟨10000000000000000000000000000000000000000000000000000000000000001404340410000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 1186512835058083560704720479150047355028170365665359543591800808932649180382760274183945921167353895438017734494552181478182450232014025) (k := 229) (fs := [(2, 64), (5, 64), (7, 1), (73, 1), (137, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w70 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 70 p := by
  refine ⟨1000000000000000000000000000000000000000000000000000000000000000045955595400000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 167854713060068292020290893132804192265608409307415177850976639867266855949328109174982851139429009033976447594979545324631601432126700065) (k := 232) (fs := [(2, 66), (5, 65), (7, 1), (19, 1), (139, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w71 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 71 p := by
  refine ⟨100000000000000000000000000000000000000000000000000000000000000000105515501000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 37163543402228611686263490556600286026059266589427327997922616346293975168878365783178555739310825768151611527155976381983261008878667939859) (k := 243) (fs := [(2, 66), (5, 66), (3, 1), (37, 1), (47, 1), (2207, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w72 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 72 p := by
  refine ⟨10000000000000000000000000000000000000000000000000000000000000000002862526820000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 9274277276411678568278739733232454528655550170778382024419924877248834488794691428425017891553184943731071717642137646617639686986512057898304) (k := 238) (fs := [(2, 68), (5, 67), (3, 1), (11, 1), (13, 1), (37, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w73 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 73 p := by
  refine ⟨1000000000000000000000000000000000000000000000000000000000000000000001047401000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 668094764400192457582271294355606012656778337402752754941748960848635240168445228749250961961604898507142328202811771041205912136592892861920787) (k := 241) (fs := [(2, 69), (5, 69), (3, 2), (17, 1), (19, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w74 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 74 p := by
  refine ⟨100000000000000000000000000000000000000000000000000000000000000000000251898152000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 25155162682982584473185890383518807101480852523941109971167724111545095318599334623802507955372311857761902576179854394556382577048621548738401655) (k := 244) (fs := [(2, 72), (5, 69), (3, 1), (7, 2), (17, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w75 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 75 p := by
  refine ⟨10000000000000000000000000000000000000000000000000000000000000000000000507370500000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 624134561992838259920211565045885516004592660800430240424821939688696329002323391284473586326485076985662358087391586656575547497293506096412636129) (k := 257) (fs := [(2, 71), (5, 72), (149, 1), (1613, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w76 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 76 p := by
  refine ⟨1000000000000000000000000000000000000000000000000000000000000000000000004198914000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 208781069307423422748943296331838913476851910396469376704893431254354681425874426719708837030500847824151184439042722058065352552495373569634651295502) (k := 252) (fs := [(2, 73), (5, 72), (7, 2), (73, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w77 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 77 p := by
  refine ⟨100000000000000000000000000000000000000000000000000000000000000000000000003353300000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 81682411848300848680794742354976035593006624447101120194243900957675406419030475185223701164999541062668148186823667410383232391032053615752312088483335) (k := 255) (fs := [(2, 74), (5, 74), (3, 3), (17, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w78 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 78 p := by
  refine ⟨10000000000000000000000000000000000000000000000000000000000000000000000000248484200000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 2493894070816350198774335098814203924059526072535153919527729025517011378051380772498570089293909871953756657169648781332947981281996434761056360417293802) (k := 259) (fs := [(2, 75), (5, 74), (3, 1), (29, 1), (31, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w79 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 79 p := by
  refine ⟨1000000000000000000000000000000000000000000000000000000000000000000000000002053502000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 945417464622053739856838581089647885133111724472083447823143595693634958582270138641452935567355490362009527645767474583865078628410287263381172310985736680) (k := 265) (fs := [(2, 76), (5, 75), (3, 2), (19, 1), (157, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w80 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 80 p := by
  refine ⟨100000000000000000000000000000000000000000000000000000000000000000000000000158484851000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 48820428670168057174472451395700204981409816830903517072881876336716711279564219988192563157943951524196930527260328420882626025944110981155539148202620651559) (k := 265) (fs := [(2, 75), (5, 75), (3, 3), (31, 1), (53, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w81 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 81 p := by
  refine ⟨10000000000000000000000000000000000000000000000000000000000000000000000000002294249220000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 9554381706913206085347988098971744150506308871617183356141853936675474978323939583421582423127448722211857575872081732453773283971615043006452821375431173012360) (k := 275) (fs := [(2, 77), (5, 76), (7, 1), (13, 1), (23, 1), (1013, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w82 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 82 p := by
  refine ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000284760674820000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 271382047581632166338806649115234268571716823314704926341160987580058360622445682534913270012930955905853679235477799762595420564469798448742259345489527054138285) (k := 270) (fs := [(2, 77), (5, 76), (163, 1), (359, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w83 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 83 p := by
  refine ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000021989120000000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 83356889852183677102200891590976045972781336019687295504801777818605865820641401606295100589386396536820488330748941683344996360544990408766991856556062202158396253) (k := 275) (fs := [(2, 86), (5, 79), (3, 1), (11, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w84 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 84 p := by
  refine ⟨10000000000000000000000000000000000000000000000000000000000000000000000000000000335753300000000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 2887717487549443628325205888610682450078041563825018565044410896523947918782506402426861873403211580129550226759283666276052899827220263639860516970843901590389124731) (k := 282) (fs := [(2, 80), (5, 80), (3, 1), (89, 1), (167, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w85 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 85 p := by
  refine ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000001890981000000000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 863811382560886768545405618705023433256504656091293987194057781952349235510279352524821289810388772085456352048000619236454318010248716001241388386830885275447652568865) (k := 280) (fs := [(2, 81), (5, 81), (7, 1), (13, 2)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w86 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 86 p := by
  refine ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000455979554000000000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 39311445912882265136860940126730134638472699137684822694726081948808492953758035874661205541288218821891294288794064885333946287054603811236213247059277820207136288557386) (k := 284) (fs := [(2, 82), (5, 81), (3, 2), (7, 2), (19, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w87 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 87 p := by
  refine ⟨10000000000000000000000000000000000000000000000000000000000000000000000000000000000166966100000000000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 9852513894143191987964639060305511312588695914881019822928755658067503903421022662835055347538840370361314311245036441113449929815813367278575271943757462187078375442881259) (k := 287) (fs := [(2, 83), (5, 83), (3, 4), (19, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w88 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 88 p := by
  refine ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000000004525254000000000000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 553136410180923051000698754460061104409663840471690420788944523292313106803666280458586675087404592271380149625410247660930807534580902024278614146646018969967791145123105151) (k := 296) (fs := [(2, 85), (5, 84), (7, 1), (29, 1), (233, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w89 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 89 p := by
  refine ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000485727584000000000000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 81325186456390155005524993954058722001534616452148943013652797552138033404080538013668558525374099191292884782490163006000242850513226285505505622830717823471949507493225756066) (k := 296) (fs := [(2, 89), (5, 84), (3, 1), (13, 1), (59, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w90 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 90 p := by
  refine ⟨10000000000000000000000000000000000000000000000000000000000000000000000000000000000003226462230000000000000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 817136239338749089838016356886463746002787910504737257812249181394389272322956317059989381926004480255256474944297211898426218017260388123021883073866161761642087672212933677590) (k := 297) (fs := [(2, 85), (5, 85), (83, 1), (179, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w91 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 91 p := by
  refine ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000000000016028206100000000000000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 4410029816600741797163087466872837414762423382473573506400573574422369973045856048041462171840156697272265863977457765775591773067524700938829911826012026083874845669532232528328) (k := 302) (fs := [(2, 86), (5, 86), (3, 3), (17, 1), (113, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w92 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 92 p := by
  refine ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000084626480000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 36728417409145683218989550516750675782710789560230130709407477886313863526564476617932472441513911188431654801178062162516772541618284146886043349340048969841803366850573682599996035) (k := 303) (fs := [(2, 91), (5, 88), (3, 1), (61, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w93 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 93 p := by
  refine ⟨10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000775957700000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 8464075720675755391253994925179187799355246965712558585056155243859869165140554793507731769327032099411628661505082375138073738798240809571649181986215276873237386995826908181011247296) (k := 306) (fs := [(2, 89), (5, 89), (3, 1), (11, 1), (37, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w94 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 94 p := by
  refine ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003362633000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 116193698230843568734265881062788052600800424470939135210462008347610589990919950787599799237365348768328035817996644536554437361066824244197437678107300022396325983222368941261542710891) (k := 312) (fs := [(2, 90), (5, 90), (3, 3), (11, 1), (17, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w95 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 95 p := by
  refine ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000196525691000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 54495415732395307000617661991202877035152767959264659328332766598506464063932876279491488529004899137453213157935721385609323098167691988042601592831264993093958499539168514702181384966770) (k := 315) (fs := [(2, 90), (5, 90), (3, 4), (7, 2), (11, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w96 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 96 p := by
  refine ⟨10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007187778170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 6032199523941225921266947823042758210190489173159958927436463010885835287765232733718554193025102659900538839127076288733880133217601752296689467974973932942837749964774424952373587806557798) (k := 319) (fs := [(2, 91), (5, 91), (3, 2), (47, 1), (191, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w97 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 97 p := by
  refine ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001565651000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 377069655530739234232181117044705551993389421554960884927654347951467029177517055086643713391270366486859228142393587881898238094045775706744055850609916122887937118330974920857338577618524370) (k := 325) (fs := [(2, 93), (5, 93), (3, 1), (83, 1), (193, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w98 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 98 p := by
  refine ⟨100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040747040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 69641879438341780319183927811101900801861047589339512258783362397219131878063938763133669601585271822357185522266316423522380644582131600345812623857641937608222693793084196001910425173910263740) (k := 324) (fs := [(2, 98), (5, 94), (3, 2), (13, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w99 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 99 p := by
  refine ⟨10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004190409140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 9194891733665566236383611676768051631931380428117273134736303286965565401940105031794089620719570354406830145657537197627591936885671175345082125580215595724271631568307323325599678655345638868440) (k := 330) (fs := [(2, 95), (5, 94), (3, 1), (107, 1), (197, 1)]) (by decide), ?_⟩
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem w100 : ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime 100 p := by
  refine ⟨1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044665664400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, prime_of_valid (b := 638934691897394573374502374758569416030480084231860641425069193155874184920328290571751503741259587263001528155894902166568358781413501852099807658575442976749128057221494174142708342583543385001483) (k := 334) (fs := [(2, 97), (5, 95), (199, 1), (227, 1)]) (by decide), ?_⟩
  decide

end PalindromeCert

theorem OMA.solution : OMA.R_oeis_a113576_R1.H1 := by
  intro n hn hn100
  interval_cases n
  · exact PalindromeCert.w1
  · exact PalindromeCert.w2
  · exact PalindromeCert.w3
  · exact PalindromeCert.w4
  · exact PalindromeCert.w5
  · exact PalindromeCert.w6
  · exact PalindromeCert.w7
  · exact PalindromeCert.w8
  · exact PalindromeCert.w9
  · exact PalindromeCert.w10
  · exact PalindromeCert.w11
  · exact PalindromeCert.w12
  · exact PalindromeCert.w13
  · exact PalindromeCert.w14
  · exact PalindromeCert.w15
  · exact PalindromeCert.w16
  · exact PalindromeCert.w17
  · exact PalindromeCert.w18
  · exact PalindromeCert.w19
  · exact PalindromeCert.w20
  · exact PalindromeCert.w21
  · exact PalindromeCert.w22
  · exact PalindromeCert.w23
  · exact PalindromeCert.w24
  · exact PalindromeCert.w25
  · exact PalindromeCert.w26
  · exact PalindromeCert.w27
  · exact PalindromeCert.w28
  · exact PalindromeCert.w29
  · exact PalindromeCert.w30
  · exact PalindromeCert.w31
  · exact PalindromeCert.w32
  · exact PalindromeCert.w33
  · exact PalindromeCert.w34
  · exact PalindromeCert.w35
  · exact PalindromeCert.w36
  · exact PalindromeCert.w37
  · exact PalindromeCert.w38
  · exact PalindromeCert.w39
  · exact PalindromeCert.w40
  · exact PalindromeCert.w41
  · exact PalindromeCert.w42
  · exact PalindromeCert.w43
  · exact PalindromeCert.w44
  · exact PalindromeCert.w45
  · exact PalindromeCert.w46
  · exact PalindromeCert.w47
  · exact PalindromeCert.w48
  · exact PalindromeCert.w49
  · exact PalindromeCert.w50
  · exact PalindromeCert.w51
  · exact PalindromeCert.w52
  · exact PalindromeCert.w53
  · exact PalindromeCert.w54
  · exact PalindromeCert.w55
  · exact PalindromeCert.w56
  · exact PalindromeCert.w57
  · exact PalindromeCert.w58
  · exact PalindromeCert.w59
  · exact PalindromeCert.w60
  · exact PalindromeCert.w61
  · exact PalindromeCert.w62
  · exact PalindromeCert.w63
  · exact PalindromeCert.w64
  · exact PalindromeCert.w65
  · exact PalindromeCert.w66
  · exact PalindromeCert.w67
  · exact PalindromeCert.w68
  · exact PalindromeCert.w69
  · exact PalindromeCert.w70
  · exact PalindromeCert.w71
  · exact PalindromeCert.w72
  · exact PalindromeCert.w73
  · exact PalindromeCert.w74
  · exact PalindromeCert.w75
  · exact PalindromeCert.w76
  · exact PalindromeCert.w77
  · exact PalindromeCert.w78
  · exact PalindromeCert.w79
  · exact PalindromeCert.w80
  · exact PalindromeCert.w81
  · exact PalindromeCert.w82
  · exact PalindromeCert.w83
  · exact PalindromeCert.w84
  · exact PalindromeCert.w85
  · exact PalindromeCert.w86
  · exact PalindromeCert.w87
  · exact PalindromeCert.w88
  · exact PalindromeCert.w89
  · exact PalindromeCert.w90
  · exact PalindromeCert.w91
  · exact PalindromeCert.w92
  · exact PalindromeCert.w93
  · exact PalindromeCert.w94
  · exact PalindromeCert.w95
  · exact PalindromeCert.w96
  · exact PalindromeCert.w97
  · exact PalindromeCert.w98
  · exact PalindromeCert.w99
  · exact PalindromeCert.w100
