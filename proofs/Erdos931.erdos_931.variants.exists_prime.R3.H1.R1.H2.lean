import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R3_H1_R1

/-!
# Erdős problem 931: crossing the doubled first base

For each first base below 100000, the finite certificate bounds the first block
by a prime and checks whether equality of prime supports is possible. The 16 bases
that survive the initial divisibility tests are handled by explicit intervals
of first-block lengths with a missing prime on one side.

Credit: @shayan621993. Independent verification of the sieve and its 16 surviving
bases by @ordinarybob, desk note #2435722.
-/

namespace Erdos931Far

open Finset

/-- Structural trial division to √n for checking primes in the finite tables. -/
def checkDivisors (n : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 => decide (n % (count + 2) ≠ 0) && checkDivisors n count

theorem checkDivisors_sound {n count : ℕ} (h : checkDivisors n count = true) :
    ∀ d : ℕ, 2 ≤ d → d ≤ count + 1 → ¬ d ∣ n := by
  induction count with
  | zero => intro d hd hu; omega
  | succ count ih =>
    simp only [checkDivisors, Bool.and_eq_true, decide_eq_true_eq] at h
    intro d hd hu
    by_cases same : d = count + 2
    · subst d
      exact fun dvd => h.1 (Nat.dvd_iff_mod_eq_zero.mp dvd)
    · exact ih h.2 d hd (by omega)

def fastPrime (n : ℕ) : Bool := decide (2 ≤ n) && checkDivisors n (n.sqrt - 1)

theorem fastPrime_sound {n : ℕ} (h : fastPrime n = true) : n.Prime := by
  simp only [fastPrime, Bool.and_eq_true, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hl hu
  exact checkDivisors_sound h.2 d hl (by omega)

def anyPrimeFactor (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, n =>
    if n ≤ 1 then false else
      let p := n.minFac
      test p || anyPrimeFactor test fuel (n / p)

theorem anyPrimeFactor_sound {test : ℕ → Bool} {fuel n : ℕ}
    (h : anyPrimeFactor test fuel n = true) : ∃ p, p.Prime ∧ p ∣ n ∧ test p = true := by
  induction fuel generalizing n with
  | zero => simp [anyPrimeFactor] at h
  | succ fuel ih =>
    rw [anyPrimeFactor] at h
    split at h
    · contradiction
    rename_i hn
    dsimp only at h
    have hdiv : n.minFac ∣ n := n.minFac_dvd
    simp only [Bool.or_eq_true] at h
    rcases h with hp | rest
    · exact ⟨n.minFac, Nat.minFac_prime (by omega), hdiv, hp⟩
    · obtain ⟨p, pp, dp, pt⟩ := ih rest
      have eq : n / n.minFac * n.minFac = n := Nat.div_mul_cancel hdiv
      exact ⟨p, pp, (dvd_mul_of_dvd_left dp _).trans (dvd_of_eq eq), pt⟩

theorem no_multiple_between {lo hi x p : ℕ} (hdiv : lo / p = hi / p)
    (hl : lo < x) (hh : x ≤ hi) (hp : p.Prime) (hd : p ∣ x) : False := by
  obtain ⟨t, ht⟩ := hd
  have h : t ≤ hi / p := by
    have le := Nat.div_le_div_right (c := p) hh
    rwa [ht, Nat.mul_div_cancel_left t hp.pos] at le
  have ht' : t * p ≤ lo := by
    apply le_trans (Nat.mul_le_mul_right p (h.trans_eq hdiv.symm))
    exact Nat.div_mul_le_self lo p
  rw [mul_comm] at ht'
  omega

def missingRight (n k : ℕ) : Bool :=
  let test := fun p => decide (n ≤ p ∨ n / p = (n + k) / p)
  anyPrimeFactor test 20 (2 * n) || anyPrimeFactor test 20 (2 * n + 1)

theorem missingRight_sound {n k : ℕ} (h : missingRight n k = true) :
    ∃ p, p.Prime ∧ (p ∣ 2 * n ∨ p ∣ 2 * n + 1) ∧
      (n ≤ p ∨ n / p = (n + k) / p) := by
  simp only [missingRight, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨p, pp, dp, test⟩ := anyPrimeFactor_sound h
    exact ⟨p, pp, Or.inl dp, of_decide_eq_true test⟩
  · obtain ⟨p, pp, dp, test⟩ := anyPrimeFactor_sound h
    exact ⟨p, pp, Or.inr dp, of_decide_eq_true test⟩

theorem mem_block_support {p n k : ℕ} (hp : p.Prime) :
    p ∈ (∏ i ∈ Icc 1 k, (n + i)).primeFactors ↔ (∃ i ∈ Icc 1 k, p ∣ n + i) := by
  have hz : (∏ i ∈ Icc 1 k, (n + i)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    have := (mem_Icc.mp hi).1
    omega
  rw [Nat.mem_primeFactors, and_iff_right hp, and_iff_left hz]
  exact Prime.dvd_finsetProd_iff hp.prime _

theorem right_check_excludes {n b k l K : ℕ}
    (kn : k ≤ K) (start : b < 2 * n)
    (cross : 2 * n < b + l)
    (rightSmall : ∀ j ∈ Icc 1 l, ∀ p : ℕ, p.Prime → p ∣ b + j → p < n)
    (hc : ∃ p, p.Prime ∧ (p ∣ 2 * n ∨ p ∣ 2 * n + 1) ∧
      (n ≤ p ∨ n / p = (n + K) / p)) :
    (∏ i ∈ Icc 1 k, (n + i)).primeFactors ≠ (∏ j ∈ Icc 1 l, (b + j)).primeFactors := by
  intro eq
  obtain ⟨p, hp, hd, hwhy⟩ := hc
  obtain ⟨j, hj, hjp⟩ : ∃ j ∈ Icc 1 l, p ∣ b + j := by
    rcases hd with hd | hd
    · exact ⟨2 * n - b, mem_Icc.mpr ⟨by omega, by omega⟩,
        by rwa [show b + (2 * n - b) = 2 * n by omega]⟩
    · exact ⟨2 * n + 1 - b, mem_Icc.mpr ⟨by omega, by omega⟩,
        by rwa [show b + (2 * n + 1 - b) = 2 * n + 1 by omega]⟩
  rcases hwhy with big | absent
  · exact (Nat.not_lt_of_ge big) (rightSmall j hj p hp hjp)
  · have mem := (mem_block_support hp).mpr ⟨j, hj, hjp⟩
    rw [← eq] at mem
    obtain ⟨i, hi, dip⟩ := (mem_block_support hp).mp mem
    obtain ⟨il, ih⟩ := mem_Icc.mp hi
    exact no_multiple_between absent (by omega) (by omega) hp dip

theorem left_check_excludes {n b k l K : ℕ}
    (bound : k ≤ K) (hkn : k < n) (hle : l ≤ k) (start : b < 2 * n) (cross : 2 * n < b + l)
    (hc : ∃ i p, 1 ≤ i ∧ i ≤ k ∧ p.Prime ∧ p ∣ n + i ∧
      (2 * n - K + 1) / p = (2 * n + K - 1) / p) :
    (∏ i ∈ Icc 1 k, (n + i)).primeFactors ≠ (∏ j ∈ Icc 1 l, (b + j)).primeFactors := by
  intro eq
  obtain ⟨i, p, il, iu, hp, hd, absent⟩ := hc
  have mem := (mem_block_support hp).mpr ⟨i, mem_Icc.mpr ⟨il, iu⟩, hd⟩
  rw [eq] at mem
  obtain ⟨j, hj, hjp⟩ := (mem_block_support hp).mp mem
  obtain ⟨jl, ju⟩ := mem_Icc.mp hj
  exact no_multiple_between absent (by omega) (by omega) hp hjp

theorem dvd_primorial_power {x cap : ℕ} (hx : 0 < x) (bound : x < 2 ^ 18)
    (h : ∀ p, p.Prime → p ∣ x → p ≤ cap) : x ∣ primorial cap ^ 18 := by
  apply (Nat.factorization_le_iff_dvd hx.ne' (pow_ne_zero _ (primorial_ne_zero cap))).mp
  intro p
  by_cases hp : x.factorization p = 0
  · simp [hp]
  have hpPrime : p.Prime := by
    by_contra nop
    exact hp (Nat.factorization_eq_zero_of_not_prime x nop)
  have pd := Nat.dvd_of_factorization_pos hp
  have powerDvd : p ^ x.factorization p ∣ x :=
    (hpPrime.pow_dvd_iff_le_factorization hx.ne').mpr le_rfl
  have expBound : x.factorization p ≤ 18 := by
    by_contra! tooBig
    have top : (2 : ℕ) ^ 18 ≤ p ^ x.factorization p := calc
      (2 : ℕ) ^ 18 ≤ p ^ 18 := Nat.pow_le_pow_left hpPrime.two_le _
      _ ≤ p ^ x.factorization p := Nat.pow_le_pow_right hpPrime.pos (by omega)
    exact (not_lt_of_ge (top.trans (Nat.le_of_dvd hx powerDvd))) bound
  have count := hpPrime.factorization_pos_of_dvd (primorial_ne_zero cap)
    (hpPrime.dvd_primorial_iff.mpr (h p hpPrime pd))
  rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
  exact expBound.trans (by omega)

theorem support_forces_smooth {n b k l : ℕ} (hn : 4 ≤ n) (hnTop : n < 100000)
    (hk : k ≤ 72) (start : b < 2 * n) (cross : 2 * n < b + l)
    (eq : (∏ i ∈ Icc 1 k, (n + i)).primeFactors = (∏ j ∈ Icc 1 l, (b + j)).primeFactors) :
    n ∣ primorial 72 ^ 18 ∧ 2 * n + 1 ∣ primorial 143 ^ 18 := by
  have leftHit {p : ℕ} (hp : p.Prime) {x : ℕ} (hl : b < x) (hh : x ≤ b + l) (hd : p ∣ x) :
      ∃ i, 1 ≤ i ∧ i ≤ k ∧ p ∣ n + i := by
    have hj : x - b ∈ Icc 1 l := mem_Icc.mpr ⟨by omega, by omega⟩
    have hd' : p ∣ b + (x - b) := by rwa [Nat.add_sub_of_le hl.le]
    have seen := (mem_block_support hp).mpr ⟨x - b, hj, hd'⟩
    rw [← eq] at seen
    obtain ⟨i, hi, hp'⟩ := (mem_block_support hp).mp seen
    exact ⟨i, (mem_Icc.mp hi).1, (mem_Icc.mp hi).2, hp'⟩
  constructor
  · apply dvd_primorial_power (by omega) (by omega)
    intro p hp hd
    have hd' : p ∣ 2 * n := dvd_mul_of_dvd_right hd 2
    obtain ⟨i, ilo, ihi, hp'⟩ := leftHit hp start (by omega) hd'
    have hi : p ∣ i := by simpa using Nat.dvd_sub hp' hd
    exact (Nat.le_of_dvd (by omega) hi).trans (ihi.trans hk)
  · apply dvd_primorial_power (by omega) (by omega)
    intro p hp hd
    obtain ⟨i, ilo, ihi, hp'⟩ := leftHit hp (by omega) (by omega) hd
    have rem : p ∣ 2 * i - 1 := by
      have twice : p ∣ 2 * (n + i) := dvd_mul_of_dvd_right hp' 2
      simpa only [show 2 * (n + i) - (2 * n + 1) = 2 * i - 1 by omega] using Nat.dvd_sub twice hd
    have le := Nat.le_of_dvd (by omega) rem
    omega

def exceptional : List (ℕ × ℕ) :=
  [(24, 29), (864, 877), (1512, 1523), (2187, 2203), (2312, 2333), (3146, 3163),
    (4312, 4327), (5120, 5147), (5750, 5779), (12012, 12037), (34983, 35023),
    (35937, 35951), (40656, 40693), (41310, 41333), (59290, 59333), (68172, 68207)]

abbrev Witness := ℕ × ℕ × ℕ

def witnessOK (n : ℕ) (w : Witness) : Bool :=
  let (i, p, upper) := w
  fastPrime p &&
  if i = 0 then
    decide ((p ∣ 2 * n ∨ p ∣ 2 * n + 1) ∧ (n ≤ p ∨ n / p = (n + upper) / p))
  else
    decide (1 ≤ i ∧ p ∣ n + i ∧
      (2 * n - upper + 1) / p = (2 * n + upper - 1) / p)

def witnessTable : List (ℕ × List Witness) := [
    (24, [(2, 13, 4)]),
    (864, [(0, 19, 9), (6, 29, 12)]),
    (1512, [(0, 7, 6), (6, 23, 10)]),
    (2187, [(3, 73, 6), (7, 1097, 14), (9, 61, 15)]),
    (2312, [(0, 37, 18), (10, 43, 20)]),
    (3146, [(0, 31, 15), (11, 41, 16)]),
    (4312, [(0, 23, 11), (12, 47, 14)]),
    (5120, [(0, 19, 9), (9, 223, 18), (13, 59, 26)]),
    (5750, [(0, 53, 26), (17, 73, 28)]),
    (12012, [(0, 31, 15), (16, 97, 24)]),
    (34983, [(0, 61, 30), (28, 157, 39)]),
    (35937, [(0, 23, 11), (11, 43, 13)]),
    (40656, [(0, 61, 30), (29, 103, 36)]),
    (41310, [(0, 37, 18), (12, 71, 22)]),
    (59290, [(0, 47, 23), (21, 229, 42)]),
    (68172, [(0, 67, 33), (19, 97, 34)])
  ]

def explicitWitnesses (n : ℕ) : List Witness :=
  ((witnessTable.find? (fun w => w.1 == n)).map Prod.snd).getD []

def doubleCheck (n q : ℕ) : Bool :=
  (decide (n < q) && fastPrime q) &&
    (explicitWitnesses n).all (witnessOK n) &&
    (List.range (q - n)).all (fun k =>
      decide (k < 3) || (explicitWitnesses n).any (fun w => decide (w.1 ≤ k ∧ k ≤ w.2.2)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem exceptional_checked : exceptional.all (fun w => doubleCheck w.1 w.2) = true := by
  decide +kernel

theorem exceptional_sound {n : ℕ} (h : n ∈ exceptional.map Prod.fst) :
    ∃ q, n < q ∧ q.Prime ∧ ∀ k, 3 ≤ k → n + k < q →
      ∃ upper, k ≤ upper ∧
        ((∃ p, p.Prime ∧ (p ∣ 2 * n ∨ p ∣ 2 * n + 1) ∧
          (n ≤ p ∨ n / p = (n + upper) / p)) ∨
        (∃ i p, 1 ≤ i ∧ i ≤ k ∧ p.Prime ∧ p ∣ n + i ∧
          (2 * n - upper + 1) / p = (2 * n + upper - 1) / p)) := by
  obtain ⟨⟨n', q⟩, hmem, heq⟩ := List.mem_map.mp h
  change n' = n at heq
  subst n'
  have hd : doubleCheck n q = true := List.all_eq_true.mp exceptional_checked _ hmem
  simp only [doubleCheck, Bool.and_eq_true, decide_eq_true_eq] at hd
  refine ⟨q, hd.1.1.1, fastPrime_sound hd.1.1.2, ?_⟩
  intro k hk hq
  have hc := List.all_eq_true.mp hd.2 k (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with hs | hw
  · omega
  · obtain ⟨⟨i, p, upper⟩, hwi, hcond⟩ := List.any_eq_true.mp hw
    obtain ⟨hi, hu⟩ := of_decide_eq_true hcond
    have good := List.all_eq_true.mp hd.1.2 _ hwi
    refine ⟨upper, hu, ?_⟩
    simp only [witnessOK, Bool.and_eq_true] at good
    have info := good.2
    split at info
    · exact Or.inl ⟨p, fastPrime_sound good.1, of_decide_eq_true info⟩
    · obtain ⟨hi₀, dp, he⟩ := of_decide_eq_true info
      exact Or.inr ⟨i, p, hi₀, hi, fastPrime_sound good.1, dp, he⟩

/-- The literals let the checker reuse the same fully reduced powers at every base. -/
def lowSaturation : ℕ := 27452796869188920559252046948553519404948502134178550864694744741844185914708009378568754691013414111247421107425389573161551272697389439211995718435998804476608461480689969308779480365539654750635732272960727477102953347717253861885899624495271953510247309118989897124036160366467088288794095211069816167665057029367083156553707177729363875043270926583668309678637207962133381748277701359273867261516412337587403215798145636241474820037558106153784332588794083081000000000000000000

def highSaturation : ℕ := 1026694771434545007235826044723825750984309634585921336918308406906594588671619657689447639748176415943091289054976411214928641582816245976010195045256881541287689899262304741360049064242708306709809873199268462467184087827719279657450360326197353498726846057478619572037539268658018469274771181179417583160763530735491562444456389754751622787548495042150679637808993315113909675639420433183148955348357481282653564879182912196739834343579463042475482236875056900157927286033461683733912574159800295917567362961723896708469627898019964206476284676239668035910820960290855715064234738125616212776407818047082280931126070411564502200849403017207162300093511316799322703207297432744656783572695104161810686099863187895907385994920133444385504715109458793147742658651481693737982271138921409457361203974776773840421510449139177888765844421826215069965476805455394733380988154281993608860665380450334417421020628462206121374286443332997890454512268356168219117680981994659847721000000000000000000

theorem lowSaturation_eq : lowSaturation = primorial 72 ^ 18 := by decide +kernel

theorem highSaturation_eq : highSaturation = primorial 143 ^ 18 := by decide +kernel

def smoothBad (n : ℕ) : Bool :=
  decide (¬ (n ∣ lowSaturation ∧ 2 * n + 1 ∣ highSaturation))

abbrev Band := ℕ × List (ℕ × ℕ)

def refinedPrime (n fallback : ℕ) (hints : List (ℕ × ℕ)) : ℕ :=
  ((hints.find? (fun pair => pair.1 == n)).map Prod.snd).getD fallback

def baseCheck (n fallback : ℕ) (hints : List (ℕ × ℕ)) : Bool :=
  if smoothBad n then true else
    let q := refinedPrime n fallback hints
    (decide (n < q ∧ q ≤ fallback) && fastPrime q) &&
      ((decide (q ≤ n + 3) || missingRight n (q - n - 1)) || (exceptional.map Prod.fst).contains n)

def checkBand (start : ℕ) : List Band → Bool
  | [] => true
  | (gap, hints) :: rest =>
    let q := start + gap
    (decide (gap ≤ 72) && fastPrime q) &&
      (List.range gap).all (fun i => baseCheck (start + i) q hints) &&
      checkBand q rest

def Covered (start finish : ℕ) : Prop :=
  ∀ n, start ≤ n → n < finish →
    ∃ q, n < q ∧ q ≤ n + 72 ∧ q.Prime ∧
      (((q ≤ n + 3 ∨ smoothBad n = true) ∨ missingRight n (q - n - 1) = true) ∨
        n ∈ exceptional.map Prod.fst)

theorem Covered.append {a b c : ℕ} (lo : Covered a b) (hi : Covered b c) : Covered a c := by
  intro n ha hc
  by_cases h : n < b
  · exact lo n ha h
  · exact hi n (by omega) hc

theorem checkBand_sound {start : ℕ} {gaps : List Band}
    (h : checkBand start gaps = true) : Covered start (start + (gaps.map Prod.fst).sum) := by
  induction gaps generalizing start with
  | nil =>
    intro n hn hn'
    have hn'' : n < start := by simpa using hn'
    omega
  | cons g gaps ih =>
    obtain ⟨gap, hints⟩ := g
    simp only [checkBand, Bool.and_eq_true, decide_eq_true_eq] at h
    apply Covered.append (b := start + gap)
    · intro n hn hq
      have hh : n - start ∈ List.range gap := List.mem_range.mpr (by omega)
      have hd := List.all_eq_true.mp h.1.2 _ hh
      rw [Nat.add_sub_of_le hn] at hd
      have hfar : start + gap ≤ n + 72 := by have := h.1.1.1; omega
      unfold baseCheck at hd
      split at hd
      · rename_i rough
        exact ⟨start + gap, hq, hfar, fastPrime_sound h.1.1.2,
          Or.inl (Or.inl (Or.inr rough))⟩
      · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hd
        obtain ⟨⟨⟨hn', hq'⟩, hp'⟩, h'⟩ := hd
        refine ⟨refinedPrime n (start + gap) hints, hn', hq'.trans hfar, fastPrime_sound hp', ?_⟩
        rcases h' with (hsmall | hmiss) | hspecial
        · exact Or.inl (Or.inl (Or.inl hsmall))
        · exact Or.inl (Or.inr hmiss)
        · exact Or.inr hspecial
    · simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using ih h.2

theorem in_window_of_prime {n k q : ℕ} (h : n < q) (hp : q.Prime)
    (leftSmall : ∀ i ∈ Icc 1 k, ∀ p : ℕ, p.Prime → p ∣ n + i → p < n) : n + k < q := by
  by_contra! hge
  have hi : q - n ∈ Icc 1 k := mem_Icc.mpr ⟨by omega, by omega⟩
  have hd : q ∣ n + (q - n) := by rw [Nat.add_sub_of_le h.le]
  exact (Nat.not_lt_of_ge h.le) (leftSmall _ hi q hp hd)

end Erdos931Far

namespace Erdos931Far

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers4 : Covered 4 563 := by
  have data : checkBand 4
      [(69, [(4, 5), (5, 7), (6, 7), (7, 11), (8, 11), (9, 11), (10, 11), (11, 13), (12, 13), (13, 17), (14, 17), (15, 17), (16, 17), (17, 19), (18, 19), (19, 23), (20, 23), (21, 23), (22, 23), (23, 29), (24, 29), (25, 29), (26, 29), (27, 29), (28, 29), (29, 31), (30, 31), (31, 37), (32, 37), (33, 37), (34, 37), (35, 37), (36, 37), (37, 41), (38, 41), (39, 41), (40, 41), (41, 43), (42, 43), (43, 47), (44, 47), (45, 47), (46, 47), (47, 53), (48, 53), (49, 53), (50, 53), (51, 53), (52, 53), (53, 59), (54, 59), (55, 59), (56, 59), (57, 59), (58, 59), (59, 61), (60, 61), (61, 67), (62, 67), (63, 67), (64, 67), (65, 67), (66, 67), (67, 71), (68, 71), (69, 71), (70, 71), (71, 73), (72, 73)]), (66, [(76, 79), (77, 79), (80, 83), (82, 83), (84, 89), (85, 89), (87, 89), (88, 89), (91, 97), (92, 97), (93, 97), (94, 97), (100, 101), (102, 103), (104, 107), (106, 107), (108, 109), (110, 113), (112, 113), (115, 127), (117, 127), (118, 127), (121, 127), (122, 127), (123, 127), (124, 127), (126, 127), (129, 131), (130, 131), (132, 137), (133, 137), (136, 137)]), (72, [(142, 149), (143, 149), (144, 149), (145, 149), (147, 149), (148, 149), (150, 151), (152, 157), (154, 157), (159, 163), (160, 163), (161, 163), (162, 163), (164, 167), (169, 173), (170, 173), (171, 173), (172, 173), (175, 179), (177, 179), (180, 181), (182, 191), (184, 191), (185, 191), (187, 191), (188, 191), (190, 191), (192, 193), (195, 197), (196, 197), (201, 211), (203, 211), (205, 211), (207, 211), (208, 211)]),
      (72, [(212, 223), (213, 223), (217, 223), (220, 223), (222, 223), (225, 227), (232, 233), (234, 239), (236, 239), (238, 239), (240, 241), (242, 251), (246, 251), (247, 251), (248, 251), (252, 257), (253, 257), (255, 257), (256, 257), (258, 263), (264, 269), (265, 269), (266, 269), (272, 277), (275, 277), (276, 277), (279, 281), (280, 281), (282, 283)]), (70, [(287, 293), (290, 293), (294, 307), (297, 307), (301, 307), (304, 307), (305, 307), (310, 311), (312, 313), (318, 331), (319, 331), (322, 331), (324, 331), (325, 331), (328, 331), (333, 337), (335, 337), (342, 347), (344, 347), (348, 349), (351, 353), (352, 353)]), (68, [(355, 359), (357, 359), (360, 367), (364, 367), (368, 373), (370, 373), (374, 379), (387, 389), (390, 397), (391, 397), (396, 397), (399, 401), (400, 401), (402, 409), (408, 409), (416, 419), (418, 419), (420, 421)]),
      (70, [(423, 431), (425, 431), (427, 431), (430, 431), (434, 439), (435, 439), (437, 439), (442, 443), (444, 449), (448, 449), (450, 457), (451, 457), (456, 457), (462, 463), (465, 467), (472, 479), (480, 487), (481, 487), (484, 487), (486, 487), (490, 491)]), (72, [(493, 499), (494, 499), (500, 503), (507, 509), (512, 521), (513, 521), (517, 521), (518, 521), (522, 523), (532, 541), (533, 541), (536, 541), (539, 541), (540, 541), (544, 547), (552, 557), (555, 557), (560, 563)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers563 : Covered 563 1123 := by
  have data : checkBand 563
      [(68, [(578, 587), (580, 587), (588, 593), (589, 593), (592, 593), (594, 599), (598, 599), (603, 607), (609, 613), (610, 613), (612, 613), (616, 617), (620, 631), (621, 631), (625, 631), (630, 631)]), (70, [(636, 641), (637, 641), (640, 641), (656, 659), (665, 673), (666, 673), (667, 673), (671, 673), (676, 677), (682, 683), (684, 691), (688, 691), (693, 701), (697, 701)]), (72, [(703, 709), (705, 709), (708, 709), (710, 719), (715, 719), (720, 727), (722, 727), (728, 733), (731, 733), (737, 739), (742, 743), (750, 751), (752, 757), (756, 757), (759, 761), (760, 761), (768, 769), (770, 773)]),
      (66, [(775, 787), (793, 797), (795, 797), (799, 809), (812, 821), (816, 821), (817, 821), (825, 827), (826, 827), (832, 839), (837, 839)]), (72, [(840, 853), (841, 853), (845, 853), (847, 853), (850, 853), (851, 853), (852, 853), (855, 857), (858, 859), (864, 877), (871, 877), (874, 877), (875, 877), (884, 887), (885, 887), (902, 907), (903, 907)]), (72, [(912, 919), (924, 929), (931, 937), (940, 941), (943, 947), (945, 947), (952, 953), (954, 967), (960, 967), (962, 967), (976, 977), (980, 983)]),
      (68, [(987, 991), (994, 997), (1000, 1009), (1007, 1009), (1012, 1013), (1023, 1031), (1029, 1031), (1032, 1033), (1035, 1039), (1037, 1039), (1045, 1049)]), (72, [(1053, 1061), (1054, 1061), (1058, 1061), (1060, 1061), (1062, 1063), (1066, 1069), (1072, 1087), (1073, 1087), (1081, 1087), (1092, 1093), (1098, 1103), (1100, 1103), (1102, 1103), (1104, 1109), (1105, 1109), (1113, 1117), (1116, 1117), (1120, 1123)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers1123 : Covered 1123 1669 := by
  have data : checkBand 1123
      [(70, [(1127, 1129), (1128, 1129), (1131, 1151), (1139, 1151), (1144, 1151), (1147, 1151), (1150, 1151), (1161, 1163), (1184, 1187), (1189, 1193)]), (66, [(1200, 1201), (1204, 1213), (1206, 1213), (1207, 1213), (1209, 1213), (1215, 1217), (1224, 1229), (1225, 1229), (1230, 1231), (1232, 1237), (1239, 1249), (1242, 1249), (1250, 1259)]), (68, [(1276, 1277), (1287, 1289), (1290, 1291), (1292, 1297), (1298, 1301), (1300, 1301), (1309, 1319), (1311, 1319), (1312, 1319), (1320, 1321)]),
      (72, [(1332, 1361), (1333, 1361), (1350, 1361), (1363, 1367), (1368, 1373), (1369, 1373), (1372, 1373), (1375, 1381), (1377, 1381), (1386, 1399)]), (72, [(1404, 1409), (1406, 1409), (1410, 1423), (1435, 1439), (1440, 1447), (1444, 1447), (1445, 1447), (1452, 1453), (1457, 1459), (1462, 1471), (1464, 1471)]), (72, [(1472, 1481), (1480, 1481), (1496, 1499), (1504, 1511), (1512, 1523), (1525, 1531), (1534, 1543), (1537, 1543), (1540, 1543)]),
      (70, [(1551, 1553), (1562, 1567), (1575, 1579), (1587, 1597), (1596, 1597), (1598, 1601), (1600, 1601), (1612, 1613)]), (56, [(1624, 1627), (1633, 1637), (1638, 1657), (1666, 1667)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers1669 : Covered 1669 2221 := by
  have data : checkBand 1669
      [(72, [(1677, 1693), (1681, 1693), (1683, 1693), (1690, 1693), (1696, 1697), (1701, 1709), (1708, 1709), (1715, 1721), (1720, 1721), (1722, 1723), (1725, 1733), (1739, 1741), (1740, 1741)]), (70, [(1742, 1747), (1767, 1777), (1768, 1777), (1775, 1777), (1776, 1777), (1782, 1783), (1794, 1801), (1798, 1801), (1802, 1811), (1809, 1811)]), (68, [(1813, 1823), (1824, 1831), (1827, 1831), (1849, 1861), (1856, 1861), (1860, 1861), (1870, 1871), (1872, 1873), (1875, 1877), (1876, 1877)]),
      (72, [(1881, 1889), (1886, 1889), (1891, 1901), (1917, 1931), (1935, 1949), (1943, 1949), (1947, 1949), (1950, 1951)]), (66, [(1952, 1973), (1968, 1973), (1976, 1979), (1984, 1987), (1988, 1993), (2002, 2003), (2014, 2017), (2015, 2017), (2016, 2017)]), (72, [(2023, 2027), (2030, 2039), (2035, 2039), (2040, 2053), (2065, 2069), (2070, 2081), (2080, 2081)]),
      (72, [(2090, 2099), (2091, 2099), (2093, 2099), (2112, 2113), (2116, 2129), (2125, 2129), (2128, 2129), (2146, 2153), (2150, 2153)]), (60, [(2173, 2179), (2185, 2203), (2187, 2203), (2193, 2203), (2201, 2203), (2214, 2221)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers2221 : Covered 2221 2753 := by
  have data : checkBand 2221
      [(72, [(2226, 2237), (2232, 2237), (2236, 2237), (2242, 2243), (2244, 2251), (2257, 2267), (2272, 2273), (2275, 2281), (2278, 2281), (2279, 2281)]), (64, [(2299, 2309), (2300, 2309), (2312, 2333), (2320, 2333), (2337, 2339), (2343, 2347), (2346, 2347), (2349, 2351)]), (66, [(2365, 2371), (2376, 2377), (2378, 2381), (2380, 2381), (2392, 2393), (2397, 2399), (2420, 2423)]),
      (54, [(2432, 2437), (2448, 2459), (2450, 2459), (2460, 2467), (2464, 2467), (2470, 2473)]), (72, [(2479, 2503), (2480, 2503), (2520, 2521), (2523, 2531), (2537, 2539), (2541, 2543), (2542, 2543)]), (72, [(2562, 2579), (2592, 2593), (2601, 2609)]),
      (72, [(2623, 2633), (2625, 2633), (2632, 2633), (2645, 2647), (2646, 2647), (2650, 2657), (2655, 2657), (2662, 2663), (2664, 2671), (2684, 2687)]), (60, [(2697, 2699), (2714, 2719), (2726, 2729), (2728, 2729), (2730, 2731), (2737, 2741), (2745, 2749)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers2753 : Covered 2753 3271 := by
  have data : checkBand 2753
      [(66, [(2773, 2777), (2775, 2777), (2788, 2789), (2808, 2819), (2812, 2819), (2816, 2819)]), (68, [(2821, 2833), (2832, 2833), (2835, 2837), (2840, 2843), (2849, 2851), (2867, 2879), (2875, 2879), (2881, 2887), (2883, 2887)]), (70, [(2888, 2897), (2890, 2897), (2898, 2903), (2914, 2917), (2915, 2917), (2945, 2953)]),
      (66, [(2958, 2963), (2964, 2969), (2992, 2999), (2997, 2999)]), (66, [(3034, 3037), (3038, 3041), (3055, 3061), (3068, 3079), (3074, 3079), (3078, 3079), (3080, 3083), (3082, 3083), (3087, 3089)]), (48, [(3100, 3109), (3102, 3109), (3111, 3119), (3120, 3121), (3125, 3137), (3127, 3137), (3136, 3137)]),
      (72, [(3146, 3163), (3159, 3163), (3162, 3163), (3172, 3181), (3182, 3187), (3195, 3203)]), (62, [(3219, 3221), (3220, 3221), (3230, 3251), (3248, 3251), (3249, 3251), (3266, 3271)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers3271 : Covered 3271 3803 := by
  have data : checkBand 3271
      [(72, [(3280, 3299), (3289, 3299), (3300, 3301), (3312, 3313), (3321, 3323), (3332, 3343), (3337, 3343)]), (70, [(3360, 3361), (3363, 3371), (3392, 3407)]), (56, [(3422, 3433), (3444, 3449), (3450, 3457), (3451, 3457)]),
      (72, [(3477, 3491), (3484, 3491), (3496, 3499), (3510, 3511), (3515, 3517), (3540, 3541)]), (72, [(3542, 3547), (3552, 3557), (3553, 3557), (3584, 3593), (3604, 3607), (3610, 3613), (3612, 3613)]), (64, [(3619, 3623), (3630, 3631), (3657, 3659), (3672, 3673)]),
      (62, [(3685, 3691), (3690, 3691), (3712, 3719), (3718, 3719)]), (64, [(3751, 3761), (3752, 3761), (3760, 3761), (3762, 3767), (3776, 3779), (3782, 3793), (3784, 3793)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers3803 : Covered 3803 4349 := by
  have data : checkBand 3803
      [(60, [(3822, 3823), (3828, 3833)]), (68, [(3864, 3877), (3888, 3889), (3895, 3907), (3904, 3907), (3905, 3907), (3910, 3911)]), (72, [(3944, 3947), (3952, 3967), (3960, 3967), (3965, 3967), (3971, 3989), (3978, 3989), (3995, 4001), (4000, 4001)]),
      (70, [(4012, 4013), (4018, 4019), (4020, 4021), (4025, 4027), (4042, 4049), (4056, 4057)]), (66, [(4087, 4091), (4100, 4111), (4107, 4111)]), (72, [(4140, 4153), (4147, 4153), (4189, 4201)]),
      (72, [(4218, 4219), (4224, 4229), (4257, 4259), (4270, 4271), (4277, 4283)]), (66, [(4284, 4289), (4292, 4297), (4300, 4327), (4305, 4327), (4312, 4327), (4324, 4327), (4335, 4337), (4347, 4349)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers4349 : Covered 4349 4903 := by
  have data : checkBand 4349
      [(72, [(4350, 4357), (4366, 4373), (4394, 4397), (4416, 4421)]), (72, [(4422, 4423), (4437, 4441), (4440, 4441), (4452, 4457), (4455, 4457), (4480, 4481), (4489, 4493)]), (68, [(4495, 4507), (4508, 4513), (4510, 4513), (4512, 4513), (4522, 4523)]),
      (60, [(4576, 4583), (4588, 4591), (4606, 4621)]), (70, [(4625, 4637), (4650, 4651), (4680, 4691), (4686, 4691), (4690, 4691)]), (68, [(4700, 4703), (4704, 4721), (4712, 4721)]),
      (72, [(4761, 4783), (4770, 4783), (4779, 4783), (4797, 4799), (4802, 4813), (4816, 4817), (4828, 4831)]), (72, [(4864, 4871), (4900, 4903), (4902, 4903)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers4903 : Covered 4903 5449 := by
  have data : checkBand 4903
      [(70, [(4959, 4967)]), (66, [(4995, 4999), (5000, 5003), (5002, 5003), (5005, 5009), (5016, 5021), (5022, 5023), (5025, 5039), (5032, 5039)]), (68, [(5043, 5051), (5076, 5077), (5082, 5087), (5092, 5099), (5100, 5101), (5104, 5107)]),
      (72, [(5117, 5119), (5120, 5147), (5125, 5147)]), (58, [(5187, 5189), (5192, 5197)]), (72, [(5254, 5261), (5270, 5273), (5278, 5279), (5292, 5297), (5304, 5309)]),
      (72, [(5310, 5323), (5332, 5333), (5346, 5347), (5365, 5381)]), (68, [(5428, 5431), (5439, 5441), (5440, 5441)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers5449 : Covered 5449 5987 := by
  have data : checkBand 5449
      [(72, [(5467, 5471), (5490, 5501), (5494, 5501), (5504, 5507), (5510, 5519), (5512, 5519)]), (70, [(5538, 5557), (5568, 5569), (5577, 5581)]), (68, [(5593, 5623), (5605, 5623), (5635, 5639), (5642, 5647)]),
      (58, [(5661, 5669), (5687, 5689), (5698, 5701)]), (66, [(5719, 5737), (5724, 5737), (5740, 5741), (5750, 5779)]), (68, [(5819, 5821), (5822, 5827), (5829, 5839), (5830, 5839), (5831, 5839)]),
      (72, [(5856, 5857), (5883, 5897), (5890, 5897), (5922, 5923)]), (64, [(5929, 5939), (5934, 5939), (5940, 5953), (5945, 5953), (5967, 5981)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers5987 : Covered 5987 6491 := by
  have data : checkBand 5987
      [(66, [(6032, 6037), (6045, 6047)]), (68, [(6100, 6101), (6106, 6113), (6110, 6113)]), (52, [(6160, 6163)]),
      (56, [(6222, 6229)]), (72, [(6231, 6247), (6256, 6257), (6264, 6269), (6298, 6299)]), (72, [(6307, 6311), (6324, 6329), (6336, 6337), (6345, 6353), (6370, 6373)]),
      (54, [(6384, 6389), (6413, 6421)]), (64, [(6432, 6449), (6450, 6451), (6460, 6469)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers6491 : Covered 6491 7043 := by
  have data : checkBand 6491
      [(72, [(6496, 6521), (6517, 6521), (6519, 6521), (6532, 6547), (6545, 6547)]), (56, [(6580, 6581), (6612, 6619), (6615, 6619)]), (72, [(6655, 6659), (6678, 6679), (6688, 6689)]),
      (72, [(6727, 6733)]), (70, [(6800, 6803), (6808, 6823), (6825, 6827)]), (66, [(6844, 6857), (6877, 6883), (6880, 6883), (6897, 6899)]),
      (72, [(6912, 6917), (6916, 6917), (6944, 6947)]), (72, [(7030, 7039)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers7043 : Covered 7043 7561 := by
  have data : checkBand 7043
      [(66, [(7052, 7057), (7072, 7079), (7080, 7103)]), (68, [(7139, 7151), (7168, 7177), (7175, 7177)]), (70, [(7182, 7187), (7192, 7193)]),
      (62, [(7267, 7283)]), (60, [(7320, 7321)]), (64, [(7381, 7393), (7400, 7411), (7420, 7433), (7429, 7433)]),
      (66, [(7436, 7451), (7437, 7451), (7455, 7457), (7482, 7487)]), (62, [(7514, 7517), (7520, 7523), (7533, 7537), (7546, 7547), (7552, 7559)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers7561 : Covered 7561 8089 := by
  have data : checkBand 7561
      [(60, [(7564, 7573), (7590, 7591), (7605, 7607)]), (70, [(7632, 7639), (7650, 7669), (7670, 7673)]), (68, [(7714, 7717), (7728, 7741), (7740, 7741)]),
      (70, [(7774, 7789), (7808, 7817), (7810, 7817), (7812, 7817)]), (72, [(7843, 7853), (7847, 7853), (7872, 7873)]), (62, [(7920, 7927), (7936, 7937)]),
      (54, [(7992, 7993)]), (72, [(8029, 8039), (8056, 8059), (8060, 8069), (8064, 8069), (8084, 8087)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers8089 : Covered 8089 8641 := by
  have data : checkBand 8089
      [(72, [(8092, 8093), (8107, 8111), (8112, 8117), (8140, 8147), (8151, 8161)]), (72, [(8192, 8209), (8200, 8209), (8232, 8233)]), (64, [(8236, 8237), (8288, 8291)]),
      (72, [(8320, 8329)]), (62, [(8410, 8419), (8424, 8429)]), (70, [(8437, 8443), (8449, 8461), (8464, 8467), (8487, 8501)]),
      (72, [(8525, 8527), (8540, 8543)]), (68, [(8580, 8581), (8584, 8597), (8602, 8609), (8613, 8623)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers8641 : Covered 8641 9161 := by
  have data : checkBand 8641
      [(72, [(8662, 8663), (8664, 8669), (8671, 8677), (8673, 8677), (8692, 8693), (8695, 8699), (8712, 8713)]), (70, [(8729, 8731), (8750, 8753), (8772, 8779)]), (66, [(8788, 8803), (8806, 8807), (8820, 8821), (8836, 8837), (8844, 8849)]),
      (44, [(8875, 8887)]), (70, [(8944, 8951)]), (66, []),
      (62, [(9088, 9091)]), (70, [(9112, 9127), (9120, 9127), (9145, 9151)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers9161 : Covered 9161 9689 := by
  have data : checkBand 9161
      [(66, [(9180, 9181), (9207, 9209), (9212, 9221), (9222, 9227)]), (66, [(9234, 9239), (9245, 9257), (9282, 9283)]), (56, [(9300, 9311)]),
      (72, [(9361, 9371), (9384, 9391)]), (70, [(9424, 9431), (9443, 9461), (9460, 9461)]), (60, [(9537, 9539), (9548, 9551)]),
      (72, [(9614, 9619)]), (66, [(9625, 9629), (9646, 9649), (9656, 9661), (9660, 9661), (9672, 9677)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers9689 : Covered 9689 10223 := by
  have data : checkBand 9689
      [(60, [(9715, 9719), (9729, 9733)]), (68, [(9752, 9767), (9775, 9781)]), (70, [(9823, 9829), (9842, 9851), (9860, 9871), (9882, 9883)]),
      (62, [(9912, 9923), (9922, 9923), (9940, 9941)]), (60, [(9964, 9967), (9971, 9973), (9982, 10007), (9990, 10007), (10000, 10007), (10004, 10007)]), (70, [(10062, 10067)]),
      (72, [(10082, 10091), (10150, 10151)]), (72, [(10152, 10159), (10212, 10223)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers10223 : Covered 10223 10781 := by
  have data : checkBand 10223
      [(66, [(10224, 10243), (10230, 10243), (10250, 10253), (10251, 10253)]), (68, [(10309, 10313)]), (72, [(10384, 10391), (10400, 10427)]),
      (72, [(10452, 10453), (10472, 10477)]), (66, [(10545, 10559), (10557, 10559)]), (72, [(10582, 10589), (10614, 10627), (10621, 10627), (10633, 10639)]),
      (72, [(10660, 10663), (10692, 10709)]), (70, [(10752, 10753)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers10781 : Covered 10781 11311 := by
  have data : checkBand 10781
      [(72, []), (56, [(10857, 10859)]), (70, [(10912, 10937), (10944, 10949)]),
      (68, [(11005, 11027), (11020, 11027)]), (72, [(11050, 11057), (11063, 11069), (11092, 11093), (11115, 11117)]), (58, [(11132, 11149), (11137, 11149), (11160, 11161), (11172, 11173)]),
      (66, [(11200, 11213)]), (68, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers11311 : Covered 11311 11839 := by
  have data : checkBand 11311
      [(72, [(11362, 11369), (11368, 11369)]), (64, [(11390, 11393), (11395, 11399), (11407, 11411)]), (72, [(11466, 11467), (11500, 11503), (11502, 11503)]),
      (68, [(11562, 11579)]), (70, [(11609, 11617)]), (62, [(11687, 11689), (11704, 11717), (11713, 11717)]),
      (70, [(11745, 11777)]), (50, [(11792, 11801), (11803, 11807), (11808, 11813)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers11839 : Covered 11839 12347 := by
  have data : checkBand 11839
      [(70, [(11875, 11887)]), (72, [(11914, 11923), (11925, 11927), (11935, 11939), (11951, 11953), (11968, 11969), (11979, 11981)]), (68, [(12006, 12007), (12012, 12037)]),
      (70, [(12078, 12097)]), (44, [(12136, 12143), (12160, 12161)]), (64, [(12190, 12197), (12194, 12197)]),
      (62, []), (58, [(12325, 12329)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers12347 : Covered 12347 12899 := by
  have data : checkBand 12347
      [(66, [(12384, 12391), (12397, 12401), (12402, 12409), (12408, 12409)]), (66, []), (68, [(12512, 12517)]),
      (72, [(12596, 12601), (12600, 12601), (12617, 12619)]), (70, [(12663, 12671), (12672, 12689), (12673, 12689)]), (68, [(12720, 12721), (12730, 12739)]),
      (72, [(12771, 12781), (12792, 12799)]), (70, [(12852, 12853), (12857, 12889)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers12899 : Covered 12899 13451 := by
  have data : checkBand 12899
      [(68, [(12960, 12967)]), (70, [(12996, 13001), (13000, 13001), (13005, 13007)]), (72, [(13064, 13093), (13072, 13093), (13079, 13093), (13098, 13099)]),
      (68, [(13132, 13147), (13135, 13147), (13144, 13147), (13176, 13177)]), (72, [(13216, 13217), (13243, 13249)]), (64, [(13277, 13291), (13312, 13313)]),
      (68, [(13328, 13331), (13338, 13339), (13357, 13367)]), (70, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers13451 : Covered 13451 13999 := by
  have data : checkBand 13451
      [(72, [(13468, 13469), (13489, 13499), (13500, 13513)]), (68, [(13552, 13553), (13570, 13577), (13572, 13577)]), (58, [(13632, 13633)]),
      (72, [(13653, 13669), (13689, 13691), (13702, 13709), (13717, 13721)]), (68, [(13727, 13729), (13750, 13751), (13760, 13763)]), (70, []),
      (72, [(13912, 13913)]), (68, [(13965, 13967), (13975, 13997)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers13999 : Covered 13999 14533 := by
  have data : checkBand 13999
      [(72, [(14022, 14029), (14042, 14051)]), (72, []), (64, [(14152, 14153)]),
      (44, []), (72, [(14271, 14281), (14280, 14281), (14283, 14293), (14288, 14293), (14297, 14303)]), (66, [(14337, 14341)]),
      (72, [(14430, 14431), (14448, 14449)]), (72, [(14514, 14519)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers14533 : Covered 14533 15053 := by
  have data : checkBand 14533
      [(60, [(14575, 14591)]), (64, [(14616, 14621), (14620, 14621), (14640, 14653)]), (66, []),
      (60, []), (68, [(14787, 14797), (14792, 14797), (14800, 14813), (14812, 14813)]), (72, [(14883, 14887)]),
      (60, []), (70, [(14985, 15013)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers15053 : Covered 15053 15607 := by
  have data : checkBand 15053
      [(68, [(15067, 15073)]), (72, [(15138, 15139), (15147, 15149), (15158, 15161), (15190, 15193)]), (70, [(15200, 15217)]),
      (68, [(15295, 15299), (15312, 15313)]), (70, [(15372, 15373), (15376, 15377), (15392, 15401)]), (72, [(15410, 15413), (15444, 15451), (15463, 15467)]),
      (68, [(15523, 15527)]), (66, [(15580, 15581), (15606, 15607)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers15607 : Covered 15607 16141 := by
  have data : checkBand 15607
      [(72, []), (70, [(15732, 15733)]), (68, [(15750, 15761), (15762, 15767), (15812, 15817)]),
      (72, [(15886, 15887)]), (70, [(15900, 15901), (15912, 15913), (15950, 15959)]), (48, [(15979, 15991), (15996, 16001)]),
      (66, [(16065, 16067)]), (68, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers16141 : Covered 16141 16703 := by
  have data : checkBand 16141
      [(52, [(16150, 16183), (16192, 16193)]), (60, [(16215, 16217), (16226, 16229)]), (66, [(16254, 16267), (16317, 16319)]),
      (62, []), (72, [(16399, 16411), (16428, 16433)]), (66, [(16456, 16477), (16461, 16477)]),
      (54, [(16520, 16529), (16549, 16553), (16562, 16567)]), (60, [(16614, 16619)]), (70, [(16687, 16691)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers16703 : Covered 16703 17239 := by
  have data : checkBand 16703
      [(60, [(16744, 16747)]), (68, [(16807, 16811)]), (72, []),
      (60, [(16933, 16937)]), (70, []), (66, [(17056, 17077), (17066, 17077)]),
      (68, [(17110, 17117), (17112, 17117), (17119, 17123)]), (72, [(17182, 17183), (17220, 17231)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers17239 : Covered 17239 17749 := by
  have data : checkBand 17239
      [(60, [(17280, 17291)]), (60, []), (72, [(17385, 17387)]),
      (66, [(17437, 17443), (17458, 17467), (17484, 17489)]), (72, [(17501, 17509), (17537, 17539), (17556, 17569)]), (58, [(17577, 17579), (17608, 17609)]),
      (56, [(17629, 17657), (17664, 17669)]), (66, [(17712, 17713)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers17749 : Covered 17749 18269 := by
  have data : checkBand 17749
      [(58, [(17755, 17761), (17797, 17807)]), (56, [(17836, 17837), (17860, 17863)]), (66, []),
      (60, []), (72, [(17995, 18013), (18000, 18013), (18056, 18059)]), (72, [(18081, 18089), (18130, 18131)]),
      (66, [(18135, 18143)]), (70, [(18224, 18229), (18232, 18233), (18259, 18269)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers18269 : Covered 18269 18803 := by
  have data : checkBand 18269
      [(72, []), (72, [(18400, 18401)]), (68, [(18432, 18433)]),
      (72, [(18496, 18503), (18525, 18539)]), (64, []), (62, [(18634, 18637)]),
      (70, [(18693, 18701), (18700, 18701)]), (54, [(18762, 18773), (18791, 18793)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers18803 : Covered 18803 19319 := by
  have data : checkBand 18803
      [(66, [(18837, 18839), (18850, 18859)]), (50, [(18870, 18899), (18894, 18899)]), (60, [(18921, 18947), (18963, 18973)]),
      (72, []), (70, [(19057, 19069)]), (62, [(19129, 19139), (19162, 19163)]),
      (66, [(19240, 19249)]), (70, [(19266, 19267), (19285, 19289), (19312, 19319)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers19319 : Covered 19319 19861 := by
  have data : checkBand 19319
      [(72, []), (72, [(19456, 19457)]), (68, [(19530, 19531)]),
      (72, [(19552, 19553), (19575, 19577), (19584, 19597)]), (58, [(19642, 19661)]), (66, [(19712, 19717)]),
      (66, []), (68, [(19844, 19853), (19855, 19861)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers19861 : Covered 19861 20411 := by
  have data : checkBand 19861
      [(66, []), (70, []), (66, [(20026, 20029)]),
      (66, [(20069, 20071), (20102, 20107), (20111, 20113), (20128, 20129)]), (72, [(20184, 20201)]), (68, []),
      (72, []), (70, [(20377, 20389)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers20411 : Covered 20411 20947 := by
  have data : checkBand 20411
      [(72, [(20412, 20431), (20425, 20431), (20468, 20477)]), (68, [(20502, 20507), (20520, 20521)]), (60, [(20553, 20563), (20590, 20593)]),
      (70, [(20618, 20627), (20625, 20627)]), (72, [(20709, 20717)]), (56, [(20757, 20759), (20776, 20789)]),
      (70, [(20812, 20849)]), (68, [(20923, 20929), (20938, 20939)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers20947 : Covered 20947 21491 := by
  have data : checkBand 20947
      [(72, []), (70, [(21025, 21031), (21033, 21059)]), (68, [(21156, 21157)]),
      (70, [(21197, 21211)]), (56, []), (64, [(21300, 21313), (21312, 21313)]),
      (72, []), (72, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers21491 : Covered 21491 22031 := by
  have data : checkBand 21491
      [(72, [(21505, 21517), (21560, 21563)]), (54, [(21607, 21611)]), (66, []),
      (68, [(21700, 21701)]), (70, [(21780, 21787), (21808, 21817)]), (72, [(21840, 21841), (21870, 21871)]),
      (68, [(21942, 21943)]), (70, [(21976, 21977), (21996, 21997)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers22031 : Covered 22031 22549 := by
  have data : checkBand 22031
      [(62, [(22080, 22091)]), (66, [(22125, 22129)]), (70, [(22204, 22229)]),
      (62, []), (58, [(22295, 22303), (22344, 22349)]), (60, []),
      (72, [(22445, 22447), (22448, 22453), (22472, 22481), (22477, 22481)]), (68, [(22542, 22543)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers22549 : Covered 22549 23081 := by
  have data : checkBand 22549
      [(72, []), (70, []), (60, [(22720, 22721), (22737, 22739)]),
      (66, [(22816, 22817)]), (60, [(22847, 22853), (22862, 22871)]), (66, [(22940, 22943)]),
      (68, [(22977, 22993), (22990, 22993)]), (70, [(23069, 23071)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers23081 : Covered 23081 23603 := by
  have data : checkBand 23081
      [(62, []), (66, [(23177, 23189)]), (70, [(23250, 23251), (23265, 23269)]),
      (60, [(23328, 23333)]), (60, []), (60, [(23452, 23459)]),
      (72, []), (72, [(23560, 23561), (23562, 23563), (23575, 23581)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers23603 : Covered 23603 24137 := by
  have data : checkBand 23603
      [(68, [(23607, 23609), (23664, 23669)]), (72, [(23688, 23689), (23698, 23719), (23718, 23719)]), (70, [(23800, 23801)]),
      (66, []), (50, []), (72, [(23985, 23993)]),
      (70, [(24012, 24019)]), (66, [(24087, 24091), (24111, 24113), (24128, 24133)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers24137 : Covered 24137 24697 := by
  have data : checkBand 24137
      [(66, [(24187, 24197)]), (48, []), (66, [(24252, 24281), (24272, 24281), (24300, 24317)]),
      (62, [(24367, 24371)]), (64, [(24381, 24391), (24420, 24421)]), (66, [(24505, 24509)]),
      (62, [(24552, 24571), (24565, 24571)]), (60, []), (66, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers24697 : Covered 24697 25261 := by
  have data : checkBand 24697
      [(70, [(24766, 24767)]), (54, []), (68, []),
      (64, []), (60, [(24955, 24967), (24986, 24989), (25012, 25013)]), (60, [(25024, 25031)]),
      (54, []), (62, [(25168, 25169)]), (72, [(25215, 25219), (25228, 25229)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers25261 : Covered 25261 25771 := by
  have data : checkBand 25261
      [(60, [(25311, 25321)]), (70, [(25326, 25339), (25382, 25391), (25389, 25391)]), (72, [(25440, 25447)]),
      (60, []), (66, [(25560, 25561)]), (68, [(25650, 25657)]),
      (60, [(25707, 25717), (25714, 25717)]), (54, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers25771 : Covered 25771 26321 := by
  have data : checkBand 25771
      [(70, [(25840, 25841)]), (72, [(25844, 25847), (25850, 25867), (25872, 25873)]), (68, [(25947, 25951)]),
      (72, []), (66, []), (70, [(26163, 26171)]),
      (72, [(26208, 26209), (26230, 26237)]), (60, [(26288, 26293), (26316, 26317)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers26321 : Covered 26321 26849 := by
  have data : checkBand 26321
      [(72, [(26352, 26357)]), (66, [(26432, 26437)]), (54, []),
      (60, [(26520, 26539), (26565, 26573)]), (68, [(26625, 26627)]), (72, [(26680, 26681)]),
      (70, [(26714, 26717), (26752, 26759), (26767, 26777)]), (66, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers26849 : Covered 26849 27397 := by
  have data : checkBand 26849
      [(72, [(26875, 26879), (26896, 26903)]), (72, [(26950, 26951)]), (68, []),
      (66, [(27072, 27073)]), (70, [(27140, 27143), (27189, 27191)]), (62, [(27202, 27211)]),
      (70, [(27265, 27271)]), (68, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers27397 : Covered 27397 27961 := by
  have data : checkBand 27397
      [(60, [(27436, 27437), (27450, 27457)]), (72, []), (54, [(27531, 27539), (27552, 27581)]),
      (70, [(27612, 27617)]), (48, [(27692, 27697)]), (72, [(27730, 27733)]),
      (54, [(27825, 27827)]), (66, [(27846, 27847)]), (68, [(27907, 27917)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers27961 : Covered 27961 28477 := by
  have data : checkBand 27961
      [(70, [(27968, 27983)]), (68, [(28080, 28081), (28084, 28087)]), (64, [(28101, 28109), (28143, 28151)]),
      (66, []), (68, [(28275, 28277), (28290, 28297)]), (54, []),
      (60, [(28408, 28409)]), (66, [(28435, 28439)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers28477 : Covered 28477 29021 := by
  have data : checkBand 28477
      [(72, []), (72, [(28566, 28571), (28577, 28579)]), (66, [(28623, 28627), (28638, 28643)]),
      (72, []), (58, []), (62, [(28830, 28837), (28842, 28843)]),
      (70, [(28880, 28901), (28944, 28949)]), (72, [(28975, 28979)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers29021 : Covered 29021 29537 := by
  have data : checkBand 29021
      [(56, []), (70, [(29097, 29101), (29146, 29147)]), (62, [(29155, 29167)]),
      (60, []), (70, [(29282, 29287), (29304, 29311), (29326, 29327)]), (72, [(29375, 29383)]),
      (72, [(29478, 29483)]), (54, [(29524, 29527), (29536, 29537)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers29537 : Covered 29537 30059 := by
  have data : checkBand 29537
      [(62, []), (72, []), (70, []),
      (62, [(29744, 29753)]), (70, [(29820, 29833), (29848, 29851)]), (54, [(29920, 29921)]),
      (62, [(29971, 29983)]), (70, [(30012, 30013)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers30059 : Covered 30059 30577 := by
  have data : checkBand 30059
      [(60, [(30118, 30119)]), (68, []), (72, [(30208, 30211), (30210, 30211), (30217, 30223), (30250, 30253)]),
      (64, []), (68, []), (58, []),
      (68, [(30504, 30509)]), (60, [(30530, 30539), (30550, 30553), (30552, 30553)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers30577 : Covered 30577 31123 := by
  have data : checkBand 30577
      [(72, []), (64, []), (68, []),
      (72, []), (58, [(30855, 30859)]), (72, [(30927, 30931)]),
      (68, [(31000, 31013)]), (72, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers31123 : Covered 31123 31667 := by
  have data : checkBand 31123
      [(70, []), (66, [(31232, 31237)]), (68, [(31262, 31267)]),
      (70, [(31349, 31357), (31356, 31357), (31360, 31379), (31372, 31379)]), (72, []), (72, [(31476, 31477), (31537, 31541)]),
      (66, [(31590, 31601)]), (60, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers31667 : Covered 31667 32213 := by
  have data : checkBand 31667
      [(62, [(31713, 31721), (31720, 31721)]), (70, []), (60, []),
      (48, [(31900, 31907)]), (66, []), (56, []),
      (70, [(32062, 32063)]), (60, [(32116, 32117)]), (54, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers32213 : Covered 32213 32719 := by
  have data : checkBand 32213
      [(48, [(32224, 32233)]), (66, [(32269, 32297)]), (54, []),
      (62, [(32400, 32401), (32422, 32423)]), (64, [(32448, 32467), (32487, 32491)]), (72, []),
      (68, [(32595, 32603)]), (72, [(32674, 32687)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers32719 : Covered 32719 33247 := by
  have data : checkBand 32719
      [(70, []), (54, [(32805, 32831)]), (68, [(32886, 32887)]),
      (72, []), (70, [(33031, 33037)]), (66, [(33088, 33091)]),
      (72, []), (56, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers33247 : Covered 33247 33751 := by
  have data : checkBand 33247
      [(70, [(33299, 33301)]), (60, [(33337, 33343)]), (50, []),
      (66, [(33456, 33457)]), (70, [(33540, 33547)]), (66, [(33600, 33601), (33614, 33617)]),
      (50, []), (72, [(33712, 33713)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers33751 : Covered 33751 34253 := by
  have data : checkBand 33751
      [(60, []), (60, [(33867, 33871)]), (70, []),
      (56, [(33957, 33961)]), (64, []), (68, []),
      (54, [(34132, 34141)]), (70, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers34253 : Covered 34253 34781 := by
  have data : checkBand 34253
      [(66, [(34263, 34267), (34317, 34319)]), (62, []), (58, [(34391, 34403), (34404, 34421), (34408, 34421)]),
      (72, []), (72, [(34580, 34583)]), (68, [(34592, 34603)]),
      (70, []), (60, [(34780, 34781)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers34781 : Covered 34781 35291 := by
  have data : checkBand 34781
      [(68, []), (70, []), (62, [(34937, 34939), (34968, 34981)]),
      (72, [(34983, 35023), (35003, 35023)]), (64, [(35075, 35081), (35112, 35117)]), (54, [(35150, 35153), (35152, 35153)]),
      (56, [(35178, 35201)]), (64, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers35291 : Covered 35291 35803 := by
  have data : checkBand 35291
      [(72, []), (60, []), (68, [(35464, 35491)]),
      (52, [(35496, 35507), (35500, 35507), (35510, 35521)]), (60, [(35577, 35591)]), (68, [(35644, 35671)]),
      (60, []), (72, [(35742, 35747), (35776, 35797)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers35803 : Covered 35803 36343 := by
  have data : checkBand 35803
      [(66, []), (64, [(35912, 35923), (35931, 35933)]), (66, [(35937, 35951), (35960, 35963), (35990, 35993), (35997, 35999)]),
      (68, []), (70, [(36112, 36131)]), (72, [(36146, 36151)]),
      (68, [(36250, 36251)]), (66, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers36343 : Covered 36343 36877 := by
  have data : checkBand 36343
      [(46, [(36352, 36353)]), (68, [(36432, 36433), (36448, 36451)]), (72, []),
      (70, [(36550, 36551)]), (72, []), (68, []),
      (70, [(36765, 36767)]), (68, [(36822, 36833)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers36877 : Covered 36877 37409 := by
  have data : checkBand 36877
      [(70, []), (72, []), (68, []),
      (72, [(37120, 37123)]), (64, [(37179, 37181)]), (54, [(37240, 37243)]),
      (62, [(37332, 37337)]), (70, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers37409 : Covered 37409 37967 := by
  have data : checkBand 37409
      [(54, [(37453, 37463)]), (66, [(37485, 37489)]), (62, [(37553, 37561), (37570, 37571), (37576, 37579), (37587, 37589)]),
      (72, []), (54, []), (66, []),
      (70, [(37789, 37799)]), (54, [(37888, 37889)]), (60, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers37967 : Covered 37967 38501 := by
  have data : checkBand 37967
      [(72, [(37975, 37987), (38038, 38039)]), (44, [(38055, 38069)]), (70, []),
      (66, []), (68, [(38272, 38273)]), (64, [(38291, 38299), (38304, 38317), (38313, 38317)]),
      (42, [(38352, 38371)]), (68, [(38437, 38447)]), (40, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers38501 : Covered 38501 39047 := by
  have data : checkBand 38501
      [(68, []), (70, [(38610, 38611)]), (72, [(38657, 38669), (38704, 38707)]),
      (72, [(38720, 38723)]), (68, [(38850, 38851)]), (72, []),
      (70, [(38979, 38993)]), (54, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers39047 : Covered 39047 39581 := by
  have data : checkBand 39047
      [(72, []), (72, [(39168, 39181)]), (60, [(39237, 39239)]),
      (72, [(39292, 39293), (39294, 39301), (39312, 39313)]), (60, [(39339, 39341)]), (68, [(39396, 39397), (39406, 39409), (39440, 39443)]),
      (70, []), (60, [(39560, 39563)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers39581 : Covered 39581 40111 := by
  have data : checkBand 39581
      [(50, [(39618, 39619), (39627, 39631)]), (72, []), (66, [(39715, 39719)]),
      (72, [(39798, 39799), (39831, 39839)]), (60, [(39882, 39883)]), (70, [(39962, 39971)]),
      (68, [(40020, 40031)]), (72, [(40071, 40087)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers40111 : Covered 40111 40627 := by
  have data : checkBand 40111
      [(66, []), (64, [(40200, 40213)]), (48, []),
      (72, []), (72, []), (66, []),
      (60, []), (68, [(40612, 40627)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers40627 : Covered 40627 41149 := by
  have data : checkBand 40627
      [(72, [(40656, 40693), (40672, 40693), (40687, 40693)]), (72, [(40736, 40739)]), (70, [(40774, 40787)]),
      (62, []), (70, [(40937, 40939), (40960, 40961)]), (66, []),
      (42, []), (68, [(41125, 41131)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers41149 : Covered 41149 41687 := by
  have data : checkBand 41149
      [(72, [(41184, 41189)]), (60, []), (70, [(41310, 41333)]),
      (62, [(41354, 41357)]), (66, []), (70, []),
      (72, [(41602, 41603), (41607, 41609)]), (66, [(41624, 41627)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers41687 : Covered 41687 42227 := by
  have data : checkBand 41687
      [(72, []), (54, [(41760, 41761), (41772, 41777)]), (66, [(41860, 41863)]),
      (68, [(41890, 41893)]), (72, []), (70, [(42032, 42043), (42066, 42071), (42067, 42071), (42075, 42083)]),
      (68, []), (70, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers42227 : Covered 42227 42787 := by
  have data : checkBand 42227
      [(72, [(42237, 42239)]), (60, []), (50, []),
      (64, []), (60, [(42532, 42533)]), (56, []),
      (60, [(42640, 42641)]), (70, []), (68, [(42742, 42743), (42746, 42751)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers42787 : Covered 42787 43331 := by
  have data : checkBand 42787
      [(72, []), (70, [(42883, 42899)]), (60, [(42952, 42953)]),
      (62, []), (66, []), (72, [(43120, 43133)]),
      (72, [(43218, 43223)]), (70, [(43310, 43313)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers43331 : Covered 43331 43853 := by
  have data : checkBand 43331
      [(72, []), (54, []), (60, [(43512, 43517)]),
      (62, []), (72, [(43645, 43649)]), (70, []),
      (72, [(43725, 43753), (43732, 43753), (43771, 43777)]), (60, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers43853 : Covered 43853 44357 := by
  have data : checkBand 43853
      [(60, [(43884, 43889)]), (60, []), (68, [(44032, 44041)]),
      (70, [(44086, 44087)]), (68, [(44132, 44159)]), (70, [(44225, 44249)]),
      (44, [(44268, 44269), (44280, 44281)]), (64, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers44357 : Covered 44357 44887 := by
  have data : checkBand 44357
      [(60, []), (66, []), (66, [(44544, 44549)]),
      (72, []), (66, [(44640, 44641), (44650, 44651)]), (66, [(44712, 44729)]),
      (66, []), (68, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers44887 : Covered 44887 45389 := by
  have data : checkBand 44887
      [(72, [(44944, 44953)]), (54, []), (70, []),
      (56, [(45120, 45121)]), (58, [(45167, 45179), (45182, 45191)]), (66, [(45262, 45263)]),
      (66, [(45292, 45293), (45298, 45307), (45312, 45317), (45325, 45329)]), (60, [(45369, 45377)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers45389 : Covered 45389 45893 := by
  have data : checkBand 45389
      [(50, [(45402, 45403)]), (64, [(45472, 45481), (45500, 45503)]), (66, []),
      (72, []), (66, [(45666, 45667)]), (72, []),
      (62, []), (52, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers45893 : Covered 45893 46451 := by
  have data : checkBand 45893
      [(66, [(45942, 45943)]), (68, []), (72, [(46046, 46049)]),
      (72, []), (66, [(46189, 46199), (46207, 46219)]), (72, []),
      (72, []), (70, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers46451 : Covered 46451 46957 := by
  have data : checkBand 46451
      [(72, [(46464, 46471), (46512, 46523)]), (68, [(46546, 46549)]), (72, []),
      (64, []), (44, [(46728, 46747)]), (60, [(46816, 46817)]),
      (70, []), (56, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers46957 : Covered 46957 47501 := by
  have data : checkBand 46957
      [(60, [(47000, 47017)]), (70, [(47047, 47051), (47064, 47087)]), (62, []),
      (72, [(47190, 47207), (47196, 47207)]), (72, [(47235, 47237), (47250, 47251)]), (70, [(47360, 47363)]),
      (68, []), (70, [(47481, 47491)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers47501 : Covered 47501 48049 := by
  have data : checkBand 47501
      [(68, []), (70, [(47600, 47609)]), (72, []),
      (68, [(47740, 47741), (47775, 47777)]), (64, []), (68, [(47880, 47881), (47908, 47911)]),
      (70, [(47937, 47939)]), (68, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers48049 : Covered 48049 48563 := by
  have data : checkBand 48049
      [(72, [(48081, 48091)]), (72, []), (66, [(48203, 48221)]),
      (54, []), (70, []), (66, []),
      (48, [(48450, 48463)]), (66, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers48563 : Covered 48563 49081 := by
  have data : checkBand 48563
      [(60, [(48564, 48571)]), (56, [(48645, 48647), (48654, 48661), (48668, 48673)]), (72, []),
      (72, [(48762, 48767), (48763, 48767)]), (66, [(48840, 48847)]), (64, []),
      (66, [(48977, 48989), (49010, 49019)]), (62, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers49081 : Covered 49081 49613 := by
  have data : checkBand 49081
      [(58, [(49104, 49109)]), (72, []), (68, []),
      (60, [(49324, 49331)]), (72, [(49343, 49363)]), (70, [(49450, 49451)]),
      (68, [(49487, 49499), (49491, 49499)]), (64, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers49613 : Covered 49613 50131 := by
  have data : checkBand 49613
      [(68, []), (66, [(49714, 49727)]), (64, []),
      (66, []), (66, []), (56, []),
      (70, []), (62, [(50116, 50119)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers50131 : Covered 50131 50671 := by
  have data : checkBand 50131
      [(46, []), (54, []), (60, []),
      (72, []), (60, []), (38, [(50445, 50459)]),
      (66, []), (72, [(50592, 50593)]), (72, [(50625, 50627)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers50671 : Covered 50671 51203 := by
  have data : checkBand 50671
      [(70, []), (48, [(50752, 50753)]), (68, [(50830, 50833), (50853, 50857)]),
      (72, [(50880, 50891)]), (72, [(50933, 50951)]), (70, []),
      (66, []), (66, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers51203 : Covered 51203 51721 := by
  have data : checkBand 51203
      [(60, [(51243, 51257)]), (66, [(51300, 51307)]), (54, []),
      (66, []), (72, [(51475, 51479), (51520, 51521)]), (72, [(51584, 51593)]),
      (66, [(51623, 51631)]), (62, [(51667, 51673)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers51721 : Covered 51721 52259 := by
  have data : checkBand 51721
      [(66, [(51750, 51767), (51772, 51787)]), (72, []), (70, [(51911, 51913)]),
      (62, []), (66, []), (70, []),
      (62, [(52156, 52163), (52164, 52177), (52185, 52189)]), (70, [(52258, 52259)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers52259 : Covered 52259 52783 := by
  have data : checkBand 52259
      [(62, [(52272, 52289)]), (70, [(52374, 52379)]), (66, []),
      (72, []), (54, []), (56, []),
      (72, []), (72, [(52734, 52747), (52762, 52769)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers52783 : Covered 52783 53299 := by
  have data : checkBand 52783
      [(54, []), (66, [(52890, 52901)]), (70, [(52910, 52919)]),
      (44, [(52992, 52999)]), (72, []), (72, [(53095, 53101)]),
      (72, [(53176, 53189)]), (66, [(53298, 53299)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers53299 : Covered 53299 53831 := by
  have data : checkBand 53299
      [(60, [(53320, 53323)]), (60, [(53361, 53377), (53371, 53377), (53392, 53401)]), (60, []),
      (72, []), (72, [(53592, 53593)]), (70, []),
      (66, [(53742, 53759)]), (72, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers53831 : Covered 53831 54347 := by
  have data : checkBand 53831
      [(68, []), (60, [(53900, 53917), (53924, 53927)]), (54, []),
      (70, []), (68, [(54120, 54121)]), (66, []),
      (70, []), (60, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers54347 : Covered 54347 54869 := by
  have data : checkBand 54347
      [(72, [(54418, 54419)]), (50, [(54457, 54469)]), (72, []),
      (60, [(54567, 54577)]), (72, []), (54, []),
      (72, []), (70, [(54868, 54869)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers54869 : Covered 54869 55411 := by
  have data : checkBand 54869
      [(72, []), (68, []), (70, [(55040, 55049)]),
      (68, []), (72, [(55165, 55171)]), (72, [(55224, 55229)]),
      (60, [(55296, 55313)]), (60, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers55411 : Covered 55411 55933 := by
  have data : checkBand 55411
      [(58, []), (72, []), (68, []),
      (72, [(55632, 55633), (55660, 55661)]), (52, []), (66, []),
      (72, [(55862, 55871)]), (62, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers55933 : Covered 55933 56453 := by
  have data : checkBand 55933
      [(70, []), (50, [(56050, 56053)]), (70, [(56100, 56101)]),
      (56, [(56129, 56131)]), (70, []), (62, [(56287, 56299)]),
      (72, []), (70, [(56392, 56393)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers56453 : Covered 56453 56983 := by
  have data : checkBand 56453
      [(66, []), (72, []), (72, [(56610, 56611)]),
      (68, [(56682, 56687), (56699, 56701)]), (52, []), (60, []),
      (68, []), (72, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers56983 : Covered 56983 57529 := by
  have data : checkBand 56983
      [(64, []), (72, [(57084, 57089)]), (72, []),
      (68, []), (72, [(57319, 57329)]), (66, [(57340, 57347), (57375, 57383)]),
      (70, [(57460, 57467)]), (62, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers57529 : Covered 57529 58073 := by
  have data : checkBand 57529
      [(72, [(57584, 57587)]), (66, []), (70, [(57687, 57689), (57706, 57709)]),
      (72, []), (72, []), (66, [(57942, 57943)]),
      (66, [(57967, 57973)]), (60, [(58072, 58073)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers58073 : Covered 58073 58579 := by
  have data : checkBand 58073
      [(56, []), (70, [(58140, 58147)]), (72, [(58220, 58229), (58233, 58237), (58261, 58271)]),
      (66, []), (66, []), (50, []),
      (58, []), (68, [(58558, 58567)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers58579 : Covered 58579 59093 := by
  have data : checkBand 58579
      [(52, [(58590, 58601), (58630, 58631)]), (68, []), (72, []),
      (60, [(58824, 58831)]), (70, []), (66, []),
      (62, [(59015, 59021)]), (64, [(59052, 59053)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers59093 : Covered 59093 59611 := by
  have data : checkBand 59093
      [(66, []), (62, []), (60, []),
      (70, [(59290, 59333)]), (68, []), (54, []),
      (66, []), (72, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers59611 : Covered 59611 60161 := by
  have data : checkBand 59611
      [(60, []), (72, [(59675, 59693), (59737, 59743)]), (66, [(59800, 59809)]),
      (70, []), (72, []), (66, [(59995, 59999), (60000, 60013)]),
      (72, [(60030, 60037), (60032, 60037)]), (72, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers60161 : Covered 60161 60661 := by
  have data : checkBand 60161
      [(62, [(60208, 60209)]), (70, []), (60, []),
      (60, [(60372, 60373)]), (44, []), (70, [(60512, 60521)]),
      (62, [(60534, 60539)]), (72, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers60661 : Covered 60661 61169 := by
  have data : checkBand 60661
      [(72, [(60711, 60719)]), (60, []), (66, []),
      (64, [(60885, 60887)]), (38, []), (70, []),
      (68, []), (70, [(61132, 61141)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers61169 : Covered 61169 61703 := by
  have data : checkBand 61169
      [(62, []), (66, []), (66, []),
      (54, [(61364, 61379)]), (70, []), (72, []),
      (72, [(61600, 61603)]), (72, [(61640, 61643)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers61703 : Covered 61703 62213 := by
  have data : checkBand 61703
      [(54, [(61740, 61751)]), (62, []), (60, []),
      (70, []), (68, [(62016, 62017)]), (64, []),
      (62, []), (70, [(62160, 62171)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers62213 : Covered 62213 62753 := by
  have data : checkBand 62213
      [(60, []), (54, []), (56, []),
      (40, [(62422, 62423)]), (60, [(62480, 62483)]), (66, [(62500, 62501), (62540, 62549)]),
      (68, [(62586, 62591)]), (70, []), (66, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers62753 : Covered 62753 63317 := by
  have data : checkBand 62753
      [(66, [(62814, 62819)]), (54, []), (66, [(62937, 62939)]),
      (50, []), (70, []), (72, [(63112, 63113)]),
      (68, [(63175, 63179)]), (48, []), (70, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers63317 : Covered 63317 63823 := by
  have data : checkBand 63317
      [(72, [(63336, 63337)]), (54, []), (56, []),
      (60, []), (70, [(63602, 63607)]), (68, [(63640, 63647)]),
      (64, []), (62, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers63823 : Covered 63823 64373 := by
  have data : checkBand 63823
      [(40, []), (66, [(63882, 63901)]), (68, []),
      (70, []), (56, [(64077, 64081)]), (66, [(64124, 64151)]),
      (48, [(64220, 64223)]), (66, []), (70, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers64373 : Covered 64373 64879 := by
  have data : checkBand 64373
      [(66, [(64387, 64399)]), (60, [(64480, 64483)]), (68, [(64554, 64567)]),
      (66, []), (60, []), (70, []),
      (54, [(64800, 64811)]), (62, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers64879 : Covered 64879 65393 := by
  have data : checkBand 64879
      [(72, []), (60, [(64960, 64969)]), (60, []),
      (70, []), (72, []), (56, []),
      (58, []), (66, [(65331, 65353)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers65393 : Covered 65393 65921 := by
  have data : checkBand 65393
      [(56, []), (72, []), (66, [(65559, 65563), (65565, 65579)]),
      (70, [(65596, 65599), (65637, 65647)]), (72, []), (60, []),
      (62, []), (70, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers65921 : Covered 65921 66431 := by
  have data : checkBand 65921
      [(72, []), (54, []), (62, [(66082, 66083)]),
      (70, []), (60, []), (62, []),
      (72, []), (58, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers66431 : Covered 66431 66959 := by
  have data : checkBand 66431
      [(68, []), (72, [(66500, 66509)]), (72, [(66612, 66617)]),
      (70, [(66650, 66653)]), (50, []), (58, [(66787, 66791)]),
      (68, []), (70, [(66912, 66919)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers66959 : Covered 66959 67481 := by
  have data : checkBand 66959
      [(62, []), (58, [(67022, 67033)]), (62, []),
      (72, []), (60, [(67252, 67261)]), (70, []),
      (68, []), (70, [(67424, 67427)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers67481 : Covered 67481 68023 := by
  have data : checkBand 67481
      [(66, [(67488, 67489)]), (72, [(67584, 67589)]), (60, []),
      (72, []), (68, []), (72, [(67821, 67829), (67840, 67843)]),
      (70, [(67938, 67939)]), (62, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers68023 : Covered 68023 68581 := by
  have data : checkBand 68023
      [(64, [(68040, 68041), (68080, 68087)]), (60, []), (72, [(68172, 68207)]),
      (62, []), (70, []), (48, []),
      (50, [(68425, 68437)]), (72, []), (60, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers68581 : Covered 68581 69143 := by
  have data : checkBand 68581
      [(58, []), (72, []), (66, [(68770, 68771)]),
      (44, [(68820, 68821)]), (70, [(68875, 68879)]), (72, []),
      (68, []), (42, []), (70, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers69143 : Covered 69143 69691 := by
  have data : checkBand 69143
      [(60, [(69160, 69163)]), (60, [(69207, 69221), (69212, 69221)]), (54, []),
      (72, []), (68, []), (42, []),
      (58, []), (66, [(69597, 69623), (69615, 69623)]), (68, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers69691 : Covered 69691 70207 := by
  have data : checkBand 69691
      [(72, []), (70, []), (66, [(69875, 69877), (69888, 69899)]),
      (60, []), (60, []), (60, []),
      (62, [(70092, 70099), (70119, 70121)]), (66, [(70150, 70157), (70176, 70177), (70180, 70181)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers70207 : Covered 70207 70729 := by
  have data : checkBand 70207
      [(64, [(70262, 70271)]), (56, [(70312, 70313)]), (66, [(70357, 70373)]),
      (66, [(70455, 70457)]), (70, []), (60, []),
      (68, []), (72, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers70729 : Covered 70729 71263 := by
  have data : checkBand 70729
      [(64, []), (60, [(70805, 70823)]), (68, []),
      (70, []), (68, []), (70, [(71064, 71069)]),
      (62, []), (72, [(71208, 71209)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers71263 : Covered 71263 71789 := by
  have data : checkBand 71263
      [(70, []), (66, [(71340, 71341)]), (72, [(71422, 71429), (71442, 71443)]),
      (66, [(71487, 71503)]), (60, []), (66, [(71656, 71663)]),
      (56, [(71687, 71693)]), (70, [(71760, 71761)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers71789 : Covered 71789 72353 := by
  have data : checkBand 71789
      [(72, []), (72, []), (66, []),
      (54, [(72000, 72019)]), (56, []), (64, [(72171, 72173)]),
      (56, []), (58, []), (66, [(72292, 72307), (72326, 72337)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers72353 : Covered 72353 72869 := by
  have data : checkBand 72353
      [(68, [(72369, 72379)]), (72, [(72427, 72431)]), (66, []),
      (64, []), (66, []), (50, []),
      (58, []), (72, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers72869 : Covered 72869 73387 := by
  have data : checkBand 72869
      [(68, []), (72, []), (70, [(73036, 73037)]),
      (62, []), (48, [(73164, 73181), (73167, 73181)]), (70, []),
      (72, [(73272, 73277)]), (56, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers73387 : Covered 73387 73907 := by
  have data : checkBand 73387
      [(72, []), (70, [(73500, 73517)]), (68, [(73573, 73583)]),
      (54, []), (70, [(73696, 73699)]), (62, [(73749, 73751)]),
      (66, []), (58, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers73907 : Covered 73907 74419 := by
  have data : checkBand 73907
      [(66, []), (54, []), (72, [(74074, 74077)]),
      (68, []), (64, []), (66, []),
      (66, []), (56, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers74419 : Covered 74419 74959 := by
  have data : checkBand 74419
      [(70, []), (72, [(74536, 74551)]), (62, []),
      (64, []), (72, []), (72, []),
      (72, []), (56, [(74907, 74923)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers74959 : Covered 74959 75479 := by
  have data : checkBand 74959
      [(70, []), (54, []), (66, []),
      (68, [(75153, 75161)]), (72, []), (64, [(75295, 75307), (75313, 75323)]),
      (54, []), (72, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers75479 : Covered 75479 76003 := by
  have data : checkBand 75479
      [(62, []), (70, []), (72, []),
      (60, []), (54, [(75762, 75767)]), (72, [(75809, 75821), (75810, 75821)]),
      (72, []), (62, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers76003 : Covered 76003 76511 := by
  have data : checkBand 76003
      [(36, []), (64, []), (60, []),
      (68, [(76219, 76231)]), (72, []), (66, [(76342, 76343)]),
      (72, [(76440, 76441)]), (70, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers76511 : Covered 76511 77047 := by
  have data : checkBand 76511
      [(68, [(76532, 76537)]), (72, [(76585, 76597), (76608, 76631)]), (66, [(76670, 76673)]),
      (64, []), (66, [(76797, 76801)]), (72, [(76895, 76907)]),
      (72, []), (56, [(77035, 77041)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers77047 : Covered 77047 77563 := by
  have data : checkBand 77047
      [(54, []), (70, []), (72, []),
      (48, []), (68, [(77314, 77317)]), (72, [(77385, 77417)]),
      (60, [(77486, 77489)]), (72, [(77500, 77509)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers77563 : Covered 77563 78121 := by
  have data : checkBand 77563
      [(58, []), (68, []), (72, []),
      (52, [(77787, 77797), (77792, 77797)]), (54, []), (66, []),
      (66, []), (60, []), (62, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers78121 : Covered 78121 78653 := by
  have data : checkBand 78121
      [(72, [(78125, 78137), (78166, 78167)]), (66, [(78228, 78229)]), (58, [(78292, 78301)]),
      (50, []), (72, []), (72, []),
      (72, []), (70, [(78591, 78593), (78625, 78643)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers78653 : Covered 78653 79181 := by
  have data : checkBand 78653
      [(68, [(78720, 78721)]), (70, []), (66, [(78802, 78803), (78812, 78823)]),
      (72, []), (60, []), (54, [(79007, 79031)]),
      (68, []), (70, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers79181 : Covered 79181 79699 := by
  have data : checkBand 79181
      [(60, [(79200, 79201)]), (68, [(79254, 79259)]), (70, []),
      (72, [(79420, 79423)]), (42, []), (68, []),
      (72, []), (66, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers79699 : Covered 79699 80239 := by
  have data : checkBand 79699
      [(70, [(79768, 79769)]), (72, []), (66, []),
      (72, []), (72, []), (60, [(80073, 80077)]),
      (66, []), (62, [(80190, 80191)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers80239 : Covered 80239 80761 := by
  have data : checkBand 80239
      [(70, []), (60, []), (60, []),
      (62, []), (66, [(80500, 80513), (80512, 80513)]), (72, [(80605, 80611)]),
      (72, []), (60, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers80761 : Covered 80761 81307 := by
  have data : checkBand 80761
      [(72, []), (64, []), (66, [(80937, 80953)]),
      (68, []), (70, [(81098, 81101)]), (72, []),
      (66, []), (68, [(81282, 81283)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers81307 : Covered 81307 81839 := by
  have data : checkBand 81307
      [(66, [(81328, 81331)]), (66, [(81405, 81409)]), (70, [(81472, 81509)]),
      (60, [(81567, 81569)]), (68, [(81592, 81611)]), (70, [(81685, 81689)]),
      (66, []), (66, [(81796, 81799)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers81839 : Covered 81839 82351 := by
  have data : checkBand 81839
      [(62, [(81862, 81869)]), (72, []), (66, []),
      (34, [(82041, 82051)]), (68, [(82075, 82129)]), (66, []),
      (72, []), (72, [(82280, 82301), (82320, 82339)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers82351 : Covered 82351 82883 := by
  have data : checkBand 82351
      [(70, []), (72, []), (68, []),
      (72, []), (66, []), (64, []),
      (50, [(82764, 82781)]), (70, [(82824, 82837)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers82883 : Covered 82883 83407 := by
  have data : checkBand 82883
      [(56, []), (70, [(82998, 83003)]), (68, [(83072, 83077)]),
      (60, []), (70, []), (66, [(83248, 83257), (83250, 83257)]),
      (68, [(83317, 83339)]), (66, [(83375, 83383)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers83407 : Covered 83407 83921 := by
  have data : checkBand 83407
      [(70, [(83448, 83449)]), (60, []), (72, []),
      (54, [(83638, 83639)]), (56, []), (72, []),
      (66, [(83824, 83833)]), (64, [(83875, 83891), (83886, 83891)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers83921 : Covered 83921 84463 := by
  have data : checkBand 83921
      [(66, []), (72, []), (72, []),
      (68, []), (64, []), (56, []),
      (72, [(84375, 84377)]), (72, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers84463 : Covered 84463 84991 := by
  have data : checkBand 84463
      [(70, [(84490, 84499)]), (56, [(84535, 84551)]), (70, [(84645, 84649)]),
      (72, [(84694, 84697)]), (62, []), (66, []),
      (60, []), (72, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers84991 : Covered 84991 85523 := by
  have data : checkBand 84991
      [(70, [(85008, 85009)]), (72, []), (68, [(85137, 85147)]),
      (58, []), (72, [(85280, 85297), (85312, 85313)]), (50, [(85376, 85381)]),
      (72, []), (70, [(85484, 85487)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers85523 : Covered 85523 86069 := by
  have data : checkBand 85523
      [(54, []), (66, []), (68, [(85697, 85703)]),
      (70, [(85728, 85733)]), (72, [(85833, 85837)]), (56, []),
      (24, []), (66, []), (70, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers86069 : Covered 86069 86599 := by
  have data : checkBand 86069
      [(68, [(86112, 86113)]), (72, []), (60, []),
      (72, [(86284, 86287)]), (72, [(86376, 86381)]), (64, []),
      (62, []), (60, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers86599 : Covered 86599 87151 := by
  have data : checkBand 86599
      [(30, []), (64, [(86691, 86693)]), (60, []),
      (60, []), (56, []), (70, []),
      (72, [(86944, 86951), (86950, 86951)]), (72, [(87048, 87049)]), (68, [(87125, 87133)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers87151 : Covered 87151 87701 := by
  have data : checkBand 87151
      [(72, []), (70, []), (66, []),
      (68, [(87412, 87421)]), (64, [(87472, 87473)]), (68, [(87535, 87539), (87542, 87547)]),
      (72, []), (70, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers87701 : Covered 87701 88241 := by
  have data : checkBand 87701
      [(66, []), (66, [(87808, 87811)]), (54, []),
      (72, []), (60, [(88000, 88001)]), (60, []),
      (50, []), (48, []), (64, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers88241 : Covered 88241 88801 := by
  have data : checkBand 88241
      [(60, []), (38, []), (72, []),
      (60, []), (52, []), (68, []),
      (72, []), (66, []), (72, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers88801 : Covered 88801 89329 := by
  have data : checkBand 88801
      [(72, [(88816, 88817), (88837, 88843)]), (64, []), (72, []),
      (62, []), (66, [(89100, 89101)]), (72, [(89182, 89189)]),
      (64, []), (56, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers89329 : Covered 89329 89891 := by
  have data : checkBand 89329
      [(70, []), (60, []), (68, []),
      (72, []), (72, [(89667, 89669)]), (18, [(89676, 89681), (89680, 89681)]),
      (70, []), (62, []), (70, [(89870, 89891)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers89891 : Covered 89891 90407 := by
  have data : checkBand 89891
      [(72, [(89914, 89917)]), (68, []), (58, []),
      (60, [(90112, 90121), (90117, 90121)]), (68, []), (72, [(90240, 90247)]),
      (70, [(90312, 90313)]), (48, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers90407 : Covered 90407 90931 := by
  have data : checkBand 90407
      [(66, []), (60, []), (66, []),
      (60, [(90601, 90617), (90625, 90631)]), (72, [(90712, 90731)]), (72, []),
      (60, []), (68, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers90931 : Covered 90931 91433 := by
  have data : checkBand 90931
      [(66, []), (36, [(91000, 91009)]), (66, [(91091, 91097)]),
      (64, []), (66, []), (68, [(91287, 91291)]),
      (72, []), (64, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers91433 : Covered 91433 91969 := by
  have data : checkBand 91433
      [(66, []), (72, []), (68, [(91630, 91631)]),
      (72, []), (70, [(91723, 91733)]), (60, []),
      (68, []), (60, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers91969 : Covered 91969 92507 := by
  have data : checkBand 91969
      [(72, []), (70, [(92046, 92051)]), (68, [(92158, 92173)]),
      (72, [(92235, 92237)]), (66, []), (70, [(92352, 92353)]),
      (72, []), (48, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers92507 : Covered 92507 93059 := by
  have data : checkBand 92507
      [(62, []), (72, []), (66, []),
      (72, []), (70, []), (72, [(92862, 92863), (92872, 92893)]),
      (72, [(92988, 92993)]), (66, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers93059 : Covered 93059 93563 := by
  have data : checkBand 93059
      [(72, [(93060, 93077)]), (68, [(93138, 93139), (93177, 93179), (93184, 93187)]), (64, []),
      (66, []), (54, []), (44, []),
      (70, []), (66, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers93563 : Covered 93563 94079 := by
  have data : checkBand 93563
      [(66, []), (72, [(93632, 93637)]), (62, []),
      (64, []), (66, [(93879, 93887)]), (56, []),
      (60, [(93987, 93997)]), (70, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers94079 : Covered 94079 94613 := by
  have data : checkBand 94079
      [(72, []), (68, []), (72, []),
      (60, []), (70, []), (62, []),
      (64, []), (66, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers94613 : Covered 94613 95153 := by
  have data : checkBand 94613
      [(38, []), (72, [(94720, 94723)]), (70, []),
      (56, []), (58, []), (54, []),
      (66, [(94962, 94993), (94976, 94993), (94990, 94993)]), (66, []), (60, [(95108, 95111), (95140, 95143)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers95153 : Covered 95153 95723 := by
  have data : checkBand 95153
      [(66, []), (68, []), (52, [(95312, 95317)]),
      (62, []), (70, []), (68, []),
      (64, [(95550, 95561)]), (48, []), (72, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers95723 : Covered 95723 96233 := by
  have data : checkBand 95723
      [(68, []), (66, []), (72, []),
      (72, []), (58, []), (38, [(96075, 96079)]),
      (70, []), (66, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers96233 : Covered 96233 96739 := by
  have data : checkBand 96233
      [(60, [(96255, 96259), (96288, 96289)]), (60, []), (66, []),
      (68, []), (70, []), (44, []),
      (70, [(96642, 96643)]), (68, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers96739 : Covered 96739 97241 := by
  have data : checkBand 96739
      [(60, []), (58, []), (54, []),
      (68, [(96937, 96953)]), (60, []), (64, [(97051, 97073)]),
      (68, []), (70, [(97240, 97241)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers97241 : Covered 97241 97777 := by
  have data : checkBand 97241
      [(62, []), (70, []), (68, [(97384, 97387)]),
      (70, []), (72, []), (68, [(97600, 97607)]),
      (60, []), (66, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers97777 : Covered 97777 98323 := by
  have data : checkBand 97777
      [(72, []), (70, []), (68, [(97920, 97927), (97944, 97961)]),
      (70, []), (72, []), (50, []),
      (72, []), (72, [(98315, 98317)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers98323 : Covered 98323 98849 := by
  have data : checkBand 98323
      [(66, []), (70, [(98394, 98407), (98441, 98443)]), (60, []),
      (54, []), (68, [(98600, 98621)]), (72, []),
      (66, [(98728, 98729)]), (70, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers98849 : Covered 98849 99377 := by
  have data : checkBand 98849
      [(62, []), (70, [(98923, 98927)]), (72, [(98982, 98993)]),
      (66, []), (72, []), (68, []),
      (58, []), (60, [])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers99377 : Covered 99377 99901 := by
  have data : checkBand 99377
      [(62, []), (58, [(99456, 99469)]), (66, []),
      (60, []), (66, []), (72, []),
      (72, []), (68, [(99900, 99901)])] = true := by
    decide +kernel
  exact checkBand_sound data

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
private theorem covers99901 : Covered 99901 100003 := by
  have data : checkBand 99901
      [(70, []), (32, [])] = true := by
    decide +kernel
  exact checkBand_sound data

private theorem coverageLevel0Part0 : Covered 4 1123 := Covered.append covers4 covers563
private theorem coverageLevel0Part1 : Covered 1123 2221 := Covered.append covers1123 covers1669
private theorem coverageLevel0Part2 : Covered 2221 3271 := Covered.append covers2221 covers2753
private theorem coverageLevel0Part3 : Covered 3271 4349 := Covered.append covers3271 covers3803
private theorem coverageLevel0Part4 : Covered 4349 5449 := Covered.append covers4349 covers4903
private theorem coverageLevel0Part5 : Covered 5449 6491 := Covered.append covers5449 covers5987
private theorem coverageLevel0Part6 : Covered 6491 7561 := Covered.append covers6491 covers7043
private theorem coverageLevel0Part7 : Covered 7561 8641 := Covered.append covers7561 covers8089
private theorem coverageLevel0Part8 : Covered 8641 9689 := Covered.append covers8641 covers9161
private theorem coverageLevel0Part9 : Covered 9689 10781 := Covered.append covers9689 covers10223
private theorem coverageLevel0Part10 : Covered 10781 11839 := Covered.append covers10781 covers11311
private theorem coverageLevel0Part11 : Covered 11839 12899 := Covered.append covers11839 covers12347
private theorem coverageLevel0Part12 : Covered 12899 13999 := Covered.append covers12899 covers13451
private theorem coverageLevel0Part13 : Covered 13999 15053 := Covered.append covers13999 covers14533
private theorem coverageLevel0Part14 : Covered 15053 16141 := Covered.append covers15053 covers15607
private theorem coverageLevel0Part15 : Covered 16141 17239 := Covered.append covers16141 covers16703
private theorem coverageLevel0Part16 : Covered 17239 18269 := Covered.append covers17239 covers17749
private theorem coverageLevel0Part17 : Covered 18269 19319 := Covered.append covers18269 covers18803
private theorem coverageLevel0Part18 : Covered 19319 20411 := Covered.append covers19319 covers19861
private theorem coverageLevel0Part19 : Covered 20411 21491 := Covered.append covers20411 covers20947
private theorem coverageLevel0Part20 : Covered 21491 22549 := Covered.append covers21491 covers22031
private theorem coverageLevel0Part21 : Covered 22549 23603 := Covered.append covers22549 covers23081
private theorem coverageLevel0Part22 : Covered 23603 24697 := Covered.append covers23603 covers24137
private theorem coverageLevel0Part23 : Covered 24697 25771 := Covered.append covers24697 covers25261
private theorem coverageLevel0Part24 : Covered 25771 26849 := Covered.append covers25771 covers26321
private theorem coverageLevel0Part25 : Covered 26849 27961 := Covered.append covers26849 covers27397
private theorem coverageLevel0Part26 : Covered 27961 29021 := Covered.append covers27961 covers28477
private theorem coverageLevel0Part27 : Covered 29021 30059 := Covered.append covers29021 covers29537
private theorem coverageLevel0Part28 : Covered 30059 31123 := Covered.append covers30059 covers30577
private theorem coverageLevel0Part29 : Covered 31123 32213 := Covered.append covers31123 covers31667
private theorem coverageLevel0Part30 : Covered 32213 33247 := Covered.append covers32213 covers32719
private theorem coverageLevel0Part31 : Covered 33247 34253 := Covered.append covers33247 covers33751
private theorem coverageLevel0Part32 : Covered 34253 35291 := Covered.append covers34253 covers34781
private theorem coverageLevel0Part33 : Covered 35291 36343 := Covered.append covers35291 covers35803
private theorem coverageLevel0Part34 : Covered 36343 37409 := Covered.append covers36343 covers36877
private theorem coverageLevel0Part35 : Covered 37409 38501 := Covered.append covers37409 covers37967
private theorem coverageLevel0Part36 : Covered 38501 39581 := Covered.append covers38501 covers39047
private theorem coverageLevel0Part37 : Covered 39581 40627 := Covered.append covers39581 covers40111
private theorem coverageLevel0Part38 : Covered 40627 41687 := Covered.append covers40627 covers41149
private theorem coverageLevel0Part39 : Covered 41687 42787 := Covered.append covers41687 covers42227
private theorem coverageLevel0Part40 : Covered 42787 43853 := Covered.append covers42787 covers43331
private theorem coverageLevel0Part41 : Covered 43853 44887 := Covered.append covers43853 covers44357
private theorem coverageLevel0Part42 : Covered 44887 45893 := Covered.append covers44887 covers45389
private theorem coverageLevel0Part43 : Covered 45893 46957 := Covered.append covers45893 covers46451
private theorem coverageLevel0Part44 : Covered 46957 48049 := Covered.append covers46957 covers47501
private theorem coverageLevel0Part45 : Covered 48049 49081 := Covered.append covers48049 covers48563
private theorem coverageLevel0Part46 : Covered 49081 50131 := Covered.append covers49081 covers49613
private theorem coverageLevel0Part47 : Covered 50131 51203 := Covered.append covers50131 covers50671
private theorem coverageLevel0Part48 : Covered 51203 52259 := Covered.append covers51203 covers51721
private theorem coverageLevel0Part49 : Covered 52259 53299 := Covered.append covers52259 covers52783
private theorem coverageLevel0Part50 : Covered 53299 54347 := Covered.append covers53299 covers53831
private theorem coverageLevel0Part51 : Covered 54347 55411 := Covered.append covers54347 covers54869
private theorem coverageLevel0Part52 : Covered 55411 56453 := Covered.append covers55411 covers55933
private theorem coverageLevel0Part53 : Covered 56453 57529 := Covered.append covers56453 covers56983
private theorem coverageLevel0Part54 : Covered 57529 58579 := Covered.append covers57529 covers58073
private theorem coverageLevel0Part55 : Covered 58579 59611 := Covered.append covers58579 covers59093
private theorem coverageLevel0Part56 : Covered 59611 60661 := Covered.append covers59611 covers60161
private theorem coverageLevel0Part57 : Covered 60661 61703 := Covered.append covers60661 covers61169
private theorem coverageLevel0Part58 : Covered 61703 62753 := Covered.append covers61703 covers62213
private theorem coverageLevel0Part59 : Covered 62753 63823 := Covered.append covers62753 covers63317
private theorem coverageLevel0Part60 : Covered 63823 64879 := Covered.append covers63823 covers64373
private theorem coverageLevel0Part61 : Covered 64879 65921 := Covered.append covers64879 covers65393
private theorem coverageLevel0Part62 : Covered 65921 66959 := Covered.append covers65921 covers66431
private theorem coverageLevel0Part63 : Covered 66959 68023 := Covered.append covers66959 covers67481
private theorem coverageLevel0Part64 : Covered 68023 69143 := Covered.append covers68023 covers68581
private theorem coverageLevel0Part65 : Covered 69143 70207 := Covered.append covers69143 covers69691
private theorem coverageLevel0Part66 : Covered 70207 71263 := Covered.append covers70207 covers70729
private theorem coverageLevel0Part67 : Covered 71263 72353 := Covered.append covers71263 covers71789
private theorem coverageLevel0Part68 : Covered 72353 73387 := Covered.append covers72353 covers72869
private theorem coverageLevel0Part69 : Covered 73387 74419 := Covered.append covers73387 covers73907
private theorem coverageLevel0Part70 : Covered 74419 75479 := Covered.append covers74419 covers74959
private theorem coverageLevel0Part71 : Covered 75479 76511 := Covered.append covers75479 covers76003
private theorem coverageLevel0Part72 : Covered 76511 77563 := Covered.append covers76511 covers77047
private theorem coverageLevel0Part73 : Covered 77563 78653 := Covered.append covers77563 covers78121
private theorem coverageLevel0Part74 : Covered 78653 79699 := Covered.append covers78653 covers79181
private theorem coverageLevel0Part75 : Covered 79699 80761 := Covered.append covers79699 covers80239
private theorem coverageLevel0Part76 : Covered 80761 81839 := Covered.append covers80761 covers81307
private theorem coverageLevel0Part77 : Covered 81839 82883 := Covered.append covers81839 covers82351
private theorem coverageLevel0Part78 : Covered 82883 83921 := Covered.append covers82883 covers83407
private theorem coverageLevel0Part79 : Covered 83921 84991 := Covered.append covers83921 covers84463
private theorem coverageLevel0Part80 : Covered 84991 86069 := Covered.append covers84991 covers85523
private theorem coverageLevel0Part81 : Covered 86069 87151 := Covered.append covers86069 covers86599
private theorem coverageLevel0Part82 : Covered 87151 88241 := Covered.append covers87151 covers87701
private theorem coverageLevel0Part83 : Covered 88241 89329 := Covered.append covers88241 covers88801
private theorem coverageLevel0Part84 : Covered 89329 90407 := Covered.append covers89329 covers89891
private theorem coverageLevel0Part85 : Covered 90407 91433 := Covered.append covers90407 covers90931
private theorem coverageLevel0Part86 : Covered 91433 92507 := Covered.append covers91433 covers91969
private theorem coverageLevel0Part87 : Covered 92507 93563 := Covered.append covers92507 covers93059
private theorem coverageLevel0Part88 : Covered 93563 94613 := Covered.append covers93563 covers94079
private theorem coverageLevel0Part89 : Covered 94613 95723 := Covered.append covers94613 covers95153
private theorem coverageLevel0Part90 : Covered 95723 96739 := Covered.append covers95723 covers96233
private theorem coverageLevel0Part91 : Covered 96739 97777 := Covered.append covers96739 covers97241
private theorem coverageLevel0Part92 : Covered 97777 98849 := Covered.append covers97777 covers98323
private theorem coverageLevel0Part93 : Covered 98849 99901 := Covered.append covers98849 covers99377
private theorem coverageLevel1Part0 : Covered 4 2221 := Covered.append coverageLevel0Part0 coverageLevel0Part1
private theorem coverageLevel1Part1 : Covered 2221 4349 := Covered.append coverageLevel0Part2 coverageLevel0Part3
private theorem coverageLevel1Part2 : Covered 4349 6491 := Covered.append coverageLevel0Part4 coverageLevel0Part5
private theorem coverageLevel1Part3 : Covered 6491 8641 := Covered.append coverageLevel0Part6 coverageLevel0Part7
private theorem coverageLevel1Part4 : Covered 8641 10781 := Covered.append coverageLevel0Part8 coverageLevel0Part9
private theorem coverageLevel1Part5 : Covered 10781 12899 := Covered.append coverageLevel0Part10 coverageLevel0Part11
private theorem coverageLevel1Part6 : Covered 12899 15053 := Covered.append coverageLevel0Part12 coverageLevel0Part13
private theorem coverageLevel1Part7 : Covered 15053 17239 := Covered.append coverageLevel0Part14 coverageLevel0Part15
private theorem coverageLevel1Part8 : Covered 17239 19319 := Covered.append coverageLevel0Part16 coverageLevel0Part17
private theorem coverageLevel1Part9 : Covered 19319 21491 := Covered.append coverageLevel0Part18 coverageLevel0Part19
private theorem coverageLevel1Part10 : Covered 21491 23603 := Covered.append coverageLevel0Part20 coverageLevel0Part21
private theorem coverageLevel1Part11 : Covered 23603 25771 := Covered.append coverageLevel0Part22 coverageLevel0Part23
private theorem coverageLevel1Part12 : Covered 25771 27961 := Covered.append coverageLevel0Part24 coverageLevel0Part25
private theorem coverageLevel1Part13 : Covered 27961 30059 := Covered.append coverageLevel0Part26 coverageLevel0Part27
private theorem coverageLevel1Part14 : Covered 30059 32213 := Covered.append coverageLevel0Part28 coverageLevel0Part29
private theorem coverageLevel1Part15 : Covered 32213 34253 := Covered.append coverageLevel0Part30 coverageLevel0Part31
private theorem coverageLevel1Part16 : Covered 34253 36343 := Covered.append coverageLevel0Part32 coverageLevel0Part33
private theorem coverageLevel1Part17 : Covered 36343 38501 := Covered.append coverageLevel0Part34 coverageLevel0Part35
private theorem coverageLevel1Part18 : Covered 38501 40627 := Covered.append coverageLevel0Part36 coverageLevel0Part37
private theorem coverageLevel1Part19 : Covered 40627 42787 := Covered.append coverageLevel0Part38 coverageLevel0Part39
private theorem coverageLevel1Part20 : Covered 42787 44887 := Covered.append coverageLevel0Part40 coverageLevel0Part41
private theorem coverageLevel1Part21 : Covered 44887 46957 := Covered.append coverageLevel0Part42 coverageLevel0Part43
private theorem coverageLevel1Part22 : Covered 46957 49081 := Covered.append coverageLevel0Part44 coverageLevel0Part45
private theorem coverageLevel1Part23 : Covered 49081 51203 := Covered.append coverageLevel0Part46 coverageLevel0Part47
private theorem coverageLevel1Part24 : Covered 51203 53299 := Covered.append coverageLevel0Part48 coverageLevel0Part49
private theorem coverageLevel1Part25 : Covered 53299 55411 := Covered.append coverageLevel0Part50 coverageLevel0Part51
private theorem coverageLevel1Part26 : Covered 55411 57529 := Covered.append coverageLevel0Part52 coverageLevel0Part53
private theorem coverageLevel1Part27 : Covered 57529 59611 := Covered.append coverageLevel0Part54 coverageLevel0Part55
private theorem coverageLevel1Part28 : Covered 59611 61703 := Covered.append coverageLevel0Part56 coverageLevel0Part57
private theorem coverageLevel1Part29 : Covered 61703 63823 := Covered.append coverageLevel0Part58 coverageLevel0Part59
private theorem coverageLevel1Part30 : Covered 63823 65921 := Covered.append coverageLevel0Part60 coverageLevel0Part61
private theorem coverageLevel1Part31 : Covered 65921 68023 := Covered.append coverageLevel0Part62 coverageLevel0Part63
private theorem coverageLevel1Part32 : Covered 68023 70207 := Covered.append coverageLevel0Part64 coverageLevel0Part65
private theorem coverageLevel1Part33 : Covered 70207 72353 := Covered.append coverageLevel0Part66 coverageLevel0Part67
private theorem coverageLevel1Part34 : Covered 72353 74419 := Covered.append coverageLevel0Part68 coverageLevel0Part69
private theorem coverageLevel1Part35 : Covered 74419 76511 := Covered.append coverageLevel0Part70 coverageLevel0Part71
private theorem coverageLevel1Part36 : Covered 76511 78653 := Covered.append coverageLevel0Part72 coverageLevel0Part73
private theorem coverageLevel1Part37 : Covered 78653 80761 := Covered.append coverageLevel0Part74 coverageLevel0Part75
private theorem coverageLevel1Part38 : Covered 80761 82883 := Covered.append coverageLevel0Part76 coverageLevel0Part77
private theorem coverageLevel1Part39 : Covered 82883 84991 := Covered.append coverageLevel0Part78 coverageLevel0Part79
private theorem coverageLevel1Part40 : Covered 84991 87151 := Covered.append coverageLevel0Part80 coverageLevel0Part81
private theorem coverageLevel1Part41 : Covered 87151 89329 := Covered.append coverageLevel0Part82 coverageLevel0Part83
private theorem coverageLevel1Part42 : Covered 89329 91433 := Covered.append coverageLevel0Part84 coverageLevel0Part85
private theorem coverageLevel1Part43 : Covered 91433 93563 := Covered.append coverageLevel0Part86 coverageLevel0Part87
private theorem coverageLevel1Part44 : Covered 93563 95723 := Covered.append coverageLevel0Part88 coverageLevel0Part89
private theorem coverageLevel1Part45 : Covered 95723 97777 := Covered.append coverageLevel0Part90 coverageLevel0Part91
private theorem coverageLevel1Part46 : Covered 97777 99901 := Covered.append coverageLevel0Part92 coverageLevel0Part93
private theorem coverageLevel2Part0 : Covered 4 4349 := Covered.append coverageLevel1Part0 coverageLevel1Part1
private theorem coverageLevel2Part1 : Covered 4349 8641 := Covered.append coverageLevel1Part2 coverageLevel1Part3
private theorem coverageLevel2Part2 : Covered 8641 12899 := Covered.append coverageLevel1Part4 coverageLevel1Part5
private theorem coverageLevel2Part3 : Covered 12899 17239 := Covered.append coverageLevel1Part6 coverageLevel1Part7
private theorem coverageLevel2Part4 : Covered 17239 21491 := Covered.append coverageLevel1Part8 coverageLevel1Part9
private theorem coverageLevel2Part5 : Covered 21491 25771 := Covered.append coverageLevel1Part10 coverageLevel1Part11
private theorem coverageLevel2Part6 : Covered 25771 30059 := Covered.append coverageLevel1Part12 coverageLevel1Part13
private theorem coverageLevel2Part7 : Covered 30059 34253 := Covered.append coverageLevel1Part14 coverageLevel1Part15
private theorem coverageLevel2Part8 : Covered 34253 38501 := Covered.append coverageLevel1Part16 coverageLevel1Part17
private theorem coverageLevel2Part9 : Covered 38501 42787 := Covered.append coverageLevel1Part18 coverageLevel1Part19
private theorem coverageLevel2Part10 : Covered 42787 46957 := Covered.append coverageLevel1Part20 coverageLevel1Part21
private theorem coverageLevel2Part11 : Covered 46957 51203 := Covered.append coverageLevel1Part22 coverageLevel1Part23
private theorem coverageLevel2Part12 : Covered 51203 55411 := Covered.append coverageLevel1Part24 coverageLevel1Part25
private theorem coverageLevel2Part13 : Covered 55411 59611 := Covered.append coverageLevel1Part26 coverageLevel1Part27
private theorem coverageLevel2Part14 : Covered 59611 63823 := Covered.append coverageLevel1Part28 coverageLevel1Part29
private theorem coverageLevel2Part15 : Covered 63823 68023 := Covered.append coverageLevel1Part30 coverageLevel1Part31
private theorem coverageLevel2Part16 : Covered 68023 72353 := Covered.append coverageLevel1Part32 coverageLevel1Part33
private theorem coverageLevel2Part17 : Covered 72353 76511 := Covered.append coverageLevel1Part34 coverageLevel1Part35
private theorem coverageLevel2Part18 : Covered 76511 80761 := Covered.append coverageLevel1Part36 coverageLevel1Part37
private theorem coverageLevel2Part19 : Covered 80761 84991 := Covered.append coverageLevel1Part38 coverageLevel1Part39
private theorem coverageLevel2Part20 : Covered 84991 89329 := Covered.append coverageLevel1Part40 coverageLevel1Part41
private theorem coverageLevel2Part21 : Covered 89329 93563 := Covered.append coverageLevel1Part42 coverageLevel1Part43
private theorem coverageLevel2Part22 : Covered 93563 97777 := Covered.append coverageLevel1Part44 coverageLevel1Part45
private theorem coverageLevel2Part23 : Covered 97777 100003 := Covered.append coverageLevel1Part46 covers99901
private theorem coverageLevel3Part0 : Covered 4 8641 := Covered.append coverageLevel2Part0 coverageLevel2Part1
private theorem coverageLevel3Part1 : Covered 8641 17239 := Covered.append coverageLevel2Part2 coverageLevel2Part3
private theorem coverageLevel3Part2 : Covered 17239 25771 := Covered.append coverageLevel2Part4 coverageLevel2Part5
private theorem coverageLevel3Part3 : Covered 25771 34253 := Covered.append coverageLevel2Part6 coverageLevel2Part7
private theorem coverageLevel3Part4 : Covered 34253 42787 := Covered.append coverageLevel2Part8 coverageLevel2Part9
private theorem coverageLevel3Part5 : Covered 42787 51203 := Covered.append coverageLevel2Part10 coverageLevel2Part11
private theorem coverageLevel3Part6 : Covered 51203 59611 := Covered.append coverageLevel2Part12 coverageLevel2Part13
private theorem coverageLevel3Part7 : Covered 59611 68023 := Covered.append coverageLevel2Part14 coverageLevel2Part15
private theorem coverageLevel3Part8 : Covered 68023 76511 := Covered.append coverageLevel2Part16 coverageLevel2Part17
private theorem coverageLevel3Part9 : Covered 76511 84991 := Covered.append coverageLevel2Part18 coverageLevel2Part19
private theorem coverageLevel3Part10 : Covered 84991 93563 := Covered.append coverageLevel2Part20 coverageLevel2Part21
private theorem coverageLevel3Part11 : Covered 93563 100003 := Covered.append coverageLevel2Part22 coverageLevel2Part23
private theorem coverageLevel4Part0 : Covered 4 17239 := Covered.append coverageLevel3Part0 coverageLevel3Part1
private theorem coverageLevel4Part1 : Covered 17239 34253 := Covered.append coverageLevel3Part2 coverageLevel3Part3
private theorem coverageLevel4Part2 : Covered 34253 51203 := Covered.append coverageLevel3Part4 coverageLevel3Part5
private theorem coverageLevel4Part3 : Covered 51203 68023 := Covered.append coverageLevel3Part6 coverageLevel3Part7
private theorem coverageLevel4Part4 : Covered 68023 84991 := Covered.append coverageLevel3Part8 coverageLevel3Part9
private theorem coverageLevel4Part5 : Covered 84991 100003 := Covered.append coverageLevel3Part10 coverageLevel3Part11
private theorem coverageLevel5Part0 : Covered 4 34253 := Covered.append coverageLevel4Part0 coverageLevel4Part1
private theorem coverageLevel5Part1 : Covered 34253 68023 := Covered.append coverageLevel4Part2 coverageLevel4Part3
private theorem coverageLevel5Part2 : Covered 68023 100003 := Covered.append coverageLevel4Part4 coverageLevel4Part5
private theorem coverageLevel6Part0 : Covered 4 68023 := Covered.append coverageLevel5Part0 coverageLevel5Part1
private theorem coverageLevel7Part0 : Covered 4 100003 := Covered.append coverageLevel6Part0 coverageLevel5Part2

theorem allBases : Covered 4 100003 := coverageLevel7Part0

end Erdos931Far

open Finset Erdos931Far in
theorem OMA.solution : OMA.R_Erdos931_erdos_931_variants_exists_prime_R3_H1_R1.H2 := by
  intro k₁ k₂ n₁ n₂ hmin hlen hbase hcap _hsep hfarstart hleft hright hfar _hhit same
  have h₃ : 3 ≤ k₁ := hmin.trans hlen
  have hn : 4 ≤ n₁ := by omega
  obtain ⟨q, hq, hqcap, qp, evidence⟩ := allBases n₁ hn (by omega)
  have hlimit := in_window_of_prime hq qp hleft
  rcases evidence with ((hzero | hsmooth) | hw) | special
  · omega
  · have sat := support_forces_smooth hn hcap (by omega) hfarstart hfar same
    have noSat : ¬ (n₁ ∣ lowSaturation ∧ 2 * n₁ + 1 ∣ highSaturation) :=
      of_decide_eq_true hsmooth
    exact noSat (by simpa only [lowSaturation_eq, highSaturation_eq] using sat)
  · exact right_check_excludes (by omega) hfarstart hfar hright (missingRight_sound hw) same
  · obtain ⟨q', hq', qp', checked⟩ := exceptional_sound special
    obtain ⟨upper, hu, hcases⟩ := checked k₁ h₃ (in_window_of_prime hq' qp' hleft)
    rcases hcases with right | left
    · exact right_check_excludes hu hfarstart hfar hright right same
    · exact left_check_excludes hu hbase hlen hfarstart hfar left same
