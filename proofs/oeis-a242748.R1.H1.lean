import OMAReductions.R_oeis_a242748_R1

-- Step oeis-a242748.R1.H1: hypothesis H1 of reduction oeis-a242748.R1
-- Credit: @pankajarm (maha1)
-- Certified 145-element primitive-root additive basis covering 2..3000 via
-- single-pass prime rank counting, modular order certificates, and bitmask sumset coverage.

namespace OMA_oeis_a242748_R1_H1

open OMA.S_oeis_a242748

/-! ### Part 1: Fast `pow2` and small primality decision (`≤ 14000`) -/

private def powNatGo : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      let acc' := match Nat.beq (e % 2) 1 with | true => acc * b | false => acc
      powNatGo fuel (b * b) (e / 2) acc'

private def pow2 (e : ℕ) : ℕ := powNatGo 20 2 e 1

private lemma powNatGo_sound : ∀ fuel b e acc : ℕ, e < 2 ^ fuel →
    powNatGo fuel b e acc = acc * b ^ e
  | 0, _, e, acc, he => by
    have : e = 0 := by omega
    subst this; simp [powNatGo]
  | fuel + 1, b, e, acc, he => by
    unfold powNatGo
    cases h0 : Nat.beq e 0
    · have he0 : e ≠ 0 := fun h => by simp [h] at h0
      dsimp only
      have hdiv : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he; omega
      cases hm : Nat.beq (e % 2) 1
      · have hmod : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => by simp [h] at hm
          omega
        dsimp only
        rw [powNatGo_sound fuel (b * b) (e / 2) acc hdiv]
        have he_eq : e = 2 * (e / 2) := by omega
        conv_rhs => rw [he_eq, pow_mul, sq]
      · have hmod : e % 2 = 1 := Nat.beq_eq.mp hm
        dsimp only
        rw [powNatGo_sound fuel (b * b) (e / 2) (acc * b) hdiv]
        have he_eq : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [he_eq, pow_succ, pow_mul, sq]
        ring
    · have : e = 0 := Nat.beq_eq.mp h0
      subst this; simp

private lemma pow2_eq (e : ℕ) (he : e < 2 ^ 20) : pow2 e = 2 ^ e := by
  simpa [pow2] using powNatGo_sound 20 2 e 1 he

private def isPrimeOddGo (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if Nat.blt n (d * d) then true
    else if Nat.beq (n % d) 0 then false
    else isPrimeOddGo n fuel (d + 2)

private def isPrimeSmall (n : ℕ) : Bool :=
  if Nat.blt n 2 then false
  else if Nat.beq n 2 then true
  else if Nat.beq (n % 2) 0 then false
  else isPrimeOddGo n 60 3

private lemma isPrimeOddGo_true (n : ℕ) (hn2 : 2 ≤ n) (hodd : ¬ 2 ∣ n) :
    ∀ fuel d : ℕ, Odd d → 3 ≤ d → (∀ m : ℕ, 2 ≤ m → m < d → ¬ m ∣ n) →
      isPrimeOddGo n fuel d = true → n.Prime
  | 0, _, _, _, _, h => by simp [isPrimeOddGo] at h
  | fuel + 1, d, hd_odd, hd3, hno, h => by
    unfold isPrimeOddGo at h
    by_cases hlt : Nat.blt n (d * d) = true
    · have hnd : n < d * d := Nat.blt_eq.mp hlt
      rw [Nat.prime_def]
      refine ⟨hn2, fun m hm => ?_⟩
      by_cases hm0 : m = 0
      · subst hm0; simp at hm; omega
      by_cases hm1 : m = 1
      · exact Or.inl hm1
      have hm2 : 2 ≤ m := by omega
      by_cases hmd : m < d
      · exact False.elim (hno m hm2 hmd hm)
      · have hq_dvd : n / m ∣ n := Nat.div_dvd_of_dvd hm
        have hq_lt : n / m < d := by
          by_contra! hge
          have h1 : d * d ≤ m * (n / m) := Nat.mul_le_mul (by omega) hge
          rw [Nat.mul_div_cancel' hm] at h1
          omega
        by_cases hq1 : n / m = 1
        · right
          have := Nat.mul_div_cancel' hm
          rw [hq1, mul_one] at this
          exact this
        · have hq0 : n / m ≠ 0 := by
            intro hz
            have := Nat.mul_div_cancel' hm
            rw [hz, mul_zero] at this
            omega
          have hq2 : 2 ≤ n / m := by
            have hge0 : 0 ≤ n / m := Nat.zero_le _
            rcases Nat.eq_zero_or_pos (n / m) with h0 | hpos
            · exact False.elim (hq0 h0)
            · omega
          exact False.elim (hno (n / m) hq2 hq_lt hq_dvd)
    · rw [if_neg hlt] at h
      by_cases hdvd : Nat.beq (n % d) 0 = true
      · rw [if_pos hdvd] at h; cases h
      · rw [if_neg hdvd] at h
        have hndvd : ¬ d ∣ n := by
          intro hd'
          exact hdvd (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd'))
        have hndvd1 : ¬ (d + 1) ∣ n := by
          intro h1
          rcases hd_odd with ⟨t, ht⟩
          have h2d : 2 ∣ d + 1 := ⟨t + 1, by omega⟩
          exact hodd (dvd_trans h2d h1)
        refine isPrimeOddGo_true n hn2 hodd fuel (d + 2) (by rcases hd_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩) (by omega) ?_ h
        intro m hm2 hmlt
        by_cases h1 : m < d
        · exact hno m hm2 h1
        · by_cases h2 : m = d
          · subst h2; exact hndvd
          · have h3 : m = d + 1 := by omega
            subst h3; exact hndvd1

private lemma isPrimeOddGo_false (n : ℕ) :
    ∀ fuel d : ℕ, 3 ≤ d → n < (d + 2 * fuel) ^ 2 →
      isPrimeOddGo n (fuel + 1) d = false → ¬ n.Prime
  | 0, d, _, hlt, h => by
    unfold isPrimeOddGo at h
    have hlt' : Nat.blt n (d * d) = true := Nat.blt_eq.mpr (by nlinarith)
    rw [if_pos hlt'] at h; cases h
  | fuel + 1, d, hd3, hlt, h => by
    unfold isPrimeOddGo at h
    by_cases h1 : Nat.blt n (d * d) = true
    · rw [if_pos h1] at h; cases h
    · rw [if_neg h1] at h
      have hge : d * d ≤ n := by
        have : ¬ n < d * d := fun hc => h1 (Nat.blt_eq.mpr hc)
        omega
      by_cases h2 : Nat.beq (n % d) 0 = true
      · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h2)
        intro hp
        rcases hp.eq_one_or_self_of_dvd d hdvd with h_eq | h_eq
        · omega
        · nlinarith
      · rw [if_neg h2] at h
        refine isPrimeOddGo_false n fuel (d + 2) (by omega) ?_ h
        have : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
        rwa [this]

private lemma isPrimeSmall_iff {n : ℕ} (hn : n ≤ 14000) :
    isPrimeSmall n = true ↔ n.Prime := by
  constructor
  · intro h
    unfold isPrimeSmall at h
    by_cases h1 : Nat.blt n 2 = true
    · rw [if_pos h1] at h; cases h
    · rw [if_neg h1] at h
      have hn2 : 2 ≤ n := by
        have : ¬ n < 2 := fun hc => h1 (Nat.blt_eq.mpr hc)
        omega
      by_cases h2 : Nat.beq n 2 = true
      · rw [Nat.beq_eq.mp h2]; exact Nat.prime_two
      · rw [if_neg h2] at h
        by_cases h3 : Nat.beq (n % 2) 0 = true
        · rw [if_pos h3] at h; cases h
        · rw [if_neg h3] at h
          have hodd : ¬ 2 ∣ n := fun hd => h3 (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
          refine isPrimeOddGo_true n hn2 hodd 60 3 ⟨1, by omega⟩ (by omega) ?_ h
          intro m hm2 hmlt
          have : m = 2 := by omega
          subst this; exact hodd
  · intro hp
    by_contra hne
    have hf : isPrimeSmall n = false := by cases hb : isPrimeSmall n <;> simp_all
    unfold isPrimeSmall at hf
    have h1 : ¬ Nat.blt n 2 = true := by
      intro hb; have := Nat.blt_eq.mp hb; have := hp.two_le; omega
    rw [if_neg h1] at hf
    by_cases h2 : Nat.beq n 2 = true
    · rw [if_pos h2] at hf; cases hf
    · rw [if_neg h2] at hf
      have hne2 : n ≠ 2 := fun hc => h2 (Nat.beq_eq.mpr hc)
      by_cases h3 : Nat.beq (n % 2) 0 = true
      · have hd2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h3)
        rcases hp.eq_one_or_self_of_dvd 2 hd2 with h' | h' <;> omega
      · rw [if_neg h3] at hf
        exact isPrimeOddGo_false n 59 3 (by omega) (by omega) hf hp

/-! ### Part 2: Modular exponentiation and primitive root certificates -/

private def powModGo (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      let acc' := match Nat.beq (e % 2) 1 with | true => (acc * b) % m | false => acc
      powModGo m fuel ((b * b) % m) (e / 2) acc'

private def powMod (b e m : ℕ) : ℕ :=
  powModGo m 20 (b % m) e (1 % m)

private lemma powModGo_sound (m : ℕ) :
    ∀ fuel b e acc : ℕ, e < 2 ^ fuel →
      powModGo m fuel b e acc % m = (acc * b ^ e) % m
  | 0, _, e, acc, he => by
    have : e = 0 := by omega
    subst this; simp [powModGo]
  | fuel + 1, b, e, acc, he => by
    unfold powModGo
    cases h0 : Nat.beq e 0
    · dsimp only
      have hdiv : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      cases hm : Nat.beq (e % 2) 1
      · have hmod : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => by simp [h] at hm
          omega
        dsimp only
        rw [powModGo_sound m fuel ((b * b) % m) (e / 2) acc hdiv]
        have he_eq : e = 2 * (e / 2) := by omega
        calc (acc * ((b * b) % m) ^ (e / 2)) % m
            = (acc * (b * b) ^ (e / 2)) % m := by
                rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          _ = (acc * b ^ e) % m := by
                conv_rhs => rw [he_eq, pow_mul, sq]
      · have hmod : e % 2 = 1 := Nat.beq_eq.mp hm
        dsimp only
        rw [powModGo_sound m fuel ((b * b) % m) (e / 2) ((acc * b) % m) hdiv]
        have he_eq : e = 2 * (e / 2) + 1 := by omega
        calc ((acc * b) % m * ((b * b) % m) ^ (e / 2)) % m
            = ((acc * b) * (b * b) ^ (e / 2)) % m := by
                rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          _ = (acc * b ^ e) % m := by
                congr 1
                have hsq : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by rw [← sq, ← pow_mul]
                rw [hsq]
                conv_rhs => rw [he_eq, pow_succ]
                ring
    · have : e = 0 := Nat.beq_eq.mp h0
      subst this; simp

private lemma powMod_eq (b e m : ℕ) (he : e < 2 ^ 20) :
    powMod b e m % m = (b ^ e) % m := by
  unfold powMod
  rw [powModGo_sound m 20 (b % m) e (1 % m) he]
  rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]

private def stripFactor (r : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n =>
    if Nat.beq (n % r) 0 then stripFactor r fuel (n / r) else n

private def stripAll : List ℕ → ℕ → ℕ
  | [], n => n
  | r :: rest, n => stripAll rest (stripFactor r 20 n)

private def allPrimeSmallLe (p : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rest => Nat.ble r p && isPrimeSmall r && allPrimeSmallLe p rest

private lemma stripFactor_dvd_iff (r : ℕ) (hr : r.Prime) :
    ∀ fuel n p : ℕ, p.Prime → p ≠ r → (p ∣ stripFactor r fuel n ↔ p ∣ n)
  | 0, _, _, _, _ => Iff.rfl
  | fuel + 1, n, p, hp, hne => by
    unfold stripFactor
    by_cases h0 : Nat.beq (n % r) 0 = true
    · rw [if_pos h0]
      have hrdvd : r ∣ n := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h0)
      rw [stripFactor_dvd_iff r hr fuel (n / r) p hp hne]
      constructor
      · exact fun h => dvd_trans h (Nat.div_dvd_of_dvd hrdvd)
      · intro hpn
        have hmul : r * (n / r) = n := Nat.mul_div_cancel' hrdvd
        rw [← hmul] at hpn
        rcases hp.dvd_mul.mp hpn with hpr | hpd
        · exact False.elim (hne (by rcases hr.eq_one_or_self_of_dvd p hpr with h1 | h2; exact False.elim (hp.ne_one h1); exact h2))
        · exact hpd
    · rw [if_neg h0]

private lemma prime_dvd_of_stripAll_eq_one :
    ∀ (pfs : List ℕ) (n q : ℕ),
      (∀ r ∈ pfs, r.Prime) → q.Prime → q ∣ n → stripAll pfs n = 1 → q ∈ pfs
  | [], n, q, _, hq, hdvd, h1 => by
    simp [stripAll] at h1
    subst h1
    exact False.elim (hq.ne_one (Nat.dvd_one.mp hdvd))
  | r :: rest, n, q, hpr, hq, hdvd, h1 => by
    simp only [List.mem_cons]
    by_cases hqr : q = r
    · exact Or.inl hqr
    · right
      have hr : r.Prime := hpr r (by simp)
      have hdvd' : q ∣ stripFactor r 20 n := (stripFactor_dvd_iff r hr 20 n q hq hqr).mpr hdvd
      exact prime_dvd_of_stripAll_eq_one rest (stripFactor r 20 n) q
        (fun x hx => hpr x (by simp [hx])) hq hdvd' h1

private def checkOrders (k p pm1 : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rest =>
    if Nat.beq (powMod k (pm1 / r) p) 1 then false
    else checkOrders k p pm1 rest

private def checkPrimRoot (k p : ℕ) (pfs : List ℕ) : Bool :=
  Nat.blt 0 k &&
  Nat.blt 0 (k % p) &&
  allPrimeSmallLe p pfs &&
  Nat.beq (stripAll pfs (p - 1)) 1 &&
  checkOrders k p (p - 1) pfs

private lemma allPrimeSmallLe_sound (p : ℕ) (hp : p ≤ 14000) :
    ∀ pfs : List ℕ, allPrimeSmallLe p pfs = true → ∀ r ∈ pfs, r.Prime
  | [], _, _, hr => by simp at hr
  | r :: rest, h, x, hx => by
    unfold allPrimeSmallLe at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact (isPrimeSmall_iff (le_trans h.1.1 hp)).mp h.1.2
    · exact allPrimeSmallLe_sound p hp rest h.2 x hmem

private lemma checkOrders_sound (k p pm1 : ℕ) :
    ∀ pfs : List ℕ, checkOrders k p pm1 pfs = true →
      ∀ r ∈ pfs, powMod k (pm1 / r) p ≠ 1
  | [], _, _, hr => by simp at hr
  | r :: rest, h, x, hx => by
    unfold checkOrders at h
    by_cases h1 : Nat.beq (powMod k (pm1 / r) p) 1 = true
    · rw [if_pos h1] at h; cases h
    · rw [if_neg h1] at h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · intro heq; exact h1 (Nat.beq_eq.mpr heq)
      · exact checkOrders_sound k p pm1 rest h x hmem

private lemma checkPrimRoot_sound {k p : ℕ} {pfs : List ℕ}
    (hp : p.Prime) (hple : p ≤ 14000) (h : checkPrimRoot k p pfs = true) :
    0 < k ∧ orderOf (k : ZMod p) = p - 1 := by
  unfold checkPrimRoot at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨hkpos, hmodpos⟩, hallp⟩, hstrip⟩, hord⟩
  have hpr : ∀ r ∈ pfs, r.Prime := allPrimeSmallLe_sound p hple pfs hallp
  have hcheck : ∀ r ∈ pfs, powMod k ((p - 1) / r) p ≠ 1 := checkOrders_sound k p (p - 1) pfs hord
  refine ⟨hkpos, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hk_ne : (k : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hz
    rw [Nat.mod_eq_zero_of_dvd hdvd] at hmodpos
    omega
  have hfermat : (k : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hk_ne
  have hdvd : orderOf (k : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hpm1_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hord_pos : 0 < orderOf (k : ZMod p) := Nat.pos_of_dvd_of_pos hdvd hpm1_pos
  have hord_le : orderOf (k : ZMod p) ≤ p - 1 := Nat.le_of_dvd hpm1_pos hdvd
  by_contra hne
  have hlt : orderOf (k : ZMod p) < p - 1 := lt_of_le_of_ne hord_le hne
  set q := (p - 1) / orderOf (k : ZMod p)
  have hq_gt1 : 1 < q := by
    have hmul : orderOf (k : ZMod p) * q = p - 1 := Nat.mul_div_cancel' hdvd
    nlinarith
  set r := q.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrq : r ∣ q := Nat.minFac_dvd q
  have hrpm1 : r ∣ p - 1 := dvd_trans hrq (Nat.div_dvd_of_dvd hdvd)
  have hr_mem : r ∈ pfs := prime_dvd_of_stripAll_eq_one pfs (p - 1) r hpr hrp hrpm1 hstrip
  have hord_dvd_div : orderOf (k : ZMod p) ∣ (p - 1) / r := by
    rcases hrq with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hmul : orderOf (k : ZMod p) * (r * t) = p - 1 := by
      rw [← ht]; exact Nat.mul_div_cancel' hdvd
    have hmul2 : r * ((p - 1) / r) = p - 1 := Nat.mul_div_cancel' hrpm1
    have hrpos : 0 < r := hrp.pos
    have : r * (orderOf (k : ZMod p) * t) = r * ((p - 1) / r) := by
      rw [hmul2, ← hmul]; ring
    exact (Nat.mul_left_cancel hrpos this).symm
  have hpow1 : (k : ZMod p) ^ ((p - 1) / r) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
  have hmod1 : (k ^ ((p - 1) / r)) % p = 1 % p := by
    have hcast : ((k ^ ((p - 1) / r) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      simpa using hpow1
    exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp hcast
  have hdiv_lt : (p - 1) / r < 2 ^ 20 := by
    have : (p - 1) / r ≤ p - 1 := Nat.div_le_self _ _
    have : 14000 < 2 ^ 20 := by decide
    omega
  have hpm := powMod_eq k ((p - 1) / r) p hdiv_lt
  rw [hmod1, Nat.mod_eq_of_lt hp.one_lt] at hpm
  -- Also powMod k _ p < p, so powMod k _ p = 1!
  have hltp : powMod k ((p - 1) / r) p < p := by
    unfold powMod
    have hgo : ∀ fuel b e acc : ℕ, acc < p → powModGo p fuel b e acc < p := by
      intro fuel
      induction fuel with
      | zero => intro _ _ acc hacc; simpa [powModGo] using hacc
      | succ f ih =>
        intro b e acc hacc
        unfold powModGo
        cases Nat.beq e 0
        · dsimp only
          apply ih
          cases Nat.beq (e % 2) 1
          · exact hacc
          · exact Nat.mod_lt _ hp.pos
        · exact hacc
    exact hgo 20 (k % p) ((p - 1) / r) (1 % p) (Nat.mod_lt _ hp.pos)
  rw [Nat.mod_eq_of_lt hltp] at hpm
  exact hcheck r hr_mem hpm

/-! ### Part 3: Incremental prime-rank scanner -/

private def scanRange : ℕ → ℕ → ℕ → List (ℕ × ℕ × List ℕ) → Option (ℕ × List (ℕ × ℕ × List ℕ))
  | 0, _, rank, entries => some (rank, entries)
  | steps + 1, cur, rank, entries =>
    if isPrimeSmall cur then
      let rank' := rank + 1
      match entries with
      | (k, p, pfs) :: rest =>
        if Nat.beq rank' k then
          if Nat.beq cur p && checkPrimRoot k p pfs then
            scanRange steps (cur + 1) rank' rest
          else none
        else scanRange steps (cur + 1) rank' entries
      | [] => scanRange steps (cur + 1) rank' []
    else scanRange steps (cur + 1) rank entries

private lemma scanRange_sound :
    ∀ steps cur rank entries rankOut restOut,
      cur + steps ≤ 14000 →
      Nat.count Nat.Prime cur = rank →
      scanRange steps cur rank entries = some (rankOut, restOut) →
      Nat.count Nat.Prime (cur + steps) = rankOut ∧
      ∃ pref : List (ℕ × ℕ × List ℕ),
        entries = pref ++ restOut ∧
        ∀ e ∈ pref, 0 < e.1 ∧ pr e.1 = e.2.1 ∧ orderOf (e.1 : ZMod (pr e.1)) = pr e.1 - 1
  | 0, cur, rank, entries, rankOut, restOut, _, hcnt, h => by
    simp only [scanRange, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simpa using hcnt, [], by simp, fun _ hx => by simp at hx⟩
  | steps + 1, cur, rank, entries, rankOut, restOut, hle, hcnt, h => by
    unfold scanRange at h
    by_cases hp : isPrimeSmall cur = true
    · rw [if_pos hp] at h
      have hcurP : cur.Prime := (isPrimeSmall_iff (by omega)).mp hp
      have hcnt' : Nat.count Nat.Prime (cur + 1) = rank + 1 := by
        rw [Nat.count_succ, if_pos hcurP, hcnt]
      have hpr_eq : pr (rank + 1) = cur := by
        unfold pr
        simp only [Nat.add_sub_cancel]
        rw [← hcnt]
        exact Nat.nth_count hcurP
      cases entries with
      | nil =>
        have hrec := scanRange_sound steps (cur + 1) (rank + 1) [] rankOut restOut
          (by omega) hcnt' h
        rw [show cur + 1 + steps = cur + (steps + 1) by omega] at hrec
        exact hrec
      | cons hd tl =>
        rcases hd with ⟨k, p, pfs⟩
        dsimp only at h
        by_cases hk : Nat.beq (rank + 1) k = true
        · rw [if_pos hk] at h
          have hk_eq : rank + 1 = k := Nat.beq_eq.mp hk
          by_cases hok : (Nat.beq cur p && checkPrimRoot k p pfs) = true
          · rw [if_pos hok] at h
            simp only [Bool.and_eq_true, Nat.beq_eq] at hok
            rcases hok with ⟨hp_eq, hprim⟩
            subst hp_eq
            have hrec := scanRange_sound steps (cur + 1) (rank + 1) tl rankOut restOut
              (by omega) hcnt' h
            rw [show cur + 1 + steps = cur + (steps + 1) by omega] at hrec
            rcases hrec with ⟨hcntOut, pref, hpref_eq, hpref_ok⟩
            refine ⟨hcntOut, (k, cur, pfs) :: pref, by simp [hpref_eq], ?_⟩
            intro e he
            simp only [List.mem_cons] at he
            rcases he with rfl | hmem
            · have hprk : pr k = cur := by rw [← hk_eq]; exact hpr_eq
              have hpr_snd := checkPrimRoot_sound hcurP (by omega) hprim
              exact ⟨hpr_snd.1, hprk, by rw [hprk]; exact hpr_snd.2⟩
            · exact hpref_ok e hmem
          · rw [if_neg hok] at h; cases h
        · rw [if_neg hk] at h
          have hrec := scanRange_sound steps (cur + 1) (rank + 1) ((k, p, pfs) :: tl) rankOut restOut
            (by omega) hcnt' h
          rw [show cur + 1 + steps = cur + (steps + 1) by omega] at hrec
          exact hrec
    · rw [if_neg hp] at h
      have hcurNP : ¬ cur.Prime := fun hc => hp ((isPrimeSmall_iff (by omega)).mpr hc)
      have hcnt' : Nat.count Nat.Prime (cur + 1) = rank := by
        rw [Nat.count_succ, if_neg hcurNP, hcnt, add_zero]
      have hrec := scanRange_sound steps (cur + 1) rank entries rankOut restOut
        (by omega) hcnt' h
      rw [show cur + 1 + steps = cur + (steps + 1) by omega] at hrec
      exact hrec

/-! ### Part 4: Bitmask sumset coverage -/

private def mkMaskGo : ℕ → List (ℕ × ℕ × List ℕ) → ℕ
  | acc, [] => acc
  | acc, e :: rest => mkMaskGo (Nat.lor acc (1 <<< e.1)) rest

private def mkCovGo (M : ℕ) : ℕ → List (ℕ × ℕ × List ℕ) → ℕ
  | acc, [] => acc
  | acc, e :: rest => mkCovGo M (Nat.lor acc (M <<< e.1)) rest

private lemma mkMaskGo_testBit :
    ∀ (xs : List (ℕ × ℕ × List ℕ)) (acc k : ℕ),
      (mkMaskGo acc xs).testBit k = true →
      acc.testBit k = true ∨ ∃ e ∈ xs, e.1 = k
  | [], acc, k, h => Or.inl h
  | e :: rest, acc, k, h => by
    unfold mkMaskGo at h
    rcases mkMaskGo_testBit rest (Nat.lor acc (1 <<< e.1)) k h with h1 | ⟨e', he', hk⟩
    · change (acc ||| (1 <<< e.1)).testBit k = true at h1
      rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with ha | hb
      · exact Or.inl ha
      · rw [Nat.testBit_shiftLeft] at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        have hsub : k - e.1 = 0 := by
          by_contra hne
          have := hb.2
          have h1bit : (1 : ℕ).testBit (k - e.1) = false := by
            cases hdiff : k - e.1 with
            | zero => exact False.elim (hne hdiff)
            | succ d => simp [Nat.testBit_succ]
          rw [h1bit] at this; cases this
        exact Or.inr ⟨e, by simp, by omega⟩
    · exact Or.inr ⟨e', by simp [he'], hk⟩

private lemma mkCovGo_testBit (M : ℕ) :
    ∀ (xs : List (ℕ × ℕ × List ℕ)) (acc n : ℕ),
      (mkCovGo M acc xs).testBit n = true →
      acc.testBit n = true ∨ ∃ e ∈ xs, e.1 ≤ n ∧ M.testBit (n - e.1) = true
  | [], acc, n, h => Or.inl h
  | e :: rest, acc, n, h => by
    unfold mkCovGo at h
    rcases mkCovGo_testBit M rest (Nat.lor acc (M <<< e.1)) n h with h1 | ⟨e', he', hle, hbit⟩
    · change (acc ||| (M <<< e.1)).testBit n = true at h1
      rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with ha | hb
      · exact Or.inl ha
      · rw [Nat.testBit_shiftLeft] at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact Or.inr ⟨e, by simp, hb.1, hb.2⟩
    · exact Or.inr ⟨e', by simp [he'], hle, hbit⟩

/-! ### Part 5: Certified chunks and sumset check -/

private def cEntries0 : List (ℕ × ℕ × List ℕ) := [(1, 2, []), (2, 3, [2]), (3, 5, [2]), (6, 13, [2, 3]), (7, 17, [2]), (10, 29, [2, 7]), (11, 31, [2, 3, 5]), (13, 41, [2, 5]), (15, 47, [2, 23]), (18, 61, [2, 3, 5]), (26, 101, [2, 5]), (28, 107, [2, 53]), (33, 137, [2, 17]), (39, 167, [2, 83]), (41, 179, [2, 89]), (44, 193, [2, 3]), (48, 223, [2, 3, 37]), (50, 229, [2, 3, 19]), (54, 251, [2, 5]), (62, 293, [2, 73]), (69, 347, [2, 173]), (71, 353, [2, 11]), (79, 401, [2, 5]), (85, 439, [2, 3, 73]), (95, 499, [2, 3, 83]), (108, 593, [2, 37]), (109, 599, [2, 13, 23]), (129, 727, [2, 3, 11]), (130, 733, [2, 3, 61]), (131, 739, [2, 3, 41]), (133, 751, [2, 3, 5]), (148, 857, [2, 107]), (158, 929, [2, 29]), (164, 971, [2, 5, 97]), (172, 1021, [2, 3, 5, 17]), (173, 1031, [2, 5, 103]), (182, 1091, [2, 5, 109]), (198, 1213, [2, 3, 101]), (206, 1277, [2, 11, 29]), (222, 1399, [2, 3, 233]), (232, 1459, [2, 3]), (261, 1663, [2, 3, 277]), (277, 1787, [2, 19, 47]), (280, 1811, [2, 5, 181]), (286, 1871, [2, 5, 11, 17]), (296, 1949, [2, 487]), (321, 2131, [2, 3, 5, 71]), (325, 2153, [2, 269]), (327, 2179, [2, 3, 11]), (353, 2381, [2, 5, 7, 17]), (372, 2543, [2, 31, 41]), (373, 2549, [2, 7, 13]), (376, 2579, [2, 1289]), (392, 2693, [2, 673]), (404, 2777, [2, 347]), (417, 2879, [2, 1439]), (426, 2957, [2, 739]), (431, 3001, [2, 3, 5])]

private def chunk0_ok : PLift (scanRange 3250 0 0 cEntries0 = some (457, [])) := ⟨by decide +kernel⟩

private def cEntries1 : List (ℕ × ℕ × List ℕ) := [(459, 3253, [2, 3, 271]), (488, 3491, [2, 5, 349]), (502, 3583, [2, 3, 199]), (521, 3733, [2, 3, 311]), (524, 3767, [2, 7, 269]), (578, 4219, [2, 3, 19, 37]), (583, 4253, [2, 1063]), (610, 4493, [2, 1123]), (628, 4649, [2, 7, 83]), (633, 4679, [2, 2339]), (661, 4943, [2, 7, 353]), (664, 4967, [2, 13, 191]), (682, 5101, [2, 3, 5, 17]), (727, 5503, [2, 3, 7, 131]), (743, 5651, [2, 5, 113]), (753, 5717, [2, 1429]), (768, 5849, [2, 17, 43]), (815, 6269, [2, 1567]), (833, 6389, [2, 1597]), (837, 6449, [2, 13, 31])]

private def chunk1_ok : PLift (scanRange 3250 3250 457 cEntries1 = some (842, [])) := ⟨by decide +kernel⟩

private def cEntries2 : List (ℕ × ℕ × List ℕ) := [(855, 6619, [2, 3, 1103]), (914, 7129, [2, 3, 11]), (919, 7193, [2, 29, 31]), (923, 7219, [2, 3, 401]), (924, 7229, [2, 13, 139]), (937, 7351, [2, 3, 5, 7]), (952, 7517, [2, 1879]), (970, 7643, [2, 3821]), (1019, 8101, [2, 3, 5]), (1023, 8147, [2, 4073]), (1034, 8237, [2, 29, 71]), (1038, 8273, [2, 11, 47]), (1041, 8293, [2, 3, 691]), (1109, 8923, [2, 3, 1487]), (1112, 8941, [2, 3, 5, 149]), (1124, 9043, [2, 3, 11, 137]), (1145, 9239, [2, 31, 149]), (1162, 9397, [2, 3, 29]), (1175, 9479, [2, 7, 677]), (1189, 9629, [2, 29, 83]), (1198, 9719, [2, 43, 113])]

private def chunk2_ok : PLift (scanRange 3250 6500 842 cEntries2 = some (1203, [])) := ⟨by decide +kernel⟩

private def cEntries3 : List (ℕ × ℕ × List ℕ) := [(1219, 9883, [2, 3, 61]), (1220, 9887, [2, 4943]), (1223, 9923, [2, 11, 41]), (1235, 10067, [2, 7, 719]), (1246, 10151, [2, 5, 7, 29]), (1262, 10289, [2, 643]), (1281, 10463, [2, 5231]), (1283, 10487, [2, 7, 107]), (1291, 10589, [2, 2647]), (1322, 10867, [2, 3, 1811]), (1325, 10891, [2, 3, 5, 11]), (1337, 11027, [2, 37, 149]), (1341, 11069, [2, 2767]), (1346, 11113, [2, 3, 463]), (1350, 11149, [2, 3, 929]), (1353, 11171, [2, 5, 1117]), (1359, 11243, [2, 7, 11, 73]), (1364, 11279, [2, 5639]), (1366, 11299, [2, 3, 7, 269]), (1373, 11369, [2, 7, 29]), (1401, 11677, [2, 3, 7, 139]), (1409, 11743, [2, 3, 19, 103]), (1412, 11783, [2, 43, 137]), (1423, 11867, [2, 17, 349]), (1429, 11927, [2, 67, 89]), (1438, 11987, [2, 13, 461]), (1440, 12011, [2, 5, 1201]), (1446, 12073, [2, 3, 503]), (1453, 12143, [2, 13, 467]), (1457, 12163, [2, 3, 2027]), (1458, 12197, [2, 3049]), (1459, 12203, [2, 6101]), (1471, 12301, [2, 3, 5, 41]), (1472, 12323, [2, 61, 101]), (1478, 12379, [2, 3, 2063]), (1484, 12433, [2, 3, 7, 37]), (1485, 12437, [2, 3109]), (1492, 12497, [2, 11, 71]), (1494, 12511, [2, 3, 5, 139]), (1495, 12517, [2, 3, 7, 149]), (1497, 12539, [2, 6269]), (1501, 12569, [2, 1571]), (1502, 12577, [2, 3, 131]), (1516, 12697, [2, 3, 23]), (1518, 12713, [2, 7, 227]), (1537, 12911, [2, 5, 1291])]

private def chunk3_ok : PLift (scanRange 3162 9750 1203 cEntries3 = some (1537, [])) := ⟨by decide +kernel⟩

private def allEntries : List (ℕ × ℕ × List ℕ) :=
  cEntries0 ++ cEntries1 ++ cEntries2 ++ cEntries3

private def bMask : ℕ := mkMaskGo 0 allEntries
private def covMask : ℕ := mkCovGo bMask 0 allEntries

private def cov_ok :
    PLift (Nat.land (covMask >>> 2) (pow2 2999 - 1) = pow2 2999 - 1) :=
  ⟨by decide +kernel⟩

private lemma allEntries_valid :
    ∀ e ∈ allEntries, 0 < e.1 ∧ orderOf (e.1 : ZMod (pr e.1)) = pr e.1 - 1 := by
  have h0 := scanRange_sound 3250 0 0 cEntries0 457 [] (by decide) rfl chunk0_ok.down
  have h1 := scanRange_sound 3250 3250 457 cEntries1 842 [] (by decide) h0.1 chunk1_ok.down
  have h2 := scanRange_sound 3250 6500 842 cEntries2 1203 [] (by decide) h1.1 chunk2_ok.down
  have h3 := scanRange_sound 3162 9750 1203 cEntries3 1537 [] (by decide) h2.1 chunk3_ok.down
  rcases h0.2 with ⟨p0, hp0, hv0⟩
  rcases h1.2 with ⟨p1, hp1, hv1⟩
  rcases h2.2 with ⟨p2, hp2, hv2⟩
  rcases h3.2 with ⟨p3, hp3, hv3⟩
  simp only [List.append_nil] at hp0 hp1 hp2 hp3
  intro e he
  unfold allEntries at he
  simp only [List.mem_append] at he
  rcases he with ((h | h) | h) | h
  · rw [hp0] at h; exact ⟨(hv0 e h).1, (hv0 e h).2.2⟩
  · rw [hp1] at h; exact ⟨(hv1 e h).1, (hv1 e h).2.2⟩
  · rw [hp2] at h; exact ⟨(hv2 e h).1, (hv2 e h).2.2⟩
  · rw [hp3] at h; exact ⟨(hv3 e h).1, (hv3 e h).2.2⟩

end OMA_oeis_a242748_R1_H1

open OMA_oeis_a242748_R1_H1 OMA.S_oeis_a242748 in
theorem OMA.solution : OMA.R_oeis_a242748_R1.H1 := by
  intro n hn1 hn3000
  have hland_bit : ∀ (x k i : ℕ), i < k → Nat.land x (2 ^ k - 1) = 2 ^ k - 1 → x.testBit i = true := by
    intro x k i hi heq
    have htb := congrArg (fun y => y.testBit i) heq
    change (x &&& (2 ^ k - 1)).testBit i = (2 ^ k - 1).testBit i at htb
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at htb
    simpa [hi] using htb
  have hbit : covMask.testBit n = true := by
    have heq := cov_ok.down
    rw [pow2_eq 2999 (by decide)] at heq
    have hsh := hland_bit (covMask >>> 2) 2999 (n - 2) (by omega) heq
    rw [Nat.testBit_shiftRight] at hsh
    rwa [show 2 + (n - 2) = n by omega] at hsh
  rcases mkCovGo_testBit bMask allEntries 0 n hbit with h0 | ⟨e1, he1, hle1, hmb⟩
  · simp at h0
  rcases mkMaskGo_testBit allEntries 0 (n - e1.1) hmb with h0 | ⟨e2, he2, he2_eq⟩
  · simp at h0
  have hv1 := allEntries_valid e1 he1
  have hv2 := allEntries_valid e2 he2
  have hsum : e1.1 + e2.1 = n := by omega
  set k := min e1.1 e2.1
  set m := max e1.1 e2.1
  have hP : P n k m := by
    by_cases hle : e1.1 ≤ e2.1
    · have hk : k = e1.1 := min_eq_left hle
      have hm : m = e2.1 := max_eq_right hle
      rw [hk, hm]
      exact ⟨hv1.1, hle, hsum, hv1.2, hv2.2⟩
    · have hk : k = e2.1 := min_eq_right (le_of_not_ge hle)
      have hm : m = e1.1 := max_eq_left (le_of_not_ge hle)
      rw [hk, hm]
      exact ⟨hv2.1, le_of_not_ge hle, by omega, hv2.2, hv1.2⟩
  unfold a
  have hfin : ({t : ℕ × ℕ | P n t.1 t.2}).Finite := by
    refine ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).finite_toSet).subset ?_
    rintro ⟨x, y⟩ hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by have := hxy.2.2.1; omega, by have := hxy.2.2.1; omega⟩
  exact Set.ncard_pos hfin |>.mpr ⟨(k, m), hP⟩
