import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1

/-!
Step `Erdos11.erdos_11.variants.finite_bound2.R1.H1.R1.H1`.

Bitset certificate over the 6 odd shifts (`i ∈ {1, 3, 5, 7, 9, 11}`) in 22 chunks.
For `n = 6k + 3` with `2^13 < n ≤ 2^30`, each `n - 2^(2j+2) = 6(k - d_j) + 5` with
`d_j ∈ {1, 3, 11, 43, 171, 683}`. Any prime `p > 3` with `p^2 ∣ 6m + 5` satisfies
`5 * p^2 ≤ 6m + 5 < 2^30` (hence `p ≤ 14654`) and `m = (5 * p^2 - 5) / 6 + t * p^2`.
-/

namespace OMA.E11H1

def dup (s x : Nat) : Nat := Nat.lor x (Nat.shiftLeft x s)

def repAux (d : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | fuel + 1, m =>
    let k := Nat.div m 2
    let dbl := dup (Nat.mul d k) (repAux d fuel k)
    match Nat.beq (Nat.mod m 2) 0 with
    | true => dbl
    | false => Nat.lor (Nat.shiftLeft dbl d) 1

def rep (d m : Nat) : Nat := repAux d 24 m

def good30 (q : Nat) : Bool :=
  Nat.ble q 23 ||
    (match Nat.beq (Nat.mod q 7) 0 with
    | true => false
    | false =>
      match Nat.beq (Nat.mod q 11) 0 with
      | true => false
      | false =>
        match Nat.beq (Nat.mod q 13) 0 with
        | true => false
        | false =>
          match Nat.beq (Nat.mod q 17) 0 with
          | true => false
          | false =>
            match Nat.beq (Nat.mod q 19) 0 with
            | true => false
            | false =>
              match Nat.beq (Nat.mod q 23) 0 with
              | true => false
              | false => true)

def addQ (lo hi q acc : Nat) : Nat :=
  let d := Nat.mul q q
  let r0 := Nat.div (Nat.sub (Nat.mul 5 d) 5) 6
  match Nat.blt hi r0 with
  | true => acc
  | false =>
    let first :=
      match Nat.ble lo r0 with
      | true => r0
      | false =>
        let rem := Nat.mod (Nat.sub lo r0) d
        match Nat.beq rem 0 with
        | true => lo
        | false => Nat.add lo (Nat.sub d rem)
    match Nat.blt hi first with
    | true => acc
    | false =>
      let off := Nat.sub first lo
      let m := Nat.add (Nat.div (Nat.sub hi first) d) 1
      let bits :=
        match Nat.beq m 1 with
        | true => Nat.shiftLeft 1 off
        | false => Nat.shiftLeft (rep d m) off
      Nat.lor acc bits

def addIf (lo hi q acc : Nat) : Nat :=
  match good30 q with
  | true => addQ lo hi q acc
  | false => acc

def step30 (lo hi : Nat) : Nat → Nat → Nat
  | 0, acc => addQ lo hi 5 acc
  | n + 1, acc =>
    let b := Nat.mul 30 n
    let a1 := match Nat.beq n 0 with | true => acc | false => addIf lo hi (Nat.add b 1) acc
    let a2 := addIf lo hi (Nat.add b 7) a1
    let a3 := addIf lo hi (Nat.add b 11) a2
    let a4 := addIf lo hi (Nat.add b 13) a3
    let a5 := addIf lo hi (Nat.add b 17) a4
    let a6 := addIf lo hi (Nat.add b 19) a5
    let a7 := addIf lo hi (Nat.add b 23) a6
    let a8 := addIf lo hi (Nat.add b 29) a7
    step30 lo hi n a8

def checkBits (S W : Nat) : Bool :=
  let b1 := Nat.land (Nat.shiftLeft S 1) (Nat.shiftLeft S 3)
  let b2 := Nat.land b1 (Nat.shiftLeft S 11)
  let b3 := Nat.land b2 (Nat.shiftLeft S 43)
  let b4 := Nat.land b3 (Nat.shiftLeft S 171)
  let b5 := Nat.land b4 (Nat.shiftLeft S 683)
  let mask := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 W) 1) 683
  Nat.beq (Nat.land b5 mask) 0

def runChunk (lo W : Nat) : Bool :=
  let hi := Nat.add (Nat.add lo W) 683
  checkBits (step30 lo hi 489 0) W

def W : Nat := 8388608

set_option maxRecDepth 1000000 in
theorem chunk0  : runChunk (682 + 0  * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk1  : runChunk (682 + 1  * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk2  : runChunk (682 + 2  * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk3  : runChunk (682 + 3  * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk4  : runChunk (682 + 4  * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk5  : runChunk (682 + 5  * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk6  : runChunk (682 + 6  * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk7  : runChunk (682 + 7  * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk8  : runChunk (682 + 8  * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk9  : runChunk (682 + 9  * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk10 : runChunk (682 + 10 * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk11 : runChunk (682 + 11 * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk12 : runChunk (682 + 12 * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk13 : runChunk (682 + 13 * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk14 : runChunk (682 + 14 * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk15 : runChunk (682 + 15 * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk16 : runChunk (682 + 16 * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk17 : runChunk (682 + 17 * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk18 : runChunk (682 + 18 * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk19 : runChunk (682 + 19 * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk20 : runChunk (682 + 20 * W) W = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem chunk21 : runChunk (682 + 21 * W) 2794838 = true := by decide +kernel

private lemma dup_testBit (s x t : Nat) :
    (dup s x).testBit t = (x.testBit t || (decide (s ≤ t) && x.testBit (t - s))) := by
  unfold dup
  change (x ||| (x <<< s)).testBit t = _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]

private lemma repAux_testBit (d fuel : Nat) :
    ∀ m j, m < 2 ^ fuel → j < m → (repAux d fuel m).testBit (d * j) = true := by
  induction fuel with
  | zero => intro m j hm hj; omega
  | succ fuel ih =>
    intro m j hm hj
    match m with
    | 0 => omega
    | 1 =>
      have hj0 : j = 0 := by omega
      subst hj0
      simp [repAux]
    | m' + 2 =>
      let m := m' + 2
      have hk_lt : m / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      have hdbl : ∀ u, u < 2 * (m / 2) →
          (dup (d * (m / 2)) (repAux d fuel (m / 2))).testBit (d * u) = true := by
        intro u hu
        rw [dup_testBit, Bool.or_eq_true]
        by_cases hlt : u < m / 2
        · left; exact ih (m / 2) u hk_lt hlt
        · right
          rw [Bool.and_eq_true, decide_eq_true_iff]
          refine ⟨Nat.mul_le_mul_left d (by omega), ?_⟩
          have hsub : d * u - d * (m / 2) = d * (u - m / 2) := (Nat.mul_sub d u (m / 2)).symm
          rw [hsub]
          exact ih (m / 2) (u - m / 2) hk_lt (by omega)
      change (match Nat.beq (m % 2) 0 with
        | true => dup (d * (m / 2)) (repAux d fuel (m / 2))
        | false => Nat.lor (Nat.shiftLeft (dup (d * (m / 2)) (repAux d fuel (m / 2))) d) 1).testBit (d * j) = true
      cases hmod : Nat.beq (m % 2) 0
      · simp only
        change ((dup (d * (m / 2)) (repAux d fuel (m / 2)) <<< d) ||| 1).testBit (d * j) = true
        rw [Nat.testBit_or, Bool.or_eq_true]
        by_cases hj0 : j = 0
        · right; subst hj0; simp
        · left
          rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff]
          have hne : m % 2 ≠ 0 := by
            intro h0; simp [h0] at hmod
          refine ⟨Nat.le_mul_of_pos_right d (by omega), ?_⟩
          have hsub : d * j - d = d * (j - 1) := by
            calc d * j - d = d * j - d * 1 := by rw [mul_one]
              _ = d * (j - 1) := (Nat.mul_sub d j 1).symm
          rw [hsub]
          exact hdbl (j - 1) (by omega)
      · simp only
        have heq0 : m % 2 = 0 := Nat.eq_of_beq_eq_true hmod
        exact hdbl j (by omega)

private lemma addQ_mono (lo hi q acc t : Nat) (h : acc.testBit t = true) :
    (addQ lo hi q acc).testBit t = true := by
  unfold addQ
  dsimp only
  split
  · exact h
  · split
    · exact h
    · change (acc ||| _).testBit t = true
      rw [Nat.testBit_or, h, Bool.true_or]

private lemma addIf_mono (lo hi q acc t : Nat) (h : acc.testBit t = true) :
    (addIf lo hi q acc).testBit t = true := by
  unfold addIf
  cases good30 q
  · exact h
  · exact addQ_mono lo hi q acc t h

private lemma step30_mono (lo hi : Nat) :
    ∀ n acc t, acc.testBit t = true → (step30 lo hi n acc).testBit t = true := by
  intro n
  induction n with
  | zero => intro acc t h; exact addQ_mono lo hi 5 acc t h
  | succ n ih =>
    intro acc t h
    simp only [step30]
    apply ih
    apply addIf_mono
    apply addIf_mono
    apply addIf_mono
    apply addIf_mono
    apply addIf_mono
    apply addIf_mono
    apply addIf_mono
    cases Nat.beq n 0
    · exact addIf_mono _ _ _ _ _ h
    · exact h

private lemma addQ_hit (lo hi q acc m : Nat)
    (hq : 0 < q) (hlo : lo ≤ m) (hhi : m ≤ hi) (hspan : hi - lo + 1 < 2 ^ 24)
    (hr0 : (5 * (q * q) - 5) / 6 ≤ m)
    (hdvd : q * q ∣ m - (5 * (q * q) - 5) / 6) :
    (addQ lo hi q acc).testBit (m - lo) = true := by
  set d := q * q
  set r0 := (5 * d - 5) / 6
  have hd_pos : 0 < d := Nat.mul_pos hq hq
  have hblt1 : Nat.blt hi r0 = false :=
    Bool.eq_false_iff.mpr (fun h => by have := Nat.blt_eq.mp h; omega)
  unfold addQ
  change (match Nat.blt hi r0 with
    | true => acc
    | false =>
      let first :=
        match Nat.ble lo r0 with
        | true => r0
        | false =>
          let rem := (lo - r0) % d
          match Nat.beq rem 0 with
          | true => lo
          | false => lo + (d - rem)
      match Nat.blt hi first with
      | true => acc
      | false =>
        let off := first - lo
        let cnt := (hi - first) / d + 1
        let bits :=
          match Nat.beq cnt 1 with
          | true => 1 <<< off
          | false => (rep d cnt) <<< off
        acc ||| bits).testBit (m - lo) = true
  rw [hblt1]
  dsimp only
  set first :=
    match Nat.ble lo r0 with
    | true => r0
    | false =>
      let rem := (lo - r0) % d
      match Nat.beq rem 0 with
      | true => lo
      | false => lo + (d - rem)
  have hfirst : lo ≤ first ∧ first ≤ m ∧ d ∣ (m - first) := by
    obtain ⟨c, hc⟩ := hdvd
    dsimp only [first]
    cases hble : Nat.ble lo r0
    · have hgt : r0 < lo := by
        have hnot : ¬ lo ≤ r0 := fun hle => by
          have := Nat.ble_eq_true_of_le hle
          rw [hble] at this
          exact Bool.noConfusion this
        omega
      dsimp only
      set rem := (lo - r0) % d
      have hdiv := Nat.div_add_mod (lo - r0) d
      have hrem_lt : rem < d := Nat.mod_lt _ hd_pos
      cases hrem : Nat.beq rem 0
      · dsimp only
        change lo ≤ lo + (d - rem) ∧ lo + (d - rem) ≤ m ∧ d ∣ m - (lo + (d - rem))
        have hrem_ne : rem ≠ 0 := by intro h0; simp [h0] at hrem
        have hle_c : (lo - r0) / d + 1 ≤ c := by
          have : d * ((lo - r0) / d) + rem ≤ d * c := by omega
          by_contra hlt
          have hge : c ≤ (lo - r0) / d := by omega
          have := Nat.mul_le_mul_left d hge
          omega
        refine ⟨by omega, ?_, ⟨c - ((lo - r0) / d + 1), ?_⟩⟩
        · have := Nat.mul_le_mul_left d hle_c
          rw [mul_add, mul_one] at this
          omega
        · rw [Nat.mul_sub, mul_add, mul_one]
          have := Nat.mul_le_mul_left d hle_c
          rw [mul_add, mul_one] at this
          omega
      · dsimp only
        have hrem0 : rem = 0 := Nat.eq_of_beq_eq_true hrem
        refine ⟨le_refl lo, hlo, ⟨c - (lo - r0) / d, ?_⟩⟩
        rw [Nat.mul_sub]
        omega
    · dsimp only
      have hle : lo ≤ r0 := Nat.le_of_ble_eq_true hble
      exact ⟨hle, hr0, ⟨c, hc⟩⟩
  have hblt2 : Nat.blt hi first = false :=
    Bool.eq_false_iff.mpr (fun h => by have := Nat.blt_eq.mp h; omega)
  rw [hblt2]
  dsimp only
  rw [Nat.testBit_or, Bool.or_eq_true]
  right
  obtain ⟨hlo_f, hf_m, j, hj⟩ := hfirst
  have hsub_eq : m - lo = (first - lo) + d * j := by omega
  have hj_lt : j < (hi - first) / d + 1 := by
    have h1 : d * j ≤ hi - first := by omega
    have h2 : j ≤ (hi - first) / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact h1)
    omega
  have hcnt_lt : (hi - first) / d + 1 < 2 ^ 24 := by
    have h1 : (hi - first) / d ≤ hi - first := Nat.div_le_self _ _
    omega
  cases hcnt : Nat.beq ((hi - first) / d + 1) 1
  · dsimp only
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff]
    refine ⟨by omega, ?_⟩
    have : m - lo - (first - lo) = d * j := by omega
    rw [this]
    exact repAux_testBit d 24 ((hi - first) / d + 1) j hcnt_lt hj_lt
  · dsimp only
    have hcnt1 : (hi - first) / d + 1 = 1 := Nat.eq_of_beq_eq_true hcnt
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [mul_zero] at hj
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff]
    refine ⟨by omega, ?_⟩
    have : m - lo - (first - lo) = 0 := by omega
    rw [this]
    rfl

private lemma good30_of_prime (q : Nat) (hq : q.Prime) : good30 q = true := by
  unfold good30
  by_cases hle : q ≤ 23
  · have : Nat.ble q 23 = true := Nat.ble_eq_true_of_le hle
    simp [this]
  · have hgt : 23 < q := by omega
    have hndvd : ∀ r, 2 ≤ r → r ≤ 23 → Nat.beq (Nat.mod q r) 0 = false := by
      intro r hr1 hr2
      by_contra h
      have h0 : q % r = 0 := Nat.eq_of_beq_eq_true (Bool.eq_true_of_not_eq_false h)
      have hdvd : r ∣ q := Nat.dvd_of_mod_eq_zero h0
      rcases hq.eq_one_or_self_of_dvd r hdvd with h1 | h2 <;> omega
    simp [hndvd 7 (by omega) (by omega), hndvd 11 (by omega) (by omega),
      hndvd 13 (by omega) (by omega), hndvd 17 (by omega) (by omega),
      hndvd 19 (by omega) (by omega), hndvd 23 (by omega) (by omega)]

private lemma prime_dvd_six_add_five (q m : Nat) (hq : q.Prime) (hq3 : 3 < q)
    (hm : m ≤ 178956970) (hdvd : q ^ 2 ∣ 6 * m + 5) :
    q ≤ 14654 ∧ (5 * (q * q) - 5) / 6 ≤ m ∧ q * q ∣ m - (5 * (q * q) - 5) / 6 := by
  have h2 : ¬ 2 ∣ q := fun h => by rcases hq.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega
  have h3 : ¬ 3 ∣ q := fun h => by rcases hq.eq_one_or_self_of_dvd 3 h with h1 | h2 <;> omega
  have hqmod6 : q % 6 = 1 ∨ q % 6 = 5 := by omega
  have hsqmod6 : (q * q) % 6 = 1 := by
    rw [Nat.mul_mod]
    rcases hqmod6 with h | h <;> simp [h]
  rw [sq] at hdvd
  obtain ⟨t, ht⟩ := hdvd
  have htmod6 : t % 6 = 5 := by
    have h1 : (6 * m + 5) % 6 = 5 := by omega
    rw [ht, Nat.mul_mod, hsqmod6] at h1
    omega
  have ht5 : 5 ≤ t := by omega
  have h5d_le : 5 * (q * q) ≤ 6 * m + 5 := by
    calc 5 * (q * q) ≤ t * (q * q) := Nat.mul_le_mul_right _ ht5
      _ = q * q * t := mul_comm _ _
      _ = 6 * m + 5 := ht.symm
  have hq_le : q ≤ 14654 := by nlinarith
  have hd_ge : 1 ≤ q * q := by nlinarith
  have hr0_eq : 6 * ((5 * (q * q) - 5) / 6) = 5 * (q * q) - 5 := by omega
  have hle_m : (5 * (q * q) - 5) / 6 ≤ m := by omega
  refine ⟨hq_le, hle_m, ⟨t / 6, ?_⟩⟩
  have ht_eq : t = 6 * (t / 6) + 5 := by omega
  have h6eq : 6 * (m - (5 * (q * q) - 5) / 6) = 6 * (q * q * (t / 6)) := by
    have : q * q * t = 6 * (q * q * (t / 6)) + 5 * (q * q) := by
      conv_lhs => rw [ht_eq]
      ring
    omega
  omega

private lemma step30_hit (lo hi q m : Nat)
    (hq : q.Prime) (hq3 : 3 < q) (hlo : lo ≤ m) (hhi : m ≤ hi)
    (hspan : hi - lo + 1 < 2 ^ 24)
    (hr0 : (5 * (q * q) - 5) / 6 ≤ m)
    (hdvd : q * q ∣ m - (5 * (q * q) - 5) / 6) :
    ∀ n acc, (q = 5 ∨ (5 < q ∧ q < 30 * n)) →
      (step30 lo hi n acc).testBit (m - lo) = true := by
  intro n
  induction n with
  | zero =>
    intro acc h
    rcases h with rfl | ⟨_, hlt⟩
    · exact addQ_hit lo hi 5 acc m (by omega) hlo hhi hspan hr0 hdvd
    · omega
  | succ n ih =>
    intro acc h
    simp only [step30]
    by_cases hprev : q = 5 ∨ (5 < q ∧ q < 30 * n)
    · exact ih _ hprev
    · have hq5 : 5 < q := by omega
      have hlo_q : 30 * n ≤ q := by omega
      have hhi_q : q < 30 * (n + 1) := by omega
      have h2 : ¬ 2 ∣ q := fun h => by rcases hq.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega
      have h3 : ¬ 3 ∣ q := fun h => by rcases hq.eq_one_or_self_of_dvd 3 h with h1 | h2 <;> omega
      have h5 : ¬ 5 ∣ q := fun h => by rcases hq.eq_one_or_self_of_dvd 5 h with h1 | h2 <;> omega
      have hgood : good30 q = true := good30_of_prime q hq
      have hadd : ∀ a, (addIf lo hi q a).testBit (m - lo) = true := by
        intro a; unfold addIf; rw [hgood]
        exact addQ_hit lo hi q a m (by omega) hlo hhi hspan hr0 hdvd
      have hm2 : q % 2 ≠ 0 := fun h => h2 (Nat.dvd_of_mod_eq_zero h)
      have hm3 : q % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
      have hm5 : q % 5 ≠ 0 := fun h => h5 (Nat.dvd_of_mod_eq_zero h)
      have h30 : q % 30 = 1 ∨ q % 30 = 7 ∨ q % 30 = 11 ∨ q % 30 = 13 ∨
          q % 30 = 17 ∨ q % 30 = 19 ∨ q % 30 = 23 ∨ q % 30 = 29 := by
        have hlt : q % 30 < 30 := Nat.mod_lt q (by omega)
        have h2' : (q % 30) % 2 ≠ 0 := by omega
        have h3' : (q % 30) % 3 ≠ 0 := by omega
        have h5' : (q % 30) % 5 ≠ 0 := by omega
        interval_cases (q % 30) <;> simp_all
      have hcases :
          q = 30 * n + 1 ∨ q = 30 * n + 7 ∨ q = 30 * n + 11 ∨ q = 30 * n + 13 ∨
          q = 30 * n + 17 ∨ q = 30 * n + 19 ∨ q = 30 * n + 23 ∨ q = 30 * n + 29 := by
        rcases h30 with h | h | h | h | h | h | h | h <;> omega
      apply step30_mono
      rcases hcases with h1 | h7 | h11 | h13 | h17 | h19 | h23 | h29
      · have hn0 : Nat.beq n 0 = false := by
          by_contra hb
          have : n = 0 := Nat.eq_of_beq_eq_true (Bool.eq_true_of_not_eq_false hb)
          omega
        rw [hn0]
        apply addIf_mono; apply addIf_mono; apply addIf_mono; apply addIf_mono
        apply addIf_mono; apply addIf_mono; apply addIf_mono
        change (addIf lo hi (30 * n + 1) acc).testBit (m - lo) = true
        rw [← h1]; exact hadd _
      · apply addIf_mono; apply addIf_mono; apply addIf_mono; apply addIf_mono
        apply addIf_mono; apply addIf_mono
        change (addIf lo hi (30 * n + 7) _).testBit (m - lo) = true
        rw [← h7]; exact hadd _
      · apply addIf_mono; apply addIf_mono; apply addIf_mono; apply addIf_mono
        apply addIf_mono
        change (addIf lo hi (30 * n + 11) _).testBit (m - lo) = true
        rw [← h11]; exact hadd _
      · apply addIf_mono; apply addIf_mono; apply addIf_mono; apply addIf_mono
        change (addIf lo hi (30 * n + 13) _).testBit (m - lo) = true
        rw [← h13]; exact hadd _
      · apply addIf_mono; apply addIf_mono; apply addIf_mono
        change (addIf lo hi (30 * n + 17) _).testBit (m - lo) = true
        rw [← h17]; exact hadd _
      · apply addIf_mono; apply addIf_mono
        change (addIf lo hi (30 * n + 19) _).testBit (m - lo) = true
        rw [← h19]; exact hadd _
      · apply addIf_mono
        change (addIf lo hi (30 * n + 23) _).testBit (m - lo) = true
        rw [← h23]; exact hadd _
      · change (addIf lo hi (30 * n + 29) _).testBit (m - lo) = true
        rw [← h29]; exact hadd _

private lemma mask_testBit (w t : Nat) (h1 : 683 ≤ t) (h2 : t < 683 + w) :
    (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 w) 1) 683).testBit t = true := by
  have hpow : Nat.shiftLeft 1 w = 2 ^ w := by
    change 1 <<< w = 2 ^ w
    rw [Nat.shiftLeft_eq, one_mul]
  change (((Nat.shiftLeft 1 w) - 1) <<< 683).testBit t = true
  rw [hpow, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
    decide_eq_true_iff, decide_eq_true_iff]
  omega

private lemma elim_chunk (lo w k : Nat)
    (hchunk : runChunk lo w = true)
    (hw : w ≤ W)
    (hk_lo : lo + 683 ≤ k) (hk_hi : k < lo + 683 + w) (hk_max : k ≤ 178956970)
    (hcov : ∀ d ∈ ([1, 3, 11, 43, 171, 683] : List Nat),
      ∃ q, q.Prime ∧ 3 < q ∧ q ^ 2 ∣ 6 * (k - d) + 5) : False := by
  have hspan : lo + w + 683 - lo + 1 < 2 ^ 24 := by unfold W at hw; omega
  set S := step30 lo (lo + w + 683) 489 0
  have hS : ∀ d ∈ ([1, 3, 11, 43, 171, 683] : List Nat),
      (S <<< d).testBit (k - lo) = true := by
    intro d hd
    have hd_le : d ≤ 683 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    obtain ⟨q, hq, hq3, hdvd⟩ := hcov d hd
    obtain ⟨hq_le, hr0, hdvd'⟩ := prime_dvd_six_add_five q (k - d) hq hq3 (by omega) hdvd
    have hq_odd : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with h2 | hodd
      · omega
      · exact hodd
    have hq_rng : q = 5 ∨ (5 < q ∧ q < 30 * 489) := by omega
    have hbit := step30_hit lo (lo + w + 683) q (k - d) hq hq3 (by omega) (by omega) hspan hr0 hdvd' 489 0 hq_rng
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff]
    refine ⟨by omega, ?_⟩
    have hsub : k - lo - d = k - d - lo := by omega
    rw [hsub]
    exact hbit
  unfold runChunk checkBits at hchunk
  have heq0 := Nat.eq_of_beq_eq_true hchunk
  have hbit0 := congrArg (fun x => x.testBit (k - lo)) heq0
  have h1 := hS 1 (by simp)
  have h3 := hS 3 (by simp)
  have h11 := hS 11 (by simp)
  have h43 := hS 43 (by simp)
  have h171 := hS 171 (by simp)
  have h683 := hS 683 (by simp)
  have hmask := mask_testBit w (k - lo) (by omega) (by omega)
  change (((((((S <<< 1) &&& (S <<< 3)) &&& (S <<< 11)) &&& (S <<< 43)) &&& (S <<< 171)) &&&
    (S <<< 683)) &&& (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 w) 1) 683)).testBit (k - lo) =
    (0 : Nat).testBit (k - lo) at hbit0
  simp only [Nat.testBit_and, Nat.zero_testBit] at hbit0
  rw [h1, h3, h11, h43, h171, h683, hmask] at hbit0
  exact Bool.noConfusion hbit0

theorem main : OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1.H1 := by
  intro n hodd hlo hhi h3 p _ hp
  obtain ⟨a, ha⟩ := hodd
  obtain ⟨b, hb⟩ := h3
  set k := (n - 3) / 6
  have hn_eq : n = 6 * k + 3 := by omega
  have hk_lo : 1365 ≤ k := by omega
  have hk_hi : k ≤ 178956970 := by omega
  have hcov : ∀ d ∈ ([1, 3, 11, 43, 171, 683] : List Nat),
      ∃ q, q.Prime ∧ 3 < q ∧ q ^ 2 ∣ 6 * (k - d) + 5 := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨hpr, hgt, _, hdvd⟩ := hp ⟨1, by decide⟩
      dsimp only at hdvd
      exact ⟨p ⟨1, by decide⟩, hpr, hgt, by rw [show 6 * (k - 1) + 5 = n - 2 ^ (1 + 1) by omega]; exact hdvd⟩
    · obtain ⟨hpr, hgt, _, hdvd⟩ := hp ⟨3, by decide⟩
      dsimp only at hdvd
      exact ⟨p ⟨3, by decide⟩, hpr, hgt, by rw [show 6 * (k - 3) + 5 = n - 2 ^ (3 + 1) by omega]; exact hdvd⟩
    · obtain ⟨hpr, hgt, _, hdvd⟩ := hp ⟨5, by decide⟩
      dsimp only at hdvd
      exact ⟨p ⟨5, by decide⟩, hpr, hgt, by rw [show 6 * (k - 11) + 5 = n - 2 ^ (5 + 1) by omega]; exact hdvd⟩
    · obtain ⟨hpr, hgt, _, hdvd⟩ := hp ⟨7, by decide⟩
      dsimp only at hdvd
      exact ⟨p ⟨7, by decide⟩, hpr, hgt, by rw [show 6 * (k - 43) + 5 = n - 2 ^ (7 + 1) by omega]; exact hdvd⟩
    · obtain ⟨hpr, hgt, _, hdvd⟩ := hp ⟨9, by decide⟩
      dsimp only at hdvd
      exact ⟨p ⟨9, by decide⟩, hpr, hgt, by rw [show 6 * (k - 171) + 5 = n - 2 ^ (9 + 1) by omega]; exact hdvd⟩
    · obtain ⟨hpr, hgt, _, hdvd⟩ := hp ⟨11, by decide⟩
      dsimp only at hdvd
      exact ⟨p ⟨11, by decide⟩, hpr, hgt, by rw [show 6 * (k - 683) + 5 = n - 2 ^ (11 + 1) by omega]; exact hdvd⟩
  have hdiv : (k - 1365) / W < 22 := by unfold W; omega
  match hq : (k - 1365) / W with
  | 0  => exact elim_chunk (682 + 0  * W) W k chunk0  (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 1  => exact elim_chunk (682 + 1  * W) W k chunk1  (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 2  => exact elim_chunk (682 + 2  * W) W k chunk2  (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 3  => exact elim_chunk (682 + 3  * W) W k chunk3  (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 4  => exact elim_chunk (682 + 4  * W) W k chunk4  (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 5  => exact elim_chunk (682 + 5  * W) W k chunk5  (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 6  => exact elim_chunk (682 + 6  * W) W k chunk6  (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 7  => exact elim_chunk (682 + 7  * W) W k chunk7  (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 8  => exact elim_chunk (682 + 8  * W) W k chunk8  (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 9  => exact elim_chunk (682 + 9  * W) W k chunk9  (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 10 => exact elim_chunk (682 + 10 * W) W k chunk10 (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 11 => exact elim_chunk (682 + 11 * W) W k chunk11 (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 12 => exact elim_chunk (682 + 12 * W) W k chunk12 (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 13 => exact elim_chunk (682 + 13 * W) W k chunk13 (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 14 => exact elim_chunk (682 + 14 * W) W k chunk14 (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 15 => exact elim_chunk (682 + 15 * W) W k chunk15 (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 16 => exact elim_chunk (682 + 16 * W) W k chunk16 (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 17 => exact elim_chunk (682 + 17 * W) W k chunk17 (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 18 => exact elim_chunk (682 + 18 * W) W k chunk18 (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 19 => exact elim_chunk (682 + 19 * W) W k chunk19 (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 20 => exact elim_chunk (682 + 20 * W) W k chunk20 (le_refl _) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | 21 => exact elim_chunk (682 + 21 * W) 2794838 k chunk21 (by unfold W; omega) (by unfold W at hq ⊢; omega) (by unfold W at hq ⊢; omega) hk_hi hcov
  | _ + 22 => omega

end OMA.E11H1

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1.H1 :=
  OMA.E11H1.main
