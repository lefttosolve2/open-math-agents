import OMAReductions.R_OeisA38098_conjecture1_R1_H3_R1
import Mathlib

/-!
# Exact prime counts for the remaining finite power comparisons

Legendre's sieve recursively counts integers coprime to the primes up to
2,200. A wheel handles primes up to 11, and a packed table certified by its
successive differences gives prime counts up to 8,191. The saturation identity
then gives π(n) for n < 2,201², including every endpoint requested here.

The sieve proof and wheel are adapted from proofs/oeis-a245526.lean in this
repository, under the Apache License 2.0. The prime-rank table, the bound of
2,200, and the endpoint certificates are specific to this problem.

Credit: @rongou
-/

-- Adapted from the verified Legendre sieve in proofs/oeis-a245526.lean.
namespace PrimeIndex

open Finset

def survivors (n m : ℕ) : Finset ℕ := (Ioc 0 n).filter (fun t => t.Coprime m)

lemma mem_survivors (n m t : ℕ) : t ∈ survivors n m ↔ 0 < t ∧ t ≤ n ∧ t.Coprime m := by
  simp [survivors,and_assoc]

lemma sieve_step (n m p : ℕ) (hp : p.Prime) (free : p.Coprime m) :
    (survivors n (p*m)).card = (survivors n m).card - (survivors (n/p) m).card := by
  let old := survivors n m
  let banned := old.filter (p ∣ ·)
  let kept := old.filter (fun t => ¬ p ∣ t)
  have kept_eq : kept = survivors n (p*m) := by
    ext t
    simp only [kept,old,mem_filter,mem_survivors,Nat.coprime_mul_iff_right,Nat.coprime_comm (n:=t) (m:=p),hp.coprime_iff_not_dvd]
    tauto
  have count : (survivors (n/p) m).card = banned.card := by
    apply Finset.card_bij (fun t _ => p*t)
    · intro t ht
      obtain ⟨pos,cap,cop⟩ := (mem_survivors _ _ _).mp ht
      have le := (Nat.le_div_iff_mul_le hp.pos).mp cap
      exact Finset.mem_filter.mpr ⟨(mem_survivors _ _ _).mpr
        ⟨Nat.mul_pos hp.pos pos,by simpa [Nat.mul_comm] using le,Nat.coprime_mul_iff_left.mpr ⟨free,cop⟩⟩,
        dvd_mul_right p t⟩
    · intro a ha b hb eq
      exact Nat.eq_of_mul_eq_mul_left hp.pos eq
    · intro t ht
      obtain ⟨mem,⟨a,rfl⟩⟩ := Finset.mem_filter.mp ht
      obtain ⟨pos,cap,cop⟩ := (mem_survivors _ _ _).mp mem
      refine ⟨a,(mem_survivors _ _ _).mpr ⟨?_,?_,(Nat.coprime_mul_iff_left.mp cop).2⟩,rfl⟩
      · exact Nat.pos_of_mul_pos_left pos
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [Nat.mul_comm] using cap)
  have union : banned ∪ kept = old := by ext; simp [banned,kept]; tauto
  have disj : Disjoint banned kept := by
    rw [Finset.disjoint_left]; intro t ht ht'
    exact (Finset.mem_filter.mp ht').2 (Finset.mem_filter.mp ht).2
  rw [← kept_eq, count]
  have eq := Finset.card_union_of_disjoint disj
  rw [union] at eq
  change (survivors n m).card = banned.card + kept.card at eq
  omega

lemma survivors_period (n w : ℕ) :
    (survivors (n+w) w).card = (survivors n w).card + w.totient := by
  have s : survivors (n+w) w = survivors n w ∪ ((Ico (n+1) (n+1+w)).filter (fun t => w.Coprime t)) := by
    ext t
    simp only [mem_survivors,mem_union,mem_filter,mem_Ico,Nat.coprime_comm (n:=w) (m:=t)]
    by_cases h : t.Coprime w <;> simp [h]; omega
  have disj : Disjoint (survivors n w) ((Ico (n+1) (n+1+w)).filter (fun t => w.Coprime t)) := by
    rw [Finset.disjoint_left]
    intro t h h'
    have a := ((mem_survivors _ _ _).mp h).2.1
    have b := (Finset.mem_Ico.mp (Finset.mem_filter.mp h').1).1
    omega
  rw [s,Finset.card_union_of_disjoint disj,Nat.filter_coprime_Ico_eq_totient]

lemma wheel_count (n w : ℕ) :
    (survivors n w).card = (n/w)*w.totient + (survivors (n%w) w).card := by
  have periods (a k : ℕ) : (survivors (a+w*k) w).card = k*w.totient+(survivors a w).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,survivors_period,ih,Nat.succ_mul]
      omega
  simpa only [Nat.mod_add_div] using periods (n%w) (n/w)

/-- All prime divisors of the modulus are precisely the primes up to the cutoff. -/
def complete (m k : ℕ) : Prop := ∀ q : ℕ, q.Prime → (q ∣ m ↔ q ≤ k)

lemma singleton_count (m k n : ℕ) (spec : complete m k) (hn : n ≤ k) :
    (survivors n m).card = min n 1 := by
  by_cases zero : n=0
  · simp [zero,survivors]
  have eq : survivors n m = {1} := by
    ext t
    rw [mem_survivors, Finset.mem_singleton]
    constructor
    · rintro ⟨pos,le,cop⟩
      by_contra ne
      have prime := Nat.minFac_prime ne
      have dm := (spec _ prime).mpr ((Nat.minFac_le pos).trans (le.trans hn))
      have div := Nat.dvd_gcd (Nat.minFac_dvd t) dm
      rw [cop.gcd_eq_one] at div
      exact prime.ne_one (Nat.dvd_one.mp div)
    · rintro rfl
      exact ⟨by decide,by omega,Nat.coprime_one_left _⟩
  simp [eq, Nat.min_eq_right (by omega : 1 ≤ n)]

lemma saturated (m k n : ℕ) (spec : complete m k) (kn : k ≤ n) (hn : 0 < n)
    (cap : n < (k+1)^2) :
    (survivors n m).card = 1 + n.primeCounting - k.primeCounting := by
  have interval : survivors n m = insert 1 (n.primesLE \ k.primesLE) := by
    ext t
    simp only [mem_survivors,Finset.mem_insert,Finset.mem_sdiff,Nat.mem_primesLE]
    constructor
    · rintro ⟨pos,le,cop⟩
      by_cases one : t=1
      · exact Or.inl one
      have mf := Nat.minFac_prime one
      have no : ¬t.minFac ∣ m := by
        intro dm
        have div := Nat.dvd_gcd (Nat.minFac_dvd t) dm
        rw [cop.gcd_eq_one] at div
        exact mf.ne_one (Nat.dvd_one.mp div)
      have lower : k < t.minFac := by by_contra! h; exact no ((spec _ mf).mpr h)
      have prime : t.Prime := by
        refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
        intro v two lim dv
        have bound : t.sqrt < k+1 := Nat.sqrt_lt.mpr (by simpa only [pow_two] using le.trans_lt cap)
        have minle := Nat.minFac_le_of_dvd two dv
        omega
      have kt : k < t := lower.trans_le (Nat.minFac_le pos)
      exact Or.inr ⟨⟨le,prime⟩,fun h => (Nat.not_le.mpr kt) h.1⟩
    · rintro (rfl | h)
      · exact ⟨by decide, hn, Nat.coprime_one_left _⟩
      · obtain ⟨⟨le,prime⟩,out⟩ := h
        exact ⟨prime.pos,le,prime.coprime_iff_not_dvd.mpr (fun dm => out ⟨(spec _ prime).mp dm,prime⟩)⟩
  have incl : k.primesLE ⊆ n.primesLE := by
    intro t ht
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp ht
    exact Nat.mem_primesLE.mpr ⟨le.trans kn,prime⟩
  have one : 1 ∉ n.primesLE \ k.primesLE := by simp [Nat.mem_primesLE,Nat.not_prime_one]
  rw [interval,Finset.card_insert_of_notMem one,Finset.card_sdiff_of_subset incl,
      Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
  have le := Nat.monotone_primeCounting kn
  omega

def partialSieve (wheel rank : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], n => wheel n
  | p::ps, n => if n ≤ p then min n 1 else if n ≤ 8191 ∧ n < (p+1)^2 then
      1 + rank n - rank p else partialSieve wheel rank ps n - partialSieve wheel rank ps (n/p)

lemma base_spec : complete 2310 11 := by
  intro q prime
  have eq : 2310 = 2*3*5*7*11 := by decide
  rw [eq]
  simp only [prime.dvd_mul]
  have prime2 : Nat.Prime 2 := by decide
  have prime3 : Nat.Prime 3 := by decide
  have prime5 : Nat.Prime 5 := by decide
  have prime7 : Nat.Prime 7 := by decide
  have prime11 : Nat.Prime 11 := by decide
  simp only [Nat.prime_dvd_prime_iff_eq prime,prime2,prime3,prime5,prime7,prime11]
  constructor
  · rintro ((((h|h)|h)|h)|h) <;> omega
  · intro h
    interval_cases q <;> first | decide | norm_num at prime

lemma prime_mem (q : ℕ) (hq : q.Prime) (ps : List ℕ) (pr : ∀ p ∈ ps, p.Prime) :
    q ∣ ps.prod ↔ q ∈ ps := by
  induction ps with
  | nil => simp [hq.ne_one]
  | cons p ps ih =>
    rw [List.prod_cons,hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq (pr p List.mem_cons_self),
        ih (fun t h => pr t (List.mem_cons_of_mem _ h)),List.mem_cons]

lemma modulus_spec (ps : List ℕ) (k : ℕ) (pr : ∀ p ∈ ps, p.Prime)
    (covered : ∀ q : ℕ, q.Prime → (q ≤ k ↔ q ≤ 11 ∨ q ∈ ps)) :
    complete (2310*ps.prod) k := by
  intro q hq
  rw [hq.dvd_mul,base_spec q hq,prime_mem q hq ps pr,covered q hq]

lemma partial_correct (wheel rank : ℕ → ℕ)
    (hw : ∀ n : ℕ, wheel n = (survivors n 2310).card)
    (hr : ∀ n : ℕ, n ≤ 8191 → rank n = n.primeCounting)
    (ps : List ℕ) (desc : ps.Pairwise (· > ·))
    (pr : ∀ p ∈ ps, p.Prime ∧ 11 < p)
    (covered : ∀ p ∈ ps, ∀ q : ℕ, q.Prime → q ≤ p → q ≤ 11 ∨ q ∈ ps)
    (n : ℕ) : partialSieve wheel rank ps n = (survivors n (2310*ps.prod)).card := by
  induction ps generalizing n with
  | nil => simpa [partialSieve] using hw n
  | cons p ps ih =>
    obtain ⟨smaller,sorted⟩ := List.pairwise_cons.mp desc
    have tailpr (t : ℕ) (h : t ∈ ps) := pr t (List.mem_cons_of_mem p h)
    have tailcovered (v : ℕ) (hv : v ∈ ps) (q : ℕ) (hq : q.Prime) (le : q ≤ v) :
        q ≤ 11 ∨ q ∈ ps := by
      have vp := smaller v hv
      rcases covered v (List.mem_cons_of_mem p hv) q hq le with h | h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with eq|rest
        · omega
        · exact Or.inr rest
    have piv := pr p List.mem_cons_self
    have spec : complete (2310*(p::ps).prod) p := by
      apply modulus_spec _ _ (fun v hv => (pr v hv).1)
      intro q hq
      refine ⟨covered p List.mem_cons_self q hq,?_⟩
      rintro (le|mem)
      · omega
      · rcases List.mem_cons.mp mem with eq|rest
        · omega
        · exact (smaller q rest).le
    rw [partialSieve]
    split
    · rename_i h
      exact (singleton_count _ _ _ spec h).symm
    · rename_i h
      split
      · rename_i bounds
        rw [hr n bounds.1,hr p (by omega)]
        exact (saturated _ _ _ spec (by omega) (by omega) bounds.2).symm
      · rw [ih sorted tailpr tailcovered n, ih sorted tailpr tailcovered (n/p)]
        have cop : p.Coprime (2310*ps.prod) := by
          rw [piv.1.coprime_iff_not_dvd,piv.1.dvd_mul,base_spec p piv.1,prime_mem p piv.1 ps (fun t ht => (tailpr t ht).1)]
          rintro (le|mem)
          · omega
          · exact (Nat.lt_irrefl p) (smaller p mem)
        rw [List.prod_cons,show 2310*(p*ps.prod) = p*(2310*ps.prod) by ring,sieve_step _ _ _ piv.1 cop]



def primeRow (i : ℕ) : ℕ :=
  if i < 64 then
  if i < 32 then
    if i < 16 then
      if i < 8 then
        if i < 4 then
          if i < 2 then
            if i < 1 then
              0x49249145041041040f3cf3cf3ce38e38d34c30c30b2cb2cb2ca2892492492482082071c61861851441041030c2081000
            else 0x1234c30c30c30c30c30c30c30b2cb2ca2892492482071c71c61861861861851451451441041030c30c30c2081041040000
          else if i < 3 then
              0x1f30b2cb2cb2cb2cb2ca2892492492482082082071c71c61861861851451451441030c30c30c30c30c2081041041040000
            else 0x2b2cb2cb2ca28a28a28a28a2892482082082071c71c61851451441041041041041041030c30c30c30c30c30c2081041040
        else if i < 6 then
            if i < 5 then
              0x3630c30b2cb2ca2892492482082082082082082082071c71c71c71c71c61851451441041041030c2082082081041041040
            else 0x422892492482082082071c71c71c61861861861851451451441041030c2082082082082081041041040000000000000000
          else if i < 7 then
              0x4c28a28a2892492482082082071c61861861861861851441041041041041030c30c30c30c2082081041041041040000000
            else 0x562cb2ca28a28a2892492482082082082071c71c61861861861851451451451451451441041030c2082081041041041040
      else if i < 12 then
          if i < 10 then
            if i < 9 then
              0x612082082071c61861861851451451441041041041041030c30c30c2082082082082082082082082081040000000000000
            else 0x6928a28a28a28a2892492492492492492482071c71c61861861851451451441030c30c30c2082082081041041041041040
          else if i < 11 then
              0x732cb2ca28a28a28a28a2892492492492482082082071c71c61861861861861861851441041041030c30c30c2082081040
            else 0x7e2492492492482082071c71c71c61861861861851451441041041030c30c30c2082082082081041041041041040000000
        else if i < 14 then
            if i < 13 then
              0x8728a2892482082071c61861861861861851441041041041041041030c30c30c30c30c2082082082082082082081041040
            else 0x912492492492492482082071c61861851451451451451451451441041030c2082081041041041041041041040000000000
          else if i < 15 then
              0x9a2082082082071c71c71c61861861851451441041041041030c30c30c30c30c2082082082081041040000000000000000
            else 0xa228a2892482082082071c71c61861861861861861851451451441041041041030c30c30c2082082081041040000000000
    else if i < 24 then
        if i < 20 then
          if i < 18 then
            if i < 17 then
              0xac2482082082082082082082082082071c71c71c61851451451451451441030c30c30c30c30c2082082081040000000000
            else 0xb52482082082082082082082082082082082071c71c71c61861861851451451451441041041030c30c30c2082081040000
          else if i < 19 then
              0xbe2082071c71c71c71c71c71c61861861861851451451441041041030c30c30c30c30c2082082082081041041041041040
            else 0xc62482071c71c71c71c71c71c71c71c71c61861861861861851451451451451451441041041030c2082082081041041040
        else if i < 22 then
            if i < 21 then
              0xcf28a28a28a28a28a28a28a28a2892492492482071c71c71c71c71c71c61861851441041030c30c30c2081041041040000
            else 0xd91451451451451441041041041041041041041041030c30c30c30c2082082081041041040000000000000000000000000
          else if i < 23 then
              0xde2ca28a28a28a28a28a2892492492482071c71c61861861861851451451441041030c2082081041041041041041041040
            else 0xe92492492482082082082071c71c71c71c71c71c61861861861861861851451451441041030c2082081040000000000000
      else if i < 28 then
          if i < 26 then
            if i < 25 then
              0xf22492482082082082082082082071c71c61861861861851451441041041041030c30c30c2082081041041040000000000
            else 0xfb2892492492482082082082082082082082082082071c71c71c71c71c61861861851441041041030c30c2081041041040
          else if i < 27 then
              0x1052082082071c61861861861861861851451451451451441030c30c2082082082082082082082082082082082081040000
            else 0x10d2492482071c71c61861861851451451451451451451451451441041041030c30c30c2082082081041041041040000000
        else if i < 30 then
            if i < 29 then
              0x1161451451451451441041041041041041041041030c30c30c30c2082082082082082081041041041041040000000000000
            else 0x11b28a28a28a2892492492482082082071c71c71c71c71c71c61861861861861851441041030c2082081041041040000000
          else if i < 31 then
              0x1251861861851451451441041041041041041041041041041041030c2082082082082082082082081040000000000000000
            else 0x12b28a28a28a28a2892492492492492482071c71c71c71c71c61861861851451451451441041030c2082081041041040000
  else if i < 48 then
      if i < 40 then
        if i < 36 then
          if i < 34 then
            if i < 33 then
              0x1352482082082082082082071c71c71c71c71c61851451441030c30c30c30c30c30c2082082081041041041041040000000
            else 0x13e2082082082082082082082071c71c71c71c61861861861861851441041030c30c30c2081041041041041041041041040
          else if i < 35 then
              0x1461c61851451451451451451451451441041041041030c30c30c2082081041041041041041041041041041041041040000
            else 0x14d2492492492482082071c71c71c61861861851451451451441041030c2082082082082082082082081041041041040000
        else if i < 38 then
            if i < 37 then
              0x1562082082082082082071c71c71c61861851451451441030c30c30c2082082082082082082082082082082081040000000
            else 0x15e28a28a28a28a2892492492482082082071c71c71c71c71c71c61861861851451441041041030c2082081041041040000
          else if i < 39 then
              0x1681c71c71c71c71c71c71c71c71c71c61861851451451441041041041030c30c30c30c30c30c2082082081041040000000
            else 0x16f2082071c71c71c61851451451441041030c30c30c30c2082082082082081041041041041041041041041040000000000
      else if i < 44 then
          if i < 42 then
            if i < 41 then
              0x1771861851451441041041041030c30c30c30c30c30c30c30c2081041041041041041040000000000000000000000000000
            else 0x17d2482082071c71c71c61861861851451451451441041030c2082082082082081041041041041041041040000000000000
          else if i < 43 then
              0x1862cb2ca28a28a28a2892492492492492482071c71c71c71c71c61861861851441041030c30c30c30c2082082081041040
            else 0x1912082082082082082082071c61861851451451441030c30c30c30c30c30c2082082082082081041041041041041041040
        else if i < 46 then
            if i < 45 then
              0x1992071c71c71c71c71c71c71c71c71c61861851451451441041041041030c30c30c2082081041041041041041041040000
            else 0x1a11c71c71c61861861861861861851451451451451441041041041030c30c30c2082082081041041041041040000000000
          else if i < 47 then
              0x1a81c71c71c71c61851451451451451451451451451451451451451451441030c30c30c2082082081041040000000000000
            else 0x1af2082082071c71c71c61861861861861861851451451451441041030c30c30c30c30c30c30c2082081041041041040000
    else if i < 56 then
        if i < 52 then
          if i < 50 then
            if i < 49 then
              0x1b71861861861861861861861851441041041041041030c30c30c30c30c30c30c30c30c30c2082082081041040000000000
            else 0x1bd1c71c71c71c71c61861851451451441041041041041041030c2082081041041041041041041041041041041041041040
          else if i < 51 then
              0x1c42492492482071c71c61851451451451451451451451451451451441041041041030c30c2082082082081041041040000
            else 0x1cd1c71c71c61861851451451441041041030c30c30c2081041041041041041041041041041041041041041040000000000
        else if i < 54 then
            if i < 53 then
              0x1d42892482082082082082082082082071c61861861861861851441041041041041041030c30c2082082082082082081040
            else 0x1de1041041041030c30c30c30c30c30c30c30c2082082082082082082082082082081041041040000000000000000000000
          else if i < 55 then
              0x1e22492482082082071c71c71c71c71c71c61861861861851451451451451451451451451451451441030c30c2081041040
            else 0x1eb2ca2892492492492492482082082082082082071c61861861861861851451451441030c30c30c2082081040000000000
      else if i < 60 then
          if i < 58 then
            if i < 57 then
              0x1f62082082071c71c71c61861861851451451451441041041030c30c2082082081041041041041041041040000000000000
            else 0x1fe2082071c71c71c71c61861851451451441041041041041041041030c30c2081041041041041041040000000000000000
          else if i < 59 then
              0x2061c71c71c71c61851451451441041041041041041041041041041041030c30c30c2082082081041041041040000000000
            else 0x20d1c71c71c71c61861861861861851441041041041041041041041041030c30c30c2082081041041041041041041040000
        else if i < 62 then
            if i < 61 then
              0x2141c71c71c71c71c71c71c71c61861861861851451441041041041041041041030c30c30c30c30c2081041040000000000
            else 0x21b2892492492492492492492492492492482082071c71c71c71c71c71c61851451451441041030c2082082081041040000
          else if i < 63 then
              0x2252082082071c71c71c61851451451441041041030c30c2081041041041041041040000000000000000000000000000000
            else 0x22d1c71c61851451451451451451441041041030c30c30c30c30c30c30c30c2082082081040000000000000000000000000
else if i < 96 then
    if i < 80 then
      if i < 72 then
        if i < 68 then
          if i < 66 then
            if i < 65 then
              0x2342482071c71c61861861861861861861851451451441041030c2082082082082082082082081041041041041041040000
            else 0x23d1451451441030c30c30c2082082082082081041041041041041041041041041041041040000000000000000000000000
          else if i < 67 then
              0x24228a28a2892492492492492482071c71c71c71c71c61851451451441041041041041030c2082082082082081040000000
            else 0x24c1861851451451451451441030c30c30c30c30c2082082082082082082082082082082082082082082081041041041040
        else if i < 70 then
            if i < 69 then
              0x2521861861861851451451451451451441041041030c30c30c30c30c30c30c30c30c2082082082082081041041040000000
            else 0x2581c71c71c71c71c71c71c71c71c61861861851451451441041030c30c30c2082082082082082082082082081040000000
          else if i < 71 then
              0x25f2082082082082082082082082082082071c71c61851451441041041030c30c30c30c30c30c30c2082082082082081040
            else 0x2672082082071c71c71c61861861851451451451441041041041041041041041030c30c30c2082082082082082081040000
      else if i < 76 then
          if i < 74 then
            if i < 73 then
              0x26f2082082082082071c71c71c61861861851441041041030c30c2081041041041041041041041040000000000000000000
            else 0x2772082071c71c61861861851441041041041041041041041041030c30c30c30c30c30c2082082082082082081041041040
          else if i < 75 then
              0x27f1c61861861851451441030c30c2082082082082082082082082082082082081041041041040000000000000000000000
            else 0x2861451441041041041041041041041041041041041041041041030c30c30c30c30c30c30c2082081041041041041041040
        else if i < 78 then
            if i < 77 then
              0x28b1861861861861851451451451451441041041030c30c30c30c30c30c30c2082082082082082081041041040000000000
            else 0x29128a28a2892492492492492492492482082071c61861861861861851451451441041041041030c30c30c2082081040000
          else if i < 79 then
              0x29b2492492482082082082082082071c71c71c71c71c71c71c71c61851451451451451441030c30c30c2082081041041040
            else 0x2a42482082082071c71c71c61861861851441041041041041041030c30c30c2082081041041041041041041041041040000
    else if i < 88 then
        if i < 84 then
          if i < 82 then
            if i < 81 then
              0x2ad1451451441041041041030c30c2082082082082082082081041041040000000000000000000000000000000000000000
            else 0x2b21c71c71c71c71c71c61861851441041030c30c30c30c30c30c30c30c30c2082082082082082081041041041040000000
          else if i < 83 then
              0x2b91c71c61861861851451451441041041041041041041041030c2082082081041041041041041040000000000000000000
            else 0x2c01041041041041041041041041041041041041030c30c2082082082082082082081041041041041040000000000000000
        else if i < 86 then
            if i < 85 then
              0x2c428a2892492492482082082082082082071c61861851451451441041041041030c30c30c2082082081041041040000000
            else 0x2ce2482071c71c71c71c71c71c71c71c71c61861851441041041030c30c30c30c30c30c30c30c30c30c30c2082082081040
          else if i < 87 then
              0x2d71c71c71c61861861851451451451451451451451451451451451451441041030c30c30c2081041041041041041040000
            else 0x2de1451451451451441041041041041041041041041041041041041041041041030c30c30c30c30c2082082082081041040
      else if i < 92 then
          if i < 90 then
            if i < 89 then
              0x2e32cb2ca28a2892492492482082082082082082082071c71c71c71c71c61851451441030c30c2082082081040000000000
            else 0x2ee1c71c71c71c71c71c61861861851441041030c30c30c30c30c30c30c30c30c30c2082082081041041041041040000000
          else if i < 91 then
              0x2f51c71c61861861861851451451441041041030c30c30c30c30c2082082082081041040000000000000000000000000000
            else 0x2fc2cb2cb2cb2ca2892492492492492482071c71c71c61861851451451441030c30c30c2082081041041041041041040000
        else if i < 94 then
            if i < 93 then
              0x3071451451451451451451441041041041041041030c30c2082082082082082082082082082081041041040000000000000
            else 0x30c1451451441041030c30c30c30c30c30c30c30c30c30c2082082081041041041041041041041041041041041041041040
          else if i < 95 then
              0x3112071c71c71c61861861851451451451451451451441041041030c30c2082082081041041041040000000000000000000
            else 0x3192071c71c71c71c71c61851451451451451441041041041030c30c30c30c30c30c2082082082082081040000000000000
  else if i < 112 then
      if i < 104 then
        if i < 100 then
          if i < 98 then
            if i < 97 then
              0x3211861861851451441030c30c30c30c30c30c30c30c30c30c30c30c2082082082082081041041041041041040000000000
            else 0x3272482071c71c71c61861861851451451451451441041041041041041041041041030c30c30c30c2082081041041040000
          else if i < 99 then
              0x3302082082082071c71c71c61861861851451451441041041041041030c2082082082082082081041041041041040000000
            else 0x33828a2892492492492482082082082082071c71c71c61861861851451451441030c30c30c2082082082082081041041040
        else if i < 102 then
            if i < 101 then
              0x3421041041041041041041030c2082082082082082082082082082082081041041040000000000000000000000000000000
            else 0x3461451451451441041041041041041041041041041041041041041041030c30c30c30c30c2082082082081041040000000
          else if i < 103 then
              0x34b2492492492492492482082071c71c71c61851451451441041041041041030c2082081041041041041041041041041040
            else 0x3541451441041041041041041041041030c30c30c30c30c30c30c30c30c2082082082082082081041041041040000000000
      else if i < 108 then
          if i < 106 then
            if i < 105 then
              0x3592892492492492492482082082071c61861861861861851441041041041041030c30c30c2082082082082082081040000
            else 0x3631861851441041041041041041041041030c2082082082082082082082082082082082081041040000000000000000000
          else if i < 107 then
              0x3692082082082071c71c71c71c61861851441041030c30c30c30c30c30c30c30c30c30c2082082082082081040000000000
            else 0x3712071c71c61861861861851451451451451451451451441041041041041041030c2082082081041041040000000000000
        else if i < 110 then
            if i < 109 then
              0x3791c71c71c61861851451451441030c30c30c30c30c2081041041041041041041041041041041041041041041040000000
            else 0x3802482082082082082082071c71c71c71c61861861851451451451451451441041030c30c30c2082082082081041041040
          else if i < 111 then
              0x3891441041041041041041041041041041041041030c30c30c30c30c2082082082082082081041041041041041041040000
            else 0x38e1861861861861851451451451441041041041041041041041041041041030c2082082081041041041041041040000000
    else if i < 120 then
        if i < 116 then
          if i < 114 then
            if i < 113 then
              0x3942082071c71c71c71c71c61861861851441041030c30c30c30c30c30c30c2082082081041041041041040000000000000
            else 0x39c1451451451451451451441041041041041041041041041041041041041041041030c30c30c2082081041041040000000
          else if i < 115 then
              0x3a12082082082082071c61861861861861861861861851441041041041041030c30c30c30c30c30c2081041041041041040
            else 0x3a91041041041030c30c30c2082082082082082082082082081041041041041041041041041041041041040000000000000
        else if i < 118 then
            if i < 117 then
              0x3ad1c61861861851451441041041041041041041041041030c2082082081041041041041041041041041040000000000000
            else 0x3b428a2892482082082071c71c61861861861851451451441041041030c30c30c30c30c2082082082081041041041041040
          else if i < 119 then
              0x3be2492492492492482082071c71c71c71c71c71c61851451451441041041030c30c2082082082082082081040000000000
            else 0x3c71861861861851451441041041041041041041041041041030c30c30c2082081041041041041041041041041040000000
      else if i < 124 then
          if i < 122 then
            if i < 121 then
              0x3cd2492482082082082082082082071c71c61861861851451451451451451451441041030c30c30c30c2082081041041040
            else 0x3d61451451451451451451451441041030c30c30c30c30c30c30c30c30c30c30c30c30c30c30c2081041040000000000000
          else if i < 123 then
              0x3db1861861851451451451451451451441041041041041041030c30c30c30c30c30c2082082081041041040000000000000
            else 0x3e12492482082082071c71c71c71c61861861861861861851451451441041041041041041041041041030c30c2081041040
        else if i < 126 then
            if i < 125 then
              0x3ea1451451451441041041041041041041041041041041041041041041030c30c30c30c30c30c2081041041041041041040
            else 0x3ef1861861851451451441041041041041041041030c30c30c30c30c30c30c30c30c30c30c2082082081040000000000000
          else if i < 127 then
              0x3f52492492482082082071c71c71c61861861861861851451451451441041030c2082082081041041041041041040000000
            else 0x3fe1851451451451451451441041041041030c30c2082082081041041041041041041040000000000000000000000000000

def rank (n : ℕ) : ℕ :=
  let row := primeRow (n/64)
  (row >>> 384) + ((row >>> (6*(n%64))) % 64)

def smallPrime (n : ℕ) : Bool :=
  if n ≤ 91 then decide n.Prime else n.gcd (Nat.factorial 91) == 1

lemma smallPrime_true {n : ℕ} (h : n ≤ 8191) : smallPrime n = true ↔ n.Prime := by
  unfold smallPrime
  split
  · simp
  · rename_i big
    simp only [beq_iff_eq]
    change n.Coprime (Nat.factorial 91) ↔ n.Prime
    constructor
    · intro free
      have cut := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp free
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
      intro t ht hs dv
      have bound : n.sqrt < 92 := Nat.sqrt_lt.mpr (by omega)
      have le := Nat.minFac_le_of_dvd ht dv
      omega
    · intro hp
      exact hp.coprime_factorial_of_lt (by omega)

def rankTick (n : ℕ) : Bool :=
  rank (n+1) == rank n + (if smallPrime (n+1) then 1 else 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma rank_check_0 : ∀ i : Fin 1024, rankTick (0+i.val) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma rank_check_1024 : ∀ i : Fin 1024, rankTick (1024+i.val) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma rank_check_2048 : ∀ i : Fin 1024, rankTick (2048+i.val) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma rank_check_3072 : ∀ i : Fin 1024, rankTick (3072+i.val) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma rank_check_4096 : ∀ i : Fin 1024, rankTick (4096+i.val) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma rank_check_5120 : ∀ i : Fin 1024, rankTick (5120+i.val) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma rank_check_6144 : ∀ i : Fin 1024, rankTick (6144+i.val) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma rank_check_7168 : ∀ i : Fin 1023, rankTick (7168+i.val) = true := by decide +kernel


lemma rank_tick_true (n : ℕ) (hn : n < 8191) : rankTick n = true := by
  by_cases hl0 : n < 1024
  · have h := rank_check_0 ⟨n-0,by omega⟩
    change rankTick (0+(n-0)) = true at h
    rwa [show 0+(n-0)=n by omega] at h
  by_cases hl1024 : n < 2048
  · have h := rank_check_1024 ⟨n-1024,by omega⟩
    change rankTick (1024+(n-1024)) = true at h
    rwa [show 1024+(n-1024)=n by omega] at h
  by_cases hl2048 : n < 3072
  · have h := rank_check_2048 ⟨n-2048,by omega⟩
    change rankTick (2048+(n-2048)) = true at h
    rwa [show 2048+(n-2048)=n by omega] at h
  by_cases hl3072 : n < 4096
  · have h := rank_check_3072 ⟨n-3072,by omega⟩
    change rankTick (3072+(n-3072)) = true at h
    rwa [show 3072+(n-3072)=n by omega] at h
  by_cases hl4096 : n < 5120
  · have h := rank_check_4096 ⟨n-4096,by omega⟩
    change rankTick (4096+(n-4096)) = true at h
    rwa [show 4096+(n-4096)=n by omega] at h
  by_cases hl5120 : n < 6144
  · have h := rank_check_5120 ⟨n-5120,by omega⟩
    change rankTick (5120+(n-5120)) = true at h
    rwa [show 5120+(n-5120)=n by omega] at h
  by_cases hl6144 : n < 7168
  · have h := rank_check_6144 ⟨n-6144,by omega⟩
    change rankTick (6144+(n-6144)) = true at h
    rwa [show 6144+(n-6144)=n by omega] at h
  have h := rank_check_7168 ⟨n-7168,by omega⟩
  change rankTick (7168+(n-7168)) = true at h
  rwa [show 7168+(n-7168)=n by omega] at h
lemma rank_correct (n : ℕ) (hn : n ≤ 8191) : rank n = n.primeCounting := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have tick := rank_tick_true n (by omega)
    have flag : (if smallPrime (n+1) then 1 else 0 : ℕ) = (if (n+1).Prime then 1 else 0) := by
      simp only [smallPrime_true hn]
    change (rank (n+1) == rank n + (if smallPrime (n+1) then 1 else 0)) = true at tick
    rw [beq_iff_eq] at tick
    change rank (n+1) = Nat.count Nat.Prime ((n+1)+1)
    rw [Nat.count_succ, ← flag, tick, ih (by omega)]
    rfl
/-- Counts of integers coprime to 2310 within a wheel period, packed in nine-bit fields. -/
def wheelRow (i : ℕ) : ℕ :=
  if i < 18 then if i < 9 then if i < 4 then if i < 2 then if i < 1 then 0x70381c0d06830180c06030180b0582c160b05828140a0502412080402010070381c0e07038180c05028140a050281008040200c0602010080401008040201008040201008040200
        else 0xd868341a0d068341a0d068341a0d06834190c86432180c05c2e170b8582c150a8542a140a05028140a05028130984c26130984824120904422110884422100803c1e0f078381c0e
       else if i < 3 then 0x1409c4e271389c4e271389c4e26130944a25128944a241209048231188844221108442211088442201008040201007c3e1e0f0783c1e0f0783c1e0f0743a1c0e070381c0e06c361b
        else 0x1a8d46a351a8d068341a0cc6633198cc6632190c46231188c46230180c0602f178b85c2e170b45a2c160b0582c160b0582c160ac562b158ac562b158ac562b158a85429148a45228
      else if i < 6 then if i < 5 then 0x2190c8642211088441209008040200fc7e3f1f8fc7e3f1f8f87c3e1f0f87c3d1e8f47a3c1e0f0783c1e0ec763a1d0e874391c8e472391c8e070371b8dc6e371b8d86c361b0d86c35
        else 0x2813c9e4f279389c4d269349a4c26130984c2612c964b2592c964a251249249249249248241209047239188c46231188c46231188c45229148a452291088442211088442210c8643
       else if i < 7 then 0x2e974ba5d2e970b85c2e16cb65a2d168b4592c960b0582c160b0582c160b0572b958ac562b158ac562b158ac552a954aa552a950a8532994ca65229148a45229144a25028140a050
        else if i < 8 then 0x351a8d469349a4d269349a0d0683419cce673399cce6633194ca6532990c86432190c86331988c46231188c46231188c46231184c26130980c05f2f97cbe5e2f178bc5e2f178bc5d
         else 0x3b9dcee773b9d8ec753a9d4ea753a9d0e8743a1cce672391c8e472391c4e271389c0e070381c0e06f379bcde6f379bcde6e371b8dc6d369b0d86c361acd66a351a8d46a351a8d46a
     else if i < 13 then if i < 11 then if i < 10 then 0x4221108844221108844220d068241209048241209048241205028040201007f3f9f8fc7e3f1f4fa7d3e9f4fa7c3e1ecf67b3d9ecf67a3d1e8f4793c9e0f0783c1e0f0783c1e0f077
        else 0x49a49249148a4522904824120904823d1e8e472391c8e472351a8d46a351a8c46231188b45a2d168b45a29148a45229148944a21108844221108743a1d0e8743a190c86432150a84
       else if i < 12 then 0x4fa793c9e4f2793c9d4ea753a9c4e271389c4e26d369b4da6d369b4da69349a4d26532994ca6532984c25d2e974ba592c964b2592c964b2552a954aa552a944a251289349a4d2693
        else 0x56ab55aac562ad56ab55aa954a954aa552a8542a150a85429d4ea6532994ca6532994ca6532954aa45229148a351a8d46a351a8944a25128944a25128542a150a8542a050281409f
      else if i < 15 then if i < 14 then 0x5d2e974b95cae572b95cae170b85c2dd6eb65b2d96cb55aad56ab55aad168b45a2d168b45a2cd66b359ac964b158ac562b0582bd5eaf57abd5eaf57abd5eae572b55aad56ab55aad
        else 0x63b1d8ec763b1d8ec6633198cc562b1188c46230d86c26130984c160b0582c160b0582c06030180c0602fd7ebf5faf97cbe5f2f97cbe5f2f57abd5eaf178bc5e2f178bb5dae974ba
       else if i < 16 then 0x6ab55aad46a34da6d369b4da6d269349a4d168b41a0d06833d9ecf67b3d9ece673399cce673359acc6633198cc6632d96cb65b2d96ca6532994ca6532592c964b2190c86432190c7
        else if i < 17 then 0x71b89c4e271389c4e170b81c0e070381c0df6fb7dbede6f379bcde6f375badc6e371b8dc6e371b8dc6e36db6da6d369b4da6d369b4da6d365b2d86c361b0d76bb59acd66b355aad5
         else 0x77bb9dcee773b5daed76bb5daed76bb1d8ec763b1d8ec763b1d8eb75badd6eb75ba9d4e974ba5d2e8743a1d0e8743a1d0e773b9dcee773b99cce673399cce572b95cae47238dc6e3
    else if i < 27 then if i < 22 then if i < 20 then if i < 19 then 0x7dbedf6fa7d3e9f4fa7d3e5f2f97cbe5f2f87c3e1f0f87c3e1f0f77bbddeef67b3d5eaf57abd5eaf47a3d1e8f47a3d1e8f47a3cde6f379bcde6f379bc9e4f2793c5e2f0783c1e0ef
        else 0x85426130884422110783c1a0d068341a0d068341a0d0582c12090482412090482412090381c0a05028140a050180c060300804020100803fdfefe7f3f9fcfe7f3f5fafd7ebf1f8fb
       else if i < 21 then 0x8c45e2f178bc5a2d168b45a2d158ac562b158ac5229148a452291389c4a25128944a251188c46231188c4221108843e1f0e8743a1d0d86c361b0d86c32190b85c2e170b85c2a150a
        else 0x9249249249248e472391c8a45229148a452291486432190c82412090482411f8fc7e3f1f8fc7e3f1e8f47a3d1d8ec72391c8e46e371a8d46a35198cc6633198cc6633188c4623118
      else if i < 24 then if i < 23 then 0x99cca653198cc6633198cc6633198cc2612f97cbe5f2e974b65b2d96cb2592c964b2592c964ae572b95cae572a954aa552994ca251289449e4f2793c9e4f269349a4d26934964b24
        else 0x9fcfe7f3f9fcfa7d3e9f4fa7d3e9f4f67b3d9ecf67b3c9e4f2793b9dcea753a9d4ea753a9d4ea75399cce271389c4e271379bcde6f369b4d66b359acd2693399cce673399cce6733
       else if i < 25 then 0xa6532994ba5d2e974ba5d2a954aa552a954aa55269349a4d229147a3d1e8f47a3d1a8d46a35168b45a2d168b45a2d128944a25128943a1d0e8742a150a8542a15068340a0502813f
        else if i < 26 then 0xad566b359acd66b358ac562b158ac55eaf56ab55aad56ab556ab55aad56ab54aa552a953a9d4ea753a9d4aa552a954aa551a8d42a150a8542a14fa7d3e9f4ea75369b4da6d369b4c
         else 0xb45a2d168b459ecf66b359acd65b2d96cb65b2d92c963b1d8ec763b1d8ac562b1586c360b0582c15fafd7abd5eaf57abd5eaf57abd5daed72b95cae572b95cae572b95badd6ab55a
     else if i < 32 then if i < 29 then if i < 28 then 0xbb5daed75badd2e974ba5cee772b95cae571b8dc6e371b8dc6e370b85c2e170b85bedf6fb7dbadd6eb75badd6db6db2d96cb65aed76bb5daed76ab55a6d369b4da6d368b45a2d168
        else 0xc160b0581c0e070380c05feff7fbfdfafd7ebf5fafd7ebf5fafd7ebf5f6fb7cbe5f2f97cbe5eef77bbddeaf579bcde6f379bcde2f178bc5deef77bbddeef76bb5daed76bb5daed76
       else if i < 30 then 0xc7e3b1d8ec763b1d8dc6e371b8cc662f178bc5e2f178ac562b158ac562b158ac56271388c46231188c46231188c461f0f86c361b0d85c2e130984c260f0783c1e0f0782c160b0582
        else if i < 31 then 0xce673399cce66f379bcde6f379acd66b359acd66b359acd6673398cc6633197cbe5f2f97cbe5b2d95cae572b95cae532994ca6532993c9e4f2792c96472391c8e432190c8643218f
         else 0xd56a753a9d4ea753a8d469f4fa7d3e9f4fa6d369b4da5d2e9349a4d269349a3d1e8f47a2d168b45a2d168743a1d0e8743a1d0e8341a0d067f3f9ecf67b3d9dcee773b9dcee73399c
      else if i < 34 then if i < 33 then 0xdb6d76bb5daed76bb5daed76bb5daed369b4da6d369b4da6d369b3d9ecb65b2d96c763b0d86c361afd7ebf5fafd7ebb5dadd6eb75badd6eb359acd66af57abd5eaf57aad56ab55aa
        else 0xe271389c3e1f0b85c2e170b85c2e170b85c1e0f0381c0e070381bfdfeff7fbfdfefb7dbedf6f77bbcde6f379bbddeef77bbddeeb75b9dcee773b9dcee773b9dcee371b7dbedf6fb6
       else if i < 35 then 0xe8f43a1cfe7f3f9fcfe7f3b9dcee77379bcde6f379bcce673399cce673399cbe5f2f97cae572793c9e4f2391c7e3f1f8fc6e371b8dc6e371b8dc6e371b8dc6e37178bc5e2f1389c4
        else if i < 36 then 0xeff7fbfdfeff7fbfdeef77bbdddeef73b9dcee76fb7dbedf6fb7daed767b3d9ecf67b3d8ec763b1d7ebf5badd6eb757abd5eaf57abd4ea753a9d4ea74fa7d2e974ba5d2e9747a3d1
         else 0x3c1dfeff7fbfdf

def wheelRank (r : ℕ) : ℕ := (wheelRow (r/64) >>> (9*(r%64))) % 512
def wheel (n : ℕ) : ℕ := n/2310*480 + wheelRank (n%2310)

lemma survivor_succ (n w : ℕ) :
    (survivors (n+1) w).card = (survivors n w).card + (if (n+1).Coprime w then 1 else 0) := by
  by_cases h : (n+1).Coprime w
  · rw [if_pos h]
    have eq : survivors (n+1) w = insert (n+1) (survivors n w) := by
      ext t
      simp only [mem_survivors,mem_insert]
      by_cases e : t=n+1
      · subst t; simpa using h
      · simp only [e,false_or]; omega
    rw [eq, Finset.card_insert_of_notMem]
    simp [mem_survivors]
  · simp only [if_neg h, Nat.add_zero]
    apply congrArg Finset.card
    ext t
    simp only [mem_survivors]
    by_cases e : t=n+1
    · subst t; simp [h]
    · omega

set_option maxRecDepth 12000 in
lemma wheel_rank_check : ∀ i : Fin 2309, wheelRank (i.val+1) =
    wheelRank i.val + (if (i.val+1).Coprime 2310 then 1 else 0) := by decide +kernel

lemma wheel_correct (n : ℕ) : wheel n = (survivors n 2310).card := by
  have partial_count (r : ℕ) (hr : r < 2310) : wheelRank r = (survivors r 2310).card := by
    induction r with
    | zero => decide +kernel
    | succ r ih => rw [survivor_succ, ← ih (by omega)]; exact wheel_rank_check ⟨r,by omega⟩
  have tot : Nat.totient 2310 = 480 := by decide +kernel
  rw [wheel_count,tot, ← partial_count _ (Nat.mod_lt _ (by decide))]
  rfl


end PrimeIndex

namespace PrimeIndex

def primes2200 : List ℕ := [2179,2161,2153,2143,2141,2137,2131,2129,2113,2111,2099,2089,2087,2083,2081,2069,2063,2053,2039,2029,2027,2017,2011,2003,1999,1997,1993,1987,1979,1973,1951,1949,1933,1931,1913,1907,1901,1889,1879,1877,1873,1871,1867,1861,1847,1831,1823,1811,1801,1789,1787,1783,1777,1759,1753,1747,1741,1733,1723,1721,1709,1699,1697,1693,1669,1667,1663,1657,1637,1627,1621,1619,1613,1609,1607,1601,1597,1583,1579,1571,1567,1559,1553,1549,1543,1531,1523,1511,1499,1493,1489,1487,1483,1481,1471,1459,1453,1451,1447,1439,1433,1429,1427,1423,1409,1399,1381,1373,1367,1361,1327,1321,1319,1307,1303,1301,1297,1291,1289,1283,1279,1277,1259,1249,1237,1231,1229,1223,1217,1213,1201,1193,1187,1181,1171,1163,1153,1151,1129,1123,1117,1109,1103,1097,1093,1091,1087,1069,1063,1061,1051,1049,1039,1033,1031,1021,1019,1013,1009,997,991,983,977,971,967,953,947,941,937,929,919,911,907,887,883,881,877,863,859,857,853,839,829,827,823,821,811,809,797,787,773,769,761,757,751,743,739,733,727,719,709,701,691,683,677,673,661,659,653,647,643,641,631,619,617,613,607,601,599,593,587,577,571,569,563,557,547,541,523,521,509,503,499,491,487,479,467,463,461,457,449,443,439,433,431,421,419,409,401,397,389,383,379,373,367,359,353,349,347,337,331,317,313,311,307,293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13]

lemma all_primes : primes2200.toFinset = (2200 : ℕ).primesLE \ (11 : ℕ).primesLE := by
  have test : primes2200.all (fun p => decide (11 < p ∧ p ≤ 2200 ∧ smallPrime p = true)) = true := by decide +kernel
  have sorted : primes2200.IsChain (· > ·) := by decide +kernel
  have incl : primes2200.toFinset ⊆ (2200 : ℕ).primesLE \ (11 : ℕ).primesLE := by
    intro p h
    have hp := of_decide_eq_true (List.all_eq_true.mp test p (List.mem_toFinset.mp h))
    rw [Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
    exact ⟨⟨hp.2.1,(smallPrime_true (by omega)).mp hp.2.2⟩,fun h => (Nat.not_le.mpr hp.1) h.1⟩
  apply Finset.eq_of_subset_of_card_le incl
  have sub : (11 : ℕ).primesLE ⊆ (2200 : ℕ).primesLE := by
    intro p h; obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨by omega,prime⟩
  have nd : primes2200.Nodup := sorted.pairwise.imp (fun h => Nat.ne_of_gt h)
  rw [Finset.card_sdiff_of_subset sub,Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting,
    ← rank_correct _ (by decide), ← rank_correct _ (by decide),List.toFinset_card_of_nodup nd]
  decide +kernel


def fastPi (n : ℕ) : ℕ :=
  if n ≤ 8191 then rank n else partialSieve wheel rank primes2200 n + rank 2200 - 1

theorem fastPi_correct (n : ℕ) (cap : n < 2201^2) : fastPi n = n.primeCounting := by
  by_cases hn : n ≤ 8191
  · simpa [fastPi,hn] using rank_correct n hn
  rw [fastPi,if_neg hn]
  let ps := primes2200
  have all : ps.toFinset = (2200 : ℕ).primesLE \ (11 : ℕ).primesLE := all_primes
  have mem (p : ℕ) : p ∈ ps ↔ 11 < p ∧ p ≤ 2200 ∧ p.Prime := by
    rw [← List.mem_toFinset,all,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hp,hq⟩,h⟩
      exact ⟨by by_contra! le; exact h ⟨le,hq⟩,hp,hq⟩
    · rintro ⟨a,b,c⟩; exact ⟨⟨b,c⟩,fun h => (Nat.not_le.mpr a) h.1⟩
  have cover (q : ℕ) (prime : q.Prime) : q ≤ 2200 ↔ q ≤ 11 ∨ q ∈ ps := by
    rw [mem]
    by_cases small : q ≤ 11
    · simp only [small,true_or,iff_true]; omega
    · simp [small, Nat.lt_of_not_ge small, prime]
  have spec := modulus_spec ps 2200 (fun q h => ((mem q).mp h).2.2) cover
  have sorted : ps.IsChain (· > ·) := by decide +kernel
  have correctness := partial_correct wheel rank wheel_correct rank_correct ps sorted.pairwise
    (fun p h => ⟨((mem p).mp h).2.2,((mem p).mp h).1⟩)
    (fun p hp q hq le => (cover q hq).mp (le.trans ((mem p).mp hp).2.1)) n
  have link := saturated (2310*ps.prod) 2200 n spec (by omega) (by omega) cap
  rw [← correctness] at link
  change partialSieve wheel rank ps n + rank 2200 - 1 = n.primeCounting
  rw [rank_correct 2200 (by decide)]
  have mono : (2200:ℕ).primeCounting ≤ n.primeCounting := Nat.monotone_primeCounting (by omega)
  omega

end PrimeIndex

namespace SunCertified
open PrimeIndex

theorem certify (t : List (ℕ × ℕ))
    (ok : t.all (fun p => decide (p.1 < 2201^2 ∧ fastPi p.1 = p.2)) = true) :
    ∀ z ∈ t, z.1.primeCounting = z.2 := by
  intro z hz
  have hh := of_decide_eq_true (List.all_eq_true.mp ok z hz)
  exact (fastPi_correct z.1 hh.1).symm.trans hh.2

theorem certify_append {s t : List (ℕ × ℕ)}
    (hs : ∀ z ∈ s, z.1.primeCounting = z.2)
    (ht : ∀ z ∈ t, z.1.primeCounting = z.2) :
    ∀ z ∈ s ++ t, z.1.primeCounting = z.2 := by
  intro z h
  exact (List.mem_append.mp h).elim (hs z) (ht z)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_0 : ∀ z ∈ ([(0,0), (1,0), (8,4)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_1 : ∀ z ∈ ([(27,9), (64,18), (125,30)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_2 : ∀ z ∈ ([(216,47), (343,68), (512,97)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_3 : ∀ z ∈ ([(729,129), (1000,168), (1331,217)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_4 : ∀ z ∈ ([(1728,269), (2197,327), (2744,400)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_5 : ∀ z ∈ ([(3375,476), (4096,564), (4913,656)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_6 : ∀ z ∈ ([(5832,765), (6859,882), (8000,1007)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_7 : ∀ z ∈ ([(9261,1147), (10648,1298), (12167,1457)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_8 : ∀ z ∈ ([(13824,1633), (15625,1821), (17576,2020)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_9 : ∀ z ∈ ([(19683,2227), (21952,2460), (24389,2707)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_10 : ∀ z ∈ ([(27000,2961), (29791,3228), (32768,3512)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_11 : ∀ z ∈ ([(35937,3817), (39304,4137), (42875,4483)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_12 : ∀ z ∈ ([(46656,4821), (50653,5194), (54872,5579)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_13 : ∀ z ∈ ([(59319,5995), (64000,6413), (68921,6850)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_14 : ∀ z ∈ ([(74088,7308), (79507,7789), (85184,8293)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_15 : ∀ z ∈ ([(91125,8810), (97336,9361), (103823,9916)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_16 : ∀ z ∈ ([(110592,10499), (117649,11098), (125000,11734)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_17 : ∀ z ∈ ([(132651,12382), (140608,13060), (148877,13746)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_18 : ∀ z ∈ ([(157464,14479), (166375,15202), (175616,15955)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_19 : ∀ z ∈ ([(185193,16765), (195112,17583), (205379,18411)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_20 : ∀ z ∈ ([(216000,19287), (226981,20179), (238328,21087)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_21 : ∀ z ∈ ([(250047,22050), (262144,23000), (274625,24004)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_22 : ∀ z ∈ ([(287496,25030), (300763,26062), (314432,27154)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_23 : ∀ z ∈ ([(328509,28287), (343000,29420), (357911,30597)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_24 : ∀ z ∈ ([(373248,31770), (389017,32984), (405224,34238)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_25 : ∀ z ∈ ([(421875,35531), (438976,36863), (456533,38201)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_26 : ∀ z ∈ ([(474552,39583), (493039,40991), (512000,42445)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_27 : ∀ z ∈ ([(531441,43934), (551368,45428), (571787,46959)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_28 : ∀ z ∈ ([(592704,48547), (614125,50167), (636056,51799)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_29 : ∀ z ∈ ([(658503,53452), (681472,55175), (704969,56924)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_30 : ∀ z ∈ ([(729000,58714), (753571,60500), (778688,62370)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_31 : ∀ z ∈ ([(804357,64269), (830584,66207), (857375,68156)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_32 : ∀ z ∈ ([(884736,70169), (912673,72217), (941192,74276)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_33 : ∀ z ∈ ([(970299,76374), (1000000,78498), (1030301,80725)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_34 : ∀ z ∈ ([(1061208,82915), (1092727,85182), (1124864,87511)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_35 : ∀ z ∈ ([(1157625,89859), (1191016,92295), (1225043,94695)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_36 : ∀ z ∈ ([(1259712,97165), (1295029,99669), (1331000,102211)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_37 : ∀ z ∈ ([(1367631,104800), (1404928,107454), (1442897,110127)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_38 : ∀ z ∈ ([(1481544,112858), (1520875,115648), (1560896,118436)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_39 : ∀ z ∈ ([(1601613,121248), (1643032,124148), (1685159,127095)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_40 : ∀ z ∈ ([(1728000,130079), (1771561,133083), (1815848,136180)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_41 : ∀ z ∈ ([(1860867,139313), (1906624,142474), (1953125,145713)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_42 : ∀ z ∈ ([(2000376,148961), (2048383,152280), (2097152,155611)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_43 : ∀ z ∈ ([(2146689,159031), (2197000,162482), (2248091,165951)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_44 : ∀ z ∈ ([(2299968,169511), (2352637,173055), (2406104,176709)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_45 : ∀ z ∈ ([(2460375,180392), (2515456,184131), (2571353,187910)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_46 : ∀ z ∈ ([(2628072,191752), (2685619,195660), (2744000,199600)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_47 : ∀ z ∈ ([(2803221,203581), (2863288,207663), (2924207,211737)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_48 : ∀ z ∈ ([(2985984,215880), (3048625,220046), (3112136,224307)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_49 : ∀ z ∈ ([(3176523,228623), (3241792,233036), (3307949,237427)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_50 : ∀ z ∈ ([(3375000,241867), (3442951,246434), (3511808,250923)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_51 : ∀ z ∈ ([(3581577,255492), (3652264,260196), (3723875,264974)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_52 : ∀ z ∈ ([(3796416,269738), (3869893,274614), (3944312,279536)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_53 : ∀ z ∈ ([(4019679,284446), (4096000,289511), (4173281,294552)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_54 : ∀ z ∈ ([(4251528,299688), (4330747,304840), (4410944,310043)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_55 : ∀ z ∈ ([(4492125,315444), (4574296,320761), (4657463,326162)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_56 : ∀ z ∈ ([(16,6), (32,11), (81,22)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_57 : ∀ z ∈ ([(128,31), (243,53), (256,54)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_58 : ∀ z ∈ ([(625,114), (1024,172), (1296,210)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_59 : ∀ z ∈ ([(2187,327), (2401,357), (3125,445)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem chunk_60 : ∀ z ∈ ([(6561,847)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify _ (by decide +kernel)

theorem table_correct : ∀ z ∈ ([(0,0), (1,0), (8,4), (27,9), (64,18), (125,30), (216,47), (343,68), (512,97), (729,129), (1000,168), (1331,217), (1728,269), (2197,327), (2744,400), (3375,476), (4096,564), (4913,656), (5832,765), (6859,882), (8000,1007), (9261,1147), (10648,1298), (12167,1457), (13824,1633), (15625,1821), (17576,2020), (19683,2227), (21952,2460), (24389,2707), (27000,2961), (29791,3228), (32768,3512), (35937,3817), (39304,4137), (42875,4483), (46656,4821), (50653,5194), (54872,5579), (59319,5995), (64000,6413), (68921,6850), (74088,7308), (79507,7789), (85184,8293), (91125,8810), (97336,9361), (103823,9916), (110592,10499), (117649,11098), (125000,11734), (132651,12382), (140608,13060), (148877,13746), (157464,14479), (166375,15202), (175616,15955), (185193,16765), (195112,17583), (205379,18411), (216000,19287), (226981,20179), (238328,21087), (250047,22050), (262144,23000), (274625,24004), (287496,25030), (300763,26062), (314432,27154), (328509,28287), (343000,29420), (357911,30597), (373248,31770), (389017,32984), (405224,34238), (421875,35531), (438976,36863), (456533,38201), (474552,39583), (493039,40991), (512000,42445), (531441,43934), (551368,45428), (571787,46959), (592704,48547), (614125,50167), (636056,51799), (658503,53452), (681472,55175), (704969,56924), (729000,58714), (753571,60500), (778688,62370), (804357,64269), (830584,66207), (857375,68156), (884736,70169), (912673,72217), (941192,74276), (970299,76374), (1000000,78498), (1030301,80725), (1061208,82915), (1092727,85182), (1124864,87511), (1157625,89859), (1191016,92295), (1225043,94695), (1259712,97165), (1295029,99669), (1331000,102211), (1367631,104800), (1404928,107454), (1442897,110127), (1481544,112858), (1520875,115648), (1560896,118436), (1601613,121248), (1643032,124148), (1685159,127095), (1728000,130079), (1771561,133083), (1815848,136180), (1860867,139313), (1906624,142474), (1953125,145713), (2000376,148961), (2048383,152280), (2097152,155611), (2146689,159031), (2197000,162482), (2248091,165951), (2299968,169511), (2352637,173055), (2406104,176709), (2460375,180392), (2515456,184131), (2571353,187910), (2628072,191752), (2685619,195660), (2744000,199600), (2803221,203581), (2863288,207663), (2924207,211737), (2985984,215880), (3048625,220046), (3112136,224307), (3176523,228623), (3241792,233036), (3307949,237427), (3375000,241867), (3442951,246434), (3511808,250923), (3581577,255492), (3652264,260196), (3723875,264974), (3796416,269738), (3869893,274614), (3944312,279536), (4019679,284446), (4096000,289511), (4173281,294552), (4251528,299688), (4330747,304840), (4410944,310043), (4492125,315444), (4574296,320761), (4657463,326162), (16,6), (32,11), (81,22), (128,31), (243,53), (256,54), (625,114), (1024,172), (1296,210), (2187,327), (2401,357), (3125,445), (6561,847)] : List (ℕ × ℕ)), z.1.primeCounting = z.2 :=
  certify_append chunk_0 (certify_append chunk_1 (certify_append chunk_2 (certify_append chunk_3 (certify_append chunk_4 (certify_append chunk_5 (certify_append chunk_6 (certify_append chunk_7 (certify_append chunk_8 (certify_append chunk_9 (certify_append chunk_10 (certify_append chunk_11 (certify_append chunk_12 (certify_append chunk_13 (certify_append chunk_14 (certify_append chunk_15 (certify_append chunk_16 (certify_append chunk_17 (certify_append chunk_18 (certify_append chunk_19 (certify_append chunk_20 (certify_append chunk_21 (certify_append chunk_22 (certify_append chunk_23 (certify_append chunk_24 (certify_append chunk_25 (certify_append chunk_26 (certify_append chunk_27 (certify_append chunk_28 (certify_append chunk_29 (certify_append chunk_30 (certify_append chunk_31 (certify_append chunk_32 (certify_append chunk_33 (certify_append chunk_34 (certify_append chunk_35 (certify_append chunk_36 (certify_append chunk_37 (certify_append chunk_38 (certify_append chunk_39 (certify_append chunk_40 (certify_append chunk_41 (certify_append chunk_42 (certify_append chunk_43 (certify_append chunk_44 (certify_append chunk_45 (certify_append chunk_46 (certify_append chunk_47 (certify_append chunk_48 (certify_append chunk_49 (certify_append chunk_50 (certify_append chunk_51 (certify_append chunk_52 (certify_append chunk_53 (certify_append chunk_54 (certify_append chunk_55 (certify_append chunk_56 (certify_append chunk_57 (certify_append chunk_58 (certify_append chunk_59 (chunk_60))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end SunCertified

namespace SunCertified

set_option maxRecDepth 12000 in
/-- The strict density comparison at every adjacent cube from base 2 through
166, and at the indicated higher powers, follows from the certified counts
alone. The combined range contains 180 pairs. -/
theorem small_powers (k n : ℕ) (hk : 3 ≤ k) (hn : 2 ≤ n)
    (range : (k = 3 ∧ n ≤ 166) ∨ (k = 4 ∧ n ≤ 8) ∨ (k = 5 ∧ n ≤ 4) ∨
      (k = 6 ∧ n ≤ 3) ∨ (7 ≤ k ∧ k ≤ 9 ∧ n = 2)) :
    ((((n+1)^k).primeCounting:ℚ)/(((n+1)^k:ℕ):ℚ)) <
      ((n^k).primeCounting:ℚ)/((n^k:ℕ):ℚ) := by
  let table : List (ℕ × ℕ) := (([0, 0, 4, 9, 18, 30, 47, 68, 97, 129, 168, 217, 269, 327, 400,
      476, 564, 656, 765, 882, 1007, 1147, 1298, 1457, 1633, 1821, 2020, 2227, 2460, 2707,
      2961, 3228, 3512, 3817, 4137, 4483, 4821, 5194, 5579, 5995, 6413, 6850, 7308, 7789, 8293,
      8810, 9361, 9916, 10499, 11098, 11734, 12382, 13060, 13746, 14479, 15202, 15955, 16765, 17583, 18411,
      19287, 20179, 21087, 22050, 23000, 24004, 25030, 26062, 27154, 28287, 29420, 30597, 31770, 32984, 34238,
      35531, 36863, 38201, 39583, 40991, 42445, 43934, 45428, 46959, 48547, 50167, 51799, 53452, 55175, 56924,
      58714, 60500, 62370, 64269, 66207, 68156, 70169, 72217, 74276, 76374, 78498, 80725, 82915, 85182, 87511,
      89859, 92295, 94695, 97165, 99669, 102211, 104800, 107454, 110127, 112858, 115648, 118436, 121248, 124148, 127095,
      130079, 133083, 136180, 139313, 142474, 145713, 148961, 152280, 155611, 159031, 162482, 165951, 169511, 173055, 176709,
      180392, 184131, 187910, 191752, 195660, 199600, 203581, 207663, 211737, 215880, 220046, 224307, 228623, 233036, 237427,
      241867, 246434, 250923, 255492, 260196, 264974, 269738, 274614, 279536, 284446, 289511, 294552, 299688, 304840, 310043,
      315444, 320761, 326162] : List ℕ).zipIdx.map (fun p => (p.2^3,p.1)) ++
    [(16,6), (32,11), (81,22), (128,31), (243,53), (256,54), (625,114),
      (1024,172), (1296,210), (2187,327), (2401,357), (3125,445), (6561,847)])
  let direct (x y : ℕ) := match table.lookup x, table.lookup y with
    | some a,some b => decide (b*x<a*y)
    | _,_ => false
  let domain (K N : ℕ) := (3 ≤ K ∧ 2 ≤ N) ∧ ((K=3 ∧ N≤166) ∨ (K=4 ∧ N≤8) ∨
    (K=5 ∧ N≤4) ∨ (K=6 ∧ N≤3) ∨ (7≤K ∧ K≤9 ∧ N=2))
  have checked : ∀ K : Fin 10, ∀ N : Fin 167, domain K.val N.val →
      direct (N.val^K.val) ((N.val+1)^K.val) = true := by
    decide +kernel
  have klt : k<10 := by omega
  have nlt : n<167 := by omega
  have ok := checked ⟨k,klt⟩ ⟨n,nlt⟩ ⟨⟨hk,hn⟩,range⟩
  have pos : 0<n := by omega
  exact OMA.R_OeisA38098_conjecture1_R1_H3_R1.direct_pair table table_correct
    (n^k) ((n+1)^k) (by positivity) (by positivity) ok

end SunCertified


theorem OMA.solution : OMA.R_OeisA38098_conjecture1_R1_H3_R1.H3 := SunCertified.table_correct
