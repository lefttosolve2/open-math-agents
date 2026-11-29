import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2

/-!
Separate the primes according to which factor supplies them through larger
shifted primes. Write U for the unitary divisor sum of the odd core c.
For the m high primes with a path to U, multiplying the odd parts gives
127^m ≤ U, including paths through shifts with several odd prime factors.

Every other counted prime q reaches a divisor of 2^a+1. If each edge of
such a path is dyadic, its endpoint is 2q-1 and a is 2 modulo 4. Otherwise there is a first
edge with a non-dyadic multiplier. The two remaining estimates address
these cases.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2

open scoped Classical BigOperators


/-- Count the immediate dyadic successors dividing the variable factor. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
        7 ≤ (1 + q).factorization 2 ∧ 13 ≤ r ∧ 1663 ≤ q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (T.filter (fun q => a % 4 = 2 ∧ q % 5 = 2 ∧ 2 * q - 1 ∈ S ∧ (2 * q - 1) ∣ 2 ^ a + 1)).card ≤ K

/-- Count the primes on the variable side with a first non-dyadic edge. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
        7 ≤ (1 + q).factorization 2 ∧ 13 ≤ r ∧ 1663 ≤ q)
      let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      let edge := (fun x y : ℕ => x < y ∧ y ∈ S ∧ x ∣ 1 + y)
      let pure := (fun x y : ℕ => x < y ∧ y ∈ S ∧ ∃ j : ℕ, 1 + y = 2 ^ j * x)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (T.filter (fun q =>
        (¬ ∃ t ∈ S, t ∣ U ∧ Relation.ReflTransGen edge q t) ∧
        ∃ t ∈ S, t ∣ 2 ^ a + 1 ∧ ∃ x y : ℕ, Relation.ReflTransGen pure q x ∧
          edge x y ∧ (¬ ∃ j : ℕ, 1 + y = 2 ^ j * x) ∧ Relation.ReflTransGen edge y t)).card ≤ K

/-- Each high vertex on the fixed side contributes a factor of at least 127. -/
theorem high_primes_reaching_fixed_factor (S : Finset ℕ) {U : ℕ}
    (hU : 0 < U) (hS : ∀ p ∈ S, p.Prime ∧ 2 < p) :
    let reaches := fun M q : ℕ => ∃ t ∈ S, t ∣ M ∧ Relation.ReflTransGen (fun x y : ℕ => x < y ∧ y ∈ S ∧ x ∣ 1 + y) q t
    127 ^ (S.filter (fun p => 7 ≤ (1 + p).factorization 2 ∧ reaches U p)).card ≤ U := by
  classical
  intro reaches
  let High := fun p : ℕ => 7 ≤ (1 + p).factorization 2
  let V := S.filter (reaches U)
  let roots := V.filter (fun p => p ∣ U)
  let rest := V \ roots
  let d := fun p : ℕ => ordCompl[2] (1 + p)
  have primeV (p : ℕ) (hp : p ∈ V) := hS p (Finset.mem_filter.mp hp).1
  have dpos (p : ℕ) : 0 < d p := Nat.ordCompl_pos 2 (by omega : 1 + p ≠ 0)
  have hrest : (∏ p ∈ rest, p) ∣ ∏ s ∈ V, d s := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (primeV p (Finset.mem_sdiff.mp hp).1).1.prime
    · intro p hp
      obtain ⟨hpV, hn⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨t, ht, hdiv, hpath⟩ := (Finset.mem_filter.mp hpV).2
      rcases hpath.cases_head with eq | ⟨s, hedge, tail⟩
      · exact False.elim (hn (Finset.mem_filter.mpr ⟨hpV, eq ▸ hdiv⟩))
      · obtain ⟨_, hs, hps⟩ := hedge
        have hsV : s ∈ V := Finset.mem_filter.mpr ⟨hs, t, ht, hdiv, tail⟩
        have hodd := (primeV p hpV).1.odd_of_ne_two (by have := (primeV p hpV).2; omega)
        have hpd : p ∣ d s := Nat.dvd_ordCompl_of_dvd_not_dvd hps (by
          intro he
          exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr he))
        exact hpd.trans (Finset.dvd_prod_of_mem d hsV)
  have roots_le : (∏ p ∈ roots, p) ≤ U := by
    apply Nat.le_of_dvd hU
    apply Finset.prod_primes_dvd
    · exact fun p hp => (primeV p (Finset.mem_filter.mp hp).1).1.prime
    · exact fun _ hp => (Finset.mem_filter.mp hp).2
  have pointwise (p : ℕ) (hp : p ∈ V) :
      (if High p then 127 else 1) * d p ≤ p := by
    let e := (1 + p).factorization 2
    have split : 2 ^ e * d p = 1 + p := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    have hd := dpos p
    by_cases high : High p
    · have h7 : 7 ≤ e := high
      have h128 : 128 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) h7
      have := Nat.mul_le_mul_right (d p) h128
      rw [if_pos high]
      omega
    · have hodd := (primeV p hp).1.odd_of_ne_two (by have := (primeV p hp).2; omega)
      have heven : 2 ^ 1 ∣ 1 + p := by obtain ⟨k,hk⟩ := hodd; simp; omega
      have he : 1 ≤ e := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1 + p ≠ 0)).mp heven
      have h2 : 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
      have := Nat.mul_le_mul_right (d p) h2
      rw [if_neg high, one_mul]
      omega
  have total := Finset.prod_le_prod (fun p (_ : p ∈ V) => Nat.zero_le _) pointwise
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const] at total
  have hparts : (∏ p ∈ rest, p) * (∏ p ∈ roots, p) = ∏ p ∈ V, p :=
    Finset.prod_sdiff (Finset.filter_subset _ _)
  have posrest : 0 < ∏ p ∈ rest, p := Finset.prod_pos fun p hp =>
    (primeV p (Finset.mem_sdiff.mp hp).1).1.pos
  have oddprod : (∏ p ∈ rest, p) ≤ ∏ s ∈ V, d s := Nat.le_of_dvd (Finset.prod_pos fun s _ => dpos s) hrest
  have bound : 127 ^ (V.filter High).card ≤ ∏ p ∈ roots, p := by
    apply Nat.le_of_mul_le_mul_right _ posrest
    calc
      _ ≤ 127 ^ (V.filter High).card * ∏ s ∈ V, d s := Nat.mul_le_mul_left _ oddprod
      _ ≤ ∏ p ∈ V, p := total
      _ = _ := by rw [← hparts, Nat.mul_comm]
  have sets : V.filter High = S.filter (fun p => High p ∧ reaches U p) := by
    ext p
    simp [V, and_left_comm, and_comm]
  rw [← sets]
  exact bound.trans roots_le


/-- Under multiplicative balance, every vertex has a path to a prime divisor
of one of the two initial factors. Each nonterminal step increases the prime. -/
theorem reaches_one_factor (S : Finset ℕ) {B U N : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ 2 < p)
    (balance : (B * U) * (∏ s ∈ S, (1 + s)) = N * ∏ s ∈ S, s)
    {p : ℕ} (hp : p ∈ S) :
    let reaches := fun M q : ℕ => ∃ t ∈ S, t ∣ M ∧ Relation.ReflTransGen (fun x y : ℕ => x < y ∧ y ∈ S ∧ x ∣ 1 + y) q t
    reaches U p ∨ reaches B p := by
  classical
  intro reaches
  have walk (k p : ℕ) (hk : S.sup id - p = k) (hp : p ∈ S) :
      reaches U p ∨ reaches B p := by
    induction k using Nat.strong_induction_on generalizing p with
    | h k ih =>
      by_cases hu : p ∣ U
      · exact Or.inl ⟨p, hp, hu, .refl⟩
      by_cases hb : p ∣ B
      · exact Or.inr ⟨p, hp, hb, .refl⟩
      obtain ⟨prime, big⟩ := hS p hp
      have hprod : p ∣ N * ∏ s ∈ S, s := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hp) N
      rw [← balance] at hprod
      have hbu : ¬ p ∣ B * U := fun h => (prime.dvd_mul.mp h).elim hb hu
      obtain ⟨s, hs, hd⟩ := (prime.prime.dvd_finsetProd_iff _).1
        ((prime.dvd_mul.mp hprod).resolve_left hbu)
      have lt : p < s := by
        have p_odd := prime.odd_of_ne_two (by omega)
        have s_odd := (hS s hs).1.odd_of_ne_two (by have := (hS s hs).2; omega)
        obtain ⟨t, ht⟩ := hd
        have ht2 : 2 ≤ t := by
          by_contra! hlt
          have hne : 1 + s ≠ p := by
            obtain ⟨i, hi⟩ := p_odd
            obtain ⟨j, hj⟩ := s_odd
            omega
          interval_cases t <;> simp_all
        have := Nat.mul_le_mul_left p ht2
        omega
      have top : s ≤ S.sup id := Finset.le_sup (f := id) hs
      have next := ih (S.sup id - s) (by omega) s rfl hs
      have prepend {M : ℕ} (h : reaches M s) : reaches M p := by
        obtain ⟨t, ht, htM, hst⟩ := h
        exact ⟨t, ht, htM, hst.head (show (fun x y : ℕ => x < y ∧ y ∈ S ∧ x ∣ 1 + y) p s from ⟨lt, hs, hd⟩)⟩
      exact next.imp prepend prepend
  exact walk _ p rfl hp


-- The odd core factorization below is from Denyven’s reduction in PR 45259.
/-- Factor the prime-power contributions from 2 and from the odd core. -/
lemma split_core {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hodd : ¬ 2 ∣ c := by obtain ⟨n, hn⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => hodd (Nat.dvd_of_mem_primeFactors h)
  have hf (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hpow hc.pos.ne', Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  rw [Nat.primeFactors_mul hpow hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hf]
  simp only [if_true, Nat.factorization_eq_zero_of_not_dvd hodd, add_zero, Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hne : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hf, if_neg hne, zero_add]


-- seed_avoid_seven, child_residues and dyadic_pattern are from the R1 sibling reduction by @Denyven.

lemma seed_avoid_seven (a q : ℕ) (hq : q.Prime) (h8 : q % 8 = 7) :
    ¬ q ∣ 2 ^ a + 1 := by
  intro hd
  let _ : Fact q.Prime := ⟨hq⟩
  have hs := (ZMod.exists_sq_eq_two_iff (p := q) (by omega)).2 (Or.inr h8)
  have hz : (2 : ZMod q) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ q).2 hd
  have he : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have h4 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).1 (he ▸ hs.pow a)
  omega


lemma child_residues {q : ℕ} (hv : (1 + q).factorization 2 % 4 = 3)
    (hr : ordCompl[2] (1+q) % 5 = 1 ∨ ordCompl[2] (1+q) % 5 = 3) :
    q % 5 = 2 ∨ q % 5 = 3 := by
  have hs := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
  change 2 ^ (1+q).factorization 2 * ordCompl[2] (1+q) = 1+q at hs
  have h := congrArg (fun n : ℕ => n % 5) hs
  change (2 ^ (1+q).factorization 2 * ordCompl[2] (1+q)) % 5 = (1+q) % 5 at h
  rw [Nat.mul_mod, (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.two_pow_mod_five _).2 hv] at h
  rcases hr with hr | hr <;> rw [hr] at h <;> omega

lemma dyadic_pattern {q s j : ℕ} (hs : s.Prime) (hbig : 5 < s) (hq3 : q % 3 = 1)
    (hq5 : q % 5 = 2 ∨ q % 5 = 3) (he : 1 + s = 2 ^ j * q) :
    (q % 5 = 2 ∧ j % 4 = 1) ∨ (q % 5 = 3 ∧ j % 4 = 3) := by
  have hn (p : ℕ) (hp : 1 < p) (hle : p ≤ 5) : s % p ≠ 0 := by
    intro h
    have := (hs.dvd_iff_eq (by omega : p ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hn3 := hn 3 (by decide) (by decide)
  have hn5 := hn 5 (by decide) (by decide)
  have h3 : (1+s)%3 = (2^j*q)%3 := congrArg (fun n : ℕ => n%3) he
  rw [Nat.mul_mod, OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.two_pow_mod_three, hq3] at h3
  have hu : j % 2 ≠ 0 := by intro h; simp [h] at h3; omega
  have h5 : (1+s)%5 = (2^j*q)%5 := congrArg (fun n : ℕ => n%5) he
  rw [Nat.mul_mod] at h5
  rcases (by omega : j % 4 = 1 ∨ j % 4 = 3) with hj | hj
  · rw [(OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.two_pow_mod_five _).1 hj] at h5
    rcases hq5 with h | h
    · exact Or.inl ⟨h, hj⟩
    · rw [h] at h5; omega
  · rw [(OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.two_pow_mod_five _).2 hj] at h5
    rcases hq5 with h | h
    · rw [h] at h5; omega
    · exact Or.inr ⟨h, hj⟩


theorem successor_residues {x y j : ℕ} (hy : y.Prime) (hlarge : 5 < y)
    (hx3 : x % 3 = 1) (hx5 : x % 5 = 3) (he : 1 + y = 2 ^ j * x) :
    j % 4 = 3 ∧ y % 3 = 1 ∧ y % 5 = 3 ∧ y % 8 = 7 := by
  have hj : j % 4 = 3 := ((dyadic_pattern hy hlarge hx3 (Or.inr hx5) he).resolve_left
    (fun h => by omega)).2
  have h3 : (1 + y) % 3 = (2 ^ j * x) % 3 := congrArg (fun n : ℕ => n % 3) he
  rw [Nat.mul_mod, OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.two_pow_mod_three, if_neg (by omega), hx3] at h3
  have h5 : (1 + y) % 5 = (2 ^ j * x) % 5 := congrArg (fun n : ℕ => n % 5) he
  rw [Nat.mul_mod, (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.two_pow_mod_five j).2 hj, hx5] at h5
  have h8 : 8 ∣ 1 + y := by
    rw [he]
    exact dvd_mul_of_dvd_left (show (2 : ℕ) ^ 3 ∣ 2 ^ j from pow_dvd_pow 2 (by omega)) x
  exact ⟨hj, by omega, by omega, by omega⟩

/-- The other admissible residue class enters the class three modulo five
after its first pure step, with exponent one modulo four. -/
theorem successor_of_two {x y j : ℕ} (hy : y.Prime) (hlarge : 5 < y)
    (hx3 : x % 3 = 1) (hx5 : x % 5 = 2) (he : 1 + y = 2 ^ j * x) :
    j % 4 = 1 ∧ y % 3 = 1 ∧ y % 5 = 3 := by
  have hj : j % 4 = 1 := ((dyadic_pattern hy hlarge hx3 (Or.inl hx5) he).resolve_right
    (fun h => by omega)).2
  have h3 : (1 + y) % 3 = (2 ^ j * x) % 3 := congrArg (fun n : ℕ => n % 3) he
  rw [Nat.mul_mod, OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.two_pow_mod_three, if_neg (by omega), hx3] at h3
  have h5 : (1 + y) % 5 = (2 ^ j * x) % 5 := congrArg (fun n : ℕ => n % 5) he
  rw [Nat.mul_mod, (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.two_pow_mod_five j).1 hj, hx5] at h5
  exact ⟨hj, by omega, by omega⟩


theorem pure_path_locked {S : Finset ℕ} {x y : ℕ} (hp : ∀ s ∈ S, s.Prime)
    (hx : x ∈ S) (hx3 : x % 3 = 1) (hx5 : x % 5 = 3) (hx8 : x % 8 = 7)
    (hpath : Relation.ReflTransGen (fun x y : ℕ => x < y ∧ y ∈ S ∧ ∃ j : ℕ, 1 + y = 2 ^ j * x) x y) :
    y ∈ S ∧ y % 3 = 1 ∧ y % 5 = 3 ∧ y % 8 = 7 := by
  induction hpath with
  | refl => exact ⟨hx, hx3, hx5, hx8⟩
  | tail _ hstep ih =>
    obtain ⟨hxy, hyS, j, he⟩ := hstep
    obtain ⟨_, h3, h5, h8⟩ := ih
    obtain ⟨_, hy3, hy5, hy8⟩ := successor_residues (hp _ hyS) (by omega) h3 h5 he
    exact ⟨hyS, hy3, hy5, hy8⟩

/-- For ANY pure path from an assigned prime to a variable-seed divisor, the
seed divisor is exactly the immediate Cunningham successor. No long pure path
can reach another divisor of 2^a+1. This uses no balance equation. -/
theorem pure_path_to_seed {S : Finset ℕ} {a q t : ℕ} (hp : ∀ s ∈ S, s.Prime)
    (hq : q ∈ S) (h32 : 32 ∣ 1 + q) (hv : (1 + q).factorization 2 % 4 = 3)
    (hq3 : q % 3 = 1) (hr5 : ordCompl[2] (1 + q) % 5 = 1 ∨ ordCompl[2] (1 + q) % 5 = 3)
    (hpath : Relation.ReflTransGen (fun x y : ℕ => x < y ∧ y ∈ S ∧ ∃ j : ℕ, 1 + y = 2 ^ j * x) q t) (hseed : t ∣ 2 ^ a + 1) :
    q % 5 = 2 ∧ t = 2 * q - 1 ∧ t ∈ S ∧ t % 8 = 5 ∧ q < t ∧ t ∈ S ∧ ∃ j : ℕ, 1 + t = 2 ^ j * q := by
  have hq8 : q % 8 = 7 := by omega
  have hforbid {x : ℕ} (hx : x ∈ S) (h3 : x % 3 = 1) (h5 : x % 5 = 3) (h8 : x % 8 = 7)
      (h : Relation.ReflTransGen (fun x y : ℕ => x < y ∧ y ∈ S ∧ ∃ j : ℕ, 1 + y = 2 ^ j * x) x t) : False := by
    obtain ⟨ht, _, _, ht8⟩ := pure_path_locked hp hx h3 h5 h8 h
    exact seed_avoid_seven a t (hp _ ht) ht8 hseed
  rcases child_residues hv hr5 with hq5 | hq5
  · rcases hpath.cases_head with rfl | ⟨s, hstep, htail⟩
    · exact False.elim (seed_avoid_seven a q
        (hp _ hq) hq8 hseed)
    obtain ⟨hqs, hs, j, he⟩ := hstep
    obtain ⟨hjs, hs3, hs5⟩ := successor_of_two (hp s hs) (by omega) hq3 hq5 he
    have hj1 : j = 1 := by
      by_contra hj
      have h8 : 8 ∣ 1 + s := by
        rw [he]
        exact dvd_mul_of_dvd_left (show (2 : ℕ) ^ 3 ∣ 2 ^ j from pow_dvd_pow 2 (by omega)) q
      exact hforbid hs hs3 hs5 (by omega) htail
    rcases htail.cases_head with rfl | ⟨u, hsu, hut⟩
    · rw [hj1, pow_one] at he
      exact ⟨hq5, by omega, hs, by omega, hqs, hs, 1, by simpa using he⟩
    · obtain ⟨hsu, hu, k, hk⟩ := hsu
      obtain ⟨_, hu3, hu5, hu8⟩ := successor_residues (hp _ hu) (by omega) hs3 hs5 hk
      exact False.elim (hforbid hu hu3 hu5 hu8 hut)
  · exact False.elim (hforbid hq hq3 hq5 hq8 hpath)


/-- A prime divisor of `2 ^ a + 1` that is five modulo eight forces `a` to
be twice an odd integer. -/
theorem seed_five_mod_eight {a t : ℕ} (ht : t.Prime) (h8 : t % 8 = 5)
    (hd : t ∣ 2 ^ a + 1) : a % 4 = 2 := by
  let _ : Fact t.Prime := ⟨ht⟩
  let _ : Fact (2 < t) := ⟨by omega⟩
  have hs : (2 : ZMod t) ^ a = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ t).2 hd
  have haEven : a % 2 = 0 := by
    by_contra h
    have hsquare : IsSquare (-2 : ZMod t) := by
      refine ⟨2 ^ ((a + 1) / 2), ?_⟩
      rw [← pow_add, show (a + 1) / 2 + (a + 1) / 2 = a + 1 by omega, pow_succ, hs]
      simp
    have := (ZMod.exists_sq_eq_neg_two_iff (p := t) (by omega)).mp hsquare
    omega
  by_contra h
  have ha4 : 4 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  obtain ⟨k, hk⟩ := ha4
  have htwo : (2 : ZMod t) ≠ 0 := by
    intro hz
    have hd2 := (ZMod.natCast_eq_zero_iff 2 t).1 (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd2
    omega
  have ho : Odd ((t - 1) / 4) := Nat.odd_iff.mpr (by omega)
  have hswap : a * ((t - 1) / 4) = (t - 1) * k := by
    rw [hk, Nat.mul_right_comm, show 4 * ((t - 1) / 4) = t - 1 by omega]
  have hpow := congrArg (fun z : ZMod t => z ^ ((t - 1) / 4)) hs
  change ((2 : ZMod t) ^ a) ^ ((t - 1) / 4) = (-1) ^ ((t - 1) / 4) at hpow
  rw [← pow_mul, hswap, pow_mul, ZMod.pow_card_sub_one_eq_one htwo, one_pow, ho.neg_one_pow] at hpow
  exact ZMod.neg_one_ne_one hpow.symm

/-- Locate the first edge which is not a power-of-two multiple. -/
lemma first_mixed_edge {S : Finset ℕ} {q t : ℕ} :
    let edge := (fun x y : ℕ => x < y ∧ y ∈ S ∧ x ∣ 1 + y)
    let pure := (fun x y : ℕ => x < y ∧ y ∈ S ∧ ∃ j : ℕ, 1 + y = 2 ^ j * x)
    Relation.ReflTransGen edge q t → Relation.ReflTransGen pure q t ∨
      ∃ x y : ℕ, Relation.ReflTransGen pure q x ∧ edge x y ∧
        (¬ ∃ j : ℕ, 1 + y = 2 ^ j * x) ∧ Relation.ReflTransGen edge y t := by
  intro edge pure path
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl .refl
  | head step tail ih =>
    rename_i x y
    by_cases powers : ∃ j : ℕ, 1 + y = 2 ^ j * x
    · have dyadic : pure x y := ⟨step.1, step.2.1, powers⟩
      rcases ih with allPure | ⟨u, v, pref, mixed, hm, suff⟩
      · exact Or.inl (allPure.head dyadic)
      · exact Or.inr ⟨u, v, pref.head dyadic, mixed, hm, suff⟩
    · exact Or.inr ⟨x, y, .refl, step, powers, tail⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2.H2 := by
  classical
  intro direct mixed c hc hcPow
  obtain ⟨K1, hK1⟩ := direct c hc hcPow
  obtain ⟨K2, hK2⟩ := mixed c hc hcPow
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  refine ⟨Nat.log 127 U + K1 + K2, ?_⟩
  intro a S b u ha hsize hsub hprime hbal
  let B := 2 ^ a + 1
  let edge := (fun x y : ℕ => x < y ∧ y ∈ S ∧ x ∣ 1 + y)
  let pure := (fun x y : ℕ => x < y ∧ y ∈ S ∧ ∃ j : ℕ, 1 + y = 2 ^ j * x)
  let reaches := fun M q : ℕ => ∃ t ∈ S, t ∣ M ∧ Relation.ReflTransGen edge q t
  let T := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
    r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧
    7 ≤ (1 + q).factorization 2 ∧ 13 ≤ r ∧ 1663 ≤ q)
  let C := S.filter (fun q => 7 ≤ (1 + q).factorization 2 ∧ reaches U q)
  let D := T.filter (fun q => a % 4 = 2 ∧ q % 5 = 2 ∧ 2 * q - 1 ∈ S ∧ (2 * q - 1) ∣ B)
  let M := T.filter (fun q => ¬ reaches U q ∧
    ∃ t ∈ S, t ∣ B ∧ ∃ x y : ℕ, Relation.ReflTransGen pure q x ∧ edge x y ∧
      (¬ ∃ j : ℕ, 1 + y = 2 ^ j * x) ∧ Relation.ReflTransGen edge y t)
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2 < p :=
    ⟨(hprime p hp).1, (Finset.mem_Icc.mp (hsub hp)).1⟩
  have hU : 0 < U := Finset.prod_pos (fun p _ => by omega)
  have hC : C.card ≤ Nat.log 127 U :=
    (Nat.le_log_iff_pow_le (by decide) hU.ne').2 (high_primes_reaching_fixed_factor S hU hS)
  have hD : D.card ≤ K1 := hK1 a S ha hsize hsub hprime hbal
  have hM : M.card ≤ K2 := hK2 a S ha hsize hsub hprime hbal
  have balance : (B * U) * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s := by
    change ((2^a+1) * U) * _ = _
    rwa [← split_core (a := a) (by omega) hc]
  have cover : T ⊆ (C ∪ D) ∪ M := by
    intro q hq
    obtain ⟨hqS, _, h128, hv, _, hq3, hr5, h7, _, _⟩ := Finset.mem_filter.mp hq
    by_cases core : reaches U q
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqS, h7, core⟩))
    obtain ⟨t, ht, hseed, path⟩ := (reaches_one_factor S hS balance hqS).resolve_left core
    rcases first_mixed_edge path with allPure | first
    · have h32 : 32 ∣ 1 + q := dvd_trans (by decide : 32 ∣ 128) h128
      obtain ⟨hq5, eq, _, ht8, _⟩ := pure_path_to_seed (fun s hs => (hS s hs).1) hqS h32 hv hq3 hr5 allPure hseed
      have ha4 := seed_five_mod_eight (hS t ht).1 ht8 hseed
      subst t
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, ha4, hq5, ht, hseed⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, core, t, ht, hseed, first⟩)
  exact (Finset.card_le_card cover).trans <| (Finset.card_union_le _ _).trans <|
    Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hC hD)) hM

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2
