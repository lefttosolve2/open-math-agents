import OMAStatements.S_oeis_a382655
-- Credit: @jsnider3

/-!
Proof that A382655 is a permutation of the numbers greater than 1 that are not prime powers.

Write b k for the term with index k + 1 and call t ^ e an exact component of n when t is a
prime and e is the exponent of t in n. Rel m k holds exactly when m and k share a prime, every
shared prime has the same exponent in both, and each has a prime not dividing the other. So
every term has two distinct prime factors. The candidate sets are always nonempty, the terms
are distinct, and a value related to infinitely many terms must appear.

Claim 1: some exact component recurs in infinitely many terms. Otherwise every component of
late terms is large. Take a late index m with b (m + 1) larger than b m and q the least prime not
dividing b m. Some component x of b m has x q below b m (Bertrand when q is at least 7), so x q
is an earlier term b i. Then r u, with u the smaller component of b i and r a prime up to 5 not
dividing b i, is related to b i and unused, but every term related to b i exceeds 5 u.

Claim 2: some exact component p ^ e recurs together with a prime r not dividing the term.
Otherwise late terms with component p ^ e are divisible by 2, 3 and 5. If those terms were
eventually all terms, q p ^ e would be a smaller unused candidate, an infinite descent. So
infinitely many such terms follow a term not divisible by p, which then has a bounded
component t ^ d; pigeonhole gives infinitely many terms with component t ^ d avoiding p.

Claim 3: then every p ^ e r ^ f appears, hence every n with component p ^ e and r not
dividing n. Chaining through p ^ e u v ^ c and u q ^ g s ^ h with large primes u, v, w, s
shows that every number with two distinct prime factors appears.
-/

namespace OMAproof

open OMA.S_oeis_a382655 Finset
open Nat

-- The relation

/-- Two distinct primes divide `n`. -/
def TwoP (n : ℕ) : Prop :=
  0 < n ∧ ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n

lemma rel_pos {m k : ℕ} (h : Rel m k) : 0 < m ∧ 0 < k := by
  obtain ⟨_, h2, h3, _, _⟩ := h
  constructor
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hm] at h2
    · exact hm
  · rcases Nat.eq_zero_or_pos k with n3 | n3
    · simp [n3] at h3
    · exact n3

lemma rel_mk {c x y : ℕ} (hc : 1 < c) (hx : 1 < x) (hy : 1 < y) (c3 : Nat.Coprime x y)
    (hxc : Nat.Coprime x c) (hyc : Nat.Coprime y c) : Rel (c * x) (c * y) := by
  have k6 : Nat.gcd (c * x) (c * y) = c := by
    rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one c3, mul_one]
  have j1 : 0 < c := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [k6]
  · exact hc
  · rw [Nat.mul_div_cancel_left _ j1]; exact hx
  · rw [Nat.mul_div_cancel_left _ j1]; exact hy
  · rw [Nat.mul_div_cancel_left _ j1]
    exact Nat.Coprime.mul_right hxc c3
  · rw [Nat.mul_div_cancel_left _ j1]
    exact Nat.Coprime.mul_right hyc c3.symm

lemma rel_eq {m k t : ℕ} (h : Rel m k) (ht : t.Prime) (hm : t ∣ m) (n3 : t ∣ k) :
    m.factorization t = k.factorization t := by
  obtain ⟨q4, z2⟩ := rel_pos h
  obtain ⟨_, _, _, h4, h5⟩ := h
  have hg0 : Nat.gcd m k ≠ 0 := by
    intro h0; rw [Nat.gcd_eq_zero_iff] at h0; omega
  have hgm : Nat.gcd m k ∣ m := Nat.gcd_dvd_left m k
  have hgk : Nat.gcd m k ∣ k := Nat.gcd_dvd_right m k
  have hfm := (factorization_le_iff_dvd hg0 (by omega)).2 hgm t
  have hfk := (factorization_le_iff_dvd hg0 (by omega)).2 hgk t
  have hdm : (m / Nat.gcd m k).factorization t =
      m.factorization t - (Nat.gcd m k).factorization t := by
    rw [factorization_div hgm]; rfl
  have hdk : (k / Nat.gcd m k).factorization t =
      k.factorization t - (Nat.gcd m k).factorization t := by
    rw [factorization_div hgk]; rfl
  by_contra hne
  rcases lt_or_gt_of_ne hne with z9 | z9
  · have b2 : t ∣ k / Nat.gcd m k := dvd_of_factorization_pos (by omega)
    have := Nat.dvd_gcd b2 hm
    rw [h5] at this
    exact ht.one_lt.ne' (dvd_one.1 this)
  · have b2 : t ∣ m / Nat.gcd m k := dvd_of_factorization_pos (by omega)
    have := Nat.dvd_gcd b2 n3
    rw [h4] at this
    exact ht.one_lt.ne' (dvd_one.1 this)

lemma rel_shared {m k : ℕ} (h : Rel m k) : ∃ t, t.Prime ∧ t ∣ m ∧ t ∣ k := by
  obtain ⟨t, ht, b2⟩ := exists_prime_and_dvd (show Nat.gcd m k ≠ 1 by have := h.1; omega)
  exact ⟨t, ht, b2.trans (Nat.gcd_dvd_left m k), b2.trans (Nat.gcd_dvd_right m k)⟩

lemma rel_new_left {m k : ℕ} (h : Rel m k) : ∃ t, t.Prime ∧ t ∣ m ∧ ¬ t ∣ k := by
  obtain ⟨t, ht, b2⟩ :=
    exists_prime_and_dvd (show m / Nat.gcd m k ≠ 1 by have := h.2.1; omega)
  refine ⟨t, ht, b2.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m k)), fun n3 => ?_⟩
  have := Nat.dvd_gcd b2 n3
  rw [h.2.2.2.1] at this
  exact ht.one_lt.ne' (dvd_one.1 this)

lemma rel_new_right {m k : ℕ} (h : Rel m k) : ∃ t, t.Prime ∧ t ∣ k ∧ ¬ t ∣ m := by
  obtain ⟨t, ht, b2⟩ :=
    exists_prime_and_dvd (show k / Nat.gcd m k ≠ 1 by have := h.2.2.1; omega)
  refine ⟨t, ht, b2.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m k)), fun hm => ?_⟩
  have := Nat.dvd_gcd b2 hm
  rw [h.2.2.2.2] at this
  exact ht.one_lt.ne' (dvd_one.1 this)

lemma twoP_right {m k : ℕ} (h : Rel m k) : TwoP k := by
  obtain ⟨t, ht, htm, a1⟩ := rel_shared h
  obtain ⟨s, hs, hsk, hsm⟩ := rel_new_right h
  refine ⟨(rel_pos h).2, t, s, ht, hs, ?_, a1, hsk⟩
  rintro rfl; exact hsm htm

lemma twoP_iff (m : ℕ) : TwoP m ↔ 1 < m ∧ ¬ IsPrimePow m := by
  constructor
  · rintro ⟨hm, p, q, hp, hq, a3, q5, z5⟩
    refine ⟨?_, ?_⟩
    · by_contra h1
      have h1' : m = 1 := by omega
      rw [h1'] at q5
      exact hp.one_lt.ne' (dvd_one.1 q5)
    · intro p3
      obtain ⟨r, e, hr, he, hre⟩ := (isPrimePow_nat_iff _).1 p3
      rw [← hre] at q5 z5
      have h1 := (prime_dvd_prime_iff_eq hp hr).1 (hp.dvd_of_dvd_pow q5)
      have h2 := (prime_dvd_prime_iff_eq hq hr).1 (hq.dvd_of_dvd_pow z5)
      exact a3 (h1.trans h2.symm)
  · rintro ⟨hm, p3⟩
    refine ⟨by omega, ?_⟩
    have hp : m.minFac.Prime := minFac_prime (by omega)
    have q5 : m.minFac ∣ m := minFac_dvd m
    have hc : m / m.minFac ^ m.factorization m.minFac ≠ 1 := by
      intro h1
      apply p3
      have := ordProj_mul_ordCompl_eq_self m m.minFac
      rw [h1, mul_one] at this
      rw [← this]
      exact (isPrimePow_nat_iff _).2
        ⟨m.minFac, _, hp, hp.factorization_pos_of_dvd (by omega) q5, rfl⟩
    obtain ⟨q, hq, hqd⟩ := exists_prime_and_dvd hc
    refine ⟨m.minFac, q, hp, hq, ?_, q5, hqd.trans (ordCompl_dvd m _)⟩
    intro a3
    rw [← a3] at hqd
    exact not_dvd_ordCompl hp (by omega) hqd

lemma dvd_compl {n p s : ℕ} (hp : p.Prime) (hs : s.Prime) (hsp : s ≠ p) (hsn : s ∣ n) :
    s ∣ n / p ^ n.factorization p := by
  have h := hsn
  rw [← ordProj_mul_ordCompl_eq_self n p] at h
  rcases (Nat.Prime.dvd_mul hs).1 h with h1 | h1
  · exact absurd ((prime_dvd_prime_iff_eq hs hp).1 (hs.dvd_of_dvd_pow h1)) hsp
  · exact h1

lemma one_lt_pp {n p : ℕ} (hp : p.Prime) (k5 : 0 < n) (b5 : p ∣ n) :
    1 < p ^ n.factorization p :=
  one_lt_pow (hp.factorization_pos_of_dvd k5.ne' b5).ne' hp.one_lt

lemma le_pp {n p : ℕ} (hp : p.Prime) (k5 : 0 < n) (b5 : p ∣ n) :
    p ≤ p ^ n.factorization p :=
  le_self_pow (hp.factorization_pos_of_dvd k5.ne' b5).ne' p

lemma one_lt_compl {n p s : ℕ} (hp : p.Prime) (k5 : 0 < n) (hs : s.Prime) (hsp : s ≠ p)
    (hsn : s ∣ n) : 1 < n / p ^ n.factorization p := by
  have hd := dvd_compl hp hs hsp hsn
  have h0 : n / p ^ n.factorization p ≠ 0 := by
    intro h0
    have := ordProj_mul_ordCompl_eq_self n p
    rw [h0, mul_zero] at this
    omega
  have h1 : n / p ^ n.factorization p ≠ 1 := by
    intro h1; rw [h1] at hd; exact hs.one_lt.ne' (dvd_one.1 hd)
  generalize n / p ^ n.factorization p = c at h0 h1 ⊢
  omega

/-- If `p ∣ n`, `n` has two prime factors and `y > 1` is coprime to `n`, then `n` is related
to `p^e * y`, where `p^e` is the exact power of `p` dividing `n`. -/
lemma rel_comp {n p y : ℕ} (hp : p.Prime) (k5 : TwoP n) (b5 : p ∣ n) (hy : 1 < y)
    (hyn : Nat.Coprime y n) : Rel n (p ^ n.factorization p * y) := by
  obtain ⟨z4, q, r, hq, hr, hqr, hqn, y8⟩ := k5
  have hx : 1 < n / p ^ n.factorization p := by
    by_cases y2 : q = p
    · exact one_lt_compl hp z4 hr (fun h => hqr (y2.trans h.symm)) y8
    · exact one_lt_compl hp z4 hq y2 hqn
  have z3 : Nat.Coprime (n / p ^ n.factorization p) (p ^ n.factorization p) :=
    Nat.Coprime.pow_right _ (coprime_ordCompl hp z4.ne').symm
  have h := rel_mk (one_lt_pp hp z4 b5) hx hy
    (Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd (ordProj_dvd n p)) hyn.symm) z3
    (Nat.Coprime.coprime_dvd_right (ordProj_dvd n p) hyn)
  rwa [ordProj_mul_ordCompl_eq_self] at h

lemma two_comp_le {n p q : ℕ} (k5 : 0 < n) (hp : p.Prime) (hq : q.Prime) (a3 : p ≠ q) :
    p ^ n.factorization p * q ^ n.factorization q ≤ n :=
  le_of_dvd k5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_pow_primes _ _ hp hq a3)
    (ordProj_dvd n p) (ordProj_dvd n q))

lemma three_comp_le {n p q r : ℕ} (k5 : 0 < n) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (a3 : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    p ^ n.factorization p * q ^ n.factorization q * r ^ n.factorization r ≤ n :=
  le_of_dvd k5 (Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (Nat.Coprime.mul (coprime_pow_primes _ _ hp hr hpr) (coprime_pow_primes _ _ hq hr hqr))
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_pow_primes _ _ hp hq a3)
      (ordProj_dvd n p) (ordProj_dvd n q)) (ordProj_dvd n r))

-- The sequence, indexed from 0

/-- `b k = a (k + 1)`. -/
noncomputable def b (k : ℕ) : ℕ := (terms k).getD k 0

lemma terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma b_succ_raw (k : ℕ) : b (k + 1) =
    sInf {v : ℕ | 0 < v ∧ v ∉ terms k ∧ Rel ((terms k).getLast?.getD 0) v} := by
  unfold b
  rw [terms, List.getD_append_right _ _ _ _ (by rw [terms_length])]
  simp [terms_length]

lemma terms_succ (k : ℕ) : terms (k + 1) = terms k ++ [b (k + 1)] := by
  rw [b_succ_raw]; rfl

lemma b_zero : b 0 = 6 := rfl

lemma terms_eq (k : ℕ) : terms k = (List.range (k + 1)).map b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms_succ, ih]
    conv_rhs => rw [List.range_succ, List.map_append]
    rfl

lemma mem_terms (k v : ℕ) : v ∈ terms k ↔ ∃ j ≤ k, b j = v := by
  rw [terms_eq]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, h⟩; exact ⟨j, by omega, h⟩
  · rintro ⟨j, hj, h⟩; exact ⟨j, by omega, h⟩

lemma last_terms (k : ℕ) : (terms k).getLast?.getD 0 = b k := by
  cases k with
  | zero => rfl
  | succ k => rw [terms_succ]; simp

lemma b_succ (k : ℕ) : b (k + 1) = sInf {v : ℕ | 0 < v ∧ v ∉ terms k ∧ Rel (b k) v} := by
  rw [b_succ_raw, last_terms]

lemma a_succ (k : ℕ) : a (k + 1) = b k := by
  simp [a, b]

lemma le_sumB {j N : ℕ} (h : j < N) : b j ≤ ∑ i ∈ range N, b i :=
  Finset.single_le_sum (f := b) (fun _ _ => zero_le _) (Finset.mem_range.2 h)

lemma exists_cand (k : ℕ) (h : TwoP (b k)) : ∃ v, 0 < v ∧ v ∉ terms k ∧ Rel (b k) v := by
  have z2 := h.1
  obtain ⟨p, _, hp, _, _, b1, _⟩ := h.2
  obtain ⟨q, c4, hq⟩ := exists_infinite_primes (∑ i ∈ range (k + 1), b i + 1)
  have hbk := le_sumB (show k < k + 1 by omega)
  have k4 : ¬ q ∣ b k := fun hd => by have := le_of_dvd z2 hd; omega
  have p3 := one_lt_pp hp z2 b1
  refine ⟨p ^ (b k).factorization p * q, mul_pos (pow_pos hp.pos _) hq.pos, ?_,
    rel_comp hp h b1 hq.one_lt ((Nat.Prime.coprime_iff_not_dvd hq).2 k4)⟩
  rw [mem_terms]
  rintro ⟨j, hj, hjv⟩
  have h1 := le_sumB (show j < k + 1 by omega)
  have h2 : q ≤ p ^ (b k).factorization p * q := Nat.le_mul_of_pos_left q (by omega)
  omega

lemma step (k : ℕ) (h : TwoP (b k)) :
    0 < b (k + 1) ∧ b (k + 1) ∉ terms k ∧ Rel (b k) (b (k + 1)) := by
  rw [b_succ]
  exact sInf_mem (exists_cand k h)

lemma twoP_b (k : ℕ) : TwoP (b k) := by
  induction k with
  | zero =>
    rw [b_zero]
    exact ⟨by norm_num, 2, 3, prime_two, prime_three, by norm_num, by norm_num, by norm_num⟩
  | succ k ih => exact twoP_right (step k ih).2.2

lemma b_pos (k : ℕ) : 0 < b k := (twoP_b k).1

lemma b_rel (k : ℕ) : Rel (b k) (b (k + 1)) := (step k (twoP_b k)).2.2

lemma b_fresh (k : ℕ) : ∀ j ≤ k, b j ≠ b (k + 1) := by
  intro j hj h
  exact (step k (twoP_b k)).2.1 ((mem_terms k _).2 ⟨j, hj, h⟩)

lemma b_inj : Function.Injective b := by
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with z9 | z9
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact b_fresh k i (by omega) h
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact b_fresh k j (by omega) h.symm

lemma b_le (k v : ℕ) (hv : 0 < v) (hr : Rel (b k) v) (k5 : ∀ j ≤ k, b j ≠ v) :
    b (k + 1) ≤ v := by
  rw [b_succ]
  refine Nat.sInf_le ⟨hv, ?_, hr⟩
  rw [mem_terms]
  rintro ⟨j, hj, h⟩
  exact k5 j hj h

/-- Minimality: a related value below the next term has already been used. -/
lemma b_min (k v : ℕ) (hv : 0 < v) (hr : Rel (b k) v) (z9 : v < b (k + 1)) :
    ∃ j ≤ k, b j = v := by
  by_contra hc
  push_neg at hc
  have := b_le k v hv hr hc
  omega

/-- Forcing: a value related to infinitely many terms appears. -/
lemma appears (v : ℕ) (hv : 0 < v) (h : {k | Rel (b k) v}.Infinite) : ∃ j, b j = v := by
  by_contra hc
  push_neg at hc
  apply h
  have hsub : {k | Rel (b k) v} ⊆ (fun k => b (k + 1)) ⁻¹' Set.Iic v := fun k n3 =>
    b_le k v hv n3 (fun j _ => hc j)
  refine Set.Finite.subset (Set.Finite.preimage ?_ (Set.finite_Iic v)) hsub
  intro x _ y _ c3
  have := b_inj c3
  omega

lemma inf_of_vals (S : ℕ → Prop) (v : ℕ → ℕ) (hv : Function.Injective v)
    (happ : ∀ e, ∃ i, b i = v e) (hS : ∀ e, S (v e)) : {k | S (b k)}.Infinite := by
  choose f hf using happ
  have hfi : Function.Injective f := fun x y h => hv (by rw [← hf x, ← hf y, h])
  exact Set.infinite_of_injective_forall_mem hfi (fun e => by
    show S (b (f e)); rw [hf e]; exact hS e)

/-- `b` cannot decrease forever. -/
lemma exists_up (N : ℕ) : ∃ m, N ≤ m ∧ b m < b (m + 1) := by
  by_contra hc
  push_neg at hc
  have hdec : ∀ t, b (N + t) + t ≤ b N := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := hc (N + t) (by omega)
      have h2 : b (N + t + 1) ≠ b (N + t) := fun h => by have := b_inj h; omega
      have h3 : N + (t + 1) = N + t + 1 := by omega
      rw [h3]; omega
  have := hdec (b N + 1)
  omega

-- Exact prime-power components

lemma fact_ppq {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (a3 : p ≠ q) :
    (p ^ e * q).factorization p = e ∧ (p ^ e * q).factorization q = 1 := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero]
  simp [Nat.Prime.factorization_pow hp, Nat.Prime.factorization hq, a3, Ne.symm a3]

lemma prime_of_dvd_ppq {p q e s : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hd : s ∣ p ^ e * q) : s = p ∨ s = q := by
  rcases (Nat.Prime.dvd_mul hs).1 hd with h | h
  · exact Or.inl ((prime_dvd_prime_iff_eq hs hp).1 (hs.dvd_of_dvd_pow h))
  · exact Or.inr ((prime_dvd_prime_iff_eq hs hq).1 h)

/-- Every prime-power component of `n` exceeds `B`. -/
def Big (B n : ℕ) : Prop := ∀ t, t.Prime → t ∣ n → B < t ^ n.factorization t

/-- The indices where `p^e` is the exact power of `p` in the term. -/
def CS (p e : ℕ) : Set ℕ := {n | p ∣ b n ∧ (b n).factorization p = e}

lemma big_eventually (H : ∀ p e, p.Prime → (CS p e).Finite) (B : ℕ) :
    ∃ N, ∀ n, N ≤ n → Big B (b n) := by
  have y1 : (⋃ p ∈ range (B + 1), ⋃ e ∈ range (B + 1),
      {n | p.Prime ∧ n ∈ CS p e}).Finite := by
    refine Set.Finite.biUnion (range (B + 1)).finite_toSet fun p _ => ?_
    refine Set.Finite.biUnion (range (B + 1)).finite_toSet fun e _ => ?_
    by_cases hp : p.Prime
    · exact (H p e hp).subset fun n k5 => k5.2
    · exact Set.finite_empty.subset fun n k5 => hp k5.1
  obtain ⟨N, hN⟩ := y1.bddAbove
  refine ⟨N + 1, fun n k5 t ht htn => ?_⟩
  by_contra hle
  have h1 := le_pp ht (b_pos n) htn
  have h2 : (b n).factorization t < t ^ (b n).factorization t := Nat.lt_pow_self ht.one_lt
  have z8 : n ∈ ⋃ p ∈ range (B + 1), ⋃ e ∈ range (B + 1), {n | p.Prime ∧ n ∈ CS p e} :=
    Set.mem_biUnion (Finset.mem_range.2 (by omega))
      (Set.mem_biUnion (Finset.mem_range.2 (by omega)) ⟨ht, htn, rfl⟩)
  have := hN z8
  omega

/-- Some prime power is an exact component of infinitely many terms. -/
lemma claim1 : ∃ p e, p.Prime ∧ (CS p e).Infinite := by
  by_contra hc
  have H : ∀ p e, p.Prime → (CS p e).Finite := fun p e hp =>
    Set.not_infinite.1 (fun a2 => hc ⟨p, e, hp, a2⟩)
  obtain ⟨N0, hN0⟩ := big_eventually H 5
  obtain ⟨y6, hN2'⟩ := big_eventually H (∑ j ∈ range N0, b j)
  obtain ⟨N3', hN3'⟩ := big_eventually H (∑ j ∈ range (max N0 y6), b j)
  obtain ⟨m, hm, hup⟩ := exists_up (max (max N0 y6) N3')
  have q4 := b_pos m
  have hB5m : Big 5 (b m) := hN0 m (by omega)
  have hBM2m : Big (∑ j ∈ range (max N0 y6), b j) (b m) := hN3' m (by omega)
  have z6 : ∃ q, q.Prime ∧ ¬ q ∣ b m := by
    obtain ⟨q, c4, hq⟩ := exists_infinite_primes (b m + 1)
    exact ⟨q, hq, fun h => by have := le_of_dvd q4 h; omega⟩
  classical
  obtain ⟨hq, z5⟩ := Nat.find_spec z6
  have q1 : ∀ r, r.Prime → r < Nat.find z6 → r ∣ b m := fun r hr y7 => by
    by_contra h; exact Nat.find_min z6 y7 ⟨hr, h⟩
  set q := Nat.find z6
  -- a component `x` of `b m` with `x * q < b m`
  obtain ⟨p, hp, q5, z9⟩ : ∃ p, p.Prime ∧ p ∣ b m ∧ p ^ (b m).factorization p * q < b m := by
    by_cases c7 : q ≤ 5
    · obtain ⟨_, p1, p2, x1, c5, c1, b7, b8⟩ := twoP_b m
      refine ⟨p1, x1, b7, ?_⟩
      have h1 := two_comp_le q4 x1 c5 c1
      have h2 := hB5m p2 c5 b8
      have c6 := one_lt_pp x1 q4 b7
      nlinarith
    · have hq6 : q ≠ 6 := fun h => by rw [h] at hq; norm_num at hq
      obtain ⟨r, hr, hr1, hr2⟩ := exists_prime_lt_and_le_two_mul ((q - 1) / 2) (by omega)
      have y7 : r < q := by omega
      have h2 := q1 2 prime_two (by omega)
      have h3 := q1 3 prime_three (by omega)
      have y9 := q1 r hr y7
      refine ⟨2, prime_two, h2, ?_⟩
      have hle := three_comp_le q4 prime_two prime_three hr (by norm_num) (by omega)
        (by omega)
      have k8 := hB5m 3 prime_three h3
      have k7 := le_pp hr q4 y9
      have k9 := one_lt_pp prime_two q4 h2
      have h6 : q < 3 ^ (b m).factorization 3 * r ^ (b m).factorization r := by
        have := Nat.mul_le_mul (show 6 ≤ 3 ^ (b m).factorization 3 by omega) k7
        omega
      nlinarith
  have k1 : 0 < (b m).factorization p := hp.factorization_pos_of_dvd q4.ne' q5
  set E := (b m).factorization p
  have y2 : p ≠ q := fun h => z5 (h ▸ q5)
  have q3 : Rel (b m) (p ^ E * q) :=
    rel_comp hp (twoP_b m) q5 hq.one_lt ((Nat.Prime.coprime_iff_not_dvd hq).2 z5)
  obtain ⟨i, -, b4⟩ :=
    b_min m (p ^ E * q) (mul_pos (pow_pos hp.pos _) hq.pos) q3 (by omega)
  have hxM2 : ∑ j ∈ range (max N0 y6), b j < p ^ E := hBM2m p hp q5
  have hxq : p ^ E ≤ b i := by rw [b4]; exact Nat.le_mul_of_pos_right _ hq.pos
  have hiN2 : max N0 y6 ≤ i := by
    by_contra h
    have := le_sumB (show i < max N0 y6 by omega)
    omega
  have x4 : Big (∑ j ∈ range N0, b j) (b i) := hN2' i (by omega)
  obtain ⟨y5, y4⟩ := fact_ppq (e := E) hp hq y2
  rw [← b4] at y5 y4
  have m4 : p ∣ b i := by rw [b4]; exact Dvd.dvd.mul_right (dvd_pow_self p k1.ne') q
  have m5 : q ∣ b i := by rw [b4]; exact Dvd.intro_left _ rfl
  have x3 : ∑ j ∈ range N0, b j < p ^ E := by have := x4 p hp m4; rwa [y5] at this
  have hqM0 : ∑ j ∈ range N0, b j < q := by
    have := x4 q hq m5; rwa [y4, pow_one] at this
  -- the smaller component `u` of `b i`
  obtain ⟨t, ht, hti, hux, huq, huM0⟩ : ∃ t, t.Prime ∧ t ∣ b i ∧
      t ^ (b i).factorization t ≤ p ^ E ∧ t ^ (b i).factorization t ≤ q ∧
      ∑ j ∈ range N0, b j < t ^ (b i).factorization t := by
    by_cases hxq' : p ^ E ≤ q
    · exact ⟨p, hp, m4, by rw [y5], by rw [y5]; exact hxq', by rw [y5]; exact x3⟩
    · exact ⟨q, hq, m5, by rw [y4, pow_one]; omega, by rw [y4, pow_one],
        by rw [y4, pow_one]; exact hqM0⟩
  have q2 : ∀ s, s.Prime → s ∣ b i → s = p ∨ s = q := fun s hs k0 =>
    prime_of_dvd_ppq hp hq hs (b4 ▸ k0)
  -- a prime `r ≤ 5` not dividing `b i`
  obtain ⟨r, hr, hr5, m3⟩ : ∃ r, r.Prime ∧ r ≤ 5 ∧ ¬ r ∣ b i := by
    by_cases h2 : 2 ∣ b i
    · by_cases h3 : 3 ∣ b i
      · refine ⟨5, by norm_num, le_rfl, fun h5 => ?_⟩
        rcases q2 2 prime_two h2 with h2' | h2' <;>
        rcases q2 3 prime_three h3 with h3' | h3' <;>
        rcases q2 5 (by norm_num) h5 with h5' | h5' <;> omega
      · exact ⟨3, prime_three, by norm_num, h3⟩
    · exact ⟨2, prime_two, by norm_num, h2⟩
  have m2 : t ≠ r := fun h => m3 (h ▸ hti)
  have k3 : 0 < t ^ (b i).factorization t := pow_pos ht.pos _
  have z1 : Rel (b i) (t ^ (b i).factorization t * r) :=
    rel_comp ht (twoP_b i) hti hr.one_lt ((Nat.Prime.coprime_iff_not_dvd hr).2 m3)
  have q6 : ∀ j, b j ≠ t ^ (b i).factorization t * r := by
    intro j hj
    by_cases y3 : j < N0
    · have := le_sumB y3
      have : t ^ (b i).factorization t ≤ t ^ (b i).factorization t * r :=
        Nat.le_mul_of_pos_right _ hr.pos
      omega
    · have hB := hN0 j (by omega)
      have hrj : r ∣ b j := by rw [hj]; exact Dvd.intro_left _ rfl
      have hfr := (fact_ppq (e := (b i).factorization t) ht hr m2).2
      have := hB r hr hrj
      rw [hj, hfr, pow_one] at this
      omega
  have hle : b (i + 1) ≤ t ^ (b i).factorization t * r :=
    b_le i _ (mul_pos k3 hr.pos) z1 (fun j _ => q6 j)
  -- the next term is too large
  obtain ⟨s, hs, hsi, hsi1⟩ := rel_shared (b_rel i)
  obtain ⟨s', hs', hs'i1, hs'i⟩ := rel_new_right (b_rel i)
  have hss' : s ≠ s' := fun h => hs'i (h ▸ hsi)
  have heq := rel_eq (b_rel i) hs hsi hsi1
  have hcs : t ^ (b i).factorization t ≤ s ^ (b (i + 1)).factorization s := by
    rw [← heq]
    rcases q2 s hs hsi with h | h
    · rw [h, y5]; exact hux
    · rw [h, y4, pow_one]; exact huq
  have h5 := hN0 (i + 1) (by omega) s' hs' hs'i1
  have h2c := two_comp_le (b_pos (i + 1)) hs hs' hss'
  have e1 : t ^ (b i).factorization t * r ≤ t ^ (b i).factorization t * 5 :=
    mul_le_mul_left _ hr5
  have e2 : t ^ (b i).factorization t * 5 <
      t ^ (b i).factorization t * s' ^ (b (i + 1)).factorization s' := by nlinarith
  have e3 : t ^ (b i).factorization t * s' ^ (b (i + 1)).factorization s' ≤
      s ^ (b (i + 1)).factorization s * s' ^ (b (i + 1)).factorization s' :=
    mul_le_mul_right _ hcs
  omega

lemma fact_pp_pp {p q a c : ℕ} (hp : p.Prime) (hq : q.Prime) (a3 : p ≠ q) :
    (p ^ a * q ^ c).factorization p = a ∧ (p ^ a * q ^ c).factorization q = c := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)]
  simp [Nat.Prime.factorization_pow hp, Nat.Prime.factorization_pow hq, a3, Ne.symm a3]

lemma prime_of_dvd_pp_pp {p q a c s : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hd : s ∣ p ^ a * q ^ c) : s = p ∨ s = q := by
  rcases (Nat.Prime.dvd_mul hs).1 hd with h | h
  · exact Or.inl ((prime_dvd_prime_iff_eq hs hp).1 (hs.dvd_of_dvd_pow h))
  · exact Or.inr ((prime_dvd_prime_iff_eq hs hq).1 (hs.dvd_of_dvd_pow h))

/-- `p, q` the only primes dividing `x`: then `2, 3, 5` cannot all divide `x`. -/
lemma not_all_small {p q x : ℕ} (h : ∀ s, s.Prime → s ∣ x → s = p ∨ s = q)
    (h5 : ∀ r, r.Prime → r ≤ 5 → r ∣ x) : False := by
  rcases h 2 prime_two (h5 2 prime_two (by norm_num)) with a | a <;>
  rcases h 3 prime_three (h5 3 prime_three (by norm_num)) with c | c <;>
  rcases h 5 (by norm_num) (h5 5 (by norm_num) (by norm_num)) with d | d <;> omega

/-- Indices where `p^e` is an exact component and `r` does not divide the term. -/
def CT (p e r : ℕ) : Set ℕ := {n | p ∣ b n ∧ (b n).factorization p = e ∧ ¬ r ∣ b n}

lemma least_nondiv (n : ℕ) (k5 : 0 < n) : ∃ q, q.Prime ∧ ¬ q ∣ n ∧ ∀ r, r.Prime → r < q → r ∣ n := by
  have z6 : ∃ q, q.Prime ∧ ¬ q ∣ n := by
    obtain ⟨q, c4, hq⟩ := exists_infinite_primes (n + 1)
    exact ⟨q, hq, fun h => by have := le_of_dvd k5 h; omega⟩
  classical
  exact ⟨Nat.find z6, (Nat.find_spec z6).1, (Nat.find_spec z6).2, fun r hr y7 => by
    by_contra h; exact Nat.find_min z6 y7 ⟨hr, h⟩⟩

/-- Some exact component recurs together with a prime that recurs as a non-divisor. -/
lemma claim2 : ∃ t d r, t.Prime ∧ r.Prime ∧ r ≠ t ∧ (CT t d r).Infinite := by
  obtain ⟨p, e, hp, hS⟩ := claim1
  by_contra hc
  have HB : ∀ r, r.Prime → r ≠ p → (CT p e r).Finite := fun r hr b3 =>
    Set.not_infinite.1 (fun a2 => hc ⟨p, e, r, hp, hr, b3, a2⟩)
  obtain ⟨n0, z4⟩ := hS.nonempty
  have he0 : 0 < e := by rw [← z4.2]; exact hp.factorization_pos_of_dvd (b_pos n0).ne' z4.1
  have hpe : 2 ≤ p ^ e := le_trans hp.two_le (le_self_pow he0.ne' p)
  -- in `CS p e`, every small prime eventually divides the term
  have hev : ∀ B, ∃ N, ∀ n ∈ CS p e, N ≤ n → ∀ r, r.Prime → r ≤ B → r ∣ b n := by
    intro B
    have y1 : (⋃ r ∈ range (B + 1), {n | r.Prime ∧ r ≠ p ∧ n ∈ CT p e r}).Finite :=
      Set.Finite.biUnion (range (B + 1)).finite_toSet fun r _ => by
        by_cases h : r.Prime ∧ r ≠ p
        · exact (HB r h.1 h.2).subset fun n k5 => k5.2.2
        · exact Set.finite_empty.subset fun n k5 => h ⟨k5.1, k5.2.1⟩
    obtain ⟨N, hN⟩ := y1.bddAbove
    refine ⟨N + 1, fun n k5 hNn r hr hrB => ?_⟩
    by_cases b3 : r = p
    · rw [b3]; exact k5.1
    · by_contra y8
      have := hN (Set.mem_biUnion (Finset.mem_range.2 (by omega)) ⟨hr, b3, k5.1, k5.2, y8⟩)
      omega
  obtain ⟨N, hN⟩ := hev 5
  set U := {n | n ∈ CS p e ∧ N + 1 ≤ n ∧ n - 1 ∉ CS p e}
  -- `U` is infinite, otherwise the terms eventually decrease
  have hU : U.Infinite := by
    intro hUfin
    obtain ⟨N1', hN1'⟩ := hUfin.bddAbove
    have hdown : ∀ d n, n ∈ CS p e → N + 1 + N1' + 1 + d ≤ n → n - d ∈ CS p e := by
      intro d
      induction d with
      | zero => intro n k5 _; simpa using k5
      | succ d ih =>
        intro n k5 hle
        have h1 := ih n k5 (by omega)
        by_contra h2
        have z8 : n - d ∈ U :=
          ⟨h1, by omega, by rwa [show n - d - 1 = n - (d + 1) by omega]⟩
        have := hN1' z8
        omega
    have hall : ∀ m, N + 1 + N1' + 1 ≤ m → m ∈ CS p e := by
      intro m hm
      obtain ⟨n, k5, hmn⟩ := hS.exists_gt m
      have := hdown (n - m) n k5 (by omega)
      rwa [show n - (n - m) = m by omega] at this
    obtain ⟨N2, hN2⟩ := hev (∑ j ∈ range N, b j + 4 * p ^ e + 7)
    have hdesc : ∀ m, N + 1 + N1' + 1 + N2 ≤ m → b (m + 1) < b m := by
      intro m hm
      have p4 := hall m (by omega)
      have hdiv := hN2 m p4 (by omega)
      have q4 := b_pos m
      obtain ⟨q, hq, z5, q1⟩ := least_nondiv (b m) q4
      have hqB : ∑ j ∈ range N, b j + 4 * p ^ e + 7 < q := by
        by_contra h; exact z5 (hdiv q hq (by omega))
      obtain ⟨k, n3⟩ := hq.odd_of_ne_two (by omega)
      obtain ⟨r1, hr1, hr1a, hr1b⟩ := exists_prime_lt_and_le_two_mul (p ^ e) (by omega)
      obtain ⟨r2, hr2, hr2a, hr2b⟩ := exists_prime_lt_and_le_two_mul ((q - 1) / 2) (by omega)
      have h2 := q1 2 prime_two (by omega)
      have hr1m := q1 r1 hr1 (by omega)
      have hr2m := q1 r2 hr2 (by omega)
      have hle := three_comp_le q4 prime_two hr1 hr2 (by omega) (by omega) (by omega)
      have k9 := le_pp prime_two q4 h2
      have c6 := le_pp hr1 q4 hr1m
      have k8 := le_pp hr2 q4 hr2m
      have hbig : p ^ e * q < b m := by
        have h1 : 2 * r1 * r2 ≤ 2 ^ (b m).factorization 2 * r1 ^ (b m).factorization r1 *
            r2 ^ (b m).factorization r2 := Nat.mul_le_mul (Nat.mul_le_mul k9 c6) k8
        have h3 : q + 1 ≤ 2 * r2 := by omega
        have h4 : (p ^ e + 1) * (q + 1) ≤ r1 * (2 * r2) := Nat.mul_le_mul (by omega) h3
        have h5 : r1 * (2 * r2) = 2 * r1 * r2 := by ring
        have h6 : p ^ e * q < (p ^ e + 1) * (q + 1) := by nlinarith
        omega
      have q3 : Rel (b m) (p ^ e * q) := by
        have := rel_comp hp (twoP_b m) p4.1 hq.one_lt ((Nat.Prime.coprime_iff_not_dvd hq).2 z5)
        rwa [p4.2] at this
      have y2 : p ≠ q := fun h => z5 (h ▸ p4.1)
      have q6 : ∀ j, b j ≠ p ^ e * q := by
        intro j hj
        by_cases y3 : j < N
        · have := le_sumB y3
          have : q ≤ p ^ e * q := Nat.le_mul_of_pos_left q (by omega)
          omega
        · obtain ⟨z7, -⟩ := fact_ppq (e := e) hp hq y2
          have hjS : j ∈ CS p e :=
            ⟨by rw [hj]; exact Dvd.dvd.mul_right (dvd_pow_self p he0.ne') q, by rw [hj]; exact z7⟩
          have x5 := hN j hjS (by omega)
          rw [hj] at x5
          exact not_all_small (fun s hs k0 => prime_of_dvd_ppq hp hq hs k0) x5
      have := b_le m (p ^ e * q) (mul_pos (by omega) hq.pos) q3 (fun j _ => q6 j)
      omega
    obtain ⟨m, hm, hup⟩ := exists_up (N + 1 + N1' + 1 + N2)
    have := hdesc m hm
    omega
  -- each element of `U` yields a small component of the previous term avoiding `p`
  have hkey : ∀ n ∈ U, ∃ t, t.Prime ∧ t ∣ b (n - 1) ∧ ¬ p ∣ b (n - 1) ∧
      t ≤ ∑ j ∈ range N, b j ∧ (b (n - 1)).factorization t ≤ ∑ j ∈ range N, b j := by
    rintro n ⟨p5, hnN, x2⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel] at x2 ⊢
    have q3 := b_rel k
    have b1 : ¬ p ∣ b k := fun b1 => x2 ⟨b1, (rel_eq q3 hp b1 p5.1).trans p5.2⟩
    obtain ⟨t, ht, a1, htk1⟩ := rel_shared q3
    have htp : t ≠ p := fun h => b1 (h ▸ a1)
    have heq := rel_eq q3 ht a1 htk1
    have z1 : Rel (b k) (t ^ (b k).factorization t * p ^ e) :=
      rel_comp ht (twoP_b k) a1 (by omega)
        (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 b1))
    have x5 := hN (k + 1) p5 (by omega)
    obtain ⟨w, hw, hwk1, hwt, hwp⟩ : ∃ w, w.Prime ∧ w ∣ b (k + 1) ∧ w ≠ t ∧ w ≠ p := by
      by_cases h2 : 2 ≠ t ∧ 2 ≠ p
      · exact ⟨2, prime_two, x5 2 prime_two (by norm_num), h2.1, h2.2⟩
      by_cases h3 : 3 ≠ t ∧ 3 ≠ p
      · exact ⟨3, prime_three, x5 3 prime_three (by norm_num), h3.1, h3.2⟩
      refine ⟨5, by norm_num, x5 5 (by norm_num) le_rfl, ?_, ?_⟩ <;> omega
    have z9 : t ^ (b k).factorization t * p ^ e < b (k + 1) := by
      have h3 := three_comp_le (b_pos (k + 1)) ht hp hw htp (Ne.symm hwt) (Ne.symm hwp)
      rw [← heq, p5.2] at h3
      have := one_lt_pp hw (b_pos (k + 1)) hwk1
      have h0 : 0 < t ^ (b k).factorization t * p ^ e :=
        mul_pos (pow_pos ht.pos _) (pow_pos hp.pos _)
      nlinarith
    obtain ⟨j, -, hj⟩ :=
      b_min k _ (mul_pos (pow_pos ht.pos _) (pow_pos hp.pos _)) z1 z9
    obtain ⟨z7, c2⟩ := fact_pp_pp (a := (b k).factorization t) (c := e) ht hp htp
    have y3 : j < N := by
      by_contra y3
      have hjS : j ∈ CS p e :=
        ⟨by rw [hj]; exact Dvd.dvd.mul_left (dvd_pow_self p he0.ne') _, by rw [hj]; exact c2⟩
      have b9 := hN j hjS (by omega)
      rw [hj] at b9
      exact not_all_small (fun s hs k0 => prime_of_dvd_pp_pp ht hp hs k0) b9
    have hbj := le_sumB y3
    have hcomp : t ^ (b k).factorization t ≤ b j := by
      rw [hj]; exact Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    have h1 := le_pp ht (b_pos k) a1
    have h2 : (b k).factorization t < t ^ (b k).factorization t := Nat.lt_pow_self ht.one_lt
    exact ⟨t, ht, a1, b1, by omega, by omega⟩
  choose! T hT using hkey
  -- pigeonhole on the pair (component prime, exponent)
  obtain ⟨t, f, a2⟩ : ∃ t f, {n | n ∈ U ∧ T n = t ∧ (b (n - 1)).factorization t = f}.Infinite := by
    by_contra hcon
    apply hU
    refine (Set.Finite.biUnion (range (∑ j ∈ range N, b j + 1)).finite_toSet fun t _ =>
      Set.Finite.biUnion (range (∑ j ∈ range N, b j + 1)).finite_toSet fun f _ =>
        Set.not_infinite.1 (fun h => hcon ⟨t, f, h⟩)).subset ?_
    intro n k5
    obtain ⟨-, -, -, htM, hfM⟩ := hT n k5
    exact Set.mem_biUnion (Finset.mem_range.2 (by omega))
      (Set.mem_biUnion (Finset.mem_range.2 (by omega)) ⟨k5, rfl, rfl⟩)
  obtain ⟨n1, x2⟩ := a2.nonempty
  obtain ⟨ht, a1, b1, -, -⟩ := hT n1 x2.1
  rw [x2.2.1] at ht a1
  apply hc
  refine ⟨t, f, p, ht, hp, fun h => b1 (h ▸ a1), ?_⟩
  refine Set.infinite_of_injOn_mapsTo (f := fun n => n - 1) ?_ ?_ a2
  · intro x hx y hy c3
    have := hx.1.2.1
    have := hy.1.2.1
    simp only at c3
    omega
  · intro n k5
    obtain ⟨ht', htk', hpk', -, -⟩ := hT n k5.1
    rw [k5.2.1] at ht' htk'
    exact ⟨htk', k5.2.2, hpk'⟩

-- Products of three prime powers

lemma fact3 {x y z a c d : ℕ} (hx : x.Prime) (hy : y.Prime) (n2 : z.Prime) (c3 : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) :
    (x ^ a * (y ^ c * z ^ d)).factorization x = a ∧
      (x ^ a * (y ^ c * z ^ d)).factorization y = c := by
  rw [Nat.factorization_mul (pow_ne_zero _ hx.ne_zero)
      (mul_ne_zero (pow_ne_zero _ hy.ne_zero) (pow_ne_zero _ n2.ne_zero)),
    Nat.factorization_mul (pow_ne_zero _ hy.ne_zero) (pow_ne_zero _ n2.ne_zero)]
  simp [Nat.Prime.factorization_pow hx, Nat.Prime.factorization_pow hy,
    Nat.Prime.factorization_pow n2, c3, hxz, hyz, Ne.symm c3]

lemma prime_dvd3 {x y z a c d s : ℕ} (hx : x.Prime) (hy : y.Prime) (n2 : z.Prime)
    (hs : s.Prime) (h : s ∣ x ^ a * (y ^ c * z ^ d)) : s = x ∨ s = y ∨ s = z := by
  rcases (Nat.Prime.dvd_mul hs).1 h with h1 | h1
  · exact Or.inl ((prime_dvd_prime_iff_eq hs hx).1 (hs.dvd_of_dvd_pow h1))
  · rcases (Nat.Prime.dvd_mul hs).1 h1 with h2 | h2
    · exact Or.inr (Or.inl ((prime_dvd_prime_iff_eq hs hy).1 (hs.dvd_of_dvd_pow h2)))
    · exact Or.inr (Or.inr ((prime_dvd_prime_iff_eq hs n2).1 (hs.dvd_of_dvd_pow h2)))

lemma dvd3_left {x y z a c d : ℕ} (ha : 0 < a) : x ∣ x ^ a * (y ^ c * z ^ d) :=
  dvd_mul_of_dvd_left (dvd_pow_self x ha.ne') _

lemma dvd3_mid {x y z a c d : ℕ} (hc : 0 < c) : y ∣ x ^ a * (y ^ c * z ^ d) :=
  dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self y hc.ne') _) _

lemma twoP3 {x y z a c d : ℕ} (hx : x.Prime) (hy : y.Prime) (n2 : z.Prime) (c3 : x ≠ y)
    (ha : 0 < a) (hc : 0 < c) : TwoP (x ^ a * (y ^ c * z ^ d)) :=
  ⟨mul_pos (pow_pos hx.pos _) (mul_pos (pow_pos hy.pos _) (pow_pos n2.pos _)),
    x, y, hx, hy, c3, dvd3_left ha, dvd3_mid hc⟩

lemma inj3 {x y z a c : ℕ} (hx : 0 < x) (hy : 0 < y) (n2 : 2 ≤ z) :
    Function.Injective fun d : ℕ => x ^ a * (y ^ c * z ^ (d + 1)) := by
  intro d1 d2 h
  simp only at h
  have h1 := Nat.eq_of_mul_eq_mul_left (pow_pos hx _) h
  have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos hy _) h1
  have := Nat.pow_right_injective n2 h2
  omega

-- Recurring components force appearances

lemma rel_from_pp {p r e f m : ℕ} (hp : p.Prime) (hr : r.Prime) (b3 : r ≠ p) (hf : 0 < f)
    (he : 0 < e) (hm : TwoP m) (b6 : m.factorization p = e) (y9 : ¬ r ∣ m) :
    Rel (p ^ e * r ^ f) m := by
  have hpd : p ∣ p ^ e * r ^ f := dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
  have k5 : TwoP (p ^ e * r ^ f) := ⟨mul_pos (pow_pos hp.pos _) (pow_pos hr.pos _), p, r,
    hp, hr, Ne.symm b3, hpd, dvd_mul_of_dvd_right (dvd_pow_self r hf.ne') _⟩
  obtain ⟨z7, -⟩ := fact_pp_pp (a := e) (c := f) hp hr (Ne.symm b3)
  obtain ⟨q4, s1, s2, hs1, hs2, c1, hs1m, hs2m⟩ := hm
  have hy : 1 < m / p ^ m.factorization p := by
    by_cases h1p : s1 = p
    · exact one_lt_compl hp q4 hs2 (fun h => c1 (h1p.trans h.symm)) hs2m
    · exact one_lt_compl hp q4 hs1 h1p hs1m
  have z3 : Nat.Coprime (m / p ^ m.factorization p) (p ^ e * r ^ f) := by
    apply Nat.Coprime.mul_right
    · rw [← b6]; exact Nat.Coprime.pow_right _ (coprime_ordCompl hp q4.ne').symm
    · exact Nat.Coprime.pow_right _ (Nat.Coprime.coprime_dvd_left (ordCompl_dvd m p)
        ((Nat.Prime.coprime_iff_not_dvd hr).2 y9).symm)
  have h := rel_comp hp k5 hpd hy z3
  rw [z7] at h
  have hmeq : p ^ e * (m / p ^ m.factorization p) = m := by
    rw [← b6]; exact ordProj_mul_ordCompl_eq_self m p
  rwa [hmeq] at h

lemma sub1 {p e r : ℕ} (hp : p.Prime) (hr : r.Prime) (hT : (CT p e r).Infinite)
    (f : ℕ) (hf : 0 < f) : ∃ j, b j = p ^ e * r ^ f := by
  apply appears _ (mul_pos (pow_pos hp.pos _) (pow_pos hr.pos _))
  refine hT.mono fun n k5 => ?_
  obtain ⟨b5, hfe, y8⟩ := k5
  have := rel_comp hp (twoP_b n) b5 (one_lt_pow hf.ne' hr.one_lt)
    (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hr).2 y8))
  rwa [hfe] at this

lemma sub2 {p e r : ℕ} (hp : p.Prime) (hr : r.Prime) (b3 : r ≠ p) (hT : (CT p e r).Infinite)
    {m : ℕ} (hm : TwoP m) (q5 : p ∣ m) (b6 : m.factorization p = e) (y9 : ¬ r ∣ m) :
    ∃ j, b j = m := by
  have he : 0 < e := by rw [← b6]; exact hp.factorization_pos_of_dvd hm.1.ne' q5
  apply appears m hm.1
  have hinj : Function.Injective fun f : ℕ => p ^ e * r ^ (f + 1) := by
    intro x y h
    simp only at h
    have := Nat.pow_right_injective hr.two_le (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h)
    omega
  exact inf_of_vals (fun x => Rel x m) _ hinj (fun f => sub1 hp hr hT (f + 1) (by omega))
    (fun f => rel_from_pp hp hr b3 (by omega) he hm b6 y9)

/-- Every number with two distinct prime factors appears. -/
lemma surj {k : ℕ} (n3 : TwoP k) : ∃ j, b j = k := by
  obtain ⟨p, e, r, hp, hr, b3, hT⟩ := claim2
  obtain ⟨n0, z4⟩ := hT.nonempty
  have he : 0 < e := by rw [← z4.2.1]; exact hp.factorization_pos_of_dvd (b_pos n0).ne' z4.1
  have z2 := n3.1
  obtain ⟨u, hu1, hu⟩ := exists_infinite_primes (p + r + k + 1)
  obtain ⟨v, hv1, hv⟩ := exists_infinite_primes (u + 1)
  obtain ⟨w, hw1, hw⟩ := exists_infinite_primes (v + 1)
  obtain ⟨s, hs1, hs⟩ := exists_infinite_primes (w + 1)
  -- `p^e * u * v^c` appears for every `c ≥ 1`
  have step1 : ∀ c, ∃ j, b j = p ^ e * (u ^ 1 * v ^ (c + 1)) := by
    intro c
    obtain ⟨z7, -⟩ := fact3 (a := e) (c := 1) (d := c + 1) hp hu hv (by omega) (by omega)
      (by omega)
    refine sub2 hp hr b3 hT (twoP3 hp hu hv (by omega) he (by omega)) (dvd3_left he) z7
      fun hd => ?_
    rcases prime_dvd3 hp hu hv hr hd with h | h | h <;> omega
  -- hence `u` recurs as an exact component while `w` recurs as a non-divisor
  have hT2 : (CT u 1 w).Infinite := by
    refine inf_of_vals (fun x => u ∣ x ∧ x.factorization u = 1 ∧ ¬ w ∣ x) _
      (inj3 hp.pos hu.pos hv.two_le) step1 fun c => ?_
    obtain ⟨-, c2⟩ := fact3 (a := e) (c := 1) (d := c + 1) hp hu hv (by omega) (by omega)
      (by omega)
    refine ⟨dvd3_mid (by omega), c2, fun hd => ?_⟩
    rcases prime_dvd3 hp hu hv hw hd with h | h | h <;> omega
  -- `u * q^g * s^h` appears for every `h ≥ 1`, where `q^g` is a component of `k`
  have hq : k.minFac.Prime := minFac_prime (by
    obtain ⟨_, p1, _, x1, _, _, hp1k, _⟩ := n3
    intro h1; rw [h1] at hp1k; exact x1.one_lt.ne' (dvd_one.1 hp1k))
  have k4 : k.minFac ∣ k := minFac_dvd k
  have m1 : k.minFac ≤ k := minFac_le z2
  have k6 : 0 < k.factorization k.minFac := hq.factorization_pos_of_dvd z2.ne' k4
  have step3 : ∀ h, ∃ j, b j = u ^ 1 * (k.minFac ^ k.factorization k.minFac * s ^ (h + 1)) := by
    intro h
    obtain ⟨z7, -⟩ := fact3 (a := 1) (c := k.factorization k.minFac) (d := h + 1) hu hq hs
      (by omega) (by omega) (by omega)
    refine sub2 hu hw (by omega) hT2 (twoP3 hu hq hs (by omega) (by omega) k6)
      (dvd3_left (by omega)) z7 fun hd => ?_
    rcases prime_dvd3 hu hq hs hw hd with h | h | h <;> omega
  -- each of these is related to `k`
  apply appears k z2
  refine inf_of_vals (fun x => Rel x k) _ (inj3 hu.pos hq.pos hs.two_le) step3 fun h => ?_
  show Rel (u ^ 1 * (k.minFac ^ k.factorization k.minFac * s ^ (h + 1))) k
  obtain ⟨-, c2⟩ := fact3 (a := 1) (c := k.factorization k.minFac) (d := h + 1) hu hq hs
    (by omega) (by omega) (by omega)
  have k5 := twoP3 (a := 1) (c := k.factorization k.minFac) (z := s) (d := h + 1) hu hq hs
    (by omega) (by omega) k6
  obtain ⟨_, s1, s2, m8, m9, c1, m6, m7⟩ := n3
  have hy : 1 < k / k.minFac ^ k.factorization k.minFac := by
    by_cases h1q : s1 = k.minFac
    · exact one_lt_compl hq z2 m9 (fun h => c1 (h1q.trans h.symm)) m7
    · exact one_lt_compl hq z2 m8 h1q m6
  have k2 : ∀ t, t.Prime → k < t → Nat.Coprime (k / k.minFac ^ k.factorization k.minFac) t :=
    fun t ht hkt => Nat.Coprime.coprime_dvd_left (ordCompl_dvd k _)
      ((Nat.Prime.coprime_iff_not_dvd ht).2 (fun hd => by
        have := le_of_dvd z2 hd; omega)).symm
  have z3 : Nat.Coprime (k / k.minFac ^ k.factorization k.minFac)
      (u ^ 1 * (k.minFac ^ k.factorization k.minFac * s ^ (h + 1))) := by
    apply Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (k2 u hu (by omega)))
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right _ (coprime_ordCompl hq z2.ne').symm
    · exact Nat.Coprime.pow_right _ (k2 s hs (by omega))
  have q3 := rel_comp hq k5 (dvd3_mid k6) hy z3
  rw [c2, ordProj_mul_ordCompl_eq_self] at q3
  exact q3

end OMAproof

theorem OMA.solution : type_of% @OMA.S_oeis_a382655.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n k5
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp only [Set.mem_setOf_eq] at k5; omega⟩
    show 1 < OMA.S_oeis_a382655.a (k + 1) ∧ ¬ IsPrimePow (OMA.S_oeis_a382655.a (k + 1))
    rw [OMAproof.a_succ]
    exact (OMAproof.twoP_iff _).1 (OMAproof.twoP_b k)
  · intro n k5 n' hn' h
    simp only [Set.mem_setOf_eq] at k5 hn'
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', n' = k' + 1 := ⟨n' - 1, by omega⟩
    rw [OMAproof.a_succ, OMAproof.a_succ] at h
    rw [OMAproof.b_inj h]
  · intro m hm
    obtain ⟨i, hi⟩ := OMAproof.surj ((OMAproof.twoP_iff m).2 hm)
    exact ⟨i + 1, by simp, by rw [OMAproof.a_succ, hi]⟩
