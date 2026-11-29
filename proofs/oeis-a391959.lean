import OMAStatements.S_oeis_a391959
import Mathlib

/-!
# A391959: 3-adic valuations of `∏_{k ≤ n} k^(4k - 2n - 1)`

With `v = v_p` (here `p = 3`), `a(N) = ∑_{k ≤ N} (4k - 2N - 1) v(k)` and `B(N) = ∑_{k ≤ N} v(k)`.
The whole proof is done for a general prime `p`, from one splitting identity: if
`v(P + j) = v(j)` for `1 ≤ j < q`, then

  `a(P + q) = a(P) - 2q B(P) + a(q) + 2P B(q) + (2P + 2q - 1)(v(P + q) - v(q))`.

Since `v(n p^m + j) = v(j)` for `1 ≤ j < p^m`, taking `P = n p^m` and `q = p^m` gives the block step
`a((n+1) p^m) = a(n p^m) - 2p^m B(n p^m) + a(p^m) + 2n p^m B(p^m) + (2(n+1)p^m - 1) v(n+1)`,
and the same step for `B`. By induction this gives:
* `B(n p^m) = n B(p^m) + B(n)`, and `B(r p^m) = r B(p^m)`, `a(r p^m) = r a(p^m)` for `r < p`;
* `B(p^(m+1)) = p B(p^m) + 1` and `a(p^(m+1)) = p a(p^m) + 2p^(m+1) - 1`.

For the main rule, take `P = n p^(m+1)` and `q = k p^m` with `0 < k < p`. Then `q < p^(m+1)`, so the
correction term vanishes and `a(P + q) = a(P) + k a(p^m) - 2k p^m (n + B(n))`. Finally
`∑_{i ≤ n} v(p i) = n + B(n)`.
-/

namespace OMA.P391959

open OMA.S_oeis_a391959 Finset

/-! ### The generic development, for any prime `p` -/

section Generic

variable (p : ℕ)

/-- `vp p k = v_p(k)` as an integer. -/
def vp (k : ℕ) : ℤ := padicValNat p k

/-- `Bp p N = ∑_{k ≤ N} v_p(k)`. -/
def Bp (N : ℕ) : ℤ := ∑ k ∈ Icc 1 N, vp p k

/-- `ap p N = ∑_{k ≤ N} (4k - 2N - 1) v_p(k)`, the exponent of `p` in `∏ k^(4k-2N-1)`. -/
def ap (N : ℕ) : ℤ := ∑ k ∈ Icc 1 N, (4 * (k : ℤ) - 2 * N - 1) * vp p k

lemma padicValRat_prod [hp : Fact p.Prime] (s : Finset ℕ) (e : ℕ → ℤ) (hs : ∀ k ∈ s, k ≠ 0) :
    padicValRat p (∏ k ∈ s, (k : ℚ) ^ e k) = ∑ k ∈ s, e k * vp p k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [prod_insert hx, sum_insert hx]
    have hx0 : (x : ℚ) ≠ 0 := by exact_mod_cast hs x (mem_insert_self x s)
    have hprod : (∏ k ∈ s, (k : ℚ) ^ e k) ≠ 0 :=
      prod_ne_zero_iff.2 fun k hk =>
        zpow_ne_zero _ (by exact_mod_cast hs k (mem_insert_of_mem hk))
    rw [padicValRat.mul (zpow_ne_zero _ hx0) hprod, padicValRat.zpow, padicValRat.of_nat,
      ih fun k hk => hs k (mem_insert_of_mem hk)]
    rfl

lemma sum_split (f : ℕ → ℤ) (P : ℕ) : ∀ h : ℕ,
    ∑ k ∈ Icc 1 (P + h), f k = ∑ k ∈ Icc 1 P, f k + ∑ j ∈ Icc 1 h, f (P + j) := by
  intro h
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← add_assoc, sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega)]
    ring_nf

lemma B_succ (N : ℕ) : Bp p (N + 1) = Bp p N + vp p (N + 1) := by
  unfold Bp; rw [sum_Icc_succ_top (by omega)]

lemma vp_mul_self [hp : Fact p.Prime] (s : ℕ) (hs : s ≠ 0) : vp p (p * s) = 1 + vp p s := by
  unfold vp; rw [padicValNat.mul hp.out.ne_zero hs, padicValNat_self]; push_cast; ring

lemma vp_ndvd (x : ℕ) (h : ¬ p ∣ x) : vp p x = 0 := by
  unfold vp; rw [padicValNat.eq_zero_of_not_dvd h]; rfl

lemma vp_small (r : ℕ) (h0 : 0 < r) (hr : r < p) : vp p r = 0 :=
  vp_ndvd p r fun hd => absurd (Nat.le_of_dvd h0 hd) (by omega)

lemma vp_pow [hp : Fact p.Prime] (m : ℕ) : vp p (p ^ m) = m := by
  unfold vp; rw [padicValNat.prime_pow]

lemma vp_self [hp : Fact p.Prime] : vp p p = 1 := by
  have h := vp_pow p 1
  rw [pow_one, Nat.cast_one] at h
  exact h

lemma vp_mul_pow [hp : Fact p.Prime] (k m : ℕ) (hk : k ≠ 0) :
    vp p (k * p ^ m) = vp p k + m := by
  unfold vp
  rw [padicValNat.mul hk (pow_ne_zero _ hp.out.ne_zero), padicValNat.prime_pow]
  push_cast; ring

/-- `v_p(n p^m + j) = v_p(j)` for `1 ≤ j < p^m`. -/
lemma vp_shift [hp : Fact p.Prime] (n : ℕ) : ∀ m j : ℕ, 1 ≤ j → j < p ^ m →
    vp p (n * p ^ m + j) = vp p j := by
  intro m
  induction m with
  | zero => intro j h1 h2; simp at h2; omega
  | succ m ih =>
    intro j h1 h2
    have hp0 := hp.out.pos
    obtain ⟨s, r, hr, rfl⟩ : ∃ s r, r < p ∧ j = p * s + r :=
      ⟨j / p, j % p, Nat.mod_lt _ hp0, (Nat.div_add_mod j p).symm⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp only [add_zero] at h1 h2 ⊢
      have hs1 : s ≠ 0 := by rintro rfl; simp at h1
      have hs2 : s < p ^ m := by
        rw [pow_succ'] at h2; exact Nat.lt_of_mul_lt_mul_left h2
      rw [show n * p ^ (m + 1) + p * s = p * (n * p ^ m + s) by rw [pow_succ']; ring,
        vp_mul_self p _ (by omega), vp_mul_self p _ hs1,
        ih s (Nat.one_le_iff_ne_zero.2 hs1) hs2]
    · have hd1 : ¬ p ∣ p * s + r := fun hd =>
        absurd (Nat.le_of_dvd hr0 ((Nat.dvd_add_right (dvd_mul_right p s)).1 hd)) (by omega)
      have hd2 : ¬ p ∣ n * p ^ (m + 1) + (p * s + r) := fun hd => by
        rw [← add_assoc] at hd
        have hm : p ∣ n * p ^ (m + 1) + p * s :=
          dvd_add (Dvd.dvd.mul_left (dvd_pow_self p (by omega)) n) (dvd_mul_right p s)
        exact absurd (Nat.le_of_dvd hr0 ((Nat.dvd_add_right hm).1 hd)) (by omega)
      rw [vp_ndvd p _ hd1, vp_ndvd p _ hd2]

/-- Splitting a sum `∑_{j ≤ q} c_j v_p(P + j)` when `v_p(P + j) = v_p(j)` for `j < q`. -/
lemma corr (P q : ℕ) (c : ℕ → ℤ) (hq : 1 ≤ q)
    (hv : ∀ j, 1 ≤ j → j < q → vp p (P + j) = vp p j) :
    ∑ j ∈ Icc 1 q, c j * vp p (P + j) =
      ∑ j ∈ Icc 1 q, c j * vp p j + c q * (vp p (P + q) - vp p q) := by
  have h : ∑ j ∈ Icc 1 q, (c j * vp p (P + j) - c j * vp p j) =
      c q * (vp p (P + q) - vp p q) := by
    rw [sum_eq_single q]
    · ring
    · intro j hj hne
      simp only [mem_Icc] at hj
      rw [hv j hj.1 (lt_of_le_of_ne hj.2 hne)]; ring
    · intro hq'; exact absurd (mem_Icc.2 ⟨hq, le_rfl⟩) hq'
  rw [sum_sub_distrib] at h
  linarith

lemma B_split (P q : ℕ) (hq : 1 ≤ q) (hv : ∀ j, 1 ≤ j → j < q → vp p (P + j) = vp p j) :
    Bp p (P + q) = Bp p P + Bp p q + (vp p (P + q) - vp p q) := by
  have h := corr p P q (fun _ => 1) hq hv
  simp only [one_mul] at h
  have hs := sum_split (fun k => vp p k) P q
  unfold Bp; rw [hs, h]; ring

lemma a_split (P q : ℕ) (hq : 1 ≤ q) (hv : ∀ j, 1 ≤ j → j < q → vp p (P + j) = vp p j) :
    ap p (P + q) = ap p P - 2 * q * Bp p P + ap p q + 2 * P * Bp p q
      + (2 * P + 2 * q - 1) * (vp p (P + q) - vp p q) := by
  have h0 : ap p (P + q) =
      ∑ k ∈ Icc 1 (P + q), (4 * (k : ℤ) - 2 * ((P + q : ℕ) : ℤ) - 1) * vp p k := rfl
  have hs := sum_split (fun k => (4 * (k : ℤ) - 2 * ((P + q : ℕ) : ℤ) - 1) * vp p k) P q
  have h1 : ∑ k ∈ Icc 1 P, (4 * (k : ℤ) - 2 * ((P + q : ℕ) : ℤ) - 1) * vp p k =
      ap p P - 2 * q * Bp p P := by
    unfold ap Bp; rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    push_cast; ring
  have h2 := corr p P q (fun j => 4 * ((P + j : ℕ) : ℤ) - 2 * ((P + q : ℕ) : ℤ) - 1) hq hv
  have h3 : ∑ j ∈ Icc 1 q, (4 * ((P + j : ℕ) : ℤ) - 2 * ((P + q : ℕ) : ℤ) - 1) * vp p j =
      ap p q + 2 * P * Bp p q := by
    unfold ap Bp; rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [h0, hs, h2, h1, h3]
  push_cast; ring

lemma B_block [hp : Fact p.Prime] (n m : ℕ) :
    Bp p ((n + 1) * p ^ m) = Bp p (n * p ^ m) + Bp p (p ^ m) + vp p (n + 1) := by
  have h := B_split p (n * p ^ m) (p ^ m)
    (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)) (vp_shift p n m)
  rw [show n * p ^ m + p ^ m = (n + 1) * p ^ m by ring] at h
  rw [h, vp_mul_pow p (n + 1) m (by omega), vp_pow]; ring

lemma a_block [hp : Fact p.Prime] (n m : ℕ) :
    ap p ((n + 1) * p ^ m) = ap p (n * p ^ m) - 2 * p ^ m * Bp p (n * p ^ m) + ap p (p ^ m)
      + 2 * (n * p ^ m) * Bp p (p ^ m) + (2 * (n + 1) * p ^ m - 1) * vp p (n + 1) := by
  have h := a_split p (n * p ^ m) (p ^ m)
    (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)) (vp_shift p n m)
  rw [show n * p ^ m + p ^ m = (n + 1) * p ^ m by ring] at h
  rw [h, vp_mul_pow p (n + 1) m (by omega), vp_pow]; push_cast; ring

lemma B_small : ∀ r, r < p → Bp p r = 0 := by
  intro r
  induction r with
  | zero => intro _; simp [Bp]
  | succ r ih => intro hr; rw [B_succ, ih (by omega), vp_small p (r + 1) (by omega) hr]; ring

lemma B_mul [hp : Fact p.Prime] (n m : ℕ) : Bp p (n * p ^ m) = n * Bp p (p ^ m) + Bp p n := by
  induction n with
  | zero => simp [Bp]
  | succ n ih => rw [B_block, ih, B_succ]; push_cast; ring

lemma B_r [hp : Fact p.Prime] (r m : ℕ) (hr : r < p) : Bp p (r * p ^ m) = r * Bp p (p ^ m) := by
  rw [B_mul, B_small p r hr, add_zero]

lemma B_self [hp : Fact p.Prime] : Bp p p = 1 := by
  obtain ⟨t, ht⟩ : ∃ t, p = t + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
  have h := B_succ p t
  rw [← ht, B_small p t (by omega), vp_self] at h
  rw [h]; ring

lemma B_pow_succ [hp : Fact p.Prime] (m : ℕ) : Bp p (p ^ (m + 1)) = p * Bp p (p ^ m) + 1 := by
  rw [pow_succ', B_mul p p m, B_self]

lemma a_r' [hp : Fact p.Prime] (m : ℕ) : ∀ r, r < p → ap p (r * p ^ m) = r * ap p (p ^ m) := by
  intro r
  induction r with
  | zero => intro _; simp [ap]
  | succ r ih =>
    intro hr
    rw [a_block, ih (by omega), B_r p r m (by omega), vp_small p (r + 1) (by omega) hr]
    push_cast; ring

/-- `a(r p^m) = r a(p^m)` for `r < p`. -/
lemma a_r [hp : Fact p.Prime] (r m : ℕ) (hr : r < p) : ap p (r * p ^ m) = r * ap p (p ^ m) :=
  a_r' p m r hr

/-- `a(p^(m+1)) = p a(p^m) + 2 p^(m+1) - 1`. -/
lemma a_pow [hp : Fact p.Prime] (m : ℕ) :
    ap p (p ^ (m + 1)) = p * ap p (p ^ m) + 2 * p ^ (m + 1) - 1 := by
  obtain ⟨t, ht⟩ : ∃ t, p = t + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
  have e : p ^ (m + 1) = (t + 1) * p ^ m := by rw [pow_succ, mul_comm, ht]
  have h := a_block p t m
  rw [← e, a_r p t m (by omega), B_r p t m (by omega), ← ht, vp_self] at h
  rw [h]
  have hc : (p : ℤ) = t + 1 := by exact_mod_cast ht
  rw [hc]; ring

/-- The main rule: `a(n p^(m+1) + p^m k) = a(n p^(m+1)) + k a(p^m) - 2 k p^m (n + B(n))`. -/
lemma rule [hp : Fact p.Prime] (n m k : ℕ) (hk0 : 0 < k) (hk : k < p) :
    ap p (n * p ^ (m + 1) + p ^ m * k) =
      ap p (n * p ^ (m + 1)) + k * ap p (p ^ m) - 2 * k * p ^ m * (n + Bp p n) := by
  have hpm : 0 < p ^ m := pow_pos hp.out.pos m
  have hh1 : 1 ≤ p ^ m * k :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (by omega))
  have hhlt : p ^ m * k < p ^ (m + 1) := by rw [pow_succ]; nlinarith
  have hs := a_split p (n * p ^ (m + 1)) (p ^ m * k) hh1
    (fun j h1 h2 => vp_shift p n (m + 1) j h1 (by omega))
  rw [vp_shift p n (m + 1) _ hh1 hhlt, sub_self, mul_zero, add_zero] at hs
  rw [hs, mul_comm (p ^ m) k, a_r p k m hk, B_r p k m hk, B_mul p n (m + 1), B_pow_succ p m]
  push_cast
  ring

/-- `∑_{i ≤ n} v_p(p i) = n + B(n)`. -/
lemma sum_vp_mul [hp : Fact p.Prime] (n : ℕ) :
    ∑ i ∈ Icc 1 n, ((padicValNat p (p * i) : ℕ) : ℤ) = n + Bp p n := by
  unfold Bp
  rw [show (n : ℤ) = ∑ _i ∈ Icc 1 n, (1 : ℤ) by simp, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_Icc] at hi
  exact vp_mul_self p i (by omega)

end Generic

lemma a_link (n : ℕ) : a n = ap 3 n := by
  unfold a A391956 ap
  exact padicValRat_prod 3 (Icc 1 n) (fun k => 4 * (k : ℤ) - 2 * n - 1)
    (fun k hk => by simp at hk; omega)

lemma sum_aux (n : ℕ) : ∑ i ∈ Icc 1 n, (A051064 i : ℤ) = n + Bp 3 n := sum_vp_mul 3 n

theorem main' :
    a 1 = 0 ∧
    (∀ n : ℕ, 1 ≤ n → a (3 ^ n) = 3 * a (3 ^ (n - 1)) + 2 * 3 ^ n - 1) ∧
    (∀ n m k : ℕ, 1 ≤ m → 0 < k → k < 3 →
      a (n * 3 ^ m + 3 ^ (m - 1) * k) =
        a (n * 3 ^ m) + k * a (3 ^ (m - 1)) -
          2 * k * 3 ^ (m - 1) * ∑ i ∈ Finset.Icc 1 n, (A051064 i : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [a_link]; simp [ap, vp]
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, a_link]
    rw [a_pow 3 k]
    push_cast
    try ring
  · intro n m k hm hk0 hk
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, a_link]
    rw [rule 3 n m k hk0 hk, sum_aux]
    push_cast
    try ring

end OMA.P391959

theorem OMA.solution : type_of% @OMA.S_oeis_a391959.main := OMA.P391959.main'
