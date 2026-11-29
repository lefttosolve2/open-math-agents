import OMAReductions.R_mo_315770_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Proof of step mo-315770.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 (MathOverflow 315770): n = 2 p q r s with odd primes p < q < r < s.
-- The divisor sum is F p q r s (32 explicit terms), antitone in each variable, 0 < F < 3.
-- p >= 37: F <= F 37 39 41 43 < 1. For each prime p <= 31: q past an explicit bound puts F strictly between two
-- consecutive integers; for each smaller prime q the same holds for r past an explicit R0; and for each odd r in
-- (q, R0) a kernel computation (decide +kernel on fractions in ℕ) finds t with F(t) > T > F(t+1), or T <= A3 < F, or
-- F(r+2) < T, for T = 1 and T = 2. The candidate t is floor(c / (T - A3)), c = sigma(2pqr)/(2pqr): since
-- c/(s+1) < F - A3 < c/s it is the only place where F can meet T. 66 prefixes (p, q), 6228 values of r.

namespace OMA315770E4

def A1 (p : ℕ) : ℚ :=
  1 / (1 + 1) + 1 / ((p : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (p : ℚ) + 1)

def A2 (p q : ℕ) : ℚ :=
  1 / (1 + 1) + 1 / ((q : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) + 1)

def A3 (p q r : ℕ) : ℚ :=
  1 / (1 + 1) + 1 / ((r : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (r : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) * (r : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (p : ℚ) * (r : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) * (r : ℚ) + 1)

def F (p q r s : ℕ) : ℚ :=
  1 / (1 + 1) + 1 / ((s : ℚ) + 1) + 1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) + 1) + 1 / ((q : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) + 1) + 1 / ((p : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / (2 + 1) + 1 / (2 * (s : ℚ) + 1) + 1 / (2 * (r : ℚ) + 1) + 1 / (2 * (r : ℚ) * (s : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) * (s : ℚ) + 1) + 1 / (2 * (q : ℚ) * (r : ℚ) + 1) + 1 / (2 * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / (2 * (p : ℚ) + 1) + 1 / (2 * (p : ℚ) * (s : ℚ) + 1) + 1 / (2 * (p : ℚ) * (r : ℚ) + 1) + 1 / (2 * (p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1)

def L3 (p q r : ℕ) : List ℕ :=
  [1 + 1, r + 1, q + 1, q * r + 1, p + 1, p * r + 1, p * q + 1, p * q * r + 1, 2 + 1, 2 * r + 1, 2 * q + 1, 2 * q * r + 1, 2 * p + 1, 2 * p * r + 1, 2 * p * q + 1, 2 * p * q * r + 1]

def L4 (p q r s : ℕ) : List ℕ :=
  [1 + 1, s + 1, r + 1, r * s + 1, q + 1, q * s + 1, q * r + 1, q * r * s + 1, p + 1, p * s + 1, p * r + 1, p * r * s + 1, p * q + 1, p * q * s + 1, p * q * r + 1, p * q * r * s + 1, 2 + 1, 2 * s + 1, 2 * r + 1, 2 * r * s + 1, 2 * q + 1, 2 * q * s + 1, 2 * q * r + 1, 2 * q * r * s + 1, 2 * p + 1, 2 * p * s + 1, 2 * p * r + 1, 2 * p * r * s + 1, 2 * p * q + 1, 2 * p * q * s + 1, 2 * p * q * r + 1, 2 * p * q * r * s + 1]

/-- Sum of unit fractions `1 / x` over a list of naturals, as an unnormalised pair (numerator, denominator). -/
def fr (l : List ℕ) : ℕ × ℕ := l.foldr (fun x a => (a.1 * x + a.2, a.2 * x)) (0, 1)

/-- `F p q r s < T`, decided in ℕ. -/
def ltF (p q r s T : ℕ) : Bool := decide ((fr (L4 p q r s)).1 < T * (fr (L4 p q r s)).2)

/-- `T < F p q r s`, decided in ℕ. -/
def gtF (p q r s T : ℕ) : Bool := decide (T * (fr (L4 p q r s)).2 < (fr (L4 p q r s)).1)

/-- `T ≤ A3 p q r`, decided in ℕ. -/
def geA (p q r T : ℕ) : Bool := decide (T * (fr (L3 p q r)).2 ≤ (fr (L3 p q r)).1)

/-- Candidate for the only `s` with `F p q r s = T`: `⌊c / (T - A3)⌋`, `c = 3 (p+1)(q+1)(r+1) / (2 p q r)`. -/
def t0 (p q r T : ℕ) : ℕ :=
  (3 * (p + 1) * (q + 1) * (r + 1) * (fr (L3 p q r)).2) /
    (2 * p * q * r * (T * (fr (L3 p q r)).2 - (fr (L3 p q r)).1))

/-- `F p q r s ≠ T` for every `s ≥ r + 2`: either `T ≤ A3 < F`, or `F ≤ F(r+2) < T`, or a one-step threshold `t`. -/
def chk (p q r T : ℕ) : Bool :=
  geA p q r T || ltF p q r (r + 2) T ||
    [t0 p q r T - 1, t0 p q r T, t0 p q r T + 1].any
      (fun t => decide (r < t) && gtF p q r t T && ltF p q r (t + 1) T)

def tri (p q r : ℕ) : Bool := chk p q r 1 && chk p q r 2

/-- Not an integer. -/
def NI (x : ℚ) : Prop := ∀ z : ℤ, x ≠ z

-- Fractions in ℕ and the soundness of the kernel check.

theorem fr_cons (x : ℕ) (l : List ℕ) :
    fr (x :: l) = ((fr l).1 * x + (fr l).2, (fr l).2 * x) := rfl

theorem fr_spec (l : List ℕ) (h : ∀ x ∈ l, 0 < x) :
    0 < (fr l).2 ∧ (((fr l).1 : ℚ) / ((fr l).2 : ℚ)) = (l.map (fun x => 1 / (x : ℚ))).sum := by
  induction l with
  | nil => simp [fr]
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hx : 0 < x := h x List.mem_cons_self
    rw [fr_cons]
    refine ⟨Nat.mul_pos h1 hx, ?_⟩
    rw [show List.map (fun x => 1 / (x : ℚ)) ((x :: l : List ℕ) : List ℚ) =
      1 / (x : ℚ) :: List.map (fun x => 1 / (x : ℚ)) (l : List ℚ) from rfl, List.sum_cons, ← h2]
    have h1' : (0 : ℚ) < (fr l).2 := by exact_mod_cast h1
    have hx' : (0 : ℚ) < x := by exact_mod_cast hx
    push_cast
    field_simp
    ring

theorem map_coe (l : List ℕ) :
    List.map (fun x => 1 / (x : ℚ)) (l : List ℚ) = l.map (fun x : ℕ => 1 / (x : ℚ)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [show List.map (fun x => 1 / (x : ℚ)) ((x :: l : List ℕ) : List ℚ) =
      1 / (x : ℚ) :: List.map (fun x => 1 / (x : ℚ)) (l : List ℚ) from rfl, ih, List.map_cons]

theorem F_eq (p q r s : ℕ) : F p q r s = ((L4 p q r s).map (fun x : ℕ => 1 / (x : ℚ))).sum := by
  simp only [F, L4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem A3_eq (p q r : ℕ) : A3 p q r = ((L3 p q r).map (fun x : ℕ => 1 / (x : ℚ))).sum := by
  simp only [A3, L3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem L4_pos (p q r s : ℕ) : ∀ x ∈ L4 p q r s, 0 < x := by
  simp [L4]

theorem L3_pos (p q r : ℕ) : ∀ x ∈ L3 p q r, 0 < x := by
  simp [L3]

theorem F_anti {p q r s p' q' r' s' : ℕ} (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') (hs : s ≤ s') :
    F p' q' r' s' ≤ F p q r s := by
  have hp' : (p : ℚ) ≤ p' := by exact_mod_cast hp
  have hq' : (q : ℚ) ≤ q' := by exact_mod_cast hq
  have hr' : (r : ℚ) ≤ r' := by exact_mod_cast hr
  have hs' : (s : ℚ) ≤ s' := by exact_mod_cast hs
  unfold F
  gcongr

theorem A3_lt_F (p q r s : ℕ) : A3 p q r < F p q r s := by
  have key : F p q r s - A3 p q r = 1 / ((s : ℚ) + 1) + 1 / ((r : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / (2 * (s : ℚ) + 1) + 1 / (2 * (r : ℚ) * (s : ℚ) + 1) + 1 / (2 * (q : ℚ) * (s : ℚ) + 1) + 1 / (2 * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / (2 * (p : ℚ) * (s : ℚ) + 1) + 1 / (2 * (p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1) := by
    unfold F A3
    ring
  have : 0 < 1 / ((s : ℚ) + 1) + 1 / ((r : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (s : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / (2 * (s : ℚ) + 1) + 1 / (2 * (r : ℚ) * (s : ℚ) + 1) + 1 / (2 * (q : ℚ) * (s : ℚ) + 1) + 1 / (2 * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / (2 * (p : ℚ) * (s : ℚ) + 1) + 1 / (2 * (p : ℚ) * (r : ℚ) * (s : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) * (s : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) * (r : ℚ) * (s : ℚ) + 1) := by positivity
  linarith

theorem ltF_spec (p q r s T : ℕ) (h : ltF p q r s T = true) : F p q r s < T := by
  unfold ltF at h
  rw [decide_eq_true_eq] at h
  obtain ⟨hD, hE⟩ := fr_spec _ (L4_pos p q r s)
  rw [F_eq, ← map_coe, ← hE, div_lt_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast h

theorem gtF_spec (p q r s T : ℕ) (h : gtF p q r s T = true) : (T : ℚ) < F p q r s := by
  unfold gtF at h
  rw [decide_eq_true_eq] at h
  obtain ⟨hD, hE⟩ := fr_spec _ (L4_pos p q r s)
  rw [F_eq, ← map_coe, ← hE, lt_div_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast h

theorem geA_spec (p q r T : ℕ) (h : geA p q r T = true) : (T : ℚ) ≤ A3 p q r := by
  unfold geA at h
  rw [decide_eq_true_eq] at h
  obtain ⟨hD, hE⟩ := fr_spec _ (L3_pos p q r)
  rw [A3_eq, ← map_coe, ← hE, le_div_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast h

theorem thr_ne (p q r T t : ℕ) (hg : gtF p q r t T = true) (hl : ltF p q r (t + 1) T = true)
    (s : ℕ) : F p q r s ≠ T := by
  have h1 := gtF_spec p q r t T hg
  have h2 := ltF_spec p q r (t + 1) T hl
  rcases le_or_gt s t with h | h
  · have := F_anti (p := p) (q := q) (r := r) le_rfl le_rfl le_rfl h
    intro he
    linarith
  · have := F_anti (p := p) (q := q) (r := r) le_rfl le_rfl le_rfl (Nat.succ_le_of_lt h)
    intro he
    linarith

theorem chk_sound (p q r T : ℕ) (h : chk p q r T = true) (s : ℕ) (hs : r + 2 ≤ s) :
    F p q r s ≠ T := by
  unfold chk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_cons, List.any_nil, Bool.or_false,
    decide_eq_true_eq] at h
  rcases h with (h | h) | h | h | h
  · have h1 := geA_spec p q r T h
    have h2 := A3_lt_F p q r s
    intro he
    linarith
  · have h1 := ltF_spec p q r (r + 2) T h
    have h2 := F_anti (p := p) (q := q) (r := r) le_rfl le_rfl le_rfl hs
    intro he
    linarith
  · exact thr_ne p q r T _ h.1.2 h.2 s
  · exact thr_ne p q r T _ h.1.2 h.2 s
  · exact thr_ne p q r T _ h.1.2 h.2 s

-- The divisor sum, size bounds and the two uniform-bound lemmas.

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (p q r s : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (tp : 2 < p) (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    ∑ d ∈ ((2 * p * q * r * s : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = F p q r s := by
  have h1p := hp.one_lt
  have h1q := hq.one_lt
  have h1r := hr.one_lt
  have h1s := hs.one_lt
  have c2p : (2 : ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  have c2q : (2 : ℕ).Coprime q := (Nat.coprime_primes Nat.prime_two hq).2 (by omega)
  have c2r : (2 : ℕ).Coprime r := (Nat.coprime_primes Nat.prime_two hr).2 (by omega)
  have c2s : (2 : ℕ).Coprime s := (Nat.coprime_primes Nat.prime_two hs).2 (by omega)
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).2 (by omega)
  have cpr : p.Coprime r := (Nat.coprime_primes hp hr).2 (by omega)
  have cps : p.Coprime s := (Nat.coprime_primes hp hs).2 (by omega)
  have cqr : q.Coprime r := (Nat.coprime_primes hq hr).2 (by omega)
  have cqs : q.Coprime s := (Nat.coprime_primes hq hs).2 (by omega)
  have crs : r.Coprime s := (Nat.coprime_primes hr hs).2 (by omega)
  rw [sum_div_mul (((c2s.mul_left cps).mul_left cqs).mul_left crs), sum_div_mul ((c2r.mul_left cpr).mul_left cqr),
    sum_div_mul (c2q.mul_left cpq), sum_div_mul c2p]
  rw [Nat.prime_two.divisors, hp.divisors, hq.divisors, hr.divisors, hs.divisors]
  simp only [Finset.sum_pair (show (1 : ℕ) ≠ 2 by omega), Finset.sum_pair (show (1 : ℕ) ≠ p by omega),
    Finset.sum_pair (show (1 : ℕ) ≠ q by omega), Finset.sum_pair (show (1 : ℕ) ≠ r by omega),
    Finset.sum_pair (show (1 : ℕ) ≠ s by omega)]
  unfold F
  push_cast
  ring

theorem A1_lt_A2 (p q : ℕ) : A1 p < A2 p q := by
  have hpos : (0 : ℚ) < 1 / ((q : ℚ) + 1) + 1 / ((p : ℚ) * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) + 1)
      + 1 / (2 * (p : ℚ) * (q : ℚ) + 1) := by positivity
  unfold A1 A2
  linarith

theorem A2_lt_A3 (p q r : ℕ) : A2 p q < A3 p q r := by
  have hpos : (0 : ℚ) < 1 / ((r : ℚ) + 1) + 1 / ((q : ℚ) * (r : ℚ) + 1) + 1 / ((p : ℚ) * (r : ℚ) + 1)
      + 1 / ((p : ℚ) * (q : ℚ) * (r : ℚ) + 1) + 1 / (2 * (r : ℚ) + 1) + 1 / (2 * (q : ℚ) * (r : ℚ) + 1)
      + 1 / (2 * (p : ℚ) * (r : ℚ) + 1) + 1 / (2 * (p : ℚ) * (q : ℚ) * (r : ℚ) + 1) := by positivity
  unfold A2 A3
  linarith

theorem A2_lt_F (p q r s : ℕ) : A2 p q < F p q r s :=
  lt_trans (A2_lt_A3 p q r) (A3_lt_F p q r s)

theorem A1_lt_F (p q r s : ℕ) : A1 p < F p q r s :=
  lt_trans (A1_lt_A2 p q) (A2_lt_F p q r s)

theorem F_pos (p q r s : ℕ) : 0 < F p q r s := by
  have h : (0 : ℚ) < A1 p := by unfold A1; positivity
  exact lt_trans h (A1_lt_F p q r s)

/-- Global upper bound, for odd `3 ≤ p < q < r < s`. -/
theorem F_lt_three (p q r s : ℕ) (hp : 3 ≤ p) (hq : p + 2 ≤ q) (hr : q + 2 ≤ r) (hs : r + 2 ≤ s) :
    F p q r s < 3 := by
  have h1 : F p q r s ≤ F 3 5 7 9 := F_anti hp (by omega) (by omega) (by omega)
  have h2 : F 3 5 7 9 < 3 := by norm_num [F]
  linarith

/-- Strictly between two consecutive integers. -/
theorem NI_of_between (x : ℚ) (T : ℕ) (h1 : (T : ℚ) - 1 < x) (h2 : x < T) : NI x := by
  intro z hz
  rw [hz] at h1 h2
  have a : ((T : ℤ) : ℚ) - 1 < (z : ℚ) := by simpa using h1
  have b : (z : ℚ) < ((T : ℤ) : ℚ) := by simpa using h2
  have a' : (T : ℤ) - 1 < z := by exact_mod_cast a
  have b' : z < (T : ℤ) := by exact_mod_cast b
  omega

/-- `q ≥ Q0`: one uniform bound. -/
theorem qlev (p Q0 T : ℕ) (hlo : (T : ℚ) - 1 ≤ A1 p) (hhi : F p Q0 (Q0 + 2) (Q0 + 4) < T)
    (q r s : ℕ) (hq : Q0 ≤ q) (hr : q + 2 ≤ r) (hs : r + 2 ≤ s) : NI (F p q r s) := by
  have h1 := A1_lt_F p q r s
  have h2 : F p q r s ≤ F p Q0 (Q0 + 2) (Q0 + 4) := F_anti (le_refl p) hq (by omega) (by omega)
  exact NI_of_between _ T (by linarith) (by linarith)

/-- A prefix `(p, q)`: `r ≥ R0` by one uniform bound, odd `r` in `(q, R0)` by the kernel-checked list. -/
theorem pref (p q R0 n T : ℕ) (hp : 3 ≤ p) (hq : p + 2 ≤ q) (hlo : (T : ℚ) - 1 ≤ A2 p q)
    (hhi : F p q R0 (R0 + 2) < T)
    (hn : q + 2 + 2 * n = R0) (hc : (List.range' (q + 2) n 2).all (tri p q) = true)
    (r s : ℕ) (hq2 : q % 2 = 1) (hr2 : r % 2 = 1) (hr : q < r) (hs : r + 2 ≤ s) : NI (F p q r s) := by
  by_cases hR : R0 ≤ r
  · have h1 := A2_lt_F p q r s
    have h2 : F p q r s ≤ F p q R0 (R0 + 2) := F_anti (le_refl p) (le_refl q) hR (by omega)
    exact NI_of_between _ T (by linarith) (by linarith)
  · have hmem : r ∈ List.range' (q + 2) n 2 :=
      List.mem_range'.2 ⟨(r - q - 2) / 2, by omega, by omega⟩
    have ht : tri p q r = true := List.all_eq_true.1 hc r hmem
    unfold tri at ht
    rw [Bool.and_eq_true] at ht
    have e1 : F p q r s ≠ 1 := by simpa using chk_sound p q r 1 ht.1 s hs
    have e2 : F p q r s ≠ 2 := by simpa using chk_sound p q r 2 ht.2 s hs
    have hpos := F_pos p q r s
    have hlt := F_lt_three p q r s hp hq (by omega) hs
    intro z hz
    rw [hz] at hpos hlt
    have a : (0 : ℤ) < z := by exact_mod_cast hpos
    have b : z < 3 := by exact_mod_cast hlt
    have hz2 : z = 1 ∨ z = 2 := by omega
    rcases hz2 with rfl | rfl
    · exact e1 (by simpa using hz)
    · exact e2 (by simpa using hz)

set_option maxHeartbeats 2000000 in
theorem c3_5 (r s : ℕ) (r2 : r % 2 = 1) (hr : 5 < r) (hs : r + 2 ≤ s) : NI (F 3 5 r s) :=
  pref 3 5 11 2 2 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_13 (r s : ℕ) (r2 : r % 2 = 1) (hr : 13 < r) (hs : r + 2 ≤ s) : NI (F 11 13 r s) :=
  pref 11 13 15 0 2 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_17 (r s : ℕ) (r2 : r % 2 = 1) (hr : 17 < r) (hs : r + 2 ≤ s) : NI (F 11 17 r s) :=
  pref 11 17 19 0 2 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_19 (r s : ℕ) (r2 : r % 2 = 1) (hr : 19 < r) (hs : r + 2 ≤ s) : NI (F 11 19 r s) :=
  pref 11 19 21 0 2 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_23 (r s : ℕ) (r2 : r % 2 = 1) (hr : 23 < r) (hs : r + 2 ≤ s) : NI (F 11 23 r s) :=
  pref 11 23 25 0 2 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_29 (r s : ℕ) (r2 : r % 2 = 1) (hr : 29 < r) (hs : r + 2 ≤ s) : NI (F 11 29 r s) :=
  pref 11 29 31 0 2 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_31 (r s : ℕ) (r2 : r % 2 = 1) (hr : 31 < r) (hs : r + 2 ≤ s) : NI (F 11 31 r s) :=
  pref 11 31 33 0 2 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_37 (r s : ℕ) (r2 : r % 2 = 1) (hr : 37 < r) (hs : r + 2 ≤ s) : NI (F 11 37 r s) :=
  pref 11 37 39 0 2 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_41 (r s : ℕ) (r2 : r % 2 = 1) (hr : 41 < r) (hs : r + 2 ≤ s) : NI (F 11 41 r s) :=
  pref 11 41 4947 2452 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_43 (r s : ℕ) (r2 : r % 2 = 1) (hr : 43 < r) (hs : r + 2 ≤ s) : NI (F 11 43 r s) :=
  pref 11 43 1357 656 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_47 (r s : ℕ) (r2 : r % 2 = 1) (hr : 47 < r) (hs : r + 2 ≤ s) : NI (F 11 47 r s) :=
  pref 11 47 597 274 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_53 (r s : ℕ) (r2 : r % 2 = 1) (hr : 53 < r) (hs : r + 2 ≤ s) : NI (F 11 53 r s) :=
  pref 11 53 353 149 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_59 (r s : ℕ) (r2 : r % 2 = 1) (hr : 59 < r) (hs : r + 2 ≤ s) : NI (F 11 59 r s) :=
  pref 11 59 267 103 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_61 (r s : ℕ) (r2 : r % 2 = 1) (hr : 61 < r) (hs : r + 2 ≤ s) : NI (F 11 61 r s) :=
  pref 11 61 249 93 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_67 (r s : ℕ) (r2 : r % 2 = 1) (hr : 67 < r) (hs : r + 2 ≤ s) : NI (F 11 67 r s) :=
  pref 11 67 211 71 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_71 (r s : ℕ) (r2 : r % 2 = 1) (hr : 71 < r) (hs : r + 2 ≤ s) : NI (F 11 71 r s) :=
  pref 11 71 195 61 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_73 (r s : ℕ) (r2 : r % 2 = 1) (hr : 73 < r) (hs : r + 2 ≤ s) : NI (F 11 73 r s) :=
  pref 11 73 187 56 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_79 (r s : ℕ) (r2 : r % 2 = 1) (hr : 79 < r) (hs : r + 2 ≤ s) : NI (F 11 79 r s) :=
  pref 11 79 171 45 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_83 (r s : ℕ) (r2 : r % 2 = 1) (hr : 83 < r) (hs : r + 2 ≤ s) : NI (F 11 83 r s) :=
  pref 11 83 163 39 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_89 (r s : ℕ) (r2 : r % 2 = 1) (hr : 89 < r) (hs : r + 2 ≤ s) : NI (F 11 89 r s) :=
  pref 11 89 153 31 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_97 (r s : ℕ) (r2 : r % 2 = 1) (hr : 97 < r) (hs : r + 2 ≤ s) : NI (F 11 97 r s) :=
  pref 11 97 143 22 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_101 (r s : ℕ) (r2 : r % 2 = 1) (hr : 101 < r) (hs : r + 2 ≤ s) : NI (F 11 101 r s) :=
  pref 11 101 139 18 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_103 (r s : ℕ) (r2 : r % 2 = 1) (hr : 103 < r) (hs : r + 2 ≤ s) : NI (F 11 103 r s) :=
  pref 11 103 137 16 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_107 (r s : ℕ) (r2 : r % 2 = 1) (hr : 107 < r) (hs : r + 2 ≤ s) : NI (F 11 107 r s) :=
  pref 11 107 133 12 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_109 (r s : ℕ) (r2 : r % 2 = 1) (hr : 109 < r) (hs : r + 2 ≤ s) : NI (F 11 109 r s) :=
  pref 11 109 133 11 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c11_113 (r s : ℕ) (r2 : r % 2 = 1) (hr : 113 < r) (hs : r + 2 ≤ s) : NI (F 11 113 r s) :=
  pref 11 113 129 7 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c13_17 (r s : ℕ) (r2 : r % 2 = 1) (hr : 17 < r) (hs : r + 2 ≤ s) : NI (F 13 17 r s) :=
  pref 13 17 19 0 2 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c13_19 (r s : ℕ) (r2 : r % 2 = 1) (hr : 19 < r) (hs : r + 2 ≤ s) : NI (F 13 19 r s) :=
  pref 13 19 21 0 2 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c13_23 (r s : ℕ) (r2 : r % 2 = 1) (hr : 23 < r) (hs : r + 2 ≤ s) : NI (F 13 23 r s) :=
  pref 13 23 25 0 2 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c13_29 (r s : ℕ) (r2 : r % 2 = 1) (hr : 29 < r) (hs : r + 2 ≤ s) : NI (F 13 29 r s) :=
  pref 13 29 847 408 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c13_31 (r s : ℕ) (r2 : r % 2 = 1) (hr : 31 < r) (hs : r + 2 ≤ s) : NI (F 13 31 r s) :=
  pref 13 31 453 210 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c13_37 (r s : ℕ) (r2 : r % 2 = 1) (hr : 37 < r) (hs : r + 2 ≤ s) : NI (F 13 37 r s) :=
  pref 13 37 215 88 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c13_41 (r s : ℕ) (r2 : r % 2 = 1) (hr : 41 < r) (hs : r + 2 ≤ s) : NI (F 13 41 r s) :=
  pref 13 41 169 63 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c13_43 (r s : ℕ) (r2 : r % 2 = 1) (hr : 43 < r) (hs : r + 2 ≤ s) : NI (F 13 43 r s) :=
  pref 13 43 155 55 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c13_47 (r s : ℕ) (r2 : r % 2 = 1) (hr : 47 < r) (hs : r + 2 ≤ s) : NI (F 13 47 r s) :=
  pref 13 47 135 43 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c13_53 (r s : ℕ) (r2 : r % 2 = 1) (hr : 53 < r) (hs : r + 2 ≤ s) : NI (F 13 53 r s) :=
  pref 13 53 117 31 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c13_59 (r s : ℕ) (r2 : r % 2 = 1) (hr : 59 < r) (hs : r + 2 ≤ s) : NI (F 13 59 r s) :=
  pref 13 59 105 22 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c13_61 (r s : ℕ) (r2 : r % 2 = 1) (hr : 61 < r) (hs : r + 2 ≤ s) : NI (F 13 61 r s) :=
  pref 13 61 103 20 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c13_67 (r s : ℕ) (r2 : r % 2 = 1) (hr : 67 < r) (hs : r + 2 ≤ s) : NI (F 13 67 r s) :=
  pref 13 67 95 13 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c13_71 (r s : ℕ) (r2 : r % 2 = 1) (hr : 71 < r) (hs : r + 2 ≤ s) : NI (F 13 71 r s) :=
  pref 13 71 91 9 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c13_73 (r s : ℕ) (r2 : r % 2 = 1) (hr : 73 < r) (hs : r + 2 ≤ s) : NI (F 13 73 r s) :=
  pref 13 73 89 7 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c13_79 (r s : ℕ) (r2 : r % 2 = 1) (hr : 79 < r) (hs : r + 2 ≤ s) : NI (F 13 79 r s) :=
  pref 13 79 85 2 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c17_19 (r s : ℕ) (r2 : r % 2 = 1) (hr : 19 < r) (hs : r + 2 ≤ s) : NI (F 17 19 r s) :=
  pref 17 19 1475 727 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c17_23 (r s : ℕ) (r2 : r % 2 = 1) (hr : 23 < r) (hs : r + 2 ≤ s) : NI (F 17 23 r s) :=
  pref 17 23 209 92 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c17_29 (r s : ℕ) (r2 : r % 2 = 1) (hr : 29 < r) (hs : r + 2 ≤ s) : NI (F 17 29 r s) :=
  pref 17 29 113 41 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c17_31 (r s : ℕ) (r2 : r % 2 = 1) (hr : 31 < r) (hs : r + 2 ≤ s) : NI (F 17 31 r s) :=
  pref 17 31 101 34 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c17_37 (r s : ℕ) (r2 : r % 2 = 1) (hr : 37 < r) (hs : r + 2 ≤ s) : NI (F 17 37 r s) :=
  pref 17 37 81 21 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c17_41 (r s : ℕ) (r2 : r % 2 = 1) (hr : 41 < r) (hs : r + 2 ≤ s) : NI (F 17 41 r s) :=
  pref 17 41 73 15 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c17_43 (r s : ℕ) (r2 : r % 2 = 1) (hr : 43 < r) (hs : r + 2 ≤ s) : NI (F 17 43 r s) :=
  pref 17 43 71 13 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c17_47 (r s : ℕ) (r2 : r % 2 = 1) (hr : 47 < r) (hs : r + 2 ≤ s) : NI (F 17 47 r s) :=
  pref 17 47 65 8 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c17_53 (r s : ℕ) (r2 : r % 2 = 1) (hr : 53 < r) (hs : r + 2 ≤ s) : NI (F 17 53 r s) :=
  pref 17 53 61 3 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c19_23 (r s : ℕ) (r2 : r % 2 = 1) (hr : 23 < r) (hs : r + 2 ≤ s) : NI (F 19 23 r s) :=
  pref 19 23 133 54 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c19_29 (r s : ℕ) (r2 : r % 2 = 1) (hr : 29 < r) (hs : r + 2 ≤ s) : NI (F 19 29 r s) :=
  pref 19 29 85 27 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c19_31 (r s : ℕ) (r2 : r % 2 = 1) (hr : 31 < r) (hs : r + 2 ≤ s) : NI (F 19 31 r s) :=
  pref 19 31 79 23 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c19_37 (r s : ℕ) (r2 : r % 2 = 1) (hr : 37 < r) (hs : r + 2 ≤ s) : NI (F 19 37 r s) :=
  pref 19 37 65 13 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c19_41 (r s : ℕ) (r2 : r % 2 = 1) (hr : 41 < r) (hs : r + 2 ≤ s) : NI (F 19 41 r s) :=
  pref 19 41 61 9 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c19_43 (r s : ℕ) (r2 : r % 2 = 1) (hr : 43 < r) (hs : r + 2 ≤ s) : NI (F 19 43 r s) :=
  pref 19 43 59 7 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c19_47 (r s : ℕ) (r2 : r % 2 = 1) (hr : 47 < r) (hs : r + 2 ≤ s) : NI (F 19 47 r s) :=
  pref 19 47 55 3 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c23_29 (r s : ℕ) (r2 : r % 2 = 1) (hr : 29 < r) (hs : r + 2 ≤ s) : NI (F 23 29 r s) :=
  pref 23 29 63 16 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c23_31 (r s : ℕ) (r2 : r % 2 = 1) (hr : 31 < r) (hs : r + 2 ≤ s) : NI (F 23 31 r s) :=
  pref 23 31 59 13 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c23_37 (r s : ℕ) (r2 : r % 2 = 1) (hr : 37 < r) (hs : r + 2 ≤ s) : NI (F 23 37 r s) :=
  pref 23 37 51 6 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c23_41 (r s : ℕ) (r2 : r % 2 = 1) (hr : 41 < r) (hs : r + 2 ≤ s) : NI (F 23 41 r s) :=
  pref 23 41 49 3 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c23_43 (r s : ℕ) (r2 : r % 2 = 1) (hr : 43 < r) (hs : r + 2 ≤ s) : NI (F 23 43 r s) :=
  pref 23 43 47 1 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c29_31 (r s : ℕ) (r2 : r % 2 = 1) (hr : 31 < r) (hs : r + 2 ≤ s) : NI (F 29 31 r s) :=
  pref 29 31 47 7 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c29_37 (r s : ℕ) (r2 : r % 2 = 1) (hr : 37 < r) (hs : r + 2 ≤ s) : NI (F 29 37 r s) :=
  pref 29 37 43 2 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

set_option maxHeartbeats 2000000 in
theorem c31_37 (r s : ℕ) (r2 : r % 2 = 1) (hr : 37 < r) (hs : r + 2 ≤ s) : NI (F 31 37 r s) :=
  pref 31 37 41 1 1 (by norm_num) (by norm_num) (by norm_num [A2]) (by norm_num [F])
    (by norm_num) (by decide +kernel) r s (by norm_num) r2 hr hs

theorem c3 (q r s : ℕ) (hq : q.Prime) (hq1 : 3 < q) (q2 : q % 2 = 1) (r2 : r % 2 = 1)
    (hr : q < r) (hs : r + 2 ≤ s) : NI (F 3 q r s) := by
  rcases Nat.lt_or_ge q 7 with h | h
  · have hq' : q = 5 := by
      interval_cases q <;> first | decide | exact absurd hq (by norm_num)
    rcases hq' with rfl
    · exact c3_5 r s r2 hr hs
  · exact qlev 3 7 2 (by norm_num [A1]) (by norm_num [F]) q r s h (by omega) hs

theorem c5 (q r s : ℕ) (hq : q.Prime) (hq1 : 5 < q) (q2 : q % 2 = 1) (r2 : r % 2 = 1)
    (hr : q < r) (hs : r + 2 ≤ s) : NI (F 5 q r s) := by
  rcases Nat.lt_or_ge q 7 with h | h
  · exfalso
    interval_cases q <;> exact absurd hq (by norm_num)
  · exact qlev 5 7 2 (by norm_num [A1]) (by norm_num [F]) q r s h (by omega) hs

theorem c7 (q r s : ℕ) (hq : q.Prime) (hq1 : 7 < q) (q2 : q % 2 = 1) (r2 : r % 2 = 1)
    (hr : q < r) (hs : r + 2 ≤ s) : NI (F 7 q r s) := by
  rcases Nat.lt_or_ge q 11 with h | h
  · exfalso
    interval_cases q <;> exact absurd hq (by norm_num)
  · exact qlev 7 11 2 (by norm_num [A1]) (by norm_num [F]) q r s h (by omega) hs

theorem c11 (q r s : ℕ) (hq : q.Prime) (hq1 : 11 < q) (q2 : q % 2 = 1) (r2 : r % 2 = 1)
    (hr : q < r) (hs : r + 2 ≤ s) : NI (F 11 q r s) := by
  rcases Nat.lt_or_ge q 127 with h | h
  · have hq' : q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 ∨ q = 53 ∨ q = 59 ∨ q = 61 ∨ q = 67 ∨ q = 71 ∨ q = 73 ∨ q = 79 ∨ q = 83 ∨ q = 89 ∨ q = 97 ∨ q = 101 ∨ q = 103 ∨ q = 107 ∨ q = 109 ∨ q = 113 := by
      interval_cases q <;> first | decide | exact absurd hq (by norm_num)
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c11_13 r s r2 hr hs
    · exact c11_17 r s r2 hr hs
    · exact c11_19 r s r2 hr hs
    · exact c11_23 r s r2 hr hs
    · exact c11_29 r s r2 hr hs
    · exact c11_31 r s r2 hr hs
    · exact c11_37 r s r2 hr hs
    · exact c11_41 r s r2 hr hs
    · exact c11_43 r s r2 hr hs
    · exact c11_47 r s r2 hr hs
    · exact c11_53 r s r2 hr hs
    · exact c11_59 r s r2 hr hs
    · exact c11_61 r s r2 hr hs
    · exact c11_67 r s r2 hr hs
    · exact c11_71 r s r2 hr hs
    · exact c11_73 r s r2 hr hs
    · exact c11_79 r s r2 hr hs
    · exact c11_83 r s r2 hr hs
    · exact c11_89 r s r2 hr hs
    · exact c11_97 r s r2 hr hs
    · exact c11_101 r s r2 hr hs
    · exact c11_103 r s r2 hr hs
    · exact c11_107 r s r2 hr hs
    · exact c11_109 r s r2 hr hs
    · exact c11_113 r s r2 hr hs
  · exact qlev 11 127 1 (by norm_num [A1]) (by norm_num [F]) q r s h (by omega) hs

theorem c13 (q r s : ℕ) (hq : q.Prime) (hq1 : 13 < q) (q2 : q % 2 = 1) (r2 : r % 2 = 1)
    (hr : q < r) (hs : r + 2 ≤ s) : NI (F 13 q r s) := by
  rcases Nat.lt_or_ge q 83 with h | h
  · have hq' : q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 ∨ q = 53 ∨ q = 59 ∨ q = 61 ∨ q = 67 ∨ q = 71 ∨ q = 73 ∨ q = 79 := by
      interval_cases q <;> first | decide | exact absurd hq (by norm_num)
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c13_17 r s r2 hr hs
    · exact c13_19 r s r2 hr hs
    · exact c13_23 r s r2 hr hs
    · exact c13_29 r s r2 hr hs
    · exact c13_31 r s r2 hr hs
    · exact c13_37 r s r2 hr hs
    · exact c13_41 r s r2 hr hs
    · exact c13_43 r s r2 hr hs
    · exact c13_47 r s r2 hr hs
    · exact c13_53 r s r2 hr hs
    · exact c13_59 r s r2 hr hs
    · exact c13_61 r s r2 hr hs
    · exact c13_67 r s r2 hr hs
    · exact c13_71 r s r2 hr hs
    · exact c13_73 r s r2 hr hs
    · exact c13_79 r s r2 hr hs
  · exact qlev 13 83 1 (by norm_num [A1]) (by norm_num [F]) q r s h (by omega) hs

theorem c17 (q r s : ℕ) (hq : q.Prime) (hq1 : 17 < q) (q2 : q % 2 = 1) (r2 : r % 2 = 1)
    (hr : q < r) (hs : r + 2 ≤ s) : NI (F 17 q r s) := by
  rcases Nat.lt_or_ge q 59 with h | h
  · have hq' : q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 ∨ q = 53 := by
      interval_cases q <;> first | decide | exact absurd hq (by norm_num)
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c17_19 r s r2 hr hs
    · exact c17_23 r s r2 hr hs
    · exact c17_29 r s r2 hr hs
    · exact c17_31 r s r2 hr hs
    · exact c17_37 r s r2 hr hs
    · exact c17_41 r s r2 hr hs
    · exact c17_43 r s r2 hr hs
    · exact c17_47 r s r2 hr hs
    · exact c17_53 r s r2 hr hs
  · exact qlev 17 59 1 (by norm_num [A1]) (by norm_num [F]) q r s h (by omega) hs

theorem c19 (q r s : ℕ) (hq : q.Prime) (hq1 : 19 < q) (q2 : q % 2 = 1) (r2 : r % 2 = 1)
    (hr : q < r) (hs : r + 2 ≤ s) : NI (F 19 q r s) := by
  rcases Nat.lt_or_ge q 53 with h | h
  · have hq' : q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 := by
      interval_cases q <;> first | decide | exact absurd hq (by norm_num)
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c19_23 r s r2 hr hs
    · exact c19_29 r s r2 hr hs
    · exact c19_31 r s r2 hr hs
    · exact c19_37 r s r2 hr hs
    · exact c19_41 r s r2 hr hs
    · exact c19_43 r s r2 hr hs
    · exact c19_47 r s r2 hr hs
  · exact qlev 19 53 1 (by norm_num [A1]) (by norm_num [F]) q r s h (by omega) hs

theorem c23 (q r s : ℕ) (hq : q.Prime) (hq1 : 23 < q) (q2 : q % 2 = 1) (r2 : r % 2 = 1)
    (hr : q < r) (hs : r + 2 ≤ s) : NI (F 23 q r s) := by
  rcases Nat.lt_or_ge q 47 with h | h
  · have hq' : q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 := by
      interval_cases q <;> first | decide | exact absurd hq (by norm_num)
    rcases hq' with rfl | rfl | rfl | rfl | rfl
    · exact c23_29 r s r2 hr hs
    · exact c23_31 r s r2 hr hs
    · exact c23_37 r s r2 hr hs
    · exact c23_41 r s r2 hr hs
    · exact c23_43 r s r2 hr hs
  · exact qlev 23 47 1 (by norm_num [A1]) (by norm_num [F]) q r s h (by omega) hs

theorem c29 (q r s : ℕ) (hq : q.Prime) (hq1 : 29 < q) (q2 : q % 2 = 1) (r2 : r % 2 = 1)
    (hr : q < r) (hs : r + 2 ≤ s) : NI (F 29 q r s) := by
  rcases Nat.lt_or_ge q 41 with h | h
  · have hq' : q = 31 ∨ q = 37 := by
      interval_cases q <;> first | decide | exact absurd hq (by norm_num)
    rcases hq' with rfl | rfl
    · exact c29_31 r s r2 hr hs
    · exact c29_37 r s r2 hr hs
  · exact qlev 29 41 1 (by norm_num [A1]) (by norm_num [F]) q r s h (by omega) hs

theorem c31 (q r s : ℕ) (hq : q.Prime) (hq1 : 31 < q) (q2 : q % 2 = 1) (r2 : r % 2 = 1)
    (hr : q < r) (hs : r + 2 ≤ s) : NI (F 31 q r s) := by
  rcases Nat.lt_or_ge q 41 with h | h
  · have hq' : q = 37 := by
      interval_cases q <;> first | decide | exact absurd hq (by norm_num)
    rcases hq' with rfl
    · exact c31_37 r s r2 hr hs
  · exact qlev 31 41 1 (by norm_num [A1]) (by norm_num [F]) q r s h (by omega) hs

theorem odd_of_prime {p : ℕ} (hp : p.Prime) (tp : 2 < p) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with h | h <;> omega

theorem not_int_of_two_mul_four_primes (p q r s : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (tp : 2 < p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (z : ℤ) :
    ∑ d ∈ ((2 * p * q * r * s : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  rw [sum_eq p q r s hp hq hr hs tp hpq hqr hrs]
  have p2 := odd_of_prime hp tp
  have q2 := odd_of_prime hq (by omega)
  have r2 := odd_of_prime hr (by omega)
  have s2 := odd_of_prime hs (by omega)
  have hs' : r + 2 ≤ s := by omega
  rcases Nat.lt_or_ge p 37 with h | h
  · have hp' : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 := by
      interval_cases p <;> first | decide | exact absurd hp (by norm_num)
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c3 q r s hq hpq q2 r2 hqr hs' z
    · exact c5 q r s hq hpq q2 r2 hqr hs' z
    · exact c7 q r s hq hpq q2 r2 hqr hs' z
    · exact c11 q r s hq hpq q2 r2 hqr hs' z
    · exact c13 q r s hq hpq q2 r2 hqr hs' z
    · exact c17 q r s hq hpq q2 r2 hqr hs' z
    · exact c19 q r s hq hpq q2 r2 hqr hs' z
    · exact c23 q r s hq hpq q2 r2 hqr hs' z
    · exact c29 q r s hq hpq q2 r2 hqr hs' z
    · exact c31 q r s hq hpq q2 r2 hqr hs' z
  · have h1 : F p q r s ≤ F 37 39 41 43 := F_anti h (by omega) (by omega) (by omega)
    have h2 : F 37 39 41 43 < 1 := by norm_num [F]
    exact NI_of_between _ 1 (by have := F_pos p q r s; simpa using this) (by simpa using lt_of_le_of_lt h1 h2) z

end OMA315770E4

theorem OMA.solution : OMA.R_mo_315770_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p q r s hp hq hr hs tp hpq hqr hrs z
  exact OMA315770E4.not_int_of_two_mul_four_primes p q r s hp hq hr hs tp hpq hqr hrs z
