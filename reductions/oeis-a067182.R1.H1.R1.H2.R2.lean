import OMAReductions.R_oeis_a067182_R1_H1_R1

-- Credit: @billylubanski
namespace OMA.R_oeis_a067182_R1_H1_R1_H2_R2

open OMA.S_oeis_a067182 Finset

/-- Carries in the first doubling. A summand is one precisely when
the residue lies in the upper half of its decimal modulus. -/
def H1 : Prop :=
  ∀ n : ℕ, 6000 ≤ n → Nat.fib n % 100 < 50 →
    1000 * (∑ i ∈ range (n+5), 2 * (Nat.fib n % 10^(i+1)) / 10^(i+1)) ≤ 113*n + 11000

/-- Carries in the next thirteen doublings, with geometrically decreasing
weights. Neither bound asks about the decimal digit sum. -/
def H2 : Prop :=
  ∀ n : ℕ, 6000 ≤ n → Nat.fib n % 100 < 50 →
    1000 * (∑ j ∈ range 13, 2^j *
      (∑ i ∈ range (n+5), 2 * ((2^(13-j) * Nat.fib n) % 10^(i+1)) / 10^(i+1))) ≤
        2^13 * (109*n + 9000)

/-- Finite prefix containing the conjectured record. -/
def H3 : Prop :=
  ∀ n : ℕ, n < 6000 → Nat.fib n % 100 < 50 → digitSum (Nat.fib n) ≤ n + 92


section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a067182.R1.lean#L9-L12 (via LTS Wiki)
private theorem peel (x : ℕ) : digitSum x = x % 10 + digitSum (x / 10) := by
  cases x with
  | zero => simp [digitSum]
  | succ x => unfold digitSum; rw [Nat.digits_add_two_add_one 8 x, List.sum_cons]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a067182.R1.lean#L14-L27 (via LTS Wiki)
private theorem suffix (q r : ℕ) :
    Nat.fib (r + 300*q) % 100 = Nat.fib r % 100 := by
  have step (n : ℕ) : Nat.fib (n+300) % 100 = Nat.fib n % 100 ∧
      Nat.fib (n+300+1) % 100 = Nat.fib (n+1) % 100 := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change Nat.fib ((n+300)+2) % 100 = Nat.fib (n+2) % 100
      rw [Nat.fib_add_two, Nat.fib_add_two (n := n), Nat.add_mod, ih.1, ih.2, ← Nat.add_mod]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, (step _).1, ih]


private lemma bounds (k x : ℕ) (hx : x < 10^k) :
    digitSum x + 9 * (∑ i ∈ range k, x/10^(i+1)) = x ∧ digitSum x ≤ 9*k := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst x
    simp [digitSum]
  | succ k ih =>
    have hy : x/10 < 10^k := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10), ← pow_succ]
      exact hx
    have hb := ih (x/10) hy
    rw [peel, sum_range_succ']
    have hshift (i : ℕ) : x/10^(i+1+1) = x/10/10^(i+1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ' 10 (i+1)]
    simp_rw [hshift, Nat.zero_add, pow_one]
    omega

private lemma twice (k x : ℕ) (hx : 2*x < 10^k) :
    2 * digitSum x = digitSum (2*x) +
      9 * (∑ i ∈ range k, 2 * (x % 10^(i+1)) / 10^(i+1)) := by
  have hd (m : ℕ) (hm : 0 < m) :
      2*x/m = 2*(x%m)/m + 2*(x/m) := by
    calc
      _ = (2*(x%m) + m*(2*(x/m))) / m := by
        congr 1
        nlinarith [Nat.mod_add_div x m]
      _ = _ := Nat.add_mul_div_left _ _ hm
  have hsum : (∑ i ∈ range k, 2*x/10^(i+1)) =
      (∑ i ∈ range k, 2*(x%10^(i+1))/10^(i+1)) +
      2*(∑ i ∈ range k, x/10^(i+1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => hd _ (by positivity)
  have h1 := (bounds k x (by omega)).1
  have h2 := (bounds k _ hx).1
  omega

private lemma iterated (k J x : ℕ) (hx : 2^J*x < 10^k) :
    2^J * digitSum x = digitSum (2^J*x) +
      9 * (∑ j ∈ range J, 2^j *
        (∑ i ∈ range k, 2 * ((2^(J-1-j)*x) % 10^(i+1)) / 10^(i+1))) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [pow_succ' 2 J, mul_assoc] at hx
    have h2 := twice k _ hx
    have h1 := ih (by omega)
    rw [Finset.sum_range_succ']
    rw [Nat.add_sub_cancel]
    have shift : (∑ j ∈ range J, 2^(j+1) *
        (∑ i ∈ range k, 2 * ((2^(J-(j+1))*x) % 10^(i+1)) / 10^(i+1))) =
        2 * (∑ j ∈ range J, 2^j *
        (∑ i ∈ range k, 2 * ((2^(J-1-j)*x) % 10^(i+1)) / 10^(i+1))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show J-(j+1) = J-1-j by omega, pow_succ' 2 j, mul_assoc]
    rw [shift, Nat.sub_zero, pow_zero, one_mul, pow_succ' 2 J, mul_assoc, mul_assoc]
    omega

private lemma fib_bound (n : ℕ) : 2^14 * Nat.fib n < 10^(n+5) := by
  have hf : ∀ m : ℕ, Nat.fib m < 10^m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ]
      cases m with
      | zero => decide
      | succ m =>
        rw [Nat.fib_add_two]
        have := Nat.fib_le_fib_succ (n := m)
        omega
  rw [pow_add, mul_comm (10^n)]
  have := hf n
  omega

end

theorem main : H1 → H2 → H3 → OMA.R_oeis_a067182_R1_H1_R1.H2 := by
  intro first later small q r _ _ _ hlow
  let n := r + 300*q
  have hp : Nat.fib n % 100 = Nat.fib r % 100 := suffix q r
  have hl : Nat.fib n % 100 < 50 := hp.trans_lt hlow
  have goal : digitSum (Nat.fib n) ≤ n + 92 := by
    by_cases hn : n < 6000
    · exact small n hn hl
    have h1 := first n (by omega) hl
    have h2 := later n (by omega) hl
    have hb := fib_bound n
    have hd := twice (n+5) (Nat.fib n) (by omega)
    have ha : 2^13 * (2*Nat.fib n) = 2^14 * Nat.fib n := by rw [← mul_assoc]; rfl
    have hi := iterated (n+5) 13 (2*Nat.fib n) (by rw [ha]; exact hb)
    have hshift (j : ℕ) (hj : j ∈ range 13) :
        2^(13-1-j) * (2*Nat.fib n) = 2^(13-j) * Nat.fib n := by
      have := mem_range.mp hj
      rw [← mul_assoc, ← pow_succ, show 13-1-j+1 = 13-j by omega]
    have hs : (∑ j ∈ range 13, 2^j *
        (∑ i ∈ range (n+5), 2 * ((2^(13-1-j)*(2*Nat.fib n)) % 10^(i+1)) / 10^(i+1))) =
        (∑ j ∈ range 13, 2^j *
        (∑ i ∈ range (n+5), 2 * ((2^(13-j)*Nat.fib n) % 10^(i+1)) / 10^(i+1))) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hshift j hj]
    rw [ha, hs] at hi
    have ht := (bounds _ _ hb).2
    omega
  rw [peel, peel (Nat.fib n / 10), Nat.div_div_eq_div_mul] at goal
  have units := congrArg (fun x : ℕ => x % 10) hp
  change Nat.fib n % 100 % 10 = Nat.fib r % 100 % 10 at units
  simp only [Nat.mod_mod_of_dvd _ (show 10 ∣ 100 by decide)] at units
  have tens := congrArg (fun x : ℕ => x / 10) hp
  change Nat.fib n % (10*10) / 10 = Nat.fib r % 100 / 10 at tens
  rw [Nat.mod_mul_right_div_self] at tens
  change Nat.fib n % 10 + (Nat.fib n / 10 % 10 + digitSum (Nat.fib n / 100)) ≤ n+92 at goal
  change digitSum (Nat.fib n / 100) + Nat.fib r % 10 + Nat.fib r % 100 / 10 ≤ n+92
  omega


end OMA.R_oeis_a067182_R1_H1_R1_H2_R2
