import OMAStatements.S_oeis_a229500

/-!
Except for ordinary twin primes, precisely one member of a Fermi–Dirac
pair is prime. If the lower member is composite, its base must be three.
The exponent exclusions in the second part are certified by periodic
modular squaring, without forming the large prime candidates.
-/

namespace OMA.R_oeis_a229500_R1

open OMA.S_oeis_a229500

private def Low (k : ℕ) : ℕ := 3 ^ 2 ^ k

private def High : Set ℕ := {n | 5 ≤ n ∧ n.Prime ∧
  ∃ q k : ℕ, q.Prime ∧ 0 < k ∧ n + 2 = q ^ 2 ^ k}

private theorem pow_square (q : ℕ) {k : ℕ} (hk : 0 < k) :
    q ^ (2 ^ k) = (q ^ (2 ^ (k - 1))) ^ 2 := by
  nth_rw 1 [show k = (k - 1) + 1 by omega]
  rw [pow_succ (2 : ℕ), pow_mul]

private theorem exp_ge_two {k : ℕ} (hk : 0 < k) : 2 ≤ (2 : ℕ) ^ k := by
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega)

private theorem exponent_pos {n : ℕ} (hn : ¬ n.Prime) {q k : ℕ}
    (hq : q.Prime) (he : n = q ^ (2 ^ k)) : 0 < k := by
  by_contra! h
  have hk : k = 0 := by omega
  exact hn (by simpa [he, hk] using hq)

private theorem square_mod_four (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have h := Nat.pow_mod x 2 4
  have hb := Nat.mod_lt x (by decide : 0 < 4)
  generalize he : x % 4 = r at h hb
  interval_cases r <;> norm_num at h <;> omega

private theorem square_mod_three {x : ℕ} (hx : ¬ 3 ∣ x) : x ^ 2 % 3 = 1 := by
  have hz : x % 3 ≠ 0 := fun h => hx (Nat.dvd_of_mod_eq_zero h)
  have h := Nat.pow_mod x 2 3
  have hb := Nat.mod_lt x (by decide : 0 < 3)
  generalize he : x % 3 = r at h hb hz
  interval_cases r <;> norm_num at h <;> omega

private theorem composite_lower {n : ℕ} (h₅ : 5 ≤ n) (hfd : IsFDPrime n)
    (hn : ¬ n.Prime) (hp : (n + 2).Prime) : ∃ k, 0 < k ∧ n = Low k := by
  obtain ⟨q, k, hq, he⟩ := hfd
  have hk := exponent_pos hn hq he
  have hq3 : q = 3 := by
    by_contra hne
    have hqd : ¬ 3 ∣ q := fun hd => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm
    have hrd : ¬ 3 ∣ q ^ (2 ^ (k - 1)) := fun hd => hqd (Nat.prime_three.dvd_of_dvd_pow hd)
    have hmod : n % 3 = 1 := by rw [he, pow_square q hk]; exact square_mod_three hrd
    have hd : 3 ∣ n + 2 := by omega
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  exact ⟨k, hk, by simpa [Low, hq3] using he⟩

private theorem classify {n : ℕ} (hn : InSeq n) :
    n ∈ High ∨ n ∈ Low '' {k : ℕ | (Low k + 2).Prime} := by
  obtain ⟨h₅, hl, hu, hnt⟩ := hn
  by_cases hp : n.Prime
  · obtain ⟨q, k, hq, he⟩ := hu
    have hk := exponent_pos (fun h => hnt ⟨hp, h⟩) hq he
    exact Or.inl ⟨h₅, hp, q, k, hq, hk, he⟩
  · have hpu : (n + 2).Prime := by
      by_contra hnu
      obtain ⟨p, j, hp', hl'⟩ := hl
      obtain ⟨q, k, hq', hu'⟩ := hu
      have hj := exponent_pos hp hp' hl'
      have hk := exponent_pos hnu hq' hu'
      have hml : n % 4 = 0 ∨ n % 4 = 1 := by
        rw [hl', pow_square p hj]
        exact square_mod_four _
      have hmu : (n + 2) % 4 = 0 ∨ (n + 2) % 4 = 1 := by
        rw [hu', pow_square q hk]
        exact square_mod_four _
      omega
    obtain ⟨k, _, hk⟩ := composite_lower h₅ hl hp hpu
    exact Or.inr ⟨k, by simpa [← hk] using hpu, hk.symm⟩

private theorem high_subset : High ⊆ {n : ℕ | InSeq n} := by
  rintro n ⟨h₅, hp, q, k, hq, hk, he⟩
  exact ⟨h₅, ⟨n, 0, hp, by simp⟩, ⟨q, k, hq, he⟩,
    fun h => Nat.Prime.not_prime_pow (exp_ge_two hk) (he ▸ h.2)⟩

private def orbit (d : ℕ) : ℕ → ℕ
  | 0 => 3 % d
  | n + 1 => orbit d n ^ 2 % d

private theorem orbit_eq (d k : ℕ) : orbit d k = Low k % d := by
  induction k with
  | zero => simp [orbit, Low]
  | succ k ih =>
    rw [orbit, ih]
    unfold Low
    rw [pow_succ (2 : ℕ), pow_mul]
    exact (Nat.pow_mod (3 ^ (2 ^ k)) 2 d).symm

private theorem orbit_shift {d s t : ℕ} (h : orbit d (s + t) = orbit d s) (j : ℕ) :
    orbit d (s + t + j) = orbit d (s + j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    change orbit d (s + t + j) ^ 2 % d = orbit d (s + j) ^ 2 % d
    rw [ih]

private theorem orbit_repeat {d s t : ℕ} (h : orbit d (s + t) = orbit d s) (j : ℕ) :
    orbit d (s + t * j) = orbit d s := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, show s + (t * j + t) = s + t + t * j by omega, orbit_shift h, ih]

private def periods : List (ℕ × ℕ × ℕ) := [
  (5, 4, 11), (4, 6, 19), (6, 12, 281), (22, 20, 83), (5, 22, 139),
  (11, 28, 59), (15, 30, 617), (39, 48, 1553), (42, 52, 107), (29, 54, 163),
  (55, 60, 9241), (30, 70, 563), (30, 70, 947), (21, 72, 1259), (24, 82, 499),
  (44, 82, 2657), (51, 84, 2939), (53, 84, 5881), (20, 90, 419), (99, 96, 6563),
  (61, 102, 2473), (75, 106, 643), (64, 110, 4049), (17, 130, 1049), (120, 132, 2393)]

private def check (r : ℕ × ℕ × ℕ) : Bool :=
  decide (1 < r.2.2 ∧ r.2.2 < 3 ^ (r.1 + 8) ∧ r.1 + 8 ≤ 2 ^ r.1 ∧
    (orbit r.2.2 r.1 + 2) % r.2.2 = 0 ∧ orbit r.2.2 (r.1 + r.2.1) = orbit r.2.2 r.1)

set_option maxRecDepth 12000 in
private theorem checked : periods.all check = true := by decide +kernel

private def Excluded (k : ℕ) : Prop := ∃ r ∈ periods, r.1 ≤ k ∧ r.2.1 ∣ k - r.1

private theorem excluded_composite {k : ℕ} (hk : Excluded k) : ¬ (Low k + 2).Prime := by
  obtain ⟨⟨s, t, d⟩, hr, hsk, hdiv⟩ := hk
  have hc := List.all_eq_true.mp checked (s, t, d) hr
  obtain ⟨hd, hdlt, hds, hm, hperiod⟩ : 1 < d ∧ d < 3 ^ (s + 8) ∧ s + 8 ≤ 2 ^ s ∧
      (orbit d s + 2) % d = 0 ∧ orbit d (s + t) = orbit d s := of_decide_eq_true hc
  obtain ⟨j, hj⟩ := hdiv
  have he : orbit d k = orbit d s := by
    rw [show k = s + t * j by change k - s = t * j at hj; change s ≤ k at hsk; omega]
    exact orbit_repeat hperiod j
  have hdvd : d ∣ Low k + 2 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_add_mod, ← orbit_eq, he]
    exact hm
  have hle : Low s ≤ Low k := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hsk)
  have hlt : d < Low k + 2 := by
    have h' : d < Low s := hdlt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 3) hds)
    omega
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

/-- Infinitely many primes two below an even power of a prime. -/
def H1 : Prop := High.Infinite

/-- Only finitely many upper-prime exponents in the residue classes left by the sieve. -/
def H2 : Prop := {k : ℕ | ¬ Excluded k ∧ (Low k + 2).Prime}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229500.main := by
  intro h₁ h₂
  refine ⟨Set.Infinite.mono high_subset h₁, ?_⟩
  exact h₂.subset (fun k hk => ⟨fun h => excluded_composite h hk, hk⟩)

theorem converse (h : type_of% @OMA.S_oeis_a229500.main) : H1 ∧ H2 := by
  have hfin : {k : ℕ | (Low k + 2).Prime}.Finite := h.2
  refine ⟨?_, hfin.subset (fun _ hk => hk.2)⟩
  intro hhigh
  have hl : (Low '' {k : ℕ | (Low k + 2).Prime}).Finite := hfin.image Low
  exact h.1 ((hhigh.union hl).subset (fun _ hn => classify hn))

end OMA.R_oeis_a229500_R1
