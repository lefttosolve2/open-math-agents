import OMAReductions.R_oeis_a338378_R1

/-!
An even brilliant semiprime has a factor 2, so its other prime factor has
one decimal digit and the product is at most 14. The first two terms are
4 and 6. Any later unused semiprime is at least 9, so every eligible
transition from the second term onward reverses parity. The remaining
hypotheses concern existence of an eligible extension for each head parity.
-/

namespace OMA.R_oeis_a338378_R1_H1_R1

open OMA.S_oeis_a338378

private theorem prime_eq_two_of_two_dvd {p : ℕ} (hp : p.Prime) (h : 2 ∣ p) : p = 2 :=
  ((hp.eq_one_or_self_of_dvd 2 h).resolve_left (by decide)).symm

private theorem brilliant_le_of_factor_two {q : ℕ} (hq : q.Prime)
    (h : (Nat.digits 10 q).length = (Nat.digits 10 2).length) : 2 * q ≤ 14 := by
  have hd : (Nat.digits 10 q).length ≤ 1 := by rw [h]; decide
  have hq10 : q < 10 := by
    simpa using (Nat.digits_length_le_iff (b := 10) (k := 1) (by decide) q).mp hd
  by_contra hn
  have he : q = 8 ∨ q = 9 := by omega
  rcases he with rfl | rfl <;> norm_num at hq

private theorem even_brilliant_le {m : ℕ} (hm : IsBrilliant m) (he : 2 ∣ m) : m ≤ 14 := by
  obtain ⟨p, q, hp, hq, rfl, hd⟩ := hm
  rcases Nat.prime_two.dvd_mul.mp he with hp2 | hq2
  · have heq := prime_eq_two_of_two_dvd hp hp2
    subst p
    exact brilliant_le_of_factor_two hq hd.symm
  · have heq := prime_eq_two_of_two_dvd hq hq2
    subst q
    rw [Nat.mul_comm]
    exact brilliant_le_of_factor_two hp hd

private theorem small_semiprime {m : ℕ} (hm : m < 9) (h : IsSemiprime m) :
    m = 4 ∨ m = 6 := by
  unfold IsSemiprime at h
  interval_cases m <;>
    simp_all [Nat.primeFactorsList_zero, Nat.primeFactorsList_one,
      Nat.primeFactorsList_prime (by decide : Nat.Prime 2),
      Nat.primeFactorsList_prime (by decide : Nat.Prime 3),
      Nat.primeFactorsList_prime (by decide : Nat.Prime 5),
      Nat.primeFactorsList_prime (by decide : Nat.Prime 7)]

private theorem next_mem {l : List ℕ}
    (h : ∃ m : ℕ, IsSemiprime m ∧ m ∉ l ∧ IsBrilliant (l.headD 0 + m)) :
    IsSemiprime (next l) ∧ next l ∉ l ∧ IsBrilliant (l.headD 0 + next l) := by
  unfold next
  exact Nat.sInf_mem h

private theorem next_initial : next [4] = 6 := by
  have hsix : IsSemiprime 6 := by
    have hperm : (Nat.primeFactorsList 6).Perm (Nat.primeFactorsList 2 ++
        Nat.primeFactorsList 3) :=
      Nat.perm_primeFactorsList_mul (a := 2) (b := 3) (by decide) (by decide)
    rw [Nat.primeFactorsList_prime Nat.prime_two,
      Nat.primeFactorsList_prime (by decide : Nat.Prime 3)] at hperm
    exact hperm.length_eq
  have h6 : IsSemiprime 6 ∧ 6 ∉ ([4] : List ℕ) ∧ IsBrilliant (4 + 6) := by
    exact ⟨hsix, by decide, 2, 5, by decide, by decide, by decide, by decide⟩
  have hle : next [4] ≤ 6 := by
    unfold next
    exact Nat.sInf_le h6
  have hmin := next_mem (l := [4]) ⟨6, h6⟩
  rcases small_semiprime (by omega) hmin.1 with he | he
  · exact (hmin.2.1 (by simp [he])).elim
  · exact he

private theorem initial_mem (k : ℕ) : 4 ∈ terms (k + 1) ∧ 6 ∈ terms (k + 1) := by
  induction k with
  | zero => simp [terms, next_initial]
  | succ k ih =>
    rw [terms]
    exact ⟨List.mem_cons_of_mem _ ih.1, List.mem_cons_of_mem _ ih.2⟩

/-- An even head of size at least 6 admits an unused extension after the initial term. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ (terms (k + 1)).headD 0 → (terms (k + 1)).headD 0 % 2 = 0 →
    ∃ m : ℕ, IsSemiprime m ∧ m ∉ terms (k + 1) ∧
      IsBrilliant ((terms (k + 1)).headD 0 + m)

/-- An odd head of size at least 6 admits an unused extension after the initial term. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ (terms (k + 1)).headD 0 → (terms (k + 1)).headD 0 % 2 = 1 →
    ∃ m : ℕ, IsSemiprime m ∧ m ∉ terms (k + 1) ∧
      IsBrilliant ((terms (k + 1)).headD 0 + m)

private theorem next_reverses {l : List ℕ} (h4 : 4 ∈ l) (h6 : 6 ∈ l) (hh : 6 ≤ l.headD 0)
    (hex : ∃ m : ℕ, IsSemiprime m ∧ m ∉ l ∧ IsBrilliant (l.headD 0 + m)) :
    9 ≤ next l ∧ l.headD 0 % 2 ≠ next l % 2 := by
  obtain ⟨hsemi, hfresh, hbrill⟩ := next_mem hex
  have hlower : 9 ≤ next l := by
    by_contra hn
    rcases small_semiprime (by omega) hsemi with he | he
    · exact hfresh (by simpa only [he] using h4)
    · exact hfresh (by simpa only [he] using h6)
  refine ⟨hlower, fun hp => ?_⟩
  have hub := even_brilliant_le hbrill (by omega)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a338378_R1.H1 := by
  intro h1 h2
  have ht : ∀ k : ℕ, 6 ≤ (terms (k + 1)).headD 0 ∧
      (terms (k + 1)).headD 0 % 2 = (k + 2) % 2 := by
    intro k
    induction k with
    | zero => simp [terms, next_initial]
    | succ k ih =>
      have hex : ∃ m : ℕ, IsSemiprime m ∧ m ∉ terms (k + 1) ∧
          IsBrilliant ((terms (k + 1)).headD 0 + m) := by
        by_cases h : (terms (k + 1)).headD 0 % 2 = 0
        · exact h1 k ih.1 h
        · exact h2 k ih.1 (by omega)
      obtain ⟨hlower, hp⟩ := next_reverses (initial_mem k).1 (initial_mem k).2 ih.1 hex
      change 6 ≤ next (terms (k + 1)) ∧ next (terms (k + 1)) % 2 = (k + 3) % 2
      exact ⟨by omega, by omega⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  simpa [a] using (ht k).2

end OMA.R_oeis_a338378_R1_H1_R1
