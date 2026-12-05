import OMAReductions.R_oeis_a074766_R2

-- Step oeis-a074766.R2.H3: hypothesis H3 of reduction oeis-a074766.R2
-- Credit: @markgoho

namespace OMA.A074766H3

def pl : ℕ → ℕ → ℕ → Bool
  | 0, x, d => Nat.blt x (d * d)
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))

theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro x d h m hm hmx _
    simp only [pl, Nat.blt_eq] at h
    nlinarith [Nat.mul_le_mul hm hm]
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)

theorem pl_complete : ∀ f x d, x < (d + 2 * f) * (d + 2 * f) →
    (∀ m, d ≤ m → m * m ≤ x → x % m ≠ 0) → pl f x d = true := by
  intro f
  induction f with
  | zero => intro x d h _; simp only [pl, Nat.blt_eq]; simpa using h
  | succ f ih =>
    intro x d h hm
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true]
    by_cases hx : x < d * d
    · exact Or.inl hx
    · refine Or.inr ⟨Nat.pos_of_ne_zero (hm d le_rfl (by omega)), ih x (d + 2) (by nlinarith) ?_⟩
      intro m hm' hmx
      exact hm m (by omega) hmx

def pr (x : ℕ) : Bool := Nat.beq x 2 || (Nat.blt 2 x && Nat.blt 0 (x % 2) && pl x x 3)

theorem pr_iff (x : ℕ) : pr x = true ↔ x.Prime := by
  simp only [pr, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq]
  constructor
  · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
    · exact Nat.prime_two
    · by_contra hp
      have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
      have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
      have hd := Nat.minFac_dvd x
      have hodd : x.minFac % 2 = 1 := by
        rcases h4.eq_two_or_odd with h5 | h5
        · rw [h5] at hd; omega
        · exact h5
      rcases Nat.eq_or_lt_of_le h4.two_le with h5 | h5
      · omega
      · exact pl_sound _ _ _ h3 _ (by omega) (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd hd)
  · intro hp
    rcases hp.eq_two_or_odd with h | h
    · exact Or.inl h
    · refine Or.inr ⟨⟨by have := hp.two_le; omega, by omega⟩, pl_complete _ _ _ (by nlinarith) ?_⟩
      intro m hm hmx h0
      rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h0) with h1 | h1
      · omega
      · subst h1; nlinarith [hp.two_le]

/-- Number of primes in `[x, x + k)`, added to the accumulator. -/
def cntA : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | k + 1, x, a => cntA k (x + 1) (cond (pr x) (a + 1) a)

theorem cntA_eq : ∀ k x a,
    Nat.count Nat.Prime x + cntA k x a = a + Nat.count Nat.Prime (x + k) := by
  intro k
  induction k with
  | zero => intro x a; simp only [cntA, Nat.add_zero]; omega
  | succ k ih =>
    intro x a
    have h := ih (x + 1) (cond (pr x) (a + 1) a)
    rw [show x + 1 + k = x + (k + 1) by omega, Nat.count_succ] at h
    simp only [cntA]
    by_cases hx : x.Prime
    · have hp : pr x = true := (pr_iff x).2 hx
      rw [hp, if_pos hx] at h
      rw [hp]
      simp only [cond_true] at h ⊢
      omega
    · have hp : pr x = false := by
        rw [Bool.eq_false_iff, ne_eq, pr_iff]; exact hx
      rw [hp, if_neg hx] at h
      rw [hp]
      simp only [cond_false] at h ⊢
      omega

/-- Forces evaluation of the argument before continuing. -/
def strict (n : ℕ) (k : ℕ → Bool) : Bool :=
  match n with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem strict_eq (n : ℕ) (k : ℕ → Bool) : strict n k = k n := by
  cases n <;> rfl

def go : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | f + 1, m, c, x, cx =>
    cond (pr m)
      (strict (2 * m + 2 * c + 2) fun T => strict (cntA (T - x) x cx) fun cx' =>
        Nat.blt (2 * c + 1) cx' &&
          strict (m + 1) fun m' => strict (c + 1) fun c' => go f m' c' T cx')
      (strict (m + 1) fun m' => go f m' c x cx)

theorem go_sound : ∀ f m c x cx, c = Nat.count Nat.Prime m → cx = Nat.count Nat.Prime x →
    x ≤ 2 * m + 2 * c + 2 → go f m c x cx = true →
    ∀ p, m ≤ p → p < m + f → p.Prime →
      2 * Nat.count Nat.Prime p + 1 <
        Nat.count Nat.Prime (2 * p + 2 * Nat.count Nat.Prime p + 2) := by
  intro f
  induction f with
  | zero => intro m c x cx _ _ _ _ p h1 h2; omega
  | succ f ih =>
    intro m c x cx hc hcx hx h p h1 h2 hp
    simp only [go, strict_eq] at h
    by_cases hm : m.Prime
    · have hpm : pr m = true := (pr_iff m).2 hm
      rw [hpm] at h
      simp only [cond_true, Bool.and_eq_true, Nat.blt_eq] at h
      have hT : cntA (2 * m + 2 * c + 2 - x) x cx = Nat.count Nat.Prime (2 * m + 2 * c + 2) := by
        have := cntA_eq (2 * m + 2 * c + 2 - x) x cx
        rw [show x + (2 * m + 2 * c + 2 - x) = 2 * m + 2 * c + 2 by omega] at this
        omega
      rw [hT] at h
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · subst heq
        subst hc
        exact h.1
      · exact ih (m + 1) (c + 1) _ _ (by rw [Nat.count_succ, if_pos hm, hc]) rfl (by omega) h.2
          p (by omega) (by omega) hp
    · have hpm : pr m = false := by
        rw [Bool.eq_false_iff, ne_eq, pr_iff]; exact hm
      rw [hpm] at h
      simp only [cond_false] at h
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · subst heq
        exact absurd hp hm
      · exact ih (m + 1) c x cx (by rw [Nat.count_succ, if_neg hm, hc]; rfl) hcx (by omega) h
          p (by omega) (by omega) hp

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem hgo : go 60184 0 0 0 0 = true := by
  decide +kernel

end OMA.A074766H3

open OMA.A074766H3 in
theorem OMA.solution : OMA.R_oeis_a074766_R2.H3 := by
  intro n hn
  have hp := Nat.prime_nth_prime n
  have hc : Nat.count Nat.Prime (Nat.nth Nat.Prime n) = n :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
  have h := go_sound 60184 0 0 0 0 (by simp) (by simp) (by omega) hgo _ (Nat.zero_le _)
    (by omega) hp
  rw [hc] at h
  exact Nat.nth_lt_of_lt_count h
