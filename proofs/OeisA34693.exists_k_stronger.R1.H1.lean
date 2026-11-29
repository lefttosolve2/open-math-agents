import OMAReductions.R_OeisA34693_exists_k_stronger_R1
-- For every n <= 200000 the least k with n*k+1 prime satisfies (k-1)^4 < n^3.
--
-- The kernel runs the search itself, with no data table. A candidate p below B^2 is
-- prime as soon as gcd p (B-1)! = 1, so each primality test is one gcd against a
-- fixed factorial (5999! covers p < 36000000; the largest prime needed is 27805969,
-- at n = 193097 with k = 144). `checkAll_sound` proves the search correct and the
-- eight `c` theorems evaluate it on blocks of 25000 values of n.

namespace A34693Check

def force {α : Sort u} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (m+1)) n

theorem force_eq {α : Sort u} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

def fct : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * fct n

theorem dvd_fct : ∀ (m q : ℕ), 0 < q → q ≤ m → q ∣ fct m
  | 0, q, h0, h => by omega
  | m+1, q, h0, h => by
    rcases Nat.lt_or_ge q (m+1) with h1 | h1
    · exact Dvd.dvd.mul_left (dvd_fct m q h0 (by omega)) _
    · have : q = m+1 := by omega
      subst this
      exact Dvd.intro _ rfl

theorem prime_of_gcd (p B : ℕ) (h1 : 1 < p) (h2 : p < B*B) (h3 : Nat.gcd p (fct (B-1)) = 1) :
    p.Prime := by
  by_contra hnp
  have hq : (p.minFac).Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    nlinarith [this]
  have hlt : p.minFac < B := by
    by_contra hge
    have : B * B ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd : p.minFac ∣ Nat.gcd p (fct (B-1)) :=
    Nat.dvd_gcd (Nat.minFac_dvd p) (dvd_fct _ _ hq.pos (by omega))
  rw [h3] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

def small (p : ℕ) : Bool :=
  Nat.beq p 2 || (Nat.blt 1 p && ((Nat.blt p 9 && Nat.beq (Nat.gcd p (fct 2)) 1) ||
    (Nat.blt p 81 && Nat.beq (Nat.gcd p (fct 8)) 1) || Nat.beq (Nat.gcd p (fct 70)) 1))

def test (p F : ℕ) : Bool :=
  bif Nat.blt p 5041 then small p else Nat.blt p 36000000 && Nat.beq (Nat.gcd p F) 1

theorem blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  rw [Nat.blt_eq]

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

theorem test_sound (p : ℕ) (h : test p (fct 5999) = true) : p.Prime := by
  unfold test at h
  cases hb : Nat.blt p 5041 with
  | true =>
    rw [hb, cond_true] at h
    have hp : p < 5041 := (blt_iff _ _).mp hb
    unfold small at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, blt_iff, beq_iff] at h
    rcases h with h | ⟨h1, (⟨h9, hg⟩ | ⟨h81, hg⟩) | hg⟩
    · subst h; exact Nat.prime_two
    · exact prime_of_gcd p 3 h1 (by omega) hg
    · exact prime_of_gcd p 9 h1 (by omega) hg
    · exact prime_of_gcd p 71 h1 (by omega) hg
  | false =>
    rw [hb, cond_false] at h
    simp only [Bool.and_eq_true, blt_iff, beq_iff] at h
    have h1 : 1 < p := by
      by_contra hlt
      have : Nat.blt p 5041 = true := (blt_iff _ _).mpr (by omega)
      rw [hb] at this
      exact Bool.false_ne_true this
    exact prime_of_gcd p 6000 h1 (by omega) h.2

def findK : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f+1, n, k, p, F =>
    bif test p F then Nat.blt ((k-1)^4) (n^3) else findK f n (k+1) (p+n) F

theorem findK_sound : ∀ (f n k p : ℕ), p = n*k+1 → findK f n k p (fct 5999) = true →
    ∃ k' : ℕ, (k'-1)^4 < n^3 ∧ (n*k'+1).Prime
  | 0, _, _, _, _, h => by simp [findK] at h
  | f+1, n, k, p, hp, h => by
    unfold findK at h
    cases ht : test p (fct 5999) with
    | true =>
      rw [ht, cond_true] at h
      exact ⟨k, (blt_iff _ _).mp h, hp ▸ test_sound p ht⟩
    | false =>
      rw [ht, cond_false] at h
      exact findK_sound f n (k+1) (p+n) (by rw [hp]; ring) h

def checkAll : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f+1, n, F => findK 200 n 1 (n+1) F && force (n+1) fun m => checkAll f m F

theorem checkAll_sound : ∀ (f n0 : ℕ), checkAll f n0 (fct 5999) = true →
    ∀ n, n0 ≤ n → n < n0 + f → ∃ k' : ℕ, (k'-1)^4 < n^3 ∧ (n*k'+1).Prime
  | 0, _, _, n, h1, h2 => by omega
  | f+1, n0, h, n, h1, h2 => by
    simp only [checkAll, force_eq, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      exact findK_sound 200 n0 1 (n0+1) (by ring) h.1
    · exact checkAll_sound f (n0+1) h.2 n (by omega) (by omega)

theorem run_eq {a : ℕ} (h : force (fct 5999) (fun F => checkAll 25000 a F) = true) :
    checkAll 25000 a (fct 5999) = true := by
  rwa [force_eq] at h

set_option maxRecDepth 10000000 in
theorem c0 : force (fct 5999) (fun F => checkAll 25000 1 F) = true := by decide +kernel
set_option maxRecDepth 10000000 in
theorem c1 : force (fct 5999) (fun F => checkAll 25000 25001 F) = true := by decide +kernel
set_option maxRecDepth 10000000 in
theorem c2 : force (fct 5999) (fun F => checkAll 25000 50001 F) = true := by decide +kernel
set_option maxRecDepth 10000000 in
theorem c3 : force (fct 5999) (fun F => checkAll 25000 75001 F) = true := by decide +kernel
set_option maxRecDepth 10000000 in
theorem c4 : force (fct 5999) (fun F => checkAll 25000 100001 F) = true := by decide +kernel
set_option maxRecDepth 10000000 in
theorem c5 : force (fct 5999) (fun F => checkAll 25000 125001 F) = true := by decide +kernel
set_option maxRecDepth 10000000 in
theorem c6 : force (fct 5999) (fun F => checkAll 25000 150001 F) = true := by decide +kernel
set_option maxRecDepth 10000000 in
theorem c7 : force (fct 5999) (fun F => checkAll 25000 175001 F) = true := by decide +kernel

theorem real_bound (n k : ℕ) (h : (k-1)^4 < n^3) : (k : ℝ) < 1 + (Real.nthRoot 4 (n : ℝ))^3 := by
  have hy : Real.nthRoot 4 (n : ℝ) = (n : ℝ) ^ (((4 : ℕ) : ℝ))⁻¹ := by
    simp only [Real.nthRoot]
    rw [if_pos (by decide : Even 4)]
  have h0 : (0 : ℝ) ≤ Real.nthRoot 4 (n : ℝ) := by
    rw [hy]; exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h4 : (Real.nthRoot 4 (n : ℝ)) ^ (4 : ℕ) = n := by
    rw [hy]; exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by norm_num)
  have hc : (((k-1 : ℕ) : ℝ))^4 < ((Real.nthRoot 4 (n : ℝ))^3)^4 := by
    have e : ((Real.nthRoot 4 (n : ℝ))^3)^4 = ((Real.nthRoot 4 (n : ℝ))^4)^3 := by ring
    rw [e, h4]
    exact_mod_cast h
  have hlt : ((k-1 : ℕ) : ℝ) < (Real.nthRoot 4 (n : ℝ))^3 :=
    lt_of_pow_lt_pow_left₀ 4 (pow_nonneg h0 3) hc
  have hk : (k : ℝ) ≤ ((k-1 : ℕ) : ℝ) + 1 := by
    have : k ≤ (k-1) + 1 := by omega
    exact_mod_cast this
  linarith

end A34693Check

open A34693Check in
theorem OMA.solution : OMA.R_OeisA34693_exists_k_stronger_R1.H1 := by
  intro n hn hle
  have key : ∃ k' : ℕ, (k'-1)^4 < n^3 ∧ (n*k'+1).Prime := by
    rcases Nat.lt_or_ge n 25001 with h | h
    · exact checkAll_sound 25000 1 (run_eq c0) n (by omega) (by omega)
    · rcases Nat.lt_or_ge n 50001 with h1 | h1
      · exact checkAll_sound 25000 25001 (run_eq c1) n (by omega) (by omega)
      · rcases Nat.lt_or_ge n 75001 with h2 | h2
        · exact checkAll_sound 25000 50001 (run_eq c2) n (by omega) (by omega)
        · rcases Nat.lt_or_ge n 100001 with h3 | h3
          · exact checkAll_sound 25000 75001 (run_eq c3) n (by omega) (by omega)
          · rcases Nat.lt_or_ge n 125001 with h4 | h4
            · exact checkAll_sound 25000 100001 (run_eq c4) n (by omega) (by omega)
            · rcases Nat.lt_or_ge n 150001 with h5 | h5
              · exact checkAll_sound 25000 125001 (run_eq c5) n (by omega) (by omega)
              · rcases Nat.lt_or_ge n 175001 with h6 | h6
                · exact checkAll_sound 25000 150001 (run_eq c6) n (by omega) (by omega)
                · exact checkAll_sound 25000 175001 (run_eq c7) n (by omega) (by omega)
  obtain ⟨k, hk, hp⟩ := key
  exact ⟨k, real_bound n k hk, hp⟩
