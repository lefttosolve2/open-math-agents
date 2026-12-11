import OMAStatements.S_oeis_a247090

/-!
# The entrance problem for Rowland's generalized recurrence

Once an orbit hits `b n k = 3 * k`, the next non-unit increment is the
least prime factor of `2 * k - 1`. That increment restores the equality at
the new index. Iterating the resulting blocks proves the whole tail.

Parity forces any odd start above 3 that reaches `b n k ≤ 3 * k` to hit
equality at its first crossing. Even starts agree after index 1 with
their adjacent odd starts, and a prime initial offset `n - 2` reaches
equality at index `n - 2`. The open hypotheses concern the two classes
of composite initial offsets, according as they are prime powers or not.

The block argument is from E. S. Rowland, *A natural prime-generating
recurrence*, J. Integer Seq. 11 (2008), Article 08.2.8.

Credit: @para1lel
-/

namespace OMA.R_oeis_a247090_R1

open OMA.S_oeis_a247090

private theorem b_step (n k : ℕ) (hk : 1 ≤ k) :
    b n (k + 1) = b n k + Nat.gcd (k + 1) (b n k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

private theorem A_eq (n k : ℕ) (hk : 1 ≤ k) : A n k = Nat.gcd (k + 1) (b n k) := by
  rw [A, b_step n k hk, Nat.add_sub_cancel_left]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7048accf4ce243b4bacbf4efdc0cdec275e8b436/proofs/oeis-a137613.lean#L19-L25 (via LTS Wiki)
private lemma gcd_dvd_offset (c j : ℕ) : Nat.gcd (c + j + 2) (2 * c + 1) ∣ 2 * j + 3 := by
  let d := Nat.gcd (c + j + 2) (2 * c + 1)
  have h₁ : d ∣ 2 * (c + j + 2) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have h₂ : d ∣ 2 * c + 1 := Nat.gcd_dvd_right _ _
  have h := Nat.dvd_sub h₁ h₂
  rwa [show 2 * (c + j + 2) - (2 * c + 1) = 2 * j + 3 by omega] at h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7048accf4ce243b4bacbf4efdc0cdec275e8b436/proofs/oeis-a137613.lean#L27-L34 (via LTS Wiki)
private lemma before_jump (c j : ℕ) (hj : 2 * j + 3 < (2 * c + 1).minFac) :
    Nat.gcd (c + j + 2) (2 * c + 1) = 1 := by
  have hpos := Nat.gcd_pos_of_pos_left (2 * c + 1) (show 0 < c + j + 2 by omega)
  by_contra h
  have h₂ : 2 ≤ Nat.gcd (c + j + 2) (2 * c + 1) := by omega
  have hlo := Nat.minFac_le_of_dvd h₂ (Nat.gcd_dvd_right (c + j + 2) (2 * c + 1))
  have hhi := Nat.le_of_dvd (by omega) (gcd_dvd_offset c j)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7048accf4ce243b4bacbf4efdc0cdec275e8b436/proofs/oeis-a137613.lean#L36-L49 (via LTS Wiki)
private lemma at_jump (c r : ℕ) (hp : (2 * c + 1).minFac = 2 * r + 3) (hc : 1 ≤ c) :
    Nat.gcd (c + r + 2) (2 * c + 1) = 2 * r + 3 := by
  have hprime := Nat.minFac_prime (show 2 * c + 1 ≠ 1 by omega)
  have hdvd := Nat.minFac_dvd (2 * c + 1)
  rw [hp] at hprime hdvd
  have hdouble : 2 * r + 3 ∣ 2 * (c + r + 2) := by
    rw [show 2 * (c + r + 2) = (2 * c + 1) + (2 * r + 3) by omega]
    exact dvd_add hdvd dvd_rfl
  have hleft : 2 * r + 3 ∣ c + r + 2 := by
    apply (hprime.dvd_mul.mp hdouble).resolve_left
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  exact Nat.dvd_antisymm (gcd_dvd_offset c r) (Nat.dvd_gcd hleft hdvd)

private theorem A_linear {n c j : ℕ} (hv : b n (c + 1 + j) = 3 * (c + 1) + j) :
    A n (c + 1 + j) = Nat.gcd (c + j + 2) (2 * c + 1) := by
  rw [A_eq n _ (by omega), hv,
    show c + 1 + j + 1 = c + j + 2 by omega,
    show 3 * (c + 1) + j = (2 * c + 1) + (c + j + 2) by omega,
    Nat.gcd_add_self_right]

private theorem block {n c : ℕ} (hc : 1 ≤ c) (hv : b n (c + 1) = 3 * (c + 1)) :
    ∃ r : ℕ, (∀ j ≤ r, A n (c + 1 + j) = 1 ∨ (A n (c + 1 + j)).Prime) ∧
      b n (c + 1 + (r + 1)) = 3 * (c + 1 + (r + 1)) := by
  let p := (2 * c + 1).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp₂ := hp.two_le
  have hodd := hp.eq_two_or_odd.resolve_left (by
    intro he
    have hd := Nat.minFac_dvd (2 * c + 1)
    change p ∣ 2 * c + 1 at hd
    rw [he] at hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega)
  let r := (p - 3) / 2
  have hr : p = 2 * r + 3 := by
    dsimp [r]
    omega
  have hlinear : ∀ j ≤ r, b n (c + 1 + j) = 3 * (c + 1) + j := by
    intro j
    induction j with
    | zero => simpa using hv
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hunit : A n (c + 1 + j) = 1 :=
        (A_linear hprev).trans (before_jump c j (by change 2 * j + 3 < p; omega))
      rw [A_eq n _ (by omega)] at hunit
      rw [← Nat.add_assoc, b_step n _ (by omega), hunit, hprev] <;> omega
  have hjump : A n (c + 1 + r) = p :=
    (A_linear (hlinear r le_rfl)).trans ((at_jump c r hr hc).trans hr.symm)
  refine ⟨r, ?_, ?_⟩
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl | hj
    · exact Or.inr (hjump.symm ▸ hp)
    · exact Or.inl ((A_linear (hlinear j hj.le)).trans
        (before_jump c j (by change 2 * j + 3 < p; omega)))
  · rw [A_eq n _ (by omega)] at hjump
    rw [← Nat.add_assoc, b_step n _ (by omega), hjump, hlinear r le_rfl, hr]
    omega

private theorem tail_of_three_mul (n : ℕ) (distance : ℕ) :
    ∀ k, 2 ≤ k → b n k = 3 * k → A n (k + distance) = 1 ∨ (A n (k + distance)).Prime := by
  induction distance using Nat.strong_induction_on with
  | h distance ih =>
    intro k hk hv
    obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    obtain ⟨r, hgood, hnext⟩ := block (by omega) hv
    by_cases h : distance ≤ r
    · exact hgood distance h
    · have htail := ih (distance - (r + 1)) (by omega) (c + 1 + (r + 1)) (by omega) hnext
      rwa [show c + 1 + (r + 1) + (distance - (r + 1)) = c + 1 + distance by omega] at htail

private theorem odd_start_parity {n : ℕ} (hn : n % 2 = 1) (k : ℕ) (hk : 1 ≤ k) :
    b n k % 2 = k % 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k; exact hn
    have hk₀ : 1 ≤ k := by omega
    have hprev := ih hk₀
    have hgcd : Nat.gcd (k + 1) (b n k) % 2 = 1 := by
      by_contra hneg
      have hd : 2 ∣ Nat.gcd (k + 1) (b n k) := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have hl := Nat.mod_eq_zero_of_dvd (hd.trans (Nat.gcd_dvd_left (k + 1) (b n k)))
      have hr := Nat.mod_eq_zero_of_dvd (hd.trans (Nat.gcd_dvd_right (k + 1) (b n k)))
      omega
    rw [b_step n k hk₀]
    omega

private theorem reaches_three_mul {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1)
    (hcross : ∃ k, 1 ≤ k ∧ b n k ≤ 3 * k) : ∃ k, 2 ≤ k ∧ b n k = 3 * k := by
  let k := Nat.find hcross
  have ⟨hk, hle⟩ : 1 ≤ k ∧ b n k ≤ 3 * k := Nat.find_spec hcross
  change 1 ≤ k at hk
  change b n k ≤ 3 * k at hle
  have hk₂ : 2 ≤ k := by
    by_contra h
    have he : k = 1 := by omega
    rw [he] at hle
    change n ≤ 3 * 1 at hle
    omega
  have hmin : ¬ (1 ≤ k - 1 ∧ b n (k - 1) ≤ 3 * (k - 1)) :=
    Nat.find_min hcross (show k - 1 < k by omega)
  have hparity := odd_start_parity hodd (k - 1) (by omega)
  have hrec := b_step n (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at hrec
  have hg := Nat.gcd_pos_of_pos_left (b n (k - 1)) (show 0 < k by omega)
  exact ⟨k, hk₂, by omega⟩

private theorem prime_offset {n : ℕ} (hn : 5 ≤ n) (hp : (n - 2).Prime) :
    b n (n - 2) = 3 * (n - 2) := by
  let p := n - 2
  have hp₀ : p.Prime := hp
  have hp₃ : 3 ≤ p := by omega
  have hlinear : ∀ k, 1 ≤ k → k < p → b n k = p + (k + 1) := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro _ hkp
      by_cases h : k = 0
      · subst k
        change n = p + (0 + 1 + 1)
        omega
      have hgcd : Nat.gcd (k + 1) p = 1 := by
        rw [Nat.gcd_comm]
        exact (hp₀.coprime_iff_not_dvd.mpr (fun hd =>
          (not_le_of_gt hkp) (Nat.le_of_dvd (by omega) hd))).gcd_eq_one
      rw [b_step n k (by omega), ih (by omega) (by omega), Nat.gcd_add_self_right, hgcd]
      omega
  change b n p = 3 * p
  have hprev := hlinear (p - 1) (by omega) (by omega)
  rw [show p - 1 + 1 = p by omega] at hprev
  have hrec := b_step n (p - 1) (by omega)
  rw [show p - 1 + 1 = p by omega, hprev, Nat.gcd_add_self_right, Nat.gcd_self] at hrec
  omega

private theorem b_one (k : ℕ) (hk : 1 ≤ k) : b 1 k = k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k; rfl
    have hg : Nat.gcd (k + 1) k = 1 := by
      rw [show k + 1 = 1 + k by omega, Nat.gcd_add_self_left, Nat.gcd_one_left]
    rw [b_step 1 k (by omega), ih (by omega), hg]

private theorem b_three (k : ℕ) (hk : 1 ≤ k) : b 3 k = k + 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k; rfl
    have hg : Nat.gcd (k + 1) (k + 2) = 1 := by
      rw [show k + 2 = 1 + (k + 1) by omega, Nat.gcd_add_self_right, Nat.gcd_one_right]
    rw [b_step 3 k (by omega), ih (by omega), hg]

private theorem b_even_tail {n : ℕ} (hn : n % 2 = 0) (k : ℕ) :
    b n (k + 2) = b (n + 1) (k + 2) := by
  induction k with
  | zero =>
    change n + Nat.gcd 2 n = (n + 1) + Nat.gcd 2 (n + 1)
    have hs : (n + 1) % 2 = 1 := by omega
    rw [Nat.gcd_rec 2 n, Nat.gcd_rec 2 (n + 1), hn, hs]
    change n + 2 = n + 1 + 1
    omega
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega,
      b_step n _ (by omega), b_step (n + 1) _ (by omega), ih]

/-- An odd start whose offset is a proper prime power crosses the line `3k`. -/
def H1 : Prop := ∀ n p e : ℕ, 5 ≤ n → n % 2 = 1 → p.Prime → 2 ≤ e →
  n - 2 = p ^ e → ∃ k, 1 ≤ k ∧ b n k ≤ 3 * k

/-- An odd start whose offset has no prime-power representation crosses the line `3k`. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → n % 2 = 1 → (¬ ∃ p e : ℕ, p.Prime ∧ n - 2 = p ^ e) →
  ∃ k, 1 ≤ k ∧ b n k ≤ 3 * k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247090.main := by
  intro h1 h2
  have hodd_tail : ∀ n, n % 2 = 1 → ∃ N, 2 ≤ N ∧ ∀ j, N ≤ j →
      A n j = 1 ∨ (A n j).Prime := by
    intro n hodd
    by_cases hn : 5 ≤ n
    · have hseed : ∃ k, 2 ≤ k ∧ b n k = 3 * k := by
        by_cases hprime : (n - 2).Prime
        · exact ⟨n - 2, by omega, prime_offset hn hprime⟩
        apply reaches_three_mul hn hodd
        by_cases hpow : ∃ p e : ℕ, p.Prime ∧ n - 2 = p ^ e
        · obtain ⟨p, e, hp, he⟩ := hpow
          have he₂ : 2 ≤ e := by
            by_contra h
            have hcases : e = 0 ∨ e = 1 := by omega
            rcases hcases with rfl | rfl
            · simp at he; omega
            · rw [pow_one] at he
              exact hprime (he.symm ▸ hp)
          exact h1 n p e hn hodd hp he₂ he
        · exact h2 n hn hodd hpow
      obtain ⟨k, hk, hv⟩ := hseed
      refine ⟨k, hk, fun j hj => ?_⟩
      rw [show j = k + (j - k) by omega]
      exact tail_of_three_mul n (j - k) k hk hv
    · have hs : n = 1 ∨ n = 3 := by omega
      refine ⟨2, le_rfl, fun j hj => Or.inl ?_⟩
      rcases hs with rfl | rfl
      · unfold A
        rw [b_one (j + 1) (by omega), b_one j (by omega)]
        omega
      · unfold A
        rw [b_three (j + 1) (by omega), b_three j (by omega)]
        omega
  intro n _
  by_cases hodd : n % 2 = 1
  · obtain ⟨N, hN, htail⟩ := hodd_tail n hodd
    exact ⟨N, by omega, fun j hj => htail j (by omega)⟩
  · obtain ⟨N, hN, htail⟩ := hodd_tail (n + 1) (by omega)
    refine ⟨N, by omega, fun j hj => ?_⟩
    have heq : A n j = A (n + 1) j := by
      rw [A_eq n j (by omega), A_eq (n + 1) j (by omega)]
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      rw [b_even_tail (by omega) k]
    rw [heq]
    exact htail j (by omega)

end OMA.R_oeis_a247090_R1
