import OMAReductions.R_arxiv_2512_22413_R1

/-- Trial division upward from `d` for `fuel` steps, stopping early once `p < d * d`. -/
def h1NoDivUp (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, fuel + 1 => decide (p < d * d) || (decide (p % d ≠ 0) && h1NoDivUp p (d + 1) fuel)

theorem h1NoDivUp_spec (p : ℕ) :
    ∀ fuel d, h1NoDivUp p d fuel = true →
      ∀ e, d ≤ e → e < d + fuel → e * e ≤ p → ¬ e ∣ p := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ e h1 h2 _ _
    omega
  | succ f ih =>
    intro d h e hde hlt hsq hdvd
    simp only [h1NoDivUp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact absurd (lt_of_lt_of_le h (le_trans (Nat.mul_le_mul hde hde) hsq)) (lt_irrefl _)
    · rcases Nat.eq_or_lt_of_le hde with heq | hlt'
      · subst heq
        exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h2 e hlt' (by omega) hsq hdvd

/-- Boolean primality test, sound for every input (it rejects everything from `61 ^ 2` on). -/
def h1IsPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (decide (p < 3721) && h1NoDivUp p 2 59)

theorem h1IsPrimeB_sound (p : ℕ) (h : h1IsPrimeB p = true) : p.Prime := by
  simp only [h1IsPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hlt, hnd⟩ := h
  by_contra hnp
  have hd : p.minFac ∣ p := Nat.minFac_dvd p
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hmf2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  rw [sq] at hsq
  have hle : p.minFac < 61 := by
    by_contra hc
    have hc' : 61 ≤ p.minFac := by omega
    have h3 : 61 * 61 ≤ p.minFac * p.minFac := Nat.mul_le_mul hc' hc'
    have h4 : 61 * 61 ≤ p := le_trans h3 hsq
    omega
  exact h1NoDivUp_spec p 59 2 hnd _ hmf2 (by omega) hsq hd

/-- Is there `j` with `1 ≤ j ≤ m` and `base + j` prime? -/
def h1FindJ (base : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => h1IsPrimeB (base + (j + 1)) || h1FindJ base j

theorem h1FindJ_spec (base : ℕ) :
    ∀ m, h1FindJ base m = true → ∃ j, 1 ≤ j ∧ j ≤ m ∧ (base + j).Prime := by
  intro m
  induction m with
  | zero =>
    intro h
    simp [h1FindJ] at h
  | succ m ih =>
    intro h
    simp only [h1FindJ, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨m + 1, by omega, le_refl _, h1IsPrimeB_sound _ h⟩
    · obtain ⟨j, h1, h2, h3⟩ := ih h
      exact ⟨j, h1, by omega, h3⟩

/-- All rows `k < m` of the `n`-square contain a prime. -/
def h1RowsOK (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => h1FindJ (n * k) n && h1RowsOK n k

theorem h1RowsOK_spec (n : ℕ) :
    ∀ m, h1RowsOK n m = true → ∀ k, k < m → h1FindJ (n * k) n = true := by
  intro m
  induction m with
  | zero =>
    intro _ k hk
    omega
  | succ m ih =>
    intro h k hk
    simp only [h1RowsOK, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with heq | hlt
    · subst heq
      exact h.1
    · exact ih h.2 k hlt

/-- All squares of side `2 ≤ n ≤ m` are fine. -/
def h1AllOK : ℕ → Bool
  | 0 => true
  | n + 1 => (decide (n + 1 < 2) || h1RowsOK (n + 1) (n + 1)) && h1AllOK n

theorem h1AllOK_spec :
    ∀ m, h1AllOK m = true → ∀ n, 2 ≤ n → n ≤ m → h1RowsOK n n = true := by
  intro m
  induction m with
  | zero =>
    intro _ n h1 h2
    omega
  | succ m ih =>
    intro h n h1 h2
    simp only [h1AllOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le h2 with heq | hlt
    · subst heq
      rcases h.1 with h' | h'
      · omega
      · exact h'
    · exact ih h.2 n h1 (by omega)

theorem h1AllOK_sixty : h1AllOK 60 = true := by decide +kernel

theorem OMA.solution : OMA.R_arxiv_2512_22413_R1.H1 := by
  unfold OMA.R_arxiv_2512_22413_R1.H1
  intro n hn2 hn60 i hi1 hin
  have hrow := h1AllOK_spec 60 h1AllOK_sixty n (by omega) hn60
  have hf := h1RowsOK_spec n n hrow (n - i) (by omega)
  exact h1FindJ_spec _ _ hf

