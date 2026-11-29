import OMAReductions.R_oeis_a014120_R1

-- Step oeis-a014120.R1.H1: hypothesis H1 of reduction oeis-a014120.R1
-- Credit: @josusanmartin
-- The digit product map is computed by a fuel-bounded recursion proved equal to f, and a kernel evaluation checks that the 21 iterates of the candidate stay at least 10 until the last, which is a single digit.

def oma_g : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n => if n = 0 then 1 else (if n % 10 = 0 then 1 else n % 10) * oma_g fuel (n / 10)

def oma_G (n : ℕ) : ℕ := oma_g (n + 1) n

def oma_check : ℕ → ℕ → Bool
  | 0, n => decide (n < 10)
  | k + 1, n => decide (10 ≤ n) && oma_check k (oma_G n)

lemma oma_g_eq : ∀ fuel n, n < fuel → oma_g fuel n = OMA.S_oeis_a014120.f n := by
  intro fuel
  induction fuel with
  | zero => intro n h; omega
  | succ fuel ih =>
    intro n h
    by_cases hn : n = 0
    · subst hn
      simp [oma_g, OMA.S_oeis_a014120.f]
    · have hd : Nat.digits 10 n = n % 10 :: Nat.digits 10 (n / 10) :=
        Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn)
      have hlt : n / 10 < fuel := by omega
      have ih' := ih (n / 10) hlt
      unfold OMA.S_oeis_a014120.f at ih' ⊢
      rw [hd, oma_g, if_neg hn, ih']
      by_cases h0 : n % 10 = 0
      · simp [h0]
      · simp [h0]

lemma oma_G_eq : OMA.S_oeis_a014120.f = oma_G := by
  funext n
  exact (oma_g_eq (n + 1) n (by omega)).symm

lemma oma_check_spec : ∀ k n, oma_check k n = true →
    oma_G^[k] n < 10 ∧ ∀ j < k, 10 ≤ oma_G^[j] n := by
  intro k
  induction k with
  | zero =>
    intro n h
    simp only [oma_check, decide_eq_true_eq] at h
    exact ⟨h, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    intro n h
    simp only [oma_check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := ih (oma_G n) h.2
    refine ⟨by rw [Function.iterate_succ_apply]; exact h1, ?_⟩
    intro j hj
    rcases j with _ | j
    · simpa using h.1
    · rw [Function.iterate_succ_apply]
      exact h2 j (by omega)

theorem OMA.solution : OMA.R_oeis_a014120_R1.H1 := by
  show OMA.S_oeis_a014120.HasPersistence OMA.S_oeis_a014120.N21 21
  unfold OMA.S_oeis_a014120.HasPersistence
  rw [oma_G_eq]
  exact oma_check_spec 21 _ (by decide +kernel)
