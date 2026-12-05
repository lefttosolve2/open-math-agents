import OMAReductions.R_oeis_a003313_R1

-- Step oeis-a003313.R1.H1: hypothesis H1 of reduction oeis-a003313.R1
-- Credit: @markgoho
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 31 → ∀ (r : ℕ) (c : ℕ → ℕ), IsAdditionChain n r c →     Nat.log 2 n + Nat.clog 2 (binaryWeight n) ≤ r
--
-- Method: the bound is at most 7 on this range, so only chains of length at most 6 matter.
-- Every chain prefix c 0, ..., c r is one of the finitely many lists in `reach r`, and the
-- kernel checks that no sum of two entries of such a list has a bound above r + 1.

namespace OMA.A003313H1

open OMA.S_oeis_a003313

/-- `Nat.log 2 n + Nat.clog 2 (binaryWeight n)` for `n ≤ 31`. -/
def T (n : ℕ) : ℕ :=
  [0, 0, 1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 4, 5, 5, 5, 4, 5, 5, 6, 5, 6, 6, 6, 5, 6, 6, 6, 6, 6,
    6, 7].getD n 0

/-- All ways to append the sum of two entries. -/
def ext (l : List ℕ) : List (List ℕ) :=
  l.flatMap fun x => l.map fun y => (x + y) :: l

/-- All lists `[c r, ..., c 0]` with `c 0 = 1` and every later entry a sum of two earlier ones. -/
def reach : ℕ → List (List ℕ)
  | 0 => [[1]]
  | r + 1 => (reach r).flatMap ext

def chk (r : ℕ) : Bool :=
  (reach r).all fun l => l.all fun x => l.all fun y => decide (T (x + y) ≤ r + 1)

/-- The chain prefix, newest first. -/
def L (c : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [c 0]
  | i + 1 => c (i + 1) :: L c i

lemma mem_L (c : ℕ → ℕ) : ∀ i j : ℕ, j ≤ i → c j ∈ L c i := by
  intro i
  induction i with
  | zero => intro j hj; have : j = 0 := by omega
            subst this; simp [L]
  | succ i ih =>
    intro j hj
    rcases Nat.lt_or_ge j (i + 1) with h | h
    · simp only [L, List.mem_cons]; exact Or.inr (ih j (by omega))
    · have : j = i + 1 := by omega
      subst this; simp [L]

lemma L_mem_reach (c : ℕ → ℕ) (h0 : c 0 = 1) : ∀ r : ℕ,
    (∀ i, 1 ≤ i → i ≤ r → ∃ j < i, ∃ k < i, c i = c j + c k) → L c r ∈ reach r := by
  intro r
  induction r with
  | zero => intro _; simp [L, reach, h0]
  | succ r ih =>
    intro h
    have hr := ih (fun i h1 h2 => h i h1 (by omega))
    obtain ⟨j, hj, k, hk, he⟩ := h (r + 1) (by omega) le_rfl
    simp only [reach, List.mem_flatMap]
    refine ⟨L c r, hr, ?_⟩
    simp only [ext, List.mem_flatMap, List.mem_map]
    exact ⟨c j, mem_L c r j (by omega), c k, mem_L c r k (by omega), by simp [L, he]⟩

lemma chk_all : ∀ r : ℕ, r < 6 → chk r = true := by
  intro r hr
  interval_cases r <;> decide +kernel

lemma T_le : ∀ n : ℕ, n ≤ 31 → T n ≤ 7 := by
  intro n hn
  interval_cases n <;> decide

lemma T_eq : ∀ n : ℕ, 1 ≤ n → n ≤ 31 →
    Nat.log 2 n + Nat.clog 2 (binaryWeight n) = T n := by
  intro n h1 hn
  interval_cases n <;> simp [binaryWeight, T] <;> decide

end OMA.A003313H1

open OMA.A003313H1 OMA.S_oeis_a003313

theorem OMA.solution : OMA.R_oeis_a003313_R1.H1 := by
  intro n hn1 hn31 r c h
  obtain ⟨h0, hr, hstep⟩ := h
  rw [T_eq n hn1 hn31]
  rcases Nat.lt_or_ge r 7 with hlt | hge
  · cases r with
    | zero =>
      have : n = 1 := by rw [← hr, h0]
      subst this
      decide
    | succ r =>
      have hmem := L_mem_reach c h0 r (fun i h1 h2 => hstep i h1 (by omega))
      obtain ⟨j, hj, k, hk, he⟩ := hstep (r + 1) (by omega) le_rfl
      have hc := chk_all r (by omega)
      simp only [chk, List.all_eq_true, decide_eq_true_eq] at hc
      have := hc _ hmem _ (mem_L c r j (by omega)) _ (mem_L c r k (by omega))
      rw [← hr, he]
      exact this
  · exact (T_le n hn31).trans hge
