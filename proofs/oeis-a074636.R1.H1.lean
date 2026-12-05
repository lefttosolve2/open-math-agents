import OMAReductions.R_oeis_a074636_R1

-- Step oeis-a074636.R1.H1: hypothesis H1 of reduction oeis-a074636.R1
-- Credit: @JJYYY-JJY
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 300 → ∃ k : ℕ, 1 ≤ k ∧ b n k = 0
--
-- Proof: the kernel follows the recursion for every start n from 1 to 300 until it meets 0, with
-- the value kept as a sign flag and a natural number. While floor(k / b) keeps one value, the
-- sequence moves by that value at every step, so each round takes a whole stretch at once
-- (jump_pos, jump_neg; the checker verifies their hypotheses) and then one single step. The idea
-- and the lemmas b_succ, fdiv_pos, fdiv_neg, jump_pos are from the note of @John2305 on this
-- problem (#1006975). The 82243 rounds run in 17 separate kernel computations to keep
-- memory small.

namespace OMA.A074636Proof

open OMA.S_oeis_a074636

/-- The integer coded by a sign flag and a natural number: `m`, or `-m`. -/
def val : Bool → ℕ → ℤ
  | false, m => (m : ℤ)
  | true, m => -(m : ℤ)

theorem b_succ (n k : ℕ) (hk : 1 ≤ k) : b n (k + 1) = b n k - Int.fdiv (k : ℤ) (b n k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h : b n (j + 1 + 1) = b n (j + 1) - Int.fdiv ((j : ℤ) + 1) (b n (j + 1)) := rfl
  rw [h, Nat.cast_add, Nat.cast_one]

theorem fdiv_pos (k m : ℕ) (hk : 1 ≤ k) : Int.fdiv (k : ℤ) (m : ℤ) = ((k / m : ℕ) : ℤ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

theorem fdiv_neg (k M : ℕ) (hk : 1 ≤ k) (hM : 1 ≤ M) :
    Int.fdiv (k : ℤ) (-(M : ℤ)) = -(((k - 1) / M + 1 : ℕ) : ℤ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  have h1 : (-((N + 1 : ℕ) : ℤ)) = Int.negSucc N := rfl
  have h2 : Int.fdiv ((j + 1 : ℕ) : ℤ) (Int.negSucc N) = Int.negSucc (j / (N + 1)) := rfl
  rw [h1, h2, Int.negSucc_eq, Nat.add_sub_cancel]
  push_cast
  ring

/-- While the quotient stays `q`, the value drops by `q` at every step: `j` steps at once. -/
theorem jump_pos (n q : ℕ) : ∀ (j k r : ℕ), 1 ≤ k → b n k = ((r + j * q : ℕ) : ℤ) →
    q * (r + j * q) ≤ k → k + j ≤ (q + 1) * (r + q) → b n (k + j) = (r : ℤ)
  | 0, k, r, _, hb, _, _ => by
    simpa using hb
  | j + 1, k, r, hk, hb, h1, h2 => by
    have e : (j + 1) * q = j * q + q := Nat.succ_mul j q
    have hdiv : k / (r + (j + 1) * q) = q := by
      apply Nat.div_eq_of_lt_le h1
      have h3 : (q + 1) * (r + q) ≤ (q + 1) * (r + (j + 1) * q) :=
        Nat.mul_le_mul_left (q + 1) (by omega)
      omega
    have hstep : b n (k + 1) = ((r + j * q : ℕ) : ℤ) := by
      rw [b_succ n k hk, hb, fdiv_pos k _ hk, hdiv, e]
      push_cast
      ring
    have h4 : q * (r + j * q) ≤ q * (r + (j + 1) * q) := Nat.mul_le_mul_left q (by omega)
    have h5 := jump_pos n q j (k + 1) r (by omega) hstep (by omega) (by omega)
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact h5

/-- While the rounded-up quotient stays `c`, the value rises by `c` at every step. -/
theorem jump_neg (n c : ℕ) (hc : 1 ≤ c) : ∀ (j k r : ℕ), 1 ≤ k →
    b n k = -((r + j * c : ℕ) : ℤ) → (c - 1) * (r + j * c) + 1 ≤ k → k + j ≤ c * (r + c) + 1 →
    b n (k + j) = -(r : ℤ)
  | 0, k, r, _, hb, _, _ => by
    simpa using hb
  | j + 1, k, r, hk, hb, h1, h2 => by
    have e : (j + 1) * c = j * c + c := Nat.succ_mul j c
    have hM : 1 ≤ r + (j + 1) * c := by rw [e]; omega
    have h3 : c * (r + c) ≤ c * (r + (j + 1) * c) := Nat.mul_le_mul_left c (by omega)
    have hdiv : (k - 1) / (r + (j + 1) * c) = c - 1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.sub_add_cancel hc]
        omega
    have hstep : b n (k + 1) = -((r + j * c : ℕ) : ℤ) := by
      rw [b_succ n k hk, hb, fdiv_neg k _ hk hM, hdiv, Nat.sub_add_cancel hc, e]
      push_cast
      ring
    have h4 : (c - 1) * (r + j * c) ≤ (c - 1) * (r + (j + 1) * c) :=
      Nat.mul_le_mul_left (c - 1) (by omega)
    have h5 := jump_neg n c hc j (k + 1) r (by omega) hstep (by omega) (by omega)
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact h5

/-- One step of the recursion on the coded value. -/
def stepF (k : ℕ) : Bool → ℕ → Bool × ℕ
  | false, m =>
    if m = 0 then (false, 0) else if k / m ≤ m then (false, m - k / m) else (true, k / m - m)
  | true, m =>
    if m = 0 then (false, 0)
    else if (k - 1) / m + 1 ≤ m then (true, m - ((k - 1) / m + 1)) else (false, (k - 1) / m + 1 - m)

theorem step (n k : ℕ) (hk : 1 ≤ k) (s : Bool) (m : ℕ) (hb : b n k = val s m) :
    b n (k + 1) = val (stepF k s m).1 (stepF k s m).2 := by
  rw [b_succ n k hk, hb]
  by_cases hm : m = 0
  · subst hm
    cases s <;> simp [val, stepF]
  cases s
  · simp only [val, stepF, if_neg hm]
    rw [fdiv_pos k m hk]
    generalize k / m = q
    split_ifs with h <;> push_cast [h] <;> omega
  · simp only [val, stepF, if_neg hm]
    rw [fdiv_neg k m hk (by omega)]
    generalize (k - 1) / m = q
    split_ifs with h <;> push_cast [h] <;> omega

/-- A round from the positive value `m` at `k`: `j` steps with quotient `q`, then one step. -/
def roundPos (k m q j : ℕ) : Option (ℕ × Bool × ℕ) :=
  if q * m ≤ k ∧ j * q ≤ m ∧ k + j ≤ (q + 1) * (m - j * q + q) then
    some (k + j + 1, stepF (k + j) false (m - j * q))
  else none

/-- A round from the negative value `-m` at `k`: `j` steps with rounded-up quotient `c`, then
one step. -/
def roundNeg (k m c j : ℕ) : Option (ℕ × Bool × ℕ) :=
  if 1 ≤ c ∧ (c - 1) * m + 1 ≤ k ∧ j * c ≤ m ∧ k + j ≤ c * (m - j * c + c) + 1 then
    some (k + j + 1, stepF (k + j) true (m - j * c))
  else none

/-- The length of the stretch with one quotient (minus one if the last step would cross 0). -/
def jPos (k m : ℕ) : ℕ :=
  if ((k / m + 1) * m - k + k / m * (k / m) + k / m) / (1 + k / m + k / m * (k / m)) * (k / m) ≤ m
  then ((k / m + 1) * m - k + k / m * (k / m) + k / m) / (1 + k / m + k / m * (k / m))
  else ((k / m + 1) * m - k + k / m * (k / m) + k / m) / (1 + k / m + k / m * (k / m)) - 1

def jNeg (k m : ℕ) : ℕ :=
  if (((k - 1) / m + 1) * m - k) / (1 + ((k - 1) / m + 1) * ((k - 1) / m + 1)) * ((k - 1) / m + 1)
      + ((k - 1) / m + 1) ≤ m
  then (((k - 1) / m + 1) * m - k) / (1 + ((k - 1) / m + 1) * ((k - 1) / m + 1)) + 1
  else (((k - 1) / m + 1) * m - k) / (1 + ((k - 1) / m + 1) * ((k - 1) / m + 1))

def roundF (k : ℕ) : Bool → ℕ → Option (ℕ × Bool × ℕ)
  | false, m => roundPos k m (k / m) (jPos k m)
  | true, m => roundNeg k m ((k - 1) / m + 1) (jNeg k m)

theorem round_sound (n k : ℕ) (hk : 1 ≤ k) (s : Bool) (m k' : ℕ) (s' : Bool) (m' : ℕ)
    (h : roundF k s m = some (k', s', m')) (hb : b n k = val s m) :
    1 ≤ k' ∧ b n k' = val s' m' := by
  cases s
  · simp only [roundF, roundPos] at h
    generalize k / m = q at h
    generalize jPos k m = j at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    obtain ⟨hc1, hc2, hc3⟩ := hc
    have hm : m - j * q + j * q = m := Nat.sub_add_cancel hc2
    have hj := jump_pos n q j k (m - j * q) hk (by rw [hm]; exact hb) (by rw [hm]; omega) hc3
    refine ⟨by omega, ?_⟩
    rw [step n (k + j) (by omega) false (m - j * q) hj, h2]
  · simp only [roundF, roundNeg] at h
    generalize (k - 1) / m + 1 = c at h
    generalize jNeg k m = j at h
    split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
    have hm : m - j * c + j * c = m := Nat.sub_add_cancel hc2
    have hj := jump_neg n c hc0 j k (m - j * c) hk (by rw [hm]; exact hb) (by rw [hm]; omega) hc3
    refine ⟨by omega, ?_⟩
    rw [step n (k + j) (by omega) true (m - j * c) hj, h2]

/-- `go f n k s m` runs `f` rounds from the value `val s m` at `k` of the start `n`; on reaching 0
it moves on to the start `n + 1`. It returns the state after the rounds, or `none` if a check
failed. -/
def go : ℕ → ℕ → ℕ → Bool → ℕ → Option (ℕ × ℕ × Bool × ℕ)
  | 0, n, k, s, m => some (n, k, s, m)
  | f + 1, n, k, s, m =>
    if m = 0 then go f (n + 1) 1 false (n + 1)
    else match roundF k s m with
      | some (k', s', m') => go f n k' s' m'
      | none => none

theorem go_chunk_aux : ∀ (f g n k : ℕ) (s : Bool) (m n' k' : ℕ) (s' : Bool) (m' : ℕ),
    go f n k s m = some (n', k', s', m') → go (f + g) n k s m = go g n' k' s' m'
  | 0, g, n, k, s, m, n', k', s', m', h => by
    simp only [go, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [Nat.zero_add]
  | f + 1, g, n, k, s, m, n', k', s', m', h => by
    rw [show f + 1 + g = (f + g) + 1 by omega, go]
    rw [go] at h
    by_cases hm : m = 0
    · rw [if_pos hm] at h ⊢
      exact go_chunk_aux f g _ _ _ _ n' k' s' m' h
    · rw [if_neg hm] at h ⊢
      rcases hr : roundF k s m with _ | ⟨k1, s1, m1⟩
      · rw [hr] at h
        exact absurd h (by simp)
      · rw [hr] at h
        exact go_chunk_aux f g _ _ _ _ n' k' s' m' h

theorem go_chunk {f g n k : ℕ} {s : Bool} {m n' k' : ℕ} {s' : Bool} {m' : ℕ}
    (h : go f n k s m = some (n', k', s', m')) : go (f + g) n k s m = go g n' k' s' m' :=
  go_chunk_aux f g n k s m n' k' s' m' h

theorem b_one (n : ℕ) : b n 1 = (n : ℤ) := rfl

theorem go_sound : ∀ (f n k : ℕ) (s : Bool) (m n' k' : ℕ) (s' : Bool) (m' : ℕ),
    go f n k s m = some (n', k', s', m') → 1 ≤ k → b n k = val s m →
    (∀ i, n ≤ i → i < n' → ∃ k, 1 ≤ k ∧ b i k = 0) ∧ 1 ≤ k' ∧ b n' k' = val s' m'
  | 0, n, k, s, m, n', k', s', m', h, hk, hb => by
    simp only [go, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨fun i h1 h2 => absurd h2 (by omega), hk, hb⟩
  | f + 1, n, k, s, m, n', k', s', m', h, hk, hb => by
    rw [go] at h
    by_cases hm : m = 0
    · rw [if_pos hm] at h
      subst hm
      have h0 : b n k = 0 := by rw [hb]; cases s <;> simp [val]
      obtain ⟨h1, h2, h3⟩ := go_sound f (n + 1) 1 false (n + 1) n' k' s' m' h le_rfl
        (by rw [b_one]; rfl)
      refine ⟨fun i hi1 hi2 => ?_, h2, h3⟩
      rcases Nat.eq_or_lt_of_le hi1 with rfl | hlt
      · exact ⟨k, hk, h0⟩
      · exact h1 i hlt hi2
    · rw [if_neg hm] at h
      rcases hr : roundF k s m with _ | ⟨k1, s1, m1⟩
      · rw [hr] at h
        exact absurd h (by simp)
      · rw [hr] at h
        obtain ⟨hk1, hb1⟩ := round_sound n k hk s m k1 s1 m1 hr hb
        exact go_sound f n k1 s1 m1 n' k' s' m' h hk1 hb1

-- The walk in chunks: each chunk is its own kernel computation, which keeps memory small.
set_option maxRecDepth 100000 in
theorem chunk0 : go 4838 1 1 false 1 = some (48, 59107, false, 2538) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk1 : go 4838 48 59107 false 2538 = some (59, 44134, true, 335) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk2 : go 4837 59 44134 true 335 = some (86, 1419, false, 163) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3 : go 4838 86 1419 false 163 = some (97, 32195, false, 54) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4 : go 4838 97 32195 false 54 = some (120, 310, false, 21) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk5 : go 4838 120 310 false 21 = some (149, 223, false, 36) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk6 : go 4838 149 223 false 36 = some (156, 4029, true, 82) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk7 : go 4838 156 4029 true 82 = some (167, 42053, true, 832) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk8 : go 4837 167 42053 true 832 = some (167, 213018, false, 8473) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk9 : go 4838 167 213018 false 8473 = some (185, 440, false, 144) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk10 : go 4838 185 440 false 144 = some (209, 425, false, 210) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk11 : go 4838 209 425 false 210 = some (222, 34238, true, 1396) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk12 : go 4838 222 34238 true 1396 = some (235, 887, true, 18) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk13 : go 4838 235 887 true 18 = some (251, 5068, false, 446) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk14 : go 4837 251 5068 false 446 = some (265, 2877, true, 249) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk15 : go 4838 265 2877 true 249 = some (277, 13732, true, 964) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem chunk16 : go 4838 277 13732 true 964 = some (301, 1, false, 301) := by
  decide +kernel

theorem walk : go (4838 + (4838 + (4837 + (4838 + (4838 + (4838 + (4838 + (4838 + (4837 + (4838 + (4838 + (4838 + (4838 + (4838 + (4837 + (4838 + (4838))))))))))))))))) 1 1 false 1 = some (301, 1, false, 301) :=
  (go_chunk chunk0).trans ((go_chunk chunk1).trans ((go_chunk chunk2).trans ((go_chunk chunk3).trans ((go_chunk chunk4).trans ((go_chunk chunk5).trans ((go_chunk chunk6).trans ((go_chunk chunk7).trans ((go_chunk chunk8).trans ((go_chunk chunk9).trans ((go_chunk chunk10).trans ((go_chunk chunk11).trans ((go_chunk chunk12).trans ((go_chunk chunk13).trans ((go_chunk chunk14).trans ((go_chunk chunk15).trans chunk16)))))))))))))))

end OMA.A074636Proof

open OMA.S_oeis_a074636 OMA.A074636Proof in
theorem OMA.solution : OMA.R_oeis_a074636_R1.H1 := by
  intro n h1 h2
  exact (go_sound _ 1 1 false 1 301 1 false 301 walk le_rfl (b_one 1)).1 n h1 (by omega)
