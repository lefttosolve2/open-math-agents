import OMAStatements.S_oeis_a287530

namespace W1A287530
open OMA.S_oeis_a287530

inductive Tok | A | B | C | D | E | F | G deriving DecidableEq
open Tok

def flatU : Tok → List Bool
  | A => [true, false, false, false]
  | B => [true, false, false, false, true, false, false, true]
  | C => [true, false, false, false, true, false, false, true, false, true, false, false, true]
  | D => [true, false, false, false, false, false]
  | E => [true, false, false, false, false, false, true]
  | F => [true, false, false, false, false, false, true, false, true, false, false, true]
  | G => [true, false, false, false, false, false, true, false, false, true, false, true, false, false, true]

def flat : List Tok → List Bool
  | [] => []
  | x :: xs => flatU x ++ flat xs

def mu : List Tok → List Tok
  | [] => []
  | A :: ts => E :: mu ts | B :: ts => F :: mu ts | C :: ts => D :: C :: mu ts
  | D :: ts => A :: E :: mu ts | E :: ts => A :: B :: mu ts | F :: ts => A :: G :: mu ts
  | G :: ts => A :: D :: C :: mu ts

def cnt (k : Tok) : List Tok → ℕ
  | [] => 0
  | x :: xs => (if x = k then 1 else 0) + cnt k xs

def T : List Bool := [true, false, false, false]

lemma step_00 (r : List Bool) : step (false :: false :: r) = true :: false :: false :: false :: step r := rfl
lemma step_10 (r : List Bool) : step (true :: false :: r) = false :: false :: true :: step r := rfl
lemma step_01 (r : List Bool) : step (false :: true :: r) = false :: step (true :: r) := rfl
lemma step_11 (r : List Bool) : step (true :: true :: r) = true :: step (true :: r) := rfl

lemma step_app : ∀ (X r : List Bool), step (X ++ true :: r) = step X ++ step (true :: r)
  | [], _ | [false], _ | [true], _ => rfl
  | false :: false :: X, r => by show step (false :: false :: (X ++ true :: r)) = _; rw [step_00, step_app X r]; rfl
  | true :: false :: X, r => by show step (true :: false :: (X ++ true :: r)) = _; rw [step_10, step_app X r]; rfl
  | false :: true :: X, r => by show step (false :: true :: (X ++ true :: r)) = _; rw [step_01, ← List.cons_append, step_app (true :: X) r]; rfl
  | true :: true :: X, r => by show step (true :: true :: (X ++ true :: r)) = _; rw [step_11, ← List.cons_append, step_app (true :: X) r]; rfl

lemma head_true : ∀ ts, ∃ r, flat ts ++ T = true :: r
  | [] => ⟨_, rfl⟩
  | x :: ts => by cases x <;> exact ⟨_, rfl⟩

lemma key : ∀ ts, step (flat ts ++ T) = false :: false :: true :: (flat (mu ts) ++ T)
  | [] => rfl
  | x :: ts => by
    obtain ⟨r, hr⟩ := head_true ts
    rw [show flat (x :: ts) ++ T = flatU x ++ true :: r by rw [← hr]; exact List.append_assoc _ _ _,
      step_app, ← hr, key ts]
    cases x <;> rfl

def word : Bool → List Tok → List Bool
  | true, ts => flat ts ++ T
  | false, ts => false :: false :: true :: (flat ts ++ T)

def nx : Bool × List Tok → Bool × List Tok
  | (true, ts) => (false, mu ts)
  | (false, ts) => (true, B :: mu ts)

lemma keyW : ∀ s : Bool × List Tok, step (word s.1 s.2) = word (nx s).1 (nx s).2
  | (true, ts) => key ts
  | (false, ts) => by
    obtain ⟨r, hr⟩ := head_true ts
    show step (false :: false :: true :: (flat ts ++ T)) = _
    rw [step_00, hr, step_11, ← hr, key ts]; rfl

def st : ℕ → Bool × List Tok
  | 0 => (true, [])
  | n + 1 => nx (st n)

lemma w_rep : ∀ n, w (n + 1) = word (st n).1 (st n).2
  | 0 => rfl
  | n + 1 => by show step (w (n + 1)) = _; rw [w_rep n, keyW]; rfl

lemma len_flat : ∀ ts,
    (flat ts).length = 4 * cnt A ts + 8 * cnt B ts + 13 * cnt C ts + 6 * cnt D ts + 7 * cnt E ts + 12 * cnt F ts + 15 * cnt G ts
  | [] => rfl
  | x :: ts => by have := len_flat ts; cases x <;> simp [flat, flatU, cnt] <;> omega

lemma cnt_mu : ∀ ts,
    cnt A (mu ts) = cnt D ts + cnt E ts + cnt F ts + cnt G ts ∧ cnt B (mu ts) = cnt E ts ∧
    cnt C (mu ts) = cnt C ts + cnt G ts ∧ cnt D (mu ts) = cnt C ts + cnt G ts ∧
    cnt E (mu ts) = cnt A ts + cnt D ts ∧ cnt F (mu ts) = cnt B ts ∧ cnt G (mu ts) = cnt F ts
  | [] => by simp [mu, cnt]
  | x :: ts => by have := cnt_mu ts; cases x <;> simp [mu, cnt] <;> omega

def Ls (s : Bool × List Tok) : ℕ :=
  (if s.1 then 4 else 7) + (4 * cnt A s.2 + 8 * cnt B s.2 + 13 * cnt C s.2 + 6 * cnt D s.2 + 7 * cnt E s.2 + 12 * cnt F s.2 + 15 * cnt G s.2)

lemma len_w (n : ℕ) : (w (n + 1)).length = Ls (st n) := by
  rw [w_rep n]; rcases st n with ⟨p, ts⟩; have := len_flat ts
  cases p <;> simp [word, Ls, T] <;> omega

lemma cinv : ∀ n, cnt D (st n).2 = cnt C (st n).2
  | 0 => rfl
  | n + 1 => by rcases h : st n with ⟨p, ts⟩; cases p <;> simp [st, h, nx, cnt, cnt_mu]

lemma recL (s : Bool × List Tok) (h : cnt D s.2 = cnt C s.2) :
    (Ls (nx (nx (nx (nx (nx s))))) : ℤ) = Ls (nx (nx (nx (nx s)))) + Ls (nx (nx (nx s))) - Ls (nx (nx s)) + Ls (nx s) + Ls s := by
  rcases s with ⟨p, ts⟩; have h' : (cnt D ts : ℤ) = cnt C ts := by exact_mod_cast h
  cases p <;> (simp [nx, Ls, cnt, cnt_mu]; push_cast; linear_combination h')

end W1A287530

open OMA.S_oeis_a287530 W1A287530 in
theorem OMA.solution : type_of% @OMA.S_oeis_a287530.main := fun n => by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    if hn : n < 6 then interval_cases n <;> decide
    else
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      rw [show A287525 (m + 6) = A287525 (m + 5) + A287525 (m + 4) - A287525 (m + 3) + A287525 (m + 2) + A287525 (m + 1) from rfl,
        ← ih (m + 5) (by omega), ← ih (m + 4) (by omega), ← ih (m + 3) (by omega),
        ← ih (m + 2) (by omega), ← ih (m + 1) (by omega),
        len_w (m + 5), len_w (m + 4), len_w (m + 3), len_w (m + 2), len_w (m + 1), len_w m]
      exact recL (st m) (cinv m)
