import OMAReductions.R_oeis_a167495_R1

/-!
Proof of `OMA.R_oeis_a167495_R1.H1`: for every `n` with `1 ≤ n ≤ 3000`, if `d n > 3` is a strict
record of `d m = a (m + 1) - a m` for `1 ≤ m < n`, then `d n` and `d n - 2` are both prime.
We evaluate the sequence in linear time via a state accumulator and check primality only at records.
-/

open OMA.S_oeis_a167495

private def aNext167 (k prev : ℕ) : ℕ :=
  if (k + 2) % 2 = 1 then prev + Nat.gcd (k + 2) prev else prev + Nat.gcd k prev

private lemma a_succ_succ (k : ℕ) : a (k + 2) = aNext167 k (a (k + 1)) := rfl

private def state167 : ℕ → ℕ × List ℕ
  | 0 => (2, [])
  | m + 1 =>
      let st := state167 m
      let nxt := aNext167 m st.1
      (nxt, (nxt - st.1) :: st.2)

private lemma state167_fst (m : ℕ) : (state167 m).1 = a (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [state167]
      rw [ih, ← a_succ_succ]

private lemma state167_snd_length (m : ℕ) : (state167 m).2.length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [state167] using ih

private lemma state167_rev_getElem? (m k : ℕ) (hk : k < m) :
    (state167 m).2.reverse[k]? = some (d (k + 1)) := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
      simp only [state167, List.reverse_cons]
      have hlen : (state167 m).2.reverse.length = m := by
        simpa using state167_snd_length m
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · rw [List.getElem?_append_left (by omega)]
        exact ih k hlt
      · rw [List.getElem?_append_right (by omega)]
        simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq]
        rw [state167_fst, ← a_succ_succ]
        rfl

private def scanOk167 : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, mx =>
      (if decide (mx < x ∧ 3 < x) then decide (Nat.Prime x ∧ Nat.Prime (x - 2)) else true) &&
        scanOk167 xs (max mx x)

private lemma scanOk167_sound (xs : List ℕ) (mx k : ℕ) (hk : k < xs.length)
    (hok : scanOk167 xs mx = true)
    (hrec : ∀ j x, j < k → xs[j]? = some x → ∀ y, xs[k]? = some y → x < y)
    (y : ℕ) (hy : xs[k]? = some y) (hmx : mx < y) (h3 : 3 < y) :
    Nat.Prime y ∧ Nat.Prime (y - 2) := by
  induction xs generalizing mx k with
  | nil => simp at hk
  | cons x xs ih =>
      simp only [scanOk167, Bool.and_eq_true] at hok
      rcases hok with ⟨hhead, htail⟩
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
          subst hy
          simp only [hmx, h3, and_self, decide_true, ↓reduceIte, decide_eq_true_eq] at hhead
          exact hhead
      | succ k =>
          simp only [List.getElem?_cons_succ] at hy
          have hk' : k < xs.length := by simpa using hk
          have hxy : x < y := hrec 0 x (Nat.zero_lt_succ k) rfl y hy
          have hmax : max mx x < y := max_lt hmx hxy
          refine ih (max mx x) k hk' htail ?_ hy hmax
          intro j a hj ha z hz
          exact hrec (j + 1) a (Nat.succ_lt_succ hj) (by simpa using ha) z hz

private def check167 : Bool :=
  scanOk167 (state167 3000).2.reverse 0

private lemma check167_ok : check167 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a167495_R1.H1 := by
  intro n hn1 hn3000 hrec h3
  have hlen : (state167 3000).2.reverse.length = 3000 := by
    simpa using state167_snd_length 3000
  have hn_idx : n - 1 < (state167 3000).2.reverse.length := by omega
  have hget : (state167 3000).2.reverse[n - 1]? = some (d n) := by
    have := state167_rev_getElem? 3000 (n - 1) (by omega)
    simpa [Nat.sub_add_cancel hn1] using this
  refine scanOk167_sound (state167 3000).2.reverse 0 (n - 1) hn_idx check167_ok ?_ (d n) hget
    (by omega) h3
  intro j x hj hx y hy
  rw [hget] at hy
  injection hy with hy'
  subst hy'
  have hj_lt : j < 3000 := by omega
  have hgetj := state167_rev_getElem? 3000 j hj_lt
  rw [hgetj] at hx
  injection hx with hx'
  subst hx'
  exact hrec (j + 1) (by omega) (by omega)
