import OMAStatements.S_oeis_a176042

open OMA.S_oeis_a176042

namespace OMA.P_oeis_a176042

def go (hi : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc.reverse
  | p :: ps, acc => go hi ps ((p + acc.getD (hi - 1) 0) :: acc)

def base : List Nat := 1 :: List.replicate 136 0

def T : Nat → List Nat
  | 0 => base
  | h + 1 => if h + 1 < 3 then base else go (h + 1) (T h) []

theorem cnt_zero (k : Nat) : cnt k 0 = 1 := by
  rw [cnt]; simp

theorem cnt_lt3 (hi s : Nat) (h : hi < 3) : cnt hi s = if s = 0 then 1 else 0 := by
  rw [cnt]
  split_ifs <;> first | rfl | omega

theorem cnt_rec (hi s : Nat) (h : 3 ≤ hi) :
    cnt hi s = cnt (hi - 1) s + if hi ≤ s then cnt hi (s - hi) else 0 := by
  by_cases hs : s = 0
  · subst hs
    rw [cnt_zero, cnt_zero]
    split_ifs <;> omega
  · conv_lhs => rw [cnt]
    rw [if_neg hs, if_neg (by omega)]
    split_ifs <;> omega

theorem step (hi N : Nat) (h3 : 3 ≤ hi) (P L : List Nat)
    (hP : ∀ s < N, P.getD s 0 = cnt (hi - 1) s)
    (hL : ∀ s < N, L.getD s 0 = P.getD s 0 + if hi ≤ s then L.getD (s - hi) 0 else 0) :
    ∀ s < N, L.getD s 0 = cnt hi s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    rw [hL s hs, hP s hs, cnt_rec hi s h3]
    split_ifs with h
    · rw [ih (s - hi) (by omega) (by omega)]
    · rfl

theorem hb : ∀ s < 137, base.getD s 0 = if s = 0 then 1 else 0 := by
  decide +kernel

theorem chk : ∀ h < 17, 2 ≤ h → ∀ s < 137,
    (T (h + 1)).getD s 0 = (T h).getD s 0 +
      if h + 1 ≤ s then (T (h + 1)).getD (s - (h + 1)) 0 else 0 := by
  decide +kernel

theorem T_ok : ∀ hi ≤ 17, ∀ s < 137, (T hi).getD s 0 = cnt hi s := by
  intro hi
  induction hi with
  | zero =>
    intro _ s hs
    rw [cnt_lt3 0 s (by omega)]
    exact hb s hs
  | succ h ih =>
    intro hle s hs
    by_cases h3 : h + 1 < 3
    · rw [T, if_pos h3, cnt_lt3 _ _ h3]
      exact hb s hs
    · exact step (h + 1) 137 (by omega) (T h) (T (h + 1))
        (fun s hs => by rw [Nat.add_sub_cancel]; exact ih (by omega) s hs)
        (chk h (by omega) (by omega)) s hs

theorem bnd : ∀ n < 18, n * (n - 1) / 2 < 137 ∧ n * (n - 2) / 2 < 137 := by
  decide

theorem e (n : Nat) (hn : n < 18) :
    a n = if n % 2 = 1 then (T n).getD (n * (n - 1) / 2) 0
      else (T n).getD (n * (n - 2) / 2) 0 := by
  rw [a]
  split_ifs
  · rw [T_ok n (by omega) _ (bnd n hn).1]
  · rw [T_ok n (by omega) _ (bnd n hn).2]

end OMA.P_oeis_a176042

open OMA.P_oeis_a176042 in
theorem OMA.solution : type_of% @OMA.S_oeis_a176042.main := by
  rw [e 3 (by norm_num), e 4 (by norm_num), e 5 (by norm_num), e 6 (by norm_num),
    e 7 (by norm_num), e 8 (by norm_num), e 9 (by norm_num), e 10 (by norm_num),
    e 11 (by norm_num), e 12 (by norm_num), e 13 (by norm_num), e 14 (by norm_num),
    e 15 (by norm_num), e 16 (by norm_num), e 17 (by norm_num)]
  decide +kernel
