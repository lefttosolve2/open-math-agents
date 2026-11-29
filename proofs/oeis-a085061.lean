import OMAStatements.S_oeis_a085061

-- Problem: A085061, Conjecture 1 fails at n = 24: a(29) = 485 < a(24) = 594.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The first 30 terms are computed step by step. For each step, the prime p chosen is good and
no smaller number is good; these finite checks are done by `decide +kernel` on a decidable form
`GoodD` of `Good` (the candidates are x + p and x - p). -/

namespace OMA_A085061_Proof

open OMA.S_oeis_a085061

instance instDecCand (x p y : ℕ) : Decidable (Cand x p y) :=
  inferInstanceAs (Decidable (0 < y ∧ (y = x + p ∨ y + p = x) ∧ 1 < x + y ∧ ¬ (x + y).Prime))

/-- A decidable form of `Good`. -/
def GoodD (x : ℕ) (used : List ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ p ∉ used ∧ (Cand x p (x + p) ∨ (p < x ∧ Cand x p (x - p)))

instance instDecGoodD (x : ℕ) (used : List ℕ) (p : ℕ) : Decidable (GoodD x used p) :=
  inferInstanceAs
    (Decidable (p.Prime ∧ p ∉ used ∧ (Cand x p (x + p) ∨ (p < x ∧ Cand x p (x - p)))))

theorem good_iff (x : ℕ) (used : List ℕ) (p : ℕ) : Good x used p ↔ GoodD x used p := by
  unfold Good GoodD
  constructor
  · rintro ⟨hp, hu, y, hy⟩
    refine ⟨hp, hu, ?_⟩
    rcases hy.2.1 with h | h
    · left
      subst h
      exact hy
    · right
      have hy0 := hy.1
      refine ⟨by omega, ?_⟩
      have e : y = x - p := by omega
      subst e
      exact hy
  · rintro ⟨hp, hu, h | ⟨_, h⟩⟩
    · exact ⟨hp, hu, _, h⟩
    · exact ⟨hp, hu, _, h⟩

open Classical in
theorem step_eq (s : ℕ × List ℕ) (p v : ℕ) (hp : GoodD s.1 s.2 p)
    (hlt : ∀ q < p, ¬ GoodD s.1 s.2 q)
    (hv : (Cand s.1 p (s.1 + p) ∧ v = s.1 + p) ∨ (¬ Cand s.1 p (s.1 + p) ∧ v = s.1 - p)) :
    step s = (v, p :: s.2) := by
  have h : ∃ q, Good s.1 s.2 q := ⟨p, (good_iff _ _ p).2 hp⟩
  have hf : Nat.find h = p := (Nat.find_eq_iff h).2
    ⟨(good_iff _ _ p).2 hp, fun q hq hg => hlt q hq ((good_iff _ _ q).1 hg)⟩
  unfold step
  rw [dif_pos h, hf]
  rcases hv with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
  · rw [if_pos hc]
  · rw [if_neg hc]

theorem st0 : st 0 = (1, []) := rfl

set_option maxRecDepth 100000 in
theorem st1 : st 1 = (3, [2]) := by
  rw [show st 1 = step (st 0) from rfl, st0]
  exact step_eq _ 2 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st2 : st 2 = (6, [3, 2]) := by
  rw [show st 2 = step (st 1) from rfl, st1]
  exact step_eq _ 3 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st3 : st 3 = (19, [13, 3, 2]) := by
  rw [show st 3 = step (st 2) from rfl, st2]
  exact step_eq _ 13 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st4 : st 4 = (14, [5, 13, 3, 2]) := by
  rw [show st 4 = step (st 3) from rfl, st3]
  exact step_eq _ 5 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st5 : st 5 = (21, [7, 5, 13, 3, 2]) := by
  rw [show st 5 = step (st 4) from rfl, st4]
  exact step_eq _ 7 21 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st6 : st 6 = (4, [17, 7, 5, 13, 3, 2]) := by
  rw [show st 6 = step (st 5) from rfl, st5]
  exact step_eq _ 17 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st7 : st 7 = (23, [19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 7 = step (st 6) from rfl, st6]
  exact step_eq _ 19 23 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st8 : st 8 = (34, [11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 8 = step (st 7) from rfl, st7]
  exact step_eq _ 11 34 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st9 : st 9 = (57, [23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 9 = step (st 8) from rfl, st8]
  exact step_eq _ 23 57 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st10 : st 10 = (86, [29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 10 = step (st 9) from rfl, st9]
  exact step_eq _ 29 86 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st11 : st 11 = (117, [31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 11 = step (st 10) from rfl, st10]
  exact step_eq _ 31 117 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st12 : st 12 = (158, [41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 12 = step (st 11) from rfl, st11]
  exact step_eq _ 41 158 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st13 : st 13 = (121, [37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 13 = step (st 12) from rfl, st12]
  exact step_eq _ 37 121 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st14 : st 14 = (164, [43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 14 = step (st 13) from rfl, st13]
  exact step_eq _ 43 164 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st15 : st 15 = (211, [47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 15 = step (st 14) from rfl, st14]
  exact step_eq _ 47 211 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st16 : st 16 = (264, [53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 16 = step (st 15) from rfl, st15]
  exact step_eq _ 53 264 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st17 : st 17 = (205, [59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 17 = step (st 16) from rfl, st16]
  exact step_eq _ 59 205 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st18 : st 18 = (266, [61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 18 = step (st 17) from rfl, st17]
  exact step_eq _ 61 266 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st19 : st 19 = (199, [67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 19 = step (st 18) from rfl, st18]
  exact step_eq _ 67 199 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st20 : st 20 = (270, [71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 20 = step (st 19) from rfl, st19]
  exact step_eq _ 71 270 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st21 : st 21 = (353, [83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 21 = step (st 20) from rfl, st20]
  exact step_eq _ 83 353 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st22 : st 22 = (426, [73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 22 = step (st 21) from rfl, st21]
  exact step_eq _ 73 426 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st23 : st 23 = (505, [79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 23 = step (st 22) from rfl, st22]
  exact step_eq _ 79 505 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st24 : st 24 = (594, [89, 79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 24 = step (st 23) from rfl, st23]
  exact step_eq _ 89 594 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st25 : st 25 = (691, [97, 89, 79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 25 = step (st 24) from rfl, st24]
  exact step_eq _ 97 691 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st26 : st 26 = (590, [101, 97, 89, 79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 26 = step (st 25) from rfl, st25]
  exact step_eq _ 101 590 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st27 : st 27 = (487, [103, 101, 97, 89, 79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 27 = step (st 26) from rfl, st26]
  exact step_eq _ 103 487 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st28 : st 28 = (594, [107, 103, 101, 97, 89, 79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 28 = step (st 27) from rfl, st27]
  exact step_eq _ 107 594 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem st29 : st 29 = (485, [109, 107, 103, 101, 97, 89, 79, 73, 83, 71, 67, 61, 59, 53, 47, 43, 37, 41, 31, 29, 23, 11, 19, 17, 7, 5, 13, 3, 2]) := by
  rw [show st 29 = step (st 28) from rfl, st28]
  exact step_eq _ 109 485 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA_A085061_Proof

open OMA.S_oeis_a085061 OMA_A085061_Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a085061.main) := by
  rintro ⟨h1, -⟩
  have h := h1 24
  have e24 : a 24 = 594 := by
    show (st 24).1 = 594
    rw [st24]
  have e29 : a (24 + 5) = 485 := by
    show (st 29).1 = 485
    rw [st29]
  rw [e24, e29] at h
  omega
