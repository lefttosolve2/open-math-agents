import OMAStatements.S_oeis_a288468
import Mathlib

-- Problem: A288468: Positions of 1 in A288466; complement of A288467.
-- Upstream: formal-conjectures statements/oeis-a288468.lean:0 (declaration OMA.S_oeis_a288468.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! In every output of `step` a letter 1 is followed by a 0 or ends the word: the blocks 0101 and
010 and the copied letters all start with a letter other than 1. So no two adjacent letters of W
are 1 (they would be adjacent letters of a late odd iterate). If W has infinitely many 1's, the
positions of consecutive 1's differ by at least 2, so a(n) >= 2n - 1 and a(n)/n >= 1.9 for
n >= 10, which is not compatible with a(n)/n -> m < 1.77. If W has finitely many 1's, then
a(n) = 1 for all large n and a(n)/n -> 0. Either way the conjectured limit is impossible.
The induction principle `step_rec` is reused from the merged proof proofs/oeis-a287183.lean on main
(whose mapping 00 -> 0010, 1 -> 00 has the same left-hand sides). -/

namespace OMA.P_oeis_a288468

open OMA.S_oeis_a288468 Filter Topology

/-- Induction along the cases of `step`. -/
theorem step_rec {P : List ℕ → Prop} (h0 : P []) (h00 : ∀ l, P l → P (0 :: 0 :: l))
    (h1 : ∀ l, P l → P (1 :: l)) (hz : P [0])
    (hzy : ∀ y l, P ((y + 1) :: l) → P (0 :: (y + 1) :: l))
    (hx : ∀ x l, P l → P ((x + 2) :: l)) : ∀ u, P u := by
  have key : ∀ n, ∀ u : List ℕ, u.length ≤ n → P u := by
    intro n
    induction n with
    | zero =>
      intro u hu
      cases u with
      | nil => exact h0
      | cons x l => simp at hu
    | succ n ih =>
      intro u hu
      rcases u with _ | ⟨x, l⟩
      · exact h0
      · simp only [List.length_cons] at hu
        rcases x with _ | _ | x
        · rcases l with _ | ⟨y, l⟩
          · exact hz
          · rcases y with _ | y
            · exact h00 l (ih l (by simp at hu; omega))
            · exact hzy y l (ih _ (by simpa using hu))
        · exact h1 l (ih l (by omega))
        · exact hx x l (ih l (by omega))
  exact fun u => key u.length u le_rfl

theorem step_head (u : List ℕ) : (step u).getD 0 0 ≠ 1 := by
  refine step_rec (P := fun u => (step u).getD 0 0 ≠ 1) ?_ ?_ ?_ ?_ ?_ ?_ u
  · show ([] : List ℕ).getD 0 0 ≠ 1
    simp
  · intro l _
    show (0 :: 1 :: 0 :: 1 :: step l).getD 0 0 ≠ 1
    simp
  · intro l _
    show (0 :: 1 :: 0 :: step l).getD 0 0 ≠ 1
    simp
  · show ([0] : List ℕ).getD 0 0 ≠ 1
    simp
  · intro y l _
    show (0 :: step ((y + 1) :: l)).getD 0 0 ≠ 1
    simp
  · intro x l _
    show ((x + 2) :: step l).getD 0 0 ≠ 1
    simp only [List.getD_cons_zero]
    omega

theorem step_no11 (u : List ℕ) :
    ∀ j, ¬ ((step u).getD j 0 = 1 ∧ (step u).getD (j + 1) 0 = 1) := by
  refine step_rec (P := fun u => ∀ j, ¬ ((step u).getD j 0 = 1 ∧ (step u).getD (j + 1) 0 = 1))
    ?_ ?_ ?_ ?_ ?_ ?_ u
  · intro j
    show ¬ (([] : List ℕ).getD j 0 = 1 ∧ ([] : List ℕ).getD (j + 1) 0 = 1)
    simp
  · intro l ih j
    show ¬ ((0 :: 1 :: 0 :: 1 :: step l).getD j 0 = 1 ∧
      (0 :: 1 :: 0 :: 1 :: step l).getD (j + 1) 0 = 1)
    rcases j with _ | _ | _ | _ | j
    · simp
    · simp
    · simp
    · have := step_head l
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      tauto
    · simp only [List.getD_cons_succ]
      exact ih j
  · intro l ih j
    show ¬ ((0 :: 1 :: 0 :: step l).getD j 0 = 1 ∧ (0 :: 1 :: 0 :: step l).getD (j + 1) 0 = 1)
    rcases j with _ | _ | _ | j
    · simp
    · simp
    · simp
    · simp only [List.getD_cons_succ]
      exact ih j
  · intro j
    show ¬ (([0] : List ℕ).getD j 0 = 1 ∧ ([0] : List ℕ).getD (j + 1) 0 = 1)
    rcases j with _ | j <;> simp
  · intro y l ih j
    show ¬ ((0 :: step ((y + 1) :: l)).getD j 0 = 1 ∧
      (0 :: step ((y + 1) :: l)).getD (j + 1) 0 = 1)
    rcases j with _ | j
    · simp
    · simp only [List.getD_cons_succ]
      exact ih j
  · intro x l ih j
    show ¬ (((x + 2) :: step l).getD j 0 = 1 ∧ ((x + 2) :: step l).getD (j + 1) 0 = 1)
    rcases j with _ | j
    · simp only [List.getD_cons_zero]
      omega
    · simp only [List.getD_cons_succ]
      exact ih j

theorem W_eventually (j : ℕ) (h : W j = 1) :
    ∃ K, ∀ k, K ≤ k → (iter (2 * k + 1)).getD j 0 = 1 := by
  unfold W at h
  split_ifs at h with hc
  · obtain ⟨K, hK⟩ := Classical.choose_spec hc
    exact ⟨K, fun k hk => (hK k hk).trans h⟩

theorem W_no11 (j : ℕ) : ¬ (W j = 1 ∧ W (j + 1) = 1) := by
  rintro ⟨h1, h2⟩
  obtain ⟨K1, hK1⟩ := W_eventually j h1
  obtain ⟨K2, hK2⟩ := W_eventually (j + 1) h2
  exact step_no11 (iter (2 * max K1 K2)) j
    ⟨hK1 _ (le_max_left _ _), hK2 _ (le_max_right _ _)⟩

theorem nth_gap (hinf : (setOf fun i => W i = 1).Infinite) (k : ℕ) :
    2 * k ≤ Nat.nth (fun i => W i = 1) k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hlt := Nat.nth_strictMono hinf (show k < k + 1 by omega)
    have hp1 : W (Nat.nth (fun i => W i = 1) k) = 1 := Nat.nth_mem_of_infinite hinf k
    have hp2 : W (Nat.nth (fun i => W i = 1) (k + 1)) = 1 := Nat.nth_mem_of_infinite hinf (k + 1)
    have hne : Nat.nth (fun i => W i = 1) (k + 1) ≠ Nat.nth (fun i => W i = 1) k + 1 := by
      intro he
      rw [he] at hp2
      exact W_no11 _ ⟨hp1, hp2⟩
    omega

end OMA.P_oeis_a288468

open OMA.P_oeis_a288468 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288468.main) := by
  rintro ⟨m, ⟨hm1, hm2⟩, hT, -⟩
  norm_num at hm1 hm2
  by_cases hinf : (setOf fun i => OMA.S_oeis_a288468.W i = 1).Infinite
  · have hev : ∀ᶠ n : ℕ in atTop, (OMA.S_oeis_a288468.a n : ℝ) / n < 9 / 5 :=
      (tendsto_order.1 hT).2 (9 / 5) (by linarith)
    obtain ⟨n, hn1, hn2⟩ := (hev.and (eventually_ge_atTop 10)).exists
    have hgap := nth_gap hinf (n - 1)
    have hA : 2 * n - 1 ≤ OMA.S_oeis_a288468.a n := by
      unfold OMA.S_oeis_a288468.a
      omega
    have hAR : (2 * (n : ℝ) - 1) ≤ (OMA.S_oeis_a288468.a n : ℝ) := by
      have : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [← this]
      exact_mod_cast hA
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast hn2
    rw [div_lt_iff₀ hnpos] at hn1
    linarith
  · have hfin : (setOf fun i => OMA.S_oeis_a288468.W i = 1).Finite := Set.not_infinite.mp hinf
    have hev : ∀ᶠ n : ℕ in atTop, (17 / 10 : ℝ) < (OMA.S_oeis_a288468.a n : ℝ) / n :=
      (tendsto_order.1 hT).1 (17 / 10) (by linarith)
    obtain ⟨n, hn1, hn2⟩ := (hev.and (eventually_ge_atTop (hfin.toFinset.card + 2))).exists
    have h0 : Nat.nth (fun i => OMA.S_oeis_a288468.W i = 1) (n - 1) = 0 :=
      Nat.nth_of_card_le hfin (show hfin.toFinset.card ≤ n - 1 by omega)
    have ha : OMA.S_oeis_a288468.a n = 1 := by
      unfold OMA.S_oeis_a288468.a
      rw [h0]
    rw [ha] at hn1
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    rw [lt_div_iff₀ (by linarith)] at hn1
    push_cast at hn1
    linarith
