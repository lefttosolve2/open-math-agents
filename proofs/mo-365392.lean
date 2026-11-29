import OMAStatements.S_mo_365392
import Mathlib

open OMA.S_mo_365392

private theorem startPrime {p q g} (h : GapChain p q g) : p.Prime ∧ 3 ≤ p := by
  cases h with
  | single _ hp ho => exact ⟨hp, ho⟩
  | step hp ho => exact ⟨hp, ho⟩

private theorem chainSum {p q g} (h : GapChain p q g) : p + 2 * g.sum = q := by
  induction h with
  | single => simp
  | step _ _ _ he _ _ ih =>
    simp only [List.sum_cons]
    omega

private theorem chainPos {p q g} (h : GapChain p q g) (k : ℕ) (hk : k ∈ g) : 0 < k := by
  induction h with
  | single => simp at hk
  | step _ _ hpos _ _ _ ih =>
    rcases List.mem_cons.mp hk with rfl | h
    · exact hpos
    · exact ih h

private theorem chainTwin {p q g} (h : GapChain p q g) (hk : 1 ∈ g) :
    ∃ a ≥ p, a.Prime ∧ (a + 2).Prime := by
  induction h with
  | single => simp at hk
  | step hp _ hpos he _ ht ih =>
    rcases List.mem_cons.mp hk with h1 | h1
    · subst_vars
      exact ⟨_, le_rfl, hp, (startPrime ht).1⟩
    · obtain ⟨a, ha, ha', ha''⟩ := ih h1
      exact ⟨a, by omega, ha', ha''⟩

private theorem weightPrime (k : ℕ) : (gapWeight k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private theorem nthLower (j : ℕ) (hj : 0 < j) : 2 * j + 1 ≤ Nat.nth Nat.Prime j := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      simp
    · have hprev := ih (by omega)
      have hmono : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
      have ho₁ := ((Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).odd_iff).2
        (show 3 ≤ Nat.nth Nat.Prime k by omega)
      have ho₂ := ((Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + 1)).odd_iff).2
        (show 3 ≤ Nat.nth Nat.Prime (k + 1) by omega)
      rcases ho₁ with ⟨a, ha⟩
      rcases ho₂ with ⟨b, hb⟩
      change Nat.nth Nat.Prime k = 2 * a + 1 at ha
      change Nat.nth Nat.Prime (k + 1) = 2 * b + 1 at hb
      change 2 * (k + 1) + 1 ≤ Nat.nth Nat.Prime (k + 1)
      omega

private theorem weightTwo {k : ℕ} (hk : 0 < k) : gapWeight k = 2 ↔ k = 1 := by
  constructor
  · intro h
    have hu := (Nat.nth_injective Nat.infinite_setOfPred_prime)
      (h.trans Nat.nth_prime_zero_eq_two.symm)
    change k - 1 = 0 at hu
    omega
  · rintro rfl
    exact Nat.nth_prime_zero_eq_two

private theorem gapBound (k : ℕ) (hk : 0 < k) : 2 * k ≤ gapWeight k + 1 := by
  by_cases hk1 : k = 1
  · subst k
    simp [gapWeight]
  · have h := nthLower (k - 1) (by omega)
    change 2 * (k - 1) + 1 ≤ gapWeight k at h
    omega

private theorem relaxedBound (k : ℕ) (hk : 0 < k) : 2 * k + 2 ≤ 2 * gapWeight k := by
  by_cases h : k = 1
  · subst k
    simp [gapWeight]
  · have hb := gapBound k hk
    have hp := (weightPrime k).two_le
    have hn : gapWeight k ≠ 2 := mt (weightTwo hk).mp h
    omega

private theorem costComparison (tail : List ℕ) (a b : ℕ)
    (h : ∀ k ∈ a :: b :: tail, 0 < k) :
    let ls := a :: b :: tail
    2 * ls.sum ≤ (ls.map gapWeight).prod ∧
      4 ≤ (ls.map gapWeight).prod ∧
      (tail ≠ [] → 2 * ls.sum < (ls.map gapWeight).prod) := by
  induction tail generalizing a b with
  | nil =>
    have haa := h a (by simp)
    have hbb := h b (by simp)
    have ha := relaxedBound a haa
    have hb := relaxedBound b hbb
    have pa := (weightPrime a).two_le
    have pb := (weightPrime b).two_le
    simp only [List.sum_cons, List.map_cons, List.sum_nil, add_zero, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ne_eq, not_true_eq_false, IsEmpty.forall_iff,
      and_true]
    constructor
    · nlinarith [Nat.zero_le ((gapWeight a - 2) * (gapWeight b - 2)),
        Nat.sub_add_cancel pa, Nat.sub_add_cancel pb,
        Nat.mul_le_mul_right (gapWeight b) pa, Nat.mul_le_mul_left 2 pb]
    · exact Nat.mul_le_mul pa pb
  | cons c tail ih =>
    have ha := relaxedBound a (h a (by simp))
    have pa := (weightPrime a).two_le
    obtain ⟨hcost, hprod, _⟩ := ih b c (fun k hk => h k (List.mem_cons_of_mem _ hk))
    have hm : (gapWeight a - 1) * 2 <
        (gapWeight a - 1) * ((b :: c :: tail).map gapWeight).prod :=
      Nat.mul_lt_mul_of_pos_left (show 2 < ((b :: c :: tail).map gapWeight).prod by omega)
        (show 0 < gapWeight a - 1 by omega)
    have he : gapWeight a * ((b :: c :: tail).map gapWeight).prod =
        (gapWeight a - 1) * ((b :: c :: tail).map gapWeight).prod +
          ((b :: c :: tail).map gapWeight).prod := by
      calc
        _ = (gapWeight a - 1 + 1) * ((b :: c :: tail).map gapWeight).prod := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ gapWeight a)]
        _ = _ := by rw [add_mul, one_mul]
    have hh : 2 * (a :: b :: c :: tail).sum <
        ((a :: b :: c :: tail).map gapWeight).prod := by
      simp only [List.sum_cons, List.map_cons, List.prod_cons] at *
      omega
    exact ⟨hh.le, (by
      simpa only [List.map_cons, List.prod_cons] using
        (Nat.le_trans hprod (Nat.le_mul_of_pos_left
          (((b :: c :: tail).map gapWeight).prod) (by omega : 0 < gapWeight a)))),
      fun _ => hh⟩

private theorem fixedGaps {g : List ℕ} (hpos : ∀ a ∈ g, 0 < a)
    (he : (g.map gapWeight).prod = 2 * g.sum) : 1 ∈ g ∧ g.sum ≤ 3 := by
  rcases g with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  · simp at he
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.sum_cons, List.sum_nil, add_zero] at he
    have hp := (weightPrime a).eq_two_or_odd
    rcases hp with h | h
    · have ha := (weightTwo (hpos a (by simp))).mp h
      simp [ha]
    · omega
  · have hapos := hpos a (by simp)
    have hbpos := hpos b (by simp)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.sum_cons, List.sum_nil, add_zero] at he
    have hsince : 2 ∣ gapWeight a * gapWeight b := ⟨a + b, he⟩
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hsince with h | h
    · have htwo : gapWeight a = 2 := by
        rcases (weightPrime a).eq_two_or_odd with h' | h'
        · exact h'
        · omega
      have ha : a = 1 := (weightTwo hapos).mp htwo
      have hb := gapBound b hbpos
      rw [htwo, ha] at he
      exact ⟨by simp [ha], by simp only [List.sum_cons, List.sum_nil, add_zero]; omega⟩
    · have htwo : gapWeight b = 2 := by
        rcases (weightPrime b).eq_two_or_odd with h' | h'
        · exact h'
        · omega
      have hb : b = 1 := (weightTwo hbpos).mp htwo
      have ha := gapBound a hapos
      rw [htwo, hb, mul_comm] at he
      exact ⟨by simp [hb], by simp only [List.sum_cons, List.sum_nil, add_zero]; omega⟩
  · exact ((costComparison (c :: tail) a b hpos).2.2 (by simp)).ne he.symm |>.elim

theorem OMA.solution : type_of% @OMA.S_mo_365392.main := by
  constructor
  · intro h N
    obtain ⟨n, hn, _, _, r, gaps, hleast, hchain, he⟩ := h (N + 3)
    have hP := (startPrime hchain).2
    have hs := chainSum hchain
    have hrs : gaps.sum = r := by omega
    have hgap := fixedGaps (chainPos hchain) (by rw [hrs]; exact he)
    obtain ⟨p, hp, hpr, hpt⟩ := chainTwin hchain hgap.1
    have hsum := hgap.2
    exact ⟨p, by omega, hpr, hpt⟩
  · intro h N
    obtain ⟨p, hp, hprime, htwin⟩ := h (max N 3)
    have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hp
    have hpN : N ≤ p := le_trans (le_max_left _ _) hp
    have ho := hprime.eq_two_or_odd
    have hnp : ¬(p + 1).Prime := by
      intro h
      rcases h.eq_two_or_odd with h' | h' <;> omega
    refine ⟨p + 1, by omega, by omega, hnp, 1, [1], ?_, ?_, ?_⟩
    · constructor
      · exact ⟨by decide, by simpa, by simpa [Nat.add_assoc] using htwin⟩
      · intro r hr
        exact hr.1
    · simpa [Nat.add_assoc] using
        (GapChain.step (q := p + 2) (k := 1) hprime hp3 (by decide) (by omega)
          (fun j hj hj' => by rwa [show j = p + 1 by omega])
          (GapChain.single (p + 2) htwin (by omega)))
    · simp [gapWeight]
