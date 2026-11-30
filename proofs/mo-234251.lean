import OMAStatements.S_mo_234251
import Mathlib

namespace OMA.P234251

noncomputable def p (m j : ℕ) : ℝ := (j : ℝ) / (2 * m)
noncomputable def q (m j : ℕ) : ℝ := 1 - (j : ℝ) / (2 * m)

theorem p_lt (m j : ℕ) (hj : j < m) : p m j < 1 / 2 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have : (j : ℝ) < m := by exact_mod_cast hj
  unfold p; rw [div_lt_iff₀ (by positivity)]; linarith

theorem q_gt (m j : ℕ) (hj : j < m) : 1 / 2 < q m j := by
  have := p_lt m j hj; unfold p at this; unfold q; linarith

theorem p_nonneg (m j : ℕ) : 0 ≤ p m j := by unfold p; positivity

theorem q_le (m j : ℕ) : q m j ≤ 1 := by
  have := p_nonneg m j; unfold p at this; unfold q; linarith

theorem p_inj (m j k : ℕ) (hm : 0 < m) (h : p m j = p m k) : j = k := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold p at h
  rw [div_left_inj' (by positivity)] at h
  exact_mod_cast h

theorem q_inj (m j k : ℕ) (hm : 0 < m) (h : q m j = q m k) : j = k := by
  apply p_inj m j k hm; unfold q at h; unfold p; linarith

noncomputable def A0 (m : ℕ) : Set ℝ :=
  {x | x ∈ Set.Icc 0 1 ∧ ∀ j : ℕ, 1 ≤ j → j < m → x ≠ p m j ∧ x ≠ q m j}

noncomputable def A (m : ℕ) (i : Fin m) : Set ℝ :=
  if (i : ℕ) = 0 then A0 m else {p m i, q m i}

theorem half_mem (m : ℕ) : (1 / 2 : ℝ) ∈ A0 m := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun j _ hj => ⟨(p_lt m j hj).ne', (q_gt m j hj).ne⟩⟩

end OMA.P234251

open OMA.S_mo_234251 OMA.P234251 in
theorem OMA.solution : type_of% @OMA.S_mo_234251.main := by
  intro V
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * |V| + 3)
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) < m := by linarith [abs_nonneg V]
    exact_mod_cast this.le
  have hm0 : 0 < m := by omega
  refine ⟨m, A m, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    unfold A
    split_ifs
    · exact ⟨_, half_mem m⟩
    · exact ⟨p m i, by simp⟩
  · intro i k hik
    rw [Set.disjoint_left]
    intro x hxi hxk
    unfold A at hxi hxk
    by_cases hi : (i : ℕ) = 0 <;> by_cases hk : (k : ℕ) = 0
    · exact hik (Fin.ext (by omega))
    · rw [if_pos hi] at hxi; rw [if_neg hk] at hxk
      obtain ⟨_, hx⟩ := hxi
      have := hx k (by omega) k.2
      rcases hxk with h | h
      · exact this.1 h
      · rw [Set.mem_singleton_iff] at h; exact this.2 h
    · rw [if_neg hi] at hxi; rw [if_pos hk] at hxk
      obtain ⟨_, hx⟩ := hxk
      have := hx i (by omega) i.2
      rcases hxi with h | h
      · exact this.1 h
      · rw [Set.mem_singleton_iff] at h; exact this.2 h
    · rw [if_neg hi] at hxi; rw [if_neg hk] at hxk
      have hne : (i : ℕ) ≠ k := fun e => hik (Fin.ext e)
      rcases hxi with h1 | h1 <;> rcases hxk with h2 | h2
      · exact hne (p_inj m _ _ hm0 (h1.symm.trans h2))
      · rw [Set.mem_singleton_iff] at h2
        have := p_lt m i i.2; have := q_gt m k k.2; linarith
      · rw [Set.mem_singleton_iff] at h1
        have := q_gt m i i.2; have := p_lt m k k.2; linarith
      · rw [Set.mem_singleton_iff] at h1 h2
        exact hne (q_inj m _ _ hm0 (h1.symm.trans h2))
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      unfold A at hi
      split_ifs at hi
      · exact hi.1
      · rcases hi with h | h
        · rw [h]; exact ⟨p_nonneg m i, by linarith [p_lt m i i.2]⟩
        · rw [Set.mem_singleton_iff] at h; rw [h]
          exact ⟨by linarith [q_gt m i i.2], q_le m i⟩
    · intro hx
      by_cases hex : ∃ j : ℕ, 1 ≤ j ∧ j < m ∧ (x = p m j ∨ x = q m j)
      · obtain ⟨j, hj1, hjm, hj⟩ := hex
        refine ⟨⟨j, hjm⟩, ?_⟩
        unfold A
        rw [if_neg (show ((⟨j, hjm⟩ : Fin m) : ℕ) ≠ 0 by simp; omega)]
        rcases hj with h | h
        · left; exact h
        · right; exact h
      · push Not at hex
        refine ⟨⟨0, hm0⟩, ?_⟩
        unfold A
        rw [if_pos rfl]
        exact ⟨hx, fun j h1 h2 => hex j h1 h2⟩
  · have hterm : ∀ i : Fin m, (if (i : ℕ) = 0 then (0 : ℝ) else 1 - (i : ℝ) / m) ≤
        sSup (A m i) - sInf (A m i) := by
      intro i
      unfold A
      split_ifs with h
      · have hne : (A0 m).Nonempty := ⟨_, half_mem m⟩
        have hb : BddAbove (A0 m) := ⟨1, fun y hy => hy.1.2⟩
        have hb' : BddBelow (A0 m) := ⟨0, fun y hy => hy.1.1⟩
        have := Real.sInf_le_sSup (A0 m) hb' hb
        linarith
      · rw [csSup_pair, csInf_pair]
        have h1 := p_lt m i i.2
        have h2 := q_gt m i i.2
        rw [max_eq_right (by linarith), min_eq_left (by linarith)]
        unfold p q
        have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
        field_simp
        ring_nf
        rfl
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    refine lt_of_lt_of_le ?_ hsum
    rw [Fin.sum_univ_eq_sum_range (fun i => if i = 0 then (0 : ℝ) else 1 - (i : ℝ) / m) m]
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, if_true, add_zero]
    have gauss : ∀ k : ℕ, ∑ i ∈ Finset.range k, ((i : ℝ) + 1) = k * (k + 1) / 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have e : ∑ i ∈ Finset.range n, (1 - ((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        n - (∑ i ∈ Finset.range n, ((i : ℝ) + 1)) / ((n : ℝ) + 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_div]
      simp
    rw [e, gauss]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hV : 2 * |V| + 3 < (n : ℝ) + 1 := by exact_mod_cast hm
    have : (n : ℝ) * (n + 1) / 2 / (n + 1) = n / 2 := by field_simp
    rw [this]
    linarith [le_abs_self V]
