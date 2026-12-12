import OMAStatements.S_mo_451965
import Mathlib.Order.Interval.Finset.Nat

namespace ProofMo451965

open OMA.S_mo_451965

variable (r : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ r]

private theorem prefix_max (v : ℕ) : ∃ t ≤ v, ∀ k ≤ v, ¬ r t k := by
  induction v with
  | zero =>
      refine ⟨0, le_rfl, ?_⟩
      intro k hk
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      exact irrefl 0
  | succ v ih =>
      obtain ⟨t, htv, ht⟩ := ih
      by_cases h : r t (v + 1)
      · refine ⟨v + 1, le_rfl, ?_⟩
        intro k hk hr
        by_cases hkv : k ≤ v
        · exact ht k hkv (IsTrans.trans _ _ _ h hr)
        · have he : k = v + 1 := by omega
          subst k
          exact irrefl _ hr
      · refine ⟨t, by omega, ?_⟩
        intro k hk
        by_cases hkv : k ≤ v
        · exact ht k hkv
        · have he : k = v + 1 := by omega
          simpa only [he] using h

private theorem next_growth {v m : ℕ} (h : ∀ k ≤ v, ∃ l < m, r k l) :
    v + 1 < m := by
  obtain ⟨t, htv, ht⟩ := prefix_max r v
  obtain ⟨l, hl, htl⟩ := h t htv
  by_contra hmv
  exact ht l (by omega) htl

omit [IsStrictTotalOrder ℕ r] in
private theorem next_exists (h : ∀ k, ∃ l, r k l) (v : ℕ) :
    ∃ m, ∀ k ≤ v, ∃ l < m, r k l := by
  induction v with
  | zero =>
      obtain ⟨l, hl⟩ := h 0
      refine ⟨l + 1, ?_⟩
      intro k hk
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      exact ⟨l, Nat.lt_succ_self l, hl⟩
  | succ v ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨l, hl⟩ := h (v + 1)
      refine ⟨max m (l + 1), ?_⟩
      intro k hk
      by_cases hkv : k ≤ v
      · obtain ⟨j, hj, hjr⟩ := hm k hkv
        exact ⟨j, hj.trans_le (le_max_left _ _), hjr⟩
      · have he : k = v + 1 := by omega
        subst k
        exact ⟨l, (Nat.lt_succ_self l).trans_le (le_max_right _ _), hl⟩

private theorem solve :
    {v : ℕ | ∃ n : ℕ, seq r n = some v}.Infinite ↔ ∀ x : ℕ, ∃ y : ℕ, r x y := by
  classical
  constructor
  · intro hinf
    by_contra h
    push Not at h
    obtain ⟨t, ht⟩ := h
    have hbound (n v : ℕ) (hv : seq r n = some v) : v ≤ t + 1 := by
      cases n with
      | zero =>
          simp [seq] at hv
          omega
      | succ n =>
          rw [seq] at hv
          cases he : seq r n with
          | none => simp [he] at hv
          | some k =>
              rw [he] at hv
              change nextVal r k = some v at hv
              unfold nextVal at hv
              split at hv
              next hk =>
                have hkt : k < t := by
                  by_contra hkt
                  obtain ⟨j, _, hj⟩ := Nat.find_spec hk t (by omega)
                  exact ht j hj
                have hw : ∀ i ≤ k, ∃ j < t + 1, r i j := by
                  intro i hi
                  rcases trichotomous (r := r) i t with hit | hit | hit
                  · exact ⟨t, Nat.lt_succ_self t, hit⟩
                  · omega
                  · exact (ht i hit).elim
                exact (Option.some.inj hv) ▸ @Nat.find_min' _ (fun _ => Classical.propDecidable _) hk _ hw
              next => simp at hv
    exact hinf ((Set.finite_Iic (a := t + 1)).subset fun v hv => by
      obtain ⟨n, hn⟩ := hv
      exact hbound n v hn)
  · intro h
    have hgrow (n : ℕ) : ∃ v ≥ n, seq r n = some v := by
      induction n with
      | zero => exact ⟨0, le_rfl, rfl⟩
      | succ n ih =>
          obtain ⟨v, hv, hn⟩ := ih
          have hnext : ∃ m, nextVal r v = some m ∧ ∀ k ≤ v, ∃ l < m, r k l := by
            unfold nextVal
            split
            next he =>
              refine ⟨_, rfl, ?_⟩
              exact @Nat.find_spec _ (fun _ => Classical.propDecidable _) he
            next he => exact (he (next_exists r h v)).elim
          obtain ⟨m, hm, hs⟩ := hnext
          have hstep := next_growth r hs
          exact ⟨m, by omega, by simpa [seq, hn] using hm⟩
    apply Set.infinite_of_forall_exists_gt
    intro b
    obtain ⟨v, hv, hn⟩ := hgrow (b + 1)
    exact ⟨v, ⟨b + 1, hn⟩, by omega⟩

end ProofMo451965

theorem OMA.solution : type_of% @OMA.S_mo_451965.main := by
  intro r hr
  exact ProofMo451965.solve r

