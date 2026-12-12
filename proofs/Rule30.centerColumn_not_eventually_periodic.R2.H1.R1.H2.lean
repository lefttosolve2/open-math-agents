import OMAReductions.R_Rule30_centerColumn_not_eventually_periodic_R2_H1_R1
import Mathlib

-- If the first column were periodic from some time on, every column would be (each column is
-- determined by the two columns nearer the wall), but the leftmost black cell moves one step
-- further out at every tick.
theorem OMA.solution : OMA.R_Rule30_centerColumn_not_eventually_periodic_R2_H1_R1.H2 := by
  intro w X p hp hper ⟨tb, htb⟩ ⟨K, hK⟩ hwall hstep hlaw T
  by_contra hcon
  have key : ∀ a b c : Bool, a ≠ c → b ≠ c → b = a := by decide
  have h0 : ∀ u, T ≤ u → X (u + p) 0 = X u 0 := by
    intro u hu
    by_cases hw : w u = true
    · have h1 := hlaw u hw
      have h2 := hlaw (u + p) (by rw [hper]; exact hw)
      rw [show u + p + 1 = u + 1 + p by omega, hper] at h2
      exact key _ _ _ h1 h2
    · by_contra hne
      exact hcon ⟨u, hu, by simpa using hw, hne⟩
  have hside0 : ∀ t, X t 1 = xor (X (t + 1) 0) (X t 0 || w t) := by
    intro t
    rw [hwall]
    generalize X t 1 = a
    generalize (X t 0 || w t) = b
    cases a <;> cases b <;> rfl
  have hside : ∀ t j, X t (j + 2) = xor (X (t + 1) (j + 1)) (X t (j + 1) || X t j) := by
    intro t j
    rw [hstep]
    generalize X t (j + 2) = a
    generalize (X t (j + 1) || X t j) = b
    cases a <;> cases b <;> rfl
  have hall : ∀ j, ∀ u, T ≤ u → (X (u + p) j = X u j ∧ X (u + p) (j + 1) = X u (j + 1)) := by
    intro j
    induction j with
    | zero =>
      intro u hu
      refine ⟨h0 u hu, ?_⟩
      show X (u + p) 1 = X u 1
      rw [hside0, hside0, show u + p + 1 = u + 1 + p by omega, h0 (u + 1) (by omega), h0 u hu,
        hper]
    | succ j ih =>
      intro u hu
      refine ⟨(ih u hu).2, ?_⟩
      show X (u + p) (j + 2) = X u (j + 2)
      rw [hside, hside, show u + p + 1 = u + 1 + p by omega, (ih (u + 1) (by omega)).2,
        (ih u hu).2, (ih u hu).1]
  have hsupp : ∀ t j, K + t ≤ j → X t j = false := by
    intro t
    induction t with
    | zero => intro j hj; exact hK j (by omega)
    | succ t ih =>
      intro j hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [hstep, ih (j' + 2) (by omega), ih (j' + 1) (by omega), ih j' (by omega)]
      rfl
  obtain ⟨t0, ht0, j0, hj0⟩ : ∃ t0, T ≤ t0 ∧ ∃ j0, X t0 j0 = true := by
    have hperm : ∀ m, w (tb + m * p) = true := by
      intro m
      induction m with
      | zero => simpa using htb
      | succ m ih => rw [show tb + (m + 1) * p = tb + m * p + p by ring, hper]; exact ih
    have ht1 : w (tb + T * p) = true := hperm T
    have hge : T ≤ tb + T * p := by
      have := Nat.le_mul_of_pos_right T hp
      omega
    by_cases hx : X (tb + T * p) 1 = true
    · exact ⟨_, hge, 1, hx⟩
    · have hx' : X (tb + T * p) 1 = false := by simpa using hx
      refine ⟨tb + T * p + 1, by omega, 0, ?_⟩
      rw [hwall, ht1, hx']
      simp
  obtain ⟨J, hJ, hJmax⟩ : ∃ J, X t0 J = true ∧ ∀ j, J < j → X t0 j = false := by
    have hb : ∀ j, X t0 j = true → j ≤ K + t0 := by
      intro j hj
      by_contra h
      rw [hsupp t0 j (by omega)] at hj
      exact Bool.false_ne_true hj
    refine ⟨Nat.findGreatest (fun j => X t0 j = true) (K + t0), ?_, ?_⟩
    · exact Nat.findGreatest_spec (P := fun j => X t0 j = true) (hb j0 hj0) hj0
    · intro j hj
      by_contra hne
      have hjt : X t0 j = true := by simpa using hne
      have := Nat.le_findGreatest (P := fun j => X t0 j = true) (hb j hjt) hjt
      omega
  have hfront : ∀ n, X (t0 + n) (J + n) = true ∧ ∀ j, J + n < j → X (t0 + n) j = false := by
    intro n
    induction n with
    | zero => exact ⟨hJ, hJmax⟩
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · rw [show t0 + (n + 1) = t0 + n + 1 by omega, show J + (n + 1) = J + n + 1 by omega,
          hstep, ih.1, ih.2 (J + n + 2) (by omega), ih.2 (J + n + 1) (by omega)]
        rfl
      · intro j hj
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [show t0 + (n + 1) = t0 + n + 1 by omega, hstep, ih.2 (j' + 2) (by omega),
          ih.2 (j' + 1) (by omega), ih.2 j' (by omega)]
        rfl
  have h1 := (hfront p).1
  rw [(hall (J + p) t0 ht0).1, hJmax (J + p) (by omega)] at h1
  exact Bool.false_ne_true h1
