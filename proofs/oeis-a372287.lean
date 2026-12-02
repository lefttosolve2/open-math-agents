import OMAStatements.S_oeis_a372287
import Mathlib

namespace OMA.S_oeis_a372287

lemma op_even (x : ℕ) (h0 : 0 < x) (h2 : x % 2 = 0) : oddPart x = oddPart (x / 2) := by
  rw [oddPart, dif_pos ⟨h0, h2⟩]

lemma op_odd (x : ℕ) (h2 : x % 2 = 1) : oddPart x = x := by
  rw [oddPart, dif_neg (by omega)]

lemma op_isOdd : ∀ m : ℕ, 0 < m → oddPart m % 2 = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [op_even m hm h]; exact ih (m / 2) (by omega) (by omega)
    · rw [op_odd m h]; exact h

lemma red_odd (z : ℕ) : reduced z % 2 = 1 := op_isOdd _ (by omega)

lemma red_one : reduced 1 = 1 := by
  unfold reduced
  rw [op_even 4 (by norm_num) (by norm_num), op_even 2 (by norm_num) (by norm_num), op_odd 1 rfl]

def Q (x : ℕ) : Prop := ∃ t : ℕ, (collatzStep^[t]) x = 1

lemma Q_of_step (x : ℕ) (h : Q (collatzStep x)) : Q x := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

lemma Q_of_op : ∀ x : ℕ, 0 < x → Q (oddPart x) → Q x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx hq
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · apply Q_of_step
      have hs : collatzStep x = x / 2 := by simp [collatzStep, h]
      rw [hs]
      rw [op_even x hx h] at hq
      exact ih (x / 2) (by omega) (by omega) hq
    · rwa [op_odd x h] at hq

lemma Q_of_red (y : ℕ) (hy : y % 2 = 1) (h : Q (reduced y)) : Q y := by
  apply Q_of_step
  have hs : collatzStep y = 3 * y + 1 := by simp [collatzStep, hy]
  rw [hs]
  exact Q_of_op _ (by omega) h

lemma Q_of_iter : ∀ n y, y % 2 = 1 → Q ((reduced^[n]) y) → Q y := by
  intro n
  induction n with
  | zero => intro y _ h; exact h
  | succ n ih =>
    intro y hy h
    rw [Function.iterate_succ_apply] at h
    exact Q_of_red y hy (ih _ (red_odd y) h)

lemma P_of_traj : ∀ t x, 0 < x → (collatzStep^[t]) x = 1 →
    ∃ n, 0 < n ∧ (reduced^[n]) (oddPart x) = 1 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro x hx ht
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have hx1 : x ≠ 1 := by omega
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := by
        cases t with
        | zero => exact absurd ht (by simpa using hx1)
        | succ s => exact ⟨s, rfl⟩
      rw [Function.iterate_succ_apply] at ht
      have hs : collatzStep x = x / 2 := by simp [collatzStep, h]
      rw [hs] at ht
      rw [op_even x hx h]
      exact ih s (by omega) (x / 2) (by omega) ht
    · rw [op_odd x h]
      by_cases hx1 : x = 1
      · subst hx1; exact ⟨1, by norm_num, red_one⟩
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := by
          cases t with
          | zero => exact absurd ht (by simpa using hx1)
          | succ s => exact ⟨s, rfl⟩
        rw [Function.iterate_succ_apply] at ht
        have hs : collatzStep x = 3 * x + 1 := by simp [collatzStep, h]
        rw [hs] at ht
        obtain ⟨n, hn, hred⟩ := ih s (by omega) (3 * x + 1) (by omega) ht
        refine ⟨n + 1, by omega, ?_⟩
        rw [Function.iterate_succ_apply]
        exact hred

lemma entry_eq (n k : ℕ) (hn : 0 < n) :
    entry n k = ((reduced^[n]) (2 * k - 1) + 5) / 6 := by
  unfold entry
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  simp

theorem sol : type_of% @OMA.S_oeis_a372287.main := by
  constructor
  · intro hC k hk
    obtain ⟨t, ht⟩ := hC (2 * k - 1) (by omega)
    obtain ⟨n, hn, hr⟩ := P_of_traj t (2 * k - 1) (by omega) ht
    rw [op_odd _ (by omega)] at hr
    refine ⟨n, hn, ?_⟩
    rw [entry_eq n k hn, hr]
  · intro hK x hx
    have ho := op_isOdd x hx
    set o := oddPart x with hoeq
    obtain ⟨n, hn, he⟩ := hK ((o + 1) / 2) (by omega)
    rw [entry_eq n _ hn] at he
    have hko : 2 * ((o + 1) / 2) - 1 = o := by omega
    rw [hko] at he
    have hrodd : (reduced^[n]) o % 2 = 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Function.iterate_succ_apply']
      exact red_odd _
    have hQ : Q ((reduced^[n]) o) := by
      have hc : (reduced^[n]) o = 1 ∨ (reduced^[n]) o = 3 ∨ (reduced^[n]) o = 5 := by omega
      rcases hc with hc | hc | hc <;> rw [hc]
      · exact ⟨0, rfl⟩
      · exact ⟨7, by decide⟩
      · exact ⟨5, by decide⟩
    exact Q_of_op x hx (Q_of_iter n o ho hQ)

end OMA.S_oeis_a372287

theorem OMA.solution : type_of% @OMA.S_oeis_a372287.main := OMA.S_oeis_a372287.sol
