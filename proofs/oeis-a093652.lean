import OMAStatements.S_oeis_a093652

namespace OMA.Proof093652
open OMA.S_oeis_a093652

def Good (p : ℤ × ℤ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧ p.1 < 2*p.2 ∧ 4*p.1 < 7*p.2 ∧ 3*p.2 ≤ 4*p.1

def jump (p : ℤ × ℤ) : ℤ × ℤ := (2*p.1+3*p.2, p.1+2*p.2)

lemma step_good (p : ℤ × ℤ) (h : Good p) :
    step p = (p.1+p.2,p.2) ∧ step (step p) = jump p ∧ Good (jump p) := by
  rcases p with ⟨x,y⟩
  simp only [Good, Prod.fst, Prod.snd] at h
  have hnot : ¬ 7 * (x+y) ≤ 11*x := by omega
  have hy : 7 * ((x+y)+y) ≤ 11*(x+y) := by omega
  simp only [step, Prod.fst, Prod.snd, if_neg hnot, if_pos hy, jump, Good]
  constructor
  · trivial
  constructor
  · congr 1 <;> ring
  · omega

lemma even_good (k : ℕ) : Good (state (2*k)) := by
  induction k with
  | zero => norm_num [state, Good]
  | succ k ih =>
      have h := step_good (state (2*k)) ih
      have he : 2*(k+1) = (2*k)+1+1 := by omega
      rw [he, state, state, h.2.1]
      exact h.2.2

lemma state_pair (k : ℕ) :
    state (2*k+1) = ((state (2*k)).1+(state (2*k)).2,(state (2*k)).2) ∧
    state (2*k+2) = jump (state (2*k)) := by
  have h := step_good (state (2*k)) (even_good k)
  constructor
  · simpa [state] using h.1
  · simpa [state, show 2*k+2 = (2*k+1)+1 by omega] using h.2.1

lemma state_recurrence (n : ℕ) :
    (state (n+4)).1 = 4*(state (n+2)).1 - (state n).1 := by
  obtain ⟨k,hk⟩ | ⟨k,hk⟩ := Nat.even_or_odd n
  · have hn : n=2*k := by omega
    rw [hn]
    have h0 := (state_pair k).2
    have h1 := (state_pair (k+1)).2
    have he1 : 2*(k+1) = 2*k+2 := by omega
    have he2 : 2*(k+1)+2 = 2*k+4 := by omega
    rw [he1] at h1
    have he2' : 2*k+2+2 = 2*k+4 := by omega
    rw [he2'] at h1
    rw [h1, h0]
    simp [jump]
    ring
  · have hn : n=2*k+1 := by omega
    rw [hn]
    have h0 := state_pair k
    have h1 := state_pair (k+1)
    have h2 := state_pair (k+2)
    have he1 : 2*(k+1) = 2*k+2 := by omega
    have he2 : 2*(k+2) = 2*k+4 := by omega
    rw [he1] at h1
    rw [he2] at h2
    have e3 : 2*k+1+2 = (2*k+2)+1 := by omega
    have e5 : 2*k+1+4 = (2*k+4)+1 := by omega
    rw [e3,e5,h2.1,h1.1,h0.1]
    have hh : 2*k+2+2=2*k+4 := by omega
    rw [← hh, h1.2, h0.2]
    simp [jump]
    ring

lemma state_eq_b (n : ℕ) : (state n).1 = bZero n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h : n < 4
      · interval_cases n <;> norm_num [state,step,bZero]
      · obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
        rw [state_recurrence, bZero, ih (m+2) (by omega), ih m (by omega)]

end OMA.Proof093652

theorem OMA.solution : type_of% @OMA.S_oeis_a093652.main := by
  intro n hn
  exact (OMA.Proof093652.state_eq_b (n-1)).symm