import OMAStatements.S_mo_324117
import Mathlib
namespace Local
open OMA.S_mo_324117
example : f [] = [1] ∧ f [false] = [1,1] ∧ f [true] = [2] := by decide
lemma shape (w : List Bool) (i : ℕ) : ∃ a t, run w i = a :: t ∧ i ≤ a := by
  induction w generalizing i with
  | nil => exact ⟨i, [], rfl, le_rfl⟩
  | cons b w ih =>
    cases b
    · exact ⟨i, run w 1, rfl, le_rfl⟩
    · obtain ⟨a,t,h,ha⟩ := ih (i+1)
      exact ⟨a,t,h,by omega⟩
lemma total (w : List Bool) (i : ℕ) : (run w i).sum = w.length + i := by
  induction w generalizing i with
  | nil => simp [run]
  | cons b w ih => cases b <;> simp [run, ih] <;> omega
lemma positive (w : List Bool) (i : ℕ) (hi : 0 < i) : ∀ a ∈ run w i, 0 < a := by
  induction w generalizing i with
  | nil => simpa [run] using hi
  | cons b w ih =>
    cases b
    · simpa [run, hi] using ih 1 (by omega)
    · exact ih (i+1) (by omega)
lemma inj (n : ℕ) : ∀ w v i, w.length = n → v.length = n → run w i = run v i → w = v := by
  induction n with
  | zero =>
    intro w v i hw hv h
    cases w <;> cases v <;> simp_all
  | succ n ih =>
    intro w v i hw hv h
    cases w with
    | nil => simp at hw
    | cons b w =>
      cases v with
      | nil => simp at hv
      | cons d v =>
        have hw' : w.length = n := by simpa using hw
        have hv' : v.length = n := by simpa using hv
        cases b <;> cases d
        · have hh : run w 1 = run v 1 := by simpa [run] using h
          simp [ih w v 1 hw' hv' hh]
        · obtain ⟨a,t,ha,hle⟩ := shape v (i+1)
          simp [run, ha] at h <;> omega
        · obtain ⟨a,t,ha,hle⟩ := shape w (i+1)
          simp [run, ha] at h <;> omega
        · have hh : run w (i+1) = run v (i+1) := by simpa [run] using h
          simp [ih w v (i+1) hw' hv' hh]
lemma onto (n : ℕ) : ∀ i a t, 0 < i → i ≤ a →
    (∀ x ∈ a :: t, 0 < x) → (a :: t).sum = n+i →
    ∃ w, w.length = n ∧ run w i = a :: t := by
  induction n with
  | zero =>
    intro i a t hi ha hp hs
    have ht : t.sum = 0 := by simp at hs <;> omega
    have he : t = [] := by
      cases t with
      | nil => rfl
      | cons b t =>
        have hb := hp b (by simp)
        simp at ht <;> omega
    subst t
    refine ⟨[], rfl, ?_⟩
    simp at hs
    all_goals simpa [run] using hs.symm
  | succ n ih =>
    intro i a t hi ha hp hs
    by_cases he : a = i
    · subst a
      cases t with
      | nil => simp at hs <;> omega
      | cons b t =>
        have hb : 0 < b := hp b (by simp)
        obtain ⟨w,hw,hr⟩ := ih 1 b t (by omega) (by omega)
          (by intro x hx; exact hp x (by simp only [List.mem_cons] at *; tauto))
          (by simp only [List.sum_cons] at hs ⊢; omega)
        exact ⟨false :: w, by simp [hw], by simpa [run] using congrArg (List.cons i) hr⟩
    · obtain ⟨w,hw,hr⟩ := ih (i+1) a t (by omega) (by omega) hp (by omega)
      exact ⟨true :: w, by simp [hw], hr⟩
end Local

theorem OMA.solution : type_of% @OMA.S_mo_324117.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    exact ⟨Local.positive w 1 (by omega), by simpa [OMA.S_mo_324117.f, Local.total, hw]⟩
  · intro w hw v hv h
    exact Local.inj n w v 1 hw hv h
  · intro c hc
    rcases hc with ⟨hp,hs⟩
    cases c with
    | nil => simp at hs
    | cons a t =>
      have ha : 0 < a := hp a (by simp)
      obtain ⟨w,hw,hr⟩ := Local.onto n 1 a t (by omega) (by omega) hp hs
      exact ⟨w,hw,hr⟩
