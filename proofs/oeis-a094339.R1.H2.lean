import OMAReductions.R_oeis_a094339_R1
import Mathlib.Tactic

-- Step oeis-a094339.R1.H2: hypothesis H2 of reduction oeis-a094339.R1
-- Credit: @ehsanmok

namespace OMA.P_oeis_a094339_R1_H2

open OMA.S_oeis_a094339

theorem len_le_sum (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons y t ih =>
    have hy := hl y (by simp)
    have ht := ih (fun x hx => hl x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem mem_add_le_sum (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x) (x : ℕ) (hx : x ∈ l) :
    x + (l.length - 1) ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons y t ih =>
    have hy := hl y (by simp)
    have ht : ∀ z ∈ t, 1 ≤ z := fun z hz => hl z (by simp [hz])
    simp only [List.length_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · have := len_le_sum t ht
      omega
    · have h1 := ih ht hxt
      have h2 : 0 < t.length := List.length_pos_of_mem hxt
      omega

theorem step_eq (k : ℕ) : prefixList (k + 2) = prefixList (k + 1) ++
    [sInf {m : ℕ | 1 ≤ m ∧ m ∉ prefixList (k + 1) ∧ m ∣ (prefixList (k + 1)).sum}] := by
  rw [prefixList]

theorem nonempty_of (k : ℕ) (hpos : ∀ x ∈ prefixList (k + 1), 1 ≤ x)
    (hlen : (prefixList (k + 1)).length = k + 1) :
    {m : ℕ | 1 ≤ m ∧ m ∉ prefixList (k + 1) ∧ m ∣ (prefixList (k + 1)).sum}.Nonempty := by
  rcases k with _ | k
  · refine ⟨1, ?_⟩
    simp [prefixList]
  · refine ⟨(prefixList (k + 1 + 1)).sum, ?_, ?_, dvd_refl _⟩
    · have := len_le_sum _ hpos
      omega
    · intro hmem
      have := mem_add_le_sum _ hpos _ hmem
      omega

theorem inv (k : ℕ) : (∀ x ∈ prefixList (k + 1), 1 ≤ x) ∧ (prefixList (k + 1)).length = k + 1 := by
  induction k with
  | zero => simp [prefixList]
  | succ k ih =>
    rw [step_eq]
    have hS := Nat.sInf_mem (nonempty_of k ih.1 ih.2)
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact ih.1 x h
      · rw [List.mem_singleton.mp h]
        exact hS.1
    · simp [ih.2]

theorem a_step (k : ℕ) : a (k + 2) =
    sInf {m : ℕ | 1 ≤ m ∧ m ∉ prefixList (k + 1) ∧ m ∣ (prefixList (k + 1)).sum} := by
  unfold a
  rw [step_eq]
  simp

end OMA.P_oeis_a094339_R1_H2

open OMA.P_oeis_a094339_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a094339_R1.H2 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hne := nonempty_of k (inv k).1 (inv k).2
  have hS := Nat.sInf_mem hne
  rw [a_step]
  refine ⟨step_eq k, hS.2.1, hS.1, hS.2.2, ?_⟩
  intro m hm1 hm2 hm3
  exact Nat.sInf_le ⟨hm1, hm2, hm3⟩
