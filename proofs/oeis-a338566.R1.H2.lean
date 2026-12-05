import OMAReductions.R_oeis_a338566_R1

namespace A338

open OMA.S_oeis_a338566

lemma np (p q : ℕ) (hpq : p < q) (hq : q.Prime) (h : ∀ m, p < m → m < q → ¬ m.Prime) :
    nextPrime p = q := by
  unfold nextPrime
  have hmem : q ∈ {r : ℕ | p < r ∧ r.Prime} := ⟨hpq, hq⟩
  apply le_antisymm (Nat.sInf_le hmem)
  refine le_csInf ⟨q, hmem⟩ ?_
  rintro m ⟨h1, h2⟩
  by_contra hc
  exact h m h1 (by omega) h2

lemma n5 : nextPrime 5 = 7 := np 5 7 (by norm_num) (by norm_num)
  (fun m h1 h2 => by interval_cases m <;> norm_num)
lemma n7 : nextPrime 7 = 11 := np 7 11 (by norm_num) (by norm_num)
  (fun m h1 h2 => by interval_cases m <;> norm_num)
lemma n11 : nextPrime 11 = 13 := np 11 13 (by norm_num) (by norm_num)
  (fun m h1 h2 => by interval_cases m <;> norm_num)
lemma n13 : nextPrime 13 = 17 := np 13 17 (by norm_num) (by norm_num)
  (fun m h1 h2 => by interval_cases m <;> norm_num)
lemma n19 : nextPrime 19 = 23 := np 19 23 (by norm_num) (by norm_num)
  (fun m h1 h2 => by interval_cases m <;> norm_num)
lemma n23 : nextPrime 23 = 29 := np 23 29 (by norm_num) (by norm_num)
  (fun m h1 h2 => by interval_cases m <;> norm_num)
lemma n29 : nextPrime 29 = 31 := np 29 31 (by norm_num) (by norm_num)
  (fun m h1 h2 => by interval_cases m <;> norm_num)
lemma n31 : nextPrime 31 = 37 := np 31 37 (by norm_num) (by norm_num)
  (fun m h1 h2 => by interval_cases m <;> norm_num)
lemma n43 : nextPrime 43 = 47 := np 43 47 (by norm_num) (by norm_num)
  (fun m h1 h2 => by interval_cases m <;> norm_num)
lemma n47 : nextPrime 47 = 53 := np 47 53 (by norm_num) (by norm_num)
  (fun m h1 h2 => by interval_cases m <;> norm_num)
lemma n53 : nextPrime 53 = 59 := np 53 59 (by norm_num) (by norm_num)
  (fun m h1 h2 => by interval_cases m <;> norm_num)
lemma n283 : nextPrime 283 = 293 := np 283 293 (by norm_num) (by norm_num)
  (fun m h1 h2 => by interval_cases m <;> norm_num)
lemma n293 : nextPrime 293 = 307 := np 293 307 (by norm_num) (by norm_num)
  (fun m h1 h2 => by interval_cases m <;> norm_num)

end A338

theorem OMA.solution : OMA.R_oeis_a338566_R1.H2 := by
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [A338.n5, A338.n7]; norm_num
  · rw [A338.n11, A338.n13]; norm_num
  · rw [A338.n19, A338.n23]; norm_num
  · rw [A338.n29, A338.n31]; norm_num
  · rw [A338.n43, A338.n47]; norm_num
  · rw [A338.n47, A338.n53]; norm_num
  · rw [A338.n283, A338.n293]; norm_num
