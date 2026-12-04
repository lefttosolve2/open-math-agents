import OMAStatements.S_mo_437443

-- Problem: Chess pieces metrics in higher dimensions
-- Upstream: formal-conjectures statements/mo-437443.lean:0 (declaration OMA.S_mo_437443.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)

namespace OMA.P437443

open OMA.S_mo_437443

def sqd {n : ℕ} (p q : Fin n × Fin n × Fin n) : ℤ :=
  (((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ)) ^ 2 + (((p.2.1 : ℕ) : ℤ) - ((q.2.1 : ℕ) : ℤ)) ^ 2 +
      (((p.2.2 : ℕ) : ℤ) - ((q.2.2 : ℕ) : ℤ)) ^ 2

theorem adj_iff {n : ℕ} {p q : Fin n × Fin n × Fin n} : (knightGraph n).Adj p q ↔ sqd p q = 5 := by
  rw [knightGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rw [← h, sqd]; ring
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    simp [sqd] at h

def N (n : ℕ) (S : Finset (Fin n × Fin n × Fin n)) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun q => q ∈ S ∨ ∃ p ∈ S, sqd p q = 5

theorem walk_mem {n : ℕ} : ∀ {u v : Fin n × Fin n × Fin n} (w : (knightGraph n).Walk u v)
    (S : Finset (Fin n × Fin n × Fin n)), u ∈ S → v ∈ (N n)^[w.length] S
  | _, _, .nil, S, h => by simpa using h
  | _, _, .cons h p, S, hu => by
    rw [SimpleGraph.Walk.length_cons, Function.iterate_succ_apply]
    apply walk_mem p
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨_, hu, adj_iff.1 h⟩

theorem mem_walk {n : ℕ} : ∀ (k : ℕ) (S : Finset (Fin n × Fin n × Fin n)) v, v ∈ (N n)^[k] S →
    ∃ u ∈ S, ∃ w : (knightGraph n).Walk u v, w.length ≤ k
  | 0, S, v, h => ⟨v, h, .nil, le_refl _⟩
  | k+1, S, v, h => by
    rw [Function.iterate_succ_apply] at h
    obtain ⟨u', hu', w, hw⟩ := mem_walk k (N n S) v h
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
    rcases hu' with hu' | ⟨u, hu, hadj⟩
    · exact ⟨u', hu', w, by omega⟩
    · exact ⟨u, hu, .cons (adj_iff.2 hadj) w, by simp; omega⟩

theorem fix2 : N 2 {(0, 0, 0)} = {(0, 0, 0)} := by decide +kernel
theorem fix3 : N 3 (Finset.univ.erase (1, 1, 1)) = Finset.univ.erase (1, 1, 1) := by decide +kernel
theorem all4 : (N 4)^[4] {(0, 0, 0)} = Finset.univ := by decide +kernel
theorem far0 : ((2, 3, 3) : Fin 4 × Fin 4 × Fin 4) ∉ (N 4)^[0] {(0, 0, 0)} := by decide +kernel
theorem far1 : ((2, 3, 3) : Fin 4 × Fin 4 × Fin 4) ∉ (N 4)^[1] {(0, 0, 0)} := by decide +kernel
theorem far2 : ((2, 3, 3) : Fin 4 × Fin 4 × Fin 4) ∉ (N 4)^[2] {(0, 0, 0)} := by decide +kernel
theorem far3 : ((2, 3, 3) : Fin 4 × Fin 4 × Fin 4) ∉ (N 4)^[3] {(0, 0, 0)} := by decide +kernel

end OMA.P437443

open OMA.P437443 in
theorem OMA.solution : type_of% @OMA.S_mo_437443.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨w⟩
    have h := walk_mem w {(0, 0, 0)} (by simp)
    rw [Function.iterate_fixed fix2] at h
    revert h; decide
  · rintro ⟨w⟩
    have h := walk_mem w (Finset.univ.erase (1, 1, 1)) (by decide)
    rw [Function.iterate_fixed fix3] at h
    revert h; decide
  · intro q
    obtain ⟨u, hu, w, hw⟩ := mem_walk 4 {(0, 0, 0)} q (by rw [all4]; exact Finset.mem_univ _)
    rw [Finset.mem_singleton] at hu
    subst hu
    exact ⟨w, hw⟩
  · refine ⟨(2, 3, 3), fun w => ?_⟩
    by_contra hlt
    have h := walk_mem w {(0, 0, 0)} (by simp)
    have : w.length = 0 ∨ w.length = 1 ∨ w.length = 2 ∨ w.length = 3 := by omega
    rcases this with h' | h' | h' | h' <;> rw [h'] at h
    · exact far0 h
    · exact far1 h
    · exact far2 h
    · exact far3 h
