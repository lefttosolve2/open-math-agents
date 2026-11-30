import OMAStatements.S_mo_159561

/-!
By induction on `n`, the branch enumeration `points n A b` lists exactly the `0/1` vectors that are
feasible: the pruning test `b i ≤ ∑ j, max 0 (A i j)` is necessary for a feasible `0/1` vector,
since `A i j * z j ≤ max 0 (A i j)` when `z j ∈ {0, 1}`. Under the box hypothesis every feasible
integer vector is a `0/1` vector, which gives the statement.
-/

namespace MO159561

open OMA.S_mo_159561

theorem mem_points {m : ℕ} : ∀ (n : ℕ) (A : Rows m n) (b : Fin m → ℝ) (z : Fin n → ℤ),
    z ∈ points n A b ↔ (∀ j, z j = 0 ∨ z j = 1) ∧ feasible A b (fun j => (z j : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro A b z
    rw [points]
    split_ifs with h
    · constructor
      · intro _
        refine ⟨fun j => j.elim0, fun i => ?_⟩
        rw [Finset.univ_eq_empty, Finset.sum_empty]
        exact h i
      · intro _
        rw [List.mem_singleton]
        exact Subsingleton.elim _ _
    · constructor
      · intro hz
        exact absurd hz List.not_mem_nil
      · rintro ⟨_, hf⟩
        refine absurd (fun i => ?_) h
        have h1 := hf i
        rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
        exact h1
  | succ n ih =>
    intro A b z
    rw [points]
    split_ifs with h
    · rw [List.mem_append, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨z', hz', rfl⟩ | ⟨z', hz', rfl⟩)
        · obtain ⟨h01, hf⟩ := (ih _ _ z').mp hz'
          refine ⟨fun j => ?_, fun i => ?_⟩
          · refine Fin.cases ?_ (fun j' => ?_) j
            · exact Or.inl rfl
            · exact h01 j'
          · have h1 := hf i
            rw [Fin.sum_univ_succ]
            simpa using h1
        · obtain ⟨h01, hf⟩ := (ih _ _ z').mp hz'
          refine ⟨fun j => ?_, fun i => ?_⟩
          · refine Fin.cases ?_ (fun j' => ?_) j
            · exact Or.inr rfl
            · exact h01 j'
          · have h1 := hf i
            rw [Fin.sum_univ_succ]
            have h2 : b i - A i 0 ≤ ∑ j : Fin n, A i j.succ * ((z' j : ℤ) : ℝ) := h1
            simp only [Fin.cons_zero, Fin.cons_succ, Int.cast_one, mul_one]
            linarith
      · rintro ⟨h01, hf⟩
        rcases h01 0 with h0 | h0
        · refine Or.inl ⟨fun j => z j.succ, (ih _ _ _).mpr ⟨fun j => h01 j.succ, fun i => ?_⟩, ?_⟩
          · have h1 := hf i
            rw [Fin.sum_univ_succ] at h1
            simpa [h0] using h1
          · funext j
            refine Fin.cases ?_ (fun j' => ?_) j
            · rw [Fin.cons_zero, h0]
            · rw [Fin.cons_succ]
        · refine Or.inr ⟨fun j => z j.succ, (ih _ _ _).mpr ⟨fun j => h01 j.succ, fun i => ?_⟩, ?_⟩
          · have h1 := hf i
            rw [Fin.sum_univ_succ] at h1
            simp only [h0, Int.cast_one, mul_one] at h1
            show b i - A i 0 ≤ ∑ j : Fin n, A i j.succ * ((z j.succ : ℤ) : ℝ)
            linarith
          · funext j
            refine Fin.cases ?_ (fun j' => ?_) j
            · rw [Fin.cons_zero, h0]
            · rw [Fin.cons_succ]
    · constructor
      · intro hz
        exact absurd hz List.not_mem_nil
      · rintro ⟨h01, hf⟩
        refine absurd (fun i => ?_) h
        refine (hf i).trans (Finset.sum_le_sum fun j _ => ?_)
        show A i j * ((z j : ℤ) : ℝ) ≤ max 0 (A i j)
        rcases h01 j with hj | hj
        · rw [hj, Int.cast_zero, mul_zero]
          exact le_max_left _ _
        · rw [hj, Int.cast_one, mul_one]
          exact le_max_right _ _

end MO159561

theorem OMA.solution : type_of% @OMA.S_mo_159561.main := by
  intro m n A b _ hbox _ z
  rw [MO159561.mem_points]
  constructor
  · exact fun h => h.2
  · intro hf
    refine ⟨fun j => ?_, hf⟩
    obtain ⟨h0, h1⟩ := hbox _ hf j
    have h0' : 0 ≤ z j := by exact_mod_cast h0
    have h1' : z j ≤ 1 := by exact_mod_cast h1
    omega
