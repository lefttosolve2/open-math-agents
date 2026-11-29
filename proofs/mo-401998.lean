import OMAStatements.S_mo_401998

open OMA.S_mo_401998

private theorem length_le {k : ℕ} {rs : List ℕ} (h : rs ∈ compositions k) : rs.length ≤ k := by
  induction k using Nat.strong_induction_on generalizing rs with
  | h k ih =>
    cases k with
    | zero => simp [compositions] at h; simp [h]
    | succ j =>
      rw [compositions] at h
      obtain ⟨t, _, hm⟩ := Finset.mem_biUnion.mp h
      obtain ⟨xs, hx, rfl⟩ := Finset.mem_image.mp hm
      have ht := Finset.mem_range.mp t.property
      have := ih t.val ht hx
      simp only [List.length_cons]
      omega

private theorem recurrence (α : ℂ) (k n : ℕ) :
    (∑ rs ∈ compositions k, α ^ (k-rs.length) * (risingProduct n rs : ℂ)) = table α n k := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    cases k with
    | zero => simp [compositions, risingProduct, table]
    | succ j =>
      rw [compositions, table, Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro t _
        have ht := Finset.mem_range.mp t.property
        rw [Finset.sum_image, ← ih t.val ht, Finset.mul_sum]
        · apply Finset.sum_congr rfl
          intro rs hrs
          have hl := length_le hrs
          have he : j+1-(rs.length+1) = (j-t.val)+(t.val-rs.length) := by omega
          simp only [List.length_cons, risingProduct, Nat.cast_mul, he, pow_add]
          ring
        · exact fun _ _ _ _ he => List.cons.inj he |>.2
      · intro t _ u _ htu
        apply Finset.disjoint_left.mpr
        intro rs h1 h2
        obtain ⟨xs, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨ys, _, hy⟩ := Finset.mem_image.mp h2
        have hhead := (List.cons.inj hy).1
        have ht := Finset.mem_range.mp t.property
        have hu := Finset.mem_range.mp u.property
        apply htu
        apply Subtype.ext
        omega

theorem OMA.solution : type_of% @OMA.S_mo_401998.main := by
  intro n k a _
  exact recurrence _ k n
