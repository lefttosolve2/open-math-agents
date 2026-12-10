import OMAStatements.S_mo_401998

namespace OMA.P401998
open OMA.S_mo_401998

theorem len_le : ∀ t : ℕ, ∀ rs ∈ compositions t, rs.length ≤ t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro rs hrs
    cases t with
    | zero =>
      rw [compositions.eq_1] at hrs
      simp at hrs
      simp [hrs]
    | succ j =>
      rw [compositions.eq_2] at hrs
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image] at hrs
      obtain ⟨⟨s, hs⟩, rs', hrs', rfl⟩ := hrs
      have hs' := Finset.mem_range.mp hs
      have := ih s hs' rs' hrs'
      simp only [List.length_cons]
      omega

theorem key (α : ℂ) : ∀ (k n : ℕ),
    (∑ rs ∈ compositions k, α ^ (k - rs.length) * (risingProduct n rs : ℂ)) =
      table α n k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n
    cases k with
    | zero =>
      rw [compositions.eq_1, table.eq_1]
      simp [risingProduct]
    | succ j =>
      rw [compositions.eq_2, table.eq_2, Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        rintro ⟨t, ht⟩ _
        have ht' := Finset.mem_range.mp ht
        rw [Finset.sum_image (fun x _ y _ h => List.cons_injective h)]
        rw [← ih t ht' (n + 3 * (j + 1 - t) - 1), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro rs hrs
        have hl := len_le t rs hrs
        simp only [List.length_cons, risingProduct, Nat.cast_mul]
        have e : j + 1 - (rs.length + 1) = (j - t) + (t - rs.length) := by omega
        rw [e, pow_add]
        ring
      · intro x _ y _ hxy
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro l hl1 hl2
        simp only [Finset.mem_image] at hl1 hl2
        obtain ⟨a, _, rfl⟩ := hl1
        obtain ⟨b, _, hb⟩ := hl2
        have hx := Finset.mem_range.mp x.2
        have hy := Finset.mem_range.mp y.2
        have := (List.cons_eq_cons.mp hb).1
        apply hxy
        apply Subtype.ext
        omega

end OMA.P401998

theorem OMA.solution : type_of% @OMA.S_mo_401998.main := by
  intro n k a _
  exact OMA.P401998.key _ k n
