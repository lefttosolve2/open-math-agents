import OMAStatements.S_mo_401998
import Mathlib

-- Problem: mo-401998
-- Upstream: https://mathoverflow.net/questions/401998
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux401998
open OMA.S_mo_401998

theorem comp_succ (j : ℕ) : compositions (j+1) = (Finset.range (j+1)).attach.biUnion fun t =>
      (compositions t.val).image (List.cons (j+1-t.val)) := by
  rw [compositions]

theorem table_succ (α : ℂ) (n j : ℕ) : table α n (j+1) = ∑ t ∈ (Finset.range (j+1)).attach,
      α ^ (j-t.val) * (n.ascFactorial (3*(j+1-t.val)) : ℂ) *
        table α (n+3*(j+1-t.val)-1) t.val := by
  rw [table]

theorem len_le : ∀ t rs, rs ∈ compositions t → rs.length ≤ t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro rs hrs
    cases t with
    | zero =>
      rw [compositions] at hrs
      simp at hrs; subst hrs; simp
    | succ j =>
      rw [comp_succ] at hrs
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image] at hrs
      obtain ⟨⟨u, hu⟩, l, hl, rfl⟩ := hrs
      have hu' := Finset.mem_range.mp hu
      have := ih u hu' l hl
      simp; omega

theorem key : ∀ k n (α : ℂ), (∑ rs ∈ compositions k, α ^ (k-rs.length) * (risingProduct n rs : ℂ))
    = table α n k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n α
    cases k with
    | zero =>
      rw [compositions, table]; simp [risingProduct]
    | succ j =>
      rw [comp_succ, table_succ, Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        rintro ⟨t, ht⟩ _
        have ht' := Finset.mem_range.mp ht
        rw [Finset.sum_image (fun a _ b _ h => List.cons_injective h)]
        rw [← ih t ht' (n+3*(j+1-t)-1) α, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro rs hrs
        have hl := len_le t rs hrs
        simp only [List.length_cons, risingProduct, Nat.cast_mul]
        have : j + 1 - (rs.length + 1) = (j - t) + (t - rs.length) := by omega
        rw [this, pow_add]
        ring
      · intro x _ y _ hxy
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro l hx hy
        simp only [Finset.mem_image] at hx hy
        obtain ⟨a, _, rfl⟩ := hx
        obtain ⟨b, _, hb⟩ := hy
        have h1 := (List.cons.inj hb).1
        have hx' := Finset.mem_range.mp x.2
        have hy' := Finset.mem_range.mp y.2
        exact hxy (Subtype.ext (by omega))

end OMA.Aux401998

theorem OMA.solution : type_of% @OMA.S_mo_401998.main := by
  intro n k a _
  exact OMA.Aux401998.key k n _
