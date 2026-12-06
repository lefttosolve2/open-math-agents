import OMAStatements.S_mo_71011

-- Reduction mo-71011.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_71011_R1

open OMA.S_mo_71011

def H1 : Prop := (∀ n (w : Path n), ∃ e : Fin n ≃ Fin n, ∀ t, (e t).val=rank w t)

def H2 : Prop := (∀ n (j : Fin n), variance j = 1-(mean j)^2 ∧
      mean j = (∑ t : Fin n,
        ((countFromTable t.val (n-t.val-1) j.val true : ℝ) -
          (countFromTable t.val (n-t.val-1) j.val false : ℝ)))/(2:ℝ)^n)

def H3 : Prop := (∀ n (j : Fin n), 0 ≤ ∑ k : Fin n with k ≤ j, mean k)

def H4 : Prop := (∀ (score : ℤ → Bool) (goal : Option ℤ) (n : ℕ) (x : ℤ) (k : ℕ),
      massTable score goal n x k =
        (Finset.univ.filter (fun w : Path n ↦ accepts goal (location x w n) ∧
          occupation score x w=k)).card) ∧ (∀ a b j s, countSign a b j s=countFromTable a b j s)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_71011.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_71011_R1
