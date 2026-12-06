import OMAStatements.S_mo_387203

-- Reduction mo-387203.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_387203_R1

open OMA.S_mo_387203

def H1 : Prop := (∀ (v : List Vec) (c : Vec), query v c = true ↔ reaches v c)

def H2 : Prop := (∀ v : List Vec, (sums (v.take (v.length/2))).length = 2^(v.length/2) ∧
      (sums (v.drop (v.length/2))).length = 2^(v.length-v.length/2))

def H3 : Prop := (∀ v : List Vec, reaches v (vert v) ↔ reaches v (horiz v))

def H4 : Prop := (∀ (v : List ℤ) (t : ℤ), (v.Nodup → (encode v t).Nodup) ∧
      (reaches v t ↔ reaches (encode v t) (vert (encode v t))) ∧
      (reaches v t ↔ reaches (encode v t) (horiz (encode v t))))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_387203.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_387203_R1
