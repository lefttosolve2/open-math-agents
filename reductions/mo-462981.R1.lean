import OMAStatements.S_mo_462981

-- Reduction mo-462981.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_462981_R1

open OMA.S_mo_462981

def H1 : Prop := valid 344 cover344

def H2 : Prop := cover344.length = 50

def H3 : Prop := cover344.all (fun c => c.2 % 4 == 0)

def H4 : Prop := valid 47 cover47 ∧ heft cover47 = 1727336269/1610012880 ∧ valid 123 cover123 ∧ heft cover123 = 1568262870808046655281038603/1456206771882744500227408800

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_462981.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_462981_R1
