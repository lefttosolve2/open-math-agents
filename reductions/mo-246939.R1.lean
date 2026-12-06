import OMAStatements.S_mo_246939

-- Reduction mo-246939.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_246939_R1

open OMA.S_mo_246939

def H1 : Prop := (∃ e : ∀ X Y : Type, (F X → Y) ≃ (X → G Y),
      (∀ (X Y : Type) (k : F X → Y) (x : X) (b : Bool), e X Y k x b = k (x,b)) ∧
      (∀ (X : Type) (x : X), e X (F X) id x = eta x))

def H2 : Prop := (∀ {X Y Z : Type} (f : X → Z) (g : Y → Z), Function.Bijective (cmp f g))

def H3 : Prop := (∀ {X Y Z : Type} (f : X → Z) (g : Y → Z), Function.Bijective (fm f) → Function.Bijective (fm (fun p : Pull f g => p.val.2)))

def H4 : Prop := ¬ Function.Bijective (sliceCounit (fm (fun _ : Bool => (PUnit.unit : PUnit)))) ∧ ¬ Function.Bijective (fm (leftMap (fun _ : Bool => (PUnit.unit : PUnit))))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_246939.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_246939_R1
