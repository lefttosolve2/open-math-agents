import OMAStatements.S_mo_11647

namespace MO11647
open OMA.S_mo_11647

private def point {V : Type} (v : V) (k : ℕ) : Formula V :=
  .conj (.ltNum v (k+1)) (.neg (.ltNum v k))

private theorem point_spec {V : Type} (v : V) (k : ℕ) (a : V → ℕ) :
    (point v k).Holds a ↔ a v = k := by
  change (a v < k+1 ∧ ¬ a v < k) ↔ a v = k
  omega

private theorem unary (A : Finset ℕ) :
    ∃ p : Formula Unit, ∀ x, p.Holds (one x) ↔ x ∈ A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨.falsum, by simp [Formula.Holds]⟩
  | insert k s _ ih =>
    obtain ⟨p,h⟩ := ih
    refine ⟨.disj (point () k) p, ?_⟩
    intro x
    change ((point () k).Holds (one x) ∨ p.Holds (one x)) ↔ x ∈ insert k s
    rw [point_spec, h, Finset.mem_insert]
    rfl

private theorem binary (E : Finset (ℕ × ℕ)) :
    ∃ q : Formula Bool, ∀ x y, q.Holds (two x y) ↔ (x,y) ∈ E := by
  induction E using Finset.induction_on with
  | empty => exact ⟨.falsum, by simp [Formula.Holds]⟩
  | insert a s _ ih =>
    obtain ⟨q,h⟩ := ih
    rcases a with ⟨i,j⟩
    refine ⟨.disj (.conj (point false i) (point true j)) q, ?_⟩
    intro x y
    change (((point false i).Holds (two x y) ∧ (point true j).Holds (two x y)) ∨
      q.Holds (two x y)) ↔ (x,y) ∈ insert (i,j) s
    rw [point_spec, point_spec, h, Finset.mem_insert]
    simp [two]

end MO11647

open OMA.S_mo_11647

theorem OMA.solution : type_of% @OMA.S_mo_11647.main := by
  classical
  refine ⟨MO11647.unary, MO11647.binary, ?_⟩
  intro n R
  let E : Finset (ℕ × ℕ) := ((Finset.range n) ×ˢ (Finset.range n)).filter fun t =>
    ∃ (i j : Fin n), i.val = t.1 ∧ j.val = t.2 ∧ R i j
  obtain ⟨q,h⟩ := MO11647.binary E
  refine ⟨.ltNum () n, q, fun _ => Iff.rfl, ?_⟩
  intro i j
  rw [h]
  change (i.val,j.val) ∈ ((Finset.range n) ×ˢ (Finset.range n)).filter _ ↔ R i j
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, k,l,hk,hl,hr⟩
    have hk' : k = i := Fin.ext hk
    have hl' : l = j := Fin.ext hl
    simpa [hk',hl'] using hr
  · intro hr
    exact ⟨⟨i.isLt,j.isLt⟩,i,j,rfl,rfl,hr⟩
