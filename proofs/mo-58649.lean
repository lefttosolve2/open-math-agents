import OMAStatements.S_mo_58649
import Mathlib
open FirstOrder FirstOrder.Language
theorem OMA.solution : type_of% @OMA.S_mo_58649.main := by
  classical
  intro L M inst A B C hB hC
  let t (x : M) : Bool := decide (x ∉ A)
  letI : L.Structure (M × Bool) := {
    funMap := fun s x => (Structure.funMap s (Prod.fst ∘ x), if ∃ i, (x i).2 = true then t (Structure.funMap s (Prod.fst ∘ x)) else false)
    RelMap := fun r x => Structure.RelMap r (Prod.fst ∘ x) }
  let f : L.Embedding B (M × Bool) := {
    toFun := fun x => (x.val,false)
    inj' := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
    map_fun' := by
      intro n s x
      apply Prod.ext
      · rfl
      · change false = (if ∃ i : Fin n, false = true then _ else false)
        simp
    map_rel' := by intros; rfl }
  let g : L.Embedding C (M × Bool) := {
    toFun := fun x => (x.val,t x.val)
    inj' := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
    map_fun' := by
      intro n s x
      apply Prod.ext
      · rfl
      · change t (Structure.funMap s (fun i => (x i).val)) = (if ∃ i, t (x i).val = true then _ else false)
        split
        · rfl
        · rename_i h
          have hall : ∀ i, (x i).val ∈ A := by simpa [t] using h
          have hm : Structure.funMap s (fun i => (x i).val) ∈ A := A.fun_mem s _ hall
          simpa [t] using hm
    map_rel' := by intros; rfl }
  refine ⟨_, inferInstance, f, g, ?_, ?_⟩
  · intro x
    apply Prod.ext
    · rfl
    · change false = decide (x.val ∉ A)
      simp [x.property]
  · ext z
    constructor
    · rintro ⟨⟨b,rfl⟩, c, hc⟩
      have he : c.val = b.val := congrArg Prod.fst hc
      have ht : t c.val = false := congrArg Prod.snd hc
      have ha : c.val ∈ A := by simpa [t] using ht
      exact ⟨⟨b.val, he ▸ ha⟩, rfl⟩
    · rintro ⟨a,rfl⟩
      refine ⟨⟨_,rfl⟩, A.inclusion hC a, ?_⟩
      apply Prod.ext
      · rfl
      · change decide (a.val ∉ A) = false
        simp [a.property]
