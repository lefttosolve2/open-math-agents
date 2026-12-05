import OMAStatements.S_mo_480978
import Mathlib
open OMA.S_mo_480978 Set
private theorem replay {n} (d : Deal n) (h : Hist n) : d ∈ candidates h ↔ play d h.length = h := by
 induction h with
 | nil => simp [candidates, play]
 | cons r h ih =>
   change (d ∈ candidates h ∧ record h d (fun i => strategy h i (d i)) = r) ↔ _
   simp only [List.length_cons, play, List.cons.injEq]
   rw [ih]
   constructor
   · rintro ⟨e, a⟩
     exact ⟨by simpa only [e] using a, e⟩
   · rintro ⟨a,e⟩
     exact ⟨e, by simpa only [e] using a⟩
theorem OMA.solution : type_of% @OMA.S_mo_480978.main := by
 classical
 intro n hn h i x hi hc hx b
 unfold survival
 apply ENNReal.div_le_div_right
 change mass i x ({d | play d h.length = h} ∩ {d | win h d i b}) ≤ mass i x ({d | play d h.length = h} ∩ {d | win h d i (strategy h i x)})
 have e : {d : Deal n | play d h.length = h} = candidates h := Set.ext fun d => (replay d h).symm
 rw [e]
 let f := fun c => mass i x (candidates h ∩ {d | win h d i c})
 change f b ≤ f (decide (f false ≤ f true))
 by_cases a : f false ≤ f true
 · cases b <;> simp [a]
 · cases b <;> simp [a, le_of_not_ge a]
