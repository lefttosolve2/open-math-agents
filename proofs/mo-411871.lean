import OMAStatements.S_mo_411871
open OMA.S_mo_411871 Finset
theorem OMA.solution : type_of% @OMA.S_mo_411871.main := by
  refine fun n _ f _ => ⟨fun h L c a b hab => ?_, fun h P hp a b hab A hA => ?_⟩
  · let S := {x | L x < c}; let T := {x | c ≤ L x}
    refine h {S, T} ⟨fun A hA => ?_, fun x => ?_⟩ a b hab S (by simp)
    · rcases mem_insert.1 hA with rfl | hA
      exacts [.lt L c, mem_singleton.1 hA ▸ .ge L c]
    · by_cases hx : L x < c <;>
      refine ⟨if x ∈ S then S else T, by simp_all [S, T, ← not_lt], ?_⟩ <;>
      rintro B ⟨hB, hxB⟩ <;>
      rcases show B = S ∨ B = T by simpa using hB with rfl | rfl <;>
      simp_all [S, T, ← not_lt]
  · replace hA := hp.1 A hA; induction hA with
    | whole => exact ⟨∅, by simp⟩
    | lt => exact h _ _ a b hab
    | ge => exact (h _ _ a b hab).imp fun D d s t p q r u => by simpa using (d s t p q r u).not
    | meet _ _ i j =>
      let ⟨D, d⟩ := i; let ⟨F, e⟩ := j
      exact ⟨D ∪ F, fun s t p q r w => (d s t p q r (fun u h => w u (by simp [h]))).and (e s t p q r (fun u h => w u (by simp [h])))⟩
