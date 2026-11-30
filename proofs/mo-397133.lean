import OMAStatements.S_mo_397133

open OMA.S_mo_397133

theorem OMA.solution : type_of% @OMA.S_mo_397133.main := by
  classical
  intro n A _
  have self (T : Mat n) : T ∈ orbit T :=
    ⟨1, (Matrix.unitaryGroup (Fin n) ℂ).one_mem, by simp⟩
  have comp (T : Mat n) (V : Mat n) (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) :
      orbit (V * T * star V) ⊆ orbit T := by
    rintro B ⟨W,hW,rfl⟩
    exact ⟨W * V, (Matrix.unitaryGroup (Fin n) ℂ).mul_mem hW hV,
      by simp [mul_assoc]⟩
  have same (B : Mat n) (hB : B ∈ orbit A) : orbit B = orbit A := by
    obtain ⟨V,hV,rfl⟩ := hB
    apply Set.Subset.antisymm (comp A V hV)
    have back := comp (V * A * star V) (star V) (Unitary.star_mem hV)
    have idV := Unitary.star_mul_self_of_mem hV
    have cancel : star V * (V * A * star V) * star (star V) = A := by
      rw [star_star]
      calc
        _ = (star V * V) * A * (star V * V) := by simp only [mul_assoc]
        _ = A := by rw [idV, one_mul, mul_one]
    rwa [cancel] at back
  have compactU : IsCompact (Matrix.unitaryGroup (Fin n) ℂ : Set (Mat n)) := by
    have K := isCompact_univ_pi (fun _ : Fin n => isCompact_univ_pi
      (fun _ : Fin n => isCompact_closedBall (0 : ℂ) 1))
    apply K.of_isClosed_subset (show IsClosed (unitary (Mat n) : Set (Mat n)) from isClosed_unitary)
    intro U hU i _ j _
    simpa using entry_norm_bound_of_unitary hU i j
  have compactA : IsCompact (orbit A) :=
    compactU.image (show Continuous (fun U : Mat n => U * A * star U) by fun_prop)
  have step (cs : List (Coord n)) : ∀ s : Set (Mat n), IsCompact s → s.Nonempty →
      (minima cs s).Nonempty ∧ minima cs s ⊆ s ∧
      ∀ X ∈ minima cs s, ∀ Y ∈ minima cs s, ∀ c ∈ cs, entry c X = entry c Y := by
    induction cs with
    | nil => intro s _ hs; exact ⟨hs, Set.Subset.rfl, by simp⟩
    | cons c cs ih =>
      intro s hs hn
      have cont : Continuous (entry c) := by
        unfold entry
        split <;> fun_prop
      obtain ⟨z,hz,hmin⟩ := hs.exists_isMinOn hn cont.continuousOn
      let t := {X ∈ s | ∀ Y ∈ s, entry c X ≤ entry c Y}
      have heq : t = s ∩ {X | entry c X = entry c z} := by
        ext X
        constructor
        · rintro ⟨hx,h⟩
          exact ⟨hx, le_antisymm (h z hz) (hmin hx)⟩
        · rintro ⟨hx,he⟩
          exact ⟨hx, fun Y hy => (le_of_eq he).trans (hmin hy)⟩
      have ct : IsCompact t := heq ▸ hs.inter_right (isClosed_eq cont continuous_const)
      obtain ⟨non,sub,eq⟩ := ih t ct ⟨z,hz,fun _ hy => hmin hy⟩
      refine ⟨non,fun _ h => (sub h).1,?_⟩
      intro X hX Y hY a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_antisymm ((sub hX).2 Y (sub hY).1) ((sub hY).2 X (sub hX).1)
      · exact eq X hX Y hY a ha
  obtain ⟨⟨N,hN⟩,sub,eq⟩ := step (coords n) (orbit A) compactA ⟨A,self A⟩
  refine ⟨N, ⟨sub hN, fun B hB => (same B hB).symm ▸ hN⟩, ?_⟩
  intro Y hY
  have hy := hY.2 A (self A)
  ext i j
  apply Complex.ext
  · exact eq Y hy N hN (i,j,false) (by simp [coords])
  · exact eq Y hy N hN (i,j,true) (by simp [coords])
