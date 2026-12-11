import OMAStatements.S_mo_411871

open OMA.S_mo_411871 in
theorem OMA.solution : type_of% @OMA.S_mo_411871.main := by
  classical
  intro n hn f hf
  have hand : ∀ a b (p q : NNReal → Prop), Stable a b p → Stable a b q →
      Stable a b (fun t => p t ∧ q t) := by
    rintro a b p q ⟨D1, h1⟩ ⟨D2, h2⟩
    refine ⟨D1 ∪ D2, fun s t has hst htb hD => ?_⟩
    have e1 := h1 s t has hst htb (fun u hu => hD u (Finset.mem_union_left _ hu))
    have e2 := h2 s t has hst htb (fun u hu => hD u (Finset.mem_union_right _ hu))
    exact and_congr e1 e2
  have hnot : ∀ a b (p : NNReal → Prop), Stable a b p → Stable a b (fun t => ¬ p t) := by
    rintro a b p ⟨D, h⟩
    exact ⟨D, fun s t has hst htb hD => not_congr (h s t has hst htb hD)⟩
  constructor
  · intro H L c a b hab
    let A : Set (E n) := {x | L x < c}
    let B : Set (E n) := {x | c ≤ L x}
    have hP : Partition ({A, B} : Finset (Set (E n))) := by
      refine ⟨?_, ?_⟩
      · intro X hX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl
        · exact Cell.lt L c
        · exact Cell.ge L c
      · intro x
        by_cases hx : L x < c
        · refine ⟨A, ⟨by simp, hx⟩, ?_⟩
          rintro X ⟨hX, hxX⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl
          · rfl
          · exact absurd (show c ≤ L x from hxX) (not_le.mpr hx)
        · refine ⟨B, ⟨by simp, (show c ≤ L x from not_lt.mp hx)⟩, ?_⟩
          rintro X ⟨hX, hxX⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl
          · exact absurd (show L x < c from hxX) hx
          · rfl
    exact H _ hP a b hab A (by simp)
  · intro H P hP a b hab A hA
    have hc := hP.1 A hA
    clear hP hA
    induction hc with
    | whole => exact ⟨∅, fun s t _ _ _ _ => by simp⟩
    | lt L c => exact H L c a b hab
    | ge L c =>
      have := hnot a b _ (H L c a b hab)
      simpa [not_lt] using this
    | meet _ _ ihA ihB => exact hand a b _ _ ihA ihB
