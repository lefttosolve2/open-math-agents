import OMAStatements.S_mo_79644

open OMA.S_mo_79644 Filter

/-!
Choose an order independently for each finite window. An ultrafilter containing
all tails decides which of the two comparisons holds on a large set of windows.
Each instance of transitivity or invariance uses only finitely many coordinates.
-/
theorem OMA.solution : type_of% @OMA.S_mo_79644.main := by
  classical
  intro G
  constructor
  · rintro ⟨r,⟨ir,tr,tot⟩,inv⟩ n
    refine ⟨fun a b => r a.val b.val,⟨fun a => ir _,fun _ _ _ => tr _ _ _,
      fun a b hab => tot _ _ (fun e => hab (Fin.ext e))⟩,?_⟩
    intro g a b c d hc hd
    simpa only [hc,hd] using inv g a b
  · intro windows
    choose r hr hi using windows
    let R (n x y : ℕ) : Prop := ∃ (hx : x < n) (hy : y < n), r n ⟨x,hx⟩ ⟨y,hy⟩
    let U := Ultrafilter.of (atTop : Filter ℕ)
    have large (x : ℕ) : ∀ᶠ n in U, x < n :=
      (eventually_gt_atTop x).filter_mono (Ultrafilter.of_le _)
    refine ⟨fun x y => ∀ᶠ n in U, R n x y,⟨?_,?_,?_⟩,?_⟩
    · intro x h
      obtain ⟨n,hx,hy,hrel⟩ := h.exists
      exact (hr n).1 _ hrel
    · intro x y z hxy hyz
      filter_upwards [hxy,hyz] with n h₁ h₂
      obtain ⟨hx,hy,h₁⟩ := h₁
      obtain ⟨_,hz,h₂⟩ := h₂
      exact ⟨hx,hz,(hr n).2.1 _ _ _ h₁ h₂⟩
    · intro x y hxy
      apply Ultrafilter.eventually_or.mp
      filter_upwards [large x,large y] with n hx hy
      have ne : (⟨x,hx⟩ : Fin n) ≠ ⟨y,hy⟩ := fun h => hxy (congrArg Fin.val h)
      rcases (hr n).2.2 _ _ ne with h | h
      · exact Or.inl ⟨hx,hy,h⟩
      · exact Or.inr ⟨hy,hx,h⟩
    · intro g x y
      have agree : ∀ᶠ n in U, R n x y ↔ R n (g.val x) (g.val y) := by
        filter_upwards [large x,large y,large (g.val x),large (g.val y)] with n hx hy hX hY
        have e := hi n g ⟨x,hx⟩ ⟨y,hy⟩ ⟨g.val x,hX⟩ ⟨g.val y,hY⟩ rfl rfl
        exact ⟨fun ⟨_,_,h⟩ => ⟨hX,hY,e.mp h⟩, fun ⟨_,_,h⟩ => ⟨hx,hy,e.mpr h⟩⟩
      exact ⟨fun h => (agree.and h).mono (fun _ ⟨e,h'⟩ => e.mp h'),
        fun h => (agree.and h).mono (fun _ ⟨e,h'⟩ => e.mpr h')⟩
