import OMAStatements.S_mo_224341

open OMA.S_mo_224341

theorem OMA.solution : type_of% @OMA.S_mo_224341.main := by
  intro a b
  have hTT : form a b (true, true) = 2 * b := by simp [form, sign]
  have hTF : form a b (true, false) = -(2 * b) := by simp [form, sign]
  have hFT : form a b (false, true) = -(2 * b) := by simp [form, sign]
  have hFF : form a b (false, false) = 2 * b := by simp [form, sign]
  have huniv : (Finset.univ : Finset (Bool × Bool)) =
      {(true, true), (true, false), (false, true), (false, false)} := by decide
  unfold count
  rw [huniv]
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have e : (({(true, true), (true, false), (false, true), (false, false)} : Finset (Bool × Bool)).filter
        (fun v => 0 ≤ form a b v)) = {(true, false), (false, true)} := by
      ext v
      rcases v with ⟨_ | _, _ | _⟩ <;> simp [hTT, hTF, hFT, hFF] <;> linarith
    rw [e]
    exact ⟨by decide, fun _ => by decide⟩
  · subst hb
    refine ⟨?_, fun h => absurd rfl h⟩
    have e : (({(true, true), (true, false), (false, true), (false, false)} : Finset (Bool × Bool)).filter
        (fun v => 0 ≤ form a 0 v)) = {(true, true), (true, false), (false, true), (false, false)} := by
      ext v
      rcases v with ⟨_ | _, _ | _⟩ <;> simp [hTT, hTF, hFT, hFF]
    rw [e]
    decide
  · have e : (({(true, true), (true, false), (false, true), (false, false)} : Finset (Bool × Bool)).filter
        (fun v => 0 ≤ form a b v)) = {(true, true), (false, false)} := by
      ext v
      rcases v with ⟨_ | _, _ | _⟩ <;> simp [hTT, hTF, hFT, hFF] <;> linarith
    rw [e]
    exact ⟨by decide, fun _ => by decide⟩
