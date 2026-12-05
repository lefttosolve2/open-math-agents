import OMAStatements.S_arxiv_2112_08886
import Mathlib

/-!
Write f* for the left conjugate and g° for the right conjugate. A case analysis on EReal gives
c - a ≤ b → c - b ≤ a for real c, whence f*° ≤ f and (g°)* ≤ g; with antitonicity, (g°)*° = g°.
An envelope h satisfies h* y ≤ t for every (y, t) in S, so h ≤ h*°. Conversely, if f*° = f then f
is the envelope of S = {(y, t) | f* y ≤ t}, by a case analysis on the value of f* y.
-/

open OMA.S_arxiv_2112_08886 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_08886.main := by
  intro X Y _ _ Φ f
  have sw : ∀ (c : ℝ) (a b : EReal), (c : EReal) - a ≤ b → (c : EReal) - b ≤ a := by
    intro c a b h
    induction a with
    | bot =>
      rw [EReal.coe_sub_bot, top_le_iff] at h
      rw [h, EReal.sub_top]
    | top => exact le_top
    | coe a =>
      induction b with
      | bot =>
        rw [← EReal.coe_sub, le_bot_iff] at h
        exact absurd h (EReal.coe_ne_bot _)
      | top => rw [EReal.sub_top]; exact bot_le
      | coe b =>
        rw [← EReal.coe_sub] at h ⊢
        rw [EReal.coe_le_coe_iff] at h ⊢
        linarith
  have h1 : ∀ f : X → EReal, rightConj Φ (leftConj Φ f) ≤ f := by
    intro f x
    unfold rightConj
    refine iSup_le fun y => sw _ _ _ ?_
    unfold leftConj
    exact le_iSup (fun x' => (Φ x' y : EReal) - f x') x
  have h1' : ∀ g : Y → EReal, leftConj Φ (rightConj Φ g) ≤ g := by
    intro g y
    unfold leftConj
    refine iSup_le fun x => sw _ _ _ ?_
    unfold rightConj
    exact le_iSup (fun y' => (Φ x y' : EReal) - g y') y
  have anti : ∀ g₁ g₂ : Y → EReal, g₁ ≤ g₂ → rightConj Φ g₂ ≤ rightConj Φ g₁ := by
    intro g₁ g₂ h x
    exact iSup_mono fun y => EReal.sub_le_sub le_rfl (h y)
  have h3 : ∀ g : Y → EReal, rightConj Φ (leftConj Φ (rightConj Φ g)) = rightConj Φ g :=
    fun g => le_antisymm (h1 _) (anti _ _ (h1' g))
  have step : ∀ (h : X → EReal) (x : X) (y : Y) (t : ℝ), leftConj Φ h y ≤ t →
      (((Φ x y - t : ℝ)) : EReal) ≤ rightConj Φ (leftConj Φ h) x := by
    intro h x y t ht
    rw [EReal.coe_sub]
    exact (EReal.sub_le_sub le_rfl ht).trans
      (le_iSup (fun y' => (Φ x y' : EReal) - leftConj Φ h y') y)
  refine ⟨⟨?_, ?_⟩, ⟨fun h => ⟨_, h.symm⟩, ?_⟩⟩
  · rintro ⟨S, rfl⟩
    refine le_antisymm (h1 _) fun x => iSup_le fun p => step _ x _ _ ?_
    unfold leftConj
    refine iSup_le fun x' => sw _ _ _ ?_
    rw [← EReal.coe_sub]
    exact le_iSup (fun p : S => (((Φ x' p.val.1 - p.val.2 : ℝ)) : EReal)) p
  · intro h
    refine ⟨{p | leftConj Φ f p.1 ≤ p.2}, ?_⟩
    funext x
    rw [← congrFun h x]
    apply le_antisymm
    · unfold rightConj
      refine iSup_le fun y => ?_
      have hm : ∀ t : ℝ, leftConj Φ f y ≤ t →
          (((Φ x y - t : ℝ)) : EReal) ≤ envelope Φ {p | leftConj Φ f p.1 ≤ p.2} x :=
        fun t ht => le_iSup
          (fun p : {p : Y × ℝ | leftConj Φ f p.1 ≤ p.2} => (((Φ x p.val.1 - p.val.2 : ℝ)) : EReal))
          ⟨(y, t), ht⟩
      generalize leftConj Φ f y = u at hm ⊢
      induction u with
      | bot =>
        rw [EReal.coe_sub_bot, top_le_iff, EReal.eq_top_iff_forall_lt]
        intro M
        refine lt_of_lt_of_le ?_ (hm (Φ x y - (M + 1)) bot_le)
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
      | coe r =>
        rw [← EReal.coe_sub]
        exact hm r le_rfl
      | top =>
        rw [EReal.sub_top]
        exact bot_le
    · exact iSup_le fun p => step f x p.1.1 p.1.2 p.2
  · rintro ⟨g, rfl⟩
    exact h3 g
