import OMAStatements.S_arxiv_2112_08886

namespace OMA.P_arxiv_2112_08886

open OMA.S_arxiv_2112_08886

private lemma ereal_sub_le_iff_swap (c : ℝ) (a b : EReal) :
    (c : EReal) - a ≤ b ↔ (c : EReal) - b ≤ a := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => simp
    | coe y => simp [← EReal.coe_sub]
    | top => simp
  | coe x =>
    induction b using EReal.rec with
    | bot => simp [← EReal.coe_sub]
    | coe y =>
      rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith
    | top => simp
  | top =>
    induction b using EReal.rec with
    | bot => simp
    | coe y => simp
    | top => simp

private lemma rightConj_leftConj_le {X Y : Type} (Φ : X → Y → ℝ) (f : X → EReal) (x : X) :
    rightConj Φ (leftConj Φ f) x ≤ f x := by
  unfold rightConj
  refine iSup_le fun y => ?_
  rw [ereal_sub_le_iff_swap]
  exact le_iSup (fun x' => (Φ x' y : EReal) - f x') x

private lemma rightConj_leftConj_eq_of_eq_rightConj {X Y : Type} (Φ : X → Y → ℝ)
    (f : X → EReal) (g : Y → EReal) (hfg : f = rightConj Φ g) :
    rightConj Φ (leftConj Φ f) = f := by
  ext x
  refine le_antisymm (rightConj_leftConj_le Φ f x) ?_
  have hle : leftConj Φ f ≤ g := by
    intro y
    unfold leftConj
    refine iSup_le fun x' => ?_
    rw [ereal_sub_le_iff_swap, hfg]
    exact le_iSup (fun y' => (Φ x' y' : EReal) - g y') y
  have hle' : leftConj Φ (rightConj Φ g) ≤ g := hfg ▸ hle
  rw [hfg]
  unfold rightConj
  refine iSup_mono fun y => ?_
  exact EReal.sub_le_sub (le_refl _) (hle' y)

theorem solution :
    ∀ {X Y : Type} [Nonempty X] [Nonempty Y] (Φ : X → Y → ℝ) (f : X → EReal),
      (leftConvex Φ f ↔ rightConj Φ (leftConj Φ f) = f) ∧
        (rightConj Φ (leftConj Φ f) = f ↔ ∃ g : Y → EReal, f = rightConj Φ g) := by
  intro X Y _ _ Φ f
  have h2 : rightConj Φ (leftConj Φ f) = f ↔ ∃ g : Y → EReal, f = rightConj Φ g := by
    constructor
    · intro h
      exact ⟨leftConj Φ f, h.symm⟩
    · rintro ⟨g, hfg⟩
      exact rightConj_leftConj_eq_of_eq_rightConj Φ f g hfg
  refine ⟨?_, h2⟩
  rw [h2]
  constructor
  · rintro ⟨S, rfl⟩
    let g : Y → EReal := fun y => ⨅ (c : ℝ) (_ : (y, c) ∈ S), (c : EReal)
    refine ⟨g, ?_⟩
    ext x
    apply le_antisymm
    · unfold envelope rightConj
      refine iSup_le fun p => ?_
      have hgp : g p.val.1 ≤ (p.val.2 : EReal) :=
        iInf₂_le p.val.2 p.property
      have h1 : ((Φ x p.val.1 - p.val.2 : ℝ) : EReal) = (Φ x p.val.1 : EReal) - (p.val.2 : EReal) := by
        rw [EReal.coe_sub]
      rw [h1]
      exact (EReal.sub_le_sub (le_refl _) hgp).trans (le_iSup (fun y => (Φ x y : EReal) - g y) p.val.1)
    · unfold rightConj envelope
      refine iSup_le fun y => ?_
      rw [ereal_sub_le_iff_swap]
      refine le_iInf fun c => le_iInf fun hc => ?_
      rw [ereal_sub_le_iff_swap, ← EReal.coe_sub]
      exact le_iSup (fun p : S => ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)) ⟨(y, c), hc⟩
  · rintro ⟨g, rfl⟩
    let S : Set (Y × ℝ) := {p | g p.1 ≤ (p.2 : EReal)}
    refine ⟨S, ?_⟩
    ext x
    apply le_antisymm
    · unfold rightConj envelope
      refine iSup_le fun y => ?_
      induction hgy : g y using EReal.rec with
      | top => simp
      | coe c =>
        have hmem : (y, c) ∈ S := by simp [S, hgy]
        rw [← EReal.coe_sub]
        exact le_iSup (fun p : S => ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)) ⟨(y, c), hmem⟩
      | bot =>
        have htop : (⨆ p : S, ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)) = ⊤ := by
          rw [eq_top_iff]
          by_contra hlt
          have hne : (⨆ p : S, ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)) ≠ ⊤ := fun h =>
            hlt (h ▸ le_refl _)
          let M : ℝ := (⨆ p : S, ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)).toReal
          let c : ℝ := Φ x y - (M + 1)
          have hmem : (y, c) ∈ S := by simp [S, hgy]
          have hle : ((Φ x y - c : ℝ) : EReal) ≤ ⨆ p : S, ((Φ x p.val.1 - p.val.2 : ℝ) : EReal) :=
            le_iSup (fun p : S => ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)) ⟨(y, c), hmem⟩
          have hbot : (⨆ p : S, ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)) ≠ ⊥ := by
            intro hb
            rw [hb] at hle
            exact not_le.mpr (EReal.bot_lt_coe _) hle
          have hcoe : ((M : ℝ) : EReal) = ⨆ p : S, ((Φ x p.val.1 - p.val.2 : ℝ) : EReal) :=
            EReal.coe_toReal hne hbot
          rw [← hcoe, EReal.coe_le_coe_iff] at hle
          dsimp only [c] at hle
          linarith
        rw [htop]
        exact le_top
    · unfold envelope rightConj
      refine iSup_le fun p => ?_
      have hgp : g p.val.1 ≤ (p.val.2 : EReal) := p.property
      rw [EReal.coe_sub]
      exact (EReal.sub_le_sub (le_refl _) hgp).trans (le_iSup (fun y => (Φ x y : EReal) - g y) p.val.1)

end OMA.P_arxiv_2112_08886

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_08886.main := OMA.P_arxiv_2112_08886.solution
