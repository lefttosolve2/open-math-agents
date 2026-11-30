import OMAStatements.S_arxiv_2112_08886

namespace OMA.P_arxiv_2112_08886

open OMA.S_arxiv_2112_08886

private lemma coe_sub_le_iff (c : ℝ) (a b : EReal) :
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
      norm_cast
      constructor <;> intro h <;> linarith
    | top => simp
  | top =>
    induction b using EReal.rec with
    | bot => simp
    | coe y => simp
    | top => simp

private lemma coe_sub_anti (c : ℝ) {a b : EReal} (h : a ≤ b) :
    (c : EReal) - b ≤ (c : EReal) - a := by
  rw [coe_sub_le_iff]
  exact le_trans (by rw [coe_sub_le_iff]) h

private lemma rightConj_le_iff {X Y : Type} (Φ : X → Y → ℝ) (f : X → EReal) (g : Y → EReal) :
    rightConj Φ g ≤ f ↔ leftConj Φ f ≤ g := by
  constructor
  · intro h y
    refine iSup_le fun x => ?_
    rw [coe_sub_le_iff]
    exact le_trans (le_iSup (fun y' => (Φ x y' : EReal) - g y') y) (h x)
  · intro h x
    refine iSup_le fun y => ?_
    rw [coe_sub_le_iff]
    exact le_trans (le_iSup (fun x' => (Φ x' y : EReal) - f x') x) (h y)

private lemma rightConj_anti {X Y : Type} (Φ : X → Y → ℝ) {g₁ g₂ : Y → EReal} (h : g₁ ≤ g₂) :
    rightConj Φ g₂ ≤ rightConj Φ g₁ := fun x =>
  iSup_mono fun y => coe_sub_anti (Φ x y) (h y)

end OMA.P_arxiv_2112_08886

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_08886.main := by
  intro X Y _ _ Φ f
  have h2 : OMA.S_arxiv_2112_08886.rightConj Φ (OMA.S_arxiv_2112_08886.leftConj Φ f) = f ↔
      ∃ g : Y → EReal, f = OMA.S_arxiv_2112_08886.rightConj Φ g := by
    constructor
    · intro h; exact ⟨OMA.S_arxiv_2112_08886.leftConj Φ f, h.symm⟩
    · rintro ⟨g, rfl⟩
      apply le_antisymm
      · exact (OMA.P_arxiv_2112_08886.rightConj_le_iff Φ _ _).mpr le_rfl
      · exact OMA.P_arxiv_2112_08886.rightConj_anti Φ
          ((OMA.P_arxiv_2112_08886.rightConj_le_iff Φ _ g).mp le_rfl)
  have h1 : OMA.S_arxiv_2112_08886.leftConvex Φ f ↔
      ∃ g : Y → EReal, f = OMA.S_arxiv_2112_08886.rightConj Φ g := by
    constructor
    · rintro ⟨S, rfl⟩
      let g : Y → EReal := fun y => ⨅ (b : ℝ) (_ : (y, b) ∈ S), (b : EReal)
      refine ⟨g, funext fun x => le_antisymm ?_ ?_⟩
      · refine iSup_le fun ⟨⟨y, b⟩, hmem⟩ => ?_
        have hgb : g y ≤ (b : EReal) :=
          le_trans (iInf_le _ b) (iInf_le _ hmem)
        calc ((Φ x y - b : ℝ) : EReal) = (Φ x y : EReal) - (b : EReal) := rfl
          _ ≤ (Φ x y : EReal) - g y := OMA.P_arxiv_2112_08886.coe_sub_anti _ hgb
          _ ≤ OMA.S_arxiv_2112_08886.rightConj Φ g x :=
            le_iSup (fun y' => (Φ x y' : EReal) - g y') y
      · refine iSup_le fun y => ?_
        rw [OMA.P_arxiv_2112_08886.coe_sub_le_iff]
        refine le_iInf fun b => le_iInf fun hmem => ?_
        rw [OMA.P_arxiv_2112_08886.coe_sub_le_iff]
        exact le_iSup (fun p : S => ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)) ⟨(y, b), hmem⟩
    · rintro ⟨g, rfl⟩
      by_cases hbot : ∃ y₀ : Y, g y₀ = ⊥
      · obtain ⟨y₀, hy₀⟩ := hbot
        let S : Set (Y × ℝ) := {p | p.1 = y₀}
        refine ⟨S, funext fun x => le_antisymm ?_ ?_⟩
        · have htop : OMA.S_arxiv_2112_08886.envelope Φ S x = ⊤ := by
            by_contra hne
            induction hval : OMA.S_arxiv_2112_08886.envelope Φ S x using EReal.rec with
            | top => exact hne hval
            | bot =>
              have hmem : (y₀, Φ x y₀) ∈ S := rfl
              have hle : ((Φ x y₀ - Φ x y₀ : ℝ) : EReal) ≤ OMA.S_arxiv_2112_08886.envelope Φ S x :=
                le_iSup (fun p : S => ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)) ⟨(y₀, Φ x y₀), hmem⟩
              rw [hval] at hle
              exact absurd (le_bot_iff.mp hle) (EReal.coe_ne_bot _)
            | coe r =>
              have hmem : (y₀, Φ x y₀ - (r + 1)) ∈ S := rfl
              have hle : ((Φ x y₀ - (Φ x y₀ - (r + 1)) : ℝ) : EReal) ≤
                  OMA.S_arxiv_2112_08886.envelope Φ S x :=
                le_iSup (fun p : S => ((Φ x p.val.1 - p.val.2 : ℝ) : EReal))
                  ⟨(y₀, Φ x y₀ - (r + 1)), hmem⟩
              rw [hval] at hle
              have hle' : Φ x y₀ - (Φ x y₀ - (r + 1)) ≤ r := by exact_mod_cast hle
              linarith
          rw [htop]; exact le_top
        · have htop : OMA.S_arxiv_2112_08886.rightConj Φ g x = ⊤ := by
            rw [eq_top_iff]
            calc (⊤ : EReal) = (Φ x y₀ : EReal) - g y₀ := by rw [hy₀, EReal.coe_sub_bot]
              _ ≤ OMA.S_arxiv_2112_08886.rightConj Φ g x :=
                le_iSup (fun y' => (Φ x y' : EReal) - g y') y₀
          rw [htop]; exact le_top
      · push_neg at hbot
        let S : Set (Y × ℝ) := {p | g p.1 ≤ (p.2 : EReal)}
        refine ⟨S, funext fun x => le_antisymm ?_ ?_⟩
        · refine iSup_le fun y => ?_
          induction hgy : g y using EReal.rec with
          | bot => exact absurd hgy (hbot y)
          | coe b =>
            have hmem : (y, b) ∈ S := by simp [S, hgy]
            exact le_iSup (fun p : S => ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)) ⟨(y, b), hmem⟩
          | top => simp
        · refine iSup_le fun ⟨⟨y, b⟩, hmem⟩ => ?_
          have hgb : g y ≤ (b : EReal) := hmem
          calc ((Φ x y - b : ℝ) : EReal) = (Φ x y : EReal) - (b : EReal) := rfl
            _ ≤ (Φ x y : EReal) - g y := OMA.P_arxiv_2112_08886.coe_sub_anti _ hgb
            _ ≤ OMA.S_arxiv_2112_08886.rightConj Φ g x :=
              le_iSup (fun y' => (Φ x y' : EReal) - g y') y
  exact ⟨h1.trans h2.symm, h2⟩
