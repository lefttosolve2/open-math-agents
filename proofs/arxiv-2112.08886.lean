import OMAStatements.S_arxiv_2112_08886
import Mathlib

open OMA.S_arxiv_2112_08886

lemma aux2112_tri (u : EReal) : u = ⊥ ∨ u = ⊤ ∨ ∃ r : ℝ, u = (r : EReal) := by
  induction u using EReal.rec with
  | bot => exact Or.inl rfl
  | coe r => exact Or.inr (Or.inr ⟨r, rfl⟩)
  | top => exact Or.inr (Or.inl rfl)

lemma aux2112_F1 (c : ℝ) (u v : EReal) :
    (c : EReal) - u ≤ v ↔ (c : EReal) - v ≤ u := by
  rcases aux2112_tri u with hu | hu | ⟨r, hu⟩ <;>
    rcases aux2112_tri v with hv | hv | ⟨s, hv⟩ <;> subst hu <;> subst hv
  · exact Iff.rfl
  · rw [EReal.coe_sub_bot, EReal.sub_top]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · rw [EReal.coe_sub_bot, ← EReal.coe_sub]
    constructor
    · intro h
      exact absurd (top_le_iff.1 h) (EReal.coe_ne_top s)
    · intro h
      exact absurd (le_bot_iff.1 h) (EReal.coe_ne_bot _)
  · rw [EReal.coe_sub_bot, EReal.sub_top]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · exact Iff.rfl
  · rw [EReal.sub_top]
    exact ⟨fun _ => le_top, fun _ => bot_le⟩
  · rw [EReal.coe_sub_bot, ← EReal.coe_sub]
    constructor
    · intro h
      exact absurd (le_bot_iff.1 h) (EReal.coe_ne_bot _)
    · intro h
      exact absurd (top_le_iff.1 h) (EReal.coe_ne_top r)
  · rw [EReal.sub_top]
    exact ⟨fun _ => bot_le, fun _ => le_top⟩
  · rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

lemma aux2112_galois {X Y : Type} (Φ : X → Y → ℝ) (f : X → EReal) (g : Y → EReal) :
    (∀ y, leftConj Φ f y ≤ g y) ↔ (∀ x, rightConj Φ g x ≤ f x) := by
  simp only [leftConj, rightConj, iSup_le_iff]
  constructor
  · intro h x y
    exact (aux2112_F1 _ _ _).1 (h y x)
  · intro h y x
    exact (aux2112_F1 _ _ _).1 (h x y)

lemma aux2112_C1 {X Y : Type} (Φ : X → Y → ℝ) (f : X → EReal) (x : X) :
    rightConj Φ (leftConj Φ f) x ≤ f x :=
  (aux2112_galois Φ f (leftConj Φ f)).1 (fun _ => le_rfl) x

lemma aux2112_C2 {X Y : Type} (Φ : X → Y → ℝ) (g : Y → EReal) (y : Y) :
    leftConj Φ (rightConj Φ g) y ≤ g y :=
  (aux2112_galois Φ (rightConj Φ g) g).2 (fun _ => le_rfl) y

lemma aux2112_C3 {X Y : Type} (Φ : X → Y → ℝ) (g g' : Y → EReal)
    (h : ∀ y, g y ≤ g' y) (x : X) : rightConj Φ g' x ≤ rightConj Φ g x := by
  unfold rightConj
  exact iSup_mono fun y => EReal.sub_le_sub le_rfl (h y)

lemma aux2112_C4 {X Y : Type} (Φ : X → Y → ℝ) (g : Y → EReal) :
    rightConj Φ (leftConj Φ (rightConj Φ g)) = rightConj Φ g := by
  funext x
  apply le_antisymm
  · exact aux2112_C1 Φ (rightConj Φ g) x
  · exact aux2112_C3 Φ _ _ (aux2112_C2 Φ g) x

lemma aux2112_env_eq_right {X Y : Type} (Φ : X → Y → ℝ) (S : Set (Y × ℝ)) :
    envelope Φ S = rightConj Φ (fun y => ⨅ (t : ℝ) (_ : (y, t) ∈ S), (t : EReal)) := by
  funext x
  apply le_antisymm
  · unfold envelope
    apply iSup_le
    rintro ⟨⟨y, t⟩, hp⟩
    show ((Φ x y - t : ℝ) : EReal) ≤ _
    rw [EReal.coe_sub]
    have hgt : (⨅ (s : ℝ) (_ : (y, s) ∈ S), (s : EReal)) ≤ (t : EReal) :=
      iInf₂_le (f := fun (s : ℝ) (_ : (y, s) ∈ S) => (s : EReal)) t hp
    refine le_trans (EReal.sub_le_sub le_rfl hgt) ?_
    exact le_iSup (fun y => (Φ x y : EReal) - (⨅ (t : ℝ) (_ : (y, t) ∈ S), (t : EReal))) y
  · unfold rightConj
    apply iSup_le
    intro y
    rw [aux2112_F1]
    apply le_iInf₂
    intro t ht
    rw [aux2112_F1, ← EReal.coe_sub]
    exact le_iSup (fun p : S => ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)) ⟨(y, t), ht⟩

lemma aux2112_right_eq_env {X Y : Type} (Φ : X → Y → ℝ) (g : Y → EReal) :
    rightConj Φ g = envelope Φ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)} := by
  funext x
  apply le_antisymm
  · unfold rightConj
    apply iSup_le
    intro y
    rcases aux2112_tri (g y) with hg | hg | ⟨r, hg⟩
    · have hE : envelope Φ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)} x = ⊤ := by
        rw [EReal.eq_top_iff_forall_lt]
        intro M
        have hmem : (y, Φ x y - (M + 1)) ∈ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)} := by
          show g y ≤ _
          rw [hg]
          exact bot_le
        have h1 := le_iSup (fun p : {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)} =>
          ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)) ⟨(y, Φ x y - (M + 1)), hmem⟩
        refine lt_of_lt_of_le ?_ h1
        rw [EReal.coe_lt_coe_iff]
        show M < Φ x y - (Φ x y - (M + 1))
        linarith
      rw [hE]
      exact le_top
    · rw [hg, EReal.sub_top]
      exact bot_le
    · have hmem : (y, r) ∈ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)} := by
        show g y ≤ _
        rw [hg]
      have h1 := le_iSup (fun p : {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)} =>
        ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)) ⟨(y, r), hmem⟩
      rw [hg, ← EReal.coe_sub]
      exact h1
  · unfold envelope
    apply iSup_le
    rintro ⟨⟨y, t⟩, hp⟩
    show ((Φ x y - t : ℝ) : EReal) ≤ _
    rw [EReal.coe_sub]
    refine le_trans (EReal.sub_le_sub le_rfl hp) ?_
    exact le_iSup (fun y => (Φ x y : EReal) - g y) y

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_08886.main := by
  intro X Y _ _ Φ f
  have part2 : rightConj Φ (leftConj Φ f) = f ↔ ∃ g : Y → EReal, f = rightConj Φ g := by
    constructor
    · intro h
      exact ⟨leftConj Φ f, h.symm⟩
    · rintro ⟨g, rfl⟩
      exact aux2112_C4 Φ g
  have part1 : leftConvex Φ f ↔ ∃ g : Y → EReal, f = rightConj Φ g := by
    constructor
    · rintro ⟨S, rfl⟩
      exact ⟨_, aux2112_env_eq_right Φ S⟩
    · rintro ⟨g, rfl⟩
      exact ⟨_, aux2112_right_eq_env Φ g⟩
  exact ⟨part1.trans part2.symm, part2⟩
