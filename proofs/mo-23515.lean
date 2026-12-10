import OMAStatements.S_mo_23515

open OMA.S_mo_23515
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Topology.Homotopy Simplicial unitInterval

namespace OMA.P_mo_23515

universe u uB vB uC vC

/-! ### Part 1: Pointed finite maps -/

abbrev PMap (α β : Type) := α → Option β

def PMap.id {α : Type} : PMap α α := some

def PMap.comp {α β γ : Type} (f : PMap α β) (g : PMap β γ) : PMap α γ :=
  fun x => (f x).bind g

lemma PMap.id_comp {α β : Type} (f : PMap α β) : PMap.comp PMap.id f = f := rfl

lemma PMap.comp_id {α β : Type} (f : PMap α β) : PMap.comp f PMap.id = f := by
  funext x
  cases h : f x <;> simp [PMap.comp, PMap.id, h]

lemma PMap.comp_assoc {α β γ δ : Type} (f : PMap α β) (g : PMap β γ) (h : PMap γ δ) :
    PMap.comp (PMap.comp f g) h = PMap.comp f (PMap.comp g h) := by
  funext x
  cases hf : f x <;> simp [PMap.comp, hf]

def PMap.IsCof {α β : Type} (f : PMap α β) : Prop :=
  (∀ x, (f x).isSome) ∧ Function.Injective f

lemma PMap.isCof_id {α : Type} : PMap.IsCof (PMap.id (α := α)) :=
  ⟨fun _ => rfl, fun _ _ h => Option.some.inj h⟩

lemma PMap.isCof_comp {α β γ : Type} {f : PMap α β} {g : PMap β γ}
    (hf : PMap.IsCof f) (hg : PMap.IsCof g) : PMap.IsCof (PMap.comp f g) := by
  refine ⟨fun x => ?_, fun x₁ x₂ h => ?_⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hf.1 x)
    simp only [PMap.comp, hy, Option.bind_some]
    exact hg.1 y
  · obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp (hf.1 x₁)
    obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.mp (hf.1 x₂)
    simp only [PMap.comp, hy₁, hy₂, Option.bind_some] at h
    have hy : y₁ = y₂ := hg.2 h
    exact hf.2 (hy₁.trans (hy ▸ hy₂.symm))

lemma PMap.isCof_of_isEmpty {α β : Type} [IsEmpty α] (f : PMap α β) : PMap.IsCof f :=
  ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩

lemma PMap.isCof_of_inv {α β : Type} {f : PMap α β} {g : PMap β α}
    (hfg : PMap.comp f g = PMap.id) : PMap.IsCof f := by
  refine ⟨fun x => ?_, fun x₁ x₂ h => ?_⟩
  · have hx : (f x).bind g = some x := congrFun hfg x
    cases hfx : f x with
    | none => rw [hfx] at hx; simp at hx
    | some y => rfl
  · have h1 : (f x₁).bind g = some x₁ := congrFun hfg x₁
    have h2 : (f x₂).bind g = some x₂ := congrFun hfg x₂
    rw [h] at h1
    exact Option.some.inj (h1.symm.trans h2)

lemma PMap.equiv_of_inv {α β : Type} {f : PMap α β} {g : PMap β α}
    (hfg : PMap.comp f g = PMap.id) (hgf : PMap.comp g f = PMap.id) : Nonempty (α ≃ β) := by
  have hf := PMap.isCof_of_inv hfg
  have hg := PMap.isCof_of_inv hgf
  refine ⟨{
    toFun := fun x => (f x).get (hf.1 x)
    invFun := fun y => (g y).get (hg.1 y)
    left_inv := fun x => by
      have hx : (f x).bind g = some x := congrFun hfg x
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hf.1 x)
      simp only [hy, Option.bind_some] at hx
      simp [hy, hx]
    right_inv := fun y => by
      have hy : (g y).bind f = some y := congrFun hgf y
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hg.1 y)
      simp only [hx, Option.bind_some] at hy
      simp [hx, hy]
  }⟩

def PMap.sumMap {α₁ α₂ β₁ β₂ : Type} (f₁ : PMap α₁ β₁) (f₂ : PMap α₂ β₂) :
    PMap (α₁ ⊕ α₂) (β₁ ⊕ β₂) :=
  fun x => match x with
    | Sum.inl a => (f₁ a).map Sum.inl
    | Sum.inr b => (f₂ b).map Sum.inr

lemma PMap.sumMap_id {α₁ α₂ : Type} :
    PMap.sumMap (PMap.id (α := α₁)) (PMap.id (α := α₂)) = PMap.id := by
  funext x
  cases x <;> rfl

lemma PMap.sumMap_comp {α₁ α₂ β₁ β₂ γ₁ γ₂ : Type}
    (f₁ : PMap α₁ β₁) (f₂ : PMap α₂ β₂) (g₁ : PMap β₁ γ₁) (g₂ : PMap β₂ γ₂) :
    PMap.sumMap (PMap.comp f₁ g₁) (PMap.comp f₂ g₂) =
      PMap.comp (PMap.sumMap f₁ f₂) (PMap.sumMap g₁ g₂) := by
  funext x
  cases x with
  | inl a => cases h : f₁ a <;> simp [PMap.sumMap, PMap.comp, h]
  | inr b => cases h : f₂ b <;> simp [PMap.sumMap, PMap.comp, h]

lemma PMap.sumMap_inj {α₁ α₂ β₁ β₂ : Type} {f₁ g₁ : PMap α₁ β₁} {f₂ g₂ : PMap α₂ β₂}
    (h : PMap.sumMap f₁ f₂ = PMap.sumMap g₁ g₂) : f₁ = g₁ ∧ f₂ = g₂ := by
  constructor
  · funext a
    have ha := congrFun h (Sum.inl a)
    simp only [PMap.sumMap] at ha
    cases hf : f₁ a <;> cases hg : g₁ a <;> simp_all
  · funext b
    have hb := congrFun h (Sum.inr b)
    simp only [PMap.sumMap] at hb
    cases hf : f₂ b <;> cases hg : g₂ b <;> simp_all

lemma PMap.isCof_sumMap_iff {α₁ α₂ β₁ β₂ : Type} (f₁ : PMap α₁ β₁) (f₂ : PMap α₂ β₂) :
    PMap.IsCof (PMap.sumMap f₁ f₂) ↔ PMap.IsCof f₁ ∧ PMap.IsCof f₂ := by
  constructor
  · intro ⟨hs, hi⟩
    refine ⟨⟨fun a => ?_, fun a₁ a₂ h => ?_⟩, ⟨fun b => ?_, fun b₁ b₂ h => ?_⟩⟩
    · have := hs (Sum.inl a)
      simp [PMap.sumMap] at this
      exact this
    · have : PMap.sumMap f₁ f₂ (Sum.inl a₁) = PMap.sumMap f₁ f₂ (Sum.inl a₂) := by
        simp [PMap.sumMap, h]
      exact Sum.inl.inj (hi this)
    · have := hs (Sum.inr b)
      simp [PMap.sumMap] at this
      exact this
    · have : PMap.sumMap f₁ f₂ (Sum.inr b₁) = PMap.sumMap f₁ f₂ (Sum.inr b₂) := by
        simp [PMap.sumMap, h]
      exact Sum.inr.inj (hi this)
  · rintro ⟨⟨hs₁, hi₁⟩, ⟨hs₂, hi₂⟩⟩
    refine ⟨fun x => ?_, fun x₁ x₂ h => ?_⟩
    · cases x with
      | inl a => simp [PMap.sumMap, hs₁ a]
      | inr b => simp [PMap.sumMap, hs₂ b]
    · cases x₁ with
      | inl a₁ =>
        cases x₂ with
        | inl a₂ =>
          simp only [PMap.sumMap] at h
          obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp (hs₁ a₁)
          obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.mp (hs₁ a₂)
          rw [hy₁, hy₂] at h
          simp at h
          exact congrArg Sum.inl (hi₁ (hy₁.trans (h ▸ hy₂.symm)))
        | inr b₂ =>
          simp only [PMap.sumMap] at h
          obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp (hs₁ a₁)
          obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.mp (hs₂ b₂)
          rw [hy₁, hy₂] at h
          simp at h
      | inr b₁ =>
        cases x₂ with
        | inl a₂ =>
          simp only [PMap.sumMap] at h
          obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp (hs₂ b₁)
          obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.mp (hs₁ a₂)
          rw [hy₁, hy₂] at h
          simp at h
        | inr b₂ =>
          simp only [PMap.sumMap] at h
          obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp (hs₂ b₁)
          obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.mp (hs₂ b₂)
          rw [hy₁, hy₂] at h
          simp at h
          exact congrArg Sum.inr (hi₂ (hy₁.trans (h ▸ hy₂.symm)))

structure PMap.IsPushoutData {α β γ δ : Type}
    (f : PMap α β) (g : PMap α γ) (l : PMap β δ) (r : PMap γ δ) : Prop where
  comm : PMap.comp f l = PMap.comp g r
  r_cof : PMap.IsCof r
  l_compl_some : ∀ b, (∀ a, f a ≠ some b) → (l b).isSome
  l_compl_disj : ∀ b c, (∀ a, f a ≠ some b) → l b ≠ r c
  l_compl_inj : ∀ b₁ b₂, (∀ a, f a ≠ some b₁) → (∀ a, f a ≠ some b₂) → l b₁ = l b₂ → b₁ = b₂
  surj : ∀ d, (∃ c, r c = some d) ∨ (∃ b, (∀ a, f a ≠ some b) ∧ l b = some d)

lemma PMap.IsPushoutData.exists_unique_desc {α β γ δ ζ : Type}
    {f : PMap α β} {g : PMap α γ} {l : PMap β δ} {r : PMap γ δ}
    (hp : PMap.IsPushoutData f g l r)
    (u : PMap β ζ) (v : PMap γ ζ) (huv : PMap.comp f u = PMap.comp g v) :
    ∃! h : PMap δ ζ, PMap.comp l h = u ∧ PMap.comp r h = v := by
  classical
  let h : PMap δ ζ := fun d =>
    if hc : ∃ c, r c = some d then v hc.choose
    else if hb : ∃ b, (∀ a, f a ≠ some b) ∧ l b = some d then u hb.choose
    else none
  have hr : PMap.comp r h = v := by
    funext c
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hp.r_cof.1 c)
    simp only [PMap.comp, hd, Option.bind_some, h]
    have hex : ∃ c', r c' = some d := ⟨c, hd⟩
    rw [dif_pos hex]
    have hce : hex.choose = c := hp.r_cof.2 (hex.choose_spec.trans hd.symm)
    rw [hce]
  have hl : PMap.comp l h = u := by
    funext b
    by_cases hfa : ∃ a, f a = some b
    · obtain ⟨a, ha⟩ := hfa
      have h1 : PMap.comp (PMap.comp f l) h a = PMap.comp (PMap.comp g r) h a := by
        rw [hp.comm]
      rw [PMap.comp_assoc, PMap.comp_assoc, hr, ← huv] at h1
      simp only [PMap.comp, ha, Option.bind_some] at h1
      exact h1
    · push_neg at hfa
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hp.l_compl_some b hfa)
      simp only [PMap.comp, hd, Option.bind_some, h]
      have hnc : ¬ ∃ c, r c = some d := by
        rintro ⟨c, hc⟩
        exact hp.l_compl_disj b c hfa (hd.trans hc.symm)
      rw [dif_neg hnc]
      have hex : ∃ b', (∀ a, f a ≠ some b') ∧ l b' = some d := ⟨b, hfa, hd⟩
      rw [dif_pos hex]
      have hbe : hex.choose = b :=
        hp.l_compl_inj _ _ hex.choose_spec.1 hfa (hex.choose_spec.2.trans hd.symm)
      rw [hbe]
  refine ⟨h, ⟨hl, hr⟩, ?_⟩
  rintro h' ⟨hl', hr'⟩
  funext d
  rcases hp.surj d with ⟨c, hc⟩ | ⟨b, _, hb⟩
  · have h1 := congrFun hr' c
    have h2 := congrFun hr c
    simp only [PMap.comp, hc, Option.bind_some] at h1 h2
    exact h1.trans h2.symm
  · have h1 := congrFun hl' b
    have h2 := congrFun hl b
    simp only [PMap.comp, hb, Option.bind_some] at h1 h2
    exact h1.trans h2.symm

lemma PMap.IsPushoutData.sumMap {α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : Type}
    {f₁ : PMap α₁ β₁} {g₁ : PMap α₁ γ₁} {l₁ : PMap β₁ δ₁} {r₁ : PMap γ₁ δ₁}
    {f₂ : PMap α₂ β₂} {g₂ : PMap α₂ γ₂} {l₂ : PMap β₂ δ₂} {r₂ : PMap γ₂ δ₂}
    (hp₁ : PMap.IsPushoutData f₁ g₁ l₁ r₁) (hp₂ : PMap.IsPushoutData f₂ g₂ l₂ r₂) :
    PMap.IsPushoutData (PMap.sumMap f₁ f₂) (PMap.sumMap g₁ g₂)
      (PMap.sumMap l₁ l₂) (PMap.sumMap r₁ r₂) where
  comm := by
    rw [← PMap.sumMap_comp, ← PMap.sumMap_comp, hp₁.comm, hp₂.comm]
  r_cof := (PMap.isCof_sumMap_iff r₁ r₂).mpr ⟨hp₁.r_cof, hp₂.r_cof⟩
  l_compl_some := by
    rintro (b₁ | b₂) hb
    · have hb₁ : ∀ a₁, f₁ a₁ ≠ some b₁ := fun a₁ h => hb (Sum.inl a₁) (by simp [PMap.sumMap, h])
      simp [PMap.sumMap, hp₁.l_compl_some b₁ hb₁]
    · have hb₂ : ∀ a₂, f₂ a₂ ≠ some b₂ := fun a₂ h => hb (Sum.inr a₂) (by simp [PMap.sumMap, h])
      simp [PMap.sumMap, hp₂.l_compl_some b₂ hb₂]
  l_compl_disj := by
    rintro (b₁ | b₂) (c₁ | c₂) hb h
    · have hb₁ : ∀ a₁, f₁ a₁ ≠ some b₁ := fun a₁ h' => hb (Sum.inl a₁) (by simp [PMap.sumMap, h'])
      simp only [PMap.sumMap] at h
      obtain ⟨d₁, hd₁⟩ := Option.isSome_iff_exists.mp (hp₁.l_compl_some b₁ hb₁)
      obtain ⟨d₂, hd₂⟩ := Option.isSome_iff_exists.mp (hp₁.r_cof.1 c₁)
      rw [hd₁, hd₂] at h
      simp at h
      exact hp₁.l_compl_disj b₁ c₁ hb₁ (hd₁.trans (h ▸ hd₂.symm))
    · have hb₁ : ∀ a₁, f₁ a₁ ≠ some b₁ := fun a₁ h' => hb (Sum.inl a₁) (by simp [PMap.sumMap, h'])
      simp only [PMap.sumMap] at h
      obtain ⟨d₁, hd₁⟩ := Option.isSome_iff_exists.mp (hp₁.l_compl_some b₁ hb₁)
      obtain ⟨d₂, hd₂⟩ := Option.isSome_iff_exists.mp (hp₂.r_cof.1 c₂)
      rw [hd₁, hd₂] at h
      simp at h
    · have hb₂ : ∀ a₂, f₂ a₂ ≠ some b₂ := fun a₂ h' => hb (Sum.inr a₂) (by simp [PMap.sumMap, h'])
      simp only [PMap.sumMap] at h
      obtain ⟨d₁, hd₁⟩ := Option.isSome_iff_exists.mp (hp₂.l_compl_some b₂ hb₂)
      obtain ⟨d₂, hd₂⟩ := Option.isSome_iff_exists.mp (hp₁.r_cof.1 c₁)
      rw [hd₁, hd₂] at h
      simp at h
    · have hb₂ : ∀ a₂, f₂ a₂ ≠ some b₂ := fun a₂ h' => hb (Sum.inr a₂) (by simp [PMap.sumMap, h'])
      simp only [PMap.sumMap] at h
      obtain ⟨d₁, hd₁⟩ := Option.isSome_iff_exists.mp (hp₂.l_compl_some b₂ hb₂)
      obtain ⟨d₂, hd₂⟩ := Option.isSome_iff_exists.mp (hp₂.r_cof.1 c₂)
      rw [hd₁, hd₂] at h
      simp at h
      exact hp₂.l_compl_disj b₂ c₂ hb₂ (hd₁.trans (h ▸ hd₂.symm))
  l_compl_inj := by
    rintro (b₁ | b₁) (b₂ | b₂) hb₁ hb₂ h
    · have h1 : ∀ a₁, f₁ a₁ ≠ some b₁ := fun a₁ h' => hb₁ (Sum.inl a₁) (by simp [PMap.sumMap, h'])
      have h2 : ∀ a₁, f₁ a₁ ≠ some b₂ := fun a₁ h' => hb₂ (Sum.inl a₁) (by simp [PMap.sumMap, h'])
      simp only [PMap.sumMap] at h
      obtain ⟨d₁, hd₁⟩ := Option.isSome_iff_exists.mp (hp₁.l_compl_some b₁ h1)
      obtain ⟨d₂, hd₂⟩ := Option.isSome_iff_exists.mp (hp₁.l_compl_some b₂ h2)
      rw [hd₁, hd₂] at h
      simp at h
      exact congrArg Sum.inl (hp₁.l_compl_inj b₁ b₂ h1 h2 (hd₁.trans (h ▸ hd₂.symm)))
    · have h1 : ∀ a₁, f₁ a₁ ≠ some b₁ := fun a₁ h' => hb₁ (Sum.inl a₁) (by simp [PMap.sumMap, h'])
      have h2 : ∀ a₂, f₂ a₂ ≠ some b₂ := fun a₂ h' => hb₂ (Sum.inr a₂) (by simp [PMap.sumMap, h'])
      simp only [PMap.sumMap] at h
      obtain ⟨d₁, hd₁⟩ := Option.isSome_iff_exists.mp (hp₁.l_compl_some b₁ h1)
      obtain ⟨d₂, hd₂⟩ := Option.isSome_iff_exists.mp (hp₂.l_compl_some b₂ h2)
      rw [hd₁, hd₂] at h
      simp at h
    · have h1 : ∀ a₂, f₂ a₂ ≠ some b₁ := fun a₂ h' => hb₁ (Sum.inr a₂) (by simp [PMap.sumMap, h'])
      have h2 : ∀ a₁, f₁ a₁ ≠ some b₂ := fun a₁ h' => hb₂ (Sum.inl a₁) (by simp [PMap.sumMap, h'])
      simp only [PMap.sumMap] at h
      obtain ⟨d₁, hd₁⟩ := Option.isSome_iff_exists.mp (hp₂.l_compl_some b₁ h1)
      obtain ⟨d₂, hd₂⟩ := Option.isSome_iff_exists.mp (hp₁.l_compl_some b₂ h2)
      rw [hd₁, hd₂] at h
      simp at h
    · have h1 : ∀ a₂, f₂ a₂ ≠ some b₁ := fun a₂ h' => hb₁ (Sum.inr a₂) (by simp [PMap.sumMap, h'])
      have h2 : ∀ a₂, f₂ a₂ ≠ some b₂ := fun a₂ h' => hb₂ (Sum.inr a₂) (by simp [PMap.sumMap, h'])
      simp only [PMap.sumMap] at h
      obtain ⟨d₁, hd₁⟩ := Option.isSome_iff_exists.mp (hp₂.l_compl_some b₁ h1)
      obtain ⟨d₂, hd₂⟩ := Option.isSome_iff_exists.mp (hp₂.l_compl_some b₂ h2)
      rw [hd₁, hd₂] at h
      simp at h
      exact congrArg Sum.inr (hp₂.l_compl_inj b₁ b₂ h1 h2 (hd₁.trans (h ▸ hd₂.symm)))
  surj := by
    rintro (d₁ | d₂)
    · rcases hp₁.surj d₁ with ⟨c₁, hc₁⟩ | ⟨b₁, hb₁, hl₁⟩
      · exact Or.inl ⟨Sum.inl c₁, by simp [PMap.sumMap, hc₁]⟩
      · refine Or.inr ⟨Sum.inl b₁, fun a h => ?_, by simp [PMap.sumMap, hl₁]⟩
        cases a with
        | inl a₁ =>
          simp only [PMap.sumMap] at h
          cases hf : f₁ a₁ with
          | none => rw [hf] at h; simp at h
          | some x => rw [hf] at h; simp at h; exact hb₁ a₁ (hf.trans (congrArg some h))
        | inr a₂ =>
          simp only [PMap.sumMap] at h
          cases hf : f₂ a₂ with
          | none => rw [hf] at h; simp at h
          | some x => rw [hf] at h; simp at h
    · rcases hp₂.surj d₂ with ⟨c₂, hc₂⟩ | ⟨b₂, hb₂, hl₂⟩
      · exact Or.inl ⟨Sum.inr c₂, by simp [PMap.sumMap, hc₂]⟩
      · refine Or.inr ⟨Sum.inr b₂, fun a h => ?_, by simp [PMap.sumMap, hl₂]⟩
        cases a with
        | inl a₁ =>
          simp only [PMap.sumMap] at h
          cases hf : f₁ a₁ with
          | none => rw [hf] at h; simp at h
          | some x => rw [hf] at h; simp at h
        | inr a₂ =>
          simp only [PMap.sumMap] at h
          cases hf : f₂ a₂ with
          | none => rw [hf] at h; simp at h
          | some x => rw [hf] at h; simp at h; exact hb₂ a₂ (hf.trans (congrArg some h))

lemma PMap.exists_pushoutData {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (f : PMap α β) (g : PMap α γ) (hf : PMap.IsCof f) :
    ∃ (k : ℕ) (l : PMap β (Fin k)) (r : PMap γ (Fin k)),
      PMap.IsPushoutData f g l r ∧ k + Fintype.card α = Fintype.card γ + Fintype.card β := by
  classical
  let β' := { b : β // ∀ a : α, f a ≠ some b }
  let δ₀ := γ ⊕ β'
  let k := Fintype.card δ₀
  let e : δ₀ ≃ Fin k := Fintype.equivFin δ₀
  let r : PMap γ (Fin k) := fun c => some (e (Sum.inl c))
  let l : PMap β (Fin k) := fun b =>
    if h : ∃ a, f a = some b then (g h.choose).map (fun c => e (Sum.inl c))
    else some (e (Sum.inr ⟨b, by push_neg at h; exact h⟩))
  have hcard : k + Fintype.card α = Fintype.card γ + Fintype.card β := by
    have h1 : Fintype.card { b : β // ∃ a : α, f a = some b } = Fintype.card α := by
      refine Fintype.card_congr ?_
      exact {
        toFun := fun x => x.2.choose
        invFun := fun a => ⟨(f a).get (hf.1 a), ⟨a, by simp⟩⟩
        left_inv := fun x => by
          ext
          have := x.2.choose_spec
          simp [this]
        right_inv := fun a => by
          have hex : ∃ a', f a' = some ((f a).get (hf.1 a)) := ⟨a, by simp⟩
          exact hf.2 (hex.choose_spec.trans (Option.some_get (hf.1 a)))
      }
    have h2 : Fintype.card { b : β // ∃ a : α, f a = some b } + Fintype.card β' = Fintype.card β := by
      have hcompl := Fintype.card_subtype_compl (p := fun b : β => ∃ a : α, f a = some b)
      have hle := Fintype.card_subtype_le (p := fun b : β => ∃ a : α, f a = some b)
      have heq : Fintype.card { b : β // ¬ ∃ a : α, f a = some b } = Fintype.card β' := by
        refine Fintype.card_congr (Equiv.subtypeEquivRight fun b => ?_)
        push_neg
        rfl
      omega
    have h3 : k = Fintype.card γ + Fintype.card β' := Fintype.card_sum
    omega
  refine ⟨k, l, r, ?_, hcard⟩
  refine {
    comm := by
      funext a
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hf.1 a)
      have hex : ∃ a', f a' = some b := ⟨a, hb⟩
      have hch : hex.choose = a := hf.2 (hex.choose_spec.trans hb.symm)
      simp only [PMap.comp, hb, Option.bind_some, l, dif_pos hex, hch]
      cases g a <;> rfl
    r_cof := ⟨fun _ => rfl, fun c₁ c₂ h => Sum.inl.inj (e.injective (Option.some.inj h))⟩
    l_compl_some := fun b hb => by
      have hne : ¬ ∃ a, f a = some b := by push_neg; exact hb
      simp [l, dif_neg hne]
    l_compl_disj := fun b c hb h => by
      have hne : ¬ ∃ a, f a = some b := by push_neg; exact hb
      simp only [l, dif_neg hne, r] at h
      exact Sum.inr_ne_inl (e.injective (Option.some.inj h))
    l_compl_inj := fun b₁ b₂ hb₁ hb₂ h => by
      have h1 : ¬ ∃ a, f a = some b₁ := by push_neg; exact hb₁
      have h2 : ¬ ∃ a, f a = some b₂ := by push_neg; exact hb₂
      simp only [l, dif_neg h1, dif_neg h2] at h
      exact congrArg Subtype.val (Sum.inr.inj (e.injective (Option.some.inj h)))
    surj := fun d => by
      rcases h : e.symm d with c | ⟨b, hb⟩
      · refine Or.inl ⟨c, ?_⟩
        simp [r, ← h]
      · refine Or.inr ⟨b, hb, ?_⟩
        have hne : ¬ ∃ a, f a = some b := by push_neg; exact hb
        simp [l, dif_neg hne, ← h]
  }

lemma PMap.IsPushoutData.postcomp_equiv {α β γ δ δ' : Type}
    {f : PMap α β} {g : PMap α γ} {l : PMap β δ} {r : PMap γ δ}
    (hp : PMap.IsPushoutData f g l r) (e : δ ≃ δ') :
    PMap.IsPushoutData f g (PMap.comp l (fun d => some (e d)))
      (PMap.comp r (fun d => some (e d))) where
  comm := by rw [← PMap.comp_assoc, ← PMap.comp_assoc, hp.comm]
  r_cof := PMap.isCof_comp hp.r_cof ⟨fun _ => rfl, fun _ _ h => e.injective (Option.some.inj h)⟩
  l_compl_some := fun b hb => by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hp.l_compl_some b hb)
    simp [PMap.comp, hd]
  l_compl_disj := fun b c hb h => by
    obtain ⟨d₁, hd₁⟩ := Option.isSome_iff_exists.mp (hp.l_compl_some b hb)
    obtain ⟨d₂, hd₂⟩ := Option.isSome_iff_exists.mp (hp.r_cof.1 c)
    simp only [PMap.comp, hd₁, hd₂, Option.bind_some] at h
    exact hp.l_compl_disj b c hb (hd₁.trans (congrArg some (e.injective (Option.some.inj h)) |>.trans hd₂.symm))
  l_compl_inj := fun b₁ b₂ hb₁ hb₂ h => by
    obtain ⟨d₁, hd₁⟩ := Option.isSome_iff_exists.mp (hp.l_compl_some b₁ hb₁)
    obtain ⟨d₂, hd₂⟩ := Option.isSome_iff_exists.mp (hp.l_compl_some b₂ hb₂)
    simp only [PMap.comp, hd₁, hd₂, Option.bind_some] at h
    exact hp.l_compl_inj b₁ b₂ hb₁ hb₂ (hd₁.trans (congrArg some (e.injective (Option.some.inj h)) |>.trans hd₂.symm))
  surj := fun d' => by
    rcases hp.surj (e.symm d') with ⟨c, hc⟩ | ⟨b, hb, hl⟩
    · exact Or.inl ⟨c, by simp [PMap.comp, hc]⟩
    · exact Or.inr ⟨b, hb, by simp [PMap.comp, hl]⟩

/-! ### Part 2: Categories CatB and CatC and Waldhausen structures -/

structure CatB : Type uB where
  val : ULift.{uB} (ℕ × ℕ)

def CatB.mk' (m n : ℕ) : CatB.{uB} := ⟨⟨(m, n)⟩⟩
def CatB.m (X : CatB.{uB}) : ℕ := X.val.down.1
def CatB.n (X : CatB.{uB}) : ℕ := X.val.down.2

instance instCatB : Category.{vB} CatB.{uB} where
  Hom X Y := ULift.{vB} (PMap (Fin X.m) (Fin Y.m) × PMap (Fin X.n) (Fin Y.n))
  id _ := ⟨(PMap.id, PMap.id)⟩
  comp f g := ⟨(PMap.comp f.down.1 g.down.1, PMap.comp f.down.2 g.down.2)⟩
  id_comp _ := rfl
  comp_id f := by
    apply ULift.ext
    exact Prod.ext (PMap.comp_id _) (PMap.comp_id _)
  assoc f g h := by
    apply ULift.ext
    exact Prod.ext (PMap.comp_assoc _ _ _) (PMap.comp_assoc _ _ _)

lemma CatB.isZero_zero : IsZero (CatB.mk'.{uB} 0 0) := by
  refine ⟨fun X => ⟨⟨⟨⟨(Fin.elim0, Fin.elim0)⟩⟩, fun f => ?_⟩⟩,
          fun X => ⟨⟨⟨⟨(fun _ => none, fun _ => none)⟩⟩, fun f => ?_⟩⟩⟩
  · apply ULift.ext
    exact Prod.ext (funext fun x => Fin.elim0 x) (funext fun x => Fin.elim0 x)
  · apply ULift.ext
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · cases h : f.down.1 x with
      | none => rfl
      | some y => exact Fin.elim0 y
    · cases h : f.down.2 x with
      | none => rfl
      | some y => exact Fin.elim0 y

lemma CatB.isZero_iff (X : CatB.{uB}) : IsZero X ↔ X.m = 0 ∧ X.n = 0 := by
  constructor
  · intro hX
    have heq : (𝟙 X : X ⟶ X) = ⟨(fun _ => none, fun _ => none)⟩ := hX.eq_of_src _ _
    constructor
    · by_contra hm
      have hpos : 0 < X.m := Nat.pos_of_ne_zero hm
      have h0 := congrFun (congrArg (fun k : X ⟶ X => k.down.1) heq) ⟨0, hpos⟩
      simp [CategoryStruct.id, PMap.id] at h0
    · by_contra hn
      have hpos : 0 < X.n := Nat.pos_of_ne_zero hn
      have h0 := congrFun (congrArg (fun k : X ⟶ X => k.down.2) heq) ⟨0, hpos⟩
      simp [CategoryStruct.id, PMap.id] at h0
  · rintro ⟨hm, hn⟩
    have hX : X = CatB.mk' 0 0 := by
      cases X with
      | mk v =>
        cases v with
        | up p =>
          cases p with
          | mk a b =>
            simp only [CatB.m, CatB.n] at hm hn
            subst hm; subst hn; rfl
    rw [hX]
    exact CatB.isZero_zero

lemma CatB.isPushout_of_data {A X Y P : CatB.{uB}}
    {f : A ⟶ X} {g : A ⟶ Y} {l : X ⟶ P} {r : Y ⟶ P}
    (hp₁ : PMap.IsPushoutData f.down.1 g.down.1 l.down.1 r.down.1)
    (hp₂ : PMap.IsPushoutData f.down.2 g.down.2 l.down.2 r.down.2) :
    IsPushout f g l r := by
  refine IsPushout.of_isColimit (PushoutCocone.isColimitAux'
    (PushoutCocone.mk l r (by apply ULift.ext; exact Prod.ext hp₁.comm hp₂.comm)) fun s => ?_)
  · have hcomm : f ≫ l = g ≫ r := by
      apply ULift.ext
      exact Prod.ext hp₁.comm hp₂.comm
    have hsc₁ : PMap.comp f.down.1 s.inl.down.1 = PMap.comp g.down.1 s.inr.down.1 :=
      congrArg (fun k : A ⟶ s.pt => k.down.1) s.condition
    have hsc₂ : PMap.comp f.down.2 s.inl.down.2 = PMap.comp g.down.2 s.inr.down.2 :=
      congrArg (fun k : A ⟶ s.pt => k.down.2) s.condition
    let ex₁ := hp₁.exists_unique_desc s.inl.down.1 s.inr.down.1 hsc₁
    let ex₂ := hp₂.exists_unique_desc s.inl.down.2 s.inr.down.2 hsc₂
    let h₁ := ex₁.choose
    let h₂ := ex₂.choose
    have ⟨⟨hl₁, hr₁⟩, hu₁⟩ := ex₁.choose_spec
    have ⟨⟨hl₂, hr₂⟩, hu₂⟩ := ex₂.choose_spec
    refine ⟨⟨(h₁, h₂)⟩, ?_, ?_, ?_⟩
    · apply ULift.ext; exact Prod.ext hl₁ hl₂
    · apply ULift.ext; exact Prod.ext hr₁ hr₂
    · intro m hm₁ hm₂
      apply ULift.ext
      exact Prod.ext
        (hu₁ m.down.1 ⟨congrArg (fun k => k.down.1) hm₁, congrArg (fun k => k.down.1) hm₂⟩)
        (hu₂ m.down.2 ⟨congrArg (fun k => k.down.2) hm₁, congrArg (fun k => k.down.2) hm₂⟩)

lemma CatB.exists_pushout_data {A X Y : CatB.{uB}} (f : A ⟶ X) (g : A ⟶ Y)
    (hf : PMap.IsCof f.down.1 ∧ PMap.IsCof f.down.2) :
    ∃ (P : CatB.{uB}) (l : X ⟶ P) (r : Y ⟶ P),
      PMap.IsPushoutData f.down.1 g.down.1 l.down.1 r.down.1 ∧
      PMap.IsPushoutData f.down.2 g.down.2 l.down.2 r.down.2 ∧
      P.m + A.m = Y.m + X.m := by
  obtain ⟨k₁, l₁, r₁, hp₁, hc₁⟩ := PMap.exists_pushoutData f.down.1 g.down.1 hf.1
  obtain ⟨k₂, l₂, r₂, hp₂, _⟩ := PMap.exists_pushoutData f.down.2 g.down.2 hf.2
  simp only [Fintype.card_fin] at hc₁
  exact ⟨CatB.mk' k₁ k₂, ⟨(l₁, l₂)⟩, ⟨(r₁, r₂)⟩, hp₁, hp₂, hc₁⟩

lemma isIso_of_gluing {C : Type*} [Category C]
    {A X Y P A' X' Y' P' : C}
    {f : A ⟶ X} {g : A ⟶ Y} {l : X ⟶ P} {r : Y ⟶ P}
    {f' : A' ⟶ X'} {g' : A' ⟶ Y'} {l' : X' ⟶ P'} {r' : Y' ⟶ P'}
    (a : A ⟶ A') (x : X ⟶ X') (y : Y ⟶ Y') (p : P ⟶ P')
    (hP : IsPushout f g l r) (hP' : IsPushout f' g' l' r')
    (hfx : f ≫ x = a ≫ f') (hgy : g ≫ y = a ≫ g')
    (hlp : l ≫ p = x ≫ l') (hrp : r ≫ p = y ≫ r')
    [IsIso a] [IsIso x] [IsIso y] : IsIso p := by
  have h1 : f' ≫ (inv x ≫ l) = g' ≫ (inv y ≫ r) := by
    rw [← cancel_epi a, ← Category.assoc, ← hfx, Category.assoc, IsIso.hom_inv_id_assoc,
        ← Category.assoc, ← hgy, Category.assoc, IsIso.hom_inv_id_assoc, hP.w]
  let q : P' ⟶ P := hP'.desc (inv x ≫ l) (inv y ≫ r) h1
  refine ⟨⟨q, ?_, ?_⟩⟩
  · apply hP.hom_ext
    · rw [Category.comp_id, ← Category.assoc, hlp, Category.assoc,
          IsPushout.inl_desc, IsIso.hom_inv_id_assoc]
    · rw [Category.comp_id, ← Category.assoc, hrp, Category.assoc,
          IsPushout.inr_desc, IsIso.hom_inv_id_assoc]
  · apply hP'.hom_ext
    · rw [Category.comp_id, ← Category.assoc, IsPushout.inl_desc,
          Category.assoc, hlp, IsIso.inv_hom_id_assoc]
    · rw [Category.comp_id, ← Category.assoc, IsPushout.inr_desc,
          Category.assoc, hrp, IsIso.inv_hom_id_assoc]

noncomputable def waldhausenB : @Waldhausen CatB.{uB} instCatB.{uB, vB} where
  zero := CatB.mk' 0 0
  isZero := CatB.isZero_zero
  cof := fun _ _ f => PMap.IsCof f.down.1 ∧ PMap.IsCof f.down.2
  we := fun _ _ f => IsIso f
  cof_iso := fun f hf => by
    have := hf
    have hinv : f ≫ inv f = 𝟙 _ := IsIso.hom_inv_id f
    exact ⟨PMap.isCof_of_inv (congrArg (fun k => k.down.1) hinv),
           PMap.isCof_of_inv (congrArg (fun k => k.down.2) hinv)⟩
  we_iso := fun _ hf => hf
  cof_comp := fun _ _ hf hg => ⟨PMap.isCof_comp hf.1 hg.1, PMap.isCof_comp hf.2 hg.2⟩
  we_comp := fun _ _ hf hg => by
    have := hf
    have := hg
    infer_instance
  cof_from_zero := fun _ =>
    ⟨@PMap.isCof_of_isEmpty (Fin 0) _ inferInstance _,
     @PMap.isCof_of_isEmpty (Fin 0) _ inferInstance _⟩
  pushout_exists := fun f g hf => by
    obtain ⟨P, l, r, hp₁, hp₂, _⟩ := CatB.exists_pushout_data f g hf
    exact (CatB.isPushout_of_data hp₁ hp₂).hasPushout
  cobase_change := fun {A X Y P f g l r} hf hP => by
    obtain ⟨P₀, l₀, r₀, hp₁, hp₂, _⟩ := CatB.exists_pushout_data f g hf
    have hP₀ := CatB.isPushout_of_data hp₁ hp₂
    let e : P₀ ≅ P := hP₀.isColimit.coconePointUniqueUpToIso hP.isColimit
    have hr : r = r₀ ≫ e.hom :=
      (hP₀.isColimit.comp_coconePointUniqueUpToIso_hom hP.isColimit WalkingSpan.right).symm
    rw [hr]
    have he : PMap.IsCof e.hom.down.1 ∧ PMap.IsCof e.hom.down.2 :=
      ⟨PMap.isCof_of_inv (congrArg (fun k => k.down.1) e.hom_inv_id),
       PMap.isCof_of_inv (congrArg (fun k => k.down.2) e.hom_inv_id)⟩
    exact ⟨PMap.isCof_comp hp₁.r_cof he.1, PMap.isCof_comp hp₂.r_cof he.2⟩
  gluing := fun a x y p _ _ hP hP' hfx hgy hlp hrp ha hx hy => by
    have := ha; have := hx; have := hy
    exact isIso_of_gluing a x y p hP hP' hfx hgy hlp hrp

structure CatC : Type uC where
  val : ULift.{uC} (ℕ × ℕ)

def CatC.mk' (m n : ℕ) : CatC.{uC} := ⟨⟨(m, n)⟩⟩
def CatC.m (X : CatC.{uC}) : ℕ := X.val.down.1
def CatC.n (X : CatC.{uC}) : ℕ := X.val.down.2

instance instCatC : Category.{vC} CatC.{uC} where
  Hom X Y := ULift.{vC} (PMap (Fin X.m ⊕ Fin X.n) (Fin Y.m ⊕ Fin Y.n))
  id _ := ⟨PMap.id⟩
  comp f g := ⟨PMap.comp f.down g.down⟩
  id_comp _ := rfl
  comp_id f := by apply ULift.ext; exact PMap.comp_id _
  assoc f g h := by apply ULift.ext; exact PMap.comp_assoc _ _ _

lemma CatC.isZero_zero : IsZero (CatC.mk'.{uC} 0 0) := by
  refine ⟨fun X => ⟨⟨⟨⟨fun x => Sum.elim Fin.elim0 Fin.elim0 x⟩⟩, fun f => ?_⟩⟩,
          fun X => ⟨⟨⟨⟨fun _ => none⟩⟩, fun f => ?_⟩⟩⟩
  · apply ULift.ext
    funext x
    cases x with
    | inl i => exact Fin.elim0 i
    | inr j => exact Fin.elim0 j
  · apply ULift.ext
    funext x
    cases h : f.down x with
    | none => rfl
    | some y =>
      cases y with
      | inl i => exact Fin.elim0 i
      | inr j => exact Fin.elim0 j

lemma CatC.isPushout_of_data {A X Y P : CatC.{uC}}
    {f : A ⟶ X} {g : A ⟶ Y} {l : X ⟶ P} {r : Y ⟶ P}
    (hp : PMap.IsPushoutData f.down g.down l.down r.down) :
    IsPushout f g l r := by
  refine IsPushout.of_isColimit (PushoutCocone.isColimitAux'
    (PushoutCocone.mk l r (ULift.ext _ _ hp.comm)) fun s => ?_)
  · have hsc : PMap.comp f.down s.inl.down = PMap.comp g.down s.inr.down :=
      congrArg ULift.down s.condition
    let ex := hp.exists_unique_desc s.inl.down s.inr.down hsc
    let h := ex.choose
    have ⟨⟨hl, hr⟩, hu⟩ := ex.choose_spec
    refine ⟨⟨h⟩, ?_, ?_, ?_⟩
    · exact ULift.ext _ _ hl
    · exact ULift.ext _ _ hr
    · intro m hm₁ hm₂
      exact ULift.ext _ _ (hu m.down ⟨congrArg ULift.down hm₁, congrArg ULift.down hm₂⟩)

lemma CatC.exists_pushout_data {A X Y : CatC.{uC}} (f : A ⟶ X) (g : A ⟶ Y)
    (hf : PMap.IsCof f.down) :
    ∃ (P : CatC.{uC}) (l : X ⟶ P) (r : Y ⟶ P),
      PMap.IsPushoutData f.down g.down l.down r.down := by
  obtain ⟨k, l, r, hp, _⟩ := PMap.exists_pushoutData f.down g.down hf
  let e : Fin k ≃ Fin k ⊕ Fin 0 := (Equiv.sumEmpty (Fin k) (Fin 0)).symm
  exact ⟨CatC.mk' k 0, ⟨PMap.comp l (fun d => some (e d))⟩,
         ⟨PMap.comp r (fun d => some (e d))⟩, hp.postcomp_equiv e⟩

noncomputable def waldhausenC : @Waldhausen CatC.{uC} instCatC.{uC, vC} where
  zero := CatC.mk' 0 0
  isZero := CatC.isZero_zero
  cof := fun _ _ f => PMap.IsCof f.down
  we := fun _ _ f => IsIso f
  cof_iso := fun f hf => by
    have := hf
    exact PMap.isCof_of_inv (congrArg ULift.down (IsIso.hom_inv_id f))
  we_iso := fun _ hf => hf
  cof_comp := fun _ _ hf hg => PMap.isCof_comp hf hg
  we_comp := fun _ _ hf hg => by
    have := hf
    have := hg
    infer_instance
  cof_from_zero := fun _ =>
    @PMap.isCof_of_isEmpty (Fin 0 ⊕ Fin 0) _
      ⟨fun x => Sum.elim Fin.elim0 Fin.elim0 x⟩ _
  pushout_exists := fun f g hf => by
    obtain ⟨P, l, r, hp⟩ := CatC.exists_pushout_data f g hf
    exact (CatC.isPushout_of_data hp).hasPushout
  cobase_change := fun {A X Y P f g l r} hf hP => by
    obtain ⟨P₀, l₀, r₀, hp⟩ := CatC.exists_pushout_data f g hf
    have hP₀ := CatC.isPushout_of_data hp
    let e : P₀ ≅ P := hP₀.isColimit.coconePointUniqueUpToIso hP.isColimit
    have hr : r = r₀ ≫ e.hom :=
      (hP₀.isColimit.comp_coconePointUniqueUpToIso_hom hP.isColimit WalkingSpan.right).symm
    rw [hr]
    exact PMap.isCof_comp hp.r_cof (PMap.isCof_of_inv (congrArg ULift.down e.hom_inv_id))
  gluing := fun a x y p _ _ hP hP' hfx hgy hlp hrp ha hx hy => by
    have := ha; have := hx; have := hy
    exact isIso_of_gluing a x y p hP hP' hfx hgy hlp hrp

def incF : @Functor CatB.{uB} instCatB.{uB, vB} CatC.{uC} instCatC.{uC, vC} where
  obj X := CatC.mk' X.m X.n
  map f := ⟨PMap.sumMap f.down.1 f.down.2⟩
  map_id _ := ULift.ext _ _ PMap.sumMap_id
  map_comp f g := ULift.ext _ _ (PMap.sumMap_comp f.down.1 f.down.2 g.down.1 g.down.2)

lemma waldhausenInc : WaldhausenInclusion waldhausenB.{uB, vB} waldhausenC.{uC, vC} incF where
  zero := fun {X} hX => by
    obtain ⟨hm, hn⟩ := (CatB.isZero_iff X).mp hX
    have : incF.obj X = CatC.mk' 0 0 := by
      simp only [incF, hm, hn]
    rw [this]
    exact CatC.isZero_zero
  cof := fun {X Y f} hf => (PMap.isCof_sumMap_iff f.down.1 f.down.2).mpr hf
  we := fun {X Y f} hf => by
    have : IsIso f := hf
    exact waldhausenC.we_iso _ inferInstance
  pushout := fun {A X Y P f g l r} hf hP => by
    obtain ⟨P₀, l₀, r₀, hp₁, hp₂, _⟩ := CatB.exists_pushout_data f g hf
    have hP₀ := CatB.isPushout_of_data hp₁ hp₂
    let e : P₀ ≅ P := hP₀.isColimit.coconePointUniqueUpToIso hP.isColimit
    have hl : l = l₀ ≫ e.hom :=
      (hP₀.isColimit.comp_coconePointUniqueUpToIso_hom hP.isColimit WalkingSpan.left).symm
    have hr : r = r₀ ≫ e.hom :=
      (hP₀.isColimit.comp_coconePointUniqueUpToIso_hom hP.isColimit WalkingSpan.right).symm
    have hFP₀ : IsPushout (incF.map f) (incF.map g) (incF.map l₀) (incF.map r₀) :=
      CatC.isPushout_of_data (hp₁.sumMap hp₂)
    rw [hl, hr, incF.map_comp, incF.map_comp]
    refine IsPushout.of_isColimit (PushoutCocone.isColimitAux'
      (PushoutCocone.mk (incF.map l₀ ≫ incF.map e.hom) (incF.map r₀ ≫ incF.map e.hom)
        (by rw [← Category.assoc, ← Category.assoc, hFP₀.w]))
      fun s => ?_)
    · have hdesc := hFP₀.isColimit
      let d : incF.{uB, vB, uC, vC}.obj P₀ ⟶ s.pt := hdesc.desc s
      refine ⟨incF.map e.inv ≫ d, ?_, ?_, ?_⟩
      · change (incF.map l₀ ≫ incF.map e.hom) ≫ incF.map e.inv ≫ d = s.inl
        rw [Category.assoc, ← Category.assoc (incF.map e.hom), ← incF.map_comp,
            e.hom_inv_id, incF.map_id, Category.id_comp]
        exact hdesc.fac s WalkingSpan.left
      · change (incF.map r₀ ≫ incF.map e.hom) ≫ incF.map e.inv ≫ d = s.inr
        rw [Category.assoc, ← Category.assoc (incF.map e.hom), ← incF.map_comp,
            e.hom_inv_id, incF.map_id, Category.id_comp]
        exact hdesc.fac s WalkingSpan.right
      · intro m hm₁ hm₂
        change incF.obj P ⟶ s.pt at m
        change (incF.map l₀ ≫ incF.map e.hom) ≫ m = s.inl at hm₁
        change (incF.map r₀ ≫ incF.map e.hom) ≫ m = s.inr at hm₂
        have huniq : incF.map e.hom ≫ m = d := by
          apply hFP₀.hom_ext
          · rw [← Category.assoc, hm₁]
            exact (hdesc.fac s WalkingSpan.left).symm
          · rw [← Category.assoc, hm₂]
            exact (hdesc.fac s WalkingSpan.right).symm
        change m = incF.map e.inv ≫ d
        rw [← huniq, ← Category.assoc, ← incF.map_comp, e.inv_hom_id, incF.map_id, Category.id_comp]
  obj_injective := fun X Y h => by
    cases X with
    | mk vx =>
      cases vx with
      | up px =>
        cases px with
        | mk mx nx =>
          cases Y with
          | mk vy =>
            cases vy with
            | up py =>
              cases py with
              | mk my ny =>
                simp only [incF, CatC.mk', CatB.m, CatB.n] at h
                have h1 := congrArg (fun k : CatC => k.val.down.1) h
                have h2 := congrArg (fun k : CatC => k.val.down.2) h
                dsimp at h1 h2
                subst h1; subst h2; rfl
  faithful := {
    map_injective := fun {X Y} f g h => by
      have ⟨h1, h2⟩ := PMap.sumMap_inj (congrArg ULift.down h)
      apply ULift.ext
      exact Prod.ext h1 h2
  }
  reflects_we := fun {X Y f} hf => by
    have : IsIso (incF.map f) := hf
    let g := inv (incF.map f)
    have hfg : PMap.comp (PMap.sumMap f.down.1 f.down.2) g.down = PMap.id :=
      congrArg ULift.down (IsIso.hom_inv_id (incF.map f))
    have hgf : PMap.comp g.down (PMap.sumMap f.down.1 f.down.2) = PMap.id :=
      congrArg ULift.down (IsIso.inv_hom_id (incF.map f))
    have hg_inl : ∀ i : Fin Y.m, ∃ a : Fin X.m, g.down (Sum.inl i) = some (Sum.inl a) := by
      intro i
      have hi := congrFun hgf (Sum.inl i)
      simp only [PMap.comp, PMap.id] at hi
      cases hgi : g.down (Sum.inl i) with
      | none => rw [hgi] at hi; simp at hi
      | some z =>
        rw [hgi] at hi
        cases z with
        | inl a => exact ⟨a, rfl⟩
        | inr b =>
          simp only [Option.bind_some, PMap.sumMap] at hi
          cases hf2 : f.down.2 b with
          | none => rw [hf2] at hi; simp at hi
          | some y => rw [hf2] at hi; simp at hi; cases hi
    have hg_inr : ∀ j : Fin Y.n, ∃ b : Fin X.n, g.down (Sum.inr j) = some (Sum.inr b) := by
      intro j
      have hj := congrFun hgf (Sum.inr j)
      simp only [PMap.comp, PMap.id] at hj
      cases hgj : g.down (Sum.inr j) with
      | none => rw [hgj] at hj; simp at hj
      | some z =>
        rw [hgj] at hj
        cases z with
        | inl a =>
          simp only [Option.bind_some, PMap.sumMap] at hj
          cases hf1 : f.down.1 a with
          | none => rw [hf1] at hj; simp at hj
          | some x => rw [hf1] at hj; simp at hj; cases hj
        | inr b => exact ⟨b, rfl⟩
    let g₁ : PMap (Fin Y.m) (Fin X.m) := fun i => some (hg_inl i).choose
    let g₂ : PMap (Fin Y.n) (Fin X.n) := fun j => some (hg_inr j).choose
    have hsum : PMap.sumMap g₁ g₂ = g.down := by
      funext z
      cases z with
      | inl i => exact (hg_inl i).choose_spec.symm
      | inr j => exact (hg_inr j).choose_spec.symm
    let gB : Y ⟶ X := ⟨(g₁, g₂)⟩
    refine ⟨⟨gB, ?_, ?_⟩⟩
    · apply ULift.ext
      have h1 : PMap.sumMap (PMap.comp f.down.1 g₁) (PMap.comp f.down.2 g₂) = PMap.sumMap PMap.id PMap.id := by
        rw [PMap.sumMap_comp, hsum]
        exact hfg.trans PMap.sumMap_id.symm
      exact Prod.ext (PMap.sumMap_inj h1).1 (PMap.sumMap_inj h1).2
    · apply ULift.ext
      have h1 : PMap.sumMap (PMap.comp g₁ f.down.1) (PMap.comp g₂ f.down.2) = PMap.sumMap PMap.id PMap.id := by
        rw [PMap.sumMap_comp, hsum]
        exact hgf.trans PMap.sumMap_id.symm
      exact Prod.ext (PMap.sumMap_inj h1).1 (PMap.sumMap_inj h1).2
  cof_of_cofiber := fun {X Y f} hf _ => (PMap.isCof_sumMap_iff f.down.1 f.down.2).mp hf

lemma extClosed : ExtensionClosed waldhausenC.{uC, vC} incF.{uB, vB, uC, vC} := by
  intro A Q X _ _ _ _
  refine ⟨CatB.mk' X.m X.n, ?_⟩
  cases X with
  | mk v =>
    cases v with
    | up p =>
      cases p with
      | mk m n => rfl

lemma cofinal : StrictlyCofinal incF.{uB, vB, uC, vC} := by
  intro X
  have hX : incF.obj (CatB.mk' X.m X.n) = X := by
    cases X with
    | mk v =>
      cases v with
      | up p =>
        cases p with
        | mk m n => rfl
  let r0 : incF.{uB, vB, uC, vC}.obj (CatB.mk' 0 0) ⟶ incF.{uB, vB, uC, vC}.obj (CatB.mk' X.m X.n) :=
    CatC.isZero_zero.to_ _
  refine ⟨CatB.mk' 0 0, CatB.mk' X.m X.n, eqToHom hX.symm, r0, ⟨?_⟩⟩
  refine BinaryCofan.IsColimit.mk _ (fun {T} f _ => eqToHom hX ≫ f) ?_ ?_ ?_
  · intro T f _
    change eqToHom hX.symm ≫ eqToHom hX ≫ f = f
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  · intro T _ _
    exact CatC.isZero_zero.eq_of_src _ _
  · intro T f _ m hm₁ _
    change incF.{uB, vB, uC, vC}.obj (CatB.mk' X.m X.n) ⟶ T at m
    change eqToHom hX.symm ≫ m = f at hm₁
    change m = eqToHom hX ≫ f
    rw [← hm₁, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-! ### Part 3: Simplices and loops in wS -/

def zeroDiagB : @Functor (DiagramIndex ⦋0⦌) _ CatB.{uB} instCatB.{uB, vB} where
  obj _ := CatB.mk' 0 0
  map _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ := rfl

lemma zeroDiagB_isWaldhausen : IsWaldhausenDiagram waldhausenB.{uB, vB} zeroDiagB.{uB, vB} where
  zero _ _ := CatB.isZero_zero
  cof _ _ := by
    change waldhausenB.{uB, vB}.cof (𝟙 _)
    exact waldhausenB.cof_iso _ inferInstance
  quotient _ _ := IsPushout.of_id_fst
  vertical _ _ := by
    change waldhausenB.{uB, vB}.we (𝟙 _)
    exact waldhausenB.we_iso _ inferInstance

def zero0B : (wS waldhausenB.{uB, vB}).obj (op ⦋0⦌) :=
  ⟨zeroDiagB, zeroDiagB_isWaldhausen⟩

noncomputable def edgeDiagB (M : CatB.{uB}) : @Functor (DiagramIndex ⦋1⦌) _ CatB.{uB} instCatB.{uB, vB} where
  obj p := if p.1.left = p.1.right then CatB.mk' 0 0 else M
  map {p q} f :=
    if hp : p.1.left = p.1.right then
      if hq : q.1.left = q.1.right then
        eqToHom (by simp [hp, hq])
      else
        eqToHom (by simp [hp]) ≫ CatB.isZero_zero.to_ M ≫ eqToHom (by simp [hq])
    else
      if hq : q.1.left = q.1.right then
        eqToHom (by simp [hp]) ≫ CatB.isZero_zero.from_ M ≫ eqToHom (by simp [hq])
      else
        eqToHom (by simp [hp, hq])
  map_id p := by
    by_cases hp : p.1.left = p.1.right <;> simp [hp]
  map_comp {p q r} f g := by
    by_cases hp : p.1.left = p.1.right
    · have hz : IsZero (if p.1.left = p.1.right then CatB.mk'.{uB} 0 0 else M) := by
        rw [if_pos hp]; exact CatB.isZero_zero
      exact hz.eq_of_src _ _
    · by_cases hr : r.1.left = r.1.right
      · have hz : IsZero (if r.1.left = r.1.right then CatB.mk'.{uB} 0 0 else M) := by
          rw [if_pos hr]; exact CatB.isZero_zero
        exact hz.eq_of_tgt _ _
      · by_cases hq : q.1.left = q.1.right
        · exfalso
          have h1 : p.1.left.val ≤ q.1.left.val := leOfHom f.1.left
          have h2 : q.1.right.val ≤ r.1.right.val := leOfHom g.1.right
          have h3 : p.1.left.val ≤ p.1.right.val := leOfHom p.1.hom
          have h4 : p.1.right.val ≤ q.1.right.val := leOfHom f.1.right
          have h5 : r.1.left.val ≤ r.1.right.val := leOfHom r.1.hom
          have h6 : q.1.left.val ≤ r.1.left.val := leOfHom g.1.left
          have hpv : p.1.left.val ≠ p.1.right.val := fun h => hp (Fin.ext h)
          have hqv : q.1.left.val = q.1.right.val := congrArg Fin.val hq
          have hrv : r.1.left.val ≠ r.1.right.val := fun h => hr (Fin.ext h)
          have hlt1 : q.1.right.val < 2 := q.1.right.isLt
          have hlt2 : r.1.right.val < 2 := r.1.right.isLt
          omega
        · simp [hp, hq, hr]

lemma edgeDiagB_isWaldhausen (M : CatB.{uB}) :
    IsWaldhausenDiagram waldhausenB.{uB, vB} (edgeDiagB.{uB, vB} M) where
  zero i s := by
    simp only [edgeDiagB, atInterval, interval, Arrow.mk_left, Arrow.mk_right, ↓reduceIte]
    exact CatB.isZero_zero
  cof {i j k s} hij hjk := by
    dsimp only [edgeDiagB, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
    by_cases h1 : i = j
    · subst h1
      rw [dif_pos rfl]
      by_cases h2 : i = k
      · subst h2
        rw [dif_pos rfl]
        exact waldhausenB.cof_iso _ inferInstance
      · rw [dif_neg h2]
        exact waldhausenB.cof_comp _ _ (waldhausenB.cof_iso _ inferInstance)
          (waldhausenB.cof_comp _ _ (waldhausenB.cof_from_zero M)
            (waldhausenB.cof_iso _ inferInstance))
    · have h2 : j = k := Fin.ext (by
        have : i.val ≤ j.val := hij
        have : j.val ≤ k.val := hjk
        have : i.val ≠ j.val := fun h => h1 (Fin.ext h)
        have : k.val < 2 := k.isLt
        omega)
      subst h2
      rw [dif_neg h1, dif_neg h1]
      exact waldhausenB.cof_iso _ inferInstance
  quotient {i j k s} hij hjk := by
    have hsq : CommSq
        ((edgeDiagB.{uB, vB} M).map (step (hij := hij) (hkl := hij.trans hjk) le_rfl hjk (le_refl s)))
        ((edgeDiagB.{uB, vB} M).map (step (hij := hij) (hkl := le_refl j) hij le_rfl (le_refl s)))
        ((edgeDiagB.{uB, vB} M).map (step (hij := hij.trans hjk) (hkl := hjk) hij le_rfl (le_refl s)))
        ((edgeDiagB.{uB, vB} M).map (step (hij := le_refl j) (hkl := hjk) le_rfl hjk (le_refl s))) :=
      ⟨by rw [← Functor.map_comp, ← Functor.map_comp]; congr 1⟩
    by_cases h1 : i = j
    · subst h1
      by_cases h2 : i = k
      · subst h2
        have : IsIso ((edgeDiagB.{uB, vB} M).map (step (hij := hij) (hkl := hij.trans hjk) le_rfl hjk (le_refl s))) := by
          dsimp only [edgeDiagB, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
          rw [dif_pos rfl, dif_pos rfl]; infer_instance
        have : IsIso ((edgeDiagB.{uB, vB} M).map (step (hij := le_refl i) (hkl := hjk) le_rfl hjk (le_refl s))) := by
          dsimp only [edgeDiagB, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
          rw [dif_pos rfl, dif_pos rfl]; infer_instance
        exact IsPushout.of_horiz_isIso hsq
      · have : IsIso ((edgeDiagB.{uB, vB} M).map (step (hij := hij) (hkl := le_refl i) hij le_rfl (le_refl s))) := by
          dsimp only [edgeDiagB, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
          rw [dif_pos rfl, dif_pos rfl]; infer_instance
        have : IsIso ((edgeDiagB.{uB, vB} M).map (step (hij := hij.trans hjk) (hkl := hjk) hij le_rfl (le_refl s))) := by
          dsimp only [edgeDiagB, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
          rw [dif_neg h2, dif_neg h2]; infer_instance
        exact IsPushout.of_vert_isIso hsq
    · have h2 : j = k := Fin.ext (by
        have : i.val ≤ j.val := hij
        have : j.val ≤ k.val := hjk
        have : i.val ≠ j.val := fun h => h1 (Fin.ext h)
        have : k.val < 2 := k.isLt
        omega)
      subst h2
      have : IsIso ((edgeDiagB.{uB, vB} M).map (step (hij := hij) (hkl := hij.trans hjk) le_rfl hjk (le_refl s))) := by
        dsimp only [edgeDiagB, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
        rw [dif_neg h1, dif_neg h1]; infer_instance
      have : IsIso ((edgeDiagB.{uB, vB} M).map (step (hij := le_refl j) (hkl := hjk) le_rfl hjk (le_refl s))) := by
        dsimp only [edgeDiagB, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
        rw [dif_pos rfl, dif_pos rfl]; infer_instance
      exact IsPushout.of_horiz_isIso hsq
  vertical {i j s t} hij hst := by
    dsimp only [edgeDiagB, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
    by_cases h1 : i = j
    · rw [dif_pos h1, dif_pos h1]; exact waldhausenB.we_iso _ inferInstance
    · rw [dif_neg h1, dif_neg h1]; exact waldhausenB.we_iso _ inferInstance

noncomputable def edgeB (M : CatB.{uB}) : (wS waldhausenB.{uB, vB}).obj (op ⦋1⦌) :=
  ⟨edgeDiagB.{uB, vB} M, edgeDiagB_isWaldhausen.{uB, vB} M⟩

lemma edgeB_face (M : CatB.{uB}) (d : ⦋0⦌ ⟶ ⦋1⦌) :
    (wS waldhausenB.{uB, vB}).map d.op (edgeB M) = zero0B := by
  apply Subtype.ext
  apply CategoryTheory.Functor.ext
  · intro p q f
    have hp : p.1.left = p.1.right :=
      Fin.ext (by have h1 : p.1.left.val < 1 := p.1.left.isLt; have h2 : p.1.right.val < 1 := p.1.right.isLt; omega)
    change (edgeDiagB.{uB, vB} M).map ((diagramIndexMap d).map f) = _
    dsimp only [edgeDiagB, diagramIndexMap, Functor.prod_map, Functor.prod_obj,
                Functor.mapArrow, Arrow.mk_left, Arrow.mk_right, ordinalMap]
    have hz : IsZero (if d.toOrderHom p.1.left = d.toOrderHom p.1.right then CatB.mk'.{uB} 0 0 else M) := by
      rw [if_pos (congrArg d.toOrderHom hp)]; exact CatB.isZero_zero
    exact hz.eq_of_src _ _
  · intro p
    have hp : p.1.left = p.1.right :=
      Fin.ext (by have h1 : p.1.left.val < 1 := p.1.left.isLt; have h2 : p.1.right.val < 1 := p.1.right.isLt; omega)
    change (edgeDiagB.{uB, vB} M).obj ((diagramIndexMap d).obj p) = CatB.mk' 0 0
    dsimp only [edgeDiagB, diagramIndexMap, Functor.prod_obj,
                Functor.mapArrow, Arrow.mk_left, Arrow.mk_right, ordinalMap]
    rw [if_pos (congrArg d.toOrderHom hp)]

/-! ### Part 4: Homotopy in wS(CatC) between M₁ = (1,0) and M₂ = (0,1) -/

def swapIsoC : @Iso CatC.{uC} instCatC.{uC, vC} (CatC.mk'.{uC} 1 0) (CatC.mk'.{uC} 0 1) where
  hom := ⟨fun x => match x with
    | Sum.inl i => some (Sum.inr i)
    | Sum.inr j => Fin.elim0 j⟩
  inv := ⟨fun x => match x with
    | Sum.inl i => Fin.elim0 i
    | Sum.inr j => some (Sum.inl j)⟩
  hom_inv_id := by
    apply ULift.ext
    funext x
    cases x with
    | inl i => rfl
    | inr j => exact Fin.elim0 j
  inv_hom_id := by
    apply ULift.ext
    funext x
    cases x with
    | inl i => exact Fin.elim0 i
    | inr j => rfl

lemma ord2_eq_two_of_le {a b : Ordinal ⦋2⦌} (hab : a ≤ b) (ha : a = 2) : b = 2 := by
  subst ha; change Fin 3 at b; fin_cases b <;> simp_all

lemma ord2_eq_zero_of_le {a b : Ordinal ⦋2⦌} (hab : a ≤ b) (hb : b = 0) : a = 0 := by
  subst hb; change Fin 3 at a; fin_cases a <;> simp_all

lemma ord2_ne_zero_of_le {a b : Ordinal ⦋2⦌} (hab : a ≤ b) (ha : a ≠ 0) : b ≠ 0 :=
  fun hb => ha (ord2_eq_zero_of_le hab hb)

lemma ord2_ne_two_of_le {a b : Ordinal ⦋2⦌} (hab : a ≤ b) (hb : b ≠ 2) : a ≠ 2 :=
  fun ha => hb (ord2_eq_two_of_le hab ha)

noncomputable def tri1DiagC : @Functor (DiagramIndex ⦋2⦌) _ CatC.{uC} instCatC.{uC, vC} where
  obj p :=
    if p.1.left = 0 ∧ p.1.right ≠ 0 then
      if p.2 = 2 then CatC.mk' 0 1 else CatC.mk' 1 0
    else CatC.mk' 0 0
  map {p q} f :=
    if hp : p.1.left = 0 ∧ p.1.right ≠ 0 then
      if hq : q.1.left = 0 ∧ q.1.right ≠ 0 then
        if hp2 : p.2 = 2 then
          if hq2 : q.2 = 2 then eqToHom (by simp [hp, hq, hp2, hq2])
          else False.elim (hq2 (ord2_eq_two_of_le (leOfHom f.2) hp2))
        else
          if hq2 : q.2 = 2 then
            eqToHom (by simp [hp, hp2]) ≫ swapIsoC.{uC, vC}.hom ≫ eqToHom (by simp [hq, hq2])
          else eqToHom (by simp [hp, hq, hp2, hq2])
      else
        eqToHom (by simp [hp]) ≫
          CatC.isZero_zero.from_ (if p.2 = 2 then CatC.mk' 0 1 else CatC.mk' 1 0) ≫
          eqToHom (by simp [hq])
    else
      if hq : q.1.left = 0 ∧ q.1.right ≠ 0 then
        eqToHom (by simp [hp]) ≫
          CatC.isZero_zero.to_ (if q.2 = 2 then CatC.mk' 0 1 else CatC.mk' 1 0) ≫
          eqToHom (by simp [hq])
      else
        eqToHom (by simp [hp, hq])
  map_id p := by
    by_cases hp : p.1.left = 0 ∧ p.1.right ≠ 0
    · by_cases hp2 : p.2 = 2 <;> simp [hp, hp2]
    · simp [hp]
  map_comp {p q r} f g := by
    by_cases hp : p.1.left = 0 ∧ p.1.right ≠ 0
    · by_cases hr : r.1.left = 0 ∧ r.1.right ≠ 0
      · have hq : q.1.left = 0 ∧ q.1.right ≠ 0 :=
          ⟨ord2_eq_zero_of_le (leOfHom g.1.left) hr.1,
           ord2_ne_zero_of_le (leOfHom f.1.right) hp.2⟩
        by_cases hp2 : p.2 = 2
        · have hq2 : q.2 = 2 := ord2_eq_two_of_le (leOfHom f.2) hp2
          have hr2 : r.2 = 2 := ord2_eq_two_of_le (leOfHom g.2) hq2
          simp [hp, hq, hr, hp2, hq2, hr2]
        · by_cases hq2 : q.2 = 2
          · have hr2 : r.2 = 2 := ord2_eq_two_of_le (leOfHom g.2) hq2
            simp [hp, hq, hr, hp2, hq2, hr2]
          · by_cases hr2 : r.2 = 2 <;> simp [hp, hq, hr, hp2, hq2, hr2]
      · have hz : IsZero (if r.1.left = 0 ∧ r.1.right ≠ 0 then
            if r.2 = 2 then CatC.mk' 0 1 else CatC.mk' 1 0
            else CatC.mk' 0 0) := by
          rw [if_neg hr]; exact CatC.isZero_zero
        exact hz.eq_of_tgt _ _
    · have hz : IsZero (if p.1.left = 0 ∧ p.1.right ≠ 0 then
          if p.2 = 2 then CatC.mk' 0 1 else CatC.mk' 1 0
          else CatC.mk' 0 0) := by
        rw [if_neg hp]; exact CatC.isZero_zero
      exact hz.eq_of_src _ _

lemma tri1DiagC_isWaldhausen : IsWaldhausenDiagram waldhausenC.{uC, vC} tri1DiagC.{uC, vC} where
  zero i s := by
    simp only [tri1DiagC, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
    rw [if_neg (fun h => h.2 h.1)]
    exact CatC.isZero_zero
  cof {i j k s} hij hjk := by
    dsimp only [tri1DiagC, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
    by_cases h1 : i = 0 ∧ j ≠ 0
    · have h2 : i = 0 ∧ k ≠ 0 := ⟨h1.1, fun hk => by
        have h1v : j.val ≠ 0 := fun h => h1.2 (Fin.ext h)
        have hkv : k.val = 0 := congrArg Fin.val hk
        have : j.val ≤ k.val := hjk
        omega⟩
      rw [dif_pos h1, dif_pos h2]
      by_cases hs : s = 2
      · rw [dif_pos hs, dif_pos hs]; exact waldhausenC.cof_iso _ inferInstance
      · rw [dif_neg hs, dif_neg hs]; exact waldhausenC.cof_iso _ inferInstance
    · rw [dif_neg h1]
      by_cases h2 : i = 0 ∧ k ≠ 0
      · rw [dif_pos h2]
        exact waldhausenC.cof_comp _ _ (waldhausenC.cof_iso _ inferInstance)
          (waldhausenC.cof_comp _ _
            (by unfold waldhausenC; exact @PMap.isCof_of_isEmpty (Fin 0 ⊕ Fin 0) _ ⟨fun x => Sum.elim Fin.elim0 Fin.elim0 x⟩ _)
            (waldhausenC.cof_iso _ inferInstance))
      · rw [dif_neg h2]
        exact waldhausenC.cof_iso _ inferInstance
  quotient {i j k s} hij hjk := by
    have hsq : CommSq
        (tri1DiagC.{uC, vC}.map (step (hij := hij) (hkl := hij.trans hjk) le_rfl hjk (le_refl s)))
        (tri1DiagC.{uC, vC}.map (step (hij := hij) (hkl := le_refl j) hij le_rfl (le_refl s)))
        (tri1DiagC.{uC, vC}.map (step (hij := hij.trans hjk) (hkl := hjk) hij le_rfl (le_refl s)))
        (tri1DiagC.{uC, vC}.map (step (hij := le_refl j) (hkl := hjk) le_rfl hjk (le_refl s))) :=
      ⟨by rw [← Functor.map_comp, ← Functor.map_comp]; congr 1⟩
    by_cases h1 : i = 0 ∧ j ≠ 0
    · have h2 : i = 0 ∧ k ≠ 0 := ⟨h1.1, fun hk => by
        have h1v : j.val ≠ 0 := fun h => h1.2 (Fin.ext h)
        have hkv : k.val = 0 := congrArg Fin.val hk
        have : j.val ≤ k.val := hjk
        omega⟩
      have h3 : ¬ (j = 0 ∧ k ≠ 0) := fun h => h1.2 h.1
      have h4 : ¬ (j = 0 ∧ j ≠ 0) := fun h => h.2 h.1
      have : IsIso (tri1DiagC.{uC, vC}.map (step (hij := hij) (hkl := hij.trans hjk) le_rfl hjk (le_refl s))) := by
        dsimp only [tri1DiagC, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
        rw [dif_pos h1, dif_pos h2]
        by_cases hs : s = 2
        · rw [dif_pos hs, dif_pos hs]; infer_instance
        · rw [dif_neg hs, dif_neg hs]; infer_instance
      have : IsIso (tri1DiagC.{uC, vC}.map (step (hij := le_refl j) (hkl := hjk) le_rfl hjk (le_refl s))) := by
        dsimp only [tri1DiagC, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
        rw [dif_neg h4, dif_neg h3]; infer_instance
      exact IsPushout.of_horiz_isIso hsq
    · by_cases h2 : i = 0 ∧ k ≠ 0
      · have hj0 : j = 0 := by by_contra hne; exact h1 ⟨h2.1, hne⟩
        have h3 : j = 0 ∧ k ≠ 0 := ⟨hj0, h2.2⟩
        have h4 : ¬ (j = 0 ∧ j ≠ 0) := fun h => h.2 h.1
        have : IsIso (tri1DiagC.{uC, vC}.map (step (hij := hij) (hkl := le_refl j) hij le_rfl (le_refl s))) := by
          dsimp only [tri1DiagC, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
          rw [dif_neg h1, dif_neg h4]; infer_instance
        have : IsIso (tri1DiagC.{uC, vC}.map (step (hij := hij.trans hjk) (hkl := hjk) hij le_rfl (le_refl s))) := by
          dsimp only [tri1DiagC, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
          rw [dif_pos h2, dif_pos h3]
          by_cases hs : s = 2
          · rw [dif_pos hs, dif_pos hs]; infer_instance
          · rw [dif_neg hs, dif_neg hs]; infer_instance
        exact IsPushout.of_vert_isIso hsq
      · have h3 : ¬ (j = 0 ∧ k ≠ 0) := fun h => by
          have hi0 : i = 0 := le_antisymm (hij.trans (le_of_eq h.1)) (Fin.zero_le i)
          exact h2 ⟨hi0, h.2⟩
        have h4 : ¬ (j = 0 ∧ j ≠ 0) := fun h => h.2 h.1
        have : IsIso (tri1DiagC.{uC, vC}.map (step (hij := hij) (hkl := hij.trans hjk) le_rfl hjk (le_refl s))) := by
          dsimp only [tri1DiagC, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
          rw [dif_neg h1, dif_neg h2]; infer_instance
        have : IsIso (tri1DiagC.{uC, vC}.map (step (hij := le_refl j) (hkl := hjk) le_rfl hjk (le_refl s))) := by
          dsimp only [tri1DiagC, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
          rw [dif_neg h4, dif_neg h3]; infer_instance
        exact IsPushout.of_horiz_isIso hsq
  vertical {i j s t} hij hst := by
    dsimp only [tri1DiagC, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
    by_cases h1 : i = 0 ∧ j ≠ 0
    · rw [dif_pos h1, dif_pos h1]
      by_cases hs : s = 2
      · have ht : t = 2 := ord2_eq_two_of_le hst hs
        rw [dif_pos hs, dif_pos ht]
        exact waldhausenC.we_iso _ inferInstance
      · rw [dif_neg hs]
        by_cases ht : t = 2
        · rw [dif_pos ht]; exact waldhausenC.we_iso _ inferInstance
        · rw [dif_neg ht]; exact waldhausenC.we_iso _ inferInstance
    · rw [dif_neg h1, dif_neg h1]
      exact waldhausenC.we_iso _ inferInstance

noncomputable def tri1C : (wS waldhausenC.{uC, vC}).obj (op ⦋2⦌) :=
  ⟨tri1DiagC, tri1DiagC_isWaldhausen⟩

noncomputable def tri2DiagC : @Functor (DiagramIndex ⦋2⦌) _ CatC.{uC} instCatC.{uC, vC} where
  obj p :=
    if p.1.left ≠ 2 ∧ p.1.right = 2 then
      if p.2 = 0 then CatC.mk' 1 0 else CatC.mk' 0 1
    else CatC.mk' 0 0
  map {p q} f :=
    if hp : p.1.left ≠ 2 ∧ p.1.right = 2 then
      if hq : q.1.left ≠ 2 ∧ q.1.right = 2 then
        if hp0 : p.2 = 0 then
          if hq0 : q.2 = 0 then eqToHom (by simp [hp, hq, hp0, hq0])
          else eqToHom (by simp [hp, hp0]) ≫ swapIsoC.{uC, vC}.hom ≫ eqToHom (by simp [hq, hq0])
        else
          if hq0 : q.2 = 0 then False.elim (by
            have hle : p.2.val ≤ q.2.val := leOfHom f.2
            have hpv : p.2.val ≠ 0 := fun h => hp0 (Fin.ext h)
            have hqv : q.2.val = 0 := congrArg Fin.val hq0
            omega)
          else eqToHom (by simp [hp, hq, hp0, hq0])
      else
        eqToHom (by simp [hp]) ≫
          CatC.isZero_zero.from_ (if p.2 = 0 then CatC.mk' 1 0 else CatC.mk' 0 1) ≫
          eqToHom (by simp [hq])
    else
      if hq : q.1.left ≠ 2 ∧ q.1.right = 2 then
        eqToHom (by simp [hp]) ≫
          CatC.isZero_zero.to_ (if q.2 = 0 then CatC.mk' 1 0 else CatC.mk' 0 1) ≫
          eqToHom (by simp [hq])
      else
        eqToHom (by simp [hp, hq])
  map_id p := by
    by_cases hp : p.1.left ≠ 2 ∧ p.1.right = 2
    · by_cases hp0 : p.2 = 0 <;> simp [hp, hp0]
    · simp [hp]
  map_comp {p q r} f g := by
    by_cases hp : p.1.left ≠ 2 ∧ p.1.right = 2
    · by_cases hr : r.1.left ≠ 2 ∧ r.1.right = 2
      · have hq : q.1.left ≠ 2 ∧ q.1.right = 2 :=
          ⟨ord2_ne_two_of_le (leOfHom g.1.left) hr.1,
           ord2_eq_two_of_le (leOfHom f.1.right) hp.2⟩
        by_cases hp0 : p.2 = 0
        · by_cases hq0 : q.2 = 0
          · by_cases hr0 : r.2 = 0 <;> simp [hp, hq, hr, hp0, hq0, hr0]
          · have hr0 : r.2 ≠ 0 := ord2_ne_zero_of_le (leOfHom g.2) hq0
            simp [hp, hq, hr, hp0, hq0, hr0]
        · have hq0 : q.2 ≠ 0 := ord2_ne_zero_of_le (leOfHom f.2) hp0
          have hr0 : r.2 ≠ 0 := ord2_ne_zero_of_le (leOfHom g.2) hq0
          simp [hp, hq, hr, hp0, hq0, hr0]
      · have hz : IsZero (if r.1.left ≠ 2 ∧ r.1.right = 2 then
            if r.2 = 0 then CatC.mk' 1 0 else CatC.mk' 0 1
            else CatC.mk' 0 0) := by
          rw [if_neg hr]; exact CatC.isZero_zero
        exact hz.eq_of_tgt _ _
    · have hz : IsZero (if p.1.left ≠ 2 ∧ p.1.right = 2 then
          if p.2 = 0 then CatC.mk' 1 0 else CatC.mk' 0 1
          else CatC.mk' 0 0) := by
        rw [if_neg hp]; exact CatC.isZero_zero
      exact hz.eq_of_src _ _

lemma tri2DiagC_isWaldhausen : IsWaldhausenDiagram waldhausenC.{uC, vC} tri2DiagC.{uC, vC} where
  zero i s := by
    simp only [tri2DiagC, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
    rw [if_neg (fun h => h.1 h.2)]
    exact CatC.isZero_zero
  cof {i j k s} hij hjk := by
    dsimp only [tri2DiagC, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
    by_cases h1 : i ≠ 2 ∧ j = 2
    · have h2 : i ≠ 2 ∧ k = 2 := ⟨h1.1, ord2_eq_two_of_le hjk h1.2⟩
      rw [dif_pos h1, dif_pos h2]
      by_cases hs : s = 0
      · rw [dif_pos hs, dif_pos hs]; exact waldhausenC.cof_iso _ inferInstance
      · rw [dif_neg hs, dif_neg hs]; exact waldhausenC.cof_iso _ inferInstance
    · rw [dif_neg h1]
      by_cases h2 : i ≠ 2 ∧ k = 2
      · rw [dif_pos h2]
        exact waldhausenC.cof_comp _ _ (waldhausenC.cof_iso _ inferInstance)
          (waldhausenC.cof_comp _ _
            (by unfold waldhausenC; exact @PMap.isCof_of_isEmpty (Fin 0 ⊕ Fin 0) _ ⟨fun x => Sum.elim Fin.elim0 Fin.elim0 x⟩ _)
            (waldhausenC.cof_iso _ inferInstance))
      · rw [dif_neg h2]
        exact waldhausenC.cof_iso _ inferInstance
  quotient {i j k s} hij hjk := by
    have hsq : CommSq
        (tri2DiagC.{uC, vC}.map (step (hij := hij) (hkl := hij.trans hjk) le_rfl hjk (le_refl s)))
        (tri2DiagC.{uC, vC}.map (step (hij := hij) (hkl := le_refl j) hij le_rfl (le_refl s)))
        (tri2DiagC.{uC, vC}.map (step (hij := hij.trans hjk) (hkl := hjk) hij le_rfl (le_refl s)))
        (tri2DiagC.{uC, vC}.map (step (hij := le_refl j) (hkl := hjk) le_rfl hjk (le_refl s))) :=
      ⟨by rw [← Functor.map_comp, ← Functor.map_comp]; congr 1⟩
    by_cases h1 : i ≠ 2 ∧ j = 2
    · have h2 : i ≠ 2 ∧ k = 2 := ⟨h1.1, ord2_eq_two_of_le hjk h1.2⟩
      have h3 : ¬ (j ≠ 2 ∧ k = 2) := fun h => h.1 h1.2
      have h4 : ¬ (j ≠ 2 ∧ j = 2) := fun h => h.1 h.2
      have : IsIso (tri2DiagC.{uC, vC}.map (step (hij := hij) (hkl := hij.trans hjk) le_rfl hjk (le_refl s))) := by
        dsimp only [tri2DiagC, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
        rw [dif_pos h1, dif_pos h2]
        by_cases hs : s = 0
        · rw [dif_pos hs, dif_pos hs]; infer_instance
        · rw [dif_neg hs, dif_neg hs]; infer_instance
      have : IsIso (tri2DiagC.{uC, vC}.map (step (hij := le_refl j) (hkl := hjk) le_rfl hjk (le_refl s))) := by
        dsimp only [tri2DiagC, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
        rw [dif_neg h4, dif_neg h3]; infer_instance
      exact IsPushout.of_horiz_isIso hsq
    · by_cases h2 : i ≠ 2 ∧ k = 2
      · have hj : j ≠ 2 := fun h => h1 ⟨h2.1, h⟩
        have h3 : j ≠ 2 ∧ k = 2 := ⟨hj, h2.2⟩
        have h4 : ¬ (j ≠ 2 ∧ j = 2) := fun h => h.1 h.2
        have : IsIso (tri2DiagC.{uC, vC}.map (step (hij := hij) (hkl := le_refl j) hij le_rfl (le_refl s))) := by
          dsimp only [tri2DiagC, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
          rw [dif_neg h1, dif_neg h4]
          infer_instance
        have : IsIso (tri2DiagC.{uC, vC}.map (step (hij := hij.trans hjk) (hkl := hjk) hij le_rfl (le_refl s))) := by
          dsimp only [tri2DiagC, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
          rw [dif_pos h2, dif_pos h3]
          by_cases hs : s = 0
          · rw [dif_pos hs, dif_pos hs]; infer_instance
          · rw [dif_neg hs, dif_neg hs]; infer_instance
        exact IsPushout.of_vert_isIso hsq
      · have h3 : ¬ (j ≠ 2 ∧ k = 2) := fun h => by
          have hi : i ≠ 2 := fun hi2 => by
            have : i.val ≤ j.val := hij
            have hiv : i.val = 2 := congrArg Fin.val hi2
            have hjv : j.val ≠ 2 := fun h' => h.1 (Fin.ext h')
            have hlt : j.val < 3 := j.isLt
            omega
          exact h2 ⟨hi, h.2⟩
        have h4 : ¬ (j ≠ 2 ∧ j = 2) := fun h => h.1 h.2
        have : IsIso (tri2DiagC.{uC, vC}.map (step (hij := hij) (hkl := hij.trans hjk) le_rfl hjk (le_refl s))) := by
          dsimp only [tri2DiagC, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
          rw [dif_neg h1, dif_neg h2]
          infer_instance
        have : IsIso (tri2DiagC.{uC, vC}.map (step (hij := le_refl j) (hkl := hjk) le_rfl hjk (le_refl s))) := by
          dsimp only [tri2DiagC, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
          rw [dif_neg h4, dif_neg h3]
          infer_instance
        exact IsPushout.of_horiz_isIso hsq
  vertical {i j s t} hij hst := by
    dsimp only [tri2DiagC, atInterval, interval, Arrow.mk_left, Arrow.mk_right]
    by_cases h1 : i ≠ 2 ∧ j = 2
    · rw [dif_pos h1, dif_pos h1]
      by_cases hs : s = 0
      · rw [dif_pos hs]
        by_cases ht : t = 0
        · rw [dif_pos ht]
          exact waldhausenC.we_iso _ inferInstance
        · rw [dif_neg ht]
          exact waldhausenC.we_iso _ inferInstance
      · have ht : t ≠ 0 := fun h => by
          have : s.val ≤ t.val := hst
          have hsv : s.val ≠ 0 := fun h' => hs (Fin.ext h')
          have htv : t.val = 0 := congrArg Fin.val h
          omega
        rw [dif_neg hs, dif_neg ht]
        exact waldhausenC.we_iso _ inferInstance
    · rw [dif_neg h1, dif_neg h1]
      exact waldhausenC.we_iso _ inferInstance

noncomputable def tri2C : (wS waldhausenC.{uC, vC}).obj (op ⦋2⦌) :=
  ⟨tri2DiagC, tri2DiagC_isWaldhausen⟩

noncomputable abbrev SB := SSet.uliftFunctor.{max uC vC, max uB vB}.obj (wS waldhausenB.{uB, vB})
noncomputable abbrev SC := SSet.uliftFunctor.{max uB vB, max uC vC}.obj (wS waldhausenC.{uC, vC})

noncomputable abbrev fSSet : SB.{uB, vB, uC, vC} ⟶ SC.{uB, vB, uC, vC} :=
  wSMap waldhausenInc.toExact

lemma fin2_of_ne {a b : Fin 2} (hle : a ≤ b) (hne : a ≠ b) : a = 0 ∧ b = 1 := by
  fin_cases a <;> fin_cases b <;> simp_all

lemma d2_0 : (SimplexCategory.δ (2 : Fin 3)).toOrderHom (0 : Ordinal ⦋1⦌) = (0 : Ordinal ⦋2⦌) := rfl
lemma d2_1 : (SimplexCategory.δ (2 : Fin 3)).toOrderHom (1 : Ordinal ⦋1⦌) = (1 : Ordinal ⦋2⦌) := rfl
lemma d1_0 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom (0 : Ordinal ⦋1⦌) = (0 : Ordinal ⦋2⦌) := rfl
lemma d1_1 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom (1 : Ordinal ⦋1⦌) = (2 : Ordinal ⦋2⦌) := rfl
lemma d0_0 : (SimplexCategory.δ (0 : Fin 3)).toOrderHom (0 : Ordinal ⦋1⦌) = (1 : Ordinal ⦋2⦌) := rfl
lemma d0_1 : (SimplexCategory.δ (0 : Fin 3)).toOrderHom (1 : Ordinal ⦋1⦌) = (2 : Ordinal ⦋2⦌) := rfl

lemma d2_ne_two (a : Ordinal ⦋1⦌) : (SimplexCategory.δ (2 : Fin 3)).toOrderHom a ≠ 2 := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
  · rw [d2_0]; decide
  · obtain rfl : b = 0 := Subsingleton.elim _ _
    change (SimplexCategory.δ (2 : Fin 3)).toOrderHom (1 : Ordinal ⦋1⦌) ≠ 2
    rw [d2_1]; decide

lemma d0_ne_zero (a : Ordinal ⦋1⦌) : (SimplexCategory.δ (0 : Fin 3)).toOrderHom a ≠ 0 := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
  · rw [d0_0]; decide
  · obtain rfl : b = 0 := Subsingleton.elim _ _
    change (SimplexCategory.δ (0 : Fin 3)).toOrderHom (1 : Ordinal ⦋1⦌) ≠ 0
    rw [d0_1]; decide

lemma d1_eq_zero_iff (a : Ordinal ⦋1⦌) : (SimplexCategory.δ (1 : Fin 3)).toOrderHom a = 0 ↔ a = 0 := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
  · rw [d1_0]; decide
  · obtain rfl : b = 0 := Subsingleton.elim _ _
    change (SimplexCategory.δ (1 : Fin 3)).toOrderHom (1 : Ordinal ⦋1⦌) = 0 ↔ (1 : Ordinal ⦋1⦌) = 0
    rw [d1_1]; decide

lemma d1_eq_two_iff (a : Ordinal ⦋1⦌) : (SimplexCategory.δ (1 : Fin 3)).toOrderHom a = 2 ↔ a ≠ 0 := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
  · rw [d1_0]; decide
  · obtain rfl : b = 0 := Subsingleton.elim _ _
    change (SimplexCategory.δ (1 : Fin 3)).toOrderHom (1 : Ordinal ⦋1⦌) = 2 ↔ (1 : Ordinal ⦋1⦌) ≠ 0
    rw [d1_1]; decide

lemma eqToHom_comp_eqToHom {A B C D : CatC.{uC}}
    (h1 : A = D) (h2 : A = B) (h3 : B = C) (h4 : C = D) :
    (eqToHom h1 : @Quiver.Hom CatC.{uC} instCatC.{uC, vC}.toQuiver A D) =
      eqToHom h2 ≫ eqToHom h3 ≫ eqToHom h4 := by
  subst h2; subst h3; subst h4; simp

lemma tri1C_d2 :
    (wS waldhausenC.{uC, vC}).map (SimplexCategory.δ (2 : Fin 3)).op tri1C =
      (fSSet.{uB, vB, uC, vC}.app (op ⦋1⦌) ⟨edgeB (CatB.mk' 1 0)⟩).down := by
  apply Subtype.ext
  apply CategoryTheory.Functor.ext
  · intro p q f
    change tri1DiagC.{uC, vC}.map ((diagramIndexMap (SimplexCategory.δ (2 : Fin 3))).map f) =
      eqToHom _ ≫ incF.{uB, vB, uC, vC}.map ((edgeDiagB.{uB, vB} (CatB.mk' 1 0)).map f) ≫ eqToHom _
    have hobj : ∀ x : DiagramIndex ⦋1⦌,
        ((SimplexCategory.δ (2 : Fin 3)).toOrderHom x.1.left = 0 ∧
         (SimplexCategory.δ (2 : Fin 3)).toOrderHom x.1.right ≠ 0) ↔
        x.1.left ≠ x.1.right := by
      intro x
      constructor
      · rintro ⟨h1, h2⟩ heq; rw [heq] at h1; exact h2 h1
      · intro hne
        obtain ⟨hl, hr⟩ := fin2_of_ne (leOfHom x.1.hom) hne
        rw [hl, hr, d2_0, d2_1]; exact ⟨rfl, by decide⟩
    dsimp only [tri1DiagC, edgeDiagB, diagramIndexMap, Functor.prod_map, Functor.prod_obj,
                Functor.mapArrow, Arrow.mk_left, Arrow.mk_right, ordinalMap]
    by_cases hp : p.1.left = p.1.right
    · have hp' := mt (hobj p).mp (not_not.mpr hp)
      have hz : IsZero (if (SimplexCategory.δ (2 : Fin 3)).toOrderHom p.1.left = 0 ∧
          (SimplexCategory.δ (2 : Fin 3)).toOrderHom p.1.right ≠ 0 then
          if (SimplexCategory.δ (2 : Fin 3)).toOrderHom p.2 = 2 then CatC.mk' 0 1 else CatC.mk' 1 0
          else CatC.mk' 0 0) := by rw [if_neg hp']; exact CatC.isZero_zero
      exact hz.eq_of_src _ _
    · have hp' := (hobj p).mpr hp
      by_cases hq : q.1.left = q.1.right
      · have hq' := mt (hobj q).mp (not_not.mpr hq)
        have hz : IsZero (if (SimplexCategory.δ (2 : Fin 3)).toOrderHom q.1.left = 0 ∧
            (SimplexCategory.δ (2 : Fin 3)).toOrderHom q.1.right ≠ 0 then
            if (SimplexCategory.δ (2 : Fin 3)).toOrderHom q.2 = 2 then CatC.mk' 0 1 else CatC.mk' 1 0
            else CatC.mk' 0 0) := by rw [if_neg hq']; exact CatC.isZero_zero
        exact hz.eq_of_tgt _ _
      · have hq' := (hobj q).mpr hq
        rw [dif_pos hp', dif_pos hq', dif_neg (d2_ne_two p.2), dif_neg (d2_ne_two q.2),
            dif_neg hp, dif_neg hq, eqToHom_map]
        exact eqToHom_comp_eqToHom _ _ _ _
  · intro p
    change tri1DiagC.{uC, vC}.obj ((diagramIndexMap (SimplexCategory.δ (2 : Fin 3))).obj p) =
      incF.{uB, vB, uC, vC}.obj ((edgeDiagB.{uB, vB} (CatB.mk' 1 0)).obj p)
    dsimp only [tri1DiagC, edgeDiagB, diagramIndexMap, Functor.prod_obj,
                Functor.mapArrow, Arrow.mk_left, Arrow.mk_right, ordinalMap]
    by_cases hp : p.1.left = p.1.right
    · have hp' : ¬ ((SimplexCategory.δ (2 : Fin 3)).toOrderHom p.1.left = 0 ∧
                    (SimplexCategory.δ (2 : Fin 3)).toOrderHom p.1.right ≠ 0) := by
        rintro ⟨h1, h2⟩; rw [hp] at h1; exact h2 h1
      rw [if_neg hp', if_pos hp]
      rfl
    · obtain ⟨hl, hr⟩ := fin2_of_ne (leOfHom p.1.hom) hp
      have hp' : (SimplexCategory.δ (2 : Fin 3)).toOrderHom p.1.left = 0 ∧
                 (SimplexCategory.δ (2 : Fin 3)).toOrderHom p.1.right ≠ 0 := by
        rw [hl, hr, d2_0, d2_1]; exact ⟨rfl, by decide⟩
      rw [if_pos hp', if_neg (d2_ne_two p.2), if_neg hp]
      rfl

lemma tri2C_d0 :
    (wS waldhausenC.{uC, vC}).map (SimplexCategory.δ (0 : Fin 3)).op tri2C =
      (fSSet.{uB, vB, uC, vC}.app (op ⦋1⦌) ⟨edgeB (CatB.mk' 0 1)⟩).down := by
  apply Subtype.ext
  apply CategoryTheory.Functor.ext
  · intro p q f
    change tri2DiagC.{uC, vC}.map ((diagramIndexMap (SimplexCategory.δ (0 : Fin 3))).map f) =
      eqToHom _ ≫ incF.{uB, vB, uC, vC}.map ((edgeDiagB.{uB, vB} (CatB.mk' 0 1)).map f) ≫ eqToHom _
    have hobj : ∀ x : DiagramIndex ⦋1⦌,
        ((SimplexCategory.δ (0 : Fin 3)).toOrderHom x.1.left ≠ 2 ∧
         (SimplexCategory.δ (0 : Fin 3)).toOrderHom x.1.right = 2) ↔
        x.1.left ≠ x.1.right := by
      intro x
      constructor
      · rintro ⟨h1, h2⟩ heq; rw [heq] at h1; exact h1 h2
      · intro hne
        obtain ⟨hl, hr⟩ := fin2_of_ne (leOfHom x.1.hom) hne
        rw [hl, hr, d0_0, d0_1]; exact ⟨by decide, rfl⟩
    dsimp only [tri2DiagC, edgeDiagB, diagramIndexMap, Functor.prod_map, Functor.prod_obj,
                Functor.mapArrow, Arrow.mk_left, Arrow.mk_right, ordinalMap]
    by_cases hp : p.1.left = p.1.right
    · have hp' := mt (hobj p).mp (not_not.mpr hp)
      have hz : IsZero (if (SimplexCategory.δ (0 : Fin 3)).toOrderHom p.1.left ≠ 2 ∧
          (SimplexCategory.δ (0 : Fin 3)).toOrderHom p.1.right = 2 then
          if (SimplexCategory.δ (0 : Fin 3)).toOrderHom p.2 = 0 then CatC.mk' 1 0 else CatC.mk' 0 1
          else CatC.mk' 0 0) := by rw [if_neg hp']; exact CatC.isZero_zero
      exact hz.eq_of_src _ _
    · have hp' := (hobj p).mpr hp
      by_cases hq : q.1.left = q.1.right
      · have hq' := mt (hobj q).mp (not_not.mpr hq)
        have hz : IsZero (if (SimplexCategory.δ (0 : Fin 3)).toOrderHom q.1.left ≠ 2 ∧
            (SimplexCategory.δ (0 : Fin 3)).toOrderHom q.1.right = 2 then
            if (SimplexCategory.δ (0 : Fin 3)).toOrderHom q.2 = 0 then CatC.mk' 1 0 else CatC.mk' 0 1
            else CatC.mk' 0 0) := by rw [if_neg hq']; exact CatC.isZero_zero
        exact hz.eq_of_tgt _ _
      · have hq' := (hobj q).mpr hq
        rw [dif_pos hp', dif_pos hq', dif_neg (d0_ne_zero p.2), dif_neg (d0_ne_zero q.2),
            dif_neg hp, dif_neg hq, eqToHom_map]
        exact eqToHom_comp_eqToHom _ _ _ _
  · intro p
    change tri2DiagC.{uC, vC}.obj ((diagramIndexMap (SimplexCategory.δ (0 : Fin 3))).obj p) =
      incF.{uB, vB, uC, vC}.obj ((edgeDiagB.{uB, vB} (CatB.mk' 0 1)).obj p)
    dsimp only [tri2DiagC, edgeDiagB, diagramIndexMap, Functor.prod_obj,
                Functor.mapArrow, Arrow.mk_left, Arrow.mk_right, ordinalMap]
    by_cases hp : p.1.left = p.1.right
    · have hp' : ¬ ((SimplexCategory.δ (0 : Fin 3)).toOrderHom p.1.left ≠ 2 ∧
                    (SimplexCategory.δ (0 : Fin 3)).toOrderHom p.1.right = 2) := by
        rintro ⟨h1, h2⟩; rw [hp] at h1; exact h1 h2
      rw [if_neg hp', if_pos hp]
      rfl
    · obtain ⟨hl, hr⟩ := fin2_of_ne (leOfHom p.1.hom) hp
      have hp' : (SimplexCategory.δ (0 : Fin 3)).toOrderHom p.1.left ≠ 2 ∧
                 (SimplexCategory.δ (0 : Fin 3)).toOrderHom p.1.right = 2 := by
        rw [hl, hr, d0_0, d0_1]; exact ⟨by decide, rfl⟩
      rw [if_pos hp', if_neg (d0_ne_zero p.2), if_neg hp]
      rfl

lemma eqToHom_comp_swap {A B C D : CatC.{uC}}
    (h1 : A = CatC.mk' 1 0) (h2 : CatC.mk' 0 1 = D)
    (h3 : A = B) (h4 : B = CatC.mk' 1 0) (h5 : CatC.mk' 0 1 = C) (h6 : C = D) :
    (eqToHom h1 ≫ swapIsoC.{uC, vC}.hom ≫ eqToHom h2 : @Quiver.Hom CatC.{uC} instCatC.{uC, vC}.toQuiver A D) =
      eqToHom h3 ≫ (eqToHom h4 ≫ swapIsoC.{uC, vC}.hom ≫ eqToHom h5) ≫ eqToHom h6 := by
  subst h1; subst h2; subst h3; subst h6; simp

lemma tri1C_d1_eq_tri2C_d1 :
    (wS waldhausenC.{uC, vC}).map (SimplexCategory.δ (1 : Fin 3)).op tri1C =
      (wS waldhausenC.{uC, vC}).map (SimplexCategory.δ (1 : Fin 3)).op tri2C := by
  apply Subtype.ext
  apply CategoryTheory.Functor.ext
  · intro p q f
    change tri1DiagC.{uC, vC}.map ((diagramIndexMap (SimplexCategory.δ (1 : Fin 3))).map f) =
      eqToHom _ ≫ tri2DiagC.{uC, vC}.map ((diagramIndexMap (SimplexCategory.δ (1 : Fin 3))).map f) ≫ eqToHom _
    have hobj1 : ∀ x : DiagramIndex ⦋1⦌,
        ((SimplexCategory.δ (1 : Fin 3)).toOrderHom x.1.left = 0 ∧
         (SimplexCategory.δ (1 : Fin 3)).toOrderHom x.1.right ≠ 0) ↔
        x.1.left ≠ x.1.right := by
      intro x
      constructor
      · rintro ⟨h1, h2⟩ heq; rw [heq] at h1; exact h2 h1
      · intro hne
        obtain ⟨hl, hr⟩ := fin2_of_ne (leOfHom x.1.hom) hne
        rw [hl, hr, d1_0, d1_1]; exact ⟨rfl, by decide⟩
    have hobj2 : ∀ x : DiagramIndex ⦋1⦌,
        ((SimplexCategory.δ (1 : Fin 3)).toOrderHom x.1.left ≠ 2 ∧
         (SimplexCategory.δ (1 : Fin 3)).toOrderHom x.1.right = 2) ↔
        x.1.left ≠ x.1.right := by
      intro x
      constructor
      · rintro ⟨h1, h2⟩ heq; rw [heq] at h1; exact h1 h2
      · intro hne
        obtain ⟨hl, hr⟩ := fin2_of_ne (leOfHom x.1.hom) hne
        rw [hl, hr, d1_0, d1_1]; exact ⟨by decide, rfl⟩
    dsimp only [tri1DiagC, tri2DiagC, diagramIndexMap, Functor.prod_map, Functor.prod_obj,
                Functor.mapArrow, Arrow.mk_left, Arrow.mk_right, ordinalMap]
    by_cases hp : p.1.left = p.1.right
    · have hp1 := mt (hobj1 p).mp (not_not.mpr hp)
      have hz : IsZero (if (SimplexCategory.δ (1 : Fin 3)).toOrderHom p.1.left = 0 ∧
          (SimplexCategory.δ (1 : Fin 3)).toOrderHom p.1.right ≠ 0 then
          if (SimplexCategory.δ (1 : Fin 3)).toOrderHom p.2 = 2 then CatC.mk' 0 1 else CatC.mk' 1 0
          else CatC.mk' 0 0) := by rw [if_neg hp1]; exact CatC.isZero_zero
      exact hz.eq_of_src _ _
    · have hp1 := (hobj1 p).mpr hp
      have hp2 := (hobj2 p).mpr hp
      by_cases hq : q.1.left = q.1.right
      · have hq1 := mt (hobj1 q).mp (not_not.mpr hq)
        have hz : IsZero (if (SimplexCategory.δ (1 : Fin 3)).toOrderHom q.1.left = 0 ∧
            (SimplexCategory.δ (1 : Fin 3)).toOrderHom q.1.right ≠ 0 then
            if (SimplexCategory.δ (1 : Fin 3)).toOrderHom q.2 = 2 then CatC.mk' 0 1 else CatC.mk' 1 0
            else CatC.mk' 0 0) := by rw [if_neg hq1]; exact CatC.isZero_zero
        exact hz.eq_of_tgt _ _
      · have hq1 := (hobj1 q).mpr hq
        have hq2 := (hobj2 q).mpr hq
        by_cases hp0 : p.2 = 0
        · have hp_s2 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom p.2 ≠ 2 := by
            rw [ne_eq, d1_eq_two_iff]; exact not_not.mpr hp0
          have hp_s0 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom p.2 = 0 := (d1_eq_zero_iff p.2).mpr hp0
          by_cases hq0 : q.2 = 0
          · have hq_s2 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom q.2 ≠ 2 := by
              rw [ne_eq, d1_eq_two_iff]; exact not_not.mpr hq0
            have hq_s0 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom q.2 = 0 := (d1_eq_zero_iff q.2).mpr hq0
            rw [dif_pos hp1, dif_pos hq1, dif_neg hp_s2, dif_neg hq_s2,
                dif_pos hp2, dif_pos hq2, dif_pos hp_s0, dif_pos hq_s0]
            exact eqToHom_comp_eqToHom _ _ _ _
          · have hq_s2 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom q.2 = 2 := (d1_eq_two_iff q.2).mpr hq0
            have hq_s0 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom q.2 ≠ 0 := by
              rw [ne_eq, d1_eq_zero_iff]; exact hq0
            rw [dif_pos hp1, dif_pos hq1, dif_neg hp_s2, dif_pos hq_s2,
                dif_pos hp2, dif_pos hq2, dif_pos hp_s0, dif_neg hq_s0]
            exact eqToHom_comp_swap _ _ _ _ _ _
        · have hq0 : q.2 ≠ 0 := fun h => by
            have hle : p.2 ≤ q.2 := leOfHom f.2
            rw [h] at hle
            exact hp0 (le_antisymm hle (Fin.zero_le _))
          have hp_s2 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom p.2 = 2 := (d1_eq_two_iff p.2).mpr hp0
          have hp_s0 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom p.2 ≠ 0 := by
            rw [ne_eq, d1_eq_zero_iff]; exact hp0
          have hq_s2 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom q.2 = 2 := (d1_eq_two_iff q.2).mpr hq0
          have hq_s0 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom q.2 ≠ 0 := by
            rw [ne_eq, d1_eq_zero_iff]; exact hq0
          rw [dif_pos hp1, dif_pos hq1, dif_pos hp_s2, dif_pos hq_s2,
              dif_pos hp2, dif_pos hq2, dif_neg hp_s0, dif_neg hq_s0]
          exact eqToHom_comp_eqToHom _ _ _ _
  · intro p
    change tri1DiagC.{uC, vC}.obj ((diagramIndexMap (SimplexCategory.δ (1 : Fin 3))).obj p) =
      tri2DiagC.{uC, vC}.obj ((diagramIndexMap (SimplexCategory.δ (1 : Fin 3))).obj p)
    dsimp only [tri1DiagC, tri2DiagC, diagramIndexMap, Functor.prod_obj,
                Functor.mapArrow, Arrow.mk_left, Arrow.mk_right, ordinalMap]
    by_cases hp : p.1.left = p.1.right
    · have hp1 : ¬ ((SimplexCategory.δ (1 : Fin 3)).toOrderHom p.1.left = 0 ∧
                    (SimplexCategory.δ (1 : Fin 3)).toOrderHom p.1.right ≠ 0) := by
        rintro ⟨h1, h2⟩; rw [hp] at h1; exact h2 h1
      have hp2 : ¬ ((SimplexCategory.δ (1 : Fin 3)).toOrderHom p.1.left ≠ 2 ∧
                    (SimplexCategory.δ (1 : Fin 3)).toOrderHom p.1.right = 2) := by
        rintro ⟨h1, h2⟩; rw [hp] at h1; exact h1 h2
      rw [if_neg hp1, if_neg hp2]
    · obtain ⟨hl, hr⟩ := fin2_of_ne (leOfHom p.1.hom) hp
      have hp1 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom p.1.left = 0 ∧
                 (SimplexCategory.δ (1 : Fin 3)).toOrderHom p.1.right ≠ 0 := by
        rw [hl, hr, d1_0, d1_1]; exact ⟨rfl, by decide⟩
      have hp2 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom p.1.left ≠ 2 ∧
                 (SimplexCategory.δ (1 : Fin 3)).toOrderHom p.1.right = 2 := by
        rw [hl, hr, d1_0, d1_1]; exact ⟨by decide, rfl⟩
      rw [if_pos hp1, if_pos hp2]
      by_cases hp0 : p.2 = 0
      · rw [if_neg (by rw [d1_eq_two_iff]; exact not_not.mpr hp0),
            if_pos ((d1_eq_zero_iff p.2).mpr hp0)]
      · rw [if_pos ((d1_eq_two_iff p.2).mpr hp0),
            if_neg (by rw [d1_eq_zero_iff]; exact hp0)]

lemma tri1C_d0_degen :
    (wS waldhausenC.{uC, vC}).map (SimplexCategory.δ (0 : Fin 3)).op tri1C =
      (wS waldhausenC.{uC, vC}).map (SimplexCategory.σ (0 : Fin 1)).op
        (fSSet.{uB, vB, uC, vC}.app (op ⦋0⦌) ⟨zero0B⟩).down := by
  apply Subtype.ext
  apply CategoryTheory.Functor.ext
  · intro p q f
    change tri1DiagC.{uC, vC}.map ((diagramIndexMap (SimplexCategory.δ (0 : Fin 3))).map f) =
      eqToHom _ ≫ incF.{uB, vB, uC, vC}.map (zeroDiagB.{uB, vB}.map ((diagramIndexMap (SimplexCategory.σ (0 : Fin 1))).map f)) ≫ eqToHom _
    have hne : ¬ ((SimplexCategory.δ (0 : Fin 3)).toOrderHom p.1.left = 0 ∧
                  (SimplexCategory.δ (0 : Fin 3)).toOrderHom p.1.right ≠ 0) :=
      fun h => d0_ne_zero p.1.left h.1
    dsimp only [tri1DiagC, diagramIndexMap, Functor.prod_map, Functor.prod_obj,
                Functor.mapArrow, Arrow.mk_left, Arrow.mk_right, ordinalMap]
    have hz : IsZero (if (SimplexCategory.δ (0 : Fin 3)).toOrderHom p.1.left = 0 ∧
        (SimplexCategory.δ (0 : Fin 3)).toOrderHom p.1.right ≠ 0 then
        if (SimplexCategory.δ (0 : Fin 3)).toOrderHom p.2 = 2 then CatC.mk' 0 1 else CatC.mk' 1 0
        else CatC.mk' 0 0) := by rw [if_neg hne]; exact CatC.isZero_zero
    exact hz.eq_of_src _ _
  · intro p
    change tri1DiagC.{uC, vC}.obj ((diagramIndexMap (SimplexCategory.δ (0 : Fin 3))).obj p) =
      incF.{uB, vB, uC, vC}.obj (zeroDiagB.{uB, vB}.obj ((diagramIndexMap (SimplexCategory.σ (0 : Fin 1))).obj p))
    have hne : ¬ ((SimplexCategory.δ (0 : Fin 3)).toOrderHom p.1.left = 0 ∧
                  (SimplexCategory.δ (0 : Fin 3)).toOrderHom p.1.right ≠ 0) :=
      fun h => d0_ne_zero p.1.left h.1
    dsimp only [tri1DiagC, zeroDiagB, diagramIndexMap, Functor.prod_obj,
                Functor.mapArrow, Arrow.mk_left, Arrow.mk_right, ordinalMap]
    rw [if_neg hne]
    rfl

lemma tri2C_d2_degen :
    (wS waldhausenC.{uC, vC}).map (SimplexCategory.δ (2 : Fin 3)).op tri2C =
      (wS waldhausenC.{uC, vC}).map (SimplexCategory.σ (0 : Fin 1)).op
        (fSSet.{uB, vB, uC, vC}.app (op ⦋0⦌) ⟨zero0B⟩).down := by
  apply Subtype.ext
  apply CategoryTheory.Functor.ext
  · intro p q f
    change tri2DiagC.{uC, vC}.map ((diagramIndexMap (SimplexCategory.δ (2 : Fin 3))).map f) =
      eqToHom _ ≫ incF.{uB, vB, uC, vC}.map (zeroDiagB.{uB, vB}.map ((diagramIndexMap (SimplexCategory.σ (0 : Fin 1))).map f)) ≫ eqToHom _
    have hne : ¬ ((SimplexCategory.δ (2 : Fin 3)).toOrderHom p.1.left ≠ 2 ∧
                  (SimplexCategory.δ (2 : Fin 3)).toOrderHom p.1.right = 2) :=
      fun h => d2_ne_two p.1.right h.2
    dsimp only [tri2DiagC, diagramIndexMap, Functor.prod_map, Functor.prod_obj,
                Functor.mapArrow, Arrow.mk_left, Arrow.mk_right, ordinalMap]
    have hz : IsZero (if (SimplexCategory.δ (2 : Fin 3)).toOrderHom p.1.left ≠ 2 ∧
        (SimplexCategory.δ (2 : Fin 3)).toOrderHom p.1.right = 2 then
        if (SimplexCategory.δ (2 : Fin 3)).toOrderHom p.2 = 0 then CatC.mk' 1 0 else CatC.mk' 0 1
        else CatC.mk' 0 0) := by rw [if_neg hne]; exact CatC.isZero_zero
    exact hz.eq_of_src _ _
  · intro p
    change tri2DiagC.{uC, vC}.obj ((diagramIndexMap (SimplexCategory.δ (2 : Fin 3))).obj p) =
      incF.{uB, vB, uC, vC}.obj (zeroDiagB.{uB, vB}.obj ((diagramIndexMap (SimplexCategory.σ (0 : Fin 1))).obj p))
    have hne : ¬ ((SimplexCategory.δ (2 : Fin 3)).toOrderHom p.1.left ≠ 2 ∧
                  (SimplexCategory.δ (2 : Fin 3)).toOrderHom p.1.right = 2) :=
      fun h => d2_ne_two p.1.right h.2
    dsimp only [tri2DiagC, zeroDiagB, diagramIndexMap, Functor.prod_obj,
                Functor.mapArrow, Arrow.mk_left, Arrow.mk_right, ordinalMap]
    rw [if_neg hne]
    rfl

/-! ### Part 5: Realization of simplices, loops, and homotopies -/

noncomputable def simplexMap {S : SSet.{u}} {n : SimplexCategory}
    (s : S.obj (op n)) : C(stdSimplex ℝ (Fin (n.len + 1)), |S|) :=
  ⟨fun z => SSet.toTop.map (SSet.yonedaEquiv.symm s) (n.toTopHomeo.symm z),
   (SSet.toTop.map (SSet.yonedaEquiv.symm s)).hom.continuous.comp n.toTopHomeo.symm.continuous⟩

lemma simplexMap_naturality {S : SSet.{u}} {m n : SimplexCategory}
    (g : m ⟶ n) (s : S.obj (op n)) (z : stdSimplex ℝ (Fin (m.len + 1))) :
    simplexMap (S.map g.op s) z = simplexMap s (stdSimplex.map g z) := by
  simp only [simplexMap, ContinuousMap.coe_mk, SimplexCategory.toTopHomeo_symm_naturality_apply]
  have h1 : SSet.yonedaEquiv.symm (S.map g.op s) = SSet.stdSimplex.map g ≫ SSet.yonedaEquiv.symm s :=
    (SSet.yonedaEquiv_symm_naturality_left g s).symm
  rw [h1, Functor.map_comp]
  rfl

lemma simplexMap_map {S T : SSet.{u}} (F : S ⟶ T) {n : SimplexCategory}
    (s : S.obj (op n)) (z : stdSimplex ℝ (Fin (n.len + 1))) :
    SSet.toTop.map F (simplexMap s z) = simplexMap (F.app (op n) s) z := by
  simp only [simplexMap, ContinuousMap.coe_mk]
  have h1 : SSet.yonedaEquiv.symm s ≫ F = SSet.yonedaEquiv.symm (F.app (op n) s) := by
    apply SSet.yonedaEquiv.injective
    simp
  rw [← h1, Functor.map_comp]
  rfl

noncomputable def basept {S : SSet.{u}} (z₀ : S.obj (op ⦋0⦌)) : |S| :=
  simplexMap z₀ default

noncomputable def loopOfEdge {S : SSet.{u}}
    (z₀ : S.obj (op ⦋0⦌)) (e : S.obj (op ⦋1⦌))
    (h0 : S.map (SimplexCategory.δ (1 : Fin 2)).op e = z₀)
    (h1 : S.map (SimplexCategory.δ (0 : Fin 2)).op e = z₀) :
    Path (basept z₀) (basept z₀) where
  toFun t := simplexMap e (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun := (simplexMap e).continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := by
    have hv : stdSimplexHomeomorphUnitInterval.symm 0 =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) default := by
      ext i
      have h0' : stdSimplexHomeomorphUnitInterval.symm 0 = stdSimplex.vertex 0 := by
        apply stdSimplexHomeomorphUnitInterval.injective
        simp
      rw [h0']
      have hd : (default : stdSimplex ℝ (Fin 1)) = stdSimplex.vertex 0 := Subsingleton.elim _ _
      rw [hd, stdSimplex.map_vertex]
      rfl
    rw [hv, ← simplexMap_naturality, h0]
    rfl
  target' := by
    have hv : stdSimplexHomeomorphUnitInterval.symm 1 =
        stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) default := by
      ext i
      have h1' : stdSimplexHomeomorphUnitInterval.symm 1 = stdSimplex.vertex 1 := by
        apply stdSimplexHomeomorphUnitInterval.injective
        simp
      rw [h1']
      have hd : (default : stdSimplex ℝ (Fin 1)) = stdSimplex.vertex 0 := Subsingleton.elim _ _
      rw [hd, stdSimplex.map_vertex]
      rfl
    rw [hv, ← simplexMap_naturality, h1]
    rfl

lemma stdSimplex_map_d2 (t : I) (i : Fin 3) :
    (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) (stdSimplexHomeomorphUnitInterval.symm t)) i =
      ![1 - (t : ℝ), (t : ℝ), 0] i := by
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  rw [Fin.sum_univ_two]
  change (if (SimplexCategory.δ (2 : Fin 3)).toOrderHom (0 : Ordinal ⦋1⦌) = i then 1 - (t : ℝ) else 0) +
         (if (SimplexCategory.δ (2 : Fin 3)).toOrderHom (1 : Ordinal ⦋1⦌) = i then (t : ℝ) else 0) = _
  rw [d2_0, d2_1]
  fin_cases i <;> simp

lemma stdSimplex_map_d1 (t : I) (i : Fin 3) :
    (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) (stdSimplexHomeomorphUnitInterval.symm t)) i =
      ![1 - (t : ℝ), 0, (t : ℝ)] i := by
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  rw [Fin.sum_univ_two]
  change (if (SimplexCategory.δ (1 : Fin 3)).toOrderHom (0 : Ordinal ⦋1⦌) = i then 1 - (t : ℝ) else 0) +
         (if (SimplexCategory.δ (1 : Fin 3)).toOrderHom (1 : Ordinal ⦋1⦌) = i then (t : ℝ) else 0) = _
  rw [d1_0, d1_1]
  fin_cases i <;> simp

lemma stdSimplex_map_d0 (t : I) (i : Fin 3) :
    (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) (stdSimplexHomeomorphUnitInterval.symm t)) i =
      ![0, 1 - (t : ℝ), (t : ℝ)] i := by
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  rw [Fin.sum_univ_two]
  change (if (SimplexCategory.δ (0 : Fin 3)).toOrderHom (0 : Ordinal ⦋1⦌) = i then 1 - (t : ℝ) else 0) +
         (if (SimplexCategory.δ (0 : Fin 3)).toOrderHom (1 : Ordinal ⦋1⦌) = i then (t : ℝ) else 0) = _
  rw [d0_0, d0_1]
  fin_cases i <;> simp

lemma homotopic_of_tri1 {S : SSet.{u}}
    (z₀ : S.obj (op ⦋0⦌)) (Δ : S.obj (op ⦋2⦌))
    (e₂ e₁ : S.obj (op ⦋1⦌))
    (hd2 : S.map (SimplexCategory.δ (2 : Fin 3)).op Δ = e₂)
    (hd1 : S.map (SimplexCategory.δ (1 : Fin 3)).op Δ = e₁)
    (hd0 : S.map (SimplexCategory.δ (0 : Fin 3)).op Δ = S.map (SimplexCategory.σ (0 : Fin 1)).op z₀)
    (he2_0 : S.map (SimplexCategory.δ (1 : Fin 2)).op e₂ = z₀)
    (he2_1 : S.map (SimplexCategory.δ (0 : Fin 2)).op e₂ = z₀)
    (he1_0 : S.map (SimplexCategory.δ (1 : Fin 2)).op e₁ = z₀)
    (he1_1 : S.map (SimplexCategory.δ (0 : Fin 2)).op e₁ = z₀) :
    Path.Homotopic (loopOfEdge z₀ e₂ he2_0 he2_1) (loopOfEdge z₀ e₁ he1_0 he1_1) := by
  let H : I × I → stdSimplex ℝ (Fin 3) := fun st =>
    ⟨fun i => match i with
      | 0 => 1 - (st.2 : ℝ)
      | 1 => (st.2 : ℝ) * (1 - (st.1 : ℝ))
      | 2 => (st.2 : ℝ) * (st.1 : ℝ),
     ⟨fun i => by
        fin_cases i
        · exact sub_nonneg.mpr st.2.2.2
        · exact mul_nonneg st.2.2.1 (sub_nonneg.mpr st.1.2.2)
        · exact mul_nonneg st.2.2.1 st.1.2.1,
      by simp [Fin.sum_univ_three]; ring⟩⟩
  have hH_cont : Continuous H := by
    apply Continuous.subtype_mk
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const.sub (continuous_subtype_val.comp continuous_snd)
    · exact (continuous_subtype_val.comp continuous_snd).mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
    · exact (continuous_subtype_val.comp continuous_snd).mul
        (continuous_subtype_val.comp continuous_fst)
  refine ⟨{
    toFun := fun st => simplexMap Δ (H st)
    continuous_toFun := (simplexMap Δ).continuous.comp hH_cont
    map_zero_left := fun t => by
      have hEq : H (0, t) = stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
          (stdSimplexHomeomorphUnitInterval.symm t) := by
        ext i; rw [stdSimplex_map_d2]; fin_cases i <;> simp [H] <;> rfl
      rw [hEq, ← simplexMap_naturality, hd2]
      rfl
    map_one_left := fun t => by
      have hEq : H (1, t) = stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
          (stdSimplexHomeomorphUnitInterval.symm t) := by
        ext i; rw [stdSimplex_map_d1]; fin_cases i <;> simp [H] <;> rfl
      rw [hEq, ← simplexMap_naturality, hd1]
      rfl
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · have hEq : H (s, 0) = stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
            (stdSimplexHomeomorphUnitInterval.symm 0) := by
          ext i; rw [stdSimplex_map_d2]; fin_cases i <;> simp [H] <;> rfl
        change simplexMap Δ (H (s, 0)) = _
        rw [hEq, ← simplexMap_naturality, hd2]
        rfl
      · have hEq : H (s, 1) = stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
            (stdSimplexHomeomorphUnitInterval.symm s) := by
          ext i; rw [stdSimplex_map_d0]; fin_cases i <;> simp [H] <;> rfl
        change simplexMap Δ (H (s, 1)) = _
        rw [hEq, ← simplexMap_naturality, hd0, simplexMap_naturality]
        have hdef : stdSimplex.map (SimplexCategory.σ (0 : Fin 1))
            (stdSimplexHomeomorphUnitInterval.symm s) = default := Subsingleton.elim _ _
        rw [hdef]
        exact (loopOfEdge z₀ e₂ he2_0 he2_1).target.symm
  }⟩

lemma homotopic_of_tri2 {S : SSet.{u}}
    (z₀ : S.obj (op ⦋0⦌)) (Δ : S.obj (op ⦋2⦌))
    (e₁ e₀ : S.obj (op ⦋1⦌))
    (hd2 : S.map (SimplexCategory.δ (2 : Fin 3)).op Δ = S.map (SimplexCategory.σ (0 : Fin 1)).op z₀)
    (hd1 : S.map (SimplexCategory.δ (1 : Fin 3)).op Δ = e₁)
    (hd0 : S.map (SimplexCategory.δ (0 : Fin 3)).op Δ = e₀)
    (he1_0 : S.map (SimplexCategory.δ (1 : Fin 2)).op e₁ = z₀)
    (he1_1 : S.map (SimplexCategory.δ (0 : Fin 2)).op e₁ = z₀)
    (he0_0 : S.map (SimplexCategory.δ (1 : Fin 2)).op e₀ = z₀)
    (he0_1 : S.map (SimplexCategory.δ (0 : Fin 2)).op e₀ = z₀) :
    Path.Homotopic (loopOfEdge z₀ e₁ he1_0 he1_1) (loopOfEdge z₀ e₀ he0_0 he0_1) := by
  let H : I × I → stdSimplex ℝ (Fin 3) := fun st =>
    ⟨fun i => match i with
      | 0 => (1 - (st.2 : ℝ)) * (1 - (st.1 : ℝ))
      | 1 => (1 - (st.2 : ℝ)) * (st.1 : ℝ)
      | 2 => (st.2 : ℝ),
     ⟨fun i => by
        fin_cases i
        · exact mul_nonneg (sub_nonneg.mpr st.2.2.2) (sub_nonneg.mpr st.1.2.2)
        · exact mul_nonneg (sub_nonneg.mpr st.2.2.2) st.1.2.1
        · exact st.2.2.1,
      by simp [Fin.sum_univ_three]; ring⟩⟩
  have hH_cont : Continuous H := by
    apply Continuous.subtype_mk
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        (continuous_subtype_val.comp continuous_fst)
    · exact continuous_subtype_val.comp continuous_snd
  refine ⟨{
    toFun := fun st => simplexMap Δ (H st)
    continuous_toFun := (simplexMap Δ).continuous.comp hH_cont
    map_zero_left := fun t => by
      have hEq : H (0, t) = stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
          (stdSimplexHomeomorphUnitInterval.symm t) := by
        ext i; rw [stdSimplex_map_d1]; fin_cases i <;> simp [H] <;> rfl
      rw [hEq, ← simplexMap_naturality, hd1]
      rfl
    map_one_left := fun t => by
      have hEq : H (1, t) = stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
          (stdSimplexHomeomorphUnitInterval.symm t) := by
        ext i; rw [stdSimplex_map_d0]; fin_cases i <;> simp [H] <;> rfl
      rw [hEq, ← simplexMap_naturality, hd0]
      rfl
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · have hEq : H (s, 0) = stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
            (stdSimplexHomeomorphUnitInterval.symm s) := by
          ext i; rw [stdSimplex_map_d2]; fin_cases i <;> simp [H] <;> rfl
        change simplexMap Δ (H (s, 0)) = _
        rw [hEq, ← simplexMap_naturality, hd2, simplexMap_naturality]
        have hdef : stdSimplex.map (SimplexCategory.σ (0 : Fin 1))
            (stdSimplexHomeomorphUnitInterval.symm s) = default := Subsingleton.elim _ _
        rw [hdef]
        exact (loopOfEdge z₀ e₁ he1_0 he1_1).source.symm
      · have hEq : H (s, 1) = stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
            (stdSimplexHomeomorphUnitInterval.symm 1) := by
          ext i; rw [stdSimplex_map_d0]; fin_cases i <;> simp [H] <;> rfl
        change simplexMap Δ (H (s, 1)) = _
        rw [hEq, ← simplexMap_naturality, hd0]
        exact (loopOfEdge z₀ e₀ he0_0 he0_1).target.trans (loopOfEdge z₀ e₁ he1_0 he1_1).target.symm
  }⟩

/-! ### Part 6: Red-count map |SB| → AddCircle 1 and non-homotopy -/

def redCount (X : CatB.{uB}) : ℤ := (X.m : ℤ)

lemma redCount_iso {X Y : CatB.{uB}} (f : @Quiver.Hom CatB.{uB} instCatB.{uB, vB}.toQuiver X Y) [IsIso f] :
    redCount X = redCount Y := by
  have h1 : PMap.comp f.down.1 (inv f).down.1 = PMap.id :=
    congrArg (fun k => k.down.1) (IsIso.hom_inv_id f)
  have h2 : PMap.comp (inv f).down.1 f.down.1 = PMap.id :=
    congrArg (fun k => k.down.1) (IsIso.inv_hom_id f)
  obtain ⟨e⟩ := PMap.equiv_of_inv h1 h2
  have hc := Fintype.card_congr e
  simp only [Fintype.card_fin] at hc
  simp [redCount, hc]

lemma redCount_zero {X : CatB.{uB}} (hX : @IsZero CatB.{uB} instCatB.{uB, vB} X) : redCount X = 0 := by
  simp [redCount, ((CatB.isZero_iff X).mp hX).1]

lemma redCount_pushout_zero {A X Z Q : CatB.{uB}}
    {f : @Quiver.Hom CatB.{uB} instCatB.{uB, vB}.toQuiver A X}
    {g : @Quiver.Hom CatB.{uB} instCatB.{uB, vB}.toQuiver A Z}
    {l : @Quiver.Hom CatB.{uB} instCatB.{uB, vB}.toQuiver X Q}
    {r : @Quiver.Hom CatB.{uB} instCatB.{uB, vB}.toQuiver Z Q}
    (hf : waldhausenB.{uB, vB}.cof f) (hZ : @IsZero CatB.{uB} instCatB.{uB, vB} Z)
    (hP : IsPushout f g l r) :
    redCount A + redCount Q = redCount X := by
  have hf' : PMap.IsCof f.down.1 ∧ PMap.IsCof f.down.2 := by
    unfold waldhausenB at hf
    exact hf
  obtain ⟨P₀, l₀, r₀, hp₁, hp₂, hc⟩ := CatB.exists_pushout_data f g hf'
  have hP₀ := CatB.isPushout_of_data hp₁ hp₂
  let e : P₀ ≅ Q := hP₀.isColimit.coconePointUniqueUpToIso hP.isColimit
  have hZm : Z.m = 0 := ((CatB.isZero_iff Z).mp hZ).1
  have hQ : redCount P₀ = redCount Q := redCount_iso e.hom
  rw [← hQ]
  simp only [redCount]
  omega

lemma redCount_diag_add {n : SimplexCategory} {A : @Functor (DiagramIndex n) _ CatB.{uB} instCatB.{uB, vB}}
    (hA : IsWaldhausenDiagram waldhausenB.{uB, vB} A) {i j k s : Ordinal n}
    (hij : i ≤ j) (hjk : j ≤ k) :
    redCount (A.obj (atInterval hij s)) + redCount (A.obj (atInterval hjk s)) =
      redCount (A.obj (atInterval (hij.trans hjk) s)) := by
  have h := redCount_pushout_zero (hA.cof hij hjk) (hA.zero j s) (hA.quotient hij hjk)
  exact h

lemma redCount_diag_vert {n : SimplexCategory} {A : @Functor (DiagramIndex n) _ CatB.{uB} instCatB.{uB, vB}}
    (hA : IsWaldhausenDiagram waldhausenB.{uB, vB} A) {i j s t : Ordinal n}
    (hij : i ≤ j) (hst : s ≤ t) :
    redCount (A.obj (atInterval hij s)) = redCount (A.obj (atInterval hij t)) := by
  have hiso : @IsIso CatB.{uB} instCatB.{uB, vB} _ _ (A.map (step (hij := hij) (hkl := hij) le_rfl le_rfl hst)) := by
    have h := hA.vertical hij hst
    unfold waldhausenB at h
    exact h
  exact @redCount_iso _ _ (A.map (step (hij := hij) (hkl := hij) le_rfl le_rfl hst)) hiso

abbrev CircleU := TopCat.of (ULift.{u} (AddCircle (1 : ℝ)))

noncomputable def redSimplexFun {n : SimplexCategory}
    (A : (wS waldhausenB.{uB, vB}).obj (op n)) :
    C(stdSimplex ℝ (Fin (n.len + 1)), CircleU.{u}) where
  toFun z := ULift.up (↑(∑ k : Fin (n.len + 1),
    z.1 k * (redCount (A.val.obj (atInterval (Fin.zero_le k) 0)) : ℝ)) : AddCircle (1 : ℝ))
  continuous_toFun := by
    refine continuous_uliftUp.comp (AddCircle.continuous_mk' _ |>.comp ?_)
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((continuous_apply k).comp continuous_subtype_val).mul continuous_const

lemma sum_stdSimplex_map {m n : SimplexCategory} (f : n ⟶ m)
    (z : stdSimplex ℝ (Fin (n.len + 1))) (c : Fin (m.len + 1) → ℝ) :
    ∑ l : Fin (m.len + 1), (stdSimplex.map f z).1 l * c l =
      ∑ k : Fin (n.len + 1), z.1 k * c (f.toOrderHom k) := by
  have h : ∀ l : Fin (m.len + 1),
      (stdSimplex.map f z).1 l * c l =
        ∑ k ∈ Finset.univ.filter (fun k => f.toOrderHom k = l), z.1 k * c (f.toOrderHom k) := by
    intro l
    change (stdSimplex.map f z) l * c l = _
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkl : f.toOrderHom k = l := (Finset.mem_filter.mp hk).2
    rw [hkl]
    rfl
  simp_rw [h]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

noncomputable def redSSetMap :
    SB.{uB, vB, uC, vC} ⟶ TopCat.toSSet.obj CircleU.{max uB vB uC vC} where
  app n := ↾fun A => (CircleU.{max uB vB uC vC}.toSSetObjEquiv n).symm (redSimplexFun A.down)
  naturality m n g := by
    rcases m with ⟨m⟩
    rcases n with ⟨n⟩
    rcases g with ⟨f⟩
    ext A
    apply (CircleU.{max uB vB uC vC}.toSSetObjEquiv (op n)).injective
    ext z
    let A0 := A.down
    have h1 : ((CircleU.{max uB vB uC vC}.toSSetObjEquiv (op n))
        ((TopCat.toSSet.obj CircleU.{max uB vB uC vC}).map f.op
          ((CircleU.{max uB vB uC vC}.toSSetObjEquiv (op m)).symm
            (redSimplexFun.{max uB vB uC vC, uB, vB} A0))) z).down =
        (↑(∑ l : Fin (m.len + 1),
          (stdSimplex.map f z).1 l * (redCount (A0.val.obj (atInterval (Fin.zero_le l) 0)) : ℝ)) :
          AddCircle (1 : ℝ)) := by
      rw [TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply]
      rfl
    have h2 : ((CircleU.{max uB vB uC vC}.toSSetObjEquiv (op n))
        ((CircleU.{max uB vB uC vC}.toSSetObjEquiv (op n)).symm
          (redSimplexFun.{max uB vB uC vC, uB, vB} (SB.{uB, vB, uC, vC}.map f.op A).down)) z).down =
        (↑(∑ k : Fin (n.len + 1),
          z.1 k * (redCount ((diagramIndexMap f ⋙ A0.val).obj (atInterval (Fin.zero_le k) 0)) : ℝ)) :
          AddCircle (1 : ℝ)) := by
      rw [Equiv.apply_symm_apply]
      rfl
    change ((CircleU.{max uB vB uC vC}.toSSetObjEquiv (op n))
        ((CircleU.{max uB vB uC vC}.toSSetObjEquiv (op n)).symm
          (redSimplexFun.{max uB vB uC vC, uB, vB} (SB.{uB, vB, uC, vC}.map f.op A).down)) z).down =
      ((CircleU.{max uB vB uC vC}.toSSetObjEquiv (op n))
        ((TopCat.toSSet.obj CircleU.{max uB vB uC vC}).map f.op
          ((CircleU.{max uB vB uC vC}.toSSetObjEquiv (op m)).symm
            (redSimplexFun.{max uB vB uC vC, uB, vB} A0))) z).down
    rw [h1, h2]
    have hsum : ∑ l : Fin (m.len + 1),
        (stdSimplex.map f z).1 l * (redCount (A0.val.obj (atInterval (Fin.zero_le l) 0)) : ℝ) =
        ∑ k : Fin (n.len + 1),
        z.1 k * (redCount (A0.val.obj (atInterval (Fin.zero_le (f.toOrderHom k)) 0)) : ℝ) :=
      sum_stdSimplex_map f z (fun l => (redCount (A0.val.obj (atInterval (Fin.zero_le l) 0)) : ℝ))
    have hdiff : ∀ k : Fin (n.len + 1),
        (redCount ((diagramIndexMap f ⋙ A0.val).obj (atInterval (Fin.zero_le k) 0)) : ℝ) =
        (redCount (A0.val.obj (atInterval (Fin.zero_le (f.toOrderHom k)) 0)) : ℝ) -
        (redCount (A0.val.obj (atInterval (Fin.zero_le (f.toOrderHom 0)) 0)) : ℝ) := by
      intro k
      have hadd := redCount_diag_add A0.property (s := 0)
        (Fin.zero_le (f.toOrderHom 0)) (f.toOrderHom.monotone (Fin.zero_le k))
      have hv := redCount_diag_vert A0.property
        (hij := f.toOrderHom.monotone (Fin.zero_le k)) (Fin.zero_le (f.toOrderHom 0))
      have hInt : redCount ((diagramIndexMap f ⋙ A0.val).obj (atInterval (Fin.zero_le k) 0)) =
          redCount (A0.val.obj (atInterval (Fin.zero_le (f.toOrderHom k)) 0)) -
          redCount (A0.val.obj (atInterval (Fin.zero_le (f.toOrderHom 0)) 0)) := by
        change redCount (A0.val.obj (atInterval (f.toOrderHom.monotone (Fin.zero_le k)) (f.toOrderHom 0))) = _
        omega
      exact_mod_cast hInt
    have hcalc : ∑ k : Fin (n.len + 1),
        z.1 k * (redCount ((diagramIndexMap f ⋙ A0.val).obj (atInterval (Fin.zero_le k) 0)) : ℝ) =
        (∑ l : Fin (m.len + 1),
          (stdSimplex.map f z).1 l * (redCount (A0.val.obj (atInterval (Fin.zero_le l) 0)) : ℝ)) -
        (redCount (A0.val.obj (atInterval (Fin.zero_le (f.toOrderHom 0)) 0)) : ℝ) := by
      rw [hsum]
      simp_rw [hdiff, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, z.2.2, one_mul]
    rw [hcalc]
    let c : ℤ := redCount (A0.val.obj (atInterval (Fin.zero_le (f.toOrderHom 0)) 0))
    have hc : (↑((∑ l : Fin (m.len + 1),
        (stdSimplex.map f z).1 l * (redCount (A0.val.obj (atInterval (Fin.zero_le l) 0)) : ℝ)) -
        (c : ℝ)) : AddCircle (1 : ℝ)) =
        (↑(∑ l : Fin (m.len + 1),
        (stdSimplex.map f z).1 l * (redCount (A0.val.obj (atInterval (Fin.zero_le l) 0)) : ℝ)) : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.eq]
      change -( _ - (c : ℝ)) + _ ∈ AddSubgroup.zmultiples (1 : ℝ)
      have hring : -((∑ l : Fin (m.len + 1),
          (stdSimplex.map f z).1 l * (redCount (A0.val.obj (atInterval (Fin.zero_le l) 0)) : ℝ)) - (c : ℝ)) +
          (∑ l : Fin (m.len + 1),
          (stdSimplex.map f z).1 l * (redCount (A0.val.obj (atInterval (Fin.zero_le l) 0)) : ℝ)) =
          c • (1 : ℝ) := by simp
      rw [hring]
      exact ⟨c, rfl⟩
    exact hc

noncomputable def redTopMap : C(|SB.{uB, vB, uC, vC}|, AddCircle (1 : ℝ)) :=
  ⟨fun x => (((sSetTopAdj.homEquiv _ _).symm redSSetMap.{uB, vB, uC, vC}) x).down,
   continuous_uliftDown.comp ((sSetTopAdj.homEquiv _ _).symm redSSetMap.{uB, vB, uC, vC}).hom.continuous⟩

lemma redTopMap_simplex {n : SimplexCategory}
    (A : SB.{uB, vB, uC, vC}.obj (op n)) (z : stdSimplex ℝ (Fin (n.len + 1))) :
    redTopMap.{uB, vB, uC, vC} (simplexMap A z) =
      (redSimplexFun.{max uB vB uC vC, uB, vB} A.down z).down := by
  let ψ : |SB.{uB, vB, uC, vC}| ⟶ CircleU.{max uB vB uC vC} :=
    (sSetTopAdj.homEquiv _ _).symm redSSetMap.{uB, vB, uC, vC}
  have h1 : sSetTopAdj.homEquiv _ _ ψ = redSSetMap.{uB, vB, uC, vC} :=
    (sSetTopAdj.homEquiv _ _).apply_symm_apply redSSetMap.{uB, vB, uC, vC}
  have h2 : (CircleU.{max uB vB uC vC}.toSSetObjEquiv (op n)) ((sSetTopAdj.homEquiv _ _ ψ).app (op n) A) z =
      (CircleU.{max uB vB uC vC}.toSSetObjEquiv (op n)) (redSSetMap.{uB, vB, uC, vC}.app (op n) A) z := by
    rw [h1]
  have h3 : (CircleU.{max uB vB uC vC}.toSSetObjEquiv (op n)) (redSSetMap.{uB, vB, uC, vC}.app (op n) A) z =
      redSimplexFun.{max uB vB uC vC, uB, vB} A.down z := by
    simp [redSSetMap]
  have h4 : (CircleU.{max uB vB uC vC}.toSSetObjEquiv (op n)) ((sSetTopAdj.homEquiv _ _ ψ).app (op n) A) z =
      ψ (simplexMap A z) := by
    rw [Adjunction.homEquiv_unit]
    let u : SimplexCategory.toTop.obj n ⟶ |SB.{uB, vB, uC, vC}| :=
      ((sSetTopAdj.unit.app SB.{uB, vB, uC, vC}).app (op n) A).down
    have hun : u = SSet.toTopSimplex.inv.app n ≫ SSet.toTop.map (SSet.yonedaEquiv.symm A) :=
      sSetTopAdj_unit_app_app_down SB.{uB, vB, uC, vC} (op n) A
    change ψ (u (ULift.up z)) = ψ (simplexMap A z)
    rw [hun]
    rfl
  exact congrArg ULift.down (h4.symm.trans (h2.trans h3))

lemma loops_not_homotopic_B :
    ¬ Path.Homotopic
      (loopOfEdge (S := SB.{uB, vB, uC, vC}) ⟨zero0B⟩ ⟨edgeB (CatB.mk' 1 0)⟩
        (congrArg ULift.up (edgeB_face _ _)) (congrArg ULift.up (edgeB_face _ _)))
      (loopOfEdge (S := SB.{uB, vB, uC, vC}) ⟨zero0B⟩ ⟨edgeB (CatB.mk' 0 1)⟩
        (congrArg ULift.up (edgeB_face _ _)) (congrArg ULift.up (edgeB_face _ _))) := by
  intro hHom
  obtain ⟨H⟩ := hHom
  have hHomC : Path.Homotopic
      ((loopOfEdge (S := SB.{uB, vB, uC, vC}) ⟨zero0B⟩ ⟨edgeB (CatB.mk' 1 0)⟩
        (congrArg ULift.up (edgeB_face _ _)) (congrArg ULift.up (edgeB_face _ _))).map
        redTopMap.{uB, vB, uC, vC}.continuous)
      ((loopOfEdge (S := SB.{uB, vB, uC, vC}) ⟨zero0B⟩ ⟨edgeB (CatB.mk' 0 1)⟩
        (congrArg ULift.up (edgeB_face _ _)) (congrArg ULift.up (edgeB_face _ _))).map
        redTopMap.{uB, vB, uC, vC}.continuous) :=
    ⟨H.map redTopMap.{uB, vB, uC, vC}⟩
  have hpt : redTopMap.{uB, vB, uC, vC} (basept (S := SB.{uB, vB, uC, vC}) ⟨zero0B⟩) = (0 : AddCircle (1 : ℝ)) := by
    exact (redTopMap_simplex (⟨zero0B⟩ : SB.{uB, vB, uC, vC}.obj (op ⦋0⦌)) default).trans
      (by simp [redSimplexFun, zero0B, zeroDiagB, redCount, CatB.mk', CatB.m])
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let p₁ : Path (0 : ℝ) 1 := {
    toFun := fun t => (t : ℝ)
    continuous_toFun := continuous_subtype_val
    source' := rfl
    target' := rfl
  }
  let p₂ : Path (0 : ℝ) 0 := Path.refl 0
  have h1_zero : (↑(1 : ℝ) : AddCircle (1 : ℝ)) = 0 := AddCircle.coe_period (1 : ℝ)
  let q1 : Path.Homotopic.Quotient (redTopMap.{uB, vB, uC, vC} (basept (S := SB.{uB, vB, uC, vC}) ⟨zero0B⟩))
      (redTopMap.{uB, vB, uC, vC} (basept (S := SB.{uB, vB, uC, vC}) ⟨zero0B⟩)) :=
    ⟦(loopOfEdge (S := SB.{uB, vB, uC, vC}) ⟨zero0B⟩ ⟨edgeB (CatB.mk' 1 0)⟩
      (congrArg ULift.up (edgeB_face _ _)) (congrArg ULift.up (edgeB_face _ _))).map
      redTopMap.{uB, vB, uC, vC}.continuous⟧
  let q2 : Path.Homotopic.Quotient (redTopMap.{uB, vB, uC, vC} (basept (S := SB.{uB, vB, uC, vC}) ⟨zero0B⟩))
      (redTopMap.{uB, vB, uC, vC} (basept (S := SB.{uB, vB, uC, vC}) ⟨zero0B⟩)) :=
    ⟦(loopOfEdge (S := SB.{uB, vB, uC, vC}) ⟨zero0B⟩ ⟨edgeB (CatB.mk' 0 1)⟩
      (congrArg ULift.up (edgeB_face _ _)) (congrArg ULift.up (edgeB_face _ _))).map
      redTopMap.{uB, vB, uC, vC}.continuous⟧
  let coeMap : C(ℝ, AddCircle (1 : ℝ)) := ⟨(↑), cov.continuous⟩
  have hp1_eq : Path.Homotopic.Quotient.map (⟦p₁⟧ : Path.Homotopic.Quotient (0 : ℝ) 1) coeMap =
      q1.cast hpt.symm (h1_zero.trans hpt.symm) := by
    change (⟦p₁.map coeMap.continuous⟧ : Path.Homotopic.Quotient _ _) = ⟦_⟧
    congr 1
    ext t
    simp only [Path.map_coe, Path.cast_coe, Function.comp_apply, p₁, coeMap, ContinuousMap.coe_mk,
               loopOfEdge, Path.coe_mk']
    rw [redTopMap_simplex (A := (⟨edgeB (CatB.mk' 1 0)⟩ : SB.{uB, vB, uC, vC}.obj (op ⦋1⦌)))]
    simp only [redSimplexFun, ContinuousMap.coe_mk]
    rw [Fin.sum_univ_two]
    simp [edgeB, edgeDiagB, atInterval, interval, redCount, CatB.mk', CatB.m,
          stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc]
  have hp2_eq : Path.Homotopic.Quotient.map (⟦p₂⟧ : Path.Homotopic.Quotient (0 : ℝ) 0) coeMap =
      q2.cast hpt.symm hpt.symm := by
    change (⟦p₂.map coeMap.continuous⟧ : Path.Homotopic.Quotient _ _) = ⟦_⟧
    congr 1
    ext t
    simp only [Path.map_coe, Path.cast_coe, Function.comp_apply, p₂, Path.refl_apply, coeMap,
               ContinuousMap.coe_mk, loopOfEdge, Path.coe_mk']
    rw [redTopMap_simplex (A := (⟨edgeB (CatB.mk' 0 1)⟩ : SB.{uB, vB, uC, vC}.obj (op ⦋1⦌)))]
    simp only [redSimplexFun, ContinuousMap.coe_mk]
    rw [Fin.sum_univ_two]
    simp [edgeB, edgeDiagB, atInterval, interval, redCount, CatB.mk', CatB.m,
          stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc]
  have h1 : cov.monodromy q1 ⟨(0 : ℝ), hpt.symm⟩ = ⟨(1 : ℝ), h1_zero.trans hpt.symm⟩ :=
    cov.monodromy_eq_of_map_eq (⟦p₁⟧ : Path.Homotopic.Quotient (0 : ℝ) 1) hp1_eq
  have h2 : cov.monodromy q2 ⟨(0 : ℝ), hpt.symm⟩ = ⟨(0 : ℝ), hpt.symm⟩ :=
    cov.monodromy_eq_of_map_eq (⟦p₂⟧ : Path.Homotopic.Quotient (0 : ℝ) 0) hp2_eq
  have hq : q1 = q2 := Quotient.sound hHomC
  rw [hq] at h1
  have h10 : (1 : ℝ) = (0 : ℝ) := congrArg Subtype.val (h1.symm.trans h2)
  exact one_ne_zero h10

lemma disproof_aux :
    ¬ (∀ {B : Type uB} {C : Type uC} [Category.{vB} B] [Category.{vC} C]
      (b : Waldhausen B) (c : Waldhausen C) (F : B ⥤ C) (inc : WaldhausenInclusion b c F),
      ExtensionClosed c F → StrictlyCofinal F →
      WeakHomotopyEquivalence (SSet.toTop.map (wSMap inc.toExact))) := by
  intro hMain
  have hWhe := hMain waldhausenB.{uB, vB} waldhausenC.{uC, vC} incF waldhausenInc extClosed cofinal
  let x₀ : |SB.{uB, vB, uC, vC}| := basept ⟨zero0B⟩
  have hInj : Function.Injective (mapHomotopyGroup (SSet.toTop.map fSSet.{uB, vB, uC, vC}) x₀ 1) :=
    (hWhe.2 x₀ 0).1
  let loop1 := loopOfEdge (S := SB.{uB, vB, uC, vC}) ⟨zero0B⟩ ⟨edgeB (CatB.mk' 1 0)⟩
    (congrArg ULift.up (edgeB_face _ _)) (congrArg ULift.up (edgeB_face _ _))
  let loop2 := loopOfEdge (S := SB.{uB, vB, uC, vC}) ⟨zero0B⟩ ⟨edgeB (CatB.mk' 0 1)⟩
    (congrArg ULift.up (edgeB_face _ _)) (congrArg ULift.up (edgeB_face _ _))
  let g1 : GenLoop (Fin 1) |SB.{uB, vB, uC, vC}| x₀ := (genLoopEquivOfUnique (Fin 1)).symm loop1
  let g2 : GenLoop (Fin 1) |SB.{uB, vB, uC, vC}| x₀ := (genLoopEquivOfUnique (Fin 1)).symm loop2
  have hEqC : mapHomotopyGroup (SSet.toTop.map fSSet.{uB, vB, uC, vC}) x₀ 1 ⟦g1⟧ =
      mapHomotopyGroup (SSet.toTop.map fSSet.{uB, vB, uC, vC}) x₀ 1 ⟦g2⟧ := by
    apply (HomotopyGroup.pi1EquivFundamentalGroup).injective
    apply Quotient.sound
    let t1 : SC.{uB, vB, uC, vC}.obj (op ⦋2⦌) := ⟨tri1C⟩
    let t2 : SC.{uB, vB, uC, vC}.obj (op ⦋2⦌) := ⟨tri2C⟩
    let z0C : SC.{uB, vB, uC, vC}.obj (op ⦋0⦌) := fSSet.{uB, vB, uC, vC}.app (op ⦋0⦌) ⟨zero0B⟩
    have hptC : SSet.toTop.map fSSet.{uB, vB, uC, vC} x₀ = basept z0C :=
      simplexMap_map fSSet.{uB, vB, uC, vC} (⟨zero0B⟩ : SB.{uB, vB, uC, vC}.obj (op ⦋0⦌)) default
    let e2C : SC.{uB, vB, uC, vC}.obj (op ⦋1⦌) := fSSet.{uB, vB, uC, vC}.app (op ⦋1⦌) ⟨edgeB (CatB.mk' 1 0)⟩
    let e0C : SC.{uB, vB, uC, vC}.obj (op ⦋1⦌) := fSSet.{uB, vB, uC, vC}.app (op ⦋1⦌) ⟨edgeB (CatB.mk' 0 1)⟩
    let e1C : SC.{uB, vB, uC, vC}.obj (op ⦋1⦌) :=
      SC.{uB, vB, uC, vC}.map (SimplexCategory.δ (1 : Fin 3)).op t1
    have he2_0 : SC.{uB, vB, uC, vC}.map (SimplexCategory.δ (1 : Fin 2)).op e2C = z0C :=
      congrArg (fSSet.{uB, vB, uC, vC}.app (op ⦋0⦌)) (congrArg ULift.up (edgeB_face _ _))
    have he2_1 : SC.{uB, vB, uC, vC}.map (SimplexCategory.δ (0 : Fin 2)).op e2C = z0C :=
      congrArg (fSSet.{uB, vB, uC, vC}.app (op ⦋0⦌)) (congrArg ULift.up (edgeB_face _ _))
    have he0_0 : SC.{uB, vB, uC, vC}.map (SimplexCategory.δ (1 : Fin 2)).op e0C = z0C :=
      congrArg (fSSet.{uB, vB, uC, vC}.app (op ⦋0⦌)) (congrArg ULift.up (edgeB_face _ _))
    have he0_1 : SC.{uB, vB, uC, vC}.map (SimplexCategory.δ (0 : Fin 2)).op e0C = z0C :=
      congrArg (fSSet.{uB, vB, uC, vC}.app (op ⦋0⦌)) (congrArg ULift.up (edgeB_face _ _))
    have he1_0 : SC.{uB, vB, uC, vC}.map (SimplexCategory.δ (1 : Fin 2)).op e1C = z0C := by
      have hsid : (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3)) =
          (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3)) := by
        ext i; change Fin 1 at i; fin_cases i; rfl
      change SC.{uB, vB, uC, vC}.map (SimplexCategory.δ (1 : Fin 2)).op
          (SC.{uB, vB, uC, vC}.map (SimplexCategory.δ (1 : Fin 3)).op t1) = z0C
      rw [← Functor.map_comp_apply, ← op_comp, hsid, op_comp, Functor.map_comp_apply]
      have hd2 : SC.{uB, vB, uC, vC}.map (SimplexCategory.δ (2 : Fin 3)).op t1 = e2C :=
        congrArg ULift.up tri1C_d2
      rw [hd2]
      exact he2_0
    have he1_1 : SC.{uB, vB, uC, vC}.map (SimplexCategory.δ (0 : Fin 2)).op e1C = z0C := by
      have hsid : (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3)) =
          (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3)) := by
        ext i; change Fin 1 at i; fin_cases i; rfl
      change SC.{uB, vB, uC, vC}.map (SimplexCategory.δ (0 : Fin 2)).op
          (SC.{uB, vB, uC, vC}.map (SimplexCategory.δ (1 : Fin 3)).op t1) = z0C
      rw [← Functor.map_comp_apply, ← op_comp, hsid, op_comp, Functor.map_comp_apply]
      have hd0 : SC.{uB, vB, uC, vC}.map (SimplexCategory.δ (0 : Fin 3)).op t1 =
          SC.{uB, vB, uC, vC}.map (SimplexCategory.σ (0 : Fin 1)).op z0C := congrArg ULift.up tri1C_d0_degen
      rw [hd0, ← Functor.map_comp_apply, ← op_comp]
      have hcomp : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
        ext i; change Fin 1 at i; fin_cases i; rfl
      rw [hcomp, op_id, Functor.map_id_apply]
    have hH1 := homotopic_of_tri1 z0C t1 e2C e1C
      (congrArg ULift.up tri1C_d2) rfl (congrArg ULift.up tri1C_d0_degen)
      he2_0 he2_1 he1_0 he1_1
    have hH2 := homotopic_of_tri2 z0C t2 e1C e0C
      (congrArg ULift.up tri2C_d2_degen) (congrArg ULift.up tri1C_d1_eq_tri2C_d1.symm)
      (congrArg ULift.up tri2C_d0) he1_0 he1_1 he0_0 he0_1
    have hH : Path.Homotopic (loopOfEdge z0C e2C he2_0 he2_1) (loopOfEdge z0C e0C he0_0 he0_1) :=
      hH1.trans hH2
    have hEq1 : (genLoopEquivOfUnique (Fin 1)) (mapGenLoop (SSet.toTop.map fSSet.{uB, vB, uC, vC}) g1) =
        (loopOfEdge z0C e2C he2_0 he2_1).cast hptC hptC := by
      ext t
      simp only [genLoopEquivOfUnique, mapGenLoop, g1, loop1, loopOfEdge,
                 Path.cast_coe, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
                 ContinuousMap.coe_mk, Path.coe_mk']
      exact simplexMap_map fSSet.{uB, vB, uC, vC}
        (⟨edgeB (CatB.mk' 1 0)⟩ : SB.{uB, vB, uC, vC}.obj (op ⦋1⦌))
        (stdSimplexHomeomorphUnitInterval.symm t)
    have hEq2 : (genLoopEquivOfUnique (Fin 1)) (mapGenLoop (SSet.toTop.map fSSet.{uB, vB, uC, vC}) g2) =
        (loopOfEdge z0C e0C he0_0 he0_1).cast hptC hptC := by
      ext t
      simp only [genLoopEquivOfUnique, mapGenLoop, g2, loop2, loopOfEdge,
                 Path.cast_coe, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
                 ContinuousMap.coe_mk, Path.coe_mk']
      exact simplexMap_map fSSet.{uB, vB, uC, vC}
        (⟨edgeB (CatB.mk' 0 1)⟩ : SB.{uB, vB, uC, vC}.obj (op ⦋1⦌))
        (stdSimplexHomeomorphUnitInterval.symm t)
    change Path.Homotopic
      ((genLoopEquivOfUnique (Fin 1)) (mapGenLoop (SSet.toTop.map fSSet.{uB, vB, uC, vC}) g1))
      ((genLoopEquivOfUnique (Fin 1)) (mapGenLoop (SSet.toTop.map fSSet.{uB, vB, uC, vC}) g2))
    rw [hEq1, hEq2]
    exact hH
  have hEqB : (⟦g1⟧ : HomotopyGroup.Pi 1 |SB.{uB, vB, uC, vC}| x₀) = ⟦g2⟧ := hInj hEqC
  have hFund : HomotopyGroup.pi1EquivFundamentalGroup (⟦g1⟧ : HomotopyGroup.Pi 1 |SB.{uB, vB, uC, vC}| x₀) =
      HomotopyGroup.pi1EquivFundamentalGroup ⟦g2⟧ := congrArg _ hEqB
  have hHomB : Path.Homotopic loop1 loop2 := by
    have h1 := Quotient.exact hFund
    simp only [g1, g2, Equiv.apply_symm_apply] at h1
    exact h1
  exact loops_not_homotopic_B hHomB

end OMA.P_mo_23515

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_23515.main) :=
  OMA.P_mo_23515.disproof_aux
