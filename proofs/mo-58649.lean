import OMAStatements.S_mo_58649
open OMA.S_mo_58649
open FirstOrder
universe u w
namespace OMAAux_S_mo_58649
open FirstOrder
theorem main_aux : ∀ (L : Language.{u}) (M : Type w) [L.Structure M]
    (A B C : L.Substructure M) (hB : A ≤ B) (hC : A ≤ C),
    ∃ (N : Type w) (_ : L.Structure N) (f : L.Embedding B N) (g : L.Embedding C N),
      (∀ x : A, f (A.inclusion hB x) = g (A.inclusion hC x)) ∧
      Set.range f ∩ Set.range g = Set.range (fun x : A => f (A.inclusion hB x))  := by
  intro L M _ A B C hB hC
  classical
  let N := ↥B ⊕ {c : ↥C // (c : M) ∉ A}
  let f : ↥B → N := fun b => Sum.inl b
  let g : ↥C → N := fun c =>
    if h : (c : M) ∈ A then Sum.inl ⟨c, hB h⟩ else Sum.inr ⟨c, h⟩
  have finj : Function.Injective f := fun a b h => Sum.inl_injective h
  have ginj : Function.Injective g := by
    intro a b h
    simp only [g] at h
    by_cases ha : (a : M) ∈ A <;> by_cases hb : (b : M) ∈ A <;> simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true] at h
    · have := congrArg Subtype.val (Sum.inl_injective h)
      exact Subtype.ext this
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg Subtype.val (Sum.inr_injective h)
  have gA : ∀ x : ↥A, g (A.inclusion hC x) = f (A.inclusion hB x) := by
    intro x
    have hx : ((A.inclusion hC x : ↥C) : M) ∈ A := x.2
    simp only [g, dif_pos hx, f]
    rfl
  have inter : ∀ (b : ↥B) (c : ↥C), f b = g c → ∃ x : ↥A, A.inclusion hB x = b ∧ A.inclusion hC x = c := by
    intro b c h
    by_cases hc : (c : M) ∈ A
    · simp only [f, g, dif_pos hc] at h
      have h' : (b : M) = (c : M) := congrArg Subtype.val (Sum.inl_injective h)
      exact ⟨⟨c, hc⟩, Subtype.ext h'.symm, Subtype.ext rfl⟩
    · simp only [f, g, dif_neg hc] at h
      exact absurd h Sum.inl_ne_inr
  have mix : ∀ {n : ℕ} (b : Fin n → ↥B) (c : Fin n → ↥C), f ∘ b = g ∘ c →
      ∃ a : Fin n → ↥A, (A.inclusion hB) ∘ a = b ∧ (A.inclusion hC) ∘ a = c := by
    intro n b c h
    choose a h1 h2 using fun i => inter (b i) (c i) (congrFun h i)
    exact ⟨a, funext h1, funext h2⟩
  have funcompat : ∀ {n : ℕ} (F : L.Functions n) (b : Fin n → ↥B) (c : Fin n → ↥C), f ∘ b = g ∘ c →
      f (Language.Structure.funMap F b) = g (Language.Structure.funMap F c) := by
    intro n F b c h
    obtain ⟨a, rfl, rfl⟩ := mix b c h
    rw [← (A.inclusion hB).map_fun, ← (A.inclusion hC).map_fun, gA]
  have relcompat : ∀ {n : ℕ} (R : L.Relations n) (b : Fin n → ↥B) (c : Fin n → ↥C), f ∘ b = g ∘ c →
      (Language.Structure.RelMap R b ↔ Language.Structure.RelMap R c) := by
    intro n R b c h
    obtain ⟨a, rfl, rfl⟩ := mix b c h
    rw [(A.inclusion hB).map_rel, (A.inclusion hC).map_rel]
  let funN : ∀ {n : ℕ}, L.Functions n → (Fin n → N) → N := fun {n} F x =>
    if h : ∃ b : Fin n → ↥B, f ∘ b = x then f (Language.Structure.funMap F h.choose)
    else if h' : ∃ c : Fin n → ↥C, g ∘ c = x then g (Language.Structure.funMap F h'.choose)
    else if hn : 0 < n then x ⟨0, hn⟩
    else absurd (show ∃ b : Fin n → ↥B, f ∘ b = x from
      ⟨fun i => absurd i.2 (by omega), funext fun i => absurd i.2 (by omega)⟩) h
  let relN : ∀ {n : ℕ}, L.Relations n → (Fin n → N) → Prop := fun {n} R x =>
    (∃ b : Fin n → ↥B, f ∘ b = x ∧ Language.Structure.RelMap R b) ∨
    (∃ c : Fin n → ↥C, g ∘ c = x ∧ Language.Structure.RelMap R c)
  letI : L.Structure N := ⟨funN, relN⟩
  have fB : ∀ {n : ℕ} (F : L.Functions n) (b : Fin n → ↥B), funN F (f ∘ b) = f (Language.Structure.funMap F b) := by
    intro n F b
    have h : ∃ b' : Fin n → ↥B, f ∘ b' = f ∘ b := ⟨b, rfl⟩
    simp only [funN, dif_pos h]
    have : h.choose = b := funext fun i => finj (congrFun h.choose_spec i)
    rw [this]
  have gC : ∀ {n : ℕ} (F : L.Functions n) (c : Fin n → ↥C), funN F (g ∘ c) = g (Language.Structure.funMap F c) := by
    intro n F c
    by_cases h : ∃ b : Fin n → ↥B, f ∘ b = g ∘ c
    · simp only [funN, dif_pos h]
      exact funcompat F _ _ h.choose_spec
    · have h' : ∃ c' : Fin n → ↥C, g ∘ c' = g ∘ c := ⟨c, rfl⟩
      simp only [funN, dif_neg h, dif_pos h']
      have : h'.choose = c := funext fun i => ginj (congrFun h'.choose_spec i)
      rw [this]
  have rB : ∀ {n : ℕ} (R : L.Relations n) (b : Fin n → ↥B), relN R (f ∘ b) ↔ Language.Structure.RelMap R b := by
    intro n R b
    constructor
    · rintro (⟨b', h, hR⟩ | ⟨c, h, hR⟩)
      · have : b' = b := funext fun i => finj (congrFun h i)
        rwa [this] at hR
      · exact (relcompat R b c h.symm).mpr hR
    · intro hR
      exact Or.inl ⟨b, rfl, hR⟩
  have rC : ∀ {n : ℕ} (R : L.Relations n) (c : Fin n → ↥C), relN R (g ∘ c) ↔ Language.Structure.RelMap R c := by
    intro n R c
    constructor
    · rintro (⟨b, h, hR⟩ | ⟨c', h, hR⟩)
      · exact (relcompat R b c h).mp hR
      · have : c' = c := funext fun i => ginj (congrFun h i)
        rwa [this] at hR
    · intro hR
      exact Or.inr ⟨c, rfl, hR⟩
  let F : L.Embedding B N :=
    { toFun := f, inj' := finj, map_fun' := fun F x => (fB F x).symm, map_rel' := fun R x => rB R x }
  let G : L.Embedding C N :=
    { toFun := g, inj' := ginj, map_fun' := fun F x => (gC F x).symm, map_rel' := fun R x => rC R x }
  refine ⟨N, this, F, G, fun x => (gA x).symm, ?_⟩
  apply Set.eq_of_subset_of_subset
  · rintro y ⟨⟨b, rfl⟩, ⟨c, hc⟩⟩
    obtain ⟨x, h1, _⟩ := inter b c hc.symm
    exact ⟨x, by subst h1; rfl⟩
  · rintro y ⟨x, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨_, gA x⟩⟩
end OMAAux_S_mo_58649

theorem OMA.solution : type_of% @OMA.S_mo_58649.main := by exact @OMAAux_S_mo_58649.main_aux
