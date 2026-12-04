import OMAStatements.S_mo_436352

namespace OMA.X_mo_436352

open OMA.S_mo_436352

structure P where
  v : ℕ ⊕ Bool

def le' : ℕ ⊕ Bool → ℕ ⊕ Bool → Prop
  | Sum.inl n, Sum.inl m => m ≤ n
  | Sum.inr _, Sum.inl _ => True
  | Sum.inr b, Sum.inr c => b = c
  | Sum.inl _, Sum.inr _ => False

def le (a b : P) : Prop := le' a.v b.v

theorem le_refl' (a : P) : le a a := by
  rcases a with ⟨a | a⟩ <;> simp [le, le']

theorem le_trans' (a b c : P) : le a b → le b c → le a c := by
  rcases a with ⟨a | a⟩ <;> rcases b with ⟨b | b⟩ <;> rcases c with ⟨c | c⟩ <;>
    simp [le, le'] <;> intros <;> (try subst_vars) <;> (try omega) <;> trivial

theorem le_antisymm' (a b : P) : le a b → le b a → a = b := by
  rcases a with ⟨a | a⟩ <;> rcases b with ⟨b | b⟩ <;> simp [le, le'] <;> intros <;>
    (try subst_vars) <;> (try omega) <;> trivial

theorem le_top' (a : P) : le a ⟨Sum.inl 0⟩ := by
  rcases a with ⟨a | a⟩ <;> simp [le, le']

def topo : TopologicalSpace P where
  IsOpen U := ∀ a b, le a b → a ∈ U → b ∈ U
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter := fun s t hs ht a b hab ha => ⟨hs a b hab ha.1, ht a b hab ha.2⟩
  isOpen_sUnion := fun S hS a b hab ha => by
    obtain ⟨s, hsS, has⟩ := ha
    exact ⟨s, hsS, hS s hsS a b hab has⟩

def F' : ℕ ⊕ Bool → ℕ ⊕ Bool
  | Sum.inl n => Sum.inl (n + 1)
  | Sum.inr b => Sum.inr (!b)

def F (a : P) : P := ⟨F' a.v⟩

theorem F_mono (a b : P) : le a b → le (F a) (F b) := by
  rcases a with ⟨a | a⟩ <;> rcases b with ⟨b | b⟩ <;> simp [le, le', F, F']

theorem F_ne (a : P) : F a ≠ a := by
  rcases a with ⟨a | a⟩
  · simp [F, F']
  · cases a <;> simp [F, F']

theorem X_main : ¬ (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T0Space X],
      IsAENormal X → ∀ f : C(X, X), ∃ x : X, f x = x) := by
  intro h
  letI : TopologicalSpace P := topo
  have hopen : ∀ U : Set P, IsOpen U ↔ ∀ a b, le a b → a ∈ U → b ∈ U := fun U => Iff.rfl
  haveI : CompactSpace P := by
    classical
    constructor
    rw [isCompact_iff_finite_subcover]
    intro ι U hU hcov
    obtain ⟨i1, h1⟩ := Set.mem_iUnion.1 (hcov (Set.mem_univ (⟨Sum.inr true⟩ : P)))
    obtain ⟨i2, h2⟩ := Set.mem_iUnion.1 (hcov (Set.mem_univ (⟨Sum.inr false⟩ : P)))
    refine ⟨{i1, i2}, ?_⟩
    intro x _
    simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton]
    rcases x with ⟨x | x⟩
    · exact ⟨i1, Or.inl rfl, (hopen _).1 (hU i1) _ _ (by simp [le, le']) h1⟩
    · cases x
      · exact ⟨i2, Or.inr rfl, h2⟩
      · exact ⟨i1, Or.inl rfl, h1⟩
  haveI : T0Space P := by
    rw [t0Space_iff_inseparable]
    intro x y hxy
    have ox : IsOpen {b | le x b} := (hopen _).2 (fun a b hab ha => le_trans' _ _ _ ha hab)
    have oy : IsOpen {b | le y b} := (hopen _).2 (fun a b hab ha => le_trans' _ _ _ ha hab)
    have h1 : y ∈ {b | le x b} := (hxy.mem_open_iff ox).1 (le_refl' x)
    have h2 : x ∈ {b | le y b} := (hxy.mem_open_iff oy).2 (le_refl' y)
    exact le_antisymm' _ _ h1 h2
  have hAE : IsAENormal P := by
    intro Y _ _ A hA f
    classical
    let g : Y → P := fun y => if hy : y ∈ A then f ⟨y, hy⟩ else ⟨Sum.inl 0⟩
    refine ⟨⟨g, ?_⟩, fun a => ?_⟩
    · rw [continuous_def]
      intro V hV
      by_cases h0 : (⟨Sum.inl 0⟩ : P) ∈ V
      · have hf := f.continuous.isOpen_preimage V hV
        rw [isOpen_induced_iff] at hf
        obtain ⟨t, ht, hteq⟩ := hf
        have e : g ⁻¹' V = t ∪ Aᶜ := by
          ext y
          by_cases hy : y ∈ A
          · have hmem : ((⟨y, hy⟩ : A) ∈ Subtype.val ⁻¹' t) ↔ ((⟨y, hy⟩ : A) ∈ f ⁻¹' V) := by
              rw [hteq]
            simp only [Set.mem_preimage] at hmem
            simp only [Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, g, dif_pos hy]
            simp only [hy, not_true_eq_false, or_false]
            exact hmem.symm
          · simp [g, hy, h0]
        rw [e]
        exact ht.union hA.isOpen_compl
      · have e : g ⁻¹' V = ∅ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro hy
          exact h0 ((hopen V).1 hV _ _ (le_top' _) hy)
        rw [e]
        exact isOpen_empty
    · show g a = f a
      simp [g, a.2]
  have hF : Continuous F := by
    rw [continuous_def]
    intro V hV
    exact (hopen _).2 (fun a b hab ha => (hopen V).1 hV _ _ (F_mono _ _ hab) ha)
  obtain ⟨x, hx⟩ := h P hAE ⟨F, hF⟩
  exact F_ne x hx

end OMA.X_mo_436352

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436352.main) := OMA.X_mo_436352.X_main
