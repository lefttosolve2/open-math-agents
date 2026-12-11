import OMAStatements.S_mo_499925

namespace OMA.R_mo_499925_R1

open Set OMA.S_mo_499925

private theorem disjoint_union_add {X : Type} {μ : Set X → ℝ}
    (hX : Cardinal.aleph0 < Cardinal.mk X)
    (hadd : ∀ (ι : Type) (s : ι → Set X), Cardinal.mk ι < Cardinal.mk X →
      Pairwise (Function.onFun Disjoint s) → HasSum (fun i => μ (s i)) (μ (⋃ i, s i)))
    {S T : Set X} (hST : Disjoint S T) : μ (S ∪ T) = μ S + μ T := by
  let s : Fin 2 → Set X := ![S, T]
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, s, hST.symm]
  have hs := hadd (Fin 2) s ((Cardinal.lt_aleph0_of_finite _).trans hX) hd
  have hu : (⋃ i, s i) = S ∪ T := by
    ext x
    simp [Fin.exists_fin_two, s]
  rw [hu] at hs
  simpa [s, Fin.sum_univ_two] using hs.unique (hasSum_fintype (fun i => μ (s i)))

private theorem measure_monotone {X : Type} {μ : Set X → ℝ}
    (hX : Cardinal.aleph0 < Cardinal.mk X)
    (hadd : ∀ (ι : Type) (s : ι → Set X), Cardinal.mk ι < Cardinal.mk X →
      Pairwise (Function.onFun Disjoint s) → HasSum (fun i => μ (s i)) (μ (⋃ i, s i)))
    (hnonneg : ∀ S, 0 ≤ μ S) : Monotone μ := by
  intro S T hST
  have hu : S ∪ (T \ S) = T := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hST hx
      · exact hx.1
    · intro hx
      by_cases hs : x ∈ S
      · exact Or.inl hs
      · exact Or.inr ⟨hx, hs⟩
  have ha := disjoint_union_add hX hadd (Set.disjoint_left.mpr
    (fun _ hs (ht : _ ∈ T \ S) => ht.2 hs) : Disjoint S (T \ S))
  rw [hu] at ha
  linarith [hnonneg (T \ S)]

private theorem small_null {X : Type} {μ : Set X → ℝ}
    (hsingle : ∀ x, μ {x} = 0)
    (hadd : ∀ (ι : Type) (s : ι → Set X), Cardinal.mk ι < Cardinal.mk X →
      Pairwise (Function.onFun Disjoint s) → HasSum (fun i => μ (s i)) (μ (⋃ i, s i)))
    (S : Set X) (hS : Cardinal.mk S < Cardinal.mk X) : μ S = 0 := by
  let s : S → Set X := fun x => {x.val}
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    exact Set.disjoint_singleton.mpr fun e => hij (Subtype.ext e)
  have hu : (⋃ i, s i) = S := by
    ext x
    simp [s]
  have hs := hadd S s hS hd
  rw [hu] at hs
  exact hs.unique (by simpa only [s, hsingle] using (hasSum_zero : HasSum (fun _ : S => (0 : ℝ)) 0))

private theorem atom_fiber {X : Type} {μ : Set X → ℝ}
    (hX : Cardinal.aleph0 < Cardinal.mk X)
    (hadd : ∀ (ι : Type) (s : ι → Set X), Cardinal.mk ι < Cardinal.mk X →
      Pairwise (Function.onFun Disjoint s) → HasSum (fun i => μ (s i)) (μ (⋃ i, s i)))
    {A : Set X} (hA : 0 < μ A) (f : X → ℕ) : ∃ n : ℕ, μ (A ∩ f ⁻¹' {n}) ≠ 0 := by
  let s : ℕ → Set X := fun n => A ∩ f ⁻¹' {n}
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro m n hmn
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hmn ((show f x = m from hx.2).symm.trans hy.2)
  have hu : (⋃ n, s n) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact hn.1
    · intro hx
      exact mem_iUnion.mpr ⟨f x, hx, rfl⟩
  have hs := hadd ℕ s (by simpa using hX) hd
  rw [hu] at hs
  by_contra! hall
  have hzero : HasSum (fun n => μ (s n)) 0 := by
    simpa only [s, hall] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
  exact hA.ne' (hs.unique hzero)

private theorem atom_coloring {X : Type} [LinearOrder X] {μ : Set X → ℝ}
    (hX : Cardinal.aleph0 < Cardinal.mk X)
    (hadd : ∀ (ι : Type) (s : ι → Set X), Cardinal.mk ι < Cardinal.mk X →
      Pairwise (Function.onFun Disjoint s) → HasSum (fun i => μ (s i)) (μ (⋃ i, s i)))
    (hnonneg : ∀ S, 0 ≤ μ S) (hbounded : ∀ a, μ (Iio a) = 0)
    {A : Set X} (hA : 0 < μ A)
    (hatom : ∀ B : Set X, B ⊆ A → μ B = 0 ∨ μ B = μ A) :
    Nonempty ((EH X).Coloring ℕ) := by
  classical
  let color : (X → ℕ) → ℕ := fun f => (atom_fiber hX hadd hA f).choose
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro f g hfg heq
  obtain ⟨a, ha⟩ := hfg
  let s := A ∩ f ⁻¹' {color f}
  let t := A ∩ g ⁻¹' {color g}
  have hs : μ s ≠ 0 := (atom_fiber hX hadd hA f).choose_spec
  have ht : μ t ≠ 0 := (atom_fiber hX hadd hA g).choose_spec
  have hsA : s ⊆ A := inter_subset_left
  have htA : t ⊆ A := inter_subset_left
  have htFull := (hatom t htA).resolve_left ht
  have hst : s ∩ t ⊆ Iio a := by
    intro x hx
    apply lt_of_not_ge
    intro hax
    exact ha x hax ((show f x = color f from hx.1.2).trans (heq.trans hx.2.2.symm))
  have hmono := measure_monotone hX hadd hnonneg
  have hstZero : μ (s ∩ t) = 0 := by
    apply le_antisymm _ (hnonneg _)
    simpa only [hbounded] using hmono hst
  have hsplit : (s ∩ t) ∪ (s \ t) = s := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_sdiff]
    tauto
  have hdisj : Disjoint (s ∩ t) (s \ t) := by
    exact Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
  have hsd := disjoint_union_add hX hadd hdisj
  rw [hsplit, hstZero, zero_add] at hsd
  have hdisj' : Disjoint t (s \ t) := by
    exact Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hbound := hmono (union_subset htA (fun _ hx => hsA hx.1) : t ∪ (s \ t) ⊆ A)
  rw [disjoint_union_add hX hadd hdisj', htFull, ← hsd] at hbound
  exact hs (le_antisymm (by linarith) (hnonneg s))

private theorem chromatic_number_top {X : Type} [LinearOrder X] (a : X) :
    (EH X).chromaticNumber = ⊤ := by
  by_contra h
  obtain ⟨n, ⟨c⟩⟩ := SimpleGraph.chromaticNumber_ne_top_iff_exists.mp h
  have hinj : Function.Injective (fun k : ℕ => c (fun _ => k)) := by
    intro i j heq
    by_contra hij
    exact c.valid (show (EH X).Adj (fun _ => i) (fun _ => j) from
      ⟨a, fun _ _ => hij⟩) heq
  let : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

/-- At or below the continuum, atomless witnesses give a countable coloring. -/
def H1 : Prop :=
  ∀ (X : Type) [LinearOrder X] [WellFoundedLT X],
    Ordinal.type (α := X) (· < ·) = (Cardinal.mk X).ord →
    Cardinal.aleph0 < Cardinal.mk X → Cardinal.mk X ≤ Cardinal.continuum →
    ∀ μ : Set X → ℝ, (∀ S, 0 ≤ μ S) → μ univ = 1 →
      (∀ (ι : Type) (s : ι → Set X), Cardinal.mk ι < Cardinal.mk X →
        Pairwise (Function.onFun Disjoint s) → HasSum (fun i => μ (s i)) (μ (⋃ i, s i))) →
      (∀ a, μ (Iio a) = 0) → (∀ a, μ {a} = 0) →
      (∀ A : Set X, 0 < μ A → ∃ B : Set X, B ⊆ A ∧ 0 < μ B ∧ μ B < μ A) →
      Nonempty ((EH X).Coloring ℕ)

/-- The size bound for a cardinal carrying an atomless cardinal-additive probability. -/
def H2 : Prop :=
  ∀ X : Type, Cardinal.aleph0 < Cardinal.mk X →
    ∀ μ : Set X → ℝ, (∀ S, 0 ≤ μ S) → μ univ = 1 →
      (∀ (ι : Type) (s : ι → Set X), Cardinal.mk ι < Cardinal.mk X →
        Pairwise (Function.onFun Disjoint s) → HasSum (fun i => μ (s i)) (μ (⋃ i, s i))) →
      (∀ A : Set X, 0 < μ A → ∃ B : Set X, B ⊆ A ∧ 0 < μ B ∧ μ B < μ A) →
      Cardinal.mk X ≤ Cardinal.continuum

theorem main : H1 → H2 → type_of% @OMA.S_mo_499925.main := by
  classical
  intro atomless sizeBound X _ _ hOrd hRVM
  obtain ⟨hX, μ, hnonneg, htotal, hsingle, hadd⟩ := hRVM
  have hbounded (a : X) : μ (Iio a) = 0 :=
    small_null hsingle hadd _ (Cardinal.mk_Iio_lt a hOrd.symm)
  have hne : Nonempty X := by
    by_contra! h
    let : IsEmpty X := h
    simp at hX
  refine ⟨?_, chromatic_number_top hne.some⟩
  by_cases ha : ∃ A : Set X, 0 < μ A ∧ ∀ B : Set X, B ⊆ A → μ B = 0 ∨ μ B = μ A
  · obtain ⟨A, hA, hAll⟩ := ha
    exact atom_coloring hX hadd hnonneg hbounded hA hAll
  · have hsplit (A : Set X) (hA : 0 < μ A) :
        ∃ B : Set X, B ⊆ A ∧ 0 < μ B ∧ μ B < μ A := by
      by_contra! h
      apply ha
      refine ⟨A, hA, fun B hBA => ?_⟩
      by_cases hzero : μ B = 0
      · exact Or.inl hzero
      · have hpos := lt_of_le_of_ne (hnonneg B) (fun e => hzero e.symm)
        exact Or.inr (le_antisymm (measure_monotone hX hadd hnonneg hBA) (h B hBA hpos))
    exact atomless X hOrd hX (sizeBound X hX μ hnonneg htotal hadd hsplit)
      μ hnonneg htotal hadd hbounded hsingle hsplit

end OMA.R_mo_499925_R1
