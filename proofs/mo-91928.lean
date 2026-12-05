import OMAStatements.S_mo_91928
import Mathlib

open OMA.S_mo_91928

lemma convex_germ {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (I : Set R) (hI : I.OrdConnected) :
    ∃ ε : R, 0 < ε ∧
      ((∀ t, 0 < t → t < ε → t ∈ I) ∨ (∀ t, 0 < t → t < ε → t ∉ I)) := by
  by_cases h : ∃ ε : R, 0 < ε ∧ ∀ t, 0 < t → t < ε → t ∉ I
  · obtain ⟨ε, hε, h⟩ := h
    exact ⟨ε, hε, Or.inr h⟩
  · push_neg at h
    obtain ⟨a, ha, -, haI⟩ := h 1 one_pos
    refine ⟨a, ha, Or.inl fun t ht hta => ?_⟩
    obtain ⟨b, -, hbt, hbI⟩ := h t ht
    exact hI.out hbI haI ⟨hbt.le, hta.le⟩

lemma union_germ {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (T : Finset (Set R)) (hT : ∀ I ∈ T, I.OrdConnected) :
    ∃ ε : R, 0 < ε ∧
      ((∀ t, 0 < t → t < ε → ∃ I ∈ T, t ∈ I) ∨
        (∀ t, 0 < t → t < ε → ∀ I ∈ T, t ∉ I)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, Or.inr (by simp)⟩
  | @insert J T _ ih =>
    obtain ⟨e1, he1, h1⟩ := ih (fun I hI => hT I (Finset.mem_insert_of_mem hI))
    obtain ⟨e2, he2, h2⟩ := convex_germ J (hT J (Finset.mem_insert_self _ _))
    refine ⟨min e1 e2, lt_min he1 he2, ?_⟩
    rcases h1 with h1 | h1
    · left
      intro t ht hlt
      obtain ⟨I, hI, htI⟩ := h1 t ht (lt_of_lt_of_le hlt (min_le_left _ _))
      exact ⟨I, Finset.mem_insert_of_mem hI, htI⟩
    rcases h2 with h2 | h2
    · left
      intro t ht hlt
      exact ⟨J, Finset.mem_insert_self _ _,
        h2 t ht (lt_of_lt_of_le hlt (min_le_right _ _))⟩
    · right
      intro t ht hlt I hI
      rcases Finset.mem_insert.1 hI with rfl | hI
      · exact h2 t ht (lt_of_lt_of_le hlt (min_le_right _ _))
      · exact h1 t ht (lt_of_lt_of_le hlt (min_le_left _ _)) I hI

theorem OMA.solution : type_of% @OMA.S_mo_91928.main := by
  intro R _ _ _ _ f hf s hs
  have hd : Definable f 2 {x : Fin 2 → R | (x 0, x 1) ∈ s} := by
    have e : ∀ x : Fin 2 → R, ![x 0, x 1] = x := fun x => by
      ext i
      fin_cases i <;> rfl
    induction hs with
    | zero p =>
      convert Definable.zero (f := f) p using 1
      ext x
      show MvPolynomial.eval ![x 0, x 1] p = 0 ↔ MvPolynomial.eval x p = 0
      rw [e x]
    | pos p =>
      convert Definable.pos (f := f) p using 1
      ext x
      show 0 < MvPolynomial.eval ![x 0, x 1] p ↔ 0 < MvPolynomial.eval x p
      rw [e x]
    | compl _ ih => exact Definable.compl ih
    | inter _ _ ih1 ih2 => exact Definable.inter ih1 ih2
  have hA : Definable f 1 {x : Fin 1 → R | (x 0, f (x 0)) ∈ s} := by
    have h0 : ∀ (x : Fin 1 → R) (y : R),
        Fin.snoc (α := fun _ => R) x y (0 : Fin 2) = x 0 := fun x y => by
      show Fin.snoc (α := fun _ => R) x y (Fin.castSucc (0 : Fin 1)) = x 0
      rw [Fin.snoc_castSucc]
    have h1 : ∀ (x : Fin 1 → R) (y : R),
        Fin.snoc (α := fun _ => R) x y (1 : Fin 2) = y := fun x y => by
      show Fin.snoc (α := fun _ => R) x y (Fin.last 1) = y
      rw [Fin.snoc_last]
    convert Definable.proj (hd.inter (Definable.graph (f := f) (1 : Fin 2) 0)) using 1
    ext x
    show (x 0, f (x 0)) ∈ s ↔ ∃ y : R,
      (Fin.snoc (α := fun _ => R) x y (0 : Fin 2),
        Fin.snoc (α := fun _ => R) x y (1 : Fin 2)) ∈ s ∧
      Fin.snoc (α := fun _ => R) x y (1 : Fin 2) =
        f (Fin.snoc (α := fun _ => R) x y (0 : Fin 2))
    simp only [h0, h1]
    constructor
    · intro h
      exact ⟨f (x 0), h, rfl⟩
    · rintro ⟨y, h, rfl⟩
      exact h
  obtain ⟨T, hT, hTA⟩ := hf _ hA
  have mem : ∀ t : R, (t, f t) ∈ s ↔ ∃ I ∈ T, t ∈ I := by
    intro t
    have := Set.ext_iff.1 hTA (fun _ => t)
    simpa using this
  obtain ⟨ε, hε, h | h⟩ := union_germ T hT
  · exact Or.inl ⟨ε, hε, fun t ht hlt => (mem t).2 (h t ht hlt)⟩
  · refine Or.inr ⟨ε, hε, fun t ht hlt => ?_⟩
    show ¬ (t, f t) ∈ s
    intro hm
    obtain ⟨I, hI, htI⟩ := (mem t).1 hm
    exact h t ht hlt I hI htI
