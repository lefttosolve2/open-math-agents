import OMAStatements.S_mo_225675
import Mathlib.Data.Quot
import Mathlib.Data.Fintype.Fin

open OMA.S_mo_225675

namespace OMA.P_mo_225675

theorem leRefl (S : CuSystem) (x : S.Carrier) : CuntzLe S x x :=
  fun a ha => ⟨a, ha, S.iso_refl a⟩

theorem leTrans (S : CuSystem) {x y z : S.Carrier}
    (h : CuntzLe S x y) (k : CuntzLe S y z) : CuntzLe S x z := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := h a ha
  obtain ⟨c, hc, hbc⟩ := k b hb
  exact ⟨c, hc, S.iso_trans hab hbc⟩

theorem mono {A B : CuSystem} {F : A.Carrier → B.Carrier} (hf : IsCuMorphism A B F)
    {s t : A.Carrier} (hst : CuntzLe A s t) : CuntzLe B (F s) (F t) := by
  intro y hy
  obtain ⟨a, ha, hya⟩ := hf.wb_cofinal s y hy
  obtain ⟨b, hb, hab⟩ := hst a ha
  have hi := hf.map_iso hab
  have hw := hf.map_wb hb
  rcases hya with h | h
  · exact ⟨y, B.wb_trans (B.wb_iso_right h hi) hw, B.iso_refl y⟩
  · exact ⟨F b, hw, B.iso_trans h hi⟩

def liftMap {A B : CuSystem} {F : A.Carrier → B.Carrier} (hf : IsCuMorphism A B F) :
    Cu A → Cu B :=
  Quot.lift (fun x => cuMk B (F x))
    (fun _ _ h => Quot.sound ⟨mono hf h.1, mono hf h.2⟩)

theorem liftMono {A B : CuSystem} {F : A.Carrier → B.Carrier} (hf : IsCuMorphism A B F)
    (q r : Cu A) : CuLe A q r → CuLe B (liftMap hf q) (liftMap hf r) := by
  refine Quot.induction_on₂ q r ?_
  intro s t h
  exact mono hf h

theorem comp {A B C : CuSystem} {F : A.Carrier → B.Carrier} {G : B.Carrier → C.Carrier}
    (hf : IsCuMorphism A B F) (hg : IsCuMorphism B C G) :
    IsCuMorphism A C (fun x => G (F x)) := by
  refine ⟨fun h => hg.map_iso (hf.map_iso h), fun h => hg.map_wb (hf.map_wb h), ?_⟩
  intro s y hy
  obtain ⟨b, hb, hyb⟩ := hg.wb_cofinal (F s) y hy
  obtain ⟨a, ha, hba⟩ := hf.wb_cofinal s b hb
  refine ⟨a, ha, ?_⟩
  rcases hba with hba | hba
  · have h := hg.map_wb hba
    rcases hyb with k | k
    · exact Or.inl (C.wb_trans k h)
    · exact Or.inl (C.wb_iso_left (C.iso_symm k) h)
  · have h := hg.map_iso hba
    rcases hyb with k | k
    · exact Or.inl (C.wb_iso_right k h)
    · exact Or.inr (C.iso_trans k h)

abbrev wa (x y : Fin 3) := x.val = 0 ∧ (y.val = 1 ∨ y.val = 2)
abbrev wb (x y : Fin 4) := (x.val = 0 ∧ (y.val = 1 ∨ y.val = 2)) ∨ (x.val = 3 ∧ y.val = 1)

theorem not10 : ¬ CuntzLe cuSysA (⟨1, by decide⟩) (⟨0, by decide⟩) := by
  change ¬ (∀ a : Fin 3, wa a 1 → ∃ b : Fin 3, wa b 0 ∧ a = b)
  decide

theorem not12B : ¬ CuntzLe cuSysB (incBad ⟨1, by decide⟩) (incBad ⟨2, by decide⟩) := by
  change ¬ (∀ a : Fin 4, wb a (incBad 1) → ∃ b : Fin 4, wb b (incBad 2) ∧ a = b)
  decide

theorem swapM : IsCuMorphism cuSysA cuSysA swap12 := by
  constructor
  · intro x y h
    exact congrArg swap12 h
  · change ∀ x y : Fin 3, wa x y → wa (swap12 x) (swap12 y)
    decide
  · change ∀ s y : Fin 3, wa y (swap12 s) →
      ∃ a : Fin 3, wa a s ∧ (wa y (swap12 a) ∨ y = swap12 a)
    decide

end OMA.P_mo_225675

open OMA.P_mo_225675

theorem OMA.solution : type_of% @OMA.S_mo_225675.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S
    refine ⟨leRefl S, fun h k => leTrans S h k, ?_, ?_, ?_⟩
    · intro q
      refine Quot.induction_on q ?_
      exact leRefl S
    · intro q r t
      refine Quot.induction_on₃ q r t ?_
      intro a b c h k
      exact leTrans S h k
    · intro q r
      refine Quot.induction_on₂ q r ?_
      intro a b h k
      exact Quot.sound ⟨h, k⟩
  · intro A B C F G hf hg
    refine ⟨comp hf hg, liftMap hf, liftMap hg, fun q => liftMap hg (liftMap hf q), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s
      rfl
    · intro q r
      exact liftMono hf q r
    · intro s
      rfl
    · intro q r
      exact liftMono hg q r
    · intro s
      rfl
    · intro q
      rfl
  · refine ⟨?_, ?_, swapM, ?_, ?_, ?_, ?_, not12B, ?_⟩
    · intro h
      apply not10
      change CuLe cuSysA (cuMk cuSysA ⟨1, by decide⟩) (cuMk cuSysA ⟨0, by decide⟩)
      rw [h]
      exact leRefl cuSysA _
    · decide
    · intro x y h
      exact congrArg incBad h
    · change ∀ x y : Fin 3, wa x y → wb (incBad x) (incBad y)
      decide
    · intro h
      apply not12B
      apply mono h
      change ∀ a : Fin 3, wa a 1 → ∃ b : Fin 3, wa b 2 ∧ a = b
      decide
    · change (∀ a : Fin 3, wa a 1 → ∃ b : Fin 3, wa b 2 ∧ a = b) ∧
        (∀ a : Fin 3, wa a 2 → ∃ b : Fin 3, wa b 1 ∧ a = b)
      decide
    · intro h
      exact not12B h.1
