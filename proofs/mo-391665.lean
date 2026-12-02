import OMAStatements.S_mo_391665

namespace OMA.Caps391665

open OMA.S_mo_391665

private abbrev Triple (F : Type*) := Fin 3 ↪ Point F

private theorem twist_twist {F : Type*} (p : Fin 3 → Point F) :
    twist (twist p) = p := by
  funext i d
  by_cases h : d = 0 <;> simp [twist, h]

private theorem collinear_perm {F : Type*} [Field F] (p : Fin 3 → Point F)
    (σ : Equiv.Perm (Fin 3)) : collinear (p ∘ σ) ↔ collinear p := by
  constructor
  · rintro ⟨a, v, h⟩
    exact ⟨a, v, fun i => by simpa using h (σ.symm i)⟩
  · rintro ⟨a, v, h⟩
    exact ⟨a, v, fun i => h (σ i)⟩

private theorem twist_injective_of_collinear {F : Type*} [Field F] (p : Triple F)
    (hp : collinear p) : Function.Injective (twist p) := by
  obtain ⟨a, v, h⟩ := hp
  choose t ht using h
  intro i j hij
  by_contra hne
  have htne : t i ≠ t j := by
    intro h
    apply hne
    apply p.injective
    funext d
    rw [ht i d, ht j d, h]
  have hv (d : Fin 3) (hd : d ≠ 0) : v d = 0 := by
    have he : p i d = p j d := by
      simpa [twist, hd] using congrFun hij d
    rw [ht i d, ht j d] at he
    by_contra hvd
    exact htne (mul_right_cancel₀ hvd (add_left_cancel he))
  apply hne
  apply (Equiv.swap (1 : Fin 3) 2).injective
  apply p.injective
  funext d
  by_cases hd : d = 0
  · simpa [twist, hd] using congrFun hij d
  · rw [ht, ht]
    simp [hv d hd]

private def twistedBad {F : Type*} [Field F] (p : Triple F) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), collinear (twist (p ∘ σ))

private def badInjection {F : Type*} [Field F]
    (p : {p : Triple F // collinear p}) : {p : Triple F // twistedBad p} :=
  ⟨⟨twist p.val, twist_injective_of_collinear p.val p.property⟩,
    ⟨Equiv.refl _, by
      change collinear (twist (twist p.val))
      rw [twist_twist]
      exact p.property⟩⟩

private theorem badInjection_injective {F : Type*} [Field F] :
    Function.Injective (badInjection (F := F)) := by
  intro p q h
  apply Subtype.ext
  apply Function.Embedding.coe_injective
  exact Function.LeftInverse.injective twist_twist
    (congrArg (fun r : {r : Triple F // twistedBad r} => (r.val : Fin 3 → Point F)) h)

private noncomputable def support {F : Type*} (p : Triple F) : Finset (Point F) := by
  classical
  exact Finset.univ.image p

private theorem mem_support {F : Type*} (p : Triple F) (x : Point F) :
    x ∈ support p ↔ ∃ i, p i = x := by
  classical
  simp [support]

private theorem support_card {F : Type*} (p : Triple F) : (support p).card = 3 := by
  classical
  rw [support, Finset.card_image_of_injective _ p.injective, Finset.card_univ, Fintype.card_fin]

private theorem reorder {F : Type*} (p q : Triple F) (h : ∀ i, q i ∈ support p) :
    ∃ σ : Equiv.Perm (Fin 3), (q : Fin 3 → Point F) = p ∘ σ := by
  classical
  choose f hf using fun i => (mem_support p (q i)).1 (h i)
  have hi : Function.Injective f := by
    intro i j hEq
    apply q.injective
    rw [← hf i, ← hf j, hEq]
  let σ := Equiv.ofBijective f ⟨hi, Finite.injective_iff_surjective.1 hi⟩
  exact ⟨σ, funext fun i => (hf i).symm⟩

private theorem cap_support {F : Type*} [Field F] (p : Triple F) :
    cap (support p) ↔ ¬ collinear p := by
  constructor
  · intro h
    exact h p (fun i => (mem_support p (p i)).2 ⟨i, rfl⟩)
  · intro h q hq hCol
    obtain ⟨σ, hσ⟩ := reorder p q hq
    exact h ((collinear_perm p σ).1 (hσ ▸ hCol))

private theorem twisted_support {F : Type*} [Field F] (p : Triple F) :
    twistedCap (support p) ↔ ¬ twistedBad p := by
  constructor
  · rintro h ⟨σ, hσ⟩
    let q : Triple F := ⟨p ∘ σ, p.injective.comp σ.injective⟩
    apply h q (fun i => (mem_support p (q i)).2 ⟨σ i, rfl⟩)
    exact hσ
  · intro h q hq hCol
    obtain ⟨σ, hσ⟩ := reorder p q hq
    exact h ⟨σ, hσ ▸ hCol⟩

private def spread {F : Type*} {A : Finset (Point F)} (e : Fin 3 ≃ A) : Triple F :=
  ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩

private theorem spread_support {F : Type*} {A : Finset (Point F)} (e : Fin 3 ≃ A) :
    support (spread e) = A := by
  ext x
  rw [mem_support]
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).property
  · intro hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩

private noncomputable def orderedEquiv {F : Type*} (P : Finset (Point F) → Prop) :
    (Σ A : {A : Finset (Point F) // P A ∧ A.card = 3}, Fin 3 ≃ A.val) ≃
      {p : Triple F // P (support p)} := by
  classical
  let forget (s : Σ A : {A : Finset (Point F) // P A ∧ A.card = 3}, Fin 3 ≃ A.val) :
      {p : Triple F // P (support p)} :=
    ⟨spread s.2, (spread_support s.2).symm ▸ s.1.property.1⟩
  refine Equiv.ofBijective forget ⟨?_, ?_⟩
  · rintro ⟨⟨A, hA⟩, e⟩ ⟨⟨B, hB⟩, f⟩ h
    have he : spread e = spread f := congrArg Subtype.val h
    have hAB : A = B := calc
      A = support (spread e) := (spread_support e).symm
      _ = support (spread f) := congrArg support he
      _ = B := spread_support f
    subst B
    congr 1
    apply Equiv.ext
    intro i
    exact Subtype.ext (congrArg (fun g : Triple F => g i) he)
  · intro p
    let A := support p.val
    have hi (i : Fin 3) : p.val i ∈ A := (mem_support p.val (p.val i)).2 ⟨i, rfl⟩
    let enumerate (i : Fin 3) : A := ⟨p.val i, hi i⟩
    have hb : Function.Bijective enumerate := by
      constructor
      · intro i j h
        exact p.val.injective (congrArg Subtype.val h)
      · intro x
        obtain ⟨i, hi⟩ := (mem_support p.val x.val).1 x.property
        exact ⟨i, Subtype.ext hi⟩
    refine ⟨⟨⟨A, p.property, support_card p.val⟩, Equiv.ofBijective enumerate hb⟩, ?_⟩
    apply Subtype.ext
    ext i
    rfl

private noncomputable def liftBijection {F : Type*} {P Q : Finset (Point F) → Prop}
    (e : {A // P A} ≃ {A // Q A}) (h : ∀ A, (e A).val.card = A.val.card) :
      {p : Triple F // P (support p)} ≃ {p : Triple F // Q (support p)} := by
  classical
  let refineP := Equiv.subtypeSubtypeEquivSubtypeInter (p := P) (q := fun A => A.card = 3)
  let refineQ := Equiv.subtypeSubtypeEquivSubtypeInter (p := Q) (q := fun A => A.card = 3)
  let e3 : {A : Finset (Point F) // P A ∧ A.card = 3} ≃
      {A : Finset (Point F) // Q A ∧ A.card = 3} :=
    refineP.symm.trans ((e.subtypeEquiv (fun A => by simp only [h])).trans refineQ)
  let onOrderings (A : {A : Finset (Point F) // P A ∧ A.card = 3}) :
      (Fin 3 ≃ A.val) ≃ (Fin 3 ≃ (e3 A).val) :=
    Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq (by
      simp only [Fintype.card_coe, A.property.2, (e3 A).property.2]))
  exact (orderedEquiv P).symm.trans ((Equiv.sigmaCongr e3 onOrderings).trans (orderedEquiv Q))

private theorem collinear_area {F : Type*} [Field F] {p : Fin 3 → Point F}
    (h : collinear p) :
    (p 1 0 - p 0 0) * (p 2 1 - p 0 1) = (p 2 0 - p 0 0) * (p 1 1 - p 0 1) := by
  obtain ⟨a, v, ht⟩ := h
  choose t ht using ht
  simp only [ht]
  ring

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def examplePoints : Fin 3 → Point (ZMod 5) :=
  ![![1, 0, 0], ![0, 1, 0], ![2, 2, 0]]

private def exampleTriple : Triple (ZMod 5) :=
  ⟨examplePoints, by decide⟩

private theorem example_bad : twistedBad exampleTriple := by
  refine ⟨Equiv.swap 0 2, ![0, 0, 0], ![1, 1, 0], ?_⟩
  intro i
  refine ⟨(![2, 1, 0] : Fin 3 → ZMod 5) i, ?_⟩
  fin_cases i <;> intro d <;> fin_cases d <;> decide

private theorem example_no_preimage :
    (⟨exampleTriple, example_bad⟩ : {p : Triple (ZMod 5) // twistedBad p}) ∉
      Set.range (badInjection (F := ZMod 5)) := by
  rintro ⟨q, hq⟩
  have hfun := congrArg (fun r : {r : Triple (ZMod 5) // twistedBad r} =>
    (r.val : Fin 3 → Point (ZMod 5))) hq
  have hEq : (q.val : Fin 3 → Point (ZMod 5)) = twist exampleTriple := by
    change twist q.val = exampleTriple at hfun
    rw [← hfun, twist_twist]
  have hArea := collinear_area (hEq ▸ q.property)
  have hNe :
      (twist exampleTriple 1 0 - twist exampleTriple 0 0) *
          (twist exampleTriple 2 1 - twist exampleTriple 0 1) ≠
      (twist exampleTriple 2 0 - twist exampleTriple 0 0) *
          (twist exampleTriple 1 1 - twist exampleTriple 0 1) := by decide
  exact hNe hArea

end OMA.Caps391665

open OMA.S_mo_391665 OMA.Caps391665

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391665.main) := by
  classical
  intro h
  obtain ⟨e, he⟩ := h (ZMod 5) (by rw [ZMod.card]; exact ⟨2, rfl⟩)
  let lifted := liftBijection e he
  let good := (Equiv.subtypeEquivRight (fun p => cap_support p)).symm.trans
    (lifted.trans (Equiv.subtypeEquivRight (fun p => twisted_support p)))
  have hLt := Fintype.card_lt_of_injective_of_notMem (badInjection (F := ZMod 5))
    badInjection_injective example_no_preimage
  have hEq := Fintype.card_congr good
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl] at hEq
  have hBound := Fintype.card_subtype_le (twistedBad (F := ZMod 5))
  omega
