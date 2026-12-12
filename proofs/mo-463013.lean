import OMAStatements.S_mo_463013
import Mathlib
open Cardinal Set OMA.S_mo_463013
universe u
private structure Node (I : Type u) [LinearOrder I] where
  lev : I
  vals : Set (Iio lev)
variable {I : Type u} [LinearOrder I]
private def cut (s : Set I) (i : I) : Node I := ⟨i, Subtype.val ⁻¹' s⟩
private def extS (x : Node I) : Set I := Subtype.val '' x.vals
private theorem recover (x : Node I) : cut (extS x) x.lev = x := by
  cases x
  simp [cut, extS, Set.preimage_image_eq _ Subtype.val_injective]
private instance : PartialOrder (Node I) where
  le x y := x.lev ≤ y.lev ∧ ∀ a < x.lev, a ∈ extS x ↔ a ∈ extS y
  le_refl _ := ⟨le_rfl, fun _ _ => Iff.rfl⟩
  le_trans x y z h k := ⟨h.1.trans k.1, fun a ha => (h.2 a ha).trans (k.2 a (ha.trans_le h.1))⟩
  le_antisymm x y h k := by
    cases x with | mk i s =>
      cases y with | mk j t =>
        obtain rfl : i = j := le_antisymm h.1 k.1
        congr 1
        ext a
        have hh := h.2 a.val a.property
        simp [extS] at hh
        exact hh a.property
private theorem memcut (s : Set I) {a i : I} (h : a < i) : a ∈ extS (cut s i) ↔ a ∈ s := by
  change (∃ x : Iio i, x.val ∈ s ∧ x.val = a) ↔ _
  exact ⟨fun ⟨x,hx,e⟩ => e ▸ hx, fun ha => ⟨⟨a,h⟩,ha,rfl⟩⟩
private theorem monoCut (s : Set I) : Monotone (cut s) := fun i j h => ⟨h,fun a ha => (memcut s ha).trans (memcut s (ha.trans_le h)).symm⟩
private theorem same {x y : Node I} (h : x ≤ y) (e : x.lev = y.lev) : x = y := le_antisymm h ⟨e.ge,fun a ha => (h.2 a (e.symm ▸ ha)).symm⟩
private theorem strictLev {x y : Node I} (h : x < y) : x.lev < y.lev := lt_of_le_of_ne h.le.1 (h.ne ∘ same h.le)
private theorem below {x y : Node I} (h : x ≤ y) : x = cut (extS y) x.lev := same ⟨le_rfl,fun a ha => (h.2 a ha).trans (memcut _ ha).symm⟩ rfl
private def grading (I : Type u) [LinearOrder I] : Graded I (Node I) where
  level := Node.lev
  onto i := ⟨cut ∅ i,rfl⟩
  strict _ _ := strictLev
  ancestor x i hi := by
    refine ⟨cut (extS x) i, ⟨lt_of_le_of_ne ?_ (fun e => hi.ne (congrArg Node.lev e)),rfl⟩,?_⟩
    · simpa only [recover] using monoCut (extS x) hi.le
    · rintro y ⟨hy,rfl⟩
      exact below hy.le
  comparable x y z hx hy := by
    rw [below hx.le, below hy.le]
    exact (le_total x.lev y.lev).imp (fun h => monoCut _ h) (fun h => monoCut _ h)
private theorem maximal (s : Set I) : IsMaxChain (· ≤ ·) (range (cut s)) := by
  constructor
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact (le_total i j).imp (fun h => monoCut s h) (fun h => monoCut s h)
  · intro t ht h
    apply Subset.antisymm h
    intro x hx
    refine ⟨x.lev, ?_⟩
    by_contra e
    exact (ht hx (h (mem_range_self x.lev)) (Ne.symm e)).elim
      (fun k => e (same k rfl).symm) (fun k => e (same k rfl))
private def fiber (i : I) : {x : Node I // (grading I).level x = i} ≃ Set (Iio i) where
  toFun := fun ⟨x,h⟩ => (show x.lev = i from h) ▸ x.vals
  invFun := fun s => ⟨⟨i,s⟩,rfl⟩
  left_inv := by rintro ⟨⟨j,s⟩,h⟩; change j = i at h; subst j; rfl
  right_inv := fun _ => rfl
private theorem many (hg : ∀ a : I, ∃ i, a < i) : #(Set I) ≤ #({t : Set (Node I) // IsMaxChain (· ≤ ·) t}) := by
  apply Cardinal.mk_le_of_injective (f := fun s => ⟨range (cut s), maximal s⟩)
  intro s t h
  ext a
  obtain ⟨i,hi⟩ := hg a
  have eq : range (cut s) = range (cut t) := congrArg Subtype.val h
  have hm : cut s i ∈ range (cut t) := eq ▸ mem_range_self i
  obtain ⟨j,hj⟩ := hm
  obtain rfl : j = i := congrArg Node.lev hj
  rw [← memcut s hi, ← memcut t hi, hj]
theorem OMA.solution : type_of% @OMA.S_mo_463013.main := by
  intro κ l hk _ _ hp hb
  let I := κ.ord.ToType
  refine ⟨Node I, inferInstance, grading I, ?_, ?_⟩
  · intro i
    rw [Cardinal.mk_congr (fiber i), Cardinal.mk_set]
    apply hb
    have h := Cardinal.lt_ord.mp (Ordinal.typein_lt_self i)
    rw [Ordinal.card_typein] at h
    exact h
  · apply Order.succ_le_of_lt
    apply hp.trans_le
    have hg (a : I) : ∃ i, a < i := by
      let b := Ordinal.ToType.mk.symm a
      let c : Iio κ.ord := ⟨Order.succ b.val, (Cardinal.isSuccLimit_ord hk).succ_lt (show b.val < _ from b.property)⟩
      refine ⟨Ordinal.ToType.mk c, ?_⟩
      simpa [b] using Ordinal.ToType.mk.strictMono (show b < c from Order.lt_succ b.val)
    simpa [Cardinal.mk_set,I] using many hg
