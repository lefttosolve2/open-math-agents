import OMAStatements.S_mo_44431
import Mathlib.Data.Fintype.BigOperators

open OMA.S_mo_44431

namespace OMA.P_mo_44431

lemma wires {n m : Nat} (e : RevCirc n m) : n = m := by
  have h := Fintype.card_congr e
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fin] at h
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) h

@[simp] lemma splitL {n m : Nat} (x : Fin n → Bool) (y : Fin m → Bool) :
    bitSplitLeft (bitAppend x y) = x :=
  congrArg Prod.fst ((bitSplitEquiv n m).right_inv (x,y))

@[simp] lemma splitR {n m : Nat} (x : Fin n → Bool) (y : Fin m → Bool) :
    bitSplitRight (bitAppend x y) = y :=
  congrArg Prod.snd ((bitSplitEquiv n m).right_inv (x,y))

lemma appendSplit {n m : Nat} (u : Fin (n+m) → Bool) :
    bitAppend (bitSplitLeft u) (bitSplitRight u) = u :=
  (bitSplitEquiv n m).left_inv u

lemma consExt {n m : Nat} {f g : ConsCirc n m}
    (h : ∀ x, f.equiv x = g.equiv x) : f = g := by
  have he := Equiv.ext h
  cases f
  cases g
  cases he
  rfl

lemma unitary {n m : Nat} (e : RevCirc n m) :
    relComp (embedRev e) (relDag (embedRev e)) = relId m ∧
    relComp (relDag (embedRev e)) (embedRev e) = relId n := by
  constructor
  · funext x z
    apply propext
    change (∃ y, e y = x ∧ e y = z) ↔ x = z
    constructor
    · rintro ⟨y,h1,h2⟩
      exact h1.symm.trans h2
    · rintro rfl
      exact ⟨e.symm x,e.apply_symm_apply x,e.apply_symm_apply x⟩
  · funext x z
    apply propext
    change (∃ y, e x = y ∧ e z = y) ↔ x = z
    constructor
    · rintro ⟨y,h1,h2⟩
      exact e.injective (h1.trans h2.symm)
    · rintro rfl
      exact ⟨e x,rfl,rfl⟩

lemma fredkinInv : ∀ (v : Fin 3 → Bool) (i : Fin 3),
    fredkinFun (fredkinFun v) i = v i := by decide +kernel

lemma fredkinWeight : ∀ v : Fin 3 → Bool,
    bitWeight (fredkinFun v) = bitWeight v := by decide +kernel

lemma fredkinNonPerm : ∀ j : Fin 3, ∃ v : Fin 3 → Bool,
    fredkinFun v 1 ≠ v j := by decide +kernel

def gate : ConsCirc 3 3 where
  equiv := {
    toFun := fredkinFun
    invFun := fredkinFun
    left_inv := fun v => funext (fredkinInv v)
    right_inv := fun v => funext (fredkinInv v) }
  preserves_weight := fredkinWeight

end OMA.P_mo_44431

open OMA.P_mo_44431

theorem OMA.solution : type_of% @OMA.S_mo_44431.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro n m ⟨f⟩
    exact wires f.equiv
  · rintro ⟨f⟩
    have h := wires f.equiv
    omega
  · rintro ⟨f⟩
    have h := wires f.equiv
    omega
  · intro n
    rfl
  · intro n m k g f
    funext x z
    apply propext
    change (g.equiv (f.equiv x) = z) ↔ (∃ y, f.equiv x = y ∧ g.equiv y = z)
    constructor
    · intro h
      exact ⟨f.equiv x,rfl,h⟩
    · rintro ⟨y,rfl,h⟩
      exact h
  · intro n₁ m₁ n₂ m₂ f g
    funext u v
    apply propext
    change bitAppend (f.equiv (bitSplitLeft u)) (g.equiv (bitSplitRight u)) = v ↔
      f.equiv (bitSplitLeft u) = bitSplitLeft v ∧ g.equiv (bitSplitRight u) = bitSplitRight v
    constructor
    · rintro rfl
      simp
    · rintro ⟨h1,h2⟩
      rw [h1,h2,appendSplit]
  · intro n m f
    funext y x
    apply propext
    change f.equiv.symm y = x ↔ f.equiv x = y
    constructor
    · intro h
      rw [← h, f.equiv.apply_symm_apply]
    · intro h
      rw [← h, f.equiv.symm_apply_apply]
  · intro n m f g h
    apply consExt
    intro x
    have h1 : embedCons f x (f.equiv x) := rfl
    rw [h] at h1
    exact h1.symm
  · intro n m f
    exact unitary f.equiv
  · intro n x y
    simp only [relId,mllUnit,mllCounit,splitL,splitR]
    constructor
    · rintro ⟨a,b,c,⟨h1,h2⟩,⟨h3,h4⟩⟩
      exact h1.trans (h3.trans (h2.trans h4))
    · rintro rfl
      exact ⟨x,x,x,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  · refine ⟨gate,fun _ => rfl, ?_, ?_, ?_⟩
    · apply consExt
      intro v
      rfl
    · apply consExt
      intro v
      exact funext (fredkinInv v)
    · rintro ⟨σ,hσ⟩
      obtain ⟨v,hv⟩ := fredkinNonPerm (σ 1)
      exact hv (hσ v 1)
  · refine ⟨⟨(unitary notGate).1, ?_⟩, ?_⟩
    · intro h
      have hh := h (fun _ => false)
      change 1 = 0 at hh
      omega
    · rintro ⟨e⟩
      have h := wires e
      omega
