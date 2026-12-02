import OMAStatements.S_mo_168967
import Mathlib

/-- The three-element monoid `{0 < 1 < 2}` under `min`, with identity `2`. -/
def M3aux : Type := Fin 3
/-- The two-element monoid `{0 < 1}` under `min`, with identity `1`. -/
def M2aux : Type := Fin 2

instance : DecidableEq M3aux := inferInstanceAs (DecidableEq (Fin 3))
instance : Fintype M3aux := inferInstanceAs (Fintype (Fin 3))
instance : DecidableEq M2aux := inferInstanceAs (DecidableEq (Fin 2))
instance : Fintype M2aux := inferInstanceAs (Fintype (Fin 2))

def toF3aux : M3aux → Fin 3 := id
def ofF3aux : Fin 3 → M3aux := id
def toF2aux : M2aux → Fin 2 := id
def ofF2aux : Fin 2 → M2aux := id

instance : Monoid M3aux where
  mul a b := @min (Fin 3) _ a b
  one := (2 : Fin 3)
  mul_assoc := by decide +kernel
  one_mul := by decide +kernel
  mul_one := by decide +kernel

instance : Monoid M2aux where
  mul a b := @min (Fin 2) _ a b
  one := (1 : Fin 2)
  mul_assoc := by decide +kernel
  one_mul := by decide +kernel
  mul_one := by decide +kernel

def pAux : M3aux →* M2aux where
  toFun x := if toF3aux x = 2 then ofF2aux 1 else ofF2aux 0
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

def sAux : M2aux →* M3aux where
  toFun x := if toF2aux x = 1 then ofF3aux 2 else ofF3aux 0
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168967.main) := by
  intro h
  have hps : pAux.comp sAux = MonoidHom.id M2aux := by
    ext x; revert x; decide +kernel
  obtain ⟨e⟩ := h M3aux M2aux pAux sAux hps
  have hk : ∀ x : M3aux, pAux x = 1 → x = 1 := by decide +kernel
  have hker : Nat.card (MonoidHom.mker pAux) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨⟨1, one_mem _⟩⟩⟩
    apply Subtype.ext
    rw [hk a.1 a.2, hk b.1 b.2]
  have h1 := Nat.card_congr e
  rw [Nat.card_prod, hker, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
  revert h1
  decide +kernel
