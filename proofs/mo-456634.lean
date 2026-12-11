import OMAStatements.S_mo_456634
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin

-- The incumbent proof uses n = 2 and maps into ZMod 3. Here the universal
-- property of a presentation lets us count both sets of maps directly.
open OMA.S_mo_456634 MvPolynomial

private abbrev Z3 := ZMod 3
private abbrev ev {ι : Type} (v : ι → Z3) := eval₂Hom (Int.castRingHom Z3) v

private noncomputable def solutions {ι : Type} (S : Set (MvPolynomial ι ℤ))
    (P : (ι → Z3) → Prop) (h : ∀ v, P v ↔ ∀ s ∈ S, ev v s = 0) :
    ((MvPolynomial ι ℤ ⧸ Ideal.span S) →+* Z3) ≃ {v // P v} where
  toFun f := ⟨_, (h ((f.comp (Ideal.Quotient.mk _)) ∘ X)).2 (by
    intro s hs
    change eval₂ _ _ s = 0
    rw [eval₂Hom_X]
    change f (Ideal.Quotient.mk _ s) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hs), map_zero])⟩
  invFun v := Ideal.Quotient.lift _ (ev v.1) fun _ hp =>
    (show Ideal.span S ≤ RingHom.ker (ev v.1) from
      Ideal.span_le.2 fun s hs => (h v.1).1 v.2 s hs) hp
  left_inv f := by
    apply RingHom.ext
    intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    change eval₂ _ _ p = _
    exact eval₂Hom_X _ _ _
  right_inv v := by
    apply Subtype.ext
    funext i
    change ev v.1 (X i) = v.1 i
    simp [ev]

private def invPairs {ι : Type} (v : ι × Bool → Z3) :=
  ∀ i, v (i,false) * v (i,true) = 1
private def A (v : Fin 2 × Bool → Z3) :=
  (1 - v (0,false)) * (1 - v (1,false)) = 0 ∧ invPairs v
private def B (v : Option (Fin 2) × Bool → Z3) :=
  1 - v (some 0,false) * v (some 1,false) = 0 ∧
    (1 - v (some 0,false) * v (none,false)) * (1 - v (some 1,false) * v (none,false)) = 0 ∧ invPairs v

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456634.main) := by
  intro h
  obtain ⟨e⟩ := h 2 (by decide)
  let a : (FirstRing 2 →+* Z3) ≃ {v // A v} := solutions _ A (by
    intro v
    simp only [Set.forall_mem_insert, Set.forall_mem_range]
    simp [A, invPairs, ev, Fin.prod_univ_two, sub_eq_zero])
  let b : (SecondRing 2 →+* Z3) ≃ {v // B v} := solutions _ B (by
    intro v
    simp only [Set.forall_mem_insert, Set.forall_mem_range]
    simp [B, invPairs, ev, Fin.prod_univ_two, sub_eq_zero])
  let maps : (FirstRing 2 →+* Z3) ≃ (SecondRing 2 →+* Z3) :=
    ⟨fun f => f.comp e.symm.toRingHom, fun f => f.comp e.toRingHom,
     fun f => RingHom.ext (by intro x; simp), fun f => RingHom.ext (by intro x; simp)⟩
  have he := Nat.card_congr ((a.symm.trans maps).trans b)
  let : DecidablePred A := fun _ => by unfold A invPairs; infer_instance
  let : DecidablePred B := fun _ => by unfold B invPairs; infer_instance
  have hA : Fintype.card {v // A v} = 3 := by decide +kernel
  have hB : Fintype.card {v // B v} = 2 := by decide +kernel
  simp [Nat.card_eq_fintype_card, hA, hB] at he
