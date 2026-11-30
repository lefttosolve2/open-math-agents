import OMAStatements.S_mo_451943
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Set.Finite.Basic

-- Problem: the monochromatic principle under choice (MathOverflow 451943)
-- Proof: pick a representative of each class of sets modulo finite symmetric difference, and let
-- S be the members B of [A]^A whose symmetric difference with the representative of B has even
-- size. B and B \ {x} have the same representative and parities of different sizes, so exactly
-- one of them lies in S; both are subsets of B in [A]^A.

namespace OMA.P451943

open OMA.S_mo_451943

/-- Sets are almost equal when their symmetric difference is finite. -/
def almost (α : Type) : Setoid (Set α) where
  r X Y := (symmDiff X Y).Finite
  iseqv :=
    { refl := fun X => by simp
      symm := fun h => by rwa [symmDiff_comm]
      trans := fun h1 h2 => (h1.union h2).subset (symmDiff_triangle _ _ _) }

/-- A chosen representative of the almost-equality class of `X`. -/
noncomputable def rep {α : Type} (X : Set α) : Set α :=
  (Quotient.mk (almost α) X).out

theorem rep_rel {α : Type} (X : Set α) : (symmDiff X (rep X)).Finite := by
  have h : (almost α).r (rep X) X := Quotient.mk_out (s := almost α) X
  have h' : (symmDiff (rep X) X).Finite := h
  rwa [symmDiff_comm] at h'

theorem rep_eq {α : Type} {X Y : Set α} (h : (symmDiff X Y).Finite) : rep X = rep Y := by
  unfold rep
  rw [Quotient.sound (s := almost α) h]

theorem parity {α : Type} (D : Set α) (hD : D.Finite) (x : α) :
    (Even D.ncard ↔ ¬ Even (symmDiff D {x}).ncard) := by
  by_cases hx : x ∈ D
  · have e : symmDiff D {x} = D \ {x} := by
      ext y
      by_cases hy : y = x
      · subst hy; simp [Set.mem_symmDiff, hx]
      · simp [Set.mem_symmDiff, hy]
    rw [e, ← Set.ncard_sdiff_singleton_add_one hx hD, Nat.even_add_one]
  · have e : symmDiff D {x} = insert x D := by
      ext y
      by_cases hy : y = x
      · subst hy; simp [Set.mem_symmDiff, hx]
      · simp [Set.mem_symmDiff, hy]
    rw [e, Set.ncard_insert_of_notMem hx hD, Nat.even_add_one, not_not]

end OMA.P451943

open OMA.S_mo_451943 OMA.P451943 in
theorem OMA.solution : type_of% @OMA.S_mo_451943.main := by
  intro α A hA
  refine ⟨{B | B ∈ Big A ∧ Even (symmDiff B (rep B)).ncard}, fun B hB => hB.1, ?_⟩
  intro B hB hmono
  obtain ⟨hBA, ⟨e⟩⟩ := hB
  have hBi : B.Infinite :=
    Set.infinite_coe_iff.mp ((Equiv.infinite_iff e).mpr (Set.infinite_coe_iff.mpr hA))
  obtain ⟨x, hx⟩ := hBi.nonempty
  have hB'big : B \ {x} ∈ Big A := by
    refine ⟨fun y hy => hBA hy.1, ?_⟩
    have h1 := Cardinal.mk_sdiff_add_mk (S := B) (T := {x}) (by simpa using hx)
    rw [Cardinal.mk_singleton] at h1
    have hinf : (B \ {x}).Infinite := hBi.sdiff (Set.finite_singleton x)
    have h2 : Cardinal.aleph0 ≤ Cardinal.mk (B \ {x} : Set α) :=
      Cardinal.infinite_iff.mp hinf.to_subtype
    rw [Cardinal.add_one_eq h2] at h1
    exact Cardinal.eq.1 (h1.trans (Cardinal.eq.2 ⟨e⟩))
  have hBbig : B ∈ Big A := ⟨hBA, ⟨e⟩⟩
  have hsd : symmDiff B (B \ {x}) = {x} := by
    ext y
    by_cases hy : y = x
    · subst hy; simp [Set.mem_symmDiff, hx]
    · simp [Set.mem_symmDiff, hy]
  have hrep : rep (B \ {x}) = rep B :=
    (rep_eq (by rw [hsd]; exact Set.finite_singleton x)).symm
  have hD' : symmDiff (B \ {x}) (rep B) = symmDiff (symmDiff B (rep B)) {x} := by
    have : B \ {x} = symmDiff B {x} := by
      ext y
      by_cases hy : y = x
      · subst hy; simp [Set.mem_symmDiff, hx]
      · simp [Set.mem_symmDiff, hy]
    rw [this, symmDiff_right_comm]
  have key : (B ∈ {B | B ∈ Big A ∧ Even (symmDiff B (rep B)).ncard} ↔
      ¬ (B \ {x}) ∈ {B | B ∈ Big A ∧ Even (symmDiff B (rep B)).ncard}) := by
    simp only [Set.mem_ofPred_eq, hBbig, hB'big, true_and, hrep, hD']
    exact parity _ (rep_rel B) x
  rcases hmono with h | h
  · by_cases hBS : B ∈ {B | B ∈ Big A ∧ Even (symmDiff B (rep B)).ncard}
    · exact h B subset_rfl hBS
    · exact h (B \ {x}) Set.sdiff_subset (by by_contra hc; exact hBS (key.2 hc))
  · exact (key.1 (h B subset_rfl hBbig)) (h (B \ {x}) Set.sdiff_subset hB'big)
