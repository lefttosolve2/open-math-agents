import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the Mordell-Weil finite generation theorem for elliptic curves over number fields `K`
into its two classical components:
- `H1`: Weak Mordell-Weil theorem (existence of a finite set `S` of coset representatives
  modulo `2 • E(K)`).
- `H2`: Infinite descent height bound (existence of a natural-valued height `ht : E(K) → ℕ`
  and a finite base set `B` such that halving modulo `S` strictly decreases `ht` outside `B`).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H1_R1

/-- Weak Mordell-Weil theorem over number fields: for every elliptic curve `E / K`, there is a
finite set `S` of `K`-rational points representing all cosets modulo `2 • E(K)`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ S : Finset E.«Point», ∀ P : E.«Point», ∃ Q ∈ S, ∃ R : E.«Point», P = Q + (2 : ℕ) • R

/-- Infinite descent height bound over number fields: for every elliptic curve `E / K` and finite
set `S` of `K`-rational points, there exist a height function `ht : E(K) → ℕ` and a finite base
set `B` such that every `P ∉ B` written as `P = Q + 2 • R` with `Q ∈ S` satisfies `ht R < ht P`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (S : Finset E.«Point»),
    ∃ (ht : E.«Point» → ℕ) (B : Finset E.«Point»),
      ∀ P : E.«Point», P ∉ B → ∀ Q ∈ S, ∀ R : E.«Point», P = Q + (2 : ℕ) • R → ht R < ht P

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1.H1 := by
  classical
  intro h1 h2 K _ _ _ E _
  obtain ⟨S, hS⟩ := h1 K E
  obtain ⟨ht, B, hB⟩ := h2 K E S
  let G : Submodule ℤ E.«Point» := Submodule.span ℤ ((S ∪ B : Finset E.«Point») : Set E.«Point»)
  have hmem : ∀ n : ℕ, ∀ P : E.«Point», ht P = n → P ∈ G := by
    intro n
    refine Nat.strongRecOn n (fun n ih => ?_)
    intro P hPn
    by_cases hPB : P ∈ B
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right S hPB))
    · obtain ⟨Q, hQ, R, hP⟩ := hS P
      have hlt : ht R < n := by
        rw [← hPn]
        exact hB P hPB Q hQ R hP
      have hR : R ∈ G := ih (ht R) hlt R rfl
      have hQmem : Q ∈ G :=
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left B hQ))
      have h2R : (2 : ℕ) • R ∈ G := by
        rw [two_nsmul]
        exact G.add_mem hR hR
      rw [hP]
      exact G.add_mem hQmem h2R
  have htop : Submodule.span ℤ ((S ∪ B : Finset E.«Point») : Set E.«Point») = ⊤ :=
    Submodule.eq_top_iff'.mpr fun P => hmem (ht P) P rfl
  exact Module.Finite.of_fg_top ⟨S ∪ B, htop⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H1_R1
