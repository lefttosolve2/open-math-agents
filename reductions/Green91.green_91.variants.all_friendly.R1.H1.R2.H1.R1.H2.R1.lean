import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1
import Mathlib

/-! Split the joint-cut moment into nearly coincident or complementary cuts and
the intermediate overlaps, at a fixed positive square-root margin.
Credit: @Stefan2git. See Minzer, Sah and Sawhney, Sections 3 and 7,
https://arxiv.org/abs/2305.03543. -/
namespace OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1
open Green91 Finset Filter
open scoped Classical

/-- At the two ends of the overlap range a universal constant suffices. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    ∀ (s : Finset (Fin (2*m))) (t : ℕ → Finset (Fin (2*m))), s.card = m →
    (∀ k ≤ m, (t k).card = m ∧ (t k ∩ s).card = k) →
    let h := (Real.sqrt 2/2000)*Real.sqrt m
    let good := fun (G : SimpleGraph (Fin (2*m))) (u : Finset (Fin (2*m))) =>
      ∀ v, h ≤ (friendliness G u v : ℝ)
    let F : ℝ := ((univ.filter fun G : SimpleGraph (Fin (2*m)) => good G s).card : ℕ)
    let J := fun k : ℕ => (((univ.filter fun G : SimpleGraph (Fin (2*m)) =>
      good G (t k) ∧ good G s).card : ℕ) : ℝ)
    let r := m/100000
    (2:ℝ)^((2*m).choose 2) *
      (∑ k ∈ range (r+1) ∪ Ico (m-r) (m+1), (m.choose k : ℝ)^2*J k) ≤
      2*((2*m).choose m : ℝ)*F^2

/-- Uniform joint-count comparison strictly inside the two cutoffs. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (s : Finset (Fin (2*m))) (t : ℕ → Finset (Fin (2*m))), s.card = m →
    (∀ k ≤ m, (t k).card = m ∧ (t k ∩ s).card = k) →
    let h := (Real.sqrt 2/2000)*Real.sqrt m
    let good := fun (G : SimpleGraph (Fin (2*m))) (u : Finset (Fin (2*m))) =>
      ∀ v, h ≤ (friendliness G u v : ℝ)
    let F : ℝ := ((univ.filter fun G : SimpleGraph (Fin (2*m)) => good G s).card : ℕ)
    let J := fun k : ℕ => (((univ.filter fun G : SimpleGraph (Fin (2*m)) =>
      good G (t k) ∧ good G s).card : ℕ) : ℝ)
    let r := m/100000
    (2:ℝ)^((2*m).choose 2) *
      (∑ k ∈ Ioo r (m-r), (m.choose k : ℝ)^2*J k) <
      C*((2*m).choose m : ℝ)*F^2

theorem main : H1 → H2 → OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1.H2 := by
  intro ends center
  obtain ⟨C,hC,mid⟩ := center
  refine ⟨Real.sqrt 2/2000,by positivity,C+2,by linarith,?_⟩
  filter_upwards [ends,mid] with m he hc
  intro s t hs ht
  specialize he s t hs ht
  specialize hc s t hs ht
  let r := m / 100000
  let L := range (r+1) ∪ Ico (m-r) (m+1)
  let M := Ioo r (m-r)
  have rm : r ≤ m := Nat.div_le_self _ _
  have un : M ∪ L = range (m+1) := by
    ext k
    simp only [M,L,mem_union,mem_range,mem_Ioo,mem_Ico]
    omega
  have dis : Disjoint M L := by
    apply Finset.disjoint_left.mpr
    intro k hk he'
    simp only [M,L,mem_union,mem_range,mem_Ioo,mem_Ico] at hk he'
    omega
  dsimp only at hc he ⊢
  rw [← un,sum_union dis,mul_add]
  have add := add_lt_add_of_lt_of_le hc he
  linarith only [add]
end OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1_H2_R1
