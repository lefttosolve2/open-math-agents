import OMAReductions.R_Erdos949_erdos_949_R1
import Mathlib

-- Reduction Erdos949.erdos_949.R1.H2.R2 of step Erdos949.erdos_949.R1.H2
-- Credit: @thehalvo

/-
Suppose some interval meets `S` in a meagre set together with fewer than continuum
many exceptions. Pick a small positive `t ∈ S`. Use H1 to choose a continuum sized
set `P` whose sums, both before and after translating `P` by `t`, stay in the
interval and avoid the meagre set. Either keep the points of `P` outside `S`,
or translate the points in `S` by `t` to put them outside `S`. At least one
choice preserves cardinality. The counting argument from the parent reduction
then removes the exceptional sums.
-/

namespace OMA.R_Erdos949_erdos_949_R1_H2_R2

open Set Cardinal
open scoped Pointwise

/-- A residual subset of an interval contains all pair sums of a set of size continuum,
including the sums of a point with itself. -/
def H1 : Prop :=
  ∀ u v : ℝ, u < v → ∀ M : Set ℝ, IsMeagre M →
    ∃ P : Set ℝ, #P = 𝔠 ∧ P + P ⊆ Ioo u v \ M

/-- Every nonempty open interval still meets the set in continuum many points
after deletion of any meagre set. -/
def H2 : Prop :=
  ∀ S : Set ℝ, Maximal (fun T : Set ℝ => ∀ a ∈ T, ∀ b ∈ T, a + b ∉ T) S →
    ¬ MeasureTheory.NullMeasurableSet S MeasureTheory.volume →
    (∀ u v : ℝ, u < v → ∀ M : Set ℝ, IsMeagre M → #((S ∩ Ioo u v) \ M : Set ℝ) = 𝔠) →
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ

lemma avoid_by_translation (S P Y : Set ℝ) (t : ℝ)
    (hs : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (ht : t ∈ S) (hP : #P = 𝔠)
    (hy : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ Y ∧ x + t + (y + t) ∈ Y) :
    ∃ X ⊆ Sᶜ, #X = 𝔠 ∧ X + X ⊆ Y := by
  by_cases h : #(P \ S : Set ℝ) = 𝔠
  · exact ⟨P \ S, fun _ hx => hx.2, h,
      add_subset_iff.mpr fun x hx y hy' => (hy x hx.1 y hy'.1).1⟩
  have hi : #(P ∩ S : Set ℝ) = 𝔠 := by
    by_contra hn
    have small : ∀ T : Set ℝ, #T ≠ 𝔠 → #T < 𝔠 :=
      fun T hT => lt_of_le_of_ne ((mk_set_le T).trans_eq mk_real) hT
    have hlt := (mk_union_le (P ∩ S) (P \ S)).trans_lt
      (add_lt_of_lt aleph0_le_continuum (small _ hn) (small _ h))
    rw [inter_union_sdiff, hP] at hlt
    exact lt_irrefl _ hlt
  refine ⟨(fun x => x + t) '' (P ∩ S), ?_, ?_, add_subset_iff.mpr ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hs x hx.2 t ht
  · exact (mk_image_eq (add_left_injective t)).trans hi
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy', rfl⟩
    exact (hy x hx.1 y hy'.1).2

theorem main : H1 → H2 → OMA.R_Erdos949_erdos_949_R1.H2 := by
  intro h1 h2 S hmax hnm hpos _
  by_cases h : ∀ u v : ℝ, u < v → ∀ M : Set ℝ, IsMeagre M →
      #((S ∩ Ioo u v) \ M : Set ℝ) = 𝔠
  · exact h2 S hmax hnm h
  push Not at h
  obtain ⟨u, v, huv, M, hm, hsmall⟩ := h
  have hc := hpos 0 ((v - u) / 2) le_rfl (by linarith)
  obtain ⟨⟨t, ht, ht0, htv⟩⟩ := mk_ne_zero_iff.mp (hc.trans_ne continuum_pos.ne')
  have hmt : IsMeagre ((fun z => z + 2 * t) ⁻¹' M) :=
    hm.preimage_of_isOpenMap (by fun_prop) (isOpenMap_add_right _)
  obtain ⟨P, hP, hsum⟩ := h1 u (v - 2 * t) (by linarith) _ (hm.union hmt)
  have hboth : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ Ioo u v \ M ∧
      x + t + (y + t) ∈ Ioo u v \ M := by
    intro x hx y hy
    obtain ⟨⟨hl, hr⟩, havoid⟩ := add_subset_iff.mp hsum x hx y hy
    rw [show x + t + (y + t) = x + y + 2 * t by ring]
    exact ⟨⟨⟨hl, by linarith⟩, fun hz => havoid (Or.inl hz)⟩,
      ⟨⟨by linarith, by linarith⟩, fun hz => havoid (Or.inr hz)⟩⟩
  obtain ⟨X, hX, hcard, hXY⟩ := avoid_by_translation S P _ t hmax.prop ht hP hboth
  have hsub : S ∩ (X ∪ (Ioo u v \ M)) ⊆ (S ∩ Ioo u v) \ M := by
    rintro z ⟨hz, hx | hi⟩
    · exact (hX hx hz).elim
    · exact ⟨⟨hz, hi.1⟩, hi.2⟩
  have hlt := (mk_le_mk_of_subset hsub).trans_lt
    (lt_of_le_of_ne ((mk_set_le _).trans_eq mk_real) hsmall)
  obtain ⟨A, hAX, ha, -, haa⟩ := OMA.R_Erdos949_erdos_949_R1.exists_big_of_small
    S X _ hcard subset_union_left
    (fun x hx y hy => Or.inr (add_subset_iff.mp hXY x hx y hy)) hlt
  exact ⟨A, hAX.trans hX, ha, add_subset_iff.mpr fun x hx y hy => haa x hx y hy⟩

end OMA.R_Erdos949_erdos_949_R1_H2_R2
