import OMAReductions.R_Erdos325_erdos_325_R1
import Mathlib

/-!
# Sums of three powers from recovery of one root
Credit: @billylubanski

In a box, allow a predictor to see just the value a^k+b^k+c^k. If it
recovers a correctly on a positive proportion of all ordered triples,
the collisions on this subfamily are controlled by the classical
two-power energy alone. The other triples can have arbitrary multiplicity.

The inverse observation is elementary. If the image already has size
comparable to B^3, choose one representative per value and return its
first coordinate. The gain here is that successful guesses need not
determine either remaining coordinate.

Uses the parent R1 lemmas of @LordMike (via the LTS Wiki).
Adapted final real-variable comparison from that file, Apache-2.0.
Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos325.erdos_325.R1.lean
-/

namespace OMA.R_Erdos325_erdos_325_R1_H1_R1

open Finset Filter Asymptotics
open OMA.R_Erdos325_erdos_325_R1 (card_sq_le_card_image_mul card_image_le exists_B)

/-- Equal sums of two powers, including the trivial solutions. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k < 26 → ∃ C : ℕ, ∀ B : ℕ,
    let P := Icc 1 B ×ˢ Icc 1 B
    ((P ×ˢ P).filter fun z =>
      z.1.1^k + z.1.2^k = z.2.1^k + z.2.2^k).card ≤ C * B^2

/-- A positive proportion of first roots can be recovered from the total alone.
The function may depend on the box. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k < 26 → ∃ D : ℕ, ∀ B : ℕ, ∃ g : ℕ → ℕ,
    B^3 ≤ D * ((Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B).filter fun t =>
      g (t.1^k + t.2.1^k + t.2.2^k) = t.1).card

lemma recovery {k B C D x : ℕ} (hB : 1 ≤ B) (hx : 3*B^k ≤ x)
    (hp : let P := Icc 1 B ×ˢ Icc 1 B
          ((P ×ˢ P).filter fun z =>
            z.1.1^k + z.1.2^k = z.2.1^k + z.2.2^k).card ≤ C * B^2)
    (g : ℕ → ℕ)
    (hg : B^3 ≤ D * ((Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B).filter fun t =>
      g (t.1^k + t.2.1^k + t.2.2^k) = t.1).card) :
    B^3 ≤ (D^2*C) * Erdos325.cardIsSumThreePowerBelow k x := by
  let I := Icc 1 B
  let P := I ×ˢ I
  let E := (P ×ˢ P).filter fun z => z.1.1^k + z.1.2^k = z.2.1^k + z.2.2^k
  let f := fun t : ℕ × ℕ × ℕ => t.1^k + t.2.1^k + t.2.2^k
  let S := (I ×ˢ P).filter fun t => g (f t) = t.1
  let T := (S ×ˢ S).filter fun z => f z.1 = f z.2
  have first (z : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) (hz : z ∈ T) : z.1.1 = z.2.1 := by
    obtain ⟨h,he⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    exact (mem_filter.mp h₁).2.symm.trans ((congrArg g he).trans (mem_filter.mp h₂).2)
  have ht : T.card ≤ (I ×ˢ E).card := by
    refine card_le_card_of_injOn (fun z => (z.1.1,z.1.2,z.2.2)) ?_ ?_
    · intro z hz
      have h0 := first z hz
      obtain ⟨h,he⟩ := mem_filter.mp hz
      obtain ⟨h₁,h₂⟩ := mem_product.mp h
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp h₁).1
      have hc := (mem_product.mp (mem_filter.mp h₂).1).2
      dsimp [f] at he
      rw [h0] at he
      exact mem_product.mpr ⟨ha,mem_filter.mpr ⟨mem_product.mpr ⟨hb,hc⟩,
        by dsimp; omega⟩⟩
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hz ⟨⟨u,v⟩,⟨w,y⟩⟩ hu he
      have h1 : a = c := first _ hz
      have h2 : u = w := first _ hu
      simp only [Prod.mk.injEq] at he ⊢
      exact ⟨⟨he.1,he.2.1⟩,h1.symm.trans (he.1.trans h2),he.2.2⟩
  have he : T.card ≤ C*B^3 := by
    rw [card_product, show I.card = B by simp [I]] at ht
    exact ht.trans ((Nat.mul_le_mul_left B (show E.card ≤ C*B^2 from hp)).trans
      (by ring_nf; exact le_rfl))
  have hi : (S.image f).card ≤ Erdos325.cardIsSumThreePowerBelow k x :=
    (card_le_card (image_mono f (filter_subset _ _))).trans (card_image_le k B x hx)
  have hs : S.card^2 ≤ Erdos325.cardIsSumThreePowerBelow k x * (C*B^3) :=
    (card_sq_le_card_image_mul S f).trans (Nat.mul_le_mul hi he)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < B^3 by positivity)
  calc
    B^3 * B^3 = (B^3)^2 := (sq _).symm
    _ ≤ (D*S.card)^2 := Nat.pow_le_pow_left hg 2
    _ = D^2*S.card^2 := mul_pow _ _ _
    _ ≤ D^2 * (Erdos325.cardIsSumThreePowerBelow k x * (C*B^3)) := Nat.mul_le_mul_left _ hs
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_R1.H1 := by
  intro pairs predict k hk hk26
  obtain ⟨C,hC⟩ := pairs k hk hk26
  obtain ⟨D,hD⟩ := predict k hk hk26
  refine IsBigO.of_bound (216 * ((D : ℝ)^2*C)) ?_
  filter_upwards [eventually_ge_atTop (6^k)] with x hx
  obtain ⟨B,hB,hBx,hxB⟩ := exists_B k (by omega) x hx
  obtain ⟨g,hg⟩ := hD B
  have hr : (B : ℝ)^3 ≤ (D : ℝ)^2*C * (Erdos325.cardIsSumThreePowerBelow k x : ℝ) := by
    exact_mod_cast recovery (C := C) hB hBx (hC B) g hg
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact hxB.trans ((mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 216)).trans
    (by simp [mul_assoc]))

end OMA.R_Erdos325_erdos_325_R1_H1_R1
