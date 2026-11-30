import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R1_H2_R1
import Mathlib

/-!
# A shift that captures an average share of S without over-capturing D

Step H1 of reduction R2.H1.R1.H2.R2.H1.R4.H1.R1.H2.R1 of Erdős 142 (reduction by @JinhyeokYun):
for maps f : X → G, g : Y → G into a finite abelian group, nonempty S ⊆ X and M ⊆ G, and D ⊆ Y,
there is z in G such that A = {x in S : f x + z in M} is nonempty with |S| |M| ≤ 2 |G| |A| and |S|
· |{y in D : g y + z in M}| ≤ (2 |D| + 1) |A|. Elementary averaging.

Proof. summing over z, the sets A_z have total size |S| |M| and the sets C_z total size |D| |M|
(each x works for exactly |M| shifts; lemma count). Put W(z) = (2|D| + 1)|A_z| - |S||C_z|, so Σ_z
W(z) = (|D| + 1)|S||M|. If no z worked, then for each z either |A_z| < |S||M|/(2|G|), giving W(z)
< (2|D| + 1)|S||M|/(2|G|), or W(z) < 0; summing gives Σ_z W(z) ≤ (|D| + 1/2)|S||M|, a
contradiction.
-/

namespace OMAGroupAvg

/-- Double counting: Σ_z |{x ∈ T : h x + z ∈ M}| = |T| |M|. -/
theorem count {α G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (T : Finset α) (h : α → G) (M : Finset G) :
    ∑ z : G, (T.filter (fun x => h x + z ∈ M)).card = T.card * M.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hx : ∀ x ∈ T, (∑ z : G, if h x + z ∈ M then 1 else 0) = M.card := by
    intro x _
    rw [← Finset.card_filter]
    apply Finset.card_bij (fun z _ => h x + z)
    · intro z hz
      exact (Finset.mem_filter.mp hz).2
    · intro a _ b _ hab
      exact add_left_cancel hab
    · intro b hb
      exact ⟨b - h x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩, by simp⟩
  rw [Finset.sum_congr rfl hx, Finset.sum_const, smul_eq_mul]

/-- Some shift z puts at least an average share of S into M while the part of D it puts into M
is not much more than the average. -/
theorem avg {X Y G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (S : Finset X) (D : Finset Y) (M : Finset G) (f : X → G) (g : Y → G)
    (hM : M.Nonempty) (hS : S.Nonempty) :
    ∃ z : G, 0 < (S.filter (fun x => f x + z ∈ M)).card ∧
      (S.card : ℝ) * M.card
        ≤ 2 * Fintype.card G * ((S.filter (fun x => f x + z ∈ M)).card : ℝ) ∧
      (S.card : ℝ) * ((D.filter (fun y => g y + z ∈ M)).card : ℝ)
        ≤ (2 * (D.card : ℝ) + 1) * ((S.filter (fun x => f x + z ∈ M)).card : ℝ) := by
  by_contra hcon
  push Not at hcon
  have hs : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hm : (0 : ℝ) < M.card := by exact_mod_cast Finset.card_pos.mpr hM
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast (Fintype.card_pos (α := G))
  have hd : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
  have hA : ∑ z : G, ((S.filter (fun x => f x + z ∈ M)).card : ℝ) = S.card * M.card := by
    exact_mod_cast count S f M
  have hC : ∑ z : G, ((D.filter (fun y => g y + z ∈ M)).card : ℝ) = D.card * M.card := by
    exact_mod_cast count D g M
  have hterm : ∀ z : G,
      (2 * (D.card : ℝ) + 1) * ((S.filter (fun x => f x + z ∈ M)).card : ℝ)
        - (S.card : ℝ) * ((D.filter (fun y => g y + z ∈ M)).card : ℝ)
      ≤ (2 * (D.card : ℝ) + 1) * (S.card * M.card) / (2 * Fintype.card G) := by
    intro z
    have ha0 : (0 : ℝ) ≤ ((S.filter (fun x => f x + z ∈ M)).card : ℝ) := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ ((D.filter (fun y => g y + z ∈ M)).card : ℝ) := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ (2 * (D.card : ℝ) + 1) * (S.card * M.card) / (2 * Fintype.card G) := by
      positivity
    by_cases hi : (S.card : ℝ) * M.card
        ≤ 2 * Fintype.card G * ((S.filter (fun x => f x + z ∈ M)).card : ℝ)
    · have hpos : 0 < (S.filter (fun x => f x + z ∈ M)).card := by
        rcases Nat.eq_zero_or_pos (S.filter (fun x => f x + z ∈ M)).card with h0 | h0
        · exfalso
          rw [h0, Nat.cast_zero, mul_zero] at hi
          nlinarith [mul_pos hs hm]
        · exact h0
      have h2 := hcon z hpos hi
      linarith
    · push Not at hi
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hi.le (by positivity : (0 : ℝ) ≤ 2 * (D.card : ℝ) + 1),
        mul_nonneg (mul_nonneg hs.le hc0) hn.le]
  have hW := Finset.sum_le_sum (fun z (_ : z ∈ (Finset.univ : Finset G)) => hterm z)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hA, hC, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hW
  have e : (Fintype.card G : ℝ)
        * ((2 * (D.card : ℝ) + 1) * (S.card * M.card) / (2 * Fintype.card G))
      = (2 * (D.card : ℝ) + 1) * (S.card * M.card) / 2 := by
    field_simp
  rw [e] at hW
  nlinarith [mul_pos hs hm, mul_nonneg hd (mul_pos hs hm).le]

end OMAGroupAvg

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R1_H2_R1.H1 := by
  intro X Y G _ _ _ S D M f g hM hS
  obtain ⟨z, h1, h2, h3⟩ := OMAGroupAvg.avg S D M f g hM hS
  exact ⟨z, Finset.card_pos.mp h1, h2, h3⟩
