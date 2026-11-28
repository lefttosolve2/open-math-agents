import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1

/-!
# Step H1 of the reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R1

Take Z = X together with the translate of an extremizer Y for r 4 L by 3L. Both blocks lie in
[1, L] and [3L + 1, 4L], so a four-term progression meeting both blocks must jump across the gap
with a common difference larger than L, and then it leaves [1, 4L]. The two blocks are disjoint,
so the sizes add. For the density condition we use the tripling bound r 4 (3L) at least
2 r 4 L (the same gap argument with shift 2L), which gives r 4 (3^j) at least 2^j, and since
4^j exceeds 12 3^j for j at least 9, the square of r 4 L exceeds 4L for large L.
-/

namespace OMA.Helpers

open Erdos142 Filter

/-- Two progression-free subsets of [1, L], the second shifted by s at least 2L, have a
progression-free union. -/
theorem e142gap_noAP {L s : ℕ} (hs : 2 * L ≤ s) {A B : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 L) (hB : B ⊆ Finset.Icc 1 L)
    (nA : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ A)
    (nB : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ B) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ A ∪ B.image (fun y => s + y) := by
  rintro ⟨a, d, hd, h⟩
  have key : ∀ i < 4, (a + i * d ∈ A ∧ 1 ≤ a + i * d ∧ a + i * d ≤ L) ∨
      (a + i * d - s ∈ B ∧ s + 1 ≤ a + i * d ∧ a + i * d ≤ s + L) := by
    intro i hi
    rcases Finset.mem_union.mp (h i hi) with hx | hx
    · have hm := Finset.mem_Icc.mp (hA hx)
      exact Or.inl ⟨hx, hm.1, hm.2⟩
    · obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp hx
      have hm := Finset.mem_Icc.mp (hB hy)
      refine Or.inr ⟨?_, by omega, by omega⟩
      rw [← hye, Nat.add_sub_cancel_left]
      exact hy
  have allA : ¬ a + 3 * d ≤ L := by
    intro h3
    apply nA
    refine ⟨a, d, hd, fun i hi => ?_⟩
    have hid : i * d ≤ 3 * d := Nat.mul_le_mul_right d (by omega)
    rcases key i hi with ⟨m, _, _⟩ | ⟨_, l, _⟩
    · exact m
    · omega
  have allB : ¬ s + 1 ≤ a := by
    intro h0
    apply nB
    refine ⟨a - s, d, hd, fun i hi => ?_⟩
    rcases key i hi with ⟨_, _, u⟩ | ⟨m, l, _⟩
    · omega
    · have he : a - s + i * d = a + i * d - s := by omega
      rw [he]
      exact m
  have k0 := key 0 (by decide)
  have k1 := key 1 (by decide)
  have k2 := key 2 (by decide)
  have k3 := key 3 (by decide)
  rcases k0 with ⟨m0, l0, u0⟩ | ⟨m0, l0, u0⟩ <;>
  rcases k1 with ⟨m1, l1, u1⟩ | ⟨m1, l1, u1⟩ <;>
  rcases k2 with ⟨m2, l2, u2⟩ | ⟨m2, l2, u2⟩ <;>
  rcases k3 with ⟨m3, l3, u3⟩ | ⟨m3, l3, u3⟩ <;>
  omega

/-- The union of a set in [1, L] with a shifted set in [1, L] has additive size. -/
theorem e142card_union {L s : ℕ} (hs : L ≤ s) {A B : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 L) (hB : B ⊆ Finset.Icc 1 L) :
    (A ∪ B.image (fun y => s + y)).card = A.card + B.card := by
  have hdisj : Disjoint A (B.image (fun y => s + y)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have hm := Finset.mem_Icc.mp (hA hx)
    have hm' := Finset.mem_Icc.mp (hB hy)
    omega
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (add_right_injective s)]

/-- Tripling: r 4 (3L) is at least twice r 4 L. -/
theorem e142triple (L : ℕ) : 2 * r 4 L ≤ r 4 (3 * L) := by
  obtain ⟨Y, hY, fY, cY⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2.extremizer (k := 4) (by decide) L
  have nY := OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide) fY
  have hsub : Y ∪ Y.image (fun y => 2 * L + y) ⊆ Finset.Icc 1 (3 * L) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · have hm := Finset.mem_Icc.mp (hY h)
      exact Finset.mem_Icc.mpr ⟨hm.1, by omega⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      have hm := Finset.mem_Icc.mp (hY hy)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfree : ((Y ∪ Y.image (fun y => 2 * L + y) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
      (e142gap_noAP le_rfl hY hY nY nY)
  have hcard := e142card_union (s := 2 * L) (B := Y) (by omega) hY hY
  have hle : (Y ∪ Y.image (fun y => 2 * L + y)).card ≤ r 4 (3 * L) :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard hsub hfree
  omega

theorem e142one : 1 ≤ r 4 1 := by
  have hfree : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
    rintro ⟨a, d, hd, h⟩
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    simp only [zero_mul, one_mul, add_zero, Finset.mem_singleton] at h0 h1
    omega
  have hle := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard
    (S := {1}) (N := 1) (by simp) hfree
  simpa using hle

theorem e142pow (j : ℕ) : 2 ^ j ≤ r 4 (3 ^ j) := by
  induction j with
  | zero => simpa using e142one
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (Nat.mul_le_mul_left 2 ih).trans (e142triple _)

theorem e142cmp {j : ℕ} (hj : 9 ≤ j) : 12 * 3 ^ j ≤ 4 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ, pow_succ]
    omega

theorem e142sq {L : ℕ} (hL : 3 ^ 9 ≤ L) : 4 * L < r 4 L ^ 2 := by
  have hj : 9 ≤ Nat.log 3 L := Nat.le_log_of_pow_le (by decide) hL
  have hlo : 3 ^ Nat.log 3 L ≤ L := Nat.pow_log_le_self 3 (by omega)
  have hhi : L < 3 ^ (Nat.log 3 L + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hr : 2 ^ Nat.log 3 L ≤ r 4 L :=
    (e142pow _).trans (OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_monotone 4 hlo)
  have h12 := e142cmp hj
  have hsq : 2 ^ Nat.log 3 L * 2 ^ Nat.log 3 L = 4 ^ Nat.log 3 L := by
    rw [← mul_pow]
    norm_num
  have hrr := Nat.mul_le_mul hr hr
  rw [pow_succ] at hhi
  rw [sq]
  omega

end OMA.Helpers

open Erdos142 Filter in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1.H1
  filter_upwards [Filter.eventually_ge_atTop (3 ^ 9)] with L hL
  intro X hX fX
  obtain ⟨Y, hY, fY, cY⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2.extremizer (k := 4) (by decide) L
  have nX := OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide) fX
  have nY := OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by decide) fY
  have hsub : X ∪ Y.image (fun y => 3 * L + y) ⊆ Finset.Icc 1 (4 * L) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · have hm := Finset.mem_Icc.mp (hX h)
      exact Finset.mem_Icc.mpr ⟨hm.1, by omega⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      have hm := Finset.mem_Icc.mp (hY hy)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfree : ((X ∪ Y.image (fun y => 3 * L + y) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
      (OMA.Helpers.e142gap_noAP (by omega) hX hY nX nY)
  have hcard := OMA.Helpers.e142card_union (s := 3 * L) (B := Y) (by omega) hX hY
  have hsq := OMA.Helpers.e142sq hL
  refine ⟨X ∪ Y.image (fun y => 3 * L + y), Finset.subset_union_left, hsub, hfree, ?_, ?_⟩
  · omega
  · calc 4 * L < r 4 L ^ 2 := hsq
      _ ≤ (X ∪ Y.image (fun y => 3 * L + y)).card ^ 2 := Nat.pow_le_pow_left (by omega) 2
-- Re-run after the statement or reduction merged upstream.
