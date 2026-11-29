import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H1.R1
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1.H1
  intro k N p hk hNp S hS hno
  have hle : ∀ x ∈ S, 1 ≤ x ∧ x ≤ N := fun x hx => Finset.mem_Icc.mp (hS hx)
  refine ⟨S.image (fun x : ℕ => (x : ZMod p)), ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := hle x hx
    have hy' := hle y hy
    have h := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
    rwa [Nat.mod_eq_of_lt (by omega : x < p), Nat.mod_eq_of_lt (by omega : y < p)] at h
  · rintro ⟨a, d, hd, hall⟩
    have hex : ∀ i : ℕ, ∃ x : ℕ, i < k → x ∈ S ∧ (x : ZMod p) = a + (i : ZMod p) * d := by
      intro i
      by_cases hi : i < k
      · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hall i hi)
        exact ⟨x, fun _ => ⟨hx, hxe⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose f hf using hex
    have hfS : ∀ i, i < k → f i ∈ S := fun i hi => (hf i hi).1
    have hfz : ∀ i, i < k → (f i : ZMod p) = a + (i : ZMod p) * d := fun i hi => (hf i hi).2
    set δ : ℤ := (f 1 : ℤ) - f 0 with hδ
    have hstep : ∀ i, i + 1 < k → (f (i + 1) : ℤ) - f i = δ := by
      intro i hi
      have h1 := hfz (i + 1) hi
      have h0 := hfz i (by omega)
      have hk1 := hfz 1 (by omega)
      have hk0 := hfz 0 (by omega)
      have hz : (((f (i + 1) : ℤ) - f i - δ : ℤ) : ZMod p) = 0 := by
        rw [hδ]; push_cast
        rw [h1, h0, hk1, hk0]; push_cast; ring
      have hdvd : (p : ℤ) ∣ (f (i + 1) : ℤ) - f i - δ :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
      have hb := hle _ (hfS (i + 1) hi)
      have hb0 := hle _ (hfS i (by omega))
      have hb1 := hle _ (hfS 1 (by omega))
      have hb2 := hle _ (hfS 0 (by omega))
      have hz0 : (f (i + 1) : ℤ) - f i - δ = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd hdvd
        rw [abs_lt]; constructor <;> omega
      linarith
    have hlin : ∀ i, i < k → (f i : ℤ) = f 0 + (i : ℤ) * δ := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 := hstep j hj
        have h2 := ih (by omega)
        push_cast
        linear_combination h1 + h2
    have hδz : ((δ : ℤ) : ZMod p) = d := by
      rw [hδ]; push_cast; rw [hfz 1 (by omega), hfz 0 (by omega)]; push_cast; ring
    have hδne : δ ≠ 0 := by
      intro h; apply hd; rw [← hδz, h]; simp
    rcases lt_or_gt_of_ne hδne with hneg | hpos
    · apply hno
      refine ⟨f (k - 1), (-δ).toNat, by omega, ?_⟩
      intro i hi
      have hm := hfS (k - 1 - i) (by omega)
      have e1 := hlin (k - 1 - i) (by omega)
      have e2 := hlin (k - 1) (by omega)
      have ht : ((-δ).toNat : ℤ) = -δ := Int.toNat_of_nonneg (by omega)
      have hc1 : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (i : ℤ) := by omega
      have heq : f (k - 1) + i * (-δ).toNat = f (k - 1 - i) := by
        have hc : ((f (k - 1) + i * (-δ).toNat : ℕ) : ℤ) = (f (k - 1 - i) : ℤ) := by
          push_cast
          rw [ht, e2, e1, hc1]; ring
        exact_mod_cast hc
      rw [heq]; exact hm
    · apply hno
      refine ⟨f 0, δ.toNat, by omega, ?_⟩
      intro i hi
      have e1 := hlin i hi
      have ht : (δ.toNat : ℤ) = δ := Int.toNat_of_nonneg (by omega)
      have heq : f 0 + i * δ.toNat = f i := by
        have hc : ((f 0 + i * δ.toNat : ℕ) : ℤ) = (f i : ℤ) := by
          push_cast
          rw [ht, e1]
        exact_mod_cast hc
      rw [heq]; exact hfS i hi

end ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1.H1 := ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H1.leaf
