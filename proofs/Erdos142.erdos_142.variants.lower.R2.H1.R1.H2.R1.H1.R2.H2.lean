import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R2.H2
-- Credit: @mijuny

namespace Pre37554H2

lemma eq_of_cast_lt {p a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val h

theorem prove_H2 :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2.H2 := by
  classical
  intro k N p hk hp S hS
  rintro ⟨a, d, hd, hap⟩
  let x (i : ℕ) := (a + (i : ZMod p) * d).val
  have lift (i : ℕ) (hi : i < k) : x i ∈ S ∧ x i ≤ N ∧ (x i : ZMod p) = a + (i : ZMod p) * d := by
    obtain ⟨n, hn, he⟩ := Finset.mem_image.mp (hap i hi)
    have hnN := (Finset.mem_Icc.mp (hS hn)).2
    have hx : x i = n := by
      dsimp [x]
      rw [← he]
      exact ZMod.val_natCast_of_lt (by omega)
    rw [hx]
    exact ⟨hn, hnN, he⟩
  have h0 := lift 0 (by omega)
  have h1 := lift 1 (by omega)
  have distinct : x 0 ≠ x 1 := by
    intro h
    have he : a + (0 : ZMod p) * d = a + 1 * d := by
      simpa only [Nat.cast_zero, Nat.cast_one] using
        h0.2.2.symm.trans ((congrArg (fun n : ℕ ↦ (n : ZMod p)) h).trans h1.2.2)
    exact hd (by simpa using he.symm)
  have step (i : ℕ) (hi : i + 1 < k) : x (i + 1) + x 0 = x i + x 1 := by
    have hu := lift (i + 1) hi
    have hv := lift i (by omega)
    apply eq_of_cast_lt (p := p) (by omega) (by omega)
    rw [Nat.cast_add, Nat.cast_add, hu.2.2, h0.2.2, hv.2.2, h1.2.2]
    push_cast
    ring
  by_cases hinc : x 0 < x 1
  · let g := x 1 - x 0
    have hg : g + x 0 = x 1 := Nat.sub_add_cancel hinc.le
    refine ⟨x 0, g, by dsimp [g]; omega, ?_⟩
    have formula (i : ℕ) (hi : i < k) : x 0 + i * g = x i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Nat.succ_mul]
        have := step i hi
        have := ih (by omega)
        omega
    intro i hi
    rw [formula i hi]
    exact (lift i hi).1
  · let g := x 0 - x 1
    have hg : g + x 1 = x 0 := Nat.sub_add_cancel (by omega)
    have formula (i : ℕ) (hi : i < k) : x i + i * g = x 0 := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Nat.succ_mul]
        have := step i hi
        have := ih (by omega)
        omega
    refine ⟨x (k - 1), g, by dsimp [g]; omega, ?_⟩
    intro i hi
    have hj : k - 1 - i < k := by omega
    have decomp : (k - 1 - i) * g + i * g = (k - 1) * g := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hend := formula (k - 1) (by omega)
    have hrev := formula (k - 1 - i) hj
    have he : x (k - 1) + i * g = x (k - 1 - i) := by omega
    rw [he]
    exact (lift _ hj).1

end Pre37554H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2.H2 :=
  Pre37554H2.prove_H2
