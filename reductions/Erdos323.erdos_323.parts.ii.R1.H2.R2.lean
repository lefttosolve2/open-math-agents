import OMAReductions.R_Erdos323_erdos_323_parts_ii_R1
import Mathlib

-- Credit: @para1lel

/-! Reduction to disjoint, 2-primitive equal sums of like powers on dyadic boxes. -/

open Filter Asymptotics

namespace Diminishing

/-- A lower bound on a power grid extends to all sufficiently large arguments by monotonicity. -/
theorem interpolate_grid {F : ℕ → ℕ} {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hF : Monotone F)
    (hgrid : ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop,
      (B : ℝ) ^ m ≤ C * (F (m * B ^ k) : ℝ)) :
    (fun x : ℕ => (x : ℝ) ^ ((m : ℝ) / k)) =O[atTop] (fun x => (F x : ℝ)) := by
  classical
  obtain ⟨C, hC, hbound⟩ := hgrid
  obtain ⟨M, hM⟩ := eventually_atTop.mp hbound
  have hk₀ : k ≠ 0 := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk₀
  let p : ℝ := (m : ℝ) / k
  have hp : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hkR.le
  apply isBigO_iff.mpr
  refine ⟨((m : ℝ) ^ p * (2 : ℝ) ^ m) * C,
    eventually_atTop.mpr ⟨m * (M + 1) ^ k, ?_⟩⟩
  intro x hx
  have hex : ∃ n : ℕ, x < m * (n + 1) ^ k := by
    refine ⟨x, (Nat.lt_succ_self x).trans_le ?_⟩
    calc
      x + 1 ≤ (x + 1) ^ k := le_self_pow₀ (by omega) hk₀
      _ ≤ m * (x + 1) ^ k := by
        simpa only [one_mul] using Nat.mul_le_mul_right ((x + 1) ^ k) hm
  let B := Nat.find hex
  have hnext : x < m * (B + 1) ^ k := Nat.find_spec hex
  have hB : M + 1 ≤ B := by
    by_contra! h
    have hbase : B + 1 ≤ M + 1 := by omega
    exact (not_lt_of_ge ((Nat.mul_le_mul_left m (Nat.pow_le_pow_left hbase k)).trans hx)) hnext
  have hlower : m * B ^ k ≤ x := by
    have hprev : B - 1 < B := by omega
    have h := Nat.find_min hex hprev
    have hsub : B - 1 + 1 = B := by omega
    rwa [hsub, not_lt] at h
  have hupper : x ≤ m * (2 * B) ^ k :=
    hnext.le.trans (Nat.mul_le_mul_left m (Nat.pow_le_pow_left (by omega) k))
  have hupperR : (x : ℝ) ≤ (m : ℝ) * (2 * (B : ℝ)) ^ k := by exact_mod_cast hupper
  have hcast : (F (m * B ^ k) : ℝ) ≤ (F x : ℝ) := by exact_mod_cast hF hlower
  have hBp : (B : ℝ) ^ m ≤ C * (F x : ℝ) :=
    (hM _ (by omega)).trans (mul_le_mul_of_nonneg_left hcast hC.le)
  change ‖(x : ℝ) ^ p‖ ≤ ((m : ℝ) ^ p * (2 : ℝ) ^ m) * C * ‖(F x : ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    (x : ℝ) ^ p ≤ ((m : ℝ) * (2 * (B : ℝ)) ^ k) ^ p :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hupperR hp
    _ = ((m : ℝ) ^ p * (2 : ℝ) ^ m) * (B : ℝ) ^ m := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
        ← Real.rpow_natCast_mul (by positivity),
        show (k : ℝ) * p = (m : ℝ) from mul_div_cancel₀ _ hkR.ne',
        Real.rpow_natCast, mul_pow, mul_assoc]
    _ ≤ ((m : ℝ) ^ p * (2 : ℝ) ^ m) * (C * (F x : ℝ)) :=
      mul_le_mul_of_nonneg_left hBp (by positivity)
    _ = ((m : ℝ) ^ p * (2 : ℝ) ^ m) * C * (F x : ℝ) := by simp only [mul_assoc]

end Diminishing

namespace OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R2
open Filter Asymptotics

/-- Delete equal coordinates, divide all-even collisions by two, and recover a grid
    lower bound by Cauchy–Schwarz. The initial two-variable estimate is known. -/
def H1 : Prop :=
  ∀ k m : ℕ, 3 ≤ m → m < k →
    (∀ j, 3 ≤ j → j ≤ m → ∃ C : ℕ, ∀ r : ℕ,
      let B := 2^r
      let V := Fin j → Fin B
      let s := fun v : V => ∑ i, (v i).val ^ k
      let E := {t : V × V // s t.1 = s t.2}
      let D := {t : E // ∀ i l, t.val.1 i ≠ t.val.2 l}
      Nat.card {t : D // ∃ i, Odd (t.val.val.1 i).val ∨ Odd (t.val.val.2 i).val} ≤ C * B^j) →
    ∃ A : ℕ, ∀ B : ℕ, 1 ≤ B → B^m ≤ A * Erdos323.f k m (m * B^k)

/-- Bound only disjoint equal sums with at least one odd coordinate. -/
def H2 : Prop :=
  ∀ k j : ℕ, 3 ≤ j → j < k → ∃ C : ℕ, ∀ r : ℕ,
      let B := 2^r
      let V := Fin j → Fin B
      let s := fun v : V => ∑ i, (v i).val ^ k
      let E := {t : V × V // s t.1 = s t.2}
      let D := {t : E // ∀ i l, t.val.1 i ≠ t.val.2 l}
      Nat.card {t : D // ∃ i, Odd (t.val.val.1 i).val ∨ Odd (t.val.val.2 i).val} ≤ C * B^j

theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_parts_ii_R1.H2 := by
  intro transfer primitive k m hm hmk
  obtain ⟨A,hA⟩ := transfer k m hm hmk (fun j hj hjm => primitive k j hj (by omega))
  apply Diminishing.interpolate_grid (by omega) (by omega)
  · intro x y hxy
    unfold Erdos323.f
    exact Set.ncard_le_ncard (fun _ hn => ⟨hn.1.trans hxy, hn.2⟩)
      ((Set.finite_le_nat y).subset (fun _ hn => hn.1))
  · refine ⟨(A : ℝ)+1, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with B hB
    have h : (B : ℝ)^m ≤ (A : ℝ) * Erdos323.f k m (m * B^k) := by exact_mod_cast hA B hB
    linarith [show (0:ℝ) ≤ Erdos323.f k m (m*B^k) by positivity]
end OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R2
