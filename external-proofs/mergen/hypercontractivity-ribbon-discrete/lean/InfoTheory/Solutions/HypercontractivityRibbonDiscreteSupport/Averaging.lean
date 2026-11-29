import InfoTheory.Problems.HypercontractivityRibbonDiscrete
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport

private theorem sum_le_convex_of_sum_mem {A : Type*} {s : Finset A}
    {R : ℝ} (hR : 0 ≤ R) (C : ℝ → ℝ) (hC : C 0 = 0)
    (hConv : ConvexOn ℝ (Set.Icc 0 R) C)
    (v : A → ℝ) (hv : ∀ i ∈ s, 0 ≤ v i) (hvr : ∑ i ∈ s, v i ≤ R) :
    ∑ i ∈ s, C (v i) ≤ C (∑ i ∈ s, v i) := by
  let T := ∑ i ∈ s, v i
  have hT : 0 ≤ T := Finset.sum_nonneg hv
  by_cases hzero : T = 0
  · have heq (i : A) (hi : i ∈ s) : v i = 0 := by
      have hle : v i ≤ T := Finset.single_le_sum hv hi
      exact le_antisymm (hzero ▸ hle) (hv i hi)
    change ∑ i ∈ s, C (v i) ≤ C T
    rw [hzero, hC]
    exact Finset.sum_nonpos (fun i hi => by rw [heq i hi, hC])
  · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hzero)
    have hpt (i : A) (hi : i ∈ s) : C (v i) ≤ (v i / T) * C T := by
      have hratio : v i / T ≤ 1 := (div_le_one hTpos).2 (Finset.single_le_sum hv hi)
      obtain ⟨_, hcv⟩ := hConv
      have h := @hcv T ⟨hT, hvr⟩ 0 ⟨le_rfl, hR⟩
        (v i / T) (1 - v i / T) (div_nonneg (hv i hi) hT)
        (sub_nonneg.mpr hratio) (by ring)
      simpa only [smul_eq_mul, mul_zero, add_zero, hC, div_mul_cancel₀ _ hzero] using h
    calc
      _ ≤ ∑ i ∈ s, (v i / T) * C T := Finset.sum_le_sum hpt
      _ = C T := by rw [← Finset.sum_mul, ← Finset.sum_div, div_self hzero, one_mul]

/-- A one-sided convexity and a single-negative-coordinate benchmark suffice
to bound a separable objective on a zero-sum vector. -/
theorem one_sided_sum_nonpos {m : ℕ} (hm : 2 ≤ m)
    (z : Fin m → ℝ) (hz : ∑ i, z i = 0) (V : ℝ → ℝ) (hV : V 0 = 0)
    {R : ℝ} (hR : 0 ≤ R) (hConv : ConvexOn ℝ (Set.Icc 0 R) (fun t => -V t))
    (hbound : ∀ i, 0 ≤ z i → z i ≤ R)
    (hbench : ∀ i, z i < 0 →
      V (z i) + ((m : ℝ) - 1) * V (-z i / ((m : ℝ) - 1)) ≤ 0) :
    ∑ i, V (z i) ≤ 0 := by
  classical
  by_cases hneg : ∃ j, z j < 0
  · obtain ⟨j, hj⟩ := hneg
    let n : ℝ := (m : ℝ) - 1
    have hn : 0 < n := by
      have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      dsimp [n]
      linarith
    let s := (Finset.univ : Finset (Fin m)).erase j
    have hcard : (s.card : ℝ) = n := by
      dsimp only [s, n]
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    let u (i : Fin m) := max 0 (z i)
    let v (i : Fin m) := max 0 (-z i)
    let C (t : ℝ) := -V t
    have hC : C 0 = 0 := by simp [C, hV]
    have hu (i : Fin m) : 0 ≤ u i := le_max_left _ _
    have hv (i : Fin m) : 0 ≤ v i := le_max_left _ _
    have hur (i : Fin m) : u i ≤ R := by
      by_cases hi : 0 ≤ z i
      · simpa only [u, max_eq_right hi] using hbound i hi
      · simpa only [u, max_eq_left (le_of_not_ge hi)] using hR
    have huj : u j = 0 := max_eq_left hj.le
    have hs : ∑ i ∈ s, u i = ∑ i, u i := by
      have h := Finset.sum_erase_add (Finset.univ : Finset (Fin m)) u (Finset.mem_univ j)
      simpa only [s, huj, add_zero] using h
    have huv : ∑ i, u i = ∑ i, v i := by
      have hpoint (i : Fin m) : u i - v i = z i := by
        by_cases hi : 0 ≤ z i
        · simp [u, v, max_eq_right hi, max_eq_left (neg_nonpos.mpr hi)]
        · have hi' : z i ≤ 0 := le_of_not_ge hi
          simp [u, v, max_eq_left hi', max_eq_right (neg_nonneg.mpr hi')]
      have h : (∑ i, u i) - (∑ i, v i) = 0 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ => hpoint i), hz]
      exact sub_eq_zero.mp h
    let T := (∑ i ∈ s, u i) / n
    have hTr : T ≤ R := by
      apply (div_le_iff₀ hn).2
      calc
        ∑ i ∈ s, u i ≤ ∑ _i ∈ s, R := Finset.sum_le_sum (fun i _ => hur i)
        _ = R * n := by simp [hcard, mul_comm]
    have hT : T = ∑ i, v i / n := by rw [← Finset.sum_div, ← huv, ← hs]
    have hJ : n * C T ≤ ∑ i, C (u i) := by
      have hjensen := hConv.map_sum_le (t := s) (w := fun _ => (1 : ℝ) / n) (p := u)
        (fun _ _ => one_div_nonneg.mpr hn.le)
        (by simp [hcard, hn.ne'])
        (fun i _ => ⟨hu i, hur i⟩)
      change C (∑ i ∈ s, (1 / n) • u i) ≤ ∑ i ∈ s, (1 / n) • C (u i) at hjensen
      simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
      have heq (x : ℝ) : 1 / n * x = x / n := by ring
      rw [heq, heq, ← show T = (∑ i ∈ s, u i) / n from rfl] at hjensen
      have h := (le_div_iff₀ hn).1 hjensen
      have hsu : ∑ i ∈ s, C (u i) = ∑ i, C (u i) := by
        have h' := Finset.sum_erase_add (Finset.univ : Finset (Fin m))
          (fun i => C (u i)) (Finset.mem_univ j)
        simpa only [s, huj, hC, add_zero] using h'
      rwa [hsu, mul_comm] at h
    have hsuper : (∑ i, C (v i / n)) ≤ C T := by
      rw [hT]
      exact sum_le_convex_of_sum_mem hR C hC hConv _ (fun i _ => div_nonneg (hv i) hn.le)
        (hT ▸ hTr)
    have hb (i : Fin m) : V (z i) ≤ -C (u i) + n * C (v i / n) := by
      by_cases hi : z i < 0
      · have h := hbench i hi
        have hvi : v i = -z i := max_eq_right (neg_nonneg.mpr hi.le)
        have hUi : u i = 0 := max_eq_left hi.le
        rw [hvi, hUi, hC, neg_zero, zero_add]
        change _ ≤ n * (-V (-z i / n))
        linarith
      · have hi' : 0 ≤ z i := le_of_not_gt hi
        have hUi : u i = z i := max_eq_right hi'
        have hvi : v i = 0 := max_eq_left (neg_nonpos.mpr hi')
        rw [hUi, hvi, zero_div, hC, mul_zero, add_zero]
        simp [C]
    calc
      ∑ i, V (z i) ≤ ∑ i, (-C (u i) + n * C (v i / n)) :=
        Finset.sum_le_sum (fun i _ => hb i)
      _ = -(∑ i, C (u i)) + n * (∑ i, C (v i / n)) := by
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
      _ ≤ 0 := by linarith [mul_le_mul_of_nonneg_left hsuper hn.le]
  · have hn (i : Fin m) : 0 ≤ z i := le_of_not_gt (fun hi => hneg ⟨i, hi⟩)
    have heq (i : Fin m) : z i = 0 := by
      have hi : z i ≤ ∑ j, z j := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
      exact le_antisymm (hz ▸ hi) (hn i)
    simp [heq, hV]

end InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport
