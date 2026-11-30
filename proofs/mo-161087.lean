import OMAStatements.S_mo_161087
import Mathlib

open OMA.S_mo_161087 Finset

namespace OMA

private theorem grid_mem_simplex {n N : ℕ} (c : Fin n → Fin (N + 1))
    (hc : 0 < count c) : weights c ∈ stdSimplex ℝ (Fin n) := by
  have hc' : (0 : ℝ) < count c := by exact_mod_cast hc
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) hc'.le, ?_⟩
  simp only [weights, ← sum_div, ← Nat.cast_sum]
  exact div_self hc'.ne'

private theorem exists_rounded {m n : ℕ} {S : Set (Space m)} {F : Space m → ℝ}
    (hF : ConvexOn ℝ S F) (v : Fin n → Space m) (hv : ∀ i, v i ∈ S)
    (a : Fin n → ℝ) (ha : a ∈ stdSimplex ℝ (Fin n)) (N : ℕ) (hN : 0 < N) :
    ∃ c : Fin n → Fin (N + 1), 0 < count c ∧
      F (point v (weights c)) ≤ F (point v a) +
        (∑ i, |F (v i) - F (point v a)|) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- Round up so the excess in every coordinate is nonnegative and smaller than one.
  let c (i : Fin n) : Fin (N + 1) :=
    ⟨⌈(N : ℝ) * a i⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.mpr (by
      simpa using mul_le_mul_of_nonneg_left (mem_Icc_of_mem_stdSimplex ha i).2 hN'.le))⟩
  have hceil (i : Fin n) : (N : ℝ) * a i ≤ ((c i).val : ℝ) := Nat.le_ceil _
  have hceil' (i : Fin n) : ((c i).val : ℝ) < (N : ℝ) * a i + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hN'.le (ha.1 i))
  let C : ℝ := count c
  have hcast : (∑ i, ((c i).val : ℝ)) = C := by simp [C, count]
  have hNC : (N : ℝ) ≤ C := by
    calc
      (N : ℝ) = ∑ i, (N : ℝ) * a i := by rw [← mul_sum, ha.2, mul_one]
      _ ≤ C := hcast ▸ sum_le_sum fun i _ => hceil i
  have hC : 0 < C := hN'.trans_le hNC
  have hc : 0 < count c := Nat.cast_pos.mp hC
  refine ⟨c, hc, ?_⟩
  let e (i : Fin n) : ℝ := (((c i).val : ℝ) - (N : ℝ) * a i) / C
  have he0 i : 0 ≤ e i := div_nonneg (sub_nonneg.mpr (hceil i)) hC.le
  have he1 i : e i ≤ 1 / (N : ℝ) :=
    (div_le_div_of_nonneg_right (by linarith [hceil' i]) hC.le).trans
      (one_div_le_one_div_of_le hN' hNC)
  have hdecomp (i : Fin n) : weights c i = ((N : ℝ) / C) * a i + e i := by
    change ((c i).val : ℝ) / C = _
    dsimp only [e]
    ring
  have hsum : (N : ℝ) / C + ∑ i, e i = 1 := by
    have hw := (grid_mem_simplex c hc).2
    simp_rw [hdecomp] at hw
    rwa [sum_add_distrib, ← mul_sum, ha.2, mul_one] at hw
  -- The rounded point is a convex combination of the original point and the vertices.
  have hpoint : point v (weights c) =
      ((N : ℝ) / C) • point v a + ∑ i, e i • v i := by
    simp only [point, hdecomp, add_smul, sum_add_distrib, mul_smul, ← smul_sum]
  have haS : point v a ∈ S := hF.1.sum_mem (fun i _ => ha.1 i) ha.2 (fun i _ => hv i)
  rw [hpoint]
  calc
    _ ≤ ((N : ℝ) / C) * F (point v a) + ∑ i, e i * F (v i) :=
      hF.map_add_sum_le (fun i _ => he0 i) hsum (fun i _ => hv i)
        (div_nonneg hN'.le hC.le) haS
    _ = F (point v a) + ∑ i, e i * (F (v i) - F (point v a)) := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul]
      linear_combination F (point v a) * hsum
    _ ≤ _ := by
      rw [add_le_add_iff_left]
      rw [div_eq_mul_inv, sum_mul]
      apply sum_le_sum
      intro i _
      calc
        _ ≤ e i * |F (v i) - F (point v a)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (he0 i)
        _ ≤ |F (v i) - F (point v a)| * (N : ℝ)⁻¹ := by
          rw [mul_comm |F (v i) - F (point v a)|, ← one_div]
          exact mul_le_mul_of_nonneg_right (he1 i) (abs_nonneg _)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_161087.main := by
  intro m n S φ v y g hφ hv _ _
  dsimp only
  let D (x : Space m) := φ x - φ y - g (x - y)
  have hD : ConvexOn ℝ S D := by
    refine ⟨hφ.1, ?_⟩
    intro x hx z hz u w hu hw huw
    have h := hφ.convexOn.2 hx hz hu hw huw
    have hconst : (u + w) * (g y - φ y) = g y - φ y := by rw [huw, one_mul]
    simp only [D, map_sub, map_add, map_smul, smul_eq_mul] at h ⊢
    nlinarith only [h, hconst]
  intro a ha
  refine ⟨⟨?_, ?_⟩, OMA.exists_rounded hD v hv a ha⟩
  · intro h N c hc
    exact h _ (OMA.grid_mem_simplex c hc)
  · intro h b hb
    change D (point v a) ≤ D (point v b)
    by_contra! hlt
    let gap := D (point v a) - D (point v b)
    let E := ∑ i, |D (v i) - D (point v b)|
    have hgap : 0 < gap := sub_pos.mpr hlt
    obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (E / gap))
    have hN' : (0 : ℝ) < N := (le_max_left _ _).trans_lt hN
    obtain ⟨c, hc, hbound⟩ := OMA.exists_rounded hD v hv b hb N (by exact_mod_cast hN')
    have hsmall : E / (N : ℝ) < gap := by
      apply (div_lt_iff₀ hN').mpr
      rw [mul_comm gap]
      exact (div_lt_iff₀ hgap).mp ((le_max_right _ _).trans_lt hN)
    have hmin : D (point v a) ≤ D (point v (weights c)) := h N c hc
    change D (point v (weights c)) ≤ D (point v b) + E / N at hbound
    dsimp only [gap] at hsmall
    linarith
