import OMAStatements.S_mo_248921

namespace OMA.P_mo_248921

open OMA.S_mo_248921
open scoped BigOperators

private lemma l1_le_sqrt_mul_l2 {n : ℕ} (v : Fin n → ℝ) :
    l1 v ≤ Real.sqrt n * l2 v := by
  unfold l1 l2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ)) (fun i => |v i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hlhs : 0 ≤ ∑ i : Fin n, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hrhs : 0 ≤ Real.sqrt n * Real.sqrt (∑ i : Fin n, v i ^ 2) := by positivity
  rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
  exact Real.le_sqrt_of_sq_le hcs

theorem solution : type_of% @OMA.S_mo_248921.main := by
  intro n a u v t _ ha ht ⟨huv, hopt⟩
  set x := l1 u
  set y := l2 v
  set η := l1 a - (x + t * y)
  have hy_nonneg : 0 ≤ y := Real.sqrt_nonneg _
  -- 0 ≤ η by testing w = 0
  have hη0 : 0 ≤ η := by
    have h0 := hopt 0
    have hl2_0 : l2 (0 : Fin n → ℝ) = 0 := by simp [l2]
    rw [sub_zero, hl2_0, mul_zero, add_zero] at h0
    linarith
  -- η ≤ (√n - t) * y by triangle inequality + Cauchy-Schwarz
  have hη_le : η ≤ (Real.sqrt n - t) * y := by
    have htri : l1 a ≤ l1 u + l1 v := by
      unfold l1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : u i + v i = a i := congrFun huv i
      rw [← hi]
      exact abs_add_le (u i) (v i)
    have hcs := l1_le_sqrt_mul_l2 v
    linarith
  refine ⟨⟨hη0, hη_le⟩, ?_, ?_⟩
  · intro δ hδ hδa
    let w : Fin n → ℝ := fun _ => δ
    have hw := hopt w
    have hl1_aw : l1 (a - w) = l1 a - (n : ℝ) * δ := by
      unfold l1
      have h1 : ∑ i : Fin n, |(a - w) i| = ∑ i : Fin n, (a i - δ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.sub_apply, w]
        exact abs_of_nonneg (sub_nonneg.mpr (hδa i))
      have h2 : ∑ i : Fin n, |a i| = ∑ i : Fin n, a i := by
        refine Finset.sum_congr rfl fun i _ => abs_of_pos (ha i)
      rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hl2_w : l2 w = Real.sqrt n * δ := by
      unfold l2
      simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ]
    rw [hl1_aw, hl2_w] at hw
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hEq : (Real.sqrt n - t) * (Real.sqrt n * δ) = (n : ℝ) * δ - t * (Real.sqrt n * δ) := by
      calc (Real.sqrt n - t) * (Real.sqrt n * δ)
          = (Real.sqrt n * Real.sqrt n) * δ - t * (Real.sqrt n * δ) := by ring
        _ = (n : ℝ) * δ - t * (Real.sqrt n * δ) := by rw [hsq]
    linarith
  · intro hlt
    have hy0 : y = 0 := by nlinarith
    have hη_zero : η = 0 := by nlinarith
    have hx : x = l1 a := by
      have : η = l1 a - (x + t * y) := rfl
      rw [hy0, mul_zero, add_zero] at this
      linarith
    exact ⟨hx, hy0⟩

end OMA.P_mo_248921

theorem OMA.solution : type_of% @OMA.S_mo_248921.main :=
  OMA.P_mo_248921.solution
