import OMAStatements.S_mo_207516

/-!
# Disproof for MathOverflow 207516

All three conjectures fail in dimension `n = 2` with `i = j = 1` using orthogonal
rank-1 projections / coordinate segments.

1. Take `A = diag(1, 0)`, `A' = diag(0, 1)`, `B = diag(0, 1)`, `B' = diag(1, 0)`.
   These matrices are symmetric and positive semidefinite. For `a ∈ [0, 1]`,
   `a A + (1 - a) A' = diag(a, 1 - a)` and `a B + (1 - a) B' = diag(1 - a, a)`,
   giving `D(diag(a, 1 - a), diag(1 - a, a)) = (a^2 + (1 - a)^2) / 2`.
   Thus `h(0) = h(1) = (1/2)^{1/2} > 1/2 = (1/4)^{1/2} = h(1/2)`, violating concavity.
2. For mixed volumes, take `K = L' = [0, 1] × {0}` and `K' = L = {0} × [0, 1]`.
   These are convex bodies in `ℝ²`. For `a ∈ [0, 1]`,
   `a K + (1 - a) K' = [0, a] × [0, 1 - a]` and `a L + (1 - a) L' = [0, 1 - a] × [0, a]`,
   whose Minkowski sum is `[0, 1] × [0, 1]`. Hence
   `V(a K + (1 - a) K', a L + (1 - a) L') = (1 - 2 a (1 - a)) / 2 = (a^2 + (1 - a)^2) / 2`,
   again giving `h(0) = h(1) = (1/2)^{1/2} > 1/2 = h(1/2)`.
-/

namespace OMA.S_mo_207516_Proof

open scoped Pointwise
open OMA.S_mo_207516 (mixedDisc mixedVol fill DiscConcave IsBody VolConcave)

private lemma rpow_half_not_concave (f : ℝ → ℝ)
    (h0 : f 0 = (1 / 2 : ℝ) ^ (1 / 2 : ℝ))
    (h1 : f 1 = (1 / 2 : ℝ) ^ (1 / 2 : ℝ))
    (hh : f (1 / 2) = (1 / 4 : ℝ) ^ (1 / 2 : ℝ))
    (hc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f) : False := by
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmem1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hineq := hc.2 hmem0 hmem1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
  rw [hmid, h0, h1, hh] at hineq
  simp only [smul_eq_mul] at hineq
  have hlt : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma mixedDisc_two_diag (a0 a1 b0 b1 : ℝ)
    (C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    mixedDisc 2 (fill 2 1 1 (Matrix.diagonal ![a0, a1]) (Matrix.diagonal ![b0, b1]) C) =
      (a0 * b1 + b0 * a1) / 2 := by
  unfold mixedDisc
  have hfill0 : fill 2 1 1 (Matrix.diagonal ![a0, a1]) (Matrix.diagonal ![b0, b1]) C 0 =
      Matrix.diagonal ![a0, a1] := by
    simp [fill]
  have hfill1 : fill 2 1 1 (Matrix.diagonal ![a0, a1]) (Matrix.diagonal ![b0, b1]) C 1 =
      Matrix.diagonal ![b0, b1] := by
    simp [fill]
  rw [Fin.sum_univ_two, hfill0, hfill1]
  have hm : (Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => (1 : ℕ))) =
      Finsupp.single 0 1 + Finsupp.single 1 1 := by
    ext i
    fin_cases i <;> simp
  rw [hm]
  set X0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
  set X1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  set M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
    X0 • (Matrix.diagonal ![a0, a1]).map MvPolynomial.C +
      X1 • (Matrix.diagonal ![b0, b1]).map MvPolynomial.C
  have hM00 : M 0 0 = MvPolynomial.C a0 * X0 + MvPolynomial.C b0 * X1 := by
    simp [M, mul_comm]
  have hM01 : M 0 1 = 0 := by simp [M]
  have hM10 : M 1 0 = 0 := by simp [M]
  have hM11 : M 1 1 = MvPolynomial.C a1 * X0 + MvPolynomial.C b1 * X1 := by
    simp [M, mul_comm]
  have hdet : Matrix.det M =
      MvPolynomial.C (a0 * a1) * (X0 * X0) +
        MvPolynomial.C (a0 * b1 + b0 * a1) * (X0 * X1) +
        MvPolynomial.C (b0 * b1) * (X1 * X1) := by
    rw [Matrix.det_fin_two, hM00, hM01, hM10, hM11]
    simp only [map_add, map_mul]
    ring
  rw [hdet]
  have hX (i : Fin 2) :
      MvPolynomial.X i = MvPolynomial.monomial (Finsupp.single i 1) (1 : ℝ) := rfl
  have hX00 : X0 * X0 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℝ) := by
    rw [show X0 = MvPolynomial.X 0 from rfl, hX 0, MvPolynomial.monomial_mul, one_mul,
      ← Finsupp.single_add]
  have hX01 : X0 * X1 =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℝ) := by
    rw [show X0 = MvPolynomial.X 0 from rfl, show X1 = MvPolynomial.X 1 from rfl,
      hX 0, hX 1, MvPolynomial.monomial_mul, one_mul]
  have hX11 : X1 * X1 = MvPolynomial.monomial (Finsupp.single 1 2) (1 : ℝ) := by
    rw [show X1 = MvPolynomial.X 1 from rfl, hX 1, MvPolynomial.monomial_mul, one_mul,
      ← Finsupp.single_add]
  have hne00 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
    intro h
    have := DFunLike.congr_fun h 0
    simp at this
  have hne11 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
    intro h
    have := DFunLike.congr_fun h 1
    simp at this
  rw [hX00, hX01, hX11]
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
    if_neg hne00, if_pos rfl, if_neg hne11]
  norm_num

private lemma mat_mix_A (a : ℝ) :
    a • (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 - a) • Matrix.diagonal ![0, 1] = Matrix.diagonal ![a, 1 - a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma mat_mix_B (a : ℝ) :
    a • (Matrix.diagonal ![0, 1] : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 - a) • Matrix.diagonal ![1, 0] = Matrix.diagonal ![1 - a, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma not_discConcave_of_mem
    {P : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Prop}
    (h1 : P 2 (Matrix.diagonal ![1, 0]))
    (h2 : P 2 (Matrix.diagonal ![0, 1]))
    (h0 : P 2 0) : ¬ DiscConcave P := by
  intro hConc
  have hc := hConc 2 1 1 le_rfl le_rfl (by decide)
    (Matrix.diagonal ![1, 0]) (Matrix.diagonal ![0, 1])
    (Matrix.diagonal ![0, 1]) (Matrix.diagonal ![1, 0])
    (fun _ => 0) h1 h2 h2 h1 (fun _ => h0)
  let g : ℝ → ℝ := fun a =>
    (mixedDisc 2 (fill 2 1 1
      (a • Matrix.diagonal ![1, 0] + (1 - a) • Matrix.diagonal ![0, 1])
      (a • Matrix.diagonal ![0, 1] + (1 - a) • Matrix.diagonal ![1, 0])
      (fun _ => 0))) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ))
  change ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) g at hc
  have hval : ∀ a : ℝ,
      g a = ((a * a + (1 - a) * (1 - a)) / 2) ^ (1 / 2 : ℝ) := by
    intro a
    dsimp only [g]
    rw [mat_mix_A, mat_mix_B, mixedDisc_two_diag]
    norm_num
  have hval0 : g 0 = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by rw [hval]; norm_num
  have hval1 : g 1 = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by rw [hval]; norm_num
  have hvalh : g (1 / 2) = (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by rw [hval]; norm_num
  exact rpow_half_not_concave g hval0 hval1 hvalh hc

private def box (u : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  Set.univ.pi (fun k => Set.Icc 0 (u k))

private lemma box_nonempty {u : Fin 2 → ℝ} (hu : ∀ k, 0 ≤ u k) : (box u).Nonempty :=
  ⟨0, fun k _ => ⟨le_rfl, hu k⟩⟩

private lemma box_isBody {u : Fin 2 → ℝ} (hu : ∀ k, 0 ≤ u k) : IsBody 2 (box u) :=
  ⟨box_nonempty hu, isCompact_univ_pi (fun _ => isCompact_Icc),
    convex_pi (fun _ _ => convex_Icc _ _)⟩

private lemma box_zero : box 0 = (0 : Set (Fin 2 → ℝ)) := by
  ext x
  simp only [box, Set.mem_pi, Set.mem_univ, forall_true_left, Pi.zero_apply, Set.mem_Icc,
    Set.mem_zero]
  constructor
  · intro h
    ext k
    exact le_antisymm (h k).2 (h k).1
  · rintro rfl k
    exact ⟨le_rfl, le_rfl⟩

private lemma smul_box {c : ℝ} (hc : 0 ≤ c) {u : Fin 2 → ℝ} (hu : ∀ k, 0 ≤ u k) :
    c • box u = box (fun k => c * u k) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ k _
    exact ⟨mul_nonneg hc (hy k trivial).1, mul_le_mul_of_nonneg_left (hy k trivial).2 hc⟩
  · intro hx
    rcases hc.eq_or_lt with rfl | hpos
    · refine ⟨0, fun k _ => ⟨le_rfl, hu k⟩, ?_⟩
      ext k
      have hk := hx k trivial
      simp only [zero_mul, Set.mem_Icc] at hk
      simp [le_antisymm hk.2 hk.1]
    · refine ⟨c⁻¹ • x, fun k _ => ?_, smul_inv_smul₀ hpos.ne' x⟩
      have hk := hx k trivial
      exact ⟨mul_nonneg (inv_nonneg.2 hc) hk.1,
        by calc c⁻¹ * x k ≤ c⁻¹ * (c * u k) := mul_le_mul_of_nonneg_left hk.2 (inv_nonneg.2 hc)
          _ = u k := inv_mul_cancel_left₀ hpos.ne' (u k)⟩

private lemma box_add {u v : Fin 2 → ℝ} (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) :
    box u + box v = box (fun k => u k + v k) := by
  ext x
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩ k _
    exact ⟨add_nonneg (hy k trivial).1 (hz k trivial).1,
      add_le_add (hy k trivial).2 (hz k trivial).2⟩
  · intro hx
    refine ⟨fun k => min (x k) (u k), fun k _ => ⟨le_min (hx k trivial).1 (hu k), min_le_right _ _⟩,
      fun k => x k - min (x k) (u k), fun k _ => ?_, ?_⟩
    · have hk := hx k trivial
      dsimp only [Set.mem_Icc]
      rcases le_total (x k) (u k) with hle | hle
      · rw [min_eq_left hle, sub_self]
        exact ⟨le_rfl, hv k⟩
      · rw [min_eq_right hle]
        exact ⟨sub_nonneg.2 hle, by linarith [hk.2]⟩
    · ext k
      simp

private lemma volume_box {u : Fin 2 → ℝ} (hu : ∀ k, 0 ≤ u k) :
    (MeasureTheory.volume (box u)).toReal = u 0 * u 1 := by
  change (MeasureTheory.volume (Set.univ.pi (fun k : Fin 2 => Set.Icc 0 (u k)))).toReal = u 0 * u 1
  rw [MeasureTheory.volume_pi_pi]
  simp only [Fin.prod_univ_two, Real.volume_Icc, sub_zero, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hu 0), ENNReal.toReal_ofReal (hu 1)]

private lemma mixedVol_two_box (u v : Fin 2 → ℝ) (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (C : Fin 2 → Set (Fin 2 → ℝ)) :
    mixedVol 2 (fill 2 1 1 (box u) (box v) C) =
      (u 0 * v 1 + v 0 * u 1) / 2 := by
  unfold mixedVol
  have hpow : (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  rw [hpow]
  have hf0 : fill 2 1 1 (box u) (box v) C 0 = box u := by simp [fill]
  have hf1 : fill 2 1 1 (box u) (box v) C 1 = box v := by simp [fill]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.sum_empty, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
    hf0, hf1, ← box_zero, box_add hu hv, Finset.card_empty, Finset.card_singleton]
  have hcard : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  have huv : ∀ k, 0 ≤ u k + v k := fun k => add_nonneg (hu k) (hv k)
  rw [hcard, volume_box (u := (0 : Fin 2 → ℝ)) (fun _ => le_rfl),
    volume_box hu, volume_box hv, volume_box huv]
  norm_num
  ring

private lemma box_mix_A {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a • box ![1, 0] + (1 - a) • box ![0, 1] = box ![a, 1 - a] := by
  have hu1 : ∀ k : Fin 2, 0 ≤ (![1, 0] : Fin 2 → ℝ) k := fun k => by fin_cases k <;> norm_num
  have hu2 : ∀ k : Fin 2, 0 ≤ (![0, 1] : Fin 2 → ℝ) k := fun k => by fin_cases k <;> norm_num
  rw [smul_box ha0 hu1, smul_box (sub_nonneg.2 ha1) hu2,
    box_add (fun k => mul_nonneg ha0 (hu1 k)) (fun k => mul_nonneg (sub_nonneg.2 ha1) (hu2 k))]
  congr 1
  ext k
  fin_cases k <;> simp

private lemma box_mix_B {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a • box ![0, 1] + (1 - a) • box ![1, 0] = box ![1 - a, a] := by
  have hu1 : ∀ k : Fin 2, 0 ≤ (![0, 1] : Fin 2 → ℝ) k := fun k => by fin_cases k <;> norm_num
  have hu2 : ∀ k : Fin 2, 0 ≤ (![1, 0] : Fin 2 → ℝ) k := fun k => by fin_cases k <;> norm_num
  rw [smul_box ha0 hu1, smul_box (sub_nonneg.2 ha1) hu2,
    box_add (fun k => mul_nonneg ha0 (hu1 k)) (fun k => mul_nonneg (sub_nonneg.2 ha1) (hu2 k))]
  congr 1
  ext k
  fin_cases k <;> simp

private lemma not_volConcave : ¬ VolConcave := by
  intro hConc
  have hu1 : ∀ k : Fin 2, 0 ≤ (![1, 0] : Fin 2 → ℝ) k := fun k => by fin_cases k <;> norm_num
  have hu2 : ∀ k : Fin 2, 0 ≤ (![0, 1] : Fin 2 → ℝ) k := fun k => by fin_cases k <;> norm_num
  have hc := hConc 2 1 1 le_rfl le_rfl (by decide)
    (box ![1, 0]) (box ![0, 1]) (box ![0, 1]) (box ![1, 0]) (fun _ => box 0)
    (box_isBody hu1) (box_isBody hu2) (box_isBody hu2) (box_isBody hu1)
    (fun _ => box_isBody (fun _ => le_rfl))
  let g : ℝ → ℝ := fun a =>
    (mixedVol 2 (fill 2 1 1
      (a • box ![1, 0] + (1 - a) • box ![0, 1])
      (a • box ![0, 1] + (1 - a) • box ![1, 0])
      (fun _ => box 0))) ^ ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ))
  change ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) g at hc
  have hval : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      g a = ((a * a + (1 - a) * (1 - a)) / 2) ^ (1 / 2 : ℝ) := by
    intro a ha0 ha1
    dsimp only [g]
    rw [box_mix_A ha0 ha1, box_mix_B ha0 ha1,
      mixedVol_two_box _ _ (fun k => by fin_cases k <;> simp [ha0, sub_nonneg.2 ha1])
        (fun k => by fin_cases k <;> simp [ha0, sub_nonneg.2 ha1])]
    norm_num
  have hval0 : g 0 = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by rw [hval 0 le_rfl zero_le_one]; norm_num
  have hval1 : g 1 = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by rw [hval 1 zero_le_one le_rfl]; norm_num
  have hvalh : g (1 / 2) = (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hval (1 / 2) (by norm_num) (by norm_num)]
    norm_num
  exact rpow_half_not_concave g hval0 hval1 hvalh hc

end OMA.S_mo_207516_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207516.main) := by
  rintro (hSymm | hPSD | hVol)
  · refine OMA.S_mo_207516_Proof.not_discConcave_of_mem ?_ ?_ ?_ hSymm
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; simp
  · refine OMA.S_mo_207516_Proof.not_discConcave_of_mem ?_ ?_ Matrix.PosSemidef.zero hPSD
    · exact Matrix.PosSemidef.diagonal (fun i => by fin_cases i <;> norm_num)
    · exact Matrix.PosSemidef.diagonal (fun i => by fin_cases i <;> norm_num)
  · exact OMA.S_mo_207516_Proof.not_volConcave hVol
