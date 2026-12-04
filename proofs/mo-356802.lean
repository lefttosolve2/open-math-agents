import OMAStatements.S_mo_356802
import Mathlib

-- Credit: @Oceanswave
/-! We refute any linear lower bound `c * N ≤ confNorm x` under `F x ≤ 1` using an `m × m`
square lattice of `N = m^2` points in `ℝ²` with spacing `s = 4 / √m`. For each lattice point,
the sum of inverse squared distances to all other lattice points is at most `(6 m) / s^2 < m^2`,
yielding `F x ≤ 1`, while `confNorm x ≤ √(32 m^3) = o(m^2)`. -/

namespace OMA.S_mo_356802_Proof

private def natDiff (x y : ℕ) : ℕ :=
  if x ≤ y then y - x else x - y

private lemma natDiff_cast_sq (x y : ℕ) :
    ((natDiff x y : ℕ) : ℝ) ^ 2 = ((x : ℝ) - (y : ℝ)) ^ 2 := by
  unfold natDiff
  split_ifs with h
  · rw [Nat.cast_sub h]
    ring
  · rw [Nat.cast_sub (by omega)]

private lemma natDiff_le_bounds {x y d : ℕ} (h : natDiff x y ≤ d) :
    y - d ≤ x ∧ x ≤ y + d := by
  unfold natDiff at h
  split_ifs at h <;> omega

private lemma grid_half_bound (m : ℕ) (a b : Fin m) :
    ∑ a' : Fin m, ∑ b' : Fin m,
      (if a' ≠ a ∧ natDiff b'.val b.val ≤ natDiff a'.val a.val
       then (((a' : ℝ) - (a : ℝ)) ^ 2 + ((b' : ℝ) - (b : ℝ)) ^ 2)⁻¹ else 0) ≤
      3 * (m : ℝ) := by
  have houter :
      ∑ a' : Fin m, ∑ b' : Fin m,
        (if a' ≠ a ∧ natDiff b'.val b.val ≤ natDiff a'.val a.val
         then (((a' : ℝ) - (a : ℝ)) ^ 2 + ((b' : ℝ) - (b : ℝ)) ^ 2)⁻¹ else 0) ≤
      (Finset.univ : Finset (Fin m)).card • (3 : ℝ) := by
    refine Finset.sum_le_card_nsmul _ _ _ fun a' _ => ?_
    by_cases ha : a' = a
    · have hzero :
          ∑ b' : Fin m,
            (if a' ≠ a ∧ natDiff b'.val b.val ≤ natDiff a'.val a.val
             then (((a' : ℝ) - (a : ℝ)) ^ 2 + ((b' : ℝ) - (b : ℝ)) ^ 2)⁻¹ else 0) = 0 := by
        refine Finset.sum_eq_zero fun b' _ => ?_
        simp [ha]
      rw [hzero]
      norm_num
    · let d : ℕ := natDiff a'.val a.val
      have ha_val : a'.val ≠ a.val := Fin.val_injective.ne ha
      have hd_pos : 1 ≤ d := by
        dsimp only [d]
        unfold natDiff
        split_ifs <;> omega
      have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hd_sq : ((a' : ℝ) - (a : ℝ)) ^ 2 = (d : ℝ) ^ 2 := (natDiff_cast_sq a'.val a.val).symm
      let T : Finset (Fin m) :=
        Finset.univ.filter fun b' : Fin m => natDiff b'.val b.val ≤ d
      have hrew :
          ∑ b' : Fin m,
            (if a' ≠ a ∧ natDiff b'.val b.val ≤ d
             then (((a' : ℝ) - (a : ℝ)) ^ 2 + ((b' : ℝ) - (b : ℝ)) ^ 2)⁻¹ else 0) =
          ∑ b' ∈ T, (((a' : ℝ) - (a : ℝ)) ^ 2 + ((b' : ℝ) - (b : ℝ)) ^ 2)⁻¹ := by
        dsimp only [T]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b' _ => ?_
        simp [ha]
      rw [hrew]
      have hsum_le :
          ∑ b' ∈ T, (((a' : ℝ) - (a : ℝ)) ^ 2 + ((b' : ℝ) - (b : ℝ)) ^ 2)⁻¹ ≤
            T.card • ((d : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_card_nsmul _ _ _ fun b' _ => ?_
        rw [hd_sq]
        exact inv_anti₀ (by positivity) (by nlinarith)
      have hsub : T.image Fin.val ⊆ Finset.Icc (b.val - d) (b.val + d) := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨b', hb', rfl⟩
        rw [Finset.mem_filter] at hb'
        rw [Finset.mem_Icc]
        exact natDiff_le_bounds hb'.2
      have hcard : T.card ≤ 3 * d := by
        calc T.card = (T.image Fin.val).card :=
              (Finset.card_image_of_injective T Fin.val_injective).symm
          _ ≤ (Finset.Icc (b.val - d) (b.val + d)).card := Finset.card_le_card hsub
          _ = b.val + d + 1 - (b.val - d) := Nat.card_Icc _ _
          _ ≤ 3 * d := by omega
      have hcardR : (T.card : ℝ) ≤ 3 * (d : ℝ) := by exact_mod_cast hcard
      have hmul : (T.card : ℝ) * ((d : ℝ) ^ 2)⁻¹ ≤ (3 * (d : ℝ)) * ((d : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hcardR (by positivity)
      have hd0 : (d : ℝ) ≠ 0 := by linarith
      have hsimp : (3 * (d : ℝ)) * ((d : ℝ) ^ 2)⁻¹ = 3 / (d : ℝ) := by
        rw [sq, mul_inv, ← mul_assoc, mul_assoc (3 : ℝ), mul_inv_cancel₀ hd0, mul_one,
          div_eq_mul_inv]
      have hdiv : 3 / (d : ℝ) ≤ 3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      rw [nsmul_eq_mul] at hsum_le
      linarith
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at houter
  linarith

private lemma grid_inner_bound (m : ℕ) (a b : Fin m) :
    ∑ q ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun q => q ≠ (a, b)),
      (((q.1 : ℝ) - (a : ℝ)) ^ 2 + ((q.2 : ℝ) - (b : ℝ)) ^ 2)⁻¹ ≤ 6 * (m : ℝ) := by
  rw [Finset.sum_filter]
  have hpoint : ∀ q : Fin m × Fin m,
      (if q ≠ (a, b) then (((q.1 : ℝ) - (a : ℝ)) ^ 2 + ((q.2 : ℝ) - (b : ℝ)) ^ 2)⁻¹ else 0) ≤
      (if q.1 ≠ a ∧ natDiff q.2.val b.val ≤ natDiff q.1.val a.val
       then (((q.1 : ℝ) - (a : ℝ)) ^ 2 + ((q.2 : ℝ) - (b : ℝ)) ^ 2)⁻¹ else 0) +
      (if q.2 ≠ b ∧ natDiff q.1.val a.val ≤ natDiff q.2.val b.val
       then (((q.1 : ℝ) - (a : ℝ)) ^ 2 + ((q.2 : ℝ) - (b : ℝ)) ^ 2)⁻¹ else 0) := by
    intro q
    have hnn : 0 ≤ (((q.1 : ℝ) - (a : ℝ)) ^ 2 + ((q.2 : ℝ) - (b : ℝ)) ^ 2)⁻¹ := by positivity
    by_cases hq : q = (a, b)
    · simp [hq]
    · have hne : q.1 ≠ a ∨ q.2 ≠ b := by
        by_contra h
        push Not at h
        exact hq (Prod.ext h.1 h.2)
      have hdich :
          (q.1 ≠ a ∧ natDiff q.2.val b.val ≤ natDiff q.1.val a.val) ∨
          (q.2 ≠ b ∧ natDiff q.1.val a.val ≤ natDiff q.2.val b.val) := by
        rcases hne with h1 | h2
        · by_cases hle : natDiff q.2.val b.val ≤ natDiff q.1.val a.val
          · exact Or.inl ⟨h1, hle⟩
          · right
            refine ⟨fun h2 => ?_, by omega⟩
            have h0 : natDiff q.2.val b.val = 0 := by
              rw [h2]
              unfold natDiff
              simp
            omega
        · by_cases hle : natDiff q.1.val a.val ≤ natDiff q.2.val b.val
          · exact Or.inr ⟨h2, hle⟩
          · left
            refine ⟨fun h1 => ?_, by omega⟩
            have h0 : natDiff q.1.val a.val = 0 := by
              rw [h1]
              unfold natDiff
              simp
            omega
      rw [if_pos hq]
      rcases hdich with hL | hR
      · rw [if_pos hL]
        split_ifs <;> linarith
      · rw [if_pos hR]
        split_ifs <;> linarith
  have hsum :
      ∑ q : Fin m × Fin m,
        (if q ≠ (a, b) then (((q.1 : ℝ) - (a : ℝ)) ^ 2 + ((q.2 : ℝ) - (b : ℝ)) ^ 2)⁻¹ else 0) ≤
      (∑ q : Fin m × Fin m,
        (if q.1 ≠ a ∧ natDiff q.2.val b.val ≤ natDiff q.1.val a.val
         then (((q.1 : ℝ) - (a : ℝ)) ^ 2 + ((q.2 : ℝ) - (b : ℝ)) ^ 2)⁻¹ else 0)) +
      (∑ q : Fin m × Fin m,
        (if q.2 ≠ b ∧ natDiff q.1.val a.val ≤ natDiff q.2.val b.val
         then (((q.1 : ℝ) - (a : ℝ)) ^ 2 + ((q.2 : ℝ) - (b : ℝ)) ^ 2)⁻¹ else 0)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q _ => hpoint q
  have h1 :
      ∑ q : Fin m × Fin m,
        (if q.1 ≠ a ∧ natDiff q.2.val b.val ≤ natDiff q.1.val a.val
         then (((q.1 : ℝ) - (a : ℝ)) ^ 2 + ((q.2 : ℝ) - (b : ℝ)) ^ 2)⁻¹ else 0) ≤
      3 * (m : ℝ) := by
    rw [Fintype.sum_prod_type]
    exact grid_half_bound m a b
  have h2 :
      ∑ q : Fin m × Fin m,
        (if q.2 ≠ b ∧ natDiff q.1.val a.val ≤ natDiff q.2.val b.val
         then (((q.1 : ℝ) - (a : ℝ)) ^ 2 + ((q.2 : ℝ) - (b : ℝ)) ^ 2)⁻¹ else 0) ≤
      3 * (m : ℝ) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hcomm :
        (∑ b' : Fin m, ∑ a' : Fin m,
          if b' ≠ b ∧ natDiff a'.val a.val ≤ natDiff b'.val b.val
          then (((a' : ℝ) - (a : ℝ)) ^ 2 + ((b' : ℝ) - (b : ℝ)) ^ 2)⁻¹ else 0) =
        ∑ b' : Fin m, ∑ a' : Fin m,
          if b' ≠ b ∧ natDiff a'.val a.val ≤ natDiff b'.val b.val
          then (((b' : ℝ) - (b : ℝ)) ^ 2 + ((a' : ℝ) - (a : ℝ)) ^ 2)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ => ?_
      rw [add_comm (((a' : ℝ) - (a : ℝ)) ^ 2)]
    rw [hcomm]
    exact grid_half_bound m b a
  linarith

end OMA.S_mo_356802_Proof

theorem OMA.solution : type_of% @OMA.S_mo_356802.main := by
  rintro ⟨c, hc, N₀, hN₀⟩
  let m : ℕ := max (max N₀ 1) (Nat.ceil (32 / c ^ 2) + 1)
  have hm1 : 1 ≤ m := le_trans (le_max_right N₀ 1) (le_max_left _ _)
  have hmN₀ : N₀ ≤ m := le_trans (le_max_left N₀ 1) (le_max_left _ _)
  have hm_sq : N₀ ≤ m * m := le_trans hmN₀ (Nat.le_mul_self m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_gt : 32 / c ^ 2 < (m : ℝ) := by
    have h1 : 32 / c ^ 2 ≤ (Nat.ceil (32 / c ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (32 / c ^ 2) + 1 ≤ m := le_max_right _ _
    have h2R : (Nat.ceil (32 / c ^ 2) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h2
    linarith
  let s : ℝ := 4 / Real.sqrt (m : ℝ)
  have hs_pos : 0 < s := div_pos (by norm_num) (Real.sqrt_pos.mpr hm_pos)
  have hs_sq : s ^ 2 = 16 / (m : ℝ) := by
    dsimp only [s]
    rw [div_pow, Real.sq_sqrt (le_of_lt hm_pos)]
    norm_num
  let x : Fin (m * m) → EuclideanSpace ℝ (Fin 2) := fun i =>
    let p := finProdFinEquiv.symm i
    (s * (p.1 : ℝ)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (s * (p.2 : ℝ)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hx0 : ∀ i : Fin (m * m), x i 0 = s * ((finProdFinEquiv.symm i).1 : ℝ) := by
    intro i
    simp [x, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply]
  have hx1 : ∀ i : Fin (m * m), x i 1 = s * ((finProdFinEquiv.symm i).2 : ℝ) := by
    intro i
    simp [x, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply]
  have hx_inj : Function.Injective x := by
    intro i j hij
    have h0 : x i 0 = x j 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hij
    have h1 : x i 1 = x j 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hij
    rw [hx0, hx0] at h0
    rw [hx1, hx1] at h1
    have hp1R : ((finProdFinEquiv.symm i).1 : ℝ) = ((finProdFinEquiv.symm j).1 : ℝ) :=
      mul_left_cancel₀ (ne_of_gt hs_pos) h0
    have hp2R : ((finProdFinEquiv.symm i).2 : ℝ) = ((finProdFinEquiv.symm j).2 : ℝ) :=
      mul_left_cancel₀ (ne_of_gt hs_pos) h1
    have hp1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 :=
      Fin.ext (Nat.cast_injective hp1R)
    have hp2 : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 :=
      Fin.ext (Nat.cast_injective hp2R)
    exact finProdFinEquiv.symm.injective (Prod.ext hp1 hp2)
  have hdiff : ∀ i j : Fin (m * m),
      ‖x i - x j‖ ^ 2 =
        s ^ 2 * ((((finProdFinEquiv.symm j).1 : ℝ) - ((finProdFinEquiv.symm i).1 : ℝ)) ^ 2 +
          (((finProdFinEquiv.symm j).2 : ℝ) - ((finProdFinEquiv.symm i).2 : ℝ)) ^ 2) := by
    intro i j
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply,
      hx0, hx0, hx1, hx1]
    ring
  have hFx : OMA.S_mo_356802.F x ≤ 1 := by
    unfold OMA.S_mo_356802.F
    have hinner : ∀ i : Fin (m * m),
        ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖x i - x j‖ ^ 2)⁻¹ ≤ (m : ℝ) ^ 2 := by
      intro i
      rw [Finset.sum_filter, ← Equiv.sum_comp finProdFinEquiv]
      have hterm : ∀ q : Fin m × Fin m,
          (if finProdFinEquiv q ≠ i then (‖x i - x (finProdFinEquiv q)‖ ^ 2)⁻¹ else 0) =
          (s ^ 2)⁻¹ * (if q ≠ finProdFinEquiv.symm i then
            (((q.1 : ℝ) - ((finProdFinEquiv.symm i).1 : ℝ)) ^ 2 +
             ((q.2 : ℝ) - ((finProdFinEquiv.symm i).2 : ℝ)) ^ 2)⁻¹ else 0) := by
        intro q
        have hiff : finProdFinEquiv q ≠ i ↔ q ≠ finProdFinEquiv.symm i := by
          constructor <;> intro h heq <;> apply h
          · rw [heq, Equiv.apply_symm_apply]
          · rw [← heq, Equiv.symm_apply_apply]
        by_cases h1 : finProdFinEquiv q ≠ i <;> by_cases h2 : q ≠ finProdFinEquiv.symm i
        · simp only [if_pos h1, if_pos h2]
          rw [hdiff i (finProdFinEquiv q), Equiv.symm_apply_apply, mul_inv]
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · simp only [if_neg h1, if_neg h2, mul_zero]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_filter]
      have hgb := OMA.S_mo_356802_Proof.grid_inner_bound m
        (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      have hs_inv : (s ^ 2)⁻¹ = (m : ℝ) / 16 := by rw [hs_sq, inv_div]
      rw [hs_inv]
      have hmul := mul_le_mul_of_nonneg_left hgb (by positivity : (0 : ℝ) ≤ (m : ℝ) / 16)
      have h6 : (m : ℝ) / 16 * (6 * (m : ℝ)) ≤ (m : ℝ) ^ 2 := by nlinarith [sq_nonneg (m : ℝ)]
      linarith
    have hsum :
        ∑ i : Fin (m * m), ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖x i - x j‖ ^ 2)⁻¹ ≤
          ((m * m : ℕ) : ℝ) ^ 2 := by
      have h1 :
          ∑ i : Fin (m * m), ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖x i - x j‖ ^ 2)⁻¹ ≤
            (Finset.univ : Finset (Fin (m * m))).card • ((m : ℝ) ^ 2) :=
        Finset.sum_le_card_nsmul _ _ _ fun i _ => hinner i
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at h1 ⊢
      have heq : (m : ℝ) * (m : ℝ) * (m : ℝ) ^ 2 = ((m : ℝ) * (m : ℝ)) ^ 2 := by ring
      linarith
    have hNpos : (0 : ℝ) < ((m * m : ℕ) : ℝ) ^ 2 := by positivity
    calc
      1 / ((m * m : ℕ) : ℝ) ^ 2 *
          ∑ i : Fin (m * m), ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖x i - x j‖ ^ 2)⁻¹
        ≤ 1 / ((m * m : ℕ) : ℝ) ^ 2 * ((m * m : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by
          rw [one_div, inv_mul_cancel₀ (ne_of_gt hNpos)]
  have hnorm_sum : ∑ i : Fin (m * m), ‖x i‖ ^ 2 ≤ 32 * (m : ℝ) ^ 3 := by
    have hterm : ∀ i : Fin (m * m), ‖x i‖ ^ 2 ≤ 2 * s ^ 2 * (m : ℝ) ^ 2 := by
      intro i
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hx0, hx1, mul_pow, mul_pow]
      have ha : ((finProdFinEquiv.symm i).1 : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast le_of_lt (finProdFinEquiv.symm i).1.isLt
      have hb : ((finProdFinEquiv.symm i).2 : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast le_of_lt (finProdFinEquiv.symm i).2.isLt
      have ha0 : (0 : ℝ) ≤ ((finProdFinEquiv.symm i).1 : ℝ) := Nat.cast_nonneg _
      have hb0 : (0 : ℝ) ≤ ((finProdFinEquiv.symm i).2 : ℝ) := Nat.cast_nonneg _
      have ha_sq : ((finProdFinEquiv.symm i).1 : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
      have hb_sq : ((finProdFinEquiv.symm i).2 : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
      have h1 := mul_le_mul_of_nonneg_left ha_sq (sq_nonneg s)
      have h2 := mul_le_mul_of_nonneg_left hb_sq (sq_nonneg s)
      linarith
    have h1 := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (m * m)))
      (fun i => ‖x i‖ ^ 2) (2 * s ^ 2 * (m : ℝ) ^ 2) fun i _ => hterm i
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at h1
    have heq : (m : ℝ) * (m : ℝ) * (2 * s ^ 2 * (m : ℝ) ^ 2) = 32 * (m : ℝ) ^ 3 := by
      rw [hs_sq]
      have hmul : (16 / (m : ℝ)) * (m : ℝ) = 16 := div_mul_cancel₀ 16 (ne_of_gt hm_pos)
      calc
        (m : ℝ) * (m : ℝ) * (2 * (16 / (m : ℝ)) * (m : ℝ) ^ 2)
          = 2 * ((16 / (m : ℝ)) * (m : ℝ)) * (m : ℝ) ^ 3 := by ring
        _ = 32 * (m : ℝ) ^ 3 := by rw [hmul]; ring
    linarith
  have hbound := hN₀ (m * m) hm_sq x hx_inj hFx
  unfold OMA.S_mo_356802.confNorm at hbound
  have hsq_le : (c * ((m * m : ℕ) : ℝ)) * (c * ((m * m : ℕ) : ℝ)) ≤
      Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, ‖x i‖ ^ 2) :=
    mul_self_le_mul_self (by positivity) hbound
  rw [Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq_le
  have hc2m : 32 < c ^ 2 * (m : ℝ) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < c ^ 2)).mp hm_gt
    linarith
  have hstrict : 32 * (m : ℝ) ^ 3 < (c * ((m * m : ℕ) : ℝ)) * (c * ((m * m : ℕ) : ℝ)) := by
    have heq : (c * ((m * m : ℕ) : ℝ)) * (c * ((m * m : ℕ) : ℝ)) =
        (c ^ 2 * (m : ℝ)) * (m : ℝ) ^ 3 := by
      rw [Nat.cast_mul]
      ring
    rw [heq]
    exact mul_lt_mul_of_pos_right hc2m (by positivity)
  linarith
