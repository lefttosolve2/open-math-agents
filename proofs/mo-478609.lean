import OMAStatements.S_mo_478609

namespace OMA.X_mo_478609

open OMA.S_mo_478609

lemma castGap (i j : ℕ) : (Nat.dist i j : ℝ) = |(i : ℝ) - j| := by
  by_cases h : i ≤ j
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · have h' : j ≤ i := le_of_not_ge h
    rw [Nat.dist_eq_sub_of_le_right h', Nat.cast_sub h', abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h'))]

lemma gridTriangle (N i j l : ℕ) : gridDist N i l ≤ gridDist N i j + gridDist N j l := by
  unfold gridDist
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  calc
    |(i : ℝ) - l| = |((i : ℝ) - j) + ((j : ℝ) - l)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _

end OMA.X_mo_478609

open OMA.S_mo_478609 OMA.X_mo_478609 Set in
set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OMA.S_mo_478609.main := by
  intro k hk
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let d : ℝ := 1 + 1 / (2 * (k : ℝ))
  have hd : 1 < d := by dsimp [d]; linarith [show 0 < 1 / (2 * (k : ℝ)) by positivity]
  have hd0 : 0 < d := by linarith
  have hd2 : d < 2 := by
    dsimp [d]
    have h := (div_lt_one (show 0 < 2 * (k : ℝ) by positivity)).2 (show (1 : ℝ) < 2 * k by linarith)
    linarith
  have hdk : (k : ℝ) * (d - 1) = 1 / 2 := by dsimp [d]; field_simp <;> ring
  refine ⟨d, hd, fun N hn => ?_⟩
  have hnR : 0 < (N : ℝ) := by exact_mod_cast hn
  let δ : ℝ := d / (2 * (N : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδN : δ * (N : ℝ) = d / 2 := by dsimp [δ]; field_simp <;> ring
  have hδlt : δ < 1 / (N : ℝ) := by
    apply (lt_div_iff₀ hnR).2
    rw [hδN]
    linarith
  have hedge (i j : ℕ) (hij : i ≠ j) (hclose : gridDist N i j ≤ k * δ) :
      (⌈gridDist N i j / δ⌉₊ : ℝ) * δ = d * gridDist N i j := by
    let m := Nat.dist i j
    have hm : 0 < m := Nat.dist_pos_of_ne hij
    have hgap : gridDist N i j = (m : ℝ) / (N : ℝ) := by
      unfold gridDist
      rw [← castGap]
    have hcap : (m : ℝ) ≤ k := by
      rw [hgap, div_le_iff₀ hnR, mul_assoc, hδN] at hclose
      nlinarith only [hclose, hdk, hkR]
    have hratio : gridDist N i j / δ = 2 * (m : ℝ) / d := by
      rw [hgap, div_div, mul_comm (N : ℝ) δ, hδN]
      field_simp <;> ring
    have hceil : ⌈gridDist N i j / δ⌉₊ = 2 * m := by
      rw [hratio]
      apply (Nat.ceil_eq_iff (show 2 * m ≠ 0 by omega)).2
      constructor
      · rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
        push_cast
        apply (lt_div_iff₀ hd0).2
        have hc := mul_le_mul_of_nonneg_right hcap (sub_nonneg.mpr hd.le)
        nlinarith only [hc, hdk, hd]
      · push_cast
        exact (div_le_iff₀ hd0).2 (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hd.le (show 0 ≤ 2 * (m : ℝ) by positivity))
    rw [hceil, hgap]
    push_cast
    dsimp [δ]
    field_simp <;> ring
  have hdist0 : gridDist N 0 N = 1 := by
    simp [gridDist, abs_of_pos hnR, hnR.ne']
  refine ⟨δ, hδ, hδlt.le, ?_, ?_, ?_, ?_⟩
  · intro i j _ _ hij
    have hgap : 1 ≤ Nat.dist i j := Nat.dist_pos_of_ne hij
    apply hδlt.trans_le
    unfold gridDist
    rw [← castGap]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hgap) hnR.le
  · intro x hx
    let u := x * (N : ℝ)
    have hu0 : 0 ≤ u := mul_nonneg hx.1 hnR.le
    have hu1 : u ≤ (N : ℝ) := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hx.2 hnR.le
    let i := ⌊u⌋₊
    have hi : (i : ℝ) ≤ u := Nat.floor_le hu0
    have hiN : i ≤ N := Nat.floor_le_of_le hu1
    have hit : u < (i : ℝ) + 1 := Nat.lt_floor_add_one u
    have near (j : ℕ) (hj : |u - (j : ℝ)| ≤ 1 / 2) : dist x ((j : ℝ) / N) < δ := by
      rw [Real.dist_eq, show x - (j : ℝ) / (N : ℝ) = (u - (j : ℝ)) / (N : ℝ) by
        dsimp [u]; field_simp <;> ring, abs_div, abs_of_pos hnR, div_lt_iff₀ hnR, hδN]
      linarith
    by_cases he : u - (i : ℝ) ≤ 1 / 2
    · exact ⟨i, hiN, near i (by rwa [abs_of_nonneg (sub_nonneg.mpr hi)])⟩
    · have hiN' : i + 1 ≤ N := by exact_mod_cast (show (i : ℝ) < (N : ℝ) by linarith) 
      refine ⟨i + 1, hiN', near _ ?_⟩
      push_cast
      rw [abs_of_nonpos (by linarith)]
      linarith
  · have hwalk (i m : ℕ) (him : i + m ≤ N) : Walk k N δ i (i + m) ((m : ℝ) * (d / N)) := by
      induction m generalizing i with
      | zero => simpa using (Walk.nil (k := k) (δ := δ) i (by omega : i ≤ N))
      | succ m ih =>
        have hs : gridDist N i (i + 1) = 1 / (N : ℝ) := by
          rw [gridDist, show (i : ℝ) - ((i + 1 : ℕ) : ℝ) = -1 by push_cast; ring, abs_neg, abs_one]
        have hstep : gridDist N i (i + 1) ≤ k * δ := by
          rw [hs, div_le_iff₀ hnR, mul_assoc, hδN]
          nlinarith only [hkR, hdk]
        have hr := Walk.step (by omega : i ≤ N) (by omega : i + 1 ≤ N)
          (by omega : i ≠ i + 1) hstep (ih (i + 1) (by omega))
        have hweight : (⌈gridDist N i (i + 1) / δ⌉₊ : ℝ) * δ + (m : ℝ) * (d / N) =
            ((m + 1 : ℕ) : ℝ) * (d / N) := by
          rw [hedge i (i + 1) (by omega) hstep, hs]
          push_cast
          ring
        rw [show i + (m + 1) = i + 1 + m by omega]
        exact hweight ▸ hr
    have hweight : (N : ℝ) * (d / N) = d := by field_simp
    simpa only [zero_add, hweight] using hwalk 0 N (by simp)
  · intro w hw
    have hlo {i l : ℕ} {v : ℝ} (hv : Walk k N δ i l v) : d * gridDist N i l ≤ v := by
      induction hv with
      | nil i _ => simp [gridDist]
      | @step i j l v _ _ hij hclose _ ih =>
        rw [hedge i j hij hclose]
        calc
          _ ≤ d * (gridDist N i j + gridDist N j l) :=
            mul_le_mul_of_nonneg_left (gridTriangle N i j l) hd0.le
          _ = d * gridDist N i j + d * gridDist N j l := by ring
          _ ≤ _ := add_le_add le_rfl ih
    simpa only [hdist0, mul_one] using hlo hw
