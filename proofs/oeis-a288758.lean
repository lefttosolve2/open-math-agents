import OMAStatements.S_oeis_a288758

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_oeis_a288758

namespace OMA_a288758_proof

private lemma alt_choose_succ (e : ℕ) (f : ℕ → ℚ) :
    ∑ j ∈ Finset.range (e + 2), (-1 : ℚ) ^ j * f j * ((e + 1).choose j : ℚ) =
      ∑ j ∈ Finset.range (e + 1), (-1 : ℚ) ^ j * (f j - f (j + 1)) * (e.choose j : ℚ) := by
  rw [Finset.sum_range_succ']
  have hsplit :
      ∑ j ∈ Finset.range (e + 1),
          (-1 : ℚ) ^ (j + 1) * f (j + 1) * ((e + 1).choose (j + 1) : ℚ) =
        (∑ j ∈ Finset.range (e + 1), (-1 : ℚ) ^ (j + 1) * f (j + 1) * (e.choose j : ℚ)) +
        (∑ j ∈ Finset.range (e + 1), (-1 : ℚ) ^ (j + 1) * f (j + 1) * (e.choose (j + 1) : ℚ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [hsplit]
  have hshift :
      (∑ j ∈ Finset.range (e + 1), (-1 : ℚ) ^ (j + 1) * f (j + 1) * (e.choose (j + 1) : ℚ)) +
          (-1 : ℚ) ^ 0 * f 0 * ((e + 1).choose 0 : ℚ) =
        ∑ j ∈ Finset.range (e + 1), (-1 : ℚ) ^ j * f j * (e.choose j : ℚ) := by
    have h0 : ((e + 1).choose 0 : ℚ) = (e.choose 0 : ℚ) := by simp
    rw [h0, ← Finset.sum_range_succ' (fun j => (-1 : ℚ) ^ j * f j * (e.choose j : ℚ)) (e + 1),
      Finset.sum_range_succ]
    simp
  calc
    (∑ j ∈ Finset.range (e + 1), (-1 : ℚ) ^ (j + 1) * f (j + 1) * (e.choose j : ℚ)) +
        (∑ j ∈ Finset.range (e + 1), (-1 : ℚ) ^ (j + 1) * f (j + 1) * (e.choose (j + 1) : ℚ)) +
        (-1 : ℚ) ^ 0 * f 0 * ((e + 1).choose 0 : ℚ)
      = (∑ j ∈ Finset.range (e + 1), (-1 : ℚ) ^ (j + 1) * f (j + 1) * (e.choose j : ℚ)) +
          ((∑ j ∈ Finset.range (e + 1), (-1 : ℚ) ^ (j + 1) * f (j + 1) * (e.choose (j + 1) : ℚ)) +
            (-1 : ℚ) ^ 0 * f 0 * ((e + 1).choose 0 : ℚ)) := by ring
    _ = (∑ j ∈ Finset.range (e + 1), (-1 : ℚ) ^ (j + 1) * f (j + 1) * (e.choose j : ℚ)) +
          (∑ j ∈ Finset.range (e + 1), (-1 : ℚ) ^ j * f j * (e.choose j : ℚ)) := by rw [hshift]
    _ = ∑ j ∈ Finset.range (e + 1), (-1 : ℚ) ^ j * (f j - f (j + 1)) * (e.choose j : ℚ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ]
          ring

private lemma pow_sub_sub_two_pow (u : ℚ) (m : ℕ) :
    u ^ m - (u - 2) ^ m =
      ∑ k ∈ Finset.range m, (-((-2 : ℚ) ^ (m - k) * (m.choose k : ℚ))) * u ^ k := by
  have h : (u - 2) ^ m = (u + (-2 : ℚ)) ^ m := by ring
  rw [h, add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
  rw [show u ^ m - ((∑ k ∈ Finset.range m, u ^ k * (-2 : ℚ) ^ (m - k) * (m.choose k : ℚ)) + u ^ m) =
      -(∑ k ∈ Finset.range m, u ^ k * (-2 : ℚ) ^ (m - k) * (m.choose k : ℚ)) by ring]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma finite_diff_pow (e : ℕ) :
    ∀ (m : ℕ), m ≤ e → ∀ (x : ℚ),
      ∑ j ∈ Finset.range (e + 1), (-1 : ℚ) ^ j * (x - 2 * (j : ℚ)) ^ m * (e.choose j : ℚ) =
        if m = e then (2 : ℚ) ^ e * (e.factorial : ℚ) else 0 := by
  induction e with
  | zero =>
    intro m hm x
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    simp
  | succ e ih =>
    intro m hm x
    rw [alt_choose_succ e (fun j => (x - 2 * (j : ℚ)) ^ m)]
    have hstep :
        ∑ j ∈ Finset.range (e + 1),
            (-1 : ℚ) ^ j * ((x - 2 * (j : ℚ)) ^ m - (x - 2 * ((j + 1 : ℕ) : ℚ)) ^ m) *
              (e.choose j : ℚ) =
          ∑ k ∈ Finset.range m, (-((-2 : ℚ) ^ (m - k) * (m.choose k : ℚ))) *
            (∑ j ∈ Finset.range (e + 1),
              (-1 : ℚ) ^ j * (x - 2 * (j : ℚ)) ^ k * (e.choose j : ℚ)) := by
      have h1 : ∀ j ∈ Finset.range (e + 1),
          (-1 : ℚ) ^ j * ((x - 2 * (j : ℚ)) ^ m - (x - 2 * ((j + 1 : ℕ) : ℚ)) ^ m) *
            (e.choose j : ℚ) =
          ∑ k ∈ Finset.range m,
            (-((-2 : ℚ) ^ (m - k) * (m.choose k : ℚ))) *
              ((-1 : ℚ) ^ j * (x - 2 * (j : ℚ)) ^ k * (e.choose j : ℚ)) := by
        intro j _
        have hsub : x - 2 * ((j + 1 : ℕ) : ℚ) = (x - 2 * (j : ℚ)) - 2 := by push_cast; ring
        rw [hsub, pow_sub_sub_two_pow, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
    rw [hstep]
    have hih : ∀ k ∈ Finset.range m,
        (-((-2 : ℚ) ^ (m - k) * (m.choose k : ℚ))) *
            (∑ j ∈ Finset.range (e + 1),
              (-1 : ℚ) ^ j * (x - 2 * (j : ℚ)) ^ k * (e.choose j : ℚ)) =
          if k = e then (-((-2 : ℚ) ^ (m - e) * (m.choose e : ℚ))) *
            ((2 : ℚ) ^ e * (e.factorial : ℚ)) else 0 := by
      intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      have hke : k ≤ e := Nat.le_of_lt_succ (lt_of_lt_of_le hkm hm)
      rw [ih k hke x]
      split_ifs with h
      · subst h; rfl
      · ring
    rw [Finset.sum_congr rfl hih, Finset.sum_ite_eq']
    split_ifs with hmem hmeq hmeq
    · subst hmeq
      rw [Nat.add_sub_cancel_left, Nat.choose_succ_self_right, Nat.factorial_succ]
      push_cast
      ring
    · exfalso
      have := Finset.mem_range.mp hmem
      omega
    · exfalso
      subst hmeq
      exact hmem (Finset.mem_range.mpr (Nat.lt_succ_self e))
    · rfl

private def simpVol (d : ℕ) : ℚ :=
  (2 : ℚ) ^ d * ∏ j ∈ Finset.range ((d - 1) / 2), volumeFactor (j + 1) ^ (d - 2 * (j + 1))

private lemma sliceVolume_eq_simpVol {d : ℕ} (hd : 1 ≤ d) : sliceVolume d = simpVol d := by
  unfold sliceVolume simpVol
  dsimp only
  set e := (d - 1) / 2
  rw [finite_diff_pow e e le_rfl (d : ℚ), if_pos rfl]
  have he : e ≤ d := by omega
  have hfac : (e.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e)
  have hpow : (2 : ℚ) ^ (d - e) * (2 : ℚ) ^ e = (2 : ℚ) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel he]
  calc
    (2 : ℚ) ^ (d - e) / (e.factorial : ℚ) *
        (∏ j ∈ Finset.range e, volumeFactor (j + 1) ^ (d - 2 * (j + 1))) *
        ((2 : ℚ) ^ e * (e.factorial : ℚ))
      = ((2 : ℚ) ^ (d - e) * (2 : ℚ) ^ e) * ((e.factorial : ℚ) / (e.factorial : ℚ)) *
          (∏ j ∈ Finset.range e, volumeFactor (j + 1) ^ (d - 2 * (j + 1))) := by ring
    _ = (2 : ℚ) ^ d * ∏ j ∈ Finset.range e, volumeFactor (j + 1) ^ (d - 2 * (j + 1)) := by
          rw [hpow, div_self hfac, mul_one]

private lemma volumeFactor_pos (j : ℕ) : 0 < volumeFactor (j + 1) := by
  unfold volumeFactor
  positivity

private lemma volumeFactor_le_one (j : ℕ) : volumeFactor (j + 1) ≤ 1 := by
  unfold volumeFactor
  rw [div_le_one (by positivity)]
  linarith

private lemma simpVol_pos (d : ℕ) : 0 < simpVol d := by
  unfold simpVol
  exact mul_pos (by positivity) (Finset.prod_pos fun j _ => pow_pos (volumeFactor_pos j) _)

private lemma simpVol_step2_le {d : ℕ} (hd : 9 ≤ d) : simpVol (d + 2) ≤ simpVol d := by
  unfold simpVol
  set e := (d - 1) / 2
  have he4 : 4 ≤ e := by omega
  have he2 : (d + 2 - 1) / 2 = e + 1 := by omega
  rw [he2, Finset.prod_range_succ]
  have hsplit :
      ∏ j ∈ Finset.range e, volumeFactor (j + 1) ^ (d + 2 - 2 * (j + 1)) =
        (∏ j ∈ Finset.range e, volumeFactor (j + 1) ^ (d - 2 * (j + 1))) *
          (∏ j ∈ Finset.range e, volumeFactor (j + 1) ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjlt : j < e := Finset.mem_range.mp hj
    have hsub : d + 2 - 2 * (j + 1) = (d - 2 * (j + 1)) + 2 := by omega
    rw [hsub, pow_add]
  rw [hsplit]
  have hprod_le :
      ∏ j ∈ Finset.range e, volumeFactor (j + 1) ^ 2 ≤
        ∏ j ∈ Finset.range 4, volumeFactor (j + 1) ^ 2 := by
    have hsub : Finset.range 4 ⊆ Finset.range e := Finset.range_mono he4
    rw [← Finset.prod_sdiff hsub]
    have h1 : ∏ j ∈ Finset.range e \ Finset.range 4, volumeFactor (j + 1) ^ 2 ≤ 1 :=
      Finset.prod_le_one (fun j _ => by positivity)
        (fun j _ => by
          have := volumeFactor_le_one j
          have := (volumeFactor_pos j).le
          nlinarith)
    have h2 : 0 ≤ ∏ j ∈ Finset.range 4, volumeFactor (j + 1) ^ 2 :=
      Finset.prod_nonneg fun j _ => by positivity
    nlinarith
  have h4 : (4 : ℚ) * ∏ j ∈ Finset.range 4, volumeFactor (j + 1) ^ 2 ≤ 1 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, volumeFactor]
    norm_num
  have hlast : volumeFactor (e + 1) ^ (d + 2 - 2 * (e + 1)) ≤ 1 :=
    pow_le_one₀ (volumeFactor_pos e).le (volumeFactor_le_one e)
  have hlast_nn : 0 ≤ volumeFactor (e + 1) ^ (d + 2 - 2 * (e + 1)) :=
    pow_nonneg (volumeFactor_pos e).le _
  have hfactor :
      (4 : ℚ) * (∏ j ∈ Finset.range e, volumeFactor (j + 1) ^ 2) *
        volumeFactor (e + 1) ^ (d + 2 - 2 * (e + 1)) ≤ 1 := by
    have h4e : (4 : ℚ) * ∏ j ∈ Finset.range e, volumeFactor (j + 1) ^ 2 ≤ 1 := by linarith
    have h4e_nn : 0 ≤ (4 : ℚ) * ∏ j ∈ Finset.range e, volumeFactor (j + 1) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.prod_nonneg fun j _ => by positivity)
    nlinarith
  have hbase_nn :
      0 ≤ (2 : ℚ) ^ d * ∏ j ∈ Finset.range e, volumeFactor (j + 1) ^ (d - 2 * (j + 1)) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => pow_nonneg (volumeFactor_pos j).le _)
  have heq :
      (2 : ℚ) ^ (d + 2) *
          ((∏ j ∈ Finset.range e, volumeFactor (j + 1) ^ (d - 2 * (j + 1))) *
            (∏ j ∈ Finset.range e, volumeFactor (j + 1) ^ 2) *
            volumeFactor (e + 1) ^ (d + 2 - 2 * (e + 1))) =
        ((2 : ℚ) ^ d * ∏ j ∈ Finset.range e, volumeFactor (j + 1) ^ (d - 2 * (j + 1))) *
          ((4 : ℚ) * (∏ j ∈ Finset.range e, volumeFactor (j + 1) ^ 2) *
            volumeFactor (e + 1) ^ (d + 2 - 2 * (e + 1))) := by
    ring
  rw [heq]
  nlinarith

private lemma a_eq_floor_simpVol {d : ℕ} (hd : 1 ≤ d) : a d = ⌊simpVol d⌋ := by
  unfold a
  rw [sliceVolume_eq_simpVol hd]

private lemma floor_simpVol_eq {d : ℕ} (hd : 1 ≤ d) {k : ℤ}
    (hlo : (k : ℚ) ≤ simpVol d) (hhi : simpVol d < (k : ℚ) + 1) : a d = k := by
  rw [a_eq_floor_simpVol hd, Int.floor_eq_iff]
  exact ⟨hlo, hhi⟩

private lemma simpVol_15_lt_one : simpVol 15 < 1 := by
  simp only [simpVol, Finset.prod_range_succ, Finset.prod_range_zero, volumeFactor]
  norm_num

private lemma simpVol_16_lt_one : simpVol 16 < 1 := by
  simp only [simpVol, Finset.prod_range_succ, Finset.prod_range_zero, volumeFactor]
  norm_num

private lemma simpVol_lt_one_of_ge_15 : ∀ d : ℕ, 15 ≤ d → simpVol d < 1 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    by_cases h15 : d = 15
    · subst h15; exact simpVol_15_lt_one
    · by_cases h16 : d = 16
      · subst h16; exact simpVol_16_lt_one
      · have hd17 : 17 ≤ d := by omega
        have hprev : simpVol (d - 2) < 1 := ih (d - 2) (by omega) (by omega)
        have hstep : simpVol d ≤ simpVol (d - 2) := by
          have heq : d - 2 + 2 = d := by omega
          simpa [heq] using simpVol_step2_le (d := d - 2) (by omega)
        linarith

private lemma a_eq_zero_of_ge_15 {d : ℕ} (hd : 15 ≤ d) : a d = 0 := by
  apply floor_simpVol_eq (by omega)
  · exact le_of_lt (simpVol_pos d)
  · simpa using simpVol_lt_one_of_ge_15 d hd

private lemma a_1 : a 1 = 2 := by
  apply floor_simpVol_eq (by omega) <;> (simp only [simpVol]; norm_num)

private lemma a_2 : a 2 = 4 := by
  apply floor_simpVol_eq (by omega) <;> (simp only [simpVol]; norm_num)

private lemma a_3 : a 3 = 5 := by
  apply floor_simpVol_eq (by omega) <;>
    (simp only [simpVol, Finset.prod_range_succ, Finset.prod_range_zero, volumeFactor]; norm_num)

private lemma a_4 : a 4 = 7 := by
  apply floor_simpVol_eq (by omega) <;>
    (simp only [simpVol, Finset.prod_range_succ, Finset.prod_range_zero, volumeFactor]; norm_num)

private lemma a_5 : a 5 = 7 := by
  apply floor_simpVol_eq (by omega) <;>
    (simp only [simpVol, Finset.prod_range_succ, Finset.prod_range_zero, volumeFactor]; norm_num)

private lemma a_6 : a 6 = 8 := by
  apply floor_simpVol_eq (by omega) <;>
    (simp only [simpVol, Finset.prod_range_succ, Finset.prod_range_zero, volumeFactor]; norm_num)

private lemma a_7 : a 7 = 7 := by
  apply floor_simpVol_eq (by omega) <;>
    (simp only [simpVol, Finset.prod_range_succ, Finset.prod_range_zero, volumeFactor]; norm_num)

private lemma a_8 : a 8 = 6 := by
  apply floor_simpVol_eq (by omega) <;>
    (simp only [simpVol, Finset.prod_range_succ, Finset.prod_range_zero, volumeFactor]; norm_num)

private lemma a_9 : a 9 = 5 := by
  apply floor_simpVol_eq (by omega) <;>
    (simp only [simpVol, Finset.prod_range_succ, Finset.prod_range_zero, volumeFactor]; norm_num)

private lemma a_10 : a 10 = 4 := by
  apply floor_simpVol_eq (by omega) <;>
    (simp only [simpVol, Finset.prod_range_succ, Finset.prod_range_zero, volumeFactor]; norm_num)

private lemma a_11 : a 11 = 3 := by
  apply floor_simpVol_eq (by omega) <;>
    (simp only [simpVol, Finset.prod_range_succ, Finset.prod_range_zero, volumeFactor]; norm_num)

private lemma a_12 : a 12 = 2 := by
  apply floor_simpVol_eq (by omega) <;>
    (simp only [simpVol, Finset.prod_range_succ, Finset.prod_range_zero, volumeFactor]; norm_num)

private lemma a_13 : a 13 = 1 := by
  apply floor_simpVol_eq (by omega) <;>
    (simp only [simpVol, Finset.prod_range_succ, Finset.prod_range_zero, volumeFactor]; norm_num)

private lemma a_14 : a 14 = 1 := by
  apply floor_simpVol_eq (by omega) <;>
    (simp only [simpVol, Finset.prod_range_succ, Finset.prod_range_zero, volumeFactor]; norm_num)

end OMA_a288758_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a288758.main := by
  refine ⟨OMA_a288758_proof.a_1, ⟨6, by omega, OMA_a288758_proof.a_6, ?_, ?_⟩,
    fun d hd => OMA_a288758_proof.a_eq_zero_of_ge_15 hd⟩
  · intro d hd1 hd6
    interval_cases d <;>
      norm_num [OMA_a288758_proof.a_1, OMA_a288758_proof.a_2, OMA_a288758_proof.a_3,
        OMA_a288758_proof.a_4, OMA_a288758_proof.a_5, OMA_a288758_proof.a_6]
  · intro d hd6
    by_cases h15 : 15 ≤ d
    · rw [OMA_a288758_proof.a_eq_zero_of_ge_15 h15,
        OMA_a288758_proof.a_eq_zero_of_ge_15 (by omega)]
    · interval_cases d <;>
        norm_num [OMA_a288758_proof.a_6, OMA_a288758_proof.a_7, OMA_a288758_proof.a_8,
          OMA_a288758_proof.a_9, OMA_a288758_proof.a_10, OMA_a288758_proof.a_11,
          OMA_a288758_proof.a_12, OMA_a288758_proof.a_13, OMA_a288758_proof.a_14,
          OMA_a288758_proof.a_eq_zero_of_ge_15 (d := 15) (by omega)]
