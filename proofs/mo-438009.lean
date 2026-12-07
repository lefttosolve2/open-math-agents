import OMAStatements.S_mo_438009
import Mathlib

open scoped BigOperators Topology
open Complex Filter OMA.S_mo_438009

namespace Mo438009

private lemma abs_intCast_real (m : ℤ) : |(m : ℝ)| = (m.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma tsum_int_split {α : Type*} [NormedAddCommGroup α] [CompleteSpace α] {f : ℤ → α}
    (hf : Summable f) :
    (∑' n : ℤ, f n) =
      f 0 + (∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) + (∑' k : ℕ, f (-((k + 1 : ℕ) : ℤ))) := by
  have h1 : Summable (fun k : ℕ => f (k : ℤ)) :=
    hf.comp_injective Nat.cast_injective
  have h2 : Summable (fun k : ℕ => f (-(k + 1 : ℤ))) :=
    hf.comp_injective fun a b h => by omega
  rw [tsum_of_nat_of_neg_add_one h1 h2, h1.tsum_eq_zero_add]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_assoc]

private lemma exists_diamond_3_2 : ∃ σ : Matrix (Fin 2) (Fin 2) ℤ, IsPrincipalDiamond 3 2 σ := by
  refine ⟨!![(-1 : ℤ), 2; -2, 3], ?_, ⟨-2, by norm_num⟩, ⟨1, by norm_num⟩,
    ⟨-1, by norm_num⟩, ⟨0, by norm_num⟩⟩
  simp [Matrix.det_fin_two]

private lemma not_exists_diamond_3_6 :
    ¬∃ σ : Matrix (Fin 2) (Fin 2) ℤ, IsPrincipalDiamond 3 6 σ := by
  rintro ⟨σ, -, ⟨k, hk⟩, -⟩
  simp only [Nat.cast_ofNat] at hk
  omega

/-- Elementary telescoping bound `∑' n : ℕ, 2 / (M + n)^3 ≤ 1 / (M - 1)^2` for `M ≥ 2`. -/
private lemma tsum_inv_cube_le (M : ℕ) (hM : 2 ≤ M) :
    Summable (fun n : ℕ => (2 : ℝ) / ((M + n : ℕ) : ℝ) ^ 3) ∧
      (∑' n : ℕ, (2 : ℝ) / ((M + n : ℕ) : ℝ) ^ 3) ≤ 1 / (((M - 1 : ℕ) : ℝ) ^ 2) := by
  let g : ℕ → ℝ := fun k => 1 / (((M - 1 + k : ℕ) : ℝ) ^ 2)
  have hstep : ∀ n : ℕ, (2 : ℝ) / ((M + n : ℕ) : ℝ) ^ 3 ≤ g n - g (n + 1) := by
    intro n
    have hidx : M - 1 + (n + 1) = M + n := by omega
    change (2 : ℝ) / ((M + n : ℕ) : ℝ) ^ 3 ≤
      1 / (((M - 1 + n : ℕ) : ℝ) ^ 2) - 1 / (((M - 1 + (n + 1) : ℕ) : ℝ) ^ 2)
    rw [hidx]
    set u : ℝ := ((M - 1 + n : ℕ) : ℝ)
    have hu1 : (1 : ℝ) ≤ u := by dsimp [u]; exact_mod_cast (show 1 ≤ M - 1 + n by omega)
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
    have hu1_pos : 0 < u + 1 := by linarith
    have hb : ((M + n : ℕ) : ℝ) = u + 1 := by
      rw [show M + n = (M - 1 + n) + 1 by omega]; dsimp [u]; push_cast; ring
    rw [hb, div_sub_div (1 : ℝ) (1 : ℝ) (pow_ne_zero 2 hu0.ne') (pow_ne_zero 2 hu1_pos.ne'),
      div_le_div_iff₀ (pow_pos hu1_pos 3) (mul_pos (pow_pos hu0 2) (pow_pos hu1_pos 2))]
    nlinarith [sq_nonneg (u - 1)]
  have hpartial : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (2 : ℝ) / ((M + n : ℕ) : ℝ) ^ 3) ≤ g 0 := by
    intro N
    calc (∑ n ∈ Finset.range N, (2 : ℝ) / ((M + n : ℕ) : ℝ) ^ 3)
        ≤ ∑ n ∈ Finset.range N, (g n - g (n + 1)) := Finset.sum_le_sum fun n _ => hstep n
      _ = g 0 - g N := Finset.sum_range_sub' g N
      _ ≤ g 0 := sub_le_self _ (by dsimp [g]; positivity)
  have hsum : Summable (fun n : ℕ => (2 : ℝ) / ((M + n : ℕ) : ℝ) ^ 3) :=
    summable_of_sum_range_le (fun _ => by positivity) hpartial
  exact ⟨hsum, by simpa [g] using hsum.tsum_le_of_sum_range_le hpartial⟩

/-- Elementary telescoping bound `∑' m : ℕ, 1 / (m + 1)^2 ≤ 2`. -/
private lemma tsum_inv_sq_le_two :
    Summable (fun m : ℕ => (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2)) ∧
      (∑' m : ℕ, (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2)) ≤ 2 := by
  have hpartial : ∀ N : ℕ,
      (∑ m ∈ Finset.range N, (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2)) ≤ 2 := by
    intro N
    rcases N with _ | N
    · simp
    · rcases N with _ | K
      · norm_num
      · rw [Finset.sum_range_succ' _ (K + 1)]
        have h1 : (1 : ℝ) / (((0 + 1 : ℕ) : ℝ) ^ 2) = 1 := by norm_num
        rw [h1]
        let h : ℕ → ℝ := fun k => 1 / (((k + 1 : ℕ) : ℝ))
        have hle : ∀ k : ℕ, (1 : ℝ) / (((k + 1 + 1 : ℕ) : ℝ) ^ 2) ≤ h k - h (k + 1) := by
          intro k
          dsimp only [h]
          set u : ℝ := ((k + 1 : ℕ) : ℝ)
          have hu : 0 < u := by positivity
          have hu1 : 0 < u + 1 := by positivity
          have hcast : ((k + 1 + 1 : ℕ) : ℝ) = u + 1 := by dsimp [u]; push_cast; ring
          rw [hcast, div_sub_div 1 1 hu.ne' hu1.ne',
            div_le_div_iff₀ (pow_pos hu1 2) (mul_pos hu hu1)]
          nlinarith
        have htel :
            (∑ k ∈ Finset.range (K + 1), (1 : ℝ) / (((k + 1 + 1 : ℕ) : ℝ) ^ 2)) ≤ 1 := by
          calc (∑ k ∈ Finset.range (K + 1), (1 : ℝ) / (((k + 1 + 1 : ℕ) : ℝ) ^ 2))
              ≤ ∑ k ∈ Finset.range (K + 1), (h k - h (k + 1)) :=
                Finset.sum_le_sum fun k _ => hle k
            _ = h 0 - h (K + 1) := Finset.sum_range_sub' h (K + 1)
            _ ≤ h 0 := sub_le_self _ (by dsimp [h]; positivity)
            _ = 1 := by simp [h]
        linarith
  have hsum : Summable (fun m : ℕ => (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2)) :=
    summable_of_sum_range_le (fun _ => by positivity) hpartial
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpartial⟩

/-- Basic algebraic bound on the Weierstrass summand `‖((z - w)^2)⁻¹ - (w^2)⁻¹‖`. -/
private lemma weierstrass_term_norm {z w : ℂ} (hw : 2 * ‖z‖ ≤ ‖w‖) (hw_pos : 0 < ‖w‖) :
    ‖((z - w) ^ 2)⁻¹ - (w ^ 2)⁻¹‖ ≤ 10 * ‖z‖ / ‖w‖ ^ 3 := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
  have hzw_ge : ‖w‖ / 2 ≤ ‖z - w‖ := by
    have h1 : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
    rw [norm_sub_rev] at h1; linarith
  have hzw0 : z - w ≠ 0 :=
    norm_ne_zero_iff.mp (lt_of_lt_of_le (half_pos hw_pos) hzw_ge).ne'
  have hdiff : ((z - w) ^ 2)⁻¹ - (w ^ 2)⁻¹ = (z * (2 * w - z)) / ((z - w) ^ 2 * w ^ 2) := by
    rw [inv_eq_one_div, inv_eq_one_div,
      div_sub_div 1 1 (pow_ne_zero 2 hzw0) (pow_ne_zero 2 hw0)]
    congr 1; ring
  have hnum : ‖z * (2 * w - z)‖ ≤ (5 / 2 : ℝ) * ‖z‖ * ‖w‖ := by
    rw [norm_mul]
    have h2w : ‖2 * w - z‖ ≤ (5 / 2 : ℝ) * ‖w‖ := by
      calc ‖2 * w - z‖ ≤ ‖2 * w‖ + ‖z‖ := norm_sub_le _ _
        _ = 2 * ‖w‖ + ‖z‖ := by rw [norm_mul, Complex.norm_ofNat]
        _ ≤ (5 / 2 : ℝ) * ‖w‖ := by linarith
    calc ‖z‖ * ‖2 * w - z‖ ≤ ‖z‖ * ((5 / 2 : ℝ) * ‖w‖) :=
          mul_le_mul_of_nonneg_left h2w (norm_nonneg z)
      _ = (5 / 2 : ℝ) * ‖z‖ * ‖w‖ := by ring
  have hden : ‖w‖ ^ 4 / 4 ≤ ‖(z - w) ^ 2 * w ^ 2‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    have hsq : (‖w‖ / 2) ^ 2 ≤ ‖z - w‖ ^ 2 := pow_le_pow_left₀ (by positivity) hzw_ge 2
    calc ‖w‖ ^ 4 / 4 = (‖w‖ / 2) ^ 2 * ‖w‖ ^ 2 := by ring
      _ ≤ ‖z - w‖ ^ 2 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (by positivity)
  rw [hdiff, norm_div]
  calc ‖z * (2 * w - z)‖ / ‖(z - w) ^ 2 * w ^ 2‖
      ≤ ((5 / 2 : ℝ) * ‖z‖ * ‖w‖) / (‖w‖ ^ 4 / 4) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 10 * ‖z‖ / ‖w‖ ^ 3 := by field_simp [hw_pos.ne']; ring

/-- Tighter constant `3 / ‖w‖^3` when `z = 1 / 2` and `‖w‖ ≥ 4`. -/
private lemma weierstrass_half_term_norm {w : ℂ} (hw : 4 ≤ ‖w‖) :
    ‖(((1 / 2 : ℂ) - w) ^ 2)⁻¹ - (w ^ 2)⁻¹‖ ≤ 3 / ‖w‖ ^ 3 := by
  have hw_pos : 0 < ‖w‖ := by linarith
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
  have hz : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hzw_ge : (3 / 4 : ℝ) * ‖w‖ ≤ ‖(1 / 2 : ℂ) - w‖ := by
    have h1 : ‖w‖ - ‖(1 / 2 : ℂ)‖ ≤ ‖w - (1 / 2 : ℂ)‖ := norm_sub_norm_le w (1 / 2 : ℂ)
    rw [norm_sub_rev, hz] at h1; linarith
  have hzw0 : (1 / 2 : ℂ) - w ≠ 0 :=
    norm_ne_zero_iff.mp (show 0 < ‖(1 / 2 : ℂ) - w‖ by linarith).ne'
  have hdiff : (((1 / 2 : ℂ) - w) ^ 2)⁻¹ - (w ^ 2)⁻¹ =
      (w - 1 / 4) / (((1 / 2 : ℂ) - w) ^ 2 * w ^ 2) := by
    rw [inv_eq_one_div, inv_eq_one_div,
      div_sub_div 1 1 (pow_ne_zero 2 hzw0) (pow_ne_zero 2 hw0)]
    congr 1; ring
  have hnum : ‖w - (1 / 4 : ℂ)‖ ≤ (3 / 2 : ℝ) * ‖w‖ := by
    have hq : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    calc ‖w - (1 / 4 : ℂ)‖ ≤ ‖w‖ + ‖(1 / 4 : ℂ)‖ := norm_sub_le _ _
      _ = ‖w‖ + 1 / 4 := by rw [hq]
      _ ≤ (3 / 2 : ℝ) * ‖w‖ := by linarith
  have hden : (9 / 16 : ℝ) * ‖w‖ ^ 4 ≤ ‖((1 / 2 : ℂ) - w) ^ 2 * w ^ 2‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    have hsq : ((3 / 4 : ℝ) * ‖w‖) ^ 2 ≤ ‖(1 / 2 : ℂ) - w‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hzw_ge 2
    calc (9 / 16 : ℝ) * ‖w‖ ^ 4 = ((3 / 4 : ℝ) * ‖w‖) ^ 2 * ‖w‖ ^ 2 := by ring
      _ ≤ ‖(1 / 2 : ℂ) - w‖ ^ 2 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (by positivity)
  rw [hdiff, norm_div]
  calc ‖w - (1 / 4 : ℂ)‖ / ‖((1 / 2 : ℂ) - w) ^ 2 * w ^ 2‖
      ≤ ((3 / 2 : ℝ) * ‖w‖) / ((9 / 16 : ℝ) * ‖w‖ ^ 4) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = (8 / 3 : ℝ) / ‖w‖ ^ 3 := by field_simp [hw_pos.ne']; ring
    _ ≤ 3 / ‖w‖ ^ 3 := by gcongr; norm_num

/-- Summability of `((|m| + |n|) : ℝ) ^ (-3)` on `(ℤ × ℤ) \ {(0, 0)}`. -/
private lemma summable_lattice_inv_cube :
    Summable (fun ω : {ω : ℤ × ℤ // ω ≠ (0, 0)} =>
      (1 : ℝ) / (((ω.1.1.natAbs + ω.1.2.natAbs : ℕ) : ℝ) ^ 3)) := by
  let g : ℕ × ℕ → ℝ := fun ab =>
    if ab = (0, 0) then 0 else (1 : ℝ) / (((ab.1 + ab.2 : ℕ) : ℝ) ^ 3)
  have hg_nn : ∀ ab, 0 ≤ g ab := fun ab => by dsimp [g]; split_ifs <;> positivity
  have hg_row : ∀ a : ℕ, Summable (fun b : ℕ => g (a, b)) := by
    intro a
    rcases a with _ | a
    · have hs : Summable (fun b : ℕ => (1 : ℝ) / (((b + 1 : ℕ) : ℝ) ^ 3)) :=
        Summable.of_nonneg_of_le (fun _ => by positivity)
          (fun b => by
            have hb : (1 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos b
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg ((b + 1 : ℕ) : ℝ)])
          tsum_inv_sq_le_two.1
      rw [← summable_nat_add_iff 1]
      exact hs.congr fun b => by simp [g]
    · have hs := (tsum_inv_cube_le (a + 2) (by omega)).1.mul_left (1 / 2 : ℝ)
      rw [← summable_nat_add_iff 1]
      refine hs.congr fun b => ?_
      dsimp only [g]
      rw [if_neg (by simp), show a + 1 + (b + 1) = a + 2 + b by omega]
      ring
  have hg_col : Summable (fun a : ℕ => ∑' b : ℕ, g (a, b)) := by
    rw [← summable_nat_add_iff 2]
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun b => hg_nn (_, b))
      (fun a => ?_) tsum_inv_sq_le_two.1
    have h1 := tsum_inv_cube_le (a + 2) (by omega)
    have hle : ∀ b : ℕ, g (a + 2, b) ≤ (2 : ℝ) / (((a + 2 + b : ℕ) : ℝ) ^ 3) := fun b => by
      dsimp only [g]; rw [if_neg (by simp)]; gcongr; norm_num
    refine le_trans (Summable.tsum_le_tsum hle (hg_row (a + 2)) h1.1) ?_
    simpa [show a + 2 - 1 = a + 1 by omega] using h1.2
  let f : ℤ × ℤ → ℝ := fun ω => g (ω.1.natAbs, ω.2.natAbs)
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω => hg_nn _
  have hf_row : ∀ m : ℤ, Summable (fun n : ℤ => f (m, n)) := fun m => by
    refine Summable.of_nat_of_neg_add_one
      ((hg_row m.natAbs).congr fun b => rfl)
      (((summable_nat_add_iff 1).mpr (hg_row m.natAbs)).congr fun b => ?_)
    have : (-(b + 1 : ℤ)).natAbs = b + 1 := by omega
    simp only [f, this]
  have hf_row_le : ∀ m : ℤ, (∑' n : ℤ, f (m, n)) ≤ 2 * ∑' b : ℕ, g (m.natAbs, b) := fun m => by
    rw [tsum_int_split (hf_row m)]
    have h0 : f (m, 0) + (∑' k : ℕ, f (m, ((k + 1 : ℕ) : ℤ))) = ∑' b : ℕ, g (m.natAbs, b) := by
      rw [(hg_row m.natAbs).tsum_eq_zero_add]; rfl
    have hneg : (∑' k : ℕ, f (m, -((k + 1 : ℕ) : ℤ))) ≤ ∑' b : ℕ, g (m.natAbs, b) := by
      rw [(hg_row m.natAbs).tsum_eq_zero_add]
      have heq : (∑' k : ℕ, f (m, -((k + 1 : ℕ) : ℤ))) = ∑' k : ℕ, g (m.natAbs, k + 1) :=
        tsum_congr fun k => by
          have : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
          simp only [f, this]
      linarith [hg_nn (m.natAbs, 0)]
    linarith
  have hf_col : Summable (fun m : ℤ => ∑' n : ℤ, f (m, n)) := by
    refine Summable.of_nat_of_neg_add_one
      (Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => hf_nn _)
        (fun a => hf_row_le (a : ℤ)) (hg_col.mul_left 2))
      (Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => hf_nn _)
        (fun a => ?_) (((summable_nat_add_iff 1).mpr hg_col).mul_left 2))
    have ha : (-(a + 1 : ℤ)).natAbs = a + 1 := by omega
    simpa only [ha] using hf_row_le (-(a + 1 : ℤ))
  have hf : Summable f := (summable_prod_of_nonneg hf_nn).mpr ⟨hf_row, hf_col⟩
  refine (hf.comp_injective Subtype.val_injective).congr fun ω => ?_
  have hne : (ω.1.1.natAbs, ω.1.2.natAbs) ≠ (0, 0) := by
    intro h; apply ω.2
    have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    ext <;> dsimp <;> omega
  simp only [Function.comp_apply, f, g, if_neg hne]

/-- Summability of the Weierstrass `℘` series for any `z : ℂ` when `s = c * I` with `c ≥ 1`. -/
private lemma summable_weierstrass_imag {c : ℝ} (hc : 1 ≤ c) (z : ℂ) :
    Summable (fun ω : {ω : ℤ × ℤ // ω ≠ (0, 0)} =>
      (((z - ((ω.1.1 : ℂ) * ((c : ℂ) * I) + (ω.1.2 : ℂ))) ^ 2)⁻¹ -
        ((((ω.1.1 : ℂ) * ((c : ℂ) * I) + (ω.1.2 : ℂ)) ^ 2)⁻¹))) := by
  set s : ℂ := (c : ℂ) * I
  have hnorm_ge : ∀ m n : ℤ, ((m.natAbs + n.natAbs : ℕ) : ℝ) / 2 ≤
      ‖(m : ℂ) * s + (n : ℂ)‖ := by
    intro m n
    have hre : ((m : ℂ) * s + (n : ℂ)).re = (n : ℝ) := by simp [s]
    have him : ((m : ℂ) * s + (n : ℂ)).im = (m : ℝ) * c := by simp [s]
    have h1 : (n.natAbs : ℝ) ≤ ‖(m : ℂ) * s + (n : ℂ)‖ := by
      rw [← abs_intCast_real n, ← hre]; exact Complex.abs_re_le_norm _
    have h2 : (m.natAbs : ℝ) ≤ ‖(m : ℂ) * s + (n : ℂ)‖ := by
      have : (m.natAbs : ℝ) ≤ |(m : ℝ) * c| := by
        rw [abs_mul, abs_intCast_real m, abs_of_pos (by linarith)]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) hc
      exact le_trans this (him ▸ Complex.abs_im_le_norm _)
    push_cast; linarith
  set K : ℕ := Nat.ceil (4 * ‖z‖) + 1
  let B : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)).erase (0, 0)
  let F : Finset {ω : ℤ × ℤ // ω ≠ (0, 0)} :=
    B.attach.map ⟨fun x : {ω // ω ∈ B} => (⟨x.1, (Finset.mem_erase.mp x.2).1⟩ :
        {ω : ℤ × ℤ // ω ≠ (0, 0)}),
      fun _ _ h => Subtype.ext (congrArg (Subtype.val : {ω : ℤ × ℤ // ω ≠ (0, 0)} → ℤ × ℤ) h)⟩
  refine Summable.of_norm ?_
  rw [← Finset.summable_compl_iff F]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)
    ((summable_lattice_inv_cube.mul_left (80 * (‖z‖ + 1))).subtype _)
  have hxF : x.1 ∉ F := x.2
  have hbig : (K : ℝ) < ((x.1.1.1.natAbs + x.1.1.2.natAbs : ℕ) : ℝ) := by
    by_contra hle; rw [not_lt] at hle
    have hleN : x.1.1.1.natAbs + x.1.1.2.natAbs ≤ K := by exact_mod_cast hle
    have hmem : x.1.1 ∈ B := by
      refine Finset.mem_erase.mpr ⟨x.1.2, ?_⟩
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; omega
    exact hxF (Finset.mem_map.mpr ⟨⟨x.1.1, hmem⟩, Finset.mem_attach _ _, rfl⟩)
  set w : ℂ := (x.1.1.1 : ℂ) * s + (x.1.1.2 : ℂ)
  have hL_pos : (0 : ℝ) < ((x.1.1.1.natAbs + x.1.1.2.natAbs : ℕ) : ℝ) :=
    lt_trans (by positivity) hbig
  have hw_ge : ((x.1.1.1.natAbs + x.1.1.2.natAbs : ℕ) : ℝ) / 2 ≤ ‖w‖ :=
    hnorm_ge x.1.1.1 x.1.1.2
  have hw_2z : 2 * ‖z‖ ≤ ‖w‖ := by
    have : 4 * ‖z‖ ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith [Nat.le_ceil (4 * ‖z‖)]
    linarith
  calc ‖((z - w) ^ 2)⁻¹ - (w ^ 2)⁻¹‖
      ≤ 10 * ‖z‖ / ‖w‖ ^ 3 :=
        weierstrass_term_norm hw_2z (lt_of_lt_of_le (half_pos hL_pos) hw_ge)
    _ ≤ 10 * (‖z‖ + 1) / (((x.1.1.1.natAbs + x.1.1.2.natAbs : ℕ) : ℝ) / 2) ^ 3 :=
        div_le_div₀ (by positivity) (by linarith) (pow_pos (half_pos hL_pos) 3)
          (pow_le_pow_left₀ (half_pos hL_pos).le hw_ge 3)
    _ = 80 * (‖z‖ + 1) *
          ((1 : ℝ) / (((x.1.1.1.natAbs + x.1.1.2.natAbs : ℕ) : ℝ) ^ 3)) := by ring

/-- Weight-`2` `SL₂(ℤ)` transformation of `s ↦ weierstrassP s (1 / 2)`. -/
private lemma slash_weierstrassP_half (σ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : σ.det = 1)
    {s : ℂ} (hs : 0 < s.im) :
    weightTwoSlash (fun t => weierstrassP t (1 / 2)) σ s =
      weierstrassP s (((σ 1 0 : ℂ) / 2) * s + (σ 1 1 : ℂ) / 2) := by
  set A : ℤ := σ 0 0
  set B : ℤ := σ 0 1
  set C : ℤ := σ 1 0
  set D : ℤ := σ 1 1
  have hAD : A * D - B * C = 1 := by simpa [Matrix.det_fin_two, A, B, C, D] using hdet
  set J : ℂ := (C : ℂ) * s + (D : ℂ)
  have hJ0 : J ≠ 0 := by
    intro h
    have him : (C : ℝ) * s.im = 0 := by simpa [J] using congrArg Complex.im h
    have hC0 : C = 0 := by
      rcases mul_eq_zero.mp him with hC | hsi
      · exact_mod_cast hC
      · linarith
    have hD0 : D = 0 := by
      have hre : (D : ℝ) = 0 := by simpa [J, hC0] using congrArg Complex.re h
      exact_mod_cast hre
    rw [hC0, hD0] at hAD; norm_num at hAD
  set s' : ℂ := ((A : ℂ) * s + (B : ℂ)) / J
  set z₁ : ℂ := ((C : ℂ) / 2) * s + (D : ℂ) / 2
  have hz₁ : (1 / 2 : ℂ) * J = z₁ := by dsimp [J, z₁]; ring
  let lin : ℤ × ℤ → ℤ × ℤ := fun ω => (ω.1 * A + ω.2 * C, ω.1 * B + ω.2 * D)
  let inv : ℤ × ℤ → ℤ × ℤ := fun ω => (ω.1 * D - ω.2 * C, -ω.1 * B + ω.2 * A)
  have hli : ∀ ω, inv (lin ω) = ω := fun ⟨m, n⟩ => by
    ext <;> dsimp [lin, inv]
    · linear_combination m * hAD
    · linear_combination n * hAD
  have hri : ∀ ω, lin (inv ω) = ω := fun ⟨u, v⟩ => by
    ext <;> dsimp [lin, inv]
    · linear_combination u * hAD
    · linear_combination v * hAD
  have hlin0 : lin (0, 0) = (0, 0) := by simp [lin]
  have hinv0 : inv (0, 0) = (0, 0) := by simp [inv]
  let e : {ω : ℤ × ℤ // ω ≠ (0, 0)} ≃ {ω : ℤ × ℤ // ω ≠ (0, 0)} :=
    { toFun := fun ω => ⟨lin ω.1, fun h => ω.2 (by rw [← hli ω.1, h, hinv0])⟩
      invFun := fun ω => ⟨inv ω.1, fun h => ω.2 (by rw [← hri ω.1, h, hlin0])⟩
      left_inv := fun ω => Subtype.ext (hli ω.1)
      right_inv := fun ω => Subtype.ext (hri ω.1) }
  have hlat : ∀ m n : ℤ, ((m : ℂ) * s' + (n : ℂ)) * J =
      (((m * A + n * C : ℤ) : ℂ) * s + ((m * B + n * D : ℤ) : ℂ)) := by
    intro m n
    rw [add_mul, mul_assoc, show s' * J = (A : ℂ) * s + (B : ℂ) from div_mul_cancel₀ _ hJ0]
    dsimp [J]; push_cast; ring
  have hterm0 : (J ^ 2)⁻¹ * (((1 / 2 : ℂ) ^ 2)⁻¹) = (z₁ ^ 2)⁻¹ := by
    rw [← hz₁, mul_pow, mul_inv, mul_comm]
  have hterm : ∀ ω : {ω : ℤ × ℤ // ω ≠ (0, 0)},
      (J ^ 2)⁻¹ * ((((1 / 2 : ℂ) - ((ω.1.1 : ℂ) * s' + (ω.1.2 : ℂ))) ^ 2)⁻¹ -
          ((((ω.1.1 : ℂ) * s' + (ω.1.2 : ℂ)) ^ 2)⁻¹)) =
        (((z₁ - (((e ω).1.1 : ℂ) * s + ((e ω).1.2 : ℂ))) ^ 2)⁻¹ -
          (((((e ω).1.1 : ℂ) * s + ((e ω).1.2 : ℂ)) ^ 2)⁻¹)) := by
    intro ω
    have h1 : ((1 / 2 : ℂ) - ((ω.1.1 : ℂ) * s' + (ω.1.2 : ℂ))) * J =
        z₁ - (((e ω).1.1 : ℂ) * s + ((e ω).1.2 : ℂ)) := by
      rw [sub_mul, hz₁, hlat]; rfl
    have h2 : ((ω.1.1 : ℂ) * s' + (ω.1.2 : ℂ)) * J =
        (((e ω).1.1 : ℂ) * s + ((e ω).1.2 : ℂ)) := hlat ω.1.1 ω.1.2
    rw [mul_sub, ← h1, ← h2, mul_pow, mul_pow, mul_inv, mul_inv]
    ring
  dsimp only [weightTwoSlash, weierstrassP]
  change (J ^ 2)⁻¹ * (((1 / 2 : ℂ) ^ 2)⁻¹ + ∑' ω : {ω : ℤ × ℤ // ω ≠ (0, 0)},
      ((((1 / 2 : ℂ) - ((ω.1.1 : ℂ) * s' + (ω.1.2 : ℂ))) ^ 2)⁻¹ -
        ((((ω.1.1 : ℂ) * s' + (ω.1.2 : ℂ)) ^ 2)⁻¹))) =
    (z₁ ^ 2)⁻¹ + ∑' ω : {ω : ℤ × ℤ // ω ≠ (0, 0)},
      (((z₁ - ((ω.1.1 : ℂ) * s + (ω.1.2 : ℂ))) ^ 2)⁻¹ -
        ((((ω.1.1 : ℂ) * s + (ω.1.2 : ℂ)) ^ 2)⁻¹))
  rw [mul_add, hterm0, ← tsum_mul_left]
  congr 1
  simp_rw [hterm]
  exact e.tsum_eq fun ω =>
    (((z₁ - ((ω.1.1 : ℂ) * s + (ω.1.2 : ℂ))) ^ 2)⁻¹ -
      ((((ω.1.1 : ℂ) * s + (ω.1.2 : ℂ)) ^ 2)⁻¹))

/-- Symmetric-box exhaustion convergence for `weierstrassP (540 * I) z`. -/
private lemma tendsto_weierstrassP_box (z : ℂ) :
    Tendsto (fun K : ℕ =>
      (z ^ 2)⁻¹ +
        ∑ ω ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)).erase (0, 0),
          (((z - ((ω.1 : ℂ) * ((540 : ℂ) * I) + (ω.2 : ℂ))) ^ 2)⁻¹ -
            ((((ω.1 : ℂ) * ((540 : ℂ) * I) + (ω.2 : ℂ)) ^ 2)⁻¹)))
      atTop (𝓝 (weierstrassP ((540 : ℂ) * I) z)) := by
  let box : ℕ → Finset (ℤ × ℤ) := fun K =>
    Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)
  let boxNZ : ℕ → Finset {ω : ℤ × ℤ // ω ≠ (0, 0)} := fun K =>
    (box K).subtype (fun ω => ω ≠ (0, 0))
  have hbox_tend : Tendsto boxNZ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro S
    refine ⟨S.sup (fun ω => max ω.1.1.natAbs ω.1.2.natAbs), fun K hK ω hω => ?_⟩
    have hle : max ω.1.1.natAbs ω.1.2.natAbs ≤ K :=
      le_trans (Finset.le_sup
        (f := fun u : {ω : ℤ × ℤ // ω ≠ (0, 0)} => max u.1.1.natAbs u.1.2.natAbs) hω) hK
    rw [Finset.mem_subtype]
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    have h1 : ω.1.1.natAbs ≤ K := le_trans (le_max_left _ _) hle
    have h2 : ω.1.2.natAbs ≤ K := le_trans (le_max_right _ _) hle
    omega
  have hs := summable_weierstrass_imag (c := 540) (by norm_num) z
  have h540 : ((540 : ℝ) : ℂ) = (540 : ℂ) := by norm_num
  refine ((hs.hasSum.comp hbox_tend).const_add ((z ^ 2)⁻¹)).congr fun K => ?_
  congr 1
  dsimp only [Function.comp_def, boxNZ]
  exact Finset.sum_bij (fun b _ => b.1)
    (fun b hb => Finset.mem_erase.mpr ⟨b.2, Finset.mem_subtype.mp hb⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun ω hω => ⟨⟨ω, (Finset.mem_erase.mp hω).1⟩,
      Finset.mem_subtype.mpr (Finset.mem_erase.mp hω).2, rfl⟩)
    (fun _ _ => by rw [h540])

/-- Elementary `O(1/K)` vanishing of the annulus majorant `192 * L * K / (K - L)²`. -/
private lemma tendsto_annulus_bound (L : ℕ) :
    Tendsto (fun K : ℕ => 192 * (L : ℝ) * (K : ℝ) / (((K - L : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m => by push_cast; rfl
  have ht1 : Tendsto (fun m : ℕ =>
      (192 * (L : ℝ) * (((m + 1 + L : ℕ) : ℝ))) / (((m + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) (fun m => ?_)
      (by simpa only [mul_zero] using hinv.const_mul (192 * (L : ℝ) * (1 + (L : ℝ))))
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hnum : ((m + 1 + L : ℕ) : ℝ) ≤ (1 + (L : ℝ)) * ((m + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) L]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 192 * (L : ℝ) * ((m + 1 + L : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
        ≤ 192 * (L : ℝ) * ((1 + (L : ℝ)) * ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity)
      _ = 192 * (L : ℝ) * (1 + (L : ℝ)) * (((m + 1 : ℕ) : ℝ) ^ 2) := by ring
  rw [← tendsto_add_atTop_iff_nat (L + 1)]
  exact ht1.congr fun m => by
    rw [show m + (L + 1) - L = m + 1 by omega, show m + (L + 1) = m + 1 + L by omega]

/-- Lattice invariance of `weierstrassP (540 * I)` at half-period translates `1/2 + k*s + l`. -/
private lemma weierstrassP_half_add_lattice (k l : ℤ) :
    weierstrassP ((540 : ℂ) * I)
        ((1 / 2 : ℂ) + (k : ℂ) * ((540 : ℂ) * I) + (l : ℂ)) =
      weierstrassP ((540 : ℂ) * I) (1 / 2) := by
  set s : ℂ := (540 : ℂ) * I
  let lat : ℤ × ℤ → ℂ := fun ω => (ω.1 : ℂ) * s + (ω.2 : ℂ)
  set z₀ : ℂ := 1 / 2
  set z₁ : ℂ := z₀ + lat (k, l)
  rw [show (1 / 2 : ℂ) + (k : ℂ) * s + (l : ℂ) = z₁ by dsimp [z₁, z₀, lat]; ring]
  let box : ℕ → Finset (ℤ × ℤ) := fun K =>
    Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hdiff_tend := (tendsto_weierstrassP_box z₁).sub (tendsto_weierstrassP_box z₀)
  let h : ℤ × ℤ → ℂ := fun ω => ((z₀ - lat ω) ^ 2)⁻¹
  let shift : ℤ × ℤ ↪ ℤ × ℤ :=
    ⟨fun ω => (ω.1 - k, ω.2 - l), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq => by
      simp only [Prod.mk.injEq] at heq; ext <;> omega⟩
  have hpartial_eq : ∀ K : ℕ,
      ((z₁ ^ 2)⁻¹ + ∑ ω ∈ (box K).erase (0, 0), (((z₁ - lat ω) ^ 2)⁻¹ - ((lat ω) ^ 2)⁻¹)) -
        ((z₀ ^ 2)⁻¹ + ∑ ω ∈ (box K).erase (0, 0), (((z₀ - lat ω) ^ 2)⁻¹ - ((lat ω) ^ 2)⁻¹)) =
      (∑ ω ∈ (box K).map shift \ box K, h ω) - (∑ ω ∈ box K \ (box K).map shift, h ω) := by
    intro K
    have h0mem : (0, 0) ∈ box K := by simp [box]
    have hcollapse : ∀ z : ℂ,
        (z ^ 2)⁻¹ + (∑ ω ∈ (box K).erase (0, 0), (((z - lat ω) ^ 2)⁻¹ - ((lat ω) ^ 2)⁻¹)) =
          (∑ ω ∈ box K, ((z - lat ω) ^ 2)⁻¹) -
            ∑ ω ∈ (box K).erase (0, 0), ((lat ω) ^ 2)⁻¹ := by
      intro z
      rw [Finset.sum_sub_distrib, ← add_sub_assoc]; congr 1
      have h0 : ((z - lat (0, 0)) ^ 2)⁻¹ = (z ^ 2)⁻¹ := by simp [lat]
      rw [← h0, Finset.add_sum_erase _ (fun ω => ((z - lat ω) ^ 2)⁻¹) h0mem]
    rw [hcollapse z₁, hcollapse z₀, sub_sub_sub_cancel_right]
    have hreindex : (∑ ω ∈ box K, ((z₁ - lat ω) ^ 2)⁻¹) = ∑ ω ∈ (box K).map shift, h ω := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [show shift ω = (ω.1 - k, ω.2 - l) from rfl]
      dsimp only [h, z₁, lat]
      congr 2; push_cast; ring
    rw [hreindex]
    have hs1 := Finset.sum_sdiff (s₁ := (box K).map shift ∩ box K) (s₂ := (box K).map shift)
      (f := h) Finset.inter_subset_left
    have hs2 := Finset.sum_sdiff (s₁ := (box K).map shift ∩ box K) (s₂ := box K)
      (f := h) Finset.inter_subset_right
    have hd1 : (box K).map shift \ ((box K).map shift ∩ box K) = (box K).map shift \ box K := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hd2 : box K \ ((box K).map shift ∩ box K) = box K \ (box K).map shift := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [hd1] at hs1; rw [hd2] at hs2
    linear_combination hs2 - hs1
  set L : ℕ := max k.natAbs l.natAbs
  have hbox_card : ∀ M : ℕ, (box M).card = (2 * M + 1) ^ 2 := fun M => by
    simp only [box, Finset.card_product, Int.card_Icc]
    have hM : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [hM, sq]
  have hzero : Tendsto (fun K : ℕ =>
      (∑ ω ∈ (box K).map shift \ box K, h ω) - (∑ ω ∈ box K \ (box K).map shift, h ω))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun K : ℕ =>
      (192 * (L : ℝ) * (K : ℝ)) / (((K - L : ℕ) : ℝ) ^ 2)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (L + 1)] with K hK
      let ann : Finset (ℤ × ℤ) := box (K + L) \ box (K - L)
      have hkL : k.natAbs ≤ L := le_max_left _ _
      have hlL : l.natAbs ≤ L := le_max_right _ _
      have hsub1 : (box K).map shift \ box K ⊆ ann := by
        intro ω hω
        rw [Finset.mem_sdiff, Finset.mem_map] at hω
        obtain ⟨u, hu, rfl⟩ := hω.1
        have hnot : (u.1 - k, u.2 - l) ∉ box K := hω.2
        change (u.1 - k, u.2 - l) ∈ ann
        simp only [ann, Finset.mem_sdiff, box, Finset.mem_product, Finset.mem_Icc] at hu hnot ⊢
        exact ⟨⟨by omega, by omega⟩, fun hh => hnot ⟨by omega, by omega⟩⟩
      have hsub2 : box K \ (box K).map shift ⊆ ann := by
        intro ω hω
        rw [Finset.mem_sdiff] at hω
        refine Finset.mem_sdiff.mpr ⟨?_, fun hin => hω.2 ?_⟩
        · simp only [box, Finset.mem_product, Finset.mem_Icc] at hω ⊢; omega
        · rw [Finset.mem_map]
          refine ⟨(ω.1 + k, ω.2 + l), ?_, by change (ω.1 + k - k, ω.2 + l - l) = ω; ext <;> omega⟩
          simp only [box, Finset.mem_product, Finset.mem_Icc] at hin ⊢; omega
      have hann_sub : box (K - L) ⊆ box (K + L) := by
        intro ω hω; simp only [box, Finset.mem_product, Finset.mem_Icc] at hω ⊢; omega
      have hann_card : (ann.card : ℝ) ≤ 24 * (K : ℝ) * (L : ℝ) := by
        have hc : ann.card = (2 * (K + L) + 1) ^ 2 - (2 * (K - L) + 1) ^ 2 := by
          rw [Finset.card_sdiff_of_subset hann_sub, hbox_card, hbox_card]
        have hnat : (2 * (K + L) + 1) ^ 2 = (2 * (K - L) + 1) ^ 2 + (16 * K * L + 8 * L) := by
          zify [show L ≤ K by omega]; ring
        have hle : ann.card ≤ 24 * K * L := by
          have h1 : ann.card = 16 * K * L + 8 * L := by omega
          have h2 : 1 ≤ K := by omega
          nlinarith
        exact_mod_cast hle
      have hterm_le : ∀ ω ∈ ann, ‖h ω‖ ≤ 4 / (((K - L : ℕ) : ℝ) ^ 2) := by
        intro ω hω
        have hnot : ω ∉ box (K - L) := (Finset.mem_sdiff.mp hω).2
        have hmax : K - L + 1 ≤ max ω.1.natAbs ω.2.natAbs := by
          by_contra hlt; simp only [box, Finset.mem_product, Finset.mem_Icc] at hnot; omega
        have hnorm : ((K - L : ℕ) : ℝ) / 2 ≤ ‖z₀ - lat ω‖ := by
          rcases le_max_iff.mp hmax with hm | hn
          · have him : (z₀ - lat ω).im = -(ω.1 : ℝ) * 540 := by simp [z₀, lat, s]
            have hm' : ((K - L : ℕ) : ℝ) + 1 ≤ |(ω.1 : ℝ)| := by
              rw [abs_intCast_real]; exact_mod_cast hm
            have : ((K - L : ℕ) : ℝ) / 2 ≤ |(z₀ - lat ω).im| := by
              rw [him, abs_mul, abs_neg, show |(540 : ℝ)| = 540 by norm_num]; linarith
            exact le_trans this (Complex.abs_im_le_norm _)
          · have hre : (z₀ - lat ω).re = 1 / 2 - (ω.2 : ℝ) := by simp [z₀, lat, s]
            have hn' : ((K - L : ℕ) : ℝ) + 1 ≤ |(ω.2 : ℝ)| := by
              rw [abs_intCast_real]; exact_mod_cast hn
            have : ((K - L : ℕ) : ℝ) / 2 ≤ |(z₀ - lat ω).re| := by
              rw [hre]
              rcases le_or_gt 0 (ω.2 : ℝ) with hpos | hneg
              · rw [abs_of_nonneg hpos] at hn'; rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_neg hneg] at hn'; rw [abs_of_pos (by linarith)]; linarith
            exact le_trans this (Complex.abs_re_le_norm _)
        have hKL : (0 : ℝ) < ((K - L : ℕ) : ℝ) := by exact_mod_cast (show 0 < K - L by omega)
        dsimp only [h]
        rw [norm_inv, norm_pow, inv_eq_one_div]
        calc (1 : ℝ) / ‖z₀ - lat ω‖ ^ 2
            ≤ 1 / (((K - L : ℕ) : ℝ) / 2) ^ 2 :=
              div_le_div₀ zero_le_one le_rfl (pow_pos (half_pos hKL) 2)
                (pow_le_pow_left₀ (half_pos hKL).le hnorm 2)
          _ = 4 / (((K - L : ℕ) : ℝ) ^ 2) := by ring
      have hsum_le : ∀ T : Finset (ℤ × ℤ), T ⊆ ann →
          ‖∑ ω ∈ T, h ω‖ ≤ 96 * (L : ℝ) * (K : ℝ) / (((K - L : ℕ) : ℝ) ^ 2) := by
        intro T hT
        calc ‖∑ ω ∈ T, h ω‖ ≤ ∑ ω ∈ T, ‖h ω‖ := norm_sum_le T h
          _ ≤ ∑ _ω ∈ T, 4 / (((K - L : ℕ) : ℝ) ^ 2) :=
              Finset.sum_le_sum fun ω hω => hterm_le ω (hT hω)
          _ = (T.card : ℝ) * (4 / (((K - L : ℕ) : ℝ) ^ 2)) := by simp
          _ ≤ (24 * (K : ℝ) * (L : ℝ)) * (4 / (((K - L : ℕ) : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right
                (le_trans (by exact_mod_cast Finset.card_le_card hT) hann_card) (by positivity)
          _ = 96 * (L : ℝ) * (K : ℝ) / (((K - L : ℕ) : ℝ) ^ 2) := by ring
      calc ‖(∑ ω ∈ (box K).map shift \ box K, h ω) - (∑ ω ∈ box K \ (box K).map shift, h ω)‖
          ≤ ‖∑ ω ∈ (box K).map shift \ box K, h ω‖ + ‖∑ ω ∈ box K \ (box K).map shift, h ω‖ :=
            norm_sub_le _ _
        _ ≤ 96 * (L : ℝ) * (K : ℝ) / (((K - L : ℕ) : ℝ) ^ 2) +
              96 * (L : ℝ) * (K : ℝ) / (((K - L : ℕ) : ℝ) ^ 2) :=
            add_le_add (hsum_le _ hsub1) (hsum_le _ hsub2)
        _ = 192 * (L : ℝ) * (K : ℝ) / (((K - L : ℕ) : ℝ) ^ 2) := by ring
    · exact tendsto_annulus_bound L
  exact sub_eq_zero.mp (tendsto_nhds_unique (hdiff_tend.congr hpartial_eq) hzero)

/-- Horizontal slice constant `c₂ = 4 + ∑_{n ≠ 0} ((1/2 - n)⁻² - n⁻²) ≥ 4` (= `2 π² / 3`). -/
private noncomputable def cuspConst : ℝ :=
  4 + ∑' n : {n : ℤ // n ≠ 0}, (((1 / 2 - (n : ℝ)) ^ 2)⁻¹ - ((n : ℝ) ^ 2)⁻¹)

private lemma summable_cusp_int :
    Summable (fun n : ℤ =>
      if n = 0 then (0 : ℝ) else |((1 / 2 - (n : ℝ)) ^ 2)⁻¹ - ((n : ℝ) ^ 2)⁻¹|) := by
  let f : ℤ → ℝ := fun n =>
    if n = 0 then 0 else |((1 / 2 - (n : ℝ)) ^ 2)⁻¹ - ((n : ℝ) ^ 2)⁻¹|
  have hpos : Summable (fun k : ℕ => f ((k + 1 : ℕ) : ℤ)) := by
    refine Summable.of_nonneg_of_le (fun k => by dsimp [f]; split_ifs <;> positivity) (fun k => ?_)
      (tsum_inv_sq_le_two.1.mul_left 5)
    have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    dsimp only [f]; rw [if_neg hne, Int.cast_natCast]
    set u : ℝ := ((k + 1 : ℕ) : ℝ)
    have hu1 : (1 : ℝ) ≤ u := by dsimp [u]; exact_mod_cast Nat.succ_pos k
    have h1 : 0 < (1 / 2 - u) ^ 2 := by nlinarith
    have h2 : 0 < u ^ 2 := by positivity
    have hdiff : ((1 / 2 - u) ^ 2)⁻¹ - (u ^ 2)⁻¹ = (u - 1 / 4) / ((1 / 2 - u) ^ 2 * u ^ 2) := by
      rw [inv_eq_one_div, inv_eq_one_div, div_sub_div 1 1 h1.ne' h2.ne']; congr 1; ring
    have hden : u ^ 4 / 4 ≤ (1 / 2 - u) ^ 2 * u ^ 2 := by
      have hsq : u ^ 2 / 4 ≤ (1 / 2 - u) ^ 2 := by nlinarith
      calc u ^ 4 / 4 = u ^ 2 / 4 * u ^ 2 := by ring
        _ ≤ (1 / 2 - u) ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hsq h2.le
    rw [hdiff, abs_div, abs_of_pos (by nlinarith), abs_of_pos (mul_pos h1 h2)]
    calc (u - 1 / 4) / ((1 / 2 - u) ^ 2 * u ^ 2)
        ≤ u ^ 2 / (u ^ 4 / 4) := div_le_div₀ (by positivity) (by nlinarith) (by positivity) hden
      _ = 4 * (1 / u ^ 2) := by field_simp [show u ≠ 0 by linarith]
      _ ≤ 5 * (1 / u ^ 2) := by linarith [show (0 : ℝ) ≤ 1 / u ^ 2 by positivity]
  have hneg : Summable (fun k : ℕ => f (-((k + 1 : ℕ) : ℤ))) := by
    refine Summable.of_nonneg_of_le (fun k => by dsimp [f]; split_ifs <;> positivity) (fun k => ?_)
      (tsum_inv_sq_le_two.1.mul_left 5)
    have hne : -((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    dsimp only [f]; rw [if_neg hne, Int.cast_neg, Int.cast_natCast, neg_sq]
    set u : ℝ := ((k + 1 : ℕ) : ℝ)
    have hu1 : (1 : ℝ) ≤ u := by dsimp [u]; exact_mod_cast Nat.succ_pos k
    have h1 : 0 < (1 / 2 - -u) ^ 2 := by nlinarith
    have h2 : 0 < u ^ 2 := by positivity
    have hdiff : ((1 / 2 - -u) ^ 2)⁻¹ - (u ^ 2)⁻¹ =
        (-(u + 1 / 4)) / ((1 / 2 - -u) ^ 2 * u ^ 2) := by
      rw [inv_eq_one_div, inv_eq_one_div, div_sub_div 1 1 h1.ne' h2.ne']; congr 1; ring
    have hden : u ^ 4 ≤ (1 / 2 - -u) ^ 2 * u ^ 2 := by
      have hsq : u ^ 2 ≤ (1 / 2 - -u) ^ 2 := by nlinarith
      calc u ^ 4 = u ^ 2 * u ^ 2 := by ring
        _ ≤ (1 / 2 - -u) ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hsq h2.le
    rw [hdiff, abs_div, abs_neg, abs_of_pos (by linarith), abs_of_pos (mul_pos h1 h2)]
    calc (u + 1 / 4) / ((1 / 2 - -u) ^ 2 * u ^ 2)
        ≤ (5 * u ^ 2) / u ^ 4 := div_le_div₀ (by positivity) (by nlinarith) (by positivity) hden
      _ = 5 * (1 / u ^ 2) := by field_simp [show u ≠ 0 by linarith]
  refine Summable.of_nat_of_neg_add_one ((summable_nat_add_iff 1).mp hpos) ?_
  exact hneg.congr fun k => congrArg f (by push_cast; ring)

private lemma cusp_pair_nonneg (k : ℕ) :
    0 ≤ ((1 / 2 - ((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹ - (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ +
      (((1 / 2 - -((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹ - (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
  set u : ℝ := ((k + 1 : ℕ) : ℝ)
  have hu1 : (1 : ℝ) ≤ u := by dsimp only [u]; exact_mod_cast Nat.succ_pos k
  have h1 : 0 < (1 / 2 - u) ^ 2 := by nlinarith
  have h2 : 0 < (1 / 2 - -u) ^ 2 := by nlinarith
  have h3 : 0 < u ^ 2 := by positivity
  have hD : u ^ 2 * (1 / 2 - u) ^ 2 * (1 / 2 - -u) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h3.ne' h1.ne') h2.ne'
  have hpair : ((1 / 2 - u) ^ 2)⁻¹ - (u ^ 2)⁻¹ + (((1 / 2 - -u) ^ 2)⁻¹ - (u ^ 2)⁻¹) =
      (3 / 2 * u ^ 2 - 1 / 8) / (u ^ 2 * (1 / 2 - u) ^ 2 * (1 / 2 - -u) ^ 2) := by
    apply mul_right_cancel₀ hD
    rw [div_mul_cancel₀ _ hD]
    have e1 : ((1 / 2 - u) ^ 2)⁻¹ * (u ^ 2 * (1 / 2 - u) ^ 2 * (1 / 2 - -u) ^ 2) =
        u ^ 2 * (1 / 2 - -u) ^ 2 := by
      rw [show u ^ 2 * (1 / 2 - u) ^ 2 * (1 / 2 - -u) ^ 2 =
        (1 / 2 - u) ^ 2 * (u ^ 2 * (1 / 2 - -u) ^ 2) by ring, inv_mul_cancel_left₀ h1.ne']
    have e2 : ((1 / 2 - -u) ^ 2)⁻¹ * (u ^ 2 * (1 / 2 - u) ^ 2 * (1 / 2 - -u) ^ 2) =
        u ^ 2 * (1 / 2 - u) ^ 2 := by
      rw [show u ^ 2 * (1 / 2 - u) ^ 2 * (1 / 2 - -u) ^ 2 =
        (1 / 2 - -u) ^ 2 * (u ^ 2 * (1 / 2 - u) ^ 2) by ring, inv_mul_cancel_left₀ h2.ne']
    have e3 : (u ^ 2)⁻¹ * (u ^ 2 * (1 / 2 - u) ^ 2 * (1 / 2 - -u) ^ 2) =
        (1 / 2 - u) ^ 2 * (1 / 2 - -u) ^ 2 := by
      rw [mul_assoc, inv_mul_cancel_left₀ h3.ne']
    linear_combination e1 + e2 - 2 * e3
  rw [hpair]
  exact div_nonneg (by nlinarith) (by positivity)

private lemma tsum_int_nonneg_of_pair {g : ℤ → ℝ} (hg : Summable g) (h0 : g 0 = 0)
    (hp : ∀ k : ℕ, 0 ≤ g ((k + 1 : ℕ) : ℤ) + g (-((k + 1 : ℕ) : ℤ))) :
    0 ≤ ∑' n : ℤ, g n := by
  have hs1 : Summable (fun k : ℕ => g ((k + 1 : ℕ) : ℤ)) :=
    hg.comp_injective fun _ _ h => Nat.succ.inj (Int.ofNat.inj h)
  have hs2 : Summable (fun k : ℕ => g (-((k + 1 : ℕ) : ℤ))) :=
    hg.comp_injective fun _ _ h => Nat.succ.inj (Int.ofNat.inj (neg_inj.mp h))
  rw [tsum_int_split hg, h0, zero_add, ← hs1.tsum_add hs2]
  exact tsum_nonneg hp

private lemma tsum_int_le_two_mul_tsum_nat {f : ℤ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (hg : Summable g)
    (hp : ∀ k : ℕ, f (k : ℤ) ≤ g k)
    (hn : ∀ k : ℕ, f (-((k + 1 : ℕ) : ℤ)) ≤ g (k + 1)) :
    Summable f ∧ (∑' n : ℤ, f n) ≤ 2 * ∑' k : ℕ, g k := by
  have hg0 : 0 ≤ g 0 := le_trans (hf 0) (hp 0)
  have hg1 : Summable (fun k : ℕ => g (k + 1)) := (summable_nat_add_iff 1).mpr hg
  have hneg : ∀ k : ℕ, (-(k + 1 : ℤ)) = -((k + 1 : ℕ) : ℤ) := fun k => by push_cast; ring
  have hn' : ∀ k : ℕ, f (-(k + 1 : ℤ)) ≤ g (k + 1) := fun k => (hneg k).symm ▸ hn k
  have hsp : Summable (fun k : ℕ => f (k : ℤ)) := Summable.of_nonneg_of_le (fun _ => hf _) hp hg
  have hsn : Summable (fun k : ℕ => f (-(k + 1 : ℤ))) :=
    Summable.of_nonneg_of_le (fun _ => hf _) hn' hg1
  refine ⟨Summable.of_nat_of_neg_add_one hsp hsn, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hsp hsn]
  have h1 : (∑' k : ℕ, f (k : ℤ)) ≤ ∑' k : ℕ, g k := Summable.tsum_le_tsum hp hsp hg
  have h2 : (∑' k : ℕ, f (-(k + 1 : ℤ))) ≤ ∑' k : ℕ, g (k + 1) :=
    Summable.tsum_le_tsum hn' hsn hg1
  have h3 : (∑' k : ℕ, g (k + 1)) ≤ ∑' k : ℕ, g k := by
    rw [hg.tsum_eq_zero_add]; exact le_add_of_nonneg_left hg0
  rw [two_mul]; exact add_le_add h1 (le_trans h2 h3)

private lemma four_le_cuspConst : 4 ≤ cuspConst := by
  dsimp only [cuspConst]
  let g : ℤ → ℝ := fun n => if n = 0 then 0 else ((1 / 2 - (n : ℝ)) ^ 2)⁻¹ - ((n : ℝ) ^ 2)⁻¹
  have hg : Summable g := Summable.of_abs <| summable_cusp_int.congr fun n => by
    by_cases hn : n = 0
    · simp only [g, if_pos hn, abs_zero]
    · simp only [g, if_neg hn]
  have heq : (∑' n : {n : ℤ // n ≠ 0}, (((1 / 2 - (n : ℝ)) ^ 2)⁻¹ - ((n : ℝ) ^ 2)⁻¹)) =
      ∑' n : ℤ, g n := by
    rw [← tsum_subtype_eq_of_support_subset (f := g) (s := {n : ℤ | n ≠ 0})
      (fun n hn h0 => hn (if_pos h0))]
    exact tsum_congr fun n => (if_neg n.2).symm
  have h0 : 0 ≤ ∑' n : ℤ, g n := tsum_int_nonneg_of_pair hg (if_pos rfl) fun k => by
    have hp : ((k + 1 : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hn : -((k + 1 : ℕ) : ℤ) ≠ 0 := neg_ne_zero.mpr hp
    dsimp only [g]
    rw [if_neg hp, if_neg hn, Int.cast_natCast, Int.cast_neg, Int.cast_natCast, neg_sq]
    exact cusp_pair_nonneg k
  rw [heq]; exact le_add_of_nonneg_right h0

/-- Lattice summand of `℘(s, 1/2)` extended by `0` at `(0, 0)`. -/
private noncomputable def wpHalfTerm (s : ℂ) (ω : ℤ × ℤ) : ℂ :=
  if ω = (0, 0) then 0
  else (((1 / 2 : ℂ) - ((ω.1 : ℂ) * s + (ω.2 : ℂ))) ^ 2)⁻¹ -
    ((((ω.1 : ℂ) * s + (ω.2 : ℂ)) ^ 2)⁻¹)

/-- Termwise cubic decay of `wpHalfTerm s (m, n)` for `m ≠ 0`, `s.im ≥ 60`, `|s.re| ≤ 10`. -/
private lemma wpHalfTerm_row_bound {s : ℂ} (hsim : 60 ≤ s.im) (hsre : |s.re| ≤ 10)
    {m : ℤ} (hm : m ≠ 0) (n : ℤ) :
    ‖wpHalfTerm s (m, n)‖ ≤ 192 / (((40 * m.natAbs + n.natAbs : ℕ) : ℝ) ^ 3) := by
  have hm1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
  set w : ℂ := (m : ℂ) * s + (n : ℂ)
  have hw_im : 60 * (m.natAbs : ℝ) ≤ ‖w‖ := by
    have hwi : |w.im| = (m.natAbs : ℝ) * s.im := by
      rw [show w.im = (m : ℝ) * s.im by simp [w], abs_mul, abs_intCast_real,
        abs_of_pos (by linarith)]
    have h1 : 60 * (m.natAbs : ℝ) ≤ |w.im| := by
      rw [hwi]; nlinarith [show (1 : ℝ) ≤ (m.natAbs : ℝ) by exact_mod_cast hm1]
    exact le_trans h1 (Complex.abs_im_le_norm w)
  have hw4 : 4 ≤ ‖w‖ := by
    have : (1 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast hm1
    linarith
  have hw_lin : ((40 * m.natAbs + n.natAbs : ℕ) : ℝ) / 4 ≤ ‖w‖ := by
    by_cases hn : n.natAbs ≤ 20 * m.natAbs
    · have : ((40 * m.natAbs + n.natAbs : ℕ) : ℝ) ≤ 60 * (m.natAbs : ℝ) := by
        exact_mod_cast (show 40 * m.natAbs + n.natAbs ≤ 60 * m.natAbs by omega)
      linarith
    · rw [not_le] at hn
      have hmx : |(m : ℝ) * s.re| ≤ 10 * (m.natAbs : ℝ) := by
        rw [abs_mul, abs_intCast_real]; nlinarith [Nat.cast_nonneg (α := ℝ) m.natAbs]
      have htri : (n.natAbs : ℝ) ≤ |w.re| + |(m : ℝ) * s.re| := by
        rw [← abs_intCast_real n, show (n : ℝ) = w.re - (m : ℝ) * s.re by simp [w]]
        exact abs_sub _ _
      have hw_re : (n.natAbs : ℝ) - 10 * (m.natAbs : ℝ) ≤ ‖w‖ :=
        le_trans (by linarith) (Complex.abs_re_le_norm w)
      have hn' : 20 * (m.natAbs : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hn.le
      push_cast; linarith
  have hpos : (0 : ℝ) < ((40 * m.natAbs + n.natAbs : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 40 * m.natAbs + n.natAbs by omega)
  dsimp only [wpHalfTerm]; rw [if_neg (fun h => hm (Prod.mk.inj h).1)]
  calc ‖(((1 / 2 : ℂ) - w) ^ 2)⁻¹ - (w ^ 2)⁻¹‖
      ≤ 3 / ‖w‖ ^ 3 := weierstrass_half_term_norm hw4
    _ ≤ 3 / (((40 * m.natAbs + n.natAbs : ℕ) : ℝ) / 4) ^ 3 :=
        div_le_div₀ (by norm_num) le_rfl (pow_pos (by positivity) 3)
          (pow_le_pow_left₀ (by positivity) hw_lin 3)
    _ = 192 / (((40 * m.natAbs + n.natAbs : ℕ) : ℝ) ^ 3) := by ring

/-- Rowwise summability and `O(m⁻²)` bound for `wpHalfTerm s (m, ·)` when `m ≠ 0`. -/
private lemma wpHalfTerm_row_sum {s : ℂ} (hsim : 60 ≤ s.im) (hsre : |s.re| ≤ 10)
    {m : ℤ} (hm : m ≠ 0) :
    Summable (fun n : ℤ => ‖wpHalfTerm s (m, n)‖) ∧
      (∑' n : ℤ, ‖wpHalfTerm s (m, n)‖) ≤ 192 / (((39 * m.natAbs : ℕ) : ℝ) ^ 2) := by
  have hm1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
  have hcube := tsum_inv_cube_le (40 * m.natAbs) (by omega)
  have h39 : ((39 * m.natAbs : ℕ) : ℝ) ≤ ((40 * m.natAbs - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 39 * m.natAbs ≤ 40 * m.natAbs - 1 by omega)
  have hpos39 : (0 : ℝ) < ((39 * m.natAbs : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 39 * m.natAbs by omega)
  have hinv_le : (1 : ℝ) / (((40 * m.natAbs - 1 : ℕ) : ℝ) ^ 2) ≤
      1 / (((39 * m.natAbs : ℕ) : ℝ) ^ 2) :=
    div_le_div₀ zero_le_one le_rfl (pow_pos hpos39 2) (pow_le_pow_left₀ hpos39.le h39 2)
  have hres := tsum_int_le_two_mul_tsum_nat
    (f := fun n : ℤ => ‖wpHalfTerm s (m, n)‖)
    (g := fun k : ℕ => (96 : ℝ) * ((2 : ℝ) / (((40 * m.natAbs + k : ℕ) : ℝ) ^ 3)))
    (fun _ => norm_nonneg _) (hcube.1.mul_left 96)
    (fun k => by
      have hb := wpHalfTerm_row_bound hsim hsre hm (k : ℤ)
      rw [Int.natAbs_natCast] at hb
      exact le_trans hb (le_of_eq (by ring)))
    (fun k => by
      have hb := wpHalfTerm_row_bound hsim hsre hm (-((k + 1 : ℕ) : ℤ))
      have ha : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
      rw [ha] at hb
      exact le_trans hb (le_of_eq (by ring)))
  refine ⟨hres.1, le_trans hres.2 ?_⟩
  rw [tsum_mul_left]
  calc (2 : ℝ) * ((96 : ℝ) * ∑' k : ℕ, (2 : ℝ) / (((40 * m.natAbs + k : ℕ) : ℝ) ^ 3))
      ≤ 2 * (96 * (1 / (((39 * m.natAbs : ℕ) : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_trans hcube.2 hinv_le) (by norm_num)) (by norm_num)
    _ = 192 / (((39 * m.natAbs : ℕ) : ℝ) ^ 2) := by ring

/-- Cusp approximation: for `s.im ≥ 60` and `|s.re| ≤ 10`, `‖℘(s, 1/2) - c₂‖ ≤ 1`. -/
private lemma weierstrassP_half_approx {s : ℂ} (hsim : 60 ≤ s.im) (hsre : |s.re| ≤ 10) :
    ‖weierstrassP s (1 / 2) - (cuspConst : ℂ)‖ ≤ 1 := by
  let term : ℤ × ℤ → ℂ := wpHalfTerm s
  have hrow_sum : ∀ m : ℤ, m ≠ 0 →
      Summable (fun n : ℤ => ‖term (m, n)‖) ∧
        (∑' n : ℤ, ‖term (m, n)‖) ≤ 192 / (((39 * m.natAbs : ℕ) : ℝ) ^ 2) :=
    fun m hm => wpHalfTerm_row_sum hsim hsre hm
  have hrow0 : Summable (fun n : ℤ => ‖term (0, n)‖) := by
    refine summable_cusp_int.congr fun n => ?_
    by_cases hn : n = 0
    · simp [term, wpHalfTerm, hn]
    · have hne : ((0 : ℤ), n) ≠ (0, 0) := by simp [hn]
      have hc : (((1 / 2 : ℂ) - ((0 : ℂ) * s + (n : ℂ))) ^ 2)⁻¹ -
          ((((0 : ℂ) * s + (n : ℂ)) ^ 2)⁻¹) =
          ((((1 / 2 - (n : ℝ)) ^ 2)⁻¹ - ((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
        push_cast; ring
      dsimp only [term, wpHalfTerm]
      rw [if_neg hn, if_neg hne, Int.cast_zero, hc, Complex.norm_real, Real.norm_eq_abs]
  have hrows : ∀ m : ℤ, Summable (fun n : ℤ => ‖term (m, n)‖) := fun m =>
    if hm : m = 0 then hm ▸ hrow0 else (hrow_sum m hm).1
  let maj2 : ℕ → ℝ := fun k => (192 / 1521 : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) ^ 2))
  have hmaj2 : Summable maj2 := tsum_inv_sq_le_two.1.mul_left (192 / 1521 : ℝ)
  have hmaj2_le : (∑' k : ℕ, maj2 k) ≤ 384 / 1521 := by
    dsimp only [maj2]; rw [tsum_mul_left]; linarith [tsum_inv_sq_le_two.2]
  have hcol_pos : Summable (fun k : ℕ => ∑' n : ℤ, ‖term (((k + 1 : ℕ) : ℤ), n)‖) ∧
      (∑' k : ℕ, ∑' n : ℤ, ‖term (((k + 1 : ℕ) : ℤ), n)‖) ≤ 384 / 1521 := by
    have hle : ∀ k : ℕ, (∑' n : ℤ, ‖term (((k + 1 : ℕ) : ℤ), n)‖) ≤ maj2 k := fun k => by
      have hm : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hma : ((k + 1 : ℕ) : ℤ).natAbs = k + 1 := by omega
      refine le_trans (hrow_sum _ hm).2 (le_of_eq ?_)
      rw [hma, Nat.cast_mul, mul_pow, show ((39 : ℕ) : ℝ) ^ 2 = 1521 by norm_num,
        div_eq_mul_inv, mul_inv]
      dsimp only [maj2]; ring
    have hs := Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) hle hmaj2
    exact ⟨hs, le_trans (Summable.tsum_le_tsum hle hs hmaj2) hmaj2_le⟩
  have hcol_neg : Summable (fun k : ℕ => ∑' n : ℤ, ‖term (-((k + 1 : ℕ) : ℤ), n)‖) ∧
      (∑' k : ℕ, ∑' n : ℤ, ‖term (-((k + 1 : ℕ) : ℤ), n)‖) ≤ 384 / 1521 := by
    have hle : ∀ k : ℕ, (∑' n : ℤ, ‖term (-((k + 1 : ℕ) : ℤ), n)‖) ≤ maj2 k := fun k => by
      have hm : -((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hma : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
      refine le_trans (hrow_sum _ hm).2 (le_of_eq ?_)
      rw [hma, Nat.cast_mul, mul_pow, show ((39 : ℕ) : ℝ) ^ 2 = 1521 by norm_num,
        div_eq_mul_inv, mul_inv]
      dsimp only [maj2]; ring
    have hs := Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) hle hmaj2
    exact ⟨hs, le_trans (Summable.tsum_le_tsum hle hs hmaj2) hmaj2_le⟩
  have hcol : Summable (fun m : ℤ => ∑' n : ℤ, ‖term (m, n)‖) :=
    Summable.of_nat_of_neg_add_one
      ((summable_nat_add_iff 1).mp hcol_pos.1)
      (hcol_neg.1.congr fun k => by rw [show (-(k + 1 : ℤ)) = -((k + 1 : ℕ) : ℤ) by omega])
  have htot : Summable term :=
    Summable.of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨hrows, hcol⟩)
  have hwp_split : weierstrassP s (1 / 2) - (cuspConst : ℂ) =
      (∑' k : ℕ, ∑' n : ℤ, term (((k + 1 : ℕ) : ℤ), n)) +
        (∑' k : ℕ, ∑' n : ℤ, term (-((k + 1 : ℕ) : ℤ), n)) := by
    have h1 : (∑' ω : {ω : ℤ × ℤ // ω ≠ (0, 0)},
        ((((1 / 2 : ℂ) - ((ω.1.1 : ℂ) * s + (ω.1.2 : ℂ))) ^ 2)⁻¹ -
          ((((ω.1.1 : ℂ) * s + (ω.1.2 : ℂ)) ^ 2)⁻¹))) = ∑' ω : ℤ × ℤ, term ω := by
      rw [← tsum_subtype_eq_of_support_subset (f := term) (s := {ω : ℤ × ℤ | ω ≠ (0, 0)})
        (fun ω hω => by by_contra h; exact hω (by simp [term, wpHalfTerm, not_not.mp h]))]
      exact tsum_congr fun ω => by dsimp only [term, wpHalfTerm]; rw [if_neg ω.2]
    have h2 : (∑' ω : ℤ × ℤ, term ω) = ∑' m : ℤ, ∑' n : ℤ, term (m, n) :=
      htot.tsum_prod' fun m => Summable.of_norm (hrows m)
    have hm_sum : Summable (fun m : ℤ => ∑' n : ℤ, term (m, n)) :=
      Summable.of_norm_bounded hcol fun m => norm_tsum_le_tsum_norm (hrows m)
    have h0_eq : (∑' n : ℤ, term (0, n)) =
        ((∑' n : {n : ℤ // n ≠ 0}, (((1 / 2 - (n : ℝ)) ^ 2)⁻¹ - ((n : ℝ) ^ 2)⁻¹) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum,
        ← tsum_subtype_eq_of_support_subset (f := fun n : ℤ => term (0, n))
          (s := {n : ℤ | n ≠ 0})
          (fun n hn => by by_contra h; exact hn (by simp [term, wpHalfTerm, not_not.mp h]))]
      refine tsum_congr fun n => ?_
      have hne : ((0 : ℤ), n.1) ≠ (0, 0) := fun h => n.2 (Prod.mk.inj h).2
      dsimp only [term, wpHalfTerm]; rw [if_neg hne]; push_cast; ring
    have h4 : (((1 / 2 : ℂ) ^ 2)⁻¹) = (4 : ℂ) := by norm_num
    dsimp only [weierstrassP, cuspConst]
    rw [h4, h1, h2, tsum_int_split hm_sum, h0_eq]
    push_cast; ring
  have htp : ‖∑' k : ℕ, ∑' n : ℤ, term (((k + 1 : ℕ) : ℤ), n)‖ ≤ 384 / 1521 := by
    have hsk : Summable (fun k : ℕ => ‖∑' n : ℤ, term (((k + 1 : ℕ) : ℤ), n)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun _ => norm_tsum_le_tsum_norm (hrows _)) hcol_pos.1
    exact le_trans (norm_tsum_le_tsum_norm hsk)
      (le_trans (Summable.tsum_le_tsum (fun _ => norm_tsum_le_tsum_norm (hrows _))
        hsk hcol_pos.1) hcol_pos.2)
  have htn : ‖∑' k : ℕ, ∑' n : ℤ, term (-((k + 1 : ℕ) : ℤ), n)‖ ≤ 384 / 1521 := by
    have hsk : Summable (fun k : ℕ => ‖∑' n : ℤ, term (-((k + 1 : ℕ) : ℤ), n)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun _ => norm_tsum_le_tsum_norm (hrows _)) hcol_neg.1
    exact le_trans (norm_tsum_le_tsum_norm hsk)
      (le_trans (Summable.tsum_le_tsum (fun _ => norm_tsum_le_tsum_norm (hrows _))
        hsk hcol_neg.1) hcol_neg.2)
  rw [hwp_split]
  calc ‖(∑' k : ℕ, ∑' n : ℤ, term (((k + 1 : ℕ) : ℤ), n)) +
          (∑' k : ℕ, ∑' n : ℤ, term (-((k + 1 : ℕ) : ℤ), n))‖
      ≤ ‖∑' k : ℕ, ∑' n : ℤ, term (((k + 1 : ℕ) : ℤ), n)‖ +
          ‖∑' k : ℕ, ∑' n : ℤ, term (-((k + 1 : ℕ) : ℤ), n)‖ := norm_add_le _ _
    _ ≤ 384 / 1521 + 384 / 1521 := add_le_add htp htn
    _ ≤ 1 := by norm_num

end Mo438009

theorem OMA.disproof : ¬(type_of% @OMA.S_mo_438009.main) := by
  intro hmain
  obtain ⟨Twp, hTwp⟩ := hmain 3 Nat.prime_three
  set τ₀ : ℂ := (180 : ℂ) * I
  have hτ₀ : 0 < τ₀.im := by simp [τ₀]
  have hnd2 : ¬(((2 : ℕ) : ℤ) ∣ (0 : ℤ) ∧ ((2 : ℕ) : ℤ) ∣ (1 : ℤ)) := by
    rintro ⟨_, h⟩; omega
  have hnd6 : ¬(((6 : ℕ) : ℤ) ∣ (0 : ℤ) ∧ ((6 : ℕ) : ℤ) ∣ (3 : ℤ)) := by
    rintro ⟨_, h⟩; omega
  have heq2 := hTwp 2 (by norm_num) 0 1 hnd2 τ₀ hτ₀
  have heq6 := hTwp 6 (by norm_num) 0 3 hnd6 τ₀ hτ₀
  rw [show (((0 : ℤ) : ℂ) / ((2 : ℕ) : ℂ)) * τ₀ + ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
    (1 / 2 : ℂ) by norm_num] at heq2
  rw [show (((0 : ℤ) : ℂ) / ((6 : ℕ) : ℂ)) * τ₀ + ((3 : ℤ) : ℂ) / ((6 : ℕ) : ℂ) =
    (1 / 2 : ℂ) by norm_num] at heq6
  have hcollision : heckeTp 3 2 (torsionWeierstrassP 2 0 1) τ₀ =
      heckeTp 3 6 (torsionWeierstrassP 6 0 3) τ₀ := heq2.symm.trans heq6
  have hf2 : torsionWeierstrassP 2 0 1 = fun t => weierstrassP t (1 / 2) := by
    ext t; simp [torsionWeierstrassP]
  have hf6 : torsionWeierstrassP 6 0 3 = fun t => weierstrassP t (1 / 2) := by
    ext t; dsimp [torsionWeierstrassP]; congr 1; norm_num
  rw [hf2, hf6] at hcollision
  have hre_ge : ∀ s : ℂ, 60 ≤ s.im → |s.re| ≤ 10 →
      Mo438009.cuspConst - 1 ≤ (weierstrassP s (1 / 2)).re := by
    intro s hsi hsr
    have h1 : |(weierstrassP s (1 / 2) - (Mo438009.cuspConst : ℂ)).re| ≤ 1 :=
      le_trans (Complex.abs_re_le_norm _) (Mo438009.weierstrassP_half_approx hsi hsr)
    simp only [sub_re, ofReal_re] at h1
    linarith [(abs_le.mp h1).1]
  have hre_le : ∀ s : ℂ, 60 ≤ s.im → |s.re| ≤ 10 →
      (weierstrassP s (1 / 2)).re ≤ Mo438009.cuspConst + 1 := by
    intro s hsi hsr
    have h1 : |(weierstrassP s (1 / 2) - (Mo438009.cuspConst : ℂ)).re| ≤ 1 :=
      le_trans (Complex.abs_re_le_norm _) (Mo438009.weierstrassP_half_approx hsi hsr)
    simp only [sub_re, ofReal_re] at h1
    linarith [(abs_le.mp h1).2]
  have hdiam : ∃ σ : Matrix (Fin 2) (Fin 2) ℤ, IsPrincipalDiamond 3 2 σ :=
    Mo438009.exists_diamond_3_2
  have hslash : ∀ σ : Matrix (Fin 2) (Fin 2) ℤ, IsPrincipalDiamond 3 2 σ →
      weightTwoSlash (fun t => weierstrassP t (1 / 2)) σ (((3 : ℕ) : ℂ) * τ₀) =
        weierstrassP ((540 : ℂ) * I) (1 / 2) := by
    intro σ ⟨hdet, _, _, ⟨k, hk⟩, ⟨l, hl⟩⟩
    have h3τ : ((3 : ℕ) : ℂ) * τ₀ = (540 : ℂ) * I := by dsimp [τ₀]; ring
    rw [h3τ, Mo438009.slash_weierstrassP_half σ hdet (by simp)]
    have hC : σ 1 0 = 2 * k := by simpa using hk
    have hD : σ 1 1 = 2 * (l + 1) + 1 := by simp only [Nat.cast_ofNat] at hl; omega
    rw [show ((σ 1 0 : ℂ) / 2) * ((540 : ℂ) * I) + (σ 1 1 : ℂ) / 2 =
      (1 / 2 : ℂ) + (k : ℂ) * ((540 : ℂ) * I) + ((l + 1 : ℤ) : ℂ) by rw [hC, hD]; push_cast; ring]
    exact Mo438009.weierstrassP_half_add_lattice k (l + 1)
  have hre2 : 4 * Mo438009.cuspConst - 4 ≤
      (heckeTp 3 2 (fun t => weierstrassP t (1 / 2)) τ₀).re := by
    dsimp only [heckeTp]
    rw [dif_pos hdiam, hslash hdiam.choose hdiam.choose_spec]
    have hsum_re : ∀ j ∈ Finset.range 3,
        Mo438009.cuspConst - 1 ≤
          (weierstrassP ((τ₀ + (j : ℂ) * ((2 : ℕ) : ℂ)) / ((3 : ℕ) : ℂ)) (1 / 2)).re := by
      intro j hj
      have hjlt : j < 3 := Finset.mem_range.mp hj
      refine hre_ge _ (by simp [τ₀]; norm_num) ?_
      have hre : ((τ₀ + (j : ℂ) * ((2 : ℕ) : ℂ)) / ((3 : ℕ) : ℂ)).re = (j : ℝ) * 2 / 3 := by
        simp [τ₀, div_eq_mul_inv]
      rw [hre, abs_of_nonneg (by positivity)]
      have : (j : ℝ) ≤ 2 := by exact_mod_cast (show j ≤ 2 by omega)
      linarith
    have h540 : Mo438009.cuspConst - 1 ≤ (weierstrassP ((540 : ℂ) * I) (1 / 2)).re :=
      hre_ge _ (by simp; norm_num) (by simp)
    have hre_split : ((((3 : ℕ) : ℂ))⁻¹ *
          (∑ j ∈ Finset.range 3,
            weierstrassP ((τ₀ + (j : ℂ) * ((2 : ℕ) : ℂ)) / ((3 : ℕ) : ℂ)) (1 / 2)) +
          ((3 : ℕ) : ℂ) * weierstrassP ((540 : ℂ) * I) (1 / 2)).re =
        (1 / 3 : ℝ) * (∑ j ∈ Finset.range 3,
            (weierstrassP ((τ₀ + (j : ℂ) * ((2 : ℕ) : ℂ)) / ((3 : ℕ) : ℂ)) (1 / 2)).re) +
          3 * (weierstrassP ((540 : ℂ) * I) (1 / 2)).re := by
      simp [Complex.re_sum]
    rw [hre_split]
    have hsr : 3 * (Mo438009.cuspConst - 1) ≤ ∑ j ∈ Finset.range 3,
        (weierstrassP ((τ₀ + (j : ℂ) * ((2 : ℕ) : ℂ)) / ((3 : ℕ) : ℂ)) (1 / 2)).re := by
      calc 3 * (Mo438009.cuspConst - 1)
          = ∑ _j ∈ Finset.range 3, (Mo438009.cuspConst - 1) := by simp; ring
        _ ≤ _ := Finset.sum_le_sum hsum_re
    linarith
  have hre6 : (heckeTp 3 6 (fun t => weierstrassP t (1 / 2)) τ₀).re ≤
      Mo438009.cuspConst + 1 := by
    dsimp only [heckeTp]
    rw [dif_neg Mo438009.not_exists_diamond_3_6]
    have hsum_re : ∀ j ∈ Finset.range 3,
        (weierstrassP ((τ₀ + (j : ℂ) * ((6 : ℕ) : ℂ)) / ((3 : ℕ) : ℂ)) (1 / 2)).re ≤
          Mo438009.cuspConst + 1 := by
      intro j hj
      have hjlt : j < 3 := Finset.mem_range.mp hj
      refine hre_le _ (by simp [τ₀]; norm_num) ?_
      have hre : ((τ₀ + (j : ℂ) * ((6 : ℕ) : ℂ)) / ((3 : ℕ) : ℂ)).re = (j : ℝ) * 2 := by
        simp [τ₀, div_eq_mul_inv]; ring
      rw [hre, abs_of_nonneg (by positivity)]
      have : (j : ℝ) ≤ 2 := by exact_mod_cast (show j ≤ 2 by omega)
      linarith
    have hre_split : ((((3 : ℕ) : ℂ))⁻¹ *
        (∑ j ∈ Finset.range 3,
          weierstrassP ((τ₀ + (j : ℂ) * ((6 : ℕ) : ℂ)) / ((3 : ℕ) : ℂ)) (1 / 2))).re =
        (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
          (weierstrassP ((τ₀ + (j : ℂ) * ((6 : ℕ) : ℂ)) / ((3 : ℕ) : ℂ)) (1 / 2)).re := by
      simp [Complex.re_sum]
    rw [hre_split]
    have hsr : (∑ j ∈ Finset.range 3,
        (weierstrassP ((τ₀ + (j : ℂ) * ((6 : ℕ) : ℂ)) / ((3 : ℕ) : ℂ)) (1 / 2)).re) ≤
        3 * (Mo438009.cuspConst + 1) := by
      calc _ ≤ ∑ _j ∈ Finset.range 3, (Mo438009.cuspConst + 1) := Finset.sum_le_sum hsum_re
        _ = 3 * (Mo438009.cuspConst + 1) := by simp; ring
    linarith
  have hc4 : 4 ≤ Mo438009.cuspConst := Mo438009.four_le_cuspConst
  rw [hcollision] at hre2
  linarith
