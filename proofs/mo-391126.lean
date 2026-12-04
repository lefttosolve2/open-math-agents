import OMAStatements.S_mo_391126

open Set Filter Topology

namespace OMA.S_mo_391126

/-! ## Step 1: Partition sequence `a n = 1 / √(n + 1)` and smooth bump `φ` -/

private noncomputable def a (n : ℕ) : ℝ := 1 / Real.sqrt ((n : ℝ) + 1)

private lemma a_zero : a 0 = 1 := by simp [a]

private lemma a_pos (n : ℕ) : 0 < a n := by
  unfold a
  positivity

private lemma a_succ_lt (n : ℕ) : a (n + 1) < a n := by
  unfold a
  have h1 : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) := by positivity
  have h2 : Real.sqrt ((n : ℝ) + 1) < Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    push_cast
    linarith
  exact one_div_lt_one_div_of_lt h1 h2

private lemma a_strictAnti : StrictAnti a :=
  strictAnti_nat_of_succ_lt a_succ_lt

private lemma a_tendsto_zero : Tendsto a atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp h1
  exact (tendsto_inv_atTop_zero.comp h2).congr fun n => by simp [a, one_div]

private noncomputable def L (n : ℕ) : ℝ := a n - a (n + 1)

private lemma L_pos (n : ℕ) : 0 < L n := sub_pos.mpr (a_succ_lt n)

private noncomputable def H (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private lemma H_pos (n : ℕ) : 0 < H n := by
  unfold H
  positivity

private lemma H_eq_a_succ_sq (n : ℕ) : H n = (a (n + 1)) ^ 2 := by
  unfold H a
  rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  push_cast
  ring

private lemma exists_a_succ_lt {x : ℝ} (hx : 0 < x) : ∃ n : ℕ, a (n + 1) < x := by
  have h := (a_tendsto_zero.eventually (gt_mem_nhds hx)).exists
  rcases h with ⟨n, hn⟩
  exact ⟨n, lt_trans (a_succ_lt n) hn⟩

private noncomputable def idx (x : ℝ) : ℕ :=
  if h : 0 < x then Nat.find (exists_a_succ_lt h) else 0

private lemma a_succ_lt_of_idx {x : ℝ} (hx : 0 < x) : a (idx x + 1) < x := by
  simp only [idx, dif_pos hx]
  exact Nat.find_spec (exists_a_succ_lt hx)

private lemma le_a_of_idx {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : x ≤ a (idx x) := by
  simp only [idx, dif_pos hx0]
  generalize_proofs hspec
  cases hn : Nat.find hspec with
  | zero =>
    rw [a_zero]
    exact le_of_lt hx1
  | succ m =>
    have hmin := Nat.find_min hspec (show m < Nat.find hspec by omega)
    exact le_of_not_gt hmin

private lemma idx_eq_of_mem {x : ℝ} {n : ℕ} (h1 : a (n + 1) < x) (h2 : x ≤ a n) : idx x = n := by
  have hx0 : 0 < x := lt_trans (a_pos (n + 1)) h1
  have hx1 : x ≤ 1 := h2.trans (by rw [← a_zero]; exact a_strictAnti.antitone (Nat.zero_le n))
  simp only [idx, dif_pos hx0]
  generalize_proofs hspec
  have hle : Nat.find hspec ≤ n := Nat.find_min' hspec h1
  by_contra hne
  have hlt : Nat.find hspec < n := lt_of_le_of_ne hle hne
  have hle' : Nat.find hspec + 1 ≤ n := hlt
  have ha1 : a n ≤ a (Nat.find hspec + 1) := a_strictAnti.antitone hle'
  have ha2 : a (Nat.find hspec + 1) < x := Nat.find_spec hspec
  linarith

/-! ## Step 2: Polynomial bump `φ` and its derivative `φ'` -/

private def φ (u : ℝ) : ℝ := 16 * u ^ 2 * (1 - u) ^ 2

private def φ' (u : ℝ) : ℝ := 32 * u * (1 - u) * (1 - 2 * u)

private lemma hasDerivAt_φ (u : ℝ) : HasDerivAt φ (φ' u) u := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_id u).fun_pow 2
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (2 * (1 - u) * (-1)) u := by
    simpa [mul_assoc] using hsub.fun_pow 2
  have h3 : HasDerivAt φ ((16 * (2 * u)) * (1 - u) ^ 2 + (16 * u ^ 2) * (2 * (1 - u) * (-1))) u :=
    (h1.const_mul (16 : ℝ)).fun_mul h2
  have heq : (16 * (2 * u)) * (1 - u) ^ 2 + (16 * u ^ 2) * (2 * (1 - u) * (-1)) = φ' u := by
    unfold φ'
    ring
  rwa [heq] at h3

private lemma φ_zero : φ 0 = 0 := by norm_num [φ]
private lemma φ_one : φ 1 = 0 := by norm_num [φ]
private lemma φ_half : φ (1 / 2) = 1 := by norm_num [φ]
private lemma φ'_zero : φ' 0 = 0 := by norm_num [φ']
private lemma φ'_one : φ' 1 = 0 := by norm_num [φ']

private lemma φ_nonneg (u : ℝ) : 0 ≤ φ u := by
  unfold φ
  positivity

private lemma φ_le_one {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : φ u ≤ 1 := by
  have h : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hnn : 0 ≤ u * (1 - u) := mul_nonneg h0 (sub_nonneg.mpr h1)
  have hsq : (u * (1 - u)) ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith
  unfold φ
  nlinarith

/-! ## Step 3: Functions `F` and `f` with `∀ x, HasDerivAt F (f x) x` -/

private noncomputable def F (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then
    H (idx x) * φ ((x - a (idx x + 1)) / L (idx x))
  else 0

private noncomputable def f (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then
    (H (idx x) / L (idx x)) * φ' ((x - a (idx x + 1)) / L (idx x))
  else 0

private lemma F_eq_on_Ioc (n : ℕ) {x : ℝ} (h1 : a (n + 1) < x) (h2 : x ≤ a n) :
    F x = H n * φ ((x - a (n + 1)) / L n) := by
  have hx0 : 0 < x := lt_trans (a_pos (n + 1)) h1
  by_cases hx1 : x < 1
  · simp only [F, hx0, hx1, and_self, ↓reduceIte, idx_eq_of_mem h1 h2]
  · have hn0 : n = 0 := by
      by_contra hne
      have hlt : a n < 1 := by
        rw [← a_zero]
        exact a_strictAnti (Nat.pos_of_ne_zero hne)
      linarith
    subst hn0
    have hx_eq : x = 1 := le_antisymm (by simpa [a_zero] using h2) (not_lt.mp hx1)
    subst hx_eq
    have hquot : (1 - a 1) / L 0 = 1 := by
      unfold L
      rw [a_zero, div_self (ne_of_gt (by simpa [a_zero] using sub_pos.mpr (a_succ_lt 0)))]
    simp [F, hquot, φ_one]

private lemma F_eq_on_Icc (n : ℕ) {x : ℝ} (h1 : a (n + 1) ≤ x) (h2 : x ≤ a n) :
    F x = H n * φ ((x - a (n + 1)) / L n) := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · have hF0 : F (a (n + 1)) = 0 := by
      have h := F_eq_on_Ioc (n + 1) (a_succ_lt (n + 1)) le_rfl
      have hq : (a (n + 1) - a (n + 2)) / L (n + 1) = 1 := div_self (ne_of_gt (L_pos (n + 1)))
      rw [h, hq, φ_one, mul_zero]
    rw [hF0, sub_self, zero_div, φ_zero, mul_zero]
  · exact F_eq_on_Ioc n hlt h2

private lemma F_a (k : ℕ) : F (a k) = 0 := by
  have h := F_eq_on_Icc k (le_of_lt (a_succ_lt k)) le_rfl
  have hq : (a k - a (k + 1)) / L k = 1 := div_self (ne_of_gt (L_pos k))
  rw [h, hq, φ_one, mul_zero]

private lemma f_a (k : ℕ) : f (a k) = 0 := by
  cases k with
  | zero => simp [f, a_zero]
  | succ m =>
    have h0 : 0 < a (m + 1) := a_pos (m + 1)
    have h1 : a (m + 1) < 1 := by rw [← a_zero]; exact a_strictAnti (Nat.succ_pos m)
    have hidx : idx (a (m + 1)) = m + 1 := idx_eq_of_mem (a_succ_lt (m + 1)) le_rfl
    have hq : (a (m + 1) - a (m + 2)) / L (m + 1) = 1 := div_self (ne_of_gt (L_pos (m + 1)))
    simp [f, h0, h1, hidx, hq, φ'_one]

private lemma hasDerivAt_piece (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => H n * φ ((y - a (n + 1)) / L n))
      ((H n / L n) * φ' ((x - a (n + 1)) / L n)) x := by
  have hlin : HasDerivAt (fun y : ℝ => (y - a (n + 1)) / L n) (1 / L n) x := by
    have hsub : HasDerivAt (fun y : ℝ => y - a (n + 1)) 1 x :=
      (hasDerivAt_id x).sub_const (a (n + 1))
    exact hsub.div_const (L n)
  have hcomp : HasDerivAt (fun y : ℝ => φ ((y - a (n + 1)) / L n))
      (φ' ((x - a (n + 1)) / L n) * (1 / L n)) x := by
    simpa [Function.comp_def] using (hasDerivAt_φ ((x - a (n + 1)) / L n)).comp x hlin
  have hmul : HasDerivAt (fun y : ℝ => H n * φ ((y - a (n + 1)) / L n))
      (H n * (φ' ((x - a (n + 1)) / L n) * (1 / L n))) x :=
    hcomp.const_mul (H n)
  have heq : H n * (φ' ((x - a (n + 1)) / L n) * (1 / L n)) =
      (H n / L n) * φ' ((x - a (n + 1)) / L n) := by ring
  rwa [heq] at hmul

private lemma hasDerivAt_F_of_nhds_sides {x d : ℝ}
    (hL : HasDerivWithinAt F d (Iic x) x) (hR : HasDerivWithinAt F d (Ici x) x) :
    HasDerivAt F d x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hL' : Tendsto (slope F x) (𝓝[Iio x] x) (𝓝 d) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hL
    have hsub : Iio x ⊆ Iic x \ {x} := fun y hy =>
      ⟨Set.mem_Iic.mpr (le_of_lt (Set.mem_Iio.mp hy)), Set.notMem_singleton_iff.mpr (ne_of_lt (Set.mem_Iio.mp hy))⟩
    exact h1.mono_left (nhdsWithin_mono x hsub)
  have hR' : Tendsto (slope F x) (𝓝[Ioi x] x) (𝓝 d) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hR
    have hsub : Ioi x ⊆ Ici x \ {x} := fun y hy =>
      ⟨Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hy)), Set.notMem_singleton_iff.mpr (ne_of_gt (Set.mem_Ioi.mp hy))⟩
    exact h1.mono_left (nhdsWithin_mono x hsub)
  have hunion : ({x}ᶜ : Set ℝ) = Iio x ∪ Ioi x := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    exact ne_iff_lt_or_gt
  rw [hunion, nhdsWithin_union]
  exact hL'.sup hR'

private lemma abs_F_le_sq (x : ℝ) : |F x| ≤ x ^ 2 := by
  by_cases hx : 0 < x ∧ x < 1
  · simp only [F, hx.1, hx.2, and_self, ↓reduceIte]
    set n := idx x
    have h1 : a (n + 1) < x := a_succ_lt_of_idx hx.1
    have h2 : x ≤ a n := le_a_of_idx hx.1 hx.2
    have hu0 : 0 ≤ (x - a (n + 1)) / L n := div_nonneg (by linarith) (le_of_lt (L_pos n))
    have hu1 : (x - a (n + 1)) / L n ≤ 1 := by
      rw [div_le_one (L_pos n)]
      unfold L
      linarith
    have hnn : 0 ≤ H n * φ ((x - a (n + 1)) / L n) :=
      mul_nonneg (le_of_lt (H_pos n)) (φ_nonneg _)
    rw [abs_of_nonneg hnn]
    calc H n * φ ((x - a (n + 1)) / L n)
        ≤ H n * 1 := mul_le_mul_of_nonneg_left (φ_le_one hu0 hu1) (le_of_lt (H_pos n))
      _ = (a (n + 1)) ^ 2 := by rw [mul_one, H_eq_a_succ_sq]
      _ ≤ x ^ 2 := by nlinarith [a_pos (n + 1)]
  · simp only [F, hx, ↓reduceIte, abs_zero]
    exact sq_nonneg x

private lemma hasDerivAt_F_all (x : ℝ) : HasDerivAt F (f x) x := by
  by_cases hxneg : x < 0
  · have hfx : f x = 0 := by simp [f, not_lt.mpr (le_of_lt hxneg)]
    rw [hfx]
    have hev : F =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hxneg] with y hy
      simp [F, not_lt.mpr (le_of_lt hy)]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hx0 : x = 0
    · subst hx0
      have hf0 : f 0 = 0 := by simp [f]
      rw [hf0, hasDerivAt_iff_tendsto_slope]
      have h0 : F 0 = 0 := by simp [F]
      have hnorm : ∀ y : ℝ, y ≠ 0 → ‖slope F 0 y‖ ≤ ‖y‖ := by
        intro y hy
        rw [slope_def_field, h0, sub_zero, sub_zero, Real.norm_eq_abs, abs_div,
          Real.norm_eq_abs]
        have hypos : 0 < |y| := abs_pos.mpr hy
        rw [div_le_iff₀ hypos, ← sq, sq_abs]
        exact abs_F_le_sq y
      have ht0 : Tendsto (fun y : ℝ => ‖y‖) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using (continuous_norm.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ ht0
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hnorm y hy
    · have hxpos : 0 < x := lt_of_le_of_ne (not_lt.mp hxneg) (Ne.symm hx0)
      by_cases hxgt1 : 1 < x
      · have hfx : f x = 0 := by simp [f, not_lt.mpr (le_of_lt hxgt1)]
        rw [hfx]
        have hev : F =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [lt_mem_nhds hxgt1] with y hy
          simp [F, not_lt.mpr (le_of_lt hy)]
        exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
      · by_cases hx1 : x = 1
        · subst hx1
          have hf1 : f 1 = 0 := by simp [f]
          rw [hf1]
          refine hasDerivAt_F_of_nhds_sides ?_ ?_
          · have hbase := (hasDerivAt_piece 0 1).hasDerivWithinAt (s := Iic 1)
            have hq : (1 - a 1) / L 0 = 1 := by
              unfold L; rw [a_zero, div_self (ne_of_gt (by simpa [a_zero] using sub_pos.mpr (a_succ_lt 0)))]
            rw [hq, φ'_one, mul_zero] at hbase
            refine hbase.congr_of_eventuallyEq ?_ (by simpa [a_zero] using F_eq_on_Icc 0 (le_of_lt (by simpa [a_zero] using a_succ_lt 0)) le_rfl)
            have hmem : Ioc (a 1) 1 ∈ 𝓝[Iic 1] (1 : ℝ) := by
              rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
              exact ⟨Ioi (a 1), Ioi_mem_nhds (by simpa [a_zero] using a_succ_lt 0), fun y hy => ⟨hy.1, hy.2⟩⟩
            filter_upwards [hmem] with y hy
            exact F_eq_on_Ioc 0 hy.1 (by simpa [a_zero] using hy.2)
          · have hbase := (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt (s := Ici 1)
            refine hbase.congr_of_eventuallyEq ?_ (by simp [F])
            filter_upwards [self_mem_nhdsWithin] with y hy
            simp [F, not_lt.mpr (Set.mem_Ici.mp hy)]
        · have hxlt1 : x < 1 := lt_of_le_of_ne (not_lt.mp hxgt1) hx1
          set n := idx x
          have h1 : a (n + 1) < x := a_succ_lt_of_idx hxpos
          have h2 : x ≤ a n := le_a_of_idx hxpos hxlt1
          rcases eq_or_lt_of_le h2 with hxa | hxlt
          · have hfa : f x = 0 := by rw [hxa]; exact f_a n
            rw [hfa]
            have hn_pos : 0 < n := by
              by_contra h0
              have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
              rw [hn0, a_zero] at hxa
              linarith
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn_pos)
            rw [hm] at hxa
            rw [hxa]
            refine hasDerivAt_F_of_nhds_sides ?_ ?_
            · have hbase := (hasDerivAt_piece (m + 1) (a (m + 1))).hasDerivWithinAt (s := Iic (a (m + 1)))
              have hq : (a (m + 1) - a (m + 2)) / L (m + 1) = 1 := div_self (ne_of_gt (L_pos (m + 1)))
              rw [hq, φ'_one, mul_zero] at hbase
              refine hbase.congr_of_eventuallyEq ?_ (F_eq_on_Icc (m + 1) (le_of_lt (a_succ_lt (m + 1))) le_rfl)
              have hmem : Ioc (a (m + 2)) (a (m + 1)) ∈ 𝓝[Iic (a (m + 1))] (a (m + 1)) := by
                rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
                exact ⟨Ioi (a (m + 2)), Ioi_mem_nhds (a_succ_lt (m + 1)), fun y hy => ⟨hy.1, hy.2⟩⟩
              filter_upwards [hmem] with y hy
              exact F_eq_on_Ioc (m + 1) hy.1 hy.2
            · have hbase := (hasDerivAt_piece m (a (m + 1))).hasDerivWithinAt (s := Ici (a (m + 1)))
              rw [sub_self, zero_div, φ'_zero, mul_zero] at hbase
              refine hbase.congr_of_eventuallyEq ?_ (F_eq_on_Icc m le_rfl (le_of_lt (a_succ_lt m)))
              have hmem : Ico (a (m + 1)) (a m) ∈ 𝓝[Ici (a (m + 1))] (a (m + 1)) := by
                rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
                exact ⟨Iio (a m), Iio_mem_nhds (a_succ_lt m), fun y hy => ⟨hy.2, hy.1⟩⟩
              filter_upwards [hmem] with y hy
              exact F_eq_on_Icc m hy.1 (le_of_lt hy.2)
          · have hbase := hasDerivAt_piece n x
            have hfx : f x = (H n / L n) * φ' ((x - a (n + 1)) / L n) := by
              simp [f, hxpos, hxlt1, n]
            rw [hfx]
            refine hbase.congr_of_eventuallyEq ?_
            filter_upwards [Ioo_mem_nhds h1 hxlt] with y hy
            exact F_eq_on_Ioc n hy.1 (le_of_lt hy.2)

/-! ## Step 4: Piecewise-linear homeomorphism `h : ℝ ≃ₜ ℝ` via `OrderIso.toHomeomorph` -/

private noncomputable def ψ (u : ℝ) : ℝ := if u ≤ 3 / 4 then (2 / 3) * u else 2 * u - 1

private noncomputable def ψInv (v : ℝ) : ℝ := if v ≤ 1 / 2 then (3 / 2) * v else (1 / 2) * v + 1 / 2

private lemma ψ_strictMono : StrictMono ψ := by
  intro x y hxy
  unfold ψ
  split_ifs with hx hy hy <;> linarith

private lemma ψ_mem_Ioc {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1) : 0 < ψ u ∧ ψ u ≤ 1 := by
  unfold ψ
  split_ifs with h <;> constructor <;> linarith

private lemma ψInv_mem_Ioc {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1) : 0 < ψInv v ∧ ψInv v ≤ 1 := by
  unfold ψInv
  split_ifs with h <;> constructor <;> linarith

private lemma ψInv_ψ (u : ℝ) : ψInv (ψ u) = u := by
  unfold ψ ψInv
  split_ifs with h1 h2 h2 <;> linarith

private lemma ψ_ψInv (v : ℝ) : ψ (ψInv v) = v := by
  unfold ψ ψInv
  split_ifs with h1 h2 h2 <;> linarith

private noncomputable def hFun (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then
    a (idx x + 1) + L (idx x) * ψ ((x - a (idx x + 1)) / L (idx x))
  else x

private noncomputable def hInv (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then
    a (idx x + 1) + L (idx x) * ψInv ((x - a (idx x + 1)) / L (idx x))
  else x

private lemma hFun_mem_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    a (idx x + 1) < hFun x ∧ hFun x ≤ a (idx x) := by
  simp only [hFun, hx0, hx1, and_self, ↓reduceIte]
  set n := idx x
  have h1 : a (n + 1) < x := a_succ_lt_of_idx hx0
  have h2 : x ≤ a n := le_a_of_idx hx0 hx1
  have hu0 : 0 < (x - a (n + 1)) / L n := div_pos (by linarith) (L_pos n)
  have hu1 : (x - a (n + 1)) / L n ≤ 1 := by
    rw [div_le_one (L_pos n)]; unfold L; linarith
  obtain ⟨hp0, hp1⟩ := ψ_mem_Ioc hu0 hu1
  have hL : 0 < L n := L_pos n
  constructor
  · nlinarith
  · have : L n * ψ ((x - a (n + 1)) / L n) ≤ L n * 1 := mul_le_mul_of_nonneg_left hp1 (le_of_lt hL)
    unfold L at this ⊢
    linarith

private lemma hInv_mem_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    a (idx x + 1) < hInv x ∧ hInv x ≤ a (idx x) := by
  simp only [hInv, hx0, hx1, and_self, ↓reduceIte]
  set n := idx x
  have h1 : a (n + 1) < x := a_succ_lt_of_idx hx0
  have h2 : x ≤ a n := le_a_of_idx hx0 hx1
  have hv0 : 0 < (x - a (n + 1)) / L n := div_pos (by linarith) (L_pos n)
  have hv1 : (x - a (n + 1)) / L n ≤ 1 := by
    rw [div_le_one (L_pos n)]; unfold L; linarith
  obtain ⟨hp0, hp1⟩ := ψInv_mem_Ioc hv0 hv1
  have hL : 0 < L n := L_pos n
  constructor
  · nlinarith
  · have : L n * ψInv ((x - a (n + 1)) / L n) ≤ L n * 1 := mul_le_mul_of_nonneg_left hp1 (le_of_lt hL)
    unfold L at this ⊢
    linarith

private lemma hFun_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : hFun x < 1 := by
  obtain ⟨_, hle⟩ := hFun_mem_Ioc hx0 hx1
  by_cases hn0 : idx x = 0
  · simp only [hFun, hx0, hx1, and_self, ↓reduceIte, hn0]
    have hL0 : L 0 = 1 - a 1 := by unfold L; rw [a_zero]
    have hu1 : (x - a 1) / L 0 < 1 := by
      rw [div_lt_one (L_pos 0), hL0]; linarith
    have hp1 : ψ ((x - a 1) / L 0) < 1 := by
      unfold ψ
      split_ifs with h <;> linarith
    have hL : 0 < L 0 := L_pos 0
    have hmul : L 0 * ψ ((x - a 1) / L 0) < L 0 * 1 := mul_lt_mul_of_pos_left hp1 hL
    change a 1 + L 0 * ψ ((x - a 1) / L 0) < 1
    linarith
  · have ha_lt : a (idx x) < 1 := by rw [← a_zero]; exact a_strictAnti (Nat.pos_of_ne_zero hn0)
    linarith

private lemma hInv_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : hInv x < 1 := by
  by_cases hn0 : idx x = 0
  · simp only [hInv, hx0, hx1, and_self, ↓reduceIte, hn0]
    have hL0 : L 0 = 1 - a 1 := by unfold L; rw [a_zero]
    have hv1 : (x - a 1) / L 0 < 1 := by
      rw [div_lt_one (L_pos 0), hL0]; linarith
    have hp1 : ψInv ((x - a 1) / L 0) < 1 := by
      unfold ψInv
      split_ifs with h <;> linarith
    have hL : 0 < L 0 := L_pos 0
    have hmul : L 0 * ψInv ((x - a 1) / L 0) < L 0 * 1 := mul_lt_mul_of_pos_left hp1 hL
    change a 1 + L 0 * ψInv ((x - a 1) / L 0) < 1
    linarith
  · obtain ⟨_, hle⟩ := hInv_mem_Ioc hx0 hx1
    have ha_lt : a (idx x) < 1 := by rw [← a_zero]; exact a_strictAnti (Nat.pos_of_ne_zero hn0)
    linarith

private lemma hInv_hFun (x : ℝ) : hInv (hFun x) = x := by
  by_cases hx : 0 < x ∧ x < 1
  · obtain ⟨h1, h2⟩ := hFun_mem_Ioc hx.1 hx.2
    have hy0 : 0 < hFun x := lt_trans (a_pos _) h1
    have hy1 : hFun x < 1 := hFun_lt_one hx.1 hx.2
    have hidx : idx (hFun x) = idx x := idx_eq_of_mem h1 h2
    simp only [hInv, hy0, hy1, and_self, ↓reduceIte, hidx]
    simp only [hFun, hx.1, hx.2, and_self, ↓reduceIte]
    have hLne : L (idx x) ≠ 0 := ne_of_gt (L_pos (idx x))
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hLne, ψInv_ψ, mul_div_cancel₀ _ hLne, add_sub_cancel]
  · simp [hFun, hInv, hx]

private lemma hFun_hInv (x : ℝ) : hFun (hInv x) = x := by
  by_cases hx : 0 < x ∧ x < 1
  · obtain ⟨h1, h2⟩ := hInv_mem_Ioc hx.1 hx.2
    have hy0 : 0 < hInv x := lt_trans (a_pos _) h1
    have hy1 : hInv x < 1 := hInv_lt_one hx.1 hx.2
    have hidx : idx (hInv x) = idx x := idx_eq_of_mem h1 h2
    simp only [hFun, hy0, hy1, and_self, ↓reduceIte, hidx]
    simp only [hInv, hx.1, hx.2, and_self, ↓reduceIte]
    have hLne : L (idx x) ≠ 0 := ne_of_gt (L_pos (idx x))
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hLne, ψ_ψInv, mul_div_cancel₀ _ hLne, add_sub_cancel]
  · simp [hFun, hInv, hx]

private lemma hFun_strictMono : StrictMono hFun := by
  intro x y hxy
  by_cases hx : 0 < x ∧ x < 1
  · obtain ⟨hx1, hx2⟩ := hFun_mem_Ioc hx.1 hx.2
    have hxlt1 : hFun x < 1 := hFun_lt_one hx.1 hx.2
    by_cases hy : 0 < y ∧ y < 1
    · obtain ⟨hy1, hy2⟩ := hFun_mem_Ioc hy.1 hy.2
      by_cases hidx : idx x = idx y
      · simp only [hFun, hx.1, hx.2, hy.1, hy.2, and_self, ↓reduceIte, hidx]
        have hL : 0 < L (idx y) := L_pos (idx y)
        have hdiv : (x - a (idx y + 1)) / L (idx y) < (y - a (idx y + 1)) / L (idx y) :=
          div_lt_div_of_pos_right (by linarith) hL
        have hψ := ψ_strictMono hdiv
        nlinarith
      · have hgt : idx y < idx x := by
          by_contra hnot
          have hlt : idx x < idx y := lt_of_le_of_ne (not_lt.mp hnot) hidx
          have hle : idx x + 1 ≤ idx y := hlt
          have h1 : a (idx x + 1) < x := a_succ_lt_of_idx hx.1
          have h2 : y ≤ a (idx y) := le_a_of_idx hy.1 hy.2
          have h3 : a (idx y) ≤ a (idx x + 1) := a_strictAnti.antitone hle
          linarith
        have hle : idx y + 1 ≤ idx x := hgt
        have ha : a (idx x) ≤ a (idx y + 1) := a_strictAnti.antitone hle
        linarith
    · have hyge1 : 1 ≤ y := not_lt.mp fun h => hy ⟨lt_trans hx.1 hxy, h⟩
      have hhy : hFun y = y := by simp [hFun, hy]
      rw [hhy]
      linarith
  · have hhx : hFun x = x := by simp [hFun, hx]
    rw [hhx]
    by_cases hy : 0 < y ∧ y < 1
    · obtain ⟨hy1, _⟩ := hFun_mem_Ioc hy.1 hy.2
      have hxle0 : x ≤ 0 := not_lt.mp fun h => hx ⟨h, lt_trans hxy hy.2⟩
      linarith [a_pos (idx y + 1)]
    · have hhy : hFun y = y := by simp [hFun, hy]
      rw [hhy]
      exact hxy

private noncomputable def hOrderIso : ℝ ≃o ℝ :=
  { toFun := hFun
    invFun := hInv
    left_inv := hInv_hFun
    right_inv := hFun_hInv
    map_rel_iff' := fun {_ _} => hFun_strictMono.le_iff_le }

private noncomputable def hHomeo : ℝ ≃ₜ ℝ := hOrderIso.toHomeomorph

private lemma hHomeo_a (k : ℕ) : hHomeo (a k) = a k := by
  change hFun (a k) = a k
  cases k with
  | zero => simp [hFun, a_zero]
  | succ m =>
    have h0 : 0 < a (m + 1) := a_pos (m + 1)
    have h1 : a (m + 1) < 1 := by rw [← a_zero]; exact a_strictAnti (Nat.succ_pos m)
    have hidx : idx (a (m + 1)) = m + 1 := idx_eq_of_mem (a_succ_lt (m + 1)) le_rfl
    have hq : (a (m + 1) - a (m + 2)) / L (m + 1) = 1 := div_self (ne_of_gt (L_pos (m + 1)))
    simp only [hFun, h0, h1, and_self, ↓reduceIte, hidx, hq, ψ]
    norm_num
    unfold L
    ring

/-! ## Step 5: Telescoping identity for any antiderivative `G` of `f ∘ h` and divergence -/

private lemma harmonic_block_lower (m : ℕ) :
    (m : ℝ) / 4 ≤ ∑ n ∈ Finset.range (2 ^ m), H n := by
  induction m with
  | zero =>
    simp [H]
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    rw [hpow, Finset.sum_range_add]
    have htail : (1 : ℝ) / 4 ≤ ∑ k ∈ Finset.range (2 ^ m), H (2 ^ m + k) := by
      have hterm : ∀ k ∈ Finset.range (2 ^ m), (1 : ℝ) / (4 * (2 ^ m : ℝ)) ≤ H (2 ^ m + k) := by
        intro k hk
        have hklt : k < 2 ^ m := Finset.mem_range.mp hk
        unfold H
        have hden : ((2 ^ m + k : ℕ) : ℝ) + 2 ≤ 4 * (2 ^ m : ℝ) := by
          have h1 : (2 ^ m : ℝ) ≥ 1 := by
            exact_mod_cast Nat.one_le_two_pow
          have h2 : (k : ℝ) < (2 ^ m : ℝ) := by exact_mod_cast hklt
          push_cast
          linarith
        exact one_div_le_one_div_of_le (by positivity) hden
      calc (1 : ℝ) / 4
          = (2 ^ m : ℝ) * ((1 : ℝ) / (4 * (2 ^ m : ℝ))) := by field_simp
        _ = ∑ _k ∈ Finset.range (2 ^ m), (1 : ℝ) / (4 * (2 ^ m : ℝ)) := by simp
        _ ≤ ∑ k ∈ Finset.range (2 ^ m), H (2 ^ m + k) := Finset.sum_le_sum hterm
    push_cast
    linarith

private lemma no_antideriv : ¬ ∃ G : ℝ → ℝ, ∀ x, HasDerivAt G (f (hHomeo x)) x := by
  rintro ⟨G, hG⟩
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun x => (hG x).continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_F_all x).continuousAt
  have hstep : ∀ n : ℕ, G (a n) - G (a (n + 1)) = H n := by
    intro n
    set b := a (n + 1)
    set d := a n
    set c := b + (3 / 4) * L n
    have hL : 0 < L n := L_pos n
    have hbc : b < c := by dsimp only [c]; linarith
    have hcd : c < d := by dsimp only [c, b, d, L] at hL ⊢; linarith
    have hmid : hHomeo c = b + (1 / 2) * L n := by
      change hFun c = b + (1 / 2) * L n
      have hc0 : 0 < c := lt_trans (a_pos (n + 1)) hbc
      have hc1 : c < 1 := lt_of_lt_of_le hcd (by rw [← a_zero]; exact a_strictAnti.antitone (Nat.zero_le n))
      have hidx : idx c = n := idx_eq_of_mem hbc (le_of_lt hcd)
      have hq : (c - b) / L n = 3 / 4 := by
        dsimp only [c]
        rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (ne_of_gt hL)]
      simp only [hFun, hc0, hc1, and_self, ↓reduceIte, hidx]
      change b + L n * ψ ((c - b) / L n) = b + (1 / 2) * L n
      rw [hq]
      unfold ψ
      norm_num
      ring
    have hF_mid : F (hHomeo c) = H n := by
      rw [hmid]
      have h1 : b < b + (1 / 2) * L n := by linarith
      have h2 : b + (1 / 2) * L n ≤ d := by dsimp only [b, d, L]; linarith
      rw [F_eq_on_Ioc n h1 h2, add_sub_cancel_left, mul_div_cancel_right₀ _ (ne_of_gt hL), φ_half, mul_one]
    -- Left subinterval `[b, c]`: `K₁ t = G t - (3/2) * F (hHomeo t)` has derivative `0` on `(b, c)`
    let K₁ : ℝ → ℝ := fun t => G t - (3 / 2) * F (hHomeo t)
    have hK1_cont : ContinuousOn K₁ (Icc b c) :=
      (hG_cont.sub (continuous_const.mul (hF_cont.comp hHomeo.continuous))).continuousOn
    have hK1_deriv : ∀ t ∈ Ioo b c, HasDerivAt K₁ 0 t := by
      intro t ht
      have hh_ev : (hHomeo : ℝ → ℝ) =ᶠ[𝓝 t] fun y => b + (2 / 3) * (y - b) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
        change hFun y = b + (2 / 3) * (y - b)
        have hy0 : 0 < y := lt_trans (a_pos (n + 1)) hy.1
        have hy1 : y < 1 := lt_of_lt_of_le (lt_trans hy.2 hcd)
          (by rw [← a_zero]; exact a_strictAnti.antitone (Nat.zero_le n))
        have hidx : idx y = n := idx_eq_of_mem hy.1 (le_of_lt (lt_trans hy.2 hcd))
        have hle34 : (y - b) / L n ≤ 3 / 4 := by
          rw [div_le_iff₀ hL]
          dsimp only [c] at hy
          linarith [hy.2]
        simp only [hFun, hy0, hy1, and_self, ↓reduceIte, hidx]
        change b + L n * ψ ((y - b) / L n) = b + (2 / 3) * (y - b)
        unfold ψ
        rw [if_pos hle34]
        field_simp [ne_of_gt hL]
      have hh_deriv : HasDerivAt (hHomeo : ℝ → ℝ) (2 / 3) t := by
        have hlin : HasDerivAt (fun y : ℝ => b + (2 / 3) * (y - b)) (2 / 3) t := by
          have h1 : HasDerivAt (fun y : ℝ => y - b) 1 t := (hasDerivAt_id t).sub_const b
          simpa using (h1.const_mul (2 / 3 : ℝ)).const_add b
        exact hlin.congr_of_eventuallyEq hh_ev
      have hcomp : HasDerivAt (fun y => F (hHomeo y)) (f (hHomeo t) * (2 / 3)) t :=
        (hasDerivAt_F_all (hHomeo t)).comp t hh_deriv
      have hK : HasDerivAt K₁ (f (hHomeo t) - (3 / 2 : ℝ) * (f (hHomeo t) * (2 / 3))) t :=
        (hG t).fun_sub (hcomp.const_mul (3 / 2 : ℝ))
      have hzero : f (hHomeo t) - (3 / 2 : ℝ) * (f (hHomeo t) * (2 / 3)) = 0 := by ring
      rwa [hzero] at hK
    obtain ⟨_, _, hslope1⟩ := exists_hasDerivAt_eq_slope K₁ (fun _ => 0) hbc hK1_cont hK1_deriv
    have hK1_eq : K₁ c = K₁ b := by
      have hne : c - b ≠ 0 := ne_of_gt (sub_pos.mpr hbc)
      have h0 : (K₁ c - K₁ b) / (c - b) = 0 := hslope1.symm
      rw [div_eq_zero_iff] at h0
      exact sub_eq_zero.mp (h0.resolve_right hne)
    -- Right subinterval `[c, d]`: `K₂ t = G t - (1/2) * F (hHomeo t)` has derivative `0` on `(c, d)`
    let K₂ : ℝ → ℝ := fun t => G t - (1 / 2) * F (hHomeo t)
    have hK2_cont : ContinuousOn K₂ (Icc c d) :=
      (hG_cont.sub (continuous_const.mul (hF_cont.comp hHomeo.continuous))).continuousOn
    have hK2_deriv : ∀ t ∈ Ioo c d, HasDerivAt K₂ 0 t := by
      intro t ht
      have hh_ev : (hHomeo : ℝ → ℝ) =ᶠ[𝓝 t] fun y => 2 * y - d := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
        change hFun y = 2 * y - d
        have hy0 : 0 < y := lt_trans (a_pos (n + 1)) (lt_trans hbc hy.1)
        have hy1 : y < 1 := lt_of_lt_of_le hy.2
          (by rw [← a_zero]; exact a_strictAnti.antitone (Nat.zero_le n))
        have hidx : idx y = n := idx_eq_of_mem (lt_trans hbc hy.1) (le_of_lt hy.2)
        have hgt34 : ¬ (y - b) / L n ≤ 3 / 4 := by
          rw [not_le, lt_div_iff₀ hL]
          dsimp only [c] at hy
          linarith [hy.1]
        simp only [hFun, hy0, hy1, and_self, ↓reduceIte, hidx]
        change b + L n * ψ ((y - b) / L n) = 2 * y - d
        unfold ψ
        rw [if_neg hgt34]
        have hLne : L n ≠ 0 := ne_of_gt hL
        have heq : b + L n * (2 * ((y - b) / L n) - 1) = b + 2 * (y - b) - L n := by
          field_simp [hLne]
          ring
        rw [heq]
        dsimp only [b, d, L]
        ring
      have hh_deriv : HasDerivAt (hHomeo : ℝ → ℝ) 2 t := by
        have hlin : HasDerivAt (fun y : ℝ => 2 * y - d) 2 t := by
          simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const d
        exact hlin.congr_of_eventuallyEq hh_ev
      have hcomp : HasDerivAt (fun y => F (hHomeo y)) (f (hHomeo t) * 2) t :=
        (hasDerivAt_F_all (hHomeo t)).comp t hh_deriv
      have hK : HasDerivAt K₂ (f (hHomeo t) - (1 / 2 : ℝ) * (f (hHomeo t) * 2)) t :=
        (hG t).fun_sub (hcomp.const_mul (1 / 2 : ℝ))
      have hzero : f (hHomeo t) - (1 / 2 : ℝ) * (f (hHomeo t) * 2) = 0 := by ring
      rwa [hzero] at hK
    obtain ⟨_, _, hslope2⟩ := exists_hasDerivAt_eq_slope K₂ (fun _ => 0) hcd hK2_cont hK2_deriv
    have hK2_eq : K₂ d = K₂ c := by
      have hne : d - c ≠ 0 := ne_of_gt (sub_pos.mpr hcd)
      have h0 : (K₂ d - K₂ c) / (d - c) = 0 := hslope2.symm
      rw [div_eq_zero_iff] at h0
      exact sub_eq_zero.mp (h0.resolve_right hne)
    have hFb : F (hHomeo b) = 0 := by rw [hHomeo_a, F_a]
    have hFd : F (hHomeo d) = 0 := by rw [hHomeo_a, F_a]
    dsimp only [K₁] at hK1_eq
    dsimp only [K₂] at hK2_eq
    rw [hFb, hF_mid] at hK1_eq
    rw [hFd, hF_mid] at hK2_eq
    linarith
  have htelesc : ∀ N : ℕ, G (a 0) - G (a N) = ∑ n ∈ Finset.range N, H n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih, ← hstep N]
      ring
  have hGt : Tendsto (fun N : ℕ => G (a 0) - G (a N)) atTop (𝓝 (G (a 0) - G 0)) :=
    tendsto_const_nhds.sub ((hG_cont.continuousAt (x := 0)).tendsto.comp a_tendsto_zero)
  have hev := (hGt.eventually (gt_mem_nhds (show G (a 0) - G 0 < G (a 0) - G 0 + 1 by linarith)))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₀, hN₀⟩
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, N₀ ≤ 2 ^ m ∧ G (a 0) - G 0 + 1 < (m : ℝ) / 4 := by
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (4 * (G (a 0) - G 0 + 1))
    refine ⟨max m₀ N₀, ?_, ?_⟩
    · exact le_trans (le_max_right m₀ N₀) (Nat.le_of_lt Nat.lt_two_pow_self)
    · have hle : (m₀ : ℝ) ≤ ((max m₀ N₀ : ℕ) : ℝ) := by exact_mod_cast le_max_left m₀ N₀
      linarith
  have h1 := hN₀ (2 ^ m) hm1
  have h2 := harmonic_block_lower m
  rw [htelesc (2 ^ m)] at h1
  linarith

private lemma solution_proof :
    ∃ (f F : ℝ → ℝ) (h : ℝ ≃ₜ ℝ), (∀ x, HasDerivAt F (f x) x) ∧
      ¬ ∃ G : ℝ → ℝ, ∀ x, HasDerivAt G (f (h x)) x :=
  ⟨f, F, hHomeo, hasDerivAt_F_all, no_antideriv⟩

end OMA.S_mo_391126

theorem OMA.solution : type_of% @OMA.S_mo_391126.main :=
  OMA.S_mo_391126.solution_proof
