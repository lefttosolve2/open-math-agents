import OMAStatements.S_mo_395954

namespace OMA.P_mo_395954

open OMA.S_mo_395954

/-! ### Reusable 3-Variable AM-GM Identity -/

private lemma am_gm_three {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    27 * x * y * z ≤ (x + y + z) ^ 3 ∧
    (27 * x * y * z = (x + y + z) ^ 3 ↔ x = y ∧ y = z) := by
  have hid : (x + y + z) ^ 3 - 27 * x * y * z =
      (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 +
      3 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) := by ring
  have h1 : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by
    positivity
  have h2 : 0 ≤ 3 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) := by
    positivity
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hzero : (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 +
        3 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) = 0 := by linarith
    have hpart1 : (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) = 0 := by linarith
    have hsumpos : 0 < x + y + z := by linarith
    have hsq : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = 0 := by nlinarith
    have hxy : x - y = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    have hyz : y - z = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-! ### Part 1: Box Isoperimetric Volume Bound -/

private lemma part1_box_isoperimetric (a b c A : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hA : 0 < A) (hsurf : boxSurface a b c ≤ A) :
    (boxVolume a b c) ^ 2 ≤ (A / 6) ^ 3 ∧
    ((boxVolume a b c) ^ 2 = (A / 6) ^ 3 ↔
      a = Real.sqrt (A / 6) ∧ b = Real.sqrt (A / 6) ∧ c = Real.sqrt (A / 6)) := by
  have hgm := am_gm_three (mul_pos ha hb) (mul_pos hb hc) (mul_pos hc ha)
  have hS : boxSurface a b c = 2 * (a * b + b * c + c * a) := rfl
  have hV : (boxVolume a b c) ^ 2 = (a * b) * (b * c) * (c * a) := by
    unfold boxVolume; ring
  have hleS : (boxVolume a b c) ^ 2 ≤ (boxSurface a b c / 6) ^ 3 := by
    rw [hV, hS]
    nlinarith [hgm.1]
  have hS_nn : 0 ≤ boxSurface a b c / 6 := by
    rw [hS]; positivity
  have hSA : (boxSurface a b c / 6) ^ 3 ≤ (A / 6) ^ 3 :=
    pow_le_pow_left₀ hS_nn (by linarith) 3
  refine ⟨le_trans hleS hSA, ?_⟩
  constructor
  · intro heq
    have hEq1 : (boxVolume a b c) ^ 2 = (boxSurface a b c / 6) ^ 3 := le_antisymm hleS (by linarith)
    have hEq2 : (boxSurface a b c / 6) ^ 3 = (A / 6) ^ 3 := le_antisymm hSA (by linarith)
    have hgmEq : 27 * (a * b) * (b * c) * (c * a) = (a * b + b * c + c * a) ^ 3 := by
      rw [hV, hS] at hEq1
      linarith
    rcases hgm.2.mp hgmEq with ⟨hab_bc, hbc_ca⟩
    have hac : a = c := by nlinarith
    have hba : b = a := by nlinarith
    subst hba; subst hac
    have hSeq : boxSurface b b b = A := by
      have hdiff : (A / 6 - boxSurface b b b / 6) *
          ((A / 6) ^ 2 + (A / 6) * (boxSurface b b b / 6) + (boxSurface b b b / 6) ^ 2) = 0 := by
        nlinarith
      have hpos : 0 < (A / 6) ^ 2 + (A / 6) * (boxSurface b b b / 6) +
          (boxSurface b b b / 6) ^ 2 := by positivity
      nlinarith
    have hbsq : b ^ 2 = A / 6 := by
      unfold boxSurface at hSeq
      linarith
    have hbeq : b = Real.sqrt (A / 6) := by
      rw [← hbsq, Real.sqrt_sq (le_of_lt hb)]
    exact ⟨hbeq, hbeq, hbeq⟩
  · rintro ⟨rfl, rfl, rfl⟩
    unfold boxVolume
    have hsq : (Real.sqrt (A / 6)) ^ 2 = A / 6 := Real.sq_sqrt (by linarith)
    calc (Real.sqrt (A / 6) * Real.sqrt (A / 6) * Real.sqrt (A / 6)) ^ 2
        = ((Real.sqrt (A / 6)) ^ 2) ^ 3 := by ring
      _ = (A / 6) ^ 3 := by rw [hsq]

/-! ### Part 2: Explicit $45^\circ$-Tilted Square Wrapping of the Unit Cube -/

private lemma part2_tilted_square_cube :
    (2 * Real.sqrt 2) ^ 2 = 8 ∧
    (∀ x y : ℝ, inCubeNet x y → inTiltedSquare x y) ∧
    (∀ u v : ℝ, |u| ≤ 1 / 2 → |v| ≤ 1 / 2 →
      inCubeNet (2 - u) v ∨
      inCubeNet (-2 - u) v ∨
      inCubeNet u (2 - v) ∨
      inCubeNet u (-2 - v)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (2 * Real.sqrt 2) ^ 2 = 4 * (Real.sqrt 2) ^ 2 := by ring
      _ = 8 := by rw [h2]; norm_num
  · intro x y hnet
    unfold inTiltedSquare
    rcases hnet with ⟨hx, hy⟩ | (⟨_, hx, hy⟩ | ⟨_, hy, hx⟩) | (⟨_, _, hxy⟩ | ⟨_, _, hyx⟩) <;>
      linarith
  · intro u v hu hv
    by_cases huv : |v| ≤ |u|
    · by_cases hu0 : 0 ≤ u
      · left
        right; right; left
        have habsu : |u| = u := abs_of_nonneg hu0
        have hpos : 0 ≤ 2 - u := by linarith
        have habs : |2 - u| = 2 - u := abs_of_nonneg hpos
        rw [habs]
        refine ⟨by linarith, by linarith, by linarith⟩
      · right; left
        right; right; left
        have habsu : |u| = -u := abs_of_nonpos (le_of_not_ge hu0)
        have hneg : -2 - u ≤ 0 := by linarith
        have habs : |-2 - u| = 2 + u := by
          rw [abs_of_nonpos hneg]; ring
        rw [habs]
        refine ⟨by linarith, by linarith, by linarith⟩
    · have hvu : |u| ≤ |v| := le_of_not_ge huv
      by_cases hv0 : 0 ≤ v
      · right; right; left
        right; right; right
        have habsv : |v| = v := abs_of_nonneg hv0
        have hpos : 0 ≤ 2 - v := by linarith
        have habs : |2 - v| = 2 - v := abs_of_nonneg hpos
        rw [habs]
        refine ⟨by linarith, by linarith, by linarith⟩
      · right; right; right
        right; right; right
        have habsv : |v| = -v := abs_of_nonpos (le_of_not_ge hv0)
        have hneg : -2 - v ≤ 0 := by linarith
        have habs : |-2 - v| = 2 + v := by
          rw [abs_of_nonpos hneg]; ring
        rw [habs]
        refine ⟨by linarith, by linarith, by linarith⟩

/-! ### Part 3: Demaine–Demaine–Lubiw Thin-Strip Winding Wrap -/

private lemma part3a_strip_wrap (a b c ε : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hε : 0 < ε) :
    ∃ (w : ℝ) (N M : ℕ), 0 < w ∧ 1 ≤ N ∧ 1 ≤ M ∧
      c ≤ (N : ℝ) * w ∧ a ≤ (M : ℝ) * w ∧
      stripWrapArea a b w N M < boxSurface a b c + ε := by
  have hden_pos : 0 < ε := hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max (max 1 c) (2 * c * (a + b + 1) / ε))
  let N : ℕ := max N0 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
    have h1 : (1 : ℝ) < (N0 : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN0
    have h2 : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N0 1
    linarith
  have hN_gtc : c < (N : ℝ) := by
    have h1 : c < (N0 : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN0
    have h2 : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N0 1
    linarith
  have hN_gtB : 2 * c * (a + b + 1) / ε < (N : ℝ) := by
    have h1 : 2 * c * (a + b + 1) / ε < (N0 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN0
    have h2 : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N0 1
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  let w : ℝ := c / (N : ℝ)
  have hwpos : 0 < w := div_pos hc hNpos
  have hwlt1 : w < 1 := by
    dsimp only [w]
    rw [div_lt_one hNpos]
    exact hN_gtc
  have hNw : (N : ℝ) * w = c := mul_div_cancel₀ c (ne_of_gt hNpos)
  let M : ℕ := Nat.floor (a / w) + 1
  have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hM_ge : a / w < (M : ℝ) := by
    dsimp only [M]
    push_cast
    exact Nat.lt_floor_add_one (a / w)
  have hM_le : (M : ℝ) ≤ a / w + 1 := by
    dsimp only [M]
    push_cast
    have hfl : (Nat.floor (a / w) : ℝ) ≤ a / w := Nat.floor_le (le_of_lt (div_pos ha hwpos))
    linarith
  have hMw_ge : a ≤ (M : ℝ) * w := by
    have h := mul_lt_mul_of_pos_right hM_ge hwpos
    rw [div_mul_cancel₀ a (ne_of_gt hwpos)] at h
    exact le_of_lt h
  have hMw_le : (M : ℝ) * w ≤ a + w := by
    have h := mul_le_mul_of_nonneg_right hM_le (le_of_lt hwpos)
    have hrhs : (a / w + 1) * w = a + w := by
      field_simp [ne_of_gt hwpos]
    linarith
  have hw_eps : 2 * (a + b + 1) * w < ε := by
    dsimp only [w]
    have h1 : 2 * c * (a + b + 1) < (N : ℝ) * ε := (div_lt_iff₀ hden_pos).mp hN_gtB
    have hmul : 2 * (a + b + 1) * (c / (N : ℝ)) = 2 * (a + b + 1) * c / (N : ℝ) := by ring
    rw [hmul, div_lt_iff₀ hNpos]
    linarith
  refine ⟨w, N, M, hwpos, hN1, hM1, le_of_eq hNw.symm, hMw_ge, ?_⟩
  unfold stripWrapArea boxSurface
  rw [hNw]
  have hterm1 : (M : ℝ) * (b * w + w ^ 2) = ((M : ℝ) * w) * (b + w) := by ring
  rw [hterm1]
  have hprod : ((M : ℝ) * w) * (b + w) ≤ (a + w) * (b + w) :=
    mul_le_mul_of_nonneg_right hMw_le (by linarith)
  have hwsq : w ^ 2 < w := by nlinarith
  nlinarith

private lemma part3_thin_strip :
    (∀ a b c ε : ℝ, 0 < a → 0 < b → 0 < c → 0 < ε →
      ∃ (w : ℝ) (N M : ℕ), 0 < w ∧ 1 ≤ N ∧ 1 ≤ M ∧
        c ≤ (N : ℝ) * w ∧ a ≤ (M : ℝ) * w ∧
        stripWrapArea a b w N M < boxSurface a b c + ε) ∧
    (∀ A ε : ℝ, 0 < A → 0 < ε →
      ∃ (s w : ℝ) (N M : ℕ), 0 < s ∧ 0 < w ∧ 1 ≤ N ∧ 1 ≤ M ∧
        s ≤ (N : ℝ) * w ∧ s ≤ (M : ℝ) * w ∧
        stripWrapArea s s w N M ≤ A ∧
        (A / 6) * Real.sqrt (A / 6) - ε < boxVolume s s s) := by
  refine ⟨part3a_strip_wrap, ?_⟩
  intro A ε hA hε
  set s₀ : ℝ := Real.sqrt (A / 6)
  have hs₀pos : 0 < s₀ := Real.sqrt_pos.mpr (by linarith)
  have hs₀sq : s₀ ^ 2 = A / 6 := Real.sq_sqrt (by linarith)
  set δ : ℝ := min (s₀ / 2) (ε / (4 * s₀ ^ 2))
  have hδpos : 0 < δ := lt_min (by linarith) (div_pos hε (by positivity))
  have hδ1 : δ ≤ s₀ / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε / (4 * s₀ ^ 2) := min_le_right _ _
  let s : ℝ := s₀ - δ
  have hspos : 0 < s := by linarith
  have hslt : s < s₀ := by linarith
  have hgap : 0 < A - boxSurface s s s := by
    unfold boxSurface
    nlinarith
  rcases part3a_strip_wrap s s s (A - boxSurface s s s) hspos hspos hspos hgap with
    ⟨w, N, M, hwpos, hN1, hM1, hNw, hMw, harea⟩
  refine ⟨s, w, N, M, hspos, hwpos, hN1, hM1, hNw, hMw, by linarith, ?_⟩
  have hvol_diff : s₀ ^ 3 - s ^ 3 = δ * (s₀ ^ 2 + s₀ * s + s ^ 2) := by
    dsimp only [s]; ring
  have hquad : s₀ ^ 2 + s₀ * s + s ^ 2 < 3 * s₀ ^ 2 := by nlinarith
  have hδmul : δ * (4 * s₀ ^ 2) ≤ ε := (le_div_iff₀ (by positivity)).mp hδ2
  have hvol : boxVolume s s s = s ^ 3 := by unfold boxVolume; ring
  have htarget : (A / 6) * Real.sqrt (A / 6) = s₀ ^ 3 := by
    calc (A / 6) * Real.sqrt (A / 6) = s₀ ^ 2 * s₀ := by rw [← hs₀sq, Real.sqrt_sq (le_of_lt hs₀pos)]
      _ = s₀ ^ 3 := by ring
  rw [hvol, htarget]
  nlinarith

/-! ### Part 4: Incenter Minimax Optimality -/

private lemma triangle_heron_pos {a b c : ℝ} (ht : IsTriangle a b c) :
    0 < semiperimeter a b c ∧ 0 < heronArea a b c ∧ 0 < inradius a b c := by
  rcases ht with ⟨ha, hb, hc, hab, hbc, hca⟩
  have hs : 0 < semiperimeter a b c := by unfold semiperimeter; linarith
  have hsa : 0 < semiperimeter a b c - a := by unfold semiperimeter; linarith
  have hsb : 0 < semiperimeter a b c - b := by unfold semiperimeter; linarith
  have hsc : 0 < semiperimeter a b c - c := by unfold semiperimeter; linarith
  have hΔ : 0 < heronArea a b c := by
    unfold heronArea
    exact Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < inradius a b c := div_pos hΔ hs
  exact ⟨hs, hΔ, hr⟩

private lemma part4_incenter_minimax (a b c d_a d_b d_c : ℝ)
    (ht : IsTriangle a b c) (_hda : 0 ≤ d_a) (_hdb : 0 ≤ d_b) (_hdc : 0 ≤ d_c)
    (hsum : a * d_a + b * d_b + c * d_c = 2 * heronArea a b c) :
    min d_a (min d_b d_c) ≤ inradius a b c ∧
    (min d_a (min d_b d_c) = inradius a b c ↔
      d_a = inradius a b c ∧ d_b = inradius a b c ∧ d_c = inradius a b c) := by
  have ⟨hs, _, _⟩ := triangle_heron_pos ht
  rcases ht with ⟨ha, hb, hc, _, _, _⟩
  set r : ℝ := inradius a b c
  have h2Δ : 2 * heronArea a b c = (a + b + c) * r := by
    have hsr : semiperimeter a b c * r = heronArea a b c :=
      mul_div_cancel₀ (heronArea a b c) (ne_of_gt hs)
    unfold semiperimeter at hsr
    linarith
  set m : ℝ := min d_a (min d_b d_c)
  have hma : m ≤ d_a := min_le_left _ _
  have hmb : m ≤ d_b := le_trans (min_le_right _ _) (min_le_left _ _)
  have hmc : m ≤ d_c := le_trans (min_le_right _ _) (min_le_right _ _)
  have hle : (a + b + c) * m ≤ (a + b + c) * r := by
    have h1 : a * m + b * m + c * m ≤ a * d_a + b * d_b + c * d_c := by nlinarith
    linarith
  have hm_le : m ≤ r := by nlinarith
  refine ⟨hm_le, ?_⟩
  constructor
  · intro heq
    have hda_ge : r ≤ d_a := by linarith
    have hdb_ge : r ≤ d_b := by linarith
    have hdc_ge : r ≤ d_c := by linarith
    have hzero : a * (d_a - r) + b * (d_b - r) + c * (d_c - r) = 0 := by linarith
    have h1 : 0 ≤ a * (d_a - r) := mul_nonneg (le_of_lt ha) (by linarith)
    have h2 : 0 ≤ b * (d_b - r) := mul_nonneg (le_of_lt hb) (by linarith)
    have h3 : 0 ≤ c * (d_c - r) := mul_nonneg (le_of_lt hc) (by linarith)
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨rfl, hdb_eq, hdc_eq⟩
    simp only [m, hdb_eq, hdc_eq, min_self]

/-! ### Part 5: Triangle Area-to-Inradius Gap and Skinny-Triangle Divergence -/

private lemma part5_triangle_gap :
    (∀ a b c : ℝ, IsTriangle a b c →
      3 * Real.sqrt 3 * (inradius a b c) ^ 2 ≤ heronArea a b c ∧
      (3 * Real.sqrt 3 * (inradius a b c) ^ 2 = heronArea a b c ↔ a = b ∧ b = c)) ∧
    (∀ M : ℝ, 0 < M →
      ∃ a b c : ℝ, IsTriangle a b c ∧ M * (inradius a b c) ^ 2 < heronArea a b c) := by
  constructor
  · intro a b c ht
    have ⟨hs, hΔ, hr⟩ := triangle_heron_pos ht
    rcases ht with ⟨ha, hb, hc, hab, hbc, hca⟩
    set s : ℝ := semiperimeter a b c
    set x : ℝ := s - a
    set y : ℝ := s - b
    set z : ℝ := s - c
    have hx : 0 < x := by dsimp only [x, s, semiperimeter]; linarith
    have hy : 0 < y := by dsimp only [y, s, semiperimeter]; linarith
    have hz : 0 < z := by dsimp only [z, s, semiperimeter]; linarith
    have hxyz : x + y + z = s := by dsimp only [x, y, z, s, semiperimeter]; ring
    have hΔsq : (heronArea a b c) ^ 2 = s * x * y * z := by
      unfold heronArea
      exact Real.sq_sqrt (by positivity)
    have hgm := am_gm_three hx hy hz
    rw [hxyz] at hgm
    have h27Δ : 27 * (heronArea a b c) ^ 2 ≤ s ^ 4 := by
      rw [hΔsq]
      nlinarith [hgm.1]
    have h3sq : (3 * Real.sqrt 3) ^ 2 = 27 := by
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc (3 * Real.sqrt 3) ^ 2 = 9 * (Real.sqrt 3) ^ 2 := by ring
        _ = 27 := by rw [h3]; norm_num
    have h3Δ_le : 3 * Real.sqrt 3 * heronArea a b c ≤ s ^ 2 := by
      have hsq_le : (3 * Real.sqrt 3 * heronArea a b c) ^ 2 ≤ (s ^ 2) ^ 2 := by
        calc (3 * Real.sqrt 3 * heronArea a b c) ^ 2
            = (3 * Real.sqrt 3) ^ 2 * (heronArea a b c) ^ 2 := by ring
          _ = 27 * (heronArea a b c) ^ 2 := by rw [h3sq]
          _ ≤ s ^ 4 := h27Δ
          _ = (s ^ 2) ^ 2 := by ring
      have hnn1 : 0 ≤ 3 * Real.sqrt 3 * heronArea a b c := by positivity
      have hnn2 : 0 ≤ s ^ 2 := by positivity
      nlinarith
    have hmain : 3 * Real.sqrt 3 * (inradius a b c) ^ 2 ≤ heronArea a b c := by
      unfold inradius
      have hsne : s ≠ 0 := ne_of_gt hs
      have h1 : 3 * Real.sqrt 3 * (heronArea a b c / s) ^ 2 * s ^ 2 ≤ heronArea a b c * s ^ 2 := by
        have hmul : 3 * Real.sqrt 3 * (heronArea a b c / s) ^ 2 * s ^ 2 =
            (3 * Real.sqrt 3 * heronArea a b c) * heronArea a b c := by
          field_simp [hsne]
        rw [hmul]
        nlinarith
      nlinarith [sq_pos_of_pos hs]
    refine ⟨hmain, ?_⟩
    constructor
    · intro heq
      unfold inradius at heq
      have hsne : s ≠ 0 := ne_of_gt hs
      have h3Δ_eq : 3 * Real.sqrt 3 * heronArea a b c = s ^ 2 := by
        have hmul : 3 * Real.sqrt 3 * (heronArea a b c / s) ^ 2 * s ^ 2 = heronArea a b c * s ^ 2 := by
          rw [heq]
        have hsimp : 3 * Real.sqrt 3 * (heronArea a b c / s) ^ 2 * s ^ 2 =
            (3 * Real.sqrt 3 * heronArea a b c) * heronArea a b c := by
          field_simp [hsne]
        rw [hsimp] at hmul
        nlinarith
      have h27eq : 27 * x * y * z = s ^ 3 := by
        have hsq : (3 * Real.sqrt 3 * heronArea a b c) ^ 2 = (s ^ 2) ^ 2 := by rw [h3Δ_eq]
        have hsq2 : 27 * (s * x * y * z) = s ^ 4 := by
          calc 27 * (s * x * y * z) = (3 * Real.sqrt 3) ^ 2 * (heronArea a b c) ^ 2 := by
                rw [h3sq, hΔsq]
            _ = (3 * Real.sqrt 3 * heronArea a b c) ^ 2 := by ring
            _ = (s ^ 2) ^ 2 := hsq
            _ = s ^ 4 := by ring
        nlinarith
      rcases hgm.2.mp h27eq with ⟨hxy, hyz⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      have hs_eq : s = 3 * a / 2 := by dsimp only [s, semiperimeter]; ring
      have hΔ_eq : heronArea a a a = Real.sqrt 3 * a ^ 2 / 4 := by
        unfold heronArea semiperimeter
        dsimp only
        have harg : (a + a + a) / 2 * ((a + a + a) / 2 - a) *
            ((a + a + a) / 2 - a) * ((a + a + a) / 2 - a) = 3 * (a ^ 2 / 4) ^ 2 := by ring
        rw [harg, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
        ring
      unfold inradius
      change 3 * Real.sqrt 3 * (heronArea a a a / s) ^ 2 = heronArea a a a
      rw [hΔ_eq, hs_eq]
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hane : a ≠ 0 := ne_of_gt ha
      field_simp [hane]
      nlinarith
  · intro M hM
    let h : ℝ := min (1 / 2) (1 / (M + 1))
    have hhpos : 0 < h := lt_min (by norm_num) (div_pos one_pos (by linarith))
    have hh1 : h ≤ 1 / 2 := min_le_left _ _
    have hh2 : h ≤ 1 / (M + 1) := min_le_right _ _
    have htri : IsTriangle 1 1 (2 * h) := by
      refine ⟨by norm_num, by norm_num, by linarith, by linarith, by linarith, by linarith⟩
    refine ⟨1, 1, 2 * h, htri, ?_⟩
    have hs : semiperimeter 1 1 (2 * h) = 1 + h := by unfold semiperimeter; ring
    have hΔsq : (heronArea 1 1 (2 * h)) ^ 2 = h ^ 2 * (1 - h ^ 2) := by
      unfold heronArea
      dsimp only
      rw [hs]
      have harg : (1 + h) * (1 + h - 1) * (1 + h - 1) * (1 + h - 2 * h) =
          h ^ 2 * (1 - h ^ 2) := by ring
      rw [harg]
      exact Real.sq_sqrt (mul_nonneg (sq_nonneg h) (by nlinarith))
    have ⟨_, hΔpos, _⟩ := triangle_heron_pos htri
    have hΔlt : heronArea 1 1 (2 * h) < h := by
      have hsq : (heronArea 1 1 (2 * h)) ^ 2 < h ^ 2 := by
        have hh4 : 0 < h ^ 4 := by positivity
        rw [hΔsq]; nlinarith
      nlinarith
    have hMh : M * h < 1 := by
      have h1 : h * (M + 1) ≤ 1 := (le_div_iff₀ (by linarith)).mp hh2
      nlinarith
    unfold inradius
    rw [hs]
    have h1h : 0 < 1 + h := by linarith
    have hstep : M * heronArea 1 1 (2 * h) < (1 + h) ^ 2 := by
      have h1 : M * heronArea 1 1 (2 * h) < M * h := mul_lt_mul_of_pos_left hΔlt hM
      nlinarith
    have hmul : M * (heronArea 1 1 (2 * h) / (1 + h)) ^ 2 * (1 + h) ^ 2 <
        heronArea 1 1 (2 * h) * (1 + h) ^ 2 := by
      have hsimp : M * (heronArea 1 1 (2 * h) / (1 + h)) ^ 2 * (1 + h) ^ 2 =
          (M * heronArea 1 1 (2 * h)) * heronArea 1 1 (2 * h) := by
        field_simp [ne_of_gt h1h]
      rw [hsimp]
      linarith [mul_lt_mul_of_pos_right hstep hΔpos]
    nlinarith [sq_pos_of_pos h1h]

theorem main_proof : type_of% @OMA.S_mo_395954.main :=
  ⟨part1_box_isoperimetric,
   part2_tilted_square_cube,
   part3_thin_strip,
   part4_incenter_minimax,
   part5_triangle_gap⟩

end OMA.P_mo_395954

theorem OMA.solution : type_of% @OMA.S_mo_395954.main :=
  OMA.P_mo_395954.main_proof
