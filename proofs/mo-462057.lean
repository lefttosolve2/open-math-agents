import OMAStatements.S_mo_462057

namespace OMA.X_mo_462057

open Filter MeasureTheory ProbabilityTheory BoundedContinuousFunction Set
open scoped unitInterval NNReal Topology

abbrev Point := OMA.S_mo_462057.Point
abbrev Letter := OMA.S_mo_462057.Letter
abbrev Cube := OMA.S_mo_462057.Cube

def foldDist (n : ℕ) (a : ZMod n) : ℕ :=
  min a.val (n - a.val)

lemma foldDist_zero (n : ℕ) : foldDist n 0 = 0 := by
  simp [foldDist]

lemma foldDist_add_one {n : ℕ} [NeZero n] (a : ZMod n) :
    foldDist n (1 + a) ≤ foldDist n a + 1 := by
  have hn : 0 < n := NeZero.pos n
  have ha : a.val < n := a.val_lt
  by_cases h : a.val + 1 < n
  · have hval : (1 + a).val = a.val + 1 := by
      have hcast : (1 + a : ZMod n) = ((a.val + 1 : ℕ) : ZMod n) := by
        push_cast
        rw [ZMod.natCast_zmod_val, add_comm]
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt h]
    simp only [foldDist, hval]
    omega
  · have hEq : a.val + 1 = n := by omega
    have hzero : (1 : ZMod n) + a = 0 := by
      have : (1 + a : ZMod n) = ((a.val + 1 : ℕ) : ZMod n) := by
        push_cast
        rw [ZMod.natCast_zmod_val, add_comm]
      rw [this, hEq, ZMod.natCast_self]
    rw [hzero, foldDist_zero]
    omega

lemma foldDist_neg_one_add {n : ℕ} [NeZero n] (a : ZMod n) :
    foldDist n (-1 + a) ≤ foldDist n a + 1 := by
  have hn : 0 < n := NeZero.pos n
  have ha : a.val < n := a.val_lt
  by_cases h0 : a.val = 0
  · have ha0 : a = 0 := by
      rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero]
    rw [ha0, add_zero]
    by_cases hn1 : n = 1
    · subst hn1
      have : (-1 : ZMod 1) = 0 := Subsingleton.elim _ _
      rw [this, foldDist_zero]
      omega
    · have hval : (-1 : ZMod n).val = n - 1 := by
        have hcast : (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, Nat.cast_one, zero_sub]
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      simp only [foldDist, hval]
      omega
  · have hval : (-1 + a).val = a.val - 1 := by
      have hcast : (-1 + a : ZMod n) = ((a.val - 1 : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (by omega : 1 ≤ a.val), ZMod.natCast_zmod_val, Nat.cast_one]
        ring
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    simp only [foldDist, hval]
    omega

lemma foldDist_sign_add {n : ℕ} [NeZero n] (u : Bool) (a : ZMod n) :
    foldDist n (OMA.S_mo_462057.sign u + a) ≤ foldDist n a + 1 := by
  cases u
  · simpa [OMA.S_mo_462057.sign] using foldDist_neg_one_add a
  · simpa [OMA.S_mo_462057.sign] using foldDist_add_one a

def cntX : List Letter → ℕ
  | [] => 0
  | (.x _) :: w => cntX w + 1
  | (.y _) :: w => cntX w

def cntY : List Letter → ℕ
  | [] => 0
  | (.x _) :: w => cntY w
  | (.y _) :: w => cntY w + 1

lemma cntX_add_cntY (w : List Letter) : cntX w + cntY w = w.length := by
  induction w with
  | nil => simp [cntX, cntY]
  | cons l w ih =>
    cases l <;> simp [cntX, cntY] <;> omega

lemma foldDist_endpoint_le {n : ℕ} [NeZero n] (w : List Letter) :
    foldDist n (OMA.S_mo_462057.endpoint w).x ≤ cntX w ∧
    foldDist n (OMA.S_mo_462057.endpoint w).y ≤ cntY w := by
  induction w with
  | nil =>
    simp [OMA.S_mo_462057.endpoint, foldDist_zero, cntX, cntY]
  | cons l w ih =>
    cases l with
    | x u =>
      simp only [OMA.S_mo_462057.endpoint, OMA.S_mo_462057.step, cntX, cntY]
      exact ⟨(foldDist_sign_add u _).trans (Nat.add_le_add_right ih.1 1), ih.2⟩
    | y v =>
      simp only [OMA.S_mo_462057.endpoint, OMA.S_mo_462057.step, cntX, cntY]
      exact ⟨ih.1, (foldDist_sign_add v _).trans (Nat.add_le_add_right ih.2 1)⟩

def run {n : ℕ} (w : List Letter) (p : Point n) : Point n :=
  w.foldr OMA.S_mo_462057.step p

lemma run_append {n : ℕ} (w₁ w₂ : List Letter) (p : Point n) :
    run (w₁ ++ w₂) p = run w₁ (run w₂ p) := by
  simp [run, List.foldr_append]

lemma endpoint_eq_run {n : ℕ} (w : List Letter) :
    OMA.S_mo_462057.endpoint w = run w (⟨0, 0, 0⟩ : Point n) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp [OMA.S_mo_462057.endpoint, run, ih]

lemma run_rep_x_true {n : ℕ} (k : ℕ) (p : Point n) :
    run (List.replicate k (.x true)) p = ⟨(k : ZMod n) + p.x, p.y, (k : ZMod n) * p.y + p.z⟩ := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    simp only [List.replicate_succ, run, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [OMA.S_mo_462057.step, OMA.S_mo_462057.sign, ↓reduceIte, Nat.cast_succ]
    congr 1 <;> ring

lemma run_rep_x_false {n : ℕ} (k : ℕ) (p : Point n) :
    run (List.replicate k (.x false)) p = ⟨p.x - (k : ZMod n), p.y, p.z - (k : ZMod n) * p.y⟩ := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    simp only [List.replicate_succ, run, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [OMA.S_mo_462057.step, OMA.S_mo_462057.sign, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_succ]
    congr 1 <;> ring

lemma run_rep_y_true {n : ℕ} (k : ℕ) (p : Point n) :
    run (List.replicate k (.y true)) p = ⟨p.x, (k : ZMod n) + p.y, p.z⟩ := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    simp only [List.replicate_succ, run, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [OMA.S_mo_462057.step, OMA.S_mo_462057.sign, ↓reduceIte, Nat.cast_succ]
    congr 1
    ring

lemma run_rep_y_false {n : ℕ} (k : ℕ) (p : Point n) :
    run (List.replicate k (.y false)) p = ⟨p.x, p.y - (k : ZMod n), p.z⟩ := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    simp only [List.replicate_succ, run, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [OMA.S_mo_462057.step, OMA.S_mo_462057.sign, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_succ]
    congr 1
    ring

lemma exists_word_z {n : ℕ} [NeZero n] (z : ZMod n) :
    ∃ w : List Letter, OMA.S_mo_462057.endpoint w = ⟨0, 0, z⟩ ∧
      w.length ≤ 6 * (Nat.sqrt n + 1) := by
  set m := Nat.sqrt n + 1
  have hm : 0 < m := Nat.succ_pos _
  set q := z.val / m
  set r := z.val % m
  have hlt : z.val < m * m := lt_trans z.val_lt (Nat.lt_succ_sqrt n)
  have hq : q < m := Nat.div_lt_of_lt_mul hlt
  have hr : r < m := Nat.mod_lt _ hm
  let w : List Letter :=
    List.replicate (q + r) (.x false) ++
    List.replicate 1 (.y false) ++
    List.replicate r (.x true) ++
    List.replicate (m - 1) (.y false) ++
    List.replicate q (.x true) ++
    List.replicate m (.y true)
  refine ⟨w, ?_, ?_⟩
  · rw [endpoint_eq_run]
    simp only [w, run_append, run_rep_y_true, run_rep_x_true, run_rep_y_false, run_rep_x_false]
    have hm1 : ((m : ZMod n) - ((m - 1 : ℕ) : ZMod n)) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      ring
    have hz : ((r : ZMod n) * 1 + (q : ZMod n) * (m : ZMod n)) = z := by
      have hdm : m * q + r = z.val := Nat.div_add_mod z.val m
      have hcast : ((m * q + r : ℕ) : ZMod n) = z := by
        rw [hdm, ZMod.natCast_zmod_val]
      push_cast at hcast
      linear_combination hcast
    congr 1
    · push_cast; ring
    · simp [hm1]
    · simp [hm1]
      simpa using hz
  · simp only [w, List.length_append, List.length_replicate]
    omega

lemma exists_word_point {n : ℕ} [NeZero n] (p : Point n) :
    ∃ w : List Letter, OMA.S_mo_462057.endpoint w = p ∧
      w.length ≤ foldDist n p.x + foldDist n p.y + 6 * (Nat.sqrt n + 1) := by
  obtain ⟨wz, hwz, hlenz⟩ := exists_word_z p.z
  let wx : List Letter :=
    if p.x.val ≤ n - p.x.val then List.replicate p.x.val (.x true)
    else List.replicate (n - p.x.val) (.x false)
  let wy : List Letter :=
    if p.y.val ≤ n - p.y.val then List.replicate p.y.val (.y true)
    else List.replicate (n - p.y.val) (.y false)
  refine ⟨wy ++ wx ++ wz, ?_, ?_⟩
  · rw [endpoint_eq_run, run_append, run_append, ← endpoint_eq_run, hwz]
    have hwx : run wx ⟨0, 0, p.z⟩ = ⟨p.x, 0, p.z⟩ := by
      dsimp only [wx]
      split_ifs with hx
      · rw [run_rep_x_true]
        simp
      · rw [run_rep_x_false]
        have hsub : (0 : ZMod n) - ((n - p.x.val : ℕ) : ZMod n) = p.x := by
          rw [Nat.cast_sub (le_of_lt p.x.val_lt), ZMod.natCast_self, ZMod.natCast_zmod_val]
          ring
        simp [hsub]
    rw [hwx]
    dsimp only [wy]
    split_ifs with hy
    · rw [run_rep_y_true]
      simp
    · rw [run_rep_y_false]
      have hsub : (0 : ZMod n) - ((n - p.y.val : ℕ) : ZMod n) = p.y := by
        rw [Nat.cast_sub (le_of_lt p.y.val_lt), ZMod.natCast_self, ZMod.natCast_zmod_val]
        ring
      simp [hsub]
  · have hlenx : wx.length = foldDist n p.x := by
      dsimp only [wx, foldDist]
      split_ifs with hx
      · simp [min_eq_left hx]
      · simp [min_eq_right (le_of_not_ge hx)]
    have hleny : wy.length = foldDist n p.y := by
      dsimp only [wy, foldDist]
      split_ifs with hy
      · simp [min_eq_left hy]
      · simp [min_eq_right (le_of_not_ge hy)]
    simp only [List.length_append, hlenx, hleny]
    omega

lemma distance_bounds {n : ℕ} [NeZero n] (p : Point n) :
    foldDist n p.x + foldDist n p.y ≤ OMA.S_mo_462057.distance p ∧
    OMA.S_mo_462057.distance p ≤ foldDist n p.x + foldDist n p.y + 6 * (Nat.sqrt n + 1) := by
  obtain ⟨w0, hw0, hlen0⟩ := exists_word_point p
  have hne : {k | ∃ w : List Letter, OMA.S_mo_462057.endpoint w = p ∧ w.length = k}.Nonempty :=
    ⟨w0.length, w0, hw0, rfl⟩
  constructor
  · apply le_csInf hne
    rintro k ⟨w, rfl, rfl⟩
    have h := foldDist_endpoint_le (n := n) w
    have hsum := cntX_add_cntY w
    omega
  · exact le_trans (Nat.sInf_le ⟨w0, hw0, rfl⟩) hlen0

lemma abs_min_sub_min_le (a b : ℝ) :
    |min a (1 - a) - min b (1 - b)| ≤ |a - b| := by
  rcases le_total a (1 - a) with ha | ha <;> rcases le_total b (1 - b) with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb]
    rw [abs_le]
    constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  · rw [min_eq_right ha, min_eq_left hb]
    rw [abs_le]
    constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  · rw [min_eq_right ha, min_eq_right hb]
    have : 1 - a - (1 - b) = -(a - b) := by ring
    rw [this, abs_neg]

lemma foldDist_residue_approx {n : ℕ} [NeZero n] (u : I) :
    |(foldDist n (OMA.S_mo_462057.residue n u) : ℝ) / n - min (u : ℝ) (1 - u)| ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rcases eq_or_lt_of_le u.2.2 with hu1 | hu1
  · have hres : OMA.S_mo_462057.residue n u = 0 := by
      simp [OMA.S_mo_462057.residue, hu1]
    rw [hres, foldDist_zero, hu1]
    simp [le_of_lt hn_pos]
  · have hnu_nonneg : 0 ≤ (n : ℝ) * u := mul_nonneg (le_of_lt hn_pos) u.2.1
    have hnu_lt : (n : ℝ) * u < n := by nlinarith
    have hfloor_lt : ⌊(n : ℝ) * u⌋₊ < n := by
      rw [Nat.floor_lt hnu_nonneg]
      exact hnu_lt
    have hval : (OMA.S_mo_462057.residue n u).val = ⌊(n : ℝ) * u⌋₊ := by
      simp [OMA.S_mo_462057.residue, ZMod.val_natCast, Nat.mod_eq_of_lt hfloor_lt]
    set k := ⌊(n : ℝ) * u⌋₊
    have hfd : (foldDist n (OMA.S_mo_462057.residue n u) : ℝ) / n =
        min ((k : ℝ) / n) (1 - (k : ℝ) / n) := by
      simp only [foldDist, hval]
      rcases le_total k (n - k) with hle | hle
      · rw [min_eq_left hle]
        have hle' : (k : ℝ) ≤ (n : ℝ) - k := by
          have : (k : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hle
          rwa [Nat.cast_sub (le_of_lt hfloor_lt)] at this
        have hdiv : (k : ℝ) / n ≤ 1 - (k : ℝ) / n := by
          rw [← div_self (ne_of_gt hn_pos), ← sub_div, div_le_div_iff_of_pos_right hn_pos]
          exact hle'
        rw [min_eq_left hdiv]
      · rw [min_eq_right hle]
        have hle' : (n : ℝ) - k ≤ (k : ℝ) := by
          have : ((n - k : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
          rwa [Nat.cast_sub (le_of_lt hfloor_lt)] at this
        have hdiv : 1 - (k : ℝ) / n ≤ (k : ℝ) / n := by
          rw [← div_self (ne_of_gt hn_pos), ← sub_div, div_le_div_iff_of_pos_right hn_pos]
          exact hle'
        rw [min_eq_right hdiv, Nat.cast_sub (le_of_lt hfloor_lt), sub_div, div_self (ne_of_gt hn_pos)]
    rw [hfd]
    refine le_trans (abs_min_sub_min_le ((k : ℝ) / n) u) ?_
    have hk1 : (k : ℝ) ≤ (n : ℝ) * u := Nat.floor_le hnu_nonneg
    have hk2 : (n : ℝ) * u < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiff : (k : ℝ) / n - u = ((k : ℝ) - n * u) / n := by
      field_simp
    rw [hdiff, abs_div, abs_of_pos hn_pos, div_le_div_iff_of_pos_right hn_pos, abs_le]
    constructor <;> linarith

lemma sampleDistance_approx {n : ℕ} [NeZero n] (s : Cube) :
    |OMA.S_mo_462057.sampleDistance n s -
      (min (s.1 : ℝ) (1 - s.1) + min (s.2.1 : ℝ) (1 - s.2.1))| ≤
      (6 * (Nat.sqrt n + 1) + 2 : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set p : Point n := ⟨OMA.S_mo_462057.residue n s.1, OMA.S_mo_462057.residue n s.2.1,
    OMA.S_mo_462057.residue n s.2.2⟩
  obtain ⟨hlo, hhi⟩ := distance_bounds p
  have hlo' : ((foldDist n p.x : ℝ) / n + (foldDist n p.y : ℝ) / n) ≤
      OMA.S_mo_462057.sampleDistance n s := by
    rw [OMA.S_mo_462057.sampleDistance, ← add_div, div_le_div_iff_of_pos_right hn_pos]
    exact_mod_cast hlo
  have hhi' : OMA.S_mo_462057.sampleDistance n s ≤
      ((foldDist n p.x : ℝ) / n + (foldDist n p.y : ℝ) / n) +
        (6 * (Nat.sqrt n + 1) : ℝ) / n := by
    rw [OMA.S_mo_462057.sampleDistance, ← add_div, ← add_div, div_le_div_iff_of_pos_right hn_pos]
    exact_mod_cast hhi
  have hx := foldDist_residue_approx (n := n) s.1
  have hy := foldDist_residue_approx (n := n) s.2.1
  have hsplit : (6 * (Nat.sqrt n + 1) + 2 : ℝ) / (n : ℝ) =
      (6 * (Nat.sqrt n + 1) : ℝ) / n + 1 / n + 1 / n := by ring
  rw [abs_le] at hx hy ⊢
  rw [hsplit]
  constructor <;> linarith

lemma err_le_one_eighth {n : ℕ} (hn : 4000 ≤ n) :
    (6 * (Nat.sqrt n + 1) + 2 : ℝ) / (n : ℝ) ≤ 1 / 8 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 8)]
  have hnat : 48 * Nat.sqrt n + 64 ≤ n := by
    by_cases hs : Nat.sqrt n < 50
    · omega
    · have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      nlinarith
  have hreal : (48 * Nat.sqrt n + 64 : ℝ) ≤ n := by exact_mod_cast hnat
  linarith

lemma sampleDistance_nonneg (n : ℕ) (s : Cube) :
    0 ≤ OMA.S_mo_462057.sampleDistance n s := by
  unfold OMA.S_mo_462057.sampleDistance
  positivity

lemma sampleDistance_le_two {n : ℕ} (hn : 4000 ≤ n) (s : Cube) :
    OMA.S_mo_462057.sampleDistance n s ≤ 2 := by
  have : NeZero n := ⟨by omega⟩
  have h1 := (abs_le.mp (sampleDistance_approx (n := n) s)).2
  have h2 := err_le_one_eighth hn
  have h3 : min (s.1 : ℝ) (1 - s.1) ≤ 1 / 2 := by
    rcases le_total (s.1 : ℝ) (1 / 2) with h | h
    · exact min_le_of_left_le h
    · exact min_le_of_right_le (by linarith)
  have h4 : min (s.2.1 : ℝ) (1 - s.2.1) ≤ 1 / 2 := by
    rcases le_total (s.2.1 : ℝ) (1 / 2) with h | h
    · exact min_le_of_left_le h
    · exact min_le_of_right_le (by linarith)
  linarith

lemma measurable_sampleDistance (n : ℕ) :
    Measurable (OMA.S_mo_462057.sampleDistance n) := by
  let enc : Cube → ℕ × ℕ × ℕ := fun s =>
    (⌊(n : ℝ) * (s.1 : ℝ)⌋₊, ⌊(n : ℝ) * (s.2.1 : ℝ)⌋₊, ⌊(n : ℝ) * (s.2.2 : ℝ)⌋₊)
  let dec : ℕ × ℕ × ℕ → ℝ := fun t =>
    (OMA.S_mo_462057.distance (⟨(t.1 : ZMod n), (t.2.1 : ZMod n), (t.2.2 : ZMod n)⟩ : Point n) : ℝ) / n
  have heq : OMA.S_mo_462057.sampleDistance n = dec ∘ enc := rfl
  rw [heq]
  refine Measurable.comp (measurable_of_countable dec) ?_
  have h1 : Measurable (fun s : Cube => ⌊(n : ℝ) * (s.1 : ℝ)⌋₊) :=
    (measurable_const.mul (measurable_subtype_coe.comp measurable_fst)).nat_floor
  have h2 : Measurable (fun s : Cube => ⌊(n : ℝ) * (s.2.1 : ℝ)⌋₊) :=
    (measurable_const.mul (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))).nat_floor
  have h3 : Measurable (fun s : Cube => ⌊(n : ℝ) * (s.2.2 : ℝ)⌋₊) :=
    (measurable_const.mul (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))).nat_floor
  exact h1.prodMk (h2.prodMk h3)

lemma volume_I_preimage_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (volume : Measure I) ((Subtype.val : I → ℝ) ⁻¹' Icc a b) = ENNReal.ofReal (b - a) := by
  rw [unitInterval.volume_def]
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun s hs => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs) _
    (measurableSet_Icc.preimage measurable_subtype_coe)]
  have himg : Subtype.val '' ((Subtype.val : I → ℝ) ⁻¹' Icc a b) = Icc a b := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩, hx, rfl⟩
  rw [himg, Real.volume_Icc]

lemma variance_sampleDistance_ge {n : ℕ} (hn : 4000 ≤ n) :
    (1 : ℝ) / 4096 ≤ variance (OMA.S_mo_462057.sampleDistance n) (volume : Measure Cube) := by
  have : NeZero n := ⟨by omega⟩
  have hm := measurable_sampleDistance n
  rw [variance_eq_integral hm.aemeasurable]
  set μ := ∫ x : Cube, OMA.S_mo_462057.sampleDistance n x ∂volume
  have hint : Integrable (fun s : Cube => (OMA.S_mo_462057.sampleDistance n s - μ) ^ 2) volume := by
    refine Integrable.of_bound ((hm.sub_const μ).pow_const 2).aestronglyMeasurable
      ((2 + |μ|) ^ 2) (ae_of_all _ fun s => ?_)
    have h0 := sampleDistance_nonneg n s
    have h2 := sampleDistance_le_two hn s
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have habs : |OMA.S_mo_462057.sampleDistance n s - μ| ≤ 2 + |μ| := by
      calc |OMA.S_mo_462057.sampleDistance n s - μ|
          ≤ |OMA.S_mo_462057.sampleDistance n s| + |μ| := abs_sub _ _
        _ = OMA.S_mo_462057.sampleDistance n s + |μ| := by rw [abs_of_nonneg h0]
        _ ≤ 2 + |μ| := by linarith
    calc (OMA.S_mo_462057.sampleDistance n s - μ) ^ 2
        = |OMA.S_mo_462057.sampleDistance n s - μ| ^ 2 := (sq_abs _).symm
      _ ≤ (2 + |μ|) ^ 2 := by gcongr
  have hnonneg : ∀ s : Cube, 0 ≤ (OMA.S_mo_462057.sampleDistance n s - μ) ^ 2 := fun s => sq_nonneg _
  rcases le_or_gt (1 / 2 : ℝ) μ with hμ | hμ
  · let S1 : Set I := (Subtype.val : I → ℝ) ⁻¹' Icc 0 (1 / 8)
    let A : Set Cube := S1 ×ˢ (S1 ×ˢ univ)
    have hA_meas : MeasurableSet A :=
      (measurableSet_Icc.preimage measurable_subtype_coe).prod
        ((measurableSet_Icc.preimage measurable_subtype_coe).prod MeasurableSet.univ)
    have hA_vol : (volume : Measure Cube) A = ENNReal.ofReal (1 / 64) := by
      change ((volume : Measure I).prod ((volume : Measure I).prod (volume : Measure I))) A = _
      rw [Measure.prod_prod, Measure.prod_prod,
        volume_I_preimage_Icc (by norm_num) (by norm_num) (by norm_num),
        measure_univ, mul_one, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hbound : ∀ s ∈ A, (1 / 64 : ℝ) ≤ (OMA.S_mo_462057.sampleDistance n s - μ) ^ 2 := by
      intro s hs
      have hs1 : (s.1 : ℝ) ≤ 1 / 8 := hs.1.2
      have hs2 : (s.2.1 : ℝ) ≤ 1 / 8 := hs.2.1.2
      have happrox := (abs_le.mp (sampleDistance_approx (n := n) s)).2
      have herr := err_le_one_eighth hn
      have hmin1 : min (s.1 : ℝ) (1 - s.1) ≤ 1 / 8 := min_le_of_left_le hs1
      have hmin2 : min (s.2.1 : ℝ) (1 - s.2.1) ≤ 1 / 8 := min_le_of_left_le hs2
      have hsd : OMA.S_mo_462057.sampleDistance n s ≤ 3 / 8 := by linarith
      nlinarith
    calc (1 : ℝ) / 4096
        = (1 / 64 : ℝ) * ((volume : Measure Cube) A).toReal := by
          rw [hA_vol, ENNReal.toReal_ofReal (by norm_num)]; norm_num
      _ = ∫ _ in A, (1 / 64 : ℝ) ∂(volume : Measure Cube) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      _ ≤ ∫ s in A, (OMA.S_mo_462057.sampleDistance n s - μ) ^ 2 ∂volume := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn hA_meas hbound
      _ ≤ ∫ s, (OMA.S_mo_462057.sampleDistance n s - μ) ^ 2 ∂volume :=
          setIntegral_le_integral hint (ae_of_all _ hnonneg)
  · let S2 : Set I := (Subtype.val : I → ℝ) ⁻¹' Icc (3 / 8) (5 / 8)
    let B : Set Cube := S2 ×ˢ (S2 ×ˢ univ)
    have hB_meas : MeasurableSet B :=
      (measurableSet_Icc.preimage measurable_subtype_coe).prod
        ((measurableSet_Icc.preimage measurable_subtype_coe).prod MeasurableSet.univ)
    have hB_vol : (volume : Measure Cube) B = ENNReal.ofReal (1 / 16) := by
      change ((volume : Measure I).prod ((volume : Measure I).prod (volume : Measure I))) B = _
      rw [Measure.prod_prod, Measure.prod_prod,
        volume_I_preimage_Icc (by norm_num) (by norm_num) (by norm_num),
        measure_univ, mul_one, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hbound : ∀ s ∈ B, (1 / 64 : ℝ) ≤ (OMA.S_mo_462057.sampleDistance n s - μ) ^ 2 := by
      intro s hs
      have hs1a : (3 / 8 : ℝ) ≤ s.1 := hs.1.1
      have hs1b : (s.1 : ℝ) ≤ 5 / 8 := hs.1.2
      have hs2a : (3 / 8 : ℝ) ≤ s.2.1 := hs.2.1.1
      have hs2b : (s.2.1 : ℝ) ≤ 5 / 8 := hs.2.1.2
      have happrox := (abs_le.mp (sampleDistance_approx (n := n) s)).1
      have herr := err_le_one_eighth hn
      have hmin1 : (3 / 8 : ℝ) ≤ min (s.1 : ℝ) (1 - s.1) := le_min hs1a (by linarith)
      have hmin2 : (3 / 8 : ℝ) ≤ min (s.2.1 : ℝ) (1 - s.2.1) := le_min hs2a (by linarith)
      have hsd : 5 / 8 ≤ OMA.S_mo_462057.sampleDistance n s := by linarith
      nlinarith
    calc (1 : ℝ) / 4096
        ≤ (1 / 64 : ℝ) * ((volume : Measure Cube) B).toReal := by
          rw [hB_vol, ENNReal.toReal_ofReal (by norm_num)]; norm_num
      _ = ∫ _ in B, (1 / 64 : ℝ) ∂(volume : Measure Cube) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      _ ≤ ∫ s in B, (OMA.S_mo_462057.sampleDistance n s - μ) ^ 2 ∂volume := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn hB_meas hbound
      _ ≤ ∫ s, (OMA.S_mo_462057.sampleDistance n s - μ) ^ 2 ∂volume :=
          setIntegral_le_integral hint (ae_of_all _ hnonneg)

lemma abs_standardized_le {n : ℕ} (hn : 4000 ≤ n) (s : Cube) :
    |OMA.S_mo_462057.standardized n s| ≤ 128 := by
  have hvar := variance_sampleDistance_ge hn
  have hsqrt : (1 : ℝ) / 64 ≤ Real.sqrt (variance (OMA.S_mo_462057.sampleDistance n) volume) := by
    have h64 : (1 : ℝ) / 64 = Real.sqrt (1 / 4096) := by
      rw [show (1 / 4096 : ℝ) = (1 / 64) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h64]
    exact Real.sqrt_le_sqrt hvar
  have hint : Integrable (OMA.S_mo_462057.sampleDistance n) (volume : Measure Cube) :=
    Integrable.of_bound (measurable_sampleDistance n).aestronglyMeasurable 2 (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sampleDistance_nonneg n t)]
      exact sampleDistance_le_two hn t)
  have hmean0 : 0 ≤ ∫ x : Cube, OMA.S_mo_462057.sampleDistance n x ∂volume :=
    integral_nonneg (sampleDistance_nonneg n)
  have hmean2 : ∫ x : Cube, OMA.S_mo_462057.sampleDistance n x ∂volume ≤ 2 := by
    calc ∫ x : Cube, OMA.S_mo_462057.sampleDistance n x ∂volume
        ≤ ∫ _ : Cube, (2 : ℝ) ∂volume :=
          integral_mono hint (integrable_const 2) (sampleDistance_le_two hn)
      _ = 2 := by simp
  have hnum : |OMA.S_mo_462057.sampleDistance n s -
      ∫ x : Cube, OMA.S_mo_462057.sampleDistance n x ∂volume| ≤ 2 := by
    have h0 := sampleDistance_nonneg n s
    have h2 := sampleDistance_le_two hn s
    rw [abs_le]
    constructor <;> linarith
  unfold OMA.S_mo_462057.standardized
  rw [abs_div, abs_of_pos (by linarith : 0 < Real.sqrt _)]
  rw [div_le_iff₀ (by linarith : 0 < Real.sqrt _)]
  linarith

noncomputable def bumpFn : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min 1 (max 0 (|x| - 128)),
      continuous_const.min (continuous_const.max (continuous_abs.sub continuous_const))⟩
    1
    (fun x y => by
      have hx0 : 0 ≤ min (1 : ℝ) (max 0 (|x| - 128)) := le_min (by norm_num) (le_max_left _ _)
      have hx1 : min (1 : ℝ) (max 0 (|x| - 128)) ≤ 1 := min_le_left _ _
      have hy0 : 0 ≤ min (1 : ℝ) (max 0 (|y| - 128)) := le_min (by norm_num) (le_max_left _ _)
      have hy1 : min (1 : ℝ) (max 0 (|y| - 128)) ≤ 1 := min_le_left _ _
      dsimp only [ContinuousMap.coe_mk]
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith)

lemma bumpFn_apply (x : ℝ) : bumpFn x = min 1 (max 0 (|x| - 128)) := rfl

lemma bumpFn_eq_zero_of_abs_le {x : ℝ} (hx : |x| ≤ 128) : bumpFn x = 0 := by
  rw [bumpFn_apply, max_eq_left (by linarith), min_eq_right (by norm_num)]

lemma integral_bumpFn_gaussian_pos :
    0 < ∫ x : ℝ, bumpFn x ∂(gaussianReal 0 1) := by
  have hint : Integrable (fun x : ℝ => bumpFn x) (gaussianReal 0 1) :=
    bumpFn.integrable (gaussianReal 0 1)
  have hnonneg : ∀ x : ℝ, 0 ≤ bumpFn x := fun x =>
    le_min (by norm_num) (le_max_left _ _)
  have hIcc : ∀ x ∈ Icc (129 : ℝ) 130, (1 : ℝ) ≤ bumpFn x := by
    intro x hx
    rw [bumpFn_apply]
    have hxabs : 129 ≤ |x| := by
      rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.1
    exact le_min le_rfl (le_max_of_le_right (by linarith))
  have hpos_meas : 0 < ((gaussianReal 0 1) (Icc (129 : ℝ) 130)).toReal := by
    rw [gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    have hpdf_nonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Icc 129 130)]
        fun x => gaussianPDFReal 0 1 x :=
      ae_of_all _ fun x => le_of_lt (gaussianPDFReal_pos 0 1 x (by norm_num))
    have hpdf_int : IntegrableOn (fun x => gaussianPDFReal 0 1 x) (Icc 129 130) volume :=
      (integrable_gaussianPDFReal 0 1).integrableOn
    have hint_pos : 0 < ∫ x in Icc (129 : ℝ) 130, gaussianPDFReal 0 1 x ∂volume := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae hpdf_nonneg hpdf_int]
      have hsupp : Function.support (fun x => gaussianPDFReal 0 1 x) = univ := by
        ext x
        simp [ne_of_gt (gaussianPDFReal_pos 0 1 x (by norm_num))]
      rw [hsupp, univ_inter, Real.volume_Icc]
      norm_num
    rw [ENNReal.toReal_ofReal (le_of_lt hint_pos)]
    exact hint_pos
  calc (0 : ℝ)
      < (1 : ℝ) * ((gaussianReal 0 1) (Icc (129 : ℝ) 130)).toReal := by linarith
    _ = ∫ _ in Icc (129 : ℝ) 130, (1 : ℝ) ∂(gaussianReal 0 1) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    _ ≤ ∫ x in Icc (129 : ℝ) 130, bumpFn x ∂(gaussianReal 0 1) :=
        setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Icc hIcc
    _ ≤ ∫ x, bumpFn x ∂(gaussianReal 0 1) :=
        setIntegral_le_integral hint (ae_of_all _ hnonneg)

end OMA.X_mo_462057

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462057.main) := by
  intro h
  have ht := (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto)
    OMA.X_mo_462057.bumpFn
  have hzero : ∀ᶠ n in Filter.atTop,
      ∫ x : ℝ, OMA.X_mo_462057.bumpFn x ∂(MeasureTheory.Measure.map
        (OMA.S_mo_462057.standardized n) (MeasureTheory.volume : MeasureTheory.Measure OMA.S_mo_462057.Cube)) = 0 := by
    filter_upwards [Filter.eventually_ge_atTop 4000] with n hn
    rw [MeasureTheory.integral_map (h.forall_aemeasurable n)
      OMA.X_mo_462057.bumpFn.continuous.aestronglyMeasurable]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => ?_)
    exact OMA.X_mo_462057.bumpFn_eq_zero_of_abs_le (OMA.X_mo_462057.abs_standardized_le hn s)
  have hlim0 : Filter.Tendsto (fun n => ∫ x : ℝ, OMA.X_mo_462057.bumpFn x ∂(MeasureTheory.Measure.map
        (OMA.S_mo_462057.standardized n) (MeasureTheory.volume : MeasureTheory.Measure OMA.S_mo_462057.Cube)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm)
  have heq : ∫ x : ℝ, OMA.X_mo_462057.bumpFn x ∂(MeasureTheory.Measure.map (fun x : ℝ => x)
      (ProbabilityTheory.gaussianReal 0 1)) = 0 :=
    tendsto_nhds_unique ht hlim0
  rw [MeasureTheory.Measure.map_id'] at heq
  linarith [OMA.X_mo_462057.integral_bumpFn_gaussian_pos]
