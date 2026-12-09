import OMAReductions.R_opg_the_crossing_number_of_the_hypercube_R1

namespace HypercubeUpper

open Set Filter Topology OMA.S_opg_the_crossing_number_of_the_hypercube

/-! ## Section 1: Arithmetic recurrence -/

def fStep (d : ℕ) : ℕ :=
  (d / 2).choose 2 + ((d + 1) / 2).choose 2

def recSmall : ℕ → ℕ
  | 0 => 0
  | d + 1 => 4 * recSmall d + 2 ^ d * fStep d

def recBig : ℕ → ℕ
  | 0 => 1744
  | k + 1 => 4 * recBig k + 2 ^ (7 + k) * fStep (7 + k)

lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have hd : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  omega

lemma fStep_formula (d : ℕ) (hd : 2 ≤ d) :
    4 * fStep d = d * d - 2 * d + (d % 2) := by
  unfold fStep
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have ha : (k + k) / 2 = k := by omega
    have hb : (k + k + 1) / 2 = k := by omega
    have hc : (k + k) % 2 = 0 := by omega
    rw [ha, hb, hc]
    have hk := two_mul_choose_two k
    cases k with
    | zero => omega
    | succ j =>
      simp only [Nat.add_sub_cancel] at hk
      have hsub : (j + 1 + (j + 1)) * (j + 1 + (j + 1)) - 2 * (j + 1 + (j + 1)) =
          4 * ((j + 1) * j) := by
        have : (j + 1 + (j + 1)) * (j + 1 + (j + 1)) =
            4 * ((j + 1) * j) + 2 * (j + 1 + (j + 1)) := by ring
        omega
      omega
  · have ha : (2 * k + 1) / 2 = k := by omega
    have hb : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hc : (2 * k + 1) % 2 = 1 := by omega
    rw [ha, hb, hc]
    have hk1 := two_mul_choose_two k
    have hk2 := two_mul_choose_two (k + 1)
    simp only [Nat.add_sub_cancel] at hk2
    cases k with
    | zero => omega
    | succ j =>
      simp only [Nat.add_sub_cancel] at hk1
      have hsub : (2 * (j + 1) + 1) * (2 * (j + 1) + 1) - 2 * (2 * (j + 1) + 1) + 1 =
          2 * ((j + 1) * j) + 2 * ((j + 1 + 1) * (j + 1)) := by
        have : (2 * (j + 1) + 1) * (2 * (j + 1) + 1) + 1 =
            2 * ((j + 1) * j) + 2 * ((j + 1 + 1) * (j + 1)) + 2 * (2 * (j + 1) + 1) := by ring
        have : 2 * (2 * (j + 1) + 1) ≤ (2 * (j + 1) + 1) * (2 * (j + 1) + 1) := by nlinarith
        omega
      omega

lemma recBig_exact (k : ℕ) :
    3072 * recBig k + 256 * ((3 * (7 + k) ^ 2 + 5) / 2) * 2 ^ (7 + k) =
      479 * 4 ^ (7 + k) := by
  induction k with
  | zero =>
    norm_num [recBig]
  | succ k ih =>
    have hf := fStep_formula (7 + k) (by omega)
    have hpow2 : 2 ^ (7 + (k + 1)) = 2 * 2 ^ (7 + k) := by
      have : 7 + (k + 1) = (7 + k) + 1 := by omega
      rw [this, pow_succ]
      ring
    have hpow4 : 4 ^ (7 + (k + 1)) = 4 * 4 ^ (7 + k) := by
      have : 7 + (k + 1) = (7 + k) + 1 := by omega
      rw [this, pow_succ]
      ring
    have hstep :
        3072 * fStep (7 + k) + 512 * ((3 * (7 + (k + 1)) ^ 2 + 5) / 2) =
          1024 * ((3 * (7 + k) ^ 2 + 5) / 2) := by
      set n := 7 + k
      have hn : 7 ≤ n := by omega
      have hsq1 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      have hmul : n * n = n ^ 2 := by ring
      have hge : 2 * n ≤ n ^ 2 := by nlinarith
      have h7 : 7 + (k + 1) = n + 1 := by omega
      rw [h7, hsq1]
      rw [hmul] at hf
      have hm : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
      rcases hm with h0 | h1
      · have hp1 : (3 * n ^ 2 + 5) % 2 = 1 := by
          have : n ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h0]
          omega
        have hp2 : (3 * (n ^ 2 + 2 * n + 1) + 5) % 2 = 0 := by
          have : n ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h0]
          omega
        omega
      · have hp1 : (3 * n ^ 2 + 5) % 2 = 0 := by
          have : n ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, h1]
          omega
        have hp2 : (3 * (n ^ 2 + 2 * n + 1) + 5) % 2 = 1 := by
          have : n ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, h1]
          omega
        omega
    rw [recBig, hpow2, hpow4]
    calc
      3072 * (4 * recBig k + 2 ^ (7 + k) * fStep (7 + k)) +
          256 * ((3 * (7 + (k + 1)) ^ 2 + 5) / 2) * (2 * 2 ^ (7 + k))
        = 4 * (3072 * recBig k) +
          (3072 * fStep (7 + k) + 512 * ((3 * (7 + (k + 1)) ^ 2 + 5) / 2)) * 2 ^ (7 + k) := by ring
      _ = 4 * (3072 * recBig k) + 1024 * ((3 * (7 + k) ^ 2 + 5) / 2) * 2 ^ (7 + k) := by
          rw [hstep]
      _ = 4 * (3072 * recBig k + 256 * ((3 * (7 + k) ^ 2 + 5) / 2) * 2 ^ (7 + k)) := by ring
      _ = 4 * (479 * 4 ^ (7 + k)) := by rw [ih]
      _ = 479 * (4 * 4 ^ (7 + k)) := by ring

lemma recBig_le (k : ℕ) : (recBig k : ℝ) ≤ 5 / 32 * 4 ^ (7 + k) := by
  have hex := recBig_exact k
  have hle : 3072 * recBig k ≤ 480 * 4 ^ (7 + k) := by
    have h4 : 479 * 4 ^ (7 + k) ≤ 480 * 4 ^ (7 + k) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hreal : (3072 : ℝ) * (recBig k : ℝ) ≤ 480 * (4 : ℝ) ^ (7 + k) := by
    exact_mod_cast hle
  linarith

lemma recSmall_le (d : ℕ) (hd : d < 7) : (recSmall d : ℝ) ≤ 5 / 32 * 4 ^ d := by
  interval_cases d <;> norm_num [recSmall, fStep, Nat.choose]

/-! ## Section 2: 2D segment geometry and PLDrawing -> Drawing bridge -/

abbrev Pt := ℝ × ℝ

def toP (p : Pt) : P := WithLp.toLp 2 ![p.1, p.2]

lemma toP_inj : Function.Injective toP := by
  intro a b h
  have h0 := congrArg (fun q : P => q.ofLp 0) h
  have h1 := congrArg (fun q : P => q.ofLp 1) h
  simp only [toP, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext h0 h1

lemma toP_continuous : Continuous toP := by
  have h : Continuous (fun p : Pt => (![p.1, p.2] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h

def segPt (a b : Pt) (t : ℝ) : Pt :=
  ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)

def segClosed (a b : Pt) : Set Pt :=
  {p | ∃ t ∈ Icc (0 : ℝ) 1, p = segPt a b t}

def segOpen (a b : Pt) : Set Pt :=
  {p | ∃ t ∈ Ioo (0 : ℝ) 1, p = segPt a b t}

noncomputable def slope (a b : Pt) : ℝ :=
  (b.2 - a.2) / (b.1 - a.1)

lemma segPt_zero (a b : Pt) : segPt a b 0 = a := by
  ext <;> simp [segPt]

lemma segPt_one (a b : Pt) : segPt a b 1 = b := by
  ext <;> simp [segPt]

lemma segPt_symm (a b : Pt) (t : ℝ) : segPt b a t = segPt a b (1 - t) := by
  ext <;> simp [segPt] <;> ring

lemma segClosed_symm (a b : Pt) : segClosed b a = segClosed a b := by
  ext p
  constructor <;> rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
  · exact ⟨1 - t, ⟨by linarith, by linarith⟩, segPt_symm a b t⟩
  · exact ⟨1 - t, ⟨by linarith, by linarith⟩, by rw [segPt_symm a b (1 - t), sub_sub_cancel]⟩

lemma segOpen_symm (a b : Pt) : segOpen b a = segOpen a b := by
  ext p
  constructor <;> rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
  · exact ⟨1 - t, ⟨by linarith, by linarith⟩, segPt_symm a b t⟩
  · exact ⟨1 - t, ⟨by linarith, by linarith⟩, by rw [segPt_symm a b (1 - t), sub_sub_cancel]⟩

lemma segOpen_subset_segClosed (a b : Pt) : segOpen a b ⊆ segClosed a b := by
  rintro p ⟨t, ht, rfl⟩
  exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩

lemma left_mem_segClosed (a b : Pt) : a ∈ segClosed a b :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, (segPt_zero a b).symm⟩

lemma right_mem_segClosed (a b : Pt) : b ∈ segClosed a b :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, (segPt_one a b).symm⟩

lemma segPt_inj {a b : Pt} (h : a ≠ b) : Function.Injective (segPt a b) := by
  intro t1 t2 heq
  have h1 : (1 - t1) * a.1 + t1 * b.1 = (1 - t2) * a.1 + t2 * b.1 := congrArg Prod.fst heq
  have h2 : (1 - t1) * a.2 + t1 * b.2 = (1 - t2) * a.2 + t2 * b.2 := congrArg Prod.snd heq
  by_contra hne
  have hsub : t1 - t2 ≠ 0 := sub_ne_zero.mpr hne
  have hx : a.1 = b.1 := by
    have : (t1 - t2) * (b.1 - a.1) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hsub
    linarith
  have hy : a.2 = b.2 := by
    have : (t1 - t2) * (b.2 - a.2) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hsub
    linarith
  exact h (Prod.ext hx hy)

lemma slope_symm (a b : Pt) : slope b a = slope a b := by
  unfold slope
  have h1 : a.2 - b.2 = -(b.2 - a.2) := by ring
  have h2 : a.1 - b.1 = -(b.1 - a.1) := by ring
  rw [h1, h2, neg_div_neg_eq]

lemma segClosed_nonvert_iff {a b p : Pt} (h : a.1 ≠ b.1) :
    p ∈ segClosed a b ↔
      p.1 ∈ Icc (min a.1 b.1) (max a.1 b.1) ∧ p.2 - a.2 = slope a b * (p.1 - a.1) := by
  have hne : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr h.symm
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [segPt]
      rcases le_total a.1 b.1 with hab | hab
      · rw [min_eq_left hab]; nlinarith
      · rw [min_eq_right hab]; nlinarith
    · simp only [segPt]
      rcases le_total a.1 b.1 with hab | hab
      · rw [max_eq_right hab]; nlinarith
      · rw [max_eq_left hab]; nlinarith
    · simp only [segPt, slope]
      field_simp [hne]
      ring
  · rintro ⟨⟨hmin, hmax⟩, hline⟩
    refine ⟨(p.1 - a.1) / (b.1 - a.1), ⟨?_, ?_⟩, ?_⟩
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · rw [min_eq_left hlt.le] at hmin
        exact div_nonneg (by linarith) (by linarith)
      · rw [max_eq_left hgt.le] at hmax
        exact div_nonneg_of_nonpos (by linarith) (by linarith)
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · rw [max_eq_right hlt.le] at hmax
        rw [div_le_one (by linarith)]
        linarith
      · rw [min_eq_right hgt.le] at hmin
        rw [div_le_iff_of_neg (by linarith)]
        linarith
    · ext
      · simp only [segPt]
        field_simp [hne]
        ring
      · simp only [segPt]
        simp only [slope] at hline
        have hmul : (p.2 - a.2) * (b.1 - a.1) = (b.2 - a.2) * (p.1 - a.1) := by
          have := congrArg (fun z => z * (b.1 - a.1)) hline
          field_simp [hne] at this
          linarith
        field_simp [hne]
        linarith

lemma segOpen_nonvert_iff {a b p : Pt} (h : a.1 ≠ b.1) :
    p ∈ segOpen a b ↔
      p.1 ∈ Ioo (min a.1 b.1) (max a.1 b.1) ∧ p.2 - a.2 = slope a b * (p.1 - a.1) := by
  have hne : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr h.symm
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [segPt]
      rcases lt_or_gt_of_ne h with hlt | hgt
      · rw [min_eq_left hlt.le]; nlinarith
      · rw [min_eq_right hgt.le]; nlinarith
    · simp only [segPt]
      rcases lt_or_gt_of_ne h with hlt | hgt
      · rw [max_eq_right hlt.le]; nlinarith
      · rw [max_eq_left hgt.le]; nlinarith
    · simp only [segPt, slope]
      field_simp [hne]
      ring
  · rintro ⟨⟨hmin, hmax⟩, hline⟩
    refine ⟨(p.1 - a.1) / (b.1 - a.1), ⟨?_, ?_⟩, ?_⟩
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · rw [min_eq_left hlt.le] at hmin
        exact div_pos (by linarith) (by linarith)
      · rw [max_eq_left hgt.le] at hmax
        exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · rw [max_eq_right hlt.le] at hmax
        rw [div_lt_one (by linarith)]
        linarith
      · rw [min_eq_right hgt.le] at hmin
        rw [div_lt_iff_of_neg (by linarith)]
        linarith
    · ext
      · simp only [segPt]
        field_simp [hne]
        ring
      · simp only [segPt]
        simp only [slope] at hline
        have hmul : (p.2 - a.2) * (b.1 - a.1) = (b.2 - a.2) * (p.1 - a.1) := by
          have := congrArg (fun z => z * (b.1 - a.1)) hline
          field_simp [hne] at this
          linarith
        field_simp [hne]
        linarith

lemma segClosed_inter_subsingleton {a b c d : Pt}
    (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1) (hsl : slope a b ≠ slope c d) :
    (segClosed a b ∩ segClosed c d).Subsingleton := by
  intro p hp q hq
  have hp1 := ((segClosed_nonvert_iff hab).mp hp.1).2
  have hp2 := ((segClosed_nonvert_iff hcd).mp hp.2).2
  have hq1 := ((segClosed_nonvert_iff hab).mp hq.1).2
  have hq2 := ((segClosed_nonvert_iff hcd).mp hq.2).2
  have hdiff : (slope a b - slope c d) * (p.1 - q.1) = 0 := by linarith
  have hx : p.1 = q.1 := by
    have := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hsl)
    linarith
  have hy : p.2 = q.2 := by rw [hx] at hp1; linarith
  exact Prod.ext hx hy

lemma isCompact_segClosed (a b : Pt) : IsCompact (segClosed a b) := by
  have hcont : Continuous (segPt a b) := by
    unfold segPt
    refine Continuous.prodMk ?_ ?_ <;> fun_prop
  have heq : segClosed a b = segPt a b '' Icc (0 : ℝ) 1 := by
    ext p
    simp [segClosed, eq_comm]
  rw [heq]
  exact isCompact_Icc.image hcont

lemma segClosed_nonempty (a b : Pt) : (segClosed a b).Nonempty :=
  ⟨a, left_mem_segClosed a b⟩

lemma segClosed_disjoint_dist_pos {a b c d : Pt}
    (hdisj : Disjoint (segClosed a b) (segClosed c d)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ segClosed a b, ∀ q ∈ segClosed c d, δ ≤ dist p q := by
  have hcomp : IsCompact (segClosed a b ×ˢ segClosed c d) :=
    (isCompact_segClosed a b).prod (isCompact_segClosed c d)
  have hne : (segClosed a b ×ˢ segClosed c d).Nonempty :=
    (segClosed_nonempty a b).prod (segClosed_nonempty c d)
  have hcont : ContinuousOn (fun pq : Pt × Pt => dist pq.1 pq.2) (segClosed a b ×ˢ segClosed c d) :=
    continuous_dist.continuousOn
  obtain ⟨⟨p0, q0⟩, ⟨hp0, hq0⟩, hmin⟩ := hcomp.exists_isMinOn hne hcont
  have hpos : 0 < dist p0 q0 := by
    rw [dist_pos]
    intro heq
    rw [heq] at hp0
    exact Set.disjoint_left.mp hdisj hp0 hq0
  refine ⟨dist p0 q0, hpos, fun p hp q hq => ?_⟩
  exact hmin (show (p, q) ∈ segClosed a b ×ˢ segClosed c d from ⟨hp, hq⟩)

lemma pt_notMem_segClosed_dist_pos {a b p : Pt} (hp : p ∉ segClosed a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ segClosed a b, δ ≤ dist p q := by
  have hcomp : IsCompact (segClosed a b) := isCompact_segClosed a b
  have hne : (segClosed a b).Nonempty := segClosed_nonempty a b
  have hcont : ContinuousOn (fun q : Pt => dist p q) (segClosed a b) :=
    (continuous_const.dist continuous_id).continuousOn
  obtain ⟨q0, hq0, hmin⟩ := hcomp.exists_isMinOn hne hcont
  have hpos : 0 < dist p q0 := by
    rw [dist_pos]
    intro heq
    rw [heq] at hp
    exact hp hq0
  exact ⟨dist p q0, hpos, fun q hq => hmin hq⟩

/-! ### Polylines and Path construction -/

def toSegs : List Pt → List (Pt × Pt)
  | a :: b :: rest => (a, b) :: toSegs (b :: rest)
  | _ => []

def polySet (pts : List Pt) : Set Pt :=
  ⋃ s ∈ toSegs pts, segClosed s.1 s.2

def PolySimple : List Pt → Prop
  | [] => True
  | [_] => True
  | [a, b] => a ≠ b
  | a :: b :: c :: rest =>
    a ≠ b ∧ segClosed a b ∩ polySet (b :: c :: rest) ⊆ {b} ∧ PolySimple (b :: c :: rest)

lemma toSegs_reverse (pts : List Pt) :
    toSegs pts.reverse = (toSegs pts).reverse.map Prod.swap := by
  induction pts with
  | nil => simp [toSegs]
  | cons a rest ih =>
    cases rest with
    | nil => simp [toSegs]
    | cons b tail =>
      simp only [List.reverse_cons, toSegs] at ih ⊢
      have haux : ∀ (l : List Pt) (x y : Pt),
          toSegs (l ++ [y, x]) = toSegs (l ++ [y]) ++ [(y, x)] := by
        intro l x y
        induction l with
        | nil => simp [toSegs]
        | cons z zs ihz =>
          cases zs with
          | nil => simp [toSegs]
          | cons w ws =>
            simp only [List.cons_append, toSegs]
            rw [← List.cons_append, ihz]
            simp
      have h1 : tail.reverse ++ [b] ++ [a] = tail.reverse ++ [b, a] := by simp
      rw [h1, haux, ih]
      simp [List.map_append]

lemma polySet_reverse (pts : List Pt) : polySet pts.reverse = polySet pts := by
  unfold polySet
  rw [toSegs_reverse]
  ext p
  simp only [mem_iUnion, List.mem_map, List.mem_reverse, exists_prop]
  constructor
  · rintro ⟨_, ⟨s, hmem, rfl⟩, hp⟩
    exact ⟨s, hmem, (segClosed_symm s.1 s.2) ▸ hp⟩
  · rintro ⟨s, hmem, hp⟩
    exact ⟨s.swap, ⟨s, hmem, rfl⟩, (segClosed_symm s.1 s.2).symm ▸ hp⟩

lemma polySet_cons_cons (a b : Pt) (rest : List Pt) :
    polySet (a :: b :: rest) = segClosed a b ∪ polySet (b :: rest) := by
  ext p
  simp [polySet, toSegs]

lemma polySet_pair (a b : Pt) : polySet [a, b] = segClosed a b := by
  ext p
  simp [polySet, toSegs]

def segPath (a b : Pt) : Path (toP a) (toP b) where
  toFun t := toP (segPt a b (t : ℝ))
  continuous_toFun := by
    refine toP_continuous.comp ?_
    unfold segPt
    refine Continuous.prodMk ?_ ?_ <;> fun_prop
  source' := by simp [segPt_zero]
  target' := by simp [segPt_one]

lemma segPath_inj {a b : Pt} (h : a ≠ b) : Function.Injective (segPath a b) := by
  intro t1 t2 heq
  exact Subtype.ext (segPt_inj h (toP_inj heq))

lemma segPath_range (a b : Pt) : range (segPath a b) = toP '' segClosed a b := by
  ext y
  simp only [mem_range, mem_image, segClosed, mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨segPt a b t, ⟨t, t.2, rfl⟩, rfl⟩
  · rintro ⟨p, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩

lemma path_trans_inj {x y z : P} (p : Path x y) (q : Path y z)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hinter : range p ∩ range q ⊆ {y}) :
    Function.Injective (p.trans q) := by
  intro t1 t2 heq
  have hpt : ∀ (s1 s2 : unitInterval), p s1 = q s2 → (s1 : ℝ) = 1 ∧ (s2 : ℝ) = 0 := by
    intro s1 s2 h
    have hy : p s1 = y := hinter ⟨⟨s1, rfl⟩, ⟨s2, h.symm⟩⟩
    have hs1 : s1 = 1 := hp (hy.trans p.target.symm)
    have hs2 : s2 = 0 := hq ((h.symm.trans hy).trans q.source.symm)
    exact ⟨congrArg Subtype.val hs1, congrArg Subtype.val hs2⟩
  by_cases h1 : (t1 : ℝ) ≤ 1 / 2 <;> by_cases h2 : (t2 : ℝ) ≤ 1 / 2
  · simp only [Path.trans_apply, dif_pos h1, dif_pos h2] at heq
    have := congrArg Subtype.val (hp heq)
    dsimp only at this
    exact Subtype.ext (by linarith)
  · simp only [Path.trans_apply, dif_pos h1, dif_neg h2] at heq
    have ⟨hs1, hs2⟩ := hpt _ _ heq
    dsimp only at hs1 hs2
    exact Subtype.ext (by linarith)
  · simp only [Path.trans_apply, dif_neg h1, dif_pos h2] at heq
    have ⟨hs1, hs2⟩ := hpt _ _ heq.symm
    dsimp only at hs1 hs2
    exact Subtype.ext (by linarith)
  · simp only [Path.trans_apply, dif_neg h1, dif_neg h2] at heq
    have := congrArg Subtype.val (hq heq)
    dsimp only at this
    exact Subtype.ext (by linarith)

lemma path_trans_range {x y z : P} (p : Path x y) (q : Path y z) :
    range (p.trans q) = range p ∪ range q := by
  ext w
  simp only [mem_range, mem_union]
  constructor
  · rintro ⟨t, rfl⟩
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · left; rw [Path.trans_apply, dif_pos ht]; exact ⟨_, rfl⟩
    · right; rw [Path.trans_apply, dif_neg ht]; exact ⟨_, rfl⟩
  · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · refine ⟨⟨(s : ℝ) / 2, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩, ?_⟩
      rw [Path.trans_apply, dif_pos (show (s : ℝ) / 2 ≤ 1 / 2 by linarith [s.2.2])]
      congr 1; apply Subtype.ext; dsimp; ring
    · by_cases hs0 : (s : ℝ) = 0
      · have hs : s = 0 := Subtype.ext hs0
        rw [hs, q.source]
        refine ⟨⟨1 / 2, by norm_num⟩, ?_⟩
        rw [Path.trans_apply, dif_pos (by norm_num)]
        have : (⟨2 * (1 / 2 : ℝ), by norm_num⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
        rw [this, p.target]
      · have hpos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
        refine ⟨⟨((s : ℝ) + 1) / 2, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩, ?_⟩
        rw [Path.trans_apply, dif_neg (show ¬ (((s : ℝ) + 1) / 2 ≤ 1 / 2) by linarith)]
        congr 1; apply Subtype.ext; dsimp; ring

def lastPt (a : Pt) : List Pt → Pt
  | [] => a
  | b :: rest => lastPt b rest

lemma lastPt_eq_getLast (a : Pt) (l : List Pt) :
    lastPt a l = (a :: l).getLast (List.cons_ne_nil a l) := by
  induction l generalizing a with
  | nil => simp [lastPt]
  | cons b rest ih =>
    simp only [lastPt, List.getLast_cons (List.cons_ne_nil b rest)]
    exact ih b

noncomputable def polyPathAux (a b : Pt) : (rest : List Pt) → Path (toP a) (toP (lastPt b rest))
  | [] => segPath a b
  | c :: rest => (segPath a b).trans (polyPathAux b c rest)

lemma polyPathAux_range (a b : Pt) (rest : List Pt) :
    range (polyPathAux a b rest) = toP '' polySet (a :: b :: rest) := by
  induction rest generalizing a b with
  | nil =>
    rw [polySet_pair]
    exact segPath_range a b
  | cons c rest ih =>
    change range ((segPath a b).trans (polyPathAux b c rest)) = _
    rw [path_trans_range, segPath_range, ih b c, ← image_union, ← polySet_cons_cons]

lemma polyPathAux_inj (a b : Pt) (rest : List Pt) (hsimp : PolySimple (a :: b :: rest)) :
    Function.Injective (polyPathAux a b rest) := by
  induction rest generalizing a b with
  | nil =>
    exact segPath_inj hsimp
  | cons c rest ih =>
    rcases hsimp with ⟨hab, hinter, hrest⟩
    refine path_trans_inj (segPath a b) (polyPathAux b c rest)
      (segPath_inj hab) (ih b c hrest) ?_
    rw [segPath_range, polyPathAux_range]
    rintro y ⟨⟨p1, hp1, rfl⟩, ⟨p2, hp2, heq⟩⟩
    have hp : p1 = p2 := toP_inj heq.symm
    subst hp
    have hb : p1 = b := hinter ⟨hp1, hp2⟩
    simp [hb]

lemma polyPath_of_list {pts : List Pt} {u v : Pt}
    (hlen : 2 ≤ pts.length) (hu : pts.head? = some u) (hv : pts.getLast? = some v)
    (hsimp : PolySimple pts) :
    ∃ γ : Path (toP u) (toP v),
      Function.Injective γ ∧ range γ = toP '' polySet pts := by
  cases pts with
  | nil => simp at hlen
  | cons a tl =>
    cases tl with
    | nil => simp at hlen
    | cons b rest =>
      have hau : a = u := by simpa using hu
      have hbv : lastPt b rest = v := by
        rw [lastPt_eq_getLast]
        have hv' : (a :: b :: rest).getLast (List.cons_ne_nil _ _) = v := by
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hv
          exact Option.some.inj hv
        simpa [List.getLast_cons (List.cons_ne_nil b rest)] using hv'
      subst hau
      refine ⟨(polyPathAux a b rest).cast rfl (congrArg toP hbv.symm), ?_, ?_⟩
      · exact polyPathAux_inj a b rest hsimp
      · exact polyPathAux_range a b rest

/-! ## Section 3: BalancedPLDrawing, toDrawing, and base case d = 0 -/

def vertCode : {d : ℕ} → (Fin d → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, v => (if v 0 then 1 else 0) + 2 * vertCode (fun i => v i.succ)

lemma vertCode_inj : ∀ {d : ℕ}, Function.Injective (@vertCode d)
  | 0, u, v, _ => funext fun i => i.elim0
  | _ + 1, u, v, h => by
    simp only [vertCode] at h
    have h0 : u 0 = v 0 := by
      cases hu : u 0 <;> cases hv : v 0 <;> simp_all <;> omega
    have hrest : vertCode (fun i => u i.succ) = vertCode (fun i => v i.succ) := by
      cases hu : u 0 <;> cases hv : v 0 <;> simp_all
    have htail := vertCode_inj hrest
    funext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun htail j

def sgnB (b : Bool) : ℝ := if b then 1 else -1

lemma sgnB_sq (b : Bool) : sgnB b * sgnB b = 1 := by
  cases b <;> norm_num [sgnB]

lemma sgnB_not (b : Bool) : sgnB (!b) = -sgnB b := by
  cases b <;> norm_num [sgnB]

noncomputable def sgnR (x : ℝ) : ℝ := if 0 < x then 1 else -1

lemma sgnR_neg {x : ℝ} (hx : x ≠ 0) : sgnR (-x) = -sgnR x := by
  unfold sgnR
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [if_pos (by linarith), if_neg (by linarith)]; ring
  · rw [if_neg (by linarith), if_pos hgt]

def AdjNonPar : List Pt → Prop
  | a :: b :: c :: rest => slope a b ≠ slope b c ∧ AdjNonPar (b :: c :: rest)
  | _ => True

lemma adjNonPar_reverse : ∀ pts : List Pt, AdjNonPar pts → AdjNonPar pts.reverse := by
  have haux : ∀ (l : List Pt) (x : Pt),
      AdjNonPar l →
      (∀ (a b : Pt) (t : List Pt), l = t ++ [a, b] → slope a b ≠ slope b x) →
      AdjNonPar (l ++ [x]) := by
    intro l x hl hlast
    induction l with
    | nil => simp [AdjNonPar]
    | cons a rest ih =>
      cases rest with
      | nil => simp [AdjNonPar]
      | cons b tail =>
        cases tail with
        | nil =>
          simp only [List.cons_append, List.nil_append, AdjNonPar]
          exact ⟨hlast a b [] rfl, trivial⟩
        | cons c ws =>
          simp only [List.cons_append, AdjNonPar] at hl ⊢
          refine ⟨hl.1, ih hl.2 ?_⟩
          intro u v t ht
          exact hlast u v (a :: t) (by simp [ht])
  intro pts
  induction pts with
  | nil => simp [AdjNonPar]
  | cons a rest ih =>
    intro h
    cases rest with
    | nil => simp [AdjNonPar]
    | cons b tail =>
      cases tail with
      | nil => simp [AdjNonPar]
      | cons c ws =>
        simp only [AdjNonPar] at h
        rw [List.reverse_cons]
        refine haux (b :: c :: ws).reverse a (ih h.2) ?_
        intro u v t ht
        have hrev : b :: c :: ws = [v, u] ++ t.reverse := by
          have := congrArg List.reverse ht
          simpa using this
        have hv : b = v := by
          have := congrArg List.head? hrev
          simpa using this
        have hu : c = u := by
          have := congrArg (fun l => l.drop 1 |>.head?) hrev
          simpa using this
        subst hv hu
        rw [slope_symm b c, slope_symm a b]
        exact h.1.symm

def firstPt {V : Type} (pos : V → Pt) (poly : V → V → List Pt) (u v : V) : Pt :=
  (poly u v).getD 1 (pos u)

noncomputable def ordEdges (d : ℕ) : Finset ((Fin d → Bool) × (Fin d → Bool)) := by
  classical
  exact Finset.univ.filter fun e => (hypercube d).Adj e.1 e.2 ∧ vertCode e.1 < vertCode e.2

lemma mem_ordEdges_iff {d : ℕ} {e : (Fin d → Bool) × (Fin d → Bool)} :
    e ∈ ordEdges d ↔ (hypercube d).Adj e.1 e.2 ∧ vertCode e.1 < vertCode e.2 := by
  classical
  simp [ordEdges]

lemma ordEdges_sym2_inj {d : ℕ} {e1 e2 : (Fin d → Bool) × (Fin d → Bool)}
    (h1 : e1 ∈ ordEdges d) (h2 : e2 ∈ ordEdges d)
    (heq : s(e1.1, e1.2) = s(e2.1, e2.2)) : e1 = e2 := by
  rw [mem_ordEdges_iff] at h1 h2
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Prod.ext ha hb
  · rw [ha, hb] at h1; omega

lemma exists_ordEdge_of_mem_edgeSet {d : ℕ} {e : Sym2 (Fin d → Bool)}
    (he : e ∈ (hypercube d).edgeSet) :
    ∃ oe ∈ ordEdges d, s(oe.1, oe.2) = e := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (hypercube d).Adj u v := he
    have hne : vertCode u ≠ vertCode v := fun h => hadj.ne (vertCode_inj h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(u, v), mem_ordEdges_iff.mpr ⟨hadj, hlt⟩, rfl⟩
    · exact ⟨(v, u), mem_ordEdges_iff.mpr ⟨hadj.symm, hgt⟩, Sym2.eq_swap⟩

noncomputable def leftDeg {d : ℕ} (pos : (Fin d → Bool) → Pt)
    (poly : (Fin d → Bool) → (Fin d → Bool) → List Pt) (u : Fin d → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun v => (hypercube d).Adj u v ∧ (firstPt pos poly u v).1 < (pos u).1).card

noncomputable def rightDeg {d : ℕ} (pos : (Fin d → Bool) → Pt)
    (poly : (Fin d → Bool) → (Fin d → Bool) → List Pt) (u : Fin d → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter fun v => (hypercube d).Adj u v ∧ (pos u).1 < (firstPt pos poly u v).1).card

structure BalancedPLDrawing (d : ℕ) where
  pos : (Fin d → Bool) → Pt
  pos_inj : Function.Injective pos
  sigma : (Fin d → Bool) → Bool
  poly : (Fin d → Bool) → (Fin d → Bool) → List Pt
  poly_len : ∀ u v, (hypercube d).Adj u v → 2 ≤ (poly u v).length
  poly_head : ∀ u v, (hypercube d).Adj u v → (poly u v).head? = some (pos u)
  poly_last : ∀ u v, (hypercube d).Adj u v → (poly u v).getLast? = some (pos v)
  poly_symm : ∀ u v, (hypercube d).Adj u v → poly v u = (poly u v).reverse
  nonvert : ∀ u v, (hypercube d).Adj u v → ∀ s ∈ toSegs (poly u v), s.1.1 ≠ s.2.1
  nonpar_adj : ∀ u v, (hypercube d).Adj u v → AdjNonPar (poly u v)
  simple : ∀ u v, (hypercube d).Adj u v → PolySimple (poly u v)
  avoids : ∀ u v, (hypercube d).Adj u v → ∀ w, w ≠ u → w ≠ v → pos w ∉ polySet (poly u v)
  distinct_slopes : ∀ u v1 v2, (hypercube d).Adj u v1 → (hypercube d).Adj u v2 → v1 ≠ v2 →
    ((firstPt pos poly u v1).1 - (pos u).1) * ((firstPt pos poly u v2).1 - (pos u).1) > 0 →
    slope (pos u) (firstPt pos poly u v1) ≠ slope (pos u) (firstPt pos poly u v2)
  balanced : ∀ u, leftDeg pos poly u = d / 2 ∨ rightDeg pos poly u = d / 2
  sigma_compat : ∀ u v, (hypercube d).Adj u v →
    sgnR ((firstPt pos poly u v).1 - (pos u).1) * sgnR ((firstPt pos poly v u).1 - (pos v).1) =
      -(sgnB (sigma u) * sgnB (sigma v))
  clean_inter : ∀ u1 v1 u2 v2,
    (hypercube d).Adj u1 v1 → (hypercube d).Adj u2 v2 → s(u1, v1) ≠ s(u2, v2) →
    ∀ s1 ∈ toSegs (poly u1 v1), ∀ s2 ∈ toSegs (poly u2 v2),
      Disjoint (segClosed s1.1 s1.2) (segClosed s2.1 s2.2) ∨
      (∃ w : Fin d → Bool, (w = u1 ∨ w = v1) ∧ (w = u2 ∨ w = v2) ∧
        segClosed s1.1 s1.2 ∩ segClosed s2.1 s2.2 = {pos w}) ∨
      (slope s1.1 s1.2 ≠ slope s2.1 s2.2 ∧
        segClosed s1.1 s1.2 ∩ segClosed s2.1 s2.2 ⊆ segOpen s1.1 s1.2 ∩ segOpen s2.1 s2.2)

abbrev SegId (d : ℕ) (D : BalancedPLDrawing d) :=
  Σ e : {e // e ∈ ordEdges d}, Fin (toSegs (D.poly e.1.1 e.1.2)).length

def segOf {d : ℕ} (D : BalancedPLDrawing d) (id : SegId d D) : Pt × Pt :=
  (toSegs (D.poly id.1.1.1 id.1.1.2)).get id.2

noncomputable def crossPairs {d : ℕ} (D : BalancedPLDrawing d) :
    Finset (SegId d D × SegId d D) :=
  haveI : DecidablePred (fun p : SegId d D × SegId d D =>
      p.1.1 ≠ p.2.1 ∧
      (segOpen (segOf D p.1).1 (segOf D p.1).2 ∩
       segOpen (segOf D p.2).1 (segOf D p.2).2).Nonempty) :=
    Classical.decPred _
  Finset.univ.filter fun p =>
    p.1.1 ≠ p.2.1 ∧
    (segOpen (segOf D p.1).1 (segOf D p.1).2 ∩
     segOpen (segOf D p.2).1 (segOf D p.2).2).Nonempty

lemma BalancedPLDrawing.cr_le {d : ℕ} (D : BalancedPLDrawing d) {C : ℕ}
    (hC : (crossPairs D).card ≤ 2 * C) :
    cr (hypercube d) ≤ C := by
  classical
  have hpath : ∀ (u v : Fin d → Bool) (hadj : (hypercube d).Adj u v),
      ∃ γ : Path (toP (D.pos u)) (toP (D.pos v)),
        Function.Injective γ ∧ range γ = toP '' polySet (D.poly u v) := fun u v hadj =>
    polyPath_of_list (D.poly_len u v hadj) (D.poly_head u v hadj)
      (D.poly_last u v hadj) (D.simple u v hadj)
  let mkArc : (u v : Fin d → Bool) → (hypercube d).Adj u v →
      Path (toP (D.pos u)) (toP (D.pos v)) :=
    fun u v hadj => Classical.choose (hpath u v hadj)
  have hmk_inj : ∀ u v hadj, Function.Injective (mkArc u v hadj) :=
    fun u v hadj => (Classical.choose_spec (hpath u v hadj)).1
  have hmk_rng : ∀ u v hadj, range (mkArc u v hadj) = toP '' polySet (D.poly u v) :=
    fun u v hadj => (Classical.choose_spec (hpath u v hadj)).2
  let arcFn : (dart : (hypercube d).Dart) →
      Path (toP (D.pos dart.fst)) (toP (D.pos dart.snd)) := fun dart =>
    if hlt : vertCode dart.fst < vertCode dart.snd then
      mkArc dart.fst dart.snd dart.adj
    else
      (mkArc dart.snd dart.fst dart.adj.symm).symm
  have harc_inj : ∀ dart, Function.Injective (arcFn dart) := by
    intro dart
    dsimp only [arcFn]
    split_ifs with hlt
    · exact hmk_inj dart.fst dart.snd dart.adj
    · intro t1 t2 heq
      have := hmk_inj dart.snd dart.fst dart.adj.symm heq
      exact unitInterval.symm_bijective.1 this
  have harc_symm : ∀ dart, arcFn dart.symm = (arcFn dart).symm := by
    intro dart
    have hne : vertCode dart.fst ≠ vertCode dart.snd :=
      fun h => dart.adj.ne (vertCode_inj h)
    dsimp only [arcFn]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : ¬ (vertCode dart.snd < vertCode dart.fst) := by omega
      change (if h : vertCode dart.snd < vertCode dart.fst then mkArc dart.snd dart.fst dart.adj.symm
        else (mkArc dart.fst dart.snd dart.adj).symm) = _
      rw [dif_neg h1, dif_pos hlt]
    · have h1 : ¬ (vertCode dart.fst < vertCode dart.snd) := by omega
      change (if h : vertCode dart.snd < vertCode dart.fst then mkArc dart.snd dart.fst dart.adj.symm
        else (mkArc dart.fst dart.snd dart.adj).symm) = _
      rw [dif_pos hgt, dif_neg h1, Path.symm_symm]
  have hrange_symm : ∀ {x y : P} (γ : Path x y), range γ.symm = range γ := by
    intro x y γ
    ext w
    simp only [mem_range]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨unitInterval.symm t, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨unitInterval.symm t, by simp [Path.symm_apply]⟩
  have harc_rng : ∀ dart, range (arcFn dart) = toP '' polySet (D.poly dart.fst dart.snd) := by
    intro dart
    dsimp only [arcFn]
    split_ifs with hlt
    · exact hmk_rng dart.fst dart.snd dart.adj
    · rw [hrange_symm, hmk_rng dart.snd dart.fst dart.adj.symm,
          D.poly_symm dart.fst dart.snd dart.adj, polySet_reverse]
  let DG : Drawing (hypercube d) := {
    pos := fun v => toP (D.pos v)
    pos_inj := toP_inj.comp D.pos_inj
    arc := arcFn
    arc_inj := harc_inj
    arc_symm := harc_symm
    arc_avoids := fun dart t ht hmem => by
      rcases hmem with ⟨w, hw⟩
      have hne1 : w ≠ dart.fst := by
        intro heq
        subst heq
        have h0 : arcFn dart t = arcFn dart 0 := by rw [← hw, (arcFn dart).source]
        have hval : (t : ℝ) = 0 := congrArg Subtype.val (harc_inj dart h0)
        linarith [ht.1]
      have hne2 : w ≠ dart.snd := by
        intro heq
        subst heq
        have h1 : arcFn dart t = arcFn dart 1 := by rw [← hw, (arcFn dart).target]
        have hval : (t : ℝ) = 1 := congrArg Subtype.val (harc_inj dart h1)
        linarith [ht.2]
      have hmr : toP (D.pos w) ∈ range (arcFn dart) := ⟨t, hw.symm⟩
      rw [harc_rng dart] at hmr
      rcases hmr with ⟨p, hp, hpeq⟩
      have hpw : p = D.pos w := toP_inj hpeq
      subst hpw
      exact D.avoids dart.fst dart.snd dart.adj w hne1 hne2 hp
  }
  have hinner_sub : ∀ oe : {e // e ∈ ordEdges d},
      DG.inner s(oe.1.1, oe.1.2) ⊆ (toP '' polySet (D.poly oe.1.1 oe.1.2)) \ range DG.pos := by
    rintro oe x hx
    simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq] at hx
    rcases hx with ⟨dart, hde, t, ht, rfl⟩
    refine ⟨?_, DG.arc_avoids dart t ht⟩
    have hmr : arcFn dart t ∈ range (arcFn dart) := ⟨t, rfl⟩
    rw [harc_rng dart] at hmr
    have hedge : s(dart.fst, dart.snd) = s(oe.1.1, oe.1.2) := hde
    rw [Sym2.eq_iff] at hedge
    have hpoly : polySet (D.poly dart.fst dart.snd) = polySet (D.poly oe.1.1 oe.1.2) := by
      rcases hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, D.poly_symm oe.1.1 oe.1.2 (mem_ordEdges_iff.mp oe.2).1, polySet_reverse]
    rw [hpoly] at hmr
    exact hmr
  -- Map each element of crossPairs D to a triple in Sym2 × Sym2 × P
  let toTriple : SegId d D × SegId d D → Sym2 (Fin d → Bool) × Sym2 (Fin d → Bool) × P := fun p =>
    let s1 := segOf D p.1
    let s2 := segOf D p.2
    let pt := if h : (segOpen s1.1 s1.2 ∩ segOpen s2.1 s2.2).Nonempty then Classical.choose h else (0, 0)
    (s(p.1.1.1.1, p.1.1.1.2), s(p.2.1.1.1, p.2.1.1.2), toP pt)
  have hcover : DG.crossings ⊆ toTriple '' (crossPairs D : Set _) := by
    rintro ⟨e1, e2, x⟩ ⟨he1, he2, hne, hx1, hx2⟩
    obtain ⟨oe1, hoe1, rfl⟩ := exists_ordEdge_of_mem_edgeSet he1
    obtain ⟨oe2, hoe2, rfl⟩ := exists_ordEdge_of_mem_edgeSet he2
    have hx1' := hinner_sub ⟨oe1, hoe1⟩ hx1
    have hx2' := hinner_sub ⟨oe2, hoe2⟩ hx2
    rcases hx1'.1 with ⟨p, hp1, hpeq1⟩
    rcases hx2'.1 with ⟨p2, hp2, hpeq2⟩
    have hpeq : p2 = p := toP_inj (hpeq2.trans hpeq1.symm)
    rw [hpeq] at hp2
    simp only [polySet, mem_iUnion] at hp1 hp2
    rcases hp1 with ⟨s1, hs1mem, hps1⟩
    rcases hp2 with ⟨s2, hs2mem, hps2⟩
    rw [List.mem_iff_get] at hs1mem hs2mem
    rcases hs1mem with ⟨i1, hi1⟩
    rcases hs2mem with ⟨i2, hi2⟩
    let id1 : SegId d D := ⟨⟨oe1, hoe1⟩, i1⟩
    let id2 : SegId d D := ⟨⟨oe2, hoe2⟩, i2⟩
    have hs1eq : segOf D id1 = s1 := hi1
    have hs2eq : segOf D id2 = s2 := hi2
    have hadj1 : (hypercube d).Adj oe1.1 oe1.2 := (mem_ordEdges_iff.mp hoe1).1
    have hadj2 : (hypercube d).Adj oe2.1 oe2.2 := (mem_ordEdges_iff.mp hoe2).1
    have hclean := D.clean_inter oe1.1 oe1.2 oe2.1 oe2.2 hadj1 hadj2 hne
      s1 (hi1 ▸ List.get_mem _ _) s2 (hi2 ▸ List.get_mem _ _)
    have hnot_disj : ¬ Disjoint (segClosed s1.1 s1.2) (segClosed s2.1 s2.2) :=
      fun hd => Set.disjoint_left.mp hd hps1 hps2
    have hnot_vert : ¬ ∃ w : Fin d → Bool, (w = oe1.1 ∨ w = oe1.2) ∧ (w = oe2.1 ∨ w = oe2.2) ∧
        segClosed s1.1 s1.2 ∩ segClosed s2.1 s2.2 = {D.pos w} := by
      rintro ⟨w, _, _, hsing⟩
      have hpw : p = D.pos w := by
        have : p ∈ ({D.pos w} : Set Pt) := hsing ▸ ⟨hps1, hps2⟩
        exact mem_singleton_iff.mp this
      exact hx1'.2 ⟨w, (congrArg toP hpw.symm).trans hpeq1⟩
    have ⟨hsl, hopen⟩ := (hclean.resolve_left hnot_disj).resolve_left hnot_vert
    have hpopen : p ∈ segOpen s1.1 s1.2 ∩ segOpen s2.1 s2.2 := hopen ⟨hps1, hps2⟩
    have hne_open : (segOpen (segOf D id1).1 (segOf D id1).2 ∩
        segOpen (segOf D id2).1 (segOf D id2).2).Nonempty := by
      rw [hs1eq, hs2eq]; exact ⟨p, hpopen⟩
    have hne_id : id1.1 ≠ id2.1 := fun h => hne (congrArg (fun z => s(z.1.1, z.1.2)) h)
    refine ⟨(id1, id2), ?_, ?_⟩
    · simp only [Finset.mem_coe, crossPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hne_id, hne_open⟩
    · simp only [toTriple]
      dsimp only at hpeq1 ⊢
      rw [dif_pos hne_open]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change toP (Classical.choose hne_open) = x
      rw [← hpeq1]
      congr 1
      have hch := Classical.choose_spec hne_open
      have hch1 : Classical.choose hne_open ∈ segOpen s1.1 s1.2 := hs1eq ▸ hch.1
      have hch2 : Classical.choose hne_open ∈ segOpen s2.1 s2.2 := hs2eq ▸ hch.2
      have hnv1 := D.nonvert oe1.1 oe1.2 hadj1 s1 (hi1 ▸ List.get_mem _ _)
      have hnv2 := D.nonvert oe2.1 oe2.2 hadj2 s2 (hi2 ▸ List.get_mem _ _)
      have hsub := segClosed_inter_subsingleton hnv1 hnv2 hsl
      exact hsub ⟨segOpen_subset_segClosed _ _ hch1, segOpen_subset_segClosed _ _ hch2⟩
        ⟨hps1, hps2⟩
  have hgood : DG.Good := ((crossPairs D).finite_toSet.image toTriple).subset hcover
  have hcard : DG.crossings.ncard ≤ (crossPairs D).card := by
    have h1 := Set.ncard_le_ncard hcover ((crossPairs D).finite_toSet.image toTriple)
    have h2 := Set.ncard_image_le (f := toTriple) (crossPairs D).finite_toSet
    rw [Set.ncard_coe_finset] at h2
    exact h1.trans h2
  have hle : cr (hypercube d) ≤ DG.crossings.ncard / 2 := Nat.sInf_le ⟨DG, hgood, rfl⟩
  omega

def BalancedPLDrawing.zero : BalancedPLDrawing 0 where
  pos := fun _ => (0, 0)
  pos_inj := fun u v _ => funext fun i => i.elim0
  sigma := fun _ => true
  poly := fun _ _ => []
  poly_len := fun _ _ h => by simp [hypercube] at h
  poly_head := fun _ _ h => by simp [hypercube] at h
  poly_last := fun _ _ h => by simp [hypercube] at h
  poly_symm := fun _ _ h => by simp [hypercube] at h
  nonvert := fun _ _ h => by simp [hypercube] at h
  nonpar_adj := fun _ _ h => by simp [hypercube] at h
  simple := fun _ _ h => by simp [hypercube] at h
  avoids := fun _ _ h => by simp [hypercube] at h
  distinct_slopes := fun _ _ _ h => by simp [hypercube] at h
  balanced := fun _ => by left; classical simp [leftDeg, hypercube]
  sigma_compat := fun _ _ h => by simp [hypercube] at h
  clean_inter := fun _ _ _ _ h => by simp [hypercube] at h

lemma BalancedPLDrawing.zero_crossPairs : (crossPairs BalancedPLDrawing.zero).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨⟨⟨⟨u, v⟩, hoe⟩, _⟩, _⟩ _
  have hadj := (mem_ordEdges_iff.mp hoe).1
  simp [hypercube] at hadj

/-! ## Section 4: 1-step ribbon blowup (Q_d -> Q_{d+1}) -/

lemma hypercube_adj_iff {d : ℕ} (x y : Fin d → Bool) :
    (hypercube d).Adj x y ↔ (Finset.univ.filter fun i : Fin d => x i ≠ y i).card = 1 := by
  unfold hypercube
  simp only [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · convert h using 2
      ext i
      simp [ne_comm]
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    subst heq
    simp at h

lemma hypercube_adj_succ_iff {d : ℕ} (x y : Fin (d + 1) → Bool) :
    (hypercube (d + 1)).Adj x y ↔
      (x 0 = y 0 ∧ (hypercube d).Adj (fun i : Fin d => x i.succ) (fun i : Fin d => y i.succ)) ∨
      (x 0 ≠ y 0 ∧ (fun i : Fin d => x i.succ) = (fun i : Fin d => y i.succ)) := by
  rw [hypercube_adj_iff, hypercube_adj_iff]
  set c := (Finset.univ.filter fun i : Fin d => x i.succ ≠ y i.succ).card with hc_def
  have hcard :
      (Finset.univ.filter fun i : Fin (d + 1) => x i ≠ y i).card =
        (if x 0 ≠ y 0 then 1 else 0) + c := by
    rw [Finset.card_filter, hc_def, Finset.card_filter, Fin.sum_univ_succ]
  rw [hcard]
  by_cases h0 : x 0 = y 0
  · simp [h0]
  · have hif : (if x 0 ≠ y 0 then 1 else 0) = 1 := if_pos h0
    rw [hif]
    simp only [h0, false_and, false_or, true_and, ne_eq, not_false_eq_true]
    constructor
    · intro h
      have hzero : c = 0 := by omega
      rw [hc_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
      funext i
      by_contra hne
      exact hzero (Finset.mem_univ i) hne
    · intro heq
      have hzero : c = 0 := by
        rw [hc_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        simp [congrFun heq i]
      omega

open Classical in
lemma hypercube_deg {d : ℕ} (u : Fin d → Bool) :
    (Finset.univ.filter fun v => (hypercube d).Adj u v).card = d := by
  let flip : Fin d → (Fin d → Bool) := fun i j => if j = i then !u j else u j
  have hbij : (Finset.univ.filter fun v => (hypercube d).Adj u v).card =
      (Finset.univ : Finset (Fin d)).card := by
    refine Finset.card_bij (fun v hv => ?_) ?_ ?_ ?_
    · have h1 : (Finset.univ.filter fun i : Fin d => u i ≠ v i).card = 1 :=
        (hypercube_adj_iff u v).mp (Finset.mem_filter.mp hv).2
      exact Classical.choose (Finset.card_eq_one.mp h1)
    · intro _ _; exact Finset.mem_univ _
    · intro v1 hv1 v2 hv2 heq
      have h1 := Classical.choose_spec (Finset.card_eq_one.mp
        ((hypercube_adj_iff u v1).mp (Finset.mem_filter.mp hv1).2))
      have h2 := Classical.choose_spec (Finset.card_eq_one.mp
        ((hypercube_adj_iff u v2).mp (Finset.mem_filter.mp hv2).2))
      set i0 := Classical.choose (Finset.card_eq_one.mp
        ((hypercube_adj_iff u v1).mp (Finset.mem_filter.mp hv1).2))
      rw [← heq] at h2
      funext j
      by_cases hj : j = i0
      · rw [hj]
        have hu1 : u i0 ≠ v1 i0 := by
          have : i0 ∈ Finset.univ.filter fun i => u i ≠ v1 i := by rw [h1]; simp
          exact (Finset.mem_filter.mp this).2
        have hu2 : u i0 ≠ v2 i0 := by
          have : i0 ∈ Finset.univ.filter fun i => u i ≠ v2 i := by rw [h2]; simp
          exact (Finset.mem_filter.mp this).2
        cases hu' : u i0 <;> cases hv1' : v1 i0 <;> cases hv2' : v2 i0
        all_goals (try rw [hu', hv1'] at hu1)
        all_goals (try rw [hu', hv2'] at hu2)
        all_goals simp at hu1 hu2 ⊢
      · have hu1 : u j = v1 j := by
          by_contra hne
          have : j ∈ Finset.univ.filter fun i => u i ≠ v1 i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [h1, Finset.mem_singleton] at this
          exact hj this
        have hu2 : u j = v2 j := by
          by_contra hne
          have : j ∈ Finset.univ.filter fun i => u i ≠ v2 i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [h2, Finset.mem_singleton] at this
          exact hj this
        exact hu1.symm.trans hu2
    · intro i _
      have hfilt : (Finset.univ.filter fun j : Fin d => u j ≠ flip i j) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, flip]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      have hadj : (hypercube d).Adj u (flip i) := by
        rw [hypercube_adj_iff, hfilt, Finset.card_singleton]
      refine ⟨flip i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
      have hspec := Classical.choose_spec (Finset.card_eq_one.mp
        ((hypercube_adj_iff u (flip i)).mp hadj))
      exact Finset.singleton_injective (hfilt.symm.trans hspec).symm
  rw [hbij, Finset.card_fin]

lemma exists_pos_forall {α : Type} [Fintype α] (P : α → ℝ → Prop)
    (hmono : ∀ a ε1 ε2, 0 < ε1 → ε1 ≤ ε2 → P a ε2 → P a ε1)
    (hex : ∀ a, ∃ δ > 0, P a δ) :
    ∃ ε > 0, ∀ a, P a ε := by
  classical
  choose δ hδ_pos hδ_P using hex
  by_cases hne : (Finset.univ : Finset α).Nonempty
  · let S := Finset.univ.image δ
    have hSne : S.Nonempty := hne.image δ
    let m := S.min' hSne
    have hm_mem : m ∈ S := Finset.min'_mem S hSne
    rcases Finset.mem_image.mp hm_mem with ⟨a0, _, ha0⟩
    have hm_pos : 0 < m := ha0 ▸ hδ_pos a0
    refine ⟨m, hm_pos, fun a => ?_⟩
    have hle : m ≤ δ a := Finset.min'_le S (δ a) (Finset.mem_image_of_mem δ (Finset.mem_univ a))
    exact hmono a m (δ a) hm_pos hle (hδ_P a)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun a => ?_⟩
    have : a ∈ (∅ : Finset α) := hne ▸ Finset.mem_univ a
    exact (Finset.notMem_empty a this).elim

lemma exists_pos_forall_of_Ioo {α : Type} [Fintype α] (Q : α → ℝ → Prop)
    (hex : ∀ a, ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → Q a ε) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → ∀ a, Q a ε := by
  have h1 := exists_pos_forall (fun a δ => ∀ ε, 0 < ε → ε < δ → Q a ε)
    (fun a ε1 ε2 _ hle h ε hpos hlt => h ε hpos (lt_of_lt_of_le hlt hle))
    hex
  rcases h1 with ⟨δ, hδ, h⟩
  exact ⟨δ, hδ, fun ε hpos hlt a => h a ε hpos hlt⟩

/-! ### Pure-rational ribbon offset construction -/

noncomputable def bendShift (a b c : Pt) (side : ℝ) : Pt :=
  let c1 := side * sgnR (b.1 - a.1)
  let c2 := side * sgnR (c.1 - b.1)
  if c1 = c2 then (0, c1)
  else
    let m1 := slope a b
    let m2 := slope b c
    ((c2 - c1) / (m1 - m2), (c2 * m1 - c1 * m2) / (m1 - m2))

lemma bendShift_symm {a b c : Pt} {side : ℝ}
    (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) :
    bendShift c b a (-side) = bendShift a b c side := by
  unfold bendShift
  have h1 : c.1 - b.1 ≠ 0 := sub_ne_zero.mpr hbc.symm
  have h2 : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hab.symm
  have hs1 : -side * sgnR (b.1 - c.1) = side * sgnR (c.1 - b.1) := by
    have : b.1 - c.1 = -(c.1 - b.1) := by ring
    rw [this, sgnR_neg h1]; ring
  have hs2 : -side * sgnR (a.1 - b.1) = side * sgnR (b.1 - a.1) := by
    have : a.1 - b.1 = -(b.1 - a.1) := by ring
    rw [this, sgnR_neg h2]; ring
  dsimp only
  rw [hs1, hs2, slope_symm b c, slope_symm a b]
  by_cases heq : side * sgnR (b.1 - a.1) = side * sgnR (c.1 - b.1)
  · simp [heq]
  · have heq' : side * sgnR (c.1 - b.1) ≠ side * sgnR (b.1 - a.1) := Ne.symm heq
    rw [if_neg heq', if_neg heq]
    ext
    · have hnum : side * sgnR (b.1 - a.1) - side * sgnR (c.1 - b.1) =
          -(side * sgnR (c.1 - b.1) - side * sgnR (b.1 - a.1)) := by ring
      have hden : slope b c - slope a b = -(slope a b - slope b c) := by ring
      rw [hnum, hden, neg_div_neg_eq]
    · have hnum : side * sgnR (b.1 - a.1) * slope b c - side * sgnR (c.1 - b.1) * slope a b =
          -(side * sgnR (c.1 - b.1) * slope a b - side * sgnR (b.1 - a.1) * slope b c) := by ring
      have hden : slope b c - slope a b = -(slope a b - slope b c) := by ring
      rw [hnum, hden, neg_div_neg_eq]

lemma bendShift_line1 {a b c : Pt} {side : ℝ} (hsl : slope a b ≠ slope b c) :
    (bendShift a b c side).2 =
      slope a b * (bendShift a b c side).1 + side * sgnR (b.1 - a.1) := by
  unfold bendShift
  dsimp only
  split_ifs with heq
  · simp
  · have hne : slope a b - slope b c ≠ 0 := sub_ne_zero.mpr hsl
    field_simp [hne]
    ring

lemma bendShift_line2 {a b c : Pt} {side : ℝ} (hsl : slope a b ≠ slope b c) :
    (bendShift a b c side).2 =
      slope b c * (bendShift a b c side).1 + side * sgnR (c.1 - b.1) := by
  unfold bendShift
  dsimp only
  split_ifs with heq
  · simp [heq]
  · have hne : slope a b - slope b c ≠ 0 := sub_ne_zero.mpr hsl
    field_simp [hne]
    ring

noncomputable def ribbonVecsMid (a b : Pt) : List Pt → ℝ → List Pt
  | [], side => [(0, side * sgnR (b.1 - a.1))]
  | c :: rest, side => bendShift a b c side :: ribbonVecsMid b c rest side

noncomputable def ribbonVecs : List Pt → ℝ → List Pt
  | a :: b :: rest, side => (0, side * sgnR (b.1 - a.1)) :: ribbonVecsMid a b rest side
  | _, _ => []

noncomputable def ribbonPts (pts : List Pt) (side : ℝ) (ε : ℝ) : List Pt :=
  List.zipWith (fun p w => (p.1 + ε * w.1, p.2 + ε * w.2)) pts (ribbonVecs pts side)

lemma ribbonVecsMid_length (a b : Pt) (rest : List Pt) (side : ℝ) :
    (ribbonVecsMid a b rest side).length = rest.length + 1 := by
  induction rest generalizing a b with
  | nil => simp [ribbonVecsMid]
  | cons c tl ih => simp [ribbonVecsMid, ih]

lemma ribbonVecs_length (pts : List Pt) (h : 2 ≤ pts.length) (side : ℝ) :
    (ribbonVecs pts side).length = pts.length := by
  cases pts with
  | nil => simp at h
  | cons a tl =>
    cases tl with
    | nil => simp at h
    | cons b rest => simp [ribbonVecs, ribbonVecsMid_length]

lemma ribbonPts_length (pts : List Pt) (h : 2 ≤ pts.length) (side ε : ℝ) :
    (ribbonPts pts side ε).length = pts.length := by
  simp [ribbonPts, ribbonVecs_length pts h side]

lemma ribbonPts_head {a b : Pt} {rest : List Pt} {side ε : ℝ} :
    (ribbonPts (a :: b :: rest) side ε).head? =
      some (a.1, a.2 + ε * (side * sgnR (b.1 - a.1))) := by
  simp [ribbonPts, ribbonVecs]

lemma ribbonVecs_append (l : List Pt) (x y : Pt) (side : ℝ)
    (hlen : 1 ≤ l.length) :
    ribbonVecs (l ++ [x, y]) side =
      (ribbonVecs (l ++ [x]) side).dropLast ++
      [bendShift (l.getLast (by intro h0; simp [h0] at hlen)) x y side,
       (0, side * sgnR (y.1 - x.1))] := by
  have hmid : ∀ (a b : Pt) (rest : List Pt),
      ribbonVecsMid a b (rest ++ [x, y]) side =
        (ribbonVecsMid a b (rest ++ [x]) side).dropLast ++
        [bendShift ((a :: b :: rest).getLast (by simp)) x y side,
         (0, side * sgnR (y.1 - x.1))] := by
    intro a b rest
    induction rest generalizing a b with
    | nil =>
      simp [ribbonVecsMid]
    | cons c tl ih =>
      simp only [List.cons_append, ribbonVecsMid]
      have hne : ribbonVecsMid b c (tl ++ [x]) side ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [ribbonVecsMid_length] at this
        simp at this
      rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ih b c]
      simp [List.getLast_cons (List.cons_ne_nil c tl)]
  cases l with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil =>
      simp [ribbonVecs, ribbonVecsMid]
    | cons b tl =>
      simp only [List.cons_append, ribbonVecs]
      have hne : ribbonVecsMid a b (tl ++ [x]) side ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [ribbonVecsMid_length] at this
        simp at this
      rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, hmid a b tl]

lemma zipWith_reverse_eq {α β γ : Type} (f : α → β → γ) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      List.zipWith f l1.reverse l2.reverse = (List.zipWith f l1 l2).reverse
  | [], [], _ => rfl
  | a :: as, b :: bs, hlen => by
    have hlen' : as.length = bs.length := by simpa using hlen
    simp only [List.reverse_cons, List.zipWith_cons_cons]
    have hzw : ∀ (xs : List α) (ys : List β) (x : α) (y : β), xs.length = ys.length →
        List.zipWith f (xs ++ [x]) (ys ++ [y]) = List.zipWith f xs ys ++ [f x y] := by
      intro xs ys x y
      induction xs generalizing ys with
      | nil =>
        cases ys with
        | nil => simp
        | cons _ _ => intro h; simp at h
      | cons a' as' ih =>
        cases ys with
        | nil => intro h; simp at h
        | cons b' bs' =>
          intro h
          simp only [List.cons_append, List.zipWith_cons_cons]
          rw [ih bs' (by simpa using h)]
    rw [hzw as.reverse bs.reverse a b (by simp [hlen']), zipWith_reverse_eq f as bs hlen']

lemma ribbonVecs_reverse (pts : List Pt) (h : 2 ≤ pts.length)
    (hnv : ∀ s ∈ toSegs pts, s.1.1 ≠ s.2.1) (side : ℝ) :
    ribbonVecs pts.reverse (-side) = (ribbonVecs pts side).reverse := by
  induction pts with
  | nil => simp at h
  | cons a tl ih =>
    cases tl with
    | nil => simp at h
    | cons b rest =>
      cases rest with
      | nil =>
        have hab : a.1 ≠ b.1 := hnv (a, b) (by simp [toSegs])
        have hba : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hab.symm
        have hs : -side * sgnR (a.1 - b.1) = side * sgnR (b.1 - a.1) := by
          have : a.1 - b.1 = -(b.1 - a.1) := by ring
          rw [this, sgnR_neg hba]; ring
        simp [ribbonVecs, ribbonVecsMid, hs]
      | cons c ws =>
        have hnv_tail : ∀ s ∈ toSegs (b :: c :: ws), s.1.1 ≠ s.2.1 :=
          fun s hs => hnv s (List.mem_cons_of_mem (a, b) hs)
        have ih' := ih (by simp) hnv_tail
        have hab : a.1 ≠ b.1 := hnv (a, b) (by simp [toSegs])
        have hbc : b.1 ≠ c.1 := hnv (b, c) (by simp [toSegs])
        have hba : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hab.symm
        have hs : -side * sgnR (a.1 - b.1) = side * sgnR (b.1 - a.1) := by
          have : a.1 - b.1 = -(b.1 - a.1) := by ring
          rw [this, sgnR_neg hba]; ring
        have hrev1 : (a :: b :: c :: ws).reverse = (c :: ws).reverse ++ [b, a] := by simp
        have hrev2 : (b :: c :: ws).reverse = (c :: ws).reverse ++ [b] := by simp
        have hlen_cws : 1 ≤ (c :: ws).reverse.length := by simp
        have hlast_cws : (c :: ws).reverse.getLast (by simp) = c := by simp
        rw [hrev1, ribbonVecs_append (c :: ws).reverse b a (-side) hlen_cws]
        rw [← hrev2, ih', hlast_cws, bendShift_symm hab hbc, hs]
        simp [ribbonVecs, ribbonVecsMid]

lemma ribbonPts_reverse (pts : List Pt) (h : 2 ≤ pts.length)
    (hnv : ∀ s ∈ toSegs pts, s.1.1 ≠ s.2.1) (side ε : ℝ) :
    ribbonPts pts.reverse (-side) ε = (ribbonPts pts side ε).reverse := by
  unfold ribbonPts
  rw [ribbonVecs_reverse pts h hnv side]
  have hlen : pts.length = (ribbonVecs pts side).length := (ribbonVecs_length pts h side).symm
  exact zipWith_reverse_eq (fun p w : Pt => (p.1 + ε * w.1, p.2 + ε * w.2)) pts (ribbonVecs pts side) hlen

/-! ### Segment-wise properties of ribbonPts -/

lemma toSegs_length (pts : List Pt) (h : 2 ≤ pts.length) :
    (toSegs pts).length = pts.length - 1 := by
  induction pts with
  | nil => simp at h
  | cons a tl ih =>
    cases tl with
    | nil => simp at h
    | cons b rest =>
      cases rest with
      | nil => simp [toSegs]
      | cons c ws =>
        change ((a, b) :: toSegs (b :: c :: ws)).length = _
        rw [List.length_cons, ih (by simp)]
        simp

lemma toSegs_get (pts : List Pt) (i : ℕ) (hi : i + 1 < pts.length) :
    (toSegs pts)[i]'(by
      rw [toSegs_length pts (by omega)]; omega) =
      (pts[i]'(by omega), pts[i + 1]'hi) := by
  induction pts generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    cases tl with
    | nil => simp at hi
    | cons b rest =>
      cases i with
      | zero => simp [toSegs]
      | succ j =>
        simp only [toSegs, List.getElem_cons_succ]
        exact ih j (by simpa using hi)

lemma ribbonVecs_seg_lines (pts : List Pt) (h : 2 ≤ pts.length)
    (hnp : AdjNonPar pts) (side : ℝ) (i : ℕ) (hi : i + 1 < pts.length) :
    let p0 := pts[i]'(by omega)
    let p1 := pts[i + 1]'hi
    let w0 := (ribbonVecs pts side)[i]'(by rw [ribbonVecs_length pts h side]; omega)
    let w1 := (ribbonVecs pts side)[i + 1]'(by rw [ribbonVecs_length pts h side]; exact hi)
    w0.2 = slope p0 p1 * w0.1 + side * sgnR (p1.1 - p0.1) ∧
    w1.2 = slope p0 p1 * w1.1 + side * sgnR (p1.1 - p0.1) := by
  have hmid : ∀ (a b : Pt) (rest : List Pt) (hnp' : AdjNonPar (a :: b :: rest))
      (j : ℕ) (hj : j + 1 < (b :: rest).length),
      let p0 := (b :: rest)[j]'(by omega)
      let p1 := (b :: rest)[j + 1]'hj
      let w0 := (ribbonVecsMid a b rest side)[j]'(by rw [ribbonVecsMid_length]; simpa using Nat.lt_of_succ_lt hj)
      let w1 := (ribbonVecsMid a b rest side)[j + 1]'(by rw [ribbonVecsMid_length]; simpa using hj)
      w0.2 = slope p0 p1 * w0.1 + side * sgnR (p1.1 - p0.1) ∧
      w1.2 = slope p0 p1 * w1.1 + side * sgnR (p1.1 - p0.1) := by
    intro a b rest
    induction rest generalizing a b with
    | nil =>
      intro _ j hj; simp at hj
    | cons c ws ih =>
      intro hnp' j hj
      cases j with
      | zero =>
        cases ws with
        | nil =>
          simp only [ribbonVecsMid, List.getElem_cons_zero, List.getElem_cons_succ]
          refine ⟨bendShift_line2 hnp'.1, by simp⟩
        | cons d zs =>
          simp only [ribbonVecsMid, List.getElem_cons_zero, List.getElem_cons_succ]
          exact ⟨bendShift_line2 hnp'.1, bendShift_line1 hnp'.2.1⟩
      | succ k =>
        simp only [ribbonVecsMid, List.getElem_cons_succ]
        exact ih b c hnp'.2 k (by simpa using hj)
  cases pts with
  | nil => simp at h
  | cons a tl =>
    cases tl with
    | nil => simp at h
    | cons b rest =>
      cases i with
      | zero =>
        cases rest with
        | nil =>
          simp [ribbonVecs, ribbonVecsMid]
        | cons c ws =>
          simp only [ribbonVecs, ribbonVecsMid, List.getElem_cons_zero, List.getElem_cons_succ]
          exact ⟨by simp, bendShift_line1 hnp.1⟩
      | succ j =>
        simp only [ribbonVecs, List.getElem_cons_succ]
        exact hmid a b rest hnp j (by simpa using hi)

/-! ### Elementary shifted-segment algebra lemmas -/

lemma shifted_seg_line_eq {a b wa wb : Pt} {c ε : ℝ}
    (hab : a.1 ≠ b.1)
    (hwa : wa.2 = slope a b * wa.1 + c)
    (hwb : wb.2 = slope a b * wb.1 + c)
    (hεx : |ε * wa.1| + |ε * wb.1| < |b.1 - a.1|) :
    let a' : Pt := (a.1 + ε * wa.1, a.2 + ε * wa.2)
    let b' : Pt := (b.1 + ε * wb.1, b.2 + ε * wb.2)
    a'.1 ≠ b'.1 ∧
    sgnR (b'.1 - a'.1) = sgnR (b.1 - a.1) ∧
    slope a' b' = slope a b ∧
    (∀ p ∈ segClosed a' b', p.2 - a.2 = slope a b * (p.1 - a.1) + ε * c) := by
  intro a' b'
  have hdx_eq : b'.1 - a'.1 = (b.1 - a.1) + (ε * wb.1 - ε * wa.1) := by ring
  have hdiff_lt : |ε * wb.1 - ε * wa.1| < |b.1 - a.1| := by
    calc |ε * wb.1 - ε * wa.1| ≤ |ε * wb.1| + |ε * wa.1| := abs_sub _ _
      _ = |ε * wa.1| + |ε * wb.1| := add_comm _ _
      _ < |b.1 - a.1| := hεx
  have hsgn : sgnR (b'.1 - a'.1) = sgnR (b.1 - a.1) ∧ a'.1 ≠ b'.1 := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hpos : 0 < b.1 - a.1 := by linarith
      rw [abs_of_pos hpos] at hdiff_lt
      have hpos' : 0 < b'.1 - a'.1 := by linarith [(abs_lt.mp hdiff_lt).1]
      exact ⟨by simp [sgnR, hpos, hpos'], by linarith⟩
    · have hneg : b.1 - a.1 < 0 := by linarith
      rw [abs_of_neg hneg] at hdiff_lt
      have hneg' : b'.1 - a'.1 < 0 := by linarith [(abs_lt.mp hdiff_lt).2]
      exact ⟨by simp [sgnR, not_lt.mpr hneg.le, not_lt.mpr hneg'.le], by linarith⟩
  have hsl : slope a' b' = slope a b := by
    have hne : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hab.symm
    have hne' : b'.1 - a'.1 ≠ 0 := sub_ne_zero.mpr hsgn.2.symm
    have hba : b.2 - a.2 = slope a b * (b.1 - a.1) := by
      unfold slope; field_simp [hne]
    have hnum : b'.2 - a'.2 = slope a b * (b'.1 - a'.1) := by
      change (b.2 + ε * wb.2) - (a.2 + ε * wa.2) = slope a b * ((b.1 + ε * wb.1) - (a.1 + ε * wa.1))
      rw [hwa, hwb]
      linarith
    rw [show slope a' b' = (b'.2 - a'.2) / (b'.1 - a'.1) from rfl, hnum, mul_div_cancel_right₀ _ hne']
  refine ⟨hsgn.2, hsgn.1, hsl, fun p hp => ?_⟩
  have hline := ((segClosed_nonvert_iff hsgn.2).mp hp).2
  rw [hsl] at hline
  change p.2 - (a.2 + ε * wa.2) = slope a b * (p.1 - (a.1 + ε * wa.1)) at hline
  rw [hwa] at hline
  linarith

lemma shifted_seg_disjoint_self {a b wa wb : Pt} {c ε : ℝ}
    (hab : a.1 ≠ b.1) (hc : c ≠ 0) (hε : 0 < ε)
    (hwa : wa.2 = slope a b * wa.1 + c)
    (hwb : wb.2 = slope a b * wb.1 + c)
    (hεx : |ε * wa.1| + |ε * wb.1| < |b.1 - a.1|) :
    Disjoint (segClosed a b) (segClosed (a.1 + ε * wa.1, a.2 + ε * wa.2) (b.1 + ε * wb.1, b.2 + ε * wb.2)) := by
  have hsh := shifted_seg_line_eq hab hwa hwb hεx
  rw [Set.disjoint_left]
  intro p hp1 hp2
  have h1 := ((segClosed_nonvert_iff hab).mp hp1).2
  have h2 := hsh.2.2.2 p hp2
  have h0 : ε * c = 0 := by linarith
  exact mul_ne_zero hε.ne' hc h0

lemma segPt_shift_dist_le (a b wa wb : Pt) {ε : ℝ} (hε : 0 ≤ ε) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (segPt (a.1 + ε * wa.1, a.2 + ε * wa.2) (b.1 + ε * wb.1, b.2 + ε * wb.2) t) (segPt a b t) ≤
      ε * max (max |wa.1| |wa.2|) (max |wb.1| |wb.2|) := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  set M := max (max |wa.1| |wa.2|) (max |wb.1| |wb.2|)
  have hwa1 : |wa.1| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hwa2 : |wa.2| ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hwb1 : |wb.1| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hwb2 : |wb.2| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
  refine max_le ?_ ?_
  · simp only [segPt]
    have heq : ((1 - t) * (a.1 + ε * wa.1) + t * (b.1 + ε * wb.1)) - ((1 - t) * a.1 + t * b.1) =
        ε * ((1 - t) * wa.1 + t * wb.1) := by ring
    rw [heq, abs_mul, abs_of_nonneg hε]
    refine mul_le_mul_of_nonneg_left ?_ hε
    calc |(1 - t) * wa.1 + t * wb.1|
        ≤ |(1 - t) * wa.1| + |t * wb.1| := abs_add_le _ _
      _ = (1 - t) * |wa.1| + t * |wb.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
      _ ≤ (1 - t) * M + t * M := by nlinarith
      _ = M := by ring
  · simp only [segPt]
    have heq : ((1 - t) * (a.2 + ε * wa.2) + t * (b.2 + ε * wb.2)) - ((1 - t) * a.2 + t * b.2) =
        ε * ((1 - t) * wa.2 + t * wb.2) := by ring
    rw [heq, abs_mul, abs_of_nonneg hε]
    refine mul_le_mul_of_nonneg_left ?_ hε
    calc |(1 - t) * wa.2 + t * wb.2|
        ≤ |(1 - t) * wa.2| + |t * wb.2| := abs_add_le _ _
      _ = (1 - t) * |wa.2| + t * |wb.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
      _ ≤ (1 - t) * M + t * M := by nlinarith
      _ = M := by ring

lemma bend_adj_shifted_disjoint {a b c wa : Pt} {side ε : ℝ}
    (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hsl : slope a b ≠ slope b c)
    (hside : side = 1 ∨ side = -1) (hε : 0 < ε)
    (hwa : wa.2 = slope a b * wa.1 + side * sgnR (b.1 - a.1))
    (hεx : |ε * wa.1| + |ε * (bendShift a b c side).1| < |b.1 - a.1|) :
    let wb := bendShift a b c side
    Disjoint (segClosed (a.1 + ε * wa.1, a.2 + ε * wa.2) (b.1 + ε * wb.1, b.2 + ε * wb.2))
      (segClosed b c) := by
  intro wb
  have hwb1 : wb.2 = slope a b * wb.1 + side * sgnR (b.1 - a.1) := bendShift_line1 hsl
  have hsh := shifted_seg_line_eq hab hwa hwb1 hεx
  have hside_ne : side ≠ 0 := by rcases hside with rfl | rfl <;> norm_num
  have hsgn_sq : ∀ x : ℝ, sgnR x * sgnR x = 1 := by
    intro x; unfold sgnR; split_ifs <;> norm_num
  rw [Set.disjoint_left]
  intro p hp1 hp2
  have hline1 := hsh.2.2.2 p hp1
  have hline2 := ((segClosed_nonvert_iff hbc).mp hp2).2
  have hba_eq : b.2 - a.2 = slope a b * (b.1 - a.1) := by
    unfold slope; field_simp [sub_ne_zero.mpr hab.symm]
  -- At p: (slope a b - slope b c) * (p.1 - b.1) = -ε * c1
  set c1 := side * sgnR (b.1 - a.1)
  set c2 := side * sgnR (c.1 - b.1)
  have hpx : (slope a b - slope b c) * (p.1 - b.1) = -(ε * c1) := by linarith
  -- Check x-range of p on shifted seg1 and on seg2:
  have hrx1 := ((segClosed_nonvert_iff hsh.1).mp hp1).1
  have hrx2 := ((segClosed_nonvert_iff hbc).mp hp2).1
  -- On seg1 (a' to b'): (p.1 - b'.1) * sgnR (b.1 - a.1) ≤ 0
  have hp_le_b' : (p.1 - (b.1 + ε * wb.1)) * sgnR (b.1 - a.1) ≤ 0 := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hpos : 0 < b.1 - a.1 := by linarith
      have hs : sgnR (b.1 - a.1) = 1 := by simp [sgnR, hpos]
      have hs' : sgnR ((b.1 + ε * wb.1) - (a.1 + ε * wa.1)) = 1 := hsh.2.1.trans hs
      have hlt' : a.1 + ε * wa.1 < b.1 + ε * wb.1 := by
        unfold sgnR at hs'; split_ifs at hs' with h <;> linarith
      rw [max_eq_right hlt'.le] at hrx1
      rw [hs]; linarith [hrx1.2]
    · have hneg : b.1 - a.1 < 0 := by linarith
      have hs : sgnR (b.1 - a.1) = -1 := by simp [sgnR, not_lt.mpr hneg.le]
      have hs' : sgnR ((b.1 + ε * wb.1) - (a.1 + ε * wa.1)) = -1 := hsh.2.1.trans hs
      have hgt' : b.1 + ε * wb.1 < a.1 + ε * wa.1 := by
        unfold sgnR at hs'; split_ifs at hs' with h
        · linarith
        · exact lt_of_le_of_ne (by linarith) hsh.1.symm
      rw [min_eq_right hgt'.le] at hrx1
      rw [hs]; linarith [hrx1.1]
  -- On seg2 (b to c): (p.1 - b.1) * sgnR (c.1 - b.1) ≥ 0
  have hp_ge_b : 0 ≤ (p.1 - b.1) * sgnR (c.1 - b.1) := by
    rcases lt_or_gt_of_ne hbc with hlt | hgt
    · have hpos : 0 < c.1 - b.1 := by linarith
      rw [min_eq_left hlt.le] at hrx2
      simp only [sgnR, if_pos hpos]; linarith [hrx2.1]
    · have hneg : c.1 - b.1 < 0 := by linarith
      rw [max_eq_left hgt.le] at hrx2
      simp only [sgnR, if_neg (not_lt.mpr hneg.le)]; linarith [hrx2.2]
  by_cases hceq : c1 = c2
  · -- X-monotone bend: wb.1 = 0 and sgnR (c.1 - b.1) = sgnR (b.1 - a.1)
    have hwb0 : wb.1 = 0 := by simp [wb, bendShift, c1, c2, hceq]
    have hsgn_eq : sgnR (c.1 - b.1) = sgnR (b.1 - a.1) := by
      have : side * sgnR (b.1 - a.1) = side * sgnR (c.1 - b.1) := hceq
      exact (mul_left_cancel₀ hside_ne this).symm
    rw [hwb0, mul_zero, add_zero] at hp_le_b'
    rw [hsgn_eq] at hp_ge_b
    have hzero : (p.1 - b.1) * sgnR (b.1 - a.1) = 0 := le_antisymm hp_le_b' hp_ge_b
    have hp1eq : p.1 = b.1 := by
      have hsne : sgnR (b.1 - a.1) ≠ 0 := by unfold sgnR; split_ifs <;> norm_num
      linarith [(mul_eq_zero.mp hzero).resolve_right hsne]
    rw [hp1eq, sub_self, mul_zero] at hpx
    have hc1ne : c1 ≠ 0 := by
      refine mul_ne_zero hside_ne ?_
      unfold sgnR; split_ifs <;> norm_num
    exact mul_ne_zero hε.ne' hc1ne (by linarith)
  · -- Hairpin bend: c2 = -c1 and wb.1 = 2 * (p.1 - b.1) / ε!!
    have hceq' : sgnR (b.1 - a.1) ≠ sgnR (c.1 - b.1) := fun h => hceq (by simp [c1, c2, h])
    have hsgn_opp : sgnR (c.1 - b.1) = -sgnR (b.1 - a.1) := by
      unfold sgnR at hceq' ⊢
      split_ifs at hceq' ⊢ <;> simp_all
    have hc2 : c2 = -c1 := by simp [c1, c2, hsgn_opp]
    have hwb1_eq : wb.1 = (c2 - c1) / (slope a b - slope b c) := by
      simp [wb, bendShift, c1, c2, hceq]
    have hne_sl : slope a b - slope b c ≠ 0 := sub_ne_zero.mpr hsl
    have hew : ε * wb.1 = 2 * (p.1 - b.1) := by
      rw [hwb1_eq, hc2]
      have : (slope a b - slope b c) * (ε * ((-c1 - c1) / (slope a b - slope b c))) =
          (slope a b - slope b c) * (2 * (p.1 - b.1)) := by
        field_simp [hne_sl]
        linarith
      exact mul_left_cancel₀ hne_sl this
    rw [hew] at hp_le_b'
    rw [hsgn_opp] at hp_ge_b
    have hzero : (p.1 - b.1) * sgnR (b.1 - a.1) = 0 := by linarith
    have hp1eq : p.1 = b.1 := by
      have hsne : sgnR (b.1 - a.1) ≠ 0 := by unfold sgnR; split_ifs <;> norm_num
      linarith [(mul_eq_zero.mp hzero).resolve_right hsne]
    rw [hp1eq, sub_self, mul_zero] at hpx
    have hc1ne : c1 ≠ 0 := by
      refine mul_ne_zero hside_ne ?_
      unfold sgnR; split_ifs <;> norm_num
    exact mul_ne_zero hε.ne' hc1ne (by linarith)

/-! ### Section 4B: Stability of strict crossings, shared-vertex rays, and elbows -/

lemma shifted_disjoint_of_disjoint {a b c d wa wb wc wd : Pt}
    (hdisj : Disjoint (segClosed a b) (segClosed c d)) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
      Disjoint (segClosed a b) (segClosed (c.1 + ε * wc.1, c.2 + ε * wc.2) (d.1 + ε * wd.1, d.2 + ε * wd.2)) ∧
      Disjoint (segClosed (a.1 + ε * wa.1, a.2 + ε * wa.2) (b.1 + ε * wb.1, b.2 + ε * wb.2)) (segClosed c d) ∧
      Disjoint (segClosed (a.1 + ε * wa.1, a.2 + ε * wa.2) (b.1 + ε * wb.1, b.2 + ε * wb.2))
               (segClosed (c.1 + ε * wc.1, c.2 + ε * wc.2) (d.1 + ε * wd.1, d.2 + ε * wd.2)) := by
  obtain ⟨d0, hd0, hdist⟩ := segClosed_disjoint_dist_pos hdisj
  set M1 := max (max |wa.1| |wa.2|) (max |wb.1| |wb.2|)
  set M2 := max (max |wc.1| |wc.2|) (max |wd.1| |wd.2|)
  have hM1 : 0 ≤ M1 := le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM2 : 0 ≤ M2 := le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨d0 / (M1 + M2 + 1), by positivity, fun ε hε hlt => ?_⟩
  have hεM : ε * (M1 + M2 + 1) < d0 := (lt_div_iff₀ (by linarith)).mp hlt
  have hεM1 : ε * M1 < d0 := by nlinarith
  have hεM2 : ε * M2 < d0 := by nlinarith
  have hεM12 : ε * M1 + ε * M2 < d0 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro p hp ⟨t, ht, hpeq⟩
    have h1 := hdist p hp (segPt c d t) ⟨t, ht, rfl⟩
    have h2 := segPt_shift_dist_le c d wc wd hε.le ht
    rw [← hpeq] at h2
    linarith
  · rw [Set.disjoint_left]
    rintro p ⟨t, ht, hpeq⟩ hp
    have h1 := hdist (segPt a b t) ⟨t, ht, rfl⟩ p hp
    have h2 := segPt_shift_dist_le a b wa wb hε.le ht
    rw [← hpeq, dist_comm] at h2
    linarith
  · rw [Set.disjoint_left]
    rintro p ⟨t1, ht1, h1eq⟩ ⟨t2, ht2, h2eq⟩
    have h1 := hdist (segPt a b t1) ⟨t1, ht1, rfl⟩ (segPt c d t2) ⟨t2, ht2, rfl⟩
    have hd1 := segPt_shift_dist_le a b wa wb hε.le ht1
    have hd2 := segPt_shift_dist_le c d wc wd hε.le ht2
    rw [← h1eq, dist_comm] at hd1
    rw [← h2eq] at hd2
    have htri := dist_triangle (segPt a b t1) p (segPt c d t2)
    linarith

lemma shifted_pt_avoids {a b wa wb wp p : Pt}
    (hp : p ∉ segClosed a b) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
      p ∉ segClosed (a.1 + ε * wa.1, a.2 + ε * wa.2) (b.1 + ε * wb.1, b.2 + ε * wb.2) ∧
      (p.1 + ε * wp.1, p.2 + ε * wp.2) ∉ segClosed a b ∧
      (p.1 + ε * wp.1, p.2 + ε * wp.2) ∉
        segClosed (a.1 + ε * wa.1, a.2 + ε * wa.2) (b.1 + ε * wb.1, b.2 + ε * wb.2) := by
  obtain ⟨d0, hd0, hdist⟩ := pt_notMem_segClosed_dist_pos hp
  set M1 := max (max |wa.1| |wa.2|) (max |wb.1| |wb.2|)
  set M2 := max |wp.1| |wp.2|
  have hM1 : 0 ≤ M1 := le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM2 : 0 ≤ M2 := le_trans (abs_nonneg _) (le_max_left _ _)
  refine ⟨d0 / (M1 + M2 + 1), by positivity, fun ε hε hlt => ?_⟩
  have hεM : ε * (M1 + M2 + 1) < d0 := (lt_div_iff₀ (by linarith)).mp hlt
  have hεM1 : ε * M1 < d0 := by nlinarith
  have hεM2 : ε * M2 < d0 := by nlinarith
  have hεM12 : ε * M1 + ε * M2 < d0 := by nlinarith
  have hdp : dist (p.1 + ε * wp.1, p.2 + ε * wp.2) p ≤ ε * M2 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le ?_ ?_
    · have : (p.1 + ε * wp.1) - p.1 = ε * wp.1 := by ring
      rw [this, abs_mul, abs_of_nonneg hε.le]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
    · have : (p.2 + ε * wp.2) - p.2 = ε * wp.2 := by ring
      rw [this, abs_mul, abs_of_nonneg hε.le]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t, ht, heq⟩
    have h1 := hdist (segPt a b t) ⟨t, ht, rfl⟩
    have h2 := segPt_shift_dist_le a b wa wb hε.le ht
    rw [← heq] at h2
    linarith
  · intro hmem
    have h1 := hdist _ hmem
    rw [dist_comm] at hdp
    linarith
  · rintro ⟨t, ht, heq⟩
    have h1 := hdist (segPt a b t) ⟨t, ht, rfl⟩
    have h2 := segPt_shift_dist_le a b wa wb hε.le ht
    rw [← heq] at h2
    have htri := dist_triangle p (p.1 + ε * wp.1, p.2 + ε * wp.2) (segPt a b t)
    rw [dist_comm p (p.1 + ε * wp.1, p.2 + ε * wp.2)] at htri
    linarith

lemma strict_cross_stable {a b c d wa wb wc wd : Pt} {c1 c2 : ℝ}
    (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1) (hsl : slope a b ≠ slope c d)
    (hwa : wa.2 = slope a b * wa.1 + c1) (hwb : wb.2 = slope a b * wb.1 + c1)
    (hwc : wc.2 = slope c d * wc.1 + c2) (hwd : wd.2 = slope c d * wd.1 + c2)
    (hopen : segClosed a b ∩ segClosed c d ⊆ segOpen a b ∩ segOpen c d) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
      let a' : Pt := (a.1 + ε * wa.1, a.2 + ε * wa.2)
      let b' : Pt := (b.1 + ε * wb.1, b.2 + ε * wb.2)
      let c' : Pt := (c.1 + ε * wc.1, c.2 + ε * wc.2)
      let d' : Pt := (d.1 + ε * wd.1, d.2 + ε * wd.2)
      (segClosed a b ∩ segClosed c' d' ⊆ segOpen a b ∩ segOpen c' d') ∧
      (segClosed a' b' ∩ segClosed c d ⊆ segOpen a' b' ∩ segOpen c d) ∧
      (segClosed a' b' ∩ segClosed c' d' ⊆ segOpen a' b' ∩ segOpen c' d') := by
  by_cases hne : (segClosed a b ∩ segClosed c d).Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    have hp0_open := hopen hp0
    have h1 := (segOpen_nonvert_iff hab).mp hp0_open.1
    have h2 := (segOpen_nonvert_iff hcd).mp hp0_open.2
    -- Positive margin from p0.1 to all 4 endpoints
    set m1 := min (p0.1 - min a.1 b.1) (max a.1 b.1 - p0.1)
    set m2 := min (p0.1 - min c.1 d.1) (max c.1 d.1 - p0.1)
    set margin := min m1 m2
    have hmargin : 0 < margin := by
      simp only [margin, m1, m2, lt_min_iff]
      exact ⟨⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩, ⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩⟩
    set K := (|c1| + |c2|) / |slope a b - slope c d| + max (max |wa.1| |wb.1|) (max |wc.1| |wd.1|) + 1
    have hKpos : 0 < K := by
      have : 0 ≤ (|c1| + |c2|) / |slope a b - slope c d| := by positivity
      have : 0 ≤ max (max |wa.1| |wb.1|) (max |wc.1| |wd.1|) :=
        le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
      linarith
    set dx1 := |b.1 - a.1| / (|wa.1| + |wb.1| + 1)
    set dx2 := |d.1 - c.1| / (|wc.1| + |wd.1| + 1)
    have hdx1 : 0 < dx1 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hab.symm)) (by positivity)
    have hdx2 : 0 < dx2 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hcd.symm)) (by positivity)
    refine ⟨min (margin / K) (min dx1 dx2), lt_min (div_pos hmargin hKpos) (lt_min hdx1 hdx2),
      fun ε hε hlt => ?_⟩
    have hlt_m : ε * K < margin :=
      (lt_div_iff₀ hKpos).mp (lt_of_lt_of_le hlt (min_le_left _ _))
    have hεx1 : |ε * wa.1| + |ε * wb.1| < |b.1 - a.1| := by
      have h' : ε * (|wa.1| + |wb.1| + 1) < |b.1 - a.1| :=
        (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _)))
      rw [abs_mul, abs_mul, abs_of_pos hε]
      linarith
    have hεx2 : |ε * wc.1| + |ε * wd.1| < |d.1 - c.1| := by
      have h' : ε * (|wc.1| + |wd.1| + 1) < |d.1 - c.1| :=
        (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_right _ _)))
      rw [abs_mul, abs_mul, abs_of_pos hε]
      linarith
    have hsh1 := shifted_seg_line_eq hab hwa hwb hεx1
    have hsh2 := shifted_seg_line_eq hcd hwc hwd hεx2
    -- Helper: if |p.1 - p0.1| ≤ ε * ((|c1| + |c2|) / |slope a b - slope c d|), then p.1 is in all 4 open x-intervals
    have hIoo : ∀ x : ℝ, |x - p0.1| ≤ ε * ((|c1| + |c2|) / |slope a b - slope c d|) →
        x ∈ Ioo (min a.1 b.1) (max a.1 b.1) ∧
        x ∈ Ioo (min c.1 d.1) (max c.1 d.1) ∧
        x ∈ Ioo (min (a.1 + ε * wa.1) (b.1 + ε * wb.1)) (max (a.1 + ε * wa.1) (b.1 + ε * wb.1)) ∧
        x ∈ Ioo (min (c.1 + ε * wc.1) (d.1 + ε * wd.1)) (max (c.1 + ε * wc.1) (d.1 + ε * wd.1)) := by
      intro x hx
      set W := max (max |wa.1| |wb.1|) (max |wc.1| |wd.1|)
      have hwa_le : |wa.1| ≤ W := le_trans (le_max_left _ _) (le_max_left _ _)
      have hwb_le : |wb.1| ≤ W := le_trans (le_max_right _ _) (le_max_left _ _)
      have hwc_le : |wc.1| ≤ W := le_trans (le_max_left _ _) (le_max_right _ _)
      have hwd_le : |wd.1| ≤ W := le_trans (le_max_right _ _) (le_max_right _ _)
      have hsum : |x - p0.1| + ε * W < margin := by
        have : ε * ((|c1| + |c2|) / |slope a b - slope c d|) + ε * W < ε * K := by
          simp only [K]; nlinarith
        linarith
      have hW0 : 0 ≤ ε * W := mul_nonneg hε.le (le_trans (abs_nonneg _) hwa_le)
      have hx_ab := abs_lt.mp (lt_of_le_of_lt (le_add_of_nonneg_right hW0) hsum)
      have hm1a : margin ≤ p0.1 - min a.1 b.1 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hm1b : margin ≤ max a.1 b.1 - p0.1 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hm2a : margin ≤ p0.1 - min c.1 d.1 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hm2b : margin ≤ max c.1 d.1 - p0.1 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hew : ∀ u : ℝ, |u| ≤ W → |ε * u| ≤ ε * W := fun u hu => by
        rw [abs_mul, abs_of_pos hε]; exact mul_le_mul_of_nonneg_left hu hε.le
      have hmin_ab : min (a.1 + ε * wa.1) (b.1 + ε * wb.1) ≤ min a.1 b.1 + ε * W := by
        have ha' : a.1 + ε * wa.1 ≤ a.1 + ε * W := by linarith [(abs_le.mp (hew wa.1 hwa_le)).2]
        have hb' : b.1 + ε * wb.1 ≤ b.1 + ε * W := by linarith [(abs_le.mp (hew wb.1 hwb_le)).2]
        exact le_min (le_trans (min_le_left _ _) ha') (le_trans (min_le_right _ _) hb') |>.trans_eq (by simp [min_add_add_right])
      have hmax_ab : max a.1 b.1 - ε * W ≤ max (a.1 + ε * wa.1) (b.1 + ε * wb.1) := by
        have ha' : a.1 - ε * W ≤ a.1 + ε * wa.1 := by linarith [(abs_le.mp (hew wa.1 hwa_le)).1]
        have hb' : b.1 - ε * W ≤ b.1 + ε * wb.1 := by linarith [(abs_le.mp (hew wb.1 hwb_le)).1]
        exact max_le (le_trans ha' (le_max_left _ _)) (le_trans hb' (le_max_right _ _)) |>.trans' (by simp [max_sub_sub_right])
      have hmin_cd : min (c.1 + ε * wc.1) (d.1 + ε * wd.1) ≤ min c.1 d.1 + ε * W := by
        have hc' : c.1 + ε * wc.1 ≤ c.1 + ε * W := by linarith [(abs_le.mp (hew wc.1 hwc_le)).2]
        have hd' : d.1 + ε * wd.1 ≤ d.1 + ε * W := by linarith [(abs_le.mp (hew wd.1 hwd_le)).2]
        exact le_min (le_trans (min_le_left _ _) hc') (le_trans (min_le_right _ _) hd') |>.trans_eq (by simp [min_add_add_right])
      have hmax_cd : max c.1 d.1 - ε * W ≤ max (c.1 + ε * wc.1) (d.1 + ε * wd.1) := by
        have hc' : c.1 - ε * W ≤ c.1 + ε * wc.1 := by linarith [(abs_le.mp (hew wc.1 hwc_le)).1]
        have hd' : d.1 - ε * W ≤ d.1 + ε * wd.1 := by linarith [(abs_le.mp (hew wd.1 hwd_le)).1]
        exact max_le (le_trans hc' (le_max_left _ _)) (le_trans hd' (le_max_right _ _)) |>.trans' (by simp [max_sub_sub_right])
      have hxp := abs_lt.mp (by linarith : |x - p0.1| < margin - ε * W)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
             ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hdiff_bound : ∀ (p : Pt) (k1 k2 : ℝ),
        p.2 - a.2 = slope a b * (p.1 - a.1) + ε * k1 →
        p.2 - c.2 = slope c d * (p.1 - c.1) + ε * k2 →
        |k1| ≤ |c1| → |k2| ≤ |c2| →
        |p.1 - p0.1| ≤ ε * ((|c1| + |c2|) / |slope a b - slope c d|) := by
      intro p k1 k2 hl1 hl2 hk1 hk2
      have hsub : (slope a b - slope c d) * (p.1 - p0.1) = ε * (k2 - k1) := by linarith [h1.2, h2.2]
      have hne_sl : |slope a b - slope c d| > 0 := abs_pos.mpr (sub_ne_zero.mpr hsl)
      rw [← mul_div_assoc, le_div_iff₀ hne_sl, mul_comm, ← abs_mul, hsub, abs_mul, abs_of_pos hε]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      calc |k2 - k1| ≤ |k2| + |k1| := abs_sub _ _
        _ ≤ |c2| + |c1| := add_le_add hk2 hk1
        _ = |c1| + |c2| := add_comm _ _
    refine ⟨?_, ?_, ?_⟩
    · rintro p ⟨hp1, hp2⟩
      have hl1 := ((segClosed_nonvert_iff hab).mp hp1).2
      have hl2 := hsh2.2.2.2 p hp2
      have hb := hdiff_bound p 0 c2 (by linarith) hl2 (by simp) le_rfl
      have hioo := hIoo p.1 hb
      exact ⟨(segOpen_nonvert_iff hab).mpr ⟨hioo.1, hl1⟩,
             (segOpen_nonvert_iff hsh2.1).mpr ⟨hioo.2.2.2, ((segClosed_nonvert_iff hsh2.1).mp hp2).2⟩⟩
    · rintro p ⟨hp1, hp2⟩
      have hl1 := hsh1.2.2.2 p hp1
      have hl2 := ((segClosed_nonvert_iff hcd).mp hp2).2
      have hb := hdiff_bound p c1 0 hl1 (by linarith) le_rfl (by simp)
      have hioo := hIoo p.1 hb
      exact ⟨(segOpen_nonvert_iff hsh1.1).mpr ⟨hioo.2.2.1, ((segClosed_nonvert_iff hsh1.1).mp hp1).2⟩,
             (segOpen_nonvert_iff hcd).mpr ⟨hioo.2.1, hl2⟩⟩
    · rintro p ⟨hp1, hp2⟩
      have hl1 := hsh1.2.2.2 p hp1
      have hl2 := hsh2.2.2.2 p hp2
      have hb := hdiff_bound p c1 c2 hl1 hl2 le_rfl le_rfl
      have hioo := hIoo p.1 hb
      exact ⟨(segOpen_nonvert_iff hsh1.1).mpr ⟨hioo.2.2.1, ((segClosed_nonvert_iff hsh1.1).mp hp1).2⟩,
             (segOpen_nonvert_iff hsh2.1).mpr ⟨hioo.2.2.2, ((segClosed_nonvert_iff hsh2.1).mp hp2).2⟩⟩
  · have hdisj : Disjoint (segClosed a b) (segClosed c d) :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
    obtain ⟨δ, hδ, h⟩ := shifted_disjoint_of_disjoint (wa := wa) (wb := wb) (wc := wc) (wd := wd) hdisj
    refine ⟨δ, hδ, fun ε hε hlt => ?_⟩
    obtain ⟨hd1, hd2, hd3⟩ := h ε hε hlt
    exact ⟨by rw [Set.disjoint_iff_inter_eq_empty.mp hd1]; exact empty_subset _,
           by rw [Set.disjoint_iff_inter_eq_empty.mp hd2]; exact empty_subset _,
           by rw [Set.disjoint_iff_inter_eq_empty.mp hd3]; exact empty_subset _⟩

lemma shared_vertex_rays {v b1 b2 wb1 wb2 : Pt} {s : ℝ}
    (hb1 : v.1 ≠ b1.1) (hb2 : v.1 ≠ b2.1)
    (hs : s = 1 ∨ s = -1)
    (hwb1 : wb1.2 = slope v b1 * wb1.1 + s)
    (hwb2 : wb2.2 = slope v b2 * wb2.1 + s)
    (hsl_same : (b1.1 - v.1) * (b2.1 - v.1) > 0 → slope v b1 ≠ slope v b2) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
      let v' : Pt := (v.1, v.2 + ε * s)
      let b1' : Pt := (b1.1 + ε * wb1.1, b1.2 + ε * wb1.2)
      let b2' : Pt := (b2.1 + ε * wb2.1, b2.2 + ε * wb2.2)
      ((b1.1 - v.1) * (b2.1 - v.1) < 0 →
        Disjoint (segClosed v b1) (segClosed v' b2') ∧
        Disjoint (segClosed v' b1') (segClosed v b2)) ∧
      ((b1.1 - v.1) * (b2.1 - v.1) > 0 →
        (Disjoint (segClosed v b1) (segClosed v' b2') ∧
          segClosed v' b1' ∩ segClosed v b2 ⊆ segOpen v' b1' ∩ segOpen v b2) ∨
        (Disjoint (segClosed v' b1') (segClosed v b2) ∧
          segClosed v b1 ∩ segClosed v' b2' ⊆ segOpen v b1 ∩ segOpen v' b2')) := by
  have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hwa : ((0, s) : Pt).2 = slope v b1 * ((0, s) : Pt).1 + s := by simp
  have hwc : ((0, s) : Pt).2 = slope v b2 * ((0, s) : Pt).1 + s := by simp
  set dx1 := |b1.1 - v.1| / (|wb1.1| + 1)
  set dx2 := |b2.1 - v.1| / (|wb2.1| + 1)
  have hdx1 : 0 < dx1 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hb1.symm)) (by positivity)
  have hdx2 : 0 < dx2 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hb2.symm)) (by positivity)
  by_cases hsame : (b1.1 - v.1) * (b2.1 - v.1) > 0
  · have hsl := hsl_same hsame
    have hsl_pos : 0 < |slope v b1 - slope v b2| := abs_pos.mpr (sub_ne_zero.mpr hsl)
    set dxm := min (|b1.1 - v.1| / (|wb1.1| + 1 / |slope v b1 - slope v b2| + 1))
                   (|b2.1 - v.1| / (|wb2.1| + 1 / |slope v b1 - slope v b2| + 1))
    have hdxm : 0 < dxm := lt_min
      (div_pos (abs_pos.mpr (sub_ne_zero.mpr hb1.symm)) (by positivity))
      (div_pos (abs_pos.mpr (sub_ne_zero.mpr hb2.symm)) (by positivity))
    refine ⟨min dxm (min dx1 dx2), lt_min hdxm (lt_min hdx1 hdx2), fun ε hε hlt => ?_⟩
    have hεx1 : |ε * 0| + |ε * wb1.1| < |b1.1 - v.1| := by
      have h' : ε * (|wb1.1| + 1) < |b1.1 - v.1| :=
        (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _)))
      rw [mul_zero, abs_zero, zero_add, abs_mul, abs_of_pos hε]; linarith
    have hεx2 : |ε * 0| + |ε * wb2.1| < |b2.1 - v.1| := by
      have h' : ε * (|wb2.1| + 1) < |b2.1 - v.1| :=
        (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_right _ _)))
      rw [mul_zero, abs_zero, zero_add, abs_mul, abs_of_pos hε]; linarith
    have hsh1 := shifted_seg_line_eq hb1 hwa hwb1 hεx1
    have hsh2 := shifted_seg_line_eq hb2 hwc hwb2 hεx2
    have hv' : (v.1 + ε * 0, v.2 + ε * s) = (v.1, v.2 + ε * s) := by simp
    rw [hv'] at hsh1 hsh2
    have hbound1 : ε * (1 / |slope v b1 - slope v b2|) + |ε * wb1.1| < |b1.1 - v.1| := by
      have h' : ε * (|wb1.1| + 1 / |slope v b1 - slope v b2| + 1) < |b1.1 - v.1| :=
        (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (min_le_left _ _)))
      rw [abs_mul, abs_of_pos hε]; linarith
    have hbound2 : ε * (1 / |slope v b1 - slope v b2|) + |ε * wb2.1| < |b2.1 - v.1| := by
      have h' : ε * (|wb2.1| + 1 / |slope v b1 - slope v b2| + 1) < |b2.1 - v.1| :=
        (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (min_le_right _ _)))
      rw [abs_mul, abs_of_pos hε]; linarith
    refine ⟨fun hneg => by linarith, fun _ => ?_⟩
    -- Determine which of the two pairs has x - v.1 with the SAME sign as b1.1 - v.1
    -- For (v, b1) ∩ (v', b2'): (slope v b1 - slope v b2) * (x - v.1) = ε * s
    -- For (v', b1') ∩ (v, b2): (slope v b1 - slope v b2) * (x - v.1) = -ε * s
    -- Since s ≠ 0, one has sign matching (b1.1 - v.1) and the other has OPPOSITE sign (hence disjoint)!
    have hcheck_open : ∀ (x : ℝ), x ≠ v.1 →
        |x - v.1| = ε * (1 / |slope v b1 - slope v b2|) →
        (x - v.1) * (b1.1 - v.1) > 0 →
        x ∈ Ioo (min v.1 b1.1) (max v.1 b1.1) ∧
        x ∈ Ioo (min v.1 b2.1) (max v.1 b2.1) ∧
        x ∈ Ioo (min v.1 (b1.1 + ε * wb1.1)) (max v.1 (b1.1 + ε * wb1.1)) ∧
        x ∈ Ioo (min v.1 (b2.1 + ε * wb2.1)) (max v.1 (b2.1 + ε * wb2.1)) := by
      intro x hxne hxabs hxsgn
      have hwb1_le : |ε * wb1.1| ≥ 0 := abs_nonneg _
      have hwb2_le : |ε * wb2.1| ≥ 0 := abs_nonneg _
      rcases lt_or_gt_of_ne hb1 with hlt1 | hgt1
      · have hlt2 : v.1 < b2.1 := by nlinarith
        have hxgt : v.1 < x := by nlinarith
        have hx1 : x - v.1 = |x - v.1| := (abs_of_pos (by linarith)).symm
        rw [abs_of_pos (by linarith : 0 < b1.1 - v.1)] at hbound1
        rw [abs_of_pos (by linarith : 0 < b2.1 - v.1)] at hbound2
        have hlt1' : v.1 < b1.1 + ε * wb1.1 := by linarith [(abs_lt.mp (by linarith : |ε * wb1.1| < b1.1 - v.1)).1]
        have hlt2' : v.1 < b2.1 + ε * wb2.1 := by linarith [(abs_lt.mp (by linarith : |ε * wb2.1| < b2.1 - v.1)).1]
        have h1e : b1.1 - |ε * wb1.1| ≤ b1.1 + ε * wb1.1 := by linarith [neg_abs_le (ε * wb1.1)]
        have h2e : b2.1 - |ε * wb2.1| ≤ b2.1 + ε * wb2.1 := by linarith [neg_abs_le (ε * wb2.1)]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [min_eq_left hlt1.le, max_eq_right hlt1.le]; exact ⟨hxgt, by linarith⟩
        · rw [min_eq_left hlt2.le, max_eq_right hlt2.le]; exact ⟨hxgt, by linarith⟩
        · rw [min_eq_left hlt1'.le, max_eq_right hlt1'.le]; exact ⟨hxgt, by linarith⟩
        · rw [min_eq_left hlt2'.le, max_eq_right hlt2'.le]; exact ⟨hxgt, by linarith⟩
      · have hgt2 : b2.1 < v.1 := by nlinarith
        have hxlt : x < v.1 := by nlinarith
        have hx1 : v.1 - x = |x - v.1| := by rw [abs_sub_comm, abs_of_pos (by linarith)]
        rw [abs_of_neg (by linarith : b1.1 - v.1 < 0)] at hbound1
        rw [abs_of_neg (by linarith : b2.1 - v.1 < 0)] at hbound2
        have hgt1' : b1.1 + ε * wb1.1 < v.1 := by linarith [(abs_lt.mp (by linarith : |ε * wb1.1| < v.1 - b1.1)).2]
        have hgt2' : b2.1 + ε * wb2.1 < v.1 := by linarith [(abs_lt.mp (by linarith : |ε * wb2.1| < v.1 - b2.1)).2]
        have h1e : b1.1 + ε * wb1.1 ≤ b1.1 + |ε * wb1.1| := by linarith [le_abs_self (ε * wb1.1)]
        have h2e : b2.1 + ε * wb2.1 ≤ b2.1 + |ε * wb2.1| := by linarith [le_abs_self (ε * wb2.1)]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [min_eq_right hgt1.le, max_eq_left hgt1.le]; exact ⟨by linarith, hxlt⟩
        · rw [min_eq_right hgt2.le, max_eq_left hgt2.le]; exact ⟨by linarith, hxlt⟩
        · rw [min_eq_right hgt1'.le, max_eq_left hgt1'.le]; exact ⟨by linarith, hxlt⟩
        · rw [min_eq_right hgt2'.le, max_eq_left hgt2'.le]; exact ⟨by linarith, hxlt⟩
    have hprod_ne : (slope v b1 - slope v b2) * (ε * s) * (b1.1 - v.1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hsl) (mul_ne_zero hε.ne' hsne)) (sub_ne_zero.mpr hb1.symm)
    rcases lt_or_gt_of_ne hprod_ne with hneg | hpos
    · -- (slope v b1 - slope v b2) * (ε * s) * (b1.1 - v.1) < 0 => (v, b1) and (v', b2') disjoint!
      left
      refine ⟨?_, ?_⟩
      · rw [Set.disjoint_left]
        intro p hp1 hp2
        have hl1 := ((segClosed_nonvert_iff hb1).mp hp1).2
        have hl2 := hsh2.2.2.2 p hp2
        have hrx1 := ((segClosed_nonvert_iff hb1).mp hp1).1
        have hpx : (slope v b1 - slope v b2) * (p.1 - v.1) = ε * s := by linarith
        have hge : 0 ≤ (p.1 - v.1) * (b1.1 - v.1) := by
          rcases lt_or_gt_of_ne hb1 with hlt1 | hgt1
          · rw [min_eq_left hlt1.le] at hrx1; nlinarith [hrx1.1]
          · rw [max_eq_left hgt1.le] at hrx1; nlinarith [hrx1.2]
        have hsq : 0 ≤ (slope v b1 - slope v b2) ^ 2 := sq_nonneg _
        have : (slope v b1 - slope v b2) * (ε * s) * (b1.1 - v.1) =
            (slope v b1 - slope v b2) ^ 2 * ((p.1 - v.1) * (b1.1 - v.1)) := by
          rw [← hpx]; ring
        nlinarith
      · rintro p ⟨hp1, hp2⟩
        have hl1 := hsh1.2.2.2 p hp1
        have hl2 := ((segClosed_nonvert_iff hb2).mp hp2).2
        have hpx : (slope v b1 - slope v b2) * (p.1 - v.1) = -(ε * s) := by linarith
        have hxne : p.1 ≠ v.1 := by
          intro h0; rw [h0, sub_self, mul_zero] at hpx
          exact mul_ne_zero hε.ne' hsne (by linarith)
        have hxabs : |p.1 - v.1| = ε * (1 / |slope v b1 - slope v b2|) := by
          have habs : |slope v b1 - slope v b2| * |p.1 - v.1| = ε := by
            rw [← abs_mul, hpx, abs_neg, abs_mul, abs_of_pos hε]
            have : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
            rw [this, mul_one]
          rw [mul_one_div, eq_div_iff hsl_pos.ne', mul_comm, habs]
        have hxsgn : (p.1 - v.1) * (b1.1 - v.1) > 0 := by
          have hmul : (slope v b1 - slope v b2) ^ 2 * ((p.1 - v.1) * (b1.1 - v.1)) =
              -((slope v b1 - slope v b2) * (ε * s) * (b1.1 - v.1)) := by
            calc (slope v b1 - slope v b2) ^ 2 * ((p.1 - v.1) * (b1.1 - v.1))
                = (slope v b1 - slope v b2) * ((slope v b1 - slope v b2) * (p.1 - v.1)) * (b1.1 - v.1) := by ring
              _ = (slope v b1 - slope v b2) * (-(ε * s)) * (b1.1 - v.1) := by rw [hpx]
              _ = -((slope v b1 - slope v b2) * (ε * s) * (b1.1 - v.1)) := by ring
          have hsq : 0 < (slope v b1 - slope v b2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hsl)
          nlinarith only [hmul, hsq, hneg]
        have hioo := hcheck_open p.1 hxne hxabs hxsgn
        exact ⟨(segOpen_nonvert_iff hsh1.1).mpr ⟨hioo.2.2.1, ((segClosed_nonvert_iff hsh1.1).mp hp1).2⟩,
               (segOpen_nonvert_iff hb2).mpr ⟨hioo.2.1, hl2⟩⟩
    · -- (slope v b1 - slope v b2) * (ε * s) * (b1.1 - v.1) > 0 => (v', b1') and (v, b2) disjoint!
      right
      refine ⟨?_, ?_⟩
      · rw [Set.disjoint_left]
        intro p hp1 hp2
        have hl1 := hsh1.2.2.2 p hp1
        have hl2 := ((segClosed_nonvert_iff hb2).mp hp2).2
        have hrx2 := ((segClosed_nonvert_iff hb2).mp hp2).1
        have hpx : (slope v b1 - slope v b2) * (p.1 - v.1) = -(ε * s) := by linarith only [hl1, hl2]
        have hge2 : 0 ≤ (p.1 - v.1) * (b2.1 - v.1) := by
          rcases lt_or_gt_of_ne hb2 with hlt2 | hgt2
          · rw [min_eq_left hlt2.le] at hrx2; nlinarith only [hlt2, hrx2.1]
          · rw [max_eq_left hgt2.le] at hrx2; nlinarith only [hgt2, hrx2.2]
        have hge : 0 ≤ (p.1 - v.1) * (b1.1 - v.1) := by
          rcases lt_or_gt_of_ne hb1 with hlt1 | hgt1
          · have hlt2 : v.1 < b2.1 := by nlinarith only [hlt1, hsame]
            nlinarith only [hge2, hlt1, hlt2]
          · have hgt2 : b2.1 < v.1 := by nlinarith only [hgt1, hsame]
            nlinarith only [hge2, hgt1, hgt2]
        have hsq : 0 ≤ (slope v b1 - slope v b2) ^ 2 := sq_nonneg _
        have hmul : -((slope v b1 - slope v b2) * (ε * s) * (b1.1 - v.1)) =
            (slope v b1 - slope v b2) ^ 2 * ((p.1 - v.1) * (b1.1 - v.1)) := by
          calc -((slope v b1 - slope v b2) * (ε * s) * (b1.1 - v.1))
              = (slope v b1 - slope v b2) * (-(ε * s)) * (b1.1 - v.1) := by ring
            _ = (slope v b1 - slope v b2) * ((slope v b1 - slope v b2) * (p.1 - v.1)) * (b1.1 - v.1) := by rw [← hpx]
            _ = (slope v b1 - slope v b2) ^ 2 * ((p.1 - v.1) * (b1.1 - v.1)) := by ring
        nlinarith only [hmul, hsq, hge, hpos]
      · rintro p ⟨hp1, hp2⟩
        have hl1 := ((segClosed_nonvert_iff hb1).mp hp1).2
        have hl2 := hsh2.2.2.2 p hp2
        have hpx : (slope v b1 - slope v b2) * (p.1 - v.1) = ε * s := by linarith only [hl1, hl2]
        have hxne : p.1 ≠ v.1 := by
          intro h0; rw [h0, sub_self, mul_zero] at hpx
          exact mul_ne_zero hε.ne' hsne (by linarith only [hpx])
        have hxabs : |p.1 - v.1| = ε * (1 / |slope v b1 - slope v b2|) := by
          have habs : |slope v b1 - slope v b2| * |p.1 - v.1| = ε := by
            rw [← abs_mul, hpx, abs_mul, abs_of_pos hε]
            have : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
            rw [this, mul_one]
          rw [mul_one_div, eq_div_iff hsl_pos.ne', mul_comm, habs]
        have hxsgn : (p.1 - v.1) * (b1.1 - v.1) > 0 := by
          have hmul : (slope v b1 - slope v b2) ^ 2 * ((p.1 - v.1) * (b1.1 - v.1)) =
              (slope v b1 - slope v b2) * (ε * s) * (b1.1 - v.1) := by
            calc (slope v b1 - slope v b2) ^ 2 * ((p.1 - v.1) * (b1.1 - v.1))
                = (slope v b1 - slope v b2) * ((slope v b1 - slope v b2) * (p.1 - v.1)) * (b1.1 - v.1) := by ring
              _ = (slope v b1 - slope v b2) * (ε * s) * (b1.1 - v.1) := by rw [hpx]
          have hsq : 0 < (slope v b1 - slope v b2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hsl)
          nlinarith only [hmul, hsq, hpos]
        have hioo := hcheck_open p.1 hxne hxabs hxsgn
        exact ⟨(segOpen_nonvert_iff hb1).mpr ⟨hioo.1, hl1⟩,
               (segOpen_nonvert_iff hsh2.1).mpr ⟨hioo.2.2.2, ((segClosed_nonvert_iff hsh2.1).mp hp2).2⟩⟩
  · -- Opposite sides of v: x-ranges meet only at x = v.1, where y differs by ε * s ≠ 0!
    refine ⟨min dx1 dx2, lt_min hdx1 hdx2, fun ε hε hlt => ?_⟩
    have hεx1 : |ε * 0| + |ε * wb1.1| < |b1.1 - v.1| := by
      have h' : ε * (|wb1.1| + 1) < |b1.1 - v.1| :=
        (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hlt (min_le_left _ _))
      rw [mul_zero, abs_zero, zero_add, abs_mul, abs_of_pos hε]; linarith
    have hεx2 : |ε * 0| + |ε * wb2.1| < |b2.1 - v.1| := by
      have h' : ε * (|wb2.1| + 1) < |b2.1 - v.1| :=
        (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hlt (min_le_right _ _))
      rw [mul_zero, abs_zero, zero_add, abs_mul, abs_of_pos hε]; linarith
    have hsh1 := shifted_seg_line_eq hb1 hwa hwb1 hεx1
    have hsh2 := shifted_seg_line_eq hb2 hwc hwb2 hεx2
    have hv' : (v.1 + ε * 0, v.2 + ε * s) = (v.1, v.2 + ε * s) := by simp
    rw [hv'] at hsh1 hsh2
    refine ⟨fun hneg => ?_, fun hpos => (hsame hpos).elim⟩
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro p hp1 hp2
      have hrx1 := ((segClosed_nonvert_iff hb1).mp hp1).1
      have hrx2 := ((segClosed_nonvert_iff hsh2.1).mp hp2).1
      have hpx : p.1 = v.1 := by
        rcases lt_or_gt_of_ne hb1 with hlt1 | hgt1
        · have hgt2 : b2.1 < v.1 := by nlinarith only [hlt1, hneg]
          have hs2 : sgnR (b2.1 + ε * wb2.1 - v.1) = -1 := hsh2.2.1.trans (by simp [sgnR, not_lt.mpr (by linarith only [hgt2] : b2.1 - v.1 ≤ 0)])
          have hgt2' : b2.1 + ε * wb2.1 < v.1 := by
            unfold sgnR at hs2; split_ifs at hs2 with h
            · linarith
            · exact lt_of_le_of_ne (by linarith) hsh2.1.symm
          rw [min_eq_left hlt1.le] at hrx1
          rw [max_eq_left hgt2'.le] at hrx2
          linarith [hrx1.1, hrx2.2]
        · have hlt2 : v.1 < b2.1 := by nlinarith only [hgt1, hneg]
          have hs2 : sgnR (b2.1 + ε * wb2.1 - v.1) = 1 := hsh2.2.1.trans (by simp [sgnR, (by linarith only [hlt2] : 0 < b2.1 - v.1)])
          have hlt2' : v.1 < b2.1 + ε * wb2.1 := by
            unfold sgnR at hs2; split_ifs at hs2 with h <;> linarith
          rw [max_eq_left hgt1.le] at hrx1
          rw [min_eq_left hlt2'.le] at hrx2
          linarith [hrx1.2, hrx2.1]
      have hl1 := ((segClosed_nonvert_iff hb1).mp hp1).2
      have hl2 := hsh2.2.2.2 p hp2
      rw [hpx, sub_self, mul_zero] at hl1 hl2
      exact mul_ne_zero hε.ne' hsne (by linarith)
    · rw [Set.disjoint_left]
      intro p hp1 hp2
      have hrx1 := ((segClosed_nonvert_iff hsh1.1).mp hp1).1
      have hrx2 := ((segClosed_nonvert_iff hb2).mp hp2).1
      have hpx : p.1 = v.1 := by
        rcases lt_or_gt_of_ne hb1 with hlt1 | hgt1
        · have hgt2 : b2.1 < v.1 := by nlinarith only [hlt1, hneg]
          have hs1 : sgnR (b1.1 + ε * wb1.1 - v.1) = 1 := hsh1.2.1.trans (by simp [sgnR, (by linarith only [hlt1] : 0 < b1.1 - v.1)])
          have hlt1' : v.1 < b1.1 + ε * wb1.1 := by
            unfold sgnR at hs1; split_ifs at hs1 with h <;> linarith
          rw [min_eq_left hlt1'.le] at hrx1
          rw [max_eq_left hgt2.le] at hrx2
          linarith [hrx1.1, hrx2.2]
        · have hlt2 : v.1 < b2.1 := by nlinarith only [hgt1, hneg]
          have hs1 : sgnR (b1.1 + ε * wb1.1 - v.1) = -1 := hsh1.2.1.trans (by simp [sgnR, not_lt.mpr (by linarith only [hgt1] : b1.1 - v.1 ≤ 0)])
          have hgt1' : b1.1 + ε * wb1.1 < v.1 := by
            unfold sgnR at hs1; split_ifs at hs1 with h
            · linarith
            · exact lt_of_le_of_ne (by linarith) hsh1.1.symm
          rw [max_eq_left hgt1'.le] at hrx1
          rw [min_eq_left hlt2.le] at hrx2
          linarith [hrx1.2, hrx2.1]
      have hl1 := hsh1.2.2.2 p hp1
      have hl2 := ((segClosed_nonvert_iff hb2).mp hp2).2
      rw [hpx, sub_self, mul_zero] at hl1 hl2
      exact mul_ne_zero hε.ne' hsne (by linarith)

lemma elbow_seg_incident {v b : Pt} {s σ ε η : ℝ}
    (hb : v.1 ≠ b.1) (hs : s = 1 ∨ s = -1) (hσ : σ = 1 ∨ σ = -1)
    (hε : 0 < ε) (hη : 0 < η)
    (hsteep : η * (|slope v b| + 1) < ε / 2) :
    let v1 : Pt := (v.1, v.2 + ε * σ)
    let mid : Pt := (v.1 + s * η, v.2 + ε * σ / 2)
    segClosed v mid ∩ segClosed v b = {v} ∧
    Disjoint (segClosed mid v1) (segClosed v b) := by
  intro v1 mid
  have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hvm_nv : v.1 ≠ mid.1 := by
    intro h; change v.1 = v.1 + s * η at h
    exact mul_ne_zero hsne hη.ne' (by linarith)
  have hmv_nv : mid.1 ≠ v1.1 := by
    intro h; change v.1 + s * η = v.1 at h
    exact mul_ne_zero hsne hη.ne' (by linarith)
  have hsl_ne : slope v mid ≠ slope v b := by
    intro heq
    have hm_abs : |slope v mid| = (ε / 2) / η := by
      unfold slope
      change |(v.2 + ε * σ / 2 - v.2) / (v.1 + s * η - v.1)| = _
      have h1 : v.2 + ε * σ / 2 - v.2 = (ε / 2) * σ := by ring
      have h2 : v.1 + s * η - v.1 = s * η := by ring
      rw [h1, h2, abs_div, abs_mul, abs_mul, hsabs, hσabs, mul_one, one_mul,
        abs_of_pos (by linarith : 0 < ε / 2), abs_of_pos hη]
    have hlt : |slope v b| < (ε / 2) / η := by
      rw [lt_div_iff₀ hη]; linarith
    rw [heq] at hm_abs
    linarith
  refine ⟨?_, ?_⟩
  · apply Set.Subset.antisymm
    · intro p hp
      have hsub := segClosed_inter_subsingleton hvm_nv hb hsl_ne
      exact hsub hp ⟨left_mem_segClosed v mid, left_mem_segClosed v b⟩
    · intro p hp
      rw [mem_singleton_iff.mp hp]
      exact ⟨left_mem_segClosed v mid, left_mem_segClosed v b⟩
  · rw [Set.disjoint_left]
    intro p hp1 hp2
    rcases hp1 with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hline := ((segClosed_nonvert_iff hb).mp hp2).2
    have hdx : |(segPt mid v1 t).1 - v.1| ≤ η := by
      simp only [segPt, mid, v1]
      have : (1 - t) * (v.1 + s * η) + t * v.1 - v.1 = (1 - t) * s * η := by ring
      rw [this, abs_mul, abs_mul, hsabs, mul_one, abs_of_nonneg (by linarith), abs_of_pos hη]
      nlinarith
    have hdy_ge : ε / 2 ≤ |(segPt mid v1 t).2 - v.2| := by
      simp only [segPt, mid, v1]
      have : (1 - t) * (v.2 + ε * σ / 2) + t * (v.2 + ε * σ) - v.2 = ((1 + t) * (ε / 2)) * σ := by ring
      rw [this, abs_mul, hσabs, mul_one, abs_of_nonneg (by nlinarith)]
      nlinarith
    have hdy_lt : |(segPt mid v1 t).2 - v.2| < ε / 2 := by
      rw [hline, abs_mul]
      calc |slope v b| * |(segPt mid v1 t).1 - v.1|
          ≤ |slope v b| * η := mul_le_mul_of_nonneg_left hdx (abs_nonneg _)
        _ < ε / 2 := by nlinarith
    linarith

/-! ### Section 4C: PolySimple <-> pairwise segments, ribbon_poly_props, and BalancedPLDrawing.step -/

lemma polySimple_iff_segs (pts : List Pt) :
    PolySimple pts ↔
      (∀ s ∈ toSegs pts, s.1 ≠ s.2) ∧
      (∀ (i j : ℕ) (hi : i < (toSegs pts).length) (hj : j < (toSegs pts).length),
        (i + 1 = j → segClosed ((toSegs pts)[i]'hi).1 ((toSegs pts)[i]'hi).2 ∩
                      segClosed ((toSegs pts)[j]'hj).1 ((toSegs pts)[j]'hj).2 ⊆
                      {((toSegs pts)[i]'hi).2}) ∧
        (i + 1 < j → Disjoint (segClosed ((toSegs pts)[i]'hi).1 ((toSegs pts)[i]'hi).2)
                              (segClosed ((toSegs pts)[j]'hj).1 ((toSegs pts)[j]'hj).2))) := by
  induction pts with
  | nil => simp [PolySimple, toSegs]
  | cons a tl ih =>
    cases tl with
    | nil => simp [PolySimple, toSegs]
    | cons b rest =>
      cases rest with
      | nil =>
        simp only [PolySimple, toSegs, List.mem_singleton, forall_eq, List.length_singleton]
        constructor
        · intro h
          refine ⟨h, fun i j hi hj => ⟨fun h1 => by omega, fun h2 => by omega⟩⟩
        · exact fun h => h.1
      | cons c ws =>
        have ih' := ih
        simp only [PolySimple]
        constructor
        · rintro ⟨hab, hinter, hrest⟩
          rw [ih'] at hrest
          refine ⟨?_, ?_⟩
          · intro s hs
            change s ∈ (a, b) :: toSegs (b :: c :: ws) at hs
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact hab
            · exact hrest.1 s hs'
          · intro i j hi hj
            cases i with
            | zero =>
              cases j with
              | zero => exact ⟨fun h => by omega, fun h => by omega⟩
              | succ k =>
                have hk : k < (toSegs (b :: c :: ws)).length := by
                  change Nat.succ k < ((a, b) :: toSegs (b :: c :: ws)).length at hj
                  simpa using hj
                refine ⟨fun h1 => ?_, fun h2 => ?_⟩
                · intro p hp
                  have hp_poly : p ∈ polySet (b :: c :: ws) := by
                    simp only [polySet, mem_iUnion]
                    exact ⟨(toSegs (b :: c :: ws))[k]'hk, List.getElem_mem hk, hp.2⟩
                  exact hinter ⟨hp.1, hp_poly⟩
                · rw [Set.disjoint_left]
                  intro p hp1 hp2
                  have hp_poly : p ∈ polySet (b :: c :: ws) := by
                    simp only [polySet, mem_iUnion]
                    exact ⟨(toSegs (b :: c :: ws))[k]'hk, List.getElem_mem hk, hp2⟩
                  have hpb : p = b := mem_singleton_iff.mp (hinter ⟨hp1, hp_poly⟩)
                  rw [hpb] at hp2
                  -- b ∈ segClosed (s_k) with k ≥ 1, while b ∈ segClosed (s_0) of (b :: c :: ws)!
                  have hkpos : 0 < k := by omega
                  have h0 : 0 < (toSegs (b :: c :: ws)).length := by simp [toSegs]
                  have hb0 : b ∈ segClosed ((toSegs (b :: c :: ws))[0]'h0).1 ((toSegs (b :: c :: ws))[0]'h0).2 := by
                    simp only [toSegs, List.getElem_cons_zero]
                    exact left_mem_segClosed b c
                  by_cases hk1 : k = 1
                  · subst hk1
                    have hsub := (hrest.2 0 1 h0 hk).1 rfl ⟨hb0, hp2⟩
                    simp only [toSegs, List.getElem_cons_zero] at hsub
                    exact hrest.1 (b, c) (by simp [toSegs]) (mem_singleton_iff.mp hsub)
                  · have hdisj := (hrest.2 0 k h0 hk).2 (by omega)
                    exact Set.disjoint_left.mp hdisj hb0 hp2
            | succ i' =>
              cases j with
              | zero => exact ⟨fun h => by omega, fun h => by omega⟩
              | succ j' =>
                have hi' : i' < (toSegs (b :: c :: ws)).length := by
                  change Nat.succ i' < ((a, b) :: toSegs (b :: c :: ws)).length at hi; simpa using hi
                have hj' : j' < (toSegs (b :: c :: ws)).length := by
                  change Nat.succ j' < ((a, b) :: toSegs (b :: c :: ws)).length at hj; simpa using hj
                have hrec := hrest.2 i' j' hi' hj'
                exact ⟨fun h1 => hrec.1 (by omega), fun h2 => hrec.2 (by omega)⟩
        · rintro ⟨hne, hpair⟩
          refine ⟨hne (a, b) (by simp [toSegs]), ?_, ?_⟩
          · rintro p ⟨hp1, hp2⟩
            simp only [polySet, mem_iUnion] at hp2
            rcases hp2 with ⟨s, hs, hps⟩
            rw [List.mem_iff_getElem] at hs
            rcases hs with ⟨k, hk, rfl⟩
            have h0 : 0 < (toSegs (a :: b :: c :: ws)).length := by simp [toSegs]
            have hk1 : k + 1 < (toSegs (a :: b :: c :: ws)).length := by
              change k + 1 < ((a, b) :: toSegs (b :: c :: ws)).length; simpa using hk
            cases k with
            | zero =>
              have hsub := (hpair 0 1 h0 hk1).1 rfl ⟨hp1, hps⟩
              simpa [toSegs] using hsub
            | succ m =>
              have hdisj := (hpair 0 (m + 2) h0 hk1).2 (by omega)
              exact (Set.disjoint_left.mp hdisj hp1 hps).elim
          · rw [ih']
            refine ⟨fun s hs => hne s (List.mem_cons_of_mem (a, b) hs), fun i j hi hj => ?_⟩
            have hi1 : i + 1 < (toSegs (a :: b :: c :: ws)).length := by
              change i + 1 < ((a, b) :: toSegs (b :: c :: ws)).length; simpa using hi
            have hj1 : j + 1 < (toSegs (a :: b :: c :: ws)).length := by
              change j + 1 < ((a, b) :: toSegs (b :: c :: ws)).length; simpa using hj
            have hrec := hpair (i + 1) (j + 1) hi1 hj1
            exact ⟨fun h1 => hrec.1 (by omega), fun h2 => hrec.2 (by omega)⟩

lemma polySimple_reverse (pts : List Pt) (h : PolySimple pts) : PolySimple pts.reverse := by
  rw [polySimple_iff_segs] at h ⊢
  rw [toSegs_reverse]
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
    exact (h.1 t (List.mem_reverse.mp ht)).symm
  · intro i j hi hj
    have hlen : ((toSegs pts).reverse.map Prod.swap).length = (toSegs pts).length := by simp
    set n := (toSegs pts).length
    have hi' : i < n := hlen ▸ hi
    have hj' : j < n := hlen ▸ hj
    have hget : ∀ (k : ℕ) (hk : k < ((toSegs pts).reverse.map Prod.swap).length),
        ((toSegs pts).reverse.map Prod.swap)[k]'hk =
          ((toSegs pts)[n - 1 - k]'(by omega)).swap := by
      intro k hk
      simp only [List.getElem_map, List.getElem_reverse]
      rfl
    rw [hget i hi, hget j hj]
    simp only [Prod.fst_swap, Prod.snd_swap, segClosed_symm]
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · have hsub := (h.2 (n - 1 - j) (n - 1 - i) (by omega) (by omega)).1 (by omega)
      -- Wait: ((toSegs pts)[n - 1 - j]).2 = ((toSegs pts)[n - 1 - i]).1!
      have hmid : ((toSegs pts)[n - 1 - j]'(by omega)).2 = ((toSegs pts)[n - 1 - i]'(by omega)).1 := by
        have hlen2 : 2 ≤ pts.length := by
          cases pts with
          | nil => simp [n, toSegs] at hi'
          | cons _ tl =>
            cases tl with
            | nil => simp [n, toSegs] at hi'
            | cons _ _ => simp
        have hn : n = pts.length - 1 := toSegs_length pts hlen2
        have hg1 := toSegs_get pts (n - 1 - j) (by omega)
        have hg2 := toSegs_get pts (n - 1 - i) (by omega)
        rw [hg1, hg2]
        have hidx : n - 1 - j + 1 = n - 1 - i := by omega
        simp [hidx]
      rw [Set.inter_comm]
      exact hsub.trans (by rw [hmid])
    · have hdisj := (h.2 (n - 1 - j) (n - 1 - i) (by omega) (by omega)).2 (by omega)
      exact hdisj.symm

lemma adjNonPar_iff_segs (pts : List Pt) (h : 2 ≤ pts.length) :
    AdjNonPar pts ↔
      ∀ (i : ℕ) (hi : i + 1 < (toSegs pts).length),
        slope ((toSegs pts)[i]'(by omega)).1 ((toSegs pts)[i]'(by omega)).2 ≠
        slope ((toSegs pts)[i + 1]'hi).1 ((toSegs pts)[i + 1]'hi).2 := by
  induction pts with
  | nil => simp at h
  | cons a tl ih =>
    cases tl with
    | nil => simp at h
    | cons b rest =>
      cases rest with
      | nil => simp [AdjNonPar, toSegs]
      | cons c ws =>
        have ih' := ih (by simp)
        simp only [AdjNonPar, ih']
        constructor
        · rintro ⟨h0, hrest⟩ i hi
          cases i with
          | zero => simpa [toSegs] using h0
          | succ j =>
            have hj : j + 1 < (toSegs (b :: c :: ws)).length := by
              change j + 2 < ((a, b) :: toSegs (b :: c :: ws)).length at hi
              simp only [List.length_cons] at hi
              omega
            exact hrest j hj
        · intro hall
          refine ⟨?_, fun j hj => ?_⟩
          · have h0 : 0 + 1 < (toSegs (a :: b :: c :: ws)).length := by simp [toSegs]
            simpa [toSegs] using hall 0 h0
          · have hj1 : (j + 1) + 1 < (toSegs (a :: b :: c :: ws)).length := by
              change j + 2 < ((a, b) :: toSegs (b :: c :: ws)).length
              simp only [List.length_cons]
              omega
            exact hall (j + 1) hj1

lemma ribbon_poly_props (pts : List Pt) (hlen : 2 ≤ pts.length)
    (hnv : ∀ s ∈ toSegs pts, s.1.1 ≠ s.2.1)
    (hnp : AdjNonPar pts) (hsimp : PolySimple pts)
    {side : ℝ} (hside : side = 1 ∨ side = -1) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
      let qts := ribbonPts pts side ε
      qts.length = pts.length ∧
      (∀ (i : ℕ) (hi : i < (toSegs pts).length),
        have hqi : i < (toSegs qts).length := by
          rw [toSegs_length qts (by rw [ribbonPts_length pts hlen side ε]; exact hlen),
              ribbonPts_length pts hlen side ε, ← toSegs_length pts hlen]
          exact hi
        let s := (toSegs pts)[i]'hi
        let q := (toSegs qts)[i]'hqi
        q.1.1 ≠ q.2.1 ∧ sgnR (q.2.1 - q.1.1) = sgnR (s.2.1 - s.1.1) ∧ slope q.1 q.2 = slope s.1 s.2) ∧
      AdjNonPar qts ∧
      PolySimple qts ∧
      (∀ s ∈ toSegs pts, ∀ q ∈ toSegs qts, Disjoint (segClosed s.1 s.2) (segClosed q.1 q.2)) := by
  have hside_ne : side ≠ 0 := by rcases hside with rfl | rfl <;> norm_num
  have hlen_s : (toSegs pts).length = pts.length - 1 := toSegs_length pts hlen
  have hlen_w : (ribbonVecs pts side).length = pts.length := ribbonVecs_length pts hlen side
  -- Condition 1: for each segment i, |ε * w_i.1| + |ε * w_{i+1}.1| < |p_{i+1}.1 - p_i.1|
  have hc1 : ∃ δ1 > 0, ∀ ε, 0 < ε → ε < δ1 →
      ∀ (i : Fin (toSegs pts).length),
        let p0 := pts[i.1]'(by omega)
        let p1 := pts[i.1 + 1]'(by omega)
        let w0 := (ribbonVecs pts side)[i.1]'(by omega)
        let w1 := (ribbonVecs pts side)[i.1 + 1]'(by omega)
        |ε * w0.1| + |ε * w1.1| < |p1.1 - p0.1| := by
    refine exists_pos_forall_of_Ioo _ fun i => ?_
    let p0 := pts[i.1]'(by omega)
    let p1 := pts[i.1 + 1]'(by omega)
    let w0 := (ribbonVecs pts side)[i.1]'(by omega)
    let w1 := (ribbonVecs pts side)[i.1 + 1]'(by omega)
    have hne : p0.1 ≠ p1.1 := by
      have hm : (p0, p1) ∈ toSegs pts := by
        rw [← toSegs_get pts i.1 (by omega)]
        exact List.getElem_mem i.2
      exact hnv (p0, p1) hm
    refine ⟨|p1.1 - p0.1| / (|w0.1| + |w1.1| + 1),
      div_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) (by positivity), fun ε hε hlt => ?_⟩
    dsimp only
    have h' : ε * (|w0.1| + |w1.1| + 1) < |p1.1 - p0.1| := (lt_div_iff₀ (by positivity)).mp hlt
    rw [abs_mul, abs_mul, abs_of_pos hε]
    linarith
  -- Condition 2: for each non-adjacent pair (i, j) with |i - j| ≥ 2, shifted segments stay disjoint
  have hsimp_s := (polySimple_iff_segs pts).mp hsimp
  have hc2 : ∃ δ2 > 0, ∀ ε, 0 < ε → ε < δ2 →
      ∀ (ij : Fin (toSegs pts).length × Fin (toSegs pts).length),
        ij.1.1 + 1 < ij.2.1 →
        let a := pts[ij.1.1]'(by omega)
        let b := pts[ij.1.1 + 1]'(by omega)
        let c := pts[ij.2.1]'(by omega)
        let d := pts[ij.2.1 + 1]'(by omega)
        let wa := (ribbonVecs pts side)[ij.1.1]'(by omega)
        let wb := (ribbonVecs pts side)[ij.1.1 + 1]'(by omega)
        let wc := (ribbonVecs pts side)[ij.2.1]'(by omega)
        let wd := (ribbonVecs pts side)[ij.2.1 + 1]'(by omega)
        Disjoint (segClosed a b) (segClosed (c.1 + ε * wc.1, c.2 + ε * wc.2) (d.1 + ε * wd.1, d.2 + ε * wd.2)) ∧
        Disjoint (segClosed (a.1 + ε * wa.1, a.2 + ε * wa.2) (b.1 + ε * wb.1, b.2 + ε * wb.2)) (segClosed c d) ∧
        Disjoint (segClosed (a.1 + ε * wa.1, a.2 + ε * wa.2) (b.1 + ε * wb.1, b.2 + ε * wb.2))
                 (segClosed (c.1 + ε * wc.1, c.2 + ε * wc.2) (d.1 + ε * wd.1, d.2 + ε * wd.2)) := by
    refine exists_pos_forall_of_Ioo _ fun ij => ?_
    by_cases hlt : ij.1.1 + 1 < ij.2.1
    · have hdisj := (hsimp_s.2 ij.1.1 ij.2.1 ij.1.2 ij.2.2).2 hlt
      rw [toSegs_get pts ij.1.1 (by omega), toSegs_get pts ij.2.1 (by omega)] at hdisj
      obtain ⟨δ, hδ, h⟩ := shifted_disjoint_of_disjoint
        (wa := (ribbonVecs pts side)[ij.1.1]'(by omega))
        (wb := (ribbonVecs pts side)[ij.1.1 + 1]'(by omega))
        (wc := (ribbonVecs pts side)[ij.2.1]'(by omega))
        (wd := (ribbonVecs pts side)[ij.2.1 + 1]'(by omega)) hdisj
      exact ⟨δ, hδ, fun ε hε hεlt _ => h ε hε hεlt⟩
    · exact ⟨1, zero_lt_one, fun _ _ _ h => (hlt h).elim⟩
  obtain ⟨δ1, hδ1, h1⟩ := hc1
  obtain ⟨δ2, hδ2, h2⟩ := hc2
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun ε hε hlt => ?_⟩
  have hlt1 : ε < δ1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt2 : ε < δ2 := lt_of_lt_of_le hlt (min_le_right _ _)
  set qts := ribbonPts pts side ε
  have hqlen : qts.length = pts.length := ribbonPts_length pts hlen side ε
  have hqslen : (toSegs qts).length = (toSegs pts).length := by
    rw [toSegs_length qts (by omega), hqlen, hlen_s]
  have hqget : ∀ (k : ℕ) (hk : k < pts.length),
      qts[k]'(by omega) =
        ((pts[k]'hk).1 + ε * ((ribbonVecs pts side)[k]'(by omega)).1,
         (pts[k]'hk).2 + ε * ((ribbonVecs pts side)[k]'(by omega)).2) := by
    intro k hk
    simp [qts, ribbonPts]
  have hseg_prop : ∀ (i : ℕ) (hi : i < (toSegs pts).length),
      let s := (toSegs pts)[i]'hi
      let q := (toSegs qts)[i]'(by omega)
      q.1.1 ≠ q.2.1 ∧ sgnR (q.2.1 - q.1.1) = sgnR (s.2.1 - s.1.1) ∧ slope q.1 q.2 = slope s.1 s.2 := by
    intro i hi
    have hsg := toSegs_get pts i (by omega)
    have hqg := toSegs_get qts i (by omega)
    have hlines := ribbonVecs_seg_lines pts hlen hnp side i (by omega)
    have hnv_i : (pts[i]'(by omega)).1 ≠ (pts[i + 1]'(by omega)).1 := by
      have hm : (pts[i]'(by omega), pts[i + 1]'(by omega)) ∈ toSegs pts := by
        rw [← hsg]; exact List.getElem_mem hi
      exact hnv _ hm
    have hsh := shifted_seg_line_eq hnv_i hlines.1 hlines.2 (h1 ε hε hlt1 ⟨i, hi⟩)
    rw [hsg, hqg, hqget i (by omega), hqget (i + 1) (by omega)]
    exact ⟨hsh.1, hsh.2.1, hsh.2.2.1⟩
  have hnp_q : AdjNonPar qts := by
    rw [adjNonPar_iff_segs qts (by omega)]
    intro i hi
    have hnp_s := (adjNonPar_iff_segs pts hlen).mp hnp i (by omega)
    rw [(hseg_prop i (by omega)).2.2, (hseg_prop (i + 1) (by omega)).2.2]
    exact hnp_s
  have hsimp_q : PolySimple qts := by
    rw [polySimple_iff_segs]
    refine ⟨?_, ?_⟩
    · intro q hq
      rw [List.mem_iff_getElem] at hq
      rcases hq with ⟨i, hi, rfl⟩
      have hnvq := (hseg_prop i (by omega)).1
      intro heq; exact hnvq (congrArg Prod.fst heq)
    · intro i j hi hj
      refine ⟨fun h1eq => ?_, fun h2lt => ?_⟩
      · have hnv1 := (hseg_prop i (by omega)).1
        have hnv2 := (hseg_prop j (by omega)).1
        have hnp_s := (adjNonPar_iff_segs pts hlen).mp hnp i (by omega)
        have hsl_q : slope ((toSegs qts)[i]'hi).1 ((toSegs qts)[i]'hi).2 ≠
            slope ((toSegs qts)[j]'hj).1 ((toSegs qts)[j]'hj).2 := by
          subst h1eq
          rw [(hseg_prop i (by omega)).2.2, (hseg_prop (i + 1) (by omega)).2.2]
          exact hnp_s
        have hsub := segClosed_inter_subsingleton hnv1 hnv2 hsl_q
        intro p hp
        have hmid : ((toSegs qts)[i]'hi).2 = ((toSegs qts)[j]'hj).1 := by
          rw [toSegs_get qts i (by omega), toSegs_get qts j (by omega)]
          simp [h1eq]
        have hmem_mid : ((toSegs qts)[i]'hi).2 ∈
            segClosed ((toSegs qts)[i]'hi).1 ((toSegs qts)[i]'hi).2 ∩
            segClosed ((toSegs qts)[j]'hj).1 ((toSegs qts)[j]'hj).2 :=
          ⟨right_mem_segClosed _ _, hmid ▸ left_mem_segClosed _ _⟩
        exact hsub hp hmem_mid
      · have hd := (h2 ε hε hlt2 (⟨i, by omega⟩, ⟨j, by omega⟩) h2lt).2.2
        rw [toSegs_get qts i (by omega), toSegs_get qts j (by omega),
            hqget i (by omega), hqget (i + 1) (by omega), hqget j (by omega), hqget (j + 1) (by omega)]
        exact hd
  -- Helper: at bend i+1, ribbonVecs[i+1] = bendShift pts[i] pts[i+1] pts[i+2] side
  have hvec_bend : ∀ (k : ℕ) (hk : k + 2 < pts.length),
      (ribbonVecs pts side)[k + 1]'(by omega) =
        bendShift (pts[k]'(by omega)) (pts[k + 1]'(by omega)) (pts[k + 2]'hk) side := by
    have hmid_b : ∀ (a b : Pt) (rest : List Pt) (j : ℕ) (hj : j < rest.length),
        (ribbonVecsMid a b rest side)[j]'(by rw [ribbonVecsMid_length]; omega) =
          bendShift ((a :: b :: rest)[j]'(by simp; omega))
                    ((a :: b :: rest)[j + 1]'(by simp; omega))
                    ((a :: b :: rest)[j + 2]'(by simp; omega)) side := by
      intro a b rest
      induction rest generalizing a b with
      | nil => intro j hj; simp at hj
      | cons c ws ih =>
        intro j hj
        cases j with
        | zero => simp [ribbonVecsMid]
        | succ m =>
          simp only [ribbonVecsMid, List.getElem_cons_succ]
          exact ih b c m (by simpa using hj)
    intro k hk
    cases pts with
    | nil => simp at hk
    | cons a tl =>
      cases tl with
      | nil => simp at hk
      | cons b rest =>
        simp only [ribbonVecs, List.getElem_cons_succ]
        exact hmid_b a b rest k (by simpa using hk)
  have hdisj_all : ∀ s ∈ toSegs pts, ∀ q ∈ toSegs qts,
      Disjoint (segClosed s.1 s.2) (segClosed q.1 q.2) := by
    intro s hs q hq
    rw [List.mem_iff_getElem] at hs hq
    rcases hs with ⟨i, hi, rfl⟩
    rcases hq with ⟨j, hj, rfl⟩
    have hj' : j < (toSegs pts).length := by omega
    by_cases heq : i = j
    · subst heq
      rw [toSegs_get pts i (by omega), toSegs_get qts i (by omega),
          hqget i (by omega), hqget (i + 1) (by omega)]
      have hlines := ribbonVecs_seg_lines pts hlen hnp side i (by omega)
      have hnv_i : (pts[i]'(by omega)).1 ≠ (pts[i + 1]'(by omega)).1 :=
        hnv _ (toSegs_get pts i (by omega) ▸ List.getElem_mem hi)
      have hcne : side * sgnR ((pts[i + 1]'(by omega)).1 - (pts[i]'(by omega)).1) ≠ 0 := by
        refine mul_ne_zero hside_ne ?_; unfold sgnR; split_ifs <;> norm_num
      exact shifted_seg_disjoint_self hnv_i hcne hε hlines.1 hlines.2 (h1 ε hε hlt1 ⟨i, hi⟩)
    · by_cases hlt_ij : i + 1 < j
      · have hd := (h2 ε hε hlt2 (⟨i, hi⟩, ⟨j, hj'⟩) hlt_ij).1
        rw [toSegs_get pts i (by omega), toSegs_get qts j (by omega),
            hqget j (by omega), hqget (j + 1) (by omega)]
        exact hd
      · by_cases hlt_ji : j + 1 < i
        · have hd := (h2 ε hε hlt2 (⟨j, hj'⟩, ⟨i, hi⟩) hlt_ji).2.1
          rw [toSegs_get pts i (by omega), toSegs_get qts j (by omega),
              hqget j (by omega), hqget (j + 1) (by omega)]
          exact hd.symm
        · -- Adjacent indices: either i = j + 1 or j = i + 1!
          by_cases hji1 : j + 1 = i
          · subst hji1
            rw [toSegs_get pts (j + 1) (by omega), toSegs_get qts j (by omega),
                hqget j (by omega), hqget (j + 1) (by omega)]
            have hnv1 : (pts[j]'(by omega)).1 ≠ (pts[j + 1]'(by omega)).1 :=
              hnv _ (toSegs_get pts j (by omega) ▸ List.getElem_mem hj')
            have hnv2 : (pts[j + 1]'(by omega)).1 ≠ (pts[j + 2]'(by omega)).1 :=
              hnv _ (toSegs_get pts (j + 1) (by omega) ▸ List.getElem_mem hi)
            have hsl : slope (pts[j]'(by omega)) (pts[j + 1]'(by omega)) ≠
                slope (pts[j + 1]'(by omega)) (pts[j + 2]'(by omega)) := by
              have := (adjNonPar_iff_segs pts hlen).mp hnp j (by omega)
              rw [toSegs_get pts j (by omega), toSegs_get pts (j + 1) (by omega)] at this
              exact this
            have hlines := ribbonVecs_seg_lines pts hlen hnp side j (by omega)
            have hvb := hvec_bend j (by omega)
            have hεx := h1 ε hε hlt1 ⟨j, hj'⟩
            rw [hvb] at hεx ⊢
            exact (bend_adj_shifted_disjoint hnv1 hnv2 hsl hside hε hlines.1 hεx).symm
          · have hij1 : i + 1 = j := by omega
            subst hij1
            rw [toSegs_get pts i (by omega), toSegs_get qts (i + 1) (by omega),
                hqget (i + 1) (by omega), hqget (i + 2) (by omega)]
            -- Apply bend_adj_shifted_disjoint to reversed triple (pts[i+2], pts[i+1], pts[i]) with -side!
            have hnv1 : (pts[i]'(by omega)).1 ≠ (pts[i + 1]'(by omega)).1 :=
              hnv _ (toSegs_get pts i (by omega) ▸ List.getElem_mem hi)
            have hnv2 : (pts[i + 1]'(by omega)).1 ≠ (pts[i + 2]'(by omega)).1 :=
              hnv _ (toSegs_get pts (i + 1) (by omega) ▸ List.getElem_mem hj')
            have hsl : slope (pts[i]'(by omega)) (pts[i + 1]'(by omega)) ≠
                slope (pts[i + 1]'(by omega)) (pts[i + 2]'(by omega)) := by
              have := (adjNonPar_iff_segs pts hlen).mp hnp i (by omega)
              rw [toSegs_get pts i (by omega), toSegs_get pts (i + 1) (by omega)] at this
              exact this
            have hlines := ribbonVecs_seg_lines pts hlen hnp side (i + 1) (by omega)
            have hvb := hvec_bend i (by omega)
            have hside' : -side = 1 ∨ -side = -1 := by rcases hside with rfl | rfl <;> simp
            have hsl' : slope (pts[i + 2]'(by omega)) (pts[i + 1]'(by omega)) ≠
                slope (pts[i + 1]'(by omega)) (pts[i]'(by omega)) := by
              rw [slope_symm (pts[i + 1]'(by omega)) (pts[i + 2]'(by omega)),
                  slope_symm (pts[i]'(by omega)) (pts[i + 1]'(by omega))]
              exact hsl.symm
            have hsgn_flip : -side * sgnR ((pts[i + 1]'(by omega)).1 - (pts[i + 2]'(by omega)).1) =
                side * sgnR ((pts[i + 2]'(by omega)).1 - (pts[i + 1]'(by omega)).1) := by
              have : (pts[i + 1]'(by omega)).1 - (pts[i + 2]'(by omega)).1 =
                  -((pts[i + 2]'(by omega)).1 - (pts[i + 1]'(by omega)).1) := by ring
              rw [this, sgnR_neg (sub_ne_zero.mpr hnv2.symm)]; ring
            have hwa' : ((ribbonVecs pts side)[i + 2]'(by omega)).2 =
                slope (pts[i + 2]'(by omega)) (pts[i + 1]'(by omega)) *
                  ((ribbonVecs pts side)[i + 2]'(by omega)).1 +
                (-side) * sgnR ((pts[i + 1]'(by omega)).1 - (pts[i + 2]'(by omega)).1) := by
              rw [slope_symm (pts[i + 1]'(by omega)) (pts[i + 2]'(by omega)), hsgn_flip]
              exact hlines.2
            have hεx' : |ε * ((ribbonVecs pts side)[i + 2]'(by omega)).1| +
                |ε * (bendShift (pts[i + 2]'(by omega)) (pts[i + 1]'(by omega)) (pts[i]'(by omega)) (-side)).1| <
                |(pts[i + 1]'(by omega)).1 - (pts[i + 2]'(by omega)).1| := by
              rw [bendShift_symm hnv1 hnv2, ← hvb, add_comm, abs_sub_comm]
              exact h1 ε hε hlt1 ⟨i + 1, hj'⟩
            have hd := bend_adj_shifted_disjoint hnv2.symm hnv1.symm hsl' hside' hε hwa' hεx'
            rw [bendShift_symm hnv1 hnv2, ← hvb] at hd
            have hd1 : Disjoint (segClosed (pts[i]'(by omega)) (pts[i + 1]'(by omega)))
                (segClosed ((pts[i + 1]'(by omega)).1 + ε * ((ribbonVecs pts side)[i + 1]'(by omega)).1,
                            (pts[i + 1]'(by omega)).2 + ε * ((ribbonVecs pts side)[i + 1]'(by omega)).2)
                           ((pts[i + 2]'(by omega)).1 + ε * ((ribbonVecs pts side)[i + 2]'(by omega)).1,
                            (pts[i + 2]'(by omega)).2 + ε * ((ribbonVecs pts side)[i + 2]'(by omega)).2)) := by
              rw [← segClosed_symm (pts[i]'(by omega)),
                  ← segClosed_symm ((pts[i + 1]'(by omega)).1 + ε * ((ribbonVecs pts side)[i + 1]'(by omega)).1,
                                    (pts[i + 1]'(by omega)).2 + ε * ((ribbonVecs pts side)[i + 1]'(by omega)).2)]
              exact hd.symm
            exact hd1
  exact ⟨hqlen, hseg_prop, hnp_q, hsimp_q, hdisj_all⟩

/-! ### Section 4D: Degree counting and `BalancedPLDrawing.step` -/

lemma firstPt_mem_toSegs {d : ℕ} (D : BalancedPLDrawing d) {u v : Fin d → Bool}
    (hadj : (hypercube d).Adj u v) :
    (D.pos u, firstPt D.pos D.poly u v) ∈ toSegs (D.poly u v) := by
  have hlen := D.poly_len u v hadj
  have hhead := D.poly_head u v hadj
  cases h : D.poly u v with
  | nil => simp [h] at hlen
  | cons a tl =>
    cases tl with
    | nil => simp [h] at hlen
    | cons b rest =>
      have hau : a = D.pos u := by simpa [h] using hhead
      subst hau
      simp [firstPt, h, toSegs]

lemma firstPt_ne_x {d : ℕ} (D : BalancedPLDrawing d) {u v : Fin d → Bool}
    (hadj : (hypercube d).Adj u v) :
    (D.pos u).1 ≠ (firstPt D.pos D.poly u v).1 :=
  D.nonvert u v hadj _ (firstPt_mem_toSegs D hadj)

lemma leftDeg_add_rightDeg {d : ℕ} (D : BalancedPLDrawing d) (u : Fin d → Bool) :
    leftDeg D.pos D.poly u + rightDeg D.pos D.poly u = d := by
  classical
  unfold leftDeg rightDeg
  rw [← Finset.card_union_of_disjoint]
  · convert hypercube_deg u using 2
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hadj
      rcases lt_or_gt_of_ne (firstPt_ne_x D hadj) with hlt | hgt
      · right; exact ⟨hadj, hlt⟩
      · left; exact ⟨hadj, hgt⟩
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    linarith

lemma balanced_choose_sum {d : ℕ} (D : BalancedPLDrawing d) (u : Fin d → Bool) :
    (leftDeg D.pos D.poly u).choose 2 + (rightDeg D.pos D.poly u).choose 2 = fStep d := by
  have hsum := leftDeg_add_rightDeg D u
  unfold fStep
  rcases D.balanced u with hL | hR
  · have hR' : rightDeg D.pos D.poly u = (d + 1) / 2 := by omega
    rw [hL, hR']
  · have hL' : leftDeg D.pos D.poly u = (d + 1) / 2 := by omega
    rw [hL', hR, add_comm]

lemma card_offDiag_pairs {α : Type} [DecidableEq α] (S : Finset α) :
    ((S ×ˢ S).filter fun p => p.1 ≠ p.2).card = 2 * S.card.choose 2 := by
  have h1 : ((S ×ˢ S).filter fun p => p.1 ≠ p.2) = S.offDiag := by
    ext ⟨a, b⟩; simp [Finset.mem_offDiag, and_assoc]
  rw [h1, Finset.offDiag_card]
  have h2 := two_mul_choose_two S.card
  cases hc : S.card with
  | zero => simp
  | succ k =>
    rw [hc] at h2
    simp only [Nat.add_sub_cancel] at h2
    have : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
      have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      omega
    omega

noncomputable def sameSidePairs {d : ℕ} (D : BalancedPLDrawing d) (u : Fin d → Bool) :
    Finset ((Fin d → Bool) × (Fin d → Bool)) := by
  classical
  exact Finset.univ.filter fun p =>
    (hypercube d).Adj u p.1 ∧ (hypercube d).Adj u p.2 ∧ p.1 ≠ p.2 ∧
    ((firstPt D.pos D.poly u p.1).1 - (D.pos u).1) * ((firstPt D.pos D.poly u p.2).1 - (D.pos u).1) > 0

lemma card_sameSidePairs {d : ℕ} (D : BalancedPLDrawing d) (u : Fin d → Bool) :
    (sameSidePairs D u).card = 2 * fStep d := by
  classical
  let L := Finset.univ.filter fun v => (hypercube d).Adj u v ∧ (firstPt D.pos D.poly u v).1 < (D.pos u).1
  let R := Finset.univ.filter fun v => (hypercube d).Adj u v ∧ (D.pos u).1 < (firstPt D.pos D.poly u v).1
  have hpart : sameSidePairs D u =
      ((L ×ˢ L).filter fun p => p.1 ≠ p.2) ∪ ((R ×ˢ R).filter fun p => p.1 ≠ p.2) := by
    ext ⟨v1, v2⟩
    simp only [sameSidePairs, L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha1, ha2, hne, hpos⟩
      rcases lt_or_gt_of_ne (firstPt_ne_x D ha1) with h1 | h1
      · right
        have h2 : (D.pos u).1 < (firstPt D.pos D.poly u v2).1 := by nlinarith
        exact ⟨⟨⟨ha1, h1⟩, ⟨ha2, h2⟩⟩, hne⟩
      · left
        have h2 : (firstPt D.pos D.poly u v2).1 < (D.pos u).1 := by nlinarith
        exact ⟨⟨⟨ha1, h1⟩, ⟨ha2, h2⟩⟩, hne⟩
    · rintro (⟨⟨⟨ha1, h1⟩, ⟨ha2, h2⟩⟩, hne⟩ | ⟨⟨⟨ha1, h1⟩, ⟨ha2, h2⟩⟩, hne⟩)
      · exact ⟨ha1, ha2, hne, by nlinarith⟩
      · exact ⟨ha1, ha2, hne, by nlinarith⟩
  have hdisj : Disjoint ((L ×ˢ L).filter fun p => p.1 ≠ p.2) ((R ×ˢ R).filter fun p => p.1 ≠ p.2) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [L, R, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp1 hp2
    linarith
  rw [hpart, Finset.card_union_of_disjoint hdisj, card_offDiag_pairs, card_offDiag_pairs]
  have hL : L.card = leftDeg D.pos D.poly u := by simp [L, leftDeg]
  have hR : R.card = rightDeg D.pos D.poly u := by simp [R, rightDeg]
  have hsum := balanced_choose_sum D u
  rw [hL, hR]
  omega

/-! ### Construction of `D'` in `BalancedPLDrawing.step` -/

def tailV {d : ℕ} (x : Fin (d + 1) → Bool) : Fin d → Bool :=
  fun i => x i.succ

def mkV {d : ℕ} (b : Bool) (u : Fin d → Bool) : Fin (d + 1) → Bool :=
  Fin.cases b u

lemma mkV_zero {d : ℕ} (b : Bool) (u : Fin d → Bool) : mkV b u 0 = b := rfl

lemma tailV_mkV {d : ℕ} (b : Bool) (u : Fin d → Bool) : tailV (mkV b u) = u := by
  funext i; rfl

lemma mkV_eta {d : ℕ} (x : Fin (d + 1) → Bool) : mkV (x 0) (tailV x) = x := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

noncomputable def edgeSide {d : ℕ} (D : BalancedPLDrawing d) (u v : Fin d → Bool) : ℝ :=
  sgnB (D.sigma u) * sgnR ((firstPt D.pos D.poly u v).1 - (D.pos u).1)

lemma edgeSide_pm {d : ℕ} (D : BalancedPLDrawing d) (u v : Fin d → Bool) :
    edgeSide D u v = 1 ∨ edgeSide D u v = -1 := by
  unfold edgeSide sgnB sgnR
  split_ifs <;> norm_num

lemma edgeSide_symm {d : ℕ} (D : BalancedPLDrawing d) {u v : Fin d → Bool}
    (hadj : (hypercube d).Adj u v) :
    edgeSide D v u = -edgeSide D u v := by
  have hcomp := D.sigma_compat u v hadj
  have hsq1 : sgnB (D.sigma u) * sgnB (D.sigma u) = 1 := sgnB_sq _
  have hsq2 : sgnR ((firstPt D.pos D.poly v u).1 - (D.pos v).1) *
      sgnR ((firstPt D.pos D.poly v u).1 - (D.pos v).1) = 1 := by
    unfold sgnR; split_ifs <;> norm_num
  unfold edgeSide
  calc sgnB (D.sigma v) * sgnR ((firstPt D.pos D.poly v u).1 - (D.pos v).1)
      = (sgnB (D.sigma u) * sgnB (D.sigma u)) *
        (sgnB (D.sigma v) * sgnR ((firstPt D.pos D.poly v u).1 - (D.pos v).1)) := by rw [hsq1, one_mul]
    _ = sgnB (D.sigma u) * ((sgnB (D.sigma u) * sgnB (D.sigma v)) *
        sgnR ((firstPt D.pos D.poly v u).1 - (D.pos v).1)) := by ring
    _ = sgnB (D.sigma u) * (-(sgnR ((firstPt D.pos D.poly u v).1 - (D.pos u).1) *
        sgnR ((firstPt D.pos D.poly v u).1 - (D.pos v).1)) *
        sgnR ((firstPt D.pos D.poly v u).1 - (D.pos v).1)) := by
          have : sgnB (D.sigma u) * sgnB (D.sigma v) =
              -(sgnR ((firstPt D.pos D.poly u v).1 - (D.pos u).1) *
                sgnR ((firstPt D.pos D.poly v u).1 - (D.pos v).1)) := by linarith
          rw [this]
    _ = -(sgnB (D.sigma u) * sgnR ((firstPt D.pos D.poly u v).1 - (D.pos u).1) *
        (sgnR ((firstPt D.pos D.poly v u).1 - (D.pos v).1) *
         sgnR ((firstPt D.pos D.poly v u).1 - (D.pos v).1))) := by ring
    _ = -(sgnB (D.sigma u) * sgnR ((firstPt D.pos D.poly u v).1 - (D.pos u).1)) := by rw [hsq2, mul_one]

noncomputable def elbowSide {d : ℕ} (D : BalancedPLDrawing d) (u : Fin d → Bool) : ℝ :=
  if leftDeg D.pos D.poly u ≤ rightDeg D.pos D.poly u then -1 else 1

lemma elbowSide_pm {d : ℕ} (D : BalancedPLDrawing d) (u : Fin d → Bool) :
    elbowSide D u = 1 ∨ elbowSide D u = -1 := by
  unfold elbowSide; split_ifs <;> simp

noncomputable def stepPos {d : ℕ} (D : BalancedPLDrawing d) (ε : ℝ) (x : Fin (d + 1) → Bool) : Pt :=
  let u := tailV x
  if x 0 then ((D.pos u).1, (D.pos u).2 + ε * sgnB (D.sigma u)) else D.pos u

def stepSigma {d : ℕ} (D : BalancedPLDrawing d) (x : Fin (d + 1) → Bool) : Bool :=
  if x 0 then !(D.sigma (tailV x)) else D.sigma (tailV x)

noncomputable def stepMid {d : ℕ} (D : BalancedPLDrawing d) (ε η : ℝ) (u : Fin d → Bool) : Pt :=
  ((D.pos u).1 + elbowSide D u * η, (D.pos u).2 + ε * sgnB (D.sigma u) / 2)

noncomputable def stepPoly {d : ℕ} (D : BalancedPLDrawing d) (ε η : ℝ)
    (x y : Fin (d + 1) → Bool) : List Pt :=
  if x 0 = y 0 then
    if x 0 then ribbonPts (D.poly (tailV x) (tailV y)) (edgeSide D (tailV x) (tailV y)) ε
    else D.poly (tailV x) (tailV y)
  else
    if x 0 then [stepPos D ε x, stepMid D ε η (tailV x), stepPos D ε y]
    else [stepPos D ε x, stepMid D ε η (tailV x), stepPos D ε y]

lemma stepPoly_symm {d : ℕ} (D : BalancedPLDrawing d) (ε η : ℝ)
    {x y : Fin (d + 1) → Bool} (hadj : (hypercube (d + 1)).Adj x y) :
    stepPoly D ε η y x = (stepPoly D ε η x y).reverse := by
  rw [hypercube_adj_succ_iff] at hadj
  rcases hadj with ⟨h0, hadj'⟩ | ⟨h0, htail⟩
  · change (hypercube d).Adj (tailV x) (tailV y) at hadj'
    unfold stepPoly
    rw [if_pos h0.symm, if_pos h0, ← h0]
    by_cases hx : x 0 = true
    · rw [if_pos hx, if_pos hx, D.poly_symm (tailV x) (tailV y) hadj',
          edgeSide_symm D hadj']
      exact ribbonPts_reverse (D.poly (tailV x) (tailV y)) (D.poly_len _ _ hadj')
        (D.nonvert _ _ hadj') (edgeSide D (tailV x) (tailV y)) ε
    · rw [if_neg hx, if_neg hx]
      exact D.poly_symm (tailV x) (tailV y) hadj'
  · unfold stepPoly
    have h0' : y 0 ≠ x 0 := h0.symm
    rw [if_neg h0', if_neg h0]
    have hmid : stepMid D ε η (tailV y) = stepMid D ε η (tailV x) := congrArg _ htail.symm
    cases hx : x 0 <;> cases hy : y 0 <;> simp [hmid]

lemma stepPoly_head {d : ℕ} (D : BalancedPLDrawing d) (ε η : ℝ)
    {x y : Fin (d + 1) → Bool} (hadj : (hypercube (d + 1)).Adj x y) :
    (stepPoly D ε η x y).head? = some (stepPos D ε x) := by
  rw [hypercube_adj_succ_iff] at hadj
  rcases hadj with ⟨h0, hadj'⟩ | ⟨h0, _⟩
  · change (hypercube d).Adj (tailV x) (tailV y) at hadj'
    unfold stepPoly
    rw [if_pos h0]
    by_cases hx : x 0 = true
    · rw [if_pos hx]
      have hlen := D.poly_len (tailV x) (tailV y) hadj'
      have hhead := D.poly_head (tailV x) (tailV y) hadj'
      cases hp : D.poly (tailV x) (tailV y) with
      | nil => simp [hp] at hlen
      | cons a tl =>
        cases tl with
        | nil => simp [hp] at hlen
        | cons b rest =>
          have hau : a = D.pos (tailV x) := by simpa [hp] using hhead
          have hfp : firstPt D.pos D.poly (tailV x) (tailV y) = b := by simp [firstPt, hp]
          rw [ribbonPts_head]
          dsimp only [stepPos]
          rw [if_pos hx]
          simp only [Option.some.injEq]
          rw [hau, edgeSide, hfp]
          refine Prod.ext rfl ?_
          have hsq : sgnR (b.1 - (D.pos (tailV x)).1) * sgnR (b.1 - (D.pos (tailV x)).1) = 1 := by
            unfold sgnR; split_ifs <;> norm_num
          calc (D.pos (tailV x)).2 + ε * (sgnB (D.sigma (tailV x)) *
                  sgnR (b.1 - (D.pos (tailV x)).1) * sgnR (b.1 - (D.pos (tailV x)).1))
              = (D.pos (tailV x)).2 + ε * (sgnB (D.sigma (tailV x)) *
                  (sgnR (b.1 - (D.pos (tailV x)).1) * sgnR (b.1 - (D.pos (tailV x)).1))) := by ring
            _ = (D.pos (tailV x)).2 + ε * sgnB (D.sigma (tailV x)) := by rw [hsq, mul_one]
    · rw [if_neg hx]
      have hx' : x 0 = false := Bool.eq_false_iff.mpr hx
      simp only [stepPos, hx', Bool.false_eq_true, ↓reduceIte]
      exact D.poly_head _ _ hadj'
  · unfold stepPoly
    rw [if_neg h0]
    cases hx : x 0 <;> simp

lemma stepPoly_last {d : ℕ} (D : BalancedPLDrawing d) (ε η : ℝ)
    {x y : Fin (d + 1) → Bool} (hadj : (hypercube (d + 1)).Adj x y) :
    (stepPoly D ε η x y).getLast? = some (stepPos D ε y) := by
  rw [← List.head?_reverse, ← stepPoly_symm D ε η hadj]
  exact stepPoly_head D ε η hadj.symm

lemma stepPoly_len {d : ℕ} (D : BalancedPLDrawing d) (ε η : ℝ)
    {x y : Fin (d + 1) → Bool} (hadj : (hypercube (d + 1)).Adj x y) :
    2 ≤ (stepPoly D ε η x y).length := by
  rw [hypercube_adj_succ_iff] at hadj
  rcases hadj with ⟨h0, hadj'⟩ | ⟨h0, _⟩
  · change (hypercube d).Adj (tailV x) (tailV y) at hadj'
    unfold stepPoly
    rw [if_pos h0]
    split_ifs
    · rw [ribbonPts_length _ (D.poly_len _ _ hadj')]; exact D.poly_len _ _ hadj'
    · exact D.poly_len _ _ hadj'
  · unfold stepPoly
    rw [if_neg h0]
    split_ifs <;> simp

/-! ### Helper: bounding non-incident segment distance to a vertex for elbows -/

lemma segPt_elbow_dist_le {v : Pt} {s σ ε η : ℝ}
    (hs : s = 1 ∨ s = -1) (hσ : σ = 1 ∨ σ = -1) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hηε : η ≤ ε) :
    let v1 : Pt := (v.1, v.2 + ε * σ)
    let mid : Pt := (v.1 + s * η, v.2 + ε * σ / 2)
    ∀ p ∈ segClosed v mid ∪ segClosed mid v1, dist p v ≤ ε := by
  intro v1 mid p hp
  have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rcases hp with ⟨t, ⟨ht0, ht1⟩, rfl⟩ | ⟨t, ⟨ht0, ht1⟩, rfl⟩
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le ?_ ?_
    · simp only [segPt, mid]
      have : (1 - t) * v.1 + t * (v.1 + s * η) - v.1 = t * s * η := by ring
      rw [this, abs_mul, abs_mul, hsabs, mul_one, abs_of_nonneg ht0, abs_of_nonneg hη]
      nlinarith
    · simp only [segPt, mid]
      have : (1 - t) * v.2 + t * (v.2 + ε * σ / 2) - v.2 = (t * (ε / 2)) * σ := by ring
      rw [this, abs_mul, hσabs, mul_one, abs_of_nonneg (by nlinarith)]
      nlinarith
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le ?_ ?_
    · simp only [segPt, mid, v1]
      have : (1 - t) * (v.1 + s * η) + t * v.1 - v.1 = (1 - t) * s * η := by ring
      rw [this, abs_mul, abs_mul, hsabs, mul_one, abs_of_nonneg (by linarith), abs_of_nonneg hη]
      nlinarith
    · simp only [segPt, mid, v1]
      have : (1 - t) * (v.2 + ε * σ / 2) + t * (v.2 + ε * σ) - v.2 = ((1 + t) * (ε / 2)) * σ := by ring
      rw [this, abs_mul, hσabs, mul_one, abs_of_nonneg (by nlinarith)]
      nlinarith

lemma segClosed_notMem_pt_elbow_disjoint {v a b wa wb : Pt} {s σ : ℝ}
    (hs : s = 1 ∨ s = -1) (hσ : σ = 1 ∨ σ = -1) (hv : v ∉ segClosed a b) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → ∀ η, 0 < η → η ≤ ε →
      let v1 : Pt := (v.1, v.2 + ε * σ)
      let mid : Pt := (v.1 + s * η, v.2 + ε * σ / 2)
      let a' : Pt := (a.1 + ε * wa.1, a.2 + ε * wa.2)
      let b' : Pt := (b.1 + ε * wb.1, b.2 + ε * wb.2)
      Disjoint (segClosed v mid ∪ segClosed mid v1) (segClosed a b) ∧
      Disjoint (segClosed v mid ∪ segClosed mid v1) (segClosed a' b') := by
  obtain ⟨d0, hd0, hdist⟩ := pt_notMem_segClosed_dist_pos hv
  set M := max (max |wa.1| |wa.2|) (max |wb.1| |wb.2|)
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨d0 / (M + 2), by positivity, fun ε hε hlt η hη hηε => ?_⟩
  have hεM : ε * (M + 2) < d0 := (lt_div_iff₀ (by linarith)).mp hlt
  have hε1 : ε < d0 := by nlinarith
  have hεM1 : ε + ε * M < d0 := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro p hp1 hp2
    have h1 := segPt_elbow_dist_le hs hσ hε.le hη.le hηε p hp1
    have h2 := hdist p hp2
    rw [dist_comm] at h1
    linarith
  · rw [Set.disjoint_left]
    rintro p hp1 ⟨t, ht, hpeq⟩
    have h1 := segPt_elbow_dist_le hs hσ hε.le hη.le hηε p hp1
    have h2 := hdist (segPt a b t) ⟨t, ht, rfl⟩
    have h3 := segPt_shift_dist_le a b wa wb hε.le ht
    rw [← hpeq] at h3
    have htri := dist_triangle v p (segPt a b t)
    rw [dist_comm v p] at htri
    linarith

/-! ### Choosing `(ε, η)` and assembling `BalancedPLDrawing.step` -/

lemma toSegs_ribbonPts_get (pts : List Pt) (hlen : 2 ≤ pts.length) (side ε : ℝ)
    (i : ℕ) (hi : i < (toSegs pts).length) :
    let hlen_s : (toSegs pts).length = pts.length - 1 := toSegs_length pts hlen
    let hlen_w : (ribbonVecs pts side).length = pts.length := ribbonVecs_length pts hlen side
    let hqi : i < (toSegs (ribbonPts pts side ε)).length := by
      rw [toSegs_length _ (by rw [ribbonPts_length pts hlen]; exact hlen), ribbonPts_length pts hlen, ← hlen_s]
      exact hi
    (toSegs (ribbonPts pts side ε))[i]'hqi =
      (((pts[i]'(by omega)).1 + ε * ((ribbonVecs pts side)[i]'(by omega)).1,
        (pts[i]'(by omega)).2 + ε * ((ribbonVecs pts side)[i]'(by omega)).2),
       ((pts[i + 1]'(by omega)).1 + ε * ((ribbonVecs pts side)[i + 1]'(by omega)).1,
        (pts[i + 1]'(by omega)).2 + ε * ((ribbonVecs pts side)[i + 1]'(by omega)).2)) := by
  dsimp only
  have hlen_s := toSegs_length pts hlen
  have hlen_r := ribbonPts_length pts hlen side ε
  rw [toSegs_get (ribbonPts pts side ε) i (by omega)]
  simp [ribbonPts]

lemma segClosed_notMem_vert_shift {a b : Pt} {s ε : ℝ}
    (hab : a.1 ≠ b.1) (hs : s ≠ 0) (hε : ε ≠ 0) :
    (a.1, a.2 + ε * s) ∉ segClosed a b := by
  intro hmem
  have hline := ((segClosed_nonvert_iff hab).mp hmem).2
  simp only [sub_self, mul_zero] at hline
  exact mul_ne_zero hε hs (by linarith)

lemma segClosed_mem_endpoint_iff_zero {pts : List Pt} {i : ℕ}
    (hlen : 2 ≤ pts.length) (hsimp : PolySimple pts)
    (hi : i < (toSegs pts).length) (hpos : 0 < i) :
    pts[0]'(by omega) ∉ segClosed ((toSegs pts)[i]'hi).1 ((toSegs pts)[i]'hi).2 := by
  have hs := (polySimple_iff_segs pts).mp hsimp
  have hlen_s := toSegs_length pts hlen
  have h0 : 0 < (toSegs pts).length := by omega
  have hp0 : pts[0]'(by omega) ∈ segClosed ((toSegs pts)[0]'h0).1 ((toSegs pts)[0]'h0).2 := by
    rw [toSegs_get pts 0 (by omega)]
    exact left_mem_segClosed _ _
  intro hmem
  by_cases hi1 : i = 1
  · subst hi1
    have hsub := (hs.2 0 1 h0 hi).1 rfl ⟨hp0, hmem⟩
    rw [toSegs_get pts 0 (by omega)] at hsub
    have hne := hs.1 ((toSegs pts)[0]'h0) (List.getElem_mem h0)
    rw [toSegs_get pts 0 (by omega)] at hne
    exact hne (mem_singleton_iff.mp hsub)
  · have hdisj := (hs.2 0 i h0 hi).2 (by omega)
    exact Set.disjoint_left.mp hdisj hp0 hmem

lemma poly_seg_contains_endpoint_only_at_ends {d : ℕ} (D : BalancedPLDrawing d)
    {u v : Fin d → Bool} (hadj : (hypercube d).Adj u v)
    (i : ℕ) (hi : i < (toSegs (D.poly u v)).length) :
    (D.pos u ∈ segClosed ((toSegs (D.poly u v))[i]'hi).1 ((toSegs (D.poly u v))[i]'hi).2 → i = 0) ∧
    (D.pos v ∈ segClosed ((toSegs (D.poly u v))[i]'hi).1 ((toSegs (D.poly u v))[i]'hi).2 →
      i + 1 = (toSegs (D.poly u v)).length) := by
  have hlen := D.poly_len u v hadj
  have hlen_s := toSegs_length _ hlen
  have hhead := D.poly_head u v hadj
  have h0_eq : (D.poly u v)[0]'(by omega) = D.pos u := by
    rw [← Option.some_inj, ← List.getElem?_eq_getElem (by omega), ← List.head?_eq_getElem?]
    exact hhead
  constructor
  · intro hmem
    by_contra hne
    have hnot := segClosed_mem_endpoint_iff_zero hlen (D.simple u v hadj) hi (by omega)
    rw [h0_eq] at hnot
    exact hnot hmem
  · intro hmem
    -- Use reverse (D.poly v u = (D.poly u v).reverse)
    have hrev := D.poly_symm u v hadj
    have hlen' := D.poly_len v u hadj.symm
    have hhead' := D.poly_head v u hadj.symm
    have h0_eq' : (D.poly v u)[0]'(by omega) = D.pos v := by
      rw [← Option.some_inj, ← List.getElem?_eq_getElem (by omega), ← List.head?_eq_getElem?]
      exact hhead'
    set n := (toSegs (D.poly u v)).length
    set j := n - 1 - i
    have hts_rev : (toSegs (D.poly v u)).length = n := by
      rw [hrev, toSegs_reverse]; simp [n]
    have hj : j < (toSegs (D.poly v u)).length := by omega
    have hget_j : ((toSegs (D.poly v u))[j]'hj) = ((toSegs (D.poly u v))[i]'hi).swap := by
      have : (toSegs (D.poly v u))[j]'hj =
          ((toSegs (D.poly u v)).reverse.map Prod.swap)[j]'(by rw [← toSegs_reverse, ← hrev]; exact hj) := by
        simp [hrev, toSegs_reverse]
      rw [this]
      simp only [List.getElem_map, List.getElem_reverse]
      have hidx : (toSegs (D.poly u v)).length - 1 - j = i := by omega
      congr 1
      simp only [hidx]
    by_contra hne
    have hjpos : 0 < j := by omega
    have hnot := segClosed_mem_endpoint_iff_zero hlen' (D.simple v u hadj.symm) hj hjpos
    rw [h0_eq', hget_j, Prod.fst_swap, Prod.snd_swap, segClosed_symm] at hnot
    exact hnot hmem

structure StepParams {d : ℕ} (D : BalancedPLDrawing d) (ε η : ℝ) : Prop where
  hε : 0 < ε
  hη : 0 < η
  hηε : η < ε
  hvert_sep : ∀ u v : Fin d → Bool, u ≠ v → 4 * ε < dist (D.pos u) (D.pos v)
  hrib : ∀ u v : Fin d → Bool, (hadj : (hypercube d).Adj u v) →
    let pts := D.poly u v
    let qts := ribbonPts pts (edgeSide D u v) ε
    qts.length = pts.length ∧
    (∀ (i : ℕ) (hi : i < (toSegs pts).length),
      have hqi : i < (toSegs qts).length := by
        rw [toSegs_length qts (by rw [ribbonPts_length pts (D.poly_len u v hadj)]; exact D.poly_len u v hadj),
            ribbonPts_length pts (D.poly_len u v hadj), ← toSegs_length pts (D.poly_len u v hadj)]
        exact hi
      let s := (toSegs pts)[i]'hi
      let q := (toSegs qts)[i]'hqi
      q.1.1 ≠ q.2.1 ∧ sgnR (q.2.1 - q.1.1) = sgnR (s.2.1 - s.1.1) ∧ slope q.1 q.2 = slope s.1 s.2) ∧
    AdjNonPar qts ∧
    PolySimple qts ∧
    (∀ s ∈ toSegs pts, ∀ q ∈ toSegs qts, Disjoint (segClosed s.1 s.2) (segClosed q.1 q.2))
  hpt_clear : ∀ (u v w : Fin d → Bool) (hadj : (hypercube d).Adj u v)
    (i : ℕ) (hi : i < (toSegs (D.poly u v)).length),
    let s := (toSegs (D.poly u v))[i]'hi
    D.pos w ∉ segClosed s.1 s.2 →
    have hqi : i < (toSegs (ribbonPts (D.poly u v) (edgeSide D u v) ε)).length := by
      rw [toSegs_length _ (by rw [ribbonPts_length _ (D.poly_len u v hadj)]; exact D.poly_len u v hadj),
          ribbonPts_length _ (D.poly_len u v hadj), ← toSegs_length _ (D.poly_len u v hadj)]
      exact hi
    let q := (toSegs (ribbonPts (D.poly u v) (edgeSide D u v) ε))[i]'hqi
    let w1 := stepPos D ε (mkV true w)
    let mid := stepMid D ε η w
    D.pos w ∉ segClosed q.1 q.2 ∧
    w1 ∉ segClosed s.1 s.2 ∧
    w1 ∉ segClosed q.1 q.2 ∧
    Disjoint (segClosed (D.pos w) mid ∪ segClosed mid w1) (segClosed s.1 s.2) ∧
    Disjoint (segClosed (D.pos w) mid ∪ segClosed mid w1) (segClosed q.1 q.2)
  hsteep : ∀ u v : Fin d → Bool, (hypercube d).Adj u v →
    η * (|slope (D.pos u) (firstPt D.pos D.poly u v)| + 1) < ε / 2
  hpair : ∀ (u1 v1 u2 v2 : Fin d → Bool)
    (h1 : (hypercube d).Adj u1 v1) (h2 : (hypercube d).Adj u2 v2),
    s(u1, v1) ≠ s(u2, v2) →
    ∀ (i1 : ℕ) (hi1 : i1 < (toSegs (D.poly u1 v1)).length)
      (i2 : ℕ) (hi2 : i2 < (toSegs (D.poly u2 v2)).length),
    have hqi1 : i1 < (toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε)).length := by
      rw [toSegs_length _ (by rw [ribbonPts_length _ (D.poly_len u1 v1 h1)]; exact D.poly_len u1 v1 h1),
          ribbonPts_length _ (D.poly_len u1 v1 h1), ← toSegs_length _ (D.poly_len u1 v1 h1)]
      exact hi1
    have hqi2 : i2 < (toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε)).length := by
      rw [toSegs_length _ (by rw [ribbonPts_length _ (D.poly_len u2 v2 h2)]; exact D.poly_len u2 v2 h2),
          ribbonPts_length _ (D.poly_len u2 v2 h2), ← toSegs_length _ (D.poly_len u2 v2 h2)]
      exact hi2
    let s1 := (toSegs (D.poly u1 v1))[i1]'hi1
    let s2 := (toSegs (D.poly u2 v2))[i2]'hi2
    let q1 := (toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε))[i1]'hqi1
    let q2 := (toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε))[i2]'hqi2
    (Disjoint (segClosed s1.1 s1.2) (segClosed s2.1 s2.2) →
      Disjoint (segClosed s1.1 s1.2) (segClosed q2.1 q2.2) ∧
      Disjoint (segClosed q1.1 q1.2) (segClosed s2.1 s2.2) ∧
      Disjoint (segClosed q1.1 q1.2) (segClosed q2.1 q2.2)) ∧
    (slope s1.1 s1.2 ≠ slope s2.1 s2.2 ∧
     segClosed s1.1 s1.2 ∩ segClosed s2.1 s2.2 ⊆ segOpen s1.1 s1.2 ∩ segOpen s2.1 s2.2 →
      (segClosed s1.1 s1.2 ∩ segClosed q2.1 q2.2 ⊆ segOpen s1.1 s1.2 ∩ segOpen q2.1 q2.2) ∧
      (segClosed q1.1 q1.2 ∩ segClosed s2.1 s2.2 ⊆ segOpen q1.1 q1.2 ∩ segOpen s2.1 s2.2) ∧
      (segClosed q1.1 q1.2 ∩ segClosed q2.1 q2.2 ⊆ segOpen q1.1 q1.2 ∩ segOpen q2.1 q2.2)) ∧
    (∀ w : Fin d → Bool, (w = u1 ∨ w = v1) → (w = u2 ∨ w = v2) →
      segClosed s1.1 s1.2 ∩ segClosed s2.1 s2.2 = {D.pos w} →
      let v1' := if w = u1 then v1 else u1
      let v2' := if w = u2 then v2 else u2
      (((firstPt D.pos D.poly w v1').1 - (D.pos w).1) * ((firstPt D.pos D.poly w v2').1 - (D.pos w).1) < 0 →
        Disjoint (segClosed s1.1 s1.2) (segClosed q2.1 q2.2) ∧
        Disjoint (segClosed q1.1 q1.2) (segClosed s2.1 s2.2)) ∧
      (((firstPt D.pos D.poly w v1').1 - (D.pos w).1) * ((firstPt D.pos D.poly w v2').1 - (D.pos w).1) > 0 →
        (Disjoint (segClosed s1.1 s1.2) (segClosed q2.1 q2.2) ∧
          segClosed q1.1 q1.2 ∩ segClosed s2.1 s2.2 ⊆ segOpen q1.1 q1.2 ∩ segOpen s2.1 s2.2) ∨
        (Disjoint (segClosed q1.1 q1.2) (segClosed s2.1 s2.2) ∧
          segClosed s1.1 s1.2 ∩ segClosed q2.1 q2.2 ⊆ segOpen s1.1 s1.2 ∩ segOpen q2.1 q2.2)))

lemma ribbonVecs_get_zero (pts : List Pt) (hlen : 2 ≤ pts.length) (side : ℝ) :
    (ribbonVecs pts side)[0]'(by rw [ribbonVecs_length pts hlen]; omega) =
      ((0 : ℝ), side * sgnR ((pts[1]'(by omega)).1 - (pts[0]'(by omega)).1)) := by
  cases pts with
  | nil => simp at hlen
  | cons a tl =>
    cases tl with
    | nil => simp at hlen
    | cons b rest => simp [ribbonVecs]

lemma ribbon_first_seg_eq {d : ℕ} (D : BalancedPLDrawing d) {u v : Fin d → Bool}
    (hadj : (hypercube d).Adj u v) (ε : ℝ) :
    have hlen := D.poly_len u v hadj
    have hlen_s := toSegs_length _ hlen
    have h0 : 0 < (toSegs (D.poly u v)).length := by omega
    have hq0 : 0 < (toSegs (ribbonPts (D.poly u v) (edgeSide D u v) ε)).length := by
      rw [toSegs_length _ (by rw [ribbonPts_length _ hlen]; exact hlen), ribbonPts_length _ hlen]; omega
    let wb := (ribbonVecs (D.poly u v) (edgeSide D u v))[1]'(by rw [ribbonVecs_length _ hlen]; omega)
    (toSegs (D.poly u v))[0]'h0 = (D.pos u, firstPt D.pos D.poly u v) ∧
    (toSegs (ribbonPts (D.poly u v) (edgeSide D u v) ε))[0]'hq0 =
      (((D.pos u).1, (D.pos u).2 + ε * sgnB (D.sigma u)),
       ((firstPt D.pos D.poly u v).1 + ε * wb.1, (firstPt D.pos D.poly u v).2 + ε * wb.2)) ∧
    wb.2 = slope (D.pos u) (firstPt D.pos D.poly u v) * wb.1 + sgnB (D.sigma u) := by
  intro hlen hlen_s h0 hq0 wb
  have hhead := D.poly_head u v hadj
  have hp0 : (D.poly u v)[0]'(by omega) = D.pos u := by
    rw [← Option.some_inj, ← List.getElem?_eq_getElem (by omega), ← List.head?_eq_getElem?]
    exact hhead
  have hp1 : (D.poly u v)[1]'(by omega) = firstPt D.pos D.poly u v := by
    unfold firstPt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  have hsgn_mul : edgeSide D u v * sgnR ((firstPt D.pos D.poly u v).1 - (D.pos u).1) =
      sgnB (D.sigma u) := by
    unfold edgeSide
    have hsq : sgnR ((firstPt D.pos D.poly u v).1 - (D.pos u).1) *
        sgnR ((firstPt D.pos D.poly u v).1 - (D.pos u).1) = 1 := by
      unfold sgnR; split_ifs <;> norm_num
    calc sgnB (D.sigma u) * sgnR ((firstPt D.pos D.poly u v).1 - (D.pos u).1) *
          sgnR ((firstPt D.pos D.poly u v).1 - (D.pos u).1)
        = sgnB (D.sigma u) * (sgnR ((firstPt D.pos D.poly u v).1 - (D.pos u).1) *
          sgnR ((firstPt D.pos D.poly u v).1 - (D.pos u).1)) := by ring
      _ = sgnB (D.sigma u) := by rw [hsq, mul_one]
  have hw0 : (ribbonVecs (D.poly u v) (edgeSide D u v))[0]'(by rw [ribbonVecs_length _ hlen]; omega) =
      (0, sgnB (D.sigma u)) := by
    rw [ribbonVecs_get_zero _ hlen, hp0, hp1, hsgn_mul]
  have hlines := ribbonVecs_seg_lines (D.poly u v) hlen (D.nonpar_adj u v hadj) (edgeSide D u v) 0 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [toSegs_get _ 0 (by omega), hp0, hp1]
  · rw [toSegs_ribbonPts_get _ hlen _ _ 0 h0, hp0, hp1, hw0]
    simp only [mul_zero, add_zero]
    rfl
  · dsimp only at hlines
    rw [hp0, hp1, hsgn_mul] at hlines
    exact hlines.2

lemma seg_at_shared_vertex {d : ℕ} (D : BalancedPLDrawing d) {u v w : Fin d → Bool}
    (hadj : (hypercube d).Adj u v) (hw : w = u ∨ w = v)
    (i : ℕ) (hi : i < (toSegs (D.poly u v)).length)
    (hmem : D.pos w ∈ segClosed ((toSegs (D.poly u v))[i]'hi).1 ((toSegs (D.poly u v))[i]'hi).2) :
    let v' := if w = u then v else u
    have hadj' : (hypercube d).Adj w v' := by
      by_cases hwu : w = u
      · subst hwu; simpa [v'] using hadj
      · have hwv : w = v := hw.resolve_left hwu
        subst hwv; simpa [v', hwu] using hadj.symm
    let wb := (ribbonVecs (D.poly w v') (edgeSide D w v'))[1]'(by
      rw [ribbonVecs_length _ (D.poly_len w v' hadj')]; have := D.poly_len w v' hadj'; omega)
    ∀ ε : ℝ,
      have hqi : i < (toSegs (ribbonPts (D.poly u v) (edgeSide D u v) ε)).length := by
        rw [toSegs_length _ (by rw [ribbonPts_length _ (D.poly_len u v hadj)]; exact D.poly_len u v hadj),
            ribbonPts_length _ (D.poly_len u v hadj), ← toSegs_length _ (D.poly_len u v hadj)]
        exact hi
      segClosed ((toSegs (D.poly u v))[i]'hi).1 ((toSegs (D.poly u v))[i]'hi).2 =
        segClosed (D.pos w) (firstPt D.pos D.poly w v') ∧
      segOpen ((toSegs (D.poly u v))[i]'hi).1 ((toSegs (D.poly u v))[i]'hi).2 =
        segOpen (D.pos w) (firstPt D.pos D.poly w v') ∧
      segClosed ((toSegs (ribbonPts (D.poly u v) (edgeSide D u v) ε))[i]'hqi).1
                ((toSegs (ribbonPts (D.poly u v) (edgeSide D u v) ε))[i]'hqi).2 =
        segClosed ((D.pos w).1, (D.pos w).2 + ε * sgnB (D.sigma w))
                  ((firstPt D.pos D.poly w v').1 + ε * wb.1, (firstPt D.pos D.poly w v').2 + ε * wb.2) ∧
      segOpen ((toSegs (ribbonPts (D.poly u v) (edgeSide D u v) ε))[i]'hqi).1
              ((toSegs (ribbonPts (D.poly u v) (edgeSide D u v) ε))[i]'hqi).2 =
        segOpen ((D.pos w).1, (D.pos w).2 + ε * sgnB (D.sigma w))
                ((firstPt D.pos D.poly w v').1 + ε * wb.1, (firstPt D.pos D.poly w v').2 + ε * wb.2) := by
  intro v' hadj' wb ε hqi
  by_cases hwu : w = u
  · subst hwu
    have hv' : v' = v := if_pos rfl
    have hi0 : i = 0 := (poly_seg_contains_endpoint_only_at_ends D hadj i hi).1 hmem
    subst hi0
    have hrf := ribbon_first_seg_eq D hadj ε
    dsimp only [wb]
    simp only [hv']
    rw [hrf.1, hrf.2.1]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have hwv : w = v := hw.resolve_left hwu
    subst hwv
    have hv' : v' = u := if_neg hwu
    have hilast : i + 1 = (toSegs (D.poly u w)).length :=
      (poly_seg_contains_endpoint_only_at_ends D hadj i hi).2 hmem
    have hrev_p : D.poly w u = (D.poly u w).reverse := D.poly_symm u w hadj
    have hrev_r : ribbonPts (D.poly w u) (edgeSide D w u) ε =
        (ribbonPts (D.poly u w) (edgeSide D u w) ε).reverse := by
      rw [hrev_p, edgeSide_symm D hadj]
      exact ribbonPts_reverse _ (D.poly_len u w hadj) (D.nonvert u w hadj) _ ε
    have hrf := ribbon_first_seg_eq D hadj.symm ε
    have hlen := D.poly_len u w hadj
    have hlen_s := toSegs_length _ hlen
    have h0_s : 0 < (toSegs (D.poly w u)).length := by
      rw [hrev_p, toSegs_reverse]; simp; omega
    have h0_r : 0 < (toSegs (ribbonPts (D.poly w u) (edgeSide D w u) ε)).length := by
      rw [hrev_r, toSegs_reverse]; simp; omega
    have hs_swap : (toSegs (D.poly u w))[i]'hi = ((toSegs (D.poly w u))[0]'h0_s).swap := by
      have : (toSegs (D.poly w u))[0]'h0_s =
          ((toSegs (D.poly u w)).reverse.map Prod.swap)[0]'(by rw [← toSegs_reverse, ← hrev_p]; exact h0_s) := by
        simp [hrev_p, toSegs_reverse]
      rw [this]
      simp only [List.getElem_map, List.getElem_reverse, Nat.sub_zero, Prod.swap_swap]
      have hidx : (toSegs (D.poly u w)).length - 1 = i := by omega
      simp only [hidx]
    have hr_swap : (toSegs (ribbonPts (D.poly u w) (edgeSide D u w) ε))[i]'hqi =
        ((toSegs (ribbonPts (D.poly w u) (edgeSide D w u) ε))[0]'h0_r).swap := by
      have hqlen : (toSegs (ribbonPts (D.poly u w) (edgeSide D u w) ε)).length = (toSegs (D.poly u w)).length := by
        rw [toSegs_length _ (by rw [ribbonPts_length _ hlen]; exact hlen), ribbonPts_length _ hlen, ← hlen_s]
      have : (toSegs (ribbonPts (D.poly w u) (edgeSide D w u) ε))[0]'h0_r =
          ((toSegs (ribbonPts (D.poly u w) (edgeSide D u w) ε)).reverse.map Prod.swap)[0]'(by
            rw [← toSegs_reverse, ← hrev_r]; exact h0_r) := by
        simp [hrev_r, toSegs_reverse]
      rw [this]
      simp only [List.getElem_map, List.getElem_reverse, Nat.sub_zero, Prod.swap_swap]
      have hidx : (toSegs (ribbonPts (D.poly u w) (edgeSide D u w) ε)).length - 1 = i := by omega
      simp only [hidx]
    dsimp only [wb]
    simp only [hv']
    rw [hs_swap, hr_swap, hrf.1, hrf.2.1]
    simp only [Prod.fst_swap, Prod.snd_swap, segClosed_symm, segOpen_symm, and_self]

lemma exists_stepParams {d : ℕ} (D : BalancedPLDrawing d) :
    ∃ ε η : ℝ, StepParams D ε η := by
  classical
  -- 1. Vertex separation
  have h1 : ∃ δ1 > 0, ∀ ε, 0 < ε → ε < δ1 →
      ∀ uv : (Fin d → Bool) × (Fin d → Bool), uv.1 ≠ uv.2 → 4 * ε < dist (D.pos uv.1) (D.pos uv.2) := by
    refine exists_pos_forall_of_Ioo _ fun uv => ?_
    by_cases hne : uv.1 ≠ uv.2
    · have hpos : 0 < dist (D.pos uv.1) (D.pos uv.2) := dist_pos.mpr (D.pos_inj.ne hne)
      exact ⟨dist (D.pos uv.1) (D.pos uv.2) / 4, by positivity, fun ε _ hlt _ => by linarith⟩
    · exact ⟨1, zero_lt_one, fun _ _ _ h => (hne h).elim⟩
  -- 2. Ribbon polyline properties for every directed edge
  have h2 : ∃ δ2 > 0, ∀ ε, 0 < ε → ε < δ2 →
      ∀ uv : (Fin d → Bool) × (Fin d → Bool), (hadj : (hypercube d).Adj uv.1 uv.2) →
        let pts := D.poly uv.1 uv.2
        let qts := ribbonPts pts (edgeSide D uv.1 uv.2) ε
        qts.length = pts.length ∧
        (∀ (i : ℕ) (hi : i < (toSegs pts).length),
          have hqi : i < (toSegs qts).length := by
            rw [toSegs_length qts (by rw [ribbonPts_length pts (D.poly_len _ _ hadj)]; exact D.poly_len _ _ hadj),
                ribbonPts_length pts (D.poly_len _ _ hadj), ← toSegs_length pts (D.poly_len _ _ hadj)]
            exact hi
          let s := (toSegs pts)[i]'hi
          let q := (toSegs qts)[i]'hqi
          q.1.1 ≠ q.2.1 ∧ sgnR (q.2.1 - q.1.1) = sgnR (s.2.1 - s.1.1) ∧ slope q.1 q.2 = slope s.1 s.2) ∧
        AdjNonPar qts ∧
        PolySimple qts ∧
        (∀ s ∈ toSegs pts, ∀ q ∈ toSegs qts, Disjoint (segClosed s.1 s.2) (segClosed q.1 q.2)) := by
    refine exists_pos_forall_of_Ioo _ fun uv => ?_
    by_cases hadj : (hypercube d).Adj uv.1 uv.2
    · obtain ⟨δ, hδ, h⟩ := ribbon_poly_props (D.poly uv.1 uv.2) (D.poly_len _ _ hadj)
        (D.nonvert _ _ hadj) (D.nonpar_adj _ _ hadj) (D.simple _ _ hadj) (edgeSide_pm D uv.1 uv.2)
      exact ⟨δ, hδ, fun ε hε hlt _ => h ε hε hlt⟩
    · exact ⟨1, zero_lt_one, fun _ _ _ h => (hadj h).elim⟩
  -- 3. Non-incident point-to-segment and elbow clearance
  have h3 : ∃ δ3 > 0, ∀ ε, 0 < ε → ε < δ3 →
      ∀ (x : (Σ uv : {uv : (Fin d → Bool) × (Fin d → Bool) // (hypercube d).Adj uv.1 uv.2},
               Fin (toSegs (D.poly uv.1.1 uv.1.2)).length) × (Fin d → Bool)),
        let u := x.1.1.1.1
        let v := x.1.1.1.2
        let hadj := x.1.1.2
        let i := x.1.2.1
        let hi := x.1.2.2
        let w := x.2
        let s := (toSegs (D.poly u v))[i]'hi
        D.pos w ∉ segClosed s.1 s.2 →
        ∀ η, 0 < η → η ≤ ε →
        have hqi : i < (toSegs (ribbonPts (D.poly u v) (edgeSide D u v) ε)).length := by
          rw [toSegs_length _ (by rw [ribbonPts_length _ (D.poly_len u v hadj)]; exact D.poly_len u v hadj),
              ribbonPts_length _ (D.poly_len u v hadj), ← toSegs_length _ (D.poly_len u v hadj)]
          exact hi
        let q := (toSegs (ribbonPts (D.poly u v) (edgeSide D u v) ε))[i]'hqi
        let w1 := stepPos D ε (mkV true w)
        let mid := stepMid D ε η w
        D.pos w ∉ segClosed q.1 q.2 ∧
        w1 ∉ segClosed s.1 s.2 ∧
        w1 ∉ segClosed q.1 q.2 ∧
        Disjoint (segClosed (D.pos w) mid ∪ segClosed mid w1) (segClosed s.1 s.2) ∧
        Disjoint (segClosed (D.pos w) mid ∪ segClosed mid w1) (segClosed q.1 q.2) := by
    refine exists_pos_forall_of_Ioo _ fun ⟨⟨⟨⟨u, v⟩, hadj⟩, ⟨i, hi⟩⟩, w⟩ => ?_
    dsimp only at hi ⊢
    by_cases hnot : D.pos w ∉ segClosed ((toSegs (D.poly u v))[i]'hi).1 ((toSegs (D.poly u v))[i]'hi).2
    · have hlen := D.poly_len u v hadj
      have hlen_s := toSegs_length _ hlen
      have hlen_w := ribbonVecs_length _ hlen (edgeSide D u v)
      have hsg := toSegs_get (D.poly u v) i (by omega)
      have hnot' : D.pos w ∉ segClosed ((D.poly u v)[i]'(by omega)) ((D.poly u v)[i + 1]'(by omega)) := by
        simpa only [hsg] using hnot
      obtain ⟨δa, hδa, ha⟩ := shifted_pt_avoids
        (wa := (ribbonVecs (D.poly u v) (edgeSide D u v))[i]'(by omega))
        (wb := (ribbonVecs (D.poly u v) (edgeSide D u v))[i + 1]'(by omega))
        (wp := (0, sgnB (D.sigma w))) hnot'
      have hσ : sgnB (D.sigma w) = 1 ∨ sgnB (D.sigma w) = -1 := by
        cases D.sigma w <;> simp [sgnB]
      obtain ⟨δb, hδb, hb⟩ := segClosed_notMem_pt_elbow_disjoint
        (wa := (ribbonVecs (D.poly u v) (edgeSide D u v))[i]'(by omega))
        (wb := (ribbonVecs (D.poly u v) (edgeSide D u v))[i + 1]'(by omega))
        (elbowSide_pm D w) hσ hnot'
      refine ⟨min δa δb, lt_min hδa hδb, fun ε hε hlt _ η hη hηε => ?_⟩
      have ha' := ha ε hε (lt_of_lt_of_le hlt (min_le_left _ _))
      have hb' := hb ε hε (lt_of_lt_of_le hlt (min_le_right _ _)) η hη hηε
      have hqg := toSegs_ribbonPts_get (D.poly u v) hlen (edgeSide D u v) ε i hi
      dsimp only at hqg
      have hw1 : stepPos D ε (mkV true w) = ((D.pos w).1 + ε * 0, (D.pos w).2 + ε * sgnB (D.sigma w)) := by
        simp [stepPos, mkV, tailV_mkV]
      have hw1' : stepPos D ε (mkV true w) = ((D.pos w).1, (D.pos w).2 + ε * sgnB (D.sigma w)) := by
        simp [stepPos, mkV, tailV_mkV]
      rw [hsg, hqg]
      refine ⟨ha'.1, ?_, ?_, ?_, ?_⟩
      · rw [hw1]; exact ha'.2.1
      · rw [hw1]; exact ha'.2.2
      · rw [hw1']; exact hb'.1
      · rw [hw1']; exact hb'.2
    · exact ⟨1, zero_lt_one, fun _ _ _ h => (hnot h).elim⟩
  -- 4. Distinct-edge segment-pair stability
  let DirSeg := Σ uv : {uv : (Fin d → Bool) × (Fin d → Bool) // (hypercube d).Adj uv.1 uv.2},
      Fin (toSegs (D.poly uv.1.1 uv.1.2)).length
  have h4 : ∃ δ4 > 0, ∀ ε, 0 < ε → ε < δ4 →
      ∀ p : DirSeg × DirSeg,
        let u1 := p.1.1.1.1; let v1 := p.1.1.1.2; let h1 := p.1.1.2; let i1 := p.1.2.1; let hi1 := p.1.2.2
        let u2 := p.2.1.1.1; let v2 := p.2.1.1.2; let h2 := p.2.1.2; let i2 := p.2.2.1; let hi2 := p.2.2.2
        s(u1, v1) ≠ s(u2, v2) →
        have hqi1 : i1 < (toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε)).length := by
          rw [toSegs_length _ (by rw [ribbonPts_length _ (D.poly_len u1 v1 h1)]; exact D.poly_len u1 v1 h1),
              ribbonPts_length _ (D.poly_len u1 v1 h1), ← toSegs_length _ (D.poly_len u1 v1 h1)]
          exact hi1
        have hqi2 : i2 < (toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε)).length := by
          rw [toSegs_length _ (by rw [ribbonPts_length _ (D.poly_len u2 v2 h2)]; exact D.poly_len u2 v2 h2),
              ribbonPts_length _ (D.poly_len u2 v2 h2), ← toSegs_length _ (D.poly_len u2 v2 h2)]
          exact hi2
        let s1 := (toSegs (D.poly u1 v1))[i1]'hi1
        let s2 := (toSegs (D.poly u2 v2))[i2]'hi2
        let q1 := (toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε))[i1]'hqi1
        let q2 := (toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε))[i2]'hqi2
        (Disjoint (segClosed s1.1 s1.2) (segClosed s2.1 s2.2) →
          Disjoint (segClosed s1.1 s1.2) (segClosed q2.1 q2.2) ∧
          Disjoint (segClosed q1.1 q1.2) (segClosed s2.1 s2.2) ∧
          Disjoint (segClosed q1.1 q1.2) (segClosed q2.1 q2.2)) ∧
        (slope s1.1 s1.2 ≠ slope s2.1 s2.2 ∧
         segClosed s1.1 s1.2 ∩ segClosed s2.1 s2.2 ⊆ segOpen s1.1 s1.2 ∩ segOpen s2.1 s2.2 →
          (segClosed s1.1 s1.2 ∩ segClosed q2.1 q2.2 ⊆ segOpen s1.1 s1.2 ∩ segOpen q2.1 q2.2) ∧
          (segClosed q1.1 q1.2 ∩ segClosed s2.1 s2.2 ⊆ segOpen q1.1 q1.2 ∩ segOpen s2.1 s2.2) ∧
          (segClosed q1.1 q1.2 ∩ segClosed q2.1 q2.2 ⊆ segOpen q1.1 q1.2 ∩ segOpen q2.1 q2.2)) ∧
        (∀ w : Fin d → Bool, (w = u1 ∨ w = v1) → (w = u2 ∨ w = v2) →
          segClosed s1.1 s1.2 ∩ segClosed s2.1 s2.2 = {D.pos w} →
          let v1' := if w = u1 then v1 else u1
          let v2' := if w = u2 then v2 else u2
          (((firstPt D.pos D.poly w v1').1 - (D.pos w).1) * ((firstPt D.pos D.poly w v2').1 - (D.pos w).1) < 0 →
            Disjoint (segClosed s1.1 s1.2) (segClosed q2.1 q2.2) ∧
            Disjoint (segClosed q1.1 q1.2) (segClosed s2.1 s2.2)) ∧
          (((firstPt D.pos D.poly w v1').1 - (D.pos w).1) * ((firstPt D.pos D.poly w v2').1 - (D.pos w).1) > 0 →
            (Disjoint (segClosed s1.1 s1.2) (segClosed q2.1 q2.2) ∧
              segClosed q1.1 q1.2 ∩ segClosed s2.1 s2.2 ⊆ segOpen q1.1 q1.2 ∩ segOpen s2.1 s2.2) ∨
            (Disjoint (segClosed q1.1 q1.2) (segClosed s2.1 s2.2) ∧
              segClosed s1.1 s1.2 ∩ segClosed q2.1 q2.2 ⊆ segOpen s1.1 s1.2 ∩ segOpen q2.1 q2.2))) := by
    refine exists_pos_forall_of_Ioo _ fun ⟨⟨⟨⟨u1, v1⟩, h1⟩, ⟨i1, hi1⟩⟩, ⟨⟨⟨u2, v2⟩, h2⟩, ⟨i2, hi2⟩⟩⟩ => ?_
    dsimp only at hi1 hi2 ⊢
    by_cases hne : s(u1, v1) ≠ s(u2, v2)
    · have hlen1 := D.poly_len u1 v1 h1
      have hlen2 := D.poly_len u2 v2 h2
      have hlen_s1 := toSegs_length _ hlen1
      have hlen_s2 := toSegs_length _ hlen2
      have hlen_w1 := ribbonVecs_length _ hlen1 (edgeSide D u1 v1)
      have hlen_w2 := ribbonVecs_length _ hlen2 (edgeSide D u2 v2)
      have hsg1 := toSegs_get (D.poly u1 v1) i1 (by omega)
      have hsg2 := toSegs_get (D.poly u2 v2) i2 (by omega)
      -- Sub-claim A: disjoint case
      have hA : ∃ δa > 0, ∀ ε, 0 < ε → ε < δa →
          Disjoint (segClosed ((toSegs (D.poly u1 v1))[i1]'hi1).1 ((toSegs (D.poly u1 v1))[i1]'hi1).2)
                   (segClosed ((toSegs (D.poly u2 v2))[i2]'hi2).1 ((toSegs (D.poly u2 v2))[i2]'hi2).2) →
          have hqi1 : i1 < (toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε)).length := by
            rw [toSegs_length _ (by rw [ribbonPts_length _ hlen1]; exact hlen1), ribbonPts_length _ hlen1, ← hlen_s1]; exact hi1
          have hqi2 : i2 < (toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε)).length := by
            rw [toSegs_length _ (by rw [ribbonPts_length _ hlen2]; exact hlen2), ribbonPts_length _ hlen2, ← hlen_s2]; exact hi2
          Disjoint (segClosed ((toSegs (D.poly u1 v1))[i1]'hi1).1 ((toSegs (D.poly u1 v1))[i1]'hi1).2)
                   (segClosed ((toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε))[i2]'hqi2).1
                              ((toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε))[i2]'hqi2).2) ∧
          Disjoint (segClosed ((toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε))[i1]'hqi1).1
                              ((toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε))[i1]'hqi1).2)
                   (segClosed ((toSegs (D.poly u2 v2))[i2]'hi2).1 ((toSegs (D.poly u2 v2))[i2]'hi2).2) ∧
          Disjoint (segClosed ((toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε))[i1]'hqi1).1
                              ((toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε))[i1]'hqi1).2)
                   (segClosed ((toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε))[i2]'hqi2).1
                              ((toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε))[i2]'hqi2).2) := by
        by_cases hd : Disjoint (segClosed ((toSegs (D.poly u1 v1))[i1]'hi1).1 ((toSegs (D.poly u1 v1))[i1]'hi1).2)
                               (segClosed ((toSegs (D.poly u2 v2))[i2]'hi2).1 ((toSegs (D.poly u2 v2))[i2]'hi2).2)
        · rw [hsg1, hsg2] at hd
          obtain ⟨δ, hδ, h⟩ := shifted_disjoint_of_disjoint
            (wa := (ribbonVecs (D.poly u1 v1) (edgeSide D u1 v1))[i1]'(by omega))
            (wb := (ribbonVecs (D.poly u1 v1) (edgeSide D u1 v1))[i1 + 1]'(by omega))
            (wc := (ribbonVecs (D.poly u2 v2) (edgeSide D u2 v2))[i2]'(by omega))
            (wd := (ribbonVecs (D.poly u2 v2) (edgeSide D u2 v2))[i2 + 1]'(by omega)) hd
          refine ⟨δ, hδ, fun ε hε hlt _ => ?_⟩
          intro hqi1 hqi2
          have hqg1 := toSegs_ribbonPts_get (D.poly u1 v1) hlen1 (edgeSide D u1 v1) ε i1 hi1
          have hqg2 := toSegs_ribbonPts_get (D.poly u2 v2) hlen2 (edgeSide D u2 v2) ε i2 hi2
          dsimp only at hqg1 hqg2
          rw [hsg1, hsg2, hqg1, hqg2]
          exact h ε hε hlt
        · exact ⟨1, zero_lt_one, fun _ _ _ h => (hd h).elim⟩
      -- Sub-claim B: strict crossing case
      have hB : ∃ δb > 0, ∀ ε, 0 < ε → ε < δb →
          (slope ((toSegs (D.poly u1 v1))[i1]'hi1).1 ((toSegs (D.poly u1 v1))[i1]'hi1).2 ≠
           slope ((toSegs (D.poly u2 v2))[i2]'hi2).1 ((toSegs (D.poly u2 v2))[i2]'hi2).2 ∧
           segClosed ((toSegs (D.poly u1 v1))[i1]'hi1).1 ((toSegs (D.poly u1 v1))[i1]'hi1).2 ∩
           segClosed ((toSegs (D.poly u2 v2))[i2]'hi2).1 ((toSegs (D.poly u2 v2))[i2]'hi2).2 ⊆
           segOpen ((toSegs (D.poly u1 v1))[i1]'hi1).1 ((toSegs (D.poly u1 v1))[i1]'hi1).2 ∩
           segOpen ((toSegs (D.poly u2 v2))[i2]'hi2).1 ((toSegs (D.poly u2 v2))[i2]'hi2).2) →
          have hqi1 : i1 < (toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε)).length := by
            rw [toSegs_length _ (by rw [ribbonPts_length _ hlen1]; exact hlen1), ribbonPts_length _ hlen1, ← hlen_s1]; exact hi1
          have hqi2 : i2 < (toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε)).length := by
            rw [toSegs_length _ (by rw [ribbonPts_length _ hlen2]; exact hlen2), ribbonPts_length _ hlen2, ← hlen_s2]; exact hi2
          (segClosed ((toSegs (D.poly u1 v1))[i1]'hi1).1 ((toSegs (D.poly u1 v1))[i1]'hi1).2 ∩
           segClosed ((toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε))[i2]'hqi2).1
                     ((toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε))[i2]'hqi2).2 ⊆
           segOpen ((toSegs (D.poly u1 v1))[i1]'hi1).1 ((toSegs (D.poly u1 v1))[i1]'hi1).2 ∩
           segOpen ((toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε))[i2]'hqi2).1
                   ((toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε))[i2]'hqi2).2) ∧
          (segClosed ((toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε))[i1]'hqi1).1
                     ((toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε))[i1]'hqi1).2 ∩
           segClosed ((toSegs (D.poly u2 v2))[i2]'hi2).1 ((toSegs (D.poly u2 v2))[i2]'hi2).2 ⊆
           segOpen ((toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε))[i1]'hqi1).1
                   ((toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε))[i1]'hqi1).2 ∩
           segOpen ((toSegs (D.poly u2 v2))[i2]'hi2).1 ((toSegs (D.poly u2 v2))[i2]'hi2).2) ∧
          (segClosed ((toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε))[i1]'hqi1).1
                     ((toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε))[i1]'hqi1).2 ∩
           segClosed ((toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε))[i2]'hqi2).1
                     ((toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε))[i2]'hqi2).2 ⊆
           segOpen ((toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε))[i1]'hqi1).1
                   ((toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε))[i1]'hqi1).2 ∩
           segOpen ((toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε))[i2]'hqi2).1
                   ((toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε))[i2]'hqi2).2) := by
        by_cases hcr : slope ((toSegs (D.poly u1 v1))[i1]'hi1).1 ((toSegs (D.poly u1 v1))[i1]'hi1).2 ≠
            slope ((toSegs (D.poly u2 v2))[i2]'hi2).1 ((toSegs (D.poly u2 v2))[i2]'hi2).2 ∧
            segClosed ((toSegs (D.poly u1 v1))[i1]'hi1).1 ((toSegs (D.poly u1 v1))[i1]'hi1).2 ∩
            segClosed ((toSegs (D.poly u2 v2))[i2]'hi2).1 ((toSegs (D.poly u2 v2))[i2]'hi2).2 ⊆
            segOpen ((toSegs (D.poly u1 v1))[i1]'hi1).1 ((toSegs (D.poly u1 v1))[i1]'hi1).2 ∩
            segOpen ((toSegs (D.poly u2 v2))[i2]'hi2).1 ((toSegs (D.poly u2 v2))[i2]'hi2).2
        · have hnv1 : ((D.poly u1 v1)[i1]'(by omega)).1 ≠ ((D.poly u1 v1)[i1 + 1]'(by omega)).1 :=
            D.nonvert u1 v1 h1 _ (hsg1 ▸ List.getElem_mem hi1)
          have hnv2 : ((D.poly u2 v2)[i2]'(by omega)).1 ≠ ((D.poly u2 v2)[i2 + 1]'(by omega)).1 :=
            D.nonvert u2 v2 h2 _ (hsg2 ▸ List.getElem_mem hi2)
          have hl1 := ribbonVecs_seg_lines (D.poly u1 v1) hlen1 (D.nonpar_adj u1 v1 h1) (edgeSide D u1 v1) i1 (by omega)
          have hl2 := ribbonVecs_seg_lines (D.poly u2 v2) hlen2 (D.nonpar_adj u2 v2 h2) (edgeSide D u2 v2) i2 (by omega)
          rw [hsg1, hsg2] at hcr
          obtain ⟨δ, hδ, h⟩ := strict_cross_stable hnv1 hnv2 hcr.1 hl1.1 hl1.2 hl2.1 hl2.2 hcr.2
          refine ⟨δ, hδ, fun ε hε hlt _ => ?_⟩
          intro hqi1 hqi2
          have hqg1 := toSegs_ribbonPts_get (D.poly u1 v1) hlen1 (edgeSide D u1 v1) ε i1 hi1
          have hqg2 := toSegs_ribbonPts_get (D.poly u2 v2) hlen2 (edgeSide D u2 v2) ε i2 hi2
          dsimp only at hqg1 hqg2
          rw [hsg1, hsg2, hqg1, hqg2]
          exact h ε hε hlt
        · exact ⟨1, zero_lt_one, fun _ _ _ h => (hcr h).elim⟩
      -- Sub-claim C: shared vertex case (quantify over w : Fin d → Bool)
      have hC : ∃ δc > 0, ∀ ε, 0 < ε → ε < δc →
          ∀ w : Fin d → Bool, (w = u1 ∨ w = v1) → (w = u2 ∨ w = v2) →
          segClosed ((toSegs (D.poly u1 v1))[i1]'hi1).1 ((toSegs (D.poly u1 v1))[i1]'hi1).2 ∩
          segClosed ((toSegs (D.poly u2 v2))[i2]'hi2).1 ((toSegs (D.poly u2 v2))[i2]'hi2).2 = {D.pos w} →
          have hqi1 : i1 < (toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε)).length := by
            rw [toSegs_length _ (by rw [ribbonPts_length _ hlen1]; exact hlen1), ribbonPts_length _ hlen1, ← hlen_s1]; exact hi1
          have hqi2 : i2 < (toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε)).length := by
            rw [toSegs_length _ (by rw [ribbonPts_length _ hlen2]; exact hlen2), ribbonPts_length _ hlen2, ← hlen_s2]; exact hi2
          let s1 := (toSegs (D.poly u1 v1))[i1]'hi1
          let s2 := (toSegs (D.poly u2 v2))[i2]'hi2
          let q1 := (toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε))[i1]'hqi1
          let q2 := (toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε))[i2]'hqi2
          let v1' := if w = u1 then v1 else u1
          let v2' := if w = u2 then v2 else u2
          (((firstPt D.pos D.poly w v1').1 - (D.pos w).1) * ((firstPt D.pos D.poly w v2').1 - (D.pos w).1) < 0 →
            Disjoint (segClosed s1.1 s1.2) (segClosed q2.1 q2.2) ∧
            Disjoint (segClosed q1.1 q1.2) (segClosed s2.1 s2.2)) ∧
          (((firstPt D.pos D.poly w v1').1 - (D.pos w).1) * ((firstPt D.pos D.poly w v2').1 - (D.pos w).1) > 0 →
            (Disjoint (segClosed s1.1 s1.2) (segClosed q2.1 q2.2) ∧
              segClosed q1.1 q1.2 ∩ segClosed s2.1 s2.2 ⊆ segOpen q1.1 q1.2 ∩ segOpen s2.1 s2.2) ∨
            (Disjoint (segClosed q1.1 q1.2) (segClosed s2.1 s2.2) ∧
              segClosed s1.1 s1.2 ∩ segClosed q2.1 q2.2 ⊆ segOpen s1.1 s1.2 ∩ segOpen q2.1 q2.2)) := by
        refine exists_pos_forall_of_Ioo _ fun w => ?_
        by_cases hcond : (w = u1 ∨ w = v1) ∧ (w = u2 ∨ w = v2) ∧
            segClosed ((toSegs (D.poly u1 v1))[i1]'hi1).1 ((toSegs (D.poly u1 v1))[i1]'hi1).2 ∩
            segClosed ((toSegs (D.poly u2 v2))[i2]'hi2).1 ((toSegs (D.poly u2 v2))[i2]'hi2).2 = {D.pos w}
        · rcases hcond with ⟨hw1, hw2, hsing⟩
          have hmem1 : D.pos w ∈ segClosed ((toSegs (D.poly u1 v1))[i1]'hi1).1 ((toSegs (D.poly u1 v1))[i1]'hi1).2 :=
            (hsing.symm ▸ mem_singleton (D.pos w)).1
          have hmem2 : D.pos w ∈ segClosed ((toSegs (D.poly u2 v2))[i2]'hi2).1 ((toSegs (D.poly u2 v2))[i2]'hi2).2 :=
            (hsing.symm ▸ mem_singleton (D.pos w)).2
          let v1' := if w = u1 then v1 else u1
          let v2' := if w = u2 then v2 else u2
          have hadj1' : (hypercube d).Adj w v1' := by
            by_cases hwu : w = u1
            · subst hwu; simpa [v1'] using h1
            · have hwv : w = v1 := hw1.resolve_left hwu
              subst hwv; simpa [v1', hwu] using h1.symm
          have hadj2' : (hypercube d).Adj w v2' := by
            by_cases hwu : w = u2
            · subst hwu; simpa [v2'] using h2
            · have hwv : w = v2 := hw2.resolve_left hwu
              subst hwv; simpa [v2', hwu] using h2.symm
          have hv12ne : v1' ≠ v2' := by
            intro heq
            apply hne
            have hs1 : s(u1, v1) = s(w, v1') := by
              by_cases hwu : w = u1
              · subst hwu; simp [v1']
              · have hwv : w = v1 := hw1.resolve_left hwu
                subst hwv; simp [v1', hwu, Sym2.eq_swap]
            have hs2 : s(u2, v2) = s(w, v2') := by
              by_cases hwu : w = u2
              · subst hwu; simp [v2']
              · have hwv : w = v2 := hw2.resolve_left hwu
                subst hwv; simp [v2', hwu, Sym2.eq_swap]
            rw [hs1, hs2, heq]
          have hrf1 := ribbon_first_seg_eq D hadj1' 0
          have hrf2 := ribbon_first_seg_eq D hadj2' 0
          have hσ : sgnB (D.sigma w) = 1 ∨ sgnB (D.sigma w) = -1 := by
            cases D.sigma w <;> simp [sgnB]
          obtain ⟨δ, hδ, hrays⟩ := shared_vertex_rays
            (firstPt_ne_x D hadj1') (firstPt_ne_x D hadj2') hσ hrf1.2.2 hrf2.2.2
            (D.distinct_slopes w v1' v2' hadj1' hadj2' hv12ne)
          refine ⟨δ, hδ, fun ε hε hlt _ _ _ => ?_⟩
          have hsh1 := seg_at_shared_vertex D h1 hw1 i1 hi1 hmem1 ε
          have hsh2 := seg_at_shared_vertex D h2 hw2 i2 hi2 hmem2 ε
          dsimp only at hsh1 hsh2 ⊢
          rw [hsh1.1, hsh1.2.1, hsh1.2.2.1, hsh1.2.2.2,
              hsh2.1, hsh2.2.1, hsh2.2.2.1, hsh2.2.2.2]
          exact hrays ε hε hlt
        · exact ⟨1, zero_lt_one, fun _ _ _ a b c => (hcond ⟨a, b, c⟩).elim⟩
      obtain ⟨δa, hδa, hA'⟩ := hA
      obtain ⟨δb, hδb, hB'⟩ := hB
      obtain ⟨δc, hδc, hC'⟩ := hC
      refine ⟨min δa (min δb δc), lt_min hδa (lt_min hδb hδc), fun ε hε hlt _ => ?_⟩
      exact ⟨hA' ε hε (lt_of_lt_of_le hlt (min_le_left _ _)),
             hB' ε hε (lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _))),
             hC' ε hε (lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_right _ _)))⟩
    · exact ⟨1, zero_lt_one, fun _ _ _ h => (hne h).elim⟩
  obtain ⟨δ1, hδ1, H1⟩ := h1
  obtain ⟨δ2, hδ2, H2⟩ := h2
  obtain ⟨δ3, hδ3, H3⟩ := h3
  obtain ⟨δ4, hδ4, H4⟩ := h4
  set δ := min (min δ1 δ2) (min δ3 δ4)
  have hδ : 0 < δ := lt_min (lt_min hδ1 hδ2) (lt_min hδ3 hδ4)
  set ε := δ / 2
  have hε : 0 < ε := by positivity
  have hεδ : ε < δ := by dsimp only [ε]; linarith
  have hε1 : ε < δ1 := lt_of_lt_of_le hεδ (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε2 : ε < δ2 := lt_of_lt_of_le hεδ (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε3 : ε < δ3 := lt_of_lt_of_le hεδ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε4 : ε < δ4 := lt_of_lt_of_le hεδ (le_trans (min_le_right _ _) (min_le_right _ _))
  -- Now choose η > 0 given ε: η < ε and η * (|slope| + 1) < ε / 2 for all adjacent (u, v)
  have hη_ex : ∃ δn > 0, ∀ η, 0 < η → η < δn →
      ∀ uv : (Fin d → Bool) × (Fin d → Bool), (hypercube d).Adj uv.1 uv.2 →
        η * (|slope (D.pos uv.1) (firstPt D.pos D.poly uv.1 uv.2)| + 1) < ε / 2 := by
    refine exists_pos_forall_of_Ioo _ fun uv => ?_
    refine ⟨(ε / 2) / (|slope (D.pos uv.1) (firstPt D.pos D.poly uv.1 uv.2)| + 1),
      by positivity, fun η _ hlt _ => (lt_div_iff₀ (by positivity)).mp hlt⟩
  obtain ⟨δn, hδn, Hn⟩ := hη_ex
  set η := min (ε / 2) (δn / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηε : η < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hηn : η < δn := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨ε, η, ⟨hε, hη, hηε, fun u v hne => H1 ε hε hε1 (u, v) hne,
    fun u v hadj => H2 ε hε hε2 (u, v) hadj,
    fun u v w hadj i hi hnot => H3 ε hε hε3 (⟨⟨(u, v), hadj⟩, ⟨i, hi⟩⟩, w) hnot η hη hηε.le,
    fun u v hadj => Hn η hη hηn (u, v) hadj,
    fun u1 v1 u2 v2 ha1 ha2 hne i1 hi1 i2 hi2 =>
      H4 ε hε hε4 (⟨⟨(u1, v1), ha1⟩, ⟨i1, hi1⟩⟩, ⟨⟨(u2, v2), ha2⟩, ⟨i2, hi2⟩⟩) hne⟩⟩

/-! ### Section 4E: `mkStepDrawing`, `step_crossPairs_card`, and `BalancedPLDrawing.step` -/

lemma segClosed_inter_at_shared_pt {a b1 b2 : Pt}
    (hb1 : a.1 ≠ b1.1) (hb2 : a.1 ≠ b2.1)
    (h : slope a b1 ≠ slope a b2 ∨ (b1.1 - a.1) * (b2.1 - a.1) < 0) :
    segClosed a b1 ∩ segClosed a b2 = {a} := by
  apply Set.Subset.antisymm
  · rintro p ⟨hp1, hp2⟩
    rcases h with hsl | hopp
    · exact segClosed_inter_subsingleton hb1 hb2 hsl ⟨hp1, hp2⟩ ⟨left_mem_segClosed a b1, left_mem_segClosed a b2⟩
    · have h1 := (segClosed_nonvert_iff hb1).mp hp1
      have h2 := (segClosed_nonvert_iff hb2).mp hp2
      have hpx : p.1 = a.1 := by
        rcases lt_or_gt_of_ne hb1 with hlt1 | hgt1
        · have hgt2 : b2.1 < a.1 := by nlinarith
          rw [min_eq_left hlt1.le] at h1
          rw [max_eq_left hgt2.le] at h2
          linarith [h1.1.1, h2.1.2]
        · have hlt2 : a.1 < b2.1 := by nlinarith
          rw [max_eq_left hgt1.le] at h1
          rw [min_eq_left hlt2.le] at h2
          linarith [h1.1.2, h2.1.1]
      have hpy : p.2 = a.2 := by
        have hl := h1.2
        rw [hpx, sub_self, mul_zero] at hl
        linarith
      exact mem_singleton_iff.mpr (Prod.ext hpx hpy)
  · intro p hp
    rw [mem_singleton_iff.mp hp]
    exact ⟨left_mem_segClosed a b1, left_mem_segClosed a b2⟩

lemma left_notMem_segOpen {a b : Pt} (hab : a.1 ≠ b.1) : a ∉ segOpen a b := by
  intro h
  have hr := ((segOpen_nonvert_iff hab).mp h).1
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [min_eq_left hlt.le] at hr; linarith [hr.1]
  · rw [max_eq_left hgt.le] at hr; linarith [hr.2]

lemma right_notMem_segOpen {a b : Pt} (hab : a.1 ≠ b.1) : b ∉ segOpen a b := by
  rw [segOpen_symm]
  exact left_notMem_segOpen hab.symm

lemma stepPos_dist_le {d : ℕ} (D : BalancedPLDrawing d) {ε : ℝ} (hε : 0 ≤ ε)
    (x : Fin (d + 1) → Bool) :
    dist (stepPos D ε x) (D.pos (tailV x)) ≤ ε := by
  unfold stepPos
  split_ifs
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hσ : |sgnB (D.sigma (tailV x))| = 1 := by cases D.sigma (tailV x) <;> norm_num [sgnB]
    refine max_le (by simp [hε]) ?_
    have : (D.pos (tailV x)).2 + ε * sgnB (D.sigma (tailV x)) - (D.pos (tailV x)).2 =
        ε * sgnB (D.sigma (tailV x)) := by ring
    rw [this, abs_mul, abs_of_nonneg hε, hσ, mul_one]
  · simp [hε]

lemma stepPos_inj {d : ℕ} (D : BalancedPLDrawing d) {ε η : ℝ} (hP : StepParams D ε η) :
    Function.Injective (stepPos D ε) := by
  intro x y hxy
  by_cases ht : tailV x = tailV y
  · have h0 : x 0 = y 0 := by
      by_contra hne
      unfold stepPos at hxy
      have hσ : sgnB (D.sigma (tailV y)) ≠ 0 := by cases D.sigma (tailV y) <;> norm_num [sgnB]
      cases hx : x 0 <;> cases hy : y 0
      · exact hne (by rw [hx, hy])
      · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, ht] at hxy
        have h2 := congrArg Prod.snd hxy
        exact mul_ne_zero hP.hε.ne' hσ (by linarith)
      · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, ht] at hxy
        have h2 := congrArg Prod.snd hxy
        exact mul_ne_zero hP.hε.ne' hσ (by linarith)
      · exact hne (by rw [hx, hy])
    rw [← mkV_eta x, ← mkV_eta y, h0, ht]
  · exfalso
    have hsep := hP.hvert_sep (tailV x) (tailV y) ht
    have hx := stepPos_dist_le D hP.hε.le x
    have hy := stepPos_dist_le D hP.hε.le y
    rw [hxy] at hx
    have htri := dist_triangle (D.pos (tailV x)) (stepPos D ε y) (D.pos (tailV y))
    rw [dist_comm (D.pos (tailV x)) (stepPos D ε y)] at htri
    linarith [hP.hε]

lemma step_firstPt_same_copy {d : ℕ} (D : BalancedPLDrawing d) {ε η : ℝ} (hP : StepParams D ε η)
    {x y : Fin (d + 1) → Bool} (h0 : x 0 = y 0) (hadj' : (hypercube d).Adj (tailV x) (tailV y)) :
    (stepPos D ε x).1 ≠ (firstPt (stepPos D ε) (stepPoly D ε η) x y).1 ∧
    sgnR ((firstPt (stepPos D ε) (stepPoly D ε η) x y).1 - (stepPos D ε x).1) =
      sgnR ((firstPt D.pos D.poly (tailV x) (tailV y)).1 - (D.pos (tailV x)).1) ∧
    slope (stepPos D ε x) (firstPt (stepPos D ε) (stepPoly D ε η) x y) =
      slope (D.pos (tailV x)) (firstPt D.pos D.poly (tailV x) (tailV y)) := by
  have hlen := D.poly_len (tailV x) (tailV y) hadj'
  have hlen_s := toSegs_length _ hlen
  have h0_i : 0 < (toSegs (D.poly (tailV x) (tailV y))).length := by omega
  by_cases hx : x 0 = true
  · have hr := (hP.hrib (tailV x) (tailV y) hadj').2.1 0 h0_i
    have hrf := ribbon_first_seg_eq D hadj' ε
    have hfp : firstPt (stepPos D ε) (stepPoly D ε η) x y =
        ((toSegs (ribbonPts (D.poly (tailV x) (tailV y)) (edgeSide D (tailV x) (tailV y)) ε))[0]'(by
          rw [toSegs_length _ (by rw [ribbonPts_length _ hlen]; exact hlen), ribbonPts_length _ hlen]; omega)).2 := by
      unfold firstPt stepPoly
      rw [if_pos h0, if_pos hx]
      have hlen_r := ribbonPts_length (D.poly (tailV x) (tailV y)) hlen (edgeSide D (tailV x) (tailV y)) ε
      rw [toSegs_get _ 0 (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    have hpos : stepPos D ε x = ((D.pos (tailV x)).1, (D.pos (tailV x)).2 + ε * sgnB (D.sigma (tailV x))) := by
      simp [stepPos, hx]
    dsimp only at hr
    rw [hrf.1, hrf.2.1] at hr
    rw [hfp, hrf.2.1, hpos]
    exact hr
  · have hfp : firstPt (stepPos D ε) (stepPoly D ε η) x y = firstPt D.pos D.poly (tailV x) (tailV y) := by
      unfold firstPt stepPoly stepPos
      rw [if_pos h0, if_neg hx, if_neg hx]
    have hpos : stepPos D ε x = D.pos (tailV x) := by simp [stepPos, hx]
    rw [hfp, hpos]
    exact ⟨firstPt_ne_x D hadj', rfl, rfl⟩

lemma step_firstPt_elbow {d : ℕ} (D : BalancedPLDrawing d) {ε η : ℝ} (hP : StepParams D ε η)
    {x y : Fin (d + 1) → Bool} (h0 : x 0 ≠ y 0) :
    firstPt (stepPos D ε) (stepPoly D ε η) x y = stepMid D ε η (tailV x) ∧
    (stepMid D ε η (tailV x)).1 - (stepPos D ε x).1 = elbowSide D (tailV x) * η ∧
    |slope (stepPos D ε x) (stepMid D ε η (tailV x))| = (ε / 2) / η := by
  have hfp : firstPt (stepPos D ε) (stepPoly D ε η) x y = stepMid D ε η (tailV x) := by
    unfold firstPt stepPoly
    rw [if_neg h0]
    split_ifs <;> rfl
  have hsabs : |elbowSide D (tailV x)| = 1 := by
    rcases elbowSide_pm D (tailV x) with h | h <;> rw [h] <;> norm_num
  have hσabs : |sgnB (D.sigma (tailV x))| = 1 := by
    cases D.sigma (tailV x) <;> norm_num [sgnB]
  have hdx : (stepMid D ε η (tailV x)).1 - (stepPos D ε x).1 = elbowSide D (tailV x) * η := by
    unfold stepMid stepPos
    split_ifs <;> ring
  have hsl : |slope (stepPos D ε x) (stepMid D ε η (tailV x))| = (ε / 2) / η := by
    unfold slope
    rw [hdx]
    have hdy : |(stepMid D ε η (tailV x)).2 - (stepPos D ε x).2| = ε / 2 := by
      unfold stepMid stepPos
      split_ifs
      · have : (D.pos (tailV x)).2 + ε * sgnB (D.sigma (tailV x)) / 2 -
            ((D.pos (tailV x)).2 + ε * sgnB (D.sigma (tailV x))) = -(ε / 2) * sgnB (D.sigma (tailV x)) := by ring
        rw [this, abs_mul, abs_neg, abs_of_pos (by linarith [hP.hε]), hσabs, mul_one]
      · have : (D.pos (tailV x)).2 + ε * sgnB (D.sigma (tailV x)) / 2 -
            (D.pos (tailV x)).2 = (ε / 2) * sgnB (D.sigma (tailV x)) := by ring
        rw [this, abs_mul, abs_of_pos (by linarith [hP.hε]), hσabs, mul_one]
    rw [abs_div, hdy, abs_mul, hsabs, one_mul, abs_of_pos hP.hη]
  exact ⟨hfp, hdx, hsl⟩

lemma elbow_poly_props {d : ℕ} (D : BalancedPLDrawing d) {ε η : ℝ} (hP : StepParams D ε η)
    {x y : Fin (d + 1) → Bool} (h0 : x 0 ≠ y 0) (htail : tailV x = tailV y) :
    (∀ s ∈ toSegs (stepPoly D ε η x y), s.1.1 ≠ s.2.1) ∧
    AdjNonPar (stepPoly D ε η x y) ∧
    PolySimple (stepPoly D ε η x y) := by
  have hsne : elbowSide D (tailV x) ≠ 0 := by rcases elbowSide_pm D (tailV x) with h | h <;> rw [h] <;> norm_num
  have hσne : sgnB (D.sigma (tailV x)) ≠ 0 := by cases D.sigma (tailV x) <;> norm_num [sgnB]
  have hpoly : stepPoly D ε η x y = [stepPos D ε x, stepMid D ε η (tailV x), stepPos D ε y] := by
    unfold stepPoly; rw [if_neg h0]; split_ifs <;> rfl
  rw [hpoly]
  have hdx1 : (stepMid D ε η (tailV x)).1 - (stepPos D ε x).1 = elbowSide D (tailV x) * η :=
    (step_firstPt_elbow D hP h0).2.1
  have hdx2 : (stepPos D ε y).1 - (stepMid D ε η (tailV x)).1 = -(elbowSide D (tailV x) * η) := by
    have := (step_firstPt_elbow D hP h0.symm).2.1
    rw [← htail] at this
    linarith
  have hnv1 : (stepPos D ε x).1 ≠ (stepMid D ε η (tailV x)).1 := by
    intro h; exact mul_ne_zero hsne hP.hη.ne' (by linarith)
  have hnv2 : (stepMid D ε η (tailV x)).1 ≠ (stepPos D ε y).1 := by
    intro h; exact mul_ne_zero hsne hP.hη.ne' (by linarith)
  have hsl_ne : slope (stepPos D ε x) (stepMid D ε η (tailV x)) ≠
      slope (stepMid D ε η (tailV x)) (stepPos D ε y) := by
    unfold slope
    rw [hdx1, hdx2]
    have hdy_eq : (stepPos D ε y).2 - (stepMid D ε η (tailV x)).2 =
        (stepMid D ε η (tailV x)).2 - (stepPos D ε x).2 := by
      unfold stepPos stepMid
      rw [← htail]
      cases hx : x 0 <;> cases hy : y 0
      · exact (h0 (by rw [hx, hy])).elim
      · simp; ring
      · simp; ring
      · exact (h0 (by rw [hx, hy])).elim
    have hdy_ne : (stepMid D ε η (tailV x)).2 - (stepPos D ε x).2 ≠ 0 := by
      unfold stepPos stepMid
      cases hx : x 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : (D.pos (tailV x)).2 + ε * sgnB (D.sigma (tailV x)) / 2 - (D.pos (tailV x)).2 =
            (ε / 2) * sgnB (D.sigma (tailV x)) := by ring
        rw [this]; exact mul_ne_zero (by linarith [hP.hε]) hσne
      · simp only [↓reduceIte]
        have : (D.pos (tailV x)).2 + ε * sgnB (D.sigma (tailV x)) / 2 -
            ((D.pos (tailV x)).2 + ε * sgnB (D.sigma (tailV x))) = -(ε / 2) * sgnB (D.sigma (tailV x)) := by ring
        rw [this]; exact mul_ne_zero (by linarith [hP.hε]) hσne
    rw [hdy_eq, div_neg]
    intro heq
    have hdiv0 : ((stepMid D ε η (tailV x)).2 - (stepPos D ε x).2) / (elbowSide D (tailV x) * η) = 0 := by
      linarith
    exact (div_ne_zero hdy_ne (mul_ne_zero hsne hP.hη.ne')) hdiv0
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    simp only [toSegs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hnv1
    · exact hnv2
  · simp [AdjNonPar, hsl_ne]
  · simp only [PolySimple, polySet, toSegs, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨fun h => hnv1 (congrArg Prod.fst h), ?_, fun h => hnv2 (congrArg Prod.fst h)⟩
    have hunion : (⋃ s, ⋃ (_ : s = (stepMid D ε η (tailV x), stepPos D ε y)), segClosed s.1 s.2) =
        segClosed (stepMid D ε η (tailV x)) (stepPos D ε y) := by simp
    rw [hunion]
    intro p ⟨hp1, hp2⟩
    have hsub := segClosed_inter_subsingleton hnv1 hnv2 hsl_ne
    exact hsub ⟨hp1, hp2⟩ ⟨right_mem_segClosed _ _, left_mem_segClosed _ _⟩

lemma elbow_seg_vs_copy_seg {d : ℕ} (D : BalancedPLDrawing d) {ε η : ℝ} (hP : StepParams D ε η)
    {x1 y1 x2 y2 : Fin (d + 1) → Bool}
    (h10 : x1 0 ≠ y1 0) (ht1 : tailV x1 = tailV y1)
    (h20 : x2 0 = y2 0) (ha2 : (hypercube d).Adj (tailV x2) (tailV y2))
    {s1 s2 : Pt × Pt}
    (hs1 : s1 ∈ toSegs (stepPoly D ε η x1 y1))
    (hs2 : s2 ∈ toSegs (stepPoly D ε η x2 y2)) :
    Disjoint (segClosed s1.1 s1.2) (segClosed s2.1 s2.2) ∨
    (∃ z : Fin (d + 1) → Bool, (z = x1 ∨ z = y1) ∧ (z = x2 ∨ z = y2) ∧
      segClosed s1.1 s1.2 ∩ segClosed s2.1 s2.2 = {stepPos D ε z}) := by
  set u := tailV x1
  set u2 := tailV x2
  set v2 := tailV y2
  have hpoly1 : stepPoly D ε η x1 y1 = [stepPos D ε x1, stepMid D ε η u, stepPos D ε y1] := by
    unfold stepPoly; rw [if_neg h10]; split_ifs <;> rfl
  have hσ : sgnB (D.sigma u) = 1 ∨ sgnB (D.sigma u) = -1 := by cases D.sigma u <;> simp [sgnB]
  have hlen2 := D.poly_len u2 v2 ha2
  have hlen_s2 := toSegs_length _ hlen2
  have hpoly2_eq : stepPoly D ε η x2 y2 =
      if x2 0 then ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε else D.poly u2 v2 := by
    unfold stepPoly; rw [if_pos h20]
  rw [hpoly2_eq] at hs2
  -- Extract index i2 of s2
  have hex_i : ∃ (i : ℕ) (hi : i < (toSegs (D.poly u2 v2)).length),
      have hqi : i < (toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε)).length := by
        rw [toSegs_length _ (by rw [ribbonPts_length _ hlen2]; exact hlen2),
            ribbonPts_length _ hlen2, ← hlen_s2]; exact hi
      s2 = if x2 0 then (toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε))[i]'hqi
           else (toSegs (D.poly u2 v2))[i]'hi := by
    by_cases hx2 : x2 0 = true
    · rw [if_pos hx2] at hs2
      rw [List.mem_iff_getElem] at hs2
      rcases hs2 with ⟨i, hiq, rfl⟩
      have hi : i < (toSegs (D.poly u2 v2)).length := by
        rw [toSegs_length _ (by rw [ribbonPts_length _ hlen2]; exact hlen2),
            ribbonPts_length _ hlen2, ← hlen_s2] at hiq
        exact hiq
      exact ⟨i, hi, by simp [hx2]⟩
    · rw [if_neg hx2] at hs2
      rw [List.mem_iff_getElem] at hs2
      rcases hs2 with ⟨i, hi, rfl⟩
      exact ⟨i, hi, by simp [hx2]⟩
  rcases hex_i with ⟨i, hi, hs2_eq⟩
  have hqi : i < (toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε)).length := by
    rw [toSegs_length _ (by rw [ribbonPts_length _ hlen2]; exact hlen2),
        ribbonPts_length _ hlen2, ← hlen_s2]; exact hi
  set s2_0 := (toSegs (D.poly u2 v2))[i]'hi
  set q2 := (toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε))[i]'hqi
  -- Show segClosed s1.1 s1.2 ⊆ segClosed (D.pos u) (stepMid D ε η u) ∪ segClosed (stepMid D ε η u) (stepPos D ε (mkV true u))
  have hs1_sub : segClosed s1.1 s1.2 = segClosed (D.pos u) (stepMid D ε η u) ∨
      segClosed s1.1 s1.2 = segClosed (stepMid D ε η u) (stepPos D ε (mkV true u)) := by
    rw [hpoly1] at hs1
    simp only [toSegs, List.mem_cons, List.not_mem_nil, or_false] at hs1
    have hx_or : (stepPos D ε x1 = D.pos u ∧ stepPos D ε y1 = stepPos D ε (mkV true u)) ∨
        (stepPos D ε x1 = stepPos D ε (mkV true u) ∧ stepPos D ε y1 = D.pos u) := by
      cases hx : x1 0 <;> cases hy : y1 0
      · exact (h10 (by rw [hx, hy])).elim
      · left; simp [stepPos, hx, hy, u, mkV, tailV_mkV, ht1]
      · right; simp [stepPos, hx, hy, u, mkV, tailV_mkV, ht1]
      · exact (h10 (by rw [hx, hy])).elim
    rcases hs1 with rfl | rfl <;> rcases hx_or with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · left; rw [hx]
    · right; rw [hx, segClosed_symm]
    · right; rw [hy]
    · left; rw [hy, segClosed_symm]
  by_cases hmem : D.pos u ∈ segClosed s2_0.1 s2_0.2
  · -- u must be u2 or v2
    have hu_end : u = u2 ∨ u = v2 := by
      by_contra hnot
      push Not at hnot
      apply D.avoids u2 v2 ha2 u hnot.1 hnot.2
      simp only [polySet, mem_iUnion]
      exact ⟨s2_0, List.getElem_mem hi, hmem⟩
    set v' := if u = u2 then v2 else u2
    have hadj' : (hypercube d).Adj u v' := by
      by_cases hu : u = u2
      · rw [hu]; simpa [v', hu] using ha2
      · have hv : u = v2 := hu_end.resolve_left hu
        rw [hv]; simpa [v', hu] using ha2.symm
    have hsh := seg_at_shared_vertex D ha2 hu_end i hi hmem ε
    dsimp only at hsh
    set b := firstPt D.pos D.poly u v'
    set wb := (ribbonVecs (D.poly u v') (edgeSide D u v'))[1]'(by
      rw [ribbonVecs_length _ (D.poly_len u v' hadj')]; have := D.poly_len u v' hadj'; omega)
    set u1 := stepPos D ε (mkV true u)
    set b' : Pt := (b.1 + ε * wb.1, b.2 + ε * wb.2)
    have hu1_eq : u1 = ((D.pos u).1, (D.pos u).2 + ε * sgnB (D.sigma u)) := by
      simp [u1, stepPos, mkV, tailV_mkV]
    have helb0 := elbow_seg_incident (firstPt_ne_x D hadj') (elbowSide_pm D u) hσ
      hP.hε hP.hη (hP.hsteep u v' hadj')
    dsimp only at helb0
    have hz_in_1 : ∀ c : Bool, mkV c u = x1 ∨ mkV c u = y1 := by
      intro c
      cases hx : x1 0 <;> cases hy : y1 0 <;> cases c
      · exact (h10 (by rw [hx, hy])).elim
      · exact (h10 (by rw [hx, hy])).elim
      · left; rw [← mkV_eta x1, hx]
      · right; rw [← mkV_eta y1, hy, ← ht1]
      · right; rw [← mkV_eta y1, hy, ← ht1]
      · left; rw [← mkV_eta x1, hx]
      · exact (h10 (by rw [hx, hy])).elim
      · exact (h10 (by rw [hx, hy])).elim
    have hz_in_2 : mkV (x2 0) u = x2 ∨ mkV (x2 0) u = y2 := by
      rcases hu_end with hu | hu
      · left; conv_rhs => rw [← mkV_eta x2]
        exact congrArg (mkV (x2 0)) hu
      · right; conv_rhs => rw [← mkV_eta y2, ← h20]
        exact congrArg (mkV (x2 0)) hu
    by_cases hx2 : x2 0 = true
    · -- s2 = q2, apply elbow_seg_incident upside down at u1 with -sgnB (D.sigma u)
      have hs2_c : segClosed s2.1 s2.2 = segClosed u1 b' := by
        rw [hs2_eq, if_pos hx2, hu1_eq]; exact hsh.2.2.1
      have hlen' := D.poly_len u v' hadj'
      have h0' : 0 < (toSegs (D.poly u v')).length := by rw [toSegs_length _ hlen']; omega
      have hr' := (hP.hrib u v' hadj').2.1 0 h0'
      have hrf' := ribbon_first_seg_eq D hadj' ε
      dsimp only at hr'
      rw [hrf'.1, hrf'.2.1] at hr'
      have hu1b'_nv : u1.1 ≠ b'.1 := by rw [hu1_eq]; exact hr'.1
      have hu1b'_sl : slope u1 b' = slope (D.pos u) b := by rw [hu1_eq]; exact hr'.2.2
      have hσ_neg : -sgnB (D.sigma u) = 1 ∨ -sgnB (D.sigma u) = -1 := by
        rcases hσ with h | h <;> rw [h] <;> norm_num
      have helb1 := elbow_seg_incident hu1b'_nv (elbowSide_pm D u) hσ_neg
        hP.hε hP.hη (by rw [hu1b'_sl]; exact hP.hsteep u v' hadj')
      dsimp only at helb1
      have hv1_back : (u1.1, u1.2 + ε * -sgnB (D.sigma u)) = D.pos u := by
        rw [hu1_eq]; exact Prod.ext rfl (by ring)
      have hmid_back : (u1.1 + elbowSide D u * η, u1.2 + ε * -sgnB (D.sigma u) / 2) = stepMid D ε η u := by
        rw [hu1_eq]; unfold stepMid; exact Prod.ext rfl (by ring)
      rw [hv1_back, hmid_back] at helb1
      rw [hs2_c]
      rcases hs1_sub with h1 | h1
      · left; rw [h1, segClosed_symm]; exact helb1.2
      · right
        refine ⟨mkV true u, hz_in_1 true, by rw [← hx2]; exact hz_in_2, ?_⟩
        rw [h1, segClosed_symm]
        exact helb1.1
    · -- s2 = s2_0, directly use helb0
      have hx2f : x2 0 = false := Bool.eq_false_iff.mpr hx2
      have hs2_c : segClosed s2.1 s2.2 = segClosed (D.pos u) b := by
        rw [hs2_eq, if_neg hx2]; exact hsh.1
      rw [hs2_c]
      rcases hs1_sub with h1 | h1
      · right
        refine ⟨mkV false u, hz_in_1 false, by rw [← hx2f]; exact hz_in_2, ?_⟩
        have hp0 : stepPos D ε (mkV false u) = D.pos u := by simp [stepPos, mkV, tailV_mkV]
        rw [h1, hp0]; exact helb0.1
      · left
        rw [h1, hu1_eq]; exact helb0.2
  · -- D.pos u ∉ segClosed s2_0: use hP.hpt_clear
    left
    have hcl := hP.hpt_clear u2 v2 u ha2 i hi hmem
    dsimp only at hcl
    have hdisj_union : Disjoint (segClosed (D.pos u) (stepMid D ε η u) ∪
        segClosed (stepMid D ε η u) (stepPos D ε (mkV true u))) (segClosed s2.1 s2.2) := by
      rw [hs2_eq]
      split_ifs
      · exact hcl.2.2.2.2
      · exact hcl.2.2.2.1
    rcases hs1_sub with h1 | h1
    · rw [h1]; exact hdisj_union.mono_left subset_union_left
    · rw [h1]; exact hdisj_union.mono_left subset_union_right

lemma two_elbows_disjoint {d : ℕ} (D : BalancedPLDrawing d) {ε η : ℝ} (hP : StepParams D ε η)
    {x1 y1 x2 y2 : Fin (d + 1) → Bool}
    (h10 : x1 0 ≠ y1 0) (ht1 : tailV x1 = tailV y1)
    (h20 : x2 0 ≠ y2 0) (ht2 : tailV x2 = tailV y2)
    (hne : s(x1, y1) ≠ s(x2, y2))
    {s1 s2 : Pt × Pt}
    (hs1 : s1 ∈ toSegs (stepPoly D ε η x1 y1))
    (hs2 : s2 ∈ toSegs (stepPoly D ε η x2 y2)) :
    Disjoint (segClosed s1.1 s1.2) (segClosed s2.1 s2.2) := by
  set u1 := tailV x1; set u2 := tailV x2
  have hu_ne : u1 ≠ u2 := by
    intro heq; apply hne
    rw [Sym2.eq_iff]
    by_cases h : x1 0 = x2 0
    · left
      have hy : y1 0 = y2 0 := by cases hx1 : x1 0 <;> cases hy1 : y1 0 <;> cases hx2 : x2 0 <;> cases hy2 : y2 0 <;> simp_all
      refine ⟨by rw [← mkV_eta x1, ← mkV_eta x2, h]; exact congrArg (mkV _) heq,
              by rw [← mkV_eta y1, ← mkV_eta y2, hy, ← ht1, ← ht2]; exact congrArg (mkV _) heq⟩
    · right
      have h12 : x1 0 = y2 0 := by cases hx1 : x1 0 <;> cases hy1 : y1 0 <;> cases hx2 : x2 0 <;> cases hy2 : y2 0 <;> simp_all
      have h21 : y1 0 = x2 0 := by cases hx1 : x1 0 <;> cases hy1 : y1 0 <;> cases hx2 : x2 0 <;> cases hy2 : y2 0 <;> simp_all
      refine ⟨by rw [← mkV_eta x1, ← mkV_eta y2, h12, ← ht2]; exact congrArg (mkV _) heq,
              by rw [← mkV_eta y1, ← mkV_eta x2, h21, ← ht1]; exact congrArg (mkV _) heq⟩
  have hdist_elb : ∀ (x y : Fin (d + 1) → Bool) (h0 : x 0 ≠ y 0) (ht : tailV x = tailV y)
      (s : Pt × Pt), s ∈ toSegs (stepPoly D ε η x y) →
      ∀ p ∈ segClosed s.1 s.2, dist p (D.pos (tailV x)) ≤ ε := by
    intro x y h0 ht s hs p hp
    have hpoly : stepPoly D ε η x y = [stepPos D ε x, stepMid D ε η (tailV x), stepPos D ε y] := by
      unfold stepPoly; rw [if_neg h0]; split_ifs <;> rfl
    rw [hpoly] at hs
    simp only [toSegs, List.mem_cons, List.not_mem_nil, or_false] at hs
    have hσ : sgnB (D.sigma (tailV x)) = 1 ∨ sgnB (D.sigma (tailV x)) = -1 := by
      cases D.sigma (tailV x) <;> simp [sgnB]
    have hmem_u : p ∈ segClosed (D.pos (tailV x)) (stepMid D ε η (tailV x)) ∪
        segClosed (stepMid D ε η (tailV x)) ((D.pos (tailV x)).1, (D.pos (tailV x)).2 + ε * sgnB (D.sigma (tailV x))) := by
      rcases hs with rfl | rfl
      · cases hx : x 0
        · left; simp only [stepPos, hx, Bool.false_eq_true, ↓reduceIte] at hp; exact hp
        · right; simp only [stepPos, hx, ↓reduceIte] at hp; rw [segClosed_symm]; exact hp
      · cases hy : y 0
        · left; simp only [stepPos, hy, Bool.false_eq_true, ↓reduceIte, ← ht] at hp
          rw [segClosed_symm]; exact hp
        · right; simp only [stepPos, hy, ↓reduceIte, ← ht] at hp; exact hp
    exact segPt_elbow_dist_le (elbowSide_pm D (tailV x)) hσ hP.hε.le hP.hη.le hP.hηε.le p hmem_u
  rw [Set.disjoint_left]
  intro p hp1 hp2
  have d1 := hdist_elb x1 y1 h10 ht1 s1 hs1 p hp1
  have d2 := hdist_elb x2 y2 h20 ht2 s2 hs2 p hp2
  have hsep := hP.hvert_sep u1 u2 hu_ne
  have htri := dist_triangle (D.pos u1) p (D.pos u2)
  rw [dist_comm (D.pos u1) p] at htri
  linarith [hP.hε]

lemma mul_pos_of_sgnR_eq {a b a' b' : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : sgnR a' = sgnR a) (h2 : sgnR b' = sgnR b) (hpos : a' * b' > 0) :
    a * b > 0 := by
  unfold sgnR at h1 h2
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;> rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
  · exact mul_pos_of_neg_of_neg ha_neg hb_neg
  · exfalso
    rw [if_neg (not_lt.mpr ha_neg.le)] at h1
    rw [if_pos hb_pos] at h2
    split_ifs at h1 h2 <;> nlinarith
  · exfalso
    rw [if_pos ha_pos] at h1
    rw [if_neg (not_lt.mpr hb_neg.le)] at h2
    split_ifs at h1 h2 <;> nlinarith
  · exact mul_pos ha_pos hb_pos

lemma mul_neg_of_sgnR_eq {a b a' b' : ℝ} (ha' : a' ≠ 0) (hb' : b' ≠ 0)
    (h1 : sgnR a' = sgnR a) (h2 : sgnR b' = sgnR b) (hneg : a * b < 0) :
    a' * b' < 0 := by
  unfold sgnR at h1 h2
  rcases lt_or_gt_of_ne ha' with ha_neg | ha_pos <;> rcases lt_or_gt_of_ne hb' with hb_neg | hb_pos
  · exfalso
    rw [if_neg (not_lt.mpr ha_neg.le)] at h1
    rw [if_neg (not_lt.mpr hb_neg.le)] at h2
    split_ifs at h1 h2 <;> nlinarith
  · exact mul_neg_of_neg_of_pos ha_neg hb_pos
  · exact mul_neg_of_pos_of_neg ha_pos hb_neg
  · exfalso
    rw [if_pos ha_pos] at h1
    rw [if_pos hb_pos] at h2
    split_ifs at h1 h2 <;> nlinarith

lemma seg_slope_at_shared_vertex {d : ℕ} (D : BalancedPLDrawing d) {u v w : Fin d → Bool}
    (hadj : (hypercube d).Adj u v) (hw : w = u ∨ w = v)
    (i : ℕ) (hi : i < (toSegs (D.poly u v)).length)
    (hmem : D.pos w ∈ segClosed ((toSegs (D.poly u v))[i]'hi).1 ((toSegs (D.poly u v))[i]'hi).2) :
    slope ((toSegs (D.poly u v))[i]'hi).1 ((toSegs (D.poly u v))[i]'hi).2 =
      slope (D.pos w) (firstPt D.pos D.poly w (if w = u then v else u)) := by
  by_cases hwu : w = u
  · have hi0 := (poly_seg_contains_endpoint_only_at_ends D hadj i hi).1 (hwu ▸ hmem)
    subst hi0
    rw [if_pos hwu, hwu, (ribbon_first_seg_eq D hadj 0).1]
  · have hwv : w = v := hw.resolve_left hwu
    have hil := (poly_seg_contains_endpoint_only_at_ends D hadj i hi).2 (hwv ▸ hmem)
    rw [if_neg hwu, hwv]
    have hrev := D.poly_symm u v hadj
    have h0' : 0 < (toSegs (D.poly v u)).length := by rw [hrev, toSegs_reverse]; simp; omega
    have hs_sw : (toSegs (D.poly u v))[i]'hi = ((toSegs (D.poly v u))[0]'h0').swap := by
      have : (toSegs (D.poly v u))[0]'h0' =
          ((toSegs (D.poly u v)).reverse.map Prod.swap)[0]'(by rw [← toSegs_reverse, ← hrev]; exact h0') := by
        simp [hrev, toSegs_reverse]
      rw [this]; simp only [List.getElem_map, List.getElem_reverse, Nat.sub_zero, Prod.swap_swap]
      have hidx : (toSegs (D.poly u v)).length - 1 = i := by omega
      simp only [hidx]
    rw [hs_sw, (ribbon_first_seg_eq D hadj.symm 0).1, Prod.fst_swap, Prod.snd_swap, slope_symm]

lemma step_balanced {d : ℕ} (D : BalancedPLDrawing d) {ε η : ℝ} (hP : StepParams D ε η)
    (x : Fin (d + 1) → Bool) :
    leftDeg (stepPos D ε) (stepPoly D ε η) x = (d + 1) / 2 ∨
    rightDeg (stepPos D ε) (stepPoly D ε η) x = (d + 1) / 2 := by
  classical
  set u := tailV x
  let L0 := Finset.univ.filter fun v : Fin d → Bool =>
    (hypercube d).Adj u v ∧ (firstPt D.pos D.poly u v).1 < (D.pos u).1
  let R0 := Finset.univ.filter fun v : Fin d → Bool =>
    (hypercube d).Adj u v ∧ (D.pos u).1 < (firstPt D.pos D.poly u v).1
  let L1 := Finset.univ.filter fun y : Fin (d + 1) → Bool =>
    (hypercube (d + 1)).Adj x y ∧ (firstPt (stepPos D ε) (stepPoly D ε η) x y).1 < (stepPos D ε x).1
  let R1 := Finset.univ.filter fun y : Fin (d + 1) → Bool =>
    (hypercube (d + 1)).Adj x y ∧ (stepPos D ε x).1 < (firstPt (stepPos D ε) (stepPoly D ε η) x y).1
  let elb : Fin (d + 1) → Bool := mkV (!(x 0)) u
  have helb_adj : (hypercube (d + 1)).Adj x elb := by
    rw [hypercube_adj_succ_iff]; right
    exact ⟨by simp [elb, mkV], by funext i; rfl⟩
  have helb_dx : (firstPt (stepPos D ε) (stepPoly D ε η) x elb).1 - (stepPos D ε x).1 =
      elbowSide D u * η := by
    have h := step_firstPt_elbow D hP (x := x) (y := elb) (by simp [elb, mkV])
    rw [h.1]; exact h.2.1
  have hmk_inj : Function.Injective (mkV (d := d) (x 0)) := by
    intro a b h
    have := congrArg tailV h
    simpa [tailV_mkV] using this
  have helb_not_img : ∀ S : Finset (Fin d → Bool), elb ∉ S.image (mkV (x 0)) := by
    intro S hmem
    rcases Finset.mem_image.mp hmem with ⟨v, _, hv⟩
    have := congrFun hv 0
    simp [elb, mkV] at this
  have hL_char : ∀ y : Fin (d + 1) → Bool, y ∈ L1 ↔
      y ∈ L0.image (mkV (x 0)) ∨ (y = elb ∧ elbowSide D u = -1) := by
    intro y
    simp only [L1, L0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hadj, hlt⟩
      rw [hypercube_adj_succ_iff] at hadj
      rcases hadj with ⟨h0, hadj'⟩ | ⟨h0, htail⟩
      · left
        change (hypercube d).Adj (tailV x) (tailV y) at hadj'
        refine ⟨tailV y, ⟨hadj', ?_⟩, by rw [h0, mkV_eta]⟩
        have hs := (step_firstPt_same_copy D hP h0 hadj').2.1
        unfold sgnR at hs
        split_ifs at hs with h1 h2
        · linarith
        · linarith
        · linarith
        · exact lt_of_le_of_ne (by linarith) (firstPt_ne_x D hadj').symm
      · right
        change tailV x = tailV y at htail
        have hy_eq : y = elb := by
          rw [← mkV_eta y]
          have hy0 : y 0 = !(x 0) := by cases hx : x 0 <;> cases hy : y 0 <;> simp_all
          simp [elb, hy0, ← htail, u]
        subst hy_eq
        refine ⟨rfl, ?_⟩
        rcases elbowSide_pm D u with h | h
        · exfalso; rw [h, one_mul] at helb_dx; linarith [hP.hη]
        · exact h
    · rintro (⟨v, ⟨hadj', hlt⟩, rfl⟩ | ⟨rfl, hes⟩)
      · have hadj : (hypercube (d + 1)).Adj x (mkV (x 0) v) := by
          rw [hypercube_adj_succ_iff]; left
          exact ⟨rfl, hadj'⟩
        refine ⟨hadj, ?_⟩
        have hs := step_firstPt_same_copy D hP (x := x) (y := mkV (x 0) v) rfl hadj'
        have hs2 := hs.2.1
        simp only [tailV_mkV] at hs2
        unfold sgnR at hs2
        split_ifs at hs2 with h1 h2
        · linarith
        · linarith
        · linarith
        · exact lt_of_le_of_ne (by linarith) hs.1.symm
      · refine ⟨helb_adj, ?_⟩
        rw [hes] at helb_dx; linarith [hP.hη]
  have hR_char : ∀ y : Fin (d + 1) → Bool, y ∈ R1 ↔
      y ∈ R0.image (mkV (x 0)) ∨ (y = elb ∧ elbowSide D u = 1) := by
    intro y
    simp only [R1, R0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hadj, hgt⟩
      rw [hypercube_adj_succ_iff] at hadj
      rcases hadj with ⟨h0, hadj'⟩ | ⟨h0, htail⟩
      · left
        change (hypercube d).Adj (tailV x) (tailV y) at hadj'
        refine ⟨tailV y, ⟨hadj', ?_⟩, by rw [h0, mkV_eta]⟩
        have hs := (step_firstPt_same_copy D hP h0 hadj').2.1
        unfold sgnR at hs
        split_ifs at hs with h1 h2
        · linarith
        · linarith
        · linarith
        · linarith
      · right
        change tailV x = tailV y at htail
        have hy_eq : y = elb := by
          rw [← mkV_eta y]
          have hy0 : y 0 = !(x 0) := by cases hx : x 0 <;> cases hy : y 0 <;> simp_all
          simp [elb, hy0, ← htail, u]
        subst hy_eq
        refine ⟨rfl, ?_⟩
        rcases elbowSide_pm D u with h | h
        · exact h
        · exfalso; rw [h] at helb_dx; linarith [hP.hη]
    · rintro (⟨v, ⟨hadj', hgt⟩, rfl⟩ | ⟨rfl, hes⟩)
      · have hadj : (hypercube (d + 1)).Adj x (mkV (x 0) v) := by
          rw [hypercube_adj_succ_iff]; left
          exact ⟨rfl, hadj'⟩
        refine ⟨hadj, ?_⟩
        have hs := (step_firstPt_same_copy D hP (x := x) (y := mkV (x 0) v) rfl hadj').2.1
        simp only [tailV_mkV] at hs
        unfold sgnR at hs
        split_ifs at hs with h1 h2
        · linarith
        · linarith
        · linarith
        · linarith
      · refine ⟨helb_adj, ?_⟩
        rw [hes, one_mul] at helb_dx; linarith [hP.hη]
  have hL0 : L0.card = leftDeg D.pos D.poly u := by simp [L0, leftDeg]
  have hR0 : R0.card = rightDeg D.pos D.poly u := by simp [R0, rightDeg]
  have hL1 : L1.card = leftDeg (stepPos D ε) (stepPoly D ε η) x := by simp [L1, leftDeg]
  have hR1 : R1.card = rightDeg (stepPos D ε) (stepPoly D ε η) x := by simp [R1, rightDeg]
  have hsum := leftDeg_add_rightDeg D u
  have hbal := D.balanced u
  by_cases hle : leftDeg D.pos D.poly u ≤ rightDeg D.pos D.poly u
  · have hes : elbowSide D u = -1 := if_pos hle
    have hL1_eq : L1 = insert elb (L0.image (mkV (x 0))) := by
      ext y; rw [hL_char, Finset.mem_insert]; simp [hes, or_comm]
    have hR1_eq : R1 = R0.image (mkV (x 0)) := by
      ext y; rw [hR_char]; simp [hes]; norm_num
    have hL1c : leftDeg (stepPos D ε) (stepPoly D ε η) x = leftDeg D.pos D.poly u + 1 := by
      rw [← hL1, hL1_eq, Finset.card_insert_of_notMem (helb_not_img L0),
          Finset.card_image_of_injective _ hmk_inj, hL0]
    have hR1c : rightDeg (stepPos D ε) (stepPoly D ε η) x = rightDeg D.pos D.poly u := by
      rw [← hR1, hR1_eq, Finset.card_image_of_injective _ hmk_inj, hR0]
    omega
  · have hes : elbowSide D u = 1 := if_neg hle
    have hL1_eq : L1 = L0.image (mkV (x 0)) := by
      ext y; rw [hL_char]; simp [hes]; norm_num
    have hR1_eq : R1 = insert elb (R0.image (mkV (x 0))) := by
      ext y; rw [hR_char, Finset.mem_insert]; simp [hes, or_comm]
    have hL1c : leftDeg (stepPos D ε) (stepPoly D ε η) x = leftDeg D.pos D.poly u := by
      rw [← hL1, hL1_eq, Finset.card_image_of_injective _ hmk_inj, hL0]
    have hR1c : rightDeg (stepPos D ε) (stepPoly D ε η) x = rightDeg D.pos D.poly u + 1 := by
      rw [← hR1, hR1_eq, Finset.card_insert_of_notMem (helb_not_img R0),
          Finset.card_image_of_injective _ hmk_inj, hR0]
    omega

set_option maxHeartbeats 600000 in
noncomputable def mkStepDrawing {d : ℕ} (D : BalancedPLDrawing d) {ε η : ℝ}
    (hP : StepParams D ε η) : BalancedPLDrawing (d + 1) where
  pos := stepPos D ε
  pos_inj := stepPos_inj D hP
  sigma := stepSigma D
  poly := stepPoly D ε η
  poly_len := fun _ _ h => stepPoly_len D ε η h
  poly_head := fun _ _ h => stepPoly_head D ε η h
  poly_last := fun _ _ h => stepPoly_last D ε η h
  poly_symm := fun _ _ h => stepPoly_symm D ε η h
  nonvert := fun x y hadj s hs => by
    rw [hypercube_adj_succ_iff] at hadj
    rcases hadj with ⟨h0, hadj'⟩ | ⟨h0, htail⟩
    · change (hypercube d).Adj (tailV x) (tailV y) at hadj'
      unfold stepPoly at hs; rw [if_pos h0] at hs
      by_cases hx : x 0 = true
      · rw [if_pos hx] at hs
        rw [List.mem_iff_getElem] at hs
        rcases hs with ⟨i, hqi, rfl⟩
        have hlen := D.poly_len _ _ hadj'
        have hi : i < (toSegs (D.poly (tailV x) (tailV y))).length := by
          rw [toSegs_length _ (by rw [ribbonPts_length _ hlen]; exact hlen),
              ribbonPts_length _ hlen, ← toSegs_length _ hlen] at hqi
          exact hqi
        exact ((hP.hrib _ _ hadj').2.1 i hi).1
      · rw [if_neg hx] at hs
        exact D.nonvert _ _ hadj' s hs
    · exact (elbow_poly_props D hP h0 htail).1 s hs
  nonpar_adj := fun x y hadj => by
    rw [hypercube_adj_succ_iff] at hadj
    rcases hadj with ⟨h0, hadj'⟩ | ⟨h0, htail⟩
    · change (hypercube d).Adj (tailV x) (tailV y) at hadj'
      unfold stepPoly; rw [if_pos h0]
      split_ifs
      · exact (hP.hrib _ _ hadj').2.2.1
      · exact D.nonpar_adj _ _ hadj'
    · exact (elbow_poly_props D hP h0 htail).2.1
  simple := fun x y hadj => by
    rw [hypercube_adj_succ_iff] at hadj
    rcases hadj with ⟨h0, hadj'⟩ | ⟨h0, htail⟩
    · change (hypercube d).Adj (tailV x) (tailV y) at hadj'
      unfold stepPoly; rw [if_pos h0]
      split_ifs
      · exact (hP.hrib _ _ hadj').2.2.2.1
      · exact D.simple _ _ hadj'
    · exact (elbow_poly_props D hP h0 htail).2.2
  avoids := fun x y hadj z hzx hzy hmem => by
    rw [hypercube_adj_succ_iff] at hadj
    rcases hadj with ⟨h0, hadj'⟩ | ⟨h0, htail⟩
    · change (hypercube d).Adj (tailV x) (tailV y) at hadj'
      set u := tailV x; set v := tailV y; set w := tailV z
      simp only [polySet, mem_iUnion] at hmem
      rcases hmem with ⟨s, hs, hp⟩
      have hlen := D.poly_len u v hadj'
      have hlen_s := toSegs_length _ hlen
      unfold stepPoly at hs; rw [if_pos h0] at hs
      have hex_i : ∃ (i : ℕ) (hi : i < (toSegs (D.poly u v)).length),
          have hqi : i < (toSegs (ribbonPts (D.poly u v) (edgeSide D u v) ε)).length := by
            rw [toSegs_length _ (by rw [ribbonPts_length _ hlen]; exact hlen),
                ribbonPts_length _ hlen, ← hlen_s]; exact hi
          s = if x 0 then (toSegs (ribbonPts (D.poly u v) (edgeSide D u v) ε))[i]'hqi
              else (toSegs (D.poly u v))[i]'hi := by
        by_cases hx : x 0 = true
        · rw [if_pos hx] at hs; rw [List.mem_iff_getElem] at hs
          rcases hs with ⟨i, hqi, rfl⟩
          have hi : i < (toSegs (D.poly u v)).length := by
            rw [toSegs_length _ (by rw [ribbonPts_length _ hlen]; exact hlen),
                ribbonPts_length _ hlen, ← hlen_s] at hqi; exact hqi
          exact ⟨i, hi, by intro hqi'; rw [if_pos hx]⟩
        · rw [if_neg hx] at hs; rw [List.mem_iff_getElem] at hs
          rcases hs with ⟨i, hi, rfl⟩
          exact ⟨i, hi, by intro hqi'; rw [if_neg hx]⟩
      rcases hex_i with ⟨i, hi, hs_eq⟩
      set s0 := (toSegs (D.poly u v))[i]'hi
      by_cases hmem0 : D.pos w ∈ segClosed s0.1 s0.2
      · -- w must be u or v
        have hw_end : w = u ∨ w = v := by
          by_contra hnot; push Not at hnot
          apply D.avoids u v hadj' w hnot.1 hnot.2
          simp only [polySet, mem_iUnion]; exact ⟨s0, List.getElem_mem hi, hmem0⟩
        -- Since z ≠ x and z ≠ y, we must have z 0 ≠ x 0
        have hz0 : z 0 ≠ x 0 := by
          intro heq
          rcases hw_end with hw | hw
          · exact hzx (by rw [← mkV_eta z, ← mkV_eta x, heq]; exact congrArg (mkV _) hw)
          · exact hzy (by rw [← mkV_eta z, ← mkV_eta y, heq, h0]; exact congrArg (mkV _) hw)
        have hsh := seg_at_shared_vertex D hadj' hw_end i hi hmem0 ε
        dsimp only at hsh
        set v' := if w = u then v else u
        have hadj_w : (hypercube d).Adj w v' := by
          by_cases hwu : w = u
          · rw [hwu]; simpa [v', hwu] using hadj'
          · have hwv : w = v := hw_end.resolve_left hwu
            rw [hwv]; simpa [v', hwu] using hadj'.symm
        have hσne : sgnB (D.sigma w) ≠ 0 := by cases D.sigma w <;> norm_num [sgnB]
        by_cases hx : x 0 = true
        · have hzf : z 0 = false := by cases hz : z 0 <;> simp_all
          have hzpos : stepPos D ε z = D.pos w := by simp [stepPos, hzf, w]
          rw [hs_eq, if_pos hx, hzpos] at hp
          rw [hsh.2.2.1] at hp
          have hlen_w := D.poly_len w v' hadj_w
          have h0_w : 0 < (toSegs (D.poly w v')).length := by rw [toSegs_length _ hlen_w]; omega
          have hr_w := (hP.hrib w v' hadj_w).2.1 0 h0_w
          have hrf_w := ribbon_first_seg_eq D hadj_w ε
          dsimp only at hr_w; rw [hrf_w.1, hrf_w.2.1] at hr_w
          have hback : (((D.pos w).1, (D.pos w).2 + ε * sgnB (D.sigma w)).1,
              ((D.pos w).1, (D.pos w).2 + ε * sgnB (D.sigma w)).2 + ε * (-sgnB (D.sigma w))) = D.pos w :=
            Prod.ext rfl (by ring)
          exact segClosed_notMem_vert_shift hr_w.1 (neg_ne_zero.mpr hσne) hP.hε.ne' (by rw [hback]; exact hp)
        · have hzt : z 0 = true := by cases hz : z 0 <;> simp_all
          have hzpos : stepPos D ε z = ((D.pos w).1, (D.pos w).2 + ε * sgnB (D.sigma w)) := by
            simp [stepPos, hzt, w]
          rw [hs_eq, if_neg hx, hzpos, hsh.1] at hp
          exact segClosed_notMem_vert_shift (firstPt_ne_x D hadj_w) hσne hP.hε.ne' hp
      · have hcl := hP.hpt_clear u v w hadj' i hi hmem0
        dsimp only at hcl
        rw [hs_eq] at hp
        have hzpos : stepPos D ε z = D.pos w ∨ stepPos D ε z = stepPos D ε (mkV true w) := by
          cases hz : z 0
          · left; simp [stepPos, hz, w]
          · right; simp [stepPos, hz, w, mkV, tailV_mkV]
        rcases hzpos with hzp | hzp <;> rw [hzp] at hp
        · by_cases hx : x 0 = true
          · rw [if_pos hx] at hp; exact hcl.1 hp
          · rw [if_neg hx] at hp; exact hmem0 hp
        · by_cases hx : x 0 = true
          · rw [if_pos hx] at hp; exact hcl.2.2.1 hp
          · rw [if_neg hx] at hp; exact hcl.2.1 hp
    · -- Elbow edge at u = tailV x = tailV y: z ≠ x, z ≠ y implies tailV z ≠ u
      change tailV x = tailV y at htail
      set u := tailV x
      have hwu : tailV z ≠ u := by
        intro heq
        cases hz : z 0 <;> cases hx : x 0 <;> cases hy : y 0
        · exact hzx (by rw [← mkV_eta z, ← mkV_eta x, hz, hx, heq])
        · exact hzx (by rw [← mkV_eta z, ← mkV_eta x, hz, hx, heq])
        · exact hzy (by rw [← mkV_eta z, ← mkV_eta y, hz, hy, ← htail, heq])
        · exact h0 (by rw [hx, hy])
        · exact h0 (by rw [hx, hy])
        · exact hzy (by rw [← mkV_eta z, ← mkV_eta y, hz, hy, ← htail, heq])
        · exact hzx (by rw [← mkV_eta z, ← mkV_eta x, hz, hx, heq])
        · exact hzx (by rw [← mkV_eta z, ← mkV_eta x, hz, hx, heq])
      have hpoly : stepPoly D ε η x y = [stepPos D ε x, stepMid D ε η u, stepPos D ε y] := by
        unfold stepPoly; rw [if_neg h0]; split_ifs <;> rfl
      have hσ : sgnB (D.sigma u) = 1 ∨ sgnB (D.sigma u) = -1 := by cases D.sigma u <;> simp [sgnB]
      have hdist_u : dist (stepPos D ε z) (D.pos u) ≤ ε := by
        rw [hpoly] at hmem
        simp only [polySet, toSegs, mem_iUnion, List.mem_cons, List.not_mem_nil, or_false] at hmem
        have hmem_u : stepPos D ε z ∈ segClosed (D.pos u) (stepMid D ε η u) ∪
            segClosed (stepMid D ε η u) ((D.pos u).1, (D.pos u).2 + ε * sgnB (D.sigma u)) := by
          rcases hmem with ⟨s, rfl | rfl, hp⟩
          · cases hx : x 0
            · left; have hpx : stepPos D ε x = D.pos u := by simp [stepPos, hx, u]
              rwa [hpx] at hp
            · right; have hpx : stepPos D ε x = ((D.pos u).1, (D.pos u).2 + ε * sgnB (D.sigma u)) := by simp [stepPos, hx, u]
              rw [hpx, segClosed_symm] at hp; exact hp
          · cases hy : y 0
            · left; have hpy : stepPos D ε y = D.pos u := by simp [stepPos, hy, ← htail, u]
              rw [hpy, segClosed_symm] at hp; exact hp
            · right; have hpy : stepPos D ε y = ((D.pos u).1, (D.pos u).2 + ε * sgnB (D.sigma u)) := by simp [stepPos, hy, ← htail, u]
              rwa [hpy] at hp
        exact segPt_elbow_dist_le (elbowSide_pm D u) hσ hP.hε.le hP.hη.le hP.hηε.le _ hmem_u
      have hdist_z := stepPos_dist_le D hP.hε.le z
      have hsep := hP.hvert_sep (tailV z) u hwu
      have htri := dist_triangle (D.pos (tailV z)) (stepPos D ε z) (D.pos u)
      rw [dist_comm (D.pos (tailV z)) (stepPos D ε z)] at htri
      linarith [hP.hε]
  distinct_slopes := fun x y1 y2 ha1 ha2 hne hsame => by
    rw [hypercube_adj_succ_iff] at ha1 ha2
    rcases ha1 with ⟨h10, ha1'⟩ | ⟨h10, ht1⟩ <;> rcases ha2 with ⟨h20, ha2'⟩ | ⟨h20, ht2⟩
    · change (hypercube d).Adj (tailV x) (tailV y1) at ha1'
      change (hypercube d).Adj (tailV x) (tailV y2) at ha2'
      have h1 := step_firstPt_same_copy D hP h10 ha1'
      have h2 := step_firstPt_same_copy D hP h20 ha2'
      have htne : tailV y1 ≠ tailV y2 := fun h => hne (by rw [← mkV_eta y1, ← mkV_eta y2, ← h10, ← h20, h])
      have hsame' : ((firstPt D.pos D.poly (tailV x) (tailV y1)).1 - (D.pos (tailV x)).1) *
          ((firstPt D.pos D.poly (tailV x) (tailV y2)).1 - (D.pos (tailV x)).1) > 0 :=
        mul_pos_of_sgnR_eq (sub_ne_zero.mpr (firstPt_ne_x D ha1').symm)
          (sub_ne_zero.mpr (firstPt_ne_x D ha2').symm) h1.2.1 h2.2.1 hsame
      rw [h1.2.2, h2.2.2]
      exact D.distinct_slopes (tailV x) (tailV y1) (tailV y2) ha1' ha2' htne hsame'
    · change (hypercube d).Adj (tailV x) (tailV y1) at ha1'
      have h1 := step_firstPt_same_copy D hP h10 ha1'
      have h2 := step_firstPt_elbow D hP h20
      intro heq
      have habs : |slope (stepPos D ε x) (firstPt (stepPos D ε) (stepPoly D ε η) x y1)| =
          |slope (stepPos D ε x) (firstPt (stepPos D ε) (stepPoly D ε η) x y2)| := congrArg abs heq
      rw [h1.2.2, h2.1, h2.2.2] at habs
      have hst := hP.hsteep (tailV x) (tailV y1) ha1'
      have hlt : |slope (D.pos (tailV x)) (firstPt D.pos D.poly (tailV x) (tailV y1))| < (ε / 2) / η := by
        rw [lt_div_iff₀ hP.hη]; nlinarith [hP.hη]
      linarith
    · change (hypercube d).Adj (tailV x) (tailV y2) at ha2'
      have h1 := step_firstPt_elbow D hP h10
      have h2 := step_firstPt_same_copy D hP h20 ha2'
      intro heq
      have habs : |slope (stepPos D ε x) (firstPt (stepPos D ε) (stepPoly D ε η) x y1)| =
          |slope (stepPos D ε x) (firstPt (stepPos D ε) (stepPoly D ε η) x y2)| := congrArg abs heq
      rw [h1.1, h1.2.2, h2.2.2] at habs
      have hst := hP.hsteep (tailV x) (tailV y2) ha2'
      have hlt : |slope (D.pos (tailV x)) (firstPt D.pos D.poly (tailV x) (tailV y2))| < (ε / 2) / η := by
        rw [lt_div_iff₀ hP.hη]; nlinarith [hP.hη]
      linarith
    · exfalso
      change tailV x = tailV y1 at ht1
      change tailV x = tailV y2 at ht2
      apply hne
      have hy0 : y1 0 = y2 0 := by cases hx : x 0 <;> cases h1 : y1 0 <;> cases h2 : y2 0 <;> simp_all
      rw [← mkV_eta y1, ← mkV_eta y2, hy0, ← ht1, ← ht2]
  balanced := fun x => step_balanced D hP x
  sigma_compat := fun x y hadj => by
    rw [hypercube_adj_succ_iff] at hadj
    rcases hadj with ⟨h0, hadj'⟩ | ⟨h0, htail⟩
    · change (hypercube d).Adj (tailV x) (tailV y) at hadj'
      have h1 := (step_firstPt_same_copy D hP h0 hadj').2.1
      have h2 := (step_firstPt_same_copy D hP h0.symm hadj'.symm).2.1
      rw [h1, h2, D.sigma_compat _ _ hadj']
      unfold stepSigma
      rw [← h0]
      split_ifs
      · rw [sgnB_not, sgnB_not]; ring
      · rfl
    · change tailV x = tailV y at htail
      have h1 := step_firstPt_elbow D hP h0
      have h2 := step_firstPt_elbow D hP h0.symm
      rw [h1.1, h2.1, h1.2.1, h2.2.1, ← htail]
      have hsq : sgnR (elbowSide D (tailV x) * η) * sgnR (elbowSide D (tailV x) * η) = 1 := by
        unfold sgnR; split_ifs <;> norm_num
      rw [hsq]
      unfold stepSigma
      rw [← htail]
      cases hx : x 0 <;> cases hy : y 0
      · exact (h0 (by rw [hx, hy])).elim
      · simp [sgnB_not, sgnB_sq]
      · simp [sgnB_not, sgnB_sq]
      · exact (h0 (by rw [hx, hy])).elim
  clean_inter := fun x1 y1 x2 y2 ha1 ha2 hne s1 hs1 s2 hs2 => by
    rw [hypercube_adj_succ_iff] at ha1 ha2
    rcases ha1 with ⟨h10, ha1'⟩ | ⟨h10, ht1⟩ <;> rcases ha2 with ⟨h20, ha2'⟩ | ⟨h20, ht2⟩
    · -- Both copy edges
      change (hypercube d).Adj (tailV x1) (tailV y1) at ha1'
      change (hypercube d).Adj (tailV x2) (tailV y2) at ha2'
      set u1 := tailV x1; set v1 := tailV y1; set u2 := tailV x2; set v2 := tailV y2
      have hlen1 := D.poly_len u1 v1 ha1'; have hlen2 := D.poly_len u2 v2 ha2'
      have hlen_s1 := toSegs_length _ hlen1; have hlen_s2 := toSegs_length _ hlen2
      have hpoly1 : stepPoly D ε η x1 y1 = if x1 0 then ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε else D.poly u1 v1 := by
        unfold stepPoly; rw [if_pos h10]
      have hpoly2 : stepPoly D ε η x2 y2 = if x2 0 then ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε else D.poly u2 v2 := by
        unfold stepPoly; rw [if_pos h20]
      rw [hpoly1] at hs1; rw [hpoly2] at hs2
      by_cases hsame_e : s(u1, v1) = s(u2, v2)
      · -- Same underlying edge: must be opposite copies (x1 0 ≠ x2 0)
        left
        have hdiff_c : x1 0 ≠ x2 0 := by
          intro heq
          apply hne
          rw [Sym2.eq_iff] at hsame_e ⊢
          rcases hsame_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨by rw [← mkV_eta x1, ← mkV_eta x2, heq]; exact congrArg (mkV _) h1,
                         by rw [← mkV_eta y1, ← mkV_eta y2, ← h10, ← h20, heq]; exact congrArg (mkV _) h2⟩
          · right; exact ⟨by rw [← mkV_eta x1, ← mkV_eta y2, ← h20, heq]; exact congrArg (mkV _) h1,
                          by rw [← mkV_eta y1, ← mkV_eta x2, ← h10, heq]; exact congrArg (mkV _) h2⟩
        have hseg_eq : ∀ b : Bool,
            toSegs (if b then ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε else D.poly u2 v2) =
            toSegs (if b then ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε else D.poly u1 v1) ∨
            toSegs (if b then ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε else D.poly u2 v2) =
            (toSegs (if b then ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε else D.poly u1 v1)).reverse.map Prod.swap := by
          intro b
          rw [Sym2.eq_iff] at hsame_e
          rcases hsame_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; rw [h1, h2]
          · right
            rw [← h1, ← h2]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, D.poly_symm u1 v1 ha1', toSegs_reverse]
            · simp only [↓reduceIte, D.poly_symm u1 v1 ha1', edgeSide_symm D ha1',
                ribbonPts_reverse (D.poly u1 v1) hlen1 (D.nonvert u1 v1 ha1') _ ε, toSegs_reverse]
        have hdisj_all := (hP.hrib u1 v1 ha1').2.2.2.2
        cases hx1 : x1 0 <;> cases hx2 : x2 0
        · exact (hdiff_c (by rw [hx1, hx2])).elim
        · rw [if_neg (by simp [hx1])] at hs1
          rw [hx2] at hs2
          rcases hseg_eq true with heq | heq
          · rw [heq] at hs2; exact hdisj_all s1 hs1 s2 hs2
          · rw [heq] at hs2
            rcases List.mem_map.mp hs2 with ⟨t, ht, rfl⟩
            rw [Prod.fst_swap, Prod.snd_swap, ← segClosed_symm (a := t.2) (b := t.1)]
            exact hdisj_all s1 hs1 t (List.mem_reverse.mp ht)
        · rw [if_pos hx1] at hs1
          rw [hx2] at hs2
          rcases hseg_eq false with heq | heq
          · rw [heq] at hs2; exact (hdisj_all s2 hs2 s1 hs1).symm
          · rw [heq] at hs2
            rcases List.mem_map.mp hs2 with ⟨t, ht, rfl⟩
            rw [Prod.fst_swap, Prod.snd_swap, ← segClosed_symm (a := t.2) (b := t.1)]
            exact (hdisj_all t (List.mem_reverse.mp ht) s1 hs1).symm
        · exact (hdiff_c (by rw [hx1, hx2])).elim
      · -- Distinct underlying edges: use D.clean_inter and hP.hpair
        have hex1 : ∃ (i1 : ℕ) (hi1 : i1 < (toSegs (D.poly u1 v1)).length),
            have hqi1 : i1 < (toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε)).length := by
              rw [toSegs_length _ (by rw [ribbonPts_length _ hlen1]; exact hlen1), ribbonPts_length _ hlen1, ← hlen_s1]; exact hi1
            s1 = if x1 0 then (toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε))[i1]'hqi1
                 else (toSegs (D.poly u1 v1))[i1]'hi1 := by
          by_cases hx1 : x1 0 = true
          · rw [if_pos hx1] at hs1; rw [List.mem_iff_getElem] at hs1
            rcases hs1 with ⟨i, hqi, rfl⟩
            have hi : i < (toSegs (D.poly u1 v1)).length := by
              rw [toSegs_length _ (by rw [ribbonPts_length _ hlen1]; exact hlen1), ribbonPts_length _ hlen1, ← hlen_s1] at hqi; exact hqi
            exact ⟨i, hi, by simp [hx1]⟩
          · rw [if_neg hx1] at hs1; rw [List.mem_iff_getElem] at hs1
            rcases hs1 with ⟨i, hi, rfl⟩
            exact ⟨i, hi, by simp [hx1]⟩
        have hex2 : ∃ (i2 : ℕ) (hi2 : i2 < (toSegs (D.poly u2 v2)).length),
            have hqi2 : i2 < (toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε)).length := by
              rw [toSegs_length _ (by rw [ribbonPts_length _ hlen2]; exact hlen2), ribbonPts_length _ hlen2, ← hlen_s2]; exact hi2
            s2 = if x2 0 then (toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε))[i2]'hqi2
                 else (toSegs (D.poly u2 v2))[i2]'hi2 := by
          by_cases hx2 : x2 0 = true
          · rw [if_pos hx2] at hs2; rw [List.mem_iff_getElem] at hs2
            rcases hs2 with ⟨i, hqi, rfl⟩
            have hi : i < (toSegs (D.poly u2 v2)).length := by
              rw [toSegs_length _ (by rw [ribbonPts_length _ hlen2]; exact hlen2), ribbonPts_length _ hlen2, ← hlen_s2] at hqi; exact hqi
            exact ⟨i, hi, by simp [hx2]⟩
          · rw [if_neg hx2] at hs2; rw [List.mem_iff_getElem] at hs2
            rcases hs2 with ⟨i, hi, rfl⟩
            exact ⟨i, hi, by simp [hx2]⟩
        rcases hex1 with ⟨i1, hi1, hs1_eq⟩
        rcases hex2 with ⟨i2, hi2, hs2_eq⟩
        have hqi1 : i1 < (toSegs (ribbonPts (D.poly u1 v1) (edgeSide D u1 v1) ε)).length := by
          rw [toSegs_length _ (by rw [ribbonPts_length _ hlen1]; exact hlen1), ribbonPts_length _ hlen1, ← hlen_s1]; exact hi1
        have hqi2 : i2 < (toSegs (ribbonPts (D.poly u2 v2) (edgeSide D u2 v2) ε)).length := by
          rw [toSegs_length _ (by rw [ribbonPts_length _ hlen2]; exact hlen2), ribbonPts_length _ hlen2, ← hlen_s2]; exact hi2
        have hpair := hP.hpair u1 v1 u2 v2 ha1' ha2' hsame_e i1 hi1 i2 hi2
        dsimp only at hpair
        have hr1 := (hP.hrib u1 v1 ha1').2.1 i1 hi1
        have hr2 := (hP.hrib u2 v2 ha2').2.1 i2 hi2
        dsimp only at hr1 hr2
        have hcl := D.clean_inter u1 v1 u2 v2 ha1' ha2' hsame_e _ (List.getElem_mem hi1) _ (List.getElem_mem hi2)
        rcases hcl with hdisj | ⟨w, hw1, hw2, hsing⟩ | ⟨hsl_ne, hsub⟩
        · -- Disjoint in D
          left
          have hd := hpair.1 hdisj
          rw [hs1_eq, hs2_eq]
          cases x1 0 <;> cases x2 0
          · exact hdisj
          · exact hd.1
          · exact hd.2.1
          · exact hd.2.2
        · -- Shared vertex w in D
          set v1' := if w = u1 then v1 else u1
          set v2' := if w = u2 then v2 else u2
          have hadj1' : (hypercube d).Adj w v1' := by
            by_cases hwu : w = u1
            · subst hwu; simpa [v1'] using ha1'
            · have hwv : w = v1 := hw1.resolve_left hwu; subst hwv; simpa [v1', hwu] using ha1'.symm
          have hadj2' : (hypercube d).Adj w v2' := by
            by_cases hwu : w = u2
            · subst hwu; simpa [v2'] using ha2'
            · have hwv : w = v2 := hw2.resolve_left hwu; subst hwv; simpa [v2', hwu] using ha2'.symm
          have hv12ne : v1' ≠ v2' := by
            intro heq; apply hsame_e
            have hs1' : s(u1, v1) = s(w, v1') := by
              by_cases hwu : w = u1
              · subst hwu; simp [v1']
              · have hwv : w = v1 := hw1.resolve_left hwu; subst hwv; simp [v1', hwu, Sym2.eq_swap]
            have hs2' : s(u2, v2) = s(w, v2') := by
              by_cases hwu : w = u2
              · subst hwu; simp [v2']
              · have hwv : w = v2 := hw2.resolve_left hwu; subst hwv; simp [v2', hwu, Sym2.eq_swap]
            rw [hs1', hs2', heq]
          have hmem1 : D.pos w ∈ segClosed ((toSegs (D.poly u1 v1))[i1]'hi1).1 ((toSegs (D.poly u1 v1))[i1]'hi1).2 :=
            (hsing.symm ▸ mem_singleton (D.pos w)).1
          have hmem2 : D.pos w ∈ segClosed ((toSegs (D.poly u2 v2))[i2]'hi2).1 ((toSegs (D.poly u2 v2))[i2]'hi2).2 :=
            (hsing.symm ▸ mem_singleton (D.pos w)).2
          have hdx_ne : ((firstPt D.pos D.poly w v1').1 - (D.pos w).1) *
              ((firstPt D.pos D.poly w v2').1 - (D.pos w).1) ≠ 0 :=
            mul_ne_zero (sub_ne_zero.mpr (firstPt_ne_x D hadj1').symm)
                        (sub_ne_zero.mpr (firstPt_ne_x D hadj2').symm)
          have hsh1 := seg_at_shared_vertex D ha1' hw1 i1 hi1 hmem1 ε
          have hsh2 := seg_at_shared_vertex D ha2' hw2 i2 hi2 hmem2 ε
          dsimp only at hsh1 hsh2
          have hpair_w := hpair.2.2 w hw1 hw2 hsing
          cases hx1 : x1 0 <;> cases hx2 : x2 0
          · -- Both copy 0: shared vertex mkV false w
            right; left
            refine ⟨mkV false w, ?_, ?_, ?_⟩
            · rcases hw1 with hw | hw
              · left; rw [← mkV_eta x1, hx1, hw]
              · right; rw [← mkV_eta y1, ← h10, hx1, hw]
            · rcases hw2 with hw | hw
              · left; rw [← mkV_eta x2, hx2, hw]
              · right; rw [← mkV_eta y2, ← h20, hx2, hw]
            · rw [hs1_eq, hs2_eq, if_neg (by simp [hx1]), if_neg (by simp [hx2])]
              have : stepPos D ε (mkV false w) = D.pos w := by simp [stepPos, mkV, tailV_mkV]
              rw [this]; exact hsing
          · -- Copy 0 and Copy 1
            rw [hs1_eq, hs2_eq, if_neg (by simp [hx1]), if_pos hx2]
            rcases lt_or_gt_of_ne hdx_ne with hneg | hpos
            · left; exact (hpair_w.1 hneg).1
            · rcases hpair_w.2 hpos with ⟨hd, _⟩ | ⟨_, hsub'⟩
              · left; exact hd
              · right; right
                have hsl12 : slope ((toSegs (D.poly u1 v1))[i1]'hi1).1 ((toSegs (D.poly u1 v1))[i1]'hi1).2 ≠
                    slope ((toSegs (D.poly u2 v2))[i2]'hi2).1 ((toSegs (D.poly u2 v2))[i2]'hi2).2 := by
                  rw [seg_slope_at_shared_vertex D ha1' hw1 i1 hi1 hmem1,
                      seg_slope_at_shared_vertex D ha2' hw2 i2 hi2 hmem2]
                  exact D.distinct_slopes w v1' v2' hadj1' hadj2' hv12ne hpos
                exact ⟨by rw [hr2.2.2]; exact hsl12, hsub'⟩
          · -- Copy 1 and Copy 0
            rw [hs1_eq, hs2_eq, if_pos hx1, if_neg (by simp [hx2])]
            rcases lt_or_gt_of_ne hdx_ne with hneg | hpos
            · left; exact (hpair_w.1 hneg).2
            · rcases hpair_w.2 hpos with ⟨_, hsub'⟩ | ⟨hd, _⟩
              · right; right
                have hsl12 : slope ((toSegs (D.poly u1 v1))[i1]'hi1).1 ((toSegs (D.poly u1 v1))[i1]'hi1).2 ≠
                    slope ((toSegs (D.poly u2 v2))[i2]'hi2).1 ((toSegs (D.poly u2 v2))[i2]'hi2).2 := by
                  rw [seg_slope_at_shared_vertex D ha1' hw1 i1 hi1 hmem1,
                      seg_slope_at_shared_vertex D ha2' hw2 i2 hi2 hmem2]
                  exact D.distinct_slopes w v1' v2' hadj1' hadj2' hv12ne hpos
                exact ⟨by rw [hr1.2.2]; exact hsl12, hsub'⟩
              · left; exact hd
          · -- Both copy 1: shared vertex mkV true w
            right; left
            refine ⟨mkV true w, ?_, ?_, ?_⟩
            · rcases hw1 with hw | hw
              · left; rw [← mkV_eta x1, hx1, hw]
              · right; rw [← mkV_eta y1, ← h10, hx1, hw]
            · rcases hw2 with hw | hw
              · left; rw [← mkV_eta x2, hx2, hw]
              · right; rw [← mkV_eta y2, ← h20, hx2, hw]
            · rw [hs1_eq, hs2_eq, if_pos hx1, if_pos hx2, hsh1.2.2.1, hsh2.2.2.1]
              have hw1_pos : stepPos D ε (mkV true w) = ((D.pos w).1, (D.pos w).2 + ε * sgnB (D.sigma w)) := by
                simp [stepPos, mkV, tailV_mkV]
              rw [hw1_pos]
              have hlen1' := D.poly_len w v1' hadj1'
              have hlen2' := D.poly_len w v2' hadj2'
              have h01' : 0 < (toSegs (D.poly w v1')).length := by rw [toSegs_length _ hlen1']; omega
              have h02' : 0 < (toSegs (D.poly w v2')).length := by rw [toSegs_length _ hlen2']; omega
              have hr1' := (hP.hrib w v1' hadj1').2.1 0 h01'
              have hr2' := (hP.hrib w v2' hadj2').2.1 0 h02'
              have hrf1' := ribbon_first_seg_eq D hadj1' ε
              have hrf2' := ribbon_first_seg_eq D hadj2' ε
              dsimp only at hr1' hr2'
              rw [hrf1'.1, hrf1'.2.1] at hr1'
              rw [hrf2'.1, hrf2'.2.1] at hr2'
              refine segClosed_inter_at_shared_pt hr1'.1 hr2'.1 ?_
              rcases lt_or_gt_of_ne hdx_ne with hneg | hpos
              · right
                exact mul_neg_of_sgnR_eq (sub_ne_zero.mpr hr1'.1.symm) (sub_ne_zero.mpr hr2'.1.symm)
                  hr1'.2.1 hr2'.2.1 hneg
              · left
                rw [hr1'.2.2, hr2'.2.2]
                exact D.distinct_slopes w v1' v2' hadj1' hadj2' hv12ne hpos
        · -- Strict crossing in D
          right; right
          have hst := hpair.2.1 ⟨hsl_ne, hsub⟩
          rw [hs1_eq, hs2_eq]
          cases x1 0 <;> cases x2 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact ⟨hsl_ne, hsub⟩
          · exact ⟨by rw [hr2.2.2]; exact hsl_ne, hst.1⟩
          · exact ⟨by rw [hr1.2.2]; exact hsl_ne, hst.2.1⟩
          · exact ⟨by rw [hr1.2.2, hr2.2.2]; exact hsl_ne, hst.2.2⟩
    · -- Copy edge e1, elbow e2
      change (hypercube d).Adj (tailV x1) (tailV y1) at ha1'
      rcases elbow_seg_vs_copy_seg D hP h20 ht2 h10 ha1' hs2 hs1 with hd | ⟨z, hz2, hz1, hsing⟩
      · left; exact hd.symm
      · right; left; exact ⟨z, hz1, hz2, by rw [Set.inter_comm]; exact hsing⟩
    · -- Elbow e1, copy edge e2
      change (hypercube d).Adj (tailV x2) (tailV y2) at ha2'
      rcases elbow_seg_vs_copy_seg D hP h10 ht1 h20 ha2' hs1 hs2 with hd | ⟨z, hz1, hz2, hsing⟩
      · left; exact hd
      · right; left; exact ⟨z, hz1, hz2, hsing⟩
    · -- Both elbows: must have tailV x1 ≠ tailV x2
      left
      exact two_elbows_disjoint D hP h10 ht1 h20 ht2 hne hs1 hs2

lemma vertCode_lt_iff_same_head {d : ℕ} {x y : Fin (d + 1) → Bool} (h0 : x 0 = y 0) :
    vertCode x < vertCode y ↔ vertCode (tailV x) < vertCode (tailV y) := by
  change (if x 0 then 1 else 0) + 2 * vertCode (tailV x) <
         (if y 0 then 1 else 0) + 2 * vertCode (tailV y) ↔ _
  rw [h0]
  omega

set_option maxHeartbeats 800000 in
lemma step_crossPairs_card {d : ℕ} (D : BalancedPLDrawing d) {ε η : ℝ} (hP : StepParams D ε η) :
    (crossPairs (mkStepDrawing D hP)).card ≤
      4 * (crossPairs D).card + 2 ^ d * (2 * fStep d) := by
  classical
  let D' := mkStepDrawing D hP
  -- Helper: elbow cannot intersect any other edge in segOpen
  have hnot_elb : ∀ (a1 b1 a2 b2 : Fin (d + 1) → Bool)
      (ha1 : (hypercube (d + 1)).Adj a1 b1) (ha2 : (hypercube (d + 1)).Adj a2 b2)
      (hns : s(a1, b1) ≠ s(a2, b2))
      (h0 : a1 0 ≠ b1 0) (ht : tailV a1 = tailV b1)
      (t1 t2 : Pt × Pt)
      (ht1 : t1 ∈ toSegs (stepPoly D ε η a1 b1)) (ht2 : t2 ∈ toSegs (stepPoly D ε η a2 b2)),
      ¬ (segOpen t1.1 t1.2 ∩ segOpen t2.1 t2.2).Nonempty := by
    intro a1 b1 a2 b2 ha1 ha2 hns h0 ht t1 t2 ht1 ht2 ⟨r, hr1, hr2⟩
    have hr1c := segOpen_subset_segClosed _ _ hr1
    have hr2c := segOpen_subset_segClosed _ _ hr2
    have hnv_t1 := D'.nonvert a1 b1 ha1 _ ht1
    rcases (hypercube_adj_succ_iff a2 b2).mp ha2 with ⟨h20, ha2'⟩ | ⟨h20, ht2'⟩
    · rcases elbow_seg_vs_copy_seg D hP h0 ht h20 ha2' ht1 ht2 with hd | ⟨z, hz1, _, hsing⟩
      · exact Set.disjoint_left.mp hd hr1c hr2c
      · have hr_eq : r = stepPos D ε z := mem_singleton_iff.mp (hsing ▸ ⟨hr1c, hr2c⟩)
        have hpoly : stepPoly D ε η a1 b1 = [stepPos D ε a1, stepMid D ε η (tailV a1), stepPos D ε b1] := by
          unfold stepPoly; rw [if_neg h0]; split_ifs <;> rfl
        rw [hpoly] at ht1
        simp only [toSegs, List.mem_cons, List.not_mem_nil, or_false] at ht1
        rcases ht1 with rfl | rfl <;> rcases hz1 with hz | hz
        · rw [hz] at hr_eq; exact left_notMem_segOpen hnv_t1 (hr_eq ▸ hr1)
        · rw [hz] at hr_eq
          have h1 := ((segOpen_nonvert_iff hnv_t1).mp (hr_eq ▸ hr1)).1
          have hbx : (stepPos D ε b1).1 = (stepPos D ε a1).1 := by
            unfold stepPos; rw [ht]; split_ifs <;> rfl
          rw [hbx] at h1
          rcases lt_or_gt_of_ne hnv_t1 with hlt | hgt
          · rw [min_eq_left hlt.le] at h1; linarith [h1.1]
          · rw [max_eq_left hgt.le] at h1; linarith [h1.2]
        · rw [hz] at hr_eq
          have h1 := ((segOpen_nonvert_iff hnv_t1).mp (hr_eq ▸ hr1)).1
          have hax : (stepPos D ε a1).1 = (stepPos D ε b1).1 := by
            unfold stepPos; rw [ht]; split_ifs <;> rfl
          rw [hax] at h1
          rcases lt_or_gt_of_ne hnv_t1 with hlt | hgt
          · rw [max_eq_right hlt.le] at h1; linarith [h1.2]
          · rw [min_eq_right hgt.le] at h1; linarith [h1.1]
        · rw [hz] at hr_eq; exact right_notMem_segOpen hnv_t1 (hr_eq ▸ hr1)
    · exact Set.disjoint_left.mp (two_elbows_disjoint D hP h0 ht h20 ht2' hns ht1 ht2) hr1c hr2c
  -- Every crossing pair in D' has both edges as copy-edges with distinct underlying edges
  have hcopy_of_cross : ∀ p ∈ crossPairs D',
      p.1.1.1.1 0 = p.1.1.1.2 0 ∧ p.2.1.1.1 0 = p.2.1.1.2 0 ∧
      s(tailV p.1.1.1.1, tailV p.1.1.1.2) ≠ s(tailV p.2.1.1.1, tailV p.2.1.1.2) := by
    intro p hp
    simp only [crossPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hne_e, ⟨q, hq1, hq2⟩⟩
    set x1 := p.1.1.1.1; set y1 := p.1.1.1.2
    set x2 := p.2.1.1.1; set y2 := p.2.1.1.2
    have hm1 := mem_ordEdges_iff.mp p.1.1.2
    have hm2 := mem_ordEdges_iff.mp p.2.1.2
    have hne_s : s(x1, y1) ≠ s(x2, y2) := fun h => hne_e (Subtype.ext (ordEdges_sym2_inj p.1.1.2 p.2.1.2 h))
    have hs1 : segOf D' p.1 ∈ toSegs (stepPoly D ε η x1 y1) := List.get_mem _ _
    have hs2 : segOf D' p.2 ∈ toSegs (stepPoly D ε η x2 y2) := List.get_mem _ _
    rcases (hypercube_adj_succ_iff x1 y1).mp hm1.1 with ⟨h10, ha1'⟩ | ⟨h10, ht1⟩
    · change (hypercube d).Adj (tailV x1) (tailV y1) at ha1'
      rcases (hypercube_adj_succ_iff x2 y2).mp hm2.1 with ⟨h20, ha2'⟩ | ⟨h20, ht2⟩
      · refine ⟨h10, h20, ?_⟩
        intro hsame_e
        have hdiff_c : x1 0 ≠ x2 0 := by
          intro heq; apply hne_s; rw [Sym2.eq_iff] at hsame_e ⊢
          rcases hsame_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨by rw [← mkV_eta x1, ← mkV_eta x2, heq, h1],
                         by rw [← mkV_eta y1, ← mkV_eta y2, ← h10, ← h20, heq, h2]⟩
          · right; exact ⟨by rw [← mkV_eta x1, ← mkV_eta y2, ← h20, heq, h1],
                          by rw [← mkV_eta y1, ← mkV_eta x2, ← h10, heq, h2]⟩
        have hlen1 := D.poly_len (tailV x1) (tailV y1) ha1'
        have hdisj_all := (hP.hrib (tailV x1) (tailV y1) ha1').2.2.2.2
        have hp1 : stepPoly D ε η x1 y1 = if x1 0 then ribbonPts (D.poly (tailV x1) (tailV y1)) (edgeSide D (tailV x1) (tailV y1)) ε else D.poly (tailV x1) (tailV y1) := by
          unfold stepPoly; rw [if_pos h10]
        have hp2 : stepPoly D ε η x2 y2 = if x2 0 then ribbonPts (D.poly (tailV x2) (tailV y2)) (edgeSide D (tailV x2) (tailV y2)) ε else D.poly (tailV x2) (tailV y2) := by
          unfold stepPoly; rw [if_pos h20]
        rw [hp1] at hs1; rw [hp2] at hs2
        have hseg_eq : ∀ b : Bool,
            toSegs (if b then ribbonPts (D.poly (tailV x2) (tailV y2)) (edgeSide D (tailV x2) (tailV y2)) ε else D.poly (tailV x2) (tailV y2)) =
            toSegs (if b then ribbonPts (D.poly (tailV x1) (tailV y1)) (edgeSide D (tailV x1) (tailV y1)) ε else D.poly (tailV x1) (tailV y1)) ∨
            toSegs (if b then ribbonPts (D.poly (tailV x2) (tailV y2)) (edgeSide D (tailV x2) (tailV y2)) ε else D.poly (tailV x2) (tailV y2)) =
            (toSegs (if b then ribbonPts (D.poly (tailV x1) (tailV y1)) (edgeSide D (tailV x1) (tailV y1)) ε else D.poly (tailV x1) (tailV y1))).reverse.map Prod.swap := by
          intro b; rw [Sym2.eq_iff] at hsame_e
          rcases hsame_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; rw [h1, h2]
          · right; rw [← h1, ← h2]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [D.poly_symm (tailV x1) (tailV y1) ha1', toSegs_reverse]
            · simp only [↓reduceIte]
              rw [D.poly_symm (tailV x1) (tailV y1) ha1', edgeSide_symm D ha1',
                  ribbonPts_reverse (D.poly (tailV x1) (tailV y1)) hlen1 (D.nonvert _ _ ha1') _ ε, toSegs_reverse]
        have hq1c := segOpen_subset_segClosed _ _ hq1
        have hq2c := segOpen_subset_segClosed _ _ hq2
        cases hx1 : x1 0 <;> cases hx2 : x2 0
        · exact hdiff_c (by rw [hx1, hx2])
        · rw [if_neg (by simp [hx1])] at hs1; rw [hx2] at hs2
          rcases hseg_eq true with heq | heq
          · rw [heq] at hs2; exact Set.disjoint_left.mp (hdisj_all _ hs1 _ hs2) hq1c hq2c
          · rw [heq] at hs2; rcases List.mem_map.mp hs2 with ⟨t, ht, heqt⟩
            have := hdisj_all _ hs1 t (List.mem_reverse.mp ht)
            rw [← heqt, Prod.fst_swap, Prod.snd_swap, segClosed_symm] at hq2c
            exact Set.disjoint_left.mp this hq1c hq2c
        · rw [if_pos hx1] at hs1; rw [hx2] at hs2
          rcases hseg_eq false with heq | heq
          · rw [heq] at hs2; exact Set.disjoint_left.mp (hdisj_all _ hs2 _ hs1) hq2c hq1c
          · rw [heq] at hs2; rcases List.mem_map.mp hs2 with ⟨t, ht, heqt⟩
            have := hdisj_all t (List.mem_reverse.mp ht) _ hs1
            rw [← heqt, Prod.fst_swap, Prod.snd_swap, segClosed_symm] at hq2c
            exact Set.disjoint_left.mp this hq2c hq1c
        · exact hdiff_c (by rw [hx1, hx2])
      · exact (hnot_elb x2 y2 x1 y1 hm2.1 hm1.1 hne_s.symm h20 ht2 _ _ hs2 hs1 ⟨q, hq2, hq1⟩).elim
    · exact (hnot_elb x1 y1 x2 y2 hm1.1 hm2.1 hne_s h10 ht1 _ _ hs1 hs2 ⟨q, hq1, hq2⟩).elim
  -- Project a copy-edge SegId in D' down to a SegId in D
  have hlen_copy : ∀ (id : SegId (d + 1) D'), id.1.1.1 0 = id.1.1.2 0 →
      (tailV id.1.1.1, tailV id.1.1.2) ∈ ordEdges d ∧
      (toSegs (D'.poly id.1.1.1 id.1.1.2)).length = (toSegs (D.poly (tailV id.1.1.1) (tailV id.1.1.2))).length := by
    intro id h0
    have hm := mem_ordEdges_iff.mp id.1.2
    have ha' : (hypercube d).Adj (tailV id.1.1.1) (tailV id.1.1.2) := by
      rcases (hypercube_adj_succ_iff _ _).mp hm.1 with ⟨_, ha⟩ | ⟨hne, _⟩
      · exact ha
      · exact (hne h0).elim
    have hlt' : vertCode (tailV id.1.1.1) < vertCode (tailV id.1.1.2) :=
      (vertCode_lt_iff_same_head h0).mp hm.2
    refine ⟨mem_ordEdges_iff.mpr ⟨ha', hlt'⟩, ?_⟩
    change (toSegs (stepPoly D ε η id.1.1.1 id.1.1.2)).length = _
    unfold stepPoly; rw [if_pos h0]
    split_ifs
    · have hlen := D.poly_len _ _ ha'
      rw [toSegs_length _ (by rw [ribbonPts_length _ hlen]; exact hlen), ribbonPts_length _ hlen,
          toSegs_length _ hlen]
    · rfl
  let projId (id : SegId (d + 1) D') (h0 : id.1.1.1 0 = id.1.1.2 0) : SegId d D :=
    ⟨⟨(tailV id.1.1.1, tailV id.1.1.2), (hlen_copy id h0).1⟩,
     ⟨id.2.1, (hlen_copy id h0).2 ▸ id.2.2⟩⟩
  let segOfCopy (id0 : SegId d D) (b : Bool) : Pt × Pt :=
    if b then
      have ha' := (mem_ordEdges_iff.mp id0.1.2).1
      have hlen := D.poly_len _ _ ha'
      have hqi : id0.2.1 < (toSegs (ribbonPts (D.poly id0.1.1.1 id0.1.1.2) (edgeSide D id0.1.1.1 id0.1.1.2) ε)).length := by
        have h1 := toSegs_length (ribbonPts (D.poly id0.1.1.1 id0.1.1.2) (edgeSide D id0.1.1.1 id0.1.1.2) ε)
          (by rw [ribbonPts_length _ hlen]; exact hlen)
        have h2 := ribbonPts_length (D.poly id0.1.1.1 id0.1.1.2) hlen (edgeSide D id0.1.1.1 id0.1.1.2) ε
        have h3 := toSegs_length (D.poly id0.1.1.1 id0.1.1.2) hlen
        have h4 := id0.2.2
        omega
      (toSegs (ribbonPts (D.poly id0.1.1.1 id0.1.1.2) (edgeSide D id0.1.1.1 id0.1.1.2) ε))[id0.2.1]'hqi
    else segOf D id0
  have hsegOf_proj : ∀ (id : SegId (d + 1) D') (h0 : id.1.1.1 0 = id.1.1.2 0),
      segOf D' id = segOfCopy (projId id h0) (id.1.1.1 0) := by
    intro id h0
    set id0 := projId id h0
    unfold segOf
    rw [List.get_eq_getElem]
    have hpoly : D'.poly id.1.1.1 id.1.1.2 =
        if id.1.1.1 0 then ribbonPts (D.poly (tailV id.1.1.1) (tailV id.1.1.2))
            (edgeSide D (tailV id.1.1.1) (tailV id.1.1.2)) ε
        else D.poly (tailV id.1.1.1) (tailV id.1.1.2) := by
      change stepPoly D ε η id.1.1.1 id.1.1.2 = _
      unfold stepPoly; rw [if_pos h0]
    have hlist_get : ∀ (l1 l2 : List (Pt × Pt)) (heq : l1 = l2) (i : ℕ) (h1 : i < l1.length) (h2 : i < l2.length),
        l1[i]'h1 = l2[i]'h2 := by rintro l _ rfl i h1 h2; rfl
    cases hx : id.1.1.1 0
    · simp only [segOfCopy, Bool.false_eq_true, ↓reduceIte, segOf, List.get_eq_getElem]
      have hpoly' : D'.poly id.1.1.1 id.1.1.2 = D.poly (tailV id.1.1.1) (tailV id.1.1.2) := by
        rw [hpoly, hx]; simp
      exact hlist_get _ _ (congrArg toSegs hpoly') id.2.1 id.2.2 id0.2.2
    · simp only [segOfCopy, ↓reduceIte]
      have hpoly' : D'.poly id.1.1.1 id.1.1.2 =
          ribbonPts (D.poly (tailV id.1.1.1) (tailV id.1.1.2))
            (edgeSide D (tailV id.1.1.1) (tailV id.1.1.2)) ε := by
        rw [hpoly, hx]; simp
      exact hlist_get _ _ (congrArg toSegs hpoly') id.2.1 id.2.2 _
  -- For any crossing pair in D' whose underlying pair is NOT in crossPairs D,
  -- it comes from a unique shared vertex w with same-side rays and opposite copies.
  have hshared_of_not_old : ∀ (p : SegId (d + 1) D' × SegId (d + 1) D') (hp : p ∈ crossPairs D'),
      let hcp := hcopy_of_cross p hp
      let id1 := projId p.1 hcp.1
      let id2 := projId p.2 hcp.2.1
      (id1, id2) ∉ crossPairs D →
      ∃ w : Fin d → Bool,
        (w = id1.1.1.1 ∨ w = id1.1.1.2) ∧ (w = id2.1.1.1 ∨ w = id2.1.1.2) ∧
        segClosed (segOf D id1).1 (segOf D id1).2 ∩ segClosed (segOf D id2).1 (segOf D id2).2 = {D.pos w} ∧
        p.1.1.1.1 0 ≠ p.2.1.1.1 0 ∧
        (let v1' := if w = id1.1.1.1 then id1.1.1.2 else id1.1.1.1
         let v2' := if w = id2.1.1.1 then id2.1.1.2 else id2.1.1.1
         (v1', v2') ∈ sameSidePairs D w) := by
    intro p hp hcp id1 id2 hnot
    have hp' := hp
    simp only [crossPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
    rcases hp' with ⟨_, ⟨q, hq1, hq2⟩⟩
    have hq1c := segOpen_subset_segClosed _ _ hq1
    have hq2c := segOpen_subset_segClosed _ _ hq2
    have hm1 := mem_ordEdges_iff.mp id1.1.2
    have hm2 := mem_ordEdges_iff.mp id2.1.2
    have hne_s : s(id1.1.1.1, id1.1.1.2) ≠ s(id2.1.1.1, id2.1.1.2) := hcp.2.2
    have hne_e : id1.1 ≠ id2.1 := fun h => hne_s (by rw [congrArg Subtype.val h])
    have hs1_eq := hsegOf_proj p.1 hcp.1
    have hs2_eq := hsegOf_proj p.2 hcp.2.1
    have hpair := hP.hpair id1.1.1.1 id1.1.1.2 id2.1.1.1 id2.1.1.2 hm1.1 hm2.1 hne_s
      id1.2.1 id1.2.2 id2.2.1 id2.2.2
    dsimp only at hpair
    have hcl := D.clean_inter id1.1.1.1 id1.1.1.2 id2.1.1.1 id2.1.1.2 hm1.1 hm2.1 hne_s
      (segOf D id1) (List.get_mem _ _) (segOf D id2) (List.get_mem _ _)
    have hseg_id1 : (toSegs (D.poly id1.1.1.1 id1.1.1.2))[id1.2.1]'id1.2.2 = segOf D id1 := by
      simp [segOf]
    have hseg_id2 : (toSegs (D.poly id2.1.1.1 id2.1.1.2))[id2.2.1]'id2.2.2 = segOf D id2 := by
      simp [segOf]
    rw [hseg_id1, hseg_id2] at hpair
    rcases hcl with hdisj | ⟨w, hw1, hw2, hsing⟩ | ⟨hsl_ne, hsub⟩
    · exfalso
      have hd := hpair.1 hdisj
      rw [hs1_eq] at hq1c; rw [hs2_eq] at hq2c
      cases hx1 : p.1.1.1.1 0 <;> cases hx2 : p.2.1.1.1 0 <;>
        simp only [segOfCopy, hx1, hx2, Bool.false_eq_true, ↓reduceIte] at hq1c hq2c
      · exact Set.disjoint_left.mp hdisj hq1c hq2c
      · exact Set.disjoint_left.mp hd.1 hq1c hq2c
      · exact Set.disjoint_left.mp hd.2.1 hq1c hq2c
      · exact Set.disjoint_left.mp hd.2.2 hq1c hq2c
    · -- Shared vertex w!
      set v1' := if w = id1.1.1.1 then id1.1.1.2 else id1.1.1.1
      set v2' := if w = id2.1.1.1 then id2.1.1.2 else id2.1.1.1
      have hadj1' : (hypercube d).Adj w v1' := by
        by_cases hwu : w = id1.1.1.1
        · subst hwu; simpa [v1'] using hm1.1
        · have hwv : w = id1.1.1.2 := hw1.resolve_left hwu; subst hwv; simpa [v1', hwu] using hm1.1.symm
      have hadj2' : (hypercube d).Adj w v2' := by
        by_cases hwu : w = id2.1.1.1
        · subst hwu; simpa [v2'] using hm2.1
        · have hwv : w = id2.1.1.2 := hw2.resolve_left hwu; subst hwv; simpa [v2', hwu] using hm2.1.symm
      have hv12ne : v1' ≠ v2' := by
        intro heq; apply hne_s
        have hs1' : s(id1.1.1.1, id1.1.1.2) = s(w, v1') := by
          by_cases hwu : w = id1.1.1.1
          · dsimp only [v1']; rw [if_pos hwu, hwu]
          · have hwv : w = id1.1.1.2 := hw1.resolve_left hwu
            dsimp only [v1']; rw [if_neg hwu, hwv, Sym2.eq_swap]
        have hs2' : s(id2.1.1.1, id2.1.1.2) = s(w, v2') := by
          by_cases hwu : w = id2.1.1.1
          · dsimp only [v2']; rw [if_pos hwu, hwu]
          · have hwv : w = id2.1.1.2 := hw2.resolve_left hwu
            dsimp only [v2']; rw [if_neg hwu, hwv, Sym2.eq_swap]
        rw [hs1', hs2', heq]
      have hmem1 : D.pos w ∈ segClosed (segOf D id1).1 (segOf D id1).2 := (hsing.symm ▸ mem_singleton _).1
      have hmem2 : D.pos w ∈ segClosed (segOf D id2).1 (segOf D id2).2 := (hsing.symm ▸ mem_singleton _).2
      have hsh1 := seg_at_shared_vertex D hm1.1 hw1 id1.2.1 id1.2.2 (by rw [hseg_id1]; exact hmem1) ε
      have hsh2 := seg_at_shared_vertex D hm2.1 hw2 id2.2.1 id2.2.2 (by rw [hseg_id2]; exact hmem2) ε
      dsimp only at hsh1 hsh2
      have hdx_ne : ((firstPt D.pos D.poly w v1').1 - (D.pos w).1) *
          ((firstPt D.pos D.poly w v2').1 - (D.pos w).1) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr (firstPt_ne_x D hadj1').symm)
                    (sub_ne_zero.mpr (firstPt_ne_x D hadj2').symm)
      -- Cannot have same copy!
      have hdiff_c : p.1.1.1.1 0 ≠ p.2.1.1.1 0 := by
        intro heq
        cases hx1 : p.1.1.1.1 0
        · have hx2 : p.2.1.1.1 0 = false := by rw [← heq, hx1]
          have h1f : segOf D' p.1 = segOf D id1 := by
            rw [hs1_eq, show segOfCopy id1 (p.1.1.1.1 0) = segOfCopy id1 false from congrArg (segOfCopy id1) hx1]
            simp [segOfCopy]
          have h2f : segOf D' p.2 = segOf D id2 := by
            rw [hs2_eq, show segOfCopy id2 (p.2.1.1.1 0) = segOfCopy id2 false from congrArg (segOfCopy id2) hx2]
            simp [segOfCopy]
          rw [h1f] at hq1 hq1c; rw [h2f] at hq2 hq2c
          have hq_eq : q = D.pos w := mem_singleton_iff.mp (hsing ▸ ⟨hq1c, hq2c⟩)
          rw [hq_eq, ← hseg_id1, hsh1.2.1] at hq1
          exact left_notMem_segOpen (firstPt_ne_x D hadj1') hq1
        · have hx2 : p.2.1.1.1 0 = true := by rw [← heq, hx1]
          have h1t : segOf D' p.1 = segOfCopy id1 true := by
            rw [hs1_eq]; exact congrArg (segOfCopy id1) hx1
          have h2t : segOf D' p.2 = segOfCopy id2 true := by
            rw [hs2_eq]; exact congrArg (segOfCopy id2) hx2
          rw [h1t] at hq1 hq1c; rw [h2t] at hq2 hq2c
          simp only [segOfCopy, ↓reduceIte] at hq1 hq1c hq2 hq2c
          rw [hsh1.2.2.1] at hq1c; rw [hsh2.2.2.1] at hq2c
          have hlen1' := D.poly_len w v1' hadj1'
          have hlen2' := D.poly_len w v2' hadj2'
          have h01' : 0 < (toSegs (D.poly w v1')).length := by rw [toSegs_length _ hlen1']; omega
          have h02' : 0 < (toSegs (D.poly w v2')).length := by rw [toSegs_length _ hlen2']; omega
          have hr1' := (hP.hrib w v1' hadj1').2.1 0 h01'
          have hr2' := (hP.hrib w v2' hadj2').2.1 0 h02'
          have hrf1' := ribbon_first_seg_eq D hadj1' ε
          have hrf2' := ribbon_first_seg_eq D hadj2' ε
          dsimp only at hr1' hr2'
          rw [hrf1'.1, hrf1'.2.1] at hr1'
          rw [hrf2'.1, hrf2'.2.1] at hr2'
          have hrv1 : 1 < (ribbonVecs (D.poly w v1') (edgeSide D w v1')).length := by
            rw [ribbonVecs_length _ hlen1']; omega
          have hrv2 : 1 < (ribbonVecs (D.poly w v2') (edgeSide D w v2')).length := by
            rw [ribbonVecs_length _ hlen2']; omega
          have hsing1 : segClosed ((D.pos w).1, (D.pos w).2 + ε * sgnB (D.sigma w))
              ((firstPt D.pos D.poly w v1').1 + ε * ((ribbonVecs (D.poly w v1') (edgeSide D w v1'))[1]'hrv1).1,
               (firstPt D.pos D.poly w v1').2 + ε * ((ribbonVecs (D.poly w v1') (edgeSide D w v1'))[1]'hrv1).2) ∩
              segClosed ((D.pos w).1, (D.pos w).2 + ε * sgnB (D.sigma w))
              ((firstPt D.pos D.poly w v2').1 + ε * ((ribbonVecs (D.poly w v2') (edgeSide D w v2'))[1]'hrv2).1,
               (firstPt D.pos D.poly w v2').2 + ε * ((ribbonVecs (D.poly w v2') (edgeSide D w v2'))[1]'hrv2).2) =
              {((D.pos w).1, (D.pos w).2 + ε * sgnB (D.sigma w))} := by
            refine segClosed_inter_at_shared_pt hr1'.1 hr2'.1 ?_
            rcases lt_or_gt_of_ne hdx_ne with hneg | hpos
            · right
              exact mul_neg_of_sgnR_eq (sub_ne_zero.mpr hr1'.1.symm) (sub_ne_zero.mpr hr2'.1.symm)
                hr1'.2.1 hr2'.2.1 hneg
            · left; rw [hr1'.2.2, hr2'.2.2]; exact D.distinct_slopes w v1' v2' hadj1' hadj2' hv12ne hpos
          have hq_eq : q = ((D.pos w).1, (D.pos w).2 + ε * sgnB (D.sigma w)) :=
            mem_singleton_iff.mp (hsing1 ▸ ⟨hq1c, hq2c⟩)
          rw [hq_eq, hsh1.2.2.2] at hq1
          exact left_notMem_segOpen hr1'.1 hq1
      -- Must be same side (dx1 * dx2 > 0)
      have hpos : ((firstPt D.pos D.poly w v1').1 - (D.pos w).1) *
          ((firstPt D.pos D.poly w v2').1 - (D.pos w).1) > 0 := by
        rcases lt_or_gt_of_ne hdx_ne with hneg | hpos
        · exfalso
          have hopp := (hpair.2.2 w hw1 hw2 hsing).1 hneg
          rw [hs1_eq] at hq1c; rw [hs2_eq] at hq2c
          cases hx1 : p.1.1.1.1 0 <;> cases hx2 : p.2.1.1.1 0
          · exact hdiff_c (by rw [hx1, hx2])
          · simp only [segOfCopy, hx1, hx2, Bool.false_eq_true, ↓reduceIte] at hq1c hq2c
            exact Set.disjoint_left.mp hopp.1 hq1c hq2c
          · simp only [segOfCopy, hx1, hx2, Bool.false_eq_true, ↓reduceIte] at hq1c hq2c
            exact Set.disjoint_left.mp hopp.2 hq1c hq2c
          · exact hdiff_c (by rw [hx1, hx2])
        · exact hpos
      refine ⟨w, hw1, hw2, hsing, hdiff_c, ?_⟩
      simp only [sameSidePairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hadj1', hadj2', hv12ne, hpos⟩
    · exfalso
      -- Strict crossing: either empty (disjoint -> contradiction) or nonempty (in crossPairs D -> contradiction)
      by_cases hne_int : (segClosed (segOf D id1).1 (segOf D id1).2 ∩ segClosed (segOf D id2).1 (segOf D id2).2).Nonempty
      · rcases hne_int with ⟨r, hr⟩
        apply hnot
        simp only [crossPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hne_e, ⟨r, hsub hr⟩⟩
      · have hdisj : Disjoint (segClosed (segOf D id1).1 (segOf D id1).2) (segClosed (segOf D id2).1 (segOf D id2).2) := by
          rw [Set.disjoint_iff_inter_eq_empty]
          exact Set.not_nonempty_iff_eq_empty.mp hne_int
        have hd := hpair.1 hdisj
        rw [hs1_eq] at hq1c; rw [hs2_eq] at hq2c
        cases hx1 : p.1.1.1.1 0 <;> cases hx2 : p.2.1.1.1 0 <;>
          simp only [segOfCopy, hx1, hx2, Bool.false_eq_true, ↓reduceIte] at hq1c hq2c
        · exact Set.disjoint_left.mp hdisj hq1c hq2c
        · exact Set.disjoint_left.mp hd.1 hq1c hq2c
        · exact Set.disjoint_left.mp hd.2.1 hq1c hq2c
        · exact Set.disjoint_left.mp hd.2.2 hq1c hq2c
  -- Define target Finset T and injection f : crossPairs D' -> T
  let T := Finset.disjSum ((crossPairs D) ×ˢ (Finset.univ : Finset (Bool × Bool)))
                          (Finset.univ.sigma (sameSidePairs D))
  let f : (SegId (d + 1) D' × SegId (d + 1) D') →
      ((SegId d D × SegId d D) × (Bool × Bool)) ⊕
      (Σ w : Fin d → Bool, (Fin d → Bool) × (Fin d → Bool)) := fun p =>
    if hp : p ∈ crossPairs D' then
      let hcp := hcopy_of_cross p hp
      let id1 := projId p.1 hcp.1
      let id2 := projId p.2 hcp.2.1
      if hmem : (id1, id2) ∈ crossPairs D then
        Sum.inl ((id1, id2), (p.1.1.1.1 0, p.2.1.1.1 0))
      else
        let w := Classical.choose (hshared_of_not_old p hp hmem)
        let v1' := if w = id1.1.1.1 then id1.1.1.2 else id1.1.1.1
        let v2' := if w = id2.1.1.1 then id2.1.1.2 else id2.1.1.1
        Sum.inr ⟨w, (v1', v2')⟩
    else
      Sum.inr ⟨fun _ => false, (fun _ => false, fun _ => false)⟩
  have heq_id : ∀ (a b : SegId (d + 1) D') (ha : a.1.1.1 0 = a.1.1.2 0) (hb : b.1.1.1 0 = b.1.1.2 0),
      projId a ha = projId b hb → a.1.1.1 0 = b.1.1.1 0 → a = b := by
    intro a b ha hb hpr h0
    have he_eq : (tailV a.1.1.1, tailV a.1.1.2) = (tailV b.1.1.1, tailV b.1.1.2) :=
      congrArg (fun x => x.1.1) hpr
    have he_fst : tailV a.1.1.1 = tailV b.1.1.1 := congrArg Prod.fst he_eq
    have he_snd : tailV a.1.1.2 = tailV b.1.1.2 := congrArg Prod.snd he_eq
    have he1 : a.1 = b.1 := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · rw [← mkV_eta a.1.1.1, ← mkV_eta b.1.1.1, h0, he_fst]
      · rw [← mkV_eta a.1.1.2, ← mkV_eta b.1.1.2, ← ha, ← hb, h0, he_snd]
    have hi_eq : a.2.1 = b.2.1 := by
      have := congrArg (fun x => x.2.1) hpr
      simpa [projId] using this
    rcases a with ⟨ae, ⟨ai, hai⟩⟩
    rcases b with ⟨be, ⟨bi, hbi⟩⟩
    dsimp only at he1 hi_eq
    subst he1; subst hi_eq; rfl
  have hmaps : ∀ p ∈ crossPairs D', f p ∈ T := by
    intro p hp
    simp only [f, dif_pos hp]
    by_cases hmem : (projId p.1 (hcopy_of_cross p hp).1, projId p.2 (hcopy_of_cross p hp).2.1) ∈ crossPairs D
    · rw [dif_pos hmem]
      simp [T, Finset.mem_disjSum, hmem]
    · rw [dif_neg hmem]
      have hspec := Classical.choose_spec (hshared_of_not_old p hp hmem)
      exact Finset.inr_mem_disjSum.mpr (by
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and]
        exact hspec.2.2.2.2)
  have hinj : Set.InjOn f (crossPairs D' : Set _) := by
    intro p1 hp1 p2 hp2 hfeq
    simp only [Finset.mem_coe] at hp1 hp2
    simp only [f, dif_pos hp1, dif_pos hp2] at hfeq
    by_cases hmem1 : (projId p1.1 (hcopy_of_cross p1 hp1).1, projId p1.2 (hcopy_of_cross p1 hp1).2.1) ∈ crossPairs D <;>
    by_cases hmem2 : (projId p2.1 (hcopy_of_cross p2 hp2).1, projId p2.2 (hcopy_of_cross p2 hp2).2.1) ∈ crossPairs D
    · -- Both mapped to Sum.inl
      rw [dif_pos hmem1, dif_pos hmem2] at hfeq
      have h1 := Sum.inl.inj hfeq
      have hid := congrArg Prod.fst h1
      have hbc := congrArg Prod.snd h1
      have hid1 : projId p1.1 (hcopy_of_cross p1 hp1).1 = projId p2.1 (hcopy_of_cross p2 hp2).1 :=
        congrArg Prod.fst hid
      have hid2 : projId p1.2 (hcopy_of_cross p1 hp1).2.1 = projId p2.2 (hcopy_of_cross p2 hp2).2.1 :=
        congrArg Prod.snd hid
      have hb1 : p1.1.1.1.1 0 = p2.1.1.1.1 0 := congrArg Prod.fst hbc
      have hb2 : p1.2.1.1.1 0 = p2.2.1.1.1 0 := congrArg Prod.snd hbc
      exact Prod.ext
        (heq_id p1.1 p2.1 (hcopy_of_cross p1 hp1).1 (hcopy_of_cross p2 hp2).1 hid1 hb1)
        (heq_id p1.2 p2.2 (hcopy_of_cross p1 hp1).2.1 (hcopy_of_cross p2 hp2).2.1 hid2 hb2)
    · rw [dif_pos hmem1, dif_neg hmem2] at hfeq; cases hfeq
    · rw [dif_neg hmem1, dif_pos hmem2] at hfeq; cases hfeq
    · -- Both mapped to Sum.inr
      rw [dif_neg hmem1, dif_neg hmem2] at hfeq
      have hspec1 := Classical.choose_spec (hshared_of_not_old p1 hp1 hmem1)
      have hspec2 := Classical.choose_spec (hshared_of_not_old p2 hp2 hmem2)
      set w1 := Classical.choose (hshared_of_not_old p1 hp1 hmem1)
      set w2 := Classical.choose (hshared_of_not_old p2 hp2 hmem2)
      have hsig := Sum.inr.inj hfeq
      have hw_eq : w1 = w2 := congrArg Sigma.fst hsig
      have hv_eq : ((if w1 = (projId p1.1 (hcopy_of_cross p1 hp1).1).1.1.1 then (projId p1.1 (hcopy_of_cross p1 hp1).1).1.1.2 else (projId p1.1 (hcopy_of_cross p1 hp1).1).1.1.1),
                    (if w1 = (projId p1.2 (hcopy_of_cross p1 hp1).2.1).1.1.1 then (projId p1.2 (hcopy_of_cross p1 hp1).2.1).1.1.2 else (projId p1.2 (hcopy_of_cross p1 hp1).2.1).1.1.1)) =
                   ((if w2 = (projId p2.1 (hcopy_of_cross p2 hp2).1).1.1.1 then (projId p2.1 (hcopy_of_cross p2 hp2).1).1.1.2 else (projId p2.1 (hcopy_of_cross p2 hp2).1).1.1.1),
                    (if w2 = (projId p2.2 (hcopy_of_cross p2 hp2).2.1).1.1.1 then (projId p2.2 (hcopy_of_cross p2 hp2).2.1).1.1.2 else (projId p2.2 (hcopy_of_cross p2 hp2).2.1).1.1.1)) :=
        eq_of_heq (Sigma.mk.inj hsig).2
      have hproj_eq : ∀ (a b : SegId d D) (ha : w1 = a.1.1.1 ∨ w1 = a.1.1.2) (hb : w2 = b.1.1.1 ∨ w2 = b.1.1.2),
          (if w1 = a.1.1.1 then a.1.1.2 else a.1.1.1) = (if w2 = b.1.1.1 then b.1.1.2 else b.1.1.1) →
          D.pos w1 ∈ segClosed (segOf D a).1 (segOf D a).2 →
          D.pos w2 ∈ segClosed (segOf D b).1 (segOf D b).2 →
          a = b := by
        intro a b ha hb hveq hma hmb
        have hsa : s(a.1.1.1, a.1.1.2) = s(w1, if w1 = a.1.1.1 then a.1.1.2 else a.1.1.1) := by
          by_cases h : w1 = a.1.1.1
          · rw [if_pos h, h]
          · rw [if_neg h, ha.resolve_left h, Sym2.eq_swap]
        have hsb : s(b.1.1.1, b.1.1.2) = s(w2, if w2 = b.1.1.1 then b.1.1.2 else b.1.1.1) := by
          by_cases h : w2 = b.1.1.1
          · rw [if_pos h, h]
          · rw [if_neg h, hb.resolve_left h, Sym2.eq_swap]
        have he_eq : a.1 = b.1 := Subtype.ext (ordEdges_sym2_inj a.1.2 b.1.2 (by rw [hsa, hsb, hveq, hw_eq]))
        rcases a with ⟨ae, ⟨ai, hai⟩⟩
        rcases b with ⟨be, ⟨bi, hbi⟩⟩
        dsimp only at he_eq hma hmb ha hb
        subst he_eq
        rw [← hw_eq] at hmb
        have hadj := (mem_ordEdges_iff.mp ae.2).1
        have hseg_a : segOf D ⟨ae, ⟨ai, hai⟩⟩ = (toSegs (D.poly ae.1.1 ae.1.2))[ai]'hai := by simp [segOf]
        have hseg_b : segOf D ⟨ae, ⟨bi, hbi⟩⟩ = (toSegs (D.poly ae.1.1 ae.1.2))[bi]'hbi := by simp [segOf]
        rw [hseg_a] at hma; rw [hseg_b] at hmb
        have hi_eq : ai = bi := by
          rcases ha with hw | hw
          · rw [hw] at hma hmb
            have h1 := (poly_seg_contains_endpoint_only_at_ends D hadj ai hai).1 hma
            have h2 := (poly_seg_contains_endpoint_only_at_ends D hadj bi hbi).1 hmb
            omega
          · rw [hw] at hma hmb
            have h1 := (poly_seg_contains_endpoint_only_at_ends D hadj ai hai).2 hma
            have h2 := (poly_seg_contains_endpoint_only_at_ends D hadj bi hbi).2 hmb
            omega
        subst hi_eq; rfl
      have hma1 : D.pos w1 ∈ segClosed (segOf D (projId p1.1 (hcopy_of_cross p1 hp1).1)).1
          (segOf D (projId p1.1 (hcopy_of_cross p1 hp1).1)).2 := (hspec1.2.2.1.symm ▸ mem_singleton _).1
      have hma2 : D.pos w1 ∈ segClosed (segOf D (projId p1.2 (hcopy_of_cross p1 hp1).2.1)).1
          (segOf D (projId p1.2 (hcopy_of_cross p1 hp1).2.1)).2 := (hspec1.2.2.1.symm ▸ mem_singleton _).2
      have hmb1 : D.pos w2 ∈ segClosed (segOf D (projId p2.1 (hcopy_of_cross p2 hp2).1)).1
          (segOf D (projId p2.1 (hcopy_of_cross p2 hp2).1)).2 := (hspec2.2.2.1.symm ▸ mem_singleton _).1
      have hmb2 : D.pos w2 ∈ segClosed (segOf D (projId p2.2 (hcopy_of_cross p2 hp2).2.1)).1
          (segOf D (projId p2.2 (hcopy_of_cross p2 hp2).2.1)).2 := (hspec2.2.2.1.symm ▸ mem_singleton _).2
      have hid1 : projId p1.1 (hcopy_of_cross p1 hp1).1 = projId p2.1 (hcopy_of_cross p2 hp2).1 :=
        hproj_eq _ _ hspec1.1 hspec2.1 (congrArg Prod.fst hv_eq) hma1 hmb1
      have hid2 : projId p1.2 (hcopy_of_cross p1 hp1).2.1 = projId p2.2 (hcopy_of_cross p2 hp2).2.1 :=
        hproj_eq _ _ hspec1.2.1 hspec2.2.1 (congrArg Prod.snd hv_eq) hma2 hmb2
      -- Now prove p1.1.1.1.1 0 = p2.1.1.1.1 0 using mutual exclusion in hP.hpair!
      have hb1 : p1.1.1.1.1 0 = p2.1.1.1.1 0 := by
        by_contra hne_b
        set id1 := projId p1.1 (hcopy_of_cross p1 hp1).1
        set id2 := projId p1.2 (hcopy_of_cross p1 hp1).2.1
        have hm1 := mem_ordEdges_iff.mp id1.1.2
        have hm2 := mem_ordEdges_iff.mp id2.1.2
        have hpair := hP.hpair id1.1.1.1 id1.1.1.2 id2.1.1.1 id2.1.1.2 hm1.1 hm2.1
          (hcopy_of_cross p1 hp1).2.2 id1.2.1 id1.2.2 id2.2.1 id2.2.2
        dsimp only at hpair
        have hseg_id1 : (toSegs (D.poly id1.1.1.1 id1.1.1.2))[id1.2.1]'id1.2.2 = segOf D id1 := by simp [segOf]
        have hseg_id2 : (toSegs (D.poly id2.1.1.1 id2.1.1.2))[id2.2.1]'id2.2.2 = segOf D id2 := by simp [segOf]
        rw [hseg_id1, hseg_id2] at hpair
        have hpos : ((firstPt D.pos D.poly w1 (if w1 = id1.1.1.1 then id1.1.1.2 else id1.1.1.1)).1 - (D.pos w1).1) *
            ((firstPt D.pos D.poly w1 (if w1 = id2.1.1.1 then id2.1.1.2 else id2.1.1.1)).1 - (D.pos w1).1) > 0 := by
          have hs := hspec1.2.2.2.2
          simp only [sameSidePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact hs.2.2.2
        have hor := (hpair.2.2 w1 hspec1.1 hspec1.2.1 hspec1.2.2.1).2 hpos
        have hp1' := hp1; have hp2' := hp2
        simp only [crossPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp1' hp2'
        rcases hp1'.2 with ⟨r1, hr11, hr12⟩
        rcases hp2'.2 with ⟨r2, hr21, hr22⟩
        have hr11c := segOpen_subset_segClosed _ _ hr11
        have hr12c := segOpen_subset_segClosed _ _ hr12
        have hr21c := segOpen_subset_segClosed _ _ hr21
        have hr22c := segOpen_subset_segClosed _ _ hr22
        rw [hsegOf_proj p1.1 (hcopy_of_cross p1 hp1).1] at hr11c
        rw [hsegOf_proj p1.2 (hcopy_of_cross p1 hp1).2.1] at hr12c
        rw [hsegOf_proj p2.1 (hcopy_of_cross p2 hp2).1, ← hid1] at hr21c
        rw [hsegOf_proj p2.2 (hcopy_of_cross p2 hp2).2.1, ← hid2] at hr22c
        have hd1 := hspec1.2.2.2.1
        have hd2 := hspec2.2.2.2.1
        have hbool_xor : ∀ a b c e : Bool, a ≠ b → c ≠ e → a ≠ c →
            (a = false ∧ b = true ∧ c = true ∧ e = false) ∨
            (a = true ∧ b = false ∧ c = false ∧ e = true) := by decide
        rcases hbool_xor _ _ _ _ hd1 hd2 hne_b with ⟨h1a, h1b, h2a, h2b⟩ | ⟨h1a, h1b, h2a, h2b⟩
        · rw [congrArg (segOfCopy id1) h1a] at hr11c
          rw [congrArg (segOfCopy id2) h1b] at hr12c
          rw [congrArg (segOfCopy id1) h2a] at hr21c
          rw [congrArg (segOfCopy id2) h2b] at hr22c
          simp only [segOfCopy, Bool.false_eq_true, ↓reduceIte] at hr11c hr12c hr21c hr22c
          rcases hor with ⟨hdisj, _⟩ | ⟨hdisj, _⟩
          · exact Set.disjoint_left.mp hdisj hr11c hr12c
          · exact Set.disjoint_left.mp hdisj hr21c hr22c
        · rw [congrArg (segOfCopy id1) h1a] at hr11c
          rw [congrArg (segOfCopy id2) h1b] at hr12c
          rw [congrArg (segOfCopy id1) h2a] at hr21c
          rw [congrArg (segOfCopy id2) h2b] at hr22c
          simp only [segOfCopy, Bool.false_eq_true, ↓reduceIte] at hr11c hr12c hr21c hr22c
          rcases hor with ⟨hdisj, _⟩ | ⟨hdisj, _⟩
          · exact Set.disjoint_left.mp hdisj hr21c hr22c
          · exact Set.disjoint_left.mp hdisj hr11c hr12c
      have hb2 : p1.2.1.1.1 0 = p2.2.1.1.1 0 := by
        have hbool_eq : ∀ a b c e : Bool, a ≠ b → c ≠ e → a = c → b = e := by decide
        exact hbool_eq _ _ _ _ hspec1.2.2.2.1 hspec2.2.2.2.1 hb1
      exact Prod.ext
        (heq_id p1.1 p2.1 (hcopy_of_cross p1 hp1).1 (hcopy_of_cross p2 hp2).1 hid1 hb1)
        (heq_id p1.2 p2.2 (hcopy_of_cross p1 hp1).2.1 (hcopy_of_cross p2 hp2).2.1 hid2 hb2)
  have hcard_le : (crossPairs D').card ≤ T.card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  have hT_card : T.card = 4 * (crossPairs D).card + 2 ^ d * (2 * fStep d) := by
    simp only [T, Finset.card_disjSum, Finset.card_product, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, Finset.card_sigma, card_sameSidePairs, Finset.sum_const, smul_eq_mul,
      Fintype.card_fun, Fintype.card_fin]
    ring
  change (crossPairs D').card ≤ _
  omega

lemma BalancedPLDrawing.step {d C : ℕ} (D : BalancedPLDrawing d)
    (hC : (crossPairs D).card ≤ 2 * C) :
    ∃ D' : BalancedPLDrawing (d + 1),
      (crossPairs D').card ≤ 2 * (4 * C + 2 ^ d * fStep d) := by
  obtain ⟨ε, η, hP⟩ := exists_stepParams D
  refine ⟨mkStepDrawing D hP, ?_⟩
  have h := step_crossPairs_card D hP
  have hmul : 2 ^ d * (2 * fStep d) = 2 * (2 ^ d * fStep d) := by ring
  omega

/-! ## Section 5A: Integer-coordinate PL drawing & verified KD-tree checker -/

lemma vertCode_lt {d : ℕ} (u : Fin d → Bool) : vertCode u < 2 ^ d := by
  induction d with
  | zero => simp [vertCode]
  | succ k ih =>
    simp only [vertCode]
    have h := ih (fun i => u i.succ)
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    cases u 0 <;> simp <;> omega

def codeToVert : (d : ℕ) → ℕ → (Fin d → Bool)
  | 0, _ => fun i => i.elim0
  | d + 1, n => mkV (n % 2 == 1) (codeToVert d (n / 2))

lemma codeToVert_vertCode {d : ℕ} (u : Fin d → Bool) :
    codeToVert d (vertCode u) = u := by
  induction d with
  | zero => funext i; exact i.elim0
  | succ k ih =>
    simp only [codeToVert, vertCode]
    have htail := ih (fun i => u i.succ)
    cases hx : u 0
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have hmod : (2 * vertCode (fun i => u i.succ)) % 2 = 0 := by omega
      have hdiv : (2 * vertCode (fun i => u i.succ)) / 2 = vertCode (fun i => u i.succ) := by omega
      rw [hmod, hdiv, htail]
      funext i; cases i using Fin.cases with
      | zero => simp [mkV, hx]
      | succ j => rfl
    · simp only [↓reduceIte]
      have hmod : (1 + 2 * vertCode (fun i => u i.succ)) % 2 = 1 := by omega
      have hdiv : (1 + 2 * vertCode (fun i => u i.succ)) / 2 = vertCode (fun i => u i.succ) := by omega
      rw [hmod, hdiv, htail]
      funext i; cases i using Fin.cases with
      | zero => simp [mkV, hx]
      | succ j => rfl

lemma vertCode_codeToVert {d : ℕ} {n : ℕ} (hn : n < 2 ^ d) :
    vertCode (codeToVert d n) = n := by
  induction d generalizing n with
  | zero => simp [vertCode]; omega
  | succ k ih =>
    simp only [codeToVert, vertCode]
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hdiv : n / 2 < 2 ^ k := by omega
    have htail : (fun i : Fin k => mkV (n % 2 == 1) (codeToVert k (n / 2)) i.succ) = codeToVert k (n / 2) := by
      funext i; rfl
    rw [htail, ih hdiv]
    have h0 : mkV (n % 2 == 1) (codeToVert k (n / 2)) 0 = (n % 2 == 1) := rfl
    simp only [h0]
    by_cases hm : n % 2 = 1
    · simp [hm]; omega
    · have hm0 : n % 2 = 0 := by omega
      simp [hm0]; omega

def adjCodeB : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | d + 1, a, b =>
    ((a % 2 == b % 2) && adjCodeB d (a / 2) (b / 2)) ||
    ((a % 2 != b % 2) && (a / 2 == b / 2))

lemma hypercube_adj_iff_adjCodeB {d : ℕ} (u v : Fin d → Bool) :
    (hypercube d).Adj u v ↔ adjCodeB d (vertCode u) (vertCode v) = true := by
  induction d with
  | zero =>
    simp only [adjCodeB, Bool.false_eq_true, iff_false]
    intro h
    exact h.ne (funext fun i => i.elim0)
  | succ k ih =>
    rw [hypercube_adj_succ_iff]
    simp only [adjCodeB, vertCode, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    have hdiv_u : ((if u 0 then 1 else 0) + 2 * vertCode (fun i => u i.succ)) / 2 =
        vertCode (fun i => u i.succ) := by
      cases u 0
      · simp
      · simp; omega
    have hdiv_v : ((if v 0 then 1 else 0) + 2 * vertCode (fun i => v i.succ)) / 2 =
        vertCode (fun i => v i.succ) := by
      cases v 0
      · simp
      · simp; omega
    have hmod_u : ((if u 0 then 1 else 0) + 2 * vertCode (fun i => u i.succ)) % 2 =
        if u 0 then 1 else 0 := by cases u 0 <;> simp
    have hmod_v : ((if v 0 then 1 else 0) + 2 * vertCode (fun i => v i.succ)) % 2 =
        if v 0 then 1 else 0 := by cases v 0 <;> simp
    rw [hdiv_u, hdiv_v, hmod_u, hmod_v, ← ih (fun i => u i.succ) (fun i => v i.succ)]
    have hEq : ((if u 0 then 1 else 0) = (if v 0 then 1 else 0)) ↔ u 0 = v 0 := by
      cases u 0 <;> cases v 0 <;> simp
    have hNe : ((if u 0 then 1 else 0) ≠ (if v 0 then 1 else 0)) ↔ u 0 ≠ v 0 := by
      cases u 0 <;> cases v 0 <;> simp
    have hTail : (vertCode (fun i : Fin k => u i.succ) = vertCode (fun i : Fin k => v i.succ)) ↔
        ((fun i : Fin k => u i.succ) = (fun i : Fin k => v i.succ)) :=
      ⟨fun h => vertCode_inj h, fun h => congrArg vertCode h⟩
    rw [hEq, hNe, hTail]

abbrev IPt := ℤ × ℤ

def toPt (p : IPt) : Pt := ((p.1 : ℝ), (p.2 : ℝ))

lemma toPt_inj : Function.Injective toPt := by
  intro a b h
  have h1 : (a.1 : ℝ) = (b.1 : ℝ) := congrArg Prod.fst h
  have h2 : (a.2 : ℝ) = (b.2 : ℝ) := congrArg Prod.snd h
  exact Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)

def orientI (a b c : IPt) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def orientR (a b c : Pt) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

lemma orientR_toPt (a b c : IPt) :
    orientR (toPt a) (toPt b) (toPt c) = (orientI a b c : ℝ) := by
  unfold orientR orientI toPt
  push_cast
  rfl

lemma orientR_segPt (a b c d : Pt) (t : ℝ) :
    orientR a b (segPt c d t) = (1 - t) * orientR a b c + t * orientR a b d := by
  unfold orientR segPt
  ring

lemma orientR_eq_zero_of_mem_segClosed {a b p : Pt} (hp : p ∈ segClosed a b) :
    orientR a b p = 0 := by
  rcases hp with ⟨t, _, rfl⟩
  unfold orientR segPt
  ring

lemma orientR_mul_pos_disjoint {a b c d : Pt} (h : 0 < orientR a b c * orientR a b d) :
    Disjoint (segClosed a b) (segClosed c d) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  have h0 : orientR a b p = 0 := orientR_eq_zero_of_mem_segClosed hp1
  rcases hp2 with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [orientR_segPt] at h0
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul h.ne') with hneg | hpos
  · have hd : orientR a b d < 0 := by nlinarith
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · linarith
    · nlinarith
  · have hd : 0 < orientR a b d := by nlinarith
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · linarith
    · nlinarith

lemma segClosed_x_bounds {a b p : Pt} (hp : p ∈ segClosed a b) :
    min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 := by
  rcases hp with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [segPt]
  have h1 : min a.1 b.1 ≤ a.1 := min_le_left _ _
  have h2 : min a.1 b.1 ≤ b.1 := min_le_right _ _
  have h3 : a.1 ≤ max a.1 b.1 := le_max_left _ _
  have h4 : b.1 ≤ max a.1 b.1 := le_max_right _ _
  exact ⟨by nlinarith, by nlinarith⟩

lemma segClosed_y_bounds {a b p : Pt} (hp : p ∈ segClosed a b) :
    min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2 := by
  rcases hp with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  simp only [segPt]
  have h1 : min a.2 b.2 ≤ a.2 := min_le_left _ _
  have h2 : min a.2 b.2 ≤ b.2 := min_le_right _ _
  have h3 : a.2 ≤ max a.2 b.2 := le_max_left _ _
  have h4 : b.2 ≤ max a.2 b.2 := le_max_right _ _
  exact ⟨by nlinarith, by nlinarith⟩

lemma bbox_disjoint_x {a b c d : Pt} (h : max a.1 b.1 < min c.1 d.1) :
    Disjoint (segClosed a b) (segClosed c d) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  linarith [(segClosed_x_bounds hp1).2, (segClosed_x_bounds hp2).1]

lemma bbox_disjoint_y {a b c d : Pt} (h : max a.2 b.2 < min c.2 d.2) :
    Disjoint (segClosed a b) (segClosed c d) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  linarith [(segClosed_y_bounds hp1).2, (segClosed_y_bounds hp2).1]

def crossDetI (a b c d : IPt) : ℤ :=
  (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)

lemma slope_ne_of_crossDetI_ne_zero {a b c d : IPt}
    (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1) (h : crossDetI a b c d ≠ 0) :
    slope (toPt a) (toPt b) ≠ slope (toPt c) (toPt d) := by
  intro heq
  apply h
  have h1 : ((b.1 : ℝ) - (a.1 : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.symm)
  have h2 : ((d.1 : ℝ) - (c.1 : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hcd.symm)
  unfold slope toPt at heq
  have hmul : ((b.2 : ℝ) - (a.2 : ℝ)) * ((d.1 : ℝ) - (c.1 : ℝ)) =
      ((d.2 : ℝ) - (c.2 : ℝ)) * ((b.1 : ℝ) - (a.1 : ℝ)) := by
    field_simp at heq
    linarith
  have hcast : (crossDetI a b c d : ℝ) = 0 := by
    unfold crossDetI; push_cast; linarith
  exact Int.cast_injective (hcast.trans Int.cast_zero.symm)

lemma strict_cross_of_orientI {a b c d : IPt}
    (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1)
    (h12 : orientI a b c * orientI a b d < 0)
    (h34 : orientI c d a * orientI c d b < 0) :
    slope (toPt a) (toPt b) ≠ slope (toPt c) (toPt d) ∧
    segClosed (toPt a) (toPt b) ∩ segClosed (toPt c) (toPt d) ⊆
      segOpen (toPt a) (toPt b) ∩ segOpen (toPt c) (toPt d) ∧
    ∀ p ∈ segClosed (toPt a) (toPt b) ∩ segClosed (toPt c) (toPt d),
      ((orientI c d a - orientI c d b : ℤ) : ℝ) * p.1 =
        ((a.1 * (-orientI c d b) + b.1 * orientI c d a : ℤ) : ℝ) ∧
      ((orientI c d a - orientI c d b : ℤ) : ℝ) * p.2 =
        ((a.2 * (-orientI c d b) + b.2 * orientI c d a : ℤ) : ℝ) := by
  have hdet_eq : orientI c d a - orientI c d b = crossDetI a b c d := by
    unfold orientI crossDetI; ring
  have hdiff_ne : orientI c d a - orientI c d b ≠ 0 := by
    intro heq
    have h3eq4 : orientI c d a = orientI c d b := by omega
    rw [h3eq4] at h34
    nlinarith
  have hdet_ne : crossDetI a b c d ≠ 0 := by omega
  have hsl_ne := slope_ne_of_crossDetI_ne_zero hab hcd hdet_ne
  refine ⟨hsl_ne, ?_, ?_⟩
  · rintro p ⟨⟨t, ⟨ht0, ht1⟩, hpt⟩, ⟨s, ⟨hs0, hs1⟩, hps⟩⟩
    have ho_ab : orientR (toPt a) (toPt b) p = 0 := orientR_eq_zero_of_mem_segClosed ⟨t, ⟨ht0, ht1⟩, hpt⟩
    have ho_cd : orientR (toPt c) (toPt d) p = 0 := orientR_eq_zero_of_mem_segClosed ⟨s, ⟨hs0, hs1⟩, hps⟩
    rw [hpt, orientR_segPt, orientR_toPt, orientR_toPt] at ho_cd
    rw [hps, orientR_segPt, orientR_toPt, orientR_toPt] at ho_ab
    have h12r : (orientI a b c : ℝ) * (orientI a b d : ℝ) < 0 := by exact_mod_cast h12
    have h34r : (orientI c d a : ℝ) * (orientI c d b : ℝ) < 0 := by exact_mod_cast h34
    have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le ht0 with rfl | h
      · simp at ho_cd; rw [ho_cd] at h34; simp at h34
      · exact h
    have ht_lt1 : t < 1 := by
      rcases eq_or_lt_of_le ht1 with rfl | h
      · simp at ho_cd; rw [ho_cd] at h34; simp at h34
      · exact h
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le hs0 with rfl | h
      · simp at ho_ab; rw [ho_ab] at h12; simp at h12
      · exact h
    have hs_lt1 : s < 1 := by
      rcases eq_or_lt_of_le hs1 with rfl | h
      · simp at ho_ab; rw [ho_ab] at h12; simp at h12
      · exact h
    exact ⟨⟨t, ⟨ht_pos, ht_lt1⟩, hpt⟩, ⟨s, ⟨hs_pos, hs_lt1⟩, hps⟩⟩
  · rintro p ⟨⟨t, _, hpt⟩, hp2⟩
    have ho_cd : orientR (toPt c) (toPt d) p = 0 := orientR_eq_zero_of_mem_segClosed hp2
    rw [hpt, orientR_segPt, orientR_toPt, orientR_toPt] at ho_cd
    have ht_eq : ((orientI c d a : ℝ) - (orientI c d b : ℝ)) * t = (orientI c d a : ℝ) := by linarith
    have h1mt_eq : ((orientI c d a : ℝ) - (orientI c d b : ℝ)) * (1 - t) = -(orientI c d b : ℝ) := by linarith
    rw [hpt]
    simp only [segPt, toPt]
    push_cast
    constructor
    · calc ((orientI c d a : ℝ) - (orientI c d b : ℝ)) * ((1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ))
          = (((orientI c d a : ℝ) - (orientI c d b : ℝ)) * (1 - t)) * (a.1 : ℝ) +
            (((orientI c d a : ℝ) - (orientI c d b : ℝ)) * t) * (b.1 : ℝ) := by ring
        _ = -(orientI c d b : ℝ) * (a.1 : ℝ) + (orientI c d a : ℝ) * (b.1 : ℝ) := by rw [h1mt_eq, ht_eq]
        _ = (a.1 : ℝ) * -(orientI c d b : ℝ) + (b.1 : ℝ) * (orientI c d a : ℝ) := by ring
    · calc ((orientI c d a : ℝ) - (orientI c d b : ℝ)) * ((1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ))
          = (((orientI c d a : ℝ) - (orientI c d b : ℝ)) * (1 - t)) * (a.2 : ℝ) +
            (((orientI c d a : ℝ) - (orientI c d b : ℝ)) * t) * (b.2 : ℝ) := by ring
        _ = -(orientI c d b : ℝ) * (a.2 : ℝ) + (orientI c d a : ℝ) * (b.2 : ℝ) := by rw [h1mt_eq, ht_eq]
        _ = (a.2 : ℝ) * -(orientI c d b : ℝ) + (b.2 : ℝ) * (orientI c d a : ℝ) := by ring

def HalfBox (x0 x1 y0 y1 : ℤ) : Set Pt :=
  {p : Pt | (x0 : ℝ) ≤ p.1 ∧ p.1 < (x1 : ℝ) ∧ (y0 : ℝ) ≤ p.2 ∧ p.2 < (y1 : ℝ)}

def ptInHalfBoxI (a b : IPt) (o3 o4 x0 x1 y0 y1 : ℤ) : Bool :=
  let denom := o3 - o4
  let nx := a.1 * (-o4) + b.1 * o3
  let ny := a.2 * (-o4) + b.2 * o3
  if 0 < denom then
    decide (x0 * denom ≤ nx) && decide (nx < x1 * denom) &&
    decide (y0 * denom ≤ ny) && decide (ny < y1 * denom)
  else
    decide (x1 * denom < nx) && decide (nx ≤ x0 * denom) &&
    decide (y1 * denom < ny) && decide (ny ≤ y0 * denom)

lemma ptInHalfBoxI_of_mem {a b c d : IPt} {x0 x1 y0 y1 : ℤ} {p : Pt}
    (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1)
    (h12 : orientI a b c * orientI a b d < 0)
    (h34 : orientI c d a * orientI c d b < 0)
    (hp : p ∈ segClosed (toPt a) (toPt b) ∩ segClosed (toPt c) (toPt d))
    (hbox : p ∈ HalfBox x0 x1 y0 y1) :
    ptInHalfBoxI a b (orientI c d a) (orientI c d b) x0 x1 y0 y1 = true := by
  have hcr := (strict_cross_of_orientI hab hcd h12 h34).2.2 p hp
  set denom : ℤ := orientI c d a - orientI c d b
  set nx : ℤ := a.1 * (-orientI c d b) + b.1 * orientI c d a
  set ny : ℤ := a.2 * (-orientI c d b) + b.2 * orientI c d a
  have hden_ne : denom ≠ 0 := by
    intro h; have : orientI c d a = orientI c d b := by omega
    rw [this] at h34; nlinarith
  unfold ptInHalfBoxI
  dsimp only
  change (if 0 < denom then _ else _) = true
  rcases hbox with ⟨hx0, hx1, hy0, hy1⟩
  by_cases hpos : 0 < denom
  · rw [if_pos hpos]
    have hden_r : (0 : ℝ) < (denom : ℝ) := by exact_mod_cast hpos
    have h1 : (x0 * denom : ℝ) ≤ (nx : ℝ) := by rw [← hcr.1]; nlinarith
    have h2 : (nx : ℝ) < (x1 * denom : ℝ) := by rw [← hcr.1]; nlinarith
    have h3 : (y0 * denom : ℝ) ≤ (ny : ℝ) := by rw [← hcr.2]; nlinarith
    have h4 : (ny : ℝ) < (y1 * denom : ℝ) := by rw [← hcr.2]; nlinarith
    have h1' : x0 * denom ≤ nx := by exact_mod_cast h1
    have h2' : nx < x1 * denom := by exact_mod_cast h2
    have h3' : y0 * denom ≤ ny := by exact_mod_cast h3
    have h4' : ny < y1 * denom := by exact_mod_cast h4
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩
  · rw [if_neg hpos]
    have hneg : denom < 0 := by omega
    have hden_r : (denom : ℝ) < (0 : ℝ) := by exact_mod_cast hneg
    have h1 : (x1 * denom : ℝ) < (nx : ℝ) := by rw [← hcr.1]; nlinarith
    have h2 : (nx : ℝ) ≤ (x0 * denom : ℝ) := by rw [← hcr.1]; nlinarith
    have h3 : (y1 * denom : ℝ) < (ny : ℝ) := by rw [← hcr.2]; nlinarith
    have h4 : (ny : ℝ) ≤ (y0 * denom : ℝ) := by rw [← hcr.2]; nlinarith
    have h1' : x1 * denom < nx := by exact_mod_cast h1
    have h2' : nx ≤ x0 * denom := by exact_mod_cast h2
    have h3' : y1 * denom < ny := by exact_mod_cast h3
    have h4' : ny ≤ y0 * denom := by exact_mod_cast h4
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩

structure ISeg where
  eid : ℕ
  segIdx : ℕ
  u : ℕ
  v : ℕ
  nSegs : ℕ
  x1 : ℤ
  y1 : ℤ
  x2 : ℤ
  y2 : ℤ
  deriving DecidableEq

def ISeg.a (s : ISeg) : IPt := (s.x1, s.y1)
def ISeg.b (s : ISeg) : IPt := (s.x2, s.y2)

def isDisjointI (s1 s2 : ISeg) : Bool :=
  let maxX1 := max s1.x1 s1.x2
  let minX1 := min s1.x1 s1.x2
  let maxX2 := max s2.x1 s2.x2
  let minX2 := min s2.x1 s2.x2
  if maxX1 < minX2 || maxX2 < minX1 then true
  else
    let maxY1 := max s1.y1 s1.y2
    let minY1 := min s1.y1 s1.y2
    let maxY2 := max s2.y1 s2.y2
    let minY2 := min s2.y1 s2.y2
    if maxY1 < minY2 || maxY2 < minY1 then true
    else
      let o1 := orientI s1.a s1.b s2.a
      let o2 := orientI s1.a s1.b s2.b
      if 0 < o1 * o2 then true
      else
        let o3 := orientI s2.a s2.b s1.a
        let o4 := orientI s2.a s2.b s1.b
        decide (0 < o3 * o4)

lemma isDisjointI_sound {s1 s2 : ISeg} (h : isDisjointI s1 s2 = true) :
    Disjoint (segClosed (toPt s1.a) (toPt s1.b)) (segClosed (toPt s2.a) (toPt s2.b)) := by
  unfold isDisjointI at h
  dsimp only at h
  split_ifs at h with hx hy ho12
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with h1 | h2
    · exact bbox_disjoint_x (by dsimp only [ISeg.a, ISeg.b, toPt]; exact_mod_cast h1)
    · exact (bbox_disjoint_x (by dsimp only [ISeg.a, ISeg.b, toPt]; exact_mod_cast h2)).symm
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hy
    rcases hy with h1 | h2
    · exact bbox_disjoint_y (by dsimp only [ISeg.a, ISeg.b, toPt]; exact_mod_cast h1)
    · exact (bbox_disjoint_y (by dsimp only [ISeg.a, ISeg.b, toPt]; exact_mod_cast h2)).symm
  · have h' : 0 < orientR (toPt s1.a) (toPt s1.b) (toPt s2.a) * orientR (toPt s1.a) (toPt s1.b) (toPt s2.b) := by
      rw [orientR_toPt, orientR_toPt]; exact_mod_cast ho12
    exact orientR_mul_pos_disjoint h'
  · simp only [decide_eq_true_eq] at h
    have h' : 0 < orientR (toPt s2.a) (toPt s2.b) (toPt s1.a) * orientR (toPt s2.a) (toPt s2.b) (toPt s1.b) := by
      rw [orientR_toPt, orientR_toPt]; exact_mod_cast h
    exact (orientR_mul_pos_disjoint h').symm

def sharedEndCleanI (s1 s2 : ISeg) : Bool :=
  let chk (w1 w2 : ℕ) (p1 o1 p2 o2 : IPt) : Bool :=
    (w1 == w2) && (p1 == p2) &&
    (decide (crossDetI p1 o1 p2 o2 ≠ 0) || decide ((o1.1 - p1.1) * (o2.1 - p2.1) < 0))
  ((s1.segIdx == 0) && (s2.segIdx == 0) && chk s1.u s2.u s1.a s1.b s2.a s2.b) ||
  ((s1.segIdx == 0) && (s2.segIdx + 1 == s2.nSegs) && chk s1.u s2.v s1.a s1.b s2.b s2.a) ||
  ((s1.segIdx + 1 == s1.nSegs) && (s2.segIdx == 0) && chk s1.v s2.u s1.b s1.a s2.a s2.b) ||
  ((s1.segIdx + 1 == s1.nSegs) && (s2.segIdx + 1 == s2.nSegs) && chk s1.v s2.v s1.b s1.a s2.b s2.a)

lemma sharedEndCleanI_sound {s1 s2 : ISeg}
    (hnv1 : s1.x1 ≠ s1.x2) (hnv2 : s2.x1 ≠ s2.x2)
    (h : sharedEndCleanI s1 s2 = true)
    (posFn : ℕ → IPt)
    (h1a : s1.segIdx = 0 → s1.a = posFn s1.u)
    (h1b : s1.segIdx + 1 = s1.nSegs → s1.b = posFn s1.v)
    (_h2a : s2.segIdx = 0 → s2.a = posFn s2.u)
    (_h2b : s2.segIdx + 1 = s2.nSegs → s2.b = posFn s2.v) :
    (∃ w : ℕ, (w = s1.u ∨ w = s1.v) ∧ (w = s2.u ∨ w = s2.v) ∧
      segClosed (toPt s1.a) (toPt s1.b) ∩ segClosed (toPt s2.a) (toPt s2.b) = {toPt (posFn w)}) ∧
    ¬ (segOpen (toPt s1.a) (toPt s1.b) ∩ segOpen (toPt s2.a) (toPt s2.b)).Nonempty := by
  have haux : ∀ (w1 w2 : ℕ) (p1 o1 p2 o2 : IPt),
      p1.1 ≠ o1.1 → p2.1 ≠ o2.1 →
      w1 = w2 → p1 = p2 →
      (crossDetI p1 o1 p2 o2 ≠ 0 ∨ (o1.1 - p1.1) * (o2.1 - p2.1) < 0) →
      segClosed (toPt p1) (toPt o1) ∩ segClosed (toPt p2) (toPt o2) = {toPt p1} ∧
      ¬ (segOpen (toPt p1) (toPt o1) ∩ segOpen (toPt p2) (toPt o2)).Nonempty := by
    intro w1 w2 p1 o1 p2 o2 ho1 ho2 _ hp12 hcond
    subst hp12
    have hnv1' : (toPt p1).1 ≠ (toPt o1).1 := by dsimp only [toPt]; exact_mod_cast ho1
    have hnv2' : (toPt p1).1 ≠ (toPt o2).1 := by dsimp only [toPt]; exact_mod_cast ho2
    have hsing : segClosed (toPt p1) (toPt o1) ∩ segClosed (toPt p1) (toPt o2) = {toPt p1} := by
      refine segClosed_inter_at_shared_pt hnv1' hnv2' ?_
      rcases hcond with hdet | hneg
      · left; exact slope_ne_of_crossDetI_ne_zero ho1 ho2 hdet
      · right; dsimp only [toPt]; exact_mod_cast hneg
    refine ⟨hsing, ?_⟩
    rintro ⟨q, hq1, hq2⟩
    have hq_eq : q = toPt p1 := mem_singleton_iff.mp (hsing ▸ ⟨segOpen_subset_segClosed _ _ hq1, segOpen_subset_segClosed _ _ hq2⟩)
    exact left_notMem_segOpen hnv1' (hq_eq ▸ hq1)
  unfold sharedEndCleanI at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (((⟨⟨hi1, hi2⟩, ⟨⟨hw, hp⟩, hcond⟩⟩ | ⟨⟨hi1, hi2⟩, ⟨⟨hw, hp⟩, hcond⟩⟩) |
                  ⟨⟨hi1, hi2⟩, ⟨⟨hw, hp⟩, hcond⟩⟩) | ⟨⟨hi1, hi2⟩, ⟨⟨hw, hp⟩, hcond⟩⟩)
  · have hr := haux s1.u s2.u s1.a s1.b s2.a s2.b hnv1 hnv2 hw hp hcond
    exact ⟨⟨s1.u, Or.inl rfl, Or.inl hw, by rw [← h1a hi1]; exact hr.1⟩, hr.2⟩
  · have hr := haux s1.u s2.v s1.a s1.b s2.b s2.a hnv1 hnv2.symm hw hp hcond
    rw [segClosed_symm (a := toPt s2.a) (b := toPt s2.b)] at hr
    rw [segOpen_symm (a := toPt s2.a) (b := toPt s2.b)] at hr
    exact ⟨⟨s1.u, Or.inl rfl, Or.inr hw, by rw [← h1a hi1]; exact hr.1⟩, hr.2⟩
  · have hr := haux s1.v s2.u s1.b s1.a s2.a s2.b hnv1.symm hnv2 hw hp hcond
    rw [segClosed_symm (a := toPt s1.a) (b := toPt s1.b)] at hr
    rw [segOpen_symm (a := toPt s1.a) (b := toPt s1.b)] at hr
    exact ⟨⟨s1.v, Or.inr rfl, Or.inl hw, by rw [← h1b hi1]; exact hr.1⟩, hr.2⟩
  · have hr := haux s1.v s2.v s1.b s1.a s2.b s2.a hnv1.symm hnv2.symm hw hp hcond
    rw [segClosed_symm (a := toPt s1.a) (b := toPt s1.b), segClosed_symm (a := toPt s2.a) (b := toPt s2.b)] at hr
    rw [segOpen_symm (a := toPt s1.a) (b := toPt s1.b), segOpen_symm (a := toPt s2.a) (b := toPt s2.b)] at hr
    exact ⟨⟨s1.v, Or.inr rfl, Or.inr hw, by rw [← h1b hi1]; exact hr.1⟩, hr.2⟩

def checkPairBox (x0 x1 y0 y1 : ℤ) (s1 s2 : ISeg) : Option ℕ :=
  if s1.eid == s2.eid then
    if s1.segIdx == s2.segIdx || s1.segIdx + 1 == s2.segIdx || s2.segIdx + 1 == s1.segIdx then
      some 0
    else if isDisjointI s1 s2 then
      some 0
    else
      none
  else if isDisjointI s1 s2 then
    some 0
  else if sharedEndCleanI s1 s2 then
    some 0
  else
    let o1 := orientI s1.a s1.b s2.a
    let o2 := orientI s1.a s1.b s2.b
    let o3 := orientI s2.a s2.b s1.a
    let o4 := orientI s2.a s2.b s1.b
    if o1 * o2 < 0 && o3 * o4 < 0 then
      if ptInHalfBoxI s1.a s1.b o3 o4 x0 x1 y0 y1 then some 1 else some 0
    else
      none

def PairClean (posFn : ℕ → IPt) (s1 s2 : ISeg) : Prop :=
  if s1.eid = s2.eid then
    s1.segIdx = s2.segIdx ∨ s1.segIdx + 1 = s2.segIdx ∨ s2.segIdx + 1 = s1.segIdx ∨
    Disjoint (segClosed (toPt s1.a) (toPt s1.b)) (segClosed (toPt s2.a) (toPt s2.b))
  else
    Disjoint (segClosed (toPt s1.a) (toPt s1.b)) (segClosed (toPt s2.a) (toPt s2.b)) ∨
    (∃ w : ℕ, (w = s1.u ∨ w = s1.v) ∧ (w = s2.u ∨ w = s2.v) ∧
      segClosed (toPt s1.a) (toPt s1.b) ∩ segClosed (toPt s2.a) (toPt s2.b) = {toPt (posFn w)}) ∨
    (slope (toPt s1.a) (toPt s1.b) ≠ slope (toPt s2.a) (toPt s2.b) ∧
      segClosed (toPt s1.a) (toPt s1.b) ∩ segClosed (toPt s2.a) (toPt s2.b) ⊆
      segOpen (toPt s1.a) (toPt s1.b) ∩ segOpen (toPt s2.a) (toPt s2.b))

lemma pairClean_symm {posFn : ℕ → IPt} {s1 s2 : ISeg} (h : PairClean posFn s1 s2) :
    PairClean posFn s2 s1 := by
  unfold PairClean at h ⊢
  by_cases he : s1.eid = s2.eid
  · rw [if_pos he] at h; rw [if_pos he.symm]
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inr h4.symm))
  · rw [if_neg he] at h; rw [if_neg (Ne.symm he)]
    rcases h with hd | ⟨w, hw1, hw2, hsing⟩ | ⟨hsl, hsub⟩
    · exact Or.inl hd.symm
    · exact Or.inr (Or.inl ⟨w, hw2, hw1, by rw [Set.inter_comm]; exact hsing⟩)
    · exact Or.inr (Or.inr ⟨hsl.symm, by rw [Set.inter_comm, Set.inter_comm (segOpen (toPt s2.a) (toPt s2.b))]; exact hsub⟩)

def CrossesInBox (x0 x1 y0 y1 : ℤ) (s1 s2 : ISeg) : Prop :=
  s1.eid ≠ s2.eid ∧
  (segOpen (toPt s1.a) (toPt s1.b) ∩ segOpen (toPt s2.a) (toPt s2.b) ∩ HalfBox x0 x1 y0 y1).Nonempty

lemma crossesInBox_symm {x0 x1 y0 y1 : ℤ} {s1 s2 : ISeg} (h : CrossesInBox x0 x1 y0 y1 s1 s2) :
    CrossesInBox x0 x1 y0 y1 s2 s1 := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with ⟨p, ⟨hp1, hp2⟩, hbox⟩
  exact ⟨p, ⟨hp2, hp1⟩, hbox⟩

def ValidSeg (posFn : ℕ → IPt) (s : ISeg) : Prop :=
  s.x1 ≠ s.x2 ∧
  (s.segIdx = 0 → s.a = posFn s.u) ∧
  (s.segIdx + 1 = s.nSegs → s.b = posFn s.v)

lemma checkPairBox_sound {posFn : ℕ → IPt} {x0 x1 y0 y1 : ℤ} {s1 s2 : ISeg} {c : ℕ}
    (hv1 : ValidSeg posFn s1) (hv2 : ValidSeg posFn s2)
    (h : checkPairBox x0 x1 y0 y1 s1 s2 = some c) :
    PairClean posFn s1 s2 ∧ (CrossesInBox x0 x1 y0 y1 s1 s2 → c = 1) := by
  unfold checkPairBox at h
  by_cases he : s1.eid = s2.eid
  · simp only [he, beq_self_eq_true, ↓reduceIte] at h
    unfold PairClean; rw [if_pos he]
    split_ifs at h with hadj hdisj
    · simp only [Bool.or_eq_true, beq_iff_eq] at hadj
      refine ⟨?_, fun hc => (hc.1 he).elim⟩
      rcases hadj with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
    · exact ⟨Or.inr (Or.inr (Or.inr (isDisjointI_sound hdisj))), fun hc => (hc.1 he).elim⟩
  · have hbeq : (s1.eid == s2.eid) = false := beq_false_of_ne he
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
    unfold PairClean; rw [if_neg he]
    by_cases hdisj : isDisjointI s1 s2 = true
    · rw [if_pos hdisj] at h
      have hd := isDisjointI_sound hdisj
      refine ⟨Or.inl hd, fun hc => ?_⟩
      rcases hc.2 with ⟨p, ⟨hp1, hp2⟩, _⟩
      exact (Set.disjoint_left.mp hd (segOpen_subset_segClosed _ _ hp1) (segOpen_subset_segClosed _ _ hp2)).elim
    · rw [if_neg hdisj] at h
      by_cases hsh : sharedEndCleanI s1 s2 = true
      · rw [if_pos hsh] at h
        have hs := sharedEndCleanI_sound hv1.1 hv2.1 hsh posFn hv1.2.1 hv1.2.2 hv2.2.1 hv2.2.2
        refine ⟨Or.inr (Or.inl hs.1), fun hc => ?_⟩
        rcases hc.2 with ⟨p, hp, _⟩
        exact (hs.2 ⟨p, hp⟩).elim
      · rw [if_neg hsh] at h
        split_ifs at h with hcr hbox
        · simp only [Option.some.injEq] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcr
          have hst := strict_cross_of_orientI hv1.1 hv2.1 hcr.1 hcr.2
          exact ⟨Or.inr (Or.inr ⟨hst.1, hst.2.1⟩), fun _ => h.symm⟩
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcr
          have hst := strict_cross_of_orientI hv1.1 hv2.1 hcr.1 hcr.2
          refine ⟨Or.inr (Or.inr ⟨hst.1, hst.2.1⟩), fun hc => ?_⟩
          exfalso
          rcases hc.2 with ⟨p, ⟨hp1, hp2⟩, hpb⟩
          have ht := ptInHalfBoxI_of_mem hv1.1 hv2.1 hcr.1 hcr.2
            ⟨segOpen_subset_segClosed _ _ hp1, segOpen_subset_segClosed _ _ hp2⟩ hpb
          exact hbox ht

def checkOneAgainst (x0 x1 y0 y1 : ℤ) (s : ISeg) : List ISeg → Option ℕ
  | [] => some 0
  | t :: rest =>
    match checkPairBox x0 x1 y0 y1 s t, checkOneAgainst x0 x1 y0 y1 s rest with
    | some c1, some c2 => some (c1 + c2)
    | _, _ => none

def checkAllPairs (x0 x1 y0 y1 : ℤ) : List ISeg → Option ℕ
  | [] => some 0
  | s :: rest =>
    match checkOneAgainst x0 x1 y0 y1 s rest, checkAllPairs x0 x1 y0 y1 rest with
    | some c1, some c2 => some (c1 + c2)
    | _, _ => none

noncomputable def crossInBoxSet (x0 x1 y0 y1 : ℤ) (segs : List ISeg) : Finset (ISeg × ISeg) := by
  classical
  exact (segs.toFinset ×ˢ segs.toFinset).filter fun p =>
    p.1.eid < p.2.eid ∧ CrossesInBox x0 x1 y0 y1 p.1 p.2

def BoxVerified (posFn : ℕ → IPt) (x0 x1 y0 y1 : ℤ) (segs : List ISeg) (c : ℕ) : Prop :=
  (∀ s1 ∈ segs, ∀ s2 ∈ segs,
    (segClosed (toPt s1.a) (toPt s1.b) ∩ segClosed (toPt s2.a) (toPt s2.b) ∩ HalfBox x0 x1 y0 y1).Nonempty →
    PairClean posFn s1 s2) ∧
  (crossInBoxSet x0 x1 y0 y1 segs).card ≤ c

lemma checkOneAgainst_sound {posFn : ℕ → IPt} {x0 x1 y0 y1 : ℤ} {s : ISeg} {rest : List ISeg} {c : ℕ}
    (hvs : ValidSeg posFn s) (hvr : ∀ t ∈ rest, ValidSeg posFn t)
    (h : checkOneAgainst x0 x1 y0 y1 s rest = some c) :
    (∀ t ∈ rest, PairClean posFn s t) ∧
    (haveI : DecidablePred (fun t : ISeg => CrossesInBox x0 x1 y0 y1 s t) := Classical.decPred _
     (rest.toFinset.filter fun t => CrossesInBox x0 x1 y0 y1 s t).card ≤ c) := by
  classical
  induction rest generalizing c with
  | nil =>
    simp only [checkOneAgainst, Option.some.injEq] at h
    subst h; simp
  | cons t tl ih =>
    simp only [checkOneAgainst] at h
    cases h1 : checkPairBox x0 x1 y0 y1 s t with
    | none => simp [h1] at h
    | some c1 =>
      cases h2 : checkOneAgainst x0 x1 y0 y1 s tl with
      | none => simp [h1, h2] at h
      | some c2 =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        have hpt := checkPairBox_sound hvs (hvr t (by simp)) h1
        have htl := ih (fun u hu => hvr u (List.mem_cons_of_mem t hu)) h2
        refine ⟨?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hpt.1
          · exact htl.1 u hu'
        · have hsub : ((t :: tl).toFinset.filter fun u => CrossesInBox x0 x1 y0 y1 s u) ⊆
              (if CrossesInBox x0 x1 y0 y1 s t then {t} else ∅) ∪
              (tl.toFinset.filter fun u => CrossesInBox x0 x1 y0 y1 s u) := by
            intro u hu
            simp only [Finset.mem_filter, List.toFinset_cons, Finset.mem_insert] at hu
            rcases hu.1 with rfl | hu'
            · simp [hu.2]
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu', hu.2⟩)
          have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hc1 : (if CrossesInBox x0 x1 y0 y1 s t then ({t} : Finset ISeg) else ∅).card ≤ c1 := by
            split_ifs with hcr
            · simp [hpt.2 hcr]
            · simp
          have htl2 : (tl.toFinset.filter fun u => CrossesInBox x0 x1 y0 y1 s u).card ≤ c2 := by
            convert htl.2
          omega

lemma checkAllPairs_sound {posFn : ℕ → IPt} {x0 x1 y0 y1 : ℤ} {segs : List ISeg} {c : ℕ}
    (hv : ∀ s ∈ segs, ValidSeg posFn s)
    (h : checkAllPairs x0 x1 y0 y1 segs = some c) :
    BoxVerified posFn x0 x1 y0 y1 segs c := by
  classical
  induction segs generalizing c with
  | nil =>
    simp only [checkAllPairs, Option.some.injEq] at h
    subst h
    refine ⟨by simp, ?_⟩
    simp [crossInBoxSet]
  | cons s rest ih =>
    simp only [checkAllPairs] at h
    cases h1 : checkOneAgainst x0 x1 y0 y1 s rest with
    | none => simp [h1] at h
    | some c1 =>
      cases h2 : checkAllPairs x0 x1 y0 y1 rest with
      | none => simp [h1, h2] at h
      | some c2 =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        have hvs := hv s (by simp)
        have hvr : ∀ t ∈ rest, ValidSeg posFn t := fun t ht => hv t (List.mem_cons_of_mem s ht)
        have hone := checkOneAgainst_sound hvs hvr h1
        have hrest := ih hvr h2
        refine ⟨?_, ?_⟩
        · intro s1 hs1 s2 hs2 hint
          rcases List.mem_cons.mp hs1 with rfl | hs1' <;>
          rcases List.mem_cons.mp hs2 with rfl | hs2'
          · unfold PairClean; simp
          · exact hone.1 s2 hs2'
          · exact pairClean_symm (hone.1 s1 hs1')
          · exact hrest.1 s1 hs1' s2 hs2' hint
        · -- Bound crossInBoxSet (s :: rest) by crossInBoxSet rest + filtered rest
          let S_s := rest.toFinset.filter fun t => CrossesInBox x0 x1 y0 y1 s t
          let imgS := S_s.image fun t => if s.eid < t.eid then (s, t) else (t, s)
          have hsub : crossInBoxSet x0 x1 y0 y1 (s :: rest) ⊆ imgS ∪ crossInBoxSet x0 x1 y0 y1 rest := by
            intro p hp
            simp only [crossInBoxSet, Finset.mem_filter, Finset.mem_product, List.toFinset_cons,
              Finset.mem_insert] at hp
            rcases hp with ⟨⟨h1m, h2m⟩, hlt, hcr⟩
            rcases h1m with h1eq | h1r
            · rcases h2m with h2eq | h2r
              · rw [h1eq, h2eq] at hlt; omega
              · apply Finset.mem_union_left
                rw [Finset.mem_image]
                refine ⟨p.2, Finset.mem_filter.mpr ⟨h2r, h1eq ▸ hcr⟩, ?_⟩
                rw [if_pos (h1eq ▸ hlt), ← h1eq]
            · rcases h2m with h2eq | h2r
              · apply Finset.mem_union_left
                rw [Finset.mem_image]
                refine ⟨p.1, Finset.mem_filter.mpr ⟨h1r, crossesInBox_symm (h2eq ▸ hcr)⟩, ?_⟩
                have hnotlt : ¬ (s.eid < p.1.eid) := by rw [← h2eq]; omega
                rw [if_neg hnotlt, ← h2eq]
              · apply Finset.mem_union_right
                simp only [crossInBoxSet, Finset.mem_filter, Finset.mem_product]
                exact ⟨⟨h1r, h2r⟩, hlt, hcr⟩
          have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have himg : imgS.card ≤ S_s.card := Finset.card_image_le
          have hs_le : S_s.card ≤ c1 := by convert hone.2
          have hr_le : (crossInBoxSet x0 x1 y0 y1 rest).card ≤ c2 := hrest.2
          omega

def segInBox (s : ISeg) (x0 x1 y0 y1 : ℤ) : Bool :=
  !(decide (max s.x1 s.x2 < x0) || decide (x1 < min s.x1 s.x2) ||
    decide (max s.y1 s.y2 < y0) || decide (y1 < min s.y1 s.y2))

lemma segInBox_of_mem {s : ISeg} {x0 x1 y0 y1 : ℤ} {p : Pt}
    (hp : p ∈ segClosed (toPt s.a) (toPt s.b)) (hbox : p ∈ HalfBox x0 x1 y0 y1) :
    segInBox s x0 x1 y0 y1 = true := by
  have hx := segClosed_x_bounds hp
  have hy := segClosed_y_bounds hp
  rcases hbox with ⟨hx0, hx1, hy0, hy1⟩
  unfold segInBox
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
  have h1 : (x0 : ℝ) ≤ (max s.x1 s.x2 : ℤ) := by
    have : max (s.x1 : ℝ) (s.x2 : ℝ) = ((max s.x1 s.x2 : ℤ) : ℝ) := Int.cast_max.symm
    rw [← this]; exact le_trans hx0 hx.2
  have h2 : ((min s.x1 s.x2 : ℤ) : ℝ) ≤ (x1 : ℝ) := by
    have : min (s.x1 : ℝ) (s.x2 : ℝ) = ((min s.x1 s.x2 : ℤ) : ℝ) := Int.cast_min.symm
    rw [← this]; exact le_trans hx.1 hx1.le
  have h3 : (y0 : ℝ) ≤ (max s.y1 s.y2 : ℤ) := by
    have : max (s.y1 : ℝ) (s.y2 : ℝ) = ((max s.y1 s.y2 : ℤ) : ℝ) := Int.cast_max.symm
    rw [← this]; exact le_trans hy0 hy.2
  have h4 : ((min s.y1 s.y2 : ℤ) : ℝ) ≤ (y1 : ℝ) := by
    have : min (s.y1 : ℝ) (s.y2 : ℝ) = ((min s.y1 s.y2 : ℤ) : ℝ) := Int.cast_min.symm
    rw [← this]; exact le_trans hy.1 hy1.le
  exact ⟨⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, by exact_mod_cast h3⟩, by exact_mod_cast h4⟩

lemma boxVerified_splitX {posFn : ℕ → IPt} {x0 xm x1 y0 y1 : ℤ} {segs : List ISeg} {cL cR : ℕ}
    (hL : BoxVerified posFn x0 xm y0 y1 (segs.filter fun s => segInBox s x0 xm y0 y1) cL)
    (hR : BoxVerified posFn xm x1 y0 y1 (segs.filter fun s => segInBox s xm x1 y0 y1) cR) :
    BoxVerified posFn x0 x1 y0 y1 segs (cL + cR) := by
  classical
  refine ⟨?_, ?_⟩
  · intro s1 hs1 s2 hs2 ⟨p, ⟨hp1, hp2⟩, hbox⟩
    rcases lt_or_ge p.1 (xm : ℝ) with hlt | hge
    · have hbL : p ∈ HalfBox x0 xm y0 y1 := ⟨hbox.1, hlt, hbox.2.2.1, hbox.2.2.2⟩
      exact hL.1 s1 (List.mem_filter.mpr ⟨hs1, segInBox_of_mem hp1 hbL⟩)
                 s2 (List.mem_filter.mpr ⟨hs2, segInBox_of_mem hp2 hbL⟩) ⟨p, ⟨hp1, hp2⟩, hbL⟩
    · have hbR : p ∈ HalfBox xm x1 y0 y1 := ⟨hge, hbox.2.1, hbox.2.2.1, hbox.2.2.2⟩
      exact hR.1 s1 (List.mem_filter.mpr ⟨hs1, segInBox_of_mem hp1 hbR⟩)
                 s2 (List.mem_filter.mpr ⟨hs2, segInBox_of_mem hp2 hbR⟩) ⟨p, ⟨hp1, hp2⟩, hbR⟩
  · have hsub : crossInBoxSet x0 x1 y0 y1 segs ⊆
        crossInBoxSet x0 xm y0 y1 (segs.filter fun s => segInBox s x0 xm y0 y1) ∪
        crossInBoxSet xm x1 y0 y1 (segs.filter fun s => segInBox s xm x1 y0 y1) := by
      intro p hp
      simp only [crossInBoxSet, Finset.mem_filter, Finset.mem_product, List.mem_toFinset] at hp
      rcases hp with ⟨⟨hs1, hs2⟩, hlt, hne, ⟨q, ⟨hq1, hq2⟩, hbox⟩⟩
      rcases lt_or_ge q.1 (xm : ℝ) with hqL | hqR
      · apply Finset.mem_union_left
        have hbL : q ∈ HalfBox x0 xm y0 y1 := ⟨hbox.1, hqL, hbox.2.2.1, hbox.2.2.2⟩
        simp only [crossInBoxSet, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_filter]
        exact ⟨⟨⟨hs1, segInBox_of_mem (segOpen_subset_segClosed _ _ hq1) hbL⟩,
                ⟨hs2, segInBox_of_mem (segOpen_subset_segClosed _ _ hq2) hbL⟩⟩,
               hlt, hne, ⟨q, ⟨hq1, hq2⟩, hbL⟩⟩
      · apply Finset.mem_union_right
        have hbR : q ∈ HalfBox xm x1 y0 y1 := ⟨hqR, hbox.2.1, hbox.2.2.1, hbox.2.2.2⟩
        simp only [crossInBoxSet, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_filter]
        exact ⟨⟨⟨hs1, segInBox_of_mem (segOpen_subset_segClosed _ _ hq1) hbR⟩,
                ⟨hs2, segInBox_of_mem (segOpen_subset_segClosed _ _ hq2) hbR⟩⟩,
               hlt, hne, ⟨q, ⟨hq1, hq2⟩, hbR⟩⟩
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hL.2 hR.2))

lemma boxVerified_splitY {posFn : ℕ → IPt} {x0 x1 y0 ym y1 : ℤ} {segs : List ISeg} {cL cR : ℕ}
    (hL : BoxVerified posFn x0 x1 y0 ym (segs.filter fun s => segInBox s x0 x1 y0 ym) cL)
    (hR : BoxVerified posFn x0 x1 ym y1 (segs.filter fun s => segInBox s x0 x1 ym y1) cR) :
    BoxVerified posFn x0 x1 y0 y1 segs (cL + cR) := by
  classical
  refine ⟨?_, ?_⟩
  · intro s1 hs1 s2 hs2 ⟨p, ⟨hp1, hp2⟩, hbox⟩
    rcases lt_or_ge p.2 (ym : ℝ) with hlt | hge
    · have hbL : p ∈ HalfBox x0 x1 y0 ym := ⟨hbox.1, hbox.2.1, hbox.2.2.1, hlt⟩
      exact hL.1 s1 (List.mem_filter.mpr ⟨hs1, segInBox_of_mem hp1 hbL⟩)
                 s2 (List.mem_filter.mpr ⟨hs2, segInBox_of_mem hp2 hbL⟩) ⟨p, ⟨hp1, hp2⟩, hbL⟩
    · have hbR : p ∈ HalfBox x0 x1 ym y1 := ⟨hbox.1, hbox.2.1, hge, hbox.2.2.2⟩
      exact hR.1 s1 (List.mem_filter.mpr ⟨hs1, segInBox_of_mem hp1 hbR⟩)
                 s2 (List.mem_filter.mpr ⟨hs2, segInBox_of_mem hp2 hbR⟩) ⟨p, ⟨hp1, hp2⟩, hbR⟩
  · have hsub : crossInBoxSet x0 x1 y0 y1 segs ⊆
        crossInBoxSet x0 x1 y0 ym (segs.filter fun s => segInBox s x0 x1 y0 ym) ∪
        crossInBoxSet x0 x1 ym y1 (segs.filter fun s => segInBox s x0 x1 ym y1) := by
      intro p hp
      simp only [crossInBoxSet, Finset.mem_filter, Finset.mem_product, List.mem_toFinset] at hp
      rcases hp with ⟨⟨hs1, hs2⟩, hlt, hne, ⟨q, ⟨hq1, hq2⟩, hbox⟩⟩
      rcases lt_or_ge q.2 (ym : ℝ) with hqL | hqR
      · apply Finset.mem_union_left
        have hbL : q ∈ HalfBox x0 x1 y0 ym := ⟨hbox.1, hbox.2.1, hbox.2.2.1, hqL⟩
        simp only [crossInBoxSet, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_filter]
        exact ⟨⟨⟨hs1, segInBox_of_mem (segOpen_subset_segClosed _ _ hq1) hbL⟩,
                ⟨hs2, segInBox_of_mem (segOpen_subset_segClosed _ _ hq2) hbL⟩⟩,
               hlt, hne, ⟨q, ⟨hq1, hq2⟩, hbL⟩⟩
      · apply Finset.mem_union_right
        have hbR : q ∈ HalfBox x0 x1 ym y1 := ⟨hbox.1, hbox.2.1, hqR, hbox.2.2.2⟩
        simp only [crossInBoxSet, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_filter]
        exact ⟨⟨⟨hs1, segInBox_of_mem (segOpen_subset_segClosed _ _ hq1) hbR⟩,
                ⟨hs2, segInBox_of_mem (segOpen_subset_segClosed _ _ hq2) hbR⟩⟩,
               hlt, hne, ⟨q, ⟨hq1, hq2⟩, hbR⟩⟩
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hL.2 hR.2))

def kdCheck : ℕ → ℤ → ℤ → ℤ → ℤ → Bool → List ISeg → Option ℕ
  | 0, x0, x1, y0, y1, _, segs => checkAllPairs x0 x1 y0 y1 segs
  | k + 1, x0, x1, y0, y1, splitX, segs =>
    if segs.length ≤ 16 then
      checkAllPairs x0 x1 y0 y1 segs
    else if splitX && decide (x0 + 2 ≤ x1) then
      let xm := (x0 + x1) / 2
      match kdCheck k x0 xm y0 y1 false (segs.filter fun s => segInBox s x0 xm y0 y1),
            kdCheck k xm x1 y0 y1 false (segs.filter fun s => segInBox s xm x1 y0 y1) with
      | some cL, some cR => some (cL + cR)
      | _, _ => none
    else if decide (y0 + 2 ≤ y1) then
      let ym := (y0 + y1) / 2
      match kdCheck k x0 x1 y0 ym true (segs.filter fun s => segInBox s x0 x1 y0 ym),
            kdCheck k x0 x1 ym y1 true (segs.filter fun s => segInBox s x0 x1 ym y1) with
      | some cL, some cR => some (cL + cR)
      | _, _ => none
    else
      checkAllPairs x0 x1 y0 y1 segs

lemma kdCheck_sound {posFn : ℕ → IPt} :
    ∀ (depth : ℕ) (x0 x1 y0 y1 : ℤ) (splitX : Bool) (segs : List ISeg) (c : ℕ),
      (∀ s ∈ segs, ValidSeg posFn s) →
      kdCheck depth x0 x1 y0 y1 splitX segs = some c →
      BoxVerified posFn x0 x1 y0 y1 segs c := by
  intro depth
  induction depth with
  | zero =>
    intro x0 x1 y0 y1 _ segs c hv h
    exact checkAllPairs_sound hv h
  | succ k ih =>
    intro x0 x1 y0 y1 splitX segs c hv h
    simp only [kdCheck] at h
    split_ifs at h with hle hx hy
    · exact checkAllPairs_sound hv h
    · set xm := (x0 + x1) / 2
      cases hL : kdCheck k x0 xm y0 y1 false (segs.filter fun s => segInBox s x0 xm y0 y1) with
      | none => simp [hL] at h
      | some cL =>
        cases hR : kdCheck k xm x1 y0 y1 false (segs.filter fun s => segInBox s xm x1 y0 y1) with
        | none => simp [hL, hR] at h
        | some cR =>
          simp only [hL, hR, Option.some.injEq] at h
          subst h
          exact boxVerified_splitX
            (ih x0 xm y0 y1 false _ cL (fun s hs => hv s (List.mem_filter.mp hs).1) hL)
            (ih xm x1 y0 y1 false _ cR (fun s hs => hv s (List.mem_filter.mp hs).1) hR)
    · set ym := (y0 + y1) / 2
      cases hL : kdCheck k x0 x1 y0 ym true (segs.filter fun s => segInBox s x0 x1 y0 ym) with
      | none => simp [hL] at h
      | some cL =>
        cases hR : kdCheck k x0 x1 ym y1 true (segs.filter fun s => segInBox s x0 x1 ym y1) with
        | none => simp [hL, hR] at h
        | some cR =>
          simp only [hL, hR, Option.some.injEq] at h
          subst h
          exact boxVerified_splitY
            (ih x0 x1 y0 ym true _ cL (fun s hs => hv s (List.mem_filter.mp hs).1) hL)
            (ih x0 x1 ym y1 true _ cR (fun s hs => hv s (List.mem_filter.mp hs).1) hR)
    · exact checkAllPairs_sound hv h

/-! ### Section 5B: Constructing a `BalancedPLDrawing 7` from verified integer data -/

def toISegs : List IPt → List (IPt × IPt)
  | a :: b :: rest => (a, b) :: toISegs (b :: rest)
  | _ => []

lemma toISegs_map_toPt : ∀ pts : List IPt,
    (toISegs pts).map (fun s => (toPt s.1, toPt s.2)) = toSegs (pts.map toPt)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [toISegs, List.map_cons, toSegs]
    exact congrArg ((toPt a, toPt b) :: ·) (toISegs_map_toPt (b :: rest))

lemma toISegs_length (pts : List IPt) :
    (toISegs pts).length = (toSegs (pts.map toPt)).length := by
  rw [← toISegs_map_toPt, List.length_map]

def buildEdgeSegs (eid u v nSegs : ℕ) : ℕ → List (IPt × IPt) → List ISeg
  | _, [] => []
  | idx, (a, b) :: rest =>
    { eid := eid, segIdx := idx, u := u, v := v, nSegs := nSegs,
      x1 := a.1, y1 := a.2, x2 := b.1, y2 := b.2 } ::
      buildEdgeSegs eid u v nSegs (idx + 1) rest

lemma buildEdgeSegs_get {eid u v nSegs start : ℕ} (l : List (IPt × IPt)) (i : ℕ) (hi : i < l.length) :
    { eid := eid, segIdx := start + i, u := u, v := v, nSegs := nSegs,
      x1 := (l[i]'hi).1.1, y1 := (l[i]'hi).1.2,
      x2 := (l[i]'hi).2.1, y2 := (l[i]'hi).2.2 } ∈ buildEdgeSegs eid u v nSegs start l := by
  induction l generalizing start i with
  | nil => simp at hi
  | cons p tl ih =>
    cases i with
    | zero => simp [buildEdgeSegs]
    | succ j =>
      simp only [buildEdgeSegs, List.mem_cons]
      right
      have hj : j < tl.length := by simpa using hi
      have h := ih (start := start + 1) j hj
      have hidx : start + 1 + j = start + (j + 1) := by omega
      rw [hidx] at h
      exact h

lemma mem_buildEdgeSegs {eid u v nSegs start : ℕ} {l : List (IPt × IPt)} {s : ISeg}
    (hs : s ∈ buildEdgeSegs eid u v nSegs start l) :
    ∃ (i : ℕ) (hi : i < l.length),
      s = { eid := eid, segIdx := start + i, u := u, v := v, nSegs := nSegs,
            x1 := (l[i]'hi).1.1, y1 := (l[i]'hi).1.2,
            x2 := (l[i]'hi).2.1, y2 := (l[i]'hi).2.2 } := by
  induction l generalizing start with
  | nil => simp [buildEdgeSegs] at hs
  | cons p tl ih =>
    simp only [buildEdgeSegs, List.mem_cons] at hs
    rcases hs with rfl | hs'
    · exact ⟨0, by simp, by simp⟩
    · rcases ih hs' with ⟨j, hj, rfl⟩
      exact ⟨j + 1, by simpa using hj, by congr 1; omega⟩

def buildAllSegs : ℕ → List (ℕ × ℕ × List IPt) → List ISeg
  | _, [] => []
  | eid, (u, v, pts) :: rest =>
    let ss := toISegs pts
    buildEdgeSegs eid u v ss.length 0 ss ++ buildAllSegs (eid + 1) rest

lemma buildAllSegs_mem_of_getElem (edges : List (ℕ × ℕ × List IPt)) (start : ℕ)
    (k : ℕ) (hk : k < edges.length) (i : ℕ) (hi : i < (toISegs (edges[k]'hk).2.2).length) :
    let e := edges[k]'hk
    let ss := toISegs e.2.2
    { eid := start + k, segIdx := i, u := e.1, v := e.2.1, nSegs := ss.length,
      x1 := (ss[i]'hi).1.1, y1 := (ss[i]'hi).1.2,
      x2 := (ss[i]'hi).2.1, y2 := (ss[i]'hi).2.2 } ∈ buildAllSegs start edges := by
  induction edges generalizing start k with
  | nil => simp at hk
  | cons e0 rest ih =>
    cases k with
    | zero =>
      simp only [buildAllSegs, List.mem_append, List.getElem_cons_zero]
      left
      simpa using buildEdgeSegs_get (eid := start) (u := e0.1) (v := e0.2.1)
        (nSegs := (toISegs e0.2.2).length) (start := 0) (toISegs e0.2.2) i hi
    | succ j =>
      simp only [buildAllSegs, List.mem_append]
      right
      have hj : j < rest.length := by simpa using hk
      have h := ih (start + 1) j hj hi
      have hidx : start + 1 + j = start + (j + 1) := by omega
      simpa [hidx] using h

lemma mem_buildAllSegs {edges : List (ℕ × ℕ × List IPt)} {start : ℕ} {s : ISeg}
    (hs : s ∈ buildAllSegs start edges) :
    ∃ (k : ℕ) (hk : k < edges.length) (i : ℕ) (hi : i < (toISegs (edges[k]'hk).2.2).length),
      let e := edges[k]'hk
      let ss := toISegs e.2.2
      s = { eid := start + k, segIdx := i, u := e.1, v := e.2.1, nSegs := ss.length,
            x1 := (ss[i]'hi).1.1, y1 := (ss[i]'hi).1.2,
            x2 := (ss[i]'hi).2.1, y2 := (ss[i]'hi).2.2 } := by
  induction edges generalizing start with
  | nil => simp [buildAllSegs] at hs
  | cons e0 rest ih =>
    simp only [buildAllSegs, List.mem_append] at hs
    rcases hs with h0 | hr
    · rcases mem_buildEdgeSegs h0 with ⟨i, hi, rfl⟩
      exact ⟨0, by simp, i, hi, by simp⟩
    · rcases ih hr with ⟨j, hj, i, hi, heq⟩
      refine ⟨j + 1, by simpa using hj, i, hi, ?_⟩
      have hidx : start + 1 + j = start + (j + 1) := by omega
      simpa [hidx] using heq

def q7PosFn (pos : List IPt) (u : ℕ) : IPt := pos.getD u (0, 0)

def q7Sigma (u : ℕ) : Bool :=
  (((u &&& 1) ^^^ ((u >>> 1) &&& 1) ^^^ ((u >>> 2) &&& 1) ^^^
    ((u >>> 3) &&& 1) ^^^ ((u >>> 4) &&& 1)) == 1)

def allOrdQ7Edges : List (ℕ × ℕ) :=
  (List.range 128).flatMap fun u =>
    ((List.range 128).filter fun v => decide (u < v) && adjCodeB 7 u v).map fun v => (u, v)

lemma mem_allOrdQ7Edges_iff {p : ℕ × ℕ} :
    p ∈ allOrdQ7Edges ↔ p.1 < 128 ∧ p.2 < 128 ∧ p.1 < p.2 ∧ adjCodeB 7 p.1 p.2 = true := by
  simp only [allOrdQ7Edges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, hlt, hadj⟩, rfl⟩
    exact ⟨hu, hv, hlt, hadj⟩
  · rintro ⟨hu, hv, hlt, hadj⟩
    exact ⟨p.1, hu, p.2, ⟨hv, hlt, hadj⟩, Prod.mk.eta⟩

lemma allOrdQ7Edges_nodup : allOrdQ7Edges.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  have hmem := @mem_allOrdQ7Edges_iff
  -- Direct pairwise distinctness from the nested range construction
  have hr : (List.range 128).Nodup := List.nodup_range
  rw [← List.nodup_iff_pairwise_ne]
  rw [allOrdQ7Edges, List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · apply List.Nodup.map (fun a b h => congrArg Prod.snd h)
    exact List.Nodup.filter _ List.nodup_range
  · refine List.Pairwise.imp (fun {u1 u2} hne => ?_) (List.nodup_iff_pairwise_ne.mp hr)
    intro p hp1 hp2
    simp only [List.mem_map] at hp1 hp2
    rcases hp1 with ⟨v1, _, rfl⟩
    rcases hp2 with ⟨v2, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm

def checkAllDistinctI : List IPt → Bool
  | [] => true
  | a :: rest => rest.all (fun b => a != b) && checkAllDistinctI rest

lemma checkAllDistinctI_nodup : ∀ l : List IPt, checkAllDistinctI l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    simp only [checkAllDistinctI, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    exact List.nodup_cons.mpr ⟨fun hmem => h.1 a hmem rfl, checkAllDistinctI_nodup rest h.2⟩

def checkNonVertI : List IPt → Bool
  | a :: b :: rest => decide (a.1 ≠ b.1) && checkNonVertI (b :: rest)
  | _ => true

lemma checkNonVertI_sound : ∀ pts : List IPt, checkNonVertI pts = true →
    ∀ s ∈ toISegs pts, s.1.1 ≠ s.2.1
  | [], _, _, hs => by simp [toISegs] at hs
  | [_], _, _, hs => by simp [toISegs] at hs
  | a :: b :: rest, h, s, hs => by
    simp only [checkNonVertI, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [toISegs, List.mem_cons] at hs
    rcases hs with rfl | hs'
    · exact h.1
    · exact checkNonVertI_sound (b :: rest) h.2 s hs'

def checkAdjNonParI : List IPt → Bool
  | a :: b :: c :: rest => decide (crossDetI a b b c ≠ 0) && checkAdjNonParI (b :: c :: rest)
  | _ => true

lemma checkAdjNonParI_sound : ∀ pts : List IPt,
    checkNonVertI pts = true → checkAdjNonParI pts = true → AdjNonPar (pts.map toPt)
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | [_, _], _, _ => trivial
  | a :: b :: c :: rest, hnv, hnp => by
    simp only [checkNonVertI, Bool.and_eq_true, decide_eq_true_eq] at hnv
    simp only [checkAdjNonParI, Bool.and_eq_true, decide_eq_true_eq] at hnp
    simp only [List.map_cons, AdjNonPar]
    refine ⟨slope_ne_of_crossDetI_ne_zero hnv.1 hnv.2.1 hnp.1, ?_⟩
    exact checkAdjNonParI_sound (b :: c :: rest)
      (by simp [checkNonVertI, hnv.2.1, hnv.2.2]) hnp.2

def sgnI (x : ℤ) : ℤ := if 0 < x then 1 else -1
def sgnBI (b : Bool) : ℤ := if b then 1 else -1

lemma sgnR_toPt_sub (x : ℤ) : sgnR (x : ℝ) = (sgnI x : ℝ) := by
  unfold sgnR sgnI
  by_cases h : 0 < x
  · have hr : (0 : ℝ) < (x : ℝ) := by exact_mod_cast h
    rw [if_pos h, if_pos hr]; norm_num
  · have hr : ¬ ((0 : ℝ) < (x : ℝ)) := by exact_mod_cast h
    rw [if_neg h, if_neg hr]; norm_num

lemma sgnB_eq_sgnBI (b : Bool) : sgnB b = (sgnBI b : ℝ) := by
  cases b <;> simp [sgnB, sgnBI]

def checkEdgeBasic (pos : List IPt) (e : ℕ × ℕ × List IPt) : Bool :=
  let (u, v, pts) := e
  decide (2 ≤ pts.length) &&
  (pts.head? == some (q7PosFn pos u)) &&
  (pts.getLast? == some (q7PosFn pos v)) &&
  pts.all (fun p => decide (-3000 ≤ p.1) && decide (p.1 < 3000) &&
                    decide (-5000 ≤ p.2) && decide (p.2 < 5000)) &&
  checkNonVertI pts &&
  checkAdjNonParI pts &&
  (let p0 := pts.getD 0 (0, 0)
   let p1 := pts.getD 1 (0, 0)
   let q0 := pts.reverse.getD 0 (0, 0)
   let q1 := pts.reverse.getD 1 (0, 0)
   sgnI (p1.1 - p0.1) * sgnI (q1.1 - q0.1) == -(sgnBI (q7Sigma u) * sgnBI (q7Sigma v)))

def checkVertsBasic (pos : List IPt) (edges : List (ℕ × ℕ × List IPt)) : Bool :=
  (List.range 128).all fun u =>
    let pu := q7PosFn pos u
    let inc := edges.filterMap fun e =>
      if e.1 == u then some (e.2.1, e.2.2.getD 1 (0, 0))
      else if e.2.1 == u then some (e.1, e.2.2.reverse.getD 1 (0, 0))
      else none
    let ldeg := (inc.filter fun r => decide (r.2.1 < pu.1)).length
    let rdeg := (inc.filter fun r => decide (pu.1 < r.2.1)).length
    (ldeg == 3 || rdeg == 3) &&
    inc.all fun r1 => inc.all fun r2 =>
      if r1.1 == r2.1 then true
      else if decide ((r1.2.1 - pu.1) * (r2.2.1 - pu.1) > 0) then
        decide (crossDetI pu r1.2 pu r2.2 ≠ 0)
      else true

def vertsAtX (pos : List IPt) (xc : ℤ) : List (ℕ × IPt) :=
  ((List.range 128).map fun w => (w, q7PosFn pos w)).filter fun p => p.2.1 == xc

def checkAvoidsCols (pos : List IPt) (segs : List ISeg) : Bool :=
  let cols : List ℤ := [-2000, -1000, 1000, 2000]
  let hcols := (List.range 128).all fun w => cols.contains (q7PosFn pos w).1
  let buckets := cols.map fun xc => (xc, vertsAtX pos xc)
  hcols && segs.all fun s =>
    buckets.all fun b =>
      if decide (max s.x1 s.x2 < b.1) || decide (b.1 < min s.x1 s.x2) then true
      else b.2.all fun wp =>
        if wp.1 == s.u || wp.1 == s.v then true
        else if decide (max s.y1 s.y2 < wp.2.2) || decide (wp.2.2 < min s.y1 s.y2) then true
        else decide (orientI s.a s.b wp.2 ≠ 0)

def lookupEdgeI (edges : List (ℕ × ℕ × List IPt)) (u v : ℕ) : List IPt :=
  match edges.find? (fun e => e.1 == u && e.2.1 == v) with
  | some (_, _, pts) => pts
  | none => []

lemma lookupEdgeI_eq_of_nodup {edges : List (ℕ × ℕ × List IPt)}
    (hnodup : (edges.map fun e => (e.1, e.2.1)).Nodup)
    {k : ℕ} (hk : k < edges.length) :
    lookupEdgeI edges (edges[k]'hk).1 (edges[k]'hk).2.1 = (edges[k]'hk).2.2 := by
  unfold lookupEdgeI
  have hfind : edges.find? (fun e => e.1 == (edges[k]'hk).1 && e.2.1 == (edges[k]'hk).2.1) =
      some (edges[k]'hk) := by
    have hmem : edges[k]'hk ∈ edges := List.getElem_mem hk
    have hpred : (fun e : ℕ × ℕ × List IPt => e.1 == (edges[k]'hk).1 && e.2.1 == (edges[k]'hk).2.1) (edges[k]'hk) = true := by simp
    cases hf : edges.find? (fun e => e.1 == (edges[k]'hk).1 && e.2.1 == (edges[k]'hk).2.1) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf (edges[k]'hk) hmem
      simp_all
    | some e =>
      have he_mem := List.mem_of_find?_eq_some hf
      have he_p := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at he_p
      rw [List.mem_iff_getElem] at he_mem
      rcases he_mem with ⟨j, hj, rfl⟩
      have hidx : j = k := by
        rw [List.nodup_iff_injective_getElem] at hnodup
        have hlen_m : (edges.map fun e => (e.1, e.2.1)).length = edges.length := List.length_map _
        have hfeq : (edges.map fun e => (e.1, e.2.1))[j]'(hlen_m.symm ▸ hj) =
            (edges.map fun e => (e.1, e.2.1))[k]'(hlen_m.symm ▸ hk) := by
          simp only [List.getElem_map]
          exact Prod.ext he_p.1 he_p.2
        have := @hnodup ⟨j, hlen_m.symm ▸ hj⟩ ⟨k, hlen_m.symm ▸ hk⟩ hfeq
        exact congrArg Fin.val this
      subst hidx; rfl
  rw [hfind]

lemma exists_edge_idx_of_iff {edges : List (ℕ × ℕ × List IPt)}
    (hkeys_iff : ∀ p : ℕ × ℕ, p ∈ edges.map (fun e => (e.1, e.2.1)) ↔
      p.1 < 128 ∧ p.2 < 128 ∧ p.1 < p.2 ∧ adjCodeB 7 p.1 p.2 = true)
    {u v : Fin 7 → Bool} (hadj : (hypercube 7).Adj u v) (hlt : vertCode u < vertCode v) :
    ∃ (k : ℕ) (hk : k < edges.length),
      (edges[k]'hk).1 = vertCode u ∧ (edges[k]'hk).2.1 = vertCode v := by
  have hmem : (vertCode u, vertCode v) ∈ edges.map (fun e => (e.1, e.2.1)) := by
    rw [hkeys_iff]
    exact ⟨vertCode_lt u, vertCode_lt v, hlt, (hypercube_adj_iff_adjCodeB u v).mp hadj⟩
  rw [List.mem_map] at hmem
  rcases hmem with ⟨e, he, hp⟩
  rw [List.mem_iff_getElem] at he
  rcases he with ⟨k, hk, rfl⟩
  exact ⟨k, hk, congrArg Prod.fst hp, congrArg Prod.snd hp⟩

def q7PolyI (edges : List (ℕ × ℕ × List IPt)) (u v : Fin 7 → Bool) : List IPt :=
  if vertCode u < vertCode v then
    lookupEdgeI edges (vertCode u) (vertCode v)
  else
    (lookupEdgeI edges (vertCode v) (vertCode u)).reverse

lemma q7PolyI_ord {edges : List (ℕ × ℕ × List IPt)}
    (hkeys_nd : (edges.map fun e => (e.1, e.2.1)).Nodup)
    (hkeys_iff : ∀ p : ℕ × ℕ, p ∈ edges.map (fun e => (e.1, e.2.1)) ↔
      p.1 < 128 ∧ p.2 < 128 ∧ p.1 < p.2 ∧ adjCodeB 7 p.1 p.2 = true)
    {u v : Fin 7 → Bool} (hadj : (hypercube 7).Adj u v) (hlt : vertCode u < vertCode v) :
    ∃ (k : ℕ) (hk : k < edges.length),
      (edges[k]'hk).1 = vertCode u ∧ (edges[k]'hk).2.1 = vertCode v ∧
      q7PolyI edges u v = (edges[k]'hk).2.2 := by
  rcases exists_edge_idx_of_iff hkeys_iff hadj hlt with ⟨k, hk, hu, hv⟩
  refine ⟨k, hk, hu, hv, ?_⟩
  unfold q7PolyI; rw [if_pos hlt, ← hu, ← hv, lookupEdgeI_eq_of_nodup hkeys_nd hk]

lemma q7PolyI_symm {edges : List (ℕ × ℕ × List IPt)}
    {u v : Fin 7 → Bool} (hadj : (hypercube 7).Adj u v) :
    q7PolyI edges v u = (q7PolyI edges u v).reverse := by
  have hne : vertCode u ≠ vertCode v := fun h => hadj.ne (vertCode_inj h)
  unfold q7PolyI
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [if_neg (by omega), if_pos hlt]
  · rw [if_pos hgt, if_neg (by omega), List.reverse_reverse]

set_option maxRecDepth 2000 in
lemma mkIntQ7Drawing_card (edges : List (ℕ × ℕ × List IPt))
    (polyI : (Fin 7 → Bool) → (Fin 7 → Bool) → List IPt)
    (D : BalancedPLDrawing 7) (C : ℕ)
    (hD_poly : ∀ u v, D.poly u v = (polyI u v).map toPt)
    (hpolyI_ord : ∀ {u v : Fin 7 → Bool}, (hypercube 7).Adj u v → vertCode u < vertCode v →
      ∃ (k : ℕ) (hk : k < edges.length),
        (edges[k]'hk).1 = vertCode u ∧ (edges[k]'hk).2.1 = vertCode v ∧
        polyI u v = (edges[k]'hk).2.2)
    (hseg_in_root : ∀ s ∈ buildAllSegs 0 edges,
      ∀ p ∈ segClosed (toPt s.a) (toPt s.b), p ∈ HalfBox (-3000) 3000 (-5000) 5000)
    (hS_card : (crossInBoxSet (-3000) 3000 (-5000) 5000 (buildAllSegs 0 edges)).card ≤ C) :
    (crossPairs D).card ≤ 2 * C := by
  classical
  let S := crossInBoxSet (-3000) 3000 (-5000) 5000 (buildAllSegs 0 edges)
  have hseg_of_id : ∀ id : SegId 7 D,
      ∃ g ∈ buildAllSegs 0 edges,
        g.u = vertCode id.1.1.1 ∧ g.v = vertCode id.1.1.2 ∧ g.segIdx = id.2.1 ∧
        segOf D id = (toPt g.a, toPt g.b) := by
    intro id
    have hm := mem_ordEdges_iff.mp id.1.2
    rcases hpolyI_ord hm.1 hm.2 with ⟨k, hk, hu, hv, heq⟩
    have hlen_m : (toSegs (D.poly id.1.1.1 id.1.1.2)).length = (toISegs (edges[k]'hk).2.2).length := by
      rw [hD_poly, heq, ← toISegs_map_toPt, List.length_map]
    have hi' : id.2.1 < (toISegs (edges[k]'hk).2.2).length := hlen_m ▸ id.2.2
    refine ⟨_, buildAllSegs_mem_of_getElem edges 0 k hk id.2.1 hi', hu, hv, rfl, ?_⟩
    unfold segOf
    rw [List.get_eq_getElem]
    have : ∀ (l1 l2 : List (Pt × Pt)) (h : l1 = l2) (n : ℕ) (h1 : n < l1.length) (h2 : n < l2.length),
        l1[n]'h1 = l2[n]'h2 := by rintro l _ rfl n h1 h2; rfl
    have heq_s : toSegs (D.poly id.1.1.1 id.1.1.2) =
        (toISegs (edges[k]'hk).2.2).map (fun s => (toPt s.1, toPt s.2)) := by
      rw [hD_poly, heq, toISegs_map_toPt]
    rw [this _ _ heq_s id.2.1 id.2.2 (by rw [List.length_map]; exact hi'), List.getElem_map]
    rfl
  let toISegFn (id : SegId 7 D) : ISeg := Classical.choose (hseg_of_id id)
  have htoISeg_spec : ∀ id : SegId 7 D,
      toISegFn id ∈ buildAllSegs 0 edges ∧
      (toISegFn id).u = vertCode id.1.1.1 ∧ (toISegFn id).v = vertCode id.1.1.2 ∧
      (toISegFn id).segIdx = id.2.1 ∧
      segOf D id = (toPt (toISegFn id).a, toPt (toISegFn id).b) :=
    fun id => Classical.choose_spec (hseg_of_id id)
  have htoISeg_inj : Function.Injective toISegFn := by
    intro a b heq
    have ha := htoISeg_spec a
    have hb := htoISeg_spec b
    have hu : a.1.1.1 = b.1.1.1 := vertCode_inj (by rw [← ha.2.1, ← hb.2.1, heq])
    have hv : a.1.1.2 = b.1.1.2 := vertCode_inj (by rw [← ha.2.2.1, ← hb.2.2.1, heq])
    have he1 : a.1 = b.1 := Subtype.ext (Prod.ext hu hv)
    have hi : a.2.1 = b.2.1 := by rw [← ha.2.2.2.1, ← hb.2.2.2.1, heq]
    rcases a with ⟨ae, ⟨ai, hai⟩⟩
    rcases b with ⟨be, ⟨bi, hbi⟩⟩
    dsimp only at he1 hi
    subst he1; subst hi; rfl
  let f : (SegId 7 D × SegId 7 D) → (ISeg × ISeg) ⊕ (ISeg × ISeg) := fun p =>
    if (toISegFn p.1).eid < (toISegFn p.2).eid then Sum.inl (toISegFn p.1, toISegFn p.2)
    else Sum.inr (toISegFn p.2, toISegFn p.1)
  have hmaps : ∀ p ∈ crossPairs D, f p ∈ Finset.disjSum S S := by
    intro p hp
    simp only [crossPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hne_e, ⟨q, hq1, hq2⟩⟩
    have hs1 := htoISeg_spec p.1; have hs2 := htoISeg_spec p.2
    rw [hs1.2.2.2.2] at hq1; rw [hs2.2.2.2.2] at hq2
    have hqbox : q ∈ HalfBox (-3000) 3000 (-5000) 5000 :=
      hseg_in_root (toISegFn p.1) hs1.1 q (segOpen_subset_segClosed _ _ hq1)
    have heid_ne : (toISegFn p.1).eid ≠ (toISegFn p.2).eid := by
      intro heq_id
      rcases mem_buildAllSegs hs1.1 with ⟨k1, hk1, _, _, h1⟩
      rcases mem_buildAllSegs hs2.1 with ⟨k2, hk2, _, _, h2⟩
      have heid1 : (toISegFn p.1).eid = 0 + k1 := congrArg ISeg.eid h1
      have heid2 : (toISegFn p.2).eid = 0 + k2 := congrArg ISeg.eid h2
      have hk12 : k1 = k2 := by omega
      subst hk12
      apply hne_e
      have hu : (toISegFn p.1).u = (toISegFn p.2).u := (congrArg ISeg.u h1).trans (congrArg ISeg.u h2).symm
      have hv : (toISegFn p.1).v = (toISegFn p.2).v := (congrArg ISeg.v h1).trans (congrArg ISeg.v h2).symm
      exact Subtype.ext (Prod.ext (vertCode_inj (by rw [← hs1.2.1, ← hs2.2.1, hu]))
                                  (vertCode_inj (by rw [← hs1.2.2.1, ← hs2.2.2.1, hv])))
    dsimp only [f]
    rcases lt_or_gt_of_ne heid_ne with hlt | hgt
    · rw [if_pos hlt]
      exact Finset.inl_mem_disjSum.mpr (by
        simp only [S, crossInBoxSet, Finset.mem_filter, Finset.mem_product, List.mem_toFinset]
        exact ⟨⟨hs1.1, hs2.1⟩, hlt, heid_ne, ⟨q, ⟨hq1, hq2⟩, hqbox⟩⟩)
    · rw [if_neg (not_lt.mpr (le_of_lt hgt))]
      exact Finset.inr_mem_disjSum.mpr (by
        simp only [S, crossInBoxSet, Finset.mem_filter, Finset.mem_product, List.mem_toFinset]
        exact ⟨⟨hs2.1, hs1.1⟩, hgt, heid_ne.symm, ⟨q, ⟨hq2, hq1⟩, hqbox⟩⟩)
  have hinj : Set.InjOn f (crossPairs D : Set _) := by
    intro p1 _ p2 _ hfeq
    dsimp only [f] at hfeq
    by_cases h1 : (toISegFn p1.1).eid < (toISegFn p1.2).eid <;>
    by_cases h2 : (toISegFn p2.1).eid < (toISegFn p2.2).eid
    · rw [if_pos h1, if_pos h2] at hfeq
      have h := Sum.inl.inj hfeq
      exact Prod.ext (htoISeg_inj (congrArg Prod.fst h)) (htoISeg_inj (congrArg Prod.snd h))
    · rw [if_pos h1, if_neg h2] at hfeq; simp at hfeq
    · rw [if_neg h1, if_pos h2] at hfeq; simp at hfeq
    · rw [if_neg h1, if_neg h2] at hfeq
      have h := Sum.inr.inj hfeq
      exact Prod.ext (htoISeg_inj (congrArg Prod.snd h)) (htoISeg_inj (congrArg Prod.fst h))
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_disjSum, ← two_mul] at hcard
  exact hcard.trans (Nat.mul_le_mul_left 2 hS_card)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma mkIntQ7Drawing_exists_aux (pos : List IPt) (edges : List (ℕ × ℕ × List IPt))
    (polyI : (Fin 7 → Bool) → (Fin 7 → Bool) → List IPt) (C : ℕ)
    (hlen_pos : pos.length = 128)
    (hkeys_nd : (edges.map fun e => (e.1, e.2.1)).Nodup)
    (hkeys_iff : ∀ p : ℕ × ℕ, p ∈ edges.map (fun e => (e.1, e.2.1)) ↔
      p.1 < 128 ∧ p.2 < 128 ∧ p.1 < p.2 ∧ adjCodeB 7 p.1 p.2 = true)
    (hpolyI_ord : ∀ {u v : Fin 7 → Bool}, (hypercube 7).Adj u v → vertCode u < vertCode v →
      ∃ (k : ℕ) (hk : k < edges.length),
        (edges[k]'hk).1 = vertCode u ∧ (edges[k]'hk).2.1 = vertCode v ∧
        polyI u v = (edges[k]'hk).2.2)
    (hpolyI_symm : ∀ {u v : Fin 7 → Bool}, (hypercube 7).Adj u v →
      polyI v u = (polyI u v).reverse)
    (hpos_inj : checkAllDistinctI pos = true)
    (hedges : edges.all (checkEdgeBasic pos) = true)
    (hverts : checkVertsBasic pos edges = true)
    (havoids : checkAvoidsCols pos (buildAllSegs 0 edges) = true)
    (hbox : BoxVerified (q7PosFn pos) (-3000) 3000 (-5000) 5000 (buildAllSegs 0 edges) C) :
    ∃ D : BalancedPLDrawing 7, (crossPairs D).card ≤ 2 * C := by
  classical
  have hedge_ok : ∀ e ∈ edges, checkEdgeBasic pos e = true := List.all_eq_true.mp hedges
  have hpos_nodup : pos.Nodup := checkAllDistinctI_nodup pos hpos_inj
  have hpos_fn_inj : Function.Injective (fun u : Fin 7 → Bool => toPt (q7PosFn pos (vertCode u))) := by
    intro u v heq
    have h1 := toPt_inj heq
    have hu : vertCode u < pos.length := by rw [hlen_pos]; exact vertCode_lt u
    have hv : vertCode v < pos.length := by rw [hlen_pos]; exact vertCode_lt v
    have hget : pos[vertCode u]'hu = pos[vertCode v]'hv := by
      simpa [q7PosFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hv] using h1
    rw [List.nodup_iff_injective_getElem] at hpos_nodup
    have hcode : vertCode u = vertCode v := congrArg Fin.val (@hpos_nodup ⟨vertCode u, hu⟩ ⟨vertCode v, hv⟩ hget)
    exact vertCode_inj hcode
  -- Unpack checkEdgeBasic for any edge in edges
  have hedge_props : ∀ e ∈ edges,
      2 ≤ e.2.2.length ∧
      e.2.2.head? = some (q7PosFn pos e.1) ∧
      e.2.2.getLast? = some (q7PosFn pos e.2.1) ∧
      (∀ p ∈ e.2.2, -3000 ≤ p.1 ∧ p.1 < 3000 ∧ -5000 ≤ p.2 ∧ p.2 < 5000) ∧
      checkNonVertI e.2.2 = true ∧
      checkAdjNonParI e.2.2 = true ∧
      sgnI ((e.2.2.getD 1 (0, 0)).1 - (e.2.2.getD 0 (0, 0)).1) *
        sgnI ((e.2.2.reverse.getD 1 (0, 0)).1 - (e.2.2.reverse.getD 0 (0, 0)).1) =
        -(sgnBI (q7Sigma e.1) * sgnBI (q7Sigma e.2.1)) := by
    rintro ⟨u, v, pts⟩ hmem
    have h := hedge_ok (u, v, pts) hmem
    unfold checkEdgeBasic at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
    exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2,
           fun p hp => let hh := h.1.1.1.2 p hp; ⟨hh.1.1.1, hh.1.1.2, hh.1.2, hh.2⟩,
           h.1.1.2, h.1.2, h.2⟩
  -- For any segment s ∈ buildAllSegs 0 edges, every point of segClosed s lies in HalfBox (-3000) 3000 (-5000) 5000
  have hseg_in_root : ∀ s ∈ buildAllSegs 0 edges,
      ∀ p ∈ segClosed (toPt s.a) (toPt s.b), p ∈ HalfBox (-3000) 3000 (-5000) 5000 := by
    intro s hs p hp
    rcases mem_buildAllSegs hs with ⟨k, hk, i, hi, rfl⟩
    set e := edges[k]'hk
    have hep := hedge_props e (List.getElem_mem hk)
    have hmem_s : (toISegs e.2.2)[i]'hi ∈ toISegs e.2.2 := List.getElem_mem hi
    have hpts_in : ∀ q : IPt × IPt, q ∈ toISegs e.2.2 → q.1 ∈ e.2.2 ∧ q.2 ∈ e.2.2 := by
      have hgen : ∀ l : List IPt, ∀ q ∈ toISegs l, q.1 ∈ l ∧ q.2 ∈ l := by
        intro l
        induction l with
        | nil => intro q hq; simp [toISegs] at hq
        | cons a tl ih =>
          cases tl with
          | nil => intro q hq; simp [toISegs] at hq
          | cons b ws =>
            intro q hq; simp only [toISegs, List.mem_cons] at hq
            rcases hq with rfl | hq'
            · exact ⟨by simp, by simp⟩
            · have r := ih q hq'; exact ⟨List.mem_cons_of_mem a r.1, List.mem_cons_of_mem a r.2⟩
      exact hgen e.2.2
    have hab_m := hpts_in _ hmem_s
    have ha_b := hep.2.2.2.1 _ hab_m.1
    have hb_b := hep.2.2.2.1 _ hab_m.2
    have hx := segClosed_x_bounds hp
    have hy := segClosed_y_bounds hp
    dsimp only [ISeg.a, ISeg.b, toPt] at hx hy
    have h1 : ((-3000 : ℤ) : ℝ) ≤ min (((toISegs e.2.2)[i]'hi).1.1 : ℝ) (((toISegs e.2.2)[i]'hi).2.1 : ℝ) :=
      le_min (by exact_mod_cast ha_b.1) (by exact_mod_cast hb_b.1)
    have h2 : max (((toISegs e.2.2)[i]'hi).1.1 : ℝ) (((toISegs e.2.2)[i]'hi).2.1 : ℝ) < ((3000 : ℤ) : ℝ) :=
      max_lt (by exact_mod_cast ha_b.2.1) (by exact_mod_cast hb_b.2.1)
    have h3 : ((-5000 : ℤ) : ℝ) ≤ min (((toISegs e.2.2)[i]'hi).1.2 : ℝ) (((toISegs e.2.2)[i]'hi).2.2 : ℝ) :=
      le_min (by exact_mod_cast ha_b.2.2.1) (by exact_mod_cast hb_b.2.2.1)
    have h4 : max (((toISegs e.2.2)[i]'hi).1.2 : ℝ) (((toISegs e.2.2)[i]'hi).2.2 : ℝ) < ((5000 : ℤ) : ℝ) :=
      max_lt (by exact_mod_cast ha_b.2.2.2) (by exact_mod_cast hb_b.2.2.2)
    exact ⟨le_trans h1 hx.1, lt_of_le_of_lt hx.2 h2, le_trans h3 hy.1, lt_of_le_of_lt hy.2 h4⟩
  have hpoly_len : ∀ u v, (hypercube 7).Adj u v → 2 ≤ ((polyI u v).map toPt).length := by
    intro u v hadj
    rw [List.length_map]
    have hne : vertCode u ≠ vertCode v := fun h => hadj.ne (vertCode_inj h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hpolyI_ord hadj hlt with ⟨k, hk, _, _, heq⟩
      rw [heq]; exact (hedge_props _ (List.getElem_mem hk)).1
    · rw [hpolyI_symm hadj.symm, List.length_reverse]
      rcases hpolyI_ord hadj.symm hgt with ⟨k, hk, _, _, heq⟩
      rw [heq]; exact (hedge_props _ (List.getElem_mem hk)).1
  have hpoly_head : ∀ u v, (hypercube 7).Adj u v →
      ((polyI u v).map toPt).head? = some (toPt (q7PosFn pos (vertCode u))) := by
    intro u v hadj
    rw [List.head?_map]
    have hne : vertCode u ≠ vertCode v := fun h => hadj.ne (vertCode_inj h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hpolyI_ord hadj hlt with ⟨k, hk, hu, _, heq⟩
      have hp := (hedge_props _ (List.getElem_mem hk)).2.1
      rw [heq, hp, hu]; rfl
    · rw [hpolyI_symm hadj.symm, List.head?_reverse]
      rcases hpolyI_ord hadj.symm hgt with ⟨k, hk, _, hu, heq⟩
      have hp := (hedge_props _ (List.getElem_mem hk)).2.2.1
      rw [heq, hp, hu]; rfl
  have hpoly_last : ∀ u v, (hypercube 7).Adj u v →
      ((polyI u v).map toPt).getLast? = some (toPt (q7PosFn pos (vertCode v))) := by
    intro u v hadj
    rw [← List.head?_reverse, ← List.map_reverse, ← hpolyI_symm hadj]
    exact hpoly_head v u hadj.symm
  have hnonvert : ∀ u v, (hypercube 7).Adj u v →
      ∀ s ∈ toSegs ((polyI u v).map toPt), s.1.1 ≠ s.2.1 := by
    have hord_nv : ∀ {a b : Fin 7 → Bool}, (hypercube 7).Adj a b → vertCode a < vertCode b →
        ∀ s ∈ toSegs ((polyI a b).map toPt), s.1.1 ≠ s.2.1 := by
      intro a b hab hlt s hs
      rw [← toISegs_map_toPt, List.mem_map] at hs
      rcases hs with ⟨t, ht, rfl⟩
      rcases hpolyI_ord hab hlt with ⟨k, hk, _, _, heq⟩
      rw [heq] at ht
      have hnv := checkNonVertI_sound _ (hedge_props _ (List.getElem_mem hk)).2.2.2.2.1 t ht
      dsimp only [toPt]; exact_mod_cast hnv
    intro u v hadj s hs
    have hne : vertCode u ≠ vertCode v := fun h => hadj.ne (vertCode_inj h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hord_nv hadj hlt s hs
    · rw [hpolyI_symm hadj.symm, List.map_reverse, toSegs_reverse, List.mem_map] at hs
      rcases hs with ⟨t, ht, rfl⟩
      exact (hord_nv hadj.symm hgt t (List.mem_reverse.mp ht)).symm
  have hnonpar : ∀ u v, (hypercube 7).Adj u v → AdjNonPar ((polyI u v).map toPt) := by
    intro u v hadj
    have hne : vertCode u ≠ vertCode v := fun h => hadj.ne (vertCode_inj h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine Exists.elim (hpolyI_ord hadj hlt) fun k h => ?_
      refine Exists.elim h fun hk ⟨_, _, heq⟩ => ?_
      rw [heq]
      have hp := hedge_props _ (List.getElem_mem hk)
      exact checkAdjNonParI_sound _ hp.2.2.2.2.1 hp.2.2.2.2.2.1
    · rw [hpolyI_symm hadj.symm, List.map_reverse]
      apply adjNonPar_reverse
      refine Exists.elim (hpolyI_ord hadj.symm hgt) fun k h => ?_
      refine Exists.elim h fun hk ⟨_, _, heq⟩ => ?_
      rw [heq]
      have hp := hedge_props _ (List.getElem_mem hk)
      exact checkAdjNonParI_sound _ hp.2.2.2.2.1 hp.2.2.2.2.2.1
  have hsimple : ∀ u v, (hypercube 7).Adj u v → PolySimple ((polyI u v).map toPt) := by
    have hord_simp : ∀ {u v : Fin 7 → Bool}, (hypercube 7).Adj u v → vertCode u < vertCode v →
        PolySimple ((polyI u v).map toPt) := by
      intro u v hadj hlt
      refine Exists.elim (hpolyI_ord hadj hlt) fun k h => ?_
      refine Exists.elim h fun hk ⟨hu, hv, heq⟩ => ?_
      rw [polySimple_iff_segs]
      refine ⟨fun s hs => fun h => hnonvert u v hadj s hs (congrArg Prod.fst h), fun i j hi hj => ?_⟩
      have hlen_map : (toSegs ((polyI u v).map toPt)).length = (toISegs (edges[k]'hk).2.2).length := by
        rw [heq, ← toISegs_map_toPt, List.length_map]
      have hi' : i < (toISegs (edges[k]'hk).2.2).length := hlen_map ▸ hi
      have hj' : j < (toISegs (edges[k]'hk).2.2).length := hlen_map ▸ hj
      have hget_i : (toSegs ((polyI u v).map toPt))[i]'hi =
          (toPt ((toISegs (edges[k]'hk).2.2)[i]'hi').1, toPt ((toISegs (edges[k]'hk).2.2)[i]'hi').2) := by
        have : ∀ (l1 l2 : List (Pt × Pt)) (h : l1 = l2) (n : ℕ) (h1 : n < l1.length) (h2 : n < l2.length),
            l1[n]'h1 = l2[n]'h2 := by rintro l _ rfl n h1 h2; rfl
        have heq_s : toSegs ((polyI u v).map toPt) =
            (toISegs (edges[k]'hk).2.2).map (fun s => (toPt s.1, toPt s.2)) := by
          rw [heq, toISegs_map_toPt]
        rw [this _ _ heq_s i hi (by rw [List.length_map]; exact hi'), List.getElem_map]
      have hget_j : (toSegs ((polyI u v).map toPt))[j]'hj =
          (toPt ((toISegs (edges[k]'hk).2.2)[j]'hj').1, toPt ((toISegs (edges[k]'hk).2.2)[j]'hj').2) := by
        have : ∀ (l1 l2 : List (Pt × Pt)) (h : l1 = l2) (n : ℕ) (h1 : n < l1.length) (h2 : n < l2.length),
            l1[n]'h1 = l2[n]'h2 := by rintro l _ rfl n h1 h2; rfl
        have heq_s : toSegs ((polyI u v).map toPt) =
            (toISegs (edges[k]'hk).2.2).map (fun s => (toPt s.1, toPt s.2)) := by
          rw [heq, toISegs_map_toPt]
        rw [this _ _ heq_s j hj (by rw [List.length_map]; exact hj'), List.getElem_map]
      constructor
      · intro hij
        subst hij
        have hnp := (adjNonPar_iff_segs _ (hpoly_len u v hadj)).mp (hnonpar u v hadj) i hj
        have hnv1 := hnonvert u v hadj _ (List.getElem_mem hi)
        have hnv2 := hnonvert u v hadj _ (List.getElem_mem hj)
        have hmid_eq : ((toSegs ((polyI u v).map toPt))[i]'hi).2 =
            ((toSegs ((polyI u v).map toPt))[i + 1]'hj).1 := by
          have hlen_p := hpoly_len u v hadj
          have hlen_ts := toSegs_length _ hlen_p
          rw [toSegs_get _ i (by omega), toSegs_get _ (i + 1) (by omega)]
        intro p hp
        have hsub := segClosed_inter_subsingleton hnv1 hnv2 hnp
        exact hsub hp ⟨right_mem_segClosed _ _, hmid_eq ▸ left_mem_segClosed _ _⟩
      · intro hlt_ij
        rw [Set.disjoint_left]
        intro p hp1 hp2
        have hm1 := buildAllSegs_mem_of_getElem edges 0 k hk i hi'
        have hm2 := buildAllSegs_mem_of_getElem edges 0 k hk j hj'
        dsimp only at hm1 hm2
        set s1 : ISeg := { eid := 0 + k, segIdx := i, u := (edges[k]'hk).1, v := (edges[k]'hk).2.1,
                           nSegs := (toISegs (edges[k]'hk).2.2).length,
                           x1 := ((toISegs (edges[k]'hk).2.2)[i]'hi').1.1,
                           y1 := ((toISegs (edges[k]'hk).2.2)[i]'hi').1.2,
                           x2 := ((toISegs (edges[k]'hk).2.2)[i]'hi').2.1,
                           y2 := ((toISegs (edges[k]'hk).2.2)[i]'hi').2.2 }
        set s2 : ISeg := { eid := 0 + k, segIdx := j, u := (edges[k]'hk).1, v := (edges[k]'hk).2.1,
                           nSegs := (toISegs (edges[k]'hk).2.2).length,
                           x1 := ((toISegs (edges[k]'hk).2.2)[j]'hj').1.1,
                           y1 := ((toISegs (edges[k]'hk).2.2)[j]'hj').1.2,
                           x2 := ((toISegs (edges[k]'hk).2.2)[j]'hj').2.1,
                           y2 := ((toISegs (edges[k]'hk).2.2)[j]'hj').2.2 }
        rw [hget_i] at hp1; rw [hget_j] at hp2
        have hp1' : p ∈ segClosed (toPt s1.a) (toPt s1.b) := hp1
        have hp2' : p ∈ segClosed (toPt s2.a) (toPt s2.b) := hp2
        have hclean := hbox.1 s1 hm1 s2 hm2 ⟨p, ⟨hp1', hp2'⟩, hseg_in_root s1 hm1 p hp1'⟩
        unfold PairClean at hclean
        rw [if_pos rfl] at hclean
        rcases hclean with h1 | h2 | h3 | hd
        · dsimp only [s1, s2] at h1; omega
        · dsimp only [s1, s2] at h2; omega
        · dsimp only [s1, s2] at h3; omega
        · exact Set.disjoint_left.mp hd hp1' hp2'
    intro u v hadj
    have hne : vertCode u ≠ vertCode v := fun h => hadj.ne (vertCode_inj h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hord_simp hadj hlt
    · rw [hpolyI_symm hadj.symm, List.map_reverse]
      exact polySimple_reverse _ (hord_simp hadj.symm hgt)
  -- Avoids from checkAvoidsCols
  have havoids_pf : ∀ u v, (hypercube 7).Adj u v → ∀ w, w ≠ u → w ≠ v →
      toPt (q7PosFn pos (vertCode w)) ∉ polySet ((polyI u v).map toPt) := by
    intro u v hadj w hwu hwv hmem
    have hne : vertCode u ≠ vertCode v := fun h => hadj.ne (vertCode_inj h)
    have hord_av : ∀ {a b : Fin 7 → Bool}, (hypercube 7).Adj a b → vertCode a < vertCode b →
        w ≠ a → w ≠ b → toPt (q7PosFn pos (vertCode w)) ∉ polySet ((polyI a b).map toPt) := by
      intro a b hab hlt hwa hwb hm
      rcases hpolyI_ord hab hlt with ⟨k, hk, ha, hb, heq⟩
      simp only [polySet, mem_iUnion] at hm
      rcases hm with ⟨s, hs, hp⟩
      rw [heq, ← toISegs_map_toPt, List.mem_map] at hs
      rcases hs with ⟨t, ht, rfl⟩
      rw [List.mem_iff_getElem] at ht
      rcases ht with ⟨i, hi, rfl⟩
      have hms := buildAllSegs_mem_of_getElem edges 0 k hk i hi
      dsimp only at hms
      set seg : ISeg := { eid := 0 + k, segIdx := i, u := (edges[k]'hk).1, v := (edges[k]'hk).2.1,
                          nSegs := (toISegs (edges[k]'hk).2.2).length,
                          x1 := ((toISegs (edges[k]'hk).2.2)[i]'hi).1.1,
                          y1 := ((toISegs (edges[k]'hk).2.2)[i]'hi).1.2,
                          x2 := ((toISegs (edges[k]'hk).2.2)[i]'hi).2.1,
                          y2 := ((toISegs (edges[k]'hk).2.2)[i]'hi).2.2 }
      have hp' : toPt (q7PosFn pos (vertCode w)) ∈ segClosed (toPt seg.a) (toPt seg.b) := hp
      unfold checkAvoidsCols at havoids
      simp only [Bool.and_eq_true, List.all_eq_true] at havoids
      have hw_lt : vertCode w < 128 := vertCode_lt w
      have hcol_m : (q7PosFn pos (vertCode w)).1 ∈ ([-2000, -1000, 1000, 2000] : List ℤ) := by
        have := havoids.1 (vertCode w) (List.mem_range.mpr hw_lt)
        simpa using this
      have hb_m : ((q7PosFn pos (vertCode w)).1, vertsAtX pos (q7PosFn pos (vertCode w)).1) ∈
          ([-2000, -1000, 1000, 2000] : List ℤ).map (fun xc => (xc, vertsAtX pos xc)) :=
        List.mem_map.mpr ⟨_, hcol_m, rfl⟩
      have hchk := havoids.2 seg hms _ hb_m
      have hx := segClosed_x_bounds hp'
      have hy := segClosed_y_bounds hp'
      dsimp only [ISeg.a, ISeg.b, toPt] at hx hy
      have hx_le1 : ¬ (max seg.x1 seg.x2 < (q7PosFn pos (vertCode w)).1) := by
        intro hlt'
        have h1 : max (seg.x1 : ℝ) (seg.x2 : ℝ) < ((q7PosFn pos (vertCode w)).1 : ℝ) := by
          rw [← Int.cast_max]; exact_mod_cast hlt'
        linarith [hx.2]
      have hx_le2 : ¬ ((q7PosFn pos (vertCode w)).1 < min seg.x1 seg.x2) := by
        intro hlt'
        have h1 : ((q7PosFn pos (vertCode w)).1 : ℝ) < min (seg.x1 : ℝ) (seg.x2 : ℝ) := by
          rw [← Int.cast_min]; exact_mod_cast hlt'
        linarith [hx.1]
      have hy_le1 : ¬ (max seg.y1 seg.y2 < (q7PosFn pos (vertCode w)).2) := by
        intro hlt'
        have h1 : max (seg.y1 : ℝ) (seg.y2 : ℝ) < ((q7PosFn pos (vertCode w)).2 : ℝ) := by
          rw [← Int.cast_max]; exact_mod_cast hlt'
        linarith [hy.2]
      have hy_le2 : ¬ ((q7PosFn pos (vertCode w)).2 < min seg.y1 seg.y2) := by
        intro hlt'
        have h1 : ((q7PosFn pos (vertCode w)).2 : ℝ) < min (seg.y1 : ℝ) (seg.y2 : ℝ) := by
          rw [← Int.cast_min]; exact_mod_cast hlt'
        linarith [hy.1]
      have hne_u : vertCode w ≠ seg.u := by rw [show seg.u = vertCode a from ha]; exact fun h => hwa (vertCode_inj h)
      have hne_v : vertCode w ≠ seg.v := by rw [show seg.v = vertCode b from hb]; exact fun h => hwb (vertCode_inj h)
      have hwp_m : (vertCode w, q7PosFn pos (vertCode w)) ∈ vertsAtX pos (q7PosFn pos (vertCode w)).1 := by
        simp only [vertsAtX, List.mem_filter, List.mem_map, List.mem_range, beq_self_eq_true, and_true]
        exact ⟨vertCode w, hw_lt, rfl⟩
      simp only [hx_le1, hx_le2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        List.all_eq_true] at hchk
      have hchk2 := hchk _ hwp_m
      have hbeq_u : (vertCode w == seg.u) = false := beq_false_of_ne hne_u
      have hbeq_v : (vertCode w == seg.v) = false := beq_false_of_ne hne_v
      simp only [hbeq_u, hbeq_v, hy_le1, hy_le2, decide_false, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, decide_eq_true_eq] at hchk2
      have hor0 : orientR (toPt seg.a) (toPt seg.b) (toPt (q7PosFn pos (vertCode w))) = 0 :=
        orientR_eq_zero_of_mem_segClosed hp'
      rw [orientR_toPt] at hor0
      exact hchk2 (Int.cast_injective (hor0.trans Int.cast_zero.symm))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hord_av hadj hlt hwu hwv hmem
    · rw [hpolyI_symm hadj.symm, List.map_reverse, polySet_reverse] at hmem
      exact hord_av hadj.symm hgt hwv hwu hmem
  -- Helper: firstPt of q7PolyI u v matches inc filterMap in checkVertsBasic
  have hfirstPt_eq : ∀ u v : Fin 7 → Bool, (hypercube 7).Adj u v →
      firstPt (fun x => toPt (q7PosFn pos (vertCode x))) (fun x y => (polyI x y).map toPt) u v =
        toPt ((polyI u v).getD 1 (0, 0)) := by
    intro u v hadj
    unfold firstPt
    have hlen : 2 ≤ (polyI u v).length := by
      have := hpoly_len u v hadj; rwa [List.length_map] at this
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_map]; omega),
        List.getElem?_eq_getElem (by omega), List.getElem_map]
    rfl
  have hinc_mem : ∀ (u v : Fin 7 → Bool), (hypercube 7).Adj u v →
      (vertCode v, (polyI u v).getD 1 (0, 0)) ∈
        edges.filterMap fun e =>
          if e.1 == vertCode u then some (e.2.1, e.2.2.getD 1 (0, 0))
          else if e.2.1 == vertCode u then some (e.1, e.2.2.reverse.getD 1 (0, 0))
          else none := by
    intro u v hadj
    rw [List.mem_filterMap]
    have hne : vertCode u ≠ vertCode v := fun h => hadj.ne (vertCode_inj h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hpolyI_ord hadj hlt with ⟨k, hk, hu, hv, heq⟩
      refine ⟨edges[k]'hk, List.getElem_mem hk, ?_⟩
      simp [hu, hv, heq]
    · rcases hpolyI_ord hadj.symm hgt with ⟨k, hk, hv, hu, heq⟩
      refine ⟨edges[k]'hk, List.getElem_mem hk, ?_⟩
      rw [hpolyI_symm hadj.symm, heq, hu, hv]
      simp [hne.symm]
  have hinc_inv : ∀ (u : Fin 7 → Bool) (r : ℕ × IPt),
      r ∈ (edges.filterMap fun e =>
          if e.1 == vertCode u then some (e.2.1, e.2.2.getD 1 (0, 0))
          else if e.2.1 == vertCode u then some (e.1, e.2.2.reverse.getD 1 (0, 0))
          else none) →
      ∃ v : Fin 7 → Bool, (hypercube 7).Adj u v ∧ r = (vertCode v, (polyI u v).getD 1 (0, 0)) := by
    intro u r hr
    rw [List.mem_filterMap] at hr
    rcases hr with ⟨e, he, hsome⟩
    rw [List.mem_iff_getElem] at he
    rcases he with ⟨k, hk, rfl⟩
    have hmem_k : ((edges[k]'hk).1, (edges[k]'hk).2.1) ∈ edges.map (fun e => (e.1, e.2.1)) :=
      List.mem_map.mpr ⟨edges[k]'hk, List.getElem_mem hk, rfl⟩
    rw [hkeys_iff] at hmem_k
    split_ifs at hsome with h1 h2
    · simp only [beq_iff_eq] at h1
      simp only [Option.some.injEq] at hsome
      set v := codeToVert 7 (edges[k]'hk).2.1
      have hv : vertCode v = (edges[k]'hk).2.1 := vertCode_codeToVert hmem_k.2.1
      have hadj : (hypercube 7).Adj u v := (hypercube_adj_iff_adjCodeB u v).mpr (by rw [← h1, hv]; exact hmem_k.2.2.2)
      have hlt : vertCode u < vertCode v := by rw [← h1, hv]; exact hmem_k.2.2.1
      have hpeq : polyI u v = (edges[k]'hk).2.2 := by
        rcases hpolyI_ord hadj hlt with ⟨k', hk', hu', hv', heq'⟩
        have hkk' : k = k' := by
          rw [List.nodup_iff_injective_getElem] at hkeys_nd
          have hlen_m : (edges.map fun e => (e.1, e.2.1)).length = edges.length := List.length_map _
          have hfeq : (edges.map fun e => (e.1, e.2.1))[k]'(hlen_m.symm ▸ hk) =
              (edges.map fun e => (e.1, e.2.1))[k']'(hlen_m.symm ▸ hk') := by
            simp only [List.getElem_map]
            exact Prod.ext (h1.trans hu'.symm) (hv.symm.trans hv'.symm)
          exact congrArg Fin.val (@hkeys_nd ⟨k, hlen_m.symm ▸ hk⟩ ⟨k', hlen_m.symm ▸ hk'⟩ hfeq)
        subst hkk'; exact heq'
      exact ⟨v, hadj, by rw [← hsome, hv, hpeq]⟩
    · simp only [beq_iff_eq] at h2
      simp only [Option.some.injEq] at hsome
      set v := codeToVert 7 (edges[k]'hk).1
      have hv : vertCode v = (edges[k]'hk).1 := vertCode_codeToVert hmem_k.1
      have hadj : (hypercube 7).Adj u v :=
        ((hypercube_adj_iff_adjCodeB v u).mpr (by rw [← h2, hv]; exact hmem_k.2.2.2)).symm
      have hlt : vertCode v < vertCode u := by rw [← h2, hv]; exact hmem_k.2.2.1
      have hpeq : polyI u v = (edges[k]'hk).2.2.reverse := by
        rw [hpolyI_symm hadj.symm]
        rcases hpolyI_ord hadj.symm hlt with ⟨k', hk', hv', hu', heq'⟩
        have hkk' : k = k' := by
          rw [List.nodup_iff_injective_getElem] at hkeys_nd
          have hlen_m : (edges.map fun e => (e.1, e.2.1)).length = edges.length := List.length_map _
          have hfeq : (edges.map fun e => (e.1, e.2.1))[k]'(hlen_m.symm ▸ hk) =
              (edges.map fun e => (e.1, e.2.1))[k']'(hlen_m.symm ▸ hk') := by
            simp only [List.getElem_map]
            exact Prod.ext (hv.symm.trans hv'.symm) (h2.trans hu'.symm)
          exact congrArg Fin.val (@hkeys_nd ⟨k, hlen_m.symm ▸ hk⟩ ⟨k', hlen_m.symm ▸ hk'⟩ hfeq)
        subst hkk'; exact congrArg List.reverse heq'
      exact ⟨v, hadj, by rw [← hsome, hv, hpeq]⟩
  have hinc_nodup : ∀ u : Fin 7 → Bool,
      ((edges.filterMap fun e =>
          if e.1 == vertCode u then some (e.2.1, e.2.2.getD 1 (0, 0))
          else if e.2.1 == vertCode u then some (e.1, e.2.2.reverse.getD 1 (0, 0))
          else none).map Prod.fst).Nodup := by
    intro u
    have hkey_all : ∀ e ∈ edges, e.1 < e.2.1 := fun e he => by
      have hm : (e.1, e.2.1) ∈ edges.map (fun e => (e.1, e.2.1)) := List.mem_map.mpr ⟨e, he, rfl⟩
      exact ((hkeys_iff _).mp hm).2.2.1
    -- Induction on a sublist of edges with nodup keys and e.1 < e.2.1
    have hgen : ∀ l : List (ℕ × ℕ × List IPt),
        (l.map fun e => (e.1, e.2.1)).Nodup → (∀ e ∈ l, e.1 < e.2.1) →
        ((l.filterMap fun e =>
            if e.1 == vertCode u then some (e.2.1, e.2.2.getD 1 (0, 0))
            else if e.2.1 == vertCode u then some (e.1, e.2.2.reverse.getD 1 (0, 0))
            else none).map Prod.fst).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons e rest ih =>
        intro hnd hlt
        simp only [List.map_cons, List.nodup_cons] at hnd
        have ih' := ih hnd.2 (fun x hx => hlt x (List.mem_cons_of_mem e hx))
        simp only [List.filterMap_cons]
        split_ifs with h1 h2
        · simp only [beq_iff_eq] at h1
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_, ih'⟩
          rw [List.mem_map] at hmem
          rcases hmem with ⟨r, hr, hrf⟩
          rw [List.mem_filterMap] at hr
          rcases hr with ⟨e', he', hs'⟩
          split_ifs at hs' with h1' h2'
          · simp only [beq_iff_eq] at h1'; simp only [Option.some.injEq] at hs'
            rw [← hs'] at hrf
            exact hnd.1 (List.mem_map.mpr ⟨e', he', Prod.ext (h1'.trans h1.symm) hrf⟩)
          · simp only [beq_iff_eq] at h2'; simp only [Option.some.injEq] at hs'
            rw [← hs'] at hrf
            have := hlt e (by simp); have := hlt e' (List.mem_cons_of_mem e he')
            dsimp only at hrf; omega
        · simp only [beq_iff_eq] at h2
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_, ih'⟩
          rw [List.mem_map] at hmem
          rcases hmem with ⟨r, hr, hrf⟩
          rw [List.mem_filterMap] at hr
          rcases hr with ⟨e', he', hs'⟩
          split_ifs at hs' with h1' h2'
          · simp only [beq_iff_eq] at h1'; simp only [Option.some.injEq] at hs'
            rw [← hs'] at hrf
            have := hlt e (by simp); have := hlt e' (List.mem_cons_of_mem e he')
            dsimp only at hrf; omega
          · simp only [beq_iff_eq] at h2'; simp only [Option.some.injEq] at hs'
            rw [← hs'] at hrf
            exact hnd.1 (List.mem_map.mpr ⟨e', he', Prod.ext hrf (h2'.trans h2.symm)⟩)
        · exact ih'
    exact hgen edges hkeys_nd hkey_all
  -- Distinct slopes & balanced from checkVertsBasic
  have hv_all := List.all_eq_true.mp hverts
  have hdistinct_slopes : ∀ u v1 v2 : Fin 7 → Bool, (hypercube 7).Adj u v1 → (hypercube 7).Adj u v2 →
      v1 ≠ v2 →
      ((firstPt (fun x => toPt (q7PosFn pos (vertCode x))) (fun x y => (polyI x y).map toPt) u v1).1 -
        (toPt (q7PosFn pos (vertCode u))).1) *
      ((firstPt (fun x => toPt (q7PosFn pos (vertCode x))) (fun x y => (polyI x y).map toPt) u v2).1 -
        (toPt (q7PosFn pos (vertCode u))).1) > 0 →
      slope (toPt (q7PosFn pos (vertCode u)))
        (firstPt (fun x => toPt (q7PosFn pos (vertCode x))) (fun x y => (polyI x y).map toPt) u v1) ≠
      slope (toPt (q7PosFn pos (vertCode u)))
        (firstPt (fun x => toPt (q7PosFn pos (vertCode x))) (fun x y => (polyI x y).map toPt) u v2) := by
    intro u v1 v2 ha1 ha2 hne hpos
    rw [hfirstPt_eq u v1 ha1, hfirstPt_eq u v2 ha2] at hpos ⊢
    have hvu := hv_all (vertCode u) (List.mem_range.mpr (vertCode_lt u))
    dsimp only at hvu
    simp only [Bool.and_eq_true, List.all_eq_true] at hvu
    have hchk := hvu.2 _ (hinc_mem u v1 ha1) _ (hinc_mem u v2 ha2)
    have hne_c : vertCode v1 ≠ vertCode v2 := fun h => hne (vertCode_inj h)
    have hpos_i : ((polyI u v1).getD 1 (0, 0)).1 - (q7PosFn pos (vertCode u)).1 ≠ 0 ∧
        ((polyI u v2).getD 1 (0, 0)).1 - (q7PosFn pos (vertCode u)).1 ≠ 0 ∧
        (((polyI u v1).getD 1 (0, 0)).1 - (q7PosFn pos (vertCode u)).1) *
        (((polyI u v2).getD 1 (0, 0)).1 - (q7PosFn pos (vertCode u)).1) > 0 := by
      have hpos' : (((polyI u v1).getD 1 (0, 0)).1 - (q7PosFn pos (vertCode u)).1) *
          (((polyI u v2).getD 1 (0, 0)).1 - (q7PosFn pos (vertCode u)).1) > 0 := by
        dsimp only [toPt] at hpos; exact_mod_cast hpos
      exact ⟨left_ne_zero_of_mul hpos'.ne', right_ne_zero_of_mul hpos'.ne', hpos'⟩
    simp only [beq_false_of_ne hne_c, hpos_i.2.2, decide_true, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq] at hchk
    exact slope_ne_of_crossDetI_ne_zero (sub_ne_zero.mp hpos_i.1).symm (sub_ne_zero.mp hpos_i.2.1).symm hchk
  have hbalanced : ∀ u : Fin 7 → Bool,
      leftDeg (fun x => toPt (q7PosFn pos (vertCode x))) (fun x y => (polyI x y).map toPt) u = 7 / 2 ∨
      rightDeg (fun x => toPt (q7PosFn pos (vertCode x))) (fun x y => (polyI x y).map toPt) u = 7 / 2 := by
    intro u
    have hvu := hv_all (vertCode u) (List.mem_range.mpr (vertCode_lt u))
    dsimp only at hvu
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hvu
    set inc := edges.filterMap fun e =>
      if e.1 == vertCode u then some (e.2.1, e.2.2.getD 1 (0, 0))
      else if e.2.1 == vertCode u then some (e.1, e.2.2.reverse.getD 1 (0, 0))
      else none
    have hinc_nd : inc.Nodup := List.Nodup.of_map Prod.fst (hinc_nodup u)
    have hL_eq : leftDeg (fun x => toPt (q7PosFn pos (vertCode x))) (fun x y => (polyI x y).map toPt) u =
        (inc.filter fun r => decide (r.2.1 < (q7PosFn pos (vertCode u)).1)).length := by
      unfold leftDeg
      rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ hinc_nd)]
      refine Finset.card_bij (fun v _ => (vertCode v, (polyI u v).getD 1 (0, 0))) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rw [hfirstPt_eq u v hv.1] at hv
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨hinc_mem u v hv.1, by dsimp only [toPt] at hv; exact_mod_cast hv.2⟩
      · intro v1 _ v2 _ heq
        exact vertCode_inj (congrArg Prod.fst heq)
      · intro r hr
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hr
        rcases hinc_inv u r hr.1 with ⟨v, hadj, rfl⟩
        refine ⟨v, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hfirstPt_eq u v hadj]
        exact ⟨hadj, by dsimp only [toPt]; exact_mod_cast hr.2⟩
    have hR_eq : rightDeg (fun x => toPt (q7PosFn pos (vertCode x))) (fun x y => (polyI x y).map toPt) u =
        (inc.filter fun r => decide ((q7PosFn pos (vertCode u)).1 < r.2.1)).length := by
      unfold rightDeg
      rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ hinc_nd)]
      refine Finset.card_bij (fun v _ => (vertCode v, (polyI u v).getD 1 (0, 0))) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rw [hfirstPt_eq u v hv.1] at hv
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨hinc_mem u v hv.1, by dsimp only [toPt] at hv; exact_mod_cast hv.2⟩
      · intro v1 _ v2 _ heq
        exact vertCode_inj (congrArg Prod.fst heq)
      · intro r hr
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hr
        rcases hinc_inv u r hr.1 with ⟨v, hadj, rfl⟩
        refine ⟨v, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hfirstPt_eq u v hadj]
        exact ⟨hadj, by dsimp only [toPt]; exact_mod_cast hr.2⟩
    rw [hL_eq, hR_eq]
    rcases hvu.1 with h | h
    · left; exact beq_iff_eq.mp h
    · right; exact beq_iff_eq.mp h
  -- Sigma compat
  have hsigma : ∀ u v : Fin 7 → Bool, (hypercube 7).Adj u v →
      sgnR ((firstPt (fun x => toPt (q7PosFn pos (vertCode x))) (fun x y => (polyI x y).map toPt) u v).1 -
            (toPt (q7PosFn pos (vertCode u))).1) *
      sgnR ((firstPt (fun x => toPt (q7PosFn pos (vertCode x))) (fun x y => (polyI x y).map toPt) v u).1 -
            (toPt (q7PosFn pos (vertCode v))).1) =
        -(sgnB (q7Sigma (vertCode u)) * sgnB (q7Sigma (vertCode v))) := by
    have hord_sig : ∀ {a b : Fin 7 → Bool}, (hypercube 7).Adj a b → vertCode a < vertCode b →
        sgnR ((firstPt (fun x => toPt (q7PosFn pos (vertCode x))) (fun x y => (polyI x y).map toPt) a b).1 -
              (toPt (q7PosFn pos (vertCode a))).1) *
        sgnR ((firstPt (fun x => toPt (q7PosFn pos (vertCode x))) (fun x y => (polyI x y).map toPt) b a).1 -
              (toPt (q7PosFn pos (vertCode b))).1) =
          -(sgnB (q7Sigma (vertCode a)) * sgnB (q7Sigma (vertCode b))) := by
      intro a b hab hlt
      rw [hfirstPt_eq a b hab, hfirstPt_eq b a hab.symm, hpolyI_symm hab]
      rcases hpolyI_ord hab hlt with ⟨k, hk, ha, hb, heq⟩
      rw [heq]
      have hp := hedge_props _ (List.getElem_mem hk)
      have h0a : (edges[k]'hk).2.2.getD 0 (0, 0) = q7PosFn pos (vertCode a) := by
        rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, hp.2.1, ha]; rfl
      have h0b : (edges[k]'hk).2.2.reverse.getD 0 (0, 0) = q7PosFn pos (vertCode b) := by
        rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, List.head?_reverse, hp.2.2.1, hb]; rfl
      dsimp only [toPt]
      rw [← h0a, ← h0b]
      have hcast1 : (((edges[k]'hk).2.2.getD 1 (0, 0)).1 : ℝ) - (((edges[k]'hk).2.2.getD 0 (0, 0)).1 : ℝ) =
          ((((edges[k]'hk).2.2.getD 1 (0, 0)).1 - ((edges[k]'hk).2.2.getD 0 (0, 0)).1 : ℤ) : ℝ) := by push_cast; rfl
      have hcast2 : (((edges[k]'hk).2.2.reverse.getD 1 (0, 0)).1 : ℝ) - (((edges[k]'hk).2.2.reverse.getD 0 (0, 0)).1 : ℝ) =
          ((((edges[k]'hk).2.2.reverse.getD 1 (0, 0)).1 - ((edges[k]'hk).2.2.reverse.getD 0 (0, 0)).1 : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast1, hcast2, sgnR_toPt_sub, sgnR_toPt_sub, sgnB_eq_sgnBI, sgnB_eq_sgnBI]
      have hs := hp.2.2.2.2.2.2
      rw [ha, hb] at hs
      exact_mod_cast hs
    intro u v hadj
    have hne : vertCode u ≠ vertCode v := fun h => hadj.ne (vertCode_inj h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hord_sig hadj hlt
    · rw [mul_comm, mul_comm (sgnB (q7Sigma (vertCode u)))]
      exact hord_sig hadj.symm hgt
  -- Helper: any segment of polyI u v corresponds (up to swap) to an ISeg in buildAllSegs 0 edges
  have hseg_to_iseg : ∀ {u v : Fin 7 → Bool} (hadj : (hypercube 7).Adj u v)
      {s : Pt × Pt}, s ∈ toSegs ((polyI u v).map toPt) →
      ∃ seg ∈ buildAllSegs 0 edges,
        s(seg.u, seg.v) = s(vertCode u, vertCode v) ∧
        (s = (toPt seg.a, toPt seg.b) ∨ s = (toPt seg.b, toPt seg.a)) := by
    intro u v hadj s hs
    have hne : vertCode u ≠ vertCode v := fun h => hadj.ne (vertCode_inj h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hpolyI_ord hadj hlt with ⟨k, hk, hu, hv, heq⟩
      rw [heq, ← toISegs_map_toPt, List.mem_map] at hs
      rcases hs with ⟨t, ht, rfl⟩
      rw [List.mem_iff_getElem] at ht
      rcases ht with ⟨i, hi, rfl⟩
      refine ⟨_, buildAllSegs_mem_of_getElem edges 0 k hk i hi, ?_, Or.inl rfl⟩
      dsimp only; rw [hu, hv]
    · rw [hpolyI_symm hadj.symm, List.map_reverse, toSegs_reverse, List.mem_map] at hs
      rcases hs with ⟨s', hs', rfl⟩
      have hs'' := List.mem_reverse.mp hs'
      rcases hpolyI_ord hadj.symm hgt with ⟨k, hk, hv, hu, heq⟩
      rw [heq, ← toISegs_map_toPt, List.mem_map] at hs''
      rcases hs'' with ⟨t, ht, rfl⟩
      rw [List.mem_iff_getElem] at ht
      rcases ht with ⟨i, hi, rfl⟩
      refine ⟨_, buildAllSegs_mem_of_getElem edges 0 k hk i hi, ?_, Or.inr rfl⟩
      dsimp only; rw [hu, hv, Sym2.eq_swap]
  -- Clean intersection from hbox
  have hclean_inter : ∀ u1 v1 u2 v2 : Fin 7 → Bool,
      (hypercube 7).Adj u1 v1 → (hypercube 7).Adj u2 v2 → s(u1, v1) ≠ s(u2, v2) →
      ∀ s1 ∈ toSegs ((polyI u1 v1).map toPt), ∀ s2 ∈ toSegs ((polyI u2 v2).map toPt),
        Disjoint (segClosed s1.1 s1.2) (segClosed s2.1 s2.2) ∨
        (∃ w : Fin 7 → Bool, (w = u1 ∨ w = v1) ∧ (w = u2 ∨ w = v2) ∧
          segClosed s1.1 s1.2 ∩ segClosed s2.1 s2.2 = {toPt (q7PosFn pos (vertCode w))}) ∨
        (slope s1.1 s1.2 ≠ slope s2.1 s2.2 ∧
          segClosed s1.1 s1.2 ∩ segClosed s2.1 s2.2 ⊆ segOpen s1.1 s1.2 ∩ segOpen s2.1 s2.2) := by
    intro u1 v1 u2 v2 ha1 ha2 hne s1 hs1 s2 hs2
    by_cases hdisj : Disjoint (segClosed s1.1 s1.2) (segClosed s2.1 s2.2)
    · exact Or.inl hdisj
    · rw [Set.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨p, hp1, hp2⟩
      rcases hseg_to_iseg ha1 hs1 with ⟨g1, hg1, hsym1, heq1⟩
      rcases hseg_to_iseg ha2 hs2 with ⟨g2, hg2, hsym2, heq2⟩
      have hsc1 : segClosed s1.1 s1.2 = segClosed (toPt g1.a) (toPt g1.b) := by
        rcases heq1 with rfl | rfl
        · rfl
        · exact segClosed_symm _ _
      have hsc2 : segClosed s2.1 s2.2 = segClosed (toPt g2.a) (toPt g2.b) := by
        rcases heq2 with rfl | rfl
        · rfl
        · exact segClosed_symm _ _
      have hso1 : segOpen s1.1 s1.2 = segOpen (toPt g1.a) (toPt g1.b) := by
        rcases heq1 with rfl | rfl
        · rfl
        · exact segOpen_symm _ _
      have hso2 : segOpen s2.1 s2.2 = segOpen (toPt g2.a) (toPt g2.b) := by
        rcases heq2 with rfl | rfl
        · rfl
        · exact segOpen_symm _ _
      have hsl1 : slope s1.1 s1.2 = slope (toPt g1.a) (toPt g1.b) := by
        rcases heq1 with rfl | rfl
        · rfl
        · exact slope_symm _ _
      have hsl2 : slope s2.1 s2.2 = slope (toPt g2.a) (toPt g2.b) := by
        rcases heq2 with rfl | rfl
        · rfl
        · exact slope_symm _ _
      rw [hsc1] at hp1; rw [hsc2] at hp2
      have hcl := hbox.1 g1 hg1 g2 hg2 ⟨p, ⟨hp1, hp2⟩, hseg_in_root g1 hg1 p hp1⟩
      have heid_ne : g1.eid ≠ g2.eid := by
        intro heq_id
        rcases mem_buildAllSegs hg1 with ⟨k1, hk1, i1, hi1, rfl⟩
        rcases mem_buildAllSegs hg2 with ⟨k2, hk2, i2, hi2, rfl⟩
        dsimp only at heq_id hsym1 hsym2
        have hk12 : k1 = k2 := by omega
        subst hk12
        apply hne
        have hsy := hsym1.symm.trans hsym2
        rw [Sym2.eq_iff] at hsy ⊢
        rcases hsy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨vertCode_inj h1, vertCode_inj h2⟩
        · exact Or.inr ⟨vertCode_inj h1, vertCode_inj h2⟩
      unfold PairClean at hcl
      rw [if_neg heid_ne] at hcl
      rw [hsc1, hsc2, hso1, hso2, hsl1, hsl2]
      rcases hcl with hd | ⟨w, hw1, hw2, hsing⟩ | ⟨hsl, hsub⟩
      · exact Or.inl hd
      · right; left
        have hw_lt : w < 128 := by
          rcases hw1 with rfl | rfl
          · have : g1.u = vertCode u1 ∨ g1.u = vertCode v1 := by
              have hmem_s : g1.u ∈ s(vertCode u1, vertCode v1) := hsym1 ▸ Sym2.mem_mk_left _ _
              simpa [Sym2.mem_iff] using hmem_s
            rcases this with h | h <;> rw [h] <;> exact vertCode_lt _
          · have : g1.v = vertCode u1 ∨ g1.v = vertCode v1 := by
              have hmem_s : g1.v ∈ s(vertCode u1, vertCode v1) := hsym1 ▸ Sym2.mem_mk_right _ _
              simpa [Sym2.mem_iff] using hmem_s
            rcases this with h | h <;> rw [h] <;> exact vertCode_lt _
        refine ⟨codeToVert 7 w, ?_, ?_, ?_⟩
        · have hmem_s : w ∈ s(vertCode u1, vertCode v1) := by
            rw [← hsym1, Sym2.mem_iff]; exact hw1
          rw [Sym2.mem_iff] at hmem_s
          rcases hmem_s with h | h
          · left; rw [h, codeToVert_vertCode]
          · right; rw [h, codeToVert_vertCode]
        · have hmem_s : w ∈ s(vertCode u2, vertCode v2) := by
            rw [← hsym2, Sym2.mem_iff]; exact hw2
          rw [Sym2.mem_iff] at hmem_s
          rcases hmem_s with h | h
          · left; rw [h, codeToVert_vertCode]
          · right; rw [h, codeToVert_vertCode]
        · rw [vertCode_codeToVert hw_lt]; exact hsing
      · exact Or.inr (Or.inr ⟨hsl, hsub⟩)
  -- Assemble the BalancedPLDrawing 7
  let D : BalancedPLDrawing 7 := {
    pos := fun u => toPt (q7PosFn pos (vertCode u))
    pos_inj := hpos_fn_inj
    sigma := fun u => q7Sigma (vertCode u)
    poly := fun u v => (polyI u v).map toPt
    poly_len := hpoly_len
    poly_head := hpoly_head
    poly_last := hpoly_last
    poly_symm := fun u v hadj => by rw [hpolyI_symm hadj, List.map_reverse]
    nonvert := hnonvert
    nonpar_adj := hnonpar
    simple := hsimple
    avoids := havoids_pf
    distinct_slopes := hdistinct_slopes
    balanced := hbalanced
    sigma_compat := hsigma
    clean_inter := hclean_inter
  }
  -- Bound (crossPairs D).card ≤ 2 * C using hbox.2
  exact ⟨D, mkIntQ7Drawing_card edges polyI D C (fun _ _ => rfl) hpolyI_ord hseg_in_root hbox.2⟩

lemma validSeg_of_checkEdgeBasic (pos : List IPt) (edges : List (ℕ × ℕ × List IPt))
    (hedges : edges.all (checkEdgeBasic pos) = true) :
    ∀ s ∈ buildAllSegs 0 edges, ValidSeg (q7PosFn pos) s := by
  have hedge_ok : ∀ e ∈ edges, checkEdgeBasic pos e = true := List.all_eq_true.mp hedges
  intro s hs
  rcases mem_buildAllSegs hs with ⟨k, hk, i, hi, rfl⟩
  have h := hedge_ok (edges[k]'hk) (List.getElem_mem hk)
  unfold checkEdgeBasic at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  have hlen : 2 ≤ (edges[k]'hk).2.2.length := h.1.1.1.1.1.1
  have hhead : (edges[k]'hk).2.2.head? = some (q7PosFn pos (edges[k]'hk).1) := h.1.1.1.1.1.2
  have hlast : (edges[k]'hk).2.2.getLast? = some (q7PosFn pos (edges[k]'hk).2.1) := h.1.1.1.1.2
  have hnv : checkNonVertI (edges[k]'hk).2.2 = true := h.1.1.2
  refine ⟨?_, ?_, ?_⟩
  · exact checkNonVertI_sound _ hnv _ (List.getElem_mem hi)
  · intro hi0
    dsimp only [ISeg.a] at hi0 ⊢
    subst hi0
    have hgen : ∀ (l : List IPt) (h0 : 0 < (toISegs l).length) (p : IPt),
        l.head? = some p → ((toISegs l)[0]'h0).1 = p := by
      intro l
      cases l with
      | nil => intro h0; simp [toISegs] at h0
      | cons a tl =>
        cases tl with
        | nil => intro h0; simp [toISegs] at h0
        | cons b ws =>
          intro _ p hp; simp only [List.head?_cons, Option.some.injEq] at hp; exact hp
    exact hgen (edges[k]'hk).2.2 hi _ hhead
  · intro hilast
    dsimp only [ISeg.b] at hilast ⊢
    have hgen : ∀ (l : List IPt) (j : ℕ) (hj : j < (toISegs l).length) (p : IPt),
        j + 1 = (toISegs l).length → l.getLast? = some p → ((toISegs l)[j]'hj).2 = p := by
      intro l
      induction l with
      | nil => intro j hj; simp [toISegs] at hj
      | cons a tl ih =>
        cases tl with
        | nil => intro j hj; simp [toISegs] at hj
        | cons b ws =>
          intro j hj p hjl hlp
          cases ws with
          | nil =>
            simp only [toISegs, List.length_singleton] at hj hjl
            have hj0 : j = 0 := by omega
            subst hj0
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlp
            exact hlp
          | cons c ws' =>
            have hlen_c : (toISegs (a :: b :: c :: ws')).length = (toISegs (b :: c :: ws')).length + 1 := rfl
            have hpos_b : 0 < (toISegs (b :: c :: ws')).length := by simp [toISegs]
            cases j with
            | zero => omega
            | succ j' =>
              have hj' : j' < (toISegs (b :: c :: ws')).length := by omega
              have hlp' : (b :: c :: ws').getLast? = some p := by simpa using hlp
              exact ih j' hj' p (by omega) hlp'
    exact hgen (edges[k]'hk).2.2 i hi _ hilast hlast

lemma mkIntQ7Drawing_exists (pos : List IPt) (edges : List (ℕ × ℕ × List IPt)) (C : ℕ)
    (hlen_pos : pos.length = 128)
    (hkeys : edges.map (fun e => (e.1, e.2.1)) = allOrdQ7Edges)
    (hpos_inj : checkAllDistinctI pos = true)
    (hedges : edges.all (checkEdgeBasic pos) = true)
    (hverts : checkVertsBasic pos edges = true)
    (havoids : checkAvoidsCols pos (buildAllSegs 0 edges) = true)
    (hbox : BoxVerified (q7PosFn pos) (-3000) 3000 (-5000) 5000 (buildAllSegs 0 edges) C) :
    ∃ D : BalancedPLDrawing 7, (crossPairs D).card ≤ 2 * C := by
  have hnd : (edges.map fun e => (e.1, e.2.1)).Nodup := hkeys ▸ allOrdQ7Edges_nodup
  have hiff : ∀ p : ℕ × ℕ, p ∈ edges.map (fun e => (e.1, e.2.1)) ↔
      p.1 < 128 ∧ p.2 < 128 ∧ p.1 < p.2 ∧ adjCodeB 7 p.1 p.2 = true :=
    fun p => by rw [hkeys]; exact mem_allOrdQ7Edges_iff
  exact mkIntQ7Drawing_exists_aux pos edges (q7PolyI edges) C hlen_pos hnd hiff
    (fun hadj hlt => q7PolyI_ord hnd hiff hadj hlt)
    (fun hadj => q7PolyI_symm hadj)
    hpos_inj hedges hverts havoids hbox

/-! ## Section 5C: Concrete Q_7 drawing data and kernel verification -/

def pPP (x y : ℕ) : IPt := (Int.ofNat x, Int.ofNat y)
def pPN (x y : ℕ) : IPt := (Int.ofNat x, Int.negSucc y)
def pNP (x y : ℕ) : IPt := (Int.negSucc x, Int.ofNat y)
def pNN (x y : ℕ) : IPt := (Int.negSucc x, Int.negSucc y)

def q7Pos0 : List IPt := [
  pNP 1999 4180, pNP 1999 3820, pNP 1999 4060, pNP 1999 3940, pNP 1999 820, pNP 1999 1180,
  pNP 1999 940, pNP 1999 1060, pNP 1999 2820, pNP 1999 3180, pNP 1999 2940, pNP 1999 3060,
  pNP 1999 2180, pNP 1999 1820, pNP 1999 2060, pNP 1999 1940, pNN 1999 4179, pNN 1999 3819,
  pNN 1999 4059, pNN 1999 3939, pNN 1999 819, pNN 1999 1179, pNN 1999 939, pNN 1999 1059,
  pNN 1999 2819, pNN 1999 3179, pNN 1999 2939, pNN 1999 3059, pNN 1999 2179, pNN 1999 1819,
  pNN 1999 2059, pNN 1999 1939, pNP 999 4180, pNP 999 3820, pNP 999 4060, pNP 999 3940,
  pNP 999 820, pNP 999 1180, pNP 999 940, pNP 999 1060, pNP 999 2820, pNP 999 3180,
  pNP 999 2940, pNP 999 3060, pNP 999 2180, pNP 999 1820, pNP 999 2060, pNP 999 1940,
  pNN 999 4179, pNN 999 3819, pNN 999 4059, pNN 999 3939, pNN 999 819, pNN 999 1179,
  pNN 999 939, pNN 999 1059, pNN 999 2819, pNN 999 3179, pNN 999 2939, pNN 999 3059,
  pNN 999 2179, pNN 999 1819, pNN 999 2059, pNN 999 1939
]

def q7Pos1 : List IPt := [
  pPP 2000 4180, pPP 2000 3820, pPP 2000 4060, pPP 2000 3940, pPP 2000 820, pPP 2000 1180,
  pPP 2000 940, pPP 2000 1060, pPP 2000 2820, pPP 2000 3180, pPP 2000 2940, pPP 2000 3060,
  pPP 2000 2180, pPP 2000 1820, pPP 2000 2060, pPP 2000 1940, pPN 2000 4179, pPN 2000 3819,
  pPN 2000 4059, pPN 2000 3939, pPN 2000 819, pPN 2000 1179, pPN 2000 939, pPN 2000 1059,
  pPN 2000 2819, pPN 2000 3179, pPN 2000 2939, pPN 2000 3059, pPN 2000 2179, pPN 2000 1819,
  pPN 2000 2059, pPN 2000 1939, pPP 1000 4180, pPP 1000 3820, pPP 1000 4060, pPP 1000 3940,
  pPP 1000 820, pPP 1000 1180, pPP 1000 940, pPP 1000 1060, pPP 1000 2820, pPP 1000 3180,
  pPP 1000 2940, pPP 1000 3060, pPP 1000 2180, pPP 1000 1820, pPP 1000 2060, pPP 1000 1940,
  pPN 1000 4179, pPN 1000 3819, pPN 1000 4059, pPN 1000 3939, pPN 1000 819, pPN 1000 1179,
  pPN 1000 939, pPN 1000 1059, pPN 1000 2819, pPN 1000 3179, pPN 1000 2939, pPN 1000 3059,
  pPN 1000 2179, pPN 1000 1819, pPN 1000 2059, pPN 1000 1939
]

def q7PosData : List IPt := q7Pos0 ++ q7Pos1

def q7Edges0 : List (ℕ × ℕ × List IPt) := [
  (0,1,[pNP 1999 4180,pNP 2014 4125,pNP 2016 3875,pNP 1999 3820]),
  (0,2,[pNP 1999 4180,pNP 2009 4120,pNP 1999 4060]),
  (0,4,[pNP 1999 4180,pNP 2239 4180,pNP 2240 820,pNP 1999 820]),
  (0,8,[pNP 1999 4180,pNP 2109 3930,pNP 2110 3070,pNP 1999 2820]),
  (0,16,[pNP 1999 4180,pNP 1959 4280,pNP 2719 4280,pNN 2720 4279,pNN 1959 4279,pNN 1999 4179]),
  (0,32,[pNP 1999 4180,pNP 999 4180]),
  (0,64,[pNP 1999 4180,pNP 1699 4520,pPP 1700 4520,pPP 2000 4180]),
  (1,3,[pNP 1999 3820,pNP 2009 3880,pNP 1999 3940]),
  (1,5,[pNP 1999 3820,pNP 2149 3820,pNP 2150 1180,pNP 1999 1180]),
  (1,9,[pNP 1999 3820,pNP 1987 3770,pNP 1986 3230,pNP 1999 3180]),
  (1,17,[pNP 1999 3820,pNP 2034 3860,pNP 2035 4250,pNP 2699 4250,pNN 2700 4249,pNN 2035 4249,pNN 2034 3859,pNN 1999 3819]),
  (1,33,[pNP 1999 3820,pNP 999 3820]),
  (1,65,[pNP 1999 3820,pNP 1624 4400,pPP 1625 4400,pPP 2000 3820]),
  (2,3,[pNP 1999 4060,pNP 1989 4000,pNP 1999 3940]),
  (2,6,[pNP 1999 4060,pNP 2209 4060,pNP 2210 940,pNP 1999 940]),
  (2,10,[pNP 1999 4060,pNP 2089 3830,pNP 2090 3170,pNP 1999 2940]),
  (2,18,[pNP 1999 4060,pNP 1939 4310,pNP 2739 4310,pNN 2740 4309,pNN 1939 4309,pNN 1999 4059]),
  (2,34,[pNP 1999 4060,pNP 999 4060]),
  (2,66,[pNP 1999 4060,pNP 1674 4480,pPP 1675 4480,pPP 2000 4060]),
  (3,7,[pNP 1999 3940,pNP 2179 3940,pNP 2180 1060,pNP 1999 1060]),
  (3,11,[pNP 1999 3940,pNP 2002 3915,pNP 1964 3850,pNP 1963 3150,pNP 2002 3085,pNP 1999 3060]),
  (3,19,[pNP 1999 3940,pNP 1919 4340,pNP 2759 4340,pNN 2760 4339,pNN 1919 4339,pNN 1999 3939]),
  (3,35,[pNP 1999 3940,pNP 999 3940]),
  (3,67,[pNP 1999 3940,pNP 1649 4440,pPP 1650 4440,pPP 2000 3940]),
  (4,5,[pNP 1999 820,pNP 2016 875,pNP 2014 1125,pNP 1999 1180]),
  (4,6,[pNP 1999 820,pNP 2009 880,pNP 1999 940]),
  (4,12,[pNP 1999 820,pNP 2110 1070,pNP 2109 1930,pNP 1999 2180]),
  (4,20,[pNP 1999 820,pNP 1959 720,pNP 2239 720,pNN 2240 719,pNN 1959 719,pNN 1999 819]),
  (4,36,[pNP 1999 820,pNP 999 820]),
  (4,68,[pNP 1999 820,pNP 1699 480,pPP 1700 480,pPP 2000 820]),
  (5,7,[pNP 1999 1180,pNP 2009 1120,pNP 1999 1060]),
  (5,13,[pNP 1999 1180,pNP 1986 1230,pNP 1987 1770,pNP 1999 1820]),
  (5,21,[pNP 1999 1180,pNP 2034 1140,pNP 2035 750,pNP 2259 750,pNN 2260 749,pNN 2035 749,pNN 2034 1139,pNN 1999 1179]),
  (5,37,[pNP 1999 1180,pNP 999 1180]),
  (5,69,[pNP 1999 1180,pNP 1624 600,pPP 1625 600,pPP 2000 1180]),
  (6,7,[pNP 1999 940,pNP 1989 1000,pNP 1999 1060]),
  (6,14,[pNP 1999 940,pNP 2090 1170,pNP 2089 1830,pNP 1999 2060]),
  (6,22,[pNP 1999 940,pNP 1939 690,pNP 2219 690,pNN 2220 689,pNN 1939 689,pNN 1999 939]),
  (6,38,[pNP 1999 940,pNP 999 940]),
  (6,70,[pNP 1999 940,pNP 1674 520,pPP 1675 520,pPP 2000 940]),
  (7,15,[pNP 1999 1060,pNP 2002 1085,pNP 1963 1150,pNP 1964 1850,pNP 2002 1915,pNP 1999 1940]),
  (7,23,[pNP 1999 1060,pNP 1919 660,pNP 2199 660,pNN 2200 659,pNN 1919 659,pNN 1999 1059]),
  (7,39,[pNP 1999 1060,pNP 999 1060]),
  (7,71,[pNP 1999 1060,pNP 1649 560,pPP 1650 560,pPP 2000 1060]),
  (8,9,[pNP 1999 2820,pNP 2016 2875,pNP 2014 3125,pNP 1999 3180]),
  (8,10,[pNP 1999 2820,pNP 2009 2880,pNP 1999 2940]),
  (8,12,[pNP 1999 2820,pNP 1929 2630,pNP 1928 2370,pNP 1999 2180]),
  (8,24,[pNP 1999 2820,pNP 2459 2820,pNN 2460 2819,pNN 1999 2819]),
  (8,40,[pNP 1999 2820,pNP 999 2820]),
  (8,72,[pNP 1999 2820,pNP 1849 2760,pPP 1850 2760,pPP 2000 2820]),
  (9,11,[pNP 1999 3180,pNP 2009 3120,pNP 1999 3060]),
  (9,13,[pNP 1999 3180,pNP 2034 3140,pNP 2035 1860,pNP 1999 1820]),
  (9,25,[pNP 1999 3180,pNP 2609 3180,pNN 2610 3179,pNN 1999 3179]),
  (9,41,[pNP 1999 3180,pNP 999 3180]),
  (9,73,[pNP 1999 3180,pNP 1849 3240,pPP 1850 3240,pPP 2000 3180]),
  (10,11,[pNP 1999 2940,pNP 1989 3000,pNP 1999 3060])
]

def q7Edges1 : List (ℕ × ℕ × List IPt) := [
  (10,14,[pNP 1999 2940,pNP 1909 2730,pNP 1908 2270,pNP 1999 2060]),
  (10,26,[pNP 1999 2940,pNP 2519 2940,pNN 2520 2939,pNN 1999 2939]),
  (10,42,[pNP 1999 2940,pNP 999 2940]),
  (10,74,[pNP 1999 2940,pNP 1939 2980,pPP 1940 2980,pPP 2000 2940]),
  (11,15,[pNP 1999 3060,pNP 1889 2830,pNP 1888 2170,pNP 1999 1940]),
  (11,27,[pNP 1999 3060,pNP 2579 3060,pNN 2580 3059,pNN 1999 3059]),
  (11,43,[pNP 1999 3060,pNP 999 3060]),
  (11,75,[pNP 1999 3060,pNP 1939 3100,pPP 1940 3100,pPP 2000 3060]),
  (12,13,[pNP 1999 2180,pNP 2014 2125,pNP 2016 1875,pNP 1999 1820]),
  (12,14,[pNP 1999 2180,pNP 2009 2120,pNP 1999 2060]),
  (12,28,[pNP 1999 2180,pNP 2389 2180,pNN 2390 2179,pNN 1999 2179]),
  (12,44,[pNP 1999 2180,pNP 999 2180]),
  (12,76,[pNP 1999 2180,pNP 1849 2240,pPP 1850 2240,pPP 2000 2180]),
  (13,15,[pNP 1999 1820,pNP 2009 1880,pNP 1999 1940]),
  (13,29,[pNP 1999 1820,pNP 2289 1820,pNN 2290 1819,pNN 1999 1819]),
  (13,45,[pNP 1999 1820,pNP 999 1820]),
  (13,77,[pNP 1999 1820,pNP 1849 1760,pPP 1850 1760,pPP 2000 1820]),
  (14,15,[pNP 1999 2060,pNP 1989 2000,pNP 1999 1940]),
  (14,30,[pNP 1999 2060,pNP 2369 2060,pNN 2370 2059,pNN 1999 2059]),
  (14,46,[pNP 1999 2060,pNP 999 2060]),
  (14,78,[pNP 1999 2060,pNP 1939 2100,pPP 1940 2100,pPP 2000 2060]),
  (15,31,[pNP 1999 1940,pNP 2329 1940,pNN 2330 1939,pNN 1999 1939]),
  (15,47,[pNP 1999 1940,pNP 999 1940]),
  (15,79,[pNP 1999 1940,pNP 1939 1980,pPP 1940 1980,pPP 2000 1940]),
  (16,17,[pNN 1999 4179,pNN 2016 4124,pNN 2014 3874,pNN 1999 3819]),
  (16,18,[pNN 1999 4179,pNN 2009 4119,pNN 1999 4059]),
  (16,20,[pNN 1999 4179,pNN 2239 4179,pNN 2240 819,pNN 1999 819]),
  (16,24,[pNN 1999 4179,pNN 2109 3929,pNN 2110 3069,pNN 1999 2819]),
  (16,48,[pNN 1999 4179,pNN 999 4179]),
  (16,80,[pNN 1999 4179,pNN 1699 4519,pPN 1700 4519,pPN 2000 4179]),
  (17,19,[pNN 1999 3819,pNN 2009 3879,pNN 1999 3939]),
  (17,21,[pNN 1999 3819,pNN 2149 3819,pNN 2150 1179,pNN 1999 1179]),
  (17,25,[pNN 1999 3819,pNN 1987 3769,pNN 1986 3229,pNN 1999 3179]),
  (17,49,[pNN 1999 3819,pNN 999 3819]),
  (17,81,[pNN 1999 3819,pNN 1624 4399,pPN 1625 4399,pPN 2000 3819]),
  (18,19,[pNN 1999 4059,pNN 1989 3999,pNN 1999 3939]),
  (18,22,[pNN 1999 4059,pNN 2209 4059,pNN 2210 939,pNN 1999 939]),
  (18,26,[pNN 1999 4059,pNN 2089 3829,pNN 2090 3169,pNN 1999 2939]),
  (18,50,[pNN 1999 4059,pNN 999 4059]),
  (18,82,[pNN 1999 4059,pNN 1674 4479,pPN 1675 4479,pPN 2000 4059]),
  (19,23,[pNN 1999 3939,pNN 2179 3939,pNN 2180 1059,pNN 1999 1059]),
  (19,27,[pNN 1999 3939,pNN 2002 3914,pNN 1964 3849,pNN 1963 3149,pNN 2002 3084,pNN 1999 3059]),
  (19,51,[pNN 1999 3939,pNN 999 3939]),
  (19,83,[pNN 1999 3939,pNN 1649 4439,pPN 1650 4439,pPN 2000 3939]),
  (20,21,[pNN 1999 819,pNN 2014 874,pNN 2016 1124,pNN 1999 1179]),
  (20,22,[pNN 1999 819,pNN 2009 879,pNN 1999 939]),
  (20,28,[pNN 1999 819,pNN 2110 1069,pNN 2109 1929,pNN 1999 2179]),
  (20,52,[pNN 1999 819,pNN 999 819]),
  (20,84,[pNN 1999 819,pNN 1699 479,pPN 1700 479,pPN 2000 819]),
  (21,23,[pNN 1999 1179,pNN 2009 1119,pNN 1999 1059]),
  (21,29,[pNN 1999 1179,pNN 1986 1229,pNN 1987 1769,pNN 1999 1819]),
  (21,53,[pNN 1999 1179,pNN 999 1179]),
  (21,85,[pNN 1999 1179,pNN 1624 599,pPN 1625 599,pPN 2000 1179]),
  (22,23,[pNN 1999 939,pNN 1989 999,pNN 1999 1059]),
  (22,30,[pNN 1999 939,pNN 2090 1169,pNN 2089 1829,pNN 1999 2059]),
  (22,54,[pNN 1999 939,pNN 999 939])
]

def q7Edges2 : List (ℕ × ℕ × List IPt) := [
  (22,86,[pNN 1999 939,pNN 1674 519,pPN 1675 519,pPN 2000 939]),
  (23,31,[pNN 1999 1059,pNN 2002 1084,pNN 1963 1149,pNN 1964 1849,pNN 2002 1914,pNN 1999 1939]),
  (23,55,[pNN 1999 1059,pNN 999 1059]),
  (23,87,[pNN 1999 1059,pNN 1649 559,pPN 1650 559,pPN 2000 1059]),
  (24,25,[pNN 1999 2819,pNN 2014 2874,pNN 2016 3124,pNN 1999 3179]),
  (24,26,[pNN 1999 2819,pNN 2009 2879,pNN 1999 2939]),
  (24,28,[pNN 1999 2819,pNN 1929 2629,pNN 1928 2369,pNN 1999 2179]),
  (24,56,[pNN 1999 2819,pNN 999 2819]),
  (24,88,[pNN 1999 2819,pNN 1849 2759,pPN 1850 2759,pPN 2000 2819]),
  (25,27,[pNN 1999 3179,pNN 2009 3119,pNN 1999 3059]),
  (25,29,[pNN 1999 3179,pNN 2034 3139,pNN 2035 1859,pNN 1999 1819]),
  (25,57,[pNN 1999 3179,pNN 999 3179]),
  (25,89,[pNN 1999 3179,pNN 1849 3239,pPN 1850 3239,pPN 2000 3179]),
  (26,27,[pNN 1999 2939,pNN 1989 2999,pNN 1999 3059]),
  (26,30,[pNN 1999 2939,pNN 1909 2729,pNN 1908 2269,pNN 1999 2059]),
  (26,58,[pNN 1999 2939,pNN 999 2939]),
  (26,90,[pNN 1999 2939,pNN 1939 2979,pPN 1940 2979,pPN 2000 2939]),
  (27,31,[pNN 1999 3059,pNN 1889 2829,pNN 1888 2169,pNN 1999 1939]),
  (27,59,[pNN 1999 3059,pNN 999 3059]),
  (27,91,[pNN 1999 3059,pNN 1939 3099,pPN 1940 3099,pPN 2000 3059]),
  (28,29,[pNN 1999 2179,pNN 2016 2124,pNN 2014 1874,pNN 1999 1819]),
  (28,30,[pNN 1999 2179,pNN 2009 2119,pNN 1999 2059]),
  (28,60,[pNN 1999 2179,pNN 999 2179]),
  (28,92,[pNN 1999 2179,pNN 1849 2239,pPN 1850 2239,pPN 2000 2179]),
  (29,31,[pNN 1999 1819,pNN 2009 1879,pNN 1999 1939]),
  (29,61,[pNN 1999 1819,pNN 999 1819]),
  (29,93,[pNN 1999 1819,pNN 1849 1759,pPN 1850 1759,pPN 2000 1819]),
  (30,31,[pNN 1999 2059,pNN 1989 1999,pNN 1999 1939]),
  (30,62,[pNN 1999 2059,pNN 999 2059]),
  (30,94,[pNN 1999 2059,pNN 1939 2099,pPN 1940 2099,pPN 2000 2059]),
  (31,63,[pNN 1999 1939,pNN 999 1939]),
  (31,95,[pNN 1999 1939,pNN 1939 1979,pPN 1940 1979,pPN 2000 1939]),
  (32,33,[pNP 999 4180,pNP 984 4125,pNP 982 3875,pNP 999 3820]),
  (32,34,[pNP 999 4180,pNP 989 4120,pNP 999 4060]),
  (32,36,[pNP 999 4180,pNP 759 4180,pNP 758 820,pNP 999 820]),
  (32,40,[pNP 999 4180,pNP 889 3930,pNP 888 3070,pNP 999 2820]),
  (32,48,[pNP 999 4180,pNP 1299 4680,pNP 2879 4680,pNN 2880 4679,pNN 1299 4679,pNN 999 4179]),
  (32,96,[pNP 999 4180,pNP 1039 4280,pPP 1040 4280,pPP 1000 4180]),
  (33,35,[pNP 999 3820,pNP 989 3880,pNP 999 3940]),
  (33,37,[pNP 999 3820,pNP 849 3820,pNP 848 1180,pNP 999 1180]),
  (33,41,[pNP 999 3820,pNP 1011 3770,pNP 1012 3230,pNP 999 3180]),
  (33,49,[pNP 999 3820,pNP 1374 4560,pNP 2819 4560,pNN 2820 4559,pNN 1374 4559,pNN 999 3819]),
  (33,97,[pNP 999 3820,pNP 964 3860,pNP 963 4250,pPP 964 4250,pPP 965 3860,pPP 1000 3820]),
  (34,35,[pNP 999 4060,pNP 1009 4000,pNP 999 3940]),
  (34,38,[pNP 999 4060,pNP 789 4060,pNP 788 940,pNP 999 940]),
  (34,42,[pNP 999 4060,pNP 909 3830,pNP 908 3170,pNP 999 2940]),
  (34,50,[pNP 999 4060,pNP 1324 4640,pNP 2859 4640,pNN 2860 4639,pNN 1324 4639,pNN 999 4059]),
  (34,98,[pNP 999 4060,pNP 1059 4310,pPP 1060 4310,pPP 1000 4060]),
  (35,39,[pNP 999 3940,pNP 819 3940,pNP 818 1060,pNP 999 1060]),
  (35,43,[pNP 999 3940,pNP 996 3915,pNP 1034 3850,pNP 1035 3150,pNP 996 3085,pNP 999 3060]),
  (35,51,[pNP 999 3940,pNP 1349 4600,pNP 2839 4600,pNN 2840 4599,pNN 1349 4599,pNN 999 3939]),
  (35,99,[pNP 999 3940,pNP 1079 4340,pPP 1080 4340,pPP 1000 3940]),
  (36,37,[pNP 999 820,pNP 982 875,pNP 984 1125,pNP 999 1180]),
  (36,38,[pNP 999 820,pNP 989 880,pNP 999 940]),
  (36,44,[pNP 999 820,pNP 888 1070,pNP 889 1930,pNP 999 2180]),
  (36,52,[pNP 999 820,pNP 1299 320,pNP 2119 320,pNN 2120 319,pNN 1299 319,pNN 999 819])
]

def q7Edges3 : List (ℕ × ℕ × List IPt) := [
  (36,100,[pNP 999 820,pNP 1039 720,pPP 1040 720,pPP 1000 820]),
  (37,39,[pNP 999 1180,pNP 989 1120,pNP 999 1060]),
  (37,45,[pNP 999 1180,pNP 1012 1230,pNP 1011 1770,pNP 999 1820]),
  (37,53,[pNP 999 1180,pNP 1374 440,pNP 2179 440,pNN 2180 439,pNN 1374 439,pNN 999 1179]),
  (37,101,[pNP 999 1180,pNP 964 1140,pNP 963 750,pPP 964 750,pPP 965 1140,pPP 1000 1180]),
  (38,39,[pNP 999 940,pNP 1009 1000,pNP 999 1060]),
  (38,46,[pNP 999 940,pNP 908 1170,pNP 909 1830,pNP 999 2060]),
  (38,54,[pNP 999 940,pNP 1324 360,pNP 2139 360,pNN 2140 359,pNN 1324 359,pNN 999 939]),
  (38,102,[pNP 999 940,pNP 1059 690,pPP 1060 690,pPP 1000 940]),
  (39,47,[pNP 999 1060,pNP 996 1085,pNP 1035 1150,pNP 1034 1850,pNP 996 1915,pNP 999 1940]),
  (39,55,[pNP 999 1060,pNP 1349 400,pNP 2159 400,pNN 2160 399,pNN 1349 399,pNN 999 1059]),
  (39,103,[pNP 999 1060,pNP 1079 660,pPP 1080 660,pPP 1000 1060]),
  (40,41,[pNP 999 2820,pNP 982 2875,pNP 984 3125,pNP 999 3180]),
  (40,42,[pNP 999 2820,pNP 989 2880,pNP 999 2940]),
  (40,44,[pNP 999 2820,pNP 1069 2630,pNP 1070 2370,pNP 999 2180]),
  (40,56,[pNP 999 2820,pNP 1249 2740,pNP 2429 2740,pNN 2430 2739,pNN 1249 2739,pNN 999 2819]),
  (40,104,[pNP 999 2820,pPP 1000 2820]),
  (41,43,[pNP 999 3180,pNP 989 3120,pNP 999 3060]),
  (41,45,[pNP 999 3180,pNP 964 3140,pNP 963 1860,pNP 999 1820]),
  (41,57,[pNP 999 3180,pNP 1249 3260,pNP 2639 3260,pNN 2640 3259,pNN 1249 3259,pNN 999 3179]),
  (41,105,[pNP 999 3180,pPP 1000 3180]),
  (42,43,[pNP 999 2940,pNP 1009 3000,pNP 999 3060]),
  (42,46,[pNP 999 2940,pNP 1089 2730,pNP 1090 2270,pNP 999 2060]),
  (42,58,[pNP 999 2940,pNP 1059 2900,pNP 2489 2900,pNN 2490 2899,pNN 1059 2899,pNN 999 2939]),
  (42,106,[pNP 999 2940,pPP 1000 2940]),
  (43,47,[pNP 999 3060,pNP 1109 2830,pNP 1110 2170,pNP 999 1940]),
  (43,59,[pNP 999 3060,pNP 1059 3020,pNP 2549 3020,pNN 2550 3019,pNN 1059 3019,pNN 999 3059]),
  (43,107,[pNP 999 3060,pPP 1000 3060]),
  (44,45,[pNP 999 2180,pNP 984 2125,pNP 982 1875,pNP 999 1820]),
  (44,46,[pNP 999 2180,pNP 989 2120,pNP 999 2060]),
  (44,60,[pNP 999 2180,pNP 1249 2260,pNP 2409 2260,pNN 2410 2259,pNN 1249 2259,pNN 999 2179]),
  (44,108,[pNP 999 2180,pPP 1000 2180]),
  (45,47,[pNP 999 1820,pNP 989 1880,pNP 999 1940]),
  (45,61,[pNP 999 1820,pNP 1249 1740,pNP 2269 1740,pNN 2270 1739,pNN 1249 1739,pNN 999 1819]),
  (45,109,[pNP 999 1820,pPP 1000 1820]),
  (46,47,[pNP 999 2060,pNP 1009 2000,pNP 999 1940]),
  (46,62,[pNP 999 2060,pNP 1059 2020,pNP 2349 2020,pNN 2350 2019,pNN 1059 2019,pNN 999 2059]),
  (46,110,[pNP 999 2060,pPP 1000 2060]),
  (47,63,[pNP 999 1940,pNP 1059 1900,pNP 2309 1900,pNN 2310 1899,pNN 1059 1899,pNN 999 1939]),
  (47,111,[pNP 999 1940,pPP 1000 1940]),
  (48,49,[pNN 999 4179,pNN 982 4124,pNN 984 3874,pNN 999 3819]),
  (48,50,[pNN 999 4179,pNN 989 4119,pNN 999 4059]),
  (48,52,[pNN 999 4179,pNN 759 4179,pNN 758 819,pNN 999 819]),
  (48,56,[pNN 999 4179,pNN 889 3929,pNN 888 3069,pNN 999 2819]),
  (48,112,[pNN 999 4179,pNN 1039 4279,pPN 1040 4279,pPN 1000 4179]),
  (49,51,[pNN 999 3819,pNN 989 3879,pNN 999 3939]),
  (49,53,[pNN 999 3819,pNN 849 3819,pNN 848 1179,pNN 999 1179]),
  (49,57,[pNN 999 3819,pNN 1011 3769,pNN 1012 3229,pNN 999 3179]),
  (49,113,[pNN 999 3819,pNN 964 3859,pNN 963 4249,pPN 964 4249,pPN 965 3859,pPN 1000 3819]),
  (50,51,[pNN 999 4059,pNN 1009 3999,pNN 999 3939]),
  (50,54,[pNN 999 4059,pNN 789 4059,pNN 788 939,pNN 999 939]),
  (50,58,[pNN 999 4059,pNN 909 3829,pNN 908 3169,pNN 999 2939]),
  (50,114,[pNN 999 4059,pNN 1059 4309,pPN 1060 4309,pPN 1000 4059]),
  (51,55,[pNN 999 3939,pNN 819 3939,pNN 818 1059,pNN 999 1059]),
  (51,59,[pNN 999 3939,pNN 996 3914,pNN 1034 3849,pNN 1035 3149,pNN 996 3084,pNN 999 3059]),
  (51,115,[pNN 999 3939,pNN 1079 4339,pPN 1080 4339,pPN 1000 3939])
]

def q7Edges4 : List (ℕ × ℕ × List IPt) := [
  (52,53,[pNN 999 819,pNN 984 874,pNN 982 1124,pNN 999 1179]),
  (52,54,[pNN 999 819,pNN 989 879,pNN 999 939]),
  (52,60,[pNN 999 819,pNN 888 1069,pNN 889 1929,pNN 999 2179]),
  (52,116,[pNN 999 819,pNN 1039 719,pPN 1040 719,pPN 1000 819]),
  (53,55,[pNN 999 1179,pNN 989 1119,pNN 999 1059]),
  (53,61,[pNN 999 1179,pNN 1012 1229,pNN 1011 1769,pNN 999 1819]),
  (53,117,[pNN 999 1179,pNN 964 1139,pNN 963 749,pPN 964 749,pPN 965 1139,pPN 1000 1179]),
  (54,55,[pNN 999 939,pNN 1009 999,pNN 999 1059]),
  (54,62,[pNN 999 939,pNN 908 1169,pNN 909 1829,pNN 999 2059]),
  (54,118,[pNN 999 939,pNN 1059 689,pPN 1060 689,pPN 1000 939]),
  (55,63,[pNN 999 1059,pNN 996 1084,pNN 1035 1149,pNN 1034 1849,pNN 996 1914,pNN 999 1939]),
  (55,119,[pNN 999 1059,pNN 1079 659,pPN 1080 659,pPN 1000 1059]),
  (56,57,[pNN 999 2819,pNN 984 2874,pNN 982 3124,pNN 999 3179]),
  (56,58,[pNN 999 2819,pNN 989 2879,pNN 999 2939]),
  (56,60,[pNN 999 2819,pNN 1069 2629,pNN 1070 2369,pNN 999 2179]),
  (56,120,[pNN 999 2819,pPN 1000 2819]),
  (57,59,[pNN 999 3179,pNN 989 3119,pNN 999 3059]),
  (57,61,[pNN 999 3179,pNN 964 3139,pNN 963 1859,pNN 999 1819]),
  (57,121,[pNN 999 3179,pPN 1000 3179]),
  (58,59,[pNN 999 2939,pNN 1009 2999,pNN 999 3059]),
  (58,62,[pNN 999 2939,pNN 1089 2729,pNN 1090 2269,pNN 999 2059]),
  (58,122,[pNN 999 2939,pPN 1000 2939]),
  (59,63,[pNN 999 3059,pNN 1109 2829,pNN 1110 2169,pNN 999 1939]),
  (59,123,[pNN 999 3059,pPN 1000 3059]),
  (60,61,[pNN 999 2179,pNN 982 2124,pNN 984 1874,pNN 999 1819]),
  (60,62,[pNN 999 2179,pNN 989 2119,pNN 999 2059]),
  (60,124,[pNN 999 2179,pPN 1000 2179]),
  (61,63,[pNN 999 1819,pNN 989 1879,pNN 999 1939]),
  (61,125,[pNN 999 1819,pPN 1000 1819]),
  (62,63,[pNN 999 2059,pNN 1009 1999,pNN 999 1939]),
  (62,126,[pNN 999 2059,pPN 1000 2059]),
  (63,127,[pNN 999 1939,pPN 1000 1939]),
  (64,65,[pPP 2000 4180,pPP 2015 4125,pPP 2017 3875,pPP 2000 3820]),
  (64,66,[pPP 2000 4180,pPP 2010 4120,pPP 2000 4060]),
  (64,68,[pPP 2000 4180,pPP 2240 4180,pPP 2241 820,pPP 2000 820]),
  (64,72,[pPP 2000 4180,pPP 2110 3930,pPP 2111 3070,pPP 2000 2820]),
  (64,80,[pPP 2000 4180,pPP 1960 4280,pPP 2720 4280,pPN 2721 4279,pPN 1960 4279,pPN 2000 4179]),
  (64,96,[pPP 2000 4180,pPP 1000 4180]),
  (65,67,[pPP 2000 3820,pPP 2010 3880,pPP 2000 3940]),
  (65,69,[pPP 2000 3820,pPP 2150 3820,pPP 2151 1180,pPP 2000 1180]),
  (65,73,[pPP 2000 3820,pPP 1988 3770,pPP 1987 3230,pPP 2000 3180]),
  (65,81,[pPP 2000 3820,pPP 2035 3860,pPP 2036 4250,pPP 2700 4250,pPN 2701 4249,pPN 2036 4249,pPN 2035 3859,pPN 2000 3819]),
  (65,97,[pPP 2000 3820,pPP 1000 3820]),
  (66,67,[pPP 2000 4060,pPP 1990 4000,pPP 2000 3940]),
  (66,70,[pPP 2000 4060,pPP 2210 4060,pPP 2211 940,pPP 2000 940]),
  (66,74,[pPP 2000 4060,pPP 2090 3830,pPP 2091 3170,pPP 2000 2940]),
  (66,82,[pPP 2000 4060,pPP 1940 4310,pPP 2740 4310,pPN 2741 4309,pPN 1940 4309,pPN 2000 4059]),
  (66,98,[pPP 2000 4060,pPP 1000 4060]),
  (67,71,[pPP 2000 3940,pPP 2180 3940,pPP 2181 1060,pPP 2000 1060]),
  (67,75,[pPP 2000 3940,pPP 2003 3915,pPP 1965 3850,pPP 1964 3150,pPP 2003 3085,pPP 2000 3060]),
  (67,83,[pPP 2000 3940,pPP 1920 4340,pPP 2760 4340,pPN 2761 4339,pPN 1920 4339,pPN 2000 3939]),
  (67,99,[pPP 2000 3940,pPP 1000 3940]),
  (68,69,[pPP 2000 820,pPP 2017 875,pPP 2015 1125,pPP 2000 1180]),
  (68,70,[pPP 2000 820,pPP 2010 880,pPP 2000 940]),
  (68,76,[pPP 2000 820,pPP 2111 1070,pPP 2110 1930,pPP 2000 2180]),
  (68,84,[pPP 2000 820,pPP 1960 720,pPP 2240 720,pPN 2241 719,pPN 1960 719,pPN 2000 819])
]

def q7Edges5 : List (ℕ × ℕ × List IPt) := [
  (68,100,[pPP 2000 820,pPP 1000 820]),
  (69,71,[pPP 2000 1180,pPP 2010 1120,pPP 2000 1060]),
  (69,77,[pPP 2000 1180,pPP 1987 1230,pPP 1988 1770,pPP 2000 1820]),
  (69,85,[pPP 2000 1180,pPP 2035 1140,pPP 2036 750,pPP 2260 750,pPN 2261 749,pPN 2036 749,pPN 2035 1139,pPN 2000 1179]),
  (69,101,[pPP 2000 1180,pPP 1000 1180]),
  (70,71,[pPP 2000 940,pPP 1990 1000,pPP 2000 1060]),
  (70,78,[pPP 2000 940,pPP 2091 1170,pPP 2090 1830,pPP 2000 2060]),
  (70,86,[pPP 2000 940,pPP 1940 690,pPP 2220 690,pPN 2221 689,pPN 1940 689,pPN 2000 939]),
  (70,102,[pPP 2000 940,pPP 1000 940]),
  (71,79,[pPP 2000 1060,pPP 2003 1085,pPP 1964 1150,pPP 1965 1850,pPP 2003 1915,pPP 2000 1940]),
  (71,87,[pPP 2000 1060,pPP 1920 660,pPP 2200 660,pPN 2201 659,pPN 1920 659,pPN 2000 1059]),
  (71,103,[pPP 2000 1060,pPP 1000 1060]),
  (72,73,[pPP 2000 2820,pPP 2017 2875,pPP 2015 3125,pPP 2000 3180]),
  (72,74,[pPP 2000 2820,pPP 2010 2880,pPP 2000 2940]),
  (72,76,[pPP 2000 2820,pPP 1930 2630,pPP 1929 2370,pPP 2000 2180]),
  (72,88,[pPP 2000 2820,pPP 2460 2820,pPN 2461 2819,pPN 2000 2819]),
  (72,104,[pPP 2000 2820,pPP 1000 2820]),
  (73,75,[pPP 2000 3180,pPP 2010 3120,pPP 2000 3060]),
  (73,77,[pPP 2000 3180,pPP 2035 3140,pPP 2036 1860,pPP 2000 1820]),
  (73,89,[pPP 2000 3180,pPP 2610 3180,pPN 2611 3179,pPN 2000 3179]),
  (73,105,[pPP 2000 3180,pPP 1000 3180]),
  (74,75,[pPP 2000 2940,pPP 1990 3000,pPP 2000 3060]),
  (74,78,[pPP 2000 2940,pPP 1910 2730,pPP 1909 2270,pPP 2000 2060]),
  (74,90,[pPP 2000 2940,pPP 2520 2940,pPN 2521 2939,pPN 2000 2939]),
  (74,106,[pPP 2000 2940,pPP 1000 2940]),
  (75,79,[pPP 2000 3060,pPP 1890 2830,pPP 1889 2170,pPP 2000 1940]),
  (75,91,[pPP 2000 3060,pPP 2580 3060,pPN 2581 3059,pPN 2000 3059]),
  (75,107,[pPP 2000 3060,pPP 1000 3060]),
  (76,77,[pPP 2000 2180,pPP 2015 2125,pPP 2017 1875,pPP 2000 1820]),
  (76,78,[pPP 2000 2180,pPP 2010 2120,pPP 2000 2060]),
  (76,92,[pPP 2000 2180,pPP 2390 2180,pPN 2391 2179,pPN 2000 2179]),
  (76,108,[pPP 2000 2180,pPP 1000 2180]),
  (77,79,[pPP 2000 1820,pPP 2010 1880,pPP 2000 1940]),
  (77,93,[pPP 2000 1820,pPP 2290 1820,pPN 2291 1819,pPN 2000 1819]),
  (77,109,[pPP 2000 1820,pPP 1000 1820]),
  (78,79,[pPP 2000 2060,pPP 1990 2000,pPP 2000 1940]),
  (78,94,[pPP 2000 2060,pPP 2370 2060,pPN 2371 2059,pPN 2000 2059]),
  (78,110,[pPP 2000 2060,pPP 1000 2060]),
  (79,95,[pPP 2000 1940,pPP 2330 1940,pPN 2331 1939,pPN 2000 1939]),
  (79,111,[pPP 2000 1940,pPP 1000 1940]),
  (80,81,[pPN 2000 4179,pPN 2017 4124,pPN 2015 3874,pPN 2000 3819]),
  (80,82,[pPN 2000 4179,pPN 2010 4119,pPN 2000 4059]),
  (80,84,[pPN 2000 4179,pPN 2240 4179,pPN 2241 819,pPN 2000 819]),
  (80,88,[pPN 2000 4179,pPN 2110 3929,pPN 2111 3069,pPN 2000 2819]),
  (80,112,[pPN 2000 4179,pPN 1000 4179]),
  (81,83,[pPN 2000 3819,pPN 2010 3879,pPN 2000 3939]),
  (81,85,[pPN 2000 3819,pPN 2150 3819,pPN 2151 1179,pPN 2000 1179]),
  (81,89,[pPN 2000 3819,pPN 1988 3769,pPN 1987 3229,pPN 2000 3179]),
  (81,113,[pPN 2000 3819,pPN 1000 3819]),
  (82,83,[pPN 2000 4059,pPN 1990 3999,pPN 2000 3939]),
  (82,86,[pPN 2000 4059,pPN 2210 4059,pPN 2211 939,pPN 2000 939]),
  (82,90,[pPN 2000 4059,pPN 2090 3829,pPN 2091 3169,pPN 2000 2939]),
  (82,114,[pPN 2000 4059,pPN 1000 4059]),
  (83,87,[pPN 2000 3939,pPN 2180 3939,pPN 2181 1059,pPN 2000 1059]),
  (83,91,[pPN 2000 3939,pPN 2003 3914,pPN 1965 3849,pPN 1964 3149,pPN 2003 3084,pPN 2000 3059]),
  (83,115,[pPN 2000 3939,pPN 1000 3939])
]

def q7Edges6 : List (ℕ × ℕ × List IPt) := [
  (84,85,[pPN 2000 819,pPN 2015 874,pPN 2017 1124,pPN 2000 1179]),
  (84,86,[pPN 2000 819,pPN 2010 879,pPN 2000 939]),
  (84,92,[pPN 2000 819,pPN 2111 1069,pPN 2110 1929,pPN 2000 2179]),
  (84,116,[pPN 2000 819,pPN 1000 819]),
  (85,87,[pPN 2000 1179,pPN 2010 1119,pPN 2000 1059]),
  (85,93,[pPN 2000 1179,pPN 1987 1229,pPN 1988 1769,pPN 2000 1819]),
  (85,117,[pPN 2000 1179,pPN 1000 1179]),
  (86,87,[pPN 2000 939,pPN 1990 999,pPN 2000 1059]),
  (86,94,[pPN 2000 939,pPN 2091 1169,pPN 2090 1829,pPN 2000 2059]),
  (86,118,[pPN 2000 939,pPN 1000 939]),
  (87,95,[pPN 2000 1059,pPN 2003 1084,pPN 1964 1149,pPN 1965 1849,pPN 2003 1914,pPN 2000 1939]),
  (87,119,[pPN 2000 1059,pPN 1000 1059]),
  (88,89,[pPN 2000 2819,pPN 2015 2874,pPN 2017 3124,pPN 2000 3179]),
  (88,90,[pPN 2000 2819,pPN 2010 2879,pPN 2000 2939]),
  (88,92,[pPN 2000 2819,pPN 1930 2629,pPN 1929 2369,pPN 2000 2179]),
  (88,120,[pPN 2000 2819,pPN 1000 2819]),
  (89,91,[pPN 2000 3179,pPN 2010 3119,pPN 2000 3059]),
  (89,93,[pPN 2000 3179,pPN 2035 3139,pPN 2036 1859,pPN 2000 1819]),
  (89,121,[pPN 2000 3179,pPN 1000 3179]),
  (90,91,[pPN 2000 2939,pPN 1990 2999,pPN 2000 3059]),
  (90,94,[pPN 2000 2939,pPN 1910 2729,pPN 1909 2269,pPN 2000 2059]),
  (90,122,[pPN 2000 2939,pPN 1000 2939]),
  (91,95,[pPN 2000 3059,pPN 1890 2829,pPN 1889 2169,pPN 2000 1939]),
  (91,123,[pPN 2000 3059,pPN 1000 3059]),
  (92,93,[pPN 2000 2179,pPN 2017 2124,pPN 2015 1874,pPN 2000 1819]),
  (92,94,[pPN 2000 2179,pPN 2010 2119,pPN 2000 2059]),
  (92,124,[pPN 2000 2179,pPN 1000 2179]),
  (93,95,[pPN 2000 1819,pPN 2010 1879,pPN 2000 1939]),
  (93,125,[pPN 2000 1819,pPN 1000 1819]),
  (94,95,[pPN 2000 2059,pPN 1990 1999,pPN 2000 1939]),
  (94,126,[pPN 2000 2059,pPN 1000 2059]),
  (95,127,[pPN 2000 1939,pPN 1000 1939]),
  (96,97,[pPP 1000 4180,pPP 985 4125,pPP 983 3875,pPP 1000 3820]),
  (96,98,[pPP 1000 4180,pPP 990 4120,pPP 1000 4060]),
  (96,100,[pPP 1000 4180,pPP 760 4180,pPP 759 820,pPP 1000 820]),
  (96,104,[pPP 1000 4180,pPP 890 3930,pPP 889 3070,pPP 1000 2820]),
  (96,112,[pPP 1000 4180,pPP 1300 4680,pPP 2880 4680,pPN 2881 4679,pPN 1300 4679,pPN 1000 4179]),
  (97,99,[pPP 1000 3820,pPP 990 3880,pPP 1000 3940]),
  (97,101,[pPP 1000 3820,pPP 850 3820,pPP 849 1180,pPP 1000 1180]),
  (97,105,[pPP 1000 3820,pPP 1012 3770,pPP 1013 3230,pPP 1000 3180]),
  (97,113,[pPP 1000 3820,pPP 1375 4560,pPP 2820 4560,pPN 2821 4559,pPN 1375 4559,pPN 1000 3819]),
  (98,99,[pPP 1000 4060,pPP 1010 4000,pPP 1000 3940]),
  (98,102,[pPP 1000 4060,pPP 790 4060,pPP 789 940,pPP 1000 940]),
  (98,106,[pPP 1000 4060,pPP 910 3830,pPP 909 3170,pPP 1000 2940]),
  (98,114,[pPP 1000 4060,pPP 1325 4640,pPP 2860 4640,pPN 2861 4639,pPN 1325 4639,pPN 1000 4059]),
  (99,103,[pPP 1000 3940,pPP 820 3940,pPP 819 1060,pPP 1000 1060]),
  (99,107,[pPP 1000 3940,pPP 997 3915,pPP 1035 3850,pPP 1036 3150,pPP 997 3085,pPP 1000 3060]),
  (99,115,[pPP 1000 3940,pPP 1350 4600,pPP 2840 4600,pPN 2841 4599,pPN 1350 4599,pPN 1000 3939]),
  (100,101,[pPP 1000 820,pPP 983 875,pPP 985 1125,pPP 1000 1180]),
  (100,102,[pPP 1000 820,pPP 990 880,pPP 1000 940]),
  (100,108,[pPP 1000 820,pPP 889 1070,pPP 890 1930,pPP 1000 2180]),
  (100,116,[pPP 1000 820,pPP 1300 320,pPP 2120 320,pPN 2121 319,pPN 1300 319,pPN 1000 819]),
  (101,103,[pPP 1000 1180,pPP 990 1120,pPP 1000 1060]),
  (101,109,[pPP 1000 1180,pPP 1013 1230,pPP 1012 1770,pPP 1000 1820]),
  (101,117,[pPP 1000 1180,pPP 1375 440,pPP 2180 440,pPN 2181 439,pPN 1375 439,pPN 1000 1179]),
  (102,103,[pPP 1000 940,pPP 1010 1000,pPP 1000 1060])
]

def q7Edges7 : List (ℕ × ℕ × List IPt) := [
  (102,110,[pPP 1000 940,pPP 909 1170,pPP 910 1830,pPP 1000 2060]),
  (102,118,[pPP 1000 940,pPP 1325 360,pPP 2140 360,pPN 2141 359,pPN 1325 359,pPN 1000 939]),
  (103,111,[pPP 1000 1060,pPP 997 1085,pPP 1036 1150,pPP 1035 1850,pPP 997 1915,pPP 1000 1940]),
  (103,119,[pPP 1000 1060,pPP 1350 400,pPP 2160 400,pPN 2161 399,pPN 1350 399,pPN 1000 1059]),
  (104,105,[pPP 1000 2820,pPP 983 2875,pPP 985 3125,pPP 1000 3180]),
  (104,106,[pPP 1000 2820,pPP 990 2880,pPP 1000 2940]),
  (104,108,[pPP 1000 2820,pPP 1070 2630,pPP 1071 2370,pPP 1000 2180]),
  (104,120,[pPP 1000 2820,pPP 1250 2740,pPP 2430 2740,pPN 2431 2739,pPN 1250 2739,pPN 1000 2819]),
  (105,107,[pPP 1000 3180,pPP 990 3120,pPP 1000 3060]),
  (105,109,[pPP 1000 3180,pPP 965 3140,pPP 964 1860,pPP 1000 1820]),
  (105,121,[pPP 1000 3180,pPP 1250 3260,pPP 2640 3260,pPN 2641 3259,pPN 1250 3259,pPN 1000 3179]),
  (106,107,[pPP 1000 2940,pPP 1010 3000,pPP 1000 3060]),
  (106,110,[pPP 1000 2940,pPP 1090 2730,pPP 1091 2270,pPP 1000 2060]),
  (106,122,[pPP 1000 2940,pPP 1060 2900,pPP 2490 2900,pPN 2491 2899,pPN 1060 2899,pPN 1000 2939]),
  (107,111,[pPP 1000 3060,pPP 1110 2830,pPP 1111 2170,pPP 1000 1940]),
  (107,123,[pPP 1000 3060,pPP 1060 3020,pPP 2550 3020,pPN 2551 3019,pPN 1060 3019,pPN 1000 3059]),
  (108,109,[pPP 1000 2180,pPP 985 2125,pPP 983 1875,pPP 1000 1820]),
  (108,110,[pPP 1000 2180,pPP 990 2120,pPP 1000 2060]),
  (108,124,[pPP 1000 2180,pPP 1250 2260,pPP 2410 2260,pPN 2411 2259,pPN 1250 2259,pPN 1000 2179]),
  (109,111,[pPP 1000 1820,pPP 990 1880,pPP 1000 1940]),
  (109,125,[pPP 1000 1820,pPP 1250 1740,pPP 2270 1740,pPN 2271 1739,pPN 1250 1739,pPN 1000 1819]),
  (110,111,[pPP 1000 2060,pPP 1010 2000,pPP 1000 1940]),
  (110,126,[pPP 1000 2060,pPP 1060 2020,pPP 2350 2020,pPN 2351 2019,pPN 1060 2019,pPN 1000 2059]),
  (111,127,[pPP 1000 1940,pPP 1060 1900,pPP 2310 1900,pPN 2311 1899,pPN 1060 1899,pPN 1000 1939]),
  (112,113,[pPN 1000 4179,pPN 983 4124,pPN 985 3874,pPN 1000 3819]),
  (112,114,[pPN 1000 4179,pPN 990 4119,pPN 1000 4059]),
  (112,116,[pPN 1000 4179,pPN 760 4179,pPN 759 819,pPN 1000 819]),
  (112,120,[pPN 1000 4179,pPN 890 3929,pPN 889 3069,pPN 1000 2819]),
  (113,115,[pPN 1000 3819,pPN 990 3879,pPN 1000 3939]),
  (113,117,[pPN 1000 3819,pPN 850 3819,pPN 849 1179,pPN 1000 1179]),
  (113,121,[pPN 1000 3819,pPN 1012 3769,pPN 1013 3229,pPN 1000 3179]),
  (114,115,[pPN 1000 4059,pPN 1010 3999,pPN 1000 3939]),
  (114,118,[pPN 1000 4059,pPN 790 4059,pPN 789 939,pPN 1000 939]),
  (114,122,[pPN 1000 4059,pPN 910 3829,pPN 909 3169,pPN 1000 2939]),
  (115,119,[pPN 1000 3939,pPN 820 3939,pPN 819 1059,pPN 1000 1059]),
  (115,123,[pPN 1000 3939,pPN 997 3914,pPN 1035 3849,pPN 1036 3149,pPN 997 3084,pPN 1000 3059]),
  (116,117,[pPN 1000 819,pPN 985 874,pPN 983 1124,pPN 1000 1179]),
  (116,118,[pPN 1000 819,pPN 990 879,pPN 1000 939]),
  (116,124,[pPN 1000 819,pPN 889 1069,pPN 890 1929,pPN 1000 2179]),
  (117,119,[pPN 1000 1179,pPN 990 1119,pPN 1000 1059]),
  (117,125,[pPN 1000 1179,pPN 1013 1229,pPN 1012 1769,pPN 1000 1819]),
  (118,119,[pPN 1000 939,pPN 1010 999,pPN 1000 1059]),
  (118,126,[pPN 1000 939,pPN 909 1169,pPN 910 1829,pPN 1000 2059]),
  (119,127,[pPN 1000 1059,pPN 997 1084,pPN 1036 1149,pPN 1035 1849,pPN 997 1914,pPN 1000 1939]),
  (120,121,[pPN 1000 2819,pPN 985 2874,pPN 983 3124,pPN 1000 3179]),
  (120,122,[pPN 1000 2819,pPN 990 2879,pPN 1000 2939]),
  (120,124,[pPN 1000 2819,pPN 1070 2629,pPN 1071 2369,pPN 1000 2179]),
  (121,123,[pPN 1000 3179,pPN 990 3119,pPN 1000 3059]),
  (121,125,[pPN 1000 3179,pPN 965 3139,pPN 964 1859,pPN 1000 1819]),
  (122,123,[pPN 1000 2939,pPN 1010 2999,pPN 1000 3059]),
  (122,126,[pPN 1000 2939,pPN 1090 2729,pPN 1091 2269,pPN 1000 2059]),
  (123,127,[pPN 1000 3059,pPN 1110 2829,pPN 1111 2169,pPN 1000 1939]),
  (124,125,[pPN 1000 2179,pPN 983 2124,pPN 985 1874,pPN 1000 1819]),
  (124,126,[pPN 1000 2179,pPN 990 2119,pPN 1000 2059]),
  (125,127,[pPN 1000 1819,pPN 990 1879,pPN 1000 1939]),
  (126,127,[pPN 1000 2059,pPN 1010 1999,pPN 1000 1939])
]

def q7EdgesData : List (ℕ × ℕ × List IPt) := q7Edges0 ++ q7Edges1 ++ q7Edges2 ++ q7Edges3 ++ q7Edges4 ++ q7Edges5 ++ q7Edges6 ++ q7Edges7

def q7SegsData : List ISeg := buildAllSegs 0 q7EdgesData

def q7SegsL : List ISeg := q7SegsData.filter fun s => segInBox s (-3000) 0 (-5000) 5000
def q7SegsR : List ISeg := q7SegsData.filter fun s => segInBox s 0 3000 (-5000) 5000

def q7SegsLB : List ISeg := q7SegsL.filter fun s => segInBox s (-3000) 0 (-5000) 0
def q7SegsLT : List ISeg := q7SegsL.filter fun s => segInBox s (-3000) 0 0 5000
def q7SegsRB : List ISeg := q7SegsR.filter fun s => segInBox s 0 3000 (-5000) 0
def q7SegsRT : List ISeg := q7SegsR.filter fun s => segInBox s 0 3000 0 5000

set_option maxRecDepth 20000 in
lemma q7_pos_len : q7PosData.length = 128 := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma q7_keys : q7EdgesData.map (fun e => (e.1, e.2.1)) = allOrdQ7Edges := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma q7_pos_inj : checkAllDistinctI q7PosData = true := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma q7_edges_ok : q7EdgesData.all (checkEdgeBasic q7PosData) = true := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma q7_verts_ok : checkVertsBasic q7PosData q7EdgesData = true := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma q7_avoids_ok : checkAvoidsCols q7PosData q7SegsData = true := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma q7_box0 : kdCheck 14 (-3000) 0 (-5000) (-2500) true
    (q7SegsLB.filter fun s => segInBox s (-3000) 0 (-5000) (-2500)) = some 218 := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma q7_box1 : kdCheck 14 (-3000) 0 (-2500) 0 true
    (q7SegsLB.filter fun s => segInBox s (-3000) 0 (-2500) 0) = some 218 := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma q7_box2 : kdCheck 14 (-3000) 0 0 2500 true
    (q7SegsLT.filter fun s => segInBox s (-3000) 0 0 2500) = some 218 := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma q7_box3 : kdCheck 14 (-3000) 0 2500 5000 true
    (q7SegsLT.filter fun s => segInBox s (-3000) 0 2500 5000) = some 218 := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma q7_box4 : kdCheck 14 0 3000 (-5000) (-2500) true
    (q7SegsRB.filter fun s => segInBox s 0 3000 (-5000) (-2500)) = some 218 := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma q7_box5 : kdCheck 14 0 3000 (-2500) 0 true
    (q7SegsRB.filter fun s => segInBox s 0 3000 (-2500) 0) = some 218 := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma q7_box6 : kdCheck 14 0 3000 0 2500 true
    (q7SegsRT.filter fun s => segInBox s 0 3000 0 2500) = some 218 := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma q7_box7 : kdCheck 14 0 3000 2500 5000 true
    (q7SegsRT.filter fun s => segInBox s 0 3000 2500 5000) = some 218 := by rfl

lemma q7_valid_all : ∀ s ∈ q7SegsData, ValidSeg (q7PosFn q7PosData) s :=
  validSeg_of_checkEdgeBasic q7PosData q7EdgesData q7_edges_ok

lemma q7_box_root : BoxVerified (q7PosFn q7PosData) (-3000) 3000 (-5000) 5000 q7SegsData 1744 := by
  have hvL : ∀ s ∈ q7SegsL, ValidSeg (q7PosFn q7PosData) s :=
    fun s hs => q7_valid_all s (List.mem_filter.mp hs).1
  have hvR : ∀ s ∈ q7SegsR, ValidSeg (q7PosFn q7PosData) s :=
    fun s hs => q7_valid_all s (List.mem_filter.mp hs).1
  have hvLB : ∀ s ∈ q7SegsLB, ValidSeg (q7PosFn q7PosData) s :=
    fun s hs => hvL s (List.mem_filter.mp hs).1
  have hvLT : ∀ s ∈ q7SegsLT, ValidSeg (q7PosFn q7PosData) s :=
    fun s hs => hvL s (List.mem_filter.mp hs).1
  have hvRB : ∀ s ∈ q7SegsRB, ValidSeg (q7PosFn q7PosData) s :=
    fun s hs => hvR s (List.mem_filter.mp hs).1
  have hvRT : ∀ s ∈ q7SegsRT, ValidSeg (q7PosFn q7PosData) s :=
    fun s hs => hvR s (List.mem_filter.mp hs).1
  have hb0 := kdCheck_sound 14 (-3000) 0 (-5000) (-2500) true _ 218
    (fun s hs => hvLB s (List.mem_filter.mp hs).1) q7_box0
  have hb1 := kdCheck_sound 14 (-3000) 0 (-2500) 0 true _ 218
    (fun s hs => hvLB s (List.mem_filter.mp hs).1) q7_box1
  have hb2 := kdCheck_sound 14 (-3000) 0 0 2500 true _ 218
    (fun s hs => hvLT s (List.mem_filter.mp hs).1) q7_box2
  have hb3 := kdCheck_sound 14 (-3000) 0 2500 5000 true _ 218
    (fun s hs => hvLT s (List.mem_filter.mp hs).1) q7_box3
  have hb4 := kdCheck_sound 14 0 3000 (-5000) (-2500) true _ 218
    (fun s hs => hvRB s (List.mem_filter.mp hs).1) q7_box4
  have hb5 := kdCheck_sound 14 0 3000 (-2500) 0 true _ 218
    (fun s hs => hvRB s (List.mem_filter.mp hs).1) q7_box5
  have hb6 := kdCheck_sound 14 0 3000 0 2500 true _ 218
    (fun s hs => hvRT s (List.mem_filter.mp hs).1) q7_box6
  have hb7 := kdCheck_sound 14 0 3000 2500 5000 true _ 218
    (fun s hs => hvRT s (List.mem_filter.mp hs).1) q7_box7
  have hLB := boxVerified_splitY hb0 hb1
  have hLT := boxVerified_splitY hb2 hb3
  have hRB := boxVerified_splitY hb4 hb5
  have hRT := boxVerified_splitY hb6 hb7
  have hL := boxVerified_splitY hLB hLT
  have hR := boxVerified_splitY hRB hRT
  exact boxVerified_splitX hL hR

lemma BalancedPLDrawing.q7 :
    ∃ D : BalancedPLDrawing 7, (crossPairs D).card ≤ 2 * 1744 :=
  mkIntQ7Drawing_exists q7PosData q7EdgesData 1744
    q7_pos_len q7_keys q7_pos_inj q7_edges_ok q7_verts_ok q7_avoids_ok q7_box_root

/-! ## Section 6: Final induction and OMA.solution -/

lemma exists_small (d : ℕ) :
    ∃ D : BalancedPLDrawing d, (crossPairs D).card ≤ 2 * recSmall d := by
  induction d with
  | zero =>
    refine ⟨BalancedPLDrawing.zero, ?_⟩
    simp [BalancedPLDrawing.zero_crossPairs, recSmall]
  | succ d ih =>
    rcases ih with ⟨D, hD⟩
    exact BalancedPLDrawing.step D hD

lemma exists_big (k : ℕ) :
    ∃ D : BalancedPLDrawing (7 + k), (crossPairs D).card ≤ 2 * recBig k := by
  induction k with
  | zero =>
    exact BalancedPLDrawing.q7
  | succ k ih =>
    rcases ih with ⟨D, hD⟩
    exact BalancedPLDrawing.step D hD

end HypercubeUpper

theorem OMA.solution : OMA.R_opg_the_crossing_number_of_the_hypercube_R1.H1 := by
  intro d
  by_cases hd : d < 7
  · rcases HypercubeUpper.exists_small d with ⟨D, hD⟩
    have hcr : (OMA.S_opg_the_crossing_number_of_the_hypercube.cr
        (OMA.S_opg_the_crossing_number_of_the_hypercube.hypercube d) : ℝ) ≤
        (HypercubeUpper.recSmall d : ℝ) := by
      exact_mod_cast D.cr_le hD
    exact hcr.trans (HypercubeUpper.recSmall_le d hd)
  · have hge : 7 ≤ d := by omega
    set k := d - 7
    have hdk : d = 7 + k := by omega
    rw [hdk]
    rcases HypercubeUpper.exists_big k with ⟨D, hD⟩
    have hcr : (OMA.S_opg_the_crossing_number_of_the_hypercube.cr
        (OMA.S_opg_the_crossing_number_of_the_hypercube.hypercube (7 + k)) : ℝ) ≤
        (HypercubeUpper.recBig k : ℝ) := by
      exact_mod_cast D.cr_le hD
    exact hcr.trans (HypercubeUpper.recBig_le k)
