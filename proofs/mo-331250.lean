import OMAStatements.S_mo_331250

namespace OMA.S_mo_331250

lemma below_coe (a : ℝ) (q : ℚ) : below a (q : WithTop ℚ) ↔ a < (q : ℝ) := Iff.rfl

lemma below_mono {a : ℝ} {w w' : WithTop ℚ} (h : w ≤ w') (hw : below a w) : below a w' := by
  induction w' using WithTop.recTopCoe with
  | top => trivial
  | coe t' =>
    induction w using WithTop.recTopCoe with
    | top => exact absurd h (by simp)
    | coe t =>
      rw [below_coe] at *
      have : (t : ℝ) ≤ t' := by exact_mod_cast WithTop.coe_le_coe.1 h
      linarith

lemma below_anti {a b : ℝ} {w : WithTop ℚ} (hab : b ≤ a) (h : below a w) : below b w := by
  induction w using WithTop.recTopCoe with
  | top => trivial
  | coe t => rw [below_coe] at *; linarith

lemma not_below_zero {a : ℝ} (ha : 0 < a) : ¬ below a 0 := by
  intro h
  have : below a ((0:ℚ) : WithTop ℚ) := h
  rw [below_coe] at this
  push_cast at this
  linarith

lemma combine_top_top : combine ⊤ ⊤ = ⊤ := rfl
lemma combine_coe_top (h : ℚ) : combine (h : WithTop ℚ) ⊤ = ((1 + h : ℚ) : WithTop ℚ) := rfl
lemma combine_top_coe (t : ℚ) : combine ⊤ (t : WithTop ℚ) = (t : WithTop ℚ) := rfl
lemma combine_coe_coe (h t : ℚ) : combine (h : WithTop ℚ) (t : WithTop ℚ) =
    ((min t (t * (1 + h) / (1 + t)) : ℚ) : WithTop ℚ) := rfl

lemma combine_nonneg {h t : WithTop ℚ} (hh : 0 ≤ h) (ht : 0 ≤ t) : 0 ≤ combine h t := by
  induction h using WithTop.recTopCoe with
  | top =>
    induction t using WithTop.recTopCoe with
    | top => rw [combine_top_top]; exact le_top
    | coe t => rw [combine_top_coe]; exact ht
  | coe h =>
    have hh' : (0:ℚ) ≤ h := by exact_mod_cast hh
    induction t using WithTop.recTopCoe with
    | top =>
      rw [combine_coe_top]
      have : (0:ℚ) ≤ 1 + h := by linarith
      exact_mod_cast this
    | coe t =>
      have ht' : (0:ℚ) ≤ t := by exact_mod_cast ht
      rw [combine_coe_coe]
      have : (0:ℚ) ≤ min t (t * (1 + h) / (1 + t)) := le_min ht' (by positivity)
      exact_mod_cast this

lemma comb_iff {a : ℝ} (ha : 0 < a) {h t : WithTop ℚ} (hh : 0 ≤ h) (ht : 0 ≤ t) :
    below a (combine h t) ↔ ∃ x : ℝ, 0 < x ∧ x < 1 ∧ (a ≤ x ∨ below (a - x) h) ∧
      below (a / (1 - x)) t := by
  induction h using WithTop.recTopCoe with
  | top =>
    induction t using WithTop.recTopCoe with
    | top =>
      rw [combine_top_top]
      exact ⟨fun _ => ⟨1/2, by norm_num, by norm_num, Or.inr trivial, trivial⟩, fun _ => trivial⟩
    | coe t =>
      rw [combine_top_coe, below_coe]
      constructor
      · intro hat
        have htpos : (0:ℝ) < t := by linarith
        have h1 : a / t < 1 := (div_lt_one htpos).2 hat
        have h2 : 0 < a / t := div_pos ha htpos
        refine ⟨(1 - a / t) / 2, by linarith, by linarith, Or.inr trivial, ?_⟩
        rw [below_coe, div_lt_iff₀ (by linarith)]
        have : (t:ℝ) * (1 - (1 - a / t) / 2) = t/2 + a/2 := by field_simp; ring
        rw [this]; linarith
      · rintro ⟨x, hx0, hx1, -, hT⟩
        rw [below_coe, div_lt_iff₀ (by linarith)] at hT
        have ht0 : (0:ℝ) < t := by nlinarith
        nlinarith
  | coe h =>
    have hh' : (0:ℝ) ≤ h := by exact_mod_cast hh
    induction t using WithTop.recTopCoe with
    | top =>
      rw [combine_coe_top, below_coe]
      push_cast
      constructor
      · intro hah
        have hm0 : (0:ℝ) ≤ max 0 (a - h) := le_max_left _ _
        have hm1 : max 0 (a - h) < 1 := max_lt (by norm_num) (by linarith)
        have hm2 : a - h ≤ max 0 (a - h) := le_max_right _ _
        refine ⟨(1 + max 0 (a - h)) / 2, by linarith, by linarith, Or.inr ?_, trivial⟩
        rw [below_coe]; linarith
      · rintro ⟨x, hx0, hx1, hH, -⟩
        rcases hH with hH | hH
        · linarith
        · rw [below_coe] at hH; linarith
    | coe t =>
      have ht' : (0:ℝ) ≤ t := by exact_mod_cast ht
      rw [combine_coe_coe, below_coe]
      push_cast
      rw [lt_min_iff]
      constructor
      · rintro ⟨hat, hat2⟩
        have htpos : (0:ℝ) < t := by linarith
        rw [lt_div_iff₀ (by linarith)] at hat2
        set r := a / (t:ℝ) with hr_def
        have hr : a = r * t := by rw [hr_def]; field_simp
        have hr0 : 0 < r := div_pos ha htpos
        have hr1 : r < 1 := by nlinarith
        have hlo : a - h < 1 - r := by
          by_contra hc
          replace hc := not_lt.mp hc
          have := mul_le_mul_of_nonneg_left hc htpos.le
          nlinarith
        have hm0 : (0:ℝ) ≤ max 0 (a - h) := le_max_left _ _
        have hm1 : max 0 (a - h) < 1 - r := max_lt (by linarith) hlo
        have hm2 : a - h ≤ max 0 (a - h) := le_max_right _ _
        refine ⟨(max 0 (a - h) + (1 - r)) / 2, by linarith, by linarith, Or.inr ?_, ?_⟩
        · rw [below_coe]; linarith
        · rw [below_coe, div_lt_iff₀ (by linarith)]
          have : r < 1 - (max 0 (a - h) + (1 - r)) / 2 := by linarith
          have := mul_lt_mul_of_pos_left this htpos
          nlinarith
      · rintro ⟨x, hx0, hx1, hH, hT⟩
        rw [below_coe, div_lt_iff₀ (by linarith)] at hT
        have ht0 : (0:ℝ) < t := by nlinarith
        refine ⟨by nlinarith, ?_⟩
        rw [lt_div_iff₀ (by linarith)]
        rcases hH with hH | hH
        · nlinarith [mul_le_mul_of_nonneg_left hH ht0.le, mul_nonneg ht0.le hh']
        · rw [below_coe] at hH
          nlinarith [mul_lt_mul_of_pos_left hH ht0]

lemma foldl_max_ge (l : List (WithTop ℚ)) (init : WithTop ℚ) :
    init ≤ l.foldl max init ∧ ∀ e ∈ l, e ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp
  | cons e l ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max init e)
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact le_trans (le_max_right _ _) h1
    · exact h2 e' he'

lemma foldl_max_mem (l : List (WithTop ℚ)) (init : WithTop ℚ) :
    l.foldl max init = init ∨ l.foldl max init ∈ l := by
  induction l generalizing init with
  | nil => simp
  | cons e l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (max init e) with h | h
    · rw [h]
      rcases max_choice init e with h' | h'
      · left; exact h'
      · right; left; exact h'
    · right; right; exact h

def thB (n j : ℕ) (a : ℝ) : Prop := below a (threshold n j)

lemma threshold_zero (j : ℕ) : threshold 0 j = if j = 0 then ⊤ else 0 := rfl

lemma threshold_succ (n j : ℕ) : threshold (n+1) j =
    if j ≤ 2^n then ⊤ else if 2 * 2^n < j then 0 else
      ((List.range (2^n - (j - 2^n) + 1)).map fun u =>
        combine (threshold n (j - 2^n + u)) (threshold n (j - (j - 2^n + u)))).foldl max
        (combine (threshold n (j - 2^n)) (threshold n (2^n))) := rfl

lemma threshold_nonneg : ∀ n j, 0 ≤ threshold n j
  | 0, j => by
      rw [threshold_zero]; split_ifs
      · exact le_top
      · exact le_rfl
  | n+1, j => by
      rw [threshold_succ]
      split_ifs
      · exact le_top
      · exact le_rfl
      · exact le_trans (combine_nonneg (threshold_nonneg n _) (threshold_nonneg n _))
          (foldl_max_ge _ _).1

lemma thB_zero (n : ℕ) (b : ℝ) : thB n 0 b := by
  cases n with
  | zero => rw [thB, threshold_zero, if_pos rfl]; trivial
  | succ n => rw [thB, threshold_succ, if_pos (Nat.zero_le _)]; trivial

lemma thB_bound {n j : ℕ} {b : ℝ} (hb : 0 < b) (h : thB n j b) : j ≤ 2^n := by
  cases n with
  | zero =>
    rw [thB, threshold_zero] at h
    split_ifs at h with hj
    · simp [hj]
    · exact absurd h (not_below_zero hb)
  | succ n =>
    rw [thB, threshold_succ] at h
    rw [pow_succ]
    split_ifs at h with h1 h2
    · omega
    · exact absurd h (not_below_zero hb)
    · omega

def HOK (n i : ℕ) (a x : ℝ) : Prop := (a ≤ x ∧ i ≤ 2^n) ∨ (x < a ∧ thB n i (a - x))
def TOK (n i : ℕ) (a x : ℝ) : Prop := i = 0 ∨ (x < 1 ∧ thB n i (a / (1 - x)))

lemma HOK_bound {n i : ℕ} {a x : ℝ} (h : HOK n i a x) : i ≤ 2^n := by
  rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
  · exact h
  · exact thB_bound (by linarith) h2

lemma TOK_bound {n i : ℕ} {a x : ℝ} (ha : 0 < a) (h : TOK n i a x) : i ≤ 2^n := by
  rcases h with h | ⟨h1, h2⟩
  · rw [h]; exact Nat.zero_le _
  · exact thB_bound (div_pos ha (by linarith)) h2

lemma key {n : ℕ} (hmono : ∀ j j' (b : ℝ), 0 < b → thB n j b → j' ≤ j → thB n j' b)
    {j : ℕ} {a : ℝ} (ha : 0 < a) :
    thB (n+1) j a ↔ ∃ x, 0 < x ∧ ∃ i i', j ≤ i + i' ∧ HOK n i a x ∧ TOK n i' a x := by
  constructor
  · intro h
    rw [thB, threshold_succ] at h
    split_ifs at h with h1 h2
    · exact ⟨a, ha, j, 0, by omega, Or.inl ⟨le_rfl, h1⟩, Or.inl rfl⟩
    · exact absurd h (not_below_zero ha)
    · have hex : ∃ i, j - 2^n ≤ i ∧ i ≤ 2^n ∧
          below a (combine (threshold n i) (threshold n (j - i))) := by
        rcases foldl_max_mem _ _ with he | he
        · rw [he] at h
          refine ⟨j - 2^n, le_rfl, by omega, ?_⟩
          have : j - (j - 2^n) = 2^n := by omega
          rw [this]; exact h
        · rw [List.mem_map] at he
          obtain ⟨u, hu, hue⟩ := he
          rw [List.mem_range] at hu
          refine ⟨j - 2^n + u, by omega, by omega, ?_⟩
          rw [hue]; exact h
      obtain ⟨i, hi1, hi2, hb⟩ := hex
      rw [comb_iff ha (threshold_nonneg _ _) (threshold_nonneg _ _)] at hb
      obtain ⟨x, hx0, hx1, hH, hT⟩ := hb
      refine ⟨x, hx0, i, j - i, by omega, ?_, Or.inr ⟨hx1, hT⟩⟩
      by_cases hax : a ≤ x
      · exact Or.inl ⟨hax, hi2⟩
      · exact Or.inr ⟨not_le.mp hax, hH.resolve_left hax⟩
  · rintro ⟨x, hx0, i, i', hj, hH, hT⟩
    have hib := HOK_bound hH
    have hi'b := TOK_bound ha hT
    rw [thB, threshold_succ]
    split_ifs with h1 h2
    · trivial
    · omega
    · have hi'pos : i' ≠ 0 := by omega
      obtain ⟨hx1, hc⟩ := hT.resolve_left hi'pos
      have hc' : thB n (j - i) (a / (1 - x)) :=
        hmono _ _ _ (div_pos ha (by linarith)) hc (by omega)
      have hH' : a ≤ x ∨ below (a - x) (threshold n i) := by
        rcases hH with ⟨h, _⟩ | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr h
      have hb : below a (combine (threshold n i) (threshold n (j - i))) :=
        (comb_iff ha (threshold_nonneg _ _) (threshold_nonneg _ _)).2 ⟨x, hx0, hx1, hH', hc'⟩
      apply below_mono _ hb
      apply (foldl_max_ge _ _).2
      rw [List.mem_map]
      refine ⟨i - (j - 2^n), List.mem_range.2 (by omega), ?_⟩
      have : j - 2^n + (i - (j - 2^n)) = i := by omega
      rw [this]

lemma thB_mono : ∀ n j j' (b : ℝ), 0 < b → thB n j b → j' ≤ j → thB n j' b
  | 0, j, j', b, hb, h, hj => by
      have : j = 0 := by
        by_contra hne
        rw [thB, threshold_zero, if_neg hne] at h
        exact not_below_zero hb h
      have : j' = 0 := by omega
      subst this; exact thB_zero 0 b
  | n+1, j, j', b, hb, h, hj => by
      have hm := thB_mono n
      rw [key hm hb] at h ⊢
      obtain ⟨x, hx, i, i', hji, hH, hT⟩ := h
      exact ⟨x, hx, i, i', le_trans hj hji, hH, hT⟩

noncomputable def cnt (s : ℝ → ℝ) : ℕ → ℝ → ℕ
  | 0, _ => 0
  | n + 1, a => (if a ≤ s a then 2^n else cnt s n (a - s a)) +
      (if 1 ≤ s a then 0 else cnt s n (a / (1 - s a)))

noncomputable def vis (s : ℝ → ℝ) : ℕ → ℝ → Finset ℝ
  | 0, _ => ∅
  | n + 1, a => insert a ((if a ≤ s a then ∅ else vis s n (a - s a)) ∪
      (if 1 ≤ s a then ∅ else vis s n (a / (1 - s a))))

lemma winBy_eq (s : ℝ → ℝ) : ∀ n a, winBy s n a = (cnt s n a : ℝ) / 2^n
  | 0, a => by simp [winBy, cnt]
  | n+1, a => by
      simp only [winBy, cnt]
      rw [winBy_eq s n (a - s a), winBy_eq s n (a / (1 - s a))]
      split_ifs <;> push_cast <;> field_simp <;> ring

lemma cnt_le (s : ℝ → ℝ) : ∀ n a, cnt s n a ≤ 2^n
  | 0, a => by simp [cnt]
  | n+1, a => by
      simp only [cnt]
      have h1 := cnt_le s n (a - s a)
      have h2 := cnt_le s n (a / (1 - s a))
      rw [pow_succ]
      split_ifs <;> omega

lemma thB_cnt {s : ℝ → ℝ} (hs : Admissible s) : ∀ n a, 0 < a → thB n (cnt s n a) a
  | 0, a, _ => by simp only [cnt]; exact thB_zero 0 a
  | n+1, a, ha => by
      rw [key (thB_mono n) ha]
      refine ⟨s a, hs a ha, (if a ≤ s a then 2^n else cnt s n (a - s a)),
        (if 1 ≤ s a then 0 else cnt s n (a / (1 - s a))), by simp only [cnt]; exact le_rfl, ?_, ?_⟩
      · by_cases h : a ≤ s a
        · left; exact ⟨h, by simp [h]⟩
        · right
          refine ⟨not_le.mp h, ?_⟩
          simp only [h, if_false]
          exact thB_cnt hs n _ (by linarith [not_le.mp h])
      · by_cases h : 1 ≤ s a
        · left; simp [h]
        · right
          refine ⟨not_le.mp h, ?_⟩
          simp only [h, if_false]
          exact thB_cnt hs n _ (div_pos ha (by linarith [not_le.mp h]))

lemma loc (s s' : ℝ → ℝ) : ∀ n a, (∀ y ∈ vis s n a, s' y = s y) →
    cnt s' n a = cnt s n a ∧ vis s' n a = vis s n a
  | 0, a, _ => by simp [cnt, vis]
  | n+1, a, h => by
      have ha : s' a = s a := h a (by simp [vis])
      have h1 : ¬ a ≤ s a → cnt s' n (a - s a) = cnt s n (a - s a) ∧
          vis s' n (a - s a) = vis s n (a - s a) := by
        intro hc
        apply loc s s' n
        intro y hy
        apply h
        simp [vis, hc, hy]
      have h2 : ¬ 1 ≤ s a → cnt s' n (a / (1 - s a)) = cnt s n (a / (1 - s a)) ∧
          vis s' n (a / (1 - s a)) = vis s n (a / (1 - s a)) := by
        intro hc
        apply loc s s' n
        intro y hy
        apply h
        simp [vis, hc, hy]
      simp only [cnt, vis, ha]
      by_cases c1 : a ≤ s a <;> by_cases c2 : 1 ≤ s a
      · simp [c1, c2]
      · obtain ⟨e1, e2⟩ := h2 c2; simp [c1, c2, e1, e2]
      · obtain ⟨e1, e2⟩ := h1 c1; simp [c1, c2, e1, e2]
      · obtain ⟨e1, e2⟩ := h1 c1; obtain ⟨e3, e4⟩ := h2 c2; simp [c1, c2, e1, e2, e3, e4]

lemma HOK_up {n i : ℕ} {a x y : ℝ} (hxy : x ≤ y) (h : HOK n i a x) : HOK n i a y := by
  have hb := HOK_bound h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨le_trans h1 hxy, h2⟩
  · by_cases hay : a ≤ y
    · exact Or.inl ⟨hay, hb⟩
    · exact Or.inr ⟨not_le.mp hay, below_anti (by linarith) h2⟩

lemma TOK_open {n i : ℕ} {a x : ℝ} (ha : 0 < a) (h : TOK n i a x) :
    ∃ δ > 0, ∀ y, x ≤ y → y < x + δ → TOK n i a y := by
  rcases h with h | ⟨hx1, hb⟩
  · exact ⟨1, one_pos, fun y _ _ => Or.inl h⟩
  · unfold thB at hb
    generalize hw : threshold n i = w at hb
    induction w using WithTop.recTopCoe with
    | top =>
      refine ⟨1 - x, by linarith, fun y _ hy => Or.inr ⟨by linarith, ?_⟩⟩
      unfold thB; rw [hw]; trivial
    | coe t =>
      rw [below_coe, div_lt_iff₀ (by linarith)] at hb
      have ht0 : (0:ℝ) < t := by nlinarith
      have hat : a / t < 1 - x := by rw [div_lt_iff₀ ht0]; linarith
      have hat0 : 0 < a / t := div_pos ha ht0
      refine ⟨1 - a / t - x, by linarith, fun y hxy hy => Or.inr ⟨by linarith, ?_⟩⟩
      unfold thB; rw [hw, below_coe, div_lt_iff₀ (by linarith)]
      have : a / t < 1 - y := by linarith
      rw [div_lt_iff₀ ht0] at this
      linarith

lemma perturb {n i i' : ℕ} {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (hH : HOK n i a x)
    (hT : TOK n i' a x) (F : Finset ℝ) :
    ∃ y, 0 < y ∧ HOK n i a y ∧ TOK n i' a y ∧ (y < a → a - y ∉ F) ∧
      (y < 1 → a / (1 - y) ∉ F) := by
  obtain ⟨δ, hδ, hδT⟩ := TOK_open ha hT
  obtain ⟨y, hy, hyb⟩ := (Set.Ioo_infinite (show x < x + δ by linarith)).exists_notMem_finset
    (F.image (fun f => a - f) ∪ F.image (fun f => 1 - a / f))
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨y, by linarith, HOK_up hy1.le hH, hδT y hy1.le hy2, ?_, ?_⟩
  · intro _ hmem
    apply hyb
    simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl ⟨a - y, hmem, by ring⟩
  · intro hy1' hmem
    apply hyb
    simp only [Finset.mem_union, Finset.mem_image]
    refine Or.inr ⟨a / (1 - y), hmem, ?_⟩
    have h1 : (1 - y) ≠ 0 := by linarith
    have h2 : a ≠ 0 := ha.ne'
    field_simp
    ring

lemma construct : ∀ n j (a : ℝ), 0 < a → thB n j a → ∀ F : Finset ℝ, a ∉ F →
    ∃ s : ℝ → ℝ, (∀ y, 0 < s y) ∧ j ≤ cnt s n a ∧ Disjoint (vis s n a) F
  | 0, j, a, ha, h, F, _ => by
      refine ⟨fun _ => 1, fun _ => one_pos, ?_, by simp [vis]⟩
      have := thB_bound ha h
      have : j = 0 := by
        by_contra hne
        rw [thB, threshold_zero, if_neg hne] at h
        exact not_below_zero ha h
      simp [this]
  | n+1, j, a, ha, h, F, haF => by
      rw [key (thB_mono n) ha] at h
      obtain ⟨x0, hx0, i, i', hj, hH0, hT0⟩ := h
      obtain ⟨x, hx, hH, hT, hbF, hcF⟩ := perturb ha hx0 hH0 hT0 F
      obtain ⟨s1, W1, hs1, hW1, hW1v⟩ : ∃ s1 : ℝ → ℝ, ∃ W1 : Finset ℝ, (∀ y, 0 < s1 y) ∧
          Disjoint W1 (insert a (insert (a / (1 - x)) F)) ∧
          (x < a → W1 = vis s1 n (a - x) ∧ i ≤ cnt s1 n (a - x)) := by
        by_cases hxa : x < a
        · have hbB : thB n i (a - x) := by
            rcases hH with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1 (not_le.mpr hxa)
            · exact h2
          have hbpos : 0 < a - x := by linarith
          have hbc : a - x ≠ a / (1 - x) := by
            by_cases hx1 : x < 1
            · have : a < a / (1 - x) := by
                rw [lt_div_iff₀ (by linarith)]; nlinarith
              intro e; linarith
            · have : a / (1 - x) ≤ 0 := div_nonpos_of_nonneg_of_nonpos ha.le (by linarith)
              intro e; linarith
          have hbF' : a - x ∉ insert a (insert (a / (1 - x)) F) := by
            simp only [Finset.mem_insert, not_or]
            exact ⟨by intro e; linarith, hbc, hbF hxa⟩
          obtain ⟨s1, hs1, hi, hd⟩ := construct n i (a - x) hbpos hbB _ hbF'
          exact ⟨s1, vis s1 n (a - x), hs1, hd, fun _ => ⟨rfl, hi⟩⟩
        · exact ⟨fun _ => 1, ∅, fun _ => one_pos, Finset.disjoint_empty_left _,
            fun h => absurd h hxa⟩
      obtain ⟨s2, W2, hs2, hW2, hW2v⟩ : ∃ s2 : ℝ → ℝ, ∃ W2 : Finset ℝ, (∀ y, 0 < s2 y) ∧
          Disjoint W2 (insert a (W1 ∪ F)) ∧
          (x < 1 → W2 = vis s2 n (a / (1 - x)) ∧ i' ≤ cnt s2 n (a / (1 - x))) := by
        by_cases hx1 : x < 1
        · have hcpos : 0 < a / (1 - x) := div_pos ha (by linarith)
          have hcB : thB n i' (a / (1 - x)) := by
            rcases hT with h1 | ⟨_, h2⟩
            · rw [h1]; exact thB_zero n _
            · exact h2
          have hac : a < a / (1 - x) := by
            rw [lt_div_iff₀ (by linarith)]; nlinarith
          have hcF' : a / (1 - x) ∉ insert a (W1 ∪ F) := by
            simp only [Finset.mem_insert, Finset.mem_union, not_or]
            refine ⟨by intro e; linarith, fun hm => ?_, hcF hx1⟩
            exact Finset.disjoint_left.1 hW1 hm (by simp)
          obtain ⟨s2, hs2, hi', hd⟩ := construct n i' (a / (1 - x)) hcpos hcB _ hcF'
          exact ⟨s2, vis s2 n (a / (1 - x)), hs2, hd, fun _ => ⟨rfl, hi'⟩⟩
        · exact ⟨fun _ => 1, ∅, fun _ => one_pos, Finset.disjoint_empty_left _,
            fun h => absurd h hx1⟩
      let s : ℝ → ℝ := fun y => if y = a then x else if y ∈ W1 then s1 y else s2 y
      have hsa : s a = x := by simp [s]
      have hpos : ∀ y, 0 < s y := by
        intro y
        simp only [s]
        split_ifs
        · exact hx
        · exact hs1 y
        · exact hs2 y
      have hL1 : x < a → cnt s n (a - x) = cnt s1 n (a - x) ∧ vis s n (a - x) = W1 := by
        intro hxa
        obtain ⟨e, _⟩ := hW1v hxa
        have := loc s1 s n (a - x) (by
          intro y hy
          rw [← e] at hy
          have hya : y ≠ a := fun h => Finset.disjoint_left.1 hW1 hy (by simp [h])
          simp [s, hya, hy])
        exact ⟨this.1, this.2.trans e.symm⟩
      have hL2 : x < 1 → cnt s n (a / (1 - x)) = cnt s2 n (a / (1 - x)) ∧
          vis s n (a / (1 - x)) = W2 := by
        intro hx1
        obtain ⟨e, _⟩ := hW2v hx1
        have := loc s2 s n (a / (1 - x)) (by
          intro y hy
          rw [← e] at hy
          have hya : y ≠ a := fun h => Finset.disjoint_left.1 hW2 hy (by simp [h])
          have hyW : y ∉ W1 := fun h => Finset.disjoint_left.1 hW2 hy (by simp [h])
          simp [s, hya, hyW])
        exact ⟨this.1, this.2.trans e.symm⟩
      refine ⟨s, hpos, ?_, ?_⟩
      · have hh : i ≤ (if a ≤ x then 2^n else cnt s n (a - x)) := by
          split_ifs with hxa
          · exact HOK_bound hH
          · rw [(hL1 (not_le.mp hxa)).1]; exact (hW1v (not_le.mp hxa)).2
        have ht : i' ≤ (if 1 ≤ x then 0 else cnt s n (a / (1 - x))) := by
          split_ifs with hx1
          · rcases hT with h | ⟨h, _⟩
            · omega
            · exact absurd h (not_lt.mpr hx1)
          · rw [(hL2 (not_le.mp hx1)).1]; exact (hW2v (not_le.mp hx1)).2
        simp only [cnt, hsa]
        omega
      · simp only [vis, hsa]
        rw [Finset.disjoint_insert_left]
        refine ⟨haF, Finset.disjoint_union_left.2 ⟨?_, ?_⟩⟩
        · split_ifs with hxa
          · exact Finset.disjoint_empty_left _
          · rw [(hL1 (not_le.mp hxa)).2]
            exact hW1.mono_right (fun y hy => by simp [hy])
        · split_ifs with hx1
          · exact Finset.disjoint_empty_left _
          · rw [(hL2 (not_le.mp hx1)).2]
            exact hW2.mono_right (fun y hy => by simp [hy])

lemma card_thB {n : ℕ} {a : ℝ} (ha : 0 < a) (S : Finset ℕ) (hS : ∀ i ∈ S, thB n (i+1) a) :
    thB n S.card a := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty]; exact thB_zero n a
  · have hM := hS _ (S.max'_mem h)
    apply thB_mono n _ _ a ha hM
    have : S ⊆ Finset.range (S.max' h + 1) := by
      intro i hi
      rw [Finset.mem_range]
      have := S.le_max' i hi
      omega
    have := Finset.card_le_card this
    rw [Finset.card_range] at this
    exact this

lemma tv_attained {n : ℕ} {a : ℝ} (ha : 0 < a) :
    ∃ c, thB n c a ∧ tableValue n a = c / 2^n := by
  classical
  unfold tableValue
  exact ⟨_, card_thB ha _ (fun i hi => (Finset.mem_filter.1 hi).2), rfl⟩

lemma tv_ge {n c : ℕ} {a : ℝ} (ha : 0 < a) (hc : thB n c a) :
    (c : ℝ) / 2^n ≤ tableValue n a := by
  classical
  unfold tableValue
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hcb := thB_bound ha hc
  norm_cast
  calc c = (Finset.range c).card := (Finset.card_range c).symm
    _ ≤ _ := Finset.card_le_card ?_
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, thB_mono n c (i+1) a ha hc (by omega)⟩

theorem main_aux : ∀ a : ℝ, 0 < a →
    gameValue a = sSup (Set.range fun n => tableValue n a) := by
  intro a ha
  have tv_le_one : ∀ n, tableValue n a ≤ 1 := by
    intro n
    obtain ⟨c, hc, he⟩ := tv_attained (n := n) ha
    rw [he, div_le_one (by positivity)]
    exact_mod_cast thB_bound ha hc
  have hbdd : BddAbove (Set.range fun n => tableValue n a) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact tv_le_one n⟩
  have wb_le_one : ∀ s n, winBy s n a ≤ 1 := by
    intro s n
    rw [winBy_eq, div_le_one (by positivity)]
    exact_mod_cast cnt_le s n a
  have wbdd : ∀ s, BddAbove (Set.range fun n => winBy s n a) :=
    fun s => ⟨1, by rintro _ ⟨n, rfl⟩; exact wb_le_one s n⟩
  have pv_le_one : ∀ s, policyValue s a ≤ 1 := fun s =>
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact wb_le_one s n)
  have gbdd : BddAbove {p | ∃ s, Admissible s ∧ p = policyValue s a} :=
    ⟨1, by rintro _ ⟨s, _, rfl⟩; exact pv_le_one s⟩
  apply le_antisymm
  · unfold gameValue
    have hne : {p | ∃ s, Admissible s ∧ p = policyValue s a}.Nonempty :=
      ⟨policyValue (fun _ => 1) a, fun _ => 1, fun _ _ => one_pos, rfl⟩
    apply csSup_le hne
    rintro _ ⟨s, hs, rfl⟩
    unfold policyValue
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n, rfl⟩
    show winBy s n a ≤ _
    rw [winBy_eq]
    exact (tv_ge ha (thB_cnt hs n a ha)).trans (le_csSup hbdd ⟨n, rfl⟩)
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n, rfl⟩
    obtain ⟨c, hc, he⟩ := tv_attained (n := n) ha
    obtain ⟨s, hs, hcs, -⟩ := construct n c a ha hc ∅ (by simp)
    show tableValue n a ≤ gameValue a
    rw [he]
    calc (c:ℝ) / 2^n ≤ (cnt s n a : ℝ) / 2^n := by
          apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast hcs
      _ = winBy s n a := (winBy_eq s n a).symm
      _ ≤ policyValue s a := le_csSup (wbdd s) ⟨n, rfl⟩
      _ ≤ gameValue a := le_csSup gbdd ⟨s, fun y _ => hs y, rfl⟩

end OMA.S_mo_331250

theorem OMA.solution : type_of% @OMA.S_mo_331250.main := OMA.S_mo_331250.main_aux
