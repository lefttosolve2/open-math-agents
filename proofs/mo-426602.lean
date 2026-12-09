import OMAStatements.S_mo_426602

open OMA.S_mo_426602
open scoped ENNReal
open Set Function

namespace OMA.P_mo_426602

/-! ## Part 1: the unit of a topological monoid on [0,∞] is an endpoint -/

lemma cont_left (m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞)
    (hc : Continuous (fun p : ℝ≥0∞ × ℝ≥0∞ => m p.1 p.2)) (a : ℝ≥0∞) :
    Continuous (m a) :=
  hc.comp (Continuous.prodMk continuous_const continuous_id)

lemma inj_left (m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (u : ℝ≥0∞)
    (hassoc : ∀ a b c, m (m a b) c = m a (m b c))
    (hl : ∀ a, m u a = a) (a b : ℝ≥0∞) (hba : m b a = u) :
    Injective (m a) := by
  intro x y hxy
  have h := congrArg (m b) hxy
  rwa [← hassoc, ← hassoc, hba, hl, hl] at h

lemma left_endpoints (m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (u : ℝ≥0∞)
    (hc : Continuous (fun p : ℝ≥0∞ × ℝ≥0∞ => m p.1 p.2))
    (hassoc : ∀ a b c, m (m a b) c = m a (m b c))
    (hl : ∀ a, m u a = a) (a b : ℝ≥0∞) (hab : m a b = u) (hba : m b a = u) :
    (m a 0 = 0 ∧ m a ∞ = ∞) ∨ (m a 0 = ∞ ∧ m a ∞ = 0) := by
  have hinj := inj_left m u hassoc hl a b hba
  have hsurj : ∀ y, m a (m b y) = y := by
    intro y
    rw [← hassoc, hab, hl]
  rcases (cont_left m hc a).strictMono_of_inj_boundedOrder' hinj with hmono | hanti
  · left
    constructor
    · have h1 := hmono.monotone (zero_le : (0 : ℝ≥0∞) ≤ m b 0)
      rw [hsurj] at h1
      exact nonpos_iff_eq_zero.mp h1
    · have h1 := hmono.monotone (le_top : m b ∞ ≤ ∞)
      rw [hsurj] at h1
      exact top_le_iff.mp h1
  · right
    constructor
    · have h1 := hanti.antitone (zero_le : (0 : ℝ≥0∞) ≤ m b ∞)
      rw [hsurj] at h1
      exact top_le_iff.mp h1
    · have h1 := hanti.antitone (le_top : m b 0 ≤ ∞)
      rw [hsurj] at h1
      exact nonpos_iff_eq_zero.mp h1

lemma exists_inv_of_between (m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞)
    (hc : Continuous (fun p : ℝ≥0∞ × ℝ≥0∞ => m p.1 p.2)) (a u : ℝ≥0∞)
    (h : (m a 0 < u ∧ u < m a ∞) ∨ (m a ∞ < u ∧ u < m a 0)) : ∃ b, m a b = u := by
  have hcont := cont_left m hc a
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact intermediate_value_univ 0 ∞ hcont ⟨h1.le, h2.le⟩
  · exact intermediate_value_univ ∞ 0 hcont ⟨h1.le, h2.le⟩

theorem part1 (m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (u : ℝ≥0∞)
    (hc : Continuous (fun p : ℝ≥0∞ × ℝ≥0∞ => m p.1 p.2))
    (hassoc : ∀ a b c, m (m a b) c = m a (m b c))
    (hl : ∀ a, m u a = a) (hr : ∀ a, m a u = a) : u = 0 ∨ u = ∞ := by
  by_contra hne
  push Not at hne
  obtain ⟨hu0, hutop⟩ := hne
  have hpos : 0 < u := pos_iff_ne_zero.mpr hu0
  have hlt : u < ∞ := lt_top_iff_ne_top.mpr hutop
  -- the opposite operation
  have hc' : Continuous (fun p : ℝ≥0∞ × ℝ≥0∞ => (fun x y => m y x) p.1 p.2) :=
    hc.comp (continuous_snd.prodMk continuous_fst)
  have hassoc' : ∀ a b c, (fun x y => m y x) ((fun x y => m y x) a b) c =
      (fun x y => m y x) a ((fun x y => m y x) b c) := fun a b c => (hassoc c b a).symm
  have hl' : ∀ a, (fun x y => m y x) u a = a := hr
  let U : Set ℝ≥0∞ := {a | ∃ b, m a b = u ∧ m b a = u}
  have between : ∀ a ∈ U,
      ((m a 0 < u ∧ u < m a ∞) ∨ (m a ∞ < u ∧ u < m a 0)) ∧
      ((m 0 a < u ∧ u < m ∞ a) ∨ (m ∞ a < u ∧ u < m 0 a)) := by
    rintro a ⟨b, hab, hba⟩
    constructor
    · rcases left_endpoints m u hc hassoc hl a b hab hba with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left
        rw [h0, h1]
        exact ⟨hpos, hlt⟩
      · right
        rw [h0, h1]
        exact ⟨hpos, hlt⟩
    · rcases left_endpoints (fun x y => m y x) u hc' hassoc' hl' a b hba hab with
        ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left
        rw [h0, h1]
        exact ⟨hpos, hlt⟩
      · right
        rw [h0, h1]
        exact ⟨hpos, hlt⟩
  have hopen : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    intro a ha
    have f1 : Continuous fun x => m x 0 := hc.comp (continuous_id.prodMk continuous_const)
    have f2 : Continuous fun x => m x ∞ := hc.comp (continuous_id.prodMk continuous_const)
    have f3 : Continuous fun x => m 0 x := cont_left m hc 0
    have f4 : Continuous fun x => m ∞ x := cont_left m hc ∞
    refine ⟨{x | ((m x 0 < u ∧ u < m x ∞) ∨ (m x ∞ < u ∧ u < m x 0)) ∧
      ((m 0 x < u ∧ u < m ∞ x) ∨ (m ∞ x < u ∧ u < m 0 x))}, ?_, ?_, between a ha⟩
    · rintro x ⟨h1, h2⟩
      obtain ⟨b, hb⟩ := exists_inv_of_between m hc x u h1
      obtain ⟨c, hcx⟩ := exists_inv_of_between (fun x y => m y x) hc' x u h2
      have hcb : c = b := by
        calc c = m c u := (hr c).symm
          _ = m c (m x b) := by rw [hb]
          _ = m (m c x) b := (hassoc c x b).symm
          _ = m u b := by rw [hcx]
          _ = b := hl b
      refine ⟨b, hb, ?_⟩
      rw [← hcb]
      exact hcx
    · exact (((isOpen_lt f1 continuous_const).inter (isOpen_lt continuous_const f2)).union
        ((isOpen_lt f2 continuous_const).inter (isOpen_lt continuous_const f1))).inter
        (((isOpen_lt f3 continuous_const).inter (isOpen_lt continuous_const f4)).union
        ((isOpen_lt f4 continuous_const).inter (isOpen_lt continuous_const f3)))
  have hclosed : IsClosed U := by
    have hC : IsClosed {p : ℝ≥0∞ × ℝ≥0∞ | m p.1 p.2 = u ∧ m p.2 p.1 = u} :=
      (isClosed_eq hc continuous_const).inter (isClosed_eq hc' continuous_const)
    have himg := isClosedMap_fst_of_compactSpace (X := ℝ≥0∞) (Y := ℝ≥0∞) _ hC
    convert himg using 1
    ext a
    constructor
    · rintro ⟨b, h1, h2⟩
      exact ⟨(a, b), ⟨h1, h2⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨h1, h2⟩, rfl⟩
      exact ⟨y, h1, h2⟩
  have huU : u ∈ U := ⟨u, hl u, hl u⟩
  have hUuniv : U = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨u, huU⟩
  have h0 : (0 : ℝ≥0∞) ∈ U := by
    rw [hUuniv]
    exact mem_univ _
  obtain ⟨b, hab, hba⟩ := h0
  have hinj := inj_left m u hassoc hl 0 b hba
  rcases left_endpoints m u hc hassoc hl 0 b hab hba with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact hu0 (hinj (by rw [hr 0, h1]))
  · exact hutop (hinj (by rw [hr 0, h2]))

/-! ## Part 2: a structure with unit 0 in which ∞ is invertible -/

noncomputable def op (x y : ℝ≥0∞) : ℝ≥0∞ := max (min x y⁻¹) (min y x⁻¹)

lemma inv_max' (a b : ℝ≥0∞) : (max a b)⁻¹ = min a⁻¹ b⁻¹ :=
  Antitone.map_max (fun _ _ h => ENNReal.inv_le_inv.2 h)

lemma inv_min' (a b : ℝ≥0∞) : (min a b)⁻¹ = max a⁻¹ b⁻¹ :=
  Antitone.map_min (fun _ _ h => ENNReal.inv_le_inv.2 h)

lemma op_ll {x y : ℝ≥0∞} (hx : x ≤ 1) (hy : y ≤ 1) : op x y = max x y := by
  unfold op
  rw [min_eq_left (hx.trans (ENNReal.one_le_inv.2 hy)),
    min_eq_left (hy.trans (ENNReal.one_le_inv.2 hx))]

lemma op_lg {x y : ℝ≥0∞} (hx : x ≤ 1) (hy : 1 ≤ y) : op x y = min y x⁻¹ := by
  unfold op
  apply max_eq_right
  exact (min_le_left _ _).trans (hx.trans (le_min hy (ENNReal.one_le_inv.2 hx)))

lemma op_gl {x y : ℝ≥0∞} (hx : 1 ≤ x) (hy : y ≤ 1) : op x y = min x y⁻¹ := by
  unfold op
  apply max_eq_left
  exact (min_le_left _ _).trans (hy.trans (le_min hx (ENNReal.one_le_inv.2 hy)))

lemma op_gg {x y : ℝ≥0∞} (hx : 1 ≤ x) (hy : 1 ≤ y) : op x y = max y⁻¹ x⁻¹ := by
  unfold op
  rw [min_eq_right ((ENNReal.inv_le_one.2 hy).trans hx),
    min_eq_right ((ENNReal.inv_le_one.2 hx).trans hy)]

lemma op_assoc (x y z : ℝ≥0∞) : op (op x y) z = op x (op y z) := by
  rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy <;>
    rcases le_total z 1 with hz | hz
  · rw [op_ll hx hy, op_ll (max_le hx hy) hz, op_ll hy hz, op_ll hx (max_le hy hz), max_assoc]
  · have h1 : 1 ≤ min z y⁻¹ := le_min hz (ENNReal.one_le_inv.2 hy)
    rw [op_ll hx hy, op_lg (max_le hx hy) hz, op_lg hy hz, op_lg hx h1, inv_max']
    simp only [min_comm, min_left_comm]
  · have h1 : 1 ≤ min y x⁻¹ := le_min hy (ENNReal.one_le_inv.2 hx)
    have h2 : 1 ≤ min y z⁻¹ := le_min hy (ENNReal.one_le_inv.2 hz)
    rw [op_lg hx hy, op_gl h1 hz, op_gl hy hz, op_lg hx h2]
    simp only [min_comm, min_left_comm]
  · have h1 : 1 ≤ min y x⁻¹ := le_min hy (ENNReal.one_le_inv.2 hx)
    have h2 : max z⁻¹ y⁻¹ ≤ 1 := max_le (ENNReal.inv_le_one.2 hz) (ENNReal.inv_le_one.2 hy)
    rw [op_lg hx hy, op_gg h1 hz, op_gg hy hz, op_ll hx h2, inv_min', inv_inv]
    simp only [max_comm, max_left_comm]
  · have h1 : 1 ≤ min x y⁻¹ := le_min hx (ENNReal.one_le_inv.2 hy)
    rw [op_gl hx hy, op_gl h1 hz, op_ll hy hz, op_gl hx (max_le hy hz), inv_max']
    simp only [min_comm, min_left_comm]
  · have h1 : 1 ≤ min x y⁻¹ := le_min hx (ENNReal.one_le_inv.2 hy)
    have h2 : 1 ≤ min z y⁻¹ := le_min hz (ENNReal.one_le_inv.2 hy)
    rw [op_gl hx hy, op_gg h1 hz, op_lg hy hz, op_gg hx h2, inv_min', inv_min', inv_inv]
    simp only [max_comm, max_left_comm]
  · have h1 : max y⁻¹ x⁻¹ ≤ 1 := max_le (ENNReal.inv_le_one.2 hy) (ENNReal.inv_le_one.2 hx)
    have h2 : 1 ≤ min y z⁻¹ := le_min hy (ENNReal.one_le_inv.2 hz)
    rw [op_gg hx hy, op_ll h1 hz, op_gl hy hz, op_gg hx h2, inv_min', inv_inv]
    simp only [max_comm, max_left_comm]
  · have h1 : max y⁻¹ x⁻¹ ≤ 1 := max_le (ENNReal.inv_le_one.2 hy) (ENNReal.inv_le_one.2 hx)
    have h2 : max z⁻¹ y⁻¹ ≤ 1 := max_le (ENNReal.inv_le_one.2 hz) (ENNReal.inv_le_one.2 hy)
    rw [op_gg hx hy, op_lg h1 hz, op_gg hy hz, op_gl hx h2, inv_max', inv_max']
    simp only [inv_inv, min_comm, min_left_comm]

lemma op_continuous : Continuous (fun p : ℝ≥0∞ × ℝ≥0∞ => op p.1 p.2) := by
  unfold op
  exact (continuous_fst.min continuous_snd.inv).max (continuous_snd.min continuous_fst.inv)

lemma op_comm (a b : ℝ≥0∞) : op a b = op b a := by
  unfold op
  exact max_comm _ _

lemma op_zero_left (a : ℝ≥0∞) : op 0 a = a := by
  simp [op]

lemma op_top_top : op ∞ ∞ = 0 := by
  simp [op]

lemma op_one_left (a : ℝ≥0∞) : op 1 a = 1 := by
  rcases le_total a 1 with h | h
  · rw [op_ll le_rfl h, max_eq_left h]
  · rw [op_lg le_rfl h, inv_one, min_eq_right h]

end OMA.P_mo_426602

open OMA.P_mo_426602 in
theorem OMA.solution : type_of% @OMA.S_mo_426602.main := by
  refine ⟨fun m u hc hassoc hl hr => part1 m u hc hassoc hl hr, ?_⟩
  exact ⟨op, op_continuous, op_assoc, op_comm, op_zero_left, op_top_top, op_one_left⟩
