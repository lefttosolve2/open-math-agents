import OMAStatements.S_mo_369111
/- References:
J.K.T., Separating a certain planar region with an open set, MathOverflow, 2020, https://mathoverflow.net/questions/369111 (source of Question 1).
-/

-- Problem: mo-369111 (statement written in this run, statements/mo-369111.lean)
-- Credit: @julianibarz

namespace MO369111
open Set

abbrev Plane := ℝ × ℝ

def square : Set Plane := Icc 0 1 ×ˢ Icc 0 1

-- The four rectangles leave a horizontal slit at height 1 / 2.
def bottom : Set Plane := Ioo 0 1 ×ˢ Ico 0 (1 / 2)
def top : Set Plane := Ioo 0 1 ×ˢ Ioo (1 / 2) 1
def left : Set Plane := Ioo 0 (1 / 3) ×ˢ Ico 0 1
def right : Set Plane := Ioo (2 / 3) 1 ×ˢ Ico 0 1

def route : Set Plane := (top ∪ left) ∪ right
def region : Set Plane := route ∪ bottom

def lowerBarrier : Set Plane := Ioo (1 / 3) (2 / 3) ×ˢ Ico 0 (1 / 2)
def upperBarrier : Set Plane := Ioo (1 / 3) (2 / 3) ×ˢ Ioo (1 / 2) 1
def barrier : Set Plane := lowerBarrier ∪ upperBarrier

theorem a_left : ((1 / 4, 0) : Plane) ∈ left := by
  norm_num [left, mem_prod, mem_Ioo, mem_Ico]

theorem b_right : ((3 / 4, 0) : Plane) ∈ right := by
  norm_num [right, mem_prod, mem_Ioo, mem_Ico]

theorem m_lower : ((1 / 2, 0) : Plane) ∈ lowerBarrier := by
  norm_num [lowerBarrier, mem_prod, mem_Ioo, mem_Ico]

theorem lower_subset : lowerBarrier ⊆ bottom := by
  intro p hp
  rcases hp with ⟨⟨h₁, h₂⟩, hy⟩
  exact ⟨⟨by linarith, by linarith⟩, hy⟩

theorem upper_subset : upperBarrier ⊆ top := by
  intro p hp
  rcases hp with ⟨⟨h₁, h₂⟩, hy⟩
  exact ⟨⟨by linarith, by linarith⟩, hy⟩

theorem barrier_subset : barrier ⊆ region := by
  rintro p (hp | hp)
  · exact Or.inr (lower_subset hp)
  · exact Or.inl (Or.inl (Or.inl (upper_subset hp)))

theorem route_connected : IsConnected route := by
  have ht : IsConnected top :=
    (isConnected_Ioo (by norm_num)).prod (isConnected_Ioo (by norm_num))
  have hl : IsConnected left :=
    (isConnected_Ioo (by norm_num)).prod (isConnected_Ico (by norm_num))
  have hr : IsConnected right :=
    (isConnected_Ioo (by norm_num)).prod (isConnected_Ico (by norm_num))
  have h₁ : (top ∩ left).Nonempty := by
    refine ⟨(1 / 4, 3 / 4), ?_⟩
    norm_num [top, left, mem_inter_iff, mem_prod, mem_Ioo, mem_Ico]
  have h₂ : ((top ∪ left) ∩ right).Nonempty := by
    refine ⟨(3 / 4, 3 / 4), Or.inl ?_, ?_⟩
    · norm_num [top, mem_prod, mem_Ioo]
    · norm_num [right, mem_prod, mem_Ioo, mem_Ico]
  exact IsConnected.union h₂ (IsConnected.union h₁ ht hl) hr

theorem region_connected : IsConnected region := by
  have hb : IsConnected bottom :=
    (isConnected_Ioo (by norm_num)).prod (isConnected_Ico (by norm_num))
  have h : (route ∩ bottom).Nonempty := by
    refine ⟨(1 / 4, 0), Or.inl (Or.inr a_left), ?_⟩
    norm_num [bottom, mem_prod, mem_Ioo, mem_Ico]
  exact IsConnected.union h route_connected hb

theorem midline_covered {p : Plane} (hp : p ∈ region) (hx : p.1 = 1 / 2) :
    p ∈ barrier := by
  rcases hp with (((ht | hl) | hr) | hb)
  · exact Or.inr ⟨⟨by rw [hx]; norm_num, by rw [hx]; norm_num⟩, ht.2⟩
  · have h := hl.1.2
    linarith
  · have h := hr.1.1
    linarith
  · exact Or.inl ⟨⟨by rw [hx]; norm_num, by rw [hx]; norm_num⟩, hb.2⟩

theorem barrier_separates :
    ((3 / 4, 0) : Plane) ∉ connectedComponentIn (region \ barrier) (1 / 4, 0) := by
  intro hb
  have ha : ((1 / 4, 0) : Plane) ∈ region \ barrier := by
    refine ⟨Or.inl (Or.inl (Or.inr a_left)), ?_⟩
    norm_num [barrier, lowerBarrier, upperBarrier, mem_union, mem_prod, mem_Ioo, mem_Ico]
  obtain ⟨p, hp, hx⟩ := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn ha) hb continuous_fst.continuousOn
    (show (1 / 2 : ℝ) ∈ Icc (1 / 4) (3 / 4) by norm_num)
  have h := connectedComponentIn_subset _ _ hp
  exact h.2 (midline_covered h.1 hx)

theorem bottom_component_subset :
    connectedComponentIn barrier (1 / 2, 0) ⊆ lowerBarrier := by
  intro p hp
  rcases connectedComponentIn_subset _ _ hp with hl | hu
  · exact hl
  · have hm := mem_connectedComponentIn (show ((1 / 2, 0) : Plane) ∈ barrier from Or.inl m_lower)
    obtain ⟨q, hq, hy⟩ := isPreconnected_connectedComponentIn.intermediate_value
      hm hp continuous_snd.continuousOn
      (show (1 / 2 : ℝ) ∈ Icc 0 p.2 from ⟨by norm_num, hu.2.1.le⟩)
    rcases connectedComponentIn_subset _ _ hq with hlow | hupp
    · exact (lt_irrefl _ (hy ▸ hlow.2.2)).elim
    · exact (lt_irrefl _ (hy ▸ hupp.2.1)).elim

theorem route_avoids_lower : route ⊆ region \ lowerBarrier := by
  intro p hp
  refine ⟨Or.inl hp, ?_⟩
  intro hl
  rcases hp with (ht | hleft) | hright
  · have h₁ := ht.2.1
    have h₂ := hl.2.2
    linarith
  · have h₁ := hleft.1.2
    have h₂ := hl.1.1
    linarith
  · have h₁ := hright.1.1
    have h₂ := hl.1.2
    linarith

theorem component_does_not_separate :
    ((3 / 4, 0) : Plane) ∈ connectedComponentIn
      (region \ connectedComponentIn barrier (1 / 2, 0)) (1 / 4, 0) := by
  have hs : route ⊆ region \ connectedComponentIn barrier (1 / 2, 0) := by
    intro p hp
    have h := route_avoids_lower hp
    exact ⟨h.1, fun hcomp => h.2 (bottom_component_subset hcomp)⟩
  exact route_connected.isPreconnected.subset_connectedComponentIn
    (Or.inl (Or.inr a_left)) hs (Or.inr b_right)

def OpenInSquare (S : Set Plane) : Prop :=
  ∃ O : Set Plane, IsOpen O ∧ S = square ∩ O

theorem OpenInSquare.union {S T : Set Plane} (hS : OpenInSquare S) (hT : OpenInSquare T) :
    OpenInSquare (S ∪ T) := by
  obtain ⟨O, hO, rfl⟩ := hS
  obtain ⟨W, hW, rfl⟩ := hT
  exact ⟨O ∪ W, hO.union hW, (inter_union_distrib_left _ _ _).symm⟩

theorem openInSquare_Ico {l r t : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (ht : t ≤ 1) :
    OpenInSquare (Ioo l r ×ˢ Ico 0 t) := by
  refine ⟨Ioo l r ×ˢ Iio t, isOpen_Ioo.prod isOpen_Iio, ?_⟩
  ext p
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨⟨⟨hl.trans hx.1.le, hx.2.le.trans hr⟩, ⟨hy.1, hy.2.le.trans ht⟩⟩, hx, hy.2⟩
  · rintro ⟨hq, hx, hy⟩
    exact ⟨hx, hq.2.1, hy⟩

theorem openInSquare_Ioo {l r s t : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1)
    (hs : 0 ≤ s) (ht : t ≤ 1) :
    OpenInSquare (Ioo l r ×ˢ Ioo s t) := by
  refine ⟨_, isOpen_Ioo.prod isOpen_Ioo, (inter_eq_right.mpr ?_).symm⟩
  rintro p ⟨hx, hy⟩
  exact ⟨⟨hl.trans hx.1.le, hx.2.le.trans hr⟩, ⟨hs.trans hy.1.le, hy.2.le.trans ht⟩⟩

theorem region_open : OpenInSquare region := by
  have ht : OpenInSquare top := openInSquare_Ioo (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hl : OpenInSquare left := openInSquare_Ico (by norm_num) (by norm_num) (by norm_num)
  have hr : OpenInSquare right := openInSquare_Ico (by norm_num) (by norm_num) (by norm_num)
  have hb : OpenInSquare bottom := openInSquare_Ico (by norm_num) (by norm_num) (by norm_num)
  exact ((ht.union hl).union hr).union hb

theorem barrier_open : OpenInSquare barrier := by
  have hl : OpenInSquare lowerBarrier :=
    openInSquare_Ico (by norm_num) (by norm_num) (by norm_num)
  have hu : OpenInSquare upperBarrier :=
    openInSquare_Ioo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact hl.union hu

theorem frontier_iff {p : Plane} (hx : p.1 ∈ Ioo 0 1) (hy : p.2 ∈ Ico 0 1) :
    p ∈ frontier square ↔ p.2 = 0 := by
  have hc : IsClosed square := isClosed_Icc.prod isClosed_Icc
  have hi : interior square = Ioo 0 1 ×ˢ Ioo 0 1 := by
    simp only [square, interior_prod_eq, interior_Icc]
  have hp : p ∈ square := ⟨⟨hx.1.le, hx.2.le⟩, ⟨hy.1, hy.2.le⟩⟩
  rw [frontier, hc.closure_eq, hi]
  change (p ∈ square ∧ ¬ (p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1)) ↔ _
  constructor
  · intro h
    have hn : ¬ 0 < p.2 := fun hpos => h.2 ⟨hx, hpos, hy.2⟩
    exact le_antisymm (le_of_not_gt hn) hy.1
  · intro hz
    exact ⟨hp, fun h => (lt_irrefl _ (hz ▸ h.2.1))⟩

theorem region_in_base : region ⊆ Ioo 0 1 ×ˢ Ico 0 1 := by
  rintro p (((ht | hl) | hr) | hb)
  · refine ⟨ht.1, ?_, ht.2.2⟩
    have hy := ht.2.1
    linarith
  · refine ⟨⟨hl.1.1, ?_⟩, hl.2⟩
    have hx := hl.1.2
    linarith
  · refine ⟨⟨?_, hr.1.2⟩, hr.2⟩
    have hx := hr.1.1
    linarith
  · refine ⟨hb.1, hb.2.1, ?_⟩
    have hy := hb.2.2
    linarith

theorem region_boundary :
    region ∩ frontier square = Ioo 0 1 ×ˢ ({0} : Set ℝ) := by
  ext p
  constructor
  · rintro ⟨hp, hf⟩
    have h := region_in_base hp
    exact ⟨h.1, (frontier_iff h.1 h.2).mp hf⟩
  · rintro ⟨hx, hz⟩
    have hy : p.2 ∈ Ico (0 : ℝ) (1 / 2) := by
      rw [show p.2 = 0 from hz]
      norm_num [mem_Ico]
    have hp : p ∈ region := Or.inr ⟨hx, hy⟩
    exact ⟨hp, (frontier_iff hx (region_in_base hp).2).mpr hz⟩

theorem barrier_boundary :
    barrier ∩ frontier square = Ioo (1 / 3) (2 / 3) ×ˢ ({0} : Set ℝ) := by
  ext p
  constructor
  · rintro ⟨hp, hf⟩
    have h := region_in_base (barrier_subset hp)
    have hx : p.1 ∈ Ioo (1 / 3 : ℝ) (2 / 3) := hp.elim (·.1) (·.1)
    exact ⟨hx, (frontier_iff h.1 h.2).mp hf⟩
  · rintro ⟨hx, hz⟩
    have hy : p.2 ∈ Ico (0 : ℝ) (1 / 2) := by
      rw [show p.2 = 0 from hz]
      norm_num [mem_Ico]
    have hp : p ∈ barrier := Or.inl ⟨hx, hy⟩
    have h := region_in_base (barrier_subset hp)
    exact ⟨hp, (frontier_iff h.1 h.2).mpr hz⟩

end MO369111

theorem OMA.solution : type_of% @OMA.S_mo_369111.main := by
  dsimp only
  intro h
  exact h MO369111.region MO369111.barrier MO369111.region_open
    MO369111.region_connected MO369111.region_boundary MO369111.barrier_subset
    MO369111.barrier_open MO369111.barrier_boundary MO369111.barrier_separates
    MO369111.component_does_not_separate
