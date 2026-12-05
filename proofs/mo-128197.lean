import OMAStatements.S_mo_128197
import Mathlib

namespace MO128197Aux

open OMA.S_mo_128197

theorem near_sq_le {l u z q : ℝ} (hl : l ≤ q) (hu : q ≤ u) :
    (near l u z) ^ 2 ≤ (q - z) ^ 2 := by
  have h0 : 0 ≤ near l u z := le_max_left _ _
  have h1 : near l u z ≤ |q - z| := by
    unfold near
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact le_trans (by linarith) (le_abs_self (q - z))
    · exact le_trans (by linarith) (neg_le_abs (q - z))
  calc (near l u z) ^ 2 ≤ |q - z| ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (q - z) ^ 2 := sq_abs _

theorem le_far_sq {l u z q : ℝ} (hl : l ≤ q) (hu : q ≤ u) :
    (q - z) ^ 2 ≤ (far l u z) ^ 2 := by
  have h1 : |q - z| ≤ far l u z := by
    unfold far
    rcases le_total 0 (q - z) with h | h
    · rw [abs_of_nonneg h]
      exact le_max_of_le_right (le_trans (by linarith) (le_abs_self _))
    · rw [abs_of_nonpos h]
      exact le_max_of_le_left (le_trans (by linarith) (neg_le_abs _))
  calc (q - z) ^ 2 = |q - z| ^ 2 := (sq_abs _).symm
    _ ≤ (far l u z) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2

theorem far_corner {l u : ℝ} (hlu : l ≤ u) (z : ℝ) :
    ∃ c, (l ≤ c ∧ c ≤ u) ∧ (z - c) ^ 2 = (far l u z) ^ 2 := by
  unfold far
  rcases le_total |l - z| |u - z| with h | h
  · exact ⟨u, ⟨hlu, le_rfl⟩, by rw [max_eq_right h, sq_abs]; ring⟩
  · exact ⟨l, ⟨le_rfl, hlu⟩, by rw [max_eq_left h, sq_abs]; ring⟩

theorem mem_area {b : Box} {q : Point} (hq : q ∈ b.area) :
    (b.lo.1 ≤ q.1 ∧ q.1 ≤ b.hi.1) ∧ (b.lo.2 ≤ q.2 ∧ q.2 ≤ b.hi.2) := by
  have h : b.lo ≤ q ∧ q ≤ b.hi := hq
  exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩

theorem inside_sub_free {r : ℝ} {locked : Finset Point} {b : Box} (hb : b.area ⊆ room r)
    (hin : inside r locked b) : b.area ⊆ free r locked := by
  intro q hq
  refine ⟨hb hq, fun z hz => le_trans (hin z hz) ?_⟩
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := mem_area hq
  exact add_le_add (near_sq_le h1 h2) (near_sq_le h3 h4)

theorem free_possible {r : ℝ} {locked : Finset Point} {b : Box} {x : Point} (hx : x ∈ b.area)
    (hf : ∀ z ∈ locked, (2 * r) ^ 2 ≤ sqDist x z) : possible r locked b := by
  intro z hz
  refine le_trans (hf z hz) ?_
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := mem_area hx
  exact add_le_add (le_far_sq h1 h2) (le_far_sq h3 h4)

theorem sqDist_le_farSq {b : Box} {p q : Point} (hq : q ∈ b.area) : sqDist p q ≤ farSq b p := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := mem_area hq
  have e : sqDist p q = (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by unfold sqDist; ring
  rw [e]
  exact add_le_add (le_far_sq h1 h2) (le_far_sq h3 h4)

theorem exists_far_corner (b : Box) (p : Point) : ∃ c ∈ b.area, sqDist p c = farSq b p := by
  have ho : b.lo.1 ≤ b.hi.1 ∧ b.lo.2 ≤ b.hi.2 := b.ordered
  obtain ⟨x, hx, hx2⟩ := far_corner ho.1 p.1
  obtain ⟨y, hy, hy2⟩ := far_corner ho.2 p.2
  refine ⟨(x, y), ?_, ?_⟩
  · exact ⟨⟨hx.1, hy.1⟩, ⟨hx.2, hy.2⟩⟩
  · unfold sqDist farSq
    exact congrArg₂ (· + ·) hx2 hy2

theorem box_convex (b : Box) : Convex ℝ b.area := convex_Icc b.lo b.hi

theorem box_closed (b : Box) : IsClosed b.area := isClosed_Icc

theorem box_joined {b : Box} {x y : Point} (hx : x ∈ b.area) (hy : y ∈ b.area) :
    JoinedIn b.area x y :=
  ((box_convex b).isPathConnected ⟨x, hx⟩).joinedIn x hx y hy

theorem visits_inside_sub {n : ℕ} (B : Fin n → Box) (r : ℝ) (locked : Finset Point) (p : Point)
    (hB : ∀ i, (B i).area ⊆ room r) (i : Fin n)
    (hv : Visits B (fun j => inside r locked (B j)) p i) :
    (B i).area ⊆ pathComponentIn (free r locked) p := by
  induction hv with
  | start i hok hp =>
    intro q hq
    exact (box_joined hp hq).mono (inside_sub_free (hB i) hok)
  | step hv hok hne ih =>
    obtain ⟨x, hxi, hxj⟩ := hne
    intro q hq
    exact (ih hxi).trans ((box_joined hxj hq).mono (inside_sub_free (hB _) hok))

theorem travel_bdd (r : ℝ) (locked : Finset Point) (p : Point) :
    BddAbove ((fun q => Real.sqrt (sqDist p q)) '' pathComponentIn (free r locked) p) := by
  have hc : IsCompact (room r) := isCompact_Icc
  have hcont : Continuous (fun q : Point => Real.sqrt (sqDist p q)) := by
    unfold sqDist
    fun_prop
  refine (hc.bddAbove_image hcont.continuousOn).mono (Set.image_mono ?_)
  intro q hq
  obtain ⟨γ, hγ⟩ := hq
  have := (hγ 1).1
  simpa using this

theorem path_in_visited {n : ℕ} (B : Fin n → Box) (r : ℝ) (locked : Finset Point) (p : Point)
    (hcov : ∀ q ∈ room r, ∃ i, q ∈ (B i).area) (q : Point)
    (hq : q ∈ pathComponentIn (free r locked) p) :
    ∃ i, Visits B (fun j => possible r locked (B j)) p i ∧ q ∈ (B i).area := by
  obtain ⟨γ, hγ⟩ := hq
  have hS : IsClosed (⋃ i ∈ {i | Visits B (fun j => possible r locked (B j)) p i},
      γ ⁻¹' (B i).area) :=
    Set.Finite.isClosed_biUnion (Set.toFinite _)
      (fun i _ => (box_closed (B i)).preimage γ.continuous)
  have hT : IsClosed (⋃ i ∈ {i | ¬ Visits B (fun j => possible r locked (B j)) p i},
      γ ⁻¹' (B i).area) :=
    Set.Finite.isClosed_biUnion (Set.toFinite _)
      (fun i _ => (box_closed (B i)).preimage γ.continuous)
  have hcover : (Set.univ : Set unitInterval) ⊆
      (⋃ i ∈ {i | Visits B (fun j => possible r locked (B j)) p i}, γ ⁻¹' (B i).area) ∪
      (⋃ i ∈ {i | ¬ Visits B (fun j => possible r locked (B j)) p i}, γ ⁻¹' (B i).area) := by
    intro t _
    obtain ⟨i, hi⟩ := hcov (γ t) (hγ t).1
    by_cases h : Visits B (fun j => possible r locked (B j)) p i
    · exact Or.inl (Set.mem_biUnion h hi)
    · exact Or.inr (Set.mem_biUnion h hi)
  have h0 : (0 : unitInterval) ∈
      (⋃ i ∈ {i | Visits B (fun j => possible r locked (B j)) p i}, γ ⁻¹' (B i).area) := by
    obtain ⟨i, hi⟩ := hcov (γ 0) (hγ 0).1
    have hp : p ∈ (B i).area := by simpa using hi
    have hf : ∀ z ∈ locked, (2 * r) ^ 2 ≤ sqDist p z := by simpa using (hγ 0).2
    exact Set.mem_biUnion (Visits.start i (free_possible hp hf) hp) hi
  by_contra hcon
  have h1 : (1 : unitInterval) ∈
      (⋃ i ∈ {i | ¬ Visits B (fun j => possible r locked (B j)) p i}, γ ⁻¹' (B i).area) := by
    rcases hcover (Set.mem_univ 1) with h | h
    · exfalso
      obtain ⟨i, hvi, hi⟩ := Set.mem_iUnion₂.mp h
      exact hcon ⟨i, hvi, by simpa using hi⟩
    · exact h
  obtain ⟨t, -, hs, ht⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _ hS hT hcover
    ⟨0, trivial, h0⟩ ⟨1, trivial, h1⟩
  obtain ⟨i, hvi, hi⟩ := Set.mem_iUnion₂.mp hs
  obtain ⟨j, hvj, hj⟩ := Set.mem_iUnion₂.mp ht
  exact hvj (Visits.step hvi (free_possible hj (hγ t).2) ⟨γ t, hi, hj⟩)

end MO128197Aux

theorem OMA.solution : type_of% @OMA.S_mo_128197.main := by
  refine ⟨?_, ?_⟩
  · intro n B r locked p hp hB hcov l u hl hu
    have hbdd := MO128197Aux.travel_bdd r locked p
    have hpmem : p ∈ pathComponentIn (OMA.S_mo_128197.free r locked) p :=
      mem_pathComponentIn_self hp
    constructor
    · rcases hl with hl | ⟨i, hv, hl⟩
      · exact le_trans hl (Real.sSup_nonneg (by
          rintro _ ⟨q, -, rfl⟩
          exact Real.sqrt_nonneg _))
      · obtain ⟨c, hc, hc2⟩ := MO128197Aux.exists_far_corner (B i) p
        exact le_trans hl (le_csSup hbdd
          ⟨c, MO128197Aux.visits_inside_sub B r locked p hB i hv hc, congrArg Real.sqrt hc2⟩)
    · refine csSup_le ⟨_, p, hpmem, rfl⟩ ?_
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨i, hv, hqi⟩ := MO128197Aux.path_in_visited B r locked p hcov q hq
      exact le_trans (Real.sqrt_le_sqrt (MO128197Aux.sqDist_le_farSq hqi)) (hu i hv)
  · intro N r c lo hi h
    have hN : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
    exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (h i).1) hN,
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (h i).2) hN⟩
