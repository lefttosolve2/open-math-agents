import OMAStatements.S_mo_208019

namespace OMA.X_mo_208019
open OMA.S_mo_208019

lemma le_edge {n : ℕ} (a : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : a i ≤ edge a :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem a (Finset.mem_univ i))

lemma edge_mem {n : ℕ} (a : Fin (n + 1) → ℝ) : ∃ i, a i = edge a := by
  have h := Finset.max'_mem (Finset.univ.image a)
    ⟨a 0, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
  exact ⟨i, hi⟩

lemma cauchy_upper {n : ℕ} (a : Fin (n + 1) → ℝ) (z : ℝ) (hz : edge a < z) :
    cauchy a z ≤ ((n : ℝ) + 1) / (z - edge a) := by
  unfold cauchy
  calc ∑ i, 1 / (z - a i) ≤ ∑ _i : Fin (n + 1), 1 / (z - edge a) := by
        apply Finset.sum_le_sum
        intro i _
        apply one_div_le_one_div_of_le (by linarith)
        linarith [le_edge a i]
    _ = ((n : ℝ) + 1) / (z - edge a) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

lemma cauchy_lower {n : ℕ} (a : Fin (n + 1) → ℝ) (z : ℝ) (hz : edge a < z) :
    1 / (z - edge a) ≤ cauchy a z := by
  obtain ⟨j, hj⟩ := edge_mem a
  unfold cauchy
  rw [← hj]
  apply Finset.single_le_sum (f := fun i => 1 / (z - a i)) _ (Finset.mem_univ j)
  intro i _
  have := le_edge a i
  apply div_nonneg zero_le_one
  linarith

lemma not_lt_edge {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (h : ∀ z > max (edge a) (edge b), cauchy a z = cauchy b z) : ¬ edge a < edge b := by
  intro hab
  set d := edge b - edge a with hd
  have dpos : 0 < d := by linarith
  set z := edge b + d / ((n : ℝ) + 2) with hz
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hdel : 0 < d / ((n : ℝ) + 2) := div_pos dpos hn
  have hzb : edge b < z := by linarith
  have hza : edge a < z := by linarith
  have hmax : z > max (edge a) (edge b) := max_lt hza hzb
  have e1 := h z hmax
  have u := cauchy_upper a z hza
  have l := cauchy_lower b z hzb
  have hzb' : z - edge b = d / ((n : ℝ) + 2) := by rw [hz]; ring
  rw [hzb', one_div_div] at l
  have hza' : d ≤ z - edge a := by rw [hz, hd]; linarith
  have u2 : ((n : ℝ) + 1) / (z - edge a) ≤ ((n : ℝ) + 1) / d :=
    div_le_div_of_nonneg_left (by positivity) dpos hza'
  have : ((n : ℝ) + 2) / d ≤ ((n : ℝ) + 1) / d := by linarith
  rw [div_le_div_iff_of_pos_right dpos] at this
  linarith

lemma strict_anti {n : ℕ} (a : Fin (n + 1) → ℝ) (x y : ℝ) (hx : edge a < x) (hxy : x < y) :
    cauchy a y < cauchy a x := by
  unfold cauchy
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  have := le_edge a i
  apply one_div_lt_one_div_of_lt (by linarith) (by linarith)

lemma level_bounds {n : ℕ} (a : Fin (n + 1) → ℝ) (e : ℝ) (he : 0 < e) (x : ℝ)
    (hx : IsLevel a e x) : 1 / e ≤ x - edge a ∧ x - edge a ≤ ((n : ℝ) + 1) / e := by
  obtain ⟨h1, h2⟩ := hx
  have hp : 0 < x - edge a := by linarith
  have u := cauchy_upper a x h1
  have l := cauchy_lower a x h1
  rw [h2] at u l
  constructor
  · rw [div_le_iff₀ he]
    rw [div_le_iff₀ hp] at l
    linarith
  · rw [le_div_iff₀ he]
    rw [le_div_iff₀ hp] at u
    linarith

lemma cont {n : ℕ} (a : Fin (n + 1) → ℝ) (lo hi : ℝ) (hlo : edge a < lo) :
    ContinuousOn (cauchy a) (Set.Icc lo hi) := by
  unfold cauchy
  apply continuousOn_finsetSum
  intro i _
  apply ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
  intro z hz
  have := le_edge a i
  have := hz.1
  show z - a i ≠ 0
  linarith

end OMA.X_mo_208019

open OMA.S_mo_208019 OMA.X_mo_208019 in
theorem OMA.solution : type_of% @OMA.S_mo_208019.main := by
  intro n a b
  refine ⟨fun h => ?_, fun e he => ⟨?_, ?_⟩⟩
  · have h' : ∀ z > max (edge b) (edge a), cauchy b z = cauchy a z := by
      intro z hz; rw [max_comm] at hz; exact (h z hz).symm
    exact le_antisymm (not_lt.mp (not_lt_edge b a h')) (not_lt.mp (not_lt_edge a b h))
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set lo := edge a + 1 / e
    set hi := edge a + ((n : ℝ) + 1) / e
    have hlo : edge a < lo := by have : 0 < 1 / e := by positivity
                                 linarith
    have hle : lo ≤ hi := by
      have : 1 / e ≤ ((n : ℝ) + 1) / e := div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) he.le
      linarith
    have flo : e ≤ cauchy a lo := by
      have := cauchy_lower a lo hlo
      have hh : lo - edge a = 1 / e := by simp [lo]
      rw [hh, one_div_one_div] at this; exact this
    have fhi : cauchy a hi ≤ e := by
      have := cauchy_upper a hi (by linarith)
      have hh : hi - edge a = ((n : ℝ) + 1) / e := by simp [hi]
      rw [hh, div_div_cancel₀ hn.ne'] at this; exact this
    obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hle (cont a lo hi hlo) ⟨fhi, flo⟩
    refine ⟨z, ⟨by linarith [hz.1], hfz⟩, ?_⟩
    intro w hw
    rcases lt_trichotomy w z with h | h | h
    · have := strict_anti a w z hw.1 h
      rw [hw.2, hfz] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := strict_anti a z w (by linarith [hz.1]) h
      rw [hw.2, hfz] at this; exact absurd this (lt_irrefl _)
  · intro x y hx hy
    obtain ⟨x1, x2⟩ := level_bounds a e he x hx
    obtain ⟨y1, y2⟩ := level_bounds b e he y hy
    have hsplit : ((n : ℝ) + 1) / e = (n : ℝ) / e + 1 / e := by ring
    rw [abs_le]
    constructor <;> linarith
