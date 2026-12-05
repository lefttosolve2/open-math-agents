import OMAStatements.S_mo_208019
import Mathlib

open OMA.S_mo_208019

theorem OMA208019_le_edge {n : ℕ} (a : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : a i ≤ edge a :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem a (Finset.mem_univ i))

theorem OMA208019_exists_edge {n : ℕ} (a : Fin (n + 1) → ℝ) : ∃ i, a i = edge a := by
  have h := Finset.max'_mem (Finset.univ.image a)
    ⟨a 0, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
  exact ⟨i, hi⟩

theorem OMA208019_lower {n : ℕ} (a : Fin (n + 1) → ℝ) (z : ℝ) (hz : edge a < z) :
    1 / (z - edge a) ≤ cauchy a z := by
  obtain ⟨i0, hi0⟩ := OMA208019_exists_edge a
  unfold cauchy
  rw [← hi0]
  exact Finset.single_le_sum (f := fun i => 1 / (z - a i))
    (fun i _ => (one_div_pos.mpr (by linarith [OMA208019_le_edge a i])).le) (Finset.mem_univ i0)

theorem OMA208019_upper {n : ℕ} (a : Fin (n + 1) → ℝ) (z : ℝ) (hz : edge a < z) :
    cauchy a z ≤ (n + 1 : ℝ) / (z - edge a) := by
  unfold cauchy
  have h : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), 1 / (z - a i) ≤ 1 / (z - edge a) :=
    fun i _ => one_div_le_one_div_of_le (by linarith) (by linarith [OMA208019_le_edge a i])
  calc ∑ i, 1 / (z - a i) ≤ ∑ _i : Fin (n + 1), 1 / (z - edge a) := Finset.sum_le_sum h
    _ = (n + 1 : ℝ) / (z - edge a) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem OMA208019_anti {n : ℕ} (a : Fin (n + 1) → ℝ) (z z' : ℝ) (hz : edge a < z)
    (hzz : z < z') : cauchy a z' < cauchy a z := by
  unfold cauchy
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  exact one_div_lt_one_div_of_lt (by linarith [OMA208019_le_edge a i]) (by linarith)

theorem OMA208019_gap {n : ℕ} (a : Fin (n + 1) → ℝ) (e x : ℝ) (he : 0 < e)
    (h : IsLevel a e x) : 1 / e ≤ x - edge a ∧ x - edge a ≤ (n + 1 : ℝ) / e := by
  obtain ⟨hx, hc⟩ := h
  have hd : 0 < x - edge a := by linarith
  have h1 := OMA208019_lower a x hx
  have h2 := OMA208019_upper a x hx
  rw [hc] at h1 h2
  constructor
  · rw [div_le_iff₀ he]
    rw [div_le_iff₀ hd] at h1
    linarith
  · rw [le_div_iff₀ he]
    rw [le_div_iff₀ hd] at h2
    linarith

theorem OMA208019_sep {n : ℕ} (a b : Fin (n + 1) → ℝ) (h : edge b < edge a) :
    ∃ z, edge a < z ∧ cauchy b z < cauchy a z := by
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (edge a - edge b) / ((n : ℝ) + 2) := ⟨_, rfl⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact div_pos (by linarith) (by linarith)
  have hδ : edge a - edge b = δ * ((n : ℝ) + 2) := by
    rw [hδdef]
    field_simp
  refine ⟨edge a + δ, by linarith, ?_⟩
  have h1 := OMA208019_lower a (edge a + δ) (by linarith)
  have h2 := OMA208019_upper b (edge a + δ) (by linarith)
  have e1 : edge a + δ - edge a = δ := by ring
  have e2 : edge a + δ - edge b = δ * ((n : ℝ) + 3) := by linarith
  rw [e1] at h1
  rw [e2] at h2
  have h3 : (n + 1 : ℝ) / (δ * ((n : ℝ) + 3)) < 1 / δ := by
    rw [div_lt_div_iff₀ (by positivity) hδpos]
    nlinarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_208019.main := by
  intro n a b
  refine ⟨?_, ?_⟩
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨z, hz, hlt'⟩ := OMA208019_sep b a hlt
      have h4 := h z (by rw [max_eq_right hlt.le]; exact hz)
      linarith
    · obtain ⟨z, hz, hlt'⟩ := OMA208019_sep a b hgt
      have h4 := h z (by rw [max_eq_left hgt.le]; exact hz)
      linarith
  · intro e he
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hinv : 0 < 1 / e := by positivity
    refine ⟨?_, ?_⟩
    · have hz1 : edge a < edge a + 1 / e := by linarith
      have hz12 : edge a + 1 / e ≤ edge a + (n + 1 : ℝ) / e := by
        have h5 : 1 / e ≤ (n + 1 : ℝ) / e := by
          apply div_le_div_of_nonneg_right _ he.le
          linarith
        linarith
      have hcont : ContinuousOn (fun z => ∑ i, 1 / (z - a i))
          (Set.Icc (edge a + 1 / e) (edge a + (n + 1 : ℝ) / e)) := by
        refine continuousOn_finsetSum _ (fun i _ => ?_)
        refine ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) ?_
        intro z hz
        have h6 := OMA208019_le_edge a i
        have h7 := hz.1
        have h8 : 0 < z - a i := by linarith
        exact h8.ne'
      have hlo : e ≤ cauchy a (edge a + 1 / e) := by
        have h9 := OMA208019_lower a _ hz1
        rwa [add_sub_cancel_left, one_div_one_div] at h9
      have hhi : cauchy a (edge a + (n + 1 : ℝ) / e) ≤ e := by
        have h9 := OMA208019_upper a _ (lt_of_lt_of_le hz1 hz12)
        rw [add_sub_cancel_left] at h9
        have h' : (n + 1 : ℝ) / ((n + 1 : ℝ) / e) = e := by
          field_simp
        rwa [h'] at h9
      obtain ⟨z, hzmem, hzval⟩ := intermediate_value_Icc' hz12 hcont ⟨hhi, hlo⟩
      refine ⟨z, ⟨lt_of_lt_of_le hz1 hzmem.1, hzval⟩, ?_⟩
      rintro w ⟨hw, hwval⟩
      have hzval' : cauchy a z = e := hzval
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h10 := OMA208019_anti a w z hw hlt
        linarith
      · have h10 := OMA208019_anti a z w (lt_of_lt_of_le hz1 hzmem.1) hgt
        linarith
    · intro x y hx hy
      obtain ⟨hx1, hx2⟩ := OMA208019_gap a e x he hx
      obtain ⟨hy1, hy2⟩ := OMA208019_gap b e y he hy
      have hne : (n : ℝ) / e = (n + 1 : ℝ) / e - 1 / e := by ring
      rw [abs_le, hne]
      constructor <;> linarith
