import OMAStatements.S_mo_86597
import Mathlib

namespace OMA.P86597

theorem ordered (s : Set ℝ) (f : ℝ → ℝ) (hf : StrictConvexOn ℝ s f) (a b c : ℝ)
    (ha : a ∈ s) (_hb : b ∈ s) (hc : c ∈ s) (hab : a < b) (hbc : b < c)
    (fa : f a = 0) (fb : f b = 0) (fc : f c = 0) : False := by
  have hmem : b ∈ openSegment ℝ a c := by
    rw [openSegment_eq_Ioo (hab.trans hbc)]
    exact ⟨hab, hbc⟩
  have := hf.lt_on_openSegment ha hc (ne_of_lt (hab.trans hbc)) hmem
  rw [fa, fb, fc, max_self] at this
  exact lt_irrefl _ this

end OMA.P86597

theorem OMA.solution : type_of% @OMA.S_mo_86597.main := by
  intro s f hf
  by_contra hlt
  push Not at hlt
  have h3 : ((3 : ℕ) : ℕ∞) ≤ {x | x ∈ s ∧ f x = 0}.encard := by
    rw [show ((3 : ℕ) : ℕ∞) = 2 + 1 by norm_num]
    exact Order.add_one_le_of_lt hlt
  obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq h3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 ht
  have hx := hts (by simp : x ∈ ({x, y, z} : Set ℝ))
  have hy := hts (by simp : y ∈ ({x, y, z} : Set ℝ))
  have hz := hts (by simp : z ∈ ({x, y, z} : Set ℝ))
  obtain ⟨hxs, fx⟩ := hx
  obtain ⟨hys, fy⟩ := hy
  obtain ⟨hzs, fz⟩ := hz
  have O := OMA.P86597.ordered s f hf
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact O x y z hxs hys hzs h1 h3 fx fy fz
  · exact O x z y hxs hzs hys h2 h3 fx fz fy
  · exact absurd (h1.trans h3) (not_lt.2 h2.le)
  · exact O z x y hzs hxs hys h2 h1 fz fx fy
  · exact O y x z hys hxs hzs h1 h2 fy fx fz
  · exact absurd (h1.trans h2) (not_lt.2 h3.le)
  · exact O y z x hys hzs hxs h3 h2 fy fz fx
  · exact O z y x hzs hys hxs h3 h1 fz fy fx
