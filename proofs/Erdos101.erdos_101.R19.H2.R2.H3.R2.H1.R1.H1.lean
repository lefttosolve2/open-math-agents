import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H1_R1

-- Credit: @NathanNT
open Finset EuclideanGeometry
namespace CentralChart

private lemma coords {x y : ℝ²} (a : x 0 = y 0) (b : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact a
  · exact b

private lemma dep (v w : ℝ²) (hv : v ≠ 0) (h : v 0 * w 1 = v 1 * w 0) :
    ∃ c : ℝ, w = c • v := by
  by_cases hh : v 0 = 0
  · have hn : v 1 ≠ 0 := fun h' => hv (coords hh h')
    refine ⟨w 1 / v 1,coords ?_ ?_⟩
    · change w 0 = w 1 / v 1 * v 0
      rw [div_mul_eq_mul_div,eq_div_iff hn,mul_comm (w 1),mul_comm (w 0)]
      exact h.symm
    · exact (div_mul_cancel₀ _ hn).symm
  refine ⟨w 0 / v 0,coords ?_ ?_⟩
  · exact (div_mul_cancel₀ _ hh).symm
  · change w 1 = w 0 / v 0 * v 1
    rw [div_mul_eq_mul_div,eq_div_iff hh,mul_comm (w 0),mul_comm (w 1)]
    exact h

private lemma col {p u v : ℝ²} (hu : u ≠ p) :
    Collinear ℝ ({p,u,v} : Set ℝ²) ↔
      (u 0 - p 0) * (v 1 - p 1) = (u 1 - p 1) * (v 0 - p 0) := by
  rw [collinear_iff_of_mem (show p ∈ ({p,u,v} : Set ℝ²) by simp)]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨s,hs⟩ := hw u (by simp)
    obtain ⟨t,ht⟩ := hw v (by simp)
    rw [hs,ht]
    simp
    ring
  intro h
  obtain ⟨t,ht⟩ := dep (u - p) (v - p) (sub_ne_zero.mpr hu) h
  refine ⟨u - p,?_⟩
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩
  exact ⟨t,sub_eq_iff_eq_add.mp ht⟩

private noncomputable def den (t : ℝ) (p x : ℝ²) := x 0 - p 0 + t * (x 1 - p 1)

-- A level set of a nonzero affine functional is collinear.
private lemma level (t a b : ℝ) (p : ℝ²) (S : Set ℝ²)
    (hs : ∀ x ∈ S, a * (x 1 - p 1) + b * den t p x = 1) : Collinear ℝ S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨q,hq⟩
  · exact collinear_empty ℝ ℝ²
  let v : ℝ² := !₂[a + b*t,-b]
  have hv : v ≠ 0 := by
    intro he
    have h₀ : a + b*t = 0 := congrArg (fun x : ℝ² => x 0) he
    have h₁ : -b = 0 := congrArg (fun x : ℝ² => x 1) he
    have hb : b = 0 := neg_eq_zero.mp h₁
    have ha : a = 0 := by simpa [hb] using h₀
    simpa [ha,hb] using hs q hq
  rw [collinear_iff_of_mem hq]
  refine ⟨v,?_⟩
  intro x hx
  obtain ⟨c,hc⟩ := dep v (x - q) hv (by
    change (a + b*t) * (x 1 - q 1) = -b * (x 0 - q 0)
    have h₁ := hs x hx
    have h₂ := hs q hq
    unfold den at h₁ h₂
    linear_combination h₁ - h₂)
  exact ⟨c,sub_eq_iff_eq_add.mp hc⟩

-- Use a direction vector and normalize the line equation at p.
private lemma normal (t : ℝ) (p : ℝ²) (l : AffineSubspace ℝ ℝ²)
    (hl : IsLine l) (np : p ∉ l) :
    ∃ z : ℝ × ℝ, ∀ x : ℝ², x ∈ l ↔ z.1 * (x 1 - p 1) + z.2 * den t p x = 1 := by
  have hb : l ≠ ⊥ := by
    intro h
    unfold IsLine at hl
    rw [h,AffineSubspace.direction_bot] at hl
    simp at hl
  obtain ⟨q,hq⟩ := l.nonempty_iff_ne_bot.mpr hb
  obtain ⟨v,hv,span⟩ := finrank_eq_one_iff'.mp hl
  let w : ℝ² := v
  have hw : w ≠ 0 := fun h => hv (Subtype.ext h)
  have iffL (x : ℝ²) : x ∈ l ↔ w 0 * (x 1 - q 1) = w 1 * (x 0 - q 0) := by
    constructor
    · intro hx
      obtain ⟨c,hc⟩ := span ⟨x -ᵥ q,AffineSubspace.vsub_mem_direction hx hq⟩
      have hh : c • w = x - q := congrArg Subtype.val hc
      change w 0 * (x - q) 1 = w 1 * (x - q) 0
      rw [← hh]
      simp
      ring
    intro he
    obtain ⟨c,hc⟩ := dep w (x - q) hw he
    rw [sub_eq_iff_eq_add.mp hc]
    exact AffineSubspace.vadd_mem_of_mem_direction (l.direction.smul_mem c v.property) hq
  let s := w 0 * (q 1 - p 1) - w 1 * (q 0 - p 0)
  have hn : s ≠ 0 := by
    intro he
    apply np
    apply (iffL p).mpr
    unfold s at he
    linarith
  refine ⟨((w 0 + t * w 1) / s,-w 1 / s),?_⟩
  intro x
  rw [iffL]
  change _ ↔ (w 0 + t * w 1) / s * (x 1 - p 1) + -w 1 / s * den t p x = 1
  unfold den
  field_simp
  unfold s
  constructor <;> intro H <;> linarith

end CentralChart
open CentralChart

set_option maxHeartbeats 1300000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H1_R1.H1 := by
  classical
  intro S p
  let A := S.erase p
  obtain ⟨t,ht⟩ := (A.image fun x => (p 0 - x 0) / (x 1 - p 1)).exists_notMem
  have hn (x : ℝ²) (hx : x ∈ A) : den t p x ≠ 0 := by
    intro he
    unfold den at he
    by_cases h : x 1 = p 1
    · rw [h,sub_self,mul_zero,add_zero] at he
      exact (mem_erase.mp hx).1 (coords (sub_eq_zero.mp he) h)
    apply ht
    exact mem_image.mpr ⟨x,hx,(div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith)⟩
  let f (x : ℝ²) := ((x 1 - p 1) / den t p x, 1 / den t p x)
  have eq (x : ℝ²) (hx : x ∈ A) (a b : ℝ) :
      (f x).2 = a * (f x).1 + b ↔ a * (x 1 - p 1) + b * den t p x = 1 := by
    change 1 / den t p x = a * ((x 1 - p 1) / den t p x) + b ↔ _
    have h := hn x hx
    field_simp
    constructor <;> intro H <;> linarith
  let g (l : AffineSubspace ℝ ℝ²) : ℝ × ℝ :=
    if h : IsLine l ∧ p ∉ l then (normal t p l h.1 h.2).choose else 0
  have hg (l : AffineSubspace ℝ ℝ²) (hl : IsLine l) (np : p ∉ l) (x : ℝ²) :
      x ∈ l ↔ (g l).1 * (x 1 - p 1) + (g l).2 * den t p x = 1 := by
    have hh : IsLine l ∧ p ∉ l := ⟨hl,np⟩
    unfold g
    rw [dif_pos hh]
    exact (normal t p l hl np).choose_spec x
  refine ⟨f,g,?_,?_,?_,?_,?_⟩
  · intro x hx y hy he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have hh : den t p x = den t p y := by simpa [one_div] using h₂
    rw [hh] at h₁
    have he' : x 1 = y 1 := sub_left_inj.mp ((div_left_inj' (hn y hy)).mp h₁)
    unfold den at hh
    rw [he'] at hh
    exact coords (by linarith) he'
  · intro u hu v hv
    rw [col (mem_erase.mp hu).1]
    change (u 1 - p 1) / den t p u = (v 1 - p 1) / den t p v ↔ _
    rw [div_eq_div_iff (hn u hu) (hn v hv)]
    unfold den
    constructor <;> intro H <;> linarith
  · intro a b
    apply level t a b p
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact (eq x hx a b).mp h
  · intro l hl m hm h
    ext x
    rw [hg l hl.1 hl.2 x,hg m hm.1 hm.2 x,h]
  intro l hl h x hx
  exact (hg l hl h x).trans (eq x hx _ _).symm
