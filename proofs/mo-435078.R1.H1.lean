import OMAReductions.R_mo_435078_R1
import Mathlib

/-!
A direction equidistant from two adjacent face centers and an icosahedral
vertex exposes a hole in the 32-cap reference covering. The raw vertex scores
of the two exceptional vertices sum to 2φ, and all other scores are at most
one. This bounds the score of every triangular face, independently of its
orientation. The normalization and all comparisons are exact.
-/

namespace Sphere32Hole

open OMA.S_mo_435078 Sphere32
open scoped RealInnerProductSpace

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def vertexNorm : ℝ := Real.sqrt (phi + 2)
noncomputable def rootThree : ℝ := Real.sqrt 3
noncomputable def tilt : ℝ := phi * (vertexNorm / rootThree - 1)
noncomputable def direction := point 0 tilt 1
noncomputable def cutoff : ℝ := (phi / rootThree) / ‖direction‖

private lemma phi_facts : 3/2 < phi ∧ phi < 5/3 ∧ phi^2 = phi+1 := by
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))
  have hn := Real.sqrt_nonneg (5:ℝ)
  unfold phi
  constructor
  · nlinarith
  constructor <;> nlinarith

private lemma constants :
    0 < vertexNorm ∧ 0 < rootThree ∧ 0 ≤ tilt ∧ tilt ≤ 1/3 ∧
    phi * tilt ≤ 1 ∧ 1 ≤ phi - tilt := by
  obtain ⟨p1,p2,p3⟩ := phi_facts
  have v2 : vertexNorm^2 = phi+2 := Real.sq_sqrt (by linarith)
  have u2 : rootThree^2 = 3 := Real.sq_sqrt (by norm_num)
  have v0 : 0 < vertexNorm := Real.sqrt_pos.2 (by linarith)
  have u0 : 0 < rootThree := Real.sqrt_pos.2 (by norm_num)
  have vu : rootThree ≤ vertexNorm := by nlinarith
  have vlt : vertexNorm < 2 := by nlinarith
  have ult : 5/3 < rootThree := by nlinarith
  have q1 : 1 ≤ vertexNorm/rootThree := (le_div_iff₀ u0).2 (by linarith)
  have q2 : vertexNorm/rootThree ≤ 6/5 := (div_le_iff₀ u0).2 (by linarith)
  have t1 : 0 ≤ tilt := mul_nonneg (by linarith) (sub_nonneg.mpr q1)
  have t2 : tilt ≤ 1/3 := by
    unfold tilt
    nlinarith [mul_nonneg (show 0 ≤ phi by linarith) (sub_nonneg.mpr q2)]
  have pos := mul_nonneg (show 0 ≤ phi by linarith) (sub_nonneg.mpr t2)
  exact ⟨v0,u0,t1,t2,by linarith,by linarith⟩

private theorem point_inner (a b c d e f : ℝ) :
    ⟪point a b c, point d e f⟫ = a*d + b*e + c*f := by
  simp [point, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ]
  ring

private theorem norm_point (x y z : ℝ) : ‖point x y z‖^2 = x^2+y^2+z^2 := by
  rw [← real_inner_self_eq_norm_sq, point_inner]
  ring

private theorem vertex_norm {v : Space} (hv : v ∈ vertices) : ‖v‖ = vertexNorm := by
  obtain ⟨_,_,p⟩ := phi_facts
  have vs := constants.1
  have v2 : vertexNorm^2 = phi+2 := Real.sq_sqrt (by linarith [phi_facts.1])
  rcases hv with ⟨s,t,hs,ht,h⟩
  change _ = point 0 s (t*phi) ∨ _ = point (t*phi) 0 s ∨ _ = point s (t*phi) 0 at h
  apply (sq_eq_sq₀ (norm_nonneg _) vs.le).mp
  rw [v2]
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> rcases h with rfl|rfl|rfl <;>
    rw [norm_point] <;> nlinarith

private theorem vertex_cases {v : Space} (hv : v ∈ vertices) :
    v = point 0 1 phi ∨ v = point 0 (-1) phi ∨ ⟪direction,v⟫ ≤ 1 := by
  obtain ⟨_,_,t0,t1,pt,_⟩ := constants
  obtain ⟨p1,p2,_⟩ := phi_facts
  rcases hv with ⟨s,t,hs,ht,h⟩
  change _ = point 0 s (t*phi) ∨ _ = point (t*phi) 0 s ∨ _ = point s (t*phi) 0 at h
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> rcases h with rfl|rfl|rfl <;>
    simp [direction, point_inner] <;> (right; right; nlinarith [mul_nonneg t0 (show 0 ≤ phi by linarith)])

private lemma triple_score {a b c : Space} (ha : a ∈ vertices) (hb : b ∈ vertices)
    (hc : c ∈ vertices) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ⟪direction,a+b+c⟫ ≤ 2*phi+1 := by
  obtain ⟨_,_,t0,_,_,pt⟩ := constants
  have p := phi_facts.1
  simp only [inner_add_right]
  rcases vertex_cases ha with rfl|rfl|h₁ <;>
    rcases vertex_cases hb with rfl|rfl|h₂ <;>
    rcases vertex_cases hc with rfl|rfl|h₃ <;>
    first | contradiction | (simp only [direction, point_inner] at *; linarith)

private lemma triple_norm {a b c : Space} (ha : a ∈ vertices) (hb : b ∈ vertices)
    (hc : c ∈ vertices) (hab : dist a b = 2) (hbc : dist b c = 2) (hca : dist c a = 2) :
    ‖a+b+c‖ = rootThree*phi^2 := by
  have normsq (x y : Space) (h : dist x y = 2) := calc
    ‖x‖^2-2*⟪x,y⟫+‖y‖^2 = ‖x-y‖^2 := (norm_sub_sq_real x y).symm
    _ = 4 := by rw [← dist_eq_norm,h]; norm_num
  have h₁ := normsq a b hab
  have h₂ := normsq b c hbc
  have h₃ := normsq a c ((dist_comm a c).trans hca)
  rw [vertex_norm ha,vertex_norm hb] at h₁
  rw [vertex_norm hb,vertex_norm hc] at h₂
  rw [vertex_norm ha,vertex_norm hc] at h₃
  have s : ‖a+b+c‖^2 = 9*vertexNorm^2-12 := by
    rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,vertex_norm ha,vertex_norm hb,vertex_norm hc]
    linarith
  obtain ⟨p1,_,p⟩ := phi_facts
  have v2 : vertexNorm^2 = phi+2 := Real.sq_sqrt (by linarith)
  have u2 : rootThree^2 = 3 := Real.sq_sqrt (by norm_num)
  have rhs : (rootThree*phi^2)^2 = 9*vertexNorm^2-12 := by
    rw [mul_pow,u2,p,v2]; nlinarith
  have nonneg := mul_nonneg constants.2.1.le (sq_nonneg phi)
  nlinarith [norm_nonneg (a+b+c)]

private lemma direction_pos : 0 < ‖direction‖ := by
  have h := norm_point 0 tilt 1
  change 0 < ‖point 0 tilt 1‖
  nlinarith [norm_nonneg (point 0 tilt 1), sq_nonneg tilt]

private lemma radial_unit {v : Space} (h : 0 < ‖v‖) : ‖radial v‖ = 1 := by
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']

private lemma ref_data {z : Space} (hz : z ∈ centers) :
    ‖z‖ = 1 ∧ ⟪direction,z⟫ ≤ phi/rootThree := by
  obtain ⟨v0,u0,t0,_,_,tmax⟩ := constants
  have p := phi_facts.1
  have p2 := phi_facts.2.2
  rcases hz with ⟨a,ha,rfl⟩ | ⟨a,ha,b,hb,c,hc,hab,hbc,hca,rfl⟩
  · have bound : ⟪direction,a⟫ ≤ phi+tilt := by
      rcases vertex_cases ha with rfl|rfl|hl <;>
        first | (rw [show direction = point 0 tilt 1 from rfl,point_inner]; linarith) | linarith
    constructor
    · exact radial_unit ((vertex_norm ha).symm ▸ v0)
    · rw [radial,real_inner_smul_right,vertex_norm ha,← div_eq_inv_mul]
      apply (div_le_iff₀ v0).2
      calc
        _ ≤ phi + tilt := bound
        _ = _ := by unfold tilt; ring
  · have nrm := triple_norm ha hb hc hab hbc hca
    have np : 0 < rootThree*phi^2 := mul_pos u0 (sq_pos_of_pos (by linarith))
    constructor
    · exact radial_unit (nrm.symm ▸ np)
    · rw [radial,real_inner_smul_right,nrm,← div_eq_inv_mul]
      apply (div_le_iff₀ np).2
      have ne {x y : Space} (h : dist x y = 2) : x ≠ y := fun eq => by simp [eq] at h
      calc
        _ ≤ 2*phi+1 := triple_score ha hb hc (ne hab) (ne hbc) (ne hca)
        _ = _ := by field_simp [u0.ne']; nlinarith [congrArg (fun x : ℝ => phi*x) p2]

private lemma center_nonempty : centers.Nonempty := by
  refine ⟨radial (point 0 1 phi), Or.inl ⟨_,?_,rfl⟩⟩
  exact ⟨1,1, Or.inl rfl, Or.inl rfl, Or.inl (by simp [phi])⟩

private lemma hole_mem : radial direction ∈ Metric.sphere (0 : Space) 1 := by
  simpa [Metric.mem_sphere] using radial_unit direction_pos

/-- The explicit reference direction gives an algebraic lower bound for the covering radius. -/
theorem reference_lower : Real.sqrt (2-2*cutoff) ≤ coveringRadius centers := by
  have hd := direction_pos
  have hu := radial_unit hd
  have hole : Real.sqrt (2-2*cutoff) ≤ Metric.infDist (radial direction) centers := by
    apply (Metric.le_infDist center_nonempty).2
    intro z hz
    obtain ⟨hn,hs⟩ := ref_data hz
    have bound : ⟪radial direction,z⟫ ≤ cutoff := by
      rw [radial, real_inner_smul_left, cutoff, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hs hd.le
    rw [Real.sqrt_le_iff]
    constructor
    · exact dist_nonneg
    · rw [dist_eq_norm,norm_sub_sq_real,hu,hn]; linarith
  apply hole.trans
  unfold coveringRadius
  refine le_csSup ?_ (Set.mem_image_of_mem (Metric.infDist · centers) hole_mem)
  obtain ⟨c,hc⟩ := center_nonempty
  refine ⟨1+‖c‖, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have xu : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
  exact (Metric.infDist_le_dist_of_mem hc).trans (by simpa [xu] using dist_le_norm_add_norm x c)

end Sphere32Hole

theorem OMA.solution : OMA.R_mo_435078_R1.H1 := Sphere32Hole.reference_lower
