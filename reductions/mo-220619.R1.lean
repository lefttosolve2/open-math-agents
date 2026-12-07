import OMAStatements.S_mo_220619

/-!
The axial reflection fixes the last coordinate and reverses all the others.
In odd dimension it has degree minus one. A candidate smooth embedding is
(v + χ(s)j, a(s)v, b(s)v) on the unit sphere of pairs (v,s). The two tagged
blocks have disjoint supports, separated by a positive-height collar.
The following estimates control injectivity and immersion on that collar.
-/
namespace OMA.R_mo_220619_R1
open OMA.S_mo_220619

theorem collar_radius_gap {s t r q L : ℝ} (hs : L ≤ s) (hst : s < t)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hr1 : r ≤ 1) (hq1 : q ≤ 1) (hL : 0 < L)
    (u : r^2+s^2=1) (v : q^2+t^2=1) : L*(t-s) ≤ r-q := by
  have inc : 0 < (t-s)*(t+s) := mul_pos (by linarith) (by linarith)
  have positive : 0 < (r-q)*(r+q) := by nlinarith only [u,v,inc]
  have gap : 0 ≤ r-q := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h.le (add_nonneg hr hq)
    linarith
  have p := mul_nonneg (show 0 ≤ t-s by linarith) (show 0 ≤ t+s-2*L by linarith)
  have b := mul_nonneg gap (show 0 ≤ 2-(r+q) by linarith)
  nlinarith only [u,v,p,b]

theorem collar_disjoint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x y j : V} {a b : ℝ} (unit : ‖j‖ = 1)
    (gap : |b-a| < ‖x‖-‖y‖) : x+a • j ≠ y+b • j := by
  intro eq
  have same : x-y = (b-a) • j := by
    rw [sub_smul]
    calc
      x-y = (x+a • j) - y - a • j := by abel
      _ = _ := by rw [eq]; abel
  have bound := norm_sub_norm_le x y
  rw [same, norm_smul, unit, mul_one, Real.norm_eq_abs] at bound
  linarith

theorem collar_kernel {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v w j : V} {s t slope : ℝ}
    (tangent : inner ℝ v w + s*t = 0)
    (small : |slope * inner ℝ v j| < s) (zero : w+(slope*t) • j = 0) :
    w = 0 ∧ t = 0 := by
  have hw := eq_neg_of_add_eq_zero_left zero
  rw [hw, inner_neg_right, inner_smul_right] at tangent
  have factor : (s-slope*inner ℝ v j)*t = 0 := by nlinarith only [tangent]
  have nz : 0 < s-slope*inner ℝ v j := by linarith [le_abs_self (slope*inner ℝ v j)]
  have ht := (mul_eq_zero.mp factor).resolve_left nz.ne'
  simp [ht] at hw
  exact ⟨hw,ht⟩

/-- Every self-map meets the identity or its axial reflection. -/
def H1 : Prop := ∀ (n : ℕ) (f : Sphere (2*n+1) → Sphere (2*n+1)), Continuous f →
  ∃ x, f x = x ∨
    ((f x).val (Fin.last (2*n+1)) = x.val (Fin.last (2*n+1)) ∧
     ∀ i : Fin (2*n+1), (f x).val i.castSucc = -(x.val i.castSucc))

/-- A smooth embedding with the reflection symmetry of its tangent directions. -/
def H2 : Prop := ∀ n : ℕ, ∃ N : ℕ, ∃ e : Sphere (2*n+1) → EuclideanSpace ℝ (Fin N),
  SmoothEmbedding e ∧ ∀ x y : Sphere (2*n+1),
    y.val (Fin.last (2*n+1)) = x.val (Fin.last (2*n+1)) →
    (∀ i : Fin (2*n+1), y.val i.castSucc = -(x.val i.castSucc)) →
    tangentDirection e x = tangentDirection e y

theorem main : H1 → H2 → type_of% @OMA.S_mo_220619.main := by
  intro coincide construct n
  obtain ⟨N,e,embedding,symmetric⟩ := construct n
  refine ⟨N,e,embedding,?_⟩
  intro f hf
  obtain ⟨x,h | ⟨hs,hv⟩⟩ := coincide n f hf
  · exact ⟨x, by rw [h]⟩
  · exact ⟨x,symmetric x (f x) hs hv⟩

end OMA.R_mo_220619_R1
