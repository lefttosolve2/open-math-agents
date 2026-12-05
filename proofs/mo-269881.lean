import OMAStatements.S_mo_269881

/-!
Proof for the sign local system on the circle.

* Over the point, the inverse image of an open set is empty or the whole circle. In the second
  case a section is a locally constant function on the connected circle, so it is constant, and
  oddness forces the constant to be zero.
* Over `W = {w | 0 < re w}`, the double cover `{z | z ^ 2 ∈ W}` has two components, separated by
  the sign of `re z`. The section `z ↦ ±1` (sign of `re z`) is odd and nonzero.
* Suppose sections of the double cover were naturally in bijection with `ℂ × ℂ`-valued locally
  constant functions. `W` is connected (the image of `(-π/2, π/2)` under `Circle.exp`), so the
  image of the odd section above in `PairSec W` is constant, hence the restriction of a constant
  over the whole circle. Naturality then makes the odd section the restriction of a global section.
  A global section is constant on the connected circle, so it takes equal values at `1` and `-1`,
  whereas the odd section takes the values `1` and `-1` there.
-/

namespace OMA.P_mo_269881

open OMA.S_mo_269881

lemma full_const (S : Set Circle) (hS : ∀ w : Circle, w ^ 2 ∈ S)
    (s : LocallyConstant {z : Circle // z ^ 2 ∈ S} ℂ) (a b : Circle) :
    s ⟨a, hS a⟩ = s ⟨b, hS b⟩ := by
  have hc : Continuous (fun w : Circle => (⟨w, hS w⟩ : {z : Circle // z ^ 2 ∈ S})) :=
    continuous_id.subtype_mk _
  exact (s.isLocallyConstant.comp_continuous hc).apply_eq_of_preconnectedSpace a b

/-- The right half of the circle. -/
def W : Set Circle := {w | 0 < (w : ℂ).re}

lemma W_open : IsOpen W :=
  isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)

lemma W_eq : W = Circle.exp '' Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  ext w
  constructor
  · intro hw
    refine ⟨Complex.arg (w : ℂ), ?_, Circle.exp_arg w⟩
    have h := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw)
    exact ⟨by linarith [neg_abs_le (Complex.arg (w : ℂ))], lt_of_le_of_lt (le_abs_self _) h⟩
  · rintro ⟨θ, hθ, rfl⟩
    show 0 < ((Circle.exp θ : Circle) : ℂ).re
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo hθ

lemma W_pre : IsPreconnected W := by
  rw [W_eq]
  exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn

lemma re_ne (z : Circle) (hz : z ^ 2 ∈ W) : (z : ℂ).re ≠ 0 := by
  intro h0
  have h : 0 < ((z ^ 2 : Circle) : ℂ).re := hz
  rw [Circle.coe_pow, pow_two, Complex.mul_re, h0] at h
  nlinarith [sq_nonneg (z : ℂ).im]

/-- The odd section over `W`: the sign of `re z`. -/
noncomputable def t : Sec W where
  toFun z := if 0 < ((z.1 : Circle) : ℂ).re then 1 else -1
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    by_cases hx : 0 < ((x.1 : Circle) : ℂ).re
    · refine ⟨{y | 0 < ((y.1 : Circle) : ℂ).re}, ?_, hx, ?_⟩
      · exact isOpen_lt continuous_const
          (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val))
      · intro y hy
        simp only [Set.mem_setOf_eq] at hy
        simp only [hx, hy, if_true]
    · have hx' : ((x.1 : Circle) : ℂ).re < 0 :=
        lt_of_le_of_ne (not_lt.1 hx) (re_ne x.1 x.2)
      refine ⟨{y | ((y.1 : Circle) : ℂ).re < 0}, ?_, hx', ?_⟩
      · exact isOpen_lt (Complex.continuous_re.comp
          (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
      · intro y hy
        simp only [Set.mem_setOf_eq] at hy
        have hy' : ¬ 0 < ((y.1 : Circle) : ℂ).re := not_lt.2 hy.le
        simp only [hx, hy', if_false]

lemma t_apply (z : {z : Circle // z ^ 2 ∈ W}) :
    t z = if 0 < ((z.1 : Circle) : ℂ).re then 1 else -1 := rfl

lemma t_odd : Odd W t := by
  intro z h
  rw [t_apply, t_apply]
  simp only [Circle.coe_neg, Complex.neg_re]
  by_cases hz : 0 < ((z.1 : Circle) : ℂ).re
  · have : ¬ 0 < -((z.1 : Circle) : ℂ).re := by linarith
    simp only [hz, this, if_true, if_false]
  · have hz' : ((z.1 : Circle) : ℂ).re < 0 := lt_of_le_of_ne (not_lt.1 hz) (re_ne z.1 z.2)
    have : 0 < -((z.1 : Circle) : ℂ).re := by linarith
    simp only [hz, this, if_true, if_false, neg_neg]

lemma one_mem : (1 : Circle) ^ 2 ∈ W := by
  show 0 < (((1 : Circle) ^ 2 : Circle) : ℂ).re
  simp

lemma negone_mem : (-1 : Circle) ^ 2 ∈ W := by
  show 0 < (((-1 : Circle) ^ 2 : Circle) : ℂ).re
  simp

lemma t_one : t ⟨1, one_mem⟩ = 1 := by
  rw [t_apply]
  simp

lemma t_negone : t ⟨-1, negone_mem⟩ = -1 := by
  rw [t_apply]
  simp

end OMA.P_mo_269881

open OMA.S_mo_269881 OMA.P_mo_269881 in
theorem OMA.solution : type_of% @OMA.S_mo_269881.main := by
  refine ⟨⟨?_, W, W_open, t, t_odd, ⟨1, one_mem⟩, ?_⟩, ?_⟩
  · intro V _ s hs z
    have hS : ∀ w : Circle, w ^ 2 ∈ (fun _ : Circle => PUnit.unit) ⁻¹' V := fun _ => z.2
    have h1 := hs z (hS (-z.1))
    have h2 := full_const _ hS s (-z.1) z.1
    have h3 : s ⟨z.1, hS z.1⟩ = s z := rfl
    rw [h1, h3] at h2
    have : (2 : ℂ) * s z = 0 := by linear_combination -h2
    simpa using this
  · rw [t_one]
    exact one_ne_zero
  · rintro ⟨e, he⟩
    have hU : IsOpen (Set.univ : Set Circle) := isOpen_univ
    have hsub : W ⊆ Set.univ := Set.subset_univ _
    let q : PairSec W := e W W_open t
    have hpc : PreconnectedSpace W := Subtype.preconnectedSpace W_pre
    let x0 : W := ⟨1, by show (0 : ℝ) < ((1 : Circle) : ℂ).re; simp⟩
    let p : PairSec Set.univ := LocallyConstant.const _ (q x0)
    let s : Sec Set.univ := (e Set.univ hU).symm p
    have key := he W Set.univ W_open hU hsub s
    have hp : pres hsub (e Set.univ hU s) = q := by
      ext1 x
      have : e Set.univ hU s = p := Equiv.apply_symm_apply _ _
      rw [this]
      exact (LocallyConstant.apply_eq_of_preconnectedSpace q x x0).symm
    rw [hp] at key
    have hres : res hsub s = t := (e W W_open).injective key
    have hS : ∀ w : Circle, w ^ 2 ∈ (Set.univ : Set Circle) := fun _ => trivial
    have e1 : res hsub s ⟨1, one_mem⟩ = s ⟨1, hS 1⟩ := rfl
    have e2 : res hsub s ⟨-1, negone_mem⟩ = s ⟨-1, hS (-1)⟩ := rfl
    have h12 := full_const _ hS s 1 (-1)
    rw [← e1, ← e2, hres, t_one, t_negone] at h12
    norm_num at h12
