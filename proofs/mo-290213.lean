import OMAStatements.S_mo_290213

open OMA.S_mo_290213
open scoped ContDiff

namespace Mo290213

variable {n : ℕ}

theorem const_field (c : V n) : IsTorusField (fun _ : V n => c) :=
  ⟨contDiff_const, fun _ _ => rfl⟩

theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

theorem nabla_def (Y Z : V n → V n) : nabla Y Z = fun x => fderiv ℝ Z x (Y x) := rfl

theorem field_C2 {X : V n → V n} (hX : IsTorusField X) : ContDiff ℝ 2 X :=
  hX.1.of_le two_le_infty

theorem fderiv_differentiable {X : V n → V n} (hX : IsTorusField X) :
    Differentiable ℝ (fderiv ℝ X) :=
  ((field_C2 hX).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero

theorem field_differentiable {X : V n → V n} (hX : IsTorusField X) : Differentiable ℝ X :=
  (field_C2 hX).differentiable two_ne_zero

/-- Constant test fields in the affine condition give the vanishing of the second derivative. -/
theorem snd_zero {X : V n → V n} (hA : IsAffine X) (x a b : V n) :
    fderiv ℝ (fun y => fderiv ℝ X y b) x a = 0 := by
  have h := hA (fun _ => a) (fun _ => b) (const_field a) (const_field b)
  have hx := congrFun h x
  simp [VectorField.lieBracket_eq, nabla_def] at hx
  exact hx

theorem fderiv_eq_const {X : V n → V n} (hX : IsTorusField X) (hA : IsAffine X) (y : V n) :
    fderiv ℝ X y = fderiv ℝ X 0 := by
  ext1 b
  have hd : Differentiable ℝ (fun y => fderiv ℝ X y b) := fun y =>
    (fderiv_differentiable hX y).clm_apply (differentiableAt_const b)
  have h0 : ∀ z, fderiv ℝ (fun y => fderiv ℝ X y b) z = 0 := by
    intro z
    ext1 a
    simpa using snd_zero hA z a b
  exact is_const_of_fderiv_eq_zero hd h0 y 0

theorem affine_formula {X : V n → V n} (hX : IsTorusField X) (hA : IsAffine X) (y : V n) :
    X y = X 0 + fderiv ℝ X 0 y := by
  set L := fderiv ℝ X 0 with hL
  have hd : Differentiable ℝ (fun z => X z - L z) :=
    (field_differentiable hX).sub L.differentiable
  have h0 : ∀ z, fderiv ℝ (fun z => X z - L z) z = 0 := by
    intro z
    rw [fderiv_fun_sub (field_differentiable hX z) L.differentiableAt, L.fderiv,
      fderiv_eq_const hX hA z, sub_self]
  have := is_const_of_fderiv_eq_zero hd h0 y 0
  rw [map_zero, sub_zero] at this
  rw [← this]
  abel

theorem affine_const {X : V n → V n} (hX : IsTorusField X) (hA : IsAffine X) :
    ∃ c : V n, ∀ x, X x = c := by
  classical
  set L := fderiv ℝ X 0 with hL
  have hint : ∀ m : Fin n → ℤ, L (fun i => (m i : ℝ)) = 0 := by
    intro m
    have h1 := hX.2 0 m
    rw [affine_formula hX hA, zero_add] at h1
    have h2 := congrArg (fun v => v - X 0) h1
    simp only [add_sub_cancel_left, sub_self] at h2
    exact h2
  have hL0 : ∀ x, L x = 0 := by
    intro x
    rw [pi_eq_sum_univ x, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    have := hint (fun j => if i = j then 1 else 0)
    have e : (fun j => (((if i = j then (1 : ℤ) else 0 : ℤ)) : ℝ)) =
        fun j => if i = j then (1 : ℝ) else 0 := by
      funext j
      split_ifs <;> simp
    rw [e] at this
    rw [this, smul_zero]
  exact ⟨X 0, fun x => by rw [affine_formula hX hA, hL0, add_zero]⟩

theorem lieBracket_const (c : V n) (W : V n → V n) :
    VectorField.lieBracket ℝ (fun _ => c) W = fun y => fderiv ℝ W y c := by
  funext y
  simp [VectorField.lieBracket]

theorem const_affine (c : V n) : IsAffine (fun _ : V n => c) := by
  intro Y Z hY hZ
  rw [lieBracket_const, lieBracket_const, lieBracket_const]
  funext x
  simp only [nabla_def, Pi.sub_apply, Pi.zero_apply]
  have hZd : DifferentiableAt ℝ (fderiv ℝ Z) x := fderiv_differentiable hZ x
  have hYd : DifferentiableAt ℝ Y x := field_differentiable hY x
  rw [fderiv_clm_apply hZd hYd, fderiv_clm_apply hZd (differentiableAt_const c)]
  have hsymm : IsSymmSndFDerivAt ℝ Z x :=
    (field_C2 hZ).contDiffAt.isSymmSndFDerivAt (by simp)
  simp only [_root_.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, fderiv_const_apply, _root_.zero_apply, map_zero,
    zero_add]
  rw [hsymm.eq c (Y x)]
  abel

theorem classification (X : V n → V n) (hX : IsTorusField X) :
    IsAffine X ↔ ∃ c : V n, ∀ x, X x = c := by
  constructor
  · exact affine_const hX
  · rintro ⟨c, hc⟩
    have : X = fun _ => c := funext hc
    subst this
    exact const_affine c

end Mo290213

open Mo290213 in
theorem OMA.solution : type_of% @OMA.S_mo_290213.main := by
  intro n
  refine ⟨fun X hX => classification X hX, ?_, ?_⟩
  · intro X hX hA p v t
    obtain ⟨c, hc⟩ := affine_const hX hA
    have : (fun s : ℝ => X (p + s • v)) = fun _ => c := funext fun s => hc _
    rw [this]
    simp
  · intro p v w _ hw
    refine ⟨?_, ?_, ?_⟩
    · intro t
      have h : HasDerivAt (fun s : ℝ => p + t • (v + s • w)) (t • ((1 : ℝ) • w)) 0 :=
        ((((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add v).const_smul t).const_add p
      rw [h.deriv, one_smul]
    · intro t
      have h : deriv (fun s : ℝ => s • w) = fun _ => w := by
        funext s
        rw [((hasDerivAt_id' s).smul_const w).deriv, one_smul]
      rw [h]
      simp
    · rintro ⟨X, hX, hA, hJ⟩
      obtain ⟨c, hc⟩ := affine_const hX hA
      have h0 := hJ 0
      have h1 := hJ 1
      rw [hc, zero_smul] at h0
      rw [hc, one_smul] at h1
      exact hw (h1.symm.trans h0)
