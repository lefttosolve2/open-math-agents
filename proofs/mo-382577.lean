import OMAStatements.S_mo_382577
import Mathlib.Tactic

open Set Filter
open scoped Topology

namespace D7Reeb382577
noncomputable section

abbrev Plane := ℝ × ℝ

def P (y : ℝ) : ℝ := 1-3*y
def Q (y : ℝ) : ℝ := y*(1-y)
def H (y : ℝ) : ℝ := y*(1-y)^2
def curve (c y : ℝ) : Plane := (Real.log (H y/c), y)
def along (c : ℝ) (ρ : Plane → ℝ) (y : ℝ) : ℝ := Q y * ρ (curve c y)

lemma Q_pos {y : ℝ} (hy : y ∈ Ioo 0 1) : 0 < Q y := by
  exact mul_pos hy.1 (sub_pos.mpr hy.2)

lemma H_pos {y : ℝ} (hy : y ∈ Ioo 0 1) : 0 < H y := by
  exact mul_pos hy.1 (sq_pos_of_pos (sub_pos.mpr hy.2))

lemma deriv_Q (y : ℝ) : HasDerivAt Q (1-2*y) y := by
  convert! (hasDerivAt_id y).mul ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)) using 1 <;>
    dsimp [Q] <;> ring

lemma deriv_H (y : ℝ) : HasDerivAt H ((1-y)*(1-3*y)) y := by
  convert! (hasDerivAt_id y).mul (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).pow 2) using 1 <;>
    dsimp [H] <;> ring

lemma deriv_curve {c y : ℝ} (hc : 0 < c) (hy : y ∈ Ioo 0 1) :
    HasDerivAt (curve c) (P y/Q y,1) y := by
  have hh := ((deriv_H y).div_const c).log (ne_of_gt (div_pos (H_pos hy) hc))
  have he : (((1-y)*(1-3*y))/c)/(H y/c) = P y/Q y := by
    dsimp [H,P,Q]
    field_simp [ne_of_gt hc, ne_of_gt hy.1, ne_of_gt (sub_pos.mpr hy.2)] <;> ring
  rw [he] at hh
  exact hh.prodMk (hasDerivAt_id y)

lemma deriv_along_zero (ρ : Plane → ℝ) (hρ : Differentiable ℝ ρ)
    (hdiv : ∀ z, fderiv ℝ ρ z (P z.2,Q z.2)+(1-2*z.2)*ρ z = 0)
    {c y : ℝ} (hc : 0 < c) (hy : y ∈ Ioo 0 1) :
    HasDerivAt (along c ρ) 0 y := by
  have hr := (hρ (curve c y)).hasFDerivAt.comp_hasDerivAt y (deriv_curve hc hy)
  have hd := (deriv_Q y).mul hr
  let L := fderiv ℝ ρ (curve c y)
  have hv : Q y • ((P y/Q y,1) : Plane) = (P y,Q y) := by
    ext
    · change Q y*(P y/Q y) = P y
      field_simp [ne_of_gt (Q_pos hy)]
    · change Q y*1 = Q y
      ring
  have hs : Q y * L (P y/Q y,1) = L (P y,Q y) := by
    calc
      _ = L (Q y • ((P y/Q y,1) : Plane)) := by simp only [map_smul, smul_eq_mul]
      _ = _ := by rw [hv]
  have hz : (1-2*y)*ρ (curve c y)+Q y*L (P y/Q y,1) = 0 := by
    rw [hs]
    simpa only [curve, L, Prod.snd, add_comm] using hdiv (curve c y)
  change HasDerivAt (along c ρ) ((1-2*y)*ρ (curve c y)+Q y*L (P y/Q y,1)) y at hd
  rw [hz] at hd
  exact hd

lemma along_eq (ρ : Plane → ℝ) (hρ : Differentiable ℝ ρ)
    (hdiv : ∀ z, fderiv ℝ ρ z (P z.2,Q z.2)+(1-2*z.2)*ρ z = 0)
    {c a b : ℝ} (hc : 0 < c) (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    along c ρ a = along c ρ b := by
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) 1).isPreconnected
    (fun y hy => (deriv_along_zero ρ hρ hdiv hc hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (deriv_along_zero ρ hρ hdiv hc hy).deriv) ha hb

def den (t : ℝ) : ℝ := 1+t+t^2
def leftY (t : ℝ) : ℝ := t^2/den t
def rightY (t : ℝ) : ℝ := 1/den t

lemma paired (ρ : Plane → ℝ) (hρ : Differentiable ℝ ρ)
    (hdiv : ∀ z, fderiv ℝ ρ z (P z.2,Q z.2)+(1-2*z.2)*ρ z = 0)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ρ (0,rightY t) = t*ρ (0,leftY t) := by
  have hD : 0 < den t := by dsimp [den]; nlinarith [ht.1, sq_nonneg t]
  have ha : leftY t ∈ Ioo 0 1 := by
    constructor
    · exact div_pos (sq_pos_of_pos ht.1) hD
    · apply (div_lt_iff₀ hD).mpr
      dsimp [den]
      nlinarith [ht.1]
  have hb : rightY t ∈ Ioo 0 1 := by
    constructor
    · exact div_pos zero_lt_one hD
    · apply (div_lt_iff₀ hD).mpr
      dsimp [den]
      nlinarith [ht.1]
  have hH : H (leftY t) = H (rightY t) := by
    dsimp [H,leftY,rightY]
    field_simp [ne_of_gt hD]
    dsimp [den]
    ring
  have hQ : Q (leftY t) = t*Q (rightY t) := by
    dsimp [Q,leftY,rightY]
    field_simp [ne_of_gt hD]
    dsimp [den]
    ring
  have hca : curve (H (leftY t)) (leftY t) = (0,leftY t) := by
    dsimp only [curve]
    rw [div_self (ne_of_gt (H_pos ha)), Real.log_one]
  have hcb : curve (H (leftY t)) (rightY t) = (0,rightY t) := by
    dsimp only [curve]
    rw [← hH, div_self (ne_of_gt (H_pos ha)), Real.log_one]
  have he := along_eq ρ hρ hdiv (H_pos ha) ha hb
  change Q (leftY t)*ρ (curve (H (leftY t)) (leftY t)) =
    Q (rightY t)*ρ (curve (H (leftY t)) (rightY t)) at he
  rw [hca,hcb,hQ] at he
  apply mul_left_cancel₀ (ne_of_gt (Q_pos hb))
  calc
    Q (rightY t)*ρ (0,rightY t) = (t*Q (rightY t))*ρ (0,leftY t) := he.symm
    _ = Q (rightY t)*(t*ρ (0,leftY t)) := by ring

lemma no_positive_density (ρ : Plane → ℝ) (hρ : Differentiable ℝ ρ)
    (hp : ∀ z, 0 < ρ z)
    (hdiv : ∀ z, fderiv ℝ ρ z (P z.2,Q z.2)+(1-2*z.2)*ρ z = 0) : False := by
  have ha : ContinuousAt leftY 0 := by unfold leftY den; fun_prop (disch := norm_num)
  have hb : ContinuousAt rightY 0 := by unfold rightY den; fun_prop (disch := norm_num)
  have hL : ContinuousAt (fun t => ρ (0,rightY t)) 0 :=
    hρ.continuous.continuousAt.comp (continuousAt_const.prodMk hb)
  have hR : ContinuousAt (fun t => t*ρ (0,leftY t)) 0 :=
    continuousAt_id.mul (hρ.continuous.continuousAt.comp (continuousAt_const.prodMk ha))
  have hLt : Tendsto (fun t => ρ (0,rightY t)) (𝓝[>] 0) (𝓝 (ρ (0,1))) := by
    simpa [rightY,den] using hL.tendsto.mono_left nhdsWithin_le_nhds
  have hRt : Tendsto (fun t => t*ρ (0,leftY t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hR.tendsto.mono_left nhdsWithin_le_nhds
  have he : (fun t => ρ (0,rightY t)) =ᶠ[𝓝[>] 0] (fun t => t*ρ (0,leftY t)) := by
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hlt] with t ht ht'
    exact paired ρ hρ hdiv ⟨ht,ht'⟩
  have hz : ρ (0,1) = 0 := tendsto_nhds_unique hLt ((tendsto_congr' he).mpr hRt)
  exact (ne_of_gt (hp (0,1))) hz

def PF (z : Plane) : ℝ := P z.2
def QF (z : Plane) : ℝ := Q z.2

lemma deriv_PF (z : Plane) :
    HasFDerivAt PF ((-3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have hc : HasFDerivAt (𝕜 := ℝ) (fun _ : Plane => (1 : ℝ)) 0 z := hasFDerivAt_const (𝕜 := ℝ) _ _
  convert! hc.sub (hs.const_mul 3) using 1 <;> ext v <;> simp [PF,P] <;> ring

lemma deriv_QF (z : Plane) :
    HasFDerivAt QF ((1-2*z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have hc : HasFDerivAt (𝕜 := ℝ) (fun _ : Plane => (1 : ℝ)) 0 z := hasFDerivAt_const (𝕜 := ℝ) _ _
  convert! hs.mul (hc.sub hs) using 1 <;> ext v <;> simp [QF,Q] <;> ring

lemma orthogonal (z : Plane) :
    fderiv ℝ PF z (1,0)*fderiv ℝ PF z (0,1)+
      fderiv ℝ QF z (1,0)*fderiv ℝ QF z (0,1) = 0 := by
  rw [(deriv_PF z).fderiv, (deriv_QF z).fderiv]
  simp

lemma nonsingular (z : Plane) : PF z ≠ 0 ∨ QF z ≠ 0 := by
  by_cases hp : PF z = 0
  · right
    have hy : z.2 = 1/3 := by dsimp [PF,P] at hp; linarith
    norm_num [QF,Q,hy]
  · exact Or.inl hp

lemma directional_of_div (ρ : Plane → ℝ) (hρ : Differentiable ℝ ρ)
    (hd : ∀ z, fderiv ℝ (fun w => ρ w*PF w) z (1,0)+
      fderiv ℝ (fun w => ρ w*QF w) z (0,1) = 0) :
    ∀ z, fderiv ℝ ρ z (P z.2,Q z.2)+(1-2*z.2)*ρ z = 0 := by
  intro z
  have hh := hd z
  rw [fderiv_fun_mul (hρ z) (deriv_PF z).differentiableAt,
    fderiv_fun_mul (hρ z) (deriv_QF z).differentiableAt,
    (deriv_PF z).fderiv, (deriv_QF z).fderiv] at hh
  have hs0 : (ContinuousLinearMap.snd ℝ ℝ ℝ) ((1,0) : Plane) = 0 := rfl
  have hs1 : (ContinuousLinearMap.snd ℝ ℝ ℝ) ((0,1) : Plane) = 1 := rfl
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    hs0, hs1, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add] at hh
  have hv : ((P z.2,Q z.2) : Plane) =
      P z.2 • ((1,0) : Plane)+Q z.2 • ((0,1) : Plane) := by
    ext <;> simp [smul_eq_mul]
  rw [hv, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  dsimp only [PF,QF] at hh
  nlinarith only [hh]

lemma whole : ¬ (∀ P Q : ℝ × ℝ → ℝ,
      (∀ k : ℕ, ContDiff ℝ k P ∧ ContDiff ℝ k Q) →
      (∀ z : ℝ × ℝ,
        fderiv ℝ P z (1,0)*fderiv ℝ P z (0,1)+
          fderiv ℝ Q z (1,0)*fderiv ℝ Q z (0,1) = 0) →
      let U : Set (ℝ × ℝ) := {z | P z ≠ 0 ∨ Q z ≠ 0}
      ∃ A B C : ℝ × ℝ → ℝ,
        (∀ k : ℕ, ContDiffOn ℝ k A U ∧ ContDiffOn ℝ k B U ∧ ContDiffOn ℝ k C U) ∧
        (∀ z ∈ U, 0 < A z ∧ 0 < A z*C z-(B z)^2) ∧
        (let ρ : ℝ × ℝ → ℝ := fun z => Real.sqrt (A z*C z-(B z)^2)
         ∀ z ∈ U,
           fderiv ℝ (fun w => ρ w*P w) z (1,0)+
             fderiv ℝ (fun w => ρ w*Q w) z (0,1) = 0)) := by
  intro h
  have hs : ∀ k : ℕ, ContDiff ℝ k PF ∧ ContDiff ℝ k QF := by
    intro k
    constructor
    · change ContDiff ℝ k (fun z : Plane => 1-3*z.2)
      fun_prop
    · change ContDiff ℝ k (fun z : Plane => z.2*(1-z.2))
      fun_prop
  obtain ⟨A,B,C,hsm,hpos,hdiv⟩ := h PF QF hs orthogonal
  have hU : {z : Plane | PF z ≠ 0 ∨ QF z ≠ 0} = univ := by
    ext z
    simp only [mem_setOf_eq, mem_univ, iff_true]
    exact nonsingular z
  rw [hU] at hsm hpos hdiv
  have hA : Differentiable ℝ A :=
    (contDiffOn_univ.mp (hsm 1).1).differentiable (by simp)
  have hB : Differentiable ℝ B :=
    (contDiffOn_univ.mp (hsm 1).2.1).differentiable (by simp)
  have hC : Differentiable ℝ C :=
    (contDiffOn_univ.mp (hsm 1).2.2).differentiable (by simp)
  let ρ : Plane → ℝ := fun z => Real.sqrt (A z*C z-(B z)^2)
  have hp : ∀ z, 0 < A z*C z-(B z)^2 := fun z => (hpos z (mem_univ z)).2
  have hrho : Differentiable ℝ ρ :=
    ((hA.mul hC).sub (hB.pow 2)).sqrt (fun z => ne_of_gt (hp z))
  have hrpos : ∀ z, 0 < ρ z := fun z => Real.sqrt_pos.mpr (hp z)
  have hd : ∀ z, fderiv ℝ (fun w => ρ w*PF w) z (1,0)+
      fderiv ℝ (fun w => ρ w*QF w) z (0,1) = 0 :=
    fun z => hdiv z (mem_univ z)
  exact no_positive_density ρ hrho hrpos (directional_of_div ρ hrho hd)

end
end D7Reeb382577

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382577.main) := D7Reeb382577.whole
