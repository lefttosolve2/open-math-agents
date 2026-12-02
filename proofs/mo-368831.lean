import OMAStatements.S_mo_368831
import Mathlib
open OMA.S_mo_368831
open Filter Topology
private abbrev F := coverY ∘ shear 1 ∘ coverZ
private noncomputable def D (p : V) : V →L[ℂ] V :=
 let x := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
 let yz := ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)
 let y := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp yz
 let z := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp yz
 x.prod (((p.2.1+p.2.1) • y).prod ((p.2.2+p.2.2) • z + p.1 • y + p.2.1 • x))
private lemma derivF (p : V) : fderiv ℂ F p = D p := by
  have hx := (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).hasFDerivAt (x := p)
  have hy := ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).hasFDerivAt (x := p)
  have hz := ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).hasFDerivAt (x := p)
  have h := hx.prodMk ((hy.mul hy).prodMk ((hz.mul hz).add (hx.mul hy)))
  convert h.fderiv using 1 <;> first | (congr 1; funext q; simp [F, coverY, shear, coverZ, pow_two]) | (ext q <;> simp [D] <;> ring)
private lemma coord (p q : V) : D p q = (q.1, (p.2.1+p.2.1)*q.2.1,(p.2.2+p.2.2)*q.2.2+p.1*q.2.1+p.2.1*q.1) := by simp [D]
private lemma rankpos (p : V) : 0 < rk F p := by
  unfold rk
  rw [derivF, Module.finrank_pos_iff]
  apply nontrivial_of_ne (⟨D p (1,0,0), ⟨_,rfl⟩⟩ : LinearMap.range (D p).toLinearMap) 0
  intro h
  have := congrArg (fun v : LinearMap.range (D p).toLinearMap => v.val.1) h
  simpa [coord] using this
private lemma rankzero : rk F 0 = 1 := by
  unfold rk
  rw [derivF]
  have h : LinearMap.range (D (0 : V)).toLinearMap = Submodule.span ℂ (Set.singleton ((1,0,0) : V)) := by
    ext v
    change _ ↔ v ∈ ℂ ∙ ((1,0,0) : V)
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨q,rfl⟩; exact ⟨q.1, by simp [coord]⟩
    · rintro ⟨c,rfl⟩; exact ⟨(c,0,0), by simp [coord]⟩
  rw [h]
  exact
    (finrank_span_singleton (K := ℂ) (v := ((1,0,0) : V)) (by norm_num))
private lemma isolated (p : V) (hp : rk F p = 1) : p = 0 := by
  unfold rk at hp
  rw [derivF] at hp
  let R := LinearMap.range (D p).toLinearMap
  let u : R := ⟨D p (1,0,0), ⟨_,rfl⟩⟩
  have hu : u ≠ 0 := by
    intro h; have := congrArg (fun v : R => v.val.1) h; simpa [u,coord] using this
  have allv := (finrank_eq_one_iff_of_nonzero u hu).mp hp
  have kill (q : V) (hq : q.1 = 0) : D p q = 0 := by
    have hm : (⟨D p q,⟨_,rfl⟩⟩ : R) ∈ ℂ ∙ u := by
      rw [allv]
      trivial
    obtain ⟨c,h⟩ := (Submodule.mem_span_singleton.mp hm)
    have e := congrArg (fun v : R => v.val.1) h
    simp [u,coord,hq] at e
    simpa [e] using congrArg Subtype.val h.symm
  have h := kill (0,1,0) rfl
  have k := kill (0,0,1) rfl
  simp [coord, Prod.ext_iff] at h k
  ext <;> simp_all <;> linear_combination (norm := ring_nf) h.1 / 2
private lemma sqproper : IsProperMap (fun z : ℂ => z^2) := by
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨by fun_prop, ?_⟩
  have hn : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop := by
    simpa only [Metric.cobounded_eq_cocompact] using
      (tendsto_norm_cobounded_atTop (E := ℂ))
  have hnorm : Tendsto (fun z : ℂ => ‖z^2‖) (cocompact ℂ) atTop := by
    simpa [norm_pow, Function.comp_def] using (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp hn
  simpa [Metric.cobounded_eq_cocompact] using
    (tendsto_norm_atTop_iff_cobounded.mp hnorm)
theorem OMA.solution : type_of% @OMA.S_mo_368831.main := by
  refine ⟨1,F,rfl,?_,rankpos _,?_,?_⟩
  · have hy : IsProperMap coverY := isProperMap_id.prodMap (sqproper.prodMap isProperMap_id)
    have hz : IsProperMap coverZ := isProperMap_id.prodMap (isProperMap_id.prodMap sqproper)
    let e : V ≃ₜ V := { toFun := shear 1, invFun := shear (-1), left_inv := by intro p; simp [shear], right_inv := by intro p; simp [shear], continuous_toFun := by unfold shear; fun_prop, continuous_invFun := by unfold shear; fun_prop }
    exact hy.comp (e.isProperMap.comp hz)
  · intro p; rw [rankzero]; exact rankpos p
  · have h : {p | rk F p = rk F 0} = {0} := by
      ext p; constructor
      · intro hp; exact isolated p (hp.trans rankzero)
      · rintro rfl; rfl
    simp [h,F,coverY,coverZ,shear]
