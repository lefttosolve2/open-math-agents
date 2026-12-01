import OMAStatements.S_mo_376079
import Mathlib
namespace OMA.S_mo_376079
variable {p : ℕ} [hp : Fact p.Prime]
private noncomputable def deg (g : G p) : ℤ := Padic.valuation (Matrix.GeneralLinearGroup.det g : ℚ_[p])
private lemma deg_mul (a b : G p) : deg (a*b) = deg a + deg b := by
  simp only [deg, map_mul, Units.val_mul]; apply Padic.valuation_mul <;> exact Units.ne_zero _
private lemma deg_inv (a : G p) : deg a⁻¹ = -deg a := by
  have h := deg_mul a⁻¹ a
  simp [deg, Padic.valuation_one] at h ⊢
private lemma deg_nn {a : G p} (h : a ∈ K p) : 0 ≤ deg a := by
  obtain ⟨b,rfl⟩ := h
  change 0 ≤ Padic.valuation (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (b.val)).det)
  rw [← RingHom.map_det]
  change 0 ≤ Padic.valuation ((b.val.det : ℤ_[p]) : ℚ_[p])
  rw [PadicInt.valuation_coe]; positivity
private noncomputable def ht : Cosets p → ℤ := Quotient.lift deg (by
  intro a b hab
  have h := QuotientGroup.leftRel_apply.mp hab
  have h1 := deg_nn h
  have h2 := deg_nn ((K p).inv_mem h)
  rw [deg_inv] at h2
  rw [deg_mul, deg_inv] at h1 h2
  omega)
private lemma ht_act (a : G p) (x : Cosets p) : ht (a • x) = deg a + ht x := by
  induction x using QuotientGroup.induction_on with | H b => exact deg_mul a b
private noncomputable def pu : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
private noncomputable def z : G p := Matrix.GeneralLinearGroup.scalar _ pu
private lemma deg_z : deg (z : G p) = 2 := by
  simp [deg, z, Matrix.GeneralLinearGroup.det_scalar, Padic.valuation_pow, pu]
private lemma zc (a : G p) : Commute z a := by
  apply Units.ext
  exact Matrix.scalar_comm _ (Commute.all _) _
private lemma deg_zpow (n : ℕ) : deg ((z : G p)^n) = 2*(n : ℤ) := by
  induction n with
  | zero => simp [deg, Padic.valuation_one]
  | succ n ih => rw [pow_succ, deg_mul, ih, deg_z]; push_cast; ring
variable {k : Type*} [Field k]
private lemma trans_val (a : G p) (w : Cosets p →₀ k) (x : Cosets p) :
    translate a w (a • x) = w x := Finsupp.mapDomain_apply (MulAction.injective a) w x
private lemma trans_mul (a b : G p) (w : Cosets p →₀ k) :
    translate a (translate b w) = translate (a*b) w := by
  simp only [translate, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp, Function.comp_def, mul_smul]
private noncomputable def diff (a : G p) : (Cosets p →₀ k) →ₗ[k] (Cosets p →₀ k) := translate a - LinearMap.id
private lemma wide (a : G p) (ha : 0 < deg a) (w : Cosets p →₀ k) (hw : w ≠ 0) :
    ∃ x ∈ (diff a w).support, ∃ y ∈ (diff a w).support, deg a ≤ ht y - ht x := by
  classical
  have h := Finsupp.support_nonempty_iff.mpr hw
  obtain ⟨x,hx,hmin⟩ := w.support.exists_min_image ht h
  obtain ⟨y,hy,hmax⟩ := w.support.exists_max_image ht h
  have h0 : w (a⁻¹ • x) = 0 := by
    by_contra hn
    have := hmin _ (Finsupp.mem_support_iff.mpr hn)
    rw [ht_act, deg_inv] at this
    omega
  have h1 : w (a • y) = 0 := by
    by_contra hn
    have := hmax _ (Finsupp.mem_support_iff.mpr hn)
    rw [ht_act] at this
    omega
  have h2 := trans_val a w (a⁻¹ • x)
  simp only [smul_inv_smul, h0] at h2
  refine ⟨x, ?_, a • y, ?_, ?_⟩
  · apply Finsupp.mem_support_iff.mpr
    change translate a w x - w x ≠ 0
    simpa [h2] using Finsupp.mem_support_iff.mp hx
  · apply Finsupp.mem_support_iff.mpr
    change translate a w (a • y) - w (a • y) ≠ 0
    simpa [trans_val, h1] using Finsupp.mem_support_iff.mp hy
  · rw [ht_act]; have := hmin y hy; omega
end OMA.S_mo_376079
open OMA.S_mo_376079 in
 theorem OMA.solution : type_of% @OMA.S_mo_376079.main := by
  intro p hp k hk hc
  classical
  rintro ⟨W,hW,hn,hi⟩
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have h := Finsupp.support_nonempty_iff.mpr hv'
  obtain ⟨x,hx,hmin⟩ := v.support.exists_min_image ht h
  obtain ⟨y,hy,hmax⟩ := v.support.exists_max_image ht h
  let n := (ht y - ht x).toNat + 1
  let a := (z : G p)^n
  have hdeg : deg a = 2*(n : ℤ) := deg_zpow n
  have ha : 0 < deg a := by dsimp [n] at hdeg; omega
  have hlarge : ht y - ht x < deg a := by dsimp [n] at hdeg; omega
  let U := W.map (diff a)
  have hs : stable U := by
    rintro g _ ⟨w,hw,rfl⟩
    refine ⟨OMA.S_mo_376079.translate g w, hW g w hw, ?_⟩
    change OMA.S_mo_376079.translate a (OMA.S_mo_376079.translate g w) - OMA.S_mo_376079.translate g w = OMA.S_mo_376079.translate g (OMA.S_mo_376079.translate a w - w)
    rw [map_sub,trans_mul,trans_mul, ((zc g).pow_left n).eq]
  have hle : U ≤ W := by
    rintro _ ⟨w,hw,rfl⟩; exact W.sub_mem (hW a w hw) hw
  rcases hi U hs hle with hbot | heq
  · have hvU : diff a v ∈ U := ⟨v,hv,rfl⟩
    rw [hbot,Submodule.mem_bot] at hvU
    obtain ⟨t,ht',_⟩ := wide a ha v hv'
    simp [hvU] at ht'
  · have hvU : v ∈ U := heq ▸ hv
    obtain ⟨w,hw,rfl⟩ := hvU
    have hw' : w ≠ 0 := by rintro rfl; simp at hv'
    obtain ⟨i,hi',j,hj',hij⟩ := wide a ha w hw'
    have := hmin i hi'
    have := hmax j hj'
    omega