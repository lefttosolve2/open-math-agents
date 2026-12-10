import OMAStatements.S_mo_335730
import Mathlib

-- Problem: mo-335730
-- Upstream: https://mathoverflow.net/questions/335730
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_335730
open OMA.S_mo_335730

section General
variable (k A : Type) [Field k] [Ring A] [Algebra k A]
variable (T : Type) [AddCommGroup T] [Module A T] [Module k T] [IsScalarTower k A T]
variable {M₁ M₂ M₃ : Type}
  [AddCommGroup M₁] [Module A M₁] [Module k M₁] [IsScalarTower k A M₁]
  [AddCommGroup M₂] [Module A M₂] [Module k M₂] [IsScalarTower k A M₂]
  [AddCommGroup M₃] [Module A M₃] [Module k M₃] [IsScalarTower k A M₃]

theorem pre_exact (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃)
    (he : LinearMap.range f = LinearMap.ker g) (hg : Function.Surjective g) :
    LinearMap.range (homPrecomp k A T g) = LinearMap.ker (homPrecomp k A T f) := by
  ext h
  constructor
  · rintro ⟨l, rfl⟩
    apply LinearMap.mem_ker.mpr
    ext x
    have hx : g (f x) = 0 := LinearMap.mem_ker.mp (he ▸ LinearMap.mem_range_self f x)
    change l (g (f x)) = 0
    rw [hx, map_zero]
  · intro hh
    have hz : LinearMap.ker g ≤ LinearMap.ker h := by
      rw [← he]
      rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp hh) x
    let l := ((LinearMap.ker g).liftQ h hz).comp (g.quotKerEquivOfSurjective hg).symm.toLinearMap
    refine ⟨l, ?_⟩
    ext x
    change ((LinearMap.ker g).liftQ h hz) ((g.quotKerEquivOfSurjective hg).symm (g x)) = h x
    rw [← g.quotKerEquivOfSurjective_apply_mk hg x, LinearEquiv.symm_apply_apply]
    rfl

theorem dh_exact (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃)
    (he : LinearMap.range f = LinearMap.ker g) (hg : Function.Surjective g)
    (hf : Function.Surjective (homPrecomp k A T f)) :
    Function.Injective (DHom.map k A T f) ∧
    LinearMap.range (DHom.map k A T f) = LinearMap.ker (DHom.map k A T g) ∧
    Function.Surjective (DHom.map k A T g) := by
  change Function.Injective (homPrecomp k A T f).dualMap ∧
    LinearMap.range (homPrecomp k A T f).dualMap = LinearMap.ker (homPrecomp k A T g).dualMap ∧
    Function.Surjective (homPrecomp k A T g).dualMap
  refine ⟨LinearMap.dualMap_injective_of_surjective hf, ?_, ?_⟩
  · rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      LinearMap.ker_dualMap_eq_dualAnnihilator_range, pre_exact k A T f g he hg]
  · apply LinearMap.dualMap_surjective_of_injective
    intro l m hl
    ext x
    obtain ⟨y, rfl⟩ := hg x
    exact DFunLike.congr_fun hl y

noncomputable def dhPi (n : ℕ) :
    DHom k A T (Fin n → T) ≃ₗ[k] (Fin n → Module.Dual k (Module.End A T)) :=
  (LinearMap.lsum A (fun _ : Fin n => T) k).dualMap.trans
    (LinearMap.lsum k (fun _ : Fin n => Module.End A T) k).symm

theorem dhCoresol (X : Type) [AddCommGroup X] [Module A X] [Module k X] [IsScalarTower k A X]
    (h : InCoresol1 k A T X) :
    InDCoresol1 k (Module.End A T) (DHom k A T X) := by
  obtain ⟨n, m, f, g, _, he, hg, hf⟩ := h
  obtain ⟨hi, hfg, hs⟩ := dh_exact k A T f g he hg hf
  let e := dhPi k A T n
  let e' := dhPi k A T m
  refine ⟨n, m, e.toLinearMap.comp (DHom.map k A T f),
    e'.toLinearMap.comp ((DHom.map k A T g).comp e.symm.toLinearMap), e.injective.comp hi, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      apply LinearMap.mem_ker.mpr
      change e' (DHom.map k A T g (e.symm (e (DHom.map k A T f y)))) = 0
      rw [e.symm_apply_apply]
      have hmem : DHom.map k A T f y ∈ LinearMap.ker (DHom.map k A T g) :=
        hfg ▸ LinearMap.mem_range_self _ _
      rw [LinearMap.mem_ker.mp hmem, map_zero]
    · intro hx
      have hx' : (DHom.map k A T g) (e.symm x) = 0 := by
        apply e'.injective
        have hh := LinearMap.mem_ker.mp hx
        change e' (DHom.map k A T g (e.symm x)) = 0 at hh
        rw [map_zero]; exact hh
      obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (hfg.symm ▸ LinearMap.mem_ker.mpr hx')
      exact ⟨y, by change e (DHom.map k A T f y) = x; rw [hy, e.apply_symm_apply]⟩
  · exact e'.surjective.comp (hs.comp e.symm.surjective)

end General
end OMA.Aux_mo_335730

namespace OMA.Aux_mo_335730
open OMA.S_mo_335730

section Concrete
variable (k : Type) [Field k]

def mat (a b c : k) : T2 k :=
  ⟨Matrix.of ![![a, 0], ![b, c]], by rfl⟩

theorem mat00 (a b c : k) : (mat k a b c).1 0 0 = a := rfl
theorem mat01 (a b c : k) : (mat k a b c).1 0 1 = 0 := rfl
theorem mat10 (a b c : k) : (mat k a b c).1 1 0 = b := rfl
theorem mat11 (a b c : k) : (mat k a b c).1 1 1 = c := rfl

theorem tri_ext (M N : T2 k) (h0 : M.1 0 0 = N.1 0 0)
    (h1 : M.1 1 0 = N.1 1 0) (h2 : M.1 1 1 = N.1 1 1) : M = N := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h0
  · exact M.2.trans N.2.symm
  · exact h1
  · exact h2

theorem p_ext {p q : ModP k} (h0 : p.val 0 = q.val 0) (h1 : p.val 1 = q.val 1) : p = q := by
  cases p; cases q
  congr
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem s0_ext {s t : ModS0 k} (h : s.val = t.val) : s = t := by
  cases s; cases t; congr

theorem s1_ext {s t : ModS1 k} (h : s.val = t.val) : s = t := by
  cases s; cases t; congr

def pgen : ModP k := ⟨![1, 0]⟩
def sgen : ModS0 k := ⟨1⟩
def ugen : ModS1 k := ⟨1⟩
def pg : T_APR k := (pgen k, 0)
def sg : T_APR k := (0, sgen k)

theorem psmul0 (M : T2 k) (p : ModP k) :
    (M • p).val 0 = M.1 0 0 * p.val 0 := by
  change (M.1.mulVec p.val) 0 = _
  have h : M.1 0 1 = 0 := M.2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]

theorem psmul1 (M : T2 k) (p : ModP k) :
    (M • p).val 1 = M.1 1 0 * p.val 0 + M.1 1 1 * p.val 1 := by
  change (M.1.mulVec p.val) 1 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem ssmul (M : T2 k) (s : ModS0 k) : (M • s).val = M.1 0 0 * s.val := rfl
theorem usmul (M : T2 k) (s : ModS1 k) : (M • s).val = M.1 1 1 * s.val := rfl

theorem pgen0 : (pgen k).val 0 = 1 := rfl
theorem pgen1 : (pgen k).val 1 = 0 := rfl
theorem sgenval : (sgen k).val = 1 := rfl
theorem pzero (i : Fin 2) : (0 : ModP k).val i = 0 := rfl
theorem szero : (0 : ModS0 k).val = 0 := rfl
theorem uzero : (0 : ModS1 k).val = 0 := rfl
theorem padd (p q : ModP k) (i : Fin 2) : (p + q).val i = p.val i + q.val i := rfl
theorem sadd (s t : ModS0 k) : (s + t).val = s.val + t.val := rfl

theorem pg_fixed : mat k 1 0 0 • pg k = pg k := by
  apply Prod.ext
  · apply p_ext k <;> simp [pg, psmul0, psmul1, mat00, mat10, mat11, pgen0, pgen1]
  · simp [pg]

theorem sg_fixed : mat k 1 0 0 • sg k = sg k := by
  apply Prod.ext
  · simp [sg]
  · apply s0_ext k
    simp [sg, ssmul, mat00]

theorem sg_killed : mat k 0 1 0 • sg k = 0 := by
  apply Prod.ext
  · simp [sg]
  · apply s0_ext k
    simp [sg, ssmul, mat00, szero]

theorem gen_decomp (x : T_APR k) :
    mat k (x.1.val 0) (x.1.val 1) 0 • pg k + mat k x.2.val 0 0 • sg k = x := by
  apply Prod.ext
  · change (mat k _ _ _ • pgen k + mat k _ _ _ • (0 : ModP k)) = _
    apply p_ext k <;> simp [psmul0, psmul1, mat00, mat10, mat11, pgen0, pgen1]
  · change (mat k _ _ _ • (0 : ModS0 k) + mat k _ _ _ • sgen k) = _
    apply s0_ext k
    simp [ssmul, mat00, sgenval]

theorem end_pg1 (F : Module.End (T2 k) (T_APR k)) : (F (pg k)).1.val 1 = 0 := by
  have h : mat k 1 0 0 • F (pg k) = F (pg k) := by rw [← F.map_smul, pg_fixed]
  have hh := congrArg (fun x : T_APR k => x.1.val 1) h
  change (mat k 1 0 0 • (F (pg k)).1).val 1 = _ at hh
  simpa [psmul1, mat10, mat11] using hh.symm

theorem end_sg0 (F : Module.End (T2 k) (T_APR k)) : (F (sg k)).1.val 0 = 0 := by
  have h : mat k 0 1 0 • F (sg k) = 0 := by rw [← F.map_smul, sg_killed, map_zero]
  have hh := congrArg (fun x : T_APR k => x.1.val 1) h
  change (mat k 0 1 0 • (F (sg k)).1).val 1 = 0 at hh
  simpa [psmul1, mat10, mat11] using hh

theorem end_sg1 (F : Module.End (T2 k) (T_APR k)) : (F (sg k)).1.val 1 = 0 := by
  have h : mat k 1 0 0 • F (sg k) = F (sg k) := by rw [← F.map_smul, sg_fixed]
  have hh := congrArg (fun x : T_APR k => x.1.val 1) h
  change (mat k 1 0 0 • (F (sg k)).1).val 1 = _ at hh
  simpa [psmul1, mat10, mat11] using hh.symm

theorem end_coords (F : Module.End (T2 k) (T_APR k)) (x : T_APR k) :
    (F x).1.val 0 = x.1.val 0 * (F (pg k)).1.val 0 ∧
    (F x).1.val 1 = x.1.val 1 * (F (pg k)).1.val 0 ∧
    (F x).2.val = x.1.val 0 * (F (pg k)).2.val + x.2.val * (F (sg k)).2.val := by
  have h : F x = mat k (x.1.val 0) (x.1.val 1) 0 • F (pg k) + mat k x.2.val 0 0 • F (sg k) := by
    conv_lhs => rw [← gen_decomp k x]
    rw [map_add, map_smul, map_smul]
  constructor
  · have hh := congrArg (fun y : T_APR k => y.1.val 0) h
    change _ = (_ • (F (pg k)).1 + _ • (F (sg k)).1).val 0 at hh
    simpa [padd, psmul0, mat00, end_sg0] using hh
  · constructor
    · have hh := congrArg (fun y : T_APR k => y.1.val 1) h
      change _ = (_ • (F (pg k)).1 + _ • (F (sg k)).1).val 1 at hh
      simpa [padd, psmul1, mat10, mat11] using hh
    · have hh := congrArg (fun y : T_APR k => y.2.val) h
      change _ = (_ • (F (pg k)).2 + _ • (F (sg k)).2).val at hh
      simpa [sadd, ssmul, mat00] using hh

end Concrete
end OMA.Aux_mo_335730

namespace OMA.Aux_mo_335730
open OMA.S_mo_335730
section EndRing
variable (k : Type) [Field k]

def endToTri : Module.End (T2 k) (T_APR k) →+* T2 k where
  toFun F := mat k ((F (pg k)).1.val 0) (F (pg k)).2.val (F (sg k)).2.val
  map_one' := by
    apply tri_ext k <;> simp [mat00, mat10, mat11, pg, sg, pgen0, szero, sgenval]
  map_zero' := by
    apply tri_ext k <;> simp [mat00, mat10, mat11, pzero, szero]
  map_add' F G := by
    apply tri_ext k
    · change (mat k _ _ _).1 0 0 = (mat k _ _ _).1 0 0 + (mat k _ _ _).1 0 0
      simp [mat00, padd]
    · change (mat k _ _ _).1 1 0 = (mat k _ _ _).1 1 0 + (mat k _ _ _).1 1 0
      simp [mat10, sadd]
    · change (mat k _ _ _).1 1 1 = (mat k _ _ _).1 1 1 + (mat k _ _ _).1 1 1
      simp [mat11, sadd]
  map_mul' F G := by
    apply tri_ext k
    · change (mat k _ _ _).1 0 0 = (_ * _ : Matrix (Fin 2) (Fin 2) k) 0 0
      simp [mat00, mat01, Matrix.mul_apply, Fin.sum_univ_two]
      rw [(end_coords k F (G (pg k))).1]
      exact mul_comm _ _
    · change (mat k _ _ _).1 1 0 = (_ * _ : Matrix (Fin 2) (Fin 2) k) 1 0
      simp [mat00, mat10, mat11, Matrix.mul_apply, Fin.sum_univ_two]
      rw [(end_coords k F (G (pg k))).2.2]
      rw [mul_comm ((G (pg k)).1.val 0), mul_comm ((G (pg k)).2.val)]
    · change (mat k _ _ _).1 1 1 = (_ * _ : Matrix (Fin 2) (Fin 2) k) 1 1
      simp [mat01, mat10, mat11, Matrix.mul_apply, Fin.sum_univ_two]
      rw [(end_coords k F (G (sg k))).2.2, end_sg0 k G, zero_mul, zero_add]
      exact mul_comm _ _

theorem endToTri_inj : Function.Injective (endToTri k) := by
  intro F G h
  have h0 := congrArg (fun M : T2 k => M.1 0 0) h
  have h1 := congrArg (fun M : T2 k => M.1 1 0) h
  have h2 := congrArg (fun M : T2 k => M.1 1 1) h
  change (F (pg k)).1.val 0 = (G (pg k)).1.val 0 at h0
  change (F (pg k)).2.val = (G (pg k)).2.val at h1
  change (F (sg k)).2.val = (G (sg k)).2.val at h2
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · apply p_ext k
    · rw [(end_coords k F x).1, (end_coords k G x).1, h0]
    · rw [(end_coords k F x).2.1, (end_coords k G x).2.1, h0]
  · apply s0_ext k
    rw [(end_coords k F x).2.2, (end_coords k G x).2.2, h1, h2]

def endForm (a b c : k) : Module.End (T2 k) (T_APR k) :=
  (a • LinearMap.fst (T2 k) (ModP k) (ModS0 k)).prod
    (b • ((piP k).comp (LinearMap.fst (T2 k) (ModP k) (ModS0 k))) +
      c • LinearMap.snd (T2 k) (ModP k) (ModS0 k))

theorem endToTri_surj : Function.Surjective (endToTri k) := by
  intro M
  refine ⟨endForm k (M.1 0 0) (M.1 1 0) (M.1 1 1), ?_⟩
  apply tri_ext k
  · change M.1 0 0 * (pgen k).val 0 = M.1 0 0
    rw [pgen0, mul_one]
  · change M.1 1 0 * (pgen k).val 0 + M.1 1 1 * (0 : ModS0 k).val = M.1 1 0
    simp [pgen0, szero]
  · change M.1 1 0 * (0 : ModP k).val 0 + M.1 1 1 * (sgen k).val = M.1 1 1
    simp [pzero, sgenval]

theorem end_equiv : Nonempty (Module.End (T2 k) (T_APR k) ≃+* T2 k) :=
  ⟨RingEquiv.ofBijective (endToTri k) ⟨endToTri_inj k, endToTri_surj k⟩⟩

theorem iota_inj : Function.Injective (iotaP k) := by
  intro x y h
  apply s1_ext k
  exact congrArg (fun p : ModP k => p.val 1) h

theorem iota_exact : LinearMap.range (iotaP k) = LinearMap.ker (piP k) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact LinearMap.mem_ker.mpr rfl
  · intro hx
    refine ⟨⟨x.val 1⟩, ?_⟩
    apply p_ext k
    · have h := congrArg ModS0.val (LinearMap.mem_ker.mp hx)
      exact h.symm
    · rfl

theorem pi_surj : Function.Surjective (piP k) := by
  intro x
  exact ⟨⟨![x.val, 0]⟩, by cases x; rfl⟩

theorem ugen_fixed : mat k 0 0 1 • ugen k = ugen k := by
  apply s1_ext k
  simp [usmul, mat11]

theorem ugen_decomp (x : ModS1 k) : mat k 0 0 x.val • ugen k = x := by
  apply s1_ext k
  simp [usmul, mat11, ugen]

theorem suHom_surj : Function.Surjective (homPrecomp k (T2 k) (T_APR k) (iotaP k)) := by
  intro f
  have h : mat k 0 0 1 • f (ugen k) = f (ugen k) := by rw [← f.map_smul, ugen_fixed]
  have h0 := congrArg (fun y : T_APR k => y.1.val 0) h
  change (mat k 0 0 1 • (f (ugen k)).1).val 0 = _ at h0
  have hz0 : (f (ugen k)).1.val 0 = 0 := by simpa [psmul0, mat00] using h0.symm
  have h1 := congrArg (fun y : T_APR k => y.2.val) h
  change (mat k 0 0 1 • (f (ugen k)).2).val = _ at h1
  have hz1 : (f (ugen k)).2.val = 0 := by simpa [ssmul, mat00] using h1.symm
  let d := (f (ugen k)).1.val 1
  refine ⟨d • LinearMap.inl (T2 k) (ModP k) (ModS0 k), ?_⟩
  ext x : 1
  have hfx : f x = mat k 0 0 x.val • f (ugen k) := by
    conv_lhs => rw [← ugen_decomp k x]
    rw [map_smul]
  change (d • LinearMap.inl (T2 k) (ModP k) (ModS0 k)) (iotaP k x) = f x
  rw [hfx]
  apply Prod.ext
  · apply p_ext k
    · change d * 0 = (mat k 0 0 x.val • (f (ugen k)).1).val 0
      simp [psmul0, mat00]
    · change d * x.val = (mat k 0 0 x.val • (f (ugen k)).1).val 1
      simp [psmul1, mat10, mat11, d, mul_comm]
  · apply s0_ext k
    change d * 0 = (mat k 0 0 x.val • (f (ugen k)).2).val
    simp [ssmul, mat00]

theorem suHom_not_surj : ¬ Function.Surjective (homPrecomp k (T2 k) (ModS1 k) (iotaP k)) := by
  intro h
  obtain ⟨f, hf⟩ := h LinearMap.id
  have hi : iotaP k (ugen k) = mat k 0 1 0 • pgen k := by
    apply p_ext k
    · change 0 = _
      simp [psmul0, mat00]
    · change 1 = _
      simp [psmul1, mat10, mat11, pgen0]
  have hh := DFunLike.congr_fun hf (ugen k)
  change f (iotaP k (ugen k)) = ugen k at hh
  rw [hi, map_smul] at hh
  have hc := congrArg ModS1.val hh
  change (mat k 0 1 0 • f (pgen k)).val = 1 at hc
  simp [usmul, mat11] at hc

end EndRing
end OMA.Aux_mo_335730

open OMA.S_mo_335730 OMA.Aux_mo_335730 in
theorem OMA.solution : type_of% @OMA.S_mo_335730.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k A _ _ _ T _ _ _ _
    refine ⟨?_, ?_, ?_⟩
    · intro M _ _ _ _
      rfl
    · intro M₁ M₂ M₃ _ _ _ _ _ _ _ _ _ _ _ _ f g
      rfl
    · intro M₁ M₂ M₃ _ _ _ _ _ _ _ _ _ _ _ _ f g _ he hg hf
      exact dh_exact k A T f g he hg hf
  · intro k A _ _ _ T _ _ _ _
    exact ⟨fun n => ⟨dhPi k A T n⟩, fun X _ _ _ _ => dhCoresol k A T X⟩
  · intro k _
    obtain ⟨hi, he, hs⟩ :=
      dh_exact k (T2 k) (T_APR k) (iotaP k) (piP k) (iota_exact k) (pi_surj k) (suHom_surj k)
    exact ⟨iota_inj k, iota_exact k, pi_surj k, end_equiv k, suHom_surj k,
      hi, he, hs, suHom_not_surj k⟩
