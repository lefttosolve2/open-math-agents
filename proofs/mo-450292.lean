import OMAStatements.S_mo_450292
import Mathlib

-- Problem: mo-450292
-- Upstream: https://mathoverflow.net/questions/450292
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_450292
open scoped TensorProduct
namespace OMA.Aux_mo_450292

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  (H : BialgebraR R M) (f : M →ₗ[R] M)

def F := TensorProduct.map f (LinearMap.id : M →ₗ[R] M) +
  TensorProduct.map (LinearMap.id : M →ₗ[R] M) f

lemma dm (x y : M) : (gsDiff1 H f).1 x y =
    f (H.mul x y) - H.mul x (f y) - H.mul (f x) y := rfl
lemma dc (x : M) : (gsDiff1 H f).2 x = F f (H.comul x) - H.comul (f x) := rfl

lemma tm (m n : M →ₗ[R] M →ₗ[R] M) (a b c d : M) :
    tensorMul m n (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = m a c ⊗ₜ[R] n b d := rfl

lemma deriv (u v : M ⊗[R] M) :
    F f (tensorMul H.mul H.mul u v) =
    tensorMul H.mul H.mul u (F f v) + tensorMul H.mul H.mul (F f u) v +
    tensorMul (gsDiff1 H f).1 H.mul u v + tensorMul H.mul (gsDiff1 H f).1 u v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]; abel
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [map_add, hc, hd]; abel
    | tmul c d =>
      simp only [F, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        map_add, tm, dm, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel

lemma mix (x y : M) : mixedDiff2 H (gsDiff1 H f) x y = 0 := by
  simp only [mixedDiff2, LinearMap.coe_mk, AddHom.coe_mk, dm, dc, map_sub,
    LinearMap.sub_apply, H.bialg_compat, deriv]
  abel

def G : Module.End R (M ⊗[R] (M ⊗[R] M)) :=
  TensorProduct.map f LinearMap.id + TensorProduct.map LinearMap.id (F f)

lemma left (u : M ⊗[R] M) :
    TensorProduct.assoc R M M M
      (TensorProduct.map H.comul LinearMap.id (F f u) +
       TensorProduct.map (gsDiff1 H f).2 LinearMap.id u) =
    G f (TensorProduct.assoc R M M M (TensorProduct.map H.comul LinearMap.id u)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, ← ha, ← hb]; abel
  | tmul a b =>
    simp only [F, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      map_add, dc, TensorProduct.sub_tmul, map_sub]
    generalize H.comul a = v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      simp only [G, F, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, TensorProduct.assoc_tmul]
      abel
    | add c d hc hd =>
      simp only [map_add, TensorProduct.add_tmul] at hc hd ⊢
      rw [← hc, ← hd]; abel

lemma right (u : M ⊗[R] M) :
    TensorProduct.map LinearMap.id H.comul (F f u) +
    TensorProduct.map LinearMap.id (gsDiff1 H f).2 u =
    G f (TensorProduct.map LinearMap.id H.comul u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ← ha, ← hb]; abel
  | tmul a b =>
    simp only [G, F, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      map_add, dc, TensorProduct.tmul_sub, TensorProduct.tmul_add]
    abel

lemma cart (x : M) : cartierDiff2 H (gsDiff1 H f).2 x = 0 := by
  have h := left H f (H.comul x)
  rw [H.comul_coassoc, ← right H f, map_add] at h
  simp only [cartierDiff2, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
    LinearEquiv.coe_coe, dc, map_sub, map_add, H.comul_coassoc]
  rw [sub_add_eq_add_sub, sub_add_eq_add_sub, h]
  abel

lemma complex : gsDiff2 H (gsDiff1 H f) = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change hochschildDiff2 H (gsDiff1 H f).1 = 0
    ext x y z
    simp only [hochschildDiff2, LinearMap.coe_mk, AddHom.coe_mk, dm, map_sub,
      LinearMap.sub_apply, H.mul_assoc, LinearMap.zero_apply]
    abel
  · exact LinearMap.ext fun x => LinearMap.ext fun y => mix H f x y
  · exact LinearMap.ext fun x => cart H f x

lemma transfer {A : Type} [AddCommGroup A] {a b c d : A}
    (h : a = b) (e : c - d = a - b) : c = d := by
  exact sub_eq_zero.mp (e.trans (sub_eq_zero.mpr h))

lemma classify (m : M →ₗ[R] M →ₗ[R] M) (D : M →ₗ[R] M ⊗[R] M) :
    IsFirstOrderBialgDef H m D ↔ (m,D) ∈ LinearMap.ker (gsDiff2 H) := by
  rw [LinearMap.mem_ker]
  change _ ↔ (hochschildDiff2 H m, mixedDiff2 H (m,D), cartierDiff2 H D) =
    (0,0,0)
  simp only [IsFirstOrderBialgDef, Prod.mk.injEq, H.mul_assoc, H.comul_coassoc,
    H.bialg_compat, true_and, map_add, LinearMap.add_apply]
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨?_,?_,?_⟩
    · ext x y z
      apply transfer (a (x,0) (y,0) (z,0)).symm
      simp only [hochschildDiff2, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
      abel
    · ext x y
      apply transfer (c (x,0) (y,0))
      simp only [mixedDiff2, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
      abel
    · ext x
      apply transfer (b (x,0))
      simp only [cartierDiff2, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
        LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe, map_add,
        LinearMap.zero_apply]
      abel
  · rintro ⟨a,c,b⟩
    refine ⟨?_,?_,?_⟩
    · intro x y z
      symm
      apply transfer (DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun a x.1) y.1) z.1)
      simp only [hochschildDiff2, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
      abel
    · intro x
      apply transfer (DFunLike.congr_fun b x.1)
      simp only [cartierDiff2, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
        LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe, map_add,
        LinearMap.zero_apply]
      abel
    · intro x y
      apply transfer (DFunLike.congr_fun (DFunLike.congr_fun c x.1) y.1)
      simp only [mixedDiff2, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
      abel

lemma gaugeCriterion (d e : (M →ₗ[R] M →ₗ[R] M) × (M →ₗ[R] M ⊗[R] M)) :
    AreGaugeEquiv H d e ↔ e - d ∈ LinearMap.range (gsDiff1 H) := by
  simp only [AreGaugeEquiv, Prod.mk.injEq, true_and, map_add, LinearMap.add_apply,
    LinearMap.mem_range]
  apply exists_congr
  intro g
  rw [Prod.ext_iff]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · ext x y
      apply transfer (a (x,0) (y,0))
      simp only [dm, Prod.fst_sub, LinearMap.sub_apply]
      abel
    · ext x
      apply transfer (b (x,0))
      simp only [dc, F, LinearMap.add_apply, Prod.snd_sub, LinearMap.sub_apply]
      abel
  · rintro ⟨a,b⟩
    constructor
    · intro x y
      apply transfer (DFunLike.congr_fun (DFunLike.congr_fun a x.1) y.1)
      simp only [dm, Prod.fst_sub, LinearMap.sub_apply]
      abel
    · intro x
      apply transfer (DFunLike.congr_fun b x.1)
      simp only [dc, F, LinearMap.add_apply, Prod.snd_sub, LinearMap.sub_apply]
      abel

def trivialB (R : Type) [CommRing R] : BialgebraR R R where
  mul := 0
  comul := 0
  mul_assoc := by simp
  comul_coassoc := by simp
  bialg_compat := by simp

lemma witness [Nontrivial R] :
    ∃ D : R →ₗ[R] R ⊗[R] R, IsFirstOrderBialgDef (trivialB R) 0 D ∧
      ¬ AreGaugeEquiv (trivialB R) (0,0) (0,D) := by
  let D := (TensorProduct.lid R R).symm.toLinearMap
  refine ⟨D, ?_, ?_⟩
  · have hz : TensorProduct.map (0 : R →ₗ[R] R ⊗[R] R) (LinearMap.id : R →ₗ[R] R) = 0 := by
      apply TensorProduct.ext'
      intros
      simp
    have hz' : TensorProduct.map (LinearMap.id : R →ₗ[R] R) (0 : R →ₗ[R] R ⊗[R] R) = 0 := by
      apply TensorProduct.ext'
      intros
      simp
    simp [IsFirstOrderBialgDef, trivialB, hz, hz']
  · rw [gaugeCriterion]
    rintro ⟨g,h⟩
    have k := DFunLike.congr_fun (congrArg Prod.snd h) 1
    simp only [dc, trivialB, LinearMap.zero_apply, map_zero, sub_zero, Prod.snd_sub] at k
    have t := congrArg (TensorProduct.lid R R) k
    simp [D] at t

end OMA.Aux_mo_450292
open OMA.Aux_mo_450292

theorem OMA.solution : type_of% @OMA.S_mo_450292.main := by
  refine ⟨fun _ _ _ _ _ H f => complex H f, fun _ _ _ _ _ H => classify H,
    fun _ _ _ _ _ H => gaugeCriterion H, ?_, ?_⟩
  · intro R M _ _ _ H d e
    rw [Subtype.ext_iff, eq_comm, gaugeCriterion]
    exact Submodule.Quotient.eq _
  · intro R _ _
    obtain ⟨D,h⟩ := witness (R := R)
    exact ⟨R, inferInstance, inferInstance, trivialB R, D, h⟩
