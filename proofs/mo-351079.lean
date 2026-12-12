import OMAStatements.S_mo_351079
import Mathlib
-- Credit: @pankajarm

namespace OMA.X172W2C
open OMA.S_mo_351079

section Inst
variable (K : CRing)

theorem cr_add_zero (a : K.carrier) : K.add a K.zero = a := by rw [K.add_comm, K.zero_add]
theorem cr_mul_one (a : K.carrier) : K.mul a K.one = a := by rw [K.mul_comm, K.one_mul]
theorem cr_right_distrib (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
theorem cr_add_left_cancel {a b c : K.carrier} (h : K.add a b = K.add a c) : b = c := by
  have h2 := congrArg (K.add (K.neg a)) h
  rwa [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h2
theorem cr_mul_zero (a : K.carrier) : K.mul a K.zero = K.zero := by
  apply cr_add_left_cancel K (a := K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, cr_add_zero]
theorem cr_zero_mul (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, cr_mul_zero]
end Inst

instance crZero (K : CRing) : Zero K.carrier := ⟨K.zero⟩
instance crOne (K : CRing) : One K.carrier := ⟨K.one⟩
instance crAdd (K : CRing) : Add K.carrier := ⟨K.add⟩
instance crMul (K : CRing) : Mul K.carrier := ⟨K.mul⟩
instance crNeg (K : CRing) : Neg K.carrier := ⟨K.neg⟩
instance crSub (K : CRing) : Sub K.carrier := ⟨fun a b => K.add a (K.neg b)⟩
instance crNatCast (K : CRing) : NatCast K.carrier := ⟨natCast K⟩
instance crNSMul (K : CRing) : SMul ℕ K.carrier := ⟨nsmulRec⟩
instance crZSMul (K : CRing) : SMul ℤ K.carrier := ⟨zsmulRec⟩

instance crCommRing (K : CRing) : CommRing K.carrier where
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := cr_add_zero K
  add_comm := K.add_comm
  neg_add_cancel := K.add_left_neg
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := cr_mul_one K
  left_distrib := K.left_distrib
  right_distrib := cr_right_distrib K
  zero_mul := cr_zero_mul K
  mul_zero := cr_mul_zero K
  mul_comm := K.mul_comm
  natCast_zero := rfl
  natCast_succ := fun _ => rfl
  nsmul := fun k x => nsmulRec k x
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := fun k x => zsmulRec (fun k x => nsmulRec k x) k x
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub_eq_add_neg := fun _ _ => rfl

theorem km_add_zero {K : CRing} (M : KMod K) (x : M.carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

instance kmZero {K : CRing} (M : KMod K) : Zero M.carrier := ⟨M.zero⟩
instance kmAdd {K : CRing} (M : KMod K) : Add M.carrier := ⟨M.add⟩
instance kmNeg {K : CRing} (M : KMod K) : Neg M.carrier := ⟨M.neg⟩
instance kmSub {K : CRing} (M : KMod K) : Sub M.carrier := ⟨fun a b => M.add a (M.neg b)⟩

instance kmAddCommGroup {K : CRing} (M : KMod K) : AddCommGroup M.carrier where
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := km_add_zero M
  add_comm := M.add_comm
  neg_add_cancel := M.add_left_neg
  nsmul := fun k x => nsmulRec k x
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := fun k x => zsmulRec (fun k x => nsmulRec k x) k x
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub_eq_add_neg := fun _ _ => rfl

instance kmModule {K : CRing} (M : KMod K) : Module K.carrier M.carrier where
  smul := M.smul
  one_smul := M.one_smul
  mul_smul := M.mul_smul
  smul_add := M.smul_add
  add_smul := M.add_smul
  smul_zero := fun r => by
    have h := M.smul_add r M.zero M.zero
    rw [M.zero_add] at h
    have h' : (M.smul r M.zero : M.carrier) + M.smul r M.zero = M.smul r M.zero + 0 := by
      rw [add_zero]; exact h.symm
    exact add_left_cancel h'
  zero_smul := fun x => by
    have h := M.add_smul K.zero K.zero x
    rw [K.zero_add] at h
    have h' : (M.smul K.zero x : M.carrier) + M.smul K.zero x = M.smul K.zero x + 0 := by
      rw [add_zero]; exact h.symm
    exact add_left_cancel h'

@[simp] theorem k_add (K : CRing) (a b : K.carrier) : K.add a b = a + b := rfl
@[simp] theorem k_mul (K : CRing) (a b : K.carrier) : K.mul a b = a * b := rfl
@[simp] theorem k_neg (K : CRing) (a : K.carrier) : K.neg a = -a := rfl
@[simp] theorem k_zero (K : CRing) : K.zero = 0 := rfl
@[simp] theorem k_one (K : CRing) : K.one = 1 := rfl
@[simp] theorem m_add {K : CRing} (M : KMod K) (a b : M.carrier) : M.add a b = a + b := rfl
@[simp] theorem m_smul {K : CRing} (M : KMod K) (c : K.carrier) (a : M.carrier) :
    M.smul c a = c • a := rfl
@[simp] theorem m_neg {K : CRing} (M : KMod K) (a : M.carrier) : M.neg a = -a := rfl
@[simp] theorem m_zero {K : CRing} (M : KMod K) : M.zero = 0 := rfl

theorem ringSum_eq (K : CRing) : ∀ (n : ℕ) (f : Fin n → K.carrier), ringSumFin K n f = ∑ i, f i
  | 0, f => by rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | n + 1, f => by rw [Fin.sum_univ_castSucc, ← ringSum_eq K n]; rfl

theorem modSum_eq {K : CRing} (M : KMod K) :
    ∀ (n : ℕ) (f : Fin n → M.carrier), modSumFin M n f = ∑ i, f i
  | 0, f => by rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | n + 1, f => by rw [Fin.sum_univ_castSucc, ← modSum_eq M n]; rfl

section Gen
variable {m n : ℕ} {G : FinGrp m} {K : CRing}

theorem g_inv_mul_left (G : FinGrp m) (b x : Fin m) : G.mul (G.inv b) (G.mul b x) = x := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

theorem g_mul_inv_left (G : FinGrp m) (b x : Fin m) : G.mul b (G.mul (G.inv b) x) = x := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

theorem g_bij (G : FinGrp m) (b : Fin m) : Function.Bijective (G.mul b) := by
  constructor
  · intro x y h
    have := congrArg (G.mul (G.inv b)) h
    rwa [g_inv_mul_left, g_inv_mul_left] at this
  · intro y; exact ⟨G.mul (G.inv b) y, g_mul_inv_left G b y⟩

theorem mat_mul' (ρ : GRep G K n) (a b : Fin m) (i j : Fin n) :
    ρ.mat (G.mul a b) i j = ∑ t, ρ.mat a i t * ρ.mat b t j := by
  rw [ρ.mat_mul, ringSum_eq]; rfl

theorem mat_one' (ρ : GRep G K n) (i j : Fin n) :
    ρ.mat G.one i j = if i = j then 1 else 0 := by
  rw [ρ.mat_one]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg (fun h' => h (Fin.ext h')), if_neg h]; rfl

/-- matrix action on vectors of module elements -/
def ractL (ρ : GRep G K n) (M : Type) [AddCommGroup M] [Module K.carrier M] (a : Fin m) :
    (Fin n → M) →ₗ[K.carrier] (Fin n → M) where
  toFun φ := fun i => ∑ j, ρ.mat a i j • φ j
  map_add' φ ψ := by
    funext i; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul, mul_comm]

theorem ractL_apply (ρ : GRep G K n) (M : Type) [AddCommGroup M] [Module K.carrier M]
    (a : Fin m) (φ : Fin n → M) (i : Fin n) : ractL ρ M a φ i = ∑ j, ρ.mat a i j • φ j := rfl

theorem ractL_mul (ρ : GRep G K n) (M : Type) [AddCommGroup M] [Module K.carrier M]
    (a b : Fin m) (φ : Fin n → M) :
    ractL ρ M (G.mul a b) φ = ractL ρ M a (ractL ρ M b φ) := by
  funext i
  simp only [ractL_apply, mat_mul', Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem ractL_one (ρ : GRep G K n) (M : Type) [AddCommGroup M] [Module K.carrier M]
    (φ : Fin n → M) : ractL ρ M G.one φ = φ := by
  funext i
  simp only [ractL_apply, mat_one', ite_smul, one_smul, zero_smul]
  simp

theorem ractL_comm (ρ : GRep G K n) {M N : Type} [AddCommGroup M] [Module K.carrier M]
    [AddCommGroup N] [Module K.carrier N] (f : M →ₗ[K.carrier] N) (a : Fin m)
    (φ : Fin n → M) : f.compLeft (Fin n) (ractL ρ M a φ) = ractL ρ N a (f.compLeft (Fin n) φ) := by
  funext i
  show f (∑ j, ρ.mat a i j • φ j) = ∑ j, ρ.mat a i j • f (φ j)
  simp [map_sum, map_smul]

theorem ractL_inv (ρ : GRep G K n) (M : Type) [AddCommGroup M] [Module K.carrier M]
    (a : Fin m) (φ : Fin n → M) : ractL ρ M a (ractL ρ M (G.inv a) φ) = φ := by
  rw [← ractL_mul, G.mul_inv, ractL_one]

end Gen

section Cx
variable {m n : ℕ} {G : FinGrp m} {K : CRing} (C : GCochain G K) (ρ : GRep G K n)

def actL (r : ℕ) (a : Fin m) : (C.obj r).carrier →ₗ[K.carrier] (C.obj r).carrier where
  toFun := (C.gAct r).act a
  map_add' := (C.gAct r).act_add a
  map_smul' := (C.gAct r).act_smul a

def dL (r : ℕ) : (C.obj r).carrier →ₗ[K.carrier] (C.obj (r + 1)).carrier where
  toFun := C.d r
  map_add' := C.d_add r
  map_smul' := C.d_smul r

def pullL (C : GCochain G K) (n : ℕ) (r : ℕ) (a : Fin m) := (actL C r a).compLeft (Fin n)

def diffL (C : GCochain G K) (n : ℕ) (r : ℕ) := (dL C r).compLeft (Fin n)

theorem pullL_apply (r : ℕ) (a : Fin m) (φ : Fin n → (C.obj r).carrier) (i : Fin n) :
    pullL C n r a φ i = (C.gAct r).act a (φ i) := rfl

theorem diffL_apply (r : ℕ) (φ : Fin n → (C.obj r).carrier) (i : Fin n) :
    diffL C n r φ i = C.d r (φ i) := rfl

theorem pullForm_eq (r : ℕ) (a : Fin m) (φ : Fin n → (C.obj r).carrier) :
    pullForm C r a φ = pullL C n r a φ := rfl

theorem diffForm_eq (r : ℕ) (φ : Fin n → (C.obj r).carrier) :
    diffForm C r φ = diffL C n r φ := rfl

theorem repAct_eq (r : ℕ) (a : Fin m) (φ : Fin n → (C.obj r).carrier) :
    repActForm C ρ r a φ = ractL ρ (C.obj r).carrier a φ := by
  funext i
  simp only [repActForm, modSum_eq, m_smul]
  rfl

theorem pullL_mul (r : ℕ) (a b : Fin m) (φ : Fin n → (C.obj r).carrier) :
    pullL C n r (G.mul a b) φ = pullL C n r a (pullL C n r b φ) := by
  funext i; simp only [pullL_apply, (C.gAct r).mul_act]

theorem pullL_ract (r : ℕ) (a b : Fin m) (φ : Fin n → (C.obj r).carrier) :
    pullL C n r a (ractL ρ _ b φ) = ractL ρ _ b (pullL C n r a φ) :=
  ractL_comm ρ (actL C r a) b φ

theorem diffL_ract (r : ℕ) (b : Fin m) (φ : Fin n → (C.obj r).carrier) :
    diffL C n r (ractL ρ _ b φ) = ractL ρ _ b (diffL C n r φ) :=
  ractL_comm ρ (dL C r) b φ

theorem diffL_pull (r : ℕ) (a : Fin m) (φ : Fin n → (C.obj r).carrier) :
    diffL C n r (pullL C n r a φ) = pullL C n (r + 1) a (diffL C n r φ) := by
  funext i; simp only [diffL_apply, pullL_apply, C.d_equiv]

def PT (r : ℕ) (φ : Fin n → (C.obj r).carrier) : Prop :=
  ∀ a : Fin m, pullL C n r a φ = ractL ρ _ (G.inv a) φ

theorem pt_iff (r : ℕ) (φ : Fin n → (C.obj r).carrier) :
    IsPseudoTensorial C ρ r φ ↔ PT C ρ r φ := by
  unfold IsPseudoTensorial PT
  simp only [pullForm_eq, repAct_eq]

theorem pt_sub (r : ℕ) {φ ψ : Fin n → (C.obj r).carrier} (h1 : PT C ρ r φ) (h2 : PT C ρ r ψ) :
    PT C ρ r (φ - ψ) := by
  intro a; rw [map_sub, map_sub, h1 a, h2 a]

theorem pt_ract_pull (r : ℕ) {φ : Fin n → (C.obj r).carrier} (h : PT C ρ r φ) (a : Fin m) :
    ractL ρ _ a (pullL C n r a φ) = φ := by
  rw [h a, ractL_inv]

theorem pt_diff (r : ℕ) {φ : Fin n → (C.obj r).carrier} (h : PT C ρ r φ) :
    PT C ρ (r + 1) (diffL C n r φ) := by
  intro a; rw [← diffL_pull, h a, diffL_ract]

theorem cocycle_iff (r : ℕ) (φ : Fin n → (C.obj r).carrier) :
    IsFormCocycle C r φ ↔ diffL C n r φ = 0 := by
  constructor
  · intro h; funext i; exact h i
  · intro h i; exact congrFun h i

def cobSub (C : GCochain G K) (n : ℕ) : (r : ℕ) → Submodule K.carrier (Fin n → (C.obj r).carrier)
  | 0 => ⊥
  | r + 1 => LinearMap.range (diffL C n r)

theorem cob_iff (r : ℕ) (φ : Fin n → (C.obj r).carrier) :
    IsFormCoboundary C r φ ↔ φ ∈ cobSub C n r := by
  cases r with
  | zero =>
    simp only [IsFormCoboundary, cobSub, Submodule.mem_bot]
    constructor
    · intro h; funext i; exact h i
    · intro h i; rw [h]; rfl
  | succ r =>
    simp only [IsFormCoboundary, cobSub, LinearMap.mem_range, diffForm_eq]

theorem cob_pres (T : ∀ r, (Fin n → (C.obj r).carrier) →ₗ[K.carrier] (Fin n → (C.obj r).carrier))
    (hT : ∀ r χ, diffL C n r (T r χ) = T (r + 1) (diffL C n r χ)) (r : ℕ)
    (φ : Fin n → (C.obj r).carrier) (h : φ ∈ cobSub C n r) : T r φ ∈ cobSub C n r := by
  cases r with
  | zero =>
    simp only [cobSub, Submodule.mem_bot] at h ⊢
    rw [h, map_zero]
  | succ r =>
    obtain ⟨ψ, rfl⟩ := h
    exact ⟨T r ψ, hT r ψ⟩

theorem cob_ract (a : Fin m) (r : ℕ) (φ : Fin n → (C.obj r).carrier) (h : φ ∈ cobSub C n r) :
    ractL ρ _ a φ ∈ cobSub C n r :=
  cob_pres C (fun r => ractL ρ (C.obj r).carrier a) (fun r χ => diffL_ract C ρ r a χ) r φ h

theorem cob_pull (a : Fin m) (r : ℕ) (φ : Fin n → (C.obj r).carrier) (h : φ ∈ cobSub C n r) :
    pullL C n r a φ ∈ cobSub C n r :=
  cob_pres C (fun r => pullL C n r a) (fun r χ => diffL_pull C r a χ) r φ h

theorem pcob_iff (r : ℕ) (φ : Fin n → (C.obj r).carrier) :
    IsPseudoCoboundary C ρ r φ ↔
      (match r with
        | 0 => φ ∈ cobSub C n 0
        | r' + 1 => ∃ ψ, PT C ρ r' ψ ∧ diffL C n r' ψ = φ) := by
  cases r with
  | zero =>
    simp only [IsPseudoCoboundary, cobSub, Submodule.mem_bot]
    constructor
    · intro h; funext i; exact h i
    · intro h i; rw [h]; rfl
  | succ r =>
    simp only [IsPseudoCoboundary, pt_iff, diffForm_eq]

theorem pcob_to_cob (r : ℕ) (φ : Fin n → (C.obj r).carrier) (h : IsPseudoCoboundary C ρ r φ) :
    φ ∈ cobSub C n r := by
  rw [pcob_iff] at h
  cases r with
  | zero => exact h
  | succ r => obtain ⟨ψ, _, hψ⟩ := h; exact ⟨ψ, hψ⟩

theorem fun_sub (r : ℕ) (x y : Fin n → (C.obj r).carrier) :
    (fun i => (C.obj r).add (x i) ((C.obj r).neg (y i))) = x - y := by
  funext i; simp [sub_eq_add_neg]

section Rey
variable (invM : K.carrier) (hinv : invM * (m : K.carrier) = 1)
include hinv

theorem avg_const {M : Type} [AddCommGroup M] [Module K.carrier M] (x : M) :
    invM • ∑ _a : Fin m, x = x := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K.carrier,
    smul_smul, hinv, one_smul]

omit hinv in
def reyL (r : ℕ) : (Fin n → (C.obj r).carrier) →ₗ[K.carrier] (Fin n → (C.obj r).carrier) :=
  invM • ∑ a : Fin m, (ractL ρ _ a).comp (pullL C n r a)

omit hinv in
theorem reyL_apply (r : ℕ) (φ : Fin n → (C.obj r).carrier) :
    reyL C ρ invM r φ = invM • ∑ a : Fin m, ractL ρ _ a (pullL C n r a φ) := by
  simp only [reyL, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]

theorem rey_pt_self (r : ℕ) {φ : Fin n → (C.obj r).carrier} (h : PT C ρ r φ) :
    reyL C ρ invM r φ = φ := by
  rw [reyL_apply]
  simp only [pt_ract_pull C ρ r h]
  exact avg_const invM hinv φ

omit hinv in
theorem rey_pt (r : ℕ) (φ : Fin n → (C.obj r).carrier) : PT C ρ r (reyL C ρ invM r φ) := by
  intro b
  rw [reyL_apply, map_smul, map_smul, map_sum, map_sum]
  congr 1
  simp only [pullL_ract, ← pullL_mul, ← ractL_mul]
  apply Fintype.sum_bijective (G.mul b) (g_bij G b)
  intro c
  rw [g_inv_mul_left]

omit hinv in
theorem diff_rey (r : ℕ) (φ : Fin n → (C.obj r).carrier) :
    diffL C n r (reyL C ρ invM r φ) = reyL C ρ invM (r + 1) (diffL C n r φ) := by
  rw [reyL_apply, reyL_apply, map_smul, map_sum]
  simp only [diffL_ract, diffL_pull]

omit hinv in
theorem cob_rey (r : ℕ) (φ : Fin n → (C.obj r).carrier) (h : φ ∈ cobSub C n r) :
    reyL C ρ invM r φ ∈ cobSub C n r :=
  cob_pres C (fun r => reyL C ρ invM r) (fun r χ => diff_rey C ρ invM r χ) r φ h

theorem pt_cob_pcob (r : ℕ) (φ : Fin n → (C.obj r).carrier) (h1 : PT C ρ r φ)
    (h2 : φ ∈ cobSub C n r) : IsPseudoCoboundary C ρ r φ := by
  rw [pcob_iff]
  cases r with
  | zero => exact h2
  | succ r =>
    obtain ⟨ψ, hψ⟩ := h2
    refine ⟨reyL C ρ invM r ψ, rey_pt C ρ invM r ψ, ?_⟩
    rw [diff_rey, hψ, rey_pt_self C ρ invM hinv _ h1]

end Rey

theorem quot_eq_iff (r : ℕ) (x y : { φ : Fin n → (C.obj r).carrier // IsFormCocycle C r φ }) :
    Quot.mk (FormCohomRel C r) x = Quot.mk (FormCohomRel C r) y ↔
      x.val - y.val ∈ cobSub C n r := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel a b hab =>
      unfold FormCohomRel at hab
      rwa [cob_iff, fun_sub] at hab
    | refl a => simp
    | symm a b _ ih =>
      have := Submodule.neg_mem _ ih
      rwa [neg_sub] at this
    | trans a b c _ _ ih1 ih2 =>
      have := Submodule.add_mem _ ih1 ih2
      rwa [sub_add_sub_cancel] at this
  · intro h
    apply Quot.sound
    unfold FormCohomRel
    rw [cob_iff, fun_sub]; exact h


end Cx

section P1
variable {m n : ℕ} {G : FinGrp m} {K : CRing} (C : GCochain G K) (ρ : GRep G K n)

theorem inv_of_pt (r : ℕ)
    (φ : {φ : Fin n → (C.obj r).carrier // IsPseudoTensorial C ρ r φ ∧ IsFormCocycle C r φ}) :
    IsCohomGInv C ρ r (Quot.mk (FormCohomRel C r) ⟨φ.val, φ.2.2⟩) := by
  intro ψ hψ a
  rw [quot_eq_iff] at hψ
  have hpt := (pt_iff C ρ r φ.val).1 φ.2.1
  rw [cob_iff, fun_sub, repAct_eq, pullForm_eq]
  have e : ractL ρ _ a (pullL C n r a ψ.val) - ψ.val =
      ractL ρ _ a (pullL C n r a (ψ.val - φ.val)) - (ψ.val - φ.val) := by
    rw [map_sub, map_sub, pt_ract_pull C ρ r hpt]; abel
  rw [e]
  exact Submodule.sub_mem _ (cob_ract C ρ a r _ (cob_pull C a r _ hψ)) hψ

noncomputable def toInvF (r : ℕ) :
    PseudoCohom C ρ r → {cls : FormCohom C (n := n) r // IsCohomGInv C ρ r cls} :=
  @Quot.lift _ (PseudoCohomRel C ρ r) _
    (fun φ => ⟨Quot.mk (FormCohomRel C r) ⟨φ.val, φ.2.2⟩, inv_of_pt C ρ r φ⟩)
    (fun x y h => by
      apply Subtype.ext
      show Quot.mk _ _ = Quot.mk _ _
      rw [quot_eq_iff]
      unfold PseudoCohomRel at h
      rw [fun_sub] at h
      exact pcob_to_cob C ρ r _ h)

theorem rey_cocycle (invM : K.carrier) (r : ℕ)
    (ψ : {φ : Fin n → (C.obj r).carrier // IsFormCocycle C r φ}) :
    IsFormCocycle C r (reyL C ρ invM r ψ.val) := by
  rw [cocycle_iff, diff_rey, (cocycle_iff C r _).1 ψ.2, map_zero]

noncomputable def mkRey (invM : K.carrier) (r : ℕ)
    (ψ : {φ : Fin n → (C.obj r).carrier // IsFormCocycle C r φ}) : PseudoCohom C ρ r :=
  Quot.mk (PseudoCohomRel C ρ r)
    ⟨reyL C ρ invM r ψ.val, (pt_iff C ρ r _).2 (rey_pt C ρ invM r _), rey_cocycle C ρ invM r ψ⟩

noncomputable def ofInvF (invM : K.carrier) (r : ℕ)
    (y : {cls : FormCohom C (n := n) r // IsCohomGInv C ρ r cls}) : PseudoCohom C ρ r :=
  mkRey C ρ invM r (Quot.exists_rep (r := FormCohomRel C r) y.1).choose

theorem mkRey_congr (invM : K.carrier) (hinv : invM * (m : K.carrier) = 1) (r : ℕ)
    (ψ1 ψ2 : {φ : Fin n → (C.obj r).carrier // IsFormCocycle C r φ})
    (h : Quot.mk (FormCohomRel C r) ψ1 = Quot.mk (FormCohomRel C r) ψ2) :
    mkRey C ρ invM r ψ1 = mkRey C ρ invM r ψ2 := by
  rw [quot_eq_iff] at h
  apply Quot.sound
  unfold PseudoCohomRel
  rw [fun_sub]
  apply pt_cob_pcob C ρ invM hinv
  · exact pt_sub C ρ r (rey_pt C ρ invM r _) (rey_pt C ρ invM r _)
  · rw [← map_sub]; exact cob_rey C ρ invM r _ h

theorem ofto (invM : K.carrier) (hinv : invM * (m : K.carrier) = 1) (r : ℕ)
    (x : PseudoCohom C ρ r) : ofInvF C ρ invM r (toInvF C ρ r x) = x := by
  induction x using Quot.ind with
  | mk φ =>
  have hspec := (Quot.exists_rep (r := FormCohomRel C r) (toInvF C ρ r (Quot.mk _ φ)).1).choose_spec
  show mkRey C ρ invM r (Quot.exists_rep (r := FormCohomRel C r) (toInvF C ρ r (Quot.mk _ φ)).1).choose = _
  rw [mkRey_congr C ρ invM hinv r _ ⟨φ.val, φ.2.2⟩ hspec]
  have hpt := (pt_iff C ρ r φ.val).1 φ.2.1
  unfold mkRey
  congr 1
  exact Subtype.ext (rey_pt_self C ρ invM hinv r hpt)

theorem toof (invM : K.carrier) (hinv : invM * (m : K.carrier) = 1) (r : ℕ)
    (y : {cls : FormCohom C (n := n) r // IsCohomGInv C ρ r cls}) :
    toInvF C ρ r (ofInvF C ρ invM r y) = y := by
  apply Subtype.ext
  obtain ⟨cls, hcls⟩ := y
  have key : ∀ ψ : {φ : Fin n → (C.obj r).carrier // IsFormCocycle C r φ},
      Quot.mk (FormCohomRel C r) ψ = cls → (toInvF C ρ r (mkRey C ρ invM r ψ)).1 = cls := by
    intro ψ hψ
    have hi : ∀ a, ractL ρ _ a (pullL C n r a ψ.val) - ψ.val ∈ cobSub C n r := by
      intro a
      have := hcls ψ hψ a
      rwa [cob_iff, fun_sub, repAct_eq, pullForm_eq] at this
    rw [← hψ]
    show Quot.mk (FormCohomRel C r) ⟨reyL C ρ invM r ψ.val, rey_cocycle C ρ invM r ψ⟩ =
      Quot.mk (FormCohomRel C r) ψ
    rw [quot_eq_iff]
    show reyL C ρ invM r ψ.val - ψ.val ∈ cobSub C n r
    have e : reyL C ρ invM r ψ.val - ψ.val =
        invM • ∑ a : Fin m, (ractL ρ _ a (pullL C n r a ψ.val) - ψ.val) := by
      rw [reyL_apply, Finset.sum_sub_distrib, smul_sub, avg_const invM hinv]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun a _ => hi a))
  exact key _ (Quot.exists_rep (r := FormCohomRel C r) cls).choose_spec

theorem part2 (invM : K.carrier) (hinv : invM * (m : K.carrier) = 1) (r : ℕ)
    (htriv : ActsTriviallyOnCohom C r) (hfix : HasNoFixedVectors ρ)
    (φ : Fin n → (C.obj r).carrier) (hpt : IsPseudoTensorial C ρ r φ)
    (hcoc : IsFormCocycle C r φ) : IsPseudoCoboundary C ρ r φ := by
  rw [pt_iff] at hpt
  apply pt_cob_pcob C ρ invM hinv r φ hpt
  have h1 : ∀ a, pullL C n r a φ - φ ∈ cobSub C n r := by
    intro a
    cases r with
    | zero =>
      simp only [cobSub, Submodule.mem_bot, sub_eq_zero]
      funext i
      exact htriv (φ i) (hcoc i) a
    | succ r =>
      have : ∀ i, ∃ β : (C.obj r).carrier, C.d r β = (C.obj (r + 1)).add
          ((C.gAct (r + 1)).act a (φ i)) ((C.obj (r + 1)).neg (φ i)) :=
        fun i => htriv (φ i) (hcoc i) a
      choose β hβ using this
      refine ⟨β, ?_⟩
      funext i
      rw [diffL_apply, hβ i]; rfl
  have hP : ∀ i j, invM * ∑ a : Fin m, ρ.mat a i j = 0 := by
    intro i j
    refine hfix (fun i => invM * ∑ a : Fin m, ρ.mat a i j) ?_ i
    intro b i'
    rw [ringSum_eq]
    simp only [k_mul]
    calc ∑ t, ρ.mat b i' t * (invM * ∑ a, ρ.mat a t j)
        = invM * ∑ a, ∑ t, ρ.mat b i' t * ρ.mat a t j := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro t _
          ring
      _ = invM * ∑ a, ρ.mat (G.mul b a) i' j := by simp only [mat_mul']
      _ = invM * ∑ a, ρ.mat a i' j := by
          congr 1
          exact Fintype.sum_bijective (G.mul b) (g_bij G b) _ _ (fun _ => rfl)
  have hQ : invM • ∑ a : Fin m, ractL ρ _ a φ = 0 := by
    funext i
    simp only [Pi.smul_apply, Finset.sum_apply, ractL_apply, Finset.smul_sum, smul_smul,
      Pi.zero_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_smul, ← Finset.mul_sum, hP, zero_smul]
  have e : φ = invM • ∑ a : Fin m, ractL ρ _ a (pullL C n r a φ - φ) := by
    calc φ = reyL C ρ invM r φ := (rey_pt_self C ρ invM hinv r hpt).symm
      _ = invM • ∑ a : Fin m, ractL ρ _ a (pullL C n r a φ - φ) +
          invM • ∑ a : Fin m, ractL ρ _ a φ := by
          rw [reyL_apply, ← smul_add, ← Finset.sum_add_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro a _
          rw [map_sub, sub_add_cancel]
      _ = _ := by rw [hQ, add_zero]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun a _ => cob_ract C ρ a r _ (h1 a)))

end P1

section P3

def f3Mod : KMod f3Ring where
  carrier := Fin 3
  zero := f3Ring.zero
  add := f3Ring.add
  neg := f3Ring.neg
  smul := f3Ring.mul
  add_assoc := f3Ring.add_assoc
  add_comm := f3Ring.add_comm
  zero_add := f3Ring.zero_add
  add_left_neg := f3Ring.add_left_neg
  one_smul := f3Ring.one_mul
  mul_smul := f3Ring.mul_assoc
  smul_add := f3Ring.left_distrib
  add_smul := fun r s x => cr_right_distrib f3Ring r s x

def fz : Fin 3 := f3Ring.zero
def fo : Fin 3 := f3Ring.one
def fadd (x y : Fin 3) : Fin 3 := f3Ring.add x y
def fmul (x y : Fin 3) : Fin 3 := f3Ring.mul x y
def fneg (x : Fin 3) : Fin 3 := f3Ring.neg x

def sgnF (a : Fin 2) (x : Fin 3) : Fin 3 := if a.val = 0 then x else f3Ring.neg x

theorem sgnF_mul : ∀ (a b : Fin 2) (x : Fin 3), sgnF (c2Grp.mul a b) x = sgnF a (sgnF b x) := by
  decide
theorem sgnF_add : ∀ (a : Fin 2) (x y : Fin 3),
    sgnF a (fadd x y) = fadd (sgnF a x) (sgnF a y) := by decide
theorem sgnF_smul : ∀ (a : Fin 2) (c x : Fin 3),
    sgnF a (fmul c x) = fmul c (sgnF a x) := by decide
theorem f3_mul_zero : ∀ c : Fin 3, fz = fmul c fz := by decide
theorem sgnF_zero : ∀ a : Fin 2, fz = sgnF a fz := by decide

def sgnAct : GMod c2Grp f3Ring f3Mod where
  act := sgnF
  one_act _ := rfl
  mul_act := sgnF_mul
  act_add := sgnF_add
  act_smul := sgnF_smul

def sgnCx : GCochain c2Grp f3Ring where
  obj _ := f3Mod
  d _ _ := fz
  d_add _ _ _ := rfl
  d_smul _ c _ := f3_mul_zero c
  d_comp _ _ := rfl
  gAct _ := sgnAct
  d_equiv _ a _ := sgnF_zero a

theorem part3 : ∃ C : GCochain c2Grp f3Ring,
       HasNoFixedVectors (c2SgnRep f3Ring) ∧
       (∀ φ : Fin 1 → (C.obj 2).carrier,
          IsPseudoTensorial C (c2TrivRep f3Ring) 2 φ →
          IsFormCocycle C 2 φ →
          IsPseudoCoboundary C (c2TrivRep f3Ring) 2 φ) ∧
       (∃ φ : Fin 1 → (C.obj 2).carrier,
          IsPseudoTensorial C (c2SgnRep f3Ring) 2 φ ∧
          IsFormCocycle C 2 φ ∧
          ¬ IsPseudoCoboundary C (c2SgnRep f3Ring) 2 φ) := by
  refine ⟨sgnCx, ?_, ?_, ?_⟩
  · intro v hv i
    have key : ∀ x : Fin 3,
        fadd fz (fmul (fneg fo) x) = x → x = fz := by
      decide
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact key (v 0) (hv ⟨1, by decide⟩ 0)
  · intro φ hpt _
    have h1 := congrFun (hpt ⟨1, by decide⟩) 0
    have key : ∀ x : Fin 3,
        sgnF ⟨1, by decide⟩ x = fadd fz (fmul fo x) →
          x = fz := by decide
    have hx : φ 0 = fz := key (φ 0) h1
    have k2 : ∀ a : Fin 2, sgnF a fz =
        fadd fz (fmul fo fz) := by decide
    refine ⟨fun _ => fz, ?_, ?_⟩
    · intro a; funext i; exact k2 a
    · funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      exact hx.symm
  · have k : ∀ a : Fin 2, sgnF a fo = fadd fz
        (fmul (if (c2Grp.inv a).val = 0 then fo else fneg fo)
          fo) := by decide
    refine ⟨fun _ => fo, ?_, ?_, ?_⟩
    · intro a; funext i; exact k a
    · intro i; rfl
    · rintro ⟨ψ, _, hψ⟩
      have h0 := congrFun hψ 0
      have k0 : fz ≠ fo := by decide
      exact k0 h0

end P3

end OMA.X172W2C

open OMA.X172W2C in
theorem OMA.solution : type_of% @OMA.S_mo_351079.main := by
  refine ⟨?_, ?_, ?_, part3⟩
  · intro m n G K C ρ r φ h
    rw [pt_iff] at h ⊢
    rw [diffForm_eq]
    exact pt_diff C ρ r h
  · intro m n G K invM hinv C ρ r
    exact ⟨toInvF C ρ r, ofInvF C ρ invM r, ofto C ρ invM hinv r, toof C ρ invM hinv r,
      fun φ => rfl⟩
  · intro m n G K invM hinv C ρ r ht hf φ hp hc
    exact part2 C ρ invM hinv r ht hf φ hp hc
