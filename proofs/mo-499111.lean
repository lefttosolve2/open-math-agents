import OMAStatements.S_mo_499111

open scoped commutatorElement

namespace MO499111

abbrev F : Type := RatFunc (ZMod 2)

noncomputable def t : F := RatFunc.X

lemma t_pow_ne_one {n : ℕ} (hn : n ≠ 0) : t ^ n ≠ 1 := by
  intro h
  have hinj := IsFractionRing.injective (Polynomial (ZMod 2)) F
  have hX : (Polynomial.X : Polynomial (ZMod 2)) ^ n = 1 := by
    apply hinj
    rw [map_pow, map_one, RatFunc.algebraMap_X]
    exact h
  have hdeg := congrArg Polynomial.natDegree hX
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  exact hn hdeg

lemma t_ne_one : t ≠ 1 := by
  have h := t_pow_ne_one (n := 1) (by decide)
  simpa using h

lemma tm1_ne_zero : t - 1 ≠ 0 :=
  sub_ne_zero.mpr t_ne_one

lemma t_ne_zero : t ≠ 0 := by
  intro h
  have hinj := IsFractionRing.injective (Polynomial (ZMod 2)) F
  have hX : (Polynomial.X : Polynomial (ZMod 2)) = 0 := by
    apply hinj
    rw [map_zero, RatFunc.algebraMap_X]
    exact h
  exact Polynomial.X_ne_zero hX

def S : Set F := { r | ∃ k m : ℤ, r = t ^ k * (t - 1) ^ m }

noncomputable def RAdd : AddSubgroup F := AddSubgroup.closure S

lemma mul_mem_S {a b : F} (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ S := by
  rcases ha with ⟨k₁, m₁, rfl⟩
  rcases hb with ⟨k₂, m₂, rfl⟩
  refine ⟨k₁ + k₂, m₁ + m₂, ?_⟩
  rw [zpow_add₀ t_ne_zero, zpow_add₀ tm1_ne_zero]
  ring

lemma mul_mem_RAdd {a b : F} (ha : a ∈ RAdd) (hb : b ∈ RAdd) : a * b ∈ RAdd := by
  refine AddSubgroup.closure_induction (p := fun x _ => x * b ∈ RAdd) ?_ ?_ ?_ ?_ ha
  · intro x hx
    refine AddSubgroup.closure_induction (p := fun y _ => x * y ∈ RAdd) ?_ ?_ ?_ ?_ hb
    · intro y hy
      exact AddSubgroup.subset_closure (mul_mem_S hx hy)
    · rw [mul_zero]
      exact RAdd.zero_mem
    · intro y₁ y₂ _ _ ih₁ ih₂
      rw [mul_add]
      exact RAdd.add_mem ih₁ ih₂
    · intro y _ ih
      rw [mul_neg]
      exact RAdd.neg_mem ih
  · rw [zero_mul]
    exact RAdd.zero_mem
  · intro x₁ x₂ _ _ ih₁ ih₂
    rw [add_mul]
    exact RAdd.add_mem ih₁ ih₂
  · intro x _ ih
    rw [neg_mul]
    exact RAdd.neg_mem ih

noncomputable def R : Subring F where
  carrier := RAdd
  mul_mem' := mul_mem_RAdd
  one_mem' := AddSubgroup.subset_closure ⟨0, 0, by simp⟩
  add_mem' := RAdd.add_mem
  zero_mem' := RAdd.zero_mem
  neg_mem' := RAdd.neg_mem

noncomputable def tR : R := ⟨t, AddSubgroup.subset_closure ⟨1, 0, by simp⟩⟩

noncomputable def tRInv : R := ⟨t⁻¹, AddSubgroup.subset_closure ⟨-1, 0, by simp⟩⟩

noncomputable def tUnit : Rˣ where
  val := tR
  inv := tRInv
  val_inv := Subtype.ext (mul_inv_cancel₀ t_ne_zero)
  inv_val := Subtype.ext (inv_mul_cancel₀ t_ne_zero)

noncomputable def tm1R : R := ⟨t - 1, AddSubgroup.subset_closure ⟨0, 1, by simp⟩⟩

noncomputable def tm1RInv : R := ⟨(t - 1)⁻¹, AddSubgroup.subset_closure ⟨0, -1, by simp⟩⟩

noncomputable def tm1Unit : Rˣ where
  val := tm1R
  inv := tm1RInv
  val_inv := Subtype.ext (mul_inv_cancel₀ tm1_ne_zero)
  inv_val := Subtype.ext (inv_mul_cancel₀ tm1_ne_zero)

lemma tUnit_sub_one : (tUnit : R) - 1 = (tm1Unit : R) := by
  apply Subtype.ext
  rfl

lemma two_nsmul_F (x : F) : 2 • x = 0 := by
  rw [two_nsmul, ← two_mul]
  have h2 : (2 : F) = 0 := by
    have h2z : (1 + 1 : ZMod 2) = 0 := by decide
    calc (2 : F) = (1 : F) + 1 := (one_add_one_eq_two).symm
      _ = algebraMap (ZMod 2) F (1 + 1) := by rw [map_add, map_one]
      _ = algebraMap (ZMod 2) F 0 := by rw [h2z]
      _ = 0 := map_zero _
  rw [h2, zero_mul]

lemma two_nsmul_R (r : R) : 2 • r = 0 :=
  Subtype.ext (two_nsmul_F r.1)

abbrev A : Type := ℤ →₀ R

lemma two_nsmul_A (a : A) : 2 • a = 0 := by
  apply Finsupp.ext
  intro n
  simpa using two_nsmul_R (a n)

noncomputable def diagFun (u : ℤ → Rˣ) (f : A) : A where
  support := f.support
  toFun n := (u n : R) * f n
  mem_support_toFun n := by
    rw [Finsupp.mem_support_iff]
    constructor
    · intro h h0
      have h1 := congrArg (fun x : R => (((u n)⁻¹ : Rˣ) : R) * x) h0
      simp only [mul_zero, ← mul_assoc, Units.inv_mul, one_mul] at h1
      exact h h1
    · intro h h0
      rw [h0, mul_zero] at h
      exact h rfl

lemma diagFun_apply (u : ℤ → Rˣ) (f : A) (n : ℤ) :
    diagFun u f n = (u n : R) * f n := rfl

noncomputable def diagEquiv (u : ℤ → Rˣ) : A ≃ₗ[ℤ] A where
  toFun := diagFun u
  map_add' f g := by
    apply Finsupp.ext
    intro n
    simp only [Finsupp.add_apply, diagFun_apply, mul_add]
  map_smul' c f := by
    apply Finsupp.ext
    intro n
    simp only [Finsupp.smul_apply, diagFun_apply, RingHom.id_apply, mul_smul_comm]
  invFun := diagFun (fun n => (u n)⁻¹)
  left_inv f := by
    apply Finsupp.ext
    intro n
    simp only [diagFun_apply, ← mul_assoc, Units.inv_mul, one_mul]
  right_inv f := by
    apply Finsupp.ext
    intro n
    simp only [diagFun_apply, ← mul_assoc, Units.mul_inv, one_mul]

lemma diagEquiv_apply (u : ℤ → Rˣ) (f : A) (n : ℤ) :
    diagEquiv u f n = (u n : R) * f n := rfl

lemma diagEquiv_symm_apply (u : ℤ → Rˣ) (f : A) (n : ℤ) :
    (diagEquiv u).symm f n = (((u n)⁻¹ : Rˣ) : R) * f n := rfl

noncomputable def shiftFun (k : ℤ) (f : A) : A where
  support := f.support.map ⟨fun m => m + k, add_left_injective k⟩
  toFun n := f (n - k)
  mem_support_toFun n := by
    simp only [Finset.mem_map, Finsupp.mem_support_iff, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨m, hm, rfl⟩
      simpa using hm
    · intro h
      exact ⟨n - k, h, sub_add_cancel n k⟩

lemma shiftFun_apply (k : ℤ) (f : A) (n : ℤ) :
    shiftFun k f n = f (n - k) := rfl

noncomputable def shiftEquiv (k : ℤ) : A ≃ₗ[ℤ] A where
  toFun := shiftFun k
  map_add' f g := by
    apply Finsupp.ext
    intro n
    simp only [Finsupp.add_apply, shiftFun_apply]
  map_smul' c f := by
    apply Finsupp.ext
    intro n
    simp only [Finsupp.smul_apply, shiftFun_apply, RingHom.id_apply]
  invFun := shiftFun (-k)
  left_inv f := by
    apply Finsupp.ext
    intro n
    simp only [shiftFun_apply, sub_neg_eq_add, add_sub_cancel_right]
  right_inv f := by
    apply Finsupp.ext
    intro n
    simp only [shiftFun_apply, sub_neg_eq_add, sub_add_cancel]

lemma shiftEquiv_apply (k : ℤ) (f : A) (n : ℤ) :
    shiftEquiv k f n = f (n - k) := rfl

lemma shiftEquiv_symm_apply (k : ℤ) (f : A) (n : ℤ) :
    (shiftEquiv k).symm f n = f (n + k) := by
  change shiftFun (-k) f n = f (n + k)
  rw [shiftFun_apply, sub_neg_eq_add]

noncomputable def phiX : A ≃ₗ[ℤ] A := diagEquiv (fun n => tUnit ^ n * tm1Unit⁻¹)

noncomputable def phiY : A ≃ₗ[ℤ] A := shiftEquiv 1

noncomputable def phiZ : A ≃ₗ[ℤ] A := diagEquiv (fun _ => tUnit)

lemma comm_phiX_phiY : ⁅phiX, phiY⁆ = phiZ := by
  apply LinearEquiv.ext
  intro f
  apply Finsupp.ext
  intro n
  change phiX (phiY (phiX.symm (phiY.symm f))) n = phiZ f n
  rw [phiX, phiY, phiZ]
  rw [diagEquiv_apply, shiftEquiv_apply, diagEquiv_symm_apply, shiftEquiv_symm_apply,
    diagEquiv_apply]
  rw [sub_add_cancel, ← mul_assoc]
  congr 1
  have hu : (tUnit ^ n * tm1Unit⁻¹) * (tUnit ^ (n - 1) * tm1Unit⁻¹)⁻¹ = tUnit := by
    rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc tm1Unit⁻¹ tm1Unit, inv_mul_cancel,
      one_mul, ← zpow_neg, ← zpow_add]
    have hexp : n + -(n - 1) = 1 := by omega
    rw [hexp, zpow_one]
  exact congrArg Units.val hu

lemma comm_phiZ_phiX : ⁅phiZ, phiX⁆ = 1 := by
  apply LinearEquiv.ext
  intro f
  apply Finsupp.ext
  intro n
  change phiZ (phiX (phiZ.symm (phiX.symm f))) n = f n
  rw [phiZ, phiX]
  rw [diagEquiv_apply, diagEquiv_apply, diagEquiv_symm_apply, diagEquiv_symm_apply]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  have hu : tUnit * (tUnit ^ n * tm1Unit⁻¹) * tUnit⁻¹ * (tUnit ^ n * tm1Unit⁻¹)⁻¹ = 1 := by
    rw [mul_comm tUnit, mul_assoc, mul_assoc, ← mul_assoc tUnit tUnit⁻¹, mul_inv_cancel,
      one_mul, mul_inv_cancel]
  have hval : ((tUnit : R) * ((tUnit ^ n * tm1Unit⁻¹ : Rˣ) : R) * ((tUnit⁻¹ : Rˣ) : R) *
      (((tUnit ^ n * tm1Unit⁻¹)⁻¹ : Rˣ) : R)) = 1 :=
    congrArg Units.val hu
  rw [hval, one_mul]

lemma comm_phiZ_phiY : ⁅phiZ, phiY⁆ = 1 := by
  apply LinearEquiv.ext
  intro f
  apply Finsupp.ext
  intro n
  change phiZ (phiY (phiZ.symm (phiY.symm f))) n = f n
  rw [phiZ, phiY]
  rw [diagEquiv_apply, shiftEquiv_apply, diagEquiv_symm_apply, shiftEquiv_symm_apply]
  rw [sub_add_cancel, ← mul_assoc, Units.mul_inv, one_mul]

noncomputable def genFun : Fin 2 → (A ≃ₗ[ℤ] A) :=
  fun i => if i = 0 then phiX else phiY

noncomputable def rho : OMA.S_mo_499111.H →* (A ≃ₗ[ℤ] A) :=
  PresentedGroup.toGroup (f := genFun) (by
    intro r hr
    simp only [OMA.S_mo_499111.rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · simp only [OMA.S_mo_499111.gx, OMA.S_mo_499111.gy, map_commutatorElement]
      have hx : FreeGroup.lift genFun (FreeGroup.of 0) = phiX := by simp [genFun]
      have hy : FreeGroup.lift genFun (FreeGroup.of 1) = phiY := by simp [genFun]
      rw [hx, hy, comm_phiX_phiY, comm_phiZ_phiX]
    · simp only [OMA.S_mo_499111.gx, OMA.S_mo_499111.gy, map_commutatorElement]
      have hx : FreeGroup.lift genFun (FreeGroup.of 0) = phiX := by simp [genFun]
      have hy : FreeGroup.lift genFun (FreeGroup.of 1) = phiY := by simp [genFun]
      rw [hx, hy, comm_phiX_phiY, comm_phiZ_phiY])

lemma rho_x : rho (PresentedGroup.of 0) = phiX := by
  change PresentedGroup.toGroup _ (PresentedGroup.of 0) = phiX
  rw [PresentedGroup.toGroup.of]
  rfl

lemma rho_y : rho (PresentedGroup.of 1) = phiY := by
  change PresentedGroup.toGroup _ (PresentedGroup.of 1) = phiY
  rw [PresentedGroup.toGroup.of]
  simp [genFun]

lemma rho_z : rho OMA.S_mo_499111.z = phiZ := by
  rw [OMA.S_mo_499111.z, map_commutatorElement, rho_x, rho_y, comm_phiX_phiY]

lemma diagEquiv_zpow (u : ℤ → Rˣ) (k : ℤ) :
    (diagEquiv u) ^ k = diagEquiv (fun n => u n ^ k) := by
  induction k using Int.induction_on with
  | zero =>
    apply LinearEquiv.ext
    intro f
    apply Finsupp.ext
    intro n
    simp [diagEquiv_apply]
  | succ m ih =>
    rw [zpow_add_one, ih]
    apply LinearEquiv.ext
    intro f
    apply Finsupp.ext
    intro n
    change (diagEquiv (fun n => u n ^ (m : ℤ))) (diagEquiv u f) n =
      diagEquiv (fun n => u n ^ ((m : ℤ) + 1)) f n
    simp only [diagEquiv_apply, ← mul_assoc, zpow_add_one, Units.val_mul]
  | pred m ih =>
    rw [zpow_sub_one, ih]
    apply LinearEquiv.ext
    intro f
    apply Finsupp.ext
    intro n
    change (diagEquiv (fun n => u n ^ (-(m : ℤ)))) ((diagEquiv u).symm f) n =
      diagEquiv (fun n => u n ^ (-(m : ℤ) - 1)) f n
    simp only [diagEquiv_apply, diagEquiv_symm_apply, ← mul_assoc, zpow_sub_one, Units.val_mul]

lemma shiftEquiv_zpow (k : ℤ) : phiY ^ k = shiftEquiv k := by
  induction k using Int.induction_on with
  | zero =>
    apply LinearEquiv.ext
    intro f
    apply Finsupp.ext
    intro n
    simp [shiftEquiv_apply]
  | succ m ih =>
    rw [zpow_add_one, ih]
    apply LinearEquiv.ext
    intro f
    apply Finsupp.ext
    intro n
    change shiftEquiv (m : ℤ) (phiY f) n = shiftEquiv ((m : ℤ) + 1) f n
    simp only [phiY, shiftEquiv_apply]
    congr 1
    omega
  | pred m ih =>
    rw [zpow_sub_one, ih]
    apply LinearEquiv.ext
    intro f
    apply Finsupp.ext
    intro n
    change shiftEquiv (-(m : ℤ)) (phiY.symm f) n = shiftEquiv (-(m : ℤ) - 1) f n
    simp only [phiY, shiftEquiv_apply, shiftEquiv_symm_apply]
    congr 1
    omega

lemma diagEquiv_single (u : ℤ → Rˣ) (n : ℤ) (r : R) :
    diagEquiv u (Finsupp.single n r) = Finsupp.single n ((u n : R) * r) := by
  apply Finsupp.ext
  intro m
  by_cases h : n = m
  · subst h
    simp [diagEquiv_apply]
  · rw [diagEquiv_apply, Finsupp.single_eq_of_ne (Ne.symm h),
      Finsupp.single_eq_of_ne (Ne.symm h), mul_zero]

lemma shiftEquiv_single (k n : ℤ) (r : R) :
    shiftEquiv k (Finsupp.single n r) = Finsupp.single (n + k) r := by
  apply Finsupp.ext
  intro m
  rw [shiftEquiv_apply]
  by_cases h : n = m - k
  · have h' : n + k = m := by omega
    rw [h', h, Finsupp.single_eq_same, Finsupp.single_eq_same]
  · have h' : n + k ≠ m := by omega
    rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h')]

lemma val_tUnit_zpow_mul_tm1Unit_zpow (k m : ℤ) :
    (((tUnit ^ k * tm1Unit ^ m : Rˣ) : R) : F) = t ^ k * (t - 1) ^ m := by
  have ht : ((tUnit ^ k : Rˣ) : F) = t ^ k := by
    induction k using Int.induction_on with
    | zero => simp
    | succ j ih =>
      rw [zpow_add_one, zpow_add_one₀ t_ne_zero]
      push_cast
      rw [ih]
      rfl
    | pred j ih =>
      rw [zpow_sub_one, zpow_sub_one₀ t_ne_zero]
      push_cast
      rw [ih]
      rfl
  have htm1 : ((tm1Unit ^ m : Rˣ) : F) = (t - 1) ^ m := by
    induction m using Int.induction_on with
    | zero => simp
    | succ j ih =>
      rw [zpow_add_one, zpow_add_one₀ tm1_ne_zero]
      push_cast
      rw [ih]
      rfl
    | pred j ih =>
      rw [zpow_sub_one, zpow_sub_one₀ tm1_ne_zero]
      push_cast
      rw [ih]
      rfl
  push_cast
  rw [ht, htm1]

lemma isAddTorsion_A : IsAddTorsion A := by
  intro a
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  exact ⟨2, by decide, two_nsmul_A a⟩

lemma cyclic_A :
    ∃ a : A, AddSubgroup.closure (Set.range fun h : OMA.S_mo_499111.H => rho h a) = ⊤ := by
  refine ⟨Finsupp.single 0 (1 : R), ?_⟩
  set G := AddSubgroup.closure (Set.range fun h : OMA.S_mo_499111.H => rho h (Finsupp.single 0 (1 : R)))
  have hgen : ∀ n k m : ℤ,
      Finsupp.single n ((tUnit ^ k * tm1Unit ^ m : Rˣ) : R) ∈ G := by
    intro n k m
    set h : OMA.S_mo_499111.H :=
      (PresentedGroup.of 1) ^ n * OMA.S_mo_499111.z ^ k * (PresentedGroup.of 0) ^ (-m)
    have hmem : rho h (Finsupp.single 0 (1 : R)) ∈ G :=
      AddSubgroup.subset_closure ⟨h, rfl⟩
    have hcalc : rho h (Finsupp.single 0 (1 : R)) =
        Finsupp.single n ((tUnit ^ k * tm1Unit ^ m : Rˣ) : R) := by
      simp only [h, map_mul, map_zpow, rho_x, rho_y, rho_z]
      change (phiY ^ n) ((phiZ ^ k) ((phiX ^ (-m)) (Finsupp.single 0 (1 : R)))) = _
      rw [shiftEquiv_zpow, phiZ, phiX, diagEquiv_zpow, diagEquiv_zpow]
      rw [diagEquiv_single, diagEquiv_single, shiftEquiv_single]
      simp only [zero_add, mul_one, zpow_zero, one_mul, inv_zpow, zpow_neg, inv_inv, Units.val_mul]
    rw [← hcalc]
    exact hmem
  have hsingle : ∀ (n : ℤ) (r : R), Finsupp.single n r ∈ G := by
    intro n r
    rcases r with ⟨x, hx⟩
    refine AddSubgroup.closure_induction
      (p := fun y hy => Finsupp.single n (⟨y, hy⟩ : R) ∈ G) ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with ⟨k, m, rfl⟩
      have heq : (⟨t ^ k * (t - 1) ^ m, AddSubgroup.subset_closure ⟨k, m, rfl⟩⟩ : R) =
          ((tUnit ^ k * tm1Unit ^ m : Rˣ) : R) := by
        apply Subtype.ext
        exact (val_tUnit_zpow_mul_tm1Unit_zpow k m).symm
      rw [heq]
      exact hgen n k m
    · change Finsupp.single n (0 : R) ∈ G
      rw [Finsupp.single_zero]
      exact G.zero_mem
    · intro y₁ y₂ hy₁ hy₂ ih₁ ih₂
      change Finsupp.single n ((⟨y₁, hy₁⟩ : R) + ⟨y₂, hy₂⟩) ∈ G
      rw [Finsupp.single_add]
      exact G.add_mem ih₁ ih₂
    · intro y hy ih
      change Finsupp.single n (-(⟨y, hy⟩ : R)) ∈ G
      rw [Finsupp.single_neg]
      exact G.neg_mem ih
  rw [eq_top_iff]
  intro f _
  rw [← Finsupp.sum_single f]
  exact G.sum_mem (fun n _ => hsingle n (f n))

lemma infinite_A : Infinite A := by
  have h1 : (1 : R) ≠ 0 := by
    intro h
    have hF : (1 : F) = 0 := congrArg Subtype.val h
    exact one_ne_zero hF
  refine Infinite.of_injective (fun n : ℤ => Finsupp.single n (1 : R)) ?_
  intro n m hnm
  by_contra hne
  have h0 : Finsupp.single n (1 : R) n = Finsupp.single m (1 : R) n := congrArg (fun f => f n) hnm
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h0
  exact h1 h0

lemma zmod2_val_add_nsmul (a b : ZMod 2) (x : A) :
    (a + b).val • x = a.val • x + b.val • x := by
  have hval0 : (0 : ZMod 2).val = 0 := by decide
  have hval1 : (1 : ZMod 2).val = 1 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  fin_cases a <;> fin_cases b
  · change ((0 + 0 : ZMod 2).val) • x = (0 : ZMod 2).val • x + (0 : ZMod 2).val • x
    simp [hval0]
  · change ((0 + 1 : ZMod 2).val) • x = (0 : ZMod 2).val • x + (1 : ZMod 2).val • x
    simp [hval0, hval1]
  · change ((1 + 0 : ZMod 2).val) • x = (1 : ZMod 2).val • x + (0 : ZMod 2).val • x
    simp [hval0, hval1]
  · change ((1 + 1 : ZMod 2).val) • x = (1 : ZMod 2).val • x + (1 : ZMod 2).val • x
    rw [h11, hval0, hval1]
    simp [← two_nsmul, two_nsmul_A]

lemma not_fg_A : ¬ AddGroup.FG A := by
  classical
  intro hfg
  rcases hfg with ⟨s, hs⟩
  let f : (s → ZMod 2) →+ A :=
    { toFun := fun c => ∑ x : s, (c x).val • (x : A)
      map_zero' := by simp
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, zmod2_val_add_nsmul, Finset.sum_add_distrib] }
  have hsurj : Function.Surjective f := by
    have hle : AddSubgroup.closure (s : Set A) ≤ f.range := by
      rw [AddSubgroup.closure_le]
      intro a ha
      refine ⟨fun x => if x = ⟨a, ha⟩ then 1 else 0, ?_⟩
      simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Finset.sum_eq_single ⟨a, ha⟩]
      · have hval1 : (1 : ZMod 2).val = 1 := by decide
        simp [hval1]
      · intro x _ hx
        simp [hx]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    rw [hs, top_le_iff] at hle
    intro a
    have ha : a ∈ f.range := by rw [hle]; trivial
    exact ha
  have hfin : Finite A := Finite.of_surjective f hsurj
  exact not_finite_iff_infinite.mpr infinite_A hfin

lemma not_finOrder_rho_z : ¬ IsOfFinOrder (rho OMA.S_mo_499111.z) := by
  intro hfin
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  rcases hfin with ⟨n, hn, hpow⟩
  rw [rho_z] at hpow
  have hpow' : (phiZ ^ (n : ℤ)) (Finsupp.single 0 (1 : R)) = Finsupp.single 0 (1 : R) := by
    rw [zpow_natCast, hpow]
    rfl
  rw [phiZ, diagEquiv_zpow, diagEquiv_single, mul_one] at hpow'
  have h0 := congrArg (fun f : A => f 0) hpow'
  simp only [Finsupp.single_eq_same] at h0
  have hF : (((tUnit ^ (n : ℤ) * tm1Unit ^ (0 : ℤ) : Rˣ) : R) : F) = 1 := by
    rw [zpow_zero, mul_one]
    exact congrArg Subtype.val h0
  rw [val_tUnit_zpow_mul_tm1Unit_zpow] at hF
  simp only [zpow_zero, mul_one, zpow_natCast] at hF
  exact t_pow_ne_one (Nat.ne_of_gt hn) hF

lemma index_comm_ne_zero :
    (AddSubgroup.closure (Set.range fun b : A => rho OMA.S_mo_499111.z b - b)).index ≠ 0 := by
  have htop : AddSubgroup.closure (Set.range fun b : A => rho OMA.S_mo_499111.z b - b) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    refine AddSubgroup.subset_closure ?_
    refine ⟨diagEquiv (fun _ => tm1Unit⁻¹) a, ?_⟩
    rw [rho_z, phiZ]
    apply Finsupp.ext
    intro n
    simp only [Finsupp.sub_apply, diagEquiv_apply]
    calc (tUnit : R) * (((tm1Unit⁻¹ : Rˣ) : R) * a n) - ((tm1Unit⁻¹ : Rˣ) : R) * a n
        = ((tUnit : R) - 1) * (((tm1Unit⁻¹ : Rˣ) : R) * a n) := by ring
      _ = (tm1Unit : R) * (((tm1Unit⁻¹ : Rˣ) : R) * a n) := by rw [tUnit_sub_one]
      _ = ((tm1Unit : R) * ((tm1Unit⁻¹ : Rˣ) : R)) * a n := by rw [← mul_assoc]
      _ = 1 * a n := by rw [Units.mul_inv]
      _ = a n := one_mul (a n)
  rw [htop, AddSubgroup.index_top]
  exact one_ne_zero

end MO499111

theorem OMA.solution : type_of% @OMA.S_mo_499111.main :=
  ⟨MO499111.A, inferInstance, MO499111.rho,
    MO499111.isAddTorsion_A,
    MO499111.cyclic_A,
    MO499111.not_fg_A,
    MO499111.not_finOrder_rho_z,
    MO499111.index_comm_ne_zero⟩
