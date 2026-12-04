import OMAStatements.S_mo_254756

namespace OMA.X_mo_254756

open Equiv Equiv.Perm OMA.S_mo_254756
open scoped BigOperators

abbrev Classes {α : Type*} (σ : Perm α) := Quotient (Equiv.Perm.SameCycle.setoid σ)

def cls {α : Type*} (σ : Perm α) (x : α) : Classes σ := Quotient.mk _ x

theorem cls_iff {α : Type*} (σ : Perm α) (x y : α) :
    cls σ x = cls σ y ↔ σ.SameCycle x y := Quotient.eq

@[simp] theorem cls_out {α : Type*} (σ : Perm α) (q : Classes σ) : cls σ q.out = q :=
  Quotient.out_eq q

noncomputable def classSize {α : Type*} (σ : Perm α) (q : Classes σ) : ℕ :=
  Nat.card {x : α // cls σ x = q}

noncomputable instance classFintype {α : Type*} [Fintype α] (σ : Perm α) : Fintype (Classes σ) :=
  Fintype.ofFinite _

noncomputable def classSizes {α : Type*} [Fintype α] (σ : Perm α) : Multiset ℕ :=
  (Finset.univ : Finset (Classes σ)).val.map (classSize σ)

abbrev CycleLabel {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :=
  (↥σ.cycleFactorsFinset) ⊕ Function.fixedPoints σ

noncomputable def label {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α)
    (q : Classes σ) : CycleLabel σ :=
  if h : σ q.out = q.out then Sum.inr ⟨q.out, h⟩
  else Sum.inl ⟨σ.cycleOf q.out, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)⟩

theorem label_bijective {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    Function.Bijective (label σ) := by
  classical
  constructor
  · intro q r h
    have hqr : σ.SameCycle q.out r.out := by
      unfold label at h
      split at h <;> split at h
      · have he : q.out = r.out := congrArg Subtype.val (Sum.inr.inj h)
        rw [he]
      · contradiction
      · contradiction
      · exact (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr ‹σ q.out ≠ q.out›)
          (mem_support.mpr ‹σ r.out ≠ r.out›)).mpr (congrArg Subtype.val (Sum.inl.inj h))
    simpa only [cls_out] using (cls_iff σ q.out r.out).mpr hqr
  · rintro (c | x)
    · obtain ⟨a, ha⟩ := ((mem_cycleFactorsFinset_iff.mp c.prop).1).nonempty_support
      let q := cls σ a
      have hq : σ.SameCycle q.out a := (cls_iff σ _ _).mp (cls_out σ q)
      have hc : (c : Perm α) = σ.cycleOf a := (σ.eq_cycleOf_of_mem_cycleFactorsFinset_iff c c.prop a).mpr ha
      have ham : a ∈ σ.support := by
        apply support_cycleOf_le σ a
        rwa [← hc]
      have hqm : σ q.out ≠ q.out := mem_support.mp (hq.mem_support_iff.mpr ham)
      refine ⟨q, ?_⟩
      rw [label, dif_neg hqm]
      exact congrArg Sum.inl (Subtype.ext (hq.cycleOf_eq.trans hc.symm))
    · let q := cls σ x
      have hq : σ.SameCycle q.out x := (cls_iff σ _ _).mp (cls_out σ q)
      have he : q.out = (x : α) := hq.eq_of_right x.prop
      have hfix : σ q.out = q.out := he.symm ▸ x.prop
      refine ⟨q, ?_⟩
      rw [label, dif_pos hfix]
      exact congrArg Sum.inr (Subtype.ext he)

def labelSize {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) : CycleLabel σ → ℕ :=
  Sum.elim (fun c => (c : Perm α).support.card) (fun _ => 1)

theorem classSize_eq {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (q : Classes σ) :
    classSize σ q = labelSize σ (label σ q) := by
  unfold label
  split
  · rename_i h
    have hset (x : α) : cls σ x = q ↔ x = q.out := by
      have he : cls σ x = q ↔ cls σ x = cls σ q.out := by rw [cls_out]
      rw [he, cls_iff]
      exact ⟨fun hx => hx.eq_of_right h, fun hx => hx ▸ SameCycle.rfl⟩
    change Nat.card {x : α // cls σ x = q} = 1
    rw [Nat.card_congr ((Equiv.subtypeEquivRight hset).trans (Equiv.Set.singleton q.out : ↥({q.out} : Set α) ≃ PUnit.{1}))]
    simp
  · rename_i h
    have hset (x : α) : cls σ x = q ↔ x ∈ (σ.cycleOf q.out).support := by
      have he : cls σ x = q ↔ cls σ x = cls σ q.out := by rw [cls_out]
      rw [he, cls_iff, mem_support_cycleOf_iff' h]
      exact ⟨SameCycle.symm, SameCycle.symm⟩
    change Nat.card {x : α // cls σ x = q} = (σ.cycleOf q.out).support.card
    rw [Nat.card_congr (Equiv.subtypeEquivRight hset), Nat.card_eq_fintype_card]
    exact Fintype.card_coe _

theorem map_univ_equiv {α β γ : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → γ) :
    (Finset.univ : Finset α).val.map (f ∘ e) = (Finset.univ : Finset β).val.map f := by
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem classSizes_eq_parts {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    classSizes σ = σ.partition.parts := by
  classical
  let e := Equiv.ofBijective (label σ) (label_bijective σ)
  unfold classSizes
  trans (Finset.univ : Finset (CycleLabel σ)).val.map (labelSize σ)
  · have he : classSize σ = labelSize σ ∘ e := funext (classSize_eq σ)
    rw [he, map_univ_equiv]
  · rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.map_disjSum,
      parts_partition, cycleType, Finset.univ_eq_attach σ.cycleFactorsFinset, Finset.attach_val]
    simp only [labelSize, Sum.elim_inl, Sum.elim_inr]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Multiset.attach_map_val' σ.cycleFactorsFinset.val (fun c : Perm α => c.support.card)
    · change Multiset.map (Function.const (Function.fixedPoints σ) 1) Finset.univ.val = _
      rw [Multiset.map_const, ← Finset.card_def, Finset.card_univ, σ.card_fixedPoints, σ.sum_cycleType]

theorem cycleCount_eq_card {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    cycleCount σ = Nat.card (Classes σ) := by
  rw [cycleCount, ← classSizes_eq_parts]
  simp [classSizes, Nat.card_eq_fintype_card]

def invariants {α : Type*} (r : α → α → Prop) : Submodule ℝ (α → ℝ) where
  carrier := { f | ∀ x y, r x y → f y = f x }
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro f g hf hg x y h
    change f y + g y = f x + g x
    rw [hf x y h, hg x y h]
  smul_mem' := by
    intro c f hf x y h
    change c * f y = c * f x
    rw [hf x y h]

def invariantsEquiv {α : Type*} (r : α → α → Prop) : (Quot r → ℝ) ≃ₗ[ℝ] invariants r where
  toFun f := ⟨fun x => f (Quot.mk r x), fun x y h => congrArg f (Quot.sound h).symm⟩
  invFun f := Quot.lift f.val (fun x y h => (f.prop x y h).symm)
  left_inv f := by funext q; induction q using Quot.ind with | _ x => rfl
  right_inv f := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem finrank_invariants {α : Type*} [Fintype α] (r : α → α → Prop) :
    Module.finrank ℝ (invariants r) = Nat.card (Quot r) := by
  classical
  let _ : Fintype (Quot r) := Fintype.ofFinite _
  rw [← (invariantsEquiv r).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

abbrev fix {α : Type*} (σ : Perm α) : Submodule ℝ (α → ℝ) := invariants σ.SameCycle

theorem mem_fix {α : Type*} [Fintype α] (σ : Perm α) (f : α → ℝ) :
    f ∈ fix σ ↔ ∀ x, f (σ x) = f x := by
  constructor
  · intro h x
    exact h x (σ x) ⟨1, by simp⟩
  · intro h x y hh
    obtain ⟨k, rfl⟩ := hh.exists_nat_pow_eq
    clear hh
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply, h, ih]

theorem finrank_fix {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    Module.finrank ℝ (fix σ) = cycleCount σ := by
  rw [cycleCount_eq_card]
  exact finrank_invariants (Equiv.Perm.SameCycle.setoid σ).r

theorem fit_inter {α : Type*} [Fintype α] (σ τ : Perm α) :
    (fix σ ⊔ fix τ) ⊓ fix (σ * τ) = fix σ ⊓ fix τ := by
  classical
  apply le_antisymm
  · intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw.1
    have hu' := (mem_fix σ u).mp hu
    have hv' := (mem_fix τ v).mp hv
    have hw' := (mem_fix (σ*τ) (u+v)).mp hw.2
    have hrel (x : α) : u x - u (τ.symm x) = v x - v (σ x) := by
      have e := hw' (τ.symm x)
      have h := hv' (τ.symm x)
      simp only [Pi.add_apply, mul_apply, apply_symm_apply, hu'] at e h
      linarith
    have hmix : (∑ x : α, u x * v (σ x)) = ∑ x : α, u x * v x := by
      simpa only [hu'] using Equiv.sum_comp σ (fun x => u x * v x)
    have hzero : (∑ x : α, u x * (u x - u (τ.symm x))) = 0 := by
      simp_rw [hrel, mul_sub, Finset.sum_sub_distrib, hmix, sub_self]
    have hs := τ.symm.sum_comp (fun x => u x ^ 2)
    have hsquare : (∑ x : α, (u x - u (τ.symm x)) ^ 2) = 0 := by
      calc
        _ = ∑ x : α, (2 * (u x * (u x - u (τ.symm x))) + u (τ.symm x)^2 - u x^2) := by
          exact Finset.sum_congr rfl fun x _ => by ring
        _ = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, hs]
          ring
    have hvanish := (Finset.sum_eq_zero_iff_of_nonneg (fun x (_ : x ∈ Finset.univ) =>
      sq_nonneg (u x - u (τ.symm x)))).mp hsquare
    have hU (x : α) : u x = u (τ.symm x) := by
      have hx := hvanish x (Finset.mem_univ x)
      exact sub_eq_zero.mp ((sq_eq_zero_iff).mp hx)
    have hU' (x : α) : u (τ x) = u x := by
      simpa only [symm_apply_apply] using hU (τ x)
    have hV' (x : α) : v (σ x) = v x := by linarith [hrel x, hU x]
    exact ⟨(mem_fix σ _).mpr (fun x => by simp only [Pi.add_apply, hu', hV']),
      (mem_fix τ _).mpr (fun x => by simp only [Pi.add_apply, hU', hv'])⟩
  · intro w hw
    have hσ := (mem_fix σ w).mp hw.1
    have hτ := (mem_fix τ w).mp hw.2
    exact ⟨Submodule.mem_sup_left hw.1, (mem_fix _ w).mpr (fun x => by rw [mul_apply, hσ, hτ])⟩

theorem finrank_common {α : Type*} [Fintype α] (σ τ : Perm α) :
    Module.finrank ℝ (fix σ ⊓ fix τ : Submodule ℝ (α → ℝ)) = orbitCount σ τ := by
  have he : (fix σ ⊓ fix τ) = invariants (fun x y => y = σ x ∨ y = τ x) := by
    ext f
    rw [Submodule.mem_inf, mem_fix, mem_fix]
    change (∀ x, f (σ x) = f x) ∧ (∀ x, f (τ x) = f x) ↔
      ∀ x y, y = σ x ∨ y = τ x → f y = f x
    constructor
    · rintro ⟨h1, h2⟩ x y (rfl | rfl)
      · exact h1 x
      · exact h2 x
    · exact fun h => ⟨fun x => h x _ (Or.inl rfl), fun x => h x _ (Or.inr rfl)⟩
  rw [he, finrank_invariants, orbitCount]

theorem cycle_inequality {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Perm α) :
    cycleCount σ + cycleCount τ + cycleCount (σ * τ) ≤ Fintype.card α + 2 * orbitCount σ τ := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (fix σ) (fix τ)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (fix σ ⊔ fix τ) (fix (σ * τ))
  rw [fit_inter] at h2
  rw [finrank_fix, finrank_fix, finrank_common] at h1
  rw [finrank_fix, finrank_common] at h2
  have hle : Module.finrank ℝ ((fix σ ⊔ fix τ) ⊔ fix (σ * τ) : Submodule ℝ (α → ℝ)) ≤
      Fintype.card α := by
    calc
      _ ≤ Module.finrank ℝ (⊤ : Submodule ℝ (α → ℝ)) := Submodule.finrank_mono le_top
      _ = _ := by rw [finrank_top, Module.finrank_fintype_fun_eq_card]
  omega

theorem sign_count {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    sign σ = (-1 : ℤˣ) ^ (Fintype.card α + cycleCount σ) := by
  rw [sign_of_cycleType, sum_cycleType, cycleCount, parts_partition, Multiset.card_add,
    Multiset.card_replicate]
  have h := σ.support.card_le_univ
  have he : Fintype.card α + (σ.cycleType.card + (Fintype.card α - σ.support.card)) =
      σ.support.card + σ.cycleType.card + 2 * (Fintype.card α - σ.support.card) := by omega
  have ht : (-1 : ℤˣ) ^ (2 * (Fintype.card α - σ.support.card)) = 1 := by
    rw [pow_mul, Int.units_pow_two, one_pow]
  rw [he, pow_add (-1) (σ.support.card + σ.cycleType.card), ht, mul_one]

theorem cycle_euler {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Perm α) :
    ∃ g : ℕ, cycleCount σ + cycleCount τ + cycleCount (σ * τ) + 2 * g =
      Fintype.card α + 2 * orbitCount σ τ := by
  let n := Fintype.card α
  let a := cycleCount σ
  let b := cycleCount τ
  let c := cycleCount (σ * τ)
  have hs := map_mul sign σ τ
  rw [sign_count, sign_count, sign_count, ← pow_add] at hs
  have hz := congrArg (fun x : ℤˣ => (x : ℤ)) hs
  have hs' : (-1 : ℤ) ^ (n + c) = (-1) ^ ((n + a) + (n + b)) := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using hz
  have hmod := (neg_one_pow_eq_pow_mod_two (R := ℤ) (n+c)).symm.trans
    (hs'.trans (neg_one_pow_eq_pow_mod_two ((n+a)+(n+b))))
  have hp : (n + c) % 2 = ((n + a) + (n + b)) % 2 := by
    have hleft := Nat.mod_lt (n+c) (by decide : 0 < 2)
    have hright := Nat.mod_lt ((n+a)+(n+b)) (by decide : 0 < 2)
    interval_cases (n+c)%2 <;> interval_cases ((n+a)+(n+b))%2 <;> norm_num at hmod <;> rfl
  have hle := cycle_inequality σ τ
  change a+b+c ≤ n+2*orbitCount σ τ at hle
  refine ⟨(n+2*orbitCount σ τ-(a+b+c))/2, ?_⟩
  change a+b+c+2*((n+2*orbitCount σ τ-(a+b+c))/2) = n+2*orbitCount σ τ
  omega

theorem constant_on_cycles {α β : Type*} [Fintype α] (σ : Perm α) (f : α → β)
    (h : ∀ x, f (σ x) = f x) {x y : α} (hxy : σ.SameCycle x y) : f x = f y := by
  obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply, h, ← ih]

def mapClasses {α β : Type*} [Fintype α] (σ : Perm α) (τ : Perm β) (f : α → β)
    (h : ∀ x, cls τ (f (σ x)) = cls τ (f x)) : Classes σ → Classes τ :=
  Quotient.lift (fun x => cls τ (f x))
    (fun _ _ hxy => constant_on_cycles σ (fun x => cls τ (f x)) h hxy)

def projectRow {p : ℕ} (rows : Fin 2 → Perm (Fin p)) (x : Fin 2 × Fin p) : Fin p :=
  if x.1 = 0 then x.2 else rows 0 x.2

def normalizeRow {p : ℕ} (rows : Fin 2 → Perm (Fin p)) : (Fin 2 × Fin p) ≃ Fin 2 × Fin p where
  toFun x := (x.1, projectRow rows x)
  invFun x := (x.1, if x.1 = 0 then x.2 else (rows 0).symm x.2)
  left_inv x := by
    rcases x with ⟨i, x⟩
    by_cases h : i = 0 <;> simp [projectRow, h]
  right_inv x := by
    rcases x with ⟨i, x⟩
    by_cases h : i = 0 <;> simp [projectRow, h]

theorem row_step_zero {p : ℕ} (rows : Fin 2 → Perm (Fin p)) (x : Fin p) :
    (rowPerm rows * swapColumns p) (0, x) = (1, rows 1 x) := by
  simp [mul_apply, rowPerm, swapColumns, columnPerm]

theorem row_step_one {p : ℕ} (rows : Fin 2 → Perm (Fin p)) (x : Fin p) :
    (rowPerm rows * swapColumns p) (1, x) = (0, rows 0 x) := by
  simp [mul_apply, rowPerm, swapColumns, columnPerm]

theorem row_project_step {p : ℕ} (rows : Fin 2 → Perm (Fin p)) (x : Fin 2 × Fin p) :
    cls (rows 0 * rows 1) (projectRow rows ((rowPerm rows * swapColumns p) x)) =
      cls (rows 0 * rows 1) (projectRow rows x) := by
  rcases x with ⟨i, x⟩
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rw [row_step_zero]
    have h : projectRow rows ((1 : Fin 2), rows 1 x) = (rows 0 * rows 1) x := by
      simp [projectRow, mul_apply]
    rw [h, show projectRow rows ((0 : Fin 2), x) = x by simp [projectRow], cls_iff]
    exact (show (rows 0 * rows 1).SameCycle x ((rows 0 * rows 1) x) from ⟨1, by simp⟩).symm
  · rw [row_step_one]
    simp [projectRow]

theorem row_embed_step {p : ℕ} (rows : Fin 2 → Perm (Fin p)) (x : Fin p) :
    cls (rowPerm rows * swapColumns p) ((0 : Fin 2), (rows 0 * rows 1) x) =
      cls (rowPerm rows * swapColumns p) ((0 : Fin 2), x) := by
  rw [cls_iff]
  symm
  use (2 : ℤ)
  rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, pow_two, mul_apply,
    row_step_zero, row_step_one]
  rfl

def rowClassEquiv {p : ℕ} (rows : Fin 2 → Perm (Fin p)) :
    Classes (rowPerm rows * swapColumns p) ≃ Classes (rows 0 * rows 1) where
  toFun := mapClasses _ _ (projectRow rows) (row_project_step rows)
  invFun := mapClasses _ _ (fun x => ((0 : Fin 2), x)) (row_embed_step rows)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ x =>
      change cls (rowPerm rows * swapColumns p) ((0 : Fin 2), projectRow rows x) =
        cls (rowPerm rows * swapColumns p) x
      rcases x with ⟨i, x⟩
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · simp [projectRow]
      · rw [show projectRow rows ((1 : Fin 2), x) = rows 0 x by simp [projectRow]]
        rw [← row_step_one rows x, cls_iff]
        exact (show (rowPerm rows * swapColumns p).SameCycle (1,x)
          ((rowPerm rows * swapColumns p) (1,x)) from ⟨1, by simp⟩).symm
  right_inv q := by
    induction q using Quotient.inductionOn with
    | _ x =>
      change cls (rows 0 * rows 1) (projectRow rows ((0 : Fin 2), x)) = cls _ x
      simp [projectRow]

theorem row_classSize {p : ℕ} (rows : Fin 2 → Perm (Fin p))
    (q : Classes (rowPerm rows * swapColumns p)) :
    classSize (rowPerm rows * swapColumns p) q =
      2 * classSize (rows 0 * rows 1) (rowClassEquiv rows q) := by
  let σ := rowPerm rows * swapColumns p
  let τ := rows 0 * rows 1
  let e := rowClassEquiv rows
  let P (x : Fin p) := cls τ x = e q
  have h (x : Fin 2 × Fin p) : cls σ x = q ↔ P ((normalizeRow rows x).2) := by
    change cls σ x = q ↔ e (cls σ x) = e q
    exact e.injective.eq_iff.symm
  let norm := (normalizeRow rows).subtypeEquiv (p := fun x => cls σ x = q) (q := fun z => P z.2) h
  let prod : {x : Fin 2 × Fin p // P x.2} ≃ Fin 2 × {x : Fin p // P x} :=
    { toFun := fun x => (x.val.1, ⟨x.val.2, x.prop⟩)
      invFun := fun x => ⟨(x.1, x.2.val), x.2.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Nat.card {x : Fin 2 × Fin p // cls σ x = q} =
    2 * Nat.card {x : Fin p // P x}
  rw [Nat.card_congr (norm.trans prod), Nat.card_prod, Nat.card_fin]

theorem row_parts {p : ℕ} (rows : Fin 2 → Perm (Fin p)) :
    (rowPerm rows * swapColumns p).partition.parts =
      (rows 0 * rows 1).partition.parts.map (fun len => 2 * len) := by
  rw [← classSizes_eq_parts, ← classSizes_eq_parts]
  unfold classSizes
  rw [Multiset.map_map]
  have h : classSize (rowPerm rows * swapColumns p) =
      ((fun len : ℕ => 2 * len) ∘ classSize (rows 0 * rows 1)) ∘ rowClassEquiv rows :=
    funext (row_classSize rows)
  rw [h, map_univ_equiv]

def threeCycle : Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

theorem different_parts :
    ∃ rows rows' : Fin 2 → Equiv.Perm (Fin 3),
      (∀ i, (rows i).partition.parts = ({3} : Multiset ℕ) ∧
        (rows' i).partition.parts = ({3} : Multiset ℕ)) ∧
      (rowPerm rows * swapColumns 3).partition.parts = ({6} : Multiset ℕ) ∧
      (rowPerm rows' * swapColumns 3).partition.parts = Multiset.replicate 3 2 := by
  let rows : Fin 2 → Perm (Fin 3) := fun _ => threeCycle
  let rows' : Fin 2 → Perm (Fin 3) := fun i => if i = 0 then threeCycle else threeCycle⁻¹
  refine ⟨rows, rows', ?_, ?_, ?_⟩
  · decide
  · rw [row_parts]
    decide
  · rw [row_parts]
    decide

end OMA.X_mo_254756

theorem OMA.solution : type_of% @OMA.S_mo_254756.main := by
  refine ⟨?_, fun p rows => OMA.X_mo_254756.row_parts rows, OMA.X_mo_254756.different_parts⟩
  intro p q rows cols
  have h := OMA.X_mo_254756.cycle_euler
    (OMA.S_mo_254756.rowPerm rows) (OMA.S_mo_254756.columnPerm cols)
  simpa [mul_comm p q] using h
