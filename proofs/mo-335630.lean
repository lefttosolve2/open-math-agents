import OMAStatements.S_mo_335630
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace OMA.S_mo_335630

/-! ### Helper 1: Block permutations and unshuffle factorization -/

private lemma castAdd_ne_natAdd {k m : ℕ} (a : Fin k) (b : Fin m) :
    Fin.castAdd m a ≠ Fin.natAdd k b := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

private lemma fin_add_cases {k m : ℕ} (x : Fin (k + m)) :
    (∃ a : Fin k, x = Fin.castAdd m a) ∨ (∃ b : Fin m, x = Fin.natAdd k b) :=
  Fin.addCases (fun a => Or.inl ⟨a, rfl⟩) (fun b => Or.inr ⟨b, rfl⟩) x

private lemma fin_cons_update_zero {α : Type*} {k : ℕ} (v w : α) (u : Fin k → α) :
    Function.update (Fin.cons (α := fun _ => α) v u) (0 : Fin (k + 1)) w =
      Fin.cons (α := fun _ => α) w u := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

private lemma fin_cons_update_succ {α : Type*} {k : ℕ} (v w : α) (u : Fin k → α) (a : Fin k) :
    Function.update (Fin.cons (α := fun _ => α) v u) a.succ w =
      Fin.cons (α := fun _ => α) v (Function.update u a w) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Function.update_of_ne (Fin.succ_ne_zero a).symm]
  · by_cases h : j = a
    · subst h; simp
    · simp [Function.update_of_ne h, Function.update_of_ne (Fin.succ_injective _ |>.ne h)]

private def blockPerm {k m : ℕ} (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (k + m)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr α β)

private lemma blockPerm_castAdd {k m : ℕ} (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin m))
    (i : Fin k) : blockPerm α β (Fin.castAdd m i) = Fin.castAdd m (α i) := by
  simp [blockPerm, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]

private lemma blockPerm_natAdd {k m : ℕ} (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin m))
    (j : Fin m) : blockPerm α β (Fin.natAdd k j) = Fin.natAdd k (β j) := by
  simp [blockPerm, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]

private lemma blockPerm_mul {k m : ℕ} (α₁ α₂ : Equiv.Perm (Fin k)) (β₁ β₂ : Equiv.Perm (Fin m)) :
    blockPerm (α₁ * α₂) (β₁ * β₂) = blockPerm α₁ β₁ * blockPerm α₂ β₂ := by
  refine Equiv.ext fun i => ?_
  rcases fin_add_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · simp [Equiv.Perm.mul_apply, blockPerm_castAdd]
  · simp [Equiv.Perm.mul_apply, blockPerm_natAdd]

private lemma blockPerm_one {k m : ℕ} :
    blockPerm (1 : Equiv.Perm (Fin k)) (1 : Equiv.Perm (Fin m)) = 1 := by
  refine Equiv.ext fun i => ?_
  rcases fin_add_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · simp [blockPerm_castAdd]
  · simp [blockPerm_natAdd]

private lemma blockPerm_inv {k m : ℕ} (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin m)) :
    (blockPerm α β)⁻¹ = blockPerm α⁻¹ β⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← blockPerm_mul, mul_inv_cancel, mul_inv_cancel, blockPerm_one]

private lemma sign_blockPerm {k m : ℕ} (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (blockPerm α β) = Equiv.Perm.sign α * Equiv.Perm.sign β := by
  rw [blockPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private lemma mem_unshuffles_iff {k m : ℕ} {σ : Equiv.Perm (Fin (k + m))} :
    σ ∈ unshuffles k m ↔
      StrictMono (σ ∘ Fin.castAdd m) ∧ StrictMono (σ ∘ Fin.natAdd k) := by
  simp [unshuffles, StrictMono]

private lemma strictMono_eq_of_image_eq {α : Type*} [LinearOrder α] {k : ℕ}
    {f g : Fin k → α} (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.image f Finset.univ = Finset.image g Finset.univ) : f = g := by
  have hcardf : (Finset.image f Finset.univ).card = k := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  have h1 : f = (Finset.image f Finset.univ).orderEmbOfFin hcardf :=
    Finset.orderEmbOfFin_unique hcardf (fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)) hf
  have h2 : g = (Finset.image f Finset.univ).orderEmbOfFin hcardf :=
    Finset.orderEmbOfFin_unique hcardf
      (fun i => him.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ i)) hg
  exact h1.trans h2.symm

private lemma unshuffle_eq_of_image_eq {k m : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin (k + m))}
    (h₁ : σ₁ ∈ unshuffles k m) (h₂ : σ₂ ∈ unshuffles k m)
    (hcast : Finset.image (σ₁ ∘ Fin.castAdd m) Finset.univ =
             Finset.image (σ₂ ∘ Fin.castAdd m) Finset.univ) :
    σ₁ = σ₂ := by
  rw [mem_unshuffles_iff] at h₁ h₂
  have hnat : Finset.image (σ₁ ∘ Fin.natAdd k) Finset.univ =
              Finset.image (σ₂ ∘ Fin.natAdd k) Finset.univ := by
    ext x
    have hmem : ∀ (σ : Equiv.Perm (Fin (k + m))),
        x ∈ Finset.image (σ ∘ Fin.natAdd k) Finset.univ ↔
        x ∉ Finset.image (σ ∘ Fin.castAdd m) Finset.univ := by
      intro σ
      constructor
      · rintro hx hxc
        rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
        rcases Finset.mem_image.mp hxc with ⟨a, _, hab⟩
        exact castAdd_ne_natAdd a b (σ.injective hab)
      · intro hxc
        rcases fin_add_cases (σ.symm x) with ⟨a, ha⟩ | ⟨b, hb⟩
        · exfalso
          exact hxc (Finset.mem_image.mpr
            ⟨a, Finset.mem_univ a, by rw [Function.comp_apply, ← ha, Equiv.apply_symm_apply]⟩)
        · exact Finset.mem_image.mpr
            ⟨b, Finset.mem_univ b, by rw [Function.comp_apply, ← hb, Equiv.apply_symm_apply]⟩
    rw [hmem σ₁, hmem σ₂, hcast]
  have hfc := strictMono_eq_of_image_eq h₁.1 h₂.1 hcast
  have hfn := strictMono_eq_of_image_eq h₁.2 h₂.2 hnat
  refine Equiv.ext fun i => ?_
  rcases fin_add_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact congrFun hfc a
  · exact congrFun hfn b

private noncomputable def unshuffleFactor {k m : ℕ} (π : Equiv.Perm (Fin (k + m))) :
    {σ : Equiv.Perm (Fin (k + m)) // σ ∈ unshuffles k m} ×
      Equiv.Perm (Fin k) × Equiv.Perm (Fin m) :=
  let s₁ : Finset (Fin (k + m)) := Finset.image (π ∘ Fin.castAdd m) Finset.univ
  let s₂ : Finset (Fin (k + m)) := Finset.image (π ∘ Fin.natAdd k) Finset.univ
  have hs₁ : s₁.card = k := by
    rw [Finset.card_image_of_injective _ (π.injective.comp (Fin.castAdd_injective k m)),
      Finset.card_fin]
  have hs₂ : s₂.card = m := by
    rw [Finset.card_image_of_injective _ (π.injective.comp (Fin.natAdd_injective m k)),
      Finset.card_fin]
  let e₁ : Fin k ≃o s₁ := s₁.orderIsoOfFin hs₁
  let e₂ : Fin m ≃o s₂ := s₂.orderIsoOfFin hs₂
  let f : Fin (k + m) → Fin (k + m) :=
    Fin.addCases (fun i => (e₁ i).val) (fun j => (e₂ j).val)
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases fin_add_cases a with ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
    rcases fin_add_cases b with ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩
    · simp only [f, Fin.addCases_left] at hab
      rw [e₁.injective (Subtype.ext hab)]
    · simp only [f, Fin.addCases_left, Fin.addCases_right] at hab
      exfalso
      have hmem1 : (e₁ i₁).val ∈ s₁ := (e₁ i₁).property
      have hmem2 : (e₂ j₂).val ∈ s₂ := (e₂ j₂).property
      rw [hab] at hmem1
      rcases Finset.mem_image.mp hmem1 with ⟨a', _, ha'⟩
      rcases Finset.mem_image.mp hmem2 with ⟨b', _, hb'⟩
      exact castAdd_ne_natAdd a' b' (π.injective (ha'.trans hb'.symm))
    · simp only [f, Fin.addCases_left, Fin.addCases_right] at hab
      exfalso
      have hmem1 : (e₂ j₁).val ∈ s₂ := (e₂ j₁).property
      have hmem2 : (e₁ i₂).val ∈ s₁ := (e₁ i₂).property
      rw [hab] at hmem1
      rcases Finset.mem_image.mp hmem1 with ⟨b', _, hb'⟩
      rcases Finset.mem_image.mp hmem2 with ⟨a', _, ha'⟩
      exact castAdd_ne_natAdd a' b' (π.injective (ha'.trans hb'.symm))
    · simp only [f, Fin.addCases_right] at hab
      rw [e₂.injective (Subtype.ext hab)]
  let σ : Equiv.Perm (Fin (k + m)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ : σ ∈ unshuffles k m := by
    rw [mem_unshuffles_iff]
    constructor
    · intro i j hij
      simp only [σ, Function.comp_apply, Equiv.ofBijective_apply, f, Fin.addCases_left]
      exact e₁.strictMono hij
    · intro i j hij
      simp only [σ, Function.comp_apply, Equiv.ofBijective_apply, f, Fin.addCases_right]
      exact e₂.strictMono hij
  let αf : Fin k → Fin k := fun i =>
    e₁.symm ⟨π (Fin.castAdd m i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hα_inj : Function.Injective αf := by
    intro i j hij
    have h1 := congrArg (fun x => (e₁ x).val) hij
    simp only [αf, OrderIso.apply_symm_apply] at h1
    exact Fin.castAdd_injective k m (π.injective h1)
  let α : Equiv.Perm (Fin k) := Equiv.ofBijective αf (Finite.injective_iff_bijective.mp hα_inj)
  let βf : Fin m → Fin m := fun j =>
    e₂.symm ⟨π (Fin.natAdd k j), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  have hβ_inj : Function.Injective βf := by
    intro i j hij
    have h1 := congrArg (fun x => (e₂ x).val) hij
    simp only [βf, OrderIso.apply_symm_apply] at h1
    exact Fin.natAdd_injective m k (π.injective h1)
  let β : Equiv.Perm (Fin m) := Equiv.ofBijective βf (Finite.injective_iff_bijective.mp hβ_inj)
  (⟨σ, hσ⟩, α, β)

private lemma unshuffleFactor_spec {k m : ℕ} (π : Equiv.Perm (Fin (k + m))) :
    (unshuffleFactor π).1.1 * blockPerm (unshuffleFactor π).2.1 (unshuffleFactor π).2.2 = π := by
  refine Equiv.ext fun x => ?_
  rcases fin_add_cases x with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · simp only [Equiv.Perm.mul_apply, blockPerm_castAdd, unshuffleFactor, Equiv.ofBijective_apply,
      Fin.addCases_left]
    exact congrArg Subtype.val
      ((Finset.image (π ∘ Fin.castAdd m) Finset.univ).orderIsoOfFin _ |>.apply_symm_apply _)
  · simp only [Equiv.Perm.mul_apply, blockPerm_natAdd, unshuffleFactor, Equiv.ofBijective_apply,
      Fin.addCases_right]
    exact congrArg Subtype.val
      ((Finset.image (π ∘ Fin.natAdd k) Finset.univ).orderIsoOfFin _ |>.apply_symm_apply _)

private noncomputable def unshuffleEquiv (k m : ℕ) :
    ({σ : Equiv.Perm (Fin (k + m)) // σ ∈ unshuffles k m} ×
      Equiv.Perm (Fin k) × Equiv.Perm (Fin m)) ≃ Equiv.Perm (Fin (k + m)) where
  toFun p := p.1.1 * blockPerm p.2.1 p.2.2
  invFun := unshuffleFactor
  left_inv p := by
    rcases p with ⟨⟨σ, hσ⟩, α, β⟩
    set π := σ * blockPerm α β
    set q := unshuffleFactor π
    have hq : q.1.1 * blockPerm q.2.1 q.2.2 = π := unshuffleFactor_spec π
    have hcast : Finset.image (q.1.1 ∘ Fin.castAdd m) Finset.univ =
                 Finset.image (σ ∘ Fin.castAdd m) Finset.univ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨α (q.2.1.symm i), ?_⟩
        have h := congrArg (fun τ => τ (Fin.castAdd m (q.2.1.symm i))) hq
        simp only [π, Equiv.Perm.mul_apply, blockPerm_castAdd] at h
        rw [Equiv.apply_symm_apply] at h
        exact h.symm
      · rintro ⟨i, rfl⟩
        refine ⟨q.2.1 (α.symm i), ?_⟩
        have h := congrArg (fun τ => τ (Fin.castAdd m (α.symm i))) hq
        simp only [π, Equiv.Perm.mul_apply, blockPerm_castAdd] at h
        rw [Equiv.apply_symm_apply] at h
        exact h
    have hσeq : q.1.1 = σ := unshuffle_eq_of_image_eq q.1.2 hσ hcast
    have hbp : blockPerm q.2.1 q.2.2 = blockPerm α β := by
      have : q.1.1 * blockPerm q.2.1 q.2.2 = σ * blockPerm α β := hq
      rw [hσeq] at this
      exact mul_left_cancel this
    have hα : q.2.1 = α := by
      refine Equiv.ext fun i => ?_
      have := congrArg (fun τ => τ (Fin.castAdd m i)) hbp
      simp only [blockPerm_castAdd] at this
      exact Fin.castAdd_injective k m this
    have hβ : q.2.2 = β := by
      refine Equiv.ext fun j => ?_
      have := congrArg (fun τ => τ (Fin.natAdd k j)) hbp
      simp only [blockPerm_natAdd] at this
      exact Fin.natAdd_injective m k this
    exact Prod.ext (Subtype.ext hσeq) (Prod.ext hα hβ)
  right_inv := unshuffleFactor_spec

/-! ### Helper 2: Alternatingness and linearity of `cochainDiffEval` (Part 1) -/

private def extendSucc {N : ℕ} (π : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (N + 1)) :=
  (finCongr (Nat.add_comm 1 N)).permCongr (blockPerm (1 : Equiv.Perm (Fin 1)) π)

private lemma extendSucc_zero {N : ℕ} (π : Equiv.Perm (Fin N)) :
    extendSucc π 0 = 0 := by
  simp only [extendSucc, Equiv.permCongr_apply]
  have h1 : (finCongr (Nat.add_comm 1 N)).symm (0 : Fin (N + 1)) = Fin.castAdd N (0 : Fin 1) := by
    ext; simp
  rw [h1, blockPerm_castAdd, Equiv.Perm.one_apply]
  rfl

private lemma extendSucc_succ {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) :
    extendSucc π i.succ = (π i).succ := by
  simp only [extendSucc, Equiv.permCongr_apply]
  have h1 : (finCongr (Nat.add_comm 1 N)).symm i.succ = Fin.natAdd 1 i := by
    ext; simp; omega
  rw [h1, blockPerm_natAdd]
  ext; simp

private lemma sign_extendSucc {N : ℕ} (π : Equiv.Perm (Fin N)) :
    Equiv.Perm.sign (extendSucc π) = Equiv.Perm.sign π := by
  rw [extendSucc, Equiv.Perm.sign_permCongr, sign_blockPerm, map_one, one_mul]

private lemma cons_comp_perm {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] {k : ℕ} (f : L [⋀^Fin (k + 1)]→ₗ[R] M)
    (v : L) (w : Fin k → L) (α : Equiv.Perm (Fin k)) :
    f (Fin.cons v (w ∘ α)) = (Equiv.Perm.sign α : ℤ) • f (Fin.cons v w) := by
  have hcomp : Fin.cons v (w ∘ α) = (Fin.cons v w) ∘ extendSucc α := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [extendSucc_zero]
    · simp [extendSucc_succ]
  rw [hcomp, f.map_perm, sign_extendSucc]
  rfl

private lemma int_sign_sq_smul {M : Type*} [AddCommGroup M] {α : Type*} [DecidableEq α]
    [Fintype α] (σ : Equiv.Perm α) (x : M) :
    (Equiv.Perm.sign σ : ℤ) • ((Equiv.Perm.sign σ : ℤ) • x) = x := by
  rw [smul_smul]
  have h : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  rw [h, one_smul]

private lemma cochainDiffEval_term_blockPerm {R L M : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [AddCommGroup M] [Module R M] {m k : ℕ}
    (μ : L [⋀^Fin m]→ₗ[R] L) (ω : L [⋀^Fin (k + 1)]→ₗ[R] M) (x : Fin (k + m) → L)
    (σ : Equiv.Perm (Fin (k + m))) (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin m)) :
    (Equiv.Perm.sign (σ * blockPerm α β) : ℤ) •
        ω (Fin.cons (μ (x ∘ (σ * blockPerm α β) ∘ Fin.natAdd k))
          (x ∘ (σ * blockPerm α β) ∘ Fin.castAdd m)) =
      (Equiv.Perm.sign σ : ℤ) •
        ω (Fin.cons (μ (x ∘ σ ∘ Fin.natAdd k)) (x ∘ σ ∘ Fin.castAdd m)) := by
  have hnat : x ∘ (σ * blockPerm α β) ∘ Fin.natAdd k = (x ∘ σ ∘ Fin.natAdd k) ∘ β := by
    funext j; simp [blockPerm_natAdd]
  have hcast : x ∘ (σ * blockPerm α β) ∘ Fin.castAdd m = (x ∘ σ ∘ Fin.castAdd m) ∘ α := by
    funext i; simp [blockPerm_castAdd]
  rw [hnat, hcast, μ.map_perm, cons_comp_perm]
  have hsmul0 : ω (Fin.cons (Equiv.Perm.sign β • μ (x ∘ σ ∘ Fin.natAdd k))
      (x ∘ σ ∘ Fin.castAdd m)) =
      (Equiv.Perm.sign β : ℤ) • ω (Fin.cons (μ (x ∘ σ ∘ Fin.natAdd k))
        (x ∘ σ ∘ Fin.castAdd m)) := by
    have h1 : Fin.cons (α := fun _ => L) (Equiv.Perm.sign β • μ (x ∘ σ ∘ Fin.natAdd k))
        (x ∘ σ ∘ Fin.castAdd m) =
        Function.update (Fin.cons (α := fun _ => L) (μ (x ∘ σ ∘ Fin.natAdd k))
          (x ∘ σ ∘ Fin.castAdd m)) (0 : Fin (k + 1))
          (((Equiv.Perm.sign β : ℤ) : R) • μ (x ∘ σ ∘ Fin.natAdd k)) := by
      rw [fin_cons_update_zero, Units.smul_def, Int.cast_smul_eq_zsmul R]
    rw [h1, ω.map_update_smul, Int.cast_smul_eq_zsmul R, fin_cons_update_zero]
  rw [hsmul0, map_mul, sign_blockPerm, Units.val_mul, Units.val_mul]
  rw [mul_smul, mul_smul]
  rw [smul_comm (Equiv.Perm.sign β : ℤ) (Equiv.Perm.sign α : ℤ),
    int_sign_sq_smul α, int_sign_sq_smul β]

private lemma cochainDiffEval_map_eq_zero_of_eq {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {m k : ℕ} (μ : L [⋀^Fin m]→ₗ[R] L) (ω : L [⋀^Fin (k + 1)]→ₗ[R] R)
    (x : Fin (k + m) → L) {a b : Fin (k + m)} (hx : x a = x b) (hab : a ≠ b) :
    cochainDiffEval μ ω x = 0 := by
  unfold cochainDiffEval
  let f : Equiv.Perm (Fin (k + m)) → R := fun σ =>
    (Equiv.Perm.sign σ : ℤ) •
      ω (Fin.cons (μ (x ∘ σ ∘ Fin.natAdd k)) (x ∘ σ ∘ Fin.castAdd m))
  let g : (σ : Equiv.Perm (Fin (k + m))) → σ ∈ unshuffles k m → Equiv.Perm (Fin (k + m)) :=
    fun σ _ => (unshuffleFactor (Equiv.swap a b * σ)).1.1
  have hxswap : x ∘ Equiv.swap a b = x := by
    funext i
    by_cases hi : i = a
    · subst hi; simp [Equiv.swap_apply_left, hx]
    · by_cases hi2 : i = b
      · subst hi2; simp [Equiv.swap_apply_right, hx]
      · simp [Equiv.swap_apply_of_ne_of_ne hi hi2]
  have hfg : ∀ σ (hσ : σ ∈ unshuffles k m), f (g σ hσ) = -f σ := by
    intro σ hσ
    set p := unshuffleFactor (Equiv.swap a b * σ)
    have hp : p.1.1 * blockPerm p.2.1 p.2.2 = Equiv.swap a b * σ :=
      unshuffleFactor_spec (Equiv.swap a b * σ)
    have h1 := cochainDiffEval_term_blockPerm μ ω x p.1.1 p.2.1 p.2.2
    rw [hp] at h1
    change f p.1.1 = -f σ
    dsimp only [f]
    rw [← h1]
    have hcomp1 : x ∘ (Equiv.swap a b * σ) ∘ Fin.natAdd k = x ∘ σ ∘ Fin.natAdd k := by
      funext j
      change (x ∘ Equiv.swap a b) (σ (Fin.natAdd k j)) = x (σ (Fin.natAdd k j))
      rw [hxswap]
    have hcomp2 : x ∘ (Equiv.swap a b * σ) ∘ Fin.castAdd m = x ∘ σ ∘ Fin.castAdd m := by
      funext i
      change (x ∘ Equiv.swap a b) (σ (Fin.castAdd m i)) = x (σ (Fin.castAdd m i))
      rw [hxswap]
    rw [hcomp1, hcomp2, map_mul, Equiv.Perm.sign_swap hab, Units.val_mul, Units.val_neg,
      Units.val_one, neg_one_mul, neg_smul]
  have hg_invol : ∀ σ (hσ : σ ∈ unshuffles k m),
      g (g σ hσ) (unshuffleFactor (Equiv.swap a b * σ)).1.2 = σ := by
    intro σ hσ
    set p := unshuffleFactor (Equiv.swap a b * σ)
    have hp : p.1.1 * blockPerm p.2.1 p.2.2 = Equiv.swap a b * σ :=
      unshuffleFactor_spec (Equiv.swap a b * σ)
    have h2 : Equiv.swap a b * p.1.1 = σ * blockPerm p.2.1⁻¹ p.2.2⁻¹ := by
      rw [← blockPerm_inv]
      have hmul : (Equiv.swap a b * p.1.1) * blockPerm p.2.1 p.2.2 = σ := by
        rw [mul_assoc, hp, ← mul_assoc, Equiv.swap_mul_self, one_mul]
      exact eq_mul_inv_of_mul_eq hmul
    have h3 : unshuffleFactor (Equiv.swap a b * p.1.1) =
        (⟨σ, hσ⟩, p.2.1⁻¹, p.2.2⁻¹) := by
      rw [h2]
      exact (unshuffleEquiv k m).left_inv (⟨σ, hσ⟩, p.2.1⁻¹, p.2.2⁻¹)
    exact congrArg (fun q => q.1.1) h3
  apply Finset.sum_involution g
  · intro σ hσ
    change f σ + f (g σ hσ) = 0
    rw [hfg σ hσ, add_neg_cancel]
  · intro σ hσ hne heq
    exfalso
    set p := unshuffleFactor (Equiv.swap a b * σ)
    have hp : p.1.1 * blockPerm p.2.1 p.2.2 = Equiv.swap a b * σ :=
      unshuffleFactor_spec (Equiv.swap a b * σ)
    have hpeq : p.1.1 = σ := heq
    rw [hpeq] at hp
    have hsw : blockPerm p.2.1 p.2.2 = Equiv.swap (σ.symm a) (σ.symm b) := by
      refine Equiv.ext fun i => ?_
      apply σ.injective
      have := congrArg (fun τ => τ i) hp
      simp only [Equiv.Perm.mul_apply] at this
      rw [this]
      by_cases hi1 : i = σ.symm a
      · subst hi1; simp [Equiv.swap_apply_left]
      · by_cases hi2 : i = σ.symm b
        · subst hi2; simp [Equiv.swap_apply_right]
        · have h1 : σ i ≠ a := fun h => hi1 (by rw [← h, Equiv.symm_apply_apply])
          have h2 : σ i ≠ b := fun h => hi2 (by rw [← h, Equiv.symm_apply_apply])
          simp [Equiv.swap_apply_of_ne_of_ne hi1 hi2, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hsame : (∃ i₁ i₂ : Fin k, σ.symm a = Fin.castAdd m i₁ ∧ σ.symm b = Fin.castAdd m i₂) ∨
        (∃ j₁ j₂ : Fin m, σ.symm a = Fin.natAdd k j₁ ∧ σ.symm b = Fin.natAdd k j₂) := by
      rcases fin_add_cases (σ.symm a) with ⟨i₁, hi₁⟩ | ⟨j₁, hj₁⟩ <;>
      rcases fin_add_cases (σ.symm b) with ⟨i₂, hi₂⟩ | ⟨j₂, hj₂⟩
      · exact Or.inl ⟨i₁, i₂, hi₁, hi₂⟩
      · exfalso
        have := congrArg (fun τ => τ (Fin.castAdd m i₁)) hsw
        rw [blockPerm_castAdd, ← hi₁, Equiv.swap_apply_left, hj₂] at this
        exact castAdd_ne_natAdd (p.2.1 i₁) j₂ this
      · exfalso
        have := congrArg (fun τ => τ (Fin.natAdd k j₁)) hsw
        rw [blockPerm_natAdd, ← hj₁, Equiv.swap_apply_left, hi₂] at this
        exact (castAdd_ne_natAdd i₂ (p.2.2 j₁)) this.symm
      · exact Or.inr ⟨j₁, j₂, hj₁, hj₂⟩
    apply hne
    rcases hsame with ⟨i₁, i₂, hi₁, hi₂⟩ | ⟨j₁, j₂, hj₁, hj₂⟩
    · have hne12 : i₁ ≠ i₂ := by
        intro h; subst h; exact hab (σ.symm.injective (hi₁.trans hi₂.symm))
      have hω0 : ω (Fin.cons (μ (x ∘ σ ∘ Fin.natAdd k)) (x ∘ σ ∘ Fin.castAdd m)) = 0 := by
        apply ω.map_eq_zero_of_eq (i := i₁.succ) (j := i₂.succ)
        · simp only [Fin.cons_succ, Function.comp_apply, ← hi₁, ← hi₂, Equiv.apply_symm_apply, hx]
        · exact Fin.succ_injective _ |>.ne hne12
      rw [hω0, smul_zero]
    · have hne12 : j₁ ≠ j₂ := by
        intro h; subst h; exact hab (σ.symm.injective (hj₁.trans hj₂.symm))
      have hμ0 : μ (x ∘ σ ∘ Fin.natAdd k) = 0 := by
        apply μ.map_eq_zero_of_eq (i := j₁) (j := j₂)
        · simp only [Function.comp_apply, ← hj₁, ← hj₂, Equiv.apply_symm_apply, hx]
        · exact hne12
      have hω0 : ω (Fin.cons (μ (x ∘ σ ∘ Fin.natAdd k)) (x ∘ σ ∘ Fin.castAdd m)) = 0 := by
        rw [hμ0]
        exact ω.map_coord_zero 0 (by simp)
      rw [hω0, smul_zero]
  · intro σ hσ
    exact hg_invol σ hσ
  · intro σ _
    exact (unshuffleFactor (Equiv.swap a b * σ)).1.2

private lemma cochainDiffEval_map_update_add {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {m k : ℕ} (μ : L [⋀^Fin m]→ₗ[R] L) (ω : L [⋀^Fin (k + 1)]→ₗ[R] R)
    (x : Fin (k + m) → L) (i : Fin (k + m)) (u v : L) :
    cochainDiffEval μ ω (Function.update x i (u + v)) =
      cochainDiffEval μ ω (Function.update x i u) +
      cochainDiffEval μ ω (Function.update x i v) := by
  unfold cochainDiffEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← smul_add]
  congr 1
  rcases fin_add_cases (σ.symm i) with ⟨a, ha⟩ | ⟨b, hb⟩
  · have hnat : ∀ w, Function.update x i w ∘ σ ∘ Fin.natAdd k = x ∘ σ ∘ Fin.natAdd k := by
      intro w; funext j
      simp only [Function.comp_apply]
      apply Function.update_of_ne
      intro heq
      have := congrArg σ.symm heq
      rw [Equiv.symm_apply_apply, ha] at this
      exact castAdd_ne_natAdd a j this.symm
    have hcast : ∀ w, Function.update x i w ∘ σ ∘ Fin.castAdd m =
        Function.update (x ∘ σ ∘ Fin.castAdd m) a w := by
      intro w; funext j
      by_cases hj : j = a
      · subst hj
        have hσa : σ (Fin.castAdd m j) = i := by rw [← ha, Equiv.apply_symm_apply]
        simp [Function.comp_apply, hσa]
      · have hσj : σ (Fin.castAdd m j) ≠ i := by
          intro h
          have := congrArg σ.symm h
          rw [Equiv.symm_apply_apply, ha] at this
          exact hj (Fin.castAdd_injective k m this)
        simp [Function.comp_apply, Function.update_of_ne hσj, Function.update_of_ne hj]
    rw [hnat, hnat, hnat, hcast, hcast, hcast,
      ← fin_cons_update_succ, ← fin_cons_update_succ, ← fin_cons_update_succ, ω.map_update_add]
  · have hcast : ∀ w, Function.update x i w ∘ σ ∘ Fin.castAdd m = x ∘ σ ∘ Fin.castAdd m := by
      intro w; funext j
      simp only [Function.comp_apply]
      apply Function.update_of_ne
      intro heq
      have := congrArg σ.symm heq
      rw [Equiv.symm_apply_apply, hb] at this
      exact castAdd_ne_natAdd j b this
    have hnat : ∀ w, Function.update x i w ∘ σ ∘ Fin.natAdd k =
        Function.update (x ∘ σ ∘ Fin.natAdd k) b w := by
      intro w; funext j
      by_cases hj : j = b
      · subst hj
        have hσb : σ (Fin.natAdd k j) = i := by rw [← hb, Equiv.apply_symm_apply]
        simp [Function.comp_apply, hσb]
      · have hσj : σ (Fin.natAdd k j) ≠ i := by
          intro h
          have := congrArg σ.symm h
          rw [Equiv.symm_apply_apply, hb] at this
          exact hj (Fin.natAdd_injective m k this)
        simp [Function.comp_apply, Function.update_of_ne hσj, Function.update_of_ne hj]
    have hcons0 : ∀ z, Fin.cons (α := fun _ => L) z (x ∘ σ ∘ Fin.castAdd m) =
        Function.update (Fin.cons (α := fun _ => L) (0 : L) (x ∘ σ ∘ Fin.castAdd m))
          (0 : Fin (k + 1)) z := fun z => (fin_cons_update_zero (0 : L) z _).symm
    rw [hcast, hcast, hcast, hnat, hnat, hnat, μ.map_update_add,
      hcons0 (μ (Function.update (x ∘ σ ∘ Fin.natAdd k) b u) + μ (Function.update (x ∘ σ ∘ Fin.natAdd k) b v)),
      ω.map_update_add, ← hcons0, ← hcons0]

private lemma cochainDiffEval_map_update_smul {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {m k : ℕ} (μ : L [⋀^Fin m]→ₗ[R] L) (ω : L [⋀^Fin (k + 1)]→ₗ[R] R)
    (x : Fin (k + m) → L) (i : Fin (k + m)) (c : R) (u : L) :
    cochainDiffEval μ ω (Function.update x i (c • u)) =
      c • cochainDiffEval μ ω (Function.update x i u) := by
  unfold cochainDiffEval
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_comm]
  congr 1
  rcases fin_add_cases (σ.symm i) with ⟨a, ha⟩ | ⟨b, hb⟩
  · have hnat : ∀ w, Function.update x i w ∘ σ ∘ Fin.natAdd k = x ∘ σ ∘ Fin.natAdd k := by
      intro w; funext j
      simp only [Function.comp_apply]
      apply Function.update_of_ne
      intro heq
      have := congrArg σ.symm heq
      rw [Equiv.symm_apply_apply, ha] at this
      exact castAdd_ne_natAdd a j this.symm
    have hcast : ∀ w, Function.update x i w ∘ σ ∘ Fin.castAdd m =
        Function.update (x ∘ σ ∘ Fin.castAdd m) a w := by
      intro w; funext j
      by_cases hj : j = a
      · subst hj
        have hσa : σ (Fin.castAdd m j) = i := by rw [← ha, Equiv.apply_symm_apply]
        simp [Function.comp_apply, hσa]
      · have hσj : σ (Fin.castAdd m j) ≠ i := by
          intro h
          have := congrArg σ.symm h
          rw [Equiv.symm_apply_apply, ha] at this
          exact hj (Fin.castAdd_injective k m this)
        simp [Function.comp_apply, Function.update_of_ne hσj, Function.update_of_ne hj]
    rw [hnat, hnat, hcast, hcast, ← fin_cons_update_succ, ← fin_cons_update_succ,
      ω.map_update_smul]
  · have hcast : ∀ w, Function.update x i w ∘ σ ∘ Fin.castAdd m = x ∘ σ ∘ Fin.castAdd m := by
      intro w; funext j
      simp only [Function.comp_apply]
      apply Function.update_of_ne
      intro heq
      have := congrArg σ.symm heq
      rw [Equiv.symm_apply_apply, hb] at this
      exact castAdd_ne_natAdd j b this
    have hnat : ∀ w, Function.update x i w ∘ σ ∘ Fin.natAdd k =
        Function.update (x ∘ σ ∘ Fin.natAdd k) b w := by
      intro w; funext j
      by_cases hj : j = b
      · subst hj
        have hσb : σ (Fin.natAdd k j) = i := by rw [← hb, Equiv.apply_symm_apply]
        simp [Function.comp_apply, hσb]
      · have hσj : σ (Fin.natAdd k j) ≠ i := by
          intro h
          have := congrArg σ.symm h
          rw [Equiv.symm_apply_apply, hb] at this
          exact hj (Fin.natAdd_injective m k this)
        simp [Function.comp_apply, Function.update_of_ne hσj, Function.update_of_ne hj]
    have hcons0 : ∀ z, Fin.cons (α := fun _ => L) z (x ∘ σ ∘ Fin.castAdd m) =
        Function.update (Fin.cons (α := fun _ => L) (0 : L) (x ∘ σ ∘ Fin.castAdd m))
          (0 : Fin (k + 1)) z := fun z => (fin_cons_update_zero (0 : L) z _).symm
    rw [hcast, hcast, hnat, hnat, μ.map_update_smul,
      hcons0 (c • μ (Function.update (x ∘ σ ∘ Fin.natAdd k) b u)),
      ω.map_update_smul, ← hcons0]

private def cochainDiffAlt {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] {m k : ℕ}
    (μ : L [⋀^Fin m]→ₗ[R] L) (ω : L [⋀^Fin (k + 1)]→ₗ[R] R) :
    L [⋀^Fin (k + m)]→ₗ[R] R where
  toFun := cochainDiffEval μ ω
  map_update_add' x i u v := by convert cochainDiffEval_map_update_add μ ω x i u v
  map_update_smul' x i c u := by convert cochainDiffEval_map_update_smul μ ω x i c u
  map_eq_zero_of_eq' x i j hx hij := cochainDiffEval_map_eq_zero_of_eq μ ω x hx hij

private def cochainDiffLin {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] (m k : ℕ)
    (μ : L [⋀^Fin m]→ₗ[R] L) :
    (L [⋀^Fin (k + 1)]→ₗ[R] R) →ₗ[R] (L [⋀^Fin (k + m)]→ₗ[R] R) where
  toFun := cochainDiffAlt μ
  map_add' ω₁ ω₂ := by
    ext x
    change cochainDiffEval μ (ω₁ + ω₂) x = cochainDiffEval μ ω₁ x + cochainDiffEval μ ω₂ x
    simp [cochainDiffEval, Finset.sum_add_distrib, smul_add]
  map_smul' c ω := by
    ext x
    change cochainDiffEval μ (c • ω) x = c • cochainDiffEval μ ω x
    simp only [cochainDiffEval, AlternatingMap.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring

/-! ### Helper 3: Universal antisymmetrization identity (Part 2) -/

private lemma sign_addRight_odd (n : ℕ) (r : Fin (n + (n + 1))) :
    Equiv.Perm.sign (Equiv.addRight r) = 1 := by
  have hrot : Equiv.addRight (1 : Fin (n + (n + 1))) = finRotate (n + (n + 1)) := by
    refine Equiv.ext fun i => ?_
    change i + 1 = finRotate (n + (n + 1)) i
    exact (finRotate_apply i).symm
  have hsign1 : Equiv.Perm.sign (Equiv.addRight (1 : Fin (n + (n + 1)))) = 1 := by
    rw [hrot, sign_finRotate]
    have heven : Even (n + n) := ⟨n, rfl⟩
    change (-1 : ℤˣ) ^ (n + n) = 1
    exact heven.neg_one_pow
  have hpow : ∀ t : ℕ, Equiv.addRight (Fin.ofNat (n + (n + 1)) t) =
      (Equiv.addRight (1 : Fin (n + (n + 1)))) ^ t := by
    intro t
    induction t with
    | zero =>
      refine Equiv.ext fun i => ?_
      change i + 0 = i
      simp
    | succ t ih =>
      rw [pow_succ, ← ih]
      refine Equiv.ext fun i => ?_
      change i + Fin.ofNat (n + (n + 1)) (t + 1) = (i + 1) + Fin.ofNat (n + (n + 1)) t
      have h1 : Fin.ofNat (n + (n + 1)) (t + 1) = Fin.ofNat (n + (n + 1)) t + 1 := by
        ext
        simp [Fin.ofNat, Fin.val_add]
      rw [h1]
      abel
  have hr : r = Fin.ofNat (n + (n + 1)) r.val := by
    ext
    simp [Fin.ofNat, Nat.mod_eq_of_lt r.isLt]
  rw [hr, hpow r.val, map_pow, hsign1, one_pow]

private lemma antisym_jacobiCyc_eq {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (n : ℕ) (μ : L [⋀^Fin (n + 1)]→ₗ[R] L) (x : Fin (n + (n + 1)) → L) :
    ∑ π : Equiv.Perm (Fin (n + (n + 1))),
      (Equiv.Perm.sign π : ℤ) • jacobiCyc μ (x ∘ π) =
      ((n + (n + 1)) * n.factorial * (n + 1).factorial : ℕ) • jacobiSh μ x := by
  unfold jacobiCyc
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ r : Fin (n + (n + 1)),
      ∑ π : Equiv.Perm (Fin (n + (n + 1))),
        (Equiv.Perm.sign π : ℤ) •
          μ (Fin.cons (μ (x ∘ π ∘ Equiv.addRight r ∘ Fin.natAdd n))
            (x ∘ π ∘ Equiv.addRight r ∘ Fin.castAdd (n + 1))) =
      (n.factorial * (n + 1).factorial : ℕ) • jacobiSh μ x := by
    intro r
    let reidx : Equiv.Perm (Fin (n + (n + 1))) ≃ Equiv.Perm (Fin (n + (n + 1))) :=
      Equiv.mulRight (Equiv.addRight r)
    have h1 : ∑ π : Equiv.Perm (Fin (n + (n + 1))),
        (Equiv.Perm.sign π : ℤ) •
          μ (Fin.cons (μ (x ∘ π ∘ Equiv.addRight r ∘ Fin.natAdd n))
            (x ∘ π ∘ Equiv.addRight r ∘ Fin.castAdd (n + 1))) =
        ∑ π : Equiv.Perm (Fin (n + (n + 1))),
          (Equiv.Perm.sign π : ℤ) •
            μ (Fin.cons (μ (x ∘ π ∘ Fin.natAdd n)) (x ∘ π ∘ Fin.castAdd (n + 1))) := by
      refine Fintype.sum_equiv reidx _ _ fun π => ?_
      have hsign : Equiv.Perm.sign (reidx π) = Equiv.Perm.sign π := by
        simp [reidx, map_mul, sign_addRight_odd]
      rw [hsign]
      rfl
    rw [h1]
    rw [← Equiv.sum_comp (unshuffleEquiv n (n + 1))]
    simp only [unshuffleEquiv, Equiv.coe_fn_mk]
    have hterm : ∀ p : {σ : Equiv.Perm (Fin (n + (n + 1))) // σ ∈ unshuffles n (n + 1)} ×
        Equiv.Perm (Fin n) × Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign (p.1.1 * blockPerm p.2.1 p.2.2) : ℤ) •
          μ (Fin.cons (μ (x ∘ (p.1.1 * blockPerm p.2.1 p.2.2) ∘ Fin.natAdd n))
            (x ∘ (p.1.1 * blockPerm p.2.1 p.2.2) ∘ Fin.castAdd (n + 1))) =
        (Equiv.Perm.sign p.1.1 : ℤ) •
          μ (Fin.cons (μ (x ∘ p.1.1 ∘ Fin.natAdd n)) (x ∘ p.1.1 ∘ Fin.castAdd (n + 1))) :=
      fun p => cochainDiffEval_term_blockPerm μ μ x p.1.1 p.2.1 p.2.2
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← Finset.smul_sum, ← Finset.smul_sum, smul_smul]
    congr 1
    unfold jacobiSh
    exact Finset.sum_coe_sort (unshuffles n (n + 1)) (fun σ =>
      (Equiv.Perm.sign σ : ℤ) •
        μ (Fin.cons (μ (x ∘ σ ∘ Fin.natAdd n)) (x ∘ σ ∘ Fin.castAdd (n + 1))))
  refine (Finset.sum_congr rfl fun r _ => hinner r).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_smul, mul_assoc]

/-! ### Helper 4: Exact `d^2 = 0` for all even arities `m = n + 1` (Part 3) -/

private def shiftNatZero (k n : ℕ) : Equiv.Perm (Fin (k + (n + 1))) :=
  (finCongr (by omega : (k + 1) + n = k + (n + 1))).permCongr
    (blockPerm (finRotate (k + 1)) (1 : Equiv.Perm (Fin n)))

private lemma shiftNatZero_castAdd (k n : ℕ) (i : Fin k) :
    shiftNatZero k n (Fin.castAdd (n + 1) i) = (Fin.castAdd n i).succ := by
  simp only [shiftNatZero, Equiv.permCongr_apply]
  have h1 : (finCongr (by omega : (k + 1) + n = k + (n + 1))).symm (Fin.castAdd (n + 1) i) =
      Fin.castAdd n (Fin.castSucc i) := by ext; simp
  rw [h1, blockPerm_castAdd]
  have hrot : finRotate (k + 1) (Fin.castSucc i) = i.succ := by
    ext
    have hlt : i.val < k := i.isLt
    have h2 := finRotate_of_lt hlt
    exact congrArg Fin.val h2
  rw [hrot]
  ext; simp

private lemma shiftNatZero_natAdd_zero (k n : ℕ) :
    shiftNatZero k n (Fin.natAdd k 0) = 0 := by
  simp only [shiftNatZero, Equiv.permCongr_apply]
  have h1 : (finCongr (by omega : (k + 1) + n = k + (n + 1))).symm (Fin.natAdd k (0 : Fin (n + 1))) =
      Fin.castAdd n (Fin.last k) := by ext; simp
  rw [h1, blockPerm_castAdd, finRotate_last]
  ext; simp

private lemma shiftNatZero_natAdd_succ (k n : ℕ) (j : Fin n) :
    shiftNatZero k n (Fin.natAdd k j.succ) = (Fin.natAdd k j).succ := by
  simp only [shiftNatZero, Equiv.permCongr_apply]
  have h1 : (finCongr (by omega : (k + 1) + n = k + (n + 1))).symm (Fin.natAdd k j.succ) =
      Fin.natAdd (k + 1) j := by ext; simp; omega
  rw [h1, blockPerm_natAdd, Equiv.Perm.one_apply]
  ext; simp; omega

private lemma sign_shiftNatZero (k n : ℕ) :
    Equiv.Perm.sign (shiftNatZero k n) = (-1 : ℤˣ) ^ k := by
  rw [shiftNatZero, Equiv.Perm.sign_permCongr, sign_blockPerm, map_one, mul_one, sign_finRotate]
  simp

private def finAddAssocPerm {a b c : ℕ} : Fin ((a + b) + c) ≃ Fin (a + (b + c)) :=
  finCongr (Nat.add_assoc a b c)

private lemma nested_sum_zero {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (n k : ℕ) (μ : L [⋀^Fin (n + 1)]→ₗ[R] L) (ω : L [⋀^Fin (k + 1)]→ₗ[R] R)
    (hjac : ∀ z, jacobiSh μ z = 0) (x : Fin ((k + n) + (n + 1)) → L) :
    ∑ σ₁ ∈ unshuffles (k + n) (n + 1),
      ∑ σ₂ ∈ (unshuffles k (n + 1)).filter (fun σ => σ (Fin.natAdd k 0) = 0),
        (Equiv.Perm.sign σ₁ : ℤ) • (Equiv.Perm.sign σ₂ : ℤ) •
          ω (Fin.cons
            (μ (Fin.cons (μ (x ∘ σ₁ ∘ Fin.natAdd (k + n))) (x ∘ σ₁ ∘ Fin.castAdd (n + 1)) ∘
              σ₂ ∘ Fin.natAdd k))
            (Fin.cons (μ (x ∘ σ₁ ∘ Fin.natAdd (k + n))) (x ∘ σ₁ ∘ Fin.castAdd (n + 1)) ∘
              σ₂ ∘ Fin.castAdd (n + 1))) = 0 := by
  let S_lhs := (unshuffles (k + n) (n + 1)) ×ˢ
    ((unshuffles k (n + 1)).filter (fun σ => σ (Fin.natAdd k 0) = 0))
  let S_rhs := (unshuffles k (n + (n + 1))) ×ˢ (unshuffles n (n + 1))
  have hσ₂_bij : ∀ σ₂ ∈ (unshuffles k (n + 1)).filter (fun σ => σ (Fin.natAdd k 0) = 0),
      ∃ σ₂' ∈ unshuffles k n, σ₂ = extendSucc σ₂' * shiftNatZero k n := by
    intro σ₂ hσ₂
    rw [Finset.mem_filter, mem_unshuffles_iff] at hσ₂
    rcases hσ₂ with ⟨⟨hcast, hnat⟩, h0⟩
    set τ := σ₂ * (shiftNatZero k n)⁻¹
    have hτ0 : τ 0 = 0 := by
      simp only [τ, Equiv.Perm.mul_apply]
      have hinv0 : (shiftNatZero k n)⁻¹ 0 = Fin.natAdd k 0 := by
        rw [Equiv.Perm.inv_eq_iff_eq, shiftNatZero_natAdd_zero]
      rw [hinv0, h0]
    have hτ_succ : ∀ i : Fin (k + n), τ i.succ ≠ 0 := by
      intro i h
      exact Fin.succ_ne_zero i (τ.injective (h.trans hτ0.symm))
    let f : Fin (k + n) → Fin (k + n) := fun i => (τ i.succ).pred (hτ_succ i)
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h1 : τ a.succ = τ b.succ := by
        rw [← Fin.succ_pred (τ a.succ) (hτ_succ a), ← Fin.succ_pred (τ b.succ) (hτ_succ b)]
        exact congrArg Fin.succ hab
      exact Fin.succ_injective _ (τ.injective h1)
    let σ₂' : Equiv.Perm (Fin (k + n)) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hext : extendSucc σ₂' = τ := by
      refine Equiv.ext fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [extendSucc_zero, hτ0]
      · rw [extendSucc_succ]
        exact Fin.succ_pred (τ j.succ) (hτ_succ j)
    have hσ₂'_mem : σ₂' ∈ unshuffles k n := by
      rw [mem_unshuffles_iff]
      constructor
      · intro a b hab
        have hlt : (σ₂' (Fin.castAdd n a)).succ < (σ₂' (Fin.castAdd n b)).succ := by
          rw [← extendSucc_succ, ← extendSucc_succ, hext]
          simp only [τ, Equiv.Perm.mul_apply]
          have ha' : (shiftNatZero k n)⁻¹ (Fin.castAdd n a).succ = Fin.castAdd (n + 1) a := by
            rw [Equiv.Perm.inv_eq_iff_eq, shiftNatZero_castAdd]
          have hb' : (shiftNatZero k n)⁻¹ (Fin.castAdd n b).succ = Fin.castAdd (n + 1) b := by
            rw [Equiv.Perm.inv_eq_iff_eq, shiftNatZero_castAdd]
          rw [ha', hb']
          exact hcast hab
        exact Fin.succ_lt_succ_iff.mp hlt
      · intro a b hab
        have hlt : (σ₂' (Fin.natAdd k a)).succ < (σ₂' (Fin.natAdd k b)).succ := by
          rw [← extendSucc_succ, ← extendSucc_succ, hext]
          simp only [τ, Equiv.Perm.mul_apply]
          have ha' : (shiftNatZero k n)⁻¹ (Fin.natAdd k a).succ = Fin.natAdd k a.succ := by
            rw [Equiv.Perm.inv_eq_iff_eq, shiftNatZero_natAdd_succ]
          have hb' : (shiftNatZero k n)⁻¹ (Fin.natAdd k b).succ = Fin.natAdd k b.succ := by
            rw [Equiv.Perm.inv_eq_iff_eq, shiftNatZero_natAdd_succ]
          rw [ha', hb']
          exact hnat (Fin.succ_lt_succ_iff.mpr hab)
        exact Fin.succ_lt_succ_iff.mp hlt
    refine ⟨σ₂', hσ₂'_mem, ?_⟩
    rw [hext, mul_assoc, inv_mul_cancel, mul_one]
  have hsum_eq :
      ∑ p ∈ S_lhs,
        (Equiv.Perm.sign p.1 : ℤ) • (Equiv.Perm.sign p.2 : ℤ) •
          ω (Fin.cons
            (μ (Fin.cons (μ (x ∘ p.1 ∘ Fin.natAdd (k + n))) (x ∘ p.1 ∘ Fin.castAdd (n + 1)) ∘
              p.2 ∘ Fin.natAdd k))
            (Fin.cons (μ (x ∘ p.1 ∘ Fin.natAdd (k + n))) (x ∘ p.1 ∘ Fin.castAdd (n + 1)) ∘
              p.2 ∘ Fin.castAdd (n + 1))) =
      ((-1 : ℤ) ^ k) •
      ∑ q ∈ S_rhs,
        (Equiv.Perm.sign q.1 : ℤ) • (Equiv.Perm.sign q.2 : ℤ) •
          ω (Fin.cons
            (μ (Fin.cons (μ (x ∘ finAddAssocPerm.symm ∘ q.1 ∘ Fin.natAdd k ∘ q.2 ∘ Fin.natAdd n))
              (x ∘ finAddAssocPerm.symm ∘ q.1 ∘ Fin.natAdd k ∘ q.2 ∘ Fin.castAdd (n + 1))))
            (x ∘ finAddAssocPerm.symm ∘ q.1 ∘ Fin.castAdd (n + (n + 1)))) := by
    rw [Finset.smul_sum]
    let toLhs : Equiv.Perm (Fin (k + (n + (n + 1)))) × Equiv.Perm (Fin (n + (n + 1))) →
        Equiv.Perm (Fin ((k + n) + (n + 1))) × Equiv.Perm (Fin (k + (n + 1))) := fun q =>
      let π : Equiv.Perm (Fin ((k + n) + (n + 1))) :=
        finAddAssocPerm.symm.permCongr (q.1 * blockPerm 1 q.2)
      let f1 := unshuffleFactor (k := k + n) (m := n + 1) π
      (f1.1.1, extendSucc f1.2.1 * shiftNatZero k n)
    have hf2_one : ∀ q ∈ S_rhs,
        (unshuffleFactor (k := k + n) (m := n + 1)
          (finAddAssocPerm.symm.permCongr (q.1 * blockPerm 1 q.2))).2.2 = 1 := by
      intro q hq
      rcases Finset.mem_product.mp hq with ⟨hρ, hτ⟩
      rw [mem_unshuffles_iff] at hρ hτ
      set π := finAddAssocPerm.symm.permCongr (q.1 * blockPerm 1 q.2)
      set f1 := unshuffleFactor (k := k + n) (m := n + 1) π
      have hf1 := unshuffleFactor_spec (k := k + n) (m := n + 1) π
      have hmono1 : StrictMono (f1.1.1 ∘ Fin.natAdd (k + n)) := (mem_unshuffles_iff.mp f1.1.2).2
      have hmono2 : StrictMono (π ∘ Fin.natAdd (k + n)) := by
        intro a b hab
        have hval : ∀ j : Fin (n + 1),
            π (Fin.natAdd (k + n) j) =
              finAddAssocPerm.symm (q.1 (Fin.natAdd k (q.2 (Fin.natAdd n j)))) := by
          intro j
          simp only [π, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.mul_apply]
          have h1 : finAddAssocPerm (Fin.natAdd (k + n) j) = Fin.natAdd k (Fin.natAdd n j) := by
            ext; simp [finAddAssocPerm]; omega
          rw [h1, blockPerm_natAdd]
        rw [Function.comp_apply, Function.comp_apply, hval a, hval b]
        simpa [finAddAssocPerm] using hρ.2 (hτ.2 hab)
      have hcomp : π ∘ Fin.natAdd (k + n) = (f1.1.1 ∘ Fin.natAdd (k + n)) ∘ f1.2.2 := by
        funext j
        have := congrArg (fun τ => τ (Fin.natAdd (k + n) j)) hf1
        simp only [Equiv.Perm.mul_apply, blockPerm_natAdd] at this
        exact this.symm
      have hβ_mono : StrictMono f1.2.2 := by
        intro a b hab
        apply hmono1.lt_iff_lt.mp
        have := hmono2 hab
        rwa [hcomp] at this
      have hβ_id : (f1.2.2 : Fin (n + 1) → Fin (n + 1)) = id :=
        strictMono_eq_of_image_eq hβ_mono strictMono_id (by
          ext y; simp)
      exact Equiv.ext fun j => congrFun hβ_id j
    symm
    refine Finset.sum_bij (fun q _ => toLhs q) ?_ ?_ ?_ ?_
    · intro q hq
      rcases Finset.mem_product.mp hq with ⟨hρ, hτ⟩
      rw [mem_unshuffles_iff] at hρ hτ
      set π : Equiv.Perm (Fin ((k + n) + (n + 1))) :=
        finAddAssocPerm.symm.permCongr (q.1 * blockPerm 1 q.2)
      set f1 := unshuffleFactor (k := k + n) (m := n + 1) π
      have hf1 := unshuffleFactor_spec (k := k + n) (m := n + 1) π
      have hσ₂'_mem : f1.2.1 ∈ unshuffles k n := by
        rw [mem_unshuffles_iff]
        have hσ₁_mono : StrictMono (f1.1.1 ∘ Fin.castAdd (n + 1)) := (mem_unshuffles_iff.mp f1.1.2).1
        constructor
        · intro a b hab
          apply hσ₁_mono.lt_iff_lt.mp
          change f1.1.1 (Fin.castAdd (n + 1) (f1.2.1 (Fin.castAdd n a))) <
                 f1.1.1 (Fin.castAdd (n + 1) (f1.2.1 (Fin.castAdd n b)))
          have heq : ∀ i : Fin k, f1.1.1 (Fin.castAdd (n + 1) (f1.2.1 (Fin.castAdd n i))) =
              finAddAssocPerm.symm (q.1 (Fin.castAdd (n + (n + 1)) i)) := by
            intro i
            have := congrArg (fun τ => τ (Fin.castAdd (n + 1) (Fin.castAdd n i))) hf1
            simp only [Equiv.Perm.mul_apply, blockPerm_castAdd] at this
            rw [this]
            simp only [π, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.mul_apply]
            have h1 : finAddAssocPerm (Fin.castAdd (n + 1) (Fin.castAdd n i)) =
                Fin.castAdd (n + (n + 1)) i := by
              ext; simp [finAddAssocPerm]
            rw [h1, blockPerm_castAdd, Equiv.Perm.one_apply]
          rw [heq a, heq b]
          simpa [finAddAssocPerm] using hρ.1 hab
        · intro a b hab
          apply hσ₁_mono.lt_iff_lt.mp
          change f1.1.1 (Fin.castAdd (n + 1) (f1.2.1 (Fin.natAdd k a))) <
                 f1.1.1 (Fin.castAdd (n + 1) (f1.2.1 (Fin.natAdd k b)))
          have heq : ∀ j : Fin n, f1.1.1 (Fin.castAdd (n + 1) (f1.2.1 (Fin.natAdd k j))) =
              finAddAssocPerm.symm (q.1 (Fin.natAdd k (q.2 (Fin.castAdd (n + 1) j)))) := by
            intro j
            have := congrArg (fun τ => τ (Fin.castAdd (n + 1) (Fin.natAdd k j))) hf1
            simp only [Equiv.Perm.mul_apply, blockPerm_castAdd] at this
            rw [this]
            simp only [π, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.mul_apply]
            have h1 : finAddAssocPerm (Fin.castAdd (n + 1) (Fin.natAdd k j)) =
                Fin.natAdd k (Fin.castAdd (n + 1) j) := by
              ext; simp [finAddAssocPerm]
            rw [h1, blockPerm_natAdd]
          rw [heq a, heq b]
          simpa [finAddAssocPerm] using hρ.2 (hτ.1 hab)
      refine Finset.mem_product.mpr ⟨f1.1.2, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · rw [mem_unshuffles_iff] at hσ₂'_mem ⊢
        constructor
        · intro a b hab
          change (extendSucc f1.2.1 (shiftNatZero k n (Fin.castAdd (n + 1) a))) <
                 (extendSucc f1.2.1 (shiftNatZero k n (Fin.castAdd (n + 1) b)))
          rw [shiftNatZero_castAdd, shiftNatZero_castAdd, extendSucc_succ, extendSucc_succ]
          exact Fin.succ_lt_succ_iff.mpr (hσ₂'_mem.1 hab)
        · intro a b hab
          cases a using Fin.cases with
          | zero =>
            cases b using Fin.cases with
            | zero => exact absurd hab (lt_irrefl _)
            | succ b' =>
              change (extendSucc f1.2.1 (shiftNatZero k n (Fin.natAdd k 0))) <
                     (extendSucc f1.2.1 (shiftNatZero k n (Fin.natAdd k b'.succ)))
              rw [shiftNatZero_natAdd_zero, extendSucc_zero, shiftNatZero_natAdd_succ,
                extendSucc_succ]
              exact Fin.succ_pos _
          | succ a' =>
            cases b using Fin.cases with
            | zero => exact absurd hab (Fin.not_lt_zero _)
            | succ b' =>
              change (extendSucc f1.2.1 (shiftNatZero k n (Fin.natAdd k a'.succ))) <
                     (extendSucc f1.2.1 (shiftNatZero k n (Fin.natAdd k b'.succ)))
              rw [shiftNatZero_natAdd_succ, shiftNatZero_natAdd_succ, extendSucc_succ,
                extendSucc_succ]
              exact Fin.succ_lt_succ_iff.mpr (hσ₂'_mem.2 (Fin.succ_lt_succ_iff.mp hab))
      · change extendSucc f1.2.1 (shiftNatZero k n (Fin.natAdd k 0)) = 0
        rw [shiftNatZero_natAdd_zero, extendSucc_zero]
    · intro q₁ hq₁ q₂ hq₂ heq
      rcases Finset.mem_product.mp hq₁ with ⟨hρ₁, _⟩
      rcases Finset.mem_product.mp hq₂ with ⟨hρ₂, _⟩
      have hσ₁ : (toLhs q₁).1 = (toLhs q₂).1 := congrArg Prod.fst heq
      have hσ₂ : (toLhs q₁).2 = (toLhs q₂).2 := congrArg Prod.snd heq
      have hσ₂'_eq :
          (unshuffleFactor (k := k + n) (m := n + 1)
            (finAddAssocPerm.symm.permCongr (q₁.1 * blockPerm 1 q₁.2))).2.1 =
          (unshuffleFactor (k := k + n) (m := n + 1)
            (finAddAssocPerm.symm.permCongr (q₂.1 * blockPerm 1 q₂.2))).2.1 := by
        have hmul := mul_right_cancel hσ₂
        refine Equiv.ext fun i => ?_
        have := congrArg (fun τ => τ i.succ) hmul
        rw [extendSucc_succ, extendSucc_succ] at this
        exact Fin.succ_injective _ this
      have hπ_eq : finAddAssocPerm.symm.permCongr (q₁.1 * blockPerm 1 q₁.2) =
          finAddAssocPerm.symm.permCongr (q₂.1 * blockPerm 1 q₂.2) := by
        rw [← unshuffleFactor_spec (k := k + n) (m := n + 1)
              (finAddAssocPerm.symm.permCongr (q₁.1 * blockPerm 1 q₁.2)),
            ← unshuffleFactor_spec (k := k + n) (m := n + 1)
              (finAddAssocPerm.symm.permCongr (q₂.1 * blockPerm 1 q₂.2)),
            hf2_one q₁ hq₁, hf2_one q₂ hq₂, hσ₂'_eq]
        exact congrArg (· * _) hσ₁
      have hmul_eq : q₁.1 * blockPerm 1 q₁.2 = q₂.1 * blockPerm 1 q₂.2 :=
        finAddAssocPerm.symm.permCongr.injective hπ_eq
      have hpair := (unshuffleEquiv k (n + (n + 1))).injective (a₁ := (⟨q₁.1, hρ₁⟩, 1, q₁.2))
        (a₂ := (⟨q₂.1, hρ₂⟩, 1, q₂.2)) hmul_eq
      exact Prod.ext (congrArg (fun p => p.1.1) hpair) (congrArg (fun p => p.2.2) hpair)
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hσ₁, hσ₂⟩
      rcases hσ₂_bij p.2 hσ₂ with ⟨σ₂', hσ₂', hp2⟩
      set π : Equiv.Perm (Fin ((k + n) + (n + 1))) := p.1 * blockPerm σ₂' 1
      set π' : Equiv.Perm (Fin (k + (n + (n + 1)))) := finAddAssocPerm.permCongr π
      set g := unshuffleFactor (k := k) (m := n + (n + 1)) π'
      have hg := unshuffleFactor_spec (k := k) (m := n + (n + 1)) π'
      have hσ₁m := mem_unshuffles_iff.mp hσ₁
      have hσ₂'m := mem_unshuffles_iff.mp hσ₂'
      have hπ'_cast : StrictMono (π' ∘ Fin.castAdd (n + (n + 1))) := by
        intro a b hab
        have hval : ∀ i : Fin k, π' (Fin.castAdd (n + (n + 1)) i) =
            finAddAssocPerm (p.1 (Fin.castAdd (n + 1) (σ₂' (Fin.castAdd n i)))) := by
          intro i
          simp only [π', π, Equiv.permCongr_apply, Equiv.Perm.mul_apply]
          have h1 : finAddAssocPerm.symm (Fin.castAdd (n + (n + 1)) i) =
              Fin.castAdd (n + 1) (Fin.castAdd n i) := by
            ext; simp [finAddAssocPerm]
          rw [h1, blockPerm_castAdd]
        rw [Function.comp_apply, Function.comp_apply, hval a, hval b]
        simpa [finAddAssocPerm] using hσ₁m.1 (hσ₂'m.1 hab)
      have hg1 : g.2.1 = 1 := by
        have hmono1 : StrictMono (g.1.1 ∘ Fin.castAdd (n + (n + 1))) :=
          (mem_unshuffles_iff.mp g.1.2).1
        have hcomp : π' ∘ Fin.castAdd (n + (n + 1)) =
            (g.1.1 ∘ Fin.castAdd (n + (n + 1))) ∘ g.2.1 := by
          funext i
          have := congrArg (fun τ => τ (Fin.castAdd (n + (n + 1)) i)) hg
          simp only [Equiv.Perm.mul_apply, blockPerm_castAdd] at this
          exact this.symm
        have hα_mono : StrictMono g.2.1 := by
          intro a b hab
          apply hmono1.lt_iff_lt.mp
          have := hπ'_cast hab
          rwa [hcomp] at this
        have hα_id : (g.2.1 : Fin k → Fin k) = id :=
          strictMono_eq_of_image_eq hα_mono strictMono_id (by
            ext y; simp)
        exact Equiv.ext fun i => congrFun hα_id i
      have hg2 : g.2.2 ∈ unshuffles n (n + 1) := by
        rw [mem_unshuffles_iff]
        have hρ_mono : StrictMono (g.1.1 ∘ Fin.natAdd k) := (mem_unshuffles_iff.mp g.1.2).2
        constructor
        · intro a b hab
          apply hρ_mono.lt_iff_lt.mp
          have hval : ∀ j : Fin n, g.1.1 (Fin.natAdd k (g.2.2 (Fin.castAdd (n + 1) j))) =
              finAddAssocPerm (p.1 (Fin.castAdd (n + 1) (σ₂' (Fin.natAdd k j)))) := by
            intro j
            have := congrArg (fun τ => τ (Fin.natAdd k (Fin.castAdd (n + 1) j))) hg
            simp only [Equiv.Perm.mul_apply, blockPerm_natAdd] at this
            rw [this]
            simp only [π', π, Equiv.permCongr_apply, Equiv.Perm.mul_apply]
            have h1 : finAddAssocPerm.symm (Fin.natAdd k (Fin.castAdd (n + 1) j)) =
                Fin.castAdd (n + 1) (Fin.natAdd k j) := by
              ext; simp [finAddAssocPerm]
            rw [h1, blockPerm_castAdd]
          change g.1.1 (Fin.natAdd k (g.2.2 (Fin.castAdd (n + 1) a))) <
                 g.1.1 (Fin.natAdd k (g.2.2 (Fin.castAdd (n + 1) b)))
          rw [hval a, hval b]
          simpa [finAddAssocPerm] using hσ₁m.1 (hσ₂'m.2 hab)
        · intro a b hab
          apply hρ_mono.lt_iff_lt.mp
          have hval : ∀ j : Fin (n + 1), g.1.1 (Fin.natAdd k (g.2.2 (Fin.natAdd n j))) =
              finAddAssocPerm (p.1 (Fin.natAdd (k + n) j)) := by
            intro j
            have := congrArg (fun τ => τ (Fin.natAdd k (Fin.natAdd n j))) hg
            simp only [Equiv.Perm.mul_apply, blockPerm_natAdd] at this
            rw [this]
            simp only [π', π, Equiv.permCongr_apply, Equiv.Perm.mul_apply]
            have h1 : finAddAssocPerm.symm (Fin.natAdd k (Fin.natAdd n j)) =
                Fin.natAdd (k + n) j := by
              ext; simp [finAddAssocPerm]; omega
            rw [h1, blockPerm_natAdd, Equiv.Perm.one_apply]
          change g.1.1 (Fin.natAdd k (g.2.2 (Fin.natAdd n a))) <
                 g.1.1 (Fin.natAdd k (g.2.2 (Fin.natAdd n b)))
          rw [hval a, hval b]
          simpa [finAddAssocPerm] using hσ₁m.2 hab
      refine ⟨(g.1.1, g.2.2), Finset.mem_product.mpr ⟨g.1.2, hg2⟩, ?_⟩
      have hπ_back : finAddAssocPerm.symm.permCongr (g.1.1 * blockPerm 1 g.2.2) = π := by
        rw [← hg1, hg]
        refine Equiv.ext fun i => ?_
        simp [π', Equiv.permCongr_apply]
      have hfac : unshuffleFactor (k := k + n) (m := n + 1) π = (⟨p.1, hσ₁⟩, σ₂', 1) :=
        (unshuffleEquiv (k + n) (n + 1)).left_inv (⟨p.1, hσ₁⟩, σ₂', 1)
      simp only [toLhs, hπ_back, hfac]
      exact Prod.ext rfl hp2.symm
    · intro q hq
      set π : Equiv.Perm (Fin ((k + n) + (n + 1))) :=
        finAddAssocPerm.symm.permCongr (q.1 * blockPerm 1 q.2)
      set f1 := unshuffleFactor (k := k + n) (m := n + 1) π
      have hf1 := unshuffleFactor_spec (k := k + n) (m := n + 1) π
      have hβ1 : f1.2.2 = 1 := hf2_one q hq
      have hsign : (Equiv.Perm.sign (toLhs q).1 : ℤ) * (Equiv.Perm.sign (toLhs q).2 : ℤ) =
          (-1 : ℤ) ^ k * (Equiv.Perm.sign q.1 : ℤ) * (Equiv.Perm.sign q.2 : ℤ) := by
        have hs1 : Equiv.Perm.sign f1.1.1 * Equiv.Perm.sign f1.2.1 =
            Equiv.Perm.sign q.1 * Equiv.Perm.sign q.2 := by
          have := congrArg Equiv.Perm.sign hf1
          rw [map_mul, sign_blockPerm, hβ1, map_one, mul_one,
            Equiv.Perm.sign_permCongr, map_mul, sign_blockPerm, map_one, one_mul] at this
          exact this
        have hs2 : Equiv.Perm.sign (extendSucc f1.2.1 * shiftNatZero k n) =
            Equiv.Perm.sign f1.2.1 * (-1 : ℤˣ) ^ k := by
          rw [map_mul, sign_extendSucc]
          exact congrArg (Equiv.Perm.sign f1.2.1 * ·) (sign_shiftNatZero k n)
        change (Equiv.Perm.sign f1.1.1 : ℤ) *
            (Equiv.Perm.sign (extendSucc f1.2.1 * shiftNatZero k n) : ℤ) = _
        rw [hs2, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
        have hs1' : (Equiv.Perm.sign f1.1.1 : ℤ) * (Equiv.Perm.sign f1.2.1 : ℤ) =
            (Equiv.Perm.sign q.1 : ℤ) * (Equiv.Perm.sign q.2 : ℤ) := by
          exact_mod_cast hs1
        calc (Equiv.Perm.sign f1.1.1 : ℤ) * ((Equiv.Perm.sign f1.2.1 : ℤ) * (-1 : ℤ) ^ k)
            = (-1 : ℤ) ^ k * ((Equiv.Perm.sign f1.1.1 : ℤ) * (Equiv.Perm.sign f1.2.1 : ℤ)) := by ring
          _ = (-1 : ℤ) ^ k * ((Equiv.Perm.sign q.1 : ℤ) * (Equiv.Perm.sign q.2 : ℤ)) := by rw [hs1']
          _ = (-1 : ℤ) ^ k * (Equiv.Perm.sign q.1 : ℤ) * (Equiv.Perm.sign q.2 : ℤ) := by ring
      have harg_nat :
          Fin.cons (μ (x ∘ f1.1.1 ∘ Fin.natAdd (k + n))) (x ∘ f1.1.1 ∘ Fin.castAdd (n + 1)) ∘
              (extendSucc f1.2.1 * shiftNatZero k n) ∘ Fin.natAdd k =
          Fin.cons (μ (x ∘ finAddAssocPerm.symm ∘ q.1 ∘ Fin.natAdd k ∘ q.2 ∘ Fin.natAdd n))
            (x ∘ finAddAssocPerm.symm ∘ q.1 ∘ Fin.natAdd k ∘ q.2 ∘ Fin.castAdd (n + 1)) := by
        funext j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [Function.comp_apply, Equiv.Perm.mul_apply, shiftNatZero_natAdd_zero,
            extendSucc_zero, Fin.cons_zero]
          congr 1
          funext l
          have hl : f1.1.1 (Fin.natAdd (k + n) l) = π (Fin.natAdd (k + n) l) := by
            have h0 := congrArg (fun τ => τ (Fin.natAdd (k + n) l)) hf1
            change f1.1.1 (blockPerm f1.2.1 f1.2.2 (Fin.natAdd (k + n) l)) = π (Fin.natAdd (k + n) l) at h0
            rw [blockPerm_natAdd, hβ1, Equiv.Perm.one_apply] at h0
            exact h0
          change x (f1.1.1 (Fin.natAdd (k + n) l)) =
            x (finAddAssocPerm.symm (q.1 (Fin.natAdd k (q.2 (Fin.natAdd n l)))))
          rw [hl]
          simp only [π, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.mul_apply]
          have h1 : finAddAssocPerm (Fin.natAdd (k + n) l) = Fin.natAdd k (Fin.natAdd n l) := by
            ext; simp [finAddAssocPerm]; omega
          rw [h1, blockPerm_natAdd]
        · simp only [Function.comp_apply, Equiv.Perm.mul_apply, shiftNatZero_natAdd_succ,
            extendSucc_succ, Fin.cons_succ]
          have hj' := congrArg (fun τ => τ (Fin.castAdd (n + 1) (Fin.natAdd k j'))) hf1
          simp only [Equiv.Perm.mul_apply, blockPerm_castAdd] at hj'
          rw [hj']
          simp only [π, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.mul_apply]
          have h1 : finAddAssocPerm (Fin.castAdd (n + 1) (Fin.natAdd k j')) =
              Fin.natAdd k (Fin.castAdd (n + 1) j') := by
            ext; simp [finAddAssocPerm]
          rw [h1, blockPerm_natAdd]
      have harg_cast :
          Fin.cons (μ (x ∘ f1.1.1 ∘ Fin.natAdd (k + n))) (x ∘ f1.1.1 ∘ Fin.castAdd (n + 1)) ∘
              (extendSucc f1.2.1 * shiftNatZero k n) ∘ Fin.castAdd (n + 1) =
          x ∘ finAddAssocPerm.symm ∘ q.1 ∘ Fin.castAdd (n + (n + 1)) := by
        funext i
        simp only [Function.comp_apply, Equiv.Perm.mul_apply, shiftNatZero_castAdd,
          extendSucc_succ, Fin.cons_succ]
        have hi := congrArg (fun τ => τ (Fin.castAdd (n + 1) (Fin.castAdd n i))) hf1
        simp only [Equiv.Perm.mul_apply, blockPerm_castAdd] at hi
        rw [hi]
        simp only [π, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.mul_apply]
        have h1 : finAddAssocPerm (Fin.castAdd (n + 1) (Fin.castAdd n i)) =
            Fin.castAdd (n + (n + 1)) i := by
          ext; simp [finAddAssocPerm]
        rw [h1, blockPerm_castAdd, Equiv.Perm.one_apply]
      change (-1 : ℤ) ^ k • ((Equiv.Perm.sign q.1 : ℤ) • ((Equiv.Perm.sign q.2 : ℤ) • _)) =
        (Equiv.Perm.sign (toLhs q).1 : ℤ) • ((Equiv.Perm.sign (toLhs q).2 : ℤ) • _)
      rw [smul_smul, smul_smul, smul_smul, hsign]
      simp only [toLhs]
      rw [harg_nat, harg_cast]
  rw [← Finset.sum_product']
  change ∑ p ∈ S_lhs, _ = 0
  rw [hsum_eq]
  suffices h0 : ∑ q ∈ S_rhs,
      (Equiv.Perm.sign q.1 : ℤ) • (Equiv.Perm.sign q.2 : ℤ) •
        ω (Fin.cons
          (μ (Fin.cons (μ (x ∘ finAddAssocPerm.symm ∘ q.1 ∘ Fin.natAdd k ∘ q.2 ∘ Fin.natAdd n))
            (x ∘ finAddAssocPerm.symm ∘ q.1 ∘ Fin.natAdd k ∘ q.2 ∘ Fin.castAdd (n + 1))))
          (x ∘ finAddAssocPerm.symm ∘ q.1 ∘ Fin.castAdd (n + (n + 1)))) = 0 by
    rw [h0, smul_zero]
  dsimp only [S_rhs]
  rw [Finset.sum_product]
  have hinner0 : ∀ ρ ∈ unshuffles k (n + (n + 1)),
      ∑ τ ∈ unshuffles n (n + 1),
        (Equiv.Perm.sign ρ : ℤ) • (Equiv.Perm.sign τ : ℤ) •
          ω (Fin.cons
            (μ (Fin.cons (μ (x ∘ finAddAssocPerm.symm ∘ ρ ∘ Fin.natAdd k ∘ τ ∘ Fin.natAdd n))
              (x ∘ finAddAssocPerm.symm ∘ ρ ∘ Fin.natAdd k ∘ τ ∘ Fin.castAdd (n + 1))))
            (x ∘ finAddAssocPerm.symm ∘ ρ ∘ Fin.castAdd (n + (n + 1)))) = 0 := by
    intro ρ _
    rw [← Finset.smul_sum]
    suffices h : ∑ τ ∈ unshuffles n (n + 1),
        (Equiv.Perm.sign τ : ℤ) •
          ω (Fin.cons
            (μ (Fin.cons (μ (x ∘ finAddAssocPerm.symm ∘ ρ ∘ Fin.natAdd k ∘ τ ∘ Fin.natAdd n))
              (x ∘ finAddAssocPerm.symm ∘ ρ ∘ Fin.natAdd k ∘ τ ∘ Fin.castAdd (n + 1))))
            (x ∘ finAddAssocPerm.symm ∘ ρ ∘ Fin.castAdd (n + (n + 1)))) = 0 by
      rw [h, smul_zero]
    let g0 : L →ₗ[R] R :=
      ω.toMultilinearMap.toLinearMap
        (Fin.cons (0 : L) (x ∘ finAddAssocPerm.symm ∘ ρ ∘ Fin.castAdd (n + (n + 1)))) 0
    have hg0 : ∀ v : L, g0 v =
        ω (Fin.cons v (x ∘ finAddAssocPerm.symm ∘ ρ ∘ Fin.castAdd (n + (n + 1)))) := by
      intro v
      change ω (Function.update
        (Fin.cons (0 : L) (x ∘ finAddAssocPerm.symm ∘ ρ ∘ Fin.castAdd (n + (n + 1)))) 0 v) = _
      rw [fin_cons_update_zero]
    simp_rw [← hg0, ← map_zsmul, ← map_sum]
    have hjac0 :
        ∑ σ ∈ unshuffles n (n + 1),
          (Equiv.Perm.sign σ : ℤ) •
            μ (Fin.cons (μ (x ∘ finAddAssocPerm.symm ∘ ρ ∘ Fin.natAdd k ∘ σ ∘ Fin.natAdd n))
              (x ∘ finAddAssocPerm.symm ∘ ρ ∘ Fin.natAdd k ∘ σ ∘ Fin.castAdd (n + 1))) = 0 :=
      hjac (x ∘ finAddAssocPerm.symm ∘ ρ ∘ Fin.natAdd k)
    rw [hjac0, map_zero]
  exact Finset.sum_eq_zero hinner0

private def swapLastTwo (k' m : ℕ) : Equiv.Perm (Fin ((k' + m) + m)) :=
  finAddAssocPerm.symm.permCongr
    (blockPerm (1 : Equiv.Perm (Fin k'))
      (finSumFinEquiv.permCongr (Equiv.sumComm (Fin m) (Fin m))))

private lemma swapLastTwo_cast_cast (k' m : ℕ) (i : Fin k') :
    swapLastTwo k' m (Fin.castAdd m (Fin.castAdd m i)) = Fin.castAdd m (Fin.castAdd m i) := by
  simp only [swapLastTwo, Equiv.permCongr_apply, Equiv.symm_symm]
  have h1 : finAddAssocPerm (Fin.castAdd m (Fin.castAdd m i)) = Fin.castAdd (m + m) i := by
    ext; simp [finAddAssocPerm]
  rw [h1, blockPerm_castAdd, Equiv.Perm.one_apply]
  ext; simp [finAddAssocPerm]

private lemma swapLastTwo_cast_nat (k' m : ℕ) (j : Fin m) :
    swapLastTwo k' m (Fin.castAdd m (Fin.natAdd k' j)) = Fin.natAdd (k' + m) j := by
  simp only [swapLastTwo, Equiv.permCongr_apply, Equiv.symm_symm]
  have h1 : finAddAssocPerm (Fin.castAdd m (Fin.natAdd k' j)) = Fin.natAdd k' (Fin.castAdd m j) := by
    ext; simp [finAddAssocPerm]
  rw [h1, blockPerm_natAdd, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right]
  ext; simp [finAddAssocPerm]; omega

private lemma swapLastTwo_nat (k' m : ℕ) (j : Fin m) :
    swapLastTwo k' m (Fin.natAdd (k' + m) j) = Fin.castAdd m (Fin.natAdd k' j) := by
  simp only [swapLastTwo, Equiv.permCongr_apply, Equiv.symm_symm]
  have h1 : finAddAssocPerm (Fin.natAdd (k' + m) j) = Fin.natAdd k' (Fin.natAdd m j) := by
    ext; simp [finAddAssocPerm]; omega
  rw [h1, blockPerm_natAdd, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left]
  ext; simp [finAddAssocPerm]

private lemma swapLastTwo_sq (k' m : ℕ) :
    swapLastTwo k' m * swapLastTwo k' m = 1 := by
  refine Equiv.ext fun i => ?_
  rcases fin_add_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rcases fin_add_cases a with ⟨c, rfl⟩ | ⟨d, rfl⟩
    · simp [Equiv.Perm.mul_apply, swapLastTwo_cast_cast]
    · simp [Equiv.Perm.mul_apply, swapLastTwo_cast_nat, swapLastTwo_nat]
  · simp [Equiv.Perm.mul_apply, swapLastTwo_nat, swapLastTwo_cast_nat]

private lemma sign_sumComm_self (m : ℕ) :
    Equiv.Perm.sign (Equiv.sumComm (Fin m) (Fin m)) = (-1 : ℤˣ) ^ m := by
  induction m with
  | zero =>
    have h1 : Equiv.sumComm (Fin 0) (Fin 0) = 1 := by
      refine Equiv.ext fun x => ?_
      rcases x with x | x <;> exact Fin.elim0 x
    rw [h1, map_one, pow_zero]
  | succ m ih =>
    let e : (Fin 1 ⊕ Fin 1) ⊕ (Fin m ⊕ Fin m) ≃ Fin (m + 1) ⊕ Fin (m + 1) :=
      { toFun := fun
          | Sum.inl (Sum.inl _) => Sum.inl 0
          | Sum.inl (Sum.inr _) => Sum.inr 0
          | Sum.inr (Sum.inl i) => Sum.inl i.succ
          | Sum.inr (Sum.inr i) => Sum.inr i.succ
        invFun := fun
          | Sum.inl i => Fin.cases (Sum.inl (Sum.inl 0)) (fun j => Sum.inr (Sum.inl j)) i
          | Sum.inr i => Fin.cases (Sum.inl (Sum.inr 0)) (fun j => Sum.inr (Sum.inr j)) i
        left_inv := fun x => by
          rcases x with (x | x) | (x | x)
          · fin_cases x; rfl
          · fin_cases x; rfl
          · simp
          · simp
        right_inv := fun x => by
          rcases x with x | x <;> refine Fin.cases rfl (fun j => rfl) x }
    have hconj : Equiv.sumComm (Fin (m + 1)) (Fin (m + 1)) =
        e.permCongr (Equiv.sumCongr (Equiv.sumComm (Fin 1) (Fin 1)) (Equiv.sumComm (Fin m) (Fin m))) := by
      refine Equiv.ext fun x => ?_
      rcases x with x | x <;> refine Fin.cases rfl (fun j => rfl) x
    rw [hconj, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, ih]
    have h1 : Equiv.sumComm (Fin 1) (Fin 1) =
        Equiv.swap (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1)) := by
      refine Equiv.ext fun x => ?_
      rcases x with x | x <;> fin_cases x <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [h1, Equiv.Perm.sign_swap (by simp), pow_succ, mul_comm]

private lemma sign_swapLastTwo (k' m : ℕ) :
    Equiv.Perm.sign (swapLastTwo k' m) = (-1 : ℤˣ) ^ m := by
  rw [swapLastTwo, Equiv.Perm.sign_permCongr, sign_blockPerm, map_one, one_mul,
    Equiv.Perm.sign_permCongr, sign_sumComm_self]

private lemma disjoint_sum_zero {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (n k : ℕ) (heven : Even (n + 1)) (μ : L [⋀^Fin (n + 1)]→ₗ[R] L) (ω : L [⋀^Fin (k + 1)]→ₗ[R] R)
    (x : Fin ((k + n) + (n + 1)) → L) :
    ∑ σ₁ ∈ unshuffles (k + n) (n + 1),
      ∑ σ₂ ∈ (unshuffles k (n + 1)).filter (fun σ => ¬ σ (Fin.natAdd k 0) = 0),
        (Equiv.Perm.sign σ₁ : ℤ) • (Equiv.Perm.sign σ₂ : ℤ) •
          ω (Fin.cons
            (μ (Fin.cons (μ (x ∘ σ₁ ∘ Fin.natAdd (k + n))) (x ∘ σ₁ ∘ Fin.castAdd (n + 1)) ∘
              σ₂ ∘ Fin.natAdd k))
            (Fin.cons (μ (x ∘ σ₁ ∘ Fin.natAdd (k + n))) (x ∘ σ₁ ∘ Fin.castAdd (n + 1)) ∘
              σ₂ ∘ Fin.castAdd (n + 1))) = 0 := by
  cases k with
  | zero =>
    refine Finset.sum_eq_zero fun σ₁ _ => Finset.sum_eq_zero fun σ₂ hσ₂ => ?_
    rw [Finset.mem_filter, mem_unshuffles_iff] at hσ₂
    exfalso
    apply hσ₂.2
    have hmono : StrictMono σ₂ := by
      intro a b hab
      have h := hσ₂.1.2 (by simpa using hab :
        Fin.cast (Nat.zero_add (n + 1)) a < Fin.cast (Nat.zero_add (n + 1)) b)
      have ha : Fin.natAdd 0 (Fin.cast (Nat.zero_add (n + 1)) a) = a := by ext; simp
      have hb : Fin.natAdd 0 (Fin.cast (Nat.zero_add (n + 1)) b) = b := by ext; simp
      simpa [ha, hb] using h
    have hid : (σ₂ : Fin (0 + (n + 1)) → Fin (0 + (n + 1))) = id :=
      strictMono_eq_of_image_eq hmono strictMono_id (by
        ext y; simp)
    have := congrFun hid (Fin.natAdd 0 0)
    simpa using this
  | succ k' =>
    let m := n + 1
    let eCast : Fin (((k' + 1) + n) + m) ≃ Fin ((k' + m) + m) := finCongr (by omega)
    let eInner : Fin ((k' + 1) + n) ≃ Fin (k' + m) := finCongr (by omega)
    let eMid : Fin ((k' + m) + 1) ≃ Fin ((k' + 1) + m) := finCongr (by omega)
    have hσ₂_zero : ∀ σ₂ ∈ (unshuffles (k' + 1) m).filter (fun σ => ¬ σ (Fin.natAdd (k' + 1) 0) = 0),
        σ₂ 0 = 0 := by
      intro σ₂ hσ₂
      rw [Finset.mem_filter, mem_unshuffles_iff] at hσ₂
      rcases hσ₂ with ⟨⟨hcast, hnat⟩, hne⟩
      rcases fin_add_cases (σ₂.symm 0) with ⟨a, ha⟩ | ⟨b, hb⟩
      · have h0 : σ₂ (Fin.castAdd m a) = 0 := by rw [← ha, Equiv.apply_symm_apply]
        cases a using Fin.cases with
        | zero => exact h0
        | succ a' =>
          exfalso
          have hlt := hcast (Fin.succ_pos a')
          change σ₂ (Fin.castAdd m 0) < σ₂ (Fin.castAdd m a'.succ) at hlt
          rw [h0] at hlt
          exact Fin.not_lt_zero _ hlt
      · have h0 : σ₂ (Fin.natAdd (k' + 1) b) = 0 := by rw [← hb, Equiv.apply_symm_apply]
        cases b using Fin.cases with
        | zero => exact absurd h0 hne
        | succ b' =>
          exfalso
          have hlt := hnat (Fin.succ_pos b')
          change σ₂ (Fin.natAdd (k' + 1) 0) < σ₂ (Fin.natAdd (k' + 1) b'.succ) at hlt
          rw [h0] at hlt
          exact Fin.not_lt_zero _ hlt
    let x' : Fin ((k' + m) + m) → L := x ∘ eCast.symm
    let S_orig := (unshuffles ((k' + 1) + n) m) ×ˢ
      ((unshuffles (k' + 1) m).filter (fun σ => ¬ σ (Fin.natAdd (k' + 1) 0) = 0))
    let S_clean := (unshuffles (k' + m) m) ×ˢ (unshuffles k' m)
    let fromClean : Equiv.Perm (Fin ((k' + m) + m)) × Equiv.Perm (Fin (k' + m)) →
        Equiv.Perm (Fin (((k' + 1) + n) + m)) × Equiv.Perm (Fin ((k' + 1) + m)) := fun q =>
      (eCast.symm.permCongr q.1, eMid.permCongr (extendSucc q.2))
    rw [← Finset.sum_product']
    have hreindex :
        ∑ p ∈ S_orig,
          (Equiv.Perm.sign p.1 : ℤ) • (Equiv.Perm.sign p.2 : ℤ) •
            ω (Fin.cons
              (μ (Fin.cons (μ (x ∘ p.1 ∘ Fin.natAdd ((k' + 1) + n)))
                  (x ∘ p.1 ∘ Fin.castAdd m) ∘ p.2 ∘ Fin.natAdd (k' + 1)))
              (Fin.cons (μ (x ∘ p.1 ∘ Fin.natAdd ((k' + 1) + n)))
                  (x ∘ p.1 ∘ Fin.castAdd m) ∘ p.2 ∘ Fin.castAdd m)) =
        ∑ q ∈ S_clean,
          (Equiv.Perm.sign q.1 : ℤ) • (Equiv.Perm.sign q.2 : ℤ) •
            ω (Fin.cons
              (μ (x' ∘ q.1 ∘ Fin.castAdd m ∘ q.2 ∘ Fin.natAdd k'))
              (Fin.cons
                (μ (x' ∘ q.1 ∘ Fin.natAdd (k' + m)))
                (x' ∘ q.1 ∘ Fin.castAdd m ∘ q.2 ∘ Fin.castAdd m))) := by
      symm
      refine Finset.sum_bij (fun q _ => fromClean q) ?_ ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        rw [mem_unshuffles_iff] at hq1 hq2
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · rw [mem_unshuffles_iff]
          constructor
          · intro a b hab
            simp only [fromClean, Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_symm]
            have h1 : ∀ i : Fin ((k' + 1) + n), eCast (Fin.castAdd m i) = Fin.castAdd m (eInner i) := by
              intro i; rfl
            rw [h1 a, h1 b]
            simpa [eCast] using hq1.1 (by simpa [eInner] using hab)
          · intro a b hab
            simp only [fromClean, Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_symm]
            have h1 : ∀ j : Fin m, eCast (Fin.natAdd ((k' + 1) + n) j) = Fin.natAdd (k' + m) j := by
              intro j; ext; simp [eCast, m]
            rw [h1 a, h1 b]
            simpa [eCast] using hq1.2 hab
        · rw [mem_unshuffles_iff]
          constructor
          · intro a b hab
            simp only [fromClean, Function.comp_apply, Equiv.permCongr_apply]
            cases a using Fin.cases with
            | zero =>
              cases b using Fin.cases with
              | zero => exact absurd hab (lt_irrefl _)
              | succ b' =>
                have h0 : eMid.symm (Fin.castAdd m (0 : Fin (k' + 1))) = 0 := rfl
                have hb' : eMid.symm (Fin.castAdd m b'.succ) = (Fin.castAdd m b').succ := by
                  ext; simp [eMid]
                rw [h0, hb', extendSucc_zero, extendSucc_succ]
                simp [eMid]
            | succ a' =>
              cases b using Fin.cases with
              | zero => exact absurd hab (Fin.not_lt_zero _)
              | succ b' =>
                have ha' : eMid.symm (Fin.castAdd m a'.succ) = (Fin.castAdd m a').succ := by
                  ext; simp [eMid]
                have hb' : eMid.symm (Fin.castAdd m b'.succ) = (Fin.castAdd m b').succ := by
                  ext; simp [eMid]
                rw [ha', hb', extendSucc_succ, extendSucc_succ]
                simpa [eMid] using Fin.succ_lt_succ_iff.mpr (hq2.1 (Fin.succ_lt_succ_iff.mp hab))
          · intro a b hab
            simp only [fromClean, Function.comp_apply, Equiv.permCongr_apply]
            have h1 : ∀ j : Fin m, eMid.symm (Fin.natAdd (k' + 1) j) = (Fin.natAdd k' j).succ := by
              intro j; ext; simp [eMid]; omega
            rw [h1 a, h1 b, extendSucc_succ, extendSucc_succ]
            simpa [eMid] using Fin.succ_lt_succ_iff.mpr (hq2.2 hab)
        · simp only [fromClean, Equiv.permCongr_apply]
          have h1 : eMid.symm (Fin.natAdd (k' + 1) (0 : Fin m)) = (Fin.natAdd k' (0 : Fin m)).succ := by
            ext; simp [eMid]
          rw [h1, extendSucc_succ]
          intro h
          have hv := congrArg Fin.val h
          simp [eMid] at hv
      · intro q₁ _ q₂ _ heq
        have h1 : q₁.1 = q₂.1 := eCast.symm.permCongr.injective (congrArg Prod.fst heq)
        have h2' := eMid.permCongr.injective (congrArg Prod.snd heq)
        have h2 : q₁.2 = q₂.2 := by
          refine Equiv.ext fun i => ?_
          have := congrArg (fun τ => τ i.succ) h2'
          rw [extendSucc_succ, extendSucc_succ] at this
          exact Fin.succ_injective _ this
        exact Prod.ext h1 h2
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        have h0 := hσ₂_zero p.2 hp2
        let q1 : Equiv.Perm (Fin ((k' + m) + m)) := eCast.permCongr p.1
        let p2' : Equiv.Perm (Fin ((k' + m) + 1)) := eMid.symm.permCongr p.2
        have hp2'0 : p2' 0 = 0 := by
          simp only [p2', Equiv.permCongr_apply, Equiv.symm_symm]
          have : eMid 0 = 0 := rfl
          rw [this, h0]; rfl
        have hp2'_succ : ∀ i : Fin (k' + m), p2' i.succ ≠ 0 := by
          intro i h
          exact Fin.succ_ne_zero i (p2'.injective (h.trans hp2'0.symm))
        let f : Fin (k' + m) → Fin (k' + m) := fun i => (p2' i.succ).pred (hp2'_succ i)
        have hf_inj : Function.Injective f := by
          intro a b hab
          have h1 : p2' a.succ = p2' b.succ := by
            rw [← Fin.succ_pred (p2' a.succ) (hp2'_succ a),
                ← Fin.succ_pred (p2' b.succ) (hp2'_succ b)]
            exact congrArg Fin.succ hab
          exact Fin.succ_injective _ (p2'.injective h1)
        let q2 : Equiv.Perm (Fin (k' + m)) :=
          Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        have hext : extendSucc q2 = p2' := by
          refine Equiv.ext fun i => ?_
          refine Fin.cases ?_ (fun j => ?_) i
          · rw [extendSucc_zero, hp2'0]
          · rw [extendSucc_succ]
            exact Fin.succ_pred (p2' j.succ) (hp2'_succ j)
        have hq1_mem : q1 ∈ unshuffles (k' + m) m := by
          rw [mem_unshuffles_iff] at hp1 ⊢
          constructor
          · intro a b hab
            simp only [q1, Function.comp_apply, Equiv.permCongr_apply]
            have h1 : ∀ i : Fin (k' + m), eCast.symm (Fin.castAdd m i) = Fin.castAdd m (eInner.symm i) := by
              intro i; rfl
            rw [h1 a, h1 b]
            simpa [eCast] using hp1.1 (by simpa [eInner] using hab)
          · intro a b hab
            simp only [q1, Function.comp_apply, Equiv.permCongr_apply]
            have h1 : ∀ j : Fin m, eCast.symm (Fin.natAdd (k' + m) j) = Fin.natAdd ((k' + 1) + n) j := by
              intro j; ext; simp [eCast, m]
            rw [h1 a, h1 b]
            simpa [eCast] using hp1.2 hab
        have hq2_mem : q2 ∈ unshuffles k' m := by
          rw [Finset.mem_filter, mem_unshuffles_iff] at hp2
          rw [mem_unshuffles_iff]
          constructor
          · intro a b hab
            apply Fin.succ_lt_succ_iff.mp
            change (q2 (Fin.castAdd m a)).succ < (q2 (Fin.castAdd m b)).succ
            rw [← extendSucc_succ, ← extendSucc_succ, hext]
            simp only [p2', Equiv.permCongr_apply, Equiv.symm_symm]
            have h1 : ∀ i : Fin k', eMid (Fin.castAdd m i).succ = Fin.castAdd m i.succ := by
              intro i; ext; simp [eMid]
            rw [h1 a, h1 b]
            simpa [eMid] using hp2.1.1 (Fin.succ_lt_succ_iff.mpr hab)
          · intro a b hab
            apply Fin.succ_lt_succ_iff.mp
            change (q2 (Fin.natAdd k' a)).succ < (q2 (Fin.natAdd k' b)).succ
            rw [← extendSucc_succ, ← extendSucc_succ, hext]
            simp only [p2', Equiv.permCongr_apply, Equiv.symm_symm]
            have h1 : ∀ j : Fin m, eMid (Fin.natAdd k' j).succ = Fin.natAdd (k' + 1) j := by
              intro j; ext; simp [eMid]; omega
            rw [h1 a, h1 b]
            simpa [eMid] using hp2.1.2 hab
        refine ⟨(q1, q2), Finset.mem_product.mpr ⟨hq1_mem, hq2_mem⟩, ?_⟩
        refine Prod.ext ?_ ?_
        · refine Equiv.ext fun i => ?_; simp [fromClean, q1, Equiv.permCongr_apply]
        · dsimp only [fromClean]; rw [hext]; refine Equiv.ext fun i => ?_; simp [p2', Equiv.permCongr_apply]
      · intro q _
        simp only [fromClean, Equiv.Perm.sign_permCongr, sign_extendSucc]
        congr 2
        have hnat1 : x ∘ eCast.symm.permCongr q.1 ∘ Fin.natAdd ((k' + 1) + n) =
            x' ∘ q.1 ∘ Fin.natAdd (k' + m) := by
          funext j
          simp only [x', Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_symm]
          have h1 : eCast (Fin.natAdd ((k' + 1) + n) j) = Fin.natAdd (k' + m) j := by
            ext; simp [eCast, m]
          rw [h1]
        have harg_nat :
            Fin.cons (μ (x ∘ eCast.symm.permCongr q.1 ∘ Fin.natAdd ((k' + 1) + n)))
                (x ∘ eCast.symm.permCongr q.1 ∘ Fin.castAdd m) ∘
              eMid.permCongr (extendSucc q.2) ∘ Fin.natAdd (k' + 1) =
            x' ∘ q.1 ∘ Fin.castAdd m ∘ q.2 ∘ Fin.natAdd k' := by
          funext j
          simp only [Function.comp_apply, Equiv.permCongr_apply]
          have h1 : eMid.symm (Fin.natAdd (k' + 1) j) = (Fin.natAdd k' j).succ := by
            ext; simp [eMid]; omega
          rw [h1, extendSucc_succ]
          have h2 : eMid (q.2 (Fin.natAdd k' j)).succ = (eInner.symm (q.2 (Fin.natAdd k' j))).succ := by
            ext; simp [eMid, eInner]
          rw [h2, Fin.cons_succ]
          simp only [x', Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_symm]
          have h3 : eCast (Fin.castAdd m (eInner.symm (q.2 (Fin.natAdd k' j)))) =
              Fin.castAdd m (q.2 (Fin.natAdd k' j)) := by ext; simp [eCast, eInner]
          rw [h3]
        have harg_cast :
            Fin.cons (μ (x ∘ eCast.symm.permCongr q.1 ∘ Fin.natAdd ((k' + 1) + n)))
                (x ∘ eCast.symm.permCongr q.1 ∘ Fin.castAdd m) ∘
              eMid.permCongr (extendSucc q.2) ∘ Fin.castAdd m =
            Fin.cons (μ (x' ∘ q.1 ∘ Fin.natAdd (k' + m)))
              (x' ∘ q.1 ∘ Fin.castAdd m ∘ q.2 ∘ Fin.castAdd m) := by
          funext i
          refine Fin.cases ?_ (fun i' => ?_) i
          · simp only [Function.comp_apply, Equiv.permCongr_apply, Fin.cons_zero]
            have h1 : eMid.symm (Fin.castAdd m (0 : Fin (k' + 1))) = 0 := rfl
            rw [h1, extendSucc_zero]
            have h2 : eMid 0 = 0 := rfl
            rw [h2, Fin.cons_zero, hnat1]
          · simp only [Function.comp_apply, Equiv.permCongr_apply, Fin.cons_succ]
            have h1 : eMid.symm (Fin.castAdd m i'.succ) = (Fin.castAdd m i').succ := by
              ext; simp [eMid]
            rw [h1, extendSucc_succ]
            have h2 : eMid (q.2 (Fin.castAdd m i')).succ =
                (eInner.symm (q.2 (Fin.castAdd m i'))).succ := by ext; simp [eMid, eInner]
            rw [h2, Fin.cons_succ]
            simp only [x', Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_symm]
            have h3 : eCast (Fin.castAdd m (eInner.symm (q.2 (Fin.castAdd m i')))) =
                Fin.castAdd m (q.2 (Fin.castAdd m i')) := by ext; simp [eCast, eInner]
            rw [h3]
        rw [harg_nat, harg_cast]
    change ∑ p ∈ S_orig, _ = 0
    rw [hreindex]
    let invol : Equiv.Perm (Fin ((k' + m) + m)) × Equiv.Perm (Fin (k' + m)) →
        Equiv.Perm (Fin ((k' + m) + m)) × Equiv.Perm (Fin (k' + m)) := fun q =>
      let π' := (q.1 * blockPerm q.2 1) * swapLastTwo k' m
      let f1 := unshuffleFactor (k := k' + m) (m := m) π'
      (f1.1.1, f1.2.1)
    have hinvol_spec : ∀ q ∈ S_clean,
        let q' := invol q
        q' ∈ S_clean ∧
        q'.1 * blockPerm q'.2 1 = (q.1 * blockPerm q.2 1) * swapLastTwo k' m := by
      intro q hq
      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      rw [mem_unshuffles_iff] at hq1 hq2
      set π' := (q.1 * blockPerm q.2 1) * swapLastTwo k' m
      set f1 := unshuffleFactor (k := k' + m) (m := m) π'
      have hf1 := unshuffleFactor_spec (k := k' + m) (m := m) π'
      have hπ'_nat : StrictMono (π' ∘ Fin.natAdd (k' + m)) := by
        intro a b hab
        simp only [π', Function.comp_apply, Equiv.Perm.mul_apply, swapLastTwo_nat, blockPerm_castAdd]
        exact hq1.1 (hq2.2 hab)
      have hf2_one : f1.2.2 = 1 := by
        have hmono1 : StrictMono (f1.1.1 ∘ Fin.natAdd (k' + m)) := (mem_unshuffles_iff.mp f1.1.2).2
        have hcomp : π' ∘ Fin.natAdd (k' + m) = (f1.1.1 ∘ Fin.natAdd (k' + m)) ∘ f1.2.2 := by
          funext j
          have := congrArg (fun τ => τ (Fin.natAdd (k' + m) j)) hf1
          simp only [Equiv.Perm.mul_apply, blockPerm_natAdd] at this
          exact this.symm
        have hβ_mono : StrictMono f1.2.2 := by
          intro a b hab
          apply hmono1.lt_iff_lt.mp
          have := hπ'_nat hab
          rwa [hcomp] at this
        have hβ_id : (f1.2.2 : Fin m → Fin m) = id :=
          strictMono_eq_of_image_eq hβ_mono strictMono_id (by
            ext y; simp)
        exact Equiv.ext fun j => congrFun hβ_id j
      have hf21_mem : f1.2.1 ∈ unshuffles k' m := by
        rw [mem_unshuffles_iff]
        have hσ1_mono : StrictMono (f1.1.1 ∘ Fin.castAdd m) := (mem_unshuffles_iff.mp f1.1.2).1
        constructor
        · intro a b hab
          apply hσ1_mono.lt_iff_lt.mp
          have hval : ∀ i : Fin k', f1.1.1 (Fin.castAdd m (f1.2.1 (Fin.castAdd m i))) =
              q.1 (Fin.castAdd m (q.2 (Fin.castAdd m i))) := by
            intro i
            have := congrArg (fun τ => τ (Fin.castAdd m (Fin.castAdd m i))) hf1
            simp only [Equiv.Perm.mul_apply, blockPerm_castAdd] at this
            rw [this]
            simp [π', Equiv.Perm.mul_apply, swapLastTwo_cast_cast, blockPerm_castAdd]
          change f1.1.1 (Fin.castAdd m (f1.2.1 (Fin.castAdd m a))) <
                 f1.1.1 (Fin.castAdd m (f1.2.1 (Fin.castAdd m b)))
          rw [hval a, hval b]
          exact hq1.1 (hq2.1 hab)
        · intro a b hab
          apply hσ1_mono.lt_iff_lt.mp
          have hval : ∀ j : Fin m, f1.1.1 (Fin.castAdd m (f1.2.1 (Fin.natAdd k' j))) =
              q.1 (Fin.natAdd (k' + m) j) := by
            intro j
            have := congrArg (fun τ => τ (Fin.castAdd m (Fin.natAdd k' j))) hf1
            simp only [Equiv.Perm.mul_apply, blockPerm_castAdd] at this
            rw [this]
            simp [π', Equiv.Perm.mul_apply, swapLastTwo_cast_nat, blockPerm_natAdd]
          change f1.1.1 (Fin.castAdd m (f1.2.1 (Fin.natAdd k' a))) <
                 f1.1.1 (Fin.castAdd m (f1.2.1 (Fin.natAdd k' b)))
          rw [hval a, hval b]
          exact hq1.2 hab
      refine ⟨Finset.mem_product.mpr ⟨f1.1.2, hf21_mem⟩, ?_⟩
      change f1.1.1 * blockPerm f1.2.1 1 = π'
      rw [← hf2_one, hf1]
    refine Finset.sum_involution (fun q _ => invol q) ?_ ?_ ?_ ?_
    · intro q hq
      rcases hinvol_spec q hq with ⟨_, heq⟩
      have hsign : (Equiv.Perm.sign (invol q).1 : ℤ) * (Equiv.Perm.sign (invol q).2 : ℤ) =
          (Equiv.Perm.sign q.1 : ℤ) * (Equiv.Perm.sign q.2 : ℤ) := by
        have := congrArg Equiv.Perm.sign heq
        rw [map_mul, sign_blockPerm, map_one, mul_one, map_mul, map_mul, sign_blockPerm, map_one,
          mul_one, sign_swapLastTwo, heven.neg_one_pow, mul_one] at this
        exact_mod_cast this
      have hA : x' ∘ (invol q).1 ∘ Fin.castAdd m ∘ (invol q).2 ∘ Fin.natAdd k' =
          x' ∘ q.1 ∘ Fin.natAdd (k' + m) := by
        funext j
        have := congrArg (fun τ => τ (Fin.castAdd m (Fin.natAdd k' j))) heq
        simp only [Equiv.Perm.mul_apply, blockPerm_castAdd, swapLastTwo_cast_nat, blockPerm_natAdd,
          Equiv.Perm.one_apply] at this
        simp only [Function.comp_apply, this]
      have hB : x' ∘ (invol q).1 ∘ Fin.natAdd (k' + m) =
          x' ∘ q.1 ∘ Fin.castAdd m ∘ q.2 ∘ Fin.natAdd k' := by
        funext j
        have := congrArg (fun τ => τ (Fin.natAdd (k' + m) j)) heq
        simp only [Equiv.Perm.mul_apply, blockPerm_natAdd, Equiv.Perm.one_apply,
          swapLastTwo_nat, blockPerm_castAdd] at this
        simp only [Function.comp_apply, this]
      have hC : x' ∘ (invol q).1 ∘ Fin.castAdd m ∘ (invol q).2 ∘ Fin.castAdd m =
          x' ∘ q.1 ∘ Fin.castAdd m ∘ q.2 ∘ Fin.castAdd m := by
        funext i
        have := congrArg (fun τ => τ (Fin.castAdd m (Fin.castAdd m i))) heq
        simp only [Equiv.Perm.mul_apply, blockPerm_castAdd, swapLastTwo_cast_cast] at this
        simp only [Function.comp_apply, this]
      rw [hA, hB, hC, ← mul_smul, ← mul_smul, hsign]
      set vA := μ (x' ∘ q.1 ∘ Fin.castAdd m ∘ q.2 ∘ Fin.natAdd k')
      set vB := μ (x' ∘ q.1 ∘ Fin.natAdd (k' + m))
      set vC := x' ∘ q.1 ∘ Fin.castAdd m ∘ q.2 ∘ Fin.castAdd m
      have hswap : Fin.cons vB (Fin.cons vA vC) =
          (Fin.cons vA (Fin.cons vB vC)) ∘ Equiv.swap (0 : Fin (k' + 2)) (1 : Fin (k' + 2)) := by
        funext i
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
        · simp [Equiv.swap_apply_left]
        · simp [Equiv.swap_apply_right]
        · have hne0 : l.succ.succ ≠ (0 : Fin (k' + 2)) := Fin.succ_ne_zero _
          have hne1 : l.succ.succ ≠ (1 : Fin (k' + 2)) := by
            intro h; exact Fin.succ_ne_zero l (Fin.succ_injective _ h)
          simp [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      rw [hswap, ω.map_swap _ Fin.zero_ne_one, smul_neg, add_neg_cancel]
    · intro q hq _ heq
      rcases hinvol_spec q hq with ⟨_, hperm⟩
      rw [heq] at hperm
      have h1 : swapLastTwo k' m = 1 := mul_left_cancel (hperm.symm.trans (mul_one _).symm)
      have h0 := congrArg (fun τ => τ (Fin.natAdd (k' + m) (0 : Fin m))) h1
      rw [swapLastTwo_nat, Equiv.Perm.one_apply] at h0
      exact castAdd_ne_natAdd (Fin.natAdd k' (0 : Fin m)) (0 : Fin m) h0
    · intro q hq
      exact (hinvol_spec q hq).1
    · intro q hq
      rcases hinvol_spec q hq with ⟨hq', h1⟩
      rcases hinvol_spec (invol q) hq' with ⟨_, h2⟩
      rw [h1, mul_assoc, swapLastTwo_sq, mul_one] at h2
      rcases Finset.mem_product.mp hq with ⟨hq1, _⟩
      rcases Finset.mem_product.mp (hinvol_spec (invol q) hq').1 with ⟨hq1', _⟩
      have hpair := (unshuffleEquiv (k' + m) m).injective
        (a₁ := (⟨(invol (invol q)).1, hq1'⟩, (invol (invol q)).2, 1))
        (a₂ := (⟨q.1, hq1⟩, q.2, 1)) h2
      exact Prod.ext (congrArg (fun p => p.1.1) hpair) (congrArg (fun p => p.2.1) hpair)

private lemma d_squared_zero_of_jacobiSh {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (n k : ℕ) (heven : Even (n + 1)) (μ : L [⋀^Fin (n + 1)]→ₗ[R] L)
    (ω : L [⋀^Fin (k + 1)]→ₗ[R] R) (dω : L [⋀^Fin ((k + n) + 1)]→ₗ[R] R)
    (hdω : ∀ y, dω y = cochainDiffEval μ ω y) (hjac : ∀ z, jacobiSh μ z = 0)
    (x : Fin ((k + n) + (n + 1)) → L) :
    cochainDiffEval μ dω x = 0 := by
  unfold cochainDiffEval
  simp_rw [hdω, cochainDiffEval, Finset.smul_sum]
  have hsplit : ∀ σ₁ ∈ unshuffles (k + n) (n + 1),
      ∑ σ₂ ∈ unshuffles k (n + 1),
        (Equiv.Perm.sign σ₁ : ℤ) • (Equiv.Perm.sign σ₂ : ℤ) •
          ω (Fin.cons
            (μ (Fin.cons (μ (x ∘ σ₁ ∘ Fin.natAdd (k + n))) (x ∘ σ₁ ∘ Fin.castAdd (n + 1)) ∘
              σ₂ ∘ Fin.natAdd k))
            (Fin.cons (μ (x ∘ σ₁ ∘ Fin.natAdd (k + n))) (x ∘ σ₁ ∘ Fin.castAdd (n + 1)) ∘
              σ₂ ∘ Fin.castAdd (n + 1))) =
      (∑ σ₂ ∈ (unshuffles k (n + 1)).filter (fun σ => σ (Fin.natAdd k 0) = 0),
        (Equiv.Perm.sign σ₁ : ℤ) • (Equiv.Perm.sign σ₂ : ℤ) •
          ω (Fin.cons
            (μ (Fin.cons (μ (x ∘ σ₁ ∘ Fin.natAdd (k + n))) (x ∘ σ₁ ∘ Fin.castAdd (n + 1)) ∘
              σ₂ ∘ Fin.natAdd k))
            (Fin.cons (μ (x ∘ σ₁ ∘ Fin.natAdd (k + n))) (x ∘ σ₁ ∘ Fin.castAdd (n + 1)) ∘
              σ₂ ∘ Fin.castAdd (n + 1)))) +
      (∑ σ₂ ∈ (unshuffles k (n + 1)).filter (fun σ => ¬ σ (Fin.natAdd k 0) = 0),
        (Equiv.Perm.sign σ₁ : ℤ) • (Equiv.Perm.sign σ₂ : ℤ) •
          ω (Fin.cons
            (μ (Fin.cons (μ (x ∘ σ₁ ∘ Fin.natAdd (k + n))) (x ∘ σ₁ ∘ Fin.castAdd (n + 1)) ∘
              σ₂ ∘ Fin.natAdd k))
            (Fin.cons (μ (x ∘ σ₁ ∘ Fin.natAdd (k + n))) (x ∘ σ₁ ∘ Fin.castAdd (n + 1)) ∘
              σ₂ ∘ Fin.castAdd (n + 1)))) :=
    fun σ₁ _ => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
    nested_sum_zero n k μ ω hjac x, disjoint_sum_zero n k heven μ ω x, add_zero]

/-! ### Helper 5: Classical `m = 2` (`n = 1`) equivalence (Part 4) -/

private lemma unshuffles_one_two :
    unshuffles 1 2 =
      {1, Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1} := by
  decide

private lemma jacobiSh_eq_jacobiCyc_two {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (μ : L [⋀^Fin 2]→ₗ[R] L) (x : Fin (1 + 2) → L) :
    jacobiSh μ x = jacobiCyc μ x := by
  unfold jacobiSh jacobiCyc
  rw [unshuffles_one_two]
  have h12 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by decide
  have h13 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  have h23 : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]
  rw [Fin.sum_univ_three]
  have hs1 : (Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) : ℤ) = 1 := by decide
  have hs2 : (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) = -1 := by decide
  have hs3 : (Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) : ℤ) = 1 := by
    decide
  rw [hs1, hs2, hs3, one_smul, neg_one_smul, one_smul]
  have ht1 : Fin.cons (α := fun _ => L) (μ (x ∘ (1 : Equiv.Perm (Fin 3)) ∘ Fin.natAdd 1))
        (x ∘ (1 : Equiv.Perm (Fin 3)) ∘ Fin.castAdd 2) =
      Fin.cons (α := fun _ => L) (μ (x ∘ Equiv.addRight (0 : Fin 3) ∘ Fin.natAdd 1))
        (x ∘ Equiv.addRight (0 : Fin 3) ∘ Fin.castAdd 2) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; congr 1; funext l; fin_cases l <;> rfl
    · fin_cases j; rfl
  have ht2 : -μ (Fin.cons (μ (x ∘ Equiv.swap (0 : Fin 3) 1 ∘ Fin.natAdd 1))
        (x ∘ Equiv.swap (0 : Fin 3) 1 ∘ Fin.castAdd 2)) =
      μ (Fin.cons (μ (x ∘ Equiv.addRight (1 : Fin 3) ∘ Fin.natAdd 1))
        (x ∘ Equiv.addRight (1 : Fin 3) ∘ Fin.castAdd 2)) := by
    have hswap_in : x ∘ Equiv.addRight (1 : Fin 3) ∘ Fin.natAdd 1 =
        (x ∘ Equiv.swap (0 : Fin 3) 1 ∘ Fin.natAdd 1) ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext i; fin_cases i <;> rfl
    have hcast_eq : x ∘ Equiv.addRight (1 : Fin 3) ∘ Fin.castAdd 2 =
        x ∘ Equiv.swap (0 : Fin 3) 1 ∘ Fin.castAdd 2 := by
      funext i; fin_cases i; rfl
    rw [hswap_in, hcast_eq, μ.map_swap _ (by decide : (0 : Fin 2) ≠ 1)]
    have hcons_neg : Fin.cons (α := fun _ => L) (-μ (x ∘ Equiv.swap (0 : Fin 3) 1 ∘ Fin.natAdd 1))
        (x ∘ Equiv.swap (0 : Fin 3) 1 ∘ Fin.castAdd 2) =
        Function.update (Fin.cons (α := fun _ => L) (μ (x ∘ Equiv.swap (0 : Fin 3) 1 ∘ Fin.natAdd 1))
          (x ∘ Equiv.swap (0 : Fin 3) 1 ∘ Fin.castAdd 2)) (0 : Fin 2)
          ((-1 : R) • μ (x ∘ Equiv.swap (0 : Fin 3) 1 ∘ Fin.natAdd 1)) := by
      rw [fin_cons_update_zero, neg_one_smul]
    rw [hcons_neg, μ.map_update_smul, neg_one_smul, fin_cons_update_zero]
  have ht3 : Fin.cons (α := fun _ => L)
        (μ (x ∘ (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) ∘ Fin.natAdd 1))
        (x ∘ (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) ∘ Fin.castAdd 2) =
      Fin.cons (α := fun _ => L) (μ (x ∘ Equiv.addRight (2 : Fin 3) ∘ Fin.natAdd 1))
        (x ∘ Equiv.addRight (2 : Fin 3) ∘ Fin.castAdd 2) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; congr 1; funext l; fin_cases l <;> rfl
    · fin_cases j; rfl
  rw [ht1, ht2, ht3, add_assoc]

private lemma jacobiCyc_two_iff_leibniz {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (μ : L [⋀^Fin 2]→ₗ[R] L) :
    (∀ x, jacobiCyc μ x = 0) ↔
      ∀ a b c : L, μ ![a, μ ![b, c]] = μ ![μ ![a, b], c] + μ ![b, μ ![a, c]] := by
  have hantisym : ∀ u v : L, μ ![u, v] = -μ ![v, u] := by
    intro u v
    have h : ![u, v] = ![v, u] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext i; fin_cases i <;> rfl
    rw [h, μ.map_swap _ (by decide : (0 : Fin 2) ≠ 1)]
  have heval' : ∀ a b c : L,
      jacobiCyc μ ![a, b, c] =
        -μ ![a, μ ![b, c]] + μ ![μ ![a, b], c] + μ ![b, μ ![a, c]] := by
    intro a b c
    have h1 : jacobiCyc μ ![a, b, c] =
        μ ![μ ![b, c], a] + μ ![μ ![c, a], b] + μ ![μ ![a, b], c] := by
      unfold jacobiCyc
      rw [Fin.sum_univ_three]
      have t0 : Fin.cons (μ (![a, b, c] ∘ Equiv.addRight (0 : Fin 3) ∘ Fin.natAdd 1))
          (![a, b, c] ∘ Equiv.addRight (0 : Fin 3) ∘ Fin.castAdd 2) = ![μ ![b, c], a] := by
        funext i; fin_cases i
        · simp; congr 1; funext j; fin_cases j <;> rfl
        · rfl
      have t1 : Fin.cons (μ (![a, b, c] ∘ Equiv.addRight (1 : Fin 3) ∘ Fin.natAdd 1))
          (![a, b, c] ∘ Equiv.addRight (1 : Fin 3) ∘ Fin.castAdd 2) = ![μ ![c, a], b] := by
        funext i; fin_cases i
        · simp; congr 1; funext j; fin_cases j <;> rfl
        · rfl
      have t2 : Fin.cons (μ (![a, b, c] ∘ Equiv.addRight (2 : Fin 3) ∘ Fin.natAdd 1))
          (![a, b, c] ∘ Equiv.addRight (2 : Fin 3) ∘ Fin.castAdd 2) = ![μ ![a, b], c] := by
        funext i; fin_cases i
        · simp; congr 1; funext j; fin_cases j <;> rfl
        · rfl
      rw [t0, t1, t2]
    rw [h1, hantisym (μ ![b, c]) a, hantisym c a]
    have hneg : μ ![-μ ![a, c], b] = -μ ![μ ![a, c], b] := by
      have hupd : ![-μ ![a, c], b] =
          Function.update ![μ ![a, c], b] (0 : Fin 2) ((-1 : R) • μ ![a, c]) := by
        funext i; fin_cases i <;> simp
      have hupd2 : Function.update ![μ ![a, c], b] (0 : Fin 2) (μ ![a, c]) = ![μ ![a, c], b] := by
        funext i; fin_cases i <;> simp
      rw [hupd, μ.map_update_smul, neg_one_smul, hupd2]
    rw [hneg, hantisym (μ ![a, c]) b, neg_neg]
    abel
  constructor
  · intro h a b c
    have h0 := h ![a, b, c]
    rw [heval'] at h0
    have := eq_of_sub_eq_zero (a := μ ![μ ![a, b], c] + μ ![b, μ ![a, c]]) (b := μ ![a, μ ![b, c]])
      (by rw [← h0]; abel)
    exact this.symm
  · intro h x
    have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
    rw [hx, heval', h (x 0) (x 1) (x 2)]
    abel

/-! ### Helper 6: Sharpness counterexamples at `m = 4` and `m = 3` (Part 5) -/

private def mu4 : (Fin 4 → ℚ) [⋀^Fin 4]→ₗ[ℚ] (Fin 4 → ℚ) :=
  (Matrix.detRowAlternating : (Fin 4 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ).smulRight (Pi.single 0 (1 : ℚ))

private lemma alt_seven_on_four_zero (f : (Fin 4 → ℚ) [⋀^Fin 7]→ₗ[ℚ] ℚ)
    (z : Fin 7 → Fin 4 → ℚ) : f z = 0 := by
  have hz : z = fun i => ∑ j ∈ (Finset.univ : Finset (Fin 4)), z i j • Pi.single j (1 : ℚ) := by
    funext i a
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  change f.toMultilinearMap z = 0
  rw [hz, MultilinearMap.map_sum_finset]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [MultilinearMap.map_smul_univ]
  have hdup : ∃ a b : Fin 7, a ≠ b ∧ g a = g b :=
    Fintype.exists_ne_map_eq_of_card_lt g (by decide : Fintype.card (Fin 4) < Fintype.card (Fin 7))
  rcases hdup with ⟨a, b, hab, hgab⟩
  have hf0 : f (fun i => Pi.single (g i) (1 : ℚ)) = 0 :=
    f.map_eq_zero_of_eq (fun i => Pi.single (g i) (1 : ℚ)) (i := a) (j := b) (by simp [hgab]) hab
  change (∏ i, z i (g i)) • f (fun i => Pi.single (g i) (1 : ℚ)) = 0
  rw [hf0, smul_zero]

private lemma jacobiSh_mu4_zero (z : Fin 7 → Fin 4 → ℚ) : jacobiSh mu4 z = 0 := by
  ext i
  let ωi : (Fin 4 → ℚ) [⋀^Fin 1]→ₗ[ℚ] ℚ :=
    { toFun := fun v => v 0 i
      map_update_add' := fun _ j _ _ => by fin_cases j; simp
      map_update_smul' := fun _ j _ _ => by fin_cases j; simp
      map_eq_zero_of_eq' := fun _ a b _ hab => absurd (Subsingleton.elim a b) hab }
  let d1 : (Fin 4 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ := cochainDiffAlt (k := 0) (m := 4) mu4 ωi
  let d2 : (Fin 4 → ℚ) [⋀^Fin 7]→ₗ[ℚ] ℚ := cochainDiffAlt (k := 3) (m := 4) mu4 d1
  have hd2_zero : d2 z = 0 := alt_seven_on_four_zero d2 z
  have hd2_eq : d2 z = jacobiSh mu4 z i := by
    change cochainDiffEval mu4 d1 z = _
    unfold cochainDiffEval
    have hd1_eval : ∀ w : Fin 4 → Fin 4 → ℚ, d1 w = mu4 w i := by
      intro w
      change cochainDiffEval mu4 ωi w = _
      unfold cochainDiffEval
      have hu04 : unshuffles 0 4 = {1} := by decide
      rw [hu04, Finset.sum_singleton, map_one, Units.val_one, one_smul]
      change (Fin.cons (α := fun _ => Fin 4 → ℚ) (mu4 (w ∘ (1 : Equiv.Perm (Fin 4)) ∘ Fin.natAdd 0))
        (w ∘ (1 : Equiv.Perm (Fin 4)) ∘ Fin.castAdd 4)) 0 i = mu4 w i
      simp only [Fin.cons_zero]
      congr 2
    simp_rw [hd1_eval]
    unfold jacobiSh
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Pi.smul_apply]
  rw [← hd2_eq, hd2_zero]; rfl

private lemma jacobiCyc_mu4_ne_zero :
    ∃ z : Fin (3 + 4) → Fin 4 → ℚ, jacobiCyc mu4 z ≠ 0 := by
  let e : Fin 4 → Fin 4 → ℚ := fun i => Pi.single i (1 : ℚ)
  let z : Fin 7 → Fin 4 → ℚ := ![e 0, e 1, e 1, e 2, e 3, e 2, e 3]
  refine ⟨z, ?_⟩
  intro h
  have h0 : jacobiCyc mu4 z 0 = 0 := congrFun h 0
  have hval : jacobiCyc mu4 z 0 = 1 := by
    unfold jacobiCyc mu4
    simp only [Finset.sum_apply, AlternatingMap.smulRight_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same, mul_one]
    have hcalc : ∀ r : Fin (3 + 4),
        Matrix.detRowAlternating (Fin.cons
          (Matrix.detRowAlternating (z ∘ Equiv.addRight r ∘ Fin.natAdd 3) • Pi.single (0 : Fin 4) (1 : ℚ))
          (z ∘ Equiv.addRight r ∘ Fin.castAdd 4)) =
        Matrix.detRowAlternating (z ∘ Equiv.addRight r ∘ Fin.natAdd 3) *
          Matrix.detRowAlternating (Fin.cons (e 0) (z ∘ Equiv.addRight r ∘ Fin.castAdd 4)) := by
      intro r
      have hupd : Fin.cons (α := fun _ => Fin 4 → ℚ)
            (Matrix.detRowAlternating (z ∘ Equiv.addRight r ∘ Fin.natAdd 3) • Pi.single (0 : Fin 4) (1 : ℚ))
            (z ∘ Equiv.addRight r ∘ Fin.castAdd 4) =
          Function.update
            (Fin.cons (α := fun _ => Fin 4 → ℚ) (e 0) (z ∘ Equiv.addRight r ∘ Fin.castAdd 4))
            (0 : Fin 4)
            (Matrix.detRowAlternating (z ∘ Equiv.addRight r ∘ Fin.natAdd 3) • e 0) :=
        (fin_cons_update_zero (e 0) _ _).symm
      rw [hupd, Matrix.detRowAlternating.map_update_smul, fin_cons_update_zero, smul_eq_mul]
    have h7 : ∀ f : Fin (3 + 4) → ℚ,
        ∑ r : Fin (3 + 4), f r = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := Fin.sum_univ_seven
    rw [h7, hcalc, hcalc, hcalc, hcalc, hcalc, hcalc, hcalc]
    have hz0 : Matrix.detRowAlternating (z ∘ Equiv.addRight (0 : Fin 7) ∘ Fin.natAdd 3) = 0 :=
      Matrix.detRowAlternating.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
    have hz1 : Matrix.detRowAlternating (z ∘ Equiv.addRight (1 : Fin 7) ∘ Fin.natAdd 3) = 0 :=
      Matrix.detRowAlternating.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
    have hz3 : Matrix.detRowAlternating (Fin.cons (α := fun _ => Fin 4 → ℚ) (e 0)
        (z ∘ Equiv.addRight (3 : Fin 7) ∘ Fin.castAdd 4)) = 0 :=
      Matrix.detRowAlternating.map_eq_zero_of_eq _ (i := 1) (j := 3) rfl (by decide)
    have hz4 : Matrix.detRowAlternating (Fin.cons (α := fun _ => Fin 4 → ℚ) (e 0)
        (z ∘ Equiv.addRight (4 : Fin 7) ∘ Fin.castAdd 4)) = 0 :=
      Matrix.detRowAlternating.map_eq_zero_of_eq _ (i := 1) (j := 3) rfl (by decide)
    have hz5 : Matrix.detRowAlternating (z ∘ Equiv.addRight (5 : Fin 7) ∘ Fin.natAdd 3) = 0 :=
      Matrix.detRowAlternating.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    have hz6 : Matrix.detRowAlternating (Fin.cons (α := fun _ => Fin 4 → ℚ) (e 0)
        (z ∘ Equiv.addRight (6 : Fin 7) ∘ Fin.castAdd 4)) = 0 :=
      Matrix.detRowAlternating.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
    have hz2a : Matrix.detRowAlternating (z ∘ Equiv.addRight (2 : Fin 7) ∘ Fin.natAdd 3) = 1 := by
      let π : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
      have hrow : (z ∘ Equiv.addRight (2 : Fin 7) ∘ Fin.natAdd 3) =
          (fun i : Fin 4 => e (π i)) := by
        funext i; fin_cases i <;> rfl
      rw [hrow]
      have hperm := Matrix.detRowAlternating.map_perm (R := ℚ) (M := Fin 4 → ℚ) e π
      have hsign : Equiv.Perm.sign π = 1 := by decide
      have hid : Matrix.detRowAlternating e = (1 : ℚ) := by
        have he1 : (Matrix.of e : Matrix (Fin 4) (Fin 4) ℚ) = 1 := by
          ext i j; simp [e, Pi.single_apply, Matrix.one_apply, eq_comm]
        change Matrix.det (Matrix.of e) = 1
        rw [he1, Matrix.det_one]
      change Matrix.detRowAlternating (e ∘ π) = 1
      rw [hperm, hsign, one_smul, hid]
    have hz2b : Matrix.detRowAlternating (Fin.cons (α := fun _ => Fin 4 → ℚ) (e 0)
        (z ∘ Equiv.addRight (2 : Fin 7) ∘ Fin.castAdd 4)) = 1 := by
      have hrow : (Fin.cons (α := fun _ => Fin 4 → ℚ) (e 0)
          (z ∘ Equiv.addRight (2 : Fin 7) ∘ Fin.castAdd 4)) = e := by
        funext i; fin_cases i <;> rfl
      rw [hrow]
      have he1 : (Matrix.of e : Matrix (Fin 4) (Fin 4) ℚ) = 1 := by
        ext i j; simp [e, Pi.single_apply, Matrix.one_apply, eq_comm]
      change Matrix.det (Matrix.of e) = 1
      rw [he1, Matrix.det_one]
    rw [hz0, hz1, hz2a, hz2b, hz3, hz4, hz5, hz6]
    norm_num
  rw [hval] at h0
  exact one_ne_zero h0

private def proj012 : (Fin 8 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v i := v (Fin.castLE (by omega) i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def proj345 : (Fin 8 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v i := v ⟨i.val + 3, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def proj67 : (Fin 8 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v i := v ⟨i.val + 6, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def mu3 : (Fin 8 → ℚ) [⋀^Fin 3]→ₗ[ℚ] (Fin 8 → ℚ) :=
  ((Matrix.detRowAlternating : (Fin 3 → ℚ) [⋀^Fin 3]→ₗ[ℚ] ℚ).compLinearMap proj012).smulRight
      (Pi.single 6 (1 : ℚ)) +
  ((Matrix.detRowAlternating : (Fin 3 → ℚ) [⋀^Fin 3]→ₗ[ℚ] ℚ).compLinearMap proj345).smulRight
      (Pi.single 7 (1 : ℚ))

private def omega2 : (Fin 8 → ℚ) [⋀^Fin 2]→ₗ[ℚ] ℚ :=
  (Matrix.detRowAlternating : (Fin 2 → ℚ) [⋀^Fin 2]→ₗ[ℚ] ℚ).compLinearMap proj67

private lemma mu3_nested_zero (v : Fin 3 → Fin 8 → ℚ) (w : Fin 2 → Fin 8 → ℚ) :
    mu3 (Fin.cons (mu3 v) w) = 0 := by
  have hp0 : proj012 (mu3 v) = 0 := by
    ext i
    fin_cases i <;> simp [proj012, mu3]
  have hp3 : proj345 (mu3 v) = 0 := by
    ext i
    fin_cases i <;> simp [proj345, mu3]
  have h1 : Matrix.detRowAlternating (fun i => proj012 (Fin.cons (α := fun _ => Fin 8 → ℚ) (mu3 v) w i)) = 0 :=
    Matrix.detRowAlternating.map_coord_zero (0 : Fin 3) (by simp [hp0])
  have h2 : Matrix.detRowAlternating (fun i => proj345 (Fin.cons (α := fun _ => Fin 8 → ℚ) (mu3 v) w i)) = 0 :=
    Matrix.detRowAlternating.map_coord_zero (0 : Fin 3) (by simp [hp3])
  change (Matrix.detRowAlternating (fun i => proj012 (Fin.cons (α := fun _ => Fin 8 → ℚ) (mu3 v) w i))) •
      Pi.single (6 : Fin 8) (1 : ℚ) +
    (Matrix.detRowAlternating (fun i => proj345 (Fin.cons (α := fun _ => Fin 8 → ℚ) (mu3 v) w i))) •
      Pi.single (7 : Fin 8) (1 : ℚ) = 0
  rw [h1, h2, zero_smul, zero_smul, add_zero]

private lemma detRowAlternating_eq_one_of_eq_one {n : ℕ} (v : Fin n → Fin n → ℚ)
    (hv : Matrix.of v = (1 : Matrix (Fin n) (Fin n) ℚ)) :
    Matrix.detRowAlternating v = 1 := by
  change Matrix.det (Matrix.of v) = 1
  rw [hv, Matrix.det_one]

private lemma odd_arity_unshuffles_1_3_mem1 : (1 : Equiv.Perm (Fin 4)) ∈ unshuffles 1 3 := by
  rw [mem_unshuffles_iff]
  exact ⟨fun a b hab => hab, fun a b hab => Nat.add_lt_add_left hab 1⟩

private lemma odd_arity_unshuffles_1_3_zero (σ₂ : Equiv.Perm (Fin (1 + 3)))
    (hσ₂ : σ₂ ∈ unshuffles 1 3) (hne1 : σ₂ ≠ 1) : σ₂ (Fin.natAdd 1 (0 : Fin 3)) = 0 := by
  by_contra hne0
  have hmono2 : StrictMono (σ₂ ∘ Fin.natAdd 1) := (mem_unshuffles_iff.mp hσ₂).2
  have h0cast : σ₂ (Fin.castAdd 3 (0 : Fin 1)) = 0 := by
    rcases fin_add_cases (σ₂.symm (0 : Fin 4)) with ⟨a, ha⟩ | ⟨b, hb⟩
    · have ha0 : a = 0 := Subsingleton.elim a 0
      subst ha0; rw [← ha, Equiv.apply_symm_apply]
    · have hb0 : b ≠ 0 := by
        intro h; subst h; apply hne0; rw [← hb, Equiv.apply_symm_apply]
      have hlt : σ₂ (Fin.natAdd 1 0) < σ₂ (Fin.natAdd 1 b) :=
        hmono2 (Nat.pos_of_ne_zero (fun hv => hb0 (Fin.ext hv)))
      rw [← hb, Equiv.apply_symm_apply] at hlt
      exact absurd hlt (Nat.not_lt_zero _)
  apply hne1
  apply unshuffle_eq_of_image_eq hσ₂ odd_arity_unshuffles_1_3_mem1
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
    Equiv.Perm.one_apply]
  constructor
  · rintro ⟨a, rfl⟩; have ha0 : a = 0 := Subsingleton.elim a 0; subst ha0; exact ⟨0, h0cast.symm⟩
  · rintro ⟨a, rfl⟩; have ha0 : a = 0 := Subsingleton.elim a 0; subst ha0; exact ⟨0, h0cast⟩

private abbrev oddE8 : Fin 8 → Fin 8 → ℚ := fun i => Pi.single i (1 : ℚ)

private abbrev oddX6 : Fin 6 → Fin 8 → ℚ := ![oddE8 0, oddE8 1, oddE8 2, oddE8 3, oddE8 4, oddE8 5]

private def oddSwap6 : Equiv.Perm (Fin (3 + 3)) :=
  finSumFinEquiv.permCongr (Equiv.sumComm (Fin 3) (Fin 3))

private lemma oddSwap6_cast (a : Fin 3) : oddSwap6 (Fin.castAdd 3 a) = Fin.natAdd 3 a := by
  fin_cases a <;> decide

private lemma oddSwap6_nat (a : Fin 3) : oddSwap6 (Fin.natAdd 3 a) = Fin.castAdd 3 a := by
  fin_cases a <;> decide

private lemma odd_arity_heval1 : cochainDiffAlt (k := 1) (m := 3) mu3 omega2
    (Fin.cons (oddE8 7) (oddX6 ∘ (1 : Equiv.Perm (Fin 6)) ∘ Fin.castAdd 3)) = 1 := by
  change cochainDiffEval mu3 omega2 _ = 1
  unfold cochainDiffEval
  rw [← Finset.sum_subset (s₁ := {1}) (Finset.singleton_subset_iff.mpr odd_arity_unshuffles_1_3_mem1)]
  · rw [Finset.sum_singleton, map_one, Units.val_one, one_smul]
    have hm0 : mu3 (Fin.cons (oddE8 7) (oddX6 ∘ (1 : Equiv.Perm (Fin 6)) ∘ Fin.castAdd 3) ∘
        (1 : Equiv.Perm (Fin 4)) ∘ Fin.natAdd 1) = oddE8 6 := by
      simp only [mu3, AlternatingMap.add_apply, AlternatingMap.smulRight_apply,
        AlternatingMap.compLinearMap_apply]
      have ha : Matrix.detRowAlternating (fun i => proj012
          ((Fin.cons (oddE8 7) (oddX6 ∘ (1 : Equiv.Perm (Fin 6)) ∘ Fin.castAdd 3) ∘
            (1 : Equiv.Perm (Fin 4)) ∘ Fin.natAdd 1) i)) = 1 :=
        detRowAlternating_eq_one_of_eq_one _ (by
          ext i j; fin_cases i <;> fin_cases j <;> decide)
      have hb : Matrix.detRowAlternating (fun i => proj345
          ((Fin.cons (oddE8 7) (oddX6 ∘ (1 : Equiv.Perm (Fin 6)) ∘ Fin.castAdd 3) ∘
            (1 : Equiv.Perm (Fin 4)) ∘ Fin.natAdd 1) i)) = 0 :=
        Matrix.detRowAlternating.map_coord_zero 0 (by ext i; fin_cases i <;> decide)
      rw [ha, hb, one_smul, zero_smul, add_zero]
    rw [hm0]
    exact detRowAlternating_eq_one_of_eq_one _ (by
      ext i j; fin_cases i <;> fin_cases j <;> decide)
  · intro σ₂ hσ₂ hne1
    simp only [Finset.mem_singleton] at hne1
    have h0in : σ₂ (Fin.natAdd 1 (0 : Fin 3)) = 0 := odd_arity_unshuffles_1_3_zero σ₂ hσ₂ hne1
    have hm0 : mu3 (Fin.cons (oddE8 7) (oddX6 ∘ (1 : Equiv.Perm (Fin 6)) ∘ Fin.castAdd 3) ∘
        σ₂ ∘ Fin.natAdd 1) = 0 := by
      simp only [mu3, AlternatingMap.add_apply, AlternatingMap.smulRight_apply,
        AlternatingMap.compLinearMap_apply]
      have ha : Matrix.detRowAlternating (fun i => proj012
          ((Fin.cons (oddE8 7) (oddX6 ∘ (1 : Equiv.Perm (Fin 6)) ∘ Fin.castAdd 3) ∘
            σ₂ ∘ Fin.natAdd 1) i)) = 0 :=
        Matrix.detRowAlternating.map_coord_zero 0 (by
          simp only [Function.comp_apply, h0in, Fin.cons_zero]
          ext i; fin_cases i <;> decide)
      have hb : Matrix.detRowAlternating (fun i => proj345
          ((Fin.cons (oddE8 7) (oddX6 ∘ (1 : Equiv.Perm (Fin 6)) ∘ Fin.castAdd 3) ∘
            σ₂ ∘ Fin.natAdd 1) i)) = 0 :=
        Matrix.detRowAlternating.map_coord_zero 0 (by
          simp only [Function.comp_apply, h0in, Fin.cons_zero]
          ext i; fin_cases i <;> decide)
      rw [ha, hb, zero_smul, zero_smul, add_zero]
    rw [hm0, omega2.map_coord_zero 0 (by simp), smul_zero]

private lemma odd_arity_heval2 : cochainDiffAlt (k := 1) (m := 3) mu3 omega2
    (Fin.cons (oddE8 6) (oddX6 ∘ oddSwap6 ∘ Fin.castAdd 3)) = -1 := by
  change cochainDiffEval mu3 omega2 _ = -1
  unfold cochainDiffEval
  rw [← Finset.sum_subset (s₁ := {1}) (Finset.singleton_subset_iff.mpr odd_arity_unshuffles_1_3_mem1)]
  · rw [Finset.sum_singleton, map_one, Units.val_one, one_smul]
    have hm0 : mu3 (Fin.cons (oddE8 6) (oddX6 ∘ oddSwap6 ∘ Fin.castAdd 3) ∘
        (1 : Equiv.Perm (Fin 4)) ∘ Fin.natAdd 1) = oddE8 7 := by
      simp only [mu3, AlternatingMap.add_apply, AlternatingMap.smulRight_apply,
        AlternatingMap.compLinearMap_apply]
      have ha : Matrix.detRowAlternating (fun i => proj012
          ((Fin.cons (oddE8 6) (oddX6 ∘ oddSwap6 ∘ Fin.castAdd 3) ∘
            (1 : Equiv.Perm (Fin 4)) ∘ Fin.natAdd 1) i)) = 0 :=
        Matrix.detRowAlternating.map_coord_zero 0 (by
          ext i; fin_cases i <;> decide)
      have hb : Matrix.detRowAlternating (fun i => proj345
          ((Fin.cons (oddE8 6) (oddX6 ∘ oddSwap6 ∘ Fin.castAdd 3) ∘
            (1 : Equiv.Perm (Fin 4)) ∘ Fin.natAdd 1) i)) = 1 :=
        detRowAlternating_eq_one_of_eq_one _ (by
          ext i j
          have hi : Fin.natAdd 1 i = i.succ := by ext; simp; omega
          simp only [Matrix.of_apply, Function.comp_apply, Equiv.Perm.one_apply, hi,
            Fin.cons_succ, oddSwap6_cast]
          fin_cases i <;> fin_cases j <;> decide)
      rw [ha, hb, zero_smul, one_smul, zero_add]
    rw [hm0]
    have hrow : (fun i : Fin 2 => proj67
        (Fin.cons (α := fun _ => Fin 8 → ℚ) (oddE8 7)
          (Fin.cons (α := fun _ => Fin 8 → ℚ) (oddE8 6) (oddX6 ∘ oddSwap6 ∘ Fin.castAdd 3) ∘
            (1 : Equiv.Perm (Fin 4)) ∘ Fin.castAdd 3) i)) =
        (fun i : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℚ) (Equiv.swap (0 : Fin 2) 1 i)) := by
      funext i; ext j; fin_cases i <;> fin_cases j <;> decide
    change Matrix.detRowAlternating (fun i : Fin 2 => proj67
        (Fin.cons (α := fun _ => Fin 8 → ℚ) (oddE8 7)
          (Fin.cons (α := fun _ => Fin 8 → ℚ) (oddE8 6) (oddX6 ∘ oddSwap6 ∘ Fin.castAdd 3) ∘
            (1 : Equiv.Perm (Fin 4)) ∘ Fin.castAdd 3) i)) = -1
    rw [hrow]
    have hperm := Matrix.detRowAlternating.map_perm (R := ℚ) (M := Fin 2 → ℚ)
      (fun i => (1 : Matrix (Fin 2) (Fin 2) ℚ) i) (Equiv.swap (0 : Fin 2) 1)
    have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := by decide
    have hid : Matrix.detRowAlternating (fun i : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℚ) i) = 1 :=
      detRowAlternating_eq_one_of_eq_one _ rfl
    change Matrix.detRowAlternating ((fun i => (1 : Matrix (Fin 2) (Fin 2) ℚ) i) ∘ Equiv.swap 0 1) = -1
    rw [hperm, hsign, hid]
    simp
  · intro σ₂ hσ₂ hne1
    simp only [Finset.mem_singleton] at hne1
    have h0in : σ₂ (Fin.natAdd 1 (0 : Fin 3)) = 0 := odd_arity_unshuffles_1_3_zero σ₂ hσ₂ hne1
    have hm0 : mu3 (Fin.cons (oddE8 6) (oddX6 ∘ oddSwap6 ∘ Fin.castAdd 3) ∘
        σ₂ ∘ Fin.natAdd 1) = 0 := by
      simp only [mu3, AlternatingMap.add_apply, AlternatingMap.smulRight_apply,
        AlternatingMap.compLinearMap_apply]
      have ha : Matrix.detRowAlternating (fun i => proj012
          ((Fin.cons (oddE8 6) (oddX6 ∘ oddSwap6 ∘ Fin.castAdd 3) ∘
            σ₂ ∘ Fin.natAdd 1) i)) = 0 :=
        Matrix.detRowAlternating.map_coord_zero 0 (by
          simp only [Function.comp_apply, h0in, Fin.cons_zero]
          ext i; fin_cases i <;> decide)
      have hb : Matrix.detRowAlternating (fun i => proj345
          ((Fin.cons (oddE8 6) (oddX6 ∘ oddSwap6 ∘ Fin.castAdd 3) ∘
            σ₂ ∘ Fin.natAdd 1) i)) = 0 :=
        Matrix.detRowAlternating.map_coord_zero 0 (by
          simp only [Function.comp_apply, h0in, Fin.cons_zero]
          ext i; fin_cases i <;> decide)
      rw [ha, hb, zero_smul, zero_smul, add_zero]
    rw [hm0, omega2.map_coord_zero 0 (by simp), smul_zero]

private lemma odd_arity_obstruction_three :
    ∃ (μ : (Fin 8 → ℚ) [⋀^Fin 3]→ₗ[ℚ] (Fin 8 → ℚ))
      (ω : (Fin 8 → ℚ) [⋀^Fin 2]→ₗ[ℚ] ℚ)
      (dω : (Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ),
      (∀ y, dω y = cochainDiffEval μ ω y) ∧
      (∀ z, jacobiCyc μ z = 0) ∧
      (∀ z, jacobiSh μ z = 0) ∧
      ∃ x, cochainDiffEval μ dω x ≠ 0 := by
  refine ⟨mu3, omega2, cochainDiffAlt (k := 1) (m := 3) mu3 omega2, fun _ => rfl, ?_, ?_, ?_⟩
  · intro z
    unfold jacobiCyc
    exact Finset.sum_eq_zero fun r _ => mu3_nested_zero _ _
  · intro z
    unfold jacobiSh
    exact Finset.sum_eq_zero fun σ _ => by rw [mu3_nested_zero, smul_zero]
  · refine ⟨oddX6, ?_⟩
    have hproj012_ge : ∀ k : Fin 6, 3 ≤ k.val → proj012 (oddX6 k) = 0 := by
      intro k hk
      fin_cases k <;> (try (dsimp at hk; omega)) <;> (ext i; fin_cases i <;> decide)
    have hproj345_lt : ∀ k : Fin 6, k.val < 3 → proj345 (oddX6 k) = 0 := by
      intro k hk
      fin_cases k <;> (try (dsimp at hk; omega)) <;> (ext i; fin_cases i <;> decide)
    have h1_mem : (1 : Equiv.Perm (Fin 6)) ∈ unshuffles 3 3 := by
      rw [mem_unshuffles_iff]
      exact ⟨fun a b hab => hab, fun a b hab => Nat.add_lt_add_left hab 3⟩
    have hsw_mem : oddSwap6 ∈ unshuffles 3 3 := by
      rw [mem_unshuffles_iff]
      refine ⟨fun a b hab => ?_, fun a b hab => ?_⟩
      · simp only [Function.comp_apply, oddSwap6_cast, Fin.lt_def, Fin.val_natAdd]
        omega
      · simp only [Function.comp_apply, oddSwap6_nat, Fin.lt_def, Fin.val_castAdd]
        exact hab
    have hμ_zero : ∀ σ₁ ∈ unshuffles 3 3, σ₁ ≠ 1 → σ₁ ≠ oddSwap6 →
        mu3 (oddX6 ∘ σ₁ ∘ Fin.natAdd 3) = 0 := by
      intro σ₁ hσ₁ hne1 hnesw
      have hmono : StrictMono (σ₁ ∘ Fin.natAdd 3) := (mem_unshuffles_iff.mp hσ₁).2
      have h0 : ∃ j : Fin 3, proj012 (oddX6 (σ₁ (Fin.natAdd 3 j))) = 0 := by
        by_contra hall
        push Not at hall
        have hlt3 : ∀ j : Fin 3, (σ₁ (Fin.natAdd 3 j)).val < 3 := by
          intro j; by_contra hge; exact hall j (hproj012_ge _ (by omega))
        have hval : ∀ j : Fin 3, σ₁ (Fin.natAdd 3 j) = Fin.castAdd 3 j := by
          have h01 : (σ₁ (Fin.natAdd 3 0)).val < (σ₁ (Fin.natAdd 3 1)).val := hmono (by decide)
          have h12 : (σ₁ (Fin.natAdd 3 1)).val < (σ₁ (Fin.natAdd 3 2)).val := hmono (by decide)
          have h23 : (σ₁ (Fin.natAdd 3 2)).val < 3 := hlt3 2
          intro j; fin_cases j
          · ext; change (σ₁ (Fin.natAdd 3 0)).val = 0; omega
          · ext; change (σ₁ (Fin.natAdd 3 1)).val = 1; omega
          · ext; change (σ₁ (Fin.natAdd 3 2)).val = 2; omega
        have hsw : σ₁ = oddSwap6 := by
          apply unshuffle_eq_of_image_eq hσ₁ hsw_mem
          ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, oddSwap6_cast]
          have hy_iff : (∃ a : Fin 3, σ₁ (Fin.castAdd 3 a) = y) ↔ ¬ ∃ b : Fin 3, σ₁ (Fin.natAdd 3 b) = y := by
            constructor
            · rintro ⟨a, rfl⟩ ⟨b, hb⟩; exact castAdd_ne_natAdd a b (σ₁.injective hb.symm)
            · intro hno
              rcases fin_add_cases (σ₁.symm y) with ⟨a, ha⟩ | ⟨b, hb⟩
              · exact ⟨a, by rw [← ha, Equiv.apply_symm_apply]⟩
              · exact absurd ⟨b, by rw [← hb, Equiv.apply_symm_apply]⟩ hno
          rw [hy_iff]
          simp only [hval]
          constructor
          · intro hno
            rcases fin_add_cases y with ⟨a, rfl⟩ | ⟨b, rfl⟩
            · exact absurd ⟨a, rfl⟩ hno
            · exact ⟨b, rfl⟩
          · rintro ⟨b, rfl⟩ ⟨a, ha⟩
            exact castAdd_ne_natAdd a b ha
        exact hnesw hsw
      have h3 : ∃ j : Fin 3, proj345 (oddX6 (σ₁ (Fin.natAdd 3 j))) = 0 := by
        by_contra hall
        push Not at hall
        have hge3 : ∀ j : Fin 3, 3 ≤ (σ₁ (Fin.natAdd 3 j)).val := by
          intro j; by_contra hlt; exact hall j (hproj345_lt _ (by omega))
        have hval : ∀ j : Fin 3, σ₁ (Fin.natAdd 3 j) = Fin.natAdd 3 j := by
          have h01 : (σ₁ (Fin.natAdd 3 0)).val < (σ₁ (Fin.natAdd 3 1)).val := hmono (by decide)
          have h12 : (σ₁ (Fin.natAdd 3 1)).val < (σ₁ (Fin.natAdd 3 2)).val := hmono (by decide)
          have h03 : 3 ≤ (σ₁ (Fin.natAdd 3 0)).val := hge3 0
          have h26 : (σ₁ (Fin.natAdd 3 2)).val < 6 := (σ₁ (Fin.natAdd 3 2)).isLt
          intro j; fin_cases j
          · ext; change (σ₁ (Fin.natAdd 3 0)).val = 3; omega
          · ext; change (σ₁ (Fin.natAdd 3 1)).val = 4; omega
          · ext; change (σ₁ (Fin.natAdd 3 2)).val = 5; omega
        have h1 : σ₁ = 1 := by
          apply unshuffle_eq_of_image_eq hσ₁ h1_mem
          ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
            Equiv.Perm.one_apply]
          have hy_iff : (∃ a : Fin 3, σ₁ (Fin.castAdd 3 a) = y) ↔ ¬ ∃ b : Fin 3, σ₁ (Fin.natAdd 3 b) = y := by
            constructor
            · rintro ⟨a, rfl⟩ ⟨b, hb⟩; exact castAdd_ne_natAdd a b (σ₁.injective hb.symm)
            · intro hno
              rcases fin_add_cases (σ₁.symm y) with ⟨a, ha⟩ | ⟨b, hb⟩
              · exact ⟨a, by rw [← ha, Equiv.apply_symm_apply]⟩
              · exact absurd ⟨b, by rw [← hb, Equiv.apply_symm_apply]⟩ hno
          rw [hy_iff]
          simp only [hval]
          constructor
          · intro hno
            rcases fin_add_cases y with ⟨a, rfl⟩ | ⟨b, rfl⟩
            · exact ⟨a, rfl⟩
            · exact absurd ⟨b, rfl⟩ hno
          · rintro ⟨a, rfl⟩ ⟨b, hb⟩
            exact castAdd_ne_natAdd a b hb.symm
        exact hne1 h1
      rcases h0 with ⟨j₀, hj₀⟩
      rcases h3 with ⟨j₃, hj₃⟩
      simp only [mu3, AlternatingMap.add_apply, AlternatingMap.smulRight_apply,
        AlternatingMap.compLinearMap_apply]
      have hd0 : Matrix.detRowAlternating (fun j => proj012 ((oddX6 ∘ σ₁ ∘ Fin.natAdd 3) j)) = 0 :=
        Matrix.detRowAlternating.map_coord_zero j₀ hj₀
      have hd3 : Matrix.detRowAlternating (fun j => proj345 ((oddX6 ∘ σ₁ ∘ Fin.natAdd 3) j)) = 0 :=
        Matrix.detRowAlternating.map_coord_zero j₃ hj₃
      rw [hd0, hd3, zero_smul, zero_smul, add_zero]
    have hne_1_sw : (1 : Equiv.Perm (Fin 6)) ≠ oddSwap6 := by
      intro h
      have h0 := congrArg (fun τ => τ (Fin.castAdd 3 (0 : Fin 3))) h
      rw [Equiv.Perm.one_apply, oddSwap6_cast] at h0
      exact castAdd_ne_natAdd (0 : Fin 3) (0 : Fin 3) h0
    have hterm_zero : ∀ σ₁ ∈ unshuffles 3 3, σ₁ ≠ 1 → σ₁ ≠ oddSwap6 →
        (Equiv.Perm.sign σ₁ : ℤ) •
          cochainDiffAlt (k := 1) (m := 3) mu3 omega2
            (Fin.cons (mu3 (oddX6 ∘ σ₁ ∘ Fin.natAdd 3)) (oddX6 ∘ σ₁ ∘ Fin.castAdd 3)) = 0 := by
      intro σ₁ hσ₁ hne1 hnesw
      rw [hμ_zero σ₁ hσ₁ hne1 hnesw]
      have hd : cochainDiffAlt (k := 1) (m := 3) mu3 omega2
          (Fin.cons (0 : Fin 8 → ℚ) (oddX6 ∘ σ₁ ∘ Fin.castAdd 3)) = 0 :=
        (cochainDiffAlt (k := 1) (m := 3) mu3 omega2).map_coord_zero 0 (by simp)
      rw [hd, smul_zero]
    have hsub : ({1, oddSwap6} : Finset (Equiv.Perm (Fin 6))) ⊆ unshuffles 3 3 := by
      intro σ hσ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl
      · exact h1_mem
      · exact hsw_mem
    have hsum2 : cochainDiffEval mu3 (cochainDiffAlt (k := 1) (m := 3) mu3 omega2) oddX6 =
        (Equiv.Perm.sign (1 : Equiv.Perm (Fin 6)) : ℤ) •
          cochainDiffAlt (k := 1) (m := 3) mu3 omega2
            (Fin.cons (mu3 (oddX6 ∘ (1 : Equiv.Perm (Fin 6)) ∘ Fin.natAdd 3))
              (oddX6 ∘ (1 : Equiv.Perm (Fin 6)) ∘ Fin.castAdd 3)) +
        (Equiv.Perm.sign oddSwap6 : ℤ) •
          cochainDiffAlt (k := 1) (m := 3) mu3 omega2
            (Fin.cons (mu3 (oddX6 ∘ oddSwap6 ∘ Fin.natAdd 3)) (oddX6 ∘ oddSwap6 ∘ Fin.castAdd 3)) := by
      unfold cochainDiffEval
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp [hne_1_sw]), Finset.sum_singleton]
      · intro σ₁ hσ₁ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hterm_zero σ₁ hσ₁ hnot.1 hnot.2
    have hmu_id : mu3 (oddX6 ∘ (1 : Equiv.Perm (Fin 6)) ∘ Fin.natAdd 3) = oddE8 7 := by
      simp only [mu3, AlternatingMap.add_apply, AlternatingMap.smulRight_apply,
        AlternatingMap.compLinearMap_apply]
      have h0 : Matrix.detRowAlternating (fun i => proj012 ((oddX6 ∘ (1 : Equiv.Perm (Fin 6)) ∘ Fin.natAdd 3) i)) = 0 :=
        Matrix.detRowAlternating.map_coord_zero 0 (by ext i; fin_cases i <;> decide)
      have h3 : Matrix.detRowAlternating (fun i => proj345 ((oddX6 ∘ (1 : Equiv.Perm (Fin 6)) ∘ Fin.natAdd 3) i)) = 1 :=
        detRowAlternating_eq_one_of_eq_one _ (by ext i j; fin_cases i <;> fin_cases j <;> decide)
      rw [h0, h3, zero_smul, one_smul, zero_add]
    have hmu_sw : mu3 (oddX6 ∘ oddSwap6 ∘ Fin.natAdd 3) = oddE8 6 := by
      simp only [mu3, AlternatingMap.add_apply, AlternatingMap.smulRight_apply,
        AlternatingMap.compLinearMap_apply]
      have h0 : Matrix.detRowAlternating (fun i => proj012 ((oddX6 ∘ oddSwap6 ∘ Fin.natAdd 3) i)) = 1 :=
        detRowAlternating_eq_one_of_eq_one _ (by
          ext i j
          simp only [Matrix.of_apply, Function.comp_apply, oddSwap6_nat]
          fin_cases i <;> fin_cases j <;> decide)
      have h3 : Matrix.detRowAlternating (fun i => proj345 ((oddX6 ∘ oddSwap6 ∘ Fin.natAdd 3) i)) = 0 :=
        Matrix.detRowAlternating.map_coord_zero 0 (by
          simp only [Function.comp_apply, oddSwap6_nat]
          ext i; fin_cases i <;> decide)
      rw [h0, h3, one_smul, zero_smul, add_zero]
    have hsign_sw : Equiv.Perm.sign oddSwap6 = -1 := by
      rw [oddSwap6, Equiv.Perm.sign_permCongr, sign_sumComm_self]
      decide
    rw [hsum2, hmu_id, hmu_sw, odd_arity_heval1, odd_arity_heval2, map_one, hsign_sw]
    norm_num

end OMA.S_mo_335630

open OMA.S_mo_335630

theorem OMA.solution : type_of% @OMA.S_mo_335630.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R L _ _ _ m k μ
    exact ⟨cochainDiffLin m k μ, fun _ _ => rfl⟩
  · intro R L _ _ _ n μ x
    exact antisym_jacobiCyc_eq n μ x
  · intro R L _ _ _ n k heven μ ω dω hdω hjac x
    exact d_squared_zero_of_jacobiSh n k heven μ ω dω hdω hjac x
  · intro L _ _ n k heven μ ω dω hdω hcyc x
    apply d_squared_zero_of_jacobiSh n k heven μ ω dω hdω _ x
    intro z
    have hanti := antisym_jacobiCyc_eq n μ z
    have hlhs : ∑ π : Equiv.Perm (Fin (n + (n + 1))),
        (Equiv.Perm.sign π : ℤ) • jacobiCyc μ (z ∘ π) = 0 :=
      Finset.sum_eq_zero fun π _ => by rw [hcyc, smul_zero]
    rw [hlhs] at hanti
    have hq : (((n + (n + 1)) * n.factorial * (n + 1).factorial : ℕ) : ℚ) • jacobiSh μ z = 0 := by
      rw [Nat.cast_smul_eq_nsmul]
      exact hanti.symm
    have hne : (((n + (n + 1)) * n.factorial * (n + 1).factorial : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero (mul_ne_zero (by omega) (Nat.factorial_ne_zero n))
        (Nat.factorial_ne_zero (n + 1)))
    exact (smul_eq_zero.mp hq).resolve_left hne
  · intro R L _ _ _ μ
    exact ⟨jacobiSh_eq_jacobiCyc_two μ, jacobiCyc_two_iff_leibniz μ⟩
  · exact ⟨mu4, jacobiSh_mu4_zero, jacobiCyc_mu4_ne_zero⟩
  · exact odd_arity_obstruction_three

