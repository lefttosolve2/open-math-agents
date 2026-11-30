import OMAStatements.S_mo_176867
import Mathlib

/-! Proof.
* `ZMod 4` is finite, hence Noetherian.
* For `c ∈ C_X`, `d ∈ C_Y`, `canon (c ⊗ d) = map c d`, and `map c d` commutes with `x ⊗ 1 = map x 1`
  and `1 ⊗ y = map 1 y` because `c` commutes with `x` and `d` with `y` (`TensorProduct.map_mul`);
  by additivity every `canon t` lies in the centralizer of `X ⊠ Y`.
* Non-injectivity: `f₀ = !![0, 2; 0, 0]` commutes with `x₀ = diag(0, 2)`, and
  `canon (f₀ ⊗ f₀) = map f₀ f₀ = 4 • map g g = 0` (`f₀ = 2 • g`). But `f₀ ⊗ f₀ ≠ 0` in
  `C ⊗ C`: every `M ∈ C` has `b M := M e₂ 0` with `2 b M = 0`, so
  `β M N := b M · ⌊b N / 2⌋` is `ZMod 4`-bilinear on `C`, and `β f₀ f₀ = 2 ≠ 0`. -/

namespace OMA.P_mo_176867
open OMA.S_mo_176867 TensorProduct

abbrev V := Fin 2 → ZMod 4
abbrev C := Subalgebra.centralizer (ZMod 4) ({x₀} : Set (Module.End (ZMod 4) V))

/-! ### The centralizer of `X ⊠ Y` -/

lemma canon_tmul {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] (X : Set (Module.End R V)) (Y : Set (Module.End R W))
    (c : Subalgebra.centralizer R X) (d : Subalgebra.centralizer R Y) :
    canon X Y (c ⊗ₜ d) = TensorProduct.map (c : Module.End R V) (d : Module.End R W) := by
  simp only [canon, LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
    Subalgebra.coe_val, TensorProduct.homTensorHomMap_apply]

lemma canon_mem {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] (X : Set (Module.End R V)) (Y : Set (Module.End R W)) (t) :
    canon X Y t ∈ Subalgebra.centralizer R (box X Y) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Subalgebra.zero_mem _
  | tmul c d =>
    rw [Subalgebra.mem_centralizer_iff, canon_tmul]
    have hc := (Subalgebra.mem_centralizer_iff R).1 c.2
    have hd := (Subalgebra.mem_centralizer_iff R).1 d.2
    rintro g (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) <;> refine TensorProduct.ext' fun v w => ?_
    · simp only [Module.End.mul_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul]
      exact congrArg (· ⊗ₜ[R] (d : Module.End R W) w) (LinearMap.congr_fun (hc x hx) v)
    · simp only [Module.End.mul_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul]
      exact congrArg ((c : Module.End R V) v ⊗ₜ[R] ·) (LinearMap.congr_fun (hd y hy) w)
  | add s t hs ht => rw [map_add]; exact Subalgebra.add_mem _ hs ht

/-! ### Non-injectivity -/

noncomputable def g0 : Module.End (ZMod 4) V := Matrix.toLin' !![0, 1; 0, 0]
noncomputable def f0 : Module.End (ZMod 4) V := Matrix.toLin' !![0, 2; 0, 0]

lemma f0_eq : f0 = (2 : ZMod 4) • g0 := by
  unfold f0 g0
  rw [← map_smul]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma f0_mem : f0 ∈ C := by
  rw [Subalgebra.mem_centralizer_iff]
  intro g hg
  rw [Set.mem_singleton_iff] at hg
  subst hg
  unfold x₀ f0
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
  congr 1
  decide

/-- The `(0,1)` entry of an endomorphism. -/
noncomputable def bEntry (M : C) : ZMod 4 := ((M : Module.End (ZMod 4) V) (Pi.single 1 1)) 0

lemma two_bEntry (M : C) : 2 * bEntry M = 0 := by
  have h := (Subalgebra.mem_centralizer_iff (ZMod 4)).1 M.2 x₀ rfl
  have h2 := congrArg (fun F : Module.End (ZMod 4) V => (F (Pi.single 1 1)) 0) h
  simp only [Module.End.mul_apply] at h2
  have hx : x₀ (Pi.single 1 1) = (2 : ZMod 4) • Pi.single 1 1 := by
    unfold x₀; ext i; fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hx0 : ∀ v : V, (x₀ v) 0 = 0 := by
    intro v; unfold x₀; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [hx0, hx, map_smul] at h2
  unfold bEntry
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  exact h2.symm

lemma bEntry_add (M N : C) : bEntry (M + N) = bEntry M + bEntry N := by
  simp [bEntry]

lemma bEntry_smul (r : ZMod 4) (M : C) : bEntry (r • M) = r * bEntry M := by
  simp [bEntry]

/-- `⌊x / 2⌋` as an element of `ZMod 4`. -/
def half (x : ZMod 4) : ZMod 4 := ((x.val / 2 : ℕ) : ZMod 4)

lemma key_add : ∀ x y z : ZMod 4, 2 * x = 0 → 2 * y = 0 → 2 * z = 0 →
    x * half (y + z) = x * half y + x * half z := by decide

lemma key_smul : ∀ r x y : ZMod 4, 2 * x = 0 → 2 * y = 0 →
    x * half (r * y) = r * (x * half y) := by decide

noncomputable def beta : C →ₗ[ZMod 4] C →ₗ[ZMod 4] ZMod 4 :=
  LinearMap.mk₂ (ZMod 4) (fun M N => bEntry M * half (bEntry N))
    (fun M M' N => by rw [bEntry_add]; ring)
    (fun r M N => by rw [bEntry_smul, smul_eq_mul]; ring)
    (fun M N N' => by
      rw [bEntry_add]
      exact key_add _ _ _ (two_bEntry M) (two_bEntry N) (two_bEntry N'))
    (fun r M N => by
      rw [bEntry_smul, smul_eq_mul]
      exact key_smul _ _ _ (two_bEntry M) (two_bEntry N))

lemma bEntry_f0 : bEntry ⟨f0, f0_mem⟩ = 2 := by
  simp [bEntry, f0, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

lemma tmul_ne_zero : (⟨f0, f0_mem⟩ : C) ⊗ₜ[ZMod 4] (⟨f0, f0_mem⟩ : C) ≠ 0 := by
  intro h
  have := congrArg (TensorProduct.lift beta) h
  rw [TensorProduct.lift.tmul, map_zero] at this
  have h2 : beta ⟨f0, f0_mem⟩ ⟨f0, f0_mem⟩ = 2 := by
    show bEntry ⟨f0, f0_mem⟩ * half (bEntry ⟨f0, f0_mem⟩) = 2
    rw [bEntry_f0]; decide
  rw [h2] at this
  exact absurd this (by decide)

lemma canon_f0 : canon ({x₀} : Set (Module.End (ZMod 4) V)) {x₀}
    ((⟨f0, f0_mem⟩ : C) ⊗ₜ[ZMod 4] (⟨f0, f0_mem⟩ : C)) = 0 := by
  rw [canon_tmul]
  show TensorProduct.map f0 f0 = 0
  rw [f0_eq, TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul]
  have : (2 : ZMod 4) * 2 = 0 := by decide
  rw [this, zero_smul]

theorem result : type_of% @OMA.S_mo_176867.main := by
  refine ⟨inferInstance, canon_mem _ _, fun hinj => tmul_ne_zero ?_⟩
  apply hinj
  rw [canon_f0, map_zero]

end OMA.P_mo_176867

theorem OMA.solution : type_of% @OMA.S_mo_176867.main := OMA.P_mo_176867.result
