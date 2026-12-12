import OMAStatements.S_mo_434961
import Mathlib

open OMA.S_mo_434961

theorem OMA.part1 : (∀ (R H₁ H₂ : Type) [CommRing R] [Ring H₁] [Ring H₂] [Algebra R H₁] [Algebra R H₂]
      (φ : H₁ ≃ₐ[R] H₂)
      (M N : Type) [AddCommGroup M] [AddCommGroup N] [Module H₂ M] [Module H₂ N]
      (f : M →+ N),
      (∀ (h : H₂) (m : M), f (h • m) = h • f m) ↔
      (∀ (h : H₁) (m : M), f (φ h • m) = φ h • f m)) := by
  intro R H₁ H₂ _ _ _ _ _ φ M N _ _ _ _ f
  constructor
  · intro h h1 m; exact h (φ h1) m
  · intro h h2 m
    have := h (φ.symm h2) m
    rwa [φ.apply_symm_apply] at this

theorem OMA.part3 (R H₁ H₂ : Type) [CommRing R] [Ring H₁] [Ring H₂]
      (B₁ : Bialgebra R H₁) (B₂ : Bialgebra R H₂)
      (φ : @AlgEquiv R H₁ H₂ _ _ _ B₁.toAlgebra B₂.toAlgebra) :
      IsBialgIso B₁ B₂ φ →
      (@IsCocommutative R H₁ _ _ B₁ ↔ @IsCocommutative R H₂ _ _ B₂) := by
  let _i1 := B₁
  let _i2 := B₂
  intro hiso
  unfold IsBialgIso at hiso
  unfold IsCocommutative
  have hcomm : ∀ x, TensorProduct.map φ.toLinearMap φ.toLinearMap (TensorProduct.comm R H₁ H₁ x)
      = TensorProduct.comm R H₂ H₂ (TensorProduct.map φ.toLinearMap φ.toLinearMap x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  have hinj : Function.Injective (TensorProduct.map φ.toLinearMap φ.toLinearMap) :=
    (TensorProduct.congr φ.toLinearEquiv φ.toLinearEquiv).injective
  constructor
  · intro h h2
    rw [← φ.apply_symm_apply h2, ← hiso, ← hcomm, h]
  · intro h h1
    apply hinj
    rw [hcomm, hiso, h]

theorem OMA.key (R H M N : Type) [CommRing R] [Ring H] [Algebra R H]
    [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M]
    [AddCommGroup N] [Module R N] [Module H N] [IsScalarTower R H N]
    (x : TensorProduct R H H) (t : TensorProduct R M N) :
    TensorProduct.comm R M N (tensorPairAction R H M N x t) =
      tensorPairAction R H N M (TensorProduct.comm R H H x) (TensorProduct.comm R M N t) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => simp [tensorPairAction, lsmulLin]
    | add p q hp hq => simp only [map_add, hp, hq]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

theorem OMA.unit (R H : Type) [CommRing R] [Ring H] [Algebra R H] (x : TensorProduct R H H) :
    tensorPairAction R H H H x ((1 : H) ⊗ₜ[R] (1 : H)) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [tensorPairAction, lsmulLin]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

theorem OMA.part2 : (∀ (R H : Type) [CommRing R] [Ring H] [Bialgebra R H],
      IsCocommutative R H ↔
        ∀ (M N : Type) [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M]
          [AddCommGroup N] [Module R N] [Module H N] [IsScalarTower R H N]
          (h : H) (t : TensorProduct R M N),
          TensorProduct.comm R M N (bialgTensorAction R H M N h t) =
            bialgTensorAction R H N M h (TensorProduct.comm R M N t)) := by
  intro R H _ _ _
  constructor
  · intro hc M N _ _ _ _ _ _ _ _ h t
    unfold bialgTensorAction
    rw [OMA.key, hc h]
  · intro hall h
    have := hall H H h ((1 : H) ⊗ₜ[R] (1 : H))
    unfold bialgTensorAction at this
    rw [TensorProduct.comm_tmul, OMA.unit] at this
    exact this
namespace OMA.X434961

open scoped TensorProduct

universe u

abbrev Fun (K G : Type u) := G → K

variable {K : Type u} [Field K]

noncomputable def ev {G : Type u} (x : G) : Fun K G →ₐ[K] K :=
  Pi.evalAlgHom K (fun _ => K) x

noncomputable def sep (A G : Type u) [Semiring A] [Algebra K A] [Fintype G] [DecidableEq G] :
    A ⊗[K] Fun K G ≃ₐ[K] (G → A) :=
  Algebra.TensorProduct.piScalarRight K K A G

noncomputable def fiber {A G : Type u} [Semiring A] [Algebra K A] [Fintype G] [DecidableEq G]
    (y : G) : A ⊗[K] Fun K G →ₐ[K] A :=
  (Pi.evalAlgHom K (fun _ => A) y).comp (sep (K := K) A G).toAlgHom

@[simp] theorem fiber_tmul {A G : Type u} [Semiring A] [Algebra K A] [Fintype G] [DecidableEq G]
    (y : G) (a : A) (b : Fun K G) :
    fiber (K := K) y (a ⊗ₜ[K] b) = b y • a := rfl

noncomputable def ev₂ {G H : Type u} [Fintype H] [DecidableEq H] (x : G) (y : H) :
    Fun K G ⊗[K] Fun K H →ₐ[K] K :=
  (ev (K := K) x).comp (fiber (K := K) y)

@[simp] theorem ev₂_tmul {G H : Type u} [Fintype H] [DecidableEq H]
    (x : G) (y : H) (a : Fun K G) (b : Fun K H) :
    ev₂ (K := K) x y (a ⊗ₜ[K] b) = a x * b y := by
  change b y * a x = _
  exact mul_comm _ _

theorem ext₂ {G H : Type u} [Fintype H] [DecidableEq H] {p q : Fun K G ⊗[K] Fun K H}
    (h : ∀ x y, ev₂ (K := K) x y p = ev₂ (K := K) x y q) : p = q :=
  (sep (K := K) (Fun K G) H).injective (funext fun y => funext fun x => h x y)

noncomputable def splitRight {A B G : Type u} [Semiring A] [Algebra K A]
    [Semiring B] [Algebra K B] [Fintype G] [DecidableEq G] :
    A ⊗[K] (B ⊗[K] Fun K G) ≃ₐ[K] (G → A ⊗[K] B) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[K] A) (sep (K := K) B G)).trans
    (Algebra.TensorProduct.piRight K K A (fun _ : G => B))

theorem splitRight_apply {A B G : Type u} [Semiring A] [Algebra K A]
    [Semiring B] [Algebra K B] [Fintype G] [DecidableEq G]
    (p : A ⊗[K] (B ⊗[K] Fun K G)) (z : G) :
    splitRight (K := K) p z = Algebra.TensorProduct.map (AlgHom.id K A) (fiber (K := K) z) p := by
  induction p with
  | zero => simp
  | tmul a b => rfl
  | add p q hp hq =>
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) hp hq

noncomputable def delta {G : Type u} [Fintype G] [DecidableEq G] (m : G → G → G) :
    Fun K G →ₐ[K] (Fun K G ⊗[K] Fun K G) :=
  (sep (K := K) (Fun K G) G).symm.toAlgHom.comp
    (AlgHom.pi (fun y => AlgHom.pi (fun x => ev (K := K) (m x y))))

@[simp] theorem eval_delta {G : Type u} [Fintype G] [DecidableEq G] (m : G → G → G)
    (f : Fun K G) (x y : G) : ev₂ (K := K) x y (delta (K := K) m f) = f (m x y) := by
  change sep (K := K) (Fun K G) G ((sep (K := K) (Fun K G) G).symm (fun y x => f (m x y))) y x = _
  rw [AlgEquiv.apply_symm_apply]

theorem coassoc_fun {G : Type u} [Fintype G] [DecidableEq G] (m : G → G → G)
    (hm : ∀ x y z, m (m x y) z = m x (m y z)) :
    (Algebra.TensorProduct.assoc K K K (Fun K G) (Fun K G) (Fun K G)).toAlgHom.comp
      ((Algebra.TensorProduct.map (delta (K := K) m) (AlgHom.id K (Fun K G))).comp (delta (K := K) m)) =
    (Algebra.TensorProduct.map (AlgHom.id K (Fun K G)) (delta (K := K) m)).comp (delta (K := K) m) := by
  ext f : 1
  apply (splitRight (K := K)).injective
  funext z
  rw [splitRight_apply, splitRight_apply]
  apply ext₂
  intro x y
  let E := fun p : Fun K G ⊗[K] (Fun K G ⊗[K] Fun K G) =>
    ev₂ (K := K) x y (Algebra.TensorProduct.map (AlgHom.id K (Fun K G)) (fiber (K := K) z) p)
  have hl (p : Fun K G ⊗[K] Fun K G) :
      E ((Algebra.TensorProduct.assoc K K K (Fun K G) (Fun K G) (Fun K G))
        (Algebra.TensorProduct.map (delta (K := K) m) (AlgHom.id K (Fun K G)) p)) =
      ev₂ (K := K) (m x y) z p := by
    induction p with
    | zero => simp [E]
    | tmul a b =>
      change E ((Algebra.TensorProduct.assoc K K K (Fun K G) (Fun K G) (Fun K G))
        (delta (K := K) m a ⊗ₜ[K] b)) = _
      have hi (D : Fun K G ⊗[K] Fun K G) :
          E ((Algebra.TensorProduct.assoc K K K (Fun K G) (Fun K G) (Fun K G))
            (D ⊗ₜ[K] b)) = ev₂ (K := K) x y D * b z := by
        induction D with
        | zero => simp [E]
        | tmul c d => simp [E]; ring
        | add c d hc hd => simp [E, TensorProduct.add_tmul, add_mul, ← hc, ← hd]
      rw [hi, eval_delta, ev₂_tmul]
    | add p q hp hq =>
      simpa [E, map_add] using congrArg₂ (· + ·) hp hq
  have hr (p : Fun K G ⊗[K] Fun K G) :
      E (Algebra.TensorProduct.map (AlgHom.id K (Fun K G)) (delta (K := K) m) p) =
      ev₂ (K := K) x (m y z) p := by
    induction p with
    | zero => simp [E]
    | tmul a b =>
      simp only [E, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ev₂_tmul]
      change a x * ev₂ (K := K) y z (delta (K := K) m b) = _
      rw [eval_delta]
    | add p q hp hq => simpa [E, map_add] using congrArg₂ (· + ·) hp hq
  change E ((Algebra.TensorProduct.assoc K K K (Fun K G) (Fun K G) (Fun K G))
    (Algebra.TensorProduct.map (delta (K := K) m) (AlgHom.id K (Fun K G)) (delta (K := K) m f))) =
    E (Algebra.TensorProduct.map (AlgHom.id K (Fun K G)) (delta (K := K) m) (delta (K := K) m f))
  rw [hl, hr, eval_delta, eval_delta, hm]

theorem left_fun {G : Type u} [Fintype G] [DecidableEq G] (m : G → G → G) (e : G)
    (he : ∀ x, m e x = x) :
    (Algebra.TensorProduct.map (ev (K := K) e) (AlgHom.id K (Fun K G))).comp (delta (K := K) m) =
      (Algebra.TensorProduct.lid K (Fun K G)).symm := by
  ext f : 1
  apply (Algebra.TensorProduct.lid K (Fun K G)).injective
  funext x
  have h (p : Fun K G ⊗[K] Fun K G) :
      Algebra.TensorProduct.lid K (Fun K G)
        (Algebra.TensorProduct.map (ev (K := K) e) (AlgHom.id K (Fun K G)) p) x = ev₂ (K := K) e x p := by
    induction p with
    | zero => simp
    | tmul a b => change a e * b x = _; rw [ev₂_tmul]
    | add p q hp hq => simpa using congrArg₂ (· + ·) hp hq
  change Algebra.TensorProduct.lid K (Fun K G)
    (Algebra.TensorProduct.map (ev (K := K) e) (AlgHom.id K (Fun K G)) (delta (K := K) m f)) x =
      (Algebra.TensorProduct.lid K (Fun K G) ((Algebra.TensorProduct.lid K (Fun K G)).symm f)) x
  rw [h, eval_delta, he, AlgEquiv.apply_symm_apply]

theorem right_fun {G : Type u} [Fintype G] [DecidableEq G] (m : G → G → G) (e : G)
    (he : ∀ x, m x e = x) :
    (Algebra.TensorProduct.map (AlgHom.id K (Fun K G)) (ev (K := K) e)).comp (delta (K := K) m) =
      (Algebra.TensorProduct.rid K K (Fun K G)).symm := by
  ext f : 1
  apply (Algebra.TensorProduct.rid K K (Fun K G)).injective
  funext x
  have h (p : Fun K G ⊗[K] Fun K G) :
      Algebra.TensorProduct.rid K K (Fun K G)
        (Algebra.TensorProduct.map (AlgHom.id K (Fun K G)) (ev (K := K) e) p) x = ev₂ (K := K) x e p := by
    induction p with
    | zero => simp
    | tmul a b => change b e * a x = _; rw [ev₂_tmul, mul_comm]
    | add p q hp hq => simpa using congrArg₂ (· + ·) hp hq
  change Algebra.TensorProduct.rid K K (Fun K G)
    (Algebra.TensorProduct.map (AlgHom.id K (Fun K G)) (ev (K := K) e) (delta (K := K) m f)) x =
      (Algebra.TensorProduct.rid K K (Fun K G) ((Algebra.TensorProduct.rid K K (Fun K G)).symm f)) x
  rw [h, eval_delta, he, AlgEquiv.apply_symm_apply]


noncomputable def funBialg {G : Type u} [Fintype G] [DecidableEq G] (m : G → G → G) (e : G)
    (hm : ∀ x y z, m (m x y) z = m x (m y z)) (hl : ∀ x, m e x = x) (hr : ∀ x, m x e = x) :
    Bialgebra K (Fun K G) :=
  Bialgebra.ofAlgHom (delta (K := K) m) (ev (K := K) e) (coassoc_fun m hm) (left_fun m e hl) (right_fun m e hr)

end OMA.X434961

namespace OMA.X434961

open scoped TensorProduct

theorem ev₂_comm (x y : Fin 3) (p : Fun ℚ (Fin 3) ⊗[ℚ] Fun ℚ (Fin 3)) :
    ev₂ (K := ℚ) x y (TensorProduct.comm ℚ _ _ p) = ev₂ (K := ℚ) y x p := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [TensorProduct.comm_tmul, ev₂_tmul, ev₂_tmul, mul_comm]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

noncomputable def B1 : Bialgebra ℚ (Fin 3 → ℚ) :=
  funBialg (K := ℚ) (G := Fin 3) (fun a b => max a b) 0 (by decide) (by decide) (by decide)

noncomputable def B2 : Bialgebra ℚ (Fin 3 → ℚ) :=
  funBialg (K := ℚ) (G := Fin 3) (fun a b => if a = 0 then b else a) 0 (by decide) (by decide) (by decide)

theorem B1_cocomm : @OMA.S_mo_434961.IsCocommutative ℚ (Fin 3 → ℚ) _ _ B1 := by
  intro f
  apply ext₂ (K := ℚ)
  intro x y
  have key : ev₂ (K := ℚ) x y (TensorProduct.comm ℚ _ _
      (delta (K := ℚ) (fun a b : Fin 3 => max a b) f)) =
      ev₂ (K := ℚ) x y (delta (K := ℚ) (fun a b : Fin 3 => max a b) f) := by
    rw [ev₂_comm, eval_delta, eval_delta, max_comm]
  exact key

theorem B2_not_cocomm : ¬ @OMA.S_mo_434961.IsCocommutative ℚ (Fin 3 → ℚ) _ _ B2 := by
  intro h
  have h0 := congrArg (ev₂ (K := ℚ) (1 : Fin 3) (2 : Fin 3)) (h (fun i => if i = 1 then 1 else 0))
  have key : ev₂ (K := ℚ) 1 2 (TensorProduct.comm ℚ _ _
      (delta (K := ℚ) (fun a b : Fin 3 => if a = 0 then b else a)
      (fun i => if i = 1 then (1:ℚ) else 0))) =
      ev₂ (K := ℚ) 1 2 (delta (K := ℚ) (fun a b : Fin 3 => if a = 0 then b else a)
      (fun i => if i = 1 then (1:ℚ) else 0)) := h0
  rw [ev₂_comm, eval_delta, eval_delta] at key
  revert key
  decide

end OMA.X434961

theorem OMA.solution : type_of% @OMA.S_mo_434961.main := by
  refine ⟨OMA.part1, OMA.part2, fun R H₁ H₂ _ _ _ B₁ B₂ φ => OMA.part3 R H₁ H₂ B₁ B₂ φ, ?_⟩
  refine ⟨OMA.X434961.B1, OMA.X434961.B2, OMA.X434961.B1_cocomm, OMA.X434961.B2_not_cocomm, ?_⟩
  intro φ hφ
  exact OMA.X434961.B2_not_cocomm
    ((OMA.part3 ℚ _ _ OMA.X434961.B1 OMA.X434961.B2 φ hφ).mp OMA.X434961.B1_cocomm)
