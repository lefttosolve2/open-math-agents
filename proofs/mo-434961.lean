import OMAStatements.S_mo_434961
import Mathlib.RingTheory.TensorProduct.Pi

open OMA.S_mo_434961 TensorProduct
open scoped TensorProduct

namespace OMA.P_mo_434961

section
variable (R H M N : Type) [CommRing R] [Ring H] [Algebra R H]
  [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M]
  [AddCommGroup N] [Module R N] [Module H N] [IsScalarTower R H N]

@[simp] theorem pair_tmul (a b : H) (m : M) (n : N) :
    tensorPairAction R H M N (a ⊗ₜ b) (m ⊗ₜ n) = (a • m) ⊗ₜ (b • n) := by
  simp [tensorPairAction, lsmulLin]

theorem flip_action (s : H ⊗[R] H) (t : M ⊗[R] N) :
    TensorProduct.comm R M N (tensorPairAction R H M N s t) =
      tensorPairAction R H N M (TensorProduct.comm R H H s) (TensorProduct.comm R M N t) := by
  induction s with
  | zero => simp
  | tmul a b =>
    induction t with
    | zero => simp
    | tmul m n => simp
    | add x y hx hy => simp [hx, hy]
  | add x y hx hy => simp [LinearMap.add_apply, hx, hy]

theorem act_one (s : H ⊗[R] H) :
    tensorPairAction R H H H s (1 ⊗ₜ 1) = s := by
  induction s with
  | zero => simp
  | tmul a b => simp [smul_eq_mul]
  | add x y hx hy => simp [LinearMap.add_apply, hx, hy]
end

theorem iso {R H K : Type} [CommRing R] [Ring H] [Ring K]
    (B : Bialgebra R H) (C : Bialgebra R K)
    (f : @AlgEquiv R H K _ _ _ B.toAlgebra C.toAlgebra) (hf : IsBialgIso B C f) :
    @IsCocommutative R H _ _ B ↔ @IsCocommutative R K _ _ C := by
  letI := B.toAlgebra
  letI := C.toAlgebra
  let e := TensorProduct.congr f.toLinearEquiv f.toLinearEquiv
  have he (s : H ⊗[R] H) : e (TensorProduct.comm R H H s) = TensorProduct.comm R K K (e s) := by
    induction s with
    | zero => simp
    | tmul a b => simp [e]
    | add x y hx hy => simp [hx, hy]
  have hmap (h : H) :
      e (@Coalgebra.comul R H _ _ _ B.toCoalgebraStruct h) =
        @Coalgebra.comul R K _ _ _ C.toCoalgebraStruct (f h) := hf h
  constructor
  · intro h k
    obtain ⟨a, rfl⟩ := f.surjective k
    rw [← hmap a, ← he, h a]
  · intro h a
    apply e.injective
    rw [he, hmap, h (f a)]

abbrev A := Fin 3 → ℚ

noncomputable def coord (D : Type) [Semiring D] [Algebra ℚ D] :
    (D ⊗[ℚ] A) ≃ₐ[ℚ] (Fin 3 → D) :=
  Algebra.TensorProduct.piScalarRight ℚ ℚ D (Fin 3)

@[simp] theorem coord_tmul (D : Type) [Semiring D] [Algebra ℚ D]
    (a : D) (b : A) (i : Fin 3) :
    coord D (a ⊗ₜ b) i = b i • a := rfl

noncomputable def delta (op : Fin 3 → Fin 3 → Fin 3) : A →ₐ[ℚ] (A ⊗[ℚ] A) :=
  (coord A).symm.toAlgHom.comp
    (AlgHom.pi fun j : Fin 3 => AlgHom.pi fun i : Fin 3 =>
      Pi.evalAlgHom ℚ (fun _ : Fin 3 => ℚ) (op i j))

@[simp] theorem delta_eval (op : Fin 3 → Fin 3 → Fin 3) (a : A) (i j : Fin 3) :
    coord A (delta op a) j i = a (op i j) := by
  simp [delta]

noncomputable def make (op : Fin 3 → Fin 3 → Fin 3)
    (ha : ∀ i j k, op (op i j) k = op i (op j k))
    (hl : ∀ i, op 0 i = i) (hr : ∀ i, op i 0 = i) : Bialgebra ℚ A := by
  let d := delta op
  let u := Pi.evalAlgHom ℚ (fun _ : Fin 3 => ℚ) 0
  let a := Algebra.TensorProduct.assoc ℚ ℚ ℚ A A A
  refine Bialgebra.ofAlgHom d u ?_ ?_ ?_
  · apply AlgHom.ext
    intro f
    apply a.symm.injective
    apply (coord (A ⊗[ℚ] A)).injective
    funext k
    apply (coord A).injective
    funext j i
    have l (t : A ⊗[ℚ] A) :
        coord A (coord (A ⊗[ℚ] A) (Algebra.TensorProduct.map d (AlgHom.id ℚ A) t) k) j i =
          coord A t k (op i j) := by
      induction t with
      | zero => simp
      | tmul x y => simp [d, smul_eq_mul]
      | add x y hx hy => simp [hx, hy]
    have r (t : A ⊗[ℚ] A) :
        coord A (coord (A ⊗[ℚ] A) (a.symm (Algebra.TensorProduct.map (AlgHom.id ℚ A) d t)) k) j i =
          coord A t (op j k) i := by
      induction t with
      | zero => simp
      | tmul x y =>
        have h (s : A ⊗[ℚ] A) :
            coord A (coord (A ⊗[ℚ] A) (a.symm (x ⊗ₜ s)) k) j i =
              coord A s k j * x i := by
          induction s with
          | zero => simp
          | tmul y z => simp [a, smul_eq_mul, mul_assoc]
          | add q s hq hs => simp [tmul_add, hq, hs, add_mul]
        simp [h, d, smul_eq_mul]
      | add x y hx hy => simp [hx, hy]
    change coord A (coord (A ⊗[ℚ] A)
      (a.symm (a (Algebra.TensorProduct.map d (AlgHom.id ℚ A) (d f)))) k) j i = _
    rw [AlgEquiv.symm_apply_apply, l, AlgHom.comp_apply, r]
    simp [d, ha]
  · apply AlgHom.ext
    intro f
    apply (Algebra.TensorProduct.lid ℚ A).injective
    funext j
    have h (t : A ⊗[ℚ] A) :
        Algebra.TensorProduct.lid ℚ A (Algebra.TensorProduct.map u (AlgHom.id ℚ A) t) j =
          coord A t j 0 := by
      induction t with
      | zero => simp
      | tmul x y => simp [u, Algebra.TensorProduct.lid_tmul, smul_eq_mul, mul_comm]
      | add x y hx hy => simp [hx, hy]
    simp [AlgHom.comp_apply, h, d, hl]
  · apply AlgHom.ext
    intro f
    apply (Algebra.TensorProduct.rid ℚ ℚ A).injective
    funext i
    have h (t : A ⊗[ℚ] A) :
        Algebra.TensorProduct.rid ℚ ℚ A (Algebra.TensorProduct.map (AlgHom.id ℚ A) u t) i =
          coord A t 0 i := by
      induction t with
      | zero => simp
      | tmul x y => simp [u, Algebra.TensorProduct.rid_tmul]
      | add x y hx hy => simp [hx, hy]
    simp [AlgHom.comp_apply, h, d, hr]

theorem make_cocomm (op : Fin 3 → Fin 3 → Fin 3) (ha hl hr) :
    @IsCocommutative ℚ A _ _ (make op ha hl hr) ↔ ∀ i j, op i j = op j i := by
  have flip_eval (t : A ⊗[ℚ] A) (i j : Fin 3) :
      coord A (TensorProduct.comm ℚ A A t) j i = coord A t i j := by
    induction t with
    | zero => simp
    | tmul x y => simp [smul_eq_mul, mul_comm]
    | add x y hx hy => simp [hx, hy]
  constructor
  · intro h i j
    specialize h (fun k => if k = op i j then 1 else 0)
    change TensorProduct.comm ℚ A A (delta op _) = delta op _ at h
    have h' := congrArg (fun t => coord A t j i) h
    simp only [flip_eval, delta_eval, if_pos rfl] at h'
    by_contra hn
    simp [Ne.symm hn] at h'
  · intro h f
    change TensorProduct.comm ℚ A A (delta op f) = delta op f
    apply (coord A).injective
    funext j i
    simp [flip_eval, h j i]

end OMA.P_mo_434961

open OMA.P_mo_434961 in
theorem OMA.solution : type_of% @OMA.S_mo_434961.main := by
  refine ⟨?_, ?_, fun _ _ _ _ _ _ => iso, ?_⟩
  · intro R H K _ _ _ _ _ f M N _ _ _ _ g
    exact ⟨fun h a m => h (f a) m, fun h b m => by simpa using h (f.symm b) m⟩
  · intro R H _ _ _
    constructor
    · intro h M N _ _ _ _ _ _ _ _ a t
      unfold bialgTensorAction
      rw [flip_action, h a]
    · intro h a
      have hh := h H H a (1 ⊗ₜ 1)
      simpa [bialgTensorAction, act_one] using hh
  · let op : Fin 3 → Fin 3 → Fin 3 := fun i j => if i = 0 then j else i
    let b := make (max : Fin 3 → Fin 3 → Fin 3) (by decide) (by decide) (by decide)
    let c := make op (by decide) (by decide) (by decide)
    have hb : @IsCocommutative ℚ A _ _ b := (make_cocomm ..).2 max_comm
    have hc : ¬ @IsCocommutative ℚ A _ _ c := by
      intro h
      have hh := (make_cocomm ..).1 h 1 2
      exact (by decide : op 1 2 ≠ op 2 1) hh
    exact ⟨b, c, hb, hc, fun f hf => hc ((iso b c f hf).1 hb)⟩
