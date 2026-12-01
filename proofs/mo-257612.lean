import OMAStatements.S_mo_257612
import Mathlib
open OMA.S_mo_257612
namespace Cancel257
variable {R : Type} [Ring R]
private def split (m : ℕ) : (Fin (m+1) → R) ≃ₗ[R] ((Fin m → R) × R) where
  toFun x := (fun i => x i.castSucc, x (Fin.last m))
  invFun x := Fin.snoc x.1 x.2
  left_inv x := by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv x := by ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private def dot {m : ℕ} (a : Fin m → R) : (Fin m → R) →ₗ[R] R where
  toFun x := ∑ i, x i * a i
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_assoc, smul_eq_mul]
private def shear {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (f : X →ₗ[R] Y) : (X × Y) ≃ₗ[R] (X × Y) where
  toFun p := (p.1,p.2 + f p.1)
  invFun p := (p.1,p.2 - f p.1)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext <;> simp <;> abel
  map_smul' r p := by ext <;> simp [smul_add]
private theorem cancel {P : Type} [AddCommGroup P] [Module R P] {m : ℕ} (h : HasLeftStableRangeLe R 2) (hm : 2 ≤ m) (e : (Fin (m+1) → R) ≃ₗ[R] (P × R)) : Nonempty (P ≃ₗ[R] (Fin m → R)) := by
  classical
  let f := (LinearMap.snd R P R).comp e.toLinearMap
  let a : Fin (m+1) → R := fun i => f (Pi.single i 1)
  have hf (x : Fin (m+1) → R) : f x = ∑ i, x i * a i := by
    have hx : x = ∑ i, x i • Pi.single i (1:R) := by ext j; simp [Pi.single_apply, Finset.sum_apply, apply_ite, smul_eq_mul]
    conv_lhs => rw [hx]
    simp [a, smul_eq_mul]
  obtain ⟨t,c,hc⟩ := h m hm a ⟨e.symm (0,1), by rw [← hf]; change (e (e.symm (0,1))).2 = 1; simp⟩
  let E := (shear (dot t)).trans ((split m).symm.trans e)
  have he (x : Fin m → R) (r : R) : (E (x,r)).2 = (∑ i, x i * (a i.castSucc + t i * a (Fin.last m))) + r * a (Fin.last m) := by
    change f (Fin.snoc x (r + ∑ i, x i * t i)) = _
    rw [hf, Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]; abel
  let u := ((1 - a (Fin.last m)) • c)
  let L := LinearMap.toSpanSingleton R (Fin m → R) u
  let sw := LinearEquiv.prodComm R (Fin m → R) R
  let D := ((sw.trans (shear L)).trans sw.symm).trans E
  have hd : (D (0,1)).2 = 1 := by
    change (E (0 + L 1,1)).2 = 1
    rw [he]; simp [L,u, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hc]
  let v := (D (0,1)).1
  have hdr (r : R) : D (0,r) = (r • v,r) := by
    have h' : D (0,1) = (v,1) := Prod.ext rfl hd
    have hr : (0,r) = r • ((0,1) : (Fin m → R) × R) := by simp [Prod.smul_mk, smul_eq_mul]
    rw [hr, map_smul, h']; simp [Prod.smul_mk, smul_eq_mul]
  let F := ((LinearMap.fst R (Fin m → R) R).comp D.symm.toLinearMap).comp (LinearMap.inl R P R)
  refine ⟨LinearEquiv.ofBijective F ⟨?_,?_⟩⟩
  · apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro p hp
    have hz : (D.symm (p,0)).1 = 0 := hp
    let r := (D.symm (p,0)).2
    have hh : D.symm (p,0) = (0,r) := Prod.ext hz rfl
    have hq := congrArg D hh
    rw [D.apply_symm_apply, hdr] at hq
    have hr : (0:R) = r := congrArg Prod.snd hq
    simpa [← hr] using congrArg Prod.fst hq
  · intro x
    let q := D (x,0)
    refine ⟨q.1 - q.2 • v, ?_⟩
    have hh : (q.1 - q.2 • v,0) = q - D (0,q.2) := by rw [hdr]; ext <;> simp
    change (D.symm (q.1 - q.2 • v,0)).1 = x
    rw [hh,map_sub]; dsimp only [q]; simp
end Cancel257
theorem OMA.solution : type_of% @OMA.S_mo_257612.main := by
  intro R _ h P _ _ k
  induction k with
  | zero =>
    rintro ⟨e⟩
    let z : P ≃ₗ[R] (P × (Fin 0 → R)) := { toFun := fun x => (x,0), invFun := Prod.fst, left_inv := fun _ => rfl, right_inv := fun x => Prod.ext rfl (Subsingleton.elim _ _), map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
    exact ⟨z.trans e⟩
  | succ k ih =>
    rintro ⟨e⟩
    apply ih
    let A := (LinearEquiv.refl R P).prodCongr (Cancel257.split (R := R) k)
    exact Cancel257.cancel h.1 (m := k+2) (by omega) ((e.symm.trans A).trans (LinearEquiv.prodAssoc R P (Fin k → R) R).symm)