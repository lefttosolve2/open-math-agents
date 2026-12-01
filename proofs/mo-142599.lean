import OMAStatements.S_mo_142599

open scoped TensorProduct

namespace OMA.S_mo_142599

variable (k R S : Type) [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

section RightFactor
variable (A B : Type) [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module S B] [Module k B] [IsScalarTower k S B]
local instance : Module S (A ⊗[k] B) := rightMod k S A B
lemma right_tmul (s : S) (a : A) (b : B) : s • (a ⊗ₜ[k] b) = a ⊗ₜ[k] (s • b) := by
  change (TensorProduct.comm k A B).symm (s • (TensorProduct.comm k A B) (a ⊗ₜ[k] b)) = _
  simp only [TensorProduct.comm_tmul, TensorProduct.smul_tmul', TensorProduct.comm_symm_tmul]
end RightFactor

theorem ext_tmul_smul (X : Pair k R S) (r : R) (s : S) (z : TProd k R S X) :
    (r ⊗ₜ[k] s : R ⊗[k] S) • z = leftAct k R S X r (rightAct k R S X s z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp [leftAct, rightAct]
  | tmul a b =>
      letI : Module S (X.1.carrier ⊗[k] X.2.carrier) := rightMod k S X.1.carrier X.2.carrier
      letI : Module R (X.1.carrier ⊗[k] X.2.carrier) := TensorProduct.leftModule
      change (r • (s • (a ⊗ₜ[k] b))) = _
      simp only [leftAct, rightAct, TensorProduct.map_tmul, LinearMap.id_apply, scalarMap,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [right_tmul k S X.1.carrier X.2.carrier, TensorProduct.smul_tmul']
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

theorem scalar_left (X : Pair k R S) (c : k) (x : TProd k R S X) :
    leftAct k R S X (algebraMap k R c) x = c • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp [leftAct]
  | tmul a b => simp [leftAct, scalarMap, TensorProduct.smul_tmul']
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

theorem left_one (X : Pair k R S) (x : TProd k R S X) : leftAct k R S X 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp [leftAct]
  | tmul a b => simp [leftAct, scalarMap]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem right_one (X : Pair k R S) (x : TProd k R S X) : rightAct k R S X 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp [rightAct]
  | tmul a b => simp [rightAct, scalarMap]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem left_comm (X Y : Pair k R S) (f : Arrow k R S X Y) (r : R) (x : TProd k R S X) :
    f (leftAct k R S X r x) = leftAct k R S Y r (f x) := by
  have eX : ((r ⊗ₜ[k] (1 : S) : R ⊗[k] S) • x) = leftAct k R S X r x := by
    rw [ext_tmul_smul, right_one]
  have eY : ((r ⊗ₜ[k] (1 : S) : R ⊗[k] S) • f x) = leftAct k R S Y r (f x) := by
    rw [ext_tmul_smul, right_one]
  rw [← eX, ← eY, map_smul]

theorem right_comm (X Y : Pair k R S) (f : Arrow k R S X Y) (s : S) (x : TProd k R S X) :
    f (rightAct k R S X s x) = rightAct k R S Y s (f x) := by
  have eX : (((1 : R) ⊗ₜ[k] s : R ⊗[k] S) • x) = rightAct k R S X s x := by
    rw [ext_tmul_smul, left_one]
  have eY : (((1 : R) ⊗ₜ[k] s : R ⊗[k] S) • f x) = rightAct k R S Y s (f x) := by
    rw [ext_tmul_smul, left_one]
  rw [← eX, ← eY, map_smul]

def toK {X Y : Pair k R S} (f : Arrow k R S X Y) : TProd k R S X →ₗ[k] TProd k R S Y where
  toFun := f
  map_add' := map_add f
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [← scalar_left k R S X c x, left_comm, scalar_left]

namespace Arrow
variable {k R S} {X Y : Pair k R S}
theorem diagonal_tmul (a : X.1.carrier →ₗ[R] Y.1.carrier)
    (b : X.2.carrier →ₗ[S] Y.2.carrier) (x : X.1.carrier) (y : X.2.carrier) :
    diagonal a b (x ⊗ₜ[k] y) = a x ⊗ₜ[k] b y := by
  rfl
end Arrow

noncomputable abbrev freeFP {T : Type} [CommRing T] [Algebra k T] (n : ℕ) : FP k T where
  carrier := Fin n → T
  addGroup := inferInstance
  rMod := inferInstance
  kMod := inferInstance
  scalarTower := inferInstance
  finitePresentation := inferInstance

theorem free_cover (M : FP k R) : ∃ (n : ℕ) (f : (freeFP k (T := R) n).carrier →ₗ[R] M.carrier), Function.Surjective f := by
  letI : Module.FinitePresentation R M.carrier := M.finitePresentation
  obtain ⟨n, m, f, g, hf, hg⟩ := Module.FinitePresentation.exists_fin' R M.carrier
  exact ⟨n, f, hf⟩

noncomputable abbrev freePair (m n : ℕ) : Pair k R S := (freeFP k (T := R) m, freeFP k (T := S) n)

noncomputable abbrev basisElem (m n : ℕ) (i : Fin m) (j : Fin n) : TProd k R S (freePair k R S m n) :=
  (Pi.single i (1 : R)) ⊗ₜ[k] (Pi.single j (1 : S))

theorem basisArrow (m n : ℕ) (X : Pair k R S) (i : Fin m) (j : Fin n)
    (c : TProd k R S X) :
    ∃ h : Arrow k R S (freePair k R S m n) X,
      ∀ u v, h (basisElem k R S m n u v) = if u = i ∧ v = j then c else 0 := by
  classical
  induction c using TensorProduct.induction_on with
  | zero =>
      refine ⟨0, ?_⟩
      intro u v
      simp
  | tmul a b =>
      refine ⟨Arrow.diagonal ((LinearMap.proj i).smulRight a)
        ((LinearMap.proj j).smulRight b), ?_⟩
      intro u v
      unfold basisElem
      rw [Arrow.diagonal_tmul]
      simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_apply]
      split_ifs <;> simp_all

  | add c d hc hd =>
      obtain ⟨f, hf⟩ := hc
      obtain ⟨g, hg⟩ := hd
      refine ⟨f + g, ?_⟩
      intro u v
      change f _ + g _ = _
      rw [hf, hg]
      split_ifs <;> simp

theorem basis_ext (m n : ℕ) (X : Pair k R S)
    (f g : Arrow k R S (freePair k R S m n) X)
    (h : ∀ i j, f (basisElem k R S m n i j) = g (basisElem k R S m n i j)) : f = g := by
  classical
  have point (i : Fin m) (j : Fin n) (r : R) (s : S) :
      f (Pi.single i r ⊗ₜ[k] Pi.single j s) =
        g (Pi.single i r ⊗ₜ[k] Pi.single j s) := by
    have he : leftAct k R S (freePair k R S m n) r
        (rightAct k R S (freePair k R S m n) s (basisElem k R S m n i j)) =
        Pi.single i r ⊗ₜ[k] Pi.single j s := by
      simp only [leftAct, rightAct, basisElem, TensorProduct.map_tmul, LinearMap.id_apply, scalarMap,
        LinearMap.coe_mk, AddHom.coe_mk]
      congr 1 <;> ext t <;> simp [Pi.single_apply] <;> split_ifs <;> simp_all
    rw [← he, left_comm, right_comm, left_comm, right_comm, h]
  apply DFunLike.ext
  intro z
  have hk : toK k R S f = toK k R S g := by
   apply TensorProduct.ext'
   intro a b
   change f (a ⊗ₜ[k] b) = g (a ⊗ₜ[k] b)
   rw [← Finset.univ_sum_single a, ← Finset.univ_sum_single b]
   simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
   apply Finset.sum_congr rfl
   intro i hi
   apply Finset.sum_congr rfl
   intro j hj
   exact point j i (a j) (b i)
  exact DFunLike.congr_fun hk z

theorem lift_free (m n : ℕ) {X Y : Pair k R S}
    (f : Arrow k R S X Y) (q : Arrow k R S (freePair k R S m n) Y)
    (hf : Function.Surjective f) :
    ∃ g : Arrow k R S (freePair k R S m n) X, f.comp g = q := by
  classical
  let c : Fin m → Fin n → TProd k R S X := fun i j =>
    Classical.choose (hf (q (basisElem k R S m n i j)))
  have hc (i : Fin m) (j : Fin n) : f (c i j) = q (basisElem k R S m n i j) :=
    Classical.choose_spec (hf (q (basisElem k R S m n i j)))
  let p : Fin m → Fin n → Arrow k R S (freePair k R S m n) X := fun i j =>
    Classical.choose (basisArrow k R S m n X i j (c i j))
  have hp (i u : Fin m) (j v : Fin n) :
      (p i j) (basisElem k R S m n u v) = if u = i ∧ v = j then c i j else 0 :=
    Classical.choose_spec (basisArrow k R S m n X i j (c i j)) u v
  refine ⟨∑ i, ∑ j, p i j, ?_⟩
  apply basis_ext k R S m n Y
  intro i j
  change f ((∑ i, ∑ j, p i j) (basisElem k R S m n i j)) = _
  have H : ((∑ i, ∑ j, p i j) : Arrow k R S (freePair k R S m n) X)
      (basisElem k R S m n i j) = c i j := by
    simp only [LinearMap.sum_apply, hp]
    rw [Finset.sum_eq_single i]
    · simp
    · intro t ht hne
      simp [Ne.symm hne]
    · simp
  rw [H, hc]

theorem proof_main {X Y : Pair k R S} (f : Arrow k R S X Y) (hf : Function.Surjective f) :
    @Good k R S _ _ _ _ _ X Y f := by
  obtain ⟨m, p, hp⟩ := free_cover k R Y.1
  obtain ⟨n, q, hq⟩ := free_cover k S Y.2
  let d : Arrow k R S (freePair k R S m n) Y :=
    Arrow.diagonal (X := freePair k R S m n) (Y := Y) p q
  have hd : Function.Surjective d := by
    change Function.Surjective (TensorProduct.map (p.restrictScalars k) (q.restrictScalars k))
    exact TensorProduct.map_surjective (g := p.restrictScalars k) (g' := q.restrictScalars k) hp hq
  obtain ⟨g, hg⟩ := lift_free k R S m n (X := X) (Y := Y) f d hf
  apply @Good.cancel k R S _ _ _ _ _ X Y (freePair k R S m n) f g
  rw [hg]
  exact @Good.diagonal k R S _ _ _ _ _ (freePair k R S m n) Y p q hd

end OMA.S_mo_142599

theorem OMA.solution : type_of% @OMA.S_mo_142599.main := by
  exact @OMA.S_mo_142599.proof_main
