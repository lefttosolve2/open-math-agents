import OMAReductions.R_mo_448220_R1

-- Step mo-448220.R1.H1: hypothesis H1 of reduction mo-448220.R1
-- Credit: @walterreade

open CategoryTheory MonoidalCategory HomologicalComplex
open scoped TensorProduct BigOperators Classical

namespace Mo448220R1H1

section Char2

variable {G k : Type} [CommGroup G] [Field k] [CharP k 2]

private lemma add_self_eq_zero_mod {M : Type*} [AddCommGroup M] [Module k M] (x : M) :
    x + x = 0 := by
  have h : ((2 : ℕ) : k) • x = 0 := by rw [CharP.cast_eq_zero k 2, zero_smul]
  simpa [two_smul] using h

private lemma neg_eq_self_mod {M : Type*} [AddCommGroup M] [Module k M] (x : M) :
    -x = x :=
  neg_eq_iff_add_eq_zero.mpr (add_self_eq_zero_mod (k := k) x)

private lemma units_int_smul_eq_mod {M : Type*} [AddCommGroup M] [Module k M]
    (u : ℤˣ) (x : M) : u • x = x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simpa using neg_eq_self_mod (k := k) x

private lemma units_int_smul_rep_hom {A B : Rep k G} (u : ℤˣ) (f : A ⟶ B) :
    u • f = f := by
  ext x
  change u • f.hom x = f.hom x
  exact units_int_smul_eq_mod (k := k) u (f.hom x)

private lemma tmul_cancel_char2 {M₁ M₂ : Type*} [AddCommGroup M₁] [Module k M₁]
    [AddCommGroup M₂] [Module k M₂] (a b : M₁) (c d : M₂) :
    (a + b) ⊗ₜ[k] c + a ⊗ₜ[k] (d + c) = a ⊗ₜ[k] d + b ⊗ₜ[k] c := by
  rw [TensorProduct.add_tmul, TensorProduct.tmul_add]
  have hcancel : (a ⊗ₜ[k] c) + (a ⊗ₜ[k] c) = (0 : M₁ ⊗[k] M₂) :=
    add_self_eq_zero_mod (k := k) _
  calc
    (a ⊗ₜ[k] c + b ⊗ₜ[k] c) + (a ⊗ₜ[k] d + a ⊗ₜ[k] c)
        = (a ⊗ₜ[k] c + a ⊗ₜ[k] c) + (a ⊗ₜ[k] d + b ⊗ₜ[k] c) := by abel
    _ = a ⊗ₜ[k] d + b ⊗ₜ[k] c := by rw [hcancel, zero_add]

private lemma g_ne_one [Fintype G] (hcard : Fintype.card G = 2) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) : g ≠ 1 := by
  intro h1
  subst h1
  have hsub : Subsingleton G := by
    refine ⟨fun a b => ?_⟩
    have ha := hg a
    have hb := hg b
    simp only [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at ha hb
    rw [ha, hb]
  have hle : Fintype.card G ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
  omega

private lemma univ_eq_pair [Fintype G] (hcard : Fintype.card G = 2) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    (Finset.univ : Finset G) = {1, g} := by
  symm
  apply Finset.eq_univ_of_card
  rw [Finset.card_pair (g_ne_one hcard g hg).symm, hcard]

omit [CharP k 2] in
private lemma tensor_rho_tmul {A B : Rep k G} (x : G) (a : A) (b : B) :
    (A ⊗ B : Rep k G).ρ x (a ⊗ₜ[k] b) = (A.ρ x a) ⊗ₜ[k] (B.ρ x b) := rfl

omit [CharP k 2] in
private lemma whiskerRight_hom_tmul {A B C : Rep k G} (f : A ⟶ B) (a : A) (c : C) :
    (f ▷ C).hom (a ⊗ₜ[k] c) = (f.hom a) ⊗ₜ[k] c := rfl

omit [CharP k 2] in
private lemma whiskerLeft_hom_tmul {A B C : Rep k G} (f : B ⟶ C) (a : A) (b : B) :
    (A ◁ f).hom (a ⊗ₜ[k] b) = a ⊗ₜ[k] (f.hom b) := rfl

omit [CharP k 2] in
private lemma associator_hom_tmul {A B C : Rep k G} (a : A) (b : B) (c : C) :
    (α_ A B C).hom.hom ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = a ⊗ₜ[k] (b ⊗ₜ[k] c) := rfl

omit [CharP k 2] in
private lemma ι_comm_rho {P : ChainComplex (Rep k G) ℕ} (a b n : ℕ) (h : a + b = n)
    (x : G) (v : (P.X a ⊗ P.X b : Rep k G)) :
    ((P ⊗ P).X n).ρ x ((ιTensorObj P P a b n h).hom v) =
      (ιTensorObj P P a b n h).hom ((P.X a ⊗ P.X b : Rep k G).ρ x v) :=
  (LinearMap.congr_fun ((ιTensorObj P P a b n h).hom.isIntertwining' x) v).symm

end Char2

section Resolution

variable {G k : Type} [CommGroup G] [Fintype G] [Field k] [CharP k 2]
variable (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)

private noncomputable def resC : ChainComplex (Rep k G) ℕ :=
  (Rep.FiniteCyclicGroup.resolution k g hg).complex

private noncomputable def singleAt (n : ℕ) (x : G) : (resC (k := k) g hg).X n :=
  MonoidAlgebra.single x (1 : k)

omit [CharP k 2] in
private lemma resC_rho_singleAt (n : ℕ) (x y : G) :
    ((resC (k := k) g hg).X n).ρ x (singleAt (k := k) g hg n y) =
      singleAt (k := k) g hg n (x * y) := by
  change (Rep.leftRegular k G).ρ x (MonoidAlgebra.single y (1 : k)) =
    MonoidAlgebra.single (x * y) (1 : k)
  simp [Rep.leftRegular]

omit [CharP k 2] in
private lemma resC_ext {n : ℕ} {A : Rep k G} {f f' : (resC (k := k) g hg).X n ⟶ A}
    (h : f.hom (singleAt (k := k) g hg n 1) = f'.hom (singleAt (k := k) g hg n 1)) :
    f = f' :=
  (Rep.leftRegularHomEquiv A).injective h

omit [CharP k 2] in
private lemma resC_hom_singleAt {n : ℕ} {A : Rep k G}
    (f : (resC (k := k) g hg).X n ⟶ A) (x : G) :
    f.hom (singleAt (k := k) g hg n x) = A.ρ x (f.hom (singleAt (k := k) g hg n 1)) := by
  have h1 : singleAt (k := k) g hg n x =
      ((resC (k := k) g hg).X n).ρ x (singleAt (k := k) g hg n 1) := by
    rw [resC_rho_singleAt, mul_one]
  rw [h1]
  exact LinearMap.congr_fun (f.hom.isIntertwining' x) (singleAt (k := k) g hg n 1)

private lemma resC_d_singleAt (hcard : Fintype.card G = 2) (n : ℕ) (x : G) :
    ((resC (k := k) g hg).d (n + 1) n).hom (singleAt (k := k) g hg (n + 1) x) =
      singleAt (k := k) g hg n x + singleAt (k := k) g hg n (x * g) := by
  have h1 : ((resC (k := k) g hg).d (n + 1) n).hom (singleAt (k := k) g hg (n + 1) 1) =
      singleAt (k := k) g hg n 1 + singleAt (k := k) g hg n g := by
    let df : Rep.leftRegular k G ⟶ Rep.leftRegular k G :=
      (Rep.FiniteCyclicGroup.resolution k g hg).complex.d (n + 1) n
    change df.hom (MonoidAlgebra.single 1 (1 : k)) =
      MonoidAlgebra.single 1 (1 : k) + MonoidAlgebra.single g (1 : k)
    have hd_eq : df =
        if Even (n + 1) then (Rep.leftRegular k G).norm
        else Rep.applyAsHom (Rep.leftRegular k G) g - 𝟙 (Rep.leftRegular k G) := by
      dsimp [df, Rep.FiniteCyclicGroup.resolution, Rep.FiniteCyclicGroup.chainComplexFunctor,
        HomologicalComplex.alternatingConst]
      have hrel : (ComplexShape.down ℕ).Rel (n + 1) n := rfl
      rw [if_pos hrel]
    rw [hd_eq]
    split_ifs with he
    · simp only [Rep.norm, Representation.norm]
      change (∑ y : G, (Rep.leftRegular k G).ρ y) (MonoidAlgebra.single 1 (1 : k)) = _
      rw [LinearMap.sum_apply, univ_eq_pair hcard g hg,
        Finset.sum_pair (g_ne_one hcard g hg).symm]
      simp [Rep.leftRegular]
      rfl
    · change (Rep.leftRegular k G).ρ g (MonoidAlgebra.single 1 (1 : k)) -
          MonoidAlgebra.single 1 (1 : k) = _
      have hrho : (Rep.leftRegular k G).ρ g (MonoidAlgebra.single 1 (1 : k)) =
          MonoidAlgebra.single g (1 : k) := by
        simp [Rep.leftRegular]
      rw [hrho, sub_eq_add_neg, neg_eq_self_mod (k := k), add_comm]
      rfl
  rw [resC_hom_singleAt, h1, map_add, resC_rho_singleAt, resC_rho_singleAt, mul_one]

private noncomputable def delta (n : ℕ) :
    (resC (k := k) g hg).X n ⟶ (resC (k := k) g hg ⊗ resC (k := k) g hg).X n :=
  Rep.leftRegularHom _
    (∑ i : Fin (n + 1),
      (ιTensorObj (resC (k := k) g hg) (resC (k := k) g hg) i (n - i) n
        (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
        (singleAt (k := k) g hg i 1 ⊗ₜ[k] singleAt (k := k) g hg (n - i) (g ^ (i : ℕ))))

omit [CharP k 2] in
private lemma delta_apply_one (n : ℕ) :
    (delta (k := k) g hg n).hom (singleAt (k := k) g hg n 1) =
      ∑ i : Fin (n + 1),
        (ιTensorObj (resC (k := k) g hg) (resC (k := k) g hg) i (n - i) n
          (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
          (singleAt (k := k) g hg i 1 ⊗ₜ[k] singleAt (k := k) g hg (n - i) (g ^ (i : ℕ))) := by
  change (Rep.leftRegularHom _ _).hom (MonoidAlgebra.single 1 (1 : k)) = _
  simp

private lemma delta_comm_rhs (hcard : Fintype.card G = 2) (j : ℕ) :
    ((resC (k := k) g hg).d (j + 1) j ≫ delta (k := k) g hg j).hom
        (singleAt (k := k) g hg (j + 1) 1) =
      ∑ p : Fin (j + 1),
        (ιTensorObj (resC (k := k) g hg) (resC (k := k) g hg) p (j - p) j
          (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
          (singleAt (k := k) g hg p 1 ⊗ₜ[k] singleAt (k := k) g hg (j - p) (g ^ (p : ℕ)) +
            singleAt (k := k) g hg p g ⊗ₜ[k] singleAt (k := k) g hg (j - p) (g ^ ((p : ℕ) + 1))) := by
  let c := resC (k := k) g hg
  change (delta (k := k) g hg j).hom ((c.d (j + 1) j).hom (singleAt (k := k) g hg (j + 1) 1)) = _
  rw [resC_d_singleAt g hg hcard, one_mul, map_add, resC_hom_singleAt (x := g), delta_apply_one,
    map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ι_comm_rho, tensor_rho_tmul, resC_rho_singleAt, resC_rho_singleAt, mul_one, ← pow_succ',
    ← map_add]

private lemma d1_apply_singleAt (hcard : Fintype.card G = 2) (p b j : ℕ) (hsum : p + b = j)
    (x y : G) :
    (mapBifunctor.d₁ (resC (k := k) g hg) (resC (k := k) g hg)
      (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (p + 1) b j).hom
      (singleAt (k := k) g hg (p + 1) x ⊗ₜ[k] singleAt (k := k) g hg b y) =
    (ιTensorObj (resC (k := k) g hg) (resC (k := k) g hg) p b j hsum).hom
      ((singleAt (k := k) g hg p x + singleAt (k := k) g hg p (x * g)) ⊗ₜ[k]
        singleAt (k := k) g hg b y) := by
  let c := resC (k := k) g hg
  have hrel : (ComplexShape.down ℕ).Rel (p + 1) p := rfl
  have hd1 := mapBifunctor.d₁_eq c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ)
    hrel b j hsum
  rw [hd1, units_int_smul_rep_hom]
  change (ιTensorObj c c p b j hsum).hom
    (((c.d (p + 1) p) ▷ c.X b).hom (singleAt (k := k) g hg (p + 1) x ⊗ₜ[k] singleAt (k := k) g hg b y)) = _
  rw [whiskerRight_hom_tmul, resC_d_singleAt g hg hcard]

private lemma d2_apply_singleAt (hcard : Fintype.card G = 2) (p b j : ℕ) (hsum : p + b = j)
    (x y : G) :
    (mapBifunctor.d₂ (resC (k := k) g hg) (resC (k := k) g hg)
      (curriedTensor (Rep k G)) (ComplexShape.down ℕ) p (b + 1) j).hom
      (singleAt (k := k) g hg p x ⊗ₜ[k] singleAt (k := k) g hg (b + 1) y) =
    (ιTensorObj (resC (k := k) g hg) (resC (k := k) g hg) p b j hsum).hom
      (singleAt (k := k) g hg p x ⊗ₜ[k]
        (singleAt (k := k) g hg b y + singleAt (k := k) g hg b (y * g))) := by
  let c := resC (k := k) g hg
  have hrel : (ComplexShape.down ℕ).Rel (b + 1) b := rfl
  have hd2 := mapBifunctor.d₂_eq c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ)
    p hrel j hsum
  rw [hd2, units_int_smul_rep_hom]
  change (ιTensorObj c c p b j hsum).hom
    ((c.X p ◁ c.d (b + 1) b).hom (singleAt (k := k) g hg p x ⊗ₜ[k] singleAt (k := k) g hg (b + 1) y)) = _
  rw [whiskerLeft_hom_tmul, resC_d_singleAt g hg hcard]

private lemma delta_comm_lhs (hcard : Fintype.card G = 2) (j : ℕ) :
    (delta (k := k) g hg (j + 1) ≫ (resC (k := k) g hg ⊗ resC (k := k) g hg).d (j + 1) j).hom
        (singleAt (k := k) g hg (j + 1) 1) =
      ∑ p : Fin (j + 1),
        (ιTensorObj (resC (k := k) g hg) (resC (k := k) g hg) p (j - p) j
          (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
          (singleAt (k := k) g hg p 1 ⊗ₜ[k] singleAt (k := k) g hg (j - p) (g ^ (p : ℕ)) +
            singleAt (k := k) g hg p g ⊗ₜ[k] singleAt (k := k) g hg (j - p) (g ^ ((p : ℕ) + 1))) := by
  let c := resC (k := k) g hg
  change ((c ⊗ c).d (j + 1) j).hom
      ((delta (k := k) g hg (j + 1)).hom (singleAt (k := k) g hg (j + 1) 1)) = _
  rw [delta_apply_one, map_sum]
  have hterm : ∀ i : Fin (j + 2),
      ((c ⊗ c).d (j + 1) j).hom
        ((ιTensorObj (resC (k := k) g hg) (resC (k := k) g hg) i (j + 1 - i) (j + 1)
          (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
          (singleAt (k := k) g hg i 1 ⊗ₜ[k] singleAt (k := k) g hg (j + 1 - i) (g ^ (i : ℕ)))) =
      (mapBifunctor.d₁ c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ) i (j + 1 - i) j).hom
        (singleAt (k := k) g hg i 1 ⊗ₜ[k] singleAt (k := k) g hg (j + 1 - i) (g ^ (i : ℕ))) +
      (mapBifunctor.d₂ c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ) i (j + 1 - i) j).hom
        (singleAt (k := k) g hg i 1 ⊗ₜ[k] singleAt (k := k) g hg (j + 1 - i) (g ^ (i : ℕ))) := by
    intro i
    have hcomp : ιTensorObj c c i (j + 1 - i) (j + 1)
          (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)) ≫ (c ⊗ c).d (j + 1) j =
        mapBifunctor.d₁ c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ) i (j + 1 - i) j +
        mapBifunctor.d₂ c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ) i (j + 1 - i) j := by
      change ιMapBifunctor c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ) _ _ _ _ ≫
        (mapBifunctor c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ)).d (j + 1) j = _
      rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
    exact congrArg (fun f : (c.X i ⊗ c.X (j + 1 - i) : Rep k G) ⟶ (c ⊗ c).X j =>
      f.hom (singleAt (k := k) g hg i 1 ⊗ₜ[k] singleAt (k := k) g hg (j + 1 - i) (g ^ (i : ℕ)))) hcomp
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  rw [Finset.sum_add_distrib]
  have hS1 : (∑ i : Fin (j + 2),
      (mapBifunctor.d₁ c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ) i (j + 1 - i) j).hom
        (singleAt (k := k) g hg i 1 ⊗ₜ[k] singleAt (k := k) g hg (j + 1 - i) (g ^ (i : ℕ)))) =
      ∑ p : Fin (j + 1),
        (ιTensorObj c c p (j - p) j (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
          ((singleAt (k := k) g hg p 1 + singleAt (k := k) g hg p g) ⊗ₜ[k]
            singleAt (k := k) g hg (j - p) (g ^ ((p : ℕ) + 1))) := by
    rw [Fin.sum_univ_succ]
    have h0 : (mapBifunctor.d₁ c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ)
        (0 : ℕ) (j + 1 - 0) j) = 0 := by
      apply mapBifunctor.d₁_eq_zero
      intro h
      change _ + 1 = 0 at h
      omega
    rw [Fin.val_zero, h0]
    change (0 : (c ⊗ c).X j) + _ = _
    rw [zero_add]
    refine Finset.sum_congr rfl fun p _ => ?_
    have haux : ∀ b, b = j - p.val →
        (mapBifunctor.d₁ c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ) (p.val + 1) b j).hom
          (singleAt (k := k) g hg (p.val + 1) 1 ⊗ₜ[k] singleAt (k := k) g hg b (g ^ (p.val + 1))) =
        (ιTensorObj c c p (j - p) j (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
          ((singleAt (k := k) g hg p 1 + singleAt (k := k) g hg p g) ⊗ₜ[k]
            singleAt (k := k) g hg (j - p) (g ^ ((p : ℕ) + 1))) := by
      rintro _ rfl
      simpa [one_mul] using d1_apply_singleAt (k := k) g hg hcard p.val (j - p.val) j
        (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) 1 (g ^ (p.val + 1))
    rw [Fin.val_succ]
    exact haux (j + 1 - (p.val + 1)) (by omega)
  have hS2 : (∑ i : Fin (j + 2),
      (mapBifunctor.d₂ c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ) i (j + 1 - i) j).hom
        (singleAt (k := k) g hg i 1 ⊗ₜ[k] singleAt (k := k) g hg (j + 1 - i) (g ^ (i : ℕ)))) =
      ∑ p : Fin (j + 1),
        (ιTensorObj c c p (j - p) j (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
          (singleAt (k := k) g hg p 1 ⊗ₜ[k]
            (singleAt (k := k) g hg (j - p) (g ^ (p : ℕ)) +
              singleAt (k := k) g hg (j - p) (g ^ ((p : ℕ) + 1)))) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (mapBifunctor.d₂ c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ)
        (j + 1) (j + 1 - (j + 1)) j) = 0 := by
      rw [Nat.sub_self]
      apply mapBifunctor.d₂_eq_zero
      intro h
      change _ + 1 = 0 at h
      omega
    rw [Fin.val_last, hlast]
    change _ + (0 : (c ⊗ c).X j) = _
    rw [add_zero]
    refine Finset.sum_congr rfl fun p _ => ?_
    have haux : ∀ b, b = (j - p.val) + 1 →
        (mapBifunctor.d₂ c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ) p.val b j).hom
          (singleAt (k := k) g hg p.val 1 ⊗ₜ[k] singleAt (k := k) g hg b (g ^ p.val)) =
        (ιTensorObj c c p (j - p) j (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
          (singleAt (k := k) g hg p 1 ⊗ₜ[k]
            (singleAt (k := k) g hg (j - p) (g ^ (p : ℕ)) +
              singleAt (k := k) g hg (j - p) (g ^ ((p : ℕ) + 1)))) := by
      rintro _ rfl
      simpa [pow_succ] using d2_apply_singleAt (k := k) g hg hcard p.val (j - p.val) j
        (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) 1 (g ^ p.val)
    rw [Fin.val_castSucc]
    exact haux (j + 1 - p.val) (by omega)
  rw [hS1, hS2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← map_add]
  exact congrArg (ιTensorObj c c p (j - p) j (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))).hom
    (tmul_cancel_char2 (k := k)
      (singleAt (k := k) g hg p 1)
      (singleAt (k := k) g hg p g)
      (singleAt (k := k) g hg (j - p) (g ^ ((p : ℕ) + 1)))
      (singleAt (k := k) g hg (j - p) (g ^ (p : ℕ))))

private noncomputable def Delta (hcard : Fintype.card G = 2) :
    resC (k := k) g hg ⟶ resC (k := k) g hg ⊗ resC (k := k) g hg where
  f := delta (k := k) g hg
  comm' := by
    rintro i j rfl
    apply resC_ext
    exact (delta_comm_lhs (k := k) g hg hcard j).trans (delta_comm_rhs (k := k) g hg hcard j).symm

private noncomputable def ι23 (a b d n : ℕ) (h : a + (b + d) = n) :
    ((resC (k := k) g hg).X a ⊗ ((resC (k := k) g hg).X b ⊗ (resC (k := k) g hg).X d : Rep k G) :
      Rep k G) ⟶
      (resC (k := k) g hg ⊗ (resC (k := k) g hg ⊗ resC (k := k) g hg)).X n :=
  ((resC (k := k) g hg).X a ◁
      ιTensorObj (resC (k := k) g hg) (resC (k := k) g hg) b d (b + d) rfl) ≫
    ιTensorObj (resC (k := k) g hg) (resC (k := k) g hg ⊗ resC (k := k) g hg) a (b + d) n h

private lemma ιTensorObj_whiskerRight_Delta (hcard : Fintype.card G = 2) (r n : ℕ) (hr : r ≤ n) :
    ιTensorObj (resC (k := k) g hg) (resC (k := k) g hg) r (n - r) n (Nat.add_sub_of_le hr) ≫
      (Delta (k := k) g hg hcard ▷ resC (k := k) g hg).f n =
    ((Delta (k := k) g hg hcard).f r ▷ (resC (k := k) g hg).X (n - r)) ≫
      ιTensorObj (resC (k := k) g hg ⊗ resC (k := k) g hg) (resC (k := k) g hg) r (n - r) n
        (Nat.add_sub_of_le hr) := by
  let c := resC (k := k) g hg
  let Δ := Delta (k := k) g hg hcard
  have hm := HomologicalComplex.ι_mapBifunctorMap (f₁ := Δ) (f₂ := 𝟙 c)
    (F := curriedTensor (Rep k G)) (c := ComplexShape.down ℕ) r (n - r) n (Nat.add_sub_of_le hr)
  change ιMapBifunctor c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ) r (n - r) n _ ≫
    (mapBifunctorMap Δ (𝟙 c) (curriedTensor (Rep k G)) (ComplexShape.down ℕ)).f n = _
  rw [hm]
  simp only [HomologicalComplex.id_f, curriedTensor_obj_map, whiskerLeft_id]
  rfl

private lemma ιTensorObj_whiskerLeft_Delta (hcard : Fintype.card G = 2) (a n : ℕ) (ha : a ≤ n) :
    ιTensorObj (resC (k := k) g hg) (resC (k := k) g hg) a (n - a) n (Nat.add_sub_of_le ha) ≫
      (resC (k := k) g hg ◁ Delta (k := k) g hg hcard).f n =
    ((resC (k := k) g hg).X a ◁ (Delta (k := k) g hg hcard).f (n - a)) ≫
      ιTensorObj (resC (k := k) g hg) (resC (k := k) g hg ⊗ resC (k := k) g hg) a (n - a) n
        (Nat.add_sub_of_le ha) := by
  let c := resC (k := k) g hg
  let Δ := Delta (k := k) g hg hcard
  have hm := HomologicalComplex.ι_mapBifunctorMap (f₁ := 𝟙 c) (f₂ := Δ)
    (F := curriedTensor (Rep k G)) (c := ComplexShape.down ℕ) a (n - a) n (Nat.add_sub_of_le ha)
  change ιMapBifunctor c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ) a (n - a) n _ ≫
    (mapBifunctorMap (𝟙 c) Δ (curriedTensor (Rep k G)) (ComplexShape.down ℕ)).f n = _
  rw [hm]
  simp only [HomologicalComplex.id_f, curriedTensor_map_app, id_whiskerRight]
  rfl

omit [CharP k 2] in
private lemma ιTensorObj_associator_hom (a b d r n : ℕ)
    (hab : a + b = r) (hrd : r + d = n) (hsum : a + (b + d) = n) :
    ((ιTensorObj (resC (k := k) g hg) (resC (k := k) g hg) a b r hab ▷
        (resC (k := k) g hg).X d) ≫
      ιTensorObj (resC (k := k) g hg ⊗ resC (k := k) g hg) (resC (k := k) g hg) r d n hrd) ≫
      (α_ (resC (k := k) g hg) (resC (k := k) g hg) (resC (k := k) g hg)).hom.f n =
    (α_ ((resC (k := k) g hg).X a) ((resC (k := k) g hg).X b) ((resC (k := k) g hg).X d)).hom ≫
      ι23 (k := k) g hg a b d n hsum := by
  let c := resC (k := k) g hg
  have h12 := mapBifunctor₁₂.ι_eq (curriedTensor (Rep k G)) (curriedTensor (Rep k G))
    c c c (ComplexShape.down ℕ) (ComplexShape.down ℕ) a b d r n hab hrd
  have h23 := mapBifunctor₂₃.ι_eq (curriedTensor (Rep k G)) (curriedTensor (Rep k G))
    c c c (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
    a b d (b + d) n rfl (by change a + (b + d) = n; exact hsum)
  have hassoc := HomologicalComplex.ι_mapBifunctorAssociatorX_hom
    (curriedAssociatorNatIso (Rep k G)) c c c
    (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
    a b d n (by change a + b + d = n; omega)
  change (((curriedTensor (Rep k G)).map
      (ιMapBifunctor c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ) a b r hab)).app (c.X d) ≫
      ιMapBifunctor (mapBifunctor c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ)) c
        (curriedTensor (Rep k G)) (ComplexShape.down ℕ) r d n hrd) ≫
    (mapBifunctorAssociatorX (curriedAssociatorNatIso (Rep k G)) c c c
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) n).hom =
    (((curriedAssociatorNatIso (Rep k G)).hom.app (c.X a)).app (c.X b)).app (c.X d) ≫
    (((curriedTensor (Rep k G)).obj (c.X a)).map
      (ιMapBifunctor c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ) b d (b + d) rfl) ≫
      ιMapBifunctor c (mapBifunctor c c (curriedTensor (Rep k G)) (ComplexShape.down ℕ))
        (curriedTensor (Rep k G)) (ComplexShape.down ℕ) a (b + d) n hsum)
  rw [← h12, hassoc, h23]
  rfl

private lemma Delta_coassoc_LHS (hcard : Fintype.card G = 2) (n : ℕ) :
    ((Delta (k := k) g hg hcard ≫
        Delta (k := k) g hg hcard ▷ resC (k := k) g hg ≫
        (α_ (resC (k := k) g hg) (resC (k := k) g hg) (resC (k := k) g hg)).hom).f n).hom
      (singleAt (k := k) g hg n 1) =
    ∑ r : Fin (n + 1), ∑ a : Fin (r.val + 1),
      (ι23 (k := k) g hg a.val (r.val - a.val) (n - r.val) n (by omega)).hom
        (singleAt (k := k) g hg a.val 1 ⊗ₜ[k]
          (singleAt (k := k) g hg (r.val - a.val) (g ^ a.val) ⊗ₜ[k]
            singleAt (k := k) g hg (n - r.val) (g ^ r.val))) := by
  let c := resC (k := k) g hg
  let Δ := Delta (k := k) g hg hcard
  change ((α_ c c c).hom.f n).hom (((Δ ▷ c).f n).hom ((Δ.f n).hom (singleAt (k := k) g hg n 1))) = _
  rw [show (Δ.f n).hom (singleAt (k := k) g hg n 1) =
      (delta (k := k) g hg n).hom (singleAt (k := k) g hg n 1) from rfl,
    delta_apply_one, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hstep1 := ιTensorObj_whiskerRight_Delta (k := k) g hg hcard r.val n (Nat.le_of_lt_succ r.isLt)
  have h1 := congrArg (fun f : (c.X r.val ⊗ c.X (n - r.val) : Rep k G) ⟶ ((c ⊗ c) ⊗ c).X n =>
    f.hom (singleAt (k := k) g hg r.val 1 ⊗ₜ[k] singleAt (k := k) g hg (n - r.val) (g ^ r.val))) hstep1
  change ((Δ ▷ c).f n).hom
      ((ιTensorObj c c r.val (n - r.val) n _).hom
        (singleAt (k := k) g hg r.val 1 ⊗ₜ[k] singleAt (k := k) g hg (n - r.val) (g ^ r.val))) =
    (ιTensorObj (c ⊗ c) c r.val (n - r.val) n _).hom
      ((Δ.f r.val ▷ c.X (n - r.val)).hom
        (singleAt (k := k) g hg r.val 1 ⊗ₜ[k] singleAt (k := k) g hg (n - r.val) (g ^ r.val))) at h1
  rw [h1, whiskerRight_hom_tmul,
    show (Δ.f r.val).hom (singleAt (k := k) g hg r.val 1) =
      (delta (k := k) g hg r.val).hom (singleAt (k := k) g hg r.val 1) from rfl,
    delta_apply_one, TensorProduct.sum_tmul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hα := ιTensorObj_associator_hom (k := k) g hg a.val (r.val - a.val) (n - r.val) r.val n
    (Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt))
    (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt)) (by omega)
  have h2 := congrArg (fun f : ((c.X a.val ⊗ c.X (r.val - a.val) : Rep k G) ⊗ c.X (n - r.val) : Rep k G) ⟶
      (c ⊗ (c ⊗ c)).X n =>
    f.hom ((singleAt (k := k) g hg a.val 1 ⊗ₜ[k]
        singleAt (k := k) g hg (r.val - a.val) (g ^ a.val)) ⊗ₜ[k]
      singleAt (k := k) g hg (n - r.val) (g ^ r.val))) hα
  change ((α_ c c c).hom.f n).hom
      ((ιTensorObj (c ⊗ c) c r.val (n - r.val) n _).hom
        (((ιTensorObj c c a.val (r.val - a.val) r.val _).hom
          (singleAt (k := k) g hg a.val 1 ⊗ₜ[k] singleAt (k := k) g hg (r.val - a.val) (g ^ a.val))) ⊗ₜ[k]
          singleAt (k := k) g hg (n - r.val) (g ^ r.val))) =
    (ι23 (k := k) g hg a.val (r.val - a.val) (n - r.val) n _).hom
      (singleAt (k := k) g hg a.val 1 ⊗ₜ[k]
        (singleAt (k := k) g hg (r.val - a.val) (g ^ a.val) ⊗ₜ[k]
          singleAt (k := k) g hg (n - r.val) (g ^ r.val)))
  exact h2

private lemma Delta_coassoc_RHS (hcard : Fintype.card G = 2) (n : ℕ) :
    ((Delta (k := k) g hg hcard ≫
        resC (k := k) g hg ◁ Delta (k := k) g hg hcard).f n).hom
      (singleAt (k := k) g hg n 1) =
    ∑ a : Fin (n + 1), ∑ b : Fin (n - a.val + 1),
      (ι23 (k := k) g hg a.val b.val (n - a.val - b.val) n (by omega)).hom
        (singleAt (k := k) g hg a.val 1 ⊗ₜ[k]
          (singleAt (k := k) g hg b.val (g ^ a.val) ⊗ₜ[k]
            singleAt (k := k) g hg (n - a.val - b.val) (g ^ (a.val + b.val)))) := by
  let c := resC (k := k) g hg
  let Δ := Delta (k := k) g hg hcard
  change ((c ◁ Δ).f n).hom ((Δ.f n).hom (singleAt (k := k) g hg n 1)) = _
  rw [show (Δ.f n).hom (singleAt (k := k) g hg n 1) =
      (delta (k := k) g hg n).hom (singleAt (k := k) g hg n 1) from rfl,
    delta_apply_one, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hstep1 := ιTensorObj_whiskerLeft_Delta (k := k) g hg hcard a.val n (Nat.le_of_lt_succ a.isLt)
  have h1 := congrArg (fun f : (c.X a.val ⊗ c.X (n - a.val) : Rep k G) ⟶ (c ⊗ (c ⊗ c)).X n =>
    f.hom (singleAt (k := k) g hg a.val 1 ⊗ₜ[k] singleAt (k := k) g hg (n - a.val) (g ^ a.val))) hstep1
  change ((c ◁ Δ).f n).hom
      ((ιTensorObj c c a.val (n - a.val) n _).hom
        (singleAt (k := k) g hg a.val 1 ⊗ₜ[k] singleAt (k := k) g hg (n - a.val) (g ^ a.val))) =
    (ιTensorObj c (c ⊗ c) a.val (n - a.val) n _).hom
      ((c.X a.val ◁ Δ.f (n - a.val)).hom
        (singleAt (k := k) g hg a.val 1 ⊗ₜ[k] singleAt (k := k) g hg (n - a.val) (g ^ a.val))) at h1
  rw [h1, whiskerLeft_hom_tmul]
  have hΔa : (Δ.f (n - a.val)).hom (singleAt (k := k) g hg (n - a.val) (g ^ a.val)) =
      ∑ b : Fin (n - a.val + 1),
        (ιTensorObj c c b.val (n - a.val - b.val) (n - a.val)
          (Nat.add_sub_of_le (Nat.le_of_lt_succ b.isLt))).hom
          (singleAt (k := k) g hg b.val (g ^ a.val) ⊗ₜ[k]
            singleAt (k := k) g hg (n - a.val - b.val) (g ^ (a.val + b.val))) := by
    rw [resC_hom_singleAt,
      show (Δ.f (n - a.val)).hom (singleAt (k := k) g hg (n - a.val) 1) =
        (delta (k := k) g hg (n - a.val)).hom (singleAt (k := k) g hg (n - a.val) 1) from rfl,
      delta_apply_one, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ι_comm_rho, tensor_rho_tmul, resC_rho_singleAt, resC_rho_singleAt, mul_one, ← pow_add]
  rw [hΔa, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have heq : b.val + (n - a.val - b.val) = n - a.val := Nat.add_sub_of_le (Nat.le_of_lt_succ b.isLt)
  have hι_aux : ∀ m (hm : m = b.val + (n - a.val - b.val)) (h1 : b.val + (n - a.val - b.val) = m)
      (h2 : a.val + m = n) (h3 : a.val + (b.val + (n - a.val - b.val)) = n),
      (c.X a.val ◁ ιTensorObj c c b.val (n - a.val - b.val) m h1) ≫
        ιTensorObj c (c ⊗ c) a.val m n h2 =
      ι23 (k := k) g hg a.val b.val (n - a.val - b.val) n h3 := by
    rintro _ rfl _ _ _
    rfl
  have hι := hι_aux (n - a.val) heq.symm heq (Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt)) (by omega)
  have h2 := congrArg (fun f : (c.X a.val ⊗ (c.X b.val ⊗ c.X (n - a.val - b.val) : Rep k G) : Rep k G) ⟶
      (c ⊗ (c ⊗ c)).X n =>
    f.hom (singleAt (k := k) g hg a.val 1 ⊗ₜ[k]
      (singleAt (k := k) g hg b.val (g ^ a.val) ⊗ₜ[k]
        singleAt (k := k) g hg (n - a.val - b.val) (g ^ (a.val + b.val))))) hι
  exact h2

private lemma Delta_coassoc (hcard : Fintype.card G = 2) :
    Delta (k := k) g hg hcard ≫
      Delta (k := k) g hg hcard ▷ resC (k := k) g hg ≫
      (α_ (resC (k := k) g hg) (resC (k := k) g hg) (resC (k := k) g hg)).hom =
    Delta (k := k) g hg hcard ≫
      resC (k := k) g hg ◁ Delta (k := k) g hg hcard := by
  apply HomologicalComplex.hom_ext
  intro n
  apply resC_ext
  rw [Delta_coassoc_LHS, Delta_coassoc_RHS, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (p : Σ r : Fin (n + 1), Fin (r.val + 1)) _ =>
      (⟨⟨p.2.val, by omega⟩, ⟨p.1.val - p.2.val, by dsimp only; omega⟩⟩ :
        Σ a : Fin (n + 1), Fin (n - a.val + 1)))
    (fun _ _ => Finset.mem_univ _)
    (fun p₁ _ p₂ _ heq => by
      have ha : p₁.2.val = p₂.2.val := congrArg (fun q => q.1.val) heq
      have hb : p₁.1.val - p₁.2.val = p₂.1.val - p₂.2.val := congrArg (fun q => q.2.val) heq
      have hr : p₁.1.val = p₂.1.val := by omega
      cases p₁ with | mk r₁ a₁ =>
      cases p₂ with | mk r₂ a₂ =>
      have hr' : r₁ = r₂ := Fin.ext hr
      subst hr'
      have ha' : a₁ = a₂ := Fin.ext ha
      subst ha'
      rfl)
    (fun q _ => ⟨⟨⟨q.1.val + q.2.val, by omega⟩, ⟨q.1.val, by dsimp only; omega⟩⟩, Finset.mem_univ _, by
      ext
      · rfl
      · simp⟩)
    (fun p _ => by
      have haux : ∀ (d' r' : ℕ) (hd : d' = n - p.1.val) (hr : r' = p.1.val)
          (hsum1 : p.2.val + ((p.1.val - p.2.val) + (n - p.1.val)) = n)
          (hsum2 : p.2.val + ((p.1.val - p.2.val) + d') = n),
          (ι23 (k := k) g hg p.2.val (p.1.val - p.2.val) (n - p.1.val) n hsum1).hom
            (singleAt (k := k) g hg p.2.val 1 ⊗ₜ[k]
              (singleAt (k := k) g hg (p.1.val - p.2.val) (g ^ p.2.val) ⊗ₜ[k]
                singleAt (k := k) g hg (n - p.1.val) (g ^ p.1.val))) =
          (ι23 (k := k) g hg p.2.val (p.1.val - p.2.val) d' n hsum2).hom
            (singleAt (k := k) g hg p.2.val 1 ⊗ₜ[k]
              (singleAt (k := k) g hg (p.1.val - p.2.val) (g ^ p.2.val) ⊗ₜ[k]
                singleAt (k := k) g hg d' (g ^ r'))) := by
        rintro _ _ rfl rfl _ _
        rfl
      exact haux (n - p.2.val - (p.1.val - p.2.val)) (p.2.val + (p.1.val - p.2.val))
        (by omega) (by omega) _ _)

end Resolution

theorem proof_H1 :
    ∀ (G k : Type) [CommGroup G] [Fintype G] [Field k] [CharP k 2],
      Fintype.card G = 2 → ∀ (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g),
      let P := Rep.FiniteCyclicGroup.resolution k g hg
      ∃ Δ : P.complex ⟶ P.complex ⊗ P.complex,
        (∀ n : ℕ, Δ.f n = Rep.leftRegularHom _
          (∑ i : Fin (n + 1),
            (ιTensorObj P.complex P.complex i (n - i) n
              (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))).hom
              ((MonoidAlgebra.single 1 (1 : k)) ⊗ₜ[k]
                (MonoidAlgebra.single (g ^ (i : ℕ)) (1 : k))))) ∧
        Δ ≫ Δ ▷ P.complex ≫ (α_ P.complex P.complex P.complex).hom =
          Δ ≫ P.complex ◁ Δ := by
  intro G k _ _ _ _ hcard g hg
  exact ⟨Delta (k := k) g hg hcard, fun _ => rfl, Delta_coassoc (k := k) g hg hcard⟩

end Mo448220R1H1

theorem OMA.solution : OMA.R_mo_448220_R1.H1 :=
  Mo448220R1H1.proof_H1
