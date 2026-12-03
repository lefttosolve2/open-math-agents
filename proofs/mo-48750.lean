import OMAStatements.S_mo_48750

open OMA.S_mo_48750 Polynomial
open scoped TensorProduct

namespace OMA.P_mo_48750

private abbrev E := CyclotomicField 7 ℚ
private abbrev G := E ≃ₐ[ℚ] E

private instance : NeZero ((7 : ℕ) : ℚ) := ⟨by norm_num⟩
private instance : IsCyclotomicExtension {7} ℚ E := CyclotomicField.isCyclotomicExtension 7 ℚ
private instance : FiniteDimensional ℚ E := IsCyclotomicExtension.finiteDimensional {7} ℚ E
private instance : IsGalois ℚ E := IsCyclotomicExtension.isGalois {7} ℚ E

private lemma irr7 : Irreducible (Polynomial.cyclotomic 7 ℚ) :=
  Polynomial.cyclotomic.irreducible_rat (by norm_num)

private lemma E_finrank : Module.finrank ℚ E = 6 := by
  rw [IsCyclotomicExtension.finrank E irr7]; decide

private noncomputable def ζ : E := IsCyclotomicExtension.zeta 7 ℚ E
private lemma hζ : IsPrimitiveRoot ζ 7 := IsCyclotomicExtension.zeta_spec 7 ℚ E

private lemma zeta_pow_mod (n : ℕ) : ζ ^ n = ζ ^ (n % 7) := by
  conv_lhs => rw [← Nat.div_add_mod n 7, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

private lemma zeta_six : ζ ^ 6 = -1 - ζ - ζ ^ 2 - ζ ^ 3 - ζ ^ 4 - ζ ^ 5 := by
  have h : (∑ i ∈ Finset.range 7, ζ ^ i) = 0 := hζ.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
  linear_combination h

private lemma q_smul_eq (q : ℚ) (x : E) : q • x = (q : E) * x := by
  exact (Algebra.smul_def q x).trans (by rw [eq_ratCast])

private lemma poly_ne_zero (c0 c1 c2 c3 c4 c5 : ℚ)
    (hne : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0 ∨ c4 ≠ 0 ∨ c5 ≠ 0) :
    (c0 : E) + (c1 : E) * ζ + (c2 : E) * ζ ^ 2 + (c3 : E) * ζ ^ 3 +
      (c4 : E) * ζ ^ 4 + (c5 : E) * ζ ^ 5 ≠ 0 := by
  intro heq
  let pb := hζ.powerBasis ℚ
  have hdim : pb.dim = 6 := by rw [← PowerBasis.finrank pb, E_finrank]
  let c : Fin 6 → ℚ := fun i => match i.1 with
    | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | _ => c5
  have hgen : pb.gen = ζ := hζ.powerBasis_gen ℚ
  have hsum : (∑ i : Fin 6, c i • pb.basis (i.cast hdim.symm)) = 0 := by
    simp only [Fin.sum_univ_six, PowerBasis.basis_eq_pow, hgen, Fin.val_cast]
    change c0 • ζ ^ 0 + c1 • ζ ^ 1 + c2 • ζ ^ 2 + c3 • ζ ^ 3 + c4 • ζ ^ 4 + c5 • ζ ^ 5 = 0
    simp only [q_smul_eq, pow_zero, pow_one, mul_one]
    exact heq
  have hzero := (Fintype.linearIndependent_iff.mp
    (pb.basis.linearIndependent.comp (Fin.castOrderIso hdim.symm)
      (Fin.castOrderIso hdim.symm).injective)) c hsum
  rcases hne with h | h | h | h | h | h <;> first
    | exact h (by simpa [c] using hzero 0) | exact h (by simpa [c] using hzero 1)
    | exact h (by simpa [c] using hzero 2) | exact h (by simpa [c] using hzero 3)
    | exact h (by simpa [c] using hzero 4) | exact h (by simpa [c] using hzero 5)

private noncomputable def g : G :=
  (IsCyclotomicExtension.autEquivPow E irr7).symm (ZMod.unitOfCoprime 3 (by decide))

private lemma g_zeta : g ζ = ζ ^ 3 := by
  have h : (IsCyclotomicExtension.autEquivPow E irr7) g = ZMod.unitOfCoprime 3 (by decide) :=
    (IsCyclotomicExtension.autEquivPow E irr7).apply_symm_apply _
  have hspec := (IsCyclotomicExtension.zeta_spec 7 ℚ E).autToPow_spec ℚ g
  have heq : ((IsCyclotomicExtension.zeta_spec 7 ℚ E).autToPow ℚ g : ZMod 7) = 3 := by
    change (((IsCyclotomicExtension.autEquivPow E irr7 g : (ZMod 7)ˣ) : ZMod 7)) = 3
    rw [h]; rfl
  have hval : ((IsCyclotomicExtension.zeta_spec 7 ℚ E).autToPow ℚ g : ZMod 7).val = 3 := by
    rw [heq]; decide
  change g (IsCyclotomicExtension.zeta 7 ℚ E) = _
  rw [← hspec, hval]; rfl

private lemma g_pow_six : g ^ 6 = 1 := by
  apply (IsCyclotomicExtension.autEquivPow E irr7).injective
  rw [map_pow, map_one, g, MulEquiv.apply_symm_apply]; decide

private lemma g_pow_ne_one {k : ℕ} (hk0 : 0 < k) (hk6 : k < 6) : g ^ k ≠ 1 := by
  intro h
  have h2 := congrArg (IsCyclotomicExtension.autEquivPow E irr7) h
  rw [map_pow, map_one, g, MulEquiv.apply_symm_apply] at h2
  interval_cases k <;> revert h2 <;> decide

private noncomputable def gEquiv : Fin 6 ≃ G :=
  Equiv.ofBijective (fun k : Fin 6 => g ^ k.1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => by
      rcases lt_trichotomy a.1 b.1 with h | h | h
      · exfalso; refine g_pow_ne_one (Nat.sub_pos_of_lt h) (by omega) ?_
        have h1 : g ^ (b.1 - a.1) * g ^ a.1 = g ^ a.1 := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt h)]; exact hab.symm
        exact mul_right_cancel (h1.trans (one_mul _).symm)
      · exact Fin.ext h
      · exfalso; refine g_pow_ne_one (Nat.sub_pos_of_lt h) (by omega) ?_
        have h1 : g ^ (a.1 - b.1) * g ^ b.1 = g ^ b.1 := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt h)]; exact hab
        exact mul_right_cancel (h1.trans (one_mul _).symm),
      by
        rw [Fintype.card_fin]
        have hcard : Nat.card (E ≃ₐ[ℚ] E) = Module.finrank ℚ E := IsGalois.card_aut_eq_finrank ℚ E
        rw [Nat.card_eq_fintype_card, E_finrank] at hcard
        exact hcard.symm⟩)

private lemma g_mem_sq_or_cube {σ : G} (hσ : σ ≠ 1) :
    (g ^ 2) ∈ Subgroup.zpowers σ ∨ (g ^ 3) ∈ Subgroup.zpowers σ := by
  obtain ⟨k, rfl⟩ := gEquiv.surjective σ
  change (g ^ 2) ∈ Subgroup.zpowers (g ^ k.1) ∨ (g ^ 3) ∈ Subgroup.zpowers (g ^ k.1)
  fin_cases k
  · exact absurd rfl hσ
  · exact Or.inl ⟨2, by simp⟩
  · exact Or.inl ⟨1, by simp⟩
  · exact Or.inr ⟨1, by simp⟩
  · exact Or.inl ⟨2, by
      change (g ^ 4) ^ (2 : ℤ) = g ^ 2
      rw [zpow_ofNat, ← pow_mul, show 4 * 2 = 6 + 2 by decide, pow_add, g_pow_six, one_mul]⟩
  · exact Or.inl ⟨4, by
      change (g ^ 5) ^ (4 : ℤ) = g ^ 2
      rw [zpow_ofNat, ← pow_mul, show 5 * 4 = 6 * 3 + 2 by decide, pow_add, pow_mul,
        g_pow_six, one_pow, one_mul]⟩

private noncomputable def tensorGaloisEquiv (A : Type) [CommRing A] [Algebra ℚ A]
    [Algebra E A] [IsScalarTower ℚ E A] : (E ⊗[ℚ] A) ≃ₐ[ℚ] (G → A) := by
  classical
  let b := (Module.finBasis ℚ E).reindex (finCongr E_finrank)
  let M : Matrix (Fin 6) (Fin 6) E := Matrix.of fun i j => (gEquiv i) (b j)
  have hMdet : M.det ≠ 0 := by
    intro hdet
    obtain ⟨y, hy0, hym⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    apply hy0; ext i
    have hfun : (∑ k : Fin 6, y k • (gEquiv k).toLinearMap) = 0 := by
      ext e; have he : e = ∑ j, b.repr e j • b j := (b.sum_repr e).symm
      rw [LinearMap.sum_apply, LinearMap.zero_apply]; conv_lhs => rw [he]
      simp only [LinearMap.smul_apply, AlgEquiv.toLinearMap_apply, map_sum, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun hym j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, M, Matrix.of_apply] at hj
      have hcomm : (∑ k : Fin 6, y k * (gEquiv k) (b.repr e j • b j)) =
          algebraMap ℚ E (b.repr e j) * ∑ k : Fin 6, y k * (gEquiv k) (b j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        have hsmul : (gEquiv k) ((b.repr e j) • b j) = (b.repr e j) • (gEquiv k) (b j) :=
          (gEquiv k).toLinearMap.map_smul _ _
        rw [hsmul, q_smul_eq, eq_ratCast]; ring
      rw [hcomm, hj, mul_zero]
    have hli := (linearIndependent_algHom_toLinearMap ℚ E E).comp
      (fun k : Fin 6 => (gEquiv k).toAlgHom) (AlgEquiv.coe_toAlgHom_injective.comp gEquiv.injective)
    exact Fintype.linearIndependent_iff.mp hli y hfun i
  let MA : Matrix (Fin 6) (Fin 6) A := (algebraMap E A).mapMatrix M
  have hMA : IsUnit MA.det := by
    rw [← RingHom.map_det]; exact (isUnit_iff_ne_zero.mpr hMdet).map (algebraMap E A)
  let NA : Matrix (Fin 6) (Fin 6) A := MA⁻¹
  have hMN : MA * NA = 1 := Matrix.mul_nonsing_inv MA hMA
  have hNM : NA * MA = 1 := Matrix.nonsing_inv_mul MA hMA
  let φ : (E ⊗[ℚ] A) →ₐ[ℚ] (G → A) :=
    Algebra.TensorProduct.lift
      (AlgHom.pi fun σ : G => (IsScalarTower.toAlgHom ℚ E A).comp σ.toAlgHom)
      (AlgHom.pi fun _ : G => AlgHom.id ℚ A) fun _ _ => Commute.all _ _
  let ψ : (G → A) → (E ⊗[ℚ] A) := fun f =>
    ∑ j : Fin 6, b j ⊗ₜ[ℚ] (∑ k : Fin 6, f (gEquiv k) * NA j k)
  refine AlgEquiv.ofBijective φ ⟨fun x y hxy => ?_, fun f => ⟨ψ f, ?_⟩⟩
  · suffices ∀ z : E ⊗[ℚ] A, ψ (φ z) = z by rw [← this x, ← this y, hxy]
    intro z; induction z using TensorProduct.induction_on with
    | zero => simp [ψ, map_zero, TensorProduct.tmul_zero]
    | add x1 x2 hx1 hx2 =>
      simp only [map_add, ψ, Pi.add_apply, add_mul, Finset.sum_add_distrib, TensorProduct.tmul_add]
        at hx1 hx2 ⊢; rw [hx1, hx2]
    | tmul e a =>
      have he : e = ∑ i, b.repr e i • b i := (b.sum_repr e).symm
      conv_rhs => rw [he]
      simp only [TensorProduct.sum_tmul]
      dsimp only [ψ]
      have hcoef : ∀ j : Fin 6, (∑ k : Fin 6, φ (e ⊗ₜ[ℚ] a) (gEquiv k) * NA j k) =
          algebraMap ℚ A (b.repr e j) * a := fun j => by
        have hφ : ∀ k, φ (e ⊗ₜ[ℚ] a) (gEquiv k) =
            ∑ i : Fin 6, algebraMap ℚ A (b.repr e i) * MA k i * a := fun k => by
          change algebraMap E A ((gEquiv k) e) * a = _; conv_lhs => rw [he]
          rw [map_sum, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          change algebraMap E A ((gEquiv k) ((b.repr e i) • b i)) * a =
            algebraMap ℚ A (b.repr e i) * algebraMap E A ((gEquiv k) (b i)) * a
          have hsmul : (gEquiv k) ((b.repr e i) • b i) = (b.repr e i) • (gEquiv k) (b i) :=
            (gEquiv k).toLinearMap.map_smul (b.repr e i) (b i)
          rw [hsmul, q_smul_eq, ← eq_ratCast (algebraMap ℚ E), map_mul,
            ← IsScalarTower.algebraMap_apply ℚ E A]
        simp_rw [hφ, Finset.sum_mul]; rw [Finset.sum_comm]
        have hsum_i : ∀ i : Fin 6, (∑ k : Fin 6, algebraMap ℚ A (b.repr e i) * MA k i * a * NA j k) =
            algebraMap ℚ A (b.repr e i) * a * (NA * MA) j i := fun i => by
          rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hsum_i, hNM, Matrix.one_apply, mul_ite, mul_one, mul_zero]; simp
      simp_rw [hcoef]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Algebra.smul_def]; exact (TensorProduct.smul_tmul (b.repr e j) (b j) a).symm
  · ext σ; obtain ⟨k, rfl⟩ := gEquiv.surjective σ; simp only [ψ, map_sum]
    have hterm : ∀ j : Fin 6, φ (b j ⊗ₜ[ℚ] ∑ l : Fin 6, f (gEquiv l) * NA j l) (gEquiv k) =
        MA k j * ∑ l : Fin 6, f (gEquiv l) * NA j l := fun j => rfl
    simp_rw [Finset.sum_apply, hterm, Finset.mul_sum]; rw [Finset.sum_comm]
    have hsum_l : ∀ l : Fin 6, (∑ j : Fin 6, MA k j * (f (gEquiv l) * NA j l)) =
        f (gEquiv l) * (MA * NA) k l := fun l => by
      rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp only [hsum_l, hMN, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]

private lemma tensorGaloisEquiv_gal (A : Type) [CommRing A] [Algebra ℚ A]
    [Algebra E A] [IsScalarTower ℚ E A] (τ : G) (x : E ⊗[ℚ] A) (σ : G) :
    tensorGaloisEquiv A (Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id ℚ A) x) σ =
      tensorGaloisEquiv A x (σ * τ) := by
  induction x using TensorProduct.induction_on with
  | zero => simp | add x y hx hy => simp [hx, hy] | tmul e a => rfl

private lemma tensorGaloisEquiv_natural {A B : Type} [CommRing A] [Algebra ℚ A]
    [Algebra E A] [IsScalarTower ℚ E A] [CommRing B] [Algebra ℚ B]
    [Algebra E B] [IsScalarTower ℚ E B] (f : A →ₐ[E] B) (x : E ⊗[ℚ] A) (σ : G) :
    tensorGaloisEquiv B (Algebra.TensorProduct.map (AlgHom.id ℚ E) (f.restrictScalars ℚ) x) σ =
      f (tensorGaloisEquiv A x σ) := by
  induction x using TensorProduct.induction_on with
  | zero => simp | add x y hx hy => simp [hx, hy]
  | tmul e a =>
    change algebraMap E B (σ e) * f a = f (algebraMap E A (σ e) * a); rw [map_mul, f.commutes]

private noncomputable def galAct (τ : G) (A : Type) [CommRing A] [Algebra ℚ A] :
    (E ⊗[ℚ] A)ˣ →* (E ⊗[ℚ] A)ˣ :=
  Units.map (Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id ℚ A)).toMonoidHom

private noncomputable def S_pts (A : Type) [CommRing A] [Algebra ℚ A] : Subgroup (E ⊗[ℚ] A)ˣ where
  carrier := { x | x * galAct (g ^ 2) A x * galAct (g ^ 4) A x = 1 ∧
      x * galAct (g ^ 3) A x = 1 }
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_mul] at hx hy ⊢
    exact ⟨by calc x * y * (galAct (g ^ 2) A x * galAct (g ^ 2) A y) *
            (galAct (g ^ 4) A x * galAct (g ^ 4) A y)
          = (x * galAct (g ^ 2) A x * galAct (g ^ 4) A x) *
            (y * galAct (g ^ 2) A y * galAct (g ^ 4) A y) := by ac_rfl
        _ = 1 := by rw [hx.1, hy.1, mul_one],
      by calc x * y * (galAct (g ^ 3) A x * galAct (g ^ 3) A y)
          = (x * galAct (g ^ 3) A x) * (y * galAct (g ^ 3) A y) := by ac_rfl
        _ = 1 := by rw [hx.2, hy.2, mul_one]⟩
  one_mem' := by simp
  inv_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, map_inv] at hx ⊢
    refine ⟨?_, ?_⟩
    · rw [show x⁻¹ * (galAct (g ^ 2) A x)⁻¹ * (galAct (g ^ 4) A x)⁻¹ =
        (x * galAct (g ^ 2) A x * galAct (g ^ 4) A x)⁻¹ by rw [mul_inv_rev, mul_inv_rev]; ac_rfl,
        hx.1, inv_one]
    · rw [show x⁻¹ * (galAct (g ^ 3) A x)⁻¹ =
        (x * galAct (g ^ 3) A x)⁻¹ by rw [mul_inv_rev]; ac_rfl, hx.2, inv_one]

private lemma S_natural {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (x : (E ⊗[ℚ] A)ˣ) (hx : x ∈ S_pts A) :
    Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ E) f).toMonoidHom x ∈ S_pts B := by
  let F := Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ E) f).toMonoidHom
  have hcomm : ∀ τ : G, F (galAct τ A x) = galAct τ B (F x) := fun τ => by
    apply Units.ext
    change (Algebra.TensorProduct.map (AlgHom.id ℚ E) f)
        ((Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id ℚ A)) x.1) =
      (Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id ℚ B))
        ((Algebra.TensorProduct.map (AlgHom.id ℚ E) f) x.1)
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply,
      ← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp]
    simp
  exact ⟨by
    change F x * galAct (g ^ 2) B (F x) * galAct (g ^ 4) B (F x) = 1
    rw [← hcomm, ← hcomm, ← map_mul, ← map_mul, hx.1, map_one],
    by
    change F x * galAct (g ^ 3) B (F x) = 1
    rw [← hcomm, ← map_mul, hx.2, map_one]⟩

private noncomputable def splitVec {A : Type} [CommRing A] (a b : Aˣ) : G → Aˣ := fun σ =>
  match (gEquiv.symm σ).1 with
  | 0 => a | 1 => b | 2 => a⁻¹ * b | 3 => a⁻¹ | 4 => b⁻¹ | _ => a * b⁻¹

private lemma splitVec_g {A : Type} [CommRing A] (a b : Aˣ) (k : Fin 6) :
    splitVec a b (g ^ k.1) = match k.1 with
      | 0 => a | 1 => b | 2 => a⁻¹ * b | 3 => a⁻¹ | 4 => b⁻¹ | _ => a * b⁻¹ := by
  have hk : gEquiv.symm (g ^ k.1) = k := gEquiv.symm_apply_apply k
  simp [splitVec, hk]

private noncomputable def splitEquiv (A : Type) [CommRing A] [Algebra ℚ A]
    [Algebra E A] [IsScalarTower ℚ E A] : S_pts A ≃* (Fin 2 → Aˣ) := by
  let isoU : (E ⊗[ℚ] A)ˣ ≃* (G → Aˣ) :=
    (Units.mapEquiv (tensorGaloisEquiv A).toMulEquiv).trans MulEquiv.piUnits
  have hisoU : ∀ (τ : G) (x : (E ⊗[ℚ] A)ˣ) (σ : G), isoU (galAct τ A x) σ = isoU x (σ * τ) :=
    fun τ x σ => Units.ext (tensorGaloisEquiv_gal A τ x.1 σ)
  have hmod : ∀ n : ℕ, g ^ n = g ^ (n % 6) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, g_pow_six, one_pow, one_mul]
  have hmem : ∀ a b : Aˣ, isoU.symm (splitVec a b) ∈ S_pts A := fun a b => by
    constructor <;> apply isoU.injective <;> funext σ
    · obtain ⟨k, rfl⟩ := gEquiv.surjective σ
      simp only [map_mul, map_one, MulEquiv.apply_symm_apply, hisoU, Pi.mul_apply, Pi.one_apply]
      change splitVec a b (g ^ k.1) * splitVec a b (g ^ k.1 * g ^ 2) *
        splitVec a b (g ^ k.1 * g ^ 4) = 1
      rw [← pow_add, ← pow_add, hmod (k.1 + 2), hmod (k.1 + 4)]
      fin_cases k
      · dsimp only; rw [splitVec_g a b ⟨0, by decide⟩, splitVec_g a b ⟨2, by decide⟩,
          splitVec_g a b ⟨4, by decide⟩]; group
      · dsimp only; rw [splitVec_g a b ⟨1, by decide⟩, splitVec_g a b ⟨3, by decide⟩,
          splitVec_g a b ⟨5, by decide⟩]; group
      · dsimp only; rw [splitVec_g a b ⟨2, by decide⟩, splitVec_g a b ⟨4, by decide⟩,
          splitVec_g a b ⟨0, by decide⟩]; group
      · dsimp only; rw [splitVec_g a b ⟨3, by decide⟩, splitVec_g a b ⟨5, by decide⟩,
          splitVec_g a b ⟨1, by decide⟩]; group
      · dsimp only; rw [splitVec_g a b ⟨4, by decide⟩, splitVec_g a b ⟨0, by decide⟩,
          splitVec_g a b ⟨2, by decide⟩]; group
      · dsimp only; rw [splitVec_g a b ⟨5, by decide⟩, splitVec_g a b ⟨1, by decide⟩,
          splitVec_g a b ⟨3, by decide⟩]; group
    · obtain ⟨k, rfl⟩ := gEquiv.surjective σ
      simp only [map_mul, map_one, MulEquiv.apply_symm_apply, hisoU, Pi.mul_apply, Pi.one_apply]
      change splitVec a b (g ^ k.1) * splitVec a b (g ^ k.1 * g ^ 3) = 1
      rw [← pow_add, hmod (k.1 + 3)]
      fin_cases k
      · dsimp only; rw [splitVec_g a b ⟨0, by decide⟩, splitVec_g a b ⟨3, by decide⟩]; simp
      · dsimp only; rw [splitVec_g a b ⟨1, by decide⟩, splitVec_g a b ⟨4, by decide⟩]; simp
      · dsimp only; rw [splitVec_g a b ⟨2, by decide⟩, splitVec_g a b ⟨5, by decide⟩]
        simp [mul_comm, mul_left_comm]
      · dsimp only; rw [splitVec_g a b ⟨3, by decide⟩, splitVec_g a b ⟨0, by decide⟩]; simp
      · dsimp only; rw [splitVec_g a b ⟨4, by decide⟩, splitVec_g a b ⟨1, by decide⟩]; simp
      · dsimp only; rw [splitVec_g a b ⟨5, by decide⟩, splitVec_g a b ⟨2, by decide⟩]
        simp [mul_comm, mul_left_comm]
  exact
    { toFun := fun x => ![isoU x.1 1, isoU x.1 g]
      invFun := fun f => ⟨isoU.symm (splitVec (f 0) (f 1)), hmem (f 0) (f 1)⟩
      map_mul' := fun x y => by funext i; fin_cases i <;> simp [map_mul]
      left_inv := fun x => by
        ext1; apply isoU.injective; funext σ; obtain ⟨k, rfl⟩ := gEquiv.surjective σ
        have h1 := congrArg (fun z => isoU z 1) x.2.1
        have h3 := congrArg (fun z => isoU z 1) x.2.2
        have h4 := congrArg (fun z => isoU z g) x.2.2
        have h5 := congrArg (fun z => isoU z (g ^ 2)) x.2.2
        simp only [map_mul, map_one, hisoU, Pi.mul_apply, Pi.one_apply, one_mul] at h1 h3 h4 h5
        rw [show g * g ^ 3 = g ^ 4 by group] at h4
        rw [show g ^ 2 * g ^ 3 = g ^ 5 by group] at h5
        simp only [MulEquiv.apply_symm_apply]
        have hu3 : isoU x.1 (g ^ 3) = (isoU x.1 1)⁻¹ := eq_inv_of_mul_eq_one_right h3
        have hu4 : isoU x.1 (g ^ 4) = (isoU x.1 g)⁻¹ := eq_inv_of_mul_eq_one_right h4
        have hu2 : isoU x.1 (g ^ 2) = (isoU x.1 1)⁻¹ * isoU x.1 g := by
          rw [hu4] at h1
          calc isoU x.1 (g ^ 2)
              = (isoU x.1 1)⁻¹ * (isoU x.1 1 * isoU x.1 (g ^ 2) * (isoU x.1 g)⁻¹) * isoU x.1 g := by
                group
            _ = (isoU x.1 1)⁻¹ * isoU x.1 g := by rw [h1]; group
        have hu5 : isoU x.1 (g ^ 5) = isoU x.1 1 * (isoU x.1 g)⁻¹ := by
          rw [hu2] at h5
          calc isoU x.1 (g ^ 5) = ((isoU x.1 1)⁻¹ * isoU x.1 g)⁻¹ := eq_inv_of_mul_eq_one_right h5
            _ = isoU x.1 1 * (isoU x.1 g)⁻¹ := by rw [mul_inv_rev, inv_inv]; ac_rfl
        change splitVec (isoU x.1 1) (isoU x.1 g) (g ^ k.1) = isoU x.1 (g ^ k.1)
        fin_cases k
        · rw [splitVec_g _ _ ⟨0, by decide⟩]; simp
        · rw [splitVec_g _ _ ⟨1, by decide⟩]; simp
        · rw [splitVec_g _ _ ⟨2, by decide⟩]; exact hu2.symm
        · rw [splitVec_g _ _ ⟨3, by decide⟩]; exact hu3.symm
        · rw [splitVec_g _ _ ⟨4, by decide⟩]; exact hu4.symm
        · rw [splitVec_g _ _ ⟨5, by decide⟩]; exact hu5.symm
      right_inv := fun f => by
        funext i; fin_cases i
        · simp only [MulEquiv.apply_symm_apply]
          simpa using splitVec_g (f 0) (f 1) ⟨0, by decide⟩
        · simp only [MulEquiv.apply_symm_apply]
          simpa using splitVec_g (f 0) (f 1) ⟨1, by decide⟩ }

private noncomputable def S : Subtorus ℚ E where
  pts := S_pts
  natural := S_natural
  isSplit := ⟨2, E, inferInstance, inferInstance, inferInstance, @splitEquiv, by
    intro A B _ _ _ hT1 _ _ _ hT2 f x
    have : IsScalarTower ℚ E A := hT1
    have : IsScalarTower ℚ E B := hT2
    funext i; fin_cases i
    · exact Units.ext (tensorGaloisEquiv_natural f x.1 1)
    · exact Units.ext (tensorGaloisEquiv_natural f x.1 g)⟩

private abbrev B := AddMonoidAlgebra E ℤ

private noncomputable def dmax (p : B) (hp : p ≠ 0) : ℤ :=
  p.coeff.support.max' (Finsupp.support_nonempty_iff.mpr (by simpa [AddMonoidAlgebra.coeff_eq_zero]))

private noncomputable def dmin (p : B) (hp : p ≠ 0) : ℤ :=
  p.coeff.support.min' (Finsupp.support_nonempty_iff.mpr (by simpa [AddMonoidAlgebra.coeff_eq_zero]))

private lemma dmax_mul {p q : B} (hp : p ≠ 0) (hq : q ≠ 0) :
    dmax (p * q) (mul_ne_zero hp hq) = dmax p hp + dmax q hq := by
  refine le_antisymm ?_ ?_
  · refine Finset.max'_le _ _ _ fun k hk => ?_
    by_contra hgt; push Not at hgt
    refine Finsupp.mem_support_iff.mp hk ?_
    rw [AddMonoidAlgebra.coeff_mul]; unfold Finsupp.sum
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    dsimp only; split_ifs with hxy
    · exfalso
      have hxle : x ≤ dmax p hp := Finset.le_max' _ _ hx
      have hyle : y ≤ dmax q hq := Finset.le_max' _ _ hy
      omega
    · rfl
  · refine Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr ?_)
    rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_eq_single (dmax p hp) (fun x hx hxne => by
        unfold Finsupp.sum; refine Finset.sum_eq_zero fun y hy => ?_
        dsimp only; split_ifs with heq
        · exfalso
          have hxle : x ≤ dmax p hp := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hx)
          have hyle : y ≤ dmax q hq := Finset.le_max' _ _ hy
          omega
        · rfl) (by simp)]
    rw [Finsupp.sum_eq_single (dmax q hq) (fun y hy hyne => by
        split_ifs with heq
        · exfalso; omega
        · rfl) (by simp)]
    rw [if_pos rfl]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem _ _))
      (Finsupp.mem_support_iff.mp (Finset.max'_mem _ _))

private lemma dmin_mul {p q : B} (hp : p ≠ 0) (hq : q ≠ 0) :
    dmin (p * q) (mul_ne_zero hp hq) = dmin p hp + dmin q hq := by
  refine le_antisymm ?_ ?_
  · refine Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr ?_)
    rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_eq_single (dmin p hp) (fun x hx hxne => by
        unfold Finsupp.sum; refine Finset.sum_eq_zero fun y hy => ?_
        dsimp only; split_ifs with heq
        · exfalso
          have hxge : dmin p hp ≤ x := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hx)
          have hyge : dmin q hq ≤ y := Finset.min'_le _ _ hy
          omega
        · rfl) (by simp)]
    rw [Finsupp.sum_eq_single (dmin q hq) (fun y hy hyne => by
        split_ifs with heq
        · exfalso; omega
        · rfl) (by simp)]
    rw [if_pos rfl]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ _))
      (Finsupp.mem_support_iff.mp (Finset.min'_mem _ _))
  · refine Finset.le_min' _ _ _ fun k hk => ?_
    by_contra hlt; push Not at hlt
    refine Finsupp.mem_support_iff.mp hk ?_
    rw [AddMonoidAlgebra.coeff_mul]; unfold Finsupp.sum
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    dsimp only; split_ifs with hxy
    · exfalso; have := Finset.min'_le _ _ hx; have := Finset.min'_le _ _ hy
      change dmin p hp ≤ x at *; change dmin q hq ≤ y at *; omega
    · rfl

private lemma support_one_B : (1 : B).coeff.support = {0} := by
  ext n; rw [Finset.mem_singleton, Finsupp.mem_support_iff, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : n = 0
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma dmax_one : dmax (1 : B) one_ne_zero = 0 := by
  unfold dmax; simp_rw [support_one_B]; exact Finset.max'_singleton 0

private lemma dmin_one : dmin (1 : B) one_ne_zero = 0 := by
  unfold dmin; simp_rw [support_one_B]; exact Finset.min'_singleton 0

private lemma unit_eq_single_zero_of_dmax_zero (u : Bˣ) (hd : dmax (u : B) u.ne_zero = 0) :
    (u : B) = AddMonoidAlgebra.single 0 ((u : B).coeff 0) := by
  have h1 : dmax (u : B) u.ne_zero + dmax ((u⁻¹ : Bˣ) : B) u⁻¹.ne_zero = 0 := by
    rw [← dmax_mul]; simpa [u.mul_inv] using dmax_one
  have h2 : dmin (u : B) u.ne_zero + dmin ((u⁻¹ : Bˣ) : B) u⁻¹.ne_zero = 0 := by
    rw [← dmin_mul]; simpa [u.mul_inv] using dmin_one
  have h3 : dmin (u : B) u.ne_zero ≤ dmax (u : B) u.ne_zero :=
    Finset.min'_le _ _ (Finset.max'_mem _ _)
  have h4 : dmin ((u⁻¹ : Bˣ) : B) u⁻¹.ne_zero ≤ dmax ((u⁻¹ : Bˣ) : B) u⁻¹.ne_zero :=
    Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hmin0 : dmin (u : B) u.ne_zero = 0 := by omega
  apply AddMonoidAlgebra.coeff_injective; ext n
  rw [AddMonoidAlgebra.coeff_single]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [Finsupp.single_eq_of_ne hn]
    by_contra hc
    have hle := Finset.le_max' _ n (Finsupp.mem_support_iff.mpr hc)
    have hge := Finset.min'_le _ n (Finsupp.mem_support_iff.mpr hc)
    change n ≤ dmax (u : B) u.ne_zero at hle
    change dmin (u : B) u.ne_zero ≤ n at hge
    omega

private lemma S_anisotropic : IsAnisotropic S := by
  intro χ hnat
  have : IsScalarTower ℚ E B := IsScalarTower.of_algebraMap_eq fun q => rfl
  let X : Bˣ := ⟨AddMonoidAlgebra.single 1 1, AddMonoidAlgebra.single (-1) 1,
    by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, ← AddMonoidAlgebra.one_def],
    by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one, ← AddMonoidAlgebra.one_def]⟩
  let gB : B →ₐ[ℚ] B := AddMonoidAlgebra.mapAlgHom ℤ g.toAlgHom
  have hgB_coeff : ∀ (p : B) (n : ℤ), (gB p).coeff n = g (p.coeff n) := fun p n =>
    AddMonoidAlgebra.coeff_mapAlgHom g.toAlgHom p n
  have hgB_X : Units.map gB.toMonoidHom X = X := by
    apply Units.ext; change gB (AddMonoidAlgebra.single 1 1) = AddMonoidAlgebra.single 1 1
    rw [AddMonoidAlgebra.mapAlgHom_single, map_one]
  have hg_act : ∀ f : Fin 2 → Bˣ,
      (⟨Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ E) gB).toMonoidHom
          ((splitEquiv B).symm f).1, S.natural gB _ ((splitEquiv B).symm f).2⟩ : S.pts B) =
        (splitEquiv B).symm ![Units.map gB.toMonoidHom (f 0 * (f 1)⁻¹),
          Units.map gB.toMonoidHom (f 0)] := fun f => by
    apply (splitEquiv B).injective; simp only [MulEquiv.apply_symm_apply]
    have hmap : ∀ (x : E ⊗[ℚ] B) (σ : G),
        tensorGaloisEquiv B ((Algebra.TensorProduct.map (AlgHom.id ℚ E) gB) x) σ =
          gB (tensorGaloisEquiv B x (g⁻¹ * σ)) := fun x σ => by
      induction x using TensorProduct.induction_on with
      | zero => simp | add a b ha hb => simp [map_add, ha, hb]
      | tmul e b =>
        change algebraMap E B (σ e) * gB b = gB (algebraMap E B ((g⁻¹ * σ) e) * b)
        rw [map_mul]; congr 1
        change AddMonoidAlgebra.single (0 : ℤ) (σ e) =
          gB (AddMonoidAlgebra.single (0 : ℤ) (g⁻¹ (σ e)))
        rw [AddMonoidAlgebra.mapAlgHom_single]; simp
    funext i; fin_cases i
    · apply Units.ext
      change tensorGaloisEquiv B ((Algebra.TensorProduct.map (AlgHom.id ℚ E) gB)
        ((splitEquiv B).symm f).1.1) 1 = gB ((f 0 : B) * (((f 1)⁻¹ : Bˣ) : B))
      rw [hmap, show g⁻¹ * (1 : G) = g ^ 5 by
        rw [mul_one, inv_eq_iff_mul_eq_one, ← pow_succ', g_pow_six]]
      have hv5 : tensorGaloisEquiv B ((splitEquiv B).symm f).1 (g ^ 5) =
          ((splitVec (f 0) (f 1) (g ^ 5) : Bˣ) : B) := by
        let isoU := (Units.mapEquiv (tensorGaloisEquiv B).toMulEquiv).trans MulEquiv.piUnits
        have heq : isoU ((splitEquiv B).symm f).1 = splitVec (f 0) (f 1) :=
          MulEquiv.apply_symm_apply isoU _
        exact congrArg (fun h : G → Bˣ => (h (g ^ 5) : B)) heq
      rw [hv5, splitVec_g (f 0) (f 1) ⟨5, by decide⟩]; rfl
    · apply Units.ext
      change tensorGaloisEquiv B ((Algebra.TensorProduct.map (AlgHom.id ℚ E) gB)
        ((splitEquiv B).symm f).1.1) g = gB (f 0 : B)
      rw [hmap, inv_mul_cancel]
      exact congrArg gB (congrArg Units.val (congrFun ((splitEquiv B).apply_symm_apply f) 0))
  have hdmax_gB : ∀ (p : B) (hp : p ≠ 0), dmax (gB p) (fun h => hp (by
      apply AddMonoidAlgebra.coeff_injective; ext n; apply g.injective
      rw [← hgB_coeff, h]; simp)) = dmax p hp := by
    intro p hp
    have hsupp : (gB p).coeff.support = p.coeff.support := by
      ext n; simp only [Finsupp.mem_support_iff, hgB_coeff]
      exact ⟨fun h hc => h (by simp [hc]), fun h hg => h (g.injective (by simpa using hg))⟩
    exact (Finset.max'_eq_iff _ _ (dmax p hp)).mpr
      ⟨hsupp ▸ Finset.max'_mem _ _, fun y hy => Finset.le_max' _ y (hsupp ▸ hy)⟩
  let u1 : Bˣ := χ B ((splitEquiv B).symm ![X, 1])
  let v1 : Bˣ := χ B ((splitEquiv B).symm ![1, X])
  have hgu : Units.map gB.toMonoidHom u1 = u1 * v1 := by
    have h1 := hnat gB ((splitEquiv B).symm ![X, 1])
    rw [hg_act] at h1
    have hf : ![Units.map gB.toMonoidHom (![X, 1] 0 * (![X, 1] 1)⁻¹),
        Units.map gB.toMonoidHom (![X, 1] 0)] = ![X, X] := by
      funext i; fin_cases i
      · simpa using hgB_X
      · simpa using hgB_X
    rw [hf] at h1
    have hmul : (splitEquiv B).symm ![X, X] =
        (splitEquiv B).symm ![X, 1] * (splitEquiv B).symm ![1, X] := by
      rw [← map_mul]; congr 1; funext i; fin_cases i <;> simp
    rw [hmul] at h1
    exact h1.symm.trans (map_mul (χ B) _ _)
  have hgv : Units.map gB.toMonoidHom v1 = u1⁻¹ := by
    have h1 := hnat gB ((splitEquiv B).symm ![1, X])
    rw [hg_act] at h1
    have hf : ![Units.map gB.toMonoidHom (![1, X] 0 * (![1, X] 1)⁻¹),
        Units.map gB.toMonoidHom (![1, X] 0)] = ![X⁻¹, 1] := by
      funext i; fin_cases i
      · simpa using congrArg Inv.inv hgB_X
      · simp
    rw [hf] at h1
    have hinv : (splitEquiv B).symm ![X⁻¹, 1] = ((splitEquiv B).symm ![X, 1])⁻¹ := by
      rw [← map_inv]; congr 1; funext i; fin_cases i <;> simp
    rw [hinv] at h1
    exact h1.symm.trans (map_inv (χ B) _)
  have hdmax_congr : ∀ {p q : B} (hp : p ≠ 0) (hq : q ≠ 0), p = q → dmax p hp = dmax q hq :=
    fun _ _ h => by subst h; rfl
  have hdeg : dmax (u1 : B) u1.ne_zero = 0 ∧ dmax (v1 : B) v1.ne_zero = 0 := by
    have h1 : dmax (u1 : B) u1.ne_zero = dmax (u1 : B) u1.ne_zero + dmax (v1 : B) v1.ne_zero := by
      calc dmax (u1 : B) u1.ne_zero
          = dmax (gB (u1 : B)) (Units.map gB.toMonoidHom u1).ne_zero := (hdmax_gB _ _).symm
        _ = dmax ((u1 * v1 : Bˣ) : B) (u1 * v1).ne_zero := hdmax_congr _ _ (congrArg Units.val hgu)
        _ = _ := dmax_mul u1.ne_zero v1.ne_zero
    have hi : dmax (u1 : B) u1.ne_zero + dmax ((u1⁻¹ : Bˣ) : B) u1⁻¹.ne_zero = 0 := by
      rw [← dmax_mul]; simpa [u1.mul_inv] using dmax_one
    have h2 : dmax (v1 : B) v1.ne_zero = dmax ((u1⁻¹ : Bˣ) : B) u1⁻¹.ne_zero := by
      calc dmax (v1 : B) v1.ne_zero
          = dmax (gB (v1 : B)) (Units.map gB.toMonoidHom v1).ne_zero := (hdmax_gB _ _).symm
        _ = _ := hdmax_congr _ _ (congrArg Units.val hgv)
    omega
  have huC := unit_eq_single_zero_of_dmax_zero u1 hdeg.1
  have hvC := unit_eq_single_zero_of_dmax_zero v1 hdeg.2
  let evalU : ∀ {A : Type} [CommRing A] [Algebra E A], Aˣ → B →ₐ[E] A := fun {A} _ _ u =>
    AddMonoidAlgebra.lift E A ℤ
      { toFun := fun n => (u ^ Multiplicative.toAdd n : Aˣ)
        map_one' := by simp
        map_mul' := fun a b => by simp [zpow_add] }
  have hevalU_X : ∀ {A : Type} [CommRing A] [Algebra E A] (u : Aˣ), evalU u (X : B) = (u : A) :=
    fun u => by dsimp only [evalU, X]; rw [AddMonoidAlgebra.lift_single]; simp
  have hevalU_single0 : ∀ {A : Type} [CommRing A] [Algebra E A] (u : Aˣ) (c : E),
      evalU u (AddMonoidAlgebra.single 0 c) = algebraMap E A c := fun u c => by
    dsimp only [evalU]; rw [AddMonoidAlgebra.lift_single]; simp [Algebra.algebraMap_eq_smul_one]
  have heval_split : ∀ {A : Type} [CommRing A] [Algebra ℚ A] [Algebra E A] [IsScalarTower ℚ E A]
      (u : Aˣ) (p : Fin 2 → Bˣ),
      (⟨Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ E)
          ((evalU u).restrictScalars ℚ)).toMonoidHom ((splitEquiv B).symm p).1,
        S.natural _ _ ((splitEquiv B).symm p).2⟩ : S.pts A) =
      (splitEquiv A).symm ![Units.map (evalU u).toMonoidHom (p 0),
        Units.map (evalU u).toMonoidHom (p 1)] := fun {A} _ _ _ _ u p => by
    apply (splitEquiv A).injective; rw [MulEquiv.apply_symm_apply]; funext i; fin_cases i
    · apply Units.ext; dsimp only
      change tensorGaloisEquiv A (Algebra.TensorProduct.map (AlgHom.id ℚ E)
        ((evalU u).restrictScalars ℚ) ((splitEquiv B).symm p).1.1) 1 = evalU u (p 0 : B)
      rw [tensorGaloisEquiv_natural (evalU u)]
      exact congrArg (evalU u) (congrArg Units.val (congrFun ((splitEquiv B).apply_symm_apply p) 0))
    · apply Units.ext; dsimp only
      change tensorGaloisEquiv A (Algebra.TensorProduct.map (AlgHom.id ℚ E)
        ((evalU u).restrictScalars ℚ) ((splitEquiv B).symm p).1.1) g = evalU u (p 1 : B)
      rw [tensorGaloisEquiv_natural (evalU u)]
      exact congrArg (evalU u) (congrArg Units.val (congrFun ((splitEquiv B).apply_symm_apply p) 1))
  have hconst_one : ∀ (p : Fin 2 → Bˣ) (w : Bˣ), w = χ B ((splitEquiv B).symm p) →
      (w : B) = AddMonoidAlgebra.single 0 ((w : B).coeff 0) →
      (∀ i : Fin 2, Units.map (evalU (1 : Bˣ)).toMonoidHom (p i) = 1) → w = 1 := fun p w hw hC hp1 => by
    have h := hnat ((evalU (1 : Bˣ)).restrictScalars ℚ) ((splitEquiv B).symm p)
    rw [heval_split, hp1 0, hp1 1,
      show (![(1 : Bˣ), 1] : Fin 2 → Bˣ) = 1 by funext i; fin_cases i <;> rfl, map_one] at h
    have h' : (1 : Bˣ) = Units.map ((evalU (1 : Bˣ)).restrictScalars ℚ).toMonoidHom w := by
      rw [hw]; exact (map_one (χ B)).symm.trans h
    have hv := congrArg Units.val h'.symm
    change evalU (1 : Bˣ) (w : B) = 1 at hv
    rw [hC, hevalU_single0] at hv
    exact Units.ext (hC.trans hv)
  have hu_one : u1 = 1 := hconst_one ![X, 1] u1 rfl huC fun i => by
    fin_cases i
    · exact Units.ext (hevalU_X (1 : Bˣ))
    · exact map_one _
  have hv_one : v1 = 1 := hconst_one ![1, X] v1 rfl hvC fun i => by
    fin_cases i
    · exact map_one _
    · exact Units.ext (hevalU_X (1 : Bˣ))
  have hE_triv : ∀ (A : Type) [CommRing A] [Algebra ℚ A] [Algebra E A] [IsScalarTower ℚ E A]
      (x : S.pts A), χ A x = 1 := by
    intro A _ _ _ _ x
    let a := splitEquiv A x 0; let b := splitEquiv A x 1
    have hsplit : x = (splitEquiv A).symm ![a, 1] * (splitEquiv A).symm ![1, b] := by
      apply (splitEquiv A).injective; rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      funext i; fin_cases i <;> simp [a, b]
    have ha1 : χ A ((splitEquiv A).symm ![a, 1]) = 1 := by
      have h := hnat ((evalU a).restrictScalars ℚ) ((splitEquiv B).symm ![X, 1])
      rw [heval_split, show χ B ((splitEquiv B).symm ![X, 1]) = 1 from hu_one, map_one] at h
      have hv : ![a, 1] = ![Units.map (evalU a).toMonoidHom (![X, 1] 0),
          Units.map (evalU a).toMonoidHom (![X, 1] 1)] := by
        funext i; fin_cases i
        · exact (Units.ext (hevalU_X a)).symm
        · exact (map_one _).symm
      rw [hv]; exact h
    have hb1 : χ A ((splitEquiv A).symm ![1, b]) = 1 := by
      have h := hnat ((evalU b).restrictScalars ℚ) ((splitEquiv B).symm ![1, X])
      rw [heval_split, show χ B ((splitEquiv B).symm ![1, X]) = 1 from hv_one, map_one] at h
      have hv : ![1, b] = ![Units.map (evalU b).toMonoidHom (![1, X] 0),
          Units.map (evalU b).toMonoidHom (![1, X] 1)] := by
        funext i; fin_cases i
        · exact (map_one _).symm
        · exact (Units.ext (hevalU_X b)).symm
      rw [hv]; exact h
    rw [hsplit]; exact (map_mul (χ A) _ _).trans (by rw [ha1, hb1, mul_one])
  intro A _ _ x
  let EA := E ⊗[ℚ] A
  have : IsScalarTower ℚ E EA := IsScalarTower.of_algebraMap_eq fun q => rfl
  let inc : A →ₐ[ℚ] EA := Algebra.TensorProduct.includeRight
  have hEA := hE_triv EA ⟨Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ E) inc).toMonoidHom x.1,
    S.natural inc x.1 x.2⟩
  rw [hnat inc x] at hEA
  have hinj : Function.Injective inc := by
    let tr : E →ₗ[ℚ] ℚ := ((6 : ℚ)⁻¹) • Algebra.trace ℚ E
    have htr1 : tr 1 = 1 := by
      show (6 : ℚ)⁻¹ * Algebra.trace ℚ E 1 = 1
      rw [show (1 : E) = algebraMap ℚ E 1 from (map_one _).symm, Algebra.trace_algebraMap, E_finrank]
      norm_num
    let ret : EA →ₗ[ℚ] A := (TensorProduct.lid ℚ A).toLinearMap.comp (tr.rTensor A)
    exact Function.LeftInverse.injective (g := ret) fun a => by
      change (TensorProduct.lid ℚ A) (tr 1 ⊗ₜ[ℚ] a) = a
      rw [htr1]; simp
  exact Units.ext (hinj (congrArg Units.val hEA))

private lemma aElt_ne_zero (k : ℕ) : (2 : E) + (g ^ k) ζ ≠ 0 := by
  intro h
  have h1 : ((g ^ k) ζ) ^ 7 = (-2 : E) ^ 7 := by rw [eq_neg_of_add_eq_zero_right h]
  rw [← map_pow, hζ.pow_eq_one, map_one] at h1; norm_num at h1

private noncomputable def aUnit (k : ℕ) : Eˣ := Units.mk0 ((2 : E) + (g ^ k) ζ) (aElt_ne_zero k)

private lemma g_aUnit (k : ℕ) : g (aUnit k : E) = aUnit (k + 1) := by
  simp [aUnit, map_add, pow_succ', map_ofNat]

private lemma aUnit_mod6 (k : ℕ) : aUnit (k + 6) = aUnit k := by
  ext; simp [aUnit, pow_add, g_pow_six]

private lemma aUnit_vals :
    (aUnit 0 : E) = 2 + ζ ∧ (aUnit 1 : E) = 2 + ζ ^ 3 ∧ (aUnit 2 : E) = 2 + ζ ^ 2 ∧
      (aUnit 3 : E) = 2 + ζ ^ 6 ∧ (aUnit 4 : E) = 2 + ζ ^ 4 ∧ (aUnit 5 : E) = 2 + ζ ^ 5 := by
  have h0 : (aUnit 0 : E) = 2 + ζ := by simp [aUnit]
  have h1 : (aUnit 1 : E) = 2 + ζ ^ 3 := by simp [aUnit, g_zeta]
  have h2 : (aUnit 2 : E) = 2 + ζ ^ 2 := by
    rw [← g_aUnit 1, h1]; simp [map_add, map_ofNat, map_pow, g_zeta, ← pow_mul, zeta_pow_mod]
  have h3 : (aUnit 3 : E) = 2 + ζ ^ 6 := by
    rw [← g_aUnit 2, h2]; simp [map_add, map_ofNat, map_pow, g_zeta, ← pow_mul]
  have h4 : (aUnit 4 : E) = 2 + ζ ^ 4 := by
    rw [← g_aUnit 3, h3]; simp [map_add, map_ofNat, map_pow, g_zeta, ← pow_mul, zeta_pow_mod]
  have h5 : (aUnit 5 : E) = 2 + ζ ^ 5 := by
    rw [← g_aUnit 4, h4]; simp [map_add, map_ofNat, map_pow, g_zeta, ← pow_mul, zeta_pow_mod]
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private lemma includeLeft_inj :
    Function.Injective (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[ℚ] ℚ) :=
  Function.LeftInverse.injective (g := Algebra.TensorProduct.rid ℚ ℚ E) fun x => by
    simp [Algebra.TensorProduct.includeLeftRingHom]

private lemma zeta_red :
    ζ ^ 7 = 1 ∧ ζ ^ 8 = ζ ∧ ζ ^ 9 = ζ ^ 2 ∧ ζ ^ 10 = ζ ^ 3 ∧ ζ ^ 11 = ζ ^ 4 ∧
      ζ ^ 12 = ζ ^ 5 ∧ ζ ^ 13 = ζ ^ 6 ∧ ζ ^ 14 = 1 ∧ ζ ^ 15 = ζ ∧ ζ ^ 16 = ζ ^ 2 ∧
      ζ ^ 17 = ζ ^ 3 ∧ ζ ^ 18 = ζ ^ 4 ∧ ζ ^ 19 = ζ ^ 5 ∧ ζ ^ 20 = ζ ^ 6 ∧ ζ ^ 21 = 1 ∧
      ζ ^ 22 = ζ ∧ ζ ^ 23 = ζ ^ 2 ∧ ζ ^ 24 = ζ ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [zeta_pow_mod]; try norm_num)

private lemma S_elliptic : IsElliptic S := by
  let t : Eˣ := aUnit 0 * aUnit 5 * (aUnit 2)⁻¹ * (aUnit 3)⁻¹
  have hga : ∀ m k, Units.map (g ^ m).toMonoidHom (aUnit k) = aUnit (k + m) := by
    intro m; induction m with
    | zero => intro k; ext; simp
    | succ m ih =>
      intro k; ext
      change (g ^ (m + 1)) (aUnit k : E) = aUnit (k + (m + 1))
      have hm : (g ^ m) (aUnit k : E) = aUnit (k + m) := congrArg Units.val (ih k)
      rw [pow_succ', AlgEquiv.mul_apply, hm, g_aUnit, add_assoc]
  have htS : toRes t ∈ S.pts ℚ := by
    have hgal : ∀ (k : ℕ) (y : Eˣ), galAct (g ^ k) ℚ (toRes y) =
        toRes (Units.map (g ^ k).toMonoidHom y) := fun k y => by
      ext; simp [galAct, toRes, Algebra.TensorProduct.includeLeftRingHom]
    have hto : ∀ y : Eˣ, toRes y = 1 ↔ y = 1 := fun y =>
      ⟨fun h => Units.ext (includeLeft_inj (congrArg Units.val h)),
       fun h => by rw [h]; simp [toRes]⟩
    have hto_mul : ∀ x y : Eˣ, toRes (F := ℚ) x * toRes (F := ℚ) y = toRes (F := ℚ) (x * y) :=
      fun x y => (map_mul (Units.map (Algebra.TensorProduct.includeLeftRingHom (R := ℚ) (A := E) (B := ℚ)).toMonoidHom) x y).symm
    constructor
    · rw [hgal, hgal, hto_mul, hto_mul, hto]
      simp only [t, map_mul, map_inv, hga]
      change aUnit 0 * aUnit 5 * (aUnit 2)⁻¹ * (aUnit 3)⁻¹ *
        (aUnit 2 * aUnit 7 * (aUnit 4)⁻¹ * (aUnit 5)⁻¹) *
        (aUnit 4 * aUnit 9 * (aUnit 6)⁻¹ * (aUnit 7)⁻¹) = 1
      rw [show aUnit 6 = aUnit 0 from aUnit_mod6 0, show aUnit 7 = aUnit 1 from aUnit_mod6 1,
        show aUnit 9 = aUnit 3 from aUnit_mod6 3]
      calc _ = (aUnit 0 * (aUnit 0)⁻¹) * (aUnit 1 * (aUnit 1)⁻¹) * (aUnit 2 * (aUnit 2)⁻¹) *
            (aUnit 3 * (aUnit 3)⁻¹) * (aUnit 4 * (aUnit 4)⁻¹) * (aUnit 5 * (aUnit 5)⁻¹) := by ac_rfl
        _ = 1 := by simp
    · rw [hgal, hto_mul, hto]
      simp only [t, map_mul, map_inv, hga]
      change aUnit 0 * aUnit 5 * (aUnit 2)⁻¹ * (aUnit 3)⁻¹ *
        (aUnit 3 * aUnit 8 * (aUnit 5)⁻¹ * (aUnit 6)⁻¹) = 1
      rw [show aUnit 6 = aUnit 0 from aUnit_mod6 0, show aUnit 8 = aUnit 2 from aUnit_mod6 2]
      calc _ = (aUnit 0 * (aUnit 0)⁻¹) * (aUnit 2 * (aUnit 2)⁻¹) *
            (aUnit 3 * (aUnit 3)⁻¹) * (aUnit 5 * (aUnit 5)⁻¹) := by ac_rfl
        _ = 1 := by simp
  have ht2 : t ^ 2 ≠ 1 := by
    intro h
    have hval := congrArg (fun z : Eˣ => (z : E)) h
    have heq : ((aUnit 0 : E) * aUnit 5) ^ 2 = ((aUnit 2 : E) * aUnit 3) ^ 2 := by
      simp only [t, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
        Units.val_one] at hval
      field_simp at hval; linear_combination hval
    rw [aUnit_vals.1, aUnit_vals.2.2.2.2.2, aUnit_vals.2.2.1, aUnit_vals.2.2.2.1] at heq
    have hdiff : ((2 + ζ) * (2 + ζ ^ 5)) ^ 2 - ((2 + ζ ^ 2) * (2 + ζ ^ 6)) ^ 2 =
        (-13 : E) * ζ ^ 2 + (13 : E) * ζ ^ 5 := by
      ring_nf; simp only [zeta_red]; ring
    rw [sub_eq_zero.mpr heq] at hdiff
    exact poly_ne_zero 0 0 (-13) 0 0 13 (Or.inr (Or.inr (Or.inl (by norm_num)))) (by
      simpa using hdiff.symm)
  have ht3 : t ^ 3 ≠ 1 := by
    intro h
    have hval := congrArg (fun z : Eˣ => (z : E)) h
    have heq : ((aUnit 0 : E) * aUnit 5) ^ 3 = ((aUnit 2 : E) * aUnit 3) ^ 3 := by
      simp only [t, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
        Units.val_one] at hval
      field_simp at hval; linear_combination hval
    rw [aUnit_vals.1, aUnit_vals.2.2.2.2.2, aUnit_vals.2.2.1, aUnit_vals.2.2.2.1] at heq
    have hdiff : ((2 + ζ) * (2 + ζ ^ 5)) ^ 3 - ((2 + ζ ^ 2) * (2 + ζ ^ 6)) ^ 3 =
        (-34 : E) + (-68 : E) * ζ + (-106 : E) * ζ ^ 2 + (-45 : E) * ζ ^ 3 +
          (-23 : E) * ζ ^ 4 + (38 : E) * ζ ^ 5 := by
      ring_nf; simp only [zeta_red]; rw [zeta_six]; ring
    rw [sub_eq_zero.mpr heq] at hdiff
    exact poly_ne_zero (-34) (-68) (-106) (-45) (-23) 38 (Or.inl (by norm_num)) (by
      simpa using hdiff.symm)
  have hadj : IntermediateField.adjoin ℚ {(t : E)} = ⊤ := by
    have hfix_bot : (IntermediateField.adjoin ℚ {(t : E)}).fixingSubgroup = ⊥ := by
      rw [eq_bot_iff]; intro σ hσ; by_contra hne
      have hinv : ∀ τ ∈ Subgroup.zpowers σ, τ (t : E) = (t : E) := fun τ hτ =>
        (Subgroup.zpowers_le.mpr hσ hτ) ⟨(t : E), IntermediateField.mem_adjoin_simple_self ℚ _⟩
      rcases g_mem_sq_or_cube hne with hg2 | hg3
      · have hf2 := hinv (g ^ 2) hg2
        have hf4 : (g ^ 4) (t : E) = (t : E) := by
          rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, AlgEquiv.mul_apply, hf2, hf2]
        have hprod : (t : E) * (g ^ 2) (t : E) * (g ^ 4) (t : E) = 1 := by
          have heq : (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[ℚ] ℚ)
              ((t : E) * (g ^ 2) (t : E) * (g ^ 4) (t : E)) = 1 := by
            simpa [galAct, toRes, Algebra.TensorProduct.includeLeftRingHom] using congrArg Units.val htS.1
          exact includeLeft_inj (heq.trans (map_one _).symm)
        rw [hf2, hf4, show (t : E) * t * t = t ^ 3 by ring] at hprod; exact ht3 (Units.ext hprod)
      · have hf3 := hinv (g ^ 3) hg3
        have hprod : (t : E) * (g ^ 3) (t : E) = 1 := by
          have heq : (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[ℚ] ℚ)
              ((t : E) * (g ^ 3) (t : E)) = 1 := by
            simpa [galAct, toRes, Algebra.TensorProduct.includeLeftRingHom] using congrArg Units.val htS.2
          exact includeLeft_inj (heq.trans (map_one _).symm)
        rw [hf3, ← pow_two] at hprod; exact ht2 (Units.ext hprod)
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin ℚ {(t : E)}), hfix_bot]
    exact eq_top_iff.mpr fun x _ => fun ⟨τ, hτ⟩ => by change τ x = x; rw [Subgroup.mem_bot.mp hτ]; rfl
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right; rw [eq_top_iff]
  obtain ⟨w0, hw0W, hw0⟩ : ∃ w0 ∈ W, w0 ≠ 0 := by
    by_contra h; push Not at h; exact hbot (eq_bot_iff.mpr fun x hx => h x hx)
  let LW : IntermediateField ℚ E :=
    { carrier := {x : E | ∀ w ∈ W, x * w ∈ W}
      add_mem' := fun ha hb w hw => by rw [add_mul]; exact W.add_mem (ha w hw) (hb w hw)
      zero_mem' := fun w _ => by rw [zero_mul]; exact W.zero_mem
      mul_mem' := fun ha hb w hw => by rw [mul_assoc]; exact ha _ (hb w hw)
      one_mem' := fun w hw => by rw [one_mul]; exact hw
      algebraMap_mem' := fun q w hw => by rw [← Algebra.smul_def]; exact W.smul_mem q hw
      inv_mem' := fun {x} hx => by
        by_cases hx0 : x = 0
        · subst hx0; intro w _; simp [W.zero_mem]
        · let f : W →ₗ[ℚ] W :=
            { toFun := fun w => ⟨x * w.1, hx w.1 w.2⟩
              map_add' := fun a b => Subtype.ext (mul_add x a.1 b.1)
              map_smul' := fun q a => Subtype.ext (by simp [Algebra.smul_def]; ring) }
          have hsurj : Function.Surjective f := LinearMap.surjective_of_injective fun a b hab =>
            Subtype.ext (mul_left_cancel₀ hx0 (congrArg Subtype.val hab))
          intro w hw; obtain ⟨u, hu⟩ := hsurj ⟨w, hw⟩
          have heq : x * u.1 = w := congrArg Subtype.val hu
          rw [← heq, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]; exact u.2 }
  have htle : IntermediateField.adjoin ℚ {(t : E)} ≤ LW :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact hW t htS)
  intro x _
  have hxt : x * w0⁻¹ ∈ IntermediateField.adjoin ℚ {(t : E)} := by rw [hadj]; trivial
  have hmem := (htle hxt) w0 hw0W
  rwa [mul_assoc, inv_mul_cancel₀ hw0, mul_one] at hmem

private lemma hx2_not_S : toRes (aUnit 0 * (aUnit 2)⁻¹) ∉ S.pts ℚ := by
  let x2 : Eˣ := aUnit 0 * (aUnit 2)⁻¹
  intro hS
  have heq : (x2 : E) * (g ^ 3) (x2 : E) = 1 := by
    have h1 : (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[ℚ] ℚ)
        ((x2 : E) * (g ^ 3) (x2 : E)) = 1 := by
      simpa [x2, galAct, toRes, Algebra.TensorProduct.includeLeftRingHom] using congrArg Units.val hS.2
    exact includeLeft_inj (h1.trans (map_one _).symm)
  have hga3 : (g ^ 3) (x2 : E) = (aUnit 3 : E) * (aUnit 5 : E)⁻¹ := by
    simp only [x2, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
    congr 1; · simp [pow_succ, g_aUnit]
    · congr 1; simp [pow_succ, g_aUnit]
  rw [hga3] at heq
  have hmul : (aUnit 0 : E) * (aUnit 3 : E) = (aUnit 2 : E) * (aUnit 5 : E) := by
    simp only [x2, Units.val_mul, Units.val_inv_eq_inv_val] at heq
    field_simp at heq; linear_combination heq
  rw [aUnit_vals.1, aUnit_vals.2.2.2.1, aUnit_vals.2.2.1, aUnit_vals.2.2.2.2.2] at hmul
  have hdiff : (2 + ζ) * (2 + ζ ^ 6) - (2 + ζ ^ 2) * (2 + ζ ^ 5) =
      (-2 : E) + (-4 : E) * ζ ^ 2 + (-2 : E) * ζ ^ 3 + (-2 : E) * ζ ^ 4 + (-4 : E) * ζ ^ 5 := by
    linear_combination (2 : E) * zeta_six
  rw [sub_eq_zero.mpr hmul] at hdiff
  exact poly_ne_zero (-2) 0 (-4) (-2) (-2) (-4) (Or.inl (by norm_num)) (by simpa using hdiff.symm)

private lemma g_pow_aUnit (m k : ℕ) : (g ^ m) (aUnit k : E) = (aUnit (k + m) : E) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, g_aUnit, add_assoc]

private lemma hx3_poly_id {R : Type} [CommRing R] (z : R) (hz7 : z ^ 7 = 1)
    (hz6 : z ^ 6 = -1 - z - z ^ 2 - z ^ 3 - z ^ 4 - z ^ 5) :
    (2 + z) * (2 + z ^ 2) * (2 + z ^ 4) - (2 + z ^ 3) * (2 + z ^ 6) * (2 + z ^ 5) =
      2 + 4 * z + 4 * z ^ 2 + 4 * z ^ 4 := by
  have hz8 : z ^ 8 = z := by rw [show (8 : ℕ) = 7 + 1 by decide, pow_add, hz7, one_mul, pow_one]
  have hz9 : z ^ 9 = z ^ 2 := by rw [show (9 : ℕ) = 7 + 2 by decide, pow_add, hz7, one_mul]
  have hz11 : z ^ 11 = z ^ 4 := by rw [show (11 : ℕ) = 7 + 4 by decide, pow_add, hz7, one_mul]
  have hz14 : z ^ 14 = 1 := by rw [show (14 : ℕ) = 7 + 7 by decide, pow_add, hz7, one_mul]
  ring_nf
  rw [hz7, hz8, hz9, hz11, hz14, hz6]
  ring

private lemma hx3_not_S : toRes (aUnit 0 * (aUnit 3)⁻¹) ∉ S.pts ℚ := by
  let x3 : Eˣ := aUnit 0 * (aUnit 3)⁻¹
  intro hS
  change toRes x3 ∈ S.pts ℚ at hS
  have heq : (x3 : E) * (g ^ 2) (x3 : E) * (g ^ 4) (x3 : E) = 1 := by
    have h1 : (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[ℚ] ℚ)
        ((x3 : E) * (g ^ 2) (x3 : E) * (g ^ 4) (x3 : E)) = 1 := by
      simpa [galAct, toRes, Algebra.TensorProduct.includeLeftRingHom] using congrArg Units.val hS.1
    exact includeLeft_inj (h1.trans (map_one _).symm)
  have ha7 : (aUnit 7 : E) = (aUnit 1 : E) := congrArg Units.val (aUnit_mod6 1)
  have hga2 : (g ^ 2) (x3 : E) = (aUnit 2 : E) * (aUnit 5 : E)⁻¹ := by
    simp only [x3, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, g_pow_aUnit]
  have hga4 : (g ^ 4) (x3 : E) = (aUnit 4 : E) * (aUnit 1 : E)⁻¹ := by
    simp only [x3, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, g_pow_aUnit, ha7]
  rw [hga2, hga4] at heq
  have hU : aUnit 0 * (aUnit 3)⁻¹ * (aUnit 2 * (aUnit 5)⁻¹) * (aUnit 4 * (aUnit 1)⁻¹) = 1 :=
    Units.ext (by simpa [x3, Units.val_mul, Units.val_inv_eq_inv_val] using heq)
  have hU2 : aUnit 0 * aUnit 2 * aUnit 4 = aUnit 1 * aUnit 3 * aUnit 5 := by
    calc aUnit 0 * aUnit 2 * aUnit 4
        = aUnit 0 * aUnit 2 * aUnit 4 * ((aUnit 1)⁻¹ * aUnit 1) *
            ((aUnit 3)⁻¹ * aUnit 3) * ((aUnit 5)⁻¹ * aUnit 5) := by simp
      _ = (aUnit 0 * (aUnit 3)⁻¹ * (aUnit 2 * (aUnit 5)⁻¹) * (aUnit 4 * (aUnit 1)⁻¹)) *
            (aUnit 1 * aUnit 3 * aUnit 5) := by ac_rfl
      _ = aUnit 1 * aUnit 3 * aUnit 5 := by rw [hU, one_mul]
  have hmul : (aUnit 0 : E) * aUnit 2 * aUnit 4 = (aUnit 1 : E) * aUnit 3 * aUnit 5 := by
    simpa [Units.val_mul] using congrArg Units.val hU2
  rw [aUnit_vals.1, aUnit_vals.2.1, aUnit_vals.2.2.1, aUnit_vals.2.2.2.1,
    aUnit_vals.2.2.2.2.1, aUnit_vals.2.2.2.2.2] at hmul
  have hdiff := hx3_poly_id ζ hζ.pow_eq_one zeta_six
  rw [sub_eq_zero.mpr hmul] at hdiff
  exact poly_ne_zero 2 4 4 0 4 0 (Or.inl (by norm_num)) (by simpa using hdiff.symm)

end OMA.P_mo_48750

section
open OMA.P_mo_48750

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48750.main) := by
  intro hmain
  obtain ⟨L, hLtop, hL⟩ := @hmain ℚ E _ _ _ _ _ (by rw [E_finrank]; norm_num) S S_anisotropic S_elliptic
  have hfix : L.fixingSubgroup ≠ ⊥ := fun hbot => hLtop (by
    rw [← IsGalois.fixedField_fixingSubgroup L, hbot]
    exact eq_top_iff.mpr fun x _ => fun ⟨τ, hτ⟩ => by change τ x = x; rw [Subgroup.mem_bot.mp hτ]; rfl)
  obtain ⟨⟨σ, hσL⟩, hσ1'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hfix
  have hσ1 : σ ≠ 1 := fun h => hσ1' (Subtype.ext h)
  have norm_div_aut : ∀ (τ : G) (hτ : τ ∈ L.fixingSubgroup) (u : Eˣ),
      Algebra.norm L ((u : E) * (τ (u : E))⁻¹) = 1 := by
    intro τ hτ u
    let e : E ≃ₐ[L] E := { τ.toRingEquiv with commutes' := fun y => hτ y }
    have hne : Algebra.norm L (u : E) ≠ 0 := fun h0 =>
      u.ne_zero ((Algebra.norm_eq_zero_iff (R := L)).mp h0)
    have heq : Algebra.norm L (τ (u : E)) = Algebra.norm L (u : E) :=
      Algebra.norm_eq_of_algEquiv e (u : E)
    have hτu : τ (u : E) ≠ 0 := (map_ne_zero_iff τ τ.injective).mpr u.ne_zero
    have hmul : Algebra.norm L ((u : E) * (τ (u : E))⁻¹) * Algebra.norm L (τ (u : E)) =
        Algebra.norm L (u : E) := by
      rw [← map_mul, mul_assoc, inv_mul_cancel₀ hτu, mul_one]
    rw [heq] at hmul
    exact mul_right_cancel₀ hne (hmul.trans (one_mul _).symm)
  rcases g_mem_sq_or_cube hσ1 with hg2 | hg3
  · refine hx2_not_S ((hL (aUnit 0 * (aUnit 2)⁻¹)).mpr ?_)
    have hτ : g ^ 2 ∈ L.fixingSubgroup := Subgroup.zpowers_le.mpr hσL hg2
    rw [show ((aUnit 0 * (aUnit 2)⁻¹ : Eˣ) : E) = (aUnit 0 : E) * ((g ^ 2) (aUnit 0 : E))⁻¹ by
      simp [pow_two, g_aUnit]]
    exact norm_div_aut (g ^ 2) hτ (aUnit 0)
  · refine hx3_not_S ((hL (aUnit 0 * (aUnit 3)⁻¹)).mpr ?_)
    have hτ : g ^ 3 ∈ L.fixingSubgroup := Subgroup.zpowers_le.mpr hσL hg3
    rw [show ((aUnit 0 * (aUnit 3)⁻¹ : Eˣ) : E) = (aUnit 0 : E) * ((g ^ 3) (aUnit 0 : E))⁻¹ by
      simp [pow_succ, g_aUnit]]
    exact norm_div_aut (g ^ 3) hτ (aUnit 0)

end
