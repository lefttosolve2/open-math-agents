import OMAStatements.S_mo_72928

namespace OMA.S_mo_72928

variable (G : Type) [Group G]

abbrev M := Additive (Abelianization G)

noncomputable instance instOpM : Module ℤᵐᵒᵖ (M G) :=
  Module.compHom (M G) ((RingEquiv.toOpposite ℤ).symm : ℤᵐᵒᵖ →+* ℤ)

instance : IsCentralScalar ℤ (M G) := ⟨fun _ _ => rfl⟩

noncomputable def F : G →* TrivSqZeroExt ℤ (M G) where
  toFun g := 1 + TrivSqZeroExt.inr (Additive.ofMul (Abelianization.of g) : M G)
  map_one' := by
    ext <;> simp
  map_mul' g h := by
    ext
    · simp
    · simp [TrivSqZeroExt.snd_mul]
      exact mul_comm _ _

lemma F_fst (g : G) : (F G g).fst = 1 := by simp [F]
lemma F_snd (g : G) : (F G g).snd = Additive.ofMul (Abelianization.of g) := by simp [F]

noncomputable def Phi : MonoidAlgebra ℤ G →ₐ[ℤ] TrivSqZeroExt ℤ (M G) :=
  MonoidAlgebra.lift ℤ _ G (F G)

lemma fst_Phi (x : MonoidAlgebra ℤ G) : (Phi G x).fst = augmentation G x := by
  induction x using MonoidAlgebra.induction_on with
  | of g => simp [Phi, F_fst, augmentation]
  | add x y hx hy => simp [map_add, hx, hy]
  | smul r x hx => simp [hx]

abbrev Q := AugIdeal G ⧸ augSquare G

noncomputable def psi : AugIdeal G →ₗ[ℤ] M G :=
  TrivSqZeroExt.sndHom ℤ (M G) ∘ₗ (Phi G).toLinearMap ∘ₗ (AugIdeal G).subtype

lemma psi_apply (a : AugIdeal G) : psi G a = (Phi G (a : MonoidAlgebra ℤ G)).snd := rfl

lemma fst_Phi_aug (a : AugIdeal G) : (Phi G (a : MonoidAlgebra ℤ G)).fst = 0 := by
  rw [fst_Phi]; exact a.2

lemma augSquare_le : augSquare G ≤ LinearMap.ker (psi G) := by
  unfold augSquare
  rw [Submodule.span_le]
  rintro z ⟨a, b, h⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, psi_apply, h, map_mul,
    TrivSqZeroExt.snd_mul, fst_Phi_aug, zero_smul, MulOpposite.op_zero, add_zero]

noncomputable def psibar : Q G →ₗ[ℤ] M G := (augSquare G).liftQ (psi G) (augSquare_le G)

lemma delta_coe (g : G) : (delta G g : MonoidAlgebra ℤ G) = MonoidAlgebra.of ℤ G g - 1 := rfl

noncomputable def fhom : G →* Multiplicative (Q G) where
  toFun g := Multiplicative.ofAdd ((augSquare G).mkQ (delta G g))
  map_one' := by
    have : delta G 1 = 0 := by
      apply Subtype.ext; rw [delta_coe, map_one, sub_self]; rfl
    simp [this]
  map_mul' g h := by
    rw [← ofAdd_add]
    congr 1
    simp only [Submodule.mkQ_apply, ← Submodule.Quotient.mk_add]
    rw [Submodule.Quotient.eq]
    apply Submodule.subset_span
    refine ⟨delta G g, delta G h, ?_⟩
    simp only [Submodule.coe_sub, Submodule.coe_add, delta_coe, map_mul]
    simp only [sub_mul, mul_sub, mul_one, one_mul]
    abel

noncomputable def phi : M G →+ Q G :=
  MonoidHom.toAdditiveLeft (Abelianization.lift (fhom G))

lemma phi_of (g : G) : phi G (Additive.ofMul (Abelianization.of g)) =
    (augSquare G).mkQ (delta G g) := by
  simp [phi, fhom]

noncomputable def D : MonoidAlgebra ℤ G →ₗ[ℤ] AugIdeal G :=
  LinearMap.codRestrict (AugIdeal G)
    (LinearMap.id - (augmentation G).toLinearMap.smulRight (1 : MonoidAlgebra ℤ G))
    (by intro x; simp [LinearMap.mem_ker])

lemma D_coe (x : MonoidAlgebra ℤ G) :
    (D G x : MonoidAlgebra ℤ G) = x - augmentation G x • (1 : MonoidAlgebra ℤ G) := rfl

lemma phi_Phi (x : MonoidAlgebra ℤ G) :
    phi G (Phi G x).snd = (augSquare G).mkQ (D G x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    have h1 : (Phi G (MonoidAlgebra.of ℤ G g)).snd = Additive.ofMul (Abelianization.of g) := by
      simp [Phi, F_snd]
    have h2 : D G (MonoidAlgebra.of ℤ G g) = delta G g := by
      apply Subtype.ext
      rw [D_coe, delta_coe]
      simp [augmentation]
    rw [h1, h2, phi_of]
  | add x y hx hy => simp only [map_add, TrivSqZeroExt.snd_add, hx, hy]
  | smul r x hx => simp only [map_zsmul, TrivSqZeroExt.snd_smul, hx]

lemma D_aug (a : AugIdeal G) : D G (a : MonoidAlgebra ℤ G) = a := by
  apply Subtype.ext
  rw [D_coe]
  have : augmentation G (a : MonoidAlgebra ℤ G) = 0 := a.2
  rw [this, zero_smul, sub_zero]

lemma psibar_mk (a : AugIdeal G) : psibar G ((augSquare G).mkQ a) = psi G a := rfl

theorem augIsoThm : ∃ e : (AugIdeal G ⧸ augSquare G) ≃+ Additive (Abelianization G),
      ∀ g, e ((augSquare G).mkQ (delta G g)) = Additive.ofMul (Abelianization.of g) := by
  have hdelta : ∀ g, psi G (delta G g) = Additive.ofMul (Abelianization.of g) := by
    intro g
    rw [psi_apply, delta_coe, map_sub, map_one, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_one,
      sub_zero]
    simp [Phi, F_snd]
  have linv : Function.LeftInverse (phi G) (psibar G) := by
    intro q
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [psibar_mk, psi_apply, phi_Phi, D_aug]
  have rinv : Function.RightInverse (phi G) (psibar G) := by
    intro m
    obtain ⟨x, rfl⟩ := Additive.ofMul.surjective m
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    show psibar G (phi G (Additive.ofMul (Abelianization.of g))) = _
    rw [phi_of, psibar_mk, hdelta]
    rfl
  refine ⟨AddEquiv.mk (Equiv.mk (psibar G) (phi G) linv rinv)
    (fun x y => map_add (psibar G) x y), ?_⟩
  intro g
  change psibar G ((augSquare G).mkQ (delta G g)) = _
  rw [psibar_mk, hdelta]

end OMA.S_mo_72928

theorem OMA.solution : type_of% @OMA.S_mo_72928.main := by
  intro G _
  exact OMA.S_mo_72928.augIsoThm G
