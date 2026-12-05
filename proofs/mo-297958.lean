import OMAStatements.S_mo_297958
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Opposite

namespace OMA.Disp
universe u

noncomputable section
abbrev Z' := ULift.{u} ℤ
abbrev RR : CommRingCat.{u} := CommRingCat.of Z'
abbrev AA := AddMonoidAlgebra Z'.{u} (ℕ →₀ ℤ)
abbrev QQ := (hopfSpec RR.{u}).obj (op (CommHopfAlgCat.of RR AA.{u}))
abbrev QX : Over (Spec RR.{u}) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Z' AA.{u})))

example : QQ.{u}.X = QX.{u} := rfl

def psi (s : Set ℕ) : (ℕ →₀ ℤ) →+ Additive (Z'.{u})ˣ := by
  classical
  exact Finsupp.liftAddHom (fun i => zmultiplesHom _ (if i ∈ s then Additive.ofMul (-1) else 0))

def chi (s : Set ℕ) : Multiplicative (ℕ →₀ ℤ) →* Z'.{u} :=
  (Units.coeHom Z').comp (AddMonoidHom.toMultiplicative (psi s) : Multiplicative (ℕ →₀ ℤ) →* Multiplicative (Additive (Z'.{u})ˣ))

def phi (s : Set ℕ) : AA.{u} →ₐ[Z'] Z'.{u} := AddMonoidAlgebra.lift Z' Z' (ℕ →₀ ℤ) (chi s)

lemma phi_single_mem (s : Set ℕ) (i : ℕ) (hi : i ∈ s) :
    phi.{u} s (AddMonoidAlgebra.single (Finsupp.single i 1) 1) = -1 := by
  classical
  rw [phi, AddMonoidAlgebra.lift_single, one_smul]
  show ((Additive.toMul (psi s (Finsupp.single i 1)) : Z'ˣ) : Z') = _
  simp [psi, hi]

lemma phi_single_nmem (s : Set ℕ) (i : ℕ) (hi : i ∉ s) :
    phi.{u} s (AddMonoidAlgebra.single (Finsupp.single i 1) 1) = 1 := by
  classical
  rw [phi, AddMonoidAlgebra.lift_single, one_smul]
  show ((Additive.toMul (psi s (Finsupp.single i 1)) : Z'ˣ) : Z') = _
  simp [psi, hi]

lemma phi_inj : Function.Injective phi.{u} := by
  intro s s' h
  ext i
  have := congrArg (fun f => f (AddMonoidAlgebra.single (Finsupp.single i 1) 1)) h
  have hne : (-1 : Z'.{u}) ≠ 1 := by
    intro h; have := congrArg ULift.down h; simp at this
  by_cases a : i ∈ s <;> by_cases b : i ∈ s'
  · simp [a, b]
  · simp only [phi_single_mem _ _ a, phi_single_nmem _ _ b] at this; exact absurd this hne
  · simp only [phi_single_mem _ _ b, phi_single_nmem _ _ a] at this; exact absurd this.symm hne
  · simp [a, b]

def pt0 (s : Set ℕ) : Over.mk (𝟙 (Spec RR.{u})) ⟶ QX.{u} :=
  Over.homMk (Spec.map (CommRingCat.ofHom (phi s).toRingHom)) (by
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap Z' AA)) = 𝟙 _
    rw [← Spec.map_comp]
    have : CommRingCat.ofHom (algebraMap Z' AA) ≫ CommRingCat.ofHom (phi.{u} s).toRingHom = 𝟙 _ := by
      exact CommRingCat.hom_ext (RingHom.ext fun x => (phi.{u} s).commutes x)
    rw [this, Spec.map_id])

lemma pt0_inj : Function.Injective pt0.{u} := by
  intro s s' h
  have h1 := congrArg CommaMorphism.left h
  have h2 := Spec.map_injective h1
  apply phi_inj
  exact AlgHom.ext fun x => congrArg (fun f => f.hom x) h2

def pt (s : Set ℕ) : OMA.S_mo_297958.overPoints QQ.{u}.X (𝟙 (Spec RR)) := pt0 s

lemma pt_inj : Function.Injective pt.{u} := pt0_inj

instance countGamma : Countable (Scheme.Γ.obj (op (Spec RR.{u}))) := by
  have : Function.Injective (Scheme.ΓSpecIso RR.{u}).hom.hom := by
    intro a b h
    have := congrArg (Scheme.ΓSpecIso RR.{u}).inv.hom h
    simpa using this
  exact this.countable

end
end OMA.Disp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297958.main) := by
  intro h
  have sub : ∀ {T : Scheme} (t : T ⟶ Spec OMA.Disp.RR)
      (a b : OMA.S_mo_297958.overPoints (𝟙_ (Over (Spec OMA.Disp.RR))) t), a = b :=
    fun _ _ _ => toUnit_unique _ _
  have hlin := h (Spec OMA.Disp.RR) (𝟙_ _) (𝟙_ _) OMA.Disp.QQ.X (𝟙 _) η[OMA.Disp.QQ.X]
    (by simp only [Over.id_left]; infer_instance)
    (fun t g hh => sub t _ _)
    (by
      change Flat (Spec.map (CommRingCat.ofHom (algebraMap OMA.Disp.Z' OMA.Disp.AA)))
      rw [Flat.SpecMap_iff]
      exact RingHom.flat_algebraMap_iff.mpr inferInstance)
    ⟨by rw [Category.id_comp, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp],
      fun t g _ => ⟨g, Category.comp_id _, fun y _ => sub t _ _⟩⟩
    ⟨0, fun _ _ => 1, fun _ _ _ => (mul_one 1).symm, fun t f g _ => sub t f g⟩
  obtain ⟨n, ρ, -, hinj⟩ := hlin
  have hi : Function.Injective (fun s => ρ (𝟙 _) (OMA.Disp.pt s)) :=
    fun a b hab => OMA.Disp.pt_inj (hinj _ _ _ hab)
  have h2 : Function.Injective (Units.val : Matrix.GeneralLinearGroup (Fin n)
      (Scheme.Γ.obj (op (Spec OMA.Disp.RR))) → Matrix (Fin n) (Fin n) _) :=
    fun a b hab => Units.ext hab
  haveI : Countable (Matrix (Fin n) (Fin n) (Scheme.Γ.obj (op (Spec OMA.Disp.RR)))) :=
    inferInstanceAs (Countable (Fin n → Fin n → _))
  have : Countable (Set ℕ) := (h2.comp hi).countable
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Set ℕ)
  exact Function.cantor_injective f hf
