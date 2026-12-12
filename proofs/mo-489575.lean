import OMAStatements.S_mo_489575
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_489575.Pf

open OMA.S_mo_489575

section Gen

variable {R A M : Type} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

theorem kernel_le (L : LeibnizAlgebroid R A M) (I : Submodule A M)
    (h1 : ∀ x : M, L.bracket x x ∈ I) (h2 : ∀ u ∈ I, ∀ y : M, L.bracket u y ∈ I)
    (h3 : ∀ y : M, ∀ u ∈ I, L.bracket y u ∈ I) : leibnizKernel L ≤ I :=
  sInf_le ⟨h1, h2, h3⟩

theorem sq_mem (L : LeibnizAlgebroid R A M) (x : M) : L.bracket x x ∈ leibnizKernel L := by
  rw [leibnizKernel, Submodule.mem_sInf]
  intro I hI
  exact hI.1 x

theorem left_mem (L : LeibnizAlgebroid R A M) (u : M) (hu : u ∈ leibnizKernel L) (y : M) :
    L.bracket u y ∈ leibnizKernel L := by
  rw [leibnizKernel, Submodule.mem_sInf] at hu ⊢
  intro I hI
  exact hI.2.1 u (hu I hI) y

theorem right_mem (L : LeibnizAlgebroid R A M) (y u : M) (hu : u ∈ leibnizKernel L) :
    L.bracket y u ∈ leibnizKernel L := by
  rw [leibnizKernel, Submodule.mem_sInf] at hu ⊢
  intro I hI
  exact hI.2.2 y u (hu I hI)

theorem anchor_ker (L : LeibnizAlgebroid R A M) : ∀ u ∈ leibnizKernel L, L.anchor u = 0 := by
  intro u hu
  have : leibnizKernel L ≤ LinearMap.ker L.anchor := by
    apply kernel_le
    · intro x
      rw [LinearMap.mem_ker]
      exact LinearMap.ext fun a => by simp [L.anchor_bracket]
    · intro u hu y
      rw [LinearMap.mem_ker] at hu ⊢
      exact LinearMap.ext fun a => by simp [L.anchor_bracket, hu]
    · intro y u hu
      rw [LinearMap.mem_ker] at hu ⊢
      exact LinearMap.ext fun a => by simp [L.anchor_bracket, hu]
  exact this hu

theorem br_wd (L : LeibnizAlgebroid R A M) (a1 b1 a2 b2 : M) (ha : a1 - a2 ∈ leibnizKernel L)
    (hb : b1 - b2 ∈ leibnizKernel L) :
    L.bracket a1 b1 - L.bracket a2 b2 ∈ leibnizKernel L := by
  have : L.bracket a1 b1 - L.bracket a2 b2 =
      L.bracket (a1 - a2) b1 + L.bracket a2 (b1 - b2) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  rw [this]
  exact add_mem (left_mem L _ ha _) (right_mem L _ _ hb)

def brQ (L : LeibnizAlgebroid R A M) (x y : M ⧸ leibnizKernel L) : M ⧸ leibnizKernel L :=
  Quotient.liftOn₂' x y (fun a b => Submodule.Quotient.mk (L.bracket a b))
    (fun a1 a2 b1 b2 ha hb => by
      rw [Submodule.Quotient.eq]
      exact br_wd L a1 a2 b1 b2 ((Submodule.Quotient.eq _).mp (Quotient.sound ha))
        ((Submodule.Quotient.eq _).mp (Quotient.sound hb)))

theorem brQ_mk (L : LeibnizAlgebroid R A M) (a b : M) :
    brQ L (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (L.bracket a b) := rfl

def brQL (L : LeibnizAlgebroid R A M) :
    (M ⧸ leibnizKernel L) →ₗ[R] (M ⧸ leibnizKernel L) →ₗ[R] (M ⧸ leibnizKernel L) :=
  LinearMap.mk₂ R (brQ L)
    (fun x1 x2 y => by
      obtain ⟨a1, rfl⟩ := Submodule.Quotient.mk_surjective _ x1
      obtain ⟨a2, rfl⟩ := Submodule.Quotient.mk_surjective _ x2
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [← Submodule.Quotient.mk_add, brQ_mk, brQ_mk, brQ_mk, map_add, LinearMap.add_apply,
        Submodule.Quotient.mk_add])
    (fun c x y => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [← Submodule.Quotient.mk_smul, brQ_mk, brQ_mk, map_smul, LinearMap.smul_apply,
        Submodule.Quotient.mk_smul])
    (fun x y1 y2 => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨b1, rfl⟩ := Submodule.Quotient.mk_surjective _ y1
      obtain ⟨b2, rfl⟩ := Submodule.Quotient.mk_surjective _ y2
      rw [← Submodule.Quotient.mk_add, brQ_mk, brQ_mk, brQ_mk, map_add,
        Submodule.Quotient.mk_add])
    (fun c x y => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [← Submodule.Quotient.mk_smul, brQ_mk, brQ_mk, map_smul, Submodule.Quotient.mk_smul])

theorem brQL_mk (L : LeibnizAlgebroid R A M) (a b : M) :
    brQL L (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (L.bracket a b) := rfl

def anQ (L : LeibnizAlgebroid R A M) : (M ⧸ leibnizKernel L) →ₗ[A] (A →ₗ[R] A) :=
  (leibnizKernel L).liftQ L.anchor (fun u hu => (LinearMap.mem_ker).mpr (anchor_ker L u hu))

theorem anQ_mk (L : LeibnizAlgebroid R A M) (a : M) :
    anQ L (Submodule.Quotient.mk a) = L.anchor a := rfl

def LQ (L : LeibnizAlgebroid R A M) : LieAlgebroid R A (M ⧸ leibnizKernel L) where
  bracket := brQL L
  leibniz := by
    intro x y z
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [brQL_mk, brQL_mk, brQL_mk, brQL_mk, brQL_mk, brQL_mk, ← Submodule.Quotient.mk_add,
      L.leibniz]
  anchor := anQ L
  anchor_deriv := by
    intro x a b
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [anQ_mk]
    exact L.anchor_deriv u a b
  anchor_bracket := by
    intro x y a
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [brQL_mk, anQ_mk, anQ_mk, anQ_mk]
    exact L.anchor_bracket u v a
  bracket_smul_right := by
    intro x y a
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, brQL_mk, brQL_mk, anQ_mk, L.bracket_smul_right,
      Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]
  alt := by
    intro x
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [brQL_mk]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (sq_mem L u)

def piQ (L : LeibnizAlgebroid R A M) : LeibnizAlgebroidHom L (LQ L).toLeibnizAlgebroid where
  toLinearMap := (leibnizKernel L).mkQ
  map_bracket := fun _ _ => rfl
  map_anchor := fun _ => rfl

theorem homExt {M₁ M₂ : Type} [AddCommGroup M₁] [Module R M₁] [Module A M₁]
    [IsScalarTower R A M₁] [AddCommGroup M₂] [Module R M₂] [Module A M₂] [IsScalarTower R A M₂]
    {L₁ : LeibnizAlgebroid R A M₁} {L₂ : LeibnizAlgebroid R A M₂}
    (f g : LeibnizAlgebroidHom L₁ L₂) (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f; cases g; cases h; rfl

def psiQ (L : LeibnizAlgebroid R A M) {N : Type} [AddCommGroup N] [Module R N] [Module A N]
    [IsScalarTower R A N] (L' : LieAlgebroid R A N) (φ : LeibnizAlgebroidHom L L'.toLeibnizAlgebroid)
    (hle : leibnizKernel L ≤ LinearMap.ker φ.toLinearMap) :
    LeibnizAlgebroidHom (LQ L).toLeibnizAlgebroid L'.toLeibnizAlgebroid where
  toLinearMap := (leibnizKernel L).liftQ φ.toLinearMap hle
  map_bracket := by
    intro x y
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    show (leibnizKernel L).liftQ φ.toLinearMap hle (brQL L _ _) = _
    rw [brQL_mk, Submodule.liftQ_apply, Submodule.liftQ_apply, Submodule.liftQ_apply,
      φ.map_bracket]
  map_anchor := by
    intro x
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.liftQ_apply, φ.map_anchor]
    rfl

theorem part1 (L : LeibnizAlgebroid R A M) :
      ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module A Q)
        (_ : IsScalarTower R A Q) (L_Lie : LieAlgebroid R A Q)
        (π : LeibnizAlgebroidHom L L_Lie.toLeibnizAlgebroid),
        Function.Surjective π.toLinearMap ∧
        LinearMap.ker π.toLinearMap = leibnizKernel L ∧
        ∀ (N : Type) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
          (L' : LieAlgebroid R A N) (φ : LeibnizAlgebroidHom L L'.toLeibnizAlgebroid),
          ∃! ψ : LeibnizAlgebroidHom L_Lie.toLeibnizAlgebroid L'.toLeibnizAlgebroid,
            ∀ x : M, ψ.toLinearMap (π.toLinearMap x) = φ.toLinearMap x := by
  refine ⟨M ⧸ leibnizKernel L, inferInstance, inferInstance, inferInstance, inferInstance, LQ L,
    piQ L, Submodule.mkQ_surjective _, Submodule.ker_mkQ _, ?_⟩
  intro N _ _ _ _ L' φ
  have hle : leibnizKernel L ≤ LinearMap.ker φ.toLinearMap := by
    apply kernel_le
    · intro x
      rw [LinearMap.mem_ker, φ.map_bracket]
      exact L'.alt _
    · intro u hu y
      rw [LinearMap.mem_ker] at hu ⊢
      rw [φ.map_bracket, hu]
      simp
    · intro y u hu
      rw [LinearMap.mem_ker] at hu ⊢
      rw [φ.map_bracket, hu]
      simp
  refine ⟨psiQ L L' φ hle, fun x => Submodule.liftQ_apply _ _ _, ?_⟩
  intro ψ' hψ'
  apply homExt
  apply Submodule.linearMap_qext
  ext x
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
  rw [show Submodule.Quotient.mk x = (piQ L).toLinearMap x from rfl, hψ']
  rfl

end Gen

end OMA.S_mo_489575.Pf

namespace OMA.S_mo_489575.Pf

open OMA.S_mo_489575

section Gen2

variable {R A M : Type} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

theorem part3 (L' : LieAlgebroid R A M) :
      leibnizKernel L'.toLeibnizAlgebroid = ⊥ ∧
      (∀ x y : M, L'.bracket x y = -L'.bracket y x) ∧
      (∀ (a : A) (x y : M),
        L'.bracket (a • x) y = a • L'.bracket x y - (L'.anchor y a) • x) := by
  have skew : ∀ x y : M, L'.bracket x y = -L'.bracket y x := by
    intro x y
    have h := L'.alt (x + y)
    simp only [map_add, LinearMap.add_apply, L'.alt, zero_add, add_zero] at h
    rw [add_comm] at h
    exact eq_neg_of_add_eq_zero_left h
  refine ⟨?_, skew, ?_⟩
  · apply le_antisymm _ bot_le
    apply kernel_le
    · intro x
      rw [Submodule.mem_bot]
      exact L'.alt x
    · intro u hu y
      rw [Submodule.mem_bot] at hu ⊢
      rw [hu]
      simp
    · intro y u hu
      rw [Submodule.mem_bot] at hu ⊢
      rw [hu]
      simp
  · intro a x y
    rw [skew (a • x) y, L'.bracket_smul_right, skew y x, smul_neg]
    abel

end Gen2

theorem part4 (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (L : LeibnizAlgebroid R R M) :
      leibnizKernel L = Submodule.span R (Set.range fun x : M => L.bracket x x) ∧
      ∀ u ∈ leibnizKernel L, ∀ y : M, L.bracket u y = 0 := by
  have lc : ∀ x y : M, L.bracket (L.bracket x x) y = 0 := by
    intro x y
    have h := L.leibniz x x y
    calc L.bracket (L.bracket x x) y
        = (L.bracket (L.bracket x x) y + L.bracket x (L.bracket x y)) -
            L.bracket x (L.bracket x y) := by abel
      _ = 0 := by rw [← h, sub_self]
  have sl : ∀ u ∈ Submodule.span R (Set.range fun x : M => L.bracket x x), ∀ y : M,
      L.bracket u y = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, rfl⟩ := hx
      exact lc z
    | zero => intro y; simp
    | add x y _ _ hx hy => intro z; simp [hx z, hy z]
    | smul c x _ hx => intro z; simp [hx z]
  have heq : leibnizKernel L = Submodule.span R (Set.range fun x : M => L.bracket x x) := by
    apply le_antisymm
    · apply kernel_le
      · intro x
        exact Submodule.subset_span ⟨x, rfl⟩
      · intro u hu y
        rw [sl u hu y]
        exact Submodule.zero_mem _
      · intro y u hu
        have e : L.bracket y u = L.bracket (y + u) (y + u) - L.bracket y y := by
          simp only [map_add, LinearMap.add_apply, sl u hu]
          abel
        rw [e]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨y + u, rfl⟩)
          (Submodule.subset_span ⟨y, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact sq_mem L x
  refine ⟨heq, ?_⟩
  rw [heq]
  exact sl

abbrev M5 : Type := (ℤ × ℤ) × (ℤ × ℤ)

def br5 (m1 m2 : M5) : M5 :=
  ((0, 0), ((m1.1.1 + m1.1.2) * m2.2.1 - m2.1.1 * (m1.2.1 + m1.2.2),
    (m1.1.1 + m1.1.2) * m2.2.2 - m2.1.2 * (m1.2.1 + m1.2.2)))

def br5L : M5 →ₗ[ℤ] M5 →ₗ[ℤ] M5 :=
  LinearMap.mk₂ ℤ br5
    (fun _ _ _ => by ext <;> simp [br5] <;> ring)
    (fun _ _ _ => by ext <;> simp [br5] <;> ring)
    (fun _ _ _ => by ext <;> simp [br5] <;> ring)
    (fun _ _ _ => by ext <;> simp [br5] <;> ring)

def L5 : LeibnizAlgebroid ℤ (ℤ × ℤ) M5 where
  bracket := br5L
  leibniz := by
    intro x y z
    show br5 x (br5 y z) = br5 (br5 x y) z + br5 y (br5 x z)
    ext <;> simp [br5] <;> ring
  anchor := 0
  anchor_deriv := by intros; simp
  anchor_bracket := by intros; simp
  bracket_smul_right := by
    intro x y a
    show br5 x (a • y) = a • br5 x y + _
    simp only [LinearMap.zero_apply, zero_smul, add_zero]
    ext <;> simp [br5] <;> ring

theorem part5 : ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (ℤ × ℤ) M)
        (L : LeibnizAlgebroid ℤ (ℤ × ℤ) M) (x y : M) (a : ℤ × ℤ),
      a • L.bracket x x ∉ Submodule.span ℤ (Set.range fun u : M => L.bracket u u) ∧
      L.bracket (a • L.bracket x x) y ≠ 0 := by
  refine ⟨M5, inferInstance, inferInstance, L5, ((0, 1), (1, 0)), ((1, 0), (0, 0)), (1, 0), ?_, ?_⟩
  · intro h
    have key : ∀ m ∈ Submodule.span ℤ (Set.range fun u : M5 => L5.bracket u u),
        m.2.1 + m.2.2 = 0 := by
      intro m hm
      induction hm using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨z, rfl⟩ := hx
        show (br5 z z).2.1 + (br5 z z).2.2 = 0
        simp [br5]; ring
      | zero => simp
      | add x y _ _ hx hy =>
        simp only [Prod.snd_add, Prod.fst_add]
        linear_combination hx + hy
      | smul c x _ hx =>
        simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
        linear_combination c * hx
    have := key _ h
    revert this
    decide
  · decide

end OMA.S_mo_489575.Pf

open OMA.S_mo_489575.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_489575.main :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ L => part1 L, fun _ _ _ _ _ _ _ _ _ _ L => anchor_ker L,
    fun _ _ _ _ _ _ _ _ _ _ L' => part3 L', part4, part5⟩
