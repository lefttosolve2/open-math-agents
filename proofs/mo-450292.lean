import OMAStatements.S_mo_450292
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

namespace OMA.S_mo_450292.Pf

open TensorProduct

section
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem map_sub_l {P Q : Type} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (A B : M →ₗ[R] P) (g : M →ₗ[R] Q) :
    TensorProduct.map (A - B) g = TensorProduct.map A g - TensorProduct.map B g := by
  rw [eq_sub_iff_add_eq, ← TensorProduct.map_add_left, sub_add_cancel]

theorem map_sub_r {P Q : Type} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (g : M →ₗ[R] Q) (A B : M →ₗ[R] P) :
    TensorProduct.map g (A - B) = TensorProduct.map g A - TensorProduct.map g B := by
  rw [eq_sub_iff_add_eq, ← TensorProduct.map_add_right, sub_add_cancel]

theorem tm_tmul (m₁ m₂ : M →ₗ[R] M →ₗ[R] M) (a b c d : M) :
    tensorMul m₁ m₂ (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = m₁ a c ⊗ₜ[R] m₂ b d := rfl

variable (H : BialgebraR R M)

theorem g1_fst (f : M →ₗ[R] M) (x y : M) :
    (gsDiff1 H f).1 x y = f (H.mul x y) - H.mul x (f y) - H.mul (f x) y := rfl

theorem g1_snd (f : M →ₗ[R] M) (x : M) :
    (gsDiff1 H f).2 x = TensorProduct.map f LinearMap.id (H.comul x) +
      TensorProduct.map LinearMap.id f (H.comul x) - H.comul (f x) := rfl

theorem hoch_apply (μ : M →ₗ[R] M →ₗ[R] M) (x y z : M) :
    hochschildDiff2 H μ x y z =
      H.mul x (μ y z) - μ (H.mul x y) z + μ x (H.mul y z) - H.mul (μ x y) z := rfl

theorem mixed_apply (d : (M →ₗ[R] M →ₗ[R] M) × (M →ₗ[R] (M ⊗[R] M))) (x y : M) :
    mixedDiff2 H d x y = H.comul (d.1 x y) + d.2 (H.mul x y) -
      tensorMul H.mul H.mul (H.comul x) (d.2 y) -
      tensorMul H.mul H.mul (d.2 x) (H.comul y) -
      tensorMul d.1 H.mul (H.comul x) (H.comul y) -
      tensorMul H.mul d.1 (H.comul x) (H.comul y) := rfl

theorem cart_apply (Δ₁ : M →ₗ[R] (M ⊗[R] M)) (x : M) :
    cartierDiff2 H Δ₁ x = TensorProduct.assoc R M M M
      (TensorProduct.map H.comul LinearMap.id (Δ₁ x) +
        TensorProduct.map Δ₁ LinearMap.id (H.comul x)) -
      (TensorProduct.map LinearMap.id H.comul (Δ₁ x) +
        TensorProduct.map LinearMap.id Δ₁ (H.comul x)) := rfl

theorem g2_zero_iff (d : (M →ₗ[R] M →ₗ[R] M) × (M →ₗ[R] (M ⊗[R] M))) :
    gsDiff2 H d = 0 ↔ hochschildDiff2 H d.1 = 0 ∧ mixedDiff2 H d = 0 ∧
      cartierDiff2 H d.2 = 0 := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun t => t.2.1) h
    have h3 := congrArg (fun t => t.2.2) h
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact Prod.ext h1 (Prod.ext h2 h3)

theorem hoch_iff (μ : M →ₗ[R] M →ₗ[R] M) :
    (∀ x y z : M × M,
      (H.mul (H.mul x.1 y.1) z.1, H.mul (H.mul x.1 y.1) z.2 +
        H.mul (H.mul x.1 y.2 + H.mul x.2 y.1 + μ x.1 y.1) z.1 + μ (H.mul x.1 y.1) z.1) =
      (H.mul x.1 (H.mul y.1 z.1), H.mul x.1 (H.mul y.1 z.2 + H.mul y.2 z.1 + μ y.1 z.1) +
        H.mul x.2 (H.mul y.1 z.1) + μ x.1 (H.mul y.1 z.1))) ↔
    hochschildDiff2 H μ = 0 := by
  constructor
  · intro h
    ext a b c
    have := congrArg Prod.snd (h (a, 0) (b, 0) (c, 0))
    simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add] at this
    rw [hoch_apply, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply]
    linear_combination (norm := module) -this
  · intro h x y z
    have := congrArg (fun t => t x.1 y.1 z.1) h
    simp only [hoch_apply, LinearMap.zero_apply] at this
    refine Prod.ext (H.mul_assoc _ _ _) ?_
    simp only [map_add, LinearMap.add_apply, H.mul_assoc]
    linear_combination (norm := module) -this

theorem cart_iff (Δ₁ : M →ₗ[R] (M ⊗[R] M)) :
    (∀ x : M × M,
      (TensorProduct.assoc R M M M (TensorProduct.map H.comul LinearMap.id (H.comul x.1)),
       TensorProduct.assoc R M M M
         (TensorProduct.map H.comul LinearMap.id (H.comul x.2 + Δ₁ x.1) +
           TensorProduct.map Δ₁ LinearMap.id (H.comul x.1))) =
      (TensorProduct.map LinearMap.id H.comul (H.comul x.1),
       TensorProduct.map LinearMap.id H.comul (H.comul x.2 + Δ₁ x.1) +
         TensorProduct.map LinearMap.id Δ₁ (H.comul x.1))) ↔
    cartierDiff2 H Δ₁ = 0 := by
  constructor
  · intro h
    ext a
    have := congrArg Prod.snd (h (a, 0))
    simp only [map_zero, zero_add] at this
    rw [cart_apply, LinearMap.zero_apply, this, sub_self]
  · intro h x
    have := congrArg (fun t => t x.1) h
    simp only [cart_apply, LinearMap.zero_apply] at this
    refine Prod.ext (H.comul_coassoc _) ?_
    simp only [map_add]
    rw [H.comul_coassoc x.2]
    simp only [map_add] at this
    linear_combination (norm := module) this

theorem compat_iff (μ : M →ₗ[R] M →ₗ[R] M) (Δ₁ : M →ₗ[R] (M ⊗[R] M)) :
    (∀ x y : M × M,
      (H.comul (H.mul x.1 y.1),
       H.comul (H.mul x.1 y.2 + H.mul x.2 y.1 + μ x.1 y.1) + Δ₁ (H.mul x.1 y.1)) =
      (tensorMul H.mul H.mul (H.comul x.1) (H.comul y.1),
       tensorMul H.mul H.mul (H.comul x.1) (H.comul y.2 + Δ₁ y.1) +
         tensorMul H.mul H.mul (H.comul x.2 + Δ₁ x.1) (H.comul y.1) +
         tensorMul μ H.mul (H.comul x.1) (H.comul y.1) +
         tensorMul H.mul μ (H.comul x.1) (H.comul y.1))) ↔
    mixedDiff2 H (μ, Δ₁) = 0 := by
  constructor
  · intro h
    ext a b
    have := congrArg Prod.snd (h (a, 0) (b, 0))
    simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add] at this
    rw [mixed_apply, LinearMap.zero_apply, LinearMap.zero_apply]
    linear_combination (norm := module) this
  · intro h x y
    have := congrArg (fun t => t x.1 y.1) h
    simp only [mixed_apply, LinearMap.zero_apply] at this
    refine Prod.ext (H.bialg_compat _ _) ?_
    simp only [map_add, LinearMap.add_apply, H.bialg_compat]
    linear_combination (norm := module) this

theorem part2 (μ : M →ₗ[R] M →ₗ[R] M) (Δ₁ : M →ₗ[R] (M ⊗[R] M)) :
    IsFirstOrderBialgDef H μ Δ₁ ↔ (μ, Δ₁) ∈ LinearMap.ker (gsDiff2 H) := by
  rw [LinearMap.mem_ker, g2_zero_iff, ← hoch_iff, ← cart_iff, ← compat_iff]
  unfold IsFirstOrderBialgDef
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h3, h2⟩
  · rintro ⟨h1, h3, h2⟩
    exact ⟨h1, h2, h3⟩

theorem part3 (d d' : (M →ₗ[R] M →ₗ[R] M) × (M →ₗ[R] (M ⊗[R] M))) :
    AreGaugeEquiv H d d' ↔ d' - d ∈ LinearMap.range (gsDiff1 H) := by
  unfold AreGaugeEquiv
  constructor
  · rintro ⟨f, hm, hc⟩
    refine ⟨f, Prod.ext ?_ ?_⟩
    · ext a b
      have := congrArg Prod.snd (hm (a, 0) (b, 0))
      simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add] at this
      rw [g1_fst, Prod.fst_sub, LinearMap.sub_apply, LinearMap.sub_apply]
      linear_combination (norm := module) this
    · ext a
      have := congrArg Prod.snd (hc (a, 0))
      simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add] at this
      rw [g1_snd, Prod.snd_sub, LinearMap.sub_apply]
      linear_combination (norm := module) this
  · rintro ⟨f, hf⟩
    have h1 : ∀ a b, f (H.mul a b) - H.mul a (f b) - H.mul (f a) b = d'.1 a b - d.1 a b := by
      intro a b
      rw [← g1_fst, hf]; rfl
    have h2 : ∀ a, TensorProduct.map f LinearMap.id (H.comul a) +
        TensorProduct.map LinearMap.id f (H.comul a) - H.comul (f a) = d'.2 a - d.2 a := by
      intro a
      rw [← g1_snd, hf]; rfl
    refine ⟨f, fun x y => ?_, fun x => ?_⟩
    · refine Prod.ext rfl ?_
      simp only [map_add, LinearMap.add_apply]
      linear_combination (norm := module) h1 x.1 y.1
    · refine Prod.ext rfl ?_
      simp only [map_add]
      linear_combination (norm := module) h2 x.1

theorem hoch_g1 (f : M →ₗ[R] M) : hochschildDiff2 H (gsDiff1 H f).1 = 0 := by
  ext a b c
  rw [hoch_apply, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply]
  simp only [g1_fst, map_sub, LinearMap.sub_apply, H.mul_assoc]
  abel

theorem keyL (f : M →ₗ[R] M) (u v : M ⊗[R] M) :
    TensorProduct.map f LinearMap.id (tensorMul H.mul H.mul u v) +
      TensorProduct.map LinearMap.id f (tensorMul H.mul H.mul u v) =
    tensorMul H.mul H.mul u (TensorProduct.map f LinearMap.id v +
        TensorProduct.map LinearMap.id f v) +
      tensorMul H.mul H.mul (TensorProduct.map f LinearMap.id u +
        TensorProduct.map LinearMap.id f u) v +
      tensorMul (gsDiff1 H f).1 H.mul u v + tensorMul H.mul (gsDiff1 H f).1 u v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul c e =>
      simp only [map_add, LinearMap.add_apply, TensorProduct.map_tmul, tm_tmul,
        LinearMap.id_apply, g1_fst, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
        TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    | add v1 v2 ih1 ih2 =>
      simp only [map_add, LinearMap.add_apply] at ih1 ih2 ⊢
      linear_combination (norm := module) ih1 + ih2
  | add u1 u2 ih1 ih2 =>
    simp only [map_add, LinearMap.add_apply] at ih1 ih2 ⊢
    linear_combination (norm := module) ih1 + ih2

theorem mixed_g1 (f : M →ₗ[R] M) : mixedDiff2 H (gsDiff1 H f) = 0 := by
  ext a b
  rw [mixed_apply, LinearMap.zero_apply, LinearMap.zero_apply]
  have hL := keyL H f (H.comul a) (H.comul b)
  simp only [g1_snd, g1_fst, map_sub, map_add, H.bialg_compat, LinearMap.sub_apply,
    LinearMap.add_apply] at hL ⊢
  linear_combination (norm := module) hL

theorem g1_snd' (f : M →ₗ[R] M) :
    (gsDiff1 H f).2 = (TensorProduct.map f LinearMap.id + TensorProduct.map LinearMap.id f) ∘ₗ
      H.comul - H.comul ∘ₗ f := rfl

theorem nat_assoc (g1 g2 g3 : M →ₗ[R] M) (X : (M ⊗[R] M) ⊗[R] M) :
    TensorProduct.assoc R M M M (TensorProduct.map (TensorProduct.map g1 g2) g3 X) =
      TensorProduct.map g1 (TensorProduct.map g2 g3) (TensorProduct.assoc R M M M X) :=
  (LinearMap.congr_fun (TensorProduct.map_map_comp_assoc_eq g1 g2 g3) X).symm

theorem G1 (g1 g2 g3 : M →ₗ[R] M) (a : M) :
    TensorProduct.assoc R M M M
      (TensorProduct.map (TensorProduct.map g1 g2 ∘ₗ H.comul) g3 (H.comul a)) =
      TensorProduct.map g1 (TensorProduct.map g2 g3)
        (TensorProduct.map LinearMap.id H.comul (H.comul a)) := by
  have : TensorProduct.map (TensorProduct.map g1 g2 ∘ₗ H.comul) g3 (H.comul a) =
      TensorProduct.map (TensorProduct.map g1 g2) g3
        (TensorProduct.map H.comul LinearMap.id (H.comul a)) := by
    rw [TensorProduct.map_map, LinearMap.comp_id]
  rw [this, nat_assoc, H.comul_coassoc]

theorem G2 (g3 : M →ₗ[R] M) (a : M) :
    TensorProduct.assoc R M M M (TensorProduct.map H.comul g3 (H.comul a)) =
      TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id g3)
        (TensorProduct.map LinearMap.id H.comul (H.comul a)) := by
  have := G1 H LinearMap.id LinearMap.id g3 a
  rwa [TensorProduct.map_id, LinearMap.id_comp] at this

theorem cart_g1 (f : M →ₗ[R] M) : cartierDiff2 H (gsDiff1 H f).2 = 0 := by
  ext a
  rw [cart_apply, LinearMap.zero_apply, g1_snd']
  simp only [map_sub_l, map_sub_r, TensorProduct.map_add_left, TensorProduct.map_add_right,
    LinearMap.add_comp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    map_add, map_sub, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
  rw [G1, G1, G2, H.comul_coassoc (f a)]
  simp only [TensorProduct.map_map, TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
  abel

theorem part1 (f : M →ₗ[R] M) : gsDiff2 H (gsDiff1 H f) = 0 :=
  (g2_zero_iff H _).2 ⟨hoch_g1 H f, mixed_g1 H f, cart_g1 H f⟩

theorem part4 (d d' : LinearMap.ker (gsDiff2 H)) :
    (⟨(LinearMap.range (gsDiff1 H)).mkQ d.1, Submodule.mem_map_of_mem d.2⟩ : GSCohomology2 H) =
      ⟨(LinearMap.range (gsDiff1 H)).mkQ d'.1, Submodule.mem_map_of_mem d'.2⟩ ↔
      AreGaugeEquiv H d.1 d'.1 := by
  have key : (LinearMap.range (gsDiff1 H)).mkQ d.1 = (LinearMap.range (gsDiff1 H)).mkQ d'.1 ↔
      AreGaugeEquiv H d.1 d'.1 := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      part3, ← neg_mem_iff, neg_sub]
  constructor
  · intro h
    exact key.1 (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext (key.2 h)

end

def wH (R : Type) [CommRing R] : BialgebraR R R where
  mul := 0
  mul_assoc _ _ _ := by simp
  comul := 0
  comul_coassoc _ := by simp
  bialg_compat _ _ := by simp

theorem witness (R : Type) [CommRing R] [Nontrivial R] :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M) (H : BialgebraR R M)
      (Δ₁ : M →ₗ[R] (M ⊗[R] M)),
      IsFirstOrderBialgDef H 0 Δ₁ ∧ ¬ AreGaugeEquiv H (0, 0) (0, Δ₁) := by
  refine ⟨R, inferInstance, inferInstance, wH R, (TensorProduct.mk R R R).flip 1, ?_, ?_⟩
  · rw [part2, LinearMap.mem_ker, g2_zero_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext
      simp [wH]
    · ext
      simp [mixed_apply, wH]
    · ext
      simp [cart_apply, wH]
  · unfold AreGaugeEquiv
    rintro ⟨f, -, hc⟩
    have := congrArg Prod.snd (hc (1, 0))
    simp [wH] at this
    have h2 := congrArg (TensorProduct.lid R R) this
    simp at h2

end OMA.S_mo_450292.Pf

theorem OMA.solution : type_of% @OMA.S_mo_450292.main :=
  ⟨fun _ _ _ _ _ H f => OMA.S_mo_450292.Pf.part1 H f,
   fun _ _ _ _ _ H μ Δ => OMA.S_mo_450292.Pf.part2 H μ Δ,
   fun _ _ _ _ _ H d d' => OMA.S_mo_450292.Pf.part3 H d d',
   fun _ _ _ _ _ H d d' => OMA.S_mo_450292.Pf.part4 H d d',
   fun R _ _ => OMA.S_mo_450292.Pf.witness R⟩
