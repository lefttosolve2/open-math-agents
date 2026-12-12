import OMAStatements.S_mo_339013
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct InnerProductSpace
open CategoryTheory

namespace OMA.S_mo_339013

noncomputable section

section Alg
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def RelHolds (L : ℤ → Module.End ℂ V) (c : ℂ) : Prop :=
  ∀ m n x, L m (L n x) - L n (L m x) = ((m : ℂ) - (n : ℂ)) • L (m + n) x + (centralTerm m n * c) • x

theorem desc_mem (L : ℤ → Module.End ℂ V) (v : V) (l : List ℕ) :
    descendant L v l ∈ cyclic L v :=
  Submodule.subset_span ⟨l, rfl⟩

theorem cyclic_neg_inv (L : ℤ → Module.End ℂ V) (v : V) (k : ℕ) :
    ∀ x ∈ cyclic L v, L (-(k : ℤ) - 1) x ∈ cyclic L v := by
  intro x hx
  have : cyclic L v ≤ (cyclic L v).comap (L (-(k : ℤ) - 1)) := by
    unfold cyclic
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact desc_mem L v (k :: l)
  exact this hx

theorem cyclic_inv (L : ℤ → Module.End ℂ V) (c : ℂ) (hrel : RelHolds L c) (v : V) (h : ℂ)
    (hpos : ∀ n : ℤ, 0 < n → L n v = 0) (h0 : L 0 v = h • v) :
    ∀ n, ∀ x ∈ cyclic L v, L n x ∈ cyclic L v := by
  have key : ∀ l : List ℕ, ∀ n : ℤ, L n (descendant L v l) ∈ cyclic L v := by
    intro l
    induction l with
    | nil =>
      intro n
      show L n v ∈ cyclic L v
      rcases lt_trichotomy n 0 with hn | hn | hn
      · have : n = -((-n - 1).toNat : ℤ) - 1 := by omega
        rw [this]
        exact desc_mem L v [(-n - 1).toNat]
      · subst hn; rw [h0]; exact Submodule.smul_mem _ _ (desc_mem L v [])
      · rw [hpos n hn]; exact Submodule.zero_mem _
    | cons k l ih =>
      intro n
      show L n (L (-(k : ℤ) - 1) (descendant L v l)) ∈ cyclic L v
      have e := hrel n (-(k : ℤ) - 1) (descendant L v l)
      rw [sub_eq_iff_eq_add] at e
      rw [e]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (ih _))
        (Submodule.smul_mem _ _ (desc_mem L v l))) (cyclic_neg_inv L v k _ (ih n))
  intro n x hx
  have : cyclic L v ≤ (cyclic L v).comap (L n) := by
    unfold cyclic
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact key l n
  exact this hx

def deg (l : List ℕ) : ℕ := (l.map (· + 1)).sum

theorem desc_L0 (L : ℤ → Module.End ℂ V) (c : ℂ) (hrel : RelHolds L c) (v : V) (h : ℂ)
    (h0 : L 0 v = h • v) :
    ∀ l : List ℕ, L 0 (descendant L v l) = (h + (deg l : ℂ)) • descendant L v l := by
  intro l
  induction l with
  | nil => simp [descendant, deg, h0]
  | cons k l ih =>
    show L 0 (L (-(k : ℤ) - 1) (descendant L v l)) = _
    have e := hrel 0 (-(k : ℤ) - 1) (descendant L v l)
    rw [sub_eq_iff_eq_add] at e
    have hc : centralTerm 0 (-(k : ℤ) - 1) = 0 := by
      unfold centralTerm; split_ifs <;> simp
    rw [e, ih, hc, map_smul, zero_mul, zero_smul, add_zero, zero_add, ← add_smul]
    show _ = (h + (deg (k :: l) : ℂ)) • L (-(k : ℤ) - 1) (descendant L v l)
    congr 1
    simp only [deg, List.map_cons, List.sum_cons]
    push_cast
    ring

theorem deg_eq_zero {l : List ℕ} (h : deg l = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons k l => simp [deg] at h

end Alg

section HW

theorem hw_rel (X : HighestWeightModule) : RelHolds X.L (X.c : ℂ) := X.relations

theorem inner_L_right (X : HighestWeightModule) (m : ℤ) (x y : X.V) :
    ⟪x, X.L m y⟫_ℂ = ⟪X.L (-m) x, y⟫_ℂ := by
  rw [X.adjoint, neg_neg]

theorem inner_top_desc (X : HighestWeightModule) (k : ℕ) (l : List ℕ) :
    ⟪X.topVector, descendant X.L X.topVector (k :: l)⟫_ℂ = 0 := by
  show ⟪X.topVector, X.L (-(k : ℤ) - 1) (descendant X.L X.topVector l)⟫_ℂ = 0
  rw [inner_L_right, show -(-(k : ℤ) - 1) = (k : ℤ) + 1 by ring,
    X.positive_kills _ (by omega), inner_zero_left]

/-- orthogonality to all descendants forces zero -/
theorem eq_zero_of_inner_desc (X : HighestWeightModule) (w : X.V)
    (h : ∀ l, ⟪descendant X.L X.topVector l, w⟫_ℂ = 0) : w = 0 := by
  have hall : ∀ x ∈ cyclic X.L X.topVector, ⟪x, w⟫_ℂ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact h l
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have := hall w (by rw [X.generated]; trivial)
  exact inner_self_eq_zero.mp this

theorem singular_eq (X : HighestWeightModule) (w : X.V)
    (hw : ∀ n : ℤ, 0 < n → X.L n w = 0) :
    w = (⟪X.topVector, w⟫_ℂ / ⟪X.topVector, X.topVector⟫_ℂ) • X.topVector := by
  have htop : ⟪X.topVector, X.topVector⟫_ℂ ≠ 0 := by
    rw [Ne, inner_self_eq_zero]; exact X.top_ne_zero
  set α := ⟪X.topVector, w⟫_ℂ / ⟪X.topVector, X.topVector⟫_ℂ
  rw [← sub_eq_zero]
  apply eq_zero_of_inner_desc
  intro l
  cases l with
  | nil =>
    show ⟪X.topVector, w - α • X.topVector⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right]
    simp only [α]
    field_simp
    ring
  | cons k l =>
    show ⟪X.L (-(k : ℤ) - 1) (descendant X.L X.topVector l), w - α • X.topVector⟫_ℂ = 0
    rw [X.adjoint, map_sub, map_smul, show -(-(k : ℤ) - 1) = (k : ℤ) + 1 by ring,
      hw _ (by omega), X.positive_kills _ (by omega), smul_zero, sub_zero, inner_zero_right]

theorem top_mem_of_inner (X : HighestWeightModule) (W : Submodule ℂ X.V)
    (hW : ∀ n x, x ∈ W → X.L n x ∈ W) :
    ∀ w ∈ W, ⟪X.topVector, w⟫_ℂ ≠ 0 → X.topVector ∈ W := by
  let S : ℕ → Submodule ℂ X.V := fun M =>
    Submodule.span ℂ {x | ∃ l, deg l ≤ M ∧ x = descendant X.L X.topVector l}
  have hS : ∀ w, ∃ M, w ∈ S M := by
    intro w
    have hw : w ∈ cyclic X.L X.topVector := by rw [X.generated]; trivial
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact ⟨deg l, Submodule.subset_span ⟨l, le_rfl, rfl⟩⟩
    | zero => exact ⟨0, Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨M1, h1⟩ := hx
      obtain ⟨M2, h2⟩ := hy
      have mono : ∀ {A B}, A ≤ B → S A ≤ S B := fun hAB =>
        Submodule.span_mono (fun z ⟨l, hl, e⟩ => ⟨l, hl.trans hAB, e⟩)
      exact ⟨max M1 M2, Submodule.add_mem _ (mono (le_max_left _ _) h1)
        (mono (le_max_right _ _) h2)⟩
    | smul a x _ hx =>
      obtain ⟨M, h⟩ := hx
      exact ⟨M, Submodule.smul_mem _ _ h⟩
  have hL0 := desc_L0 X.L (X.c : ℂ) (hw_rel X) X.topVector (X.h : ℂ) X.energy_top
  have step : ∀ M : ℕ, ∀ w ∈ W, w ∈ S M → ⟪X.topVector, w⟫_ℂ ≠ 0 → X.topVector ∈ W := by
    intro M
    induction M with
    | zero =>
      intro w hwW hwS hne
      have hle : S 0 ≤ Submodule.span ℂ {X.topVector} := by
        apply Submodule.span_le.mpr
        rintro _ ⟨l, hl, rfl⟩
        have : l = [] := deg_eq_zero (Nat.le_zero.mp hl)
        subst this
        exact Submodule.mem_span_singleton_self _
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hle hwS)
      have ha : a ≠ 0 := by rintro rfl; simp at hne
      have := W.smul_mem a⁻¹ hwW
      rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
    | succ M ih =>
      intro w hwW hwS hne
      set T : Module.End ℂ X.V := X.L 0 - ((X.h : ℂ) + ((M + 1 : ℕ) : ℂ)) • LinearMap.id
      have hT : S (M + 1) ≤ (S M).comap T := by
        apply Submodule.span_le.mpr
        rintro _ ⟨l, hl, rfl⟩
        show T (descendant X.L X.topVector l) ∈ S M
        simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hL0]
        rw [← sub_smul]
        rcases Nat.lt_or_ge (deg l) (M + 1) with hlt | hge
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, by omega, rfl⟩)
        · have : deg l = M + 1 := le_antisymm hl hge
          rw [this, sub_self, zero_smul]
          exact Submodule.zero_mem _
      apply ih (T w)
      · simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
        exact W.sub_mem (hW 0 w hwW) (W.smul_mem _ hwW)
      · exact hT hwS
      · simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
        rw [inner_sub_right, inner_smul_right, inner_L_right X 0, neg_zero, X.energy_top,
          inner_smul_left, Complex.conj_ofReal]
        have : (X.h : ℂ) * ⟪X.topVector, w⟫_ℂ -
            ((X.h : ℂ) + ((M + 1 : ℕ) : ℂ)) * ⟪X.topVector, w⟫_ℂ =
            -((M + 1 : ℕ) : ℂ) * ⟪X.topVector, w⟫_ℂ := by ring
        rw [this]
        exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M))) hne
  intro w hwW hne
  obtain ⟨M, hM⟩ := hS w
  exact step M w hwW hM hne

theorem irreducible (X : HighestWeightModule) : Irreducible X := by
  intro W hW
  by_cases htop : X.topVector ∈ W
  · right
    rw [eq_top_iff, ← X.generated]
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    induction l with
    | nil => exact htop
    | cons k l ih => exact hW _ _ ih
  · left
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    have h0 : ∀ w ∈ W, ⟪X.topVector, w⟫_ℂ = 0 := by
      intro w hw
      by_contra hne
      exact htop (top_mem_of_inner X W hW w hw hne)
    have hall : ∀ l : List ℕ, ∀ w ∈ W, ⟪descendant X.L X.topVector l, w⟫_ℂ = 0 := by
      intro l
      induction l with
      | nil => exact h0
      | cons k l ih =>
        intro w hw
        show ⟪X.L (-(k : ℤ) - 1) (descendant X.L X.topVector l), w⟫_ℂ = 0
        rw [X.adjoint]
        exact ih _ (hW _ _ hw)
    exact eq_zero_of_inner_desc X w (fun l => hall l w hw)

end HW

section Tensor

theorem desc_smul {V : Type*} [AddCommGroup V] [Module ℂ V] (L : ℤ → Module.End ℂ V) (a : ℂ)
    (v : V) : ∀ l, descendant L (a • v) l = a • descendant L v l
  | [] => rfl
  | k :: l => by
    show L _ (descendant L (a • v) l) = a • L _ (descendant L v l)
    rw [desc_smul L a v l, map_smul]

theorem desc_map {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (L : ℤ → Module.End ℂ V) (T : ℤ → Module.End ℂ W) (j : V →ₗ[ℂ] W)
    (hj : ∀ n x, j (L n x) = T n (j x)) (v : V) :
    ∀ l, j (descendant L v l) = descendant T (j v) l
  | [] => rfl
  | k :: l => by
    show j (L _ (descendant L v l)) = T _ (descendant T (j v) l)
    rw [hj, desc_map L T j hj v l]

theorem map_cyclic {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (L : ℤ → Module.End ℂ V) (T : ℤ → Module.End ℂ W) (j : V →ₗ[ℂ] W)
    (hj : ∀ n x, j (L n x) = T n (j x)) (v : V) :
    (cyclic L v).map j = cyclic T (j v) := by
  unfold cyclic
  rw [Submodule.map_span, ← Set.range_comp]
  congr 1
  ext x
  simp only [Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨l, rfl⟩; exact ⟨l, (desc_map L T j hj v l).symm⟩
  · rintro ⟨l, rfl⟩; exact ⟨l, desc_map L T j hj v l⟩

theorem range_eq_cyclic (A : HighestWeightModule) {U : Type*} [AddCommGroup U] [Module ℂ U]
    (T : ℤ → Module.End ℂ U) (j : A.V →ₗ[ℂ] U) (hj : ∀ n a, j (A.L n a) = T n (j a)) :
    LinearMap.range j = cyclic T (j A.topVector) := by
  rw [← map_cyclic A.L T j hj, A.generated, Submodule.map_top]

theorem tm_tmul (X Y : HighestWeightModule) (n : ℤ) (x : X.V) (y : Y.V) :
    tensorModes X Y n (x ⊗ₜ y) = X.L n x ⊗ₜ y + x ⊗ₜ Y.L n y := by
  simp [tensorModes]

theorem tm_rel (X Y : HighestWeightModule) : RelHolds (tensorModes X Y) (((X.c + Y.c : ℝ)) : ℂ) := by
  intro m n t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [tm_tmul, map_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
    have hx := X.relations m n x
    have hy := Y.relations m n y
    rw [sub_eq_iff_eq_add] at hx hy
    rw [hx, hy]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    push_cast
    module
  | add s t hs ht =>
    simp only [map_add, smul_add]
    rw [add_sub_add_comm, hs, ht]
    abel

theorem tm_adj (X Y : HighestWeightModule) (n : ℤ) (s t : X.V ⊗[ℂ] Y.V) :
    ⟪tensorModes X Y n s, t⟫_ℂ = ⟪s, tensorModes X Y (-n) t⟫_ℂ := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => rw [map_add, inner_add_left, inner_add_left, hs, hs']
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => rw [map_add, inner_add_right, inner_add_right, ht, ht']
    | tmul x' y' =>
      rw [tm_tmul, tm_tmul, inner_add_left, inner_add_right, TensorProduct.inner_tmul,
        TensorProduct.inner_tmul, TensorProduct.inner_tmul, TensorProduct.inner_tmul,
        X.adjoint, Y.adjoint]

theorem tm_top0 (X Y : HighestWeightModule) :
    tensorModes X Y 0 (X.topVector ⊗ₜ Y.topVector) =
      (((X.h + Y.h : ℝ)) : ℂ) • (X.topVector ⊗ₜ[ℂ] Y.topVector) := by
  rw [tm_tmul, X.energy_top, Y.energy_top, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
    ← add_smul]
  push_cast; rfl

def cyc (X Y : HighestWeightModule) : Submodule ℂ (X.V ⊗[ℂ] Y.V) :=
  cyclic (tensorModes X Y) (X.topVector ⊗ₜ Y.topVector)

theorem cyc_inv (X Y : HighestWeightModule) (n : ℤ) :
    ∀ x ∈ cyc X Y, tensorModes X Y n x ∈ cyc X Y := by
  apply cyclic_inv _ _ (tm_rel X Y) _ (((X.h + Y.h : ℝ)) : ℂ)
  · intro n hn
    rw [tm_tmul, X.positive_kills n hn, Y.positive_kills n hn, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero]
  · exact tm_top0 X Y

theorem tmul_top_ne (X Y : HighestWeightModule) : X.topVector ⊗ₜ[ℂ] Y.topVector ≠ 0 := by
  intro h
  have := congrArg (fun t => ⟪t, t⟫_ℂ) h
  simp only [TensorProduct.inner_tmul, inner_zero_left] at this
  rcases mul_eq_zero.mp this with h1 | h1
  · exact X.top_ne_zero (inner_self_eq_zero.mp h1)
  · exact Y.top_ne_zero (inner_self_eq_zero.mp h1)

def tObj (X Y : HighestWeightModule) : HighestWeightModule where
  V := ↥(cyc X Y)
  normed := inferInstance
  innerSpace := inferInstance
  L n := (tensorModes X Y n).restrict (cyc_inv X Y n)
  c := X.c + Y.c
  relations := by
    intro m n x
    apply Subtype.ext
    exact tm_rel X Y m n x.1
  adjoint := by
    intro n x y
    exact tm_adj X Y n x.1 y.1
  h := X.h + Y.h
  topVector := ⟨X.topVector ⊗ₜ Y.topVector, desc_mem _ _ []⟩
  top_ne_zero := by
    intro h
    exact tmul_top_ne X Y (congrArg Subtype.val h)
  positive_kills := by
    intro n hn
    apply Subtype.ext
    show tensorModes X Y n (X.topVector ⊗ₜ Y.topVector) = 0
    rw [tm_tmul, X.positive_kills n hn, Y.positive_kills n hn, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero]
  energy_top := by
    apply Subtype.ext
    show tensorModes X Y 0 (X.topVector ⊗ₜ Y.topVector) = _
    rw [tm_top0]
    rfl
  generated := by
    apply Submodule.map_injective_of_injective (cyc X Y).subtype_injective
    rw [Submodule.map_top, Submodule.range_subtype]
    exact map_cyclic _ (tensorModes X Y) (cyc X Y).subtype (fun n x => rfl) _

end Tensor

section Cat

theorem intertwiner_desc {X Y : HighestWeightModule} (f : X ⟶ Y) (x : X.V) :
    ∀ l, f.linear (descendant X.L x l) = descendant Y.L (f.linear x) l :=
  desc_map X.L Y.L f.linear f.modes x

theorem iext {X Y : HighestWeightModule} :
    ∀ (f g : Intertwiner X Y), f.linear = g.linear → f = g
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

theorem hom_ext' {X Y : HighestWeightModule} {f g : X ⟶ Y}
    (h : f.linear X.topVector = g.linear X.topVector) : f = g := by
  have hl : f.linear = g.linear := by
    apply LinearMap.ext_on_range X.generated
    intro l
    rw [intertwiner_desc, intertwiner_desc, h]
  exact iext f g hl

def sig {X Y : HighestWeightModule} (f : X ⟶ Y) : ℂ :=
  ⟪Y.topVector, f.linear X.topVector⟫_ℂ / ⟪Y.topVector, Y.topVector⟫_ℂ

theorem hom_top {X Y : HighestWeightModule} (f : X ⟶ Y) :
    f.linear X.topVector = sig f • Y.topVector :=
  singular_eq Y _ (fun n hn => by rw [← f.modes, X.positive_kills n hn, map_zero])

theorem sig_eq {X Y : HighestWeightModule} (f : X ⟶ Y) (s : ℂ)
    (h : f.linear X.topVector = s • Y.topVector) : sig f = s := by
  have htop : ⟪Y.topVector, Y.topVector⟫_ℂ ≠ 0 := by
    rw [Ne, inner_self_eq_zero]; exact Y.top_ne_zero
  unfold sig
  rw [h, inner_smul_right]
  field_simp

theorem hom_ext_sig {X Y : HighestWeightModule} {f g : X ⟶ Y} (h : sig f = sig g) : f = g :=
  hom_ext' (by rw [hom_top, hom_top, h])

theorem sig_comp {X Y Z : HighestWeightModule} (f : X ⟶ Y) (g : Y ⟶ Z) :
    sig (f ≫ g) = sig f * sig g := by
  apply sig_eq
  show g.linear (f.linear X.topVector) = _
  rw [hom_top f, map_smul, hom_top g, smul_smul]

theorem sig_id (X : HighestWeightModule) : sig (𝟙 X) = 1 := by
  apply sig_eq
  show X.topVector = _
  rw [one_smul]

/-- Unit object. -/
def unitObj : HighestWeightModule where
  V := ℂ
  normed := inferInstance
  innerSpace := inferInstance
  L _ := 0
  c := 0
  relations := by intro m n x; simp
  adjoint := by intro n x y; simp
  h := 0
  topVector := 1
  top_ne_zero := one_ne_zero
  positive_kills := by intro n _; rfl
  energy_top := by simp
  generated := by
    rw [eq_top_iff]
    intro x _
    have : x = x • (1 : ℂ) := by simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl⟩)

theorem center_smul {X Y : HighestWeightModule} (f : X ⟶ Y) (x : X.V) :
    (X.c : ℂ) • f.linear x = (Y.c : ℂ) • f.linear x := by
  rw [← map_smul, f.center]

theorem map_tm {X X' Y Y' : HighestWeightModule} (f : X ⟶ X') (g : Y ⟶ Y') (n : ℤ)
    (t : X.V ⊗[ℂ] Y.V) :
    TensorProduct.map f.linear g.linear (tensorModes X Y n t) =
      tensorModes X' Y' n (TensorProduct.map f.linear g.linear t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x y =>
    rw [tm_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      tm_tmul, f.modes, g.modes]

theorem map_cyc {X X' Y Y' : HighestWeightModule} (f : X ⟶ X') (g : Y ⟶ Y') :
    ∀ t ∈ cyc X Y, TensorProduct.map f.linear g.linear t ∈ cyc X' Y' := by
  intro t ht
  have h1 := map_cyclic (tensorModes X Y) (tensorModes X' Y') (TensorProduct.map f.linear g.linear)
    (map_tm f g) (X.topVector ⊗ₜ Y.topVector)
  have hmem : TensorProduct.map f.linear g.linear t ∈
      (cyc X Y).map (TensorProduct.map f.linear g.linear) := Submodule.mem_map_of_mem ht
  unfold cyc at hmem
  rw [h1, TensorProduct.map_tmul, hom_top f, hom_top g, TensorProduct.smul_tmul_smul] at hmem
  unfold cyc
  unfold cyclic at hmem ⊢
  revert hmem
  apply Submodule.span_le.mpr
  rintro _ ⟨l, rfl⟩
  rw [desc_smul]
  exact Submodule.smul_mem _ _ (desc_mem _ _ l)

def tHom {X X' Y Y' : HighestWeightModule} (f : X ⟶ X') (g : Y ⟶ Y') : tObj X Y ⟶ tObj X' Y' where
  linear := (TensorProduct.map f.linear g.linear).restrict (map_cyc f g)
  modes := by
    intro n x
    apply Subtype.ext
    exact map_tm f g n x.1
  center := by
    intro x
    apply Subtype.ext
    show TensorProduct.map f.linear g.linear ((((X.c + Y.c : ℝ)) : ℂ) • x.1) =
      (((X'.c + Y'.c : ℝ)) : ℂ) • TensorProduct.map f.linear g.linear x.1
    rw [map_smul]
    push_cast
    rw [add_smul, add_smul]
    congr 1
    · induction x.1 using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => rw [map_add, smul_add, smul_add, hs, ht]
      | tmul a b =>
        rw [TensorProduct.map_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          center_smul]
    · induction x.1 using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => rw [map_add, smul_add, smul_add, hs, ht]
      | tmul a b =>
        rw [TensorProduct.map_tmul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul,
          center_smul]

theorem sig_tHom {X X' Y Y' : HighestWeightModule} (f : X ⟶ X') (g : Y ⟶ Y') :
    sig (tHom f g) = sig f * sig g := by
  apply sig_eq
  apply Subtype.ext
  show TensorProduct.map f.linear g.linear (X.topVector ⊗ₜ Y.topVector) =
    (sig f * sig g) • (X'.topVector ⊗ₜ Y'.topVector)
  rw [TensorProduct.map_tmul, hom_top f, hom_top g, TensorProduct.smul_tmul_smul]

def realize (A B : HighestWeightModule) {U : Type*} [AddCommGroup U] [Module ℂ U]
    (T : ℤ → Module.End ℂ U) (j : A.V →ₗ[ℂ] U) (k : B.V →ₗ[ℂ] U)
    (hj : ∀ n a, j (A.L n a) = T n (j a)) (hk : ∀ n b, k (B.L n b) = T n (k b))
    (hinj : Function.Injective k) (htop : j A.topVector = k B.topVector) (hc : A.c = B.c) :
    A ⟶ B where
  linear := (LinearEquiv.ofInjective k hinj).symm.toLinearMap ∘ₗ
    j.codRestrict (LinearMap.range k) (fun a => by
      rw [range_eq_cyclic B T k hk, ← htop, ← range_eq_cyclic A T j hj]
      exact LinearMap.mem_range_self j a)
  modes := by
    intro n x
    apply hinj
    have key : ∀ a, k ((LinearEquiv.ofInjective k hinj).symm
        (j.codRestrict (LinearMap.range k) (fun a => by
          rw [range_eq_cyclic B T k hk, ← htop, ← range_eq_cyclic A T j hj]
          exact LinearMap.mem_range_self j a) a)) = j a := by
      intro a
      exact congrArg Subtype.val ((LinearEquiv.ofInjective k hinj).apply_symm_apply _)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [key, hk, key, hj]
  center := by
    intro x
    rw [map_smul, hc]

theorem realize_key (A B : HighestWeightModule) {U : Type*} [AddCommGroup U] [Module ℂ U]
    (T : ℤ → Module.End ℂ U) (j : A.V →ₗ[ℂ] U) (k : B.V →ₗ[ℂ] U)
    (hj : ∀ n a, j (A.L n a) = T n (j a)) (hk : ∀ n b, k (B.L n b) = T n (k b))
    (hinj : Function.Injective k) (htop : j A.topVector = k B.topVector) (hc : A.c = B.c)
    (a : A.V) : k ((realize A B T j k hj hk hinj htop hc).linear a) = j a :=
  congrArg Subtype.val ((LinearEquiv.ofInjective k hinj).apply_symm_apply _)

theorem sig_realize (A B : HighestWeightModule) {U : Type*} [AddCommGroup U] [Module ℂ U]
    (T : ℤ → Module.End ℂ U) (j : A.V →ₗ[ℂ] U) (k : B.V →ₗ[ℂ] U)
    (hj : ∀ n a, j (A.L n a) = T n (j a)) (hk : ∀ n b, k (B.L n b) = T n (k b))
    (hinj : Function.Injective k) (htop : j A.topVector = k B.topVector) (hc : A.c = B.c) :
    sig (realize A B T j k hj hk hinj htop hc) = 1 := by
  apply sig_eq
  rw [one_smul]
  apply hinj
  rw [realize_key, htop]

def mkIso (A B : HighestWeightModule) {U : Type*} [AddCommGroup U] [Module ℂ U]
    (T : ℤ → Module.End ℂ U) (j : A.V →ₗ[ℂ] U) (k : B.V →ₗ[ℂ] U)
    (hj : ∀ n a, j (A.L n a) = T n (j a)) (hk : ∀ n b, k (B.L n b) = T n (k b))
    (hjinj : Function.Injective j) (hkinj : Function.Injective k)
    (htop : j A.topVector = k B.topVector) (hc : A.c = B.c) : A ≅ B where
  hom := realize A B T j k hj hk hkinj htop hc
  inv := realize B A T k j hk hj hjinj htop.symm hc.symm
  hom_inv_id := hom_ext_sig (by rw [sig_comp, sig_realize, sig_realize, sig_id, one_mul])
  inv_hom_id := hom_ext_sig (by rw [sig_comp, sig_realize, sig_realize, sig_id, one_mul])

theorem sig_mkIso_hom (A B : HighestWeightModule) {U : Type*} [AddCommGroup U] [Module ℂ U]
    (T : ℤ → Module.End ℂ U) (j : A.V →ₗ[ℂ] U) (k : B.V →ₗ[ℂ] U)
    (hj : ∀ n a, j (A.L n a) = T n (j a)) (hk : ∀ n b, k (B.L n b) = T n (k b))
    (hjinj : Function.Injective j) (hkinj : Function.Injective k)
    (htop : j A.topVector = k B.topVector) (hc : A.c = B.c) :
    sig (mkIso A B T j k hj hk hjinj hkinj htop hc).hom = 1 :=
  sig_realize A B T j k hj hk hkinj htop hc

theorem sig_mkIso_inv (A B : HighestWeightModule) {U : Type*} [AddCommGroup U] [Module ℂ U]
    (T : ℤ → Module.End ℂ U) (j : A.V →ₗ[ℂ] U) (k : B.V →ₗ[ℂ] U)
    (hj : ∀ n a, j (A.L n a) = T n (j a)) (hk : ∀ n b, k (B.L n b) = T n (k b))
    (hjinj : Function.Injective j) (hkinj : Function.Injective k)
    (htop : j A.topVector = k B.topVector) (hc : A.c = B.c) :
    sig (mkIso A B T j k hj hk hjinj hkinj htop hc).inv = 1 :=
  sig_realize B A T k j hk hj hjinj htop.symm hc.symm

def T3 (X Y W : HighestWeightModule) (n : ℤ) : Module.End ℂ (X.V ⊗[ℂ] (Y.V ⊗[ℂ] W.V)) :=
  (X.L n).rTensor _ + (tensorModes Y W n).lTensor X.V

def subT (X Y : HighestWeightModule) : (tObj X Y).V →ₗ[ℂ] X.V ⊗[ℂ] Y.V := (cyc X Y).subtype

theorem subT_L (X Y : HighestWeightModule) (n : ℤ) (z : (tObj X Y).V) :
    subT X Y ((tObj X Y).L n z) = tensorModes X Y n (subT X Y z) := rfl

theorem subT_inj (X Y : HighestWeightModule) : Function.Injective (subT X Y) :=
  Subtype.val_injective

def jA (X Y W : HighestWeightModule) : (tObj (tObj X Y) W).V →ₗ[ℂ] X.V ⊗[ℂ] (Y.V ⊗[ℂ] W.V) :=
  (TensorProduct.assoc ℂ X.V Y.V W.V).toLinearMap ∘ₗ ((subT X Y).rTensor W.V) ∘ₗ
    (subT (tObj X Y) W)

def kB (X Y W : HighestWeightModule) : (tObj X (tObj Y W)).V →ₗ[ℂ] X.V ⊗[ℂ] (Y.V ⊗[ℂ] W.V) :=
  ((subT Y W).lTensor X.V) ∘ₗ (subT X (tObj Y W))

theorem jA_aux (X Y W : HighestWeightModule) (n : ℤ) (w : W.V) (s : X.V ⊗[ℂ] Y.V) :
    (TensorProduct.assoc ℂ X.V Y.V W.V) (tensorModes X Y n s ⊗ₜ w) +
      (TensorProduct.assoc ℂ X.V Y.V W.V) (s ⊗ₜ W.L n w) =
      T3 X Y W n ((TensorProduct.assoc ℂ X.V Y.V W.V) (s ⊗ₜ w)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    simp only [map_add, TensorProduct.add_tmul] at hs ht ⊢
    rw [← hs, ← ht]; abel
  | tmul x y =>
    simp only [tm_tmul, TensorProduct.add_tmul, map_add, TensorProduct.assoc_tmul, T3,
      LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.tmul_add]
    abel

theorem jA_modes (X Y W : HighestWeightModule) (n : ℤ) (a : (tObj (tObj X Y) W).V) :
    jA X Y W ((tObj (tObj X Y) W).L n a) = T3 X Y W n (jA X Y W a) := by
  simp only [jA, LinearMap.comp_apply, LinearEquiv.coe_coe, subT_L]
  generalize subT (tObj X Y) W a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul z w =>
    rw [tm_tmul, map_add, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul, subT_L]
    exact jA_aux X Y W n w _

theorem kB_modes (X Y W : HighestWeightModule) (n : ℤ) (b : (tObj X (tObj Y W)).V) :
    kB X Y W ((tObj X (tObj Y W)).L n b) = T3 X Y W n (kB X Y W b) := by
  simp only [kB, LinearMap.comp_apply, subT_L]
  generalize subT X (tObj Y W) b = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x z =>
    rw [tm_tmul]
    simp only [T3, map_add, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      subT_L]

theorem jA_inj (X Y W : HighestWeightModule) : Function.Injective (jA X Y W) := by
  unfold jA
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe]
  exact (TensorProduct.assoc ℂ X.V Y.V W.V).injective.comp
    ((Module.Flat.rTensor_preserves_injective_linearMap _ (subT_inj X Y)).comp
      (subT_inj _ _))

theorem kB_inj (X Y W : HighestWeightModule) : Function.Injective (kB X Y W) := by
  unfold kB
  simp only [LinearMap.coe_comp]
  exact (Module.Flat.lTensor_preserves_injective_linearMap _ (subT_inj Y W)).comp
    (subT_inj _ _)

def assocIso (X Y W : HighestWeightModule) : tObj (tObj X Y) W ≅ tObj X (tObj Y W) :=
  mkIso _ _ (T3 X Y W) (jA X Y W) (kB X Y W) (jA_modes X Y W) (kB_modes X Y W)
    (jA_inj X Y W) (kB_inj X Y W) rfl (add_assoc _ _ _)

theorem unitObj_L (n : ℤ) : unitObj.L n = 0 := rfl

theorem mk_inj (A B : HighestWeightModule) (a : A.V) (ha : a ≠ 0) :
    Function.Injective (TensorProduct.mk ℂ A.V B.V a) := by
  intro x y h
  rw [← sub_eq_zero]
  have h2 : a ⊗ₜ[ℂ] (x - y) = 0 := by
    rw [TensorProduct.tmul_sub]; exact sub_eq_zero.mpr h
  have := congrArg (fun t => ⟪t, t⟫_ℂ) h2
  simp only [TensorProduct.inner_tmul, inner_zero_left] at this
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd (inner_self_eq_zero.mp h1) ha
  · exact inner_self_eq_zero.mp h1

theorem mk_flip_inj (A B : HighestWeightModule) (b : B.V) (hb : b ≠ 0) :
    Function.Injective ((TensorProduct.mk ℂ A.V B.V).flip b) := by
  intro x y h
  rw [← sub_eq_zero]
  have h2 : (x - y) ⊗ₜ[ℂ] b = 0 := by
    rw [TensorProduct.sub_tmul]; exact sub_eq_zero.mpr h
  have := congrArg (fun t => ⟪t, t⟫_ℂ) h2
  simp only [TensorProduct.inner_tmul, inner_zero_left] at this
  rcases mul_eq_zero.mp this with h1 | h1
  · exact inner_self_eq_zero.mp h1
  · exact absurd (inner_self_eq_zero.mp h1) hb

def lIso (X : HighestWeightModule) : tObj unitObj X ≅ X :=
  mkIso _ _ (tensorModes unitObj X) (subT unitObj X)
    (TensorProduct.mk ℂ unitObj.V X.V unitObj.topVector) (fun _ _ => rfl)
    (fun n b => by
      rw [TensorProduct.mk_apply, TensorProduct.mk_apply, tm_tmul, unitObj_L,
        LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add])
    (subT_inj _ _) (mk_inj _ _ _ unitObj.top_ne_zero) rfl (zero_add _)

def rIso (X : HighestWeightModule) : tObj X unitObj ≅ X :=
  mkIso _ _ (tensorModes X unitObj) (subT X unitObj)
    ((TensorProduct.mk ℂ X.V unitObj.V).flip unitObj.topVector) (fun _ _ => rfl)
    (fun n b => by
      rw [LinearMap.flip_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
        TensorProduct.mk_apply, tm_tmul, unitObj_L,
        LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero])
    (subT_inj _ _) (mk_flip_inj _ _ _ unitObj.top_ne_zero) rfl (add_zero _)

instance mstruct : MonoidalCategoryStruct HighestWeightModule where
  tensorObj := tObj
  whiskerLeft X _ _ g := tHom (𝟙 X) g
  whiskerRight f Y := tHom f (𝟙 Y)
  tensorHom f g := tHom f g
  tensorUnit := unitObj
  associator := assocIso
  leftUnitor := lIso
  rightUnitor := rIso

open MonoidalCategory

theorem s_tensorHom {X X' Y Y' : HighestWeightModule} (f : X ⟶ X') (g : Y ⟶ Y') :
    sig (f ⊗ₘ g) = sig f * sig g := sig_tHom f g
theorem s_wl (X : HighestWeightModule) {Y Y' : HighestWeightModule} (g : Y ⟶ Y') :
    sig (X ◁ g) = sig g := by
  show sig (tHom (𝟙 X) g) = _; rw [sig_tHom, sig_id, one_mul]
theorem s_wr {X X' : HighestWeightModule} (f : X ⟶ X') (Y : HighestWeightModule) :
    sig (f ▷ Y) = sig f := by
  show sig (tHom f (𝟙 Y)) = _; rw [sig_tHom, sig_id, mul_one]
theorem s_ah (X Y W : HighestWeightModule) : sig (α_ X Y W).hom = 1 := sig_mkIso_hom ..
theorem s_ai (X Y W : HighestWeightModule) : sig (α_ X Y W).inv = 1 := sig_mkIso_inv ..
theorem s_lh (X : HighestWeightModule) : sig (λ_ X).hom = 1 := sig_mkIso_hom ..
theorem s_li (X : HighestWeightModule) : sig (λ_ X).inv = 1 := sig_mkIso_inv ..
theorem s_rh (X : HighestWeightModule) : sig (ρ_ X).hom = 1 := sig_mkIso_hom ..
theorem s_ri (X : HighestWeightModule) : sig (ρ_ X).inv = 1 := sig_mkIso_inv ..

instance mcat : MonoidalCategory HighestWeightModule where
  tensorHom_def f g := hom_ext_sig (by
    simp only [sig_comp, s_tensorHom, s_wl, s_wr])
  id_tensorHom_id X Y := hom_ext_sig (by simp only [s_tensorHom, sig_id, mul_one])
  tensorHom_comp_tensorHom f g h k := hom_ext_sig (by
    simp only [sig_comp, s_tensorHom]; ring)
  whiskerLeft_id X Y := hom_ext_sig (by simp only [s_wl, sig_id])
  id_whiskerRight X Y := hom_ext_sig (by simp only [s_wr, sig_id])
  associator_naturality f g h := hom_ext_sig (by
    simp only [sig_comp, s_tensorHom, s_ah]; ring)
  leftUnitor_naturality f := hom_ext_sig (by
    simp only [sig_comp, s_wl, s_lh]; ring)
  rightUnitor_naturality f := hom_ext_sig (by
    simp only [sig_comp, s_wr, s_rh]; ring)
  pentagon W X Y Z := hom_ext_sig (by
    simp only [sig_comp, s_wl, s_wr, s_ah, mul_one])
  triangle X Y := hom_ext_sig (by
    simp only [sig_comp, s_wl, s_wr, s_ah, s_lh, s_rh, mul_one])

end Cat

end

end OMA.S_mo_339013

open OMA.S_mo_339013 in
theorem OMA.solution : type_of% @OMA.S_mo_339013.main := by
  refine ⟨irreducible, mcat, fun X Y => subT X Y, ?_, ?_, ?_⟩
  · intro X Y
    refine ⟨subT_inj X Y, rfl, fun n z => rfl, ?_, rfl, rfl⟩
    exact Submodule.range_subtype _
  · intro X X' Y Y' f g z
    rfl
  · exact ⟨rfl, rfl, fun n => rfl⟩
