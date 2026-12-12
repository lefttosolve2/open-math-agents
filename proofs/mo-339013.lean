import OMAStatements.S_mo_339013

open scoped TensorProduct InnerProductSpace
open CategoryTheory

namespace OMA.S_mo_339013

noncomputable section

-- Commuting a mode past the first lowering operator proves invariance of the descendant span.
private theorem stable_descendants (D : ModuleData) (v : D.V)
    (h : ℝ) (hv : D.L 0 v = (h : ℂ) • v)
    (hp : ∀ n : ℤ, 0 < n → D.L n v = 0) :
    ∀ (n : ℤ) (x : D.V), x ∈ cyclic D.L v → D.L n x ∈ cyclic D.L v := by
  let W := cyclic D.L v
  have neg (k : ℕ) (x : D.V) (hx : x ∈ W) :
      D.L (-(k : ℤ) - 1) x ∈ W := by
    change x ∈ Submodule.span ℂ (Set.range (descendant D.L v)) at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      exact Submodule.subset_span ⟨k :: w, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using W.add_mem hx hy
    | smul a x _ hx => simpa only [map_smul] using W.smul_mem a hx
  have word (w : List ℕ) (n : ℤ) : D.L n (descendant D.L v w) ∈ W := by
    induction w generalizing n with
    | nil =>
      change D.L n v ∈ W
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · let k := Int.toNat (-n - 1)
        have hk : n = -(k : ℤ) - 1 := by
          dsimp [k]
          rw [Int.toNat_of_nonneg (by omega)]
          omega
        rw [hk]
        exact neg k v (Submodule.subset_span ⟨[], rfl⟩)
      · rw [hv]
        exact W.smul_mem _ (Submodule.subset_span ⟨[], rfl⟩)
      · rw [hp n hn]
        exact W.zero_mem
    | cons k w ih =>
      let j : ℤ := -(k : ℤ) - 1
      let x := descendant D.L v w
      change D.L n (D.L j x) ∈ W
      have step := eq_add_of_sub_eq (D.relations n j x)
      rw [step]
      exact W.add_mem (W.add_mem (W.smul_mem _ (ih (n + j)))
        (W.smul_mem _ (Submodule.subset_span ⟨w, rfl⟩))) (neg k _ (ih n))
  intro n x hx
  change x ∈ Submodule.span ℂ (Set.range (descendant D.L v)) at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    exact word w n
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using W.add_mem hx hy
  | smul a x _ hx => simpa only [map_smul] using W.smul_mem a hx

private def degree : List ℕ → ℕ
  | [] => 0
  | k :: w => k + 1 + degree w

private theorem energy_word (X : HighestWeightModule) (w : List ℕ) :
    X.L 0 (descendant X.L X.topVector w) =
      ((X.h : ℂ) + (degree w : ℂ)) • descendant X.L X.topVector w := by
  induction w with
  | nil => simpa [degree, descendant] using X.energy_top
  | cons k w ih =>
    let j : ℤ := -(k : ℤ) - 1
    let x := descendant X.L X.topVector w
    change X.L 0 (X.L j x) = ((X.h : ℂ) + (degree (k :: w) : ℂ)) • X.L j x
    have rel := eq_add_of_sub_eq (X.relations 0 j x)
    simp [centralTerm, show j ≠ 0 by dsimp [j]; omega] at rel
    rw [rel]
    change _ + X.L j (X.L 0 x) = _
    rw [show X.L 0 x = ((X.h : ℂ) + (degree w : ℂ)) • x from ih, map_smul,
      ← neg_smul, ← add_smul]
    congr 1
    simp [j, degree]
    ring

-- The polynomial in the energy operator fixes the top level and kills levels 1 through n.
private def separate (X : HighestWeightModule) : ℕ → X.V →ₗ[ℂ] X.V
  | 0 => LinearMap.id
  | n + 1 =>
    (-(n + 1 : ℂ)⁻¹) •
      (X.L 0 - ((X.h : ℂ) + (n + 1 : ℂ)) • LinearMap.id).comp (separate X n)

private theorem separate_word (X : HighestWeightModule) (m : ℕ) (w : List ℕ)
    (hm : degree w ≤ m) :
    separate X m (descendant X.L X.topVector w) =
      if w = [] then X.topVector else 0 := by
  induction m with
  | zero =>
    cases w with
    | nil => rfl
    | cons k w => simp [degree] at hm
  | succ m ih =>
    let x := descendant X.L X.topVector w
    change separate X (m + 1) x = _
    by_cases hmw : degree w ≤ m
    · rw [separate, LinearMap.smul_apply, LinearMap.comp_apply,
        show separate X m x = _ from ih hmw]
      split
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, X.energy_top]
        rw [← sub_smul, smul_smul]
        have hn : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        have he : -((m + 1 : ℂ)⁻¹) * ((X.h : ℂ) - ((X.h : ℂ) + (m + 1 : ℂ))) = 1 := by
          field_simp
          ring
        rw [he, one_smul]
      · simp
    · have hd : degree w = m + 1 := by omega
      have hw : w ≠ [] := by intro h; simp [h, degree] at hd
      rw [if_neg hw, separate, LinearMap.smul_apply, LinearMap.comp_apply]
      suffices ∃ a : ℂ, separate X m x = a • x by
        obtain ⟨a, ha⟩ := this
        rw [ha]
        have hx := energy_word X w
        change X.L 0 x = ((X.h : ℂ) + (degree w : ℂ)) • x at hx
        simp [hx, hd]
      generalize m = q
      induction q with
      | zero => exact ⟨1, by simp [separate]⟩
      | succ q iq =>
        obtain ⟨a, ha⟩ := iq
        have hx := energy_word X w
        change X.L 0 x = ((X.h : ℂ) + (degree w : ℂ)) • x at hx
        refine ⟨-((q + 1 : ℂ)⁻¹) *
          (a * ((X.h : ℂ) + degree w - ((X.h : ℂ) + (q + 1 : ℂ)))), ?_⟩
        simp only [separate, LinearMap.smul_apply, LinearMap.comp_apply, ha,
          LinearMap.sub_apply, LinearMap.id_apply, map_smul, hx, smul_smul, ← sub_smul]

private theorem separate_inner (X : HighestWeightModule) (m : ℕ) (x : X.V) :
    ⟪X.topVector, separate X m x⟫_ℂ = ⟪X.topVector, x⟫_ℂ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [separate, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, inner_smul_right, inner_sub_right]
    have had := X.adjoint 0 X.topVector (separate X m x)
    rw [neg_zero, X.energy_top, inner_smul_left, Complex.conj_ofReal] at had
    rw [← had]
    have hn : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [ih]
    field_simp
    ring

private theorem separate_mem (X : HighestWeightModule) (W : Submodule ℂ X.V)
    (hs : ∀ n x, x ∈ W → X.L n x ∈ W) (m : ℕ) {x : X.V} (hx : x ∈ W) :
    separate X m x ∈ W := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    exact W.smul_mem _ (W.sub_mem (hs 0 _ ih) (W.smul_mem _ ih))

private theorem separate_into_line (X : HighestWeightModule) (x : X.V) :
    ∃ N : ℕ, ∀ m ≥ N, separate X m x ∈ ℂ ∙ X.topVector := by
  have hx : x ∈ cyclic X.L X.topVector := by rw [X.generated]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    refine ⟨degree w, fun m hm => ?_⟩
    rw [separate_word X m w hm]
    split
    · exact Submodule.mem_span_singleton_self _
    · exact Submodule.zero_mem _
  | zero => exact ⟨0, fun m _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨max a b, fun m hm => ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (ha m (le_trans (le_max_left _ _) hm))
      (hb m (le_trans (le_max_right _ _) hm))
  | smul a x _ hx =>
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, fun n hn => by rw [map_smul]; exact Submodule.smul_mem _ _ (hm n hn)⟩

private theorem inner_zero_of_words (X : HighestWeightModule) (x : X.V)
    (hz : ∀ w, ⟪descendant X.L X.topVector w, x⟫_ℂ = 0) : x = 0 := by
  have hx : x ∈ cyclic X.L X.topVector := by rw [X.generated]; trivial
  have hall : ∀ y ∈ cyclic X.L X.topVector, ⟪y, x⟫_ℂ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨w, rfl⟩ := hy; exact hz w
    | zero => simp
    | add y z _ _ hy hz => simp [hy, hz]
    | smul a y _ hy => simp [hy]
  exact inner_self_eq_zero.mp (hall x hx)

private theorem irreducible (X : HighestWeightModule) : Irreducible X := by
  intro W hW
  by_cases hv : X.topVector ∈ W
  · right
    apply le_antisymm le_top
    rw [← X.generated]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    induction w with
    | nil => exact hv
    | cons k w ih => exact hW _ _ ih
  · left
    have htop : ∀ x ∈ W, ⟪X.topVector, x⟫_ℂ = 0 := by
      intro x hx
      obtain ⟨N, hN⟩ := separate_into_line X x
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hN N le_rfl)
      have hmem := separate_mem X W hW N hx
      rw [← ha] at hmem
      have haz : a = 0 := by
        by_contra hn
        apply hv
        simpa [smul_smul, hn] using W.smul_mem a⁻¹ hmem
      rw [haz, zero_smul] at ha
      rw [← separate_inner X N x, ← ha, inner_zero_right]
    have hword : ∀ w x, x ∈ W → ⟪descendant X.L X.topVector w, x⟫_ℂ = 0 := by
      intro w
      induction w with
      | nil => exact htop
      | cons k w ih =>
        intro x hx
        rw [descendant, X.adjoint]
        exact ih _ (hW _ _ hx)
    exact le_antisymm (fun x hx => by simpa using inner_zero_of_words X x (fun w => hword w x hx)) bot_le

private theorem map_word {V U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (A : ℤ → Module.End ℂ V) (B : ℤ → Module.End ℂ U)
    (f : V →ₗ[ℂ] U) (hf : ∀ n x, f (A n x) = B n (f x)) (v : V) (w : List ℕ) :
    f (descendant A v w) = descendant B (f v) w := by
  induction w with
  | nil => rfl
  | cons k w ih => rw [descendant, descendant, hf, ih]

private theorem map_cyclic {V U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (A : ℤ → Module.End ℂ V) (B : ℤ → Module.End ℂ U)
    (f : V →ₗ[ℂ] U) (hf : ∀ n x, f (A n x) = B n (f x)) (v : V) :
    (cyclic A v).map f = cyclic B (f v) := by
  rw [cyclic, Submodule.map_span, cyclic]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, (map_word A B f hf v w).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨w, rfl⟩, map_word A B f hf v w⟩

private def restrictHighest (D : ModuleData) (v : D.V) (h : ℝ) (hne : v ≠ 0)
    (hv : D.L 0 v = (h : ℂ) • v) (hp : ∀ n : ℤ, 0 < n → D.L n v = 0) :
    HighestWeightModule := by
  let W := cyclic D.L v
  have vW : v ∈ W := Submodule.subset_span ⟨[], rfl⟩
  have stab := stable_descendants D v h hv hp
  let L : ℤ → Module.End ℂ W := fun n => (D.L n).restrict (stab n)
  let w : W := ⟨v, vW⟩
  have hL : ∀ n (x : W), W.subtype (L n x) = D.L n (W.subtype x) := fun _ _ => rfl
  refine {
    V := W
    L := L
    c := D.c
    relations := ?_
    adjoint := ?_
    h := h
    topVector := w
    top_ne_zero := ?_
    positive_kills := ?_
    energy_top := ?_
    generated := ?_ }
  · intro m n x
    apply Subtype.ext
    exact D.relations m n x
  · intro n x y
    exact D.adjoint n x y
  · intro he
    exact hne (congrArg W.subtype he)
  · intro n hn
    apply Subtype.ext
    exact hp n hn
  · apply Subtype.ext
    exact hv
  · have hm := map_cyclic L D.L W.subtype hL w
    have ht : (⊤ : Submodule ℂ W).map W.subtype = W := by simp
    exact (Submodule.map_injective_of_injective W.injective_subtype) (hm.trans ht.symm)

@[simp] private theorem tensor_mode_tmul (X Y : HighestWeightModule) (n : ℤ) (x : X.V) (y : Y.V) :
    tensorModes X Y n (x ⊗ₜ[ℂ] y) = X.L n x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] Y.L n y := rfl

private def tensorData (X Y : HighestWeightModule) : ModuleData where
  V := X.V ⊗[ℂ] Y.V
  L := tensorModes X Y
  c := X.c + Y.c
  relations m n z := by
    let A := tensorModes X Y
    have eq : (A m).comp (A n) - (A n).comp (A m) =
        ((m : ℂ) - (n : ℂ)) • A (m + n) + (centralTerm m n * ((X.c + Y.c : ℝ) : ℂ)) • LinearMap.id := by
      apply TensorProduct.ext'
      intro x y
      change A m (A n (x ⊗ₜ[ℂ] y)) - A n (A m (x ⊗ₜ[ℂ] y)) = _
      calc
        _ = (X.L m (X.L n x) - X.L n (X.L m x)) ⊗ₜ[ℂ] y +
            x ⊗ₜ[ℂ] (Y.L m (Y.L n y) - Y.L n (Y.L m y)) := by
              simp only [A, tensor_mode_tmul, map_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
              abel
        _ = _ := by
          rw [X.relations, Y.relations]
          simp only [A, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
            tensor_mode_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
            TensorProduct.smul_tmul', TensorProduct.tmul_smul, Complex.ofReal_add, mul_add,
            smul_add, add_smul]
          abel
    exact congrArg (fun f : Module.End ℂ (X.V ⊗[ℂ] Y.V) => f z) eq
  adjoint n z w := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp [X.adjoint, Y.adjoint]
      | add w w' hw hw' =>
        simp only [map_add, inner_add_right, hw, hw']
    | add z z' hz hz' =>
      simp only [map_add, inner_add_left, hz, hz']

private def tensorObj (X Y : HighestWeightModule) : HighestWeightModule :=
  restrictHighest (tensorData X Y) (X.topVector ⊗ₜ[ℂ] Y.topVector) (X.h + Y.h)
    (by
      have hn := mul_ne_zero (norm_ne_zero_iff.mpr X.top_ne_zero)
        (norm_ne_zero_iff.mpr Y.top_ne_zero)
      rwa [← TensorProduct.norm_tmul (𝕜 := ℂ), norm_ne_zero_iff] at hn)
    (by
      change tensorModes X Y 0 (X.topVector ⊗ₜ[ℂ] Y.topVector) = _
      simp only [tensor_mode_tmul, X.energy_top, Y.energy_top,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, Complex.ofReal_add]
      rw [← TensorProduct.add_tmul, ← add_smul]
      exact (TensorProduct.smul_tmul' _ _ _).symm)
    (by
      intro n hn
      change tensorModes X Y n (X.topVector ⊗ₜ[ℂ] Y.topVector) = 0
      simp [X.positive_kills n hn, Y.positive_kills n hn])

private theorem Intertwiner.extensionality {X Y : HighestWeightModule}
    {f g : Intertwiner X Y} (h : f.linear = g.linear) : f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem ext_top {X Y : HighestWeightModule} {f g : X ⟶ Y}
    (h : f.linear X.topVector = g.linear X.topVector) : f = g := by
  apply Intertwiner.extensionality
  ext x
  have hx : x ∈ cyclic X.L X.topVector := by rw [X.generated]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    rw [map_word X.L Y.L f.linear f.modes, map_word X.L Y.L g.linear g.modes, h]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx => simp only [map_smul, hx]

private def scalar {X Y : HighestWeightModule} (f : X ⟶ Y) : ℂ :=
  ⟪Y.topVector, f.linear X.topVector⟫_ℂ / ⟪Y.topVector, Y.topVector⟫_ℂ

private theorem map_top {X Y : HighestWeightModule} (f : X ⟶ Y) :
    f.linear X.topVector = scalar f • Y.topVector := by
  let z := f.linear X.topVector - scalar f • Y.topVector
  have hz : z = 0 := by
    apply inner_zero_of_words Y
    intro w
    cases w with
    | nil =>
      have hn : ⟪Y.topVector, Y.topVector⟫_ℂ ≠ 0 := by
        exact fun h => Y.top_ne_zero (inner_self_eq_zero.mp h)
      change ⟪Y.topVector, z⟫_ℂ = 0
      simp only [z, inner_sub_right, inner_smul_right, scalar, div_mul_cancel₀ _ hn, sub_self]
    | cons k w =>
      rw [descendant, Y.adjoint]
      have hi : 0 < -(-(k : ℤ) - 1) := by omega
      have hf : Y.L (-(-(k : ℤ) - 1)) (f.linear X.topVector) = 0 := by
        rw [← f.modes, X.positive_kills _ hi, map_zero]
      change ⟪_, Y.L _ (f.linear X.topVector - scalar f • Y.topVector)⟫_ℂ = 0
      rw [map_sub, map_smul, hf, Y.positive_kills _ hi]
      simp
  exact sub_eq_zero.mp hz

private theorem scalar_eq {X Y : HighestWeightModule} (f : X ⟶ Y) (a : ℂ)
    (h : f.linear X.topVector = a • Y.topVector) : scalar f = a := by
  simp [scalar, h, Y.top_ne_zero]

@[simp] private theorem scalar_id (X : HighestWeightModule) : scalar (𝟙 X) = 1 :=
  scalar_eq _ _ (one_smul _ _).symm

@[simp] private theorem scalar_comp {X Y Z : HighestWeightModule} (f : X ⟶ Y) (g : Y ⟶ Z) :
    scalar (f ≫ g) = scalar f * scalar g := by
  apply scalar_eq
  change g.linear (f.linear X.topVector) = _
  rw [map_top f, map_smul, map_top g, smul_smul]

private theorem scalar_ext {X Y : HighestWeightModule} {f g : X ⟶ Y}
    (hs : scalar f = scalar g) : f = g :=
  ext_top (by rw [map_top f, map_top g, hs])

private def iso_of_arrow {X Y : HighestWeightModule} (f : X ⟶ Y)
    (hf : f.linear X.topVector = Y.topVector) : X ≅ Y := by
  have hker : ∀ n x, x ∈ LinearMap.ker f.linear → X.L n x ∈ LinearMap.ker f.linear := by
    intro n x hx
    change f.linear x = 0 at hx
    change f.linear (X.L n x) = 0
    rw [f.modes, hx, map_zero]
  have hker0 : LinearMap.ker f.linear = ⊥ := by
    rcases irreducible X _ hker with h | h
    · exact h
    · have hz : X.topVector ∈ LinearMap.ker f.linear := by rw [h]; trivial
      exact (Y.top_ne_zero (hf.symm.trans hz)).elim
  have hsurj : Function.Surjective f.linear := by
    apply LinearMap.range_eq_top.mp
    have h := map_cyclic X.L Y.L f.linear f.modes X.topVector
    rw [X.generated, hf, Y.generated, Submodule.map_top] at h
    exact h
  let e := LinearEquiv.ofBijective f.linear ⟨LinearMap.ker_eq_bot.mp hker0, hsurj⟩
  let g : Y ⟶ X := ⟨e.symm.toLinearMap, fun n y => e.injective (by
    change e (e.symm (Y.L n y)) = f.linear (X.L n (e.symm y))
    rw [e.apply_symm_apply, f.modes]
    exact congrArg (Y.L n) (e.apply_symm_apply y).symm), fun y => e.injective (by
    change e (e.symm ((Y.c : ℂ) • y)) = f.linear ((X.c : ℂ) • e.symm y)
    rw [e.apply_symm_apply, f.center]
    exact congrArg (fun z : Y.V => (Y.c : ℂ) • z) (e.apply_symm_apply y).symm)⟩
  refine ⟨f, g, ?_, ?_⟩
  · apply Intertwiner.extensionality
    ext x
    exact e.symm_apply_apply x
  · apply Intertwiner.extensionality
    ext y
    exact e.apply_symm_apply y

-- The diagonal cyclic module in the orthogonal sum compares equal-weight modules.
private def pairedData (X Y : HighestWeightModule) (hc : X.c = Y.c) : ModuleData where
  V := WithLp 2 (X.V × Y.V)
  L n := (WithLp.linearEquiv 2 ℂ (X.V × Y.V)).symm.toLinearMap.comp
    (((X.L n).prodMap (Y.L n)).comp (WithLp.linearEquiv 2 ℂ (X.V × Y.V)).toLinearMap)
  c := X.c
  relations m n z := by
    apply (WithLp.linearEquiv 2 ℂ (X.V × Y.V)).injective
    apply Prod.ext
    · exact X.relations m n (WithLp.ofLp z).1
    · have hz := Y.relations m n (WithLp.ofLp z).2
      rw [← hc] at hz
      exact hz
  adjoint n z w := by
    change ⟪X.L n (WithLp.ofLp z).1, (WithLp.ofLp w).1⟫_ℂ +
        ⟪Y.L n (WithLp.ofLp z).2, (WithLp.ofLp w).2⟫_ℂ =
      ⟪(WithLp.ofLp z).1, X.L (-n) (WithLp.ofLp w).1⟫_ℂ +
        ⟪(WithLp.ofLp z).2, Y.L (-n) (WithLp.ofLp w).2⟫_ℂ
    rw [X.adjoint, Y.adjoint]

private theorem exists_top_iso (X Y : HighestWeightModule) (hc : X.c = Y.c) (hh : X.h = Y.h) :
    ∃ e : X ≅ Y, e.hom.linear X.topVector = Y.topVector := by
  let D := pairedData X Y hc
  let v : D.V := WithLp.toLp 2 (X.topVector, Y.topVector)
  have nv : v ≠ 0 := fun h => X.top_ne_zero (congrArg (fun z : D.V => (WithLp.ofLp z).1) h)
  have hv : D.L 0 v = (X.h : ℂ) • v := by
    apply (WithLp.linearEquiv 2 ℂ (X.V × Y.V)).injective
    apply Prod.ext
    · exact X.energy_top
    · have hy := Y.energy_top
      rw [← hh] at hy
      exact hy
  have hp (n : ℤ) (hn : 0 < n) : D.L n v = 0 := by
    apply (WithLp.linearEquiv 2 ℂ (X.V × Y.V)).injective
    exact Prod.ext (X.positive_kills n hn) (Y.positive_kills n hn)
  let T := restrictHighest D v X.h nv hv hp
  let i : T.V →ₗ[ℂ] (X.V × Y.V) :=
    (WithLp.linearEquiv 2 ℂ (X.V × Y.V)).toLinearMap.comp (cyclic D.L v).subtype
  let f : T ⟶ X := ⟨(LinearMap.fst ℂ X.V Y.V).comp i, fun _ _ => rfl,
    fun _ => rfl⟩
  let g : T ⟶ Y := ⟨(LinearMap.snd ℂ X.V Y.V).comp i, fun _ _ => rfl,
    fun z => by
      change (X.c : ℂ) • (i z).2 = (Y.c : ℂ) • (i z).2
      rw [hc]⟩
  let ef := iso_of_arrow f rfl
  let eg := iso_of_arrow g rfl
  have hinv : ef.inv.linear X.topVector = T.topVector := by
    have hi := congrArg (fun (f : T ⟶ T) => f.linear T.topVector) ef.hom_inv_id
    exact hi
  refine ⟨ef.symm.trans eg, ?_⟩
  change g.linear (ef.inv.linear X.topVector) = _
  rw [hinv]
  rfl

private def topIso (X Y : HighestWeightModule) (hc : X.c = Y.c) (hh : X.h = Y.h) : X ≅ Y :=
  (exists_top_iso X Y hc hh).choose

@[simp] private theorem scalar_topIso (X Y : HighestWeightModule) (hc : X.c = Y.c)
    (hh : X.h = Y.h) : scalar (topIso X Y hc hh).hom = 1 :=
  scalar_eq _ _ (by rw [one_smul]; exact (exists_top_iso X Y hc hh).choose_spec)

private theorem cyclic_smul_le {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : ℤ → Module.End ℂ V) (v : V) (a : ℂ) :
    cyclic A (a • v) ≤ cyclic A v := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  have hw : descendant A (a • v) w = a • descendant A v w := by
    induction w with
    | nil => rfl
    | cons k w ih => rw [descendant, descendant, ih, map_smul]
  rw [hw]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)

private def tensorArrow {X X' Y Y' : HighestWeightModule} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorObj X Y ⟶ tensorObj X' Y' := by
  let F := TensorProduct.map f.linear g.linear
  have hmode : ∀ n x, F (tensorModes X Y n x) = tensorModes X' Y' n (F x) := by
    intro n x
    have hc : F.comp (tensorModes X Y n) = (tensorModes X' Y' n).comp F := by
      apply TensorProduct.ext'
      intro a b
      simp [F, f.modes, g.modes]
    exact congrArg (fun A : X.V ⊗[ℂ] Y.V →ₗ[ℂ] X'.V ⊗[ℂ] Y'.V => A x) hc
  have hW : ∀ x : (tensorObj X Y).V, F x.1 ∈
      cyclic (tensorModes X' Y') (X'.topVector ⊗ₜ[ℂ] Y'.topVector) := by
    intro x
    have hm := map_cyclic (tensorModes X Y) (tensorModes X' Y') F hmode
      (X.topVector ⊗ₜ[ℂ] Y.topVector)
    have hfx : F x.1 ∈ (cyclic (tensorModes X Y) (X.topVector ⊗ₜ[ℂ] Y.topVector)).map F :=
      Submodule.mem_map.mpr ⟨_, x.2, rfl⟩
    rw [hm] at hfx
    have ht : F (X.topVector ⊗ₜ[ℂ] Y.topVector) =
        (scalar f * scalar g) • (X'.topVector ⊗ₜ[ℂ] Y'.topVector) := by
      simp only [F, TensorProduct.map_tmul, map_top, TensorProduct.smul_tmul_smul]
    rw [ht] at hfx
    exact cyclic_smul_le _ _ _ hfx
  let H : (tensorObj X Y).V →ₗ[ℂ] (tensorObj X' Y').V :=
    (F.comp (cyclic (tensorModes X Y) (X.topVector ⊗ₜ[ℂ] Y.topVector)).subtype).codRestrict _ hW
  refine ⟨H, ?_, ?_⟩
  · intro n x
    exact Subtype.ext (hmode n x.1)
  · intro x
    apply Subtype.ext
    change F (((X.c + Y.c : ℝ) : ℂ) • x.1) =
      (((X'.c + Y'.c : ℝ) : ℂ)) • F x.1
    have hc : ∀ z, F (((X.c + Y.c : ℝ) : ℂ) • z) =
        (((X'.c + Y'.c : ℝ) : ℂ)) • F z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [Complex.ofReal_add, add_smul, map_add]
        congr 1
        · dsimp only [F]
          rw [TensorProduct.smul_tmul', TensorProduct.map_tmul, f.center]
          rfl
        · dsimp only [F]
          rw [← TensorProduct.tmul_smul, TensorProduct.map_tmul, g.center, TensorProduct.tmul_smul,
            TensorProduct.map_tmul]
      | add a b ha hb => simp only [smul_add, map_add, ha, hb]
    exact hc x.1

@[simp] private theorem scalar_tensorArrow {X X' Y Y' : HighestWeightModule}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    scalar (tensorArrow f g) = scalar f * scalar g := by
  apply scalar_eq
  apply Subtype.ext
  change TensorProduct.map f.linear g.linear (X.topVector ⊗ₜ[ℂ] Y.topVector) =
    (scalar f * scalar g) • (X'.topVector ⊗ₜ[ℂ] Y'.topVector)
  simp only [TensorProduct.map_tmul, map_top, TensorProduct.smul_tmul_smul]

private def trivialModule : HighestWeightModule where
  V := ℂ
  L _ := 0
  c := 0
  relations := by simp
  adjoint := by simp
  h := 0
  topVector := 1
  top_ne_zero := one_ne_zero
  positive_kills := by simp
  energy_top := by simp
  generated := by
    apply le_antisymm le_top
    intro z _
    have h : (1 : ℂ) ∈ cyclic (fun _ => 0) (1 : ℂ) := Submodule.subset_span ⟨[], rfl⟩
    simpa only [smul_eq_mul, mul_one] using Submodule.smul_mem _ z h

private abbrev monoidalData : MonoidalCategoryStruct HighestWeightModule where
  tensorObj := tensorObj
  tensorHom := tensorArrow
  whiskerLeft X {_ _} f := tensorArrow (𝟙 X) f
  whiskerRight {_ _} f Y := tensorArrow f (𝟙 Y)
  tensorUnit := trivialModule
  associator X Y Z := topIso (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
    (add_assoc _ _ _) (add_assoc _ _ _)
  leftUnitor X := topIso (tensorObj trivialModule X) X (zero_add _) (zero_add _)
  rightUnitor X := topIso (tensorObj X trivialModule) X (add_zero _) (add_zero _)

@[simp] private theorem scalar_associator (X Y Z : HighestWeightModule) :
    scalar (monoidalData.associator X Y Z).hom = 1 :=
  scalar_topIso _ _ (add_assoc X.c Y.c Z.c) (add_assoc X.h Y.h Z.h)

@[simp] private theorem scalar_leftUnitor (X : HighestWeightModule) :
    scalar (monoidalData.leftUnitor X).hom = 1 :=
  scalar_topIso _ _ (zero_add X.c) (zero_add X.h)

@[simp] private theorem scalar_rightUnitor (X : HighestWeightModule) :
    scalar (monoidalData.rightUnitor X).hom = 1 :=
  scalar_topIso _ _ (add_zero X.c) (add_zero X.h)

-- An intertwiner is determined by its action on the top line. Coherence reduces
-- to multiplication of scalars since all structural isomorphisms fix top vectors.
private abbrev cartanMonoidal : MonoidalCategory HighestWeightModule := by
  letI := monoidalData
  refine MonoidalCategory.ofTensorHom ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro X Y
    change tensorArrow (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y)
    apply scalar_ext
    simp
  · intros
    rfl
  · intros
    rfl
  · intro X₁ Y₁ Z₁ X₂ Y₂ Z₂ f₁ f₂ g₁ g₂
    change tensorArrow f₁ f₂ ≫ tensorArrow g₁ g₂ = tensorArrow (f₁ ≫ g₁) (f₂ ≫ g₂)
    apply scalar_ext
    simp only [scalar_tensorArrow, scalar_comp]
    ring
  · intro X₁ X₂ X₃ Y₁ Y₂ Y₃ f₁ f₂ f₃
    change tensorArrow (tensorArrow f₁ f₂) f₃ ≫ (monoidalData.associator Y₁ Y₂ Y₃).hom =
      (monoidalData.associator X₁ X₂ X₃).hom ≫ tensorArrow f₁ (tensorArrow f₂ f₃)
    apply scalar_ext
    simp [mul_assoc]
  · intro X Y f
    change tensorArrow (𝟙 trivialModule) f ≫ (monoidalData.leftUnitor Y).hom =
      (monoidalData.leftUnitor X).hom ≫ f
    apply scalar_ext
    simp
  · intro X Y f
    change tensorArrow f (𝟙 trivialModule) ≫ (monoidalData.rightUnitor Y).hom =
      (monoidalData.rightUnitor X).hom ≫ f
    apply scalar_ext
    simp
  · intro W X Y Z
    change tensorArrow (monoidalData.associator W X Y).hom (𝟙 Z) ≫
        (monoidalData.associator W (tensorObj X Y) Z).hom ≫
        tensorArrow (𝟙 W) (monoidalData.associator X Y Z).hom =
      (monoidalData.associator (tensorObj W X) Y Z).hom ≫
        (monoidalData.associator W X (tensorObj Y Z)).hom
    apply scalar_ext
    simp
  · intro X Y
    change (monoidalData.associator X trivialModule Y).hom ≫
        tensorArrow (𝟙 X) (monoidalData.leftUnitor Y).hom =
      tensorArrow (monoidalData.rightUnitor X).hom (𝟙 Y)
    apply scalar_ext
    simp

end

end OMA.S_mo_339013

open OMA.S_mo_339013 in
theorem OMA.solution : type_of% @OMA.S_mo_339013.main := by
  let W (X Y : HighestWeightModule) := cyclic (tensorModes X Y) (X.topVector ⊗ₜ[ℂ] Y.topVector)
  refine ⟨irreducible, cartanMonoidal, fun X Y => (W X Y).subtype, ?_,
    fun {_ _ _ _} _ _ _ => rfl, ⟨rfl, rfl, fun _ => rfl⟩⟩
  intro X Y
  exact ⟨(W X Y).injective_subtype, rfl, fun _ _ => rfl, Submodule.range_subtype _, rfl, rfl⟩
