import OMAStatements.S_mo_450292

open scoped TensorProduct

namespace OMA.P_mo_450292

open OMA.S_mo_450292

/-! ## Part 1: `D²_GS ∘ D¹_GS = 0` -/

private lemma tensorMul_tmul {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (m₁ m₂ : M →ₗ[R] M →ₗ[R] M) (a b c d : M) :
    tensorMul m₁ m₂ (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = m₁ a c ⊗ₜ[R] m₂ b d :=
  rfl

private lemma hochschildDiff2_gsDiff1 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (H : BialgebraR R M) (f : M →ₗ[R] M) :
    hochschildDiff2 H (gsDiff1 H f).1 = 0 := by
  ext x y z
  change H.mul x (f (H.mul y z) - H.mul y (f z) - H.mul (f y) z) -
    (f (H.mul (H.mul x y) z) - H.mul (H.mul x y) (f z) - H.mul (f (H.mul x y)) z) +
    (f (H.mul x (H.mul y z)) - H.mul x (f (H.mul y z)) - H.mul (f x) (H.mul y z)) -
    H.mul (f (H.mul x y) - H.mul x (f y) - H.mul (f x) y) z = 0
  simp only [map_sub, LinearMap.sub_apply, H.mul_assoc]
  abel

private lemma tensorMul_dH_sum {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (H : BialgebraR R M) (f : M →ₗ[R] M) (u v : M ⊗[R] M) :
    let δf := TensorProduct.map f LinearMap.id + TensorProduct.map LinearMap.id f
    tensorMul (gsDiff1 H f).1 H.mul u v + tensorMul H.mul (gsDiff1 H f).1 u v +
      tensorMul H.mul H.mul u (δf v) + tensorMul H.mul H.mul (δf u) v =
      δf (tensorMul H.mul H.mul u v) := by
  intro δf
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      simp only [δf, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        map_add, tensorMul_tmul]
      change (f (H.mul a c) - H.mul a (f c) - H.mul (f a) c) ⊗ₜ[R] H.mul b d +
        H.mul a c ⊗ₜ[R] (f (H.mul b d) - H.mul b (f d) - H.mul (f b) d) +
        (H.mul a (f c) ⊗ₜ[R] H.mul b d + H.mul a c ⊗ₜ[R] H.mul b (f d)) +
        (H.mul (f a) c ⊗ₜ[R] H.mul b d + H.mul a c ⊗ₜ[R] H.mul (f b) d) =
        f (H.mul a c) ⊗ₜ[R] H.mul b d + H.mul a c ⊗ₜ[R] f (H.mul b d)
      simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    | add w₁ w₂ ih₁ ih₂ =>
      simp only [map_add]
      rw [← ih₁, ← ih₂]
      abel
  | add w₁ w₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply]
    rw [← ih₁, ← ih₂]
    abel

private lemma mixedDiff2_gsDiff1 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (H : BialgebraR R M) (f : M →ₗ[R] M) :
    mixedDiff2 H (gsDiff1 H f) = 0 := by
  ext x y
  let δf := TensorProduct.map f LinearMap.id + TensorProduct.map LinearMap.id f
  have hsum := tensorMul_dH_sum H f (H.comul x) (H.comul y)
  dsimp only at hsum
  change H.comul (f (H.mul x y) - H.mul x (f y) - H.mul (f x) y) +
    (δf (H.comul (H.mul x y)) - H.comul (f (H.mul x y))) -
    tensorMul H.mul H.mul (H.comul x) (δf (H.comul y) - H.comul (f y)) -
    tensorMul H.mul H.mul (δf (H.comul x) - H.comul (f x)) (H.comul y) -
    tensorMul (gsDiff1 H f).1 H.mul (H.comul x) (H.comul y) -
    tensorMul H.mul (gsDiff1 H f).1 (H.comul x) (H.comul y) = 0
  simp only [map_sub, LinearMap.sub_apply]
  rw [H.bialg_compat x y, H.bialg_compat x (f y), H.bialg_compat (f x) y, ← hsum]
  abel

private lemma map_left_comp_map_right {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (g : M →ₗ[R] (M ⊗[R] M)) (f : M →ₗ[R] M) (u : M ⊗[R] M) :
    TensorProduct.map g LinearMap.id (TensorProduct.map LinearMap.id f u) =
      TensorProduct.map LinearMap.id f (TensorProduct.map g LinearMap.id u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]

private lemma map_right_comp_map_left {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (g : M →ₗ[R] (M ⊗[R] M)) (f : M →ₗ[R] M) (u : M ⊗[R] M) :
    TensorProduct.map LinearMap.id g (TensorProduct.map f LinearMap.id u) =
      TensorProduct.map f LinearMap.id (TensorProduct.map LinearMap.id g u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]

private lemma map_left_comp_map_left {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (g : M →ₗ[R] (M ⊗[R] M)) (f : M →ₗ[R] M) (u : M ⊗[R] M) :
    TensorProduct.map g LinearMap.id (TensorProduct.map f LinearMap.id u) =
      TensorProduct.map (g.comp f) LinearMap.id u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]

private lemma map_right_comp_map_right {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (g : M →ₗ[R] (M ⊗[R] M)) (f : M →ₗ[R] M) (u : M ⊗[R] M) :
    TensorProduct.map LinearMap.id g (TensorProduct.map LinearMap.id f u) =
      TensorProduct.map LinearMap.id (g.comp f) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]

private lemma map_left_comp_comul_delta {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (g : M →ₗ[R] (M ⊗[R] M)) (δ : (M ⊗[R] M) →ₗ[R] (M ⊗[R] M)) (u : M ⊗[R] M) :
    TensorProduct.map (δ.comp g) LinearMap.id u =
      TensorProduct.map δ LinearMap.id (TensorProduct.map g LinearMap.id u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]

private lemma map_right_comp_comul_delta {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (g : M →ₗ[R] (M ⊗[R] M)) (δ : (M ⊗[R] M) →ₗ[R] (M ⊗[R] M)) (u : M ⊗[R] M) :
    TensorProduct.map LinearMap.id (δ.comp g) u =
      TensorProduct.map LinearMap.id δ (TensorProduct.map LinearMap.id g u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]

private lemma assoc_map_f_sum {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (w : (M ⊗[R] M) ⊗[R] M) :
    let δf := TensorProduct.map f LinearMap.id + TensorProduct.map LinearMap.id f
    TensorProduct.assoc R M M M
      (TensorProduct.map δf LinearMap.id w + TensorProduct.map LinearMap.id f w) =
      TensorProduct.map f LinearMap.id (TensorProduct.assoc R M M M w) +
      TensorProduct.map LinearMap.id δf (TensorProduct.assoc R M M M w) := by
  intro δf
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul ab c =>
    induction ab using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [δf, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, TensorProduct.assoc_tmul]
      abel
    | add u₁ u₂ ih₁ ih₂ =>
      simp only [TensorProduct.add_tmul, map_add]
      rw [map_add] at ih₁ ih₂
      calc
        TensorProduct.assoc R M M M (TensorProduct.map δf LinearMap.id (u₁ ⊗ₜ[R] c)) +
            TensorProduct.assoc R M M M (TensorProduct.map δf LinearMap.id (u₂ ⊗ₜ[R] c)) +
            (TensorProduct.assoc R M M M (TensorProduct.map LinearMap.id f (u₁ ⊗ₜ[R] c)) +
              TensorProduct.assoc R M M M (TensorProduct.map LinearMap.id f (u₂ ⊗ₜ[R] c)))
            = (TensorProduct.assoc R M M M (TensorProduct.map δf LinearMap.id (u₁ ⊗ₜ[R] c)) +
                TensorProduct.assoc R M M M (TensorProduct.map LinearMap.id f (u₁ ⊗ₜ[R] c))) +
              (TensorProduct.assoc R M M M (TensorProduct.map δf LinearMap.id (u₂ ⊗ₜ[R] c)) +
                TensorProduct.assoc R M M M (TensorProduct.map LinearMap.id f (u₂ ⊗ₜ[R] c))) := by abel
        _ = (TensorProduct.map f LinearMap.id (TensorProduct.assoc R M M M (u₁ ⊗ₜ[R] c)) +
                TensorProduct.map LinearMap.id δf (TensorProduct.assoc R M M M (u₁ ⊗ₜ[R] c))) +
              (TensorProduct.map f LinearMap.id (TensorProduct.assoc R M M M (u₂ ⊗ₜ[R] c)) +
                TensorProduct.map LinearMap.id δf (TensorProduct.assoc R M M M (u₂ ⊗ₜ[R] c))) := by
                  rw [ih₁, ih₂]
        _ = TensorProduct.map f LinearMap.id (TensorProduct.assoc R M M M (u₁ ⊗ₜ[R] c)) +
              TensorProduct.map f LinearMap.id (TensorProduct.assoc R M M M (u₂ ⊗ₜ[R] c)) +
              (TensorProduct.map LinearMap.id δf (TensorProduct.assoc R M M M (u₁ ⊗ₜ[R] c)) +
                TensorProduct.map LinearMap.id δf (TensorProduct.assoc R M M M (u₂ ⊗ₜ[R] c))) := by abel
  | add w₁ w₂ ih₁ ih₂ =>
    simp only [map_add]
    rw [map_add] at ih₁ ih₂
    calc
      TensorProduct.assoc R M M M (TensorProduct.map δf LinearMap.id w₁) +
          TensorProduct.assoc R M M M (TensorProduct.map δf LinearMap.id w₂) +
          (TensorProduct.assoc R M M M (TensorProduct.map LinearMap.id f w₁) +
            TensorProduct.assoc R M M M (TensorProduct.map LinearMap.id f w₂))
          = (TensorProduct.assoc R M M M (TensorProduct.map δf LinearMap.id w₁) +
              TensorProduct.assoc R M M M (TensorProduct.map LinearMap.id f w₁)) +
            (TensorProduct.assoc R M M M (TensorProduct.map δf LinearMap.id w₂) +
              TensorProduct.assoc R M M M (TensorProduct.map LinearMap.id f w₂)) := by abel
      _ = (TensorProduct.map f LinearMap.id (TensorProduct.assoc R M M M w₁) +
              TensorProduct.map LinearMap.id δf (TensorProduct.assoc R M M M w₁)) +
            (TensorProduct.map f LinearMap.id (TensorProduct.assoc R M M M w₂) +
              TensorProduct.map LinearMap.id δf (TensorProduct.assoc R M M M w₂)) := by
                rw [ih₁, ih₂]
      _ = TensorProduct.map f LinearMap.id (TensorProduct.assoc R M M M w₁) +
            TensorProduct.map f LinearMap.id (TensorProduct.assoc R M M M w₂) +
            (TensorProduct.map LinearMap.id δf (TensorProduct.assoc R M M M w₁) +
              TensorProduct.map LinearMap.id δf (TensorProduct.assoc R M M M w₂)) := by abel

private lemma map_sub_left_apply {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (g₁ g₂ : M →ₗ[R] (M ⊗[R] M)) (u : M ⊗[R] M) :
    TensorProduct.map (g₁ - g₂) LinearMap.id u =
      TensorProduct.map g₁ LinearMap.id u - TensorProduct.map g₂ LinearMap.id u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.sub_apply, LinearMap.id_apply, TensorProduct.sub_tmul]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]; abel

private lemma map_sub_right_apply {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (g₁ g₂ : M →ₗ[R] (M ⊗[R] M)) (u : M ⊗[R] M) :
    TensorProduct.map LinearMap.id (g₁ - g₂) u =
      TensorProduct.map LinearMap.id g₁ u - TensorProduct.map LinearMap.id g₂ u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.sub_apply, LinearMap.id_apply, TensorProduct.tmul_sub]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]; abel

private lemma cartierDiff2_gsDiff1 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (H : BialgebraR R M) (f : M →ₗ[R] M) :
    cartierDiff2 H (gsDiff1 H f).2 = 0 := by
  ext x
  let δf := TensorProduct.map f LinearMap.id + TensorProduct.map LinearMap.id f
  have h1 :
      TensorProduct.map H.comul LinearMap.id ((gsDiff1 H f).2 x) +
        TensorProduct.map (gsDiff1 H f).2 LinearMap.id (H.comul x) =
      TensorProduct.map LinearMap.id f (TensorProduct.map H.comul LinearMap.id (H.comul x)) +
        TensorProduct.map δf LinearMap.id (TensorProduct.map H.comul LinearMap.id (H.comul x)) -
        TensorProduct.map H.comul LinearMap.id (H.comul (f x)) := by
    change TensorProduct.map H.comul LinearMap.id (δf (H.comul x) - H.comul (f x)) +
      TensorProduct.map (δf.comp H.comul - H.comul.comp f) LinearMap.id (H.comul x) = _
    rw [map_sub_left_apply, map_left_comp_comul_delta]
    simp only [δf, LinearMap.add_apply, map_sub, map_add]
    rw [map_left_comp_map_left, map_left_comp_map_right]
    abel
  have h2 :
      TensorProduct.map LinearMap.id H.comul ((gsDiff1 H f).2 x) +
        TensorProduct.map LinearMap.id (gsDiff1 H f).2 (H.comul x) =
      TensorProduct.map f LinearMap.id (TensorProduct.map LinearMap.id H.comul (H.comul x)) +
        TensorProduct.map LinearMap.id δf (TensorProduct.map LinearMap.id H.comul (H.comul x)) -
        TensorProduct.map LinearMap.id H.comul (H.comul (f x)) := by
    change TensorProduct.map LinearMap.id H.comul (δf (H.comul x) - H.comul (f x)) +
      TensorProduct.map LinearMap.id (δf.comp H.comul - H.comul.comp f) (H.comul x) = _
    rw [map_sub_right_apply, map_right_comp_comul_delta]
    simp only [δf, LinearMap.add_apply, map_sub, map_add]
    rw [map_right_comp_map_left, map_right_comp_map_right]
    abel
  change TensorProduct.assoc R M M M
      (TensorProduct.map H.comul LinearMap.id ((gsDiff1 H f).2 x) +
        TensorProduct.map (gsDiff1 H f).2 LinearMap.id (H.comul x)) -
    (TensorProduct.map LinearMap.id H.comul ((gsDiff1 H f).2 x) +
      TensorProduct.map LinearMap.id (gsDiff1 H f).2 (H.comul x)) = 0
  rw [h1, h2]
  have ha := assoc_map_f_sum f (TensorProduct.map H.comul LinearMap.id (H.comul x))
  dsimp only at ha
  rw [H.comul_coassoc x] at ha
  rw [map_sub, add_comm (TensorProduct.map LinearMap.id f _), ha, H.comul_coassoc (f x)]
  abel

private lemma gsDiff2_gsDiff1 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (H : BialgebraR R M) (f : M →ₗ[R] M) :
    gsDiff2 H (gsDiff1 H f) = 0 := by
  apply Prod.ext
  · exact hochschildDiff2_gsDiff1 H f
  · apply Prod.ext
    · exact mixedDiff2_gsDiff1 H f
    · exact cartierDiff2_gsDiff1 H f

/-! ## Part 2: Exact Classification of First-Order Deformations -/

private lemma isFirstOrderBialgDef_iff {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (H : BialgebraR R M) (μ₁ : M →ₗ[R] M →ₗ[R] M) (Δ₁ : M →ₗ[R] (M ⊗[R] M)) :
    IsFirstOrderBialgDef H μ₁ Δ₁ ↔ (μ₁, Δ₁) ∈ LinearMap.ker (gsDiff2 H) := by
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨hassoc, hcoassoc, hcompat⟩
    apply Prod.ext
    · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
      have h := congrArg Prod.snd (hassoc (x, 0) (y, 0) (z, 0))
      dsimp only at h
      simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add] at h
      change H.mul x (μ₁ y z) - μ₁ (H.mul x y) z + μ₁ x (H.mul y z) - H.mul (μ₁ x y) z = 0
      rw [sub_eq_zero]
      have h' : H.mul (μ₁ x y) z + μ₁ (H.mul x y) z = H.mul x (μ₁ y z) + μ₁ x (H.mul y z) := h
      calc
        H.mul x (μ₁ y z) - μ₁ (H.mul x y) z + μ₁ x (H.mul y z)
            = (H.mul x (μ₁ y z) + μ₁ x (H.mul y z)) - μ₁ (H.mul x y) z := by abel
        _ = (H.mul (μ₁ x y) z + μ₁ (H.mul x y) z) - μ₁ (H.mul x y) z := by rw [← h']
        _ = H.mul (μ₁ x y) z := by abel
    · apply Prod.ext
      · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
        have h := congrArg Prod.snd (hcompat (x, 0) (y, 0))
        dsimp only at h
        simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add] at h
        change H.comul (μ₁ x y) + Δ₁ (H.mul x y) -
          tensorMul H.mul H.mul (H.comul x) (Δ₁ y) -
          tensorMul H.mul H.mul (Δ₁ x) (H.comul y) -
          tensorMul μ₁ H.mul (H.comul x) (H.comul y) -
          tensorMul H.mul μ₁ (H.comul x) (H.comul y) = 0
        rw [h]
        abel
      · apply LinearMap.ext; intro x
        have h := congrArg Prod.snd (hcoassoc (x, 0))
        dsimp only at h
        simp only [map_zero, zero_add] at h
        change TensorProduct.assoc R M M M
            (TensorProduct.map H.comul LinearMap.id (Δ₁ x) +
              TensorProduct.map Δ₁ LinearMap.id (H.comul x)) -
          (TensorProduct.map LinearMap.id H.comul (Δ₁ x) +
            TensorProduct.map LinearMap.id Δ₁ (H.comul x)) = 0
        rw [h, sub_self]
  · intro hker
    have hH : ∀ x y z,
        H.mul x (μ₁ y z) - μ₁ (H.mul x y) z + μ₁ x (H.mul y z) - H.mul (μ₁ x y) z = 0 := by
      intro x y z
      have h := congrArg (fun p => p.1 x y z) hker
      exact h
    have hM : ∀ x y,
        H.comul (μ₁ x y) + Δ₁ (H.mul x y) -
          tensorMul H.mul H.mul (H.comul x) (Δ₁ y) -
          tensorMul H.mul H.mul (Δ₁ x) (H.comul y) -
          tensorMul μ₁ H.mul (H.comul x) (H.comul y) -
          tensorMul H.mul μ₁ (H.comul x) (H.comul y) = 0 := by
      intro x y
      have h := congrArg (fun p => p.2.1 x y) hker
      exact h
    have hC : ∀ x,
        TensorProduct.assoc R M M M
            (TensorProduct.map H.comul LinearMap.id (Δ₁ x) +
              TensorProduct.map Δ₁ LinearMap.id (H.comul x)) -
          (TensorProduct.map LinearMap.id H.comul (Δ₁ x) +
            TensorProduct.map LinearMap.id Δ₁ (H.comul x)) = 0 := by
      intro x
      have h := congrArg (fun p => p.2.2 x) hker
      exact h
    refine ⟨?_, ?_, ?_⟩
    · intro x y z
      apply Prod.ext
      · exact H.mul_assoc x.1 y.1 z.1
      · dsimp only
        simp only [map_add, LinearMap.add_apply, H.mul_assoc]
        have hx := sub_eq_zero.mp (hH x.1 y.1 z.1)
        have hx' : H.mul (μ₁ x.1 y.1) z.1 + μ₁ (H.mul x.1 y.1) z.1 =
            H.mul x.1 (μ₁ y.1 z.1) + μ₁ x.1 (H.mul y.1 z.1) := by
          rw [← hx]; abel
        calc
          H.mul x.1 (H.mul y.1 z.2) + (H.mul x.1 (H.mul y.2 z.1) + H.mul x.2 (H.mul y.1 z.1) +
              H.mul (μ₁ x.1 y.1) z.1) + μ₁ (H.mul x.1 y.1) z.1
              = H.mul x.1 (H.mul y.1 z.2) + H.mul x.1 (H.mul y.2 z.1) + H.mul x.2 (H.mul y.1 z.1) +
                (H.mul (μ₁ x.1 y.1) z.1 + μ₁ (H.mul x.1 y.1) z.1) := by abel
          _ = H.mul x.1 (H.mul y.1 z.2) + H.mul x.1 (H.mul y.2 z.1) + H.mul x.2 (H.mul y.1 z.1) +
                (H.mul x.1 (μ₁ y.1 z.1) + μ₁ x.1 (H.mul y.1 z.1)) := by rw [hx']
          _ = H.mul x.1 (H.mul y.1 z.2) + H.mul x.1 (H.mul y.2 z.1) + H.mul x.1 (μ₁ y.1 z.1) +
                H.mul x.2 (H.mul y.1 z.1) + μ₁ x.1 (H.mul y.1 z.1) := by abel
    · intro x
      apply Prod.ext
      · exact H.comul_coassoc x.1
      · dsimp only
        simp only [map_add]
        have hx := sub_eq_zero.mp (hC x.1)
        rw [map_add] at hx
        calc
          TensorProduct.assoc R M M M (TensorProduct.map H.comul LinearMap.id (H.comul x.2)) +
              TensorProduct.assoc R M M M (TensorProduct.map H.comul LinearMap.id (Δ₁ x.1)) +
              TensorProduct.assoc R M M M (TensorProduct.map Δ₁ LinearMap.id (H.comul x.1))
              = TensorProduct.assoc R M M M (TensorProduct.map H.comul LinearMap.id (H.comul x.2)) +
                (TensorProduct.assoc R M M M (TensorProduct.map H.comul LinearMap.id (Δ₁ x.1)) +
                  TensorProduct.assoc R M M M (TensorProduct.map Δ₁ LinearMap.id (H.comul x.1))) := by abel
          _ = TensorProduct.map LinearMap.id H.comul (H.comul x.2) +
                (TensorProduct.map LinearMap.id H.comul (Δ₁ x.1) +
                  TensorProduct.map LinearMap.id Δ₁ (H.comul x.1)) := by
                    rw [H.comul_coassoc x.2, hx]
          _ = TensorProduct.map LinearMap.id H.comul (H.comul x.2) +
                TensorProduct.map LinearMap.id H.comul (Δ₁ x.1) +
                TensorProduct.map LinearMap.id Δ₁ (H.comul x.1) := by abel
    · intro x y
      apply Prod.ext
      · exact H.bialg_compat x.1 y.1
      · dsimp only
        simp only [map_add, LinearMap.add_apply]
        have hx := sub_eq_zero.mp (hM x.1 y.1)
        rw [H.bialg_compat x.1 y.2, H.bialg_compat x.2 y.1]
        calc
          tensorMul H.mul H.mul (H.comul x.1) (H.comul y.2) +
              tensorMul H.mul H.mul (H.comul x.2) (H.comul y.1) +
              H.comul (μ₁ x.1 y.1) + Δ₁ (H.mul x.1 y.1)
              = tensorMul H.mul H.mul (H.comul x.1) (H.comul y.2) +
                tensorMul H.mul H.mul (H.comul x.2) (H.comul y.1) +
                (H.comul (μ₁ x.1 y.1) + Δ₁ (H.mul x.1 y.1) -
                  tensorMul H.mul H.mul (H.comul x.1) (Δ₁ y.1) -
                  tensorMul H.mul H.mul (Δ₁ x.1) (H.comul y.1) -
                  tensorMul μ₁ H.mul (H.comul x.1) (H.comul y.1)) +
                tensorMul H.mul H.mul (H.comul x.1) (Δ₁ y.1) +
                tensorMul H.mul H.mul (Δ₁ x.1) (H.comul y.1) +
                tensorMul μ₁ H.mul (H.comul x.1) (H.comul y.1) := by abel
          _ = tensorMul H.mul H.mul (H.comul x.1) (H.comul y.2) +
                tensorMul H.mul H.mul (H.comul x.2) (H.comul y.1) +
                tensorMul H.mul μ₁ (H.comul x.1) (H.comul y.1) +
                tensorMul H.mul H.mul (H.comul x.1) (Δ₁ y.1) +
                tensorMul H.mul H.mul (Δ₁ x.1) (H.comul y.1) +
                tensorMul μ₁ H.mul (H.comul x.1) (H.comul y.1) := by rw [hx]
          _ = tensorMul H.mul H.mul (H.comul x.1) (H.comul y.2) +
                tensorMul H.mul H.mul (H.comul x.1) (Δ₁ y.1) +
                (tensorMul H.mul H.mul (H.comul x.2) (H.comul y.1) +
                  tensorMul H.mul H.mul (Δ₁ x.1) (H.comul y.1)) +
                tensorMul μ₁ H.mul (H.comul x.1) (H.comul y.1) +
                tensorMul H.mul μ₁ (H.comul x.1) (H.comul y.1) := by abel

/-! ## Part 3: Exact Classification of Gauge Equivalence -/

private lemma areGaugeEquiv_iff {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (H : BialgebraR R M) (d d' : (M →ₗ[R] M →ₗ[R] M) × (M →ₗ[R] (M ⊗[R] M))) :
    AreGaugeEquiv H d d' ↔ d' - d ∈ LinearMap.range (gsDiff1 H) := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨f, hmul, hcomul⟩
    refine ⟨f, ?_⟩
    apply Prod.ext
    · ext x y
      have h := congrArg Prod.snd (hmul (x, 0) (y, 0))
      dsimp only at h
      simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add] at h
      change f (H.mul x y) - H.mul x (f y) - H.mul (f x) y = d'.1 x y - d.1 x y
      calc
        f (H.mul x y) - H.mul x (f y) - H.mul (f x) y
            = (d.1 x y + f (H.mul x y)) - H.mul x (f y) - H.mul (f x) y - d.1 x y := by abel
        _ = (H.mul x (f y) + H.mul (f x) y + d'.1 x y) - H.mul x (f y) - H.mul (f x) y -
              d.1 x y := by rw [h]
        _ = d'.1 x y - d.1 x y := by abel
    · ext x
      have h := congrArg Prod.snd (hcomul (x, 0))
      dsimp only at h
      simp only [map_zero, zero_add] at h
      change TensorProduct.map f LinearMap.id (H.comul x) +
          TensorProduct.map LinearMap.id f (H.comul x) - H.comul (f x) = d'.2 x - d.2 x
      calc
        TensorProduct.map f LinearMap.id (H.comul x) +
            TensorProduct.map LinearMap.id f (H.comul x) - H.comul (f x)
            = (d.2 x + TensorProduct.map f LinearMap.id (H.comul x) +
                TensorProduct.map LinearMap.id f (H.comul x)) - H.comul (f x) - d.2 x := by abel
        _ = (H.comul (f x) + d'.2 x) - H.comul (f x) - d.2 x := by rw [h]
        _ = d'.2 x - d.2 x := by abel
  · rintro ⟨f, hf⟩
    have hf1 : ∀ x y, f (H.mul x y) - H.mul x (f y) - H.mul (f x) y = d'.1 x y - d.1 x y := by
      intro x y
      exact congrArg (fun p => p.1 x y) hf
    have hf2 : ∀ x,
        TensorProduct.map f LinearMap.id (H.comul x) +
          TensorProduct.map LinearMap.id f (H.comul x) - H.comul (f x) = d'.2 x - d.2 x := by
      intro x
      exact congrArg (fun p => p.2 x) hf
    refine ⟨f, ?_, ?_⟩
    · intro x y
      apply Prod.ext
      · rfl
      · dsimp only
        simp only [map_add, LinearMap.add_apply]
        have h := hf1 x.1 y.1
        calc
          H.mul x.1 y.2 + H.mul x.2 y.1 + d.1 x.1 y.1 + f (H.mul x.1 y.1)
              = H.mul x.1 y.2 + H.mul x.2 y.1 + H.mul x.1 (f y.1) + H.mul (f x.1) y.1 +
                d.1 x.1 y.1 + (f (H.mul x.1 y.1) - H.mul x.1 (f y.1) - H.mul (f x.1) y.1) := by abel
          _ = H.mul x.1 y.2 + H.mul x.2 y.1 + H.mul x.1 (f y.1) + H.mul (f x.1) y.1 +
                d.1 x.1 y.1 + (d'.1 x.1 y.1 - d.1 x.1 y.1) := by rw [h]
          _ = H.mul x.1 y.2 + H.mul x.1 (f y.1) + (H.mul x.2 y.1 + H.mul (f x.1) y.1) +
                d'.1 x.1 y.1 := by abel
    · intro x
      apply Prod.ext
      · rfl
      · dsimp only
        simp only [map_add]
        have h := hf2 x.1
        calc
          H.comul x.2 + d.2 x.1 + TensorProduct.map f LinearMap.id (H.comul x.1) +
              TensorProduct.map LinearMap.id f (H.comul x.1)
              = H.comul x.2 + H.comul (f x.1) + d.2 x.1 +
                (TensorProduct.map f LinearMap.id (H.comul x.1) +
                  TensorProduct.map LinearMap.id f (H.comul x.1) - H.comul (f x.1)) := by abel
          _ = H.comul x.2 + H.comul (f x.1) + d.2 x.1 + (d'.2 x.1 - d.2 x.1) := by rw [h]
          _ = H.comul x.2 + H.comul (f x.1) + d'.2 x.1 := by abel

/-! ## Part 4: Explicit 4-Dimensional Non-Trivial Coalgebra Deformation Witness -/

private abbrev WMod (R : Type) := R × R × R × R

private def wE0 (R : Type) [CommRing R] : WMod R := (1, 0, 0, 0)
private def wE1 (R : Type) [CommRing R] : WMod R := (0, 1, 0, 0)
private def wE2 (R : Type) [CommRing R] : WMod R := (0, 0, 1, 0)
private def wE3 (R : Type) [CommRing R] : WMod R := (0, 0, 0, 1)

private def wMul (R : Type) [CommRing R] : WMod R →ₗ[R] WMod R →ₗ[R] WMod R where
  toFun x :=
    { toFun := fun y => (x.1 * y.1, x.1 * y.2.1, x.1 * y.2.2.1, x.1 * y.2.2.2)
      map_add' := fun y₁ y₂ => by
        simp only [Prod.fst_add, Prod.snd_add, mul_add]
        rfl
      map_smul' := fun r y => by
        simp only [RingHom.id_apply]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
          (simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring) }
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro y
    dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      (simp only [Prod.fst_add, Prod.snd_add]; ring)
  map_smul' r x := by
    apply LinearMap.ext; intro y
    dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      (simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

private def wComul (R : Type) [CommRing R] : WMod R →ₗ[R] (WMod R ⊗[R] WMod R) where
  toFun x :=
    x.1 • (wE0 R ⊗ₜ[R] wE0 R) +
    x.2.1 • (wE0 R ⊗ₜ[R] wE1 R + wE1 R ⊗ₜ[R] wE0 R) +
    x.2.2.1 • (wE0 R ⊗ₜ[R] wE2 R + wE2 R ⊗ₜ[R] wE0 R) +
    x.2.2.2 • (wE0 R ⊗ₜ[R] wE3 R + wE3 R ⊗ₜ[R] wE0 R)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]

private lemma wMul_e0 (R : Type) [CommRing R] (y : WMod R) : wMul R (wE0 R) y = y := by
  rcases y with ⟨a, b, c, d⟩
  change (1 * a, 1 * b, 1 * c, 1 * d) = (a, b, c, d)
  simp only [one_mul]

private lemma wMul_e1 (R : Type) [CommRing R] (y : WMod R) : wMul R (wE1 R) y = 0 := by
  change (0 * y.1, 0 * y.2.1, 0 * y.2.2.1, 0 * y.2.2.2) = (0, 0, 0, 0)
  simp only [zero_mul]

private lemma wMul_e2 (R : Type) [CommRing R] (y : WMod R) : wMul R (wE2 R) y = 0 := by
  change (0 * y.1, 0 * y.2.1, 0 * y.2.2.1, 0 * y.2.2.2) = (0, 0, 0, 0)
  simp only [zero_mul]

private lemma wMul_e3 (R : Type) [CommRing R] (y : WMod R) : wMul R (wE3 R) y = 0 := by
  change (0 * y.1, 0 * y.2.1, 0 * y.2.2.1, 0 * y.2.2.2) = (0, 0, 0, 0)
  simp only [zero_mul]

private lemma wComul_e0 (R : Type) [CommRing R] : wComul R (wE0 R) = wE0 R ⊗ₜ[R] wE0 R := by
  dsimp only [wComul, LinearMap.coe_mk, AddHom.coe_mk]
  change (1 : R) • (wE0 R ⊗ₜ[R] wE0 R) + (0 : R) • (wE0 R ⊗ₜ[R] wE1 R + wE1 R ⊗ₜ[R] wE0 R) +
    (0 : R) • (wE0 R ⊗ₜ[R] wE2 R + wE2 R ⊗ₜ[R] wE0 R) +
    (0 : R) • (wE0 R ⊗ₜ[R] wE3 R + wE3 R ⊗ₜ[R] wE0 R) = wE0 R ⊗ₜ[R] wE0 R
  simp only [one_smul, zero_smul, add_zero]

private lemma wComul_e1 (R : Type) [CommRing R] :
    wComul R (wE1 R) = wE0 R ⊗ₜ[R] wE1 R + wE1 R ⊗ₜ[R] wE0 R := by
  dsimp only [wComul, LinearMap.coe_mk, AddHom.coe_mk]
  change (0 : R) • (wE0 R ⊗ₜ[R] wE0 R) + (1 : R) • (wE0 R ⊗ₜ[R] wE1 R + wE1 R ⊗ₜ[R] wE0 R) +
    (0 : R) • (wE0 R ⊗ₜ[R] wE2 R + wE2 R ⊗ₜ[R] wE0 R) +
    (0 : R) • (wE0 R ⊗ₜ[R] wE3 R + wE3 R ⊗ₜ[R] wE0 R) = wE0 R ⊗ₜ[R] wE1 R + wE1 R ⊗ₜ[R] wE0 R
  simp only [one_smul, zero_smul, zero_add, add_zero]

private lemma wComul_e2 (R : Type) [CommRing R] :
    wComul R (wE2 R) = wE0 R ⊗ₜ[R] wE2 R + wE2 R ⊗ₜ[R] wE0 R := by
  dsimp only [wComul, LinearMap.coe_mk, AddHom.coe_mk]
  change (0 : R) • (wE0 R ⊗ₜ[R] wE0 R) + (0 : R) • (wE0 R ⊗ₜ[R] wE1 R + wE1 R ⊗ₜ[R] wE0 R) +
    (1 : R) • (wE0 R ⊗ₜ[R] wE2 R + wE2 R ⊗ₜ[R] wE0 R) +
    (0 : R) • (wE0 R ⊗ₜ[R] wE3 R + wE3 R ⊗ₜ[R] wE0 R) = wE0 R ⊗ₜ[R] wE2 R + wE2 R ⊗ₜ[R] wE0 R
  simp only [one_smul, zero_smul, zero_add, add_zero]

private lemma wComul_e3 (R : Type) [CommRing R] :
    wComul R (wE3 R) = wE0 R ⊗ₜ[R] wE3 R + wE3 R ⊗ₜ[R] wE0 R := by
  dsimp only [wComul, LinearMap.coe_mk, AddHom.coe_mk]
  change (0 : R) • (wE0 R ⊗ₜ[R] wE0 R) + (0 : R) • (wE0 R ⊗ₜ[R] wE1 R + wE1 R ⊗ₜ[R] wE0 R) +
    (0 : R) • (wE0 R ⊗ₜ[R] wE2 R + wE2 R ⊗ₜ[R] wE0 R) +
    (1 : R) • (wE0 R ⊗ₜ[R] wE3 R + wE3 R ⊗ₜ[R] wE0 R) = wE0 R ⊗ₜ[R] wE3 R + wE3 R ⊗ₜ[R] wE0 R
  simp only [one_smul, zero_smul, zero_add]

private def wBialg (R : Type) [CommRing R] : BialgebraR R (WMod R) where
  mul := wMul R
  mul_assoc x y z := by
    change ((x.1 * y.1) * z.1, (x.1 * y.1) * z.2.1, (x.1 * y.1) * z.2.2.1, (x.1 * y.1) * z.2.2.2) =
      (x.1 * (y.1 * z.1), x.1 * (y.1 * z.2.1), x.1 * (y.1 * z.2.2.1), x.1 * (y.1 * z.2.2.2))
    simp only [mul_assoc]
  comul := wComul R
  comul_coassoc x := by
    change TensorProduct.assoc R (WMod R) (WMod R) (WMod R)
      (TensorProduct.map (wComul R) LinearMap.id
        (x.1 • (wE0 R ⊗ₜ[R] wE0 R) +
         x.2.1 • (wE0 R ⊗ₜ[R] wE1 R + wE1 R ⊗ₜ[R] wE0 R) +
         x.2.2.1 • (wE0 R ⊗ₜ[R] wE2 R + wE2 R ⊗ₜ[R] wE0 R) +
         x.2.2.2 • (wE0 R ⊗ₜ[R] wE3 R + wE3 R ⊗ₜ[R] wE0 R))) =
      TensorProduct.map LinearMap.id (wComul R)
        (x.1 • (wE0 R ⊗ₜ[R] wE0 R) +
         x.2.1 • (wE0 R ⊗ₜ[R] wE1 R + wE1 R ⊗ₜ[R] wE0 R) +
         x.2.2.1 • (wE0 R ⊗ₜ[R] wE2 R + wE2 R ⊗ₜ[R] wE0 R) +
         x.2.2.2 • (wE0 R ⊗ₜ[R] wE3 R + wE3 R ⊗ₜ[R] wE0 R))
    simp only [map_add, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
      wComul_e0, wComul_e1, wComul_e2, wComul_e3,
      TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul]
    abel
  bialg_compat x y := by
    change (x.1 * y.1) • (wE0 R ⊗ₜ[R] wE0 R) +
      (x.1 * y.2.1) • (wE0 R ⊗ₜ[R] wE1 R + wE1 R ⊗ₜ[R] wE0 R) +
      (x.1 * y.2.2.1) • (wE0 R ⊗ₜ[R] wE2 R + wE2 R ⊗ₜ[R] wE0 R) +
      (x.1 * y.2.2.2) • (wE0 R ⊗ₜ[R] wE3 R + wE3 R ⊗ₜ[R] wE0 R) =
      tensorMul (wMul R) (wMul R)
        (x.1 • (wE0 R ⊗ₜ[R] wE0 R) +
         x.2.1 • (wE0 R ⊗ₜ[R] wE1 R + wE1 R ⊗ₜ[R] wE0 R) +
         x.2.2.1 • (wE0 R ⊗ₜ[R] wE2 R + wE2 R ⊗ₜ[R] wE0 R) +
         x.2.2.2 • (wE0 R ⊗ₜ[R] wE3 R + wE3 R ⊗ₜ[R] wE0 R))
        (y.1 • (wE0 R ⊗ₜ[R] wE0 R) +
         y.2.1 • (wE0 R ⊗ₜ[R] wE1 R + wE1 R ⊗ₜ[R] wE0 R) +
         y.2.2.1 • (wE0 R ⊗ₜ[R] wE2 R + wE2 R ⊗ₜ[R] wE0 R) +
         y.2.2.2 • (wE0 R ⊗ₜ[R] wE3 R + wE3 R ⊗ₜ[R] wE0 R))
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, tensorMul_tmul,
      wMul_e0, wMul_e1, wMul_e2, wMul_e3,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, add_zero,
      smul_add, smul_smul]
    rw [mul_comm x.1 y.1, mul_comm x.1 y.2.1, mul_comm x.1 y.2.2.1, mul_comm x.1 y.2.2.2]

private def wDelta1 (R : Type) [CommRing R] : WMod R →ₗ[R] (WMod R ⊗[R] WMod R) where
  toFun x := x.2.2.2 • (wE1 R ⊗ₜ[R] wE2 R)
  map_add' x y := by
    simp only [Prod.snd_add, add_smul]
  map_smul' r x := by
    simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply, mul_smul]

private lemma wDelta1_e0 (R : Type) [CommRing R] : wDelta1 R (wE0 R) = 0 := by
  change (0 : R) • (wE1 R ⊗ₜ[R] wE2 R) = 0
  exact zero_smul R _

private lemma wDelta1_e1 (R : Type) [CommRing R] : wDelta1 R (wE1 R) = 0 := by
  change (0 : R) • (wE1 R ⊗ₜ[R] wE2 R) = 0
  exact zero_smul R _

private lemma wDelta1_e2 (R : Type) [CommRing R] : wDelta1 R (wE2 R) = 0 := by
  change (0 : R) • (wE1 R ⊗ₜ[R] wE2 R) = 0
  exact zero_smul R _

private lemma wDelta1_e3 (R : Type) [CommRing R] : wDelta1 R (wE3 R) = wE1 R ⊗ₜ[R] wE2 R := by
  change (1 : R) • (wE1 R ⊗ₜ[R] wE2 R) = wE1 R ⊗ₜ[R] wE2 R
  exact one_smul R _

private def wAntisym (R : Type) [CommRing R] : (WMod R ⊗[R] WMod R) →ₗ[R] R :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1
          map_add' := fun b₁ b₂ => by
            simp only [Prod.fst_add, Prod.snd_add]; ring
          map_smul' := fun r b => by
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun a₁ a₂ => by
        apply LinearMap.ext; intro b
        dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Prod.fst_add, Prod.snd_add]
        ring
      map_smul' := fun r a => by
        apply LinearMap.ext; intro b
        dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        ring }

private lemma wAntisym_symm (R : Type) [CommRing R] (a b : WMod R) :
    wAntisym R (a ⊗ₜ[R] b + b ⊗ₜ[R] a) = 0 := by
  rw [map_add]
  change (a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1) + (b.2.1 * a.2.2.1 - b.2.2.1 * a.2.1) = 0
  ring

private lemma wAntisym_comul (R : Type) [CommRing R] (x : WMod R) :
    wAntisym R (wComul R x) = 0 := by
  change wAntisym R
    (x.1 • (wE0 R ⊗ₜ[R] wE0 R) +
     x.2.1 • (wE0 R ⊗ₜ[R] wE1 R + wE1 R ⊗ₜ[R] wE0 R) +
     x.2.2.1 • (wE0 R ⊗ₜ[R] wE2 R + wE2 R ⊗ₜ[R] wE0 R) +
     x.2.2.2 • (wE0 R ⊗ₜ[R] wE3 R + wE3 R ⊗ₜ[R] wE0 R)) = 0
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    wAntisym_symm, wAntisym_symm, wAntisym_symm, smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero]
  change x.1 * ((0 : R) * 0 - 0 * 0) = 0
  ring

private lemma wBialg_witness (R : Type) [CommRing R] [Nontrivial R] :
    IsFirstOrderBialgDef (wBialg R) 0 (wDelta1 R) ∧
      ¬ AreGaugeEquiv (wBialg R) (0, 0) (0, wDelta1 R) := by
  constructor
  · rw [isFirstOrderBialgDef_iff, LinearMap.mem_ker]
    apply Prod.ext
    · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
      change (wBialg R).mul x 0 - 0 + 0 - (wBialg R).mul 0 z = 0
      simp only [map_zero, LinearMap.zero_apply, sub_zero, add_zero]
    · apply Prod.ext
      · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
        change wComul R 0 + (x.1 * y.2.2.2) • (wE1 R ⊗ₜ[R] wE2 R) -
          tensorMul (wMul R) (wMul R)
            (x.1 • (wE0 R ⊗ₜ[R] wE0 R) +
             x.2.1 • (wE0 R ⊗ₜ[R] wE1 R + wE1 R ⊗ₜ[R] wE0 R) +
             x.2.2.1 • (wE0 R ⊗ₜ[R] wE2 R + wE2 R ⊗ₜ[R] wE0 R) +
             x.2.2.2 • (wE0 R ⊗ₜ[R] wE3 R + wE3 R ⊗ₜ[R] wE0 R))
            (y.2.2.2 • (wE1 R ⊗ₜ[R] wE2 R)) -
          tensorMul (wMul R) (wMul R)
            (x.2.2.2 • (wE1 R ⊗ₜ[R] wE2 R))
            (y.1 • (wE0 R ⊗ₜ[R] wE0 R) +
             y.2.1 • (wE0 R ⊗ₜ[R] wE1 R + wE1 R ⊗ₜ[R] wE0 R) +
             y.2.2.1 • (wE0 R ⊗ₜ[R] wE2 R + wE2 R ⊗ₜ[R] wE0 R) +
             y.2.2.2 • (wE0 R ⊗ₜ[R] wE3 R + wE3 R ⊗ₜ[R] wE0 R)) -
          tensorMul 0 (wMul R) (wComul R x) (wComul R y) -
          tensorMul (wMul R) 0 (wComul R x) (wComul R y) = 0
        have h0L : ∀ u v : WMod R ⊗[R] WMod R, tensorMul (0 : WMod R →ₗ[R] WMod R →ₗ[R] WMod R) (wMul R) u v = 0 := by
          intro u v
          induction u using TensorProduct.induction_on with
          | zero => simp
          | tmul a b =>
            induction v using TensorProduct.induction_on with
            | zero => simp
            | tmul c d =>
              rw [tensorMul_tmul]
              simp only [LinearMap.zero_apply, TensorProduct.zero_tmul]
            | add w₁ w₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, add_zero]
          | add w₁ w₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
        have h0R : ∀ u v : WMod R ⊗[R] WMod R, tensorMul (wMul R) (0 : WMod R →ₗ[R] WMod R →ₗ[R] WMod R) u v = 0 := by
          intro u v
          induction u using TensorProduct.induction_on with
          | zero => simp
          | tmul a b =>
            induction v using TensorProduct.induction_on with
            | zero => simp
            | tmul c d =>
              rw [tensorMul_tmul]
              simp only [LinearMap.zero_apply, TensorProduct.tmul_zero]
            | add w₁ w₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, add_zero]
          | add w₁ w₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
        rw [h0L, h0R, map_zero, zero_add]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, tensorMul_tmul,
          wMul_e0, wMul_e1, wMul_e2, wMul_e3,
          TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, add_zero,
          smul_smul, sub_zero]
        rw [mul_comm x.1 y.2.2.2, sub_self]
      · apply LinearMap.ext; intro x
        change TensorProduct.assoc R (WMod R) (WMod R) (WMod R)
          (TensorProduct.map (wComul R) LinearMap.id (x.2.2.2 • (wE1 R ⊗ₜ[R] wE2 R)) +
           TensorProduct.map (wDelta1 R) LinearMap.id
             (x.1 • (wE0 R ⊗ₜ[R] wE0 R) +
              x.2.1 • (wE0 R ⊗ₜ[R] wE1 R + wE1 R ⊗ₜ[R] wE0 R) +
              x.2.2.1 • (wE0 R ⊗ₜ[R] wE2 R + wE2 R ⊗ₜ[R] wE0 R) +
              x.2.2.2 • (wE0 R ⊗ₜ[R] wE3 R + wE3 R ⊗ₜ[R] wE0 R))) -
          (TensorProduct.map LinearMap.id (wComul R) (x.2.2.2 • (wE1 R ⊗ₜ[R] wE2 R)) +
           TensorProduct.map LinearMap.id (wDelta1 R)
             (x.1 • (wE0 R ⊗ₜ[R] wE0 R) +
              x.2.1 • (wE0 R ⊗ₜ[R] wE1 R + wE1 R ⊗ₜ[R] wE0 R) +
              x.2.2.1 • (wE0 R ⊗ₜ[R] wE2 R + wE2 R ⊗ₜ[R] wE0 R) +
              x.2.2.2 • (wE0 R ⊗ₜ[R] wE3 R + wE3 R ⊗ₜ[R] wE0 R))) = 0
        simp only [map_add, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
          wComul_e1, wComul_e2, wDelta1_e0, wDelta1_e1, wDelta1_e2, wDelta1_e3,
          TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, add_zero, zero_add,
          TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul, smul_add]
        abel
  · intro htriv
    rw [areGaugeEquiv_iff, LinearMap.mem_range] at htriv
    rcases htriv with ⟨f, hf⟩
    have h2 : (gsDiff1 (wBialg R) f).2 (wE3 R) = wDelta1 R (wE3 R) := by
      have h := congrArg (fun p => p.2 (wE3 R)) hf
      simpa only [Prod.snd_sub, LinearMap.sub_apply, LinearMap.zero_apply, sub_zero] using h
    have hval := congrArg (wAntisym R) h2
    have hlhs : wAntisym R ((gsDiff1 (wBialg R) f).2 (wE3 R)) = 0 := by
      change wAntisym R
        (TensorProduct.map f LinearMap.id (wComul R (wE3 R)) +
          TensorProduct.map LinearMap.id f (wComul R (wE3 R)) -
          wComul R (f (wE3 R))) = 0
      rw [map_sub, wAntisym_comul, sub_zero, wComul_e3]
      simp only [map_add, TensorProduct.map_tmul, LinearMap.id_apply]
      have hrearr :
          (f (wE0 R) ⊗ₜ[R] wE3 R + f (wE3 R) ⊗ₜ[R] wE0 R) +
            (wE0 R ⊗ₜ[R] f (wE3 R) + wE3 R ⊗ₜ[R] f (wE0 R)) =
          (f (wE0 R) ⊗ₜ[R] wE3 R + wE3 R ⊗ₜ[R] f (wE0 R)) +
            (wE0 R ⊗ₜ[R] f (wE3 R) + f (wE3 R) ⊗ₜ[R] wE0 R) := by abel
      rw [← map_add, ← map_add, ← map_add, hrearr, map_add, wAntisym_symm, wAntisym_symm, add_zero]
    have hrhs : wAntisym R (wDelta1 R (wE3 R)) = (1 : R) := by
      rw [wDelta1_e3]
      change (1 : R) * 1 - 0 * 0 = 1
      ring
    rw [hlhs, hrhs] at hval
    exact zero_ne_one hval

end OMA.P_mo_450292

theorem OMA.solution : type_of% @OMA.S_mo_450292.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R M _ _ _ H f
    exact OMA.P_mo_450292.gsDiff2_gsDiff1 H f
  · intro R M _ _ _ H μ₁ Δ₁
    exact OMA.P_mo_450292.isFirstOrderBialgDef_iff H μ₁ Δ₁
  · intro R M _ _ _ H d d'
    exact OMA.P_mo_450292.areGaugeEquiv_iff H d d'
  · intro R M _ _ _ H d d'
    constructor
    · intro h
      have hq : (LinearMap.range (OMA.S_mo_450292.gsDiff1 H)).mkQ d.1 =
          (LinearMap.range (OMA.S_mo_450292.gsDiff1 H)).mkQ d'.1 := congrArg Subtype.val h
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
        ← Submodule.neg_mem_iff, neg_sub] at hq
      exact (OMA.P_mo_450292.areGaugeEquiv_iff H d.1 d'.1).mpr hq
    · intro h
      have hq := (OMA.P_mo_450292.areGaugeEquiv_iff H d.1 d'.1).mp h
      rw [← neg_sub d.1 d'.1, Submodule.neg_mem_iff, ← Submodule.Quotient.eq,
        ← Submodule.mkQ_apply, ← Submodule.mkQ_apply] at hq
      exact Subtype.ext hq
  · intro R _ _
    exact ⟨OMA.P_mo_450292.WMod R, inferInstance, inferInstance,
      OMA.P_mo_450292.wBialg R, OMA.P_mo_450292.wDelta1 R,
      OMA.P_mo_450292.wBialg_witness R⟩
