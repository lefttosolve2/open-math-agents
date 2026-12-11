import OMAStatements.S_mo_361809
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Group.Completion
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Topology.Algebra.UniformRing

open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace OMA.P_mo_361809

open OMA.S_mo_361809

/-! ### 1. Finite-dimensional Hilbert space operators and block-diagonal embeddings -/

private abbrev Hilb (k : ℕ) : Type := EuclideanSpace ℂ (Fin k)

private abbrev EndH (k : ℕ) : Type := Hilb k →L[ℂ] Hilb k



private def fibA : ℕ → ℕ
  | 0 => 1
  | n + 1 => fibA n + fibB n
where
  fibB : ℕ → ℕ
    | 0 => 1
    | n + 1 => fibA n

private abbrev fibB : ℕ → ℕ := fibA.fibB

private lemma fibA_pos : ∀ n, 0 < fibA n
  | 0 => by decide
  | n + 1 => Nat.add_pos_left (fibA_pos n) _

private lemma fibB_pos : ∀ n, 0 < fibB n
  | 0 => by decide
  | n + 1 => fibA_pos n

private abbrev FibAlg (n : ℕ) : Type := EndH (fibA n) × EndH (fibB n)

private abbrev instCStarAlgebraFibAlg (n : ℕ) : CStarAlgebra (FibAlg n) := {}

/-! #### Isometric inclusions and orthogonal projections on `Hilb (a + b)` -/

private def inlL (a b : ℕ) : Hilb a →L[ℂ] Hilb (a + b) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (WithLp.equiv 2 (Fin (a + b) → ℂ)).symm
        (Fin.addCases (fun i => v i) (fun _ => 0))
      map_add' := fun v w => by
        ext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
      map_smul' := fun c v => by
        ext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp }

private def inrL (a b : ℕ) : Hilb b →L[ℂ] Hilb (a + b) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (WithLp.equiv 2 (Fin (a + b) → ℂ)).symm
        (Fin.addCases (fun _ => 0) (fun j => w j))
      map_add' := fun v w => by
        ext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
      map_smul' := fun c v => by
        ext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp }

private def projL (a b : ℕ) : Hilb (a + b) →L[ℂ] Hilb a :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (WithLp.equiv 2 (Fin a → ℂ)).symm (fun i => u (Fin.castAdd b i))
      map_add' := fun u v => by ext i; simp
      map_smul' := fun c u => by ext i; simp }

private def projR (a b : ℕ) : Hilb (a + b) →L[ℂ] Hilb b :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (WithLp.equiv 2 (Fin b → ℂ)).symm (fun j => u (Fin.natAdd a j))
      map_add' := fun u v => by ext j; simp
      map_smul' := fun c u => by ext j; simp }

private lemma projL_comp_inlL (a b : ℕ) : (projL a b).comp (inlL a b) = 1 := by
  ext v i; simp [projL, inlL]

private lemma projR_comp_inrL (a b : ℕ) : (projR a b).comp (inrL a b) = 1 := by
  ext w j; simp [projR, inrL]

private lemma projL_comp_inrL (a b : ℕ) : (projL a b).comp (inrL a b) = 0 := by
  ext w i; simp [projL, inrL]

private lemma projR_comp_inlL (a b : ℕ) : (projR a b).comp (inlL a b) = 0 := by
  ext v j; simp [projR, inlL]

private lemma inlL_projL_add_inrL_projR (a b : ℕ) :
    (inlL a b).comp (projL a b) + (inrL a b).comp (projR a b) = 1 := by
  ext u k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [inlL, inrL, projL, projR]

private lemma inner_inlL_eq (a b : ℕ) (v : Hilb a) (u : Hilb (a + b)) :
    ⟪inlL a b v, u⟫_ℂ = ⟪v, projL a b u⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_add]
  simp [inlL, projL]

private lemma inner_inrL_eq (a b : ℕ) (w : Hilb b) (u : Hilb (a + b)) :
    ⟪inrL a b w, u⟫_ℂ = ⟪w, projR a b u⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_add]
  simp [inrL, projR]

private lemma adjoint_inlL (a b : ℕ) : (inlL a b).adjoint = projL a b := by
  apply ContinuousLinearMap.ext; intro u
  apply ext_inner_left ℂ; intro v
  rw [ContinuousLinearMap.adjoint_inner_right, inner_inlL_eq]

private lemma adjoint_inrL (a b : ℕ) : (inrL a b).adjoint = projR a b := by
  apply ContinuousLinearMap.ext; intro u
  apply ext_inner_left ℂ; intro w
  rw [ContinuousLinearMap.adjoint_inner_right, inner_inrL_eq]

private lemma adjoint_projL (a b : ℕ) : (projL a b).adjoint = inlL a b := by
  rw [← adjoint_inlL, ContinuousLinearMap.adjoint_adjoint]

private lemma adjoint_projR (a b : ℕ) : (projR a b).adjoint = inrL a b := by
  rw [← adjoint_inrL, ContinuousLinearMap.adjoint_adjoint]

private lemma norm_sq_add_proj (a b : ℕ) (u : Hilb (a + b)) :
    ‖u‖ ^ 2 = ‖projL a b u‖ ^ 2 + ‖projR a b u‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, projL, projR,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rfl

private lemma norm_inlL (a b : ℕ) (v : Hilb a) : ‖inlL a b v‖ = ‖v‖ := by
  have h : ‖inlL a b v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_add_proj]
    have h1 : projL a b (inlL a b v) = v := by
      simpa using congrArg (fun f : Hilb a →L[ℂ] Hilb a => f v) (projL_comp_inlL a b)
    have h2 : projR a b (inlL a b v) = 0 := by
      simpa using congrArg (fun f : Hilb a →L[ℂ] Hilb b => f v) (projR_comp_inlL a b)
    rw [h1, h2, norm_zero, zero_pow two_ne_zero, add_zero]
  nlinarith [norm_nonneg (inlL a b v), norm_nonneg v]

private lemma norm_inrL (a b : ℕ) (w : Hilb b) : ‖inrL a b w‖ = ‖w‖ := by
  have h : ‖inrL a b w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_add_proj]
    have h1 : projL a b (inrL a b w) = 0 := by
      simpa using congrArg (fun f : Hilb b →L[ℂ] Hilb a => f w) (projL_comp_inrL a b)
    have h2 : projR a b (inrL a b w) = w := by
      simpa using congrArg (fun f : Hilb b →L[ℂ] Hilb b => f w) (projR_comp_inrL a b)
    rw [h1, h2, norm_zero, zero_pow two_ne_zero, zero_add]
  nlinarith [norm_nonneg (inrL a b w), norm_nonneg w]

private def blockDiag {a b : ℕ} (X : EndH a) (Y : EndH b) : EndH (a + b) :=
  (inlL a b).comp (X.comp (projL a b)) + (inrL a b).comp (Y.comp (projR a b))

private lemma blockDiag_apply_projL {a b : ℕ} (X : EndH a) (Y : EndH b) (u : Hilb (a + b)) :
    projL a b (blockDiag X Y u) = X (projL a b u) := by
  have h1 : (projL a b).comp (inlL a b) = 1 := projL_comp_inlL a b
  have h2 : (projL a b).comp (inrL a b) = 0 := projL_comp_inrL a b
  calc projL a b (blockDiag X Y u)
      = ((projL a b).comp (inlL a b)) (X (projL a b u)) +
          ((projL a b).comp (inrL a b)) (Y (projR a b u)) := by
        simp [blockDiag]
    _ = X (projL a b u) := by simp [h1, h2]

private lemma blockDiag_apply_projR {a b : ℕ} (X : EndH a) (Y : EndH b) (u : Hilb (a + b)) :
    projR a b (blockDiag X Y u) = Y (projR a b u) := by
  have h1 : (projR a b).comp (inlL a b) = 0 := projR_comp_inlL a b
  have h2 : (projR a b).comp (inrL a b) = 1 := projR_comp_inrL a b
  calc projR a b (blockDiag X Y u)
      = ((projR a b).comp (inlL a b)) (X (projL a b u)) +
          ((projR a b).comp (inrL a b)) (Y (projR a b u)) := by
        simp [blockDiag]
    _ = Y (projR a b u) := by simp [h1, h2]

private lemma blockDiag_apply_inlL {a b : ℕ} (X : EndH a) (Y : EndH b) (v : Hilb a) :
    blockDiag X Y (inlL a b v) = inlL a b (X v) := by
  have h1 : projL a b (inlL a b v) = v := by
    simpa using congrArg (fun f : Hilb a →L[ℂ] Hilb a => f v) (projL_comp_inlL a b)
  have h2 : projR a b (inlL a b v) = 0 := by
    simpa using congrArg (fun f : Hilb a →L[ℂ] Hilb b => f v) (projR_comp_inlL a b)
  simp [blockDiag, h1, h2]

private lemma blockDiag_apply_inrL {a b : ℕ} (X : EndH a) (Y : EndH b) (w : Hilb b) :
    blockDiag X Y (inrL a b w) = inrL a b (Y w) := by
  have h1 : projL a b (inrL a b w) = 0 := by
    simpa using congrArg (fun f : Hilb b →L[ℂ] Hilb a => f w) (projL_comp_inrL a b)
  have h2 : projR a b (inrL a b w) = w := by
    simpa using congrArg (fun f : Hilb b →L[ℂ] Hilb b => f w) (projR_comp_inrL a b)
  simp [blockDiag, h1, h2]

private lemma blockDiag_one (a b : ℕ) : blockDiag (1 : EndH a) (1 : EndH b) = 1 := by
  apply ContinuousLinearMap.ext; intro u
  simpa [blockDiag] using congrArg (fun f : EndH (a + b) => f u) (inlL_projL_add_inrL_projR a b)

private lemma blockDiag_zero (a b : ℕ) : blockDiag (0 : EndH a) (0 : EndH b) = 0 := by
  ext u; simp [blockDiag]

private lemma blockDiag_smul {a b : ℕ} (c : ℂ) (X : EndH a) (Y : EndH b) :
    blockDiag (c • X) (c • Y) = c • blockDiag X Y := by
  ext u; simp [blockDiag]

private lemma blockDiag_add {a b : ℕ} (X₁ X₂ : EndH a) (Y₁ Y₂ : EndH b) :
    blockDiag (X₁ + X₂) (Y₁ + Y₂) = blockDiag X₁ Y₁ + blockDiag X₂ Y₂ := by
  ext u k
  simp [blockDiag]
  ring

private lemma blockDiag_mul {a b : ℕ} (X₁ X₂ : EndH a) (Y₁ Y₂ : EndH b) :
    blockDiag (X₁ * X₂) (Y₁ * Y₂) = blockDiag X₁ Y₁ * blockDiag X₂ Y₂ := by
  apply ContinuousLinearMap.ext; intro u
  have hu : u = inlL a b (projL a b u) + inrL a b (projR a b u) := by
    simpa using (congrArg (fun f : EndH (a + b) => f u) (inlL_projL_add_inrL_projR a b)).symm
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  change blockDiag (X₁ * X₂) (Y₁ * Y₂) _ = blockDiag X₁ Y₁ (blockDiag X₂ Y₂ _)
  simp only [map_add, blockDiag_apply_inlL, blockDiag_apply_inrL]
  rfl

private lemma blockDiag_star {a b : ℕ} (X : EndH a) (Y : EndH b) :
    star (blockDiag X Y) = blockDiag (star X) (star Y) := by
  change (blockDiag X Y).adjoint = blockDiag X.adjoint Y.adjoint
  simp only [blockDiag, map_add, ContinuousLinearMap.adjoint_comp,
    adjoint_inlL, adjoint_inrL, adjoint_projL, adjoint_projR, ContinuousLinearMap.comp_assoc]

private lemma norm_blockDiag {a b : ℕ} (X : EndH a) (Y : EndH b) :
    ‖blockDiag X Y‖ = max ‖X‖ ‖Y‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg X) (le_max_left _ _))
    intro u
    have hsq : ‖blockDiag X Y u‖ ^ 2 ≤ (max ‖X‖ ‖Y‖ * ‖u‖) ^ 2 := by
      rw [norm_sq_add_proj, blockDiag_apply_projL, blockDiag_apply_projR, mul_pow,
        norm_sq_add_proj a b u, mul_add]
      have hX : ‖X (projL a b u)‖ ^ 2 ≤ (max ‖X‖ ‖Y‖) ^ 2 * ‖projL a b u‖ ^ 2 := by
        have h1 : ‖X (projL a b u)‖ ≤ max ‖X‖ ‖Y‖ * ‖projL a b u‖ :=
          (X.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        nlinarith [norm_nonneg (X (projL a b u)), norm_nonneg (projL a b u),
          le_trans (norm_nonneg X) (le_max_left ‖X‖ ‖Y‖)]
      have hY : ‖Y (projR a b u)‖ ^ 2 ≤ (max ‖X‖ ‖Y‖) ^ 2 * ‖projR a b u‖ ^ 2 := by
        have h1 : ‖Y (projR a b u)‖ ≤ max ‖X‖ ‖Y‖ * ‖projR a b u‖ :=
          (Y.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
        nlinarith [norm_nonneg (Y (projR a b u)), norm_nonneg (projR a b u),
          le_trans (norm_nonneg Y) (le_max_right ‖X‖ ‖Y‖)]
      linarith
    have hnn : 0 ≤ max ‖X‖ ‖Y‖ * ‖u‖ :=
      mul_nonneg (le_trans (norm_nonneg X) (le_max_left _ _)) (norm_nonneg u)
    nlinarith [norm_nonneg (blockDiag X Y u)]
  · apply max_le
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro v
      calc ‖X v‖ = ‖inlL a b (X v)‖ := (norm_inlL a b (X v)).symm
        _ = ‖blockDiag X Y (inlL a b v)‖ := by rw [blockDiag_apply_inlL]
        _ ≤ ‖blockDiag X Y‖ * ‖inlL a b v‖ := (blockDiag X Y).le_opNorm _
        _ = ‖blockDiag X Y‖ * ‖v‖ := by rw [norm_inlL]
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro w
      calc ‖Y w‖ = ‖inrL a b (Y w)‖ := (norm_inrL a b (Y w)).symm
        _ = ‖blockDiag X Y (inrL a b w)‖ := by rw [blockDiag_apply_inrL]
        _ ≤ ‖blockDiag X Y‖ * ‖inrL a b w‖ := (blockDiag X Y).le_opNorm _
        _ = ‖blockDiag X Y‖ * ‖w‖ := by rw [norm_inrL]

/-! ### 2. The Fibonacci direct sequence `(FibAlg n, fibMap n)` -/

private def fibMap (n : ℕ) : FibAlg n →⋆ₐ[ℂ] FibAlg (n + 1) where
  toFun p := (blockDiag p.1 p.2, p.1)
  map_one' := Prod.ext (blockDiag_one _ _) rfl
  map_mul' p q := Prod.ext (blockDiag_mul _ _ _ _) rfl
  map_zero' := Prod.ext (blockDiag_zero _ _) rfl
  map_add' p q := Prod.ext (blockDiag_add _ _ _ _) rfl
  commutes' c := Prod.ext (by
    change blockDiag (algebraMap ℂ (EndH (fibA n)) c) (algebraMap ℂ (EndH (fibB n)) c) =
      algebraMap ℂ (EndH (fibA n + fibB n)) c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, blockDiag_smul, blockDiag_one]) rfl
  map_star' p := Prod.ext (blockDiag_star p.1 p.2).symm rfl

private lemma norm_fibMap (n : ℕ) (p : FibAlg n) : ‖fibMap n p‖ = ‖p‖ := by
  change max ‖blockDiag p.1 p.2‖ ‖p.1‖ = max ‖p.1‖ ‖p.2‖
  rw [norm_blockDiag]
  exact max_eq_left (le_max_left _ _)

private def fibMapTo (m : ℕ) : ∀ {n : ℕ}, m ≤ n → (FibAlg m →⋆ₐ[ℂ] FibAlg n)
  | 0, h =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    hm ▸ StarAlgHom.id ℂ (FibAlg m)
  | n + 1, h =>
    if heq : m = n + 1 then
      heq ▸ StarAlgHom.id ℂ (FibAlg m)
    else
      (fibMap n).comp (fibMapTo m (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)))

private lemma fibMapTo_refl (m : ℕ) : fibMapTo m (le_refl m) = StarAlgHom.id ℂ (FibAlg m) := by
  cases m with
  | zero => rfl
  | succ m => simp [fibMapTo]

private lemma fibMapTo_succ {m n : ℕ} (h : m ≤ n) :
    fibMapTo m (Nat.le_succ_of_le h) = (fibMap n).comp (fibMapTo m h) := by
  have hne : m ≠ n + 1 := by omega
  simp [fibMapTo, hne]

private lemma fibMapTo_trans {m n k : ℕ} (h1 : m ≤ n) (h2 : n ≤ k) :
    (fibMapTo n h2).comp (fibMapTo m h1) = fibMapTo m (h1.trans h2) := by
  induction k with
  | zero =>
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm; subst hn
    rw [fibMapTo_refl]
    apply StarAlgHom.ext; intro x; rfl
  | succ k ih =>
    by_cases hnk : n = k + 1
    · subst hnk
      rw [fibMapTo_refl]
      apply StarAlgHom.ext; intro x; rfl
    · have h2' : n ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h2 hnk)
      rw [fibMapTo_succ h2', fibMapTo_succ (h1.trans h2'), StarAlgHom.comp_assoc, ih h2']

private lemma norm_fibMapTo {m n : ℕ} (h : m ≤ n) (x : FibAlg m) :
    ‖fibMapTo m h x‖ = ‖x‖ := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rw [fibMapTo_refl]; rfl
  | succ n ih =>
    by_cases hmn : m = n + 1
    · subst hmn; rw [fibMapTo_refl]; rfl
    · have h' : m ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hmn)
      rw [fibMapTo_succ h']
      exact (norm_fibMap n _).trans (ih h')

private lemma fibMapTo_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (fibMapTo m h) := by
  intro x y hxy
  have h0 : ‖x - y‖ = 0 := by
    rw [← norm_fibMapTo h (x - y), map_sub, hxy, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-! ### 3. Algebraic direct limit `FibAlgLim` -/

private structure RawLim : Type where
  idx : ℕ
  val : FibAlg idx

private def rawRel (a b : RawLim) : Prop :=
  fibMapTo a.idx (le_max_left a.idx b.idx) a.val =
    fibMapTo b.idx (le_max_right a.idx b.idx) b.val

private lemma rawRel_iff_exists {a b : RawLim} :
    rawRel a b ↔ ∃ (k : ℕ) (ha : a.idx ≤ k) (hb : b.idx ≤ k),
      fibMapTo a.idx ha a.val = fibMapTo b.idx hb b.val := by
  constructor
  · intro h
    exact ⟨max a.idx b.idx, le_max_left _ _, le_max_right _ _, h⟩
  · rintro ⟨k, ha, hb, h⟩
    have hm : max a.idx b.idx ≤ k := max_le ha hb
    apply fibMapTo_injective hm
    have h1 : fibMapTo (max a.idx b.idx) hm (fibMapTo a.idx (le_max_left a.idx b.idx) a.val) =
        fibMapTo a.idx ha a.val := by
      simpa using congrArg (fun f : FibAlg a.idx →⋆ₐ[ℂ] FibAlg k => f a.val)
        (fibMapTo_trans (le_max_left a.idx b.idx) hm)
    have h2 : fibMapTo (max a.idx b.idx) hm (fibMapTo b.idx (le_max_right a.idx b.idx) b.val) =
        fibMapTo b.idx hb b.val := by
      simpa using congrArg (fun f : FibAlg b.idx →⋆ₐ[ℂ] FibAlg k => f b.val)
        (fibMapTo_trans (le_max_right a.idx b.idx) hm)
    rw [h1, h2, h]

private def rawSetoid : Setoid RawLim where
  r := rawRel
  iseqv :=
    { refl := fun _ => rfl
      symm := fun {a b} h => by
        rw [rawRel_iff_exists] at h ⊢
        rcases h with ⟨k, ha, hb, h⟩
        exact ⟨k, hb, ha, h.symm⟩
      trans := fun {a b c} hab hbc => by
        rw [rawRel_iff_exists] at hab hbc ⊢
        rcases hab with ⟨k1, ha1, hb1, h1⟩
        rcases hbc with ⟨k2, hb2, hc2, h2⟩
        let k := max k1 k2
        have hk1 : k1 ≤ k := le_max_left _ _
        have hk2 : k2 ≤ k := le_max_right _ _
        refine ⟨k, ha1.trans hk1, hc2.trans hk2, ?_⟩
        have e1 : fibMapTo a.idx (ha1.trans hk1) a.val =
            fibMapTo k1 hk1 (fibMapTo a.idx ha1 a.val) := by
          simpa using (congrArg (fun f : FibAlg a.idx →⋆ₐ[ℂ] FibAlg k => f a.val)
            (fibMapTo_trans ha1 hk1)).symm
        have e2 : fibMapTo b.idx (hb1.trans hk1) b.val =
            fibMapTo k1 hk1 (fibMapTo b.idx hb1 b.val) := by
          simpa using (congrArg (fun f : FibAlg b.idx →⋆ₐ[ℂ] FibAlg k => f b.val)
            (fibMapTo_trans hb1 hk1)).symm
        have e3 : fibMapTo b.idx (hb2.trans hk2) b.val =
            fibMapTo k2 hk2 (fibMapTo b.idx hb2 b.val) := by
          simpa using (congrArg (fun f : FibAlg b.idx →⋆ₐ[ℂ] FibAlg k => f b.val)
            (fibMapTo_trans hb2 hk2)).symm
        have e4 : fibMapTo c.idx (hc2.trans hk2) c.val =
            fibMapTo k2 hk2 (fibMapTo c.idx hc2 c.val) := by
          simpa using (congrArg (fun f : FibAlg c.idx →⋆ₐ[ℂ] FibAlg k => f c.val)
            (fibMapTo_trans hc2 hk2)).symm
        rw [e1, h1, ← e2, e3, h2, ← e4] }

private abbrev FibAlgLim : Type := Quotient rawSetoid

private def mkLim (n : ℕ) (x : FibAlg n) : FibAlgLim := Quotient.mk rawSetoid ⟨n, x⟩

private lemma mkLim_eq_iff {m n : ℕ} {x : FibAlg m} {y : FibAlg n} :
    mkLim m x = mkLim n y ↔
      fibMapTo m (le_max_left m n) x = fibMapTo n (le_max_right m n) y :=
  Quotient.eq (r := rawSetoid)

private lemma mkLim_fibMapTo {m n : ℕ} (h : m ≤ n) (x : FibAlg m) :
    mkLim n (fibMapTo m h x) = mkLim m x := by
  apply Quotient.sound
  change rawRel _ _
  rw [rawRel_iff_exists]
  exact ⟨n, le_refl n, h, by rw [fibMapTo_refl]; rfl⟩

private lemma mkLim_eq_of_eq_idx {n : ℕ} {x y : FibAlg n} :
    mkLim n x = mkLim n y ↔ x = y := by
  rw [mkLim_eq_iff]
  constructor
  · intro h; exact fibMapTo_injective (le_max_left n n) h
  · intro h; rw [h]

private lemma norm_raw_congr {a b : RawLim} (h : rawRel a b) : ‖a.val‖ = ‖b.val‖ := by
  rw [← norm_fibMapTo (le_max_left a.idx b.idx) a.val, h,
    norm_fibMapTo (le_max_right a.idx b.idx) b.val]

private def addLim : FibAlgLim → FibAlgLim → FibAlgLim :=
  Quotient.lift₂ (fun a b => mkLim (max a.idx b.idx)
      (fibMapTo a.idx (le_max_left a.idx b.idx) a.val +
        fibMapTo b.idx (le_max_right a.idx b.idx) b.val))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      rw [mkLim_eq_iff]
      change rawRel a₁ a₂ at ha
      change rawRel b₁ b₂ at hb
      rw [rawRel_iff_exists] at ha hb
      rcases ha with ⟨k1, ha1, ha2, hha⟩
      rcases hb with ⟨k2, hb1, hb2, hhb⟩
      let m1 := max a₁.idx b₁.idx
      let m2 := max a₂.idx b₂.idx
      let k := max (max m1 m2) (max k1 k2)
      have hm1k : max m1 m2 ≤ k := le_max_left _ _
      apply fibMapTo_injective hm1k
      simp only [map_add]
      have liftEq : ∀ (r : RawLim) (hr1 : r.idx ≤ m1) (hrk : r.idx ≤ k),
          fibMapTo (max m1 m2) hm1k (fibMapTo m1 (le_max_left m1 m2) (fibMapTo r.idx hr1 r.val)) =
            fibMapTo r.idx hrk r.val := by
        intro r hr1 hrk
        have h1 := congrArg (fun f : FibAlg r.idx →⋆ₐ[ℂ] FibAlg (max m1 m2) => f r.val)
          (fibMapTo_trans hr1 (le_max_left m1 m2))
        have h2 := congrArg (fun f : FibAlg r.idx →⋆ₐ[ℂ] FibAlg k => f r.val)
          (fibMapTo_trans (hr1.trans (le_max_left m1 m2)) hm1k)
        simpa [StarAlgHom.comp_apply] using (congrArg (fibMapTo (max m1 m2) hm1k) h1).trans h2
      have liftEq2 : ∀ (r : RawLim) (hr2 : r.idx ≤ m2) (hrk : r.idx ≤ k),
          fibMapTo (max m1 m2) hm1k (fibMapTo m2 (le_max_right m1 m2) (fibMapTo r.idx hr2 r.val)) =
            fibMapTo r.idx hrk r.val := by
        intro r hr2 hrk
        have h1 := congrArg (fun f : FibAlg r.idx →⋆ₐ[ℂ] FibAlg (max m1 m2) => f r.val)
          (fibMapTo_trans hr2 (le_max_right m1 m2))
        have h2 := congrArg (fun f : FibAlg r.idx →⋆ₐ[ℂ] FibAlg k => f r.val)
          (fibMapTo_trans (hr2.trans (le_max_right m1 m2)) hm1k)
        simpa [StarAlgHom.comp_apply] using (congrArg (fibMapTo (max m1 m2) hm1k) h1).trans h2
      have hk1 : k1 ≤ k := (le_max_left k1 k2).trans (le_max_right _ _)
      have hk2 : k2 ≤ k := (le_max_right k1 k2).trans (le_max_right _ _)
      have eqA : fibMapTo a₁.idx (ha1.trans hk1) a₁.val = fibMapTo a₂.idx (ha2.trans hk1) a₂.val := by
        have e1 := congrArg (fun f : FibAlg a₁.idx →⋆ₐ[ℂ] FibAlg k => f a₁.val) (fibMapTo_trans ha1 hk1)
        have e2 := congrArg (fun f : FibAlg a₂.idx →⋆ₐ[ℂ] FibAlg k => f a₂.val) (fibMapTo_trans ha2 hk1)
        simpa [StarAlgHom.comp_apply, hha] using
          e1.symm.trans ((congrArg (fibMapTo k1 hk1) hha).trans e2)
      have eqB : fibMapTo b₁.idx (hb1.trans hk2) b₁.val = fibMapTo b₂.idx (hb2.trans hk2) b₂.val := by
        have e1 := congrArg (fun f : FibAlg b₁.idx →⋆ₐ[ℂ] FibAlg k => f b₁.val) (fibMapTo_trans hb1 hk2)
        have e2 := congrArg (fun f : FibAlg b₂.idx →⋆ₐ[ℂ] FibAlg k => f b₂.val) (fibMapTo_trans hb2 hk2)
        simpa [StarAlgHom.comp_apply, hhb] using
          e1.symm.trans ((congrArg (fibMapTo k2 hk2) hhb).trans e2)
      rw [liftEq a₁ (le_max_left _ _) (ha1.trans hk1),
        liftEq b₁ (le_max_right _ _) (hb1.trans hk2),
        liftEq2 a₂ (le_max_left _ _) (ha2.trans hk1),
        liftEq2 b₂ (le_max_right _ _) (hb2.trans hk2), eqA, eqB])

private def negLim : FibAlgLim → FibAlgLim :=
  Quotient.lift (fun a => mkLim a.idx (-a.val))
    (fun _ _ h => by rw [mkLim_eq_iff, map_neg, map_neg, h])

private def mulLim : FibAlgLim → FibAlgLim → FibAlgLim :=
  Quotient.lift₂ (fun a b => mkLim (max a.idx b.idx)
      (fibMapTo a.idx (le_max_left a.idx b.idx) a.val *
        fibMapTo b.idx (le_max_right a.idx b.idx) b.val))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      rw [mkLim_eq_iff]
      change rawRel a₁ a₂ at ha
      change rawRel b₁ b₂ at hb
      rw [rawRel_iff_exists] at ha hb
      rcases ha with ⟨k1, ha1, ha2, hha⟩
      rcases hb with ⟨k2, hb1, hb2, hhb⟩
      let m1 := max a₁.idx b₁.idx
      let m2 := max a₂.idx b₂.idx
      let k := max (max m1 m2) (max k1 k2)
      have hm1k : max m1 m2 ≤ k := le_max_left _ _
      apply fibMapTo_injective hm1k
      simp only [map_mul]
      have liftEq : ∀ (r : RawLim) (hr1 : r.idx ≤ m1) (hrk : r.idx ≤ k),
          fibMapTo (max m1 m2) hm1k (fibMapTo m1 (le_max_left m1 m2) (fibMapTo r.idx hr1 r.val)) =
            fibMapTo r.idx hrk r.val := by
        intro r hr1 hrk
        have h1 := congrArg (fun f : FibAlg r.idx →⋆ₐ[ℂ] FibAlg (max m1 m2) => f r.val)
          (fibMapTo_trans hr1 (le_max_left m1 m2))
        have h2 := congrArg (fun f : FibAlg r.idx →⋆ₐ[ℂ] FibAlg k => f r.val)
          (fibMapTo_trans (hr1.trans (le_max_left m1 m2)) hm1k)
        simpa [StarAlgHom.comp_apply] using (congrArg (fibMapTo (max m1 m2) hm1k) h1).trans h2
      have liftEq2 : ∀ (r : RawLim) (hr2 : r.idx ≤ m2) (hrk : r.idx ≤ k),
          fibMapTo (max m1 m2) hm1k (fibMapTo m2 (le_max_right m1 m2) (fibMapTo r.idx hr2 r.val)) =
            fibMapTo r.idx hrk r.val := by
        intro r hr2 hrk
        have h1 := congrArg (fun f : FibAlg r.idx →⋆ₐ[ℂ] FibAlg (max m1 m2) => f r.val)
          (fibMapTo_trans hr2 (le_max_right m1 m2))
        have h2 := congrArg (fun f : FibAlg r.idx →⋆ₐ[ℂ] FibAlg k => f r.val)
          (fibMapTo_trans (hr2.trans (le_max_right m1 m2)) hm1k)
        simpa [StarAlgHom.comp_apply] using (congrArg (fibMapTo (max m1 m2) hm1k) h1).trans h2
      have hk1 : k1 ≤ k := (le_max_left k1 k2).trans (le_max_right _ _)
      have hk2 : k2 ≤ k := (le_max_right k1 k2).trans (le_max_right _ _)
      have eqA : fibMapTo a₁.idx (ha1.trans hk1) a₁.val = fibMapTo a₂.idx (ha2.trans hk1) a₂.val := by
        have e1 := congrArg (fun f : FibAlg a₁.idx →⋆ₐ[ℂ] FibAlg k => f a₁.val) (fibMapTo_trans ha1 hk1)
        have e2 := congrArg (fun f : FibAlg a₂.idx →⋆ₐ[ℂ] FibAlg k => f a₂.val) (fibMapTo_trans ha2 hk1)
        simpa [StarAlgHom.comp_apply, hha] using
          e1.symm.trans ((congrArg (fibMapTo k1 hk1) hha).trans e2)
      have eqB : fibMapTo b₁.idx (hb1.trans hk2) b₁.val = fibMapTo b₂.idx (hb2.trans hk2) b₂.val := by
        have e1 := congrArg (fun f : FibAlg b₁.idx →⋆ₐ[ℂ] FibAlg k => f b₁.val) (fibMapTo_trans hb1 hk2)
        have e2 := congrArg (fun f : FibAlg b₂.idx →⋆ₐ[ℂ] FibAlg k => f b₂.val) (fibMapTo_trans hb2 hk2)
        simpa [StarAlgHom.comp_apply, hhb] using
          e1.symm.trans ((congrArg (fibMapTo k2 hk2) hhb).trans e2)
      rw [liftEq a₁ (le_max_left _ _) (ha1.trans hk1),
        liftEq b₁ (le_max_right _ _) (hb1.trans hk2),
        liftEq2 a₂ (le_max_left _ _) (ha2.trans hk1),
        liftEq2 b₂ (le_max_right _ _) (hb2.trans hk2), eqA, eqB])

private def smulLim (c : ℂ) : FibAlgLim → FibAlgLim :=
  Quotient.lift (fun a => mkLim a.idx (c • a.val))
    (fun _ _ h => by rw [mkLim_eq_iff, map_smul, map_smul, h])

private def starLim : FibAlgLim → FibAlgLim :=
  Quotient.lift (fun a => mkLim a.idx (star a.val))
    (fun _ _ h => by rw [mkLim_eq_iff, map_star, map_star, h])

private def normLim : FibAlgLim → ℝ :=
  Quotient.lift (fun a => ‖a.val‖) (fun _ _ h => norm_raw_congr h)

private lemma addLim_mk (n : ℕ) (x y : FibAlg n) :
    addLim (mkLim n x) (mkLim n y) = mkLim n (x + y) := by
  change mkLim (max n n) (fibMapTo n (le_max_left n n) x + fibMapTo n (le_max_right n n) y) =
    mkLim n (x + y)
  rw [mkLim_eq_iff]
  simp only [map_add]
  have h1 := congrArg (fun f : FibAlg n →⋆ₐ[ℂ] FibAlg (max (max n n) n) => f x)
    (fibMapTo_trans (le_max_left n n) (le_max_left (max n n) n))
  have h2 := congrArg (fun f : FibAlg n →⋆ₐ[ℂ] FibAlg (max (max n n) n) => f y)
    (fibMapTo_trans (le_max_right n n) (le_max_left (max n n) n))
  simpa [StarAlgHom.comp_apply] using congrArg₂ (· + ·) h1 h2

private lemma mulLim_mk (n : ℕ) (x y : FibAlg n) :
    mulLim (mkLim n x) (mkLim n y) = mkLim n (x * y) := by
  change mkLim (max n n) (fibMapTo n (le_max_left n n) x * fibMapTo n (le_max_right n n) y) =
    mkLim n (x * y)
  rw [mkLim_eq_iff]
  simp only [map_mul]
  have h1 := congrArg (fun f : FibAlg n →⋆ₐ[ℂ] FibAlg (max (max n n) n) => f x)
    (fibMapTo_trans (le_max_left n n) (le_max_left (max n n) n))
  have h2 := congrArg (fun f : FibAlg n →⋆ₐ[ℂ] FibAlg (max (max n n) n) => f y)
    (fibMapTo_trans (le_max_right n n) (le_max_left (max n n) n))
  simpa [StarAlgHom.comp_apply] using congrArg₂ (· * ·) h1 h2

private lemma zeroLim_eq (n : ℕ) : mkLim n 0 = mkLim 0 0 := by
  rw [mkLim_eq_iff, map_zero, map_zero]

private lemma oneLim_eq (n : ℕ) : mkLim n 1 = mkLim 0 1 := by
  rw [mkLim_eq_iff, map_one, map_one]

private lemma exists_common_rep2 (x y : FibAlgLim) :
    ∃ (n : ℕ) (a b : FibAlg n), x = mkLim n a ∧ y = mkLim n b := by
  refine Quotient.inductionOn₂ x y fun p q => ?_
  exact ⟨max p.idx q.idx, fibMapTo p.idx (le_max_left _ _) p.val,
    fibMapTo q.idx (le_max_right _ _) q.val,
    (mkLim_fibMapTo (le_max_left _ _) p.val).symm,
    (mkLim_fibMapTo (le_max_right _ _) q.val).symm⟩

private lemma exists_common_rep3 (x y z : FibAlgLim) :
    ∃ (n : ℕ) (a b c : FibAlg n), x = mkLim n a ∧ y = mkLim n b ∧ z = mkLim n c := by
  rcases exists_common_rep2 x y with ⟨n1, a1, b1, rfl, rfl⟩
  refine Quotient.inductionOn z fun r => ?_
  let n := max n1 r.idx
  exact ⟨n, fibMapTo n1 (le_max_left _ _) a1, fibMapTo n1 (le_max_left _ _) b1,
    fibMapTo r.idx (le_max_right _ _) r.val,
    (mkLim_fibMapTo (le_max_left _ _) a1).symm,
    (mkLim_fibMapTo (le_max_left _ _) b1).symm,
    (mkLim_fibMapTo (le_max_right _ _) r.val).symm⟩

private def nsmulLim : ℕ → FibAlgLim → FibAlgLim
  | 0, _ => mkLim 0 0
  | n + 1, x => addLim (nsmulLim n x) x

private def zsmulLim : ℤ → FibAlgLim → FibAlgLim
  | .ofNat n, x => nsmulLim n x
  | .negSucc n, x => negLim (nsmulLim (n + 1) x)

private instance instRingFibAlgLim : Ring FibAlgLim where
  add := addLim
  zero := mkLim 0 0
  neg := negLim
  sub := fun x y => addLim x (negLim y)
  sub_eq_add_neg := fun _ _ => rfl
  mul := mulLim
  one := mkLim 0 1
  nsmul := nsmulLim
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmulLim
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  add_assoc := fun x y z => by
    rcases exists_common_rep3 x y z with ⟨n, a, b, c, rfl, rfl, rfl⟩
    change addLim (addLim (mkLim n a) (mkLim n b)) (mkLim n c) =
      addLim (mkLim n a) (addLim (mkLim n b) (mkLim n c))
    simp only [addLim_mk, add_assoc]
  zero_add := fun x => Quotient.inductionOn x fun p => by
    change addLim (mkLim 0 0) (mkLim p.idx p.val) = mkLim p.idx p.val
    rw [← zeroLim_eq p.idx, addLim_mk, zero_add]
  add_zero := fun x => Quotient.inductionOn x fun p => by
    change addLim (mkLim p.idx p.val) (mkLim 0 0) = mkLim p.idx p.val
    rw [← zeroLim_eq p.idx, addLim_mk, add_zero]
  add_comm := fun x y => by
    rcases exists_common_rep2 x y with ⟨n, a, b, rfl, rfl⟩
    change addLim (mkLim n a) (mkLim n b) = addLim (mkLim n b) (mkLim n a)
    simp only [addLim_mk, add_comm]
  neg_add_cancel := fun x => Quotient.inductionOn x fun p => by
    change addLim (mkLim p.idx (-p.val)) (mkLim p.idx p.val) = mkLim 0 0
    rw [addLim_mk, neg_add_cancel, zeroLim_eq]
  mul_assoc := fun x y z => by
    rcases exists_common_rep3 x y z with ⟨n, a, b, c, rfl, rfl, rfl⟩
    change mulLim (mulLim (mkLim n a) (mkLim n b)) (mkLim n c) =
      mulLim (mkLim n a) (mulLim (mkLim n b) (mkLim n c))
    simp only [mulLim_mk, mul_assoc]
  one_mul := fun x => Quotient.inductionOn x fun p => by
    change mulLim (mkLim 0 1) (mkLim p.idx p.val) = mkLim p.idx p.val
    rw [← oneLim_eq p.idx, mulLim_mk, one_mul]
  mul_one := fun x => Quotient.inductionOn x fun p => by
    change mulLim (mkLim p.idx p.val) (mkLim 0 1) = mkLim p.idx p.val
    rw [← oneLim_eq p.idx, mulLim_mk, mul_one]
  left_distrib := fun x y z => by
    rcases exists_common_rep3 x y z with ⟨n, a, b, c, rfl, rfl, rfl⟩
    change mulLim (mkLim n a) (addLim (mkLim n b) (mkLim n c)) =
      addLim (mulLim (mkLim n a) (mkLim n b)) (mulLim (mkLim n a) (mkLim n c))
    simp only [addLim_mk, mulLim_mk, left_distrib]
  right_distrib := fun x y z => by
    rcases exists_common_rep3 x y z with ⟨n, a, b, c, rfl, rfl, rfl⟩
    change mulLim (addLim (mkLim n a) (mkLim n b)) (mkLim n c) =
      addLim (mulLim (mkLim n a) (mkLim n c)) (mulLim (mkLim n b) (mkLim n c))
    simp only [addLim_mk, mulLim_mk, right_distrib]
  zero_mul := fun x => Quotient.inductionOn x fun p => by
    change mulLim (mkLim 0 0) (mkLim p.idx p.val) = mkLim 0 0
    rw [← zeroLim_eq p.idx, mulLim_mk, zero_mul, zeroLim_eq]
  mul_zero := fun x => Quotient.inductionOn x fun p => by
    change mulLim (mkLim p.idx p.val) (mkLim 0 0) = mkLim 0 0
    rw [← zeroLim_eq p.idx, mulLim_mk, mul_zero, zeroLim_eq]

private lemma mkLim_add (n : ℕ) (x y : FibAlg n) : mkLim n x + mkLim n y = mkLim n (x + y) :=
  addLim_mk n x y

private lemma mkLim_mul (n : ℕ) (x y : FibAlg n) : mkLim n x * mkLim n y = mkLim n (x * y) :=
  mulLim_mk n x y

private lemma mkLim_zero (n : ℕ) : mkLim n 0 = (0 : FibAlgLim) := zeroLim_eq n
private lemma mkLim_one (n : ℕ) : mkLim n 1 = (1 : FibAlgLim) := oneLim_eq n
private lemma mkLim_neg (n : ℕ) (x : FibAlg n) : -mkLim n x = mkLim n (-x) := rfl

private lemma mkLim_sub (n : ℕ) (x y : FibAlg n) :
    mkLim n x - mkLim n y = mkLim n (x - y) := by
  rw [sub_eq_add_neg, mkLim_neg, mkLim_add, ← sub_eq_add_neg]

private instance instSMulFibAlgLim : SMul ℂ FibAlgLim := ⟨smulLim⟩

private lemma mkLim_smul (n : ℕ) (c : ℂ) (x : FibAlg n) : c • mkLim n x = mkLim n (c • x) := rfl

private instance instAlgebraFibAlgLim : Algebra ℂ FibAlgLim where
  algebraMap :=
    { toFun := fun c => mkLim 0 (algebraMap ℂ (FibAlg 0) c)
      map_one' := by rw [map_one, mkLim_one]
      map_mul' := fun c d => by rw [map_mul, mkLim_mul]
      map_zero' := by rw [map_zero, mkLim_zero]
      map_add' := fun c d => by rw [map_add, mkLim_add] }
  commutes' c x := Quotient.inductionOn x fun p => by
    change mkLim 0 (algebraMap ℂ (FibAlg 0) c) * mkLim p.idx p.val =
      mkLim p.idx p.val * mkLim 0 (algebraMap ℂ (FibAlg 0) c)
    have h0 : mkLim 0 (algebraMap ℂ (FibAlg 0) c) = mkLim p.idx (algebraMap ℂ (FibAlg p.idx) c) := by
      rw [← mkLim_fibMapTo (Nat.zero_le p.idx)]
      exact congrArg (mkLim p.idx) (AlgHomClass.commutes (fibMapTo 0 (Nat.zero_le p.idx)) c)
    rw [h0, mkLim_mul, mkLim_mul]
    exact congrArg (mkLim p.idx) (Algebra.commutes c p.val)
  smul_def' c x := Quotient.inductionOn x fun p => by
    change c • mkLim p.idx p.val = mkLim 0 (algebraMap ℂ (FibAlg 0) c) * mkLim p.idx p.val
    have h0 : mkLim 0 (algebraMap ℂ (FibAlg 0) c) = mkLim p.idx (algebraMap ℂ (FibAlg p.idx) c) := by
      rw [← mkLim_fibMapTo (Nat.zero_le p.idx)]
      exact congrArg (mkLim p.idx) (AlgHomClass.commutes (fibMapTo 0 (Nat.zero_le p.idx)) c)
    rw [h0, mkLim_smul, mkLim_mul]
    exact congrArg (mkLim p.idx) (Algebra.smul_def c p.val)

private instance instNormFibAlgLim : Norm FibAlgLim := ⟨normLim⟩

private lemma norm_mkLim (n : ℕ) (x : FibAlg n) : ‖mkLim n x‖ = ‖x‖ := rfl

private instance instNormedAddCommGroupFibAlgLim : NormedAddCommGroup FibAlgLim :=
  NormedAddCommGroup.ofCore (𝕜 := ℂ)
    { norm_nonneg := fun x => Quotient.inductionOn x fun p => norm_nonneg p.val
      norm_eq_zero_iff := fun x => Quotient.inductionOn x fun p => by
        change ‖mkLim p.idx p.val‖ = 0 ↔ mkLim p.idx p.val = 0
        rw [norm_mkLim, ← mkLim_zero p.idx, mkLim_eq_of_eq_idx, norm_eq_zero]
      norm_smul := fun c x => Quotient.inductionOn x fun p => by
        change ‖c • mkLim p.idx p.val‖ = ‖c‖ * ‖mkLim p.idx p.val‖
        rw [mkLim_smul, norm_mkLim, norm_mkLim, norm_smul]
      norm_triangle := fun x y => by
        rcases exists_common_rep2 x y with ⟨n, a, b, rfl, rfl⟩
        rw [mkLim_add, norm_mkLim, norm_mkLim, norm_mkLim]
        exact norm_add_le a b }

private instance instNormedRingFibAlgLim : NormedRing FibAlgLim :=
  { instRingFibAlgLim, instNormedAddCommGroupFibAlgLim with
    norm_mul_le := fun x y => by
      rcases exists_common_rep2 x y with ⟨n, a, b, rfl, rfl⟩
      rw [mkLim_mul, norm_mkLim, norm_mkLim, norm_mkLim]
      exact norm_mul_le a b }

private instance instStarRingFibAlgLim : StarRing FibAlgLim where
  star := starLim
  star_involutive x := Quotient.inductionOn x fun p => by
    change mkLim p.idx (star (star p.val)) = mkLim p.idx p.val
    rw [star_star]
  star_mul x y := by
    rcases exists_common_rep2 x y with ⟨n, a, b, rfl, rfl⟩
    change starLim (mkLim n a * mkLim n b) = starLim (mkLim n b) * starLim (mkLim n a)
    rw [mkLim_mul]
    change mkLim n (star (a * b)) = mkLim n (star b) * mkLim n (star a)
    rw [mkLim_mul, star_mul]
  star_add x y := by
    rcases exists_common_rep2 x y with ⟨n, a, b, rfl, rfl⟩
    change starLim (mkLim n a + mkLim n b) = starLim (mkLim n a) + starLim (mkLim n b)
    rw [mkLim_add]
    change mkLim n (star (a + b)) = mkLim n (star a) + mkLim n (star b)
    rw [mkLim_add]
    exact congrArg (mkLim n) (star_add a b)

private lemma mkLim_star (n : ℕ) (x : FibAlg n) : star (mkLim n x) = mkLim n (star x) := rfl

private instance instCStarRingFibAlgLim : CStarRing FibAlgLim where
  norm_mul_self_le x := Quotient.inductionOn x fun p => by
    change ‖mkLim p.idx p.val‖ * ‖mkLim p.idx p.val‖ ≤ ‖star (mkLim p.idx p.val) * mkLim p.idx p.val‖
    rw [mkLim_star, mkLim_mul, norm_mkLim, norm_mkLim]
    exact (instCStarAlgebraFibAlg p.idx).norm_mul_self_le p.val

private instance instNormedAlgebraFibAlgLim : NormedAlgebra ℂ FibAlgLim :=
  { instAlgebraFibAlgLim with
    norm_smul_le := fun c x => Quotient.inductionOn x fun p => by
      change ‖c • mkLim p.idx p.val‖ ≤ ‖c‖ * ‖mkLim p.idx p.val‖
      rw [mkLim_smul, norm_mkLim, norm_mkLim]
      exact norm_smul_le c p.val }

private instance instStarModuleFibAlgLim : StarModule ℂ FibAlgLim where
  star_smul c x := Quotient.inductionOn x fun p => by
    change star (c • mkLim p.idx p.val) = star c • star (mkLim p.idx p.val)
    rw [mkLim_smul, mkLim_star, mkLim_star, mkLim_smul, star_smul]

private def toLim (n : ℕ) : FibAlg n →⋆ₐ[ℂ] FibAlgLim where
  toFun := mkLim n
  map_one' := mkLim_one n
  map_mul' x y := (mkLim_mul n x y).symm
  map_zero' := mkLim_zero n
  map_add' x y := (mkLim_add n x y).symm
  commutes' c := by
    change mkLim n (algebraMap ℂ (FibAlg n) c) = mkLim 0 (algebraMap ℂ (FibAlg 0) c)
    rw [← mkLim_fibMapTo (Nat.zero_le n)]
    exact congrArg (mkLim n) (AlgHomClass.commutes (fibMapTo 0 (Nat.zero_le n)) c).symm
  map_star' x := (mkLim_star n x).symm

/-! ### 4. Completion `FibCStar` as a `CStarAlgebra` and universal property -/

private abbrev FibCStar : Type := UniformSpace.Completion FibAlgLim

private instance instNormedRingFibCStar : NormedRing FibCStar :=
  { UniformSpace.Completion.ring, UniformSpace.Completion.instNormedAddCommGroup FibAlgLim with
    norm_mul_le := fun x y => by
      refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
      · exact isClosed_le (continuous_norm.comp continuous_mul)
          ((continuous_norm.comp continuous_fst).mul (continuous_norm.comp continuous_snd))
      · intro a b
        rw [← UniformSpace.Completion.coe_mul, UniformSpace.Completion.norm_coe,
          UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
        exact norm_mul_le a b }

private lemma isometry_star_lim : Isometry (star : FibAlgLim → FibAlgLim) :=
  AddMonoidHomClass.isometry_of_norm (starAddEquiv : FibAlgLim ≃+ FibAlgLim) (fun x => norm_star x)

private instance instStarFibCStar : Star FibCStar :=
  ⟨UniformSpace.Completion.map (star : FibAlgLim → FibAlgLim)⟩

private lemma star_coe_lim (a : FibAlgLim) : star (a : FibCStar) = ((star a : FibAlgLim) : FibCStar) :=
  UniformSpace.Completion.map_coe isometry_star_lim.uniformContinuous a

private lemma continuous_star_fibCStar : Continuous (star : FibCStar → FibCStar) :=
  UniformSpace.Completion.continuous_map

private instance instStarRingFibCStar : StarRing FibCStar where
  star_involutive x := by
    refine UniformSpace.Completion.induction_on x ?_ ?_
    · exact isClosed_eq (continuous_star_fibCStar.comp continuous_star_fibCStar) continuous_id
    · intro a; rw [star_coe_lim, star_coe_lim, star_star]
  star_mul x y := by
    refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
    · exact isClosed_eq (continuous_star_fibCStar.comp continuous_mul)
        ((continuous_star_fibCStar.comp continuous_snd).mul
          (continuous_star_fibCStar.comp continuous_fst))
    · intro a b
      rw [← UniformSpace.Completion.coe_mul, star_coe_lim, star_coe_lim, star_coe_lim,
        ← UniformSpace.Completion.coe_mul, star_mul]
  star_add x y := by
    refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
    · exact isClosed_eq (continuous_star_fibCStar.comp continuous_add)
        ((continuous_star_fibCStar.comp continuous_fst).add
          (continuous_star_fibCStar.comp continuous_snd))
    · intro a b
      rw [← UniformSpace.Completion.coe_add, star_coe_lim, star_coe_lim, star_coe_lim,
        ← UniformSpace.Completion.coe_add, star_add]

private instance instCStarRingFibCStar : CStarRing FibCStar where
  norm_mul_self_le x := by
    refine UniformSpace.Completion.induction_on x ?_ ?_
    · exact isClosed_le (continuous_norm.mul continuous_norm)
        (continuous_norm.comp (continuous_star_fibCStar.mul continuous_id))
    · intro a
      rw [star_coe_lim, ← UniformSpace.Completion.coe_mul, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe]
      exact CStarRing.norm_mul_self_le a

private instance instAlgebraFibCStar : Algebra ℂ FibCStar where
  algebraMap := UniformSpace.Completion.coeRingHom.comp (algebraMap ℂ FibAlgLim)
  commutes' c x := by
    refine UniformSpace.Completion.induction_on x ?_ ?_
    · exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    · intro a
      change ((algebraMap ℂ FibAlgLim c : FibCStar) * (a : FibCStar)) =
        (a : FibCStar) * (algebraMap ℂ FibAlgLim c : FibCStar)
      rw [← UniformSpace.Completion.coe_mul, ← UniformSpace.Completion.coe_mul, Algebra.commutes]
  smul_def' c x := by
    refine UniformSpace.Completion.induction_on x ?_ ?_
    · exact isClosed_eq (continuous_const_smul c) (continuous_const.mul continuous_id)
    · intro a
      change c • (a : FibCStar) = (algebraMap ℂ FibAlgLim c : FibCStar) * (a : FibCStar)
      rw [← UniformSpace.Completion.coe_smul, ← UniformSpace.Completion.coe_mul, Algebra.smul_def]

private instance instNormedAlgebraFibCStar : NormedAlgebra ℂ FibCStar where
  norm_smul_le c x := by
    refine UniformSpace.Completion.induction_on x ?_ ?_
    · exact isClosed_le (continuous_norm.comp (continuous_const_smul c))
        (continuous_const.mul continuous_norm)
    · intro a
      rw [← UniformSpace.Completion.coe_smul, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe]
      exact norm_smul_le c a

private instance instStarModuleFibCStar : StarModule ℂ FibCStar where
  star_smul c x := by
    refine UniformSpace.Completion.induction_on x ?_ ?_
    · exact isClosed_eq (continuous_star_fibCStar.comp (continuous_const_smul c))
        ((continuous_const_smul (star c)).comp continuous_star_fibCStar)
    · intro a
      rw [← UniformSpace.Completion.coe_smul, star_coe_lim, star_coe_lim,
        ← UniformSpace.Completion.coe_smul, star_smul]

private instance instCStarAlgebraFibCStar : CStarAlgebra FibCStar := {}

private def coeStarAlgHom : FibAlgLim →⋆ₐ[ℂ] FibCStar where
  toFun := (↑)
  map_one' := UniformSpace.Completion.coe_one FibAlgLim
  map_mul' a b := UniformSpace.Completion.coe_mul a b
  map_zero' := UniformSpace.Completion.coe_zero
  map_add' a b := UniformSpace.Completion.coe_add a b
  commutes' _ := rfl
  map_star' a := (star_coe_lim a).symm

private def fibIota (n : ℕ) : FibAlg n →⋆ₐ[ℂ] FibCStar :=
  coeStarAlgHom.comp (toLim n)

private lemma norm_fibIota (n : ℕ) (x : FibAlg n) : ‖fibIota n x‖ = ‖x‖ := by
  change ‖(mkLim n x : FibCStar)‖ = ‖x‖
  rw [UniformSpace.Completion.norm_coe, norm_mkLim]

private lemma fibIota_injective (n : ℕ) : Function.Injective (fibIota n) := by
  intro x y hxy
  have h0 : ‖x - y‖ = 0 := by
    rw [← norm_fibIota n (x - y), map_sub, hxy, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

private lemma fibIota_comp (n : ℕ) : (fibIota (n + 1)).comp (fibMap n) = fibIota n := by
  ext x
  change ((mkLim (n + 1) (fibMap n x) : FibAlgLim) : FibCStar) = (mkLim n x : FibCStar)
  congr 1
  have h : fibMap n x = fibMapTo n (Nat.le_succ n) x := by
    rw [fibMapTo_succ (le_refl n), fibMapTo_refl]; rfl
  rw [h, mkLim_fibMapTo]

private lemma starAlgHom_norm_le {A B : Type} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (x : A) : ‖φ x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le φ x

private lemma fibCStar_isDirectLimit :
    @IsCStarDirectLimit FibAlg instCStarAlgebraFibAlg fibMap FibCStar instCStarAlgebraFibCStar fibIota := by
  refine ⟨fibIota_comp, ?_⟩
  intro B _ ψ hψ
  have hψ_to : ∀ {m n : ℕ} (h : m ≤ n), (ψ n).comp (fibMapTo m h) = ψ m := by
    intro m n h
    induction n with
    | zero =>
      have hm : m = 0 := by omega
      subst hm; rw [fibMapTo_refl]; ext x; rfl
    | succ n ih =>
      by_cases hmn : m = n + 1
      · subst hmn; rw [fibMapTo_refl]; ext x; rfl
      · have h' : m ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hmn)
        rw [fibMapTo_succ h', ← StarAlgHom.comp_assoc, hψ n, ih h']
  let ψLimFun : FibAlgLim → B :=
    Quotient.lift (fun a => ψ a.idx a.val) (fun a b h => by
      have h1 : ψ (max a.idx b.idx) (fibMapTo a.idx (le_max_left a.idx b.idx) a.val) = ψ a.idx a.val :=
        congrArg (fun f : FibAlg a.idx →⋆ₐ[ℂ] B => f a.val) (hψ_to (le_max_left a.idx b.idx))
      have h2 : ψ (max a.idx b.idx) (fibMapTo b.idx (le_max_right a.idx b.idx) b.val) = ψ b.idx b.val :=
        congrArg (fun f : FibAlg b.idx →⋆ₐ[ℂ] B => f b.val) (hψ_to (le_max_right a.idx b.idx))
      rw [← h1, h, h2])
  have hψLim_mk : ∀ n x, ψLimFun (mkLim n x) = ψ n x := fun _ _ => rfl
  have hψLim_lip : LipschitzWith 1 ψLimFun := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rcases exists_common_rep2 x y with ⟨n, a, b, rfl, rfl⟩
    rw [dist_eq_norm, dist_eq_norm, mkLim_sub, norm_mkLim, hψLim_mk, hψLim_mk, ← map_sub]
    simpa using @starAlgHom_norm_le (FibAlg n) B (instCStarAlgebraFibAlg n) _ (ψ n) (a - b)
  let extFun : FibCStar → B := UniformSpace.Completion.extension ψLimFun
  have hext_cont : Continuous extFun := UniformSpace.Completion.continuous_extension
  have hext_coe : ∀ a : FibAlgLim, extFun (a : FibCStar) = ψLimFun a :=
    UniformSpace.Completion.extension_coe hψLim_lip.uniformContinuous
  let Φ : FibCStar →⋆ₐ[ℂ] B :=
    { toFun := extFun
      map_one' := by
        change extFun ((mkLim 0 1 : FibAlgLim) : FibCStar) = 1
        rw [hext_coe, hψLim_mk, map_one]
      map_mul' := fun x y => by
        refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
        · exact isClosed_eq (hext_cont.comp continuous_mul)
            ((hext_cont.comp continuous_fst).mul (hext_cont.comp continuous_snd))
        · intro a b
          rcases exists_common_rep2 a b with ⟨n, u, v, rfl, rfl⟩
          rw [← UniformSpace.Completion.coe_mul, mkLim_mul, hext_coe, hext_coe, hext_coe,
            hψLim_mk, hψLim_mk, hψLim_mk, map_mul]
      map_zero' := by
        change extFun ((mkLim 0 0 : FibAlgLim) : FibCStar) = 0
        rw [hext_coe, hψLim_mk, map_zero]
      map_add' := fun x y => by
        refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
        · exact isClosed_eq (hext_cont.comp continuous_add)
            ((hext_cont.comp continuous_fst).add (hext_cont.comp continuous_snd))
        · intro a b
          rcases exists_common_rep2 a b with ⟨n, u, v, rfl, rfl⟩
          rw [← UniformSpace.Completion.coe_add, mkLim_add, hext_coe, hext_coe, hext_coe,
            hψLim_mk, hψLim_mk, hψLim_mk, map_add]
      commutes' := fun c => by
        change extFun ((mkLim 0 (algebraMap ℂ (FibAlg 0) c) : FibAlgLim) : FibCStar) =
          algebraMap ℂ B c
        rw [hext_coe, hψLim_mk, AlgHomClass.commutes]
      map_star' := fun x => by
        refine UniformSpace.Completion.induction_on x ?_ ?_
        · exact isClosed_eq (hext_cont.comp continuous_star_fibCStar)
            (continuous_star.comp hext_cont)
        · intro a
          refine Quotient.inductionOn a fun p => ?_
          change extFun (star (mkLim p.idx p.val : FibCStar)) = star (extFun (mkLim p.idx p.val : FibCStar))
          rw [star_coe_lim, mkLim_star, hext_coe, hext_coe, hψLim_mk, hψLim_mk, map_star] }
  refine ⟨Φ, ?_, ?_⟩
  · intro n; ext x
    change extFun ((mkLim n x : FibAlgLim) : FibCStar) = ψ n x
    rw [hext_coe, hψLim_mk]
  · intro Φ' hΦ'
    have hΦ'_cont : Continuous Φ' := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      simpa using NonUnitalStarAlgHom.norm_apply_le Φ' (x - y)
    ext x
    refine UniformSpace.Completion.induction_on x ?_ ?_
    · exact isClosed_eq hΦ'_cont hext_cont
    · intro a
      refine Quotient.inductionOn a fun p => ?_
      have h1 : Φ' (fibIota p.idx p.val) = ψ p.idx p.val :=
        congrArg (fun f : FibAlg p.idx →⋆ₐ[ℂ] B => f p.val) (hΦ' p.idx)
      have h2 : Φ (fibIota p.idx p.val) = ψ p.idx p.val := by
        change extFun ((mkLim p.idx p.val : FibAlgLim) : FibCStar) = ψ p.idx p.val
        rw [hext_coe, hψLim_mk]
      exact h1.trans h2.symm

/-! ### 5. Simplicity of `FibCStar` via spectral projections and Neumann series -/

private def rankOne {m : ℕ} (v w : Hilb m) : EndH m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => ⟪w, u⟫_ℂ • v
      map_add' := fun u₁ u₂ => by simp [inner_add_right, add_smul]
      map_smul' := fun c u => by simp [inner_smul_right, mul_smul] }

private lemma rankOne_apply {m : ℕ} (v w u : Hilb m) :
    rankOne v w u = ⟪w, u⟫_ℂ • v := rfl

private lemma selfAdjoint_exists_norm_proj {m : ℕ} (T : EndH m) (hT : star T = T) (hT0 : T ≠ 0) :
    ∃ (P : EndH m) (lam : ℝ),
      star P = P ∧ P * P = P ∧ ‖P‖ = 1 ∧ P ≠ 0 ∧ |lam| = ‖T‖ ∧ P * T * P = (lam : ℂ) • P := by
  have hsymm : (T : Hilb m →ₗ[ℂ] Hilb m).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  have hdim : Module.finrank ℂ (Hilb m) = m := finrank_euclideanSpace_fin
  let b : OrthonormalBasis (Fin m) ℂ (Hilb m) := hsymm.eigenvectorBasis hdim
  let ev : Fin m → ℝ := hsymm.eigenvalues hdim
  have hev : ∀ i : Fin m, T (b i) = (ev i : ℂ) • b i := fun i =>
    hsymm.apply_eigenvectorBasis hdim i
  have hm0 : 0 < m := by
    by_contra hm
    have hm' : m = 0 := by omega
    subst hm'
    apply hT0
    ext u i
    exact Fin.elim0 i
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |ev i|) hne
  have hnorm_eq : |ev i₀| = ‖T‖ := by
    apply le_antisymm
    · calc |ev i₀| = ‖(ev i₀ : ℂ)‖ := (Complex.norm_real _).symm
        _ = ‖(ev i₀ : ℂ) • b i₀‖ := by rw [norm_smul, b.orthonormal.1 i₀, mul_one]
        _ = ‖T (b i₀)‖ := by rw [hev i₀]
        _ ≤ ‖T‖ * ‖b i₀‖ := T.le_opNorm _
        _ = ‖T‖ := by rw [b.orthonormal.1 i₀, mul_one]
    · apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
      intro u
      have hu : u = ∑ i : Fin m, ⟪b i, u⟫_ℂ • b i := (b.sum_repr' u).symm
      have hTu : T u = ∑ i : Fin m, ((ev i : ℂ) * ⟪b i, u⟫_ℂ) • b i := by
        conv_lhs => rw [hu]
        simp only [map_sum, map_smul, hev, smul_smul, mul_comm]
      have hsq : ‖T u‖ ^ 2 ≤ (|ev i₀| * ‖u‖) ^ 2 := by
        rw [← b.sum_sq_norm_inner_right (T u), mul_pow, ← b.sum_sq_norm_inner_right u, Finset.mul_sum]
        apply Finset.sum_le_sum; intro i _
        have hinner : ⟪b i, T u⟫_ℂ = (ev i : ℂ) * ⟪b i, u⟫_ℂ := by
          rw [hTu, inner_sum]
          rw [Finset.sum_eq_single i]
          · have hbi : ⟪b i, b i⟫_ℂ = 1 := by
              rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; norm_num
            rw [inner_smul_right, hbi, mul_one]
          · intro j _ hji
            rw [inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hinner, norm_mul, Complex.norm_real, mul_pow]
        have hi : |ev i| ≤ |ev i₀| := hi₀ i (Finset.mem_univ i)
        have hsq_le : |ev i| ^ 2 ≤ |ev i₀| ^ 2 := by nlinarith [abs_nonneg (ev i), abs_nonneg (ev i₀)]
        exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
      nlinarith [norm_nonneg (T u), mul_nonneg (abs_nonneg (ev i₀)) (norm_nonneg u)]
  let v := b i₀
  have hv_norm : ‖v‖ = 1 := b.orthonormal.1 i₀
  have hv_inner : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv_norm]; norm_num
  let P : EndH m := rankOne v v
  have hP_star : star P = P := by
    apply ContinuousLinearMap.ext; intro x
    apply ext_inner_left ℂ; intro y
    change ⟪y, P.adjoint x⟫_ℂ = ⟪y, P x⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [P, rankOne_apply, inner_smul_left, inner_smul_right]
    rw [← inner_conj_symm y v]
    ring
  have hP_idem : P * P = P := by
    apply ContinuousLinearMap.ext; intro u
    change P (P u) = P u
    simp only [P, rankOne_apply, inner_smul_right, hv_inner, mul_one]
  have hP_norm : ‖P‖ = 1 := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro u
      simp only [P, rankOne_apply, norm_smul, hv_norm, mul_one, one_mul]
      calc ‖⟪v, u⟫_ℂ‖ ≤ ‖v‖ * ‖u‖ := norm_inner_le_norm v u
        _ = ‖u‖ := by rw [hv_norm, one_mul]
    · calc (1 : ℝ) = ‖v‖ := hv_norm.symm
        _ = ‖P v‖ := by rw [show P v = v by simp only [P, rankOne_apply, hv_inner, one_smul]]
        _ ≤ ‖P‖ * ‖v‖ := P.le_opNorm v
        _ = ‖P‖ := by rw [hv_norm, mul_one]
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hP_norm; norm_num at hP_norm
  have hPTP : P * T * P = (ev i₀ : ℂ) • P := by
    apply ContinuousLinearMap.ext; intro u
    change P (T (P u)) = (ev i₀ : ℂ) • P u
    have hTv : T v = (ev i₀ : ℂ) • v := hev i₀
    have hPu : P u = ⟪v, u⟫_ℂ • v := rfl
    have hPv : P v = v := by simp only [P, rankOne_apply, hv_inner, one_smul]
    rw [hPu, map_smul, hTv, map_smul, map_smul, hPv, smul_comm]
  exact ⟨P, ev i₀, hP_star, hP_idem, hP_norm, hP_ne, hnorm_eq, hPTP⟩

private lemma endH_one_in_ideal {m : ℕ} (Q : EndH m) (hQ : Q ≠ 0) :
    ∃ (L R : Fin m → EndH m), ∑ i : Fin m, L i * Q * R i = 1 := by
  have hex : ∃ v : Hilb m, Q v ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (ContinuousLinearMap.ext h)
  rcases hex with ⟨v, hv⟩
  let w := Q v
  have hw2 : (‖w‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hw2C : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw2
  let e : Fin m → Hilb m := fun i => EuclideanSpace.single i 1
  let L : Fin m → EndH m := fun i => (((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) • rankOne (e i) w
  let R : Fin m → EndH m := fun i => rankOne v (e i)
  refine ⟨L, R, ?_⟩
  apply ContinuousLinearMap.ext; intro u
  rw [_root_.sum_apply]
  have hww : ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp [Complex.ofReal_pow]
  have hterm : ∀ i : Fin m, (L i * Q * R i) u = ⟪e i, u⟫_ℂ • e i := by
    intro i
    change (L i) (Q ((R i) u)) = ⟪e i, u⟫_ℂ • e i
    simp only [L, R, _root_.smul_apply, rankOne_apply, map_smul]
    change ⟪e i, u⟫_ℂ • (((‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) • ⟪w, w⟫_ℂ • e i = ⟪e i, u⟫_ℂ • e i
    rw [hww, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hw2C, mul_one]
  simp_rw [hterm]
  have he_eq : ∀ i : Fin m, e i = EuclideanSpace.basisFun (Fin m) ℂ i := fun i =>
    (EuclideanSpace.basisFun_apply (Fin m) ℂ i).symm
  simp_rw [he_eq]
  exact (EuclideanSpace.basisFun (Fin m) ℂ).sum_repr' u

private lemma fibCStar_simple (J : TwoSidedIdeal FibCStar) (hJ : J ≠ ⊥) : J = ⊤ := by
  have hex : ∃ z : FibCStar, z ∈ J ∧ z ≠ 0 := by
    by_contra h
    push Not at h
    apply hJ
    apply le_antisymm _ bot_le
    intro z hz
    rw [TwoSidedIdeal.mem_bot]
    exact h z hz
  rcases hex with ⟨z, hzJ, hz0⟩
  let w : FibCStar := star z * z
  have hwJ : w ∈ J := J.mul_mem_left (star z) z hzJ
  have hw_star : star w = w := by simp [w]
  have hw_norm_pos : 0 < ‖w‖ := by
    have h1 : ‖w‖ = ‖z‖ * ‖z‖ := CStarRing.norm_star_mul_self
    rw [h1]
    exact mul_pos (norm_pos_iff.mpr hz0) (norm_pos_iff.mpr hz0)
  -- Approximate `w` within `‖w‖ / 4` by an element of `FibAlg n`
  have hdense : DenseRange ((↑) : FibAlgLim → FibCStar) := UniformSpace.Completion.denseRange_coe
  have hball : ∃ a : FibAlgLim, dist (a : FibCStar) w < ‖w‖ / 4 := by
    have hmem : w ∈ closure (Set.range ((↑) : FibAlgLim → FibCStar)) := hdense w
    rcases Metric.mem_closure_iff.mp hmem (‖w‖ / 4) (by linarith) with ⟨_, ⟨a, rfl⟩, ha⟩
    exact ⟨a, by rwa [dist_comm] at ha⟩
  rcases hball with ⟨a, ha⟩
  refine Quotient.inductionOn a (fun p => ?_) ha
  intro ha
  let n := p.idx
  let y : FibAlg n := p.val
  let x : FibAlg n := ((2 : ℂ)⁻¹) • (y + star y)
  have hx_star : star x = x := by
    apply Prod.ext
    · change star (((2 : ℂ)⁻¹) • (y.1 + star y.1)) = ((2 : ℂ)⁻¹) • (y.1 + star y.1)
      rw [star_smul]
      change star ((2 : ℂ)⁻¹) • (y.1 + y.1.adjoint).adjoint = ((2 : ℂ)⁻¹) • (y.1 + y.1.adjoint)
      rw [map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
      congr 1
      simp
    · change star (((2 : ℂ)⁻¹) • (y.2 + star y.2)) = ((2 : ℂ)⁻¹) • (y.2 + star y.2)
      rw [star_smul]
      change star ((2 : ℂ)⁻¹) • (y.2 + y.2.adjoint).adjoint = ((2 : ℂ)⁻¹) • (y.2 + y.2.adjoint)
      rw [map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
      congr 1
      simp
  have hx_approx : ‖w - fibIota n x‖ < ‖w‖ / 4 := by
    have hy : ‖w - fibIota n y‖ < ‖w‖ / 4 := by
      have : dist (fibIota n y) w < ‖w‖ / 4 := ha
      rwa [dist_comm, dist_eq_norm] at this
    have hstar_diff : ‖w - fibIota n (star y)‖ = ‖w - fibIota n y‖ := by
      rw [← norm_star, star_sub, hw_star, map_star, star_star]
    have heq : w - fibIota n x = ((2 : ℂ)⁻¹) • ((w - fibIota n y) + (w - fibIota n (star y))) := by
      have hsum : (w - fibIota n y) + (w - fibIota n (star y)) =
          (2 : ℂ) • w - (fibIota n y + fibIota n (star y)) := by
        rw [two_smul]; abel
      rw [hsum, smul_sub, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
      simp only [x, map_smul, map_add]
    rw [heq, norm_smul]
    have hinv : ‖((2 : ℂ)⁻¹)‖ = 2⁻¹ := by norm_num
    rw [hinv]
    calc (2 : ℝ)⁻¹ * ‖(w - fibIota n y) + (w - fibIota n (star y))‖
        ≤ (2 : ℝ)⁻¹ * (‖w - fibIota n y‖ + ‖w - fibIota n (star y)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = ‖w - fibIota n y‖ := by rw [hstar_diff]; ring
      _ < ‖w‖ / 4 := hy
  have hx_norm : 3 / 4 * ‖w‖ < ‖x‖ := by
    have h1 : ‖w‖ ≤ ‖w - fibIota n x‖ + ‖fibIota n x‖ := by
      simpa using norm_add_le (w - fibIota n x) (fibIota n x)
    rw [norm_fibIota] at h1
    linarith
  -- Extract a rank-1 projection `e : FibAlg n` with `e * x * e = lam • e` and `|lam| = ‖x‖`
  have hex_proj : ∃ (e : FibAlg n) (lam : ℝ),
      star e = e ∧ e * e = e ∧ ‖e‖ = 1 ∧ e ≠ 0 ∧ |lam| = ‖x‖ ∧ e * x * e = (lam : ℂ) • e := by
    have hmax : ‖x‖ = max ‖x.1‖ ‖x.2‖ := rfl
    rcases max_choice ‖x.1‖ ‖x.2‖ with h1 | h2
    · have hx1_norm : ‖x.1‖ = ‖x‖ := h1.symm.trans hmax.symm
      have hx1_ne : x.1 ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hx1_norm; linarith
      have hx1_star : star x.1 = x.1 := congrArg Prod.fst hx_star
      obtain ⟨P, lam, hPs, hPi, hPn, hPne, hlam, hPxP⟩ :=
        selfAdjoint_exists_norm_proj x.1 hx1_star hx1_ne
      refine ⟨(P, 0), lam, Prod.ext hPs (by change (0 : EndH (fibB n)).adjoint = 0; exact map_zero _), Prod.ext hPi (mul_zero 0), ?_, ?_, ?_, ?_⟩
      · change max ‖P‖ ‖(0 : EndH (fibB n))‖ = 1
        rw [hPn, norm_zero]; norm_num
      · intro h0; exact hPne (congrArg Prod.fst h0)
      · exact hlam.trans hx1_norm
      · exact Prod.ext hPxP (by change 0 * x.2 * 0 = (lam : ℂ) • (0 : EndH (fibB n)); rw [zero_mul, mul_zero]; exact ContinuousLinearMap.ext fun _ => (smul_zero (lam : ℂ)).symm)
    · have hx2_norm : ‖x.2‖ = ‖x‖ := h2.symm.trans hmax.symm
      have hx2_ne : x.2 ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hx2_norm; linarith
      have hx2_star : star x.2 = x.2 := congrArg Prod.snd hx_star
      obtain ⟨P, lam, hPs, hPi, hPn, hPne, hlam, hPxP⟩ :=
        selfAdjoint_exists_norm_proj x.2 hx2_star hx2_ne
      refine ⟨(0, P), lam, Prod.ext (by change (0 : EndH (fibA n)).adjoint = 0; exact map_zero _) hPs, Prod.ext (mul_zero 0) hPi, ?_, ?_, ?_, ?_⟩
      · change max ‖(0 : EndH (fibA n))‖ ‖P‖ = 1
        rw [hPn, norm_zero]; norm_num
      · intro h0; exact hPne (congrArg Prod.snd h0)
      · exact hlam.trans hx2_norm
      · exact Prod.ext (by change 0 * x.1 * 0 = (lam : ℂ) • (0 : EndH (fibA n)); rw [zero_mul, mul_zero]; exact ContinuousLinearMap.ext fun _ => (smul_zero (lam : ℂ)).symm) hPxP
  rcases hex_proj with ⟨e, lam, _, he_idem, he_norm, he_ne, hlam_abs, hexe⟩
  have hlam_pos : 0 < |lam| := by linarith
  have hlam_ne : (lam : ℂ) ≠ 0 := by
    intro h0
    have : lam = 0 := by exact_mod_cast h0
    rw [this, abs_zero] at hlam_pos
    exact lt_irrefl 0 hlam_pos
  -- Neumann series in the corner algebra `E * FibCStar * E` gives `E ∈ J`
  let E : FibCStar := fibIota n e
  have hE_idem : E * E = E := by
    change fibIota n e * fibIota n e = fibIota n e
    rw [← map_mul, he_idem]
  have hE_norm : ‖E‖ = 1 := by
    rw [norm_fibIota, he_norm]
  let t : FibCStar := E - ((lam : ℂ)⁻¹) • (E * w * E)
  have hEt : E * t = t := by
    simp only [t, mul_sub, hE_idem, mul_smul_comm, ← mul_assoc]
  have htE : t * E = t := by
    simp only [t, sub_mul, hE_idem, smul_mul_assoc, mul_assoc]
  have ht_norm : ‖t‖ < 1 := by
    have hExe : E * fibIota n x * E = (lam : ℂ) • E := by
      change fibIota n e * fibIota n x * fibIota n e = (lam : ℂ) • fibIota n e
      rw [← map_mul, ← map_mul, hexe, map_smul]
    have ht_eq : t = ((lam : ℂ)⁻¹) • (E * (fibIota n x - w) * E) := by
      simp only [t, mul_sub, sub_mul, hExe, smul_sub, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
    rw [ht_eq, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, hlam_abs]
    have hdiff : ‖fibIota n x - w‖ = ‖w - fibIota n x‖ := norm_sub_rev _ _
    have hmul : ‖E * (fibIota n x - w) * E‖ ≤ ‖w - fibIota n x‖ := by
      calc ‖E * (fibIota n x - w) * E‖
          ≤ ‖E * (fibIota n x - w)‖ * ‖E‖ := norm_mul_le _ _
        _ ≤ (‖E‖ * ‖fibIota n x - w‖) * ‖E‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ = ‖w - fibIota n x‖ := by rw [hE_norm, one_mul, mul_one, hdiff]
    have hbound : ‖x‖⁻¹ * ‖E * (fibIota n x - w) * E‖ ≤ ‖x‖⁻¹ * ‖w - fibIota n x‖ :=
      mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (norm_nonneg _))
    have hlt : ‖x‖⁻¹ * ‖w - fibIota n x‖ < 1 := by
      rw [inv_mul_lt_one₀ (by linarith)]
      linarith
    exact lt_of_le_of_lt hbound hlt
  have hEt_pow : ∀ k : ℕ, E * t ^ (k + 1) = t ^ (k + 1) := by
    intro k
    rw [pow_succ', ← mul_assoc, hEt]
  have hs_summable : Summable (fun k : ℕ => E * t ^ k) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => ‖t‖ ^ k)
      (summable_geometric_of_lt_one (norm_nonneg t) ht_norm) (fun k => ?_)
    calc ‖E * t ^ k‖ ≤ ‖E‖ * ‖t ^ k‖ := norm_mul_le _ _
      _ = ‖t ^ k‖ := by rw [hE_norm, one_mul]
      _ ≤ ‖t‖ ^ k := by
          induction k with
          | zero =>
            have : ‖(1 : FibCStar)‖ ≤ 1 := by
              change ‖(mkLim 0 1 : FibCStar)‖ ≤ 1
              rw [UniformSpace.Completion.norm_coe, norm_mkLim]
              change max ‖(1 : EndH 1)‖ ‖(1 : EndH 1)‖ ≤ 1
              have h1 : ‖(1 : EndH 1)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
              exact max_le h1 h1
            simpa using this
          | succ m ih =>
            calc ‖t ^ (m + 1)‖ = ‖t ^ m * t‖ := by rw [pow_succ]
              _ ≤ ‖t ^ m‖ * ‖t‖ := norm_mul_le _ _
              _ ≤ ‖t‖ ^ m * ‖t‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg t)
              _ = ‖t‖ ^ (m + 1) := by rw [pow_succ]
  let u : FibCStar := ∑' k : ℕ, E * t ^ k
  have hu_mul : u * (E - t) = E := by
    have h1 : u * E = u := by
      have hterm : ∀ k : ℕ, (E * t ^ k) * E = E * t ^ k := by
        intro k
        cases k with
        | zero => simp [hE_idem]
        | succ m => rw [pow_succ, mul_assoc, mul_assoc (t ^ m), htE]
      calc u * E = ∑' k : ℕ, (E * t ^ k) * E := (hs_summable.tsum_mul_right E).symm
        _ = ∑' k : ℕ, E * t ^ k := tsum_congr hterm
    have h2 : u * t = ∑' k : ℕ, E * t ^ (k + 1) := by
      calc u * t = ∑' k : ℕ, (E * t ^ k) * t := (hs_summable.tsum_mul_right t).symm
        _ = ∑' k : ℕ, E * t ^ (k + 1) := tsum_congr fun k => by rw [mul_assoc, pow_succ]
    rw [mul_sub, h1, h2]
    have hsplit : u = E * t ^ 0 + ∑' k : ℕ, E * t ^ (k + 1) := hs_summable.tsum_eq_zero_add
    rw [hsplit, pow_zero, mul_one, add_sub_cancel_right]
  have hE_mem : E ∈ J := by
    have hEt_eq : E - t = ((lam : ℂ)⁻¹) • (E * w * E) := by simp [t]
    rw [← hu_mul, hEt_eq, mul_smul_comm]
    have hmulJ : u * (E * w * E) ∈ J :=
      J.mul_mem_left u _ (J.mul_mem_right _ E (J.mul_mem_left E w hwJ))
    have hsmulJ : ((lam : ℂ)⁻¹) • (u * (E * w * E)) =
        algebraMap ℂ FibCStar ((lam : ℂ)⁻¹) * (u * (E * w * E)) := Algebra.smul_def _ _
    rw [hsmulJ]
    exact J.mul_mem_left _ _ hmulJ
  -- Push `e` forward two steps to `FibAlg (n + 2)` where both components are nonzero
  let e₁ : FibAlg (n + 1) := fibMap n e
  let e₂ : FibAlg (n + 2) := fibMap (n + 1) e₁
  have he₂_mem : fibIota (n + 2) e₂ ∈ J := by
    have h1 : fibIota (n + 2) e₂ = fibIota (n + 1) e₁ :=
      congrArg (fun f : FibAlg (n + 1) →⋆ₐ[ℂ] FibCStar => f e₁) (fibIota_comp (n + 1))
    have h2 : fibIota (n + 1) e₁ = E :=
      congrArg (fun f : FibAlg n →⋆ₐ[ℂ] FibCStar => f e) (fibIota_comp n)
    rw [h1, h2]
    exact hE_mem
  have he₁_fst_ne : e₁.1 ≠ 0 := by
    intro h0
    have hn0 : ‖e₁.1‖ = 0 := by rw [h0, norm_zero]
    change ‖blockDiag e.1 e.2‖ = 0 at hn0
    rw [norm_blockDiag] at hn0
    have h1 : ‖e.1‖ = 0 := le_antisymm (le_trans (le_max_left _ _) hn0.le) (norm_nonneg _)
    have h2 : ‖e.2‖ = 0 := le_antisymm (le_trans (le_max_right _ _) hn0.le) (norm_nonneg _)
    exact he_ne (Prod.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2))
  have he₂_snd_ne : e₂.2 ≠ 0 := he₁_fst_ne
  have he₂_fst_ne : e₂.1 ≠ 0 := by
    intro h0
    have hn0 : ‖e₂.1‖ = 0 := by rw [h0, norm_zero]
    change ‖blockDiag e₁.1 e₁.2‖ = 0 at hn0
    rw [norm_blockDiag] at hn0
    have h1 : ‖e₁.1‖ = 0 := le_antisymm (le_trans (le_max_left _ _) hn0.le) (norm_nonneg _)
    exact he₁_fst_ne (norm_eq_zero.mp h1)
  -- Since both `EndH` factors are simple, `1 ∈ J`
  obtain ⟨L₁, R₁, hLR₁⟩ := endH_one_in_ideal e₂.1 he₂_fst_ne
  obtain ⟨L₂, R₂, hLR₂⟩ := endH_one_in_ideal e₂.2 he₂_snd_ne
  have hsum_mem : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → FibCStar),
      (∀ i ∈ s, f i ∈ J) → ∑ i ∈ s, f i ∈ J := by
    intro ι _ s f
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty]
      exact J.zero_mem
    | @insert a s ha ih =>
      intro hf
      rw [Finset.sum_insert ha]
      exact J.add_mem (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have h10 : fibIota (n + 2) (1, 0) ∈ J := by
    have heq : ((1, 0) : FibAlg (n + 2)) = ∑ i : Fin (fibA (n + 2)), (L₁ i, 0) * e₂ * (R₁ i, 0) := by
      apply Prod.ext
      · rw [Prod.fst_sum]; exact hLR₁.symm
      · rw [Prod.snd_sum]; simp
    rw [heq, map_sum]
    refine hsum_mem Finset.univ _ fun i _ => ?_
    rw [map_mul, map_mul]
    exact J.mul_mem_right _ _ (J.mul_mem_left _ _ he₂_mem)
  have h01 : fibIota (n + 2) (0, 1) ∈ J := by
    have heq : ((0, 1) : FibAlg (n + 2)) = ∑ i : Fin (fibB (n + 2)), (0, L₂ i) * e₂ * (0, R₂ i) := by
      apply Prod.ext
      · rw [Prod.fst_sum]; simp
      · rw [Prod.snd_sum]; exact hLR₂.symm
    rw [heq, map_sum]
    refine hsum_mem Finset.univ _ fun i _ => ?_
    rw [map_mul, map_mul]
    exact J.mul_mem_right _ _ (J.mul_mem_left _ _ he₂_mem)
  have h1_mem : (1 : FibCStar) ∈ J := by
    have h1eq : (1 : FibCStar) = fibIota (n + 2) (1, 0) + fibIota (n + 2) (0, 1) := by
      rw [← map_add]
      have : ((1, 0) + (0, 1) : FibAlg (n + 2)) = 1 := Prod.ext (add_zero 1) (zero_add 1)
      rw [this, map_one]
    rw [h1eq]
    exact J.add_mem h10 h01
  apply le_antisymm le_top
  intro a _
  simpa using J.mul_mem_left a 1 h1_mem

private lemma bot_isPrimitive_fibCStar : IsPrimitiveIdeal (⊥ : TwoSidedIdeal FibCStar) := by
  have h10 : (1 : FibCStar) ≠ 0 := by
    intro h0
    have hn : ‖(1 : FibCStar)‖ = 0 := by rw [h0, norm_zero]
    have h1 : ‖(1 : FibCStar)‖ = 1 := by
      change ‖fibIota 0 (1, 1)‖ = 1
      rw [norm_fibIota]
      change max ‖(1 : EndH 1)‖ ‖(1 : EndH 1)‖ = 1
      have hid : ‖(1 : EndH 1)‖ = 1 := by
        apply le_antisymm ContinuousLinearMap.norm_id_le
        let u : Hilb 1 := EuclideanSpace.single 0 1
        have hu : ‖u‖ = 1 := by simp [u]
        calc (1 : ℝ) = ‖(1 : EndH 1) u‖ := by simpa using hu.symm
          _ ≤ ‖(1 : EndH 1)‖ * ‖u‖ := (1 : EndH 1).le_opNorm u
          _ = ‖(1 : EndH 1)‖ := by rw [hu, mul_one]
      rw [hid, max_self]
    linarith
  have : Nontrivial FibCStar := ⟨⟨1, 0, h10⟩⟩
  obtain ⟨𝔪, hmax, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal FibCStar) bot_ne_top
  have hsimple : IsSimpleModule FibCStar (FibCStar ⧸ 𝔪) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hmax)
  refine ⟨FibCStar ⧸ 𝔪, inferInstance, inferInstance, hsimple, ?_⟩
  let ann : TwoSidedIdeal FibCStar :=
    TwoSidedIdeal.mk' {a : FibCStar | ∀ m : FibCStar ⧸ 𝔪, a • m = 0}
      (fun m => zero_smul _ m)
      (fun hx hy m => by rw [add_smul, hx m, hy m, add_zero])
      (fun hx m => by rw [neg_smul, hx m, neg_zero])
      (fun {x y} hy m => by rw [mul_smul, hy m, smul_zero])
      (fun {x y} hx m => by rw [mul_smul, hx (y • m)])
  have hann_ne_top : ann ≠ ⊤ := by
    intro htop
    have h1mem : (1 : FibCStar) ∈ ann := by rw [htop]; trivial
    have h1mem' : ∀ m : FibCStar ⧸ 𝔪, (1 : FibCStar) • m = 0 :=
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ 1).mp h1mem
    have hq : (1 : FibCStar) • (Submodule.Quotient.mk (1 : FibCStar) : FibCStar ⧸ 𝔪) = 0 := h1mem' _
    rw [one_smul, Submodule.Quotient.mk_eq_zero] at hq
    exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 hq isUnit_one)
  have hann_bot : ann = ⊥ := by
    by_contra hne
    exact hann_ne_top (fibCStar_simple ann hne)
  intro a
  rw [← hann_bot]
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a

/-! ### 6. No primitive ideal of `FibAlg n` is `⊥` -/

private lemma primitive_ideal_fibAlg_ne_bot (n : ℕ) (I : TwoSidedIdeal (FibAlg n))
    (hI : IsPrimitiveIdeal I) : I ≠ ⊥ := by
  rcases hI with ⟨M, _, _, hsimple, hmem⟩
  let e₁ : FibAlg n := (1, 0)
  let e₂ : FibAlg n := (0, 1)
  have he₁_comm : ∀ x : FibAlg n, x * e₁ = e₁ * x := fun x => Prod.ext (by change x.1 * 1 = 1 * x.1; simp) (by change x.2 * 0 = 0 * x.2; simp)
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have h1 : (1 : EndH (fibA n)) = 0 := congrArg Prod.fst h0
    let u : Hilb (fibA n) := EuclideanSpace.single ⟨0, fibA_pos n⟩ 1
    have hu : u ≠ 0 := by
      intro hu0
      have := congrArg (fun v : Hilb (fibA n) => v ⟨0, fibA_pos n⟩) hu0
      simp [u] at this
    exact hu (by simpa using congrArg (fun f : EndH (fibA n) => f u) h1)
  have he₂_ne : e₂ ≠ 0 := by
    intro h0
    have h1 : (1 : EndH (fibB n)) = 0 := congrArg Prod.snd h0
    let u : Hilb (fibB n) := EuclideanSpace.single ⟨0, fibB_pos n⟩ 1
    have hu : u ≠ 0 := by
      intro hu0
      have := congrArg (fun v : Hilb (fibB n) => v ⟨0, fibB_pos n⟩) hu0
      simp [u] at this
    exact hu (by simpa using congrArg (fun f : EndH (fibB n) => f u) h1)
  let N₁ : Submodule (FibAlg n) M :=
    { carrier := {m : M | e₁ • m = m}
      add_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, smul_add] at ha hb ⊢; rw [ha, hb]
      zero_mem' := by simp
      smul_mem' := fun x m hm => by
        simp only [Set.mem_ofPred_eq] at hm ⊢
        rw [← mul_smul, ← he₁_comm x, mul_smul, hm] }
  rcases hsimple.eq_bot_or_eq_top N₁ with hbot | htop
  · have he₁_mem : e₁ ∈ I := by
      rw [hmem]
      intro m
      have hm : e₁ • m ∈ N₁ := by
        show e₁ • (e₁ • m) = e₁ • m
        rw [← mul_smul]
        have : e₁ * e₁ = e₁ := Prod.ext (mul_one 1) (mul_zero 0)
        rw [this]
      rw [hbot, Submodule.mem_bot] at hm
      exact hm
    intro hIbot
    rw [hIbot, TwoSidedIdeal.mem_bot] at he₁_mem
    exact he₁_ne he₁_mem
  · have he₂_mem : e₂ ∈ I := by
      rw [hmem]
      intro m
      have hm : m ∈ N₁ := by rw [htop]; trivial
      have hm' : e₁ • m = m := hm
      calc e₂ • m = e₂ • (e₁ • m) := by rw [hm']
        _ = (e₂ * e₁) • m := (mul_smul e₂ e₁ m).symm
        _ = 0 := by
          have : e₂ * e₁ = 0 := Prod.ext (zero_mul 1) (mul_zero 1)
          rw [this]; exact zero_smul (FibAlg n) m
    intro hIbot
    rw [hIbot, TwoSidedIdeal.mem_bot] at he₂_mem
    exact he₂_ne he₂_mem

end OMA.P_mo_361809

theorem OMA.solution : type_of% @OMA.S_mo_361809.main := by
  intro H
  have hclosed : IsClosed ((⊥ : TwoSidedIdeal OMA.P_mo_361809.FibCStar) : Set OMA.P_mo_361809.FibCStar) := by
    have : ((⊥ : TwoSidedIdeal OMA.P_mo_361809.FibCStar) : Set OMA.P_mo_361809.FibCStar) = {0} := by
      ext x; simp
    rw [this]
    exact isClosed_singleton
  have hmod : OMA.S_mo_361809.IsModularIdeal (⊥ : TwoSidedIdeal OMA.P_mo_361809.FibCStar) :=
    ⟨1, fun a => by simp⟩
  obtain ⟨Iseq, hIseq, _, hlim⟩ :=
    @H OMA.P_mo_361809.FibAlg OMA.P_mo_361809.instCStarAlgebraFibAlg
      OMA.P_mo_361809.fibMap OMA.P_mo_361809.FibCStar inferInstance
      OMA.P_mo_361809.fibIota
      OMA.P_mo_361809.fibCStar_isDirectLimit ⊥ hclosed OMA.P_mo_361809.bot_isPrimitive_fibCStar hmod
  have hne : Iseq 0 ≠ ⊥ := OMA.P_mo_361809.primitive_ideal_fibAlg_ne_bot 0 (Iseq 0) (hIseq 0).2.1
  have hex : ∃ x : OMA.P_mo_361809.FibAlg 0, x ∈ Iseq 0 ∧ x ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    apply le_antisymm _ bot_le
    intro x hx
    rw [TwoSidedIdeal.mem_bot]
    exact h x hx
  rcases hex with ⟨x, hxI, hx0⟩
  have hmem : OMA.P_mo_361809.fibIota 0 x ∈
      closure (⋃ n, (OMA.P_mo_361809.fibIota n) '' (Iseq n : Set (OMA.P_mo_361809.FibAlg n))) :=
    subset_closure (Set.mem_iUnion.mpr ⟨0, x, hxI, rfl⟩)
  rw [← hlim] at hmem
  change OMA.P_mo_361809.fibIota 0 x ∈ (⊥ : TwoSidedIdeal OMA.P_mo_361809.FibCStar) at hmem
  rw [TwoSidedIdeal.mem_bot] at hmem
  have hx0' : x = 0 := OMA.P_mo_361809.fibIota_injective 0 (hmem.trans (map_zero _).symm)
  exact hx0 hx0'
