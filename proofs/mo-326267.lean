import OMAStatements.S_mo_326267
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

open ContinuousLinearMap OMA.S_mo_326267

namespace OMA.S_mo_326267

private abbrev Dual := WithLp 1 (ℂ × ℂ)

private def fstDual : Dual →L[ℂ] ℂ := WithLp.fstL 1 ℂ ℂ ℂ
private def sndDual : Dual →L[ℂ] ℂ := WithLp.sndL 1 ℂ ℂ ℂ

private def augmentation : Dual →L[ℂ] ℂ →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).comp fstDual

private def pureTensor : ℂ →L[ℂ] Dual →L[ℂ] ℂ := augmentation.flip

private def intoDual : (Dual →L[ℂ] ℂ) × (Dual →L[ℂ] ℂ) →L[ℂ] Dual →L[ℂ] Dual :=
  (compL ℂ Dual (ℂ × ℂ) Dual
    (WithLp.prodContinuousLinearEquiv 1 ℂ ℂ ℂ).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.prodL (𝕜 := ℂ) ℂ).toContinuousLinearMap

private def dualMul : Dual →L[ℂ] Dual →L[ℂ] Dual :=
  intoDual.comp ((pureTensor.comp fstDual).prod
    (pureTensor.comp sndDual + (((ContinuousLinearMap.mul ℂ ℂ).comp sndDual).flip.comp fstDual)))

private def epsilonAction : ℂ →L[ℂ] Dual →L[ℂ] Dual :=
  intoDual.comp ((0 : ℂ →L[ℂ] Dual →L[ℂ] ℂ).prod pureTensor)

@[simp] private theorem pure_apply (x : ℂ) (y : Dual) :
    pureTensor x y = y.fst * x := rfl

@[simp] private theorem augmentation_apply (y : Dual) (x : ℂ) :
    augmentation y x = y.fst * x := rfl

@[simp] private theorem dual_mul_apply (b y : Dual) :
    dualMul b y = WithLp.toLp 1 (y.fst * b.fst, y.fst * b.snd + y.snd * b.fst) := rfl

@[simp] private theorem epsilon_apply (a : ℂ) (y : Dual) :
    epsilonAction a y = WithLp.toLp 1 (0, y.fst * a) := rfl

private theorem dual_norm (y : Dual) : ‖y‖ = ‖y.fst‖ + ‖y.snd‖ :=
  WithLp.prod_norm_eq_of_L1 y

private theorem dualMul_norm : ‖dualMul‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one
  intro b y
  simp only [dual_mul_apply, dual_norm, WithLp.toLp_fst, WithLp.toLp_snd, norm_mul, one_mul]
  have h := norm_add_le (y.fst * b.snd) (y.snd * b.fst)
  simp only [norm_mul] at h
  calc
    _ ≤ ‖y.fst‖ * ‖b.fst‖ + (‖y.fst‖ * ‖b.snd‖ + ‖y.snd‖ * ‖b.fst‖) :=
      add_le_add (le_refl _) h
    _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg b.snd) (norm_nonneg y.snd)]

private def oneDual : Dual := WithLp.toLp 1 (1, 0)

private theorem pureTensor_universal :
    IsBalancedProjectiveTensor (0 : ℂ →L[ℂ] ℂ →L[ℂ] ℂ) epsilonAction pureTensor := by
  refine ⟨?_, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one
    intro x y
    simp only [pure_apply, norm_mul, one_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (WithLp.norm_fst_le ℂ y) (norm_nonneg x)
  · intro a x y
    simp
  · intro W _ _ _ b hb
    have vanish (x z : ℂ) : b x (WithLp.toLp 1 (0, z)) = 0 := by
      simpa [oneDual] using (hb z x oneDual).symm
    refine ⟨b.flip oneDual, ?_, ?_, ?_⟩
    · intro x y
      have hy : WithLp.toLp 1 (0, y.snd) + y.fst • oneDual = y := by
        apply WithLp.ofLp_injective 1
        apply Prod.ext
        · change 0 + y.fst * 1 = y.fst
          simp
        · change y.snd + y.fst * 0 = y.snd
          simp
      change b (y.fst * x) oneDual = b x y
      calc
        _ = y.fst • b x oneDual := by
          rw [← smul_eq_mul, map_smul]
          rfl
        _ = b x (WithLp.toLp 1 (0, y.snd) + y.fst • oneDual) := by simp [vanish]
        _ = b x y := congrArg (b x) hy
    · simpa [opNorm_flip, oneDual, dual_norm] using b.flip.le_opNorm oneDual
    · intro g hg
      apply ContinuousLinearMap.ext
      intro x
      simpa [oneDual] using hg x oneDual

private theorem augmentation_rankOne_zero {U : ℂ →L[ℂ] ℂ}
    (hU : U ∈ rankOne dualMul augmentation) : U = 0 := by
  obtain ⟨v, w, hv, hw, rfl⟩ := hU
  let eps : Dual := WithLp.toLp 1 (0, 1)
  have hvzero (x : ℂ) : (v x).fst = 0 := by
    have h := congrArg WithLp.snd (hv eps x)
    simpa [eps] using h.symm
  have hwzero (z : ℂ) : w (WithLp.toLp 1 (0, z)) = 0 := by
    simpa [eps, oneDual] using hw (WithLp.toLp 1 (0, z)) oneDual
  apply ContinuousLinearMap.ext
  intro x
  have h : WithLp.toLp 1 (0, (v x).snd) = v x := by
    apply WithLp.ofLp_injective 1
    exact Prod.ext (hvzero x).symm rfl
  change w (v x) = 0
  rw [← h]
  exact hwzero _

private theorem augmentation_compact_zero {U : ℂ →L[ℂ] ℂ}
    (hU : U ∈ compactOperators dualMul augmentation) : U = 0 := by
  have hspan : Submodule.span ℂ (rankOne dualMul augmentation) ≤ ⊥ :=
    Submodule.span_le.mpr fun U' h => by
      change U' ∈ (⊥ : Submodule ℂ (ℂ →L[ℂ] ℂ))
      rw [Submodule.mem_bot]
      exact augmentation_rankOne_zero h
  have h := Submodule.topologicalClosure_mono hspan hU
  have hclosed : IsClosed ((⊥ : Submodule ℂ (ℂ →L[ℂ] ℂ)) : Set (ℂ →L[ℂ] ℂ)) :=
    isClosed_singleton
  rwa [hclosed.submodule_topologicalClosure_eq, Submodule.mem_bot] at h

universe v

private theorem identity_compact {𝕜 R : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup R] [NormedSpace 𝕜 R] (r : R →L[𝕜] R →L[𝕜] R) :
    ContinuousLinearMap.id 𝕜 R ∈ compactOperators r r :=
  (Submodule.le_topologicalClosure _) (Submodule.subset_span
    ⟨ContinuousLinearMap.id 𝕜 R, ContinuousLinearMap.id 𝕜 R, fun _ _ => rfl,
      fun _ _ => rfl, rfl⟩)

end OMA.S_mo_326267

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326267.main) := by
  intro h
  have hzero : ‖(0 : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_zero.le.trans zero_le_one
  obtain ⟨U, hU, hEq⟩ := h ℂ ℂ Dual ℂ Dual ℂ 0 dualMul 0 epsilonAction dualMul augmentation
    pureTensor hzero dualMul_norm (by intro; simp) (by
      intro a b x
      apply WithLp.ofLp_injective 1
      ext <;> simp <;> ring) (by intro; simp) (by
      intro a b x
      apply WithLp.ofLp_injective 1
      ext <;> simp <;> ring) (by
      intro a b x
      simp
      ring) pureTensor_universal (by
      intro a a' y
      simp
      rfl) (by
      intro a b y
      simp
      ring) (by
      intro b x y
      simp
      ring)
    (ContinuousLinearMap.id ℂ ℂ) (ContinuousLinearMap.id ℂ Dual)
    (identity_compact 0) (identity_compact dualMul) (fun _ _ => rfl)
  have h1 := hEq 1 oneDual
  rw [augmentation_compact_zero hU] at h1
  simp [oneDual] at h1

namespace OMA.S_mo_326267

section Unital

universe w

variable {k A B E F P : Type w} [NontriviallyNormedField k]
  [NormedAddCommGroup A] [NormedSpace k A]
  [NormedAddCommGroup B] [NormedSpace k B]
  [NormedAddCommGroup E] [NormedSpace k E]
  [NormedAddCommGroup F] [NormedSpace k F]
  [NormedAddCommGroup P] [NormedSpace k P]

private theorem compactSandwich
    {r : B →L[k] B →L[k] B} {f : B →L[k] F →L[k] F} {p : B →L[k] P →L[k] P}
    {S : F →L[k] F} (hS : S ∈ compactOperators r f)
    {g : P →L[k] F} (hg : Intertwines p f g)
    {j : F →L[k] P} (hj : Intertwines f p j) :
    j.comp (S.comp g) ∈ compactOperators r p := by
  let K := compactOperators r p
  let C : (F →L[k] F) →L[k] P →L[k] P :=
    (compL k P F P j).comp ((compL k P F F).flip g)
  have hspan : Submodule.span k (rankOne r f) ≤ K.comap C.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨α, β, hα, hβ, rfl⟩
    apply (Submodule.span k (rankOne r p)).le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨α.comp g, j.comp β,
      fun b x => by simp only [comp_apply, hg b x, hα b (g x)],
      fun b y => by simp only [comp_apply, hβ b y, hj b (β y)], rfl⟩
  exact (closure_minimal hspan
    ((Submodule.span k (rankOne r p)).isClosed_topologicalClosure.preimage C.continuous)) hS

private theorem compact_intertwines
    {r : A →L[k] A →L[k] A} {e : A →L[k] E →L[k] E}
    {T : E →L[k] E} (hT : T ∈ compactOperators r e) : Intertwines e e T := by
  let M : Submodule k (E →L[k] E) :=
    { carrier := {U | Intertwines e e U}
      zero_mem' := by intro a x; simp
      add_mem' := fun {U V} hU hV a x => by simp [hU a x, hV a x]
      smul_mem' := fun c {U} hU a x => by simp [hU a x] }
  have hspan : Submodule.span k (rankOne r e) ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨α, β, hα, hβ, rfl⟩ a x
    simp only [comp_apply, hα a x, hβ a (α x)]
  have hclosed : IsClosed (M : Set (E →L[k] E)) := by
    change IsClosed {U : E →L[k] E | ∀ a x, U (e a x) = e a (U x)}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun x =>
      isClosed_eq (ContinuousLinearMap.apply k E (e a x)).continuous
        ((e a).continuous.comp (ContinuousLinearMap.apply k E x).continuous)
  exact closure_minimal hspan hclosed hT

private theorem bilinearComp_bound
    (τ : E →L[k] F →L[k] P) (T : E →L[k] E) (S : F →L[k] F) :
    ‖τ.bilinearComp T S‖ ≤ ‖τ‖ * ‖T‖ * ‖S‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro x y
  rw [bilinearComp_apply]
  calc
    _ ≤ ‖τ‖ * ‖T x‖ * ‖S y‖ := τ.le_opNorm₂ _ _
    _ ≤ ‖τ‖ * (‖T‖ * ‖x‖) * (‖S‖ * ‖y‖) := by
      gcongr
      · exact T.le_opNorm x
      · exact S.le_opNorm y
    _ = _ := by ring

variable [CompleteSpace F] [CompleteSpace P]

end Unital

end OMA.S_mo_326267
