import OMAStatements.S_mo_324752
import Mathlib

namespace W91A
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u

noncomputable section

variable (K : Type u) [Field K]


instance projR : Projective (ModuleCat.of (PowerSeries K) (PowerSeries K)) :=
  ModuleCat.projective_of_free (Module.Basis.singleton Unit (PowerSeries K))

lemma X_ne : (PowerSeries.X : PowerSeries K) ≠ 0 := PowerSeries.X_ne_zero

lemma mkQ_eq_zero (a : (PowerSeries K)) : (Ideal.span {(PowerSeries.X : PowerSeries K)}).mkQ a = 0 ↔ ∃ c, a = PowerSeries.X * c := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, mul_comm _ _⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, mul_comm _ _⟩

def SX : ShortComplex (ModuleCat.{u} (PowerSeries K)) :=
  ModuleCat.shortComplexOfCompEqZero (LinearMap.mulLeft (PowerSeries K) (PowerSeries.X : PowerSeries K))
    (Ideal.span {(PowerSeries.X : PowerSeries K)}).mkQ (by
      ext
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      exact (mkQ_eq_zero K _).2 ⟨_, rfl⟩)

lemma SX_exact : (SX K).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · show Function.Exact (LinearMap.mulLeft (PowerSeries K) (PowerSeries.X : PowerSeries K)) (Ideal.span {(PowerSeries.X : PowerSeries K)}).mkQ
    intro a
    rw [mkQ_eq_zero]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · show Function.Injective (LinearMap.mulLeft (PowerSeries K) (PowerSeries.X : PowerSeries K))
    intro a b h
    change PowerSeries.X * a = PowerSeries.X * b at h
    exact mul_left_cancel₀ (X_ne K) h
  · show Function.Surjective (Ideal.span {(PowerSeries.X : PowerSeries K)}).mkQ
    intro a
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective (Ideal.span {(PowerSeries.X : PowerSeries K)}) a
    exact ⟨b, rfl⟩

lemma ltk : HasProjectiveDimensionLT (ModuleCat.of (PowerSeries K) (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)})) 2 :=
  (SX_exact K).hasProjectiveDimensionLT_X₃ 1 (show HasProjectiveDimensionLT (ModuleCat.of (PowerSeries K) (PowerSeries K)) 1 from inferInstance)
    (show HasProjectiveDimensionLT (ModuleCat.of (PowerSeries K) (PowerSeries K)) 2 from hasProjectiveDimensionLT_of_ge _ 1 2 (by norm_num))

lemma ltM : HasProjectiveDimensionLT (ModuleCat.of (PowerSeries K) ((PowerSeries K) × (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)}))) 2 := by
  have := ltk K
  have : HasProjectiveDimensionLT (ModuleCat.of (PowerSeries K) (PowerSeries K)) 2 := hasProjectiveDimensionLT_of_ge _ 1 2 (by norm_num)
  exact hasProjectiveDimensionLT_of_iso (ModuleCat.biprodIsoProd (ModuleCat.of (PowerSeries K) (PowerSeries K)) (ModuleCat.of (PowerSeries K) (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)}))) 2

lemma one_ne : (Ideal.span {(PowerSeries.X : PowerSeries K)}).mkQ (1 : (PowerSeries K)) ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := (mkQ_eq_zero K 1).1 h
  have := congrArg (PowerSeries.constantCoeff (R := K)) hc
  simp at this

lemma X_smul_k (b : (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)})) : (PowerSeries.X : (PowerSeries K)) • b = 0 := by
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective (Ideal.span {(PowerSeries.X : PowerSeries K)}) b
  rw [← LinearMap.map_smul, mkQ_eq_zero]
  exact ⟨b, rfl⟩

lemma notProj : ¬ Projective (ModuleCat.of (PowerSeries K) ((PowerSeries K) × (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)}))) := by
  intro hP
  let p : ModuleCat.of (PowerSeries K) ((PowerSeries K) × (PowerSeries K)) ⟶ ModuleCat.of (PowerSeries K) ((PowerSeries K) × (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)})) :=
    ModuleCat.ofHom (LinearMap.prodMap LinearMap.id (Ideal.span {(PowerSeries.X : PowerSeries K)}).mkQ)
  have hp : Epi p := by
    rw [ModuleCat.epi_iff_surjective]
    rintro ⟨a, b⟩
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective (Ideal.span {(PowerSeries.X : PowerSeries K)}) b
    exact ⟨(a, b), rfl⟩
  let s := Projective.factorThru (𝟙 _) p
  have hs : s ≫ p = 𝟙 _ := Projective.factorThru_comp _ _
  let y : (PowerSeries K) × (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)}) := (0, (Ideal.span {(PowerSeries.X : PowerSeries K)}).mkQ 1)
  have hy : (PowerSeries.X : (PowerSeries K)) • y = 0 := by
    simp only [y, Prod.smul_mk, smul_zero, X_smul_k, Prod.mk_zero_zero]
  have hc : s.hom y = 0 := by
    have h2 : (PowerSeries.X : (PowerSeries K)) • s.hom y = 0 := by
      rw [← LinearMap.map_smul, hy, map_zero]
    have e1 := congrArg Prod.fst h2
    have e2 := congrArg Prod.snd h2
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, smul_eq_mul] at e1 e2
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_left (X_ne K)) ((mul_eq_zero.1 e2).resolve_left (X_ne K))
  have : p.hom (s.hom y) = y := by
    rw [← ModuleCat.comp_apply, hs]
    rfl
  rw [hc, map_zero] at this
  exact one_ne K (congrArg Prod.snd this).symm

lemma killX (e : Ext (ModuleCat.of (PowerSeries K) ((PowerSeries K) × (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)}))) (ModuleCat.of (PowerSeries K) (PowerSeries K)) 1) :
    (PowerSeries.X : (PowerSeries K)) • e = 0 := by
  have h1 : (PowerSeries.X : (PowerSeries K)) • 𝟙 (ModuleCat.of (PowerSeries K) ((PowerSeries K) × (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)}))) =
      ModuleCat.ofHom ((PowerSeries.X : (PowerSeries K)) • LinearMap.fst (PowerSeries K) (PowerSeries K) (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)})) ≫
        ModuleCat.ofHom (LinearMap.inl (PowerSeries K) (PowerSeries K) (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)})) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    refine Prod.ext ?_ ?_
    · simp
    · simp [X_smul_k]
  have h2 : (PowerSeries.X : (PowerSeries K)) • e =
      (Ext.mk₀ ((PowerSeries.X : (PowerSeries K)) • 𝟙 (ModuleCat.of (PowerSeries K) ((PowerSeries K) × (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)}))))).comp e (zero_add 1) := by
    rw [Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]
  rw [h2, h1, ← Ext.mk₀_comp_mk₀_assoc]
  rw [Ext.eq_zero_of_projective ((Ext.mk₀ (ModuleCat.ofHom (LinearMap.inl (PowerSeries K) (PowerSeries K) (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)})))).comp e (zero_add 1) : Ext (ModuleCat.of (PowerSeries K) (PowerSeries K)) (ModuleCat.of (PowerSeries K) (PowerSeries K)) (0 + 1))]
  exact Ext.comp_zero _ _ _ _ _

lemma pd1 : projectiveDimension (ModuleCat.of (PowerSeries K) ((PowerSeries K) × (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)}))) = ((1 : ℕ) : WithBot ℕ∞) := by
  apply le_antisymm
  · rw [projectiveDimension_le_iff]
    exact ltM K
  · rw [projectiveDimension_ge_iff, ← projective_iff_hasProjectiveDimensionLT_one]
    exact notProj K

lemma assM : (⊥ : Ideal (PowerSeries K)) ∈ associatedPrimes (PowerSeries K) ((PowerSeries K) × (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)})) := by
  refine ⟨Ideal.isPrime_bot, ((1 : (PowerSeries K)), (0 : (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)}))), ?_⟩
  have hcol : (⊥ : Submodule (PowerSeries K) ((PowerSeries K) × (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)}))).colon {((1 : (PowerSeries K)), (0 : (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)})))} = ⊥ := by
    ext r
    rw [Submodule.mem_colon_singleton]
    simp
  rw [hcol, Ideal.radical_bot_of_isReduced]

end

end W91A

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324752.main) := by
  intro h
  have hs := h (PowerSeries (ULift ℚ)) (PowerSeries (ULift ℚ) × (PowerSeries (ULift ℚ) ⧸
    Ideal.span {(PowerSeries.X : PowerSeries (ULift ℚ))})) 1 (W91A.pd1 _) (W91A.assM _)
  obtain ⟨_, e, he⟩ := hs
  have hX : (PowerSeries.X : PowerSeries (ULift ℚ)) ∈
      ((⊥ : Submodule (PowerSeries (ULift ℚ)) _).colon {e}).radical := by
    apply Ideal.le_radical
    rw [Submodule.mem_colon_singleton, W91A.killX]
    exact Submodule.zero_mem _
  rw [← he] at hX
  exact W91A.X_ne _ hX
