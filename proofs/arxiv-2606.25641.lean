import OMAStatements.S_arxiv_2606_25641
import Mathlib

open OMA.S_arxiv_2606_25641

universe u

theorem OMA.part1 {R : Type u} [CommRing R] (n : ℕ) (v : Fin n → R) (hv : Primitive v) :
    ProjectiveLine (Submodule.span R {v}) := by
  obtain ⟨i, hi⟩ := hv
  obtain ⟨c, hc⟩ := hi
  have hinj : Function.Injective (LinearMap.toSpanSingleton R (Fin n → R) v) := by
    intro r s hrs
    have h1 := congrFun hrs i
    simp only [LinearMap.toSpanSingleton_apply, Pi.smul_apply, smul_eq_mul, ← hc] at h1
    exact (Units.mul_left_inj c).mp h1
  refine ⟨⟨(LinearEquiv.ofInjective _ hinj).trans
    (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton v))⟩,
    LinearMap.ker (LinearMap.proj i : (Fin n → R) →ₗ[R] R), ?_⟩
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hx2
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have h1 : r * v i = 0 := by simpa using hx2
    rw [← hc] at h1
    have h2 : r = 0 := (Units.mul_left_eq_zero c).mp h1
    rw [h2, zero_smul]
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    intro z
    refine ⟨(z i * ↑c⁻¹) • v, z - (z i * ↑c⁻¹) • v,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v), ?_, by abel⟩
    simp only [LinearMap.mem_ker, LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, ← hc]
    rw [mul_assoc, Units.inv_mul, mul_one, sub_self]

theorem OMA.part2 {R : Type u} [CommRing R] [IsLocalRing R] (n : ℕ)
    (P : Submodule R (Fin n → R)) (hP : ProjectiveLine P) :
    ∃ v, Primitive v ∧ Submodule.span R {v} = P := by
  obtain ⟨⟨e⟩, Q, hQ⟩ := hP
  refine ⟨(e 1 : Fin n → R), ?_, ?_⟩
  · by_contra hnp
    have hnu : ∀ i, (e 1 : Fin n → R) i ∈ IsLocalRing.maximalIdeal R := by
      intro i
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hunit
      exact hnp ⟨i, hunit⟩
    obtain ⟨φ, hφ⟩ : ∃ φ : (Fin n → R) →ₗ[R] R,
        φ = e.symm.toLinearMap ∘ₗ Submodule.projectionOnto P Q hQ := ⟨_, rfl⟩
    have h1 : φ (e 1 : Fin n → R) = 1 := by
      rw [hφ]
      show e.symm (Submodule.projectionOnto P Q hQ ((e 1 : P) : Fin n → R)) = 1
      rw [Submodule.projectionOnto_apply_left, LinearEquiv.symm_apply_apply]
    have h2 : φ (e 1 : Fin n → R) ∈ IsLocalRing.maximalIdeal R := by
      rw [LinearMap.pi_apply_eq_sum_univ φ]
      apply Ideal.sum_mem
      intro i _
      rw [smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (hnu i)
    rw [h1] at h2
    exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal 1).mp h2)) isUnit_one
  · apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact (e 1).2
    · intro x hx
      rw [Submodule.mem_span_singleton]
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      have h3 : e (e.symm ⟨x, hx⟩ • (1 : R)) = e.symm ⟨x, hx⟩ • e 1 := map_smul e _ _
      rw [smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply] at h3
      have h4 := congrArg Subtype.val h3
      simpa using h4.symm

theorem OMA.part3 {R : Type u} [CommRing R] (n : ℕ) (v w : Fin n → R) (hv : Primitive v) :
    (Submodule.span R {v} = Submodule.span R {w} ↔ ∃! u : Rˣ, (u : R) • v = w) := by
  obtain ⟨i, hi⟩ := hv
  obtain ⟨c, hc⟩ := hi
  constructor
  · intro h
    have hw : w ∈ Submodule.span R {v} := by
      rw [h]
      exact Submodule.mem_span_singleton_self w
    have hv' : v ∈ Submodule.span R {w} := by
      rw [← h]
      exact Submodule.mem_span_singleton_self v
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hv'
    have h5 := congrFun ha i
    have h2 := congrFun hb i
    simp only [Pi.smul_apply, smul_eq_mul] at h5 h2
    have h1 : a * b = 1 := by
      rw [← h5, ← hc] at h2
      have h3 : (a * b) * (c : R) = 1 * (c : R) := by
        rw [one_mul]
        linear_combination h2
      exact (Units.mul_left_inj c).mp h3
    have hua : IsUnit a := IsUnit.of_mul_eq_one b h1
    obtain ⟨u, hu⟩ := hua
    refine ⟨u, ?_, ?_⟩
    · show (u : R) • v = w
      rw [hu]
      exact ha
    · intro u' hu'
      have h4 := congrFun hu' i
      simp only [Pi.smul_apply, smul_eq_mul] at h4
      apply Units.ext
      rw [hu]
      rw [← h5, ← hc] at h4
      exact (Units.mul_left_inj c).mp h4
  · rintro ⟨u, hu, -⟩
    have hu2 : (u : R) • v = w := hu
    rw [← hu2]
    exact (Submodule.span_singleton_smul_eq u.isUnit v).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_25641.main := by
  intro R _ _ n
  exact ⟨fun v hv => OMA.part1 n v hv, fun P hP => OMA.part2 n P hP,
    fun v w hv _ => OMA.part3 n v w hv⟩
