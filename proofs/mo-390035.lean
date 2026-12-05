import OMAStatements.S_mo_390035
import Mathlib

open MeasureTheory Measure Topology in
theorem OMA.solution : type_of% @OMA.S_mo_390035.main := by
  intro H K G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ν η _ _ _ _ i j e φ he hφm hφ
  have hem : Measurable e := e.continuous.measurable
  have key : ∀ (h0 : H) (k0 : K), (fun g => e (h0, k0) * g) ∘ e =
      e ∘ Prod.map (fun h => h0 * φ k0 h) (fun k => k0 * k) := by
    intro h0 k0; funext ⟨h, k⟩
    simp only [Function.comp_apply, Prod.map_apply, he, map_mul]
    rw [mul_assoc, ← mul_assoc (j k0), hφ, mul_assoc, mul_assoc]
  have hm1 : ∀ (h0 : H) (k0 : K), Measurable (fun h => h0 * φ k0 h) :=
    fun h0 k0 => (continuous_const_mul h0).measurable.comp (hφm k0)
  have hm2 : ∀ k0 : K, Measurable (fun k => k0 * k) := fun k0 => (continuous_const_mul k0).measurable
  have hmap : ∀ (h0 : H) (k0 : K), map (fun g => e (h0, k0) * g) (map e (ν.prod η)) =
      map e ((map (fun h => h0 * φ k0 h) ν).prod (map (fun k => k0 * k) η)) := by
    intro h0 k0
    rw [map_map (continuous_const_mul _).measurable hem, key,
      map_prod_map ν η (hm1 h0 k0) (hm2 k0), map_map hem ((hm1 h0 k0).prodMap (hm2 k0))]
  have hηk : ∀ k0 : K, map (fun k => k0 * k) η = η := fun k0 => map_mul_left_eq_self η k0
  constructor
  · intro hH k
    refine ⟨hφm k, ?_⟩
    have h1 := hmap 1 k
    rw [map_mul_left_eq_self, hηk] at h1
    simp only [one_mul] at h1
    have inj : ν.prod η = (map (φ k) ν).prod η := by
      have := congrArg (map e.symm) h1
      rwa [map_map e.symm.continuous.measurable hem, map_map e.symm.continuous.measurable hem,
        e.symm_comp_self, map_id, map_id] at this
    obtain ⟨C, hC, hCn⟩ := exists_compact_mem_nhds (1 : K)
    have hC0 : η C ≠ 0 := (measure_pos_of_mem_nhds η hCn).ne'
    have hCt : η C ≠ ⊤ := hC.measure_lt_top.ne
    ext A hA
    have := congrArg (fun μ : Measure (H × K) => μ (A ×ˢ C)) inj
    simp only [prod_prod] at this
    exact ((ENNReal.mul_left_inj hC0 hCt).mp this).symm
  · intro hpres
    have hν : ∀ (h0 : H) (k0 : K), map (fun h => h0 * φ k0 h) ν = ν := by
      intro h0 k0
      have : (fun h => h0 * φ k0 h) = (fun h => h0 * h) ∘ φ k0 := rfl
      rw [this, ← map_map (continuous_const_mul h0).measurable (hφm k0), (hpres k0).map_eq,
        map_mul_left_eq_self]
    have hinv : IsMulLeftInvariant (map e (ν.prod η)) := by
      refine ⟨fun g => ?_⟩
      obtain ⟨⟨h0, k0⟩, rfl⟩ := e.surjective g
      rw [hmap, hν, hηk]
    have hfin : IsFiniteMeasureOnCompacts (map e (ν.prod η)) :=
      IsFiniteMeasureOnCompacts.map (ν.prod η) e
    have hpos : IsOpenPosMeasure (map e (ν.prod η)) :=
      e.continuous.isOpenPosMeasure_map e.surjective
    exact ⟨⟩
