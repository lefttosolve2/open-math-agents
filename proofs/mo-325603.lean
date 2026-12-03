import OMAStatements.S_mo_325603
import Mathlib

namespace OMA.P_mo_325603

open OMA.S_mo_325603 MeasureTheory Set

/-- Local correlation matrices `C(i, j) = ∫ X_i Y_j dμ` (with `|X_i|, |Y_j| ≤ 1`) are
precisely the convex hull of the finite set `signProducts ι κ` of sign outer products. -/
theorem solution : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (C : ι × κ → ℝ),
    (∃ (Ω : Type) (m : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ j, Measurable (Y j)) ∧
      (∀ i ω, |X i ω| ≤ 1) ∧ (∀ j ω, |Y j ω| ≤ 1) ∧
      ∀ i j, C (i, j) = ∫ ω, X i ω * Y j ω ∂μ) ↔
    C ∈ convexHull ℝ (signProducts ι κ) := by
  intro ι κ _ _ C
  classical
  let α := (ι → Bool) × (κ → Bool)
  let σ : α → (ι × κ → ℝ) := fun ab ij => signValue (ab.1 ij.1) * signValue (ab.2 ij.2)
  have hsign_eq : signProducts ι κ = range σ := rfl
  constructor
  · -- (⇒) Each pointwise outer product `ω ↦ (X · ω) ⊗ (Y · ω)` lies in `convexHull ℝ (signProducts ι κ)`.
    rintro ⟨Ω, m, μ, hprob, X, Y, hXm, hYm, hXb, hYb, hC⟩
    letI : MeasurableSpace Ω := m
    haveI : IsProbabilityMeasure μ := hprob
    -- Helper: for any `x : ι → ℝ` and `y : κ → ℝ` in `[-1, 1]`, their outer product lies in `convexHull`.
    have hpt_mem : ∀ (x : ι → ℝ) (y : κ → ℝ), (∀ i, |x i| ≤ 1) → (∀ j, |y j| ≤ 1) →
        (fun ij : ι × κ => x ij.1 * y ij.2) ∈ convexHull ℝ (signProducts ι κ) := by
      intro x y hxb hyb
      let p : (ι → Bool) → ℝ := fun a =>
        ∏ i : ι, (if a i then (1 + x i) / 2 else (1 - x i) / 2)
      let q : (κ → Bool) → ℝ := fun b =>
        ∏ j : κ, (if b j then (1 + y j) / 2 else (1 - y j) / 2)
      have hp_nonneg : ∀ a, 0 ≤ p a := fun a => Finset.prod_nonneg fun i _ => by
        have := abs_le.mp (hxb i)
        split_ifs <;> linarith
      have hq_nonneg : ∀ b, 0 ≤ q b := fun b => Finset.prod_nonneg fun j _ => by
        have := abs_le.mp (hyb j)
        split_ifs <;> linarith
      have hp_sum : ∑ a : ι → Bool, p a = 1 := by
        dsimp only [p]
        rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) =>
          if b then (1 + x i) / 2 else (1 - x i) / 2)]
        refine Finset.prod_eq_one fun i _ => ?_
        simp [Fintype.sum_bool]; ring
      have hq_sum : ∑ b : κ → Bool, q b = 1 := by
        dsimp only [q]
        rw [← Fintype.prod_sum (fun (j : κ) (b : Bool) =>
          if b then (1 + y j) / 2 else (1 - y j) / 2)]
        refine Finset.prod_eq_one fun j _ => ?_
        simp [Fintype.sum_bool]; ring
      have hp_mean : ∀ i₀ : ι, ∑ a : ι → Bool, p a * signValue (a i₀) = x i₀ := by
        intro i₀
        have hfun : (fun a : ι → Bool => p a * signValue (a i₀)) =
            fun a => ∏ i : ι,
              ((if a i then (1 + x i) / 2 else (1 - x i) / 2) *
                (if i = i₀ then signValue (a i) else 1)) := by
          ext a
          dsimp only [p]
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_ite_eq' Finset.univ i₀ (fun i => signValue (a i))]
          simp
        rw [hfun]
        have hps := (Fintype.prod_sum (fun i (ai : Bool) =>
          (if ai then (1 + x i) / 2 else (1 - x i) / 2) *
            (if i = i₀ then signValue ai else 1))).symm
        rw [hps]
        rw [Finset.prod_eq_single i₀]
        · simp [Fintype.sum_bool, signValue]; ring
        · intro i _ hi
          simp [hi, Fintype.sum_bool]; ring
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have hq_mean : ∀ j₀ : κ, ∑ b : κ → Bool, q b * signValue (b j₀) = y j₀ := by
        intro j₀
        have hfun : (fun b : κ → Bool => q b * signValue (b j₀)) =
            fun b => ∏ j : κ,
              ((if b j then (1 + y j) / 2 else (1 - y j) / 2) *
                (if j = j₀ then signValue (b j) else 1)) := by
          ext b
          dsimp only [q]
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_ite_eq' Finset.univ j₀ (fun j => signValue (b j))]
          simp
        rw [hfun]
        have hps := (Fintype.prod_sum (fun j (bj : Bool) =>
          (if bj then (1 + y j) / 2 else (1 - y j) / 2) *
            (if j = j₀ then signValue bj else 1))).symm
        rw [hps]
        rw [Finset.prod_eq_single j₀]
        · simp [Fintype.sum_bool, signValue]; ring
        · intro j _ hj
          simp [hj, Fintype.sum_bool]; ring
        · intro h; exact absurd (Finset.mem_univ j₀) h
      let w : α → ℝ := fun ab => p ab.1 * q ab.2
      have hw_nonneg : ∀ ab ∈ (Finset.univ : Finset α), 0 ≤ w ab := fun ab _ =>
        mul_nonneg (hp_nonneg ab.1) (hq_nonneg ab.2)
      have hw_sum : ∑ ab : α, w ab = 1 := by
        dsimp only [w]
        rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hp_sum, hq_sum, mul_one]
      have hcomb : ∑ ab : α, w ab • σ ab = fun ij : ι × κ => x ij.1 * y ij.2 := by
        ext ⟨i, j⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, σ]
        rw [Fintype.sum_prod_type]
        calc ∑ a : ι → Bool, ∑ b : κ → Bool, p a * q b * (signValue (a i) * signValue (b j))
            = ∑ a : ι → Bool, ∑ b : κ → Bool, (p a * signValue (a i)) * (q b * signValue (b j)) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          _ = (∑ a : ι → Bool, p a * signValue (a i)) * (∑ b : κ → Bool, q b * signValue (b j)) :=
                (Finset.sum_mul_sum _ _ _ _).symm
          _ = x i * y j := by rw [hp_mean i, hq_mean j]
      rw [← hcomb]
      exact (convex_convexHull ℝ (signProducts ι κ)).sum_mem hw_nonneg hw_sum
        (fun ab _ => subset_convexHull ℝ (signProducts ι κ) ⟨ab, rfl⟩)
    -- `K = convexHull ℝ (signProducts ι κ)` is compact (hence closed) and convex.
    let K : Set (ι × κ → ℝ) := convexHull ℝ (signProducts ι κ)
    have hK_closed : IsClosed K := by
      have hfin : (signProducts ι κ).Finite := Set.finite_range σ
      exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hfin).isClosed
    have hK_conv : Convex ℝ K := convex_convexHull ℝ (signProducts ι κ)
    -- Use Hahn-Banach separation if `C ∉ K`.
    by_contra hnot
    obtain ⟨L, u, hLu, huC⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hnot
    let M : Ω → (ι × κ → ℝ) := fun ω ij => X ij.1 ω * Y ij.2 ω
    have hM_int : ∀ ij : ι × κ, Integrable (fun ω => M ω ij) μ := by
      intro ij
      refine Integrable.of_bound ((hXm ij.1).mul (hYm ij.2)).aestronglyMeasurable 1 ?_
      filter_upwards with ω
      dsimp only [M]
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := hXb ij.1 ω
      have h2 := hYb ij.2 ω
      nlinarith [abs_nonneg (X ij.1 ω), abs_nonneg (Y ij.2 ω)]
    -- Express `L` in coordinates: `L v = ∑ ij, v ij * L (Pi.single ij 1)`.
    have hL_coord : ∀ v : ι × κ → ℝ, L v = ∑ ij : ι × κ, v ij * L (Pi.single ij 1) := by
      intro v
      have hv : v = ∑ ij : ι × κ, v ij • Pi.single ij (1 : ℝ) := by
        ext p; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [map_smul, smul_eq_mul]
    have hLC : L C = ∫ ω, L (M ω) ∂μ := by
      rw [hL_coord C]
      simp_rw [hL_coord (M _)]
      rw [integral_finset_sum _ (fun ij _ => (hM_int ij).mul_const _)]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [integral_mul_const, hC ij.1 ij.2]
    have hLM_int : Integrable (fun ω => L (M ω)) μ := by
      simp_rw [hL_coord (M _)]
      exact integrable_finset_sum _ fun ij _ => (hM_int ij).mul_const _
    have hLM_le : ∫ ω, L (M ω) ∂μ ≤ u := by
      calc ∫ ω, L (M ω) ∂μ
          ≤ ∫ _ω : Ω, u ∂μ := by
              refine integral_mono hLM_int (integrable_const u) fun ω => ?_
              exact le_of_lt (hLu (M ω) (hpt_mem (fun i => X i ω) (fun j => Y j ω)
                (fun i => hXb i ω) (fun j => hYb j ω)))
        _ = u := by simp
    linarith
  · -- (⇐) Represent a convex combination as an expectation over the discrete space `α`.
    intro hC
    rw [mem_convexHull_iff_exists_fintype] at hC
    obtain ⟨ι', _, w, z, hw0, hw1, hz, hwf⟩ := hC
    have hf_ex : ∀ k : ι', ∃ a : α, σ a = z k := fun k => hz k
    choose f hf using hf_ex
    have hwf' : ∑ k : ι', w k • σ (f k) = C := by
      simpa [hf] using hwf
    letI : MeasurableSpace ι' := ⊤
    let μ : Measure ι' := ∑ k : ι', ENNReal.ofReal (w k) • Measure.dirac k
    have hprob : IsProbabilityMeasure μ := by
      refine ⟨?_⟩
      dsimp only [μ]
      simp only [Measure.coe_finset_sum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
        mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hw0 k), hw1, ENNReal.ofReal_one]
    let X : ι → ι' → ℝ := fun i k => signValue ((f k).1 i)
    let Y : κ → ι' → ℝ := fun j k => signValue ((f k).2 j)
    refine ⟨ι', ⊤, μ, hprob, X, Y,
      fun _ => measurable_of_countable _,
      fun _ => measurable_of_countable _,
      fun i k => by dsimp only [X, signValue]; split_ifs <;> norm_num,
      fun j k => by dsimp only [Y, signValue]; split_ifs <;> norm_num, ?_⟩
    intro i j
    have hval := congrFun hwf'.symm (i, j)
    rw [hval]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, μ, σ, X, Y]
    rw [integral_finsetSum_measure (fun k _ => (Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw0 k), smul_eq_mul]

end OMA.P_mo_325603

theorem OMA.solution : type_of% @OMA.S_mo_325603.main :=
  OMA.P_mo_325603.solution
