import OMAStatements.S_arxiv_2006_08012

-- Problem: Wasserstein barycenters can be computed in polynomial time in fixed dimension
-- Upstream: formal-conjectures statements/arxiv-2006.08012.lean:0 (declaration OMA.S_arxiv_2006_08012.main)
-- Credit: @dogebi (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2006_08012

/-!
Lemma 2.2 of the paper: a vertex of the multimarginal transportation polytope has at
most n * k - k + 1 nonzero entries. The marginal construction is a linear map; every
marginal tensor has row sums independent of the row index, so its range lies in the
kernel of the row-sum-defect map, a subspace of dimension n * k - k + 1. If the support
of a vertex were larger, a nonzero tensor supported on it with zero marginals would
yield two distinct polytope points whose midpoint is the vertex, contradicting
extremality.
-/

/-- The marginal construction, as a linear map. -/
noncomputable def margMap (n k : ℕ) : ((Fin k → Fin n) → ℝ) →ₗ[ℝ] (Fin k → Fin n → ℝ) where
  toFun P i l := ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin n => j i = l), P j
  map_add' P Q := by
    funext i l
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c P := by
    funext i l
    simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]

lemma margMap_marginal (n k : ℕ) (P : (Fin k → Fin n) → ℝ) (i : Fin k) (l : Fin n) :
    margMap n k P i l = marginal P i l := rfl

lemma sum_marginal (n k : ℕ) (P : (Fin k → Fin n) → ℝ) (i : Fin k) :
    (∑ l, marginal P i l) = ∑ j, P j := by
  show (∑ l, ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin n => j i = l), P j) = ∑ j, P j
  exact Finset.sum_fiberwise Finset.univ (fun j : Fin k → Fin n => j i) P

/-- Row-sum defect: how the row sums of a tensor deviate from the row sum at index 0. -/
noncomputable def diffMap (n k : ℕ) (hk : 1 ≤ k) :
    (Fin k → Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun ν i := (∑ l, ν i l) - (∑ l, ν (⟨0, hk⟩ : Fin k) l)
  map_add' ν ρ := by
    funext i
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c ν := by
    funext i
    simp only [Pi.smul_apply, Finset.smul_sum, smul_sub, RingHom.id_apply]

lemma diffMap_apply (n k : ℕ) (hk : 1 ≤ k) (ν : Fin k → Fin n → ℝ) (i : Fin k) :
    diffMap n k hk ν i = (∑ l, ν i l) - (∑ l, ν (⟨0, hk⟩ : Fin k) l) := rfl

lemma diffMap_margMap (n k : ℕ) (hk : 1 ≤ k) (Q : (Fin k → Fin n) → ℝ) :
    diffMap n k hk (margMap n k Q) = 0 := by
  funext i
  show (∑ l, marginal Q i l) - (∑ l, marginal Q (⟨0, hk⟩ : Fin k) l) = 0
  rw [sum_marginal, sum_marginal]
  ring

lemma finrank_tensor (n k : ℕ) : Module.finrank ℝ (Fin k → Fin n → ℝ) = n * k := by
  simp [Module.finrank_pi_fintype, Fintype.card_fin, mul_comm]

/-- Extension by zero: functions on a finset of index tuples, as tensors. -/
def inclMap {n k : ℕ} (S : Finset (Fin k → Fin n)) :
    (↥S → ℝ) →ₗ[ℝ] ((Fin k → Fin n) → ℝ) where
  toFun c j := if h : j ∈ S then c ⟨j, h⟩ else 0
  map_add' c d := by
    funext j
    by_cases h : j ∈ S
    · simp only [Pi.add_apply, dif_pos h]
    · simp only [Pi.add_apply, dif_neg h, add_zero]
  map_smul' t c := by
    funext j
    by_cases h : j ∈ S
    · simp only [Pi.smul_apply, dif_pos h, RingHom.id_apply]
    · simp only [Pi.smul_apply, dif_neg h, smul_zero]

lemma inclMap_apply_mem {n k : ℕ} (S : Finset (Fin k → Fin n)) (c : ↥S → ℝ)
    {j : Fin k → Fin n} (hj : j ∈ S) : inclMap S c j = c ⟨j, hj⟩ := dif_pos hj

lemma inclMap_apply_not_mem {n k : ℕ} (S : Finset (Fin k → Fin n)) (c : ↥S → ℝ)
    {j : Fin k → Fin n} (hj : j ∉ S) : inclMap S c j = 0 := dif_neg hj

lemma inclMap_injective {n k : ℕ} (S : Finset (Fin k → Fin n)) :
    Function.Injective (inclMap S) := by
  intro c d h
  funext j
  have h1 : (inclMap S c) (j : Fin k → Fin n) = (inclMap S d) (j : Fin k → Fin n) :=
    congrFun h (j : Fin k → Fin n)
  rw [inclMap_apply_mem S c j.2, inclMap_apply_mem S d j.2] at h1
  simpa using h1

/-- A positive step size keeping both perturbations nonnegative. -/
lemma exists_eps {ι : Type*} [Fintype ι] (P d : ι → ℝ) (hd : d ≠ 0)
    (hP : ∀ j, 0 ≤ P j) (hs : ∀ j, d j ≠ 0 → 0 < P j) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ j, 0 ≤ P j + ε * d j) ∧ (∀ j, 0 ≤ P j - ε * d j) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j, d j ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hd (funext hc)
  have hTne : (Finset.univ.filter (fun j : ι => d j ≠ 0)).Nonempty :=
    ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₀⟩⟩
  have hεpos : 0 <
      (Finset.univ.filter (fun j : ι => d j ≠ 0)).inf' hTne (fun j => P j / |d j|) :=
    (Finset.lt_inf'_iff hTne).2 fun j hj =>
      div_pos (hs j (Finset.mem_filter.1 hj).2) (abs_pos.2 (Finset.mem_filter.1 hj).2)
  have hεle : ∀ j ∈ Finset.univ.filter (fun j : ι => d j ≠ 0),
      (Finset.univ.filter (fun j : ι => d j ≠ 0)).inf' hTne (fun j => P j / |d j|)
        ≤ P j / |d j| :=
    fun j hj => Finset.inf'_le (fun j => P j / |d j|) hj
  have key : ∀ j : ι,
      abs ((Finset.univ.filter (fun j : ι => d j ≠ 0)).inf' hTne
          (fun j => P j / |d j|) * d j) ≤ P j := by
    intro j
    by_cases hdj : d j = 0
    · simp only [hdj, mul_zero, abs_zero]
      exact hP j
    · have hj : j ∈ Finset.univ.filter (fun j : ι => d j ≠ 0) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ j, hdj⟩
      have hab : |d j| ≠ 0 := (abs_pos.2 hdj).ne'
      rw [abs_mul, abs_of_pos hεpos]
      calc (Finset.univ.filter (fun j : ι => d j ≠ 0)).inf' hTne (fun j => P j / |d j|)
              * |d j| ≤ (P j / |d j|) * |d j| :=
            mul_le_mul_of_nonneg_right (hεle j hj) (abs_nonneg (d j))
        _ = P j := div_mul_cancel₀ (P j) hab
  refine ⟨(Finset.univ.filter (fun j : ι => d j ≠ 0)).inf' hTne (fun j => P j / |d j|),
    hεpos, ?_, ?_⟩
  · intro j
    obtain ⟨hl, hr⟩ := abs_le.1 (key j)
    linarith
  · intro j
    obtain ⟨hl, hr⟩ := abs_le.1 (key j)
    linarith

lemma extreme_of_kernel {n k : ℕ} {μ : Fin k → Fin n → ℝ} {P : (Fin k → Fin n) → ℝ}
    (hP : ∀ j, 0 ≤ P j) (hm : ∀ i l, marginal P i l = μ i l)
    (hext : P ∈ (transportPolytope μ).extremePoints ℝ)
    (d : (Fin k → Fin n) → ℝ) (hdm : margMap n k d = 0)
    (hs : ∀ j, d j ≠ 0 → P j ≠ 0) : d = 0 := by
  by_contra hne
  have hmargd : ∀ i l, marginal d i l = 0 := by
    intro i l
    have h := congrFun (congrFun hdm i) l
    simpa only [margMap_marginal, Pi.zero_apply] using h
  obtain ⟨ε, hεpos, hplus, hminus⟩ :=
    exists_eps P d hne hP (fun j hdj => lt_of_le_of_ne (hP j) ((hs j hdj).symm))
  have mem1 : P + ε • d ∈ transportPolytope μ := by
    have hnonneg : ∀ j, 0 ≤ (P + ε • d) j := hplus
    have hmarg : ∀ i l, marginal (P + ε • d) i l = μ i l := by
      intro i l
      have e1 : margMap n k (P + ε • d) = margMap n k P + margMap n k (ε • d) :=
        (margMap n k).map_add P (ε • d)
      have e2 : margMap n k (ε • d) = ε • margMap n k d := (margMap n k).map_smul ε d
      have hstep : margMap n k (P + ε • d) i l = μ i l := by
        rw [e1, e2]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, margMap_marginal]
        rw [hm i l, hmargd i l]
        ring
      rwa [margMap_marginal] at hstep
    exact ⟨hnonneg, hmarg⟩
  have mem2 : P - ε • d ∈ transportPolytope μ := by
    have hnonneg : ∀ j, 0 ≤ (P - ε • d) j := hminus
    have hmarg : ∀ i l, marginal (P - ε • d) i l = μ i l := by
      intro i l
      have e1 : margMap n k (P - ε • d) = margMap n k P - margMap n k (ε • d) :=
        (margMap n k).map_sub P (ε • d)
      have e2 : margMap n k (ε • d) = ε • margMap n k d := (margMap n k).map_smul ε d
      have hstep : margMap n k (P - ε • d) i l = μ i l := by
        rw [e1, e2]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, margMap_marginal]
        rw [hm i l, hmargd i l]
        ring
      rwa [margMap_marginal] at hstep
    exact ⟨hnonneg, hmarg⟩
  have hseg : P ∈ openSegment ℝ (P + ε • d) (P - ε • d) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext j
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hcontra :=
    (mem_extremePoints_iff_left.1 hext).2 (P + ε • d) mem1 (P - ε • d) mem2 hseg
  have hd0 : ε • d = 0 := by
    have h4 : ε • d = P - P := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact hcontra
    rw [h4, sub_self]
  rcases smul_eq_zero.1 hd0 with h | h
  · exact absurd h hεpos.ne'
  · exact hne h

lemma range_diffMap (n k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    LinearMap.range (diffMap n k hk) =
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) (⟨0, hk⟩ : Fin k)) := by
  rw [Submodule.ext_iff]
  intro t
  constructor
  · rintro ⟨ν, rfl⟩
    rw [LinearMap.mem_ker]
    show diffMap n k hk ν (⟨0, hk⟩ : Fin k) = 0
    rw [diffMap_apply]
    ring
  · intro ht
    rw [LinearMap.mem_ker] at ht
    have ht' : t (⟨0, hk⟩ : Fin k) = 0 := ht
    refine LinearMap.mem_range.2 ⟨fun i l => if l = (⟨0, hn⟩ : Fin n) then t i else 0, ?_⟩
    funext i
    simp only [diffMap_apply]
    have hsum : ∀ (i : Fin k),
        (∑ l, (if l = (⟨0, hn⟩ : Fin n) then t i else 0)) = t i := by
      intro i
      refine (Finset.sum_eq_single_of_mem (⟨0, hn⟩ : Fin n) (Finset.mem_univ _) ?_).trans
        (if_pos rfl)
      intro l _ hl
      exact if_neg hl
    rw [hsum i, hsum (⟨0, hk⟩ : Fin k), ht']
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08012.main := by
  intro n k μ P hext
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    have h1 : (Finset.univ.filter (fun j : Fin 0 → Fin n => P j ≠ 0)).card ≤ 1 := by
      calc (Finset.univ.filter (fun j : Fin 0 → Fin n => P j ≠ 0)).card
          ≤ Finset.univ.card := Finset.card_filter_le _ _
        _ = 1 := by simp
    simpa using h1
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    haveI : IsEmpty (Fin k → Fin 0) := ⟨fun j => Fin.elim0 (j (⟨0, hk⟩ : Fin k))⟩
    have h2 : (Finset.univ.filter (fun j : Fin k → Fin 0 => P j ≠ 0)).card ≤ 1 := by
      have huniv : (Finset.univ : Finset (Fin k → Fin 0)).card = 0 := by
        rw [Finset.card_univ, Fintype.card_of_isEmpty]
      calc (Finset.univ.filter (fun j : Fin k → Fin 0 => P j ≠ 0)).card
          ≤ Finset.univ.card := Finset.card_filter_le _ _
        _ = 0 := huniv
        _ ≤ 1 := by omega
    simpa using h2
  have hmem : P ∈ transportPolytope μ := (mem_extremePoints_iff_left.1 hext).1
  have hP : ∀ j, 0 ≤ P j := hmem.1
  have hm : ∀ i l, marginal P i l = μ i l := hmem.2
  set S : Finset (Fin k → Fin n) :=
    Finset.univ.filter (fun j : Fin k → Fin n => P j ≠ 0) with hSdef
  have hΦker : LinearMap.ker ((margMap n k).comp (inclMap S)) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun c hc => ?_
    have h2 : margMap n k (inclMap S c) = 0 := hc
    have h4 : inclMap S c = 0 := by
      refine extreme_of_kernel hP hm hext _ h2 ?_
      intro j hj
      by_contra hPj
      refine hj (inclMap_apply_not_mem S c ?_)
      intro hmemj
      rw [hSdef] at hmemj
      exact (Finset.mem_filter.1 hmemj).2 hPj
    exact inclMap_injective S (by rw [h4, (inclMap S).map_zero])
  have hcard : Module.finrank ℝ (↥S → ℝ) = S.card := by
    rw [Module.finrank_pi ℝ, Fintype.card_coe]
  have hrnΦ := LinearMap.finrank_range_add_finrank_ker ((margMap n k).comp (inclMap S))
  rw [hΦker, finrank_bot, hcard] at hrnΦ
  have hr2' : LinearMap.range ((margMap n k).comp (inclMap S))
      ≤ LinearMap.ker (diffMap n k hk) := by
    rintro x ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    exact diffMap_margMap n k hk (inclMap S c)
  have hB' : Module.finrank ℝ ↥(LinearMap.range ((margMap n k).comp (inclMap S)))
      ≤ Module.finrank ℝ ↥(LinearMap.ker (diffMap n k hk)) := Submodule.finrank_mono hr2'
  have hnk : k ≤ n * k := by
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * n := Nat.mul_le_mul_left k hn
      _ = n * k := Nat.mul_comm k n
  have hdimker : Module.finrank ℝ ↥(LinearMap.ker (diffMap n k hk)) = n * k - k + 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (diffMap n k hk)
    rw [finrank_tensor, range_diffMap n k hk hn] at hrn
    have hrn2 := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) (⟨0, hk⟩ : Fin k))
    have hrtop : LinearMap.range
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) (⟨0, hk⟩ : Fin k)) = ⊤ :=
      LinearMap.range_eq_top.2 (fun b => ⟨fun _ => b, rfl⟩)
    rw [hrtop, finrank_top, Module.finrank_self, Module.finrank_pi ℝ,
      Fintype.card_fin] at hrn2
    omega
  have hfin : S.card ≤ n * k - k + 1 := by omega
  exact hfin
