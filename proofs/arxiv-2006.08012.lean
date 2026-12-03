import OMAStatements.S_arxiv_2006_08012

open OMA.S_arxiv_2006_08012

namespace A2006

theorem marginal_add_smul {n k : ℕ} (P w : (Fin k → Fin n) → ℝ) (c : ℝ) (i : Fin k) (l : Fin n) :
    marginal (P + c • w) i l = marginal P i l + c * marginal w i l := by
  unfold marginal
  simp [Finset.sum_add_distrib, Finset.mul_sum]

theorem main_proof (n k : ℕ) (μ : Fin k → Fin n → ℝ) (P : (Fin k → Fin n) → ℝ)
    (hP : P ∈ (transportPolytope μ).extremePoints ℝ) :
    (Finset.univ.filter (fun j : Fin k → Fin n => P j ≠ 0)).card ≤ n * k - k + 1 := by
  classical
  rcases n with _ | m
  · calc (Finset.univ.filter (fun j : Fin k → Fin 0 => P j ≠ 0)).card
        ≤ Fintype.card (Fin k → Fin 0) := Finset.card_le_univ _
      _ ≤ 1 := by
        rcases k with _ | k
        · simp
        · simp
      _ ≤ 0 * k - k + 1 := by omega
  have hrhs : (m + 1) * k - k + 1 = k * m + 1 := by
    rw [add_mul, one_mul, Nat.add_sub_cancel, Nat.mul_comm]
  rw [hrhs]
  by_contra hlt
  push Not at hlt
  have hcard : Fintype.card {j : Fin k → Fin (m+1) // P j ≠ 0} =
      (Finset.univ.filter (fun j : Fin k → Fin (m+1) => P j ≠ 0)).card :=
    Fintype.card_subtype _
  let φ : {j : Fin k → Fin (m+1) // P j ≠ 0} → (Fin k × Fin m → ℝ) × ℝ := fun x =>
    (fun il => if x.1 il.1 = il.2.castSucc then 1 else 0, 1)
  have hnli : ¬ LinearIndependent ℝ φ := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    have h2 : Module.finrank ℝ ((Fin k × Fin m → ℝ) × ℝ) = k * m + 1 := by
      simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
    omega
  obtain ⟨g, hg, x0, hx0⟩ := Fintype.not_linearIndependent_iff.mp hnli
  have hg1 : ∀ i l, ∑ x : {j : Fin k → Fin (m+1) // P j ≠ 0},
      g x * (if x.1 i = Fin.castSucc l then 1 else 0) = 0 := by
    intro i l
    have := congrFun (congrArg Prod.fst hg) (i, l)
    simpa [φ, Prod.fst_sum, Finset.sum_apply] using this
  have hg2 : ∑ x : {j : Fin k → Fin (m+1) // P j ≠ 0}, g x = 0 := by
    have := congrArg Prod.snd hg
    simpa [φ, Prod.snd_sum] using this
  let w : (Fin k → Fin (m+1)) → ℝ := fun j => if h : P j ≠ 0 then g ⟨j, h⟩ else 0
  have hsum : ∀ c : (Fin k → Fin (m+1)) → ℝ, ∑ j, c j * w j =
      ∑ x : {j : Fin k → Fin (m+1) // P j ≠ 0}, c x.1 * g x := by
    intro c
    have h1 : ∑ j, c j * w j = ∑ j ∈ Finset.univ.filter (fun j => P j ≠ 0), c j * w j := by
      symm
      apply Finset.sum_filter_of_ne
      intro j _ hj hP0
      apply hj
      simp [w, hP0]
    rw [h1, Finset.sum_subtype (p := fun j => P j ≠ 0) _ (fun j => by simp)]
    apply Finset.sum_congr rfl
    intro x _
    show c x.1 * (if h : P x.1 ≠ 0 then g ⟨x.1, h⟩ else 0) = c x.1 * g x
    rw [dif_pos x.2]
  have hmarg : ∀ i l, marginal w i l =
      ∑ x : {j : Fin k → Fin (m+1) // P j ≠ 0}, (if x.1 i = l then 1 else 0) * g x := by
    intro i l
    calc marginal w i l = ∑ j, (if j i = l then (1:ℝ) else 0) * w j := by
          unfold marginal
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j _
          split_ifs <;> simp
      _ = _ := hsum (fun j => if j i = l then 1 else 0)
  have hcs : ∀ i, ∀ l' : Fin m, marginal w i l'.castSucc = 0 := by
    intro i l'
    rw [hmarg]
    calc _ = ∑ x : {j : Fin k → Fin (m+1) // P j ≠ 0},
          g x * (if x.1 i = Fin.castSucc l' then 1 else 0) :=
          Finset.sum_congr rfl (fun x _ => mul_comm _ _)
      _ = 0 := hg1 i l'
  have hw0 : ∀ i l, marginal w i l = 0 := by
    intro i l
    by_cases hl : l = Fin.last m
    · have htot : ∑ l, marginal w i l = ∑ j, w j := by
        unfold marginal
        exact Finset.sum_fiberwise Finset.univ (fun j => j i) w
      have htot0 : ∑ j, w j = 0 := by
        have := hsum (fun _ => 1)
        simp only [one_mul] at this
        rw [this, hg2]
      rw [Fin.sum_univ_castSucc, htot0] at htot
      simp only [hcs, Finset.sum_const_zero, zero_add] at htot
      rw [hl]
      exact htot
    · obtain ⟨l', rfl⟩ := Fin.exists_castSucc_eq.mpr hl
      exact hcs i l'
  obtain ⟨hPnn, hPmarg⟩ := hP.1
  have hw_supp : ∀ j, P j = 0 → w j = 0 := by
    intro j hj
    simp [w, hj]
  have hwx0 : w x0.1 ≠ 0 := by
    show (if h : P x0.1 ≠ 0 then g ⟨x0.1, h⟩ else 0) ≠ 0
    rw [dif_pos x0.2]
    exact hx0
  have hsne : (Finset.univ.filter (fun j : Fin k → Fin (m+1) => P j ≠ 0)).Nonempty :=
    ⟨x0.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x0.2⟩⟩
  obtain ⟨j0, hj0s, hj0min⟩ := (Finset.univ.filter (fun j : Fin k → Fin (m+1) => P j ≠ 0)).exists_min_image
    (fun j => P j / (|w j| + 1)) hsne
  have hPpos : ∀ j, P j ≠ 0 → 0 < P j := fun j hne => lt_of_le_of_ne (hPnn j) (Ne.symm hne)
  have hεpos : 0 < P j0 / (|w j0| + 1) :=
    div_pos (hPpos j0 (Finset.mem_filter.mp hj0s).2) (by positivity)
  have hbound : ∀ j, P j0 / (|w j0| + 1) * |w j| ≤ P j := by
    intro j
    by_cases hj : P j = 0
    · rw [hw_supp j hj, hj]
      simp
    · have h1 := hj0min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      have h2 : P j0 / (|w j0| + 1) * (|w j| + 1) ≤ P j := by
        rw [le_div_iff₀ (by positivity)] at h1
        exact h1
      nlinarith [abs_nonneg (w j)]
  set ε := P j0 / (|w j0| + 1) with hε
  have hmem : ∀ c : ℝ, |c| ≤ ε → P + c • w ∈ transportPolytope μ := by
    intro c hc
    show (∀ j, 0 ≤ (P + c • w) j) ∧ ∀ i l, marginal (P + c • w) i l = μ i l
    refine ⟨fun j => ?_, fun i l => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := hbound j
      have h2 : |c * w j| ≤ ε * |w j| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      have := neg_abs_le (c * w j)
      linarith
    · rw [marginal_add_smul, hw0, mul_zero, add_zero, hPmarg]
  have hA := hmem ε (by rw [abs_of_pos hεpos])
  have hB := hmem (-ε) (by rw [abs_neg, abs_of_pos hεpos])
  have hseg : P ∈ openSegment ℝ (P + ε • w) (P + (-ε) • w) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hEq : P + ε • w = P := hP.2 hA hB hseg
  have h3 : ε • w = 0 := by
    have := congrArg (fun f => f - P) hEq
    simpa using this
  have h4 : ε * w x0.1 = 0 := by
    have := congrFun h3 x0.1
    simpa using this
  rcases mul_eq_zero.mp h4 with h | h
  · exact hεpos.ne' h
  · exact hwx0 h

end A2006

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08012.main := by
  intro n k μ P hP
  exact A2006.main_proof n k μ P hP
