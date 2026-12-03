import OMAStatements.S_mo_457481

namespace OMA.X_mo_457481

open OMA.S_mo_457481

noncomputable def bump (F : Set Plane) (p : Plane) : Plane := p + (Metric.infDist p F / 2, 0)

lemma bump_approx (F : Set Plane) :
    ApproximatesLinearOn (bump F)
      ((ContinuousLinearEquiv.refl ℝ Plane : Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane)
      Set.univ (1 / 2) := by
  apply LipschitzOnWith.approximatesLinearOn
  have h : (bump F - ⇑((ContinuousLinearEquiv.refl ℝ Plane : Plane ≃L[ℝ] Plane) :
      Plane →L[ℝ] Plane)) = fun p => ((Metric.infDist p F / 2, 0) : Plane) := by
    funext p
    simp [bump]
  rw [h]
  apply LipschitzWith.lipschitzOnWith
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Prod.dist_eq]
  simp only [dist_self, Real.dist_eq]
  have h1 := Metric.infDist_le_infDist_add_dist (x := p) (y := q) (s := F)
  have h2 := Metric.infDist_le_infDist_add_dist (x := q) (y := p) (s := F)
  rw [dist_comm q p] at h2
  have h3 : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
  rw [h3, max_le_iff]
  refine ⟨?_, by positivity⟩
  rw [abs_le]
  constructor <;> linarith

lemma hc_aux : Subsingleton Plane ∨ (1 / 2 : NNReal) <
    ‖(((ContinuousLinearEquiv.refl ℝ Plane : Plane ≃L[ℝ] Plane).symm : Plane ≃L[ℝ] Plane) :
      Plane →L[ℝ] Plane)‖₊⁻¹ := by
  right
  have e : (((ContinuousLinearEquiv.refl ℝ Plane : Plane ≃L[ℝ] Plane).symm : Plane ≃L[ℝ] Plane) :
      Plane →L[ℝ] Plane) = ContinuousLinearMap.id ℝ Plane := rfl
  rw [e, ContinuousLinearMap.nnnorm_id]
  norm_num

noncomputable def H (F : Set Plane) : Plane ≃ₜ Plane := (bump_approx F).toHomeomorph _ hc_aux

lemma H_apply (F : Set Plane) (p : Plane) : H F p = bump F p := rfl


lemma H_fst (F : Set Plane) (p : Plane) : (H F p).1 = p.1 + Metric.infDist p F / 2 := by
  rw [H_apply]
  simp [bump]

lemma H_snd (F : Set Plane) (p : Plane) : (H F p).2 = p.2 := by
  rw [H_apply]
  simp [bump]

lemma H_fix {F : Set Plane} {p : Plane} (hp : p ∈ F) : H F p = p := by
  rw [H_apply]
  simp [bump, Metric.infDist_zero_of_mem hp]

lemma Hpow_fst (F : Set Plane) : ∀ (n : ℕ) (p : Plane), p.1 ≤ ((H F ^ n) p).1
  | 0, p => by simp
  | n + 1, p => by
    rw [pow_succ, Homeomorph.mul_apply]
    have := Hpow_fst F n (H F p)
    rw [H_fst] at this
    have h0 := Metric.infDist_nonneg (x := p) (s := F)
    linarith

lemma Hpow_succ_fst (F : Set Plane) (n : ℕ) (p : Plane) :
    p.1 + Metric.infDist p F / 2 ≤ ((H F ^ (n + 1)) p).1 := by
  rw [pow_succ, Homeomorph.mul_apply]
  have := Hpow_fst F n (H F p)
  rw [H_fst] at this
  exact this

lemma Hzpow_fix {F : Set Plane} (hF : IsClosed F) (hne : F.Nonempty) {j : ℤ} (hj : j ≠ 0)
    {p : Plane} (hp : (H F ^ j) p = p) : p ∈ F := by
  by_contra hpF
  have hpos := (hF.notMem_iff_infDist_pos hne).1 hpF
  have key : ∀ n : ℕ, (H F ^ (n + 1)) p ≠ p := by
    intro n h
    have := Hpow_succ_fst F n p
    rw [h] at this
    linarith
  rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [zpow_natCast] at hp
    exact key m hp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [zpow_neg, zpow_natCast] at hp
    apply key m
    have := congrArg (H F ^ (m + 1)) hp
    rw [← Homeomorph.mul_apply, mul_inv_cancel] at this
    exact this.symm

theorem X_main : ∀ U : Subgroup OriginGroup, galoisClosure U = U →
    sInf {V : Subgroup OriginGroup | V ≤ U ∧ galoisClosure V = U} = ⊥ := by
  intro U hU
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra hg1
  rw [Subgroup.mem_sInf] at hg
  set F : Set Plane := MulAction.fixedPoints U Plane with hFdef
  have hgU : g ∈ U := hg U ⟨le_rfl, hU⟩
  have hmemF : ∀ p, p ∈ F ↔ ∀ u : U, ((u : OriginGroup) : Plane ≃ₜ Plane) p = p := by
    intro p
    rfl
  have hF : IsClosed F := by
    have : F = ⋂ u : U, {p | ((u : OriginGroup) : Plane ≃ₜ Plane) p = p} := by
      ext p
      rw [hmemF, Set.mem_iInter]
      rfl
    rw [this]
    exact isClosed_iInter fun u => isClosed_eq (Homeomorph.continuous _) continuous_id
  have h0F : (0 : Plane) ∈ F := by
    rw [hmemF]
    intro u
    exact (MulAction.mem_stabilizer_iff.1 (u : OriginGroup).2)
  have hne : F.Nonempty := ⟨0, h0F⟩
  have hUfix : ∀ k : OriginGroup, (∀ p ∈ F, (k : Plane ≃ₜ Plane) p = p) → k ∈ U := by
    intro k hk
    rw [← hU]
    exact (mem_fixingSubgroup_iff OriginGroup).2 hk
  have hS : ∀ k : OriginGroup, k ∈ U →
      (∀ p, (k : Plane ≃ₜ Plane) p = p → p ∈ F) → g ∈ Subgroup.zpowers k := by
    intro k hk hfix
    apply hg
    refine ⟨(Subgroup.zpowers_le).2 hk, ?_⟩
    rw [← hU]
    unfold galoisClosure
    congr 1
    ext p
    constructor
    · intro hp
      apply hfix
      exact hp ⟨k, Subgroup.mem_zpowers k⟩
    · intro hp m
      exact hp ⟨m, (Subgroup.zpowers_le).2 hk m.2⟩
  have hH0 : H F ∈ MulAction.stabilizer (Plane ≃ₜ Plane) (0 : Plane) :=
    MulAction.mem_stabilizer_iff.2 (H_fix h0F)
  let k : OriginGroup := ⟨H F, hH0⟩
  have hkU : k ∈ U := hUfix k (fun p hp => H_fix hp)
  have hkpow : ∀ j : ℤ, j ≠ 0 → ∀ p, ((k ^ j : OriginGroup) : Plane ≃ₜ Plane) p = p → p ∈ F := by
    intro j hj p hp
    rw [SubgroupClass.coe_zpow] at hp
    exact Hzpow_fix hF hne hj hp
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hS k hkU (fun p hp => hkpow 1 one_ne_zero p (by simpa using hp)))
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hg1 (by simpa using hn.symm)
  have h2n : (2 * n) ≠ 0 := by omega
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hS (k ^ (2 * n)) (zpow_mem hkU _)
    (fun p hp => hkpow (2 * n) h2n p hp))
  have hpow : k ^ (n - 2 * n * m) = 1 := by
    rw [zpow_sub, zpow_mul, hm, hn, mul_inv_cancel]
  have hne2 : n - 2 * n * m ≠ 0 := by
    intro h
    have : n * (1 - 2 * m) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hn0 h1
    · omega
  -- every point is fixed by k ^ (n - 2nm) = 1, so F = univ, so g = 1
  have hall : ∀ p, p ∈ F := fun p => hkpow _ hne2 p (by rw [hpow]; rfl)
  apply hg1
  have hgF : ∀ p, ((g : OriginGroup) : Plane ≃ₜ Plane) p = p := by
    intro p
    exact (hmemF p).1 (hall p) ⟨g, hgU⟩
  apply Subtype.ext
  apply Homeomorph.ext
  exact hgF

end OMA.X_mo_457481

theorem OMA.solution : type_of% @OMA.S_mo_457481.main := OMA.X_mo_457481.X_main
