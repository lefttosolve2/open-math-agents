import OMAStatements.S_mo_461291
open MeasureTheory Set
open scoped ContDiff
namespace OMA.Integral461291
def I : Set ℝ := Icc 0 1
noncomputable def K (x y : ℝ) : ℝ := (1-x)/4 + x*(1-y)
lemma K_range (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) : K x y ∈ I := by
  rcases hx with ⟨hx0,hx1⟩
  rcases hy with ⟨hy0,hy1⟩
  constructor
  · dsimp [K]
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hy1)]
  · dsimp [K]
    nlinarith [mul_nonneg hx0 hy0]
lemma K_eval (z : ℝ) : z+(1-(1/2:ℝ))*K (1/2) (z/(1/2)) = z/2+5/16 := by
  unfold K
  ring
lemma obstruction : ¬ (∀ (L : ℝ → ℝ → ℝ) (l : ℝ),
    l ∈ I →
    (∀ x ∈ I, ∀ y ∈ I, L x y ∈ I) →
    ContinuousOn (fun p : ℝ × ℝ => L p.1 p.2) (I ×ˢ I) →
    (∀ y ∈ I, ContDiffOn ℝ ∞ (fun x => L x y) I) →
    (∀ x ∈ I, ∃ E : Finset ℝ, ContDiffOn ℝ ∞ (L x) (I \ (E : Set ℝ))) →
    (∀ x ∈ I, ∃ y ∈ I, L x y = l) →
    (∀ y ∈ I, L 0 y = l) →
    ∃ (n : ℕ) (g : Fin n → ℝ → ℝ) (γ : Fin n → ℝ),
      (∀ i, IntegrableOn (g i) I) ∧
      (∀ i t, t ∈ I → g i t ∈ I) ∧
      (∀ i, 0 ≤ γ i) ∧ (∑ i, γ i) = 1 ∧
      ∀ x ∈ I, l = ∑ i, γ i * ((∫ t in 0..x, g i t) +
        (1 - x) * L x ((∫ t in 0..x, g i t) / x))) := by
  intro h
  have hl : (1/4:ℝ) ∈ I := by norm_num [I]
  have hcont : ContinuousOn (fun p : ℝ×ℝ => K p.1 p.2) (I ×ˢ I) :=
    (by unfold K; fun_prop : Continuous (fun p : ℝ×ℝ => K p.1 p.2)).continuousOn
  have hsx : ∀ y ∈ I, ContDiffOn ℝ ∞ (fun x => K x y) I := by
    intro y hy
    exact (by unfold K; fun_prop : ContDiff ℝ ∞ (fun x => K x y)).contDiffOn
  have hsy : ∀ x ∈ I, ∃ E : Finset ℝ, ContDiffOn ℝ ∞ (K x) (I \ (E : Set ℝ)) := by
    intro x hx
    refine ⟨∅, ?_⟩
    exact (by unfold K; fun_prop : ContDiff ℝ ∞ (K x)).contDiffOn
  have hlevel : ∀ x ∈ I, ∃ y ∈ I, K x y = (1/4:ℝ) := by
    intro x hx
    refine ⟨3/4, by norm_num [I], ?_⟩
    unfold K
    ring
  have hzero : ∀ y ∈ I, K 0 y = (1/4:ℝ) := by intro y hy; simp [K]
  obtain ⟨n,g,γ,hgi,hgr,hγ,hγsum,heq⟩ :=
    h K (1/4) hl (fun x hx y hy => K_range x y hx hy) hcont hsx hsy hlevel hzero
  let G : Fin n → ℝ := fun i => ∫ t in (0:ℝ)..(1/2:ℝ), g i t
  have hG : ∀ i, 0 ≤ G i := by
    intro i
    apply intervalIntegral.integral_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
    intro t ht
    exact (hgr i t ⟨ht.1, by linarith [ht.2]⟩).1
  have he := heq (1/2) (by norm_num [I])
  change (1/4:ℝ) = ∑ i, γ i * (G i+(1-(1/2:ℝ))*K (1/2) (G i/(1/2))) at he
  simp_rw [K_eval] at he
  have hbound : (5/16:ℝ) ≤ ∑ i, γ i*(G i/2+5/16) := by
    calc
      (5/16:ℝ) = ∑ i, γ i*(5/16) := by rw [← Finset.sum_mul, hγsum, one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (by linarith [hG i]) (hγ i)
  linarith
end OMA.Integral461291

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461291.main) := by
  exact OMA.Integral461291.obstruction
