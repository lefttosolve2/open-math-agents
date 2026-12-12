import OMAStatements.S_mo_184814

-- Reduction mo-184814.R1 of A possible generalization of the Borsuk Ulam theorem via action of symmetric groups
-- Credit: @para1lel
-- Source: https://mathoverflow.net/questions/184814 (Ali Taghavi)
-- Both remaining obstructions follow classically from Dold's theorem on free actions.
-- See Passer, Theorem 2.1(1), https://arxiv.org/html/1510.04100v4#S2.

namespace OMA.R_mo_184814_R1

open Metric Set

/-- The two-dimensional free-involution obstruction, with target a circle. -/
def H1 : Prop :=
  let S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  ∀ τ : S ≃ₜ S, Function.Involutive τ → (∀ x, τ x ≠ x) →
    ¬ ∃ u : S → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Continuous u ∧
      ∀ x, (u (τ x) : EuclideanSpace ℝ (Fin 2)) = -(u x : EuclideanSpace ℝ (Fin 2))

/-- The free-involution obstruction in dimensions at least three. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    ∀ τ : S ≃ₜ S, Function.Involutive τ → (∀ x, τ x ≠ x) →
      ¬ ∃ u : S → sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Continuous u ∧
        ∀ x, (u (τ x) : EuclideanSpace ℝ (Fin n)) = -(u x : EuclideanSpace ℝ (Fin n))

private theorem eq_zero_of_eq_neg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v : V} (hv : v = -v) : v = 0 := by
  have h : (2 : ℝ) • v = 0 := calc
    (2 : ℝ) • v = v + v := two_smul ℝ v
    _ = v + -v := congrArg (v + ·) hv
    _ = 0 := add_neg_cancel v
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/-- The sign-weighted orbit sum is odd under every odd permutation in the action. -/
theorem orbitSum_odd {m : ℕ} {X V : Type*} [TopologicalSpace X] [AddCommGroup V]
    (ρ : Equiv.Perm (Fin m) →* (X ≃ₜ X)) (f : X → V)
    {σ : Equiv.Perm (Fin m)} (hσ : Equiv.Perm.sign σ = -1) (x : X) :
    (∑ g : Equiv.Perm (Fin m), (Equiv.Perm.sign g : ℤ) • f (ρ g (ρ σ x))) =
      -(∑ g : Equiv.Perm (Fin m), (Equiv.Perm.sign g : ℤ) • f (ρ g x)) := by
  classical
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv (Equiv.mulRight σ)
  intro g
  simp [hσ, map_mul, Homeomorph.mul_apply]

private theorem odd_zero_dim_one {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (τ : X → X) (F : X → EuclideanSpace ℝ (Fin 1))
    (hF : Continuous F) (hodd : ∀ x, F (τ x) = -F x) : ∃ x, F x = 0 := by
  let φ (x : X) : ℝ := F x 0
  have hφ : Continuous φ := by fun_prop
  have hsign (x : X) : φ (τ x) = -φ x := by
    change F (τ x) 0 = -F x 0
    rw [hodd]
    rfl
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hR := (isPreconnected_range hφ).ordConnected
  have hz : (0 : ℝ) ∈ range φ := by
    rcases le_total (φ x) 0 with h | h
    · refine hR.out (mem_range_self x) (mem_range_self (τ x)) ⟨h, ?_⟩
      rw [hsign]; linarith
    · refine hR.out (mem_range_self (τ x)) (mem_range_self x) ⟨?_, h⟩
      rw [hsign]; linarith
  obtain ⟨y, hy⟩ := hz
  refine ⟨y, ?_⟩
  ext i
  fin_cases i
  exact hy

private theorem normalize_odd {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (τ : X → X) (F : X → V)
    (hF : Continuous F) (hodd : ∀ x, F (τ x) = -F x) (hne : ∀ x, F x ≠ 0) :
    ∃ u : X → sphere (0 : V) 1, Continuous u ∧ ∀ x, (u (τ x) : V) = -(u x : V) := by
  let u (x : X) : V := (‖F x‖⁻¹ : ℝ) • F x
  have hu (x : X) : u x ∈ sphere (0 : V) 1 := by
    rw [mem_sphere, dist_zero_right]
    change ‖(‖F x‖⁻¹ : ℝ) • F x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne x))]
  refine ⟨fun x => ⟨u x, hu x⟩, ?_, ?_⟩
  · apply Continuous.subtype_mk
    exact (hF.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hne x)).smul hF
  · intro x
    change u (τ x) = -u x
    simp [u, hodd x, smul_neg]

theorem main : H1 → H2 → type_of% @OMA.S_mo_184814.main := by
  classical
  intro htwo hlarge m n hm hmn ρ f hf
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    simp [a, b] at hv
  let σ := Equiv.swap a b
  let τ := ρ σ
  let F (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ∑ g : Equiv.Perm (Fin m), (Equiv.Perm.sign g : ℤ) • f (ρ g x)
  have hF : Continuous F := continuous_finsetSum _ fun g _ =>
    (hf.comp (ρ g).continuous).const_smul (Equiv.Perm.sign g : ℤ)
  have hodd : ∀ x, F (τ x) = -F x := orbitSum_odd ρ f (Equiv.Perm.sign_swap hab)
  have hinv : Function.Involutive τ := by
    intro x
    change (ρ σ * ρ σ) x = x
    rw [← map_mul, Equiv.swap_mul_self, map_one]
    rfl
  change ∃ x, F x = 0
  by_cases hn : n = 1
  · subst n
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      exact Module.one_lt_rank_of_one_lt_finrank (by simp)
    let : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isConnected_iff_connectedSpace.mp (isConnected_sphere hrank 0 (by norm_num))
    exact odd_zero_dim_one τ F hF hodd
  by_contra! hne
  have hfree (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : τ x ≠ x := by
    intro hx
    exact hne x (eq_zero_of_eq_neg (by simpa only [hx] using hodd x))
  have hu := normalize_odd τ F hF hodd hne
  by_cases hn' : n = 2
  · subst n
    exact htwo τ hinv hfree hu
  · exact hlarge n (by omega) τ hinv hfree hu

end OMA.R_mo_184814_R1
