import OMAStatements.S_mo_218145

namespace OMA.R_mo_218145_R1

open OMA.S_mo_218145
open scoped InnerProductSpace

private abbrev OneRelatorQuotient {n : ℕ} (r : FreeGroup (Fin n)) :=
  FreeGroup (Fin n) ⧸ Subgroup.normalClosure ({r} : Set (FreeGroup (Fin n)))

/-- A proper Hilbert orbit, expressed by its left-invariant pairwise distances. -/
private def HasProperOrbit (G : Type) [Group G] : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (b : G → E), (∀ x y, dist (b x) (b y) = dist (b 1) (b (x⁻¹ * y))) ∧
      ∀ R : ℝ, {g | dist (b 1) (b g) ≤ R}.Finite

/-- Proper powers give proper Hilbert orbits via cubulation. This case also
    includes the identity relator, which yields a free group. -/
def H1 : Prop :=
  ∀ (n : ℕ) (s : FreeGroup (Fin n)) (k : ℕ), 2 ≤ k →
    HasProperOrbit (OneRelatorQuotient (s ^ k))

/-- The remaining construction is a proper Hilbert orbit for nonpower relators. -/
def H2 : Prop :=
  ∀ (n : ℕ) (r : FreeGroup (Fin n)),
    (∀ (s : FreeGroup (Fin n)) (k : ℕ), 2 ≤ k → r ≠ s ^ k) →
      HasProperOrbit (OneRelatorQuotient r)

section

private theorem haagerupOfProperOrbit {G : Type} [Group G] (h : HasProperOrbit G) :
    HasHaagerupProperty G := by
  obtain ⟨E, _, _, b, hdist, hproper⟩ := h
  let ψ : G → ℝ := fun g => dist (b 1) (b g) ^ 2
  refine ⟨ψ, ⟨by simp [ψ], ?_, ?_⟩, ?_⟩
  · intro g
    change dist (b 1) (b g⁻¹) ^ 2 = dist (b 1) (b g) ^ 2
    congr 1
    calc
      dist (b 1) (b g⁻¹) = dist (b g) (b 1) := by simpa using (hdist g 1).symm
      _ = dist (b 1) (b g) := dist_comm _ _
  · intro m g c hc
    have hpair (i j : Fin m) : ψ ((g i)⁻¹ * g j) = ‖b (g i) - b (g j)‖ ^ 2 := by
      dsimp [ψ]
      rw [← hdist, dist_eq_norm]
    simp_rw [hpair, pow_two]
    let v : E := ∑ i, c i • b (g i)
    have hinner := inner_sum_smul_sum_smul_of_sum_eq_zero (b ∘ g) hc (b ∘ g) hc
    change inner ℝ v v = _ at hinner
    rw [real_inner_self_eq_norm_sq] at hinner
    simp only [Function.comp_apply] at hinner
    linarith [sq_nonneg ‖v‖]
  · intro R
    apply (hproper (max 1 R)).subset
    intro g hg
    change dist (b 1) (b g) ^ 2 ≤ R at hg
    change dist (b 1) (b g) ≤ max 1 R
    by_contra! hgt
    have hlarge : 1 ≤ dist (b 1) (b g) := (le_max_left (1 : ℝ) R).trans hgt.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (show 0 ≤ dist (b 1) (b g) from dist_nonneg),
      le_max_right (1 : ℝ) R]

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_218145.main := by
  intro h1 h2 n r
  apply haagerupOfProperOrbit
  by_cases hp : ∃ (s : FreeGroup (Fin n)) (k : ℕ), 2 ≤ k ∧ r = s ^ k
  · obtain ⟨s, k, hk, rfl⟩ := hp
    exact h1 n s k hk
  · exact h2 n r (fun s k hk he => hp ⟨s, k, hk, he⟩)

end OMA.R_mo_218145_R1
