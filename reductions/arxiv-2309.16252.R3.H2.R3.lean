import OMAReductions.R_arxiv_2309_16252_R3

-- Reduction arxiv-2309.16252.R3.H2.R3 of step arxiv-2309.16252.R3.H2
-- Credit: @kimihiro64
-- Pagano and Shusterman, arXiv:2609.30200, Theorem 7.1 and Remark 7.14.
-- The finite lifting property below does not demand a surjective lift.

namespace OMA.R_arxiv_2309_16252_R3_H2_R3

/-- For each rank bound use one projective perfect profinite cover for
all the topologically generated perfect groups of at most that rank. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ Q : ProfiniteGrp.{0},
    (∃ t : Finset Q, Dense (Subgroup.closure (t : Set Q) : Set Q)) ∧
    commutator Q = ⊤ ∧
    (∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B]
      (p : A →* B), Function.Surjective p →
      ∀ f : Q →* B, @Continuous Q B _ ⊥ f →
        ∃ g : Q →* A, @Continuous Q A _ ⊥ g ∧ p.comp g = f) ∧
    ∀ (P : ProfiniteGrp.{0}) (s : Finset P), s.card ≤ d →
      Dense (Subgroup.closure (s : Set P) : Set P) → commutator P = ⊤ →
      ∃ e : Q →* P, Continuous e ∧ Function.Surjective e

/-- The construction is needed only for groups solving all finite
embedding problems weakly. The source is an abstract group. -/
def H2 : Prop :=
  ∀ Q : ProfiniteGrp.{0},
    (∃ t : Finset Q, Dense (Subgroup.closure (t : Set Q) : Set Q)) →
    commutator Q = ⊤ →
    (∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B]
      (p : A →* B), Function.Surjective p →
      ∀ f : Q →* B, @Continuous Q B _ ⊥ f →
        ∃ g : Q →* A, @Continuous Q A _ ⊥ g ∧ p.comp g = f) →
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ commutator G = ⊤ ∧
      ∃ u : G →* Q, DenseRange u

lemma perfect_image {G K : Type} [Group G] [Group K]
    (v : G →* K) (hv : Function.Surjective v) (hp : commutator G = ⊤) :
    commutator K = ⊤ := by
  have h := congrArg (Subgroup.map v) hp
  change (commutator G).map v = (⊤ : Subgroup G).map v at h
  rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top.mpr hv] at h
  rw [commutator_def]
  exact h

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R3.H2 := by
  intro cover construct P hgen hp
  obtain ⟨s, hs⟩ := hgen
  obtain ⟨Q, hq, hperfect, hlift, hall⟩ :=
    cover (max 2 s.card) (le_max_left _ _)
  obtain ⟨e, he, onto⟩ := hall P s (le_max_right _ _) hs hp
  obtain ⟨G, inst, fg, hG, u, hu⟩ := construct Q hq hperfect hlift
  let v := e.comp u
  have surj : Function.Surjective v.rangeRestrict := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  refine ⟨v.range, ?_, Group.fg_of_surjective surj, perfect_image _ surj hG⟩
  intro y
  obtain ⟨x, rfl⟩ := onto y
  apply mem_closure_iff.mpr
  intro U hU hy
  obtain ⟨z, ⟨w, hw⟩, hz⟩ :=
    (show Dense (Set.range u) from hu).exists_mem_open (hU.preimage he) ⟨x, hy⟩
  exact ⟨e z, hz, w, congrArg e hw⟩

end OMA.R_arxiv_2309_16252_R3_H2_R3
