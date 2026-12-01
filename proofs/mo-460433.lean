import OMAStatements.S_mo_460433

/-!
# A bounded set of non-negative solutions meeting every fibre

* **Basic solutions.** If `A y = c` has a solution `y ≥ 0`, it has one whose support carries
  linearly independent columns of `A`: take a solution with the smallest support; a nontrivial
  relation `g` between the columns of the support (with a positive coordinate, up to sign) lets us
  move to `y - t g`, `t = min {y j / g j : g j > 0}`, which is still a non-negative solution and has
  a strictly smaller support.
* **A uniform bound.** For a set `S` of independent columns, `g ↦ A g` is injective on the vectors
  supported in `S`, hence bounded below: `‖g‖ ≤ K S ‖A g‖`. There are finitely many `S`, so basic
  solutions satisfy `‖y‖ ≤ C ‖c‖` with `C = ∑ K S`.
* `f` is bounded by some `M` on the compact set `B`; the set of `y ≥ 0` with `‖y‖ ≤ C M` works.
-/

namespace MO460433

/-- The support of a vector. -/
noncomputable def supp {n : ℕ} (y : Fin n → ℝ) : Finset (Fin n) := Finset.univ.filter (fun i => y i ≠ 0)

theorem mem_supp {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : i ∈ supp y ↔ y i ≠ 0 := by
  simp [supp]

/-- A solvable system `A y = c`, `y ≥ 0` has a solution whose support carries independent
columns. -/
theorem exists_basic {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (h : ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ A.mulVec y = c) :
    ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ A.mulVec y = c ∧
      ∀ g : Fin n → ℝ, (∀ j, j ∉ supp y → g j = 0) → A.mulVec g = 0 → g = 0 := by
  classical
  have hex : ∃ N : ℕ, ∃ y : Fin n → ℝ,
      (∀ i, 0 ≤ y i) ∧ A.mulVec y = c ∧ (supp y).card = N := by
    obtain ⟨y, hy1, hy2⟩ := h
    exact ⟨_, y, hy1, hy2, rfl⟩
  obtain ⟨y, hy0, hyc, hcard⟩ := Nat.find_spec hex
  refine ⟨y, hy0, hyc, ?_⟩
  have key : ∀ g : Fin n → ℝ, (∀ j, j ∉ supp y → g j = 0) → A.mulVec g = 0 →
      ∀ j0, ¬ 0 < g j0 := by
    intro g hg hAg j0 hj0
    have hTne : (Finset.univ.filter (fun j => 0 < g j)).Nonempty :=
      ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hj0⟩⟩
    obtain ⟨js, hjs, hmin⟩ := Finset.exists_min_image _ (fun j => y j / g j) hTne
    have hgjs : 0 < g js := (Finset.mem_filter.mp hjs).2
    have hjsS : js ∈ supp y := by
      by_contra hns
      have h1 := hg js hns
      linarith
    have hyjs : 0 < y js := lt_of_le_of_ne (hy0 js) (Ne.symm ((mem_supp y js).mp hjsS))
    have ht0 : 0 ≤ y js / g js := (div_pos hyjs hgjs).le
    have hy'0 : ∀ i, 0 ≤ (y - (y js / g js) • g) i := by
      intro i
      show 0 ≤ y i - y js / g js * g i
      by_cases hgi : 0 < g i
      · have h1 : y js / g js ≤ y i / g i :=
          hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩)
        have h2 : y js / g js * g i ≤ y i := (le_div_iff₀ hgi).mp h1
        linarith
      · have h1 : g i ≤ 0 := not_lt.mp hgi
        have h2 : y js / g js * g i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 h1
        linarith [hy0 i]
    have hy'c : A.mulVec (y - (y js / g js) • g) = c := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAg, smul_zero, sub_zero, hyc]
    have hsub : supp (y - (y js / g js) • g) ⊆ (supp y).erase js := by
      intro i hi
      rw [mem_supp] at hi
      rw [Finset.mem_erase, mem_supp]
      constructor
      · rintro rfl
        apply hi
        show y i - y i / g i * g i = 0
        rw [div_mul_cancel₀ _ hgjs.ne', sub_self]
      · intro hyi
        apply hi
        have hgi : g i = 0 := hg i (by
          rw [mem_supp, not_not]
          exact hyi)
        show y i - y js / g js * g i = 0
        rw [hyi, hgi, mul_zero, sub_zero]
    have hlt : (supp (y - (y js / g js) • g)).card < Nat.find hex := by
      rw [← hcard]
      exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hjsS)
    exact Nat.find_min hex hlt ⟨_, hy'0, hy'c, rfl⟩
  intro g hg hAg
  funext j
  by_contra hj
  have hj' : g j ≠ 0 := hj
  rcases lt_or_gt_of_ne hj' with hneg | hpos
  · refine key (-g) (fun i hi => ?_) ?_ j ?_
    · rw [Pi.neg_apply, hg i hi, neg_zero]
    · rw [Matrix.mulVec_neg, hAg, neg_zero]
    · rw [Pi.neg_apply]
      linarith
  · exact key g hg hAg j hpos

/-- The vectors supported in `S`. -/
def W {n : ℕ} (S : Finset (Fin n)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {g | ∀ j, j ∉ S → g j = 0}
  add_mem' := by
    intro a b ha hb j hj
    rw [Pi.add_apply, ha j hj, hb j hj, add_zero]
  zero_mem' := by
    intro j _
    rfl
  smul_mem' := by
    intro c a ha j hj
    rw [Pi.smul_apply, ha j hj, smul_zero]

/-- Independent columns give a lower bound for `A` on the vectors supported there. -/
theorem bound_S {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ((∀ g : Fin n → ℝ, (∀ j, j ∉ S → g j = 0) → A.mulVec g = 0 → g = 0) →
        ∀ g : Fin n → ℝ, (∀ j, j ∉ S → g j = 0) → ‖g‖ ≤ K * ‖A.mulVec g‖) := by
  by_cases hind : ∀ g : Fin n → ℝ, (∀ j, j ∉ S → g j = 0) → A.mulVec g = 0 → g = 0
  · have hker : LinearMap.ker ((Matrix.mulVecLin A).comp (W S).subtype) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      apply Subtype.ext
      exact hind x.1 x.2 hx
    obtain ⟨K, -, hanti⟩ :=
      ((Matrix.mulVecLin A).comp (W S).subtype).exists_antilipschitzWith hker
    refine ⟨K, K.coe_nonneg, fun _ g hg => ?_⟩
    have h1 := hanti.le_mul_dist (⟨g, hg⟩ : W S) 0
    rw [dist_zero_right, map_zero, dist_zero_right] at h1
    exact h1
  · exact ⟨0, le_refl 0, fun h => absurd h hind⟩

end MO460433

open OMA.S_mo_460433 in
theorem OMA.solution : type_of% @OMA.S_mo_460433.main := by
  intro k m n f B A hf hB _
  classical
  choose K hK0 hK using fun S : Finset (Fin n) => MO460433.bound_S A S
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn hf.continuousOn
  have hKC : ∀ S, K S ≤ ∑ T : Finset (Fin n), K T := fun S =>
    Finset.single_le_sum (f := K) (fun T _ => hK0 T) (Finset.mem_univ S)
  have hC0 : 0 ≤ ∑ T : Finset (Fin n), K T := Finset.sum_nonneg (fun T _ => hK0 T)
  refine ⟨{y | (∀ i, 0 ≤ y i) ∧ ‖y‖ ≤ (∑ T : Finset (Fin n), K T) * M}, ?_,
    fun y hy => hy.1, ?_⟩
  · refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ))
      (r := (∑ T : Finset (Fin n), K T) * M)).subset ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hy.2
  · intro b hb
    obtain ⟨hbB, y0, hy0, hy0c⟩ := hb
    obtain ⟨y, hy1, hy2, hy3⟩ := MO460433.exists_basic A (f b) ⟨y0, hy0, hy0c⟩
    refine ⟨y, ⟨hy1, ?_⟩, hy1, hy2⟩
    have h1 := hK (MO460433.supp y) hy3 y (fun j hj => by
      rw [MO460433.mem_supp, not_not] at hj
      exact hj)
    rw [hy2] at h1
    calc ‖y‖ ≤ K (MO460433.supp y) * ‖f b‖ := h1
      _ ≤ (∑ T : Finset (Fin n), K T) * ‖f b‖ :=
        mul_le_mul_of_nonneg_right (hKC _) (norm_nonneg _)
      _ ≤ (∑ T : Finset (Fin n), K T) * M := mul_le_mul_of_nonneg_left (hM b hbB) hC0
