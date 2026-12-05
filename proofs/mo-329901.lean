import OMAStatements.S_mo_329901

open Matrix CongruenceSubgroup ModularGroup OMA.S_mo_329901
open scoped MatrixGroups

private theorem candidate_iff (k : ℕ) (w : ZGroup) :
    w ∈ candidates (k + 1) ↔
      (w ∈ candidates k ∨ ∃ u ∈ candidates k, S * u = w) ∨
        ∃ u ∈ candidates k, T * u = w := by
  simp only [candidates, List.mem_append, List.mem_map]

private theorem word_reaches (g : ZGroup) : ∃ k, g ∈ candidates k := by
  induction g using FixedDetMatrices.induction_on one_ne_zero with
  | h0 g ha hd _ hb =>
      rw [FixedDetMatrices.reps_one_id g ha hd hb]
      exact ⟨0, by simp [candidates]⟩
  | hS g hg =>
      obtain ⟨k, hk⟩ := hg
      let u : ZGroup := g
      change ∃ k, S * u ∈ candidates k
      exact ⟨k + 1, (candidate_iff _ _).mpr (Or.inl (Or.inr ⟨u, hk, rfl⟩))⟩
  | hT g hg =>
      obtain ⟨k, hk⟩ := hg
      let u : ZGroup := g
      change ∃ k, T * u ∈ candidates k
      exact ⟨k + 1, (candidate_iff _ _).mpr (Or.inr ⟨u, hk, rfl⟩)⟩

private theorem bounded_reaches (M : ℕ) [NeZero M] (g : ZGroup) :
    ∃ w ∈ candidates (M^4), reduce M w = reduce M g := by
  classical
  let F (k : ℕ) := ((candidates k).map (reduce M)).toFinset
  have hf (k : ℕ) (z : SL(2, ZMod M)) :
      z ∈ F k ↔ ∃ w ∈ candidates k, reduce M w = z := by
    simp [F]
  have hstep (k : ℕ) : F k ⊆ F (k + 1) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := (hf k z).mp hz
    exact (hf (k + 1) _).mpr ⟨w, (candidate_iff _ _).mpr (Or.inl (Or.inl hw)), rfl⟩
  have hm : Monotone F := monotone_nat_of_le_succ hstep
  have hbound (k : ℕ) : (F k).card ≤ M^4 := by
    let f : SL(2, ZMod M) → Matrix (Fin 2) (Fin 2) (ZMod M) := Subtype.val
    calc
      (F k).card = ((F k).image f).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod M)) := Finset.card_le_univ _
      _ = M^4 := by
        change Fintype.card (Fin 2 → Fin 2 → ZMod M) = M^4
        simp [ZMod.card]
        ring
  have hstay (k : ℕ) (hk : F k = F (k + 1)) : F (k + 1) = F (k + 2) := by
    apply Finset.Subset.antisymm (hstep _)
    intro z hz
    obtain ⟨w, hw, rfl⟩ := (hf (k + 2) z).mp hz
    rw [candidate_iff] at hw
    rcases hw with (hw | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
    · exact (hf _ _).mpr ⟨w, hw, rfl⟩
    all_goals
      have hu' := (hf (k + 1) _).mpr ⟨u, hu, rfl⟩
      rw [← hk] at hu'
      obtain ⟨v, hv, he⟩ := (hf k _).mp hu'
      apply (hf (k + 1) _).mpr
    · refine ⟨S * v, ?_, by simp [he]⟩
      simp only [candidates, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
    · refine ⟨T * v, ?_, by simp [he]⟩
      simp only [candidates, List.mem_append, List.mem_map]
      exact Or.inr ⟨v, hv, rfl⟩
  have hcard (k : ℕ) (hk : (F k).card = (F (k + 1)).card) :
      (F (k + 1)).card = (F (k + 2)).card :=
    congrArg Finset.card (hstay k
      (Finset.eq_of_subset_of_card_le (hstep k) hk.ge))
  obtain ⟨k, hk⟩ := word_reaches g
  have hg := (hf k _).mpr ⟨g, hk, rfl⟩
  by_cases h : k ≤ M^4
  · exact (hf _ _).mp (hm h hg)
  · have h' : M^4 ≤ k := by omega
    have hEq : F (M^4) = F k := Finset.eq_of_subset_of_card_le (hm h')
      ((Nat.stabilises_of_monotone (fun _ _ hh => Finset.card_le_card (hm hh))
        hbound hcard h').le)
    exact (hf _ _).mp (hEq ▸ hg)

theorem OMA.solution : type_of% @OMA.S_mo_329901.main := by
  intro N M hM hNM
  let : NeZero M := ⟨hM.ne'⟩
  have hcoset (g w : ZGroup) :
      reduce M g = reduce M w ↔ g⁻¹ * w ∈ Gamma M := by
    change _ ↔ reduce M (g⁻¹ * w) = 1
    rw [map_mul, map_inv, inv_mul_eq_one]
  refine ⟨?_, hcoset⟩
  intro g hg
  obtain ⟨w, hw, he⟩ := bounded_reaches M g
  have hgh : ∀ i j : Fin 2, (w i j : ZMod N) = (g i j : ZMod N) := by
    intro i j
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).2
    exact (show (N : ℤ) ∣ (M : ℤ) by exact_mod_cast hNM).trans
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1
        (congrArg (fun A : SL(2, ZMod M) => A i j) he))
  refine ⟨w, hw, ?_, (hcoset g w).1 he.symm⟩
  simp only [Gamma_mem] at hg ⊢
  simpa only [hgh] using hg
