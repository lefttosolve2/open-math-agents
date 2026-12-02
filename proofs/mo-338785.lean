import OMAStatements.S_mo_338785

-- Problem: $\sigma$-fields as closure systems (mo-338785)
-- Source: https://mathoverflow.net/questions/338785
-- Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)
-- Proves EXACTLY `OMA.S_mo_338785.main`. No sorry, no axiom, no native_decide.
--
-- Idea: every `F X S`-measurable set is determined by the coordinates `X t`, `t ∈ S` (`det`).
-- (A) uses a right inverse of the surjective joint map to retract `Ω` onto the points whose
-- coordinates outside `S ∩ S'` vanish; (B), (C), (D) are explicit counterexamples
-- (for (C), (D): Kolmogorov's tail event "eventually 0").

namespace OMA.P_mo_338785

open OMA.S_mo_338785 MeasureTheory

/-- The σ-field of all sets that are "determined by the coordinates `X t`, `t ∈ S`". -/
abbrev detSpace {T Ω : Type} (X : T → Ω → ℝ) (S : Set T) : MeasurableSpace Ω where
  MeasurableSet' A := ∀ ω ω', (∀ t ∈ S, X t ω = X t ω') → (ω ∈ A ↔ ω' ∈ A)
  measurableSet_empty := fun _ _ _ => by simp
  measurableSet_compl := fun _ hA ω ω' h => by
    simp only [Set.mem_compl_iff]
    exact not_congr (hA ω ω' h)
  measurableSet_iUnion := fun f hf ω ω' h => by
    simp only [Set.mem_iUnion]
    exact exists_congr fun i => hf i ω ω' h

theorem F_le_detSpace {T Ω : Type} (X : T → Ω → ℝ) (S : Set T) : F X S ≤ detSpace X S := by
  unfold F
  refine iSup₂_le fun t ht => ?_
  intro A hA
  obtain ⟨B, -, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  intro ω ω' h
  simp only [Set.mem_preimage, h t ht]

/-- Every `F X S`-measurable set is determined by the coordinates in `S`. -/
theorem det {T Ω : Type} (X : T → Ω → ℝ) (S : Set T) {A : Set Ω}
    (hA : MeasurableSet[F X S] A) (ω ω' : Ω) (h : ∀ t ∈ S, X t ω = X t ω') :
    ω ∈ A ↔ ω' ∈ A :=
  F_le_detSpace X S A hA ω ω' h

theorem meas_preimage {T Ω : Type} (X : T → Ω → ℝ) {S : Set T} {t : T} (ht : t ∈ S)
    {B : Set ℝ} (hB : MeasurableSet B) : MeasurableSet[F X S] (X t ⁻¹' B) := by
  have hle : MeasurableSpace.comap (X t) (borel ℝ) ≤ F X S := by
    unfold F
    exact le_iSup₂ (f := fun t (_ : t ∈ S) => MeasurableSpace.comap (X t) (borel ℝ)) t ht
  exact hle _ (MeasurableSpace.measurableSet_comap.mpr ⟨B, hB, rfl⟩)

theorem F_mono {T Ω : Type} (X : T → Ω → ℝ) {S S' : Set T} (h : S ⊆ S') :
    F X S ≤ F X S' := by
  unfold F
  exact biSup_mono fun _ hi => h hi

/-- (A) Under surjectivity of the joint map, `S ↦ F X S` preserves binary meets. -/
theorem meet_eq {T Ω : Type} (X : T → Ω → ℝ)
    (hX : Function.Surjective (fun (ω : Ω) (t : T) => X t ω)) (S S' : Set T) :
    F X S ⊓ F X S' = F X (S ∩ S') := by
  classical
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := hX.hasRightInverse
    have hσ' : ∀ (x : T → ℝ) (t : T), X t (σ x) = x t := fun x t => congrFun (hσ x) t
    intro A hA
    obtain ⟨hA1, hA2⟩ := MeasurableSpace.measurableSet_inf.mp hA
    -- `g` replaces every coordinate outside `S ∩ S'` by `0`
    obtain ⟨g, hg⟩ : ∃ g : Ω → Ω, ∀ ω t, X t (g ω) = if t ∈ S ∩ S' then X t ω else 0 :=
      ⟨fun ω => σ (fun t => if t ∈ S ∩ S' then X t ω else 0), fun ω t => hσ' _ t⟩
    have hpre : g ⁻¹' A = A := by
      ext ω
      -- `w` agrees with `ω` on `S` and with `g ω` on `S'`
      obtain ⟨w, hw⟩ : ∃ w : Ω, ∀ t, X t w = if t ∈ S then X t ω else X t (g ω) :=
        ⟨σ (fun t => if t ∈ S then X t ω else X t (g ω)), fun t => hσ' _ t⟩
      have h1 : ω ∈ A ↔ w ∈ A := det X S hA1 ω w (fun t ht => by rw [hw t, if_pos ht])
      have h2 : w ∈ A ↔ g ω ∈ A := det X S' hA2 w (g ω) (fun t ht => by
        rw [hw t]
        by_cases hts : t ∈ S
        · rw [if_pos hts, hg ω t, if_pos (Set.mem_inter hts ht)]
        · rw [if_neg hts])
      exact (h1.trans h2).symm
    have hle : MeasurableSpace.comap g (F X S) ≤ F X (S ∩ S') := by
      unfold F
      simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      refine iSup₂_le fun t _ => ?_
      by_cases hts : t ∈ S ∩ S'
      · have hfun : X t ∘ g = X t := by
          funext ω
          show X t (g ω) = X t ω
          rw [hg ω t, if_pos hts]
        rw [hfun]
        exact le_iSup₂ (f := fun t (_ : t ∈ S ∩ S') => MeasurableSpace.comap (X t) (borel ℝ))
          t hts
      · have hfun : X t ∘ g = fun _ => (0 : ℝ) := by
          funext ω
          show X t (g ω) = 0
          rw [hg ω t, if_neg hts]
        rw [hfun, MeasurableSpace.comap_const]
        exact bot_le
    exact hle A (MeasurableSpace.measurableSet_comap.mpr ⟨A, hA1, hpre⟩)
  · exact le_inf (F_mono X Set.inter_subset_left) (F_mono X Set.inter_subset_right)

/-- (B) Without surjectivity the meet identity fails. -/
theorem partB :
    F (fun (_ : Bool) (x : ℝ) => x) {true} ⊓ F (fun (_ : Bool) (x : ℝ) => x) {false} ≠
      F (fun (_ : Bool) (x : ℝ) => x) ({true} ∩ {false}) := by
  intro h
  have h1 : MeasurableSet[F (fun (_ : Bool) (x : ℝ) => x) {true}]
      ((fun x : ℝ => x) ⁻¹' {0}) :=
    meas_preimage (fun (_ : Bool) (x : ℝ) => x) (t := true) (Set.mem_singleton true)
      (measurableSet_singleton 0)
  have h2 : MeasurableSet[F (fun (_ : Bool) (x : ℝ) => x) {false}]
      ((fun x : ℝ => x) ⁻¹' {0}) :=
    meas_preimage (fun (_ : Bool) (x : ℝ) => x) (t := false) (Set.mem_singleton false)
      (measurableSet_singleton 0)
  have h3 : MeasurableSet[F (fun (_ : Bool) (x : ℝ) => x) ({true} ∩ {false})]
      ((fun x : ℝ => x) ⁻¹' {0}) := by
    rw [← h]
    exact MeasurableSpace.measurableSet_inf.mpr ⟨h1, h2⟩
  have h4 := det (fun (_ : Bool) (x : ℝ) => x) ({true} ∩ {false}) h3 (0 : ℝ) 1
    (fun t ht => by
      have h5 : t = true := ht.1
      have h6 : t = false := ht.2
      rw [h5] at h6
      exact absurd h6 (by decide))
  have h7 : (1 : ℝ) ∈ (fun x : ℝ => x) ⁻¹' ({0} : Set ℝ) := h4.mp (by simp)
  simp at h7

/-- The tail event "the sequence is eventually `0`". -/
def E : Set (ℕ → ℝ) := {x | ∃ N : ℕ, ∀ n ≥ N, x n = 0}

theorem E_meas (m : ℕ) :
    MeasurableSet[F (fun (k : ℕ) (x : ℕ → ℝ) => x k) (Set.Ici m)] E := by
  have hE : E = ⋃ N : ℕ, ⋂ n : ℕ, {x : ℕ → ℝ | N + m ≤ n → x n = 0} := by
    ext x
    simp only [E, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨N, hN⟩
      exact ⟨N, fun n hn => hN n (by omega)⟩
    · rintro ⟨N, hN⟩
      exact ⟨N + m, fun n hn => hN n hn⟩
  rw [hE]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => ?_
  by_cases h : N + m ≤ n
  · have hset : {x : ℕ → ℝ | N + m ≤ n → x n = 0} =
        (fun (k : ℕ) (x : ℕ → ℝ) => x k) n ⁻¹' {0} := by
      ext x
      simp [h]
    rw [hset]
    exact meas_preimage (fun (k : ℕ) (x : ℕ → ℝ) => x k) (S := Set.Ici m) (t := n)
      (Set.mem_Ici.mpr (by omega)) (measurableSet_singleton 0)
  · have hset : {x : ℕ → ℝ | N + m ≤ n → x n = 0} = Set.univ := by
      ext x
      simp [h]
    rw [hset]
    exact MeasurableSet.univ

/-- (C), strong form: the tail σ-field of the coordinate process is not of the form `F X S`. -/
theorem partC2 (S : Set ℕ) :
    (⨅ n : ℕ, F (fun (k : ℕ) (x : ℕ → ℝ) => x k) (Set.Ici n)) ≠
      F (fun (k : ℕ) (x : ℕ → ℝ) => x k) S := by
  intro h
  by_cases hS : ∃ s, s ∈ S
  · obtain ⟨s, hs⟩ := hS
    have hA : MeasurableSet[F (fun (k : ℕ) (x : ℕ → ℝ) => x k) S]
        ((fun x : ℕ → ℝ => x s) ⁻¹' {0}) :=
      meas_preimage (fun (k : ℕ) (x : ℕ → ℝ) => x k) (t := s) hs (measurableSet_singleton 0)
    rw [← h] at hA
    have hA' := MeasurableSpace.measurableSet_iInf.mp hA (s + 1)
    have h4 := det (fun (k : ℕ) (x : ℕ → ℝ) => x k) (Set.Ici (s + 1)) hA'
      (fun _ => (0 : ℝ)) (Function.update (fun _ => (0 : ℝ)) s 1)
      (fun t ht => by
        have hts : t ≠ s := by
          have : s + 1 ≤ t := ht
          omega
        simp [Function.update_apply, hts])
    have h7 : Function.update (fun _ : ℕ => (0 : ℝ)) s 1 ∈
        (fun x : ℕ → ℝ => x s) ⁻¹' ({0} : Set ℝ) := h4.mp (by simp)
    simp at h7
  · have hE : MeasurableSet[F (fun (k : ℕ) (x : ℕ → ℝ) => x k) S] E := by
      rw [← h]
      exact MeasurableSpace.measurableSet_iInf.mpr E_meas
    have h4 := det (fun (k : ℕ) (x : ℕ → ℝ) => x k) S hE (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
      (fun t ht => (hS ⟨t, ht⟩).elim)
    have h0 : (fun _ : ℕ => (0 : ℝ)) ∈ E := by
      show ∃ N : ℕ, ∀ n ≥ N, (fun _ : ℕ => (0 : ℝ)) n = 0
      exact ⟨0, fun n _ => rfl⟩
    obtain ⟨N, hN⟩ := h4.mp h0
    have h1 := hN N le_rfl
    norm_num at h1

end OMA.P_mo_338785

theorem OMA.solution : type_of% @OMA.S_mo_338785.main :=
  ⟨fun _ _ X hX S S' => OMA.P_mo_338785.meet_eq X hX S S', OMA.P_mo_338785.partB,
    OMA.P_mo_338785.partC2 _, OMA.P_mo_338785.partC2⟩
