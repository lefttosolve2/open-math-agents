import OMAReductions.R_Erdos102_erdos_102_R2_H2_R1

/-! Count the labelings that realize a prescribed rainbow on each rich line. -/

open EuclideanGeometry Erdos102
open scoped Classical

theorem OMA.solution : OMA.R_Erdos102_erdos_102_R2_H2_R1.H1 := by
  intro M P hM
  let R := {L : AffineSubspace ℝ ℝ² | IsLine L ∧ 3 < pointsOn P L}
  by_cases hr : R.Finite
  case neg =>
    refine ⟨∅, fun _ => 0, ∅, Finset.empty_subset _, ?_, by simp⟩
    change R.ncard ≤ _
    rw [Set.Infinite.ncard hr]
    exact Nat.zero_le _
  let T := hr.toFinset
  let A := ↥P → Option (Fin 4)
  let good (L : AffineSubspace ℝ ℝ²) (a : A) :=
    ∀ i : Fin 4, ∃! x : ↥P, x.val ∈ L ∧ a x = some i
  let B (L : AffineSubspace ℝ ℝ²) := Finset.univ.filter (good L)
  let S (a : A) := T.filter fun L => good L a
  have lower (L) (hl : L ∈ T) : Fintype.card A ≤ 5 ^ M * (B L).card := by
    obtain ⟨hL, h4⟩ := (hr.mem_toFinset.mp hl : IsLine L ∧ 3 < pointsOn P L)
    let U := P.filter (· ∈ L)
    let V := P \ U
    have hu : U.card ≤ M :=
      ((le_maxCollinear_iff P U.card).2 ⟨L, hL, le_rfl⟩).trans hM.le
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin 4) (β := ↥U) (by rw [Fintype.card_fin, Fintype.card_coe]; exact h4)
    let p : Fin 4 → ↥P := fun i => ⟨(e i).val, (Finset.mem_filter.mp (e i).property).1⟩
    have hp : Function.Injective p := fun _ _ h =>
      e.injective (Subtype.ext (congrArg (fun x : ↥P => x.val) h))
    have pl (i) : (p i).val ∈ L := (Finset.mem_filter.mp (e i).property).2
    let base : A := Function.extend p some (fun _ => none)
    let fill (b : ↥V → Option (Fin 4)) : A := fun x =>
      if h : x.val ∈ V then b ⟨x.val, h⟩ else base x
    have onLine (b) (x : ↥P) (hx : x.val ∈ L) : fill b x = base x := by
      have hn : x.val ∉ V := fun h =>
        (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨x.property, hx⟩)
      exact dif_neg hn
    have ok (b) : fill b ∈ B L := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      refine ⟨p i, ⟨pl i, (onLine b _ (pl i)).trans (hp.extend_apply _ _ i)⟩, ?_⟩
      rintro x ⟨hx, he⟩
      rw [onLine b x hx] at he
      by_cases h : ∃ j, p j = x
      · obtain ⟨j, rfl⟩ := h
        rw [show base (p j) = some j from hp.extend_apply _ _ j] at he
        exact congrArg p (Option.some.inj he)
      · simp [base, h] at he
    have hc := Fintype.card_le_of_injective (fun b => (⟨fill b, ok b⟩ : ↥(B L))) (by
      intro b c h
      funext y
      have hy := congrFun (congrArg Subtype.val h)
        (⟨y.val, (Finset.mem_sdiff.mp y.property).1⟩ : ↥P)
      simpa [fill, y.property] using hy)
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe] at hc
    have hv : U.card + V.card = P.card := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ P)]
    change Fintype.card (↥P → Option (Fin 4)) ≤ _
    rw [Fintype.card_fun, Fintype.card_coe, ← hv, pow_add]
    have five : Fintype.card (Option (Fin 4)) = 5 := by simp
    rw [five] at hc ⊢
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hu) hc
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ
    (fun b : A => (S b).card) Finset.univ_nonempty
  have count : richLineCount P ≤ 5 ^ M * (S a).card := by
    change R.ncard ≤ _
    rw [Set.ncard_eq_toFinset_card R hr]
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := A))
    calc
      _ = ∑ _L ∈ T, Fintype.card A := by simp [T, mul_comm]
      _ ≤ ∑ L ∈ T, 5 ^ M * (B L).card := Finset.sum_le_sum lower
      _ = 5 ^ M * ∑ b : A, (S b).card := by
        rw [← Finset.mul_sum]
        congr 1
        calc
          _ = ∑ L ∈ T, ∑ b : A, if good L b then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro L _
            rw [Finset.sum_boole (good L), Nat.cast_id]
          _ = _ := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro b _
            rw [Finset.sum_boole (fun L => good L b), Nat.cast_id]
      _ ≤ 5 ^ M * ∑ _b : A, (S a).card :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum ha)
      _ = _ := by simp [mul_left_comm]
  let g (x : ℝ²) := if h : x ∈ P then a ⟨x, h⟩ else none
  refine ⟨P.filter (fun x => g x ≠ none), fun x => (g x).getD 0, S a,
    Finset.filter_subset _ _, count, ?_⟩
  intro L hl
  obtain ⟨ht, hg⟩ := Finset.mem_filter.mp hl
  refine ⟨(hr.mem_toFinset.mp ht).1, fun i => ?_⟩
  obtain ⟨x, ⟨hx, hi⟩, hu⟩ := hg i
  have gx : g x.val = some i := by simp [g, x.property, hi]
  refine ⟨x.val, ⟨Finset.mem_filter.mpr ⟨x.property, by simp [gx]⟩, hx, by simp [gx]⟩, ?_⟩
  rintro y ⟨hy, hyL, hyi⟩
  obtain ⟨hp, hn⟩ := Finset.mem_filter.mp hy
  apply congrArg Subtype.val (hu ⟨y, hp⟩ ⟨hyL, ?_⟩)
  rw [← show g y = a ⟨y, hp⟩ from dif_pos hp]
  cases h : g y with
  | none => exact (hn h).elim
  | some j =>
    change (g y).getD 0 = i at hyi
    rw [h] at hyi
    exact congrArg some hyi
