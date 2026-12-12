import OMAStatements.S_mo_218554

/-!
We use the Cantor-square formulation of Banakh's problem (arXiv:1509.05542,
Problem 3). The two inputs are continuous retractions onto nonempty compact
metrizable totally disconnected spaces and one fixed clopen separation test on
the Cantor square. A finite sum of clopen threshold indicators then gives an
approximant with finite range and uniform error at most one half.
-/

namespace OMA.R_mo_218554_R1

open Set OMA.S_mo_218554

/-- Every nonempty compact metrizable totally disconnected space is a
continuous retract of Cantor space. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [TotallyDisconnectedSpace X] [Nonempty X],
    ∃ (embed : X → (ℕ → Bool)) (retract : (ℕ → Bool) → X),
      Continuous embed ∧ Continuous retract ∧ Function.LeftInverse retract embed

/-- Separate the bottom and top thirds of a unit-valued separately continuous
function on the Cantor square by a set with clopen horizontal and vertical sections. -/
def H2 : Prop :=
  ∀ f : (ℕ → Bool) × (ℕ → Bool) → ℝ, SeparatelyContinuous f → (∀ p, f p ∈ Icc 0 1) →
    ∃ C : Set ((ℕ → Bool) × (ℕ → Bool)),
      (∀ x, IsClopen {y | (x, y) ∈ C}) ∧ (∀ y, IsClopen {x | (x, y) ∈ C}) ∧
      (∀ p, (2 / 3 : ℝ) ≤ f p → p ∈ C) ∧ (∀ p, p ∈ C → (1 / 3 : ℝ) < f p)

theorem thresholds (sep : H2) (f : (ℕ → Bool) × (ℕ → Bool) → ℝ)
    (hf : SeparatelyContinuous f) (a b : ℝ) (hab : a < b) :
    ∃ C : Set ((ℕ → Bool) × (ℕ → Bool)),
      (∀ x, IsClopen {y | (x, y) ∈ C}) ∧ (∀ y, IsClopen {x | (x, y) ∈ C}) ∧
      (∀ p, b ≤ f p → p ∈ C) ∧ (∀ p, p ∈ C → a < f p) := by
  let d := b - a
  have hd : 0 < d := sub_pos.mpr hab
  let scale (t : ℝ) : ℝ := (t - a) / (3 * d) + 1 / 3
  let clip (t : ℝ) : ℝ := min 1 (max 0 (scale t))
  have hc : Continuous clip :=
    continuous_const.min (continuous_const.max
      (((continuous_id.sub continuous_const).div_const _).add continuous_const))
  obtain ⟨C, hCx, hCy, hlarge, hsmall⟩ := sep (clip ∘ f)
    ⟨fun x => hc.comp (hf.1 x), fun y => hc.comp (hf.2 y)⟩ (fun p =>
      ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩)
  refine ⟨C, hCx, hCy, fun p hp => hlarge p ?_, fun p hp => ?_⟩
  · have h : (1 / 3 : ℝ) ≤ (f p - a) / (3 * d) := by
      rw [le_div_iff₀ (by positivity : 0 < 3 * d)]
      dsimp [d]
      linarith
    change (2 / 3 : ℝ) ≤ min 1 (max 0 (scale (f p)))
    exact le_min (by norm_num) ((show (2 / 3 : ℝ) ≤ scale (f p) by dsimp [scale]; linarith).trans
      (le_max_right _ _))
  · have h : (1 / 3 : ℝ) < max 0 (scale (f p)) :=
      (hsmall p hp).trans_le (min_le_right _ _)
    have h' := (lt_max_iff.mp h).resolve_left (by norm_num)
    have h'' : 0 < (f p - a) / (3 * d) := by dsimp [scale] at h'; linarith
    exact sub_pos.mp ((div_pos_iff_of_pos_right (by positivity : 0 < 3 * d)).mp h'')

private theorem approximate (sep : H2) (f : (ℕ → Bool) × (ℕ → Bool) → ℝ)
    (hb : Bornology.IsBounded (range f)) (hf : SeparatelyContinuous f) :
    ∃ g : (ℕ → Bool) × (ℕ → Bool) → ℝ,
      SeparatelyContinuous g ∧ (range g).Finite ∧ ∀ p, |f p - g p| ≤ 1 / 2 := by
  classical
  obtain ⟨B, hB⟩ := hb.exists_norm_le
  let A := |B|
  have hA (p) : |f p| ≤ A :=
    ((Real.norm_eq_abs (f p)) ▸ hB (f p) (mem_range_self p)).trans (le_abs_self B)
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * A)
  let cut (i : ℕ) : ℝ := (i : ℝ) / 2 - A
  have hcut (i : ℕ) : cut i < cut (i + 1) := by dsimp [cut]; push_cast; linarith
  choose C hCx hCy hlarge hsmall using fun i => thresholds sep f hf (cut i) (cut (i + 1)) (hcut i)
  let picked (p : (ℕ → Bool) × (ℕ → Bool)) := (Finset.range n).filter fun i => p ∈ C i
  let g (p : (ℕ → Bool) × (ℕ → Bool)) := ((picked p).card : ℝ) / 2 - A
  have hg (p) : g p = (∑ i ∈ Finset.range n, (C i).indicator (fun _ => (1 : ℝ)) p) / 2 - A := by
    simp [g, picked, Set.indicator]
  refine ⟨g, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    simp only [hg]
    refine ((continuous_finsetSum _ fun i _ => ?_).div_const _).sub continuous_const
    exact (hCx i x).continuous_indicator continuous_const
  · intro y
    simp only [hg]
    refine ((continuous_finsetSum _ fun i _ => ?_).div_const _).sub continuous_const
    exact (hCy i y).continuous_indicator continuous_const
  · apply (((Finset.range (n + 1)).finite_toSet).image (fun m : ℕ => (m : ℝ) / 2 - A)).subset
    rintro _ ⟨p, rfl⟩
    have hcard : (picked p).card ≤ n := by
      simpa [picked] using Finset.card_filter_le (Finset.range n) (fun i => p ∈ C i)
    exact ⟨(picked p).card, Finset.mem_range.mpr (Nat.lt_succ_of_le hcard), rfl⟩
  · intro p
    let t := 2 * (f p + A)
    let k := ⌊t⌋₊
    have ht0 : 0 ≤ t := by dsimp [t]; linarith [(abs_le.mp (hA p)).1]
    have htn : t < n := by dsimp [t]; linarith [(abs_le.mp (hA p)).2]
    have hkt : (k : ℝ) ≤ t := Nat.floor_le ht0
    have htk : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
    have hkn : k < n := by exact_mod_cast hkt.trans_lt htn
    have hlo : Finset.range k ⊆ picked p := by
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      have cast_le : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hik
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (hik.trans hkn), hlarge i p ?_⟩
      dsimp [cut]
      dsimp [t] at hkt
      linarith
    have hhi : picked p ⊆ Finset.range (k + 1) := by
      intro i hi
      have hcut' := hsmall i p (Finset.mem_filter.mp hi).2
      have hit : (i : ℝ) < (k : ℝ) + 1 := by dsimp [cut] at hcut'; dsimp [t] at htk; linarith
      apply Finset.mem_range.mpr
      exact_mod_cast hit
    have hcl : (k : ℝ) ≤ (picked p).card := by
      exact_mod_cast (by simpa using Finset.card_le_card hlo : k ≤ (picked p).card)
    have hcu : ((picked p).card : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast (by simpa using Finset.card_le_card hhi : (picked p).card ≤ k + 1)
    dsimp [t] at hkt htk
    dsimp [g]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_218554.main := by
  classical
  intro retract sep X Y _ _ _ _ _ _ _ _ f hb hf
  cases isEmpty_or_nonempty (X × Y) with
  | inl hempty =>
    let _ : IsEmpty (X × Y) := hempty
    exact ⟨fun _ => 0, ⟨fun _ => continuous_const, fun _ => continuous_const⟩,
      (countable_singleton 0).mono range_const_subset,
      0, zero_lt_one, fun p => isEmptyElim p⟩
  | inr hnonempty =>
    obtain ⟨⟨x, y⟩⟩ := hnonempty
    let _ : Nonempty X := ⟨x⟩
    let _ : Nonempty Y := ⟨y⟩
    obtain ⟨ex, rx, hex, hrx, hlx⟩ := retract X
    obtain ⟨ey, ry, hey, hry, hly⟩ := retract Y
    let F (p : (ℕ → Bool) × (ℕ → Bool)) := f (rx p.1, ry p.2)
    have hF : SeparatelyContinuous F :=
      ⟨fun x => (hf.1 (rx x)).comp hry, fun y => (hf.2 (ry y)).comp hrx⟩
    obtain ⟨G, hG, hrange, herr⟩ := approximate sep F (hb.subset (by
      rintro _ ⟨p, rfl⟩
      exact mem_range_self (rx p.1, ry p.2))) hF
    let g (p : X × Y) := G (ex p.1, ey p.2)
    refine ⟨g, ⟨fun x => (hG.1 (ex x)).comp hey, fun y => (hG.2 (ey y)).comp hex⟩,
      hrange.countable.mono (by rintro _ ⟨p, rfl⟩; exact mem_range_self (ex p.1, ey p.2)),
      1 / 2, by norm_num, fun p => ?_⟩
    have h := herr (ex p.1, ey p.2)
    change |f (rx (ex p.1), ry (ey p.2)) - G (ex p.1, ey p.2)| ≤ 1 / 2 at h
    rw [hlx p.1, hly p.2] at h
    exact h

end OMA.R_mo_218554_R1
