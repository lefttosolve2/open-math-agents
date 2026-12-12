import OMAReductions.R_mo_478719_R2

-- Credit: @bigdegenenergy
open scoped BigOperators Cardinal
open OMA.S_mo_478719 (win guarantees)

/-- Predict all points whose enumeration index is at most the observed index. -/
private theorem half_achievable {X : Type} (e : X ≃ ℕ) :
    (1 / 2 : ℝ) ∈ guarantees X 1 := by
  classical
  let g : List X → Finset X := fun l =>
    match l with
    | [] => ∅
    | x :: _ => (Finset.range (e x + 1)).map e.symm.toEmbedding
  refine ⟨g, ?_⟩
  intro s w hw hmass
  let a : X → X → ℝ := fun x y => if e y ≤ e x then w x * w y else 0
  have hwin : win s w g 1 [] = ∑ x ∈ s, ∑ y ∈ s, a x y := by
    simp only [win, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    have hmem : y ∈ g [x] ↔ e y ≤ e x := by
      simp [g, Finset.mem_map_equiv]
    by_cases h : e y ≤ e x <;> simp [a, hmem, h]
  have hpair (x y : X) (hx : x ∈ s) (hy : y ∈ s) :
      w x * w y ≤ a x y + a y x := by
    have hnonneg : 0 ≤ w x * w y := mul_nonneg (hw x hx) (hw y hy)
    rcases le_total (e y) (e x) with h | h
    · by_cases h' : e x ≤ e y
      · simp only [a, if_pos h, if_pos h', mul_comm (w y) (w x)]
        linarith
      · simp [a, h, h']
    · by_cases h' : e y ≤ e x
      · simp only [a, if_pos h, if_pos h', mul_comm (w y) (w x)]
        linarith
      · simp [a, h, h', mul_comm]
  have hsum := Finset.sum_le_sum (s := s) fun x hx =>
    Finset.sum_le_sum (s := s) fun y hy => hpair x y hx hy
  have hswap : (∑ x ∈ s, ∑ y ∈ s, a y x) = ∑ x ∈ s, ∑ y ∈ s, a x y :=
    Finset.sum_comm
  simp only [← Finset.mul_sum, hmass, mul_one, Finset.sum_add_distrib, hswap, ← hwin] at hsum
  linarith

private noncomputable def pairScore {X : Type} (g : List X → Finset X) (x y : X) : ℝ := by
  classical
  exact if y ∈ g [x] then 1 else 0

/-- Adding a point outside all previous predictions contributes at most one row. -/
private theorem sparse_pairs {X : Type} [Infinite X] (g : List X → Finset X) (m : ℕ) :
    ∃ s : Finset X, s.card = m ∧
      (∑ x ∈ s, ∑ y ∈ s, pairScore g x y) ≤ (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  classical
  let a := pairScore g
  change ∃ s : Finset X, s.card = m ∧
    (∑ x ∈ s, ∑ y ∈ s, a x y) ≤ (m : ℝ) * ((m : ℝ) + 1) / 2
  induction m with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨s, hs, hcount⟩ := ih
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (s ∪ s.biUnion (fun x => g [x]))
    have hzs : z ∉ s := fun h => hz (Finset.mem_union.mpr (Or.inl h))
    have hcard : (insert z s).card = m + 1 := by
      rw [Finset.card_insert_of_notMem hzs, hs]
    have hrow : (∑ y ∈ insert z s, a z y) ≤ (m : ℝ) + 1 := calc
      _ ≤ ∑ _y ∈ insert z s, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro y _
        by_cases h : y ∈ g [z] <;> simp [a, pairScore, h]
      _ = _ := by simp [hcard]
    have hold : (∑ x ∈ s, ∑ y ∈ insert z s, a x y) = ∑ x ∈ s, ∑ y ∈ s, a x y := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hmiss : z ∉ g [x] := fun h =>
        hz (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)))
      have hzero : a x z = 0 := by simp [a, pairScore, hmiss]
      rw [Finset.sum_insert hzs, hzero, zero_add]
    refine ⟨insert z s, hcard, ?_⟩
    rw [Finset.sum_insert hzs, hold, Nat.cast_succ]
    linarith only [add_le_add hrow hcount]

/-- Uniform distributions on large sparse supports give the matching upper bound. -/
private theorem half_upper {X : Type} [Infinite X] :
    (1 / 2 : ℝ) ∈ upperBounds (guarantees X 1) := by
  classical
  intro p hp
  rcases hp with ⟨g, hg⟩
  by_contra! hlarge
  have hd : 0 < 2 * p - 1 := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * p - 1))
  have hmpos : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hstrict : 1 < (m : ℝ) * (2 * p - 1) := (div_lt_iff₀ hd).mp hm
  obtain ⟨s, hs, hcount⟩ := sparse_pairs g m
  let c : ℝ := 1 / (m : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hnorm : (∑ _x ∈ s, c) = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul, hs, c]
    field_simp [hmpos.ne']
  have hpwin := hg s (fun _ => c) (fun _ _ => hc) hnorm
  have hscale : win s (fun _ => c) g 1 [] =
      c * c * (∑ x ∈ s, ∑ y ∈ s, pairScore g x y) := by
    simp only [win, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    by_cases h : y ∈ g [x] <;> simp [pairScore, h]
  have hbound : win s (fun _ => c) g 1 [] ≤ ((m : ℝ) + 1) / (2 * (m : ℝ)) := by
    rw [hscale]
    calc
      _ ≤ c * c * ((m : ℝ) * ((m : ℝ) + 1) / 2) :=
        mul_le_mul_of_nonneg_left hcount (mul_nonneg hc hc)
      _ = ((m : ℝ) + 1) / (2 * (m : ℝ)) := by
        dsimp [c]
        field_simp [hmpos.ne'] <;> ring
  have hweak := (le_div_iff₀ (show 0 < 2 * (m : ℝ) by positivity)).mp (hpwin.trans hbound)
  linarith only [hweak, hstrict]

theorem OMA.solution : OMA.R_mo_478719_R2.H1 := by
  intro X hX
  have hmk : Cardinal.mk X = Cardinal.mk ℕ := by
    simpa only [Cardinal.mk_nat, Nat.cast_zero, Cardinal.aleph_zero] using hX
  obtain ⟨e⟩ := Cardinal.eq.mp hmk
  let _ : Infinite X := Infinite.of_injective e.symm e.symm.injective
  exact ⟨half_upper, fun _ hb => hb (half_achievable e)⟩
