import OMAStatements.S_mo_458327

open OMA.S_mo_458327

-- ============================================================
-- Part 1: Simply connected surfaces have chi(O_S) >= 1
-- ============================================================

private theorem part1_surface :
    forall h01 h02 : Nat, h01 = 0 -> surfaceChi h01 h02 >= 1 /\ surfaceChi h01 h02 ≠ 0 := by
  intro h01 h02 h0
  unfold surfaceChi
  omega

-- ============================================================
-- Part 2: Unweighted P^4 hypersurfaces
-- ============================================================

private theorem choose4_ge_five (m : Nat) (hm : m >= 5) : choose4 m >= 5 := by
  unfold choose4
  have h1 : (m : Int) >= 5 := by omega
  have h2 : (m : Int) - 1 >= 4 := by omega
  have h3 : (m : Int) - 2 >= 3 := by omega
  have h4 : (m : Int) - 3 >= 2 := by omega
  have h12 : (m : Int) * ((m : Int) - 1) >= 20 := by
    have := Int.mul_le_mul h1 h2 (by omega) (by omega)
    omega
  have h123 : (m : Int) * ((m : Int) - 1) * ((m : Int) - 2) >= 60 := by
    have := Int.mul_le_mul h12 h3 (by omega) (by omega)
    omega
  have h1234 : (m : Int) * ((m : Int) - 1) * ((m : Int) - 2) * ((m : Int) - 3) >= 120 := by
    have := Int.mul_le_mul h123 h4 (by omega) (by omega)
    omega
  omega

private theorem part2_unweighted_p4 :
    p4HypersurfaceChi 5 = 0 /\ forall d : Nat, d >= 6 -> p4HypersurfaceChi d <= -4 := by
  constructor
  · decide
  · intro d hd
    unfold p4HypersurfaceChi
    have hc : choose4 (d - 1) >= 5 := choose4_ge_five (d - 1) (by omega)
    omega

-- ============================================================
-- Part 3: General Hilbert-series theorem for P(a0, a1, a2, a3, a4)
-- ============================================================

private def coeffPrev (p : IntPoly) (d : Nat) : Int :=
  if d = 0 then 0 else p (d - 1)

private structure PolyDegData (p : IntPoly) (d : Nat) (c0 top sub : Int) : Prop where
  val0 : p 0 = c0
  vanish : forall k : Nat, k > d -> p k = 0
  top_eq : p d = top
  sub_eq : coeffPrev p d = sub

private theorem polyOne_data : PolyDegData polyOne 0 1 1 0 := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  intro k hk
  unfold polyOne
  have hne : ¬ (k = 0) := by omega
  simp only [hne, ↓reduceIte]

private theorem polyMulOneMinus_data {p : IntPoly} {d : Nat} {c0 top sub : Int}
    (hp : PolyDegData p d c0 top sub) (a : Nat) (ha : a >= 1) :
    PolyDegData (polyMulOneMinus p a) (d + a) c0 (-top)
      ((if a = 1 then top else 0) - sub) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold polyMulOneMinus
    have hlt : 0 < a := by omega
    simp only [hlt, ↓reduceIte]
    exact hp.val0
  · intro k hk
    unfold polyMulOneMinus
    have hnotlt : ¬ (k < a) := by omega
    simp only [hnotlt, ↓reduceIte]
    rw [hp.vanish k (by omega), hp.vanish (k - a) (by omega)]
    rfl
  · unfold polyMulOneMinus
    have hnotlt : ¬ (d + a < a) := by omega
    simp only [hnotlt, ↓reduceIte]
    have hsub : d + a - a = d := by omega
    rw [hp.vanish (d + a) (by omega), hsub, hp.top_eq]
    omega
  · unfold coeffPrev polyMulOneMinus
    have hne : ¬ (d + a = 0) := by omega
    simp only [hne, ↓reduceIte]
    by_cases ha1 : a = 1
    · subst ha1
      have hda : d + 1 - 1 = d := by omega
      rw [hda]
      by_cases hd0 : d = 0
      · subst hd0
        have h0lt : (0 : Nat) < 1 := by omega
        simp only [h0lt, ↓reduceIte]
        have hsub0 : sub = 0 := by
          have := hp.sub_eq
          unfold coeffPrev at this
          simp only [↓reduceIte] at this
          exact this.symm
        rw [hp.top_eq, hsub0]
        omega
      · have hnotlt : ¬ (d < 1) := by omega
        simp only [hnotlt, ↓reduceIte]
        have hprev : p (d - 1) = sub := by
          have := hp.sub_eq
          unfold coeffPrev at this
          simp only [hd0, ↓reduceIte] at this
          exact this
        rw [hp.top_eq, hprev]
    · simp only [ha1, ↓reduceIte]
      by_cases hd0 : d = 0
      · subst hd0
        have hlt : 0 + a - 1 < a := by omega
        simp only [hlt, ↓reduceIte]
        have hsub0 : sub = 0 := by
          have := hp.sub_eq
          unfold coeffPrev at this
          simp only [↓reduceIte] at this
          exact this.symm
        rw [hp.vanish (0 + a - 1) (by omega), hsub0]
        rfl
      · have hnotlt : ¬ (d + a - 1 < a) := by omega
        simp only [hnotlt, ↓reduceIte]
        have hidx : d + a - 1 - a = d - 1 := by omega
        have hprev : p (d - 1) = sub := by
          have := hp.sub_eq
          unfold coeffPrev at this
          simp only [hd0, ↓reduceIte] at this
          exact this
        rw [hp.vanish (d + a - 1) (by omega), hidx, hprev]

private theorem part3_hilbert_chi :
    forall a : Fin 5 -> Nat, (forall i : Fin 5, a i >= 1) ->
      weightDenom a 0 = 1 /\
      (forall k : Nat, k >= weightSum a -> remainderNum a k = 0) /\
      remainderNum a 0 = 1 - (countWeightOne a : Int) := by
  intro a ha
  have h0 := polyMulOneMinus_data polyOne_data (a 0) (ha 0)
  have h1 := polyMulOneMinus_data h0 (a 1) (ha 1)
  have h2 := polyMulOneMinus_data h1 (a 2) (ha 2)
  have h3 := polyMulOneMinus_data h2 (a 3) (ha 3)
  have h4 := polyMulOneMinus_data h3 (a 4) (ha 4)
  have hdeg : 0 + a 0 + a 1 + a 2 + a 3 + a 4 = weightSum a := by
    unfold weightSum
    omega
  have hD0 : weightDenom a 0 = 1 := h4.val0
  have hDvanish : forall k : Nat, k > weightSum a -> weightDenom a k = 0 := by
    intro k hk
    exact h4.vanish k (by omega)
  have hDtop : weightDenom a (weightSum a) = -1 := by
    unfold weightDenom
    have := h4.top_eq
    rw [hdeg] at this
    rw [this]
    rfl
  have hDsub : weightDenom a (weightSum a - 1) = (countWeightOne a : Int) := by
    have hs_pos : ¬ (weightSum a = 0) := by
      unfold weightSum
      have := ha 0
      omega
    unfold weightDenom
    have := h4.sub_eq
    rw [hdeg] at this
    unfold coeffPrev at this
    simp only [hs_pos, ↓reduceIte] at this
    rw [this]
    unfold countWeightOne
    by_cases c0 : a 0 = 1 <;> by_cases c1 : a 1 = 1 <;>
      by_cases c2 : a 2 = 1 <;> by_cases c3 : a 3 = 1 <;>
      by_cases c4 : a 4 = 1 <;> simp [c0, c1, c2, c3, c4]
  refine ⟨hD0, ?_, ?_⟩
  · intro k hk
    unfold remainderNum oneMinusXPow polyMulXPlusC
    have hs_pos : weightSum a >= 5 := by
      unfold weightSum
      have := ha 0; have := ha 1; have := ha 2; have := ha 3; have := ha 4
      omega
    have hk0 : ¬ (k = 0) := by omega
    simp only [hk0, ↓reduceIte]
    by_cases hks : k = weightSum a
    · subst hks
      have hne : ¬ (weightSum a = weightSum a + 1) := by omega
      simp only [hne, ↓reduceIte]
      rw [hDsub, hDtop]
      omega
    · by_cases hks1 : k = weightSum a + 1
      · subst hks1
        simp only [↓reduceIte]
        have hkm1 : weightSum a + 1 - 1 = weightSum a := by omega
        rw [hkm1, hDtop, hDvanish (weightSum a + 1) (by omega)]
        omega
      · have hne : ¬ (k = weightSum a + 1) := hks1
        simp only [hne, ↓reduceIte]
        rw [hDvanish (k - 1) (by omega), hDvanish k (by omega)]
        omega
  · unfold remainderNum oneMinusXPow polyMulXPlusC
    have hs_pos : ¬ (0 = weightSum a + 1) := by omega
    simp only [↓reduceIte, hs_pos]
    rw [hD0]
    omega

-- ============================================================
-- Part 4: Concrete Iano-Fletcher threefold H_12 in P(1,2,2,3,3)
-- ============================================================

private theorem int_pow_eq_zero {z : Int} {n : Nat} (h : z ^ n = 0) : z = 0 := by
  induction n with
  | zero =>
    simp at h
  | succ k ih =>
    rw [Int.pow_succ] at h
    rcases Int.mul_eq_zero.mp h with h1 | h2
    · exact ih h1
    · exact h2

private theorem part4_fletcher :
    IsWellFormedWeights fletcherWeights /\
    fletcherDeg = weightSum fletcherWeights + 1 /\
    (forall i : Fin 5, fletcherDeg % fletcherWeights i = 0) /\
    (forall x : Fin 5 -> Int,
      (12 * (x 0) ^ 11 = 0 /\ 6 * (x 1) ^ 5 = 0 /\ 6 * (x 2) ^ 5 = 0 /\
       4 * (x 3) ^ 3 = 0 /\ 4 * (x 4) ^ 3 = 0) -> forall i : Fin 5, x i = 0) /\
    IsTerminalCyclicQuotient 2 1 1 1 /\
    IsTerminalCyclicQuotient 3 1 2 2 /\
    countWeightOne fletcherWeights = 1 /\
    remainderNum fletcherWeights 0 = 0 := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro i
    match i with
    | ⟨0, _⟩ => dsimp only [fletcherDeg, fletcherWeights]
    | ⟨1, _⟩ => dsimp only [fletcherDeg, fletcherWeights]
    | ⟨2, _⟩ => dsimp only [fletcherDeg, fletcherWeights]
    | ⟨3, _⟩ => dsimp only [fletcherDeg, fletcherWeights]
    | ⟨4, _⟩ => dsimp only [fletcherDeg, fletcherWeights]
  · intro x ⟨h0, h1, h2, h3, h4⟩ i
    have hx0 : x 0 = 0 := int_pow_eq_zero (by omega : (x 0) ^ 11 = 0)
    have hx1 : x 1 = 0 := int_pow_eq_zero (by omega : (x 1) ^ 5 = 0)
    have hx2 : x 2 = 0 := int_pow_eq_zero (by omega : (x 2) ^ 5 = 0)
    have hx3 : x 3 = 0 := int_pow_eq_zero (by omega : (x 3) ^ 3 = 0)
    have hx4 : x 4 = 0 := int_pow_eq_zero (by omega : (x 4) ^ 3 = 0)
    match i with
    | ⟨0, _⟩ => exact hx0
    | ⟨1, _⟩ => exact hx1
    | ⟨2, _⟩ => exact hx2
    | ⟨3, _⟩ => exact hx3
    | ⟨4, _⟩ => exact hx4
  · refine ⟨by omega, ?_⟩
    intro k hk1 hk2
    have hk : k = 1 := by omega
    subst hk
    omega
  · refine ⟨by omega, ?_⟩
    intro k hk1 hk2
    have hk : k = 1 \/ k = 2 := by omega
    rcases hk with rfl | rfl <;> omega
  · have hpos : forall i : Fin 5, fletcherWeights i >= 1 := by
      intro i
      match i with
      | ⟨0, _⟩ => dsimp only [fletcherWeights]; omega
      | ⟨1, _⟩ => dsimp only [fletcherWeights]; omega
      | ⟨2, _⟩ => dsimp only [fletcherWeights]; omega
      | ⟨3, _⟩ => dsimp only [fletcherWeights]; omega
      | ⟨4, _⟩ => dsimp only [fletcherWeights]; omega
    have hchi := (part3_hilbert_chi fletcherWeights hpos).2.2
    rw [hchi]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_458327.main :=
  ⟨part1_surface, part2_unweighted_p4, part3_hilbert_chi, part4_fletcher⟩
