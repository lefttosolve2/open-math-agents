import OMAStatements.S_mo_382334

/-!
The lower bound reduces to integer drawings whose edge separation can be checked by
signed determinants. For the upper bound, the positive and negative subgraphs have
disjoint edge sets, each is triangle-free, and edges in each subgraph do not cross.
The exceptional small-order upper bounds and the uniform two-subgraph bound are separate.
-/

namespace OMA.R_mo_382334_R1

open OMA.S_mo_382334

private theorem det_affine (p q r s : Point) (a b : ℝ) (h : a + b = 1) :
    (q.1 - p.1) * ((a • r + b • s).2 - p.2) - (q.2 - p.2) * ((a • r + b • s).1 - p.1) =
      a * ((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)) +
      b * ((q.1 - p.1) * (s.2 - p.2) - (q.2 - p.2) * (s.1 - p.1)) := by
  change (q.1 - p.1) * (a * r.2 + b * s.2 - p.2) -
    (q.2 - p.2) * (a * r.1 + b * s.1 - p.1) = _
  rw [show b = 1 - a by linarith]
  ring

private theorem line_det_zero {p q x : Point} (hx : x ∈ openSegment ℝ p q) :
    (q.1 - p.1) * (x.2 - p.2) - (q.2 - p.2) * (x.1 - p.1) = 0 := by
  obtain ⟨a, b, _, _, hab, rfl⟩ := hx
  rw [det_affine p q p q a b hab]
  ring

private theorem separated {p q r s : Point}
    (h : let u := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)
         let v := (q.1 - p.1) * (s.2 - p.2) - (q.2 - p.2) * (s.1 - p.1)
         0 ≤ u * v ∧ (u ≠ 0 ∨ v ≠ 0)) :
    Disjoint (openSegment ℝ p q) (openSegment ℝ r s) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  have he := line_det_zero hx
  rw [det_affine p q r s a b hab] at he
  dsimp only at h
  generalize (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) = u at h he
  generalize (q.1 - p.1) * (s.2 - p.2) - (q.2 - p.2) * (s.1 - p.1) = v at h he
  have hz : b * v = -(a * u) := by linarith
  have hn : u * (b * v) ≥ 0 := by
    rw [show u * (b * v) = b * (u * v) by ring]
    exact mul_nonneg hb.le h.1
  rw [hz] at hn
  have hu : u = 0 := by
    by_contra hne
    have hh := mul_pos ha (sq_pos_of_ne_zero hne)
    nlinarith only [hh, hn]
  have hv : v = 0 := by
    rw [hu, mul_zero, neg_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left hb.ne'
  exact h.2.elim (fun hne => hne hu) (fun hne => hne hv)

private theorem slope_swap (p q : Point) : slopeProduct q p = slopeProduct p q := by
  unfold slopeProduct
  ring

/-- Integer-coordinate drawings with a signed-determinant certificate attain the proposed count. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ (G : SimpleGraph (Fin n)) (p : Fin n → ℤ × ℤ),
    let s := fun i j => ((p j).1 - (p i).1) * ((p j).2 - (p i).2)
    let d := fun i j k => ((p j).1 - (p i).1) * ((p k).2 - (p i).2) -
      ((p j).2 - (p i).2) * ((p k).1 - (p i).1)
    let sep := fun i j k l => 0 ≤ d i j k * d i j l ∧ (d i j k ≠ 0 ∨ d i j l ≠ 0)
    G.edgeSet.ncard = proposedMaximum n ∧ Function.Injective p ∧
    (∀ i j, G.Adj i j → s i j ≠ 0) ∧
    (∀ i j k, G.Adj i j → k ≠ i → k ≠ j → d i j k ≠ 0) ∧
    (∀ i j k l, G.Adj i j → G.Adj k l →
      (i ≠ k ∨ j ≠ l) → (i ≠ l ∨ j ≠ k) → 0 < s i j * s k l →
      sep i j k l ∨ sep k l i j) ∧
    (∀ i j k, G.Adj i j → G.Adj j k → G.Adj k i →
      ¬ (0 < s i j * s j k ∧ 0 < s i j * s k i))

/-- Upper bounds for the eight-vertex-and-smaller exceptional orders. -/
def H2 : Prop :=
  ∀ (n : ℕ), n ≤ 8 → ∀ (G : SimpleGraph (Fin n)) (p : Fin n → Point),
    admissible G p → G.edgeSet.ncard ≤ proposedMaximum n

/-- Large-order bound for two triangle-free plane graphs with opposite slope signs. -/
def H3 : Prop :=
  ∀ (n : ℕ), 9 ≤ n → ∀ (p : Fin n → Point) (G H : SimpleGraph (Fin n)),
    Function.Injective p →
    (∀ i j, G.Adj i j → 0 < slopeProduct (p i) (p j)) →
    (∀ i j, H.Adj i j → slopeProduct (p i) (p j) < 0) →
    (∀ i j k, (G.Adj i j ∨ H.Adj i j) → k ≠ i → k ≠ j →
      p k ∉ openSegment ℝ (p i) (p j)) →
    (∀ K : SimpleGraph (Fin n), K = G ∨ K = H →
      (∀ i j k, K.Adj i j → K.Adj j k → ¬ K.Adj k i) ∧
      (∀ i j k l, K.Adj i j → K.Adj k l →
        (i ≠ k ∨ j ≠ l) → (i ≠ l ∨ j ≠ k) →
        Disjoint (openSegment ℝ (p i) (p j)) (openSegment ℝ (p k) (p l)))) →
    G.edgeSet.ncard + H.edgeSet.ncard ≤ 4 * n - 11

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_382334.main := by
  intro hconstruct hsmall hlarge n
  have attainment : proposedMaximum n ∈ edgeCounts n := by
    obtain ⟨G, p, hcount, hinj, hsign, hvertex, hcross, htri⟩ := hconstruct n
    let q (i : Fin n) : Point := ((p i).1, (p i).2)
    let s (i j : Fin n) : ℤ := ((p j).1 - (p i).1) * ((p j).2 - (p i).2)
    let d (i j k : Fin n) : ℤ := ((p j).1 - (p i).1) * ((p k).2 - (p i).2) -
      ((p j).2 - (p i).2) * ((p k).1 - (p i).1)
    have castSlope (i j : Fin n) : slopeProduct (q i) (q j) = (s i j : ℝ) := by
      simp [slopeProduct, q, s]
    have castDet (i j k : Fin n) :
        ((q j).1 - (q i).1) * ((q k).2 - (q i).2) -
          ((q j).2 - (q i).2) * ((q k).1 - (q i).1) = (d i j k : ℝ) := by
      simp [q, d]
    have sep_cert (i j k l : Fin n)
        (h : 0 ≤ d i j k * d i j l ∧ (d i j k ≠ 0 ∨ d i j l ≠ 0)) :
        Disjoint (openSegment ℝ (q i) (q j)) (openSegment ℝ (q k) (q l)) := by
      apply separated
      dsimp only
      rw [castDet, castDet]
      exact_mod_cast h
    refine ⟨G, q, ⟨?_, ?_, ?_, ?_, ?_⟩, hcount⟩
    · intro i j h
      apply hinj
      apply Prod.ext
      · have hh := congrArg Prod.fst h
        change ((p i).1 : ℝ) = ((p j).1 : ℝ) at hh
        exact_mod_cast hh
      · have hh := congrArg Prod.snd h
        change ((p i).2 : ℝ) = ((p j).2 : ℝ) at hh
        exact_mod_cast hh
    · intro i j hij
      rw [castSlope]
      exact_mod_cast (hsign i j hij : s i j ≠ 0)
    · intro i j k hij hki hkj hk
      have hz := line_det_zero hk
      rw [castDet] at hz
      exact (hvertex i j k hij hki hkj : d i j k ≠ 0) (by exact_mod_cast hz)
    · intro i j k l hij hkl hne hne' hc
      unfold sameSlopeSign at hc
      rw [castSlope, castSlope] at hc
      rcases hcross i j k l hij hkl hne hne' (by exact_mod_cast hc) with h | h
      · exact sep_cert i j k l h
      · exact (sep_cert k l i j h).symm
    · intro i j k hij hjk hki hc
      simp only [sameSlopeSign, castSlope] at hc
      exact htri i j k hij hjk hki (by exact_mod_cast hc)
  refine ⟨attainment, ?_⟩
  intro m hm
  obtain ⟨K, p, hK, rfl⟩ := hm
  by_cases hn : n ≤ 8
  · exact hsmall n hn K p hK
  obtain ⟨hinj, hnz, hvertex, hcross, htri⟩ := hK
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => K.Adj i j ∧ 0 < slopeProduct (p i) (p j)
      symm := ⟨fun i j h => ⟨h.1.symm, by rw [slope_swap]; exact h.2⟩⟩
      loopless := ⟨fun i h => K.loopless.irrefl i h.1⟩ }
  let H : SimpleGraph (Fin n) :=
    { Adj := fun i j => K.Adj i j ∧ slopeProduct (p i) (p j) < 0
      symm := ⟨fun i j h => ⟨h.1.symm, by rw [slope_swap]; exact h.2⟩⟩
      loopless := ⟨fun i h => K.loopless.irrefl i h.1⟩ }
  have hsup : K = G ⊔ H := by
    ext i j
    change K.Adj i j ↔ (K.Adj i j ∧ 0 < slopeProduct (p i) (p j)) ∨
      (K.Adj i j ∧ slopeProduct (p i) (p j) < 0)
    constructor
    · intro h
      exact (lt_or_gt_of_ne (hnz i j h)).elim (fun hneg => Or.inr ⟨h, hneg⟩)
        (fun hpos => Or.inl ⟨h, hpos⟩)
    · exact fun h => h.elim And.left And.left
  have hdis : Disjoint G.edgeSet H.edgeSet := by
    rw [Set.disjoint_left]
    intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro hg hh
      rw [SimpleGraph.mem_edgeSet] at hg hh
      exact (not_lt_of_gt hg.2) hh.2
  have hcount : K.edgeSet.ncard = G.edgeSet.ncard + H.edgeSet.ncard := by
    rw [hsup, SimpleGraph.edgeSet_sup, Set.ncard_union_eq hdis]
  have hbound := hlarge n (by omega) p G H hinj (fun _ _ h => h.2) (fun _ _ h => h.2)
    (fun i j k h => hvertex i j k (h.elim And.left And.left)) (by
      intro L hL
      rcases hL with rfl | rfl
      · exact ⟨fun i j k h₁ h₂ h₃ => htri i j k h₁.1 h₂.1 h₃.1
          ⟨mul_pos h₁.2 h₂.2, mul_pos h₁.2 h₃.2⟩,
          fun i j k l h₁ h₂ h₃ h₄ => hcross i j k l h₁.1 h₂.1 h₃ h₄ (mul_pos h₁.2 h₂.2)⟩
      · exact ⟨fun i j k h₁ h₂ h₃ => htri i j k h₁.1 h₂.1 h₃.1
          ⟨mul_pos_of_neg_of_neg h₁.2 h₂.2, mul_pos_of_neg_of_neg h₁.2 h₃.2⟩,
          fun i j k l h₁ h₂ h₃ h₄ => hcross i j k l h₁.1 h₂.1 h₃ h₄
            (mul_pos_of_neg_of_neg h₁.2 h₂.2)⟩)
  have hp : proposedMaximum n = 4 * n - 11 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    rfl
  rw [hp, hcount]
  exact hbound

end OMA.R_mo_382334_R1
