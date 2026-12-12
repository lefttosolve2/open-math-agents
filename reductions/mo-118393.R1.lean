import OMAStatements.S_mo_118393

-- Reduction mo-118393.R1 of Does the $n$-gonal billiards conjecture follow from the $m$-gonal conjecture when $m>n$?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_118393_R1

open OMA.S_mo_118393
open scoped RealInnerProductSpace

/-- One can cut off a vertex with an arbitrarily short new edge. Each retained edge
is a positively oriented subsegment of its original edge. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ v : ZMod n → Pl, IsConvexPolygonVertices v →
    ∀ ε : ℝ, 0 < ε →
      ∃ (w : ZMod (n + 1) → Pl) (e : ZMod n ↪ ZMod (n + 1)),
        IsConvexPolygonVertices w ∧
        (∀ j, j ∉ Set.range e → ‖w (j + 1) - w j‖ < ε) ∧
        (∀ i x, OnEdgeInterior w (e i) x →
          OnEdgeInterior v i x ∧ ∀ j, OnEdgeInterior v j x → j = i) ∧
        ∀ i, ∃ a : ℝ, 0 < a ∧ w (e i + 1) - w (e i) = a • (v (i + 1) - v i)

/-- If every larger polygon has a periodic orbit, a sequence of shrinking cuts
contains a truncation with a periodic orbit on the retained edges. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → NGonalBilliardsConjecture (n + 1) →
    ∀ (v : ZMod n → Pl) (w : ℕ → ZMod (n + 1) → Pl)
      (e : ℕ → ZMod n ↪ ZMod (n + 1)),
      IsConvexPolygonVertices v → (∀ k, IsConvexPolygonVertices (w k)) →
      (∀ k j, j ∉ Set.range (e k) → ‖w k (j + 1) - w k j‖ < 1 / ((k : ℝ) + 1)) →
      (∀ k i x, OnEdgeInterior (w k) (e k i) x → OnEdgeInterior v i x) →
      ∃ (k m : ℕ) (q : ℕ → Pl), IsPeriodicBilliardTrajectory (w k) m q ∧
        ∀ j, ∃ i, OnEdgeInterior (w k) (e k i) (q j)

section

private theorem reflectAcross_smul (d u : Pl) (a : ℝ) (ha : 0 < a) :
    reflectAcross (a • d) u = reflectAcross d u := by
  by_cases hd : ⟪d, d⟫ = 0
  · rw [real_inner_self_eq_norm_sq] at hd
    have hd0 : d = 0 := norm_eq_zero.mp (by nlinarith)
    simp [hd0, reflectAcross]
  · simp only [reflectAcross, real_inner_smul_left, real_inner_smul_right, smul_smul]
    apply congrArg (fun c : ℝ => c • d - u)
    field_simp [ne_of_gt ha, hd]
    <;> ring

private theorem predecessor (hcut : H1) (havoid : H2) {n : ℕ} (hn : 3 ≤ n) :
    NGonalBilliardsConjecture (n + 1) → NGonalBilliardsConjecture n := by
  intro hlarge v hv
  have cuts (k : ℕ) := hcut n hn v hv (1 / ((k : ℝ) + 1)) (by positivity)
  choose w e hw hshort hmem hdir using cuts
  obtain ⟨k, m, q, hq, hretained⟩ :=
    havoid n hn hlarge v w e hv hw hshort (fun k i x hx => (hmem k i x hx).1)
  refine ⟨m, q, ⟨hq.hm, hq.periodic, ?_, ?_, ?_⟩⟩
  · intro j
    obtain ⟨i, hi⟩ := hretained j
    exact ⟨i, (hmem k i _ hi).1⟩
  · intro j i hi hj
    obtain ⟨s, hs⟩ := hretained j
    obtain ⟨t, ht⟩ := hretained (j + 1)
    have his := (hmem k s _ hs).2 i hi
    have hit := (hmem k t _ ht).2 i hj
    subst s
    subst t
    exact hq.noSameEdge j (e k i) hs ht
  · intro j i hi
    obtain ⟨s, hs⟩ := hretained (j + 1)
    have his := (hmem k s _ hs).2 i hi
    subst s
    obtain ⟨a, ha, hd⟩ := hdir k i
    have law := hq.reflection j (e k i) hs
    dsimp only at law ⊢
    rwa [hd, reflectAcross_smul _ _ _ ha] at law

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_118393.main := by
  intro hcut havoid n m hn hnm hm
  have decrease (k : ℕ) : ∀ n, 3 ≤ n →
      NGonalBilliardsConjecture (n + k) → NGonalBilliardsConjecture n := by
    induction k with
    | zero =>
      intro i _ h
      simpa only [Nat.add_zero] using h
    | succ k ih =>
      intro i hi hlarge
      apply ih i hi
      apply predecessor hcut havoid (by omega : 3 ≤ i + k)
      simpa only [Nat.add_succ] using hlarge
  apply decrease (m - n) n hn
  rwa [show n + (m - n) = m by omega]

end OMA.R_mo_118393_R1
