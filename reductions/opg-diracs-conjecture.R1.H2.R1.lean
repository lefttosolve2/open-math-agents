import OMAReductions.R_opg_diracs_conjecture_R1

-- Reduction opg-diracs-conjecture.R1.H2.R1 of step opg-diracs-conjecture.R1.H2
-- Credit: @para1lel

/-!
An external point sees distinct lines to the points on a fixed line. At a point
with at most one exceptional line, the other lines contribute at most two
additional points apiece. These counts remove the half-rich-line case and,
among configurations with at most four points per line, the points incident
with at most one four-point line.
-/
namespace OMA.R_opg_diracs_conjecture_R1_H2_R1

open OMA.S_opg_diracs_conjecture

private theorem lines_image (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) :
    (fun q => affineSpan ℝ {p, q}) '' ((P : Set _) \ {p}) =
      {L | ∃ q ∈ P, q ≠ p ∧ L = affineSpan ℝ {p, q}} := by
  ext L
  constructor
  · rintro ⟨q, ⟨hq, hne⟩, rfl⟩
    exact ⟨q, hq, hne, rfl⟩
  · rintro ⟨q, hq, hne, rfl⟩
    exact ⟨q, ⟨hq, hne⟩, rfl⟩

private theorem external_point_bound {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))))
    (a b : EuclideanSpace ℝ (Fin 2)) :
    ∃ p ∈ P, ((P : Set _) ∩ (affineSpan ℝ {a, b}).carrier).ncard ≤ linesThrough P p := by
  classical
  let L := affineSpan ℝ {a, b}
  have hout : ∃ p ∈ P, p ∉ L := by
    by_contra! hall
    apply hP
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b -ᵥ a, fun x hx => ?_⟩
    obtain ⟨c, hc⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hall x hx)
    exact ⟨c, by simpa only [AffineMap.lineMap_apply] using hc.symm⟩
  obtain ⟨p, hp, hpL⟩ := hout
  refine ⟨p, hp, ?_⟩
  rw [linesThrough, ← lines_image]
  apply Set.ncard_le_ncard_of_injOn (fun q => affineSpan ℝ {p, q})
  · intro q hq
    exact ⟨q, ⟨hq.1, fun he => hpL (he ▸ hq.2)⟩, rfl⟩
  · intro q hq r hr he
    change affineSpan ℝ {p, q} = affineSpan ℝ {p, r} at he
    by_contra hne
    have hr' : r ∈ affineSpan ℝ {p, q} := by
      rw [he]
      exact right_mem_affineSpan_pair ℝ p r
    have he₁ : affineSpan ℝ {q, r} = affineSpan ℝ {a, b} :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hq.2 hr.2 hne
    have he₂ := affineSpan_pair_eq_of_mem_of_mem_of_ne
      (right_mem_affineSpan_pair ℝ p q) hr' hne
    apply hpL
    change p ∈ affineSpan ℝ {a, b}
    rw [← he₁, he₂]
    exact left_mem_affineSpan_pair ℝ p q

private theorem fiber_bound {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ P) (L₀ : AffineSubspace ℝ _)
    (h : ∀ q ∈ P, q ≠ p →
      ((P : Set _) ∩ (affineSpan ℝ {p, q}).carrier).ncard ≤ 4 ∧
        (affineSpan ℝ {p, q} ≠ L₀ →
          ((P : Set _) ∩ (affineSpan ℝ {p, q}).carrier).ncard ≤ 3)) :
    P.card ≤ 2 * linesThrough P p + 2 := by
  classical
  let f := fun q : EuclideanSpace ℝ (Fin 2) => affineSpan ℝ {p, q}
  let S := P.erase p
  let A := S.image f
  have hA : linesThrough P p = A.card := by
    change linesThrough P p = ((P.erase p).image f).card
    rw [linesThrough, ← lines_image, ← Finset.coe_erase, ← Finset.coe_image,
      Set.ncard_coe_finset]
  have hcount (L : AffineSubspace ℝ _) (hL : L ∈ A) :
      (S.filter (fun q => f q = L)).card ≤ 2 + (if L = L₀ then 1 else 0) := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hL
    have hq' := Finset.mem_erase.mp hq
    let T := S.filter (fun r => f r = f q)
    have hnot : p ∉ T := by simp [T, S]
    have hsub : ((insert p T : Finset _) : Set _) ⊆ (P : Set _) ∩ (f q).carrier := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · subst x
        exact ⟨hp, left_mem_affineSpan_pair ℝ p q⟩
      · obtain ⟨hxS, hxLine⟩ := Finset.mem_filter.mp hx
        refine ⟨(Finset.mem_erase.mp hxS).2, ?_⟩
        rw [← hxLine]
        exact right_mem_affineSpan_pair ℝ p x
    have hle := Set.ncard_le_ncard hsub (P.finite_toSet.subset Set.inter_subset_left)
    rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hnot] at hle
    change T.card + 1 ≤ ((P : Set _) ∩ (affineSpan ℝ {p, q}).carrier).ncard at hle
    obtain ⟨hall, hthin⟩ := h q hq'.2 hq'.1
    change T.card ≤ 2 + (if f q = L₀ then 1 else 0)
    by_cases he : f q = L₀
    · simp only [if_pos he]
      omega
    · simp only [if_neg he]
      have := hthin he
      omega
  have hS : S.card ≤ 2 * A.card + 1 := calc
    S.card = ∑ L ∈ A, (S.filter (fun q => f q = L)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ hq => Finset.mem_image_of_mem f hq)
    _ ≤ ∑ L ∈ A, (2 + if L = L₀ then 1 else 0) := Finset.sum_le_sum hcount
    _ ≤ 2 * A.card + 1 := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.sum_ite_eq']
      rw [mul_comm A.card 2]
      split <;> omega
  have herase : S.card + 1 = P.card := Finset.card_erase_add_one hp
  omega

/-- All lines have at most four points, and every point lies on two distinct four-point lines. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
    ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) →
    (∀ a ∈ P, ∀ b ∈ P, 2 * ((P : Set _) ∩ (affineSpan ℝ {a, b}).carrier).ncard < P.card) →
    (∀ a ∈ P, ∀ b ∈ P, ((P : Set _) ∩ (affineSpan ℝ {a, b}).carrier).ncard ≤ 4) →
    (∀ p ∈ P, ∃ q ∈ P, ∃ r ∈ P,
      4 ≤ ((P : Set _) ∩ (affineSpan ℝ {p, q}).carrier).ncard ∧
      4 ≤ ((P : Set _) ∩ (affineSpan ℝ {p, r}).carrier).ncard ∧
      affineSpan ℝ {p, q} ≠ affineSpan ℝ {p, r}) →
    ∃ p ∈ P, P.card ≤ 2 * linesThrough P p + C

/-- Some line has at least five points, every point is on a rich line, and no line contains half the points. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
    ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) →
    (∀ a ∈ P, ∀ b ∈ P, 2 * ((P : Set _) ∩ (affineSpan ℝ {a, b}).carrier).ncard < P.card) →
    (∃ a ∈ P, ∃ b ∈ P, 5 ≤ ((P : Set _) ∩ (affineSpan ℝ {a, b}).carrier).ncard) →
    (∀ p ∈ P, ∃ q ∈ P, 4 ≤ ((P : Set _) ∩ (affineSpan ℝ {p, q}).carrier).ncard) →
    ∃ p ∈ P, P.card ≤ 2 * linesThrough P p + C

theorem main : H1 → H2 → OMA.R_opg_diracs_conjecture_R1.H2 := by
  classical
  rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
  refine ⟨max 2 (max C₁ C₂), fun P hP => ?_⟩
  by_cases hhalf : ∀ a ∈ P, ∀ b ∈ P,
      2 * ((P : Set _) ∩ (affineSpan ℝ {a, b}).carrier).ncard < P.card
  · by_cases hrich : ∀ p ∈ P, ∃ q ∈ P,
        4 ≤ ((P : Set _) ∩ (affineSpan ℝ {p, q}).carrier).ncard
    · by_cases hlarge : ∃ a ∈ P, ∃ b ∈ P,
          5 ≤ ((P : Set _) ∩ (affineSpan ℝ {a, b}).carrier).ncard
      · obtain ⟨p, hp, hbound⟩ := h₂ P hP hhalf hlarge hrich
        exact ⟨p, hp, hbound.trans (Nat.add_le_add_left
          ((le_max_right C₁ C₂).trans (le_max_right 2 _)) _)⟩
      · push Not at hlarge
        have hfour (a : _) (ha : a ∈ P) (b : _) (hb : b ∈ P) :
            ((P : Set _) ∩ (affineSpan ℝ {a, b}).carrier).ncard ≤ 4 := by
          have := hlarge a ha b hb
          omega
        by_cases htwo : ∀ p ∈ P, ∃ q ∈ P, ∃ r ∈ P,
            4 ≤ ((P : Set _) ∩ (affineSpan ℝ {p, q}).carrier).ncard ∧
            4 ≤ ((P : Set _) ∩ (affineSpan ℝ {p, r}).carrier).ncard ∧
            affineSpan ℝ {p, q} ≠ affineSpan ℝ {p, r}
        · obtain ⟨p, hp, hbound⟩ := h₁ P hP hhalf hfour htwo
          exact ⟨p, hp, hbound.trans (Nat.add_le_add_left
            ((le_max_left C₁ C₂).trans (le_max_right 2 _)) _)⟩
        · push Not at htwo
          obtain ⟨p, hp, honly⟩ := htwo
          obtain ⟨q, hq, hqrich⟩ := hrich p hp
          refine ⟨p, hp, (fiber_bound hp (affineSpan ℝ {p, q}) ?_).trans
            (Nat.add_le_add_left (le_max_left 2 _) _)⟩
          refine fun r hr _ => ⟨hfour p hp r hr, fun hne => ?_⟩
          by_contra! hrrich
          exact hne (honly r hr q hq (by omega) hqrich)
    · push Not at hrich
      obtain ⟨p, hp, hthin⟩ := hrich
      refine ⟨p, hp, (fiber_bound hp ⊥ ?_).trans
        (Nat.add_le_add_left (le_max_left 2 _) _)⟩
      intro q hq _
      have := hthin q hq
      exact ⟨by omega, fun _ => by omega⟩
  · push Not at hhalf
    obtain ⟨a, _, b, _, hab⟩ := hhalf
    obtain ⟨p, hp, hbound⟩ := external_point_bound hP a b
    exact ⟨p, hp, by omega⟩

end OMA.R_opg_diracs_conjecture_R1_H2_R1
