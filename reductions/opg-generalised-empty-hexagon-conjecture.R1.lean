import OMAStatements.S_opg_generalised_empty_hexagon_conjecture

/-!
Extract a large subset in general position by avoiding the lines determined by the
already chosen points. Apply the ordinary Erdős–Szekeres theorem to get a convex
polygon, then restrict the original point set to its closed convex hull. A hexagon
empty within that hull is empty in the original point set as well.
-/

namespace OMA.R_opg_generalised_empty_hexagon_conjecture_R1

open OMA.S_opg_generalised_empty_hexagon_conjecture
open Finset
open scoped Classical

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma line_collinear (a b : Plane) :
    Collinear ℝ ((affineSpan ℝ ({a, b} : Set Plane)) : Set Plane) := by
  rw [Collinear, ← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan]
  exact collinear_pair ℝ a b

private lemma line_card_lt {P : Finset Plane} {ℓ : ℕ}
    (h : ¬ ∃ L ⊆ P, L.card = ℓ ∧ Collinear ℝ (L : Set Plane)) (a b : Plane) :
    (P.filter fun x => x ∈ affineSpan ℝ ({a, b} : Set Plane)).card < ℓ := by
  classical
  by_contra! hcard
  obtain ⟨L, hL, hcardL⟩ := Finset.exists_subset_card_eq hcard
  refine h ⟨L, hL.trans (Finset.filter_subset _ _), hcardL, ?_⟩
  exact (line_collinear a b).subset (fun x hx => (Finset.mem_filter.mp (hL hx)).2)

private lemma general_position_extract {P : Finset Plane} {ℓ : ℕ}
    (hline : ∀ a b : Plane, (P.filter fun x => x ∈ affineSpan ℝ ({a, b} : Set Plane)).card < ℓ)
    (m : ℕ) (hcard : m * m * ℓ + m + 1 ≤ P.card) :
    ∃ T ⊆ P, T.card = m ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c →
        ¬ Collinear ℝ ({a, b, c} : Set Plane) := by
  classical
  induction m with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp⟩
  | succ m ih =>
    have hm : m * m * ℓ + m + 1 ≤ P.card := by
      apply le_trans _ hcard
      gcongr <;> omega
    obtain ⟨T, hTP, hTcard, hT⟩ := ih hm
    let onLine (ab : Plane × Plane) :=
      P.filter fun x => x ∈ affineSpan ℝ ({ab.1, ab.2} : Set Plane)
    let forbidden := (T ×ˢ T).biUnion onLine ∪ T
    have hforbidden : forbidden.card ≤ m * m * ℓ + m := by
      calc
        forbidden.card ≤ ((T ×ˢ T).biUnion onLine).card + T.card := Finset.card_union_le _ _
        _ ≤ (∑ ab ∈ T ×ˢ T, (onLine ab).card) + T.card :=
          Nat.add_le_add_right Finset.card_biUnion_le _
        _ ≤ (∑ _ab ∈ T ×ˢ T, ℓ) + T.card :=
          Nat.add_le_add_right (Finset.sum_le_sum fun (ab : Plane × Plane) _ =>
            (hline ab.1 ab.2).le) _
        _ = m * m * ℓ + m := by simp [Finset.card_product, hTcard]
    have hless : forbidden.card < P.card := lt_of_lt_of_le (Nat.lt_succ_of_le hforbidden) hm
    have hnot : ¬ P ⊆ forbidden := fun hsub => (not_le_of_gt hless) (Finset.card_le_card hsub)
    obtain ⟨p, hpP, hp⟩ := Finset.not_subset.mp hnot
    have hpT : p ∉ T := fun hpT => hp (Finset.mem_union_right _ hpT)
    have hoff {a b : Plane} (ha : a ∈ T) (hb : b ∈ T) :
        p ∉ affineSpan ℝ ({a, b} : Set Plane) := by
      intro h
      apply hp
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, Finset.mem_filter.mpr ⟨hpP, h⟩⟩)
    refine ⟨insert p T, Finset.insert_subset_iff.mpr ⟨hpP, hTP⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hpT, hTcard]
    · intro a ha b hb c hc hab hac hbc hcol
      rcases Finset.mem_insert.mp ha with rfl | haT
      · have hbT := (Finset.mem_insert.mp hb).resolve_left hab.symm
        have hcT := (Finset.mem_insert.mp hc).resolve_left hac.symm
        exact hoff hbT hcT (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hbc)
      rcases Finset.mem_insert.mp hb with rfl | hbT
      · have hcT := (Finset.mem_insert.mp hc).resolve_left hbc.symm
        exact hoff haT hcT (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hac)
      rcases Finset.mem_insert.mp hc with rfl | hcT
      · exact hoff haT hbT (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab)
      · exact hT a haT b hbT c hcT hab hac hbc hcol

private lemma empty_hexagon_of_restriction {P Q : Finset Plane}
    (S : Finset Plane) [DecidablePred (· ∈ convexHull ℝ (Q : Set Plane))]
    (hS : IsEmptyHexagon (P.filter fun x => x ∈ convexHull ℝ (Q : Set Plane)) S) :
    IsEmptyHexagon P S := by
  obtain ⟨hsub, hcard, hconvex, hempty⟩ := hS
  have hS_hull : (S : Set Plane) ⊆ convexHull ℝ (Q : Set Plane) :=
    fun _ hx => (Finset.mem_filter.mp (hsub hx)).2
  have hhulls : convexHull ℝ (S : Set Plane) ⊆ convexHull ℝ (Q : Set Plane) :=
    convexHull_min hS_hull (convex_convexHull ℝ _)
  refine ⟨hsub.trans (Finset.filter_subset _ _), hcard, hconvex, ?_⟩
  intro p hp hpS hpHull
  exact hempty p (Finset.mem_filter.mpr ⟨hp, hhulls hpHull⟩) hpS hpHull

/-- Ordinary Erdős–Szekeres, with an exact size for the convexly independent subset. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ T : Finset Plane, n ≤ T.card →
    (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c →
      ¬ Collinear ℝ ({a, b, c} : Set Plane)) →
    ∃ Q ⊆ T, Q.card = m ∧ ConvexIndependent ℝ ((↑) : Q → Plane)

/-- The local polygon problem: the ambient points lie in the hull of precisely the
specified convex polygon, and each line meets fewer than `ℓ` ambient points. -/
def H2 : Prop := by
  classical
  exact ∀ ℓ : ℕ, 3 ≤ ℓ → ∃ m : ℕ, 6 ≤ m ∧ ∀ P Q : Finset Plane,
    Q ⊆ P → Q.card = m → ConvexIndependent ℝ ((↑) : Q → Plane) →
    (P : Set Plane) ⊆ convexHull ℝ (Q : Set Plane) →
    (∀ a b : Plane, a ≠ b →
      (P.filter fun x => x ∈ affineSpan ℝ ({a, b} : Set Plane)).card < ℓ) →
    ∃ S, IsEmptyHexagon P S

theorem main : H1 → H2 → type_of% @OMA.S_opg_generalised_empty_hexagon_conjecture.main := by
  classical
  intro h1 h2 ℓ hℓ
  obtain ⟨m, _, hm⟩ := h2 ℓ hℓ
  obtain ⟨n, hn⟩ := h1 m
  refine ⟨n * n * ℓ + n + 1, fun P hcard => ?_⟩
  by_cases h : ∃ L ⊆ P, L.card = ℓ ∧ Collinear ℝ (L : Set Plane)
  · exact Or.inl h
  · obtain ⟨T, hTP, hTcard, hT⟩ := general_position_extract (line_card_lt h) n hcard
    obtain ⟨Q, hQT, hQcard, hQ⟩ := hn T hTcard.ge hT
    let R := P.filter fun x => x ∈ convexHull ℝ (Q : Set Plane)
    have hQR : Q ⊆ R := fun x hx => Finset.mem_filter.mpr
      ⟨hTP (hQT hx), subset_convexHull ℝ _ hx⟩
    have hR : (R : Set Plane) ⊆ convexHull ℝ (Q : Set Plane) :=
      fun _ hx => (Finset.mem_filter.mp hx).2
    have hlineR (a b : Plane) :
        (R.filter fun x => x ∈ affineSpan ℝ ({a, b} : Set Plane)).card < ℓ := by
      apply line_card_lt
      rintro ⟨L, hLR, hL⟩
      exact h ⟨L, hLR.trans (Finset.filter_subset _ _), hL⟩
    obtain ⟨S, hS⟩ := hm R Q hQR hQcard hQ hR (fun a b _ => hlineR a b)
    exact Or.inr ⟨S, empty_hexagon_of_restriction (Q := Q) S hS⟩

end OMA.R_opg_generalised_empty_hexagon_conjecture_R1
