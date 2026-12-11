import OMAReductions.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R2

/-!
Work in the transitive closures of the color relations. In any remaining vertex
set, solve a terminal strongly connected component and remove the vertices it
absorbs. There are then no comparisons in either direction between its chosen
vertices and the remaining vertices, so the two families use the same palette.
The smallest-reachable-set argument follows the standard finite proof of the
existence of a terminal strongly connected component.
-/

namespace OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R2_H1_R1

open Finset Relation

private theorem pad_family {V : Type} {k n N : ℕ} {R : Fin k → V → V → Prop}
    (hn : n ≤ N) (h : ∃ I : Fin n → Set V,
      (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ c, ¬ R c x y) ∧
      ∀ x, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ c, R c x y) :
    ∃ I : Fin N → Set V,
      (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ c, ¬ R c x y) ∧
      ∀ x, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ c, R c x y := by
  classical
  obtain ⟨I, hstable, habsorb⟩ := h
  let J (i : Fin N) : Set V := if hi : i.val < n then I ⟨i.val, hi⟩ else ∅
  have hsub : (⋃ i, I i) ⊆ (⋃ i, J i) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨Fin.castLE hn i, by simpa [J, i.isLt] using hi⟩
  refine ⟨J, ?_, ?_⟩
  · intro i x hx y hy c
    by_cases hi : i.val < n
    · exact hstable ⟨i.val, hi⟩ x (by simpa [J, hi] using hx) y (by simpa [J, hi] using hy) c
    · simp [J, hi] at hx
  · intro x
    rcases habsorb x with hx | ⟨y, hy, c, hxy⟩
    · exact Or.inl (hsub hx)
    · exact Or.inr ⟨y, hsub hy, c, hxy⟩

private theorem terminal_set {V : Type} (E : V → V → Prop) (S : Finset V) (hS : S.Nonempty) :
    ∃ T : Finset V, T.Nonempty ∧ T ⊆ S ∧
      (∀ u ∈ T, ∀ v ∈ S, E u v → v ∈ T) ∧
      ∀ x y : (↑T : Set V), ReflTransGen (fun a b : (↑T : Set V) => E a.val b.val) x y := by
  classical
  let step (a b : V) := a ∈ S ∧ b ∈ S ∧ E a b
  let reach (v : V) := S.filter (ReflTransGen step v)
  have reach_iff (u v : V) : v ∈ reach u ↔ v ∈ S ∧ ReflTransGen step u v := mem_filter
  obtain ⟨r, hr, hmin⟩ := exists_min_image S (fun v => (reach v).card) hS
  let T := reach r
  have hfollow {a b : V} (ha : a ∈ T) (hb : b ∈ S) (hab : ReflTransGen step a b) : b ∈ T :=
    (reach_iff r b).mpr ⟨hb, ((reach_iff r a).mp ha).2.trans hab⟩
  have hsub {v : V} (hv : v ∈ T) : v ∈ S := ((reach_iff r v).mp hv).1
  refine ⟨T, ⟨r, (reach_iff r r).mpr ⟨hr, .refl⟩⟩, fun _ h => hsub h, ?_, ?_⟩
  · intro u hu v hv huv
    exact hfollow hu hv (.single ⟨hsub hu, hv, huv⟩)
  intro x y
  have hreachsub : reach x.val ⊆ T := by
    intro v hv
    obtain ⟨hvS, hxv⟩ := (reach_iff x.val v).mp hv
    exact hfollow x.property hvS hxv
  have heq := eq_of_subset_of_card_le hreachsub (hmin x.val (hsub x.property))
  have hxy := ((reach_iff x.val y.val).mp (heq.symm ▸ y.property)).2
  have lift_walk {v : V} (h : ReflTransGen step x.val v) (hv : v ∈ T) :
      ReflTransGen (fun a b : (↑T : Set V) => E a.val b.val) x ⟨v, hv⟩ := by
    induction h with
    | refl => exact .refl
    | @tail a b hxa hab ih =>
      exact (ih (hfollow x.property hab.1 hxa)).tail hab.2.2
  exact lift_walk hxy y.property

private theorem assemble {V : Type} [Fintype V] {k n : ℕ} (R : Fin k → V → V → Prop)
    (local_family : ∀ T : Finset V,
      (∀ x y : (↑T : Set V),
        ReflTransGen (fun a b : (↑T : Set V) => ∃ c, R c a.val b.val) x y) →
      ∃ I : Fin n → Set V, (∀ i, I i ⊆ (↑T : Set V)) ∧
        (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ c, ¬ R c x y) ∧
        ∀ x ∈ T, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ c, R c x y) :
    ∃ I : Fin n → Set V,
      (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ c, ¬ R c x y) ∧
      ∀ x, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ c, R c x y := by
  classical
  have cover (S : Finset V) : ∃ I : Fin n → Set V, (∀ i, I i ⊆ (↑S : Set V)) ∧
      (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ c, ¬ R c x y) ∧
      ∀ x ∈ S, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ c, R c x y := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hS : S.Nonempty
      · obtain ⟨T, hT, hTS, hclosed, hstrong⟩ := terminal_set (fun x y => ∃ c, R c x y) S hS
        obtain ⟨I, hIT, hi, ha⟩ := local_family T hstrong
        let picked : Set V := ⋃ i, I i
        let absorbed (x : V) := x ∈ picked ∨ ∃ y ∈ picked, ∃ c, R c x y
        let U := S.filter (fun x => x ∉ T ∧ ¬ absorbed x)
        have hUS : U ⊆ S := filter_subset _ _
        have hU : U ⊂ S := by
          apply ssubset_iff_subset_ne.mpr
          refine ⟨hUS, ?_⟩
          intro he
          obtain ⟨v, hv⟩ := hT
          have hvU : v ∈ U := he.symm ▸ hTS hv
          exact (mem_filter.mp hvU).2.1 hv
        obtain ⟨J, hJU, hj, hb⟩ := ih U hU
        let K (i : Fin n) := I i ∪ J i
        have hIK : picked ⊆ (⋃ i, K i) := by
          intro x hx
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
          exact Set.mem_iUnion.mpr ⟨i, Or.inl hi⟩
        have hJK : (⋃ i, J i) ⊆ (⋃ i, K i) := by
          intro x hx
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
          exact Set.mem_iUnion.mpr ⟨i, Or.inr hi⟩
        refine ⟨K, ?_, ?_, ?_⟩
        · intro i x hx
          rcases hx with hx | hx
          · exact hTS (hIT i hx)
          · exact hUS (hJU i hx)
        · intro i x hx y hy c hxy
          rcases hx with hx | hx <;> rcases hy with hy | hy
          · exact hi i x hx y hy c hxy
          · have hyU := mem_filter.mp (hJU i hy)
            exact hyU.2.1 (hclosed x (hIT i hx) y hyU.1 ⟨c, hxy⟩)
          · exact (mem_filter.mp (hJU i hx)).2.2
              (Or.inr ⟨y, Set.mem_iUnion.mpr ⟨i, hy⟩, c, hxy⟩)
          · exact hj i x hx y hy c hxy
        · intro x hx
          by_cases hax : absorbed x
          · rcases hax with h | ⟨y, hy, c, hxy⟩
            · exact Or.inl (hIK h)
            · exact Or.inr ⟨y, hIK hy, c, hxy⟩
          · have hxt : x ∉ T := fun h => hax (ha x h)
            rcases hb x (mem_filter.mpr ⟨hx, hxt, hax⟩) with h | ⟨y, hy, c, hxy⟩
            · exact Or.inl (hJK h)
            · exact Or.inr ⟨y, hJK hy, c, hxy⟩
      · have hs : S = ∅ := not_nonempty_iff_eq_empty.mp hS
        subst S
        exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
  obtain ⟨I, _, hi, ha⟩ := cover univ
  exact ⟨I, hi, fun x => ha x (mem_univ x)⟩

/-- The union of the color orders is strongly connected and contains a directed triangle. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, ∀ (V : Type) [Fintype V] (R : Fin k → V → V → Prop),
    (∀ c, Std.Irrefl (R c)) → (∀ c, IsTrans V (R c)) →
    (∀ x y, (∃ c, R c x y) → ¬ ∃ d, R d y x) →
    (∀ x y, ReflTransGen (fun a b => ∃ c, R c a b) x y) →
    (∃ x y z, (∃ c, R c x y) ∧ (∃ c, R c y z) ∧ (∃ c, R c z x)) →
    ∃ I : Fin n → Set V,
      (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ c, ¬ R c x y) ∧
      ∀ x, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ c, R c x y

/-- The union of the color orders is strongly connected and has no directed triangle. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, ∀ (V : Type) [Fintype V] (R : Fin k → V → V → Prop),
    (∀ c, Std.Irrefl (R c)) → (∀ c, IsTrans V (R c)) →
    (∀ x y, (∃ c, R c x y) → ¬ ∃ d, R d y x) →
    (∀ x y, ReflTransGen (fun a b => ∃ c, R c a b) x y) →
    (¬ ∃ x y z, (∃ c, R c x y) ∧ (∃ c, R c y z) ∧ (∃ c, R c z x)) →
    ∃ I : Fin n → Set V,
      (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ c, ¬ R c x y) ∧
      ∀ x, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ c, R c x y

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R2.H1 := by
  classical
  intro h₁ h₂ k hk
  obtain ⟨n₁, h₁⟩ := h₁ k hk
  obtain ⟨n₂, h₂⟩ := h₂ k hk
  refine ⟨max n₁ n₂, ?_⟩
  intro V _ A hEssential _ hOpposite
  let R (c : Fin k) := TransGen (A c)
  have hirr : ∀ c, Std.Irrefl (R c) := hEssential.1
  have htrans : ∀ c, IsTrans V (R c) := fun c => ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
  have hanti (x y : V) (hxy : ∃ c, R c x y) : ¬ ∃ d, R d y x := by
    rintro ⟨d, hyx⟩
    obtain ⟨c, hxy⟩ := hxy
    exact hOpposite ⟨c, d, x, y, hxy, hyx⟩
  apply assemble R
  intro T hstrong
  let W := (↑T : Set V)
  let Q (c : Fin k) (x y : W) := R c x.val y.val
  have hqirr (c : Fin k) : Std.Irrefl (Q c) := ⟨fun x => (hirr c).irrefl x.val⟩
  have hqtrans (c : Fin k) : IsTrans W (Q c) := ⟨fun x y z => (htrans c).trans x.val y.val z.val⟩
  have hqanti (x y : W) : (∃ c, Q c x y) → ¬ ∃ d, Q d y x := hanti x.val y.val
  have local_result : ∃ I : Fin (max n₁ n₂) → Set W,
      (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ c, ¬ Q c x y) ∧
      ∀ x, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ c, Q c x y := by
    by_cases ht : ∃ x y z : W, (∃ c, Q c x y) ∧ (∃ c, Q c y z) ∧ (∃ c, Q c z x)
    · exact pad_family (le_max_left _ _) (h₁ W Q hqirr hqtrans hqanti hstrong ht)
    · exact pad_family (le_max_right _ _) (h₂ W Q hqirr hqtrans hqanti hstrong ht)
  obtain ⟨I, hi, ha⟩ := local_result
  let J (i : Fin (max n₁ n₂)) : Set V := Subtype.val '' I i
  refine ⟨J, ?_, ?_, ?_⟩
  · rintro i _ ⟨x, _, rfl⟩
    exact x.property
  · rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ c
    exact hi i x hx y hy c
  · intro x hx
    have hmap (y : W) (hy : y ∈ ⋃ i, I i) : y.val ∈ ⋃ i, J i := by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨i, y, hi, rfl⟩
    rcases ha ⟨x, hx⟩ with hxI | ⟨y, hy, c, hxy⟩
    · exact Or.inl (hmap ⟨x, hx⟩ hxI)
    · exact Or.inr ⟨y.val, hmap y hy, c, hxy⟩

end OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R2_H1_R1
