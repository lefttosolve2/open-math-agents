import OMAReductions.R_opg_adams_conjecture_R1_H2_R1

/-!
# Ádám's conjecture on strongly connected components

A directed cycle cannot cross a one-way cut. Thus an arc reversal inside one
side changes the total cycle count by exactly its change on that side. Applying
this recursively leaves strongly connected regular and nonregular tournaments.
-/

namespace OMA.R_opg_adams_conjecture_R1_H2_R1_H2_R1

open OMA.S_opg_adams_conjecture Finset Relation

private theorem chain_bounds {α : Type} (P : α → Prop) (l : List α) (x y : α)
    (h : ∀ p ∈ (x :: l).zip (l ++ [y]), P p.2 → P p.1) :
    ∀ z ∈ x :: l, (P y → P z) ∧ (P z → P x) := by
  induction l generalizing x with
  | nil =>
    intro z hz
    simp only [List.mem_singleton] at hz
    subst z
    exact ⟨h (x, y) (by simp), id⟩
  | cons w l ih =>
    have hw : P w → P x := h (x, w) (by simp)
    have htail := ih w (fun p hp => h p (by simp only [List.cons_append, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp))
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨fun hy => hw ((htail w (by simp)).1 hy), id⟩
    · exact ⟨(htail z hz).1, fun hz' => hw ((htail z hz).2 hz')⟩

private theorem cycle_vertices_of_cut {n : ℕ} {adj : Fin n → Fin n → Prop}
    (P : Fin n → Prop) (hcut : ∀ x y, adj x y → P y → P x)
    (l : List (Fin n)) (harcs : ∀ p ∈ l.zip (l.rotate 1), adj p.1 p.2) :
    (∀ x ∈ l, P x) ∨ (∀ x ∈ l, ¬ P x) := by
  classical
  cases l with
  | nil => exact Or.inl (by simp)
  | cons x l =>
    have hrot : (x :: l).rotate 1 = l ++ [x] := by
      rw [List.rotate_cons_succ, List.rotate_zero]
    rw [hrot] at harcs
    have h := chain_bounds P l x x (fun p hp => hcut p.1 p.2 (harcs p hp))
    by_cases hx : P x
    · exact Or.inl fun z hz => (h z hz).1 hx
    · exact Or.inr fun z hz hz' => hx ((h z hz).2 hz')

private theorem zip_rotate_map {α β : Type} (f : α → β) (l : List α) :
    (l.map f).zip ((l.map f).rotate 1) = (l.zip (l.rotate 1)).map (Prod.map f f) := by
  rw [← List.map_rotate, List.zip_map_left, List.zip_map_right, List.map_map]
  rfl

private theorem arc_finset_map {k n : ℕ} (f : Fin k ↪ Fin n) (l : List (Fin k)) :
    ((l.map f).zip ((l.map f).rotate 1)).toFinset =
      ((l.zip (l.rotate 1)).toFinset).map (f.prodMap f) := by
  rw [zip_rotate_map]
  ext e
  simp only [List.mem_toFinset, List.mem_map, mem_map, Function.Embedding.coe_prodMap]

private theorem mapped_cycle {k n : ℕ} (f : Fin k ↪ Fin n) (adj : Fin n → Fin n → Prop)
    (C : Finset (Fin k × Fin k)) (hC : C ∈ cycles (fun x y => adj (f x) (f y))) :
    C.map (f.prodMap f) ∈ cycles adj := by
  obtain ⟨l, hnd, hlen, harcs, rfl⟩ := hC
  refine ⟨l.map f, hnd.map f.injective, by simpa using hlen, ?_, (arc_finset_map f l).symm⟩
  intro p hp
  rw [zip_rotate_map] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact harcs q hq

private theorem cycle_preimage {k n : ℕ} [Nonempty (Fin k)] (f : Fin k ↪ Fin n)
    (adj : Fin n → Fin n → Prop) (l : List (Fin n)) (hnd : l.Nodup) (hlen : 3 ≤ l.length)
    (harcs : ∀ p ∈ l.zip (l.rotate 1), adj p.1 p.2) (hrange : ∀ v ∈ l, v ∈ Set.range f) :
    (l.zip (l.rotate 1)).toFinset ∈
      (fun C => C.map (f.prodMap f)) '' cycles (fun x y => adj (f x) (f y)) := by
  classical
  let r := l.map (Function.invFun f)
  have hr : r.map f = l := by
    rw [show r.map f = l.map id by
      dsimp [r]
      rw [List.map_map]
      exact List.map_congr_left (fun v hv => Function.invFun_eq (hrange v hv)), List.map_id]
  refine ⟨(r.zip (r.rotate 1)).toFinset, ⟨r, ?_, ?_, ?_, rfl⟩, ?_⟩
  · exact List.Nodup.of_map f (hr.symm ▸ hnd)
  · simpa [r] using hlen
  · intro p hp
    have hm : Prod.map f f p ∈ (r.map f).zip ((r.map f).rotate 1) := by
      rw [zip_rotate_map]
      exact List.mem_map_of_mem hp
    rw [hr] at hm
    exact harcs _ hm
  · change ((r.zip (r.rotate 1)).toFinset).map (f.prodMap f) = (l.zip (l.rotate 1)).toFinset
    rw [← arc_finset_map, hr]

private theorem cycle_nonempty {n : ℕ} {adj : Fin n → Fin n → Prop}
    {C : Finset (Fin n × Fin n)} (hC : C ∈ cycles adj) : C.Nonempty := by
  obtain ⟨l, _, hlen, _, rfl⟩ := hC
  have h : 0 < (l.zip (l.rotate 1)).length := by
    rw [List.length_zip, List.length_rotate, min_self]
    omega
  exact ⟨_, List.mem_toFinset.mpr (List.getElem_mem h)⟩

private theorem cycle_count_cut {a b n : ℕ} [Nonempty (Fin a)] [Nonempty (Fin b)]
    (f : Fin a ↪ Fin n) (g : Fin b ↪ Fin n) (P : Fin n → Prop)
    (hf : ∀ x, x ∈ Set.range f ↔ P x) (hg : ∀ x, x ∈ Set.range g ↔ ¬ P x)
    (adj : Fin n → Fin n → Prop)
    (hcut : (∀ x y, adj x y → P y → P x) ∨ (∀ x y, adj x y → ¬ P y → ¬ P x)) :
    (cycles adj).ncard = (cycles (fun x y => adj (f x) (f y))).ncard +
      (cycles (fun x y => adj (g x) (g y))).ncard := by
  classical
  let A := (fun C => C.map (f.prodMap f)) '' cycles (fun x y => adj (f x) (f y))
  let B := (fun C => C.map (g.prodMap g)) '' cycles (fun x y => adj (g x) (g y))
  have hdis : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro C ⟨D, hD, rfl⟩ ⟨E, _, hE⟩
    change E.map (g.prodMap g) = D.map (f.prodMap f) at hE
    obtain ⟨p, hp⟩ := cycle_nonempty hD
    have hm : (f.prodMap f) p ∈ E.map (g.prodMap g) := by
      rw [hE]
      exact mem_map_of_mem _ hp
    obtain ⟨q, _, heq⟩ := mem_map.mp hm
    exact (hg _).1 ⟨q.1, rfl⟩ ((hf _).1 ⟨p.1, (congrArg Prod.fst heq).symm⟩)
  have hcycles : cycles adj = A ∪ B := by
    ext C
    constructor
    · rintro ⟨l, hnd, hlen, harcs, rfl⟩
      have hside : (∀ x ∈ l, P x) ∨ (∀ x ∈ l, ¬ P x) := by
        rcases hcut with h | h
        · exact cycle_vertices_of_cut P h l harcs
        · rcases cycle_vertices_of_cut (fun x => ¬ P x) h l harcs with hB | hA
          · exact Or.inr hB
          · exact Or.inl fun x hx => not_not.mp (hA x hx)
      rcases hside with hA | hB
      · exact Or.inl (cycle_preimage f adj l hnd hlen harcs (fun x hx => (hf x).2 (hA x hx)))
      · exact Or.inr (cycle_preimage g adj l hnd hlen harcs (fun x hx => (hg x).2 (hB x hx)))
    · rintro (⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩)
      · exact mapped_cycle f adj D hD
      · exact mapped_cycle g adj D hD
  rw [hcycles, Set.ncard_union_eq hdis]
  congr 1
  · exact Set.ncard_image_of_injective _ (map_injective (f.prodMap f))
  · exact Set.ncard_image_of_injective _ (map_injective (g.prodMap g))

private theorem lift_reversal {a b n : ℕ} [Nonempty (Fin a)] [Nonempty (Fin b)]
    (f : Fin a ↪ Fin n) (g : Fin b ↪ Fin n) (P : Fin n → Prop)
    (hf : ∀ x, x ∈ Set.range f ↔ P x) (hg : ∀ x, x ∈ Set.range g ↔ ¬ P x)
    (adj : Fin n → Fin n → Prop)
    (hcut : (∀ x y, adj x y → P y → P x) ∨ (∀ x y, adj x y → ¬ P y → ¬ P x))
    {u v : Fin a} (huv : adj (f u) (f v))
    (hdec : (cycles (reverse (fun x y => adj (f x) (f y)) u v)).ncard <
      (cycles (fun x y => adj (f x) (f y))).ncard) :
    ∃ x y, adj x y ∧ (cycles (reverse adj x y)).ncard < (cycles adj).ncard := by
  have hfP (i : Fin a) : P (f i) := (hf _).1 ⟨i, rfl⟩
  have hgP (i : Fin b) : ¬ P (g i) := (hg _).1 ⟨i, rfl⟩
  have hnew : (∀ x y, reverse adj (f u) (f v) x y → P y → P x) ∨
      (∀ x y, reverse adj (f u) (f v) x y → ¬ P y → ¬ P x) := by
    rcases hcut with h | h
    · left
      rintro x y (⟨he, _⟩ | ⟨rfl, rfl⟩) hy
      · exact h x y he hy
      · exact hfP v
    · right
      rintro x y (⟨he, _⟩ | ⟨rfl, rfl⟩) hy
      · exact h x y he hy
      · exact (hy (hfP u)).elim
  refine ⟨f u, f v, huv, ?_⟩
  rw [cycle_count_cut f g P hf hg _ hnew, cycle_count_cut f g P hf hg _ hcut]
  have hleft : (fun x y => reverse adj (f u) (f v) (f x) (f y)) =
      reverse (fun x y => adj (f x) (f y)) u v := by
    funext x y
    simp only [reverse, f.injective.eq_iff]
  have hright : (fun x y => reverse adj (f u) (f v) (g x) (g y)) =
      fun x y => adj (g x) (g y) := by
    funext x y
    have hne₁ : g x ≠ f u := fun e => hgP x (e ▸ hfP u)
    have hne₂ : g x ≠ f v := fun e => hgP x (e ▸ hfP v)
    simp [reverse, hne₁, hne₂]
  rw [hleft, hright]
  exact Nat.add_lt_add_right hdec _

private theorem reduce_one_side {n : ℕ} {adj : Fin n → Fin n → Prop}
    (S : Finset (Fin n)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hcut : (∀ x y, adj x y → y ∈ S → x ∈ S) ∨
      (∀ x y, adj x y → y ∉ S → x ∉ S))
    (hsub : ∀ (adj' : Fin S.card → Fin S.card → Prop),
      (∀ i j, adj' i j ↔ adj (S.equivFin.symm i) (S.equivFin.symm j)) →
      ∃ a b, adj' a b ∧ (cycles (reverse adj' a b)).ncard < (cycles adj').ncard) :
    ∃ x y, adj x y ∧ (cycles (reverse adj x y)).ncard < (cycles adj).ncard := by
  classical
  let f : Fin S.card ↪ Fin n := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let g : Fin Sᶜ.card ↪ Fin n := Sᶜ.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he (T : Finset (Fin n)) (v : Fin n) :
      v ∈ Set.range (T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)) ↔ v ∈ T := by
    constructor
    · rintro ⟨i, rfl⟩
      exact (T.equivFin.symm i).property
    · intro hv
      exact ⟨T.equivFin ⟨v, hv⟩, by simp⟩
  have : Nonempty (Fin S.card) := ⟨⟨0, card_pos.mpr hS⟩⟩
  have : Nonempty (Fin Sᶜ.card) := ⟨⟨0, card_pos.mpr hSc⟩⟩
  obtain ⟨a, b, hab, hdec⟩ := hsub (fun i j => adj (f i) (f j)) (fun _ _ => Iff.rfl)
  exact lift_reversal f g (· ∈ S) (he S) (fun v => (he Sᶜ v).trans mem_compl) adj hcut hab hdec

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/140849 (via LTS Wiki)
private theorem exists_cut_of_not_strong {n : ℕ} {adj : Fin n → Fin n → Prop}
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (hns : ¬ ∀ u v : Fin n, ReflTransGen adj u v) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ x ∈ S, ∀ y ∉ S, adj x y := by
  classical
  push Not at hns
  obtain ⟨u, v, huv⟩ := hns
  let T : Finset (Fin n) := univ.filter fun w => ReflTransGen adj u w
  refine ⟨Tᶜ, ⟨v, by simp [T, huv]⟩, ⟨u, by simp [T, ReflTransGen.refl]⟩, ?_⟩
  intro x hx y hy
  simp only [mem_compl, T, mem_filter, mem_univ, true_and, not_not] at hx hy
  have hxy : x ≠ y := fun h => hx (h ▸ hy)
  exact (htour x y hxy).mpr (fun hyx => hx (hy.tail hyx))

private theorem reduce_cut {n : ℕ} {adj : Fin n → Fin n → Prop}
    (hirr : ∀ i, ¬ adj i i) (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (hnt : ¬ ∀ x y z, adj x y → adj y z → adj x z)
    (S : Finset (Fin n)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hcut : ∀ x ∈ S, ∀ y ∉ S, adj x y)
    (ih : ∀ k < n, ∀ adj' : Fin k → Fin k → Prop,
      (∀ i, ¬ adj' i i) → (∀ i j, i ≠ j → (adj' i j ↔ ¬ adj' j i)) →
      (¬ ∀ x y z, adj' x y → adj' y z → adj' x z) →
      ∃ a b, adj' a b ∧ (cycles (reverse adj' a b)).ncard < (cycles adj').ncard) :
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard := by
  classical
  have closed (x y : Fin n) (hxy : adj x y) (hy : y ∈ S) : x ∈ S := by
    by_contra hx
    exact (htour x y (fun e => hx (e ▸ hy))).mp hxy (hcut y hy x hx)
  push Not at hnt
  obtain ⟨x, y, z, hxy, hyz, hxz⟩ := hnt
  have hxz_ne : x ≠ z := by
    rintro rfl
    exact (htour x y (fun e => hirr x (e ▸ hxy))).mp hxy hyz
  have hzx := (htour z x hxz_ne.symm).mpr hxz
  have reduce (T : Finset (Fin n)) (hT : T.Nonempty) (hTc : Tᶜ.Nonempty)
      (hdir : (∀ u v, adj u v → v ∈ T → u ∈ T) ∨ (∀ u v, adj u v → v ∉ T → u ∉ T))
      (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) :
      ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard := by
    apply reduce_one_side T hT hTc hdir
    intro adj' hagree
    have hsmall : T.card < n := by
      have h := card_pos.mpr hTc
      rw [card_compl, Fintype.card_fin] at h
      omega
    apply ih T.card hsmall adj'
    · exact fun i hi => hirr _ ((hagree i i).mp hi)
    · intro i j hij
      rw [hagree i j, hagree j i]
      exact htour _ _ (fun e => hij (T.equivFin.symm.injective (Subtype.ext e)))
    · intro htrans
      let i := T.equivFin ⟨x, hx⟩
      let j := T.equivFin ⟨y, hy⟩
      let k := T.equivFin ⟨z, hz⟩
      have hi : (T.equivFin.symm i).val = x := by simp [i]
      have hj : (T.equivFin.symm j).val = y := by simp [j]
      have hk : (T.equivFin.symm k).val = z := by simp [k]
      have hij : adj' i j := (hagree i j).2 (by simpa [hi, hj] using hxy)
      have hjk : adj' j k := (hagree j k).2 (by simpa [hj, hk] using hyz)
      exact hxz (by simpa [hi, hk] using (hagree i k).1 (htrans i j k hij hjk))
  by_cases hx : x ∈ S
  · have hz := closed z x hzx hx
    exact reduce S hS hSc (Or.inl closed) hx (closed y z hyz hz) hz
  · have hy : y ∉ S := fun hm => hx (closed x y hxy hm)
    have hz : z ∉ S := fun hm => hy (closed y z hyz hm)
    have hd : ∀ u v, adj u v → v ∉ Sᶜ → u ∉ Sᶜ := by
      simpa only [mem_compl, not_not] using closed
    exact reduce Sᶜ hSc (by simpa only [compl_compl] using hS) (Or.inr hd)
      (mem_compl.mpr hx) (mem_compl.mpr hy) (mem_compl.mpr hz)

/-- Strongly connected regular tournaments that contain a directed cycle. -/
def H1 : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop),
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    (¬ ∀ x y z, adj x y → adj y z → adj x z) →
    (∀ u v, ReflTransGen adj u v) →
    (∃ d, ∀ v, {w | adj v w}.ncard = d) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

/-- Strongly connected tournaments of unequal outdegrees that contain a directed cycle. -/
def H2 : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop),
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    (¬ ∀ x y z, adj x y → adj y z → adj x z) →
    (∀ u v, ReflTransGen adj u v) →
    (¬ ∃ d, ∀ v, {w | adj v w}.ncard = d) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R1_H2_R1.H2 := by
  classical
  intro hreg hirreg n adj _ hdiag htour hnt ⟨S, hS, hSc, hcut⟩ _
  have solve : ∀ k < n, ∀ adj' : Fin k → Fin k → Prop,
      (∀ i, ¬ adj' i i) → (∀ i j, i ≠ j → (adj' i j ↔ ¬ adj' j i)) →
      (¬ ∀ x y z, adj' x y → adj' y z → adj' x z) →
      ∃ a b, adj' a b ∧ (cycles (reverse adj' a b)).ncard < (cycles adj').ncard := by
    intro k _
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro r hr hrt hnt'
      by_cases hs : ∀ u v, ReflTransGen r u v
      · by_cases hR : ∃ d, ∀ v, {w | r v w}.ncard = d
        · exact hreg k r hr hrt hnt' hs hR
        · exact hirreg k r hr hrt hnt' hs hR
      · obtain ⟨T, hT, hTc, hdir⟩ := exists_cut_of_not_strong hrt hs
        exact reduce_cut hr hrt hnt' T hT hTc hdir (fun j hj => ih j hj (by omega))
  exact reduce_cut hdiag htour hnt S hS hSc hcut solve

end OMA.R_opg_adams_conjecture_R1_H2_R1_H2_R1
