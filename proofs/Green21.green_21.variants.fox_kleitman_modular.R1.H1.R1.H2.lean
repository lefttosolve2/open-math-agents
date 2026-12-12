import OMAReductions.R_Green21_green_21_variants_fox_kleitman_modular_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Data.ZMod.Basic

/-
Repeated coordinates in the three-variable modular Fox–Kleitman step.

A repeated pair forces the third entry to be a fixed multiple of that pair.
We color the three resulting ratios with six colors. The only obstruction
in the degree-six argument would be a subgroup of order seven. The ratio
identity rules that out for the primes in this statement.
-/

namespace Green21Repeated

section

open Finset


theorem mem_ratio_directions_iff {G : Type*} [Group G] [DecidableEq G]
    (g : Fin 3 → G) (s : G) :
    s ∈ (Finset.univ.image g ∪ Finset.univ.image (fun i => (g i)⁻¹)) ↔ (∃ i, g i = s) ∨ ∃ i, (g i)⁻¹ = s := by
  simp

theorem ratio_directions_facts {G : Type*} [Group G] [DecidableEq G] (g : Fin 3 → G)
    (hg : ∀ i, g i ≠ 1) :
    (∀ i, g i ∈ (Finset.univ.image g ∪ Finset.univ.image (fun i => (g i)⁻¹))) ∧ (∀ s ∈ (Finset.univ.image g ∪ Finset.univ.image (fun i => (g i)⁻¹)), s⁻¹ ∈ (Finset.univ.image g ∪ Finset.univ.image (fun i => (g i)⁻¹))) ∧
      1 ∉ (Finset.univ.image g ∪ Finset.univ.image (fun i => (g i)⁻¹)) ∧ ((Finset.univ.image g ∪ Finset.univ.image (fun i => (g i)⁻¹))).card ≤ 6 ∧
      (((Finset.univ.image g ∪ Finset.univ.image (fun i => (g i)⁻¹))).card = 6 → ∀ s ∈ (Finset.univ.image g ∪ Finset.univ.image (fun i => (g i)⁻¹)), s * s ≠ 1) := by
  let A := univ.image g
  let B := univ.image (fun i => (g i)⁻¹)
  have sizeA : A.card ≤ 3 := by simpa [A] using (card_image_le (s := univ) (f := g))
  have sizeB : B.card ≤ 3 := by
    simpa [B] using (card_image_le (s := univ) (f := fun i => (g i)⁻¹))
  have card_bound := card_union_le A B
  refine ⟨fun i => (mem_ratio_directions_iff ..).mpr (Or.inl ⟨i,rfl⟩), ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [mem_ratio_directions_iff] at hs ⊢
    rcases hs with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact Or.inr ⟨i,rfl⟩
    · exact Or.inl ⟨i,(inv_inv _).symm⟩
  · intro h
    rcases (mem_ratio_directions_iff ..).mp h with ⟨i,hi⟩ | ⟨i,hi⟩
    · exact hg i hi
    · exact hg i (inv_eq_one.mp hi)
  · change (A ∪ B).card ≤ 6
    omega
  · intro h s hs hs2
    change (A ∪ B).card = 6 at h
    have disj : Disjoint A B := card_union_eq_card_add_card.mp (by omega)
    have he : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs2
    have both : s ∈ A ∧ s ∈ B := by
      rcases (mem_ratio_directions_iff ..).mp hs with ⟨i,hi⟩ | ⟨i,hi⟩
      · exact ⟨mem_image.mpr ⟨i,mem_univ _,hi⟩,
           mem_image.mpr ⟨i,mem_univ _,(congrArg (fun t : G => t⁻¹) hi).trans he⟩⟩
      · have hi' : g i = s := ((inv_inv _).symm.trans (congrArg (fun t : G => t⁻¹) hi)).trans he
        exact ⟨mem_image.mpr ⟨i,mem_univ _,hi'⟩, mem_image.mpr ⟨i,mem_univ _,hi⟩⟩
    exact disjoint_left.mp disj both.1 both.2

end

section

open Finset

/-- A symmetric set of at most five nonidentity steps admits a six-coloring. -/
theorem sparse_six {G : Type*} [Group G] [Finite G] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hne : 1 ∉ S) (hc : S.card ≤ 5) :
    ∃ col : G → Fin 6, ∀ s ∈ S, ∀ x, col (s * x) ≠ col x := by
  classical
  let _ := Fintype.ofFinite G
  have colorPartial (T : Finset G) : ∃ col : G → Fin 6,
      ∀ s ∈ S, ∀ x ∈ T, s * x ∈ T → col (s * x) ≠ col x := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert z T _ ih =>
      obtain ⟨col, proper⟩ := ih
      let forbidden := S.image (fun s => col (s * z))
      have small : forbidden.card ≤ 5 := card_image_le.trans hc
      obtain ⟨fresh, unused⟩ : ∃ c : Fin 6, c ∉ forbidden := by
        by_contra! hall
        rw [eq_univ_of_forall hall, card_univ, Fintype.card_fin] at small
        omega
      refine ⟨fun y => if y = z then fresh else col y, ?_⟩
      intro s hs x hx hy
      have distinct : s * x ≠ x := by
        intro h
        exact hne (mul_right_cancel (h.trans (one_mul x).symm) ▸ hs)
      by_cases left : x = z
      · subst x
        simp [distinct]
        intro eq
        exact unused (mem_image.mpr ⟨s, hs, eq⟩)
      · by_cases right : s * x = z
        · simp only [if_pos right, if_neg left]
          intro eq
          have back : s⁻¹ * z = x := by rw [← right, inv_mul_cancel_left]
          exact unused (mem_image.mpr ⟨s⁻¹, hsym s hs, (congrArg col back).trans eq.symm⟩)
        · simp only [if_neg right, if_neg left]
          exact proper s hs x ((mem_insert.mp hx).resolve_left left)
            ((mem_insert.mp hy).resolve_left right)
  obtain ⟨col, proper⟩ := colorPartial univ
  exact ⟨col, fun s hs x => proper s hs x (mem_univ _) (mem_univ _)⟩

end

section

private theorem pickAvoiding {α : Type*} [DecidableEq α] (S : Finset α)
    (e : Bool) (hs : 2 + e.toNat ≤ S.card) (x y : α) :
    ∃ z ∈ S, z ≠ x ∧ (e = true → z ≠ y) := by
  cases e with
  | false =>
    obtain ⟨z, hz, hzx⟩ := S.exists_mem_ne (by simp at hs; omega) x
    exact ⟨z, hz, hzx, by simp⟩
  | true =>
    have bound : ({x, y} : Finset α).card ≤ 2 := Finset.card_insert_le .. |>.trans (by simp)
    have lt : ({x, y} : Finset α).card < S.card := by simpa using (lt_of_le_of_lt bound hs)
    obtain ⟨z, hz, havoid⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at havoid
    exact ⟨z, hz, havoid.1, fun _ => havoid.2⟩

/-- List-color a square, allowing the diagonal joining the first and third
vertices when their lists have one additional color. -/
theorem square_lists {α : Type*} [DecidableEq α] (A B C D : Finset α) (e : Bool)
    (ha : 2 + e.toNat ≤ A.card) (hb : 2 ≤ B.card)
    (hc : 2 + e.toNat ≤ C.card) (hd : 2 ≤ D.card) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D,
      a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a ∧ (e = true → a ≠ c) := by
  by_cases common : ∃ t ∈ B, t ∈ D
  · obtain ⟨t, hB, hD⟩ := common
    obtain ⟨a, hA, hat⟩ := A.exists_mem_ne (by omega) t
    obtain ⟨c, hC, hct, hca⟩ := pickAvoiding C e hc t a
    exact ⟨a, hA, t, hB, c, hC, t, hD, hat, hct.symm, hct, hat.symm, fun h => (hca h).symm⟩
  · obtain ⟨a, hA⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    by_cases haB : a ∈ B
    · obtain ⟨b, hB, hba⟩ := B.exists_mem_ne hb a
      obtain ⟨c, hC, hcb, hca⟩ := pickAvoiding C e hc b a
      obtain ⟨d, hD, hdc⟩ := D.exists_mem_ne hd c
      have hda : d ≠ a := fun h => common ⟨a, haB, h ▸ hD⟩
      exact ⟨a, hA, b, hB, c, hC, d, hD, hba.symm, hcb.symm, hdc.symm, hda,
        fun h => (hca h).symm⟩
    · obtain ⟨d, hD, hda⟩ := D.exists_mem_ne hd a
      obtain ⟨c, hC, hcd, hca⟩ := pickAvoiding C e hc d a
      obtain ⟨b, hB, hbc⟩ := B.exists_mem_ne hb c
      have hab : a ≠ b := fun h => haB (h ▸ hB)
      exact ⟨a, hA, b, hB, c, hC, d, hD, hab, hbc, hcd, hda, fun h => (hca h).symm⟩

end

section

private theorem boundary_edge {V : Type*} (G : SimpleGraph V) (connected : G.Preconnected)
    (s : Finset V) (inside : s.Nonempty) {root : V} (outside : root ∉ s) :
    ∃ x ∈ s, ∃ y ∉ s, G.Adj x y := by
  classical
  by_contra! closed
  obtain ⟨a, ha⟩ := inside
  have reachable := (G.reachable_iff_reflTransGen a root).mp (connected a root)
  have stays {b : V} (r : Relation.ReflTransGen G.Adj a b) : b ∈ s := by
    induction r with
    | refl => exact ha
    | tail _ h ih => by_contra hn; exact closed _ ih _ hn h
  exact outside (stays reachable)

/-- Every proper induced subgraph of a finite connected graph with degree at most `k`
admits a `k`-coloring. The coloring outside the core can be prescribed independently of
the later choices of colors inside the core. -/
theorem exterior_coloring {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (connected : G.Preconnected) {k : ℕ} (hk : 0 < k) (degreeBound : ∀ x, G.degree x ≤ k)
    (core : Finset V) (nonempty : core.Nonempty) :
    ∃ c : V → Fin k, ∀ x ∉ core, ∀ y ∉ core, G.Adj x y → c x ≠ c y := by
  classical
  obtain ⟨root, hroot⟩ := nonempty
  have partialColor (s : Finset V) : root ∉ s → ∃ c : V → Fin k,
      ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → c x ≠ c y := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro outside
      by_cases hs : s.Nonempty
      · obtain ⟨x, hx, z, hz, hxz⟩ := boundary_edge G connected s hs outside
        obtain ⟨c, proper⟩ := ih (s.erase x) (Finset.erase_ssubset hx)
          (fun h => outside (Finset.mem_of_mem_erase h))
        let neighbors := (G.neighborFinset x).erase z
        have small : neighbors.card < k := by
          have hmem : z ∈ G.neighborFinset x := (G.mem_neighborFinset x z).mpr hxz
          exact lt_of_lt_of_le (Finset.card_lt_card (Finset.erase_ssubset hmem)) (degreeBound x)
        obtain ⟨fresh, unused⟩ : ∃ color : Fin k, color ∉ neighbors.image c := by
          by_contra! all_used
          have univ := Finset.eq_univ_of_forall all_used
          have cardBound := Finset.card_image_le (s := neighbors) (f := c)
          rw [univ, Finset.card_univ, Fintype.card_fin] at cardBound
          omega
        have avoids (w : V) (hw : w ∈ s) (adj : G.Adj x w) : fresh ≠ c w := by
          intro eq
          apply unused
          exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨fun h => hz (h ▸ hw),
            (G.mem_neighborFinset x w).mpr adj⟩, eq.symm⟩
        refine ⟨fun w => if w = x then fresh else c w, ?_⟩
        intro a ha b hb hab
        by_cases hax : a = x
        · subst a
          simpa [hab.ne.symm] using avoids b hb hab
        · by_cases hbx : b = x
          · subst b
            simpa [hax] using (avoids a ha hab.symm).symm
          · simp only [if_neg hax, if_neg hbx]
            exact proper a (Finset.mem_erase.mpr ⟨hax, ha⟩) b (Finset.mem_erase.mpr ⟨hbx, hb⟩) hab
      · exact ⟨fun _ => ⟨0,hk⟩, fun x hx => (hs ⟨x,hx⟩).elim⟩
  simpa only [Finset.mem_compl, not_not] using partialColor coreᶜ (by simpa only [Finset.mem_compl, not_not] using hroot)

end

section

open Finset

/-- An induced square with possibly one diagonal extends an exterior six-coloring,
given the four-list coloring lemma for a square or diamond. -/
theorem extend_square {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (maxDeg : ∀ v, G.degree v ≤ 6) (q : Fin 4 → V) (hinj : Function.Injective q)
    (h01 : G.Adj (q 0) (q 1)) (h12 : G.Adj (q 1) (q 2))
    (h23 : G.Adj (q 2) (q 3)) (h30 : G.Adj (q 3) (q 0)) (h13 : ¬ G.Adj (q 1) (q 3))
    (col : V → Fin 6)
    (outside : ∀ x ∉ univ.image q, ∀ y ∉ univ.image q, G.Adj x y → col x ≠ col y)
    (lists : ∀ (A B C D : Finset (Fin 6)) (e : Bool),
      2 + e.toNat ≤ A.card → 2 ≤ B.card → 2 + e.toNat ≤ C.card → 2 ≤ D.card →
      ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D,
        a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a ∧ (e = true → a ≠ c)) : G.Colorable 6 := by
  classical
  let core := univ.image q
  let available (v : V) := (univ : Finset (Fin 6)) \ ((G.neighborFinset v) \ core).image col
  have count (i : Fin 4) (J : Finset (Fin 4)) (hh : ∀ j ∈ J, G.Adj (q i) (q j)) :
      J.card ≤ (available (q i)).card := by
    let N := G.neighborFinset (q i)
    have subset : J.image q ⊆ N ∩ core := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hh j hj), mem_image_of_mem q (mem_univ _)⟩
    have lower := card_le_card subset
    rw [Finset.card_image_of_injective _ hinj] at lower
    have split := card_sdiff_add_card_inter N core
    have upper : N.card ≤ 6 := by simpa [N] using maxDeg (q i)
    have loss := card_image_le (s := N \ core) (f := col)
    have rest := card_sdiff_add_card_eq_card (subset_univ ((N \ core).image col))
    change J.card ≤ ((univ : Finset (Fin 6)) \ (N \ core).image col).card
    simp only [card_univ, Fintype.card_fin] at rest
    omega
  have base (i j k : Fin 4) (hjk : j ≠ k)
      (a : G.Adj (q i) (q j)) (b : G.Adj (q i) (q k)) : 2 ≤ (available (q i)).card := by
    have h := count i {j,k} (by simpa using And.intro a b)
    simpa [hjk] using h
  have triple (i j k l : Fin 4) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
      (a : G.Adj (q i) (q j)) (b : G.Adj (q i) (q k)) (c : G.Adj (q i) (q l)) :
      3 ≤ (available (q i)).card := by
    have h := count i {j,k,l} (by simpa using And.intro a (And.intro b c))
    simpa [hjk,hjl,hkl] using h
  let e := decide (G.Adj (q 0) (q 2))
  have h0 : 2 + e.toNat ≤ (available (q 0)).card := by
    by_cases h : G.Adj (q 0) (q 2)
    · simpa [e,h] using triple 0 1 2 3 (by decide) (by decide) (by decide) h01 h h30.symm
    · simpa [e,h] using base 0 1 3 (by decide) h01 h30.symm
  have h2 : 2 + e.toNat ≤ (available (q 2)).card := by
    by_cases h : G.Adj (q 0) (q 2)
    · simpa [e,h] using triple 2 0 1 3 (by decide) (by decide) (by decide) h.symm h12.symm h23
    · simpa [e,h] using base 2 1 3 (by decide) h12.symm h23
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hbc,hcd,hda,hac⟩ :=
    lists _ _ _ _ e h0 (base 1 0 2 (by decide) h01.symm h12) h2
      (base 3 0 2 (by decide) h30 h23.symm)
  let colors : Fin 4 → Fin 6 := ![a,b,c,d]
  have allowed (i : Fin 4) : colors i ∈ available (q i) := by
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd
  have good (i j : Fin 4) (edge : G.Adj (q i) (q j)) : colors i ≠ colors j := by
    have chord (h : G.Adj (q 0) (q 2)) : a ≠ c := hac (by simp [e,h])
    fin_cases i <;> fin_cases j <;>
      first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hcd |
        exact hcd.symm | exact hda | exact hda.symm | exact chord edge |
        exact (chord edge.symm).symm | exact (h13 edge).elim | exact (h13 edge.symm).elim |
        exact (G.loopless.irrefl _ edge).elim
  let final (x : V) := if h : ∃ i, q i = x then colors h.choose else col x
  have on (i : Fin 4) : final (q i) = colors i := by
    have hex : ∃ j, q j = q i := ⟨i,rfl⟩
    simp only [final, dif_pos hex]
    rw [hinj hex.choose_spec]
  have off {x : V} (h : x ∉ core) : final x = col x := by
    have hex : ¬ ∃ i, q i = x := by rintro ⟨i,rfl⟩; exact h (mem_image_of_mem _ (mem_univ _))
    simp [final,hex]
  have cross (i : Fin 4) {y : V} (hy : y ∉ core) (edge : G.Adj (q i) y) :
      colors i ≠ col y := by
    intro clash
    apply (mem_sdiff.mp (allowed i)).2
    rw [clash]
    exact mem_image_of_mem col (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr edge, hy⟩)
  refine ⟨SimpleGraph.Coloring.mk final ?_⟩
  intro x y edge
  by_cases hx : x ∈ core <;> by_cases hy : y ∈ core
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    simpa only [on] using good i j edge
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [on,off hy]
    exact cross i hy edge
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [off hx,on]
    exact (cross j hx edge.symm).symm
  · rw [off hx,off hy]
    exact outside x hx y hy edge

end

section

/-- A commuting square with at most one diagonal gives a Brooks coloring at degree six. -/
theorem colorable_of_square {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (maxDeg : ∀ v, G.degree v ≤ 6) (q : Fin 4 → V)
    (hinj : Function.Injective q) (h01 : G.Adj (q 0) (q 1)) (h12 : G.Adj (q 1) (q 2))
    (h23 : G.Adj (q 2) (q 3)) (h30 : G.Adj (q 3) (q 0)) (h13 : ¬ G.Adj (q 1) (q 3)) :
    G.Colorable 6 := by
  classical
  obtain ⟨col, outside⟩ := exterior_coloring G conn.preconnected (by decide : 0 < 6) maxDeg
    (Finset.univ.image q) ⟨q 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  exact extend_square G maxDeg q hinj h01 h12 h23 h30 h13 col outside square_lists

end

section

/-- If the neighbors of `1` fail to form a clique, there are two noninverse
generators whose quotient is missing. Their commuting square has at most one
diagonal. Only three or more neighbors and the absence of involutions are needed. -/
theorem cayley_square_pair {G : Type*} [CommGroup G] (S : Finset G)
    (hsize : 2 < S.card) (hsym : ∀ a ∈ S, a⁻¹ ∈ S)
    (hnoself : ∀ a ∈ S, a * a ≠ 1)
    (hmissing : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x / y ∉ S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a * b ≠ 1 ∧ a / b ∉ S := by
  classical
  by_contra hex
  have opposite {a b : G} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b)
      (hgap : a / b ∉ S) : a * b = 1 := by
    by_contra h
    exact hex ⟨a, ha, b, hb, hne, h, hgap⟩
  obtain ⟨x, hx, y, hy, hxy, hgap⟩ := hmissing
  have hy' := eq_inv_of_mul_eq_one_right (opposite hx hy hxy hgap)
  subst y
  have square_gap : x*x ∉ S := by simpa only [div_inv_eq_mul] using hgap
  obtain ⟨b, hb, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (Finset.card_le_two (a := x) (b := x⁻¹)) hsize)
  have hbx : b ≠ x := fun e => hout (e ▸ Finset.mem_insert_self ..)
  have hbxi : b ≠ x⁻¹ := fun e => hout (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have p : b*x ∈ S := by
    rw [← div_inv_eq_mul]
    by_contra h
    exact hbx (by simpa using (mul_eq_one_iff_eq_inv.mp (opposite hb (hsym _ hx) hbxi h)))
  have m : b/x ∈ S := by
    by_contra h
    exact hbxi (mul_eq_one_iff_eq_inv.mp (opposite hb hx hbx h))
  have distinct : b*x ≠ b/x := by
    intro e
    have eqinv : x = x⁻¹ := mul_left_cancel (by simpa only [div_eq_mul_inv] using e)
    exact hnoself x hx (mul_eq_one_iff_eq_inv.mpr eqinv)
  have gap : (b*x)/(b/x) ∉ S := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using square_gap
  have := opposite p m distinct gap
  exact hnoself b hb (by simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this)

/-- If all neighbors of the identity are adjacent to one another, the closed
neighborhood is a subgroup of size `S.card + 1`. Lagrange's theorem then
controls the order of each generator. -/
theorem cayley_missing_pair_of_exponent {G : Type*} [Group G] (S : Finset G)
    (hone : 1 ∉ S) (hsym : ∀ a ∈ S, a⁻¹ ∈ S)
    (hpow : ¬ ∀ a ∈ S, a ^ (S.card + 1) = 1) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x / y ∉ S := by
  classical
  by_contra hmissing
  have hpair {x y : G} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : x / y ∈ S := by
    by_contra hgap
    exact hmissing ⟨x, hx, y, hy, hne, hgap⟩
  let T : Finset G := insert 1 S
  have ht : (1 : G) ∈ T := Finset.mem_insert_self ..
  have closed (x : G) (hx : x ∈ T) (y : G) (hy : y ∈ T) : x*y⁻¹ ∈ T := by
    by_cases e : x = y
    · simpa [e] using ht
    rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (e rfl).elim
    · simpa only [one_mul] using (Finset.mem_insert_of_mem (hsym _ hy) : y⁻¹ ∈ T)
    · simpa only [inv_one, mul_one] using (Finset.mem_insert_of_mem hx : x ∈ T)
    · exact Finset.mem_insert_of_mem (by simpa only [div_eq_mul_inv] using hpair hx hy e)
  let H : Subgroup G := Subgroup.ofDiv (↑T : Set G) ⟨1, ht⟩ closed
  have hcard : Nat.card H = S.card + 1 := by
    change Nat.card ↥T = S.card + 1
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_insert_of_notMem hone]
  apply hpow
  intro a ha
  let a' : H := ⟨a, Finset.mem_insert_of_mem ha⟩
  have h := pow_card_eq_one' (x := a')
  rw [hcard] at h
  exact congrArg Subtype.val h

end

section

open Finset SimpleGraph

private theorem four_injective {T : Type*} {w x y z : T}
    (h01 : w ≠ x) (h02 : w ≠ y) (h03 : w ≠ z) (h12 : x ≠ y) (h13 : x ≠ z) (h23 : y ≠ z) :
    Function.Injective (![w,x,y,z] : Fin 4 → T) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

universe u

theorem six_with_square {G : Type u} [CommGroup G] [Finite G]
    (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hne : 1 ∉ S) (hcard : S.card ≤ 6)
    {a b : G} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hprod : a*b ≠ 1) (hgap : a/b ∉ S) :
    ∃ col : G → Fin 6, ∀ s ∈ S, ∀ x, col (s*x) ≠ col x := by
  classical
  let _ := Fintype.ofFinite G
  let K : SimpleGraph G := {
    Adj := fun x y => x / y ∈ S
    symm := ⟨fun x y h => by simpa using hsym (x/y) h⟩
    loopless := ⟨fun x => by simpa using hne⟩ }
  have adj {x y : G} : K.Adj x y ↔ x/y ∈ S := Iff.rfl
  have deg (x : G) : K.degree x ≤ 6 := by
    rw [← K.card_neighborFinset_eq_degree]
    have sub : K.neighborFinset x ⊆ S.image (fun s => s*x) := by
      intro y hy
      exact mem_image.mpr ⟨y/x, adj.mp ((K.mem_neighborFinset x y).mp hy).symm, div_mul_cancel y x⟩
    exact (card_le_card sub).trans (card_image_le.trans hcard)
  have coloring : K.Colorable 6 := by
    apply colorable_iff_forall_connectedComponent.mpr
    intro C
    let _ := Fintype.ofFinite C
    obtain ⟨z,hz⟩ := C.nonempty_supp
    have e01 : K.Adj z (a*z) := by
      apply adj.mpr
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hsym a ha
    have e12 : K.Adj (a*z) (a*b*z) := by
      apply adj.mpr
      have e : a / (a*b) = b⁻¹ := calc
        a / (a*b) = (1*a)/(b*a) := by rw [one_mul, mul_comm b a]
        _ = b⁻¹ := by rw [mul_div_mul_right_eq_div, one_div]
      rw [mul_div_mul_right_eq_div, e]
      exact hsym b hb
    have e23 : K.Adj (a*b*z) (b*z) := by
      apply adj.mpr
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using ha
    have e30 : K.Adj (b*z) z := by
      apply adj.mpr
      simpa using hb
    have e13 : ¬ K.Adj (a*z) (b*z) := by
      rw [adj]
      simpa only [mul_div_mul_right_eq_div] using hgap
    let v0 : C := ⟨z,hz⟩
    let v1 : C := ⟨a*z,C.mem_supp_of_adj_mem_supp hz e01⟩
    let v2 : C := ⟨a*b*z,C.mem_supp_of_adj_mem_supp v1.property e12⟩
    let v3 : C := ⟨b*z,C.mem_supp_of_adj_mem_supp hz e30.symm⟩
    have inj : Function.Injective (![v0,v1,v2,v3] : Fin 4 → C) := by
      apply four_injective
      · exact fun e => e01.ne (congrArg Subtype.val e)
      · intro eq
        have he : 1*z = (a*b)*z := (one_mul z).trans (congrArg Subtype.val eq)
        exact hprod (mul_right_cancel he).symm
      · exact fun e => e30.ne.symm (congrArg Subtype.val e)
      · exact fun e => e12.ne (congrArg Subtype.val e)
      · exact fun e => hab (mul_right_cancel (congrArg Subtype.val e))
      · exact fun e => e23.ne (congrArg Subtype.val e)
    have cdeg (v : C) : C.toSimpleGraph.degree v ≤ 6 := by
      apply le_trans _ (deg v.val)
      rw [← C.toSimpleGraph.card_neighborFinset_eq_degree, ← K.card_neighborFinset_eq_degree]
      apply card_le_card_of_injOn (fun w : C => w.val) _ Subtype.val_injective.injOn
      intro y hy
      exact (K.mem_neighborFinset ..).mpr ((C.toSimpleGraph.mem_neighborFinset ..).mp hy)
    exact colorable_of_square C.toSimpleGraph C.connected_toSimpleGraph cdeg ![v0,v1,v2,v3]
      inj e01 e12 e23 e30 e13
  obtain ⟨col⟩ := coloring
  refine ⟨col,fun s hs x => col.valid (adj.mpr ?_)⟩
  simpa using hs

/-- Six colors separate all the directions if the six distinct neighbors are
noninvolutions and their induced graph is missing an edge. -/
theorem cayley_six {G : Type*} [CommGroup G] [Finite G] (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hne : 1 ∉ S) (hcard : S.card ≤ 6)
    (hsix : S.card = 6 → (∀ s ∈ S, s*s ≠ 1) ∧ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x/y ∉ S) :
    ∃ col : G → Fin 6, ∀ s ∈ S, ∀ x, col (s*x) ≠ col x := by
  by_cases small : S.card ≤ 5
  · exact sparse_six S hsym hne small
  obtain ⟨hinv, hmissing⟩ := hsix (by omega)
  obtain ⟨a, ha, b, hb, hab, hp, hgap⟩ :=
    cayley_square_pair S (by omega) hsym hinv hmissing
  exact six_with_square S hsym hne hcard ha hb hab hp hgap

end

section

open Finset


/-- A clique of size seven exhausts the degree bound. Its right translate through the
identity is precisely the set of signed directions, and this set is a subgroup. -/
theorem clique_seven_subgroup {G : Type*} [Group G] (g : Fin 3 → G) (C : Finset G)
    (hc : C.card = 7) (clique : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      ∃ i, y = g i * x ∨ y = (g i)⁻¹ * x) :
    Function.Injective ((![1, g 0, (g 0)⁻¹, g 1, (g 1)⁻¹, g 2, (g 2)⁻¹] : Fin 7 → G)) ∧
    ∃ H : Subgroup G, Nat.card H = 7 ∧ ∀ x, x ∈ H ↔ ∃ j, (![1, g 0, (g 0)⁻¹, g 1, (g 1)⁻¹, g 2, (g 2)⁻¹] : Fin 7 → G) j = x := by
  classical
  let D := univ.image ((![1, g 0, (g 0)⁻¹, g 1, (g 1)⁻¹, g 2, (g 2)⁻¹] : Fin 7 → G))
  have directions (x : G) : x ∈ D ↔ ∃ j, (![1, g 0, (g 0)⁻¹, g 1, (g 1)⁻¹, g 2, (g 2)⁻¹] : Fin 7 → G) j = x := by
    simp [D]
  have identity : (1 : G) ∈ D := (directions _).2 ⟨0, rfl⟩
  have pos (i : Fin 3) : g i ∈ D := by
    apply (directions _).2
    fin_cases i
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨5, rfl⟩
  have neg (i : Fin 3) : (g i)⁻¹ ∈ D := by
    apply (directions _).2
    fin_cases i
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨6, rfl⟩
  have quotient (x : G) (hx : x ∈ C) (y : G) (hy : y ∈ C) : y * x⁻¹ ∈ D := by
    by_cases he : x = y
    · simpa [he] using identity
    · obtain ⟨i, h | h⟩ := clique x hx y hy he
      · simpa [h, mul_assoc] using pos i
      · simpa [h, mul_assoc] using neg i
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < C.card by omega)
  let T := C.image (fun x => x * a⁻¹)
  have tcard : T.card = 7 := by
    exact (card_image_of_injective C (fun _ _ e => mul_right_cancel e)).trans hc
  have sub : T ⊆ D := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    exact quotient a ha b hb
  have bound : D.card ≤ 7 := by
    simpa [D] using (card_image_le (s := univ) (f := (![1, g 0, (g 0)⁻¹, g 1, (g 1)⁻¹, g 2, (g 2)⁻¹] : Fin 7 → G)))
  have full : T = D := eq_of_subset_of_card_le sub (by omega)
  have dcard : D.card = 7 := full ▸ tcard
  have hinj := card_image_iff.mp (show (univ.image ((![1, g 0, (g 0)⁻¹, g 1, (g 1)⁻¹, g 2, (g 2)⁻¹] : Fin 7 → G))).card = univ.card by
    simpa only [card_univ, Fintype.card_fin] using dcard)
  refine ⟨fun i j he => hinj (by simp) (by simp) he, ?_⟩
  have closed (x : G) (hx : x ∈ D) (y : G) (hy : y ∈ D) : x * y⁻¹ ∈ D := by
    rw [← full] at hx hy
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
    simpa [mul_assoc] using quotient s hs r hr
  let H := Subgroup.ofDiv (D : Set G) ⟨1, identity⟩ closed
  refine ⟨H, ?_, fun x => directions x⟩
  change Nat.card {x // x ∈ D} = 7
  simpa [Nat.card_eq_fintype_card] using dcard

end

section

private theorem classify_seven_exponents :
    ∀ i j : Fin 7,
      Function.Injective (![0,1,6,i,-i,j,-j] : Fin 7 → Fin 7) →
      ((i=2 ∨ i=5) ∧ (j=3 ∨ j=4)) ∨ ((j=2 ∨ j=5) ∧ (i=3 ∨ i=4)) := by
  decide +kernel

/-- Given the six distinct signed directions, choosing the first as generator fixes
one inverse pair. The other two inverse pairs have exponents ±2 and ±3. -/
theorem seventh_root_choices {G : Type*} [Group G] (a b c : G) (ha : a^7 = 1)
    (hd : Function.Injective (![1,a,a⁻¹,b,b⁻¹,c,c⁻¹] : Fin 7 → G))
    (hb : ∃ i : Fin 7, a^i.val = b) (hc : ∃ j : Fin 7, a^j.val = c) :
    ((b=a^2 ∨ b=a^5) ∧ (c=a^3 ∨ c=a^4)) ∨
    ((c=a^2 ∨ c=a^5) ∧ (b=a^3 ∨ b=a^4)) := by
  obtain ⟨i, rfl⟩ := hb
  obtain ⟨j, rfl⟩ := hc
  have negPow (n : Fin 7) : a^(-n).val = (a^n.val)⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    rw [← pow_add]
    fin_cases n <;> first | exact ha | exact pow_zero a
  let exps : Fin 7 → Fin 7 := ![0,1,6,i,-i,j,-j]
  have eval_exp (k : Fin 7) :
      a^(exps k).val = (![1,a,a⁻¹,a^i.val,(a^i.val)⁻¹,a^j.val,(a^j.val)⁻¹] : Fin 7 → G) k := by
    fin_cases k
    · exact pow_zero a
    · exact pow_one a
    · change a^6 = a⁻¹
      simpa using negPow 1
    · rfl
    · exact negPow i
    · rfl
    · exact negPow j
  have hExps : Function.Injective exps := by
    intro k l eqn
    apply hd
    rw [← eval_exp, ← eval_exp, eqn]
  rcases classify_seven_exponents i j hExps with h | h
  · left
    obtain ⟨hi,hj⟩ := h
    exact ⟨hi.imp (fun e => by rw [e]; rfl) (fun e => by rw [e]; rfl),
           hj.imp (fun e => by rw [e]; rfl) (fun e => by rw [e]; rfl)⟩
  · right
    obtain ⟨hj,hi⟩ := h
    exact ⟨hj.imp (fun e => by rw [e]; rfl) (fun e => by rw [e]; rfl),
           hi.imp (fun e => by rw [e]; rfl) (fun e => by rw [e]; rfl)⟩

/-- A subgroup of cardinality seven supplies the generator and its exponents. -/
theorem seventh_root_choices_of_card {G : Type*} [Group G] (a b c : G)
    (hd : Function.Injective (![1,a,a⁻¹,b,b⁻¹,c,c⁻¹] : Fin 7 → G))
    (H : Subgroup G) (hH : Nat.card H = 7) (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) :
    a^7=1 ∧
    (((b=a^2 ∨ b=a^5) ∧ (c=a^3 ∨ c=a^4)) ∨
     ((c=a^2 ∨ c=a^5) ∧ (b=a^3 ∨ b=a^4))) := by
  let aa : H := ⟨a,ha⟩
  have ha1 : aa ≠ 1 := by
    intro eqn
    have impossible := @hd 1 0 (congrArg Subtype.val eqn)
    exact (by decide : (1 : Fin 7) ≠ 0) impossible
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have pow7 : aa^7 = 1 := hH ▸ pow_card_eq_one' (x := aa)
  have zero : a^7=1 := congrArg Subtype.val pow7
  have represent (x : H) : ∃ i : Fin 7, a^i.val = (x:G) := by
    obtain ⟨n, hn⟩ := mem_powers_of_prime_card hH (g' := x) ha1
    refine ⟨⟨n%7, Nat.mod_lt _ (by decide)⟩, ?_⟩
    have reduced := pow_mod_natCard aa n
    rw [hH] at reduced
    exact congrArg Subtype.val (reduced.trans hn)
  exact ⟨zero, seventh_root_choices a b c zero hd (represent ⟨b,hb⟩) (represent ⟨c,hc⟩)⟩

end

section

/-- The multipliers forced by a repeated coordinate obey this symmetric identity. -/
theorem repeated_ratio_identity {K : Type*} [Field K] {a b c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    let r := -(b+c)/a
    let s := -(a+c)/b
    let t := -(a+b)/c
    r+s+t = 2+r*s*t := by
  dsimp only
  field_simp
  ring

/-- No signed choice from the second and third inverse pairs of seventh
roots can satisfy the repeated-coordinate identity when 14 is nonzero. -/
theorem seventh_pair_obstruction {K : Type*} [Field K] (hn : (14 : K) ≠ 0)
    {z b c : K} (seven : z^7 = 1) (nontrivial : z ≠ 1)
    (hb : b = z^2 ∨ b = z^5) (hc : c = z^3 ∨ c = z^4) :
    z+b+c ≠ 2+z*b*c := by
  have cyclo : z^6+z^5+z^4+z^3+z^2+z+1 = 0 := by
    have prod : (z-1)*(z^6+z^5+z^4+z^3+z^2+z+1) = 0 := by
      linear_combination seven
    exact (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr nontrivial)
  intro eqn
  apply hn
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · linear_combination
      (-3*z^5+z^4-2*z^3+5*z^2+z)*cyclo - (3*z^5+2*z^4+4*z^3+2*z^2+3*z+7)*eqn
  · linear_combination
      (-z^5+z^4-z^3+z^2-4*z+6)*cyclo - (z^4+z^2+z+4)*eqn
  · linear_combination
      (-z^8+z^6+2*z^5-3*z^4-3*z^3+5*z^2-3*z+4)*cyclo -
      (z^5+z^4-2*z^2+2*z+5)*eqn
  · linear_combination
      (-z^9+z^8+3*z^7-2*z^6-4*z^4+4*z^3-5*z^2+6)*cyclo -
      (z^5-3*z^3-z^2-z+4)*eqn

theorem fourteen_ne_zero {p : ℕ} (hp : Nat.Prime p) (large : 7 < p) :
    (14 : ZMod p) ≠ 0 := by
  intro h
  have divides := (ZMod.natCast_eq_zero_iff 14 p).mp h
  have factors : p ∣ 2 ∨ p ∣ 7 := hp.dvd_mul.mp (show p ∣ 2*7 from divides)
  rcases factors with h | h
  · have := Nat.le_of_dvd (by decide : 0<2) h
    omega
  · have := Nat.le_of_dvd (by decide : 0<7) h
    omega

end

section

/-- Over any field in which 14 is nonzero, the three repeated-coordinate
multipliers cannot generate a complete seven-vertex component. -/
theorem no_seven_clique {K : Type*} [Field K] (hn : (14 : K) ≠ 0)
    (g : Fin 3 → Kˣ)
    (rel : (g 0 : K)+(g 1 : K)+(g 2 : K) = 2+(g 0 : K)*(g 1 : K)*(g 2 : K))
    (C : Finset Kˣ) (card : C.card = 7) :
    ¬ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ i, y=g i*x ∨ y=(g i)⁻¹*x) := by
  intro clique
  obtain ⟨inj,H,cardH,mem⟩ := clique_seven_subgroup g C card clique
  have h0 : g 0 ∈ H := (mem _).2 ⟨1,rfl⟩
  have h1 : g 1 ∈ H := (mem _).2 ⟨3,rfl⟩
  have h2 : g 2 ∈ H := (mem _).2 ⟨5,rfl⟩
  have hn0 : (g 0 : K) ≠ 1 := by
    intro h
    have eqn : g 0 = 1 := Units.ext h
    have bad := @inj 1 0 eqn
    exact (by decide : (1 : Fin 7) ≠ 0) bad
  obtain ⟨seven,signs⟩ := seventh_root_choices_of_card (g 0) (g 1) (g 2) inj H cardH h0 h1 h2
  have seven' : (g 0 : K)^7 = 1 := congrArg Units.val seven
  have liftChoice (v : Kˣ) (m n : ℕ) (h : v=(g 0)^m ∨ v=(g 0)^n) :
      (v : K)=(g 0 : K)^m ∨ (v : K)=(g 0 : K)^n :=
    h.imp (fun e => congrArg Units.val e) (fun e => congrArg Units.val e)
  rcases signs with ⟨b,c⟩ | ⟨c,b⟩
  · exact seventh_pair_obstruction hn seven' hn0 (liftChoice _ _ _ b) (liftChoice _ _ _ c) rel
  · apply seventh_pair_obstruction hn seven' hn0 (liftChoice _ _ _ c) (liftChoice _ _ _ b)
    linear_combination rel

end

section

/-- If the six signed directions are distinct, some two directions are
nonadjacent. Otherwise the closed neighborhood of 1 would be a seven-clique. -/
theorem gap_for_ratio_identity {K : Type*} [Field K] [DecidableEq Kˣ]
    (hn : (14 : K) ≠ 0) (g : Fin 3 → Kˣ) (hg : ∀ i, g i ≠ 1)
    (rel : (g 0 : K)+(g 1 : K)+(g 2 : K) = 2+(g 0 : K)*(g 1 : K)*(g 2 : K))
    (full : ((Finset.univ.image g ∪ Finset.univ.image (fun i => (g i)⁻¹))).card = 6) :
    ∃ a ∈ (Finset.univ.image g ∪ Finset.univ.image (fun i => (g i)⁻¹)), ∃ b ∈ (Finset.univ.image g ∪ Finset.univ.image (fun i => (g i)⁻¹)), a ≠ b ∧ a/b ∉ (Finset.univ.image g ∪ Finset.univ.image (fun i => (g i)⁻¹)) := by
  let S := (Finset.univ.image g ∪ Finset.univ.image (fun i => (g i)⁻¹))
  obtain ⟨_,sym,nonone,_,_⟩ := ratio_directions_facts g hg
  by_contra missing
  have pair {a b : Kˣ} (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b) : a/b ∈ S := by
    by_contra h
    exact missing ⟨a,ha,b,hb,ne,h⟩
  have seven : (insert 1 S).card = 7 := by
    rw [Finset.card_insert_of_notMem nonone, full]
  apply no_seven_clique hn g rel (insert 1 S) seven
  intro x hx y hy ne
  have quot : y/x ∈ S := by
    rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (ne rfl).elim
    · simpa using hy
    · simpa only [one_div] using sym x hx
    · exact pair hy hx ne.symm
  rcases (mem_ratio_directions_iff g _).mp quot with ⟨i,e⟩ | ⟨i,e⟩
  · exact ⟨i, Or.inl (by rw [e, div_mul_cancel])⟩
  · exact ⟨i, Or.inr (by rw [e, div_mul_cancel])⟩

end

section

/-- Six colors suffice for three multiplicative directions satisfying the
identity forced by a solution with repeated coordinates. -/
theorem six_for_ratio_identity {K : Type*} [Field K] [Finite K]
    (hn : (14 : K) ≠ 0) (g : Fin 3 → Kˣ) (hg : ∀ i, g i ≠ 1)
    (rel : (g 0 : K)+(g 1 : K)+(g 2 : K) = 2+(g 0 : K)*(g 1 : K)*(g 2 : K)) :
    ∃ col : Kˣ → Fin 6, ∀ i x, col (g i * x) ≠ col x := by
  classical
  obtain ⟨steps,sym,nonone,cap,noself⟩ := ratio_directions_facts g hg
  obtain ⟨col,proper⟩ := cayley_six ((Finset.univ.image g ∪ Finset.univ.image (fun i => (g i)⁻¹))) sym nonone cap
    (fun full => ⟨noself full,gap_for_ratio_identity hn g hg rel full⟩)
  exact ⟨col, fun i x => proper _ (steps i) x⟩

end

section

/-- The ratio assigned to a singleton coordinate is uniquely determined by
the other two equal variables. -/
private theorem repeated_coordinate {K : Type*} [Field K] (a b c x y r : Kˣ)
    (ev : (r : K) = -((a : K)+b)/c)
    (zero : (a : K)*x + (b : K)*x + (c : K)*y = 0) : y = r*x := by
  have rc : (r : K)*c = -((a : K)+b) := ev ▸ div_mul_cancel₀ _ c.ne_zero
  apply Units.ext
  change (y : K) = (r : K)*x
  apply mul_right_cancel₀ c.ne_zero
  linear_combination zero - (x : K)*rc

/-- An arithmetic-compatible ratio coloring suffices. This interface
retains the relation between the three ratios forced by the coefficients. -/
theorem exclude_repetitions_with_identity {K : Type*} [Field K] {t : ℕ}
    (color : ∀ (g : Fin 3 → Kˣ), (∀ i, g i ≠ 1) →
      (g 0 : K) + g 1 + g 2 = 2 + (g 0 : K) * g 1 * g 2 →
      ∃ col : Kˣ → Fin t, ∀ i x, col (g i*x) ≠ col x)
    (u : Fin 3 → Kˣ)
    (hs : ∀ I : Finset (Fin 3), I.Nonempty → ∑ i ∈ I, (u i : K) ≠ 0) :
    ∃ col : Kˣ → Fin t, ∀ x : Fin 3 → Kˣ, (∀ i j, col (x i) = col (x j)) →
      (∑ i, (u i : K) * x i) = 0 → Function.Injective x := by
  have h01 : (u 0 : K) + u 1 ≠ 0 := by simpa using hs {0,1} (by decide)
  have h02 : (u 0 : K) + u 2 ≠ 0 := by simpa using hs {0,2} (by decide)
  have h12 : (u 1 : K) + u 2 ≠ 0 := by simpa using hs {1,2} (by decide)
  have ht : (u 0 : K) + u 1 + u 2 ≠ 0 := by
    simpa only [Fin.sum_univ_three] using hs Finset.univ (by decide)
  let ratio (a b c : Kˣ) (h : (a : K)+b ≠ 0) : Kˣ :=
    Units.mk0 (-((a : K)+b)/c) (div_ne_zero (neg_ne_zero.mpr h) c.ne_zero)
  let g := (![ratio (u 1) (u 2) (u 0) h12, ratio (u 0) (u 2) (u 1) h02,
    ratio (u 0) (u 1) (u 2) h01] : Fin 3 → Kˣ)
  have ratio_ne (a b c : Kˣ) (h : (a : K)+b ≠ 0) (s : (a : K)+b+c ≠ 0) :
      ratio a b c h ≠ 1 := by
    intro one
    have e : -((a : K)+b)/c = 1 := congrArg (fun w : Kˣ => (w : K)) one
    have ec := (div_eq_iff c.ne_zero).mp e
    exact s (by linear_combination -ec)
  have hn (i : Fin 3) : g i ≠ 1 := by
    fin_cases i
    · exact ratio_ne _ _ _ h12 (by convert ht using 1; ring)
    · exact ratio_ne _ _ _ h02 (by convert ht using 1; ring)
    · exact ratio_ne _ _ _ h01 ht
  have ident : (g 0 : K)+g 1+g 2 = 2+(g 0 : K)*g 1*g 2 :=
    repeated_ratio_identity (u 0).ne_zero (u 1).ne_zero (u 2).ne_zero
  obtain ⟨col, good⟩ := color g hn ident
  refine ⟨col, ?_⟩
  intro x same zero
  rw [Fin.sum_univ_three] at zero
  have block (i j : Fin 3) (eqn : x i = g i * x j) : False :=
    good i (x j) (eqn ▸ same i j)
  have n01 : x 0 ≠ x 1 := by
    intro e
    exact block 2 0 (repeated_coordinate (u 0) (u 1) (u 2) _ _ _ rfl (by simpa only [← e] using zero))
  have n02 : x 0 ≠ x 2 := by
    intro e
    exact block 1 0 (repeated_coordinate (u 0) (u 2) (u 1) _ _ _ rfl (by rw [← e] at zero; linear_combination zero))
  have n12 : x 1 ≠ x 2 := by
    intro e
    exact block 0 1 (repeated_coordinate (u 1) (u 2) (u 0) _ _ _ rfl (by rw [← e] at zero; linear_combination zero))
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact False.elim (n01 h)
    | exact False.elim (n01 h.symm)
    | exact False.elim (n02 h)
    | exact False.elim (n02 h.symm)
    | exact False.elim (n12 h)
    | exact False.elim (n12 h.symm)

end

end Green21Repeated

open Green21Repeated

theorem OMA.solution : OMA.R_Green21_green_21_variants_fox_kleitman_modular_R1_H1_R1.H2 := by
  intro p hp large u _ no_subsum _
  let : Fact p.Prime := ⟨hp⟩
  apply exclude_repetitions_with_identity _ u no_subsum
  intro g ne identity
  exact six_for_ratio_identity (fourteen_ne_zero hp (by omega)) g ne identity
