import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1
import Mathlib

/-! Fan energy versus the ordered pair deficit. Radius coloring, degree bounds,
and cardinal exchange use the original refined reduction by @bnb9001, with
the geometric chord bound of @ivillar and @Genbox and the finite counts of
Marcus Buffett and @lettucrisp. -/

namespace OMA.FanEnergy37
open Finset OMA.DenseMany
open scoped Classical

variable {α : Type*} [DecidableEq α]

private noncomputable def n {β : Type*} (S : Finset β) (c : β → ℝ) (r : ℝ) : ℕ :=
  (S.filter fun x => c x = r).card

private noncomputable def pairs {β : Type*} [DecidableEq β] (S : Finset β) (c : β → ℝ) : ℕ :=
  ((S ×ˢ S).filter fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1).card

private lemma fiber_sum {β : Type*} (S : Finset β) (c : β → ℝ) (R : Finset ℝ)
    (hr : ∀ x ∈ S, c x ∈ R) (w : ℝ → ℕ) :
    (∑ x ∈ S, w (c x)) = ∑ r ∈ R, n S c r * w r := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := c) (t := R) hr]
  apply sum_congr rfl
  intro r _
  calc
    _ = ∑ _x ∈ S.filter (fun x => c x = r), w r :=
      sum_congr rfl fun x hx => congrArg w (mem_filter.mp hx).2
    _ = _ := by simp [n]

private lemma pairs_by_color {β : Type*} [DecidableEq β] (S : Finset β)
    (c : β → ℝ) (R : Finset ℝ) (hr : ∀ x ∈ S, c x ∈ R) :
    pairs S c = ∑ r ∈ R, n S c r * (n S c r - 1) := by
  classical
  unfold pairs
  rw [card_filter_prod S S (fun p q => q ≠ p ∧ c q = c p)]
  calc
    _ = ∑ p ∈ S, (n S c (c p) - 1) := by
      apply sum_congr rfl
      intro p hp
      have e : S.filter (fun q => q ≠ p ∧ c q = c p) =
          (S.filter fun q => c q = c p).erase p := by
        ext q
        simp only [mem_filter, mem_erase]
        tauto
      have inClass : p ∈ S.filter (fun q => c q = c p) := mem_filter.mpr ⟨hp, rfl⟩
      rw [e, card_erase_of_mem inClass] <;> rfl
    _ = _ := fiber_sum S c R hr (fun r => n S c r - 1)

private lemma star_card (X : Finset α) (a : α) (ha : a ∈ X) (k : ℕ)
    (hk : 1 ≤ k) :
    ((X.powersetCard k).filter (a ∈ ·)).card = (X.card - 1).choose (k - 1) := by
  rw [← show ((X.powersetCard k).filter (({a} : Finset α) ⊆ ·)) =
      (X.powersetCard k).filter (a ∈ ·) by simp only [singleton_subset_iff]]
  rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simpa using hk), card_singleton]

private lemma colored (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ P ⊆ X, P.card = 2 → ∀ r, ((X \ P).filter fun z => c (insert z P) = r).card ≤ 2) :
    (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (n ((X.powersetCard 3).filter (a ∈ ·)) c (c T) - 1)) +
      18 * (∑ P ∈ X.powersetCard 2, (34 - pairs ((X.powersetCard 3).filter (P ⊆ ·)) c))
      ≤ 803862 := by
  classical
  let T := X.powersetCard 3
  let P := X.powersetCard 2
  let R := T.image c
  let V (a : α) := T.filter (a ∈ ·)
  let L (a : α) := P.filter (a ∈ ·)
  let C (p : Finset α) := T.filter (p ⊆ ·)
  let E (a : α) := ∑ t ∈ V a, (n (V a) c (c t) - 1)
  let K (p : Finset α) := pairs (C p) c
  have rV (a : α) (t) (ht : t ∈ V a) : c t ∈ R := mem_image_of_mem c (mem_filter.mp ht).1
  have rC (p : Finset α) (t) (ht : t ∈ C p) : c t ∈ R := mem_image_of_mem c (mem_filter.mp ht).1
  have loc (a) (ha : a ∈ X) : 2 * E a ≤ 34 * 630 + 18 * ∑ p ∈ L a, K p := by
    have allV : (V a).card = 630 := by
      change ((X.powersetCard 3).filter (a ∈ ·)).card = 630
      rw [star_card X a ha 3 (by decide), hX] <;> decide
    have allL : (L a).card = 36 := by
      change ((X.powersetCard 2).filter (a ∈ ·)).card = 36
      rw [star_card X a ha 2 (by decide), hX] <;> decide
    have mass : (∑ r ∈ R, n (V a) c r) = 630 := by
      have s := fiber_sum (V a) c R (rV a) (fun _ => 1)
      simpa [allV] using s.symm
    have en : E a = ∑ r ∈ R, n (V a) c r * (n (V a) c r - 1) :=
      fiber_sum (V a) c R (rV a) (fun r => n (V a) c r - 1)
    have one (r : ℝ) (_hr : r ∈ R) : 2 * (n (V a) c r * (n (V a) c r - 1)) ≤
        34 * n (V a) c r + 18 * ∑ p ∈ L a, n (C p) c r * (n (C p) c r - 1) := by
      let F := (V a).filter fun t => c t = r
      have edges_count : (∑ p ∈ L a, n (C p) c r) = 2 * F.card := by
        have side (p) (hp : p ∈ L a) : (F.filter (p ⊆ ·)).card = n (C p) c r := by
          unfold n
          congr 1
          ext t
          simp only [F, V, C, mem_filter]
          have ap := (mem_filter.mp hp).2
          exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩,
            fun h => ⟨⟨⟨h.1.1, h.1.2 ap⟩, h.2⟩, h.1.2⟩⟩
        have two (t) (ht : t ∈ F) : ((L a).filter (· ⊆ t)).card = 2 := by
          obtain ⟨hV, _⟩ := mem_filter.mp ht
          obtain ⟨tx, at'⟩ := mem_filter.mp hV
          obtain ⟨tx, t3⟩ := mem_powersetCard.mp tx
          have e : (L a).filter (· ⊆ t) = (t.powersetCard 2).filter (a ∈ ·) := by
            ext p
            simp only [L, P, mem_filter, mem_powersetCard]
            exact ⟨fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩,
              fun h => ⟨⟨⟨h.1.1.trans tx, h.1.2⟩, h.2⟩, h.1.1⟩⟩
          rw [e, star_card t a at' 2 (by decide), t3] <;> decide
        have ex := exchange (L a) F (fun p t => p ⊆ t)
        rw [sum_congr rfl side, sum_congr rfl two, sum_const, smul_eq_mul] at ex
        simpa [Nat.mul_comm] using ex
      have cap : n (V a) c r ≤ 36 := by
        simpa only [n, V, T, singleton_subset_iff] using
          vertex_fiber X c a r 36 (fan_le X c hX edges ha r)
      have pt (p) (hp : p ∈ L a) :
          2 * n (C p) c r ≤ 2 + n (C p) c r * (n (C p) c r - 1) := by
        obtain ⟨pm, _⟩ := mem_filter.mp hp
        obtain ⟨px, p2⟩ := mem_powersetCard.mp pm
        have bd : n (C p) c r ≤ 2 := edge_fiber X p c r p2 (edges p px p2 r)
        generalize n (C p) c r = j at bd ⊢
        interval_cases j <;> decide
      have incidence := sum_le_sum pt
      simp only [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, allL, edges_count] at incidence
      change 2 * (2 * n (V a) c r) ≤ 36 * 2 + _ at incidence
      by_cases small : n (V a) c r ≤ 18
      · have h := Nat.mul_le_mul_left (n (V a) c r) (show n (V a) c r - 1 ≤ 17 by omega)
        omega
      · have pred : n (V a) c r - 1 = 17 + (n (V a) c r - 18) := by omega
        have h := Nat.mul_le_mul_right (n (V a) c r - 18) cap
        rw [pred, Nat.mul_add]
        omega
    have localSum := sum_le_sum one
    simp only [← mul_sum, sum_add_distrib, mass, ← en] at localSum
    have flip : (∑ r ∈ R, ∑ p ∈ L a, n (C p) c r * (n (C p) c r - 1)) =
        ∑ p ∈ L a, K p := by
      rw [sum_comm]
      exact sum_congr rfl fun p _ => (pairs_by_color (C p) c R (rC p)).symm
    rw [flip] at localSum
    exact localSum
  have double : (∑ a ∈ X, ∑ p ∈ L a, K p) = 2 * ∑ p ∈ P, K p := by
    calc
      _ = ∑ a ∈ X, ∑ p ∈ P, if a ∈ p then K p else 0 :=
        sum_congr rfl fun a _ => by
          change (∑ p ∈ P.filter (a ∈ ·), K p) = _
          rw [sum_filter]
      _ = ∑ p ∈ P, ∑ a ∈ X, if a ∈ p then K p else 0 := sum_comm
      _ = ∑ p ∈ P, 2 * K p := by
        apply sum_congr rfl
        intro p hp
        have px := (mem_powersetCard.mp hp).1
        have e : X.filter (· ∈ p) = p := by
          ext x
          exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨px h, h⟩⟩
        rw [← sum_filter, sum_const, smul_eq_mul, e, (mem_powersetCard.mp hp).2]
      _ = _ := (mul_sum ..).symm
  have energy := sum_le_sum loc
  simp only [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hX, double] at energy
  have cut (p) (hp : p ∈ P) : K p + (34 - K p) = 34 := by
    obtain ⟨px, p2⟩ := mem_powersetCard.mp hp
    have le : K p ≤ 34 := pair_ordered_le X p c hX px p2 (edges p px p2)
    omega
  have total : (∑ p ∈ P, (K p + (34 - K p))) = ∑ _p ∈ P, 34 := sum_congr rfl cut
  have size : P.card = 666 := by dsimp only [P]; rw [card_powersetCard, hX]; decide
  rw [sum_add_distrib, sum_const, smul_eq_mul, size] at total
  change (∑ a ∈ X, E a) + 18 * (∑ p ∈ P, (34 - K p)) ≤ 803862
  omega

end OMA.FanEnergy37

open Finset EuclideanGeometry Erdos827 OMA.FanEnergy37 in
theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1.H2 := by
  classical
  intro X size gp
  obtain ⟨c, track, cap⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  have energy : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)) =
      ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
        (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) := by
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro T hT
    obtain ⟨hT3, -⟩ := mem_filter.mp hT
    congr 2
    ext U
    simp only [mem_filter]
    constructor
    · rintro ⟨hU, bU, h⟩
      exact ⟨⟨hU, bU⟩, (same T hT3 U hU).mp h⟩
    · rintro ⟨⟨hU, bU⟩, h⟩
      exact ⟨hU, bU, (same T hT3 U hU).mpr h⟩
  have defeq : (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) = ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) := by
    apply sum_congr rfl
    intro B _
    congr 2
    apply filter_congr
    intro x hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    rw [same x.1 (mem_filter.mp h1).1 x.2 (mem_filter.mp h2).1]
  rw [energy, defeq]
  exact OMA.FanEnergy37.colored X c size cap
