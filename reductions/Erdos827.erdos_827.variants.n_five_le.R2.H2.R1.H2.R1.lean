import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H2_R1

/-!
# Three common endpoints in the large collision case of Erdős 827

In the no-monochromatic-four case of the parent reduction, the ordered
collision count is at least 288600. Averaging gives an apex with at least
7800 ordered collisions. At this very apex two different radii occur at least
fourteen and thirteen times, respectively. A third factorial moment estimate also forces
three distinct radii of multiplicity at least nine whose supports contain
a common triple. The original marked pair can be kept as a separate witness.

This sharpens the two-endpoint argument of the R2 reduction. The proof
uses the imported radius coloring, link support and double counting
lemmas from R2, and Gv_card and ex_vertex_le from R2.H2.R1.
-/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H2_R1_H2_R1
open Finset EuclideanGeometry Erdos827 OMA.CircumradiusOverlap OMA.R2H2R1.Count
open scoped Classical

/- A lower tangent to the third factorial moment, truncated below nine.
For m ≥ 9 the slack is m(m-14)(m-15). -/
set_option maxHeartbeats 1000000 in
lemma moment_bound (m : ℕ) (h : m ≤ 36) :
    26 * (m * (m - 1)) ≤ 182 * m + (if 9 ≤ m then 6 * m.choose 3 else 0) := by
  interval_cases m <;> decide

/-- Three rich classes have a common triple of endpoints. -/
lemma triple_overlap {α : Type*} [DecidableEq α] (V : Finset α) (R : Finset ℝ)
    (m : ℝ → ℕ) (U : ℝ → Finset α) (size : V.card = 36)
    (total : (∑ r ∈ R, m r) = 630)
    (pairs : 7800 ≤ ∑ r ∈ R, m r * (m r - 1))
    (sub : ∀ r, U r ⊆ V) (inc : ∀ r, m r ≤ (U r).card) :
    ∃ D ∈ V.powersetCard 3, ∃ C : Finset ℝ, C.card = 3 ∧
      ∀ r ∈ C, 9 ≤ m r ∧ D ⊆ U r := by
  let L := R.filter fun r => 9 ≤ m r
  have rich : 14690 ≤ ∑ r ∈ L, (m r).choose 3 := by
    have h := sum_le_sum (s := R) fun r _ =>
      moment_bound (m r) ((inc r).trans ((card_le_card (sub r)).trans_eq size))
    rw [← mul_sum, sum_add_distrib, ← mul_sum, total, ← sum_filter, ← mul_sum] at h
    unfold L
    omega
  by_contra none
  have few (D) (hD : D ∈ V.powersetCard 3) :
      (L.filter fun r => D ⊆ U r).card ≤ 2 := by
    by_contra! h
    obtain ⟨C, hc, eq⟩ := exists_subset_card_eq (show 3 ≤
      (L.filter fun r => D ⊆ U r).card from h)
    refine none ⟨D, hD, C, eq, ?_⟩
    intro r hr
    obtain ⟨hL, hu⟩ := mem_filter.mp (hc hr)
    exact ⟨(mem_filter.mp hL).2, hu⟩
  have cap : (∑ r ∈ L, (m r).choose 3) ≤ 14280 := by
    calc
      _ ≤ ∑ r ∈ L, ((V.powersetCard 3).filter (· ⊆ U r)).card := by
        apply sum_le_sum
        intro r _
        rw [restrict_below V (U r) (sub r) 3, card_powersetCard]
        exact Nat.choose_le_choose 3 (inc r)
      _ = _ := exchange L (V.powersetCard 3) (fun r D => D ⊆ U r)
      _ ≤ ∑ _D ∈ V.powersetCard 3, 2 := sum_le_sum few
      _ = 14280 := by rw [sum_const, smul_eq_mul, card_powersetCard, size]; decide
  omega

/- At one apex there are two dense radii and a triple of common endpoints
for three rich radii. The two lists of radii may overlap. -/
set_option maxHeartbeats 1800000 in
lemma marked_apex (X : Finset ℝ²) (size : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²))
    (many : 288600 ≤ ∑ u ∈ X, ∑ T ∈ (X.powersetCard 3).filter (u ∈ ·),
      (((X.powersetCard 3).filter fun U => u ∈ U ∧ U ≠ T ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r).card)) :
    ∃ a ∈ X, let F (r : ℝ) := ((X.erase a).powersetCard 2).filter
                       fun B => OnCircleOfRadius (insert a B) r
             (∃ s t : ℝ, s ≠ t ∧ 14 ≤ (F s).card ∧ 13 ≤ (F t).card) ∧
             ∃ D ∈ (X.erase a).powersetCard 3, ∃ C : Finset ℝ, C.card = 3 ∧
               ∀ r ∈ C, 9 ≤ (F r).card ∧ D ⊆ (F r).biUnion id := by
  let T3 := X.powersetCard 3
  let score (u : ℝ²) := ∑ T ∈ T3.filter (u ∈ ·), (T3.filter fun U =>
    u ∈ U ∧ U ≠ T ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r).card
  obtain ⟨a, ha, high⟩ : ∃ a ∈ X, 7800 ≤ score a := by
    by_contra! no
    have h : (∑ u ∈ X, score u) ≤ ∑ _u ∈ X, 7799 :=
      sum_le_sum fun u hu => Nat.le_of_lt_succ (no u hu)
    rw [sum_const, smul_eq_mul, size] at h
    change 288600 ≤ ∑ u ∈ X, score u at many
    omega
  obtain ⟨c, track, edges⟩ := radius_coloring X gp
  let G := T3.filter (a ∈ ·)
  let m (r : ℝ) := (G.filter fun T => c T = r).card
  let F (r : ℝ) := ((X.erase a).powersetCard 2).filter
    fun B => OnCircleOfRadius (insert a B) r
  let L (r : ℝ) := ((X.erase a).powersetCard 2).filter fun B => c (insert a B) = r
  have eq (r : ℝ) : L r = F r := by
    apply filter_congr
    intro B hb
    obtain ⟨sub, sz⟩ := mem_powersetCard.mp hb
    have ab : a ∉ B := fun h => notMem_erase a X (sub h)
    exact track _ (insert_subset ha (sub.trans (erase_subset ..)))
      (by rw [card_insert_of_notMem ab, sz]) r
  have bm (r : ℝ) : m r ≤ (F r).card := by
    rw [← eq]
    have ge : G = (X.powersetCard 3).filter ({a} ⊆ ·) :=
      filter_congr fun _ _ => singleton_subset_iff.symm
    unfold m
    rw [ge]
    exact vertex_fiber X c a r
  have count : score a = ∑ T ∈ G, (m (c T) - 1) := by
    apply sum_congr rfl
    intro T ht
    have ht3 := mem_powersetCard.mp (mem_filter.mp ht).1
    have sels : (T3.filter fun U => a ∈ U ∧ U ≠ T ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) =
        (G.filter fun U => c U = c T).erase T := by
      ext U
      simp only [G, mem_filter, mem_erase]
      constructor
      · rintro ⟨hu, au, ne, r, hr, hs⟩
        have hu3 := mem_powersetCard.mp hu
        exact ⟨ne, ⟨hu, au⟩, ((track U hu3.1 hu3.2 r).mpr hs).trans
          ((track T ht3.1 ht3.2 r).mpr hr).symm⟩
      · rintro ⟨ne, ⟨hu, au⟩, e⟩
        have hu3 := mem_powersetCard.mp hu
        exact ⟨hu, au, ne, c T, (track T ht3.1 ht3.2 _).mp rfl,
          (track U hu3.1 hu3.2 _).mp e⟩
    have self : T ∈ G.filter (fun U => c U = c T) := mem_filter.mpr ⟨ht, rfl⟩
    rw [sels, card_erase_of_mem self]
  rw [count] at high
  have gsize : G.card = 630 := Gv_card X size ha
  refine ⟨a, ha, ?_, ?_⟩
  · change ∃ s t : ℝ, s ≠ t ∧ 14 ≤ (F s).card ∧ 13 ≤ (F t).card
    have one : ∃ s : ℝ, 14 ≤ (F s).card := by
      by_contra! no
      have h : (∑ T ∈ G, (m (c T) - 1)) ≤ ∑ _T ∈ G, 12 := by
        apply sum_le_sum
        intro T _
        have := (bm (c T)).trans_lt (no (c T))
        omega
      rw [sum_const, smul_eq_mul, gsize] at h
      omega
    obtain ⟨s, hs⟩ := one
    by_contra bad
    have thin (t : ℝ) (ht : t ∉ ({s} : Finset ℝ)) : (L t).card ≤ 12 := by
      rw [eq]
      by_contra! h
      exact bad ⟨s, t, Ne.symm (fun h => ht (mem_singleton.mpr h)), hs, h⟩
    have ex : (∑ T ∈ G, (m (c T) - 12)) ≤ 864 * ({s} : Finset ℝ).card :=
      ex_vertex_le X c size edges ha {s} thin
    rw [card_singleton] at ex
    have up : (∑ T ∈ G, (m (c T) - 1)) ≤ ∑ T ∈ G, (11 + (m (c T) - 12)) :=
      sum_le_sum fun T _ => by omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, gsize] at up
    omega
  · have total : (∑ r ∈ G.image c, m r) = 630 :=
      (card_eq_sum_card_image c G).symm.trans gsize
    have pairs : 7800 ≤ ∑ r ∈ G.image c, m r * (m r - 1) := by
      have h := sum_fiberwise_of_maps_to' (s := G) (t := G.image c) (g := c)
        (fun _ => mem_image_of_mem c) (fun r => m r - 1)
      simp only [sum_const, smul_eq_mul] at h
      exact high.trans_eq h.symm
    have sub (r : ℝ) : (F r).biUnion id ⊆ X.erase a := by
      intro x hx
      obtain ⟨B, hb, bx⟩ := mem_biUnion.mp hx
      exact (mem_powersetCard.mp (mem_filter.mp hb).1).1 bx
    have inc (r : ℝ) : m r ≤ ((F r).biUnion id).card := by
      apply (bm r).trans
      rw [← eq]
      exact link_support X c edges ha r
    obtain ⟨D, hd, C, hc, h⟩ := triple_overlap (X.erase a) (G.image c) m
      (fun r => (F r).biUnion id) (by rw [card_erase_of_mem ha, size]) total pairs sub inc
    exact ⟨D, hd, C, hc, fun r hr => ⟨(h r hr).1.trans (bm r), (h r hr).2⟩⟩

/-- At least one of the three rich radii occurs on an edge inside the marked triple. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let T3 := X.powersetCard 3
  let adj := ((T3 ×ˢ T3).filter fun x => x.2 ≠ x.1 ∧ (x.1 ∩ x.2).card = 2 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r).card
  let E1 := ∑ u ∈ X, ∑ T ∈ T3.filter (u ∈ ·), ((T3.filter fun U => u ∈ U ∧ U ≠ T ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r).card)
  let EX := ∑ u ∈ X, ∑ T ∈ T3.filter (u ∈ ·), ((T3.filter fun U => u ∈ U ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r).card - 12)
  let D4 := ((X.powersetCard 4).filter fun Q => ∃ p ∈ Q.powersetCard 3, ∃ q ∈ Q.powersetCard 3, p ≠ q ∧ ∃ r, OnCircleOfRadius p r ∧ OnCircleOfRadius q r).card
  let hull := ((X ×ˢ X).filter fun e => e.1 ≠ e.2 ∧ ∀ z ∈ X, z ≠ e.1 → z ≠ e.2 → 0 < (e.2 0 - e.1 0) * (z 1 - e.1 1) - (e.2 1 - e.1 1) * (z 0 - e.1 0)).card
  adj ≤ 22644 → 288600 ≤ E1 → 23310 + 21 * (22644 - adj) ≤ EX → 778554 ≤ 46 * D4 + E1 → E1 + 18 * (22644 - adj) ≤ 803862 → 38 * hull ≤ 222 + (22644 - adj) →
  (∃ a ∈ X, let fan (r : ℝ) := ((X.erase a).powersetCard 2).filter fun B => OnCircleOfRadius (insert a B) r
    (∃ s : ℝ, 13 ≤ (fan s).card) ∧ ∃ D ∈ (X.erase a).powersetCard 2, ∃ C : Finset ℝ, C.card = 3 ∧
      (∀ r ∈ C, 9 ≤ (fan r).card ∧ D ⊆ (fan r).biUnion id) ∧ (∀ r ∈ C, ¬ OnCircleOfRadius (insert a D) r)) →
  (∀ Q ⊆ X, Q.card = 4 → ∀ r : ℝ, ¬ ∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) →
  ∀ a ∈ X, let F (r : ℝ) := ((X.erase a).powersetCard 2).filter fun B => OnCircleOfRadius (insert a B) r
  (∃ s t : ℝ, s ≠ t ∧ 14 ≤ (F s).card ∧ 13 ≤ (F t).card) →
  ∀ D ∈ (X.erase a).powersetCard 3, ∀ C : Finset ℝ, C.card = 3 →
  (∀ r ∈ C, 9 ≤ (F r).card ∧ D ⊆ (F r).biUnion id) →
  (∃ r ∈ C, ∃ B ∈ D.powersetCard 2, B ∈ F r) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- All three radii are witnessed at each marked endpoint by edges going outside the triple. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let T3 := X.powersetCard 3
  let adj := ((T3 ×ˢ T3).filter fun x => x.2 ≠ x.1 ∧ (x.1 ∩ x.2).card = 2 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r).card
  let E1 := ∑ u ∈ X, ∑ T ∈ T3.filter (u ∈ ·), ((T3.filter fun U => u ∈ U ∧ U ≠ T ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r).card)
  let EX := ∑ u ∈ X, ∑ T ∈ T3.filter (u ∈ ·), ((T3.filter fun U => u ∈ U ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r).card - 12)
  let D4 := ((X.powersetCard 4).filter fun Q => ∃ p ∈ Q.powersetCard 3, ∃ q ∈ Q.powersetCard 3, p ≠ q ∧ ∃ r, OnCircleOfRadius p r ∧ OnCircleOfRadius q r).card
  let hull := ((X ×ˢ X).filter fun e => e.1 ≠ e.2 ∧ ∀ z ∈ X, z ≠ e.1 → z ≠ e.2 → 0 < (e.2 0 - e.1 0) * (z 1 - e.1 1) - (e.2 1 - e.1 1) * (z 0 - e.1 0)).card
  adj ≤ 22644 → 288600 ≤ E1 → 23310 + 21 * (22644 - adj) ≤ EX → 778554 ≤ 46 * D4 + E1 → E1 + 18 * (22644 - adj) ≤ 803862 → 38 * hull ≤ 222 + (22644 - adj) →
  (∃ a ∈ X, let fan (r : ℝ) := ((X.erase a).powersetCard 2).filter fun B => OnCircleOfRadius (insert a B) r
    (∃ s : ℝ, 13 ≤ (fan s).card) ∧ ∃ D ∈ (X.erase a).powersetCard 2, ∃ C : Finset ℝ, C.card = 3 ∧
      (∀ r ∈ C, 9 ≤ (fan r).card ∧ D ⊆ (fan r).biUnion id) ∧ (∀ r ∈ C, ¬ OnCircleOfRadius (insert a D) r)) →
  (∀ Q ⊆ X, Q.card = 4 → ∀ r : ℝ, ¬ ∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) →
  ∀ a ∈ X, let F (r : ℝ) := ((X.erase a).powersetCard 2).filter fun B => OnCircleOfRadius (insert a B) r
  (∃ s t : ℝ, s ≠ t ∧ 14 ≤ (F s).card ∧ 13 ≤ (F t).card) →
  ∀ D ∈ (X.erase a).powersetCard 3, ∀ C : Finset ℝ, C.card = 3 →
  (∀ r ∈ C, 9 ≤ (F r).card ∧ D ⊆ (F r).biUnion id) →
  (∀ r ∈ C, ∀ B ∈ D.powersetCard 2, B ∉ F r) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H2_R1.H2 := by
  intro inside outside X size gp T3 adj E1 EX D4 hull hAdj hE hEx hD hUp hHull hPair hK
  obtain ⟨a, ha, dense, D, hd, C, hc, support⟩ := marked_apex X size gp hE
  let F (r : ℝ) := ((X.erase a).powersetCard 2).filter fun B =>
    OnCircleOfRadius (insert a B) r
  by_cases internal : ∃ r ∈ C, ∃ B ∈ D.powersetCard 2, B ∈ F r
  · exact inside X size gp hAdj hE hEx hD hUp hHull hPair hK a ha dense D hd C hc support internal
  · apply outside X size gp hAdj hE hEx hD hUp hHull hPair hK a ha dense D hd C hc support
    intro r hr B hb h
    exact internal ⟨r, hr, B, hb, h⟩

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H2_R1_H2_R1
