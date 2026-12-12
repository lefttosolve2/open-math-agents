import OMAReductions.R_erdos_132_R1_H1_R3

-- Reduction erdos-132.R1.H1.R3.H3.R1 of step erdos-132.R1.H1.R3.H3
-- Credit: @vovakirdan

namespace OMA.R_erdos_132_R1_H1_R3_H3_R1

/-!
Erdős 132 with 2d < n. The graph of diameters must have several edges.

Let U consist of the points incident to the second distance r and to no
diameter. U is convex, and any diameter pair sees U in d-1 colours.
An odd convex rigidity result bounds U by 2d-2. When one point covers
all diameters we prove a sharp bound of n+1 for the multiplicity of r.
Equality forces a contact everywhere and therefore at least n+1-2d
diameters, in particular at least two. This includes the unique diameter
case without a separate assumption.

H1 is independently available from E51.R_odd_regular in the merged
convex proof. H2 and H3 concern the two remaining graph structures.
-/
open Finset Function
open scoped Classical InnerProductSpace
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

/-- The circle and non-chord consequences of the odd convex rigidity theorem. -/
def H1 : Prop :=
  ∀ C : Finset (EuclideanSpace ℝ (Fin 2)), 3 ≤ C.card → Odd C.card →
    (∀ x ∈ C, x ∉ convexHull ℝ (↑(C.erase x) : Set (EuclideanSpace ℝ (Fin 2)))) →
    (C.offDiag.image (fun z => dist z.1 z.2)).card ≤ C.card / 2 →
    ∃ c : (EuclideanSpace ℝ (Fin 2)), ∃ R : ℝ, 0 < R ∧ (∀ x ∈ C, dist x c = R) ∧
      R ∉ C.offDiag.image (fun z => dist z.1 z.2)

/-- Star obstruction. A double concentration at the same centre:
at least n+1-2d diameters and n+2-2d second distances, the second
distance graph spanning and having exactly n+1 edges. -/
def H2 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card → A.card < 10 ^ (10 ^ 6) →
    ∀ S : Finset ℝ, S = A.offDiag.image (fun z => dist z.1 z.2) →
    2 * S.card < A.card →
    ∀ D ∈ S, ∀ r ∈ S.erase D, r < D → (∀ t ∈ S.erase D, t ≤ r) →
    ∀ p ∈ A, (∀ x ∈ A, ∀ y ∈ A, dist x y = D → x = p ∨ y = p) →
    A.card + 1 ≤ 2 * S.card + (A.filter fun x => dist p x = D).card →
    A.card + 2 ≤ 2 * S.card + (A.filter fun x => dist p x = r).card →
    (∀ x ∈ A, ∃ y ∈ A, dist x y = r) →
    pairMultiplicity A r = A.card + 1 →
    ∃ t ∈ (S.erase D).erase r, pairMultiplicity A t ≤ A.card

/-- Distributed diameters. No point covers them, and only 2d-2
non-diametral vertices can participate in the second distance. -/
def H3 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card → A.card < 10 ^ (10 ^ 6) →
    ∀ S : Finset ℝ, S = A.offDiag.image (fun z => dist z.1 z.2) →
    2 * S.card < A.card →
    ∀ D ∈ S, ∀ r ∈ S.erase D, r < D → (∀ t ∈ S.erase D, t ≤ r) →
    (∀ p ∈ A, ∃ x ∈ A, ∃ y ∈ A, dist x y = D ∧ x ≠ p ∧ y ≠ p) →
    (A.filter (fun x => (∀ z ∈ A, dist x z ≠ D) ∧ ∃ y ∈ A, dist x y = r)).card + 2
      ≤ 2 * S.card →
    A.card < pairMultiplicity A r →
    ∃ t ∈ (S.erase D).erase r, pairMultiplicity A t ≤ A.card

-- Adapted from the peeling lemmas of https://github.com/lefttosolve2/open-math-agents/pull/270620
-- The longer pairs may now form any star, with no bound on its degree.
lemma contact_functional (p a y : (EuclideanSpace ℝ (Fin 2))) (d : ℝ)
    (ha : dist p a = d) (hy : y ≠ p) (hay : dist a y = d) :
    ∃ u : (EuclideanSpace ℝ (Fin 2)), ⟪a-p,u⟫_ℝ = 0 ∧
      ∀ b : (EuclideanSpace ℝ (Fin 2)), b ≠ a → dist p b = d → dist b y ≤ d → 0 < ⟪b-p,u⟫_ℝ := by
  have ha' : ‖a-p‖ = d := by rw [← dist_eq_norm,dist_comm,ha]
  have h1 : ‖(a-p)-(y-p)‖ = d := by rw [sub_sub_sub_cancel_right,← dist_eq_norm,hay]
  have h2 := norm_sub_sq_real (a-p) (y-p)
  rw [h1,ha'] at h2
  have hpos : 0 < ⟪a-p,y-p⟫_ℝ := by
    have hn : 0 < ‖y-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    nlinarith only [h2, sq_pos_of_pos hn]
  refine ⟨d^2 • (y-p) - ⟪a-p,y-p⟫_ℝ • (a-p), ?_, ?_⟩
  · rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,ha',mul_comm,sub_self]
  intro b hba hb hby
  have hb' : ‖b-p‖ = d := by rw [← dist_eq_norm,dist_comm,hb]
  have h3 := norm_sub_sq_real (b-p) (y-p)
  rw [sub_sub_sub_cancel_right,← dist_eq_norm,hb'] at h3
  have hbound : ⟪a-p,y-p⟫_ℝ ≤ ⟪b-p,y-p⟫_ℝ := by
    nlinarith only [h2,h3,pow_le_pow_left₀ (dist_nonneg : 0 ≤ dist b y) hby 2]
  have h4 := norm_sub_sq_real (b-p) (a-p)
  rw [sub_sub_sub_cancel_right,← dist_eq_norm,hb',ha'] at h4
  have hstrict : ⟪b-p,a-p⟫_ℝ < d^2 := by
    nlinarith only [h4,sq_pos_of_pos (dist_pos.mpr hba)]
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,sub_pos]
  exact (mul_lt_mul_of_pos_left hstrict hpos).trans_le
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hbound (sq_nonneg d))

set_option maxHeartbeats 600000 in
lemma planar_pairing (a b c u v w : (EuclideanSpace ℝ (Fin 2))) :
    ⟪a,u⟫_ℝ * ⟪b,v⟫_ℝ * ⟪c,w⟫_ℝ +
      ⟪a,v⟫_ℝ * ⟪b,w⟫_ℝ * ⟪c,u⟫_ℝ +
      ⟪a,w⟫_ℝ * ⟪b,u⟫_ℝ * ⟪c,v⟫_ℝ =
    ⟪a,u⟫_ℝ * ⟪b,w⟫_ℝ * ⟪c,v⟫_ℝ +
      ⟪a,v⟫_ℝ * ⟪b,u⟫_ℝ * ⟪c,w⟫_ℝ +
      ⟪a,w⟫_ℝ * ⟪b,v⟫_ℝ * ⟪c,u⟫_ℝ := by
  simp only [PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply]
  ring

theorem three_contacts (p a b c : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (ha : dist p a = d) (hb : dist p b = d) (hc : dist p c = d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (wa : ∃ y ≠ p, dist a y = d ∧ dist b y ≤ d ∧ dist c y ≤ d)
    (wb : ∃ y ≠ p, dist b y = d ∧ dist a y ≤ d ∧ dist c y ≤ d)
    (wc : ∃ y ≠ p, dist c y = d ∧ dist a y ≤ d ∧ dist b y ≤ d) : False := by
  obtain ⟨x,hx,hax,hbx,hcx⟩ := wa
  obtain ⟨y,hy,hby,hay,hcy⟩ := wb
  obtain ⟨z,hz,hcz,haz,hbz⟩ := wc
  obtain ⟨u,hau,hu⟩ := contact_functional p a x d ha hx hax
  obtain ⟨v,hbv,hv⟩ := contact_functional p b y d hb hy hby
  obtain ⟨w,hcw,hw⟩ := contact_functional p c z d hc hz hcz
  have det := planar_pairing (a-p) (b-p) (c-p) u v w
  simp only [hau,hbv,hcw,zero_mul,mul_zero,zero_add,add_zero] at det
  exact (add_pos
    (mul_pos (mul_pos (hv a hab ha hay) (hw b hbc hb hbz)) (hu c hac.symm hc hcx))
    (mul_pos (mul_pos (hw a hac ha haz) (hu b hab.symm hb hbx)) (hv c hbc.symm hc hcy))).ne' det

/-- Deleting a point removes the two orientations of each incident edge. -/
lemma erase_edges (r : ℝ) (hr : 0 < r) (e : Finset (EuclideanSpace ℝ (Fin 2)) → ℕ)
    (he : ∀ A, e A = (A.offDiag.filter (fun z => dist z.1 z.2 = r)).card)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) {x : (EuclideanSpace ℝ (Fin 2))} (hx : x ∈ A) :
    e A = e (A.erase x) + 2 * (A.filter fun y => dist x y = r).card := by
  let G := (A.erase x).offDiag.filter (fun z => dist z.1 z.2 = r)
  let N := A.filter fun y => dist x y = r
  have hn : x ∉ N := by simp [N, hr.ne]
  have hu : A.offDiag.filter (fun z => dist z.1 z.2 = r) =
      (G ∪ ({x} ×ˢ N)) ∪ (N ×ˢ {x}) := by
    ext ⟨a,b⟩
    simp only [G, N, mem_filter, mem_offDiag, mem_erase, mem_union, mem_product, mem_singleton]
    have hxa : dist x a = dist a x := dist_comm _ _
    have hxx : dist x x ≠ r := by simp [hr.ne]
    by_cases h : a = x
    · subst a
      by_cases hh : b = x
      · subst b; simp [hr.ne]
      · simp [hx, Ne.symm hh, hh, hr.ne]
    · by_cases hh : b = x
      · subst b; simp [h, hx, hxa]
      · simp [h, hh]
  have hd : Disjoint G ({x} ×ˢ N) := by
    rw [disjoint_left]
    intro z hz h
    exact (mem_erase.mp (mem_offDiag.mp (mem_filter.mp hz).1).1).1
      (mem_singleton.mp (mem_product.mp h).1)
  have hd' : Disjoint (G ∪ ({x} ×ˢ N)) (N ×ˢ {x}) := by
    rw [disjoint_left]
    intro z hz h
    have hz' := mem_singleton.mp (mem_product.mp h).2
    rcases mem_union.mp hz with hg | hg
    · exact (mem_erase.mp (mem_offDiag.mp (mem_filter.mp hg).1).2.1).1 hz'
    · exact hn (hz' ▸ (mem_product.mp hg).2)
  rw [he, he, hu, card_union_of_disjoint hd', card_union_of_disjoint hd,
      card_product, card_product, card_singleton, one_mul, mul_one]
  change G.card + N.card + N.card = G.card + 2 * N.card
  omega

lemma sum_edges (r : ℝ) (hr : 0 < r) (e : Finset (EuclideanSpace ℝ (Fin 2)) → ℕ)
    (he : ∀ A, e A = (A.offDiag.filter (fun z => dist z.1 z.2 = r)).card) (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    e A = ∑ x ∈ A, (A.filter fun y => dist x y = r).card := by
  let G := A.offDiag.filter (fun z => dist z.1 z.2 = r)
  rw [he]
  change G.card = _
  have ht : G.filter (fun z => z.1 ∈ A) = G :=
    filter_true_of_mem (fun z hz => (mem_offDiag.mp (mem_filter.mp hz).1).1)
  have hc := sum_card_fiberwise_eq_card_filter G A Prod.fst
  rw [ht] at hc
  rw [← hc]
  refine sum_congr rfl ?_
  intro x hx
  have h : G.filter (fun z => z.1 = x) = {x} ×ˢ (A.filter fun y => dist x y = r) := by
    ext ⟨a,b⟩
    simp only [G, mem_filter, mem_offDiag, mem_product, mem_singleton]
    have hxx : dist x x ≠ r := by simp [hr.ne]
    by_cases hax : a = x
    · subst a
      by_cases hh : b = x
      · subst b; simp [hr.ne]
      · simp [hx, Ne.symm hh]
    · simp [hax]
  rw [h, card_product, card_singleton, one_mul]

/-- In a subgraph of minimum degree two, a center sees at most two
neighbors if all its neighbors lie within range of every vertex. -/
lemma core_degree (A : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) (p : (EuclideanSpace ℝ (Fin 2)))
    (hmin : ∀ a ∈ A, 1 < (A.filter fun b => dist a b = r).card)
    (hbound : ∀ a ∈ A, dist p a = r → ∀ y ∈ A, dist a y ≤ r) :
    (A.filter fun b => dist p b = r).card ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp h
  have hw (x y z : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A.filter fun b => dist p b = r)
      (hy : y ∈ A.filter fun b => dist p b = r) (hz : z ∈ A.filter fun b => dist p b = r) :
      ∃ u ≠ p, dist x u = r ∧ dist y u ≤ r ∧ dist z u ≤ r := by
    obtain ⟨u, hu, hne⟩ := exists_mem_ne (hmin x (mem_filter.mp hx).1) p
    obtain ⟨huA, hxu⟩ := mem_filter.mp hu
    exact ⟨u, hne, hxu, hbound y (mem_filter.mp hy).1 (mem_filter.mp hy).2 u huA,
      hbound z (mem_filter.mp hz).1 (mem_filter.mp hz).2 u huA⟩
  exact three_contacts p a b c r (mem_filter.mp ha).2 (mem_filter.mp hb).2
    (mem_filter.mp hc).2 hab hac hbc (hw a b c ha hb hc) (hw b a c hb ha hc) (hw c a b hc ha hb)

/-- The planar diameter bound, counting directed edges. -/
lemma diameter_edges (r : ℝ) (hr : 0 < r) (e : Finset (EuclideanSpace ℝ (Fin 2)) → ℕ)
    (he : ∀ A, e A = (A.offDiag.filter (fun z => dist z.1 z.2 = r)).card) (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hh : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ r) : e A ≤ 2 * A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∀ a ∈ A, 1 < (A.filter fun b => dist a b = r).card
    · rw [sum_edges r hr e he]
      have hsum := sum_le_card_nsmul A (fun a => (A.filter fun b => dist a b = r).card) 2
        (fun a _ => core_degree A r a h fun x hx _ => hh x hx)
      simpa only [smul_eq_mul, mul_comm] using hsum
    · push Not at h
      obtain ⟨x, hx, hd⟩ := h
      have h' := ih _ (erase_ssubset hx) (fun u hu v hv =>
        hh u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
      rw [erase_edges r hr e he A hx]
      rw [card_erase_of_mem hx] at h'
      have hn := card_pos.mpr (show A.Nonempty from ⟨x, hx⟩)
      omega

/-- With a star of larger pairs, the edge budget increases by one.
After peeling leaves, the centre of the star still has degree at most two.
Deleting that pole puts the remaining graph under the diameter bound. -/
lemma second_edges (r : ℝ) (hr : 0 < r) (e : Finset (EuclideanSpace ℝ (Fin 2)) → ℕ)
    (he : ∀ A, e A = (A.offDiag.filter (fun z => dist z.1 z.2 = r)).card)
    (p : (EuclideanSpace ℝ (Fin 2))) (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hh : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ r ∨ x = p ∨ y = p) :
    e A ≤ 2 * (A.card + 1) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hp : p ∈ A
    · by_cases h : ∀ a ∈ A, 1 < (A.filter fun b => dist a b = r).card
      · have hd := core_degree A r p h (by
          intro a ha heq y hy
          rcases hh a ha y hy with h' | rfl | rfl
          · exact h'
          · rw [dist_self] at heq; linarith
          · exact (dist_comm _ _).le.trans heq.le)
        have h' := diameter_edges r hr e he (A.erase p) (by
          intro x hx y hy
          rcases hh x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) with h' | h' | h'
          · exact h'
          · exact ((mem_erase.mp hx).1 h').elim
          · exact ((mem_erase.mp hy).1 h').elim)
        rw [erase_edges r hr e he A hp]
        rw [card_erase_of_mem hp] at h'
        have hn := card_pos.mpr (show A.Nonempty from ⟨p, hp⟩)
        omega
      · push Not at h
        obtain ⟨x, hx, hd⟩ := h
        have h' := ih _ (erase_ssubset hx) (fun u hu v hv =>
          hh u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
        rw [erase_edges r hr e he A hx]
        rw [card_erase_of_mem hx] at h'
        have hn := card_pos.mpr (show A.Nonempty from ⟨x, hx⟩)
        omega
    · have h' := diameter_edges r hr e he A (by
        intro x hx y hy
        rcases hh x hx y hy with ht | rfl | rfl
        · exact ht
        · exact (hp hx).elim
        · exact (hp hy).elim)
      omega

/-- Equality in the second diameter bound forbids isolated points. -/
lemma contacts_all (r : ℝ) (hr : 0 < r) (e : Finset (EuclideanSpace ℝ (Fin 2)) → ℕ)
    (he : ∀ A, e A = (A.offDiag.filter (fun z => dist z.1 z.2 = r)).card)
    (p : (EuclideanSpace ℝ (Fin 2))) (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hh : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ r ∨ x = p ∨ y = p)
    (hcount : 2 * (A.card + 1) ≤ e A) (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :
    ∃ y ∈ A, dist x y = r := by
  have h' := second_edges r hr e he p (A.erase x)
    (fun u hu v hv => hh u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
  rw [card_erase_of_mem hx] at h'
  rw [erase_edges r hr e he A hx] at hcount
  have hn := card_pos.mpr (show A.Nonempty from ⟨x, hx⟩)
  have hc : 0 < (A.filter fun y => dist x y = r).card := by omega
  obtain ⟨y, hy⟩ := card_pos.mp hc
  exact ⟨y, mem_filter.mp hy⟩

/-- A ball containing B and touching it at x exposes x in B. -/
lemma exposed (B : Finset (EuclideanSpace ℝ (Fin 2))) (x y : (EuclideanSpace ℝ (Fin 2))) (r : ℝ) (hx : dist x y = r)
    (h : ∀ z ∈ B, dist z y ≤ r) :
    x ∉ convexHull ℝ (↑(B.erase x) : Set (EuclideanSpace ℝ (Fin 2))) := by
  let f := innerₛₗ ℝ (x - y)
  have hsub : (↑(B.erase x) : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {z | f z < f x} := by
    intro z hz
    obtain ⟨hne, hz'⟩ := mem_erase.mp hz
    have hu := norm_sub_sq_real (x - y) (z - y)
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, hx] at hu
    have hm : f (z-y) < f (x-y) := by
      change inner ℝ (x-y) (z-y) < inner ℝ (x-y) (x-y)
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hx]
      nlinarith only [hu, sq_pos_of_pos (dist_pos.mpr hne.symm),
        pow_le_pow_left₀ (dist_nonneg : 0 ≤ dist z y) (h z hz') 2]
    rw [map_sub, map_sub, sub_lt_sub_iff_right] at hm
    exact hm
  intro hi
  exact lt_irrefl _ (show f x < f x from
    convexHull_min hsub (convex_halfSpace_lt f.isLinear (f x)) hi)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/94378e2bca035207a2f3cde9da825ded41700578/proofs/erdos-132.R1.H1.R1.H3.lean (via LTS Wiki)
theorem two_circle_card (c p : EuclideanSpace ℝ (Fin 2)) (hne : c ≠ p) (ρ d : ℝ)
    (B : Finset (EuclideanSpace ℝ (Fin 2)))
    (hB : ∀ q ∈ B, dist q c = ρ ∧ dist q p = d) : B.card ≤ 2 := by
  by_contra hcon
  have h3 : 2 < B.card := by omega
  obtain ⟨q1, h1, q2, h2, q3, h3', h12, h13, h23⟩ := Finset.two_lt_card.mp h3
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have h4 := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hfin hne h12
    (hB q1 h1).1 (hB q2 h2).1 (hB q3 h3').1 (hB q1 h1).2 (hB q2 h2).2 (hB q3 h3').2
  rcases h4 with h | h
  · exact h13 h.symm
  · exact h23 h.symm

/-- A point other than the centre sees at most two points per colour. -/
lemma circle_palette (B : Finset (EuclideanSpace ℝ (Fin 2))) (T : Finset ℝ) (c p : (EuclideanSpace ℝ (Fin 2)))
    (hne : c ≠ p) (R : ℝ) (hc : ∀ z ∈ B, dist z c = R)
    (ht : ∀ z ∈ B, dist z p ∈ T) : B.card ≤ 2 * T.card := by
  let f := fun t => (B.filter fun z => dist z p = t).card
  have he : ∑ t ∈ T, f t = B.card := by
    change ∑ t ∈ T, (B.filter fun z => dist z p = t).card = _
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem ht]
  have h (t : ℝ) (_ : t ∈ T) : f t ≤ 2 := by
    apply two_circle_card c p hne R t
    intro z hz
    exact ⟨hc z (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
  have lim := sum_le_card_nsmul T f 2 h
  simpa only [smul_eq_mul,he,mul_comm] using lim

/-- An oversized set of contacts with an observer would give an odd
convex polygon on too few distances. -/
lemma one_observer (hOdd : H1) (U : Finset (EuclideanSpace ℝ (Fin 2))) (T : Finset ℝ)
    (p : (EuclideanSpace ℝ (Fin 2)))
    (hs : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → dist x y ∈ T)
    (he : ∀ B ⊆ U, ∀ x ∈ B, x ∉ convexHull ℝ (↑(B.erase x) : Set (EuclideanSpace ℝ (Fin 2))))
    (hobs : ∀ x ∈ U, dist x p ∈ T) :
    U.card ≤ 2 * T.card := by
  by_contra! h
  obtain ⟨w,hw⟩ := card_pos.mp (by omega : 0 < U.card)
  have hT := card_pos.mpr (show T.Nonempty from ⟨_,hobs w hw⟩)
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (show 2 * T.card + 1 ≤ U.card from h)
  have hsub : B.offDiag.image (fun z => dist z.1 z.2) ⊆ T := by
    intro t ht
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hxy
    exact hs x (hB hx) y (hB hy) hne
  obtain ⟨c,R,hR,hc,hn⟩ := hOdd B (by omega) ⟨T.card,hb⟩ (he B hB)
    ((card_le_card hsub).trans (by omega))
  by_cases hcp : c = p
  · obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < B.card)
    have hrt : R ∈ T := by rw [← hc z hz,hcp]; exact hobs z (hB hz)
    have hcz : c ≠ z := by
      intro heq
      have hh := hc z hz
      rw [heq,dist_self] at hh
      exact hR.ne hh
    have hcol (y : (EuclideanSpace ℝ (Fin 2))) (hy : y ∈ B.erase z) : dist y z ∈ T.erase R := by
      have hmem : dist y z ∈ B.offDiag.image (fun a => dist a.1 a.2) :=
        mem_image.mpr ⟨(y,z),mem_offDiag.mpr ⟨mem_of_mem_erase hy,hz,(mem_erase.mp hy).1⟩,rfl⟩
      exact mem_erase.mpr ⟨fun h => hn (h ▸ hmem),hsub hmem⟩
    have lim := circle_palette (B.erase z) (T.erase R) c z hcz R
      (fun y hy => hc y (mem_of_mem_erase hy)) hcol
    rw [card_erase_of_mem hz,card_erase_of_mem hrt] at lim
    omega
  · have := circle_palette B T c p hcp R hc (fun z hz => hobs z (hB hz))
    omega

/-- If all distances within B are at most r, the graph of r has at
most 2|T|+1 edges, where T is any palette covering B. Only those
vertices incident to r need to be counted. -/
lemma active_bound (hOdd : H1) (B : Finset (EuclideanSpace ℝ (Fin 2))) (T : Finset ℝ)
    (r : ℝ) (hr : 0 < r)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → dist x y ∈ T)
    (hl : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ r) :
    (B.offDiag.filter (fun z => dist z.1 z.2 = r)).card ≤ 2 * (2 * T.card + 1) := by
  let C := B.filter (fun x => ∃ y ∈ B, dist x y = r)
  have hc : C ⊆ B := filter_subset _ _
  have bound : C.card ≤ 2 * T.card + 1 := by
    by_cases hz : 0 < C.card
    · obtain ⟨p,hp⟩ := card_pos.mp hz
      have inc : C.erase p ⊆ B := (erase_subset p C).trans hc
      have lim : (C.erase p).card ≤ 2 * T.card := by
        apply one_observer hOdd _ T p
        · exact fun x hx y hy => hs x (inc hx) y (inc hy)
        · intro K hK x hx
          obtain ⟨y,hy,hxy⟩ := (mem_filter.mp (mem_of_mem_erase (hK hx))).2
          exact exposed K x y r hxy (fun z h => hl z (inc (hK h)) y hy)
        · exact fun x hx => hs x (inc hx) p (hc hp) (mem_erase.mp hx).1
      rw [card_erase_of_mem hp] at lim
      omega
    · omega
  have sub : B.offDiag.filter (fun z => dist z.1 z.2 = r) ⊆
      C.offDiag.filter (fun z => dist z.1 z.2 = r) := by
    rintro ⟨x,y⟩ h
    obtain ⟨h0,h1⟩ := mem_filter.mp h
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp h0
    exact mem_filter.mpr ⟨mem_offDiag.mpr
      ⟨mem_filter.mpr ⟨hx,y,hy,h1⟩,mem_filter.mpr ⟨hy,x,hx,(dist_comm y x).trans h1⟩,hne⟩,h1⟩
  have hlim := diameter_edges r hr
    (fun K => (K.offDiag.filter (fun z => dist z.1 z.2 = r)).card) (fun _ => rfl)
    C (fun x hx y hy => hl x (hc hx) y (hc hy))
  exact (card_le_card sub).trans (hlim.trans (Nat.mul_le_mul_left 2 bound))

/-- The non-diametral vertices with a second-distance contact are
exposed in their own set. Any diametral point is an observer. -/
lemma contacts_bound (hOdd : H1) (A : Finset (EuclideanSpace ℝ (Fin 2))) (S : Finset ℝ)
    (hs : S = A.offDiag.image (fun z => dist z.1 z.2))
    (D r : ℝ) (hd : D ∈ S) (hr : 0 < r)
    (htop : ∀ t ∈ S.erase D, t ≤ r) :
    (A.filter (fun x => (∀ z ∈ A, dist x z ≠ D) ∧ ∃ y ∈ A, dist x y = r)).card + 2
      ≤ 2 * S.card := by
  let U := A.filter (fun x => (∀ z ∈ A, dist x z ≠ D) ∧ ∃ y ∈ A, dist x y = r)
  have old (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ U) (y : (EuclideanSpace ℝ (Fin 2))) (hy : y ∈ A) (hn : x ≠ y) : dist x y ∈ S.erase D := by
    refine mem_erase.mpr ⟨(mem_filter.mp hx).2.1 y hy,?_⟩
    rw [hs]
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨(mem_filter.mp hx).1,hy,hn⟩,rfl⟩
  have hd' := hd
  rw [hs] at hd'
  obtain ⟨⟨p,q⟩,he,hpq⟩ := mem_image.mp hd'
  obtain ⟨hp,hq,_⟩ := mem_offDiag.mp he
  have hh : U.card ≤ 2 * (S.erase D).card := by
    apply one_observer hOdd U _ p
    · exact fun x hx y hy => old x hx y (mem_filter.mp hy).1
    · intro B hB x hx
      obtain ⟨y,hy,hxy⟩ := (mem_filter.mp (hB hx)).2.2
      apply exposed B x y r hxy
      intro z hz
      by_cases h : z = y
      · rw [h,dist_self]; exact hr.le
      exact htop _ (old z (hB hz) y hy h)
    · intro x hx
      apply old x hx p hp
      intro heq
      exact (mem_filter.mp hx).2.1 q hq ((congrArg (fun z => dist z q) heq).trans hpq)
  rw [card_erase_of_mem hd] at hh
  have hpos := card_pos.mpr (show S.Nonempty from ⟨D,hd⟩)
  change U.card + 2 ≤ _
  omega

/-- Quantitative lower bounds for the two largest degrees at the centre.
The first already rules out a single diameter as soon as 2d < n. -/
lemma star_constraints (hOdd : H1) (A : Finset (EuclideanSpace ℝ (Fin 2))) (S : Finset ℝ)
    (hs : S = A.offDiag.image (fun z => dist z.1 z.2))
    (D r : ℝ) (hd : D ∈ S) (hr : 0 < r)
    (htop : ∀ t ∈ S.erase D, t ≤ r)
    (p : (EuclideanSpace ℝ (Fin 2))) (hp : p ∈ A)
    (hstar : ∀ x ∈ A, ∀ y ∈ A, dist x y = D → x = p ∨ y = p)
    (hm : A.card < pairMultiplicity A r) :
    A.card + 1 ≤ 2 * S.card + (A.filter fun x => dist p x = D).card ∧
    A.card + 2 ≤ 2 * S.card + (A.filter fun x => dist p x = r).card ∧
    (∀ x ∈ A, ∃ y ∈ A, dist x y = r) ∧
    pairMultiplicity A r = A.card + 1 := by
  let e := fun K : Finset (EuclideanSpace ℝ (Fin 2)) => (K.offDiag.filter (fun z => dist z.1 z.2 = r)).card
  change A.card < e A / 2 at hm
  have old (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A.erase p) (y : (EuclideanSpace ℝ (Fin 2))) (hy : y ∈ A.erase p)
      (hne : x ≠ y) : dist x y ∈ S.erase D := by
    have xa := mem_of_mem_erase hx
    have ya := mem_of_mem_erase hy
    refine mem_erase.mpr ⟨fun h => (hstar x xa y ya h).elim
      (mem_erase.mp hx).1 (mem_erase.mp hy).1,?_⟩
    rw [hs]
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨xa,ya,hne⟩,rfl⟩
  have lim (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A.erase p) (y : (EuclideanSpace ℝ (Fin 2))) (hy : y ∈ A.erase p) : dist x y ≤ r := by
    by_cases h : x = y
    · rw [h,dist_self]; exact hr.le
    exact htop _ (old x hx y hy h)
  have ex (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) (y : (EuclideanSpace ℝ (Fin 2))) (hy : y ∈ A) : dist x y ≤ r ∨ x = p ∨ y = p := by
    by_cases xp : x = p
    · exact Or.inr (Or.inl xp)
    by_cases yp : y = p
    · exact Or.inr (Or.inr yp)
    exact Or.inl (lim x (mem_erase.mpr ⟨xp,hx⟩) y (mem_erase.mpr ⟨yp,hy⟩))
  have top := second_edges r hr e (fun _ => rfl) p A ex
  have all := contacts_all r hr e (fun _ => rfl) p A ex (by omega)
  refine ⟨?_,?_,all,?_⟩
  · let U := A.filter (fun x => (∀ z ∈ A, dist x z ≠ D) ∧ ∃ y ∈ A, dist x y = r)
    let L := A.filter fun x => dist p x = D
    have cover : A ⊆ insert p (U ∪ L) := by
      intro x hx
      by_cases h : x = p
      · exact mem_insert.mpr (Or.inl h)
      apply mem_insert_of_mem
      by_cases d : dist p x = D
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hx,d⟩))
      refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx,?_,all x hx⟩))
      intro z hz hxz
      have ez := (hstar x hx z hz hxz).resolve_left h
      exact d (by rw [dist_comm,← ez]; exact hxz)
    have ub : U.card + 2 ≤ 2 * S.card := contacts_bound hOdd A S hs D r hd hr htop
    have lower := (card_le_card cover).trans (card_insert_le _ _)
    have upper := card_union_le U L
    change _ ≤ 2 * S.card + L.card
    omega
  · have hb : e (A.erase p) ≤ 2 * (2 * (S.erase D).card + 1) :=
      active_bound hOdd (A.erase p) (S.erase D) r hr old lim
    rw [card_erase_of_mem hd] at hb
    have hpos := card_pos.mpr (show S.Nonempty from ⟨D,hd⟩)
    have he := erase_edges r hr e (fun _ => rfl) A hp
    omega
  · change e A / 2 = A.card + 1
    omega

/-- A counterexample on at least five vertices has a heaviest possible
second-distance graph in the star case, and the same convex constraint
on its non-diametral vertices without any star assumption. -/
theorem main : H1 → H2 → H3 → OMA.R_erdos_132_R1_H1_R3.H3 := by
  intro hOdd hStar hRest A hn hmaxA hsize
  specialize hStar A hn hmaxA
  specialize hRest A hn hmaxA
  clear hmaxA
  let S := A.offDiag.image (fun z => dist z.1 z.2)
  change 2 * S.card + 1 ≤ A.card at hsize
  have pos (t : ℝ) (ht : t ∈ S) : 0 < t := by
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp ht
    exact dist_pos.mpr (mem_offDiag.mp hxy).2.2
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < A.card by omega)
  have ex : S.Nonempty := ⟨_,mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,hab⟩,rfl⟩⟩
  obtain ⟨D,hd,hmax⟩ := S.exists_max_image id ex
  have edge {x y : (EuclideanSpace ℝ (Fin 2))} (h : (x,y) ∈ A.offDiag) : dist x y ∈ S :=
    mem_image.mpr ⟨(x,y),h,rfl⟩
  have hfull (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) (y : (EuclideanSpace ℝ (Fin 2))) (hy : y ∈ A) : dist x y ≤ D := by
    by_cases h : x = y
    · rw [h,dist_self]; exact (pos D hd).le
    exact hmax _ (edge (mem_offDiag.mpr ⟨hx,hy,h⟩))
  have lim := diameter_edges D (pos D hd)
    (fun K => (K.offDiag.filter (fun z => dist z.1 z.2 = D)).card)
    (fun _ => rfl) A hfull
  have rare : D ∈ rareDistances A := by
    refine mem_filter.mpr ⟨hd,OMA.R_erdos_132_R1.multiplicity_pos hd,?_⟩
    unfold pairMultiplicity
    omega
  have hasSecond : (S.erase D).Nonempty := by
    by_contra hnone
    have eq : A.offDiag.filter (fun z => dist z.1 z.2 = D) = A.offDiag := by
      apply filter_true_of_mem
      rintro ⟨x,y⟩ hxy
      by_contra h
      exact hnone ⟨_,mem_erase.mpr ⟨h,edge hxy⟩⟩
    change (A.offDiag.filter (fun z => dist z.1 z.2 = D)).card ≤ 2 * A.card at lim
    rw [eq,offDiag_card] at lim
    have := Nat.mul_le_mul_right A.card (show 4 ≤ A.card by omega)
    omega
  obtain ⟨r,hr,htop⟩ := (S.erase D).exists_max_image id hasSecond
  have hpos := pos r (mem_of_mem_erase hr)
  have hlt : r < D := lt_of_le_of_ne (hmax _ (mem_of_mem_erase hr)) (mem_erase.mp hr).1
  by_contra! hrare
  have heavy (t : ℝ) (ht : t ∈ S.erase D) : A.card < pairMultiplicity A t := by
    by_contra! h
    obtain ⟨hne,htS⟩ := mem_erase.mp ht
    have rt : t ∈ rareDistances A :=
      mem_filter.mpr ⟨htS,OMA.R_erdos_132_R1.multiplicity_pos htS,h⟩
    exact hne (card_le_one.mp (by omega : (rareDistances A).card ≤ 1) _ rt _ rare)
  have result : ∃ t ∈ (S.erase D).erase r, pairMultiplicity A t ≤ A.card := by
    by_cases star : ∃ p ∈ A, ∀ x ∈ A, ∀ y ∈ A, dist x y = D → x = p ∨ y = p
    · obtain ⟨p,hp,covers⟩ := star
      obtain ⟨hD,hR,all,he⟩ := star_constraints hOdd A S rfl D r hd hpos htop p hp covers (heavy r hr)
      exact hStar S rfl hsize D hd r hr hlt htop p hp covers hD hR all he
    · push Not at star
      exact hRest S rfl hsize D hd r hr hlt htop star
        (contacts_bound hOdd A S rfl D r hd hpos htop) (heavy r hr)
  obtain ⟨t,ht,ht'⟩ := result
  exact (heavy t (mem_of_mem_erase ht)).not_ge ht'

end OMA.R_erdos_132_R1_H1_R3_H3_R1
