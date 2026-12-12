import FormalConjectures.ErdosProblems.«1178»

/-
A common dense core with extensions across all smaller scales.

For every edge a, every j in [3,e), and every bounded set B outside a,
the core must contain j edges including a, using at most j+3 vertices
and no vertices of B. In particular one can greedily build arbitrarily
many such configurations disjoint outside their common edge by choosing
the bound on B large enough. No packing into prescribed blocks is assumed.

The new argument is the sample potential J, its strict increase on every
sample containing a and missing its blocking set, the peeling inequality,
and an induction paying for all smaller scales at once.

The threshold argument follows @sntntHb, PR #17425. The projection,
linear extraction (few through restrict_linear) and transfer estimates
below are reused or adapted from @Katsurado, PR #129804, which credits
GWDx, PR #49609. These helpers are included because a root reduction
cannot import a different reduction.
-/

namespace OMA.R_Erdos1178_erdos_1178_R3

open Finset Filter Asymptotics

/-- The classical lower bound, as in R1. -/
def H1 : Prop :=
  ∀ r e : ℕ, 3 ≤ r → 3 ≤ e → ∀ v : ℕ, v ≤ (r-2)*e + 2 →
    ¬ (fun n => (Hypergraph.configurationExtremalNumber n r v e : ℝ))
      =o[atTop] (fun n => (n : ℝ)^2)

/-- Only the (6,3) theorem is needed as an upper-bound base case. -/
def H2 : Prop :=
  (fun n => (Hypergraph.configurationExtremalNumber n 3 6 3 : ℝ))
    =o[atTop] (fun n => (n : ℝ)^2)

/-- A common linear triple system must have extensions through EACH
edge and at EVERY smaller scale. The forbidden set B may be chosen
after the root and scale. Its size bound can depend on the density. -/
def H3 : Prop :=
  ∀ e : ℕ, 4 ≤ e → ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ K : Finset (Finset (Fin n)), K.IsUniform 3 → K.IsLinearHypergraph →
      ¬ K.ContainsSubgraph (e+3) e →
      (∀ a ∈ K, ∀ j ∈ Ico 3 e, ∀ B : Finset (Fin n), B.card ≤ L → Disjoint a B →
        ∃ T : Finset (Fin n), T.card = j+3 ∧ a ⊆ T ∧
          j ≤ (K.filter fun b => b ⊆ T ∧ Disjoint b B).card) →
      (K.card : ℝ) ≤ ε * (n : ℝ)^2

variable {n : ℕ}

private def rich (e L : ℕ) (G : Finset (Finset (Fin n))) : Prop :=
  ∀ a ∈ G, ∀ j ∈ Ico 3 e, ∀ B : Finset (Fin n), B.card ≤ L → Disjoint a B →
    ∃ T : Finset (Fin n), T.card = j+3 ∧ a ⊆ T ∧
      j ≤ (G.filter fun b => b ⊆ T ∧ Disjoint b B).card

/-- J is the largest size of a j-free subfamily on the vertices of S. -/
private noncomputable def J (G : Finset (Finset (Fin n))) (j : ℕ) (S : Finset (Fin n)) : ℕ := by
  classical
  exact (((G.filter fun a => a ⊆ S).powerset).filter
    fun A => ¬ A.ContainsSubgraph (j+3) j).sup Finset.card

private lemma J_le {G : Finset (Finset (Fin n))} {j M : ℕ} {S : Finset (Fin n)}
    (h : ∀ A ⊆ G.filter (fun a => a ⊆ S), ¬ A.ContainsSubgraph (j+3) j → A.card ≤ M) :
    J G j S ≤ M := by
  classical
  unfold J
  apply Finset.sup_le
  intro A hA
  obtain ⟨ha,hf⟩ := mem_filter.mp hA
  exact h A (mem_powerset.mp ha) hf

private lemma le_J {G A : Finset (Finset (Fin n))} {j : ℕ} {S : Finset (Fin n)}
    (h : A ⊆ G.filter (fun a => a ⊆ S)) (hf : ¬ A.ContainsSubgraph (j+3) j) :
    A.card ≤ J G j S := by
  classical
  unfold J
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr h, hf⟩)

private lemma J_mono {G H : Finset (Finset (Fin n))} (h : H ⊆ G) (j : ℕ) (S : Finset (Fin n)) :
    J H j S ≤ J G j S :=
  J_le fun _ ha hf => le_J (ha.trans (filter_subset_filter _ h)) hf

private lemma J_gain {G : Finset (Finset (Fin n))} {j : ℕ} {a B S : Finset (Fin n)}
    (hj : 3 ≤ j) (ha : a ∈ G) (haS : a ⊆ S) (hs : Disjoint S B)
    (bad : ¬ ∃ T : Finset (Fin n), T.card = j+3 ∧ a ⊆ T ∧
      j ≤ (G.filter fun b => b ⊆ T ∧ Disjoint b B).card) :
    J (G.erase a) j S + 1 ≤ J G j S := by
  classical
  have aux (A : Finset (Finset (Fin n))) (hA : A ⊆ (G.erase a).filter (fun b => b ⊆ S))
      (hf : ¬ A.ContainsSubgraph (j+3) j) : A.card + 1 ≤ J G j S := by
    have hnot : a ∉ A := fun h => (mem_erase.mp (mem_filter.mp (hA h)).1).1 rfl
    have hi : insert a A ⊆ G.filter (fun b => b ⊆ S) :=
      insert_subset (mem_filter.mpr ⟨ha,haS⟩)
        (hA.trans (filter_subset_filter _ (erase_subset _ _)))
    rw [← card_insert_of_notMem hnot]
    apply le_J hi
    rintro ⟨T,hT,hjT⟩
    by_cases hat : a ⊆ T
    · apply bad
      refine ⟨T,hT,hat,hjT.trans (card_le_card ?_)⟩
      intro b hb
      obtain ⟨hb,hbT⟩ := mem_filter.mp hb
      obtain ⟨hG,hS⟩ := mem_filter.mp (hi hb)
      exact mem_filter.mpr ⟨hG,hbT,Disjoint.mono_left hS hs⟩
    · apply hf
      refine ⟨T,hT,hjT.trans (card_le_card ?_)⟩
      intro b hb
      obtain ⟨hb,hbT⟩ := mem_filter.mp hb
      rcases mem_insert.mp hb with rfl|hm
      · exact (hat hbT).elim
      · exact mem_filter.mpr ⟨hm,hbT⟩
  have hpos : 1 ≤ J G j S := by
    simpa using aux ∅ (empty_subset _) (by rintro ⟨T,_,h⟩; simp at h; omega)
  have hle : J (G.erase a) j S ≤ J G j S - 1 :=
    J_le fun A hA hf => Nat.le_sub_of_add_le (aux A hA hf)
  omega

private lemma masks {L : ℕ} {a B : Finset (Fin n)}
    (ha : a.card = 3) (hb : B.card ≤ L) (hd : Disjoint a B) :
    2^(n-(3+L)) ≤ (univ.filter fun S : Finset (Fin n) => a ⊆ S ∧ Disjoint S B).card := by
  classical
  let U := (univ : Finset (Fin n)) \ (a ∪ B)
  have hu : n-(3+L) ≤ U.card := by
    simp only [U, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := card_union_le a B
    omega
  have hdU (R : Finset (Fin n)) (hr : R ∈ U.powerset) : Disjoint R (a ∪ B) :=
    Disjoint.mono_left (mem_powerset.mp hr) sdiff_disjoint
  have inj : Set.InjOn (fun R => a ∪ R) (U.powerset : Set (Finset (Fin n))) := by
    intro R hr T ht h
    have aux (A : Finset (Fin n)) (hA : A ∈ U.powerset) : (a ∪ A) \ a = A := by
      apply Finset.ext
      intro x
      have hx : x ∈ A → x ∉ a := fun h1 h2 =>
        disjoint_left.mp (hdU A hA) h1 (mem_union_left _ h2)
      constructor
      · intro h
        have hm := Finset.mem_sdiff.mp h
        exact (Finset.mem_union.mp hm.1).resolve_left hm.2
      · intro h
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h,hx h⟩
    exact (aux R hr).symm.trans ((congrArg (fun P => P \ a) h).trans (aux T ht))
  calc
    _ ≤ 2^U.card := Nat.pow_le_pow_right (by decide) hu
    _ = (U.powerset.image (fun R => a ∪ R)).card := by rw [card_image_of_injOn inj, card_powerset]
    _ ≤ _ := by
      apply card_le_card
      intro S hS
      obtain ⟨R,hr,rfl⟩ := mem_image.mp hS
      exact mem_filter.mpr ⟨mem_univ _,subset_union_left,disjoint_union_left.mpr
        ⟨hd, Disjoint.mono_right subset_union_right (hdU R hr)⟩⟩

/-- Potential at scale j, summed over all vertex samples. -/
private noncomputable def level (G : Finset (Finset (Fin n))) (j : ℕ) : ℕ :=
  ∑ S : Finset (Fin n), J G j S

private noncomputable def total (G : Finset (Finset (Fin n))) (e : ℕ) : ℕ :=
  ∑ j ∈ Ico 3 e, level G j

private lemma gain {G : Finset (Finset (Fin n))} {e L : ℕ} (hu : G.IsUniform 3)
    (hbad : ¬ rich e L G) :
    ∃ a ∈ G, total (G.erase a) e + 2^(n-(3+L)) ≤ total G e := by
  classical
  unfold rich at hbad
  simp only [not_forall, exists_prop] at hbad
  obtain ⟨a,ha,j,hj,B,hb,hd,bad⟩ := hbad
  refine ⟨a,ha,?_⟩
  have grow : level (G.erase a) j + 2^(n-(3+L)) ≤ level G j := by
    apply (Nat.add_le_add_left (masks (hu a ha) hb hd) _).trans
    unfold level
    have eq : (univ.filter fun S : Finset (Fin n) => a ⊆ S ∧ Disjoint S B).card =
        ∑ S : Finset (Fin n), if a ⊆ S ∧ Disjoint S B then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [eq, ← sum_add_distrib]
    apply sum_le_sum
    intro S _
    split
    · next h => exact J_gain (mem_Ico.mp hj).1 ha h.1 h.2 bad
    · simpa using J_mono (erase_subset a G) j S
  unfold total
  rw [← add_sum_erase _ _ hj, ← add_sum_erase (Ico 3 e) (level G) hj]
  rw [add_right_comm]
  exact Nat.add_le_add grow (sum_le_sum fun i _ =>
    sum_le_sum fun S _ => J_mono (erase_subset a G) i S)

/-- Peeling never requires a common transversal for different roots or
different scales. The potential pays for the loss even when the choice
of the exceptional scale changes at every deletion. -/
private lemma peel (e L : ℕ) (G : Finset (Finset (Fin n))) (hu : G.IsUniform 3) :
    ∃ K ⊆ G, rich e L K ∧ G.card * 2^(n-(3+L)) ≤ K.card * 2^(n-(3+L)) + total G e := by
  classical
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases hg : rich e L G
    · exact ⟨G,Subset.rfl,hg,Nat.le_add_right _ _⟩
    obtain ⟨a,ha,hm⟩ := gain hu hg
    obtain ⟨K,hK,hr,hc⟩ := ih (G.erase a) (erase_ssubset ha)
      (fun b hb => hu b (mem_of_mem_erase hb))
    refine ⟨K,hK.trans (erase_subset _ _),hr,?_⟩
    have hc' : G.card = (G.erase a).card + 1 := (card_erase_add_one ha).symm
    rw [hc',add_mul,one_mul]
    omega

/-- Removing all edges that fail at any scale costs at most the sum
of the smaller extremal numbers, times a constant depending only on L. -/
private lemma cost {e L : ℕ} (hn : 3+L ≤ n)
    (G : Finset (Finset (Fin n))) (hu : G.IsUniform 3) :
    ∃ K ⊆ G, rich e L K ∧ G.card ≤ K.card + 2^(3+L) *
      ∑ j ∈ Ico 3 e, Hypergraph.configurationExtremalNumber n 3 (j+3) j := by
  classical
  obtain ⟨K,hK,hr,hg⟩ := peel e L G hu
  refine ⟨K,hK,hr,?_⟩
  have bound (j : ℕ) : level G j ≤ 2^n *
      Hypergraph.configurationExtremalNumber n 3 (j+3) j := by
    have hs (S : Finset (Fin n)) : J G j S ≤
        Hypergraph.configurationExtremalNumber n 3 (j+3) j := by
      apply J_le
      intro A ha hf
      unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
      apply Finset.le_sup
      simp only [mem_filter,mem_powerset]
      refine ⟨?_,hf⟩
      intro b hb
      exact mem_powersetCard.mpr ⟨subset_univ _, hu b (mem_filter.mp (ha hb)).1⟩
    unfold level
    refine (sum_le_sum (s := univ) (fun S _ => hs S)).trans_eq ?_
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_finset, Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(n-(3+L)))
  rw [add_mul]
  refine hg.trans (Nat.add_le_add_left ?_ _)
  unfold total
  calc
    _ ≤ ∑ j ∈ Ico 3 e, 2^n * Hypergraph.configurationExtremalNumber n 3 (j+3) j :=
      sum_le_sum fun j _ => bound j
    _ = _ := by
      rw [← Finset.mul_sum, mul_right_comm, ← pow_add, Nat.add_sub_of_le hn]

private lemma linear_step (h : H3) (e : ℕ) (he : 4 ≤ e)
    (ih : ∀ j < e, 3 ≤ j →
      (fun n => (Hypergraph.configurationExtremalNumber n 3 (j+3) j : ℝ))
        =o[atTop] (fun n => (n : ℝ)^2)) :
    (fun n => (Hypergraph.extremalNumber n 3
      (fun H => H.IsLinearHypergraph ∧ ¬ H.ContainsSubgraph (e+3) e) : ℝ))
      =o[atTop] (fun n => (n : ℝ)^2) := by
  classical
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨L,hl⟩ := h e he (ε/2) (half_pos hε)
  let C : ℕ := 2^(3+L)
  let I := Ico 3 e
  have hc : 0 < (C : ℝ) := by unfold C; positivity
  have hi : 0 < (I.card : ℝ) := by
    have hI : 0 < I.card := card_pos.mpr ⟨3,mem_Ico.mpr ⟨le_rfl,he⟩⟩
    exact_mod_cast hI
  let δ := (ε/2) / (C * (I.card : ℝ))
  have hδ : 0 < δ := div_pos (half_pos hε) (mul_pos hc hi)
  have prev : ∀ᶠ n : ℕ in atTop, ∀ j ∈ I,
      (Hypergraph.configurationExtremalNumber n 3 (j+3) j : ℝ) ≤ δ*(n:ℝ)^2 := by
    apply (eventually_all_finset I).mpr
    intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
    filter_upwards [(isLittleO_iff.mp (ih j hj₂ hj₁)) hδ] with n hn
    rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn
  filter_upwards [hl,prev,eventually_ge_atTop (3+L)] with n hcore hp hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  unfold Hypergraph.extremalNumber
  refine (Nat.cast_le.mpr (Finset.sup_le fun G hG => Nat.le_floor ?_)).trans
    (Nat.floor_le (by positivity))
  simp only [mem_filter] at hG
  obtain ⟨hadm,hlin,hfree⟩ := hG
  have hu : G.IsUniform 3 := fun a ha => (mem_powersetCard.mp (mem_powerset.mp hadm ha)).2
  obtain ⟨K,hK,hr,hg⟩ := cost (e := e) hn G hu
  have hsmall : (K.card : ℝ) ≤ ε/2 * (n:ℝ)^2 := by
    apply hcore K (fun b hb => hu b (hK hb))
      (fun _ ha _ hb hne => hlin (hK ha) (hK hb) hne) ?_ hr
    rintro ⟨T,hT,ht⟩
    exact hfree ⟨T,hT,ht.trans (card_le_card (filter_subset_filter _ hK))⟩
  have hsum : (C : ℝ) * ∑ j ∈ I, (Hypergraph.configurationExtremalNumber n 3 (j+3) j : ℝ)
      ≤ ε/2 * (n:ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_left (sum_le_sum hp) hc.le).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
    unfold δ
    field_simp
  have hr' : (G.card : ℝ) ≤ (K.card : ℝ) +
      (C : ℝ) * ∑ j ∈ I, (Hypergraph.configurationExtremalNumber n 3 (j+3) j : ℝ) := by
    exact_mod_cast hg
  linarith only [hr', hsmall, hsum]

/-- If any e members of A would have a small common cover, then A has fewer than e members. -/
lemma few {n v e k : ℕ} {H A : Finset (Finset (Fin n))} {S : Finset (Fin n)}
    (hn : v ≤ n) (hf : ¬ H.ContainsSubgraph v e) (ha : A ⊆ H)
    (hsize : S.card + e*k ≤ v) (hrest : ∀ a ∈ A, (a \ S).card ≤ k) : A.card < e := by
  classical
  by_contra! hm
  obtain ⟨T, hTA, hT⟩ := exists_subset_card_eq hm
  let U := S ∪ T.biUnion (fun a => a \ S)
  have hU : U.card ≤ v := by
    refine (card_union_le _ _).trans (le_trans (Nat.add_le_add_left ?_ S.card) hsize)
    simpa only [← hT] using card_biUnion_le_card_mul T (fun a => a \ S) k
      (fun a h => hrest a (hTA h))
  obtain ⟨V, hUV, hV⟩ := exists_superset_card_eq hU (by simpa using hn)
  have hTV : T ⊆ H.filter (fun a => a ⊆ V) := by
    intro a hat
    refine mem_filter.mpr ⟨ha (hTA hat), fun x hx => hUV ?_⟩
    by_cases hs : x ∈ S
    · exact mem_union_left _ hs
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a, hat, mem_sdiff.mpr ⟨hx,hs⟩⟩)
  exact hf ⟨V, hV, by simpa only [← hT] using card_le_card hTV⟩

lemma project_triples {n r e : ℕ} (hr : 3 ≤ r) (he : 1 ≤ e)
    (hn : (r-2)*e+3 ≤ n) :
    Hypergraph.configurationExtremalNumber n r ((r-2)*e+3) e ≤
      (e-1) * Hypergraph.configurationExtremalNumber n 3 (e+3) e := by
  classical
  have hsizes : (e+3) + e*(r-3) = (r-2)*e+3 := by
    have h : r-2 = (r-3)+1 := by omega
    rw [h, Nat.add_mul, Nat.one_mul, Nat.mul_comm (r-3) e]
    omega
  unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  simp only [mem_filter] at hH
  obtain ⟨hadm, hfree⟩ := hH
  have hU : H.IsUniform r := fun a ha => (mem_powersetCard.mp (mem_powerset.mp hadm ha)).2
  have hex (a : Finset (Fin n)) (ha : a ∈ H) : ∃ t ⊆ a, t.card = 3 :=
    exists_subset_card_eq (by rw [hU a ha]; exact hr)
  let pick (a : Finset (Fin n)) := if ha : a ∈ H then (hex a ha).choose else ∅
  have hp {a} (ha : a ∈ H) : pick a ⊆ a ∧ (pick a).card = 3 := by
    simpa only [pick, dif_pos ha] using (hex a ha).choose_spec
  have hsmall (S : Finset (Fin n)) (hS : S.card ≤ e+3) :
      (H.filter fun a => pick a ⊆ S).card < e := by
    apply few (k := r-3) hn hfree (filter_subset _ _)
    · exact hsizes ▸ Nat.add_le_add_right hS (e*(r-3))
    · intro a ha
      obtain ⟨ha, hs⟩ := mem_filter.mp ha
      apply (card_le_card (sdiff_subset_sdiff_right a hs)).trans
      rw [card_sdiff_of_subset (hp ha).1, hU a ha, (hp ha).2]
  have hcount : H.card ≤ (e-1) * (H.image pick).card := by
    apply card_le_mul_card_image
    intro t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    have hc := hsmall (pick a) (by rw [(hp ha).2]; omega)
    have hsub : (H.filter fun x => pick x = pick a) ⊆ H.filter fun x => pick x ⊆ pick a := by
      intro x hx
      obtain ⟨hx, h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx, h.subset⟩
    have hh := card_le_card hsub
    omega
  apply hcount.trans
  apply Nat.mul_le_mul_left
  apply Finset.le_sup
  simp only [mem_filter, mem_powerset]
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    exact mem_powersetCard.mpr ⟨subset_univ _, (hp ha).2⟩
  · rintro ⟨S,hS,hm⟩
    let B := H.filter fun a => pick a ⊆ S
    have hi : ((H.image pick).filter fun t => t ⊆ S) ⊆ B.image pick := by
      intro t ht
      obtain ⟨ht,hs⟩ := mem_filter.mp ht
      obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
      exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,hs⟩)
    exact (not_le_of_gt (hsmall S hS.le)) (hm.trans ((card_le_card hi).trans card_image_le))

/-- A maximal linear subfamily covers every original triple by an intersecting pair. -/
theorem thin {n e : ℕ} (H : Finset (Finset (Fin n))) (hU : H.IsUniform 3)
    (hdeg : ∀ p : Finset (Fin n), p.card = 2 → (H.filter fun a => p ⊆ a).card < e) :
    ∃ G ⊆ H, G.IsLinearHypergraph ∧ H.card ≤ (3*(e-1))*G.card := by
  classical
  let candidates := H.powerset.filter Finset.IsLinearHypergraph
  have h0 : ∅ ∈ candidates := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (empty_subset _), by simp [Finset.IsLinearHypergraph]⟩
  obtain ⟨G, hG, hmax⟩ := exists_max_image candidates Finset.card ⟨_,h0⟩
  obtain ⟨hg, hlin⟩ := mem_filter.mp hG
  have hGH : G ⊆ H := mem_powerset.mp hg
  refine ⟨G,hGH,hlin,?_⟩
  have covers (a : Finset (Fin n)) (ha : a ∈ H) : ∃ b ∈ G, 2 ≤ (a ∩ b).card := by
    by_cases h : a ∈ G
    · exact ⟨a,h,by simp [hU a ha]⟩
    by_contra! hbad
    have hi : (insert a G).IsLinearHypergraph := by
      intro x hx y hy hxy
      change x ∈ insert a G at hx
      change y ∈ insert a G at hy
      rcases mem_insert.mp hx with hxa | hxG
      · subst x
        rcases mem_insert.mp hy with hya | hyG
        · exact False.elim (hxy hya.symm)
        · exact Nat.le_of_lt_succ (hbad y hyG)
      · rcases mem_insert.mp hy with hya | hyG
        · subst y
          rw [inter_comm]
          exact Nat.le_of_lt_succ (hbad x hxG)
        · exact hlin hxG hyG hxy
    have hm := hmax (insert a G) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset ha hGH),hi⟩)
    rw [card_insert_of_notMem h] at hm
    omega
  let B := fun b : Finset (Fin n) =>
    (b.powersetCard 2).biUnion (fun p => H.filter fun a => p ⊆ a)
  have hcover : H ⊆ G.biUnion B := by
    intro a ha
    obtain ⟨b,hb,hab⟩ := covers a ha
    obtain ⟨p,hp,hpc⟩ := exists_subset_card_eq hab
    have hpa : p ⊆ a := hp.trans inter_subset_left
    have hpb : p ⊆ b := hp.trans inter_subset_right
    exact mem_biUnion.mpr ⟨b,hb,mem_biUnion.mpr
      ⟨p,mem_powersetCard.mpr ⟨hpb,hpc⟩,mem_filter.mpr ⟨ha,hpa⟩⟩⟩
  have hsize (b : Finset (Fin n)) (hb : b ∈ G) : (B b).card ≤ 3*(e-1) := by
    have h := card_biUnion_le_card_mul (b.powersetCard 2)
      (fun p => H.filter fun a => p ⊆ a) (e-1) (fun p hp => by
        have := hdeg p (mem_powersetCard.mp hp).2
        omega)
    have hb3 : (b.powersetCard 2).card = 3 := by
      rw [card_powersetCard, hU b (hGH hb)]
      decide
    simpa only [B, hb3] using h
  exact (card_le_card hcover).trans (by
    simpa only [Nat.mul_comm G.card] using card_biUnion_le_card_mul G B (3*(e-1)) hsize)

lemma restrict_linear {n e : ℕ} (hn : e+3 ≤ n) :
    Hypergraph.configurationExtremalNumber n 3 (e+3) e ≤ (3*e)*(Hypergraph.extremalNumber n 3 (fun H => H.IsLinearHypergraph ∧ ¬ H.ContainsSubgraph (e+3) e)) := by
  classical
  unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  simp only [mem_filter] at hH
  obtain ⟨hadm,hfree⟩ := hH
  have hU : H.IsUniform 3 := fun a ha => (mem_powersetCard.mp (mem_powerset.mp hadm ha)).2
  have hdeg (p : Finset (Fin n)) (hp : p.card = 2) : (H.filter fun a => p ⊆ a).card < e := by
    apply few (S := p) (k := 1) hn hfree (filter_subset _ _)
    · omega
    · intro a ha
      obtain ⟨ha, hs⟩ := mem_filter.mp ha
      rw [card_sdiff_of_subset hs, hU a ha, hp]
  obtain ⟨G,hGH,hlin,hcard'⟩ := thin H hU hdeg
  have hcard := hcard'.trans (Nat.mul_le_mul_right G.card (Nat.mul_le_mul_left 3 (Nat.sub_le e 1)))
  apply hcard.trans (Nat.mul_le_mul_left _ ?_)
  apply Finset.le_sup
  simp only [mem_filter, mem_powerset]
  refine ⟨hGH.trans (mem_powerset.mp hadm), hlin, ?_⟩
  rintro ⟨S,hS,hm⟩
  exact hfree ⟨S,hS,hm.trans (card_le_card (filter_subset_filter _ hGH))⟩


private lemma triples (base : H2) (h : H3) (e : ℕ) (he : 3 ≤ e) :
    (fun n => (Hypergraph.configurationExtremalNumber n 3 (e+3) e : ℝ))
      =o[atTop] (fun n => (n : ℝ)^2) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases he3 : e = 3
    · subst e
      exact base
    have hlin := linear_step h e (by omega) ih
    rw [isLittleO_iff]
    intro ε hε
    have hp : (0 : ℝ) < ((3*e : ℕ) : ℝ) := by positivity
    filter_upwards [eventually_ge_atTop (e+3),
      (isLittleO_iff.mp hlin) (div_pos hε hp)] with n hn hs
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hs ⊢
    have hb := Nat.cast_le (α := ℝ) |>.mpr (restrict_linear hn)
    rw [Nat.cast_mul] at hb
    refine hb.trans ((mul_le_mul_of_nonneg_left hs hp.le).trans_eq ?_)
    field_simp

private lemma upper (base : H2) (h : H3) (r e : ℕ) (hr : 3 ≤ r) (he : 3 ≤ e) :
    (fun n => (Hypergraph.configurationExtremalNumber n r ((r-2)*e+3) e : ℝ))
      =o[atTop] (fun n => (n : ℝ)^2) := by
  rw [isLittleO_iff]
  intro ε hε
  have hp : (0 : ℝ) < ((e-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < e-1)
  filter_upwards [eventually_ge_atTop ((r-2)*e+3),
    (isLittleO_iff.mp (triples base h e he)) (div_pos hε hp)] with n hn hs
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hs ⊢
  have hb := Nat.cast_le (α := ℝ) |>.mpr (project_triples hr (by omega : 1 ≤ e) hn)
  rw [Nat.cast_mul] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_left hs hp.le).trans_eq ?_)
  field_simp

theorem main : H1 → H2 → H3 → type_of% @Erdos1178.erdos_1178 := by
  intro h1 h2 h3 r e hr he
  unfold Hypergraph.sparseConfigurationThreshold
  apply le_antisymm
  · have hv : (fun n ↦ (Hypergraph.configurationExtremalNumber n r ((r - 2) * e + 3) e : ℝ))
        =o[atTop] (fun n ↦ (n : ℝ) ^ 2) := by
      exact upper h2 h3 r e hr he
    exact iInf₂_le (f := fun (v : ℕ) (_ : (fun n ↦ (Hypergraph.configurationExtremalNumber n r v e : ℝ))
      =o[atTop] (fun n ↦ (n : ℝ) ^ 2)) => (v : ℕ∞)) ((r - 2) * e + 3) hv
  · refine le_iInf₂ fun v hv => ?_
    have hlt : (r - 2) * e + 2 < v := by
      by_contra hc
      exact h1 r e hr he v (by omega) hv
    exact_mod_cast (by omega : (r - 2) * e + 3 ≤ v)

end OMA.R_Erdos1178_erdos_1178_R3
