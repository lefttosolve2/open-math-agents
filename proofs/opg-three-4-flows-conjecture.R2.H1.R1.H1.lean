import OMAReductions.R_opg_three_4_flows_conjecture_R2_H1_R1

-- Credit: @dywsy21
-- Jaeger's construction using two disjoint spanning sets of binary incidence vectors.
-- We prove the required two-set packing theorem by uncrossing rank inequalities.

namespace JaegerPacking

open Finset Module

section Packing

variable {E : Type} [DecidableEq E]

-- Edges in the overlap are available for either set. For every S, the two
-- ranks inside S plus the number of edges outside S must cover the target.
def Feasible [Fintype E] (r : Finset E → ℕ) (A B : Finset E) : Prop :=
  ∀ S : Finset E, 2 * r univ + S.card ≤ r (A ∩ S) + r (B ∩ S) + Fintype.card E

lemma uncross (r : Finset E → ℕ)
    (sub : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    (A S T : Finset E) (e : E) (he : e ∈ T) :
    r (A ∩ (S ∪ T)) + r (A ∩ (S ∩ T).erase e) ≤
      r (A.erase e ∩ S) + r (A ∩ T) := by
  have hu : (A.erase e ∩ S) ∪ (A ∩ T) = A ∩ (S ∪ T) := by
    ext x
    simp only [mem_union, mem_inter, mem_erase]
    grind
  have hi : (A.erase e ∩ S) ∩ (A ∩ T) = A ∩ (S ∩ T).erase e := by
    ext x
    simp only [mem_inter, mem_erase]
    tauto
  rw [← hu, ← hi]
  exact sub _ _

variable [Fintype E]

-- If neither deletion works, both witnesses contain e. Uncross them and delete
-- e from the intersection. The two strict violations can lose only one unit.
lemma can_erase (r : Finset E → ℕ)
    (sub : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    {A B : Finset E} (h : Feasible r A B) (e : E) :
    Feasible r (A.erase e) B ∨ Feasible r A (B.erase e) := by
  by_contra! bad
  obtain ⟨S, hS⟩ := not_forall.mp bad.1
  obtain ⟨T, hT⟩ := not_forall.mp bad.2
  have es : e ∈ S := by
    by_contra he
    apply hS
    rw [erase_inter, erase_eq_of_notMem (fun hx => he (mem_inter.mp hx).2)]
    exact h S
  have et : e ∈ T := by
    by_contra he
    apply hT
    rw [erase_inter, erase_eq_of_notMem (fun hx => he (mem_inter.mp hx).2)]
    exact h T
  have ha := uncross r sub A S T e et
  have hb := uncross r sub B T S e es
  rw [union_comm T S, inter_comm T S] at hb
  have hu := h (S ∪ T)
  have hi := h ((S ∩ T).erase e)
  have hc := card_union_add_card_inter S T
  have hd := card_erase_add_one (mem_inter.mpr ⟨es, et⟩)
  omega

lemma pack (r : Finset E → ℕ)
    (sub : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    (bound : ∀ S : Finset E, 2 * r univ + S.card ≤ 2 * r S + Fintype.card E) :
    ∃ A B : Finset E, Disjoint A B ∧ 2 * r univ ≤ r A + r B := by
  have init : Feasible r univ univ := by
    intro S
    simpa only [univ_inter, two_mul] using bound S
  suffices aux : ∀ U A B : Finset E, A ∩ B = U → Feasible r A B →
      ∃ X Y : Finset E, Disjoint X Y ∧ 2 * r univ ≤ r X + r Y from
    aux _ _ _ rfl init
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro A B hab h
    refine ⟨A, B, disjoint_iff_inter_eq_empty.mpr hab, ?_⟩
    simpa only [inter_univ, card_univ, Nat.add_le_add_iff_right] using h univ
  | @insert e U he ih =>
    intro A B hab h
    rcases can_erase r sub h e with h' | h'
    · exact ih _ _ (by rw [erase_inter, hab, erase_insert he]) h'
    · exact ih _ _ (by rw [inter_erase, hab, erase_insert he]) h'

end Packing

abbrev K := ZMod 2

variable {V E : Type}

def CutBound [Fintype E] (d : E → V × V) : Prop :=
  ∀ s : V → Bool, (∃ u, s u = true) → (∃ w, s w = false) →
    4 ≤ (univ.filter (fun e => s (d e).1 ≠ s (d e).2)).card

-- A nonconstant labelling that is constant on the ends of each edge in S
-- gives at least four incidences per label and at most two per edge outside S.
lemma count_labels [Fintype V] [Fintype E] (d : E → V × V) (cut : CutBound d)
    {Y : Type} [DecidableEq Y] (c : V → Y) (S : Finset E)
    (same : ∀ e ∈ S, c (d e).1 = c (d e).2) (diff : ∃ u w, c u ≠ c w) :
    2 * (univ.image c).card + S.card ≤ Fintype.card E := by
  classical
  let R (y : Y) (e : E) := decide (c (d e).1 = y) ≠ decide (c (d e).2 = y)
  have h : (univ.image c).card * 4 ≤ (univ \ S).card * 2 := by
    apply card_mul_le_card_mul R
    · intro y hy
      obtain ⟨v, _, rfl⟩ := mem_image.mp hy
      obtain ⟨a, b, hab⟩ := diff
      have other : ∃ w, c w ≠ c v := by
        by_cases h : c a = c v
        · exact ⟨b, fun hb => hab (h.trans hb.symm)⟩
        · exact ⟨a, h⟩
      obtain ⟨w, hw⟩ := other
      apply (cut (fun u => decide (c u = c v)) ⟨v, by simp⟩ ⟨w, by simp [hw]⟩).trans
      apply card_le_card
      intro e he
      have hcross : R (c v) e := (mem_filter.mp he).2
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ e, ?_⟩, hcross⟩
      intro hs
      exact hcross (by rw [same e hs])
    · intro e _
      have hsub : (univ.image c).bipartiteBelow R e ⊆ {c (d e).1, c (d e).2} := by
        intro y hy
        have hr : R y e := (mem_filter.mp hy).2
        simp only [mem_insert, mem_singleton]
        by_contra! hn
        simp [R, Ne.symm hn.1, Ne.symm hn.2] at hr
      exact (card_le_card hsub).trans card_le_two
  have hc := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at hc
  omega

def space (f : E → V → K) (S : Finset E) : Submodule K (V → K) :=
  Submodule.span K (f '' (S : Set E))

noncomputable def rk (f : E → V → K) (S : Finset E) : ℕ :=
  finrank K (space f S)

lemma space_mono (f : E → V → K) {S T : Finset E} (h : S ⊆ T) :
    space f S ≤ space f T :=
  Submodule.span_mono (Set.image_mono h)

lemma submodular [Fintype V] [DecidableEq E] (f : E → V → K) (S T : Finset E) :
    rk f (S ∪ T) + rk f (S ∩ T) ≤ rk f S + rk f T := by
  have hu : space f (S ∪ T) = space f S ⊔ space f T := by
    simp only [space, coe_union, Set.image_union, Submodule.span_union]
  have hi : space f (S ∩ T) ≤ space f S ⊓ space f T :=
    le_inf (space_mono f inter_subset_left) (space_mono f inter_subset_right)
  unfold rk
  rw [hu, ← Submodule.finrank_sup_add_finrank_inf_eq (space f S) (space f T)]
  exact Nat.add_le_add le_rfl (Submodule.finrank_mono hi)

noncomputable def incidence [Fintype V] (d : E → V × V) (e : E) : V → K :=
  Pi.basisFun K V (d e).1 - Pi.basisFun K V (d e).2

-- Label each vertex by its basis vector modulo the span of S. The distinct
-- labels span the quotient, so counting them bounds the missing dimension.
lemma rank_bound [Fintype V] [Fintype E] (d : E → V × V) (cut : CutBound d) (S : Finset E) :
    2 * rk (incidence d) univ + S.card ≤ 2 * rk (incidence d) S + Fintype.card E := by
  classical
  let f := incidence d
  let P := space f S
  let c : V → (V → K) ⧸ P := P.mkQ ∘ Pi.basisFun K V
  have eq (e : E) : c (d e).1 = c (d e).2 ↔ f e ∈ P := Submodule.Quotient.eq P
  change 2 * finrank K (space f univ) + S.card ≤ 2 * finrank K P + Fintype.card E
  by_cases hc : ∀ u w, c u = c w
  · have hle : space f univ ≤ P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨e, _, rfl⟩
      exact (eq e).mp (hc _ _)
    have hd := Submodule.finrank_mono hle
    have hs := card_le_univ S
    omega
  push Not at hc
  have same (e : E) (he : e ∈ S) : c (d e).1 = c (d e).2 :=
    (eq e).mpr (Submodule.subset_span ⟨e, he, rfl⟩)
  have count := count_labels d cut c S same hc
  have hs : Submodule.span K (Set.range c) = ⊤ := by
    dsimp only [c]
    rw [Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq,
      ← LinearMap.range_eq_map, P.range_mkQ]
  have bd := finrank_span_le_card (R := K) (Set.range c)
  rw [hs, finrank_top, Set.toFinset_range] at bd
  have hdim := P.finrank_quotient_add_finrank
  have hle := (space f univ).finrank_le
  omega

lemma two_spans [Fintype V] [Fintype E] (d : E → V × V) (cut : CutBound d) :
    ∃ A B : Finset E, Disjoint A B ∧
      space (incidence d) A = space (incidence d) univ ∧
      space (incidence d) B = space (incidence d) univ := by
  classical
  obtain ⟨A, B, hd, h⟩ := pack _ (submodular (incidence d)) (rank_bound d cut)
  have ha := space_mono (incidence d) (subset_univ A)
  have hb := space_mono (incidence d) (subset_univ B)
  have h₁ := Submodule.finrank_mono ha
  have h₂ := Submodule.finrank_mono hb
  unfold rk at h
  exact ⟨A, B, hd, Submodule.eq_of_le_of_finrank_le ha (by omega),
    Submodule.eq_of_le_of_finrank_le hb (by omega)⟩

-- Subtract a linear combination supported on S from the constant one labelling.
lemma cancel_on_span [Fintype E] (f : E → V → K) (S : Finset E) (h : space f S = space f univ) :
    ∃ g : E → K, (∀ e ∉ S, g e = 1) ∧ ∑ e, g e • f e = 0 := by
  classical
  have ht : (∑ e, f e) ∈ space f S := by
    rw [h]
    exact Submodule.sum_mem _ fun e he => Submodule.subset_span ⟨e, he, rfl⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K).mp ht
  refine ⟨fun e => 1 - (if e ∈ S then a e else 0), fun e he => by simp [he], ?_⟩
  simp only [sub_smul, one_smul, ite_smul, zero_smul, sum_sub_distrib]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, ha, sub_self]

lemma balance [Fintype V] [Fintype E] [DecidableEq V] (d : E → V × V)
    (loopless : ∀ e, (d e).1 ≠ (d e).2)
    (g : E → K) (hg : ∑ e, g e • incidence d e = 0) (v : V) :
    ∑ e ∈ univ.filter (fun e => v ∈ s((d e).1, (d e).2)), g e = 0 := by
  have h := congrFun hg v
  rw [Finset.sum_apply, Pi.zero_apply] at h
  rw [sum_filter]
  refine (sum_congr rfl ?_).trans h
  intro e _
  by_cases ha : v = (d e).1
  · subst v
    simp [incidence, Sym2.mem_iff, loopless e]
  by_cases hb : v = (d e).2
  · subst v
    simp [incidence, Sym2.mem_iff, ha, ZMod.neg_eq_self_mod_two]
  simp [incidence, Sym2.mem_iff, ha, hb]

end JaegerPacking

open JaegerPacking

theorem OMA.solution : OMA.R_opg_three_4_flows_conjecture_R2_H1_R1.H1 := by
  intro V E _ _ _ d loopless _ cut
  obtain ⟨A, B, hd, ha, hb⟩ := two_spans d cut
  obtain ⟨g, goff, hg⟩ := cancel_on_span _ A ha
  obtain ⟨k, koff, hk⟩ := cancel_on_span _ B hb
  refine ⟨fun e => (g e, k e), fun e _ hz => ?_, fun v => ?_⟩
  · by_cases he : e ∈ A
    · have h : k e = 0 := congrArg Prod.snd hz
      exact one_ne_zero ((koff e (Finset.disjoint_left.mp hd he)).symm.trans h)
    · have h : g e = 0 := congrArg Prod.fst hz
      exact one_ne_zero ((goff e he).symm.trans h)
  · simp only [Set.mem_univ, if_true]
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact balance d loopless g hg v
    · rw [Prod.snd_sum]
      exact balance d loopless k hk v
