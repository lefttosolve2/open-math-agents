import OMAReductions.R_arxiv_2503_08406_R1_H2_R1_H2_R1
import Mathlib

/-!
# The matching-number-two bound for 2-resilient triple systems

Péter Frankl and Jian Wang, *On resilient hypergraphs*, arXiv:2503.08406,
Theorem 1.6 (Sections 4–6). A 2-resilient family of triples of matching
number two has at most 56 edges, on every finite ground set.

The proof separates the two possible overlaps of maximum-matching supports.
In the three-intersection case it counts the three trace sizes on a six-point
support. In the two-intersection case the four marked edges yield two centers.
A matching avoiding the centers gives a double count of the edges meeting
them. The six local extension counts range from zero to three. The finite
inequalities for these counts are proved by kernel reduction. The remaining
edges split between the two pairs of arms. When many of them survive the
deletion, alternate triples on one four-point set sharpen the center bound.

The maximum-matching transversal lemma and the final exact-surplus reduction
are from the host's existing reduction by @pRizz.
-/

section
/-! Matchings and links for Theorem 1.6 of Frankl and Wang, arXiv:2503.08406. -/

namespace ResilientTriples
open Finset OMA.S_arxiv_2503_08406 OMA.R_arxiv_2503_08406_R1_H2_R1_H2_R1
open scoped Classical

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def support {n : ℕ} (M : Family n) := M.biUnion id

theorem support_card {n s : ℕ} {F M : Family n} (hr : ∀ e ∈ F, e.card = 3)
    (hM : IsMatching F M) (hs : M.card = s) : (support M).card = 3*s := by
  have hd : (↑M : Set (Finset (Fin n))).PairwiseDisjoint id := fun e he f hf h => hM.2 e he f hf h
  rw [support,card_biUnion hd]
  calc _ = ∑ _e ∈ M, 3 := sum_congr rfl (fun e he => hr e (hM.1 he))
       _ = _ := by simp [hs,mul_comm]

/-- At least one distinct vertex of each matched edge survives in the second support. -/
theorem intersection_lower {n s : ℕ} {F M N : Family n} (hr : ∀ e ∈ F, e.card = 3)
    (hm : HasMatchingNumber F s) (hM : IsMatching F M) (hN : IsMatching F N)
    (hs : M.card = s) (ht : N.card = s) : s ≤ (support M ∩ support N).card := by
  have hit (e : Finset (Fin n)) (he : e ∈ M) : ∃ x, x ∈ e ∧ x ∈ support N :=
    not_disjoint_iff.mp (ResilientSurplus.hit_max_support hm hN ht (hM.1 he)
      (card_pos.mp (by rw [hr e (hM.1 he)]; decide)))
  choose f hfe hfN using hit
  have hsub (e : M) (_ : e ∈ M.attach) : f e.val e.property ∈ support M ∩ support N :=
    mem_inter.mpr ⟨mem_biUnion.mpr ⟨e.val,e.property,hfe e.val e.property⟩,hfN _ _⟩
  have hbound := card_le_card_of_injOn (s := M.attach) (fun e => f e.val e.property) hsub (by
    intro e _ g _ heq
    apply Subtype.ext
    by_contra! hne
    exact Finset.disjoint_left.mp (hM.2 _ e.property _ g.property hne)
      (hfe e.val e.property) ((show f e.val e.property = f g.val g.property from heq) ▸ hfe g.val g.property))
  simpa [hs] using hbound

def extenders {n : ℕ} (F : Family n) (P : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => x ∉ P ∧ insert x P ∈ F

theorem avoiding_support {n s : ℕ} {F : Family n} (hres : IsResilient F s)
    {P : Finset (Fin n)} (hP : P.card ≤ 2) :
    ∃ N : Family n, IsMatching F N ∧ N.card = s ∧ Disjoint P (support N) := by
  obtain ⟨N,hN,hNs,hd⟩ := hres P hP
  refine ⟨N,hN,hNs,disjoint_left.mpr ?_⟩
  intro x hx hxN
  obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hxN
  exact disjoint_left.mp (hd _ he) hxe hx

theorem extender_subset {n s : ℕ} {F N : Family n} (hm : HasMatchingNumber F s)
    (hN : IsMatching F N) (hs : N.card = s) {P : Finset (Fin n)}
    (hdis : Disjoint P (support N)) : extenders F P ⊆ support N := by
  intro x hx
  have he := (mem_filter.mp hx).2.2
  obtain ⟨y,hy,hyN⟩ := not_disjoint_iff.mp (ResilientSurplus.hit_max_support hm hN hs he (insert_nonempty _ _))
  rcases mem_insert.mp hy with rfl|hyP
  · exact hyN
  · exact (disjoint_left.mp hdis hyP hyN).elim

theorem extender_bound {n s : ℕ} {F : Family n} (hr : ∀ e ∈ F, e.card = 3)
    (hm : HasMatchingNumber F s) (hres : IsResilient F s) {P : Finset (Fin n)} (hP : P.card ≤ 2) :
    (extenders F P).card ≤ 3*s := by
  obtain ⟨N,hN,hs,hd⟩ := avoiding_support hres hP
  exact (card_le_card (extender_subset hm hN hs hd)).trans_eq (support_card hr hN hs)

theorem outside_extender_bound {n s d : ℕ} {F M : Family n} (hr : ∀ e ∈ F, e.card = 3)
    (hm : HasMatchingNumber F s) (hres : IsResilient F s) {P : Finset (Fin n)}
    (hP : P.card ≤ 2)
    (hint : ∀ N : Family n, IsMatching F N → N.card = s → d ≤ (support N ∩ support M).card) :
    (extenders F P \ support M).card ≤ 3*s-d := by
  obtain ⟨N,hN,hs,hd⟩ := avoiding_support hres hP
  have hsub : extenders F P \ support M ⊆ support N \ support M :=
    fun x hx => mem_sdiff.mpr ⟨extender_subset hm hN hs hd (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have hbound := card_le_card hsub
  apply hbound.trans
  rw [card_sdiff,support_card hr hN hs,inter_comm]
  exact Nat.sub_le_sub_left (hint N hN hs) _


theorem outside_four {n : ℕ} {F M : Family n} (hr : ∀ e ∈ F, e.card = 3)
    (hm : HasMatchingNumber F 2) (hres : IsResilient F 2) (hM : IsMatching F M)
    (hs : M.card = 2) {P : Finset (Fin n)} (hP : P.card ≤ 2) :
    (extenders F P \ support M).card ≤ 4 :=
  outside_extender_bound hr hm hres hP (d := 2)
    (fun _ hN ht => intersection_lower hr hm hN hM ht hs)

end ResilientTriples
end

section
open Finset OMA.S_arxiv_2503_08406
namespace ResilientTriples
open OMA.R_arxiv_2503_08406_R1_H2_R1_H2_R1.ResilientSurplus
open scoped Classical

private theorem separated_ne {n : ℕ} {A B : Finset (Fin n)} (ha : A.Nonempty)
    (hd : Disjoint A B) : A ≠ B := by
  rintro rfl
  obtain ⟨v,hv⟩ := ha
  exact disjoint_left.mp hd hv hv

theorem pair_matching {n : ℕ} {F : Family n} {A B : Finset (Fin n)}
    (hA : A ∈ F) (hB : B ∈ F) (hA0 : A.Nonempty) (hd : Disjoint A B) :
    IsMatching F {A,B} ∧ ({A,B}:Family n).card = 2 := by
  have hne : A ≠ B := separated_ne hA0 hd
  refine ⟨⟨?_,?_⟩,card_pair hne⟩
  · intro e he; simp only [mem_insert,mem_singleton] at he; rcases he with rfl|rfl <;> assumption
  · intro e he f hf hef
    simp only [mem_insert,mem_singleton] at he hf
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl
    · exact (hef rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hef rfl).elim

theorem inter_sum {n : ℕ} {F M : Family n} (hM : IsMatching F M) (R : Finset (Fin n)) :
    (support M ∩ R).card = ∑ e ∈ M, (e ∩ R).card := by
  have he : support M ∩ R = M.biUnion (fun e => e ∩ R) := by
    ext x; simp only [support,mem_inter,mem_biUnion,id_eq]; grind
  rw [he,card_biUnion]
  intro e he f hf hne
  exact (hM.2 _ he _ hf hne).mono (inter_subset_left ..) (inter_subset_left ..)

/-- Every petal must take a different vertex from a transversal outside the reference support. -/
theorem count_hit_petals {n : ℕ} {C : Family n} {U R D : Finset (Fin n)} {x : Fin n}
    (htrace : ∀ e ∈ C, e ∩ R = {x}) (hUx : x ∉ U) (hUD : Disjoint U D)
    (hp : (↑C : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e \ D))
    (hh : ∀ e ∈ C, ¬ Disjoint e U) : C.card ≤ (U \ R).card := by
  choose f hfe hfU using fun e (he : e ∈ C) => not_disjoint_iff.mp (hh e he)
  have hd (e : Finset (Fin n)) (he : e ∈ C) : f e he ∈ e \ D :=
    mem_sdiff.mpr ⟨hfe _ _,fun h => disjoint_left.mp hUD (hfU _ _) h⟩
  have hm (e : C) (_ : e ∈ C.attach) : f e.val e.property ∈ U \ R := by
    refine mem_sdiff.mpr ⟨hfU _ _,?_⟩
    intro h
    have he := mem_inter.mpr ⟨hfe e.val e.property,h⟩
    rw [htrace _ e.property,mem_singleton] at he
    exact hUx (he ▸ hfU e.val e.property)
  have hcard := card_le_card_of_injOn (s := C.attach) (fun e => f e.val e.property) hm (by
    intro e _ g _ heq
    apply Subtype.ext
    by_contra! hne
    exact disjoint_left.mp (hp e.property g.property hne) (hd _ e.property)
      ((show f e.val e.property = f g.val g.property from heq) ▸ hd _ g.property))
  simpa using hcard

/-- Frankl–Wang Fact 2.6 for a three-intersecting collection of maximum-matching supports.
Replacing one matched edge forces both edges of an avoiding matching to meet the
reference support in at least two vertices. -/
theorem three_intersecting_petals {n : ℕ} {F M C : Family n}
    (h3 : ∀ e ∈ F, e.card = 3) (hm : HasMatchingNumber F 2) (hres : IsResilient F 2)
    (hM : IsMatching F M) (hs : M.card = 2)
    (hint : ∀ N : Family n, IsMatching F N → N.card = 2 → 3 ≤ (support N ∩ support M).card)
    {x y : Fin n} (hCF : C ⊆ F) (htrace : ∀ e ∈ C, e ∩ support M = {x})
    (hp : (↑C : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e \ {x,y})) : C.card ≤ 2 := by
  by_contra! hbig
  obtain ⟨N,hN,hn,hd⟩ := avoiding_support hres (show ({x,y}:Finset (Fin n)).card ≤ 2 from card_le_two)
  have hx : x ∉ support N := fun h => disjoint_left.mp hd (mem_insert_self _ _) h
  have hfull := count_hit_petals htrace hx hd.symm hp (fun e he => hit_max_support hm hN hn (hCF he)
    (card_pos.mp (by rw [h3 _ (hCF he)]; decide)))
  have htwo (A : Finset (Fin n)) (ha : A ∈ N) : 2 ≤ (A ∩ support M).card := by
    have hAF := hN.1 ha
    have hA3 := h3 A hAF
    have hA0 : A.Nonempty := card_pos.mp (by omega)
    have hAS : A ⊆ support N := fun a h => mem_biUnion.mpr ⟨A,ha,h⟩
    have hAu := not_disjoint_iff.mp (hit_max_support hm hM hs hAF hA0)
    obtain ⟨v,hv,hvR⟩ := hAu
    have hvI : 0 < (support M ∩ A).card := card_pos.mpr ⟨v,mem_inter.mpr ⟨hvR,hv⟩⟩
    have hOut : (A \ support M).card ≤ 2 := by rw [card_sdiff,hA3]; omega
    obtain ⟨e,he,hAe⟩ : ∃ e ∈ C, Disjoint e A := by
      by_contra! hno
      exact hbig.not_ge ((count_hit_petals htrace (fun h => hx (hAS h))
        (hd.symm.mono_left hAS) hp hno).trans hOut)
    obtain ⟨hpair,hpair2⟩ := pair_matching hAF (hCF he) hA0 hAe.symm
    have h := hint _ hpair hpair2
    rw [inter_sum hpair, sum_insert (by
      rw [mem_singleton]; exact separated_ne hA0 hAe.symm),
      sum_singleton,htrace _ he,card_singleton] at h
    omega
  have hsize := sum_le_sum htwo
  change (∑ _ ∈ N, 2) ≤ ∑ e ∈ N, (e ∩ support M).card at hsize
  rw [← inter_sum hN,sum_const,hn] at hsize
  simp at hsize
  rw [card_sdiff,support_card h3 hN hn,inter_comm] at hfull
  omega

end ResilientTriples
end

section
open Finset OMA.S_arxiv_2503_08406
namespace ResilientTriples
open scoped Classical

def traced {n : ℕ} (F : Family n) (R P : Finset (Fin n)) := F.filter (fun e => e ∩ R = P)

def link {n : ℕ} (F : Family n) (R P : Finset (Fin n)) : Family n :=
  (traced F R P).image (fun e => e \ R)

theorem mem_link {n : ℕ} {F : Family n} {R P t : Finset (Fin n)} :
    t ∈ link F R P ↔ P ⊆ R ∧ Disjoint t R ∧ t ∪ P ∈ F := by
  constructor
  · rintro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨heF,he⟩ := mem_filter.mp he
    refine ⟨he ▸ inter_subset_right,disjoint_sdiff_self_left,?_⟩
    rw [← he,sdiff_union_inter]; exact heF
  · rintro ⟨hp,ht,he⟩
    apply mem_image.mpr
    refine ⟨t ∪ P,mem_filter.mpr ⟨he,?_⟩,?_⟩
    · rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp ht,inter_eq_left.mpr hp,empty_union]
    · ext x; simp only [mem_sdiff,mem_union]
      constructor
      · rintro ⟨hx|hx,hn⟩; exact hx; exact (hn (hp hx)).elim
      · intro hx; exact ⟨Or.inl hx,disjoint_left.mp ht hx⟩

theorem card_link {n : ℕ} (F : Family n) (R P : Finset (Fin n)) :
    (link F R P).card = (traced F R P).card := by
  apply card_image_of_injOn
  intro e he f hf h
  obtain ⟨_,heP⟩ := mem_filter.mp he
  obtain ⟨_,hfP⟩ := mem_filter.mp hf
  calc e = (e \ R) ∪ P := by rw [← heP,sdiff_union_inter]
       _ = (f \ R) ∪ P := congrArg (· ∪ P) (show e \ R = f \ R from h)
       _ = f := by rw [← hfP,sdiff_union_inter]

theorem link_size {n : ℕ} {F : Family n} (h3 : ∀ e ∈ F, e.card = 3)
    {R P t : Finset (Fin n)} (ht : t ∈ link F R P) : t.card+P.card = 3 := by
  obtain ⟨hP,hd,he⟩ := mem_link.mp ht
  exact (card_union_of_disjoint (hd.mono_right hP)).symm.trans (h3 _ he)

theorem link_pair {n : ℕ} {F : Family n} (h3 : ∀ e ∈ F, e.card = 3)
    {R P : Finset (Fin n)} (hP : P ⊆ R) (hp : P.card=2) :
    link F R P = (extenders F P \ R).image (fun v => {v}) := by
  ext t
  constructor
  · intro ht
    have hh := link_size h3 ht
    obtain ⟨v,rfl⟩ := card_eq_one.mp (by omega : t.card = 1)
    obtain ⟨_,hd,he⟩ := mem_link.mp ht
    have hnv : v ∉ R := fun h => disjoint_left.mp hd (mem_singleton_self _) h
    refine mem_image.mpr ⟨v,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun h => hnv (hP h),?_⟩,hnv⟩,rfl⟩
    simpa using he
  · intro ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    obtain ⟨hvF,hnv⟩ := mem_sdiff.mp hv
    apply mem_link.mpr
    exact ⟨hP,by simpa using hnv,by simpa using (mem_filter.mp hvF).2.2⟩

theorem graph_petals {n : ℕ} {F M C : Family n}
    (h3 : ∀ e ∈ F, e.card = 3) (hm : HasMatchingNumber F 2) (hres : IsResilient F 2)
    (hM : IsMatching F M) (hs : M.card = 2)
    (hint : ∀ N : Family n, IsMatching F N → N.card = 2 → 3 ≤ (support N ∩ support M).card)
    (x y : Fin n) (hC : C ⊆ link F (support M) {x})
    (hp : (↑C : Set (Finset (Fin n))).PairwiseDisjoint (fun t => t.erase y)) : C.card ≤ 2 := by
  let g (t : Finset (Fin n)) := insert x t
  have hinfo (t : Finset (Fin n)) (ht : t ∈ C) := mem_link.mp (hC ht)
  have hnx (t : Finset (Fin n)) (ht : t ∈ C) : x ∉ t := fun hx =>
    disjoint_left.mp (hinfo t ht).2.1 hx ((hinfo t ht).1 (mem_singleton_self x))
  have hi : Set.InjOn g C := by
    intro a ha b hb he
    simpa [g,hnx a ha,hnx b hb] using congrArg (fun e : Finset (Fin n) => e.erase x) he
  have hCF : C.image g ⊆ F := by
    intro e he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    simpa [g,union_comm] using (hinfo t ht).2.2
  have htrace (e : Finset (Fin n)) (he : e ∈ C.image g) : e ∩ support M={x} := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    ext v; simp only [g,mem_inter,mem_insert,mem_singleton]
    have hx := (hinfo t ht).1 (mem_singleton_self x)
    have hd := disjoint_left.mp (hinfo t ht).2.1
    grind
  have hpair : (↑(C.image g) : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e \ {x,y}) := by
    intro a ha b hb hne
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    have hd := hp ht hu (fun he => hne (congrArg g he))
    apply disjoint_left.mpr
    intro v h₁ h₂
    simp only [g,mem_sdiff,mem_insert,mem_singleton] at h₁ h₂
    have ht' : v ∈ t.erase y := mem_erase.mpr ⟨by tauto,by tauto⟩
    have hu' : v ∈ u.erase y := mem_erase.mpr ⟨by tauto,by tauto⟩
    exact disjoint_left.mp hd ht' hu'
  have hb := three_intersecting_petals h3 hm hres hM hs hint hCF htrace hpair
  simpa [card_image_of_injOn hi] using hb

end ResilientTriples
end

section
open Finset
namespace ResilientTriples
open scoped Classical
variable {α : Type*} [DecidableEq α]

def NoRepresentatives (A B C : Finset α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a=b ∨ a=c ∨ b=c

private theorem representatives_of_sizes {A B C : Finset α}
    (ha : 1 ≤ A.card) (hb : 2 ≤ B.card) (hc : 3 ≤ C.card) :
    ¬ NoRepresentatives A B C := by
  intro h
  obtain ⟨a,haA⟩ := card_pos.mp ha
  obtain ⟨b,hbB,hba⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a}:Finset α).card < B.card by rw [card_singleton]; omega)
  have hab : a ≠ b := fun he => hba (mem_singleton.mpr he.symm)
  obtain ⟨c,hcC,hcAB⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b}:Finset α).card < C.card by rw [card_pair hab]; omega)
  rcases h a haA b hbB c hcC with he|he|he
  · exact hab he
  · exact hcAB (mem_insert.mpr (Or.inl he.symm))
  · exact hcAB (mem_insert.mpr (Or.inr (mem_singleton.mpr he.symm)))

theorem no_representative_sizes {A B C : Finset α} (h : NoRepresentatives A B C) :
    (A.card = 0 ∨ B.card = 0 ∨ C.card = 0) ∨
    (A.card ≤ 1 ∧ B.card ≤ 1 ∨ A.card ≤ 1 ∧ C.card ≤ 1 ∨ B.card ≤ 1 ∧ C.card ≤ 1) ∨
    (A.card ≤ 2 ∧ B.card ≤ 2 ∧ C.card ≤ 2) := by
  have h' : ∀ {X Y Z : Finset α}, NoRepresentatives X Y Z →
      ¬ (1 ≤ X.card ∧ 2 ≤ Y.card ∧ 3 ≤ Z.card) := by
    rintro X Y Z h ⟨hx,hy,hz⟩; exact representatives_of_sizes hx hy hz h
  have hBAC : NoRepresentatives B A C := fun a ha b hb c hc => by
    rcases h b hb a ha c hc with he|he|he <;> tauto
  have hACB : NoRepresentatives A C B := fun a ha b hb c hc => by
    rcases h a ha c hc b hb with he|he|he <;> tauto
  have hBCA : NoRepresentatives B C A := fun a ha b hb c hc => by
    rcases h c hc a ha b hb with he|he|he <;> tauto
  have hCAB : NoRepresentatives C A B := fun a ha b hb c hc => by
    rcases h b hb c hc a ha with he|he|he <;> tauto
  have hCBA : NoRepresentatives C B A := fun a ha b hb c hc => by
    rcases h c hc b hb a ha with he|he|he <;> tauto
  have := h' h
  have := h' hBAC
  have := h' hACB
  have := h' hBCA
  have := h' hCAB
  have := h' hCBA
  omega

theorem three_links_le_six {A B C : Finset α} (h : NoRepresentatives A B C)
    (ha : A.card ≤ 3) (hb : B.card ≤ 3) (hc : C.card ≤ 3) :
    A.card+B.card+C.card ≤ 6 := by
  have := no_representative_sizes h
  omega

/-- Twice the Frankl–Wang weights for three disjoint crossing pairs. Each internal
edge has two crossing pairs and each edge with its third vertex outside has one. -/
theorem crossing_weights {A B C : Finset α} (h : NoRepresentatives A B C)
    {a b c : ℕ} (ha : A.card ≤ 4) (hb : B.card ≤ 4) (hc : C.card ≤ 4)
    (hia : a ≤ 4) (hib : b ≤ 4) (hic : c ≤ 4)
    (hxa : A.card+a ≤ 6) (hxb : B.card+b ≤ 6) (hxc : C.card+c ≤ 6) :
    (2*A.card+a)+(2*B.card+b)+(2*C.card+c) ≤ 24 := by
  have := no_representative_sizes h
  omega

end ResilientTriples
end

section
open Finset OMA.S_arxiv_2503_08406
namespace ResilientTriples
open scoped Classical

theorem forbid_third {n : ℕ} {F : Family n} (hm : HasMatchingNumber F 2)
    {A B C : Finset (Fin n)} (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F)
    (ha' : A.Nonempty) (hb' : B.Nonempty) (hab : Disjoint A B)
    (hac : Disjoint A C) (hbc : Disjoint B C) : False := by
  obtain ⟨hM,hm2⟩ := pair_matching ha hb ha' hab
  have ne_of_dis {t u : Finset (Fin n)} (ht : t.Nonempty) (hd : Disjoint t u) : t ≠ u := by
    rintro rfl
    obtain ⟨w,hw⟩ := ht
    exact disjoint_left.mp hd hw hw
  have hca : C ∉ ({A,B}:Family n) := by
    simp [Ne.symm (ne_of_dis ha' hac),Ne.symm (ne_of_dis hb' hbc)]
  have hM' : IsMatching F (insert C {A,B}) := by
    refine ⟨insert_subset hc hM.1,?_⟩
    intro e he f hf hne
    change e ∈ (insert C {A,B} : Family n) at he
    change f ∈ (insert C {A,B} : Family n) at hf
    simp only [mem_insert,mem_singleton] at he hf
    rcases he with he|he|he <;> rcases hf with hf|hf|hf <;> subst e <;> subst f <;>
      first | assumption | exact hab.symm | exact hac.symm | exact hbc.symm | exact (hne rfl).elim
  have hlt := hm.2 (show (insert C {A,B} : Family n).card ∈
    {k | ∃ M : Family n, IsMatching F M ∧ M.card=k} from ⟨_,hM',rfl⟩)
  rw [card_insert_of_notMem hca,hm2] at hlt
  omega

theorem link_cross {n : ℕ} {F M : Family n} {x y : Fin n}
    (hint : ∀ N : Family n, IsMatching F N → N.card = 2 → 3 ≤ (support N ∩ support M).card)
    (hxy : x ≠ y) {t u : Finset (Fin n)} (ht : t ∈ link F (support M) {x})
    (hu : u ∈ link F (support M) {y}) : ¬ Disjoint t u := by
  intro hd
  obtain ⟨hxR,htR,htF⟩ := mem_link.mp ht
  obtain ⟨hyR,huR,huF⟩ := mem_link.mp hu
  have he : Disjoint (t ∪ {x}) (u ∪ {y}) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨hd,htR.mono_right hyR⟩,huR.symm.mono_left hxR,by simpa using hxy⟩
  have ht0 : (t ∪ {x}).Nonempty := ⟨x,mem_union_right _ (mem_singleton_self _)⟩
  obtain ⟨hpair,hcard⟩ := pair_matching htF huF ht0 he
  have heq : t ∪ {x} ≠ u ∪ {y} := by
    rintro h
    exact disjoint_left.mp he ht0.choose_spec (h ▸ ht0.choose_spec)
  have h := hint _ hpair hcard
  rw [inter_sum hpair,sum_insert (by simpa using heq),sum_singleton,
    union_inter_distrib_right,union_inter_distrib_right,
    disjoint_iff_inter_eq_empty.mp htR,disjoint_iff_inter_eq_empty.mp huR,
    inter_eq_left.mpr hxR,inter_eq_left.mpr hyR] at h
  simp at h

theorem complementary_vertices {n : ℕ} {F : Family n} {R P U : Finset (Fin n)} {x : Fin n}
    (hm : HasMatchingNumber F 2) (hF : U ∈ F) (hU : U ⊆ R) (hP : P ⊆ R)
    (hx : x ∉ U) (hxp : x ∉ P) (hpu : Disjoint P U) {v : Fin n}
    (hv : v ∈ extenders F P \ R) {t : Finset (Fin n)} (ht : t ∈ link F R {x}) : v ∈ t := by
  by_contra hvt
  obtain ⟨_,htR,htF⟩ := mem_link.mp ht
  obtain ⟨hvE,hvR⟩ := mem_sdiff.mp hv
  have h0 : (t ∪ {x}).Nonempty := ⟨x,mem_union_right _ (mem_singleton_self _)⟩
  have hvx : v ≠ x := fun h => hvR (h ▸ (mem_link.mp ht).1 (mem_singleton_self x))
  apply forbid_third hm htF (mem_filter.mp hvE).2.2 hF h0 (insert_nonempty ..)
  · rw [disjoint_union_left,disjoint_insert_right,disjoint_insert_right]
    exact ⟨⟨hvt,htR.mono_right hP⟩,by simpa using hvx,by simpa using hxp⟩
  · rw [disjoint_union_left]
    exact ⟨htR.mono_right hU,by simpa using hx⟩
  · exact disjoint_insert_left.mpr ⟨fun h => hvR (hU h),hpu⟩

theorem pairs_no_representatives {n : ℕ} {F : Family n} (hm : HasMatchingNumber F 2)
    {P Q S R : Finset (Fin n)} (hp : P ⊆ R) (hq : Q ⊆ R) (hs : S ⊆ R)
    (hpq : Disjoint P Q) (hps : Disjoint P S) (hqs : Disjoint Q S) :
    NoRepresentatives (extenders F P \ R) (extenders F Q \ R) (extenders F S \ R) := by
  intro a ha b hb c hc
  by_contra! hn
  obtain ⟨haF,haR⟩ := mem_sdiff.mp ha
  obtain ⟨hbF,hbR⟩ := mem_sdiff.mp hb
  obtain ⟨hcF,hcR⟩ := mem_sdiff.mp hc
  have sep {X Y : Finset (Fin n)} {u v : Fin n} (hx : X ⊆ R) (hy : Y ⊆ R)
      (hu : u ∉ R) (hv : v ∉ R) (hne : u ≠ v) (hxy : Disjoint X Y) :
      Disjoint (insert u X) (insert v Y) := by
    rw [disjoint_insert_left,disjoint_insert_right]
    exact ⟨by simp [hne,show u ∉ Y from fun h => hu (hy h)],fun h => hv (hx h),hxy⟩
  exact forbid_third hm (mem_filter.mp haF).2.2 (mem_filter.mp hbF).2.2
    (mem_filter.mp hcF).2.2 (insert_nonempty ..) (insert_nonempty ..)
    (sep hp hq haR hbR hn.1 hpq) (sep hp hs haR hcR hn.2.1 hps)
    (sep hq hs hbR hcR hn.2.2 hqs)
end ResilientTriples
end

section
open Finset OMA.S_arxiv_2503_08406
namespace ResilientTriples
open scoped Classical
open OMA.R_arxiv_2503_08406_R1_H2_R1_H2_R1.ResilientSurplus

theorem opposite_extensions {α : Type*} [DecidableEq α] {A B X Y : Finset α}
    (hX : X.card=2) (hY : Y.card=2) (hd : Disjoint X Y) (ha : A.Nonempty) (hb : B.Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → (a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X)) :
    A.card + B.card ≤ 4 := by
  by_cases hdiff : ∃ a ∈ A, ∃ b ∈ B, a ≠ b
  · obtain ⟨a,ha',b,hb',hne⟩ := hdiff
    have hp := h a ha' b hb' hne
    have hsubA : A ⊆ X ∪ Y := by
      intro z hz
      by_cases hzb : z = b
      · subst z; rcases hp with hp|hp
        · exact mem_union_right _ hp.2
        · exact mem_union_left _ hp.2
      rcases h z hz b hb' hzb with hp|hp
      · exact mem_union_left _ hp.1
      · exact mem_union_right _ hp.1
    have hsubB : B ⊆ X ∪ Y := by
      intro z hz
      by_cases hza : a = z
      · subst z; rcases hp with hp|hp
        · exact mem_union_left _ hp.1
        · exact mem_union_right _ hp.1
      rcases h a ha' z hz hza with hp|hp
      · exact mem_union_right _ hp.2
      · exact mem_union_left _ hp.2
    have part (Z : Finset α) (hz : Z.card=2)
        (hd' : ∀ a ∈ A ∩ Z, ∀ b ∈ B ∩ Z, a=b) : (A ∩ Z).card + (B ∩ Z).card ≤ 2 := by
      by_cases hA : (A ∩ Z).Nonempty
      · by_cases hB : (B ∩ Z).Nonempty
        · obtain ⟨z,hz⟩ := hA
          obtain ⟨t,ht⟩ := hB
          have ha1 := card_le_card (show A ∩ Z ⊆ {t} from fun w hw => mem_singleton.mpr (hd' w hw t ht))
          have hb1 := card_le_card (show B ∩ Z ⊆ {z} from fun w hw => mem_singleton.mpr (hd' z hz w hw).symm)
          simp only [card_singleton] at ha1 hb1; omega
        · rw [not_nonempty_iff_eq_empty.mp hB,card_empty,add_zero]
          exact (card_le_card inter_subset_right).trans_eq hz
      · rw [not_nonempty_iff_eq_empty.mp hA,card_empty,zero_add]
        exact (card_le_card inter_subset_right).trans_eq hz
    have hx' := part X hX (by
      intro u hu v hv
      by_contra hn
      rcases h u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 hn with ht|ht
      · exact disjoint_left.mp hd (mem_inter.mp hv).2 ht.2
      · exact disjoint_left.mp hd (mem_inter.mp hu).2 ht.1)
    have hy' := part Y hY (by
      intro u hu v hv
      by_contra hn
      rcases h u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 hn with ht|ht
      · exact disjoint_left.mp hd ht.1 (mem_inter.mp hu).2
      · exact disjoint_left.mp hd ht.2 (mem_inter.mp hv).2)
    have splitC (T : Finset α) (ht : T ⊆ X ∪ Y) : T.card = (T ∩ X).card + (T ∩ Y).card := by
      conv_lhs => rw [← inter_eq_left.mpr ht,inter_union_distrib_left,
        card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right)]
    rw [splitC A hsubA,splitC B hsubB]
    omega
  · push Not at hdiff
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    have h₁ := card_le_card (show A ⊆ {b} from fun t ht => mem_singleton.mpr (hdiff t ht b hb))
    have h₂ := card_le_card (show B ⊆ {a} from fun t ht => mem_singleton.mpr (hdiff a ha t ht).symm)
    simp only [card_singleton] at h₁ h₂; omega

theorem opposing_side_hits {n : ℕ} {F : Family n} (hm : HasMatchingNumber F 2)
    {P Q T : Finset (Fin n)} (hT : T ∈ F) (hpq : Disjoint P Q) (hp : Disjoint P T)
    (hq : Disjoint Q T) {a b : Fin n} (ha : a ∈ extenders F P) (hb : b ∈ extenders F Q)
    (haq : a ∉ Q) (hbp : b ∉ P) (hne : a ≠ b) : a ∈ T ∨ b ∈ T := by
  by_contra! hout
  apply forbid_third hm (mem_filter.mp ha).2.2 (mem_filter.mp hb).2.2 hT
    (insert_nonempty ..) (insert_nonempty ..)
  · rw [disjoint_insert_left,disjoint_insert_right]
    exact ⟨by simp [hne,haq],hbp,hpq⟩
  · exact disjoint_insert_left.mpr ⟨hout.1,hp⟩
  · exact disjoint_insert_left.mpr ⟨hout.2,hq⟩

end ResilientTriples
end

section
namespace ResilientTriples
abbrev Center := Fin 2
abbrev Column := Fin 3
abbrev Slots := Center → Column → ℕ
def opposite (c : Center) : Center := 1-c
def nextColumn (i : Column) : Column := i+1
def prevColumn (i : Column) : Column := i+2

def OutsideCompatible (k : Slots) : Prop :=
  ∀ c i j, i ≠ j → 2 ≤ k c i → k (opposite c) j = 0

def Deficit (k : Slots) (y : Option Column) : Prop :=
  (∀ c i, k c i < 3) ∨ ∃ c i j, k c i = 3 ∧ y = some j ∧ i ≠ j

def ProtectedSlots (k : Slots) (free : Column) : Prop :=
  ∀ c i, i ≠ free → k c i ≤ 1

def slotCap (k : Slots) (loss free : Option Column) (c : Center) (i : Column) : ℕ :=
  let protectedCol := free.isSome && free != some i
  let across := if protectedCol && c = 0 then 0 else (if loss = some i then 2 else 3)
  let center := if protectedCol || (k 0 i = 3 || k 1 i = 3) then 0 else 1
  let own := (if k (opposite c) (nextColumn i) = 0 then 1 else 0) +
             (if k (opposite c) (prevColumn i) = 0 then 1 else 0)
  2*k c i + min (6-k c i) (across+center+own)

def sixSum (v : Slots) : ℕ :=
  v 0 0 + v 0 1 + v 0 2 + v 1 0 + v 1 1 + v 1 2

private def tab (a b c d e f : Fin 4) : Slots := ![![(a:ℕ),b,c],![(d:ℕ),e,f]]

private instance (k : Slots) : Decidable (OutsideCompatible k) := by unfold OutsideCompatible; infer_instance
private instance (k : Slots) (y : Option Column) : Decidable (Deficit k y) := by unfold Deficit; infer_instance
private instance (k : Slots) (i : Column) : Decidable (ProtectedSlots k i) := by unfold ProtectedSlots; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
private theorem finite_slots : ∀ a b c d e f : Fin 4,
    let k := tab a b c d e f
    OutsideCompatible k →
      (∀ y : Option Column, Deficit k y → sixSum (slotCap k y none) ≤ 36) ∧
      (∀ i : Column, ProtectedSlots k i → sixSum (slotCap k none (some i)) ≤ 28) := by
  decide

theorem slot_budgets (k : Slots) (hk : ∀ c i, k c i ≤ 3) (hc : OutsideCompatible k) :
    (∀ y : Option Column, Deficit k y → sixSum (slotCap k y none) ≤ 36) ∧
    (∀ i : Column, ProtectedSlots k i → sixSum (slotCap k none (some i)) ≤ 28) := by
  let z (c : Center) (i : Column) : Fin 4 := ⟨k c i,Nat.lt_succ_of_le (hk c i)⟩
  have he : tab (z 0 0) (z 0 1) (z 0 2) (z 1 0) (z 1 1) (z 1 2) = k := by
    funext c i
    fin_cases c <;> fin_cases i <;> rfl
  simpa only [he] using (show tab (z 0 0) (z 0 1) (z 0 2) (z 1 0) (z 1 1) (z 1 2) = k from he) ▸
    (finite_slots (z 0 0) (z 0 1) (z 0 2) (z 1 0) (z 1 1) (z 1 2) (he ▸ hc))
end ResilientTriples
end

section
open Finset OMA.S_arxiv_2503_08406
namespace ResilientTriples
open scoped Classical
open OMA.R_arxiv_2503_08406_R1_H2_R1_H2_R1.ResilientSurplus

structure Wing (n : ℕ) where
  center : Fin n
  left : Center ↪ Fin n
  right : Center ↪ Fin n
  apart : Disjoint (univ.map left) (univ.map right)
  fresh : center ∉ (univ.map left ∪ univ.map right)

namespace Wing
variable {n : ℕ} (w : Wing n)
def L := univ.map w.left
def R := univ.map w.right
def area := w.L ∪ w.R
def whole := insert w.center w.area
def Present (F : Family n) := insert w.center w.L ∈ F ∧ insert w.center w.R ∈ F
def cell (i j : Center) : Finset (Fin n) := {w.left i,w.right j}
def inner (F : Family n) := (w.area.powersetCard 3).filter (· ∈ F)
def outer (F : Family n) (C : Finset (Fin n)) (i j : Center) := extenders F (w.cell i j) \ (w.area ∪ C)
def busy (F : Family n) (C : Finset (Fin n)) :=
  F.filter fun e => Disjoint e C ∧ (w.L ∩ e).Nonempty ∧ (w.R ∩ e).Nonempty

theorem left_mem (i : Center) : w.left i ∈ w.L := mem_map_of_mem _ (mem_univ _)
theorem right_mem (j : Center) : w.right j ∈ w.R := mem_map_of_mem _ (mem_univ _)
theorem Lcard : w.L.card=2 := by simp [L]
theorem Rcard : w.R.card=2 := by simp [R]
theorem area_card : w.area.card=4 := by rw [area, card_union_of_disjoint (show Disjoint w.L w.R from w.apart),w.Lcard,w.Rcard]
theorem cell_sub (i j : Center) : w.cell i j ⊆ w.area := insert_subset
  (mem_union_left _ (w.left_mem i)) (singleton_subset_iff.mpr (mem_union_right _ (w.right_mem j)))
theorem cell_card (i j : Center) : (w.cell i j).card=2 :=
  card_pair fun h => disjoint_left.mp w.apart (w.left_mem i) (h ▸ w.right_mem j)
theorem cell_disjoint {i j i' j' : Center} (hi : i ≠ i') (hj : j ≠ j') :
    Disjoint (w.cell i j) (w.cell i' j') := by
  have hne (a b : Center) : w.left a ≠ w.right b := fun h =>
    disjoint_left.mp w.apart (w.left_mem a) (h ▸ w.right_mem b)
  simp [cell,hi.symm,hj.symm,hne,(hne i j').symm]
theorem left_whole : insert w.center w.L ⊆ w.whole :=
  insert_subset_insert w.center subset_union_left
theorem right_whole : insert w.center w.R ⊆ w.whole :=
  insert_subset_insert w.center subset_union_right
theorem area_whole : w.area ⊆ w.whole := subset_insert ..

theorem inner_card (F : Family n) : (w.inner F).card ≤ 4 := by
  calc _ ≤ (w.area.powersetCard 3).card := card_le_card (filter_subset ..)
       _ = _ := by rw [card_powersetCard,w.area_card]; decide

theorem busy_cover {F : Family n} (h3 : ∀ e ∈ F, e.card=3) (C : Finset (Fin n)) :
    (w.busy F C).card ≤ (w.inner F).card +
      ∑ i : Center, ∑ j : Center, (w.outer F C i j).card := by
  let group (i j : Center) := (w.outer F C i j).image (fun z => insert z (w.cell i j))
  have hs : w.busy F C ⊆ w.inner F ∪ univ.biUnion (fun i => univ.biUnion (group i)) := by
    intro e he
    obtain ⟨he,hd,⟨a,ha⟩,⟨b,hb⟩⟩ := mem_filter.mp he
    by_cases hin : e ⊆ w.area
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hin,h3 e he⟩,he⟩)
    obtain ⟨aL,hae⟩ := mem_inter.mp ha
    obtain ⟨bR,hbe⟩ := mem_inter.mp hb
    obtain ⟨i,_,rfl⟩ := mem_map.mp aL
    obtain ⟨j,_,rfl⟩ := mem_map.mp bR
    have hp : w.cell i j ⊆ e := insert_subset hae (singleton_subset_iff.mpr hbe)
    obtain ⟨z,hz⟩ := card_eq_one.mp (show (e \ w.cell i j).card=1 by
      rw [card_sdiff_of_subset hp,h3 _ he,w.cell_card])
    have hz' := mem_sdiff.mp (show z ∈ e \ w.cell i j from hz ▸ mem_singleton_self _)
    have heq : insert z (w.cell i j) = e := by rw [← singleton_union,← hz,sdiff_union_of_subset hp]
    have ho : z ∈ w.outer F C i j := by
      apply mem_sdiff.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _,hz'.2,heq ▸ he⟩,?_⟩
      intro h; rcases mem_union.mp h with h|h
      · exact hin (heq ▸ insert_subset h (w.cell_sub i j))
      · exact disjoint_left.mp hd hz'.1 h
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
      ⟨j,mem_univ _,mem_image.mpr ⟨z,ho,heq⟩⟩⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le.trans (sum_le_sum fun j _ => card_image_le))) _))

theorem outer_cap {F : Family n} (h3 : ∀ e ∈ F, e.card=3) (hm : HasMatchingNumber F 2)
    (hr : IsResilient F 2) (hw : w.Present F) {C : Finset (Fin n)} (hc : w.center ∈ C)
    (i j : Center) :
    (w.outer F C i j).card ≤ 5 ∧ ((w.inner F).Nonempty → (w.outer F C i j).card ≤ 4) := by
  let S := w.area ∪ C
  obtain ⟨N,hN,hNc,hd⟩ := avoiding_support hr (w.cell_card i j).le
  let D := support N
  have hD : D.card=6 := support_card h3 hN hNc
  have he := extender_subset hm hN hNc hd
  have hsub : w.outer F C i j ⊆ D \ S := fun z hz => mem_sdiff.mpr ⟨he (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
  have hle := card_le_card hsub
  rw [card_sdiff,hD] at hle
  have hit (e : Finset (Fin n)) (ht : e ∈ F) := not_disjoint_iff.mp
    (hit_max_support hm hN hNc ht (card_pos.mp (by rw [h3 _ ht]; decide)))
  obtain ⟨a,ha,haD⟩ := hit _ hw.1
  obtain ⟨b,hb,hbD⟩ := hit _ hw.2
  have hWS : w.whole ⊆ S := insert_subset (mem_union_right _ hc) subset_union_left
  have haI : a ∈ S ∩ D := mem_inter.mpr ⟨hWS (w.left_whole ha),haD⟩
  have hbI : b ∈ S ∩ D := mem_inter.mpr ⟨hWS (w.right_whole hb),hbD⟩
  have hpos := card_pos.mpr (show (S ∩ D).Nonempty from ⟨a,haI⟩)
  refine ⟨by omega,?_⟩
  rintro ⟨t,ht⟩
  obtain ⟨htP,htF⟩ := mem_filter.mp ht
  obtain ⟨v,hvt,hvD⟩ := hit _ htF
  have hvA := (mem_powersetCard.mp htP).1 hvt
  have hvI : v ∈ S ∩ D := mem_inter.mpr ⟨mem_union_left _ hvA,hvD⟩
  by_contra! hbig
  obtain ⟨z,hz⟩ := card_eq_one.mp (show (S ∩ D).card=1 by omega)
  rw [hz,mem_singleton] at haI hbI hvI
  subst a; subst b; subst v
  rcases mem_insert.mp ha with h|ha
  · exact w.fresh (h ▸ hvA)
  rcases mem_insert.mp hb with h|hb
  · exact w.fresh (h ▸ hvA)
  · exact disjoint_left.mp w.apart ha hb
end Wing
end ResilientTriples
end

section
open Finset OMA.S_arxiv_2503_08406
namespace ResilientTriples.Wing
open scoped Classical
variable {n : ℕ} (w v : Wing n) {F : Family n}

def centers : Finset (Fin n) := {w.center,v.center}
theorem area_centers (hd : Disjoint w.whole v.whole) : Disjoint w.area (w.centers v) := by
  rw [centers,disjoint_insert_right,disjoint_singleton_right]
  exact ⟨w.fresh,fun h => disjoint_left.mp hd (w.area_whole h) (mem_insert_self ..)⟩

theorem pair_outer {i j i' j' : Center} (hi : i ≠ i') (hj : j ≠ j')
    (hm : HasMatchingNumber F 2) (hv : v.Present F) (hd : Disjoint w.whole v.whole)
    (h₁ : (w.outer F (w.centers v) i j).Nonempty) (h₂ : (w.outer F (w.centers v) i' j').Nonempty) :
    (w.outer F (w.centers v) i j).card + (w.outer F (w.centers v) i' j').card ≤ 4 := by
  apply opposite_extensions (X := v.L) (Y := v.R) v.Lcard v.Rcard v.apart h₁ h₂
  intro a ha b hb hab
  obtain ⟨haE,haS⟩ := mem_sdiff.mp ha
  obtain ⟨hbE,hbS⟩ := mem_sdiff.mp hb
  have hP := (w.cell_sub i j).trans w.area_whole
  have hQ := (w.cell_sub i' j').trans w.area_whole
  have haq : a ∉ w.cell i' j' := fun h => haS (mem_union_left _ (w.cell_sub i' j' h))
  have hbp : b ∉ w.cell i j := fun h => hbS (mem_union_left _ (w.cell_sub i j h))
  have hav : a ≠ v.center := fun h => haS (mem_union_right _ (mem_insert_of_mem (mem_singleton.mpr h)))
  have hbv : b ≠ v.center := fun h => hbS (mem_union_right _ (mem_insert_of_mem (mem_singleton.mpr h)))
  have hit (T : Finset (Fin n)) (hT : T ∈ F) (ht : T ⊆ v.whole) := opposing_side_hits hm hT
    (w.cell_disjoint hi hj) (hd.mono hP ht) (hd.mono hQ ht) haE hbE haq hbp hab
  have hL := hit _ hv.1 v.left_whole
  have hR := hit _ hv.2 v.right_whole
  simp only [mem_insert,hav,hbv,false_or] at hL hR
  rcases hL with h|h <;> rcases hR with g|g
  · exact (disjoint_left.mp v.apart h g).elim
  · exact Or.inl ⟨h,g⟩
  · exact Or.inr ⟨g,h⟩
  · exact (disjoint_left.mp v.apart h g).elim

theorem busy_bounds (h3 : ∀ e ∈ F, e.card=3) (hm : HasMatchingNumber F 2)
    (hr : IsResilient F 2) (hw : w.Present F) (hv : v.Present F)
    (hd : Disjoint w.whole v.whole) :
    (w.busy F (w.centers v)).card ≤ 12 ∧
    (11 ≤ (w.busy F (w.centers v)).card → 3 ≤ (w.inner F).card) := by
  let Z := w.outer F (w.centers v)
  let I := w.inner F
  have one (i j : Center) := w.outer_cap h3 hm hr hw (C := w.centers v) (mem_insert_self ..) i j
  have two {i j i' j' : Center} (hi : i ≠ i') (hj : j ≠ j') (m : ℕ)
      (h4 : 4 ≤ m) (hz : ∀ a b, (Z a b).card ≤ m) : (Z i j).card + (Z i' j').card ≤ m := by
    by_cases h₁ : (Z i j).Nonempty
    · by_cases h₂ : (Z i' j').Nonempty
      · exact (w.pair_outer v hi hj hm hv hd h₁ h₂).trans h4
      · simp [not_nonempty_iff_eq_empty.mp h₂,hz]
    · simp [not_nonempty_iff_eq_empty.mp h₁,hz]
  have hsum (m : ℕ) (h4 : 4 ≤ m) (hz : ∀ a b, (Z a b).card ≤ m) :
      (∑ i : Center, ∑ j : Center, (Z i j).card) ≤ 2*m := by
    have h₁ := two (i:=0) (j:=0) (i':=1) (j':=1) (by decide) (by decide) m h4 hz
    have h₂ := two (i:=0) (j:=1) (i':=1) (j':=0) (by decide) (by decide) m h4 hz
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change ((Z 0 0).card+(Z 0 1).card)+((Z 1 0).card+(Z 1 1).card) ≤ _
    omega
  have hcover := w.busy_cover h3 (w.centers v)
  change _ ≤ I.card + ∑ i : Center, ∑ j : Center, (Z i j).card at hcover
  have hI : I.card ≤ 4 := w.inner_card F
  change _ ≤ 12 ∧ (11 ≤ _ → 3 ≤ I.card)
  by_cases hne : I.Nonempty
  · have hs := hsum 4 (by decide) (fun i j => (one i j).2 hne)
    constructor <;> omega
  · have hs := hsum 5 (by decide) (fun i j => (one i j).1)
    have hi : I.card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)
    constructor <;> omega

theorem inner_busy (_h3 : ∀ e ∈ F, e.card=3) (hd : Disjoint w.whole v.whole)
    {e : Finset (Fin n)} (he : e ∈ w.inner F) : e ∈ w.busy F (w.centers v) := by
  obtain ⟨hi,heF⟩ := mem_filter.mp he
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hi
  have both {X Y : Finset (Fin n)} (he : e ⊆ X ∪ Y) (hy : Y.card=2) : (X ∩ e).Nonempty := by
    by_contra h
    have hY : e ⊆ Y := fun a ha => (mem_union.mp (he ha)).resolve_left fun hx => h ⟨a,mem_inter.mpr ⟨hx,ha⟩⟩
    have := card_le_card hY
    omega
  refine mem_filter.mpr ⟨heF,(w.area_centers v hd).mono_left hsub,
    both hsub w.Rcard,both (show e ⊆ w.R ∪ w.L by rwa [union_comm]) w.Lcard⟩

theorem exists_bridge (h3 : ∀ e ∈ F, e.card=3) (hm : HasMatchingNumber F 2)
    (hv : v.Present F) (hd : Disjoint w.whole v.whole)
    (hlarge : 9 ≤ (w.busy F (w.centers v)).card) :
    ∃ e ∈ w.busy F (w.centers v), Disjoint e v.area := by
  by_contra! hno
  let Z := w.outer F (w.centers v)
  have harea : Disjoint w.area v.area := hd.mono w.area_whole v.area_whole
  have hinner : w.inner F = ∅ := not_nonempty_iff_eq_empty.mp (by
    rintro ⟨e,he⟩
    exact hno e (w.inner_busy v h3 hd he) (harea.mono_left (mem_powersetCard.mp (mem_filter.mp he).1).1))
  have hsub (i j : Center) : Z i j ⊆ v.area := by
    intro a ha
    obtain ⟨he,hout⟩ := mem_sdiff.mp ha
    have hP := w.cell_sub i j
    have hbusy : insert a (w.cell i j) ∈ w.busy F (w.centers v) := by
      apply mem_filter.mpr
      refine ⟨(mem_filter.mp he).2.2,disjoint_insert_left.mpr
        ⟨fun h => hout (mem_union_right _ h),(w.area_centers v hd).mono_left hP⟩,?_,?_⟩
      · exact ⟨w.left i,mem_inter.mpr ⟨w.left_mem i,mem_insert_of_mem (mem_insert_self ..)⟩⟩
      · exact ⟨w.right j,mem_inter.mpr ⟨w.right_mem j,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩⟩
    by_contra hn
    exact hno _ hbusy (disjoint_insert_left.mpr ⟨hn,harea.mono_left hP⟩)
  have hsum {i j i' j' : Center} (hi : i ≠ i') (hj : j ≠ j') :
      (Z i j).card + (Z i' j').card ≤ 4 := by
    by_cases h₁ : (Z i j).Nonempty
    · by_cases h₂ : (Z i' j').Nonempty
      · exact w.pair_outer v hi hj hm hv hd h₁ h₂
      · rw [not_nonempty_iff_eq_empty.mp h₂,card_empty,add_zero]
        exact (card_le_card (hsub i j)).trans_eq v.area_card
    · rw [not_nonempty_iff_eq_empty.mp h₁,card_empty,zero_add]
      exact (card_le_card (hsub i' j')).trans_eq v.area_card
  have h := w.busy_cover h3 (w.centers v)
  rw [hinner,card_empty,zero_add] at h
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
  change _ ≤ ((Z 0 0).card+(Z 0 1).card)+((Z 1 0).card+(Z 1 1).card) at h
  have h₁ := hsum (i:=0) (j:=0) (i':=1) (j':=1) (by decide) (by decide)
  have h₂ := hsum (i:=0) (j:=1) (i':=1) (j':=0) (by decide) (by decide)
  omega
end ResilientTriples.Wing
end

section
open Finset OMA.S_arxiv_2503_08406
namespace ResilientTriples
open OMA.R_arxiv_2503_08406_R1_H2_R1_H2_R1.ResilientSurplus
open scoped Classical

/-- When a center--vertex pair has three extensions outside the eight marked
vertices, its avoiding matching leaves a further vertex on each marked triple
uncovered. Those two vertices make a missing edge with either center. -/
theorem center_witness {n : ℕ} {F : Family n} (h3 : ∀ e ∈ F, e.card=3)
    (hm : HasMatchingNumber F 2) (hres : IsResilient F 2)
    {A B C : Finset (Fin n)} (hA : A ∈ F) (hB : B ∈ F) (hab : Disjoint A B)
    (hC : Disjoint C (A ∪ B)) {u x : Fin n} (hu : u ∈ C) (hx : x ∈ A)
    (hbig : 3 ≤ (extenders F {u,x} \ ((A ∪ B) ∪ C)).card) :
    (extenders F {u,x} \ ((A ∪ B) ∪ C)).card = 3 ∧
    Disjoint C (extenders F {u,x}) ∧
    ∃ y ∈ A, y ≠ x ∧ ∃ j ∈ B, ∀ c ∈ C, insert c {y,j} ∉ F := by
  let R := A ∪ B
  let S := R ∪ C
  let K := extenders F {u,x} \ S
  change 3 ≤ K.card at hbig
  obtain ⟨N,hN,hNc,hd⟩ := avoiding_support hres (show ({u,x}:Finset (Fin n)).card ≤ 2 from card_le_two)
  let D := support N
  have hD : D.card = 6 := support_card h3 hN hNc
  have hE : extenders F {u,x} ⊆ D := extender_subset hm hN hNc hd
  have hK : K ⊆ D := sdiff_subset.trans hE
  have hKS : Disjoint K S := disjoint_sdiff_self_left
  have hAk := h3 A hA
  have hBk := h3 B hB
  obtain ⟨hAB,hABc⟩ := pair_matching hA hB ⟨x,hx⟩ hab
  have hsupp : support ({A,B}:Family n) = R := by simp [support,R]
  have hitR (t : Finset (Fin n)) (ht : t ∈ F) : ¬ Disjoint t R :=
    hsupp ▸ hit_max_support hm hAB hABc ht (card_pos.mp (by rw [h3 t ht]; decide))
  have hhitB (t : Finset (Fin n)) (ht : t ∈ N) : ¬ Disjoint t B := by
    intro htB
    have htF := hN.1 ht
    obtain ⟨v,hv,hvR⟩ := not_disjoint_iff.mp (hitR t htF)
    have hI : 0 < (S ∩ t).card := card_pos.mpr ⟨v,mem_inter.mpr ⟨mem_union_left _ hvR,hv⟩⟩
    have htl : (t \ S).card < K.card := by rw [card_sdiff,h3 t htF]; omega
    obtain ⟨w,hw,hw'⟩ := exists_mem_notMem_of_card_lt_card htl
    obtain ⟨he,hws⟩ := mem_sdiff.mp hw
    have hwt : w ∉ t := fun h => hw' (mem_sdiff.mpr ⟨h,hws⟩)
    have htD : t ⊆ D := fun _ hv => mem_biUnion.mpr ⟨t,ht,hv⟩
    have hPt := hd.mono_right htD
    have hPB : Disjoint ({u,x}:Finset (Fin n)) B := by
      rw [disjoint_insert_left,disjoint_singleton_left]
      exact ⟨fun h => disjoint_left.mp hC hu (mem_union_right _ h),disjoint_left.mp hab hx⟩
    have ht0 := card_pos.mp (show 0 < t.card by rw [h3 t htF]; decide)
    exact forbid_third hm htF hB (mem_filter.mp he).2.2 ht0 (card_pos.mp (by omega))
      htB (disjoint_insert_right.mpr ⟨hwt,hPt.symm⟩)
      (disjoint_insert_right.mpr ⟨fun h => hws (mem_union_left _ (mem_union_right _ h)),hPB.symm⟩)
  obtain ⟨t,z,htz,hNz⟩ := card_eq_two.mp hNc
  have ht : t ∈ N := by simp [hNz]
  have hz : z ∈ N := by simp [hNz]
  obtain ⟨b₁,hb₁t,hb₁⟩ := not_disjoint_iff.mp (hhitB t ht)
  obtain ⟨b₂,hb₂z,hb₂⟩ := not_disjoint_iff.mp (hhitB z hz)
  have hbb : b₁ ≠ b₂ := fun h => disjoint_left.mp (hN.2 _ ht _ hz htz) hb₁t (h ▸ hb₂z)
  have hBD : 2 ≤ (B ∩ D).card := by
    rw [← card_pair hbb]
    apply card_le_card
    intro b h
    rcases mem_insert.mp h with rfl|h
    · exact mem_inter.mpr ⟨hb₁,mem_biUnion.mpr ⟨t,ht,hb₁t⟩⟩
    · obtain rfl := mem_singleton.mp h
      exact mem_inter.mpr ⟨hb₂,mem_biUnion.mpr ⟨z,hz,hb₂z⟩⟩
  have hAD : 0 < (A ∩ D).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp
    (hit_max_support hm hN hNc hA ⟨x,hx⟩))
  let L := (A ∩ D) ∪ (B ∩ D)
  have hLR : L ⊆ R := union_subset_union (inter_subset_left ..) (inter_subset_left ..)
  have hLD : L ⊆ D := union_subset (inter_subset_right ..) (inter_subset_right ..)
  have hKL := hKS.mono_right (hLR.trans (subset_union_left (s₂ := C)))
  have htot : K ∪ L ⊆ D := union_subset hK hLD
  have hsum : (K ∪ L).card = K.card + ((A ∩ D).card + (B ∩ D).card) := by
    rw [card_union_of_disjoint hKL]; dsimp only [L]
    rw [card_union_of_disjoint
      (hab.mono (inter_subset_left ..) (inter_subset_left ..))]
  have hle := card_le_card htot
  have hEq : K ∪ L = D := eq_of_subset_of_card_le htot (by omega)
  have hCD : Disjoint C D := by
    rw [← hEq,disjoint_union_right]
    exact ⟨hKS.symm.mono_left subset_union_right,hC.mono_right hLR⟩
  refine ⟨show K.card=3 by omega,hCD.mono_right hE,?_⟩
  have hys : (insert x (A ∩ D)).card < A.card := by have := card_insert_le x (A ∩ D); omega
  obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card hys
  have hyD : y ∉ D := fun h => hy' (mem_insert_of_mem (mem_inter.mpr ⟨hy,h⟩))
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card (show (B ∩ D).card < B.card by omega)
  have hjD : j ∉ D := fun h => hj' (mem_inter.mpr ⟨hj,h⟩)
  refine ⟨y,hy,fun h => hy' (mem_insert.mpr (Or.inl h)),j,hj,?_⟩
  intro c hc he
  apply hit_max_support hm hN hNc he (insert_nonempty ..)
  rw [disjoint_insert_left,disjoint_insert_left,disjoint_singleton_left]
  exact ⟨disjoint_left.mp hCD hc,hyD,hjD⟩

end ResilientTriples
end

section
open Finset OMA.S_arxiv_2503_08406
namespace ResilientTriples
open scoped Classical

theorem extender_sum {n : ℕ} {F : Family n} (h3 : ∀ e ∈ F, e.card = 3)
    (P : Finset (Fin n)) (hP : P.card = 2) (f : Finset (Fin n) → ℕ) :
    (∑ z ∈ extenders F P, f (insert z P)) = ∑ e ∈ F, if P ⊆ e then f e else 0 := by
  rw [← sum_filter]
  apply sum_bij (fun z _ => insert z P)
  · intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).2.2,subset_insert ..⟩
  · intro z hz w hw h
    have hz' := mem_filter.mp hz
    have hw' := mem_filter.mp hw
    have hm : z ∈ insert w P := h ▸ mem_insert_self _ _
    exact (mem_insert.mp hm).resolve_right hz'.2.1
  · intro e he
    obtain ⟨heF,hPe⟩ := mem_filter.mp he
    obtain ⟨z,hz⟩ := card_eq_one.mp (show (e \ P).card = 1 by rw [card_sdiff_of_subset hPe,h3 e heF,hP])
    have hz' : z ∈ e \ P := hz ▸ mem_singleton_self z
    have heq : insert z P = e := by rw [← singleton_union,← hz,sdiff_union_of_subset hPe]
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hz').2,heq ▸ heF⟩,heq⟩
  · exact fun _ _ => rfl

def slotScore {n : ℕ} (F : Family n) (S : Finset (Fin n)) (c a : Fin n) : ℕ :=
  2*(extenders F {c,a} \ S).card + (extenders F {c,a} ∩ S).card

private theorem sum_hit_const {α : Type*} [DecidableEq α] (X E : Finset α) (w : ℕ) :
    (∑ x ∈ X, if x ∈ E then w else 0) = (X ∩ E).card * w := by
  rw [← sum_filter]
  simp [filter_mem_eq_inter]

theorem slot_sum {n : ℕ} {F : Family n} (h3 : ∀ e ∈ F, e.card=3)
    {C R : Finset (Fin n)} (hd : Disjoint C R)
    (hit : ∀ e ∈ F, ¬ Disjoint R e) :
    (∑ c ∈ C, ∑ a ∈ R, slotScore F (R ∪ C) c a) =
      2 * (F.filter (fun e => (C ∩ e).Nonempty)).card := by
  let S := R ∪ C
  let w (e : Finset (Fin n)) : ℕ := if e ⊆ S then 1 else 2
  have hslot (c : Fin n) (hc : c ∈ C) (a : Fin n) (ha : a ∈ R) :
      slotScore F S c a = ∑ e ∈ F, if {c,a} ⊆ e then w e else 0 := by
    have hca : c ≠ a := fun h => disjoint_left.mp hd hc (h ▸ ha)
    rw [← extender_sum h3 {c,a} (card_pair hca) w]
    let E := extenders F {c,a}
    have hP : ({c,a} : Finset (Fin n)) ⊆ S := insert_subset (mem_union_right R hc)
      (singleton_subset_iff.mpr (mem_union_left C ha))
    have hh (z : Fin n) : w (insert z {c,a}) = if z ∈ S then 1 else 2 := by
      simp [w,insert_subset_iff,hP]
    simp_rw [hh]
    change 2*(E \ S).card + (E ∩ S).card = _
    have hu : (E \ S) ∪ (E ∩ S) = E := sdiff_union_inter E S
    conv_rhs => change (∑ z ∈ E, if z ∈ S then 1 else 2)
    rw [← hu,sum_union (disjoint_sdiff_self_left.mono_right inter_subset_right)]
    rw [sum_congr rfl (g := fun _ => 2) (fun z h => if_neg (mem_sdiff.mp h).2),
      sum_congr rfl (g := fun _ => 1) (fun z h => if_pos (mem_inter.mp h).2)]
    simp [hu,mul_comm]
  have hpair (e : Finset (Fin n)) : (∑ c ∈ C, ∑ a ∈ R, if {c,a} ⊆ e then w e else 0) =
      (C ∩ e).card * ((R ∩ e).card * w e) := by
    rw [← sum_hit_const]
    apply sum_congr rfl
    intro c hc
    by_cases hce : c ∈ e
    · simp [insert_subset_iff,hce,sum_hit_const]
    · simp [insert_subset_iff,hce]
  have heval (e : Finset (Fin n)) (he : e ∈ F) :
      (C ∩ e).card * ((R ∩ e).card * w e) = if (C ∩ e).Nonempty then 2 else 0 := by
    have hdis := hd.symm.mono (inter_subset_left (s₁ := R) (s₂ := e)) (inter_subset_left (s₁ := C) (s₂ := e))
    have hsize : (S ∩ e).card = (R ∩ e).card + (C ∩ e).card := by
      rw [show S=R ∪ C from rfl,union_inter_distrib_right,card_union_of_disjoint hdis]
    have hle := card_le_card (inter_subset_right (s₁ := S) (s₂ := e))
    have hr := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (hit e he))
    have he3 := h3 e he
    by_cases hC : (C ∩ e).Nonempty
    · rw [if_pos hC]
      have hcp := card_pos.mpr hC
      by_cases hs : e ⊆ S
      · have hI : S ∩ e = e := inter_eq_right.mpr hs
        rw [hI] at hsize
        have hw : w e=1 := if_pos hs
        rw [hw,mul_one]
        rcases (show (R ∩ e).card=1 ∨ (R ∩ e).card=2 by omega) with h|h <;> rw [h] <;> omega
      · have hlt : (S ∩ e).card < e.card := by
          by_contra! hg
          exact hs (fun x hx => (mem_inter.mp ((eq_of_subset_of_card_le inter_subset_right hg).symm ▸ hx)).1)
        have hw : w e=2 := if_neg hs
        rw [hw,show (R ∩ e).card=1 by omega,show (C ∩ e).card=1 by omega]
    · simp [not_nonempty_iff_eq_empty.mp hC]
  calc _ = ∑ c ∈ C, ∑ a ∈ R, ∑ e ∈ F, if {c,a} ⊆ e then w e else 0 :=
            sum_congr rfl fun c hc => sum_congr rfl fun a ha => hslot c hc a ha
       _ = ∑ e ∈ F, ∑ c ∈ C, ∑ a ∈ R, if {c,a} ⊆ e then w e else 0 := by
            simp_rw [sum_comm (s := R) (t := F)]; rw [sum_comm]
       _ = ∑ e ∈ F, if (C ∩ e).Nonempty then 2 else 0 :=
            sum_congr rfl fun e he => (hpair e).trans (heval e he)
       _ = _ := by rw [← sum_filter]; simp [mul_comm]

end ResilientTriples
end

section
open Finset OMA.S_arxiv_2503_08406
namespace ResilientTriples
open scoped Classical
structure SideFrame (n : ℕ) where
  center : Center ↪ Fin n
  column : Column ↪ Fin n
  B : Finset (Fin n)

namespace SideFrame
variable {n : ℕ} (f : SideFrame n)
def C := univ.map f.center
def A := univ.map f.column
def S := (f.A ∪ f.B) ∪ f.C
def P (c : Center) (i : Column) : Finset (Fin n) := {f.center c,f.column i}
def out (F : Family n) (c : Center) (i : Column) := extenders F (f.P c i) \ f.S
def k (F : Family n) : Slots := fun c i => (f.out F c i).card
def score (F : Family n) : Slots := fun c i => slotScore F f.S (f.center c) (f.column i)

theorem center_mem (c : Center) : f.center c ∈ f.C := mem_map_of_mem _ (mem_univ _)
theorem column_mem (i : Column) : f.column i ∈ f.A := mem_map_of_mem _ (mem_univ _)
theorem p_sub (c : Center) (i : Column) : f.P c i ⊆ f.S :=
  insert_subset (mem_union_right _ (f.center_mem c)) (singleton_subset_iff.mpr
    (mem_union_left _ (mem_union_left _ (f.column_mem i))))
theorem pcard (hC : Disjoint f.C (f.A ∪ f.B)) (c : Center) (i : Column) : (f.P c i).card = 2 :=
  card_pair fun h => disjoint_left.mp hC (f.center_mem c) (mem_union_left _ (h ▸ f.column_mem i))
theorem p_disjoint_B (hd : Disjoint f.A f.B) (hC : Disjoint f.C (f.A ∪ f.B))
    (c : Center) (i : Column) : Disjoint (f.P c i) f.B :=
  disjoint_insert_left.mpr ⟨fun h => disjoint_left.mp hC (f.center_mem c) (mem_union_right _ h),
    disjoint_singleton_left.mpr (disjoint_left.mp hd (f.column_mem i))⟩
theorem p_disjoint (hC : Disjoint f.C (f.A ∪ f.B)) {c d : Center} (hcd : c ≠ d)
    {i j : Column} (hij : i ≠ j) : Disjoint (f.P c i) (f.P d j) := by
  have hne (u : Center) (v : Column) : f.center u ≠ f.column v :=
    fun h => disjoint_left.mp hC (f.center_mem u) (mem_union_left _ (h ▸ f.column_mem v))
  simp [P,hcd.symm,hij.symm,hne,(hne c j).symm]
theorem opposite_ne (c : Center) : c ≠ opposite c := by fin_cases c <;> decide
theorem next_ne (i : Column) : i ≠ nextColumn i := by fin_cases i <;> decide
theorem prev_ne (i : Column) : i ≠ prevColumn i := by fin_cases i <;> decide
theorem next_prev_ne (i : Column) : nextColumn i ≠ prevColumn i := by fin_cases i <;> decide

/-- Two disjoint marked pairs in one side cannot extend to two distinct
outside vertices, since the opposite triple already forms the third edge. -/
theorem outside_compatible {F : Family n} (hm : HasMatchingNumber F 2)
    (hB : f.B ∈ F) (hd : Disjoint f.A f.B) (hC : Disjoint f.C (f.A ∪ f.B)) :
    OutsideCompatible (f.k F) := by
  intro c i j hij hk
  let d := opposite c
  by_contra hn
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (f.out F d j).card by exact Nat.pos_of_ne_zero hn)
  obtain ⟨x,hx,hxy⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y}:Finset (Fin n)).card < (f.out F c i).card by rw [card_singleton]; exact hk)
  obtain ⟨hxE,hxS⟩ := mem_sdiff.mp hx
  obtain ⟨hyE,hyS⟩ := mem_sdiff.mp hy
  have hxy' : x ≠ y := fun h => hxy (mem_singleton.mpr h)
  have hBS : f.B ⊆ f.S := (subset_union_right (s₁ := f.A)).trans subset_union_left
  apply forbid_third hm (mem_filter.mp hxE).2.2 (mem_filter.mp hyE).2.2 hB
    (insert_nonempty ..) (insert_nonempty ..)
  · rw [disjoint_insert_left,disjoint_insert_right]
    exact ⟨by simp [hxy',show x ∉ f.P d j from fun h => hxS (f.p_sub d j h)],
      fun h => hyS (f.p_sub c i h),f.p_disjoint hC (opposite_ne c) hij⟩
  · exact disjoint_insert_left.mpr ⟨fun h => hxS (hBS h),f.p_disjoint_B hd hC c i⟩
  · exact disjoint_insert_left.mpr ⟨fun h => hyS (hBS h),f.p_disjoint_B hd hC d j⟩

theorem own_forbidden {F : Family n} (hm : HasMatchingNumber F 2)
    (hB : f.B ∈ F) (hd : Disjoint f.A f.B) (hC : Disjoint f.C (f.A ∪ f.B))
    {c : Center} {i j l : Column} (hil : i ≠ l) (hjl : j ≠ l)
    (hk : 0 < f.k F (opposite c) l) : f.column j ∉ extenders F (f.P c i) := by
  intro he
  obtain ⟨w,hw⟩ := card_pos.mp hk
  obtain ⟨hwE,hwS⟩ := mem_sdiff.mp hw
  have he' := (mem_filter.mp he).2.2
  have hBS : f.B ⊆ f.S := (subset_union_right (s₁ := f.A)).trans subset_union_left
  have hjA := f.column_mem j
  have hjS : f.column j ∈ f.S := mem_union_left _ (mem_union_left _ hjA)
  have hu := f.center_mem (opposite c)
  have hne : f.column j ≠ f.center (opposite c) := fun h =>
    disjoint_left.mp hC hu (mem_union_left _ (h ▸ hjA))
  apply forbid_third hm he' (mem_filter.mp hwE).2.2 hB (insert_nonempty ..) (insert_nonempty ..)
  · rw [disjoint_insert_right,disjoint_insert_left]
    exact ⟨fun h => hwS ((insert_subset hjS (f.p_sub c i)) h),
      by simp [P,hne,hjl],f.p_disjoint hC (opposite_ne c) hil⟩
  · exact disjoint_insert_left.mpr ⟨disjoint_left.mp hd hjA,f.p_disjoint_B hd hC c i⟩
  · exact disjoint_insert_left.mpr ⟨fun h => hwS (hBS h),f.p_disjoint_B hd hC _ _⟩

theorem high_characterization {F : Family n} (h3 : ∀ e ∈ F, e.card=3)
    (hm : HasMatchingNumber F 2) (hr : IsResilient F 2) (hA : f.A ∈ F) (hB : f.B ∈ F)
    (hd : Disjoint f.A f.B) (hC : Disjoint f.C (f.A ∪ f.B))
    {c : Center} {i : Column} (hk : 3 ≤ f.k F c i) :
    f.k F c i = 3 ∧ Disjoint f.C (extenders F (f.P c i)) ∧
    ∃ j : Column, j ≠ i ∧ ∃ b ∈ f.B, ∀ d : Center, b ∉ extenders F (f.P d j) := by
  obtain ⟨h,he,y,hy,hyi,b,hb,hno⟩ := center_witness h3 hm hr hA hB hd hC
    (f.center_mem c) (f.column_mem i) hk
  obtain ⟨j,_,rfl⟩ := mem_map.mp hy
  refine ⟨h,he,j,fun h => hyi (congrArg _ h),b,hb,?_⟩
  intro d hbE
  have hperm : insert b (f.P d j) = insert (f.center d) {f.column j,b} := by
    ext; simp [P,or_comm,or_left_comm]
  exact hno _ (f.center_mem d) (hperm ▸ (mem_filter.mp hbE).2.2)
end SideFrame
end ResilientTriples
end

section
open Finset OMA.S_arxiv_2503_08406
namespace ResilientTriples.SideFrame
open scoped Classical
variable {n : ℕ} (f : SideFrame n)

theorem column_cases (i j : Column) : j=i ∨ j=nextColumn i ∨ j=prevColumn i := by
  fin_cases i <;> fin_cases j <;> decide

theorem own_inner {F : Family n} (hm : HasMatchingNumber F 2) (hB : f.B ∈ F)
    (hd : Disjoint f.A f.B) (hC : Disjoint f.C (f.A ∪ f.B)) (c : Center) (i : Column) :
    (extenders F (f.P c i) ∩ f.A).card ≤
      (if f.k F (opposite c) (nextColumn i) = 0 then 1 else 0) +
      (if f.k F (opposite c) (prevColumn i) = 0 then 1 else 0) := by
  let place (j l : Column) : Finset (Fin n) :=
    if f.k F (opposite c) j = 0 then {f.column l} else ∅
  have hsub : extenders F (f.P c i) ∩ f.A ⊆
      place (nextColumn i) (prevColumn i) ∪ place (prevColumn i) (nextColumn i) := by
    intro x hx
    obtain ⟨he,ha⟩ := mem_inter.mp hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp ha
    rcases column_cases i j with rfl|rfl|rfl
    · exact ((mem_filter.mp he).2.1 (mem_insert_of_mem (mem_singleton_self _))).elim
    · apply mem_union_right
      have h0 : f.k F (opposite c) (prevColumn i)=0 := by
        by_contra h
        exact f.own_forbidden hm hB hd hC (prev_ne i) (next_prev_ne i) (Nat.pos_of_ne_zero h) he
      simp [place,h0]
    · apply mem_union_left
      have h0 : f.k F (opposite c) (nextColumn i)=0 := by
        by_contra h
        exact f.own_forbidden hm hB hd hC (next_ne i) (next_prev_ne i).symm (Nat.pos_of_ne_zero h) he
      simp [place,h0]
  have hn (j l : Column) : (place j l).card = if f.k F (opposite c) j = 0 then 1 else 0 := by
    unfold place; split <;> simp
  exact (card_le_card hsub).trans ((card_union_le _ _).trans_eq (by rw [hn,hn]))

theorem center_inner {F : Family n} (c : Center) (i : Column) :
    (extenders F (f.P c i) ∩ f.C).card ≤ 1 := by
  have hsub : extenders F (f.P c i) ∩ f.C ⊆ {f.center (opposite c)} := by
    intro x hx
    obtain ⟨he,hC⟩ := mem_inter.mp hx
    obtain ⟨d,_,rfl⟩ := mem_map.mp hC
    have hne : d ≠ c := by rintro rfl; exact (mem_filter.mp he).2.1 (mem_insert_self ..)
    exact mem_singleton.mpr (congrArg _ (show d=opposite c by fin_cases c <;> fin_cases d <;> first | rfl | exact (hne rfl).elim))
  simpa using card_le_card hsub

theorem high_centers_empty {F : Family n} (h3 : ∀ e ∈ F, e.card=3)
    (hm : HasMatchingNumber F 2) (hr : IsResilient F 2) (hA : f.A ∈ F)
    (hB : f.B ∈ F) (hd : Disjoint f.A f.B) (hC : Disjoint f.C (f.A ∪ f.B))
    {d : Center} {i : Column} (hk : 3 ≤ f.k F d i) (c : Center) :
    (extenders F (f.P c i) ∩ f.C).card = 0 := by
  have he := (f.high_characterization h3 hm hr hA hB hd hC hk).2.1
  apply card_eq_zero.mpr
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨v,hv⟩
  obtain ⟨hvE,hvC⟩ := mem_inter.mp hv
  obtain ⟨l,_,rfl⟩ := mem_map.mp hvC
  by_cases hdc : d=c
  · subst d; exact disjoint_left.mp he (f.center_mem l) hvE
  have hlc : l ≠ c := by rintro rfl; exact (mem_filter.mp hvE).2.1 (mem_insert_self ..)
  have hdl : d=l := by fin_cases d <;> fin_cases l <;> fin_cases c <;> first | rfl | exact (hdc rfl).elim | exact (hlc rfl).elim
  subst l
  have hne : f.center c ≠ f.column i := fun h =>
    disjoint_left.mp hC (f.center_mem c) (mem_union_left _ (h ▸ f.column_mem i))
  apply disjoint_left.mp he (f.center_mem c)
  apply mem_filter.mpr
  refine ⟨mem_univ _,by simp [P,hne,Ne.symm hlc],?_⟩
  simpa only [P,Finset.insert_comm (f.center d) (f.center c)] using (mem_filter.mp hvE).2.2

theorem slot_bound {F : Family n} (h3 : ∀ e ∈ F, e.card=3)
    (hm : HasMatchingNumber F 2) (hr : IsResilient F 2) (hB : f.B ∈ F)
    (hd : Disjoint f.A f.B) (hC : Disjoint f.C (f.A ∪ f.B)) (c : Center) (i : Column)
    {a b : ℕ} (ha : (extenders F (f.P c i) ∩ f.B).card ≤ a)
    (hb : (extenders F (f.P c i) ∩ f.C).card ≤ b) :
    f.score F c i ≤ 2*f.k F c i + min (6-f.k F c i)
      (a+b+((if f.k F (opposite c) (nextColumn i)=0 then 1 else 0)+
            (if f.k F (opposite c) (prevColumn i)=0 then 1 else 0))) := by
  let E := extenders F (f.P c i)
  have hall := extender_bound h3 hm hr (f.pcard hC c i).le
  have hsplit : (E \ f.S).card + (E ∩ f.S).card = E.card := by
    rw [← card_union_of_disjoint (disjoint_sdiff_self_left.mono_right inter_subset_right),sdiff_union_inter]
  have hown := f.own_inner hm hB hd hC c i
  have hinside : (E ∩ f.S).card ≤ (E ∩ f.A).card + (E ∩ f.B).card + (E ∩ f.C).card := by
    rw [S,inter_union_distrib_left,inter_union_distrib_left]
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le ..) _)
  change 2*(E \ f.S).card + (E ∩ f.S).card ≤ 2*(E \ f.S).card + _
  apply Nat.add_le_add_left
  apply le_min
  · change (E ∩ f.S).card ≤ 6 - (E \ f.S).card
    change E.card ≤ 3*2 at hall
    omega
  · exact hinside.trans (by
      have h := Nat.add_le_add (Nat.add_le_add hown ha) hb
      simpa only [add_comm,add_assoc,add_left_comm] using h)
end ResilientTriples.SideFrame
end

section
open Finset OMA.S_arxiv_2503_08406
namespace ResilientTriples
open scoped Classical

theorem six_sum_mono {s t : Slots} (h : ∀ c i, s c i ≤ t c i) : sixSum s ≤ sixSum t := by
  unfold sixSum
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (h 0 0) (h 0 1)) (h 0 2)) (h 1 0)) (h 1 1)) (h 1 2)

namespace SideFrame
variable {n : ℕ} (f : SideFrame n) {F : Family n}

structure Valid (f : SideFrame n) (F : Family n) : Prop where
  first : f.A ∈ F
  second : f.B ∈ F
  separate : Disjoint f.A f.B
  fresh : Disjoint f.C (f.A ∪ f.B)

theorem k_le_three (h3 : ∀ e ∈ F, e.card=3)
    (hm : HasMatchingNumber F 2) (hr : IsResilient F 2) (v : f.Valid F) (c i) :
    f.k F c i ≤ 3 := by
  by_cases h : 3 ≤ f.k F c i
  · exact (f.high_characterization h3 hm hr v.first v.second v.separate v.fresh h).1.le
  · omega

theorem both_center_bound (h3 : ∀ e ∈ F, e.card=3)
    (hm : HasMatchingNumber F 2) (hr : IsResilient F 2) (v : f.Valid F) (c i) :
    (extenders F (f.P c i) ∩ f.C).card ≤
      if (f.k F 0 i = 3 || f.k F 1 i = 3) then 0 else 1 := by
  split
  next h =>
    simp at h
    rcases h with h|h <;> exact (f.high_centers_empty h3 hm hr v.first v.second
      v.separate v.fresh h.ge c).le
  next => exact f.center_inner c i

theorem regular_side_bound (h3 : ∀ e ∈ F, e.card=3)
    (hm : HasMatchingNumber F 2) (hr : IsResilient F 2) (v : f.Valid F) :
    sixSum (f.score F) ≤ 36 := by
  obtain ⟨loss,hdef,hgap⟩ : ∃ loss : Option Column, Deficit (f.k F) loss ∧
      ∀ c i, (extenders F (f.P c i) ∩ f.B).card ≤ if loss = some i then 2 else 3 := by
    by_cases low : ∀ c i, f.k F c i < 3
    · refine ⟨none,Or.inl low,fun c i => ?_⟩
      exact (card_le_card inter_subset_right).trans_eq (h3 _ v.second)
    push Not at low
    obtain ⟨d,i,hi⟩ := low
    obtain ⟨he,_,j,hj,b,hb,hm'⟩ := f.high_characterization h3 hm hr v.first v.second
      v.separate v.fresh hi
    refine ⟨some j,Or.inr ⟨d,i,j,he,rfl,hj.symm⟩,?_⟩
    intro c l; split
    next h =>
      obtain rfl : j=l := Option.some.inj h
      have hsub : extenders F (f.P c j) ∩ f.B ⊆ f.B.erase b := by
        intro z hz
        exact mem_erase.mpr ⟨fun h => hm' c (h ▸ (mem_inter.mp hz).1),(mem_inter.mp hz).2⟩
      exact (card_le_card hsub).trans_eq (by rw [card_erase_of_mem hb,h3 _ v.second])
    next => exact (card_le_card inter_subset_right).trans_eq (h3 _ v.second)
  have hb := slot_budgets (f.k F) (f.k_le_three h3 hm hr v)
    (f.outside_compatible hm v.second v.separate v.fresh)
  apply le_trans (six_sum_mono (t := slotCap (f.k F) loss none) ?_) (hb.1 loss hdef)
  intro c i
  simpa [slotCap] using f.slot_bound h3 hm hr v.second v.separate v.fresh c i
    (hgap c i) (f.both_center_bound h3 hm hr v c i)

/-- Two columns constrained by alternative inner triples suffice for the
sharpening in Section 6. The distinguished center has no crossing extensions
in these columns, and the two centers do not form a triple with either. -/
structure Shield (f : SideFrame n) (F : Family n) (free : Column) : Prop where
  small : ProtectedSlots (f.k F) free
  center : ∀ c i, i ≠ free → (extenders F (f.P c i) ∩ f.C).card = 0
  across : ∀ i, i ≠ free → (extenders F (f.P 0 i) ∩ f.B).card = 0

theorem protected_side_bound (h3 : ∀ e ∈ F, e.card=3)
    (hm : HasMatchingNumber F 2) (hr : IsResilient F 2) (v : f.Valid F)
    {free : Column} (sh : f.Shield F free) : sixSum (f.score F) ≤ 28 := by
  have hb := slot_budgets (f.k F) (f.k_le_three h3 hm hr v)
    (f.outside_compatible hm v.second v.separate v.fresh)
  apply le_trans (six_sum_mono (t := slotCap (f.k F) none (some free)) ?_) (hb.2 free sh.small)
  intro c i
  have hB : (extenders F (f.P c i) ∩ f.B).card ≤ 3 :=
    (card_le_card inter_subset_right).trans_eq (h3 _ v.second)
  by_cases hif : i=free
  · subst i
    simpa [slotCap] using f.slot_bound h3 hm hr v.second v.separate v.fresh c free hB
      (f.both_center_bound h3 hm hr v c free)
  have hce := (sh.center c i hif).le
  by_cases hc : c=0
  · subst c
    simpa [slotCap,Ne.symm hif] using f.slot_bound h3 hm hr v.second v.separate v.fresh 0 i
      (sh.across i hif).le hce
  · simpa [slotCap,Ne.symm hif,hc] using f.slot_bound h3 hm hr v.second v.separate v.fresh c i hB hce
end SideFrame
end ResilientTriples
end

section
open Finset OMA.S_arxiv_2503_08406
namespace ResilientTriples
open scoped Classical
open OMA.R_arxiv_2503_08406_R1_H2_R1_H2_R1.ResilientSurplus

def centerFamily {n : ℕ} (F : Family n) (C : Finset (Fin n)) := F.filter fun e => (C ∩ e).Nonempty

namespace SideFrame
variable {n : ℕ} (f : SideFrame n) {F : Family n}

theorem sum_score : (∑ c ∈ f.C, ∑ a ∈ f.A, slotScore F f.S c a) = sixSum (f.score F) := by
  simp only [C,A,sum_map]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change (f.score F 0 0 + (f.score F 0 1 + f.score F 0 2)) + (f.score F 1 0 + (f.score F 1 1 + f.score F 1 2)) = _
  unfold sixSum
  omega

theorem combine (h3 : ∀ e ∈ F, e.card = 3) (hm : HasMatchingNumber F 2)
    (hr : IsResilient F 2) (v : f.Valid F) {L : ℕ} (hL : sixSum (f.score F) ≤ L) :
    2*(centerFamily F f.C).card ≤ L + 36 := by
  let g : SideFrame n := ⟨f.center,(f.B.orderEmbOfFin (h3 _ v.second)).toEmbedding,f.A⟩
  have hgA : g.A = f.B := map_orderEmbOfFin_univ ..
  have hgB : g.B = f.A := rfl
  have hgC : g.C = f.C := rfl
  have hgS : g.S = f.S := by rw [S,hgA,hgB,hgC,union_comm f.B f.A]; rfl
  have vg : g.Valid F := ⟨hgA ▸ v.second,v.first,hgA ▸ v.separate.symm,by
    rw [hgC,hgA,hgB,union_comm]; exact v.fresh⟩
  have hb := g.regular_side_bound h3 hm hr vg
  rw [← f.sum_score] at hL
  rw [← g.sum_score,hgA,hgC,hgS] at hb
  obtain ⟨hN,hNc⟩ := pair_matching v.first v.second
    (card_pos.mp (by rw [h3 f.A v.first]; decide)) v.separate
  have hhit (e : Finset (Fin n)) (he : e ∈ F) : ¬ Disjoint (f.A ∪ f.B) e := by
    intro h
    have he0 := card_pos.mp (show 0 < e.card by rw [h3 _ he]; decide)
    apply hit_max_support hm hN hNc he he0
    simpa [support] using h.symm
  have h := slot_sum h3 v.fresh hhit
  change _ = 2*(centerFamily F f.C).card at h
  rw [← h]
  simp_rw [sum_union v.separate,sum_add_distrib]
  exact Nat.add_le_add hL hb
end SideFrame

/-- Frankl and Wang's two-center bound (Lemma 1.7). -/
theorem center_bound {n : ℕ} {F : Family n} (h3 : ∀ e ∈ F, e.card=3)
    (hm : HasMatchingNumber F 2) (hr : IsResilient F 2) (c : Center ↪ Fin n) :
    (centerFamily F (univ.map c)).card ≤ 36 := by
  let C := univ.map c
  have hC : C.card ≤ 2 := by simp [C]
  obtain ⟨M,hM,hMc,hd⟩ := avoiding_support hr hC
  obtain ⟨A,B,hAB,h⟩ := card_eq_two.mp hMc
  have hA : A ∈ M := by simp [h]
  have hB : B ∈ M := by simp [h]
  let f : SideFrame n := ⟨c,(A.orderEmbOfFin (h3 _ (hM.1 hA))).toEmbedding,B⟩
  have hf : f.A = A := map_orderEmbOfFin_univ ..
  have hdis : Disjoint C (A ∪ B) := by simpa [h,support] using hd
  have hv : f.Valid F := ⟨hf ▸ hM.1 hA,hM.1 hB,hf ▸ hM.2 _ hA _ hB hAB,hf ▸ hdis⟩
  have hh := f.combine h3 hm hr hv (f.regular_side_bound h3 hm hr hv)
  change 2*(centerFamily F (univ.map c)).card ≤ 36+36 at hh
  omega
end ResilientTriples
end

section
open Finset OMA.S_arxiv_2503_08406
namespace ResilientTriples.SideFrame
open scoped Classical
variable {n : ℕ} (f : SideFrame n) {F : Family n}

theorem shield_from_triples (hm : HasMatchingNumber F 2) (v : f.Valid F)
    {X : Finset (Fin n)} (hX : X.card=4) (hAX : f.A ⊆ X)
    (hXC : Disjoint X f.C) (hXB : Disjoint X f.B) {free : Column}
    (hAlt : ∀ i, i ≠ free → X.erase (f.column i) ∈ F)
    (hspare : ∀ b ∈ f.B, ∃ T ∈ F, Disjoint T X ∧ f.center 0 ∉ T ∧ b ∉ T) :
    f.Shield F free := by
  have alt0 (i : Column) : (X.erase (f.column i)).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem (hAX (f.column_mem i)),hX]; decide)
  have hxP (c : Center) (i : Column) : Disjoint (f.P c i) (X.erase (f.column i)) :=
    disjoint_insert_left.mpr ⟨fun h => disjoint_left.mp hXC (mem_erase.mp h).2 (f.center_mem c),
      disjoint_singleton_left.mpr (fun h => (mem_erase.mp h).1 rfl)⟩
  have force (c : Center) (i : Column) (hi : i ≠ free) {z : Fin n}
      (hz : z ∈ extenders F (f.P c i)) (hzb : z ∉ f.B) : z ∈ X.erase (f.column i) := by
    by_contra h
    apply forbid_third hm (mem_filter.mp hz).2.2 (hAlt i hi) v.second
      (insert_nonempty ..) (alt0 i)
    · exact disjoint_insert_left.mpr ⟨h,hxP c i⟩
    · exact disjoint_insert_left.mpr ⟨hzb,f.p_disjoint_B v.separate v.fresh c i⟩
    · exact hXB.mono_left (erase_subset ..)
  refine ⟨?_,?_,?_⟩
  · intro c i hi
    have hsub : f.out F c i ⊆ X \ f.A := by
      intro z hz
      obtain ⟨he,hs⟩ := mem_sdiff.mp hz
      have hzb : z ∉ f.B := fun h => hs (mem_union_left _ (mem_union_right _ h))
      exact mem_sdiff.mpr ⟨(mem_erase.mp (force c i hi he hzb)).2,
        fun h => hs (mem_union_left _ (mem_union_left _ h))⟩
    exact (card_le_card hsub).trans_eq (by rw [card_sdiff_of_subset hAX,hX]; simp [A])
  · intro c i hi
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨z,hz⟩
    obtain ⟨he,hzC⟩ := mem_inter.mp hz
    have hzb : z ∉ f.B := fun h => disjoint_left.mp v.fresh hzC (mem_union_right _ h)
    exact disjoint_left.mp hXC (mem_erase.mp (force c i hi he hzb)).2 hzC
  · intro i hi
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨z,hz⟩
    obtain ⟨he,hzB⟩ := mem_inter.mp hz
    obtain ⟨T,hT,hTX,hcT,hzT⟩ := hspare z hzB
    apply forbid_third hm (mem_filter.mp he).2.2 (hAlt i hi) hT
      (insert_nonempty ..) (alt0 i)
    · exact disjoint_insert_left.mpr ⟨fun h => disjoint_left.mp hXB (mem_erase.mp h).2 hzB,hxP 0 i⟩
    · exact disjoint_insert_left.mpr ⟨hzT,disjoint_insert_left.mpr ⟨hcT,
        disjoint_singleton_left.mpr (disjoint_left.mp hTX.symm (hAX (f.column_mem i)))⟩⟩
    · exact hTX.symm.mono_left (erase_subset ..)
end ResilientTriples.SideFrame
end

section
open Finset OMA.S_arxiv_2503_08406
namespace ResilientTriples
open scoped Classical

theorem alternative_triples {n : ℕ} {X : Finset (Fin n)} (hx : X.card=4)
    {F : Family n} (hi : 3 ≤ ((X.powersetCard 3).filter (· ∈ F)).card)
    (a : Column ↪ Fin n) (hm : ∀ i, a i ∈ X) :
    ∃ free : Column, ∀ i, i ≠ free → X.erase (a i) ∈ F := by
  let H := (X.powersetCard 3).filter (· ∈ F)
  let D := X.powersetCard 3 \ H
  have hcap : D.card ≤ 1 := by
    dsimp only [D]
    rw [card_sdiff_of_subset (filter_subset ..),card_powersetCard,hx]
    change 4 - ((X.powersetCard 3).filter (· ∈ F)).card ≤ 1
    omega
  have hmem (i : Column) (h : X.erase (a i) ∉ F) : X.erase (a i) ∈ D := by
    apply mem_sdiff.mpr
    exact ⟨mem_powersetCard.mpr ⟨erase_subset ..,by rw [card_erase_of_mem (hm i),hx]⟩,
      fun hg => h (mem_filter.mp hg).2⟩
  by_cases hall : ∀ i, X.erase (a i) ∈ F
  · exact ⟨0,fun i _ => hall i⟩
  push Not at hall
  obtain ⟨j,hj⟩ := hall
  refine ⟨j,?_⟩
  intro i hij
  by_contra hn
  have hne : X.erase (a i) ≠ X.erase (a j) := by
    intro he
    have hv := mem_erase.mpr ⟨a.injective.ne hij,hm i⟩
    exact (mem_erase.mp (show a i ∈ X.erase (a i) from he ▸ hv)).1 rfl
  have hle := card_le_card (insert_subset (hmem i hn) (singleton_subset_iff.mpr (hmem j hj)))
  rw [card_pair hne] at hle
  omega

namespace Wing
variable {n : ℕ} (w v : Wing n) {F : Family n}

def centerMap (hd : Disjoint w.whole v.whole) : Center ↪ Fin n :=
  ⟨![w.center,v.center],by
    have hn : w.center ≠ v.center := fun h => disjoint_left.mp hd (mem_insert_self ..)
      (h ▸ (show v.center ∈ v.whole from mem_insert_self ..))
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | exact (hn h).elim | exact (hn h.symm).elim⟩

theorem map_centers (hd : Disjoint w.whole v.whole) :
    univ.map (w.centerMap v hd) = w.centers v := by
  rw [show (univ : Finset Center) = {0,1} by decide,map_insert,map_singleton]
  rfl

theorem centers_swap : v.centers w = w.centers v := Finset.pair_comm ..

theorem dense_center_bound (h3 : ∀ e ∈ F, e.card=3) (hm : HasMatchingNumber F 2)
    (hr : IsResilient F 2) (hv : v.Present F) (hd : Disjoint w.whole v.whole)
    (hi : 3 ≤ (w.inner F).card) {B : Finset (Fin n)} (hb : B ∈ v.busy F (v.centers w))
    (hBX : Disjoint B w.area) : (centerFamily F (w.centers v)).card ≤ 32 := by
  obtain ⟨A,hAi⟩ := card_pos.mp (show 0 < (w.inner F).card by omega)
  obtain ⟨hAP,hAF⟩ := mem_filter.mp hAi
  obtain ⟨hAX,hA3⟩ := mem_powersetCard.mp hAP
  obtain ⟨hBF,hBC,_,_⟩ := mem_filter.mp hb
  rw [w.centers_swap v] at hBC
  let f : SideFrame n := ⟨w.centerMap v hd,(A.orderEmbOfFin hA3).toEmbedding,B⟩
  have hfA : f.A = A := map_orderEmbOfFin_univ ..
  have hfC : f.C = w.centers v := w.map_centers v hd
  have hfB : f.B = B := rfl
  have hCX := w.area_centers v hd
  have hval : f.Valid F := by
    refine ⟨hfA ▸ hAF,hBF,hfA ▸ hBX.symm.mono_left hAX,?_⟩
    rw [hfC,hfA,hfB,disjoint_union_right]
    exact ⟨hCX.symm.mono_right hAX,hBC.symm⟩
  have hAX' : f.A ⊆ w.area := hfA ▸ hAX
  obtain ⟨free,hAlt⟩ := alternative_triples w.area_card hi f.column (fun i => hAX' (f.column_mem i))
  have hspare (b : Fin n) (hb : b ∈ f.B) : ∃ T ∈ F, Disjoint T w.area ∧ f.center 0 ∉ T ∧ b ∉ T := by
    have hvc : b ≠ v.center := fun h => disjoint_left.mp hBC hb (mem_insert_of_mem (mem_singleton.mpr h))
    have useT (T : Finset (Fin n)) (htF : T ∈ F) (ht : T ⊆ v.whole) (hbt : b ∉ T) :
        ∃ T ∈ F, Disjoint T w.area ∧ f.center 0 ∉ T ∧ b ∉ T := by
      refine ⟨T,htF,(hd.mono w.area_whole ht).symm,?_,hbt⟩
      exact fun h => disjoint_left.mp hd (show w.center ∈ w.whole from mem_insert_self ..) (ht h)
    by_cases hL : b ∈ v.L
    · exact useT _ hv.2 v.right_whole (by rw [mem_insert]; exact not_or.mpr ⟨hvc,disjoint_left.mp v.apart hL⟩)
    · exact useT _ hv.1 v.left_whole (by simp [hvc,hL])
  have sh := f.shield_from_triples hm hval w.area_card hAX' (hfC ▸ hCX) hBX.symm hAlt hspare
  have hh := f.combine h3 hm hr hval (f.protected_side_bound h3 hm hr hval sh)
  rw [hfC] at hh
  omega
end Wing
end ResilientTriples
end

section
open Finset OMA.S_arxiv_2503_08406
namespace ResilientTriples
open scoped Classical
open OMA.R_arxiv_2503_08406_R1_H2_R1_H2_R1.ResilientSurplus

theorem wing_of_overlap {n : ℕ} {F : Family n} {A B : Finset (Fin n)} {x : Fin n}
    (hA : A ∈ F) (hB : B ∈ F) (hA3 : A.card=3) (hB3 : B.card=3) (hI : A ∩ B = {x}) :
    ∃ w : Wing n, w.center=x ∧ w.whole=A∪B ∧ w.Present F := by
  have hx := mem_inter.mp (show x ∈ A ∩ B by rw [hI]; exact mem_singleton_self _)
  let L := A.erase x
  let R := B.erase x
  have hl : L.card=2 := by rw [show L=A.erase x from rfl,card_erase_of_mem hx.1,hA3]
  have hr : R.card=2 := by rw [show R=B.erase x from rfl,card_erase_of_mem hx.2,hB3]
  let l := (L.orderEmbOfFin hl).toEmbedding
  let r := (R.orderEmbOfFin hr).toEmbedding
  have hL : univ.map l = L := map_orderEmbOfFin_univ ..
  have hR : univ.map r = R := map_orderEmbOfFin_univ ..
  let w : Wing n := ⟨x,l,r,by
    rw [hL,hR]; apply disjoint_left.mpr; intro z hz hw
    have h := mem_inter.mpr ⟨(mem_erase.mp hz).2,(mem_erase.mp hw).2⟩
    rw [hI,mem_singleton] at h
    exact (mem_erase.mp hz).1 h,by rw [hL,hR]; simp [L,R]⟩
  have hwL : w.L = L := hL
  have hwR : w.R = R := hR
  have hwa : insert w.center w.L=A := by rw [hwL]; exact insert_erase hx.1
  have hwb : insert w.center w.R=B := by rw [hwR]; exact insert_erase hx.2
  refine ⟨w,rfl,?_,hwa ▸ hA,hwb ▸ hB⟩
  rw [← hwa,← hwb,Wing.whole,Wing.area,insert_union,union_insert,insert_idem]

theorem oriented_wings {n : ℕ} {F : Family n} {A B U V : Finset (Fin n)} {x y : Fin n}
    (h3 : ∀ e ∈ F, e.card=3) (hA : A ∈ F) (hB : B ∈ F) (hU : U ∈ F) (hV : V ∈ F)
    (hab : Disjoint A B) (huv : Disjoint U V) (hxA : x ∈ A) (hyB : y ∈ B)
    (hxU : x ∈ U) (hyV : y ∈ V) (hI : (A ∪ B) ∩ (U ∪ V) = {x,y}) :
    ∃ w v : Wing n, w.Present F ∧ v.Present F ∧ Disjoint w.whole v.whole := by
  have only {z : Fin n} (hm : z ∈ A ∪ B) (hn : z ∈ U ∪ V) : z=x ∨ z=y := by
    have h := mem_inter.mpr ⟨hm,hn⟩; simpa only [hI,mem_insert,mem_singleton] using h
  have onlyA {z : Fin n} (hz : z ∈ A) (hn : z ∈ U ∪ V) : z=x := by
    apply (only (mem_union_left _ hz) hn).resolve_right
    rintro rfl; exact disjoint_left.mp hab hz hyB
  have onlyB {z : Fin n} (hz : z ∈ B) (hn : z ∈ U ∪ V) : z=y := by
    apply (only (mem_union_right _ hz) hn).resolve_left
    rintro rfl; exact disjoint_left.mp hab hxA hz
  have hAU : A ∩ U = {x} := by
    ext z; rw [mem_inter,mem_singleton]; constructor
    · rintro ⟨ha,hu⟩; exact onlyA ha (mem_union_left _ hu)
    · rintro rfl; exact ⟨hxA,hxU⟩
  have hBV : B ∩ V = {y} := by
    ext z; rw [mem_inter,mem_singleton]; constructor
    · rintro ⟨hb,hv⟩; exact onlyB hb (mem_union_right _ hv)
    · rintro rfl; exact ⟨hyB,hyV⟩
  have hAV : Disjoint A V := disjoint_left.mpr (fun z ha hv =>
    disjoint_left.mp huv hxU (onlyA ha (mem_union_right _ hv) ▸ hv))
  have hBU : Disjoint B U := disjoint_left.mpr (fun z hb hu =>
    disjoint_left.mp huv (onlyB hb (mem_union_left _ hu) ▸ hu) hyV)
  obtain ⟨w,_,hw,hwp⟩ := wing_of_overlap hA hU (h3 _ hA) (h3 _ hU) hAU
  obtain ⟨v,_,hv,hvp⟩ := wing_of_overlap hB hV (h3 _ hB) (h3 _ hV) hBV
  refine ⟨w,v,hwp,hvp,?_⟩
  rw [hw,hv,disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨hab,hAV⟩,hBU.symm,huv⟩

theorem wings_of_two_intersection {n : ℕ} {F M N : Family n}
    (h3 : ∀ e ∈ F, e.card=3) (hm : HasMatchingNumber F 2)
    (hM : IsMatching F M) (hN : IsMatching F N) (hMc : M.card=2) (hNc : N.card=2)
    (hI : (support M ∩ support N).card=2) :
    ∃ w v : Wing n, w.Present F ∧ v.Present F ∧ Disjoint w.whole v.whole := by
  obtain ⟨A,B,hne,hMe⟩ := card_eq_two.mp hMc
  obtain ⟨U,V,hne',hNe⟩ := card_eq_two.mp hNc
  have hAm : A ∈ M := by simp [hMe]
  have hBm : B ∈ M := by simp [hMe]
  have hUn : U ∈ N := by simp [hNe]
  have hVn : V ∈ N := by simp [hNe]
  have hA := hM.1 hAm
  have hB := hM.1 hBm
  have hU := hN.1 hUn
  have hV := hN.1 hVn
  have hab := hM.2 _ hAm _ hBm hne
  have huv := hN.2 _ hUn _ hVn hne'
  have hS : support M = A∪B := by simp [hMe,support]
  have hT : support N = U∪V := by simp [hNe,support]
  have hit {e : Finset (Fin n)} (he : e ∈ F) {T : Family n} (hT : IsMatching F T) (hc : T.card=2) : ∃ a ∈ e, a ∈ support T :=
    not_disjoint_iff.mp (hit_max_support hm hT hc he (card_pos.mp (by rw [h3 _ he]; decide)))
  obtain ⟨x,hxA,hxN⟩ := hit hA hN hNc
  obtain ⟨y,hyB,hyN⟩ := hit hB hN hNc
  have hxM := hS ▸ mem_union_left B hxA
  have hyM := hS ▸ mem_union_right A hyB
  have hxy : x ≠ y := fun h => disjoint_left.mp hab hxA (h ▸ hyB)
  have hIeq : (A ∪ B) ∩ (U ∪ V) = {x,y} := by
    rw [← hS,← hT]
    apply (eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨hxM,hxN⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyM,hyN⟩))) ?_).symm
    rw [hI,card_pair hxy]
  have hits {e : Finset (Fin n)} (he : e ∈ N) : x ∈ e ∨ y ∈ e := by
    obtain ⟨z,hze,hzM⟩ := hit (hN.1 he) hM hMc
    have hzN : z ∈ support N := mem_biUnion.mpr ⟨e,he,hze⟩
    have hz := mem_inter.mpr ⟨hS ▸ hzM,hT ▸ hzN⟩
    rw [hIeq,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> tauto
  rcases mem_union.mp (hT ▸ hxN) with hxu|hxv
  · exact oriented_wings h3 hA hB hU hV hab huv hxA hyB hxu
      ((hits hVn).resolve_left (disjoint_left.mp huv hxu)) hIeq
  · exact oriented_wings h3 hA hB hV hU hab huv.symm hxA hyB hxv
      ((hits hUn).resolve_left (disjoint_left.mp huv.symm hxv)) (by rwa [union_comm V U])
end ResilientTriples
end

section
open Finset
namespace ResilientTriples
open scoped Classical
variable {α : Type*} [DecidableEq α]

def GraphPetals (G : Finset (Finset α)) : Prop :=
  ∀ (y : α) (C : Finset (Finset α)), C ⊆ G →
    (↑C : Set (Finset α)).PairwiseDisjoint (fun e => e.erase y) → C.card ≤ 2

def starAt (G : Finset (Finset α)) (v : α) := G.filter (v ∈ ·)

def Covers (t : Finset α) (G : Finset (Finset α)) := ∀ e ∈ G, ¬ Disjoint t e

theorem graph_degree {G : Finset (Finset α)} (h2 : ∀ t ∈ G, t.card=2) (h : GraphPetals G)
    (v : α) : (starAt G v).card ≤ 2 := by
  apply h v _ (filter_subset _ _)
  intro a ha b hb hne
  obtain ⟨haG,hva⟩ := mem_filter.mp ha
  obtain ⟨hbG,hvb⟩ := mem_filter.mp hb
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (a.erase v).card=1 by rw [card_erase_of_mem hva,h2 _ haG])
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (b.erase v).card=1 by rw [card_erase_of_mem hvb,h2 _ hbG])
  change Disjoint (a.erase v) (b.erase v)
  rw [hx,hy]
  apply Finset.disjoint_singleton_left.mpr
  intro he
  have heq := mem_singleton.mp he
  apply hne
  rw [← insert_erase hva,← insert_erase hvb,hx,hy,heq]

theorem count_by_cover {G : Finset (Finset α)} (hdeg : ∀ v, (starAt G v).card ≤ 2)
    {D : Finset α} (h : Covers D G) : G.card ≤ 2*D.card := by
  have hs : G ⊆ D.biUnion (starAt G) := by
    intro t ht
    obtain ⟨v,hv,hvt⟩ := not_disjoint_iff.mp (h t ht)
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨ht,hvt⟩⟩
  have hle := (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum fun v _ => hdeg v))
  simpa [mul_comm] using hle

theorem graph_coarse_bound {G : Finset (Finset α)} (h2 : ∀ t ∈ G, t.card=2) (h : GraphPetals G) :
    G.card ≤ 8 := by
  by_cases hG : G.Nonempty
  · obtain ⟨a,ha⟩ := hG
    have ha0 : a.Nonempty := card_pos.mp (by rw [h2 _ ha]; decide)
    by_cases hd : Covers a G
    · have hc := count_by_cover (graph_degree h2 h) hd
      rw [h2 _ ha] at hc; omega
    have hb : ∃ b ∈ G, Disjoint a b := by simpa [Covers] using hd
    obtain ⟨b,hb,hab⟩ := hb
    have hD : Covers (a ∪ b) G := by
      intro c hc hd'
      obtain ⟨hac,hbc⟩ := disjoint_union_left.mp hd'
      have ne {u v : Finset α} (hu : u ∈ G) (huv : Disjoint u v) : u ≠ v := by
        rintro rfl
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < u.card by rw [h2 _ hu]; decide)
        exact disjoint_left.mp huv hx hx
      have hnab := ne ha hab
      have hnac := ne ha hac
      have hnbc := ne hb hbc
      obtain ⟨y,hy⟩ := ha0
      have hsub : ({a,b,c}:Finset (Finset α)) ⊆ G := by
        intro t ht
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl|rfl|rfl <;> assumption
      have hno := h y {a,b,c} hsub (by
        intro u hu v hv hne
        have hd : Disjoint u v := by
          simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
          rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
            first | assumption | exact hab.symm | exact hac.symm | exact hbc.symm | exact (hne rfl).elim
        exact hd.mono (erase_subset _ _) (erase_subset _ _))
      simp [hnab,hnac,hnbc] at hno
    have hc := count_by_cover (graph_degree h2 h) hD
    rw [card_union_of_disjoint hab,h2 _ ha,h2 _ hb] at hc
    exact hc
  · simp [not_nonempty_iff_eq_empty.mp hG]

theorem transversals_disjoint {G : Finset (Finset α)} (h2 : ∀ t ∈ G, t.card=2)
    (hdeg : ∀ v, (starAt G v).card ≤ 2) (hbig : 4 ≤ G.card)
    {s t : Finset α} (hs : s.card=2) (ht : t.card=2) (hsC : Covers s G) (htC : Covers t G)
    (hne : s ≠ t) : Disjoint s t := by
  by_contra hd
  obtain ⟨v,hvs,hvt⟩ := not_disjoint_iff.mp hd
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (s.erase v).card=1 by rw [card_erase_of_mem hvs,hs])
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (t.erase v).card=1 by rw [card_erase_of_mem hvt,ht])
  have hsa : s = {v,a} := by rw [← ha,insert_erase hvs]
  have htb : t = {v,b} := by rw [← hb,insert_erase hvt]
  have hab : a ≠ b := fun he => hne (by rw [hsa,htb,he])
  have hsub : G ⊆ insert {a,b} (starAt G v) := by
    intro e he
    by_cases hv : v ∈ e
    · exact mem_insert_of_mem (mem_filter.mpr ⟨he,hv⟩)
    have hget {u : α} (hu : Covers {v,u} G) : u ∈ e := by
      obtain ⟨x,hx,hxe⟩ := not_disjoint_iff.mp (hu e he)
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl; exact (hv hxe).elim; exact hxe
    have heq := eq_of_subset_of_card_le (show {a,b} ⊆ e by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact hget (hsa ▸ hsC)
      · exact hget (htb ▸ htC))
      (show e.card ≤ ({a,b}:Finset α).card by rw [h2 _ he,card_pair hab])
    exact mem_insert.mpr (Or.inl heq.symm)
  have hc := (card_le_card hsub).trans (card_insert_le _ _)
  have hd := hdeg v
  omega

theorem covers_sparse {G D : Finset (Finset α)} (h2 : ∀ t ∈ G, t.card=2)
    (hdeg : ∀ v, (starAt G v).card ≤ 2) (hbig : 4 ≤ G.card)
    (hD : ∀ t ∈ D, t.card=2 ∧ Covers t G) : D.card ≤ 2 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < G.card by omega)
  choose f hft hfa using fun t (ht : t ∈ D) => not_disjoint_iff.mp ((hD t ht).2 a ha)
  have hcard := card_le_card_of_injOn (s := D.attach) (t := a) (fun t => f t.val t.property)
    (fun t _ => hfa _ _) (by
      intro t _ u _ he; apply Subtype.ext; by_contra! hne
      have ht := hD _ t.property
      have hu := hD _ u.property
      exact disjoint_left.mp (transversals_disjoint h2 hdeg hbig ht.1 hu.1 ht.2 hu.2 hne)
        (hft _ _) ((show f t.val t.property=f u.val u.property from he) ▸ hft u.val u.property))
  simpa [h2 _ ha] using hcard

end ResilientTriples
end

section
open Finset
namespace ResilientTriples
open scoped Classical
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

theorem small_link_trade {G : Finset (Finset α)} {V : Finset α}
    (h2 : ∀ t ∈ G, t.card = 2) (hdeg : ∀ v, (starAt G v).card ≤ 2)
    (hG : G.card ≤ 3) (hV : V.card ≤ 3) (hsub : ∀ t ∈ G, V ⊆ t) :
    G.card + V.card ≤ 3 := by
  by_cases hV0 : V.Nonempty
  · obtain ⟨v,hv⟩ := hV0
    have hGstar : G ⊆ starAt G v := fun t ht => mem_filter.mpr ⟨ht,hsub t ht hv⟩
    have hG2 := (card_le_card hGstar).trans (hdeg v)
    by_cases hG0 : G.Nonempty
    · obtain ⟨t,ht⟩ := hG0
      have hV2 := (card_le_card (hsub t ht)).trans_eq (h2 t ht)
      by_cases hV1 : V.card ≤ 1
      · omega
      have hG1 : G ⊆ {V} := by
        intro e he
        apply mem_singleton.mpr
        exact (eq_of_subset_of_card_le (hsub e he) (by rw [h2 e he]; omega)).symm
      have h := card_le_card hG1
      rw [card_singleton] at h
      omega
    · simp [not_nonempty_iff_eq_empty.mp hG0,hV]
  · simp [not_nonempty_iff_eq_empty.mp hV0,hG]

theorem large_link_empty {G : Finset (Finset α)} {V : Finset α}
    (hdeg : ∀ v, (starAt G v).card ≤ 2) (hG : 4 ≤ G.card)
    (hsub : ∀ t ∈ G, V ⊆ t) : V = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨v,hv⟩
  have hle := (card_le_card (show G ⊆ starAt G v from
    fun t ht => mem_filter.mpr ⟨ht,hsub t ht hv⟩)).trans (hdeg v)
  omega

/-- In six mutually cross-intersecting outside links, one large link leaves at
most five edges in the other five links, and at most four of its own if any survive. -/
theorem large_link_total {I : Finset ι} {G : ι → Finset (Finset α)} {x : ι}
    (hI : I.card = 6) (hx : x ∈ I) (h2 : ∀ i ∈ I, ∀ t ∈ G i, t.card = 2)
    (hp : GraphPetals (G x)) (hbig : 4 ≤ (G x).card)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ s ∈ G i, Covers s (G j)) :
    ∑ i ∈ I, (G i).card ≤ 9 := by
  let J := I.erase x
  have hj {i : ι} (hi : i ∈ J) := mem_erase.mp hi
  have hJ : J.card = 5 := by simp [J,card_erase_of_mem hx,hI]
  have hdeg := graph_degree (h2 x hx) hp
  have cover {i : ι} (hi : i ∈ J) {s : Finset α} (hs : s ∈ G i) :=
    hcross i (hj hi).2 x hx (hj hi).1 s hs
  have hsmall (i : ι) (hi : i ∈ J) : (G i).card ≤ 2 := covers_sparse
    (h2 x hx) hdeg hbig (fun t ht => ⟨h2 i (hj hi).2 t ht,cover hi ht⟩)
  have hsum : (∑ i ∈ J, (G i).card) ≤ 5 := by
    by_cases hmax : ∀ i ∈ J, (G i).card ≤ 1
    · simpa [hJ] using sum_le_sum hmax
    push Not at hmax
    obtain ⟨i,hi,hi'⟩ := hmax
    have hpair := card_eq_two.mp (show (G i).card = 2 by have := hsmall i hi; omega)
    obtain ⟨a,b,hab,hab'⟩ := hpair
    have ha : a ∈ G i := by simp [hab']
    have hb : b ∈ G i := by simp [hab']
    have eq_of_cross {j : ι} (hj' : j ∈ J) (hij : i ≠ j) {s t : Finset α}
        (hs : s ∈ G j) (ht : t ∈ G i) : s = t := by
      by_contra hne
      exact (hcross j (hj hj').2 i (hj hi).2 hij.symm s hs t ht)
        (transversals_disjoint (h2 x hx) hdeg hbig (h2 _ (hj hj').2 _ hs)
          (h2 _ (hj hi).2 _ ht) (cover hj' hs) (cover hi ht) hne)
    have hzero (j : ι) (hj' : j ∈ J) (hji : j ≠ i) : (G j).card = 0 := by
      apply card_eq_zero.mpr
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨s,hs⟩
      exact hab ((eq_of_cross hj' hji.symm hs ha).symm.trans (eq_of_cross hj' hji.symm hs hb))
    rw [sum_eq_single i (fun j hj' h => hzero j hj' h) (fun h => (h hi).elim)]
    exact (hsmall i hi).trans (by decide)
  rw [← add_sum_erase I (fun i => (G i).card) hx]
  change (G x).card + (∑ i ∈ J, (G i).card) ≤ 9
  by_cases hne : ∃ j ∈ J, (G j).Nonempty
  · obtain ⟨j,hj',s,hs⟩ := hne
    have hc := count_by_cover hdeg (cover hj' hs)
    rw [h2 _ (hj hj').2 _ hs] at hc
    omega
  · have hz : ∀ j ∈ J, (G j).card = 0 := by
      intro j hj'
      exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp fun hn => hne ⟨j,hj',hn⟩)
    rw [sum_eq_zero hz,add_zero]
    exact (graph_coarse_bound (h2 x hx) hp).trans (by decide)
end ResilientTriples
end

section
open Finset OMA.S_arxiv_2503_08406
namespace ResilientTriples
open scoped Classical

abbrev Six := Fin 6
abbrev Block := Finset Six
def firstThree : Block := {0,1,2}
def lastThree : Block := {3,4,5}

set_option maxHeartbeats 800000 in
theorem label_matching {n : ℕ} {F M : Family n} (h3 : ∀ e ∈ F, e.card = 3)
    (hM : IsMatching F M) (hcard : M.card = 2) :
    ∃ σ : Six ↪ Fin n, univ.map σ = support M ∧ firstThree.map σ ∈ F ∧ lastThree.map σ ∈ F := by
  obtain ⟨A,B,hAB,rfl⟩ := card_eq_two.mp hcard
  have hA := hM.1 (mem_insert_self A {B})
  have hB := hM.1 (mem_insert_of_mem (mem_singleton_self B))
  have hd := hM.2 _ (mem_insert_self A {B}) _ (mem_insert_of_mem (mem_singleton_self B)) hAB
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp (h3 A hA)
  obtain ⟨d,e,f,hde,hdf,hef,rfl⟩ := card_eq_three.mp (h3 B hB)
  simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,
    not_or] at hd
  let g : Six → Fin n := ![a,b,c,d,e,f]
  let σ : Six ↪ Fin n := ⟨g, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g,eq_comm]⟩
  have e0 : σ 0 = a := rfl
  have e1 : σ 1 = b := rfl
  have e2 : σ 2 = c := rfl
  have e3 : σ 3 = d := rfl
  have e4 : σ 4 = e := rfl
  have e5 : σ 5 = f := rfl
  refine ⟨σ,?_,?_,?_⟩
  · have hu : (univ : Block) = {0,1,2,3,4,5} := by decide
    rw [hu]
    ext v
    simp only [map_insert,map_singleton,support,biUnion_insert,singleton_biUnion,id_eq,
      mem_union,mem_insert,mem_singleton]
    change (_ = a ∨ _ = b ∨ _ = c ∨ _ = d ∨ _ = e ∨ _ = f) ↔ _
    tauto
  · simpa only [firstThree,map_insert,map_singleton,e0,e1,e2] using hA
  · simpa only [lastThree,map_insert,map_singleton,e3,e4,e5] using hB

def bin {n : ℕ} (F : Family n) (σ : Six ↪ Fin n) (P : Block) : ℕ :=
  (traced F (univ.map σ) (P.map σ)).card

abbrev level (k : ℕ) := (univ : Block).powersetCard k

theorem profile_upper {n : ℕ} {F : Family n} (σ : Six ↪ Fin n)
    (h3 : ∀ e ∈ F, e.card=3) (hhit : ∀ e ∈ F, ¬ Disjoint e (univ.map σ)) :
    F.card ≤ (∑ i : Six, bin F σ {i}) + (∑ P ∈ level 2, bin F σ P) +
      ∑ U ∈ level 3, bin F σ U := by
  let R := univ.map σ
  have hcov : F ⊆ ((univ : Block).biUnion fun i => traced F R (({i} : Block).map σ)) ∪
      ((level 2).biUnion fun P => traced F R (P.map σ)) ∪
      ((level 3).biUnion fun U => traced F R (U.map σ)) := by
    intro e he
    let Q : Block := univ.filter fun i => σ i ∈ e
    have hQ : Q.map σ = e ∩ R := by
      ext x; simp [Q,R,mem_map]; grind
    have h0 := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (hhit e he))
    have hle := card_le_card (inter_subset_left (s₁ := e) (s₂ := R))
    rw [← hQ,card_map] at hle h0
    have h3' := h3 e he
    have htrace : e ∈ traced F R (Q.map σ) := mem_filter.mpr ⟨he,hQ.symm⟩
    rcases (show Q.card=1 ∨ Q.card=2 ∨ Q.card=3 by omega) with h|h|h
    · obtain ⟨i,hi⟩ := card_eq_one.mp h
      exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,hi ▸ htrace⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨Q,mem_powersetCard.mpr ⟨subset_univ _,h⟩,htrace⟩))
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨Q,mem_powersetCard.mpr ⟨subset_univ _,h⟩,htrace⟩)
  exact (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le)) card_biUnion_le))

theorem bin_triple {n : ℕ} {F : Family n} {σ : Six ↪ Fin n} (h3 : ∀ e ∈ F, e.card=3)
    {U : Block} (hu : U.card = 3) :
    bin F σ U = if U.map σ ∈ F then 1 else 0 := by
  have heq : traced F (univ.map σ) (U.map σ) = ({U.map σ} : Family n).filter (· ∈ F) := by
    ext e
    simp only [traced,mem_filter,mem_singleton]
    constructor
    · rintro ⟨he,he'⟩
      refine ⟨eq_of_subset_of_card_le ?_ ?_ |>.symm,he⟩
      · rw [← he']; exact inter_subset_left
      · rw [h3 e he,card_map,hu]
    · rintro ⟨rfl,he⟩
      exact ⟨he,inter_eq_left.mpr (map_subset_map.mpr (subset_univ _))⟩
  unfold bin
  rw [heq,filter_singleton]
  split <;> simp_all only [card_singleton,card_empty]

theorem bin_pair {n : ℕ} {F : Family n} {σ : Six ↪ Fin n} (h3 : ∀ e ∈ F, e.card=3)
    {P : Block} (hp : P.card = 2) :
    bin F σ P = (extenders F (P.map σ) \ univ.map σ).card := by
  rw [bin,← card_link,link_pair h3 (map_subset_map.mpr (subset_univ P)) (by simp [hp])]
  apply card_image_of_injective
  exact Finset.singleton_injective

end ResilientTriples
end

section
open Finset
namespace ResilientTriples
open scoped Classical

def PairBudget (w : Block → ℕ) : Prop :=
  ∀ P Q S : Block, P.card = 2 → Q.card = 2 → S.card = 2 →
    Disjoint P Q → Disjoint P S → Disjoint Q S → w P + w Q + w S ≤ 6

private theorem pair_sum_expanded (w : Block → ℕ) :
    (∑ P ∈ level 2, w P) = w {0,1} + w {0,2} + w {0,3} + w {0,4} + w {0,5} + w {1,2} + w {1,3} + w {1,4} + w {1,5} + w {2,3} + w {2,4} + w {2,5} + w {3,4} + w {3,5} + w {4,5} := by
  have he : level 2 = {{0,1},{0,2},{0,3},{0,4},{0,5},{1,2},{1,3},{1,4},{1,5},{2,3},{2,4},{2,5},{3,4},{3,5},{4,5}} := by decide
  rw [he]
  repeat' rw [sum_insert (by decide)]
  simp only [sum_singleton]
  omega

theorem pair_budget_total {w : Block → ℕ} (hmatch : PairBudget w) :
    (∑ P ∈ level 2, w P) ≤ 30 := by
  have h0 := hmatch {0,5} {1,4} {2,3} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := hmatch {1,5} {0,2} {3,4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := hmatch {2,5} {1,3} {0,4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := hmatch {3,5} {2,4} {0,1} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 := hmatch {4,5} {0,3} {1,2} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [pair_sum_expanded]
  omega

theorem small_budget_total {w : Block → ℕ} (hmatch : PairBudget w)
    (htrade : ∀ i P U, P.card = 2 → i ∉ P → i ∉ U → Disjoint P U →
      U = firstThree ∨ U = lastThree → w {i} + w P ≤ 3) :
    (∑ i : Six, w {i}) + (∑ P ∈ level 2, w P) ≤ 36 := by
  have h0 := hmatch {0,3} {1,4} {2,5} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := hmatch {0,4} {1,5} {2,3} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := hmatch {0,5} {1,3} {2,4} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e0 := htrade 0 {1,2} lastThree (by decide) (by decide) (by decide) (by decide) (by decide)
  have e1 := htrade 1 {0,2} lastThree (by decide) (by decide) (by decide) (by decide) (by decide)
  have e2 := htrade 2 {0,1} lastThree (by decide) (by decide) (by decide) (by decide) (by decide)
  have e3 := htrade 3 {4,5} firstThree (by decide) (by decide) (by decide) (by decide) (by decide)
  have e4 := htrade 4 {3,5} firstThree (by decide) (by decide) (by decide) (by decide) (by decide)
  have e5 := htrade 5 {3,4} firstThree (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [pair_sum_expanded]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one,add_zero]
  change w {0} + (w {1} + (w {2} + (w {3} + (w {4} + (w {5}))))) + _ ≤ _
  omega

end ResilientTriples
end

section
open Finset
namespace ResilientTriples
open scoped Classical

set_option maxHeartbeats 600000 in
theorem large_budget_total {w : Block → ℕ} (x : Six)
    (hs : (∑ i : Six, w {i}) ≤ 9) (hp : ∀ P ∈ level 2, w P ≤ 3)
    (ht : ∀ U ∈ level 3, w U ≤ 1) (hpair : (∑ P ∈ level 2, w P) ≤ 30)
    (hcomp : ∀ U ∈ (univ.erase x).powersetCard 3,
      w (univ.erase x \ U) + 3*w U ≤ 3) :
    (∑ i : Six, w {i}) + (∑ P ∈ level 2, w P) + (∑ U ∈ level 3, w U) ≤ 54 := by
  let J := (univ : Block).erase x
  let A := J.powersetCard 2
  let B := J.powersetCard 3
  have hJ : J.card = 5 := by simp [J,card_erase_of_mem]
  have hA : A.card = 10 := by rw [show A=J.powersetCard 2 from rfl,card_powersetCard,hJ]; decide
  have hB : B.card = 10 := by rw [show B=J.powersetCard 3 from rfl,card_powersetCard,hJ]; decide
  have ha : A ⊆ level 2 := fun P h => mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h).2⟩
  have hb : B ⊆ level 3 := fun U h => mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h).2⟩
  have hpa : (level 2 \ A).card = 5 := by rw [card_sdiff_of_subset ha,hA,level,card_powersetCard,card_univ,Fintype.card_fin]; decide
  have htb : (level 3 \ B).card = 10 := by rw [card_sdiff_of_subset hb,hB,level,card_powersetCard,card_univ,Fintype.card_fin]; decide
  have hrestP : (∑ P ∈ level 2 \ A, w P) ≤ 15 := by
    calc _ ≤ ∑ _P ∈ level 2 \ A, 3 := sum_le_sum fun P h => hp P (mem_sdiff.mp h).1
         _ = _ := by simp [hpa]
  have hrestT : (∑ U ∈ level 3 \ B, w U) ≤ 10 := by
    calc _ ≤ ∑ _U ∈ level 3 \ B, 1 := sum_le_sum fun U h => ht U (mem_sdiff.mp h).1
         _ = _ := by simp [htb]
  have invol {T : Block} (hT : T ⊆ J) : J \ (J \ T) = T := by
    ext u; simp only [mem_sdiff]; constructor
    · rintro ⟨hu,h⟩; by_contra hn; exact h ⟨hu,hn⟩
    · intro h; exact ⟨hT h,fun hh => hh.2 h⟩
  have swap : (∑ U ∈ B, w (J \ U)) = ∑ P ∈ A, w P := by
    apply sum_bij' (fun U _ => J \ U) (fun P _ => J \ P)
    · intro U h
      obtain ⟨hu,hc⟩ := mem_powersetCard.mp h
      exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hu,hJ,hc]⟩
    · intro P h
      obtain ⟨hp',hc⟩ := mem_powersetCard.mp h
      exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hp',hJ,hc]⟩
    · exact fun U h => invol (mem_powersetCard.mp h).1
    · exact fun P h => invol (mem_powersetCard.mp h).1
    · exact fun _ _ => rfl
  have hc : (∑ U ∈ B, (w (J \ U) + 3*w U)) ≤ ∑ _U ∈ B, 3 := sum_le_sum hcomp
  rw [sum_add_distrib,swap,← mul_sum] at hc
  simp only [sum_const,hB,smul_eq_mul] at hc
  rw [← sum_sdiff (f := fun P => w P) ha] at hpair ⊢
  rw [← sum_sdiff (f := fun U => w U) hb]
  have ar {s p a t b : ℕ} (h₁ : s ≤ 9) (h₂ : p+a ≤ 30) (h₃ : p ≤ 15)
      (h₄ : t ≤ 10) (h₅ : a+3*b ≤ 30) : s+(p+a)+(t+b) ≤ 54 := by omega
  exact ar hs hpair hrestP hrestT hc
end ResilientTriples
end

section
open Finset OMA.S_arxiv_2503_08406
namespace ResilientTriples
open scoped Classical
open OMA.R_arxiv_2503_08406_R1_H2_R1_H2_R1.ResilientSurplus

/-- The three-intersection case of Frankl and Wang's Theorem 1.6. -/
theorem three_intersecting_bound {n : ℕ} {F M : Family n}
    (h3 : ∀ e ∈ F, e.card=3) (hm : HasMatchingNumber F 2) (hres : IsResilient F 2)
    (hM : IsMatching F M) (hs : M.card=2)
    (hint : ∀ N : Family n, IsMatching F N → N.card=2 → 3 ≤ (support N ∩ support M).card) :
    F.card ≤ 56 := by
  obtain ⟨σ,hR,hA,hB⟩ := label_matching h3 hM hs
  let R := (univ : Block).map σ
  let G (i : Six) := link F R {σ i}
  let V (P : Block) := extenders F (P.map σ) \ R
  let w := bin F σ
  have hR' : R = support M := hR
  have hsG (i : Six) : w {i} = (G i).card := by
    simp only [w,bin,map_singleton,G,R,card_link]
  have hpV (P : Block) (hc : P.card=2) : w P = (V P).card := bin_pair h3 hc
  have h2 (i : Six) (t : Finset (Fin n)) (ht : t ∈ G i) : t.card = 2 := by
    have h := link_size h3 ht; simpa using h
  have hpet (i : Six) : GraphPetals (G i) := by
    intro y C hC hdis
    apply graph_petals h3 hm hres hM hs hint (σ i) y _ hdis
    simpa only [G,← hR'] using hC
  have hpd (P : Block) (hc : P.card=2) : (V P).card ≤ 3 := by
    dsimp only [V]; rw [hR']
    exact outside_extender_bound h3 hm hres (by simp [hc]) hint
  have hmatch : PairBudget w := by
    intro P Q S hp hq ht hpq hps hqs
    rw [hpV _ hp,hpV _ hq,hpV _ ht]
    exact three_links_le_six (pairs_no_representatives hm
      (map_subset_map.mpr (subset_univ _)) (map_subset_map.mpr (subset_univ _))
      (map_subset_map.mpr (subset_univ _)) ((disjoint_map σ).mpr hpq)
      ((disjoint_map σ).mpr hps) ((disjoint_map σ).mpr hqs)) (hpd _ hp) (hpd _ hq) (hpd _ ht)
  have htradeSub (i : Six) (P U : Block) (hip : i ∉ P) (hiu : i ∉ U)
      (hpu : Disjoint P U) (hUF : U.map σ ∈ F) (t : Finset (Fin n)) (ht : t ∈ G i) :
      V P ⊆ t := fun _ hv => complementary_vertices hm hUF (map_subset_map.mpr (subset_univ _))
        (map_subset_map.mpr (subset_univ _)) (fun h => hiu ((mem_map' σ).mp h))
        (fun h => hip ((mem_map' σ).mp h)) ((disjoint_map σ).mpr hpu) hv ht
  have hu (U : Block) (hU : U ∈ level 3) : w U ≤ 1 := by
    rw [show w U = _ from bin_triple h3 (mem_powersetCard.mp hU).2]; split <;> decide
  have hcov := profile_upper σ h3 (fun e he => hR ▸ hit_max_support hm hM hs he
    (card_pos.mp (by rw [h3 e he]; decide)))
  by_cases hsmall : ∀ i, (G i).card ≤ 3
  · have hbud := small_budget_total hmatch (by
      intro i P U hP hip hiu hpu hu'
      have hUF : U.map σ ∈ F := by rcases hu' with rfl|rfl <;> assumption
      rw [hsG,hpV P hP]
      exact small_link_trade (h2 i) (graph_degree (h2 i) (hpet i)) (hsmall i)
        (hpd P hP) (htradeSub i P U hip hiu hpu hUF))
    have htr : (∑ U ∈ level 3, w U) ≤ 20 := by
      calc _ ≤ ∑ _U ∈ level 3, 1 := sum_le_sum hu
           _ = _ := by decide
    change F.card ≤ (∑ i : Six, w {i}) + (∑ P ∈ level 2, w P) + ∑ U ∈ level 3, w U at hcov
    omega
  · push Not at hsmall
    obtain ⟨x,hx⟩ := hsmall
    have hsing : (∑ i : Six, w {i}) ≤ 9 := by
      simp_rw [hsG]
      apply large_link_total (x := x) (by decide) (mem_univ _) (fun i _ => h2 i)
        (hpet x) hx
      intro i _ j _ hij t ht u hU
      have hne := σ.injective.ne hij
      apply link_cross hint hne <;> simpa only [G,← hR'] using ‹_›
    have h54 := large_budget_total (w := w) x hsing
      (fun P h => (hpV P (mem_powersetCard.mp h).2).le.trans (hpd _ (mem_powersetCard.mp h).2))
      hu (pair_budget_total hmatch) (by
        intro U hU
        let P := (univ.erase x : Block) \ U
        obtain ⟨huJ,hUc⟩ := mem_powersetCard.mp hU
        have hPc : P.card=2 := by
          dsimp only [P]; rw [card_sdiff_of_subset huJ,hUc]
          simp [card_erase_of_mem]
        have hP := hpV P hPc
        change w P + 3*w U ≤ 3
        rw [hP,show w U = _ from bin_triple h3 hUc]
        split
        next huF =>
          have he := large_link_empty (graph_degree (h2 x) (hpet x)) hx (htradeSub x P U
            (fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl)
            (fun h => (mem_erase.mp (huJ h)).1 rfl) disjoint_sdiff_self_left huF)
          simp [he]
        next =>
          simpa using hpd P hPc)
    exact hcov.trans (h54.trans (by decide))
end ResilientTriples
end

section
open Finset OMA.S_arxiv_2503_08406
namespace ResilientTriples
open scoped Classical

namespace Wing
variable {n : ℕ} (w : Wing n) {F : Family n}
theorem missed_arm (hw : w.Present F) {e C : Finset (Fin n)} (he : e ∈ F)
    (hC : Disjoint e C) (hc : w.center ∈ C) (hn : e ∉ w.busy F C) :
    ∃ T ∈ F, T ⊆ w.whole ∧ Disjoint T e := by
  have hne : w.center ∉ e := fun h => disjoint_left.mp hC h hc
  by_cases hL : (w.L ∩ e).Nonempty
  · have hR : ¬ (w.R ∩ e).Nonempty := fun h => hn (mem_filter.mpr ⟨he,hC,hL,h⟩)
    exact ⟨_,hw.2,w.right_whole,disjoint_insert_left.mpr ⟨hne,disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp hR)⟩⟩
  · exact ⟨_,hw.1,w.left_whole,disjoint_insert_left.mpr ⟨hne,disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp hL)⟩⟩

theorem two_wings_bound (v : Wing n) (h3 : ∀ e ∈ F, e.card=3)
    (hm : HasMatchingNumber F 2) (hr : IsResilient F 2) (hw : w.Present F) (hv : v.Present F)
    (hd : Disjoint w.whole v.whole) : F.card ≤ 56 := by
  let C := w.centers v
  let W := w.busy F C
  let V := v.busy F (v.centers w)
  let T := centerFamily F C
  have hsub : F ⊆ T ∪ W ∪ V := by
    intro e he
    by_cases h : (C ∩ e).Nonempty
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he,h⟩))
    have hDC : Disjoint e C := (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)).symm
    by_cases heW : e ∈ W
    · exact mem_union_left _ (mem_union_right _ heW)
    by_cases heV : e ∈ V
    · exact mem_union_right _ heV
    obtain ⟨a,ha,haW,haD⟩ := w.missed_arm hw he hDC (mem_insert_self ..) heW
    have hDC' : Disjoint e (v.centers w) := w.centers_swap v ▸ hDC
    obtain ⟨b,hb,hbV,hbD⟩ := v.missed_arm hv he hDC' (mem_insert_self ..) heV
    exact (forbid_third hm ha hb he (card_pos.mp (by rw [h3 _ ha]; decide))
      (card_pos.mp (by rw [h3 _ hb]; decide)) (hd.mono haW hbV) haD hbD).elim
  have htot : F.card ≤ T.card + W.card + V.card :=
    (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have hc : T.card ≤ 36 := by
    change (centerFamily F (w.centers v)).card ≤ 36
    rw [← w.map_centers v hd]
    exact center_bound h3 hm hr (w.centerMap v hd)
  obtain ⟨hWle,hWbig⟩ := w.busy_bounds v h3 hm hr hw hv hd
  obtain ⟨hVle,hVbig⟩ := v.busy_bounds w h3 hm hr hv hw hd.symm
  change W.card ≤ 12 at hWle
  change V.card ≤ 12 at hVle
  by_cases small : W.card + V.card ≤ 20
  · omega
  have hstrong : T.card ≤ 32 := by
    by_cases hw11 : 11 ≤ W.card
    · obtain ⟨B,hB,hBX⟩ := v.exists_bridge w h3 hm hw hd.symm (show 9 ≤ V.card by omega)
      exact w.dense_center_bound v h3 hm hr hv hd (hWbig hw11) hB hBX
    · obtain ⟨B,hB,hBX⟩ := w.exists_bridge v h3 hm hv hd (show 9 ≤ W.card by omega)
      have h := v.dense_center_bound w h3 hm hr hw hd.symm (hVbig (show 11 ≤ V.card by omega)) hB hBX
      simpa only [T,C,w.centers_swap v] using h
  omega
end Wing

/-- The matching-number-two theorem of Frankl and Wang. -/
theorem frankl_wang_two {n : ℕ} {F : Family n} (h3 : ∀ e ∈ F, e.card = 3)
    (hm : HasMatchingNumber F 2) (hr : IsResilient F 2) : F.card ≤ 56 := by
  obtain ⟨M,hM,hs⟩ := hm.1
  by_cases hi : ∀ N : Family n, IsMatching F N → N.card=2 → 3 ≤ (support N ∩ support M).card
  · exact three_intersecting_bound h3 hm hr hM hs hi
  push Not at hi
  obtain ⟨N,hN,hn,ht⟩ := hi
  have hl := intersection_lower h3 hm hN hM hn hs
  obtain ⟨w,v,hw,hv,hd⟩ := wings_of_two_intersection h3 hm hN hM hn hs (by omega)
  exact w.two_wings_bound v h3 hm hr hw hv hd

end ResilientTriples
end

theorem OMA.solution : OMA.R_arxiv_2503_08406_R1_H2_R1_H2_R1.H1 := by
  intro F h3 hm hr h57
  have h := ResilientTriples.frankl_wang_two h3 hm hr
  omega
