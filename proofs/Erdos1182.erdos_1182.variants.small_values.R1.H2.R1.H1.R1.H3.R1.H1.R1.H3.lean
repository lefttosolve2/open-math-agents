import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1

/-!
Proof of step Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H1.R1.H3:
hypothesis H3 of reduction Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H1.R1.
-/

namespace OMA.Erdos1182H3

open scoped Classical
open Finset

noncomputable def nbrs (C : SimpleGraph (Fin 17)) (S : Finset (Fin 17)) (v : Fin 17) : Finset (Fin 17) :=
  S.filter (fun u => C.Adj v u)

lemma mem_nbrs {C : SimpleGraph (Fin 17)} {S : Finset (Fin 17)} {v u : Fin 17} :
    u ∈ nbrs C S v ↔ u ∈ S ∧ C.Adj v u := mem_filter

noncomputable def degIn (C : SimpleGraph (Fin 17)) (S : Finset (Fin 17)) (v : Fin 17) : ℕ :=
  (nbrs C S v).card

noncomputable def nonNbrs (C : SimpleGraph (Fin 17)) (S : Finset (Fin 17)) (v : Fin 17) : Finset (Fin 17) :=
  (S.erase v).filter (fun u => ¬ C.Adj v u)

noncomputable def twoEdges (C : SimpleGraph (Fin 17)) (S : Finset (Fin 17)) : ℕ :=
  ∑ v ∈ S, degIn C S v

def NoIndep (C : SimpleGraph (Fin 17)) (S : Finset (Fin 17)) (k : ℕ) : Prop :=
  ∀ I : Finset (Fin 17), I ⊆ S → I.card = k → ¬ C.IsIndepSet (I : Set (Fin 17))

lemma adj_irrefl (C : SimpleGraph (Fin 17)) (v : Fin 17) : ¬ C.Adj v v := C.loopless.irrefl v

lemma no_triangle {C : SimpleGraph (Fin 17)} (htf : C.CliqueFree 3)
    {a b c : Fin 17} (hab : C.Adj a b) (hac : C.Adj a c) : ¬ C.Adj b c := by
  intro hbc
  have hne1 : a ≠ b := C.ne_of_adj hab
  have hne2 : a ≠ c := C.ne_of_adj hac
  have hne3 : b ≠ c := C.ne_of_adj hbc
  have hcl : C.IsNClique 3 ({a, b, c} : Finset (Fin 17)) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [mem_coe, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hab
      · exact hac
      · exact hab.symm
      · exact absurd rfl hxy
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact absurd rfl hxy
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hne3]
      · simp [hne1, hne2]
  exact htf {a, b, c} hcl

lemma isIndepSet_nbrs {C : SimpleGraph (Fin 17)} (htf : C.CliqueFree 3)
    (S : Finset (Fin 17)) (v : Fin 17) : C.IsIndepSet ((nbrs C S v : Finset (Fin 17)) : Set (Fin 17)) := by
  intro a ha b hb _
  simp only [mem_coe, nbrs, mem_filter] at ha hb
  exact no_triangle htf ha.2 hb.2

lemma degIn_univ (C : SimpleGraph (Fin 17)) (v : Fin 17) :
    degIn C Finset.univ v = C.degree v := by
  simp only [degIn, nbrs, SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborSet]

lemma card_nbrs_add_nonNbrs (C : SimpleGraph (Fin 17)) {S : Finset (Fin 17)} {v : Fin 17}
    (hv : v ∈ S) : degIn C S v + (nonNbrs C S v).card + 1 = S.card := by
  have h1 : nbrs C S v = (S.erase v).filter (fun u => C.Adj v u) := by
    ext u
    simp only [nbrs, mem_filter, mem_erase]
    constructor
    · rintro ⟨hu, hadj⟩
      exact ⟨⟨(C.ne_of_adj hadj).symm, hu⟩, hadj⟩
    · rintro ⟨⟨_, hu⟩, hadj⟩
      exact ⟨hu, hadj⟩
  have h2 := Finset.card_filter_add_card_filter_not (s := S.erase v) (p := fun u => C.Adj v u)
  rw [degIn, h1, nonNbrs, h2, card_erase_of_mem hv]
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v, hv⟩
  omega

lemma nonNbrs_subset (C : SimpleGraph (Fin 17)) (S : Finset (Fin 17)) (v : Fin 17) :
    nonNbrs C S v ⊆ S := by
  intro u hu
  simp only [nonNbrs, mem_filter, mem_erase] at hu
  exact hu.1.2

lemma noIndep_nonNbrs {C : SimpleGraph (Fin 17)} {S : Finset (Fin 17)} {k : ℕ}
    (hni : NoIndep C S (k + 1)) {v : Fin 17} (hv : v ∈ S) :
    NoIndep C (nonNbrs C S v) k := by
  intro I hI hcard hind
  have hvnot : v ∉ I := by
    intro hmem
    have := hI hmem
    simp [nonNbrs] at this
  have hsub : insert v I ⊆ S := insert_subset_iff.mpr ⟨hv, hI.trans (nonNbrs_subset C S v)⟩
  have hcard' : (insert v I).card = k + 1 := by rw [card_insert_of_notMem hvnot, hcard]
  have hind' : C.IsIndepSet ((insert v I : Finset (Fin 17)) : Set (Fin 17)) := by
    intro a ha b hb hab
    simp only [mem_coe, mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · have := hI hb; simp only [nonNbrs, mem_filter] at this; exact this.2
    · have := hI ha; simp only [nonNbrs, mem_filter] at this; exact fun h => this.2 h.symm
    · exact hind ha hb hab
  exact hni (insert v I) hsub hcard' hind'

lemma noIndep_subset {C : SimpleGraph (Fin 17)} {S T : Finset (Fin 17)} {k : ℕ}
    (hni : NoIndep C S k) (hTS : T ⊆ S) : NoIndep C T k :=
  fun I hI hcard hind => hni I (hI.trans hTS) hcard hind

lemma degIn_le_of_noIndep {C : SimpleGraph (Fin 17)} (htf : C.CliqueFree 3)
    {S : Finset (Fin 17)} {k : ℕ} (hni : NoIndep C S (k + 1)) (v : Fin 17) :
    degIn C S v ≤ k := by
  by_contra h
  push Not at h
  obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq (s := nbrs C S v) h
  have hsub : I ⊆ S := hIsub.trans (filter_subset _ _)
  have hind : C.IsIndepSet (I : Set (Fin 17)) :=
    (isIndepSet_nbrs htf S v).mono (Finset.coe_subset.mpr hIsub)
  exact hni I hsub hIcard hind

lemma sum_degIn_comm (C : SimpleGraph (Fin 17)) (A B : Finset (Fin 17)) :
    ∑ a ∈ A, degIn C B a = ∑ b ∈ B, degIn C A b := by
  simp only [degIn, nbrs, card_eq_sum_ones, sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases h : C.Adj a b
  · simp [h, h.symm]
  · have h' : ¬ C.Adj b a := fun hba => h hba.symm
    simp [h, h']

lemma degIn_insert_of_notMem (C : SimpleGraph (Fin 17)) {S : Finset (Fin 17)} {x u : Fin 17}
    (hx : x ∉ S) :
    degIn C (insert x S) u = degIn C S u + if C.Adj u x then 1 else 0 := by
  simp only [degIn, nbrs]
  rw [filter_insert]
  by_cases h : C.Adj u x
  · have hxnot : x ∉ S.filter (fun w => C.Adj u w) := fun hm => hx (mem_filter.mp hm).1
    simp [h, card_insert_of_notMem hxnot]
  · simp [h]

lemma twoEdges_insert (C : SimpleGraph (Fin 17)) {S : Finset (Fin 17)} {x : Fin 17}
    (hx : x ∉ S) :
    twoEdges C (insert x S) = twoEdges C S + 2 * degIn C S x := by
  unfold twoEdges
  rw [sum_insert hx]
  have hxdeg : degIn C (insert x S) x = degIn C S x := by
    rw [degIn_insert_of_notMem C hx]
    simp
  rw [hxdeg]
  have hsum : ∑ u ∈ S, degIn C (insert x S) u =
      (∑ u ∈ S, degIn C S u) + ∑ u ∈ S, (if C.Adj u x then 1 else 0) := by
    rw [← sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => degIn_insert_of_notMem C hx
  rw [hsum]
  have hcnt : ∑ u ∈ S, (if C.Adj u x then 1 else 0) = degIn C S x := by
    simp only [degIn, nbrs, card_eq_sum_ones, sum_filter]
    exact Finset.sum_congr rfl fun u _ => by
      by_cases h : C.Adj x u
      · simp [h, h.symm]
      · have h' : ¬ C.Adj u x := fun hux => h hux.symm
        simp [h, h']
  rw [hcnt]
  omega

lemma twoEdges_even (C : SimpleGraph (Fin 17)) (S : Finset (Fin 17)) :
    twoEdges C S % 2 = 0 := by
  induction S using Finset.induction_on with
  | empty => simp [twoEdges]
  | insert x s hx ih =>
    rw [twoEdges_insert C hx]
    omega

lemma twoEdges_erase (C : SimpleGraph (Fin 17)) {S : Finset (Fin 17)} {x : Fin 17}
    (hx : x ∈ S) :
    twoEdges C S = twoEdges C (S.erase x) + 2 * degIn C S x := by
  have h1 := twoEdges_insert C (S := S.erase x) (x := x) (notMem_erase x S)
  rw [insert_erase hx] at h1
  have h2 : degIn C (S.erase x) x = degIn C S x := by
    simp only [degIn, nbrs]
    congr 1
    ext u
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, hu⟩, hadj⟩; exact ⟨hu, hadj⟩
    · rintro ⟨hu, hadj⟩; exact ⟨⟨(C.ne_of_adj hadj).symm, hu⟩, hadj⟩
  rw [h2] at h1
  exact h1

lemma twoEdges_sdiff_indep (C : SimpleGraph (Fin 17)) {S T : Finset (Fin 17)}
    (hTS : T ⊆ S) (hind : C.IsIndepSet (T : Set (Fin 17))) :
    twoEdges C S = twoEdges C (S \ T) + 2 * ∑ w ∈ T, degIn C S w := by
  induction T using Finset.induction_on generalizing S with
  | empty => simp
  | insert w t hw ih =>
    have hwS : w ∈ S := hTS (mem_insert_self w t)
    have htS : t ⊆ S.erase w := by
      intro u hu
      exact mem_erase.mpr ⟨fun h => hw (h ▸ hu), hTS (mem_insert_of_mem hu)⟩
    have hind_t : C.IsIndepSet (t : Set (Fin 17)) :=
      hind.mono (Finset.coe_subset.mpr (subset_insert w t))
    have herase := twoEdges_erase C hwS
    have hrec := ih htS hind_t
    have hsdiff : S.erase w \ t = S \ insert w t := by
      ext u
      simp only [mem_sdiff, mem_erase, mem_insert]
      tauto
    rw [hsdiff] at hrec
    have hdeg_eq : ∑ u ∈ t, degIn C (S.erase w) u = ∑ u ∈ t, degIn C S u := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hnow : ¬ C.Adj u w := by
        have hne : u ≠ w := fun h => hw (h ▸ hu)
        exact hind (mem_coe.mpr (mem_insert_of_mem hu)) (mem_coe.mpr (mem_insert_self w t)) hne
      have h1 := degIn_insert_of_notMem C (S := S.erase w) (x := w) (u := u) (notMem_erase w S)
      rw [insert_erase hwS] at h1
      simp [hnow] at h1
      omega
    rw [herase, hrec, hdeg_eq, sum_insert hw]
    omega

lemma twoEdges_nonNbrs {C : SimpleGraph (Fin 17)} (htf : C.CliqueFree 3)
    {S : Finset (Fin 17)} {x : Fin 17} (hx : x ∈ S) :
    twoEdges C S = twoEdges C (nonNbrs C S x) + 2 * ∑ w ∈ nbrs C S x, degIn C S w := by
  have herase := twoEdges_erase C hx
  have hNsub : nbrs C S x ⊆ S.erase x := by
    intro w hw
    simp only [nbrs, mem_filter] at hw
    exact mem_erase.mpr ⟨(C.ne_of_adj hw.2).symm, hw.1⟩
  have hind := isIndepSet_nbrs htf S x
  have hsdiff := twoEdges_sdiff_indep C hNsub hind
  have hnon : S.erase x \ nbrs C S x = nonNbrs C S x := by
    ext u
    simp only [mem_sdiff, mem_erase, nbrs, nonNbrs, mem_filter]
    tauto
  rw [hnon] at hsdiff
  have hdeg_sum : ∑ w ∈ nbrs C S x, degIn C (S.erase x) w + degIn C S x =
      ∑ w ∈ nbrs C S x, degIn C S w := by
    have h1 : ∀ w ∈ nbrs C S x, degIn C S w = degIn C (S.erase x) w + 1 := by
      intro w hw
      have hadj : C.Adj w x := (mem_filter.mp hw).2.symm
      have h := degIn_insert_of_notMem C (S := S.erase x) (x := x) (u := w) (notMem_erase x S)
      rw [insert_erase hx] at h
      simp [hadj] at h
      exact h
    calc ∑ w ∈ nbrs C S x, degIn C (S.erase x) w + degIn C S x
        = ∑ w ∈ nbrs C S x, degIn C (S.erase x) w + ∑ _w ∈ nbrs C S x, 1 := by
          simp [degIn]
      _ = ∑ w ∈ nbrs C S x, (degIn C (S.erase x) w + 1) := by rw [sum_add_distrib]
      _ = ∑ w ∈ nbrs C S x, degIn C S w := Finset.sum_congr rfl fun w hw => (h1 w hw).symm
  omega

lemma mantel_twoEdges {C : SimpleGraph (Fin 17)} (htf : C.CliqueFree 3)
    (A : Finset (Fin 17)) : 2 * twoEdges C A ≤ A.card ^ 2 := by
  have hpair : ∀ u ∈ A, ∀ v ∈ nbrs C A u, degIn C A u + degIn C A v ≤ A.card := by
    intro u hu v hv
    have huv : C.Adj u v := (mem_filter.mp hv).2
    have hdisj : Disjoint (nbrs C A u) (nbrs C A v) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      exact no_triangle htf (mem_filter.mp hwu).2 huv (mem_filter.mp hwv).2.symm
    have hunion : nbrs C A u ∪ nbrs C A v ⊆ A :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    calc degIn C A u + degIn C A v
        = (nbrs C A u ∪ nbrs C A v).card := (card_union_of_disjoint hdisj).symm
      _ ≤ A.card := card_le_card hunion
  have hsum1 : ∑ u ∈ A, ∑ v ∈ nbrs C A u, (degIn C A u + degIn C A v) ≤
      A.card * twoEdges C A := by
    calc ∑ u ∈ A, ∑ v ∈ nbrs C A u, (degIn C A u + degIn C A v)
        ≤ ∑ u ∈ A, ∑ _v ∈ nbrs C A u, A.card :=
          Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpair u hu v hv
      _ = ∑ u ∈ A, degIn C A u * A.card := by simp [degIn]
      _ = twoEdges C A * A.card := by rw [← sum_mul]; rfl
      _ = A.card * twoEdges C A := Nat.mul_comm _ _
  have hsum2 : ∑ u ∈ A, ∑ v ∈ nbrs C A u, (degIn C A u + degIn C A v) =
      2 * ∑ u ∈ A, (degIn C A u) ^ 2 := by
    have hsplit : ∑ u ∈ A, ∑ v ∈ nbrs C A u, (degIn C A u + degIn C A v) =
        (∑ u ∈ A, ∑ _v ∈ nbrs C A u, degIn C A u) +
        (∑ u ∈ A, ∑ v ∈ nbrs C A u, degIn C A v) := by
      rw [← sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => sum_add_distrib
    rw [hsplit]
    have hL : ∑ u ∈ A, ∑ _v ∈ nbrs C A u, degIn C A u = ∑ u ∈ A, (degIn C A u) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [degIn, sq]
    have hR : ∑ u ∈ A, ∑ v ∈ nbrs C A u, degIn C A v = ∑ u ∈ A, (degIn C A u) ^ 2 := by
      have h1 : ∀ u ∈ A, ∑ v ∈ nbrs C A u, degIn C A v =
          ∑ v ∈ A, if C.Adj u v then degIn C A v else 0 := fun u _ => by
        simp [nbrs, sum_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      have h2 : ∑ u ∈ A, (if C.Adj u v then degIn C A v else 0) =
          ∑ u ∈ A, (if C.Adj v u then degIn C A v else 0) :=
        Finset.sum_congr rfl fun u _ => by
          by_cases h : C.Adj u v
          · simp [h, h.symm]
          · have h' : ¬ C.Adj v u := fun hvu => h hvu.symm
            simp [h, h']
      rw [h2, ← sum_filter]
      simp [nbrs, degIn, sq]
    rw [hL, hR]
    omega
  have hcs : (twoEdges C A) ^ 2 ≤ A.card * ∑ u ∈ A, (degIn C A u) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := A) (f := fun u => (degIn C A u : ℤ))
    exact_mod_cast h
  have hcomb : 2 * (twoEdges C A) ^ 2 ≤ A.card ^ 2 * twoEdges C A := by
    calc 2 * (twoEdges C A) ^ 2
        ≤ 2 * (A.card * ∑ u ∈ A, (degIn C A u) ^ 2) := Nat.mul_le_mul_left 2 hcs
      _ = A.card * (2 * ∑ u ∈ A, (degIn C A u) ^ 2) := by ring
      _ ≤ A.card * (A.card * twoEdges C A) := by
          rw [← hsum2]
          exact Nat.mul_le_mul_left A.card hsum1
      _ = A.card ^ 2 * twoEdges C A := by ring
  by_cases h0 : twoEdges C A = 0
  · rw [h0]; simp
  · have hpos : 0 < twoEdges C A := Nat.pos_of_ne_zero h0
    have hmul : (2 * twoEdges C A) * twoEdges C A ≤ (A.card ^ 2) * twoEdges C A := by
      linarith [show (2 * twoEdges C A) * twoEdges C A = 2 * (twoEdges C A) ^ 2 by ring]
    exact Nat.le_of_mul_le_mul_right hmul hpos

-- Part 1: Small Ramsey numbers R(3, 2) = 3, R(3, 3) = 6, R(3, 4) = 9

lemma ramsey_3_2 {C : SimpleGraph (Fin 17)} (htf : C.CliqueFree 3)
    {S : Finset (Fin 17)} (hcard : 3 ≤ S.card) :
    ¬ NoIndep C S 2 := by
  intro hni
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  have hne2 : (S.erase a).Nonempty := Finset.card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  obtain ⟨b, hb⟩ := hne2
  have hbS : b ∈ S := (mem_erase.mp hb).2
  have hab_ne : a ≠ b := (mem_erase.mp hb).1.symm
  have hne3 : ((S.erase a).erase b).Nonempty := Finset.card_pos.mp (by
    rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega)
  obtain ⟨c, hc⟩ := hne3
  have hcS : c ∈ S := (mem_erase.mp (mem_erase.mp hc).2).2
  have hcb_ne : c ≠ b := (mem_erase.mp hc).1
  have hca_ne : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
  have mk_ind : ∀ x y : Fin 17, x ∈ S → y ∈ S → x ≠ y → C.Adj x y := by
    intro x y hx hy hxy
    by_contra hna
    apply hni {x, y}
    · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    · rw [card_insert_of_notMem (by simp [hxy]), card_singleton]
    · intro u hu v hv huv
      simp only [mem_coe, mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact hna
      · exact fun h => hna h.symm
      · exact absurd rfl huv
  exact no_triangle htf (mk_ind a b ha hbS hab_ne) (mk_ind a c ha hcS hca_ne.symm)
    (mk_ind b c hbS hcS hcb_ne.symm)

lemma ramsey_3_3 {C : SimpleGraph (Fin 17)} (htf : C.CliqueFree 3)
    {S : Finset (Fin 17)} (hcard : 6 ≤ S.card) :
    ¬ NoIndep C S 3 := by
  intro hni
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := hne
  have hdeg : degIn C S v ≤ 2 := degIn_le_of_noIndep htf hni v
  have hnn : 3 ≤ (nonNbrs C S v).card := by
    have := card_nbrs_add_nonNbrs C hv; omega
  exact ramsey_3_2 htf hnn (noIndep_nonNbrs hni hv)

lemma ramsey_3_4 {C : SimpleGraph (Fin 17)} (htf : C.CliqueFree 3)
    {S : Finset (Fin 17)} (hcard : 9 ≤ S.card) :
    ¬ NoIndep C S 4 := by
  intro hni
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hniT : NoIndep C T 4 := noIndep_subset hni hTS
  have hdeg_le : ∀ v ∈ T, degIn C T v ≤ 3 := fun v _ => degIn_le_of_noIndep htf hniT v
  have hdeg_ge : ∀ v ∈ T, 3 ≤ degIn C T v := by
    intro v hv
    by_contra h
    push Not at h
    have hnn : 6 ≤ (nonNbrs C T v).card := by
      have := card_nbrs_add_nonNbrs C hv; omega
    exact ramsey_3_3 htf hnn (noIndep_nonNbrs hniT hv)
  have hsum : twoEdges C T = 27 := by
    unfold twoEdges
    calc ∑ v ∈ T, degIn C T v = ∑ _v ∈ T, 3 :=
          Finset.sum_congr rfl fun v hv => le_antisymm (hdeg_le v hv) (hdeg_ge v hv)
      _ = 27 := by simp [hTcard]
  have heven := twoEdges_even C T
  omega

lemma degIn_ge_of_noIndep3 {C : SimpleGraph (Fin 17)} (htf : C.CliqueFree 3)
    {S : Finset (Fin 17)} (hni : NoIndep C S 4) {v : Fin 17} (hv : v ∈ S) :
    S.card ≤ degIn C S v + 6 := by
  by_contra h
  push Not at h
  have hnn : 6 ≤ (nonNbrs C S v).card := by
    have := card_nbrs_add_nonNbrs C hv; omega
  exact ramsey_3_3 htf hnn (noIndep_nonNbrs hni hv)

lemma degIn_ge_of_noIndep4 {C : SimpleGraph (Fin 17)} (htf : C.CliqueFree 3)
    {S : Finset (Fin 17)} (hni : NoIndep C S 5) {v : Fin 17} (hv : v ∈ S) :
    S.card ≤ degIn C S v + 9 := by
  by_contra h
  push Not at h
  have hnn : 9 ≤ (nonNbrs C S v).card := by
    have := card_nbrs_add_nonNbrs C hv; omega
  exact ramsey_3_4 htf hnn (noIndep_nonNbrs hni hv)

-- Part 2: Embedding H0 (2251801971660822) from C_5 + K_2 + bridge + 2 isolated vertices

lemma h0_bits_c5_k2 :
    (2251801971660822 : ℕ).testBit (0 * 9 + 1) = true ∧
    (2251801971660822 : ℕ).testBit (1 * 9 + 2) = true ∧
    (2251801971660822 : ℕ).testBit (2 * 9 + 3) = true ∧
    (2251801971660822 : ℕ).testBit (3 * 9 + 4) = true ∧
    (2251801971660822 : ℕ).testBit (0 * 9 + 4) = true ∧
    (2251801971660822 : ℕ).testBit (2 * 9 + 5) = true ∧
    (2251801971660822 : ℕ).testBit (5 * 9 + 6) = true := by
  decide

lemma embed_from_c5_k2_2iso (C : SimpleGraph (Fin 17))
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Fin 17)
    (hdist : ([v0, v1, v2, v3, v4, v5, v6, v7, v8] : List (Fin 17)).Nodup)
    (hallow : ∀ i j : Fin 9, i < j →
      C.Adj (![v0, v1, v2, v3, v4, v5, v6, v7, v8] i) (![v0, v1, v2, v3, v4, v5, v6, v7, v8] j) →
      (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 3) ∨
      (i.val = 3 ∧ j.val = 4) ∨ (i.val = 0 ∧ j.val = 4) ∨ (i.val = 2 ∧ j.val = 5) ∨
      (i.val = 5 ∧ j.val = 6)) :
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j) := by
  let g : Fin 9 → Fin 17 := ![v0, v1, v2, v3, v4, v5, v6, v7, v8]
  have hinj : Function.Injective g := by
    intro i j hij
    have hL : (List.ofFn g).Nodup := by
      simpa [g, List.ofFn_succ] using hdist
    have := List.nodup_iff_injective_getElem.mp hL
    have hget : (List.ofFn g)[i.val]'(by simp) = (List.ofFn g)[j.val]'(by simp) := by
      rw [List.getElem_ofFn, List.getElem_ofFn]
      exact hij
    have heq := this hget
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  refine ⟨⟨g, hinj⟩, fun i j hij hbit hadj => ?_⟩
  have hcases := hallow i j hij hadj
  have hb := h0_bits_c5_k2
  rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
    simp [hi, hj, hb] at hbit

lemma two_reg_5_is_c5 {C : SimpleGraph (Fin 17)} (htf : C.CliqueFree 3)
    {V5 : Finset (Fin 17)} (hcard : V5.card = 5)
    (hreg : ∀ u ∈ V5, degIn C V5 u = 2) :
    ∃ (c : Fin 5 → Fin 17), Function.Injective c ∧
      (∀ i, c i ∈ V5) ∧
      (∀ i j : Fin 5, C.Adj (c i) (c j) ↔
        (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val) := by
  have hne : V5.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a0, ha0⟩ := hne
  have hN0 : (nbrs C V5 a0).card = 2 := hreg a0 ha0
  obtain ⟨a1, a4, h14, hN0eq⟩ := Finset.card_eq_two.mp hN0
  have ha1 : a1 ∈ V5 ∧ C.Adj a0 a1 := mem_nbrs.mp (hN0eq ▸ mem_insert_self a1 {a4})
  have ha4 : a4 ∈ V5 ∧ C.Adj a0 a4 := mem_nbrs.mp (hN0eq ▸ mem_insert_of_mem (mem_singleton_self a4))
  have h01 : a0 ≠ a1 := C.ne_of_adj ha1.2
  have h04 : a0 ≠ a4 := C.ne_of_adj ha4.2
  have hna14 : ¬ C.Adj a1 a4 := no_triangle htf ha1.2 ha4.2
  have hN1 : (nbrs C V5 a1).card = 2 := hreg a1 ha1.1
  have ha0_in_N1 : a0 ∈ nbrs C V5 a1 := mem_filter.mpr ⟨ha0, ha1.2.symm⟩
  have hN1e : ((nbrs C V5 a1).erase a0).card = 1 := by
    rw [card_erase_of_mem ha0_in_N1, hN1]
  obtain ⟨a2, hN1eq⟩ := Finset.card_eq_one.mp hN1e
  have ha2_mem : a2 ∈ (nbrs C V5 a1).erase a0 := hN1eq ▸ mem_singleton_self a2
  have h20 : a2 ≠ a0 := (mem_erase.mp ha2_mem).1
  have ha2 : a2 ∈ V5 ∧ C.Adj a1 a2 := mem_filter.mp (mem_erase.mp ha2_mem).2
  have h12 : a1 ≠ a2 := C.ne_of_adj ha2.2
  have h24 : a2 ≠ a4 := fun h => hna14 (h ▸ ha2.2)
  have hna02 : ¬ C.Adj a0 a2 := no_triangle htf ha1.2.symm ha2.2
  have hN4 : (nbrs C V5 a4).card = 2 := hreg a4 ha4.1
  have ha0_in_N4 : a0 ∈ nbrs C V5 a4 := mem_filter.mpr ⟨ha0, ha4.2.symm⟩
  have hN4e : ((nbrs C V5 a4).erase a0).card = 1 := by
    rw [card_erase_of_mem ha0_in_N4, hN4]
  obtain ⟨a3, hN4eq⟩ := Finset.card_eq_one.mp hN4e
  have ha3_mem : a3 ∈ (nbrs C V5 a4).erase a0 := hN4eq ▸ mem_singleton_self a3
  have h30 : a3 ≠ a0 := (mem_erase.mp ha3_mem).1
  have ha3 : a3 ∈ V5 ∧ C.Adj a4 a3 := mem_filter.mp (mem_erase.mp ha3_mem).2
  have h43 : a4 ≠ a3 := C.ne_of_adj ha3.2
  have h31 : a3 ≠ a1 := fun h => hna14 (h ▸ ha3.2.symm)
  have hna03 : ¬ C.Adj a0 a3 := no_triangle htf ha4.2.symm ha3.2
  have h32 : a3 ≠ a2 := by
    intro heq
    subst a3
    have h4sub : ({a0, a1, a2, a4} : Finset (Fin 17)) ⊆ V5 := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ha0
      · exact ha1.1
      · exact ha2.1
      · exact ha4.1
    have h4card : ({a0, a1, a2, a4} : Finset (Fin 17)).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h24]
      · simp [h12, h14]
      · simp [h01, h20.symm, h04]
    have hrem : (V5 \ {a0, a1, a2, a4}).card = 1 := by
      rw [card_sdiff_of_subset h4sub, hcard, h4card]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrem
    have hzV5 : z ∈ V5 := (mem_sdiff.mp (hz ▸ mem_singleton_self z)).1
    have hznot : z ∉ ({a0, a1, a2, a4} : Finset (Fin 17)) := (mem_sdiff.mp (hz ▸ mem_singleton_self z)).2
    have hNz : (nbrs C V5 z).card = 2 := hreg z hzV5
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (nbrs C V5 z).card)
    have hwV5 : w ∈ V5 := (mem_filter.mp hw).1
    have hzw : C.Adj z w := (mem_filter.mp hw).2
    have hw_ne_z : w ≠ z := (C.ne_of_adj hzw).symm
    have hw_in4 : w ∈ ({a0, a1, a2, a4} : Finset (Fin 17)) := by
      by_contra hwnot
      have : w ∈ V5 \ {a0, a1, a2, a4} := mem_sdiff.mpr ⟨hwV5, hwnot⟩
      rw [hz, mem_singleton] at this
      exact hw_ne_z this
    simp only [mem_insert, mem_singleton] at hw_in4
    rcases hw_in4 with hw0 | hw1 | hw2 | hw4
    · subst w
      have : z ∈ nbrs C V5 a0 := mem_filter.mpr ⟨hzV5, hzw.symm⟩
      rw [hN0eq] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> simp at hznot
    · subst w
      have : z ∈ (nbrs C V5 a1).erase a0 := mem_erase.mpr ⟨by intro h; subst h; simp at hznot, mem_filter.mpr ⟨hzV5, hzw.symm⟩⟩
      rw [hN1eq, mem_singleton] at this; subst this; simp at hznot
    · subst w
      have hN2 : ({a1, a4} : Finset (Fin 17)) ⊆ nbrs C V5 a2 := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_filter.mpr ⟨ha1.1, ha2.2.symm⟩
        · exact mem_filter.mpr ⟨ha4.1, ha3.2.symm⟩
      have hN2eq : nbrs C V5 a2 = {a1, a4} := (Finset.eq_of_subset_of_card_le hN2 (by
        rw [← degIn, hreg a2 ha2.1, card_insert_of_notMem (by simp [h14]), card_singleton])).symm
      have : z ∈ nbrs C V5 a2 := mem_filter.mpr ⟨hzV5, hzw.symm⟩
      rw [hN2eq] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> simp at hznot
    · subst w
      have : z ∈ (nbrs C V5 a4).erase a0 := mem_erase.mpr ⟨by intro h; subst h; simp at hznot, mem_filter.mpr ⟨hzV5, hzw.symm⟩⟩
      rw [hN4eq, mem_singleton] at this; subst this; simp at hznot
  -- Now a0, a1, a2, a3, a4 are 5 distinct elements of V5!
  have h5sub : ({a0, a1, a2, a3, a4} : Finset (Fin 17)) ⊆ V5 := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact ha0
    · exact ha1.1
    · exact ha2.1
    · exact ha3.1
    · exact ha4.1
  have h5card : ({a0, a1, a2, a3, a4} : Finset (Fin 17)).card = 5 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
        card_insert_of_notMem, card_singleton]
    · simp [h43.symm]
    · simp [h32.symm, h24]
    · simp [h12, h31.symm, h14]
    · simp [h01, h20.symm, h30.symm, h04]
  have hV5eq : V5 = {a0, a1, a2, a3, a4} :=
    (Finset.eq_of_subset_of_card_le h5sub (by omega)).symm
  -- Find second neighbor of a2 (other than a1) in V5: must be a3!
  have h23 : C.Adj a2 a3 := by
    have hN2 : (nbrs C V5 a2).card = 2 := hreg a2 ha2.1
    have ha1_in : a1 ∈ nbrs C V5 a2 := mem_filter.mpr ⟨ha1.1, ha2.2.symm⟩
    have he : ((nbrs C V5 a2).erase a1).card = 1 := by rw [card_erase_of_mem ha1_in, hN2]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp he
    have hw_mem := hw ▸ mem_singleton_self w
    have hw1 : w ≠ a1 := (mem_erase.mp hw_mem).1
    have hwV5 : w ∈ V5 := (mem_filter.mp (mem_erase.mp hw_mem).2).1
    have h2w : C.Adj a2 w := (mem_filter.mp (mem_erase.mp hw_mem).2).2
    rw [hV5eq] at hwV5
    simp only [mem_insert, mem_singleton] at hwV5
    rcases hwV5 with hw0 | hw1' | hw2 | hw3 | hw4
    · subst w; exact absurd h2w.symm hna02
    · subst w; exact absurd rfl hw1
    · subst w; exact absurd h2w (adj_irrefl C a2)
    · subst w; exact h2w
    · subst w
      have : a2 ∈ (nbrs C V5 a4).erase a0 :=
        mem_erase.mpr ⟨h20, mem_filter.mpr ⟨ha2.1, h2w.symm⟩⟩
      rw [hN4eq, mem_singleton] at this
      exact absurd this.symm h32
  have hna13 : ¬ C.Adj a1 a3 := no_triangle htf ha2.2.symm h23
  have hna24 : ¬ C.Adj a2 a4 := no_triangle htf h23.symm ha3.2.symm
  let c : Fin 5 → Fin 17 := ![a0, a1, a2, a3, a4]
  refine ⟨c, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢ <;>
      first
      | rfl | exact absurd hij h01 | exact absurd hij.symm h01
      | exact absurd hij h20.symm | exact absurd hij.symm h20.symm
      | exact absurd hij h30.symm | exact absurd hij.symm h30.symm
      | exact absurd hij h04 | exact absurd hij.symm h04
      | exact absurd hij h12 | exact absurd hij.symm h12
      | exact absurd hij h31.symm | exact absurd hij.symm h31.symm
      | exact absurd hij h14 | exact absurd hij.symm h14
      | exact absurd hij h32.symm | exact absurd hij.symm h32.symm
      | exact absurd hij h24 | exact absurd hij.symm h24
      | exact absurd hij h43.symm | exact absurd hij.symm h43.symm
  · intro i
    fin_cases i
    · exact ha0
    · exact ha1.1
    · exact ha2.1
    · exact ha3.1
    · exact ha4.1
  · have hlt : ∀ i j : Fin 5, i < j → (C.Adj (c i) (c j) ↔ (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact iff_of_true ha1.2 (by decide)
      · exact iff_of_false hna02 (by decide)
      · exact iff_of_false hna03 (by decide)
      · exact iff_of_true ha4.2 (by decide)
      · exact iff_of_true ha2.2 (by decide)
      · exact iff_of_false hna13 (by decide)
      · exact iff_of_false hna14 (by decide)
      · exact iff_of_true h23 (by decide)
      · exact iff_of_false hna24 (by decide)
      · exact iff_of_true ha3.2.symm (by decide)
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hlt i j hij
    · exact iff_of_false (adj_irrefl C _) (by omega)
    · rw [SimpleGraph.adj_comm, or_comm]; exact hlt j i hij

lemma embed_from_7_with_deg1 {C : SimpleGraph (Fin 17)} (htf : C.CliqueFree 3)
    {x y : Fin 17} (hxy_ne : x ≠ y) (hxy_na : ¬ C.Adj x y)
    {S : Finset (Fin 17)} (hScard : S.card = 7)
    (hxS : x ∉ S) (hyS : y ∉ S)
    (hxna : ∀ u ∈ S, ¬ C.Adj x u) (hyna : ∀ u ∈ S, ¬ C.Adj y u)
    (hni : NoIndep C S 4) (he : twoEdges C S ≤ 14)
    {a : Fin 17} (haS : a ∈ S) (hda : degIn C S a ≤ 1) :
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j) := by
  have hda_ge : 1 ≤ degIn C S a := by
    have := degIn_ge_of_noIndep3 htf hni haS; omega
  have hda1 : degIn C S a = 1 := le_antisymm hda hda_ge
  obtain ⟨b, hNa⟩ := Finset.card_eq_one.mp hda1
  have hb_mem : b ∈ nbrs C S a := hNa ▸ mem_singleton_self b
  have hbS : b ∈ S := (mem_filter.mp hb_mem).1
  have hab : C.Adj a b := (mem_filter.mp hb_mem).2
  have hab_ne : a ≠ b := C.ne_of_adj hab
  set V5 : Finset (Fin 17) := nonNbrs C S a
  have hV5card : V5.card = 5 := by
    dsimp [V5]; have := card_nbrs_add_nonNbrs C haS; omega
  have hV5sub : V5 ⊆ S := nonNbrs_subset C S a
  have hni5 : NoIndep C V5 3 := noIndep_nonNbrs hni haS
  have hreg5 : ∀ u ∈ V5, degIn C V5 u = 2 := by
    intro u hu
    have hle : degIn C V5 u ≤ 2 := degIn_le_of_noIndep htf hni5 u
    have hge : 2 ≤ degIn C V5 u := by
      by_contra h
      push Not at h
      have hnn : 3 ≤ (nonNbrs C V5 u).card := by
        have := card_nbrs_add_nonNbrs C hu; omega
      exact ramsey_3_2 htf hnn (noIndep_nonNbrs hni5 hu)
    exact le_antisymm hle hge
  have h2e5 : twoEdges C V5 = 10 := by
    unfold twoEdges
    calc ∑ u ∈ V5, degIn C V5 u = ∑ _u ∈ V5, 2 := Finset.sum_congr rfl hreg5
      _ = 10 := by simp [hV5card]
  have hdb_le : degIn C V5 b ≤ 1 := by
    have h2eS := twoEdges_nonNbrs htf haS
    rw [hNa, sum_singleton] at h2eS
    have hdegb : degIn C S b ≤ 2 := by dsimp [V5] at h2e5; omega
    have hba_in : a ∈ nbrs C S b := mem_filter.mpr ⟨haS, hab.symm⟩
    have hanot : a ∉ nbrs C V5 b := by
      intro h; have := (mem_filter.mp h).1; simp [V5, nonNbrs] at this
    have hsubN : insert a (nbrs C V5 b) ⊆ nbrs C S b := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact hba_in
      · exact mem_filter.mpr ⟨hV5sub (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩
    have hc := card_le_card hsubN
    rw [card_insert_of_notMem hanot] at hc
    change degIn C V5 b + 1 ≤ degIn C S b at hc
    omega
  obtain ⟨c, hcinj, hcV5, hcadj⟩ := two_reg_5_is_c5 htf hV5card hreg5
  -- Rotate c so that any neighbor of b in V5 is at index 2!
  have hshift : ∃ k : Fin 5, ∀ i : Fin 5, C.Adj b (c (i + k)) → i.val = 2 := by
    by_cases h0 : degIn C V5 b = 0
    · refine ⟨0, fun i hadj => ?_⟩
      have hmem : c (i + 0) ∈ nbrs C V5 b := mem_filter.mpr ⟨hcV5 _, hadj⟩
      have : 0 < degIn C V5 b := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    · have h1 : degIn C V5 b = 1 := by omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      have hw_mem : w ∈ nbrs C V5 b := hw ▸ mem_singleton_self w
      have hwV5 : w ∈ V5 := (mem_filter.mp hw_mem).1
      -- w is in the image of c since image of c has card 5 = V5.card
      have himg : Finset.univ.image c = V5 := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; obtain ⟨j, _, rfl⟩ := mem_image.mp hz; exact hcV5 j
        · rw [card_image_of_injective _ hcinj, card_univ, Fintype.card_fin, hV5card]
      rw [← himg] at hwV5
      obtain ⟨j, _, rfl⟩ := mem_image.mp hwV5
      refine ⟨j - 2, fun i hadj => ?_⟩
      have hmem : c (i + (j - 2)) ∈ nbrs C V5 b := mem_filter.mpr ⟨hcV5 _, hadj⟩
      rw [hw, mem_singleton] at hmem
      have hij : i + (j - 2) = j := hcinj hmem
      have hi2 : i = 2 := by
        have := congrArg (fun t => t - (j - 2)) hij
        simpa using this
      rw [hi2]; rfl
  obtain ⟨k, hk⟩ := hshift
  let d : Fin 5 → Fin 17 := fun i => c (i + k)
  have hdinj : Function.Injective d := fun i j h => by
    have := hcinj h; exact add_right_cancel this
  have hdV5 : ∀ i, d i ∈ V5 := fun i => hcV5 (i + k)
  have hdadj : ∀ i j : Fin 5, C.Adj (d i) (d j) ↔
      (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val := by
    have hrot5 : ∀ a b t : Fin 5,
        (((a + t).val + 1) % 5 = (b + t).val ∨ ((b + t).val + 1) % 5 = (a + t).val) ↔
        ((a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val) := by decide
    intro i j
    rw [hcadj (i + k) (j + k)]
    exact hrot5 i j k
  have hb_not_V5 : b ∉ V5 := by
    intro h; simp only [V5, nonNbrs, mem_filter] at h; exact h.2 hab
  have ha_not_V5 : a ∉ V5 := by
    intro h; simp only [V5, nonNbrs, mem_filter, mem_erase] at h; exact h.1.1 rfl
  have hx_not_V5 : x ∉ V5 := fun h => hxS (hV5sub h)
  have hy_not_V5 : y ∉ V5 := fun h => hyS (hV5sub h)
  have hnodup : ([d 0, d 1, d 2, d 3, d 4, b, a, x, y] : List (Fin 17)).Nodup := by
    have hd_ne : ∀ i j : Fin 5, i ≠ j → d i ≠ d j := fun i j h h' => h (hdinj h')
    have hd_b : ∀ i : Fin 5, d i ≠ b := fun i h => hb_not_V5 (h ▸ hdV5 i)
    have hd_a : ∀ i : Fin 5, d i ≠ a := fun i h => ha_not_V5 (h ▸ hdV5 i)
    have hd_x : ∀ i : Fin 5, d i ≠ x := fun i h => hx_not_V5 (h ▸ hdV5 i)
    have hd_y : ∀ i : Fin 5, d i ≠ y := fun i h => hy_not_V5 (h ▸ hdV5 i)
    have hbx : b ≠ x := fun h => hxS (h ▸ hbS)
    have hby : b ≠ y := fun h => hyS (h ▸ hbS)
    have hax : a ≠ x := fun h => hxS (h ▸ haS)
    have hay : a ≠ y := fun h => hyS (h ▸ haS)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hd_ne 0 1 (by decide), hd_ne 0 2 (by decide), hd_ne 0 3 (by decide),
        hd_ne 0 4 (by decide), hd_b 0, hd_a 0, hd_x 0, hd_y 0⟩,
      ⟨hd_ne 1 2 (by decide), hd_ne 1 3 (by decide), hd_ne 1 4 (by decide),
        hd_b 1, hd_a 1, hd_x 1, hd_y 1⟩,
      ⟨hd_ne 2 3 (by decide), hd_ne 2 4 (by decide), hd_b 2, hd_a 2, hd_x 2, hd_y 2⟩,
      ⟨hd_ne 3 4 (by decide), hd_b 3, hd_a 3, hd_x 3, hd_y 3⟩,
      ⟨hd_b 4, hd_a 4, hd_x 4, hd_y 4⟩,
      ⟨hab_ne.symm, hbx, hby⟩,
      ⟨hax, hay⟩, hxy_ne⟩
  apply embed_from_c5_k2_2iso C (d 0) (d 1) (d 2) (d 3) (d 4) b a x y hnodup
  intro i j hij hadj
  have ha_na_d : ∀ t : Fin 5, ¬ C.Adj (d t) a := fun t h => by
    have hm := hdV5 t; simp only [V5, nonNbrs, mem_filter] at hm; exact hm.2 h.symm
  have hx_na_d : ∀ t : Fin 5, ¬ C.Adj (d t) x := fun t h => hxna _ (hV5sub (hdV5 t)) h.symm
  have hy_na_d : ∀ t : Fin 5, ¬ C.Adj (d t) y := fun t h => hyna _ (hV5sub (hdV5 t)) h.symm
  have hbx_na : ¬ C.Adj b x := fun h => hxna b hbS h.symm
  have hby_na : ¬ C.Adj b y := fun h => hyna b hbS h.symm
  have hax_na : ¬ C.Adj a x := fun h => hxna a haS h.symm
  have hay_na : ¬ C.Adj a y := fun h => hyna a haS h.symm
  fin_cases i <;> fin_cases j <;> simp at hij hadj ⊢ <;>
    first
    | exact absurd hadj (ha_na_d _)
    | exact absurd hadj (hx_na_d _)
    | exact absurd hadj (hy_na_d _)
    | exact absurd hadj hbx_na
    | exact absurd hadj hby_na
    | exact absurd hadj hax_na
    | exact absurd hadj hay_na
    | exact absurd hadj hxy_na
    | (have := hk _ hadj.symm; simp at this)
    | (have := (hdadj _ _).mp hadj; simp at this)

-- Any 2-regular triangle-free graph on 8 vertices has an independent set of size 4!
lemma two_reg_8_has_indep4 {C : SimpleGraph (Fin 17)} (htf : C.CliqueFree 3)
    {U : Finset (Fin 17)} (hUcard : U.card = 8)
    (hreg : ∀ u ∈ U, degIn C U u = 2) :
    ¬ NoIndep C U 4 := by
  intro hni
  have hne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0⟩ := hne
  obtain ⟨v1, v7, h17, hN0⟩ := Finset.card_eq_two.mp (hreg v0 hv0)
  have hv1 : v1 ∈ U ∧ C.Adj v0 v1 := mem_nbrs.mp (hN0 ▸ mem_insert_self v1 {v7})
  have hv7 : v7 ∈ U ∧ C.Adj v0 v7 := mem_nbrs.mp (hN0 ▸ mem_insert_of_mem (mem_singleton_self v7))
  have hna17 : ¬ C.Adj v1 v7 := no_triangle htf hv1.2 hv7.2
  -- Walk from v1 away from v0
  have hv0_in_N1 : v0 ∈ nbrs C U v1 := mem_filter.mpr ⟨hv0, hv1.2.symm⟩
  obtain ⟨v2, hN1⟩ := Finset.card_eq_one.mp (by rw [card_erase_of_mem hv0_in_N1, ← degIn, hreg v1 hv1.1] : ((nbrs C U v1).erase v0).card = 1)
  have hv2_mem := hN1 ▸ mem_singleton_self v2
  have h20 : v2 ≠ v0 := (mem_erase.mp hv2_mem).1
  have hv2 : v2 ∈ U ∧ C.Adj v1 v2 := mem_filter.mp (mem_erase.mp hv2_mem).2
  have h27 : v2 ≠ v7 := fun h => hna17 (h ▸ hv2.2)
  have hna02 : ¬ C.Adj v0 v2 := no_triangle htf hv1.2.symm hv2.2
  -- Walk from v2 away from v1
  have hv1_in_N2 : v1 ∈ nbrs C U v2 := mem_filter.mpr ⟨hv1.1, hv2.2.symm⟩
  obtain ⟨v3, hN2⟩ := Finset.card_eq_one.mp (by rw [card_erase_of_mem hv1_in_N2, ← degIn, hreg v2 hv2.1] : ((nbrs C U v2).erase v1).card = 1)
  have hv3_mem := hN2 ▸ mem_singleton_self v3
  have h31 : v3 ≠ v1 := (mem_erase.mp hv3_mem).1
  have hv3 : v3 ∈ U ∧ C.Adj v2 v3 := mem_filter.mp (mem_erase.mp hv3_mem).2
  have h30 : v3 ≠ v0 := fun h => hna02 (h ▸ hv3.2.symm)
  -- Case 1: v3 = v7 (so {v0, v1, v2, v7} is a 4-cycle component, leaving 4 vertices in U)
  by_cases h37 : v3 = v7
  · subst h37
    set C4 : Finset (Fin 17) := {v0, v1, v2, v3}
    have hC4sub : C4 ⊆ U := by
      intro z hz; simp only [C4, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> first | exact hv0 | exact hv1.1 | exact hv2.1 | exact hv7.1
    have hC4card : C4.card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h27]
      · simp [C.ne_of_adj hv2.2, h17]
      · simp [C.ne_of_adj hv1.2, h20.symm, C.ne_of_adj hv7.2]
    have hRcard : (U \ C4).card = 4 := by rw [card_sdiff_of_subset hC4sub, hUcard, hC4card]
    -- No edges between C4 and U \ C4 because every vertex in C4 already has 2 neighbors in C4!
    have hno_cross : ∀ u ∈ C4, ∀ w ∈ U \ C4, ¬ C.Adj u w := by
      intro u hu w hw hadj
      have hwU : w ∈ U := (mem_sdiff.mp hw).1
      have hwnot : w ∉ C4 := (mem_sdiff.mp hw).2
      simp only [C4, mem_insert, mem_singleton] at hu
      rcases hu with hcase0 | hcase1 | hcase2 | hcase3 <;> subst u
      · have : w ∈ nbrs C U v0 := mem_filter.mpr ⟨hwU, hadj⟩
        rw [hN0] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl <;> simp [C4] at hwnot
      · have : w ∈ (nbrs C U v1).erase v0 := mem_erase.mpr ⟨fun h => hwnot (h ▸ mem_insert_self _ _), mem_filter.mpr ⟨hwU, hadj⟩⟩
        rw [hN1, mem_singleton] at this; subst this; simp [C4] at hwnot
      · have : w ∈ (nbrs C U v2).erase v1 := mem_erase.mpr ⟨fun h => hwnot (by simp [C4, h]), mem_filter.mpr ⟨hwU, hadj⟩⟩
        rw [hN2, mem_singleton] at this; subst this; simp [C4] at hwnot
      · have hN7 : ({v0, v2} : Finset (Fin 17)) ⊆ nbrs C U v3 := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_filter.mpr ⟨hv0, hv7.2.symm⟩
          · exact mem_filter.mpr ⟨hv2.1, hv3.2.symm⟩
        have hN7eq : nbrs C U v3 = {v0, v2} := (Finset.eq_of_subset_of_card_le hN7 (by
          rw [← degIn, hreg v3 hv7.1, card_insert_of_notMem (by simp [h20.symm]), card_singleton])).symm
        have : w ∈ nbrs C U v3 := mem_filter.mpr ⟨hwU, hadj⟩
        rw [hN7eq] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl <;> simp [C4] at hwnot
    -- U \ C4 has 4 vertices >= 3 so by ramsey_3_2 it contains a non-adjacent pair {a, b}!
    have hnot2 := ramsey_3_2 htf (S := U \ C4) (by omega)
    unfold NoIndep at hnot2
    push Not at hnot2
    obtain ⟨I2, hI2sub, hI2card, hI2ind⟩ := hnot2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hI2card
    have haR : a ∈ U \ C4 := hI2sub (mem_insert_self a {b})
    have hbR : b ∈ U \ C4 := hI2sub (mem_insert_of_mem (mem_singleton_self b))
    have hnaab : ¬ C.Adj a b := hI2ind (mem_coe.mpr (mem_insert_self _ _)) (mem_coe.mpr (mem_insert_of_mem (mem_singleton_self _))) hab
    have hI4sub : ({v0, v2, a, b} : Finset (Fin 17)) ⊆ U := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hv0
      · exact hv2.1
      · exact (mem_sdiff.mp haR).1
      · exact (mem_sdiff.mp hbR).1
    have h0a : v0 ≠ a := fun h => (mem_sdiff.mp haR).2 (h ▸ mem_insert_self _ _)
    have h0b : v0 ≠ b := fun h => (mem_sdiff.mp hbR).2 (h ▸ mem_insert_self _ _)
    have h2a : v2 ≠ a := fun h => (mem_sdiff.mp haR).2 (by simp [C4, h])
    have h2b : v2 ≠ b := fun h => (mem_sdiff.mp hbR).2 (by simp [C4, h])
    have hI4card : ({v0, v2, a, b} : Finset (Fin 17)).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hab]
      · simp [h2a, h2b]
      · simp [h20.symm, h0a, h0b]
    apply hni {v0, v2, a, b} hI4sub hI4card
    intro x hx y hy hxy
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with hx1 | hx2 | hx3 | hx4 <;> rcases hy with hy1 | hy2 | hy3 | hy4 <;> subst x y
    · exact absurd rfl hxy
    · exact hna02
    · exact hno_cross v0 (by simp [C4]) a haR
    · exact hno_cross v0 (by simp [C4]) b hbR
    · exact fun h => hna02 h.symm
    · exact absurd rfl hxy
    · exact hno_cross v2 (by simp [C4]) a haR
    · exact hno_cross v2 (by simp [C4]) b hbR
    · exact fun h => hno_cross v0 (by simp [C4]) a haR h.symm
    · exact fun h => hno_cross v2 (by simp [C4]) a haR h.symm
    · exact absurd rfl hxy
    · exact hnaab
    · exact fun h => hno_cross v0 (by simp [C4]) b hbR h.symm
    · exact fun h => hno_cross v2 (by simp [C4]) b hbR h.symm
    · exact fun h => hnaab h.symm
    · exact absurd rfl hxy
  -- Case 2: v3 ≠ v7. Walk further: v4, v5, v6!
  · have hna13 : ¬ C.Adj v1 v3 := no_triangle htf hv2.2.symm hv3.2
    have hna03 : ¬ C.Adj v0 v3 := fun h => by
      have : v3 ∈ nbrs C U v0 := mem_filter.mpr ⟨hv3.1, h⟩
      rw [hN0] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact h31 rfl
      · exact h37 rfl
    -- Walk from v3 away from v2 to v4
    have hv2_in_N3 : v2 ∈ nbrs C U v3 := mem_filter.mpr ⟨hv2.1, hv3.2.symm⟩
    obtain ⟨v4, hN3⟩ := Finset.card_eq_one.mp (by rw [card_erase_of_mem hv2_in_N3, ← degIn, hreg v3 hv3.1] : ((nbrs C U v3).erase v2).card = 1)
    have hv4_mem := hN3 ▸ mem_singleton_self v4
    have h42 : v4 ≠ v2 := (mem_erase.mp hv4_mem).1
    have hv4 : v4 ∈ U ∧ C.Adj v3 v4 := mem_filter.mp (mem_erase.mp hv4_mem).2
    have h40 : v4 ≠ v0 := fun h => hna03 (h ▸ hv4.2.symm)
    have h41 : v4 ≠ v1 := fun h => hna13 (h ▸ hv4.2.symm)
    have h43 : v4 ≠ v3 := (C.ne_of_adj hv4.2).symm
    -- Cannot have v4 = v7 (would make a 5-cycle component, leaving 3 vertices of deg 2 = triangle!)
    have h47 : v4 ≠ v7 := by
      intro heq; subst heq
      set C5 : Finset (Fin 17) := {v0, v1, v2, v3, v4}
      have hC5sub : C5 ⊆ U := by
        intro z hz; simp only [C5, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact hv0
        · exact hv1.1
        · exact hv2.1
        · exact hv3.1
        · exact hv4.1
      have hC5card : C5.card = 5 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [h43.symm]
        · simp [C.ne_of_adj hv3.2, h42.symm]
        · simp [C.ne_of_adj hv2.2, h31.symm, h41.symm]
        · simp [C.ne_of_adj hv1.2, h20.symm, h30.symm, h40.symm]
      have hRcard : (U \ C5).card = 3 := by rw [card_sdiff_of_subset hC5sub, hUcard, hC5card]
      -- Every vertex in C5 has both its U-neighbors inside C5
      have hno_cross : ∀ u ∈ C5, ∀ w ∈ U \ C5, ¬ C.Adj u w := by
        intro u hu w hw hadj
        have hwU : w ∈ U := (mem_sdiff.mp hw).1
        have hwnot : w ∉ C5 := (mem_sdiff.mp hw).2
        simp only [C5, mem_insert, mem_singleton] at hu
        rcases hu with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 <;> subst u
        · have : w ∈ nbrs C U v0 := mem_filter.mpr ⟨hwU, hadj⟩
          rw [hN0] at this; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl <;> simp [C5] at hwnot
        · have : w ∈ (nbrs C U v1).erase v0 := mem_erase.mpr ⟨fun h => hwnot (by simp [C5, h]), mem_filter.mpr ⟨hwU, hadj⟩⟩
          rw [hN1, mem_singleton] at this; subst this; simp [C5] at hwnot
        · have : w ∈ (nbrs C U v2).erase v1 := mem_erase.mpr ⟨fun h => hwnot (by simp [C5, h]), mem_filter.mpr ⟨hwU, hadj⟩⟩
          rw [hN2, mem_singleton] at this; subst this; simp [C5] at hwnot
        · have : w ∈ (nbrs C U v3).erase v2 := mem_erase.mpr ⟨fun h => hwnot (by simp [C5, h]), mem_filter.mpr ⟨hwU, hadj⟩⟩
          rw [hN3, mem_singleton] at this; subst this; simp [C5] at hwnot
        · have hN4 : ({v0, v3} : Finset (Fin 17)) ⊆ nbrs C U v4 := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_filter.mpr ⟨hv0, hv7.2.symm⟩
            · exact mem_filter.mpr ⟨hv3.1, hv4.2.symm⟩
          have hN4eq : nbrs C U v4 = {v0, v3} := (Finset.eq_of_subset_of_card_le hN4 (by
            rw [← degIn, hreg v4 hv4.1, card_insert_of_notMem (by simp [h30.symm]), card_singleton])).symm
          have : w ∈ nbrs C U v4 := mem_filter.mpr ⟨hwU, hadj⟩
          rw [hN4eq] at this; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl <;> simp [C5] at hwnot
      -- So every vertex in U \ C5 has deg 2 inside U \ C5 (3 vertices, 2-regular -> triangle!)
      have h2eR : twoEdges C (U \ C5) = 6 := by
        unfold twoEdges
        calc ∑ w ∈ U \ C5, degIn C (U \ C5) w = ∑ _w ∈ U \ C5, 2 := by
              refine Finset.sum_congr rfl fun w hw => ?_
              have heq : nbrs C (U \ C5) w = nbrs C U w := by
                ext z; simp only [nbrs, mem_filter, mem_sdiff]
                exact ⟨fun ⟨⟨hzU, _⟩, hadj⟩ => ⟨hzU, hadj⟩,
                  fun ⟨hzU, hadj⟩ => ⟨⟨hzU, fun hzC5 => hno_cross z hzC5 w hw hadj.symm⟩, hadj⟩⟩
              rw [degIn, heq, ← degIn, hreg w (mem_sdiff.mp hw).1]
          _ = 6 := by simp [hRcard]
      have hm := mantel_twoEdges htf (U \ C5)
      rw [hRcard, h2eR] at hm; omega
    -- Now walk from v4 away from v3 to v5, and from v7 away from v0 to v6!
    have hv3_in_N4 : v3 ∈ nbrs C U v4 := mem_filter.mpr ⟨hv3.1, hv4.2.symm⟩
    obtain ⟨v5, hN4⟩ := Finset.card_eq_one.mp (by rw [card_erase_of_mem hv3_in_N4, ← degIn, hreg v4 hv4.1] : ((nbrs C U v4).erase v3).card = 1)
    have hv5_mem := hN4 ▸ mem_singleton_self v5
    have h53 : v5 ≠ v3 := (mem_erase.mp hv5_mem).1
    have hv5 : v5 ∈ U ∧ C.Adj v4 v5 := mem_filter.mp (mem_erase.mp hv5_mem).2
    have h54 : v5 ≠ v4 := (C.ne_of_adj hv5.2).symm
    have hna04 : ¬ C.Adj v0 v4 := fun h => by
      have : v4 ∈ nbrs C U v0 := mem_filter.mpr ⟨hv4.1, h⟩
      rw [hN0] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact h41 rfl
      · exact h47 rfl
    have hna14 : ¬ C.Adj v1 v4 := fun h => by
      have : v4 ∈ (nbrs C U v1).erase v0 := mem_erase.mpr ⟨h40, mem_filter.mpr ⟨hv4.1, h⟩⟩
      rw [hN1, mem_singleton] at this; exact h42 this
    have hna24 : ¬ C.Adj v2 v4 := no_triangle htf hv3.2.symm hv4.2
    -- Note v5 ≠ v0, v1, v2 (since v0, v1, v2 already have 2 neighbors among {v0,v1,v2,v3,v7} and v4 is none of them!)
    have h50 : v5 ≠ v0 := fun h => hna04 (h ▸ hv5.2.symm)
    have h51 : v5 ≠ v1 := fun h => hna14 (h ▸ hv5.2.symm)
    have h52 : v5 ≠ v2 := fun h => hna24 (h ▸ hv5.2.symm)
    -- Cannot have v5 = v7 (would make a 6-cycle component, leaving 2 vertices of deg 2: Mantel 2*4 <= 4 fails!)
    have h57 : v5 ≠ v7 := by
      intro heq; subst heq
      set C6 : Finset (Fin 17) := {v0, v1, v2, v3, v4, v5}
      have hC6sub : C6 ⊆ U := by
        intro z hz; simp only [C6, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hv0
        · exact hv1.1
        · exact hv2.1
        · exact hv3.1
        · exact hv4.1
        · exact hv5.1
      have hC6card : C6.card = 6 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
            card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [h54.symm]
        · simp [h43.symm, h53.symm]
        · simp [C.ne_of_adj hv3.2, h42.symm, h52.symm]
        · simp [C.ne_of_adj hv2.2, h31.symm, h41.symm, h51.symm]
        · simp [C.ne_of_adj hv1.2, h20.symm, h30.symm, h40.symm, h50.symm]
      have hRcard : (U \ C6).card = 2 := by rw [card_sdiff_of_subset hC6sub, hUcard, hC6card]
      have hno_cross : ∀ u ∈ C6, ∀ w ∈ U \ C6, ¬ C.Adj u w := by
        intro u hu w hw hadj
        have hwU : w ∈ U := (mem_sdiff.mp hw).1
        have hwnot : w ∉ C6 := (mem_sdiff.mp hw).2
        simp only [C6, mem_insert, mem_singleton] at hu
        rcases hu with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 <;> subst u
        · have : w ∈ nbrs C U v0 := mem_filter.mpr ⟨hwU, hadj⟩
          rw [hN0] at this; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl <;> simp [C6] at hwnot
        · have : w ∈ (nbrs C U v1).erase v0 := mem_erase.mpr ⟨fun h => hwnot (by simp [C6, h]), mem_filter.mpr ⟨hwU, hadj⟩⟩
          rw [hN1, mem_singleton] at this; subst this; simp [C6] at hwnot
        · have : w ∈ (nbrs C U v2).erase v1 := mem_erase.mpr ⟨fun h => hwnot (by simp [C6, h]), mem_filter.mpr ⟨hwU, hadj⟩⟩
          rw [hN2, mem_singleton] at this; subst this; simp [C6] at hwnot
        · have : w ∈ (nbrs C U v3).erase v2 := mem_erase.mpr ⟨fun h => hwnot (by simp [C6, h]), mem_filter.mpr ⟨hwU, hadj⟩⟩
          rw [hN3, mem_singleton] at this; subst this; simp [C6] at hwnot
        · have : w ∈ (nbrs C U v4).erase v3 := mem_erase.mpr ⟨fun h => hwnot (by simp [C6, h]), mem_filter.mpr ⟨hwU, hadj⟩⟩
          rw [hN4, mem_singleton] at this; subst this; simp [C6] at hwnot
        · have hN5 : ({v0, v4} : Finset (Fin 17)) ⊆ nbrs C U v5 := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_filter.mpr ⟨hv0, hv7.2.symm⟩
            · exact mem_filter.mpr ⟨hv4.1, hv5.2.symm⟩
          have hN5eq : nbrs C U v5 = {v0, v4} := (Finset.eq_of_subset_of_card_le hN5 (by
            rw [← degIn, hreg v5 hv5.1, card_insert_of_notMem (by simp [h40.symm]), card_singleton])).symm
          have : w ∈ nbrs C U v5 := mem_filter.mpr ⟨hwU, hadj⟩
          rw [hN5eq] at this; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl <;> simp [C6] at hwnot
      have h2eR : twoEdges C (U \ C6) = 4 := by
        unfold twoEdges
        calc ∑ w ∈ U \ C6, degIn C (U \ C6) w = ∑ _w ∈ U \ C6, 2 := by
              refine Finset.sum_congr rfl fun w hw => ?_
              have heq : nbrs C (U \ C6) w = nbrs C U w := by
                ext z; simp only [nbrs, mem_filter, mem_sdiff]
                exact ⟨fun ⟨⟨hzU, _⟩, hadj⟩ => ⟨hzU, hadj⟩,
                  fun ⟨hzU, hadj⟩ => ⟨⟨hzU, fun hzC6 => hno_cross z hzC6 w hw hadj.symm⟩, hadj⟩⟩
              rw [degIn, heq, ← degIn, hreg w (mem_sdiff.mp hw).1]
          _ = 4 := by simp [hRcard]
      have hm := mantel_twoEdges htf (U \ C6)
      rw [hRcard, h2eR] at hm; omega
    -- Now {v0, v1, v2, v3, v4, v5, v7} are 7 distinct vertices, and v6 is the 8th!
    -- Even simpler: {v0, v2, v4, v6} is an independent set of size 4!
    have h7sub : ({v0, v1, v2, v3, v4, v5, v7} : Finset (Fin 17)) ⊆ U := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hv0
      · exact hv1.1
      · exact hv2.1
      · exact hv3.1
      · exact hv4.1
      · exact hv5.1
      · exact hv7.1
    have h7card : ({v0, v1, v2, v3, v4, v5, v7} : Finset (Fin 17)).card = 7 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
          card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h57]
      · simp [h54.symm, h47]
      · simp [h43.symm, h53.symm, h37]
      · simp [C.ne_of_adj hv3.2, h42.symm, h52.symm, h27]
      · simp [C.ne_of_adj hv2.2, h31.symm, h41.symm, h51.symm, h17]
      · simp [C.ne_of_adj hv1.2, h20.symm, h30.symm, h40.symm, h50.symm, C.ne_of_adj hv7.2]
    have hrem1 : (U \ {v0, v1, v2, v3, v4, v5, v7}).card = 1 := by
      rw [card_sdiff_of_subset h7sub, hUcard, h7card]
    obtain ⟨v6, hv6eq⟩ := Finset.card_eq_one.mp hrem1
    have hv6U : v6 ∈ U := (mem_sdiff.mp (hv6eq ▸ mem_singleton_self v6)).1
    have hv6not : v6 ∉ ({v0, v1, v2, v3, v4, v5, v7} : Finset (Fin 17)) :=
      (mem_sdiff.mp (hv6eq ▸ mem_singleton_self v6)).2
    have hna06 : ¬ C.Adj v0 v6 := fun h => by
      have : v6 ∈ nbrs C U v0 := mem_filter.mpr ⟨hv6U, h⟩
      rw [hN0] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> simp at hv6not
    have hna26 : ¬ C.Adj v2 v6 := fun h => by
      have : v6 ∈ (nbrs C U v2).erase v1 :=
        mem_erase.mpr ⟨fun heq => hv6not (by simp [heq]), mem_filter.mpr ⟨hv6U, h⟩⟩
      rw [hN2, mem_singleton] at this; subst this; simp at hv6not
    have hna46 : ¬ C.Adj v4 v6 := fun h => by
      have : v6 ∈ (nbrs C U v4).erase v3 :=
        mem_erase.mpr ⟨fun heq => hv6not (by simp [heq]), mem_filter.mpr ⟨hv6U, h⟩⟩
      rw [hN4, mem_singleton] at this; subst this; simp at hv6not
    have h60 : v6 ≠ v0 := fun h => hv6not (by simp [h])
    have h62 : v6 ≠ v2 := fun h => hv6not (by simp [h])
    have h64 : v6 ≠ v4 := fun h => hv6not (by simp [h])
    have hI4sub : ({v0, v2, v4, v6} : Finset (Fin 17)) ⊆ U := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> first | exact hv0 | exact hv2.1 | exact hv4.1 | exact hv6U
    have hI4card : ({v0, v2, v4, v6} : Finset (Fin 17)).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h64.symm]
      · simp [h42.symm, h62.symm]
      · simp [h20.symm, h40.symm, h60.symm]
    apply hni {v0, v2, v4, v6} hI4sub hI4card
    intro x hx y hy hxy
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with hx1 | hx2 | hx3 | hx4 <;> rcases hy with hy1 | hy2 | hy3 | hy4 <;> subst x y
    · exact absurd rfl hxy
    · exact hna02
    · exact hna04
    · exact hna06
    · exact fun h => hna02 h.symm
    · exact absurd rfl hxy
    · exact hna24
    · exact hna26
    · exact fun h => hna04 h.symm
    · exact fun h => hna24 h.symm
    · exact absurd rfl hxy
    · exact hna46
    · exact fun h => hna06 h.symm
    · exact fun h => hna26 h.symm
    · exact fun h => hna46 h.symm
    · exact absurd rfl hxy

lemma embed_from_8_edges_le_10 {C : SimpleGraph (Fin 17)} (htf : C.CliqueFree 3)
    {x y : Fin 17} (hxy_ne : x ≠ y) (hxy_na : ¬ C.Adj x y)
    {U : Finset (Fin 17)} (hUcard : U.card = 8)
    (hxU : x ∉ U) (hyU : y ∉ U)
    (hxna : ∀ u ∈ U, ¬ C.Adj x u) (hyna : ∀ u ∈ U, ¬ C.Adj y u)
    (hni : NoIndep C U 4) (he : twoEdges C U ≤ 20) :
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j) := by
  have hdeg_le : ∀ u ∈ U, degIn C U u ≤ 3 := fun u _ => degIn_le_of_noIndep htf hni u
  have hdeg_ge : ∀ u ∈ U, 2 ≤ degIn C U u := fun u hu => by
    have := degIn_ge_of_noIndep3 htf hni hu; omega
  set D2 : Finset (Fin 17) := U.filter (fun u => degIn C U u = 2)
  set D3 : Finset (Fin 17) := U.filter (fun u => degIn C U u = 3)
  have hpart : D2.card + D3.card = 8 := by
    have hdisj : Disjoint D2 D3 := by
      rw [Finset.disjoint_left]; intro u h2 h3
      have := (mem_filter.mp h2).2; have := (mem_filter.mp h3).2; omega
    have hunion : D2 ∪ D3 = U := by
      ext u; simp only [D2, D3, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu; have h1 := hdeg_ge u hu; have h2 := hdeg_le u hu
        have : degIn C U u = 2 ∨ degIn C U u = 3 := by omega
        rcases this with h | h; exact Or.inl ⟨hu, h⟩; exact Or.inr ⟨hu, h⟩
    rw [← card_union_of_disjoint hdisj, hunion, hUcard]
  have hsum : 2 * D2.card + 3 * D3.card = twoEdges C U := by
    unfold twoEdges
    have hdisj : Disjoint D2 D3 := by
      rw [Finset.disjoint_left]; intro u h2 h3
      have := (mem_filter.mp h2).2; have := (mem_filter.mp h3).2; omega
    have hunion : D2 ∪ D3 = U := by
      ext u; simp only [D2, D3, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu; have h1 := hdeg_ge u hu; have h2 := hdeg_le u hu
        have : degIn C U u = 2 ∨ degIn C U u = 3 := by omega
        rcases this with h | h; exact Or.inl ⟨hu, h⟩; exact Or.inr ⟨hu, h⟩
    have s2 : ∑ u ∈ D2, degIn C U u = 2 * D2.card := by
      rw [Finset.sum_congr rfl fun u hu => (mem_filter.mp hu).2]; simp; ring
    have s3 : ∑ u ∈ D3, degIn C U u = 3 * D3.card := by
      rw [Finset.sum_congr rfl fun u hu => (mem_filter.mp hu).2]; simp; ring
    calc 2 * D2.card + 3 * D3.card
        = ∑ u ∈ D2, degIn C U u + ∑ u ∈ D3, degIn C U u := by rw [s2, s3]
      _ = ∑ u ∈ D2 ∪ D3, degIn C U u := (sum_union hdisj).symm
      _ = twoEdges C U := by rw [hunion]; rfl
  have hD3_pos : 0 < D3.card := by
    by_contra h0
    have hD30 : D3.card = 0 := by omega
    have hreg : ∀ u ∈ U, degIn C U u = 2 := by
      intro u hu
      have h1 := hdeg_ge u hu; have h2 := hdeg_le u hu
      by_contra hne2
      have : u ∈ D3 := mem_filter.mpr ⟨hu, by omega⟩
      have : 0 < D3.card := Finset.card_pos.mpr ⟨u, this⟩
      omega
    exact two_reg_8_has_indep4 htf hUcard hreg hni
  have hD3_le : D3.card ≤ 4 := by omega
  -- Some v0 in D3 is adjacent to some a in D2!
  have hex_cross : ∃ v0 ∈ D3, ∃ a ∈ D2, C.Adj v0 a := by
    by_contra hno
    push Not at hno
    -- Then every v in D3 has all 3 neighbors inside D3!
    have h2eD3 : twoEdges C D3 = 3 * D3.card := by
      unfold twoEdges
      have h1 : ∀ v ∈ D3, degIn C D3 v = 3 := by
        intro v hv
        have heq : nbrs C D3 v = nbrs C U v := by
          ext w; simp only [nbrs, mem_filter]
          constructor
          · rintro ⟨hw3, hadj⟩; exact ⟨(mem_filter.mp hw3).1, hadj⟩
          · rintro ⟨hwU, hadj⟩
            refine ⟨mem_filter.mpr ⟨hwU, ?_⟩, hadj⟩
            have h1 := hdeg_ge w hwU; have h2 := hdeg_le w hwU
            by_contra hne3
            exact hno v hv w (mem_filter.mpr ⟨hwU, by omega⟩) hadj
        rw [degIn, heq, ← degIn, (mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl h1]; simp; ring
    have hm := mantel_twoEdges htf D3
    rw [h2eD3] at hm
    -- 6 * D3.card <= D3.card ^ 2 with 1 <= D3.card <= 4: impossible!
    nlinarith
  obtain ⟨v0, hv0D3, a, haD2, hv0a⟩ := hex_cross
  have hv0U : v0 ∈ U := (mem_filter.mp hv0D3).1
  have hv0deg : degIn C U v0 = 3 := (mem_filter.mp hv0D3).2
  have haU : a ∈ U := (mem_filter.mp haD2).1
  have hadeg : degIn C U a = 2 := (mem_filter.mp haD2).2
  have hav0 : a ≠ v0 := (C.ne_of_adj hv0a).symm
  set S : Finset (Fin 17) := U.erase v0
  have hScard : S.card = 7 := by rw [card_erase_of_mem hv0U, hUcard]
  have h2eS : twoEdges C S ≤ 14 := by
    dsimp [S]; have := twoEdges_erase C hv0U; omega
  have haS : a ∈ S := mem_erase.mpr ⟨hav0, haU⟩
  have hdaS : degIn C S a ≤ 1 := by
    have h1 := degIn_insert_of_notMem C (S := S) (x := v0) (u := a) (notMem_erase v0 U)
    rw [insert_erase hv0U] at h1
    simp [hv0a.symm] at h1
    omega
  exact embed_from_7_with_deg1 htf hxy_ne hxy_na hScard
    (fun h => hxU (erase_subset _ _ h)) (fun h => hyU (erase_subset _ _ h))
    (fun u hu => hxna u (erase_subset _ _ hu)) (fun u hu => hyna u (erase_subset _ _ hu))
    (noIndep_subset hni (erase_subset _ _)) h2eS haS hdaS

-- Part 3: The C_7 escape lemma (11 vertices, 17 edges, y of deg 3 with U(y) 2-regular)

lemma two_reg_7_is_c7 {C : SimpleGraph (Fin 17)} (htf : C.CliqueFree 3)
    {U : Finset (Fin 17)} (hcard : U.card = 7)
    (hreg : ∀ u ∈ U, degIn C U u = 2) :
    ∃ (c : Fin 7 → Fin 17), Function.Injective c ∧
      (∀ i, c i ∈ U) ∧
      (∀ i j : Fin 7, C.Adj (c i) (c j) ↔
        (i.val + 1) % 7 = j.val ∨ (j.val + 1) % 7 = i.val) := by
  have hne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0⟩ := hne
  obtain ⟨v1, v6, h16, hN0⟩ := Finset.card_eq_two.mp (hreg v0 hv0)
  have hv1 : v1 ∈ U ∧ C.Adj v0 v1 := mem_nbrs.mp (hN0 ▸ mem_insert_self v1 {v6})
  have hv6 : v6 ∈ U ∧ C.Adj v0 v6 := mem_nbrs.mp (hN0 ▸ mem_insert_of_mem (mem_singleton_self v6))
  have hna16 : ¬ C.Adj v1 v6 := no_triangle htf hv1.2 hv6.2
  -- Walk v1 -> v2
  have hv0_N1 : v0 ∈ nbrs C U v1 := mem_filter.mpr ⟨hv0, hv1.2.symm⟩
  obtain ⟨v2, hN1⟩ := Finset.card_eq_one.mp (by rw [card_erase_of_mem hv0_N1, ← degIn, hreg v1 hv1.1] : ((nbrs C U v1).erase v0).card = 1)
  have hv2m := hN1 ▸ mem_singleton_self v2
  have h20 : v2 ≠ v0 := (mem_erase.mp hv2m).1
  have hv2 : v2 ∈ U ∧ C.Adj v1 v2 := mem_filter.mp (mem_erase.mp hv2m).2
  have h26 : v2 ≠ v6 := fun h => hna16 (h ▸ hv2.2)
  have hna02 : ¬ C.Adj v0 v2 := no_triangle htf hv1.2.symm hv2.2
  -- Walk v2 -> v3
  have hv1_N2 : v1 ∈ nbrs C U v2 := mem_filter.mpr ⟨hv1.1, hv2.2.symm⟩
  obtain ⟨v3, hN2⟩ := Finset.card_eq_one.mp (by rw [card_erase_of_mem hv1_N2, ← degIn, hreg v2 hv2.1] : ((nbrs C U v2).erase v1).card = 1)
  have hv3m := hN2 ▸ mem_singleton_self v3
  have h31 : v3 ≠ v1 := (mem_erase.mp hv3m).1
  have hv3 : v3 ∈ U ∧ C.Adj v2 v3 := mem_filter.mp (mem_erase.mp hv3m).2
  have h30 : v3 ≠ v0 := fun h => hna02 (h ▸ hv3.2.symm)
  have hna13 : ¬ C.Adj v1 v3 := no_triangle htf hv2.2.symm hv3.2
  -- v3 ≠ v6 (else 4-cycle leaving 3 vertices of deg 2 -> triangle!)
  have h36 : v3 ≠ v6 := by
    intro heq; subst heq
    set C4 : Finset (Fin 17) := {v0, v1, v2, v3}
    have hsub : C4 ⊆ U := by
      intro z hz; simp only [C4, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> first | exact hv0 | exact hv1.1 | exact hv2.1 | exact hv6.1
    have h4c : C4.card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h26]
      · simp [C.ne_of_adj hv2.2, h16]
      · simp [C.ne_of_adj hv1.2, h20.symm, C.ne_of_adj hv6.2]
    have hRc : (U \ C4).card = 3 := by rw [card_sdiff_of_subset hsub, hcard, h4c]
    have hnc : ∀ u ∈ C4, ∀ w ∈ U \ C4, ¬ C.Adj u w := by
      intro u hu w hw hadj
      have hwU := (mem_sdiff.mp hw).1; have hwnot := (mem_sdiff.mp hw).2
      simp only [C4, mem_insert, mem_singleton] at hu
      rcases hu with hcase0 | hcase1 | hcase2 | hcase3 <;> subst u
      · have : w ∈ nbrs C U v0 := mem_filter.mpr ⟨hwU, hadj⟩
        rw [hN0] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl <;> simp [C4] at hwnot
      · have : w ∈ (nbrs C U v1).erase v0 := mem_erase.mpr ⟨fun h => hwnot (by simp [C4, h]), mem_filter.mpr ⟨hwU, hadj⟩⟩
        rw [hN1, mem_singleton] at this; subst this; simp [C4] at hwnot
      · have : w ∈ (nbrs C U v2).erase v1 := mem_erase.mpr ⟨fun h => hwnot (by simp [C4, h]), mem_filter.mpr ⟨hwU, hadj⟩⟩
        rw [hN2, mem_singleton] at this; subst this; simp [C4] at hwnot
      · have hN6 : ({v0, v2} : Finset (Fin 17)) ⊆ nbrs C U v3 := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_filter.mpr ⟨hv0, hv6.2.symm⟩
          · exact mem_filter.mpr ⟨hv2.1, hv3.2.symm⟩
        have hN6eq : nbrs C U v3 = {v0, v2} := (Finset.eq_of_subset_of_card_le hN6 (by
          rw [← degIn, hreg v3 hv6.1, card_insert_of_notMem (by simp [h20.symm]), card_singleton])).symm
        have : w ∈ nbrs C U v3 := mem_filter.mpr ⟨hwU, hadj⟩
        rw [hN6eq] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl <;> simp [C4] at hwnot
    have h2eR : twoEdges C (U \ C4) = 6 := by
      unfold twoEdges
      calc ∑ w ∈ U \ C4, degIn C (U \ C4) w = ∑ _w ∈ U \ C4, 2 := by
            refine Finset.sum_congr rfl fun w hw => ?_
            have heq : nbrs C (U \ C4) w = nbrs C U w := by
              ext z; simp only [nbrs, mem_filter, mem_sdiff]
              exact ⟨fun ⟨⟨hzU, _⟩, hadj⟩ => ⟨hzU, hadj⟩,
                fun ⟨hzU, hadj⟩ => ⟨⟨hzU, fun hzC => hnc z hzC w hw hadj.symm⟩, hadj⟩⟩
            rw [degIn, heq, ← degIn, hreg w (mem_sdiff.mp hw).1]
        _ = 6 := by simp [hRc]
    have hm := mantel_twoEdges htf (U \ C4)
    rw [hRc, h2eR] at hm; omega
  have hna03 : ¬ C.Adj v0 v3 := fun h => by
    have : v3 ∈ nbrs C U v0 := mem_filter.mpr ⟨hv3.1, h⟩
    rw [hN0] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · exact h31 rfl
    · exact h36 rfl
  -- Walk v3 -> v4
  have hv2_N3 : v2 ∈ nbrs C U v3 := mem_filter.mpr ⟨hv2.1, hv3.2.symm⟩
  obtain ⟨v4, hN3⟩ := Finset.card_eq_one.mp (by rw [card_erase_of_mem hv2_N3, ← degIn, hreg v3 hv3.1] : ((nbrs C U v3).erase v2).card = 1)
  have hv4m := hN3 ▸ mem_singleton_self v4
  have h42 : v4 ≠ v2 := (mem_erase.mp hv4m).1
  have hv4 : v4 ∈ U ∧ C.Adj v3 v4 := mem_filter.mp (mem_erase.mp hv4m).2
  have h40 : v4 ≠ v0 := fun h => hna03 (h ▸ hv4.2.symm)
  have h41 : v4 ≠ v1 := fun h => hna13 (h ▸ hv4.2.symm)
  have h43 : v4 ≠ v3 := (C.ne_of_adj hv4.2).symm
  -- v4 ≠ v6 (else 5-cycle leaving 2 vertices of deg 2: impossible!)
  have h46 : v4 ≠ v6 := by
    intro heq; subst heq
    set C5 : Finset (Fin 17) := {v0, v1, v2, v3, v4}
    have hsub : C5 ⊆ U := by
      intro z hz; simp only [C5, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact hv0
      · exact hv1.1
      · exact hv2.1
      · exact hv3.1
      · exact hv4.1
    have h5c : C5.card = 5 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h43.symm]
      · simp [C.ne_of_adj hv3.2, h42.symm]
      · simp [C.ne_of_adj hv2.2, h31.symm, h41.symm]
      · simp [C.ne_of_adj hv1.2, h20.symm, h30.symm, h40.symm]
    have hRc : (U \ C5).card = 2 := by rw [card_sdiff_of_subset hsub, hcard, h5c]
    have hnc : ∀ u ∈ C5, ∀ w ∈ U \ C5, ¬ C.Adj u w := by
      intro u hu w hw hadj
      have hwU := (mem_sdiff.mp hw).1; have hwnot := (mem_sdiff.mp hw).2
      simp only [C5, mem_insert, mem_singleton] at hu
      rcases hu with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 <;> subst u
      · have : w ∈ nbrs C U v0 := mem_filter.mpr ⟨hwU, hadj⟩
        rw [hN0] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl <;> simp [C5] at hwnot
      · have : w ∈ (nbrs C U v1).erase v0 := mem_erase.mpr ⟨fun h => hwnot (by simp [C5, h]), mem_filter.mpr ⟨hwU, hadj⟩⟩
        rw [hN1, mem_singleton] at this; subst this; simp [C5] at hwnot
      · have : w ∈ (nbrs C U v2).erase v1 := mem_erase.mpr ⟨fun h => hwnot (by simp [C5, h]), mem_filter.mpr ⟨hwU, hadj⟩⟩
        rw [hN2, mem_singleton] at this; subst this; simp [C5] at hwnot
      · have : w ∈ (nbrs C U v3).erase v2 := mem_erase.mpr ⟨fun h => hwnot (by simp [C5, h]), mem_filter.mpr ⟨hwU, hadj⟩⟩
        rw [hN3, mem_singleton] at this; subst this; simp [C5] at hwnot
      · have hN6 : ({v0, v3} : Finset (Fin 17)) ⊆ nbrs C U v4 := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_filter.mpr ⟨hv0, hv6.2.symm⟩
          · exact mem_filter.mpr ⟨hv3.1, hv4.2.symm⟩
        have hN6eq : nbrs C U v4 = {v0, v3} := (Finset.eq_of_subset_of_card_le hN6 (by
          rw [← degIn, hreg v4 hv4.1, card_insert_of_notMem (by simp [h30.symm]), card_singleton])).symm
        have : w ∈ nbrs C U v4 := mem_filter.mpr ⟨hwU, hadj⟩
        rw [hN6eq] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl <;> simp [C5] at hwnot
    have h2eR : twoEdges C (U \ C5) = 4 := by
      unfold twoEdges
      calc ∑ w ∈ U \ C5, degIn C (U \ C5) w = ∑ _w ∈ U \ C5, 2 := by
            refine Finset.sum_congr rfl fun w hw => ?_
            have heq : nbrs C (U \ C5) w = nbrs C U w := by
              ext z; simp only [nbrs, mem_filter, mem_sdiff]
              exact ⟨fun ⟨⟨hzU, _⟩, hadj⟩ => ⟨hzU, hadj⟩,
                fun ⟨hzU, hadj⟩ => ⟨⟨hzU, fun hzC => hnc z hzC w hw hadj.symm⟩, hadj⟩⟩
            rw [degIn, heq, ← degIn, hreg w (mem_sdiff.mp hw).1]
        _ = 4 := by simp [hRc]
    have hm := mantel_twoEdges htf (U \ C5)
    rw [hRc, h2eR] at hm; omega
  have hna04 : ¬ C.Adj v0 v4 := fun h => by
    have : v4 ∈ nbrs C U v0 := mem_filter.mpr ⟨hv4.1, h⟩
    rw [hN0] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · exact h41 rfl
    · exact h46 rfl
  have hna14 : ¬ C.Adj v1 v4 := fun h => by
    have : v4 ∈ (nbrs C U v1).erase v0 := mem_erase.mpr ⟨h40, mem_filter.mpr ⟨hv4.1, h⟩⟩
    rw [hN1, mem_singleton] at this; exact h42 this
  have hna24 : ¬ C.Adj v2 v4 := no_triangle htf hv3.2.symm hv4.2
  -- Walk v4 -> v5
  have hv3_N4 : v3 ∈ nbrs C U v4 := mem_filter.mpr ⟨hv3.1, hv4.2.symm⟩
  obtain ⟨v5, hN4⟩ := Finset.card_eq_one.mp (by rw [card_erase_of_mem hv3_N4, ← degIn, hreg v4 hv4.1] : ((nbrs C U v4).erase v3).card = 1)
  have hv5m := hN4 ▸ mem_singleton_self v5
  have h53 : v5 ≠ v3 := (mem_erase.mp hv5m).1
  have hv5 : v5 ∈ U ∧ C.Adj v4 v5 := mem_filter.mp (mem_erase.mp hv5m).2
  have h54 : v5 ≠ v4 := (C.ne_of_adj hv5.2).symm
  have h50 : v5 ≠ v0 := fun h => hna04 (h ▸ hv5.2.symm)
  have h51 : v5 ≠ v1 := fun h => hna14 (h ▸ hv5.2.symm)
  have h52 : v5 ≠ v2 := fun h => hna24 (h ▸ hv5.2.symm)
  -- v5 ≠ v6 (else 6-cycle leaving 1 vertex of deg 2: impossible!)
  have h56 : v5 ≠ v6 := by
    intro heq; subst heq
    set C6 : Finset (Fin 17) := {v0, v1, v2, v3, v4, v5}
    have hsub : C6 ⊆ U := by
      intro z hz; simp only [C6, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hv0
      · exact hv1.1
      · exact hv2.1
      · exact hv3.1
      · exact hv4.1
      · exact hv5.1
    have h6c : C6.card = 6 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
          card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h54.symm]
      · simp [h43.symm, h53.symm]
      · simp [C.ne_of_adj hv3.2, h42.symm, h52.symm]
      · simp [C.ne_of_adj hv2.2, h31.symm, h41.symm, h51.symm]
      · simp [C.ne_of_adj hv1.2, h20.symm, h30.symm, h40.symm, h50.symm]
    have hRc : (U \ C6).card = 1 := by rw [card_sdiff_of_subset hsub, hcard, h6c]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hRc
    have hwU := (mem_sdiff.mp (hw ▸ mem_singleton_self w)).1
    have hwnot := (mem_sdiff.mp (hw ▸ mem_singleton_self w)).2
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [← degIn, hreg w hwU]; omega : 0 < (nbrs C U w).card)
    have hzU := (mem_filter.mp hz).1; have hwz := (mem_filter.mp hz).2
    have hzw_ne : z ≠ w := (C.ne_of_adj hwz).symm
    have hzC6 : z ∈ C6 := by
      by_contra hznot
      have : z ∈ U \ C6 := mem_sdiff.mpr ⟨hzU, hznot⟩
      rw [hw, mem_singleton] at this; exact hzw_ne this
    simp only [C6, mem_insert, mem_singleton] at hzC6
    rcases hzC6 with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 <;> subst z
    · have : w ∈ nbrs C U v0 := mem_filter.mpr ⟨hwU, hwz.symm⟩
      rw [hN0] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> simp [C6] at hwnot
    · have : w ∈ (nbrs C U v1).erase v0 := mem_erase.mpr ⟨fun h => hwnot (by simp [C6, h]), mem_filter.mpr ⟨hwU, hwz.symm⟩⟩
      rw [hN1, mem_singleton] at this; subst this; simp [C6] at hwnot
    · have : w ∈ (nbrs C U v2).erase v1 := mem_erase.mpr ⟨fun h => hwnot (by simp [C6, h]), mem_filter.mpr ⟨hwU, hwz.symm⟩⟩
      rw [hN2, mem_singleton] at this; subst this; simp [C6] at hwnot
    · have : w ∈ (nbrs C U v3).erase v2 := mem_erase.mpr ⟨fun h => hwnot (by simp [C6, h]), mem_filter.mpr ⟨hwU, hwz.symm⟩⟩
      rw [hN3, mem_singleton] at this; subst this; simp [C6] at hwnot
    · have : w ∈ (nbrs C U v4).erase v3 := mem_erase.mpr ⟨fun h => hwnot (by simp [C6, h]), mem_filter.mpr ⟨hwU, hwz.symm⟩⟩
      rw [hN4, mem_singleton] at this; subst this; simp [C6] at hwnot
    · have hN5 : ({v0, v4} : Finset (Fin 17)) ⊆ nbrs C U v5 := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_filter.mpr ⟨hv0, hv6.2.symm⟩
        · exact mem_filter.mpr ⟨hv4.1, hv5.2.symm⟩
      have hN5eq : nbrs C U v5 = {v0, v4} := (Finset.eq_of_subset_of_card_le hN5 (by
        rw [← degIn, hreg v5 hv5.1, card_insert_of_notMem (by simp [h40.symm]), card_singleton])).symm
      have : w ∈ nbrs C U v5 := mem_filter.mpr ⟨hwU, hwz.symm⟩
      rw [hN5eq] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> simp [C6] at hwnot
  -- Now v0..v6 are all 7 elements of U!
  have h7sub : ({v0, v1, v2, v3, v4, v5, v6} : Finset (Fin 17)) ⊆ U := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hv0
    · exact hv1.1
    · exact hv2.1
    · exact hv3.1
    · exact hv4.1
    · exact hv5.1
    · exact hv6.1
  have h7c : ({v0, v1, v2, v3, v4, v5, v6} : Finset (Fin 17)).card = 7 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
        card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [h56]
    · simp [h54.symm, h46]
    · simp [h43.symm, h53.symm, h36]
    · simp [C.ne_of_adj hv3.2, h42.symm, h52.symm, h26]
    · simp [C.ne_of_adj hv2.2, h31.symm, h41.symm, h51.symm, h16]
    · simp [C.ne_of_adj hv1.2, h20.symm, h30.symm, h40.symm, h50.symm, C.ne_of_adj hv6.2]
  have hUeq : U = {v0, v1, v2, v3, v4, v5, v6} :=
    (Finset.eq_of_subset_of_card_le h7sub (by omega)).symm
  -- Find second neighbor of v5 (other than v4): must be v6!
  have hna05 : ¬ C.Adj v0 v5 := fun h => by
    have : v5 ∈ nbrs C U v0 := mem_filter.mpr ⟨hv5.1, h⟩
    rw [hN0] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · exact h51 rfl
    · exact h56 rfl
  have hna15 : ¬ C.Adj v1 v5 := fun h => by
    have : v5 ∈ (nbrs C U v1).erase v0 := mem_erase.mpr ⟨h50, mem_filter.mpr ⟨hv5.1, h⟩⟩
    rw [hN1, mem_singleton] at this; exact h52 this
  have hna25 : ¬ C.Adj v2 v5 := fun h => by
    have : v5 ∈ (nbrs C U v2).erase v1 := mem_erase.mpr ⟨h51, mem_filter.mpr ⟨hv5.1, h⟩⟩
    rw [hN2, mem_singleton] at this; exact h53 this
  have hna35 : ¬ C.Adj v3 v5 := no_triangle htf hv4.2.symm hv5.2
  have hna26 : ¬ C.Adj v2 v6 := fun h => by
    have : v6 ∈ (nbrs C U v2).erase v1 := mem_erase.mpr ⟨h16.symm, mem_filter.mpr ⟨hv6.1, h⟩⟩
    rw [hN2, mem_singleton] at this; exact h36 this.symm
  have hna36 : ¬ C.Adj v3 v6 := fun h => by
    have : v6 ∈ (nbrs C U v3).erase v2 := mem_erase.mpr ⟨h26.symm, mem_filter.mpr ⟨hv6.1, h⟩⟩
    rw [hN3, mem_singleton] at this; exact h46 this.symm
  have hna46 : ¬ C.Adj v4 v6 := fun h => by
    have : v6 ∈ (nbrs C U v4).erase v3 := mem_erase.mpr ⟨h36.symm, mem_filter.mpr ⟨hv6.1, h⟩⟩
    rw [hN4, mem_singleton] at this; exact h56 this.symm
  have h56adj : C.Adj v5 v6 := by
    have hv4_N5 : v4 ∈ nbrs C U v5 := mem_filter.mpr ⟨hv4.1, hv5.2.symm⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [card_erase_of_mem hv4_N5, ← degIn, hreg v5 hv5.1] : ((nbrs C U v5).erase v4).card = 1)
    have hwm := hw ▸ mem_singleton_self w
    have hw4 : w ≠ v4 := (mem_erase.mp hwm).1
    have hwU : w ∈ U := (mem_filter.mp (mem_erase.mp hwm).2).1
    have h5w : C.Adj v5 w := (mem_filter.mp (mem_erase.mp hwm).2).2
    rw [hUeq] at hwU; simp only [mem_insert, mem_singleton] at hwU
    rcases hwU with hcase0 | hcase1 | hcase2 | hcase3 | hcase4 | hcase5 | hcase6 <;> subst w
    · exact absurd h5w.symm hna05
    · exact absurd h5w.symm hna15
    · exact absurd h5w.symm hna25
    · exact absurd h5w.symm hna35
    · exact absurd rfl hw4
    · exact absurd h5w (adj_irrefl C v5)
    · exact h5w
  let c : Fin 7 → Fin 17 := ![v0, v1, v2, v3, v4, v5, v6]
  refine ⟨c, ?_, ?_, ?_⟩
  · have h01 := C.ne_of_adj hv1.2; have h06 := C.ne_of_adj hv6.2
    have h12 := C.ne_of_adj hv2.2; have h23 := C.ne_of_adj hv3.2
    have hne_lt : ∀ i j : Fin 7, i < j → c i ≠ c j := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact h01
      · exact h20.symm
      · exact h30.symm
      · exact h40.symm
      · exact h50.symm
      · exact h06
      · exact h12
      · exact h31.symm
      · exact h41.symm
      · exact h51.symm
      · exact h16
      · exact h23
      · exact h42.symm
      · exact h52.symm
      · exact h26
      · exact h43.symm
      · exact h53.symm
      · exact h36
      · exact h54.symm
      · exact h46
      · exact h56
    intro i j hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd hij (hne_lt i j h)
    · rfl
    · exact absurd hij.symm (hne_lt j i h)
  · intro i
    fin_cases i
    · exact hv0
    · exact hv1.1
    · exact hv2.1
    · exact hv3.1
    · exact hv4.1
    · exact hv5.1
    · exact hv6.1
  · have hlt : ∀ i j : Fin 7, i < j → (C.Adj (c i) (c j) ↔ (i.val + 1) % 7 = j.val ∨ (j.val + 1) % 7 = i.val) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact iff_of_true hv1.2 (by decide)
      · exact iff_of_false hna02 (by decide)
      · exact iff_of_false hna03 (by decide)
      · exact iff_of_false hna04 (by decide)
      · exact iff_of_false hna05 (by decide)
      · exact iff_of_true hv6.2 (by decide)
      · exact iff_of_true hv2.2 (by decide)
      · exact iff_of_false hna13 (by decide)
      · exact iff_of_false hna14 (by decide)
      · exact iff_of_false hna15 (by decide)
      · exact iff_of_false hna16 (by decide)
      · exact iff_of_true hv3.2 (by decide)
      · exact iff_of_false hna24 (by decide)
      · exact iff_of_false hna25 (by decide)
      · exact iff_of_false hna26 (by decide)
      · exact iff_of_true hv4.2 (by decide)
      · exact iff_of_false hna35 (by decide)
      · exact iff_of_false hna36 (by decide)
      · exact iff_of_true hv5.2 (by decide)
      · exact iff_of_false hna46 (by decide)
      · exact iff_of_true h56adj (by decide)
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hlt i j hij
    · exact iff_of_false (adj_irrefl C _) (by omega)
    · rw [SimpleGraph.adj_comm, or_comm]; exact hlt j i hij

-- Computable C_7 attachment checker (294 pairs total -> kernel `decide` in ~0.05s!)
def c7Adj (i j : Nat) : Bool :=
  (i + 1) % 7 == j || (j + 1) % 7 == i

def maskIsIndep7 (m : Nat) : Bool :=
  (List.range 7).all fun i =>
    (List.range 7).all fun j =>
      !(m.testBit i && m.testBit j && c7Adj i j)

def maskPop7 (m : Nat) : Nat :=
  (List.range 7).countP fun i => m.testBit i

def c7Ind1 : List Nat := [1, 2, 4, 8, 16, 32, 64]
def c7Ind2 : List Nat := [5, 9, 17, 33, 10, 18, 34, 66, 20, 36, 68, 40, 72, 80]
def c7Ind3 : List Nat := [21, 42, 84, 41, 82, 37, 74]

lemma mask_in_c7Ind :
    ∀ m : Fin 128, maskIsIndep7 m.val = true →
      (maskPop7 m.val = 1 → m.val ∈ c7Ind1) ∧
      (maskPop7 m.val = 2 → m.val ∈ c7Ind2) ∧
      (maskPop7 m.val = 3 → m.val ∈ c7Ind3) := by
  decide

-- Graph on Fin 11: 0..6 = C_7, 7 = z1 (m1=21), 8 = z2 (m2), 9 = z3 (m3), 10 = y (adj to 7,8,9)
def g11Adj (m2 m3 : Nat) (a b : Nat) : Bool :=
  if a < 7 && b < 7 then c7Adj a b
  else if a < 7 && b == 7 then (21 : Nat).testBit a
  else if b < 7 && a == 7 then (21 : Nat).testBit b
  else if a < 7 && b == 8 then m2.testBit a
  else if b < 7 && a == 8 then m2.testBit b
  else if a < 7 && b == 9 then m3.testBit a
  else if b < 7 && a == 9 then m3.testBit b
  else if a == 10 && (b == 7 || b == 8 || b == 9) then true
  else if b == 10 && (a == 7 || a == 8 || a == 9) then true
  else false

def g11HasI5 (m2 m3 : Nat) : Bool :=
  (m2 &&& 42 == 0) || (m3 &&& 42 == 0)

def g11Deg (m2 m3 : Nat) (v : Nat) : Nat :=
  (List.range 11).countP fun u => g11Adj m2 m3 v u

def g11Deg7 (m2 m3 v : Nat) : Nat :=
  2 + (if (21 : Nat).testBit v then 1 else 0)
    + (if m2.testBit v then 1 else 0)
    + (if m3.testBit v then 1 else 0)

lemma g11Deg_eq_g11Deg7 (m2 m3 : Nat) (v : Nat) (hv : v < 7) :
    g11Deg m2 m3 v = g11Deg7 m2 m3 v := by
  have h : ∀ i : Fin 7, ∀ b1 b2 b3 : Bool,
      ((List.range 11).countP fun u =>
        if u < 7 then c7Adj i.val u
        else if u == 7 then b1
        else if u == 8 then b2
        else if u == 9 then b3
        else false) =
      2 + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) := by
    decide
  rw [g11Deg, g11Deg7, ← h ⟨v, hv⟩ ((21 : Nat).testBit v) (m2.testBit v) (m3.testBit v)]
  refine List.countP_congr fun u _ => ?_
  have h7 : v ≠ 7 := by omega
  have h8 : v ≠ 8 := by omega
  have h9 : v ≠ 9 := by omega
  have h10 : v ≠ 10 := by omega
  unfold g11Adj
  by_cases hu7 : u < 7
  · simp [hv, hu7]
  · by_cases h7u : u = 7
    · subst h7u; simp [hv]
    · by_cases h8u : u = 8
      · subst h8u; simp [hv]
      · by_cases h9u : u = 9
        · subst h9u; simp [hv]
        · simp [hv, hu7, h7u, h8u, h9u, h7, h8, h9, h10]

def g11GoodV (m2 m3 : Nat) (v : Nat) : Bool :=
  g11Deg7 m2 m3 v == 3 &&
  (let ulist := (List.range 11).filter fun u => u != v && !g11Adj m2 m3 v u
   let degs := ulist.map fun x => ulist.countP (fun y => g11Adj m2 m3 x y)
   degs.sum <= 14 && degs.any (· <= 1))

def g11Valid (m2 m3 : Nat) : Bool :=
  ((List.range 7).all fun i => g11Deg7 m2 m3 i <= 4) && !g11HasI5 m2 m3

def g11Escapes (m2 m3 : Nat) : Bool :=
  !g11Valid m2 m3 || (List.range 7).any fun v => g11GoodV m2 m3 v

lemma c7_escape_22 : c7Ind2.all (fun m2 => c7Ind2.all (fun m3 => g11Escapes m2 m3)) = true := by
  decide

lemma c7_escape_31 : c7Ind3.all (fun m2 => c7Ind1.all (fun m3 => g11Escapes m2 m3)) = true := by
  decide

lemma c7_escape_13 : c7Ind1.all (fun m2 => c7Ind3.all (fun m3 => g11Escapes m2 m3)) = true := by
  decide

set_option maxHeartbeats 400000 in
lemma c7_escape_graph {C : SimpleGraph (Fin 17)} (htf : C.CliqueFree 3)
    {M : Finset (Fin 17)} (hMcard : M.card = 11) (hni : NoIndep C M 5)
    (h2eM : twoEdges C M = 34)
    (hdegM : ∀ u ∈ M, 2 ≤ degIn C M u ∧ degIn C M u ≤ 4)
    {y : Fin 17} (hyM : y ∈ M) (hdy : degIn C M y = 3)
    (h2eU : twoEdges C (nonNbrs C M y) = 14)
    (hregU : ∀ u ∈ nonNbrs C M y, degIn C (nonNbrs C M y) u = 2) :
    ∃ v ∈ M, degIn C M v = 3 ∧ twoEdges C (nonNbrs C M v) ≤ 14 ∧
      ∃ a ∈ nonNbrs C M v, degIn C (nonNbrs C M v) a ≤ 1 := by
  set U := nonNbrs C M y
  have hUcard : U.card = 7 := by dsimp [U]; have := card_nbrs_add_nonNbrs C hyM; omega
  have hUsub : U ⊆ M := nonNbrs_subset C M y
  obtain ⟨c0, hc0inj, hc0U, hc0adj⟩ := two_reg_7_is_c7 htf hUcard hregU
  -- Extract the 3 neighbors z1, z2, z3 of y in M
  obtain ⟨z1, z2, z3, hz12, hz13, hz23, hNy⟩ := Finset.card_eq_three.mp hdy
  have hz1_mem : z1 ∈ nbrs C M y := hNy ▸ mem_insert_self _ _
  have hz2_mem : z2 ∈ nbrs C M y := hNy ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hz3_mem : z3 ∈ nbrs C M y := hNy ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hz1M : z1 ∈ M := (mem_filter.mp hz1_mem).1
  have hz2M : z2 ∈ M := (mem_filter.mp hz2_mem).1
  have hz3M : z3 ∈ M := (mem_filter.mp hz3_mem).1
  have hyz1 : C.Adj y z1 := (mem_filter.mp hz1_mem).2
  have hyz2 : C.Adj y z2 := (mem_filter.mp hz2_mem).2
  have hyz3 : C.Adj y z3 := (mem_filter.mp hz3_mem).2
  -- Sum of degrees of z1, z2, z3 is 10
  have hsumz : degIn C M z1 + degIn C M z2 + degIn C M z3 = 10 := by
    have h := twoEdges_nonNbrs htf hyM
    rw [hNy, sum_insert (by simp [hz12, hz13]), sum_insert (by simp [hz23]), sum_singleton] at h
    dsimp [U] at h2eU
    omega
  -- Permute (z1, z2, z3) so that the first has degree 4!
  have hperm : ∃ w1 w2 w3 : Fin 17,
      w1 ∈ M ∧ w2 ∈ M ∧ w3 ∈ M ∧
      w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
      nbrs C M y = {w1, w2, w3} ∧
      degIn C M w1 = 4 ∧ degIn C M w2 + degIn C M w3 = 6 := by
    have d1 := hdegM z1 hz1M; have d2 := hdegM z2 hz2M; have d3 := hdegM z3 hz3M
    by_cases h1 : degIn C M z1 = 4
    · exact ⟨z1, z2, z3, hz1M, hz2M, hz3M, hz12, hz13, hz23, hNy, h1, by omega⟩
    · by_cases h2 : degIn C M z2 = 4
      · refine ⟨z2, z1, z3, hz2M, hz1M, hz3M, hz12.symm, hz23, hz13, ?_, h2, by omega⟩
        rw [hNy]; ext u; simp; tauto
      · have h3 : degIn C M z3 = 4 := by omega
        refine ⟨z3, z1, z2, hz3M, hz1M, hz2M, hz13.symm, hz23.symm, hz12, ?_, h3, by omega⟩
        rw [hNy]; ext u; simp; tauto
  obtain ⟨w1, w2, w3, hw1M, hw2M, hw3M, hw12, hw13, hw23, hNw, hdw1, hdw23⟩ := hperm
  have hyw1 : C.Adj y w1 := (mem_nbrs.mp (hNw ▸ mem_insert_self _ _)).2
  have hyw2 : C.Adj y w2 := (mem_nbrs.mp (hNw ▸ mem_insert_of_mem (mem_insert_self _ _))).2
  have hyw3 : C.Adj y w3 := (mem_nbrs.mp (hNw ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).2
  have hna12 : ¬ C.Adj w1 w2 := no_triangle htf hyw1 hyw2
  have hna13 : ¬ C.Adj w1 w3 := no_triangle htf hyw1 hyw3
  have hna23 : ¬ C.Adj w2 w3 := no_triangle htf hyw2 hyw3
  -- Helper: nbrs of w_k in M is {y} ∪ nbrs of w_k in U
  have hdeg_in_U : ∀ w ∈ ({w1, w2, w3} : Finset (Fin 17)),
      degIn C U w + 1 = degIn C M w := by
    intro w hw
    have hwN : w ∈ nbrs C M y := hNw ▸ hw
    have hyw : C.Adj y w := (mem_filter.mp hwN).2
    have hynotU : y ∉ U := by simp [U, nonNbrs]
    have heq : nbrs C M w = insert y (nbrs C U w) := by
      ext u; simp only [nbrs, mem_filter, mem_insert]
      constructor
      · rintro ⟨huM, hwu⟩
        by_cases huy : u = y
        · exact Or.inl huy
        · refine Or.inr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨huy, huM⟩, ?_⟩, hwu⟩
          exact no_triangle htf hyw.symm hwu
      · rintro (rfl | ⟨huU, hwu⟩)
        · exact ⟨hyM, hyw.symm⟩
        · exact ⟨hUsub huU, hwu⟩
    have hy_not_Nu : y ∉ nbrs C U w := fun h => hynotU (mem_filter.mp h).1
    simp only [degIn, heq, card_insert_of_notMem hy_not_Nu]
  -- Compute bitmask of a vertex w's neighbors on c0
  let maskOf : (Fin 7 → Fin 17) → Fin 17 → Nat := fun c w =>
    (List.range 7).foldl (fun acc i =>
      if h : i < 7 then (if C.Adj w (c ⟨i, h⟩) then acc + 2 ^ i else acc) else acc) 0
  have hmask_lt : ∀ (c : Fin 7 → Fin 17) (w : Fin 17), maskOf c w < 128 := by
    intro c w
    have hstep : ∀ k ≤ 7,
        (List.range k).foldl (fun acc i =>
          if h : i < 7 then (if C.Adj w (c ⟨i, h⟩) then acc + 2 ^ i else acc) else acc) 0 < 2 ^ k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        have ih' := ih (by omega)
        have hlt : k < 7 := by omega
        simp only [hlt, dite_true]
        split_ifs
        · have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          omega
        · have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
    exact hstep 7 le_rfl
  have hmask_bit : ∀ (c : Fin 7 → Fin 17) (w : Fin 17) (i : Fin 7),
      (maskOf c w).testBit i.val = decide (C.Adj w (c i)) := by
    intro c w i
    have hgen : ∀ k ≤ 7, ∀ j (hj7 : j < 7),
        ((List.range k).foldl (fun acc t =>
          if h : t < 7 then (if C.Adj w (c ⟨t, h⟩) then acc + 2 ^ t else acc) else acc) 0).testBit j =
        if j < k then decide (C.Adj w (c ⟨j, hj7⟩)) else false := by
      intro k hk
      induction k with
      | zero => intro j _; simp
      | succ k ih =>
        intro j hj7
        rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        have hk7 : k < 7 := by omega
        simp only [hk7, dite_true]
        set acc := (List.range k).foldl (fun acc t =>
          if h : t < 7 then (if C.Adj w (c ⟨t, h⟩) then acc + 2 ^ t else acc) else acc) 0
        have hacc_lt : acc < 2 ^ k := by
          have hstep : ∀ n ≤ 7,
              (List.range n).foldl (fun acc t =>
                if h : t < 7 then (if C.Adj w (c ⟨t, h⟩) then acc + 2 ^ t else acc) else acc) 0 < 2 ^ n := by
            intro n hn
            induction n with
            | zero => simp
            | succ n ihn =>
              rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
              have hn7 : n < 7 := by omega
              simp only [hn7, dite_true]
              have ihn' := ihn (by omega)
              split_ifs
              · have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
                omega
              · have : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
                omega
          exact hstep k (by omega)
        have hih := ih (by omega) j hj7
        by_cases hjk : j = k
        · subst hjk
          have hacc0 : acc.testBit j = false := Nat.testBit_lt_two_pow hacc_lt
          have hlt1 : j < j + 1 := by omega
          simp only [hlt1, ite_true]
          split_ifs with hadj
          · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_comm acc (2 ^ j)]
            have hdvd : (2 ^ j + acc) / 2 ^ j = 1 := by
              rw [Nat.add_div_of_dvd_right (dvd_refl _), Nat.div_self (Nat.two_pow_pos j),
                  Nat.div_eq_of_lt hacc_lt]
            simp [hdvd, hadj]
          · simp [hacc0, hadj]
        · have hj_lt : (j < k + 1) ↔ (j < k) := by omega
          by_cases hadj : C.Adj w (c ⟨k, hk7⟩)
          · simp only [hadj, ite_true]
            by_cases hlt : j < k
            · have hdiv : (2 ^ k + acc) / 2 ^ j = 2 ^ (k - j) + acc / 2 ^ j := by
                have hdvd : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
                rw [Nat.add_div_of_dvd_right hdvd]
                congr 1
                exact Nat.pow_div (by omega) (by omega)
              have heven : 2 ^ (k - j) % 2 = 0 := by
                obtain ⟨r, hr⟩ : ∃ r, k - j = r + 1 := ⟨k - j - 1, by omega⟩
                rw [hr, pow_succ]; omega
              simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_comm acc (2 ^ k), hdiv]
              have hmod : (2 ^ (k - j) + acc / 2 ^ j) % 2 = (acc / 2 ^ j) % 2 := by omega
              have hand : (1 &&& (2 ^ (k - j) + acc / 2 ^ j)) = (1 &&& (acc / 2 ^ j)) := by
                rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
              rw [hand]
              simpa [Nat.testBit, Nat.shiftRight_eq_div_pow, hlt, hj_lt] using hih
            · have hgt : k < j := by omega
              have hlt2 : acc + 2 ^ k < 2 ^ j := by
                have h2k : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
                have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
                omega
              rw [Nat.testBit_lt_two_pow hlt2]
              have hnot : ¬ j < k + 1 := by omega
              simp only [hnot, ite_false]
          · simp only [hadj, ite_false, hj_lt]
            exact hih
    simpa [maskOf] using hgen 7 le_rfl i.val i.isLt
  have hrg7 : (List.finRange 7).map Fin.val = List.range 7 := by decide
  have hrg11 : (List.finRange 11).map Fin.val = List.range 11 := by decide
  -- Rotate c0 so w1 has mask 21 = {0, 2, 4}!
  have hpop_eq : ∀ (c : Fin 7 → Fin 17), Function.Injective c → (∀ i, c i ∈ U) →
      ∀ w : Fin 17, maskPop7 (maskOf c w) = degIn C U w := by
    intro c hci hcU w
    have himg : Finset.univ.image c = U := Finset.eq_of_subset_of_card_le
      (fun z hz => by obtain ⟨j, _, rfl⟩ := mem_image.mp hz; exact hcU j)
      (by rw [card_image_of_injective _ hci, card_univ, Fintype.card_fin, hUcard])
    have hdeg_eq : degIn C U w = (Finset.univ.filter (fun i : Fin 7 => C.Adj w (c i))).card := by
      rw [degIn, nbrs, ← himg, filter_image, card_image_of_injective _ hci]
    rw [hdeg_eq, maskPop7]
    have hrange : (List.range 7).countP (fun i => (maskOf c w).testBit i) =
        (List.finRange 7).countP (fun i : Fin 7 => (maskOf c w).testBit i.val) := by
      rw [← hrg7, List.countP_map]; rfl
    rw [hrange]
    have hcongr : (List.finRange 7).countP (fun i : Fin 7 => (maskOf c w).testBit i.val) =
        (List.finRange 7).countP (fun i : Fin 7 => decide (C.Adj w (c i))) :=
      List.countP_congr fun i _ => by rw [hmask_bit c w i]
    rw [hcongr]
    have hfin : ∀ p : Fin 7 → Bool, (List.finRange 7).countP p = (Finset.univ.filter (fun i => p i = true)).card := by
      intro p
      rw [List.countP_eq_length_filter]
      have : (Finset.univ.filter (fun i : Fin 7 => p i = true)).val =
          ((List.finRange 7).filter p : Multiset (Fin 7)) := by
        simp [Finset.univ, Fintype.elems, Multiset.filter_coe]
      rw [Finset.card_def, this, Multiset.coe_card]
    rw [hfin]
    apply congrArg Finset.card; ext i; simp
  have hind_mask : ∀ (c : Fin 7 → Fin 17),
      (∀ i j : Fin 7, C.Adj (c i) (c j) ↔ (i.val + 1) % 7 = j.val ∨ (j.val + 1) % 7 = i.val) →
      ∀ w : Fin 17, maskIsIndep7 (maskOf c w) = true := by
    intro c hca w
    rw [maskIsIndep7, List.all_eq_true]
    intro i hi
    rw [List.all_eq_true]
    intro j hj
    have hi7 : i < 7 := List.mem_range.mp hi
    have hj7 : j < 7 := List.mem_range.mp hj
    simp only [Bool.not_eq_true', Bool.eq_false_iff]
    intro h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hb1, hb2⟩, hadj⟩
    rw [hmask_bit c w ⟨i, hi7⟩, decide_eq_true_iff] at hb1
    rw [hmask_bit c w ⟨j, hj7⟩, decide_eq_true_iff] at hb2
    have hcij : C.Adj (c ⟨i, hi7⟩) (c ⟨j, hj7⟩) := by
      rw [hca ⟨i, hi7⟩ ⟨j, hj7⟩]
      simpa [c7Adj] using hadj
    exact no_triangle htf hb1 hb2 hcij
  -- Find rotation k of c0 so maskOf c w1 = 21!
  have hrot : ∃ k : Fin 7, maskOf (fun i => c0 (i + k)) w1 = 21 := by
    have hm1_lt := hmask_lt c0 w1
    have hm1_ind := hind_mask c0 hc0adj w1
    have hm1_pop : maskPop7 (maskOf c0 w1) = 3 := by
      rw [hpop_eq c0 hc0inj hc0U w1]
      have := hdeg_in_U w1 (mem_insert_self _ _); omega
    have hm1_mem : maskOf c0 w1 ∈ c7Ind3 :=
      (mask_in_c7Ind ⟨maskOf c0 w1, hm1_lt⟩ hm1_ind).2.2 hm1_pop
    -- Each of the 7 elements of c7Ind3 is a rotation of 21!
    have hrot_table : ∀ m ∈ c7Ind3, ∃ k : Fin 7, ∀ i : Fin 7, m.testBit ((i + k).val) = (21 : Nat).testBit i.val := by
      decide
    obtain ⟨k, hk⟩ := hrot_table (maskOf c0 w1) hm1_mem
    refine ⟨k, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 7
    · rw [hmask_bit (fun i => c0 (i + k)) w1 ⟨j, hj⟩, ← hmask_bit c0 w1 (⟨j, hj⟩ + k)]
      exact hk ⟨j, hj⟩
    · have hpow : 128 ≤ 2 ^ j := by
        change 2 ^ 7 ≤ 2 ^ j
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h1 : maskOf (fun i => c0 (i + k)) w1 < 2 ^ j :=
        lt_of_lt_of_le (hmask_lt (fun i => c0 (i + k)) w1) hpow
      have h2 : 21 < 2 ^ j := by omega
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  obtain ⟨k, hk21⟩ := hrot
  let c : Fin 7 → Fin 17 := fun i => c0 (i + k)
  have hcinj : Function.Injective c := fun i j h => add_right_cancel (hc0inj h)
  have hcU : ∀ i, c i ∈ U := fun i => hc0U (i + k)
  have hcadj : ∀ i j : Fin 7, C.Adj (c i) (c j) ↔
      (i.val + 1) % 7 = j.val ∨ (j.val + 1) % 7 = i.val := by
    have hrot_adj : ∀ a b t : Fin 7,
        (((a + t).val + 1) % 7 = (b + t).val ∨ ((b + t).val + 1) % 7 = (a + t).val) ↔
        ((a.val + 1) % 7 = b.val ∨ (b.val + 1) % 7 = a.val) := by decide
    intro i j; rw [hc0adj (i + k) (j + k)]; exact hrot_adj i j k
  set m2 := maskOf c w2
  set m3 := maskOf c w3
  -- Build bijection e : Fin 11 ≃ M
  let e : Fin 11 → Fin 17 := fun t =>
    if h : t.val < 7 then c ⟨t.val, h⟩
    else if t.val = 7 then w1
    else if t.val = 8 then w2
    else if t.val = 9 then w3
    else y
  have heM : ∀ t : Fin 11, e t ∈ M := by
    intro t
    fin_cases t <;> simp [e] <;> first | exact hUsub (hcU _) | exact hw1M | exact hw2M | exact hw3M | exact hyM
  have hw_not_U : ∀ w ∈ ({w1, w2, w3} : Finset (Fin 17)), w ∉ U := by
    intro w hw hU
    have hyw : C.Adj y w := (mem_nbrs.mp (hNw ▸ hw)).2
    simp only [U, nonNbrs, mem_filter] at hU
    exact hU.2 hyw
  have hy_not_U : y ∉ U := by simp [U, nonNbrs]
  have hy_ne_w : y ≠ w1 ∧ y ≠ w2 ∧ y ≠ w3 := ⟨C.ne_of_adj hyw1, C.ne_of_adj hyw2, C.ne_of_adj hyw3⟩
  have heinj : Function.Injective e := by
    intro a b hab
    by_cases ha : a.val < 7 <;> by_cases hb : b.val < 7
    · simp only [e, ha, hb, dite_true] at hab
      have := hcinj hab
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · exfalso; simp only [e, ha, hb, dite_true, dite_false] at hab
      fin_cases b <;> simp at hb hab
      · exact hw_not_U w1 (by simp) (hab ▸ hcU _)
      · exact hw_not_U w2 (by simp) (hab ▸ hcU _)
      · exact hw_not_U w3 (by simp) (hab ▸ hcU _)
      · exact hy_not_U (hab ▸ hcU _)
    · exfalso; simp only [e, ha, hb, dite_true, dite_false] at hab
      fin_cases a <;> simp at ha hab
      · exact hw_not_U w1 (by simp) (hab.symm ▸ hcU _)
      · exact hw_not_U w2 (by simp) (hab.symm ▸ hcU _)
      · exact hw_not_U w3 (by simp) (hab.symm ▸ hcU _)
      · exact hy_not_U (hab.symm ▸ hcU _)
    · fin_cases a <;> fin_cases b <;> simp [e] at ha hb hab ⊢ <;>
        first
        | rfl | exact absurd hab hw12 | exact absurd hab.symm hw12
        | exact absurd hab hw13 | exact absurd hab.symm hw13
        | exact absurd hab hw23 | exact absurd hab.symm hw23
        | exact absurd hab hy_ne_w.1.symm | exact absurd hab hy_ne_w.1
        | exact absurd hab hy_ne_w.2.1.symm | exact absurd hab hy_ne_w.2.1
        | exact absurd hab hy_ne_w.2.2.symm | exact absurd hab hy_ne_w.2.2
  have heimg : Finset.univ.image e = M := Finset.eq_of_subset_of_card_le
    (fun z hz => by obtain ⟨t, _, rfl⟩ := mem_image.mp hz; exact heM t)
    (by rw [card_image_of_injective _ heinj, card_univ, Fintype.card_fin, hMcard])
  have headj : ∀ a b : Fin 11, decide (C.Adj (e a) (e b)) = g11Adj m2 m3 a.val b.val := by
    have hyna : ∀ i : Fin 7, ¬ C.Adj y (c i) := fun i => (mem_filter.mp (hcU i)).2
    have hna21 : ¬ C.Adj w2 w1 := fun h => hna12 h.symm
    have hna31 : ¬ C.Adj w3 w1 := fun h => hna13 h.symm
    have hna32 : ¬ C.Adj w3 w2 := fun h => hna23 h.symm
    intro a b
    by_cases ha : a.val < 7 <;> by_cases hb : b.val < 7
    · simp only [e, g11Adj, c7Adj, ha, hb, dite_true, decide_true, Bool.and_true, ite_true]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
      exact hcadj ⟨a.val, ha⟩ ⟨b.val, hb⟩
    · simp only [e, ha, hb, dite_true, dite_false]
      have hk21c : maskOf c w1 = 21 := hk21
      fin_cases b <;> simp only [Nat.reduceLT, not_true_eq_false] at hb ⊢
      · have hcomm : C.Adj (c ⟨a.val, ha⟩) w1 ↔ C.Adj w1 (c ⟨a.val, ha⟩) := C.adj_comm _ _
        simp only [if_true, decide_eq_decide.mpr hcomm, ← hmask_bit c w1 ⟨a.val, ha⟩, hk21c]
        simp [g11Adj, ha]
      · have hcomm : C.Adj (c ⟨a.val, ha⟩) w2 ↔ C.Adj w2 (c ⟨a.val, ha⟩) := C.adj_comm _ _
        simp only [if_false, if_true, show (8 : Nat) ≠ 7 by decide, decide_eq_decide.mpr hcomm,
          ← hmask_bit c w2 ⟨a.val, ha⟩]
        simp [g11Adj, ha]; rfl
      · have hcomm : C.Adj (c ⟨a.val, ha⟩) w3 ↔ C.Adj w3 (c ⟨a.val, ha⟩) := C.adj_comm _ _
        simp only [if_false, if_true, show (9 : Nat) ≠ 7 by decide, show (9 : Nat) ≠ 8 by decide,
          decide_eq_decide.mpr hcomm, ← hmask_bit c w3 ⟨a.val, ha⟩]
        simp [g11Adj, ha]; rfl
      · have hna : ¬ C.Adj (c ⟨a.val, ha⟩) y := fun h => hyna ⟨a.val, ha⟩ h.symm
        have ha7 : a.val ≠ 7 := by omega
        have ha8 : a.val ≠ 8 := by omega
        have ha9 : a.val ≠ 9 := by omega
        simp [g11Adj, ha, hna, ha7, ha8, ha9]
    · simp only [e, ha, hb, dite_true, dite_false]
      have hk21c : maskOf c w1 = 21 := hk21
      fin_cases a <;> simp only [Nat.reduceLT, not_true_eq_false] at ha ⊢
      · simp only [if_true, ← hmask_bit c w1 ⟨b.val, hb⟩, hk21c]
        simp [g11Adj, hb]
      · simp only [if_false, if_true, show (8 : Nat) ≠ 7 by decide, ← hmask_bit c w2 ⟨b.val, hb⟩]
        simp [g11Adj, hb]; rfl
      · simp only [if_false, if_true, show (9 : Nat) ≠ 7 by decide, show (9 : Nat) ≠ 8 by decide,
          ← hmask_bit c w3 ⟨b.val, hb⟩]
        simp [g11Adj, hb]; rfl
      · have hb7 : b.val ≠ 7 := by omega
        have hb8 : b.val ≠ 8 := by omega
        have hb9 : b.val ≠ 9 := by omega
        simp [g11Adj, hb, hyna ⟨b.val, hb⟩, hb7, hb8, hb9]
    · fin_cases a <;> fin_cases b <;>
        simp [e, g11Adj, hyw1, hyw1.symm, hyw2, hyw2.symm, hyw3, hyw3.symm,
          hna12, hna21, hna13, hna31, hna23, hna32] at ha hb ⊢
  -- Show g11Valid m2 m3 = true
  have hdeg_e : ∀ t : Fin 11, degIn C M (e t) = g11Deg m2 m3 t.val := by
    intro t
    rw [degIn, nbrs, ← heimg, filter_image, card_image_of_injective _ heinj, g11Deg]
    rw [← hrg11, List.countP_map]
    have hc1 : (List.finRange 11).countP (fun s : Fin 11 => g11Adj m2 m3 t.val s.val) =
        (List.finRange 11).countP (fun s : Fin 11 => decide (C.Adj (e t) (e s))) :=
      List.countP_congr fun s _ => by rw [headj t s]
    rw [Function.comp_def, hc1]
    have hfin : ∀ p : Fin 11 → Bool, (List.finRange 11).countP p = (Finset.univ.filter (fun i => p i = true)).card := by
      intro p
      rw [List.countP_eq_length_filter]
      have : (Finset.univ.filter (fun i : Fin 11 => p i = true)).val =
          ((List.finRange 11).filter p : Multiset (Fin 11)) := by
        simp [Finset.univ, Fintype.elems, Multiset.filter_coe]
      rw [Finset.card_def, this, Multiset.coe_card]
    rw [hfin]
    apply congrArg Finset.card; ext s; simp
  have hvalid : g11Valid m2 m3 = true := by
    rw [g11Valid, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    refine ⟨fun i hi => ?_, fun hI5 => ?_⟩
    · have hi7 : i < 7 := List.mem_range.mp hi
      rw [decide_eq_true_iff, ← g11Deg_eq_g11Deg7 m2 m3 i hi7, ← hdeg_e ⟨i, by omega⟩]
      exact (hdegM _ (heM ⟨i, by omega⟩)).2
    · rw [g11HasI5] at hI5
      have hna_e : ∀ p q : Fin 11, g11Adj m2 m3 p.val q.val = false → ¬ C.Adj (e p) (e q) := by
        intro p q h hbad
        have h1 := headj p q
        rw [h] at h1
        simp [hbad] at h1
      have hbit_zero : ∀ m : Nat, m &&& 42 = 0 →
          m.testBit 1 = false ∧ m.testBit 3 = false ∧ m.testBit 5 = false := by
        intro m hm
        refine ⟨?_, ?_, ?_⟩
        · have h := congrArg (fun n => n.testBit 1) hm
          rw [Nat.testBit_and, show (42 : Nat).testBit 1 = true by decide, Bool.and_true] at h
          simpa using h
        · have h := congrArg (fun n => n.testBit 3) hm
          rw [Nat.testBit_and, show (42 : Nat).testBit 3 = true by decide, Bool.and_true] at h
          simpa using h
        · have h := congrArg (fun n => n.testBit 5) hm
          rw [Nat.testBit_and, show (42 : Nat).testBit 5 = true by decide, Bool.and_true] at h
          simpa using h
      have hmkI5 : ∀ (t : Fin 11), (t = ⟨8, by omega⟩ ∨ t = ⟨9, by omega⟩) →
          g11Adj m2 m3 1 t.val = false → g11Adj m2 m3 3 t.val = false →
          g11Adj m2 m3 5 t.val = false → False := by
        intro t ht h1t h3t h5t
        have h7t : g11Adj m2 m3 7 t.val = false := by
          rcases ht with rfl | rfl <;> rfl
        have h13 : g11Adj m2 m3 1 3 = false := rfl
        have h15 : g11Adj m2 m3 1 5 = false := rfl
        have h17 : g11Adj m2 m3 1 7 = false := rfl
        have h35 : g11Adj m2 m3 3 5 = false := rfl
        have h37 : g11Adj m2 m3 3 7 = false := rfl
        have h57 : g11Adj m2 m3 5 7 = false := rfl
        let f1 : Fin 11 := ⟨1, by omega⟩
        let f3 : Fin 11 := ⟨3, by omega⟩
        let f5 : Fin 11 := ⟨5, by omega⟩
        let f7 : Fin 11 := ⟨7, by omega⟩
        let I5 : Finset (Fin 17) := {e f1, e f3, e f5, e f7, e t}
        have hI5sub : I5 ⊆ M := by
          intro z hz; simp only [I5, mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl
          · exact heM f1
          · exact heM f3
          · exact heM f5
          · exact heM f7
          · exact heM t
        have ht7 : 7 < t.val := by rcases ht with rfl | rfl <;> simp
        have hI5card : I5.card = 5 := by
          have hne : ∀ p q : Fin 11, p.val < q.val → e p ≠ e q := fun p q h h' => by
            have := heinj h'; omega
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
              card_insert_of_notMem, card_singleton]
          · simp [hne f7 t ht7]
          · simp [hne f5 f7 (by dsimp [f5, f7]; omega), hne f5 t (by dsimp [f5]; omega)]
          · simp [hne f3 f5 (by dsimp [f3, f5]; omega), hne f3 f7 (by dsimp [f3, f7]; omega),
              hne f3 t (by dsimp [f3]; omega)]
          · simp [hne f1 f3 (by dsimp [f1, f3]; omega), hne f1 f5 (by dsimp [f1, f5]; omega),
              hne f1 f7 (by dsimp [f1, f7]; omega), hne f1 t (by dsimp [f1]; omega)]
        apply hni I5 hI5sub hI5card
        intro u hu v hv huv
        simp only [I5, mem_coe, mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl huv
        · exact hna_e f1 f3 h13
        · exact hna_e f1 f5 h15
        · exact hna_e f1 f7 h17
        · exact hna_e f1 t h1t
        · exact fun h => hna_e f1 f3 h13 h.symm
        · exact absurd rfl huv
        · exact hna_e f3 f5 h35
        · exact hna_e f3 f7 h37
        · exact hna_e f3 t h3t
        · exact fun h => hna_e f1 f5 h15 h.symm
        · exact fun h => hna_e f3 f5 h35 h.symm
        · exact absurd rfl huv
        · exact hna_e f5 f7 h57
        · exact hna_e f5 t h5t
        · exact fun h => hna_e f1 f7 h17 h.symm
        · exact fun h => hna_e f3 f7 h37 h.symm
        · exact fun h => hna_e f5 f7 h57 h.symm
        · exact absurd rfl huv
        · exact hna_e f7 t h7t
        · exact fun h => hna_e f1 t h1t h.symm
        · exact fun h => hna_e f3 t h3t h.symm
        · exact fun h => hna_e f5 t h5t h.symm
        · exact fun h => hna_e f7 t h7t h.symm
        · exact absurd rfl huv
      simp only [Bool.or_eq_true, beq_iff_eq] at hI5
      rcases hI5 with hm2z | hm3z
      · obtain ⟨b1, b3, b5⟩ := hbit_zero m2 hm2z
        exact hmkI5 ⟨8, by omega⟩ (Or.inl rfl) (by simpa [g11Adj] using b1)
          (by simpa [g11Adj] using b3) (by simpa [g11Adj] using b5)
      · obtain ⟨b1, b3, b5⟩ := hbit_zero m3 hm3z
        exact hmkI5 ⟨9, by omega⟩ (Or.inr rfl) (by simpa [g11Adj] using b1)
          (by simpa [g11Adj] using b3) (by simpa [g11Adj] using b5)
  -- Use c7_escape_22 / 31 / 13!
  have hp2 : maskPop7 m2 = degIn C U w2 := hpop_eq c hcinj hcU w2
  have hp3 : maskPop7 m3 = degIn C U w3 := hpop_eq c hcinj hcU w3
  have hd2 := hdegM w2 hw2M; have hd3 := hdegM w3 hw3M
  have hu2 := hdeg_in_U w2 (by simp); have hu3 := hdeg_in_U w3 (by simp)
  have hm2i := mask_in_c7Ind ⟨m2, hmask_lt c w2⟩ (hind_mask c hcadj w2)
  have hm3i := mask_in_c7Ind ⟨m3, hmask_lt c w3⟩ (hind_mask c hcadj w3)
  have hesc : g11Escapes m2 m3 = true := by
    have hcases : (maskPop7 m2 = 2 ∧ maskPop7 m3 = 2) ∨
        (maskPop7 m2 = 3 ∧ maskPop7 m3 = 1) ∨ (maskPop7 m2 = 1 ∧ maskPop7 m3 = 3) := by omega
    rcases hcases with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact List.all_eq_true.mp (List.all_eq_true.mp c7_escape_22 m2 (hm2i.2.1 h2)) m3 (hm3i.2.1 h3)
    · exact List.all_eq_true.mp (List.all_eq_true.mp c7_escape_31 m2 (hm2i.2.2 h2)) m3 (hm3i.1 h3)
    · exact List.all_eq_true.mp (List.all_eq_true.mp c7_escape_13 m2 (hm2i.1 h2)) m3 (hm3i.2.2 h3)
  rw [g11Escapes, hvalid] at hesc
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range] at hesc
  obtain ⟨vi, hvi7, hgood⟩ := hesc
  let vt : Fin 11 := ⟨vi, by omega⟩
  have hfin11 : ∀ (p : Fin 11 → Prop) [DecidablePred p],
      (Finset.univ.filter p).val = ((List.finRange 11).filter (fun r => decide (p r)) : Multiset (Fin 11)) := by
    intro p _; simp [Finset.univ, Fintype.elems, Multiset.filter_coe]
  refine ⟨e vt, heM vt, ?_, ?_, ?_⟩
  · rw [hdeg_e vt, g11Deg_eq_g11Deg7 m2 m3 vi hvi7]
    simp only [g11GoodV, Bool.and_eq_true, beq_iff_eq] at hgood
    exact hgood.1
  · -- Translate twoE and any-deg-le-1 from g11GoodV back to nonNbrs C M (e vt)!
    simp only [g11GoodV, Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff, List.any_eq_true] at hgood
    have hUvt : nonNbrs C M (e vt) =
        (Finset.univ.filter (fun s : Fin 11 => s ≠ vt ∧ ¬ C.Adj (e vt) (e s))).image e := by
      ext u; simp only [nonNbrs, mem_filter, mem_erase, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨hne, huM⟩, hna⟩
        rw [← heimg] at huM; obtain ⟨s, _, rfl⟩ := mem_image.mp huM
        exact ⟨s, ⟨fun h => hne (by rw [h]), hna⟩, rfl⟩
      · rintro ⟨s, ⟨hne, hna⟩, rfl⟩
        exact ⟨⟨fun h => hne (heinj h), heM s⟩, hna⟩
    have hf1_common : (List.finRange 11).filter (fun r : Fin 11 => (r.val != vi && !g11Adj m2 m3 vi r.val)) =
        (List.finRange 11).filter (fun r : Fin 11 => decide (r ≠ vt ∧ ¬ C.Adj (e vt) (e r))) := by
      refine List.filter_congr fun r _ => ?_
      rw [← headj vt r]
      by_cases hr : r = vt <;> by_cases ha : C.Adj (e vt) (e r)
      · simp [vt, hr]
      · simp [vt, hr]
      · simp [ha]
      · have hne : r.val ≠ vi := fun h => hr (Fin.ext h)
        simp [hr, ha, hne]
    have hdeg_in_Uvt : ∀ s : Fin 11,
        degIn C (nonNbrs C M (e vt)) (e s) =
        ((List.range 11).filter (fun u => u != vi && !g11Adj m2 m3 vi u)).countP
          (fun u => g11Adj m2 m3 s.val u) := by
      intro s
      rw [degIn, nbrs, hUvt, filter_image, card_image_of_injective _ heinj]
      rw [← hrg11, List.filter_map, List.countP_map]
      simp only [Function.comp_def]
      rw [hf1_common]
      have hc1 : ((List.finRange 11).filter (fun r : Fin 11 => decide (r ≠ vt ∧ ¬ C.Adj (e vt) (e r)))).countP
          (fun r : Fin 11 => g11Adj m2 m3 s.val r.val) =
          ((List.finRange 11).filter (fun r : Fin 11 => decide (r ≠ vt ∧ ¬ C.Adj (e vt) (e r)))).countP
          (fun r : Fin 11 => decide (C.Adj (e s) (e r))) :=
        List.countP_congr fun r _ => by rw [headj s r]
      rw [hc1, List.countP_eq_length_filter, List.filter_filter, Finset.filter_filter,
          Finset.card_def, hfin11, Multiset.coe_card]
      congr 1
      refine List.filter_congr fun r _ => ?_
      by_cases h1 : r ≠ vt ∧ ¬ C.Adj (e vt) (e r) <;> by_cases h2 : C.Adj (e s) (e r) <;> simp [h1, h2]
    have hlhs : twoEdges C (nonNbrs C M (e vt)) =
        ∑ s ∈ Finset.univ.filter (fun s : Fin 11 => s ≠ vt ∧ ¬ C.Adj (e vt) (e s)),
          degIn C (nonNbrs C M (e vt)) (e s) := by
      calc twoEdges C (nonNbrs C M (e vt))
          = ∑ u ∈ (Finset.univ.filter (fun s : Fin 11 => s ≠ vt ∧ ¬ C.Adj (e vt) (e s))).image e,
              degIn C (nonNbrs C M (e vt)) u := by unfold twoEdges; rw [← hUvt]
        _ = ∑ s ∈ Finset.univ.filter (fun s : Fin 11 => s ≠ vt ∧ ¬ C.Adj (e vt) (e s)),
              degIn C (nonNbrs C M (e vt)) (e s) := sum_image (fun _ _ _ _ h => heinj h)
    have hsum_eq : ∑ s ∈ Finset.univ.filter (fun s : Fin 11 => s ≠ vt ∧ ¬ C.Adj (e vt) (e s)),
        degIn C (nonNbrs C M (e vt)) (e s) =
        (((List.range 11).filter (fun u => u != vi && !g11Adj m2 m3 vi u)).map
          (fun x => ((List.range 11).filter (fun u => u != vi && !g11Adj m2 m3 vi u)).countP
            (fun y => g11Adj m2 m3 x y))).sum := by
      have hL : (List.range 11).filter (fun u => u != vi && !g11Adj m2 m3 vi u) =
          ((List.finRange 11).filter (fun r : Fin 11 => decide (r ≠ vt ∧ ¬ C.Adj (e vt) (e r)))).map Fin.val := by
        rw [← hrg11, List.filter_map]; simp only [Function.comp_def]; rw [hf1_common]
      have hmap : (((List.range 11).filter (fun u => u != vi && !g11Adj m2 m3 vi u)).map
          (fun x => ((List.range 11).filter (fun u => u != vi && !g11Adj m2 m3 vi u)).countP
            (fun y => g11Adj m2 m3 x y))) =
          (((List.finRange 11).filter (fun r : Fin 11 => decide (r ≠ vt ∧ ¬ C.Adj (e vt) (e r)))).map
          (fun r : Fin 11 => degIn C (nonNbrs C M (e vt)) (e r))) := by
        conv_lhs => arg 2; rw [hL]
        rw [List.map_map]
        exact List.map_congr_left fun r _ => (hdeg_in_Uvt r).symm
      rw [hmap]
      change ((Finset.univ.filter (fun s : Fin 11 => s ≠ vt ∧ ¬ C.Adj (e vt) (e s))).val.map
        (fun r => degIn C (nonNbrs C M (e vt)) (e r))).sum = _
      rw [hfin11, Multiset.map_coe]; simp
    rw [hlhs, hsum_eq]
    exact hgood.2.1
  · simp only [g11GoodV, Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff, List.any_map,
      List.any_eq_true, Function.comp_apply, List.mem_filter, List.mem_range,
      Bool.not_eq_true', Bool.eq_false_iff, bne_iff_ne] at hgood
    obtain ⟨xi, ⟨hxi11, hxi_ne, hxi_na⟩, hxi_deg⟩ := hgood.2.2
    let xt : Fin 11 := ⟨xi, hxi11⟩
    have hxt_ne : xt ≠ vt := fun h => hxi_ne (congrArg Fin.val h)
    have hxt_na : ¬ C.Adj (e vt) (e xt) := fun h => hxi_na (by rw [← headj vt xt]; simp [h])
    have hxtU : e xt ∈ nonNbrs C M (e vt) :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hxt_ne (heinj h), heM xt⟩, hxt_na⟩
    refine ⟨e xt, hxtU, ?_⟩
    have hUvt : nonNbrs C M (e vt) =
        (Finset.univ.filter (fun s : Fin 11 => s ≠ vt ∧ ¬ C.Adj (e vt) (e s))).image e := by
      ext u; simp only [nonNbrs, mem_filter, mem_erase, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨hne, huM⟩, hna⟩
        rw [← heimg] at huM; obtain ⟨s, _, rfl⟩ := mem_image.mp huM
        exact ⟨s, ⟨fun h => hne (by rw [h]), hna⟩, rfl⟩
      · rintro ⟨s, ⟨hne, hna⟩, rfl⟩
        exact ⟨⟨fun h => hne (heinj h), heM s⟩, hna⟩
    rw [degIn, nbrs, hUvt, filter_image, card_image_of_injective _ heinj]
    have hdeg_eq : (Finset.univ.filter (fun s : Fin 11 => s ≠ vt ∧ ¬ C.Adj (e vt) (e s)) |>.filter
        (fun s => C.Adj (e xt) (e s))).card =
        ((List.range 11).filter (fun u => u != vi && !g11Adj m2 m3 vi u)).countP
          (fun u => g11Adj m2 m3 xi u) := by
      rw [← hrg11, List.filter_map, List.countP_map]
      have hf1 : (List.finRange 11).filter (fun r : Fin 11 => (r.val != vi && !g11Adj m2 m3 vi r.val)) =
          (List.finRange 11).filter (fun r : Fin 11 => decide (r ≠ vt ∧ ¬ C.Adj (e vt) (e r))) := by
        refine List.filter_congr fun r _ => ?_
        rw [← headj vt r]
        by_cases hr : r = vt <;> by_cases ha : C.Adj (e vt) (e r)
        · simp [vt, hr]
        · simp [vt, hr]
        · simp [ha]
        · have hne : r.val ≠ vi := fun h => hr (Fin.ext h)
          simp [hr, ha, hne]
      simp only [Function.comp_def]
      rw [hf1]
      have hc1 : ((List.finRange 11).filter (fun r : Fin 11 => decide (r ≠ vt ∧ ¬ C.Adj (e vt) (e r)))).countP
          (fun r : Fin 11 => g11Adj m2 m3 xi r.val) =
          ((List.finRange 11).filter (fun r : Fin 11 => decide (r ≠ vt ∧ ¬ C.Adj (e vt) (e r)))).countP
          (fun r : Fin 11 => decide (C.Adj (e xt) (e r))) :=
        List.countP_congr fun r _ => by rw [headj xt r]
      rw [hc1, List.countP_eq_length_filter, List.filter_filter, Finset.filter_filter,
          Finset.card_def, hfin11, Multiset.coe_card]
      congr 1
      refine List.filter_congr fun r _ => ?_
      by_cases h1 : r ≠ vt ∧ ¬ C.Adj (e vt) (e r) <;> by_cases h2 : C.Adj (e xt) (e r) <;> simp [h1, h2]
    rw [hdeg_eq]
    exact hxi_deg

-- Part 4: Every 11-vertex TF graph M with alpha <= 4 and twoEdges <= 34 embeds H0[0..7]
lemma embed_from_11_edges_le_17 {C : SimpleGraph (Fin 17)} (htf : C.CliqueFree 3)
    {v0 : Fin 17} {M : Finset (Fin 17)} (hMcard : M.card = 11)
    (hv0M : v0 ∉ M) (hv0na : ∀ u ∈ M, ¬ C.Adj v0 u)
    (hni : NoIndep C M 5) (h2eM : twoEdges C M ≤ 34) :
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j) := by
  have hdeg_le : ∀ u ∈ M, degIn C M u ≤ 4 := fun u _ => degIn_le_of_noIndep htf hni u
  have hdeg_ge : ∀ u ∈ M, 2 ≤ degIn C M u := fun u hu => by
    have := degIn_ge_of_noIndep4 htf hni hu; omega
  -- Helper: win from any y ∈ M of deg 2 with twoEdges (nonNbrs M y) ≤ 20
  have win_d2 : ∀ y ∈ M, degIn C M y = 2 → twoEdges C (nonNbrs C M y) ≤ 20 →
      ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
        (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j) := by
    intro y hyM hdy h2eU
    have hUcard : (nonNbrs C M y).card = 8 := by have := card_nbrs_add_nonNbrs C hyM; omega
    have hUsub := nonNbrs_subset C M y
    exact embed_from_8_edges_le_10 htf (by rintro rfl; exact hv0M hyM) (hv0na y hyM) hUcard
      (fun h => hv0M (hUsub h)) (by simp [nonNbrs])
      (fun u hu => hv0na u (hUsub hu)) (fun u hu => (mem_filter.mp hu).2)
      (noIndep_nonNbrs hni hyM) h2eU
  -- Helper: win from any y ∈ M of deg 3 with twoEdges (nonNbrs M y) ≤ 14 and a deg-≤1 vertex in nonNbrs M y
  have win_d3 : ∀ y ∈ M, degIn C M y = 3 → twoEdges C (nonNbrs C M y) ≤ 14 →
      (∃ a ∈ nonNbrs C M y, degIn C (nonNbrs C M y) a ≤ 1) →
      ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
        (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j) := by
    intro y hyM hdy h2eU ⟨a, haU, hda⟩
    have hUcard : (nonNbrs C M y).card = 7 := by have := card_nbrs_add_nonNbrs C hyM; omega
    have hUsub := nonNbrs_subset C M y
    exact embed_from_7_with_deg1 htf (by rintro rfl; exact hv0M hyM) (hv0na y hyM) hUcard
      (fun h => hv0M (hUsub h)) (by simp [nonNbrs])
      (fun u hu => hv0na u (hUsub hu)) (fun u hu => (mem_filter.mp hu).2)
      (noIndep_nonNbrs hni hyM) h2eU haU hda
  -- Helper: win from any y ∈ M of deg 3 with twoEdges (nonNbrs M y) ≤ 12 (automatic deg ≤ 1!)
  have win_d3_le12 : ∀ y ∈ M, degIn C M y = 3 → twoEdges C (nonNbrs C M y) ≤ 12 →
      ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
        (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j) := by
    intro y hyM hdy h2eU
    have hUcard : (nonNbrs C M y).card = 7 := by have := card_nbrs_add_nonNbrs C hyM; omega
    have hex1 : ∃ a ∈ nonNbrs C M y, degIn C (nonNbrs C M y) a ≤ 1 := by
      by_contra hno; push Not at hno
      have hge : 14 ≤ twoEdges C (nonNbrs C M y) := by
        unfold twoEdges
        calc 14 = ∑ _u ∈ nonNbrs C M y, 2 := by simp [hUcard]
          _ ≤ ∑ u ∈ nonNbrs C M y, degIn C (nonNbrs C M y) u := Finset.sum_le_sum fun u hu => hno u hu
      omega
    exact win_d3 y hyM hdy (by omega) hex1
  -- Partition M into D2, D3, D4
  set D2 : Finset (Fin 17) := M.filter (fun u => degIn C M u = 2)
  set D3 : Finset (Fin 17) := M.filter (fun u => degIn C M u = 3)
  set D4 : Finset (Fin 17) := M.filter (fun u => degIn C M u = 4)
  have hpart : D2.card + D3.card + D4.card = 11 := by
    have hd23 : Disjoint D2 D3 := Finset.disjoint_left.mpr fun u h2 h3 => by
      have := (mem_filter.mp h2).2; have := (mem_filter.mp h3).2; omega
    have hd23_4 : Disjoint (D2 ∪ D3) D4 := Finset.disjoint_left.mpr fun u h23 h4 => by
      have := (mem_filter.mp h4).2
      rcases mem_union.mp h23 with h2 | h3
      · have := (mem_filter.mp h2).2; omega
      · have := (mem_filter.mp h3).2; omega
    have hu : (D2 ∪ D3) ∪ D4 = M := by
      ext u; simp only [D2, D3, D4, mem_union, mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro huM; have h1 := hdeg_ge u huM; have h2 := hdeg_le u huM
        have : degIn C M u = 2 ∨ degIn C M u = 3 ∨ degIn C M u = 4 := by omega
        rcases this with h | h | h
        · exact Or.inl (Or.inl ⟨huM, h⟩)
        · exact Or.inl (Or.inr ⟨huM, h⟩)
        · exact Or.inr ⟨huM, h⟩
    rw [← card_union_of_disjoint hd23, ← card_union_of_disjoint hd23_4, hu, hMcard]
  have hsum : 2 * D2.card + 3 * D3.card + 4 * D4.card = twoEdges C M := by
    have hd23 : Disjoint D2 D3 := Finset.disjoint_left.mpr fun u h2 h3 => by
      have := (mem_filter.mp h2).2; have := (mem_filter.mp h3).2; omega
    have hd23_4 : Disjoint (D2 ∪ D3) D4 := Finset.disjoint_left.mpr fun u h23 h4 => by
      have := (mem_filter.mp h4).2
      rcases mem_union.mp h23 with h2 | h3
      · have := (mem_filter.mp h2).2; omega
      · have := (mem_filter.mp h3).2; omega
    have hu : (D2 ∪ D3) ∪ D4 = M := by
      ext u; simp only [D2, D3, D4, mem_union, mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro huM; have h1 := hdeg_ge u huM; have h2 := hdeg_le u huM
        have : degIn C M u = 2 ∨ degIn C M u = 3 ∨ degIn C M u = 4 := by omega
        rcases this with h | h | h
        · exact Or.inl (Or.inl ⟨huM, h⟩)
        · exact Or.inl (Or.inr ⟨huM, h⟩)
        · exact Or.inr ⟨huM, h⟩
    have s2 : ∑ u ∈ D2, degIn C M u = 2 * D2.card := by
      rw [Finset.sum_congr rfl fun u hu => (mem_filter.mp hu).2]; simp; ring
    have s3 : ∑ u ∈ D3, degIn C M u = 3 * D3.card := by
      rw [Finset.sum_congr rfl fun u hu => (mem_filter.mp hu).2]; simp; ring
    have s4 : ∑ u ∈ D4, degIn C M u = 4 * D4.card := by
      rw [Finset.sum_congr rfl fun u hu => (mem_filter.mp hu).2]; simp; ring
    calc 2 * D2.card + 3 * D3.card + 4 * D4.card
        = (∑ u ∈ D2, degIn C M u + ∑ u ∈ D3, degIn C M u) + ∑ u ∈ D4, degIn C M u := by rw [s2, s3, s4]
      _ = ∑ u ∈ (D2 ∪ D3) ∪ D4, degIn C M u := by rw [sum_union hd23_4, sum_union hd23]
      _ = twoEdges C M := by rw [hu]; rfl
  have heven := twoEdges_even C M
  -- Check if any y ∈ D2 directly wins!
  by_cases hwin2 : ∃ y ∈ D2, twoEdges C (nonNbrs C M y) ≤ 20
  · obtain ⟨y, hy2, hle⟩ := hwin2
    exact win_d2 y (mem_filter.mp hy2).1 (mem_filter.mp hy2).2 hle
  push Not at hwin2
  -- Check if any y ∈ D3 directly wins with ≤ 12!
  by_cases hwin3 : ∃ y ∈ D3, twoEdges C (nonNbrs C M y) ≤ 12
  · obtain ⟨y, hy3, hle⟩ := hwin3
    exact win_d3_le12 y (mem_filter.mp hy3).1 (mem_filter.mp hy3).2 hle
  push Not at hwin3
  -- From ¬hwin2, for every y ∈ D2, sum of neighbor degrees <= (twoEdges C M - 22) / 2!
  have hnb2 : ∀ y ∈ D2, ∑ w ∈ nbrs C M y, degIn C M w ≤ (twoEdges C M - 22) / 2 := by
    intro y hy2
    have h1 := hwin2 y hy2
    have h2 := twoEdges_nonNbrs htf (mem_filter.mp hy2).1
    omega
  have hnb3 : ∀ y ∈ D3, ∑ w ∈ nbrs C M y, degIn C M w ≤ (twoEdges C M - 14) / 2 := by
    intro y hy3
    have h1 := hwin3 y hy3
    have h2 := twoEdges_nonNbrs htf (mem_filter.mp hy3).1
    omega
  -- Also helper: deg_M(y) = deg_D2(y) + deg_D3(y) + deg_D4(y) and sum of neighbor degs = 2*d2 + 3*d3 + 4*d4
  have hdeg_split : ∀ y ∈ M,
      degIn C D2 y + degIn C D3 y + degIn C D4 y = degIn C M y ∧
      ∑ w ∈ nbrs C M y, degIn C M w = 2 * degIn C D2 y + 3 * degIn C D3 y + 4 * degIn C D4 y := by
    intro y _
    have hd23 : Disjoint (nbrs C D2 y) (nbrs C D3 y) := Finset.disjoint_left.mpr fun u h2 h3 => by
      have := (mem_filter.mp (mem_filter.mp h2).1).2; have := (mem_filter.mp (mem_filter.mp h3).1).2; omega
    have hd23_4 : Disjoint (nbrs C D2 y ∪ nbrs C D3 y) (nbrs C D4 y) := Finset.disjoint_left.mpr fun u h23 h4 => by
      have := (mem_filter.mp (mem_filter.mp h4).1).2
      rcases mem_union.mp h23 with h2 | h3
      · have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
      · have := (mem_filter.mp (mem_filter.mp h3).1).2; omega
    have hu : (nbrs C D2 y ∪ nbrs C D3 y) ∪ nbrs C D4 y = nbrs C M y := by
      ext u; simp only [nbrs, D2, D3, D4, mem_union, mem_filter]
      constructor
      · rintro ((⟨⟨h, _⟩, ha⟩ | ⟨⟨h, _⟩, ha⟩) | ⟨⟨h, _⟩, ha⟩) <;> exact ⟨h, ha⟩
      · rintro ⟨huM, ha⟩; have h1 := hdeg_ge u huM; have h2 := hdeg_le u huM
        have : degIn C M u = 2 ∨ degIn C M u = 3 ∨ degIn C M u = 4 := by omega
        rcases this with h | h | h
        · exact Or.inl (Or.inl ⟨⟨huM, h⟩, ha⟩)
        · exact Or.inl (Or.inr ⟨⟨huM, h⟩, ha⟩)
        · exact Or.inr ⟨⟨huM, h⟩, ha⟩
    refine ⟨?_, ?_⟩
    · simp only [degIn]
      rw [← card_union_of_disjoint hd23, ← card_union_of_disjoint hd23_4, hu]
    · rw [← hu, sum_union hd23_4, sum_union hd23]
      have s2 : ∑ w ∈ nbrs C D2 y, degIn C M w = 2 * degIn C D2 y := by
        rw [Finset.sum_congr rfl fun w hw => (mem_filter.mp (mem_nbrs.mp hw).1).2]; simp only [sum_const, smul_eq_mul]; rw [mul_comm]; rfl
      have s3 : ∑ w ∈ nbrs C D3 y, degIn C M w = 3 * degIn C D3 y := by
        rw [Finset.sum_congr rfl fun w hw => (mem_filter.mp (mem_nbrs.mp hw).1).2]; simp only [sum_const, smul_eq_mul]; rw [mul_comm]; rfl
      have s4 : ∑ w ∈ nbrs C D4 y, degIn C M w = 4 * degIn C D4 y := by
        rw [Finset.sum_congr rfl fun w hw => (mem_filter.mp (mem_nbrs.mp hw).1).2]; simp only [sum_const, smul_eq_mul]; rw [mul_comm]; rfl
      rw [s2, s3, s4]
  -- Case 1: twoEdges C M ≤ 28 (impossible since D2 nonempty and sum >= 4!)
  by_cases hle28 : twoEdges C M ≤ 28
  · exfalso
    have hD2pos : 0 < D2.card := by omega
    obtain ⟨y, hy2⟩ := Finset.card_pos.mp hD2pos
    have h1 := hnb2 y hy2
    have h2 := hdeg_split y (mem_filter.mp hy2).1
    have hdy := (mem_filter.mp hy2).2
    omega
  -- Case 2: twoEdges C M = 30
  by_cases heq30 : twoEdges C M = 30
  · exfalso
    -- Every y ∈ D2 has all 2 neighbors inside D2!
    have hD2_closed : ∀ y ∈ D2, degIn C D2 y = 2 := by
      intro y hy2
      have h1 := hnb2 y hy2
      have h2 := hdeg_split y (mem_filter.mp hy2).1
      have hdy := (mem_filter.mp hy2).2
      omega
    -- Wait: D2 has card >= 3 (since 2*D2 + 3*D3 + 4*D4 = 30 and sum = 11 -> D2 = D4 + 3 >= 3!)
    -- Actually, no edges between D2 and M \ D2, and D2 is 2-regular TF!
    -- By Mantel, D2.card >= 4 (since 2 * (2 * D2.card) <= D2.card ^ 2).
    have h2eD2 : twoEdges C D2 = 2 * D2.card := by
      unfold twoEdges; rw [Finset.sum_congr rfl hD2_closed]; simp; ring
    have hm2 := mantel_twoEdges htf D2
    rw [h2eD2] at hm2
    have hD2_ge4 : 4 ≤ D2.card := by nlinarith
    -- Also D2.card <= 7 (if D2.card >= 8, then D4 = D2 - 3 >= 5 -> D2 + D4 >= 13 > 11!)
    have hD2_le7 : D2.card ≤ 7 := by omega
    -- No edges between D2 and M \ D2!
    have hnc : ∀ u ∈ D2, ∀ w ∈ M \ D2, ¬ C.Adj u w := by
      intro u hu w hw hadj
      have h1 := hdeg_split u (mem_filter.mp hu).1
      have h2 := hD2_closed u hu
      have hdu := (mem_filter.mp hu).2
      have hwM := (mem_sdiff.mp hw).1
      have hwnot2 := (mem_sdiff.mp hw).2
      have hge := hdeg_ge w hwM; have hle := hdeg_le w hwM
      have h3or4 : degIn C M w = 3 ∨ degIn C M w = 4 := by
        by_contra h; exact hwnot2 (mem_filter.mpr ⟨hwM, by omega⟩)
      rcases h3or4 with h3 | h4
      · have : w ∈ nbrs C D3 u := mem_filter.mpr ⟨mem_filter.mpr ⟨hwM, h3⟩, hadj⟩
        have : 0 < degIn C D3 u := Finset.card_pos.mpr ⟨w, this⟩
        omega
      · have : w ∈ nbrs C D4 u := mem_filter.mpr ⟨mem_filter.mpr ⟨hwM, h4⟩, hadj⟩
        have : 0 < degIn C D4 u := Finset.card_pos.mpr ⟨w, this⟩
        omega
    -- D2 has card ∈ {4, 5, 6, 7}:
    -- If D2.card = 4 or 5: D2 has indep set of size 2 (by ramsey_3_2), and M \ D2 has card 7 or 6 >= 6 so indep set of size 3 (by ramsey_3_3) -> indep set of size 5!
    -- If D2.card = 6 or 7: D2 has indep set of size 3 (by ramsey_3_3), and M \ D2 has card 5 or 4 >= 3 so indep set of size 2 (by ramsey_3_2) -> indep set of size 5!
    have hD2sub : D2 ⊆ M := filter_subset _ _
    have hRc : (M \ D2).card = 11 - D2.card := by rw [card_sdiff_of_subset hD2sub, hMcard]
    have hex_union : ∀ a b : ℕ, a + b = 5 → ¬ NoIndep C D2 a → ¬ NoIndep C (M \ D2) b → False := by
      intro a b hab hna hnb
      unfold NoIndep at hna hnb; push Not at hna hnb
      obtain ⟨Ia, hIaS, hIac, hIai⟩ := hna
      obtain ⟨Ib, hIbS, hIbc, hIbi⟩ := hnb
      have hdisj : Disjoint Ia Ib := Finset.disjoint_left.mpr fun z za zb =>
        (mem_sdiff.mp (hIbS zb)).2 (hIaS za)
      apply hni (Ia ∪ Ib) (union_subset (hIaS.trans hD2sub) (hIbS.trans sdiff_subset))
        (by rw [card_union_of_disjoint hdisj, hIac, hIbc, hab])
      intro u hu v hv huv
      simp only [mem_coe, mem_union] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact hIai hu hv huv
      · exact hnc u (hIaS hu) v (hIbS hv)
      · exact fun h => hnc v (hIaS hv) u (hIbS hu) h.symm
      · exact hIbi hu hv huv
    by_cases h5 : D2.card ≤ 5
    · exact hex_union 2 3 rfl (ramsey_3_2 htf (by omega)) (ramsey_3_3 htf (by omega))
    · exact hex_union 3 2 rfl (ramsey_3_3 htf (by omega)) (ramsey_3_2 htf (by omega))
  -- Case 3: twoEdges C M = 32
  by_cases heq32 : twoEdges C M = 32
  · exfalso
    -- D2.card = D4.card + 1!
    have hrel : D2.card = D4.card + 1 := by omega
    -- For every y ∈ D2: sum of neighbor degs <= 5 -> deg_D4 y = 0 AND deg_D3 y <= 1!
    have hd2_props : ∀ y ∈ D2, degIn C D4 y = 0 ∧ degIn C D3 y ≤ 1 := by
      intro y hy2
      have h1 := hnb2 y hy2
      have h2 := hdeg_split y (mem_filter.mp hy2).1
      have hdy := (mem_filter.mp hy2).2
      omega
    -- For every y ∈ D3: sum of neighbor degs <= 9 -> deg_D4 y <= deg_D2 y (if deg_D4 >= 2 then sum >= 10!)
    have hd3_props : ∀ y ∈ D3, degIn C D4 y ≤ degIn C D2 y := by
      intro y hy3
      have h1 := hnb3 y hy3
      have h2 := hdeg_split y (mem_filter.mp hy3).1
      have hdy := (mem_filter.mp hy3).2
      omega
    -- Sum of degIn C D2 over D4 is 0!
    have he24 : ∑ w ∈ D4, degIn C D2 w = 0 := by
      rw [sum_degIn_comm]
      exact Finset.sum_eq_zero fun y hy2 => (hd2_props y hy2).1
    -- Sum of degIn C D3 over D4 <= D2.card!
    have he34 : ∑ w ∈ D4, degIn C D3 w ≤ D2.card := by
      rw [sum_degIn_comm]
      calc ∑ y ∈ D3, degIn C D4 y ≤ ∑ y ∈ D3, degIn C D2 y :=
            Finset.sum_le_sum fun y hy3 => hd3_props y hy3
        _ = ∑ y ∈ D2, degIn C D3 y := sum_degIn_comm C D3 D2
        _ ≤ ∑ _y ∈ D2, 1 := Finset.sum_le_sum fun y hy2 => (hd2_props y hy2).2
        _ = D2.card := by simp
    -- If D4.card = 0: D2.card = 1, so unique y ∈ D2 has degIn C D2 y = 0, contradicting degIn C D3 y <= 1!
    by_cases hD40 : D4.card = 0
    · have hD21 : D2.card = 1 := by omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hD21
      have hy2 : y ∈ D2 := hy ▸ mem_singleton_self y
      have hsp := hdeg_split y (mem_filter.mp hy2).1
      have hdy := (mem_filter.mp hy2).2
      have hp := hd2_props y hy2
      have h0 : degIn C D2 y = 0 := by
        rw [degIn, nbrs, hy, filter_singleton]
        simp
      omega
    · have h2eD4 : twoEdges C D4 + ∑ w ∈ D4, degIn C D3 w + ∑ w ∈ D4, degIn C D2 w = 4 * D4.card := by
        unfold twoEdges
        rw [← sum_add_distrib, ← sum_add_distrib]
        calc ∑ w ∈ D4, (degIn C D4 w + degIn C D3 w + degIn C D2 w)
            = ∑ w ∈ D4, degIn C M w := Finset.sum_congr rfl fun w hw => by
                have := (hdeg_split w (mem_filter.mp hw).1).1; omega
          _ = ∑ _w ∈ D4, 4 := Finset.sum_congr rfl fun w hw => (mem_filter.mp hw).2
          _ = 4 * D4.card := by simp; ring
      have hlow : 3 * D4.card - 1 ≤ twoEdges C D4 := by omega
      have hm := mantel_twoEdges htf D4
      have hD4le5 : D4.card ≤ 5 := by omega
      have hD4ge1 : 1 ≤ D4.card := Nat.pos_of_ne_zero hD40
      -- For 1 <= k <= 5, 2 * (3k - 1) <= k^2 is FALSE!
      interval_cases h : D4.card <;> omega
  -- Case 4: twoEdges C M = 34!
  have heq34 : twoEdges C M = 34 := by omega
  have hrel : D4.card = D2.card + 1 := by omega
  -- First show there MUST exist y ∈ D3 with twoEdges (nonNbrs C M y) = 14!
  have hex3 : ∃ y ∈ D3, twoEdges C (nonNbrs C M y) = 14 := by
    by_contra hno3
    push Not at hno3
    -- Then for every y ∈ D3, twoEdges (nonNbrs C M y) >= 16 (since even and > 12 and ≠ 14),
    -- so sum of neighbor degs <= 9!
    have hd3_le : ∀ y ∈ D3, degIn C D4 y ≤ degIn C D2 y ∧ degIn C D4 y ≤ 1 := by
      intro y hy3
      have h1 := hwin3 y hy3
      have h2 := hno3 y hy3
      have h3 := twoEdges_nonNbrs htf (mem_filter.mp hy3).1
      have h4 := twoEdges_even C (nonNbrs C M y)
      have h5 := hdeg_split y (mem_filter.mp hy3).1
      have hdy := (mem_filter.mp hy3).2
      omega
    have hd2_le : ∀ y ∈ D2, 2 * degIn C D4 y + degIn C D3 y ≤ 2 := by
      intro y hy2
      have h1 := hnb2 y hy2
      have h2 := hdeg_split y (mem_filter.mp hy2).1
      have hdy := (mem_filter.mp hy2).2
      omega
    have h24_34 : 2 * ∑ w ∈ D4, degIn C D2 w + ∑ w ∈ D2, degIn C D3 w ≤ 2 * D2.card := by
      rw [sum_degIn_comm C D4 D2, mul_sum, ← sum_add_distrib]
      calc ∑ y ∈ D2, (2 * degIn C D4 y + degIn C D3 y) ≤ ∑ _y ∈ D2, 2 :=
            Finset.sum_le_sum fun y hy2 => hd2_le y hy2
        _ = 2 * D2.card := by simp; ring
    have he34_le_23 : ∑ w ∈ D4, degIn C D3 w ≤ ∑ y ∈ D2, degIn C D3 y := by
      rw [sum_degIn_comm C D4 D3, sum_degIn_comm C D2 D3]
      exact Finset.sum_le_sum fun y hy3 => (hd3_le y hy3).1
    have he34_le_D3 : ∑ w ∈ D4, degIn C D3 w ≤ D3.card := by
      rw [sum_degIn_comm C D4 D3]
      calc ∑ y ∈ D3, degIn C D4 y ≤ ∑ _y ∈ D3, 1 := Finset.sum_le_sum fun y hy3 => (hd3_le y hy3).2
        _ = D3.card := by simp
    have h2eD4 : twoEdges C D4 + ∑ w ∈ D4, degIn C D3 w + ∑ w ∈ D4, degIn C D2 w = 4 * D4.card := by
      unfold twoEdges
      rw [← sum_add_distrib, ← sum_add_distrib]
      calc ∑ w ∈ D4, (degIn C D4 w + degIn C D3 w + degIn C D2 w)
          = ∑ w ∈ D4, degIn C M w := Finset.sum_congr rfl fun w hw => by
              have := (hdeg_split w (mem_filter.mp hw).1).1; omega
        _ = ∑ _w ∈ D4, 4 := Finset.sum_congr rfl fun w hw => (mem_filter.mp hw).2
        _ = 4 * D4.card := by simp; ring
    have hm := mantel_twoEdges htf D4
    have hD4_ge1 : 1 ≤ D4.card := by omega
    have hD4_le6 : D4.card ≤ 6 := by omega
    interval_cases h : D4.card <;> omega
  obtain ⟨y, hy3, h2eU⟩ := hex3
  have hyM := (mem_filter.mp hy3).1
  have hdy := (mem_filter.mp hy3).2
  by_cases hd1 : ∃ a ∈ nonNbrs C M y, degIn C (nonNbrs C M y) a ≤ 1
  · exact win_d3 y hyM hdy (by omega) hd1
  · push Not at hd1
    have hUcard : (nonNbrs C M y).card = 7 := by have := card_nbrs_add_nonNbrs C hyM; omega
    have hregU : ∀ u ∈ nonNbrs C M y, degIn C (nonNbrs C M y) u = 2 := by
      intro u hu
      have hge := hd1 u hu
      by_contra hne2
      have hgt : 3 ≤ degIn C (nonNbrs C M y) u := by omega
      have hsumgt : 15 ≤ twoEdges C (nonNbrs C M y) := by
        unfold twoEdges
        rw [← add_sum_erase _ _ hu]
        have hrest : 12 ≤ ∑ w ∈ (nonNbrs C M y).erase u, degIn C (nonNbrs C M y) w := by
          calc 12 = ∑ _w ∈ (nonNbrs C M y).erase u, 2 := by rw [sum_const, card_erase_of_mem hu, hUcard]; rfl
            _ ≤ ∑ w ∈ (nonNbrs C M y).erase u, degIn C (nonNbrs C M y) w :=
                Finset.sum_le_sum fun w hw => hd1 w (erase_subset _ _ hw)
        omega
      omega
    obtain ⟨v, hvM, hdv, h2eUv, ha⟩ := c7_escape_graph htf hMcard hni heq34
      (fun u hu => ⟨hdeg_ge u hu, hdeg_le u hu⟩) hyM hdy h2eU hregU
    exact win_d3 v hvM hdv h2eUv ha

-- Part 5: Main theorem on 17 vertices!
lemma main_h3 (C : SimpleGraph (Fin 17)) (htf : C.CliqueFree 3)
    (hdeg : ∀ v, 3 ≤ C.degree v ∧ C.degree v ≤ 5)
    (hni : ∀ I : Finset (Fin 17), I.card = 6 → ¬ C.IsIndepSet (I : Set (Fin 17))) :
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j) := by
  have hniU : NoIndep C Finset.univ 6 := fun I _ hcard hind => hni I hcard hind
  have hdegU : ∀ v : Fin 17, 3 ≤ degIn C Finset.univ v ∧ degIn C Finset.univ v ≤ 5 := fun v => by
    rw [degIn_univ]; exact hdeg v
  -- Case 1: Some vertex x has degree 3!
  by_cases h3 : ∃ x : Fin 17, degIn C Finset.univ x = 3
  · obtain ⟨x, hdx⟩ := h3
    set M := nonNbrs C Finset.univ x
    have hMcard : M.card = 13 := by
      dsimp [M]; have := card_nbrs_add_nonNbrs C (S := Finset.univ) (mem_univ x)
      simp only [card_univ, Fintype.card_fin] at this; omega
    have hniM : NoIndep C M 5 := noIndep_nonNbrs hniU (mem_univ x)
    have hregM : ∀ u ∈ M, degIn C M u = 4 := by
      intro u hu
      have h1 := degIn_le_of_noIndep htf hniM u
      have h2 := degIn_ge_of_noIndep4 htf hniM hu
      omega
    have h2eM : twoEdges C M = 52 := by
      unfold twoEdges; rw [Finset.sum_congr rfl hregM]; simp [hMcard]
    obtain ⟨y, hyM⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
    set U := nonNbrs C M y
    have hUcard : U.card = 8 := by
      dsimp [U]; have := card_nbrs_add_nonNbrs C hyM; rw [hregM y hyM, hMcard] at this; omega
    have h2eU : twoEdges C U = 20 := by
      have h := twoEdges_nonNbrs htf hyM
      have hs : ∑ w ∈ nbrs C M y, degIn C M w = 16 := by
        rw [Finset.sum_congr rfl fun w hw => hregM w (mem_nbrs.mp hw).1]
        simp only [sum_const, smul_eq_mul]
        change degIn C M y * 4 = 16
        rw [hregM y hyM]
      dsimp [U]; omega
    have hUsub := nonNbrs_subset C M y
    have hxM : x ∉ M := by simp [M, nonNbrs]
    have hxnaM : ∀ u ∈ M, ¬ C.Adj x u := fun u hu => (mem_filter.mp hu).2
    exact embed_from_8_edges_le_10 htf (by rintro rfl; exact hxM hyM) (hxnaM y hyM) hUcard
      (fun h => hxM (hUsub h)) (by simp [U, nonNbrs])
      (fun u hu => hxnaM u (hUsub hu)) (fun u hu => (mem_filter.mp hu).2)
      (noIndep_nonNbrs hniM hyM) (by omega)
  -- Case 2: Every vertex has degree 4 or 5!
  push Not at h3
  have hdeg45 : ∀ v : Fin 17, degIn C Finset.univ v = 4 ∨ degIn C Finset.univ v = 5 := fun v => by
    have := hdegU v; have := h3 v; omega
  set D4 : Finset (Fin 17) := Finset.univ.filter (fun v => degIn C Finset.univ v = 4)
  set D5 : Finset (Fin 17) := Finset.univ.filter (fun v => degIn C Finset.univ v = 5)
  have hdisj : Disjoint D4 D5 := Finset.disjoint_left.mpr fun v h4 h5 => by
    have := (mem_filter.mp h4).2; have := (mem_filter.mp h5).2; omega
  have hunion : D4 ∪ D5 = Finset.univ := by
    ext v; simp only [D4, D5, mem_union, mem_filter, mem_univ, true_and]
    exact iff_true_intro (hdeg45 v)
  have hcard45 : D4.card + D5.card = 17 := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  have h2e : twoEdges C Finset.univ = 85 - D4.card := by
    have s4 : ∑ v ∈ D4, degIn C Finset.univ v = 4 * D4.card := by
      rw [Finset.sum_congr rfl fun v hv => (mem_filter.mp hv).2]; simp; ring
    have s5 : ∑ v ∈ D5, degIn C Finset.univ v = 5 * D5.card := by
      rw [Finset.sum_congr rfl fun v hv => (mem_filter.mp hv).2]; simp; ring
    have htot : twoEdges C Finset.univ = 4 * D4.card + 5 * D5.card := by
      calc twoEdges C Finset.univ = ∑ v ∈ D4 ∪ D5, degIn C Finset.univ v := by unfold twoEdges; rw [hunion]
        _ = ∑ v ∈ D4, degIn C Finset.univ v + ∑ v ∈ D5, degIn C Finset.univ v := sum_union hdisj
        _ = 4 * D4.card + 5 * D5.card := by rw [s4, s5]
    omega
  have heven := twoEdges_even C Finset.univ
  have hk_odd : D4.card % 2 = 1 := by omega
  -- Helper for Case 2a: from any x ∈ D4 with twoEdges (nonNbrs univ x) ≤ 40, embed H0!
  have win_from_M12 : ∀ x ∈ D4, twoEdges C (nonNbrs C Finset.univ x) ≤ 40 →
      ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
        (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j) := by
    intro x hx4 h2eM
    set M := nonNbrs C Finset.univ x
    have hMcard : M.card = 12 := by
      dsimp [M]; have := card_nbrs_add_nonNbrs C (S := Finset.univ) (mem_univ x)
      rw [(mem_filter.mp hx4).2, card_univ, Fintype.card_fin] at this; omega
    have hniM : NoIndep C M 5 := noIndep_nonNbrs hniU (mem_univ x)
    have hdegM : ∀ u ∈ M, degIn C M u = 3 ∨ degIn C M u = 4 := fun u hu => by
      have h1 := degIn_le_of_noIndep htf hniM u
      have h2 := degIn_ge_of_noIndep4 htf hniM hu
      omega
    set M3 := M.filter (fun u => degIn C M u = 3)
    set M4 := M.filter (fun u => degIn C M u = 4)
    have hMdisj : Disjoint M3 M4 := Finset.disjoint_left.mpr fun u h3 h4 => by
      have := (mem_filter.mp h3).2; have := (mem_filter.mp h4).2; omega
    have hMunion : M3 ∪ M4 = M := by
      ext u; simp only [M3, M4, mem_union, mem_filter]
      exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h, fun h => by
        rcases hdegM u h with h3 | h4
        · exact Or.inl ⟨h, h3⟩
        · exact Or.inr ⟨h, h4⟩⟩
    have hMc : M3.card + M4.card = 12 := by rw [← card_union_of_disjoint hMdisj, hMunion, hMcard]
    have hMsum : 3 * M3.card + 4 * M4.card = twoEdges C M := by
      have s3 : ∑ u ∈ M3, degIn C M u = 3 * M3.card := by
        rw [Finset.sum_congr rfl fun u hu => (mem_filter.mp hu).2]; simp; ring
      have s4 : ∑ u ∈ M4, degIn C M u = 4 * M4.card := by
        rw [Finset.sum_congr rfl fun u hu => (mem_filter.mp hu).2]; simp; ring
      calc 3 * M3.card + 4 * M4.card
          = ∑ u ∈ M3, degIn C M u + ∑ u ∈ M4, degIn C M u := by rw [s3, s4]
        _ = ∑ u ∈ M3 ∪ M4, degIn C M u := (sum_union hMdisj).symm
        _ = twoEdges C M := by rw [hMunion]; rfl
    have hM3ge8 : 8 ≤ M3.card := by omega
    -- Find y ∈ M3 with twoEdges (nonNbrs C M y) ≤ 20!
    have hex_y : ∃ y ∈ M3, twoEdges C (nonNbrs C M y) ≤ 20 := by
      by_cases h10 : 10 ≤ M3.card
      · obtain ⟨y, hy3⟩ := Finset.card_pos.mp (by omega : 0 < M3.card)
        refine ⟨y, hy3, ?_⟩
        have h1 := twoEdges_nonNbrs htf (mem_filter.mp hy3).1
        have hs : 9 ≤ ∑ w ∈ nbrs C M y, degIn C M w := by
          calc 9 = ∑ _w ∈ nbrs C M y, 3 := by
                simp only [sum_const, smul_eq_mul]; change 9 = degIn C M y * 3
                rw [(mem_filter.mp hy3).2]
            _ ≤ ∑ w ∈ nbrs C M y, degIn C M w := Finset.sum_le_sum fun w hw => by
                rcases hdegM w (mem_filter.mp hw).1 with h | h <;> omega
        omega
      · have hM3eq8 : M3.card = 8 := by have := twoEdges_even C M; omega
        have hM4eq4 : M4.card = 4 := by omega
        -- Some y ∈ M3 has a neighbor in M4 (otherwise M4 has 4 vertices of deg 4 inside M4, impossible!)
        have hex : ∃ y ∈ M3, 0 < degIn C M4 y := by
          by_contra hno; push Not at hno
          have h0 : ∑ u ∈ M4, degIn C M3 u = 0 := by
            rw [sum_degIn_comm]
            exact Finset.sum_eq_zero fun y hy3 => Nat.le_zero.mp (hno y hy3)
          have h2e4 : twoEdges C M4 = 16 := by
            unfold twoEdges
            have h1 : ∀ u ∈ M4, degIn C M4 u = 4 := by
              intro u hu
              have hle0 : degIn C M3 u = 0 :=
                Nat.eq_zero_of_le_zero (by rw [← h0]; exact single_le_sum (fun _ _ => Nat.zero_le _) hu)
              have heq : nbrs C M4 u = nbrs C M u := by
                ext w; simp only [nbrs, mem_filter]
                constructor
                · rintro ⟨hw4, ha⟩; exact ⟨(mem_filter.mp hw4).1, ha⟩
                · rintro ⟨hwM, ha⟩
                  refine ⟨mem_filter.mpr ⟨hwM, ?_⟩, ha⟩
                  rcases hdegM w hwM with h3 | h4
                  · exfalso
                    have : w ∈ nbrs C M3 u := mem_filter.mpr ⟨mem_filter.mpr ⟨hwM, h3⟩, ha⟩
                    have : 0 < degIn C M3 u := Finset.card_pos.mpr ⟨w, this⟩
                    omega
                  · exact h4
              rw [degIn, heq, ← degIn, (mem_filter.mp hu).2]
            rw [Finset.sum_congr rfl h1]; simp [hM4eq4]
          have hm := mantel_twoEdges htf M4
          rw [hM4eq4, h2e4] at hm; omega
        obtain ⟨y, hy3, hyM4⟩ := hex
        obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hyM4
        have hw0M4 : w0 ∈ M4 := (mem_filter.mp hw0).1
        have hw0_in : w0 ∈ nbrs C M y := mem_filter.mpr ⟨(mem_filter.mp hw0M4).1, (mem_filter.mp hw0).2⟩
        refine ⟨y, hy3, ?_⟩
        have h1 := twoEdges_nonNbrs htf (mem_filter.mp hy3).1
        have hs : 10 ≤ ∑ w ∈ nbrs C M y, degIn C M w := by
          rw [← add_sum_erase _ _ hw0_in, (mem_filter.mp hw0M4).2]
          have hrest : 6 ≤ ∑ w ∈ (nbrs C M y).erase w0, degIn C M w := by
            calc 6 = ∑ _w ∈ (nbrs C M y).erase w0, 3 := by
                  rw [sum_const, smul_eq_mul, card_erase_of_mem hw0_in]
                  change 6 = (degIn C M y - 1) * 3
                  rw [(mem_filter.mp hy3).2]
              _ ≤ ∑ w ∈ (nbrs C M y).erase w0, degIn C M w := Finset.sum_le_sum fun w hw => by
                  rcases hdegM w (mem_filter.mp (erase_subset _ _ hw)).1 with h | h <;> omega
          omega
        omega
    obtain ⟨y, hy3, h2eU⟩ := hex_y
    have hyM := (mem_filter.mp hy3).1
    have hUcard : (nonNbrs C M y).card = 8 := by
      have := card_nbrs_add_nonNbrs C hyM; rw [(mem_filter.mp hy3).2, hMcard] at this; omega
    have hUsub := nonNbrs_subset C M y
    have hxM : x ∉ M := by simp [M, nonNbrs]
    have hxnaM : ∀ u ∈ M, ¬ C.Adj x u := fun u hu => (mem_filter.mp hu).2
    exact embed_from_8_edges_le_10 htf (by rintro rfl; exact hxM hyM) (hxnaM y hyM) hUcard
      (fun h => hxM (hUsub h)) (by simp [nonNbrs])
      (fun u hu => hxnaM u (hUsub hu)) (fun u hu => (mem_filter.mp hu).2)
      (noIndep_nonNbrs hniM hyM) h2eU
  -- Case 2a: D4.card ≥ 11
  by_cases hk11 : 11 ≤ D4.card
  · by_cases hk13 : 13 ≤ D4.card
    · obtain ⟨x, hx4⟩ := Finset.card_pos.mp (by omega : 0 < D4.card)
      have h2eM : twoEdges C (nonNbrs C Finset.univ x) ≤ 40 := by
        have h := twoEdges_nonNbrs htf (S := Finset.univ) (mem_univ x)
        have hs : 16 ≤ ∑ w ∈ nbrs C Finset.univ x, degIn C Finset.univ w := by
          calc 16 = ∑ _w ∈ nbrs C Finset.univ x, 4 := by
                simp only [sum_const, smul_eq_mul]; change 16 = degIn C Finset.univ x * 4
                rw [(mem_filter.mp hx4).2]
            _ ≤ ∑ w ∈ nbrs C Finset.univ x, degIn C Finset.univ w :=
                Finset.sum_le_sum fun w _ => by rcases hdeg45 w with h | h <;> omega
        omega
      exact win_from_M12 x hx4 h2eM
    · -- D4.card = 11, D5.card = 6! Some x ∈ D4 has a neighbor in D5!
      have hk11eq : D4.card = 11 := by omega
      have hD5eq6 : D5.card = 6 := by omega
      have hex_edge : ∃ x ∈ D4, ∃ u ∈ D5, C.Adj x u := by
        by_contra hno; push Not at hno
        -- Then every u ∈ D5 has all 5 neighbors in D5 -> twoEdges D5 = 30, violating Mantel 60 <= 36!
        have h2e5 : twoEdges C D5 = 30 := by
          unfold twoEdges
          have h1 : ∀ u ∈ D5, degIn C D5 u = 5 := by
            intro u hu
            have heq : nbrs C D5 u = nbrs C Finset.univ u := by
              ext w; simp only [nbrs, mem_filter, mem_univ, true_and]
              exact ⟨fun ⟨hw5, ha⟩ => ha, fun ha => ⟨by
                rcases hdeg45 w with h4 | h5
                · exact absurd ha.symm (hno w (mem_filter.mpr ⟨mem_univ w, h4⟩) u hu)
                · exact mem_filter.mpr ⟨mem_univ w, h5⟩, ha⟩⟩
            rw [degIn, heq, ← degIn, (mem_filter.mp hu).2]
          rw [Finset.sum_congr rfl h1]; simp [hD5eq6]
        have hm := mantel_twoEdges htf D5
        rw [hD5eq6, h2e5] at hm; omega
      obtain ⟨x, hx4, u0, hu05, hxu0⟩ := hex_edge
      have hu0_in : u0 ∈ nbrs C Finset.univ x := mem_filter.mpr ⟨mem_univ u0, hxu0⟩
      have h2eM : twoEdges C (nonNbrs C Finset.univ x) ≤ 40 := by
        have h := twoEdges_nonNbrs htf (S := Finset.univ) (mem_univ x)
        have hs : 17 ≤ ∑ w ∈ nbrs C Finset.univ x, degIn C Finset.univ w := by
          rw [← add_sum_erase _ _ hu0_in, (mem_filter.mp hu05).2]
          have hrest : 12 ≤ ∑ w ∈ (nbrs C Finset.univ x).erase u0, degIn C Finset.univ w := by
            calc 12 = ∑ _w ∈ (nbrs C Finset.univ x).erase u0, 4 := by
                  rw [sum_const, smul_eq_mul, card_erase_of_mem hu0_in]
                  change 12 = (degIn C Finset.univ x - 1) * 4
                  rw [(mem_filter.mp hx4).2]
              _ ≤ ∑ w ∈ (nbrs C Finset.univ x).erase u0, degIn C Finset.univ w :=
                  Finset.sum_le_sum fun w _ => by rcases hdeg45 w with h | h <;> omega
          omega
        omega
      exact win_from_M12 x hx4 h2eM
  -- Case 2b: D4.card ≤ 9 (so D4.card ∈ {1, 3, 5, 7, 9})!
  -- Double count edges between D4 and D5: exists v ∈ D5 with degIn C D4 v ≤ (D4.card - 1) / 2!
  have hex_v : ∃ v ∈ D5, degIn C D4 v ≤ (D4.card - 1) / 2 := by
    by_contra hno; push Not at hno
    have hsum_le : ∑ v ∈ D5, degIn C D4 v ≤ 4 * D4.card := by
      rw [sum_degIn_comm]
      calc ∑ x ∈ D4, degIn C D5 x ≤ ∑ x ∈ D4, degIn C Finset.univ x :=
            Finset.sum_le_sum fun x _ => card_le_card (filter_subset_filter _ (subset_univ _))
        _ = ∑ _x ∈ D4, 4 := Finset.sum_congr rfl fun x hx => (mem_filter.mp hx).2
        _ = 4 * D4.card := by simp; ring
    have hsum_ge : D5.card * ((D4.card + 1) / 2) ≤ ∑ v ∈ D5, degIn C D4 v := by
      calc D5.card * ((D4.card + 1) / 2) = ∑ _v ∈ D5, ((D4.card + 1) / 2) := by simp
        _ ≤ ∑ v ∈ D5, degIn C D4 v := Finset.sum_le_sum fun v hv => by have := hno v hv; omega
    have hk_le9 : D4.card ≤ 9 := by omega
    interval_cases hk : D4.card <;> omega
  obtain ⟨v, hv5, hqv⟩ := hex_v
  set M := nonNbrs C Finset.univ v
  have hMcard : M.card = 11 := by
    dsimp [M]; have := card_nbrs_add_nonNbrs C (S := Finset.univ) (mem_univ v)
    rw [(mem_filter.mp hv5).2, card_univ, Fintype.card_fin] at this; omega
  have h2eM : twoEdges C M ≤ 34 := by
    have h := twoEdges_nonNbrs htf (S := Finset.univ) (mem_univ v)
    -- ∑ w ∈ N(v), deg(w) = 25 - degIn C D4 v
    have hpartN : nbrs C D4 v ∪ nbrs C D5 v = nbrs C Finset.univ v := by
      ext w; simp only [nbrs, D4, D5, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨_, ha⟩ | ⟨_, ha⟩) <;> exact ha
      · intro ha; rcases hdeg45 w with h4 | h5
        · exact Or.inl ⟨h4, ha⟩
        · exact Or.inr ⟨h5, ha⟩
    have hdisjN : Disjoint (nbrs C D4 v) (nbrs C D5 v) := Finset.disjoint_left.mpr fun w h4 h5 => by
      have := (mem_filter.mp (mem_filter.mp h4).1).2; have := (mem_filter.mp (mem_filter.mp h5).1).2; omega
    have hcardN : degIn C D4 v + degIn C D5 v = 5 := by
      simp only [degIn]; rw [← card_union_of_disjoint hdisjN, hpartN]
      exact (mem_filter.mp hv5).2
    have hsumN : ∑ w ∈ nbrs C Finset.univ v, degIn C Finset.univ w =
        4 * degIn C D4 v + 5 * degIn C D5 v := by
      rw [← hpartN, sum_union hdisjN]
      have s4 : ∑ w ∈ nbrs C D4 v, degIn C Finset.univ w = 4 * degIn C D4 v := by
        rw [Finset.sum_congr rfl fun w hw => (mem_filter.mp (mem_nbrs.mp hw).1).2]; simp only [sum_const, smul_eq_mul]; rw [mul_comm]; rfl
      have s5 : ∑ w ∈ nbrs C D5 v, degIn C Finset.univ w = 5 * degIn C D5 v := by
        rw [Finset.sum_congr rfl fun w hw => (mem_filter.mp (mem_nbrs.mp hw).1).2]; simp only [sum_const, smul_eq_mul]; rw [mul_comm]; rfl
      rw [s4, s5]
    dsimp [M]; omega
  exact embed_from_11_edges_le_17 htf hMcard (by simp [M, nonNbrs])
    (fun u hu => (mem_filter.mp hu).2) (noIndep_nonNbrs hniU (mem_univ v)) h2eM

end OMA.Erdos1182H3

theorem OMA.solution :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro C htf hdeg hni _ _
  exact OMA.Erdos1182H3.main_h3 C htf hdeg hni
