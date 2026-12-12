import OMAReductions.R_mo_514705_R1_H2_R1_H2_R2

/-!
A pair of points can work together even when neither admits a matching on its own.
Within each of the three classes of rows missing at least one point, match nonempty
rows to supersets containing both points. For a fixed monomial, sum the excesses at
the two points. If it uses neither, the mixed classes cancel. If it uses one, only
one mixed class needs to be matched. Thus the pair suffices at every positive degree.

In the six-generator case, try recovering a row missing a degree-three point by
remembering all outside generators contained in its extension. A failure involves
exactly two outside generators. Their residual supports force a second degree-three
point sharing two generator indices with the first one.

The use of signatures and compressed small generators follows @AlexxRussell's
reduction (PR #171234).
-/

namespace PairedColumns
open Finset
open scoped Classical

variable {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k l : α}

private def Matches (F : Finset (Finset α)) (k l : α) : Prop :=
  ∃ f : Finset α → Finset α,
    (∀ A ∈ F, A.Nonempty → (k ∉ A ∨ l ∉ A) →
      f A ∈ F ∧ k ∈ f A ∧ l ∈ f A ∧ A ⊆ f A) ∧
    ∀ A ∈ F, ∀ B ∈ F, (k ∈ A ↔ k ∈ B) → (l ∈ A ↔ l ∈ B) →
      A.Nonempty → B.Nonempty → (k ∉ A ∨ l ∉ A) → f A = f B → A = B

private noncomputable def coeff (k : α) (A C : Finset α) : ℝ :=
  if k ∈ C then 0 else if k ∈ A then 1 else -1

private lemma pair_coeff (h : Matches F k l) (C : Finset α) (hne : C.Nonempty) :
    0 ≤ ∑ A ∈ F.filter (C ⊆ ·), (coeff k A C + coeff l A C) := by
  obtain ⟨f,hf,hinj⟩ := h
  let S := F.filter (C ⊆ ·)
  let P := S.filter (fun A => k ∈ A ∧ l ∈ A)
  let N := S.filter (fun A => (k ∈ A ↔ k ∈ C) ∧ (l ∈ A ↔ l ∈ C))
  by_cases both : k ∈ C ∧ l ∈ C
  · simp [coeff,both.1,both.2]
  have props (A) (ha : A ∈ N) : A ∈ F ∧ C ⊆ A ∧ A.Nonempty ∧ (k ∉ A ∨ l ∉ A) ∧
      (k ∈ A ↔ k ∈ C) ∧ (l ∈ A ↔ l ∈ C) := by
    obtain ⟨hS, he⟩ := mem_filter.mp ha
    obtain ⟨hF,hC⟩ := mem_filter.mp hS
    exact ⟨hF,hC,hne.mono hC,by tauto,he⟩
  have card : N.card ≤ P.card := by
    apply card_le_card_of_injOn f
    · intro A ha
      obtain ⟨hA,hC,hne,hmiss,_⟩ := props _ ha
      obtain ⟨hF,hk,hl,hsub⟩ := hf _ hA hne hmiss
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hF,hC.trans hsub⟩,hk,hl⟩
    · intro A ha B hb eq
      obtain ⟨hA,_,na,hmiss,ka,la⟩ := props _ ha
      obtain ⟨hB,_,nb,_,kb,lb⟩ := props _ hb
      exact hinj _ hA _ hB (ka.trans kb.symm) (la.trans lb.symm) na nb hmiss eq
  let c : ℝ := if k ∈ C ∨ l ∈ C then 1 else 2
  have hcn : 0 ≤ c := by unfold c; split <;> norm_num
  have bound : 0 ≤ c * ((P.card : ℝ) - N.card) :=
    mul_nonneg hcn (sub_nonneg.mpr (by exact_mod_cast card))
  apply bound.trans
  apply le_of_eq
  unfold P N
  rw [← sum_boole, ← sum_boole, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro A hA
  have hs := (mem_filter.mp hA).2
  have hk : k ∈ C → k ∈ A := fun hk => hs hk
  have hl : l ∈ C → l ∈ A := fun hl => hs hl
  unfold c coeff
  by_cases ka : k ∈ A <;> by_cases la : l ∈ A <;> by_cases kc : k ∈ C <;>
    by_cases lc : l ∈ C <;> norm_num [ka,la,kc,lc] <;> tauto

private noncomputable def excess (F : Finset (Finset α)) (k : α) (m : ℕ)
    (w : Finset α → ℝ) : ℝ :=
  (∑ A ∈ F.filter (k ∈ ·), ∑ C ∈ (A.erase k).powersetCard m, w C) -
    ∑ A ∈ F.filter (k ∉ ·), ∑ C ∈ A.powersetCard m, w C

private lemma excess_eq [Fintype α] (F : Finset (Finset α)) (k : α) (m : ℕ)
    (w : Finset α → ℝ) : excess F k m w =
    ∑ C ∈ univ.powersetCard m, (∑ A ∈ F.filter (C ⊆ ·), coeff k A C) * w C := by
  have expansion (A : Finset α) : A.powersetCard m =
      (univ.powersetCard m).filter (· ⊆ A) := by
    ext C
    simp [mem_powersetCard, and_comm]
  unfold excess
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  simp_rw [sum_mul, sum_filter]
  rw [sum_comm (s := univ.powersetCard m)]
  apply sum_congr rfl
  intro A _
  rw [expansion (A.erase k), expansion A, sum_filter, sum_filter]
  by_cases h : k ∈ A
  · simp only [h, not_true_eq_false, if_false, if_true, sub_zero]
    apply sum_congr rfl
    intro C _
    by_cases hC : C ⊆ A <;> by_cases hk : k ∈ C <;> simp [coeff,subset_erase,hC,hk,h]
  · simp only [h, not_false_eq_true, if_true, if_false, zero_sub, ← sum_neg_distrib]
    apply sum_congr rfl
    intro C _
    by_cases hC : C ⊆ A
    · have hk : k ∉ C := fun ht => h (hC ht)
      simp [coeff,hC,h,hk]
    · simp [hC]

private lemma pair_weight [Fintype α] (h : Matches F k l) (m : ℕ) (hm : 0 < m)
    (w : Finset α → ℝ) (hw : ∀ C, 0 ≤ w C) : ∃ p, 0 ≤ excess F p m w := by
  have hsum : 0 ≤ excess F k m w + excess F l m w := by
    rw [excess_eq, excess_eq, ← sum_add_distrib]
    apply sum_nonneg
    intro C hC
    rw [← add_mul, ← sum_add_distrib]
    exact mul_nonneg (pair_coeff h C (card_pos.mp ((mem_powersetCard.mp hC).2.symm ▸ hm))) (hw C)
  by_cases e : 0 ≤ excess F k m w
  · exact ⟨k,e⟩
  · exact ⟨l,by linarith⟩

private abbrev Idx := Fin 6
variable {G : Idx → Finset α}

private def sig (G : Idx → Finset α) (x : α) : Finset Idx := univ.filter (fun i => x ∈ G i)

@[simp] private lemma in_sig {i : Idx} {x : α} : i ∈ sig G x ↔ x ∈ G i := by simp [sig]

private def outside (G : Idx → Finset α) (k l : α) (A : Finset α) : Finset Idx :=
  univ.filter fun i => k ∉ G i ∧ l ∉ G i ∧ ¬G i ⊆ A

@[simp] private lemma out_iff {i : Idx} {A : Finset α} :
    i ∈ outside G k l A ↔ k ∉ G i ∧ l ∉ G i ∧ ¬G i ⊆ A := by simp [outside]

private structure Rows (F : Finset (Finset α)) (G : Idx → Finset α) : Prop where
  gen : ∀ i, G i ∈ F
  rep : ∀ A ∈ F, ∃ I, A = Finset.biUnion I G
  add : ∀ A ∈ F, ∀ i, A ∪ G i ∈ F
  deg : ∀ x, (sig G x).card ≤ 3

private lemma small (R : Rows F G) (i : Idx) (h : (G i).Nonempty)
    (few : ((G i).image (sig G)).card ≤ 2) : ∃ k l, Matches F k l := by
  obtain ⟨k,hk⟩ := h
  have hki := mem_image_of_mem (sig G) hk
  have ex : ∃ l ∈ G i, ∀ t ∈ G i, sig G t = sig G k ∨ sig G t = sig G l := by
    by_cases hex : ∃ l ∈ G i, sig G l ≠ sig G k
    · obtain ⟨l,hl,hne⟩ := hex
      have e : ({sig G l,sig G k} : Finset (Finset Idx)) = (G i).image (sig G) :=
        eq_of_subset_of_card_le (by simp [insert_subset_iff,mem_image_of_mem (sig G) hl,hki])
          (by simpa [hne] using few)
      refine ⟨l,hl,fun t ht => ?_⟩
      have hm := mem_image_of_mem (sig G) ht
      rw [← e, mem_insert, mem_singleton] at hm
      exact hm.symm
    · exact ⟨k,hk,fun t ht => Or.inl (by by_contra hn; exact hex ⟨t,ht,hn⟩)⟩
  obtain ⟨l,hl,hall⟩ := ex
  have sat {t x : α} (e : sig G t = sig G x) (A) (hA : A ∈ F) : t ∈ A ↔ x ∈ A := by
    obtain ⟨I,rfl⟩ := R.rep A hA
    simp only [mem_biUnion,← in_sig,e]
  refine ⟨k,l,fun A => A ∪ G i,fun A hA _ _ =>
    ⟨R.add A hA i,mem_union_right _ hk,mem_union_right _ hl,subset_union_left⟩,?_⟩
  intro A ha B hb ke le _ _ _ e
  ext t
  by_cases ht : t ∈ G i
  · rcases hall t ht with h | h
    · exact (sat h A ha).trans (ke.trans (sat h B hb).symm)
    · exact (sat h A ha).trans (le.trans (sat h B hb).symm)
  · simpa [ht] using (Finset.ext_iff.mp e t)

private def Extends (F : Finset (Finset α)) (G : Idx → Finset α) (k l : α)
    (A B : Finset α) : Prop := B ∈ F ∧ k ∈ B ∧ l ∈ B ∧ A ⊆ B ∧
      ∀ i ∈ outside G k l A, ¬G i ⊆ B

private lemma recover (R : Rows F G)
    (uniq : ∀ i j, k ∈ G i → l ∉ G i → k ∈ G j → l ∉ G j → i = j)
    (A B : Finset α) (ha : A ∈ F) (hb : B ∈ F)
    (ke : k ∈ A ↔ k ∈ B) (le : l ∈ A ↔ l ∈ B) (hn : k ∉ A ∨ l ∉ A)
    (out : ∀ i, k ∉ G i → l ∉ G i → G i ⊆ A → G i ⊆ B)
    (rev : ∀ i j, l ∈ G i → k ∉ G i → l ∈ G j → k ∉ G j → i = j) : A ⊆ B := by
  obtain ⟨I,rfl⟩ := R.rep A ha
  obtain ⟨J,rfl⟩ := R.rep B hb
  intro t ht
  obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
  have sub : G i ⊆ I.biUnion G := fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
  by_cases hk : k ∈ G i
  · obtain ⟨j,hj,hkj⟩ := mem_biUnion.mp (ke.mp (sub hk))
    have n := hn.resolve_left (not_not.mpr (sub hk))
    have e := uniq i j hk (fun h => n (sub h)) hkj (fun h => n (le.mpr (mem_biUnion.mpr ⟨j,hj,h⟩)))
    exact mem_biUnion.mpr ⟨i,e.symm ▸ hj,ht⟩
  by_cases hl : l ∈ G i
  · obtain ⟨j,hj,hlj⟩ := mem_biUnion.mp (le.mp (sub hl))
    have n := hn.resolve_right (not_not.mpr (sub hl))
    have e := rev i j hl hk hlj (fun h => n (ke.mpr (mem_biUnion.mpr ⟨j,hj,h⟩)))
    exact mem_biUnion.mpr ⟨i,e.symm ▸ hj,ht⟩
  exact out i hk hl sub ht

private lemma match_of_extension (R : Rows F G)
    (uniq : ∀ i j, k ∈ G i → l ∉ G i → k ∈ G j → l ∉ G j → i = j)
    (rev : ∀ i j, l ∈ G i → k ∉ G i → l ∈ G j → k ∉ G j → i = j)
    (extend : ∀ A ∈ F, A.Nonempty → (k ∉ A ∨ l ∉ A) → ∃ B, Extends F G k l A B) :
    Matches F k l := by
  choose! f hf using extend
  refine ⟨f,?_,?_⟩
  · intro A ha an hn
    obtain ⟨hb,hk,hl,hs,_⟩ := hf A ha an hn
    exact ⟨hb,hk,hl,hs⟩
  · intro A ha B hb ke le na nb hn eq
    have hn' : k ∉ B ∨ l ∉ B := by tauto
    obtain ⟨_,_,_,sa,oa⟩ := hf A ha na hn
    obtain ⟨_,_,_,sb,ob⟩ := hf B hb nb hn'
    rw [eq] at sa oa
    apply Subset.antisymm
    · apply recover R uniq A B ha hb ke le hn _ rev
      intro i hi hj hs
      by_contra h
      exact ob i (out_iff.mpr ⟨hi,hj,h⟩) (hs.trans sa)
    · apply recover R uniq B A hb ha ke.symm le.symm hn' _ rev
      intro i hi hj hs
      by_contra h
      exact oa i (out_iff.mpr ⟨hi,hj,h⟩) (hs.trans sb)

private lemma one_of_bound {P : Finset (Finset Idx)} {D : Finset Idx} {b : ℕ}
    (size : b ≤ D.card) (bound : ∀ s ∈ P, s.card ≤ b)
    (sub : ∀ s ∈ P, D ⊆ s) : P.card ≤ 1 := by
  have e (s) (hs : s ∈ P) : D = s := eq_of_subset_of_card_le (sub s hs) ((bound s hs).trans size)
  exact card_le_one.mpr (fun s hs t ht => (e s hs).symm.trans (e t ht))

private lemma many_force {P Q : Finset (Finset Idx)} {T : Finset Idx}
    (ps : ∀ p ∈ P, p.card ≤ 3) (qs : ∀ q ∈ Q, q.card ≤ 3)
    (qn : Q.Nonempty) (ts : T.card = 5) (cov : ∀ p ∈ P, ∀ q ∈ Q, T ⊆ p ∪ q)
    (big : ¬ P.card ≤ 1) : (∃ p ∈ P, p.card = 3) ∧ Q.card ≤ 1 := by
  constructor
  · by_contra! h
    obtain ⟨q,hq⟩ := qn
    have many : 2 ≤ (T \ q).card := by
      have i : T ⊆ (T \ q) ∪ q := by intro x; simp; tauto
      have := (card_le_card i).trans (card_union_le _ _)
      have := qs q hq
      omega
    apply big (one_of_bound many (fun p hp => by have := ps p hp; have := h p hp; omega) ?_)
    intro p hp x hx
    exact (mem_union.mp (cov p hp q hq (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
  · rw [card_le_one] at big
    push Not at big
    obtain ⟨a,ha,b,hb,hne⟩ := big
    have inter : (a ∩ b).card ≤ 2 := by
      by_contra! h
      exact hne ((eq_of_subset_of_card_le inter_subset_left ((ps a ha).trans h)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right ((ps b hb).trans h)))
    have size : 3 ≤ (T \ (a ∩ b)).card := by
      have i : T ⊆ (T \ (a ∩ b)) ∪ (a ∩ b) := by intro x; simp; tauto
      have := (card_le_card i).trans (card_union_le _ _)
      omega
    apply one_of_bound size qs
    intro q hq x hx
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hx
    by_contra h
    exact hn (mem_inter.mpr ⟨(mem_union.mp (cov a ha q hq ht)).resolve_right h,
      (mem_union.mp (cov b hb q hq ht)).resolve_right h⟩)

private lemma orient {P Q : Finset (Finset Idx)} {T : Finset Idx}
    (ps : ∀ p ∈ P, p.card ≤ 3) (qs : ∀ q ∈ Q, q.card ≤ 3)
    (pn : P.Nonempty) (qn : Q.Nonempty) (ts : T.card = 5)
    (cov : ∀ p ∈ P, ∀ q ∈ Q, T ⊆ p ∪ q) :
    ((∃ p ∈ P, p.card = 3) ∧ Q.card ≤ 1) ∨ ((∃ q ∈ Q, q.card = 3) ∧ P.card ≤ 1) := by
  by_cases pc : P.card ≤ 1
  · by_cases qc : Q.card ≤ 1
    · obtain ⟨p,hp⟩ := pn
      obtain ⟨q,hq⟩ := qn
      have := (card_le_card (cov p hp q hq)).trans (card_union_le p q)
      have := ps p hp
      have := qs q hq
      by_cases eq : p.card = 3
      · exact Or.inl ⟨⟨p,hp,eq⟩,qc⟩
      · exact Or.inr ⟨⟨q,hq,by omega⟩,pc⟩
    · exact Or.inr (many_force qs ps pn ts (fun q hq p hp => by
        rw [union_comm]; exact cov p hp q hq) qc)
  · exact Or.inl (many_force ps qs qn ts cov pc)

private lemma leave_out (R : Rows F G) (hk : (sig G k).card = 3)
    {t : α} {s : Idx} (hs : k ∉ G s) (ht : t ∈ G s) :
    ∃ i, k ∈ G i ∧ t ∉ G i := by
  by_contra! h
  have eq : sig G k = sig G t := eq_of_subset_of_card_le
    (fun i hi => in_sig.mpr (h i (in_sig.mp hi))) ((R.deg t).trans hk.ge)
  exact hs (in_sig.mp (eq.symm ▸ in_sig.mpr ht))

private lemma extend_one (R : Rows F G) (hk : (sig G k).card = 3)
    (hl : (sig G l).card = 3) {A : Finset α} (ha : A ∈ F)
    (few : (outside G k l A).card ≤ 1) : ∃ B, Extends F G k l A B := by
  by_cases pos : (outside G k l A).Nonempty
  · obtain ⟨s,hs⟩ := pos
    obtain ⟨hks,hls,hsub⟩ := out_iff.mp hs
    obtain ⟨t,ht,hn⟩ := not_subset.mp hsub
    obtain ⟨i,ki,ti⟩ := leave_out R hk hks ht
    obtain ⟨j,lj,tj⟩ := leave_out R hl hls ht
    refine ⟨A ∪ G i ∪ G j,R.add _ (R.add _ ha i) j,mem_union_left _ (mem_union_right _ ki),
      mem_union_right _ lj,subset_union_left.trans subset_union_left,?_⟩
    intro r hr h
    have e := card_le_one.mp few r hr s hs
    have := h (e.symm ▸ ht : t ∈ G r)
    simp [hn,ti,tj] at this
  · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (sig G k).card by omega)
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (sig G l).card by omega)
    exact ⟨A ∪ G i ∪ G j,R.add _ (R.add _ ha i) j,
      mem_union_left _ (mem_union_right _ (in_sig.mp hi)),mem_union_right _ (in_sig.mp hj),
      subset_union_left.trans subset_union_left,fun r hr => (pos ⟨r,hr⟩).elim⟩

private lemma cut_unique (hl : (sig G l).card = 3)
    (u : (sig G k ∪ sig G l).card ≤ 4) :
    ∀ i j, k ∈ G i → l ∉ G i → k ∈ G j → l ∉ G j → i = j := by
  have h : ((sig G k ∪ sig G l) \ sig G l).card ≤ 1 := by
    rw [card_sdiff_of_subset subset_union_right]
    omega
  intro i j ki li kj lj
  apply card_le_one.mp h i _ j _ <;> simp [ki,li,kj,lj]

private lemma together (R : Rows F G) (hk : (sig G k).card = 3) (hl : (sig G l).card = 3)
    {d s z : Idx} (kd : k ∉ G d) (ld : l ∈ G d)
    (ks : k ∉ G s) (ls : l ∉ G s) (kz : k ∉ G z) (lz : l ∉ G z) (ne : s ≠ z)
    (two : ∀ j, j ≠ s → j ≠ z → ∃ t ∈ G s, t ∈ G z ∧ t ∉ G j) :
    Matches F k l := by
  let V := sig G k ∪ sig G l
  have low : 4 ≤ V.card := by
    have sub : insert d (sig G k) ⊆ V := insert_subset_iff.mpr
      ⟨mem_union_right _ (in_sig.mpr ld),subset_union_left⟩
    simpa [hk,kd] using card_le_card sub
  have sub : ({s,z} : Finset Idx) ⊆ univ \ V := by
    simp [insert_subset_iff,V,ks,ls,kz,lz]
  have c : (univ \ V).card = 6 - V.card := by rw [card_sdiff_of_subset (subset_univ V)]; simp [Idx]
  have size : V.card ≤ 4 := by
    have u : 2 ≤ (univ \ V).card := by simpa [ne] using card_le_card sub
    omega
  have uniq := cut_unique hl size
  have rev := cut_unique hk (by rw [union_comm]; exact size)
  apply match_of_extension R uniq rev
  intro A ha hn om
  by_cases few : (outside G k l A).card ≤ 1
  · exact extend_one R hk hl ha few
  have out : outside G k l A = univ \ V := by
    apply eq_of_subset_of_card_le _ (by omega)
    intro i hi
    obtain ⟨ki,li,_⟩ := out_iff.mp hi
    simp [V,ki,li]
  have pair : outside G k l A = {s,z} := by
    rw [out]
    exact (eq_of_subset_of_card_le sub (by simp [ne,c]; omega)).symm
  obtain ⟨I,hI⟩ := R.rep A ha
  have incl (i) (hi : i ∈ I) : G i ⊆ A := by
    rw [hI]; exact fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
  have no (i) (hi : i ∈ I) : i ∉ outside G k l A := fun h => (out_iff.mp h).2.2 (incl i hi)
  have yes (i) (hi : i ∈ I) : k ∈ G i ∨ l ∈ G i := by
    have h := no i hi
    rw [out] at h
    simp [V] at h
    tauto
  obtain ⟨a,ha'⟩ := hn
  obtain ⟨j,hj,_⟩ := mem_biUnion.mp (hI ▸ ha' : a ∈ I.biUnion G)
  have all (i) (hi : i ∈ I) : i = j := by
    rcases om with h|h
    · have a : k ∉ G i := fun e => h (incl _ hi e)
      have b : k ∉ G j := fun e => h (incl _ hj e)
      exact rev i j ((yes i hi).resolve_left a) a ((yes j hj).resolve_left b) b
    · have a : l ∉ G i := fun e => h (incl _ hi e)
      have b : l ∉ G j := fun e => h (incl _ hj e)
      exact uniq i j ((yes i hi).resolve_right a) a ((yes j hj).resolve_right b) b
  have nj := no j hj
  simp only [pair,mem_insert,mem_singleton,not_or] at nj
  obtain ⟨t,ts,tz,tj⟩ := two j nj.1 nj.2
  have ta : t ∉ A := by
    rw [hI]
    intro ht
    obtain ⟨i,hi,ti⟩ := mem_biUnion.mp ht
    exact tj (all i hi ▸ ti)
  obtain ⟨i,ki,ti⟩ := leave_out R hk ks ts
  obtain ⟨r,lr,tr⟩ := leave_out R hl ls ts
  refine ⟨A ∪ G i ∪ G r,R.add _ (R.add _ ha i) r,mem_union_left _ (mem_union_right _ ki),
    mem_union_right _ lr,subset_union_left.trans subset_union_left,?_⟩
  intro x hx he
  have htx : t ∈ G x := by
    simp only [pair,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have := he htx
  simp [ta,ti,tr] at this

private lemma dual_witness (R : Rows F G) {s z : Idx} (ne : s ≠ z)
    (size : 3 ≤ ((G s).image (sig G)).card)
    (few : ((G s \ G z).image (sig G)).card ≤ 1) :
    ∀ j, j ≠ s → j ≠ z → ∃ t ∈ G s, t ∈ G z ∧ t ∉ G j := by
  intro j js jz
  by_contra! h
  have sub : (G s).image (sig G) ⊆ insert ({j,s,z} : Finset Idx) ((G s \ G z).image (sig G)) := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    by_cases tz : t ∈ G z
    · have eq : ({j,s,z} : Finset Idx) = sig G t := by
        apply eq_of_subset_of_card_le
        · simp [insert_subset_iff,h t ht tz,ht,tz]
        · simpa [js,jz,ne] using R.deg t
      exact mem_insert.mpr (Or.inl eq.symm)
    · exact mem_insert_of_mem (mem_image_of_mem (sig G) (mem_sdiff.mpr ⟨ht,tz⟩))
  have := (card_le_card sub).trans (card_insert_le _ _)
  omega

private lemma force_pair (R : Rows F G) (hk : (sig G k).card = 3)
    (many : ∀ i, (G i).Nonempty → 3 ≤ ((G i).image (sig G)).card)
    {z : Idx} (kz : k ∉ G z) {d s : Idx} (ds : d ≠ s)
    (hd : d ∈ outside G k k (G z)) (hs : s ∈ outside G k k (G z))
    (fail : ¬∃ B, Extends F G k k (G z) B) : ∃ l, Matches F k l := by
  have kd := (out_iff.mp hd).1
  have ks := (out_iff.mp hs).1
  have dz : d ≠ z := fun e => (out_iff.mp hd).2.2 (e.symm ▸ Subset.rfl)
  have sz : s ≠ z := fun e => (out_iff.mp hs).2.2 (e.symm ▸ Subset.rfl)
  let T := insert d (insert s (sig G k))
  have ts : T.card = 5 := by simp [T,ds,kd,ks,hk]
  have split : ∀ i, i ∈ T ∨ i = z := by
    have eq : insert z T = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      have zt : z ∉ T := by simp [T,dz.symm,sz.symm,kz]
      simp [zt,ts,Idx]
    intro i
    have h : i ∈ insert z T := eq.symm ▸ mem_univ i
    exact (mem_insert.mp h).symm
  have cover (t) (td : t ∈ G d \ G z) (u) (us : u ∈ G s \ G z) :
      T ⊆ sig G t ∪ sig G u := by
    obtain ⟨td,tz⟩ := mem_sdiff.mp td
    obtain ⟨us,uz⟩ := mem_sdiff.mp us
    refine insert_subset_iff.mpr ⟨mem_union_left _ (in_sig.mpr td),insert_subset_iff.mpr
      ⟨mem_union_right _ (in_sig.mpr us),?_⟩⟩
    intro i hi
    have ki := in_sig.mp hi
    by_contra h
    simp only [mem_union,in_sig,not_or] at h
    apply fail
    refine ⟨G z ∪ G i,R.add _ (R.gen z) i,mem_union_right _ ki,mem_union_right _ ki,
      subset_union_left,?_⟩
    intro j hj hsub
    obtain ⟨kj,_,nj⟩ := out_iff.mp hj
    rcases split j with hj'|rfl
    · simp only [T,mem_insert,in_sig,kj,or_false] at hj'
      rcases hj' with rfl|rfl
      · have := hsub td
        simp [tz,h.1] at this
      · have := hsub us
        simp [uz,h.2] at this
    · exact nj Subset.rfl
  let P (i : Idx) := (G i \ G z).image (sig G)
  have ps (i p) (hp : p ∈ P i) : p.card ≤ 3 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact R.deg x
  have pn (i) (hi : i ∈ outside G k k (G z)) : (P i).Nonempty := by
    obtain ⟨x,hx,hz⟩ := not_subset.mp (out_iff.mp hi).2.2
    exact ⟨_,mem_image_of_mem (sig G) (mem_sdiff.mpr ⟨hx,hz⟩)⟩
  have all (p) (hp : p ∈ P d) (q) (hq : q ∈ P s) : T ⊆ p ∪ q := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    exact cover x hx y hy
  have finish (i j : Idx) (ki : k ∉ G i) (kj : k ∉ G j) (jz : j ≠ z)
      (nj : j ∈ outside G k k (G z)) (both : ∀ l ∈ G i \ G z, l ∈ G j \ G z → T ⊆ sig G l)
      (rich : ∃ p ∈ P i, p.card = 3) (few : (P j).card ≤ 1) : ∃ l, Matches F k l := by
    obtain ⟨p,hp,hpc⟩ := rich
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hp
    obtain ⟨li,lz⟩ := mem_sdiff.mp hl
    have lj : l ∉ G j := by
      intro h
      have := card_le_card (both l hl (mem_sdiff.mpr ⟨h,lz⟩))
      omega
    obtain ⟨y,hy,_⟩ := not_subset.mp (out_iff.mp nj).2.2
    exact ⟨l,together R hk hpc ki li kj lj kz lz jz (dual_witness R jz (many j ⟨y,hy⟩) few)⟩
  rcases orient (ps d) (ps s) (pn d hd) (pn s hs) ts all with h | h
  · exact finish d s kd ks sz hs (fun l h g => by simpa using cover l h l g) h.1 h.2
  · exact finish s d ks kd dz hd (fun l h g => by simpa using cover l g l h) h.1 h.2

private lemma matching (R : Rows F G) (hk : (sig G k).card = 3) :
    ∃ p q, Matches F p q := by
  by_cases many : ∀ i, (G i).Nonempty → 3 ≤ ((G i).image (sig G)).card
  swap
  · push Not at many
    obtain ⟨i,hi,h⟩ := many
    exact small R i hi (by omega)
  by_cases good : ∀ A ∈ F, A.Nonempty → (k ∉ A ∨ k ∉ A) → ∃ B, Extends F G k k A B
  · have triv : ∀ i j, k ∈ G i → k ∉ G i → k ∈ G j → k ∉ G j → i = j :=
      fun _ _ h hn => (hn h).elim
    exact ⟨k,k,match_of_extension R triv triv good⟩
  simp only [or_self] at good
  push Not at good
  obtain ⟨A,ha,hn,ka,failAll⟩ := good
  have fail : ¬∃ B, Extends F G k k A B := fun ⟨B,hB⟩ => failAll B hB
  obtain ⟨I,hI⟩ := R.rep A ha
  obtain ⟨a,ha'⟩ := hn
  obtain ⟨z,hz,_⟩ := mem_biUnion.mp (hI ▸ ha' : a ∈ I.biUnion G)
  have sub (i) (hi : i ∈ I) : G i ⊆ A := by
    rw [hI]; exact fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
  have kz : k ∉ G z := fun h => ka (sub z hz h)
  have incl : outside G k k A ⊆ univ \ insert z (sig G k) := by
    intro i hi
    obtain ⟨ki,_,ni⟩ := out_iff.mp hi
    have ne : i ≠ z := fun h => ni (h.symm ▸ sub z hz)
    simp [ki,ne]
  have n : (univ \ insert z (sig G k)).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _)]
    simp [Idx,hk,kz]
  have big : ¬(outside G k k A).card ≤ 1 := fun h => fail (extend_one R hk hk ha h)
  have u := card_le_card incl
  have eq := eq_of_subset_of_card_le incl (by omega)
  have same : A = G z := by
    refine Subset.antisymm ?_ (sub z hz)
    intro t ht
    obtain ⟨i,hi,ti⟩ := mem_biUnion.mp (hI ▸ ht : t ∈ I.biUnion G)
    have ki : k ∉ G i := fun h => ka (sub i hi h)
    have iz : i = z := by
      by_contra h
      have out : i ∈ outside G k k A := by rw [eq]; simp [ki,h]
      exact (out_iff.mp out).2.2 (sub i hi)
    exact iz ▸ ti
  obtain ⟨d,s,ds,e⟩ := card_eq_two.mp (show (outside G k k A).card = 2 by omega)
  rw [same] at e fail
  exact ⟨k,force_pair R hk many kz ds (by rw [e]; simp) (by rw [e]; simp) fail⟩

end PairedColumns

open PairedColumns

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H2_R2.H1 := by
  intro n m F G x hm _ closed _ gen rep hk _ hw
  obtain ⟨k,k3,deg⟩ := hk
  have R : Rows F G := ⟨gen,rep,fun A ha i => closed _ ha _ (gen i),deg⟩
  obtain ⟨p,q,h⟩ := matching (k := k) R k3
  obtain ⟨z,hz⟩ := pair_weight h m hm (fun B => ∏ i ∈ B, x i)
    (fun B => Finset.prod_nonneg (fun i _ => hw i))
  exact ⟨z,sub_nonneg.mp hz⟩
