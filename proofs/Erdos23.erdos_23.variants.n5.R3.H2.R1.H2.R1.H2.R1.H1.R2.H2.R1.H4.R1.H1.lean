import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H4_R1

/-!
For an anchor a of degree nine, label each vertex outside the neighborhood
by its common neighbors with a. Applying the switch inequality both to a
singleton and to its neighbors outside N(a) rules out labels of size six
and eight and bounds the number of sevens by the number of twos. Counting
incidences now gives at least three full labels, hence three twins. The
last step uses the two degree-eight vertices and counts whole twin classes.
Credit: @Tina-Sprant.
-/

open Finset SimpleGraph
open scoped Classical
namespace Last107

abbrev V := Fin 24
noncomputable def s (G : SimpleGraph V) (a v : V) :=
  (G.neighborFinset v ∩ G.neighborFinset a).card
noncomputable def U (G : SimpleGraph V) (a : V) := (G.neighborFinset a)ᶜ
noncomputable def low (G : SimpleGraph V) (a : V) := (U G a).filter fun v => G.degree v = 8
noncomputable def level (G : SimpleGraph V) (a : V) (k : ℕ) := (U G a).filter fun v => s G a v = k

structure Local (G : SimpleGraph V) (a : V) (f : ℕ) : Prop where
  hm : G.CliqueFree 3 ∧ ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G
  ha : G.degree a = 9
  lo : ∀ v, 8 ≤ G.degree v
  hi : ∀ v, G.degree v ≤ 9
  lb : 4 ≤ f
  ub : f ≤ 6
  lows : (low G a).card + f = 6
  single : ∀ v ∈ U G a, G.degree v ≤ f + 2 * s G a v
  hood : ∀ v ∈ U G a, let A := G.neighborFinset v ∩ U G a
                     (∑ w ∈ A, G.degree w) ≤ f + 2 * ∑ w ∈ A, s G a w
end Last107

open Finset SimpleGraph
open scoped Classical

namespace Last107

variable {G : SimpleGraph V} {a u v : V} {f : ℕ}

private noncomputable abbrev near (G : SimpleGraph V) (a u : V) :=
  G.neighborFinset u ∩ U G a

private theorem near_card (G : SimpleGraph V) (a u : V) :
    (near G a u).card + s G a u = G.degree u := by
  have eq : near G a u = G.neighborFinset u \ (G.neighborFinset u ∩ G.neighborFinset a) := by
    ext w
    simp [near,U]
  rw [eq,← G.card_neighborFinset_eq_degree]
  exact card_sdiff_add_card_eq_card inter_subset_left

private theorem near_small (p : Local G a f) (h : v ∈ near G a u) :
    s G a u + s G a v ≤ 9 := by
  have uv := (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1
  have dis : Disjoint (G.neighborFinset u ∩ G.neighborFinset a)
      (G.neighborFinset v ∩ G.neighborFinset a) := by
    rw [Finset.disjoint_left]
    intro w hu hv
    exact p.hm.1 {u,v,w} (is3Clique_triple_iff.mpr
      ⟨uv,(G.mem_neighborFinset _ _).mp (mem_inter.mp hu).1,
        (G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1⟩)
  unfold s
  rw [← card_union_of_disjoint dis,← p.ha,← G.card_neighborFinset_eq_degree]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

private theorem minimum (p : Local G a f) (hu : u ∈ U G a) : 2 ≤ s G a u := by
  have := p.single u hu
  have := p.lo u
  have := p.ub
  by_cases low8 : G.degree u = 8
  · have pos : 0 < (low G a).card := card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,low8⟩⟩
    have := p.lows
    omega
  · omega

/-- The vertex u itself must be included in the low-degree budget,
in addition to the neighbors to which the simultaneous switch applies. -/
private theorem budget (p : Local G a f) (hu : u ∈ U G a) (k : ℕ)
    (bound : s G a u + k = 9) :
    9 * ((near G a u).card + 1) ≤ G.degree u + 6 + 2 * ((near G a u).card * k) := by
  let A := near G a u
  let T := insert u A
  have miss : u ∉ A := by simp [A,near]
  have sub : T ⊆ U G a := insert_subset hu inter_subset_right
  have exactD : (∑ v ∈ T, G.degree v) + (T.filter (fun v => G.degree v = 8)).card =
      9 * (A.card + 1) := by
    rw [Finset.card_filter,← Finset.sum_add_distrib]
    calc
      _ = ∑ _v ∈ T, (9 : ℕ) := by
        apply Finset.sum_congr rfl
        intro v _
        have := p.lo v
        have := p.hi v
        split <;> omega
      _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_comm]; simp [T,miss]
  have count : (T.filter (fun v => G.degree v = 8)).card ≤ (low G a).card := by
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨sub (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩
  have total : (∑ v ∈ T, G.degree v) = G.degree u + ∑ v ∈ A, G.degree v :=
    Finset.sum_insert miss
  have gains : (∑ v ∈ A, G.degree v) ≤ f + 2 * ∑ v ∈ A, s G a v := p.hood u hu
  have upper : (∑ v ∈ A, s G a v) ≤ A.card * k := by
    calc
      _ ≤ ∑ _v ∈ A, k := by
        apply Finset.sum_le_sum
        intro v hv
        have := near_small p (show v ∈ near G a u from hv)
        omega
      _ = _ := by simp
  have := p.lows
  change 9 * (A.card + 1) ≤ G.degree u + 6 + 2 * (A.card * k)
  omega

private theorem no_six (p : Local G a f) : (level G a 6).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨uu,su⟩ := mem_filter.mp hu
  have := budget p uu 3 (by omega)
  have := near_card G a u
  have := p.lo u
  omega

private theorem no_eight (p : Local G a f) : (level G a 8).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨uu,su⟩ := mem_filter.mp hu
  have lt : (G.neighborFinset u ∩ G.neighborFinset a).card < (G.neighborFinset a).card := by
    rw [G.card_neighborFinset_eq_degree,p.ha]
    change s G a u < 9
    omega
  obtain ⟨b,hb,miss⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have ne : u ≠ b := by
    intro eq
    exact mem_compl.mp uu (eq.symm ▸ hb)
  have no : ¬G.Adj u b := fun uv => miss (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uv,hb⟩)
  have hm : Maximal (fun K : SimpleGraph V => K.CliqueFree (2+1)) G :=
    ⟨p.hm.1, fun K hk hle => (p.hm.2 K hle hk).le⟩
  obtain ⟨t,ut,bt,cu,cb⟩ := exists_of_maximal_cliqueFree_not_adj hm ne no
  have num := cu.card_eq
  rw [card_insert_of_notMem ut] at num
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < t.card by omega)
  have uw := cu.isClique (mem_insert_self u t) (mem_insert_of_mem hw)
    (show u ≠ w by rintro rfl; exact ut hw)
  have bw := cb.isClique (mem_insert_self b t) (mem_insert_of_mem hw)
    (show b ≠ w by rintro rfl; exact bt hw)
  have wU : w ∈ U G a := by
    apply mem_compl.mpr
    intro aw
    exact p.hm.1 {a,b,w} (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset _ _).mp hb,(G.mem_neighborFinset _ _).mp aw,bw⟩)
  have := near_small p (show w ∈ near G a u from mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr uw,wU⟩)
  have := minimum p wU
  omega

private theorem seven_low (p : Local G a f) (hu : u ∈ level G a 7) :
    u ∈ low G a ∧ ∃ v ∈ level G a 2, f = 4 → v ∈ low G a := by
  obtain ⟨uu,su⟩ := mem_filter.mp hu
  have := budget p uu 2 (by omega)
  have := near_card G a u
  have := p.lo u
  have du : G.degree u = 8 := by omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (near G a u).card by omega)
  have vu : v ∈ U G a := (mem_inter.mp hv).2
  have := near_small p hv
  have := minimum p vu
  have sv : s G a v = 2 := by omega
  refine ⟨mem_filter.mpr ⟨uu,du⟩,v,mem_filter.mpr ⟨vu,sv⟩,?_⟩
  intro h
  have := p.single v vu
  have := p.lo v
  exact mem_filter.mpr ⟨vu,by omega⟩

theorem extreme (G : SimpleGraph V) (a : V) (f : ℕ) (p : Local G a f) :
    (level G a 6).card = 0 ∧ (level G a 8).card = 0 ∧
      (level G a 7).card ≤ (level G a 2).card := by
  refine ⟨no_six p,no_eight p,?_⟩
  rcases (level G a 7).eq_empty_or_nonempty with empty | ⟨u,hu⟩
  · simp [empty]
  obtain ⟨v,hv,lowv⟩ := (seven_low p hu).2
  have sub : level G a 7 ⊆ low G a := fun _ h => (seven_low p h).1
  have pos : 0 < (level G a 2).card := card_pos.mpr ⟨v,hv⟩
  have := p.lows
  have := p.lb
  by_cases eq : f = 4
  · have no : v ∉ level G a 7 := by
      intro h
      have h2 := (mem_filter.mp hv).2
      have h7 := (mem_filter.mp h).2
      omega
    have cnt := card_le_card (insert_subset (lowv eq) sub)
    rw [card_insert_of_notMem no] at cnt
    omega
  · have cnt := card_le_card sub
    omega

end Last107

open Finset SimpleGraph
open scoped Classical

namespace Last107

variable {G : SimpleGraph V}

theorem volume_count (lo : ∀ v, 8 ≤ G.degree v) (hi : ∀ v, G.degree v ≤ 9)
    (S : Finset V) :
    (∑ v ∈ S, G.degree v) + (S.filter fun v => G.degree v = 8).card = S.card * 9 := by
  have row (v : V) : G.degree v + (if G.degree v = 8 then 1 else 0) = 9 := by
    have := lo v
    have := hi v
    split <;> omega
  have total := sum_congr (s₁ := S) rfl fun v _ => row v
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul] at total
  exact total

private theorem indep (tri : G.CliqueFree 3) (a : V) (u : V) (hu : u ∈ G.neighborFinset a)
    (v : V) (hv : v ∈ G.neighborFinset a) : ¬ G.Adj u v := by
  intro edge
  exact G.isIndepSet_neighborSet_of_triangleFree tri a ((G.mem_neighborFinset _ _).mp hu)
    ((G.mem_neighborFinset _ _).mp hv) edge.ne edge

private theorem tally (tri : G.CliqueFree 3) (a : V) :
    (∑ v ∈ U G a, s G a v) = ∑ v ∈ G.neighborFinset a, G.degree v := by
  have row (v : V) : s G a v =
      ∑ w ∈ G.neighborFinset a, if G.Adj v w then 1 else (0 : ℕ) := by
    rw [← card_filter]
    unfold s
    congr 1
    ext w
    simp [and_comm]
  simp_rw [row]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  rw [← card_filter,← G.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp only [mem_filter,U,mem_compl,G.mem_neighborFinset]
  constructor
  · intro h
    exact h.2.symm
  · intro h
    exact ⟨fun hv => indep tri a w hw v ((G.mem_neighborFinset _ _).mpr hv) h,h.symm⟩

private theorem big_independent (a : V) (ha : G.degree a = 9) (tri : G.CliqueFree 3) :
    let S := (U G a).filter fun v => 5 ≤ s G a v
    ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
  intro S u hu v hv e
  have d : Disjoint (G.neighborFinset u ∩ G.neighborFinset a)
      (G.neighborFinset v ∩ G.neighborFinset a) := by
    refine Finset.disjoint_left.mpr fun w uw vw => ?_
    exact indep tri w u ((G.mem_neighborFinset w u).mpr
      ((G.mem_neighborFinset u w).mp (mem_inter.mp uw).1).symm) v
      ((G.mem_neighborFinset w v).mpr ((G.mem_neighborFinset v w).mp (mem_inter.mp vw).1).symm) e
  have bound := card_le_card (union_subset
    (show G.neighborFinset u ∩ G.neighborFinset a ⊆ G.neighborFinset a from inter_subset_right)
    (show G.neighborFinset v ∩ G.neighborFinset a ⊆ G.neighborFinset a from inter_subset_right))
  rw [card_union_of_disjoint d,G.card_neighborFinset_eq_degree,ha] at bound
  change s G a u + s G a v ≤ 9 at bound
  have gu : 5 ≤ s G a u := (mem_filter.mp hu).2
  have gv : 5 ≤ s G a v := (mem_filter.mp hv).2
  omega

set_option maxHeartbeats 1700000 in
theorem many_twins (G : SimpleGraph V)
    (hm : G.CliqueFree 3 ∧ ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G)
    (lo : ∀ v, 8 ≤ G.degree v) (hi : ∀ v, G.degree v ≤ 9)
    (size : G.edgeFinset.card = 107)
    (vol : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
      (∑ u ∈ S, G.degree u) + 22 ≤ G.edgeFinset.card)
    (flip : ∀ ⦃a b : V⦄, G.Adj a b → ∀ F : Finset V,
      (∀ u ∈ F, ∀ v ∈ F, ¬ G.Adj u v) →
      Disjoint F (G.neighborFinset a) → Disjoint F (G.neighborFinset b) →
      (∑ u ∈ G.neighborFinset a, G.degree u) + (∑ v ∈ F, G.degree v) + 22 ≤
        G.edgeFinset.card + 2 * (∑ v ∈ F, (G.neighborFinset v ∩ G.neighborFinset a).card))
    (extreme : ∀ (a : V) (f : ℕ), Local G a f →
      (level G a 6).card = 0 ∧ (level G a 8).card = 0 ∧ (level G a 7).card ≤ (level G a 2).card)
    (a : V) (ha : G.degree a = 9) :
    3 ≤ (univ.filter fun u => G.neighborFinset u = G.neighborFinset a).card := by
  let I := G.neighborFinset a
  have ni : I.card = 9 := (G.card_neighborFinset_eq_degree a).trans ha
  have nu : (U G a).card = 15 := by
    unfold U
    rw [card_compl,G.card_neighborFinset_eq_degree,ha]
    rfl
  have vi := volume_count lo hi I
  have vu := volume_count lo hi (U G a)
  rw [ni] at vi
  rw [nu] at vu
  have total : (∑ u ∈ U G a, G.degree u) + (∑ u ∈ I, G.degree u) = 214 := by
    unfold U I
    rw [sum_compl_add_sum, G.sum_degrees_eq_twice_card_edges, size]
  let f := 4 + (I.filter fun v => G.degree v = 8).card
  have feq : (∑ u ∈ I, G.degree u) + f = 85 := by unfold f; omega
  have lows : (low G a).card + f = 6 := by unfold low; omega
  have lb : 4 ≤ f := Nat.le_add_right _ _
  have ub : f ≤ 6 := by omega
  have basic (b : V) (hb : b ∈ I) (F : Finset V)
      (ind : ∀ u ∈ F, ∀ v ∈ F, ¬ G.Adj u v)
      (fa : Disjoint F I) (fb : Disjoint F (G.neighborFinset b)) :
      (∑ v ∈ F, G.degree v) ≤ f + 2 * (∑ v ∈ F, s G a v) := by
    have test := flip ((G.mem_neighborFinset a b).mp hb) F ind fa fb
    rw [size] at test
    unfold s
    unfold I at feq
    omega
  have single (v : V) (hv : v ∈ U G a) : G.degree v ≤ f + 2 * s G a v := by
    by_cases all : I ⊆ G.neighborFinset v
    · have eq : s G a v = 9 := (congrArg Finset.card (inter_eq_right.mpr all)).trans ni
      have := hi v
      omega
    obtain ⟨b,hb,hno⟩ := Finset.not_subset.mp all
    have outside : Disjoint ({v} : Finset V) I := by
      simpa only [Finset.disjoint_singleton_left] using (mem_compl.mp hv)
    have other : Disjoint ({v} : Finset V) (G.neighborFinset b) := by
      simp only [Finset.disjoint_singleton_left,G.mem_neighborFinset]
      exact fun h => hno ((G.mem_neighborFinset v b).mpr h.symm)
    simpa using basic b hb {v} (by simp) outside other
  have hood (v : V) (hv : v ∈ U G a) : let A := G.neighborFinset v ∩ U G a
                                       (∑ w ∈ A, G.degree w) ≤ f + 2 * ∑ w ∈ A, s G a w := by
    intro A
    have sw : 0 < s G a v := by have := single v hv; have := lo v; omega
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (G.neighborFinset v ∩ I).card from sw)
    have bv := mem_inter.mp hb
    apply basic b bv.2 A
    · exact fun u hu w hw => indep hm.1 v u (mem_inter.mp hu).1 w (mem_inter.mp hw).1
    · exact Finset.disjoint_left.mpr fun w hw => mem_compl.mp (mem_inter.mp hw).2
    · exact Finset.disjoint_left.mpr fun w hw bw =>
        indep hm.1 v b bv.1 w (mem_inter.mp hw).1 ((G.mem_neighborFinset _ _).mp bw)
  obtain ⟨no6,no8,seven⟩ := extreme a f ⟨hm,ha,lo,hi,lb,ub,lows,single,hood⟩
  let R := (U G a).filter fun v => 5 ≤ s G a v
  have small : R.card ≤ 9 := by
    have rvol := vol R (big_independent a ha hm.1)
    have rcount := volume_count lo hi R
    have incl : (R.filter fun v => G.degree v = 8) ⊆ low G a :=
      fun v hv => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩
    have := card_le_card incl
    omega
  have budget (v : V) (hv : v ∈ U G a) :
      s G a v + 2 * (if s G a v = 2 then 1 else 0) ≤ 4 +
        (if 5 ≤ s G a v then 1 else 0) + 4 * (if s G a v = 9 then 1 else 0) +
        2 * (if s G a v = 7 then 1 else 0) := by
    have lim : s G a v ≤ 9 := (card_le_card inter_subset_right).trans ni.le
    have nz (k : ℕ) (e : (level G a k).card = 0) : s G a v ≠ k := by
      intro h
      have : 0 < (level G a k).card := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,h⟩⟩
      omega
    have := nz 6 no6
    have := nz 8 no8
    split_ifs <;> omega
  have price := sum_le_sum budget
  simp only [sum_add_distrib,← Finset.mul_sum,← Finset.card_filter,sum_const,smul_eq_mul,
    tally hm.1 a,nu] at price
  change (∑ v ∈ I, G.degree v) + 2 * (level G a 2).card ≤
    15*4 + R.card + 4*(level G a 9).card + 2*(level G a 7).card at price
  have incl : level G a 9 ⊆ univ.filter fun u => G.neighborFinset u = G.neighborFinset a := by
    intro u hu
    have eq : (G.neighborFinset u ∩ I).card = 9 := (mem_filter.mp hu).2
    have sub := eq_of_subset_of_card_le (show G.neighborFinset u ∩ I ⊆ I from inter_subset_right)
      (le_of_eq (ni.trans eq.symm))
    have le := (G.card_neighborFinset_eq_degree u).le.trans (hi u)
    have sub2 := eq_of_subset_of_card_le (show G.neighborFinset u ∩ I ⊆ G.neighborFinset u from inter_subset_left)
      (le.trans eq.ge)
    exact mem_filter.mpr ⟨mem_univ _,sub2.symm.trans sub⟩
  have := card_le_card incl
  omega

end Last107

open Finset SimpleGraph
open scoped Classical

namespace TwoLow

private abbrev V := Fin 24

private noncomputable def block (G : SimpleGraph V) (T : Finset V) : Finset V :=
  univ.filter fun u => G.neighborFinset u = T

private def Closed (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v : V, G.neighborFinset v = G.neighborFinset u → v ∈ S

private theorem same_degree (G : SimpleGraph V) {u v : V}
    (eq : G.neighborFinset v = G.neighborFinset u) : G.degree v = G.degree u := by
  rw [← G.card_neighborFinset_eq_degree,eq,G.card_neighborFinset_eq_degree]

private theorem same_membership (G : SimpleGraph V) {u v : V}
    (eq : G.neighborFinset v = G.neighborFinset u) (x : V) :
    v ∈ G.neighborFinset x ↔ u ∈ G.neighborFinset x := by
  rw [G.mem_neighborFinset,G.mem_neighborFinset,G.adj_comm x v,G.adj_comm x u,
    ← G.mem_neighborFinset,← G.mem_neighborFinset,eq]

private theorem split_classes (G : SimpleGraph V) (S : Finset V) (hs : Closed G S) :
    S.card = ∑ T ∈ S.image (fun u => G.neighborFinset u), (block G T).card := by
  refine (Finset.card_eq_sum_card_image (fun u => G.neighborFinset u) S).trans ?_
  refine sum_congr rfl ?_
  intro T hT
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hT
  congr 1
  ext v
  simp only [block,mem_filter,mem_univ,true_and]
  exact ⟨fun h => h.2, fun h => ⟨hs u hu v h,h⟩⟩

/-- A union of classes with cardinality not divisible by three contains a
vertex whose whole class has size different from three. -/
private theorem exceptional (G : SimpleGraph V) (S : Finset V)
    (hs : Closed G S) (hn : ¬ 3 ∣ S.card) :
    ∃ v ∈ S, (block G (G.neighborFinset v)).card ≠ 3 := by
  by_contra! allThree
  have count := split_classes G S hs
  have each : ∀ T ∈ S.image (fun u => G.neighborFinset u), (block G T).card = 3 := by
    intro T hT
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hT
    exact allThree u hu
  rw [Finset.sum_const_nat each,Nat.mul_comm] at count
  exact hn ⟨_,count⟩

/-- When all neighbors have degree nine, there are at least three classes
of size at least three. Equality forces every one of them to have size three. -/
private theorem all_high (G : SimpleGraph V)
    (hi : ∀ v, G.degree v ≤ 9)
    (classes : ∀ v, 3 ≤ ((G.neighborFinset v).image (fun u => G.neighborFinset u)).card)
    (tw : ∀ a, G.degree a = 9 → 3 ≤ (univ.filter fun u => G.neighborFinset u = G.neighborFinset a).card)
    (x : V) (high : ∀ u ∈ G.neighborFinset x, G.degree u = 9) :
    G.degree x = 9 ∧ ∀ v ∈ G.neighborFinset x, (block G (G.neighborFinset v)).card = 3 := by
  let T := (G.neighborFinset x).image (fun u => G.neighborFinset u)
  have three : 3 ≤ T.card := classes x
  have closed : Closed G (G.neighborFinset x) :=
    fun u hu _ eq => (same_membership G eq x).mpr hu
  have count : G.degree x = ∑ A ∈ T, (block G A).card :=
    (G.card_neighborFinset_eq_degree x).symm.trans (split_classes G _ closed)
  have bound : ∀ A ∈ T, 3 ≤ (block G A).card := by
    intro A hA
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hA
    exact tw u (high u hu)
  have lower : (∑ _A ∈ T, (3 : ℕ)) ≤ ∑ A ∈ T, (block G A).card :=
    Finset.sum_le_sum bound
  have base : (∑ _A ∈ T, (3 : ℕ)) = T.card * 3 := by simp
  have top := hi x
  refine ⟨by omega, ?_⟩
  intro v hv
  have ht : G.neighborFinset v ∈ T := mem_image_of_mem _ hv
  have bot := bound _ ht
  by_contra bad
  have strict : (∑ _A ∈ T, (3 : ℕ)) < ∑ A ∈ T, (block G A).card :=
    Finset.sum_lt_sum bound ⟨_,ht,by omega⟩
  omega

private theorem two_low (G : SimpleGraph V) (lo : ∀ v, 8 ≤ G.degree v)
    (hi : ∀ v, G.degree v ≤ 9) (size : G.edgeFinset.card = 107) :
    ∃ x y : V, x ≠ y ∧ ∀ v, G.degree v = 8 ↔ v = x ∨ v = y := by
  let S := univ.filter fun v => G.degree v = 8
  have low (v : V) : v ∈ S ↔ G.degree v = 8 := by simp [S]
  have d8 : (∑ v ∈ S, G.degree v) = S.card * 8 :=
    Finset.sum_const_nat fun v hv => (low v).mp hv
  have d9 : (∑ v ∈ Sᶜ, G.degree v) = Sᶜ.card * 9 := by
    apply Finset.sum_const_nat
    intro v hv
    have ne : G.degree v ≠ 8 := mt (low v).mpr (mem_compl.mp hv)
    have := lo v
    have := hi v
    omega
  have deg := G.sum_degrees_eq_twice_card_edges
  rw [← Finset.sum_add_sum_compl S (fun u => G.degree u),d8,d9,size] at deg
  have n := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at n
  obtain ⟨x,y,ne,eq⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
  refine ⟨x,y,ne,?_⟩
  intro v
  rw [← low,eq,mem_insert,mem_singleton]

/-- The high-degree neighbors of a low-degree vertex. -/
private noncomputable def side (G : SimpleGraph V) (x : V) : Finset V :=
  (G.neighborFinset x).filter (fun v => G.degree v = 9)

private theorem side_size (G : SimpleGraph V)
    (high : ∀ v, G.degree v ≠ 8 → G.degree v = 9)
    (x y : V) (low : ∀ v, G.degree v = 8 ↔ v = x ∨ v = y)
    (adj : G.Adj x y) : (side G x).card = 7 := by
  have dx := (low x).mpr (.inl rfl)
  have dy := (low y).mpr (.inr rfl)
  have desc : side G x = (G.neighborFinset x).erase y := by
    ext v
    rw [side,mem_filter,mem_erase]
    constructor
    · rintro ⟨hv,dv⟩
      exact ⟨fun eq => by subst v; omega,hv⟩
    · rintro ⟨ne,hv⟩
      refine ⟨hv,high v ?_⟩
      intro dv
      rcases (low v).mp dv with rfl | eq
      · exact ((G.mem_neighborFinset _ _).mp hv).ne rfl
      · exact ne eq
  rw [desc,card_erase_of_mem ((G.mem_neighborFinset _ _).mpr adj),
    G.card_neighborFinset_eq_degree,dx]

/-- At least four of the seven vertices on a side belong to one class
that a vertex with only three-element neighbor classes cannot meet. -/
private theorem side_bound (G : SimpleGraph V)
    (tw : ∀ a, G.degree a = 9 → 3 ≤ (univ.filter fun u => G.neighborFinset u = G.neighborFinset a).card)
    (z : V) (good : ∀ v ∈ G.neighborFinset z, (block G (G.neighborFinset v)).card = 3)
    (x : V) (hx : (side G x).card = 7) :
    (G.neighborFinset z ∩ side G x).card ≤ 3 := by
  have closed : Closed G (side G x) := by
    intro u hu v eq
    obtain ⟨mem,d⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(same_membership G eq x).mpr mem, (same_degree G eq).trans d⟩
  obtain ⟨u,hu,bad⟩ := exceptional G _ closed (by rw [hx]; decide)
  have d := (mem_filter.mp hu).2
  have big : 4 ≤ (block G (G.neighborFinset u)).card := by
    have h : 3 ≤ (block G (G.neighborFinset u)).card := tw u d
    omega
  have sub : block G (G.neighborFinset u) ⊆ side G x :=
    fun v hv => closed u hu v (mem_filter.mp hv).2
  have dis : Disjoint (G.neighborFinset z ∩ side G x) (block G (G.neighborFinset u)) := by
    apply Finset.disjoint_left.mpr
    intro v hv h
    have eq := (mem_filter.mp h).2
    exact bad (good u ((same_membership G eq z).mp (mem_inter.mp hv).1))
  have cap := card_le_card (union_subset (show G.neighborFinset z ∩ side G x ⊆ side G x
    from inter_subset_right) sub)
  rw [card_union_of_disjoint dis,hx] at cap
  omega

theorem impossible (G : SimpleGraph (Fin 24)) (tri : G.CliqueFree 3)
    (lo : ∀ v, 8 ≤ G.degree v) (hi : ∀ v, G.degree v ≤ 9)
    (classes : ∀ v, 3 ≤ ((G.neighborFinset v).image (fun u => G.neighborFinset u)).card)
    (size : G.edgeFinset.card = 107)
    (tw : ∀ a, G.degree a = 9 → 3 ≤ (univ.filter fun u => G.neighborFinset u = G.neighborFinset a).card) :
    False := by
  obtain ⟨x,y,_,low⟩ := two_low G lo hi size
  have high (v : V) (h : G.degree v ≠ 8) : G.degree v = 9 := by
    have := lo v
    have := hi v
    omega
  have xy : G.Adj x y := by
    by_contra hn
    have all9 : ∀ u ∈ G.neighborFinset x, G.degree u = 9 := by
      intro u hu
      apply high
      intro h
      have adj := (G.mem_neighborFinset _ _).mp hu
      rcases (low u).mp h with rfl | rfl
      · exact adj.ne rfl
      · exact hn adj
    have dx := (low x).mpr (.inl rfl)
    have dx' := (all_high G hi classes tw x all9).1
    omega
  have sx := side_size G high x y low xy
  have sy := side_size G high y x (fun u => (low u).trans or_comm) xy.symm
  let S := (G.neighborFinset x ∪ G.neighborFinset y)ᶜ
  have cardS : S.card = 8 := by
    have dis : Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
      apply Finset.disjoint_left.mpr
      intro w hw hw'
      exact tri {x,y,w} (is3Clique_triple_iff.mpr
        ⟨xy,(G.mem_neighborFinset _ _).mp hw,(G.mem_neighborFinset _ _).mp hw'⟩)
    have dx := (low x).mpr (.inl rfl)
    have dy := (low y).mpr (.inr rfl)
    dsimp [S]
    rw [card_compl,card_union_of_disjoint dis,G.card_neighborFinset_eq_degree,
        G.card_neighborFinset_eq_degree,dx,dy,Fintype.card_fin]
  have closed : Closed G S := by
    intro u hu v eq
    apply mem_compl.mpr
    intro h
    apply mem_compl.mp hu
    exact mem_union.mpr ((mem_union.mp h).imp (same_membership G eq x).mp
      (same_membership G eq y).mp)
  have pure (u : V) (hu : u ∈ S) :
      G.degree u = 9 ∧ ∀ v ∈ G.neighborFinset u, (block G (G.neighborFinset v)).card = 3 := by
    apply all_high G hi classes tw u
    intro v hv
    have adj := (G.mem_neighborFinset _ _).mp hv
    apply high
    intro d
    apply mem_compl.mp hu
    rcases (low v).mp d with rfl | rfl
    · exact mem_union.mpr (.inl ((G.mem_neighborFinset _ _).mpr adj.symm))
    · exact mem_union.mpr (.inr ((G.mem_neighborFinset _ _).mpr adj.symm))
  obtain ⟨z,hz,bad⟩ := exceptional G S closed (by rw [cardS]; decide)
  obtain ⟨dz,good⟩ := pure z hz
  have sub : G.neighborFinset z ⊆ (G.neighborFinset z ∩ side G x) ∪
      (G.neighborFinset z ∩ side G y) := by
    intro u hu
    have adj := (G.mem_neighborFinset _ _).mp hu
    have outside : u ∉ S := fun h =>
      bad ((pure u h).2 z ((G.mem_neighborFinset _ _).mpr adj.symm))
    have du : G.degree u = 9 := by
      apply high
      intro d
      apply mem_compl.mp hz
      rcases (low u).mp d with rfl | rfl
      · exact mem_union.mpr (.inl ((G.mem_neighborFinset _ _).mpr adj.symm))
      · exact mem_union.mpr (.inr ((G.mem_neighborFinset _ _).mpr adj.symm))
    have loc : u ∈ G.neighborFinset x ∪ G.neighborFinset y := by
      by_contra h
      exact outside (mem_compl.mpr h)
    rcases mem_union.mp loc with hx | hy
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hu,mem_filter.mpr ⟨hx,du⟩⟩))
    · exact mem_union.mpr (.inr (mem_inter.mpr ⟨hu,mem_filter.mpr ⟨hy,du⟩⟩))
  have cap := (card_le_card sub).trans (card_union_le _ _)
  rw [G.card_neighborFinset_eq_degree,dz] at cap
  have bx := side_bound G tw z good x sx
  have by' := side_bound G tw z good y sy
  omega

end TwoLow

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H4_R1.H1 := by
  intro G hm lo hi classes upper vol flip
  by_contra bad
  have size : G.edgeFinset.card = 107 := by omega
  exact TwoLow.impossible G hm.1 lo hi classes size
    (Last107.many_twins G hm lo hi size vol flip (Last107.extreme G))
