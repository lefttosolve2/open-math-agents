import OMAReductions.R_mo_330734_R1

-- Credit: @vincentkoc
/-!
Two-coloring linear families of induced edge sets. This proves the first branch of
@OriRune's reduction of the graph question formalized by @jagraj28.

For m ≥ 9, packing pairs of edges bounds the number of bad events for independent
colors. For 5 ≤ m ≤ 8, order the graph edges and color the maximum of every
member blue. A failure forces a member's maximum to be another member's minimum.
The conflicting-pair criterion follows András Pluhár, “Greedy Colorings of
Uniform Hypergraphs”, §2.1, proof of Claim 1 (https://www.inf.u-szeged.hu/~pluhar/greedy3.pdf).
We count orders by permuting the labels on the union, and bound the number of
overlapping pairs using incidences in the graph and wedges in its complement.

For m = 2, 3, 4 a finite family of colorings covers every graph, even when the
induced edge sets are not linear. The certificate uses one bit per unordered
edge and checks all induced vertex subsets. On seven vertices, each bit of a
packed natural number checks one possible graph among 65,536 in a block.
-/

namespace InducedEdgeColoring

open Finset OMA.S_mo_330734

theorem pair_count {α : Type*} [DecidableEq α] (U : Finset α)
    (F : Finset (Finset α)) (m : ℕ) (inside : ∀ E ∈ F, E ⊆ U)
    (size : ∀ E ∈ F, m ≤ E.card)
    (lin : ∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1) :
    F.card * m.choose 2 ≤ U.card.choose 2 := by
  classical
  let P (E : Finset α) := E.powersetCard 2
  have dis : (F : Set (Finset α)).PairwiseDisjoint P := by
    intro E hE D hD h
    apply Finset.disjoint_left.mpr
    intro A a b
    obtain ⟨ea,ca⟩ := Finset.mem_powersetCard.mp a
    obtain ⟨da,_⟩ := Finset.mem_powersetCard.mp b
    have c := Finset.card_le_card (Finset.subset_inter ea da)
    have l := lin E hE D hD h
    omega
  have incl : F.biUnion P ⊆ U.powersetCard 2 := by
    intro A hA
    obtain ⟨E,hE,a⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨ea,ca⟩ := Finset.mem_powersetCard.mp a
    exact Finset.mem_powersetCard.mpr ⟨ea.trans (inside E hE),ca⟩
  calc
    _ = ∑ _E ∈ F, m.choose 2 := by simp
    _ ≤ ∑ E ∈ F, (P E).card := Finset.sum_le_sum fun E hE => by
      simpa [P] using Nat.choose_le_choose 2 (size E hE)
    _ = _ := (Finset.card_biUnion dis).symm
    _ ≤ _ := by simpa only [Finset.card_powersetCard] using Finset.card_le_card incl

theorem color_of_few {α : Type*} [DecidableEq α] (U : Finset α)
    (F : Finset (Finset α)) (m : ℕ) (fe : F.Nonempty)
    (inside : ∀ E ∈ F, E ⊆ U) (size : ∀ E ∈ F, m ≤ E.card)
    (few : 2*F.card < 2^m) :
    ∃ c : α → Bool, ∀ E ∈ F, ∃ x ∈ E, ∃ y ∈ E, c x ≠ c y := by
  classical
  let bad (E : Finset α) := (U \ E).powerset ∪ ((U \ E).powerset.image (· ∪ E))
  have cnt (E : Finset α) (h : E ∈ F) : (bad E).card ≤ 2*2^(U.card-m) := by
    have i := inside E h
    have j := size E h
    have p : 2^(U.card-E.card) ≤ 2^(U.card-m) := Nat.pow_le_pow_right (by decide) (by omega)
    have a := Finset.card_union_le (U \ E).powerset ((U \ E).powerset.image (· ∪ E))
    have b := Finset.card_image_le (s := (U \ E).powerset) (f := (· ∪ E))
    simp only [Finset.card_powerset,Finset.card_sdiff_of_subset i] at a b
    dsimp only [bad]
    omega
  obtain ⟨E,hE⟩ := fe
  have hmu := (size E hE).trans (Finset.card_le_card (inside E hE))
  have fewBad : (F.biUnion bad).card < U.powerset.card := by
    calc
      _ ≤ ∑ E ∈ F, (bad E).card := Finset.card_biUnion_le
      _ ≤ ∑ _E ∈ F, 2*2^(U.card-m) := Finset.sum_le_sum cnt
      _ = (2*F.card)*2^(U.card-m) := by simp; ring
      _ < 2^m*2^(U.card-m) := Nat.mul_lt_mul_of_pos_right few (by positivity)
      _ = _ := by rw [←pow_add, Nat.add_sub_of_le hmu, Finset.card_powerset]
  obtain ⟨A,hA,avoid⟩ := Finset.exists_mem_notMem_of_card_lt_card fewBad
  have u := Finset.mem_powerset.mp hA
  refine ⟨fun x => decide (x ∈ A),?_⟩
  intro D hD
  have no : A ∉ bad D := fun badD => avoid (Finset.mem_biUnion.mpr ⟨D,hD,badD⟩)
  have has : ∃ x ∈ D, x ∈ A := by
    by_contra! none
    apply no
    exact Finset.mem_union_left _ (Finset.mem_powerset.mpr fun x hx =>
      Finset.mem_sdiff.mpr ⟨u hx,fun d => none x d hx⟩)
  have lacks : ∃ y ∈ D, y ∉ A := by
    by_contra! allIn
    apply no
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨A \ D,Finset.mem_powerset.mpr ?_,?_⟩
    · exact fun x hx => Finset.mem_sdiff.mpr ⟨u (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩
    · exact Finset.sdiff_union_of_subset allIn
  obtain ⟨x,dx,ax⟩ := has
  obtain ⟨y,dy,ay⟩ := lacks
  exact ⟨x,dx,y,dy,by simp [ax,ay]⟩


theorem threshold (m : ℕ) (hm : 9 ≤ m) : 2*((2*m-1)*(2*m-3)) < 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 : 2*(9+t)-1 = 17+2*t := by omega
    have h2 : 2*(9+t)-3 = 15+2*t := by omega
    have h3 : 2*(9+t+1)-1 = 19+2*t := by omega
    have h4 : 2*(9+t+1)-3 = 17+2*t := by omega
    have h : 2*((19+2*t)*(17+2*t)) ≤ 2*(2*((17+2*t)*(15+2*t))) := by nlinarith
    rw [h1,h2] at ih
    rw [h3,h4]
    omega

theorem large (m : ℕ) (hm : 9 ≤ m) (G : SimpleGraph (Fin (2*m-1))) [DecidableRel G.Adj]
    (F : Finset (Finset (Sym2 (Fin (2*m-1))))) (fe : F.Nonempty)
    (valid : ∀ E ∈ F, m ≤ E.card ∧ ∃ S, E = inducedEdges G S)
    (lin : ∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1) :
    ∃ c : Sym2 (Fin (2*m-1)) → Bool, ∀ E ∈ F, ∃ x ∈ E, ∃ y ∈ E, c x ≠ c y := by
  classical
  have inside (E) (h : E ∈ F) : E ⊆ G.edgeFinset := by
    obtain ⟨S,rfl⟩ := (valid E h).2
    exact OMA.R_mo_330734_R1.induced_subset G S
  have sz := fun E h => (valid E h).1
  apply color_of_few G.edgeFinset F m fe inside sz
  have bound : G.edgeFinset.card ≤ (2*m-1).choose 2 := by
    simpa using G.card_edgeFinset_le_card_choose_two
  have cnt := (pair_count G.edgeFinset F m inside sz lin).trans (Nat.choose_le_choose 2 bound)
  have dbl (k : ℕ) : 2*k.choose 2 = k*(k-1) := by
    simpa [Nat.choose_two_right] using (Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd)
  have cc : (2*m-1).choose 2 = (2*m-1)*(m-1) := by
    have h := dbl (2*m-1)
    have h' : 2*m-1-1 = 2*(m-1) := by omega
    rw [h'] at h
    nlinarith
  rw [cc] at cnt
  have mul : F.card*(m*(m-1)) ≤ ((2*m-1)*(m-1))*((2*m-1)*(m-1)-1) := by
    simpa only [←dbl, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left 2 cnt
  have eqn : (2*m-1)*(m-1)-1 = m*(2*m-3) := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 : 2*(9+t)-1=17+2*t := by omega
    have h2 : 9+t-1=8+t := by omega
    have h3 : 2*(9+t)-3=15+2*t := by omega
    rw [h1,h2,h3]
    have h : (17+2*t)*(8+t) = (9+t)*(15+2*t)+1 := by ring
    omega
  rw [eqn] at mul
  have boundF : F.card ≤ (2*m-1)*(2*m-3) := by
    apply Nat.le_of_mul_le_mul_right (c := m*(m-1)) _ (Nat.mul_pos (by omega) (by omega))
    convert mul using 1 <;> ring
  exact (Nat.mul_le_mul_left 2 boundF).trans_lt (threshold m hm)

def Case (m : ℕ) : Prop := ∀ (G : SimpleGraph (Fin (2*m-1))) [DecidableRel G.Adj],
    2*m-1 ≤ G.edgeFinset.card → ∀ F : Finset (Finset (Sym2 (Fin (2*m-1)))), F.Nonempty →
    (∀ E ∈ F, m ≤ E.card ∧ ∃ S, E = inducedEdges G S) →
    (∀ E ∈ F, ∀ D ∈ F, E ⊆ D → E = D) →
    (∀ E ∈ F, ∀ e ∈ E, ∃ D ∈ F, D ≠ E ∧ E ∩ D = {e}) →
    (∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1) →
    ∃ c : Sym2 (Fin (2*m-1)) → Bool, ∀ E ∈ F, ∃ x ∈ E, ∃ y ∈ E, c x ≠ c y

theorem host_iff : OMA.R_mo_330734_R1.H1 ↔ ∀ m, 2 ≤ m → m ≤ 8 → Case m := by
  constructor
  · exact fun h m hm _ => h m hm
  · intro h m hm
    by_cases small : m ≤ 8
    · exact h m hm small
    · intro G _ _ F ne valid _ _ lin
      exact large m (by omega) G F ne valid lin

end InducedEdgeColoring

namespace InducedEdgeColoring
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Ranking (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)
abbrev Pattern (B : Finset α) (k : ℕ) := (L : ↥(B.powersetCard k)) × ↥(B \ L.val)

theorem pattern_card (B : Finset α) (k : ℕ) :
    Fintype.card (Pattern B k) = B.card.choose k * (B.card-k) := by
  classical
  change Fintype.card (Sigma _) = _
  rw [Fintype.card_sigma]
  calc
    _ = ∑ _L : ↥(B.powersetCard k), (B.card-k) := by
      apply Finset.sum_congr rfl
      intro L _
      have ⟨inside,sz⟩ := Finset.mem_powersetCard.mp L.prop
      rw [Fintype.card_coe,Finset.card_sdiff_of_subset inside,sz]
    _ = _ := by simp

def Realizes (B : Finset α) (k : ℕ) (p : Pattern B k) (r : Ranking α) : Prop :=
  ∀ z ∈ B, z ∈ p.1.val ↔ r z < r p.2.val

theorem realizes_unique {B : Finset α} {k : ℕ} {r : Ranking α}
    {p q : Pattern B k} (hp : Realizes B k p r) (hq : Realizes B k q r) : p=q := by
  obtain ⟨⟨L,l⟩,⟨x,hx⟩⟩ := p
  obtain ⟨⟨M,m⟩,⟨y,hy⟩⟩ := q
  obtain ⟨xB,xL⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨yB,yM⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨lB,lc⟩ := Finset.mem_powersetCard.mp l
  obtain ⟨mB,mc⟩ := Finset.mem_powersetCard.mp m
  change (∀ z ∈ B, z ∈ L ↔ r z < r x) at hp
  change (∀ z ∈ B, z ∈ M ↔ r z < r y) at hq
  have direct (a : r x ≤ r y) : L ⊆ M := fun z hz =>
    (hq z (lB hz)).mpr (((hp z (lB hz)).mp hz).trans_le a)
  have rev (a : r y ≤ r x) : M ⊆ L := fun z hz =>
    (hp z (mB hz)).mpr (((hq z (mB hz)).mp hz).trans_le a)
  have same : L=M := (le_total (r x) (r y)).elim
    (fun a => Finset.eq_of_subset_of_card_le (direct a) (by omega))
    (fun a => (Finset.eq_of_subset_of_card_le (rev a) (by omega)).symm)
  subst M
  have xy : x=y := r.injective (le_antisymm (le_of_not_gt (fun h => yM ((hp y yB).mpr h)))
    (le_of_not_gt (fun h => xL ((hq x xB).mpr h))))
  subst y
  rfl

def label (B L : Finset α) (x z : α) : Fin 4 :=
  if z ∈ L then 0 else if z=x then 1 else if z ∈ B then 2 else 3

theorem label_card (B : Finset α) (k : ℕ) (p : Pattern B k) (i : Fin 4) :
    Fintype.card {z : α // label B p.1.val p.2.val z=i} =
      ![k,1,B.card-(k+1),Fintype.card α-B.card] i := by
  classical
  obtain ⟨⟨L,l⟩,⟨x,hx⟩⟩ := p
  obtain ⟨hL,lk⟩ := Finset.mem_powersetCard.mp l
  obtain ⟨xB,xL⟩ := Finset.mem_sdiff.mp hx
  change Fintype.card {z : α // label B L x z=i} = _
  have mem0 (z : α) : label B L x z=0 ↔ z ∈ L := by
    unfold label; split_ifs <;> simp_all <;> grind
  have mem1 (z : α) : label B L x z=1 ↔ z=x := by
    unfold label; split_ifs <;> simp_all <;> grind
  have mem2 (z : α) : label B L x z=2 ↔ z ∈ B \ insert x L := by
    unfold label; split_ifs <;> simp_all <;> grind
  have mem3 (z : α) : label B L x z=3 ↔ z ∉ B := by
    unfold label; split_ifs <;> simp_all <;> grind
  have ins : insert x L ⊆ B := Finset.insert_subset xB hL
  fin_cases i
  · simpa [mem0,lk] using (Fintype.card_subtype (fun z => label B L x z=0))
  · simpa [mem1] using (Fintype.card_subtype (fun z => label B L x z=1))
  · calc
      _ = Fintype.card ↥(B \ insert x L) := Fintype.card_congr (Equiv.subtypeEquivRight mem2)
      _ = _ := by rw [Fintype.card_coe,Finset.card_sdiff_of_subset ins,Finset.card_insert_of_notMem xL,lk]; rfl
  · simpa [mem3,Finset.card_compl] using (Fintype.card_subtype (fun z => label B L x z=3))

theorem label_spec {B : Finset α} {k : ℕ} (p : Pattern B k) (z : α) :
    (label B p.1.val p.2.val z = 0 ↔ z ∈ p.1.val) ∧
    (label B p.1.val p.2.val z = 1 ↔ z = p.2.val) ∧
    (label B p.1.val p.2.val z ≠ 3 ↔ z ∈ B) := by
  have h := (Finset.mem_powersetCard.mp p.1.prop).1
  have x := Finset.mem_sdiff.mp p.2.prop
  unfold label
  split_ifs <;> simp_all <;> grind

theorem perm_labels (B : Finset α) (k : ℕ) (p q : Pattern B k) :
    ∃ e : Equiv.Perm α, ∀ z, label B q.1.val q.2.val (e z) = label B p.1.val p.2.val z := by
  classical
  let lp := label B p.1.val p.2.val
  let lq := label B q.1.val q.2.val
  let f (i : Fin 4) : {z // lp z=i} ≃ {z // lq z=i} :=
    Fintype.equivOfCardEq ((label_card B k p i).trans (label_card B k q i).symm)
  refine ⟨((Equiv.sigmaFiberEquiv lp).symm.trans (Equiv.sigmaCongrRight f)).trans
    (Equiv.sigmaFiberEquiv lq),fun z => ?_⟩
  exact (f (lp z) ⟨z,rfl⟩).prop

noncomputable def rankSet (B : Finset α) (k : ℕ) (p : Pattern B k) : Finset (Ranking α) := by
  classical
  exact Finset.univ.filter (Realizes B k p)

theorem rankSet_mem {B : Finset α} {k : ℕ} {p : Pattern B k} {r : Ranking α} :
    r ∈ rankSet B k p ↔ Realizes B k p r := by classical simp [rankSet]

theorem rankSet_card_eq (B : Finset α) (k : ℕ) (p q : Pattern B k) :
    (rankSet B k p).card = (rankSet B k q).card := by
  classical
  obtain ⟨e,h⟩ := perm_labels B k p q
  have mem (z : α) : z ∈ B ↔ e z ∈ B := by
    rw [← (label_spec p z).2.2,← (label_spec q (e z)).2.2,h]
  have left (z : α) : z ∈ p.1.val ↔ e z ∈ q.1.val := by
    rw [← (label_spec p z).1,← (label_spec q (e z)).1,h]
  have ex : e p.2.val = q.2.val := (label_spec q _).2.1.mp
    ((h _).trans ((label_spec p _).2.1.mpr rfl))
  let transport := Equiv.equivCongr e (Equiv.refl (Fin (Fintype.card α)))
  rw [← Fintype.card_coe,← Fintype.card_coe]
  apply Fintype.card_congr (Equiv.subtypeEquiv transport ?_)
  intro r
  rw [rankSet_mem,rankSet_mem]
  have act (z : α) : transport r (e z) = r z := by simp [transport]
  constructor
  · intro old w wB
    obtain ⟨z,rfl⟩ := e.surjective w
    rw [←left,←ex,act,act]
    exact old z ((mem z).mpr wB)
  · intro new z zB
    have got := new (e z) ((mem _).mp zB)
    rwa [←left,←ex,act,act] at got

theorem rankSet_bound (B : Finset α) (k : ℕ) (p : Pattern B k) :
    (B.card.choose k * (B.card-k)) * (rankSet B k p).card ≤ Fintype.card (Ranking α) := by
  classical
  have dis : (↑(Finset.univ : Finset (Pattern B k)) : Set (Pattern B k)).PairwiseDisjoint (rankSet B k) := by
    intro a _ b _ neq
    exact Finset.disjoint_left.mpr fun r ha hb => neq (realizes_unique (rankSet_mem.mp ha) (rankSet_mem.mp hb))
  calc
    _ = ∑ _q : Pattern B k, (rankSet B k p).card := by rw [←pattern_card B k,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul]
    _ = ∑ q : Pattern B k, (rankSet B k q).card := Finset.sum_congr rfl fun q _ => rankSet_card_eq B k p q
    _ = _ := (Finset.card_biUnion dis).symm
    _ ≤ _ := Finset.card_le_univ _

end InducedEdgeColoring

namespace InducedEdgeColoring
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

def Span (k : ℕ) := (2*k+1).choose k * (k+1)

def Clash (x : α) (D E : Finset α) (r : Ranking α) : Prop :=
  (∀ z ∈ D, r z ≤ r x) ∧ (∀ z ∈ E, r x ≤ r z)

noncomputable def clashes (x : α) (D E : Finset α) : Finset (Ranking α) := by
  classical exact Finset.univ.filter (Clash x D E)
theorem mem_clashes {x : α} {D E : Finset α} {r : Ranking α} : r ∈ clashes x D E ↔ Clash x D E r := by classical simp [clashes]

theorem clash_bound (D E : Finset α) (x : α) (k : ℕ)
    (dx : x ∈ D) (ex : x ∈ E) (lin : (D ∩ E).card ≤ 1)
    (hd : k+1 ≤ D.card) (he : k+1 ≤ E.card) :
    Span k * (clashes x D E).card ≤ Fintype.card (Ranking α) := by
  classical
  obtain ⟨L,ld,lc⟩ := Finset.exists_subset_card_eq (show k ≤ (D.erase x).card by rw [Finset.card_erase_of_mem dx]; omega)
  obtain ⟨R,re,rc⟩ := Finset.exists_subset_card_eq (show k ≤ (E.erase x).card by rw [Finset.card_erase_of_mem ex]; omega)
  have lx : x ∉ L := fun h => (Finset.mem_erase.mp (ld h)).1 rfl
  have rx : x ∉ R := fun h => (Finset.mem_erase.mp (re h)).1 rfl
  have dj : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have zi := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp (ld hz)).2,(Finset.mem_erase.mp (re hz')).2⟩
    exact (Finset.mem_erase.mp (ld hz)).1 (Finset.card_le_one_iff.mp lin zi (Finset.mem_inter.mpr ⟨dx,ex⟩))
  let B := insert x (L ∪ R)
  have bcard : B.card = 2*k+1 := by
    simp [B,lx,rx,Finset.card_union_of_disjoint dj,lc,rc,two_mul]
  let p : Pattern B k := ⟨⟨L,Finset.mem_powersetCard.mpr ⟨fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h),lc⟩⟩,
    ⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,lx⟩⟩⟩
  have incl : clashes x D E ⊆ rankSet B k p := by
    intro r hr
    obtain ⟨first,last⟩ := mem_clashes.mp hr
    apply rankSet_mem.mpr
    change ∀ z ∈ insert x (L ∪ R), z ∈ L ↔ r z < r x
    intro z hz
    constructor
    · intro l
      exact lt_of_le_of_ne (first z (Finset.mem_erase.mp (ld l)).2)
        (fun eq => (Finset.mem_erase.mp (ld l)).1 (r.injective eq))
    · intro lt
      rcases Finset.mem_insert.mp hz with eq | union
      · exact (lt.ne (congrArg r eq)).elim
      · exact (Finset.mem_union.mp union).resolve_right fun rr => lt.not_ge (last z (Finset.mem_erase.mp (re rr)).2)
  have bd := rankSet_bound B k p
  have sub : B.card-k=k+1 := by omega
  rw [sub,bcard] at bd
  exact (Nat.mul_le_mul_left (Span k) (Finset.card_le_card incl)).trans bd

def familyAt (F : Finset (Finset α)) (x : α) := F.filter (x ∈ ·)

abbrev PairIndex (U : Finset α) (F : Finset (Finset α)) :=
  (x : ↥U) × ↥((familyAt F x.val).offDiag)

theorem index_card (U : Finset α) (F : Finset (Finset α)) :
    Fintype.card (PairIndex U F) = ∑ x ∈ U, (familyAt F x).card * ((familyAt F x).card-1) := by
  classical
  rw [show Fintype.card (PairIndex U F) = _ from Fintype.card_sigma]
  simp only [Fintype.card_coe,Finset.offDiag_card, Nat.mul_sub_one]
  exact Finset.sum_coe_sort U (fun x => (familyAt F x).card * (familyAt F x).card - (familyAt F x).card)

set_option maxHeartbeats 1200000 in
theorem order_color (U : Finset α) (F : Finset (Finset α)) (k : ℕ) (positive : 0 < k)
    (inside : ∀ E ∈ F, E ⊆ U) (size : ∀ E ∈ F, k+1 ≤ E.card)
    (lin : ∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1)
    (count : (∑ x ∈ U, (familyAt F x).card * ((familyAt F x).card-1)) < Span k) :
    ∃ c : α → Bool, ∀ E ∈ F, ∃ x ∈ E, ∃ y ∈ E, c x ≠ c y := by
  classical
  let bad (i : PairIndex U F) : Finset (Ranking α) := clashes i.1.val i.2.val.1 i.2.val.2
  have single (i : PairIndex U F) : Span k * (bad i).card ≤ Fintype.card (Ranking α) := by
    obtain ⟨a,b,ne⟩ := Finset.mem_offDiag.mp i.2.prop
    change i.2.val.1 ∈ F.filter (i.1.val ∈ ·) at a
    change i.2.val.2 ∈ F.filter (i.1.val ∈ ·) at b
    obtain ⟨d,dx⟩ := Finset.mem_filter.mp a
    obtain ⟨e,ex⟩ := Finset.mem_filter.mp b
    exact clash_bound _ _ _ k dx ex (lin _ d _ e ne) (size _ d) (size _ e)
  have pos : 0 < Fintype.card (Ranking α) := Fintype.card_pos_iff.mpr ⟨Fintype.equivFin α⟩
  have few : (Finset.univ.biUnion bad).card < Fintype.card (Ranking α) := by
    have h : Span k * (Finset.univ.biUnion bad).card < Span k * Fintype.card (Ranking α) := calc
      _ ≤ Span k * ∑ i, (bad i).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ i, Span k * (bad i).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _i : PairIndex U F, Fintype.card (Ranking α) := Finset.sum_le_sum fun i _ => single i
      _ = Fintype.card (PairIndex U F) * Fintype.card (Ranking α) := by rw [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul]
      _ < _ := Nat.mul_lt_mul_of_pos_right (by rwa [index_card]) pos
    exact Nat.lt_of_mul_lt_mul_left h
  obtain ⟨r,_,safe⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (Finset.univ.biUnion bad).card < (Finset.univ : Finset (Ranking α)).card by rwa [Finset.card_univ])
  let c (z : α) := decide (∃ D ∈ F, z ∈ D ∧ ∀ y ∈ D, r y ≤ r z)
  refine ⟨c,fun E hE => ?_⟩
  have epos := size E hE
  have ne : E.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a,aE,bot⟩ := E.exists_min_image r ne
  obtain ⟨b,bE,top⟩ := E.exists_max_image r ne
  have cb : c b = true := decide_eq_true ⟨E,hE,bE,top⟩
  suffices ca : c a = false by exact ⟨a,aE,b,bE,by simp [ca,cb]⟩
  apply decide_eq_false
  rintro ⟨D,hD,aD,lo⟩
  have diff : D ≠ E := by
    intro eq
    subst D
    have atMost : E.card ≤ 1 := Finset.card_le_one_iff.mpr fun {x y} hx hy => r.injective
      (le_antisymm ((lo x hx).trans (bot y hy)) ((lo y hy).trans (bot x hx)))
    omega
  let ix : PairIndex U F := ⟨⟨a,inside E hE aE⟩,⟨(D,E),Finset.mem_offDiag.mpr
    ⟨Finset.mem_filter.mpr ⟨hD,aD⟩,Finset.mem_filter.mpr ⟨hE,aE⟩,diff⟩⟩⟩
  exact safe (Finset.mem_biUnion.mpr ⟨ix,Finset.mem_univ _,mem_clashes.mpr ⟨lo,bot⟩⟩)

end InducedEdgeColoring

namespace InducedEdgeColoring
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def star (U : Finset (Sym2 V)) (v : V) := U.filter (v ∈ ·)
def wedges (U : Finset (Sym2 V)) := ∑ v : V,(star U v).card.choose 2

theorem double_count {α β : Type*} (A : Finset α) (B : Finset β)
    (p : α → β → Prop) [DecidableRel p] :
    (∑ a ∈ A, (B.filter (p a)).card) = ∑ b ∈ B, (A.filter (p · b)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

theorem sum_star (U : Finset (Sym2 V)) : ∑ v : V, (star U v).card ≤ 2*U.card := by
  classical
  unfold star
  rw [double_count]
  calc
    _ ≤ ∑ _e ∈ U, 2 := by
      apply Finset.sum_le_sum
      intro e h
      have eq : Finset.univ.filter (· ∈ e) = e.toFinset := by ext; simp [Sym2.mem_toFinset]
      rw [eq,Sym2.card_toFinset]
      split <;> decide
    _ = _ := by simp [Nat.mul_comm]

theorem star_pair (U : Finset (Sym2 V)) {a b : V} (ne : a ≠ b) :
    (star U a ∩ star U b).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro e f he hf
  obtain ⟨ea,eb⟩ := Finset.mem_inter.mp he
  obtain ⟨fa,fb⟩ := Finset.mem_inter.mp hf
  exact Sym2.eq_of_ne_mem ne (Finset.mem_filter.mp ea).2 (Finset.mem_filter.mp eb).2
    (Finset.mem_filter.mp fa).2 (Finset.mem_filter.mp fb).2

theorem wedge_bound (U : Finset (Sym2 V)) : wedges U ≤ U.card.choose 2 := by
  classical
  let part (v : V) := (star U v).powersetCard 2
  have dis : (↑(Finset.univ : Finset V) : Set V).PairwiseDisjoint part := by
    intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro D h h'
    obtain ⟨da,dc⟩ := Finset.mem_powersetCard.mp h
    obtain ⟨db,_⟩ := Finset.mem_powersetCard.mp h'
    have cnt := (Finset.card_le_card (Finset.subset_inter da db)).trans (star_pair U ne)
    omega
  have sub : Finset.univ.biUnion part ⊆ U.powersetCard 2 := by
    intro D hD
    obtain ⟨v,_,h⟩ := Finset.mem_biUnion.mp hD
    obtain ⟨d,c⟩ := Finset.mem_powersetCard.mp h
    exact Finset.mem_powersetCard.mpr ⟨d.trans (Finset.filter_subset _ _),c⟩
  have h := Finset.card_le_card sub
  simpa [Finset.card_biUnion dis,part,wedges] using h

theorem wedge_degree_bound (U : Finset (Sym2 V)) (d : ℕ) (max : ∀ v, (star U v).card ≤ d) :
    2*wedges U ≤ 2*U.card*(d-1) := by
  classical
  unfold wedges
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ v : V,(star U v).card*(d-1) := by
      apply Finset.sum_le_sum; intro v _
      have df (a : ℕ) : 2*a.choose 2=a*(a-1) := by
        simpa [Nat.choose_two_right] using (Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd)
      rw [df]
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (max v) _)
    _ = _ := (Finset.sum_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (sum_star U)

theorem wedge_split_bound (U : Finset (Sym2 V)) (c : V) :
    let d := (star U c).card
    wedges U ≤ d.choose 2 + (U.card-d).choose 2 + 2*(U.card-d) := by
  classical
  let X := U \ star U c
  have cX : X.card=U.card-(star U c).card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have other (v : V) (ne : v ≠ c) : (star U v).card ≤ (star X v).card+1 := by
    have decomp : star U v = star X v ∪ (star U v ∩ star U c) := by
      ext e
      simp [X,star]
      tauto
    calc
      _ = _ := congrArg Finset.card decomp
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left (star_pair U ne) _
  have each (v : V) : (star U v).card.choose 2 ≤
      (if v=c then (star U c).card.choose 2 else 0) + ((star X v).card.choose 2 + (star X v).card) := by
    by_cases eq : v=c
    · subst c; simp
    · rw [if_neg eq,Nat.zero_add]
      have h := Nat.choose_le_choose 2 (other v eq)
      rw [show ((star X v).card+1).choose 2 = (star X v).card.choose 1 + (star X v).card.choose 2 from Nat.choose_succ_succ _ 1] at h
      simpa [Nat.add_comm] using h
  calc
    wedges U ≤ ∑ v : V, ((if v=c then (star U c).card.choose 2 else 0) +
        ((star X v).card.choose 2 + (star X v).card)) := Finset.sum_le_sum fun v _ => each v
    _ = (star U c).card.choose 2 + (wedges X + ∑ v : V,(star X v).card) := by
      simp [Finset.sum_add_distrib,wedges]
    _ ≤ _ := by
      rw [←cX]
      have h := wedge_bound X
      have s := sum_star X
      omega

end InducedEdgeColoring

namespace InducedEdgeColoring
open Finset OMA.S_mo_330734
variable {α : Type*} {V : Type} [Fintype V] [DecidableEq V]

theorem disjoint_budget [DecidableEq α] {ι : Type*} (I : Finset ι) (U : Finset α)
    (f : ι → Finset α) (h : (I : Set ι).PairwiseDisjoint f)
    (inc : ∀ i ∈ I, f i ⊆ U) (k : ℕ) (size : ∀ i ∈ I, k ≤ (f i).card) :
    I.card * k ≤ U.card := by
  classical
  calc
    _ = ∑ _i ∈ I, k := by simp
    _ ≤ ∑ i ∈ I, (f i).card := Finset.sum_le_sum size
    _ = _ := (Finset.card_biUnion h).symm
    _ ≤ _ := Finset.card_le_card (by
      intro a ha
      obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp ha
      exact inc i hi h)

theorem at_bound [DecidableEq α] {U : Finset α} {F : Finset (Finset α)} (x : α) (hx : x ∈ U)
    (m : ℕ) (inside : ∀ E ∈ F, E ⊆ U) (size : ∀ E ∈ F, m ≤ E.card)
    (lin : ∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1) :
    (familyAt F x).card * (m-1) ≤ U.card - 1 := by
  classical
  rw [←Finset.card_erase_of_mem hx]
  apply disjoint_budget (familyAt F x) (U.erase x) (fun E => E.erase x)
  · intro E hE D hD ne
    obtain ⟨e,xe⟩ := Finset.mem_filter.mp hE
    obtain ⟨d,xd⟩ := Finset.mem_filter.mp hD
    apply Finset.disjoint_left.mpr
    intro y a b
    exact (Finset.mem_erase.mp a).1 (Finset.card_le_one_iff.mp (lin E e D d ne)
      (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp a).2,(Finset.mem_erase.mp b).2⟩) (Finset.mem_inter.mpr ⟨xe,xd⟩))
  · intro E e
    exact Finset.erase_subset_erase x (inside E (Finset.mem_filter.mp e).1)
  · intro E hE
    obtain ⟨e,xe⟩ := Finset.mem_filter.mp hE
    rw [Finset.card_erase_of_mem xe]
    exact Nat.sub_le_sub_right (size E e) 1

def far (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) :=
  Finset.univ.filter (fun w => ∀ z ∈ e, Gᶜ.Adj w z)

def near (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (S : Finset V) :=
  S.filter (fun z => z ≠ u ∧ z ≠ v ∧ (G.Adj z u ∨ G.Adj z v))

theorem representative (A : Finset V) (d : V) (h : A.card ≤ 1) : ∃ a, ∀ z ∈ A, z=a := by
  classical
  by_cases p : A.Nonempty
  · obtain ⟨a,ha⟩ := p
    exact ⟨a,fun z hz => Finset.card_le_one_iff.mp h hz ha⟩
  · exact ⟨d,fun z hz => (p ⟨z,hz⟩).elim⟩

theorem induced_mk (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u v : V) :
    s(u,v) ∈ inducedEdges G S ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  simp [inducedEdges,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,Sym2.mem_iff,or_imp,forall_and]

theorem near_two (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (S : Finset V)
    (clean : (far G s(u,v)).card ≤ 1) (big : 5 ≤ (inducedEdges G S).card) :
    2 ≤ (near G u v S).card := by
  classical
  by_contra! short
  obtain ⟨y,hy⟩ := representative (near G u v S) u (by omega)
  obtain ⟨z,hz⟩ := representative (far G s(u,v)) u clean
  have types (t : V) (ht : t∈S) :
      t=u ∨ t=v ∨ t=y ∨ (t=z ∧ ¬G.Adj t u ∧ ¬G.Adj t v) := by
    by_cases a : t=u
    · exact Or.inl a
    by_cases b : t=v
    · exact Or.inr (Or.inl b)
    by_cases c : G.Adj t u ∨ G.Adj t v
    · exact Or.inr (Or.inr (Or.inl (hy t (Finset.mem_filter.mpr ⟨ht,a,b,c⟩))))
    push Not at c
    have f : t ∈ far G s(u,v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun w hw => by
      obtain rfl | rfl := Sym2.mem_iff.mp hw
      · exact (G.compl_adj _ _).mpr ⟨a,c.1⟩
      · exact (G.compl_adj _ _).mpr ⟨b,c.2⟩⟩
    exact Or.inr (Or.inr (Or.inr ⟨hz t f,c⟩))
  have sub : inducedEdges G S ⊆ {s(u,v),s(u,y),s(v,y),s(y,z)} := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      obtain ⟨ab,aS,bS⟩ := (induced_mk _ _ _ _).mp he
      have ba := ab.symm
      have ne := ab.ne
      simp only [Finset.mem_insert,Finset.mem_singleton,Sym2.eq_iff]
      rcases types a aS with h|h|h|⟨h,au,av⟩ <;> rcases types b bS with h'|h'|h'|⟨h',bu,bv⟩ <;> grind
  have := (Finset.card_le_card sub).trans Finset.card_le_four
  omega

theorem clean_bound (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Finset (Sym2 V)))
    (e : Sym2 V) (eg : e ∈ G.edgeFinset) (clean : (far G e).card ≤ 1)
    (valid : ∀ E ∈ F, 5 ≤ E.card ∧ ∃ S, E = inducedEdges G S)
    (lin : ∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1) :
    (familyAt F e).card * 2 ≤ Fintype.card V - 2 := by
  classical
  induction e using Sym2.inductionOn with
  | _ u v =>
    have adj := (G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp eg)
    let w (E : Finset (Sym2 V)) := if h : E ∈ F then ((valid E h).2).choose else ∅
    have appears (E) (h : E∈F) : E = inducedEdges G (w E) := by simpa [w,h] using ((valid E h).2).choose_spec
    let X := (Finset.univ : Finset V) \ {u,v}
    have cardX : X.card = Fintype.card V-2 := by simp [X,Finset.card_sdiff_of_subset,adj.ne]
    rw [←cardX]
    apply disjoint_budget (familyAt F s(u,v)) X (fun E => near G u v (w E))
    · intro E a D b ne
      obtain ⟨e,ue⟩ := Finset.mem_filter.mp a
      obtain ⟨d,ud⟩ := Finset.mem_filter.mp b
      have uvE := (induced_mk G _ _ _).mp ((appears E e) ▸ ue)
      have uvD := (induced_mk G _ _ _).mp ((appears D d) ▸ ud)
      apply Finset.disjoint_left.mpr
      intro z zE zD
      obtain ⟨inE,nu,nv,c⟩ := Finset.mem_filter.mp zE
      obtain ⟨inD,_⟩ := Finset.mem_filter.mp zD
      have eqn {q : V} (qE : q∈w E) (qD : q∈w D) (adj : G.Adj z q) : s(z,q)=s(u,v) :=
        Finset.card_le_one_iff.mp (lin E e D d ne)
          (Finset.mem_inter.mpr ⟨(appears E e) ▸ (induced_mk _ _ _ _).mpr ⟨adj,inE,qE⟩,
            (appears D d) ▸ (induced_mk _ _ _ _).mpr ⟨adj,inD,qD⟩⟩) (Finset.mem_inter.mpr ⟨ue,ud⟩)
      rcases c with c|c
      · exact (Sym2.eq_iff.mp (eqn uvE.2.1 uvD.2.1 c)).elim (fun h => nu h.1) (fun h => nv h.1)
      · exact (Sym2.eq_iff.mp (eqn uvE.2.2 uvD.2.2 c)).elim (fun h => nu h.1) (fun h => nv h.1)
    · intro E h z zE
      obtain ⟨_,nu,nv,_⟩ := Finset.mem_filter.mp zE
      simp [X,nu,nv]
    · intro E h
      have e := (Finset.mem_filter.mp h).1
      exact near_two G u v _ clean ((appears E e) ▸ (valid E e).1)

end InducedEdgeColoring

namespace InducedEdgeColoring
open Finset OMA.S_mo_330734
variable {V : Type} [Fintype V] [DecidableEq V]

def dirty (G : SimpleGraph V) [DecidableRel G.Adj] := G.edgeFinset.filter fun e => 2 ≤ (far G e).card

theorem star_card (H : SimpleGraph V) [DecidableRel H.Adj] (w : V) :
    (star H.edgeFinset w).card = H.degree w := by
  rw [←SimpleGraph.card_incidenceFinset_eq_degree]
  congr 1
  ext e
  simp [star,SimpleGraph.incidenceSet]

theorem far_count (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    (G.edgeFinset.filter (fun e => w ∈ far G e)).card ≤ (star Gᶜ.edgeFinset w).card.choose 2 := by
  classical
  let f (e : Sym2 V) := e.toFinset.image (fun x => s(w,x))
  have fix : Function.Injective (fun x : V => s(w,x)) := fun a b eq =>
    (Sym2.eq_iff.mp eq).elim And.right fun h => h.2.trans h.1
  have inj : Function.Injective f := by
    intro e e' he
    have he' := Finset.image_injective fix he
    exact Sym2.ext fun v => by rw [←Sym2.mem_toFinset,←Sym2.mem_toFinset,he']
  let A := G.edgeFinset.filter (fun e => w ∈ far G e)
  have sub : A.image f ⊆ (star Gᶜ.edgeFinset w).powersetCard 2 := by
    intro a ha
    obtain ⟨e,hE,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨ge,we⟩ := Finset.mem_filter.mp hE
    have hits := (Finset.mem_filter.mp we).2
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨z,zE,rfl⟩ := Finset.mem_image.mp hp
      apply Finset.mem_filter.mpr
      exact ⟨SimpleGraph.mem_edgeFinset.mpr ((Gᶜ.mem_edgeSet).mpr (hits z (Sym2.mem_toFinset.mp zE))),
        Sym2.mem_mk_left _ _⟩
    · change (e.toFinset.image (fun z => s(w,z))).card=2
      rw [Finset.card_image_of_injective _ fix]
      exact Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp ge))
  simpa only [Finset.card_image_of_injective _ inj,Finset.card_powersetCard] using Finset.card_le_card sub

theorem dirty_count (G : SimpleGraph V) [DecidableRel G.Adj] :
    2*(dirty G).card ≤ wedges Gᶜ.edgeFinset := by
  classical
  let A := G.edgeFinset
  have point (e : Sym2 V) : (if 2 ≤ (far G e).card then 2 else 0) ≤ (far G e).card := by split <;> omega
  have eq : 2*(dirty G).card = ∑ e ∈ A, if 2 ≤ (far G e).card then 2 else 0 := by
    rw [dirty,Finset.card_filter,Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by split <;> simp_all
  rw [eq]
  calc
    _ ≤ ∑ e ∈ A,(far G e).card := Finset.sum_le_sum fun e _ => point e
    _ = ∑ w : V,(A.filter (fun e => w ∈ far G e)).card := by
      have H := double_count A (Finset.univ : Finset V) (fun e w => w ∈ far G e)
      simpa only [Finset.filter_mem_eq_inter,Finset.univ_inter] using H
    _ ≤ _ := Finset.sum_le_sum fun w _ => far_count G w

theorem complementary_sizes (G : SimpleGraph V) [DecidableRel G.Adj] :
    Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 - G.edgeFinset.card := by
  classical
  have eq : Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b => simp [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.compl_adj]
  rw [eq,Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono le_top),SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

end InducedEdgeColoring

namespace InducedEdgeColoring
open Finset OMA.S_mo_330734

def degreePairs (d : ℕ) := d*(d-1)
theorem degreePairs_mono : Monotone degreePairs :=
  fun _ _ h => Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)

def maxDirty (g q d : ℕ) := min g ((min (q.choose 2)
    (min (q*(d-1)) (d.choose 2 + (q-d).choose 2 + 2*(q-d))))/2)

def score (m n g q d : ℕ) :=
  let high := (g-1)/(m-1)
  let low := min high ((n-2)/2)
  g*degreePairs low + maxDirty g q d * (degreePairs high-degreePairs low)

def Table (m : ℕ) : Prop :=
  let n := 2*m-1
  ∀ g : Fin (n.choose 2+1), ∀ d : Fin n, d.val ≤ n.choose 2-g.val →
    score m n g.val (n.choose 2-g.val) d.val < Span (m-1)

instance (m : ℕ) : Decidable (Table m) := by unfold Table; infer_instance

set_option maxRecDepth 20000 in
theorem finite_tables (m : ℕ) (lo : 5 ≤ m) (hi : m ≤ 8) : Table m := by
  interval_cases m <;> decide +kernel

theorem middle (m : ℕ) (lo : 5 ≤ m) (hi : m ≤ 8) : Case m := by
  classical
  intro G _ _ F _ valid _ _ lin
  let n := 2*m-1
  let U := G.edgeFinset
  let H := Gᶜ
  let q := H.edgeFinset.card
  let g := U.card
  have gn : g ≤ n.choose 2 := by simpa [g,U,n] using G.card_edgeFinset_le_card_choose_two
  have cq : q = n.choose 2-g := by simpa [q,H,n,g,U] using complementary_sizes G
  have nv : 0 < n := by dsimp [n]; omega
  let v : Fin (2*m-1) := ⟨0,nv⟩
  obtain ⟨w,_,max⟩ := (Finset.univ : Finset (Fin (2*m-1))).exists_max_image
    (fun z => (star H.edgeFinset z).card) ⟨v,Finset.mem_univ _⟩
  let d := (star H.edgeFinset w).card
  have dn : d<n := by simpa [d,star_card,n] using H.degree_lt_card_verts w
  have dq : d≤q := Finset.card_le_card (Finset.filter_subset _ _)
  have smallBad : (dirty G).card ≤ maxDirty g q d := by
    have a := dirty_count G
    have b := wedge_bound H.edgeFinset
    have c := wedge_degree_bound H.edgeFinset d (fun z => max z (Finset.mem_univ _))
    have e := wedge_split_bound H.edgeFinset w
    change wedges H.edgeFinset ≤ d.choose 2+(q-d).choose 2+2*(q-d) at e
    change 2*wedges H.edgeFinset ≤ 2*q*(d-1) at c
    have c' : wedges H.edgeFinset ≤ q*(d-1) := by nlinarith
    apply le_min (Finset.card_le_card (Finset.filter_subset _ _))
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    rw [Nat.mul_comm]
    exact le_min (a.trans b) (le_min (a.trans c') (a.trans e))
  let upper := (g-1)/(m-1)
  let lower := min upper ((n-2)/2)
  have inc (E) (h : E∈F) : E⊆U := by
    obtain ⟨S,rfl⟩ := (valid E h).2
    exact OMA.R_mo_330734_R1.induced_subset G S
  have major (e) (he : e∈U) : (familyAt F e).card ≤ upper :=
    (Nat.le_div_iff_mul_le (show 0 < m - 1 by omega)).mpr (at_bound e he m inc (fun E h => (valid E h).1) lin)
  have minor (e) (he : e∈U) (good : e∉dirty G) : (familyAt F e).card ≤ lower := by
    apply le_min (major e he)
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    have cc : (far G e).card ≤ 1 := by
      by_contra! two
      exact good (Finset.mem_filter.mpr ⟨he,by omega⟩)
    simpa [n] using clean_bound G F e he cc (fun E h => ⟨lo.trans (valid E h).1,(valid E h).2⟩) lin
  have mono : degreePairs lower ≤ degreePairs upper := degreePairs_mono (min_le_left _ _)
  have point (e) (he : e∈U) : degreePairs (familyAt F e).card ≤ degreePairs lower +
      (if e∈dirty G then degreePairs upper - degreePairs lower else 0) := by
    split
    · have h := degreePairs_mono (major e he)
      omega
    · simpa using degreePairs_mono (minor e he (by assumption))
  have tot : (∑ e ∈ U,degreePairs (familyAt F e).card) ≤ score m n g q d := by
    calc
      _ ≤ ∑ e ∈ U, (degreePairs lower + if e∈dirty G then degreePairs upper-degreePairs lower else 0) :=
        Finset.sum_le_sum point
      _ = g*degreePairs lower + (dirty G).card*(degreePairs upper-degreePairs lower) := by
        rw [Finset.sum_add_distrib,←Finset.sum_filter]
        have eq : U.filter (· ∈ dirty G) = dirty G := by
          ext e
          exact Finset.mem_filter.trans ⟨And.right,fun he => ⟨(Finset.mem_filter.mp he).1,he⟩⟩
        rw [eq]
        simp [g]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ smallBad) _
  have tab := finite_tables m lo hi ⟨g,Nat.lt_succ_of_le gn⟩ ⟨d,dn⟩ (show d ≤ n.choose 2-g from cq ▸ dq)
  change score m n g (n.choose 2-g) d < Span (m-1) at tab
  rw [←cq] at tab
  apply order_color U F (m-1) (by omega) inc _ lin (tot.trans_lt tab)
  intro E he
  have := (valid E he).1
  omega

end InducedEdgeColoring

namespace InducedEdgeColoring.Small
def pass {w : ℕ} (m : ℕ) (g c a : BitVec w) : Bool :=
  let t := g &&& a
  (t.cpop.ult (BitVec.ofNat w m)) || ((t &&& c != 0) && (t &&& ~~~c != 0))

def test {w : ℕ} (m : ℕ) (g : BitVec w) (regions colors : List (BitVec w)) : Bool :=
  colors.any fun c => regions.all (pass m g c)

end InducedEdgeColoring.Small

namespace InducedEdgeColoring.Small
open Finset OMA.S_mo_330734
def pack {w : ℕ} (f : Fin w → Bool) : BitVec w :=
  BitVec.cast (List.length_ofFn) (BitVec.ofBoolListLE (List.ofFn f))

theorem pack_get {w : ℕ} (f : Fin w → Bool) (i : Fin w) : (pack f).getLsbD i.val = f i := by
  rw [pack,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  simp [List.getElem?_ofFn,i.isLt]

def onBits {w : ℕ} (x : BitVec w) := Finset.univ.filter fun i : Fin w => x.getLsbD i.val

theorem onBits_card {w : ℕ} (x : BitVec w) : (onBits x).card = x.cpop.toNat := by
  have aux (n acc : ℕ) : x.cpopNatRec n acc = (∑ j ∈ Finset.range n,(x.getLsbD j).toNat) + acc := by
    induction n generalizing acc with
    | zero => simp [BitVec.cpopNatRec]
    | succ n ih => rw [BitVec.cpopNatRec_succ,ih,Finset.sum_range_succ]; omega
  rw [BitVec.toNat_cpop,aux,Nat.add_zero,←Fin.sum_univ_eq_sum_range]
  rw [onBits,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases x.getLsbD i <;> rfl

def region {w n : ℕ} (edge : Fin w → Sym2 (Fin n)) (S : Finset (Fin n)) :=
  pack fun j => decide (∀ v ∈ edge j, v ∈ S)

theorem decode {m w n : ℕ} (hm : m < 2^w) (edge : Fin w → Sym2 (Fin n))
    (inj : Function.Injective edge) (all : ∀ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, ∃ j, edge j=e)
    (regions colors : List (BitVec w)) (table : ∀ g, test m g regions colors = true)
    (listed : ∀ S : Finset (Fin n), region edge S ∈ regions)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ c : Sym2 (Fin n) → Bool, ∀ S, m ≤ (inducedEdges G S).card →
      ∃ x ∈ inducedEdges G S, ∃ y ∈ inducedEdges G S, c x ≠ c y := by
  classical
  let g := pack fun j => decide (edge j ∈ G.edgeFinset)
  obtain ⟨c,_,hc⟩ := List.any_eq_true.mp (table g)
  let col (e : Sym2 (Fin n)) := decide (∃ j : Fin w, edge j=e ∧ c.getLsbD j)
  refine ⟨col,?_⟩
  intro S big
  let a := region edge S
  let t := g &&& a
  have edge_mem (j : Fin w) : j ∈ onBits t ↔ edge j ∈ inducedEdges G S := by
    unfold inducedEdges
    simp only [onBits,Finset.mem_filter,Finset.mem_univ,true_and,t,g,a,region,BitVec.getLsbD_and,
      pack_get,Bool.and_eq_true,decide_eq_true_eq]
  have imageEq : (onBits t).image edge = inducedEdges G S := by
    ext e
    constructor
    · rintro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact (edge_mem _).mp hj
    · intro h
      have edgeG := OMA.R_mo_330734_R1.induced_subset G S h
      obtain ⟨j,rfl⟩ := all e (SimpleGraph.edgeFinset_mono le_top edgeG)
      exact Finset.mem_image.mpr ⟨j,(edge_mem _).mpr h,rfl⟩
  have bigT : m ≤ t.cpop.toNat := by rwa [←onBits_card,←Finset.card_image_of_injective _ inj,imageEq]
  have small : t.cpop.ult (BitVec.ofNat w m) = false := by
    simp [BitVec.ult,Nat.mod_eq_of_lt hm,not_lt.mpr bigT]
  have yes := List.all_eq_true.mp hc a (listed S)
  change (t.cpop.ult (BitVec.ofNat w m) || ((t &&& c != 0) && (t &&& ~~~c != 0))) = true at yes
  rw [small] at yes
  simp only [Bool.false_or,Bool.and_eq_true,bne_iff_ne] at yes
  have bit {v : BitVec w} (h : v ≠ 0) : ∃ j : Fin w, v.getLsbD j = true := by
    by_contra! miss
    apply h
    exact BitVec.eq_of_getLsbD_eq fun i hi => by simpa using miss ⟨i,hi⟩
  obtain ⟨i,hr⟩ := bit yes.1
  obtain ⟨j,hb⟩ := bit yes.2
  simp only [BitVec.getLsbD_and,Bool.and_eq_true] at hr hb
  have nj : c.getLsbD j = false := by simpa [BitVec.getLsbD_not,j.isLt] using hb.2
  have held (l : Fin w) (hl : t.getLsbD l = true) : edge l ∈ inducedEdges G S :=
    (edge_mem l).mp (by simpa [onBits] using hl)
  refine ⟨edge i,held i hr.1,edge j,held j hb.1,?_⟩
  have ri : col (edge i) = true := decide_eq_true ⟨i,rfl,hr.2⟩
  have bj : col (edge j) = false := by
    apply decide_eq_false
    rintro ⟨l,eq,h⟩
    exact Bool.noConfusion ((inj eq ▸ h : c.getLsbD j = true).symm.trans nj)
  simp [ri,bj]

end InducedEdgeColoring.Small

namespace InducedEdgeColoring.Small
def colors2 : List (BitVec 3) := [6,4]
def regions2 : List (BitVec 3) := [0,1,2,4,7]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cover2 : ∀ g : BitVec 3, test 2 g regions2 colors2 = true := by decide +kernel
end InducedEdgeColoring.Small

namespace InducedEdgeColoring.Small
def colors3 : List (BitVec 10) := [198,16,937,892,344,947,437,395,453,55,746,599,334,435,268,348]
def regions3 : List (BitVec 10) := [0,1,2,4,7,8,16,25,32,42,52,63,64,128,193,256,322,388,455,512,584,656,729,800,874,948,1023]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cover3 : ∀ g : BitVec 10, test 3 g regions3 colors3 = true := by decide +kernel
end InducedEdgeColoring.Small

open OMA.S_mo_330734
namespace InducedEdgeColoring.Small
def edge2 : Fin 3 → Sym2 (Fin 3) := ![s(1,0),s(2,0),s(2,1)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem original2 (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] :
    ∃ c : Sym2 (Fin 3) → Bool, ∀ S, 2 ≤ (inducedEdges G S).card →
      ∃ x ∈ inducedEdges G S, ∃ y ∈ inducedEdges G S, c x ≠ c y := by
  apply decode (w := 3) (by decide) edge2 (by decide +kernel) (by decide +kernel) regions2 colors2 cover2 (by decide +kernel) G

def edge3 : Fin 10 → Sym2 (Fin 5) := ![s(1,0),s(2,0),s(2,1),s(3,0),s(3,1),s(3,2),s(4,0),s(4,1),s(4,2),s(4,3)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem original3 (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] :
    ∃ c : Sym2 (Fin 5) → Bool, ∀ S, 3 ≤ (inducedEdges G S).card →
      ∃ x ∈ inducedEdges G S, ∃ y ∈ inducedEdges G S, c x ≠ c y := by
  apply decode (w := 10) (by decide) edge3 (by decide +kernel) (by decide +kernel) regions3 colors3 cover3 (by decide +kernel) G

end InducedEdgeColoring.Small

namespace InducedEdgeColoring.Small
open Finset

def ones (s : ℕ) := 2^(2^s)-1
def column (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    if i=k then ones k <<< (2^k)
    else let v := column i k &&& ones k; v ||| (v <<< (2^k))

theorem bit_column (i k x : ℕ) (ik : i<k) (hx : x<2^k) :
    (column i k).testBit x = x.testBit i := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rw [pow_succ] at hx
    by_cases low : x < 2^k
    · by_cases eq : i=k
      · subst i
        simp [column,Nat.testBit_shiftLeft,show ¬x≥2^k by omega,Nat.testBit_lt_two_pow low]
      · simp [column,eq,ones,Nat.testBit_shiftLeft,low,show ¬x≥2^k by omega,ih x (by omega) low]
    · let y := x-2^k
      have yy : y<2^k := by dsimp [y]; omega
      have sum : x=2^k+y := by dsimp [y]; omega
      by_cases eq : i=k
      · subst i
        rw [sum,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow yy]
        simp [column,ones,Nat.testBit_shiftLeft,yy]
      · have ik' : i<k := by omega
        rw [sum,Nat.testBit_two_pow_add_gt ik' y]
        have high : ¬2^k+y<2^k := by omega
        simp [column,eq,ones,Nat.testBit_shiftLeft,high,yy,ih y ik' yy]

def cols (s h i : ℕ) := if i<s then column i s else if h.testBit (i-s) then ones s else 0

theorem bit_cols (s g i : ℕ) :
    (cols s (g >>> s) i).testBit (g % 2^s) = g.testBit i := by
  have lg := Nat.mod_lt g (by positivity : 0<2^s)
  by_cases p : i<s
  · rw [cols,if_pos p,bit_column _ _ _ p lg]
    simp [Nat.testBit_mod_two_pow,p]
  · rw [cols,if_neg p,Nat.testBit_shiftRight,show s+(i-s)=i by omega]
    split <;> simp_all [ones]

structure Thresholds where
  one : ℕ
  two : ℕ
  three : ℕ
  four : ℕ

def thresholds : List ℕ → Thresholds
  | [] => ⟨0,0,0,0⟩
  | x::xs =>
    let a := thresholds xs
    ⟨a.one ||| x, a.two ||| (a.one &&& x), a.three ||| (a.two &&& x), a.four ||| (a.three &&& x)⟩

theorem bit_thresholds (xs : List ℕ) (l : ℕ) :
    let n := xs.countP (fun x => x.testBit l)
    ((thresholds xs).one.testBit l = true ↔ 1 ≤ n) ∧
    ((thresholds xs).two.testBit l = true ↔ 2 ≤ n) ∧
    ((thresholds xs).three.testBit l = true ↔ 3 ≤ n) ∧
    ((thresholds xs).four.testBit l = true ↔ 4 ≤ n) := by
  induction xs with
  | nil => simp [thresholds]
  | cons x xs ih =>
    obtain ⟨a,b,c,d⟩ := ih
    cases h : x.testBit l <;> simp [thresholds,Nat.testBit_or,Nat.testBit_and,h,a,b,c,d]
    refine ⟨fun h => ?_,by omega,by omega⟩
    simpa using (show 0 < xs.countP (fun x => x.testBit l) by omega)

def anyBits : List ℕ → ℕ
  | [] => 0
  | x::xs => x ||| anyBits xs

theorem bit_any (xs : List ℕ) (l : ℕ) :
    (anyBits xs).testBit l=true ↔ ∃ x∈xs, x.testBit l=true := by
  induction xs with
  | nil => simp [anyBits]
  | cons x xs ih => simp [anyBits,Nat.testBit_or,ih]

def positions {w : ℕ} (a : BitVec w) := (List.range w).filter a.getLsbD

theorem positions_count {w : ℕ} (a g : BitVec w) :
    (positions a).countP g.getLsbD = (g &&& a).cpop.toNat := by
  have aux (n acc : ℕ) : (g &&& a).cpopNatRec n acc =
      (((List.range n).filter a.getLsbD).countP g.getLsbD) + acc := by
    induction n generalizing acc with
    | zero => simp [BitVec.cpopNatRec]
    | succ n ih =>
      rw [BitVec.cpopNatRec_succ,ih,List.range_succ]
      cases p : a.getLsbD n <;> cases q : g.getLsbD n <;> simp [BitVec.getLsbD_and,p,q,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  simp [positions,BitVec.toNat_cpop,aux]

def rowMasks {w : ℕ} (m : ℕ) (col : ℕ → ℕ) (a : BitVec w) :=
  let t := thresholds ((positions a).map col)
  (positions a, if m=2 then t.two else if m=3 then t.three else t.four)

def anyColor {w : ℕ} (col : ℕ → ℕ) (c : BitVec w) (q : Bool) (is : List ℕ) :=
  anyBits ((is.filter (fun i => c.getLsbD i == q)).map col)

def rowPass {w : ℕ} (col : ℕ → ℕ) (o : ℕ) (c : BitVec w) (row : List ℕ × ℕ) :=
  (o ^^^ row.2) ||| (anyColor col c true row.1 &&& anyColor col c false row.1)

def allBits (o : ℕ) : List ℕ → ℕ
  | [] => o
  | x::xs => x &&& allBits o xs

theorem bit_all (xs : List ℕ) (l o : ℕ) (h : o.testBit l=true) :
    (allBits o xs).testBit l=true ↔ ∀ x∈xs, x.testBit l=true := by
  induction xs with
  | nil => simp [allBits,h]
  | cons x xs ih => simp [allBits,Nat.testBit_and,ih]


def truth {w : ℕ} (m s h : ℕ) (regions colors : List (BitVec w)) : ℕ :=
  let col := cols s h
  let o := ones s
  let rows := regions.map (rowMasks m col)
  anyBits (colors.map fun c => allBits o (rows.map (rowPass col o c)))

end InducedEdgeColoring.Small

namespace InducedEdgeColoring.Small

theorem nonzero_iff_bit {w : ℕ} (v : BitVec w) : v ≠ 0 ↔ ∃ i<w, v.getLsbD i=true := by
  constructor
  · intro ne
    by_contra! h
    exact ne (BitVec.eq_of_getLsbD_eq fun i hi => by simpa using h i hi)
  · rintro ⟨i,hi,h⟩ rfl
    simpa using h

theorem anyColor_spec {w : ℕ} (g c a : BitVec w) (col : ℕ → ℕ) (l : ℕ)
    (bits : ∀ i<w, (col i).testBit l = g.getLsbD i) (q : Bool) :
    (anyColor col c q (positions a)).testBit l = true ↔
    (g &&& a &&& (if q then c else ~~~c)) ≠ 0 := by
  rw [anyColor,bit_any,nonzero_iff_bit]
  constructor
  · rintro ⟨v,hv,hit⟩
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hv
    obtain ⟨pos,ci⟩ := List.mem_filter.mp mem
    obtain ⟨ri,ai⟩ := List.mem_filter.mp pos
    have ii := List.mem_range.mp ri
    refine ⟨i,ii,?_⟩
    rw [bits i ii] at hit
    cases q <;> simp_all [BitVec.getLsbD_and,BitVec.getLsbD_not]
  · rintro ⟨i,ii,h⟩
    have hit : g.getLsbD i=true ∧ a.getLsbD i=true ∧ c.getLsbD i=q := by
      cases q <;> simp_all [BitVec.getLsbD_and,BitVec.getLsbD_not]
    exact ⟨col i,List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_filter.mpr
      ⟨List.mem_range.mpr ii,hit.2.1⟩,by simp [hit.2.2]⟩,rfl⟩,(bits i ii).trans hit.1⟩

theorem row_mask_spec {w : ℕ} (g a : BitVec w) (m : ℕ) (low : 2 ≤ m) (high : m ≤ 4)
    (col : ℕ → ℕ) (l : ℕ) (bits : ∀ i<w,(col i).testBit l = g.getLsbD i) :
    (rowMasks m col a).2.testBit l=true ↔ m≤(g &&& a).cpop.toNat := by
  have count : ((positions a).map col).countP (fun x => x.testBit l) =
      (g &&& a).cpop.toNat := by
    rw [←positions_count,List.countP_map]
    apply List.countP_congr
    intro i hi
    simp only [Function.comp_apply,bits i (List.mem_range.mp (List.mem_filter.mp hi).1)]
  obtain ⟨_,b,c,d⟩ := bit_thresholds ((positions a).map col) l
  rw [count] at b c d
  interval_cases m <;> simp [rowMasks,b,c,d]

theorem row_sound {w : ℕ} (g c a : BitVec w) (m : ℕ) (lm : 2 ≤ m) (hm : m ≤ 4)
    (fit : m < 2^w) (col : ℕ → ℕ) (o l : ℕ) (on : o.testBit l=true)
    (bits : ∀ i<w,(col i).testBit l = g.getLsbD i) :
    (rowPass col o c (rowMasks m col a)).testBit l=true ↔ pass m g c a=true := by
  have cut := row_mask_spec g a m lm hm col l bits
  have hr := anyColor_spec g c a col l bits true
  have hb := anyColor_spec g c a col l bits false
  change _ ↔ (g &&& a &&& c) ≠ 0 at hr
  change _ ↔ (g &&& a &&& ~~~c) ≠ 0 at hb
  unfold rowPass pass
  change ((o ^^^ (rowMasks m col a).2) ||| (anyColor col c true (positions a) &&& anyColor col c false (positions a))).testBit l=true ↔ _
  simp only [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and,on,Bool.true_xor,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',hr,hb]
  simp [BitVec.ult,Nat.mod_eq_of_lt fit,←Bool.not_eq_true,cut]

theorem truth_sound {w : ℕ} (m s : ℕ) (lm : 2 ≤ m) (hm : m ≤ 4) (fit : m < 2^w)
    (regions colors : List (BitVec w)) (g : BitVec w)
    (cert : truth m s (g.toNat >>> s) regions colors = ones s) :
    test m g regions colors=true := by
  let l := g.toNat % 2^s
  let col := cols s (g.toNat >>> s)
  have o : (ones s).testBit l = true := by simp [ones,l,Nat.mod_lt _ (by positivity : 0<2^s)]
  have bits (i : ℕ) (_ : i<w) : (col i).testBit l = g.getLsbD i := by
    rw [←BitVec.testBit_toNat]
    exact bit_cols s g.toNat i
  have valid : (truth m s (g.toNat >>> s) regions colors).testBit l = true := by rwa [cert]
  obtain ⟨v,hv,hit⟩ := bit_any _ _ |>.mp valid
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
  refine List.any_eq_true.mpr ⟨c,hc,List.all_eq_true.mpr fun a ha => ?_⟩
  exact (row_sound g c a m lm hm fit col (ones s) l o bits).mp
    ((bit_all _ l _ o).mp hit _ (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,rfl⟩))

end InducedEdgeColoring.Small

namespace InducedEdgeColoring.Small
def colors4 : List (BitVec 21) := [2018502,1808400,1845161,1548156,1450328,275379,204584,111029,1141131,229829,1272836,946231,1605644,1184283,560874,682347,1504065,648295,976471,407886,1644696,1005199,1569047,1341030,1241346,812839,14681,1300763,910114,344856,1195438,342950,843620,1276339,1697836,1106787,1592375,1621880,1372388,1719672,421362,1971468,514941,1649595,931266,1359530,1651664,877994,259507,1241291,988635,1354383,1443096,1031201,433593]
def regions4 : List (BitVec 21) := [0,1,2,4,7,8,16,25,32,42,52,63,64,128,193,256,322,388,455,512,584,656,729,800,874,948,1023,1024,2048,3073,4096,5122,6148,7175,8192,9224,10256,11289,12320,13354,14388,15423,16384,17472,18560,19649,20736,21826,22916,24007,25088,26184,27280,28377,29472,30570,31668,32767,32768,65536,98305,131072,163842,196612,229383,262144,294920,327696,360473,393248,426026,458804,491583,524288,557120,589952,622785,655616,688450,721284,754119,786944,819784,852624,885465,918304,951146,983988,1016831,1048576,1082368,1116160,1149953,1183744,1217538,1251332,1285127,1318912,1352712,1386512,1420313,1454112,1487914,1521716,1555519,1589248,1623104,1656960,1690817,1724672,1758530,1792388,1826247,1860096,1893960,1927824,1961689,1995552,2029418,2063284,2097151]
end InducedEdgeColoring.Small

namespace InducedEdgeColoring.Small
set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem blocks4 (h : Fin 32) : truth 4 16 h.val regions4 colors4 = ones 16 := by
  fin_cases h <;> decide +kernel

theorem cover4 (g : BitVec 21) : test 4 g regions4 colors4 = true := by
  apply truth_sound 4 16 (by decide) (by decide) (by decide)
  have range : g.toNat >>> 16 < 32 := by
    rw [Nat.shiftRight_eq_div_pow]
    have h : g.toNat < 2097152 := g.isLt
    omega
  exact blocks4 ⟨_,range⟩
end InducedEdgeColoring.Small

namespace InducedEdgeColoring.Small
open OMA.S_mo_330734

def edge4 : Fin 21 → Sym2 (Fin 7) := ![s(1,0),s(2,0),s(2,1),s(3,0),s(3,1),s(3,2),s(4,0),s(4,1),s(4,2),s(4,3),s(5,0),s(5,1),s(5,2),s(5,3),s(5,4),s(6,0),s(6,1),s(6,2),s(6,3),s(6,4),s(6,5)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem original4 (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] :
    ∃ c : Sym2 (Fin 7) → Bool, ∀ S, 4 ≤ (inducedEdges G S).card →
      ∃ x ∈ inducedEdges G S, ∃ y ∈ inducedEdges G S, c x ≠ c y := by
  apply decode (w := 21) (by decide) edge4 (by decide +kernel) (by decide +kernel) regions4 colors4 cover4 (by decide +kernel) G

end InducedEdgeColoring.Small

namespace InducedEdgeColoring
open OMA.S_mo_330734

theorem case_of_original (m : ℕ)
    (allGraphs : ∀ (G : SimpleGraph (Fin (2*m-1))) [DecidableRel G.Adj],
      ∃ c : Sym2 (Fin (2*m-1)) → Bool, ∀ S, m ≤ (inducedEdges G S).card →
        ∃ x ∈ inducedEdges G S, ∃ y ∈ inducedEdges G S, c x ≠ c y) : Case m := by
  intro G _ _ F _ valid _ _ _
  obtain ⟨c, hc⟩ := allGraphs G
  refine ⟨c, fun E hE => ?_⟩
  obtain ⟨big, S, rfl⟩ := valid E hE
  exact hc S big

end InducedEdgeColoring

theorem OMA.solution : OMA.R_mo_330734_R1.H1 := by
  apply InducedEdgeColoring.host_iff.mpr
  intro m lo hi
  by_cases h : 5 ≤ m
  · exact InducedEdgeColoring.middle m h hi
  · have bound : m ≤ 4 := by omega
    interval_cases m
    · exact InducedEdgeColoring.case_of_original 2 InducedEdgeColoring.Small.original2
    · exact InducedEdgeColoring.case_of_original 3 InducedEdgeColoring.Small.original3
    · exact InducedEdgeColoring.case_of_original 4 InducedEdgeColoring.Small.original4
