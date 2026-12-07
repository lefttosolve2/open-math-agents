import OMAReductions.R_wp_1_factorization_conjecture_R3_H2_R1

namespace OddCut
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def crosses (S : Finset V) (f : V → V) := (S.filter fun v => f v ∉ S).card

end OddCut


namespace OddCut
open SimpleGraph

theorem perm_of_same_fibers {α β : Type*} [Finite β] (f g : α → β)
    (h : ∀ a b, f a=f b ↔ g a=g b) : ∃ σ : Equiv.Perm β, ∀ a, σ (f a)=g a := by
  classical
  let rep (v : Set.range f) := v.property.choose
  have spec (v : Set.range f) : f (rep v) = v.val := v.property.choose_spec
  have inj : Function.Injective (fun v : Set.range f => g (rep v)) := by
    intro v w e
    exact Subtype.ext ((spec v).symm.trans (((h _ _).mpr e).trans (spec w)))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair Subtype.val (fun v : Set.range f => g (rep v)) Subtype.val_injective inj
  refine ⟨σ,fun a => ?_⟩
  let v : Set.range f := ⟨f a,a,rfl⟩
  exact (hσ v).trans ((h _ _).mp (spec v))

variable {V K : Type*} (G : SimpleGraph V)

def sideProper (S : Set V) (c : G.edgeSet → K) : Prop :=
  ∀ (e d : G.edgeSet) (v : V), v∈S → v∈e.val → v∈d.val → e≠d → c e≠c d

def boundary (S : Set V) (e : G.edgeSet) : Prop :=
  (∃ v ∈ S, v∈e.val) ∧ ∃ v ∉ S, v∈e.val

theorem glue_iff [Finite K] (S : Set V) : Nonempty (G.lineGraph.Coloring K) ↔
    ∃ l r : G.edgeSet → K, sideProper G S l ∧ sideProper G Sᶜ r ∧
    ∀ e d, boundary G S e → boundary G S d → (l e=l d ↔ r e=r d) := by
  classical
  constructor
  · rintro ⟨c⟩
    have proper (A : Set V) : sideProper G A c := fun e d v _ hv hd hne =>
      c.valid (lineGraph_adj_iff_exists.mpr ⟨hne,v,hv,hd⟩)
    exact ⟨c,c,proper _,proper _,fun _ _ _ _ => Iff.rfl⟩
  · rintro ⟨l,r,hl,hr,hcompat⟩
    let B := {e : G.edgeSet // boundary G S e}
    obtain ⟨σ,hσ⟩ := perm_of_same_fibers (fun e : B => r e) (fun e : B => l e)
      (fun e d => (hcompat _ _ e.property d.property).symm)
    let c (e : G.edgeSet) := if ∃ v ∈ S, v∈e.val then l e else σ (r e)
    have left {e : G.edgeSet} {v : V} (hs : v∈S) (hv : v∈e.val) : c e=l e := if_pos ⟨v,hs,hv⟩
    have right {e : G.edgeSet} {v : V} (hs : v∉S) (hv : v∈e.val) : c e=σ (r e) := by
      dsimp [c]
      split_ifs with h
      · exact (hσ ⟨e,h,v,hs,hv⟩).symm
      · rfl
    refine ⟨Coloring.mk c ?_⟩
    intro e d h
    obtain ⟨hne,v,he,hd⟩ := lineGraph_adj_iff_exists.mp h
    by_cases hs : v∈S
    · rw [left hs he,left hs hd]
      exact hl _ _ _ hs he hd hne
    · rw [right hs he,right hs hd]
      exact σ.injective.ne (hr _ _ _ hs he hd hne)
end OddCut

namespace OddCut

open SimpleGraph

variable {V K : Type*}

theorem boundary_compl (G : SimpleGraph V) (S : Set V) (e : G.edgeSet) :
    boundary G Sᶜ e ↔ boundary G S e := by
  classical
  simp only [boundary, Set.mem_compl_iff, not_not, and_comm]

theorem boundary_count [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (c : G.edgeSet → K) (i : K) (hc : sideProper G (S : Set V) c) (f : V → V)
    (hf : ∀ v ∈ S, ∃ ha : G.Adj v (f v), c ⟨s(v, f v), ha⟩ = i) :
    Nat.card {e : G.edgeSet // boundary G (S : Set V) e ∧ c e = i} = crosses S f := by
  classical
  choose adj color using hf
  let C := S.filter fun v => f v ∉ S
  let E := {e : G.edgeSet // boundary G (S : Set V) e ∧ c e = i}
  let edgeAt (v : V) (hv : v ∈ S) : G.edgeSet := ⟨s(v, f v), adj v hv⟩
  have inside (v : C) : (v : V) ∈ S := (Finset.mem_filter.mp v.property).1
  let fromCrossing (v : C) : E :=
    ⟨edgeAt v (inside v),
      ⟨⟨v, inside v, Sym2.mem_mk_left _ _⟩,
        ⟨f v, (Finset.mem_filter.mp v.property).2, Sym2.mem_mk_right _ _⟩⟩,
      color v (inside v)⟩
  have hinj : Function.Injective fromCrossing := by
    intro v w he
    apply Subtype.ext
    have hpair : s((v : V), f v) = s((w : V), f w) :=
      congrArg (fun e : E => e.val.val) he
    have hmem : (w : V) ∈ s((v : V), f v) := by
      rw [hpair]
      exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hmem with h | h
    · exact h.symm
    · have hw := inside w
      rw [h] at hw
      exact False.elim ((Finset.mem_filter.mp v.property).2 hw)
  have hsurj : Function.Surjective fromCrossing := by
    intro e
    obtain ⟨v, hv, hve⟩ := e.property.1.1
    have hvS : v ∈ S := hv
    have he : edgeAt v hvS = e.val := by
      by_contra hne
      exact hc _ _ v hv (Sym2.mem_mk_left _ _) hve hne
        ((color v hvS).trans e.property.2.symm)
    obtain ⟨w, hw, hwe⟩ := e.property.1.2
    have hmem : w ∈ s(v, f v) := by
      change w ∈ (edgeAt v hvS).val
      rwa [he]
    have hout : f v ∉ S := by
      rcases Sym2.mem_iff.mp hmem with h | h
      · exact False.elim (hw (h.symm ▸ hv))
      · rw [← h]
        exact hw
    exact ⟨⟨v, Finset.mem_filter.mpr ⟨hvS, hout⟩⟩, Subtype.ext he⟩
  calc
    Nat.card E = Nat.card C := Nat.card_congr (Equiv.ofBijective fromCrossing ⟨hinj, hsurj⟩).symm
    _ = crosses S f := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, crosses]

end OddCut

namespace OddCut

open SimpleGraph

private theorem local_neighbor_eq_of_color_eq {V K : Type*} (G : SimpleGraph V)
    {S : Set V} {c : G.edgeSet → K} (hc : sideProper G S c)
    {v w w' : V} (hv : v ∈ S) (h : G.Adj v w) (h' : G.Adj v w')
    (heq : c ⟨s(v, w), h⟩ = c ⟨s(v, w'), h'⟩) : w = w' := by
  by_contra hne
  apply hc _ _ v hv (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) _ heq
  intro hedge
  have hpair := congrArg Subtype.val hedge
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hpair
  rcases hpair with ⟨-, hw⟩ | ⟨hvw, hw'v⟩
  · exact hne hw
  · exact hne (hw'v.trans hvw)

theorem local_mate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (S : Finset V) (hr : G.IsRegularOfDegree k) (c : G.edgeSet → Fin k)
    (hc : sideProper G (S : Set V) c) (ho : Odd S.card) (i : Fin k) :
    ∃ f : V → V, Odd (crosses S f) ∧
      ∀ v ∈ S, ∃ ha : G.Adj v (f v), c ⟨s(v, f v), ha⟩ = i := by
  classical
  have exists_mate (v : V) (hv : v ∈ S) :
      ∃ w : V, ∃ ha : G.Adj v w, c ⟨s(v, w), ha⟩ = i := by
    let incidentColor (w : V) (hw : w ∈ G.neighborFinset v) : Fin k :=
      c ⟨s(v, w), (mem_neighborFinset _ _ _).mp hw⟩
    obtain ⟨w, hw, heq⟩ := Finset.surj_on_of_inj_on_of_card_le incidentColor
      (fun _ _ => Finset.mem_univ _)
      (fun a b ha hb hab => local_neighbor_eq_of_color_eq G hc hv
        ((mem_neighborFinset _ _ _).mp ha) ((mem_neighborFinset _ _ _).mp hb) hab)
      (by simp [card_neighborFinset_eq_degree, hr v]) i (Finset.mem_univ _)
    exact ⟨w, (mem_neighborFinset _ _ _).mp hw, heq.symm⟩
  choose mate hmate_adj hmate_color using exists_mate
  let f (v : V) : V := if hv : v ∈ S then mate v hv else v
  have hcolor (v : V) (hv : v ∈ S) :
      ∃ ha : G.Adj v (f v), c ⟨s(v, f v), ha⟩ = i := by
    simpa only [f, dif_pos hv] using
      (show ∃ ha : G.Adj v (mate v hv), c ⟨s(v, mate v hv), ha⟩ = i from
        ⟨hmate_adj v hv, hmate_color v hv⟩)
  refine ⟨f, ?_, hcolor⟩
  let I := S.filter fun v => f v ∈ S
  have hinv {v : V} (hv : v ∈ I) : f (f v) = v := by
    obtain ⟨hvS, hfvS⟩ := Finset.mem_filter.mp hv
    obtain ⟨ha, hca⟩ := hcolor v hvS
    obtain ⟨hb, hcb⟩ := hcolor (f v) hfvS
    have hback : c ⟨s(f v, v), ha.symm⟩ = i := by
      simpa only [Sym2.eq_swap] using hca
    exact local_neighbor_eq_of_color_eq G hc hfvS hb ha.symm (hcb.trans hback.symm)
  have flip {v : V} (hv : v ∈ I) : f v ∈ I := by
    obtain ⟨hvS, hfvS⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hfvS, by rw [hinv hv]; exact hvS⟩
  let l := Fintype.equivFin V
  let L := I.filter fun v => l v < l (f v)
  let R := I.filter fun v => ¬ l v < l (f v)
  have hne {v : V} (hv : v ∈ I) : l v ≠ l (f v) := by
    obtain ⟨ha, _⟩ := hcolor v (Finset.mem_filter.mp hv).1
    exact fun h => ha.ne (l.injective h)
  have hLR : L.card = R.card := by
    apply Finset.card_bij (fun v _ => f v)
    · intro v hv
      obtain ⟨hi, hlt⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨flip hi, by simpa [hinv hi] using hlt.asymm⟩
    · intro a ha b hb hab
      calc
        a = f (f a) := (hinv (Finset.mem_filter.mp ha).1).symm
        _ = f (f b) := congrArg f hab
        _ = b := hinv (Finset.mem_filter.mp hb).1
    · intro v hv
      obtain ⟨hi, hlt⟩ := Finset.mem_filter.mp hv
      have hgt : l (f v) < l v := lt_of_le_of_ne (le_of_not_gt hlt) (hne hi).symm
      exact ⟨f v, Finset.mem_filter.mpr ⟨flip hi, by simpa [hinv hi] using hgt⟩, hinv hi⟩
  have hsplitI := Finset.card_filter_add_card_filter_not (s := I) (fun v => l v < l (f v))
  have hsplitS := Finset.card_filter_add_card_filter_not (s := S) (fun v => f v ∈ S)
  change L.card + R.card = I.card at hsplitI
  change I.card + crosses S f = S.card at hsplitS
  obtain ⟨a, ha⟩ := ho
  exact ⟨crosses S f / 2, by omega⟩

end OddCut

namespace OddCut
open Finset

theorem unique_triple {E : Type*} [Finite E] {k : ℕ} (f : E → Fin k)
    (hsize : Nat.card E=k+2) (ho : ∀ i, Odd (Nat.card {e // f e=i})) :
    ∃ j, Nat.card {e // f e=j}=3 ∧ ∀ i, i≠j → Nat.card {e // f e=i}=1 := by
  classical
  letI := Fintype.ofFinite E
  have sum : (∑ i, Nat.card {e // f e=i})=k+2 := by
    conv_rhs => rw [←hsize]
    simpa [Nat.card_eq_fintype_card,Fintype.card_subtype] using
      (Finset.card_eq_sum_card_fiberwise (f:=f) (s:=Finset.univ) (t:=Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  choose a ha using ho
  simp only [ha,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at sum
  have hsum : ∑ i, a i=1 := by omega
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : (∑ i, a i)≠0)
  have hjle := Finset.single_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin k))) => Nat.zero_le (a i)) (Finset.mem_univ j)
  refine ⟨j,by rw [ha]; omega,?_⟩
  intro i hij
  have ht := Finset.sum_le_sum_of_subset_of_nonneg (s:={i,j}) (t:=Finset.univ) (Finset.subset_univ _) (f:=a) (by intros; omega)
  simp [hij] at ht
  rw [ha]
  omega

theorem fibers_of_three {E : Type*} [Finite E] {k : ℕ} (f : E → Fin k)
    (hs : Nat.card E=k+2) (ho : ∀ i, Odd (Nat.card {e // f e=i}))
    (a b d : E) (hab : a≠b) (had : a≠d) (hbd : b≠d) (h1 : f a=f b) (h2 : f a=f d) :
    ∀ x y, f x=f y ↔ x=y ∨ ((x=a ∨ x=b ∨ x=d) ∧ (y=a ∨ y=b ∨ y=d)) := by
  classical
  letI := Fintype.ofFinite E
  obtain ⟨j,hj,hone⟩ := unique_triple f hs ho
  let T : Finset E := {a,b,d}
  have ht : T.card=3 := by simp [T,hab,had,hbd]
  let F (i : Fin k) := Finset.univ.filter (fun e => f e=i)
  have hc (i : Fin k) : (F i).card=Nat.card {e // f e=i} := by simp [F,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hmem (e : E) (i : Fin k) : e∈F i ↔ f e=i := by simp [F]
  have hs' : T ⊆ F (f a) := by intro e he; simp only [T,mem_insert,mem_singleton] at he; rcases he with rfl|rfl|rfl <;> simp_all [F]
  have hfa : f a=j := by by_contra h; have hle := Finset.card_le_card hs'; rw [hc,hone _ h,ht] at hle; omega
  have hT : T=F (f a) := Finset.eq_of_subset_of_card_le hs' (by rw [hc,hfa,hj,ht])
  intro x y
  constructor
  · intro h
    by_cases hx : f x=j
    · right
      have hxx : x∈T := hT ▸ (hmem _ _).mpr (hx.trans hfa.symm)
      have hyy : y∈T := hT ▸ (hmem _ _).mpr (h.symm.trans (hx.trans hfa.symm))
      simpa [T] using And.intro hxx hyy
    · left
      exact (Finset.card_le_one_iff (s:=F (f x))).mp (by rw [hc,hone _ hx]) ((hmem _ _).mpr rfl) ((hmem _ _).mpr h.symm)
  · rintro (rfl|⟨hx,hy⟩)
    · rfl
    · rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> simp_all
end OddCut
namespace OddCut
open SimpleGraph

private theorem odd_fibers {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hr : G.IsRegularOfDegree k)
    (S : Finset V) (ho : Odd S.card) (c : G.edgeSet → Fin k) (hc : sideProper G S c) (i : Fin k) :
    Odd (Nat.card {e : G.edgeSet // boundary G S e ∧ c e=i}) := by
  obtain ⟨f,hodd,hm⟩ := local_mate G S hr c hc ho i
  rwa [boundary_count G S c i hc f hm]

end OddCut
open OddCut

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R3_H2_R1.H1 := by
  intro n k G _ hr S ho
  dsimp only
  intro hs l r hl hr' a b d hab had hbd h₁ h₂ h₃ h₄
  classical
  let B := {e : G.edgeSet // boundary G S e}
  have hc : Odd Sᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    have hle := Finset.card_le_univ S
    simp at hle
    obtain ⟨j,hj⟩ := ho
    exact ⟨n-j-1,by omega⟩
  have oddL (i : Fin k) := odd_fibers G hr S ho l hl i
  have oddR (i : Fin k) := odd_fibers G hr Sᶜ hc r (by rw [Finset.coe_compl]; exact hr') i
  have flat (c : G.edgeSet → Fin k) (i : Fin k) : Nat.card {e : B // c e=i} =
      Nat.card {e : G.edgeSet // boundary G S e ∧ c e=i} :=
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (boundary G S) (fun e => c e=i))
  have left := fibers_of_three (E:=B) (fun e => l e) hs (fun i => (flat l i) ▸ oddL i) a b d hab had hbd h₁ h₂
  have right := fibers_of_three (E:=B) (fun e => r e) hs (fun i => by rw [flat]; simpa only [Finset.coe_compl,boundary_compl] using oddR i) a b d hab had hbd h₃ h₄
  refine (glue_iff (K:=Fin k) G (↑S : Set (Fin (2*n)))).mpr ⟨l,r,hl,hr',?_⟩
  intro e d he hd
  exact (left ⟨e,he⟩ ⟨d,hd⟩).trans (right ⟨e,he⟩ ⟨d,hd⟩).symm
