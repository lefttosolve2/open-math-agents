import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2
import Mathlib

/-!
# Proportional Kruskal–Katona on a finite interval of slice sizes

Write u for the layer size and p for u-1. Let a family of missing u-sets
have cardinality between C(v,u) and C(m,u). Its shadow has cardinality
at least the linear interpolation of C(v,p) and C(m,p). Only the two
integer endpoints are used. In particular, a shifted family whose size
is a fraction of a star has an extension layer of at most the same
fraction of the corresponding lower-rank star.
-/

open Finset Finset.Colex
open scoped FinsetFamily Classical

namespace Proportional

variable {n t p m v : ℕ}

lemma initial_sub (S : Finset (Finset (Fin n))) (d : ℕ) (h : d ≤ S.card) :
    ∃ T ⊆ S, T.card = d ∧
      ∀ ⦃A B : Finset (Fin n)⦄, A ∈ T → B ∈ S → toColex B < toColex A → B ∈ T := by
  by_cases he : d = S.card
  · exact ⟨S,Subset.rfl,he.symm,fun _ _ _ hB _ => hB⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image S toColex (card_pos.mp (by omega))
  obtain ⟨T,hT,ht,hord⟩ := initial_sub (S.erase A) d
    (by rw [card_erase_of_mem hA]; omega)
  refine ⟨T,hT.trans (erase_subset _ _),ht,?_⟩
  intro C D hc hd hlt
  refine hord hc (mem_erase.mpr ⟨?_,hd⟩) hlt
  rintro rfl
  exact hlt.not_ge (hmax C (mem_erase.mp (hT hc)).2)
termination_by S.card
decreasing_by exact card_lt_card (erase_ssubset hA)

lemma initial_of_size (F : Finset (Finset (Fin n)))
    (hF : (F : Set (Finset (Fin n))).Sized t) :
    ∃ J : Finset (Finset (Fin n)), IsInitSeg J t ∧ J.card = F.card ∧
      (∂ J).card ≤ (∂ F).card := by
  let S := (univ : Finset (Fin n)).powersetCard t
  have hs : F ⊆ S := fun E he => mem_powersetCard.mpr ⟨subset_univ _,hF he⟩
  obtain ⟨J,hJ,hc,hw⟩ := initial_sub S _ (card_le_card hs)
  have h : IsInitSeg J t := by
    refine ⟨fun E he => (mem_powersetCard.mp (hJ he)).2,?_⟩
    rintro A B ha ⟨hlt,hb⟩
    exact hw ha (mem_powersetCard.mpr ⟨subset_univ _,hb⟩) hlt
  exact ⟨J,h,hc,kruskal_katona hF hc.le h⟩

def first (n j : ℕ) := (univ : Finset (Fin n)).filter (fun x => x.val < j)

lemma size_first {a : ℕ} (ha : a ≤ n) : (first n a).card = a :=
  by unfold first; rw [Fin.card_filter_val_lt]; omega

lemma first_mono {a b : ℕ} (hab : a ≤ b) : first n a ⊆ first n b := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 hab⟩

lemma first_init (n j t : ℕ) : IsInitSeg ((first n j).powersetCard t) t := by
  refine ⟨Set.sized_powersetCard _ _,?_⟩
  rintro A B ha ⟨hlt,hb⟩
  refine mem_powersetCard.mpr ⟨?_,hb⟩
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have h : toColex (image Fin.val B) < toColex (image Fin.val A) := by
    rwa [toColex_image_lt_toColex_image Fin.val_strictMono]
  apply Colex.forall_lt_mono h.le _ _ (mem_image.mpr ⟨x,hx,rfl⟩)
  intro i hi
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hi
  exact (mem_filter.mp ((mem_powersetCard.mp ha).1 ha')).2

lemma nest {S T : Finset (Finset (Fin n))} (hS : IsInitSeg S t)
    (hT : IsInitSeg T t) (hc : S.card ≤ T.card) : S ⊆ T := by
  rcases hS.total hT with h|h
  · exact h
  exact (eq_of_subset_of_card_le h hc).symm.subset

lemma shadow_nest {J : Finset (Finset (Fin n))} (hJ : IsInitSeg J (p+1))
    {a : ℕ} (ht : p+1 ≤ a) (ha : a ≤ n) (hc : a.choose (p+1) ≤ J.card) :
    (first n a).powersetCard p ⊆ ∂ J := by
  have h := kruskal_katona_lovasz_form (i:=1) (by omega) ht ha hJ.1 hc
  refine nest (first_init ..) hJ.shadow ?_
  rw [card_powersetCard,size_first ha]
  simpa only [Nat.add_sub_cancel,Function.iterate_one] using h

/-- Count faces of the new sets after a full v-point block.
Erase one of the p points other than a designated point outside the block. -/
lemma left_count {L V : Finset (Fin n)} {J : Finset (Finset (Fin n))}
    (hJ : J ⊆ L.powersetCard (p+1)) :
    (J \ V.powersetCard (p+1)).card * p ≤
      ((∂ J) \ V.powersetCard p).card * (L.card-p) := by
  classical
  let i : DecidableRel ((· ⊆ ·) : Finset (Fin n) → Finset (Fin n) → Prop) :=
    fun _ _ => Classical.dec _
  refine card_mul_le_card_mul' (· ⊆ ·) (fun E hE => ?_) (fun T hT => ?_)
  · obtain ⟨he,hn⟩ := mem_sdiff.mp hE
    obtain ⟨_,hc⟩ := mem_powersetCard.mp (hJ he)
    have hn' : ¬ E ⊆ V := fun h => hn (mem_powersetCard.mpr ⟨h,hc⟩)
    obtain ⟨z,hz,hv⟩ := not_subset.mp hn'
    have hcard : ((E.erase z).image E.erase).card = p := by
      rw [card_image_of_injOn (E.erase_injOn.mono (coe_subset.mpr (erase_subset _ _))),
        card_erase_of_mem hz,hc,Nat.add_sub_cancel]
    refine hcard.ge.trans (card_le_card ?_)
    intro A hA
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
    obtain ⟨hne,hx'⟩ := mem_erase.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨erase_mem_shadow he hx',
      fun h => hv ((mem_powersetCard.mp h).1 (mem_erase.mpr ⟨hne.symm,hz⟩))⟩,erase_subset _ _⟩
  obtain ⟨ht,_⟩ := mem_sdiff.mp hT
  obtain ⟨A,ha,hta,hc⟩ := mem_shadow_iff_exists_mem_card_add_one.mp ht
  obtain ⟨hl,he⟩ := mem_powersetCard.mp (hJ ha)
  have eq : T.card = p := by omega
  have hcard : ((L \ T).image (fun x => insert x T)).card = L.card-p := by
    rw [card_image_of_injOn,card_sdiff_of_subset (hta.trans hl),eq]
    intro x hx y hy hxy
    have h : x ∈ insert y T := by rw [← show insert x T = insert y T from hxy]; exact mem_insert_self _ _
    exact (mem_insert.mp h).resolve_right (mem_sdiff.mp hx).2
  refine le_trans (card_le_card ?_) hcard.le
  intro E hE
  obtain ⟨hE,hsub⟩ := mem_filter.mp hE
  obtain ⟨hL,hc'⟩ := mem_powersetCard.mp (hJ (mem_sdiff.mp hE).1)
  obtain ⟨x,hx,rfl⟩ := exists_eq_insert_iff.mpr ⟨hsub,by omega⟩
  exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hL (mem_insert_self _ _),hx⟩,rfl⟩


/-- Conversely, extend each face outside the shadow by an earlier point.
No such face is contained in W. A full set outside J loses at least one
choice of deletion since it also has a point outside W. -/
lemma right_count {W V : Finset (Fin n)} (hWV : W ⊆ V)
    {J : Finset (Finset (Fin n))} (hW : W.powersetCard (p+1) ⊆ J)
    (hl : W.powersetCard p ⊆ ∂ J) :
    (V.powersetCard p \ (∂ J)).card * (W.card+1-p) ≤
      (V.powersetCard (p+1) \ J).card * p := by
  let R (T E : Finset (Fin n)) := ∃ x ∈ W, x ∉ T ∧ insert x T = E
  refine card_mul_le_card_mul R (fun T hT => ?_) (fun E hE => ?_)
  · obtain ⟨hT,hn⟩ := mem_sdiff.mp hT
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp hT
    have hn' : ¬ T ⊆ W := fun h => hn (hl (mem_powersetCard.mpr ⟨h,hc⟩))
    have hlt := card_lt_card (show W ∩ T ⊂ T from
      ⟨inter_subset_right,fun h => hn' (h.trans inter_subset_left)⟩)
    have eq : ((W \ T).image (fun x => insert x T)).card = (W \ T).card := by
      apply card_image_of_injOn
      intro x hx y hy hxy
      have h : x ∈ insert y T := by
        rw [← show insert x T = insert y T from hxy]
        exact mem_insert_self _ _
      exact (mem_insert.mp h).resolve_right (mem_sdiff.mp hx).2
    have count : W.card+1-p ≤ ((W \ T).image (fun x => insert x T)).card := by
      rw [eq]
      have := card_sdiff_add_card_inter W T
      omega
    refine count.trans (card_le_card ?_)
    intro E he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨hw,hnx⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset (hWV hw) ht,by rw [card_insert_of_notMem hnx,hc]⟩,?_⟩, x,hw,hnx,rfl⟩
    intro hh
    exact hn (mem_shadow_iff_insert_mem.mpr ⟨x,hnx,hh⟩)
  obtain ⟨he,hn⟩ := mem_sdiff.mp hE
  obtain ⟨_,hc⟩ := mem_powersetCard.mp he
  have hn' : ¬ E ⊆ W := fun h => hn (hW (mem_powersetCard.mpr ⟨h,hc⟩))
  obtain ⟨z,hz,hv⟩ := not_subset.mp hn'
  have hcard : ((E.erase z).image E.erase).card = p := by
    rw [card_image_of_injOn (E.erase_injOn.mono (coe_subset.mpr (erase_subset _ _))),
      card_erase_of_mem hz,hc,Nat.add_sub_cancel]
  refine le_trans (card_le_card ?_) hcard.le
  intro T hT
  obtain ⟨_,x,hx,hnt,hxe⟩ := mem_filter.mp hT
  have hne : x ≠ z := by rintro rfl; exact hv hx
  refine mem_image.mpr ⟨x,mem_erase.mpr ⟨hne,?_⟩,?_⟩
  · rw [← hxe]
    exact mem_insert_self _ _
  rw [← hxe,erase_insert hnt]

lemma between {a b c d t u : ℕ} (ht : 0 < t)
    (h1 : a*t ≤ b*u) (h2 : c*u ≤ d*t) : a*c ≤ b*d := by
  apply Nat.le_of_mul_le_mul_right _ ht
  calc
    a*c*t = a*t*c := by ring
    _ ≤ b*u*c := Nat.mul_le_mul_right _ h1
    _ = b*(c*u) := by ring
    _ ≤ b*(d*t) := Nat.mul_le_mul_left _ h2
    _ = b*d*t := by ring

/- A sharp lower bound on the shadow at a fraction of a star.
The ambient type need only have at least m points. -/
set_option maxHeartbeats 1300000 in
theorem proportional_shadow {F : Finset (Finset (Fin n))}
    (hF : (F : Set (Finset (Fin n))).Sized (p+1))
    (hp : 1 ≤ p) (ht : p+1 ≤ v) (hm : v ≤ m) (hn : m ≤ n)
    (hlo : v.choose (p+1) ≤ F.card) (hhi : F.card ≤ m.choose (p+1)) :
    (m.choose p - (∂ F).card) * (m.choose (p+1) - v.choose (p+1)) ≤
      (m.choose (p+1) - F.card) * (m.choose p - v.choose p) := by
  have hs := Nat.choose_le_choose p hm
  rcases hhi.eq_or_lt with eq|str
  · have k := kruskal_katona_lovasz_form (i:=1) (by omega)
      (ht.trans hm) hn hF eq.ge
    simp only [Function.iterate_one,Nat.add_sub_cancel] at k
    rw [Nat.sub_eq_zero_of_le k,zero_mul]
    exact Nat.zero_le _
  let P (j : ℕ) := j.choose (p+1) ≤ F.card
  let j := Nat.findGreatest P m
  have hj : P j := Nat.findGreatest_spec hm hlo
  have hvm : v ≤ j := by
    by_contra! hn'
    exact Nat.findGreatest_is_greatest hn' hm hlo
  have hjm : j < m := by
    have hle : j ≤ m := Nat.findGreatest_le _
    exact lt_of_le_of_ne hle (by rintro eq; rw [eq] at hj; exact str.not_ge hj)
  have hup : F.card ≤ (j+1).choose (p+1) := by
    exact (lt_of_not_ge (Nat.findGreatest_is_greatest (P:=P)
      (show j < j+1 by omega) hjm)).le
  obtain ⟨J,hI,hJ,hsh⟩ := initial_of_size F hF
  let U := first n m
  let L := first n (j+1)
  let W := first n j
  let V := first n v
  have cu : U.card = m := size_first hn
  have cl : L.card = j+1 := size_first (by omega)
  have cw : W.card = j := size_first (by omega)
  have cv : V.card = v := size_first (by omega)
  have hW : W.powersetCard (p+1) ⊆ J := by
    refine nest (first_init ..) hI ?_
    rw [card_powersetCard,cw,hJ]
    exact hj
  have hL : J ⊆ L.powersetCard (p+1) := by
    refine nest hI (first_init ..) ?_
    rwa [hJ,card_powersetCard,cl]
  have hV : V.powersetCard (p+1) ⊆ J := by
    refine nest (first_init ..) hI ?_
    rwa [card_powersetCard,cv,hJ]
  have hJmax : J ⊆ U.powersetCard (p+1) := by
    refine nest hI (first_init ..) ?_
    rwa [hJ,card_powersetCard,cu]
  have sub : ∂ J ⊆ U.powersetCard p := by
    intro E hE
    obtain ⟨A,hA,hEA,he⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hE
    obtain ⟨h,hc⟩ := mem_powersetCard.mp (hJmax hA)
    exact mem_powersetCard.mpr ⟨hEA.trans h,by omega⟩
  have hsV : V.powersetCard p ⊆ ∂ J :=
    shadow_nest hI ht (by omega) (by omega)
  have hsW : W.powersetCard p ⊆ ∂ J :=
    shadow_nest hI (ht.trans hvm) (by omega) (hJ.symm ▸ hj)
  have le := left_count (V:=V) hL
  have ri := right_count (show W ⊆ U from first_mono hjm.le) hW hsW
  rw [card_sdiff_of_subset hV,card_sdiff_of_subset hsV,
      card_powersetCard,card_powersetCard,cv,cl,hJ] at le
  rw [card_sdiff_of_subset sub,card_sdiff_of_subset hJmax,
      card_powersetCard,card_powersetCard,cu,cw,hJ] at ri
  have key := between hp le ri
  have a := card_le_card hsV
  have b := card_le_card sub
  rw [card_powersetCard,cv] at a
  rw [card_powersetCard,cu] at b
  apply le_trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hsh (m.choose p)))
  rw [show m.choose (p+1) - v.choose (p+1) =
          (m.choose (p+1) - F.card) + (F.card-v.choose (p+1)) by omega,
      show m.choose p - v.choose p =
          (m.choose p - (∂ J).card) + ((∂ J).card-v.choose p) by omega]
  nlinarith only [key]

end Proportional

open Finset Erdos1020
open scoped FinsetFamily Classical
open Proportional

namespace Chord

def star (r s n : ℕ) := n.choose r - (n-s).choose r

end Chord

open Chord

namespace FixedRank.Perfect

variable {n r p m s : ℕ}
abbrev Fam (n : ℕ) := Finset (Finset (Fin n))

def Down (G : Fam n) := ∀ E ∈ G, ∀ i j : Fin n, i < j → i ∉ E → j ∈ E →
    (E ∪ {i}) \ {j} ∈ G

def pref (G : Fam n) (m : ℕ) := G.filter (fun E => E ⊆ first n m)

def link (G : Fam n) (b : Fin n) :=
  ((first n b.val).powerset).filter (fun T => insert b T ∈ G)

lemma mem_link {G : Fam n} {b : Fin n} {T : Finset (Fin n)} :
    T ∈ link G b ↔ T ⊆ first n b.val ∧ insert b T ∈ G := by
  simp only [link,mem_filter,mem_powerset]

lemma before {T : Finset (Fin n)} {b : Fin n} (h : T ⊆ first n b.val) : b ∉ T :=
  fun hb => Nat.lt_irrefl _ (mem_filter.mp (h hb)).2

lemma link_size {G : Fam n} (b : Fin n) (hu : ∀ E ∈ G, E.card = p+1) :
    ∀ T ∈ link G b, T.card = p := by
  intro T ht
  obtain ⟨hs,hg⟩ := mem_link.mp ht
  have hc := hu _ hg
  rwa [card_insert_of_notMem (before hs),Nat.succ_inj] at hc

lemma pref_step (G : Fam n) (b : Fin n) :
    (pref G (b.val+1)).card = (pref G b.val).card + (link G b).card := by
  have he : pref G (b.val+1) = pref G b.val ∪ (link G b).image (insert b) := by
    ext E
    constructor
    · intro h
      obtain ⟨hg,hs⟩ := mem_filter.mp h
      by_cases hv : b ∈ E
      · refine mem_union_right _ (mem_image.mpr ⟨E.erase b,mem_link.mpr ⟨?_,?_⟩,
          insert_erase hv⟩)
        · intro x hx
          obtain ⟨hne,he⟩ := mem_erase.mp hx
          have hlt : x.val < b.val+1 := (mem_filter.mp (hs he)).2
          have ne : x.val ≠ b.val := fun h => hne (Fin.ext h)
          exact mem_filter.mpr ⟨mem_univ _,by omega⟩
        rwa [insert_erase hv]
      refine mem_union_left _ (mem_filter.mpr ⟨hg,?_⟩)
      intro x hx
      have le : x.val < b.val+1 := (mem_filter.mp (hs hx)).2
      have ne : x.val ≠ b.val := fun h => hv (Fin.ext h ▸ hx)
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨hg,hb⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hg,hb.trans (first_mono (Nat.le_succ _))⟩
    obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    obtain ⟨hs,hg⟩ := mem_link.mp ht
    exact mem_filter.mpr ⟨hg,insert_subset (mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_self _⟩)
      (hs.trans (first_mono (Nat.le_succ _)))⟩
  have dis : Disjoint (pref G b.val) ((link G b).image (insert b)) := by
    apply disjoint_left.mpr
    intro E he h
    obtain ⟨T,_,rfl⟩ := mem_image.mp h
    exact before (mem_filter.mp he).2 (mem_insert_self _ _)
  rw [he,card_union_of_disjoint dis,card_image_of_injOn]
  intro A ha B hb hab
  simpa only [erase_insert (before (mem_link.mp ha).1),erase_insert (before (mem_link.mp hb).1)]
    using congrArg (fun D : Finset (Fin n) => D.erase b) hab

lemma star_step (hm : s ≤ m) :
    star (p+1) s (m+1) = star (p+1) s m + star p s m := by
  unfold Chord.star
  rw [show m+1-s=m-s+1 by omega,Nat.choose_succ_succ',Nat.choose_succ_succ']
  have := Nat.choose_le_choose p (Nat.sub_le m s)
  have := Nat.choose_le_choose (p+1) (Nat.sub_le m s)
  omega

lemma star_pos (hr : 1 ≤ r) (hs : 1 ≤ s) (hm : r+s ≤ m) : 0 < star r s m := by
  obtain ⟨p,rfl⟩ : ∃ p, r=p+1 := ⟨r-1,by omega⟩
  unfold Chord.star
  have h0 := Nat.choose_le_choose (p+1) (show m-s+1 ≤ m by omega)
  have h1 := Nat.choose_pos (show p ≤ m-s by omega)
  rw [Nat.choose_succ_succ'] at h0
  omega

lemma avoid_shadow {G : Fam n} (hs : Down G)
    (hu : ∀ E ∈ G, E.card = p+1) (b : Fin n) :
    link G b ⊆ (first n b.val).powersetCard p \
        ∂ ((first n b.val).powersetCard (p+1) \ pref G b.val) := by
  intro T ht
  obtain ⟨hT,hg⟩ := mem_link.mp ht
  refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hT,link_size b hu T ht⟩,?_⟩
  intro hbad
  obtain ⟨x,hx,he⟩ := mem_shadow_iff_insert_mem.mp hbad
  obtain ⟨he',hn⟩ := mem_sdiff.mp he
  have hsub := (mem_powersetCard.mp he').1
  have hlt : x < b := (mem_filter.mp (hsub (mem_insert_self _ _))).2
  have hshift := hs _ hg x b hlt (by simp [hx,ne_of_lt hlt]) (mem_insert_self _ _)
  have eq : (insert b T ∪ {x}) \ {b} = insert x T := by
    ext y
    by_cases h : y = b
    · subst y; simp [before hT,ne_of_gt hlt]
    simp [h]
  exact hn (mem_filter.mpr ⟨eq ▸ hshift,hsub⟩)

set_option maxHeartbeats 1200000 in
theorem growth {G : Fam n} (hd : Down G) (hp : 1 ≤ p) (hu : ∀ E ∈ G, E.card = p+1)
    (b : Fin n) (hm : p+1+s ≤ b.val)
    (hc : (pref G b.val).card ≤ star (p+1) s b.val) :
    (link G b).card * star (p+1) s b.val ≤ (pref G b.val).card * star p s b.val := by
  let U := first n b.val
  let F := U.powersetCard (p+1) \ pref G b.val
  have sub : pref G b.val ⊆ U.powersetCard (p+1) := by
    intro E hE
    obtain ⟨he,h⟩ := mem_filter.mp hE
    exact mem_powersetCard.mpr ⟨h,hu E he⟩
  have hU : U.card = b.val := size_first b.isLt.le
  have hcard : F.card = b.val.choose (p+1) - (pref G b.val).card := by
    unfold F
    rw [card_sdiff_of_subset sub,card_powersetCard,hU]
  have hub : (pref G b.val).card ≤ b.val.choose (p+1) := by
    simpa only [card_powersetCard,hU] using card_le_card sub
  have hs : (F : Set (Finset (Fin n))).Sized (p+1) :=
    fun _ he => (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  have hsub : ∂ F ⊆ U.powersetCard p := by
    intro T hT
    obtain ⟨E,he,ht,eq⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hT
    obtain ⟨h,hc'⟩ := mem_powersetCard.mp (mem_sdiff.mp he).1
    exact mem_powersetCard.mpr ⟨ht.trans h,by omega⟩
  have hgap := Nat.choose_le_choose (p+1) (Nat.sub_le b.val s)
  have hmin : (b.val-s).choose (p+1) ≤ F.card := by
    unfold Chord.star at hc
    omega
  have hprop := proportional_shadow hs hp (by omega : p+1 ≤ b.val-s)
    (Nat.sub_le b.val s) b.isLt.le hmin (by omega)
  have hli : (link G b).card ≤ (U.powersetCard p \ ∂ F).card :=
    card_le_card (avoid_shadow hd hu b)
  rw [card_sdiff_of_subset hsub,card_powersetCard,hU] at hli
  rw [hcard,Nat.sub_sub_self hub] at hprop
  exact (Nat.mul_le_mul_right _ hli).trans hprop

theorem relative_step {G : Fam n} (hd : Down G) (hp : 1 ≤ p) (hu : ∀ E ∈ G, E.card = p+1)
    (b : Fin n) (hm : p+1+s ≤ b.val)
    (hc : (pref G b.val).card ≤ star (p+1) s b.val) :
    (pref G (b.val+1)).card * star (p+1) s b.val ≤
      (pref G b.val).card * star (p+1) s (b.val+1) := by
  have h := growth hd hp hu b hm hc
  rw [pref_step,star_step (by omega),Nat.add_mul,Nat.mul_add]
  omega



end FixedRank.Perfect

theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2.H1 := by
  intro n p s hp G hu hd b hm N S hc
  exact FixedRank.Perfect.relative_step (s:=s) hd hp hu b hm hc
