import FormalConjectures.ErdosProblems.«827»

/-! Credit: @ordinarybob. The fixed-chord existence and uniqueness arguments adapt
Ian Qvist and @ivillar (#1550 and #4882). The double counting and shadow argument
adapt Marcus Buffett's checked overlap bound (#4926). Here the shadow bound is
uniform in the number of points and the chord estimate uses signed centers. -/
open Erdos827 EuclideanGeometry Finset
open scoped Classical
namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R3.Geometry

private theorem two_distances {a b c d e : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist c a = r) (hb : dist d a = r) (he : dist e a = r)
    (ha' : dist c b = s) (hb' : dist d b = s) (he' : dist e b = s) :
    e = c ∨ e = d :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd ha hb he ha' hb' he'

private theorem radius_unique_at_insert {E : Finset ℝ²} (hE : E.card = 2)
    {x : ℝ²} (hx : x ∉ E) {r s : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert x E) s) :
    r = s := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  have hax : a ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hbx : b ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hxx : x ∈ (insert x {a, b} : Finset ℝ²) := by simp
  by_cases he : c = d
  · exact (hc x hxx).symm.trans (he ▸ hd x hxx)
  · exact False.elim (hx (by
      rcases two_distances he hab (hc a hax) (hc b hbx) (hc x hxx)
        (hd a hax) (hd b hbx) (hd x hxx) with h | h <;> simp [h]))

private theorem three_insert_impossible {X E : Finset ℝ²}
    (hX : NoFourConcyclic (X : Set ℝ²)) (hEX : E ⊆ X) (hE : E.card = 2)
    {x y z : ℝ²} (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert y E) r)
    (h₃ : OnCircleOfRadius (insert z E) r) : False := by
  classical
  have centers_ne {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X)
      (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r)
      (hvc : ∀ w ∈ insert v E, dist w c = r) : False := by
    apply hX (↑(insert u (insert v E)) : Set ℝ²)
    · intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huX
      · obtain rfl | hw := Finset.mem_insert.mp hw
        · exact hvX
        · exact hEX hw
    · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [huv, hu]),
        Finset.card_insert_of_notMem hv, hE]
    · refine ⟨c, r, ?_⟩
      intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huc _ (Finset.mem_insert_self ..)
      · exact hvc w hw
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun hh => centers_ne hxX hyX hx hy hxy hc (hh ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  have ha (w : ℝ²) : a ∈ (insert w {a, b} : Finset ℝ²) := by simp
  have hb (w : ℝ²) : b ∈ (insert w {a, b} : Finset ℝ²) := by simp
  obtain h | h := two_distances hab hcd
    ((dist_comm _ _).trans (hc a (ha x))) ((dist_comm _ _).trans (hd a (ha y)))
    ((dist_comm _ _).trans (he a (ha z))) ((dist_comm _ _).trans (hc b (hb x)))
    ((dist_comm _ _).trans (hd b (hb y))) ((dist_comm _ _).trans (he b (hb z)))
  · exact centers_ne hxX hzX hx hz hxz hc (h ▸ he)
  · exact centers_ne hyX hzX hy hz hyz hd (h ▸ he)

private theorem radius_unique {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
    (hr : OnCircleOfRadius T r) (hs : OnCircleOfRadius T s) : r = s := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hE : (T.erase p).card = 2 := by
    have := Finset.card_erase_add_one hp
    omega
  exact radius_unique_at_insert hE (notMem_erase p T)
    (by simpa [insert_erase hp] using hr) (by simpa [insert_erase hp] using hs)

private theorem exists_radius {X : Finset ℝ²} (hX : NonTrilinear (X : Set ℝ²)) {T : Finset ℝ²}
    (hT : T ⊆ X) (h3 : T.card = 3) : ∃ r, OnCircleOfRadius T r := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
  have hcol : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
    hX (hT (by simp)) (hT (by simp)) (hT (by simp)) hab hbc hac
  have hind : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr hcol
  obtain ⟨cs, ⟨_, hcs⟩, _⟩ := hind.existsUnique_dist_eq
  refine ⟨cs.radius, cs.center, fun p hp => ?_⟩
  have hp' : p ∈ Set.range ![a, b, c] := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  exact EuclideanGeometry.mem_sphere.mp (hcs hp')

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R3.Geometry

open Erdos827 EuclideanGeometry Finset OMA.R_Erdos827_erdos_827_variants_n_five_le_R3.Geometry in
theorem OMA.R_Erdos827_erdos_827_variants_n_five_le_R3.radius_coloring : ∀ X : Finset ℝ², InGeneralPosition (X:Set ℝ²) →
  ∃ c : Finset ℝ²→ℝ,
    (∀ T⊆X,T.card=3 → ∀ r, c T=r ↔ OnCircleOfRadius T r) ∧
    ∀ B⊆X,B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2 := by
  intro X hX
  obtain ⟨hNT, hNF⟩ := hX
  classical
  let c : Finset ℝ² → ℝ := fun T => if h : ∃ r, OnCircleOfRadius T r then h.choose else 0
  have hc : ∀ T ⊆ X, T.card = 3 → OnCircleOfRadius T (c T) := by
    intro T hT h3
    have h := exists_radius hNT hT h3
    simp only [c, dif_pos h]
    exact h.choose_spec
  refine ⟨c, ?_, ?_⟩
  · intro T hT h3 r
    constructor
    · rintro rfl
      exact hc T hT h3
    · intro hr
      exact radius_unique h3 (hc T hT h3) hr
  · intro B hB h2 r
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hlt
    rw [Finset.mem_filter, Finset.mem_sdiff] at hx hy hz
    have hins (w : ℝ²) (hw : w ∈ X) (hwB : w ∉ B) :
        OnCircleOfRadius (insert w B) (c (insert w B)) :=
      hc _ (Finset.insert_subset hw hB) (by rw [Finset.card_insert_of_notMem hwB, h2])
    have ox := hins x hx.1.1 hx.1.2
    have oy := hins y hy.1.1 hy.1.2
    have oz := hins z hz.1.1 hz.1.2
    rw [hx.2] at ox
    rw [hy.2] at oy
    rw [hz.2] at oz
    exact three_insert_impossible hNF hB h2 hx.1.1 hy.1.1 hz.1.1 hx.1.2 hy.1.2 hz.1.2
      hxy hxz hyz ox oy oz

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R3.Count
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

lemma exchange {β γ : Type*} (S : Finset β) (T : Finset γ) (R : β → γ → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a ∈ S, (T.filter (R a)).card) = ∑ b ∈ T, (S.filter fun a => R a b).card := by
  simp only [card_filter]
  exact sum_comm

lemma restrict_below (X d : Finset α) (sub : d⊆X) (k : ℕ) :
    ((X.powersetCard k).filter (· ⊆ d)) = d.powersetCard k := by
  ext z
  simp only [mem_filter,mem_powersetCard]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans sub,h.2⟩,h.1⟩⟩

lemma choose_sum {β γ : Type*} (S : Finset β) (D : Finset γ) (R : β → γ → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a ∈ S, ((D.filter (R a)).card).choose 2) =
    ∑ Q ∈ D.powersetCard 2, (S.filter fun a => ∀ d ∈ Q, R a d).card := by
  have one (a : β) : (D.filter (R a)).powersetCard 2 =
      (D.powersetCard 2).filter (fun Q => ∀ d ∈ Q, R a d) := by
    ext Q
    simp only [mem_filter,mem_powersetCard]
    constructor
    · intro h
      exact ⟨⟨h.1.trans (filter_subset _ _),h.2⟩,fun d hd => (mem_filter.mp (h.1 hd)).2⟩
    · rintro ⟨⟨sub,sz⟩,rel⟩
      exact ⟨fun d hd => mem_filter.mpr ⟨sub hd,rel d hd⟩,sz⟩
  calc _ = ∑ a ∈ S, ((D.powersetCard 2).filter (fun Q => ∀ d ∈ Q, R a d)).card :=
         sum_congr rfl fun a _ => (card_powersetCard 2 (D.filter (R a))).symm.trans (congrArg Finset.card (one a))
       _ = _ := exchange _ _ _

lemma pair_shadow (X : Finset α) (D : Finset (Finset α)) (hd : D ⊆ X.powersetCard 4) :
    (∑ B ∈ X.powersetCard 3, ((D.filter (B ⊆ ·)).card).choose 2) ≤
    ∑ Y ∈ X.powersetCard 5, ((D.filter (· ⊆ Y)).card).choose 2 := by
  rw [choose_sum (X.powersetCard 3) D (fun B d => B⊆d),
      choose_sum (X.powersetCard 5) D (fun Y d => d⊆Y)]
  apply sum_le_sum
  intro Q hQ
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hQ
  obtain ⟨d,e,ne,rfl⟩ := card_eq_two.mp sz
  have ds := mem_powersetCard.mp (hd (sub (by simp : d ∈ ({d,e} : Finset _))))
  have es := mem_powersetCard.mp (hd (sub (by simp : e ∈ ({d,e} : Finset _))))
  have hlt : (d∩e).card < 4 := by
    by_contra! h
    have one := eq_of_subset_of_card_le (inter_subset_left (s₁ := d) (s₂ := e)) (ds.2 ▸ h)
    have two := eq_of_subset_of_card_le (inter_subset_right (s₁ := d) (s₂ := e)) (es.2 ▸ h)
    exact ne (one.symm.trans two)
  by_cases haveB : ∃ B ∈ X.powersetCard 3, B⊆d ∧ B⊆e
  · obtain ⟨B,hB,hBd,hBe⟩ := haveB
    have z := card_le_card (subset_inter hBd hBe)
    have sb := (mem_powersetCard.mp hB).2
    have hi : (d∩e).card=3 := by omega
    have un := card_union_add_card_inter d e
    have hu : d∪e ∈ X.powersetCard 5 :=
      mem_powersetCard.mpr ⟨union_subset ds.1 es.1,by omega⟩
    have small : ((X.powersetCard 3).filter (fun a => ∀ b ∈ ({d,e}:Finset _), a⊆b)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      have ident (z) (hz : z ∈ (X.powersetCard 3).filter (fun a => ∀ b ∈ ({d,e}:Finset _), a⊆b)) :
          z=d∩e := by
        obtain ⟨hz,holds⟩ := mem_filter.mp hz
        apply eq_of_subset_of_card_le (subset_inter (holds d (by simp)) (holds e (by simp)))
        rw [hi,(mem_powersetCard.mp hz).2]
      exact (ident a ha).trans (ident b hb).symm
    apply small.trans
    apply card_pos.mpr
    exact ⟨d∪e,mem_filter.mpr ⟨hu,by simp⟩⟩
  · have no : ((X.powersetCard 3).filter (fun a => ∀ b ∈ ({d,e}:Finset _), a⊆b)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha,ok⟩ := mem_filter.mp ha
      exact haveB ⟨a,ha,ok d (by simp),ok e (by simp)⟩
    rw [no,card_empty]
    exact Nat.zero_le _

lemma shadow_budget (X : Finset α) (D : Finset (Finset α)) (t : ℕ)
    (hd : D ⊆ X.powersetCard 4) :
    5*((X.powersetCard 5).filter fun Y => ∃ d ∈ D, d⊆Y).card + 8*t*D.card ≤
      5*((X.card-4)*D.card) + 2*(t+1).choose 2*(X.card.choose 3) := by
  let A := X.powersetCard 3
  let Z := X.powersetCard 5
  let n (B : Finset α) := (D.filter (B ⊆ ·)).card
  let k (Y : Finset α) := (D.filter (· ⊆ Y)).card
  have na : (∑ B ∈ A, n B) = 4*D.card := by
    change (∑ B ∈ A, (D.filter (B⊆·)).card) = _
    rw [exchange A D (fun B d => B⊆d)]
    have one (d) (h : d∈D) : (A.filter (·⊆d)).card=4 := by
      obtain ⟨s,sz⟩ := mem_powersetCard.mp (hd h)
      dsimp only [A]
      rw [restrict_below _ _ s,card_powersetCard,sz]; decide
    simpa [mul_comm] using sum_congr rfl one
  have kz : (∑ Y ∈ Z, k Y) = (X.card-4)*D.card := by
    change (∑ Y ∈ Z, (D.filter (·⊆Y)).card) = _
    rw [exchange Z D (fun Y d => d⊆Y)]
    have one (d) (h : d∈D) : (Z.filter (d⊆·)).card=X.card-4 := by
      obtain ⟨s,sz⟩ := mem_powersetCard.mp (hd h)
      dsimp only [Z]
      rw [card_filter_powersetCard_subset _ _ _ s (by omega),sz]; simp
    simpa [mul_comm] using sum_congr rfl one
  have choose_low (a t : ℕ) : t*a ≤ a.choose 2 + (t+1).choose 2 := by
    induction a generalizing t with
    | zero => simp
    | succ a ih =>
      cases t with
      | zero => simp
      | succ t =>
        have h := ih t
        have h1 : (a+1).choose 2 = a.choose 2+a := by rw [Nat.choose_succ_succ, Nat.choose_one_right,add_comm]
        have h2 : (t+2).choose 2 = (t+1).choose 2+(t+1) := by rw [Nat.choose_succ_succ, Nat.choose_one_right,add_comm]
        rw [h1,h2]
        nlinarith only [h]
  have countA : A.card=X.card.choose 3 := card_powersetCard ..
  have lo := sum_le_sum (s := A) (fun B _ => choose_low (n B) t)
  simp only [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,countA,na] at lo
  have common := pair_shadow X D hd
  change (∑ B ∈ A, (n B).choose 2) ≤ ∑ Y ∈ Z, (k Y).choose 2 at common
  have upper (Y) (hY : Y∈Z) : 2*(k Y).choose 2 + 5*(if 0<k Y then 1 else 0) ≤ 5*k Y := by
    have h : D.filter (·⊆Y) ⊆ Y.powersetCard 4 := fun d h => mem_powersetCard.mpr
      ⟨(mem_filter.mp h).2,(mem_powersetCard.mp (hd (mem_filter.mp h).1)).2⟩
    have bound := card_le_card h
    rw [card_powersetCard,(mem_powersetCard.mp hY).2] at bound
    change k Y ≤ 5 at bound
    generalize e : k Y = a at *
    interval_cases a <;> decide
  have up := sum_le_sum upper
  simp only [sum_add_distrib,←mul_sum,kz] at up
  have c : ((X.powersetCard 5).filter fun Y => ∃ d ∈ D,d⊆Y).card =
      ∑ Y ∈ Z, if 0<k Y then 1 else 0 := by
    rw [card_filter]
    apply sum_congr rfl
    intro Y _
    have iff : (∃ d ∈ D,d⊆Y) ↔ 0<k Y := by simp only [k,card_pos,filter_nonempty_iff]
    simp only [iff]
  rw [c]
  nlinarith only [lo,common,up]

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R3.Count


namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R3.Count
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

private theorem paired_energy (S : Finset (Finset α)) (c : Finset α → ℝ) (F : Finset (Finset α))
    (p q : Finset α → Finset α)
    (pair : ∀ Y∈F, p Y∈S ∧ q Y∈S ∧ p Y ≠ q Y ∧ c (p Y)=c (q Y) ∧ p Y ∪ q Y=Y) :
    2*F.card ≤ ∑ T ∈ S, ((S.filter fun U => c U=c T).erase T).card := by
  classical
  let R (Y T : Finset α) := T=p Y ∨ T=q Y
  have low (Y) (h : Y∈F) : 2 ≤ (S.filter (R Y)).card := by
    obtain ⟨hp,hq,ne,_,_⟩ := pair Y h
    have eq : S.filter (R Y)={p Y,q Y} := by ext T; simp [R]; aesop
    simp [eq,ne]
  have high (T) (hT : T ∈ S) : (F.filter (fun Y => R Y T)).card ≤ ((S.filter fun U => c U=c T).erase T).card := by
    let other (Y : Finset α) := if T=p Y then q Y else p Y
    have info {Y} (h : Y ∈ F.filter (fun Y => R Y T)) :
        other Y ∈ S ∧ other Y ≠ T ∧ c (other Y) = c T ∧ T ∪ other Y=Y := by
      obtain ⟨hY,rel⟩ := mem_filter.mp h
      obtain ⟨hp,hq,ne,col,un⟩ := pair Y hY
      rcases rel with e|e
      · simp only [other,e,ite_true]
        exact ⟨hq,ne.symm,col.symm,un⟩
      · simp only [other,e,if_neg ne.symm]
        exact ⟨hp,ne,col,(union_comm _ _).trans un⟩
    have cmp : (F.filter (fun Y => R Y T)).card ≤ ((S.filter fun U => c U=c T).erase T).card := by
      apply card_le_card_of_injOn other
      · intro Y h
        obtain ⟨hs,hn,hc,_⟩ := info h
        exact mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hs,hc⟩⟩
      · intro Y hY Z hZ eq
        rw [←(info hY).2.2.2,←(info hZ).2.2.2,eq]
    exact cmp
  have h := sum_le_sum low
  rw [exchange F S R,sum_const,smul_eq_mul,mul_comm] at h
  exact h.trans (sum_le_sum high)

lemma vertex_fiber (X : Finset α) (c : Finset α → ℝ) (a : α) (r : ℝ) (k : ℕ)
    (cap : (((X.erase a).powersetCard 2).filter (fun B => c (insert a B)=r)).card ≤ k) :
    (((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T=r)).card ≤ k := by
  apply le_trans _ cap
  apply card_le_card_of_injOn (fun T : Finset α => T.erase a)
  · intro T hT
    obtain ⟨hT,col⟩ := mem_filter.mp hT
    obtain ⟨hT,contains⟩ := mem_filter.mp hT
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hT
    have ha := singleton_subset_iff.mp contains
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨erase_subset_erase _ sub,?_⟩,?_⟩
    · rw [card_erase_of_mem ha,sz]
    · simpa only [insert_erase ha] using col
  · intro T hT U hU eq
    have h (V) (hv : V ∈ ((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T=r)) :
        a∈V := singleton_subset_iff.mp (mem_filter.mp (mem_filter.mp hv).1).2
    exact (insert_erase (h _ hT)).symm.trans ((congrArg (insert a) eq).trans (insert_erase (h _ hU)))

lemma edge_fiber (X B : Finset α) (c : Finset α → ℝ) (r : ℝ) (sb : B.card=2)
    (cap : ((X\B).filter fun z => c (insert z B)=r).card ≤ 2) :
    (((X.powersetCard 3).filter (B ⊆ ·)).filter (fun T => c T=r)).card ≤ 2 := by
  let S := ((X.powersetCard 3).filter (B ⊆ ·)).filter fun T => c T=r
  let Z := (X\B).filter fun z => c (insert z B)=r
  have sub : S ⊆ Z.image (fun z => insert z B) := by
    intro T h
    obtain ⟨hT,col⟩ := mem_filter.mp h
    obtain ⟨hT,contains⟩ := mem_filter.mp hT
    obtain ⟨tx,st⟩ := mem_powersetCard.mp hT
    have cs : (T\B).card=1 := by rw [card_sdiff_of_subset contains,st,sb]
    obtain ⟨z,hz⟩ := card_eq_one.mp cs
    have inD : z∈T\B := by rw [hz]; simp
    have eq : insert z B=T := by
      rw [←singleton_union,←hz,sdiff_union_of_subset contains]
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨tx (mem_sdiff.mp inD).1,(mem_sdiff.mp inD).2⟩,eq ▸ col⟩,eq⟩
  exact (card_le_card sub).trans (card_image_le.trans cap)

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R3.Count


namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R3.Count
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]


/-- If each color occurs at most once on either side, distinct equal-color
pairs form a matching from one side to the other. -/
private theorem split_budget (S F : Finset (Finset α)) (c : Finset α → ℝ)
    (p q : Finset α → Finset α) (pos : Finset α → Prop)
    (pair : ∀ Y ∈ F, p Y∈S ∧ q Y∈S ∧ p Y ≠ q Y ∧ c (p Y)=c (q Y) ∧ p Y ∪ q Y=Y)
    (sep : ∀ T ∈ S, ∀ U ∈ S, c T = c U → (pos T ↔ pos U) → T = U) :
    F.card ≤ min (S.filter pos).card (S.filter (fun T => ¬ pos T)).card := by
  classical
  let lo (Y : Finset α) := if pos (p Y) then p Y else q Y
  let hi (Y : Finset α) := if pos (p Y) then q Y else p Y
  have prop (Y) (hY : Y ∈ F) : lo Y ∈ S ∧ hi Y ∈ S ∧ pos (lo Y) ∧ ¬pos (hi Y) ∧
      c (lo Y) = c (hi Y) ∧ lo Y ∪ hi Y = Y := by
    obtain ⟨hp,hq,hn,he,hu⟩ := pair Y hY
    have hx : ¬ (pos (p Y) ↔ pos (q Y)) := fun h => hn (sep _ hp _ hq he h)
    by_cases h : pos (p Y)
    · have hq' : ¬pos (q Y) := fun h' => hx ⟨fun _ => h',fun _ => h⟩
      simp only [lo,hi,if_pos h]
      exact ⟨hp,hq,h,hq',he,hu⟩
    · have hq' : pos (q Y) := by by_contra h'; exact hx ⟨fun h0 => (h h0).elim,fun h0 => (h' h0).elim⟩
      simp only [lo,hi,if_neg h]
      exact ⟨hq,hp,hq',h,he.symm,(union_comm _ _).trans hu⟩
  apply le_min
  · apply card_le_card_of_injOn lo
    · intro Y hY
      exact mem_filter.mpr ⟨(prop _ hY).1,(prop _ hY).2.2.1⟩
    · intro Y hY Z hZ he
      obtain ⟨_,hy,_,hny,hcy,huy⟩ := prop _ hY
      obtain ⟨_,hz,_,hnz,hcz,huz⟩ := prop _ hZ
      have eq := sep _ hy _ hz (hcy.symm.trans ((congrArg c he).trans hcz))
        ⟨fun h => (hny h).elim,fun h => (hnz h).elim⟩
      rw [← huy,← huz,he,eq]
  · apply card_le_card_of_injOn hi
    · intro Y hY
      exact mem_filter.mpr ⟨(prop _ hY).2.1,(prop _ hY).2.2.2.1⟩
    · intro Y hY Z hZ he
      obtain ⟨hy,_,hpy,_,hcy,huy⟩ := prop _ hY
      obtain ⟨hz,_,hpz,_,hcz,huz⟩ := prop _ hZ
      have eq := sep _ hy _ hz (hcy.trans ((congrArg c he).trans hcz.symm))
        ⟨fun _ => hpz,fun _ => hpy⟩
      rw [← huy,← huz,he,eq]

private noncomputable def through (X B : Finset α) := (X.powersetCard 3).filter (B ⊆ ·)

private noncomputable def linkEnergy (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, ∑ T ∈ through X {a}, (((through X {a}).filter fun U => c U=c T).erase T).card

private noncomputable def sideBudget (X : Finset α) (pos : Finset α → Finset α → Prop) : ℕ :=
  ∑ B ∈ X.powersetCard 2, min ((through X B).filter (pos B)).card
      ((through X B).filter (fun T => ¬pos B T)).card

private noncomputable def rainbowCount (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ((X.powersetCard 5).filter fun Y => Set.InjOn c (Y.powersetCard 3 : Set (Finset α))).card

/-- Necessary inequalities on the number of bad four-sets and the number
of uncovered five-sets for a counterexample of any finite order. -/
theorem all_budgets (X : Finset α) (c : Finset α → ℝ)
    (pos : Finset α → Finset α → Prop)
    (side : ∀ B ∈ X.powersetCard 2, ∀ T ∈ through X B, ∀ U ∈ through X B,
      c T = c U → (pos B T ↔ pos B U) → T = U)
    :
    ∃ d e s : ℕ, d ≤ sideBudget X pos ∧
      2*(2*d+e) ≤ linkEnergy X c ∧
      (∀ t : ℕ, 5*s+8*t*d ≤ 5*((X.card-4)*d) + 2*(t+1).choose 2*(X.card.choose 3)) ∧ s+e+rainbowCount X c=X.card.choose 5 := by
  classical
  let bad (Y : Finset α) := ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))
  let D := (X.powersetCard 4).filter bad
  let W := (X.powersetCard 5).filter fun Y => ¬ ∃ d∈D,d⊆Y
  let E := W.filter bad
  let F := D∪E
  have fd : D ⊆ F := subset_union_left
  have fe : E ⊆ F := subset_union_right
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have eX : E ⊆ X.powersetCard 5 := (filter_subset _ _).trans (filter_subset _ _)
  have points {Y : Finset α} (hY : Y ∈ F) : Y⊆X := by
    rcases mem_union.mp hY with h|h
    · exact (mem_powersetCard.mp (dX h)).1
    · exact (mem_powersetCard.mp (eX h)).1
  have de : Disjoint D E := disjoint_left.mpr fun Y hd he => by
    have four := (mem_powersetCard.mp (dX hd)).2
    have five := (mem_powersetCard.mp (eX he)).2
    omega
  have pick (Y : Finset α) (hY : Y∈F) :
      ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
        p≠q ∧ c p=c q ∧ p∪q=Y := by
    have hb : bad Y := by
      rcases mem_union.mp hY with h|h
      · exact (mem_filter.mp h).2
      · exact (mem_filter.mp h).2
    change ¬ Set.InjOn _ _ at hb
    simp only [Set.InjOn,not_forall] at hb
    push Not at hb
    obtain ⟨p,hp,q,hq,col,ne⟩ := hb
    obtain ⟨py,sp⟩ := mem_powersetCard.mp hp
    obtain ⟨qy,sq⟩ := mem_powersetCard.mp hq
    have un : p∪q ⊆ Y := union_subset py qy
    have more : 3 < (p∪q).card := by
      by_contra! le
      have ep := eq_of_subset_of_card_le (subset_union_left (s₂ := q)) (show (p∪q).card ≤ p.card by omega)
      have eq := eq_of_subset_of_card_le (subset_union_right (s₁ := p)) (show (p∪q).card ≤ q.card by omega)
      exact ne (ep.trans eq.symm)
    refine ⟨p,q,mem_powersetCard.mpr ⟨py.trans (points hY),sp⟩,
      mem_powersetCard.mpr ⟨qy.trans (points hY),sq⟩,ne,col,?_⟩
    apply eq_of_subset_of_card_le un
    rcases mem_union.mp hY with hd|he
    · rw [(mem_powersetCard.mp (dX hd)).2]; omega
    · have sz := (mem_powersetCard.mp (eX he)).2
      by_contra! lt
      have su : (p∪q).card=4 := by omega
      apply (mem_filter.mp (mem_filter.mp he).1).2
      refine ⟨p∪q,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨un.trans (points hY),su⟩,?_⟩,un⟩
      intro injective
      exact ne (injective (mem_powersetCard.mpr ⟨subset_union_left,sp⟩)
        (mem_powersetCard.mpr ⟨subset_union_right,sq⟩) col)
  choose! p q pair using pick
  let I (Y : Finset α) := p Y ∩ q Y
  have iX (Y) (hy : Y∈F) : I Y ⊆ X :=
    inter_subset_left.trans (mem_powersetCard.mp (pair Y hy).1).1
  have ic (Y) (hy : Y∈F) : Y.card+(I Y).card=6 := by
    obtain ⟨hp,hq,_,_,un⟩ := pair Y hy
    simpa only [I,un,(mem_powersetCard.mp hp).2,(mem_powersetCard.mp hq).2] using card_union_add_card_inter (p Y) (q Y)
  let S (B : Finset α) := (X.powersetCard 3).filter (B⊆·)
  let L (B : Finset α) := F.filter fun Y => B⊆I Y
  have degree (a : α) (_ : a∈X) : 2*(L {a}).card ≤
      ∑ T ∈ S {a}, (((S {a}).filter fun U => c U=c T).erase T).card := by
    apply paired_energy (S {a}) c (L {a}) p q
    intro Y hy
    obtain ⟨yf,bi⟩ := mem_filter.mp hy
    obtain ⟨hp,hq,ne,col,un⟩ := pair Y yf
    exact ⟨mem_filter.mpr ⟨hp,bi.trans inter_subset_left⟩,mem_filter.mpr ⟨hq,bi.trans inter_subset_right⟩,ne,col,un⟩
  have countV : (∑ a ∈ X, (L {a}).card)=2*D.card+E.card := by
    change (∑ a ∈ X, (F.filter (fun Y => {a}⊆I Y)).card)=_
    rw [exchange X F (fun a Y => {a}⊆I Y)]
    have each (Y) (hy : Y∈F) : (X.filter fun a => {a}⊆I Y).card = (I Y).card := by
      congr 1; ext a
      simp only [mem_filter,singleton_subset_iff]
      exact ⟨And.right,fun ha => ⟨iX Y hy ha,ha⟩⟩
    rw [sum_congr rfl each]
    change (∑ Y ∈ D∪E, (I Y).card)=_
    rw [sum_union de]
    have dcount (Y) (hy : Y∈D) : (I Y).card=2 := by
      have := ic Y (fd hy); have := (mem_powersetCard.mp (dX hy)).2; omega
    have ecount (Y) (hy : Y∈E) : (I Y).card=1 := by
      have := ic Y (fe hy); have := (mem_powersetCard.mp (eX hy)).2; omega
    rw [sum_congr rfl dcount,sum_congr rfl ecount]
    simp [mul_comm]
  have many := sum_le_sum degree
  simp only [←mul_sum,countV] at many
  have per (B) (hB : B ∈ X.powersetCard 2) : (L B).card ≤
      min ((through X B).filter (pos B)).card ((through X B).filter (fun T => ¬pos B T)).card := by
    apply split_budget (through X B) (L B) c p q (pos B) _ (side B hB)
    intro Y hy
    obtain ⟨yf,bi⟩ := mem_filter.mp hy
    obtain ⟨hp,hq,ne,col,un⟩ := pair Y yf
    exact ⟨mem_filter.mpr ⟨hp,bi.trans inter_subset_left⟩,mem_filter.mpr ⟨hq,bi.trans inter_subset_right⟩,ne,col,un⟩
  have dBound : D.card ≤ sideBudget X pos := by
    have sub (Y) (h : Y∈D) : I Y ∈ X.powersetCard 2 := by
      refine mem_powersetCard.mpr ⟨iX Y (fd h),?_⟩
      have := ic Y (fd h); have := (mem_powersetCard.mp (dX h)).2; omega
    have inequality : D.card ≤ ∑ B ∈ X.powersetCard 2, (L B).card := by
      calc D.card = ∑ Y ∈ D, (1:ℕ) := by simp
           _ ≤ ∑ Y ∈ D, ((X.powersetCard 2).filter (·⊆I Y)).card := sum_le_sum (fun Y h =>
                  card_pos.mpr ⟨I Y,mem_filter.mpr ⟨sub Y h,Subset.rfl⟩⟩)
           _ ≤ _ := by
             rw [exchange D (X.powersetCard 2) (fun Y B => B ⊆ I Y)]
             exact sum_le_sum fun B _ => card_le_card (filter_subset_filter _ fd)
    exact inequality.trans (sum_le_sum per)
  have sh := fun t => shadow_budget X D t dX
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5) (fun Y => ∃ d∈D,d⊆Y)
  change _ + W.card = _ at parts
  rw [card_powersetCard] at parts
  have goodShadow (Y : Finset α) (hY : Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) :
      ¬ ∃ d ∈ D, d⊆Y := by
    rintro ⟨d,hd,hy⟩
    apply (mem_filter.mp hd).2
    apply hY.mono
    intro T hT
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hT
    exact mem_powersetCard.mpr ⟨sub.trans hy,sz⟩
  have same : W.filter (fun Y => ¬ bad Y) =
      (X.powersetCard 5).filter (fun Y => Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) := by
    ext Y
    simp only [W,bad,Finset.mem_filter,not_not]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,goodShadow Y h.2⟩,h.2⟩⟩
  have split := card_filter_add_card_filter_not (s := W) bad
  rw [same] at split
  change E.card+rainbowCount X c=W.card at split
  refine ⟨D.card,E.card,_,dBound,many,sh,?_⟩
  omega

/-- Necessary inequalities on the number of bad four-sets and the number
of uncovered five-sets for a counterexample of any finite order. -/
private theorem budgets (X : Finset α) (c : Finset α → ℝ)
    (pos : Finset α → Finset α → Prop)
    (side : ∀ B ∈ X.powersetCard 2, ∀ T ∈ through X B, ∀ U ∈ through X B,
      c T = c U → (pos B T ↔ pos B U) → T = U)
    (no : ∀ Y ⊆ X, Y.card=5 → ¬Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) :
    ∃ d e s : ℕ, d ≤ sideBudget X pos ∧
      2*(2*d+e) ≤ linkEnergy X c ∧
      (∀ t : ℕ, 5*s+8*t*d ≤ 5*((X.card-4)*d) + 2*(t+1).choose 2*(X.card.choose 3)) ∧ s+e=X.card.choose 5 := by
  classical
  have hg : rainbowCount X c=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro Y hY
    obtain ⟨hY,good⟩ := Finset.mem_filter.mp hY
    obtain ⟨ys,yc⟩ := Finset.mem_powersetCard.mp hY
    exact no Y ys yc good
  obtain ⟨d,e,s,hd,he,hs,hp⟩ := all_budgets X c pos side
  exact ⟨d,e,s,hd,he,hs,by omega⟩

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R3.Count
namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R3

/-- Distinct equal-radius centers through one chord are antipodal about the
midpoint of that chord. This includes the diameter case. -/
theorem centers_sum {a b u v : ℝ²} {r : ℝ} (hab : a ≠ b) (huv : u ≠ v)
    (hua : dist u a = r) (hva : dist v a = r) (hub : dist u b = r) (hvb : dist v b = r) :
    u + v = a + b := by
  let w := a+b-u
  have hwa : dist w a = r := by
    rw [← hub,dist_eq_norm,dist_eq_norm,← norm_neg (u-b)]
    congr 1
    dsimp [w]
    abel
  have hwb : dist w b = r := by
    rw [← hua,dist_eq_norm,dist_eq_norm,← norm_neg (u-a)]
    congr 1
    dsimp [w]
    abel
  rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab huv hua hva hwa hub hvb hwb with e | e
  · have he : a+b = u+u := sub_eq_iff_eq_add.mp e
    have hm : midpoint ℝ a b = u := by
      rw [midpoint_eq_smul_add,he,←two_smul ℝ u,smul_smul,invOf_mul_self,one_smul]
    have h1 := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq u a b
    have h2 := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq v a b
    rw [hm,dist_self,hua,hub] at h1
    rw [hm,hva,hvb] at h2
    have hvu : dist v u = 0 := by nlinarith [sq_nonneg (dist v u)]
    exact (huv (dist_eq_zero.mp hvu).symm).elim
  · exact (add_comm u v).trans (sub_eq_iff_eq_add.mp e).symm

/-- Lexicographic orientation along the perpendicular bisector. The chord
midpoint is assigned to the closed side. -/
private def chordSide (m z : ℝ²) : Prop :=
  m 0 < 2*z 0 ∨ m 0 = 2*z 0 ∧ m 1 ≤ 2*z 1

private theorem sides_opp {m u v : ℝ²} (hs : u+v=m)
    (he : chordSide m u ↔ chordSide m v) : u=v := by
  have e0 := congrArg (fun w : ℝ² => w 0) hs
  have e1 := congrArg (fun w : ℝ² => w 1) hs
  change u 0+v 0=m 0 at e0
  change u 1+v 1=m 1 at e1
  unfold chordSide at he
  have h0 : u 0=v 0 := by
    rcases lt_trichotomy (u 0) (v 0) with h|h|h
    · rcases he.mpr (Or.inl (by linarith)) with h'|⟨h',_⟩ <;> linarith
    · exact h
    · rcases he.mp (Or.inl (by linarith)) with h'|⟨h',_⟩ <;> linarith
  have h1 : u 1=v 1 := by
    rcases lt_trichotomy (u 1) (v 1) with h|h|h
    · rcases he.mpr (Or.inr ⟨by linarith,by linarith⟩) with h'|⟨_,h'⟩ <;> linarith
    · exact h
    · rcases he.mp (Or.inr ⟨by linarith,by linarith⟩) with h'|⟨_,h'⟩ <;> linarith
  ext i
  fin_cases i <;> assumption

/-- Twice the oriented triangle area in coordinates. -/
private def area (a b x : ℝ²) : ℝ :=
  (b 0-a 0)*(x 1-a 1) - (b 1-a 1)*(x 0-a 0)

/-- The power of x with respect to the circle whose diameter is ab. -/
private def chordPower (a b x : ℝ²) : ℝ :=
  (x 0-a 0)*(x 0-b 0) + (x 1-a 1)*(x 1-b 1)

theorem area_coordinates (a b x : ℝ²) : area a b x =
    (b 0-a 0)*(x 1-a 1) - (b 1-a 1)*(x 0-a 0) := rfl

theorem power_coordinates (a b x : ℝ²) : chordPower a b x =
    (x 0-a 0)*(x 0-b 0) + (x 1-a 1)*(x 1-b 1) := rfl

private theorem square_dist (x y : ℝ²) :
    dist x y ^ 2 = (x 0-y 0)^2 + (x 1-y 1)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rfl

/-- Signed bisector offset of a circumcenter, without division or square roots. -/
theorem center_offset {a b x z : ℝ²} {r : ℝ} (ha : dist a z=r)
    (hb : dist b z=r) (hx : dist x z=r) :
    (2*z 0-a 0-b 0)*area a b x = -(b 1-a 1)*chordPower a b x ∧
    (2*z 1-a 1-b 1)*area a b x = (b 0-a 0)*chordPower a b x := by
  have h1 := congrArg (fun q : ℝ => q^2) (ha.trans hb.symm)
  have h2 := congrArg (fun q : ℝ => q^2) (ha.trans hx.symm)
  change dist a z ^ 2 = dist b z ^ 2 at h1
  change dist a z ^ 2 = dist x z ^ 2 at h2
  rw [square_dist,square_dist] at h1 h2
  have base : (b 0-a 0)*(2*z 0-a 0-b 0)+(b 1-a 1)*(2*z 1-a 1-b 1)=0 := by
    nlinarith only [h1]
  have point : (x 0-a 0)*(2*z 0-a 0-b 0)+(x 1-a 1)*(2*z 1-a 1-b 1)=chordPower a b x := by
    unfold chordPower
    nlinarith only [h2]
  unfold area
  constructor
  · linear_combination (x 1-a 1)*base - (b 1-a 1)*point
  · linear_combination (b 0-a 0)*point - (x 0-a 0)*base

/-- The bisector side used by the counting test is determined entirely
by polynomial signs in the three input points. -/
theorem side_from_vertices {a b x z : ℝ²} {r : ℝ} (harea : area a b x ≠ 0)
    (ha : dist a z=r) (hb : dist b z=r) (hx : dist x z=r) :
    chordSide (a+b) z ↔
      0 < -(b 1-a 1)*chordPower a b x * area a b x ∨
        -(b 1-a 1)*chordPower a b x * area a b x = 0 ∧
        0 ≤ (b 0-a 0)*chordPower a b x * area a b x := by
  obtain ⟨h0,h1⟩ := center_offset ha hb hx
  have hp : 0 < area a b x ^ 2 := sq_pos_of_ne_zero harea
  rw [← h0, ← h1,mul_assoc,mul_assoc,←sq]
  simp only [mul_pos_iff_of_pos_right hp,mul_nonneg_iff_of_pos_right hp,mul_eq_zero,
    hp.ne',or_false,chordSide,PiLp.add_apply]
  constructor <;> rintro (h|⟨h,k⟩)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith,by linarith⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith,by linarith⟩

/-- For two noncollinear triangles on a common chord with different
centers, equal radii are exactly the vanishing of this signed polynomial. -/
theorem equal_radius_chord_iff {a b x y u v : ℝ²} {r s : ℝ} (hab : a ≠ b)
    (huv : u ≠ v) (hX : area a b x ≠ 0) (hY : area a b y ≠ 0)
    (ha : dist a u=r) (hb : dist b u=r) (hx : dist x u=r)
    (ha' : dist a v=s) (hb' : dist b v=s) (hy : dist y v=s) :
    r=s ↔ chordPower a b x*area a b y + chordPower a b y*area a b x=0 := by
  obtain ⟨x0,x1⟩ := center_offset ha hb hx
  obtain ⟨y0,y1⟩ := center_offset ha' hb' hy
  let P := chordPower a b x*area a b y + chordPower a b y*area a b x
  let D := area a b x*area a b y
  have d0 : (2*(u 0+v 0-a 0-b 0))*D=-(b 1-a 1)*P := by
    dsimp [D,P]
    linear_combination (area a b y)*x0 + (area a b x)*y0
  have d1 : (2*(u 1+v 1-a 1-b 1))*D=(b 0-a 0)*P := by
    dsimp [D,P]
    linear_combination (area a b y)*x1 + (area a b x)*y1
  change r=s ↔ P=0
  constructor
  · rintro rfl
    have eq := centers_sum hab huv ((dist_comm ..).trans ha) ((dist_comm ..).trans ha')
      ((dist_comm ..).trans hb) ((dist_comm ..).trans hb')
    have e0 := congrArg (fun w : ℝ² => w 0) eq
    have e1 := congrArg (fun w : ℝ² => w 1) eq
    change u 0+v 0=a 0+b 0 at e0
    change u 1+v 1=a 1+b 1 at e1
    have u0 : u 0+v 0-a 0-b 0=0 := by linarith
    have u1 : u 1+v 1-a 1-b 1=0 := by linarith
    rw [u0,mul_zero,zero_mul] at d0
    rw [u1,mul_zero,zero_mul] at d1
    by_contra hp
    have b0 := (mul_eq_zero.mp d1.symm).resolve_right hp
    have b1 := (mul_eq_zero.mp d0.symm).resolve_right hp
    apply hab
    ext i
    fin_cases i <;> dsimp <;> linarith
  · intro hp
    have hn : D ≠ 0 := mul_ne_zero hX hY
    rw [hp,mul_zero] at d0 d1
    have e0 := (mul_eq_zero.mp d0).resolve_right hn
    have e1 := (mul_eq_zero.mp d1).resolve_right hn
    have eq : a-u = -(b-v) := by
      ext i
      fin_cases i
      · change a 0-u 0 = -(b 0-v 0)
        linarith only [e0]
      · change a 1-u 1 = -(b 1-v 1)
        linarith only [e1]
    rw [←ha,←hb',dist_eq_norm,dist_eq_norm,eq,norm_neg]

/-- Noncollinearity makes the signed area denominator nonzero. -/
theorem area_ne_zero {a b x : ℝ²} (hab : a ≠ b) (hn : ¬Collinear ℝ ({a,b,x}:Set ℝ²)) :
    area a b x ≠ 0 := by
  intro hz
  apply hn
  have hax : a ∈ ({a,b,x}:Set ℝ²) := by simp
  apply (collinear_iff_of_mem (k := ℝ) hax).mpr
  refine ⟨b-a,?_⟩
  intro p hp
  rcases (show p=a ∨ p=b ∨ p=x by simpa using hp) with hpa|hpb|hpx
  · subst p; exact ⟨0,by simp⟩
  · subst p; exact ⟨1,by simp⟩
  · subst p
    unfold area at hz
    by_cases h : b 0-a 0 = 0
    · have h' : b 1-a 1 ≠ 0 := by
        intro h1
        apply hab
        ext i
        fin_cases i <;> dsimp <;> linarith
      refine ⟨(x 1-a 1)/(b 1-a 1),?_⟩
      ext i
      fin_cases i
      · change x 0 = (x 1-a 1)/(b 1-a 1)*(b 0-a 0) + a 0
        field_simp [h']
        nlinarith only [hz,h]
      · change x 1 = (x 1-a 1)/(b 1-a 1)*(b 1-a 1) + a 1
        field_simp [h']
        nlinarith only [hz,h]
    · refine ⟨(x 0-a 0)/(b 0-a 0),?_⟩
      ext i
      fin_cases i
      · change x 0 = (x 0-a 0)/(b 0-a 0)*(b 0-a 0) + a 0
        field_simp [h]
        nlinarith only [hz]
      · change x 1 = (x 0-a 0)/(b 0-a 0)*(b 1-a 1) + a 1
        field_simp [h]
        nlinarith only [hz]

/-- Clearing denominators gives the usual circumradius formula, including
an exact polynomial equality for comparing unrelated pairs of triangles. -/
theorem radius_polynomial {a b x z : ℝ²} {r : ℝ} (ha : dist a z=r)
    (hb : dist b z=r) (hx : dist x z=r) :
    4*r^2*area a b x^2 = dist a b^2 * dist b x^2 * dist x a^2 := by
  obtain ⟨h0,h1⟩ := center_offset ha hb hx
  have h : 4*r^2 = ((b 0-a 0)^2+(b 1-a 1)^2) +
      (2*z 0-a 0-b 0)^2 + (2*z 1-a 1-b 1)^2 := by
    calc 4*r^2 = 2*(dist a z^2+dist b z^2) := by rw [ha,hb]; ring
         _ = _ := by rw [square_dist,square_dist]; ring
  calc 4*r^2*area a b x^2 = ((b 0-a 0)^2+(b 1-a 1)^2)*area a b x^2 +
        ((2*z 0-a 0-b 0)*area a b x)^2 + ((2*z 1-a 1-b 1)*area a b x)^2 := by rw [h]; ring
       _ = _ := by rw [h0,h1,square_dist,square_dist,square_dist]; unfold area chordPower; ring

theorem radii_equal_iff_cross_multiply {a b x a' b' x' z w : ℝ²} {r s : ℝ}
    (hx0 : area a b x ≠ 0) (hy0 : area a' b' x' ≠ 0)
    (ha : dist a z=r) (hb : dist b z=r) (hx : dist x z=r)
    (ha' : dist a' w=s) (hb' : dist b' w=s) (hx' : dist x' w=s) :
    r=s ↔ (dist a b^2 * dist b x^2 * dist x a^2)*area a' b' x'^2 =
      (dist a' b'^2 * dist b' x'^2 * dist x' a'^2)*area a b x^2 := by
  rw [←radius_polynomial ha hb hx,←radius_polynomial ha' hb' hx']
  constructor
  · rintro rfl; ring
  · intro h
    have ne : (4*area a b x^2 * area a' b' x'^2) ≠ 0 := by positivity
    have hc : r^2*(4*area a b x^2 * area a' b' x'^2) =
        s^2*(4*area a b x^2 * area a' b' x'^2) := by linear_combination h
    have hs := mul_right_cancel₀ ne hc
    exact (sq_eq_sq₀ (ha ▸ dist_nonneg) (ha' ▸ dist_nonneg)).mp hs


private theorem side_separation (X : Finset ℝ²) (hX : InGeneralPosition (X : Set ℝ²))
    (c : Finset ℝ² → ℝ) (z : Finset ℝ² → ℝ²)
    (ctr : ∀ T ⊆ X, T.card=3 → ∀ a ∈ T, dist a (z T) = c T) :
    ∀ B ∈ X.powersetCard 2, ∀ T ∈ Count.through X B, ∀ U ∈ Count.through X B,
      c T=c U → (chordSide (∑ a ∈ B, a) (z T) ↔ chordSide (∑ a ∈ B, a) (z U)) → T=U := by
  classical
  intro B hB T ht U hu he hs
  obtain ⟨ht',bt⟩ := mem_filter.mp ht
  obtain ⟨hu',bu⟩ := mem_filter.mp hu
  obtain ⟨tx,st⟩ := mem_powersetCard.mp ht'
  obtain ⟨ux,su⟩ := mem_powersetCard.mp hu'
  have zEq : z T = z U := by
    by_contra hz
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp hB).2
    have t (w) (hw : w ∈ ({a,b}:Finset ℝ²)) : dist (z T) w = c T :=
      (dist_comm ..).trans (ctr T tx st w (bt hw))
    have u (w) (hw : w ∈ ({a,b}:Finset ℝ²)) : dist (z U) w = c T :=
      (dist_comm ..).trans ((ctr U ux su w (bu hw)).trans he.symm)
    have hsum := centers_sum hab hz (t a (by simp)) (u a (by simp)) (t b (by simp)) (u b (by simp))
    apply hz
    apply sides_opp hsum
    simpa [hab] using hs
  have subset : U ⊆ T := by
    intro a ha
    by_contra hn
    apply hX.2 ((insert a T : Finset ℝ²) : Set ℝ²)
    · exact Finset.coe_subset.mpr (insert_subset (ux ha) tx)
    · rw [Set.ncard_coe_finset,card_insert_of_notMem hn,st]
    · refine ⟨z T,c T,?_⟩
      intro w hw
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | h
      · rw [zEq,he]
        exact ctr U ux su _ ha
      · exact ctr T tx st w h
  exact (Finset.eq_of_subset_of_card_le subset (by omega)).symm

private theorem vertex_class_bound {α : Type*} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (a : α) (ha : a ∈ X) (r : ℝ)
    (cap : ∀ B ⊆ X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    (((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r).card ≤ X.card-1 := by
  classical
  let E := ((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r
  have lo (B) (hB : B ∈ E) : 2 ≤ ((X.erase a).filter (· ∈ B)).card := by
    obtain ⟨hB',_⟩ := mem_filter.mp hB
    obtain ⟨bs,sb⟩ := mem_powersetCard.mp hB'
    have h : (X.erase a).filter (· ∈ B) = B := by ext x; simp only [mem_filter]; exact ⟨And.right,fun hx => ⟨bs hx,hx⟩⟩
    rw [h,sb]
  have hi (x) (hx : x ∈ X.erase a) : (E.filter (x ∈ ·)).card ≤ 2 := by
    have hxa := (mem_erase.mp hx).1
    have hxX := (mem_erase.mp hx).2
    have hab : ({a,x}:Finset α) ⊆ X := insert_subset ha (singleton_subset_iff.mpr hxX)
    have htwo : ({a,x}:Finset α).card = 2 := by simp [hxa.symm]
    apply le_trans _ (Count.edge_fiber X {a,x} c r htwo (cap _ hab htwo r))
    apply card_le_card_of_injOn (fun B => insert a B)
    · intro B hB
      obtain ⟨he,hxB⟩ := mem_filter.mp hB
      obtain ⟨hb,hcol⟩ := mem_filter.mp he
      obtain ⟨bs,sb⟩ := mem_powersetCard.mp hb
      have hab' : a ∉ B := fun h => (notMem_erase a X) (bs h)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset ha (bs.trans (erase_subset ..)),?_⟩,?_⟩,hcol⟩
      · rw [card_insert_of_notMem hab',sb]
      · exact insert_subset (mem_insert_self ..) (singleton_subset_iff.mpr (mem_insert_of_mem hxB))
    · intro B hb C hc he
      have del {D} (hd : D ∈ E.filter (x ∈ ·)) : (insert a D).erase a = D := by
        have bs := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
        exact erase_insert (fun h => (notMem_erase a X) (bs h))
      exact (del hb).symm.trans ((congrArg (fun D : Finset α => D.erase a) he).trans (del hc))
  have h : E.card • (2:ℕ) ≤ (X.erase a).card • (2:ℕ) :=
    card_nsmul_le_card_nsmul (r := fun B x => x ∈ B) (s := E) (t := X.erase a) lo hi
  rw [card_erase_of_mem ha] at h
  change E.card ≤ _
  simp only [smul_eq_mul] at h
  omega

private theorem numerical_budgets {α : Type*} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (pos : Finset α → Finset α → Prop)
    (cap : ∀ B ⊆ X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    Count.sideBudget X pos ≤ X.card.choose 2 * ((X.card-2)/2) ∧
    Count.linkEnergy X c ≤ X.card * ((X.card-1).choose 2 * (X.card-2)) := by
  classical
  constructor
  · have h (B) (hB : B ∈ X.powersetCard 2) :
        min ((Count.through X B).filter (pos B)).card ((Count.through X B).filter (fun T => ¬pos B T)).card
          ≤ (X.card-2)/2 := by
      obtain ⟨hb,sb⟩ := mem_powersetCard.mp hB
      have hsum := card_filter_add_card_filter_not (s := Count.through X B) (pos B)
      have sz : (Count.through X B).card = X.card-2 := by
        rw [Count.through,card_filter_powersetCard_subset _ _ _ hb (by omega),sb]
        simp
      rw [sz] at hsum
      omega
    have hb := sum_le_sum h
    simpa only [Count.sideBudget,sum_const,smul_eq_mul,card_powersetCard] using hb
  · have h (a) (ha : a ∈ X) : ∑ T ∈ Count.through X {a},
        (((Count.through X {a}).filter fun U => c U=c T).erase T).card ≤ (X.card-1).choose 2 * (X.card-2) := by
      have hh (T) (hT : T ∈ Count.through X {a}) :
          (((Count.through X {a}).filter fun U => c U=c T).erase T).card ≤ X.card-2 := by
        have hv := Count.vertex_fiber X c a (c T) (X.card-1) (vertex_class_bound X c a ha (c T) cap)
        have hmem : T ∈ ((Count.through X {a}).filter fun U => c U=c T) := mem_filter.mpr ⟨hT,rfl⟩
        rw [card_erase_of_mem hmem]
        change ((Count.through X {a}).filter fun U => c U=c T).card ≤ _ at hv
        omega
      have hsum := sum_le_sum hh
      have hs : (Count.through X {a}).card = (X.card-1).choose 2 := by
        rw [Count.through,card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp),card_singleton]
      simpa only [sum_const,smul_eq_mul,hs] using hsum
    have hb := sum_le_sum h
    simpa only [Count.linkEnergy,sum_const,smul_eq_mul] using hb

private theorem centers_exist (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (hc : ∀ T ⊆ X,T.card=3 → ∀ r,c T=r ↔ OnCircleOfRadius T r) :
    ∃ z : Finset ℝ² → ℝ², ∀ T ⊆ X,T.card=3 → ∀ p ∈ T, dist p (z T)=c T := by
  classical
  let z (T : Finset ℝ²) := if h : OnCircleOfRadius T (c T) then h.choose else 0
  refine ⟨z,?_⟩
  intro T tx st
  have h := (hc T tx st (c T)).mp rfl
  simpa only [z,dif_pos h] using h.choose_spec

private theorem transfer_rainbow (X Y : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (hx : Y ⊆ X) (hc : ∀ T ⊆ X,T.card=3 → ∀ r,c T=r ↔ OnCircleOfRadius T r)
    (hinj : Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²))) : HasDistinctCircumradii Y := by
  intro T ty U uy st su ne r hT hU
  exact ne (hinj (mem_powersetCard.mpr ⟨ty,st⟩) (mem_powersetCard.mpr ⟨uy,su⟩)
    (((hc T (ty.trans hx) st r).mpr hT).trans ((hc U (uy.trans hx) su r).mpr hU).symm))

private theorem count_transfer (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (hc : ∀ T ⊆ X,T.card=3 → ∀ r,c T=r ↔ OnCircleOfRadius T r) :
    Count.rainbowCount X c ≤ ((X.powersetCard 5).filter HasDistinctCircumradii).card := by
  classical
  apply card_le_card
  intro Y hY
  obtain ⟨hY,hi⟩ := mem_filter.mp hY
  exact mem_filter.mpr ⟨hY,transfer_rainbow X Y c (mem_powersetCard.mp hY).1 hc hi⟩

/-- Every 61-point set in general position has at least 53,802 different
five-subsets with ten distinct circumradii. -/
theorem many_rainbow_at_sixty_one (X : Finset ℝ²) (hx : X.card=61)
    (hgp : InGeneralPosition (X : Set ℝ²)) :
    53802 ≤ ((X.powersetCard 5).filter HasDistinctCircumradii).card := by
  obtain ⟨c,track,cap⟩ := radius_coloring X hgp
  obtain ⟨z,hz⟩ := centers_exist X c track
  let pos (B T : Finset ℝ²) := chordSide (∑ a ∈ B, a) (z T)
  obtain ⟨d,e,s,hd,he,hshadow,hp⟩ := Count.all_budgets X c pos (side_separation X hgp c z hz)
  obtain ⟨hB,hE⟩ := numerical_budgets X c pos cap
  have hs := hshadow 5
  rw [hx] at hB hE hs hp
  change Count.sideBudget X pos ≤ 53070 at hB
  change Count.linkEnergy X c ≤ 6370230 at hE
  change 5*s+40*d ≤ 5*(57*d)+30*35990 at hs
  change s+e+Count.rainbowCount X c=5949147 at hp
  have h := count_transfer X c track
  omega

theorem n_five_le_sixty_one : Erdos827.n 5 ≤ 61 := by
  apply Erdos827.n_le
  intro X hx hgp
  have h := many_rainbow_at_sixty_one X hx hgp
  obtain ⟨Y,hy⟩ := Finset.card_pos.mp (by omega : 0 < ((X.powersetCard 5).filter HasDistinctCircumradii).card)
  obtain ⟨hy,good⟩ := mem_filter.mp hy
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  exact ⟨Y,sub,sz,good⟩

/-- A triangle is counted on the positive side of a chord only when its
radius really recurs on that chord. Unmatched triangles contribute no chord pair. -/
private def activeSide (X : Finset ℝ²) (c : Finset ℝ² → ℝ) (z : Finset ℝ² → ℝ²)
    (B T : Finset ℝ²) : Prop :=
  chordSide (∑ a ∈ B, a) (z T) ∧ ∃ U ∈ Count.through X B, U ≠ T ∧ c U=c T

private theorem active_separation (X : Finset ℝ²) (hX : InGeneralPosition (X : Set ℝ²))
    (c : Finset ℝ² → ℝ) (z : Finset ℝ² → ℝ²)
    (ctr : ∀ T ⊆ X, T.card=3 → ∀ a ∈ T, dist a (z T) = c T) :
    ∀ B ∈ X.powersetCard 2, ∀ T ∈ Count.through X B, ∀ U ∈ Count.through X B,
      c T=c U → (activeSide X c z B T ↔ activeSide X c z B U) → T=U := by
  intro B hB T hT U hU he hs
  by_contra hn
  have p : ∃ V ∈ Count.through X B, V≠T ∧ c V=c T := ⟨U,hU,Ne.symm hn,he.symm⟩
  have q : ∃ V ∈ Count.through X B, V≠U ∧ c V=c U := ⟨T,hT,hn,he⟩
  apply hn
  apply side_separation X hX c z ctr B hB T hT U hU he
  simpa only [activeSide,p,q,and_true] using hs

/-- The combined budget weighs signed chord splits and the actual number
of equal-radius pairs through each marked vertex. -/
private noncomputable def score (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (z : Finset ℝ² → ℝ²) : ℕ :=
  46 * Count.sideBudget X (activeSide X c z) + Count.linkEnergy X c

/-- The same signed-chord estimate certifies the number of rainbow
five-sets even when the configuration has repeated radii. -/
theorem rainbow_count_at_thirty_seven (X : Finset ℝ²) (hx : X.card=37)
    (hgp : InGeneralPosition (X : Set ℝ²))
    (c : Finset ℝ² → ℝ) (z : Finset ℝ² → ℝ²)
    (hc : ∀ T ⊆ X, T.card=3 → ∀ r, c T=r ↔ OnCircleOfRadius T r)
    (hz : ∀ T ⊆ X, T.card=3 → ∀ p ∈ T, dist p (z T)=c T) :
    778554 ≤ score X c z + 2*((X.powersetCard 5).filter HasDistinctCircumradii).card := by
  let pos := activeSide X c z
  obtain ⟨d,e,s,hd,he,hsh,hp⟩ := Count.all_budgets X c pos (active_separation X hgp c z hz)
  have hs := hsh 5
  rw [hx] at hs hp
  change 5*s+40*d ≤ 5*(33*d)+30*7770 at hs
  change s+e+Count.rainbowCount X c = 435897 at hp
  have h := count_transfer X c hc
  change 778554 ≤ 46*Count.sideBudget X pos+Count.linkEnergy X c+2*_
  omega

/-- All nineteen positive tangent slopes and slope zero in the
four-set shadow estimate give necessary tests, using the same side counts. -/
private def hard (X : Finset ℝ²) (c : Finset ℝ² → ℝ) (z : Finset ℝ² → ℝ²) : Prop :=
  let b := Count.sideBudget X (activeSide X c z)
  ∀ t : ℕ, t ≤ 19 → 4358970 + 16*t*b ≤ 310*b + 5*Count.linkEnergy X c + 31080*(t+1).choose 2

/-- The residual geometric case passes every joint signed-chord and
vertex-link test for a 37-point configuration. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card=37 → InGeneralPosition (X : Set ℝ²) →
    ∀ (c : Finset ℝ² → ℝ) (z : Finset ℝ² → ℝ²),
      (∀ T ⊆ X, T.card=3 → ∀ p ∈ T, dist p (z T)=c T) →
      hard X c z → ∃ Y ⊆ X, Y.card=5 ∧ HasDistinctCircumradii Y

/-- Failing even one of the tests forces a five-set with ten distinct
circumradii. This direction is proved unconditionally in the file. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card=37 → InGeneralPosition (X : Set ℝ²) →
    ∀ (c : Finset ℝ² → ℝ) (z : Finset ℝ² → ℝ²),
      (∀ T ⊆ X, T.card=3 → ∀ r, c T=r ↔ OnCircleOfRadius T r) →
      (∀ T ⊆ X, T.card=3 → ∀ p ∈ T, dist p (z T)=c T) →
      ¬hard X c z → ∃ Y ⊆ X, Y.card=5 ∧ HasDistinctCircumradii Y

theorem failed_budget_test : H2 := by
  intro X hx hgp c z hc hz hfail
  classical
  let pos := activeSide X c z
  by_contra! hnone
  have hn (Y) (hy : Y ⊆ X) (h5 : Y.card=5) : ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²)) :=
    fun hi => hnone Y hy h5 (transfer_rainbow X Y c hy hc hi)
  obtain ⟨d,e,s,hd,he,hshadow,hp⟩ := Count.budgets X c pos (active_separation X hgp c z hz) hn
  apply hfail
  intro t ht
  have hs := hshadow t
  rw [hx] at hs hp
  change 5*s+8*t*d ≤ 5*(33*d)+2*(t+1).choose 2*7770 at hs
  change s+e=435897 at hp
  change 4358970+16*t*Count.sideBudget X pos ≤ 310*Count.sideBudget X pos +
    5*Count.linkEnergy X c + 31080*(t+1).choose 2
  have hsub : 310 = 16*t + (310-16*t) := by omega
  have hmul := Nat.mul_le_mul_left (310-16*t) hd
  have hb := congrArg (fun q : ℕ => q * Count.sideBudget X pos) hsub
  have hdd := congrArg (fun q : ℕ => q*d) hsub
  nlinarith only [hs,he,hp,hmul,hb,hdd]

/-- A single concrete test, obtained at slope five. -/
theorem low_score (X : Finset ℝ²) (hx : X.card=37) (hgp : InGeneralPosition (X : Set ℝ²))
    (c : Finset ℝ² → ℝ) (z : Finset ℝ² → ℝ²)
    (hc : ∀ T ⊆ X, T.card=3 → ∀ r, c T=r ↔ OnCircleOfRadius T r)
    (hz : ∀ T ⊆ X, T.card=3 → ∀ p ∈ T, dist p (z T)=c T)
    (h : score X c z < 778554) : ∃ Y ⊆ X, Y.card=5 ∧ HasDistinctCircumradii Y := by
  apply failed_budget_test X hx hgp c z hc hz
  intro hh
  have ht := hh 5 (by decide)
  unfold score at h
  change 4358970 + 80 * _ ≤ 310 * _ + 5 * _ + 466200 at ht
  omega

theorem main : H1 → H2 → type_of% @Erdos827.erdos_827.variants.n_five_le := by
  intro high low
  apply Erdos827.n_le
  intro X hx hgp
  obtain ⟨c,hc,_⟩ := radius_coloring X hgp
  obtain ⟨z,hz⟩ := centers_exist X c hc
  by_cases h : hard X c z
  · exact high X hx hgp c z hz h
  · exact low X hx hgp c z hc hz h

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R3
