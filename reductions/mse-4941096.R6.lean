import OMAStatements.S_mse_4941096
import Mathlib.Combinatorics.Additive.ETransform
import Mathlib.Data.Finset.Max
import Mathlib.Tactic


/-!
# Equal second degrees and integer characters of Cayley models

Source: Math.StackExchange 4941096. Credit: @sunidhiashtekar.
The height decomposition extends the fixed-offset counting argument from R3.
The zero-height fibre uses Kemperman's unique-expression theorem, proved here
by two finite-set transforms. See also Seymour-tight orientations,
arXiv:2603.29626, for the finite abelian classification.
-/

open Finset MulOpposite
open scoped Pointwise

namespace LineProducts

variable {G : Type*} [Group G] [DecidableEq G]

/-- The identity occurs uniquely in the product of a pair of sets containing it. -/
private def Clean (A B : Finset G) : Prop :=
  1 ∈ A ∧ 1 ∈ B ∧ ∀ a ∈ A, ∀ b ∈ B, a*b = 1 → a = 1

private theorem swapLeftCard (A : Finset G) (x : G) :
    (A ∩ op x⁻¹ • A).card = (A ∩ op x • A).card := by
  rw [← card_smul_finset (op x) (A ∩ op x⁻¹ • A), smul_finset_inter]
  have h : op x • (op x⁻¹ • A) = A := by simp [smul_smul]
  rw [h, inter_comm]

private theorem swapRightCard (B : Finset G) (x : G) :
    (B ∪ x • B).card = (B ∪ x⁻¹ • B).card := by
  rw [← card_smul_finset x⁻¹ (B ∪ x • B), smul_finset_union, inv_smul_smul, union_comm]

private theorem cleanRight {A B : Finset G} (h : Clean A B) {x : G}
    (hx : x ∈ A) (hy : x ∈ B) (hne : x ≠ 1) :
    Clean (A ∪ op x • A) (B ∩ x⁻¹ • B) := by
  refine ⟨mem_union_left _ h.1, mem_inter.mpr ⟨h.2.1, ?_⟩, ?_⟩
  · exact mem_smul_finset.mpr ⟨x,hy,inv_mul_cancel x⟩
  · intro a ha b hb hab
    obtain ⟨hb,hb'⟩ := mem_inter.mp hb
    rcases mem_union.mp ha with ha | ha
    · exact h.2.2 a ha b hb hab
    · obtain ⟨u,hu,rfl⟩ := mem_smul_finset.mp ha
      obtain ⟨v,hv,rfl⟩ := mem_smul_finset.mp hb'
      change (u*x)*(x⁻¹*v) = 1 at hab
      have huv : u*v = 1 := by simpa [mul_assoc] using hab
      have hu1 := h.2.2 u hu v hv huv
      subst u
      simp at huv
      subst v
      exact False.elim (hne (h.2.2 x hx _ hb (by simp)))

private theorem cleanLeft {A B : Finset G} (h : Clean A B) {x : G}
    (hx : x ∈ A) (hy : x ∈ B) (hne : x ≠ 1) :
    Clean (A ∩ op x⁻¹ • A) (B ∪ x • B) := by
  refine ⟨mem_inter.mpr ⟨h.1, mem_smul_finset.mpr ⟨x,hx,mul_inv_cancel x⟩⟩,
    mem_union_left _ h.2.1, ?_⟩
  intro a ha b hb hab
  obtain ⟨ha,ha'⟩ := mem_inter.mp ha
  rcases mem_union.mp hb with hb | hb
  · exact h.2.2 a ha b hb hab
  · obtain ⟨u,hu,rfl⟩ := mem_smul_finset.mp ha'
    obtain ⟨v,hv,rfl⟩ := mem_smul_finset.mp hb
    change (u*x⁻¹)*(x*v) = 1 at hab
    have huv : u*v = 1 := by simpa [mul_assoc] using hab
    have hu1 := h.2.2 u hu v hv huv
    subst u
    have ht := h.2.2 _ ha x hy (by change (1*x⁻¹)*x = 1; simp)
    change 1*x⁻¹ = 1 at ht
    simp at ht
    exact False.elim (hne ht)

private theorem kempermanAux (n : ℕ) (A B : Finset G) (h : Clean A B)
    (bound : (A * B).card ≤ n) : A.card + B.card ≤ n+1 := by
  have cap {U V : Finset G} (g : Clean U V) (bd : (U*V).card ≤ n) :
      U.card ≤ n ∧ V.card ≤ n := by
    constructor
    · apply le_trans (card_le_card (t := U*V) _) bd
      intro u hu
      exact mem_mul.mpr ⟨u,hu,1,g.2.1,mul_one u⟩
    · apply le_trans (card_le_card (t := U*V) _) bd
      intro v hv
      exact mem_mul.mpr ⟨1,g.1,v,hv,one_mul v⟩
  by_cases he : ∃ x ∈ A, x ∈ B ∧ x ≠ 1
  · obtain ⟨x,hx,hy,hne⟩ := he
    let L := mulETransformLeft x⁻¹ (A,B)
    let R := mulETransformRight x (A,B)
    have lc : Clean L.1 L.2 := by simpa [L,mulETransformLeft] using cleanLeft h hx hy hne
    have rc : Clean R.1 R.2 := cleanRight h hx hy hne
    have lb := (card_le_card (mulETransformLeft.fst_mul_snd_subset x⁻¹ (A,B))).trans bound
    have rb := (card_le_card (mulETransformRight.fst_mul_snd_subset x (A,B))).trans bound
    have sizes : L.1.card + L.2.card + (R.1.card+R.2.card) =
        A.card+B.card+(A.card+B.card) := by
      simpa only [L,R,mulETransformLeft,mulETransformRight,inv_inv,swapLeftCard A x,
        swapRightCard B x] using (show _ from MulETransform.card x (A,B))
    have small : L.1.card < A.card := by
      apply card_lt_card
      change A ∩ op x⁻¹ • A ⊂ A
      apply ssubset_iff_subset_ne.mpr
      refine ⟨inter_subset_left, fun eq => ?_⟩
      have hxinv : x⁻¹ ∉ A := by
        intro hi
        exact hne (by simpa using h.2.2 x⁻¹ hi x hy (inv_mul_cancel x))
      have eqc := swapLeftCard A x
      have : (A ∩ op x • A) = A := eq_of_subset_of_card_le inter_subset_left ((congrArg Finset.card eq).symm.trans eqc).le
      have hmem : (1:G) ∈ op x • A := (mem_inter.mp (show (1:G) ∈ A ∩ op x • A by rw [this]; exact h.1)).2
      obtain ⟨z,hz,hz1⟩ := mem_smul_finset.mp hmem
      change z*x=1 at hz1
      exact hxinv ((eq_inv_of_mul_eq_one_left hz1) ▸ hz)
    have grow : A.card < R.1.card := by
      have hh := mulETransformLeft.card x (A,B)
      change (A ∩ op x • A).card + R.1.card = 2 * A.card at hh
      change (A ∩ op x⁻¹ • A).card < A.card at small
      rw [swapLeftCard] at small
      omega
    have cr := cap rc rb
    have cl := cap lc lb
    have cab := cap h bound
    by_cases hr : A.card+B.card ≤ R.1.card+R.2.card
    · exact hr.trans (kempermanAux n R.1 R.2 rc rb)
    · have hl : A.card+B.card < L.1.card+L.2.card := by omega
      exact hl.le.trans (kempermanAux n L.1 L.2 lc lb)
  · have hi : A ∩ B ⊆ {1} := by
      intro t ht
      simpa using (not_not.mp fun hn => he ⟨t,(mem_inter.mp ht).1,(mem_inter.mp ht).2,hn⟩)
    have hs : A ∪ B ⊆ A*B := by
      intro t ht
      rcases mem_union.mp ht with ha|hb
      · exact mem_mul.mpr ⟨t,ha,1,h.2.1,mul_one _⟩
      · exact mem_mul.mpr ⟨1,h.1,t,hb,one_mul _⟩
    have hi' := card_le_card hi
    have hs' := (card_le_card hs).trans bound
    have := card_union_add_card_inter A B
    simp only [card_singleton] at hi'
    omega
termination_by (2*n - (A.card+B.card), n-A.card)
decreasing_by
  · change Prod.Lex _ _ (2*n-(R.1.card+R.2.card), n-R.1.card) _
    by_cases hh : A.card+B.card = R.1.card+R.2.card
    · rw [← hh]
      apply Prod.Lex.right
      omega
    · apply Prod.Lex.left
      omega
  · change Prod.Lex _ _ (2*n-(L.1.card+L.2.card), n-L.1.card) _
    apply Prod.Lex.left
    omega

/-- Kemperman's unique-expression lower bound, normalized at the identity. -/
theorem unique_product_bound (A B : Finset G) (ha : 1 ∈ A) (hb : 1 ∈ B)
    (h : ∀ a ∈ A, ∀ b ∈ B, a*b = 1 → a = 1) :
    A.card+B.card ≤ (A*B).card+1 :=
  kempermanAux _ A B ⟨ha,hb,h⟩ le_rfl

end LineProducts

namespace LineProducts
open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]

/-- Both signs of an integer character force strict product growth even for
nonabelian groups. The identity must have a unique representation. -/
theorem signed_height_bound (S : Finset G) (h : G → ℤ)
    (mul_h : ∀ u v, h (u*v) = h u+h v) (one : 1 ∈ S)
    (unique : ∀ u ∈ S, ∀ v ∈ S, u*v = 1 → u = 1)
    (pos : ∃ u ∈ S, 0 < h u) (neg : ∃ v ∈ S, h v < 0) :
    2*S.card ≤ (S*S).card := by
  classical
  have unit : h 1 = 0 := by have := mul_h 1 1; simp at this; omega
  let C := S.filter fun u => h u = 0
  let T := S.filter fun u => h u ≠ 0
  have cc := unique_product_bound C C (mem_filter.mpr ⟨one,unit⟩)
    (mem_filter.mpr ⟨one,unit⟩) (fun a ha b hb => unique a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
  have counts : C.card+T.card=S.card := card_filter_add_card_filter_not _
  have zero {u : G} (hu : u ∈ C*C) : h u = 0 := by
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hu
    rw [mul_h,(mem_filter.mp ha).2,(mem_filter.mp hb).2,add_zero]
  obtain ⟨l,hl,lower⟩ := S.exists_min_image h ⟨1,one⟩
  obtain ⟨r,hr,upper⟩ := S.exists_max_image h ⟨1,one⟩
  have low := lower 1 one
  have high := upper 1 one
  rw [unit] at low high
  let f (u : G) := if h u < 0 then l*u else r*u
  have exterior {u : G} (hu : u ∈ T) : h (f u) < h l ∨ h r < h (f u) := by
    have hz := (mem_filter.mp hu).2
    dsimp [f]
    split_ifs <;> rw [mul_h] <;> omega
  have inj : Set.InjOn f ↑T := by
    intro u hu v hv he
    change u ∈ T at hu
    change v ∈ T at hv
    have su := (mem_filter.mp hu).2
    have sv := (mem_filter.mp hv).2
    dsimp [f] at he
    split_ifs at he with a b b
    · exact mul_left_cancel he
    · have e := congrArg h he; simp only [mul_h] at e; omega
    · have e := congrArg h he; simp only [mul_h] at e; omega
    · exact mul_left_cancel he
  let K := T ∪ C*C
  let E := T.image f
  have cover : K ∪ E ⊆ S*S := by
    intro u hu
    rcases mem_union.mp hu with hk|he
    · rcases mem_union.mp hk with ht|hc
      · exact mem_mul.mpr ⟨u,(mem_filter.mp ht).1,1,one,mul_one _⟩
      · obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hc
        exact mem_mul.mpr ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,rfl⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      dsimp [f]
      split_ifs with hh
      · exact mem_mul.mpr ⟨l,hl,a,(mem_filter.mp ha).1,rfl⟩
      · exact mem_mul.mpr ⟨r,hr,a,(mem_filter.mp ha).1,rfl⟩
  have disj : Disjoint T (C*C) := disjoint_left.mpr fun _ ht hc => (mem_filter.mp ht).2 (zero hc)
  have apart : Disjoint K E := by
    apply disjoint_left.mpr
    intro u hu he
    obtain ⟨a,ha,eq⟩ := mem_image.mp he
    have ex := exterior ha
    rw [eq] at ex
    rcases mem_union.mp hu with ht|hc
    · have hs := (mem_filter.mp ht).1
      have := lower u hs; have := upper u hs; omega
    · have := zero hc; omega
  have ck : K.card = T.card+(C*C).card := card_union_of_disjoint disj
  have ce : E.card = T.card := card_image_of_injOn inj
  have cke := card_union_of_disjoint apart
  by_contra! small
  have full : K ∪ E = S*S := eq_of_subset_of_card_le cover (by omega)
  have inside {u : G} (hu : u ∈ S*S) (lo : h l ≤ h u) (hi : h u ≤ h r) : u ∈ K := by
    rw [← full] at hu
    rcases mem_union.mp hu with hk|he
    · exact hk
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      have := exterior ha
      omega
  let P := S.filter fun u => 0 < h u
  let N := S.filter fun u => h u < 0
  obtain ⟨x,hx,least⟩ := P.exists_min_image h (by obtain ⟨x,hx,hh⟩ := pos; exact ⟨x,mem_filter.mpr ⟨hx,hh⟩⟩)
  obtain ⟨y,hy,greatest⟩ := N.exists_max_image h (by obtain ⟨y,hy,hh⟩ := neg; exact ⟨y,mem_filter.mpr ⟨hy,hh⟩⟩)
  obtain ⟨xs,xp⟩ := mem_filter.mp hx
  obtain ⟨ys,yn⟩ := mem_filter.mp hy
  have lh := lower y ys
  have rh := upper x xs
  have xy := inside (mem_mul.mpr ⟨x,xs,y,ys,rfl⟩) (by rw [mul_h]; omega) (by rw [mul_h]; omega)
  rcases mem_union.mp xy with hit|hit
  · obtain ⟨hs,hz⟩ := mem_filter.mp hit
    by_cases hh : 0 < h (x*y)
    · have := least (x*y) (mem_filter.mpr ⟨hs,hh⟩); rw [mul_h] at this; omega
    · have := greatest (x*y) (mem_filter.mpr ⟨hs,by omega⟩); rw [mul_h] at this; omega
  · let F := S.filter fun u => h u = h x
    have stable (c : G) (hc : c ∈ C) : F.image (c*·) = F := by
      apply eq_of_subset_of_card_le
      · intro v hv
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
        obtain ⟨us,uh⟩ := mem_filter.mp hu
        have hh : h (c*u) = h x := by rw [mul_h,(mem_filter.mp hc).2,uh,zero_add]
        have hk := inside (mem_mul.mpr ⟨c,(mem_filter.mp hc).1,u,us,rfl⟩) (by rw [hh]; exact lower x xs) (by rw [hh]; exact rh)
        rcases mem_union.mp hk with ht|hz
        · exact mem_filter.mpr ⟨(mem_filter.mp ht).1,hh⟩
        · have := zero hz; omega
      · exact (card_image_of_injective F (mul_right_injective c)).ge
    obtain ⟨c,hc,d,hd,eq⟩ := mem_mul.mp hit
    have xf : x ∈ F := mem_filter.mpr ⟨xs,rfl⟩
    rw [← stable c hc] at xf
    obtain ⟨u,hu,cu⟩ := mem_image.mp xf
    rw [← stable d hd] at hu
    obtain ⟨v,hv,dv⟩ := mem_image.mp hu
    have eq' : x*(y*v) = x := by rw [← mul_assoc,← eq,mul_assoc,dv,cu]
    have yv : y*v = 1 := mul_left_cancel (eq'.trans (mul_one x).symm)
    have y1 := unique y ys v (mem_filter.mp hv).1 yv
    rw [y1,unit] at yn
    omega

end LineProducts
namespace LineCayley

open Finset OMA.S_mse_4941096
open scoped Pointwise

/-- A regular group action on the vertices, written in coordinates given by e. -/
private def regular {G : Type} [Group G] (out : ℤ → Finset ℤ) (e : G ≃ ℤ) : Prop :=
  ∀ a u v : G, e (a*v) ∈ out (e (a*u)) ↔ e v ∈ out (e u)

private theorem character_zero {G : Type} [Group G] (out : ℤ → Finset ℤ)
    (hg : exampleGraph out) (e : G ≃ ℤ) (reg : regular out e)
    (h : G → ℤ) (mul_h : ∀ u v, h (u*v) = h u+h v) : ∀ z, h z = 0 := by
  classical
  obtain ⟨loop,asym,reach,_,deg⟩ := hg
  let A := (out (e 1)).image e.symm
  let S := insert (1:G) A
  have gen (u : G) : u ∈ A ↔ e u ∈ out (e 1) := by
    constructor
    · intro hu
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
      simpa using hz
    · intro hu
      exact mem_image.mpr ⟨e u,hu,e.symm_apply_apply _⟩
  have no1 : (1:G) ∉ A := fun hh => loop _ ((gen 1).mp hh)
  have size : S.card = (out (e 1)).card + 1 := by
    rw [show S = insert 1 A from rfl,card_insert_of_notMem no1,show A = _ from rfl,
      card_image_of_injective _ e.symm.injective]
  have shift (u v : G) : e (u*v) ∈ out (e u) ↔ v ∈ A := by
    simpa only [mul_one,gen] using reg u 1 v
  have h0 : h 1 = 0 := by have := mul_h 1 1; simp at this; omega
  have monotone (q : G → ℤ) (qmul : ∀ a b, q (a*b) = q a + q b)
      (hs : ∀ a ∈ A, 0 ≤ q a) : ∀ z, q z = 0 := by
    have order (i j : ℤ) (ed : j ∈ out i) : q (e.symm i) ≤ q (e.symm j) := by
      let a := e.symm i
      let b := a⁻¹ * e.symm j
      have ab : a*b=e.symm j := by simp [b]
      have ba := (shift a b).mp (show e (a*b) ∈ out (e a) by simpa [ab,a] using ed)
      have v := hs b ba
      change q a ≤ q (e.symm j)
      rw [← ab,qmul]
      omega
    have allOrder (i j : ℤ) : q (e.symm i) ≤ q (e.symm j) := by
      induction reach i j with
      | refl => exact le_rfl
      | tail _ hj ih => exact ih.trans (order _ _ hj)
    intro z
    have eq := le_antisymm (allOrder (e z) (e 1)) (allOrder (e 1) (e z))
    simp only [e.symm_apply_apply] at eq
    have := qmul 1 1
    simp only [mul_one] at this
    omega
  by_contra! hn
  have hp : ∃ u ∈ A, 0 < h u := by
    by_contra! bad
    obtain ⟨z,hz⟩ := hn
    have := monotone (fun x => -h x) (by intros; rw [mul_h]; omega)
      (by intro a ha; have := bad a ha; omega) z
    omega
  have hm : ∃ u ∈ A, h u < 0 := by
    by_contra! bad
    obtain ⟨z,hz⟩ := hn
    exact hz (monotone h mul_h bad z)
  have uniq : ∀ u ∈ S, ∀ v ∈ S, u*v=1 → u=1 := by
    intro u hu v hv huv
    rcases mem_insert.mp hu with rfl|ua
    · rfl
    rcases mem_insert.mp hv with rfl|va
    · simpa using huv
    have ev := (shift u v).mpr va
    rw [huv] at ev
    exact False.elim (asym _ _ ((gen u).mp ua) ev)
  obtain ⟨p,pa,pp⟩ := hp
  obtain ⟨m,ma,mm⟩ := hm
  have lower := LineProducts.signed_height_bound S h mul_h (mem_insert_self ..) uniq
    ⟨p,mem_insert_of_mem pa,pp⟩ ⟨m,mem_insert_of_mem ma,mm⟩
  let K := insert (e 1) (out (e 1) ∪ second out (e 1))
  have incl : S*S ⊆ K.image e.symm := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hz
    apply mem_image.mpr
    refine ⟨e (u*v),?_,e.symm_apply_apply _⟩
    rcases mem_insert.mp hu with rfl|ua
    · rw [one_mul]
      rcases mem_insert.mp hv with rfl|va
      · exact mem_insert_self ..
      · exact mem_insert_of_mem (mem_union_left _ ((gen v).mp va))
    rcases mem_insert.mp hv with rfl|va
    · rw [mul_one]
      exact mem_insert_of_mem (mem_union_left _ ((gen u).mp ua))
    apply mem_insert_of_mem
    by_cases h₁ : e (u*v) ∈ out (e 1)
    · exact mem_union_left _ h₁
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e u,(gen u).mp ua,(shift u v).mpr va⟩,h₁⟩)
  have upper := card_le_card incl
  rw [card_image_of_injective _ e.symm.injective] at upper
  have kk := card_insert_le (e 1) (out (e 1) ∪ second out (e 1))
  have uu := card_union_le (out (e 1)) (second out (e 1))
  have dd := deg (e 1)
  change (S*S).card ≤ (insert (e 1) (out (e 1) ∪ second out (e 1))).card at upper
  omega

end LineCayley

namespace OMA.R_mse_4941096_R6

open OMA.S_mse_4941096

/-- Does existence imply existence of an example with a regular group action? -/
def H1 : Prop :=
  (∃ out, exampleGraph out) →
    ∃ (out : ℤ → Finset ℤ) (G : Type) (_ : Group G) (e : G ≃ ℤ),
      exampleGraph out ∧ ∀ a u v : G, e (a*v) ∈ out (e (a*u)) ↔ e v ∈ out (e u)

/-- In a group model of a putative example, can one obtain a nonzero integer character? -/
def H2 : Prop :=
  ∀ (out : ℤ → Finset ℤ) (G : Type) [Group G] (e : G ≃ ℤ), exampleGraph out →
    (∀ a u v : G, e (a*v) ∈ out (e (a*u)) ↔ e v ∈ out (e u)) →
    ∃ h : G → ℤ, (∀ u v, h (u*v) = h u + h v) ∧ ∃ z, h z ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mse_4941096.main := by
  intro h₁ h₂ counter
  obtain ⟨out,G,inst,e,hg,hr⟩ := h₁ counter
  letI : Group G := inst
  obtain ⟨h,hm,z,hz⟩ := h₂ out G e hg hr
  exact hz (LineCayley.character_zero out hg e hr h hm z)

end OMA.R_mse_4941096_R6
