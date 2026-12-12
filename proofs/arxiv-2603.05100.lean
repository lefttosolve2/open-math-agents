import OMAStatements.S_arxiv_2603_05100

-- Credit: @Halldon
-- Uses note #552407
-- Source: https://lefttosolve.com/p/arxiv-2603.05100

/-!
# Minimal toughness in chordal graphs

We prove the stronger half-threshold theorem in Tough.half. This answers
the question in arXiv:2603.05100 and establishes Conjecture 1.2 of
Dallard, Fernández, Katona, Milanič and Varga (arXiv:2210.00383).
The case up to one was already proved by Katona and Varga.

This proof builds on the isolated-edge, trapping and clique-tree observations
of @mattk7 in note #552407 on arxiv-2603.05100. The clique-order theorem
is adapted from the merged proof by @wqty123, PR #221700, as indicated below.
We use that theorem from reduction R1, without its net or claw hypotheses.

A labeling of a surviving set assigns the same label to adjacent survivors.
Its score is the size of the set plus t times the number of distinct labels.
The largest score on subsets of a region is called its capacity. A branch
deficit compares that capacity with the size of the branch and the number
of leaf labels at its interface. Edge minimality gives a strict bound on
the deficits at the frontier of two intersecting vertex supports.
A nesting argument in the clique tree forces every proper branch to have
positive deficit, which is impossible opposite a leaf.
-/

open Finset
namespace Tough

/-- Root the clique tree at an external leaf. All nonroot nodes index directed branches. -/
structure Frame (I V : Type) [Fintype I] [DecidableEq I] [DecidableEq V] where
  root : I
  par : I → I
  down : I → Finset I
  bag : I → Finset V
  top : down root = univ
  self (p : I) : p ∈ down p
  trans {p q : I} : q ∈ down p → down q ⊆ down p
  anti {p q : I} : q ∈ down p → p ∈ down q → p = q
  chain {i p q : I} : i ∈ down p → i ∈ down q → p ∈ down q ∨ q ∈ down p
  par_mem {q : I} : q ≠ root → q ∈ down (par q)
  par_out {q : I} : q ≠ root → par q ∉ down q
  step {p q : I} : q ∈ down p → q ≠ p → par q ∈ down p
  crossing {p i j : I} {w : V} : i ∈ down p → j ∉ down p →
    w ∈ bag i → w ∈ bag j → w ∈ bag p ∧ w ∈ bag (par p)
  fresh {p : I} : p ≠ root → ∃ w ∈ bag p, w ∉ bag (par p)

variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]

namespace Frame
variable (T : Frame I V)

def Leaf (i : I) : Prop := T.down i = {i}
def leaves (p : I) : Finset I := (T.down p).filter fun i => T.down i = {i}
def sep (p : I) : Finset V := T.bag p ∩ T.bag (T.par p)
def label (p : I) : Finset V := (T.leaves p).biUnion T.bag
def a (p : I) : ℕ := (T.sep p ∩ T.label p).card

def Dominated (w u : V) : Prop := ∀ v, w ∈ T.bag v → u ∈ T.bag v
def Covered (w x y : V) : Prop := ∀ v, w ∈ T.bag v → x ∈ T.bag v ∨ y ∈ T.bag v
noncomputable def trap (i : I) (x y : V) : Finset V :=
  open Classical in (T.bag i).filter fun w => T.Covered w x y
def J (p : I) (x y : V) : Finset I :=
  (T.down p).filter fun v => x ∈ T.bag v ∨ y ∈ T.bag v
def frontier (p : I) (x y : V) : Finset I :=
  (T.down p).filter fun v => v ≠ p ∧ v ∉ T.J p x y ∧ T.par v ∈ T.J p x y
def free (p : I) (x y : V) : Finset V :=
  ((T.J p x y).biUnion T.bag \ T.bag (T.par p)) \ T.label p

end Frame

/-- External obligations. All leaf claims are needed only at nonroot leaves. -/
structure Inputs (T : Frame I V) (t : ℚ) (δ : I → ℚ) : Prop where
  ht : 2 < t
  leafsize {i : I} : i ≠ T.root → T.Leaf i → 2 * t + 1 ≤ ((T.bag i).card : ℚ)
  sepsize {i : I} : i ≠ T.root → T.Leaf i → 2 * t ≤ ((T.sep i).card : ℚ)
  disjoint {i j : I} : i ≠ T.root → T.Leaf i → j ≠ T.root → T.Leaf j →
    i ≠ j → Disjoint (T.bag i) (T.bag j)
  trap {i : I} {x y : V} : i ≠ T.root → T.Leaf i → x ∈ T.sep i → y ∈ T.sep i → x ≠ y →
    ((T.trap i x y).card : ℚ) < t + 2 ∧ ∀ w, T.Covered w x y → w ∈ T.bag i
  dom {i j : I} {u v w : V} : i ≠ T.root → T.Leaf i → j ≠ T.root → T.Leaf j →
    i ≠ j → u ∈ T.sep i → v ∈ T.sep j → w ∈ T.bag i → w ≠ u →
    T.Dominated w u → (∃ p, w ∈ T.bag p ∧ v ∈ T.bag p) → False
  upper {p : I} : p ≠ T.root → δ p + t ≤ (T.a p : ℚ)
  simple {p i : I} : p ≠ T.root → i ∈ T.leaves p →
    (∀ v ∈ T.down p, ∀ w ∈ T.bag v, w ∉ T.bag (T.par p) → w ∈ T.bag i) →
    (((T.bag i ∩ T.bag (T.par p)).card : ℕ) : ℚ) ≤ δ p + t
  charge {p i : I} {x y : V} : p ≠ T.root → i ∈ T.leaves p →
    x ∈ T.sep i → y ∈ T.sep i → x ≠ y → p ∈ T.J p x y →
    (∑ D ∈ T.frontier p x y, δ D) + ((T.free p x y).card : ℚ) < δ p + 1

-- Final conclusion to contradict upper at the sole child of the excluded root, where a=0.
-- theorem branch_bound {T : Frame I V} {t : ℚ} {δ : I → ℚ}
--     (h : Inputs T t δ) {p : I} (hp : p ≠ T.root) : (3 : ℚ) / 2 ≤ δ p := by ...

end Tough

open Finset
namespace Tough

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

namespace Frame

def region (T : Frame I V) (p : I) :=
  ((T.down p).biUnion T.bag) \ T.bag (T.par p)
def zone (T : Frame I V) (x y : V) : Finset V :=
  (univ.filter fun i => x ∈ T.bag i ∨ y ∈ T.bag i).biUnion T.bag
def deficit (T : Frame I V) (cap : Finset V → ℚ) (p : I) : ℚ :=
  (T.a p : ℚ) + (T.region p).card - cap (T.region p)
end Frame

structure Economy (T : Frame I V) (t : ℚ) (cap : Finset V → ℚ) : Prop where
  ht : 2 < t
  cover : ∀ w, ∃ i, w ∈ T.bag i
  low {U : Finset V} : U.Nonempty → (U.card : ℚ) + t ≤ cap U
  one {U : Finset V} {p : I} : U ⊆ T.bag p → cap U ≤ (U.card : ℚ) + t
  sub (U W : Finset V) : cap (U ∪ W) ≤ cap U + cap W
  empty : cap ∅ = 0
  mono {U W : Finset V} : U ⊆ W → cap U ≤ cap W
  sep {U W : Finset V} : (∀ i, ∀ u ∈ U, ∀ w ∈ W, u ∈ T.bag i → w ∈ T.bag i → False) →
    cap U + cap W ≤ cap (U ∪ W)
  budget {U : Finset V} {p : I} : p ≠ T.root → Disjoint U (T.sep p) →
    cap U ≤ Fintype.card V
  witness {i : I} {x y : V} : i ≠ T.root → T.Leaf i → x ∈ T.sep i → y ∈ T.sep i → x ≠ y →
    (Fintype.card V : ℚ) < cap (univ \ T.zone x y) + 2 + 2*t
  leafsize {i : I} : i ≠ T.root → T.Leaf i → 2*t+1 ≤ ((T.bag i).card : ℚ)
  disjoint {i j : I} : i ≠ T.root → T.Leaf i → j ≠ T.root → T.Leaf j →
    i ≠ j → Disjoint (T.bag i) (T.bag j)

end Tough

namespace Tough

open OMA.S_arxiv_2603_05100 SimpleGraph
open scoped Classical
noncomputable section

variable {n : ℕ} {t : ℚ}
abbrev V (n : ℕ) := Fin n
variable {G : SimpleGraph (V n)} {S U W : Finset (V n)} {f : V n → ℕ} {x y z : V n}

def Good (G : SimpleGraph (V n)) (S : Finset (V n)) (f : V n → ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x = f y

def val (t : ℚ) (S : Finset (V n)) (f : V n → ℕ) : ℚ :=
  (S.card : ℚ) + t * (S.image f).card

/-- A legal labeling is constant on components of the surviving graph. -/
theorem good_count {D : Finset (V n)} (h : Good G Dᶜ f) :
    (Dᶜ.image f).card ≤ componentsAfterRemoving G D := by
  let B := (↑D : Set (V n))ᶜ
  let H := G.induce B
  let F : B → ↥(Dᶜ.image f) := fun v => ⟨f v, mem_image_of_mem _ (mem_compl.mpr v.2)⟩
  have hconst : ∀ v w : B, H.Walk v w → F v = F w := by
    intro v w p
    induction p with
    | nil => rfl
    | @cons a b z e p ih =>
      exact (show F a = F b from Subtype.ext (h _ (mem_compl.mpr a.2)
        _ (mem_compl.mpr b.2) (induce_adj.mp e))).trans ih
  let g : H.ConnectedComponent → ↥(Dᶜ.image f) :=
    ConnectedComponent.lift F (fun v w p _ => hconst v w p)
  have sur : Function.Surjective g := by
    rintro ⟨i, hi⟩
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
    exact ⟨H.connectedComponentMk ⟨v, mem_compl.mp hv⟩, rfl⟩
  simpa only [componentsAfterRemoving, Nat.card_eq_fintype_card, Fintype.card_coe, H, B] using
    Nat.card_le_card_of_surjective g sur

theorem count_good (G : SimpleGraph (V n)) (D : Finset (V n)) :
    ∃ f : V n → ℕ, Good G Dᶜ f ∧ componentsAfterRemoving G D ≤ (Dᶜ.image f).card := by
  let B := (↑D : Set (V n))ᶜ
  let H := G.induce B
  obtain ⟨E,hE⟩ := Countable.exists_injective_nat H.ConnectedComponent
  let f (v : V n) := if hv : v ∈ B then E (H.connectedComponentMk ⟨v,hv⟩) else 0
  have hf (v : B) : f v = E (H.connectedComponentMk v) := by
    simp [f,v.property]
  refine ⟨f,?_,?_⟩
  · intro x hx y hy hxy
    let u : B := ⟨x,mem_compl.mp hx⟩
    let v : B := ⟨y,mem_compl.mp hy⟩
    have h : H.Adj u v := induce_adj.mpr hxy
    exact (hf u).trans ((congrArg E (ConnectedComponent.sound h.reachable)).trans (hf v).symm)
  · have he (i : H.ConnectedComponent) : E i ∈ Dᶜ.image f := by
      induction i using ConnectedComponent.ind with
      | h v => exact mem_image.mpr ⟨v,mem_compl.mpr v.2,hf v⟩
    let g : H.ConnectedComponent → ↥(Dᶜ.image f) := fun i => ⟨E i,he i⟩
    have hi : Function.Injective g := fun i j e => hE (congrArg Subtype.val e)
    simpa only [componentsAfterRemoving, Nat.card_eq_fintype_card, Fintype.card_coe, H, B] using Nat.card_le_card_of_injective g hi


lemma compl_card_Q (S : Finset (V n)) : (Sᶜ.card : ℚ) + S.card = n := by
  exact_mod_cast (show Sᶜ.card + S.card = n by simp [V])

/-- Toughness means that any valid labeling with two or more colors is within budget. -/
lemma budget (ht : 0 ≤ t) (hG : ToughAtLeast G t) (h : Good G S f)
    (hk : 1 < (S.image f).card) : val t S f ≤ n := by
  have h' : Good G (Sᶜ)ᶜ f := by rwa [compl_compl]
  have hh := good_count h'
  rw [compl_compl] at hh
  have b := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) ht).trans (hG Sᶜ (hk.trans_le hh))
  unfold val
  linarith [compl_card_Q S]

end
end Tough

namespace Tough

open OMA.S_arxiv_2603_05100 SimpleGraph Finset
variable {n : ℕ} {G : SimpleGraph (V n)} {t : ℚ} {U W : Finset (V n)}
variable {f : V n → ℕ} {u v : V n}

/-- A separated nonempty set can take a new common color. -/
theorem attach_one (hU : U.Nonempty) (hd : Disjoint U W)
    (ha : ∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u w) (hf : Good G W f) (t : ℚ) :
    ∃ g, Good G (U ∪ W) g ∧ ((U ∪ W).image g).card = (W.image f).card + 1 ∧
      val t (U ∪ W) g = val t W f + (U.card : ℚ) + t := by
  let g := fun x => if x ∈ U then 0 else Nat.succ (f x)
  have gu : ∀ x ∈ U, g x = 0 := by intro x hx; simp [g,hx]
  have gw : ∀ x ∈ W, g x = Nat.succ (f x) := by
    intro x hx
    simp [g,disjoint_right.mp hd hx]
  have hcard : ((U ∪ W).image g).card = (W.image f).card + 1 := by
    have he : (U ∪ W).image g = insert 0 ((W.image f).image Nat.succ) := by
      ext a
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        rcases mem_union.mp hx with hu|hw
        · exact mem_insert.mpr (Or.inl (gu x hu))
        · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨f x,mem_image_of_mem f hw,(gw x hw).symm⟩))
      · intro h
        rcases mem_insert.mp h with h₀|ha
        · obtain ⟨x,hx⟩ := hU
          exact mem_image.mpr ⟨x,mem_union_left _ hx,(gu x hx).trans h₀.symm⟩
        · obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
          exact mem_image.mpr ⟨x,mem_union_right _ hx,gw x hx⟩
    rw [he,card_insert_of_notMem (by simp),card_image_of_injective _ Nat.succ_injective]
  refine ⟨g,?_,hcard,?_⟩
  · intro x hx y hy e
    rcases mem_union.mp hx with hxu|hxw <;> rcases mem_union.mp hy with hyu|hyw
    · rw [gu _ hxu,gu _ hyu]
    · exact (ha _ hxu _ hyw e).elim
    · exact (ha _ hyu _ hxw e.symm).elim
    · rw [gw _ hxw,gw _ hyw,hf x hxw y hyw e]
  · unfold val
    rw [card_union_of_disjoint hd,hcard]
    push_cast
    ring

theorem attach_bound (ht : 0 < t) (hg : ToughAtLeast G t)
    (hU : U.Nonempty) (hW : W.Nonempty) (hd : Disjoint U W)
    (ha : ∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u w) (hf : Good G W f) :
    val t W f + (U.card : ℚ) + t ≤ n := by
  obtain ⟨g,hgc,hcard,hval⟩ := attach_one hU hd ha hf t
  have hpos := card_pos.mpr (hW.image f)
  rw [← hval]
  exact budget ht.le hg hgc (by omega)

theorem attach_pair (ht : 0 < t) (hg : ToughAtLeast G t) (hne : u ≠ v)
    (hu : u ∉ W) (hv : v ∉ W) (he : ¬ G.Adj u v)
    (hau : ∀ w ∈ W, ¬ G.Adj u w) (hav : ∀ w ∈ W, ¬ G.Adj v w)
    (hf : Good G W f) : val t W f + 2 + 2*t ≤ n := by
  have h₁ : Disjoint ({u} : Finset (V n)) W := by simp [hu]
  have h₂ : ∀ a ∈ ({u} : Finset (V n)), ∀ w ∈ W, ¬ G.Adj a w := by simpa using hau
  obtain ⟨g,hgc,_,hval⟩ := attach_one (singleton_nonempty _) h₁ h₂ hf t
  have h₃ : Disjoint ({v} : Finset (V n)) ({u} ∪ W) := by simp [hv,hne.symm]
  have h₄ : ∀ a ∈ ({v} : Finset (V n)), ∀ w ∈ ({u} ∪ W : Finset (V n)), ¬ G.Adj a w := by
    intro a ha w hw
    obtain rfl := mem_singleton.mp ha
    rcases mem_union.mp hw with hw|hw
    · obtain rfl := mem_singleton.mp hw
      exact fun h => he h.symm
    · exact hav _ hw
  have h₅ := attach_bound ht hg (singleton_nonempty _) ⟨u,mem_union_left _ (mem_singleton_self u)⟩
    h₃ h₄ hgc
  rw [hval] at h₅
  simp only [card_singleton,Nat.cast_one] at h₅
  linarith

end Tough

namespace Tough

open OMA.S_arxiv_2603_05100 SimpleGraph Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {t : ℚ} {G : SimpleGraph (V n)} {S U W : Finset (V n)} {f : V n → ℕ}
variable {I : Type} [Fintype I] [DecidableEq I] {T : Frame I (V n)} {p : I}

/-- Only the vertex set and the number of labels enter the score. -/
private def options (G : SimpleGraph (V n)) (U : Finset (V n)) :=
  (U.powerset ×ˢ range (n+1)).filter fun a => ∃ f, Good G a.1 f ∧ (a.1.image f).card = a.2

private lemma option_mem (hs : S ⊆ U) (hf : Good G S f) :
    (S, (S.image f).card) ∈ options G U := by
  have h := card_image_le (s := S) (f := f) |>.trans (card_le_univ _)
  have h' : (S.image f).card ≤ n := by simpa only [V,Fintype.card_fin] using h
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hs,mem_range.mpr
    (Nat.lt_succ_of_le h')⟩, f,hf,rfl⟩

private lemma options_nonempty (G : SimpleGraph (V n)) (U : Finset (V n)) :
    (options G U).Nonempty :=
  ⟨_,option_mem (empty_subset U) (f := fun _ => 0) (by simp [Good])⟩

/-- Maximum of the legal scores attainable within U. -/
def cap (G : SimpleGraph (V n)) (t : ℚ) (U : Finset (V n)) : ℚ :=
  (options G U).sup' (options_nonempty G U) (fun a => (a.1.card : ℚ) + t * a.2)

lemma val_le_cap (hs : S ⊆ U) (hf : Good G S f) : val t S f ≤ cap G t U :=
  le_sup' (fun a : Finset (V n) × ℕ => (a.1.card : ℚ) + t * a.2) (option_mem hs hf)

lemma cap_attained (G : SimpleGraph (V n)) (t : ℚ) (U : Finset (V n)) :
    ∃ S ⊆ U, ∃ f, Good G S f ∧ cap G t U = val t S f := by
  obtain ⟨⟨S,k⟩,h,hv⟩ := exists_mem_eq_sup' (options_nonempty G U)
    (fun a => (a.1.card : ℚ) + t * a.2)
  obtain ⟨h',f,hf,hk⟩ := mem_filter.mp h
  refine ⟨S,mem_powerset.mp (mem_product.mp h').1,f,hf,?_⟩
  change (S.image f).card = k at hk
  subst k
  exact hv

lemma cap_low (G : SimpleGraph (V n)) (t : ℚ) (h : U.Nonempty) :
    (U.card : ℚ) + t ≤ cap G t U := by
  have h0 : Good G U (fun _ => 0) := fun _ _ _ _ _ => rfl
  simpa [val,image_const h] using val_le_cap (t := t) (Subset.refl U) h0

lemma cap_one (ht : 0 ≤ t) (hc : ∀ i, G.IsClique (T.bag i : Set (V n)))
    (h : U ⊆ T.bag p) : cap G t U ≤ (U.card : ℚ) + t := by
  obtain ⟨S,hs,f,hf,he⟩ := cap_attained G t U
  have hcol : (S.image f).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    by_cases hxy : x = y
    · rw [hxy]
    exact hf x hx y hy (hc p (h (hs hx)) (h (hs hy)) hxy)
  have hcol' : ((S.image f).card : ℚ) ≤ 1 := by exact_mod_cast hcol
  rw [he,val]
  exact add_le_add (Nat.cast_le.mpr (card_le_card hs)) (mul_le_of_le_one_right ht hcol')

lemma cap_sub (G : SimpleGraph (V n)) (ht : 0 ≤ t) (U W : Finset (V n)) :
    cap G t (U ∪ W) ≤ cap G t U + cap G t W := by
  obtain ⟨S,hs,f,hf,he⟩ := cap_attained G t (U ∪ W)
  have hu : Good G (S ∩ U) f := fun x hx y hy =>
    hf x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  have hw : Good G (S ∩ W) f := fun x hx y hy =>
    hf x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  have hsplit : S ∩ U ∪ S ∩ W = S := by rw [← inter_union_distrib_left,inter_eq_left.mpr hs]
  have hc : S.card ≤ (S ∩ U).card + (S ∩ W).card := by
    simpa only [hsplit] using card_union_le (S ∩ U) (S ∩ W)
  have hi : (S.image f).card ≤ ((S ∩ U).image f).card + ((S ∩ W).image f).card := by
    simpa only [← image_union,hsplit] using card_union_le ((S ∩ U).image f) ((S ∩ W).image f)
  rw [he]
  refine le_trans ?_ (add_le_add (val_le_cap inter_subset_right hu)
    (val_le_cap inter_subset_right hw))
  have h' : ((S.image f).card : ℚ) ≤ ((S ∩ U).image f).card + ((S ∩ W).image f).card := by
    exact_mod_cast hi
  have hc' : (S.card : ℚ) ≤ (S ∩ U).card + (S ∩ W).card := by exact_mod_cast hc
  unfold val
  linarith [mul_le_mul_of_nonneg_left h' ht]

lemma cap_empty (G : SimpleGraph (V n)) (t : ℚ) : cap G t ∅ = 0 := by
  obtain ⟨S,hs,f,_,he⟩ := cap_attained G t ∅
  simpa [val,subset_empty.mp hs] using he

lemma cap_mono (G : SimpleGraph (V n)) (t : ℚ) (h : U ⊆ W) :
    cap G t U ≤ cap G t W := by
  obtain ⟨S,hs,f,hf,he⟩ := cap_attained G t U
  rw [he]
  exact val_le_cap (hs.trans h) hf

lemma cap_sep (t : ℚ)
    (he : ∀ x y, G.Adj x y → ∃ i, x ∈ T.bag i ∧ y ∈ T.bag i)
    (hv : ∀ x, ∃ i, x ∈ T.bag i)
    (h : ∀ i, ∀ u ∈ U, ∀ w ∈ W, u ∈ T.bag i → w ∈ T.bag i → False) :
    cap G t U + cap G t W ≤ cap G t (U ∪ W) := by
  obtain ⟨A,ha,f,hf,ea⟩ := cap_attained G t U
  obtain ⟨B,hb,g,hg,eb⟩ := cap_attained G t W
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨i,hi⟩ := hv x
    exact h i x (ha hx) x (hb hx') hi hi
  have hn : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨i,hi,hj⟩ := he x y hxy
    exact h i x (ha hx) y (hb hy) hi hj
  let u : ℕ → ℕ := fun a => 2*a
  let v : ℕ → ℕ := fun b => 2*b+1
  let F : V n → ℕ := fun x => if x ∈ A then u (f x) else v (g x)
  have hl (x) (hx : x ∈ A) : F x = u (f x) := if_pos hx
  have hr (x) (hx : x ∈ B) : F x = v (g x) := if_neg (disjoint_left.mp hd.symm hx)
  have hF : Good G (A ∪ B) F := by
    intro x hx y hy hxy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · rw [hl x hx,hl y hy,hf x hx y hy hxy]
    · exact (hn x hx y hy hxy).elim
    · exact (hn y hy x hx hxy.symm).elim
    · rw [hr x hx,hr y hy,hg x hx y hy hxy]
  have ef : A.image F = (A.image f).image u :=
    (image_congr (show Set.EqOn F (u ∘ f) A from fun {x} hx => hl x hx)).trans image_image.symm
  have eg : B.image F = (B.image g).image v :=
    (image_congr (show Set.EqOn F (v ∘ g) B from fun {x} hx => hr x hx)).trans image_image.symm
  have hi : Disjoint ((A.image f).image u) ((B.image g).image v) := by
    refine disjoint_left.mpr fun a h₁ h₂ => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨j,_,e⟩ := mem_image.mp h₂
    dsimp [u,v] at e
    omega
  have hu : Function.Injective u := by intro a b e; dsimp [u] at e; omega
  have hw : Function.Injective v := by intro a b e; dsimp [v] at e; omega
  rw [ea,eb]
  refine le_trans ?_ (val_le_cap (union_subset_union ha hb) hF)
  rw [val,val,val,card_union_of_disjoint hd,image_union,ef,eg,card_union_of_disjoint hi,
    card_image_of_injective _ hu,card_image_of_injective _ hw,Nat.cast_add,Nat.cast_add]
  linarith

lemma cap_budget (ht : 0 ≤ t) (hg : ToughAtLeast G t)
    (hs : t ≤ ((T.sep p).card : ℚ)) (h : Disjoint U (T.sep p)) :
    cap G t U ≤ n := by
  obtain ⟨S,hS,f,hf,he⟩ := cap_attained G t U
  rw [he]
  by_cases hk : 1 < (S.image f).card
  · exact budget ht hg hf hk
  have hcol : ((S.image f).card : ℚ) ≤ 1 := by exact_mod_cast le_of_not_gt hk
  have hc : (S.card : ℚ) ≤ (T.sep p)ᶜ.card :=
    Nat.cast_le.mpr (card_le_card (hS.trans (subset_compl_iff_disjoint_right.mpr h)))
  unfold val
  linarith [compl_card_Q (T.sep p),mul_le_of_le_one_right ht hcol]

/-- Deleting the adhesion separates the subtree and its complement. Both sides
contain vertices because the adjacent bags are incomparable. -/
lemma big_sep (ht : 0 < t) (hg : ToughAtLeast G t)
    (he : ∀ x y, G.Adj x y → ∃ i, x ∈ T.bag i ∧ y ∈ T.bag i)
    (hanti : ∀ i j, i ≠ j → ¬ T.bag i ⊆ T.bag j) (hp : p ≠ T.root) :
    2*t ≤ ((T.sep p).card : ℚ) := by
  let R := (T.down p).biUnion T.bag
  let f (x : V n) : ℕ := if x ∈ R then 1 else 0
  have label (x : V n) (hx : x ∈ (T.sep p)ᶜ) (i : I) (hi : x ∈ T.bag i) :
      f x = if i ∈ T.down p then 1 else 0 := by
    by_cases h : i ∈ T.down p
    · rw [if_pos h]
      exact if_pos (show x ∈ R from mem_biUnion.mpr ⟨i,h,hi⟩)
    rw [if_neg h]
    refine if_neg fun hx' => ?_
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hx'
    exact mem_compl.mp hx (mem_inter.mpr (T.crossing hj h hj' hi))
  have hf : Good G (T.sep p)ᶜ f := by
    intro x hx y hy hxy
    obtain ⟨i,hi,hj⟩ := he x y hxy
    rw [label x hx i hi,label y hy i hj]
  obtain ⟨x,hx,hx'⟩ := T.fresh hp
  have hne : T.par p ≠ p := fun e => T.par_out hp (e.symm ▸ T.self p)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp (hanti _ _ hne)
  have h₁ : x ∈ (T.sep p)ᶜ := mem_compl.mpr fun h => hx' (mem_inter.mp h).2
  have h₀ : y ∈ (T.sep p)ᶜ := mem_compl.mpr fun h => hy' (mem_inter.mp h).1
  have hk : 1 < ((T.sep p)ᶜ.image f).card := by
    refine one_lt_card.mpr ⟨f x,mem_image_of_mem f h₁,f y,mem_image_of_mem f h₀,?_⟩
    rw [label x h₁ p hx,label y h₀ (T.par p) hy,if_pos (T.self p),if_neg (T.par_out hp)]
    decide
  have hcol : (2 : ℚ) ≤ ((T.sep p)ᶜ.image f).card := by
    exact_mod_cast (show 2 ≤ ((T.sep p)ᶜ.image f).card from hk)
  have hb := budget ht.le hg hf hk
  unfold val at hb
  linarith [compl_card_Q (T.sep p),mul_le_mul_of_nonneg_left hcol ht.le]

end
end Tough

namespace Tough

open OMA.S_arxiv_2603_05100 SimpleGraph
open scoped Classical
noncomputable section

variable {n : ℕ} {t : ℚ}
variable {G : SimpleGraph (V n)} {S U W : Finset (V n)} {f : V n → ℕ} {x y z : V n}

/-- The labeling on the surviving vertices when xy ceases to be available. -/
structure Witness (G : SimpleGraph (V n)) (t : ℚ) (x y : V n) (S : Finset (V n))
    (f : V n → ℕ) : Prop where
  adj : G.Adj x y
  ax : x ∈ S
  ay : y ∈ S
  diff : f x ≠ f y
  ok : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v →
    (u = x ∧ v = y) ∨ (u = y ∧ v = x)
  big : (n:ℚ) < val t S f

theorem get_witness (ht : 0 < t) (hG : MinimallyTough G t) (hxy : G.Adj x y) :
    ∃ S f, Witness G t x y S f := by
  have hf := hG.2.2 s(x,y) hxy
  unfold ToughAtLeast at hf
  push Not at hf
  obtain ⟨D,hD,hv⟩ := hf
  obtain ⟨f,hf,hk⟩ := count_good (G.deleteEdges {s(x,y)}) D
  have hh : (n:ℚ) < val t Dᶜ f := by
    unfold val
    have h1 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) ht.le
    linarith [compl_card_Q D]
  have hc : ∀ u ∈ Dᶜ, ∀ v ∈ Dᶜ, G.Adj u v → f u ≠ f v →
      (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
    intro u hu v hv' ha hd
    by_contra hne
    exact hd (hf _ hu _ hv' (deleteEdges_adj.mpr
      ⟨ha,fun em => hne (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp em))⟩))
  have hn : ¬Good G Dᶜ f := fun good => hh.not_ge (budget ht.le hG.1 good (hD.trans_le hk))
  unfold Good at hn
  push Not at hn
  obtain ⟨u,hu,v,hv',ha,hd⟩ := hn
  rcases hc u hu v hv' ha hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨Dᶜ,f,hxy,hu,hv',hd,hc,hh⟩
  · exact ⟨Dᶜ,f,hxy,hv',hu,hd.symm,hc,hh⟩

namespace Witness

lemma swap (h : Witness G t x y S f) : Witness G t y x S f := by
  refine ⟨h.adj.symm,h.ay,h.ax,h.diff.symm,?_,h.big⟩
  intro u hu v hv ha hd
  exact (h.ok u hu v hv ha hd).symm

lemma near (h : Witness G t x y S f) {u : V n} (hu : u ∈ S) (ha : G.Adj x u)
    (hy : u ≠ y) : f x = f u := by
  by_contra hd
  rcases h.ok _ h.ax _ hu ha hd with e|e
  · exact hy e.2
  · exact h.adj.ne e.1

lemma absent (h : Witness G t x y S f) {z : V n} (hx : G.Adj x z) (hy : G.Adj y z) :
    z ∉ S := by
  intro hz
  exact h.diff ((h.near hz hx hy.ne.symm).trans (h.swap.near hz hy hx.ne.symm).symm)


lemma distinct (h : Witness G t x y S f) : 1 < (S.image f).card :=
  one_lt_card.mpr ⟨f x,mem_image_of_mem _ h.ax,f y,mem_image_of_mem _ h.ay,h.diff⟩

lemma lose (h : Witness G t x y S f) : Good G (S.erase x) f := by
  intro u hu v hv a
  by_contra hd
  rcases h.ok _ (mem_erase.mp hu).2 _ (mem_erase.mp hv).2 a hd with e|e
  · exact (mem_erase.mp hu).1 e.1
  · exact (mem_erase.mp hv).1 e.2

lemma extend (h : Witness G t x y S f) {z : V n} (hz : z ∉ S)
    (hs : ∀ w ∈ S, G.Adj z w → f w = f y) :
    ∃ g, Witness G t x y (insert z S) g ∧ g z = g y := by
  let g := Function.update f z (f y)
  have g0 : g z = f y := by simp [g]
  have gs : ∀ w ∈ S, g w = f w := fun w hw =>
    Function.update_of_ne (show w ≠ z from fun e => hz (e ▸ hw)) _ _
  refine ⟨g,⟨h.adj,mem_insert_of_mem h.ax,mem_insert_of_mem h.ay,?_,?_,?_⟩,
    g0.trans (gs y h.ay).symm⟩
  · rw [gs x h.ax, gs y h.ay]
    exact h.diff
  · intro u hu0 v hv0 a hd
    rcases mem_insert.mp hu0 with rfl | hu <;> rcases mem_insert.mp hv0 with rfl | hv
    · exact (a.ne rfl).elim
    · exact (hd (g0.trans ((hs _ hv a).symm.trans (gs _ hv).symm))).elim
    · exact (hd ((gs _ hu).trans ((hs _ hu a.symm).trans g0.symm))).elim
    · rw [gs _ hu, gs _ hv] at hd
      exact h.ok _ hu _ hv a hd
  · have e : (insert z S).image g = S.image f := by
      rw [image_insert, image_congr (show Set.EqOn g f ↑S from fun w hw => gs w hw),g0,
        insert_eq_of_mem (mem_image_of_mem _ h.ay)]
    unfold val
    rw [e,card_insert_of_notMem hz, Nat.cast_add, Nat.cast_one]
    have hb := h.big
    unfold val at hb
    linarith

end Witness

lemma good_insert {i : ℕ} {z : V n} (h : Good G S f) (hz : z ∉ S)
    (hs : ∀ w ∈ S, G.Adj z w → f w = i) :
    ∃ g, Good G (insert z S) g ∧ (insert z S).image g = insert i (S.image f) := by
  let g := Function.update f z i
  have g0 : g z = i := by simp [g]
  have gs : ∀ w ∈ S, g w = f w := fun w hw =>
    Function.update_of_ne (show w ≠ z from fun e => hz (e ▸ hw)) _ _
  refine ⟨g,?_,?_⟩
  · intro u hu0 v hv0 a
    rcases mem_insert.mp hu0 with rfl | hu <;> rcases mem_insert.mp hv0 with rfl | hv
    · rfl
    · exact g0.trans ((hs _ hv a).symm.trans (gs _ hv).symm)
    · exact (gs _ hu).trans ((hs _ hu a.symm).trans g0.symm)
    · rw [gs _ hu,gs _ hv]
      exact h _ hu _ hv a
  · rw [image_insert, image_congr (show Set.EqOn g f ↑S from fun w hw => gs w hw), g0]

lemma Witness.unique (h : Witness G t x y S f) (ht : 0 ≤ t) (hG : ToughAtLeast G t)
    {z : V n} (hz : z ∉ S)
    (hs : ∀ w ∈ S, w ≠ x → G.Adj z w → f w = f y) {u : V n} (hu : u ∈ S)
    (he : f u = f x) : u = x := by
  by_contra hn
  have hz' : z ∉ S.erase x := fun a => hz (mem_of_mem_erase a)
  obtain ⟨g,hg,eg⟩ := good_insert h.lose hz'
    (fun w hw => hs w (mem_erase.mp hw).2 (mem_erase.mp hw).1)
  have img : (S.erase x).image f = S.image f := by
    refine Subset.antisymm (image_mono f (erase_subset _ _)) ?_
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    by_cases e : v = x
    · subst v; exact mem_image.mpr ⟨u,mem_erase.mpr ⟨hn,hu⟩,he⟩
    · exact mem_image_of_mem _ (mem_erase.mpr ⟨e,hv⟩)
  rw [img, insert_eq_of_mem (mem_image_of_mem _ h.ay)] at eg
  have h1 := budget ht hG hg (by rw [eg];exact h.distinct)
  have h2 := h.big
  unfold val at h1 h2
  rw [eg,card_insert_of_notMem hz',card_erase_add_one h.ax] at h1
  exact h2.not_ge h1


lemma min_order (ht : 0 < t) (hm : MinimallyTough G t) : 2+2*t ≤ (n:ℚ) := by
  obtain ⟨D,hc,hd⟩ := hm.2.1
  obtain ⟨f,_,h⟩ := count_good G D
  have hs := h.trans (card_image_le (s := Dᶜ) (f := f))
  have h1 : (2:ℚ) ≤ (componentsAfterRemoving G D:ℚ) := by exact_mod_cast hc
  have h2 : (componentsAfterRemoving G D:ℚ) ≤ (Dᶜ.card:ℚ) := by exact_mod_cast hs
  nlinarith [compl_card_Q D]

/-- After discarding the two endpoints of an essential edge, a large
separated labeling remains. -/
lemma Witness.residual (h : Witness G t x y S f) (ht : 0 < t)
    (hm : MinimallyTough G t) :
    ∃ W : Finset (V n), W ⊆ S ∧ x ∉ W ∧ y ∉ W ∧ Good G W f ∧ W.Nonempty ∧
      (n:ℚ) < val t W f + 2 + 2*t := by
  let W := (S.erase x).erase y
  have hs : S = insert x (insert y W) := by
    unfold W
    rw [insert_erase (mem_erase.mpr ⟨h.adj.ne.symm,h.ay⟩), insert_erase h.ax]
  have hc : (S.card : ℚ) ≤ W.card + 2 := by
    have l : S.card ≤ W.card + 2 := by
      rw [hs]
      have h1 := card_insert_le x (insert y W)
      have h2 := card_insert_le y W
      omega
    exact_mod_cast l
  have hi : ((S.image f).card : ℚ) ≤ (W.image f).card + 2 := by
    have l : (S.image f).card ≤ (W.image f).card + 2 := by
      rw [hs, image_insert,image_insert]
      have h1 := card_insert_le (f x) (insert (f y) (W.image f))
      have h2 := card_insert_le (f y) (W.image f)
      omega
    exact_mod_cast l
  have hbig : (n:ℚ) < val t W f + 2 + 2*t := by
    have e := h.big
    unfold val at e ⊢
    nlinarith
  refine ⟨W, (erase_subset _ _).trans (erase_subset _ _),?_,?_,?_,?_,hbig⟩
  · simp [W]
  · simp [W]
  · intro a ha b hb e
    exact h.lose a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) e
  · by_contra! hem
    rw [hem] at hbig
    simp [val] at hbig
    linarith [min_order ht hm]

variable {I : Type} [Fintype I] [DecidableEq I] {T : Frame I (V n)} {i j p : I}

structure System (G : SimpleGraph (V n)) (T : Frame I (V n)) (t : ℚ) : Prop where
  positive : 1/2 < t
  minimal : MinimallyTough G t
  cl : ∀ i, G.IsClique (T.bag i : Set (V n))
  edges : ∀ x y, G.Adj x y → ∃ i, x ∈ T.bag i ∧ y ∈ T.bag i
  cover : ∀ x, ∃ i, x ∈ T.bag i
  anti : ∀ i j, i ≠ j → ¬ T.bag i ⊆ T.bag j

def Solo (T : Frame I (V n)) (i : I) (s : V n) : Prop :=
  s ∈ T.bag i ∧ ∀ k, s ∈ T.bag k → k = i

namespace System
variable {s u v w : V n} (H : System G T t)

include H
lemma pos : 0 < t := by linarith [H.positive]

lemma clique (hu : u ∈ T.bag i) (hv : v ∈ T.bag i) (hd : u ≠ v) :
    G.Adj u v := H.cl i hu hv hd

lemma all_adj (hs : Solo T i s) (h : G.Adj s w) : w ∈ T.bag i := by
  obtain ⟨k,hk,hw⟩ := H.edges s w h
  rwa [hs.2 k hk] at hw

omit H in
lemma leaf_solo (hp : p ≠ T.root) (hl : T.Leaf p) : ∃ s, Solo T p s := by
  obtain ⟨z,hz,hp'⟩ := T.fresh hp
  refine ⟨z,hz,?_⟩
  intro k hk
  by_contra h
  exact hp' (T.crossing (T.self p) (by simpa [show T.down p = {p} from hl] using h) hz hk).2


omit H in
lemma solo_ne (hs : Solo T i s) (hi : i ≠ T.root) (hx : x ∈ T.sep i) : s ≠ x := by
  intro e
  subst x
  exact T.par_out hi ((hs.2 _ (mem_inter.mp hx).2).symm ▸ T.self i)

lemma isolate (hs : Solo T i s) (hx : s ≠ x) (hy : s ≠ y)
    (hxi : x ∈ T.bag i) (hyi : y ∈ T.bag i) (h : Witness G t x y S f)
    {w : V n} (hw : w ∈ S) (hne : w ≠ y) : ¬G.Adj x w := by
  intro had
  have hxs := H.clique hxi hs.1 hx.symm
  have hys := H.clique hyi hs.1 hy.symm
  refine had.ne.symm (h.unique H.pos.le H.minimal.1 (h.absent hxs hys) ?_ hw (h.near hw had hne).symm)
  intro r hr hrx hsr
  by_cases e : r = y
  · rw [e]
  exact (h.swap.near hr (H.clique hyi (H.all_adj hs hsr) (Ne.symm e)) hrx).symm

lemma outside (hi : i ≠ T.root) (hl : T.Leaf i) (hx : x ∈ T.sep i) (hy : y ∈ T.sep i)
    (hxy : x ≠ y) :
    ∃ W f, W ⊆ (univ \ T.zone x y) ∧ Good G W f ∧ W.Nonempty ∧
      (n:ℚ) < val t W f + 2 + 2*t := by
  obtain ⟨s,hs⟩ := leaf_solo hi hl
  have ex := solo_ne hs hi hx
  have ey := solo_ne hs hi hy
  have hx' := (mem_inter.mp hx).1
  have hy' := (mem_inter.mp hy).1
  obtain ⟨S,f,h⟩ := get_witness H.pos H.minimal (H.clique hx' hy' hxy)
  obtain ⟨W,hW,hw1,hw2,hg,hw0,hb⟩ := h.residual H.pos H.minimal
  refine ⟨W,f,?_,hg,hw0,hb⟩
  intro w hw
  have h1 : w ≠ x := by intro e; exact hw1 (e ▸ hw)
  have h2 : w ≠ y := by intro e; exact hw2 (e ▸ hw)
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro e
  obtain ⟨k,hk,hkw⟩ := mem_biUnion.mp e
  rcases (mem_filter.mp hk).2 with hxk | hyk
  · exact H.isolate hs ex ey hx' hy' h (hW hw) h2 (H.clique hxk hkw h1.symm)
  · exact H.isolate hs ey ex hy' hx' h.swap (hW hw) h1 (H.clique hyk hkw h2.symm)

lemma outside_far (hw : w ∉ T.zone x y) (hu : T.Covered u x y) : u ≠ w ∧ ¬G.Adj u w := by
  have aux (k : I) (hku : u ∈ T.bag k) (hkw : w ∈ T.bag k) : False :=
    hw (mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hu k hku⟩,hkw⟩)
  constructor
  · rintro rfl
    obtain ⟨k,hk⟩ := H.cover u
    exact aux k hk hk
  · intro e
    obtain ⟨k,hku,hkw⟩ := H.edges _ _ e
    exact aux k hku hkw


lemma trap (hi : i ≠ T.root) (hl : T.Leaf i) (hx : x ∈ T.sep i) (hy : y ∈ T.sep i)
    (hxy : x ≠ y) :
    ((T.trap i x y).card : ℚ) < t + 2 ∧ ∀ w, T.Covered w x y → w ∈ T.bag i := by
  obtain ⟨W,f,hW,hg,hw,hb⟩ := H.outside hi hl hx hy hxy
  have hf : ∀ u, T.Covered u x y → u ∉ W ∧ ∀ w ∈ W, ¬G.Adj u w := by
    intro u hu
    constructor
    · intro a
      exact (H.outside_far (mem_sdiff.mp (hW a)).2 hu).1 rfl
    · intro w h
      exact (H.outside_far (mem_sdiff.mp (hW h)).2 hu).2
  obtain ⟨s,hs⟩ := leaf_solo hi hl
  have sc : T.Covered s x y := by
    intro k hk
    rw [hs.2 k hk]
    exact Or.inl (mem_inter.mp hx).1
  constructor
  · have hn : (T.trap i x y).Nonempty := ⟨s, mem_filter.mpr ⟨hs.1,sc⟩⟩
    have hd : Disjoint (T.trap i x y) W :=
      disjoint_left.mpr fun u hu => (hf _ (mem_filter.mp hu).2).1
    have hr := attach_bound H.pos H.minimal.1 hn hw hd
      (fun u hu => (hf _ (mem_filter.mp hu).2).2) hg
    linarith
  · intro w hcov
    by_contra hno
    have hne : s ≠ w := by intro e; exact hno (e ▸ hs.1)
    have hna : ¬G.Adj s w := fun a => hno (H.all_adj hs a)
    exact hb.not_ge (attach_pair H.pos H.minimal.1 hne (hf s sc).1 (hf w hcov).1
      hna (hf s sc).2 (hf w hcov).2 hg)

lemma sep_big (hp : p ≠ T.root) : 2*t ≤ ((T.sep p).card : ℚ) :=
  big_sep H.pos H.minimal.1 H.edges H.anti hp

lemma sep_two (hp : p ≠ T.root) : 1 < (T.sep p).card := by
  exact_mod_cast (show (1 : ℚ) < (T.sep p).card by linarith [H.sep_big hp, H.positive])

lemma leafsize (hi : i ≠ T.root) (_hl : T.Leaf i) :
    2*t+1 ≤ ((T.bag i).card : ℚ) := by
  have hs : T.sep i ⊂ T.bag i := by
    refine ⟨inter_subset_left, ?_⟩
    obtain ⟨w,hw,hn⟩ := T.fresh hi
    exact fun h => hn (mem_inter.mp (h hw)).2
  have e : ((T.sep i).card : ℚ) + 1 ≤ (T.bag i).card := by
    exact_mod_cast card_lt_card hs
  linarith [H.sep_big hi]

lemma apart (hi : i ≠ T.root) (hl : T.Leaf i) (hj : Solo T j s)
    (hne : i ≠ j) : Disjoint (T.bag i) (T.bag j) := by
  refine disjoint_left.mpr ?_
  intro w hwi hwj
  have hw : w ∈ T.sep i := by
    have hnj : j ∉ T.down i := by simp [show T.down i = {i} from hl, Ne.symm hne]
    exact mem_inter.mpr (T.crossing (T.self i) hnj hwi hwj)
  obtain ⟨x,hx,hne'⟩ := exists_mem_ne (H.sep_two hi) w
  have hc : T.Covered s w x := by
    intro k hk
    rw [hj.2 _ hk]
    exact Or.inl hwj
  exact hne (hj.2 i ((H.trap hi hl hw hx hne'.symm).2 s hc))

lemma disj (hi : i ≠ T.root) (hl : T.Leaf i) (hj : j ≠ T.root) (hl' : T.Leaf j)
    (hne : i ≠ j) : Disjoint (T.bag i) (T.bag j) := by
  obtain ⟨s,hs⟩ := leaf_solo hj hl'
  exact H.apart hi hl hs hne


lemma dom (hi : i ≠ T.root) (hli : T.Leaf i) (hj : j ≠ T.root) (hlj : T.Leaf j)
    (hne : i ≠ j) (hu : u ∈ T.sep i) (hv : v ∈ T.sep j) (hw : w ∈ T.bag i)
    (hwu : w ≠ u) (hdom : T.Dominated w u) (hb : ∃ p, w ∈ T.bag p ∧ v ∈ T.bag p) :
    False := by
  obtain ⟨k,hkw,hkv⟩ := hb
  have hUi := (mem_inter.mp hu).1
  have hVj := (mem_inter.mp hv).1
  have hd := disjoint_left.mp (H.disj hi hli hj hlj hne)
  have hnj : u ∉ T.bag j := hd hUi
  have huv : u ≠ v := fun e => hnj (e.symm ▸ hVj)
  have hwv : w ≠ v := fun e => hd hw (e.symm ▸ hVj)
  have h1 := H.clique hUi hw hwu.symm
  have h2 := H.clique hkv hkw hwv.symm
  have ha := H.clique (hdom k hkw) hkv huv
  obtain ⟨s,hs⟩ := leaf_solo hj hlj
  have hsv := solo_ne hs hj hv
  have had := H.clique hVj hs.1 hsv.symm
  have hsu : s ≠ u := fun e => hnj (e ▸ hs.1)
  have hbad : ∀ S f, Witness G t u v S f → s ∈ S → False := by
    intro S f h hS
    apply hsv
    refine h.swap.unique H.pos.le H.minimal.1 (h.absent h1 h2) ?_ hS
      (h.swap.near hS had hsu).symm
    intro z hz hn a
    by_cases hzu : z = u
    · rw [hzu]
    obtain ⟨r,hw',hz'⟩ := H.edges _ _ a
    exact (h.near hz (H.clique (hdom r hw') hz' (Ne.symm hzu)) hn).symm
  obtain ⟨S,f,h⟩ := get_witness H.pos H.minimal ha
  by_cases hm : s ∈ S
  · exact hbad _ _ h hm
  obtain ⟨g,hg,_⟩ := h.extend hm (by
    intro z hz a
    have hz' := H.all_adj hs a
    by_cases h1 : z = v
    · rw [h1]
    exact (h.swap.near hz (H.clique hVj hz' (Ne.symm h1))
      (show z ≠ u from fun e => hnj (e ▸ hz'))).symm)
  exact hbad _ _ hg (mem_insert_self _ _)

lemma above_one (hi : i ≠ T.root) (hl : T.Leaf i) : 1 < t := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (H.sep_two hi)
  obtain ⟨s,hs⟩ := leaf_solo hi hl
  have h1 := solo_ne hs hi hx
  have h2 := solo_ne hs hi hy
  have hc : ({s,x,y} : Finset (V n)) ⊆ T.trap i x y := by
    simp only [insert_subset_iff, singleton_subset_iff]
    refine ⟨mem_filter.mpr ⟨hs.1,?_⟩,mem_filter.mpr ⟨(mem_inter.mp hx).1,fun _ h => Or.inl h⟩,
      mem_filter.mpr ⟨(mem_inter.mp hy).1,fun _ h => Or.inr h⟩⟩
    intro k hk
    rw [hs.2 k hk]
    exact Or.inl (mem_inter.mp hx).1
  have h3 : 3 ≤ (T.trap i x y).card := by
    simpa [h1,h2,hxy] using card_le_card hc
  have h4 : (3:ℚ) ≤ (T.trap i x y).card := by exact_mod_cast h3
  linarith [(H.trap hi hl hx hy hxy).1]

lemma economy (ht : 2 < t) : Economy T t (cap G t) := by
  refine ⟨ht,H.cover,fun h => cap_low G t h,fun h => cap_one H.pos.le H.cl h,
    cap_sub G H.pos.le,cap_empty G t,fun h => cap_mono G t h,
    fun h => cap_sep t H.edges H.cover h,?_,?_,H.leafsize,H.disj⟩
  · intro U p hp hd
    simpa only [V,Fintype.card_fin] using
      cap_budget H.pos.le H.minimal.1 (by linarith [H.sep_big hp] : t ≤ ((T.sep p).card:ℚ)) hd
  · intro i x y hi hl hx hy hxy
    obtain ⟨W,f,hW,hg,_,hb⟩ := H.outside hi hl hx hy hxy
    simp only [V,Fintype.card_fin]
    linarith [val_le_cap (t := t) hW hg]

end System
end
end Tough


namespace Tough
open OMA.S_arxiv_2603_05100

def CliqueOrdering : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G ≠ ⊤ → Chordal G →
  ∃ (m : ℕ) (bag : Fin (m+2) → Finset (Fin n)),
    (∀ i, G.IsClique (bag i : Set (Fin n))) ∧
    (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i) ∧
    (∀ x, ∃ i, x ∈ bag i) ∧
    (∀ i j, i ≠ j → ¬bag i ⊆ bag j) ∧
    (∀ i, 0 < i.val → ∃ j, j < i ∧ ∀ k, k < i → bag i ∩ bag k ⊆ bag j)


end Tough
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/221700 (via LTS Wiki)
-- Credit: @wqty123. Renamed the final theorem and an unused local argument.

namespace ChordalAux

open Classical

variable {V : Type} (G : SimpleGraph V)

def RX (X : Finset V) (u w : V) : Prop := G.Adj u w ∧ u ∈ X ∧ w ∈ X

lemma rtg_symm {X : Finset V} {u w : V} (h : Relation.ReflTransGen (RX G X) u w) :
    Relation.ReflTransGen (RX G X) w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.head ⟨hst.1.symm, hst.2.2, hst.2.1⟩ ih

lemma rtg_mem {X : Finset V} {u w : V} (h : Relation.ReflTransGen (RX G X) u w) (hu : u ∈ X) :
    w ∈ X := by
  induction h with
  | refl => exact hu
  | tail _ hst _ => exact hst.2.2

lemma rtg_path {X : Finset V} {u w : V} (h : Relation.ReflTransGen (RX G X) u w) (hu : u ∈ X) :
    ∃ (r : ℕ) (p : ℕ → V), p 0 = u ∧ p r = w ∧ (∀ i ≤ r, p i ∈ X) ∧
      ∀ i < r, G.Adj (p i) (p (i+1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => u, rfl, rfl, fun _ _ => hu, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | @tail c d _ hst ih =>
    obtain ⟨r, p, h0, hr, hX, hadj⟩ := ih
    refine ⟨r+1, fun i => if i ≤ r then p i else d, ?_, ?_, ?_, ?_⟩
    · simp [h0]
    · simp
    · intro i hi
      by_cases h : i ≤ r
      · simp only [h, if_true]; exact hX i h
      · simp only [h, if_false]; exact hst.2.2
    · intro i hi
      by_cases h : i + 1 ≤ r
      · simp only [h, if_true, show i ≤ r by omega]; exact hadj i (by omega)
      · have : i = r := by omega
        subst this
        simp only [le_refl, if_true, show ¬ i + 1 ≤ i by omega, if_false]
        rw [hr]; exact hst.1

def IsPathIn (X : Finset V) (x y : V) (r : ℕ) (p : ℕ → V) : Prop :=
  p 0 = x ∧ p r = y ∧ (∀ i < r, G.Adj (p i) (p (i+1))) ∧ ∀ i, 0 < i → i < r → p i ∈ X

lemma short_adj {X : Finset V} {x y : V} {r : ℕ} {p : ℕ → V} (hp : IsPathIn G X x y r p)
    {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ r) (h : G.Adj (p i) (p j)) :
    IsPathIn G X x y (r - (j - i - 1)) (fun t => if t ≤ i then p t else p (t + (j - i - 1))) := by
  obtain ⟨h0, hr, hadj, hin⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h0]
  · simp only [show ¬ r - (j - i - 1) ≤ i by omega, if_false]
    rw [show r - (j - i - 1) + (j - i - 1) = r by omega, hr]
  · intro t ht
    by_cases h1 : t + 1 ≤ i
    · simp only [h1, show t ≤ i by omega, if_true]; exact hadj t (by omega)
    · by_cases h2 : t = i
      · subst h2
        simp only [le_refl, if_true, h1, if_false]
        rw [show t + 1 + (j - t - 1) = j by omega]; exact h
      · simp only [h1, show ¬ t ≤ i by omega, if_false]
        rw [show t + 1 + (j - i - 1) = t + (j - i - 1) + 1 by omega]
        exact hadj _ (by omega)
  · intro t ht0 ht
    by_cases h1 : t ≤ i
    · simp only [h1, if_true]; exact hin t ht0 (by omega)
    · simp only [h1, if_false]; exact hin _ (by omega) (by omega)

lemma short_eq {X : Finset V} {x y : V} {r : ℕ} {p : ℕ → V} (hp : IsPathIn G X x y r p)
    {i j : ℕ} (hij : i < j) (hj : j ≤ r) (h : p i = p j) :
    IsPathIn G X x y (r - (j - i)) (fun t => if t ≤ i then p t else p (t + (j - i))) := by
  obtain ⟨h0, hr, hadj, hin⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h0]
  · by_cases hc : r - (j - i) ≤ i
    · simp only [hc, if_true]
      have : r - (j - i) = i := by omega
      rw [this, h, show j = r by omega, hr]
    · simp only [hc, if_false]
      rw [show r - (j - i) + (j - i) = r by omega, hr]
  · intro t ht
    by_cases h1 : t + 1 ≤ i
    · simp only [h1, show t ≤ i by omega, if_true]; exact hadj t (by omega)
    · by_cases h2 : t = i
      · subst h2
        simp only [le_refl, if_true, h1, if_false]
        rw [show t + 1 + (j - t) = j + 1 by omega, h]; exact hadj j (by omega)
      · simp only [h1, show ¬ t ≤ i by omega, if_false]
        rw [show t + 1 + (j - i) = t + (j - i) + 1 by omega]
        exact hadj _ (by omega)
  · intro t ht0 ht
    by_cases h1 : t ≤ i
    · simp only [h1, if_true]; exact hin t ht0 (by omega)
    · simp only [h1, if_false]; exact hin _ (by omega) (by omega)

lemma sub_val_eq {k a b : ℕ} (ha : a < k) (hb : b < k) :
    (k - b + a) % k = if b ≤ a then a - b else k - b + a := by
  split_ifs with h
  · rw [show k - b + a = (a - b) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

lemma no_cycle
    (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G))
    (k : ℕ) (hk : 4 ≤ k) (g : ℕ → V)
    (hinj : ∀ i j, i < k → j < k → g i = g j → i = j)
    (hadj : ∀ i j, i < k → j < k → (G.Adj (g i) (g j) ↔
      (j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j + 1 = k) ∨ (j = 0 ∧ i + 1 = k)))) : False := by
  have e : SimpleGraph.cycleGraph k ↪g G :=
    { toFun := fun a => g a.val
      inj' := fun a b hab => Fin.ext (hinj a.val b.val a.isLt b.isLt hab)
      map_rel_iff' := by
        intro a b
        show G.Adj (g a.val) (g b.val) ↔ _
        rw [SimpleGraph.cycleGraph_adj', Fin.val_sub, Fin.val_sub,
          sub_val_eq a.isLt b.isLt, sub_val_eq b.isLt a.isLt]
        rw [hadj a.val b.val a.isLt b.isLt]
        have := a.isLt; have := b.isLt
        split_ifs <;> omega }
  exact (hG k hk).false e

/-- vertices of `U` outside the closed neighbourhood of `b` -/
noncomputable def Xs (U : Finset V) (b : V) : Finset V := U.filter (fun z => z ≠ b ∧ ¬ G.Adj b z)

noncomputable def Cs (U : Finset V) (a b : V) : Finset V :=
  (Xs G U b).filter (fun z => Relation.ReflTransGen (RX G (Xs G U b)) a z)

noncomputable def Ss (U : Finset V) (a b : V) : Finset V :=
  U.filter (fun s => G.Adj b s ∧ ∃ c ∈ Cs G U a b, G.Adj s c)

lemma rtg_to_C {U : Finset V} {a b z : V} (_ha : a ∈ Xs G U b)
    (h : Relation.ReflTransGen (RX G (Xs G U b)) a z) :
    Relation.ReflTransGen (RX G (Cs G U a b)) a z := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d hac hst ih =>
    refine Relation.ReflTransGen.tail ih ⟨hst.1, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hst.2.1, hac⟩
    · exact Finset.mem_filter.mpr ⟨hst.2.2, Relation.ReflTransGen.tail hac hst⟩

lemma C_conn {U : Finset V} {a b x y : V} (ha : a ∈ Xs G U b) (hx : x ∈ Cs G U a b)
    (hy : y ∈ Cs G U a b) : Relation.ReflTransGen (RX G (Cs G U a b)) x y :=
  (rtg_symm G (rtg_to_C G ha (Finset.mem_filter.mp hx).2)).trans
    (rtg_to_C G ha (Finset.mem_filter.mp hy).2)

lemma S_clique
    (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G))
    {U : Finset V} {a b : V} (ha : a ∈ Xs G U b) :
    ∀ x ∈ Ss G U a b, ∀ y ∈ Ss G U a b, x ≠ y → G.Adj x y := by
  intro x hx y hy hne
  by_contra hxy
  obtain ⟨-, hbx, x', hx'C, hxx'⟩ := Finset.mem_filter.mp hx
  obtain ⟨-, hby, y', hy'C, hyy'⟩ := Finset.mem_filter.mp hy
  obtain ⟨s, q, hq0, hqs, hqC, hqadj⟩ :=
    rtg_path G (C_conn G ha hx'C hy'C) hx'C
  have hex : ∃ r, ∃ p, IsPathIn G (Cs G U a b) x y r p := by
    refine ⟨s + 2, fun i => if i = 0 then x else if i ≤ s + 1 then q (i - 1) else y,
      ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i hi
      by_cases h0 : i = 0
      · subst h0; simp [hq0, hxx']
      · by_cases h1 : i + 1 ≤ s + 1
        · simp only [h0, if_false, show i + 1 ≠ 0 by omega, h1, if_true,
            show i ≤ s + 1 by omega]
          rw [show i + 1 - 1 = i - 1 + 1 by omega]; exact hqadj _ (by omega)
        · have : i = s + 1 := by omega
          subst this
          simp only [h0, if_false, le_refl, if_true, show s + 1 + 1 ≠ 0 by omega,
            show ¬ s + 1 + 1 ≤ s + 1 by omega]
          rw [show s + 1 - 1 = s by omega, hqs]; exact hyy'.symm
    · intro i hi0 hi
      simp only [show i ≠ 0 by omega, show i ≤ s + 1 by omega, if_true, if_false]
      exact hqC _ (by omega)
  classical
  obtain ⟨r, p, hp, hmin⟩ : ∃ r p, IsPathIn G (Cs G U a b) x y r p ∧
      ∀ m, (∃ p, IsPathIn G (Cs G U a b) x y m p) → r ≤ m :=
    ⟨Nat.find hex, (Nat.find_spec hex).choose, (Nat.find_spec hex).choose_spec,
      fun m hm => Nat.find_min' hex hm⟩
  have hp' := hp
  obtain ⟨h0, hr, hadj, hin⟩ := hp'
  have hr2 : 2 ≤ r := by
    by_contra hlt
    rcases (show r = 0 ∨ r = 1 by omega) with h | h
    · apply hne; rw [← h0, ← hr, h]
    · apply hxy; rw [← h0, ← hr, h]; exact hadj 0 (by omega)
  have M1 : ∀ i j, i + 2 ≤ j → j ≤ r → ¬ G.Adj (p i) (p j) := by
    intro i j hij hj h
    have := hmin _ ⟨_, short_adj G hp hij hj h⟩
    omega
  have M2 : ∀ i j, i < j → j ≤ r → p i ≠ p j := by
    intro i j hij hj h
    have := hmin _ ⟨_, short_eq G hp hij hj h⟩
    omega
  have hinX : ∀ i, 0 < i → i < r → p i ≠ b ∧ ¬ G.Adj b (p i) := by
    intro i h1 h2
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp (hin i h1 h2)).1).2
    exact this
  have hpb : ∀ i, i ≤ r → (G.Adj (p i) b ↔ (i = 0 ∨ i = r)) := by
    intro i hi
    constructor
    · intro h
      by_contra hc
      exact (hinX i (by omega) (by omega)).2 h.symm
    · rintro (h | h)
      · subst h; rw [h0]; exact hbx.symm
      · subst h; rw [hr]; exact hby.symm
  have hpb' : ∀ i, i ≤ r → p i ≠ b := by
    intro i hi h
    rcases (show i = 0 ∨ i = r ∨ (0 < i ∧ i < r) by omega) with h' | h' | h'
    · subst h'; rw [h0] at h; subst h; exact G.irrefl hbx
    · subst h'; rw [hr] at h; subst h; exact G.irrefl hby
    · exact (hinX i h'.1 h'.2).1 h
  have hpp : ∀ i j, i ≤ r → j ≤ r → (G.Adj (p i) (p j) ↔ (j = i + 1 ∨ i = j + 1)) := by
    intro i j hi hj
    constructor
    · intro h
      by_contra hc
      rcases (show i + 2 ≤ j ∨ j + 2 ≤ i ∨ i = j by omega) with h' | h' | h'
      · exact M1 i j h' hj h
      · exact M1 j i h' hi h.symm
      · subst h'; exact G.irrefl h
    · rintro (h | h)
      · subst h; exact hadj i (by omega)
      · subst h; exact (hadj j (by omega)).symm
  apply no_cycle G hG (r + 2) (by omega) (fun i => if i ≤ r then p i else b)
  · intro i j hi hj hij
    by_cases h1 : i ≤ r <;> by_cases h2 : j ≤ r <;> simp only [h1, h2, if_true, if_false] at hij
    · by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · exact M2 i j h h2 hij
      · exact M2 j i h h1 hij.symm
    · exact absurd hij (hpb' i h1)
    · exact absurd hij.symm (hpb' j h2)
    · omega
  · intro i j hi hj
    by_cases h1 : i ≤ r <;> by_cases h2 : j ≤ r <;> simp only [h1, h2, if_true, if_false]
    · rw [hpp i j h1 h2]; omega
    · rw [hpb i h1]; omega
    · rw [G.adj_comm, hpb j h2]; omega
    · simp only [SimpleGraph.irrefl, false_iff]; omega

def Simp (U : Finset V) (v : V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y

def Dirac (U : Finset V) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y) ∨
    ∃ c ∈ U, ∃ d ∈ U, c ≠ d ∧ ¬ G.Adj c d ∧ Simp G U c ∧ Simp G U d

lemma pick {K S U : Finset V} {k0 : V} (hk0 : k0 ∈ K)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y)
    (hcl : ∀ c ∈ K, ∀ w ∈ U, G.Adj c w → w ∈ K ∨ w ∈ S)
    (hD : Dirac G (K ∪ S)) : ∃ c ∈ K, Simp G U c := by
  have transfer : ∀ c ∈ K, Simp G (K ∪ S) c → Simp G U c := by
    intro c hc hs x hx y hy hcx hcy hxy
    exact hs x (Finset.mem_union.mpr (hcl c hc x hx hcx)) y
      (Finset.mem_union.mpr (hcl c hc y hy hcy)) hcx hcy hxy
  rcases hD with hcomp | ⟨c, hc, d, hd, hcd, hnadj, hsc, hsd⟩
  · refine ⟨k0, hk0, ?_⟩
    intro x hx y hy hcx hcy hxy
    exact hcomp x (Finset.mem_union.mpr (hcl k0 hk0 x hx hcx)) y
      (Finset.mem_union.mpr (hcl k0 hk0 y hy hcy)) hxy
  · by_cases hcK : c ∈ K
    · exact ⟨c, hcK, transfer c hcK hsc⟩
    · by_cases hdK : d ∈ K
      · exact ⟨d, hdK, transfer d hdK hsd⟩
      · exfalso
        have hcS : c ∈ S := by
          rcases Finset.mem_union.mp hc with h | h
          · exact absurd h hcK
          · exact h
        have hdS : d ∈ S := by
          rcases Finset.mem_union.mp hd with h | h
          · exact absurd h hdK
          · exact h
        exact hnadj (hS c hcS d hdS hcd)

noncomputable def Ds (U : Finset V) (a b : V) : Finset V :=
  (U \ Ss G U a b).filter (fun z => Relation.ReflTransGen (RX G (U \ Ss G U a b)) b z)

lemma dirac (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G)) (U : Finset V) :
    Dirac G U := by
  induction U using Finset.strongInduction with
  | H U ih =>
  by_cases hcomp : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y
  · exact Or.inl hcomp
  right
  push Not at hcomp
  obtain ⟨a, haU, b, hbU, hab, hnab⟩ := hcomp
  have haX : a ∈ Xs G U b := Finset.mem_filter.mpr ⟨haU, hab, fun h => hnab h.symm⟩
  have haC : a ∈ Cs G U a b := Finset.mem_filter.mpr ⟨haX, Relation.ReflTransGen.refl⟩
  have hXU : Xs G U b ⊆ U := Finset.filter_subset _ _
  have hCX : Cs G U a b ⊆ Xs G U b := Finset.filter_subset _ _
  have hSU : Ss G U a b ⊆ U := Finset.filter_subset _ _
  have hDU : Ds G U a b ⊆ U := fun z hz =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
  have hbD : b ∈ Ds G U a b := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbU, ?_⟩, Relation.ReflTransGen.refl⟩
    intro h; exact G.irrefl (Finset.mem_filter.mp h).2.1
  have hbC : b ∉ Cs G U a b := fun h => (Finset.mem_filter.mp (hCX h)).2.1 rfl
  have hS := S_clique G hG haX
  -- closure of C
  have hclC : ∀ c ∈ Cs G U a b, ∀ w ∈ U, G.Adj c w → w ∈ Cs G U a b ∨ w ∈ Ss G U a b := by
    intro c hc w hw hcw
    have hcX := hCX hc
    by_cases hwX : w ∈ Xs G U b
    · left
      exact Finset.mem_filter.mpr ⟨hwX,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp hc).2 ⟨hcw, hcX, hwX⟩⟩
    · right
      have hwb : w ≠ b := by
        rintro rfl; exact (Finset.mem_filter.mp hcX).2.2 hcw.symm
      have hbw : G.Adj b w := by
        by_contra h; exact hwX (Finset.mem_filter.mpr ⟨hw, hwb, h⟩)
      exact Finset.mem_filter.mpr ⟨hw, hbw, c, hc, hcw.symm⟩
  -- D avoids C
  have hDC : ∀ z ∈ Ds G U a b, z ∉ Cs G U a b := by
    intro z hz
    have hr := (Finset.mem_filter.mp hz).2
    induction hr with
    | refl => exact hbC
    | @tail c d _ hst ih =>
      intro hdC
      apply ih
      · exact Finset.mem_filter.mpr ⟨hst.2.1, by assumption⟩
      · rcases hclC d hdC c (Finset.mem_sdiff.mp hst.2.1).1 hst.1.symm with h | h
        · exact h
        · exact absurd h (Finset.mem_sdiff.mp hst.2.1).2
  have hclD : ∀ d ∈ Ds G U a b, ∀ w ∈ U, G.Adj d w → w ∈ Ds G U a b ∨ w ∈ Ss G U a b := by
    intro d hd w hw hdw
    by_cases hwS : w ∈ Ss G U a b
    · exact Or.inr hwS
    · left
      have hdY := (Finset.mem_filter.mp hd).1
      have hwY : w ∈ U \ Ss G U a b := Finset.mem_sdiff.mpr ⟨hw, hwS⟩
      exact Finset.mem_filter.mpr ⟨hwY,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp hd).2 ⟨hdw, hdY, hwY⟩⟩
  have hDS : ∀ z ∈ Ds G U a b, z ∉ Ss G U a b := fun z hz =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
  have hlt1 : Cs G U a b ∪ Ss G U a b ⊂ U := by
    rw [Finset.ssubset_iff_of_subset (Finset.union_subset (hCX.trans hXU) hSU)]
    refine ⟨b, hbU, ?_⟩
    rw [Finset.mem_union]; rintro (h | h)
    · exact hbC h
    · exact G.irrefl (Finset.mem_filter.mp h).2.1
  have hlt2 : Ds G U a b ∪ Ss G U a b ⊂ U := by
    rw [Finset.ssubset_iff_of_subset (Finset.union_subset hDU hSU)]
    refine ⟨a, haU, ?_⟩
    rw [Finset.mem_union]; rintro (h | h)
    · exact hDC a h haC
    · exact hnab (Finset.mem_filter.mp h).2.1.symm
  obtain ⟨c, hc, hsc⟩ := pick G haC hS hclC (ih _ hlt1)
  obtain ⟨d, hd, hsd⟩ := pick G hbD hS hclD (ih _ hlt2)
  refine ⟨c, hXU (hCX hc), d, hDU hd, ?_, ?_, hsc, hsd⟩
  · rintro rfl; exact hDC c hd hc
  · intro h
    rcases hclC c hc d (hDU hd) h with h' | h'
    · exact hDC d hd h'
    · exact hDS d hd h'

def Cl (K : Finset V) : Prop := ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y

def Bags (U : Finset V) : Prop := ∃ (L : ℕ) (bag : ℕ → Finset V),
  (∀ i < L, bag i ⊆ U) ∧ (∀ i < L, (bag i).Nonempty) ∧ (∀ i < L, Cl G (bag i)) ∧
  (∀ K ⊆ U, K.Nonempty → Cl G K → ∃ i < L, K ⊆ bag i) ∧
  (∀ i < L, ∀ j < L, i ≠ j → ¬ bag i ⊆ bag j) ∧
  (∀ i < L, 0 < i → ∃ j < i, ∀ k < i, bag i ∩ bag k ⊆ bag j)

lemma simp_exists (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G))
    {U : Finset V} (hU : U.Nonempty) : ∃ v ∈ U, Simp G U v := by
  rcases dirac G hG U with h | ⟨c, hc, _, _, _, _, hsc, _⟩
  · obtain ⟨v, hv⟩ := hU
    exact ⟨v, hv, fun x hx y hy _ _ hxy => h x hx y hy hxy⟩
  · exact ⟨c, hc, hsc⟩

lemma bags (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G)) (U : Finset V) :
    Bags G U := by
  induction U using Finset.strongInduction with
  | H U ih =>
  rcases U.eq_empty_or_nonempty with hU | hU
  · subst hU
    refine ⟨0, fun _ => ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intros; omega)
    intro K hK hKne
    exact absurd (Finset.subset_empty.mp hK) hKne.ne_empty
  obtain ⟨v, hvU, hsv⟩ := simp_exists G hG hU
  obtain ⟨L, bag, hsub, hne, hcl, hcov, hinc, hrip⟩ := ih (U.erase v) (Finset.erase_ssubset hvU)
  let N := (U.erase v).filter (fun z => G.Adj v z)
  have hvb : ∀ i < L, v ∉ bag i := fun i hi h => (Finset.mem_erase.mp (hsub i hi h)).1 rfl
  have hNU : N ⊆ U.erase v := Finset.filter_subset _ _
  have hvN : v ∉ N := fun h => (Finset.mem_erase.mp (hNU h)).1 rfl
  have hclN : Cl G (insert v N) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact absurd rfl hxy
      · exact (Finset.mem_filter.mp hy).2
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (Finset.mem_filter.mp hx).2.symm
      · exact hsv x (Finset.mem_erase.mp (hNU hx)).2 y (Finset.mem_erase.mp (hNU hy)).2
          (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
  have hKv : ∀ K ⊆ U, Cl G K → v ∈ K → K ⊆ insert v N := by
    intro K hK hKc hvK z hz
    by_cases hzv : z = v
    · rw [hzv]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hzv, hK hz⟩, hKc v hvK z hz (Ne.symm hzv)⟩)
  have hKnv : ∀ K ⊆ U, K.Nonempty → Cl G K → v ∉ K → ∃ i < L, K ⊆ bag i := by
    intro K hK hKne hKc hvK
    exact hcov K (fun z hz => Finset.mem_erase.mpr ⟨fun h => hvK (h ▸ hz), hK hz⟩) hKne hKc
  by_cases hA : ∃ j < L, bag j = N
  · obtain ⟨j, hjL, hjN⟩ := hA
    refine ⟨L, fun i => if i = j then insert v (bag i) else bag i, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
    · intro i hi
      split_ifs
      · exact Finset.insert_subset hvU ((hsub i hi).trans (Finset.erase_subset _ _))
      · exact (hsub i hi).trans (Finset.erase_subset _ _)
    · intro i hi
      split_ifs
      · exact Finset.insert_nonempty _ _
      · exact hne i hi
    · intro i hi
      split_ifs with h
      · subst h; rw [hjN]; exact hclN
      · exact hcl i hi
    · intro K hK hKne hKc
      by_cases hvK : v ∈ K
      · refine ⟨j, hjL, ?_⟩
        simp only [if_true]; rw [hjN]; exact hKv K hK hKc hvK
      · obtain ⟨i, hi, hKi⟩ := hKnv K hK hKne hKc hvK
        refine ⟨i, hi, ?_⟩
        split_ifs
        · exact hKi.trans (Finset.subset_insert _ _)
        · exact hKi
    · intro i hi k hk hik
      have hb : ∀ t < L, bag t ⊆ (if t = j then insert v (bag t) else bag t) := by
        intro t _; split_ifs
        · exact Finset.subset_insert _ _
        · exact le_refl _
      by_cases hij : i = j
      · subst hij
        simp only [if_true, show k ≠ i from Ne.symm hik, if_false]
        intro h; exact hvb k hk (h (Finset.mem_insert_self _ _))
      · simp only [hij, if_false]
        intro h
        by_cases hkj : k = j
        · subst hkj
          simp only [if_true] at h
          apply hinc i hi k hk hik
          intro z hz
          rcases Finset.mem_insert.mp (h hz) with rfl | h'
          · exact absurd hz (hvb i hi)
          · exact h'
        · simp only [hkj, if_false] at h
          exact hinc i hi k hk hik h
    · intro i hi hi0
      obtain ⟨j', hj', hrip'⟩ := hrip i hi hi0
      refine ⟨j', hj', ?_⟩
      intro k hk z hz
      have hz' : z ∈ bag i ∩ bag k := by
        rcases Finset.mem_inter.mp hz with ⟨h1, h2⟩
        have h1' : z ∈ bag i ∨ z = v := by
          split_ifs at h1
          · rcases Finset.mem_insert.mp h1 with h | h
            · exact Or.inr h
            · exact Or.inl h
          · exact Or.inl h1
        have h2' : z ∈ bag k ∨ z = v := by
          split_ifs at h2
          · rcases Finset.mem_insert.mp h2 with h | h
            · exact Or.inr h
            · exact Or.inl h
          · exact Or.inl h2
        rcases h1' with h1' | rfl
        · rcases h2' with h2' | rfl
          · exact Finset.mem_inter.mpr ⟨h1', h2'⟩
          · exact absurd h1' (hvb i hi)
        · exfalso
          have hki : k ≠ i := by omega
          by_cases hij : i = j
          · subst hij
            simp only [hki, if_false] at h2
            exact hvb k (by omega) h2
          · simp only [hij, if_false] at h1
            exact hvb i hi h1
      have := hrip' k hk hz'
      split_ifs
      · exact Finset.mem_insert_of_mem this
      · exact this
  · push Not at hA
    refine ⟨L + 1, fun i => if i = L then insert v N else bag i, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
    · intro i hi
      split_ifs
      · exact Finset.insert_subset hvU (hNU.trans (Finset.erase_subset _ _))
      · exact (hsub i (by omega)).trans (Finset.erase_subset _ _)
    · intro i hi
      split_ifs
      · exact Finset.insert_nonempty _ _
      · exact hne i (by omega)
    · intro i hi
      split_ifs
      · exact hclN
      · exact hcl i (by omega)
    · intro K hK hKne hKc
      by_cases hvK : v ∈ K
      · exact ⟨L, by omega, by simp only [if_true]; exact hKv K hK hKc hvK⟩
      · obtain ⟨i, hi, hKi⟩ := hKnv K hK hKne hKc hvK
        exact ⟨i, by omega, by simp only [show i ≠ L by omega, if_false]; exact hKi⟩
    · intro i hi k hk hik
      by_cases hiL : i = L
      · subst hiL
        simp only [if_true, show k ≠ i by omega, if_false]
        intro h; exact hvb k (by omega) (h (Finset.mem_insert_self _ _))
      · simp only [hiL, if_false]
        by_cases hkL : k = L
        · subst hkL
          simp only [if_true]
          intro h
          have hiN : bag i ⊆ N := by
            intro z hz
            rcases Finset.mem_insert.mp (h hz) with rfl | h'
            · exact absurd hz (hvb i (by omega))
            · exact h'
          obtain ⟨z, hz⟩ := hne i (by omega)
          obtain ⟨j', hj', hNj⟩ := hcov N (hNU) ⟨z, hiN hz⟩ (fun x hx y hy hxy =>
            hclN x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
          by_cases hij' : i = j'
          · subst hij'
            exact hA i hj' (Finset.Subset.antisymm hiN hNj)
          · exact hinc i (by omega) j' hj' hij' (hiN.trans hNj)
        · simp only [hkL, if_false]
          exact hinc i (by omega) k (by omega) hik
    · intro i hi hi0
      by_cases hiL : i = L
      · subst hiL
        rcases N.eq_empty_or_nonempty with hN0 | hN0
        · refine ⟨0, hi0, ?_⟩
          intro k hk z hz
          simp only [if_true, show k ≠ i by omega, if_false, hN0] at hz
          rcases Finset.mem_inter.mp hz with ⟨h1, h2⟩
          have hzv : z = v := by simpa using h1
          rw [hzv] at h2
          exact absurd h2 (hvb k (by omega))
        · obtain ⟨j', hj', hNj⟩ := hcov N (hNU) hN0 (fun x hx y hy hxy =>
            hclN x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
          refine ⟨j', hj', ?_⟩
          intro k hk z hz
          simp only [if_true, show k ≠ i by omega, show j' ≠ i by omega, if_false] at hz ⊢
          rcases Finset.mem_inter.mp hz with ⟨h1, h2⟩
          rcases Finset.mem_insert.mp h1 with rfl | h1
          · exact absurd h2 (hvb k (by omega))
          · exact hNj h1
      · obtain ⟨j', hj', hrip'⟩ := hrip i (by omega) hi0
        refine ⟨j', hj', ?_⟩
        intro k hk
        simp only [hiL, show k ≠ L by omega, show j' ≠ L by omega, if_false]
        exact hrip' k hk

theorem final {n : ℕ} (G : SimpleGraph (Fin n)) (hne : G ≠ ⊤)
    (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G)) :
    ∃ (m : ℕ) (bag : Fin (m+2) → Finset (Fin n)),
    (∀ i, G.IsClique (bag i : Set (Fin n))) ∧
    (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i) ∧
    (∀ x, ∃ i, x ∈ bag i) ∧
    (∀ i j, i ≠ j → ¬bag i ⊆ bag j) ∧
    (∀ i, 0 < i.val → ∃ j, j < i ∧ ∀ k, k < i → bag i ∩ bag k ⊆ bag j) := by
  obtain ⟨L, bag, -, -, hcl, hcov, hinc, hrip⟩ := bags G hG Finset.univ
  have hxy : ∃ x y, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra h
    push Not at h
    apply hne
    ext x y
    simp only [SimpleGraph.top_adj]
    exact ⟨fun h' => G.ne_of_adj h', h x y⟩
  have hsing : ∀ x : Fin n, ∃ i < L, x ∈ bag i := by
    intro x
    obtain ⟨i, hi, h⟩ := hcov {x} (Finset.subset_univ _) (Finset.singleton_nonempty _)
      (by intro a ha b hb hab; rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
          exact absurd rfl hab)
    exact ⟨i, hi, h (Finset.mem_singleton_self _)⟩
  have hL : 2 ≤ L := by
    obtain ⟨x, y, hxy, hnadj⟩ := hxy
    obtain ⟨i, hi, hxi⟩ := hsing x
    obtain ⟨j, hj, hyj⟩ := hsing y
    by_contra h
    have : i = j := by omega
    subst this
    exact hnadj (hcl i hi x hxi y hyj hxy)
  refine ⟨L - 2, fun i => bag i.val, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx y hy hxy
    exact hcl i.val (by omega) x hx y hy hxy
  · intro x y hadj
    obtain ⟨i, hi, h⟩ := hcov {x, y} (Finset.subset_univ _) (Finset.insert_nonempty _ _) (by
      intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hab)
    exact ⟨⟨i, by omega⟩, h (by simp), h (by simp)⟩
  · intro x
    obtain ⟨i, hi, h⟩ := hsing x
    exact ⟨⟨i, by omega⟩, h⟩
  · intro i j hij
    exact hinc i.val (by omega) j.val (by omega) (fun h => hij (Fin.ext h))
  · intro i hi
    obtain ⟨j, hj, h⟩ := hrip i.val (by omega) hi
    refine ⟨⟨j, by omega⟩, Fin.mk_lt_of_lt_val hj, ?_⟩
    intro k hk z hz
    have h2 := @h k.val hk z
    simp only [Finset.mem_inter] at h2 hz
    exact h2 hz

end ChordalAux

theorem Tough.H2 : Tough.CliqueOrdering := by
  intro n G hne hch
  exact ChordalAux.final G hne hch

open Finset
namespace Tough

namespace Frame
variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V] (T : Frame I V)

/-- The excluded leaf contains a vertex in no other maximal clique. -/
theorem root_private (hanti : ∀ i j, i ≠ j → ¬ T.bag i ⊆ T.bag j)
    {q : I} (hq : q ≠ T.root) (hdown : T.down q = univ.erase T.root) :
    ∃ x ∈ T.bag T.root, ∀ i, x ∈ T.bag i → i = T.root := by
  obtain ⟨x, hx, hnot⟩ := Finset.not_subset.mp (hanti _ _ hq.symm)
  refine ⟨x, hx, ?_⟩
  intro i hi
  by_contra hn
  have hin : i ∈ T.down q := by rw [hdown]; simp [hn]
  have hout : T.root ∉ T.down q := by rw [hdown]; simp
  exact hnot (T.crossing hin hout hi hx).1

/-- If the other leaf bags avoid the excluded leaf, its incident branch
has no separator vertex labelled by a leaf below it. -/
theorem zero_root_child {q : I} (hq : q ≠ T.root) (hdown : T.down q = univ.erase T.root)
    (hdis : ∀ i, i ≠ T.root → T.Leaf i → Disjoint (T.bag i) (T.bag T.root)) :
    T.a q = 0 := by
  have heq : T.par q = T.root := by
    have h := T.par_out hq
    simpa [hdown] using h
  rw [a, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hsep, hlab⟩ := mem_inter.mp hx
  have hr := (mem_inter.mp hsep).2
  rw [heq] at hr
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hlab
  obtain ⟨hin, hleaf⟩ := mem_filter.mp hi
  rw [hdown] at hin
  exact disjoint_left.mp (hdis i (mem_erase.mp hin).1 hleaf) hxi hr

end Frame

namespace CliqueTree

/-! ## Trees from running-intersection orderings

First join each noninitial bag to its earlier witness. The downward
regions consist of indices reaching a given one by iteration. To prove
that the bags containing a given vertex stay connected, replace the
larger of the two indices by its parent until reaching the separating
edge. Finally reverse the edges on the path to the last bag. -/

section Order
variable {m : ℕ}


def below (f : Fin (m + 2) → Fin (m + 2)) (p i : Fin (m + 2)) : Prop := ∃ k : ℕ, f^[k] i = p

variable {f : Fin (m + 2) → Fin (m + 2)} {p q i : Fin (m + 2)}

lemma below_refl (f : Fin (m + 2) → Fin (m + 2)) (i : Fin (m + 2)) : below f i i := ⟨0, rfl⟩

lemma below_par (f : Fin (m + 2) → Fin (m + 2)) (i : Fin (m + 2)) : below f (f i) i := ⟨1, rfl⟩

lemma below_trans (hpq : below f p q) (hqi : below f q i) : below f p i := by
  obtain ⟨a, ha⟩ := hpq
  obtain ⟨b, hb⟩ := hqi
  exact ⟨a + b, by rw [Function.iterate_add_apply, hb, ha]⟩

lemma below_step (hpi : below f p i) (hne : i ≠ p) : below f p (f i) := by
  obtain ⟨k, hk⟩ := hpi
  cases k with
  | zero => exact False.elim (hne hk)
  | succ k => exact ⟨k, by rw [← Function.iterate_succ_apply]; exact hk⟩

lemma below_chain (hpi : below f p i) (hqi : below f q i) : below f p q ∨ below f q p := by
  obtain ⟨a, ha⟩ := hpi
  obtain ⟨b, hb⟩ := hqi
  rcases le_total b a with h | h
  · left
    exact ⟨a - b, by rw [← hb, ← Function.iterate_add_apply, Nat.sub_add_cancel h, ha]⟩
  · right
    exact ⟨b - a, by rw [← ha, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hb]⟩

lemma below_le (hf : ∀ i : Fin (m + 2), f i ≤ i) (h : below f p i) : p ≤ i := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (hf _).trans ih

lemma below_top (hf : ∀ i : Fin (m + 2), i ≠ 0 → f i < i) (i : Fin (m + 2)) : below f 0 i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases h : i = 0
    · subst i; exact below_refl _ _
    exact below_trans (ih (f i) (hf i h)) (below_par _ _)

variable {V : Type} [DecidableEq V] (bag : Fin (m + 2) → Finset V)

lemma crossing (hf : ∀ i : Fin (m + 2), i ≠ 0 → f i < i)
    (hrip : ∀ i j : Fin (m + 2), j < i → bag i ∩ bag j ⊆ bag (f i))
    {p i j : Fin (m + 2)} {w : V} (hi : below f p i) (hj : ¬below f p j)
    (hwi : w ∈ bag i) (hwj : w ∈ bag j) : w ∈ bag p ∧ w ∈ bag (f p) := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have hw := hrip j i hij (mem_inter.mpr ⟨hwj, hwi⟩)
    have hlt := hf j (ne_of_gt ((Fin.zero_le i).trans_lt hij))
    exact crossing hf hrip hi (fun h => hj (below_trans h (below_par f j))) hwi hw
  · subst j; exact False.elim (hj hi)
  · have hw := hrip i j hij (mem_inter.mpr ⟨hwi, hwj⟩)
    by_cases heq : i = p
    · subst i; exact ⟨hwi, hw⟩
    have hlt := hf i (ne_of_gt ((Fin.zero_le j).trans_lt hij))
    exact crossing hf hrip (below_step hi heq) hj hw hwj
termination_by i.val + j.val
decreasing_by all_goals omega

noncomputable def descendants (f : Fin (m + 2) → Fin (m + 2)) (p : Fin (m + 2)) : Finset (Fin (m + 2)) :=
  open Classical in univ.filter (below f p)

lemma mem_desc {i p : Fin (m + 2)} : i ∈ descendants f p ↔ below f p i := by
  classical
  simp [descendants]

noncomputable def initial (f : Fin (m + 2) → Fin (m + 2)) (hle : ∀ i, f i ≤ i)
    (hf : ∀ i, i ≠ 0 → f i < i)
    (hrip : ∀ i j, j < i → bag i ∩ bag j ⊆ bag (f i))
    (hanti : ∀ i j, i ≠ j → ¬bag i ⊆ bag j) : Frame (Fin (m + 2)) V where
  root := 0
  par := f
  down := descendants f
  bag := bag
  top := by ext i; simp [mem_desc, below_top hf]
  self i := mem_desc.mpr (below_refl f i)
  trans := by
    intro p q h i hi
    exact mem_desc.mpr (below_trans (mem_desc.mp h) (mem_desc.mp hi))
  anti := by
    intro p q hp hq
    exact le_antisymm (below_le hle (mem_desc.mp hp)) (below_le hle (mem_desc.mp hq))
  chain := by
    intro i p q hp hq
    rw [mem_desc, mem_desc]
    exact below_chain (mem_desc.mp hq) (mem_desc.mp hp)
  par_mem := by intro q _; exact mem_desc.mpr (below_par f q)
  par_out := by
    intro q hq h
    exact (not_le_of_gt (hf q hq)) (below_le hle (mem_desc.mp h))
  step := by intro p q hp hq; exact mem_desc.mpr (below_step (mem_desc.mp hp) hq)
  crossing := by
    intro p i j w hi hj hwi hwj
    exact crossing bag hf hrip (mem_desc.mp hi) (fun h => hj (mem_desc.mpr h)) hwi hwj
  fresh := by intro i hi; exact Finset.not_subset.mp (hanti i (f i) (hf i hi).ne')

end Order

section Move
variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
    (T : Frame I V) (c : I)

/-- Moving the root across one edge changes only the two endpoint regions. -/
def moved (p : I) : Finset I :=
  if p = c then univ else if p = T.root then univ \ T.down c else T.down p

def parent (q : I) : I := if q = T.root then c else T.par q

lemma mv_c : moved T c c = univ := if_pos rfl

lemma mv_r (hc : c ≠ T.root) : moved T c T.root = univ \ T.down c := by
  simp [moved, hc.symm]

lemma mv_old {p : I} (hp : p ≠ T.root) (hn : p ≠ c) : moved T c p = T.down p := by
  simp [moved, hp, hn]

lemma root_not_in {p : I} (hp : p ≠ T.root) : T.root ∉ T.down p := by
  intro h
  exact hp (T.anti h (by rw [T.top]; exact mem_univ _))

lemma child_not_in (hpar : T.par c = T.root) {p : I} (hp : p ≠ T.root) (hn : p ≠ c) :
    c ∉ T.down p := by
  intro h
  exact root_not_in T hp (hpar ▸ T.step h hn.symm)

lemma mv_self (hc : c ≠ T.root) (p : I) : p ∈ moved T c p := by
  by_cases h : p = c
  · subst p; rw [mv_c]; exact mem_univ _
  by_cases hr : p = T.root
  · subst p; rw [mv_r T c hc]; exact mem_sdiff.mpr ⟨mem_univ _, root_not_in T hc⟩
  rw [mv_old T c hr h]
  exact T.self p

lemma mv_trans (hc : c ≠ T.root) (hpar : T.par c = T.root) {p q : I}
    (h : q ∈ moved T c p) : moved T c q ⊆ moved T c p := by
  by_cases hpc : p = c
  · subst p; rw [mv_c]; exact subset_univ _
  by_cases hpr : p = T.root
  · subst p
    rw [mv_r T c hc] at h ⊢
    have hqc : q ≠ c := fun e => (mem_sdiff.mp h).2 (e.symm ▸ T.self c)
    by_cases hqr : q = T.root
    · subst q; rw [mv_r T c hc]
    rw [mv_old T c hqr hqc]
    intro i hi
    refine mem_sdiff.mpr ⟨mem_univ _, fun hic => ?_⟩
    exact (T.chain hi hic).elim (mem_sdiff.mp h).2 (child_not_in T c hpar hqr hqc)
  rw [mv_old T c hpr hpc] at h ⊢
  have hqr : q ≠ T.root := fun e => root_not_in T hpr (e ▸ h)
  have hqc : q ≠ c := fun e => child_not_in T c hpar hpr hpc (e ▸ h)
  rw [mv_old T c hqr hqc]
  exact T.trans h

lemma mv_child_not_in (hc : c ≠ T.root) (hpar : T.par c = T.root) {p : I} (hpc : p ≠ c) :
    c ∉ moved T c p := by
  by_cases hpr : p = T.root
  · subst p; rw [mv_r T c hc]; exact fun h => (mem_sdiff.mp h).2 (T.self c)
  rw [mv_old T c hpr hpc]
  exact child_not_in T c hpar hpr hpc

lemma mv_anti (hc : c ≠ T.root) (hpar : T.par c = T.root) {p q : I}
    (h : q ∈ moved T c p) (h' : p ∈ moved T c q) : p = q := by
  by_cases hpc : p = c
  · subst p; exact (Classical.byContradiction fun hqc => mv_child_not_in T c hc hpar hqc h').symm
  by_cases hqc : q = c
  · subst q; exact False.elim (mv_child_not_in T c hc hpar hpc h)
  by_cases hpr : p = T.root
  · subst p
    by_contra hqr
    rw [mv_old T c (Ne.symm hqr) hqc] at h'
    exact root_not_in T (Ne.symm hqr) h'
  rw [mv_old T c hpr hpc] at h
  have hqr : q ≠ T.root := fun e => root_not_in T hpr (e ▸ h)
  rw [mv_old T c hqr hqc] at h'
  exact T.anti h h'

lemma mv_chain (hc : c ≠ T.root) {i p q : I}
    (hp : i ∈ moved T c p) (hq : i ∈ moved T c q) :
    p ∈ moved T c q ∨ q ∈ moved T c p := by
  by_cases hpc : p = c
  · subst p; right; rw [mv_c]; exact mem_univ _
  by_cases hqc : q = c
  · subst q; left; rw [mv_c]; exact mem_univ _
  by_cases hpr : p = T.root
  · subst p
    by_cases hqr : q = T.root
    · subst q; exact .inl (mv_self T c hc _)
    rw [mv_old T c hqr hqc] at hq
    rw [mv_r T c hc] at hp ⊢
    exact .inr (mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp hp).2 (T.trans h hq)⟩)
  rw [mv_old T c hpr hpc] at hp ⊢
  by_cases hqr : q = T.root
  · subst q
    rw [mv_r T c hc] at hq ⊢
    exact .inl (mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp hq).2 (T.trans h hp)⟩)
  rw [mv_old T c hqr hqc] at hq ⊢
  exact T.chain hp hq

lemma mv_par_mem (hc : c ≠ T.root) {q : I} (hqc : q ≠ c) :
    q ∈ moved T c (parent T c q) := by
  by_cases hqr : q = T.root
  · rw [parent, if_pos hqr, mv_c]; exact mem_univ _
  rw [parent, if_neg hqr]
  by_cases hpc : T.par q = c
  · rw [hpc, mv_c]; exact mem_univ _
  by_cases hpr : T.par q = T.root
  · rw [hpr, mv_r T c hc]
    refine mem_sdiff.mpr ⟨mem_univ _, fun h => root_not_in T hc ?_⟩
    exact hpr ▸ T.step h hqc
  rw [mv_old T c hpr hpc]
  exact T.par_mem hqr

lemma mv_par_out (hc : c ≠ T.root) {q : I} (hqc : q ≠ c) :
    parent T c q ∉ moved T c q := by
  by_cases hqr : q = T.root
  · subst q
    rw [parent, if_pos rfl, mv_r T c hc]
    exact fun h => (mem_sdiff.mp h).2 (T.self c)
  rw [parent, if_neg hqr, mv_old T c hqr hqc]
  exact T.par_out hqr

lemma mv_step (hc : c ≠ T.root) {p q : I} (hp : q ∈ moved T c p) (hne : q ≠ p) :
    parent T c q ∈ moved T c p := by
  by_cases hpc : p = c
  · subst p; rw [mv_c]; exact mem_univ _
  by_cases hpr : p = T.root
  · subst p
    rw [mv_r T c hc] at hp ⊢
    rw [parent, if_neg hne]
    exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp hp).2 (T.trans h (T.par_mem hne))⟩
  rw [mv_old T c hpr hpc] at hp ⊢
  have hqr : q ≠ T.root := fun e => root_not_in T hpr (e ▸ hp)
  rw [parent, if_neg hqr]
  exact T.step hp hne

def move (hc : c ≠ T.root) (hpar : T.par c = T.root)
    (hanti : ∀ i j, i ≠ j → ¬ T.bag i ⊆ T.bag j) : Frame I V where
  root := c
  par := parent T c
  down := moved T c
  bag := T.bag
  top := mv_c T c
  self := mv_self T c hc
  trans := mv_trans T c hc hpar
  anti := mv_anti T c hc hpar
  chain := mv_chain T c hc
  par_mem := mv_par_mem T c hc
  par_out := mv_par_out T c hc
  step := mv_step T c hc
  crossing := by
    intro p i j w hi hj hwi hwj
    by_cases hpc : p = c
    · subst p; rw [mv_c] at hj; exact False.elim (hj (mem_univ _))
    by_cases hpr : p = T.root
    · subst p
      rw [mv_r T c hc] at hi hj
      have hj' : j ∈ T.down c := by simpa using hj
      have hh := T.crossing hj' (mem_sdiff.mp hi).2 hwj hwi
      rw [parent, if_pos rfl, ← hpar]
      exact hh.symm
    rw [mv_old T c hpr hpc] at hi hj
    rw [parent, if_neg hpr]
    exact T.crossing hi hj hwi hwj
  fresh := by
    intro p hpc
    by_cases hpr : p = T.root
    · rw [parent, if_pos hpr]; exact Finset.not_subset.mp (hanti _ _ hpc)
    rw [parent, if_neg hpr]
    exact T.fresh hpr

end Move

section RootAtLast
variable {m : ℕ} {V : Type} [DecidableEq V]

lemma reroot (T : Frame (Fin (m + 2)) V)
    (hanti : ∀ i j, i ≠ j → ¬ T.bag i ⊆ T.bag j)
    (hdec : ∀ i, i ≠ T.root → T.par i < i) (p : Fin (m + 2)) :
    ∃ S : Frame (Fin (m + 2)) V, S.bag = T.bag ∧ S.root = p ∧
      ∀ i, p < i → S.down i = T.down i ∧ S.par i = T.par i := by
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    by_cases hp : p = T.root
    · exact ⟨T, rfl, hp.symm, fun _ _ => ⟨rfl, rfl⟩⟩
    have hlt := hdec p hp
    obtain ⟨S, hbag, hroot, hsame⟩ := ih (T.par p) hlt
    have hpr : p ≠ S.root := hroot.symm ▸ hlt.ne'
    have hpar : S.par p = S.root := (hsame p hlt).2.trans hroot.symm
    have hanti' : ∀ i j, i ≠ j → ¬ S.bag i ⊆ S.bag j := by rw [hbag]; exact hanti
    refine ⟨move S p hpr hpar hanti', hbag, rfl, ?_⟩
    intro i hi
    have hir : i ≠ S.root := by rw [hroot]; exact (hlt.trans hi).ne'
    exact ⟨(mv_old S p hir hi.ne').trans (hsame i (hlt.trans hi)).1,
      (show parent S p i = S.par i from if_neg hir).trans (hsame i (hlt.trans hi)).2⟩

theorem frame_from_order (bag : Fin (m + 2) → Finset V)
    (hanti : ∀ i j, i ≠ j → ¬ bag i ⊆ bag j)
    (hrip : ∀ i, 0 < i.val → ∃ j, j < i ∧ ∀ k, k < i → bag i ∩ bag k ⊆ bag j) :
    ∃ T : Frame (Fin (m + 2)) V, T.bag = bag ∧
      ∃ q : Fin (m + 2), q ≠ T.root ∧ T.down q = univ.erase T.root := by
  have hsel (i : Fin (m + 2)) : ∃ j, j ≤ i ∧ (i ≠ 0 → j < i) ∧
      ∀ k, k < i → bag i ∩ bag k ⊆ bag j := by
    by_cases h : i = 0
    · exact ⟨i, le_rfl, fun hn => (hn h).elim, fun _ _ => inter_subset_left⟩
    have hi : 0 < i.val := Nat.pos_of_ne_zero fun hi => h (Fin.ext hi)
    obtain ⟨j, hj, hj'⟩ := hrip i hi
    exact ⟨j, hj.le, fun _ => hj, hj'⟩
  choose f hle hf h using hsel
  let T := initial bag f hle hf h hanti
  let r : Fin (m + 2) := Fin.last (m + 1)
  have hr : r ≠ 0 := by
    intro heq
    have hh := congrArg Fin.val heq
    simp [r] at hh
  have hleaf : T.down r = {r} := by
    ext i
    rw [mem_singleton]
    constructor
    · intro hi
      exact le_antisymm (Fin.le_last i) (below_le hle (mem_desc.mp hi))
    · rintro rfl; exact T.self _
  obtain ⟨S, hbag, hroot, hsame⟩ := reroot T hanti hf (f r)
  have hsr : r ≠ S.root := by rw [hroot]; exact (hf r hr).ne'
  have hpar : S.par r = S.root := (hsame r (hf r hr)).2.trans hroot.symm
  have hanti' : ∀ i j, i ≠ j → ¬ S.bag i ⊆ S.bag j := by rw [hbag]; exact hanti
  refine ⟨move S r hsr hpar hanti', hbag, S.root, hsr.symm, ?_⟩
  change moved S r S.root = univ.erase r
  rw [mv_r S r hsr, (hsame r (hf r hr)).1, hleaf, sdiff_singleton_eq_erase]

end RootAtLast
end CliqueTree

open OMA.S_arxiv_2603_05100 in
theorem clique_tree (h2 : Tough.CliqueOrdering) (n : ℕ)
    (G : SimpleGraph (Fin n)) (hne : G ≠ ⊤) (hch : Chordal G) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (T : Frame I (Fin n)),
      (∀ i, G.IsClique (T.bag i : Set (Fin n))) ∧
      (∀ x y, G.Adj x y → ∃ i, x ∈ T.bag i ∧ y ∈ T.bag i) ∧
      (∀ x, ∃ i, x ∈ T.bag i) ∧
      (∀ i j, i ≠ j → ¬ T.bag i ⊆ T.bag j) ∧
      ∃ q0 : I, q0 ≠ T.root ∧ T.down q0 = univ.erase T.root := by
  obtain ⟨m, bag, hcl, he, hv, hanti, hrip⟩ := h2 n G hne hch
  obtain ⟨T, hbag, hq⟩ := CliqueTree.frame_from_order bag hanti hrip
  refine ⟨Fin (m + 2), inferInstance, inferInstance, T, ?_, ?_, ?_, ?_, hq⟩
  · rw [hbag]; exact hcl
  · rw [hbag]; exact he
  · rw [hbag]; exact hv
  · rw [hbag]; exact hanti

end Tough

open Finset
namespace Tough

variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]

namespace Frame
variable {T : Frame I V} {i j k p q r d e : I} {u v w x y : V}

lemma inLeaves : i ∈ T.leaves p ↔ i ∈ T.down p ∧ T.Leaf i := by
  simp [leaves, Leaf]
lemma inSep : x ∈ T.sep p ↔ x ∈ T.bag p ∧ x ∈ T.bag (T.par p) := mem_inter
lemma inJ : q ∈ T.J p x y ↔ q ∈ T.down p ∧ (x ∈ T.bag q ∨ y ∈ T.bag q) :=
  mem_filter
lemma inFr : d ∈ T.frontier p x y ↔
    d ∈ T.down p ∧ d ≠ p ∧ d ∉ T.J p x y ∧ T.par d ∈ T.J p x y := mem_filter
lemma inLabel : x ∈ T.label p ↔ ∃ i ∈ T.leaves p, x ∈ T.bag i :=
  mem_biUnion

lemma proper (hp : p ≠ T.root) (hq : q ∈ T.down p) : q ≠ T.root := by
  rintro rfl
  exact hp (T.anti hq (by simp [T.top]))

lemma card_lt (hq : q ∈ T.down p) (hn : q ≠ p) : (T.down q).card < (T.down p).card := by
  apply card_lt_card
  refine ⟨T.trans hq, ?_⟩
  intro h
  exact hn (T.anti (h (T.self p)) hq)

lemma leafBelow (T : Frame I V) (p : I) : (T.leaves p).Nonempty := by
  obtain ⟨i, hi, hmin⟩ := exists_min_image (T.down p) (fun i => (T.down i).card) ⟨p, T.self p⟩
  refine ⟨i, inLeaves.mpr ⟨hi, ?_⟩⟩
  unfold Leaf
  ext j
  rw [mem_singleton]
  constructor
  · intro hj
    by_contra hn
    exact (hmin j (T.trans hi hj)).not_gt (card_lt hj hn)
  · rintro rfl
    exact T.self _

lemma leaves_mono (hq : q ∈ T.down p) : T.leaves q ⊆ T.leaves p := by
  intro i hi
  exact inLeaves.mpr ⟨T.trans hq (inLeaves.mp hi).1, (inLeaves.mp hi).2⟩

lemma leaf_self (hi : T.Leaf i) (hj : j ∈ T.down i) : j = i := by
  rw [show T.down i = {i} from hi] at hj
  exact mem_singleton.mp hj

lemma sepOfHit (hi : T.Leaf i) (h : x ∈ T.bag i) (hx : x ∈ T.bag p)
    (hne : p ≠ i) : x ∈ T.sep i := by
  exact inSep.mpr ⟨h, (T.crossing (T.self i) (fun hm => hne (leaf_self hi hm)) h hx).2⟩

lemma topHit (hi : i ∈ T.down p) (hx : x ∈ T.bag i) (h : x ∈ T.bag (T.par p))
    (hp : p ≠ T.root) : x ∈ T.bag p :=
  (T.crossing hi (T.par_out hp) hx h).1

lemma hitBetween (hij : i ∈ T.down q) (hqp : q ∈ T.down p)
    (hi : x ∈ T.bag i) (hp : x ∈ T.bag p) : x ∈ T.bag q := by
  by_cases h : p ∈ T.down q
  · rwa [← T.anti h hqp] at hp
  · exact (T.crossing hij h hi hp).1

end Frame
end Tough

namespace Tough
variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
namespace Frame
variable {T : Frame I V} {i j k p q r d e : I} {u v w x y : V}

lemma parentChainJ (_hi : i ∈ T.leaves p) (hx : x ∈ T.sep i) (hy : y ∈ T.sep i)
    (hJ : p ∈ T.J p x y) (h : j ∈ T.J p x y)
    (hd : j ∈ T.down d) (hp : d ∈ T.down p) : d ∈ T.J p x y := by
  refine inJ.mpr ⟨hp, ?_⟩
  by_cases h' : i ∈ T.down d
  · rcases (inJ.mp hJ).2 with hxp | hyp
    · exact Or.inl (hitBetween h' hp (inSep.mp hx).1 hxp)
    · exact Or.inr (hitBetween h' hp (inSep.mp hy).1 hyp)
  · rcases (inJ.mp h).2 with hxj | hyj
    · exact Or.inl (T.crossing hd h' hxj (inSep.mp hx).1).1
    · exact Or.inr (T.crossing hd h' hyj (inSep.mp hy).1).1

lemma frontier_excludes (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i) (hy : y ∈ T.sep i)
    (hJ : p ∈ T.J p x y) (hd : d ∈ T.frontier p x y)
    (hj : j ∈ T.down d) : j ∉ T.J p x y :=
  fun hj' => (inFr.mp hd).2.2.1
    (parentChainJ hi hx hy hJ hj' hj (inFr.mp hd).1)

lemma frontier_covers (hp : p ≠ T.root) (hj : j ∈ T.down p) (hJ : p ∈ T.J p x y)
    (hn : j ∉ T.J p x y) : ∃ d ∈ T.frontier p x y, j ∈ T.down d := by
  let B := (T.down p).filter fun q => j ∈ T.down q ∧ q ∉ T.J p x y
  obtain ⟨d, hd, hm⟩ := exists_max_image B (fun d => (T.down d).card)
    ⟨j, mem_filter.mpr ⟨hj, T.self j, hn⟩⟩
  obtain ⟨hdp, hjd, hnd⟩ := mem_filter.mp hd
  have hne : d ≠ p := by rintro rfl; contradiction
  have hdr := proper hp hdp
  refine ⟨d, inFr.mpr ⟨hdp, hne, hnd, ?_⟩, hjd⟩
  by_contra h
  have hmem : T.par d ∈ B :=
    mem_filter.mpr ⟨T.step hdp hne, T.trans (T.par_mem hdr) hjd, h⟩
  apply (hm _ hmem).not_gt
  exact card_lt (T.par_mem hdr) (by
    intro e
    exact T.par_out hdr (by rw [← e]; exact T.self _))

lemma frontier_unique (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i) (hy : y ∈ T.sep i)
    (hJ : p ∈ T.J p x y) (hd : d ∈ T.frontier p x y) (he : e ∈ T.frontier p x y)
    (h : d ∈ T.down e) : d = e := by
  by_contra hn
  exact frontier_excludes hi hx hy hJ he (T.step h hn) (inFr.mp hd).2.2.2

lemma frontier_apart (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i) (hy : y ∈ T.sep i)
    (hJ : p ∈ T.J p x y) (hd : d ∈ T.frontier p x y) (he : e ∈ T.frontier p x y)
    (hj : j ∈ T.down d) (hk : j ∈ T.down e) : d = e := by
  rcases T.chain hj hk with a | b
  · exact frontier_unique hi hx hy hJ hd he a
  · exact (frontier_unique hi hx hy hJ he hd b).symm

lemma inJhome (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i) (y : V) :
    i ∈ T.J p x y :=
  inJ.mpr ⟨(inLeaves.mp hi).1, Or.inl (inSep.mp hx).1⟩

lemma home_out (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i) (hy : y ∈ T.sep i)
    (hJ : p ∈ T.J p x y) (hd : d ∈ T.frontier p x y) : i ∉ T.down d :=
  fun h => frontier_excludes hi hx hy hJ hd h (inJhome hi hx y)

lemma leafOnly (hp : p ≠ T.root) (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i)
    (hy : y ∈ T.sep i)
    (hdis : ∀ {i j : I}, i ≠ T.root → T.Leaf i → j ≠ T.root → T.Leaf j →
      i ≠ j → Disjoint (T.bag i) (T.bag j))
    (hj : j ∈ T.leaves p) (h : j ∈ T.J p x y) : i = j := by
  by_contra hn
  obtain ⟨h₁,h₂⟩ := inLeaves.mp hi
  obtain ⟨h₃,h₄⟩ := inLeaves.mp hj
  have hd := disjoint_left.mp (hdis (proper hp h₁) h₂ (proper hp h₃) h₄ hn)
  rcases (inJ.mp h).2 with h'|h'
  · exact hd (inSep.mp hx).1 h'
  · exact hd (inSep.mp hy).1 h'

end Frame
end Tough

namespace Tough
variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
open Tough.Frame

/-- Counting the labels contributed by the frontier branches. -/
theorem mass {T : Frame I V} {p i : I} {x y : V}
    (hp : p ≠ T.root) (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i) (hy : y ∈ T.sep i)
    (hJ : p ∈ T.J p x y)
    (hdis : ∀ {i j : I}, i ≠ T.root → T.Leaf i → j ≠ T.root → T.Leaf j →
      i ≠ j → Disjoint (T.bag i) (T.bag j)) :
    ((T.J p x y).biUnion T.bag \ T.bag (T.par p)).card + T.a p =
      (T.bag i).card + (∑ d ∈ T.frontier p x y, T.a d) + (T.free p x y).card := by
  let H := (T.J p x y).biUnion T.bag
  let F := T.frontier p x y
  let B := T.label p
  let A := fun d => T.sep d ∩ T.label d
  have sepHit {w : V} (hw : w ∈ H) (hm : w ∈ T.bag (T.par p)) : w ∈ T.sep p := by
    obtain ⟨j,hj,hwj⟩ := mem_biUnion.mp hw
    exact inSep.mpr ⟨topHit (inJ.mp hj).1 hwj hm hp, hm⟩
  have hiHome : i ∈ T.J p x y := inJhome hi hx y
  have hun : H ∩ B = T.bag i ∪ F.biUnion A := by
    ext w
    constructor
    · intro hw
      obtain ⟨hwH,hwB⟩ := mem_inter.mp hw
      obtain ⟨j,hj,hj'⟩ := inLabel.mp hwB
      by_cases h : j ∈ T.J p x y
      · have hh := leafOnly hp hi hx hy hdis hj h
        exact mem_union_left _ (hh.symm ▸ hj' : w ∈ T.bag i)
      obtain ⟨d,hd,hjd⟩ := frontier_covers hp (inLeaves.mp hj).1 hJ h
      obtain ⟨k,hk,hwk⟩ := mem_biUnion.mp hwH
      have hkd : k ∉ T.down d := fun e => frontier_excludes hi hx hy hJ hd e hk
      exact mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_inter.mpr
        ⟨inSep.mpr (T.crossing hjd hkd hj' hwk),
         inLabel.mpr ⟨j,inLeaves.mpr ⟨hjd,(inLeaves.mp hj).2⟩,hj'⟩⟩⟩)
    · intro hw
      rcases mem_union.mp hw with h|h
      · exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,hiHome,h⟩,inLabel.mpr ⟨i,hi,h⟩⟩
      obtain ⟨d,hd,hwd⟩ := mem_biUnion.mp h
      obtain ⟨hw₁,hw₂⟩ := mem_inter.mp hwd
      obtain ⟨j,hj,hj'⟩ := inLabel.mp hw₂
      exact mem_inter.mpr
        ⟨mem_biUnion.mpr ⟨T.par d,(inFr.mp hd).2.2.2,(inSep.mp hw₁).2⟩,
          inLabel.mpr ⟨j,leaves_mono (inFr.mp hd).1 hj,hj'⟩⟩
  have label_uniq {j k : I} {w : V} (hj : j ∈ T.leaves p) (hk : k ∈ T.leaves p)
      (hw : w ∈ T.bag j) (hw' : w ∈ T.bag k) : j = k := by
    obtain ⟨hj₁,hj₂⟩ := inLeaves.mp hj
    obtain ⟨hk₁,hk₂⟩ := inLeaves.mp hk
    by_contra hn
    exact disjoint_left.mp (hdis (proper hp hj₁) hj₂ (proper hp hk₁) hk₂ hn) hw hw'
  have hdis₁ : Disjoint (T.bag i) (F.biUnion A) := by
    apply disjoint_left.mpr
    intro w hwi hw
    obtain ⟨d,hd,hwd⟩ := mem_biUnion.mp hw
    obtain ⟨j,hj,hj'⟩ := inLabel.mp (mem_inter.mp hwd).2
    have h := label_uniq hi (leaves_mono (inFr.mp hd).1 hj) hwi hj'
    exact home_out hi hx hy hJ hd (h.symm ▸ (inLeaves.mp hj).1)
  have hdis₂ : (↑F : Set I).PairwiseDisjoint A := by
    intro d hd e he hn
    apply disjoint_left.mpr
    intro w hwd hwe
    obtain ⟨j,hj,hj'⟩ := inLabel.mp (mem_inter.mp hwd).2
    obtain ⟨k,hk,hk'⟩ := inLabel.mp (mem_inter.mp hwe).2
    have h := label_uniq (leaves_mono (inFr.mp hd).1 hj) (leaves_mono (inFr.mp he).1 hk)
      hj' hk'
    subst k
    exact hn (frontier_apart hi hx hy hJ hd he (inLeaves.mp hj).1 (inLeaves.mp hk).1)
  have hcard : (H ∩ B).card = (T.bag i).card + ∑ d ∈ F, T.a d := by
    rw [hun, card_union_of_disjoint hdis₁, card_biUnion hdis₂]
    rfl
  have aa : A p ⊆ H ∩ B := by
    intro w hw
    obtain ⟨hws,hwb⟩ := mem_inter.mp hw
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨p,hJ,(inSep.mp hws).1⟩,hwb⟩
  have diff : (H ∩ B) \ A p = (H \ T.bag (T.par p)) ∩ B := by
    ext w
    simp only [A, B, mem_sdiff,mem_inter]
    constructor
    · rintro ⟨⟨hH,hB⟩,h⟩
      exact ⟨⟨hH,fun hh => h ⟨sepHit hH hh,hB⟩⟩,hB⟩
    · rintro ⟨⟨hH,h⟩,hB⟩
      exact ⟨⟨hH,hB⟩,fun hh => h (inSep.mp hh.1).2⟩
  have hcnt := card_sdiff_add_card_eq_card aa
  rw [diff] at hcnt
  have hrest := card_sdiff_add_card_inter (H \ T.bag (T.par p)) B
  change (H \ T.bag (T.par p)).card + (A p).card =
    (T.bag i).card + (∑ d ∈ F, T.a d) + ((H \ T.bag (T.par p)) \ B).card
  omega

end Tough

namespace Tough
variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
namespace Frame
variable {T : Frame I V} {i j k p q r d e : I} {u v w x y : V}

def reps (T : Frame I V) (p i : I) : Finset V := T.bag i ∩ T.bag (T.par p)

lemma inReps : x ∈ T.reps p i ↔ x ∈ T.bag i ∧ x ∈ T.bag (T.par p) := mem_inter

lemma rep_sep (hp : p ≠ T.root) (hi : i ∈ T.leaves p) (hx : x ∈ T.reps p i) :
    x ∈ T.sep i := by
  obtain ⟨h,h'⟩ := inReps.mp hx
  apply sepOfHit (inLeaves.mp hi).2 h h'
  exact fun he => T.par_out hp (he.symm ▸ (inLeaves.mp hi).1)

lemma rep_top (hp : p ≠ T.root) (hi : i ∈ T.leaves p) (hx : x ∈ T.reps p i) :
    x ∈ T.bag p :=
  topHit (inLeaves.mp hi).1 (inReps.mp hx).1 (inReps.mp hx).2 hp

lemma unary_above (hs : T.leaves p = {i}) (hq : q ∈ T.down p) : i ∈ T.down q := by
  obtain ⟨j,hj⟩ := T.leafBelow q
  have h := leaves_mono hq hj
  rw [hs, mem_singleton] at h
  subst j
  exact (inLeaves.mp hj).1

lemma unary_hit (hs : T.leaves p = {i}) (hq : q ∈ T.down p)
    (hxi : x ∈ T.bag i) (hxp : x ∈ T.bag p) : x ∈ T.bag q :=
  hitBetween (unary_above hs hq) hq hxi hxp

lemma below_one (hs : T.leaves p = {i}) (hq : q ∈ T.down p) : T.leaves q = {i} := by
  apply Subset.antisymm
  · rw [← hs]
    exact leaves_mono hq
  · apply singleton_subset_iff.mpr
    have hi : i ∈ T.leaves p := by simp [hs]
    exact inLeaves.mpr ⟨unary_above hs hq, (inLeaves.mp hi).2⟩

lemma firstBelow (hp : p ≠ T.root) (hi : i ∈ T.down p) (hne : i ≠ p) :
    ∃ q ∈ T.down p, q ≠ p ∧ T.par q = p ∧ i ∈ T.down q := by
  let A := (T.down p).filter fun q => q ≠ p ∧ i ∈ T.down q
  obtain ⟨q,hq,hm⟩ := exists_max_image A (fun q => (T.down q).card)
    ⟨i,mem_filter.mpr ⟨hi,hne,T.self _⟩⟩
  obtain ⟨hqp,hn,hiq⟩ := mem_filter.mp hq
  refine ⟨q,hqp,hn,?_,hiq⟩
  by_contra h
  have hqr := proper hp hqp
  have hmem : T.par q ∈ A :=
    mem_filter.mpr ⟨T.step hqp hn,h,T.trans (T.par_mem hqr) hiq⟩
  apply (hm _ hmem).not_gt
  exact card_lt (T.par_mem hqr) (by
    intro e
    exact T.par_out hqr (by rw [← e]; exact T.self _))

lemma free_in {z : V} (hp : p ≠ T.root) (hq : q ∈ T.J p x y)
    (hz : z ∈ T.bag q) (h : z ∉ T.bag (T.par q)) (hl : z ∉ T.label p) :
    z ∈ T.free p x y := by
  apply mem_sdiff.mpr
  refine ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨q,hq,hz⟩,?_⟩,hl⟩
  intro h'
  exact h (T.crossing (T.self q)
    (fun hm => T.par_out hp (T.trans (inJ.mp hq).1 hm)) hz h').2

end Frame

namespace Branch
open Tough.Frame
variable {T : Frame I V} {t : ℚ} {δ : I → ℚ}
variable (h : Inputs T t δ) {i j k p q r d e : I} {u v w x y : V}
include h

lemma one_leaf (hp : p ≠ T.root) (hs : T.leaves p = {i}) :
    2 ≤ (T.reps p i).card ∧
    (((T.bag i \ T.bag (T.par p)).card : ℕ) : ℚ) < t ∧
    ∀ v ∈ T.down p, ∀ w ∈ T.bag v, w ∉ T.bag (T.par p) → w ∈ T.bag i := by
  classical
  induction p using WellFounded.induction
    (InvImage.wf (fun p => (T.down p).card) Nat.lt_wfRel.wf) with
  | h p ih =>
    have hi : i ∈ T.leaves p := by simp [hs]
    obtain ⟨hip,hil⟩ := inLeaves.mp hi
    have hir := proper hp hip
    have hsize := h.leafsize hir hil
    have ht := h.ht
    have pair : ∃ x ∈ T.sep i, ∃ y ∈ T.sep i, x ≠ y ∧ x ∈ T.bag p ∧ y ∈ T.bag p := by
      by_cases eq : i = p
      · subst p
        have hn : 1 < (T.sep i).card := by
          have hc := h.sepsize hir hil
          exact_mod_cast (show (1:ℚ) < ((T.sep i).card:ℚ) by linarith)
        obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp hn
        exact ⟨x,hx,y,hy,hn,(inSep.mp hx).1,(inSep.mp hy).1⟩
      obtain ⟨q,hq,hn,hpar,_⟩ := firstBelow hp hip eq
      have hqr := proper hp hq
      have he := below_one hs hq
      have hiq : i ∈ T.leaves q := by simp [he]
      have hc := (ih q (card_lt hq hn) hqr he).1
      obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < (T.reps q i).card by omega)
      exact ⟨x,rep_sep hqr hiq hx,y,rep_sep hqr hiq hy,hne,
        hpar ▸ (inReps.mp hx).2,hpar ▸ (inReps.mp hy).2⟩
    obtain ⟨x,hx,y,hy,hne,hxp,_⟩ := pair
    have inside : ∀ v ∈ T.down p, ∀ w ∈ T.bag v, w ∉ T.bag (T.par p) → w ∈ T.bag i := by
      intro v hv w hw hwp
      apply (h.trap hir hil hx hy hne).2
      intro k hk
      have hkp : k ∈ T.down p := by
        by_contra he
        exact hwp (T.crossing hv he hw hk).2
      exact Or.inl (unary_hit hs hkp (inSep.mp hx).1 hxp)
    have trapped : ∀ {x y : V}, x ∈ T.sep i → y ∈ T.sep i → x ∈ T.bag p →
        T.bag i \ T.bag (T.par p) ⊆ T.trap i x y := by
      intro u v hu _ huv w hw
      obtain ⟨hwi,hwn⟩ := mem_sdiff.mp hw
      exact mem_filter.mpr ⟨hwi, fun k hk => Or.inl
        (unary_hit hs (by
          by_contra he
          exact hwn (T.crossing hip he hwi hk).2) (inSep.mp hu).1 huv)⟩
    have hcount := card_sdiff_add_card_inter (T.bag i) (T.bag (T.par p))
    change _ + (T.reps p i).card = _ at hcount
    have hcountQ := congrArg (fun m : ℕ => (m : ℚ)) hcount
    simp only [Nat.cast_add] at hcountQ
    have lower : 2 ≤ (T.reps p i).card := by
      have hle : (((T.bag i \ T.bag (T.par p)).card : ℕ) : ℚ) ≤
          ((T.trap i x y).card:ℚ) := by exact_mod_cast card_le_card (trapped hx hy hxp)
      have htr := (h.trap hir hil hx hy hne).1
      have hgt : (1:ℚ) < ((T.reps p i).card : ℚ) := by linarith
      exact Nat.succ_le_of_lt (by exact_mod_cast hgt)
    obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp (show 1 < (T.reps p i).card by omega)
    have hu' := rep_sep hp hi hu
    have hv' := rep_sep hp hi hv
    have hh : T.bag i \ T.bag (T.par p) ∪ {u,v} ⊆ T.trap i u v := by
      refine union_subset (trapped hu' hv' (rep_top hp hi hu)) ?_
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨(inSep.mp hu').1,fun _ h => Or.inl h⟩
      · exact mem_filter.mpr ⟨(inSep.mp hv').1,fun _ h => Or.inr h⟩
    have hds : Disjoint (T.bag i \ T.bag (T.par p)) {u,v} := by
      apply disjoint_left.mpr
      intro z hz hz'
      simp only [mem_insert,mem_singleton] at hz'
      exact (mem_sdiff.mp hz).2 (by
        rcases hz' with rfl | rfl
        · exact (inReps.mp hu).2
        · exact (inReps.mp hv).2)
    have hcard := card_le_card hh
    rw [card_union_of_disjoint hds,card_pair hn] at hcard
    have hl : (((T.bag i \ T.bag (T.par p)).card:ℕ):ℚ) + 2 ≤ ((T.trap i u v).card:ℚ) :=
      by exact_mod_cast hcard
    exact ⟨lower,by linarith [(h.trap hir hil hu' hv' hn).1],inside⟩

lemma simple_bound (hp : p ≠ T.root) (hs : T.leaves p = {i}) : (3:ℚ)/2 ≤ δ p := by
  have hi : i ∈ T.leaves p := by simp [hs]
  obtain ⟨_,hd,hpriv⟩ := one_leaf h hp hs
  have hse := h.simple hp hi hpriv
  have hsize := h.leafsize (proper hp (inLeaves.mp hi).1) (inLeaves.mp hi).2
  have hg : 2 * (T.bag i \ T.bag (T.par p)).card + 1 < (T.bag i).card := by
    exact_mod_cast (show (2:ℚ) * ((T.bag i \ T.bag (T.par p)).card:ℚ) + 1 <
      ((T.bag i).card:ℚ) by linarith)
  have hl : (2:ℚ) * ((T.bag i \ T.bag (T.par p)).card:ℚ) + 2 ≤ ((T.bag i).card:ℚ) := by
    exact_mod_cast (show 2 * (T.bag i \ T.bag (T.par p)).card + 2 ≤ (T.bag i).card by omega)
  have he := congrArg (fun m : ℕ => (m : ℚ)) (card_sdiff_add_card_inter (T.bag i) (T.bag (T.par p)))
  simp only [Nat.cast_add] at he
  linarith

lemma avoid_simple (hp : p ≠ T.root) (hs : T.leaves p = {i})
    (hjr : j ≠ T.root) (hjl : T.Leaf j) (hn : i ≠ j) (hv : v ∈ T.sep j)
    (hk : k ∈ T.down p) : v ∉ T.bag k := by
  intro hvk
  have hi : i ∈ T.leaves p := by simp [hs]
  have hir := proper hp (inLeaves.mp hi).1
  obtain ⟨w,hw,hwn⟩ := T.fresh (proper hp hk)
  have hwp : w ∉ T.bag (T.par p) := by
    intro hh
    exact hwn (T.crossing (T.self k) (fun hm => T.par_out hp (T.trans hk hm)) hw hh).2
  obtain ⟨hnr,_,inside⟩ := one_leaf h hp hs
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (T.reps p i).card by omega)
  have hwne : w ≠ u := by rintro rfl; exact hwp (inReps.mp hu).2
  refine h.dom hir (inLeaves.mp hi).2 hjr hjl hn (rep_sep hp hi hu) hv
    (inside _ hk _ hw hwp) hwne ?_ ⟨k,hw,hvk⟩
  intro r hr
  have hrp : r ∈ T.down p := by
    by_contra he
    exact hwp (T.crossing hk he hw hr).2
  exact unary_hit hs hrp (inReps.mp hu).1 (rep_top hp hi hu)

omit h in
lemma unique_remaining (hc : (T.leaves p).card ≤ 2) (hi : i ∈ T.leaves p)
    (hk : k ∈ T.down p) (hn : i ∉ T.down k) : ∃ j, T.leaves k = {j} ∧ j ≠ i := by
  obtain ⟨j,hj⟩ := T.leafBelow k
  have hji : j ≠ i := by rintro rfl; exact hn (inLeaves.mp hj).1
  refine ⟨j,?_,hji⟩
  apply Subset.antisymm _ (singleton_subset_iff.mpr hj)
  intro l hl
  apply mem_singleton.mpr
  by_contra hne
  have hli : l ≠ i := by rintro rfl; exact hn (inLeaves.mp hl).1
  have hsub : {l,j,i} ⊆ T.leaves p := by
    simp [insert_subset_iff,hi,leaves_mono hk hl,leaves_mono hk hj]
  have hbound := card_le_card hsub
  simp [hne,hli,hji] at hbound
  omega

omit h in
lemma second_leaf (hc : (T.leaves p).card = 2) (hi : i ∈ T.leaves p) :
    ∃ j ∈ T.leaves p, i ≠ j := by
  obtain ⟨j,hj⟩ := (card_pos (s := (T.leaves p).erase i)).mp
    (by rw [card_erase_of_mem hi, hc]; decide)
  exact ⟨j,(mem_erase.mp hj).2,(mem_erase.mp hj).1.symm⟩

omit h in
lemma leaf_ne_top (hc : 1 < (T.leaves p).card) (hi : i ∈ T.leaves p) : p ≠ i := by
  intro he
  subst i
  have hs : T.leaves p ⊆ {p} := by
    intro j hj
    exact mem_singleton.mpr (leaf_self (inLeaves.mp hi).2 (inLeaves.mp hj).1)
  have he' := card_le_card hs
  simp at he'
  omega

lemma node_drop (hp : p ≠ T.root) (hc : (T.leaves p).card = 2)
    (hb : ∀ i ∈ T.leaves p, 2 ≤ (T.bag i ∩ T.bag p).card)
    (hw : w ∈ T.bag p) (hn : w ∉ T.bag (T.par p)) : w ∉ T.label p := by
  intro hwl
  obtain ⟨i,hi,hwi⟩ := inLabel.mp hwl
  obtain ⟨j,hj,hij⟩ := second_leaf hc hi
  obtain ⟨hip,hil⟩ := inLeaves.mp hi
  obtain ⟨hjp,hjl⟩ := inLeaves.mp hj
  have hpi := leaf_ne_top (by omega) hi
  have hpj := leaf_ne_top (by omega) hj
  have hws := sepOfHit hil hwi hw hpi
  obtain ⟨u,hu⟩ := (card_pos (s := (T.bag i ∩ T.bag p).erase w)).mp (by
    rw [card_erase_of_mem (mem_inter.mpr ⟨hwi,hw⟩)]
    have := hb i hi
    omega)
  obtain ⟨hne,hu⟩ := mem_erase.mp hu
  obtain ⟨hui,hup⟩ := mem_inter.mp hu
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (T.bag j ∩ T.bag p).card from
    lt_of_lt_of_le (by decide : 0 < 2) (hb j hj))
  obtain ⟨hvj,hvp⟩ := mem_inter.mp hv
  refine h.dom (proper hp hip) hil (proper hp hjp) hjl hij (sepOfHit hil hui hup hpi)
    (sepOfHit hjl hvj hvp hpj) hwi hne.symm ?_ ⟨p,hw,hvp⟩
  intro k hwk
  have hkp : k ∈ T.down p := by
    by_contra he
    exact hn (T.crossing (T.self p) he hw hwk).2
  by_cases he : i ∈ T.down k
  · exact hitBetween he hkp hui hup
  obtain ⟨l,hs,hli⟩ := unique_remaining hc.le hi hkp he
  exact (avoid_simple h (proper hp hkp) hs (proper hp hip) hil hli hws (T.self k) hwk).elim

lemma few (hp : p ≠ T.root) (hc : (T.leaves p).card ≤ 2) :
    (∀ i ∈ T.leaves p, 2 ≤ (T.reps p i).card) ∧
    ((T.leaves p).card = 2 → ∀ w ∈ T.bag p, w ∉ T.bag (T.par p) → w ∉ T.label p) := by
  induction p using WellFounded.induction
    (InvImage.wf (fun p => (T.down p).card) Nat.lt_wfRel.wf) with
  | h p ih =>
    by_cases he : (T.leaves p).card = 2
    · have hb : ∀ i ∈ T.leaves p, 2 ≤ (T.bag i ∩ T.bag p).card := by
        intro i hi
        obtain ⟨q,hq,hn,hpq,hiq⟩ := firstBelow hp (inLeaves.mp hi).1
          (leaf_ne_top (by omega) hi).symm
        have he' := (ih q (card_lt hq hn) (proper hp hq)
          ((card_le_card (leaves_mono hq)).trans hc)).1 i
          (inLeaves.mpr ⟨hiq,(inLeaves.mp hi).2⟩)
        simpa only [reps,hpq] using he'
      refine ⟨?_,fun _ _ hw hn => node_drop h hp he hb hw hn⟩
      intro i hi
      apply le_trans (hb i hi)
      apply card_le_card
      intro w hw
      obtain ⟨hwi,hwp⟩ := mem_inter.mp hw
      apply inReps.mpr
      refine ⟨hwi,?_⟩
      by_contra hn
      exact node_drop h hp he hb hwp hn (inLabel.mpr ⟨i,hi,hwi⟩)
    · have h1 : (T.leaves p).card = 1 := by
        have := card_pos.mpr (T.leafBelow p)
        omega
      obtain ⟨i,hi⟩ := card_eq_one.mp h1
      refine ⟨?_,fun h2 => (he h2).elim⟩
      intro j hj
      rw [hi,mem_singleton] at hj
      subst j
      exact (one_leaf h hp hi).1

end Branch
end Tough

namespace Tough
variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
open Tough.Frame

namespace Branch
variable {T : Frame I V} {t : ℚ} {δ : I → ℚ}
variable (h : Inputs T t δ) {i j k p q r d e : I} {u v w x y : V}

def Good (T : Frame I V) (δ : I → ℚ) (p : I) : Prop :=
  (3:ℚ)/2 ≤ δ p ∧ (δ p < 2 → (T.leaves p).card ≤ 2)

def Below (T : Frame I V) (δ : I → ℚ) (p : I) : Prop :=
  ∀ q ∈ T.down p, q ≠ p → Good T δ q

lemma deeper (hr : Below T δ p) (hq : q ∈ T.down p) : Below T δ q := by
  intro r hrq hn
  refine hr _ (T.trans hq hrq) ?_
  rintro rfl
  exact hn (T.anti hq hrq)

lemma on_frontier (hr : Below T δ p) (hd : d ∈ T.frontier p x y) : Good T δ d :=
  hr d (inFr.mp hd).1 (inFr.mp hd).2.1

lemma sum_lower (hr : Below T δ p) (x y : V) :
    ((T.frontier p x y).card : ℚ) * (3 / 2) ≤ ∑ d ∈ T.frontier p x y, δ d := by
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := T.frontier p x y) (f := fun _ => (3:ℚ)/2) (g := δ)
      (fun _ hd => (on_frontier hr hd).1))

lemma not_one (hc : 1 < (T.leaves p).card) (hi : i ∈ T.leaves p) :
    ∃ j ∈ T.leaves p, i ≠ j := by
  obtain ⟨j,hj⟩ := (card_pos (s := (T.leaves p).erase i)).mp
    (by rw [card_erase_of_mem hi]; omega)
  exact ⟨j,(mem_erase.mp hj).2,(mem_erase.mp hj).1.symm⟩

lemma not_two (hc : 2 < (T.leaves p).card) (i j : I) :
    ∃ k ∈ T.leaves p, k ≠ i ∧ k ≠ j := by
  by_contra! hn
  have hsub : T.leaves p ⊆ {i,j} := by
    intro k hk
    simp only [mem_insert, mem_singleton]
    exact or_iff_not_imp_left.mpr (hn k hk)
  have hb := card_le_card hsub
  have hu : (#({i,j} : Finset I)) ≤ 2 := by
    by_cases he : i = j
    · simp [he]
    · exact (card_pair he).le
  omega

omit [Fintype I] in
lemma of_three {s : Finset I} (hc : s.card ≤ 2) (ha : i ∈ s) (hb : j ∈ s)
    (hd : k ∈ s) (hne : i ≠ j) : k = i ∨ k = j := by
  by_contra! hn
  have hsub : {k,i,j} ⊆ s := by simp [insert_subset_iff,ha,hb,hd]
  have hl := card_le_card hsub
  simp [hn.1,hn.2,hne] at hl
  omega

lemma single_out (hp : p ≠ T.root) (hJ : p ∈ T.J p x y)
    (hd : T.frontier p x y = {d}) (hj : j ∈ T.down p) (hn : j ∉ T.J p x y) :
    j ∈ T.down d := by
  obtain ⟨e,he,hje⟩ := frontier_covers hp hj hJ hn
  rw [hd,mem_singleton] at he
  subst e
  exact hje

include h

lemma colleague (hp : p ≠ T.root) (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i) :
    ∃ y ∈ T.sep i, x ≠ y := by
  have hc := h.sepsize (proper hp (inLeaves.mp hi).1) (inLeaves.mp hi).2
  have hcard : 1 < (T.sep i).card := by
    exact_mod_cast (show (1:ℚ) < ((T.sep i).card:ℚ) by linarith [h.ht])
  obtain ⟨y,hy⟩ := (card_pos (s := (T.sep i).erase x)).mp
    (by rw [card_erase_of_mem hx]; omega)
  exact ⟨y,(mem_erase.mp hy).2,(mem_erase.mp hy).1.symm⟩

lemma get_rep (hp : p ≠ T.root) (hg : Good T δ p) :
    ∃ i ∈ T.leaves p, ∃ x ∈ T.sep i, x ∈ T.bag (T.par p) := by
  have hpos : 0 < T.a p := by
    exact_mod_cast (show (0:ℚ) < T.a p by linarith [hg.1,h.ht,h.upper hp])
  obtain ⟨x,hx⟩ := card_pos.mp hpos
  obtain ⟨hxs,hxl⟩ := mem_inter.mp hx
  obtain ⟨i,hi,hxi⟩ := inLabel.mp hxl
  have h := (inSep.mp hxs).2
  exact ⟨i,hi,x,rep_sep hp hi (inReps.mpr ⟨hxi,h⟩),h⟩

lemma top_rep (hp : p ≠ T.root) (hr : Below T δ p) (hc : 1 < (T.leaves p).card) :
    ∃ i ∈ T.leaves p, ∃ x ∈ T.sep i, x ∈ T.bag p := by
  obtain ⟨i,hi⟩ := T.leafBelow p
  obtain ⟨q,hq,hn,hpar,_⟩ := firstBelow hp (inLeaves.mp hi).1 (leaf_ne_top hc hi).symm
  obtain ⟨j,hj,x,hx,hh⟩ := get_rep h (proper hp hq) (hr q hq hn)
  exact ⟨j,leaves_mono hq hj,x,hx,hpar ▸ hh⟩

lemma frontier_leaf (hp : p ≠ T.root) (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i)
    (hy : y ∈ T.sep i) (hJ : p ∈ T.J p x y) (hj : j ∈ T.leaves p) (hn : i ≠ j) :
    ∃ d ∈ T.frontier p x y, j ∈ T.down d :=
  frontier_covers hp (inLeaves.mp hj).1 hJ
    (fun hj' => hn (leafOnly hp hi hx hy h.disjoint hj hj'))

lemma frontier_one (hp : p ≠ T.root) (hr : Below T δ p) (hc : 1 < (T.leaves p).card)
    (hl : δ p < 2) (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i)
    (hy : y ∈ T.sep i) (hn : x ≠ y) (hJ : p ∈ T.J p x y) :
    ∃ d, T.frontier p x y = {d} := by
  have hcst := h.charge hp hi hx hy hn hJ
  have hsum := sum_lower hr x y
  have hlt : (T.frontier p x y).card < 2 := by
    exact_mod_cast (show ((T.frontier p x y).card:ℚ) < 2 by
      linarith [Nat.cast_nonneg (α := ℚ) (T.free p x y).card])
  obtain ⟨j,hj,hij⟩ := not_one hc hi
  obtain ⟨d,hd,_⟩ := frontier_leaf h hp hi hx hy hJ hj hij
  have hgt := card_pos.mpr (show (T.frontier p x y).Nonempty from ⟨d,hd⟩)
  exact card_eq_one.mp (by omega)

lemma two_lower (hp : p ≠ T.root) (hr : Below T δ p) (hc : (T.leaves p).card = 2) :
    (3:ℚ)/2 ≤ δ p := by
  have hgt : 1 < (T.leaves p).card := by omega
  obtain ⟨i,hi,x,hx,hxp⟩ := top_rep h hp hr hgt
  obtain ⟨y,hy,hn⟩ := colleague h hp hi hx
  have hJ : p ∈ T.J p x y := inJ.mpr ⟨T.self p,Or.inl hxp⟩
  have hcst := h.charge hp hi hx hy hn hJ
  have hsum := sum_lower hr x y
  obtain ⟨j,hj,hij⟩ := not_one hgt hi
  obtain ⟨d,hd,_⟩ := frontier_leaf h hp hi hx hy hJ hj hij
  obtain ⟨w,hw,hwn⟩ := T.fresh hp
  have hfree := free_in hp hJ hw hwn ((few h hp hc.le).2 hc w hw hwn)
  have h1 : (1:ℚ) ≤ (T.frontier p x y).card :=
    by exact_mod_cast (card_pos.mpr (show (T.frontier p x y).Nonempty from ⟨d,hd⟩))
  have h2 : (1:ℚ) ≤ (T.free p x y).card :=
    by exact_mod_cast (card_pos.mpr (show (T.free p x y).Nonempty from ⟨w,hfree⟩))
  linarith

end Branch
end Tough

namespace Tough
variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
open Tough.Frame
namespace Branch

variable {T : Frame I V} {t : ℚ} {δ : I → ℚ}
variable (h : Inputs T t δ) {i j k p q r d e : I} {u v w x y : V}

lemma parent_larger (hp : p ≠ T.root) (hd : d ∈ T.frontier p x y) :
    d ∈ T.down (T.par d) ∧ T.par d ∈ T.down p :=
  ⟨T.par_mem (proper hp (inFr.mp hd).1), (inJ.mp (inFr.mp hd).2.2.2).1⟩

include h

lemma two_free (hp : p ≠ T.root) (hr : Below T δ p) (hl : δ p < 3)
    (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i) (hy : y ∈ T.sep i)
    (hn : x ≠ y) (hJ : p ∈ T.J p x y) :
    (T.frontier p x y).card ≤ 2 ∧
    (2 ≤ (T.frontier p x y).card → (T.free p x y).card = 0) := by
  have hc := h.charge hp hi hx hy hn hJ
  have hs := sum_lower hr x y
  constructor
  · have hlt : (T.frontier p x y).card < 3 := by
      exact_mod_cast (show ((T.frontier p x y).card:ℚ) < 3 by
        linarith [Nat.cast_nonneg (α := ℚ) (T.free p x y).card])
    omega
  · intro hg
    have h₂ : (2:ℚ) ≤ (T.frontier p x y).card := by exact_mod_cast hg
    have hlt : (T.free p x y).card < 1 := by
      exact_mod_cast (show ((T.free p x y).card:ℚ) < 1 by linarith)
    omega

lemma free_of_two (hp : p ≠ T.root) (hq : q ∈ T.J p x y)
    (hc : (T.leaves q).card = 2) : 0 < (T.free p x y).card := by
  have hqp := (inJ.mp hq).1
  have hqr := proper hp hqp
  obtain ⟨w,hw,hn⟩ := T.fresh hqr
  have hwl := (few h hqr hc.le).2 hc w hw hn
  apply card_pos.mpr
  refine ⟨w,free_in hp hq hw hn ?_⟩
  intro hm
  obtain ⟨i,hi,hwi⟩ := inLabel.mp hm
  by_cases hiq : i ∈ T.down q
  · exact hwl (inLabel.mpr ⟨i,inLeaves.mpr ⟨hiq,(inLeaves.mp hi).2⟩,hwi⟩)
  · exact hn (T.crossing (T.self q) hiq hw hwi).2

/-- A subtree visited by this group cannot be a path to a different leaf. -/
lemma touched_two (hp : p ≠ T.root) (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i)
    (hy : y ∈ T.sep i) (hq : q ∈ T.J p x y) (hn : i ∉ T.down q) :
    2 ≤ (T.leaves q).card := by
  by_contra! hlt
  have hh := card_pos.mpr (T.leafBelow q)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (T.leaves q).card = 1 by omega)
  have hji : j ≠ i := by
    rintro rfl
    exact hn (inLeaves.mp (show j ∈ T.leaves q by simp [hj])).1
  have hir := proper hp (inLeaves.mp hi).1
  have hqr := proper hp (inJ.mp hq).1
  rcases (inJ.mp hq).2 with hxq|hyq
  · exact avoid_simple h hqr hj hir (inLeaves.mp hi).2 hji hx (T.self q) hxq
  · exact avoid_simple h hqr hj hir (inLeaves.mp hi).2 hji hy (T.self q) hyq

lemma stays_out (hp : p ≠ T.root) (hr : Below T δ p) (hl : δ p < 3)
    (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i) (hy : y ∈ T.sep i)
    (hn : x ≠ y) (hJ : p ∈ T.J p x y)
    (hjp : d ∈ T.down p) (hdi : i ∉ T.down d) (hcnt : (T.leaves d).card ≤ 2)
    (hk : k ∈ T.leaves p) (hki : i ≠ k) (hkd : k ∉ T.down d) :
    d ∉ T.J p x y := by
  intro hit
  have hd₂ := le_antisymm hcnt (touched_two h hp hi hx hy hit hdi)
  have hfree := free_of_two h hp hit hd₂
  obtain ⟨j,hj⟩ := T.leafBelow d
  obtain ⟨a,ha,hja⟩ := frontier_leaf h hp hi hx hy hJ (leaves_mono hjp hj)
    (by rintro rfl; exact hdi (inLeaves.mp hj).1)
  obtain ⟨b,hb,hkb⟩ := frontier_leaf h hp hi hx hy hJ hk hki
  have hab : a ≠ b := by
    rintro rfl
    rcases T.chain hja (inLeaves.mp hj).1 with e|e
    · exact hkd (T.trans e hkb)
    · exact frontier_excludes hi hx hy hJ ha e hit
  have hs : {a,b} ⊆ T.frontier p x y := by simp [insert_subset_iff,ha,hb]
  have hc := card_le_card hs
  rw [card_pair hab] at hc
  exact hfree.ne' ((two_free h hp hr hl hi hx hy hn hJ).2 hc)

lemma parent_extra (hp : p ≠ T.root)
    (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i) (hy : y ∈ T.sep i)
    (hJ : p ∈ T.J p x y) (hd : d ∈ T.frontier p x y) (hc : (T.leaves d).card ≤ 2)
    (hf : (T.free p x y).card = 0) :
    ∃ k ∈ T.leaves (T.par d), k ∉ T.down d := by
  by_contra! he
  have hsub : T.leaves (T.par d) ⊆ T.leaves d := by
    intro k hk
    exact inLeaves.mpr ⟨he k hk,(inLeaves.mp hk).2⟩
  have hle := le_trans (card_le_card hsub) hc
  have htop := (inFr.mp hd).2.2.2
  by_cases hir : i ∈ T.down (T.par d)
  · have him : i ∈ T.leaves (T.par d) := inLeaves.mpr ⟨hir,(inLeaves.mp hi).2⟩
    have hiD := he i him
    exact home_out hi hx hy hJ hd hiD
  have hge := touched_two h hp hi hx hy htop hir
  exact (free_of_two h hp htop (le_antisymm hle hge)).ne' hf

/-- With a budget below three, two unions from a shared top label must be nested.
Otherwise both frontier branches would cost at least two. -/
lemma nested (hp : p ≠ T.root) (hr : Below T δ p) (hl : δ p < 3)
    (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i) (hy : y ∈ T.sep i) (hv : v ∈ T.sep i)
    (hn : x ≠ y) (hnv : x ≠ v) (hxp : x ∈ T.bag p)
    (hk : k ∈ T.J p x v) (hkn : k ∉ T.J p x y)
    (hq : q ∈ T.J p x y) (hqn : q ∉ T.J p x v) : False := by
  have hJ : p ∈ T.J p x y := inJ.mpr ⟨T.self p,Or.inl hxp⟩
  have hK : p ∈ T.J p x v := inJ.mpr ⟨T.self p,Or.inl hxp⟩
  obtain ⟨d,hd,hkd⟩ := frontier_covers hp (inJ.mp hk).1 hJ hkn
  obtain ⟨r,hr',hqr⟩ := frontier_covers hp (inJ.mp hq).1 hK hqn
  have hdr : d ∉ T.down r := fun hh =>
    frontier_excludes hi hx hv hK hr' (T.trans hh hkd) hk
  have hrd : r ∉ T.down d := fun hh =>
    frontier_excludes hi hx hy hJ hd (T.trans hh hqr) hq
  obtain ⟨j,hjr⟩ := T.leafBelow r
  have hj := leaves_mono (inFr.mp hr').1 hjr
  have hjr' := (inLeaves.mp hjr).1
  have hij : i ≠ j := by rintro rfl; exact home_out hi hx hv hK hr' hjr'
  obtain ⟨e,he,hje⟩ := frontier_leaf h hp hi hx hy hJ hj hij
  have hjd : j ∉ T.down d := fun hh => (T.chain hjr' hh).elim hrd hdr
  have hde : d ≠ e := by rintro rfl; exact hjd hje
  have her : e ∈ T.down r := (T.chain hje hjr').resolve_right
    (fun hh => frontier_excludes hi hx hy hJ he (T.trans hh hqr) hq)
  have hne : e ≠ r := by
    rintro rfl
    exact frontier_excludes hi hx hy hJ he hqr hq
  have hpar := T.step her hne
  have hsub : {d,e} ⊆ T.frontier p x y := by simp [insert_subset_iff,hd,he]
  have hc := card_le_card hsub
  rw [card_pair hde] at hc
  obtain ⟨hmax,hf⟩ := two_free h hp hr hl hi hx hy hn hJ
  have hf' := hf hc
  have heq : T.frontier p x y = {d,e} :=
    (eq_of_subset_of_card_le hsub (by rw [card_pair hde]; exact hmax)).symm
  have hcharge := h.charge hp hi hx hy hn hJ
  rw [heq, sum_pair hde, hf', Nat.cast_zero] at hcharge
  have hd₂ : 2 ≤ δ d := by
    by_contra! hdlo
    have hd' := (inFr.mp hd).1
    have hdJ := parentChainJ hi hx hv hK hk hkd hd'
    exact stays_out h hp hr hl hi hx hv hnv hK hd' (home_out hi hx hy hJ hd)
      ((on_frontier hr hd).2 hdlo) hj hij hjd hdJ
  have helo : δ e < 2 := by linarith
  obtain ⟨l,hlp,hlne⟩ := parent_extra h hp hi hx hy hJ he
    ((on_frontier hr he).2 helo) hf'
  have hlr := T.trans hpar (inLeaves.mp hlp).1
  have hlp' := leaves_mono (inFr.mp hr').1 (inLeaves.mpr ⟨hlr,(inLeaves.mp hlp).2⟩)
  have hil : i ≠ l := by rintro rfl; exact home_out hi hx hv hK hr' hlr
  obtain ⟨a,ha,hla⟩ := frontier_leaf h hp hi hx hy hJ hlp' hil
  rw [heq,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact (T.chain hla hlr).elim hdr hrd
  · exact hlne hla

/-- A low-deficit branch cannot have all exterior traces on a single arm. -/
lemma exterior (hp : p ≠ T.root) (hr : Below T δ p) (hl : δ p < 3)
    (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i) (hxp : x ∈ T.bag p)
    (hext : ∀ v ∈ T.sep i, ∀ q, q ∉ T.down p → v ∈ T.bag q → x ∈ T.bag q) :
    False := by
  classical
  obtain ⟨y₀,hy₀,hn₀⟩ := colleague h hp hi hx
  obtain ⟨y,hy,hm⟩ := exists_max_image ((T.sep i).erase x)
    (fun v => (T.J p x v).card) ⟨y₀,mem_erase.mpr ⟨hn₀.symm,hy₀⟩⟩
  obtain ⟨hyx,hy⟩ := mem_erase.mp hy
  have hall : T.bag i ⊆ T.trap i x y := by
    intro v hv
    apply mem_filter.mpr
    refine ⟨hv,?_⟩
    intro k hvk
    by_contra hk
    have hki : k ≠ i := by
      rintro rfl
      exact hk (Or.inl (inSep.mp hx).1)
    have hv' := sepOfHit (inLeaves.mp hi).2 hv hvk hki
    have hxv : x ≠ v := by rintro rfl; exact hk (Or.inl hvk)
    have hkp : k ∈ T.down p := by
      by_contra he
      exact hk (Or.inl (hext v hv' k he hvk))
    have hkm : k ∈ T.J p x v := inJ.mpr ⟨hkp,Or.inr hvk⟩
    have hkn : k ∉ T.J p x y := fun hh => hk (inJ.mp hh).2
    have hvl := hm v (mem_erase.mpr ⟨hxv.symm,hv'⟩)
    have hnot : ¬T.J p x y ⊆ T.J p x v := by
      intro hh
      have heq := eq_of_subset_of_card_le hh hvl
      exact hkn (heq.symm ▸ hkm)
    obtain ⟨q,hq,hqn⟩ := not_subset.mp hnot
    exact nested h hp hr hl hi hx hy hv' hyx.symm hxv hxp hkm hkn hq hqn
  have hir := proper hp (inLeaves.mp hi).1
  have hil := (inLeaves.mp hi).2
  have hc : ((T.bag i).card:ℚ) ≤ ((T.trap i x y).card:ℚ) := by
    exact_mod_cast card_le_card hall
  linarith [h.ht,h.leafsize hir hil,(h.trap hir hil hx hy hyx.symm).1]

end Branch
end Tough

namespace Tough
variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
open Tough.Frame
namespace Branch

variable {T : Frame I V} {t : ℚ} {δ : I → ℚ}
variable (h : Inputs T t δ) {i j k p q r d e : I} {u v w x y : V}
include h

lemma all_but (hp : p ≠ T.root) (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i)
    (hy : y ∈ T.sep i) (hJ : p ∈ T.J p x y) (hd : T.frontier p x y = {d})
    (hj : j ∈ T.leaves p) (hn : i ≠ j) : j ∈ T.down d :=
  single_out hp hJ hd (inLeaves.mp hj).1 (fun hh => hn (leafOnly hp hi hx hy h.disjoint hj hh))

lemma far_side (hp : p ≠ T.root) (hr : Below T δ p) (hc : 2 < (T.leaves p).card)
    (hl : δ p < 2) (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i) (hy : y ∈ T.sep i)
    (hJ : p ∈ T.J p x y) (hd : T.frontier p x y = {d})
    (hj : j ∈ T.leaves d) (hv : v ∈ T.sep j)
    (hq : q ∉ T.down d) (hvq : v ∈ T.bag q) : d ∈ T.down q := by
  have hdf : d ∈ T.frontier p x y := by simp [hd]
  have hdp := (inFr.mp hdf).1
  have hjp := leaves_mono hdp hj
  have hjd := (inLeaves.mp hj).1
  have hij : i ≠ j := by rintro rfl; exact home_out hi hx hy hJ hdf hjd
  have hqp : q ∈ T.down p := by
    by_contra hn
    have hvp := (T.crossing (inLeaves.mp hjp).1 hn (inSep.mp hv).1 hvq).1
    obtain ⟨w,hw,hnw⟩ := colleague h hp hjp hv
    have hK : p ∈ T.J p v w := inJ.mpr ⟨T.self p,Or.inl hvp⟩
    obtain ⟨e,he⟩ := frontier_one h hp hr (by omega) hl hjp hv hw hnw hK
    have hef : e ∈ T.frontier p v w := by simp [he]
    obtain ⟨k,hk,hki,hkj⟩ := not_two hc i j
    have hkd := all_but h hp hi hx hy hJ hd hk hki.symm
    have hke := all_but h hp hjp hv hw hK he hk hkj.symm
    rcases T.chain hkd hke with hde|hed
    · exact home_out hjp hv hw hK hef (T.trans hde hjd)
    · exact home_out hi hx hy hJ hdf (T.trans hed (all_but h hp hjp hv hw hK he hi hij.symm))
  by_contra hnd
  have hsub : T.leaves q ⊆ {i} := by
    intro l hl
    apply mem_singleton.mpr
    by_contra hn
    have hld := all_but h hp hi hx hy hJ hd (leaves_mono hqp hl) (Ne.symm hn)
    exact (T.chain hld (inLeaves.mp hl).1).elim hnd hq
  have he : T.leaves q = {i} := by
    obtain ⟨l,hl⟩ := T.leafBelow q
    have hli := mem_singleton.mp (hsub hl)
    subst l
    exact Subset.antisymm hsub (singleton_subset_iff.mpr hl)
  exact avoid_simple h (proper hp hqp) he (proper hp (inLeaves.mp hjp).1)
    (inLeaves.mp hjp).2 hij hv (T.self q) hvq

lemma many_lower (hp : p ≠ T.root) (hr : Below T δ p) (hc : 2 < (T.leaves p).card) :
    2 ≤ δ p := by
  by_contra! hl
  have hc' : 1 < (T.leaves p).card := by omega
  obtain ⟨i,hi,x,hx,hxp⟩ := top_rep h hp hr hc'
  obtain ⟨y,hy,hne⟩ := colleague h hp hi hx
  have hJ : p ∈ T.J p x y := inJ.mpr ⟨T.self p,Or.inl hxp⟩
  obtain ⟨d,hd⟩ := frontier_one h hp hr hc' hl hi hx hy hne hJ
  have hf : d ∈ T.frontier p x y := by simp [hd]
  have hdp := (inFr.mp hf).1
  have hdr := proper hp hdp
  have hcharge := h.charge hp hi hx hy hne hJ
  rw [hd,sum_singleton] at hcharge
  have hdl : δ d < 3 := by
    linarith [Nat.cast_nonneg (α := ℚ) (T.free p x y).card]
  obtain ⟨j,hj,u,hu,hup⟩ := get_rep h hdr (on_frontier hr hf)
  let B := univ.filter fun k : I => k ∉ T.down d ∧ (T.sep j ∩ T.bag k).Nonempty
  have hm : T.par d ∈ B := mem_filter.mpr
    ⟨mem_univ _,T.par_out hdr,⟨u,mem_inter.mpr ⟨hu,hup⟩⟩⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image B (fun k => (T.down k).card) ⟨_,hm⟩
  obtain ⟨hkn,v,hv⟩ := (mem_filter.mp hk).2
  obtain ⟨hv,hvk⟩ := mem_inter.mp hv
  have hdk := far_side h hp hr hc hl hi hx hy hJ hd hj hv hkn hvk
  have hjd := (inLeaves.mp hj).1
  have hvd := (T.crossing hjd hkn (inSep.mp hv).1 hvk).1
  refine exterior h hdr (deeper hr hdp) hdl hj hv hvd ?_
  intro w hw q hqn hwq
  have hdq := far_side h hp hr hc hl hi hx hy hJ hd hj hw hqn hwq
  have hqk : q ∈ T.down k := by
    rcases T.chain hdq hdk with he|he
    · exact he
    by_contra hn
    have hq : q ∈ B := mem_filter.mpr ⟨mem_univ _,hqn,⟨w,mem_inter.mpr ⟨hw,hwq⟩⟩⟩
    exact (hmax q hq).not_gt (card_lt he (by rintro rfl; exact hn (T.self _)))
  exact hitBetween (T.trans hdq hjd) hqk (inSep.mp hv).1 hvk

lemma good_all (p : I) (hp : p ≠ T.root) : Good T δ p := by
  induction p using WellFounded.induction
    (InvImage.wf (fun p => (T.down p).card) Nat.lt_wfRel.wf) with
  | h p ih =>
    have hr : Below T δ p := fun q hq hn => ih q (card_lt hq hn) (proper hp hq)
    by_cases hc : 2 < (T.leaves p).card
    · have hl := many_lower h hp hr hc
      exact ⟨by linarith,fun hlt => (hl.not_gt hlt).elim⟩
    refine ⟨?_,fun _ => le_of_not_gt hc⟩
    by_cases hh : (T.leaves p).card = 2
    · exact two_lower h hp hr hh
    have hpos := card_pos.mpr (T.leafBelow p)
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (T.leaves p).card = 1 by omega)
    exact simple_bound h hp hi

end Branch

theorem branch_bound {T : Frame I V} {t : ℚ} {δ : I → ℚ}
    (h : Inputs T t δ) {p : I} (hp : p ≠ T.root) : (3 : ℚ) / 2 ≤ δ p :=
  (Branch.good_all h p hp).1

end Tough

open Finset
namespace Tough
open Tough.Frame

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable {T : Frame I V} {t : ℚ} {cap : Finset V → ℚ}

theorem Economy.upper (h : Economy T t cap) {p : I} (hp : p ≠ T.root) :
    T.deficit cap p + t ≤ (T.a p : ℚ) := by
  obtain ⟨w,hw,hw'⟩ := T.fresh hp
  have hn : (T.region p).Nonempty :=
    ⟨w,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨p,T.self p,hw⟩,hw'⟩⟩
  unfold Frame.deficit
  linarith only [h.low hn]

theorem Economy.simple (h : Economy T t cap) {p i : I} (hp : p ≠ T.root) (hi : i ∈ T.leaves p)
    (hs : ∀ v ∈ T.down p, ∀ w ∈ T.bag v, w ∉ T.bag (T.par p) → w ∈ T.bag i) :
    (((T.bag i ∩ T.bag (T.par p)).card : ℕ) : ℚ) ≤ T.deficit cap p + t := by
  have hu : T.region p ⊆ T.bag i := by
    intro w hw
    obtain ⟨hw,hw'⟩ := mem_sdiff.mp hw
    obtain ⟨v,hv,hvw⟩ := mem_biUnion.mp hw
    exact hs v hv w hvw hw'
  have hb : T.bag i ∩ T.bag (T.par p) ⊆ T.sep p ∩ T.label p := by
    intro w hw
    obtain ⟨hw,hw'⟩ := mem_inter.mp hw
    exact mem_inter.mpr ⟨inSep.mpr ⟨topHit (inLeaves.mp hi).1 hw hw' hp,hw'⟩,
      inLabel.mpr ⟨i,hi,hw⟩⟩
  have ha : ((T.bag i ∩ T.bag (T.par p)).card : ℚ) ≤ T.a p := by
    exact_mod_cast (show (T.bag i ∩ T.bag (T.par p)).card ≤ T.a p from card_le_card hb)
  unfold Frame.deficit
  linarith only [ha,h.one hu]

namespace Frame

omit [Fintype V] in
lemma region_confined {p i : I} {w : V} (hw : w ∈ T.region p) (hi : w ∈ T.bag i) :
    i ∈ T.down p := by
  obtain ⟨hw,hw'⟩ := mem_sdiff.mp hw
  obtain ⟨j,hj,hjw⟩ := mem_biUnion.mp hw
  by_contra h
  exact hw' (T.crossing hj h hjw hi).2

omit [Fintype V] in
lemma region_mono {p d : I} (hp : p ≠ T.root) (hd : d ∈ T.down p) :
    T.region d ⊆ T.region p := by
  intro w hw
  obtain ⟨j,hj,hjw⟩ := mem_biUnion.mp (mem_sdiff.mp hw).1
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,T.trans hd hj,hjw⟩,
    fun h => T.par_out hp (T.trans hd (region_confined hw h))⟩

omit [Fintype V] in
lemma J_zone {p i : I} {x y w : V} (hi : i ∈ T.J p x y) (hw : w ∈ T.bag i) :
    w ∈ T.zone x y :=
  mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(inJ.mp hi).2⟩,hw⟩

end Frame

omit [Fintype V] in
lemma Frame.region_count {p i : I} {x y : V}
    (hp : p ≠ T.root) (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i) (hy : y ∈ T.sep i)
    (hJ : p ∈ T.J p x y) :
    ((T.J p x y).biUnion T.bag \ T.bag (T.par p)).card +
      (∑ d ∈ T.frontier p x y, (T.region d).card) ≤ (T.region p).card := by
  let H := (T.J p x y).biUnion T.bag \ T.bag (T.par p)
  let F := T.frontier p x y
  have hpw : (F : Set I).PairwiseDisjoint T.region := by
    intro d hd e he hne
    apply disjoint_left.mpr
    intro w hwd hwe
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_sdiff.mp hwd).1
    exact hne (frontier_apart hi hx hy hJ hd he (region_confined hwd hj) (region_confined hwe hj))
  have hdis : Disjoint H (F.biUnion T.region) := by
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨j,hj,hjw⟩ := mem_biUnion.mp (mem_sdiff.mp hw).1
    obtain ⟨d,hd,hwd⟩ := mem_biUnion.mp hw'
    exact frontier_excludes hi hx hy hJ hd (region_confined hwd hjw) hj
  have hsub : H ∪ F.biUnion T.region ⊆ T.region p := by
    intro w hw
    rcases mem_union.mp hw with h | h
    · obtain ⟨hw,hw'⟩ := mem_sdiff.mp h
      obtain ⟨j,hj,hjw⟩ := mem_biUnion.mp hw
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,(inJ.mp hj).1,hjw⟩,hw'⟩
    · obtain ⟨d,hd,hw⟩ := mem_biUnion.mp h
      exact region_mono hp (inFr.mp hd).1 hw
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis, card_biUnion hpw] at hcard
  exact hcard

lemma Economy.union_cap (h : Economy T t cap) (F : Finset I) :
    cap (F.biUnion T.region) ≤ ∑ i ∈ F, cap (T.region i) := by
  induction F using Finset.induction_on with
  | empty => simp [h.empty]
  | @insert i F hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (h.sub _ _).trans (add_le_add le_rfl ih)

/-- Outside the bags meeting either selected endpoint, the branch is
covered by its frontier regions. The remaining vertices sit across the
parent separator from the whole branch. -/
lemma Economy.branch_cap (h : Economy T t cap) {p i : I} {x y : V}
    (hp : p ≠ T.root) (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i) (hy : y ∈ T.sep i)
    (hne : x ≠ y) (hJ : p ∈ T.J p x y) :
    cap (T.region p) - (∑ d ∈ T.frontier p x y, cap (T.region d)) < 2 + 2*t := by
  let W := (univ \ T.zone x y) \ T.region p
  let F := T.frontier p x y
  have hcov : univ \ T.zone x y ⊆ W ∪ F.biUnion T.region := by
    intro w hw
    by_cases hwr : w ∈ T.region p
    · obtain ⟨j,hj,hjw⟩ := mem_biUnion.mp (mem_sdiff.mp hwr).1
      have hzone := (mem_sdiff.mp hw).2
      have hnj : j ∉ T.J p x y := fun h => hzone (J_zone h hjw)
      obtain ⟨d,hd,hjd⟩ := frontier_covers hp hj hJ hnj
      have hnd : w ∉ T.bag (T.par d) := fun h => hzone (J_zone (inFr.mp hd).2.2.2 h)
      exact mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_sdiff.mpr
        ⟨mem_biUnion.mpr ⟨j,hjd,hjw⟩,hnd⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hw,hwr⟩)
  have hd : Disjoint (W ∪ T.region p) (T.sep p) := by
    apply disjoint_left.mpr
    intro w hw hsep
    rcases mem_union.mp hw with h1 | h1
    · exact (mem_sdiff.mp (mem_sdiff.mp h1).1).2 (J_zone hJ (inSep.mp hsep).1)
    · exact (mem_sdiff.mp h1).2 (inSep.mp hsep).2
  have hsep : cap W + cap (T.region p) ≤ cap (W ∪ T.region p) := by
    apply h.sep
    intro j w hw v hv hwj hvj
    obtain ⟨hw, hwr⟩ := mem_sdiff.mp hw
    have hj := region_confined hv hvj
    have hwpar : w ∈ T.bag (T.par p) := by
      by_contra hn
      exact hwr (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,hj,hwj⟩,hn⟩)
    exact (mem_sdiff.mp hw).2 (J_zone hJ (topHit hj hwj hwpar hp))
  have hcap := hsep.trans (h.budget hp hd)
  have hwit := h.witness (proper hp (inLeaves.mp hi).1) (inLeaves.mp hi).2 hx hy hne
  have hu := (h.mono hcov).trans ((h.sub _ _).trans (add_le_add le_rfl (h.union_cap F)))
  change cap (T.region p) - (∑ d ∈ F, cap (T.region d)) < 2 + 2*t
  linarith only [hcap, hwit, hu]

theorem Economy.charge (h : Economy T t cap) {p i : I} {x y : V}
    (hp : p ≠ T.root) (hi : i ∈ T.leaves p) (hx : x ∈ T.sep i) (hy : y ∈ T.sep i)
    (hne : x ≠ y) (hJ : p ∈ T.J p x y) :
    (∑ D ∈ T.frontier p x y, T.deficit cap D) + ((T.free p x y).card : ℚ) <
      T.deficit cap p + 1 := by
  have hm := mass hp hi hx hy hJ h.disjoint
  have hc := region_count hp hi hx hy hJ
  have hm' := congrArg (Nat.cast : ℕ → ℚ) hm
  have hc' := Nat.cast_le (α := ℚ) |>.mpr hc
  push_cast at hm' hc'
  have hl := h.leafsize (proper hp (inLeaves.mp hi).1) (inLeaves.mp hi).2
  have hb := h.branch_cap hp hi hx hy hne hJ
  simp only [Frame.deficit, sum_sub_distrib, sum_add_distrib]
  linarith only [hm', hc', hl, hb]

end Tough

open Finset
namespace Tough
open Tough.Frame
variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]

theorem two_lt (T : Frame I V) (t : ℚ) (ht : 1 < t)
    {q : I} (hq : q ≠ T.root) (_hdown : T.down q = univ.erase T.root) (hq' : ¬ T.Leaf q)
    (hsep : ∀ {i : I}, i ≠ T.root → T.Leaf i → 2 * t ≤ ((T.sep i).card : ℚ))
    (hdis : ∀ {i j : I}, i ≠ T.root → T.Leaf i → j ≠ T.root → T.Leaf j →
      i ≠ j → Disjoint (T.bag i) (T.bag j))
    (htrap : ∀ {i : I} {x y : V}, i ≠ T.root → T.Leaf i → x ∈ T.sep i → y ∈ T.sep i → x ≠ y →
      ((T.trap i x y).card : ℚ) < t + 2 ∧ ∀ w, T.Covered w x y → w ∈ T.bag i) :
    2 < t := by
  classical
  let S := univ.filter fun v : I => v ≠ T.root ∧ ¬ T.Leaf v
  obtain ⟨p,hpS,hpmin⟩ := exists_min_image S (fun v => (T.down v).card)
    ⟨q,mem_filter.mpr ⟨mem_univ _, hq, hq'⟩⟩
  obtain ⟨hp,hpLeaf⟩ := (mem_filter.mp hpS).2
  have hdLeaf {d : I} (hd : d ∈ T.down p) (hne : d ≠ p) : T.Leaf d := by
    by_contra hn
    exact (hpmin d (mem_filter.mpr ⟨mem_univ _, proper hp hd, hn⟩)).not_gt
      (Frame.card_lt hd hne)
  obtain ⟨w,hwp,hout⟩ := T.fresh hp
  obtain ⟨j,hj,hjp,huniq⟩ : ∃ j ∈ T.down p, j ≠ p ∧
      ∀ v, w ∈ T.bag v → v = p ∨ v = j := by
    have hc {v : I} (hw : w ∈ T.bag v) : v ∈ T.down p := by
      by_contra hn
      exact hout (T.crossing (T.self p) hn hwp hw).2
    by_cases h : ∃ v, w ∈ T.bag v ∧ v ≠ p
    · obtain ⟨j,hwj,hjp⟩ := h
      have hj := hc hwj
      refine ⟨j,hj,hjp,fun v hv => ?_⟩
      by_cases hvp : v = p
      · exact Or.inl hvp
      right
      by_contra hvj
      have hv' := hc hv
      exact disjoint_left.mp (hdis (proper hp hv') (hdLeaf hv' hvp)
        (proper hp hj) (hdLeaf hj hjp) hvj) hv hwj
    · obtain ⟨j,hj⟩ := T.leafBelow p
      obtain ⟨hjd,hjl⟩ := inLeaves.mp hj
      exact ⟨j,hjd,fun he => hpLeaf (he ▸ hjl),
        fun v hv => Or.inl (by by_contra hn; exact h ⟨v,hv,hn⟩)⟩
  have hjr := proper hp hj
  have hjl := hdLeaf hj hjp
  have hpar : T.par j = p := by
    by_contra hne
    have hl := hdLeaf (T.step hj hjp) hne
    have h := leaf_self hl (T.par_mem hjr)
    exact T.par_out hjr (by rw [← h]; exact T.self _)
  have hsize : 2 < (T.sep j).card := by
    have hr : (2 : ℚ) < (T.sep j).card := by linarith only [hsep hjr hjl, ht]
    exact_mod_cast hr
  have he : 1 < ((T.sep j).erase w).card := by
    by_cases h : w ∈ T.sep j
    · have := card_erase_add_one h
      omega
    · rw [erase_eq_of_notMem h]
      omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp he
  obtain ⟨hxw,hx⟩ := mem_erase.mp hx
  obtain ⟨hyw,hy⟩ := mem_erase.mp hy
  obtain ⟨htop,hcovered⟩ := htrap hjr hjl hx hy hxy
  have hcw : T.Covered w x y := by
    intro v hv
    rcases huniq v hv with h | h
    · rw [h, ← hpar]
      exact Or.inl (inSep.mp hx).2
    · rw [h]
      exact Or.inl (inSep.mp hx).1
  obtain ⟨z,hz,hzout⟩ := T.fresh hjr
  have hcz : T.Covered z x y := by
    intro v hv
    have hd : v ∈ T.down j := by
      by_contra hn
      exact hzout (T.crossing (T.self j) hn hz hv).2
    rw [leaf_self hjl hd]
    exact Or.inl (inSep.mp hx).1
  have hwz : w ≠ z := fun he => hzout (by rw [← he,hpar]; exact hwp)
  have hxz : x ≠ z := fun he => hzout (he ▸ (inSep.mp hx).2)
  have hyz : y ≠ z := fun he => hzout (he ▸ (inSep.mp hy).2)
  have hsub : ({x,y,w,z} : Finset V) ⊆ T.trap j x y := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    unfold Frame.trap
    apply mem_filter.mpr
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨(inSep.mp hx).1,fun _ h => Or.inl h⟩
    · exact ⟨(inSep.mp hy).1,fun _ h => Or.inr h⟩
    · exact ⟨hcovered _ hcw,hcw⟩
    · exact ⟨hz,hcz⟩
  have hc : ({x,y,w,z} : Finset V).card = 4 := by
    simp [hxy,hxw,hxz,hyw,hyz,hwz]
  have hc' : (4 : ℚ) ≤ (T.trap j x y).card :=
    by exact_mod_cast hc.symm.trans_le (card_le_card hsub)
  linarith only [htop,hc']

end Tough

namespace Tough

open OMA.S_arxiv_2603_05100

/-- The full half-threshold statement, including the earlier interval up to one. -/
theorem half (n : ℕ) (G : SimpleGraph (Fin n)) (t : ℚ) (hn : G ≠ ⊤)
    (hc : Chordal G) (ht : 1/2 < t) : ¬ MinimallyTough G t := by
  intro hm
  obtain ⟨I,fi,de,T,hcl,he,hv,ha,q,hq,hd⟩ := clique_tree H2 n G hn hc
  have H : System G T t := ⟨ht,hm,hcl,he,hv,ha⟩
  obtain ⟨s,hs,hroot⟩ := T.root_private ha hq hd
  have hr : Solo T T.root s := ⟨hs,hroot⟩
  have hz := T.zero_root_child hq hd fun i hi hl => H.apart hi hl hr hi
  have hq' : ¬T.Leaf q := by
    intro hl
    obtain ⟨w,hw⟩ := card_pos.mp (Nat.zero_lt_of_lt (H.sep_two hq))
    have hout := T.par_out hq
    rw [hd] at hout
    have eq : T.par q = T.root := by simpa using hout
    obtain ⟨h1,h2⟩ := mem_inter.mp hw
    exact disjoint_left.mp (H.apart hq hl hr hq) h1 (by rwa [eq] at h2)
  obtain ⟨i,hi⟩ := T.leafBelow q
  have h1 := H.above_one (Frame.proper hq (Frame.inLeaves.mp hi).1) (Frame.inLeaves.mp hi).2
  have hs' : ∀ {i}, i ≠ T.root → T.Leaf i → 2*t ≤ ((T.sep i).card : ℚ) :=
    fun hp _ => H.sep_big hp
  have h2 := two_lt T t h1 hq hd hq' hs' H.disj H.trap
  have e := H.economy h2
  have h : Inputs T t (T.deficit (cap G t)) :=
    ⟨h2,H.leafsize,hs',H.disj,H.trap,H.dom,e.upper,e.simple,e.charge⟩
  have hlower := branch_bound h hq
  have hupper := h.upper hq
  rw [hz,Nat.cast_zero] at hupper
  linarith

end Tough

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_05100.main := by
  intro n G t hn hc ht
  exact Tough.half n G t hn hc (by linarith)


