import OMAStatements.S_mo_339700

/-!
# A continuum of countable interval-isomorphic distributive lattices

Question by Sudharsan Rajendiran: https://mathoverflow.net/questions/339700.
Constructed with Codex by PEIWEIWU-AYS.

Given a set of natural numbers, choose finite posets according to the widths of their
diamond intervals. Take infinitely many copies of each permitted finite factor.
The clopen upper sets of this product form a countable distributive lattice. A nonempty
clopen convex patch is a finite permitted factor times a cofinite product, hence is
isomorphic to the whole product. This gives a copy of the lattice in each of its proper
nondegenerate intervals (and trivially in the full interval). Prime-filter reconstruction
recovers the product order and the original set of diamond widths from the lattice.
-/


namespace OMA.S_mo_339700.FiniteIntervals

def DiamondAt {α : Type*} [PartialOrder α] (n : ℕ) (a b : α) : Prop :=
  a < b ∧ Nonempty (Fin n ≃ Set.Ioo a b) ∧ ∀ x y : Set.Ioo a b, x ≤ y → x = y

def Allowed (S : Set ℕ) (α : Type*) [PartialOrder α] : Prop :=
  ∀ (n : ℕ) (a b : α), DiamondAt (n+3) a b → n ∈ S

private theorem transfer {α β : Type*} [PartialOrder α] [PartialOrder β]
    {n : ℕ} {a b : α} {c d : β} (h : DiamondAt n a b)
    (hcd : c < d) (e : Set.Ioo a b ≃o Set.Ioo c d) : DiamondAt n c d := by
  obtain ⟨_, ⟨f⟩, hf⟩ := h
  refine ⟨hcd, ⟨f.trans e.toEquiv⟩, ?_⟩
  intro x y hxy
  exact e.symm.injective (hf _ _ (e.symm.monotone hxy))

theorem diamondAt_map {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) {n : ℕ} {a b : α} (h : DiamondAt n a b) :
    DiamondAt n (e a) (e b) := by
  apply transfer h (e.strictMono h.1)
  exact { toFun := fun x => ⟨e x.val,e.strictMono x.2.1,e.strictMono x.2.2⟩
          invFun := fun x => ⟨e.symm x.val, by simpa using e.symm.strictMono x.2.1, by simpa using e.symm.strictMono x.2.2⟩
          left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
          right_inv := fun _ => Subtype.ext (e.apply_symm_apply _)
          map_rel_iff' := e.le_iff_le }

theorem allowed_congr {α β : Type*} [PartialOrder α] [PartialOrder β]
    {S : Set ℕ} (e : α ≃o β) (h : Allowed S α) : Allowed S β :=
  fun n _ _ h' => h n _ _ (diamondAt_map e.symm h')

theorem allowed_convex {α : Type*} [PartialOrder α] {S : Set ℕ}
    (h : Allowed S α) (D : Set α) (hD : D.OrdConnected) : Allowed S D := by
  intro n a b hab
  apply h n a.val b.val
  apply transfer (c := a.val) (d := b.val) hab hab.1
  refine { toFun := fun x => ⟨x.val.val, x.property⟩
           invFun := fun x => ⟨⟨x.val, hD.out a.property b.property ⟨x.property.1.le, x.property.2.le⟩⟩, x.property⟩
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           map_rel_iff' := Iff.rfl }

private theorem axis {α β : Type*} [PartialOrder α] [PartialOrder β]
    {n : ℕ} {a b : α} {c : β} (h : DiamondAt n (a,c) (b,c)) : DiamondAt n a b := by
  have hh : a < b := lt_of_le_of_ne h.1.le.1 (fun he => h.1.ne (by rw [he]))
  apply transfer h hh
  have heq (x : Set.Ioo (a,c) (b,c)) : x.val.2 = c :=
    le_antisymm x.2.2.le.2 x.2.1.le.2
  have strict (x : Set.Ioo (a,c) (b,c)) : x.val.1 ∈ Set.Ioo a b := by
    exact ⟨lt_of_le_of_ne x.2.1.le.1 (fun hh => x.2.1.ne (Prod.ext hh (heq x).symm)),
      lt_of_le_of_ne x.2.2.le.1 (fun hh => x.2.2.ne (Prod.ext hh (heq x)))⟩
  refine { toFun := fun x => ⟨x.val.1, strict x⟩
           invFun := fun x => ⟨(x.val,c), ?_⟩
           left_inv := fun x => Subtype.ext (Prod.ext rfl (heq x).symm)
           right_inv := fun x => rfl
           map_rel_iff' := ?_ }
  · exact ⟨lt_of_le_of_ne ⟨x.2.1.le, le_rfl⟩ (fun hh => x.2.1.ne (congrArg Prod.fst hh)),
      lt_of_le_of_ne ⟨x.2.2.le, le_rfl⟩ (fun hh => x.2.2.ne (congrArg Prod.fst hh))⟩
  · intro x y
    exact ⟨fun hh => ⟨hh, by rw [heq x, heq y]⟩, fun hh => hh.1⟩

private theorem not_two_axes {α β : Type*} [PartialOrder α] [PartialOrder β]
    {n : ℕ} {a b : α} {c d : β} (hab : a < b) (hcd : c < d)
    (h : DiamondAt (n+3) (a,c) (b,d)) : False := by
  obtain ⟨_, ⟨e⟩, discrete⟩ := h
  have fst_end (x : α) (hax : a ≤ x) (hxb : x ≤ b) : x = a ∨ x = b := by
    by_contra! hmid
    have hax' : a < x := lt_of_le_of_ne hax (Ne.symm hmid.1)
    let u : Set.Ioo (a,c) (b,d) := ⟨(x,c), lt_of_le_of_ne ⟨hax, le_rfl⟩ (fun hh => hax'.ne (congrArg Prod.fst hh)),
      lt_of_le_of_ne ⟨hxb,hcd.le⟩ (fun hh => hcd.ne (congrArg Prod.snd hh))⟩
    let v : Set.Ioo (a,c) (b,d) := ⟨(b,c), lt_of_le_of_ne ⟨hab.le, le_rfl⟩ (fun hh => hab.ne (congrArg Prod.fst hh)),
      lt_of_le_of_ne ⟨le_rfl,hcd.le⟩ (fun hh => hcd.ne (congrArg Prod.snd hh))⟩
    exact hmid.2 (congrArg (fun z : Set.Ioo (a,c) (b,d) => z.val.1) (discrete u v ⟨hxb,le_rfl⟩))
  have snd_end (y : β) (hcy : c ≤ y) (hyd : y ≤ d) : y = c ∨ y = d := by
    by_contra! hmid
    have hcy' : c < y := lt_of_le_of_ne hcy (Ne.symm hmid.1)
    let u : Set.Ioo (a,c) (b,d) := ⟨(a,y), lt_of_le_of_ne ⟨le_rfl,hcy⟩ (fun hh => hcy'.ne (congrArg Prod.snd hh)),
      lt_of_le_of_ne ⟨hab.le,hyd⟩ (fun hh => hab.ne (congrArg Prod.fst hh))⟩
    let v : Set.Ioo (a,c) (b,d) := ⟨(a,d), lt_of_le_of_ne ⟨le_rfl,hcd.le⟩ (fun hh => hcd.ne (congrArg Prod.snd hh)),
      lt_of_le_of_ne ⟨hab.le,le_rfl⟩ (fun hh => hab.ne (congrArg Prod.fst hh))⟩
    exact hmid.2 (congrArg (fun z : Set.Ioo (a,c) (b,d) => z.val.2) (discrete u v ⟨le_rfl,hyd⟩))
  have two (x : Set.Ioo (a,c) (b,d)) : x.val = (a,d) ∨ x.val = (b,c) := by
    obtain h1|h1 := fst_end x.val.1 x.2.1.le.1 x.2.2.le.1 <;>
      obtain h2|h2 := snd_end x.val.2 x.2.1.le.2 x.2.2.le.2
    · exact (x.2.1.ne (Prod.ext h1 h2).symm).elim
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
    · exact (x.2.2.ne (Prod.ext h1 h2)).elim
  let zero : Fin (n+3) := ⟨0,by omega⟩
  let one : Fin (n+3) := ⟨1,by omega⟩
  let two' : Fin (n+3) := ⟨2,by omega⟩
  have inj : Function.Injective (fun i => (e i).val) := Subtype.val_injective.comp e.injective
  have h01 : (e zero).val ≠ (e one).val := fun z => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val (inj z))
  have h02 : (e zero).val ≠ (e two').val := fun z => (by decide : (0:ℕ) ≠ 2) (congrArg Fin.val (inj z))
  have h12 : (e one).val ≠ (e two').val := fun z => (by decide : (1:ℕ) ≠ 2) (congrArg Fin.val (inj z))
  rcases two (e zero) with z|z <;> rcases two (e one) with o|o <;> rcases two (e two') with t|t <;> grind

theorem allowed_prod {α β : Type*} [PartialOrder α] [PartialOrder β] {S : Set ℕ}
    (hα : Allowed S α) (hβ : Allowed S β) : Allowed S (α × β) := by
  rintro n ⟨a,c⟩ ⟨b,d⟩ h
  by_cases hcd : c = d
  · subst d
    exact hα _ _ _ (axis h)
  by_cases hab : a = b
  · subst b
    have hs := diamondAt_map (OrderIso.prodComm (α := α) (β := β)) h
    change DiamondAt (n+3) (c,a) (d,a) at hs
    exact hβ _ _ _ (axis hs)
  exact (not_two_axes (lt_of_le_of_ne h.1.le.1 hab) (lt_of_le_of_ne h.1.le.2 hcd) h).elim

noncomputable def splitAt {ι : Type*} (P : ι → Type*) [∀ i, PartialOrder (P i)] (i : ι) :
    (∀ j, P j) ≃o (P i × ∀ j : {j // j ≠ i}, P j.val) := by
  classical
  refine { Equiv.piSplitAt i P with map_rel_iff' := ?_ }
  intro x y
  exact ⟨fun h j => by by_cases hj : j = i; subst j; exact h.1; exact h.2 ⟨j,hj⟩,
    fun h => ⟨h i, fun j => h j.val⟩⟩

theorem allowed_pi {ι : Type*} {P : ι → Type*} [∀ i, PartialOrder (P i)] {S : Set ℕ}
    (hP : ∀ i, Allowed S (P i)) : Allowed S (∀ i, P i) := by
  classical
  intro n a b h
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! hall
    exact h.1.ne (funext hall)
  have h' := diamondAt_map (splitAt P i) h
  let ar : ∀ j : {j // j ≠ i}, P j.val := fun j => a j.val
  let br : ∀ j : {j // j ≠ i}, P j.val := fun j => b j.val
  change DiamondAt (n+3) (a i, ar) (b i, br) at h'
  by_cases hr : ar = br
  · rw [← hr] at h'
    exact hP i _ _ _ (axis h')
  exact (not_two_axes (lt_of_le_of_ne (h.1.le i) hi) (lt_of_le_of_ne h'.1.le.2 hr) h').elim

/-- A bounded poset whose only proper interior elements are the marked, incomparable points. -/
inductive Diamond (n : ℕ)
  | bot | mid (i : Fin n) | top
  deriving Fintype, DecidableEq

namespace Diamond

private def rel {n : ℕ} : Diamond n → Diamond n → Prop
  | bot, _ => True
  | _, top => True
  | mid i, mid j => i = j
  | _, _ => False

instance (n : ℕ) : PartialOrder (Diamond n) where
  le := rel
  le_refl := by intro x; cases x <;> simp [rel]
  le_trans := by intro x y z; cases x <;> cases y <;> cases z <;> simp_all [rel]
  le_antisymm := by intro x y; cases x <;> cases y <;> simp_all [rel]

instance (n : ℕ) : Inhabited (Diamond n) := ⟨bot⟩

private theorem chain_endpoints {n : ℕ} {a x b : Diamond n} (hax : a < x) (hxb : x < b) :
    a = bot ∧ b = top := by
  have hax' : rel a x ∧ ¬ rel x a := ⟨hax.le, hax.not_ge⟩
  have hxb' : rel x b ∧ ¬ rel b x := ⟨hxb.le,hxb.not_ge⟩
  cases a <;> cases x <;> cases b <;> simp_all [rel]

private theorem between {n : ℕ} (i : Fin n) : mid i ∈ Set.Ioo (bot : Diamond n) top :=
  ⟨lt_of_le_not_ge (by trivial : rel bot (mid i)) (by simp [rel] : ¬ rel (mid i) bot),
    lt_of_le_not_ge (by trivial : rel (mid i) top) (by simp [rel] : ¬ rel top (mid i))⟩

private def middleEquiv (n : ℕ) : Fin n ≃ Set.Ioo (bot : Diamond n) top where
  toFun i := ⟨mid i, between i⟩
  invFun x := match x with
    | ⟨bot,h⟩ => False.elim (lt_irrefl _ h.1)
    | ⟨mid i,_⟩ => i
    | ⟨top,h⟩ => False.elim (lt_irrefl _ h.2)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x,h⟩
    cases x with
    | bot => exact (lt_irrefl _ h.1).elim
    | mid i => rfl
    | top => exact (lt_irrefl _ h.2).elim

theorem diamondAt_diamond (n : ℕ) : DiamondAt n (bot : Diamond n) top := by
  refine ⟨lt_of_le_not_ge (by trivial : rel (bot : Diamond n) top) (by simp [rel] : ¬rel (top : Diamond n) bot),
    ⟨middleEquiv n⟩, ?_⟩
  rintro x y h
  obtain ⟨i,rfl⟩ := (middleEquiv n).surjective x
  obtain ⟨j,rfl⟩ := (middleEquiv n).surjective y
  change i = j at h
  rw [h]

theorem allowed_diamond {S : Set ℕ} {n : ℕ} (hn : n ∈ S) : Allowed S (Diamond (n+3)) := by
  rintro k a b ⟨_, ⟨e⟩, _⟩
  obtain ⟨ha,hb⟩ := chain_endpoints (e 0).2.1 (e 0).2.2
  subst a
  subst b
  have h := Fintype.card_congr (e.trans (middleEquiv (n+3)).symm)
  simp only [Fintype.card_fin] at h
  rwa [show k = n by omega]

end Diamond

theorem diamondAt_prod_const {α β : Type*} [PartialOrder α] [PartialOrder β]
    {n : ℕ} {a b : α} (h : DiamondAt n a b) (c : β) : DiamondAt n (a,c) (b,c) := by
  have strict (x : Set.Ioo (a,c) (b,c)) : x.val.1 ∈ Set.Ioo a b := by
    have h2 := le_antisymm x.2.2.le.2 x.2.1.le.2
    exact ⟨lt_of_le_of_ne x.2.1.le.1 (fun hh => x.2.1.ne (Prod.ext hh h2.symm)),
      lt_of_le_of_ne x.2.2.le.1 (fun hh => x.2.2.ne (Prod.ext hh h2))⟩
  apply transfer h (lt_of_le_of_ne (show (a,c) ≤ (b,c) from ⟨h.1.le,le_rfl⟩) (fun hh => h.1.ne (congrArg Prod.fst hh)))
  refine { toFun := fun x => ⟨(x.val,c),?_⟩
           invFun := fun x => ⟨x.val.1, strict x⟩
           left_inv := fun _ => rfl
           right_inv := fun x => Subtype.ext (Prod.ext rfl (le_antisymm x.2.1.le.2 x.2.2.le.2))
           map_rel_iff' := ?_ }
  · exact ⟨lt_of_le_of_ne ⟨x.2.1.le,le_rfl⟩ (fun hh => x.2.1.ne (congrArg Prod.fst hh)),
      lt_of_le_of_ne ⟨x.2.2.le,le_rfl⟩ (fun hh => x.2.2.ne (congrArg Prod.fst hh))⟩
  · intro x y
    exact ⟨fun hh => hh.1, fun hh => ⟨hh,le_rfl⟩⟩

theorem diamondAt_pi_single {ι : Type*} {P : ι → Type*} [∀ i, PartialOrder (P i)] (i : ι)
    (base : ∀ j, P j) {n : ℕ} {a b : P i} (h : DiamondAt n a b) :
    ∃ u v : ∀ j, P j, DiamondAt n u v :=
  ⟨_, _, diamondAt_map (splitAt P i).symm (diamondAt_prod_const h (fun j : {j // j ≠ i} => base j.val))⟩

end OMA.S_mo_339700.FiniteIntervals

namespace FractalLattices

open OMA.S_mo_339700.FiniteIntervals

/-- Finite nonempty labelled posets satisfying the prescribed interval condition. -/
def Tile (S : Set ℕ) :=
  Σ n : ℕ, {p : PartialOrder (Fin (n+1)) // @Allowed S (Fin (n+1)) p}

/-- The encoded finite set, equipped with its stored order and discrete topology. -/
def Carrier {S : Set ℕ} (t : Tile S) := Fin (t.1 + 1)

instance {S : Set ℕ} (t : Tile S) : PartialOrder (Carrier t) := t.2.1
instance {S : Set ℕ} (t : Tile S) : Fintype (Carrier t) := Fin.fintype _
instance {S : Set ℕ} (t : Tile S) : Nonempty (Carrier t) := ⟨⟨0, Nat.zero_lt_succ _⟩⟩
instance {S : Set ℕ} (t : Tile S) : TopologicalSpace (Carrier t) := ⊥
instance {S : Set ℕ} (t : Tile S) : DiscreteTopology (Carrier t) := ⟨rfl⟩

theorem tileAllowed {S : Set ℕ} (t : Tile S) : Allowed S (Carrier t) := t.2.2

private theorem countableOrders (n : ℕ) : Countable (PartialOrder (Fin n)) := by
  let f : PartialOrder (Fin n) → Fin n → Fin n → Prop := fun p => p.le
  have hi : Function.Injective f := by
    intro p q hp
    apply PartialOrder.ext
    intro x y
    exact Iff.of_eq (congrFun (congrFun hp x) y)
  exact hi.countable

instance (S : Set ℕ) : Countable (Tile S) := by
  let (n : ℕ) : Countable (PartialOrder (Fin n)) := countableOrders n
  unfold Tile
  infer_instance

theorem realizeTile {S : Set ℕ} {A : Type*} [Fintype A] [Nonempty A] [PartialOrder A]
    (h : Allowed S A) : ∃ t : Tile S, Nonempty (A ≃o Carrier t) := by
  classical
  let n := Fintype.card A - 1
  have hn : Fintype.card A = n + 1 := by
    have ht := Fintype.card_pos (α := A)
    dsimp [n]
    omega
  let f : A ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  let p : PartialOrder (Fin (n + 1)) := PartialOrder.lift f.symm f.symm.injective
  let e : @OrderIso A (Fin (n + 1)) _ p.toLE :=
    { toEquiv := f
      map_rel_iff' := by intro x y; change f.symm (f x) ≤ f.symm (f y) ↔ x ≤ y; simp }
  let t : Tile S := ⟨n, p, @allowed_congr A (Fin (n + 1)) _ p S e h⟩
  exact ⟨t, ⟨e⟩⟩

/-- In a compact, second-countable totally disconnected Hausdorff space there
are countably many clopen upper sets, for any chosen order. -/
theorem countableClopenUpperSet (X : Type*) [LE X] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [SecondCountableTopology X] : Countable (ClopenUpperSet X) := by
  let : Countable (TopologicalSpace.Clopens X) :=
    TopologicalSpace.Clopens.countable_iff_secondCountable.mpr inferInstance
  have hi : Function.Injective (@ClopenUpperSet.toClopens X _ _) := by
    intro s t h
    exact SetLike.ext' (congrArg TopologicalSpace.Clopens.carrier h)
  exact hi.countable

theorem countableUpperProduct {ι : Type*} [Countable ι] (S : Set ℕ) (tiles : ι → Tile S) :
    Countable (ClopenUpperSet ((i : ι) → Carrier (tiles i))) :=
  countableClopenUpperSet _

end FractalLattices

namespace FractalLattices

namespace Absorption

variable {κ : Type*}

private abbrev Fiber (c : κ) (s : Finset (κ × ℕ)) (k : κ) :=
  PLift (k = c) ⊕ {n : ℕ // (k, n) ∉ s}

private noncomputable def enumerate (c : κ) (s : Finset (κ × ℕ)) (k : κ) :
    Fiber c s k ≃ ℕ := by
  classical
  let B := s.sup Prod.snd
  have outside (n : ℕ) : (k, B + n + 1) ∉ s := by
    intro h
    have hn : B + n + 1 ≤ B := Finset.le_sup (f := Prod.snd) h
    omega
  let embed (n : ℕ) : Fiber c s k := Sum.inr ⟨B+n+1, outside n⟩
  have inj : Function.Injective embed := by
    intro a b h
    have h1 := Sum.inr.inj h
    have h2 := congrArg Subtype.val h1
    change B+a+1 = B+b+1 at h2
    omega
  letI : Infinite (Fiber c s k) := Infinite.of_injective embed inj
  exact Classical.choice inferInstance

variable (F : κ → Type*) (c : κ) (s : Finset (κ × ℕ))

private abbrev Full := (i : κ × ℕ) → F i.1
private abbrev Rest := (j : {i : κ × ℕ // i ∉ s}) → F j.val.1

private noncomputable def forward (x : Full F) : F c × Rest F s :=
  (x (c, enumerate c s c (.inl ⟨rfl⟩)),
   fun j => x (j.val.1, enumerate c s j.val.1 (.inr ⟨j.val.2, j.property⟩)))

private def read (z : F c × Rest F s) (k : κ) : Fiber c s k → F k
  | .inl ⟨h⟩ => h.symm ▸ z.1
  | .inr n => z.2 ⟨(k,n.val), n.property⟩

private noncomputable def backward (z : F c × Rest F s) : Full F :=
  fun i => read F c s z i.1 ((enumerate c s i.1).symm i.2)

private theorem left_inv (x : Full F) : backward F c s (forward F c s x) = x := by
  funext ⟨k,n⟩
  obtain ⟨j, rfl⟩ := (enumerate c s k).surjective n
  simp only [backward, Equiv.symm_apply_apply]
  cases j with
  | inl h => obtain ⟨rfl⟩ := h; rfl
  | inr n => rfl

private theorem right_inv (z : F c × Rest F s) : forward F c s (backward F c s z) = z := by
  apply Prod.ext
  · simp [forward, backward, read]
  · funext ⟨⟨k,n⟩,hn⟩
    simp [forward, backward, read]

variable [∀ k, PartialOrder (F k)]

private theorem forward_mono : Monotone (forward F c s) :=
  fun _ _ h => ⟨h _,fun _ => h _⟩

private theorem backward_mono : Monotone (backward F c s) := by
  intro z z' hz i
  rcases i with ⟨k,n⟩
  change read F c s z k _ ≤ read F c s z' k _
  cases (enumerate c s k).symm n with
  | inl h => obtain ⟨rfl⟩ := h; exact hz.1
  | inr n => exact hz.2 _

private noncomputable def order : Full F ≃o (F c × Rest F s) where
  toFun := forward F c s
  invFun := backward F c s
  left_inv := left_inv F c s
  right_inv := right_inv F c s
  map_rel_iff' := by
    intro x y
    change forward F c s x ≤ forward F c s y ↔ x ≤ y
    constructor
    · intro h
      simpa only [left_inv] using backward_mono F c s h
    · exact fun h => forward_mono F c s h

variable [∀ k, TopologicalSpace (F k)]

omit [∀ k, PartialOrder (F k)] in
private theorem forward_cont : Continuous (forward F c s) := by
  apply continuous_prodMk.mpr
  exact ⟨continuous_apply _, continuous_pi (fun _ => continuous_apply _)⟩

omit [∀ k, PartialOrder (F k)] in
private theorem backward_cont : Continuous (backward F c s) := by
  apply continuous_pi
  rintro ⟨k,n⟩
  change Continuous (fun z : F c × Rest F s => read F c s z k ((enumerate c s k).symm n))
  cases (enumerate c s k).symm n with
  | inl h => obtain ⟨rfl⟩ := h; exact continuous_fst
  | inr n => exact (continuous_apply _).comp continuous_snd

end Absorption

/-- Apart from finitely many deleted coordinates, the product still contains
countably many copies of each factor, including one extra copy of a specified factor. -/
theorem absorb {κ : Type*} (F : κ → Type*) [∀ k, PartialOrder (F k)]
    [∀ k, TopologicalSpace (F k)] (c : κ) (s : Finset (κ × ℕ)) :
    ∃ e : ((i : κ × ℕ) → F i.1) ≃o
          (F c × ((j : {i : κ × ℕ // i ∉ s}) → F j.val.1)),
        Continuous e ∧ Continuous e.symm :=
  ⟨Absorption.order F c s, Absorption.forward_cont F c s, Absorption.backward_cont F c s⟩

end FractalLattices

namespace FractalLattices
open Set TopologicalSpace
variable {ι : Type} {F : ι → Type} [∀ i, TopologicalSpace (F i)]
  [∀ i, PartialOrder (F i)]
abbrev Head (F : ι → Type) (s : Finset ι) := (i : {i // i ∈ s}) → F i.val
abbrev Tail (F : ι → Type) (s : Finset ι) := (i : {i // i ∉ s}) → F i.val

omit [∀ i, PartialOrder (F i)] in
theorem compact_support [CompactSpace (∀ i, F i)] (D : Set (∀ i, F i)) (hd : IsClopen D) :
    ∃ s : Finset ι, ∀ x ∈ D, ∀ y, (∀ i ∈ s, x i = y i) → y ∈ D := by
  classical
  have chooseBox (x : D) := isOpen_pi_iff.mp hd.isOpen x.val x.property
  choose I U hIo hsub using chooseBox
  let box (x : D) := (I x : Set ι).pi (U x)
  have hopen (x : D) : IsOpen (box x) :=
    isOpen_set_pi (I x).finite_toSet fun i hi => (hIo x i hi).1
  have hcover : D ⊆ ⋃ x : D, box x := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩, ?_⟩
    exact fun i hi => (hIo _ i hi).2
  obtain ⟨t, ht⟩ := hd.isClosed.isCompact.elim_finite_subcover box hopen hcover
  refine ⟨t.biUnion I, ?_⟩
  intro x hx y h
  obtain ⟨z, hz, hbox⟩ := mem_iUnion₂.mp (ht hx)
  apply hsub z
  intro i hi
  rw [← h i (Finset.mem_biUnion.mpr ⟨z, hz, hi⟩)]
  exact hbox i hi

/-- A nonempty clopen convex patch splits into a finite convex poset and the remaining factors. -/
theorem cylinder_patch [∀ i, Nonempty (F i)]
    [CompactSpace (∀ i, F i)] (D : Set (∀ i, F i)) (hd : IsClopen D)
    (hne : D.Nonempty) (hconv : D.OrdConnected) :
    ∃ (s : Finset ι) (A : Set (Head F s)), A.Nonempty ∧ A.OrdConnected ∧
    ∃ e : D ≃o A × Tail F s, Continuous e ∧ Continuous e.symm := by
  classical
  obtain ⟨s, hs⟩ := compact_support D hd
  let split := Homeomorph.piEquivPiSubtypeProd (fun i => i ∈ s) F
  have split_le (x y : ∀ i, F i) : split x ≤ split y ↔ x ≤ y := by
    constructor
    · intro h i
      by_cases hi : i ∈ s
      · exact h.1 ⟨i, hi⟩
      · exact h.2 ⟨i, hi⟩
    · exact fun h => ⟨fun i => h i, fun i => h i⟩
  let base : Tail F s := fun i => Classical.choice (inferInstance : Nonempty (F i.val))
  let ins (a : Head F s) := split.symm (a,base)
  have eins (a : Head F s) : split (ins a) = (a,base) := split.apply_symm_apply _
  let A : Set (Head F s) := ins ⁻¹' D
  have memA (x : ∀ i, F i) : (split x).1 ∈ A ↔ x ∈ D := by
    have eqx (i : ι) (hi : i ∈ s) : ins (split x).1 i = x i :=
      congrFun (congrArg Prod.fst (eins (split x).1)) ⟨i,hi⟩
    exact ⟨fun hx => hs _ hx _ eqx, fun hx => hs _ hx _ (fun i hi => (eqx i hi).symm)⟩
  obtain ⟨x,hx⟩ := hne
  refine ⟨s,A,⟨(split x).1,(memA x).2 hx⟩, ?_, ?_⟩
  · have hmono : Monotone ins := by
      intro a b hab
      apply (split_le _ _).mp
      simp only [eins]
      exact ⟨hab, le_rfl⟩
    exact hconv.preimage_mono hmono
  · let e : D ≃o A × Tail F s := {
      toFun := fun p => (⟨(split p.val).1,(memA _).2 p.property⟩, (split p.val).2)
      invFun := fun p => ⟨split.symm (p.1.val,p.2), (memA _).mp (by simpa using p.1.property)⟩
      left_inv := fun p => Subtype.ext (split.symm_apply_apply p.val)
      right_inv := by
        rintro ⟨⟨a,ha⟩, t⟩
        simp
      map_rel_iff' := by intro p q; exact split_le _ _
    }
    refine ⟨e, ?_, ?_⟩
    · exact (((split.continuous.comp continuous_subtype_val).fst).subtype_mk _).prodMk
        (split.continuous.comp continuous_subtype_val).snd
    · exact (split.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

end FractalLattices

namespace FractalLattices

open Set
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Preorder X] [Preorder Y]

/-- An order isomorphism that is continuous in both directions transports clopen upper sets. -/
def upperCongr (e : X ≃o Y) (hc : Continuous e) (hc' : Continuous e.symm) :
    ClopenUpperSet X ≃o ClopenUpperSet Y where
  toFun s := ⟨⟨e.symm ⁻¹' (s : Set X), s.isClopen.preimage hc'⟩,
    fun _ _ h => s.upper (e.symm.monotone h)⟩
  invFun s := ⟨⟨e ⁻¹' (s : Set Y), s.isClopen.preimage hc⟩,
    fun _ _ h => s.upper (e.monotone h)⟩
  left_inv s := by
    apply SetLike.ext
    intro x
    change e.symm (e x) ∈ s ↔ _
    rw [e.symm_apply_apply]
  right_inv s := by
    apply SetLike.ext
    intro y
    change e (e.symm y) ∈ s ↔ _
    rw [e.apply_symm_apply]
  map_rel_iff' := by
    intro s t
    constructor
    · intro h x hx
      have hx' : e.symm (e x) ∈ s := by simpa using hx
      have ht : e.symm (e x) ∈ t := h (x := e x) hx'
      simpa using ht
    · exact fun h _ hx => h hx

private def restrictUpper (u v w : ClopenUpperSet X) :
    ClopenUpperSet (↑((v : Set X) \ (u : Set X))) :=
  ⟨⟨Subtype.val ⁻¹' (w : Set X), w.isClopen.preimage continuous_subtype_val⟩,
    fun _ _ h => w.upper h⟩

private def extendUpper (u v : ClopenUpperSet X)
    (s : ClopenUpperSet (↑((v : Set X) \ (u : Set X)))) : ClopenUpperSet X := by
  let D : Set X := (v : Set X) \ (u : Set X)
  have hd : IsClopen D := v.isClopen.diff u.isClopen
  have hi : IsClopen (Subtype.val '' (s : Set D)) :=
    ⟨hd.isClosed.isClosedMap_subtype_val _ s.isClopen.isClosed,
     hd.isOpen.isOpenMap_subtype_val _ s.isClopen.isOpen⟩
  refine ⟨⟨(u : Set X) ∪ Subtype.val '' (s : Set D), u.isClopen.union hi⟩, ?_⟩
  intro x y hxy hx
  rcases hx with hx | ⟨z, hz, rfl⟩
  · exact Or.inl (u.upper hxy hx)
  · by_cases hy : y ∈ u
    · exact Or.inl hy
    · have hyD : y ∈ D := ⟨v.upper hxy z.property.1, hy⟩
      exact Or.inr ⟨⟨y, hyD⟩, s.upper (show z ≤ (⟨y, hyD⟩ : D) from hxy) hz, rfl⟩

/-- Restricting to the clopen difference identifies an inclusion interval with
the lattice of clopen upper sets of the induced ordered subspace. -/
def clopenIntervalEquiv (u v : ClopenUpperSet X) (h : u ≤ v) :
    Set.Icc u v ≃o ClopenUpperSet (↑((v : Set X) \ (u : Set X))) where
  toFun w := restrictUpper u v w.val
  invFun s := ⟨extendUpper u v s, fun _ hx => Or.inl hx, by
    rintro x (hx | ⟨z, _, rfl⟩)
    · exact h hx
    · exact z.property.1⟩
  left_inv w := by
    apply Subtype.ext
    apply SetLike.ext
    intro x
    constructor
    · rintro (hx | ⟨z, hz, rfl⟩)
      · exact w.property.1 hx
      · exact hz
    · intro hx
      by_cases hu : x ∈ u
      · exact Or.inl hu
      · exact Or.inr ⟨⟨x, w.property.2 hx, hu⟩, hx, rfl⟩
  right_inv s := by
    apply SetLike.ext
    intro x
    constructor
    · rintro (hx | ⟨z, hz, he⟩)
      · exact (x.property.2 hx).elim
      · have hz' : z = x := Subtype.ext he
        exact hz' ▸ hz
    · intro hx
      exact Or.inr ⟨x, hx, rfl⟩
  map_rel_iff' := by
    intro a b
    constructor
    · intro hab x ha
      by_cases hx : x ∈ u
      · exact b.property.1 hx
      · exact hab (x := ⟨x, a.property.2 ha, hx⟩) ha
    · exact fun hab _ hx => hab hx

end FractalLattices

open Set

namespace FractalLattices

variable {X Y : Type*} [PartialOrder X] [TopologicalSpace X]
  [PartialOrder Y] [TopologicalSpace Y]

private theorem finite_pattern (e : ClopenUpperSet X ≃o ClopenUpperSet Y) (y : Y)
    (s : Finset (ClopenUpperSet X)) :
    ∃ A B : ClopenUpperSet X, y ∈ e A ∧ y ∉ e B ∧
      ∀ x : X, x ∈ A → x ∉ B → ∀ U ∈ s, (x ∈ U ↔ y ∈ e U) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊤, ⊥, ?_, ?_, by simp⟩
    · rw [e.map_top]; exact Set.mem_univ _
    · rw [e.map_bot]; exact Set.notMem_empty _
  | @insert U s _ ih =>
    obtain ⟨A, B, hA, hB, h⟩ := ih
    by_cases hu : y ∈ e U
    · refine ⟨A ⊓ U, B, ?_, hB, ?_⟩
      · rw [e.map_inf]; exact ⟨hA, hu⟩
      · intro x hx hn V hv
        obtain rfl | hv := Finset.mem_insert.mp hv
        · exact ⟨fun _ => hu, fun _ => hx.2⟩
        · exact h x hx.1 hn V hv
    · refine ⟨A, B ⊔ U, hA, ?_, ?_⟩
      · rw [e.map_sup]; exact fun h' => h'.elim hB hu
      · intro x hx hn V hv
        obtain rfl | hv := Finset.mem_insert.mp hv
        · exact ⟨fun hu' => False.elim (hn (Or.inr hu')), fun hy' => False.elim (hu hy')⟩
        · exact h x hx (fun hb => hn (Or.inl hb)) V hv

private theorem exists_pull [CompactSpace X] (e : ClopenUpperSet X ≃o ClopenUpperSet Y)
    (y : Y) : ∃ x : X, ∀ U : ClopenUpperSet X, x ∈ U ↔ y ∈ e U := by
  classical
  let t (U : ClopenUpperSet X) : Set X := if y ∈ e U then U else (U : Set X)ᶜ
  have mem_t (x : X) (U : ClopenUpperSet X) : x ∈ t U ↔ (x ∈ U ↔ y ∈ e U) := by
    by_cases h : y ∈ e U <;> simp [t, h]
  have closed (U : ClopenUpperSet X) : IsClosed (t U) := by
    by_cases h : y ∈ e U
    · simpa [t, h] using U.isClopen.isClosed
    · simpa [t, h] using U.isClopen.compl.isClosed
  have finiteIP (s : Finset (ClopenUpperSet X)) : (⋂ U ∈ s, t U).Nonempty := by
    obtain ⟨A, B, ha, hb, h⟩ := finite_pattern e y s
    have hne : ¬ A ≤ B := fun hab => hb (e.monotone hab ha)
    obtain ⟨x, hx, hn⟩ : ∃ x : X, x ∈ A ∧ x ∉ B := Set.not_subset.mp hne
    exact ⟨x, Set.mem_iInter₂.mpr (fun U hu => (mem_t x U).2 (h x hx hn U hu))⟩
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty closed finiteIP
  exact ⟨x, fun U => (mem_t x U).1 (Set.mem_iInter.mp hx U)⟩

private noncomputable def pull [CompactSpace X] (e : ClopenUpperSet X ≃o ClopenUpperSet Y)
    (y : Y) : X := (exists_pull e y).choose

private theorem pull_spec [CompactSpace X] (e : ClopenUpperSet X ≃o ClopenUpperSet Y)
    (y : Y) (U : ClopenUpperSet X) : pull e y ∈ U ↔ y ∈ e U := (exists_pull e y).choose_spec U

theorem le_of_upper_mem [PriestleySpace X] {x x' : X}
    (h : ∀ U : ClopenUpperSet X, x ∈ U → x' ∈ U) : x ≤ x' := by
  by_contra hn
  obtain ⟨U, hcl, hup, hx, hx'⟩ := exists_isClopen_upper_of_not_le hn
  exact hx' (h ⟨⟨U,hcl⟩,hup⟩ hx)

private theorem pull_mono [CompactSpace X] [PriestleySpace X]
    (e : ClopenUpperSet X ≃o ClopenUpperSet Y) : Monotone (pull e) := by
  intro y y' hy
  apply le_of_upper_mem
  intro U hU
  exact (pull_spec e y' U).2 ((e U).upper hy ((pull_spec e y U).1 hU))

private theorem pull_symm [CompactSpace X] [CompactSpace Y] [PriestleySpace X]
    (e : ClopenUpperSet X ≃o ClopenUpperSet Y) (x : X) : pull e (pull e.symm x) = x := by
  have h (U : ClopenUpperSet X) : pull e (pull e.symm x) ∈ U ↔ x ∈ U := by
    simpa using (pull_spec e (pull e.symm x) U).trans (pull_spec e.symm x (e U))
  exact le_antisymm (le_of_upper_mem fun U => (h U).1) (le_of_upper_mem fun U => (h U).2)

/-- A lattice isomorphism on clopen upper sets determines an order isomorphism on points. -/
noncomputable def reconstruct [CompactSpace X] [CompactSpace Y] [PriestleySpace X]
    [PriestleySpace Y] (e : ClopenUpperSet X ≃o ClopenUpperSet Y) : X ≃o Y where
  toFun := pull e.symm
  invFun := pull e
  left_inv := pull_symm e
  right_inv := pull_symm e.symm
  map_rel_iff' := by
    intro x x'
    change pull e.symm x ≤ pull e.symm x' ↔ x ≤ x'
    constructor
    · intro h
      simpa only [pull_symm] using pull_mono e h
    · exact fun h => pull_mono e.symm h

/-- Principal upper sets separate nonordered pairs in a discrete space. -/
theorem priestley_discrete (Z : Type*) [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z] :
    PriestleySpace Z where
  priestley {x _y} h := ⟨Set.Ici x, isClopen_discrete _, isUpperSet_Ici _, le_rfl, h⟩

/-- A coordinate projection supplies the separating clopen upper set in a product. -/
theorem priestley_pi {ι : Type*} (Z : ι → Type*) [∀ i, PartialOrder (Z i)]
    [∀ i, TopologicalSpace (Z i)] [∀ i, PriestleySpace (Z i)] :
    PriestleySpace ((i : ι) → Z i) where
  priestley {x y} h := by
    classical
    obtain ⟨i, hi⟩ : ∃ i, ¬ x i ≤ y i := Classical.not_forall.mp h
    obtain ⟨U, hc, hu, hx, hy⟩ := exists_isClopen_upper_of_not_le hi
    exact ⟨_, hc.preimage (continuous_apply i), hu.preimage (fun _ _ hab => hab i), hx, hy⟩

end FractalLattices

namespace FractalLattices

/-- This formulation is definitionally equal to the contest's interval property. -/
def IntervalCopies (A : Type*) [Lattice A] : Prop :=
  ∀ a b : A, a < b → Nonempty (A ≃o Set.Icc a b)

private theorem pullCopies {A B : Type*} [Lattice A] [Lattice B] (e : A ≃o B)
    (h : IntervalCopies B) : IntervalCopies A := by
  intro a b hab
  obtain ⟨j⟩ := h (e a) (e b) (e.strictMono hab)
  exact ⟨e.trans (j.trans (e.Icc a b).symm)⟩

private theorem emptyTransfer {A B C D : Type*} [LE A] [LE B] [LE C] [LE D]
    (e : A ≃o C) (f : B ≃o D) (h : IsEmpty (C ≃o D)) : IsEmpty (A ≃o B) :=
  ⟨fun j => h.false (e.symm.trans (j.trans f))⟩

theorem transportNat (L : Set ℕ → Type*) [∀ S, Lattice (L S)] [∀ S, Countable (L S)]
    [∀ S, Infinite (L S)] (copies : ∀ S, IntervalCopies (L S))
    (separate : ∀ S T, S ≠ T → IsEmpty (L S ≃o L T)) :
    ∃ F : Set ℕ → Lattice ℕ, (∀ S, @IntervalCopies ℕ (F S)) ∧
      ∀ S T, S ≠ T → IsEmpty (@OrderIso ℕ ℕ (F S).toLE (F T).toLE) := by
  classical
  let e (S : Set ℕ) : ℕ ≃ L S := Nonempty.some nonempty_equiv_of_countable
  let F (S : Set ℕ) := (e S).lattice
  let iso (S : Set ℕ) : @OrderIso ℕ (L S) (F S).toLE _ :=
    { toEquiv := e S, map_rel_iff' := Iff.rfl }
  refine ⟨F, ?_, ?_⟩
  · exact fun S => @pullCopies ℕ (L S) (F S) _ (iso S) (copies S)
  · exact fun S T hst => @emptyTransfer ℕ ℕ (L S) (L T) (F S).toLE (F T).toLE _ _
      (iso S) (iso T) (separate S T hst)

/-- Distinct copies of a nontrivial factor yield distinct clopen upper cylinders. -/
theorem infiniteClopenProduct {κ : Type*} (F : κ → Type*) [∀ k, PartialOrder (F k)]
    [∀ k, TopologicalSpace (F k)] [∀ k, Nonempty (F k)] (c : κ)
    [Nontrivial (F c)] [PriestleySpace (F c)] :
    Infinite (ClopenUpperSet ((i : κ × ℕ) → F i.1)) := by
  classical
  obtain ⟨p,q,hpq⟩ := exists_pair_ne (F c)
  obtain ⟨x,y,hxy⟩ : ∃ x y : F c, ¬ x ≤ y := by
    by_cases h : p ≤ q
    · exact ⟨q,p,fun h' => hpq (le_antisymm h h')⟩
    · exact ⟨p,q,h⟩
  obtain ⟨U,hc,hu,hx,hy⟩ := exists_isClopen_upper_of_not_le hxy
  let X := (i : κ × ℕ) → F i.1
  let cylinder (n : ℕ) : ClopenUpperSet X :=
    ⟨⟨{p | p (c,n) ∈ U}, hc.preimage (continuous_apply (c,n))⟩, fun _ _ hp h => hu (hp (c,n)) h⟩
  apply Infinite.of_injective cylinder
  intro n m h
  by_contra hne
  let fibre : (i : κ) → F i := Function.update (fun i => Classical.choice (inferInstance : Nonempty (F i))) c y
  let v : X := Function.update (fun i : κ × ℕ => fibre i.1) (c,n) x
  have hn : v ∈ cylinder n := by
    change v (c,n) ∈ U
    dsimp only [v]
    simpa only [Function.update_self] using hx
  have hm : v ∉ cylinder m := by
    have hmn : (c,m) ≠ (c,n) := fun z => hne (congrArg Prod.snd z).symm
    change v (c,m) ∉ U
    dsimp only [v]
    rw [Function.update_of_ne hmn]
    simpa only [fibre, Function.update_self] using hy
  exact hm (h ▸ hn)

end FractalLattices

namespace FractalLattices

open OMA.S_mo_339700.FiniteIntervals

abbrev SpaceFor (S : Set ℕ) := (i : Tile S × ℕ) → Carrier i.1

abbrev LatticeFor (S : Set ℕ) := ClopenUpperSet (SpaceFor S)

instance (S : Set ℕ) : PriestleySpace (SpaceFor S) := by
  let (i : Tile S × ℕ) : PriestleySpace (Carrier i.1) := priestley_discrete _
  exact priestley_pi (fun (i : Tile S × ℕ) => Carrier i.1)

theorem marker_iff {S : Set ℕ} {n : ℕ} :
    (∃ a b : SpaceFor S, DiamondAt (n+3) a b) ↔ n ∈ S := by
  constructor
  · rintro ⟨a, b, hab⟩
    exact (allowed_pi (P := fun i : Tile S × ℕ => Carrier i.1) (fun i => tileAllowed i.1)) n a b hab
  · intro hn
    obtain ⟨t, ⟨e⟩⟩ := realizeTile (Diamond.allowed_diamond hn)
    exact diamondAt_pi_single (P := fun i : Tile S × ℕ => Carrier i.1) (t, 0)
      (fun _ => Classical.choice inferInstance) (diamondAt_map e (Diamond.diamondAt_diamond (n+3)))

theorem different_lattices {S T : Set ℕ} (hne : S ≠ T) : IsEmpty (LatticeFor S ≃o LatticeFor T) := by
  constructor
  intro h
  let e : SpaceFor S ≃o SpaceFor T := reconstruct h
  apply hne
  ext n
  rw [← marker_iff (S := S), ← marker_iff (S := T)]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨e a, e b, diamondAt_map e h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨e.symm a, e.symm b, diamondAt_map e.symm h⟩

theorem nontrivial_tile (S : Set ℕ) : ∃ c : Tile S, Nontrivial (Carrier c) := by
  have hs : Allowed S (Fin 2) := by
    rintro n a b ⟨_, ⟨e⟩, _⟩
    have hi := Fintype.card_le_of_injective (fun i : Fin (n+3) => (e i).val)
      (Subtype.val_injective.comp e.injective)
    simp only [Fintype.card_fin] at hi
    omega
  obtain ⟨t, ⟨e⟩⟩ := realizeTile hs
  exact ⟨t, ⟨e 0, e 1, fun h => (by decide : (0 : Fin 2) ≠ 1) (e.injective h)⟩⟩

end FractalLattices

namespace FractalLattices
open OMA.S_mo_339700.FiniteIntervals
open Set

/-- Clopen convex patches in the product of the tile catalogue absorb their finite head. -/
theorem self_patch (S : Set ℕ) (D : Set ((i : Tile S × ℕ) → Carrier i.1))
    (hd : IsClopen D) (hne : D.Nonempty) (hconv : D.OrdConnected) :
    ∃ e : ((i : Tile S × ℕ) → Carrier i.1) ≃o D, Continuous e ∧ Continuous e.symm := by
  classical
  let P (i : Tile S × ℕ) := Carrier i.1
  obtain ⟨s,A,ha,hac,e,he,he'⟩ := cylinder_patch D hd hne hconv
  have hall : Allowed S (Head P s) := allowed_pi (fun i => tileAllowed i.val.1)
  let : Nonempty A := ha.to_subtype
  let : Fintype A := Fintype.ofFinite _
  obtain ⟨t, ⟨g⟩⟩ := realizeTile (allowed_convex hall A hac)
  obtain ⟨f,hf,hf'⟩ := absorb (fun k : Tile S => Carrier k) t s
  let h : (Carrier t × Tail P s) ≃o (A × Tail P s) := {
    toEquiv := Equiv.prodCongr g.symm.toEquiv (Equiv.refl _)
    map_rel_iff' := by
      intro x y
      change (g.symm x.1 ≤ g.symm y.1 ∧ x.2 ≤ y.2) ↔ _
      rw [g.symm.le_iff_le]
      rfl
  }
  have hh : Continuous h :=
    ((continuous_of_discreteTopology : Continuous g.symm).comp continuous_fst).prodMk continuous_snd
  have hh' : Continuous h.symm :=
    ((continuous_of_discreteTopology : Continuous g).comp continuous_fst).prodMk continuous_snd
  exact ⟨(f.trans h).trans e.symm, he'.comp (hh.comp hf), hf'.comp (hh'.comp he)⟩

theorem self_upper_interval (S : Set ℕ)
    (u v : ClopenUpperSet ((i : Tile S × ℕ) → Carrier i.1)) (hlt : u < v) :
    Nonempty (ClopenUpperSet ((i : Tile S × ℕ) → Carrier i.1) ≃o Set.Icc u v) := by
  let D : Set ((i : Tile S × ℕ) → Carrier i.1) := (v : Set ((i : Tile S × ℕ) → Carrier i.1)) \ (u : Set ((i : Tile S × ℕ) → Carrier i.1))
  have ho : IsClopen D := v.isClopen.diff u.isClopen
  have hn : D.Nonempty := by
    by_contra! he
    apply (not_le_of_gt hlt)
    intro x hx
    by_contra hnx
    have hxD : x ∈ D := ⟨hx, hnx⟩
    simpa only [he, Set.mem_empty_iff_false] using hxD
  have hc : D.OrdConnected := by
    constructor
    intro x hx y hy z hz
    exact ⟨v.upper hz.1 hx.1, fun hz' => hy.2 (u.upper hz.2 hz')⟩
  obtain ⟨e,h,h'⟩ := self_patch S D ho hn hc
  exact ⟨(upperCongr e h h').trans (clopenIntervalEquiv u v hlt.le).symm⟩
end FractalLattices

theorem OMA.solution : type_of% @OMA.S_mo_339700.main := by
  let count (S : Set ℕ) : Countable (FractalLattices.LatticeFor S) :=
    FractalLattices.countableUpperProduct S (fun i : FractalLattices.Tile S × ℕ => i.1)
  let inf (S : Set ℕ) : Infinite (FractalLattices.LatticeFor S) := by
    obtain ⟨c, hc⟩ := FractalLattices.nontrivial_tile S
    let : PriestleySpace (FractalLattices.Carrier c) := FractalLattices.priestley_discrete _
    exact FractalLattices.infiniteClopenProduct (fun t : FractalLattices.Tile S => FractalLattices.Carrier t) c
  exact FractalLattices.transportNat FractalLattices.LatticeFor
    (fun S => FractalLattices.self_upper_interval S)
    (fun _ _ h => FractalLattices.different_lattices h)
