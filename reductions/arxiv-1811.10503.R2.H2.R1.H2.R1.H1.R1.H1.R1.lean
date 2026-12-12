import OMAReductions.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1

-- Reduction arxiv-1811.10503.R2.H2.R1.H2.R1.H1.R1.H1.R1 of step arxiv-1811.10503.R2.H2.R1.H2.R1.H1.R1.H1
-- Credit: @connoranderson
-- Builds on @ethduke's cyclic transport, cc5, enum, good_of_arr and lemL.
/-!
A Latin array of order six or seven without a transversal has a symbol
with four occurrences. Binomial moments count the permutations it spoils.
For six, the equality case of the union bound is excluded by an overlap
in the complementary four by four array. No enumeration is used for this.

Normalize that symbol to zero on the first four diagonal cells. In the
additive copy of the units, the exponent one has a uniquely represented
double. A singleton can be removed using the size-five result or the new
size-six hypothesis. What remains is H1 and H2 on these normalized arrays.
-/

namespace OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H1_R1

open Finset Equiv
open scoped Nat
open OMA.R_arxiv_1811_10503_R2_H2_R1

/-- Six rows. A unique doubled value exists, and there are no singleton entries. -/
def H1 : Prop := ∀ (Γ : Type) [AddCommGroup Γ] (u e : Fin 6 → Γ),
    Function.Injective u → Function.Injective e →
    u 0 = 0 → (∀ i : Fin 6, i.val < 4 → e i = -u i) →
    (∃ r, ∀ l, e l + e l = e r + e r → l = r) →
    (∀ i j, ∃ k l, k ≠ i ∧ u k + e l = u i + e j) →
    ∃ σ : Fin 6 → Fin 6, Function.Injective σ ∧
      Function.Injective (fun i => u i + e (σ i))

/-- Seven rows. A singleton can only be in a column whose deletion
    removes every representative of a unique doubled value. -/
def H2 : Prop := ∀ (Γ : Type) [AddCommGroup Γ] (u e : Fin 7 → Γ),
    Function.Injective u → Function.Injective e →
    u 0 = 0 → (∀ i : Fin 7, i.val < 4 → e i = -u i) →
    (∃ r, ∀ l, e l + e l = e r + e r → l = r) →
    (∀ i j, (∃ r, r ≠ j ∧ ∀ l, e l + e l = e r + e r → l = r) →
      ∃ k l, k ≠ i ∧ u k + e l = u i + e j) →
    ∃ σ : Fin 7 → Fin 7, Function.Injective σ ∧
      Function.Injective (fun i => u i + e (σ i))

variable {s : ℕ}

/-- Extend an injective partial assignment of columns. -/
lemma perm_ext (S : Finset (Fin s)) (f : Fin s → Fin s) (h : Set.InjOn f S) :
    ∃ p : Perm (Fin s), ∀ i ∈ S, p i = f i := by
  classical
  let e := Equiv.Set.imageOfInjOn f (↑S : Set (Fin s)) h
  exact ⟨e.extendSubtype, fun i hi => e.extendSubtype_apply_of_mem i hi⟩

/-- Prescribing a partial bijection leaves a permutation of its complement. -/
lemma prescribed (p : Perm (Fin s)) (S : Finset (Fin s)) :
    (univ.filter (fun σ : Perm (Fin s) => ∀ i ∈ S, σ i = p i)).card =
      (s - S.card).factorial := by
  have hc : (permsOfFinset Sᶜ).card = (s - S.card).factorial := by
    rw [card_perms_of_finset, card_compl, Fintype.card_fin]
  rw [← hc]
  apply card_equiv (Equiv.mulLeft p⁻¹)
  intro σ
  rw [mem_filter, mem_perms_of_finset_iff]
  simp only [mem_univ, true_and, mem_compl, Equiv.coe_mulLeft, Perm.mul_apply]
  constructor
  · intro hh i hne hi
    exact hne (by rw [hh i hi]; simp)
  · intro hh i hi
    have he : p⁻¹ (σ i) = i := by by_contra hn; exact hh hn hi
    simpa using congrArg p he

/-- Binomial moments of agreements, for every number of rows and every partial matching. -/
lemma hitMoment (p : Perm (Fin s)) (S : Finset (Fin s)) (k : ℕ) :
    (∑ σ : Perm (Fin s), (S.filter (fun i => σ i = p i)).card.choose k) =
      S.card.choose k * (s-k).factorial := by
  have cut (σ : Perm (Fin s)) :
      powersetCard k (S.filter (fun i => σ i = p i)) =
      (powersetCard k S).filter (fun T => ∀ i ∈ T, σ i = p i) := by
    ext T
    simp only [mem_powersetCard, mem_filter, Finset.subset_iff]
    grind
  simp_rw [← card_powersetCard, cut, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _T ∈ powersetCard k S, (s-k).factorial := by
      refine sum_congr rfl fun T ht => ?_
      rw [← card_filter, prescribed, (mem_powersetCard.mp ht).2]
    _ = _ := by rw [sum_const, smul_eq_mul, card_powersetCard]

/-- Complete any nonattacking set of cells. -/
lemma cover (D : Finset (Fin s × Fin s))
    (hr : Set.InjOn Prod.fst (↑D : Set (Fin s × Fin s))) (hc : Set.InjOn Prod.snd (↑D : Set (Fin s × Fin s))) :
    ∃ p : Perm (Fin s), ∀ a ∈ D, p a.1 = a.2 := by
  classical
  let a := Equiv.Set.imageOfInjOn Prod.fst (↑D : Set (Fin s × Fin s)) hr
  let b := Equiv.Set.imageOfInjOn Prod.snd (↑D : Set (Fin s × Fin s)) hc
  let e := a.symm.trans b
  refine ⟨e.extendSubtype, fun x hx => ?_⟩
  let y : ↥D := ⟨x, hx⟩
  have h := e.extendSubtype_apply_of_mem (a y) (a y).property
  change e.extendSubtype (a y) = (b y).val
  rw [h]
  change (b (a.symm (a y))).val = _
  rw [Equiv.symm_apply_apply]

lemma cellMoment (D : Finset (Fin s × Fin s))
    (hr : Set.InjOn Prod.fst (↑D : Set (Fin s × Fin s))) (hc : Set.InjOn Prod.snd (↑D : Set (Fin s × Fin s))) (k : ℕ) :
    (∑ σ : Perm (Fin s), ((D.filter (fun a => σ a.1 = a.2)).card).choose k) =
    D.card.choose k * (s-k).factorial := by
  obtain ⟨p, hp⟩ := cover D hr hc
  have eq (σ : Perm (Fin s)) :
      (D.filter (fun a => σ a.1 = a.2)).card = ((D.image Prod.fst).filter fun i => σ i = p i).card := by
    refine card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha, he⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_image_of_mem _ ha, he.trans (hp a ha).symm⟩
    · intro a ha b hb h
      exact hr (mem_filter.mp ha).1 (mem_filter.mp hb).1 h
    · intro i hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
      exact ⟨a, mem_filter.mpr ⟨ha, he.trans (hp a ha)⟩, rfl⟩
  simp_rw [eq]
  rw [hitMoment, card_image_of_injOn hr]

/-- Exact number of permutations spoiled by one symbol of multiplicity at most three. -/
lemma spoil (D : Finset (Fin s × Fin s))
    (hr : Set.InjOn Prod.fst (↑D : Set (Fin s × Fin s)))
    (hc : Set.InjOn Prod.snd (↑D : Set (Fin s × Fin s)))
    (ht : D.card ≤ 3) :
    (univ.filter (fun σ : Perm (Fin s) => 2 ≤ (D.filter (fun a => σ a.1 = a.2)).card)).card +
      2 * (D.card.choose 3 * (s-3).factorial) =
      D.card.choose 2 * (s-2).factorial := by
  rw [← cellMoment D hr hc, ← cellMoment D hr hc, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  have hle : (D.filter (fun a => σ a.1 = a.2)).card ≤ 3 := (card_filter_le _ _).trans ht
  generalize (D.filter (fun a => σ a.1 = a.2)).card = t at *
  interval_cases t <;> decide

variable {X : Type}

/-- If multiplicities were at most three, a six by six obstruction would
    have twelve symbols with every permutation spoiled exactly once.
    At seven even this numerical possibility disappears. -/
lemma totals (S : Finset X) (D : X → Finset (Fin s × Fin s))
    (hs : s = 6 ∨ s = 7)
    (hpos : ∀ x ∈ S, 0 < (D x).card)
    (hmax : ∀ x ∈ S, (D x).card ≤ 3)
    (hr : ∀ x, Set.InjOn Prod.fst (↑(D x) : Set (Fin s × Fin s)))
    (hc : ∀ x, Set.InjOn Prod.snd (↑(D x) : Set (Fin s × Fin s)))
    (hall : ∑ x ∈ S, (D x).card = s*s)
    (hbad : ∀ p : Perm (Fin s), ∃ x ∈ S, 2 ≤ ((D x).filter (fun a => p a.1 = a.2)).card) :
    s = 6 ∧ S.card ≤ 12 ∧ ∀ p : Perm (Fin s), (S.filter fun x => 2 ≤ ((D x).filter (fun a => p a.1 = a.2)).card).card = 1 := by
  let B (p : Perm (Fin s)) := S.filter fun x => 2 ≤ ((D x).filter (fun a => p a.1 = a.2)).card
  let C (x : X) := univ.filter fun p : Perm (Fin s) => 2 ≤ ((D x).filter (fun a => p a.1 = a.2)).card
  have bo (p) : 1 ≤ (B p).card := card_pos.mpr (by
    obtain ⟨x, hx, h⟩ := hbad p
    exact ⟨x, mem_filter.mpr ⟨hx, h⟩⟩)
  have eq : ∑ p, (B p).card = ∑ x ∈ S, (C x).card := by
    simp only [B, C, card_filter]
    rw [sum_comm]
  have lo : s.factorial ≤ ∑ p, (B p).card := by
    simpa [Fintype.card_perm] using (sum_le_sum (s := univ) (fun p _ => bo p))
  have hmin : s*s ≤ S.card * 3 := by
    rw [← hall]
    simpa using (sum_le_sum (s := S) (fun x hx => hmax x hx))
  let L := if s = 6 then 30 else 156
  have hcap (x) (hx : x ∈ S) : (C x).card + L ≤ L * (D x).card := by
    have h := spoil (D x) (hr x) (hc x) (hmax x hx)
    change (C x).card + _ = _ at h
    have hn := hpos x hx
    have hm := hmax x hx
    generalize (C x).card = a at *
    generalize (D x).card = t at *
    dsimp only [L]
    rcases hs with rfl | rfl <;> interval_cases t <;> norm_num [Nat.factorial, Nat.choose] at h ⊢ <;> omega
  have cap := sum_le_sum hcap
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, hall, ← eq] at cap
  have bounds : s = 6 ∧ S.card ≤ 12 ∧ (∑ p, (B p).card) ≤ s.factorial := by
    unfold L at cap
    rcases hs with rfl | rfl <;> norm_num [Nat.factorial] at cap lo hmin ⊢ <;> omega
  refine ⟨bounds.1, bounds.2.1, fun p => ?_⟩
  change (B p).card = 1
  by_contra h
  have lt := sum_lt_sum (s := univ) (fun q _ => bo q) ⟨p, mem_univ _, by have := bo p; omega⟩
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul, mul_one] at lt
  exact (not_lt.mpr bounds.2.2) lt

lemma enlarge {A : Type} [DecidableEq A] (K : Finset A)
    (a b : A) (g : A → Fin s) (hi : Set.InjOn g K)
    (ha : g a ∉ K.image g) (hb : g b ∉ K.image g) (hab : g a ≠ g b) :
    Set.InjOn g (↑(insert a (insert b K)) : Set A) := by
  have ua : ∀ x ∈ K, g a ≠ g x := fun x hx h => ha (h.symm ▸ mem_image_of_mem g hx)
  have ub : ∀ x ∈ K, g b ≠ g x := fun x hx h => hb (h.symm ▸ mem_image_of_mem g hx)
  intro x hx y hy h
  simp only [mem_coe, mem_insert] at hx hy
  have aux : x ∈ K → y ∈ K → x = y := fun u v => hi u v h
  grind

/-- A table in which every permutation has a collision has a fourfold symbol.
    The equality case at six would force the remaining 4 × 4 array after fixing
    any repeated pair to have all entries distinct, but only 12 symbols exist. -/
lemma fourfold [DecidableEq X] (T : Fin s × Fin s → X)
    (hs : s = 6 ∨ s = 7)
    (hrow : ∀ a b, T a = T b → a.1 = b.1 → a = b)
    (hcol : ∀ a b, T a = T b → a.2 = b.2 → a = b)
    (hbad : ∀ σ : Perm (Fin s), ∃ i j, i ≠ j ∧ T (i, σ i) = T (j, σ j)) :
    ∃ x, 4 ≤ (univ.filter fun a => T a = x).card := by
  let S := univ.image T
  let D (x) := univ.filter fun a => T a = x
  have hp : ∀ x ∈ S, 0 < (D x).card := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  have hr (x) : Set.InjOn Prod.fst (↑(D x) : Set (Fin s × Fin s)) := by
    intro a ha b hb
    exact hrow a b ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hc (x) : Set.InjOn Prod.snd (↑(D x) : Set (Fin s × Fin s)) := by
    intro a ha b hb
    exact hcol a b ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hall : ∑ x ∈ S, (D x).card = s*s := by
    have h := sum_fiberwise_of_maps_to (s := univ) (t := S) (g := T)
      (fun a ha => mem_image_of_mem T ha) (fun _ => (1 : ℕ))
    simpa [D] using h
  have hb (p : Perm (Fin s)) : ∃ x ∈ S, 2 ≤ ((D x).filter (fun a => p a.1 = a.2)).card := by
    obtain ⟨i, j, hij, he⟩ := hbad p
    refine ⟨_, mem_image_of_mem T (mem_univ (j, p j)), ?_⟩
    have sub : {(i,p i),(j,p j)} ⊆ (D (T (j,p j))).filter (fun a => p a.1 = a.2) := by
      simp [insert_subset_iff, singleton_subset_iff, D, he]
    simpa [hij] using card_le_card sub
  by_contra! hn
  obtain ⟨hs6, hS, uniq⟩ := totals S D hs hp (fun x _ => Nat.le_of_lt_succ (hn x))
    hr hc hall hb
  obtain ⟨x, hx, hdup⟩ := hb 1
  have hdx : 2 ≤ (D x).card := hdup.trans (card_filter_le _ _)
  obtain ⟨K, hk, hkc⟩ := exists_subset_card_eq hdx
  let Q := (K.image Prod.fst)ᶜ ×ˢ (K.image Prod.snd)ᶜ
  have kr : Set.InjOn Prod.fst (↑K : Set (Fin s × Fin s)) := fun _ hu _ hv => hr x (hk hu) (hk hv)
  have kc : Set.InjOn Prod.snd (↑K : Set (Fin s × Fin s)) := fun _ hu _ hv => hc x (hk hu) (hk hv)
  have hq : S.card < Q.card := by
    simp only [Q, card_product, card_compl, Fintype.card_fin, card_image_of_injOn kr,
      card_image_of_injOn kc, hkc, hs6]
    omega
  obtain ⟨a, ha, b, hbb, hab, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := T) hq (fun t _ => mem_image_of_mem T (mem_univ t))
  simp only [Q, mem_product, mem_compl] at ha hbb
  let J := insert a (insert b K)
  have jr := enlarge K a b Prod.fst kr ha.1 hbb.1 (fun h => hab (hrow _ _ he h))
  have jc := enlarge K a b Prod.snd kc ha.2 hbb.2 (fun h => hab (hcol _ _ he h))
  obtain ⟨p, hpJ⟩ := cover J jr jc
  have ka : K ⊆ (D x).filter fun z => p z.1 = z.2 := by
    intro z hz
    exact mem_filter.mpr ⟨hk hz, hpJ z (by simp [J, hz])⟩
  have ab : ({a,b} : Finset _) ⊆ (D (T b)).filter fun z => p z.1 = z.2 := by
    have hpa := hpJ a (by simp [J])
    have hpb := hpJ b (by simp [J])
    simp [insert_subset_iff, singleton_subset_iff, D, hpa, hpb, he]
  have ix : 2 ≤ ((D x).filter (fun a => p a.1 = a.2)).card := by rw [← hkc]; exact card_le_card ka
  have ib : 2 ≤ ((D (T b)).filter (fun a => p a.1 = a.2)).card := by simpa [hab] using card_le_card ab
  have eq := card_eq_one.mp (uniq p)
  obtain ⟨w, hw⟩ := eq
  have mx : x ∈ ({w} : Finset X) := by
    rw [← hw]
    exact mem_filter.mpr ⟨hx, ix⟩
  have mb : T b ∈ ({w} : Finset X) := by
    rw [← hw]
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), ib⟩
  have hbx : T b = x := (mem_singleton.mp mb).trans (mem_singleton.mp mx).symm
  have sub : J ⊆ D x := by
    simp [J, insert_subset_iff, hk, show b ∈ D x from mem_filter.mpr ⟨mem_univ _, hbx⟩,
      show a ∈ D x from mem_filter.mpr ⟨mem_univ _, he.trans hbx⟩]
  have nak : a ∉ K := fun h => ha.1 (mem_image_of_mem _ h)
  have nbk : b ∉ K := fun h => hbb.1 (mem_image_of_mem _ h)
  have hj : J.card = 4 := by simp [J, hab, nak, nbk, hkc]
  have hle := card_le_card sub
  rw [hj] at hle
  exact (not_le.mpr (hn x)) hle

/-- The fourfold symbol gives four specified diagonal entries after independent
    relabellings of the rows and columns. -/
lemma lineUp [DecidableEq X] (T : Fin s × Fin s → X)
    (hs : s = 6 ∨ s = 7)
    (hrow : ∀ a b, T a = T b → a.1 = b.1 → a = b)
    (hcol : ∀ a b, T a = T b → a.2 = b.2 → a = b)
    (hbad : ∀ σ : Perm (Fin s), ∃ i j, i ≠ j ∧ T (i, σ i) = T (j, σ j)) :
    ∃ (r c : Perm (Fin s)) (x : X), ∀ i : Fin s, i.val < 4 → T (r i, c i) = x := by
  obtain ⟨x, hx⟩ := fourfold T hs hrow hcol hbad
  obtain ⟨K, hk, hkc⟩ := exists_subset_card_eq hx
  obtain ⟨v, hv, hm, -⟩ := enum K hkc
  have hvx (i) := (mem_filter.mp (hk (hm i))).2
  let L := univ.filter (fun i : Fin s => i.val < 4)
  let f (i : Fin s) := if h : i.val < 4 then (⟨i.val,h⟩ : Fin 4) else 0
  have hf : Set.InjOn f L := by
    intro i hi j hj hij
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    simpa [f, hi', hj', Fin.ext_iff] using hij
  obtain ⟨r, hr⟩ := perm_ext L (fun i => (v (f i)).1)
    (fun i hi j hj h => hf hi hj (hv (hrow _ _ ((hvx _).trans (hvx _).symm) h)))
  obtain ⟨c, hc⟩ := perm_ext L (fun i => (v (f i)).2)
    (fun i hi j hj h => hf hi hj (hv (hcol _ _ ((hvx _).trans (hvx _).symm) h)))
  refine ⟨r,c,x,fun i hi => ?_⟩
  have hiL : i ∈ L := mem_filter.mpr ⟨mem_univ _, hi⟩
  rw [hr i hiL, hc i hiL]
  exact hvx _

variable {Γ : Type} [AddCommGroup Γ]

/-- If the array obtained by deleting the row and column of a singleton
    has a transversal, then the original array has one too. -/
lemma eraseCell {m : ℕ} (u e : Fin (m+1) → Γ) (hu : Function.Injective u)
    (he : Function.Injective e) (i j : Fin (m+1))
    (huniq : ∀ k l, u k + e l = u i + e j → k = i)
    (hsmall : ∀ a b : Fin m → Γ, Function.Injective a → Function.Injective b →
      (∀ z, z ∈ Set.range b ↔ ∃ l, l ≠ j ∧ e l = z) →
      ∃ σ : Fin m → Fin m, Function.Injective σ ∧ Function.Injective (fun t => a t + b (σ t))) :
    ∃ σ : Fin (m+1) → Fin (m+1), Function.Injective σ ∧
      Function.Injective (fun k => u k + e (σ k)) := by
  obtain ⟨σ, hσ, ht⟩ := hsmall (fun t => u (i.succAbove t)) (fun t => e (j.succAbove t))
    (hu.comp (Fin.succAbove_right_injective (p := i))) (he.comp (Fin.succAbove_right_injective (p := j))) (by
      intro z
      constructor
      · rintro ⟨l, rfl⟩
        exact ⟨_, j.succAbove_ne l, rfl⟩
      · rintro ⟨l, hl, rfl⟩
        obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hl
        exact ⟨t,rfl⟩)
  let p := Fin.insertNth (α := fun _ => Fin (m+1)) i j (fun t => j.succAbove (σ t))
  have pi : p i = j := by simp [p]
  have pj (t) : p (i.succAbove t) = j.succAbove (σ t) := by simp [p]
  refine ⟨p, ?_, ?_⟩
  · intro a b
    induction a using Fin.succAboveCases i <;> induction b using Fin.succAboveCases i
    · exact fun _ => rfl
    · intro h
      rw [pi, pj] at h
      exact False.elim (j.succAbove_ne _ h.symm)
    · intro h
      rw [pi, pj] at h
      exact False.elim (j.succAbove_ne _ h)
    · intro h
      rw [pj, pj] at h
      exact congrArg _ (hσ (Fin.succAbove_right_injective (p := j) h))
  · intro a b
    change u a + e (p a) = u b + e (p b) → a = b
    induction a using Fin.succAboveCases i <;> induction b using Fin.succAboveCases i
    · exact fun _ => rfl
    · intro h
      rw [pi] at h
      exact (huniq _ _ h.symm).symm
    · intro h
      rw [pi] at h
      exact huniq _ _ h
    · intro h
      rw [pj, pj] at h
      exact congrArg _ (ht h)

/-- Translate one row to zero and the four sums on the diagonal to zero. -/
lemma normalize [NeZero s] (hs : s = 6 ∨ s = 7)
    (localCase : ∀ a b : Fin s → Γ, Function.Injective a → Function.Injective b →
      a 0 = 0 → (∀ i : Fin s, i.val < 4 → b i = -a i) →
      (∃ r, ∀ l, b l + b l = b r + b r → l = r) →
      ∃ σ : Fin s → Fin s, Function.Injective σ ∧ Function.Injective (fun i => a i + b (σ i)))
    (u e : Fin s → Γ) (hu : Function.Injective u) (he : Function.Injective e)
    (hiso : ∃ r, ∀ l, e l + e l = e r + e r → l = r) :
    ∃ σ : Fin s → Fin s, Function.Injective σ ∧ Function.Injective (fun i => u i + e (σ i)) := by
  classical
  let T (p : Fin s × Fin s) := u p.1 + e p.2
  have hr (a b) (h : T a = T b) (heq : a.1 = b.1) : a = b := by
    unfold T at h
    rw [heq] at h
    exact Prod.ext heq (he (add_left_cancel h))
  have hc (a b) (h : T a = T b) (heq : a.2 = b.2) : a = b := by
    unfold T at h
    rw [heq] at h
    exact Prod.ext (hu (add_right_cancel h)) heq
  by_contra bad
  have fail (p : Perm (Fin s)) : ∃ i j, i ≠ j ∧ T (i,p i) = T (j,p j) := by
    by_contra! hn
    exact bad ⟨p,p.injective,fun i j h => Classical.byContradiction fun hne => hn i j hne h⟩
  obtain ⟨r, c, x, diag⟩ := lineUp T hs hr hc fail
  let a (i) := u (r i) - u (r 0)
  let b (i) := e (c i) + u (r 0) - x
  have aa : Function.Injective a := fun _ _ h => r.injective (hu (sub_left_inj.mp h))
  have bb : Function.Injective b := fun _ _ h =>
    c.injective (he (add_right_cancel (sub_left_inj.mp h)))
  have eq (i j) : a i + b j = u (r i) + e (c j) - x := by unfold a b; abel
  have dd (i : Fin s) (hi : i.val < 4) : b i = -a i := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm, eq]
    exact sub_eq_zero.mpr (diag i hi)
  obtain ⟨t, ht⟩ := hiso
  have iso : ∃ k, ∀ l, b l + b l = b k + b k → l = k := by
    refine ⟨c.symm t, fun l h => c.injective ?_⟩
    rw [Equiv.apply_symm_apply]
    unfold b at h
    rw [Equiv.apply_symm_apply] at h
    apply ht
    exact add_right_cancel (b := (u (r 0) - x) + (u (r 0) - x)) (by
      calc
        _ = e (c l) + u (r 0) - x + (e (c l) + u (r 0) - x) := by abel
        _ = _ := h
        _ = _ := by abel)
  obtain ⟨σ, hσ, good⟩ := localCase a b aa bb (sub_self _) dd iso
  refine bad ⟨fun i => c (σ (r.symm i)), c.injective.comp (hσ.comp r.symm.injective), ?_⟩
  intro i j h
  apply r.symm.injective
  apply good
  change a _ + b _ = a _ + b _
  rw [eq, eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg (fun z => z - x) h

lemma six (h1 : H1) (u e : Fin 6 → Γ) (hu : Function.Injective u)
    (he : Function.Injective e) (hiso : ∃ r, ∀ l, e l + e l = e r + e r → l = r) :
    ∃ σ : Fin 6 → Fin 6, Function.Injective σ ∧ Function.Injective (fun i => u i + e (σ i)) := by
  refine normalize (.inl rfl) ?_ u e hu he hiso
  intro a b ha hb h0 hd hi
  by_contra hn
  apply hn
  apply h1 Γ a b ha hb h0 hd hi
  intro i j
  by_contra! no
  apply hn
  refine eraseCell (m := 5) a b ha hb i j (fun k l h => ?_) ?_
  · exact Classical.byContradiction fun hne => no k l hne h
  · intro a' b' ha' hb' _
    obtain ⟨σ,hσ,ht⟩ := OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1.cc5 a' b' ha' hb'
    exact ⟨σ, fun i j => hσ i j, fun i j => ht i j⟩

lemma seven (h1 : H1) (h2 : H2) (u e : Fin 7 → Γ)
    (hu : Function.Injective u) (he : Function.Injective e)
    (hiso : ∃ r, ∀ l, e l + e l = e r + e r → l = r) :
    ∃ σ : Fin 7 → Fin 7, Function.Injective σ ∧ Function.Injective (fun i => u i + e (σ i)) := by
  refine normalize (.inr rfl) ?_ u e hu he hiso
  intro a b ha hb h0 hd hi
  by_contra hn
  apply hn
  apply h2 Γ a b ha hb h0 hd hi
  rintro i j ⟨r, hr, hdouble⟩
  by_contra! no
  apply hn
  refine eraseCell (m := 6) a b ha hb i j (fun k l h => ?_) ?_
  · exact Classical.byContradiction fun hne => no k l hne h
  · intro a' b' ha' hb' hrng
    apply six h1 a' b' ha' hb'
    obtain ⟨t, ht⟩ := (hrng (b r)).mpr ⟨r, hr, rfl⟩
    refine ⟨t, fun l h => hb' ?_⟩
    obtain ⟨k, -, hk⟩ := (hrng (b' l)).mp ⟨l, rfl⟩
    rw [← hk, ht] at h
    rw [← hk, ht, hdouble k h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e4ee843720ca639429e83b84f8b8b7075d90353a/reductions/arxiv-1811.10503.R2.H2.R1.H2.R1.lean#L2070-L2125
-- Adapted from @ethduke's arr5. The column with exponent one has a
-- uniquely represented double in the additive copy of the unit group.
lemma transfer [NeZero s] (hs : s = 6 ∨ s = 7) (h1 : H1) (h2 : H2) {G : Type} [CommGroup G] [Finite G] {n : ℕ}
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) (u : Fin s → G) (e : Fin s → ℕ)
    (hu : Function.Injective u) (hu1 : ∀ i, u i ≠ 1)
    (hz : ∀ i, Subgroup.zpowers (u i) = Subgroup.zpowers (u 0))
    (he1 : ∀ j, 1 ≤ e j) (hen : ∀ j, e j ≤ n) (he : Function.Injective e)
    (hanchor : ∃ j, e j = 1) :
    ∃ σ : Fin s → Fin s, (∀ i j, σ i = σ j → i = j) ∧
      ∀ i j, u i ^ e (σ i) = u j ^ e (σ j) → i = j := by
  have hc : ∀ i, ∃ c : ℕ, u 0 ^ c = u i := by
    intro i
    have : u i ∈ Subgroup.zpowers (u 0) := by
      rw [← hz i]
      exact Subgroup.mem_zpowers _
    exact (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr this)
  choose c hc using hc
  have hcop : ∀ i, (c i).Coprime (orderOf (u 0)) := by
    intro i
    have : u 0 ∈ Subgroup.zpowers (u i) := by
      rw [hz i]
      exact Subgroup.mem_zpowers _
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr this)
    apply Nat.coprime_of_mul_modEq_one k
    apply pow_eq_pow_iff_modEq.mp
    rw [pow_one, pow_mul, hc i, hk]
  have hecop : ∀ j, (e j).Coprime (orderOf (u 0)) := fun j =>
    OMA.R_arxiv_1811_10503_R2.coprime_of_noSmall hG (u 0) (orderOf_pos _).ne' (he1 j) (hen j)
  let U : Fin s → Additive (ZMod (orderOf (u 0)))ˣ := fun i =>
    Additive.ofMul (ZMod.unitOfCoprime (c i) (hcop i))
  let W : Fin s → Additive (ZMod (orderOf (u 0)))ˣ := fun j =>
    Additive.ofMul (ZMod.unitOfCoprime (e j) (hecop j))
  have hkey : ∀ i j k l, U i + W j = U k + W l → u i ^ e j = u k ^ e l := by
    intro i j k l h
    have h' : ((c i * e j : ℕ) : ZMod (orderOf (u 0))) = ((c k * e l : ℕ) : ZMod (orderOf (u 0))) := by
      have h2 := congrArg (fun x : Additive (ZMod (orderOf (u 0)))ˣ =>
        ((Additive.toMul x : (ZMod (orderOf (u 0)))ˣ) : ZMod (orderOf (u 0)))) h
      simpa [U, W, ZMod.coe_unitOfCoprime] using h2
    rw [ZMod.natCast_eq_natCast_iff] at h'
    rw [← hc i, ← hc k, ← pow_mul, ← pow_mul]
    exact pow_eq_pow_iff_modEq.mpr h'
  have hU : Function.Injective U := by
    intro i k h
    have h2 := hkey i 0 k 0 (by rw [h])
    exact hu (OMA.R_arxiv_1811_10503_R2_H2_R1.pow_inj_base hG (he1 0) (hen 0) h2)
  have hW : Function.Injective W := by
    intro j l h
    have h2 := hkey 0 j 0 l (by rw [h])
    exact he (OMA.R_arxiv_1811_10503_R2_H2_R1.pow_inj_exp hG (hu1 0) (hen j) (hen l) h2)
  obtain ⟨r, hr⟩ := hanchor
  have iso : ∃ r, ∀ l, W l + W l = W r + W r → l = r := by
    refine ⟨r, fun l h => ?_⟩
    have hm : e l * e l ≡ e r * e r [MOD orderOf (u 0)] := by
      have h2' := congrArg (fun x : Additive (ZMod (orderOf (u 0)))ˣ =>
        ((Additive.toMul x : (ZMod (orderOf (u 0)))ˣ) : ZMod (orderOf (u 0)))) h
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa [W, ZMod.coe_unitOfCoprime] using h2'
    by_contra hn
    have ne : e r ≠ e l := fun h' => hn (he h').symm
    have hsum := lemL hG (hu1 0) (he1 r) (hen r) (he1 l) (hen l) ne hm
    have ho := ord_ge hG (hu1 0)
    have hl := hen l
    omega
  have existsGood : ∃ σ : Fin s → Fin s, Function.Injective σ ∧
      Function.Injective (fun i => U i + W (σ i)) := by
    rcases hs with rfl | rfl
    · exact six h1 U W hU hW iso
    · exact seven h1 h2 U W hU hW iso
  obtain ⟨σ, hσ, hT⟩ := existsGood
  refine ⟨σ, fun _ _ h => hσ h, fun i j h => hT ?_⟩
  have key2 : ∀ i j k l, u i ^ e j = u k ^ e l → U i + W j = U k + W l := by
    intro i j k l h
    rw [← hc i, ← hc k, ← pow_mul, ← pow_mul, pow_eq_pow_iff_modEq,
      ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul] at h
    apply Additive.toMul.injective
    apply Units.ext
    simpa [U, W, ZMod.coe_unitOfCoprime] using h
  exact key2 _ _ _ _ h

/-- No blocking condition or extra room in the exponent interval is needed. -/
lemma assign (h1 : H1) (h2 : H2) {G : Type} [CommGroup G] [Finite G] {n : ℕ}
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) (C : Finset G)
    (hz : ∀ a ∈ C, ∀ b ∈ C, Subgroup.zpowers a = Subgroup.zpowers b)
    (hs : 6 ≤ C.card ∧ C.card ≤ 7)
    (E : Finset ℕ) (hE : E ⊆ Finset.Icc 1 n) (hEc : E.card = C.card) (h1E : 1 ∈ E) :
    ∃ f : G → ℕ, (∀ c ∈ C, f c ∈ E) ∧ Set.InjOn f C ∧ Set.InjOn (fun c => c ^ f c) C := by
  let _ : NeZero C.card := ⟨by omega⟩
  obtain ⟨u, hu, huC, hCu⟩ := enum C rfl
  obtain ⟨e, he, heE, hEe⟩ := enum E hEc
  have hclass : ∀ c ∈ C, Subgroup.zpowers c = Subgroup.zpowers (u 0) :=
    fun c hc => hz c hc _ (huC 0)
  have hne : ∀ i, u i ≠ 1 :=
    fun i => ne_one_of_class C (u 0) hclass (by omega) _ (huC i)
  have hbounds (j) := mem_Icc.mp (hE (heE j))
  obtain ⟨σ,hσ,ht⟩ := transfer (s := C.card) (by omega) h1 h2 hG u e hu hne
    (fun i => hclass _ (huC i)) (fun j => (hbounds j).1) (fun j => (hbounds j).2)
    he (hEe _ h1E)
  exact good_of_arr C E u hCu e heE he σ hσ ht

theorem main : H1 → H2 → OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n _ G _ _ hG C hz _ _ hs E hE hEc h1E
  exact assign h1 h2 hG C hz hs E hE hEc h1E

end OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H1_R1
