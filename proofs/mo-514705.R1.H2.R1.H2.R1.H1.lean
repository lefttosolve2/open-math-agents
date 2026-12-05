import OMAReductions.R_mo_514705_R1_H2_R1_H2_R1
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.BooleanAlgebra


namespace UnionClosedBoundary
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- Missing-element patterns in a window. Contains k corresponds to
the original set omitting k. -/
def omits (C : Finset (Finset V)) (k : V) (T : Finset V) :=
  C.filter (fun S => S ⊆ T ∧ k ∈ S)

def contains (C : Finset (Finset V)) (k : V) (T : Finset V) :=
  C.filter (fun S => S ⊆ T ∧ k ∉ S)

omit [DecidableEq V] in
private theorem card_small_iff_empty_or_singleton {S : Finset V} (h : S.card ≤ 1) :
    S = ∅ ∨ ∃ x, S = {x} := by
  rcases S.eq_empty_or_nonempty with e|⟨x,hx⟩
  · exact Or.inl e
  · refine Or.inr ⟨x,?_⟩
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx)
    simpa using h

/-- One coordinate has nonnegative balance in every window of size up to two,
irrespective of whether the complement family is intersection-closed.
For the original family the only assumption needed is that the full ground set belongs to it. -/
theorem pointwise_boundary [Nonempty V] (C : Finset (Finset V)) (empty : ∅ ∈ C) :
    ∃ k : V, ∀ T : Finset V, T.card ≤ 2 →
      (omits C k T).card ≤ (contains C k T).card := by
  classical
  by_cases hs : ∀ k : V, ({k} : Finset V) ∈ C
  · obtain ⟨k⟩ := ‹Nonempty V›
    refine ⟨k,fun T small => ?_⟩
    apply Finset.card_le_card_of_injOn (fun S : Finset V => S.erase k)
    · intro S hS
      obtain ⟨_,hsub,hk⟩ := mem_filter.mp hS
      have hcard := Finset.card_le_card hsub
      have hb : (S.erase k).card ≤ 1 := by rw [card_erase_of_mem hk]; omega
      have hmem : S.erase k ∈ C := by
        rcases card_small_iff_empty_or_singleton hb with h0|⟨a,ha⟩
        · rw [h0]; exact empty
        · rw [ha]; exact hs a
      exact mem_filter.mpr ⟨hmem,(erase_subset k S).trans hsub,notMem_erase _ _⟩
    · intro S hS U hU eq
      have sk := (mem_filter.mp hS).2.2
      have uk := (mem_filter.mp hU).2.2
      exact (insert_erase sk).symm.trans ((congrArg (insert k) eq).trans (insert_erase uk))
  · obtain ⟨k,hk⟩ := not_forall.mp hs
    refine ⟨k,fun T small => ?_⟩
    apply Finset.card_le_card_of_injOn (fun _ : Finset V => (∅ : Finset V))
    · intro S _
      exact mem_filter.mpr ⟨empty,empty_subset _,notMem_empty _⟩
    · intro S hS U hU _
      have full (A : Finset V) (hA : A ∈ omits C k T) : A = T := by
        obtain ⟨hAC,hsub,hkA⟩ := mem_filter.mp hA
        have two : 2 ≤ A.card := by
          by_contra! low
          rcases card_small_iff_empty_or_singleton (by omega : A.card ≤ 1) with e|⟨a,e⟩
          · exact notMem_empty k (e ▸ hkA)
          · have ka : k = a := mem_singleton.mp (e ▸ hkA)
            subst a
            exact hk (e ▸ hAC)
        exact Finset.eq_of_subset_of_card_le hsub (small.trans two)
      exact (full S hS).trans (full U hU).symm

/-- The inequality holds for arbitrary nonnegative weights on all windows
of size at most two, not merely for weights factoring into vertex weights. -/
theorem weighted_boundary [Nonempty V] (C : Finset (Finset V)) (empty : ∅ ∈ C)
    (W : Finset (Finset V)) (small : ∀ T ∈ W, T.card ≤ 2)
    (w : Finset V → ℝ) (nonneg : ∀ T ∈ W, 0 ≤ w T) :
    ∃ k : V, (∑ T ∈ W, w T * ((omits C k T).card : ℝ)) ≤
      ∑ T ∈ W, w T * ((contains C k T).card : ℝ) := by
  obtain ⟨k,hk⟩ := pointwise_boundary C empty
  refine ⟨k,Finset.sum_le_sum (fun T hT => ?_)⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk T (small T hT)) (nonneg T hT)


section Original
variable [Fintype V]

def present (F : Finset (Finset V)) (k : V) (B : Finset V) :=
  F.filter (fun A => B ⊆ A ∧ k ∈ A ∧ k ∉ B)

def absent (F : Finset (Finset V)) (k : V) (B : Finset V) :=
  F.filter (fun A => B ⊆ A ∧ k ∉ A)

theorem count_present (F : Finset (Finset V)) (k : V) (B : Finset V)
    (h : k ∉ B) :
    (contains (F.image compl) k Bᶜ).card = (present F k B).card := by
  have e : contains (F.image compl) k Bᶜ = (present F k B).image compl := by
    ext S
    simp only [contains, present,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨A,ha,rfl⟩,sub,hk⟩
      exact ⟨A,⟨ha,compl_subset_compl.mp sub,by simpa using hk,h⟩,rfl⟩
    · rintro ⟨A,⟨ha,sub,hk,_⟩,rfl⟩
      exact ⟨⟨A,ha,rfl⟩,compl_subset_compl.mpr sub,by simpa using hk⟩
  rw [e,Finset.card_image_of_injective _ compl_injective]

theorem count_absent (F : Finset (Finset V)) (k : V) (B : Finset V) :
    (omits (F.image compl) k Bᶜ).card = (absent F k B).card := by
  have e : omits (F.image compl) k Bᶜ = (absent F k B).image compl := by
    ext S
    simp only [omits, absent,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨A,ha,rfl⟩,sub,hk⟩
      exact ⟨A,⟨ha,compl_subset_compl.mp sub,by simpa using hk⟩,rfl⟩
    · rintro ⟨A,⟨ha,sub,hk⟩,rfl⟩
      exact ⟨⟨A,ha,rfl⟩,compl_subset_compl.mpr sub,by simpa using hk⟩
  rw [e,Finset.card_image_of_injective _ compl_injective]

/-- Written in terms of original sets, all monomials whose support misses
at most two coordinates have simultaneously nonnegative coefficient
for the same k. -/
theorem coefficient_boundary [Nonempty V] (F : Finset (Finset V))
    (top : (univ : Finset V) ∈ F) :
    ∃ k : V, ∀ B : Finset V, Bᶜ.card ≤ 2 → (absent F k B).card ≤ (present F k B).card := by
  have bot : ∅ ∈ F.image compl := mem_image.mpr ⟨univ,top,compl_univ⟩
  obtain ⟨k,hk⟩ := pointwise_boundary _ bot
  refine ⟨k,fun B small => ?_⟩
  by_cases b : k ∈ B
  · have e : absent F k B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro A ha
      exact (mem_filter.mp ha).2.2 ((mem_filter.mp ha).2.1 b)
    rw [e]; exact Nat.zero_le _
  · rw [← count_absent,← count_present F k B b]
    exact hk Bᶜ small

theorem weighted_coefficients [Nonempty V] (F : Finset (Finset V))
    (top : (univ : Finset V) ∈ F) (m : ℕ) (near : Fintype.card V ≤ m+2)
    (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ k : V, (∑ B ∈ (univ : Finset V).powersetCard m,
          (∏ i ∈ B, x i) * ((absent F k B).card : ℝ)) ≤
      ∑ B ∈ (univ : Finset V).powersetCard m,
          (∏ i ∈ B, x i) * ((present F k B).card : ℝ) := by
  obtain ⟨k,hk⟩ := coefficient_boundary F top
  refine ⟨k,Finset.sum_le_sum (fun B hB => ?_)⟩
  have hBc : Bᶜ.card ≤ 2 := by
    rw [Finset.card_compl, (mem_powersetCard.mp hB).2]
    omega
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk B hBc) (Finset.prod_nonneg fun i _ => hx i)

end Original
end UnionClosedBoundary


namespace UnionClosedBoundary
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

def InterClosed (C : Finset (Finset V)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, A ∩ B ∈ C

private theorem card_two_form {S : Finset V} {k : V} (hk : k ∈ S)
    (h : S.card = 2) : ∃ l, k ≠ l ∧ S = {k, l} := by
  have one : (S.erase k).card = 1 := by rw [card_erase_of_mem hk,h]
  obtain ⟨l, hl⟩ := card_eq_one.mp one
  have ne : k ≠ l := by
    intro e; subst l
    exact notMem_erase k S (hl ▸ mem_singleton_self k)
  exact ⟨l,ne,(insert_erase hk).symm.trans (congrArg (insert k) hl)⟩

private theorem companion {C : Finset (Finset V)} (close : InterClosed C) {k l : V}
    (ne : k ≠ l) (no : {k} ∉ C) (pair : {k,l} ∈ C) {S : Finset V}
    (hS : S ∈ C) (hk : k ∈ S) : l ∈ S := by
  by_contra hl
  have eq : ({k,l} : Finset V) ∩ S = {k} := by
    ext x
    simp only [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨rfl | rfl,h⟩
      · rfl
      · exact (hl h).elim
    · rintro rfl
      exact ⟨Or.inl rfl,hk⟩
  exact no (eq ▸ close _ pair S hS)

private theorem count_two {C : Finset (Finset V)} {k l : V}
    (ne : k ≠ l) (T : Finset V) (small : T.card ≤ 3)
    (comp : ∀ S ∈ C, k ∈ S → l ∈ S) : (omits C k T).card ≤ 2 := by
  apply card_le_card_of_injOn (fun S => if S = ({k,l} : Finset V) then false else true)
    (t := (univ : Finset Bool))
  · intro S _; exact mem_univ _
  · intro A ha B hb e
    obtain ⟨hAC,hAT,hAk⟩ := mem_filter.mp ha
    obtain ⟨hBC,hBT,hBk⟩ := mem_filter.mp hb
    have hAl := comp A hAC hAk
    have hBl := comp B hBC hBk
    have full (S : Finset V) (sk : k ∈ S) (sl : l ∈ S) (st : S ⊆ T)
        (hne : S ≠ {k,l}) : S = T := by
      have sub : ({k,l} : Finset V) ⊆ S := by simpa [insert_subset_iff] using And.intro sk sl
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm hne⟩)
      have hp : ({k,l} : Finset V).card = 2 := by simp [ne]
      exact eq_of_subset_of_card_le st (by omega)
    by_cases hA : A = {k,l} <;> by_cases hB : B = {k,l} <;> simp [hA,hB] at e
    · exact hA.trans hB.symm
    · exact (full A hAk hAl hAT hA).trans (full B hBk hBl hBT hB).symm

/-- If a singleton is missing, one fixed coordinate works for every
window of size at most three. -/
theorem third_pointwise_of_missing (C : Finset (Finset V)) (empty : ∅ ∈ C)
    (close : InterClosed C) (missing : ∃ k : V, {k} ∉ C) :
    ∃ k : V, ∀ T : Finset V, T.card ≤ 3 →
      (omits C k T).card ≤ (contains C k T).card := by
  classical
  have bot (k : V) (T : Finset V) : (∅ : Finset V) ∈ contains C k T :=
    mem_filter.mpr ⟨empty,empty_subset _,notMem_empty _⟩
  by_cases hnp : ∃ k : V, {k} ∉ C ∧ ∀ l, k ≠ l → {k,l} ∉ C
  · obtain ⟨k,no,np⟩ := hnp
    refine ⟨k,fun T small => ?_⟩
    apply card_le_card_of_injOn (fun _ => (∅ : Finset V))
    · intro S _; exact bot k T
    · intro A ha B hb _
      have full (S : Finset V) (hs : S ∈ omits C k T) : S = T := by
        obtain ⟨hc,sub,hk⟩ := mem_filter.mp hs
        have zero : S.card ≠ 0 := by
          intro e; exact notMem_empty k (card_eq_zero.mp e ▸ hk)
        have one : S.card ≠ 1 := by
          intro e; obtain ⟨l,rfl⟩ := card_eq_one.mp e
          exact no (by simpa [mem_singleton.mp hk] using hc)
        have two : S.card ≠ 2 := by
          intro e; obtain ⟨l,ne,rfl⟩ := card_two_form hk e
          exact np l ne hc
        exact eq_of_subset_of_card_le sub (by omega)
      exact (full A ha).trans (full B hb).symm
  have hasPair : ∀ k : V, {k} ∉ C → ∃ l, k ≠ l ∧ {k,l} ∈ C := by
    intro k hk
    by_contra! hn
    exact hnp ⟨k,hk,hn⟩
  have works (k l : V) (ne : k ≠ l) (comp : ∀ S ∈ C, k ∈ S → l ∈ S)
      (extra : ∀ T : Finset V, T.card ≤ 3 → 2 ≤ (omits C k T).card →
        ∃ j ∈ T, j ≠ k ∧ {j} ∈ C) :
      ∀ T : Finset V, T.card ≤ 3 → (omits C k T).card ≤ (contains C k T).card := by
    intro T small
    have pos : 0 < (contains C k T).card := card_pos.mpr ⟨∅,bot k T⟩
    by_cases h : (omits C k T).card ≤ 1
    · omega
    obtain ⟨j,jT,nj,jC⟩ := extra T small (by omega)
    have mem : ({j} : Finset V) ∈ contains C k T :=
      mem_filter.mpr ⟨jC,singleton_subset_iff.mpr jT,by simpa [eq_comm] using nj⟩
    have lower : 2 ≤ (contains C k T).card := by
      simpa using card_le_card (show {({j} : Finset V), ∅} ⊆ contains C k T by
        simp [insert_subset_iff,mem,bot])
    exact (count_two ne T small comp).trans lower
  by_cases hp : ∃ k l : V, k ≠ l ∧ {k} ∉ C ∧ {l} ∈ C ∧ {k,l} ∈ C
  · obtain ⟨k,l,ne,no,sl,pair⟩ := hp
    have comp := @companion V _ C close k l ne no pair
    refine ⟨k,works k l ne (fun S hS hk => comp hS hk) ?_⟩
    intro T _ count
    obtain ⟨S,hS⟩ := card_pos.mp (show 0 < (omits C k T).card by omega)
    obtain ⟨hC,sub,hk⟩ := mem_filter.mp hS
    exact ⟨l,sub (comp hC hk),ne.symm,sl⟩
  obtain ⟨k,no⟩ := missing
  obtain ⟨l,ne,pair⟩ := hasPair k no
  have nsl : {l} ∉ C := fun hl => hp ⟨k,l,ne,no,hl,pair⟩
  have comp := @companion V _ C close k l ne no pair
  have comp' := @companion V _ C close l k ne.symm nsl (by simpa [pair_comm] using pair)
  refine ⟨k,works k l ne (fun S hS hk => comp hS hk) ?_⟩
  intro T small count
  have ex : ∃ S ∈ omits C k T, S ≠ ({k,l} : Finset V) := by
    by_contra! hn
    have hsub : omits C k T ⊆ {({k,l} : Finset V)} := fun S hs =>
      mem_singleton.mpr (hn S hs)
    have hc := card_le_card hsub
    rw [card_singleton] at hc
    omega
  obtain ⟨S,hs,nS⟩ := ex
  obtain ⟨hSC,hST,hSk⟩ := mem_filter.mp hs
  have hSl := comp hSC hSk
  have non : (S \ ({k,l} : Finset V)).Nonempty := by
    apply sdiff_nonempty.mpr
    intro h
    apply nS
    exact Subset.antisymm h (by simpa [insert_subset_iff] using And.intro hSk hSl)
  obtain ⟨j,hj⟩ := non
  obtain ⟨jS,jnot⟩ := mem_sdiff.mp hj
  have jk : j ≠ k := fun e => jnot (by simp [e])
  have jl : j ≠ l := fun e => jnot (by simp [e])
  have covers : S ⊆ {k,l,j} := by
    have incl : ({k,l,j} : Finset V) ⊆ S := by simp [insert_subset_iff,hSk,hSl,jS]
    have hc : ({k,l,j} : Finset V).card = 3 := by
      simp [ne,jk.symm,jl.symm]
    exact (eq_of_subset_of_card_le incl (by have := card_le_card hST; omega)).ge
  refine ⟨j,hST jS,jk,?_⟩
  by_contra hn
  obtain ⟨i,ji,P⟩ := hasPair j hn
  have iS := companion close ji hn P hSC jS
  rcases (by simpa using covers iS : i = k ∨ i = l ∨ i = j) with ik|il|ij
  · subst i
    have e : l = j := (mem_insert.mp (comp P (by simp))).resolve_right
      (fun h => ne.symm (mem_singleton.mp h))
    exact jl e.symm
  · subst i
    have e : k = j := by simpa [ne,ne.symm] using comp' P (by simp)
    exact jk e.symm
  · exact ji ij.symm


theorem column_balance (T : Finset V) (k : V) (hk : k ∈ T) :
    (omits T.powerset k T).card = (contains T.powerset k T).card := by
  apply le_antisymm
  · apply card_le_card_of_injOn (fun S => S.erase k)
    · intro S hs
      obtain ⟨_,sub,sk⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),
        (erase_subset _ _).trans sub, notMem_erase _ _⟩
    · intro A ha B hb e
      exact (insert_erase (mem_filter.mp ha).2.2).symm.trans
        ((congrArg (insert k) e).trans (insert_erase (mem_filter.mp hb).2.2))
  · apply card_le_card_of_injOn (insert k)
    · intro S hs
      have sub : insert k S ⊆ T := insert_subset_iff.mpr ⟨hk,(mem_filter.mp hs).2.1⟩
      exact mem_filter.mpr ⟨mem_powerset.mpr sub,sub,mem_insert_self _ _⟩
    · intro A ha B hb e
      simpa only [erase_insert (mem_filter.mp ha).2.2,erase_insert (mem_filter.mp hb).2.2]
        using congrArg (fun S : Finset V => S.erase k) e

theorem mass_formula (C : Finset (Finset V)) (T : Finset V) :
    (∑ k ∈ T, (((contains C k T).card : ℝ) - (omits C k T).card)) =
      ∑ S ∈ T.powerset, if S ∈ C then ((T.card : ℝ) - 2 * S.card) else 0 := by
  classical
  have L (k : V) : contains C k T = T.powerset.filter (fun S => S ∈ C ∧ k ∉ S) := by
    ext S; simp only [contains,mem_filter,mem_powerset]; tauto
  have R (k : V) : omits C k T = T.powerset.filter (fun S => S ∈ C ∧ k ∈ S) := by
    ext S; simp only [omits,mem_filter,mem_powerset]; tauto
  have l (k : V) : ((contains C k T).card : ℝ) =
      ∑ S ∈ T.powerset, if S ∈ C ∧ k ∉ S then 1 else 0 := by
    rw [L,card_filter,Nat.cast_sum]
    simp
  have r (k : V) : ((omits C k T).card : ℝ) =
      ∑ S ∈ T.powerset, if S ∈ C ∧ k ∈ S then 1 else 0 := by
    rw [R,card_filter,Nat.cast_sum]
    simp
  simp only [l,r,Finset.sum_sub_distrib (s := T)]
  rw [Finset.sum_comm (s := T), Finset.sum_comm (s := T), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S hs
  by_cases hC : S ∈ C
  · have sub : S ⊆ T := mem_powerset.mp hs
    simp only [hC,true_and,ite_true]
    have cast_card (p : V → Prop) [DecidablePred p] :
        ((T.filter p).card : ℝ) = ∑ x ∈ T, if p x then 1 else 0 := by
      rw [card_filter,Nat.cast_sum]
      simp
    rw [← cast_card (fun x => x ∉ S), ← cast_card (fun x => x ∈ S)]
    have eq1 : T.filter (fun x => x ∈ S) = S := by
      ext x
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun h => sub h
    have eq2 : T.filter (fun x => x ∉ S) = T \ S := by ext x; simp
    rw [eq1,eq2,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
    ring
  · simp [hC]

/-- When all singleton patterns exist, the *sum* of the balances is
nonnegative in each window of size at most four. A fixed element need
not work for all windows. -/
theorem fourth_mass_of_singletons (C : Finset (Finset V)) (empty : ∅ ∈ C)
    (T : Finset V) (singles : ∀ k ∈ T, {k} ∈ C) (small : T.card ≤ 4) :
    0 ≤ ∑ k ∈ T, (((contains C k T).card : ℝ) - (omits C k T).card) := by
  classical
  have baseline : (∑ S ∈ T.powerset, ((T.card : ℝ) - 2 * S.card)) = 0 := by
    have h := mass_formula T.powerset T
    simp only [Finset.sum_ite_mem, inter_self] at h
    rw [← h]
    apply Finset.sum_eq_zero
    intro k hk
    rw [column_balance T k hk,sub_self]
  rw [mass_formula]
  nth_rw 1 [← baseline]
  apply Finset.sum_le_sum
  intro S hS
  by_cases h : S ∈ C
  · simp [h]
  · rw [if_neg h]
    have ge : 2 ≤ S.card := by
      have h0 : S.card ≠ 0 := fun e => h (card_eq_zero.mp e ▸ empty)
      have h1 : S.card ≠ 1 := by
        intro e
        obtain ⟨k,rfl⟩ := card_eq_one.mp e
        exact h (singles k ((mem_powerset.mp hS) (mem_singleton_self k)))
      omega
    have e : T.card ≤ 2 * S.card := by omega
    exact sub_nonpos.mpr (show (T.card : ℝ) ≤ 2 * (S.card : ℝ) by exact_mod_cast e)

theorem weighted_third [Fintype V] [Nonempty V] (C : Finset (Finset V))
    (empty : ∅ ∈ C) (close : InterClosed C)
    (W : Finset (Finset V)) (small : ∀ T ∈ W, T.card ≤ 3)
    (w : Finset V → ℝ) (nonneg : ∀ T ∈ W, 0 ≤ w T) :
    ∃ k : V, (∑ T ∈ W, w T * (if k ∈ T then ((omits C k T).card : ℝ) else 0)) ≤
      ∑ T ∈ W, w T * (if k ∈ T then ((contains C k T).card : ℝ) else 0) := by
  classical
  by_cases singles : ∀ k : V, {k} ∈ C
  · by_contra! h
    have neg : (∑ k : V, ((∑ T ∈ W, w T * (if k ∈ T then ((contains C k T).card : ℝ) else 0)) -
        ∑ T ∈ W, w T * (if k ∈ T then ((omits C k T).card : ℝ) else 0))) < 0 := by
      apply Finset.sum_neg
      · intro k _; exact sub_neg.mpr (h k)
      · exact Finset.univ_nonempty
    have pos : 0 ≤ (∑ k : V, ((∑ T ∈ W, w T * (if k ∈ T then ((contains C k T).card : ℝ) else 0)) -
        ∑ T ∈ W, w T * (if k ∈ T then ((omits C k T).card : ℝ) else 0))) := by
      simp only [← Finset.sum_sub_distrib, ← mul_sub]
      rw [Finset.sum_comm]
      apply Finset.sum_nonneg
      intro T ht
      rw [← Finset.mul_sum]
      apply mul_nonneg (nonneg T ht)
      have eq (k : V) : ((if k ∈ T then ((contains C k T).card : ℝ) else 0) -
          if k ∈ T then ((omits C k T).card : ℝ) else 0) =
          if k ∈ T then (((contains C k T).card : ℝ) - (omits C k T).card) else 0 := by
        split <;> simp_all
      simp only [eq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact fourth_mass_of_singletons C empty T (fun k _ => singles k) (by have := small T ht; omega)
    exact not_lt_of_ge pos neg
  · obtain ⟨k,hk⟩ := third_pointwise_of_missing C empty close (not_forall.mp singles)
    refine ⟨k,Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left ?_ (nonneg T hT)⟩
    split <;> first | exact_mod_cast hk T (small T hT) | exact le_rfl


section Original
variable [Fintype V] [Nonempty V]

omit [Nonempty V] in
theorem weighted_coefficients_of_windows (F : Finset (Finset V))
    (top : (univ : Finset V) ∈ F)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    {d : ℕ}
    (win : ∀ (C : Finset (Finset V)), ∅ ∈ C → InterClosed C →
        ∀ (W : Finset (Finset V)), (∀ T ∈ W, T.card ≤ d) →
        ∀ (w : Finset V → ℝ), (∀ T ∈ W, 0 ≤ w T) →
        ∃ k : V, (∑ T ∈ W, w T * (if k ∈ T then ((omits C k T).card : ℝ) else 0)) ≤
          ∑ T ∈ W, w T * (if k ∈ T then ((contains C k T).card : ℝ) else 0))
    (m : ℕ) (near : Fintype.card V ≤ m+d) (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ k : V, (∑ B ∈ (univ : Finset V).powersetCard m,
          (∏ i ∈ B, x i) * ((absent F k B).card : ℝ)) ≤
      ∑ B ∈ (univ : Finset V).powersetCard m,
          (∏ i ∈ B, x i) * ((present F k B).card : ℝ) := by
  classical
  have bot : ∅ ∈ F.image compl := mem_image.mpr ⟨univ,top,compl_univ⟩
  have cl : InterClosed (F.image compl) := by
    rintro _ hA _ hB
    obtain ⟨A,hAF,rfl⟩ := mem_image.mp hA
    obtain ⟨B,hBF,rfl⟩ := mem_image.mp hB
    exact mem_image.mpr ⟨A ∪ B,closed A hAF B hBF,compl_union A B⟩
  let W := (univ : Finset V).powersetCard m
  have small : ∀ T ∈ W.image compl, T.card ≤ d := by
    intro T hT
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hT
    rw [card_compl, (mem_powersetCard.mp hB).2]
    omega
  obtain ⟨k,hk⟩ := win _ bot cl _ small
    (fun T => ∏ i ∈ Tᶜ, x i) (fun T _ => Finset.prod_nonneg fun i _ => hx i)
  rw [Finset.sum_image (fun _ _ _ _ e => compl_injective e),
      Finset.sum_image (fun _ _ _ _ e => compl_injective e)] at hk
  have a (B : Finset V) :
      (if k ∈ Bᶜ then ((omits (F.image compl) k Bᶜ).card : ℝ) else 0) =
        (absent F k B).card := by
    by_cases h : k ∈ B
    · have z : absent F k B = ∅ := eq_empty_iff_forall_notMem.mpr fun A ha =>
        (mem_filter.mp ha).2.2 ((mem_filter.mp ha).2.1 h)
      simp [h,z]
    · simp [h,count_absent]
  have b (B : Finset V) :
      (if k ∈ Bᶜ then ((contains (F.image compl) k Bᶜ).card : ℝ) else 0) =
        (present F k B).card := by
    by_cases h : k ∈ B
    · have z : present F k B = ∅ := eq_empty_iff_forall_notMem.mpr fun A ha =>
        (mem_filter.mp ha).2.2.2 h
      simp [h,z]
    · simpa only [mem_compl,if_pos h] using
        congrArg (fun n : ℕ => (n : ℝ)) (count_present F k B h)
  exact ⟨k,by simpa only [compl_compl,a,b] using hk⟩

/-- Phan's weighted inequality whenever the requested degree is within
three of the order of the ground set. -/
theorem weighted_coefficients_third (F : Finset (Finset V))
    (top : (univ : Finset V) ∈ F)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (m : ℕ) (near : Fintype.card V ≤ m+3) (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ k : V, (∑ B ∈ (univ : Finset V).powersetCard m,
          (∏ i ∈ B, x i) * ((absent F k B).card : ℝ)) ≤
      ∑ B ∈ (univ : Finset V).powersetCard m,
          (∏ i ∈ B, x i) * ((present F k B).card : ℝ) :=
  weighted_coefficients_of_windows F top closed weighted_third m near x hx

omit [DecidableEq V] [Fintype V] [Nonempty V] in
private theorem weighted_counts_transpose (F : Finset (Finset V)) (W : Finset (Finset V))
    (P : Finset V → Finset V → Prop) [∀ B A, Decidable (P B A)]
    (w : Finset V → ℝ) :
    (∑ B ∈ W, w B * ((F.filter (P B)).card : ℝ)) =
      ∑ A ∈ F, ∑ B ∈ W.filter (fun B => P B A), w B := by
  classical
  have card_eq (B : Finset V) :
      ((F.filter (P B)).card : ℝ) = ∑ A ∈ F, if P B A then 1 else 0 := by
    rw [card_filter,Nat.cast_sum]
    simp
  simp only [card_eq, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  split <;> simp_all

omit [Nonempty V] in
theorem phan_of_coefficients (F : Finset (Finset V))
    (m : ℕ) (x : V → ℝ)
    (coeff : ∃ k : V, (∑ B ∈ (univ : Finset V).powersetCard m,
          (∏ i ∈ B, x i) * ((absent F k B).card : ℝ)) ≤
      ∑ B ∈ (univ : Finset V).powersetCard m,
          (∏ i ∈ B, x i) * ((present F k B).card : ℝ)) :
    ∃ k : V,
      (∑ A ∈ F.filter (fun A => k ∉ A), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  classical
  obtain ⟨k,h⟩ := coeff
  refine ⟨k,?_⟩
  simp only [absent,present,weighted_counts_transpose] at h
  have a (A : Finset V) :
      ((univ : Finset V).powersetCard m).filter (fun B => B ⊆ A ∧ k ∉ A) =
        if k ∉ A then A.powersetCard m else ∅ := by
    split <;> rename_i hA <;> ext B <;> simp [hA, mem_powersetCard, subset_univ, and_comm]
  have b (A : Finset V) :
      ((univ : Finset V).powersetCard m).filter (fun B => B ⊆ A ∧ k ∈ A ∧ k ∉ B) =
        if k ∈ A then (A.erase k).powersetCard m else ∅ := by
    split <;> rename_i hA <;> ext B <;> simp [hA, mem_powersetCard,subset_univ,subset_erase, and_comm]
  simp only [a,b] at h
  simp only [Finset.sum_filter]
  convert h using 1 <;> apply Finset.sum_congr rfl <;> intro A _ <;> split <;> simp_all

/-- The nested sums in the posted conjecture, in their original order. -/
theorem phan_third (F : Finset (Finset V))
    (top : (univ : Finset V) ∈ F)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (m : ℕ) (near : Fintype.card V ≤ m+3) (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ k : V,
      (∑ A ∈ F.filter (fun A => k ∉ A), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i :=
  phan_of_coefficients F m x (weighted_coefficients_third F top closed m near x hx)

end Original
end UnionClosedBoundary


namespace UnionClosedBoundary
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- The least pattern containing k, when k occurs. -/
def IsCore (C : Finset (Finset V)) (k : V) (K : Finset V) : Prop :=
  K ∈ C ∧ k ∈ K ∧ ∀ S ∈ C, k ∈ S → K ⊆ S

theorem core_exists {C : Finset (Finset V)} (cl : InterClosed C)
    (k : V) (h : ∃ S ∈ C, k ∈ S) : ∃ K, IsCore C k K := by
  classical
  obtain ⟨S,hS,sm⟩ := (C.filter (fun S => k ∈ S)).exists_min_image
    (fun S => S.card) (by obtain ⟨A,hA,hk⟩ := h; exact ⟨A,mem_filter.mpr ⟨hA,hk⟩⟩)
  obtain ⟨hSC,hkS⟩ := mem_filter.mp hS
  refine ⟨S,hSC,hkS,fun T hT hkT => ?_⟩
  have hI : S ∩ T ∈ C.filter (fun S => k ∈ S) :=
    mem_filter.mpr ⟨cl S hSC T hT,mem_inter.mpr ⟨hkS,hkT⟩⟩
  rw [← eq_of_subset_of_card_le inter_subset_left (sm _ hI)]
  exact inter_subset_right

theorem complement_injection
    {C : Finset (Finset V)} (bot : ∅ ∈ C) (K : V → Finset V)
    (core : ∀ k, IsCore C k (K k)) (k : V) (T : Finset V)
    (maxK : ∀ j, (K j).card ≤ (K k).card)
    (aux : T.card ≤ (K k).card + 1 ∨
      (T.card ≤ (K k).card + 2 ∧ ∃ L ∈ C, L.Nonempty ∧ L ⊆ K k ∧ k ∉ L)) :
    (omits C k T).card ≤ (contains C k T).card := by
  classical
  let A := K k
  let extra := fun S : Finset V => S \ A
  have extS (S : Finset V) (hS : S ∈ omits C k T) : A ⊆ S :=
    (core k).2.2 S (mem_filter.mp hS).1 (mem_filter.mp hS).2.2
  have bound (S : Finset V) (hS : S ∈ omits C k T) :
      (extra S).card + A.card ≤ T.card := by
    rw [card_sdiff_add_card_eq_card (extS S hS)]
    exact card_le_card (mem_filter.mp hS).2.1
  have recover (S : Finset V) (hS : S ∈ omits C k T) : A ∪ extra S = S :=
    union_sdiff_of_subset (extS S hS)
  have good (S : Finset V) (hS : S ∈ omits C k T) (j : V) (hj : j ∈ extra S) :
      K j ⊆ T ∧ k ∉ K j := by
    have h := mem_sdiff.mp hj
    have sub := (core j).2.2 S (mem_filter.mp hS).1 h.1
    refine ⟨sub.trans (mem_filter.mp hS).2.1,?_⟩
    intro hkj
    have inc := (core k).2.2 _ (core j).1 hkj
    have eq := eq_of_subset_of_card_le inc (maxK j)
    exact h.2 (show j ∈ K k by rw [eq]; exact (core j).2.1)
  let el : (Finset V) → V := fun S => if h : (extra S).Nonempty then h.choose else k
  have elmem (S : Finset V) (h : (extra S).Nonempty) : el S ∈ extra S := by
    simp only [el,dif_pos h]
    exact h.choose_spec
  rcases aux with large|⟨ub,L,lC,ln,lA,lk⟩
  · have hlarge : T.card ≤ A.card + 1 := large
    apply card_le_card_of_injOn (fun S => if (extra S).Nonempty then K (el S) else ∅)
    · intro S hS
      dsimp only
      split
      · rename_i h
        exact mem_filter.mpr ⟨(core _).1,(good S hS _ (elmem S h)).1,(good S hS _ (elmem S h)).2⟩
      · exact mem_filter.mpr ⟨bot,empty_subset _,notMem_empty _⟩
    · intro S hS U hU he
      have one (P : Finset V) (hP : P ∈ omits C k T) (nP : (extra P).Nonempty) :
          extra P = {el P} := by
        have b := bound P hP
        apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr (elmem P nP)) _).symm
        rw [card_singleton]
        omega
      by_cases h : (extra S).Nonempty <;> by_cases h' : (extra U).Nonempty
      · simp only [if_pos h,if_pos h'] at he
        have elS := (core (el S)).2.1
        have hu : el S ∈ U := (core (el U)).2.2 U (mem_filter.mp hU).1
          (mem_sdiff.mp (elmem U h')).1 (he ▸ elS)
        have eq : el S = el U := by
          have z : el S ∈ extra U := mem_sdiff.mpr ⟨hu,(mem_sdiff.mp (elmem S h)).2⟩
          rwa [one U hU h',mem_singleton] at z
        rw [← recover S hS,← recover U hU,one S hS h,one U hU h',eq]
      · simp only [if_pos h,if_neg h'] at he
        exact (notMem_empty _ (he ▸ (core (el S)).2.1)).elim
      · simp only [if_neg h,if_pos h'] at he
        exact (notMem_empty _ (he.symm ▸ (core (el U)).2.1)).elim
      · rw [← recover S hS,← recover U hU,not_nonempty_iff_eq_empty.mp h,not_nonempty_iff_eq_empty.mp h']
  · have ubA : T.card ≤ A.card + 2 := ub
    have aux2 (S : Finset V) (hS : S ∈ omits C k T) : (extra S).card ≤ 2 := by
      have b := bound S hS
      omega
    let f := fun S : Finset V =>
      if (extra S).card = 2 then L
      else if (extra S).Nonempty then K (el S) else ∅
    apply card_le_card_of_injOn f
    · intro S hS
      dsimp only [f]
      split
      · exact mem_filter.mpr ⟨lC,lA.trans ((extS S hS).trans (mem_filter.mp hS).2.1),lk⟩
      · split
        · rename_i h
          exact mem_filter.mpr ⟨(core _).1,(good S hS _ (elmem S h)).1,(good S hS _ (elmem S h)).2⟩
        · exact mem_filter.mpr ⟨bot,empty_subset _,notMem_empty _⟩
    · intro S hS U hU eq
      have tag (P : Finset V) (hP : P ∈ omits C k T) :
          (extra P).card = 2 ↔ f P = L := by
        dsimp only [f]
        split
        · simp_all
        · rename_i no
          simp only [no,false_iff]
          split
          · rename_i ne
            intro e
            have hp := (core (el P)).2.1
            rw [e] at hp
            exact (mem_sdiff.mp (elmem P ne)).2 (lA hp)
          · exact fun e => notMem_empty ln.choose (e.symm ▸ ln.choose_spec)
      by_cases h : (extra S).card = 2
      · have h' := (tag U hU).mpr (eq ▸ (tag S hS).mp h)
        have full (P : Finset V) (hP : P ∈ omits C k T) (h2 : (extra P).card = 2) : P = T := by
          have hh := card_sdiff_add_card_eq_card (extS P hP)
          change (extra P).card + A.card = P.card at hh
          rw [h2] at hh
          exact eq_of_subset_of_card_le (mem_filter.mp hP).2.1 (by omega)
        exact (full S hS h).trans (full U hU h').symm
      · have h' : (extra U).card ≠ 2 := fun ht => h ((tag S hS).mpr (eq.symm ▸ (tag U hU).mp ht))
        dsimp only [f] at eq
        simp only [if_neg h, if_neg h'] at eq
        have one (P : Finset V) (hP : P ∈ omits C k T)
            (nP : (extra P).Nonempty) (n2 : (extra P).card ≠ 2) :
            extra P = {el P} := by
          have b := aux2 P hP
          exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (elmem P nP))
            (by rw [card_singleton]; omega)).symm
        by_cases s : (extra S).Nonempty <;> by_cases u : (extra U).Nonempty
        · simp only [if_pos s,if_pos u] at eq
          have hu : el S ∈ U := (core (el U)).2.2 U (mem_filter.mp hU).1
            (mem_sdiff.mp (elmem U u)).1 (eq ▸ (core (el S)).2.1)
          have e : el S = el U := by
            have z : el S ∈ extra U := mem_sdiff.mpr ⟨hu,(mem_sdiff.mp (elmem S s)).2⟩
            rwa [one U hU u h',mem_singleton] at z
          rw [← recover S hS,← recover U hU,one S hS s h,one U hU u h',e]
        · simp only [if_pos s,if_neg u] at eq
          exact (notMem_empty _ (eq ▸ (core (el S)).2.1)).elim
        · simp only [if_neg s,if_pos u] at eq
          exact (notMem_empty _ (eq.symm ▸ (core (el U)).2.1)).elim
        · rw [← recover S hS,← recover U hU,not_nonempty_iff_eq_empty.mp s,not_nonempty_iff_eq_empty.mp u]


def balance (C : Finset (Finset V)) (k : V) (T : Finset V) : ℝ :=
  (contains C k T).card - (omits C k T).card

theorem averaged {C : Finset (Finset V)} (P : Finset V) (hn : P.Nonempty)
    (W : Finset (Finset V)) (w : Finset V → ℝ) (nn : ∀ T ∈ W, 0 ≤ w T)
    (mass : ∀ T ∈ W, 0 ≤ ∑ k ∈ P ∩ T, balance C k T) :
    ∃ k : V, 0 ≤ ∑ T ∈ W, w T * (if k ∈ T then balance C k T else 0) := by
  classical
  by_contra! h
  have neg : (∑ k ∈ P, ∑ T ∈ W, w T * (if k ∈ T then balance C k T else 0)) < 0 :=
    sum_neg (fun k _ => h k) hn
  rw [sum_comm] at neg
  refine (not_lt_of_ge (sum_nonneg (fun T ht => ?_))) neg
  rw [← mul_sum]
  apply mul_nonneg (nn T ht)
  rw [← sum_filter, filter_mem_eq_inter]
  exact mass T ht

theorem symmetric_mass [Fintype V] [Nonempty V] {d : ℕ}
    (localMass : ∀ (Q : Finset (Finset V)), ∅ ∈ Q → InterClosed Q →
      ∀ U : Finset V, (∀ k ∈ U, {k} ∈ Q) → U.card ≤ d →
        0 ≤ ∑ k ∈ U, balance Q k U)
    (C : Finset (Finset V)) (bot : ∅ ∈ C) (cl : InterClosed C) (K : V → Finset V)
    (core : ∀ k, IsCore C k (K k))
    (symm : ∀ k j, j ∈ K k → K j = K k) :
    ∃ P : Finset V, P.Nonempty ∧
      ∀ T : Finset V, T.card ≤ d → 0 ≤ ∑ k ∈ P ∩ T, balance C k T := by
  classical
  let pick (S : Finset V) (h : S.Nonempty) := h.choose
  let rep (k : V) := pick (K k) ⟨k,(core k).2.1⟩
  have repK (k : V) : rep k ∈ K k := by
    exact Exists.choose_spec (show (K k).Nonempty from ⟨k,(core k).2.1⟩)
  have same (k j : V) (h : j ∈ K k) : rep j = rep k := by
    unfold rep
    congr 1
    exact symm k j h
  have idem (k : V) : rep (rep k) = rep k := same _ _ (repK k)
  let P := univ.filter (fun k => rep k = k)
  have inP (k : V) : rep k ∈ P := mem_filter.mpr ⟨mem_univ _,idem k⟩
  have pRep (k : V) (hk : k ∈ P) : rep k = k := (mem_filter.mp hk).2
  have co (S : Finset V) (hS : S ∈ C) (k : V) : k ∈ S ↔ rep k ∈ S := by
    constructor
    · intro h; exact (core k).2.2 S hS h (repK k)
    · intro h
      have m := (core (rep k)).2.2 S hS h
      rw [symm k (rep k) (repK k)] at m
      exact m (core k).2.1
  refine ⟨P,⟨rep (Classical.choice ‹Nonempty V›),inP _⟩,?_⟩
  intro T small
  let U := (P ∩ T).filter (fun k => K k ⊆ T)
  let Q := C.image (fun S => S ∩ P)
  have usub : U ⊆ P ∩ T := filter_subset _ _
  have ucard : U.card ≤ d := (card_le_card (usub.trans inter_subset_right)).trans small
  have empty : ∅ ∈ Q := mem_image.mpr ⟨∅,bot,empty_inter _⟩
  have sing (k : V) (hk : k ∈ U) : {k} ∈ Q := by
    have kp : k ∈ P := (mem_inter.mp (usub hk)).1
    refine mem_image.mpr ⟨K k,(core k).1,?_⟩
    ext j
    constructor
    · intro h
      obtain ⟨hjk,jp⟩ := mem_inter.mp h
      exact mem_singleton.mpr ((pRep j jp).symm.trans ((same k j hjk).trans (pRep k kp)))
    · intro h
      rw [mem_singleton.mp h]
      exact mem_inter.mpr ⟨(core k).2.1,kp⟩
  have eq_sub (S : Finset V) (hS : S ∈ C) : S ∩ P ⊆ U ↔ S ⊆ T := by
    constructor
    · intro sub k hk
      have hr := sub (mem_inter.mpr ⟨(co S hS k).mp hk,inP k⟩)
      have inc := (mem_filter.mp hr).2
      rw [symm k (rep k) (repK k)] at inc
      exact inc (core k).2.1
    · intro sub k hk
      obtain ⟨ks,kp⟩ := mem_inter.mp hk
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨kp,sub ks⟩,((core k).2.2 S hS ks).trans sub⟩
  have inj : Set.InjOn (fun S : Finset V => S ∩ P) (↑C : Set (Finset V)) := by
    intro S hS R hR e
    ext k
    rw [co S hS,co R hR]
    have h (A : Finset V) : rep k ∈ A ∩ P ↔ rep k ∈ A := by simp [inP]
    change S ∩ P = R ∩ P at e
    rw [← h S,e,h R]
  have counts (k : V) (hk : k ∈ U) (test : Prop → Prop)
      [∀ p, Decidable (test p)] :
      (Q.filter (fun S => S ⊆ U ∧ test (k ∈ S))).card =
        (C.filter (fun S => S ⊆ T ∧ test (k ∈ S))).card := by
    have kp : k ∈ P := (mem_inter.mp (usub hk)).1
    have eq : Q.filter (fun S => S ⊆ U ∧ test (k ∈ S)) =
        (C.filter (fun S => S ⊆ T ∧ test (k ∈ S))).image (fun S => S ∩ P) := by
      ext S
      simp only [Q,mem_filter,mem_image]
      constructor
      · rintro ⟨⟨A,hA,rfl⟩,sub,hkA⟩
        exact ⟨A,⟨hA,(eq_sub A hA).mp sub,by simpa [kp] using hkA⟩,rfl⟩
      · rintro ⟨A,⟨hA,sub,hkA⟩,rfl⟩
        exact ⟨⟨A,hA,rfl⟩,(eq_sub A hA).mpr sub,by simpa [kp] using hkA⟩
    rw [eq,card_image_of_injOn]
    exact inj.mono fun _ h => (mem_filter.mp h).1
  have Qcl : InterClosed Q := by
    intro A hA B hB
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hA
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hB
    refine mem_image.mpr ⟨X ∩ Y,cl X hX Y hY,?_⟩
    ext k; simp only [mem_inter]; tauto
  have mass := localMass Q empty Qcl U sing ucard
  have mass' : 0 ≤ ∑ k ∈ U, balance C k T := by
    convert mass using 1
    apply sum_congr rfl
    intro k hk
    change _ = (((Q.filter (fun S => S ⊆ U ∧ ¬ k ∈ S)).card : ℝ) -
      ((Q.filter (fun S => S ⊆ U ∧ k ∈ S)).card : ℝ))
    have c1 : (contains Q k U).card = (contains C k T).card := by
      convert counts k hk Not using 1 <;> congr 1 <;> ext S <;> simp [contains]
    have c2 : (omits Q k U).card = (omits C k T).card := by
      convert counts k hk id using 1 <;> congr 1 <;> ext S <;> simp [omits]
    change balance C k T = ((contains Q k U).card : ℝ) - (omits Q k U).card
    rw [c1,c2]
    rfl
  refine mass'.trans (sum_le_sum_of_subset_of_nonneg usub (fun k hk hku => ?_))
  have no : omits C k T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro S h
    obtain ⟨sc,st,sk⟩ := mem_filter.mp h
    exact hku (mem_filter.mpr ⟨hk,((core k).2.2 S sc sk).trans st⟩)
  simp [balance,no]


theorem weighted_fourth [Fintype V] [Nonempty V] (C : Finset (Finset V))
    (bot : ∅ ∈ C) (cl : InterClosed C)
    (W : Finset (Finset V)) (small : ∀ T ∈ W, T.card ≤ 4)
    (w : Finset V → ℝ) (nn : ∀ T ∈ W, 0 ≤ w T) :
    ∃ k : V, (∑ T ∈ W, w T * (if k ∈ T then ((omits C k T).card : ℝ) else 0)) ≤
      ∑ T ∈ W, w T * (if k ∈ T then ((contains C k T).card : ℝ) else 0) := by
  classical
  have point (k : V) (h : ∀ T ∈ W, (omits C k T).card ≤ (contains C k T).card) :
      (∑ T ∈ W, w T * (if k ∈ T then ((omits C k T).card : ℝ) else 0)) ≤
        ∑ T ∈ W, w T * (if k ∈ T then ((contains C k T).card : ℝ) else 0) := by
    apply sum_le_sum
    intro T ht
    apply mul_le_mul_of_nonneg_left _ (nn T ht)
    split <;> first | exact_mod_cast h T ht | rfl
  by_cases occ : ∀ k : V, ∃ S ∈ C, k ∈ S
  · choose K core using fun k => core_exists cl k (occ k)
    obtain ⟨k,_,maxK⟩ := (univ : Finset V).exists_max_image (fun k => (K k).card) univ_nonempty
    by_cases large : 3 ≤ (K k).card
    · exact ⟨k,point k fun T ht =>
        complement_injection bot K core k T (fun j => maxK j (mem_univ _))
          (Or.inl (by have := small T ht; omega))⟩
    have smallK (j : V) : (K j).card ≤ 2 := by
      have := maxK j (mem_univ _)
      omega
    by_cases asymm : ∃ i j : V, j ∈ K i ∧ j ≠ i ∧ {j} ∈ C
    · obtain ⟨i,j,hj,ne,hjC⟩ := asymm
      have two : 2 ≤ (K i).card := by
        have sub : ({j,i} : Finset V) ⊆ K i := by simp [insert_subset_iff,hj,(core i).2.1]
        simpa [ne] using card_le_card sub
      exact ⟨i,point i fun T ht =>
        complement_injection bot K core i T (fun a => (smallK a).trans two)
          (Or.inr ⟨by have := small T ht; omega,{j},hjC,singleton_nonempty _,
            singleton_subset_iff.mpr hj,by simpa using ne.symm⟩)⟩
    have symm (i j : V) (hj : j ∈ K i) : K j = K i := by
      by_cases e : j = i
      · subst j; rfl
      have inc := (core j).2.2 _ (core i).1 hj
      have two : 2 ≤ (K j).card := by
        have nc : (K j).card ≠ 0 := Nat.ne_of_gt (card_pos.mpr ⟨j,(core j).2.1⟩)
        have no : (K j).card ≠ 1 := by
          intro one
          obtain ⟨a,ha⟩ := card_eq_one.mp one
          have ja : j = a := mem_singleton.mp (ha ▸ (core j).2.1)
          subst a
          exact asymm ⟨i,j,hj,e,ha ▸ (core j).1⟩
        omega
      exact eq_of_subset_of_card_le inc ((smallK i).trans two)
    obtain ⟨P,hn,hm⟩ := symmetric_mass (fun Q bot _ U sing ub => fourth_mass_of_singletons Q bot U sing ub) C bot cl K core symm
    obtain ⟨i,good⟩ := averaged P hn W w nn (fun T ht => hm T (small T ht))
    refine ⟨i,sub_nonneg.mp ?_⟩
    rw [← sum_sub_distrib]
    convert good using 1
    apply sum_congr rfl
    intro T _
    rw [← mul_sub]
    by_cases hit : i ∈ T <;> simp [hit,balance]
  · obtain ⟨k,nk⟩ := not_forall.mp occ
    refine ⟨k,point k fun T _ => ?_⟩
    have eq : omits C k T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hs
      exact nk ⟨S,(mem_filter.mp hs).1,(mem_filter.mp hs).2.2⟩
    simp [eq]

/-- The original Phan inequality at all degrees within four of the ground-set order. -/
theorem phan_fourth [Fintype V] [Nonempty V] (F : Finset (Finset V))
    (top : (univ : Finset V) ∈ F)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (m : ℕ) (near : Fintype.card V ≤ m+4) (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ k : V,
      (∑ A ∈ F.filter (fun A => k ∉ A), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i :=
  phan_of_coefficients F m x
    (weighted_coefficients_of_windows F top closed weighted_fourth m near x hx)

end UnionClosedBoundary

open Finset in
theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n m F x _ hU cl hx
  obtain ⟨U,hUF,hcard,hcover⟩ := hU
  let V := {i : Fin n // i ∈ U}
  let e : V ↪ Fin n := Function.Embedding.subtype _
  let down (A : Finset (Fin n)) : Finset V := A.subtype (· ∈ U)
  let G := F.image down
  have downUp (A : Finset (Fin n)) (hA : A ∈ F) : (down A).map e = A :=
    Finset.subtype_map_of_mem (hcover A hA)
  have top : (univ : Finset V) ∈ G := by
    apply mem_image.mpr
    refine ⟨U,hUF,?_⟩
    ext a
    simp only [mem_univ,iff_true]
    exact (Finset.mem_subtype (p := fun i : Fin n => i ∈ U) (s := U)).mpr a.property
  have cG (A : Finset V) (hA : A ∈ G) (B : Finset V) (hB : B ∈ G) : A ∪ B ∈ G := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
    refine mem_image.mpr ⟨a ∪ b,cl a ha b hb,?_⟩
    ext i
    rw [mem_union]
    change i ∈ (a ∪ b).subtype (· ∈ U) ↔ i ∈ a.subtype (· ∈ U) ∨ i ∈ b.subtype (· ∈ U)
    exact (Finset.mem_subtype (p := fun j : Fin n => j ∈ U) (s := a ∪ b)).trans
      (mem_union.trans (or_congr
        (Finset.mem_subtype (p := fun j : Fin n => j ∈ U) (s := a)).symm
        (Finset.mem_subtype (p := fun j : Fin n => j ∈ U) (s := b)).symm))
  have cardV : Fintype.card V = U.card := by
    have ee : (univ : Finset V).map e = U := by
      have h : down U = (univ : Finset V) := by
        ext a
        simp only [mem_univ,iff_true]
        exact (Finset.mem_subtype (p := fun i : Fin n => i ∈ U) (s := U)).mpr a.property
      rw [← h]
      exact downUp U hUF
    exact card_univ.symm.trans ((card_map e).symm.trans (congrArg card ee))
  let : Nonempty V := Fintype.card_pos_iff.mp (by rw [cardV,hcard]; omega)
  obtain ⟨k, hk⟩ := UnionClosedBoundary.phan_fourth G top cG m
    (by rw [cardV,hcard]) (fun i : V => x i.val) (fun i => hx i.val)
  have emb (D : Finset V) :
      (∑ B ∈ D.powersetCard m, ∏ i ∈ B, x i.val) =
        ∑ B ∈ (D.map e).powersetCard m, ∏ i ∈ B, x i := by
    rw [powersetCard_map, sum_map]
    apply sum_congr rfl
    intro B _
    change (∏ i ∈ B, x i.val) = ∏ i ∈ B.map e, x i
    rw [prod_map]
    rfl
  have fi (p : Finset (Fin n) → Prop) [DecidablePred p] :
      (F.filter p).image down = G.filter (fun A => p (A.map e)) := by
    ext A
    constructor
    · intro h
      obtain ⟨B,hB,rfl⟩ := mem_image.mp h
      obtain ⟨bf,bp⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨mem_image.mpr ⟨B,bf,rfl⟩,by simpa [downUp B bf] using bp⟩
    · intro h
      obtain ⟨ag,ap⟩ := mem_filter.mp h
      obtain ⟨B,bf,rfl⟩ := mem_image.mp ag
      exact mem_image.mpr ⟨B, mem_filter.mpr ⟨bf,by simpa [downUp B bf] using ap⟩,rfl⟩
  have imageInj : Set.InjOn down ↑F := by
    intro A hA B hB h
    exact (downUp A hA).symm.trans ((congrArg (fun T : Finset V => T.map e) h).trans (downUp B hB))
  have kn (A : Finset V) : k.val ∈ A.map e ↔ k ∈ A := by
    change e k ∈ A.map e ↔ k ∈ A
    exact mem_map' e
  have absentEq : (F.filter (fun A => k.val ∉ A)).image down = G.filter (fun A => k ∉ A) := by
    rw [fi]
    simp only [kn]
  have presentEq : (F.filter (fun A => k.val ∈ A)).image down = G.filter (fun A => k ∈ A) := by
    rw [fi]
    simp only [kn]
  rw [← absentEq,← presentEq,
    sum_image (imageInj.mono fun _ h => (mem_filter.mp h).1),
    sum_image (imageInj.mono fun _ h => (mem_filter.mp h).1)] at hk
  have left (A : Finset (Fin n)) (hA : A ∈ F.filter (fun A => k.val ∉ A)) :
      (∑ B ∈ (down A).powersetCard m, ∏ i ∈ B, x i.val) =
        ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i := by
    rw [emb,downUp A (mem_filter.mp hA).1]
  have right (A : Finset (Fin n)) (hA : A ∈ F.filter (fun A => k.val ∈ A)) :
      (∑ B ∈ ((down A).erase k).powersetCard m, ∏ i ∈ B, x i.val) =
        ∑ B ∈ (A.erase k.val).powersetCard m, ∏ i ∈ B, x i := by
    rw [emb,map_erase,downUp A (mem_filter.mp hA).1]
    rfl
  refine ⟨k.val,?_⟩
  rw [sum_congr rfl left,sum_congr rfl right] at hk
  exact hk

