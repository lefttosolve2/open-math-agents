import OMAReductions.R_arxiv_1811_10503_R2
import Mathlib

-- Reduction arxiv-1811.10503.R2.H2.R2 of step arxiv-1811.10503.R2.H2
-- Credit: @ordinarybob

namespace OMA.R_arxiv_1811_10503_R2_H2_R2

def H1 : Prop := ∀ n prime : ℕ, 8 ≤ n → prime.Prime → n + 1 < prime → prime < n ^ n →
  ∀ entries : Fin n → ZMod prime, Function.Injective entries →
    (∀ index, ∃ other, other ≠ index ∧ ∃ exponent : ℕ, 1 ≤ exponent ∧ exponent < n ∧
      n • entries index = exponent • entries other) →
    ∃ perm : Equiv.Perm (Fin n), Function.Injective (fun index => (index.val + 1) • entries (perm index))

def H2 : Prop := ∀ n rank : ℕ, 8 ≤ n → rank < n → ∀ modulus : Fin rank → ℕ,
  (∀ axis, n + 1 < modulus axis) → (∀ prime : ℕ, prime.Prime → prime ∣ ∏ axis, modulus axis → n + 1 < prime) →
  (¬ (∏ axis, modulus axis).Prime) → (∏ axis, modulus axis) < n ^ n →
  ∀ entries : Fin n → ((axis : Fin rank) → ZMod (modulus axis)), Function.Injective entries →
    (∀ index, ∃ other, other ≠ index ∧ ∃ exponent : ℕ, 1 ≤ exponent ∧ exponent < n ∧
      n • entries index = exponent • entries other) →
    ∃ perm : Equiv.Perm (Fin n), Function.Injective (fun index => (index.val + 1) • entries (perm index))

section Words

variable {Index G : Type} [Fintype Index] [CommMonoid G]

private theorem value_add (generator : Index → G) (left right : Index → ℕ) :
    (∏ index, generator index ^ (left index + right index)) =
      (∏ index, generator index ^ left index) * (∏ index, generator index ^ right index) := by
  simp only [pow_add, Finset.prod_mul_distrib]

private theorem degree_add (left right : Index → ℕ) :
    (∑ index, (left index + right index)) = (∑ index, left index) + ∑ index, right index := by
  simp only [Finset.sum_add_distrib]

private theorem value_point [DecidableEq Index] (generator : Index → G) (index : Index) (amount : ℕ) :
    (∏ other, generator other ^ (if other = index then amount else 0)) = generator index ^ amount := by
  rw [Finset.prod_eq_single index]
  · simp
  · intro other _ different
    simp [different]
  · simp

private theorem degree_point [DecidableEq Index] (index : Index) (amount : ℕ) :
    (∑ other, if other = index then amount else 0) = amount := by simp

theorem bounded_normal_forms (n : ℕ) (generator : Index → G)
    (relation : ∀ index, ∃ other, ∃ exponent : ℕ, exponent < n ∧
      generator index ^ n = generator other ^ exponent) (word : Index → ℕ) :
    ∃ digits : Index → Fin n, (∏ index, generator index ^ (digits index).val) = ∏ index, generator index ^ word index := by
  classical
  let value (gen : Index → G) (counts : Index → ℕ) := ∏ index, gen index ^ counts index
  let degree (counts : Index → ℕ) := ∑ index, counts index
  let point (index : Index) (amount : ℕ) (slot : Index) := if slot = index then amount else 0
  change ∃ digits : Index → Fin n, value generator (fun index => (digits index).val) = value generator word
  generalize htotal : degree word = total
  induction total using Nat.strong_induction_on generalizing word with
  | h total previous =>
    by_cases small : ∀ index, word index < n
    · exact ⟨fun index => ⟨word index, small index⟩, rfl⟩
    push Not at small
    obtain ⟨index, enough⟩ := small
    obtain ⟨other, exponent, lower, replace⟩ := relation index
    let rest := fun slot => if slot = index then word slot - n else word slot
    have old : word = fun slot => rest slot + point index n slot := by
      funext slot
      by_cases hslot : slot = index
      · subst slot
        simp [rest, point, Nat.sub_add_cancel enough]
      · simp [rest, point, hslot]
    let next := fun slot => rest slot + point other exponent slot
    have newWeight : degree next = degree rest + exponent := by
      exact (degree_add rest (point other exponent)).trans (congrArg (degree rest + ·) (degree_point other exponent))
    have oldWeight : degree word = degree rest + n :=
      (congrArg degree old).trans ((degree_add rest (point index n)).trans (congrArg (degree rest + ·) (degree_point index n)))
    have strictly : degree next < total := by omega
    obtain ⟨digits, hdigits⟩ := previous _ strictly next rfl
    refine ⟨digits, hdigits.trans ?_⟩
    calc value generator next = value generator rest * generator other ^ exponent :=
           (value_add generator rest (point other exponent)).trans (congrArg (value generator rest * ·) (value_point generator other exponent))
         _ = value generator rest * generator index ^ n := by rw [replace]
         _ = value generator word := by
           calc _ = value generator (fun slot => rest slot + point index n slot) :=
                  ((value_add generator rest (point index n)).trans (congrArg (value generator rest * ·) (value_point generator index n))).symm
                _ = _ := congrArg (value generator) old.symm

end Words

private theorem generated_words {G : Type} [CommGroup G] [Finite G] (members : Finset G)
    {element : G} (contained : element ∈ Subgroup.closure (members : Set G)) :
    ∃ word : members → ℕ, (∏ index : members, (index : G) ^ word index) = element := by
  classical
  let generator : members → G := fun index => index.1
  let words : Submonoid G := {
    carrier := Set.range (fun word : members → ℕ => ∏ index, generator index ^ word index)
    one_mem' := ⟨fun _ => 0, by simp⟩
    mul_mem' := by
      rintro _ _ ⟨left, rfl⟩ ⟨right, rfl⟩
      exact ⟨_, value_add generator left right⟩ }
  have generators : (members : Set G) ⊆ words := by
    intro item hitem
    let index : members := ⟨item, hitem⟩
    exact ⟨fun other => if other = index then 1 else 0, (value_point generator index 1).trans (pow_one _)⟩
  have lower : Submonoid.closure (members : Set G) ≤ words := Submonoid.closure_le.mpr generators
  apply lower
  rw [← Subgroup.closure_toSubmonoid_of_finite]
  exact contained

theorem generated_card_bound {G : Type} [CommGroup G] [Finite G] (members : Finset G) (n : ℕ)
    (blocked : ∀ item ∈ members, ∃ other ∈ members, ∃ exponent : ℕ, exponent < n ∧ item ^ n = other ^ exponent) :
    Nat.card (Subgroup.closure (members : Set G)) ≤ n ^ members.card := by
  classical
  let group := Subgroup.closure (members : Set G)
  let generator : members → G := fun index => index.1
  let evaluate : (members → Fin n) → group := fun digits =>
    ⟨∏ index, generator index ^ (digits index).val,
      group.prod_mem (fun index _ => group.pow_mem (Subgroup.subset_closure index.2) _)⟩
  have relation : ∀ index : members, ∃ other : members, ∃ exponent : ℕ,
      exponent < n ∧ generator index ^ n = generator other ^ exponent := by
    intro index
    obtain ⟨other, hother, exponent, lower, hrel⟩ := blocked index.1 index.2
    exact ⟨⟨other,hother⟩, exponent, lower, hrel⟩
  have onto : Function.Surjective evaluate := by
    intro element
    obtain ⟨word, hword⟩ := generated_words members element.2
    obtain ⟨digits, hdigits⟩ := bounded_normal_forms n generator relation word
    exact ⟨digits, Subtype.ext (hdigits.trans hword)⟩
  calc Nat.card group ≤ Nat.card (members → Fin n) := Nat.card_le_card_of_surjective evaluate onto
       _ = Nat.card (Fin n) ^ Nat.card members := Nat.card_fun
       _ = n ^ members.card := by rw [Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem table_pull {n : ℕ} {G K : Type} [Monoid G] [Monoid K] (embed : G →* K)
    (faithful : Function.Injective embed)
    (table : ∀ entries : Fin n → K, Function.Injective entries →
      (∀ index, ∃ other, other ≠ index ∧ ∃ exponent : ℕ, 1 ≤ exponent ∧ exponent < n ∧ entries index ^ n = entries other ^ exponent) →
      ∃ perm : Equiv.Perm (Fin n), Function.Injective (fun index => entries (perm index) ^ (index.val + 1))) :
    ∀ entries : Fin n → G, Function.Injective entries →
      (∀ index, ∃ other, other ≠ index ∧ ∃ exponent : ℕ, 1 ≤ exponent ∧ exponent < n ∧ entries index ^ n = entries other ^ exponent) →
      ∃ perm : Equiv.Perm (Fin n), Function.Injective (fun index => entries (perm index) ^ (index.val + 1)) := by
  intro entries distinct blocked
  obtain ⟨perm, hperm⟩ := table (fun index => embed (entries index)) (faithful.comp distinct) (by
    intro index
    obtain ⟨other, different, exponent, positive, lower, equal⟩ := blocked index
    exact ⟨other, different, exponent, positive, lower, by simpa only [map_pow] using congrArg embed equal⟩)
  refine ⟨perm, fun left right equal => hperm ?_⟩
  simpa only [map_pow] using congrArg embed equal

theorem main : H1 → H2 → OMA.R_arxiv_1811_10503_R2.H2 := by
  classical
  intro fieldCases compositeCases n lower G _ _ largeOrder members count blocked
  let group := Subgroup.closure (members : Set G)
  let size := Nat.card group
  let enum : Fin n ≃ members := (Fintype.equivFinOfCardEq (by simpa using count : Fintype.card members = n)).symm
  let entries : Fin n → group := fun index => ⟨(enum index).1, Subgroup.subset_closure (enum index).2⟩
  have distinct : Function.Injective entries := by
    intro left right equal
    exact enum.injective (Subtype.ext (congrArg (fun element : group => (element : G)) equal))
  have largePrime : ∀ prime : ℕ, prime.Prime → prime ∣ size → n+1 < prime := by
    intro prime primal divides
    letI : Fact prime.Prime := ⟨primal⟩
    obtain ⟨element, order⟩ := exists_prime_orderOf_dvd_card' (G := group) prime divides
    have same : orderOf (element : G) = orderOf element := orderOf_injective group.subtype Subtype.val_injective element
    by_contra! below
    exact largeOrder element.1 (Finset.mem_Icc.mpr ⟨by simpa only [same, order] using primal.two_le, by simpa only [same, order] using below⟩)
  have bound : size ≤ n^n := by
    have result := generated_card_bound members n (by
      intro item hitem
      obtain ⟨other, hother, _, exponent, _, low, equal⟩ := blocked item hitem
      exact ⟨other, hother, exponent, low, equal⟩)
    simpa only [count] using result
  have strict : size < n^n := by
    by_contra! opposite
    have equal := le_antisymm bound opposite
    have divisor : n.minFac ∣ size := equal ▸ (Nat.minFac_dvd n).trans (dvd_pow_self n (by omega : n ≠ 0))
    have big := largePrime _ (Nat.minFac_prime (by omega)) divisor
    have small := Nat.minFac_le (by omega : 0 < n)
    omega
  have table : ∀ data : Fin n → group, Function.Injective data →
      (∀ index, ∃ other, other ≠ index ∧ ∃ exponent : ℕ, 1 ≤ exponent ∧ exponent < n ∧ data index ^ n = data other ^ exponent) →
      ∃ perm : Equiv.Perm (Fin n), Function.Injective (fun index => data (perm index) ^ (index.val + 1)) := by
    by_cases prime : size.Prime
    · letI : Fact size.Prime := ⟨prime⟩
      have cyclic : IsCyclic group := isCyclic_of_prime_card (p := size) rfl
      let equiv := (zmodCyclicMulEquiv cyclic).symm
      exact table_pull equiv.toMonoidHom equiv.injective (fieldCases n size lower prime (largePrime _ prime (dvd_refl _)) strict)
    · obtain ⟨Index, fintype, factors, nontrivial, ⟨iso⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite group
      letI : Fintype Index := fintype
      let rank := Fintype.card Index
      let axis : Fin rank ≃ Index := (Fintype.equivFin Index).symm
      let modulus (slot : Fin rank) := factors (axis slot)
      have product : size = ∏ slot, modulus slot := by
        calc size = Nat.card ((idx : Index) → Multiplicative (ZMod (factors idx))) := Nat.card_congr iso.toEquiv
             _ = ∏ idx : Index, Nat.card (Multiplicative (ZMod (factors idx))) := Nat.card_pi
             _ = ∏ idx, factors idx := by
               apply Finset.prod_congr rfl
               intro idx _
               have positive := nontrivial idx
               letI : NeZero (factors idx) := ⟨by omega⟩
               change Nat.card (ZMod (factors idx)) = factors idx
               rw [Nat.card_eq_fintype_card, ZMod.card]
             _ = _ := (Fintype.prod_equiv axis modulus factors (fun _ => rfl)).symm
      have minBound : ∀ slot, n + 1 < modulus slot := by
        intro slot
        have positive : 1 < modulus slot := nontrivial (axis slot)
        have divides : modulus slot ∣ size := product ▸ Finset.dvd_prod_of_mem modulus (Finset.mem_univ slot)
        exact (largePrime _ (Nat.minFac_prime (by omega : modulus slot ≠ 1))
          ((Nat.minFac_dvd _).trans divides)).trans_le (Nat.minFac_le (by omega))
      have rankBound : rank < n := by
        have powerBound : n ^ rank ≤ size := by
          rw [product]
          calc n ^ rank = ∏ _ : Fin rank, n := by simp
               _ ≤ _ := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun slot _ => by have := minBound slot; omega)
        by_contra! large
        have impossible := Nat.pow_le_pow_right (by omega : 0 < n) large
        omega
      let reindex : ((idx : Index) → Multiplicative (ZMod (factors idx))) →*
          ((slot : Fin rank) → Multiplicative (ZMod (modulus slot))) := {
        toFun := fun data slot => data (axis slot)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
      have faithful : Function.Injective reindex := by
        intro left right equal
        funext idx
        obtain ⟨slot, rfl⟩ := axis.surjective idx
        exact congrFun equal slot
      exact table_pull (reindex.comp iso.toMonoidHom) (faithful.comp iso.injective)
        (compositeCases n rank lower rankBound modulus minBound (by simpa only [← product] using largePrime)
          (by simpa only [← product] using prime) (by simpa only [← product] using strict))
  obtain ⟨perm, rainbow⟩ := table entries distinct (by
    intro index
    obtain ⟨other, hother, different, exponent, positive, low, equal⟩ := blocked (enum index).1 (enum index).2
    let next := enum.symm ⟨other,hother⟩
    have identify : (entries next : G) = other := by simp [entries, next]
    refine ⟨next, ?_, exponent, positive, low, Subtype.ext ?_⟩
    · intro same
      exact different (identify.symm.trans (congrArg (fun slot => (entries slot : G)) same))
    · change (entries index : G)^n = (entries next : G)^exponent
      rw [identify]
      exact equal)
  refine ⟨fun index => (entries (perm index) : G), Subtype.val_injective.comp (distinct.comp perm.injective), ?_, ?_⟩
  · ext item
    constructor
    · rintro ⟨index, rfl⟩
      exact (enum (perm index)).2
    · intro hitem
      refine ⟨perm.symm (enum.symm ⟨item,hitem⟩), ?_⟩
      simp [entries]
  · intro left right equal
    exact rainbow (Subtype.ext equal)

end OMA.R_arxiv_1811_10503_R2_H2_R2
