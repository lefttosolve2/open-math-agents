import A24Finite
import A24Shape

/-! Counting compulsory and large primes independently of the branch evaluation. -/
namespace Erdos1052.Fifth73.Search
open Finset

def largeBase (p : ℕ) : Bool := p > 1000000 && !labels.contains p

structure Inventory (n : ℕ) (d : Data) (s : State) (R : Finset ℕ) : Prop where
  mandatory : ∀ p ∈ d.mandatory, p ∈ n.primeFactors ∧ p ≠ 2
  supplied : ∀ p ∈ s.supplied.map Prod.fst, p ∈ n.primeFactors ∧ p ≠ 2
  coverage : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ R → p ∈ s.fixed.map Prod.fst ∧ get s.fixed p ≠ 0
  available : ∀ p ∈ R, get s.fixed p = 0
  fixed : ∀ v ∈ s.fixed, n.factorization v.1 = v.2
  fixedPrime : ∀ v ∈ s.fixed, v.1.Prime ∧ v.1 ≠ 2
  high : d.high ≤ (n.primeFactors.filter (fun p => largeBase p=true)).card

private theorem supply_keys (valid : ℕ → Prop) (fs : List ℕ) (old : Exponents)
    (known : ∀ q ∈ old.map Prod.fst, valid q) (news : ∀ q ∈ fs, valid q) :
    ∀ q ∈ (fs.foldl bump old).map Prod.fst, valid q := by
  induction fs generalizing old with
  | nil => exact known
  | cons p ps ih =>
    refine ih (bump old p) ?_ (fun q hq => news q (by simp [hq]))
    intro q hq
    simp only [bump,List.map_cons,List.mem_cons,List.mem_map] at hq
    rcases hq with rfl | ⟨v,hv,rfl⟩
    · exact news _ (by simp)
    · exact known _ (List.mem_map.mpr ⟨v,(List.mem_filter.mp hv).1,rfl⟩)

theorem Inventory.exact {n p e after : ℕ} {s d R} (c : Case n) (h : Inventory n d s R)
    (hp : p ∈ R) (rem : p ∈ remaining n) (he : n.factorization p=e) :
    Inventory n d (setExact s p e after) (R.erase p) := by
  have pos := factor_positive (Finset.mem_sdiff.mp rem).1
  refine ⟨h.mandatory,?_,?_,?_,?_,?_,h.high⟩
  · apply supply_keys _ _ _ h.supplied
    intro q hq
    obtain ⟨fac,n2⟩ := List.mem_filter.mp hq
    have pq := Nat.prime_of_mem_primeFactorsList fac
    have notTwo : q ≠ 2 := by simpa using n2
    have hd : q ∣ p^e+1 := Nat.dvd_of_mem_primeFactorsList fac
    have div := successor_dvd c.perfect (p:=p) (by omega : n.factorization p ≠ 0)
    rw [he,Nat.add_comm] at div
    have qn : q ∣ n := (pq.dvd_mul.mp (hd.trans div)).resolve_left
      (fun ht => notTwo ((Nat.prime_dvd_prime_iff_eq pq (by decide)).mp ht))
    exact ⟨Nat.mem_primeFactors.mpr ⟨pq,qn,c.perfect.2.ne'⟩,notTwo⟩
  · intro q hq q2 out
    by_cases eq : q=p
    · subst q
      exact ⟨by simp [setExact],by simp [setExact,get,he] at *; omega⟩
    · have old := h.coverage q hq q2 (fun here => out (Finset.mem_erase.mpr ⟨eq,here⟩))
      exact ⟨by simp [setExact,old.1],
        by simpa [setExact,get,List.lookup_cons,beq_eq_false_iff_ne.mpr eq] using old.2⟩
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    simpa [setExact,get,List.lookup_cons,beq_eq_false_iff_ne.mpr ne] using h.available q mem
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | old
    · exact he
    · exact h.fixed v old
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | old
    · have spec := remaining_spec c rem
      exact ⟨spec.1,by have := spec.2.2.2; omega⟩
    · exact h.fixedPrime v old

theorem owed_subset {n s d R} (h : Inventory n d s R) :
    (owed d s).toFinset ⊆ R := by
  intro p hp
  have mem := List.mem_filter.mp (List.mem_toFinset.mp hp)
  have key : p ∈ d.mandatory ++ s.supplied.map Prod.fst := by simpa using mem.1
  have info := (List.mem_append.mp key).elim (h.mandatory p) (h.supplied p)
  by_contra notIn
  exact (h.coverage p info.1 info.2 notIn).2 (by simpa using mem.2)

theorem owed_nodup (d : Data) (s : State) : (owed d s).Nodup :=
  List.Nodup.filter _ (distinctBases_nodup _)

def unseenLarge (R M : Finset ℕ) := (R \ M).filter (fun p => largeBase p=true)

theorem unseen_large_count {n s d R} (h : Inventory n d s R) :
    largeLeft d s (owed d s) ≤ (unseenLarge R (owed d s).toFinset).card := by
  let M := (owed d s).toFinset
  let seen := ((owed d s ++ s.fixed.map Prod.fst).filter largeBase)
  let P := n.primeFactors.filter (fun p => largeBase p=true)
  have sub : P ⊆ (unseenLarge R M) ∪ seen.toFinset := by
    intro p hp
    obtain ⟨fac,big⟩ := Finset.mem_filter.mp hp
    by_cases here : p ∈ R ∧ p ∉ M
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr here,big⟩)
    · apply Finset.mem_union_right
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      refine ⟨List.mem_append.mpr ?_,big⟩
      by_cases owedP : p ∈ M
      · exact Or.inl (List.mem_toFinset.mp owedP)
      · have p2 : p ≠ 2 := by rintro rfl; exact (by decide : largeBase 2 ≠ true) big
        exact Or.inr (h.coverage p fac p2 (fun hp => here ⟨hp,owedP⟩)).1
  have count := calc
    d.high ≤ P.card := h.high
    _ ≤ ((unseenLarge R M) ∪ seen.toFinset).card := Finset.card_le_card sub
    _ ≤ (unseenLarge R M).card + seen.toFinset.card := Finset.card_union_le _ _
    _ ≤ (unseenLarge R M).card + seen.length := Nat.add_le_add_left (List.toFinset_card_le seen) _
  change d.high-seen.length ≤ (unseenLarge R M).card
  omega

theorem inventory_bounds {n s d R} (h : Inventory n d s R) (card : R.card=s.slots) :
    (owed d s).length ≤ s.slots ∧
    largeLeft d s (owed d s) ≤ s.slots-(owed d s).length := by
  let M := (owed d s).toFinset
  have hm : M.card=(owed d s).length := List.toFinset_card_of_nodup (owed_nodup d s)
  have sub := owed_subset h
  have size := Finset.card_le_card sub
  have upper : (unseenLarge R M).card ≤ (R \ M).card := Finset.card_le_card (Finset.filter_subset _ _)
  have diff := Finset.card_sdiff_of_subset sub
  have high := unseen_large_count h
  change M.card ≤ R.card at size
  change (R \ M).card=R.card-M.card at diff
  change largeLeft d s (owed d s) ≤ (unseenLarge R M).card at high
  omega

theorem only_mandatory {n s d R p hi} (h : Inventory n d s R) (card : R.card=s.slots)
    (hp : p ∈ R) (smallPower : p^2 ≤ hi)
    (only : s.slots-(owed d s).length = 0 ∨
      (s.slots-(owed d s).length = largeLeft d s (owed d s) ∧ hi < 1000001^2)) :
    p ∈ owed d s := by
  let M := (owed d s).toFinset
  have hm : M.card=(owed d s).length := List.toFinset_card_of_nodup (owed_nodup d s)
  have sub : M ⊆ R := owed_subset h
  have diff := Finset.card_sdiff_of_subset sub
  rw [card,hm] at diff
  by_contra notOwed
  have inp : p ∈ R \ M := Finset.mem_sdiff.mpr ⟨hp,fun mem => notOwed (List.mem_toFinset.mp mem)⟩
  rcases only with zero | ⟨full,limit⟩
  · have pos := Finset.card_pos.mpr ⟨p,inp⟩
    omega
  · have high := unseen_large_count h
    have bound : (R \ M).card ≤ (unseenLarge R M).card := by rw [diff,full]; exact high
    have eq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _ : unseenLarge R M ⊆ R \ M) bound
    have same : unseenLarge R M=R \ M := eq
    have pin : p ∈ unseenLarge R M := by rw [same]; exact inp
    have big := (Finset.mem_filter.mp pin).2
    have info : 1000000<p ∧ p ∉ labels := by simpa [largeBase] using big
    have floor : 1000001 ≤ p := info.1
    exact (not_le_of_gt limit) ((Nat.pow_le_pow_left floor 2).trans smallPower)

end Erdos1052.Fifth73.Search
