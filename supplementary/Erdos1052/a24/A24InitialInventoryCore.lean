import A24Inventory
import A24Start
import A24Dyadic


/-! The inventory used at the root of the search follows from the factorization of the witness. -/
namespace Erdos1052.Fifth73.Search
open Finset
set_option maxRecDepth 8192

private theorem initial_high {n : ℕ} (c : Case n) :
    (profileData (actualProfile n)).high ≤ (n.primeFactors.filter (fun p => largeBase p=true)).card := by
  classical
  let L := (List.finRange 5).filter (fun i => profileAt (actualProfile n) i == 4)
  let I := L.toFinset
  let primes := n.primeFactors.filter (fun p => largeBase p=true)
  have realize (i : Fin 5) (hi : i ∈ I) :
      ∃ q ∈ primes, q ∣ seed i^131072-1 ∧ ∀ j : Fin 5, j ≠ i → ¬q ∣ seed j^131072-1 := by
    have eq := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    have raw : exponentClass (n.factorization (seed i))=4 := by
      have matchAt : profileAt (actualProfile n) i=exponentClass (n.factorization (seed i)) := by
        fin_cases i <;> rfl
      rw [←matchAt]; exact beq_iff_eq.mp eq
    obtain ⟨q,mem,big,out,own,other⟩ := actual_high_witness c i raw
    exact ⟨q,Finset.mem_filter.mpr ⟨mem,by simp [largeBase,big,out]⟩,own,other⟩
  let f (i : Fin 5) := if h : i ∈ I then (realize i h).choose else 0
  have fs (i : Fin 5) (hi : i ∈ I) : f i ∈ primes ∧ f i ∣ seed i^131072-1 ∧
      ∀ j : Fin 5, j ≠ i → ¬f i ∣ seed j^131072-1 := by simpa [f,hi] using (realize i hi).choose_spec
  have count : I.card ≤ primes.card := by
    apply Finset.card_le_card_of_injOn f (fun i hi => (fs i hi).1)
    intro i hi j hj eq
    by_contra ne
    have own : f i ∣ seed j^131072-1 := by rw [eq]; exact (fs j hj).2.1
    exact (fs i hi).2.2 j (Ne.symm ne) own
  have nodup : L.Nodup := List.Nodup.filter _ (List.nodup_finRange _)
  change L.length ≤ primes.card
  rwa [← List.toFinset_card_of_nodup nodup]

private theorem initial_mandatory {n : ℕ} (c : Case n) (primeRows : ∀ i j : Fin 5, ∀ p ∈ row i j, p.Prime) (p : ℕ)
    (hp : p ∈ (profileData (actualProfile n)).mandatory) : p ∈ n.primeFactors ∧ p≠2 := by
  obtain ⟨i,_,rowMem⟩ := List.mem_flatMap.mp hp
  have table : ∀ i j : Fin 5, ∀ p ∈ row i j, j ≠ 4 ∧ p≠2 ∧ p ∣ seed i^(2^(j.val+1))+1 := by decide +kernel
  obtain ⟨low,odd,div⟩ := table i _ p rowMem
  obtain ⟨m,hm,exp⟩ := actual_fits n i low
  have prime := primeRows _ _ _ rowMem
  have pn := (prime.dvd_mul.mp (div.trans (dyadic_successor_dvd c.perfect exp hm))).resolve_left
    (fun h2 => odd ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp h2))
  exact ⟨Nat.mem_primeFactors.mpr ⟨prime,pn,c.perfect.2.ne'⟩,odd⟩

theorem first_inventory_of_rows {n : ℕ} (c : Case n) (primeRows : ∀ i j : Fin 5, ∀ p ∈ row i j, p.Prime) :
    Inventory n (profileData (actualProfile n)) (initial (actualProfile n)) (firstRemaining n) := by
  obtain ⟨e29,choice⟩ := compulsory_squares c
  obtain ⟨d37,d97,d257,d673,d421⟩ := compulsory_bases c.perfect c.binary c.fifth e29
  have one := (forced_core c.perfect c.binary c.fifth c.oddCount).2
  let t := actualProfile n
  have core (p) (hp : p ∈ corePrimes) : p ∈ n.primeFactors := anchors_subset c (Finset.mem_insert_of_mem hp)
  refine ⟨initial_mandatory c primeRows,?_,?_,?_,?_,?_,initial_high c⟩
  · intro p hp
    change p ∈ [3,7,37,421,97,257,673] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨core _ (by decide),by decide⟩
    · exact ⟨core _ (by decide),by decide⟩
    all_goals exact ⟨Nat.mem_primeFactors.mpr ⟨by decide,by assumption,c.perfect.2.ne'⟩,by decide⟩
  · intro p factor odd out
    have cover : p ∈ corePrimes ∨ p=29 := by
      by_contra! missing
      exact out (Finset.mem_erase.mpr ⟨missing.2,Finset.mem_sdiff.mpr
        ⟨factor,fun inside => missing.1 ((Finset.mem_insert.mp inside).resolve_left odd)⟩⟩)
    simp only [corePrimes,Finset.mem_insert,Finset.mem_singleton] at cover
    rcases cover with (rfl|rfl|rfl|rfl|rfl)|rfl <;> change _ ∈ [3,5,7,13,73,29] ∧ get [(3,1),(5,1),(7,1),(13,1),(73,1),(29,2)] _ ≠ 0 <;> decide
  · intro p hp
    obtain ⟨n29,r⟩ := Finset.mem_erase.mp hp
    have notCore : p ∉ corePrimes := fun hm => (Finset.mem_sdiff.mp r).2 (Finset.mem_insert_of_mem hm)
    simp only [corePrimes,Finset.mem_insert,Finset.mem_singleton,not_or] at notCore
    obtain ⟨a,b,d,e,f⟩ := notCore
    simp [initial,get,List.lookup_cons,beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b,
      beq_eq_false_iff_ne.mpr d,beq_eq_false_iff_ne.mpr e,beq_eq_false_iff_ne.mpr f,
      beq_eq_false_iff_ne.mpr n29]
  · intro v hv
    change v ∈ [(3,1),(5,1),(7,1),(13,1),(73,1),(29,2)] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact e29 | exact one _ (by decide)
  · change ∀ v ∈ ([(3,1),(5,1),(7,1),(13,1),(73,1),(29,2)] : Exponents), v.1.Prime ∧ v.1≠2
    decide

end Erdos1052.Fifth73.Search
