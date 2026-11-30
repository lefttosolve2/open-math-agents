import A24Dyadic
import A24LowPrimes
import A24WitnessTable

/-! One separately identifiable prime divisor for each of the five compulsory bases. -/
namespace Erdos1052.Fifth73
set_option maxRecDepth 8192

def lowWitness (i : Fin 5) (q : ℕ) : Prop :=
  ∃ j : Fin 5, j ≠ 4 ∧ q = lowWitnessValue i j
def highWitness (i : Fin 5) (q : ℕ) : Prop :=
  1000000 < q ∧ q ∉ labels ∧ q ∣ seed i^131072-1 ∧
    ∀ j : Fin 5, j ≠ i → ¬ q ∣ seed j^131072-1
def witnessFor (i : Fin 5) (q : ℕ) := lowWitness i q ∨ highWitness i q

private theorem lowFacts : ∀ i j : Fin 5, j ≠ 4 →
    lowWitnessValue i j ∈ row i j ∧ lowWitnessValue i j ∈ labels ∧
    witnessFloor i ≤ lowWitnessValue i j ∧ 2 < lowWitnessValue i j ∧
    lowWitnessValue i j ∣ seed i^(2^(j.val+1))+1 := by decide +kernel

private theorem distinctRows : ∀ i j k l : Fin 5, j ≠ 4 → l ≠ 4 →
    lowWitnessValue i j = lowWitnessValue k l → i=k := by decide +kernel

theorem witness_separates {i k : Fin 5} {q : ℕ}
    (a : witnessFor i q) (b : witnessFor k q) : i=k := by
  rcases a with ⟨j,hj,eq⟩ | ⟨_,out,own,others⟩
  · rcases b with ⟨l,hl,eq'⟩ | ⟨_,out,_,_⟩
    · exact distinctRows i j k l hj hl (eq.symm.trans eq')
    · exact (out (by rw [eq]; exact (lowFacts i j hj).2.1)).elim
  · rcases b with ⟨l,hl,eq⟩ | ⟨_,_,own',_⟩
    · exact (out (by rw [eq]; exact (lowFacts k l hl).2.1)).elim
    · by_contra ne
      exact others k (Ne.symm ne) own'

theorem witness_floor {i : Fin 5} {q : ℕ} (h : witnessFor i q) : witnessFloor i ≤ q := by
  rcases h with ⟨j,hj,rfl⟩ | ⟨big,_,_,_⟩
  · exact (lowFacts i j hj).2.2.1
  · exact ((by decide : ∀ j, witnessFloor j ≤ 1000000) i).trans big.le

theorem case_witness_for {n : ℕ} (c : Case n) (i : Fin 5) :
    ∃ q ∈ n.primeFactors, witnessFor i q := by
  let j := profileAt (actualProfile n) i
  have atI : j=exponentClass (n.factorization (seed i)) := by fin_cases i <;> rfl
  by_cases high : j=4
  · obtain ⟨q,mem,big,out,own,others⟩ := actual_high_witness c i (atI.symm.trans high)
    exact ⟨q,mem,Or.inr ⟨big,out,own,others⟩⟩
  · obtain ⟨m,odd,exp⟩ := actual_fits n i high
    obtain ⟨hm,_,_,gt,hd⟩ := lowFacts i j high
    let q := lowWitnessValue i j
    have prime : q.Prime := Cert.low_row_primes i j q hm
    have divides := prime.dvd_mul.mp (hd.trans (dyadic_successor_dvd c.perfect exp odd))
    have pn : q ∣ n := divides.resolve_left (fun h => (not_le_of_gt gt) (Nat.le_of_dvd (by decide) h))
    exact ⟨q,Nat.mem_primeFactors.mpr ⟨prime,pn,c.perfect.2.ne'⟩,Or.inl ⟨j,high,rfl⟩⟩

theorem five_separate_witnesses {n : ℕ} (c : Case n) :
    ∃ f : Fin 5 → ℕ, Function.Injective f ∧
      ∀ i, f i ∈ n.primeFactors ∧ witnessFor i (f i) ∧ witnessFloor i ≤ f i := by
  choose f mem spec using case_witness_for c
  refine ⟨f,?_,fun i => ⟨mem i,spec i,witness_floor (spec i)⟩⟩
  intro i k eq
  exact witness_separates (spec i) (show witnessFor k (f i) by rw [eq]; exact spec k)
end Erdos1052.Fifth73
