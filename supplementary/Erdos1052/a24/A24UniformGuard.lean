import A24Guarded
import A24Private
import A24WitnessTable

/-! A slot is needed for each seed whose chosen divisor has not yet been accounted for. -/
namespace Erdos1052.Fifth73.Search
open Finset

def uniformData : Data := ⟨[],0⟩
def uniformStart : State := {initial (0,0,0,0,0) with minima:=[]}
def mayWitness (i : Fin 5) (q : ℕ) : Bool :=
  (witnessTags i).contains q || (decide (1000000 < q) && !labels.contains q &&
    PrivateFactor.squareIter q (seed i) 17 == 1)
def seenForWitness (s : State) := owed uniformData s ++ s.fixed.map Prod.fst
def missingWitness (s : State) := (List.finRange 5).filter (fun i =>
  !(seenForWitness s).any (mayWitness i))
def rejectsMissing (s : State) : Bool :=
  decide (s.slots-(owed uniformData s).length < (missingWitness s).length)
def checkUniform : Bool := visitGuarded rejectsMissing uniformData 26 uniformStart primes101

def HasRepresentatives (n : ℕ) : Prop :=
  ∃ f : Fin 5 → ℕ, Function.Injective f ∧
    ∀ i, f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ mayWitness i (f i)=true

theorem missing_permitted {n : ℕ} (represent : HasRepresentatives n) (s : State) (R : Finset ℕ)
    (h : Remainder n s R) (inv : Inventory n uniformData s R) : rejectsMissing s=false := by
  obtain ⟨f,inj,ok⟩ := represent
  let M := (owed uniformData s).toFinset
  let L := missingWitness s
  have unplaced (i : Fin 5) (hi : i ∈ L.toFinset) : f i ∈ R \ M := by
    obtain ⟨mem,odd,can⟩ := ok i
    have miss := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    have absent : f i ∉ seenForWitness s := by
      intro seen
      have yes : (seenForWitness s).any (mayWitness i)=true := List.any_eq_true.mpr ⟨f i,seen,can⟩
      change (!(seenForWitness s).any (mayWitness i))=true at miss
      simp [yes] at miss
    have inside : f i ∈ R := by
      by_contra outside
      exact absent (List.mem_append.mpr (Or.inr (inv.coverage _ mem odd outside).1))
    exact Finset.mem_sdiff.mpr ⟨inside,fun inM =>
      absent (List.mem_append.mpr (Or.inl (List.mem_toFinset.mp inM)))⟩
  have cnt : L.toFinset.card ≤ (R \ M).card :=
    Finset.card_le_card_of_injOn f unplaced (fun _ _ _ _ eq => inj eq)
  have unique : L.Nodup := List.Nodup.filter _ (List.nodup_finRange _)
  have mcard : M.card=(owed uniformData s).length := List.toFinset_card_of_nodup (owed_nodup _ _)
  rw [List.toFinset_card_of_nodup unique,Finset.card_sdiff_of_subset (owed_subset inv),
    h.residual.1,mcard] at cnt
  exact decide_eq_false (Nat.not_lt_of_ge cnt)
end Erdos1052.Fifth73.Search
