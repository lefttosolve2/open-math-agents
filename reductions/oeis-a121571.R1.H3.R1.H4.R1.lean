import OMAReductions.R_oeis_a121571_R1_H3_R1

/-! For residues 145 through 152, only three cardinalities of large
primes can occur. The bit table records their quotient sums. Its truncated
complement counts each missing integer exactly once. Credit: @Oceanswave. -/

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R1
open Finset
open scoped Classical

/-- Exactness of the three fixed-cardinality rows. -/
def H1 : Prop :=
  let primes : List ℕ := ((Icc 7 763).filter Nat.Prime).sort (·≤·)
  let table : List ℕ := primes.foldr (fun p old => List.ofFn (n:=76) fun k =>
    old[k.val]?.getD 0 ||| (if k.val=0 then 0 else
      ((old[k.val-1]?.getD 0) <<< (p^4/240)) &&& (2^(340250525752/240+1)-1)))
    (List.ofFn (n:=76) fun i => if i.val=0 then 1 else 0)
  let represented : ℕ → ℕ := fun r =>
    table[r-97]?.getD 0 ||| table[r-81]?.getD 0 ||| ((table[r-145]?.getD 0) <<< 2)
  ∀ r q : ℕ, 145≤r ∧ r≤152 → 240*q+r≤340250525752 →
    (OMA.S_oeis_a121571.Rep (240*q+r) ↔ (represented r).testBit q=true)

/-- The aggregate population count of the eight masked complements. -/
def H2 : Prop :=
  let primes : List ℕ := ((Icc 7 763).filter Nat.Prime).sort (·≤·)
  let table : List ℕ := primes.foldr (fun p old => List.ofFn (n:=76) fun k =>
    old[k.val]?.getD 0 ||| (if k.val=0 then 0 else
      ((old[k.val-1]?.getD 0) <<< (p^4/240)) &&& (2^(340250525752/240+1)-1)))
    (List.ofFn (n:=76) fun i => if i.val=0 then 1 else 0)
  let represented : ℕ → ℕ := fun r =>
    table[r-97]?.getD 0 ||| table[r-81]?.getD 0 ||| ((table[r-145]?.getD 0) <<< 2)
  (∑ r ∈ range 240, (if 145≤r ∧ r≤152 then
    (let mask := 2^((340250525752-r)/240+1)-1
     (mask ^^^ ((represented r) &&& mask)).bitIndices.length) else 0)) = 1379519046

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1.H4 := by
  intro correct count
  let primes : List ℕ := ((Icc 7 763).filter Nat.Prime).sort (·≤·)
  let table : List ℕ := primes.foldr (fun p old => List.ofFn (n:=76) fun k =>
    old[k.val]?.getD 0 ||| (if k.val=0 then 0 else
      ((old[k.val-1]?.getD 0) <<< (p^4/240)) &&& (2^(340250525752/240+1)-1)))
    (List.ofFn (n:=76) fun i => if i.val=0 then 1 else 0)
  let represented : ℕ → ℕ := fun r =>
    table[r-97]?.getD 0 ||| table[r-81]?.getD 0 ||| ((table[r-145]?.getD 0) <<< 2)
  change ∀ r q : ℕ, 145≤r ∧ r≤152 → 240*q+r≤340250525752 →
    (OMA.S_oeis_a121571.Rep (240*q+r) ↔ (represented r).testBit q=true) at correct
  change (∑ r ∈ range 240, (if 145≤r ∧ r≤152 then
    (let mask := 2^((340250525752-r)/240+1)-1
     (mask ^^^ ((represented r) &&& mask)).bitIndices.length) else 0))=1379519046 at count
  unfold OMA.R_oeis_a121571_R1_H3_R1.H4
  rw [← count]
  apply sum_congr rfl
  intro r hr
  by_cases selected : 145≤r ∧ r≤152
  · simp only [if_pos selected]
    let width := (340250525752-r)/240+1
    let mask := 2^width-1
    let holes := mask ^^^ (represented r &&& mask)
    have bit (q : ℕ) : holes.testBit q=true ↔ q<width ∧ (represented r).testBit q=false := by
      dsimp only [holes,mask]
      rw [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
      by_cases take : q<width <;> cases hv : (represented r).testBit q <;> simp [take]
    change _=holes.bitIndices.length
    rw [← List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n:=holes))]
    apply congrArg Finset.card
    ext q
    rw [mem_filter,mem_range,List.mem_toFinset,Nat.mem_bitIndices,bit]
    have below : q<width ↔ 240*q+r≤340250525752 := by dsimp [width];omega
    by_cases inRange : 240*q+r≤340250525752
    · have eq := correct r q selected inRange
      simp only [below,inRange,true_and]
      have hi : q<340250525752/240+1 := by omega
      have pos : 0<240*q+r := by omega
      simp [hi,pos,eq]
    · simp [below,inRange]
  · simp only [if_neg selected]

end OMA.R_oeis_a121571_R1_H3_R1_H4_R1
