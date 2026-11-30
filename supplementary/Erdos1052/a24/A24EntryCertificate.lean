import A24OrderedCertificate

namespace Erdos1052.Fifth73.Search

def earlyClose (s : State) : Bool :=
  if fastRejects s then true else
  if s.fixed.any (fun (p,e) => get s.supplied p > e) then true else
  let must := owed uniformData s
  if must.length > s.slots || must.any (fun p => p % 4 != 1) then true else
  let free := s.slots - must.length
  let large := largeLeft uniformData s must
  if free < large then true else
  if s.num ≤ s.den || s.slots == 0 then s.num != s.den || s.slots != 0 else
  rejectsProduct s must free large

theorem earlyClose_sound (s : State) (k : ℕ) (ps : List ℕ) (closed : earlyClose s=true) :
    runUniform (k+1) s ps=true := by
  change visitInteger _ _ _ (k+1) s ps=true
  rw [visitInteger]
  unfold earlyClose at closed
  dsimp only at *
  repeat' first | split <;> rename_i h <;> simp only [h,if_true,if_false] at closed | assumption | rfl
  all_goals simp_all

def coversChildren (s : State) (keys : List (ℕ×ℕ)) : Bool :=
  orderedStep s (fun p e => keys.contains (p,e) || earlyClose (takeOrdered s p e))

theorem combine_pruned (s : State) (k : ℕ) (keys : List (ℕ×ℕ))
    (live : s.den < s.num ∧ s.slots ≠ 0)
    (cover : coversChildren s keys=true)
    (children : ∀ z ∈ keys, runUniform (k+1) (takeOrdered s z.1 z.2) []=true) :
    runUniform (k+2) s []=true := by
  have allCases := ordered_mono s _ (fun p e => runUniform (k+1) (takeOrdered s p e) [])
    (fun p e hz => (either_true.mp hz).elim
      (fun hk => children (p,e) (List.contains_iff_mem.mp hk))
      (fun hc => earlyClose_sound _ _ _ hc)) cover
  change visitInteger _ _ _ ((k+1)+1) s []=true
  rw [visitInteger]
  dsimp only
  simp only [Nat.not_le_of_gt live.1,bne_iff_ne,beq_iff_eq,live.2,decide_false,
    Bool.false_or,Bool.false_eq_true,if_false]
  unfold orderedStep runUniform takeOrdered at allCases
  dsimp only at allCases
  rw [allCases]
  simp
end Erdos1052.Fifth73.Search
