import SquaredRectangleNetwork

namespace TriLower.SquareNetwork

private def Covers (v lo hi : ℕ) : Prop :=
  ∀ g, lo ≤ g → g < hi → admissible v g = true → g ∈ catalog v

private def checkRange (v lo count : ℕ) : Bool :=
  (List.range' lo count).all fun g => !admissible v g || (catalog v).contains g

private theorem fromCheck {v lo count : ℕ} (hc : checkRange v lo count = true) :
    Covers v lo (lo+count) := by
  intro g hlo hhi ok
  have mem : g ∈ List.range' lo count := List.mem_range'_1.mpr ⟨hlo,hhi⟩
  have t := List.all_eq_true.mp hc g mem
  simpa [ok] using t

private theorem join {v lo mid hi : ℕ} (a : Covers v lo mid) (b : Covers v mid hi) :
    Covers v lo hi := by
  intro g lo' hi' ok
  by_cases c : g < mid
  · exact a g lo' c ok
  · exact b g (by omega) hi' ok

set_option maxRecDepth 20000
set_option maxHeartbeats 0


/-- Enclose each block of at most 128 masks in a separate kernel-checked lemma.
Combine neighboring intervals to cover the entire code range. -/
local macro "certify_ranges " v:num count:num : command => do
  let n := count.getNat
  let block := min 128 n
  let mut cmds := #[]
  let name (lo hi : Nat) := Lean.mkIdent <| Lean.Name.mkSimple
    ("range_" ++ toString v.getNat ++ "_" ++ toString lo ++ "_" ++ toString hi)
  let num := Lean.Syntax.mkNumLit
  for i in [:n / block] do
    let l := i*block
    let h := l+block
    let id := name l h
    let lo := num (toString l)
    let hi := num (toString h)
    let step := num (toString block)
    let cmd ← `(private theorem $id : Covers $v $lo $hi :=
      fromCheck (by decide : checkRange $v $lo $step = true))
    cmds := cmds.push cmd.raw
  let mut width := block
  while width < n do
    for i in [:n / (2*width)] do
      let l := 2*i*width
      let mid := l+width
      let h := mid+width
      let id := name l h
      let a := name l mid
      let b := name mid h
      let lo := num (toString l)
      let hi := num (toString h)
      let cmd ← `(private theorem $id : Covers $v $lo $hi := join $a $b)
      cmds := cmds.push cmd.raw
    width := 2*width
  pure ⟨Lean.mkNullNode cmds⟩

certify_ranges 2 2
certify_ranges 3 8
certify_ranges 4 64
certify_ranges 5 1024
certify_ranges 6 32768

/-- At most eight edges, with distinct level pairs and Kirchhoff balance, force a
repeated drop in every admissible network on two to six occupied levels. -/
theorem small_network_repeats {v g : ℕ} (hv : 2 ≤ v ∧ v ≤ 6)
    (bound : g < 2 ^ (possible v).length) (ok : admissible v g = true)
    {h : ℕ → ℝ} (flow : harmonic v g h) : collision v g h := by
  apply catalog_collision hv _ flow
  rcases hv with ⟨lo,hi⟩
  have cases : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact range_2_0_2 g (Nat.zero_le _) bound ok
  · exact range_3_0_8 g (Nat.zero_le _) bound ok
  · exact range_4_0_64 g (Nat.zero_le _) bound ok
  · exact range_5_0_1024 g (Nat.zero_le _) bound ok
  · exact range_6_0_32768 g (Nat.zero_le _) bound ok
end TriLower.SquareNetwork
#print axioms TriLower.SquareNetwork.small_network_repeats
