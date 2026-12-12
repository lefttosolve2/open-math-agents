import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1

/-!
# The next prime in the 1471 branch at 3061
Credit: @Topgrace

Continue @astandrik's exact prefix argument with the imported checker
Profile267Arm1471.of_check. The frontier lists all successors not excluded
by the verified cuts. Each state records the new product numerator,
denominator, available primes, last prime, and power of three already used.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1

open Finset
open private SharpCheck.Inv FastSharp.runOf from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private Profile267Arm1471.Covers Profile267Arm1471.table from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1

/-- Exclude successor primes in {4463, 6143, 6277}. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([(207314102821127394134788669440,129502882416349240707669965765,[4463, 3061, 1471, 127, 73, 43],4463,6),
    (285335539366712972572612362240,178251446713787449174818866165,[6143, 3061, 1471, 127, 73, 43, 31],6143,5),
    (291558677757848965138486394880,182139725056559306278746218935,[6277, 3061, 1471, 127, 31],6277,4)] : List (Nat × Nat × List Nat × Nat × Nat)),
      SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

/-- Exclude successor primes in {4127}. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([(191709815512010278447223930880,119753169556861599014240185685,[4127, 3061, 1471, 127, 73, 31],4127,5)] : List (Nat × Nat × List Nat × Nat × Nat)),
      SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

/-- Exclude successor primes in {3967, 5503}. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([(184279202507668794786478817280,115110449147581769636416480885,[3967, 3061, 1471, 127, 73, 43],3967,4),
    (255613087349347037929631907840,159680565076668131663524046965,[5503, 3061, 1471, 127, 73, 31],5503,4)] : List (Nat × Nat × List Nat × Nat × Nat)),
      SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

/-- Exclude successor primes in {6121}. -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([(284313830078616018569259909120,177613072657511472635368106755,[6121, 1471, 127, 73, 43, 31],6121,4)] : List (Nat × Nat × List Nat × Nat × Nat)),
      SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

section
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1.H1 := by
  intro h₁ h₂ h₃ h₄ p hp high mod3 far T allowed balance st member inv
  obtain rfl := List.mem_singleton.mp member
  let nodes := ([(207314102821127394134788669440,129502882416349240707669965765,[4463, 3061, 1471, 127, 73, 43],4463,6),
    (285335539366712972572612362240,178251446713787449174818866165,[6143, 3061, 1471, 127, 73, 43, 31],6143,5),
    (291558677757848965138486394880,182139725056559306278746218935,[6277, 3061, 1471, 127, 31],6277,4),
    (191709815512010278447223930880,119753169556861599014240185685,[4127, 3061, 1471, 127, 73, 31],4127,5),
    (184279202507668794786478817280,115110449147581769636416480885,[3967, 3061, 1471, 127, 73, 43],3967,4),
    (255613087349347037929631907840,159680565076668131663524046965,[5503, 3061, 1471, 127, 73, 31],5503,4),
    (284313830078616018569259909120,177613072657511472635368106755,[6121, 1471, 127, 73, 43, 31],6121,4)] : List (Nat × Nat × List Nat × Nat × Nat))
  have closed : ∀ t ∈ nodes, Profile267Arm1471.Covers t := by
    intro t ht a ha hbig hmod hfar X valid bal seen
    simp only [nodes,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h₁ a ha hbig hmod hfar X valid bal (207314102821127394134788669440,129502882416349240707669965765,[4463, 3061, 1471, 127, 73, 43],4463,6) (by simp) seen
    · exact h₁ a ha hbig hmod hfar X valid bal (285335539366712972572612362240,178251446713787449174818866165,[6143, 3061, 1471, 127, 73, 43, 31],6143,5) (by simp) seen
    · exact h₁ a ha hbig hmod hfar X valid bal (291558677757848965138486394880,182139725056559306278746218935,[6277, 3061, 1471, 127, 31],6277,4) (by simp) seen
    · exact h₂ a ha hbig hmod hfar X valid bal (191709815512010278447223930880,119753169556861599014240185685,[4127, 3061, 1471, 127, 73, 31],4127,5) (by simp) seen
    · exact h₃ a ha hbig hmod hfar X valid bal (184279202507668794786478817280,115110449147581769636416480885,[3967, 3061, 1471, 127, 73, 43],3967,4) (by simp) seen
    · exact h₃ a ha hbig hmod hfar X valid bal (255613087349347037929631907840,159680565076668131663524046965,[5503, 3061, 1471, 127, 73, 31],5503,4) (by simp) seen
    · exact h₄ a ha hbig hmod hfar X valid bal (284313830078616018569259909120,177613072657511472635368106755,[6121, 1471, 127, 73, 43, 31],6121,4) (by simp) seen
  exact Profile267Arm1471.of_check (st := (46441331277134272879656960,29017002557998933611398155,[3061, 1471, 127, 73, 43, 31],3061,4)) (frontier := nodes)
    closed (by unfold nodes; decide +kernel) p hp high mod3 far T allowed balance inv

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1
