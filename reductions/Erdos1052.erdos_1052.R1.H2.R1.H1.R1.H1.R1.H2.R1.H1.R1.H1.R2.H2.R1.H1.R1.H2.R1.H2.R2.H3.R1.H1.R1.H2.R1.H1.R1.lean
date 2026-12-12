import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1

/-!
# The next prime in the 991 branch at 3061
Credit: @Topgrace

Continue @astandrik's exact prefix argument with the imported checker
Profile267Arm991.of_check. The frontier lists all successors not excluded
by the verified cuts. Each state records the new product numerator,
denominator, available primes, last prime, and power of three already used.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1

open Finset
open private SharpCheck.Inv FastSharp.runOf from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private Profile267Arm991.Covers Profile267Arm991.table from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1

/-- Exclude successor primes in {4127, 6277, 7927, 8191, 8831}. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([(129195745236354752866607431680,80676676431577052768940872885,[4127, 3061, 991, 127, 73, 23],4127,5),
    (196485195880289519984632135680,122705960252243557119128146135,[6277, 3061, 991, 127, 23],6277,4),
    (248125937072146434284511559680,154960992021592269759969541885,[7927, 3061, 127, 73, 43, 23],7927,4),
    (256388455662843540572492267520,160121797104688063782504165205,[8191, 3061, 991, 127, 73, 43, 23],8191,4),
    (276418803761503192179718225920,172632839730374837170466888405,[8831, 3061, 991, 127, 73, 43],8831,5)] : List (Nat × Nat × List Nat × Nat × Nat)),
      SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

/-- Exclude successor primes in {5503}. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([(172260993648473003822143242240,107575418076803615553060727765,[5503, 3061, 991, 127, 73, 23],5503,4)] : List (Nat × Nat × List Nat × Nat × Nat)),
      SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

/-- Exclude successor primes in {6121}. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([(191602798531241229905370808320,119656393612232406105812232355,[6121, 991, 127, 73, 43, 23],6121,4)] : List (Nat × Nat × List Nat × Nat × Nat)),
      SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

/-- Exclude successor primes in {6143}. -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([(192291341747132655429369200640,120086460702490388941023450965,[6143, 3061, 991, 127, 73, 43, 23],6143,5)] : List (Nat × Nat × List Nat × Nat × Nat)),
      SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

section
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ h₄ p hp high mod3 far T allowed balance st member inv
  obtain rfl := List.mem_singleton.mp member
  let nodes := ([(129195745236354752866607431680,80676676431577052768940872885,[4127, 3061, 991, 127, 73, 23],4127,5),
    (196485195880289519984632135680,122705960252243557119128146135,[6277, 3061, 991, 127, 23],6277,4),
    (248125937072146434284511559680,154960992021592269759969541885,[7927, 3061, 127, 73, 43, 23],7927,4),
    (256388455662843540572492267520,160121797104688063782504165205,[8191, 3061, 991, 127, 73, 43, 23],8191,4),
    (276418803761503192179718225920,172632839730374837170466888405,[8831, 3061, 991, 127, 73, 43],8831,5),
    (172260993648473003822143242240,107575418076803615553060727765,[5503, 3061, 991, 127, 73, 23],5503,4),
    (191602798531241229905370808320,119656393612232406105812232355,[6121, 991, 127, 73, 43, 23],6121,4),
    (192291341747132655429369200640,120086460702490388941023450965,[6143, 3061, 991, 127, 73, 43, 23],6143,5)] : List (Nat × Nat × List Nat × Nat × Nat))
  have closed : ∀ t ∈ nodes, Profile267Arm991.Covers t := by
    intro t ht a ha hbig hmod hfar X valid bal seen
    simp only [nodes,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h₁ a ha hbig hmod hfar X valid bal (129195745236354752866607431680,80676676431577052768940872885,[4127, 3061, 991, 127, 73, 23],4127,5) (by simp) seen
    · exact h₁ a ha hbig hmod hfar X valid bal (196485195880289519984632135680,122705960252243557119128146135,[6277, 3061, 991, 127, 23],6277,4) (by simp) seen
    · exact h₁ a ha hbig hmod hfar X valid bal (248125937072146434284511559680,154960992021592269759969541885,[7927, 3061, 127, 73, 43, 23],7927,4) (by simp) seen
    · exact h₁ a ha hbig hmod hfar X valid bal (256388455662843540572492267520,160121797104688063782504165205,[8191, 3061, 991, 127, 73, 43, 23],8191,4) (by simp) seen
    · exact h₁ a ha hbig hmod hfar X valid bal (276418803761503192179718225920,172632839730374837170466888405,[8831, 3061, 991, 127, 73, 43],8831,5) (by simp) seen
    · exact h₂ a ha hbig hmod hfar X valid bal (172260993648473003822143242240,107575418076803615553060727765,[5503, 3061, 991, 127, 73, 23],5503,4) (by simp) seen
    · exact h₃ a ha hbig hmod hfar X valid bal (191602798531241229905370808320,119656393612232406105812232355,[6121, 991, 127, 73, 43, 23],6121,4) (by simp) seen
    · exact h₄ a ha hbig hmod hfar X valid bal (192291341747132655429369200640,120086460702490388941023450965,[6143, 3061, 991, 127, 73, 43, 23],6143,5) (by simp) seen
  exact Profile267Arm991.of_check (st := (31297418904155705636290560,19548504102635583418691755,[3061, 991, 127, 73, 43, 23],3061,4)) (frontier := nodes)
    closed (by unfold nodes; decide +kernel) p hp high mod3 far T allowed balance inv

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1
