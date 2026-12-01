import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2
import Mathlib

/-! # Four-step probabilistic reduction for the Molloy–Reed bounded reject-graph theorem

Following Molloy and Reed, *Graph Colouring and the Probabilistic Method*, Chapters 17–18,
we decompose the bounded-reject `(d + 1)`-vertex-coloring theorem on `d`-regular graphs
(`d ≥ 10^600`) into four self-contained stages:

1. `H1`: Dense/sparse structural decomposition (`C`, cores, clusters, size-`≤ 2` non-edge
   classes `K`, singleton core pool `P`, disjoint reserve palettes `s, T`, balanced cross-cluster
   orientation `I`, and the 4-branch class-aware sparse dichotomy outside `D`).
2. `H2`: Round-1A local concentration bounds (`≤ 4 / d^35` per cluster/neighborhood ball of
   radius `11`) for internal class collisions `Qi`, blocked reserve colors `Bk`, and high-reject
   classes `BR`.
3. `H3`: Round-1A local concentration bounds (`≤ 4 / d^35` per ball of radius `11`) for sparse
   witnesses across Branches 1, 2, and 3.
4. `H4`: Post-Round-1A simultaneous threshold Glauber resampling on `D` together with the
   sparse-stage list-coloring completion on `V \ D`, yielding a global proper `(d + 1)`-coloring
   with reject degree `≤ 10^110 + 10000`.

The reduction `main` proves the symmetric Lovász Local Lemma on product spaces, combines the
`O(d^24)` local events from `H2` and `H3` to select a globally good Round-1A assignment `ω`,
constructs the two-regime cluster reserve injection `τ` on `W = Qi ∪ BR 8000`, cleans the
sparse witnesses against `Wv`, and invokes `H4`. -/

open Finset SimpleGraph Equiv
open scoped BigOperators Classical

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R2

def H1 : Prop :=
∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](d:ℕ),G.IsRegularOfDegree d→10^600≤d→
∃(C:Finset V)(b:V→ℕ)(K P:V→Finset (Finset V))(s:V→Finset V→Fin (d+1))(T:V→Finset (Fin (d+1)))(I:V→Finset V→Finset V),
let N(v:V):=G.neighborFinset v;let co(v:V):=(insert v (N v)).filter fun x=>#(N x\insert v (N v))*10^7≤d
let cl(v:V):=univ.filter fun z=>d*99999≤#(N z∩co v)*10^5;let D:=C.biUnion cl
Set.PairwiseDisjoint (C:Set V) cl∧
(∀v∈C,co v⊆cl v∧#(cl v\co v)*10^7≤3*d∧b v*10^4≤d∧#(K v)+b v=d+1∧(K v).biUnion id=cl v∧
Set.PairwiseDisjoint (K v:Set (Finset V)) id∧(∀Y∈K v,1≤#Y∧#Y≤2∧∀x∈Y,∀y∈Y,¬G.Adj x y)∧
(∀z∈cl v,#(N z\cl v)*10^5≤d)∧(∑z∈cl v,#(N z\cl v))≤b v*d∧
P v⊆(K v).filter (fun Y=>#Y=1∧Y⊆co v)∧#(P v)=95*d/100∧Set.InjOn (s v) (K v)∧#(T v)=b v-b v/6∧
(∀Y∈K v,s v Y∉T v)∧(∀Y∈K v,I v Y⊆(Y.biUnion N\cl v)∩D)∧2*(∑Y∈K v,#(I v Y))≤b v*d+1)∧
(∀v₁∈C,∀Y₁∈K v₁,∀z₁∈Y₁,∀v₂∈C,∀Y₂∈K v₂,∀z₂∈Y₂,v₁≠v₂→G.Adj z₁ z₂→z₁∈I v₂ Y₂∨z₂∈I v₁ Y₁)∧
(∀u,u∉D→let A:=N u∩D;let B:=N u\D
d^2≤#((B.offDiag.filter fun p=>¬G.Adj p.1 p.2).filter fun p=>∀v∈C,999999*d≤#((K v).filter fun Y=>¬Disjoint Y (({p.1,p.2}:Finset V).biUnion N))*10^6→d<b v*10^27)*(2*10^15)∨
d≤#(B.filter fun y=>d≤#((C.biUnion K).filter fun Y=>¬Disjoint Y A∧Disjoint Y (N y))*(8*10^16))*(4*10^16)∨
(∃v₀∈C,d≤25*#((A∩co v₀).filter fun x=>{x}∈K v₀)∧3*d≤#(A\cl v₀)*10^6)∨
(7*d≤10*#A∧∀v₀∈C,20*#(A∩cl v₀)<d))

def H2 : Prop :=
∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](d:ℕ),G.IsRegularOfDegree d→10^600≤d→
let F:=Fin (d+1);let N(v:V):=G.neighborFinset v
let gB(r:ℕ)(u:V):=(fun S:Finset V=>S∪S.biUnion N)^[r] {u}
let co(v:V):=(gB 1 v).filter fun x=>#(N x\gB 1 v)*10^7≤d
let cl(v:V):=univ.filter fun z=>d*99999≤#(N z∩co v)*10^5
∀(C:Finset V)(b:V→ℕ)(K P:V→Finset (Finset V))(s:V→Finset V→F)(T:V→Finset F)(I:V→Finset V→Finset V)(e:G.edgeSet→F),
let D:=C.biUnion cl;let X:={v:V//v∈C};let Ω:=X→Perm F
let Ev(u:V)(Q:Ω→Prop):=∃E:Finset Ω,(∀ω₁∈E,∀ω₂,(∀v:X,v.1∈gB 11 u→ω₁ v=ω₂ v)→ω₂∈E)∧#E*d^35≤4*Nat.card Ω∧∀ω,ω∉E→Q ω
let cv(ω:Ω)(z:V):F:=if h:∃p:X×Finset V,p.2∈K p.1.1∧z∈p.2 then ω h.choose.1 (s h.choose.1.1 h.choose.2) else 0
let Qi(ω:Ω)(v:X):=(K v.1).filter fun Y=>∃z∈I v.1 Y,ω v (s v.1 Y)=cv ω z
let Bk(ω:Ω)(v:X):=univ.filter fun γ=>d≤20*#((P v.1).filter fun Y=>∃y∈Y,∃z∈(N y\cl v.1)∩D,cv ω z=γ)
let Rj(ω:Ω)(u:V):=(N u∩D).filter fun z=>∃h,cv ω z=e ⟨s(u,z),h⟩
let BR(k:ℕ)(ω:Ω)(v:X):=(K v.1).filter fun Y=>∃z∈Y,∃u:V,k≤#(Rj ω u)∧z∈Rj ω u
Set.PairwiseDisjoint (C:Set V) cl→
(∀v∈C,b v*10^4≤d∧#(K v)+b v=d+1∧(K v).biUnion id=cl v∧Set.PairwiseDisjoint (K v:Set (Finset V)) id∧(∀Y∈K v,1≤#Y∧#Y≤2)∧
(∀z∈cl v,#(N z\cl v)*10^5≤d)∧(∑z∈cl v,#(N z\cl v))≤b v*d∧P v⊆(K v).filter (fun Y=>#Y=1∧Y⊆co v)∧
Set.InjOn (s v) (K v)∧#(T v)=b v-b v/6∧(∀Y∈K v,I v Y⊆(Y.biUnion N\cl v)∩D)∧2*(∑Y∈K v,#(I v Y))≤b v*d+1)→
(∀v,Set.InjOn e {a|v∈a.1})→
(∀v:X,Ev v.1 fun ω=>#(Qi ω v)*1000≤(if d^3≤(b v.1)^4*10^8 then 550*b v.1 else d)∧
(b v.1*10^93≤d→#(Qi ω v)*10^90≤2*d)∧
(d^3≤(b v.1)^4*10^8→80*b v.1/100≤#((T v.1).image (ω v)\Bk ω v)∧#((BR 2400 ω v).filter fun Y=>ω v (s v.1 Y)∈Bk ω v)≤b v.1/100)∧
((b v.1)^4*10^8<d^3→Bk ω v=∅))∧
(∀u₀ R,R⊆D→(R⊆gB 2 u₀→#R≤3*d→Ev u₀ fun ω=>#(R∩univ.biUnion fun w:X=>(BR 8000 ω w).biUnion id)*10^95≤d)∧
(R⊆gB 3 u₀→d≤#R*10^25→Ev u₀ fun ω=>500*#(R∩univ.biUnion fun w:X=>(Qi ω w).biUnion id)≤#R))

def H3 : Prop :=
∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](d:ℕ),G.IsRegularOfDegree d→10^600≤d→
let F:=Fin (d+1);let N(v:V):=G.neighborFinset v
let gB(r:ℕ)(u:V):=(fun S:Finset V=>S∪S.biUnion N)^[r] {u}
let co(v:V):=(gB 1 v).filter fun x=>#(N x\gB 1 v)*10^7≤d
let cl(v:V):=univ.filter fun z=>d*99999≤#(N z∩co v)*10^5
∀(C:Finset V)(b:V→ℕ)(K:V→Finset (Finset V))(s:V→Finset V→F)(T:V→Finset F)(I:V→Finset V→Finset V),
let D:=C.biUnion cl;let X:={v:V//v∈C};let Ω:=X→Perm F
let cB(u:V):=univ.filter fun v:X=>v.1∈gB 4 u;let A(u:V):=N u∩D
let Ev(u:V)(Q:Ω→Prop):=∃E:Finset Ω,(∀ω₁∈E,∀ω₂,(∀v:X,v.1∈gB 11 u→ω₁ v=ω₂ v)→ω₂∈E)∧#E*d^35≤4*Nat.card Ω∧∀ω,ω∉E→Q ω
let cv(ω:Ω)(z:V):F:=if h:∃p:X×Finset V,p.2∈K p.1.1∧z∈p.2 then ω h.choose.1 (s h.choose.1.1 h.choose.2) else 0
let Qi(ω:Ω):=univ.biUnion fun w:X=>((K w.1).filter fun Y=>∃z∈I w.1 Y,ω w (s w.1 Y)=cv ω z).biUnion id
let uC(v:V)(Y:Finset V):=(K v).filter fun Z=>¬Disjoint Z (Y.biUnion N)
let GC(ω:Ω)(u:V)(Y:Finset V)(γ:F):=let H:=(cB u).filter fun v=>d≤16*#(uC v.1 Y)
(∀v:X,∀Z∈uC v.1 Y,ω v (s v.1 Z)≠γ)∧(∀v∈H,(ω v)⁻¹ γ∉T v.1)∧
(∑v∈cB u\H,if (ω v)⁻¹ γ∈T v.1 then #(uC v.1 Y) else 0)*50≤d/2+1
Set.PairwiseDisjoint (C:Set V) cl→
(∀v∈C,co v⊆cl v∧#(cl v\co v)*10^7≤3*d∧b v*10^4≤d∧#(K v)+b v=d+1∧(K v).biUnion id=cl v∧
Set.PairwiseDisjoint (K v:Set (Finset V)) id∧(∀Y∈K v,1≤#Y∧#Y≤2)∧(∀z∈cl v,#(N z\cl v)*10^5≤d)∧(∑z∈cl v,#(N z\cl v))≤b v*d∧
Set.InjOn (s v) (K v)∧#(T v)=b v-b v/6∧(∀Y∈K v,s v Y∉T v)∧(∀Y∈K v,I v Y⊆(Y.biUnion N\cl v)∩D))→
(∀u x y,x∈N u→y∈N u→(∀v∈C,999999*d≤#(uC v {x,y})*10^6→d<b v*10^27)→Ev u fun ω=>∃Γ:Finset F,d<#Γ*(2*10^65)∧∀γ∈Γ,GC ω u {x,y} γ)∧
(∀u y,y∈N u\D→d≤#((C.biUnion K).filter fun Y=>¬Disjoint Y (A u)∧Disjoint Y (N y))*(8*10^16)→Ev u fun ω=>∃Γ:Finset F,d<#Γ*(6*10^42)∧∀γ∈Γ,(∃x∈A u\Qi ω,cv ω x=γ)∧GC ω u {y} γ)∧
(∀u,((∃v₀∈C,d≤25*#((A u∩co v₀).filter fun x=>{x}∈K v₀)∧3*d≤#(A u\cl v₀)*10^6)∨(7*d≤10*#(A u)∧∀v₀∈C,20*#(A u∩cl v₀)<d))→
Ev u fun ω=>∃S₁ T₁,S₁∪T₁⊆A u\Qi ω∧Disjoint S₁ T₁∧d≤#S₁*10^9∧∀x∈S₁,∃z∈T₁,cv ω x=cv ω z)

def H4 : Prop :=
∀{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](d:ℕ),G.IsRegularOfDegree d→10^600≤d→
let F:=Fin (d+1);let N(v:V):=G.neighborFinset v
let gB(r:ℕ)(u:V):=(fun S:Finset V=>S∪S.biUnion N)^[r] {u}
∀(C:Finset V)(b:V→ℕ)(K P W:V→Finset (Finset V))(s τ:V→Finset V→F)(T:V→Finset F)(e:G.edgeSet→F)(ω:V→Perm F),
let cl(v:V):=(K v).biUnion id;let D:=C.biUnion cl;let Wv:=(C.biUnion W).biUnion id
let cB(u:V):=C.filter fun v=>v∈gB 4 u;let A(u:V):=N u∩D
let uC(v:V)(Y:Finset V):=(K v).filter fun Z=>¬Disjoint Z (Y.biUnion N)
let cv(z:V):F:=if h:∃v∈C,∃Y∈K v,z∈Y then ω h.choose (s h.choose h.choose_spec.2.choose) else 0
let GC(u:V)(Y:Finset V)(γ:F):=let H:=(cB u).filter fun v=>d≤16*#(uC v Y)
(∀v∈C,∀Z∈uC v Y,ω v (s v Z)≠γ)∧(∀v∈H,(ω v)⁻¹ γ∉T v)∧
(∑v∈cB u\H,if (ω v)⁻¹ γ∈T v then #(uC v Y) else 0)*50≤d/2+1
let GW(u:V)(Y:Finset V)(m:ℕ)(Q:F→Prop):=(∃Γ:Finset F,d<#Γ*m∧∀γ∈Γ,Q γ∧GC u Y γ)∧(∑v∈cB u,#(uC v Y∩W v))*200≤d
Set.PairwiseDisjoint (C:Set V) cl→
(∀v∈C,cl v⊆gB 2 v∧b v*10^4≤d∧#(K v)+b v=d+1∧Set.PairwiseDisjoint (K v:Set (Finset V)) id∧
(∀Y∈K v,1≤#Y∧#Y≤2∧∀x∈Y,∀y∈Y,¬G.Adj x y)∧(∀z∈cl v,#(N z\cl v)*10^5≤d)∧(∑z∈cl v,#(N z\cl v))≤b v*d∧
P v⊆(K v).filter (fun Y=>#Y=1)∧#(P v)=95*d/100∧Set.InjOn (s v) (K v)∧
W v⊆K v∧#(W v)*1000≤d∧(b v*10^93≤d→#(W v)*10^90≤3*d)∧
(∀Y∈W v,20*#((P v).filter fun Z=>∃y∈Z,∃z∈(N y\cl v)∩D,cv z=τ v Y)<d)∧Set.InjOn (τ v) (W v)∧
(∀Y∈W v,∀Z∈K v\W v,τ v Y≠ω v (s v Z))∧(d<b v*10^93→∀Y∈W v,(ω v)⁻¹ (τ v Y)∈T v))→
(∀v,Set.InjOn e {a|v∈a.1})→
(∀z₁∈D\Wv,∀z₂∈D\Wv,G.Adj z₁ z₂→cv z₁≠cv z₂)→
(∀u,#((A u\Wv).filter fun z=>∃h,cv z=e ⟨s(u,z),h⟩)<8000)→
(∀u,u∉D→let P1:=(N u\D).offDiag.filter fun p:V×V=>¬G.Adj p.1 p.2∧GW u {p.1,p.2} (2*10^65) fun _=>True
let P2:=(N u\D).filter fun y:V=>GW u {y} (7*10^42) fun γ=>∃x∈A u\Wv,cv x=γ
d^2≤#P1*(2*10^15)∨d≤#P2*(4*10^16)∨∃S₁ T₁,S₁∪T₁⊆A u\Wv∧Disjoint S₁ T₁∧d≤#S₁*(2*10^9)∧∀x∈S₁,∃z∈T₁,cv x=cv z)→
∃c:V→F,(∀u v,G.Adj u v→c u≠c v)∧∀u,{a|u∈a∧∃h,∃v∈a,c v=e ⟨a,h⟩}.ncard≤10^110+10000

lemma bernoulli_pow_aux (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * a ≤ (1 - a) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bernoulli_pow_aux a ha0 ha1 n
    have hmul : (1 - (n : ℝ) * a) * (1 - a) ≤ (1 - a) ^ n * (1 - a) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (n : ℝ) * a ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg a)
    rw [pow_succ]; push_cast; nlinarith

lemma lll_step_chain {Ω I : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq I]
    (goodP : Finset I → Finset Ω) (α : ℝ) (hα1 : α ≤ 1) (n : ℕ)
    (ih : ∀ U : Finset I, U.card < n → ∀ j ∉ U,
      ((goodP U).card : ℝ) * (1 - α) ≤ ((goodP (insert j U)).card : ℝ)) :
    ∀ S T₂ : Finset I, Disjoint S T₂ → (S ∪ T₂).card ≤ n →
      ((goodP T₂).card : ℝ) * (1 - α) ^ S.card ≤ ((goodP (S ∪ T₂)).card : ℝ) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro T₂ _ _; simp
  | @insert x S₀ hx ihS =>
    intro T₂ hdisj hcard
    have hdisj₀ : Disjoint S₀ T₂ := hdisj.mono_left (Finset.subset_insert x S₀)
    have hxT₂ : x ∉ T₂ := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x S₀)
    have hxU : x ∉ S₀ ∪ T₂ := by simp [hx, hxT₂]
    have hsub : S₀ ∪ T₂ ⊂ insert x S₀ ∪ T₂ := by
      rw [Finset.insert_union]; exact Finset.ssubset_insert hxU
    have hcard₀_lt : (S₀ ∪ T₂).card < n := lt_of_lt_of_le (Finset.card_lt_card hsub) hcard
    have h1 := ihS T₂ hdisj₀ hcard₀_lt.le
    have h2 := ih (S₀ ∪ T₂) hcard₀_lt x hxU
    rw [Finset.insert_union, Finset.card_insert_of_notMem hx, pow_succ]
    calc ((goodP T₂).card : ℝ) * ((1 - α) ^ S₀.card * (1 - α))
        = ((goodP T₂).card : ℝ) * (1 - α) ^ S₀.card * (1 - α) := by ring
      _ ≤ ((goodP (S₀ ∪ T₂)).card : ℝ) * (1 - α) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ ((goodP (insert x (S₀ ∪ T₂))).card : ℝ) := h2

lemma lll_symmetric {Ω I : Type} [Fintype Ω] [DecidableEq Ω] [Fintype I] [DecidableEq I]
    [Nonempty Ω]
    (A : I → Finset Ω) (Γ : I → Finset I) (p : ℝ) (d : ℕ)
    (hp : 0 ≤ p) (hpd : 4 * p * ((d : ℝ) + 1) ≤ 1)
    (hΓ : ∀ i, (Γ i).card ≤ d)
    (goodP : Finset I → Finset Ω)
    (hgoodP : ∀ T : Finset I, goodP T = univ.filter fun ω => ∀ j ∈ T, ω ∉ A j)
    (hlop : ∀ i : I, ∀ T : Finset I, i ∉ T → (∀ j ∈ T, j ∉ Γ i) →
      ((A i ∩ goodP T).card : ℝ) ≤ p * ((goodP T).card : ℝ)) :
    ∃ ω : Ω, ∀ i : I, ω ∉ A i := by
  have hp4 : 4 * p ≤ 1 := by
    have hd0 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    nlinarith
  have h2p0 : 0 ≤ 2 * p := by linarith
  have h2p1 : 2 * p ≤ 1 := by linarith
  have hsplit_card : ∀ (i : I) (T : Finset I),
      (goodP T).card = (goodP (insert i T)).card + (A i ∩ goodP T).card := by
    intro i T
    have hins : goodP (insert i T) = (goodP T).filter (fun ω => ω ∉ A i) := by
      ext ω; simp only [hgoodP, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        forall_eq_or_imp]; exact and_comm
    have hint : A i ∩ goodP T = (goodP T).filter (fun ω => ω ∈ A i) := by ext ω; simp [and_comm]
    rw [hins, hint]
    have h := Finset.card_filter_add_card_filter_not (s := goodP T) (p := fun ω => ω ∈ A i)
    omega
  have hmain : ∀ n : ℕ, ∀ T : Finset I, T.card ≤ n → ∀ i ∉ T,
      ((goodP T).card : ℝ) * (1 - 2 * p) ≤ ((goodP (insert i T)).card : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hTn i hiT
      let S₁ : Finset I := T ∩ Γ i
      let S₂ : Finset I := T \ Γ i
      have hT_eq : S₁ ∪ S₂ = T := by
        ext x; simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hdisj : Disjoint S₁ S₂ := disjoint_sdiff_self_right.mono_left Finset.inter_subset_right
      have hS₁_le : S₁.card ≤ d := (Finset.card_le_card Finset.inter_subset_right).trans (hΓ i)
      have hiS₂ : i ∉ S₂ := fun h => hiT (Finset.sdiff_subset h)
      have hS₂_Γ : ∀ j ∈ S₂, j ∉ Γ i := fun j hj => (Finset.mem_sdiff.mp hj).2
      have hbad_le : ((A i ∩ goodP T).card : ℝ) ≤ p * ((goodP S₂).card : ℝ) := by
        have hsub : A i ∩ goodP T ⊆ A i ∩ goodP S₂ :=
          Finset.inter_subset_inter_left fun ω hω => by
            rw [hgoodP] at hω ⊢
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω,
              fun j hj => (Finset.mem_filter.mp hω).2 j (Finset.sdiff_subset hj)⟩
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hlop i S₂ hiS₂ hS₂_Γ)
      have hgood_ge : (1 / 2 : ℝ) * ((goodP S₂).card : ℝ) ≤ ((goodP T).card : ℝ) := by
        have hih : ∀ U : Finset I, U.card < n → ∀ j ∉ U,
            ((goodP U).card : ℝ) * (1 - 2 * p) ≤ ((goodP (insert j U)).card : ℝ) :=
          fun U hU => ih U.card hU U le_rfl
        have hchain := lll_step_chain goodP (2 * p) h2p1 n hih S₁ S₂ hdisj (by rw [hT_eq]; exact hTn)
        rw [hT_eq] at hchain
        have hpow_ge : (1 / 2 : ℝ) ≤ (1 - 2 * p) ^ S₁.card := by
          rcases Nat.eq_zero_or_pos S₁.card with h0 | _
          · rw [h0, pow_zero]; norm_num
          · have hpow_mono : (1 - 2 * p) ^ d ≤ (1 - 2 * p) ^ S₁.card :=
              pow_le_pow_of_le_one (by linarith) (by linarith) hS₁_le
            have hbern := bernoulli_pow_aux (2 * p) h2p0 h2p1 d
            have h4pd : 4 * p * (d : ℝ) ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
            linarith
        calc (1 / 2 : ℝ) * ((goodP S₂).card : ℝ)
            ≤ (1 - 2 * p) ^ S₁.card * ((goodP S₂).card : ℝ) :=
              mul_le_mul_of_nonneg_right hpow_ge (Nat.cast_nonneg _)
          _ = ((goodP S₂).card : ℝ) * (1 - 2 * p) ^ S₁.card := mul_comm _ _
          _ ≤ ((goodP T).card : ℝ) := hchain
      have hbad_T : ((A i ∩ goodP T).card : ℝ) ≤ 2 * p * ((goodP T).card : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hgood_ge (by linarith : 0 ≤ 2 * p)]
      have hsplit : ((goodP T).card : ℝ) =
          ((goodP (insert i T)).card : ℝ) + ((A i ∩ goodP T).card : ℝ) := by
        exact_mod_cast hsplit_card i T
      linarith
  have hpos_all : ∀ S : Finset I, 0 < (goodP S).card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have hemp : goodP ∅ = univ := by ext ω; simp [hgoodP]
      rw [hemp, Finset.card_univ]; exact Fintype.card_pos
    | @insert i S hi ih =>
      have hstep := hmain S.card S le_rfl i hi
      have hS_pos : (0 : ℝ) < (goodP S).card := Nat.cast_pos.mpr ih
      have h12p : (0 : ℝ) < 1 - 2 * p := by linarith
      exact Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hS_pos h12p) hstep)
  obtain ⟨ω, hω⟩ := Finset.card_pos.mp (hpos_all univ)
  rw [hgoodP] at hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
  exact ⟨ω, fun i => hω i trivial⟩

lemma card_inter_of_dependsOnPi_disjoint {X : Type} {α : X → Type}
    [Fintype X] [DecidableEq X] [∀ x, Fintype (α x)] [∀ x, DecidableEq (α x)]
    [∀ x, Nonempty (α x)]
    {S T : Finset X} (hdisj : Disjoint S T) {E F : Finset (∀ x, α x)}
    (hE : ∀ f g : ∀ x, α x, (∀ x ∈ S, f x = g x) → (f ∈ E ↔ g ∈ E))
    (hF : ∀ f g : ∀ x, α x, (∀ x ∈ T, f x = g x) → (f ∈ F ↔ g ∈ F)) :
    (E ∩ F).card * Fintype.card (∀ x, α x) = E.card * F.card := by
  let a₀ : ∀ x, α x := fun x => Classical.arbitrary (α x)
  let eqv : (∀ x, α x) ≃ ((∀ x : {x : X // x ∈ S}, α x.1) × (∀ x : {x : X // x ∉ S}, α x.1)) :=
    { toFun := fun f => (fun x => f x.1, fun y => f y.1)
      invFun := fun p x => if hx : x ∈ S then p.1 ⟨x, hx⟩ else p.2 ⟨x, hx⟩
      left_inv := fun f => funext fun x => by by_cases hx : x ∈ S <;> simp [hx]
      right_inv := fun p => by ext x <;> simp [x.2] }
  let E₁ : Finset (∀ x : {x : X // x ∈ S}, α x.1) :=
    univ.filter (fun g => eqv.symm (g, fun y => a₀ y.1) ∈ E)
  let F₂ : Finset (∀ x : {x : X // x ∉ S}, α x.1) :=
    univ.filter (fun h => eqv.symm (fun x => a₀ x.1, h) ∈ F)
  have hEiff : ∀ f : ∀ x, α x, f ∈ E ↔ (eqv f).1 ∈ E₁ := fun f => by
    simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hE f (eqv.symm ((eqv f).1, fun y => a₀ y.1)) fun x hx => by simp [eqv, hx]
  have hFiff : ∀ f : ∀ x, α x, f ∈ F ↔ (eqv f).2 ∈ F₂ := fun f => by
    simp only [F₂, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hF f (eqv.symm (fun x => a₀ x.1, (eqv f).2)) fun x hx => by
      have hxS : x ∉ S := Finset.disjoint_right.mp hdisj hx
      simp [eqv, hxS]
  have himE : E.image eqv = E₁ ×ˢ univ := by
    ext p; simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨fun ⟨f, hf, hfp⟩ => hfp ▸ (hEiff f).mp hf,
      fun hp => ⟨eqv.symm p, (hEiff (eqv.symm p)).mpr (by simpa using hp), eqv.apply_symm_apply p⟩⟩
  have himF : F.image eqv = univ ×ˢ F₂ := by
    ext p; simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨fun ⟨f, hf, hfp⟩ => hfp ▸ (hFiff f).mp hf,
      fun hp => ⟨eqv.symm p, (hFiff (eqv.symm p)).mpr (by simpa using hp), eqv.apply_symm_apply p⟩⟩
  have himEF : (E ∩ F).image eqv = E₁ ×ˢ F₂ := by
    ext p; simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_product]
    exact ⟨fun ⟨f, ⟨hfE, hfF⟩, hfp⟩ => hfp ▸ ⟨(hEiff f).mp hfE, (hFiff f).mp hfF⟩,
      fun ⟨hp1, hp2⟩ => ⟨eqv.symm p, ⟨(hEiff (eqv.symm p)).mpr (by simpa using hp1),
        (hFiff (eqv.symm p)).mpr (by simpa using hp2)⟩, eqv.apply_symm_apply p⟩⟩
  have hcE : E.card = E₁.card * Fintype.card (∀ x : {x : X // x ∉ S}, α x.1) := by
    rw [← Finset.card_image_of_injective E eqv.injective, himE, Finset.card_product, Finset.card_univ]
  have hcF : F.card = Fintype.card (∀ x : {x : X // x ∈ S}, α x.1) * F₂.card := by
    rw [← Finset.card_image_of_injective F eqv.injective, himF, Finset.card_product, Finset.card_univ]
  have hcEF : (E ∩ F).card = E₁.card * F₂.card := by
    rw [← Finset.card_image_of_injective (E ∩ F) eqv.injective, himEF, Finset.card_product]
  have hcTot : Fintype.card (∀ x, α x) =
      Fintype.card (∀ x : {x : X // x ∈ S}, α x.1) *
        Fintype.card (∀ x : {x : X // x ∉ S}, α x.1) := by
    rw [Fintype.card_congr eqv, Fintype.card_prod]
  rw [hcEF, hcTot, hcE, hcF]; ring

lemma lll_of_dependsOnPi {X I : Type} {α : X → Type}
    [Fintype X] [DecidableEq X] [∀ x, Fintype (α x)] [∀ x, DecidableEq (α x)]
    [∀ x, Nonempty (α x)] [Fintype I] [DecidableEq I]
    (A : I → Finset (∀ x, α x)) (S : I → Finset X) (p : ℝ) (d : ℕ)
    (hp : 0 ≤ p) (hpd : 4 * p * ((d : ℝ) + 1) ≤ 1)
    (hdep : ∀ i, ∀ f g : ∀ x, α x, (∀ x ∈ S i, f x = g x) → (f ∈ A i ↔ g ∈ A i))
    (hprob : ∀ i, ((A i).card : ℝ) ≤ p * (Fintype.card (∀ x, α x) : ℝ))
    (hdeg : ∀ i, (univ.filter (fun j : I => j ≠ i ∧ ¬ Disjoint (S i) (S j))).card ≤ d) :
    ∃ ω : ∀ x, α x, ∀ i : I, ω ∉ A i := by
  let Γ : I → Finset I := fun i => univ.filter (fun j : I => j ≠ i ∧ ¬ Disjoint (S i) (S j))
  obtain ⟨goodP, hgoodP⟩ : ∃ g : Finset I → Finset (∀ x, α x),
      ∀ T, g T = univ.filter fun ω => ∀ j ∈ T, ω ∉ A j := ⟨_, fun _ => rfl⟩
  refine lll_symmetric A Γ p d hp hpd hdeg goodP hgoodP fun i T hiT hTΓ => ?_
  rw [hgoodP]
  have hdisj : Disjoint (S i) (T.biUnion S) := by
    rw [Finset.disjoint_biUnion_right]; intro j hj; by_contra hnd
    exact hTΓ j hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hiT (h ▸ hj), hnd⟩)
  have hdepT : ∀ f g : ∀ x, α x, (∀ x ∈ T.biUnion S, f x = g x) →
      (f ∈ univ.filter (fun ω => ∀ t ∈ T, ω ∉ A t) ↔ g ∈ univ.filter (fun ω => ∀ t ∈ T, ω ∉ A t)) := by
    intro f g hfg; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hf j hj hm => hf j hj ((hdep j f g fun x hx => hfg x (Finset.mem_biUnion.mpr ⟨j, hj, hx⟩)).mpr hm),
      fun hg j hj hm => hg j hj ((hdep j f g fun x hx => hfg x (Finset.mem_biUnion.mpr ⟨j, hj, hx⟩)).mp hm)⟩
  have hmul : ((A i ∩ univ.filter fun ω => ∀ t ∈ T, ω ∉ A t).card : ℝ) * (Fintype.card (∀ x, α x) : ℝ) =
      ((A i).card : ℝ) * ((univ.filter fun ω => ∀ t ∈ T, ω ∉ A t).card : ℝ) := by
    exact_mod_cast card_inter_of_dependsOnPi_disjoint hdisj (hdep i) hdepT
  have hpos : (0 : ℝ) < (Fintype.card (∀ x, α x) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hle : ((A i ∩ univ.filter fun ω => ∀ t ∈ T, ω ∉ A t).card : ℝ) * (Fintype.card (∀ x, α x) : ℝ) ≤
      (p * ((univ.filter fun ω => ∀ t ∈ T, ω ∉ A t).card : ℝ)) * (Fintype.card (∀ x, α x) : ℝ) := by
    rw [hmul]
    calc ((A i).card : ℝ) * ((univ.filter fun ω => ∀ t ∈ T, ω ∉ A t).card : ℝ)
        ≤ (p * (Fintype.card (∀ x, α x) : ℝ)) * ((univ.filter fun ω => ∀ t ∈ T, ω ∉ A t).card : ℝ) :=
          mul_le_mul_of_nonneg_right (hprob i) (Nat.cast_nonneg _)
      _ = (p * ((univ.filter fun ω => ∀ t ∈ T, ω ∉ A t).card : ℝ)) * (Fintype.card (∀ x, α x) : ℝ) := by ring
  exact le_of_mul_le_mul_right hle hpos

lemma gB_succ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (u : V) :
    (fun S : Finset V => S ∪ S.biUnion (fun v => G.neighborFinset v))^[r + 1] {u} =
      (fun S : Finset V => S ∪ S.biUnion (fun v => G.neighborFinset v))^[r] {u} ∪
        ((fun S : Finset V => S ∪ S.biUnion (fun v => G.neighborFinset v))^[r] {u}).biUnion
          (fun v => G.neighborFinset v) :=
  Function.iterate_succ_apply' _ r {u}

lemma gB_mono {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (u : V) :
    (fun S : Finset V => S ∪ S.biUnion (fun v => G.neighborFinset v))^[r₁] {u} ⊆
      (fun S : Finset V => S ∪ S.biUnion (fun v => G.neighborFinset v))^[r₂] {u} := by
  induction hr with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih => rw [gB_succ]; exact ih.trans Finset.subset_union_left

lemma adj_mem_gB_succ {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} {u x y : V}
    (hx : x ∈ (fun S : Finset V => S ∪ S.biUnion (fun v => G.neighborFinset v))^[r] {u})
    (hadj : G.Adj x y) :
    y ∈ (fun S : Finset V => S ∪ S.biUnion (fun v => G.neighborFinset v))^[r + 1] {u} := by
  rw [gB_succ]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, (G.mem_neighborFinset x y).mpr hadj⟩)

lemma gB_trans {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ {r₁ r₂ : ℕ} {x y z : V},
      y ∈ (fun S : Finset V => S ∪ S.biUnion (fun v => G.neighborFinset v))^[r₁] {x} →
      z ∈ (fun S : Finset V => S ∪ S.biUnion (fun v => G.neighborFinset v))^[r₂] {y} →
      z ∈ (fun S : Finset V => S ∪ S.biUnion (fun v => G.neighborFinset v))^[r₁ + r₂] {x}
  | _, 0, _, y, z, hy, hz => by rw [Finset.mem_singleton.mp hz, Nat.add_zero]; exact hy
  | _, _ + 1, x, y, z, hy, hz => by
    rw [gB_succ] at hz
    rcases Finset.mem_union.mp hz with hz0 | hz1
    · exact gB_mono G (Nat.le_succ _) x (gB_trans hy hz0)
    · obtain ⟨w, hw, hwz⟩ := Finset.mem_biUnion.mp hz1
      exact adj_mem_gB_succ (gB_trans hy hw) ((G.mem_neighborFinset w z).mp hwz)

lemma gB_symm {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ {r : ℕ} {x y : V},
      y ∈ (fun S : Finset V => S ∪ S.biUnion (fun v => G.neighborFinset v))^[r] {x} →
      x ∈ (fun S : Finset V => S ∪ S.biUnion (fun v => G.neighborFinset v))^[r] {y}
  | 0, x, y, h => by rw [Finset.mem_singleton.mp h]; exact Finset.mem_singleton_self x
  | r + 1, x, y, h => by
    rw [gB_succ] at h
    rcases Finset.mem_union.mp h with h0 | h1
    · exact gB_mono G (Nat.le_succ r) y (gB_symm h0)
    · obtain ⟨w, hw, hwy⟩ := Finset.mem_biUnion.mp h1
      have h1' : w ∈ (fun S : Finset V => S ∪ S.biUnion (fun v => G.neighborFinset v))^[1] {y} :=
        adj_mem_gB_succ (r := 0) (Finset.mem_singleton_self y) ((G.mem_neighborFinset w y).mp hwy).symm
      simpa [Nat.add_comm] using gB_trans h1' (gB_symm hw)

lemma card_gB_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    ∀ (r : ℕ) (u : V),
      ((fun S : Finset V => S ∪ S.biUnion (fun v => G.neighborFinset v))^[r] {u}).card ≤ (d + 1) ^ r
  | 0, u => by simp
  | r + 1, u => by
    rw [gB_succ]
    let B := (fun S : Finset V => S ∪ S.biUnion (fun v => G.neighborFinset v))^[r] {u}
    have hbi : (B.biUnion (fun x => G.neighborFinset x)).card ≤ B.card * d := by
      calc (B.biUnion (fun x => G.neighborFinset x)).card
          ≤ ∑ x ∈ B, (G.neighborFinset x).card := Finset.card_biUnion_le
        _ = ∑ _x ∈ B, d := Finset.sum_congr rfl fun x _ => by
              rw [G.card_neighborFinset_eq_degree, hreg.degree_eq]
        _ = B.card * d := by rw [Finset.sum_const, smul_eq_mul]
    calc (B ∪ B.biUnion (fun x => G.neighborFinset x)).card
        ≤ B.card + (B.biUnion (fun x => G.neighborFinset x)).card := Finset.card_union_le _ _
      _ ≤ B.card + B.card * d := Nat.add_le_add_left hbi _
      _ = B.card * (d + 1) := by ring
      _ ≤ (d + 1) ^ r * (d + 1) := Nat.mul_le_mul_right _ (card_gB_le G hreg r u)
      _ = (d + 1) ^ (r + 1) := (pow_succ (d + 1) r).symm

lemma pow10_le_of_d200 {d : ℕ} (hd : (10 ^ 200) ^ 3 ≤ d) (k : ℕ) (hk : k ≤ 200) : 10 ^ k ≤ d :=
  le_trans (Nat.pow_le_pow_right (by decide : 0 < 10) hk)
    (le_trans (Nat.le_self_pow (by decide : 3 ≠ 0) _) hd)

set_option maxHeartbeats 800000 in
theorem main :
    H1 → H2 → H3 → H4 →
      OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2.H2 := by
  intro hH1 hH2 hH3 hH4
  refine ⟨10 ^ 600, 10 ^ 110 + 10000, ?_⟩
  intro V _ _ G _ d hd600 hreg e he
  have hd200_3 : (10 ^ 200) ^ 3 ≤ d :=
    le_of_eq_of_le (by rw [← pow_mul] : (10 ^ 200) ^ 3 = 10 ^ 600) hd600
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 10 ^ 1) (pow10_le_of_d200 hd200_3 1 (by decide))
  have hd10 : 10 ≤ d := pow10_le_of_d200 hd200_3 1 (by decide)
  have hd20 : 10 ^ 20 ≤ d := pow10_le_of_d200 hd200_3 20 (by decide)
  have hd95 : 10 ^ 95 ≤ d := pow10_le_of_d200 hd200_3 95 (by decide)
  have hd364 : 10 ^ 364 ≤ d := by
    have h1 : 10 ^ 364 = 10 ^ 200 * 10 ^ 164 := by rw [← pow_add]
    have h2 : 10 ^ 200 * 10 ^ 164 ≤ (10 ^ 200) ^ 3 := by
      rw [pow_succ (10 ^ 200) 2, sq]
      exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 164 ≤ 200)))
        (Nat.le_mul_of_pos_right _ (by positivity : 0 < 10 ^ 200))
    exact le_of_eq_of_le h1 (le_trans h2 hd200_3)
  have h1_d := hH1 G d hreg hd600
  have h2_d := hH2 G d hreg hd600
  have h3_d := hH3 G d hreg hd600
  have h4_d := hH4 G d hreg hd600
  clear hH1 hH2 hH3 hH4 hd600
  obtain ⟨C, b, K, P, s, T, I, hC_disj1, hC_props1, hIn_cov, hsp_dich⟩ := h1_d
  let F := Fin (d + 1)
  let N (v : V) : Finset V := G.neighborFinset v
  let gB (r : ℕ) (u : V) : Finset V := (fun S : Finset V => S ∪ S.biUnion N)^[r] {u}
  have hgB1 : ∀ v : V, gB 1 v = insert v (N v) := fun v => by
    ext x; simp [gB, N, Finset.mem_insert]
  let co (v : V) : Finset V := (gB 1 v).filter fun x => #(N x \ gB 1 v) * 10 ^ 7 ≤ d
  let cl (v : V) : Finset V := univ.filter fun z => d * 99999 ≤ #(N z ∩ co v) * 10 ^ 5
  have hco_eq : (fun v : V => (insert v (G.neighborFinset v)).filter fun x =>
      #(G.neighborFinset x \ insert v (G.neighborFinset v)) * 10 ^ 7 ≤ d) = co :=
    funext fun v => by dsimp only [co, N]; rw [hgB1]
  have hcl_eq1 : (fun v : V => univ.filter fun z =>
      d * 99999 ≤ #(G.neighborFinset z ∩ ((insert v (G.neighborFinset v)).filter fun x =>
        #(G.neighborFinset x \ insert v (G.neighborFinset v)) * 10 ^ 7 ≤ d)) * 10 ^ 5) = cl :=
    funext fun v => by dsimp only [cl, N]; rw [congrFun hco_eq v]
  have hcl_disj : Set.PairwiseDisjoint (C : Set V) cl := hcl_eq1 ▸ hC_disj1
  have hC_props : ∀ v ∈ C,
      co v ⊆ cl v ∧ #(cl v \ co v) * 10 ^ 7 ≤ 3 * d ∧ b v * 10 ^ 4 ≤ d ∧ #(K v) + b v = d + 1 ∧
      (K v).biUnion id = cl v ∧ Set.PairwiseDisjoint (K v : Set (Finset V)) id ∧
      (∀ Y ∈ K v, 1 ≤ #Y ∧ #Y ≤ 2 ∧ ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y) ∧
      (∀ z ∈ cl v, #(N z \ cl v) * 10 ^ 5 ≤ d) ∧ (∑ z ∈ cl v, #(N z \ cl v)) ≤ b v * d ∧
      P v ⊆ (K v).filter (fun Y => #Y = 1 ∧ Y ⊆ co v) ∧ #(P v) = 95 * d / 100 ∧
      Set.InjOn (s v) (K v) ∧ #(T v) = b v - b v / 6 ∧ (∀ Y ∈ K v, s v Y ∉ T v) ∧
      (∀ Y ∈ K v, I v Y ⊆ (Y.biUnion N \ cl v) ∩ C.biUnion cl) ∧
      2 * (∑ Y ∈ K v, #(I v Y)) ≤ b v * d + 1 := by
    intro v hv
    rcases hC_props1 v hv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
    refine ⟨by exact Eq.mp (congrArg₂ (fun A B : Finset V => A ⊆ B) (congrFun hco_eq v) (congrFun hcl_eq1 v)) h1,
      by exact Eq.mp (congrArg (fun S : Finset V => #S * 10 ^ 7 ≤ 3 * d)
        (congrArg₂ SDiff.sdiff (congrFun hcl_eq1 v) (congrFun hco_eq v))) h2,
      h3, h4, by dsimp only at h5; rwa [congrFun hcl_eq1 v] at h5, h6, h7,
      fun z hz => by
        have h := h8 z (by dsimp only; rwa [congrFun hcl_eq1 v])
        dsimp only [N] at h ⊢; rwa [congrFun hcl_eq1 v] at h,
      by dsimp only [N] at h9 ⊢; simp_rw [congrFun hcl_eq1 v] at h9; exact h9,
      fun Y hY => by
        rcases Finset.mem_filter.mp (h10 hY) with ⟨hYK, hc1, hYco⟩
        exact Finset.mem_filter.mpr ⟨hYK, hc1, by dsimp only at hYco; rwa [congrFun hco_eq v] at hYco⟩,
      h11, h12, h13, h14,
      fun Y hY => by
        have h := h15 Y hY; dsimp only [N] at h ⊢; rwa [congrFun hcl_eq1 v, hcl_eq1] at h,
      h16⟩
  let D : Finset V := C.biUnion cl
  have hD1 : (C.biUnion fun v => univ.filter fun z =>
      d * 99999 ≤ #(G.neighborFinset z ∩ ((insert v (G.neighborFinset v)).filter fun x =>
        #(G.neighborFinset x \ insert v (G.neighborFinset v)) * 10 ^ 7 ≤ d)) * 10 ^ 5) = D := by
    dsimp only [D]; rw [hcl_eq1]
  have hsp_dich' : ∀ u : V, u ∉ D →
      d ^ 2 ≤ #((((N u \ D).offDiag.filter fun p => ¬ G.Adj p.1 p.2).filter fun p =>
        ∀ v ∈ C, 999999 * d ≤ #((K v).filter fun Y => ¬ Disjoint Y (({p.1, p.2} : Finset V).biUnion N)) * 10 ^ 6 →
          d < b v * 10 ^ 27)) * (2 * 10 ^ 15) ∨
      d ≤ #((N u \ D).filter fun y =>
        d ≤ #((C.biUnion K).filter fun Y => ¬ Disjoint Y (N u ∩ D) ∧ Disjoint Y (N y)) * (8 * 10 ^ 16)) * (4 * 10 ^ 16) ∨
      (∃ v₀ ∈ C, d ≤ 25 * #((N u ∩ D ∩ co v₀).filter fun x => {x} ∈ K v₀) ∧ 3 * d ≤ #((N u ∩ D) \ cl v₀) * 10 ^ 6) ∨
      (7 * d ≤ 10 * #(N u ∩ D) ∧ ∀ v₀ ∈ C, 20 * #(N u ∩ D ∩ cl v₀) < d) := by
    intro u hu
    have hu1 : u ∉ C.biUnion fun v => univ.filter fun z =>
        d * 99999 ≤ #(G.neighborFinset z ∩ ((insert v (G.neighborFinset v)).filter fun x =>
          #(G.neighborFinset x \ insert v (G.neighborFinset v)) * 10 ^ 7 ≤ d)) * 10 ^ 5 := by
      rwa [hD1]
    rcases hsp_dich u hu1 with h1 | h2 | ⟨v₀, hv₀, hc1, hc2⟩ | ⟨ha1, ha2⟩
    · refine Or.inl (h1.trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun p hp => ?_)))
      rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_filter.mp hp1 with ⟨hpo, hna⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by dsimp only [N] at hpo ⊢; rwa [← hD1], hna⟩, hp2⟩
    · refine Or.inr (Or.inl (h2.trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun y hy => ?_))))
      rcases Finset.mem_filter.mp hy with ⟨hyB, hyc⟩
      refine Finset.mem_filter.mpr ⟨by dsimp only [N] at hyB ⊢; rwa [← hD1],
        hyc.trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun Y hY => ?_))⟩
      rcases Finset.mem_filter.mp hY with ⟨hYK, hYA, hYN⟩
      exact Finset.mem_filter.mpr ⟨hYK, by dsimp only [N] at hYA ⊢; rwa [← hD1], hYN⟩
    · refine Or.inr (Or.inr (Or.inl ⟨v₀, hv₀,
        hc1.trans (Nat.mul_le_mul_left 25 (Finset.card_le_card fun x hx => ?_)), ?_⟩))
      · rcases Finset.mem_filter.mp hx with ⟨hxA, hxK⟩
        exact Finset.mem_filter.mpr ⟨by dsimp only [N] at hxA ⊢; rwa [← hD1, ← congrFun hco_eq v₀], hxK⟩
      · dsimp only [N] at hc2 ⊢; rwa [hD1, congrFun hcl_eq1 v₀] at hc2
    · refine Or.inr (Or.inr (Or.inr ⟨by dsimp only [N] at ha1 ⊢; rwa [← hD1], fun v₀ hv₀ => ?_⟩))
      have h := ha2 v₀ hv₀
      dsimp only [N] at h ⊢; rwa [hD1, congrFun hcl_eq1 v₀] at h
  have hcl_gB2 : ∀ v : V, cl v ⊆ gB 2 v := fun v z hz => by
    have hpos : 0 < #(N z ∩ co v) := by
      have hm := (Finset.mem_filter.mp hz).2
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hm; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact adj_mem_gB_succ (r := 1) (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).1
      ((G.mem_neighborFinset z x).mp (Finset.mem_inter.mp hx).1).symm
  have hcl_3d : ∀ v ∈ C, #(cl v) ≤ 3 * d := fun v hv => by
    have h1 := (hC_props v hv).2.2.2.1
    have h2 := (hC_props v hv).2.2.2.2.1
    have h3 := (hC_props v hv).2.2.2.2.2.2.1
    calc #(cl v) = #((K v).biUnion id) := h2.symm ▸ rfl
      _ ≤ ∑ Y ∈ K v, #Y := Finset.card_biUnion_le
      _ ≤ ∑ _Y ∈ K v, 2 := Finset.sum_le_sum fun Y hY => (h3 Y hY).2.1
      _ = #(K v) * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (d + 1) * 2 := Nat.mul_le_mul_right 2 ((Nat.le_add_right _ _).trans_eq h1)
      _ ≤ 3 * d := by omega
  have he_inj : ∀ v : V, Set.InjOn e {a : G.edgeSet | v ∈ a.1} :=
    fun v a₁ h₁ a₂ h₂ heq => by_contra fun hne => he a₁ a₂ hne ⟨v, h₁, h₂⟩ heq
  -- Invoke `H2` and `H3`:
  obtain ⟨hH2_cl, hH2_sub⟩ := h2_d C b K P s T I e hcl_disj
    (fun v hv => by
      rcases hC_props v hv with ⟨_, _, hb, hKb, hbi, hdK, hcK, hex, hsex, hP, _, hs, hT, _, hI, hsI⟩
      exact ⟨hb, hKb, hbi, hdK, fun Y hY => ⟨(hcK Y hY).1, (hcK Y hY).2.1⟩, hex, hsex, hP, hs, hT, hI, hsI⟩)
    he_inj
  clear h2_d
  obtain ⟨hH3_1, hH3_2, hH3_3⟩ := h3_d C b K s T I hcl_disj
    (fun v hv => by
      rcases hC_props v hv with ⟨hco, hdco, hb, hKb, hbi, hdK, hcK, hex, hsex, _, _, hs, hT, hsT, hI, _⟩
      exact ⟨hco, hdco, hb, hKb, hbi, hdK, fun Y hY => ⟨(hcK Y hY).1, (hcK Y hY).2.1⟩,
        hex, hsex, hs, hT, hsT, hI⟩)
  clear h3_d
  -- Prepare Round-1A LLL on `Ω := X → Perm F`:
  let X := {v : V // v ∈ C}
  let Ω := X → Perm F
  let S₀ := univ \ D
  let U₀ := {u : V // u ∈ S₀}
  let cB11 (u : V) : Finset X := univ.filter fun v : X => v.1 ∈ gB 11 u
  let Ev (u : V) (Q : Ω → Prop) : Prop :=
    ∃ E : Finset Ω, (∀ ω₁ ∈ E, ∀ ω₂, (∀ v : X, v.1 ∈ gB 11 u → ω₁ v = ω₂ v) → ω₂ ∈ E) ∧
      #E * d ^ 35 ≤ 4 * Nat.card Ω ∧ ∀ ω, ω ∉ E → Q ω
  have hEv_unpack : ∀ {u : V} {Q : Ω → Prop}, Ev u Q →
      ∃ E : Finset Ω,
        (∀ ω₁ ω₂ : Ω, (∀ v ∈ cB11 u, ω₁ v = ω₂ v) → (ω₁ ∈ E ↔ ω₂ ∈ E)) ∧
        (#E : ℝ) ≤ (4 / (d : ℝ) ^ 35) * (Fintype.card Ω : ℝ) ∧
        ∀ ω, ω ∉ E → Q ω := by
    rintro u Q ⟨E, hdep, hcard, hgood⟩
    refine ⟨E, fun ω₁ ω₂ hfg =>
      ⟨fun h1 => hdep ω₁ h1 ω₂ fun v hv => hfg v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩),
       fun h2 => hdep ω₂ h2 ω₁ fun v hv => (hfg v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)).symm⟩,
      ?_, hgood⟩
    rw [Nat.card_eq_fintype_card] at hcard
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast hcard
  let cvX (ω : Ω) (z : V) : F :=
    if h : ∃ p : X × Finset V, p.2 ∈ K p.1.1 ∧ z ∈ p.2 then
      ω h.choose.1 (s h.choose.1.1 h.choose.2) else 0
  have hcvX_eq : ∀ (ω : Ω) (v : X) {Y : Finset V}, Y ∈ K v.1 → ∀ {z : V}, z ∈ Y →
      cvX ω z = ω v (s v.1 Y) := by
    intro ω v Y hY z hz
    have hex : ∃ p : X × Finset V, p.2 ∈ K p.1.1 ∧ z ∈ p.2 := ⟨(v, Y), hY, hz⟩
    dsimp only [cvX]; rw [dif_pos hex]
    obtain ⟨hYp, hzp⟩ := hex.choose_spec
    have hz_v : z ∈ cl v.1 := (hC_props v.1 v.2).2.2.2.2.1 ▸ Finset.mem_biUnion.mpr ⟨Y, hY, hz⟩
    have hz_p : z ∈ cl hex.choose.1.1 :=
      (hC_props _ hex.choose.1.2).2.2.2.2.1 ▸ Finset.mem_biUnion.mpr ⟨_, hYp, hzp⟩
    have hv_eq : hex.choose.1 = v := Subtype.ext (by
      by_contra hne
      exact Finset.disjoint_left.mp (hcl_disj hex.choose.1.2 v.2 hne) hz_p hz_v)
    have hY_eq : hex.choose.2 = Y := by
      by_contra hne
      exact Finset.disjoint_left.mp
        ((hC_props v.1 v.2).2.2.2.2.2.1 (hv_eq ▸ hYp) hY hne) hzp hz
    have hp_eq : hex.choose = (v, Y) := Prod.ext hv_eq hY_eq
    rw [hp_eq]
  let Qi (ω : Ω) (v : X) : Finset (Finset V) :=
    (K v.1).filter fun Y => ∃ z ∈ I v.1 Y, ω v (s v.1 Y) = cvX ω z
  let Bk (ω : Ω) (v : X) : Finset F :=
    univ.filter fun γ => d ≤ 20 * #((P v.1).filter fun Y => ∃ y ∈ Y, ∃ z ∈ (N y \ cl v.1) ∩ D, cvX ω z = γ)
  let Rj (ω : Ω) (u : V) : Finset V :=
    (N u ∩ D).filter fun z => ∃ h, cvX ω z = e ⟨s(u, z), h⟩
  let BR (k : ℕ) (ω : Ω) (v : X) : Finset (Finset V) :=
    (K v.1).filter fun Y => ∃ z ∈ Y, ∃ u : V, k ≤ #(Rj ω u) ∧ z ∈ Rj ω u
  let uC (v : V) (Y : Finset V) : Finset (Finset V) :=
    (K v).filter fun Z => ¬ Disjoint Z (Y.biUnion N)
  let cB4 (u : V) : Finset X := univ.filter fun v : X => v.1 ∈ gB 4 u
  let GC (ω : Ω) (u : V) (Y : Finset V) (γ : F) : Prop :=
    let H := (cB4 u).filter fun v => d ≤ 16 * #(uC v.1 Y)
    (∀ v : X, ∀ Z ∈ uC v.1 Y, ω v (s v.1 Z) ≠ γ) ∧ (∀ v ∈ H, (ω v)⁻¹ γ ∉ T v.1) ∧
    (∑ v ∈ cB4 u \ H, if (ω v)⁻¹ γ ∈ T v.1 then #(uC v.1 Y) else 0) * 50 ≤ d / 2 + 1
  -- Cluster events `E_cl0 v`, `E_cl1 v`:
  choose E_cl0 hE_cl0_dep hE_cl0_card hE_cl0_good using fun v : X => hEv_unpack (hH2_cl v)
  choose E_cl1 hE_cl1_dep hE_cl1_card hE_cl1_good using fun v : X =>
    hEv_unpack ((hH2_sub v.1 (cl v.1) (Finset.subset_biUnion_of_mem cl v.2)).1 (hcl_gB2 v.1) (hcl_3d v.1 v.2))
  -- Helper for `N_Y = Y.biUnion N ∩ D` events:
  have hex_NY : ∀ (u : V) (Y_set : Finset V), Y_set ⊆ N u → #Y_set ≤ 2 →
      ∃ E₁ E₂ : Finset Ω,
        (∀ ω₁ ω₂ : Ω, (∀ v ∈ cB11 u, ω₁ v = ω₂ v) → (ω₁ ∈ E₁ ↔ ω₂ ∈ E₁)) ∧
        (#E₁ : ℝ) ≤ (4 / (d : ℝ) ^ 35) * (Fintype.card Ω : ℝ) ∧
        (∀ ω₁ ω₂ : Ω, (∀ v ∈ cB11 u, ω₁ v = ω₂ v) → (ω₁ ∈ E₂ ↔ ω₂ ∈ E₂)) ∧
        (#E₂ : ℝ) ≤ (4 / (d : ℝ) ^ 35) * (Fintype.card Ω : ℝ) ∧
        ∀ ω, ω ∉ E₁ → ω ∉ E₂ →
          (∑ v ∈ cB4 u, #(uC v.1 Y_set ∩ (Qi ω v ∪ BR 8000 ω v))) * 200 ≤ d := by
    intro u Y_set hY_sub hY_card
    let N_Y := Y_set.biUnion N ∩ D
    have hNY_g2 : N_Y ⊆ gB 2 u := fun z hz => by
      obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hz).1
      exact adj_mem_gB_succ (r := 1)
        (adj_mem_gB_succ (r := 0) (Finset.mem_singleton_self u) ((G.mem_neighborFinset u y).mp (hY_sub hy)))
        ((G.mem_neighborFinset y z).mp hzy)
    have hNY_2d : #N_Y ≤ 2 * d := by
      calc #N_Y ≤ #(Y_set.biUnion N) := Finset.card_le_card Finset.inter_subset_left
        _ ≤ ∑ y ∈ Y_set, #(N y) := Finset.card_biUnion_le
        _ = ∑ _y ∈ Y_set, d := Finset.sum_congr rfl fun y _ => by
            dsimp only [N]; rw [G.card_neighborFinset_eq_degree, hreg.degree_eq]
        _ = #Y_set * d := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 * d := Nat.mul_le_mul_right d hY_card
    obtain ⟨E₁, hd₁, hc₁, hg₁⟩ := hEv_unpack
      ((hH2_sub u N_Y Finset.inter_subset_right).1 hNY_g2 (hNY_2d.trans (by omega)))
    have hcomb : ∀ ω, #(N_Y ∩ univ.biUnion fun w : X => (BR 8000 ω w).biUnion id) * 10 ^ 95 ≤ d →
        (#N_Y * 250 ≤ d ∨ 500 * #(N_Y ∩ univ.biUnion fun w : X => (Qi ω w).biUnion id) ≤ #N_Y) →
        (∑ v ∈ cB4 u, #(uC v.1 Y_set ∩ (Qi ω v ∪ BR 8000 ω v))) * 200 ≤ d := by
      intro ω hB_95 hQ_or
      let Qv := univ.biUnion fun w : X => (Qi ω w).biUnion id
      let Bv := univ.biUnion fun w : X => (BR 8000 ω w).biUnion id
      have hQ_250 : #(N_Y ∩ Qv) * 250 ≤ d := by
        rcases hQ_or with hle | h500
        · exact (Nat.mul_le_mul_right 250 (Finset.card_le_card Finset.inter_subset_left)).trans hle
        · exact Nat.le_of_mul_le_mul_left
            ((by ring : 2 * (#(N_Y ∩ Qv) * 250) = 500 * #(N_Y ∩ Qv)).trans_le (h500.trans hNY_2d)) (by decide)
      have hB_1000 : #(N_Y ∩ Bv) * 1000 ≤ d :=
        (Nat.mul_le_mul_left _ (by norm_num : 1000 ≤ 10 ^ 95)).trans hB_95
      let Sig := (cB4 u).sigma fun v => uC v.1 Y_set ∩ (Qi ω v ∪ BR 8000 ω v)
      have hp : ∀ q ∈ Sig, ∃ z ∈ (N_Y ∩ Qv) ∪ (N_Y ∩ Bv), z ∈ q.2 := by
        intro q hq
        rcases Finset.mem_inter.mp (Finset.mem_sigma.mp hq).2 with ⟨huC, hWB⟩
        rcases Finset.mem_filter.mp huC with ⟨hYq, hnd⟩
        obtain ⟨z, hzY, hzN⟩ := Finset.not_disjoint_iff.mp hnd
        have hz_NY : z ∈ N_Y := Finset.mem_inter.mpr ⟨hzN,
          Finset.mem_biUnion.mpr ⟨q.1.1, q.1.2, (hC_props _ q.1.2).2.2.2.2.1 ▸ Finset.mem_biUnion.mpr ⟨q.2, hYq, hzY⟩⟩⟩
        rcases Finset.mem_union.mp hWB with hQ | hB
        · exact ⟨z, Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz_NY,
            Finset.mem_biUnion.mpr ⟨q.1, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨q.2, hQ, hzY⟩⟩⟩), hzY⟩
        · exact ⟨z, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz_NY,
            Finset.mem_biUnion.mpr ⟨q.1, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨q.2, hB, hzY⟩⟩⟩), hzY⟩
      choose fz hfz_mem hfz_Y using hp
      have hSig_le : #Sig ≤ #(N_Y ∩ Qv) + #(N_Y ∩ Bv) := by
        refine (Finset.card_le_card_of_injOn (fun q => if hq : q ∈ Sig then fz q hq else u)
          (fun q hq => by have h' := Finset.mem_coe.mp hq; exact Finset.mem_coe.mpr (by simpa only [h', dite_true] using hfz_mem q h'))
          fun q₁ h₁ q₂ h₂ heq => by
            have h₁' := Finset.mem_coe.mp h₁; have h₂' := Finset.mem_coe.mp h₂
            simp only [h₁', h₂', dite_true] at heq
            have hY₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sigma.mp h₁').2).1).1
            have hY₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sigma.mp h₂').2).1).1
            have hz₁ : fz q₁ h₁' ∈ cl q₁.1.1 := (hC_props _ q₁.1.2).2.2.2.2.1 ▸ Finset.mem_biUnion.mpr ⟨q₁.2, hY₁, hfz_Y q₁ h₁'⟩
            have hz₂ : fz q₁ h₁' ∈ cl q₂.1.1 := heq ▸ ((hC_props _ q₂.1.2).2.2.2.2.1 ▸ Finset.mem_biUnion.mpr ⟨q₂.2, hY₂, hfz_Y q₂ h₂'⟩)
            have hv_eq : q₁.1 = q₂.1 := Subtype.ext (by
              by_contra hne; exact Finset.disjoint_left.mp (hcl_disj q₁.1.2 q₂.1.2 hne) hz₁ hz₂)
            rcases q₁ with ⟨v₁, Y₁⟩; rcases q₂ with ⟨v₂, Y₂⟩
            dsimp only at hv_eq hY₁ hY₂; subst hv_eq
            have hY_eq : Y₁ = Y₂ := by
              by_contra hne; exact Finset.disjoint_left.mp ((hC_props _ v₁.2).2.2.2.2.2.1 hY₁ hY₂ hne)
                (hfz_Y ⟨v₁, Y₁⟩ h₁') (heq ▸ hfz_Y ⟨v₁, Y₂⟩ h₂')
            subst hY_eq; rfl).trans (Finset.card_union_le _ _)
      rw [← Finset.card_sigma]; change #Sig * 200 ≤ d
      exact Nat.le_of_mul_le_mul_right
        (by linarith only [hSig_le, hQ_250, hB_1000] : (#Sig * 200) * 5 ≤ d * 5) (by decide)
    by_cases h250 : #N_Y * 250 ≤ d
    · exact ⟨E₁, ∅, hd₁, hc₁, fun _ _ _ => by simp, by simp; positivity, fun ω h1 _ => hcomb ω (hg₁ ω h1) (Or.inl h250)⟩
    · have h25 : d ≤ #N_Y * 10 ^ 25 :=
        (Nat.le_of_lt (Nat.lt_of_not_ge h250)).trans (Nat.mul_le_mul_left _ (by norm_num))
      obtain ⟨E₂, hd₂, hc₂, hg₂⟩ := hEv_unpack
        ((hH2_sub u N_Y Finset.inter_subset_right).2 (hNY_g2.trans (gB_mono G (by decide) u)) h25)
      exact ⟨E₁, E₂, hd₁, hc₁, hd₂, hc₂, fun ω h1 h2 => hcomb ω (hg₁ ω h1) (Or.inr (hg₂ ω h2))⟩
  -- Sparse witness index sets & events:
  let P_sp1 (u : V) : Finset (V × V) := ((N u \ D).offDiag.filter fun p => ¬ G.Adj p.1 p.2).filter fun p =>
    ∀ v ∈ C, 999999 * d ≤ #(uC v {p.1, p.2}) * 10 ^ 6 → d < b v * 10 ^ 27
  let P_sp2 (u : V) : Finset V := (N u \ D).filter fun y =>
    d ≤ #((C.biUnion K).filter fun Y => ¬ Disjoint Y (N u ∩ D) ∧ Disjoint Y (N y)) * (8 * 10 ^ 16)
  have hP_sp1_card : ∀ u : V, #(P_sp1 u) ≤ d ^ 2 := fun u => by
    have hsub : P_sp1 u ⊆ N u ×ˢ N u := fun p hp => by
      have hod := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      exact Finset.mem_product.mpr ⟨Finset.sdiff_subset (Finset.mem_offDiag.mp hod).1,
        Finset.sdiff_subset (Finset.mem_offDiag.mp hod).2.1⟩
    calc #(P_sp1 u) ≤ #(N u ×ˢ N u) := Finset.card_le_card hsub
      _ = d ^ 2 := by dsimp only [N]; rw [Finset.card_product, G.card_neighborFinset_eq_degree, hreg.degree_eq, sq]
  have hP_sp2_card : ∀ u : V, #(P_sp2 u) ≤ d := fun u =>
    ((Finset.card_filter_le _ _).trans (Finset.card_le_card Finset.sdiff_subset)).trans_eq
      (by dsimp only [N]; rw [G.card_neighborFinset_eq_degree, hreg.degree_eq])
  let Br3 (u : V) : Prop :=
    (∃ v₀ ∈ C, d ≤ 25 * #((N u ∩ D ∩ co v₀).filter fun x => {x} ∈ K v₀) ∧ 3 * d ≤ #((N u ∩ D) \ cl v₀) * 10 ^ 6) ∨
      (7 * d ≤ 10 * #(N u ∩ D) ∧ ∀ v₀ ∈ C, 20 * #(N u ∩ D ∩ cl v₀) < d)
  choose E_sp0_0 hE_sp0_0_dep hE_sp0_0_card hE_sp0_0_good using fun u : U₀ =>
    hEv_unpack ((hH2_sub u.1 (N u.1 ∩ D) Finset.inter_subset_right).1
      (fun z hz => gB_mono G (by decide : 1 ≤ 2) u.1
        (adj_mem_gB_succ (r := 0) (Finset.mem_singleton_self u.1) ((G.mem_neighborFinset u.1 z).mp (Finset.mem_inter.mp hz).1)))
      ((Finset.card_le_card Finset.inter_subset_left).trans
        (by dsimp only [N]; rw [G.card_neighborFinset_eq_degree, hreg.degree_eq]; omega)))
  have hex_sp0_1 : ∀ u : U₀, ∃ E : Finset Ω,
      (∀ ω₁ ω₂ : Ω, (∀ v ∈ cB11 u.1, ω₁ v = ω₂ v) → (ω₁ ∈ E ↔ ω₂ ∈ E)) ∧
      (#E : ℝ) ≤ (4 / (d : ℝ) ^ 35) * (Fintype.card Ω : ℝ) ∧
      (Br3 u.1 → ∀ ω, ω ∉ E → ∃ S₁ T₁, S₁ ∪ T₁ ⊆ (N u.1 ∩ D) \ univ.biUnion (fun w : X => (Qi ω w).biUnion id) ∧
        Disjoint S₁ T₁ ∧ d ≤ #S₁ * 10 ^ 9 ∧ ∀ x ∈ S₁, ∃ z ∈ T₁, cvX ω x = cvX ω z) := by
    intro u; by_cases h3 : Br3 u.1
    · obtain ⟨E, hd, hc, hg⟩ := hEv_unpack (hH3_3 u.1 h3)
      exact ⟨E, hd, hc, fun _ => hg⟩
    · exact ⟨∅, fun _ _ _ => by simp, by simp; positivity, fun h => absurd h h3⟩
  choose E_sp0_1 hE_sp0_1_dep hE_sp0_1_card hE_sp0_1_good using hex_sp0_1
  have hp1_nb : ∀ (u : U₀) (p : {p // p ∈ P_sp1 u.1}),
      p.1.1 ∈ N u.1 ∧ p.1.2 ∈ N u.1 ∧ ({p.1.1, p.1.2} : Finset V) ⊆ N u.1 := by
    intro u p
    have hod := (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).1
    have h1 := Finset.sdiff_subset (Finset.mem_offDiag.mp hod).1
    have h2 := Finset.sdiff_subset (Finset.mem_offDiag.mp hod).2.1
    exact ⟨h1, h2, fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact h1
      · rw [Finset.mem_singleton.mp hz2]; exact h2⟩
  choose E_sp1_0 hE_sp1_0_dep hE_sp1_0_card hE_sp1_0_good using fun (u : U₀) (p : {p // p ∈ P_sp1 u.1}) =>
    hEv_unpack (hH3_1 u.1 p.1.1 p.1.2 (hp1_nb u p).1 (hp1_nb u p).2.1 (Finset.mem_filter.mp p.2).2)
  choose E_sp1_1 E_sp1_2 hE_sp1_1_dep hE_sp1_1_card hE_sp1_2_dep hE_sp1_2_card hE_sp1_NY using
    fun (u : U₀) (p : {p // p ∈ P_sp1 u.1}) => hex_NY u.1 {p.1.1, p.1.2} (hp1_nb u p).2.2 Finset.card_le_two
  choose E_sp2_0 hE_sp2_0_dep hE_sp2_0_card hE_sp2_0_good using fun (u : U₀) (y : {y // y ∈ P_sp2 u.1}) =>
    hEv_unpack (hH3_2 u.1 y.1 (Finset.mem_filter.mp y.2).1 (Finset.mem_filter.mp y.2).2)
  choose E_sp2_1 E_sp2_2 hE_sp2_1_dep hE_sp2_1_card hE_sp2_2_dep hE_sp2_2_card hE_sp2_NY using
    fun (u : U₀) (y : {y // y ∈ P_sp2 u.1}) => hex_NY u.1 {y.1}
      (Finset.singleton_subset_iff.mpr (Finset.sdiff_subset (Finset.mem_filter.mp y.2).1)) (by simp)
  -- Assemble global Round-1A index type `I_all` and run `lll_of_dependsOnPi`:
  let I₁ := X × Bool
  let I₂ := U₀ × Bool
  let I₃ := Σ u : U₀, {p // p ∈ P_sp1 u.1} × Fin 3
  let I₄ := Σ u : U₀, {y // y ∈ P_sp2 u.1} × Fin 3
  let I_all := (I₁ ⊕ I₂) ⊕ (I₃ ⊕ I₄)
  let anchor (i : I_all) : V :=
    match i with
    | Sum.inl (Sum.inl vt) => vt.1.1
    | Sum.inl (Sum.inr ut) => ut.1.1
    | Sum.inr (Sum.inl ⟨u, _⟩) => u.1
    | Sum.inr (Sum.inr ⟨u, _⟩) => u.1
  let A_all (i : I_all) : Finset Ω :=
    match i with
    | Sum.inl (Sum.inl ⟨v, false⟩) => E_cl0 v
    | Sum.inl (Sum.inl ⟨v, true⟩) => E_cl1 v
    | Sum.inl (Sum.inr ⟨u, false⟩) => E_sp0_0 u
    | Sum.inl (Sum.inr ⟨u, true⟩) => E_sp0_1 u
    | Sum.inr (Sum.inl ⟨u, p, ⟨0, _⟩⟩) => E_sp1_0 u p
    | Sum.inr (Sum.inl ⟨u, p, ⟨1, _⟩⟩) => E_sp1_1 u p
    | Sum.inr (Sum.inl ⟨u, p, ⟨_ + 2, _⟩⟩) => E_sp1_2 u p
    | Sum.inr (Sum.inr ⟨u, y, ⟨0, _⟩⟩) => E_sp2_0 u y
    | Sum.inr (Sum.inr ⟨u, y, ⟨1, _⟩⟩) => E_sp2_1 u y
    | Sum.inr (Sum.inr ⟨u, y, ⟨_ + 2, _⟩⟩) => E_sp2_2 u y
  let S_all (i : I_all) : Finset X := cB11 (anchor i)
  have hlll_cond : 4 * (4 / (d : ℝ) ^ 35) * ((8 * (d + 1) ^ 24 : ℕ) + 1 : ℝ) ≤ 1 := by
    have hd1_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hd1_le : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by linarith only [hd1_r]
    have hpow24 : ((d : ℝ) + 1) ^ 24 ≤ (2 : ℝ) ^ 24 * (d : ℝ) ^ 24 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hd1_le 24
    have hd_big : (10 : ℝ) ^ 20 ≤ (d : ℝ) := by exact_mod_cast hd20
    have hcoef : (8 * (2 : ℝ) ^ 24 + 1) * 16 ≤ (10 : ℝ) ^ 20 := by norm_num
    have hd24 : (1 : ℝ) ≤ (d : ℝ) ^ 24 := one_le_pow₀ hd1_r
    push_cast
    rw [show 4 * (4 / (d : ℝ) ^ 35) * (8 * ((d : ℝ) + 1) ^ 24 + 1) =
      (8 * ((d : ℝ) + 1) ^ 24 + 1) * 16 / (d : ℝ) ^ 35 by ring, div_le_one (by positivity)]
    calc (8 * ((d : ℝ) + 1) ^ 24 + 1) * 16
        ≤ (8 * ((2 : ℝ) ^ 24 * (d : ℝ) ^ 24) + (d : ℝ) ^ 24) * 16 :=
          mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hpow24 (by norm_num)) hd24) (by norm_num)
      _ = (d : ℝ) ^ 24 * ((8 * (2 : ℝ) ^ 24 + 1) * 16) := by ring
      _ ≤ (d : ℝ) ^ 24 * (d : ℝ) := mul_le_mul_of_nonneg_left (hcoef.trans hd_big) (by positivity)
      _ = (d : ℝ) ^ 25 := (pow_succ (d : ℝ) 24).symm
      _ ≤ (d : ℝ) ^ 35 := pow_le_pow_right₀ hd1_r (by decide)
  have hfib_le : ∀ z : V, #(univ.filter fun j : I_all => anchor j = z) ≤ 8 * (d + 1) ^ 2 := by
    intro z
    let F₁ := (univ : Finset I₁).filter fun vt => vt.1.1 = z
    let F₂ := (univ : Finset I₂).filter fun ut => ut.1.1 = z
    let F₃ := (univ : Finset I₃).filter fun q => q.1.1 = z
    let F₄ := (univ : Finset I₄).filter fun q => q.1.1 = z
    have hcov : univ.filter (fun j : I_all => anchor j = z) ⊆
        (F₁.map Function.Embedding.inl ∪ F₂.map Function.Embedding.inr).map Function.Embedding.inl ∪
        (F₃.map Function.Embedding.inl ∪ F₄.map Function.Embedding.inr).map Function.Embedding.inr := by
      intro j hj; have hjz := (Finset.mem_filter.mp hj).2
      rcases j with ((vt | ut) | (s₃ | s₄))
      · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_union_left _
          (Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjz⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_union_right _
          (Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjz⟩))))
      · exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ (Finset.mem_union_left _
          (Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjz⟩))))
      · exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ (Finset.mem_union_right _
          (Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjz⟩))))
    have hc1 : #F₁ ≤ 2 := by
      by_cases hzc : z ∈ C
      · have hsub : F₁ ⊆ ({⟨z, hzc⟩} : Finset X) ×ˢ univ := fun vt hvt => by
          have hvz : vt.1.1 = z := (Finset.mem_filter.mp hvt).2
          exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (Subtype.ext hvz), Finset.mem_univ _⟩
        exact (Finset.card_le_card hsub).trans_eq
          (by rw [Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_bool, one_mul])
      · have hemp : F₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun vt hvt => by
          have hvz : vt.1.1 = z := (Finset.mem_filter.mp hvt).2
          exact hzc (hvz ▸ vt.1.2)
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    have hc2 : #F₂ ≤ 2 := by
      by_cases hzs : z ∈ S₀
      · have hsub : F₂ ⊆ ({⟨z, hzs⟩} : Finset U₀) ×ˢ univ := fun ut hut => by
          have huz : ut.1.1 = z := (Finset.mem_filter.mp hut).2
          exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (Subtype.ext huz), Finset.mem_univ _⟩
        exact (Finset.card_le_card hsub).trans_eq
          (by rw [Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_bool, one_mul])
      · have hemp : F₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ut hut => by
          have huz : ut.1.1 = z := (Finset.mem_filter.mp hut).2
          exact hzs (huz ▸ ut.1.2)
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    have hc3 : #F₃ ≤ 3 * d ^ 2 := by
      by_cases hzs : z ∈ S₀
      · let u₀ : U₀ := ⟨z, hzs⟩
        have hsub : F₃ ⊆ (univ : Finset ({p // p ∈ P_sp1 z} × Fin 3)).image (fun pt => ⟨u₀, pt⟩) := by
          rintro ⟨u, pt⟩ hs; have hu_eq : u = u₀ := Subtype.ext (Finset.mem_filter.mp hs).2
          subst hu_eq; exact Finset.mem_image_of_mem _ (Finset.mem_univ pt)
        calc #F₃ ≤ _ := Finset.card_le_card hsub
          _ ≤ #(P_sp1 z) * 3 := Finset.card_image_le.trans_eq
              (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin])
          _ ≤ d ^ 2 * 3 := Nat.mul_le_mul_right 3 (hP_sp1_card z)
          _ = 3 * d ^ 2 := mul_comm _ _
      · have hemp : F₃ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq => by
          have hqz : q.1.1 = z := (Finset.mem_filter.mp hq).2
          exact hzs (hqz ▸ q.1.2)
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    have hc4 : #F₄ ≤ 3 * d := by
      by_cases hzs : z ∈ S₀
      · let u₀ : U₀ := ⟨z, hzs⟩
        have hsub : F₄ ⊆ (univ : Finset ({y // y ∈ P_sp2 z} × Fin 3)).image (fun yt => ⟨u₀, yt⟩) := by
          rintro ⟨u, yt⟩ hs; have hu_eq : u = u₀ := Subtype.ext (Finset.mem_filter.mp hs).2
          subst hu_eq; exact Finset.mem_image_of_mem _ (Finset.mem_univ yt)
        calc #F₄ ≤ _ := Finset.card_le_card hsub
          _ ≤ #(P_sp2 z) * 3 := Finset.card_image_le.trans_eq
              (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin])
          _ ≤ d * 3 := Nat.mul_le_mul_right 3 (hP_sp2_card z)
          _ = 3 * d := mul_comm _ _
      · have hemp : F₄ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq => by
          have hqz : q.1.1 = z := (Finset.mem_filter.mp hq).2
          exact hzs (hqz ▸ q.1.2)
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    have hsum4 : #(univ.filter fun j : I_all => anchor j = z) ≤ #F₁ + #F₂ + (#F₃ + #F₄) := by
      refine ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _)).trans ?_
      rw [Finset.card_map, Finset.card_map]
      exact Nat.add_le_add
        ((Finset.card_union_le _ _).trans_eq (by rw [Finset.card_map, Finset.card_map]))
        ((Finset.card_union_le _ _).trans_eq (by rw [Finset.card_map, Finset.card_map]))
    calc #(univ.filter fun j : I_all => anchor j = z)
        ≤ 2 + 2 + (3 * d ^ 2 + 3 * d) := hsum4.trans (Nat.add_le_add (Nat.add_le_add hc1 hc2) (Nat.add_le_add hc3 hc4))
      _ ≤ 8 * (d + 1) ^ 2 := by nlinarith only [hd10]
  obtain ⟨ω₀, hω₀⟩ := lll_of_dependsOnPi A_all S_all (4 / (d : ℝ) ^ 35) (8 * (d + 1) ^ 24)
    (by positivity) hlll_cond
    (by rintro ((⟨v, false | true⟩ | ⟨u, false | true⟩) | (⟨u, p, ⟨t, ht⟩⟩ | ⟨u, y, ⟨t, ht⟩⟩))
        · exact hE_cl0_dep v
        · exact hE_cl1_dep v
        · exact hE_sp0_0_dep u
        · exact hE_sp0_1_dep u
        · match t, ht with
          | 0, _ => exact hE_sp1_0_dep u p
          | 1, _ => exact hE_sp1_1_dep u p
          | n + 2, _ => exact hE_sp1_2_dep u p
        · match t, ht with
          | 0, _ => exact hE_sp2_0_dep u y
          | 1, _ => exact hE_sp2_1_dep u y
          | n + 2, _ => exact hE_sp2_2_dep u y)
    (by rintro ((⟨v, false | true⟩ | ⟨u, false | true⟩) | (⟨u, p, ⟨t, ht⟩⟩ | ⟨u, y, ⟨t, ht⟩⟩))
        · exact hE_cl0_card v
        · exact hE_cl1_card v
        · exact hE_sp0_0_card u
        · exact hE_sp0_1_card u
        · match t, ht with
          | 0, _ => exact hE_sp1_0_card u p
          | 1, _ => exact hE_sp1_1_card u p
          | n + 2, _ => exact hE_sp1_2_card u p
        · match t, ht with
          | 0, _ => exact hE_sp2_0_card u y
          | 1, _ => exact hE_sp2_1_card u y
          | n + 2, _ => exact hE_sp2_2_card u y)
    (fun i => by
      have hsub : univ.filter (fun j : I_all => j ≠ i ∧ ¬ Disjoint (S_all i) (S_all j)) ⊆
          (gB 22 (anchor i)).biUnion (fun z => univ.filter fun j : I_all => anchor j = z) := by
        intro j hj
        obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hj).2.2
        have hz22 : anchor j ∈ gB 22 (anchor i) :=
          gB_trans (Finset.mem_filter.mp hw1).2 (gB_symm (Finset.mem_filter.mp hw2).2)
        exact Finset.mem_biUnion.mpr ⟨anchor j, hz22, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
      calc #(univ.filter fun j : I_all => j ≠ i ∧ ¬ Disjoint (S_all i) (S_all j))
          ≤ ∑ z ∈ gB 22 (anchor i), #(univ.filter fun j : I_all => anchor j = z) :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ gB 22 (anchor i), (8 * (d + 1) ^ 2) := Finset.sum_le_sum fun z _ => hfib_le z
        _ = #(gB 22 (anchor i)) * (8 * (d + 1) ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (d + 1) ^ 22 * (8 * (d + 1) ^ 2) := Nat.mul_le_mul_right _ (card_gB_le G hreg 22 (anchor i))
        _ = 8 * (d + 1) ^ 24 := by ring)
  -- Construct Round-1B `(W₀, τ₀)` on `X`:
  let W₀ (v : X) : Finset (Finset V) := Qi ω₀ v ∪ BR 8000 ω₀ v
  have hW₀_sub : ∀ v : X, W₀ v ⊆ K v.1 := fun _ =>
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hBR_card : ∀ v : X, #(BR 8000 ω₀ v) * 10 ^ 95 ≤ d := by
    intro v
    have hcl_bad := hE_cl1_good v ω₀ (hω₀ (Sum.inl (Sum.inl (v, true))))
    have hp : ∀ Y ∈ BR 8000 ω₀ v, ∃ z ∈ cl v.1 ∩ univ.biUnion (fun w : X => (BR 8000 ω₀ w).biUnion id), z ∈ Y := by
      intro Y hY
      have hYK : Y ∈ K v.1 := (Finset.mem_filter.mp hY).1
      obtain ⟨z, hzY⟩ := Finset.card_pos.mp ((hC_props v.1 v.2).2.2.2.2.2.2.1 Y hYK).1
      exact ⟨z, Finset.mem_inter.mpr ⟨(hC_props v.1 v.2).2.2.2.2.1 ▸ Finset.mem_biUnion.mpr ⟨Y, hYK, hzY⟩,
        Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_biUnion.mpr ⟨Y, hY, hzY⟩⟩⟩, hzY⟩
    choose fz hfz_int hfz_Y using hp
    have hle : #(BR 8000 ω₀ v) ≤ #(cl v.1 ∩ univ.biUnion fun w : X => (BR 8000 ω₀ w).biUnion id) :=
      Finset.card_le_card_of_injOn (fun Y => if hY : Y ∈ BR 8000 ω₀ v then fz Y hY else v.1)
        (fun Y hY => by have h' := Finset.mem_coe.mp hY; exact Finset.mem_coe.mpr (by simpa only [h', dite_true] using hfz_int Y h'))
        fun Y₁ h₁ Y₂ h₂ heq => by
          have h₁' := Finset.mem_coe.mp h₁; have h₂' := Finset.mem_coe.mp h₂
          simp only [h₁', h₂', dite_true] at heq
          by_contra hne
          exact Finset.disjoint_left.mp
            ((hC_props v.1 v.2).2.2.2.2.2.1 (Finset.mem_filter.mp h₁').1 (Finset.mem_filter.mp h₂').1 hne)
            (hfz_Y Y₁ h₁') (heq ▸ hfz_Y Y₂ h₂')
    exact (Nat.mul_le_mul_right _ hle).trans hcl_bad
  have hex_τ : ∀ v : X, ∃ τ : Finset V → F,
      (∀ Y ∈ W₀ v, τ Y ∉ Bk ω₀ v) ∧ Set.InjOn τ (W₀ v) ∧
      (∀ Y ∈ W₀ v, ∀ Z ∈ K v.1 \ W₀ v, τ Y ≠ ω₀ v (s v.1 Z)) ∧
      #(W₀ v) * 1000 ≤ d ∧ (b v.1 * 10 ^ 93 ≤ d → #(W₀ v) * 10 ^ 90 ≤ 3 * d) ∧
      (d < b v.1 * 10 ^ 93 → ∀ Y ∈ W₀ v, (ω₀ v)⁻¹ (τ Y) ∈ T v.1) := by
    intro v
    rcases hE_cl0_good v ω₀ (hω₀ (Sum.inl (Sum.inl (v, false)))) with ⟨hq_cl, hq_low, horn_tb, hnon_blk⟩
    let T_free := (T v.1).image (ω₀ v) \ Bk ω₀ v
    have hc1_inj : Set.InjOn (fun Y => ω₀ v (s v.1 Y)) (K v.1) :=
      fun Y₁ h₁ Y₂ h₂ heq => (hC_props v.1 v.2).2.2.2.2.2.2.2.2.2.2.2.1 h₁ h₂ ((ω₀ v).injective heq)
    have hdisj_T_K : ∀ γ ∈ T_free, ∀ Z ∈ K v.1, γ ≠ ω₀ v (s v.1 Z) := by
      intro γ hγ Z hZ heq
      obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hγ).1
      exact (hC_props v.1 v.2).2.2.2.2.2.2.2.2.2.2.2.2.2.1 Z hZ ((ω₀ v).injective heq ▸ htT)
    have hlow_card : b v.1 * 10 ^ 93 ≤ d → #(W₀ v) * 10 ^ 90 ≤ 3 * d := fun hb93 => by
      have h1 := hq_low hb93
      have h2 : #(BR 8000 ω₀ v) * 10 ^ 90 ≤ d :=
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by decide : 90 ≤ 95))).trans (hBR_card v)
      calc #(W₀ v) * 10 ^ 90 ≤ (#(Qi ω₀ v) + #(BR 8000 ω₀ v)) * 10 ^ 90 :=
            Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
        _ = #(Qi ω₀ v) * 10 ^ 90 + #(BR 8000 ω₀ v) * 10 ^ 90 := Nat.add_mul _ _ _
        _ ≤ 2 * d + d := Nat.add_le_add h1 h2
        _ = 3 * d := by ring
    by_cases hb93 : b v.1 * 10 ^ 93 ≤ d
    · have hW3 := hlow_card hb93
      have hW1000 : #(W₀ v) * 1000 ≤ d := by
        have h1 : (#(W₀ v) * 1000) * 10 ^ 87 ≤ d * 10 ^ 87 := by
          calc (#(W₀ v) * 1000) * 10 ^ 87 = #(W₀ v) * 10 ^ 90 := by
                rw [mul_assoc, show (1000 * 10 ^ 87 : ℕ) = 10 ^ 90 by norm_num]
            _ ≤ 3 * d := hW3
            _ ≤ d * 10 ^ 87 := (mul_comm 3 d).trans_le (Nat.mul_le_mul_left d (by norm_num))
        exact Nat.le_of_mul_le_mul_right h1 (by positivity)
      by_cases horn : d ^ 3 ≤ (b v.1) ^ 4 * 10 ^ 8
      · let W_blk := (W₀ v).filter fun Y => ω₀ v (s v.1 Y) ∈ Bk ω₀ v
        obtain ⟨hT_card, hB_blk⟩ := horn_tb horn
        rw [if_pos horn] at hq_cl
        have hWblk_sub : W_blk ⊆ Qi ω₀ v ∪ (BR 2400 ω₀ v).filter (fun Y => ω₀ v (s v.1 Y) ∈ Bk ω₀ v) := by
          intro Y hY; rcases Finset.mem_filter.mp hY with ⟨hYW, hYB⟩
          rcases Finset.mem_union.mp hYW with hQ | hB8
          · exact Finset.mem_union_left _ hQ
          · rcases Finset.mem_filter.mp hB8 with ⟨hYK, z, hzY, u, h8000, hzR⟩
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨hYK, z, hzY, u, le_trans (by decide : 2400 ≤ 8000) h8000, hzR⟩, hYB⟩)
        have hWblk_le_T : #W_blk ≤ #T_free := by
          have h1 : #W_blk ≤ #(Qi ω₀ v) + b v.1 / 100 :=
            ((Finset.card_le_card hWblk_sub).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add_left hB_blk _)
          have h2 := Nat.div_mul_le_self (b v.1) 100
          have h3_10 : (#W_blk * 100) * 10 ≤ (80 * b v.1) * 10 := by
            linarith only [hq_cl, h1, h2]
          have h3 : #W_blk * 100 ≤ 80 * b v.1 := Nat.le_of_mul_le_mul_right h3_10 (by decide)
          exact ((Nat.le_div_iff_mul_le (by norm_num)).mpr h3).trans hT_card
        obtain ⟨S_im, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hWblk_le_T
        let eW : {Y // Y ∈ W_blk} ≃ {γ // γ ∈ S_im} := Fintype.equivOfCardEq (by simp [hS_card])
        let τ (Y : Finset V) : F := if hY : Y ∈ W_blk then (eW ⟨Y, hY⟩).1 else ω₀ v (s v.1 Y)
        refine ⟨τ, ?_, ?_, ?_, hW1000, fun _ => hW3, fun hgt => absurd hb93 (not_le_of_gt hgt)⟩
        · intro Y hY; dsimp only [τ]; split_ifs with hYB
          · exact (Finset.mem_sdiff.mp (hS_sub (eW ⟨Y, hYB⟩).2)).2
          · exact fun hm => hYB (Finset.mem_filter.mpr ⟨hY, hm⟩)
        · intro Y₁ h₁ Y₂ h₂ heq
          have h₁W := Finset.mem_coe.mp h₁; have h₂W := Finset.mem_coe.mp h₂
          dsimp only [τ] at heq; split_ifs at heq with h₁B h₂B h₂B
          · exact congrArg Subtype.val (eW.injective (Subtype.ext heq))
          · exfalso; exact hdisj_T_K _ (hS_sub (eW ⟨Y₁, h₁B⟩).2) Y₂ (hW₀_sub v h₂W) heq
          · exfalso; exact hdisj_T_K _ (hS_sub (eW ⟨Y₂, h₂B⟩).2) Y₁ (hW₀_sub v h₁W) heq.symm
          · exact hc1_inj (Finset.mem_coe.mpr (hW₀_sub v h₁W)) (Finset.mem_coe.mpr (hW₀_sub v h₂W)) heq
        · intro Y hY Z hZ heq; dsimp only [τ] at heq; split_ifs at heq with hYB
          · exact hdisj_T_K _ (hS_sub (eW ⟨Y, hYB⟩).2) Z (Finset.mem_sdiff.mp hZ).1 heq
          · exact (Finset.mem_sdiff.mp hZ).2
              (hc1_inj (Finset.mem_coe.mpr (hW₀_sub v hY)) (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hZ).1) heq ▸ hY)
      · have hBlk_emp : Bk ω₀ v = ∅ := hnon_blk (Nat.lt_of_not_ge horn)
        refine ⟨fun Y => ω₀ v (s v.1 Y), fun _ _ hm => by rw [hBlk_emp] at hm; exact Finset.notMem_empty _ hm,
          hc1_inj.mono (Finset.coe_subset.mpr (hW₀_sub v)),
          fun Y hY Z hZ heq => (Finset.mem_sdiff.mp hZ).2
            (hc1_inj (Finset.mem_coe.mpr (hW₀_sub v hY)) (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hZ).1) heq ▸ hY),
          hW1000, fun _ => hW3, fun hgt => absurd hb93 (not_le_of_gt hgt)⟩
    · have hbv : d < b v.1 * 10 ^ 93 := Nat.lt_of_not_ge hb93
      have horn : d ^ 3 ≤ (b v.1) ^ 4 * 10 ^ 8 := by
        have h4 : d ^ 4 ≤ (b v.1) ^ 4 * 10 ^ 372 :=
          (Nat.pow_le_pow_left hbv.le 4).trans_eq (by rw [mul_pow, ← pow_mul])
        have hmul : d ^ 3 * 10 ^ 364 ≤ ((b v.1) ^ 4 * 10 ^ 8) * 10 ^ 364 := by
          calc d ^ 3 * 10 ^ 364 ≤ d ^ 3 * d := Nat.mul_le_mul_left _ hd364
            _ = d ^ 4 := (pow_succ d 3).symm
            _ ≤ (b v.1) ^ 4 * 10 ^ 372 := h4
            _ = ((b v.1) ^ 4 * 10 ^ 8) * 10 ^ 364 := by rw [mul_assoc, ← pow_add]
        exact Nat.le_of_mul_le_mul_right hmul (by positivity)
      have hB_b100 : #(BR 8000 ω₀ v) ≤ b v.1 / 100 := by
        have h1 : (#(BR 8000 ω₀ v) * 100) * 10 ^ 93 < b v.1 * 10 ^ 93 := by
          calc (#(BR 8000 ω₀ v) * 100) * 10 ^ 93 = #(BR 8000 ω₀ v) * 10 ^ 95 := by
                rw [mul_assoc, show (100 * 10 ^ 93 : ℕ) = 10 ^ 95 by norm_num]
            _ ≤ d := hBR_card v
            _ < b v.1 * 10 ^ 93 := hbv
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (lt_of_mul_lt_mul_right h1 (Nat.zero_le _)).le
      obtain ⟨hT_card, _⟩ := horn_tb horn
      rw [if_pos horn] at hq_cl
      have hW_560 : #(W₀ v) * 1000 ≤ 560 * b v.1 := by
        have h1 : #(W₀ v) ≤ #(Qi ω₀ v) + b v.1 / 100 :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left hB_b100 _)
        have h2 := Nat.div_mul_le_self (b v.1) 100
        linarith only [hq_cl, h1, h2]
      have hW_le_T : #(W₀ v) ≤ #T_free := by
        have h80_10 : (#(W₀ v) * 100) * 10 ≤ (80 * b v.1) * 10 := by linarith only [hW_560]
        have h80 : #(W₀ v) * 100 ≤ 80 * b v.1 := Nat.le_of_mul_le_mul_right h80_10 (by decide)
        exact ((Nat.le_div_iff_mul_le (by norm_num)).mpr h80).trans hT_card
      have hW1000 : #(W₀ v) * 1000 ≤ d := by
        have hb_d := (hC_props v.1 v.2).2.2.1
        linarith only [hW_560, hb_d]
      obtain ⟨S_im, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hW_le_T
      let eW : {Y // Y ∈ W₀ v} ≃ {γ // γ ∈ S_im} := Fintype.equivOfCardEq (by simp [hS_card])
      let τ (Y : Finset V) : F := if hY : Y ∈ W₀ v then (eW ⟨Y, hY⟩).1 else ω₀ v (s v.1 Y)
      refine ⟨τ, ?_, ?_, ?_, hW1000, fun hle => absurd hle hb93, ?_⟩
      · intro Y hY; dsimp only [τ]; rw [dif_pos hY]
        exact (Finset.mem_sdiff.mp (hS_sub (eW ⟨Y, hY⟩).2)).2
      · intro Y₁ h₁ Y₂ h₂ heq
        have h₁' := Finset.mem_coe.mp h₁; have h₂' := Finset.mem_coe.mp h₂
        dsimp only [τ] at heq; rw [dif_pos h₁', dif_pos h₂'] at heq
        exact congrArg Subtype.val (eW.injective (Subtype.ext heq))
      · intro Y hY Z hZ heq; dsimp only [τ] at heq; rw [dif_pos hY] at heq
        exact hdisj_T_K _ (hS_sub (eW ⟨Y, hY⟩).2) Z (Finset.mem_sdiff.mp hZ).1 heq
      · intro _ Y hY; dsimp only [τ]; rw [dif_pos hY]
        obtain ⟨t, htT, hteq⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp (hS_sub (eW ⟨Y, hY⟩).2)).1
        simpa [← hteq] using htT
  choose τ₀ hτ₀_blk hτ₀_inj hτ₀_disj hW₀_1000 hW₀_low hτ₀_hi using hex_τ
  -- Lift `(ω₀, W₀, τ₀)` to `V` and verify `H4`'s inputs:
  let ω (v : V) : Perm F := if hv : v ∈ C then ω₀ ⟨v, hv⟩ else 1
  let W (v : V) : Finset (Finset V) := if hv : v ∈ C then W₀ ⟨v, hv⟩ else ∅
  let τ (v : V) : Finset V → F := if hv : v ∈ C then τ₀ ⟨v, hv⟩ else fun _ => 0
  let clK (v : V) : Finset V := (K v).biUnion id
  have hclK_eq_on_C : ∀ v ∈ C, clK v = cl v := fun v hv => (hC_props v hv).2.2.2.2.1
  have hD_eq : C.biUnion clK = D := Finset.biUnion_congr rfl hclK_eq_on_C
  let Wv : Finset V := (C.biUnion W).biUnion id
  have hWv_eq : Wv = univ.biUnion fun w : X => (W₀ w).biUnion id := by
    ext z; simp only [Wv, Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq]
    constructor
    · rintro ⟨Y, ⟨v, hv, hYW⟩, hzY⟩
      exact ⟨⟨v, hv⟩, Y, by simpa only [W, dif_pos hv] using hYW, hzY⟩
    · rintro ⟨⟨v, hv⟩, Y, hYW, hzY⟩
      exact ⟨Y, ⟨v, hv, by simpa only [W, dif_pos hv] using hYW⟩, hzY⟩
  let cvV (z : V) : F :=
    if h : ∃ v ∈ C, ∃ Y ∈ K v, z ∈ Y then ω h.choose (s h.choose h.choose_spec.2.choose) else 0
  have hcvV_eq : ∀ (v : X) {Y : Finset V}, Y ∈ K v.1 → ∀ {z : V}, z ∈ Y →
      cvV z = ω₀ v (s v.1 Y) := by
    intro v Y hY z hz
    have hex : ∃ w ∈ C, ∃ Z ∈ K w, z ∈ Z := ⟨v.1, v.2, Y, hY, hz⟩
    dsimp only [cvV]; rw [dif_pos hex]
    have hwC : hex.choose ∈ C := hex.choose_spec.1
    obtain ⟨hZw, hzZ⟩ := hex.choose_spec.2.choose_spec
    have hz_v : z ∈ cl v.1 := (hC_props v.1 v.2).2.2.2.2.1 ▸ Finset.mem_biUnion.mpr ⟨Y, hY, hz⟩
    have hz_w : z ∈ cl hex.choose := (hC_props _ hwC).2.2.2.2.1 ▸ Finset.mem_biUnion.mpr ⟨_, hZw, hzZ⟩
    have hv_eq : hex.choose = v.1 := by
      by_contra hne; exact Finset.disjoint_left.mp (hcl_disj hwC v.2 hne) hz_w hz_v
    have hY_eq : hex.choose_spec.2.choose = Y := by
      by_contra hne
      exact Finset.disjoint_left.mp
        ((hC_props v.1 v.2).2.2.2.2.2.1 (hv_eq ▸ hZw) hY hne) hzZ hz
    dsimp only [ω]; rw [dif_pos hwC, hY_eq]
    have hsub : (⟨hex.choose, hwC⟩ : X) = v := Subtype.ext hv_eq
    rw [hsub, hv_eq]
  have hcv_on_D : ∀ z ∈ D, cvV z = cvX ω₀ z := by
    intro z hzD
    obtain ⟨v, hv, hzv⟩ := Finset.mem_biUnion.mp hzD
    obtain ⟨Y, hY, hzY⟩ := Finset.mem_biUnion.mp ((hC_props v hv).2.2.2.2.1.symm ▸ hzv)
    exact (hcvV_eq ⟨v, hv⟩ hY hzY).trans (hcvX_eq ω₀ ⟨v, hv⟩ hY hzY).symm
  -- Equivalence of `GC` on `X` vs `GC` on `C`:
  let cB4_C (u : V) : Finset V := C.filter fun v => v ∈ gB 4 u
  let GC_V (u : V) (Y : Finset V) (γ : F) : Prop :=
    let H := (cB4_C u).filter fun v => d ≤ 16 * #(uC v Y)
    (∀ v ∈ C, ∀ Z ∈ uC v Y, ω v (s v Z) ≠ γ) ∧ (∀ v ∈ H, (ω v)⁻¹ γ ∉ T v) ∧
    (∑ v ∈ cB4_C u \ H, if (ω v)⁻¹ γ ∈ T v then #(uC v Y) else 0) * 50 ≤ d / 2 + 1
  have hGC_iff : ∀ u Y γ, GC ω₀ u Y γ → GC_V u Y γ := by
    intro u Y γ ⟨h1, h2, h3⟩
    refine ⟨fun v hv Z hZ => by dsimp only [ω]; rw [dif_pos hv]; exact h1 ⟨v, hv⟩ Z hZ,
      fun v hv => by
        have hvC : v ∈ C := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
        dsimp only [ω]; rw [dif_pos hvC]
        exact h2 ⟨v, hvC⟩ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2⟩, (Finset.mem_filter.mp hv).2⟩), ?_⟩
    have hsum_eq : (∑ v ∈ cB4_C u \ (cB4_C u).filter (fun v => d ≤ 16 * #(uC v Y)),
        if (ω v)⁻¹ γ ∈ T v then #(uC v Y) else 0) =
      ∑ v ∈ cB4 u \ (cB4 u).filter (fun v => d ≤ 16 * #(uC v.1 Y)),
        if (ω₀ v)⁻¹ γ ∈ T v.1 then #(uC v.1 Y) else 0 := by
      refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1⟩)
        (fun v hv => by
          rcases Finset.mem_sdiff.mp hv with ⟨hvc, hvnH⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hvc).2⟩,
            fun hm => hvnH (Finset.mem_filter.mpr ⟨hvc, (Finset.mem_filter.mp hm).2⟩)⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun v hv => ⟨v.1, by
          rcases Finset.mem_sdiff.mp hv with ⟨hvc, hvnH⟩
          have hv4 : v.1 ∈ cB4_C u := Finset.mem_filter.mpr ⟨v.2, (Finset.mem_filter.mp hvc).2⟩
          exact Finset.mem_sdiff.mpr ⟨hv4, fun hm => hvnH (Finset.mem_filter.mpr ⟨hvc, (Finset.mem_filter.mp hm).2⟩)⟩,
          Subtype.ext rfl⟩)
        (fun v hv => by
          have hvC : v ∈ C := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1
          have hωv : ω v = ω₀ ⟨v, hvC⟩ := dif_pos hvC
          simp only [hωv])
    rw [hsum_eq]; exact h3
  -- Apply `H4`!
  refine h4_d C b K P W s τ T e ω
    (fun x hx y hy hne => by
      change Disjoint (clK x) (clK y)
      rw [hclK_eq_on_C x hx, hclK_eq_on_C y hy]; exact hcl_disj hx hy hne)
    (fun v hv => ?_) he_inj (fun z₁ hz₁ z₂ hz₂ hadj => ?_) (fun u => ?_) (fun u hu => ?_)
  · -- Per-cluster hypotheses of `H4`:
    dsimp only
    rcases hC_props v hv with ⟨_, _, hb, hKb, hbi, hdK, hcK, hex, hsex, hP, hPc, hs, _, _, _, _⟩
    have hcl_eq : (K v).biUnion id = cl v := hbi
    have hW_v : W v = W₀ ⟨v, hv⟩ := dif_pos hv
    have hτ_v : τ v = τ₀ ⟨v, hv⟩ := dif_pos hv
    have hω_v : ω v = ω₀ ⟨v, hv⟩ := dif_pos hv
    refine ⟨hcl_eq.symm ▸ hcl_gB2 v, hb, hKb, hdK, hcK,
      fun z hz => by rw [hcl_eq] at hz ⊢; exact hex z hz,
      by simp_rw [hcl_eq]; exact hsex,
      fun Y hY => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hP hY)).1, (Finset.mem_filter.mp (hP hY)).2.1⟩,
      hPc, hs,
      hW_v ▸ hW₀_sub ⟨v, hv⟩, hW_v ▸ hW₀_1000 ⟨v, hv⟩, fun hb93 => hW_v ▸ hW₀_low ⟨v, hv⟩ hb93,
      ?_, hW_v ▸ hτ_v ▸ hτ₀_inj ⟨v, hv⟩,
      fun Y hY Z hZ => by rw [hW_v] at hY hZ; rw [hτ_v, hω_v]; exact hτ₀_disj ⟨v, hv⟩ Y hY Z hZ,
      fun hgt Y hY => by rw [hW_v] at hY; rw [hτ_v, hω_v]; exact hτ₀_hi ⟨v, hv⟩ hgt Y hY⟩
    intro Y hY
    rw [hW_v] at hY
    change 20 * #((P v).filter fun Z => ∃ y ∈ Z, ∃ z ∈ (N y \ (K v).biUnion id) ∩ C.biUnion clK, cvV z = τ v Y) < d
    rw [hτ_v, hcl_eq, hD_eq]
    have hnot_blk := hτ₀_blk ⟨v, hv⟩ Y hY
    have heq_f : ((P v).filter fun Z => ∃ y ∈ Z, ∃ z ∈ (N y \ cl v) ∩ D, cvV z = τ₀ ⟨v, hv⟩ Y) =
        ((P v).filter fun Z => ∃ y ∈ Z, ∃ z ∈ (N y \ cl v) ∩ D, cvX ω₀ z = τ₀ ⟨v, hv⟩ Y) :=
      Finset.filter_congr fun Z _ => exists_congr fun y => and_congr_right fun _ =>
        exists_congr fun z => and_congr_right fun hz => by rw [hcv_on_D z (Finset.mem_inter.mp hz).2]
    rw [heq_f]
    exact Nat.lt_of_not_ge fun hge => hnot_blk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
  · -- Properness of `cvV` on `D \ Wv`:
    change z₁ ∈ C.biUnion clK \ Wv at hz₁
    change z₂ ∈ C.biUnion clK \ Wv at hz₂
    change cvV z₁ ≠ cvV z₂
    rw [hD_eq] at hz₁ hz₂
    rcases Finset.mem_sdiff.mp hz₁ with ⟨hz₁D, hz₁nW⟩
    rcases Finset.mem_sdiff.mp hz₂ with ⟨hz₂D, hz₂nW⟩
    obtain ⟨v₁, hv₁, hzv₁⟩ := Finset.mem_biUnion.mp hz₁D
    obtain ⟨v₂, hv₂, hzv₂⟩ := Finset.mem_biUnion.mp hz₂D
    obtain ⟨Y₁, hY₁, hz₁Y₁⟩ := Finset.mem_biUnion.mp ((hC_props v₁ hv₁).2.2.2.2.1.symm ▸ hzv₁)
    obtain ⟨Y₂, hY₂, hz₂Y₂⟩ := Finset.mem_biUnion.mp ((hC_props v₂ hv₂).2.2.2.2.1.symm ▸ hzv₂)
    rw [hcvV_eq ⟨v₁, hv₁⟩ hY₁ hz₁Y₁, hcvV_eq ⟨v₂, hv₂⟩ hY₂ hz₂Y₂]
    intro heq
    rcases eq_or_ne v₁ v₂ with rfl | hv_ne
    · have hY_eq : Y₁ = Y₂ :=
        (hC_props v₁ hv₁).2.2.2.2.2.2.2.2.2.2.2.1 hY₁ hY₂ ((ω₀ ⟨v₁, hv₁⟩).injective heq)
      exact ((hC_props v₁ hv₁).2.2.2.2.2.2.1 Y₁ hY₁).2.2 z₁ hz₁Y₁ z₂ (hY_eq ▸ hz₂Y₂) hadj
    · rcases hIn_cov v₁ hv₁ Y₁ hY₁ z₁ hz₁Y₁ v₂ hv₂ Y₂ hY₂ z₂ hz₂Y₂ hv_ne hadj with hz₁I | hz₂I
      · have hY₂Q : Y₂ ∈ Qi ω₀ ⟨v₂, hv₂⟩ := Finset.mem_filter.mpr ⟨hY₂, z₁, hz₁I,
          heq.symm.trans (hcvX_eq ω₀ ⟨v₁, hv₁⟩ hY₁ hz₁Y₁).symm⟩
        exact hz₂nW (hWv_eq.symm ▸ Finset.mem_biUnion.mpr ⟨⟨v₂, hv₂⟩, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨Y₂, Finset.mem_union_left _ hY₂Q, hz₂Y₂⟩⟩)
      · have hY₁Q : Y₁ ∈ Qi ω₀ ⟨v₁, hv₁⟩ := Finset.mem_filter.mpr ⟨hY₁, z₂, hz₂I,
          heq.trans (hcvX_eq ω₀ ⟨v₂, hv₂⟩ hY₂ hz₂Y₂).symm⟩
        exact hz₁nW (hWv_eq.symm ▸ Finset.mem_biUnion.mpr ⟨⟨v₁, hv₁⟩, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨Y₁, Finset.mem_union_left _ hY₁Q, hz₁Y₁⟩⟩)
  · -- Outside-`Wv` reject bound `< 8000` at every `u : V`:
    change #(((N u ∩ C.biUnion clK) \ Wv).filter fun z => ∃ h, cvV z = e ⟨s(u, z), h⟩) < 8000
    rw [hD_eq]
    have hsub_R : (((N u ∩ D) \ Wv).filter fun z => ∃ h, cvV z = e ⟨s(u, z), h⟩) ⊆
        Rj ω₀ u \ univ.biUnion (fun w : X => (BR 8000 ω₀ w).biUnion id) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hz_diff, h_adj, hcol⟩
      rcases Finset.mem_sdiff.mp hz_diff with ⟨hz_ND, hznW⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hz_ND, h_adj,
        (hcv_on_D z (Finset.mem_inter.mp hz_ND).2).symm.trans hcol⟩, fun hmB => hznW ?_⟩
      obtain ⟨w, Y, hYB, hzY⟩ := by simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq] using hmB
      exact hWv_eq.symm ▸ Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w,
        Finset.mem_biUnion.mpr ⟨Y, Finset.mem_union_right _ hYB, hzY⟩⟩
    refine lt_of_le_of_lt (Finset.card_le_card hsub_R) ?_
    by_cases h8000 : 8000 ≤ #(Rj ω₀ u)
    · have hemp : Rj ω₀ u \ univ.biUnion (fun w : X => (BR 8000 ω₀ w).biUnion id) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun z hz => by
          rcases Finset.mem_sdiff.mp hz with ⟨hzR, hznB⟩
          obtain ⟨v, hv, hzv⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hzR).1).2
          obtain ⟨Y, hY, hzY⟩ := Finset.mem_biUnion.mp ((hC_props v hv).2.2.2.2.1.symm ▸ hzv)
          exact hznB (Finset.mem_biUnion.mpr ⟨⟨v, hv⟩, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨Y, Finset.mem_filter.mpr ⟨hY, z, hzY, u, h8000, hzR⟩, hzY⟩⟩)
      rw [hemp, Finset.card_empty]; decide
    · exact lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset) (Nat.lt_of_not_ge h8000)
  · -- Post-Round-1A sparse witnesses at `u ∉ D`:
    change u ∉ C.biUnion clK at hu
    rw [hD_eq] at hu
    dsimp only
    have hND_sdiff : N u \ D ⊆ N u \ C.biUnion clK := by rw [hD_eq]
    have hND_inter : N u ∩ D ⊆ N u ∩ C.biUnion clK := by rw [hD_eq]
    have hNDW_sub : (N u ∩ D) \ Wv ⊆ (N u ∩ C.biUnion clK) \ Wv := by rw [hD_eq]
    let u₀ : U₀ := ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩
    have huW_eq : ∀ Y_set : Finset V,
        (∑ v ∈ cB4_C u, #(uC v Y_set ∩ W v)) = ∑ v ∈ cB4 u, #(uC v.1 Y_set ∩ W₀ v) := fun Y_set =>
      Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).1⟩)
        (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun v hv => ⟨v.1, Finset.mem_filter.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩, Subtype.ext rfl⟩)
        (fun v hv => by dsimp only [W]; rw [dif_pos (Finset.mem_filter.mp hv).1])
    rcases hsp_dich' u hu with h1 | h2 | h3a | h3b
    · -- Branch 1:
      left
      refine h1.trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun p hp => ?_))
      have hod₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hod : p ∈ (N u \ C.biUnion clK).offDiag :=
        Finset.mem_offDiag.mpr ⟨hND_sdiff (Finset.mem_offDiag.mp hod₀).1,
          hND_sdiff (Finset.mem_offDiag.mp hod₀).2.1, (Finset.mem_offDiag.mp hod₀).2.2⟩
      have hna := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      obtain ⟨Γ, hΓ_c, hΓ_g⟩ := hE_sp1_0_good u₀ ⟨p, hp⟩ ω₀ (hω₀ (Sum.inr (Sum.inl ⟨u₀, ⟨p, hp⟩, ⟨0, by decide⟩⟩)))
      have huW := hE_sp1_NY u₀ ⟨p, hp⟩ ω₀
        (hω₀ (Sum.inr (Sum.inl ⟨u₀, ⟨p, hp⟩, ⟨1, by decide⟩⟩)))
        (hω₀ (Sum.inr (Sum.inl ⟨u₀, ⟨p, hp⟩, ⟨2, by decide⟩⟩)))
      exact Finset.mem_filter.mpr ⟨hod, hna, ⟨Γ, hΓ_c, fun γ hγ => ⟨trivial, hGC_iff u {p.1, p.2} γ (hΓ_g γ hγ)⟩⟩,
        by rw [huW_eq]; exact huW⟩
    · -- Branch 2 (subtracting `((A u ∩ BR_verts).image cvX)` from `Γ₀`):
      right; left
      let Bv := univ.biUnion fun w : X => (BR 8000 ω₀ w).biUnion id
      have hAB_95 : #(N u ∩ D ∩ Bv) * 10 ^ 95 ≤ d :=
        hE_sp0_0_good u₀ ω₀ (hω₀ (Sum.inl (Sum.inr (u₀, false))))
      refine h2.trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun y hy => ?_))
      obtain ⟨Γ₀, hΓ₀_c, hΓ₀_g⟩ := hE_sp2_0_good u₀ ⟨y, hy⟩ ω₀ (hω₀ (Sum.inr (Sum.inr ⟨u₀, ⟨y, hy⟩, ⟨0, by decide⟩⟩)))
      have huW := hE_sp2_NY u₀ ⟨y, hy⟩ ω₀
        (hω₀ (Sum.inr (Sum.inr ⟨u₀, ⟨y, hy⟩, ⟨1, by decide⟩⟩)))
        (hω₀ (Sum.inr (Sum.inr ⟨u₀, ⟨y, hy⟩, ⟨2, by decide⟩⟩)))
      let BadC := (N u ∩ D ∩ Bv).image (cvX ω₀)
      have hBC_95 : #BadC * 10 ^ 95 ≤ d := (Nat.mul_le_mul_right _ Finset.card_image_le).trans hAB_95
      let Γ := Γ₀ \ BadC
      have hΓ_c : d < #Γ * (7 * 10 ^ 42) := by
        have hs := Finset.card_sdiff_add_card_inter Γ₀ BadC
        have hi : #(Γ₀ ∩ BadC) ≤ #BadC := Finset.card_le_card Finset.inter_subset_right
        have h1 : 7 * 10 ^ 52 * d < #Γ₀ * (42 * 10 ^ 94) := by
          calc 7 * 10 ^ 52 * d < 7 * 10 ^ 52 * (#Γ₀ * (6 * 10 ^ 42)) :=
                Nat.mul_lt_mul_of_pos_left hΓ₀_c (by positivity)
            _ = #Γ₀ * (42 * 10 ^ 94) := by ring
        have h2 : #BadC * (42 * 10 ^ 94) ≤ 5 * d := by
          have : #BadC * (42 * 10 ^ 94) * 10 ≤ (5 * d) * 10 := by
            calc #BadC * (42 * 10 ^ 94) * 10 = 42 * (#BadC * 10 ^ 95) := by ring
              _ ≤ 42 * d := Nat.mul_le_mul_left 42 hBC_95
              _ ≤ (5 * d) * 10 := by omega
          exact Nat.le_of_mul_le_mul_right this (by positivity)
        have h3 : 6 * 10 ^ 52 * d < #Γ * (42 * 10 ^ 94) := by nlinarith only [hs, hi, h1, h2, hd95]
        have h4 : d * (6 * 10 ^ 52) < (#Γ * (7 * 10 ^ 42)) * (6 * 10 ^ 52) := by
          calc d * (6 * 10 ^ 52) = 6 * 10 ^ 52 * d := mul_comm _ _
            _ < #Γ * (42 * 10 ^ 94) := h3
            _ = (#Γ * (7 * 10 ^ 42)) * (6 * 10 ^ 52) := by ring
        exact lt_of_mul_lt_mul_right h4 (Nat.zero_le _)
      refine Finset.mem_filter.mpr ⟨hND_sdiff (Finset.mem_filter.mp hy).1, ⟨Γ, hΓ_c, fun γ hγ => ?_⟩,
        by rw [huW_eq]; exact huW⟩
      rcases Finset.mem_sdiff.mp hγ with ⟨hγ₀, hγnB⟩
      obtain ⟨⟨x, hxAQ, hxc⟩, hgc⟩ := hΓ₀_g γ hγ₀
      rcases Finset.mem_sdiff.mp hxAQ with ⟨hxA, hxnQ⟩
      have hx_nWv : x ∉ Wv := by
        rw [hWv_eq]; intro hmW
        obtain ⟨w, Y, hYW, hzY⟩ := by simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq] using hmW
        rcases Finset.mem_union.mp hYW with hYQ | hYB
        · exact hxnQ (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, Finset.mem_biUnion.mpr ⟨Y, hYQ, hzY⟩⟩)
        · exact hγnB (Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr ⟨hxA,
            Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, Finset.mem_biUnion.mpr ⟨Y, hYB, hzY⟩⟩⟩, hxc⟩)
      exact ⟨⟨x, Finset.mem_sdiff.mpr ⟨hND_inter hxA, hx_nWv⟩, (hcv_on_D x (Finset.mem_inter.mp hxA).2).trans hxc⟩,
        hGC_iff u {y} γ hgc⟩
    · -- Branch 3a & 3b (re-pairing `(S₁, T₁)` inside `A u \ Wv`):
      right; right
      have h3 : Br3 u := Or.inl h3a
      let Bv := univ.biUnion fun w : X => (BR 8000 ω₀ w).biUnion id
      have hAB_95 : #(N u ∩ D ∩ Bv) * 10 ^ 95 ≤ d :=
        hE_sp0_0_good u₀ ω₀ (hω₀ (Sum.inl (Sum.inr (u₀, false))))
      obtain ⟨S₁, T₁, hST_AQ, hdisj_ST, hS₁_c, hpart⟩ :=
        hE_sp0_1_good u₀ h3 ω₀ (hω₀ (Sum.inl (Sum.inr (u₀, true))))
      let S' := S₁ \ Bv; let T' := T₁ \ Bv
      have hST'_nW : S' ∪ T' ⊆ (N u ∩ D) \ Wv := by
        intro x hx
        have hx_nb : x ∈ (S₁ ∪ T₁) ∧ x ∉ Bv := by
          rcases Finset.mem_union.mp hx with h | h
          · exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
          · exact ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
        rcases Finset.mem_sdiff.mp (hST_AQ hx_nb.1) with ⟨hxA, hxnQ⟩
        refine Finset.mem_sdiff.mpr ⟨hxA, fun hmW => ?_⟩
        rw [hWv_eq] at hmW
        obtain ⟨w, Y, hYW, hzY⟩ := by simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq] using hmW
        rcases Finset.mem_union.mp hYW with hYQ | hYB
        · exact hxnQ (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, Finset.mem_biUnion.mpr ⟨Y, hYQ, hzY⟩⟩)
        · exact hx_nb.2 (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, Finset.mem_biUnion.mpr ⟨Y, hYB, hzY⟩⟩)
      let BadS := S'.filter fun x => ¬ ∃ z ∈ T', cvX ω₀ x = cvX ω₀ z
      have hBadS_im : BadS.image (cvX ω₀) ⊆ (N u ∩ D ∩ Bv).image (cvX ω₀) := by
        intro γ hγ; obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hγ
        rcases Finset.mem_filter.mp hxB with ⟨hxS', hnT'⟩
        obtain ⟨z, hzT₁, hxz⟩ := hpart x (Finset.mem_sdiff.mp hxS').1
        have hzBv : z ∈ Bv := by_contra fun hnB => hnT' ⟨z, Finset.mem_sdiff.mpr ⟨hzT₁, hnB⟩, hxz⟩
        have hzA : z ∈ N u ∩ D := Finset.sdiff_subset (hST_AQ (Finset.mem_union_right _ hzT₁))
        exact Finset.mem_image.mpr ⟨z, Finset.mem_inter.mpr ⟨hzA, hzBv⟩, hxz.symm⟩
      choose rep hrep_B hrep_c using fun γ : {γ // γ ∈ BadS.image (cvX ω₀)} => Finset.mem_image.mp γ.2
      let Reps := (BadS.image (cvX ω₀)).attach.image rep
      have hReps_sub : Reps ⊆ S' := fun x hx => by
        obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp (hrep_B γ)).1
      have hReps_le : #Reps ≤ #(N u ∩ D ∩ Bv) :=
        Finset.card_image_le.trans ((Finset.card_attach.trans_le (Finset.card_le_card hBadS_im)).trans Finset.card_image_le)
      have hSB_le : #(S₁ ∩ Bv) ≤ #(N u ∩ D ∩ Bv) := Finset.card_le_card fun x hx =>
        Finset.mem_inter.mpr ⟨Finset.sdiff_subset (hST_AQ (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)),
          (Finset.mem_inter.mp hx).2⟩
      have hS_cov : S₁ ⊆ (S' \ Reps) ∪ (S₁ ∩ Bv) ∪ Reps := fun x hx => by
        by_cases hxB : x ∈ Bv
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hxB⟩))
        · by_cases hxR : x ∈ Reps
          · exact Finset.mem_union_right _ hxR
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, hxB⟩, hxR⟩))
      have hS_lb : #S₁ ≤ #(S' \ Reps) + 2 * #(N u ∩ D ∩ Bv) := by
        have h1 := ((Finset.card_le_card hS_cov).trans (Finset.card_union_le _ _)).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        omega
      have hcard_new : d ≤ #(S' \ Reps) * (2 * 10 ^ 9) := by
        have hmul : d * 10 ^ 86 ≤ (#(S' \ Reps) * (2 * 10 ^ 9)) * 10 ^ 86 := by
          nlinarith only [hS₁_c, hS_lb, hAB_95, hd95]
        exact Nat.le_of_mul_le_mul_right hmul (by positivity)
      refine ⟨S' \ Reps, T' ∪ Reps,
        (Finset.union_subset (Finset.sdiff_subset.trans (Finset.subset_union_left.trans hST'_nW))
          (Finset.union_subset (Finset.subset_union_right.trans hST'_nW) (hReps_sub.trans (Finset.subset_union_left.trans hST'_nW)))).trans hNDW_sub,
        Finset.disjoint_union_right.mpr ⟨(hdisj_ST.mono Finset.sdiff_subset Finset.sdiff_subset).mono_left Finset.sdiff_subset,
          disjoint_sdiff_self_left⟩,
        hcard_new, fun x hx => ?_⟩
      have hxS' : x ∈ S' := (Finset.mem_sdiff.mp hx).1
      have hxD : x ∈ D := (Finset.mem_inter.mp (Finset.sdiff_subset (hST'_nW (Finset.mem_union_left _ hxS')))).2
      by_cases hexT : ∃ z ∈ T', cvX ω₀ x = cvX ω₀ z
      · obtain ⟨z, hzT', hxz⟩ := hexT
        have hzD : z ∈ D := (Finset.mem_inter.mp (Finset.sdiff_subset (hST'_nW (Finset.mem_union_right _ hzT')))).2
        exact ⟨z, Finset.mem_union_left _ hzT', (hcv_on_D x hxD).trans (hxz.trans (hcv_on_D z hzD).symm)⟩
      · have hxBad : x ∈ BadS := Finset.mem_filter.mpr ⟨hxS', hexT⟩
        let γ : {γ // γ ∈ BadS.image (cvX ω₀)} := ⟨cvX ω₀ x, Finset.mem_image_of_mem _ hxBad⟩
        have hr_R : rep γ ∈ Reps := Finset.mem_image_of_mem _ (Finset.mem_attach _ γ)
        have hrD : rep γ ∈ D := (Finset.mem_inter.mp (Finset.sdiff_subset (hST'_nW (Finset.mem_union_left _ (hReps_sub hr_R))))).2
        exact ⟨rep γ, Finset.mem_union_right _ hr_R,
          (hcv_on_D x hxD).trans ((hrep_c γ).symm.trans (hcv_on_D (rep γ) hrD).symm)⟩
    · -- Branch 3b (identical re-pairing):
      right; right
      have h3 : Br3 u := Or.inr h3b
      let Bv := univ.biUnion fun w : X => (BR 8000 ω₀ w).biUnion id
      have hAB_95 : #(N u ∩ D ∩ Bv) * 10 ^ 95 ≤ d :=
        hE_sp0_0_good u₀ ω₀ (hω₀ (Sum.inl (Sum.inr (u₀, false))))
      obtain ⟨S₁, T₁, hST_AQ, hdisj_ST, hS₁_c, hpart⟩ :=
        hE_sp0_1_good u₀ h3 ω₀ (hω₀ (Sum.inl (Sum.inr (u₀, true))))
      let S' := S₁ \ Bv; let T' := T₁ \ Bv
      have hST'_nW : S' ∪ T' ⊆ (N u ∩ D) \ Wv := by
        intro x hx
        have hx_nb : x ∈ (S₁ ∪ T₁) ∧ x ∉ Bv := by
          rcases Finset.mem_union.mp hx with h | h
          · exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
          · exact ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
        rcases Finset.mem_sdiff.mp (hST_AQ hx_nb.1) with ⟨hxA, hxnQ⟩
        refine Finset.mem_sdiff.mpr ⟨hxA, fun hmW => ?_⟩
        rw [hWv_eq] at hmW
        obtain ⟨w, Y, hYW, hzY⟩ := by simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq] using hmW
        rcases Finset.mem_union.mp hYW with hYQ | hYB
        · exact hxnQ (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, Finset.mem_biUnion.mpr ⟨Y, hYQ, hzY⟩⟩)
        · exact hx_nb.2 (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, Finset.mem_biUnion.mpr ⟨Y, hYB, hzY⟩⟩)
      let BadS := S'.filter fun x => ¬ ∃ z ∈ T', cvX ω₀ x = cvX ω₀ z
      have hBadS_im : BadS.image (cvX ω₀) ⊆ (N u ∩ D ∩ Bv).image (cvX ω₀) := by
        intro γ hγ; obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hγ
        rcases Finset.mem_filter.mp hxB with ⟨hxS', hnT'⟩
        obtain ⟨z, hzT₁, hxz⟩ := hpart x (Finset.mem_sdiff.mp hxS').1
        have hzBv : z ∈ Bv := by_contra fun hnB => hnT' ⟨z, Finset.mem_sdiff.mpr ⟨hzT₁, hnB⟩, hxz⟩
        have hzA : z ∈ N u ∩ D := Finset.sdiff_subset (hST_AQ (Finset.mem_union_right _ hzT₁))
        exact Finset.mem_image.mpr ⟨z, Finset.mem_inter.mpr ⟨hzA, hzBv⟩, hxz.symm⟩
      choose rep hrep_B hrep_c using fun γ : {γ // γ ∈ BadS.image (cvX ω₀)} => Finset.mem_image.mp γ.2
      let Reps := (BadS.image (cvX ω₀)).attach.image rep
      have hReps_sub : Reps ⊆ S' := fun x hx => by
        obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp (hrep_B γ)).1
      have hReps_le : #Reps ≤ #(N u ∩ D ∩ Bv) :=
        Finset.card_image_le.trans ((Finset.card_attach.trans_le (Finset.card_le_card hBadS_im)).trans Finset.card_image_le)
      have hSB_le : #(S₁ ∩ Bv) ≤ #(N u ∩ D ∩ Bv) := Finset.card_le_card fun x hx =>
        Finset.mem_inter.mpr ⟨Finset.sdiff_subset (hST_AQ (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)),
          (Finset.mem_inter.mp hx).2⟩
      have hS_cov : S₁ ⊆ (S' \ Reps) ∪ (S₁ ∩ Bv) ∪ Reps := fun x hx => by
        by_cases hxB : x ∈ Bv
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hxB⟩))
        · by_cases hxR : x ∈ Reps
          · exact Finset.mem_union_right _ hxR
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, hxB⟩, hxR⟩))
      have hS_lb : #S₁ ≤ #(S' \ Reps) + 2 * #(N u ∩ D ∩ Bv) := by
        have h1 := ((Finset.card_le_card hS_cov).trans (Finset.card_union_le _ _)).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        omega
      have hcard_new : d ≤ #(S' \ Reps) * (2 * 10 ^ 9) := by
        have hmul : d * 10 ^ 86 ≤ (#(S' \ Reps) * (2 * 10 ^ 9)) * 10 ^ 86 := by
          nlinarith only [hS₁_c, hS_lb, hAB_95, hd95]
        exact Nat.le_of_mul_le_mul_right hmul (by positivity)
      refine ⟨S' \ Reps, T' ∪ Reps,
        (Finset.union_subset (Finset.sdiff_subset.trans (Finset.subset_union_left.trans hST'_nW))
          (Finset.union_subset (Finset.subset_union_right.trans hST'_nW) (hReps_sub.trans (Finset.subset_union_left.trans hST'_nW)))).trans hNDW_sub,
        Finset.disjoint_union_right.mpr ⟨(hdisj_ST.mono Finset.sdiff_subset Finset.sdiff_subset).mono_left Finset.sdiff_subset,
          disjoint_sdiff_self_left⟩,
        hcard_new, fun x hx => ?_⟩
      have hxS' : x ∈ S' := (Finset.mem_sdiff.mp hx).1
      have hxD : x ∈ D := (Finset.mem_inter.mp (Finset.sdiff_subset (hST'_nW (Finset.mem_union_left _ hxS')))).2
      by_cases hexT : ∃ z ∈ T', cvX ω₀ x = cvX ω₀ z
      · obtain ⟨z, hzT', hxz⟩ := hexT
        have hzD : z ∈ D := (Finset.mem_inter.mp (Finset.sdiff_subset (hST'_nW (Finset.mem_union_right _ hzT')))).2
        exact ⟨z, Finset.mem_union_left _ hzT', (hcv_on_D x hxD).trans (hxz.trans (hcv_on_D z hzD).symm)⟩
      · have hxBad : x ∈ BadS := Finset.mem_filter.mpr ⟨hxS', hexT⟩
        let γ : {γ // γ ∈ BadS.image (cvX ω₀)} := ⟨cvX ω₀ x, Finset.mem_image_of_mem _ hxBad⟩
        have hr_R : rep γ ∈ Reps := Finset.mem_image_of_mem _ (Finset.mem_attach _ γ)
        have hrD : rep γ ∈ D := (Finset.mem_inter.mp (Finset.sdiff_subset (hST'_nW (Finset.mem_union_left _ (hReps_sub hr_R))))).2
        exact ⟨rep γ, Finset.mem_union_right _ hr_R,
          (hcv_on_D x hxD).trans ((hrep_c γ).symm.trans (hcv_on_D (rep γ) hrD).symm)⟩

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R2
