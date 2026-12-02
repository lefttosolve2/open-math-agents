import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Acelogic
namespace OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical
open scoped BigOperators

/-- Frozen-fiber local-blocker and axial-pair Lovász coverage inequality for any
strong-product independent set in C7^n via Fourier Parseval bounds. -/
def H1 : Prop :=
  let c:=Real.cos (Real.pi/7);let β:=1/(2*c);let z:=1+2*β;let t:=1/(2*(1+c))
  ∀ n (S B:Finset (Fin n→Fin 7)) (F:Finset (Fin n)) (x:Fin n→Fin 7)
    (M:(Fin n→Fin 7)→Finset (Fin n→Fin 7)),
  (strongPow (cycleGraph 7) n).IsIndepSet (S:Set _)→
  (∀ y∈S,∀ i∈F,x i=y i)→
  (∀ a∈B,(∀ i∈F,a i=x i)∧M a⊆S∧∀ y∈S,(∀ i,a i=y i∨a i=y i+1∨a i=y i-1)→y∈M a)→
  ∑ a∈B,(z^n*∑ u∈M a,∏ i,((if a i=u i then 1-2*t else 0)+(if a i=u i+1 then t else 0)+(if a i=u i-1 then t else 0))-1)^2 ≤
  (7:ℝ)^(n-F.card)-z^(n-F.card)*(S.card:ℝ)

/-- Near the next midpoint each occupied fiber satisfies the frozen-fiber
local-blocker coverage variance bound together with the simultaneous weighted projected bounds. -/
def H2 : Prop :=
  let c:=Real.cos (Real.pi/7);let θ:=lovaszThetaOddCycle 7;let β:=1/(2*c);let z:=1+2*β;∃ b,0<b∧b<θ∧∀ J:ℕ,∃ j≥J,let n:=7*j.factorial;let I:=Fin n;let V:=Fin 7;let G:=cycleGraph 7;let W:=I→V;let P:=I→Bool;let g:ℝ:=405083/405000;let s:ℝ:=3317/1000;let m:=s^n;let t:=1/(2*(1+c));let q(a y:W):=∀ i,a i=y i∨a i=y i+1∨a i=y i-1;let K(s:ℝ)(x a:W):=∏ i,((if a i=x i then 1-2*s else 0)+(if a i=x i+1 then s else 0)+(if a i=x i-1 then s else 0));let d(x y:W):=#{i|x i≠y i∧¬G.Adj (x i) (y i)};let h(p:P)(x y:W):=#{i|let v:V:=if p i then 2 else 3;x i-y i=v∨x i-y i= -v};let L(u v:W):=|(h (fun _↦true) u v:ℝ)-(2*β-1)/z*n-(1-2*β^2)/(1+2*β^2)*#{i|u i=v i}|<(n:ℝ)/90
  ∀ D:Finset W,(strongPow G n).IsIndepSet (D:Set _)→(∀ x∈D,∀ s,#{i|x i=s}=j.factorial)→(∀ x∈D,∑ i,x i=0)→(∀ x∈D,∀ y∈D,x≠y→n/(Nat.log2 n+1)≤d x y)→
  (∀ x∈D,∀ F:Finset I,F.card≤2+n/100000→let S:=D.filter fun y↦∀ i∈F,x i=y i;(∀(B:Finset W)(M:W→Finset W),(∀ a∈B,(∀ i∈F,a i=x i)∧M a⊆S∧∀ y∈S,q a y→y∈M a)→∑ a∈B,(z^n*∑ u∈M a,K t u a-1)^2≤(7:ℝ)^(n-F.card)-z^(n-F.card)*(S.card:ℝ))∧(∀ r (f:Fin r→I)(w:S→ℝ),(∀ u,0≤w u)→(∑ u,w u)^2≤((strongPow G r).indepNum:ℝ)*∑ u,∑ v,if ∀ i,let a:=u.1 (f i);let b:=v.1 (f i);a=b∨G.Adj a b then w u*w v else 0)∧⌊m⌋₊<S.card∧2^(n/2000)<#{y∈S|d x y≤n/200}∧(∀ p,∀ q∈[(7,101),(21,2000),(25,8000),(27,40000)],2^(n/q.2)<#{y∈S|h p x y=0∧d x y≤n/q.1})∧(∀ A:Finset (W×P),A.card≤2^(n/200)→S.card≤2*#{y∈S|∀ a∈A,(2*n/5<d a.1 y∧4*d a.1 y<3*n)∧(n/8<h a.2 a.1 y∧5*h a.2 a.1 y<3*n)})∧(∀ b:Bool,let s:=if b then t else 1/3;1≤2*∑ a,if m/(8*7^n)≤∑ y∈S,K s y a then K s x a else 0)∧(#{u∈S|(∑ v∈S with L u v,∑ a,K t u a*K t v a)<(3317/7000:ℝ)^n/32}:ℝ)*(s/θ*g)^n≤64*S.card∧(∃ e k,(156255/100000:ℝ)^n/(1024*((n:ℝ)+1)^4)≤#{y∈S.erase x|h (fun _↦false) x y=0∧#{i|x i-y i=1∨x i-y i= -1}=e∧h (fun _↦true) x y=k})∧∀ R⊆S,R.Nonempty→∃ a:W,∃ T⊆R,(R.card:ℝ)/θ^n*g^n≤16*T.card∧(∀ y∈T,q a y)∧(∀ u∈T,∀ v∈T,u≠v→L u v)∧let k(y:W):=#{i|a i≠y i};∑ y∈T,2^(n-k y)*∑ l∈range (k y/27+1),(k y).choose l≤2^n)→
  ((6635/2000+63*θ)/64)^n≤D.card→(D.card:ℝ)≤b^n

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro cover
  rintro ⟨b,hb,hθ,bound⟩
  let c := (6635/2000+63*lovaszThetaOddCycle 7)/64
  have prior := OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1.sharper_below_theta
  have cp : 0<c := by dsimp [c]; linarith
  have ct : c<lovaszThetaOddCycle 7 := by dsimp [c]; linarith
  refine ⟨max b c,hb.trans_le (le_max_left _ _),max_lt hθ ct,fun J => ?_⟩
  obtain ⟨j,hj,H⟩ := bound J
  refine ⟨j,hj,?_⟩
  dsimp only at H ⊢
  intro D ind bal chk sep rows _
  by_cases mid : c^(7*j.factorial) ≤ D.card
  · refine le_trans (H D ind bal chk sep ?_ mid) (pow_le_pow_left₀ hb.le (le_max_left _ _) _)
    intro x hx F hf
    refine ⟨?_, (rows x hx F hf).2⟩
    intro B M hBM
    exact cover _ _ B F x M (ind.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
      (fun y hy => (Finset.mem_filter.mp hy).2) hBM
  · exact (le_of_not_ge mid).trans (pow_le_pow_left₀ cp.le (le_max_right _ _) _)
end OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
