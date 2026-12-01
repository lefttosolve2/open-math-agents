import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7

private lemma fin7_sub_cases (u v : Fin 7) :
    (u - v = 0 ↔ u = v) ∧
    ((u - v = 1 ∨ u - v = 6) ↔ (u = v + 1 ∨ u = v - 1)) ∧
    ((u - v = 2 ∨ u - v = 5) ↔ (u = v + 2 ∨ u = v - 2)) := by
  revert u v; decide

open Classical

private lemma theta7_gt : (6635 / 2000 : ℝ) < lovaszThetaOddCycle 7 := by
  have hpi := Real.pi_pos
  have hc_lb : (17 / 20 : ℝ) < Real.cos (Real.pi / 7) := by
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (x := Real.pi / 7) (y := Real.pi / 6) (by linarith) (by linarith) (by linarith)
    have hsq : (17 / 10 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [Real.cos_pi_div_six] at hcos; linarith
  have hc_lt1 : Real.cos (Real.pi / 7) < 1 := by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  have hcub : 8 * Real.cos (Real.pi / 7) ^ 3 - 4 * Real.cos (Real.pi / 7) ^ 2 - 4 * Real.cos (Real.pi / 7) + 1 = 0 := by
    let θ := Real.pi / 7
    have h1 : Real.cos (4 * θ) = -Real.cos (3 * θ) := by rw [show 4 * θ = Real.pi - 3 * θ by dsimp [θ]; ring, Real.cos_pi_sub]
    have h4 : Real.cos (4 * θ) = 2 * (2 * Real.cos θ ^ 2 - 1) ^ 2 - 1 := by
      rw [show (4 * θ : ℝ) = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul]
    have h3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
    have hprod : (Real.cos θ + 1) * (8 * Real.cos θ ^ 3 - 4 * Real.cos θ ^ 2 - 4 * Real.cos θ + 1) = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left (by linarith)
  have hc_cut : (1327 / 1473 : ℝ) < Real.cos (Real.pi / 7) := by
    by_contra! hle
    have hdiff : (8 * (1327 / 1473 : ℝ) ^ 3 - 4 * (1327 / 1473) ^ 2 - 4 * (1327 / 1473) + 1) - (8 * Real.cos (Real.pi / 7) ^ 3 - 4 * Real.cos (Real.pi / 7) ^ 2 - 4 * Real.cos (Real.pi / 7) + 1) = (1327 / 1473 - Real.cos (Real.pi / 7)) * (8 * ((1327 / 1473) ^ 2 + (1327 / 1473) * Real.cos (Real.pi / 7) + Real.cos (Real.pi / 7) ^ 2) - 4 * (1327 / 1473 + Real.cos (Real.pi / 7)) - 4) := by ring
    have hpos : 0 < 8 * ((1327 / 1473 : ℝ) ^ 2 + (1327 / 1473) * Real.cos (Real.pi / 7) + Real.cos (Real.pi / 7) ^ 2) - 4 * (1327 / 1473 + Real.cos (Real.pi / 7)) - 4 := by nlinarith
    have hev : (8 * (1327 / 1473 : ℝ) ^ 3 - 4 * (1327 / 1473) ^ 2 - 4 * (1327 / 1473) + 1) < 0 := by norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) hpos.le]
  unfold lovaszThetaOddCycle; rw [lt_div_iff₀ (by linarith)]; push_cast; linarith

def H1 : Prop :=
  let c:=Real.cos (Real.pi/7);let β:=1/(2*c);let z:=1+2*β;let W(n:ℕ):=Fin n→Fin 7;let q{n}(a y:W n):=∀ i,a i=y i∨a i=y i+1∨a i=y i-1;let K(s:ℝ){n}(x a:W n):=∏ i,if a i=x i then 1-2*s else if a i=x i+1∨a i=x i-1 then s else 0;let μ{n}(F:Finset (Fin n))(a y:W n):=if ∀ i∈F,y i=a i then K (1-β) a y/(2*β-1)^F.card else 0;let Φ(d:Fin 7):ℝ:=if d=0 then z else if d=1∨d=6 then 2*β else if d=2∨d=5 then 2*β-1 else 0;let Ψ(x y w:Fin 7):ℝ:=let m:=#{a:Fin 7|(x=a∨x=a+1∨x=a-1)∧(y=a∨y=a+1∨y=a-1)∧(w=a∨w=a+1∨w=a-1)};if m=3 then z else if m=2 then 2*β else if m=1 then 2*β-1 else 0;∀ (n:ℕ)(F:Finset (Fin n))(x₀:W n)(S:Finset (W n)),(strongPow (cycleGraph 7) n).IsIndepSet (S:Set _)→(∀ u∈S,∀ i∈F,x₀ i=u i)→let C a y:=#{u∈S|q a u∧q u y};let O a:=∑ y,μ F a y*(C a y-1:ℕ);let P2 a:=∑ y,μ F a y*(C a y).choose 2;let P3 a:=∑ y,μ F a y*(C a y).choose 3;(∀ a y,C a y≤2^(n-F.card-#{i∉F|y i≠a i}))∧(∑ u∈S,∑ v∈S,∏ i,if i∈F then 1 else Φ (u i-v i))≤(8*β-2)^(n-F.card)*(S.card:ℝ)∧(∀ a,P2 a-P3 a≤O a∧O a≤P2 a)∧(6*∑ a,(if ∀ i∈F,a i=x₀ i then P3 a else 0)=∑ u∈S,∑ v∈S.erase u,∑ w∈(S.erase u).erase v,∏ i,if i∈F then 1 else Ψ (u i) (v i) (w i))∧∑ a,(if ∀ i∈F,a i=x₀ i then P2 a else 0)≤∑ a,(if ∀ i∈F,a i=x₀ i then P3 a else 0)+z^(n-F.card)*(S.card:ℝ)

def H2 : Prop :=
  let c:=Real.cos (Real.pi/7);let θ:=lovaszThetaOddCycle 7;let β:=1/(2*c);let z:=1+2*β;∃ b,0<b∧b<θ∧∀ J:ℕ,∃ j≥J,let n:=7*j.factorial;let I:=Fin n;let V:=Fin 7;let G:=cycleGraph 7;let W:=I→V;let P:=I→Bool;let g:ℝ:=405083/405000;let s:ℝ:=3317/1000;let m:=s^n;let t:=1/(2*(1+c));let q(a y:W):=∀ i,a i=y i∨a i=y i+1∨a i=y i-1;let K(s:ℝ)(x a:W):=∏ i,if a i=x i then 1-2*s else if a i=x i+1∨a i=x i-1 then s else 0;let d(x y:W):=#{i|x i≠y i∧¬G.Adj (x i) (y i)};let h(p:P)(x y:W):=#{i|let v:V:=if p i then 2 else 3;x i-y i=v∨x i-y i= -v};let T:=fun _:I↦true;let L u v:=|(h T u v:ℝ)-(2*β-1)/z*n-(1-2*β^2)/(1+2*β^2)*#{i|u i=v i}|<(n:ℝ)/90
∀ D:Finset W,(strongPow G n).IsIndepSet (D:Set _)→(∀ x∈D,(∀ s,#{i|x i=s}=j.factorial)∧∑ i,x i=0∧∀ y∈D,x≠y→n/(Nat.log2 n+1)≤d x y)→
(∀ x∈D,∀ F:Finset I,let k:=F.card;k≤2+n/100000→let S:=D.filter fun y↦∀ i∈F,x i=y i;let μ a z:=if ∀ i∈F,z i=a i then K (1-β) a z/(2*β-1)^k else 0;let C a z:=#{u∈S|q a u∧q u z};let O a:=∑ z,μ a z*(C a z-1:ℕ);(∀ a z,C a z≤2^(n-k-#{i∉F|z i≠a i}))∧(∑ u∈S,∑ v∈S,∏ i,if i∈F then 1 else if u i=v i then z else if u i=v i+1∨u i=v i-1 then 2*β else if u i=v i+2∨u i=v i-2 then 2*β-1 else 0)≤(8*β-2)^(n-k)*S.card∧(∀ a,let B:=∑ z,μ a z*(C a z).choose 2;B-∑ z,μ a z*(C a z).choose 3≤O a∧O a≤B)∧⌊m⌋₊<S.card∧2^(n/2000)<#{y∈S|d x y≤n/200}∧(∀ p,∀ q∈[(7,101),(21,2000),(25,8000),(27,40000)],2^(n/q.2)<#{y∈S|h p x y=0∧d x y≤n/q.1})∧(∀ A:Finset (W×P),A.card≤2^(n/200)→S.card≤2*#{y∈S|∀ a∈A,2*n/5<d a.1 y∧4*d a.1 y<3*n∧n/8<h a.2 a.1 y∧5*h a.2 a.1 y<3*n})∧(∀ b:Bool,let s:=if b then t else 1/3;1≤2*∑ a,if m/(8*7^n)≤∑ y∈S,K s y a then K s x a else 0)∧#{u∈S|(∑ v∈S with L u v,∑ a,K t u a*K t v a)<(s/7)^n/32}*(s/θ*g)^n≤64*S.card∧(∃ e k,(31251/20000:ℝ)^n/(1024*(n+1:ℝ)^4)≤#{y∈S.erase x|h (fun _↦false) x y=0∧#{i|x i-y i=1∨x i-y i= -1}=e∧h T x y=k})∧∀ R⊆S,R.Nonempty→∃ a:W,∃ T⊆R,R.card/θ^n*g^n≤16*T.card∧(∀ y∈T,q a y∧∀ u∈T,y≠u→L y u)∧(∑ y∈T,let k:=#{i|a i≠y i};2^(n-k)*∑ l∈range (k/27+1),k.choose l)≤2^n)→
((6635/2000+255*θ)/256)^n≤D.card→D.card≤b^n

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2; rcases h2 with ⟨b₀, hb0p, hb0t, hj⟩
  let θ := lovaszThetaOddCycle 7; let L := ((6635 / 2000 + 255 * θ) / 256 : ℝ)
  have hθ : (6635 / 2000 : ℝ) < θ := theta7_gt
  have hLθ : L < θ := by dsimp [L]; linarith
  have hL0 : 0 < L := by dsimp [L]; linarith
  refine ⟨max b₀ L, lt_of_lt_of_le hb0p (le_max_left _ _), max_lt hb0t hLθ, fun J => ?_⟩
  rcases hj J with ⟨j, hjJ, hD⟩; refine ⟨j, hjJ, fun D hInd hBal hFib _ => ?_⟩
  rcases le_or_gt (L ^ (7 * j.factorial)) (D.card : ℝ) with hge | hlt
  · refine (hD D hInd hBal ?_ hge).trans (pow_le_pow_left₀ hb0p.le (le_max_left _ _) _)
    intro x hx F; dsimp only; intro hF
    rcases hFib x hx F hF with ⟨_, hO_le_P2, _, hM, h2k, hHP, hA, hK, hL, hE, hR⟩
    let S := D.filter fun y => ∀ i ∈ F, x i = y i
    have hS1 := h1 (7 * j.factorial) F x S (hInd.mono (Finset.filter_subset _ _)) fun y hy => (Finset.mem_filter.mp hy).2
    dsimp only at hS1 ⊢
    refine ⟨hS1.1, ?_, fun a => ⟨(hS1.2.2.1 a).1, hO_le_P2 a⟩, hM, h2k, hHP, hA, hK, hL, hE, hR⟩
    simpa only [fin7_sub_cases] using hS1.2.1
  · exact hlt.le.trans (pow_le_pow_left₀ hL0.le (le_max_right _ _) _)
end OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
