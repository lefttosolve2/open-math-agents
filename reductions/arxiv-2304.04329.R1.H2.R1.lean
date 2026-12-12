import OMAReductions.R_arxiv_2304_04329_R1

/-!
# Unit-horizon weak existence for the cross-diffusion system

We use s = rho + mu and d = rho - mu, with spatial gradients g and b.
The sum flux is (1+s/2) g - d b/2. We keep its Neumann equation exact.
The difference flux is (1-s/2) b + d g/2 plus a vector residual q. The
iteration eliminates q while controlling all products in the two fluxes.

The four independent statements capture the following parts of the argument.

* H1 constructs compactly supported potentials. Two kinds of steps control
  the weighted residual, its distribution in state space and the L1 costs.
* H2 corrects the scalar sum equation under an exterior compactness estimate.
  The coefficient is clipped during construction. The bounds in the reduction
  guarantee that clipping is inactive on the corrected solution.
* H3 solves an auxiliary diagonal system with a finite initial residual.
  A zero-mass component leads directly to a solution.
* H4 gives parabolic estimates on bounded Lipschitz domains. These supply
  the exterior estimate and the continuous representatives needed to iterate.

The proof starts from H3 and uses H4 to obtain a state with a strict gap
on each positive-time slab. Given an error allowance, first choose a compact
region from H1, then specify the correction tolerance. Only then choose
the oscillations. This order permits uniform estimates independently of the
oscillation scale. The mixed-derivative identity preserves the difference
law. A positive-time shift, scalar correction and gluing preserve the sum law.
The two-step estimate gives summable L1 costs. Passing to a subsequence
recovers the original fields, gradients, products and entropy bound.

The final theorem uses the initial term in IsWeakSolutionFull exactly as
written. In the unit cylinder its spatial integral occurs inside the outer
space-time integral, giving the factor volume.real Omega in the initial data.
No uniqueness, separate pointwise normal derivatives or entropy dissipation
are required. See upstream PR #230373 for the original statement and its attribution.
-/

namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open OMA.S_arxiv_2304_04329 MeasureTheory Set Filter Topology
open scoped ContDiff

def H1 : Prop :=
 ∀ N (Ω:Set (E (N+1))), IsBoundedLipschitzDomain Ω →
 let X:=E (N+1)×ℝ
 let Y:=spaceTime Ω 1
 let F:=X→Fin (N+1)→ℝ
 let D:=fun a:F=>fun y=>∑ i,partialX (a · i) y i
 let T:=fun a:F=>fun y i=>partialT (a · i) y
 let J:=fun (s l:ℝ)=>(1+1/s)*l
 let B:=fun (s d l:ℝ)=>min 1 (max 0 (20*|d/s-1/2|-1))*J s l
 let M:=fun (s d g b:ℝ)=>(1+s/2)*g-d*b/2
 let R:=fun (s d g b:ℝ)=>![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
 let H:=fun x:ℝ=>|x/2*Real.log (x/2)|
 ∀ (s d:X→ℝ) (g b:F) (q:X→E (N+1)),
 (∀ y∈Y,|d y|<s y) → ContinuousOn (fun y=>(g y,b y,q y)) Y →
 (∀ K,IsCompact K→K⊆Y→∃ C:ℝ,∀ y∈K,∀ z∈K,
 |s y-s z|+|d y-d z|≤C*(dist y.1 z.1+Real.sqrt |y.2-z.2|)) →
 IntegrableOn (fun y=>J (s y) ‖q y‖) Y →
 (∀ i,IntegrableOn (fun y=>(g y i,b y i)) Y)→
 ∀ (ε:ℝ) (l:Bool),0<ε→∃ (K:Set X) (C δ:ℝ),IsCompact K∧K⊆Y∧0<δ∧
 ∀ r:ℝ,0<r→∃ (a:F) (f:ℝ→F) (A:ℝ) (W:Set X),
 W⊆K∧MeasurableSet W∧1≤A∧A^(2*(N+3))*volume.real W≤r∧
 ContDiff ℝ ∞ a∧ContDiff ℝ ∞ (Function.uncurry f)∧
 (∀ y∉K,a y=0∧∀ k,f k y=0)∧
 let h:=fun k y=>k+D (f k) y
 let e:=d+D a
 let c:=b+partialX (D a)
 (∀ y k,|deriv (h · y) k-1|≤1/2)∧
 (∀ y∈K,y∉W→|h 0 y|+|D a y|≤r)∧
 (∀ y∈K,∀ k,|k|≤δ→
 let u:=s y+h k y
 |e y|+δ≤u∧u≤C∧∀ i,
 |T (f k) y i+M (s y) (d y) (g y i) (b y i)-
 M u (e y) (g y i+partialX (h k) y i) (c y i)|≤C*(|k|+r+W.indicator (fun _=>A) y))∧
 let u:=s+h 0
 let v:=g+partialX (h 0)
 let p:=fun y=>WithLp.toLp 2 (fun i=>q y i+T a y i+
 M (-s y) (-d y) (b y i) (g y i)-M (-u y) (-e y) (c y i) (v y i))
 (∀ t,∀ j:ℝ,|j|=1→(∫ x in {x|(x,t)∈K},|H (u (x,t)+j*e (x,t))-H (s (x,t)+j*d (x,t))|)≤ε)∧
 (∀ z:X→ℝ,∀ m,Measurable z→(∀ y,|z y|≤ m)→m≤δ→∀ i,
 (∫ y in K,|partialX (h (z y)) y i-partialX (h 0) y i|)≤C*(m+r))∧
 (∫ y in Y,J (u y) ‖p y‖)≤(∫ y in Y,J (s y) ‖q y‖)+ε-
 (if l then 0 else 10^(-16:ℤ)*(∫ y in Y,‖q y‖-B (s y) (d y) ‖q y‖))∧
 (l=true→|(∫ y in Y,‖p y‖)-(∫ y in Y,‖q y‖)|+(∫ y in Y,B (u y) (e y) ‖p y‖)≤ε)∧
 ∀ i,(∫ y in K,‖R (u y) (e y) (v y i) (c y i)-R (s y) (d y) (g y i) (b y i)‖)≤
 ε+if l then 0 else 64*(∫ y in Y,‖q y‖)

def H2 : Prop :=
 ∀ N (Ω:Set (E (N+1))) (T C δ:ℝ),IsBoundedLipschitzDomain Ω→0<T→0<δ→
 let X:=E (N+1)×ℝ
 let Y:=spaceTime Ω T
 let B:=closure Ω ×ˢ Icc 0 T
 let F:=X→Fin (N+1)→ℝ
 let μ:=volume.restrict Y
 let M:=fun (s d g b:ℝ)=>(1+max 0 (min (s/2) (C/2)))*g-d*b/2
 let D:=fun a:F=>fun y=>∑ i,partialX (a · i) y i
 let G:=fun (s:X→ℝ) (g:F)=>MemLp s 2 μ∧(∀ i,MemLp (g · i) 2 μ)∧
  ∃ f:ℕ→X→ℝ,(∀ j,ContDiff ℝ 1 (f j))∧
  Tendsto (fun j=>∫ y in Y,(f j y-s y)^2) atTop (𝓝 0)∧
  ∀ i,Tendsto (fun j=>∫ y in Y,(partialX (f j) y i-g y i)^2) atTop (𝓝 0)
 ∀ s d g b,G s g→G d b→ ContinuousOn s B→ ContinuousOn d B→ ContinuousOn g Y→
 (∀ y∈Y,|d y|+δ≤ s y∧s y+δ≤C)→
 let P:=fun (u e:X→ℝ) (v c:F)=>∀ f:X→ℝ,ContDiff ℝ 1 f→(∀ x∈Ω,f (x,T)=0)→
  (∫ y in Y,u y*partialT f y)=(∫ y in Y,∑ i,M (u y) (e y) (v y i) (c y i)*partialX f y i)-(∫ x in Ω,s (x,0)*f (x,0))
 P s d g b→∀ K,IsCompact K→K⊆Y→
 (∃ L,IsCompact L∧L⊆Y∧∃ τ∈Ioo (0:ℝ) T,(∀ y∈K,τ≤y.2)∧∀ t:ℝ,0<t→∃ r:ℝ,0<r∧∀ u v a,G u v→ ContDiff ℝ ∞ a→
 (∀ y∉K,a y=0)→P u (d+D a) v (b+partialX (D a))→
 (∀ᵐ y ∂volume.restrict (spaceTime Ω τ),u y=s y)→
 ∃ w,ContinuousOn w B∧u=ᵐ[μ] w∧((∫ y in Y,(u y-s y)^2)≤r→∀ y∈B\L,|w y-s y|≤t))→
 ∀ ε:ℝ,0<ε→∃ r∈Ioc (0:ℝ) ε,∀ (a:F) (f:ℝ→F) A W,
 W⊆K→MeasurableSet W→1≤A→A^(2*(N+3))*volume.real W≤r→
 ContDiff ℝ ∞ a→ ContDiff ℝ ∞ (Function.uncurry f)→
 (∀ y∉K,a y=0∧∀ k,f k y=0)→
 let h:=fun k y=>k+D (f k) y
 let e:=d+D a
 let c:=b+partialX (D a)
 (∀ y k,|deriv (h · y) k-1|≤1/2)→
 (∀ y∈K,y∉W→|h 0 y|+|D a y|≤r)→
 (∀ y∈K,∀ k,|k|≤δ→let u:=s y+h k y
 |e y|+δ≤u∧u≤C∧∀ i,
 |partialT (f k · i) y+M (s y) (d y) (g y i) (b y i)-
 M u (e y) (g y i+partialX (h k) y i) (c y i)|≤C*(|k|+r+W.indicator (fun _=>A) y))→
 ∃ (z:X→ℝ) (w:F),ContinuousOn z B∧(∀ y∈Y,|z y|≤ε)∧
 (∀ i, MemLp (w · i) 2 μ∧(∫ y in Y,|w y i|)≤ε)∧
 let u:=fun y=>s y+h (z y) y
 let v:=fun y i=>g y i+partialX (h (z y)) y i+w y i
 G u v∧P u e v c∧∃ τ:ℝ,0<τ∧(∀ y∈B,y.2≤τ→u y=s y)∧
 (∀ᵐ y ∂volume.restrict (spaceTime Ω τ),v y=g y)

def H3 : Prop :=
 ∀ N (Ω:Set (E (N+1))) (a:Bool→E (N+1)→ℝ),IsBoundedLipschitzDomain Ω→
 (∀ i,HasFiniteEntropy Ω (a i))→
 let X:=E (N+1)×ℝ
 let Y:=spaceTime Ω 1
 let μ:=volume.restrict Y
 let F:=X→Fin (N+1)→ℝ
 let G:=fun (T:ℝ) (s:X→ℝ) (g:F)=>
  let Z:=spaceTime Ω T
  let ν:=volume.restrict Z
  MemLp s 2 ν∧(∀ i,MemLp (g · i) 2 ν)∧
  ∃ f:ℕ→X→ℝ,(∀ j,ContDiff ℝ 1 (f j))∧
  Tendsto (fun j=>∫ y in Z,(f j y-s y)^2) atTop (𝓝 0)∧
  ∀ i,Tendsto (fun j=>∫ y in Z,(partialX (f j) y i-g y i)^2) atTop (𝓝 0)
 let P:=fun (T:ℝ) (b:E (N+1)→ℝ) (u:X→ℝ) (v:F)=>
  ∀ f:X→ℝ,ContDiff ℝ 1 f→(∀ x∈Ω,f (x,T)=0)→
  (∫ y in spaceTime Ω T,u y*partialT f y)=(∫ y in spaceTime Ω T,∑ i,v y i*partialX f y i)-(∫ x in Ω,b x*f (x,0))
 ∃ (u:Bool→X→ℝ) (g:Bool→F),∀ i,
 let b:=fun x=>volume.real Ω*a i x
 let v:=fun y j=>(1+u (!i) y)*g i y j
 let m:=∫ x in Ω,a i x
 (∀ᵐ y ∂μ,0≤u i y)∧HasLinfL1Entropy Ω 1 (u i)∧HasWeakSpatialGrad Ω 1 (u i) (g i)∧
 (∀ j,Integrable (v · j) μ)∧(∀ j,Integrable (fun y=>u (!i) y*g i y j) μ)∧P 1 b (u i) v∧
 (m=0→∀ᵐ y ∂μ,u i y=0∧g i y=0)∧
 (∀ t∈Ioo (0:ℝ) 1,∃ δ C:ℝ,0<δ∧∀ᵐ y ∂volume.restrict (Ω ×ˢ Ioo t 1),
    0≤u i y∧u i y≤C∧(0< m→δ≤u i y))∧
 (∀ t∈Ioo (0:ℝ) 1,G (1-t) (fun y=>u i (y+(0,t))) (fun y=>g i (y+(0,t))))∧
 (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
    MemLp (fun x=>u i (x,t)) 2 (volume.restrict Ω)∧
    (∀ j,MemLp (fun y=>v (y+(0,t)) j) 2 (volume.restrict (spaceTime Ω (1-t))))∧
    P (1-t) (fun x=>u i (x,t))
     (fun y=>u i (y+(0,t))) (fun y=>v (y+(0,t))))∧
 Integrable (fun y=>(1+1/(u false y+u true y))*
  ‖WithLp.toLp 2 (fun j=>2*(u true y*g false y j-u false y*g true y j))‖) μ

def H4 : Prop :=
 ∀ N (Ω:Set (E (N+1))),IsBoundedLipschitzDomain Ω→
 let X:=E (N+1)×ℝ
 ∃ P:(X→ℝ)→X→ℝ,(∀ (u:X→ℝ) (a:ℝ) (z:X),P (fun y=>u (y+(0,a))) z=P u (z+(0,a)))∧
 (∀ (u:X→ℝ) (T:ℝ),0<T→ ContinuousOn u (closure Ω ×ˢ Icc 0 T)→∀ z∈closure Ω ×ˢ Ioc 0 T,P u z=u z)∧
 ∀ T:ℝ,0<T→
 let Y:=spaceTime Ω T
 let F:=X→Fin (N+1)→ℝ
 let B:=closure Ω ×ˢ Icc 0 T
 let μ:=volume.restrict Y
 let Q:=fun (z:X) (r:ℝ)=>(Ω∩Metric.ball z.1 r)×ˢ Ioo (z.2-r^2) z.2
 let M:=fun S (g:F) (α K R:ℝ)=>∀ z∈S,∀ r:ℝ,0<r→ r≤R→
   (∫ y in Q z r,∑ i,(g y i)^2)≤K*r^((N+1:ℝ)+2*α)
 let H:=fun S (u:X→ℝ) (α C:ℝ)=>∀ y∈S,∀ z∈S,
   |u y-u z|≤C*(dist y.1 z.1+Real.sqrt |y.2-z.2|)^α
 let L:=fun u=>∀ S,IsCompact S→S⊆Y→∃ α C:ℝ,0<α∧0<C∧H S u α C
 ∀ κ Λ α K B₀ R:ℝ,0<κ→0<α→0≤K→0≤B₀→0<R→
 let flow:=fun (u A:X→ℝ) (g G:F)=>
  MemLp u 2 μ∧(∀ i,MemLp (g · i) 2 μ∧MemLp (G · i) 2 μ)∧
  (∃ f:ℕ→X→ℝ,(∀ j,ContDiff ℝ 1 (f j))∧
  Tendsto (fun j=>∫ y in Y,(f j y-u y)^2) atTop (𝓝 0)∧
  ∀ i,Tendsto (fun j=>∫ y in Y,(partialX (f j) y i-g y i)^2) atTop (𝓝 0))∧
  AEStronglyMeasurable A μ∧(∀ᵐ y ∂μ,A y∈Icc κ Λ)∧(∫ y in Y,(u y)^2)≤B₀∧
  ∃ a:E (N+1)→ℝ,∀ f:X→ℝ,ContDiff ℝ 1 f→(∀ x∈Ω,f (x,T)=0)→
  (∫ y in Y,u y*partialT f y)=(∫ y in Y,∑ i,(A y*g y i+G y i)*partialX f y i)-(∫ x in Ω,a x*f (x,0))
 let adm:=fun S=>S⊆B∧∀ z∈S,R^2≤z.2
 (∃ β C r:ℝ,0<β∧β≤1∧0<C∧0<r∧r≤R∧
  ∀ u A g G,flow u A g G→∀ S,MeasurableSet S→adm S→M S G α K R→
  P u=ᵐ[μ.restrict S] u∧H S (P u) β C∧M S g β C r)∧
 (∀ ε:ℝ,0<ε→∃ δ:ℝ,0<δ∧∀ S,adm S→∀ u A g G v D b J,
  flow u A g G→flow v D b J→M S G α K R→M S J α K R→
  (∫ y in Y,(u y-v y)^2)≤δ→∀ z∈S,|P u z-P v z|<ε)∧
 ∀ u A g G,flow u A g G→L A→(∀ i,L (G · i))→
 (fun y i=>P (g · i) y)=ᵐ[μ] g∧(∀ i,L (P (g · i)))∧
 (ContinuousOn u Y→∀ S,IsCompact S→S⊆Y→∃ C:ℝ,0<C∧H S u 1 C)

end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Summability from the alternating residual estimates.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

/- Two operations decrease the weighted error, with a summable budget for all
the physical quantities. This argument needs no uniform separation from zero. -/
theorem telescoping_control {J e η : ℕ → ℝ} {γ : ℝ} (hg : 0 < γ)
    (hj : ∀ n, 0 ≤ J n) (he : ∀ n, 0 ≤ e n) (hη : ∀ n, 0 ≤ η n)
    (hs : Summable η) (h : ∀ n, J (n+1) ≤ J n - γ*e n + η n) : Summable e := by
  refine summable_of_sum_range_le (c := (J 0 + ∑' k, η k)/γ) he ?_
  intro n
  rw [le_div_iff₀ hg,mul_comm,Finset.mul_sum]
  have hn : (∑ k ∈ Finset.range n, γ*e k) ≤
      ∑ k ∈ Finset.range n, (J k - J (k+1) + η k) := by
    exact Finset.sum_le_sum (fun k _ => by linarith [h k])
  rw [Finset.sum_add_distrib,Finset.sum_range_sub' J] at hn
  exact hn.trans (add_le_add (sub_le_self _ (hj n)) (hs.sum_le_tsum _ fun i _ => hη i))

lemma cumulative_bound {S η : ℕ → ℝ} (hη : ∀ n, 0 ≤ η n)
    (hs : Summable η) (h : ∀ n, S (n+1) ≤ S n + η n) (n : ℕ) :
    S n ≤ S 0 + ∑' j, η j := by
  have hn : (∑ k ∈ Finset.range n, (S (k+1)-S k)) ≤
      ∑ k ∈ Finset.range n, η k := Finset.sum_le_sum fun k _ => by linarith [h k]
  rw [Finset.sum_range_sub S] at hn
  exact (sub_le_iff_le_add'.mp (hn.trans (hs.sum_le_tsum _ fun i _ => hη i)))


lemma orbit_bounds {U : Type} (J L B E : U → ℝ) (D : U → U → ℝ → Prop)
    (x₀ : U) (hj : ∀ x, 0 ≤ J x) (hl : ∀ x, 0 ≤ L x)
    (chain : ∀ x y z a b c, D x y a → D y z b → a+b ≤ c → D x z c)
    (fast : ∀ x ε, 0 < ε → ∃ y, E y ≤ E x + ε ∧ J y ≤ J x + ε ∧
      |L y-L x| ≤ ε ∧ B y ≤ ε ∧ D x y ε)
    (central : ∀ x ε, 0 < ε → ∃ y, E y ≤ E x + ε ∧
      J y ≤ J x + ε - 10^(-16:ℤ)*(L x-B x) ∧ D x y (64*L x + ε)) :
    ∃ (x : ℕ → U) (d : ℕ → ℝ) (M : ℝ), Summable (fun n => L (x n)) ∧
      Summable d ∧ ∀ n, E (x n) ≤ M ∧ D (x n) (x (n+1)) (d n) := by
  let γ : ℝ := 10^(-16:ℤ)
  have hg : 0 < γ := by unfold γ; positivity
  have step (x : U) (η : ℝ) (hη : 0 < η) :
      ∃ v, J v ≤ J x - γ*L x + η ∧ E v ≤ E x + η ∧ D x v (64*L x + η) := by
    let ε := η / (66+2*γ)
    have hε : 0 < ε := by unfold ε; positivity
    have hpaid : ε*(66+2*γ) = η := div_mul_cancel₀ _ (by positivity)
    obtain ⟨u,hB,hJ,hL,hD,hx⟩ := fast x ε hε
    obtain ⟨v,hF,hJ',hy⟩ := central u ε hε
    change J v ≤ J u + ε - γ*(L u-B u) at hJ'
    have g := mul_le_mul_of_nonneg_left (abs_le.mp hL).1 hg.le
    have g' := mul_le_mul_of_nonneg_left hD hg.le
    have h2 := mul_nonneg hε.le hg.le
    refine ⟨v,?_,?_,chain _ _ _ _ _ _ hx hy ?_⟩
    · linarith only [g,g',hε,hpaid,hJ,hJ']
    · linarith only [hB,hF,hpaid,hε,h2]
    · linarith only [hpaid,h2,(abs_le.mp hL).2]
  let η : ℕ → ℝ := fun n => (1/2:ℝ)^n
  have hη (n) : 0 < η n := by unfold η; positivity
  have hη' (n) : 0 ≤ η n := (hη n).le
  have hs : Summable η := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  choose g hg' using (fun (n : ℕ) (u : U) => step u (η n) (hη n))
  let x : ℕ → U := Nat.rec x₀ g
  have hJ (n) : J (x (n+1)) ≤ J (x n) - γ*L (x n) + η n := (hg' n (x n)).1
  have hE (n) : E (x (n+1)) ≤ E (x n) + η n := (hg' n (x n)).2.1
  have hsum : Summable (fun n => L (x n)) :=
    telescoping_control (J := fun n => J (x n)) hg (fun n => hj _) (fun n => hl _) hη' hs hJ
  refine ⟨x,(fun n => 64*L (x n)+η n),E (x 0)+∑' j, η j,hsum,(hsum.mul_left 64).add hs,?_⟩
  intro n
  exact ⟨cumulative_bound (S := fun j => E (x j)) hη' hs hE n,(hg' n (x n)).2.2⟩

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Test-function bounds and convergence estimates.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

/- Compactness and passage to the weak identities. -/
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- A real-valued form of the Fatou estimate used on almost every time slice. -/
theorem fatou_norm_real {f : ℕ → X → ℝ} {u : X → ℝ} {C : ℝ}
    (hi : ∀ j, Integrable (f j) μ)
    (hb : ∀ j, (∫ x, ‖f j x‖ ∂μ) ≤ C)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (u x))) :
    Integrable u μ ∧ (∫ x, ‖u x‖ ∂μ) ≤ C := by
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => (hi j).aestronglyMeasurable) hl
  have bound : (∫⁻ x, ‖u x‖ₑ ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ x, liminf (fun j => ‖f j x‖ₑ) atTop ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hl] with x hx
        exact hx.enorm.liminf_eq.symm
      _ ≤ liminf (fun j => ∫⁻ x, ‖f j x‖ₑ ∂μ) atTop :=
        lintegral_liminf_le' (fun i => (hi i).aestronglyMeasurable.enorm)
      _ ≤ _ := by
        refine liminf_le_of_frequently_le ?_
        apply Eventually.frequently
        filter_upwards with j
        rw [← ofReal_integral_norm_eq_lintegral_enorm (hi j)]
        exact ENNReal.ofReal_le_ofReal (hb j)
  have hu : Integrable u μ := ⟨hm,lt_of_le_of_lt bound ENNReal.ofReal_lt_top⟩
  refine ⟨hu,?_⟩
  have hC : 0 ≤ C := le_trans (integral_nonneg fun _ => norm_nonneg _) (hb 0)
  rw [← ofReal_integral_norm_eq_lintegral_enorm hu] at bound
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp bound

/-- A summable stream of L¹ errors is a.e. absolutely summable and has
one integrable majorant for the whole series of absolute values. -/
theorem absolute_series {f : ℕ → X → ℝ}
    (hi : ∀ j, Integrable (f j) μ)
    (hs : Summable (fun j => ∫ x, ‖f j x‖ ∂μ)) :
    (∀ᵐ x ∂μ, Summable (fun j => ‖f j x‖)) ∧
      Integrable (fun x => ∑' j, ‖f j x‖) μ := by
  have hn (i : ℕ) : 0 ≤ (∫ x, ‖f i x‖ ∂μ) := integral_nonneg fun _ => norm_nonneg _
  have ht : (∑' n, eLpNorm (f n) 1 μ) ≠ ∞ := by
    simp_rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hi _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hs]
    exact ENNReal.ofReal_ne_top
  have ha : ∀ᵐ x ∂μ, Summable (fun j => ‖f j x‖) :=
    summable_norm_of_tsum_eLpNorm_ne_top le_rfl (fun j => (hi j).aestronglyMeasurable) ht
  refine ⟨ha,?_⟩
  let H := fun n x => ∑ j ∈ Finset.range n, ‖f j x‖
  have hI : ∀ n, Integrable (H n) μ := by
    intro n
    exact integrable_finsetSum _ fun j _ => (hi j).norm
  have hB (n : ℕ) : (∫ x, ‖H n x‖ ∂μ) ≤ ∑' j, (∫ x, ‖f j x‖ ∂μ) := by
    have hp (x : X) : 0 ≤ H n x := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (hp _)]
    unfold H
    rw [integral_finsetSum _ (fun i _ => (hi i).norm)]
    exact hs.sum_le_tsum _ (fun i _ => hn i)
  exact (fatou_norm_real hI hB (ha.mono fun x hx => hx.tendsto_sum_tsum_nat)).1


variable {N : ℕ} {Ω : Set (E (N+1))}
lemma test_bound (hΩ : IsBoundedLipschitzDomain Ω) {φ : (E (N+1) × ℝ) → ℝ} (hφ : Continuous φ) :
    ∃ C : ℝ, ∀ᵐ p ∂(volume.restrict (spaceTime Ω 1)), ‖φ p‖ ≤ C := by
  have hc : IsCompact (closure Ω ×ˢ Icc (0:ℝ) 1) :=
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hΩ.2.2.1.closure⟩).prod isCompact_Icc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨C,?_⟩
  have hm : MeasurableSet (spaceTime Ω 1) := hΩ.1.measurableSet.prod measurableSet_Ioo
  filter_upwards [ae_restrict_mem (μ := volume) hm] with p hp
  exact hC p ⟨subset_closure hp.1,Ioo_subset_Icc_self hp.2⟩


lemma ct_partialX {φ : (E (N+1) × ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (i : Fin (N+1)) :
    Continuous (fun p => partialX φ p i) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

lemma ct_partialT {φ : (E (N+1) × ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (partialT φ) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const


lemma unit_volume (Ω : Set (E (N+1))) : volume.real (spaceTime Ω 1) = volume.real Ω := by
  rw [Measure.real,spaceTime,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]
  simp [Measure.real]


lemma cost_chain {A : Type} [NormedAddCommGroup A] {u v w : X → A} {x y : ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ) (hw : Integrable w μ)
    (h₁ : (∫ p, ‖v p-u p‖ ∂μ) ≤ x) (h₂ : (∫ p, ‖w p-v p‖ ∂μ) ≤ y) :
    (∫ p, ‖w p-u p‖ ∂μ) ≤ x+y := by
  refine le_trans ?_ (add_le_add h₁ h₂)
  have a : Integrable (fun p => ‖v p - u p‖) μ := (hv.sub hu).norm
  have b : Integrable (fun p => ‖w p - v p‖) μ := (hw.sub hv).norm
  rw [← integral_add a b]
  apply integral_mono ((hw.sub hu).norm) (a.add b)
  intro p
  change ‖w p-u p‖ ≤ ‖v p-u p‖ + ‖w p-v p‖
  rw [add_comm]
  simpa only [sub_add_sub_cancel] using norm_add_le (w p - v p) (v p - u p)

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Closure in the topology controlling the two nonlinear fluxes.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

/- Stability of the unmodified equations under summable strong changes.
Both signs of the signed error may be treated at once. -/
set_option maxHeartbeats 3000000 in
theorem limit_system {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω)
    (a : Bool → E (N+1) → ℝ) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let C := fun U : ℕ → X → ℝ => Summable (fun j => ∫ p, ‖U (j+1) p - U j p‖ ∂μ)
    ∀ (u : ℕ → Bool → X → ℝ) (g e : ℕ → Bool → F) (M : ℝ),
    (∀ j i, ∀ᵐ p ∂μ, 0 ≤ u j i p) →
    (∀ j i, HasWeakSpatialGrad Ω 1 (u j i) (g j i)) →
    (∀ j i k, Integrable (fun p => u j i p * g j (!i) p k) μ) →
    (∀ j i k, Integrable (fun p => e j i p k) μ) →
    (∀ j i, ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      IntegrableOn (fun x => u j i (x,t) * Real.log (u j i (x,t))) Ω ∧
      (∫ x in Ω, |u j i (x,t) * Real.log (u j i (x,t))|) ≤ M) →
    (∀ j i, ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,1) = 0) →
      (∫ p in Y, u j i p * partialT φ p) =
        (∫ p in Y, ∑ k, ((g j i p k + u j i p * g j (!i) p k) + e j i p k) * partialX φ p k)
        - (∫ x in Ω, (volume.real Ω * a i x) * φ (x,0))) →
    (∀ i, C (fun j => u j i)) →
    (∀ i k, C (fun j p => g j i p k)) →
    (∀ i k, C (fun j p => u j i p * g j (!i) p k)) →
    (∀ i k, Summable (fun j => ∫ p, ‖e j i p k‖ ∂μ)) →
    ∃ r m gr gm, IsWeakSolutionFull Ω 1 (a false) (a true) r m gr gm := by
  intro X Y μ F C u g e M hp hg hip hie he hP hv hgv hpv hev
  let Passes := fun (μ : Measure X) (f : ℕ → X → ℝ) (v : X → ℝ) =>
    (∀ n, Integrable (f n) μ) ∧
    (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (v x))) ∧
    (∃ H : X → ℝ, Integrable H μ ∧ ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ H x)
  have passes_of_variation {f : ℕ → X → ℝ}
      (hi : ∀ j, Integrable (f j) μ)
      (hs : Summable (fun j => ∫ x, ‖f (j+1) x - f j x‖ ∂μ)) :
      ∃ u : X → ℝ, Passes μ f u := by
    let b := fun j x => f (j+1) x - f j x
    have ib (j : ℕ) : Integrable (b j) μ := (hi (j+1)).sub (hi j)
    obtain ⟨ha,hH⟩ := absolute_series ib hs
    let S := fun x => ∑' j, ‖b j x‖
    refine ⟨fun x => (∑' j, b j x) + f 0 x, hi, ?_, fun x => S x + ‖f 0 x‖,
      hH.add (hi 0).norm, ?_⟩
    · filter_upwards [ha] with x hx
      have h := hx.of_norm.tendsto_sum_tsum_nat.add_const (f 0 x)
      simpa only [b, Finset.sum_range_sub (fun j => f j x),sub_add_cancel] using h
    · intro n
      filter_upwards [ha] with x hx
      have hb : (∑ j ∈ Finset.range n, b j x) = f n x - f 0 x :=
        Finset.sum_range_sub (fun j => f j x) n
      calc
        ‖f n x‖ = ‖(∑ j ∈ Finset.range n, b j x) + f 0 x‖ := by rw [hb,sub_add_cancel]
        _ ≤ ‖∑ j ∈ Finset.range n, b j x‖ + ‖f 0 x‖ := norm_add_le _ _
        _ ≤ S x + ‖f 0 x‖ := by
          refine add_le_add_left ((norm_sum_le _ _).trans ?_) _
          exact hx.sum_le_tsum _ (fun _ _ => norm_nonneg _)

  have passes_to_zero {f : ℕ → X → ℝ} (hi : ∀ j, Integrable (f j) μ)
      (hs : Summable (fun j => ∫ x, ‖f j x‖ ∂μ)) :
      Passes μ f (fun _ => 0) := by
    obtain ⟨ha,hH⟩ := absolute_series hi hs
    refine ⟨hi,ha.mono fun _ hx => hx.of_norm.tendsto_atTop_zero,
      (fun x => ∑' j, ‖f j x‖),hH,?_⟩
    intro n
    filter_upwards [ha] with x hx
    exact hx.le_tsum n (fun _ _ => norm_nonneg _)

  have pass_integrable {f : ℕ → X → ℝ} {u : X → ℝ} (h : Passes μ f u) : Integrable u μ := by
    obtain ⟨H,iH,mH⟩ := h.2.2
    apply iH.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun j => (h.1 j).aestronglyMeasurable) h.2.1)
    filter_upwards [h.2.1,ae_all_iff.mpr mH] with x hx hB
    exact le_of_tendsto hx.norm (Eventually.of_forall hB)

  have pass_congr {f : ℕ → X → ℝ} {u v : X → ℝ} (h : Passes μ f u) (he : u =ᵐ[μ] v) : Passes μ f v := by
    refine ⟨h.1,?_,h.2.2⟩
    filter_upwards [h.2.1,he] with x hx he'
    exact he' ▸ hx

  have pass_changeLimit {f : ℕ → X → ℝ} {u v : X → ℝ} (h : Passes μ f u)
      (hl : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (v x))) : Passes μ f v :=
    ⟨h.1,hl,h.2.2⟩

  have pass_add {f g : ℕ → X → ℝ} {u v : X → ℝ} (h : Passes μ f u) (k : Passes μ g v) :
      Passes μ (fun n x => f n x + g n x) (fun x => u x + v x) := by
    obtain ⟨H,iH,mH⟩ := h.2.2
    obtain ⟨K,iK,mK⟩ := k.2.2
    refine ⟨fun n => (h.1 n).add (k.1 n),?_,fun x => H x + K x,iH.add iK,?_⟩
    · filter_upwards [h.2.1,k.2.1] with x hx kx
      exact hx.add kx
    · intro n
      filter_upwards [mH n,mK n] with x hx kx
      exact (norm_add_le _ _).trans (add_le_add hx kx)

  have pass_mul_test {f : ℕ → X → ℝ} {u : X → ℝ} (h : Passes μ f u) {φ : X → ℝ}
      (hm : AEStronglyMeasurable φ μ) {C : ℝ}
      (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) :
      Passes μ (fun n x => f n x * φ x) (fun x => u x * φ x) := by
    obtain ⟨H,iH,mH⟩ := h.2.2
    refine ⟨?_,?_,fun x => H x*C,iH.mul_const C,?_⟩
    · intro n
      apply (iH.mul_const C).mono' ((h.1 n).aestronglyMeasurable.mul hm)
      filter_upwards [mH n,hC] with x hx hφ
      simp only [Pi.mul_apply,norm_mul]
      exact mul_le_mul hx hφ (norm_nonneg _) ((norm_nonneg _).trans hx)
    · filter_upwards [h.2.1] with x hx
      exact hx.mul_const _
    · intro n
      filter_upwards [mH n,hC] with x hx hφ
      rw [norm_mul]
      exact mul_le_mul hx hφ (norm_nonneg _) ((norm_nonneg _).trans hx)

  have passes_finset_sum {ι : Type} {F : ι → ℕ → X → ℝ} {U : ι → X → ℝ}
      (h : ∀ i, Passes μ (F i) (U i)) (s : Finset ι) :
      Passes μ (fun n x => ∑ i ∈ s, F i n x) (fun x => ∑ i ∈ s, U i x) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨fun n => integrable_zero _ _ _, Eventually.of_forall fun x => tendsto_const_nhds,
        fun _ => 0,integrable_zero _ _ _,by simp⟩
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact pass_add (h a) ih

  have pass_integral {f : ℕ → X → ℝ} {u : X → ℝ} (h : Passes μ f u) :
      Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
    obtain ⟨H,iH,mH⟩ := h.2.2
    exact tendsto_integral_of_dominated_convergence H (fun n => (h.1 n).aestronglyMeasurable)
      iH mH h.2.1

  have pass_mul_limits {f g : ℕ → X → ℝ} {u v : X → ℝ} {g' : X → ℝ} (h : Passes μ f u) (k : Passes μ g v)
      (hp : Passes μ (fun n x => f n x * g n x) g') :
      Passes μ (fun n x => f n x * g n x) (fun x => u x * v x) := by
    apply pass_changeLimit hp
    filter_upwards [h.2.1,k.2.1] with x hx hk
    exact hx.mul hk

  let EntAt := fun (Ω : Set (E (N+1))) (u : X → ℝ) (M : ℝ) =>
    ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)),
      IntegrableOn (fun x => u (x,t) * Real.log (u (x,t))) Ω ∧
      (∫ x in Ω, |u (x,t) * Real.log (u (x,t))|) ≤ M

  have entropy_passes {U : ℕ → X → ℝ} {r : X → ℝ} {M : ℝ}
      (hi : ∀ j, EntAt Ω (U j) M)
      (hl : ∀ᵐ x ∂μ, Tendsto (fun j => U j x) atTop (𝓝 (r x))) :
      EntAt Ω r M := by
    let μx := (volume : Measure (E (N+1))).restrict Ω
    let ν := volume.restrict (Ioo (0:ℝ) 1)
    have hc : μ = Measure.map Prod.swap (ν.prod μx) := by
      rw [Measure.prod_swap]
      unfold μx ν
      rw [Measure.prod_restrict]
      rfl
    rw [hc] at hl
    have ht := Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable hl)
    have hall := ae_all_iff.mpr hi
    filter_upwards [ht,hall] with t htx hx
    have hlim : ∀ᵐ x ∂μx,
        Tendsto (fun j => U j (x,t) * Real.log (U j (x,t))) atTop
          (𝓝 (r (x,t) * Real.log (r (x,t)))) := by
      filter_upwards [htx] with x hlx
      exact (Real.continuous_mul_log.tendsto _).comp hlx
    have hB (j : ℕ) : (∫ x in Ω, ‖U j (x,t) * Real.log (U j (x,t))‖) ≤ M := by
      simp_rw [Real.norm_eq_abs]
      exact (hx j).2
    have hh := fatou_norm_real (fun j => (hx j).1) hB hlim
    simp only [Real.norm_eq_abs] at hh
    exact hh

  have bounded_mul {U : ℕ → X → ℝ} {r : X → ℝ} (hu : Passes μ U r)
      {φ : X → ℝ} (hφ : Continuous φ) :
      Passes μ (fun n x => U n x * φ x) (fun x => r x * φ x) := by
    obtain ⟨C,hC⟩ := test_bound hΩ hφ
    exact pass_mul_test hu hφ.aestronglyMeasurable hC


  have pass_gradient {U : ℕ → X → ℝ} {r : X → ℝ} {G : ℕ → X → Fin (N+1) → ℝ} {gr : X → Fin (N+1) → ℝ}
      (hg : ∀ j, HasWeakSpatialGrad Ω 1 (U j) (G j))
      (hu : Passes μ U r)
      (hd : ∀ i, Passes μ (fun j p => G j p i) (fun p => gr p i)) :
      HasWeakSpatialGrad Ω 1 r gr := by
    refine ⟨pass_integrable hu,fun i => pass_integrable (hd i),?_⟩
    intro i φ hφ hs ht
    have hl := pass_integral (bounded_mul hu (ct_partialX hφ i))
    have hr := (pass_integral (bounded_mul (hd i) hφ.continuous)).neg
    exact tendsto_nhds_unique_of_eventuallyEq hl hr
      (Eventually.of_forall fun j => (hg j).2.2 i φ hφ hs ht)


  have passes_positive {U : ℕ → X → ℝ}
      (hn : ∀ j, ∀ᵐ p ∂μ, 0 ≤ U j p)
      (hi : ∀ j, Integrable (U j) μ)
      (hs : Summable (fun j => ∫ x, ‖U (j+1) x - U j x‖ ∂μ)) :
      ∃ u : X → ℝ, (∀ p, 0 ≤ u p) ∧ Passes μ U u := by
    obtain ⟨u,hu⟩ := passes_of_variation hi hs
    refine ⟨fun p => max 0 (u p),fun _ => le_max_left _ _,pass_congr hu ?_⟩
    filter_upwards [hu.2.1,ae_all_iff.mpr hn] with p hp hp'
    exact (max_eq_right (ge_of_tendsto hp (Eventually.of_forall hp'))).symm


  have hv' (i : Bool) := passes_positive (U := fun j => u j i)
    (fun j => hp j i) (fun j => (hg j i).1) (hv i)
  choose r hrp hr using hv'
  have hv'' (i : Bool) (k : Fin (N+1)) := passes_of_variation (f := fun j p => g j i p k)
    (fun j => (hg j i).2.1 k) (hgv i k)
  choose v hv' using hv''
  let b : Bool → F := fun i p k => v i k p
  have hb (i : Bool) (k) : Passes μ (fun j p => g j i p k) (fun p => b i p k) := hv' i k
  have hj (i : Bool) (k : Fin (N+1)) : Passes μ
      (fun j p => (g j i p k + u j i p * g j (!i) p k) + e j i p k)
      (fun p => b i p k + r i p * b (!i) p k) := by
    obtain ⟨w,hw⟩ := passes_of_variation (f := fun j p => u j i p*g j (!i) p k)
      (fun j => hip j i k) (hpv i k)
    have hw' := pass_mul_limits (hr i) (hb (!i) k) hw
    have hq' := passes_to_zero (f := fun j p => e j i p k) (fun j => hie j i k) (hev i k)
    simpa only [add_zero] using pass_add (pass_add (hb i k) hw') hq'
  have hgrad (i) : HasWeakSpatialGrad Ω 1 (r i) (b i) :=
    pass_gradient (G := fun j => g j i) (fun j => hg j i) (hr i) (hb i)
  have hent (i) : HasLinfL1Entropy Ω 1 (r i) :=
    ⟨M,entropy_passes (U := fun j => u j i) (fun j => he j i) (hr i).2.1⟩
  have hflow (i : Bool) (φ : X → ℝ) (hφ : ContDiff ℝ 1 φ) (h₀ : ∀ x ∈ Ω, φ (x,1) = 0) :
      (∫ p in Y, r i p * partialT φ p) =
        ∫ p in Y, (∑ k, (b i p k + r i p*b (!i) p k)*partialX φ p k) -
          ∫ x in Ω, a i x * φ (x,0) := by
    have hL := pass_integral (bounded_mul (hr i) (ct_partialT hφ))
    have hsum := passes_finset_sum
      (fun k => bounded_mul (hj i k) (ct_partialX hφ k)) Finset.univ
    let c := ∫ x in Ω, a i x * φ (x,0)
    have hR := (pass_integral hsum).sub_const (volume.real Ω * c)
    have hc : volume Y < ∞ := by
      have hm : volume Y = volume Ω * volume (Ioo (0:ℝ) 1) := Measure.prod_prod _ _
      rw [hm,Real.volume_Ioo]
      exact ENNReal.mul_lt_top hΩ.2.2.1.measure_lt_top ENNReal.ofReal_lt_top
    rw [integral_sub (pass_integrable hsum) (integrableOn_const hc.ne),
        setIntegral_const,smul_eq_mul,show volume.real Y = _ from unit_volume Ω]
    refine tendsto_nhds_unique_of_eventuallyEq hL hR (Eventually.of_forall fun j => ?_)
    simpa only [mul_assoc,integral_const_mul,c] using hP j i φ hφ h₀
  refine ⟨r false,r true,b false,b true,fun p _ => ⟨hrp false p,hrp true p⟩,
    hent false,hent true,hgrad false,hgrad true,
    fun k => pass_integrable (hj false k),fun k => pass_integrable (hj true k),?_⟩
  intro φ ψ hφ hψ ht
  exact ⟨hflow false φ hφ (fun x hx => (ht x hx).1),
    hflow true ψ hψ (fun x hx => (ht x hx).2)⟩

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Linear combinations and changes of representatives in weak identities.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

variable {N : ℕ} {Ω : Set (E (N+1))}

lemma bounded_pair (hΩ : IsBoundedLipschitzDomain Ω)
    {u w : E (N+1) × ℝ → ℝ}
    (hu : IntegrableOn u (spaceTime Ω 1)) (hw : Continuous w) :
    IntegrableOn (fun p => u p * w p) (spaceTime Ω 1) := by
  obtain ⟨C,hC⟩ := test_bound hΩ hw
  exact hu.mul_bdd hw.aestronglyMeasurable hC

lemma trace_pair (hΩ : IsBoundedLipschitzDomain Ω)
    {a : E (N+1) → ℝ} {φ : E (N+1) × ℝ → ℝ}
    (ha : IntegrableOn a Ω) (hφ : Continuous φ) :
    IntegrableOn (fun x => a x * φ (x,0)) Ω := by
  have hc : IsCompact (closure Ω) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hΩ.2.2.1.closure⟩
  have h : Continuous (fun x => φ (x,0)) := hφ.comp (continuous_id.prodMk continuous_const)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn h.continuousOn
  apply ha.mul_bdd h.aestronglyMeasurable (c := C)
  filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with x hx
  exact hC _ (subset_closure hx)

lemma weak_linear (hΩ : IsBoundedLipschitzDomain Ω) {u v : E (N+1) × ℝ → ℝ}
    {g h : E (N+1) × ℝ → Fin (N+1) → ℝ}
    (hu : HasWeakSpatialGrad Ω 1 u g) (hv : HasWeakSpatialGrad Ω 1 v h)
    (a b : ℝ) :
    HasWeakSpatialGrad Ω 1 (fun y => a*u y+b*v y) (fun y i => a*g y i+b*h y i) := by
  refine ⟨(hu.1.const_mul _).add (hv.1.const_mul _),
    fun i => ((hu.2.1 i).const_mul _).add ((hv.2.1 i).const_mul _),?_⟩
  intro i φ hf hs ht
  simp only [add_mul,mul_assoc]
  rw [integral_add ((bounded_pair hΩ hu.1 (ct_partialX hf i)).const_mul a)
         ((bounded_pair hΩ hv.1 (ct_partialX hf i)).const_mul b),
      integral_add ((bounded_pair hΩ (hu.2.1 i) hf.continuous).const_mul a)
         ((bounded_pair hΩ (hv.2.1 i) hf.continuous).const_mul b)]
  simp only [integral_const_mul,hu.2.2 i φ hf hs ht,hv.2.2 i φ hf hs ht]
  ring

lemma weak_equiv {T : ℝ} {u v : E (N+1) × ℝ → ℝ}
    {g h : E (N+1) × ℝ → Fin (N+1) → ℝ}
    (h₀ : HasWeakSpatialGrad Ω T u g)
    (hu : u =ᵐ[volume.restrict (spaceTime Ω T)] v)
    (hg : g =ᵐ[volume.restrict (spaceTime Ω T)] h) :
    HasWeakSpatialGrad Ω T v h := by
  have hi (i) : (fun p => g p i) =ᵐ[volume.restrict (spaceTime Ω T)] fun p => h p i :=
    hg.mono fun _ hp => congrFun hp i
  refine ⟨h₀.1.congr hu,fun i => (h₀.2.1 i).congr (hi i),?_⟩
  intro i φ hφ hc hs
  refine (integral_congr_ae (hu.symm.mul (EventuallyEq.refl _ (fun p => partialX φ p i)))).trans
    ((h₀.2.2 i φ hφ hc hs).trans ?_)
  exact congrArg Neg.neg (integral_congr_ae ((hi i).mul (EventuallyEq.refl _ φ)))

lemma law_linear {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Flo := fun (j : F) => ∀ k, Integrable (fun p => j p k) μ
    ∀ {a b : E (N+1) → ℝ} {u v : X → ℝ} {g h : F},
    IntegrableOn a Ω → IntegrableOn b Ω → Integrable u μ → Integrable v μ →
    Flo g → Flo h → Evol 1 a u g → Evol 1 b v h → ∀ r s : ℝ,
    Evol 1 (fun x => r*a x + s*b x) (fun y => r*u y + s*v y)
      (fun y i => r*g y i + s*h y i) := by
  intro X Y μ F Evol Flo a b u v g h ha hb hu hv hg hh hp hq r s φ hf ht
  have aux (k : F) (hk : Flo k) :
      Integrable (fun y => ∑ i, k y i*partialX φ y i) μ :=
    integrable_finsetSum _ fun i _ => bounded_pair hΩ (hk i) (ct_partialX hf i)
  have hr := trace_pair hΩ ha hf.continuous
  have hs := trace_pair hΩ hb hf.continuous
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [integral_add ((bounded_pair hΩ hu (ct_partialT hf)).const_mul r)
       ((bounded_pair hΩ hv (ct_partialT hf)).const_mul s),
     integral_add ((aux g hg).const_mul r) ((aux h hh).const_mul s),
     integral_add (hr.const_mul r) (hs.const_mul s)]
  simp only [integral_const_mul,hp φ hf ht,hq φ hf ht]
  ring

lemma law_congr {N : ℕ} {Ω : Set (E (N+1))}  :
    let X := E (N+1) × ℝ
    let F := X → Fin (N+1) → ℝ
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    ∀ {T : ℝ} {a : E (N+1) → ℝ} {u v : X → ℝ} {g h : F},
    Evol T a u g → u =ᵐ[volume.restrict (spaceTime Ω T)] v →
    g =ᵐ[volume.restrict (spaceTime Ω T)] h → Evol T a v h := by
  intro X F Evol T a u v g h ha hu hg φ hf ht
  rw [← integral_congr_ae (show (fun p => u p*partialT φ p) =ᵐ[volume.restrict (spaceTime Ω T)]
    (fun p => v p*partialT φ p) from hu.mono fun p hp => by simp only [hp])]
  rw [ha φ hf ht]
  congr 1
  exact integral_congr_ae (hg.mono fun p hp => by simp only [hp])

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Return from sum and difference variables to the two species.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 500000 in
lemma component_flows {N : ℕ} {Ω : Set (E (N+1))}  :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let V := X → E (N+1)
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let D := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (-s p) (-d p) (b p k) (g p k)
    let Diff := fun (s d : X → ℝ) (g b : F) (q : V) (p : X) (k : Fin (N+1)) =>
      D s d g b p k + q p k
    let R := fun (s d g b : ℝ) => ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
    let Cost := fun (s d : X → ℝ) (g b : F) (k : Fin (N+1)) (p : X) =>
      R (s p) (d p) (g p k) (b p k)
    let Flo := fun (j : F) => ∀ k, Integrable (fun p => j p k) μ
    ∀ {s d : X → ℝ} {g b : F} {q : V},
    (∀ k, Integrable (Cost s d g b k) μ) → Integrable q μ →
    Flo (S s d g b) ∧ Flo (Diff s d g b q) := by
  intro X Y μ F V M S D Diff R Cost Flo s d g b q hc hq
  have h (k : Fin (N+1)) (j : Fin 6) := integrable_pi_iff.mp (hc k) j
  constructor
  · intro k
    apply ((h k 2).add (((h k 4).add (h k 5)).div_const 4)).congr
    filter_upwards with p
    change g p k + ((s p+d p)*(g p k-b p k)+(s p-d p)*(g p k+b p k))/4 = _
    dsimp [S,M]
    ring
  · intro k
    apply (((h k 3).add (((h k 4).sub (h k 5)).div_const 4)).add
      (integrable_piLp_iff.mp hq k)).congr
    filter_upwards with p
    change b p k + ((s p+d p)*(g p k-b p k)-(s p-d p)*(g p k+b p k))/4 + q p k = _
    dsimp [Diff,D,M]
    ring

set_option maxHeartbeats 2000000 in
lemma physical_data {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω)
    (a : Bool → E (N+1) → ℝ)
    (ha : ∀ i, HasFiniteEntropy Ω (a i)) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let V := X → E (N+1)
    let ct := fun (s d : X → ℝ) (i : Bool) (p : X) =>
      if i then (s p-d p)/2 else (s p+d p)/2
    let data := fun (j : Bool) (x : E (N+1)) => volume.real Ω * a j x
    let ini := fun (j : Bool) (x : E (N+1)) =>
      if j then data false x - data true x else data false x + data true x
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let D := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (-s p) (-d p) (b p k) (g p k)
    let Diff := fun (s d : X → ℝ) (g b : F) (q : V) (p : X) (k : Fin (N+1)) =>
      D s d g b p k + q p k
    let R := fun (s d g b : ℝ) => ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
    let Cost := fun (s d : X → ℝ) (g b : F) (k : Fin (N+1)) (p : X) =>
      R (s p) (d p) (g p k) (b p k)
    let J := fun (s l : ℝ) => (1+1/s)*l
    let En := fun z : ℝ => |z*Real.log z|
    let Ent := fun (u : X → ℝ) (L : ℝ) => ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      IntegrableOn (fun x => u (x,t) * Real.log (u (x,t))) Ω ∧ (∫ x in Ω, En (u (x,t))) ≤ L
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Good := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      (∀ᵐ p ∂μ, |d p| ≤ s p) ∧ HasWeakSpatialGrad Ω 1 s g ∧ HasWeakSpatialGrad Ω 1 d b ∧
      (∀ k, Integrable (Cost s d g b k) μ) ∧ Integrable q μ ∧
      Integrable (fun p => J (s p) ‖q p‖) μ ∧ (∀ i, Ent (ct s d i) L) ∧
      Evol 1 (ini false) s (S s d g b) ∧ Evol 1 (ini true) d (Diff s d g b q)
    let cg := fun (g b : F) (i : Bool) (p : X) (k : Fin (N+1)) =>
      if i then (g p k-b p k)/2 else (g p k+b p k)/2
    let ce := fun (q : V) (i : Bool) (p : X) (k : Fin (N+1)) =>
      if i then -(q p k)/2 else q p k/2
    let Raw := fun q : V => ∫ p in Y, ‖q p‖
    ∀ {s d : X → ℝ} {g b : F} {q : V} {L : ℝ}, Good s d g b q L →
    ∀ i,
      (∀ᵐ y ∂μ, 0 ≤ ct s d i y) ∧ HasWeakSpatialGrad Ω 1 (ct s d i) (cg g b i) ∧
      (∀ k, Integrable (fun y => ct s d i y * cg g b (!i) y k) μ) ∧
      (∀ k, Integrable (fun y => ce q i y k) μ) ∧
      (∀ k, (∫ y in Y, ‖ce q i y k‖) ≤ Raw q) ∧
      Evol 1 (data i) (ct s d i)
        (fun y k => cg g b i y k + ct s d i y * cg g b (!i) y k + ce q i y k) := by
  intro X Y μ F V ct data ini M S D Diff R Cost J En Ent Evol Good cg ce Raw s d g b q L h i
  obtain ⟨hn,hs,hd,hc,hq,_,_,hS,hD⟩ := h
  let j : ℝ := if i then -1/2 else 1/2
  have hi (i) : IntegrableOn (data i) Ω := (ha i).2.1.const_mul _
  have he (k : Fin (N+1)) : Integrable (fun y => ce q i y k) μ := by
    have hqk := integrable_piLp_iff.mp hq k
    cases i
    · exact hqk.div_const 2
    · exact hqk.neg.div_const 2
  refine ⟨?_,?_,?_,he,?_,?_⟩
  · filter_upwards [hn] with y hy
    rcases abs_le.mp hy with ⟨h₁,h₂⟩
    cases i <;> simp only [ct,Bool.false_eq_true,if_false,if_true] <;> linarith
  · have h := weak_linear hΩ hs hd (1/2) j
    refine weak_equiv h (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
    · cases i <;> simp only [ct,j,Bool.false_eq_true,if_false,if_true] <;> ring
    · funext k
      cases i <;> simp only [cg,j,Bool.false_eq_true,if_false,if_true] <;> ring
  · intro k
    cases i
    · apply ((integrable_pi_iff.mp (hc k) 4).div_const 4).congr
      filter_upwards with y
      change (s y+d y)*(g y k-b y k)/4 = (s y+d y)/2*((g y k-b y k)/2)
      ring
    · apply ((integrable_pi_iff.mp (hc k) 5).div_const 4).congr
      filter_upwards with y
      change (s y-d y)*(g y k+b y k)/4 = (s y-d y)/2*((g y k+b y k)/2)
      ring
  · intro k
    refine integral_mono (he k).norm hq.norm ?_
    intro y
    have ha' := PiLp.norm_apply_le (q y) k
    have hnn := norm_nonneg (q y)
    cases i <;> simp [ce,norm_div] <;> simpa only [Real.norm_eq_abs] using
      (show ‖q y k‖ / 2 ≤ ‖q y‖ by linarith)
  · obtain ⟨hf,hf'⟩ := component_flows (Ω := Ω) (s := s) (d := d) (g := g) (b := b) hc hq
    have h := law_linear hΩ (a := ini false) (b := ini true)
      ((hi false).add (hi true)) ((hi false).sub (hi true)) hs.1 hd.1 hf hf' hS hD (1/2) j
    have ei : (fun x => 1/2 * ini false x + j * ini true x) = data i := by
      funext x
      cases i <;> simp [ini,j] <;> ring
    rw [ei] at h
    refine law_congr (Ω := Ω) (T := 1) h (Eventually.of_forall fun p => ?_)
      (Eventually.of_forall fun p => ?_)
    · cases i <;> simp [ct,j] <;> ring
    · funext k
      cases i <;> simp [cg,ct,ce,j] <;> ring

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Control of the components by the finite-dimensional cost.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 1100000 in
lemma component_control {N : ℕ} {Ω : Set (E (N+1))}  :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let ct := fun (s d : X → ℝ) (i : Bool) (p : X) =>
      if i then (s p-d p)/2 else (s p+d p)/2
    let cg := fun (g b : F) (i : Bool) (p : X) (k : Fin (N+1)) =>
      if i then (g p k-b p k)/2 else (g p k+b p k)/2
    let R := fun (s d g b : ℝ) => ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
    let Cost := fun (s d : X → ℝ) (g b : F) (k : Fin (N+1)) (p : X) =>
      R (s p) (d p) (g p k) (b p k)
    ∀ {s d u e : X → ℝ} {g b v c : F} {r : ℝ},
    (∀ k, Integrable (Cost s d g b k) μ) →
    (∀ k, Integrable (Cost u e v c k) μ) →
    (∀ k, (∫ y in Y, ‖Cost u e v c k y - Cost s d g b k y‖) ≤ r) →
    ∀ i k,
    (∫ y in Y, ‖ct u e i y - ct s d i y‖) ≤ r ∧
    (∫ y in Y, ‖cg v c i y k - cg g b i y k‖) ≤ r ∧
    (∫ y in Y, ‖ct u e i y*cg v c (!i) y k - ct s d i y*cg g b (!i) y k‖) ≤ r := by
  intro X Y μ F ct cg R Cost s d u e g b v c r ho hn h i k
  let A := Cost s d g b k
  let B := Cost u e v c k
  have hsum (j j' : Fin 6) (t : Bool) (a : X → ℝ)
      (he : ∀ y, a y = ((B y j-A y j) + (if t then -(B y j'-A y j') else B y j'-A y j'))/2) :
      (∫ y in Y, ‖a y‖) ≤ r := by
    have hm (l : Fin 6) := (integrable_pi_iff.mp (hn k) l).sub (integrable_pi_iff.mp (ho k) l)
    have hi : Integrable a μ := by
      rw [funext he]
      cases t
      · exact ((hm j).add (hm j')).div_const 2
      · exact ((hm j).add (hm j').neg).div_const 2
    refine le_trans (integral_mono hi.norm ((hn k).sub (ho k)).norm ?_) (h k)
    intro y
    have h1 : ‖B y j-A y j‖ ≤ ‖B y-A y‖ := norm_le_pi_norm (B y-A y) j
    have h2 : ‖B y j'-A y j'‖ ≤ ‖B y-A y‖ := norm_le_pi_norm (B y-A y) j'
    change ‖a y‖ ≤ ‖B y-A y‖
    rw [he,norm_div,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    refine (norm_add_le _ _).trans ?_
    cases t <;> simp only [Bool.false_eq_true,if_true,if_false,norm_neg] <;> linarith
  have hprod (j : Fin 6) (a : X → ℝ) (he : ∀ y, a y = (B y j-A y j)/4) :
      (∫ y in Y, ‖a y‖) ≤ r := by
    rw [funext he]
    have hi := ((integrable_pi_iff.mp (hn k) j).sub (integrable_pi_iff.mp (ho k) j)).div_const 4
    refine le_trans (integral_mono hi.norm ((hn k).sub (ho k)).norm ?_) (h k)
    intro y
    have hh : ‖B y j-A y j‖ ≤ ‖B y-A y‖ := norm_le_pi_norm (B y-A y) j
    change ‖(B y j-A y j)/4‖ ≤ ‖B y-A y‖
    rw [norm_div,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    linarith [norm_nonneg (B y - A y)]
  refine ⟨hsum 0 1 i _ ?_,hsum 2 3 i _ ?_,hprod (if i then 5 else 4) _ ?_⟩
  · intro y
    cases i <;> simp [ct,B,A,Cost,R] <;> ring
  · intro y
    cases i <;> simp [cg,B,A,Cost,R] <;> ring
  · intro y
    cases i <;> simp [ct,cg,B,A,Cost,R] <;> ring

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- The infinite iteration and its limiting weak solution.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 2500000 in
lemma iterate_valid {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω)
    (a : Bool → E (N+1) → ℝ)
    (ha : ∀ i, HasFiniteEntropy Ω (a i)) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let V := X → E (N+1)
    let ct := fun (s d : X → ℝ) (i : Bool) (p : X) =>
      if i then (s p-d p)/2 else (s p+d p)/2
    let data := fun (j : Bool) (x : E (N+1)) => volume.real Ω * a j x
    let ini := fun (j : Bool) (x : E (N+1)) =>
      if j then data false x - data true x else data false x + data true x
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let D := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (-s p) (-d p) (b p k) (g p k)
    let Diff := fun (s d : X → ℝ) (g b : F) (q : V) (p : X) (k : Fin (N+1)) =>
      D s d g b p k + q p k
    let R := fun (s d g b : ℝ) => ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
    let Cost := fun (s d : X → ℝ) (g b : F) (k : Fin (N+1)) (p : X) =>
      R (s p) (d p) (g p k) (b p k)
    let J := fun (s l : ℝ) => (1+1/s)*l
    let En := fun z : ℝ => |z*Real.log z|
    let Ent := fun (u : X → ℝ) (L : ℝ) => ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      IntegrableOn (fun x => u (x,t) * Real.log (u (x,t))) Ω ∧ (∫ x in Ω, En (u (x,t))) ≤ L
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Good := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      (∀ᵐ p ∂μ, |d p| ≤ s p) ∧ HasWeakSpatialGrad Ω 1 s g ∧ HasWeakSpatialGrad Ω 1 d b ∧
      (∀ k, Integrable (Cost s d g b k) μ) ∧ Integrable q μ ∧
      Integrable (fun p => J (s p) ‖q p‖) μ ∧ (∀ i, Ent (ct s d i) L) ∧
      Evol 1 (ini false) s (S s d g b) ∧ Evol 1 (ini true) d (Diff s d g b q)
    let B := fun (s d l : ℝ) => min 1 (max 0 (20*|d/s-1/2|-1))*J s l
    let Pot := fun (s : X → ℝ) (q : V) => ∫ p in Y, J (s p) ‖q p‖
    let Raw := fun q : V => ∫ p in Y, ‖q p‖
    let Far := fun (s d : X → ℝ) (q : V) => ∫ p in Y, B (s p) (d p) ‖q p‖
    let Price := fun (s d : X → ℝ) (g b : F) (q : V) (u e : X → ℝ) (v c : F) (p : V)
      (l : Bool) (ε : ℝ) =>
      Pot u p ≤ Pot s q + ε - (if l then 0 else 10^(-16:ℤ)*(Raw q-Far s d q)) ∧
      (l = true → |Raw p - Raw q| + Far u e p ≤ ε) ∧
      ∀ k, (∫ y in Y, ‖Cost u e v c k y - Cost s d g b k y‖) ≤ ε + if l then 0 else 64*Raw q
    ∀ A : (X → ℝ) → (X → ℝ) → F → F → V → ℝ → Prop,
    (∃ s d g b q L, A s d g b q L) →
    (∀ s d g b q L, A s d g b q L → Good s d g b q L) →
    (∀ s d g b q L, A s d g b q L → ∀ (ε : ℝ) (l : Bool), 0 < ε →
      ∃ u e v c p, A u e v c p (L+ε) ∧ Price s d g b q u e v c p l ε) →
    ∃ r m gr gm, IsWeakSolutionFull Ω 1 (a false) (a true) r m gr gm := by
  intro X Y μ F V ct data ini M S D Diff R Cost J En Ent Evol Good B Pot Raw Far Price A init valid op
  let cg := fun (g b : F) (i : Bool) (p : X) (k : Fin (N+1)) =>
    if i then (g p k-b p k)/2 else (g p k+b p k)/2
  let ce := fun (q : V) (i : Bool) (p : X) (k : Fin (N+1)) =>
    if i then -(q p k)/2 else q p k/2
  let U := {w : (X → ℝ) × (X → ℝ) × F × F × V × ℝ //
    A w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2}
  let s := fun w : U => w.val.1
  let d := fun w : U => w.val.2.1
  let g := fun w : U => w.val.2.2.1
  let b := fun w : U => w.val.2.2.2.1
  let q := fun w : U => w.val.2.2.2.2.1
  let E := fun w : U => w.val.2.2.2.2.2
  let j := fun w : U => Pot (s w) (q w)
  let r := fun w : U => Raw (q w)
  let f := fun w : U => Far (s w) (d w) (q w)
  let W := fun w : U => Cost (s w) (d w) (g w) (b w)
  let L := fun (x y : U) (δ : ℝ) => ∀ k, (∫ p in Y, ‖W y k p - W x k p‖) ≤ δ
  have good (x : U) : Good (s x) (d x) (g x) (b x) (q x) (E x) := valid _ _ _ _ _ _ x.property
  have hc (x : U) (k) : Integrable (W x k) μ := (good x).2.2.2.1 k
  have nn (x : U) : 0 ≤ j x := by
    apply integral_nonneg_of_ae
    filter_upwards [(good x).1] with y hy
    have hs : 0 ≤ s x y := (abs_nonneg (d x y)).trans hy
    exact mul_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one hs)) (norm_nonneg _)
  have fi (x : U) : 0 ≤ f x := by
    apply integral_nonneg_of_ae
    filter_upwards [(good x).1] with y hy
    have hs : 0 ≤ s x y := (abs_nonneg (d x y)).trans hy
    exact mul_nonneg (le_min zero_le_one (le_max_left _ _))
      (mul_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one hs)) (norm_nonneg _))
  have rn (x : U) : 0 ≤ r x := integral_nonneg fun _ => norm_nonneg _
  have chain (x y z : U) (a b c : ℝ) (hx : L x y a) (hy : L y z b) (h : a+b ≤ c) :
      L x z c :=
    fun k => (cost_chain (hc x k) (hc y k) (hc z k) (hx k) (hy k)).trans h
  have fast (x : U) (ε : ℝ) (hε : 0 < ε) :
      ∃ y, E y ≤ E x+ε ∧ j y ≤ j x+ε ∧ |r y-r x|≤ε ∧ f y≤ε ∧ L x y ε := by
    obtain ⟨s',d',g',b',q',hA,hj,hf,hw⟩ := op _ _ _ _ _ _ x.property ε true hε
    let y : U := ⟨(s',d',g',b',q',E x+ε),hA⟩
    have hb : |r y-r x|+f y≤ε := hf rfl
    refine ⟨y,le_rfl,?_,(le_add_of_nonneg_right (fi y)).trans hb,
      (le_add_of_nonneg_left (abs_nonneg _)).trans hb,?_⟩
    · simpa only [if_true,sub_zero] using hj
    · simpa only [if_true,add_zero] using hw
  have central (x : U) (ε : ℝ) (hε : 0 < ε) :
      ∃ y, E y ≤ E x + ε ∧ j y ≤ j x + ε - 10^(-16:ℤ)*(r x-f x) ∧ L x y (64*r x+ε) := by
    obtain ⟨s',d',g',b',q',hA,hj,_,hw⟩ := op _ _ _ _ _ _ x.property ε false hε
    let y : U := ⟨(s',d',g',b',q',E x+ε),hA⟩
    refine ⟨y,le_rfl,?_,?_⟩
    · simpa only [Bool.false_eq_true,if_false] using hj
    · intro k
      rw [add_comm (64*r x) ε]
      simpa only [Bool.false_eq_true,if_false] using hw k
  obtain ⟨s₀,d₀,g₀,b₀,q₀,L₀,h₀⟩ := init
  let x₀ : U := ⟨(s₀,d₀,g₀,b₀,q₀,L₀),h₀⟩
  obtain ⟨x,o,M,hr,ho,hstep⟩ := orbit_bounds j r f E L x₀ nn rn chain fast central
  let u := fun n => ct (s (x n)) (d (x n))
  let v := fun n => cg (g (x n)) (b (x n))
  let e := fun n => ce (q (x n))
  have hv (n) (i : Bool) := physical_data hΩ a ha
    (s := s (x n)) (d := d (x n)) (g := g (x n)) (b := b (x n)) (q := q (x n))
    (L := E (x n)) (good (x n)) i
  have hd (n) (i : Bool) (k : Fin (N+1)) :=
    component_control (Ω := Ω)
      (s := s (x n)) (d := d (x n)) (g := g (x n)) (b := b (x n))
      (u := s (x (n+1))) (e := d (x (n+1))) (v := g (x (n+1))) (c := b (x (n+1)))
      (r := o n) (hc (x n)) (hc (x (n+1))) (hstep n).2 i k
  refine limit_system hΩ a u v e M (fun n i => (hv n i).1) (fun n i => (hv n i).2.1)
    (fun n i => (hv n i).2.2.1) (fun n i => (hv n i).2.2.2.1) ?_
    (fun n i => (hv n i).2.2.2.2.2) ?_ ?_ ?_ ?_
  · intro n i
    have ht : Ent (u n i) (E (x n)) := (good (x n)).2.2.2.2.2.2.1 i
    exact ht.mono fun t h => ⟨h.1,h.2.trans (hstep n).1⟩
  · exact fun i => Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => (hd n i 0).1) ho
  · exact fun i k => Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => (hd n i k).2.1) ho
  · exact fun i k => Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => (hd n i k).2.2) ho
  · exact fun i k => Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => (hv n i).2.2.2.2.1 k) hr

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Reduction to an initial state and one perturbation step.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 800000 in
lemma iteration_suffices {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω)
    (a : Bool → E (N+1) → ℝ)
    (ha : ∀ i, HasFiniteEntropy Ω (a i)) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let V := X → E (N+1)
    let ct := fun (s d : X → ℝ) (i : Bool) (p : X) =>
      if i then (s p-d p)/2 else (s p+d p)/2
    let data := fun (j : Bool) (x : E (N+1)) => volume.real Ω * a j x
    let ini := fun (j : Bool) (x : E (N+1)) =>
      if j then data false x - data true x else data false x + data true x
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let D := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (-s p) (-d p) (b p k) (g p k)
    let Diff := fun (s d : X → ℝ) (g b : F) (q : V) (p : X) (k : Fin (N+1)) =>
      D s d g b p k + q p k
    let R := fun (s d g b : ℝ) => ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
    let Cost := fun (s d : X → ℝ) (g b : F) (k : Fin (N+1)) (p : X) =>
      R (s p) (d p) (g p k) (b p k)
    let J := fun (s l : ℝ) => (1+1/s)*l
    let En := fun z : ℝ => |z*Real.log z|
    let Ent := fun (u : X → ℝ) (L : ℝ) => ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      IntegrableOn (fun x => u (x,t) * Real.log (u (x,t))) Ω ∧ (∫ x in Ω, En (u (x,t))) ≤ L
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Good := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      (∀ᵐ p ∂μ, |d p| ≤ s p) ∧ HasWeakSpatialGrad Ω 1 s g ∧ HasWeakSpatialGrad Ω 1 d b ∧
      (∀ k, Integrable (Cost s d g b k) μ) ∧ Integrable q μ ∧
      Integrable (fun p => J (s p) ‖q p‖) μ ∧ (∀ i, Ent (ct s d i) L) ∧
      Evol 1 (ini false) s (S s d g b) ∧ Evol 1 (ini true) d (Diff s d g b q)
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Cyl := fun (z : X) (r : ℝ) => (Ω ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    let Mor := fun (K : Set X) (g : F) (α A R : ℝ) => ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ p in Cyl z r, ∑ i, (g p i)^2) ≤ A*r^((N+1:ℝ)+2*α)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    let LH := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ Hol K u α C
    let Lip := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ C : ℝ, 0 < C ∧ Hol K u 1 C
    let Reg := fun (u : X → ℝ) (g : F) =>
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab t 1)) ∧
      Lip Y u ∧ (∀ k, LH Y (fun p => g p k)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) u g)
    let PM := fun g : F => ∀ t ∈ Ioo (0:ℝ) 1, ∃ α A R : ℝ,
      0 < α ∧ 0 < A ∧ 0 < R ∧ R^2 ≤ t ∧ Mor (Slab t 1) g α A R
    let Margin := fun s d : X → ℝ => ∀ t ∈ Ioo (0:ℝ) 1, ∃ δ C : ℝ, 0 < δ ∧
       ∀ y ∈ Slab t 1, |d y| + δ ≤ s y ∧ s y ≤ C
    let Stable := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      Good s d g b q L ∧ Reg s g ∧ Reg d b ∧ PM b ∧ Margin s d ∧ ContinuousOn q Y
    let B := fun (s d l : ℝ) => min 1 (max 0 (20*|d/s-1/2|-1))*J s l
    let Pot := fun (s : X → ℝ) (q : V) => ∫ p in Y, J (s p) ‖q p‖
    let Raw := fun q : V => ∫ p in Y, ‖q p‖
    let Far := fun (s d : X → ℝ) (q : V) => ∫ p in Y, B (s p) (d p) ‖q p‖
    let Price := fun (s d : X → ℝ) (g b : F) (q : V) (u e : X → ℝ) (v c : F) (p : V)
      (l : Bool) (ε : ℝ) =>
      Pot u p ≤ Pot s q + ε - (if l then 0 else 10^(-16:ℤ)*(Raw q-Far s d q)) ∧
      (l = true → |Raw p - Raw q| + Far u e p ≤ ε) ∧
      ∀ k, (∫ y in Y, ‖Cost u e v c k y - Cost s d g b k y‖) ≤ ε + if l then 0 else 64*Raw q
    let Case := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      Stable s d g b q L ∨ (Good s d g b q L ∧ q =ᵐ[μ] 0)
    let base := ∃ s d g b q L, Case s d g b q L
    let next := ∀ (s d : X → ℝ) (g b : F) (q : V) (L : ℝ), Stable s d g b q L →
      ∀ (ε : ℝ) (l : Bool), 0 < ε →
      ∃ u e v c p, Stable u e v c p (L+ε) ∧ Price s d g b q u e v c p l ε
    base → next → ∃ r m gr gm, IsWeakSolutionFull Ω 1 (a false) (a true) r m gr gm := by
  intro X Y μ F V ct data ini M S D Diff R Cost J En Ent Evol Good Graph Cyl Mor Slab Later Dist Hol LH Lip Reg PM Margin Stable B Pot Raw Far Price Case base next hbase hnext
  refine iterate_valid hΩ a ha Case hbase ?_ ?_
  · rintro s d g b q L (h|h) <;> exact h.1
  · rintro s d g b q L (h|⟨good,hq⟩) ε l hε
    · obtain ⟨u,e,v,c,p,h₁,h₂⟩ := hnext _ _ _ _ _ _ h ε l hε
      exact ⟨u,e,v,c,p,Or.inl h₁,h₂⟩
    · have h₀ : Good s d g b q (L+ε) := by
        obtain ⟨hw,hs,hd,hR,hqi,hJ,hE,hS,hD⟩ := good
        refine ⟨hw,hs,hd,hR,hqi,hJ,?_,hS,hD⟩
        exact fun i => (hE i).mono fun t ht =>
          ⟨ht.1,ht.2.trans (le_add_of_nonneg_right hε.le)⟩
      have hr : Raw q = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hq] with y hy
        simp [hy]
      have hf : Far s d q = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hq] with y hy
        simp [hy,B,J]
      refine ⟨s,d,g,b,q,Or.inr ⟨h₀,hq⟩,?_⟩
      change Price s d g b q s d g b q l ε
      refine ⟨?_,?_,?_⟩
      · simp [hr,hf,hε.le]
      · intro _
        simp [hf,hε.le]
      · intro k
        simp [hr,hε.le]

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Build a finite-cost residual from the diagonal solution.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

lemma entropy_congr {N : ℕ} {Ω : Set (E (N+1))}  :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let En := fun z : ℝ => |z*Real.log z|
    let Ent := fun (u : X → ℝ) (L : ℝ) => ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      IntegrableOn (fun x => u (x,t) * Real.log (u (x,t))) Ω ∧ (∫ x in Ω, En (u (x,t))) ≤ L
    ∀ {u v : X → ℝ} {m l : ℝ}, Ent u m → u =ᵐ[μ] v → m ≤ l → Ent v l := by
  intro X Y μ En Ent u v m l hh he hml
  let μx := (volume : Measure (E (N+1))).restrict Ω
  let ν := volume.restrict (Ioo (0:ℝ) 1)
  have hc : μ = Measure.map Prod.swap (ν.prod μx) := by
    rw [Measure.prod_swap]
    unfold μx ν
    rw [Measure.prod_restrict]
    rfl
  rw [hc] at he
  have ht := Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable he)
  filter_upwards [hh,ht] with t ha hb
  have h : (fun x => u (x,t) * Real.log (u (x,t))) =ᵐ[volume.restrict Ω]
      (fun x => v (x,t) * Real.log (v (x,t))) :=
    hb.mono fun x hx => by
      change u (x,t) = v (x,t) at hx
      simp only [hx]
  exact ⟨ha.1.congr h,(integral_congr_ae (h.symm.fun_comp abs)).trans_le (ha.2.trans hml)⟩

set_option maxHeartbeats 1100000 in
lemma diagonal_good {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω)
    (a : Bool → E (N+1) → ℝ)
    (ha : ∀ i,HasFiniteEntropy Ω (a i)) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let V := X → E (N+1)
    let ct := fun (s d : X → ℝ) (i : Bool) (p : X) =>
      if i then (s p-d p)/2 else (s p+d p)/2
    let data := fun (j : Bool) (x : E (N+1)) => volume.real Ω * a j x
    let ini := fun (j : Bool) (x : E (N+1)) =>
      if j then data false x - data true x else data false x + data true x
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let D := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (-s p) (-d p) (b p k) (g p k)
    let Diff := fun (s d : X → ℝ) (g b : F) (q : V) (p : X) (k : Fin (N+1)) =>
      D s d g b p k + q p k
    let R := fun (s d g b : ℝ) => ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
    let Cost := fun (s d : X → ℝ) (g b : F) (k : Fin (N+1)) (p : X) =>
      R (s p) (d p) (g p k) (b p k)
    let J := fun (s l : ℝ) => (1+1/s)*l
    let En := fun z : ℝ => |z*Real.log z|
    let Ent := fun (u : X → ℝ) (L : ℝ) => ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      IntegrableOn (fun x => u (x,t) * Real.log (u (x,t))) Ω ∧ (∫ x in Ω, En (u (x,t))) ≤ L
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Good := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      (∀ᵐ p ∂μ, |d p| ≤ s p) ∧ HasWeakSpatialGrad Ω 1 s g ∧ HasWeakSpatialGrad Ω 1 d b ∧
      (∀ k, Integrable (Cost s d g b k) μ) ∧ Integrable q μ ∧
      Integrable (fun p => J (s p) ‖q p‖) μ ∧ (∀ i, Ent (ct s d i) L) ∧
      Evol 1 (ini false) s (S s d g b) ∧ Evol 1 (ini true) d (Diff s d g b q)
    let Q := fun (x : Bool → X → ℝ) (h : Bool → F) (y : X) =>
      WithLp.toLp 2 (fun k => 2*(x true y*h false y k-x false y*h true y k))
    let Flux := fun (u : Bool → X → ℝ) (g : Bool → F) (i : Bool) (y : X) (k : Fin (N+1)) =>
      (1+u (!i) y)*g i y k
    let Flo := fun (j : F) => ∀ k, Integrable (fun p => j p k) μ
    ∀ (u : Bool → X → ℝ) (g : Bool → F) (x : Bool → X → ℝ) (h : Bool → F),
    (∀ i, (∀ᵐ y ∂μ, 0 ≤ u i y) ∧ HasLinfL1Entropy Ω 1 (u i) ∧
      HasWeakSpatialGrad Ω 1 (u i) (g i) ∧ Flo (Flux u g i) ∧
      (∀ j, Integrable (fun y => u (!i) y * g i y j) μ) ∧ Evol 1 (data i) (u i) (Flux u g i)) →
    Integrable (fun y => J (u false y+u true y) ‖Q u g y‖) μ →
    (∀ i, x i =ᵐ[μ] u i ∧ h i =ᵐ[μ] g i) →
    ∃ L, Good (x false+x true) (x false-x true) (h false+h true) (h false-h true) (Q x h) L := by
  intro X Y μ F V ct data ini M S D Diff R Cost J En Ent Evol Good Q Flux Flo u g x h hu hJ he
  obtain ⟨h₀,⟨m₀,hm₀⟩,hw₀,hf₀,hp₀,hs₀⟩ := hu false
  obtain ⟨h₁,⟨m₁,hm₁⟩,hw₁,hf₁,hp₁,hs₁⟩ := hu true
  have hall : ∀ᵐ y ∂μ, x false y = u false y ∧ x true y = u true y ∧
      h false y = g false y ∧ h true y = g true y := by
    filter_upwards [(he false).1,(he true).1,(he false).2,(he true).2] with y a b c d
    exact ⟨a,b,c,d⟩
  have hq : Q u g =ᵐ[μ] Q x h := by
    filter_upwards [hall] with y hy
    simp only [Q,hy.1,hy.2.1,hy.2.2.1,hy.2.2.2]
  have hwx (i) := weak_equiv (hu i).2.2.1 (he i).1.symm (he i).2.symm
  have iΩ (i) : IntegrableOn (data i) Ω := (ha i).2.1.const_mul _
  have hc := law_linear hΩ (a := data false) (b := data true) (iΩ false) (iΩ true)
    hw₀.1 hw₁.1 hf₀ hf₁ hs₀ hs₁ 1
  have hs : HasWeakSpatialGrad Ω 1 (x false+x true) (h false+h true) := by
    simpa only [one_mul] using! weak_linear hΩ (hwx false) (hwx true) 1 1
  have hd : HasWeakSpatialGrad Ω 1 (x false-x true) (h false-h true) := by
    simpa only [one_mul,neg_one_mul,← sub_eq_add_neg] using! weak_linear hΩ (hwx false) (hwx true) 1 (-1)
  refine ⟨max m₀ m₁,?_,hs,hd,?_,?_,?_,?_,?_,?_⟩
  · filter_upwards [hall,h₀,h₁] with y hy h₀ h₁
    simp only [Pi.add_apply,Pi.sub_apply,hy.1,hy.2.1]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro k
    apply integrable_pi_iff.mpr
    intro j
    fin_cases j
    · exact hs.1
    · exact hd.1
    · exact hs.2.1 k
    · exact hd.2.1 k
    · apply ((hp₁ k).const_mul 4).congr
      filter_upwards [hall] with y hy
      change 4*(u false y*g true y k) =
        (x false y+x true y+(x false y-x true y))*
        (h false y k+h true y k-(h false y k-h true y k))
      rw [hy.1,hy.2.2.2]
      ring
    · apply ((hp₀ k).const_mul 4).congr
      filter_upwards [hall] with y hy
      change 4*(u true y*g false y k) =
        (x false y+x true y-(x false y-x true y))*
        (h false y k+h true y k+(h false y k-h true y k))
      rw [hy.2.1,hy.2.2.1]
      ring
  · have hi : Integrable (Q u g) μ :=
      integrable_piLp_iff.mpr fun k => ((hp₀ k).sub (hp₁ k)).const_mul 2
    exact hi.congr hq
  · apply hJ.congr
    filter_upwards [hall,hq] with y hy hQ
    change Q u g y = Q x h y at hQ
    simp only [Pi.add_apply,hy.1,hy.2.1,hQ]
  · intro i
    cases i
    · refine entropy_congr (Ω := Ω) (u := u false) hm₀ ?_ (le_max_left _ _)
      filter_upwards [(he false).1] with y hy
      simp [ct,← hy]
    · refine entropy_congr (Ω := Ω) (u := u true) hm₁ ?_ (le_max_right _ _)
      filter_upwards [(he true).1] with y hy
      simp [ct,← hy]
  · have hp := hc 1
    have hi : (fun x => 1*data false x + 1*data true x) = ini false := by
      funext z
      simp [ini]
    rw [hi] at hp
    refine law_congr (Ω := Ω) (T := 1) hp ?_ ?_
    · filter_upwards [hall] with y hy
      simp [hy.1,hy.2.1]
    · filter_upwards [hall] with y hy
      funext i
      have hæ : (h false+h true) y i = h false y i+h true y i := rfl
      have hæ' : (h false-h true) y i = h false y i-h true y i := rfl
      simp [hæ,hæ',S,M,Flux,hy.1,hy.2.1,hy.2.2.1,hy.2.2.2]
      ring
  · have hp := hc (-1)
    have hi : (fun x => 1*data false x + -1*data true x) = ini true := by
      funext z
      simp [ini,sub_eq_add_neg]
    rw [hi] at hp
    refine law_congr (Ω := Ω) (T := 1) hp ?_ ?_
    · filter_upwards [hall] with y hy
      simp [hy.1,hy.2.1,sub_eq_add_neg]
    · filter_upwards [hall] with y hy
      funext i
      have hæ : (h false+h true) y i = h false y i+h true y i := rfl
      have hæ' : (h false-h true) y i = h false y i-h true y i := rfl
      simp [hæ,hæ',Diff,D,M,Flux,Q,hy.1,hy.2.1,hy.2.2.1,hy.2.2.2]
      ring

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Positive masses give a regular initial state. A zero mass gives zero residual.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 850000 in
lemma initial_case {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω)
    (a : Bool → E (N+1) → ℝ)
    (ha : ∀ i, HasFiniteEntropy Ω (a i)) (h3 : H3) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let V := X → E (N+1)
    let ct := fun (s d : X → ℝ) (i : Bool) (p : X) =>
      if i then (s p-d p)/2 else (s p+d p)/2
    let data := fun (j : Bool) (x : E (N+1)) => volume.real Ω * a j x
    let ini := fun (j : Bool) (x : E (N+1)) =>
      if j then data false x - data true x else data false x + data true x
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let D := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (-s p) (-d p) (b p k) (g p k)
    let Diff := fun (s d : X → ℝ) (g b : F) (q : V) (p : X) (k : Fin (N+1)) =>
      D s d g b p k + q p k
    let R := fun (s d g b : ℝ) => ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
    let Cost := fun (s d : X → ℝ) (g b : F) (k : Fin (N+1)) (p : X) =>
      R (s p) (d p) (g p k) (b p k)
    let J := fun (s l : ℝ) => (1+1/s)*l
    let En := fun z : ℝ => |z*Real.log z|
    let Ent := fun (u : X → ℝ) (L : ℝ) => ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      IntegrableOn (fun x => u (x,t) * Real.log (u (x,t))) Ω ∧ (∫ x in Ω, En (u (x,t))) ≤ L
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Good := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      (∀ᵐ p ∂μ, |d p| ≤ s p) ∧ HasWeakSpatialGrad Ω 1 s g ∧ HasWeakSpatialGrad Ω 1 d b ∧
      (∀ k, Integrable (Cost s d g b k) μ) ∧ Integrable q μ ∧
      Integrable (fun p => J (s p) ‖q p‖) μ ∧ (∀ i, Ent (ct s d i) L) ∧
      Evol 1 (ini false) s (S s d g b) ∧ Evol 1 (ini true) d (Diff s d g b q)
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Cyl := fun (z : X) (r : ℝ) => (Ω ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    let Mor := fun (K : Set X) (g : F) (α A R : ℝ) => ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ p in Cyl z r, ∑ i, (g p i)^2) ≤ A*r^((N+1:ℝ)+2*α)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    let LH := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ Hol K u α C
    let Lip := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ C : ℝ, 0 < C ∧ Hol K u 1 C
    let Reg := fun (u : X → ℝ) (g : F) =>
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab t 1)) ∧
      Lip Y u ∧ (∀ k, LH Y (fun p => g p k)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) u g)
    let PM := fun g : F => ∀ t ∈ Ioo (0:ℝ) 1, ∃ α A R : ℝ,
      0 < α ∧ 0 < A ∧ 0 < R ∧ R^2 ≤ t ∧ Mor (Slab t 1) g α A R
    let Margin := fun s d : X → ℝ => ∀ t ∈ Ioo (0:ℝ) 1, ∃ δ C : ℝ, 0 < δ ∧
       ∀ y ∈ Slab t 1, |d y| + δ ≤ s y ∧ s y ≤ C
    let Stable := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      Good s d g b q L ∧ Reg s g ∧ Reg d b ∧ PM b ∧ Margin s d ∧ ContinuousOn q Y
    let Case := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      Stable s d g b q L ∨ (Good s d g b q L ∧ q =ᵐ[μ] 0)
    let base := ∃ s d g b q L, Case s d g b q L
    (∀ (u : Bool → X → ℝ) (g : Bool → F),
    (∀ i, ∀ t ∈ Ioo (0:ℝ) 1, ∃ δ C : ℝ, 0 < δ ∧
      ∀ᵐ y ∂volume.restrict (Later t), δ ≤ u i y ∧ u i y ≤ C) →
    (∀ i, ∀ t ∈ Ioo (0:ℝ) 1, Graph (spaceTime Ω (1-t))
      (fun y => u i (y+(0,t))) (fun y => g i (y+(0,t)))) →
    (∀ i, ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      Evol (1-t) (fun x => u i (x,t)) (fun y => u i (y+(0,t)))
        (fun y k => (1+u (!i) (y+(0,t)))*g i (y+(0,t)) k)) →
    ∃ (x : Bool → X → ℝ) (h : Bool → F),
      (∀ i, x i =ᵐ[μ] u i ∧ h i =ᵐ[μ] g i) ∧
      Reg (x false + x true) (h false + h true) ∧
      Reg (x false - x true) (h false - h true) ∧
      PM (h false - h true) ∧ Margin (x false + x true) (x false - x true) ∧
      (∀ i, ContinuousOn (x i) Y ∧ ContinuousOn (h i) Y)) → base := by
  intro X Y μ F V ct data ini M S D Diff R Cost J En Ent Evol Good Graph Cyl Mor Slab Later Dist Hol LH Lip Reg PM Margin Stable Case base hreg
  obtain ⟨u,g,h⟩ := h3 N Ω a hΩ ha
  have dg (x : Bool → X → ℝ) (f : Bool → F)
      (he : ∀ i, x i =ᵐ[μ] u i ∧ f i =ᵐ[μ] g i) :=
    diagonal_good hΩ a ha u g x f (fun i => by
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := h i
      exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩) (h true).2.2.2.2.2.2.2.2.2.2 he
  by_cases hz : ∃ i, (∫ x in Ω, a i x) = 0
  · obtain ⟨i,hi⟩ := hz
    have he := (h i).2.2.2.2.2.2.1 hi
    obtain ⟨L,hl⟩ := dg u g (fun _ => ⟨EventuallyEq.rfl,EventuallyEq.rfl⟩)
    refine ⟨_,_,_,_,_,L,Or.inr ⟨hl,?_⟩⟩
    filter_upwards [he] with y hy
    ext j
    cases i <;> simp [hy.1,hy.2]
  · have hm (i) : 0 < ∫ x in Ω, a i x :=
      lt_of_le_of_ne (setIntegral_nonneg hΩ.1.measurableSet (ha i).1)
        (Ne.symm fun h₀ => hz ⟨i,h₀⟩)
    obtain ⟨x,f,hx,hs,hd,hb,hM,hc⟩ := hreg u g (by
      intro i t ht
      obtain ⟨δ,C,hδ,hh⟩ := (h i).2.2.2.2.2.2.2.1 t ht
      exact ⟨δ,C,hδ,hh.mono fun y hy => ⟨hy.2.2 (hm i),hy.2.1⟩⟩)
      (fun i => (h i).2.2.2.2.2.2.2.2.1)
      (fun i => (h i).2.2.2.2.2.2.2.2.2.1.mono fun t ht => ht.2.2)
    obtain ⟨L,hl⟩ := dg x f hx
    refine ⟨_,_,_,_,_,L,Or.inl ⟨hl,hs,hd,hb,hM,?_⟩⟩
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (N+1) => ℝ)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro k
    exact (continuousOn_const (c := (2:ℝ))).mul
      (((hc true).1.mul (continuousOn_pi.mp (hc false).2 k)).sub
        ((hc false).1.mul (continuousOn_pi.mp (hc true).2 k)))

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Time translation and a one-dimensional weak fundamental theorem.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

variable {N : ℕ} {Ω : Set (E (N+1))} {φ : E (N+1) × ℝ → ℝ} {a b : ℝ}

lemma volume_st (N : ℕ) :
    (volume : Measure (E (N+1) × ℝ)).IsAddHaarMeasure := by
  change ((volume : Measure (E (N+1))).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance

lemma shift_fderiv (hφ : ContDiff ℝ 1 φ) (w p : E (N+1) × ℝ) :
    fderiv ℝ (fun x => φ (x+w)) p = fderiv ℝ φ (p+w) := by
  have h := ((hφ.differentiable one_ne_zero) (p+w)).hasFDerivAt.comp p
    ((hasFDerivAt_id (𝕜 := ℝ) p).add_const w)
  exact h.fderiv

lemma shift_integral (u : E (N+1) × ℝ → ℝ) (S : Set (E (N+1) × ℝ)) (w : E (N+1) × ℝ) :
    (∫ x in S, u (x+w)) = ∫ x in (fun y => y+w) '' S, u x := by
  let := volume_st N
  exact ((measurePreserving_add_right volume w).setIntegral_image_emb
    (MeasurableEquiv.addRight w).measurableEmbedding u S).symm

lemma timeTranslate_partialT (hφ : ContDiff ℝ 1 φ) (a : ℝ) :
    partialT (fun p => φ (p+(0,a))) = fun p => partialT φ (p+(0,a)) := by
  funext p
  unfold partialT
  rw [shift_fderiv hφ]

lemma timeTranslate_partialX (hφ : ContDiff ℝ 1 φ) (a : ℝ) :
    partialX (fun p => φ (p+(0,a))) = fun p => partialX φ (p+(0,a)) := by
  funext p i
  unfold partialX
  rw [shift_fderiv hφ]

lemma timeTranslate_window (Ω : Set (E (N+1))) (a b : ℝ) :
    (fun p => p + ((0,a) : E (N+1) × ℝ)) '' spaceTime Ω (b-a) = Ω ×ˢ Ioo a b := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    simp only [Prod.fst_add,Prod.snd_add,add_zero,mem_prod,mem_Ioo]
    exact ⟨hq.1,by linarith [hq.2.1],by linarith [hq.2.2]⟩
  · intro hp
    refine ⟨p - (0,a),?_,sub_add_cancel _ _⟩
    simp only [spaceTime,Prod.fst_sub,Prod.snd_sub,sub_zero,mem_prod,mem_Ioo]
    exact ⟨hp.1,by linarith [hp.2.1],by linarith [hp.2.2]⟩

lemma timeTranslate_integral (Ω : Set (E (N+1))) (a b : ℝ) (f : E (N+1) × ℝ → ℝ) :
    (∫ p in spaceTime Ω (b-a), f (p+(0,a))) = ∫ p in Ω ×ˢ Ioo a b, f p := by
  rw [shift_integral, timeTranslate_window]


lemma timeTranslate_map (Ω : Set (E (N+1))) (a b : ℝ) :
    MeasurePreserving (fun p => p+((0,a) : E (N+1) × ℝ)) (volume.restrict (spaceTime Ω (b-a)))
      (volume.restrict (Ω ×ˢ Ioo a b)) := by
  let := volume_st N
  have h := (measurePreserving_add_right volume ((0,a) : E (N+1) × ℝ)).restrict_image_emb
    (MeasurableEquiv.addRight _).measurableEmbedding (spaceTime Ω (b-a))
  rw [timeTranslate_window] at h
  exact h

lemma timeTranslate_inverse_map (Ω : Set (E (N+1))) (a b : ℝ) :
    MeasurePreserving (fun p => p+((0,-a) : E (N+1) × ℝ)) (volume.restrict (Ω ×ˢ Ioo a b))
      (volume.restrict (spaceTime Ω (b-a))) := by
  let := volume_st N
  have h := (measurePreserving_add_right volume ((0,-a) : E (N+1) × ℝ)).restrict_image_emb
    (MeasurableEquiv.addRight _).measurableEmbedding (Ω ×ˢ Ioo a b)
  have hs : (fun p => p+((0,-a) : E (N+1) × ℝ)) '' (Ω ×ˢ Ioo a b) = spaceTime Ω (b-a) := by
    rw [← timeTranslate_window, Set.image_image]
    simp only [add_assoc, Prod.mk_add_mk, add_neg_cancel, add_zero, Prod.mk_zero_zero]
    exact image_id _
  rw [hs] at h
  exact h


lemma shift_forward {t : ℝ} {p : E (N+1) × ℝ} (hp : p ∈ spaceTime Ω (1-t)) :
    p+(0,t) ∈ Ω ×ˢ Ioo t 1 :=
  timeTranslate_window Ω t 1 ▸ mem_image_of_mem _ hp

lemma late_inclusion {t : ℝ} (ht : 0 ≤ t) :
    Ω ×ˢ Ioo t 1 ⊆ spaceTime Ω 1 := prod_mono Subset.rfl (Ioo_subset_Ioo_left ht)

lemma shift_back {t : ℝ} {p : E (N+1) × ℝ} (hp : p ∈ Ω ×ˢ Ioo t 1) :
    p-(0,t) ∈ spaceTime Ω (1-t) := by
  simp only [spaceTime,mem_prod,Prod.fst_sub,Prod.snd_sub,sub_zero,mem_Ioo]
  exact ⟨hp.1,sub_pos.mpr hp.2.1,sub_lt_sub_right hp.2.2 t⟩

lemma shift_slab {t a : ℝ} {p : E (N+1) × ℝ} (hp : p ∈ closure Ω ×ˢ Icc a (1-t)) :
    p+(0,t) ∈ closure Ω ×ˢ Icc (a+t) 1 := by
  simp only [Prod.fst_add,Prod.snd_add,add_zero,mem_prod,mem_Icc]
  exact ⟨hp.1,add_le_add_left hp.2.1 t,by linarith [hp.2.2]⟩

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

variable {a b c : ℝ} {m n : ℝ → ℝ}

lemma ac_constant {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (x : A) (a b : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => x) a b :=
  contDiff_const.contDiffOn.absolutelyContinuousOnInterval

lemma primitive_by_parts (hab : a < b) (hn : IntegrableOn n (Ioo a b))
    (c : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hz : η b = 0) :
    (∫ t in Ioo a b, (c - ∫ s in a..t, n s) * deriv η t) =
      (∫ t in Ioo a b, n t * η t) - c * η a := by
  let f := fun t => c - ∫ s in a..t, n s
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hn
  have hf : AbsolutelyContinuousOnInterval f a b := (ac_constant c a b).fun_sub (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have h := hf.integral_mul_deriv_eq_deriv_mul hη.contDiffOn.absolutelyContinuousOnInterval
  rw [hz, mul_zero, show f a = c by simp [f], intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo] at h
  have he : (∫ t in Ioo a b, deriv f t * η t) = -(∫ t in Ioo a b, n t * η t) := by
    rw [← integral_neg]
    apply integral_congr_ae
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hi.ae_hasDerivAt_integral] with t ht ht'
    have hd : HasDerivAt f (-n t) t :=
      (ht (Icc_subset_uIcc (Ioo_subset_Icc_self ht')) a left_mem_uIcc).const_sub c
    rw [hd.deriv, neg_mul]
  rw [he] at h
  exact h.trans (by ring)

lemma continuous_primitive {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    ContDiff ℝ 1 (fun t => ∫ s in a..t, f s) ∧ deriv (fun t => ∫ s in a..t, f s) = f := by
  have hd (t : ℝ) : HasDerivAt (fun t => ∫ s in a..t, f s) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have he := funext (fun t => (hd t).deriv)
  exact ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, by rw [he]; exact hf⟩,
    he⟩

lemma scalar_moment (hab : a < b) (hm : IntegrableOn m (Ioo a b))
    (hn : IntegrableOn n (Ioo a b))
    (h : ∀ η, ContDiff ℝ 1 η → η b = 0 →
      (∫ t in Ioo a b, m t * deriv η t) = (∫ t in Ioo a b, n t * η t) - c * η a) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), m t = c - ∫ s in a..t, n s := by
  let f := fun t => c - ∫ s in a..t, n s
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hn
  have hf : AbsolutelyContinuousOnInterval f a b := (ac_constant c a b).fun_sub (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hf' : IntegrableOn f (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hf.continuousOn.intervalIntegrable
  have hz : ∀ᵐ t ∂volume.restrict (Ioo a b), (m-f) t = 0 := by
    have hi' := (hm.sub hf').integrableOn (s := Ioo a b)
    have hz := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      hi'.locallyIntegrableOn (by
        intro g hg _ _
        obtain ⟨hη,hη'⟩ := continuous_primitive hg.continuous b
        have he := (h _ hη (by simp)).trans
          (primitive_by_parts hab hn c hη (by simp)).symm
        rw [hη'] at he
        have hmul (w : ℝ → ℝ) (hw : IntegrableOn w (Ioo a b)) :
            IntegrableOn (fun t => w t * g t) (Ioo a b) :=
          hw.mul_continuousOn_of_subset hg.continuous.continuousOn measurableSet_Ioo
            isCompact_Icc Ioo_subset_Icc_self
        change (∫ t in Ioo a b, m t * g t) = ∫ t in Ioo a b, f t * g t at he
        simp only [Pi.sub_apply, smul_eq_mul, mul_comm (g _), sub_mul]
        rw [integral_sub (hmul m hm) (hmul f hf'), he, sub_self])
    filter_upwards [hz,ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))]
      with t ht ht'
    exact ht ht'
  exact hz.mono fun _ h' => sub_eq_zero.mp h'

variable {N : ℕ} {Ω : Set (E (N+1))} {u : E (N+1) × ℝ → ℝ}

lemma spatial_prod_eq {I : Set ℝ} :
    (volume : Measure (E (N+1) × ℝ)).restrict (Ω ×ˢ I) =
      (volume.restrict Ω).prod (volume.restrict I) := by
  rw [Measure.prod_restrict]
  rfl

lemma time_integral_of_product {I : Set ℝ} (hu : IntegrableOn u (Ω ×ˢ I)) :
    IntegrableOn (fun t => ∫ x in Ω, u (x,t)) I := by
  unfold IntegrableOn at hu
  rw [spatial_prod_eq] at hu
  exact hu.integral_prod_right

lemma window_separate {I : Set ℝ} (h : IntegrableOn u (Ω ×ˢ I)) :
    (∫ p in Ω ×ˢ I, u p) = ∫ t in I, ∫ x in Ω, u (x,t) := by
  unfold IntegrableOn at h
  rw [spatial_prod_eq] at h ⊢
  exact integral_prod_symm _ h
lemma time_separate {I : Set ℝ} {f : E (N+1) × ℝ → ℝ} {z : ℝ → ℝ}
    (hu : IntegrableOn u (Ω ×ˢ I)) (h : ∀ p, u p = f p * z p.2) :
    (∫ p in Ω ×ˢ I, u p) = ∫ t in I, (∫ x in Ω, f (x,t)) * z t := by
  unfold IntegrableOn at hu
  rw [spatial_prod_eq] at hu ⊢
  rw [integral_prod_symm _ hu]
  apply integral_congr_ae
  filter_upwards with t
  simp_rw [h, integral_mul_const]

lemma stable_slice_mem (hΩ : IsBoundedLipschitzDomain Ω) {t : ℝ}
    (hc : ContinuousOn u (closure Ω ×ˢ Icc t 1)) (ht : t ≤ 1) :
    MemLp (fun x => u (x,t)) 2 (volume.restrict Ω) := by
  have hs : ContinuousOn (fun x => u (x,t)) (closure Ω) :=
    hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hx,le_rfl,ht⟩)
  have hh : MemLp (fun x => u (x,t)) 2 (volume.restrict (closure Ω)) := by
    rw [memLp_two_iff_integrable_sq (hs.aestronglyMeasurable isClosed_closure.measurableSet)]
    exact (hs.pow 2).integrableOn_compact hΩ.2.2.1.isCompact_closure
  exact hh.mono_measure (Measure.restrict_mono subset_closure le_rfl)

lemma stable_integral_cont (hΩ : IsBoundedLipschitzDomain Ω)
    (hz : ∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (closure Ω ×ˢ Icc t 1)) :
    ContinuousOn (fun t => ∫ x in Ω, u (x,t)) (Ioo 0 1) := by
  intro t ht
  let τ := t/2
  have hτ : τ ∈ Ioo (0:ℝ) 1 := ⟨half_pos ht.1,(half_lt_self ht.1).trans ht.2⟩
  have hU := hz τ hτ
  obtain ⟨C,hC⟩ := (hΩ.2.2.1.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hU
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.2.2.1.measure_lt_top.ne
  have ha : ∀ᵐ x ∂volume.restrict Ω, x ∈ closure Ω :=
    ae_mono (Measure.restrict_mono subset_closure le_rfl)
      (ae_restrict_mem isClosed_closure.measurableSet)
  have hc : ContinuousOn (fun s => ∫ x in Ω, u (x,s)) (Ioo τ 1) := by
    refine continuousOn_of_dominated (F := fun s x => u (x,s)) (bound := fun _ => C)
      (fun s hs => (stable_slice_mem hΩ (hz s ⟨hτ.1.trans hs.1,hs.2⟩) hs.2.le).1)
      ?_ (integrable_const _) ?_
    · intro s hs
      exact ha.mono fun x hx => hC (x,s) ⟨hx,hs.1.le,hs.2.le⟩
    · exact ha.mono fun x hx =>
        hU.comp (continuousOn_const.prodMk continuousOn_id)
          (fun _ hs => ⟨hx,hs.1.le,hs.2.le⟩)
  exact (hc.continuousAt (Ioo_mem_nhds (half_lt_self ht.1) ht.2)).continuousWithinAt

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Recover each positive-time trace using continuous representatives.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 1500000 in
lemma positive_window {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Flo := fun (j : F) => ∀ k, Integrable (fun p => j p k) μ
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    ∀ {u : X → ℝ} {v : F} {c : E (N+1) → ℝ},
    Integrable u μ → Flo v → Evol 1 c u v →
    (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab t 1)) →
    ∀ t ∈ Ioo (0:ℝ) 1, ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,1) = 0) →
    (∫ y in Later t, u y*partialT φ y) =
      (∫ y in Later t, ∑ i, v y i*partialX φ y i) - (∫ x in Ω, u (x,t)*φ (x,t)) := by
  intro X Y μ F Evol Flo Slab Later u v c hu hv hP hc a ha φ hφ ht
  let C := ∫ x in Ω, c x * φ (x,0)
  let F₀ := fun p : X => ∑ i, v p i * partialX φ p i
  let w := fun p : X => F₀ p - u p * partialT φ p
  have hv' : IntegrableOn F₀ Y :=
    integrable_finsetSum _ fun i _ => bounded_pair hΩ (hv i) (ct_partialX hφ i)
  have hu' := bounded_pair hΩ hu (ct_partialT hφ)
  have hw : IntegrableOn w Y := hv'.sub hu'
  have hi := time_integral_of_product hw
  have eqC : (∫ y in Y, w y) = C := by
    unfold w F₀ C Y
    rw [integral_sub hv' hu',hP φ hφ ht]
    ring
  have hm : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), (∫ x in Ω, u (x,t)*φ (x,t)) =
      C - ∫ s in (0:ℝ)..t, ∫ x in Ω, w (x,s) := by
    have htest := bounded_pair hΩ hu hφ.continuous
    apply scalar_moment zero_lt_one (time_integral_of_product htest) hi
    intro η hη _
    let ψ : X → ℝ := φ * (η ∘ Prod.snd)
    have hs : ContDiff ℝ 1 ψ := hφ.mul (hη.comp contDiff_snd)
    have he := hP ψ hs (fun x hx => by simp [ψ,ht x hx])
    have hst := bounded_pair hΩ hu (ct_partialT hs)
    have hsf : IntegrableOn (fun p => ∑ i, v p i * partialX ψ p i) Y :=
      integrable_finsetSum _ fun i _ => bounded_pair hΩ (hv i) (ct_partialX hs i)
    have he' : (∫ p in Y, ((∑ i, v p i * partialX ψ p i) - u p * partialT ψ p)) = C*η 0 := by
      rw [integral_sub hsf hst,he]
      unfold ψ C
      simp only [Pi.mul_apply,Function.comp_apply,← mul_assoc,integral_mul_const]
      ring
    have eq (p : X) :
        (∑ i, v p i * partialX ψ p i) - u p*partialT ψ p =
          w p * η p.2 - (u p * φ p)*deriv η p.2 := by
      have hp := (hφ.differentiable one_ne_zero p).hasFDerivAt.mul
        (((hη.differentiable one_ne_zero p.2).hasDerivAt.hasFDerivAt).comp p
          (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
      have hX (k) : partialX ψ p k = partialX φ p k * η p.2 := by
        unfold partialX ψ
        rw [hp.fderiv]
        simp [mul_comm]
      have hT : partialT ψ p = partialT φ p * η p.2 + φ p * deriv η p.2 := by
        unfold partialT ψ
        rw [hp.fderiv]
        simp [mul_comm,add_comm]
      simp only [hX,hT,w,F₀,← mul_assoc,← Finset.sum_mul]
      ring
    have h₃ := bounded_pair hΩ htest ((hη.continuous_deriv le_rfl).comp continuous_snd)
    have h₄ := bounded_pair hΩ hw (hη.continuous.comp continuous_snd)
    simp only [Function.comp_def] at h₃ h₄
    simp_rw [eq] at he'
    rw [integral_sub h₄ h₃,spaceTime,time_separate h₄ (f := w) (z := η) (fun _ => rfl),
      time_separate h₃ (f := fun p => u p * φ p) (z := deriv η) (fun _ => rfl)] at he'
    linarith only [he']
  have hc₁ := stable_integral_cont hΩ (u := fun p => u p * φ p)
    (fun t h => (hc t h).mul hφ.continuous.continuousOn)
  have hh := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hi
  have hc₂ := (hh.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  rw [uIcc_of_le (zero_le_one' ℝ)] at hc₂
  have hx : (∫ x in Ω, u (x,a) * φ (x,a)) =
      C - ∫ t in (0:ℝ)..a, ∫ x in Ω, w (x,t) :=
    Measure.eqOn_open_of_ae_eq hm isOpen_Ioo hc₁
      (continuousOn_const.sub (hc₂.mono Ioo_subset_Icc_self)) ha
  have hw' : Later a ⊆ Y := late_inclusion ha.1.le
  have hl := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.1.le).mpr
    (hi.mono_set (Ioo_subset_Ioo le_rfl ha.2.le))
  have hr := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.2.le).mpr
    (hi.mono_set (Ioo_subset_Ioo ha.1.le (le_refl (1:ℝ))))
  unfold Y spaceTime at eqC
  have he := intervalIntegral.integral_add_adjacent_intervals hl hr
  rw [intervalIntegral.integral_of_le ha.2.le,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,
    ← window_separate (hw.mono_set hw'),← window_separate hw,eqC] at he
  have h₄ : (∫ p in Later a, w p) = ∫ x in Ω, u (x,a) * φ (x,a) := by
    rw [hx]
    unfold Later
    linarith only [he]
  unfold w F₀ at h₄
  rw [integral_sub (hv'.mono_set hw') (hu'.mono_set hw')] at h₄
  linarith only [h₄]

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Shift weak identities and glue the early and late intervals.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

lemma time_equation_iff {N : ℕ} {Ω : Set (E (N+1))}  :
    let X := E (N+1) × ℝ
    let F := X → Fin (N+1) → ℝ
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    ∀ {u : X → ℝ} {v : F} {t : ℝ} {c : E (N+1) → ℝ},
    Evol (1-t) c (fun y => u (y+(0,t))) (fun y => v (y+(0,t))) ↔
    ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,1) = 0) →
    (∫ y in Later t, u y*partialT φ y) =
      (∫ y in Later t, ∑ i, v y i*partialX φ y i) - (∫ x in Ω, c x*φ (x,t)) := by
  intro X F Evol Later u v t c
  have hmk (x : E (N+1)) (v w : ℝ) : ((x,v) + (0,w) : X) = (x,v+w) := Prod.ext (add_zero x) rfl
  constructor
  · intro h φ hφ he
    have hψ : ContDiff ℝ 1 (fun p : E (N+1) × ℝ => φ (p+(0,t))) :=
      hφ.comp (contDiff_id.add contDiff_const)
    have hp := h _ hψ (fun x hx => by simp [hmk,he x hx])
    rw [timeTranslate_partialX hφ,timeTranslate_partialT hφ] at hp
    unfold Later
    rw [← timeTranslate_integral Ω t 1,← timeTranslate_integral Ω t 1]
    simpa only [hmk,add_zero,zero_add] using hp
  · intro h φ hφ he
    have hψ : ContDiff ℝ 1 (fun p : E (N+1) × ℝ => φ (p+(0,-t))) :=
      hφ.comp (contDiff_id.add contDiff_const)
    have hp := h _ hψ (fun x hx => by simpa [hmk,sub_eq_add_neg] using he x hx)
    unfold Later at hp
    rw [← timeTranslate_integral Ω t 1,← timeTranslate_integral Ω t 1] at hp
    rw [timeTranslate_partialX hφ,timeTranslate_partialT hφ] at hp
    simpa only [add_assoc,hmk,
      add_neg_cancel,add_zero,Prod.mk_zero_zero] using hp

set_option maxHeartbeats 600000 in
lemma spliced_law {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Flo := fun (j : F) => ∀ k, Integrable (fun p => j p k) μ
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    ∀ {s u : X → ℝ} {f v : F} {t : ℝ} {c : E (N+1) → ℝ},
    t ∈ Ioo (0:ℝ) 1 → Integrable s μ → Flo f → Evol 1 c s f →
    (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn s (Slab t 1)) →
    Integrable u μ → Flo v → (∀ᵐ y ∂μ, y.2 ≤ t → u y = s y ∧ v y = f y) →
    Evol (1-t) (fun x => s (x,t)) (fun y => u (y+(0,t))) (fun y => v (y+(0,t))) →
    Evol 1 c u v := by
  intro X Y μ F Evol Flo Slab s u f v t c ht hs hf hP hc hu hv he hR φ hφ h₀
  let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
  have h₁ := hP φ hφ h₀
  have h₂ := positive_window hΩ hs hf hP hc t ht φ hφ h₀
  have h₃ := (time_equation_iff (Ω := Ω) (t := t) (u := u) (v := v)).mp hR φ hφ h₀
  have hm : MeasurableSet (Later t) := hΩ.1.measurableSet.prod measurableSet_Ioo
  have hm' : MeasurableSet Y := hΩ.1.measurableSet.prod measurableSet_Ioo
  have hsub : Later t ⊆ Y := late_inclusion ht.1.le
  have hg : ∀ᵐ y ∂volume.restrict (Y \ Later t), u y = s y ∧ v y = f y := by
    filter_upwards [ae_restrict_mem (μ := volume) (hm'.diff hm),
      ae_mono (Measure.restrict_mono (sdiff_subset (t := Later t)) le_rfl) he] with y hy hy'
    apply hy'
    exact le_of_not_gt (fun hh => hy.2 ⟨hy.1.1,hh,hy.1.2.2⟩)
  have hh := integral_congr_ae (show (fun y => u y * partialT φ y)
      =ᵐ[volume.restrict (Y \ Later t)] (fun y => s y * partialT φ y) from
    hg.mono fun y hy => by simp only [hy.1])
  have hf' := integral_congr_ae (show (fun y => ∑ i, v y i * partialX φ y i)
      =ᵐ[volume.restrict (Y \ Later t)] (fun y => ∑ i, f y i * partialX φ y i) from
    hg.mono fun y hy => by simp only [hy.2])
  have hi (w : F) (hw : Flo w) : IntegrableOn (fun y => ∑ i, w y i * partialX φ y i) Y :=
    integrable_finsetSum _ fun i _ => bounded_pair hΩ (hw i) (ct_partialX hφ i)
  rw [setIntegral_sdiff hm (bounded_pair hΩ hu (ct_partialT hφ)) hsub,
    setIntegral_sdiff hm (bounded_pair hΩ hs (ct_partialT hφ)) hsub] at hh
  rw [setIntegral_sdiff hm (hi v hv) hsub,setIntegral_sdiff hm (hi f hf) hsub] at hf'
  linarith only [h₁,h₂,h₃,hh,hf']

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal ContDiff
noncomputable section

namespace PriceBridge

theorem pulse_modify {X F : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] [NormedAddCommGroup F] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {Y K : Set X} (hm : MeasurableSet Y) (hk : IsCompact K)
    {f u : X → F} (hf : IntegrableOn f Y μ) (hu : ContinuousOn u K)
    (hout : ∀ y ∈ Y, y ∉ K → u y = f y) : IntegrableOn u Y μ := by
  have h : IntegrableOn u (Y \ K) μ := by
    refine (hf.mono_set sdiff_subset).congr_fun ?_ (hm.diff hk.measurableSet)
    exact fun y hy => (hout y hy.1 hy.2).symm
  exact ((integrableOn_union.mpr ⟨hu.integrableOn_compact hk,h⟩) :
    IntegrableOn u (K ∪ (Y \ K)) μ).mono_set (by grind)

theorem pulse_restrict {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Y K : Set X} (hm : MeasurableSet Y) (hk : MeasurableSet K)
    (hsub : K ⊆ Y) {f : X → ℝ} (h : ∀ y ∈ Y, y ∉ K → f y = 0) :
    (∫ y in Y, f y ∂μ) = ∫ y in K, f y ∂μ := by
  calc
    _ = ∫ y in Y, K.indicator f y ∂μ := by
      apply setIntegral_congr_fun hm
      intro x hx
      by_cases hk' : x ∈ K
      · exact (indicator_of_mem hk' f).symm
      · rw [indicator_of_notMem hk',h x hx hk']
    _ = _ := by rw [setIntegral_indicator hk,inter_eq_self_of_subset_right hsub]

lemma pulse_weighted_modify {X F : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] [NormedAddCommGroup F] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {Y K : Set X} (hm : MeasurableSet Y) (hk : IsCompact K) {s u : X → ℝ} {q w : X → F}
    (hw : IntegrableOn (fun y => (1+1/s y)*‖q y‖) Y μ)
    (hu : ContinuousOn u K) (hp : ContinuousOn w K)
    (hpos : ∀ y ∈ K, 0 < u y) (hout : ∀ y ∈ Y, y ∉ K → u y = s y ∧ w y = q y) :
    IntegrableOn (fun y => (1+1/u y)*‖w y‖) Y μ := by
  refine pulse_modify hm hk hw ?_ ?_
  · exact (continuousOn_const.add
      (continuousOn_const.div hu (fun y hy => (hpos y hy).ne'))).mul hp.norm
  · intro y hy h
    rw [(hout y hy h).1,(hout y hy h).2]

lemma pulse_off {N : ℕ} {K : Set (E (N+1) × ℝ)}
    (hk : IsCompact K) {a : E (N+1) × ℝ → Fin (N+1) → ℝ} (ha : ∀ y ∉ K, a y = 0)
    {y : E (N+1) × ℝ} (hy : y ∉ K) :
    let D := fun z => ∑ i, partialX (a · i) z i
    D y = 0 ∧ partialX D y = 0 ∧ ∀ i, partialT (a · i) y = 0 := by
  have h (z : E (N+1) × ℝ) (hz : z ∉ K) (i : Fin (N+1)) :
      fderiv ℝ (a · i) z = 0 := by
    have hu : (a · i) =ᶠ[𝓝 z] (fun _ => (0:ℝ)) :=
      (hk.isClosed.isOpen_compl.eventually_mem hz).mono (fun _ h => congrFun (ha _ h) i)
    rw [hu.fderiv_eq]
    simp
  have hb : (fun z => ∑ i, partialX (a · i) z i) =ᶠ[𝓝 y] (fun _ => (0:ℝ)) := by
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hy] with z hz
    exact Finset.sum_eq_zero (fun i _ => by rw [partialX,h z hz]; rfl)
  refine ⟨hb.eq_of_nhds,?_,fun i => ?_⟩
  · funext i
    rw [partialX,hb.fderiv_eq]
    simp
  · rw [partialT,h y hy]; rfl

lemma pulse_div_smooth {N : ℕ} {a : E (N+1) × ℝ → Fin (N+1) → ℝ}
    (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun y => ∑ i, partialX (a · i) y i) := by
  refine ContDiff.sum fun i _ => ?_
  have hf : ContDiff ℝ ∞ (fderiv ℝ (a · i)) := (contDiff_pi.mp ha i).fderiv_right (by simp)
  exact hf.clm_apply
    (contDiff_const (c := (EuclideanSpace.single i 1,(0:ℝ))))

lemma pulse_differentiated {N : ℕ} {h : E (N+1) × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    Continuous (partialX h) := by
  apply continuous_pi
  intro j
  exact (hh.continuous_fderiv (by simp)).clm_apply continuous_const

lemma pulse_weighted_frozen {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsOpen Ω)
    {K : Set (E (N+1) × ℝ)} (hk : IsCompact K)
    {s d u e : E (N+1) × ℝ → ℝ} {g b v c : E (N+1) × ℝ → Fin (N+1) → ℝ}
    {q : E (N+1) × ℝ → E (N+1)} {a : E (N+1) × ℝ → Fin (N+1) → ℝ}
    (ha : ContDiff ℝ ∞ a) (ha₀ : ∀ y ∉ K, a y = 0)
    (hs : ContinuousOn s K) (hd : ContinuousOn d K) (hg : ContinuousOn g K)
    (hb : ContinuousOn b K) (hq : ContinuousOn q K)
    (hu : ContinuousOn u K) (he : ContinuousOn e K) (hv : ContinuousOn v K)
    (hc : ContinuousOn c K) (hpos : ∀ y ∈ K, 0 < u y)
    (hoff : ∀ y ∈ spaceTime Ω 1, y ∉ K → u y = s y ∧ e y = d y ∧ v y = g y ∧ c y = b y)
    (hw : IntegrableOn (fun y => (1+1/s y)*‖q y‖) (spaceTime Ω 1)) :
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let p := fun y => WithLp.toLp 2 (fun i => q y i + partialT (a · i) y +
      M (-s y) (-d y) (b y i) (g y i) - M (-u y) (-e y) (c y i) (v y i))
    ContinuousOn p K ∧ IntegrableOn (fun y => (1+1/u y)*‖p y‖) (spaceTime Ω 1) := by
  intro M p
  have hp : ContinuousOn p K := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (N+1) => ℝ)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    have hj := (PiLp.continuous_apply 2 _ i).comp_continuousOn hq
    have ht : Continuous (fun y => partialT (a · i) y) :=
      ((contDiff_pi.mp ha i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hm : Continuous (Function.uncurry (fun x : ℝ × ℝ => fun y : ℝ × ℝ =>
        M (-x.1) (-x.2) y.2 y.1)) := by
      unfold Function.uncurry M
      fun_prop
    exact ((hj.add ht.continuousOn).add
      (hm.comp_continuousOn ((hs.prodMk hd).prodMk
        ((continuousOn_pi.mp hg i).prodMk (continuousOn_pi.mp hb i))))).sub
      (hm.comp_continuousOn ((hu.prodMk he).prodMk
        ((continuousOn_pi.mp hv i).prodMk (continuousOn_pi.mp hc i))))
  refine ⟨hp,pulse_weighted_modify (hΩ.prod isOpen_Ioo).measurableSet hk hw hu hp hpos ?_⟩
  intro y hy h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hoff y hy h
  refine ⟨h₁,?_⟩
  ext i
  change q y i + partialT (a · i) y +
    M (-s y) (-d y) (b y i) (g y i) - M (-u y) (-e y) (c y i) (v y i) = _
  rw [(pulse_off hk ha₀ h).2.2,h₁,h₂,h₃,h₄,add_zero,add_sub_cancel_right]


end PriceBridge
end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Commutation of the mixed derivatives for a compactly supported potential.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

open scoped ContDiff
open ContinuousLinearMap
variable {N : ℕ} {Ω : Set (E (N+1))} {φ ψ : E (N+1) × ℝ → ℝ} {S : Set (E (N+1) × ℝ)}

lemma local_test_partial_zero (h : tsupport φ ⊆ S) {p : E (N+1) × ℝ} (hp : p ∉ S) :
    fderiv ℝ φ p = 0 := by
  exact not_ne_iff.mp (fun hn => hp (h (tsupport_fderiv_subset ℝ (subset_tsupport _ hn))))

lemma repair_ibp (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ spaceTime Ω 1) (v : (E (N+1) × ℝ)) :
    (∫ p in spaceTime Ω 1, φ p * fderiv ℝ ψ p v) =
      -∫ p in spaceTime Ω 1, fderiv ℝ φ p v * ψ p := by
  have hd : HasCompactSupport (fun p => fderiv ℝ φ p v) :=
    (hc.fderiv ℝ).comp_left (g := fun f : (E (N+1) × ℝ) →L[ℝ] ℝ => f v) rfl
  have h₁ : Continuous (fun p => fderiv ℝ φ p v) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₂ : Continuous (fun p => fderiv ℝ ψ p v) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hz (p) (hp : p ∉ spaceTime Ω 1) : φ p = 0 :=
    not_ne_iff.mp (fun hn => hp (hs (subset_tsupport φ hn)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := fun p => φ p * fderiv ℝ ψ p v) (fun p hp => by rw [hz p hp,zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := fun p => fderiv ℝ φ p v * ψ p) (fun p hp => by
      rw [local_test_partial_zero hs hp,zero_apply,zero_mul])]
  let := volume_st N
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := v) (f := φ) (g := ψ)
    ((h₁.mul hψ.continuous).integrable_of_hasCompactSupport (hd.mul_right))
    ((hφ.continuous.mul h₂).integrable_of_hasCompactSupport (hc.mul_right))
    ((hφ.continuous.mul hψ.continuous).integrable_of_hasCompactSupport (hc.mul_right))
    (fun p _ => hφ.differentiable one_ne_zero p)
    (fun p _ => hψ.differentiable one_ne_zero p)

lemma repair_diff (hφ : ContDiff ℝ 2 φ) (v : (E (N+1) × ℝ)) :
    ContDiff ℝ 1 (fun p => fderiv ℝ φ p v) :=
  (hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

lemma repair_diff_support (φ : (E (N+1) × ℝ) → ℝ) (v : (E (N+1) × ℝ)) :
    tsupport (fun p => fderiv ℝ φ p v) ⊆ tsupport φ :=
  (tsupport_comp_subset (g := fun f : (E (N+1) × ℝ) →L[ℝ] ℝ => f v) rfl _).trans
    (tsupport_fderiv_subset ℝ)

lemma repair_diff_compact (hc : HasCompactSupport φ) (v : (E (N+1) × ℝ)) :
    HasCompactSupport (fun p => fderiv ℝ φ p v) :=
  (hc.fderiv ℝ).comp_left (g := fun f : (E (N+1) × ℝ) →L[ℝ] ℝ => f v) rfl

lemma repair_mixed (hφ : ContDiff ℝ 2 φ) (p v w : (E (N+1) × ℝ)) :
    fderiv ℝ (fun z => fderiv ℝ φ z v) p w =
      fderiv ℝ (fun z => fderiv ℝ φ z w) p v := by
  have h : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have h' := h.differentiable one_ne_zero p
  rw [fderiv_clm_apply h' (differentiableAt_const v),
    fderiv_clm_apply h' (differentiableAt_const w)]
  simp only [fderiv_const_apply,add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,map_zero,zero_add]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq w v

lemma repair_mixed_integral (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ spaceTime Ω 1) (v w : (E (N+1) × ℝ)) :
    (∫ p in spaceTime Ω 1, fderiv ℝ φ p v * fderiv ℝ ψ p w) =
      ∫ p in spaceTime Ω 1, fderiv ℝ φ p w * fderiv ℝ ψ p v := by
  rw [repair_ibp (repair_diff hφ v) hψ (repair_diff_compact hc v)
    ((repair_diff_support _ v).trans hs) w,
    repair_ibp (repair_diff hφ w) hψ (repair_diff_compact hc w)
    ((repair_diff_support _ w).trans hs) v]
  simp_rw [repair_mixed hφ _ v w]

set_option maxHeartbeats 650000 in
lemma pulse_law {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Flo := fun (j : F) => ∀ k, Integrable (fun p => j p k) μ
    let div := fun (a : F) (p : X) => ∑ i, partialX (fun y => a y i) p i
    let vel := fun (a : F) (p : X) (i : Fin (N+1)) => partialT (fun y => a y i) p
    ∀ {A : F} {K : Set X}, IsCompact K → K ⊆ Y → ContDiff ℝ ∞ A →
    (∀ y ∉ K, A y = 0) → Integrable (div A) μ ∧ Flo (vel A) ∧ Evol 1 0 (div A) (vel A) := by
  intro X Y μ F Evol Flo div vel A K hk hk' ha hz
  have hi {φ : X → ℝ} (h : Continuous φ) : Integrable φ μ :=
    (h.continuousOn.integrableOn_compact
      (hΩ.2.2.1.isCompact_closure.prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))).mono_set
      (prod_mono subset_closure Ioo_subset_Icc_self)
  have ht (i) : ContDiff ℝ 2 (fun p => A p i) := by
    simpa using contDiff_infty.mp (contDiff_pi.mp ha i) 2
  have hv : Flo (vel A) := fun i => hi (repair_diff (ht i) (0,1)).continuous
  refine ⟨hi (PriceBridge.pulse_div_smooth ha).continuous,hv,?_⟩
  intro φ hφ _
  have h₁ (i : Fin (N+1)) : Integrable (fun z => partialX (fun p => A p i) z i * partialT φ z) μ :=
    hi ((ct_partialX ((ht i).of_le (by norm_num)) i).mul (ct_partialT hφ))
  have h₂ (i : Fin (N+1)) : Integrable (fun z => vel A z i * partialX φ z i) μ :=
    bounded_pair hΩ (hv i) (ct_partialX hφ i)
  simp only [Pi.zero_apply,zero_mul,integral_zero,sub_zero,div,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => h₁ i),integral_finsetSum _ (fun i _ => h₂ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : tsupport (fun p => A p i) ⊆ K :=
    closure_minimal (fun y hy => by
      by_contra h
      exact hy (congrFun (hz _ h) i)) hk.isClosed
  exact repair_mixed_integral (ht i) hφ (hk.of_isClosed_subset (isClosed_tsupport _) hs)
    (hs.trans hk') (EuclideanSpace.single i 1,0) (0,1)

set_option maxHeartbeats 480000 in
lemma perturbed_law {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Flo := fun (j : F) => ∀ k, Integrable (fun p => j p k) μ
    let div := fun (a : F) (p : X) => ∑ i, partialX (fun y => a y i) p i
    let vel := fun (a : F) (p : X) (i : Fin (N+1)) => partialT (fun y => a y i) p
    ∀ {d : X → ℝ} {v A : F} {K : Set X} {c : E (N+1) → ℝ},
    IsCompact K → K ⊆ Y → ContDiff ℝ ∞ A → (∀ y ∉ K, A y = 0) →
    IntegrableOn c Ω → Integrable d μ → Flo v → Evol 1 c d v →
    Evol 1 c (d+div A) (v+vel A) := by
  intro X Y μ F Evol Flo div vel d v A K c hk hk' ha hz hc hd hv h
  obtain ⟨h₁,h₂,h₃⟩ := pulse_law hΩ hk hk' ha hz
  have h₄ := law_linear hΩ hc (b := 0) (integrable_zero _ _ _) hd h₁ hv h₂ h h₃ 1 1
  simpa only [one_mul,Pi.zero_apply,add_zero] using! h₄

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Translate the local gradient estimates.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

open scoped ContDiff
lemma timeTranslate_cyl {N : ℕ} (Ω : Set (E (N+1))) (a : ℝ) (z : E (N+1) × ℝ) (r : ℝ) :
    let cyl := fun (D : Set (E (N+1))) (z : E (N+1) × ℝ) (r : ℝ) => (D ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    (fun p => p + ((0,a) : E (N+1) × ℝ)) '' cyl Ω z r = cyl Ω (z+(0,a)) r := by
  intro cyl
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    simp only [cyl,Prod.fst_add,Prod.snd_add,add_zero,mem_prod,mem_Ioo]
    exact ⟨hq.1,by linarith [hq.2.1],by linarith [hq.2.2]⟩
  · intro hp
    refine ⟨p - (0,a),?_,sub_add_cancel _ _⟩
    simp only [cyl,Prod.fst_sub,Prod.snd_sub,sub_zero,mem_prod,mem_Ioo]
    simp only [cyl,Prod.fst_add,Prod.snd_add,add_zero,mem_prod,mem_Ioo] at hp
    exact ⟨hp.1,by linarith [hp.2.1],by linarith [hp.2.2]⟩

set_option maxHeartbeats 460000 in
lemma translate_morrey {N : ℕ} {Ω : Set (E (N+1))}  :
    let X := E (N+1) × ℝ
    let F := X → Fin (N+1) → ℝ
    let Cyl := fun (z : X) (r : ℝ) => (Ω ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    let Mor := fun (K : Set X) (g : F) (α A R : ℝ) => ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ p in Cyl z r, ∑ i, (g p i)^2) ≤ A*r^((N+1:ℝ)+2*α)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let PM := fun g : F => ∀ t ∈ Ioo (0:ℝ) 1, ∃ α A R : ℝ,
      0 < α ∧ 0 < A ∧ 0 < R ∧ R^2 ≤ t ∧ Mor (Slab t 1) g α A R
    let sh := fun (t : ℝ) (p : X) => p+(0,t)
    ∀ {t : ℝ} {b : F}, t ∈ Ioo (0:ℝ) 1 → PM b →
    ∀ r ∈ Ioo (0:ℝ) (1-t), ∃ α A R : ℝ, 0 < α ∧ 0 < A ∧ 0 < R ∧ R^2 ≤ r ∧
      Mor (Slab r (1-t)) (fun p => b (sh t p)) α A R := by
  intro X F Cyl Mor Slab PM sh t b ht hb r hr
  obtain ⟨α,A,R,hα,hA,hR,_,hm⟩ := hb (r+t) ⟨add_pos hr.1 ht.1,by linarith [hr.2]⟩
  have hsq : 0 < Real.sqrt r := Real.sqrt_pos.2 hr.1
  refine ⟨α,A,min R (Real.sqrt r),hα,hA,lt_min hR hsq,?_,?_⟩
  · exact (pow_le_pow_left₀ (le_min hR.le hsq.le) (min_le_right _ _) 2).trans
      (Real.sq_sqrt hr.1.le).le
  intro z hz d hd hd'
  have hh := hm _ (shift_slab hz) d hd (hd'.trans (min_le_left _ _))
  have he : sh t '' Cyl z d = Cyl (sh t z) d := timeTranslate_cyl Ω t z d
  have hx := shift_integral (fun p => ∑ i, (b p i)^2) (Cyl z d) (0,t)
  change (∫ p in Cyl z d, ∑ i, (b (sh t p) i)^2) = (∫ p in sh t '' Cyl z d, ∑ i, (b p i)^2) at hx
  rw [he] at hx
  exact hx.trans_le hh

lemma cut_inside {C s d : ℝ} (g b : ℝ) (h : 0 ≤ s) (h' : s ≤ C) :
    (1+max 0 (min (s/2) (C/2)))*g-d*b/2 = (1+s/2)*g-d*b/2 := by
  rw [min_eq_left (by linarith),max_eq_right (by linarith)]

lemma pst_smooth {N : ℕ} {f : ℝ → E (N+1) × ℝ → Fin (N+1) → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (k : ℝ) :
    ContDiff ℝ ∞ (f k) := hf.comp (contDiff_const.prodMk contDiff_id)

lemma shift_divergence {N : ℕ} {a : E (N+1) × ℝ → Fin (N+1) → ℝ}
    (h : ContDiff ℝ ∞ a) (t : ℝ) :
    (fun z => ∑ i, partialX (fun y => a (y+(0,t)) i) z i) =
      (fun z => ∑ i, partialX (fun y => a y i) (z+(0,t)) i) := by
  funext z
  apply Finset.sum_congr rfl
  intro i _
  have hg : ContDiff ℝ 1 (fun y => a y i) := (contDiff_pi.mp h i).of_le (by simp)
  rw [timeTranslate_partialX hg]

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Compatibility of the potentials and their derivatives with time translation.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

open scoped ContDiff
set_option maxHeartbeats 500000 in
lemma pulse_shift_id {N : ℕ}  :
    let X := E (N+1) × ℝ
    let F := X → Fin (N+1) → ℝ
    let div := fun (a : F) (p : X) => ∑ i, partialX (fun y => a y i) p i
    let vel := fun (a : F) (p : X) (i : Fin (N+1)) => partialT (fun y => a y i) p
    let psi := fun (f : ℝ → F) (k : ℝ) (y : X) => k + div (f k) y
    let sh := fun (t : ℝ) (p : X) => p+(0,t)
    ∀ {A : F} {f : ℝ → F} (t : ℝ),
    ContDiff ℝ ∞ A → ContDiff ℝ ∞ (Function.uncurry f) →
    let Af := fun p => A (sh t p)
    let ff := fun k p => f k (sh t p)
    ContDiff ℝ ∞ Af ∧ ContDiff ℝ ∞ (Function.uncurry ff) ∧
    div Af = (fun p => div A (sh t p)) ∧
    partialX (div Af) = (fun p => partialX (div A) (sh t p)) ∧
    (∀ k, vel (ff k) = (fun p => vel (f k) (sh t p))) ∧
    (∀ k, psi ff k = (fun p => psi f k (sh t p))) ∧
    (∀ k, partialX (psi ff k) = (fun p => partialX (psi f k) (sh t p))) := by
  intro X F div vel psi sh A f t ha hf Af ff
  have hd : div Af = (fun p => div A (sh t p)) := shift_divergence ha t
  have he (k) : psi ff k = (fun p => psi f k (sh t p)) := by
    have hh : div (ff k) = (fun p => div (f k) (sh t p)) :=
      shift_divergence (pst_smooth hf k) t
    unfold psi
    rw [hh]
  refine ⟨ha.comp (contDiff_id.add contDiff_const),
    hf.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)),hd,?_,?_,he,?_⟩
  · rw [hd]
    exact timeTranslate_partialX ((PriceBridge.pulse_div_smooth ha).of_le (by simp)) t
  · intro k
    funext p i
    have hi : ContDiff ℝ 1 (fun y => f k y i) := (contDiff_pi.mp (pst_smooth hf k) i).of_le (by simp)
    exact congrFun (timeTranslate_partialT hi t) p
  · intro k
    rw [he]
    have hi : ContDiff ℝ 1 (psi f k) :=
      contDiff_const.add ((PriceBridge.pulse_div_smooth (pst_smooth hf k)).of_le (by simp))
    exact timeTranslate_partialX hi t

set_option maxHeartbeats 650000 in
lemma pulse_shift {N : ℕ}  :
    let X := E (N+1) × ℝ
    let F := X → Fin (N+1) → ℝ
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let div := fun (a : F) (p : X) => ∑ i, partialX (fun y => a y i) p i
    let vel := fun (a : F) (p : X) (i : Fin (N+1)) => partialT (fun y => a y i) p
    let psi := fun (f : ℝ → F) (k : ℝ) (y : X) => k + div (f k) y
    let Pulse := fun (s d : X → ℝ) (g b : F) (K : Set X) (C δ r : ℝ)
        (A : F) (f : ℝ → F) (B : ℝ) (W : Set X) =>
      W ⊆ K ∧ MeasurableSet W ∧ 1 ≤ B ∧ B^(2*(N+3))*volume.real W ≤ r ∧
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ (Function.uncurry f) ∧
      (∀ y ∉ K, A y = 0 ∧ ∀ k, f k y = 0) ∧
      (∀ y k, |deriv (psi f · y) k-1| ≤ 1/2) ∧
      (∀ y ∈ K, y ∉ W → |psi f 0 y|+|div A y| ≤ r) ∧
      (∀ y ∈ K, ∀ k, |k| ≤ δ →
        let u := s y + psi f k y
        let e := d y + div A y
        |e|+δ ≤ u ∧ u ≤ C ∧ ∀ i,
        |vel (f k) y i + S s d g b y i -
          M u e (g y i+partialX (psi f k) y i) (b y i+partialX (div A) y i)| ≤
            C*(|k|+r+W.indicator (fun _ => B) y))
    let sh := fun (t : ℝ) (p : X) => p+(0,t)
    ∀ {s d : X → ℝ} {g b : F} {K : Set X} {C δ r : ℝ}
      {A : F} {f : ℝ → F} {B : ℝ} {W : Set X} (t : ℝ),
    Pulse s d g b K C δ r A f B W →
    Pulse (fun p => s (sh t p)) (fun p => d (sh t p)) (fun p => g (sh t p))
      (fun p => b (sh t p)) (sh t ⁻¹' K) C δ r (fun p => A (sh t p))
      (fun k p => f k (sh t p)) B (sh t ⁻¹' W) := by
  intro X F M S div vel psi Pulse sh s d g b K C δ r A f H W t hp
  obtain ⟨hw,hm,hH,hW,ha,hf,h₀,h₁,h₂,h₃⟩ := hp
  obtain ⟨ha',hf',hd,hx,hv,he,hp⟩ := pulse_shift_id (A := A) (f := f) t ha hf
  change div (fun p => A (sh t p)) = (fun p => div A (sh t p)) at hd
  change partialX (div (fun p => A (sh t p))) = (fun p => partialX (div A) (sh t p)) at hx
  change ∀ k, vel (fun p => f k (sh t p)) = fun p => vel (f k) (sh t p) at hv
  change ∀ k, psi (fun j p => f j (sh t p)) k = fun p => psi f k (sh t p) at he
  change ∀ k, partialX (psi (fun j p => f j (sh t p)) k) = fun p => partialX (psi f k) (sh t p) at hp
  have hs : Measurable (sh t) := (continuous_id.add continuous_const).measurable
  have hh : volume.real (sh t ⁻¹' W) = volume.real W := by
    let := volume_st N
    exact congrArg ENNReal.toReal
      ((measurePreserving_add_right volume ((0,t) : E (N+1) × ℝ)).measure_preimage hm.nullMeasurableSet)
  refine ⟨preimage_mono hw,hm.preimage hs,hH,by rw [hh]; exact hW,ha',hf',
    fun y hy => h₀ _ hy,?_,?_,?_⟩
  · intro y k
    have eq : (fun l => psi (fun j z => f j (sh t z)) l y) = (fun l => psi f l (sh t y)) :=
      funext fun l => congrFun (he l) y
    rw [eq]
    exact h₁ _ _
  · intro y hy hn
    rw [he,hd]
    exact h₂ _ hy hn
  · intro y hy k hk
    dsimp only
    rw [hx,hp,hv,he,hd]
    have heq : (sh t ⁻¹' W).indicator (fun _ => H) y = W.indicator (fun _ => H) (sh t y) := by
      by_cases h : sh t y ∈ W <;> simp [Set.indicator, h]
    rw [heq]
    exact h₃ (sh t y) hy k hk

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open OMA.S_arxiv_2304_04329 MeasureTheory Set Filter Topology Metric
open scoped ContDiff
namespace RepairExterior
variable {N : ℕ} {Ω : Set (E (N+1))} {K L S : Set (E (N+1) × ℝ)}
  {T τ t α β C R r A M ε : ℝ} {z y : E (N+1) × ℝ}
  {s d u e : E (N+1) × ℝ → ℝ} {b c v g a : E (N+1) × ℝ → Fin (N+1) → ℝ}

lemma buffer (hΩ : IsOpen Ω) (hT : 0 < T) (hK : IsCompact K) (hs : K ⊆ spaceTime Ω T) :
    ∃ L, IsCompact L ∧ L ⊆ spaceTime Ω T ∧ ∃ τ ∈ Ioo (0:ℝ) T, (∀ p ∈ K, τ ≤ p.2) ∧
    ∀ z ∉ L, ∀ p ∈ K, τ < dist z p := by
  obtain ⟨r,hr,hs'⟩ := hK.exists_cthickening_subset_open (hΩ.prod isOpen_Ioo) hs
  let t := min r (T/2)
  have ht : 0 < t := lt_min hr (half_pos hT)
  have htr : t ≤ r := min_le_left _ _
  refine ⟨cthickening r K,hK.cthickening,hs',t,
    ⟨ht,lt_of_le_of_lt (min_le_right _ _) (half_lt_self hT)⟩,?_,?_⟩
  · intro p hp
    have hd : dist (p.1,p.2-t) p ≤ r := by
      rw [Prod.dist_eq,dist_self,Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos ht]
      exact max_le hr.le htr
    have h := hs' (mem_cthickening_of_dist_le _ _ _ _ hp hd)
    exact (sub_pos.mp h.2.1).le
  intro z hz p hp
  exact lt_of_not_ge fun h => hz (mem_cthickening_of_dist_le _ _ _ _ hp (h.trans htr))

lemma backward_inside (ht : R^2 ≤ t) (hz : z ∈ closure Ω ×ˢ Icc t T)
    (hr : 0 < r) (hr' : r ≤ R) :
    (Ω ∩ ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2 ⊆ spaceTime Ω T := by
  intro p hp
  have h : r^2 ≤ z.2 := (pow_le_pow_left₀ hr.le hr' 2).trans (ht.trans hz.2.1)
  exact ⟨hp.1.1,(sub_nonneg.mpr h).trans_lt hp.2.1,hp.2.2.trans_le hz.2.2⟩

lemma backward_away (hsep : ∀ z ∉ L, ∀ p ∈ K, τ < dist z p)
    (hz : z ∉ L) (hr : 0 < r) (hr' : r ≤ τ) (hr1 : r ≤ 1)
    (hy : y ∈ (Ω ∩ ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2) : y ∉ K := by
  intro hyK
  apply (hsep z hz y hyK).not_ge
  rw [Prod.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr hy.2.2)]
  refine max_le ?_ ?_
  · rw [dist_comm]
    exact (mem_ball.mp hy.1.2).le.trans hr'
  have hh := hy.2.1
  nlinarith only [hr,hr1,hr',hh]

lemma backward_mass (z : E (N+1) × ℝ) (hr : 0 < r) (h1 : r ≤ 1)
    (hβ : β ≤ 1) :
    volume.real ((Ω ∩ ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2) ≤
      volume.real (ball (0 : E (N+1)) 1) * r^((N+1:ℝ)+2*β) := by
  have hb : volume.real (Ω ∩ ball z.1 r) ≤
      r^(N+1) * volume.real (ball (0 : E (N+1)) 1) := by
    refine le_trans (measureReal_mono (show Ω ∩ ball z.1 r ⊆ closedBall z.1 r from
      inter_subset_right.trans ball_subset_closedBall) isBounded_closedBall.measure_lt_top.ne) ?_
    rw [measureReal_def, Measure.addHaar_closedBall _ _ hr.le, ENNReal.toReal_mul,
      finrank_euclideanSpace,Fintype.card_fin,ENNReal.toReal_ofReal (by positivity)]
    exact le_rfl
  have hV : volume.real ((Ω ∩ ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2) =
      volume.real (Ω ∩ ball z.1 r)*r^2 := by
    rw [measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul]
    change volume.real (Ω ∩ ball z.1 r) * volume.real (Ioo (z.2-r^2) z.2) = _
    rw [Real.volume_real_Ioo,sub_sub_cancel,max_eq_left (sq_nonneg _)]
  rw [hV]
  refine (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans ?_
  have he : r^(N+1)*r^2 = r^((N+1:ℝ)+2) := by
    rw [← pow_add,← Real.rpow_natCast]
    push_cast
    rfl
  rw [mul_comm (r^(N+1)),mul_assoc,he]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr h1 (by linarith))
    measureReal_nonneg


lemma holder_continuous (hb : 0 < β)
    (hh : ∀ p ∈ S, ∀ q ∈ S, |u p-u q| ≤ C*(dist p.1 q.1 + Real.sqrt |p.2-q.2|)^β) :
    ContinuousOn u S := by
  intro p hp
  let f := fun y : E (N+1) × ℝ => C*(dist y.1 p.1 + Real.sqrt |y.2-p.2|)^β
  have hf : Continuous f := by
    exact continuous_const.mul ((Real.continuous_rpow_const hb.le).comp
      ((continuous_fst.dist continuous_const).add (continuous_snd.sub continuous_const).abs.sqrt))
  have hz : f p = 0 := by simp [f,Real.zero_rpow hb.ne']
  have ht : Tendsto f (𝓝[S] p) (𝓝 0) := hz ▸ hf.continuousWithinAt
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hε)] with q hq h
  rw [Real.dist_eq]
  exact (hh q hq p hp).trans_lt h

lemma assemble {w : E (N+1) × ℝ → ℝ} (hΩ : IsOpen Ω)
    (hτ : τ ∈ Ioo 0 T) (ht : t ∈ Ioo 0 τ)
    (hc : ContinuousOn s (closure Ω ×ˢ Icc 0 T))
    (he : ∀ᵐ p ∂volume.restrict (spaceTime Ω τ), u p = s p)
    (hw : ContinuousOn w (closure Ω ×ˢ Icc t T))
    (ha : w =ᵐ[(volume.restrict (spaceTime Ω T)).restrict (closure Ω ×ˢ Icc t T)] u) :
    ∃ v, ContinuousOn v (closure Ω ×ˢ Icc 0 T) ∧ u =ᵐ[volume.restrict (spaceTime Ω T)] v ∧
      (∀ p ∈ closure Ω ×ˢ Icc 0 T, p.2 ≤ τ → v p = s p) ∧
      EqOn v w (closure Ω ×ˢ Icc t T) := by
  let E₀ := closure Ω ×ˢ Icc 0 τ
  let E₁ := closure Ω ×ˢ Icc t T
  let Z := Ω ×ˢ Ioo t τ
  let Y := spaceTime Ω T
  let S := closure Ω ×ˢ Icc t τ
  have hS : S ⊆ E₁ := Set.prod_mono Subset.rfl (Icc_subset_Icc_right hτ.2.le)
  have hS' : S ⊆ closure Ω ×ˢ Icc 0 T := Set.prod_mono Subset.rfl (Icc_subset_Icc ht.1.le hτ.2.le)
  have hZY : Z ⊆ Y := Set.prod_mono Subset.rfl (Ioo_subset_Ioo ht.1.le hτ.2.le)
  have hZ : Z ⊆ S := Set.prod_mono subset_closure Ioo_subset_Icc_self
  have hae : w =ᵐ[volume.restrict Z] u := by
    have hle : volume.restrict Z ≤ (volume.restrict Y).restrict E₁ := by
      rw [Measure.restrict_restrict (isClosed_closure.prod isClosed_Icc).measurableSet]
      exact Measure.restrict_mono (subset_inter (hZ.trans hS) hZY) le_rfl
    exact ae_mono hle ha
  have hue : u =ᵐ[volume.restrict Z] s := ae_mono (Measure.restrict_mono
    (Set.prod_mono Subset.rfl (Ioo_subset_Ioo_left ht.1.le)) le_rfl) he
  have hz' := Measure.eqOn_open_of_ae_eq (hae.trans hue) (hΩ.prod isOpen_Ioo)
    (hw.mono (hZ.trans hS)) (hc.mono (hZ.trans hS'))
  have hcl : closure Z = S := by
    unfold Z S
    rw [closure_prod_eq,closure_Ioo ht.2.ne]
  have heq : EqOn w s S := by
    have hsmall : Z ⊆ {p | p ∈ S ∧ w p = s p} := fun p hp => ⟨hZ hp,hz' hp⟩
    have hm := closure_minimal hsmall ((isClosed_closure.prod isClosed_Icc).isClosed_eq
      (hw.mono hS) (hc.mono hS'))
    rw [hcl] at hm
    exact fun p hp => (hm hp).2
  let v := fun p : E (N+1) × ℝ => if p.2 ≤ τ then s p else w p
  have hbefore : EqOn v s E₀ := fun p hp => if_pos hp.2.2
  have hafter : EqOn v w E₁ := by
    intro p hp
    by_cases h : p.2 ≤ τ
    · exact (if_pos h).trans (heq (show p ∈ S from ⟨hp.1,hp.2.1,h⟩)).symm
    exact if_neg h
  refine ⟨v,?_,?_,fun p _ h => if_pos h,hafter⟩
  · have h₀ : ContinuousOn v E₀ := (hc.mono
      (Set.prod_mono Subset.rfl (Icc_subset_Icc_right hτ.2.le))).congr hbefore
    have h₁ : ContinuousOn v E₁ := hw.congr hafter
    apply (h₀.union_of_isClosed h₁ (isClosed_closure.prod isClosed_Icc)
      (isClosed_closure.prod isClosed_Icc)).mono
    intro p hp
    rcases le_total p.2 τ with h|h
    · exact Or.inl ⟨hp.1,hp.2.1,h⟩
    exact Or.inr ⟨hp.1,ht.2.le.trans h,hp.2.2⟩
  have hm : MeasurableSet E₁ := (isClosed_closure.prod isClosed_Icc).measurableSet
  have h₁ : ∀ᵐ p ∂volume.restrict Y, p ∈ E₁ → w p = u p := (ae_restrict_iff' hm).mp ha
  have h₀ : ∀ᵐ p ∂volume.restrict Y, p ∈ spaceTime Ω τ → u p = s p := by
    apply (ae_restrict_iff' (hΩ.prod isOpen_Ioo).measurableSet).mp
    rw [Measure.restrict_restrict_of_subset (show Ω ×ˢ Ioo (0:ℝ) τ ⊆ Y from
      Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right hτ.2.le))]
    exact he
  filter_upwards [h₀,h₁,ae_restrict_mem (hΩ.prod isOpen_Ioo).measurableSet] with p hp hp' hy
  by_cases ht' : p.2 < τ
  · exact (hp ⟨hy.1,hy.2.1,ht'⟩).trans (hbefore
      (show p ∈ E₀ from ⟨subset_closure hy.1,hy.2.1.le,ht'.le⟩)).symm
  have hE : p ∈ E₁ := ⟨subset_closure hy.1,ht.2.le.trans (le_of_not_gt ht'),hy.2.2.le⟩
  exact (hp' hE).symm.trans (hafter hE).symm


lemma coefficient (u : E (N+1) × ℝ → ℝ) (C : ℝ)
    (hu : MemLp u 2 (volume.restrict (spaceTime Ω T))) :
    AEStronglyMeasurable (fun p => 1+max 0 (min (u p/2) (C/2))) (volume.restrict (spaceTime Ω T)) ∧
    ∀ᵐ p ∂volume.restrict (spaceTime Ω T), 1+max 0 (min (u p/2) (C/2)) ∈ Icc 1 (1+|C|/2) := by
  have hc : Continuous (fun z : ℝ => 1+max 0 (min (z/2) (C/2))) := by fun_prop
  refine ⟨hc.comp_aestronglyMeasurable hu.1,Eventually.of_forall fun p =>
    ⟨le_add_of_nonneg_right (le_max_left _ _),add_le_add_right (max_le (by positivity) ?_) _⟩⟩
  exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num))

lemma forcing (hΩ : IsBoundedLipschitzDomain Ω) (hd : ContinuousOn d (closure Ω ×ˢ Icc 0 T))
    (hb : ∀ i, MemLp (b · i) 2 (volume.restrict (spaceTime Ω T))) (i : Fin (N+1)) :
    MemLp (fun p => -(d p*b p i/2)) 2 (volume.restrict (spaceTime Ω T)) := by
  obtain ⟨M,hM⟩ := (hΩ.2.2.1.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hd
  have hY : spaceTime Ω T ⊆ closure Ω ×ˢ Icc 0 T := Set.prod_mono subset_closure Ioo_subset_Icc_self
  have hm : MeasurableSet (spaceTime Ω T) := (hΩ.1.prod isOpen_Ioo).measurableSet
  have hh := (hd.mono hY).aestronglyMeasurable (μ := volume) hm
  have hmul : MemLp (fun p => d p * b p i) 2 (volume.restrict (spaceTime Ω T)) := by
    refine (hb i).of_le_mul (c := M) (hh.mul (hb i).1) ?_
    filter_upwards [ae_restrict_mem hm] with p hp
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM p (hY hp)) (norm_nonneg _)
  apply (hmul.const_mul (-1/2:ℝ)).ae_eq
  filter_upwards with p
  ring

lemma amount (hΩ : IsBoundedLipschitzDomain Ω)
    (hd : ContinuousOn d (closure Ω ×ˢ Icc 0 T))
    (hc : ∀ i, ContinuousOn (fun p => c p i - b p i) (closure Ω ×ˢ Icc 0 T)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ spaceTime Ω T,
      (∑ i, (-(d p*c p i/2))^2) ≤ M*((∑ i, b p i^2)+1) := by
  let F := fun p => d p^2 + ∑ i, (d p*(c p i-b p i))^2
  have hF : ContinuousOn F (closure Ω ×ˢ Icc 0 T) :=
    (hd.pow 2).add (continuousOn_finsetSum Finset.univ
      (f := fun i p => (d p*(c p i-b p i))^2) fun i _ => (hd.mul (hc i)).pow 2)
  obtain ⟨M,hM⟩ := (hΩ.2.2.1.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hF
  refine ⟨|M|,abs_nonneg M,?_⟩
  intro p hp
  have h : F p ≤ |M| := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    ((hM p ⟨subset_closure hp.1,hp.2.1.le,hp.2.2.le⟩).trans (le_abs_self _)))
  have h1 : d p^2 ≤ |M| := (le_add_of_nonneg_right
    (Finset.sum_nonneg (fun i _ => sq_nonneg (d p*(c p i-b p i))))).trans h
  have h2 : (∑ i, (d p*(c p i-b p i))^2) ≤ |M| :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans h
  calc
    _ ≤ ∑ i, (d p^2*b p i^2+(d p*(c p i-b p i))^2) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith only [sq_nonneg (d p*(2*b p i-c p i)),sq_nonneg (d p*c p i)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,mul_add |M|,mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_right h1
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) h2

lemma divergence (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ 1 (fun p => ∑ i, partialX (a · i) p i) := by
  apply ContDiff.sum
  intro i _
  have hh : ContDiff ℝ 2 (a · i) := (contDiff_pi.mp ha i).of_le (WithTop.coe_le_coe.mpr le_top)
  exact (hh.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiff_const

lemma add_bump (hΩ : IsBoundedLipschitzDomain Ω)
    (hb : ∀ i, MemLp (b · i) 2 (volume.restrict (spaceTime Ω T)))
    (he : ContDiff ℝ 1 e) (i : Fin (N+1)) :
    MemLp ((b+partialX e) · i) 2 (volume.restrict (spaceTime Ω T)) := by
  have hc : Continuous (partialX e · i) :=
    (he.continuous_fderiv (by simp)).clm_apply continuous_const
  have h : spaceTime Ω T ⊆ closure Ω ×ˢ Icc 0 T := Set.prod_mono subset_closure Ioo_subset_Icc_self
  have hm : MemLp (partialX e · i) 2 (volume.restrict (closure Ω ×ˢ Icc 0 T)) := by
    rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
    exact (hc.pow 2).continuousOn.integrableOn_compact
      (hΩ.2.2.1.isCompact_closure.prod isCompact_Icc)
  exact (hb i).add (hm.mono_measure (Measure.restrict_mono h le_rfl))

lemma vanish (hK : IsClosed K) (hv : ∀ p ∉ K, a p = 0) (hy : y ∉ K) :
    let e := fun p => ∑ i, partialX (a · i) p i
    e y = 0 ∧ ∀ i, partialX e y i = 0 := by
  intro e
  have he : ∀ p ∉ K, e p = 0 := by
    intro p hp
    apply Finset.sum_eq_zero
    intro i _
    have hh : (a · i) =ᶠ[𝓝 p] fun _ => (0:ℝ) := by
      filter_upwards [hK.isOpen_compl.mem_nhds hp] with x hx
      exact congrFun (hv x hx) i
    rw [partialX,hh.fderiv_eq]
    simp
  have ha : e =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
    filter_upwards [hK.isOpen_compl.mem_nhds hy] with p hp
    exact he p hp
  exact ⟨he y hy,fun i => by rw [partialX,ha.fderiv_eq];simp⟩


lemma transfer (hΩ : IsBoundedLipschitzDomain Ω)
    (hb : ∀ i, MemLp (b · i) 2 (volume.restrict (spaceTime Ω T)))
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hR : R ≤ 1) (ht : R^2 ≤ t)
    (hS : S ⊆ closure Ω ×ˢ Icc t T)
    (hB : ∀ z ∈ closure Ω ×ˢ Icc t T, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ y in (Ω∩ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2, ∑ i, b y i ^ 2) ≤
      A * r^((N+1:ℝ)+2*α))
    (hF : ∀ z ∈ S, ∀ r : ℝ, 0 < r → r ≤ R →
      ∀ p ∈ (Ω∩ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2,
      (∑ i, g p i ^ 2) ≤ M*((∑ i, b p i ^ 2)+1)) :
    ∀ z ∈ S, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ y in (Ω∩ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2, ∑ i, g y i ^ 2) ≤
      (M*(A+volume.real (ball (0 : E (N+1)) 1))) * r^((N+1:ℝ)+2*(min α 1)) := by
  intro z hz r hr hr'
  let Q := (Ω∩ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
  have hQ : Q ⊆ spaceTime Ω T := backward_inside ht (hS hz) hr hr'
  have hmeas : MeasurableSet Q := ((hΩ.1.inter isOpen_ball).prod isOpen_Ioo).measurableSet
  have hfin : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr
    (((hΩ.2.2.1.prod (isBounded_Ioo 0 T)).subset hQ).measure_lt_top.ne)
  have hu : Integrable (fun p => ∑ i, b p i^2) (volume.restrict Q) :=
    integrable_finsetSum _ fun i _ =>
      ((hb i).mono_measure (Measure.restrict_mono hQ le_rfl)).integrable_sq
  have h1 : Integrable (fun _ => (1:ℝ)) (volume.restrict Q) := integrable_const _
  have hb' : (∫ y in Q, ∑ i, b y i ^ 2) ≤ A * r^((N+1:ℝ)+2*(min α 1)) := by
    refine (hB z (hS hz) r hr hr').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr (hr'.trans hR) ?_) hA)
    linarith only [min_le_left α 1]
  have hv : volume.real Q ≤ volume.real (ball (0 : E (N+1)) 1) *
      r^((N+1:ℝ)+2*(min α 1)) := backward_mass z hr (hr'.trans hR) (min_le_right _ _)
  calc
    _ ≤ ∫ p in Q, M*((∑ i, b p i^2)+1) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun p => Finset.sum_nonneg
        fun _ _ => sq_nonneg _) ((hu.add h1).const_mul M)
      filter_upwards [ae_restrict_mem hmeas] with p hp
      exact hF z hz r hr hr' p hp
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hu h1,setIntegral_const,smul_eq_mul,mul_one,mul_assoc M,add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hb' hv) hM

lemma near_mass (hu : MemLp u 2 (volume.restrict (spaceTime Ω T)))
    (hs : MemLp s 2 (volume.restrict (spaceTime Ω T)))
    (hx : (∫ p in spaceTime Ω T, (u p-s p)^2) ≤ 1) :
    (∫ p in spaceTime Ω T, u p^2) ≤ 2*(1 + ∫ p in spaceTime Ω T, s p^2) := by
  have hi : Integrable (fun p => (u p-s p)^2) (volume.restrict (spaceTime Ω T)) :=
    (hu.sub hs).integrable_sq
  calc
    _ ≤ ∫ p in spaceTime Ω T, 2*((u p-s p)^2 + s p^2) := by
      apply integral_mono hu.integrable_sq ((hi.add hs.integrable_sq).const_mul 2)
      intro p
      change u p^2 ≤ 2*((u p-s p)^2+s p^2)
      nlinarith only [sq_nonneg (u p-2*s p)]
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hi hs.integrable_sq]
      exact mul_le_mul_of_nonneg_left (add_le_add_left hx _) (by norm_num)

lemma flux_eq (s u e : E (N+1) × ℝ → ℝ) (c v : E (N+1) × ℝ → Fin (N+1) → ℝ)
    (Ω : Set (E (N+1))) (T C : ℝ)
    (he : ∀ φ : E (N+1) × ℝ → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p*partialT φ p) =
      (∫ p in spaceTime Ω T, ∑ i, ((1+max 0 (min (u p/2) (C/2)))*v p i-e p*c p i/2) *
      partialX φ p i) - (∫ x in Ω, s (x,0)*φ (x,0))) :
    ∃ a : E (N+1) → ℝ, ∀ φ : E (N+1) × ℝ → ℝ, ContDiff ℝ 1 φ →
      (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p*partialT φ p) =
      (∫ p in spaceTime Ω T, ∑ i, ((1+max 0 (min (u p/2) (C/2)))*v p i+(-(e p*c p i/2))) *
      partialX φ p i) - (∫ x in Ω, a x*φ (x,0)) := by
  exact ⟨fun x => s (x,0),he⟩

end RepairExterior
open RepairExterior

lemma apply_repair (hr : H4) (hh : H2) :
 ∀ N (Ω:Set (E (N+1))) (T C δ:ℝ),IsBoundedLipschitzDomain Ω→0<T→0<δ→
 let X:=E (N+1)×ℝ
 let Y:=spaceTime Ω T
 let B:=closure Ω ×ˢ Icc 0 T
 let F:=X→Fin (N+1)→ℝ
 let μ:=volume.restrict Y
 let M:=fun (s d g b:ℝ)=>(1+max 0 (min (s/2) (C/2)))*g-d*b/2
 let D:=fun a:F=>fun y=>∑ i,partialX (a · i) y i
 let G:=fun (s:X→ℝ) (g:F)=>MemLp s 2 μ∧(∀ i,MemLp (g · i) 2 μ)∧
  ∃ f:ℕ→X→ℝ,(∀ j,ContDiff ℝ 1 (f j))∧
  Tendsto (fun j=>∫ y in Y,(f j y-s y)^2) atTop (𝓝 0)∧
  ∀ i,Tendsto (fun j=>∫ y in Y,(partialX (f j) y i-g y i)^2) atTop (𝓝 0)
 ∀ s d g b,G s g→G d b→ ContinuousOn s B→ ContinuousOn d B→ ContinuousOn g Y→
 (∀ y∈Y,|d y|+δ≤ s y∧s y+δ≤C)→
 let P:=fun (u e:X→ℝ) (v c:F)=>∀ f:X→ℝ,ContDiff ℝ 1 f→(∀ x∈Ω,f (x,T)=0)→
  (∫ y in Y,u y*partialT f y)=(∫ y in Y,∑ i,M (u y) (e y) (v y i) (c y i)*partialX f y i)-(∫ x in Ω,s (x,0)*f (x,0))
 P s d g b→∀ K,IsCompact K→K⊆Y→
 (∀ t∈Ioo (0:ℝ) T, ∃ α A R:ℝ, 0<α∧0<A∧0<R∧R^2≤t∧
  ∀ z∈closure Ω ×ˢ Icc t T,∀ r:ℝ,0<r→ r≤R→
  (∫ p in (Ω∩Metric.ball z.1 r)×ˢ Ioo (z.2-r^2) z.2,∑ i,(b p i)^2)≤
    A*r^((N+1:ℝ)+2*α)) →
 ∀ ε:ℝ,0<ε→∃ r∈Ioc (0:ℝ) ε,∀ (a:F) (f:ℝ→F) A W,
 W⊆K→MeasurableSet W→1≤A→A^(2*(N+3))*volume.real W≤r→
 ContDiff ℝ ∞ a→ ContDiff ℝ ∞ (Function.uncurry f)→
 (∀ y∉K,a y=0∧∀ k,f k y=0)→
 let h:=fun k y=>k+D (f k) y
 let e:=d+D a
 let c:=b+partialX (D a)
 (∀ y k,|deriv (h · y) k-1|≤1/2)→
 (∀ y∈K,y∉W→|h 0 y|+|D a y|≤r)→
 (∀ y∈K,∀ k,|k|≤δ→let u:=s y+h k y
 |e y|+δ≤u∧u≤C∧∀ i,
 |partialT (f k · i) y+M (s y) (d y) (g y i) (b y i)-
 M u (e y) (g y i+partialX (h k) y i) (c y i)|≤C*(|k|+r+W.indicator (fun _=>A) y))→
 ∃ (z:X→ℝ) (w:F),ContinuousOn z B∧(∀ y∈Y,|z y|≤ε)∧
 (∀ i, MemLp (w · i) 2 μ∧(∫ y in Y,|w y i|)≤ε)∧
 let u:=fun y=>s y+h (z y) y
 let v:=fun y i=>g y i+partialX (h (z y)) y i+w y i
 G u v∧P u e v c∧∃ τ:ℝ,0<τ∧(∀ y∈B,y.2≤τ→u y=s y)∧
 (∀ᵐ y ∂volume.restrict (spaceTime Ω τ),v y=g y) := by
  intro N Ω T C δ hΩ hT hδ X Y B F μ M D G s d g b hs hd hcs hcd hcg hmargin P heq K hK hKY hM
  refine hh N Ω T C δ hΩ hT hδ s d g b hs hd hcs hcd hcg hmargin heq K hK hKY ?_
  obtain ⟨L,hL,hLY,τ,hτ,hgap,hsep⟩ := buffer hΩ.1 hT hK hKY
  refine ⟨L,hL,hLY,τ,hτ,hgap,?_⟩
  let t := τ/2
  have ht : t ∈ Ioo 0 τ := ⟨half_pos hτ.1,half_lt_self hτ.1⟩
  obtain ⟨α,A,R₀,hα,hA,hR₀,hR₀t,hb⟩ := hM t ⟨ht.1,ht.2.trans hτ.2⟩
  let R := min R₀ (min τ 1)
  have hR : 0 < R := lt_min hR₀ (lt_min hτ.1 zero_lt_one)
  have hRR : R ≤ R₀ := min_le_left _ _
  have hR1 : R ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hRτ : R ≤ τ := (min_le_right _ _).trans (min_le_left _ _)
  have hRt : R^2 ≤ t := (pow_le_pow_left₀ hR.le hRR 2).trans hR₀t
  let S := closure Ω ×ˢ Icc t T
  let Z := S \ L
  let Q := fun (z : X) (r : ℝ) => (Ω∩ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
  have hS : S ⊆ B ∧ ∀ z ∈ S,R^2 ≤ z.2 :=
    ⟨Set.prod_mono Subset.rfl (Icc_subset_Icc_left ht.1.le),fun _ h => hRt.trans h.2.1⟩
  have hZ : Z ⊆ B ∧ ∀ z ∈ Z,R^2 ≤ z.2 :=
    ⟨sdiff_subset.trans hS.1,fun z h => hS.2 z h.1⟩
  have hB : ∀ z ∈ S, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ y in Q z r, ∑ i,b y i^2) ≤ A*r^((N+1:ℝ)+2*α) :=
    fun z hz r hr hr' => hb z hz r hr (hr'.trans hRR)
  let q := fun (e : X → ℝ) (c : F) (y : X) (i : Fin (N+1)) => -(e y*c y i/2)
  let coef := fun (u : X → ℝ) (y : X) => 1+max 0 (min (u y/2) (C/2))
  let k := fun m : ℝ => m*(A+volume.real (ball (0 : E (N+1)) 1))
  have hk (m : ℝ) (hm : 0 ≤ m) : 0 ≤ k m := by unfold k; positivity
  let γ := min α 1
  have hγ : 0 < γ := lt_min hα zero_lt_one
  obtain ⟨m,hm,hF⟩ := amount (b := b) (c := b) hΩ hcd
    (fun _ => by simp only [sub_self]; exact continuousOn_const)
  have hOld : ∀ z ∈ Z, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ y in Q z r, ∑ i, q d b y i ^ 2) ≤ k m * r^((N+1:ℝ)+2*γ) := by
    apply transfer (g := q d b) hΩ hd.2.1 hm hA.le hR1 hRt sdiff_subset hB
    intro z hz r hr hr' p hp
    exact hF p (backward_inside hRt hz.1 hr hr' hp)
  obtain ⟨U,_,hFix,hraw⟩ := hr N Ω hΩ
  let J := ∫ y in Y, s y ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have hJ' : 0 ≤ 2*(1+J) := by positivity
  obtain ⟨_,hout,_⟩ := hraw T hT 1 (1+|C|/2) γ (k m) (2*(1+J)) R
    zero_lt_one hγ (hk m hm) hJ' hR
  intro ε hε
  obtain ⟨ρ,hρ,hext⟩ := hout ε hε
  refine ⟨min ρ 1,lt_min hρ zero_lt_one,?_⟩
  intro u v a hu ha hv hnew hearly
  let e := d+D a
  let c := b+partialX (D a)
  have hDiv : ContDiff ℝ 1 (D a) := divergence ha
  have hD : ContinuousOn e B := hcd.add hDiv.continuous.continuousOn
  have hc : ∀ i, MemLp (c · i) 2 μ := add_bump hΩ hd.2.1 hDiv
  have hc_at (p : X) (i : Fin (N+1)) : c p i = b p i + partialX (D a) p i := rfl
  have hdc : ∀ i, ContinuousOn (fun p => c p i - b p i) B := by
    intro i
    have hder : Continuous (partialX (D a) · i) :=
      (hDiv.continuous_fderiv (by simp)).clm_apply continuous_const
    simp only [hc_at,add_sub_cancel_left]
    exact hder.continuousOn
  obtain ⟨m',hm',hF'⟩ := amount hΩ hD hdc
  have hAll : ∀ z ∈ S, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ y in Q z r, ∑ i, q e c y i ^ 2) ≤ k m' * r^((N+1:ℝ)+2*γ) := by
    apply transfer (g := q e c) hΩ hd.2.1 hm' hA.le hR1 hRt Subset.rfl hB
    intro z hz r hr hr' p hp
    exact hF' p (backward_inside hRt hz hr hr' hp)
  have hcoef := coefficient u C hu.1
  have hf := forcing hΩ hD hc
  have hq := flux_eq s u e c v Ω T C hnew
  let J' := ∫ y in Y, u y ^ 2
  have hJ'' : 0 ≤ J' := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hglob,_,_⟩ := hraw T hT 1 (1+|C|/2) γ (k m') J' R
    zero_lt_one hγ (hk m' hm') hJ'' hR
  obtain ⟨β,B₁,R₁,hβ,_,_,_,_,hhld⟩ := hglob
  have hmS : MeasurableSet S := (isClosed_closure.prod isClosed_Icc).measurableSet
  obtain ⟨hae,hreg,_⟩ := hhld u (coef u) v (q e c)
    ⟨hu.1,fun i => ⟨hu.2.1 i,hf i⟩,hu.2.2,hcoef.1,hcoef.2,le_rfl,hq⟩ S hmS hS hAll
  have hucont : ContinuousOn (U u) S := holder_continuous hβ hreg
  obtain ⟨w,hw,huw,hbefore,hafter⟩ := assemble hΩ.1 hτ ht hcs hearly hucont hae
  refine ⟨w,hw,huw,?_⟩
  intro hsmall
  obtain ⟨hrho,h1⟩ := le_min_iff.mp hsmall
  have hcoef' := coefficient s C hs.1
  have hOutside : ∀ z ∈ Z, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ y in Q z r, ∑ i, q e c y i ^ 2) ≤ k m * r^((N+1:ℝ)+2*γ) := by
    intro z hz r hr hr'
    refine le_trans (le_of_eq ?_) (hOld z hz r hr hr')
    apply integral_congr_ae
    have hmQ : MeasurableSet (Q z r) := ((hΩ.1.inter isOpen_ball).prod isOpen_Ioo).measurableSet
    filter_upwards [ae_restrict_mem hmQ] with p hp
    have hp' := backward_away hsep hz.2 hr (hr'.trans hRτ) (hr'.trans hR1) hp
    have hv' : D a p = 0 ∧ ∀ i, partialX (D a) p i = 0 := vanish hK.isClosed hv hp'
    simp only [q,e,hc_at,Pi.add_apply,hv'.1,hv'.2,add_zero]
  have hcomp : ∀ z ∈ Z, |U u z-U s z| < ε :=
    hext Z hZ u (coef u) v (q e c) s (coef s) g (q d b)
      ⟨hu.1,fun i => ⟨hu.2.1 i,hf i⟩,hu.2.2,hcoef.1,hcoef.2,near_mass hu.1 hs.1 h1,hq⟩
      ⟨hs.1,fun i => ⟨hs.2.1 i,forcing hΩ hcd hd.2.1 i⟩,hs.2.2,hcoef'.1,hcoef'.2,
        show J ≤ 2*(1+J) by linarith only [hJ],flux_eq s s d b g Ω T C heq⟩
      hOutside hOld hrho
  intro y hy
  by_cases hy' : y.2 ≤ τ
  · rw [hbefore y hy.1 hy',sub_self,abs_zero]
    exact hε.le
  have hty := ht.2.trans (lt_of_not_ge hy')
  have hyS : y ∈ S := ⟨hy.1.1,hty.le,hy.1.2.2⟩
  have hyT : y ∈ closure Ω ×ˢ Ioc 0 T := ⟨hyS.1,ht.1.trans hty,hyS.2.2⟩
  rw [hafter hyS,← hFix s T hT hcs y hyT]
  exact (hcomp y ⟨hyS,hy.2⟩).le
end OMA.R_arxiv_2304_04329_R1_H2_R1

namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open OMA.S_arxiv_2304_04329 MeasureTheory Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

lemma graph_time_equiv {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let F := X → Fin (N+1) → ℝ
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    ∀ (t : ℝ) (u : X → ℝ) (g : F),
    Graph (Later t) u g ↔ Graph (spaceTime Ω (1-t))
      (fun p => u (p+(0,t))) (fun p => g (p+(0,t))) := by
  intro X F Graph Later t u g
  have hH : (volume : Measure (E (N+1) × ℝ)).IsAddHaarMeasure := by
    change ((volume : Measure (E (N+1))).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  have shift (a : E (N+1) × ℝ) (U V : Set (E (N+1) × ℝ)) (ho : MeasurableSet U)
      (he : (fun p => p+a) ⁻¹' U = V) (f : E (N+1) × ℝ → ℝ) (d : E (N+1) × ℝ → Fin (N+1) → ℝ) (h : Graph U f d) :
      Graph V (fun p => f (p+a)) (fun p => d (p+a)) := by
    have hp := (measurePreserving_add_right volume a).restrict_preimage ho
    rw [he] at hp
    have hi (w : X → ℝ) := hp.integral_comp
      (MeasurableEquiv.addRight a).measurableEmbedding w
    obtain ⟨hf,hd,φ,hφ,h₁,h₂⟩ := h
    refine ⟨hf.comp_measurePreserving hp, fun i => (hd i).comp_measurePreserving hp,
      fun j p => φ j (p+a), fun j => (hφ j).comp (contDiff_id.add contDiff_const), ?_, ?_⟩
    · exact h₁.congr fun j => (hi (fun p => (φ j p-f p)^2)).symm
    · intro i
      have heq (j : ℕ) (p : X) : partialX (fun p => φ j (p+a)) p i = partialX (φ j) (p+a) i := by
        rw [partialX, fderiv_comp_add_right]
        rfl
      refine (h₂ i).congr fun j => ((hi (fun p => (partialX (φ j) p i-d p i)^2)).symm.trans ?_)
      exact integral_congr_ae (Eventually.of_forall fun p =>
        congrArg (fun x => (x - d (p+a) i)^2) (heq j p).symm)
  constructor
  · apply shift (0,t) _ _ (hΩ.1.measurableSet.prod measurableSet_Ioo)
    ext p
    simp only [mem_preimage, spaceTime, mem_prod, Prod.fst_add, Prod.snd_add,
      add_zero, mem_Ioo, lt_add_iff_pos_left, lt_sub_iff_add_lt]
  · intro h
    have hh := shift (-(0,t)) (spaceTime Ω (1-t)) (Later t)
      (hΩ.1.measurableSet.prod measurableSet_Ioo) (by
        ext p
        simp only [mem_preimage, Later, spaceTime, mem_prod, ← sub_eq_add_neg,
          Prod.fst_sub, Prod.snd_sub, sub_zero, mem_Ioo, sub_pos, sub_lt_sub_iff_right]) _ _ h
    have he (p : X) : p + -(0,t) + (0,t) = p := by rw [add_assoc, neg_add_cancel, add_zero]
    simpa only [he] using hh

namespace RepairGraphs
variable {N : ℕ}

lemma px {f : E (N+1) × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin (N+1)) :
    Continuous (fun p => partialX f p i) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma mem {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) (t : ℝ)
    {f : E (N+1) × ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ω ×ˢ Ioo t 1)) := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
  have hb := hΩ.2.2.1.prod (Metric.isBounded_Ioo t 1)
  exact ((hf.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

lemma sum_px {f φ : E (N+1) × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
    (p : E (N+1) × ℝ) (i : Fin (N+1)) :
    partialX (f + φ) p i = partialX f p i + partialX φ p i := by
  rw [partialX, fderiv_add (hf.differentiable one_ne_zero p) (hφ.differentiable one_ne_zero p)]
  rfl


lemma convex_est (a x y : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
    (a*x+(1-a)*y)^2 ≤ 2*x^2+2*y^2 := by
  have h₁ : a^2 ≤ 1 := by simpa using pow_le_pow_left₀ ha.1 ha.2 2
  have h₂ : (1-a)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (sub_nonneg.mpr ha.2) (sub_le_self 1 ha.1) 2
  nlinarith only [sq_nonneg (a*x - (1-a)*y),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg x), mul_le_mul_of_nonneg_right h₂ (sq_nonneg y)]

lemma blend {X : Type} [MeasurableSpace X] {μ : Measure X} {W U : Set X}
    {u s η : X → ℝ} {φ ψ : ℕ → X → ℝ} (hm : MeasurableSet U) (hw : MeasurableSet W)
    (hb : ∀ x, η x ∈ Icc (0:ℝ) 1) (hz : ∀ x ∈ W, x ∉ U → η x = 0)
    (he : ∀ᵐ x ∂μ.restrict W, η x = 1 ∨ u x = s x)
    (hu : MemLp u 2 (μ.restrict U)) (hs : MemLp s 2 (μ.restrict W))
    (hφ : ∀ j, MemLp (φ j) 2 (μ.restrict U)) (hψ : ∀ j, MemLp (ψ j) 2 (μ.restrict W))
    (hf : Tendsto (fun j => ∫ x in U, (φ j x-u x)^2 ∂μ) atTop (𝓝 0))
    (hg : Tendsto (fun j => ∫ x in W, (ψ j x-s x)^2 ∂μ) atTop (𝓝 0)) :
    MemLp u 2 (μ.restrict W) ∧
    Tendsto (fun j => ∫ x in W, (η x * φ j x + (1-η x)*ψ j x-u x)^2 ∂μ) atTop (𝓝 0) := by
  constructor
  · have hi : MemLp (U.indicator u) 2 (μ.restrict W) :=
      ((memLp_indicator_iff_restrict hm).mpr hu).mono_measure Measure.restrict_le_self
    apply (hi.add (hs.indicator hm.compl)).ae_eq
    filter_upwards [ae_restrict_mem hw, he] with x hx hx'
    by_cases h : x ∈ U
    · simp [h]
    · have heq := hx'.resolve_left (by rw [hz _ hx h]; exact zero_ne_one)
      simp [h, heq]
  have htol := (hf.const_mul 2).add (hg.const_mul 2)
  rw [mul_zero,add_zero] at htol
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htol
    (fun j => integral_nonneg fun x => sq_nonneg _) ?_
  intro j
  let L (x : X) := U.indicator (fun x => (φ j x-u x)^2) x
  have hL : Integrable L μ :=
    IntegrableOn.integrable_indicator ((hφ j).sub hu).integrable_sq hm
  have hL' : (∫ x in W, L x ∂μ) ≤ ∫ x in U, (φ j x-u x)^2 ∂μ := by
    rw [← integral_indicator hm]
    exact integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun x => indicator_nonneg (fun y _ => sq_nonneg _) x) hL
  have h₁ := (hL.mono_measure (Measure.restrict_le_self (s := W))).const_mul (2:ℝ)
  have h₂ := ((hψ j).sub hs).integrable_sq.const_mul (2:ℝ)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) (h₁.add h₂) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hw, he] with x hx hx'
    let b := U.indicator (fun x => φ j x - u x) x
    have hE : b^2 = L x := by
      by_cases h : x ∈ U <;> simp [h,b,L]
    have hD : η x*φ j x + (1-η x)*ψ j x - u x =
        η x*b + (1-η x)*(ψ j x-s x) := by
      have hB : η x*b = η x*(φ j x-u x) := by
        by_cases h : x ∈ U
        · simp [b,h]
        · simp [hz _ hx h]
      rw [hB]
      rcases hx' with h|h <;> rw [h] <;> ring
    change _ ≤ 2*L x+2*(ψ j x - s x)^2
    rw [hD, ← hE]
    exact convex_est _ _ _ (hb x)
  · simp only [Pi.add_apply]
    rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hL' (by norm_num : (0:ℝ) ≤ 2)) le_rfl
lemma time_px {η : ℝ → ℝ} {φ : E (N+1) × ℝ → ℝ}
    (hη : ContDiff ℝ 1 η) (hφ : ContDiff ℝ 1 φ) (p : E (N+1) × ℝ) (i : Fin (N+1)) :
    partialX (fun x => η x.2 * φ x) p i = η p.2 * partialX φ p i := by
  have h := ((hη.differentiable one_ne_zero p.2).hasFDerivAt.comp p hasFDerivAt_snd)
  change HasFDerivAt (fun x : E (N+1) × ℝ => η x.2) _ p at h
  rw [partialX, fderiv_fun_mul h.differentiableAt (hφ.differentiable one_ne_zero p)]
  rw [h.fderiv]
  simp [partialX]

lemma transition {t τ : ℝ} (h : t < τ) :
    ∃ η : ℝ → ℝ, ContDiff ℝ 1 η ∧ (∀ x, η x ∈ Icc (0:ℝ) 1) ∧
      (∀ x, x ≤ t → η x = 0) ∧ ∀ x, τ ≤ x → η x = 1 := by
  refine ⟨fun x => Real.smoothTransition ((x-t)/(τ-t)),
    (Real.smoothTransition.contDiff (n := 1)).comp ((contDiff_id.sub contDiff_const).div_const _),
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_⟩
  · exact fun x hx => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr h.le))
  · exact fun x hx => Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.mpr h)).mpr (sub_le_sub_right hx _))

end RepairGraphs

open RepairGraphs

lemma graph_glue {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    ∀ {t τ : ℝ} {s u : X → ℝ} {g v : F}, 0 < t → t < τ → τ < 1 →
    (∀ r ∈ Ioo (0:ℝ) 1, Graph (Later r) s g) → Graph (Later t) u v →
    (∀ᵐ p ∂μ, p.2 ≤ τ → u p = s p ∧ v p = g p) →
    ∀ r ∈ Ioo (0:ℝ) 1, Graph (Later r) u v := by
  dsimp only
  intro t τ s u g v _ htτ _ hs hu he r hr
  obtain ⟨η,hη,hb,hz,ho⟩ := transition htτ
  obtain ⟨hu,hv,φ,hφ,hφu,hφv⟩ := hu
  obtain ⟨hs,hg,ψ,hψ,hψs,hψg⟩ := hs r hr
  have hm (t : ℝ) : MeasurableSet (Ω ×ˢ Ioo t 1) :=
    hΩ.1.measurableSet.prod measurableSet_Ioo
  have h0 : ∀ p ∈ Ω ×ˢ Ioo r 1, p ∉ Ω ×ˢ Ioo t 1 → η p.2 = 0 :=
    fun p hp hn => hz _ (le_of_not_gt fun hh => hn ⟨hp.1,hh,hp.2.2⟩)
  have hE : ∀ᵐ p ∂volume.restrict (Ω ×ˢ Ioo r 1), η p.2 = 1 ∨ u p = s p ∧ v p = g p := by
    have hsub : Ω ×ˢ Ioo r 1 ⊆ spaceTime Ω 1 :=
      Set.prod_mono Subset.rfl (Ioo_subset_Ioo_left hr.1.le)
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) he] with p hp
    exact (le_total τ p.2).imp (ho p.2) hp
  have hval := blend (η := fun p => η p.2) (hm t) (hm r) (fun p => hb p.2) h0
    (hE.mono fun p h => h.imp_right And.left) hu hs
    (fun j => mem hΩ t (hφ j).continuous) (fun j => mem hΩ r (hψ j).continuous) hφu hψs
  have hgrad (i : Fin (N+1)) := blend (η := fun p => η p.2) (hm t) (hm r)
    (fun p => hb p.2) h0 (hE.mono fun p h => h.imp_right (fun he => congrFun he.2 i))
    (hv i) (hg i) (fun j => mem hΩ t (px (hφ j) i)) (fun j => mem hΩ r (px (hψ j) i))
    (hφv i) (hψg i)
  have hη' : ContDiff ℝ 1 (fun x => 1 - η x) := contDiff_const.sub hη
  have ha (j : ℕ) : ContDiff ℝ 1 (fun p => η p.2 * φ j p) :=
    (hη.comp contDiff_snd).mul (hφ j)
  have hβ (j : ℕ) : ContDiff ℝ 1 (fun p => (1 - η p.2) * ψ j p) :=
    (hη'.comp contDiff_snd).mul (hψ j)
  refine ⟨hval.1, fun i => (hgrad i).1,
    fun j => (fun p => η p.2 * φ j p) + (fun p => (1 - η p.2) * ψ j p),
    fun j => (ha j).add (hβ j), hval.2, ?_⟩
  intro i
  simpa only [sum_px (ha _) (hβ _), time_px hη (hφ _), time_px hη' (hψ _)] using (hgrad i).2

namespace RepairGraphs

lemma pair {X : Type} [MeasurableSpace X] {μ : Measure X} {u v : X → ℝ}
    {f : ℕ → X → ℝ} (hf : ∀ j, MemLp (f j) 2 μ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (ht : Tendsto (fun j => ∫ x, (f j x-u x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, f j x * v x ∂μ) atTop (𝓝 (∫ x, u x * v x ∂μ)) := by
  have inner_eq {a b : X → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
      ⟪ha.toLp a, hb.toLp b⟫ = ∫ x, a x * b x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hx hy
    rw [hx, hy, Real.inner_apply]
  have hn (j : ℕ) : (∫ x, (f j x-u x)^2 ∂μ) = ‖(hf j).toLp (f j) - hu.toLp u‖^2 := by
    rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, inner_eq]
    simp only [sq,Pi.sub_apply]
  have hl : Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 (hu.toLp u)) := by
    simp_rw [hn] at ht
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.sqrt_sq (norm_nonneg _)] using ht.sqrt
  simpa only [inner_eq] using hl.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hv.toLp v))

variable {N : ℕ} {ψ φ : E (N+1) × ℝ → ℝ}

lemma truncate {S : Set (E (N+1) × ℝ)} (hs : tsupport ψ ⊆ S) (i : Fin (N+1))
    (u v : E (N+1) × ℝ → ℝ) :
    (∫ p in S, u p * partialX ψ p i) = (∫ p, u p * partialX ψ p i) ∧
    (∫ p in S, v p * ψ p) = (∫ p, v p * ψ p) := by
  constructor
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    have h : fderiv ℝ ψ p = 0 := not_ne_iff.mp
      (fun hn => hp (hs (tsupport_fderiv_subset ℝ (subset_tsupport _ hn))))
    simp [partialX,h]
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    have h : ψ p = 0 := not_ne_iff.mp (fun hn => hp (hs (subset_tsupport ψ hn)))
    rw [h,mul_zero]

lemma ibp {S : Set (E (N+1) × ℝ)} (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ S) (i : Fin (N+1)) :
    (∫ p in S, φ p * partialX ψ p i) = - ∫ p in S, partialX φ p i * ψ p := by
  have hψ' : HasCompactSupport (fun p => partialX ψ p i) :=
    (hc.fderiv ℝ).comp_left (g := fun f : E (N+1) × ℝ →L[ℝ] ℝ =>
      f (EuclideanSpace.single i 1, 0)) rfl
  obtain ⟨H,K⟩ := truncate hs i φ (fun p => partialX φ p i)
  rw [H,K]
  have hH : (volume : Measure (E (N+1) × ℝ)).IsAddHaarMeasure := by
    change ((volume : Measure (E (N+1))).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := (EuclideanSpace.single i 1, 0)) (f := φ) (g := ψ)
    (((px hφ i).mul hψ.continuous).integrable_of_hasCompactSupport
      (hc.mul_left (f := fun p => partialX φ p i)))
    ((hφ.continuous.mul (px hψ i)).integrable_of_hasCompactSupport
      (hψ'.mul_left (f := φ)))
    ((hφ.continuous.mul hψ.continuous).integrable_of_hasCompactSupport (hc.mul_left (f := φ)))
    (fun p _ => hφ.differentiable one_ne_zero p) (fun p _ => hψ.differentiable one_ne_zero p)

end RepairGraphs

lemma graph_has_weak {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    ∀ {u : X → ℝ} {g : F}, Integrable u μ → (∀ i, Integrable (fun y => g y i) μ) →
    (∀ r ∈ Ioo (0:ℝ) 1, Graph (Later r) u g) → HasWeakSpatialGrad Ω 1 u g := by
  dsimp only
  intro u g hu hg hG
  refine ⟨hu,hg,?_⟩
  intro i ψ hψ hc hs
  obtain ⟨r,hr,hr'⟩ : ∃ r ∈ Ioo (0:ℝ) 1, tsupport ψ ⊆ Ω ×ˢ Ioo r 1 := by
    by_cases h : (tsupport ψ).Nonempty
    · obtain ⟨p,hp,hp'⟩ := hc.exists_isMinOn h continuous_snd.continuousOn
      have hp₀ := (hs hp).2.1
      have hp₁ := (hs hp).2.2
      refine ⟨p.2/2, ⟨half_pos hp₀, (half_lt_self hp₀).trans hp₁⟩, ?_⟩
      exact fun q hq => ⟨(hs hq).1, (half_lt_self hp₀).trans_le (hp' hq), (hs hq).2.2⟩
    · exact ⟨1/2, by norm_num, fun p hp => (h ⟨p,hp⟩).elim⟩
  obtain ⟨hu',hg',f,hf,h₁,h₂⟩ := hG r hr
  have hl := pair (f := f) (fun j => mem hΩ r (hf j).continuous) hu' (mem hΩ r (px hψ i)) h₁
  have ha := pair (f := fun j p => partialX (f j) p i)
    (fun j => mem hΩ r (px (hf j) i)) (hg' i) (mem hΩ r hψ.continuous) (h₂ i)
  obtain ⟨H,K⟩ := RepairGraphs.truncate hs i u (fun p => g p i)
  obtain ⟨H',K'⟩ := RepairGraphs.truncate hr' i u (fun p => g p i)
  rw [H,K,← H',← K']
  exact tendsto_nhds_unique hl
    (ha.neg.congr (fun j => (ibp (hf j) hψ hc hr' i).symm))

end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Remove the truncation from the repaired scalar equation.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

open scoped ContDiff
set_option maxHeartbeats 1500000 in
lemma bounded_repair {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω)
    (h2 : H2) (h4 : H4) :
    let X := E (N+1) × ℝ
    let F := X → Fin (N+1) → ℝ
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Cyl := fun (z : X) (r : ℝ) => (Ω ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    let Mor := fun (K : Set X) (g : F) (α A R : ℝ) => ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ p in Cyl z r, ∑ i, (g p i)^2) ≤ A*r^((N+1:ℝ)+2*α)
    let Cap := fun (T : ℝ) (b : F) => ∀ t ∈ Ioo (0:ℝ) T, ∃ α D R : ℝ,
      0 < α ∧ 0 < D ∧ 0 < R ∧ R^2 ≤ t ∧ Mor (Slab t T) b α D R
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let div := fun (a : F) (p : X) => ∑ i, partialX (fun y => a y i) p i
    let vel := fun (a : F) (p : X) (i : Fin (N+1)) => partialT (fun y => a y i) p
    let psi := fun (f : ℝ → F) (k : ℝ) (y : X) => k + div (f k) y
    let Pulse := fun (s d : X → ℝ) (g b : F) (K : Set X) (C δ r : ℝ)
        (A : F) (f : ℝ → F) (B : ℝ) (W : Set X) =>
      W ⊆ K ∧ MeasurableSet W ∧ 1 ≤ B ∧ B^(2*(N+3))*volume.real W ≤ r ∧
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ (Function.uncurry f) ∧
      (∀ y ∉ K, A y = 0 ∧ ∀ k, f k y = 0) ∧
      (∀ y k, |deriv (psi f · y) k-1| ≤ 1/2) ∧
      (∀ y ∈ K, y ∉ W → |psi f 0 y|+|div A y| ≤ r) ∧
      (∀ y ∈ K, ∀ k, |k| ≤ δ →
        let u := s y + psi f k y
        let e := d y + div A y
        |e|+δ ≤ u ∧ u ≤ C ∧ ∀ i,
        |vel (f k) y i + S s d g b y i -
          M u e (g y i+partialX (psi f k) y i) (b y i+partialX (div A) y i)| ≤
            C*(|k|+r+W.indicator (fun _ => B) y))
    let MarginAt := fun (s d : X → ℝ) (Z : Set X) (δ C : ℝ) => ∀ y ∈ Z, |d y|+δ ≤ s y ∧ s y+δ ≤ C
    let rc := fun (s : X → ℝ) (f : ℝ → F) (z : X → ℝ) (y : X) => s y + psi f (z y) y
    let rv := fun (g : F) (f : ℝ → F) (z : X → ℝ) (w : F) (y : X) (i : Fin (N+1)) =>
      g y i + partialX (psi f (z y)) y i + w y i
    let AF := fun (s d : X → ℝ) (g b : F) (A : F) (f : ℝ → F) (T σ : ℝ) =>
      let Y := spaceTime Ω T
      ∃ (z : X → ℝ) (w : F), ContinuousOn z (Slab 0 T) ∧ (∀ y ∈ Y, |z y| ≤ σ) ∧
        (∀ i, IntegrableOn (fun p => w p i) Y ∧ (∫ y in Y, |w y i|) ≤ σ) ∧
        let u := rc s f z
        let v := rv g f z w
        let e := d + div A
        let c := b + partialX (div A)
        Graph Y u v ∧ Evol T (fun x => s (x,0)) u (S u e v c) ∧
        ∃ τ : ℝ, 0 < τ ∧ (∀ y ∈ Slab 0 T, y.2 ≤ τ → u y = s y) ∧
          (∀ᵐ y ∂volume.restrict (spaceTime Ω τ), v y = g y)
    ∀ {T C δ : ℝ} {s d : X → ℝ} {g b : F} {K : Set X},
    0 < T → 0 < δ → Graph (spaceTime Ω T) s g → Graph (spaceTime Ω T) d b →
    ContinuousOn s (Slab 0 T) → ContinuousOn d (Slab 0 T) → ContinuousOn g (spaceTime Ω T) →
    MarginAt s d (spaceTime Ω T) δ C → Evol T (fun x => s (x,0)) s (S s d g b) →
    IsCompact K → K ⊆ spaceTime Ω T → Cap T b →
    ∀ σ ∈ Ioc (0:ℝ) δ, ∃ r ∈ Ioc (0:ℝ) σ, ∀ A f B W,
      Pulse s d g b K C δ r A f B W → AF s d g b A f T σ := by
  intro X F Slab Cyl Mor Cap Graph Evol M S div vel psi Pulse MarginAt rc rv AF T C δ s d g b K hT hδ hg hb hs hd hgc hm hp hk hsub hmorr σ hσ
  let Y := spaceTime Ω T
  let J := fun (u e : X → ℝ) (v c : F) (p : X) (i : Fin (N+1)) =>
    (1+max 0 (min (u p/2) (C/2)))*v p i-e p*c p i/2
  have hy : MeasurableSet Y := hΩ.1.measurableSet.prod measurableSet_Ioo
  have hin : ∀ᵐ y ∂volume.restrict Y, y ∈ Y := ae_restrict_mem hy
  have hle (y) (hy : y ∈ Y) : 0 ≤ s y ∧ s y ≤ C := by
    obtain ⟨h₁,h₂⟩ := hm y hy
    exact ⟨by linarith [abs_nonneg (d y)],by linarith⟩
  have eq : Evol T (fun x => s (x,0)) s (J s d g b) := by
    refine law_congr (T := T) (Ω := Ω) hp EventuallyEq.rfl ?_
    filter_upwards [hin] with y hy
    funext k
    exact (cut_inside _ _ (hle y hy).1 (hle y hy).2).symm
  obtain ⟨r,hr,h⟩ := apply_repair h4 h2 N Ω T C δ hΩ hT hδ s d g b hg hb hs hd hgc hm
    eq K hk hsub hmorr σ hσ.1
  refine ⟨r,hr,?_⟩
  intro A f B W hP
  obtain ⟨hW,hmW,hB,hv,ha,hf,h₀,h₁,h₂,h₃⟩ := hP
  have he (y) (hy : y ∈ K) (k) (hk : |k| ≤ δ) :
      let u := s y + psi f k y
      let e := d y + div A y
      |e|+δ ≤ u ∧ u ≤ C ∧ ∀ i,
      |vel (f k) y i + J s d g b y i -
        ((1+max 0 (min (u/2) (C/2)))*(g y i+partialX (psi f k) y i) -
          e*(b y i+partialX (div A) y i)/2)| ≤ C*(|k|+r+W.indicator (fun _ => B) y) := by
    obtain ⟨h₄,h₅,h₆⟩ := h₃ y hy k hk
    refine ⟨h₄,h₅,?_⟩
    intro i
    have hpos : 0 ≤ s y+psi f k y := by linarith [abs_nonneg (d y+div A y)]
    unfold J
    rw [cut_inside _ _ (hle y (hsub hy)).1 (hle y (hsub hy)).2,cut_inside _ _ hpos h₅]
    exact h₆ i
  obtain ⟨z,w,hz,hz',hw,hG,hL,hτ⟩ := h A f B W hW hmW hB hv ha hf h₀ h₁ h₂ he
  let : IsFiniteMeasure (volume.restrict Y) := isFiniteMeasure_restrict.mpr
    (hΩ.2.2.1.prod (Metric.isBounded_Ioo 0 T)).measure_lt_top.ne
  refine ⟨z,w,hz,hz',fun k => ⟨(hw k).1.integrable (by norm_num),(hw k).2⟩,hG,?_,hτ⟩
  let u := rc s f z
  let v := rv g f z w
  let e := d+div A
  let c := b+partialX (div A)
  refine law_congr (Ω := Ω) (T := T) (u := u) (g := J u e v c) hL EventuallyEq.rfl ?_
  filter_upwards [hin] with y hy
  have hu : 0 ≤ u y ∧ u y ≤ C := by
    have hsmall := (hz' y hy).trans hσ.2
    by_cases hky : y ∈ K
    · obtain ⟨h₄,h₅,_⟩ := h₃ y hky (z y) hsmall
      exact ⟨(add_nonneg (abs_nonneg _) hδ.le).trans h₄,h₅⟩
    · have hft : ∀ p ∉ K, f (z y) p = 0 := fun p hp => (h₀ p hp).2 _
      have hf₀ : div (f (z y)) y = 0 := (PriceBridge.pulse_off hk hft hky).1
      have hu' : u y = s y + z y := by simp [u,rc,psi,hf₀]
      rw [hu']
      obtain ⟨h₄,h₅⟩ := hm y hy
      exact ⟨by linarith [(abs_le.mp hsmall).1,abs_nonneg (d y)],by linarith [(abs_le.mp hsmall).2]⟩
  funext i
  exact cut_inside _ _ hu.1 hu.2

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Return from the translated cylinder.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

variable {N : ℕ} {Ω : Set (E (N+1))} {t : ℝ}

lemma return_event {P : E (N+1) × ℝ → Prop}
    (h : ∀ᵐ p ∂volume.restrict (spaceTime Ω (1-t)), P (p+(0,t))) :
    ∀ᵐ p ∂volume.restrict (Ω ×ˢ Ioo t 1), P p := by
  have h' := (timeTranslate_inverse_map Ω t 1).quasiMeasurePreserving.ae h
  simpa only [add_assoc,Prod.mk_add_mk,neg_add_cancel,add_zero,Prod.mk_zero_zero] using h'

lemma return_slab {p : E (N+1) × ℝ} (hp : p ∈ closure Ω ×ˢ Icc t 1) :
    p-(0,t) ∈ closure Ω ×ˢ Icc 0 (1-t) := by
  simp only [Prod.fst_sub,Prod.snd_sub,sub_zero,mem_prod,mem_Icc]
  exact ⟨hp.1,sub_nonneg.mpr hp.2.1,by linarith [hp.2.2]⟩

lemma return_integral {v w : E (N+1) × ℝ → ℝ} {σ : ℝ}
    (he : ∀ p, w (p+(0,t)) = v p)
    (h : IntegrableOn v (spaceTime Ω (1-t)) ∧ (∫ y in spaceTime Ω (1-t), |v y|) ≤ σ) :
    IntegrableOn w (Ω ×ˢ Ioo t 1) ∧ (∫ y in Ω ×ˢ Ioo t 1, |w y|) ≤ σ := by
  constructor
  · apply ((timeTranslate_map Ω t 1).integrable_comp_emb
      (MeasurableEquiv.addRight _).measurableEmbedding).mp
    have he' : w ∘ (fun p => p+((0,t) : E (N+1) × ℝ)) = v := funext he
    rw [he']
    exact h.1
  · rw [← timeTranslate_integral Ω t 1]
    simp only [he]
    exact h.2

lemma return_early {V : Type*} {u v : E (N+1) × ℝ → V} {τ τ' : ℝ}
    (hΩ : IsOpen Ω) (hτ : τ' < t+τ)
    (h : ∀ᵐ y ∂volume.restrict (spaceTime Ω τ), u (y+(0,t)) = v (y+(0,t))) :
    ∀ᵐ p ∂volume.restrict (Ω ×ˢ Ioo t 1), p.2 ≤ τ' → u p = v p := by
  apply return_event
  have hh := (ae_restrict_iff' (hΩ.measurableSet.prod measurableSet_Ioo)).mp h
  filter_upwards [ae_restrict_of_ae hh,
    ae_restrict_mem (μ := volume) (hΩ.measurableSet.prod
      (measurableSet_Ioo (a := (0:ℝ)) (b := 1-t)))] with y hy hm
  intro hy'
  have he : y.2+t ≤ τ' := hy'
  exact hy ⟨hm.1,hm.2.1,by linarith⟩

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Recover the early agreement needed for gluing.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

open scoped ContDiff
set_option maxHeartbeats 1300000 in
lemma lift_correction {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let F := X → Fin (N+1) → ℝ
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Span := fun (t : ℝ) (s : X → ℝ) (u : X → ℝ) (v : F) =>
      Evol (1-t) (fun x => s (x,t)) (fun p => u (p+(0,t))) (fun p => v (p+(0,t)))
    let div := fun (a : F) (p : X) => ∑ i, partialX (fun y => a y i) p i
    let psi := fun (f : ℝ → F) (k : ℝ) (y : X) => k + div (f k) y
    let rc := fun (s : X → ℝ) (f : ℝ → F) (z : X → ℝ) (y : X) => s y + psi f (z y) y
    let rv := fun (g : F) (f : ℝ → F) (z : X → ℝ) (w : F) (y : X) (i : Fin (N+1)) =>
      g y i + partialX (psi f (z y)) y i + w y i
    let sh := fun (t : ℝ) (p : X) => p+(0,t)
    let AF := fun (s d : X → ℝ) (g b : F) (A : F) (f : ℝ → F) (T σ : ℝ) =>
      let Y := spaceTime Ω T
      ∃ (z : X → ℝ) (w : F), ContinuousOn z (Slab 0 T) ∧ (∀ y ∈ Y, |z y| ≤ σ) ∧
        (∀ i, IntegrableOn (fun p => w p i) Y ∧ (∫ y in Y, |w y i|) ≤ σ) ∧
        let u := rc s f z
        let v := rv g f z w
        let e := d + div A
        let c := b + partialX (div A)
        Graph Y u v ∧ Evol T (fun x => s (x,0)) u (S u e v c) ∧
        ∃ τ : ℝ, 0 < τ ∧ (∀ y ∈ Slab 0 T, y.2 ≤ τ → u y = s y) ∧
          (∀ᵐ y ∂volume.restrict (spaceTime Ω τ), v y = g y)
    let Lifted := fun (s d : X → ℝ) (g b : F) (A : F) (f : ℝ → F) (t σ : ℝ) =>
      ∃ (z : X → ℝ) (w : F), ContinuousOn z (Slab t 1) ∧ (∀ y ∈ Later t, |z y| ≤ σ) ∧
        (∀ i, IntegrableOn (fun p => w p i) (Later t) ∧ (∫ y in Later t, |w y i|) ≤ σ) ∧
        let u := rc s f z
        let v := rv g f z w
        let e := d + div A
        let c := b + partialX (div A)
        Graph (Later t) u v ∧ Span t s u (S u e v c) ∧
        ∃ τ ∈ Ioo t 1, (∀ y ∈ Slab t 1, y.2 ≤ τ → u y = s y) ∧
          (∀ᵐ y ∂volume.restrict (Later t), y.2 ≤ τ → v y = g y)
    ∀ {s d : X → ℝ} {g b : F} {A : F} {f : ℝ → F} {t σ : ℝ},
    t < 1 → ContDiff ℝ ∞ A → ContDiff ℝ ∞ (Function.uncurry f) →
    AF (s ∘ sh t) (d ∘ sh t) (g ∘ sh t) (b ∘ sh t)
      (A ∘ sh t) (fun k => f k ∘ sh t) (1-t) σ →
    Lifted s d g b A f t σ := by
  intro X F Slab Later Graph M S Evol Span div psi rc rv sh AF Lifted s d g b A f t σ ht ha hf h
  obtain ⟨z',w',hz',hb',hw',hG,hP,τ,hτ,he,hE⟩ := h
  let z := fun p : X => z' (p-(0,t))
  let w := fun p : X => w' (p-(0,t))
  let u := rc s f z
  let v := rv g f z w
  let e := d+div A
  let c := b+partialX (div A)
  let f' := fun k => f k ∘ sh t
  have hz (p) : z (sh t p) = z' p := congrArg z' (add_sub_cancel_right _ _)
  have hw (p) : w (sh t p) = w' p := congrArg w' (add_sub_cancel_right _ _)
  obtain ⟨_,_,hD,hX,_,hH,hF⟩ := pulse_shift_id (A := A) (f := f) t ha hf
  change div (A ∘ sh t) = div A ∘ sh t at hD
  change partialX (div (A ∘ sh t)) = partialX (div A) ∘ sh t at hX
  change ∀ k, psi f' k = psi f k ∘ sh t at hH
  change ∀ k, partialX (psi f' k) = partialX (psi f k) ∘ sh t at hF
  have h₁ : rc (s ∘ sh t) f' z' = u ∘ sh t := by
    funext p
    change s (sh t p)+psi f' (z' p) p = s (sh t p)+psi f (z (sh t p)) (sh t p)
    rw [hH,hz]
    rfl
  have h₂ : rv (g ∘ sh t) f' z' w' = v ∘ sh t := by
    funext p i
    change g (sh t p) i+partialX (psi f' (z' p)) p i+w' p i =
      g (sh t p) i+partialX (psi f (z (sh t p))) (sh t p) i+w (sh t p) i
    rw [hF,hz,hw]
    rfl
  have h₃ : (d ∘ sh t)+div (A ∘ sh t) = e ∘ sh t := by rw [hD]; rfl
  have h₄ : (b ∘ sh t)+partialX (div (A ∘ sh t)) = c ∘ sh t := by rw [hX]; rfl
  have h₅ : (fun x => (s ∘ sh t) (x,0)) = fun x => s (x,t) := by
    funext x
    exact congrArg s (Prod.ext (add_zero _) (zero_add _))
  change Graph (spaceTime Ω (1-t)) (rc (s ∘ sh t) f' z') (rv (g ∘ sh t) f' z' w') at hG
  rw [h₁,h₂] at hG
  change Evol (1-t) (fun x => (s ∘ sh t) (x,0)) (rc (s ∘ sh t) f' z')
    (S (rc (s ∘ sh t) f' z') ((d ∘ sh t)+div (A ∘ sh t)) (rv (g ∘ sh t) f' z' w')
      ((b ∘ sh t)+partialX (div (A ∘ sh t)))) at hP
  rw [h₅,h₁,h₃,h₂,h₄] at hP
  refine ⟨z,w,?_,?_,fun i => return_integral (t := t) (fun p => congrFun (hw p) i) (hw' i),
    (graph_time_equiv hΩ t u v).mpr hG,hP,?_⟩
  · exact hz'.comp (continuousOn_id.sub continuousOn_const) (fun _ hy => return_slab hy)
  · exact fun p hp => hb' _ (shift_back hp)
  let τ' := t+min τ (1-t)/2
  have hpos : 0 < min τ (1-t) := lt_min hτ (sub_pos.mpr ht)
  have hτ' : τ' < t+τ := by unfold τ'; linarith [min_le_left τ (1-t)]
  refine ⟨τ',⟨by unfold τ'; linarith,by unfold τ'; linarith [min_le_right τ (1-t)]⟩,?_,?_⟩
  · intro y hy hyt
    obtain ⟨p,rfl⟩ : ∃ p, y = sh t p := ⟨y-(0,t),(sub_add_cancel _ _).symm⟩
    have hy' := return_slab hy
    change sh t p-(0,t) ∈ Slab 0 (1-t) at hy'
    have hps : sh t p-(0,t) = p := add_sub_cancel_right _ _
    rw [hps] at hy'
    change p.2+t ≤ τ' at hyt
    exact (congrFun h₁ p).symm.trans (he p hy' (by linarith))
  · exact return_early (u := v) (v := g) hΩ.1 hτ'
      (hE.mono fun p hp => (congrFun h₂ p).symm.trans hp)

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Use the repair on a positive-time subcylinder.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

open scoped ContDiff
set_option maxHeartbeats 1100000 in
lemma shifted_repair {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω)
    (h2 : H2) (h4 : H4) :
    let X := E (N+1) × ℝ
    let F := X → Fin (N+1) → ℝ
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Span := fun (t : ℝ) (s : X → ℝ) (u : X → ℝ) (v : F) =>
      Evol (1-t) (fun x => s (x,t)) (fun p => u (p+(0,t))) (fun p => v (p+(0,t)))
    let Cyl := fun (z : X) (r : ℝ) => (Ω ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    let Mor := fun (K : Set X) (g : F) (α A R : ℝ) => ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ p in Cyl z r, ∑ i, (g p i)^2) ≤ A*r^((N+1:ℝ)+2*α)
    let PM := fun g : F => ∀ t ∈ Ioo (0:ℝ) 1, ∃ α A R : ℝ,
      0 < α ∧ 0 < A ∧ 0 < R ∧ R^2 ≤ t ∧ Mor (Slab t 1) g α A R
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let div := fun (a : F) (p : X) => ∑ i, partialX (fun y => a y i) p i
    let vel := fun (a : F) (p : X) (i : Fin (N+1)) => partialT (fun y => a y i) p
    let psi := fun (f : ℝ → F) (k : ℝ) (y : X) => k + div (f k) y
    let Pulse := fun (s d : X → ℝ) (g b : F) (K : Set X) (C δ r : ℝ)
        (A : F) (f : ℝ → F) (B : ℝ) (W : Set X) =>
      W ⊆ K ∧ MeasurableSet W ∧ 1 ≤ B ∧ B^(2*(N+3))*volume.real W ≤ r ∧
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ (Function.uncurry f) ∧
      (∀ y ∉ K, A y = 0 ∧ ∀ k, f k y = 0) ∧
      (∀ y k, |deriv (psi f · y) k-1| ≤ 1/2) ∧
      (∀ y ∈ K, y ∉ W → |psi f 0 y|+|div A y| ≤ r) ∧
      (∀ y ∈ K, ∀ k, |k| ≤ δ →
        let u := s y + psi f k y
        let e := d y + div A y
        |e|+δ ≤ u ∧ u ≤ C ∧ ∀ i,
        |vel (f k) y i + S s d g b y i -
          M u e (g y i+partialX (psi f k) y i) (b y i+partialX (div A) y i)| ≤
            C*(|k|+r+W.indicator (fun _ => B) y))
    let MarginAt := fun (s d : X → ℝ) (Z : Set X) (δ C : ℝ) => ∀ y ∈ Z, |d y|+δ ≤ s y ∧ s y+δ ≤ C
    let rc := fun (s : X → ℝ) (f : ℝ → F) (z : X → ℝ) (y : X) => s y + psi f (z y) y
    let rv := fun (g : F) (f : ℝ → F) (z : X → ℝ) (w : F) (y : X) (i : Fin (N+1)) =>
      g y i + partialX (psi f (z y)) y i + w y i
    let Lifted := fun (s d : X → ℝ) (g b : F) (A : F) (f : ℝ → F) (t σ : ℝ) =>
      ∃ (z : X → ℝ) (w : F), ContinuousOn z (Slab t 1) ∧ (∀ y ∈ Later t, |z y| ≤ σ) ∧
        (∀ i, IntegrableOn (fun p => w p i) (Later t) ∧ (∫ y in Later t, |w y i|) ≤ σ) ∧
        let u := rc s f z
        let v := rv g f z w
        let e := d + div A
        let c := b + partialX (div A)
        Graph (Later t) u v ∧ Span t s u (S u e v c) ∧
        ∃ τ ∈ Ioo t 1, (∀ y ∈ Slab t 1, y.2 ≤ τ → u y = s y) ∧
          (∀ᵐ y ∂volume.restrict (Later t), y.2 ≤ τ → v y = g y)
    ∀ {t C δ : ℝ} {s d : X → ℝ} {g b : F} {K : Set X},
    t ∈ Ioo (0:ℝ) 1 → 0 < δ → Graph (Later t) s g → Graph (Later t) d b →
    ContinuousOn s (Slab t 1) → ContinuousOn d (Slab t 1) → ContinuousOn g (Later t) →
    MarginAt s d (Later t) δ C → Span t s s (S s d g b) →
    IsCompact K → K ⊆ Later t → PM b →
    ∀ σ ∈ Ioc (0:ℝ) δ, ∃ r ∈ Ioc (0:ℝ) σ, ∀ A f B W,
      Pulse s d g b K C δ r A f B W → Lifted s d g b A f t σ := by
  intro X F Slab Later Graph Evol Span Cyl Mor PM M S div vel psi Pulse MarginAt rc rv Lifted t C δ s d g b K ht hδ hg hb hs hd hgc hm hp hk hsub hmorr σ hσ
  let Z := fun p : X => p+(0,t)
  have hz : Continuous Z := continuous_id.add continuous_const
  have h₁ : MapsTo Z (Slab 0 (1-t)) (Slab t 1) := by
    intro p hy
    have hh := shift_slab hy
    rwa [zero_add] at hh
  have h₂ : MapsTo Z (spaceTime Ω (1-t)) (Later t) := fun p hy => shift_forward hy
  have h₃ : (Z ⁻¹' K) ⊆ spaceTime Ω (1-t) := by
    intro p hy
    have hz' : Z p - (0,t) = p := add_sub_cancel_right _ _
    exact hz' ▸ shift_back (hsub (show Z p ∈ K from hy))
  have h₄ : IsCompact (Z ⁻¹' K) :=
    (Homeomorph.addRight ((0,t) : E (N+1) × ℝ)).isCompact_preimage.mpr hk
  have h₅ : (fun x => (s ∘ Z) (x,0)) = fun x => s (x,t) := by
    funext x
    exact congrArg s (Prod.ext (add_zero _) (zero_add _))
  have he : Evol (1-t) (fun x => (s ∘ Z) (x,0)) (s ∘ Z)
      (S (s ∘ Z) (d ∘ Z) (g ∘ Z) (b ∘ Z)) := by
    rw [h₅]
    exact hp
  obtain ⟨r,hr,h⟩ := bounded_repair hΩ h2 h4 (T := 1-t) (C := C) (δ := δ)
    (s := s ∘ Z) (d := d ∘ Z) (g := g ∘ Z) (b := b ∘ Z)
    (sub_pos.mpr ht.2) hδ ((graph_time_equiv hΩ t s g).mp hg)
    ((graph_time_equiv hΩ t d b).mp hb)
    (hs.comp hz.continuousOn h₁) (hd.comp hz.continuousOn h₁)
    (hgc.comp hz.continuousOn h₂) (fun y hy => hm _ (h₂ hy)) he h₄ h₃
    (translate_morrey (Ω := Ω) (b := b) ht hmorr) σ hσ
  refine ⟨r,hr,?_⟩
  intro A f B W H
  have hf := (show Pulse s d g b K C δ r A f B W from H).2.2.2.2
  exact lift_correction hΩ (s := s) (d := d) (g := g) (b := b) (t := t) ht.2 hf.1 hf.2.1
    (h (A ∘ Z) (fun k => f k ∘ Z) B (Z ⁻¹' W) (pulse_shift t H))

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open OMA.S_arxiv_2304_04329 MeasureTheory Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

namespace RepairWave
variable {N : ℕ}

lemma differentiated {h : ℝ → E (N+1) × ℝ → ℝ}
    (hh : ContDiff ℝ ∞ (Function.uncurry h)) (i : Fin (N+1)) :
    ContDiff ℝ ∞ (fun p : ℝ × (E (N+1) × ℝ) => partialX (h p.1) p.2 i) := by
  have he (p : ℝ × (E (N+1) × ℝ)) :
      partialX (h p.1) p.2 i = fderiv ℝ (Function.uncurry h) p
        (0,(EuclideanSpace.single i 1,0)) := by
    have hd := (hasFDerivAt_const p.1 p.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
    rw [partialX, show h p.1 = (Function.uncurry h) ∘ (fun q => (p.1,id q)) from rfl,
      ((hh.differentiable (by simp) p).hasFDerivAt.comp p.2 hd).fderiv]
    rfl
  simp_rw [he]
  exact (hh.fderiv_right (by simp)).clm_apply contDiff_const

lemma bound {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ k, |deriv h k-1| ≤ 1/2) (x : ℝ) :
    |h x - h 0| ≤ 2*|x| := by
  have hb (k : ℝ) : ‖deriv h k‖ ≤ 2 := by
    have he := abs_le.mp (hd k)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  simpa only [Real.norm_eq_abs,sub_zero] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun k _ => hh.differentiable (by simp) k) (fun k _ => hb k) (mem_univ 0) (mem_univ x)

lemma vanish {K : Set (E (N+1) × ℝ)} (hk : IsCompact K)
    {a : E (N+1) × ℝ → Fin (N+1) → ℝ} (ha : ∀ y ∉ K, a y = 0)
    {y : E (N+1) × ℝ} (hy : y ∉ K) (k : ℝ) (i : Fin (N+1)) :
    partialX (fun p => k + ∑ j, partialX (a · j) p j) y i = 0 := by
  have he : (fun p => k + ∑ j, partialX (a · j) p j) =ᶠ[𝓝 y] (fun _ => k) := by
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hy] with z hz
    refine add_eq_left.mpr (Finset.sum_eq_zero fun j _ => ?_)
    have h : (a · j) =ᶠ[𝓝 z] (fun _ => (0:ℝ)) :=
      (hk.isClosed.isOpen_compl.eventually_mem hz).mono (fun _ hx => congrFun (ha _ hx) j)
    rw [partialX,h.fderiv_eq]
    simp
  rw [partialX, he.fderiv_eq]
  simp

end RepairWave

open RepairWave

lemma corrected_bounds {N : ℕ} {Ω : Set (E (N+1))}  :
    let X := E (N+1) × ℝ
    let F := X → Fin (N+1) → ℝ
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let div := fun (a : F) (p : X) => ∑ i, partialX (fun y => a y i) p i
    let psi := fun (f : ℝ → F) (k : ℝ) (y : X) => k + div (f k) y
    ∀ {s : X → ℝ} {g : F} {t r σ C : ℝ} {K : Set X} {f : ℝ → F} {z : X → ℝ} {w : F},
    t ∈ Ioo (0:ℝ) 1 → IsCompact K → K ⊆ Later t →
    ContDiff ℝ ∞ (Function.uncurry f) → (∀ y ∉ K, ∀ k, f k y = 0) →
    (∀ y k, |deriv (psi f · y) k-1| ≤ 1/2) →
    0 < σ → (∀ a : X → ℝ, Measurable a → (∀ y, |a y| ≤ σ) → ∀ i,
      (∫ y in K, |partialX (psi f (a y)) y i - partialX (psi f 0) y i|) ≤ C*(σ+r)) →
    ContinuousOn s (Slab t 1) → ContinuousOn z (Slab t 1) →
    (∀ y ∈ Later t, |z y| ≤ σ) → (∀ i, IntegrableOn (fun y => w y i) (Later t) ∧
       (∫ y in Later t, |w y i|) ≤ σ) →
    let u := fun y => s y+psi f (z y) y
    let v := fun y i => g y i+partialX (psi f (z y)) y i+w y i
    ContinuousOn u (Slab t 1) ∧ (∀ y ∈ Later t, |u y - (s y+psi f 0 y)| ≤ 2*σ) ∧
    ∀ i, (∫ y in Later t, |v y i - (g y i+partialX (psi f 0) y i)|) ≤ C*(σ+r)+σ := by
  intro X F Slab Later div psi s g t r σ C K f z w _ hk hkt hf hf₀ hd hσ hcost hs hz hb hw u v
  have hp : ContDiff ℝ ∞ (Function.uncurry (psi f)) := by
    refine contDiff_fst.add (ContDiff.sum fun i _ => ?_)
    exact differentiated (h := fun k y => f k y i) (contDiff_pi.mp hf i) i
  refine ⟨hs.add (hp.continuous.comp_continuousOn (hz.prodMk continuousOn_id)), ?_, ?_⟩
  · intro y hy
    have h : ContDiff ℝ ∞ (fun k => psi f k y) :=
      hp.comp (contDiff_id.prodMk contDiff_const)
    change |s y + psi f (z y) y - (s y + psi f 0 y)| ≤ _
    rw [add_sub_add_left_eq_sub]
    exact (bound h (hd y) (z y)).trans (mul_le_mul_of_nonneg_left (hb y hy) (by norm_num))
  intro i
  let a := K.indicator z
  have hzK := hz.mono (show K ⊆ Slab t 1 from hkt.trans (Set.prod_mono subset_closure Ioo_subset_Icc_self))
  have haK : ContinuousOn a K := hzK.congr (fun y hy => indicator_of_mem hy _)
  have ha : Measurable a := by
    have h0 : ContinuousOn a Kᶜ :=
      (continuousOn_const (c := (0:ℝ))).congr (fun y hy => indicator_of_notMem hy _)
    exact measurable_of_restrict_of_restrict_compl hk.measurableSet
      (continuousOn_iff_continuous_domRestrict.mp haK).measurable
      (continuousOn_iff_continuous_domRestrict.mp h0).measurable
  have haσ (y : X) : |a y| ≤ σ := by
    by_cases hy : y ∈ K
    · rw [show a y = z y from indicator_of_mem hy _]
      exact hb y (hkt hy)
    · rw [show a y = 0 from indicator_of_notMem hy _, abs_zero]
      exact hσ.le
  let B := fun y => |partialX (psi f (a y)) y i - partialX (psi f 0) y i|
  have hB : ContinuousOn B K := by
    have h := (differentiated hp i).continuous
    exact ((h.comp_continuousOn (haK.prodMk continuousOn_id)).sub
      (h.comp_continuousOn (continuousOn_const.prodMk continuousOn_id))).abs
  have hI : IntegrableOn (K.indicator B) (Later t) :=
    ((hB.integrableOn_compact hk).integrable_indicator hk.measurableSet).mono_measure
      Measure.restrict_le_self
  have hJ := (hw i).1.abs
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hI.add hJ) ?_).trans ?_
  · refine Eventually.of_forall fun y => ?_
    change |g y i + partialX (psi f (z y)) y i + w y i -
      (g y i + partialX (psi f 0) y i)| ≤ K.indicator B y + |w y i|
    rw [add_sub_right_comm, add_sub_add_left_eq_sub]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      unfold B
      rw [show a y = z y from indicator_of_mem hy _]
    · have h (k : ℝ) : partialX (psi f k) y i = 0 :=
        vanish hk (a := f k) (fun p h => hf₀ p h k) hy k i
      rw [h,h,sub_self,abs_zero,indicator_of_notMem hy]
  · simp only [Pi.add_apply]
    rw [integral_add hI hJ,setIntegral_indicator hk.measurableSet,inter_eq_self_of_subset_right hkt]
    exact add_le_add (hcost a ha haσ i) (hw i).2
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Changes of representatives and integrability on the two time intervals.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

lemma graph_congruence {N : ℕ}  :
    let X := E (N+1) × ℝ
    let F := X → Fin (N+1) → ℝ
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    ∀ {Z : Set X} {u v : X → ℝ} {g d : F}, Graph Z u g →
    u =ᵐ[volume.restrict Z] v → g =ᵐ[volume.restrict Z] d → Graph Z v d := by
  intro X F Graph Z u v g d hu he hd
  obtain ⟨hu,hg,φ,hφ,hs,hs'⟩ := hu
  have hd' (i) : (fun y => g y i) =ᵐ[volume.restrict Z] fun y => d y i :=
    hd.mono fun _ h => congrFun h i
  refine ⟨hu.ae_eq he,fun i => (hg i).ae_eq (hd' i),φ,hφ,?_,?_⟩
  · apply hs.congr
    intro j
    exact integral_congr_ae (he.mono fun _ hp => by simp only [hp])
  intro i
  apply (hs' i).congr
  intro j
  exact integral_congr_ae (hd.mono fun _ hp => by simp only [hp])

lemma after_agree {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    ∀ {P : X → Prop} {t : ℝ},
    (∀ y ∈ Y, y.2 ≤ t → P y) → (∀ᵐ y ∂volume.restrict (Later t), P y) → ∀ᵐ y ∂μ, P y := by
  intro X Y μ Later P t h₀ h₁
  have hm : MeasurableSet (Later t) := hΩ.1.measurableSet.prod measurableSet_Ioo
  have hy : MeasurableSet Y := hΩ.1.measurableSet.prod measurableSet_Ioo
  have hh := (ae_restrict_iff' hm).mp h₁
  filter_upwards [ae_restrict_mem (μ := volume) hy,ae_restrict_of_ae hh] with y hy' he
  exact (le_or_gt y.2 t).elim (h₀ y hy') (fun h => he ⟨hy'.1,h,hy'.2.2⟩)

lemma late_extension {N : ℕ} {Ω : Set (E (N+1))} {t₀ : ℝ} {X : Type*} [NormedAddCommGroup X] {v w : E (N+1) × ℝ → X}
    (hΩ : IsBoundedLipschitzDomain Ω) (hv : Integrable v (volume.restrict (spaceTime Ω 1)))
    (hw : IntegrableOn w (Ω ×ˢ Ioo t₀ 1))
    (he : ∀ z ∈ spaceTime Ω 1, z.2 ≤ t₀ → w z = v z) : Integrable w (volume.restrict (spaceTime Ω 1)) := by
  let Q := spaceTime Ω 1
  let R := Ω ×ˢ Ioo t₀ 1
  have hm : MeasurableSet (Q \ R) := (hΩ.1.prod isOpen_Ioo).measurableSet.diff
    (hΩ.1.prod isOpen_Ioo).measurableSet
  have h₁ : IntegrableOn w (Q \ R) := by
    apply (IntegrableOn.mono_set (show IntegrableOn v Q volume from hv) sdiff_subset).congr_fun _ hm
    intro z hz
    exact (he z hz.1 (le_of_not_gt fun h => hz.2 ⟨hz.1.1,h,hz.1.2.2⟩)).symm
  apply (integrableOn_union.mpr ⟨h₁,hw⟩).mono_set
  intro p hp
  by_cases h : p ∈ R
  · exact Or.inr h
  exact Or.inl ⟨hp,h⟩

lemma late_pair {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    ∀ {t : ℝ} {u v y : X → ℝ}, 0 ≤ t → Integrable u μ → Integrable v μ →
    MemLp y 2 (volume.restrict (Later t)) → (∀ p ∈ Y, p.2 ≤ t → y p = u p ∧ v p = u p) →
    Integrable y μ ∧ (∫ p in Y, |y p-v p|) = (∫ p in Later t, |y p-v p|) := by
  intro X Y μ Later t u v y ht hu hv hy he
  let : IsFiniteMeasure (volume.restrict (Later t)) := isFiniteMeasure_restrict.mpr
    (hΩ.2.2.1.prod (Metric.isBounded_Ioo t 1)).measure_lt_top.ne
  have hi := late_extension (t₀ := t) hΩ hu (hy.integrable (by norm_num))
    (fun z hz h => (he z hz h).1)
  have hm : MeasurableSet (Later t) := hΩ.1.measurableSet.prod measurableSet_Ioo
  have hm' : MeasurableSet Y := hΩ.1.measurableSet.prod measurableSet_Ioo
  have hz : (∫ p in Y \ Later t, |y p-v p|) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (hm'.diff hm)] with p hp
    obtain ⟨h₁,h₂⟩ := he p hp.1 (le_of_not_gt fun h => hp.2 ⟨hp.1.1,h,hp.1.2.2⟩)
    simp [h₁,h₂]
  rw [setIntegral_sdiff hm (show IntegrableOn (fun p => |y p-v p|) Y volume from (hi.sub hv).abs)
    (late_inclusion ht)] at hz
  exact ⟨hi,sub_eq_zero.mp hz⟩

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Join the two solutions across an interval of agreement.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 1200000 in
lemma rejoin {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let CG := fun (s : X → ℝ) (g : F) =>
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn s (Slab t 1)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) s g)
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Span := fun (t : ℝ) (s : X → ℝ) (u : X → ℝ) (v : F) =>
      Evol (1-t) (fun x => s (x,t)) (fun p => u (p+(0,t))) (fun p => v (p+(0,t)))
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let Patch := fun (s : X → ℝ) (g : F) (e : X → ℝ) (c : F) (t : ℝ)
        (U : X → ℝ) (V : F) (m n : ℝ) =>
      ∃ (u : X → ℝ) (v : F), CG u v ∧ (∀ y : X, y.2 ≤ t → u y = s y ∧ v y = g y) ∧
        (∀ y ∈ Later t, |u y-U y| ≤ m) ∧ (∀ i, (∫ y in Y, |v y i-V y i|) ≤ n) ∧
        (∀ i, Integrable (fun y => v y i) μ) ∧ Span t s u (S u e v c)
    ∀ {s : X → ℝ} {g : F} {e : X → ℝ} {c : F} {t : ℝ}
      {U : X → ℝ} {V : F} {m n : ℝ} {u : X → ℝ} {v : F},
    t ∈ Ioo (0:ℝ) 1 → CG s g → (∀ i, Integrable (fun y => g y i) μ) →
    (∀ i, Integrable (fun y => V y i) μ) → (∀ y : X, y.2 ≤ t → V y = g y) →
    ContinuousOn u (Slab t 1) → Graph (Later t) u v → Span t s u (S u e v c) →
    (∃ τ ∈ Ioo t 1, (∀ y ∈ Slab t 1, y.2 ≤ τ → u y = s y) ∧
      (∀ᵐ y ∂volume.restrict (Later t), y.2 ≤ τ → v y = g y)) →
    (∀ y ∈ Later t, |u y-U y| ≤ m) → (∀ i, (∫ y in Later t, |v y i-V y i|) ≤ n) →
    Patch s g e c t U V m n := by
  intro X Y μ F Slab Later Graph CG Evol Span M S Patch s g e c t U V m n u v ht hs hi hV ho hu hv hP hE hcu hcv
  obtain ⟨τ,hτ,hu₀,hv₀⟩ := hE
  let x := fun y : X => if t < y.2 then u y else s y
  let w := fun y : X => if t < y.2 then v y else g y
  have h₀ (y : X) (h : y.2 ≤ t) : x y = s y ∧ w y = g y :=
    ⟨if_neg h.not_gt,if_neg h.not_gt⟩
  have h₁ (y : X) (h : t < y.2) : x y = u y ∧ w y = v y :=
    ⟨if_pos h,if_pos h⟩
  have hm : MeasurableSet (Later t) := hΩ.1.measurableSet.prod measurableSet_Ioo
  have ha := ae_restrict_mem (μ := volume) hm
  have he : u =ᵐ[volume.restrict (Later t)] x := ha.mono fun y hy => (h₁ y hy.2.1).1.symm
  have hf : v =ᵐ[volume.restrict (Later t)] w := ha.mono fun y hy => (h₁ y hy.2.1).2.symm
  have hG : Graph (Later t) x w := graph_congruence hv he hf
  have hh : ∀ᵐ p ∂μ, p.2 ≤ τ → x p = s p ∧ w p = g p := by
    refine after_agree hΩ (t := t) (P := fun p => p.2 ≤ τ → x p = s p ∧ w p = g p)
      (fun y _ hy _ => h₀ y hy) ?_
    filter_upwards [ha,hv₀] with y hy hy'
    intro hl
    obtain ⟨hx,hw⟩ := h₁ y hy.2.1
    exact ⟨hx.trans (hu₀ y ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩ hl),hw.trans (hy' hl)⟩
  have hh' (i) : Integrable (fun y => w y i) μ ∧
      (∫ y in Y, |w y i-V y i|) = (∫ y in Later t, |w y i-V y i|) :=
    late_pair hΩ ht.1.le (hi i) (hV i) (hG.2.1 i) (fun y _ hy =>
      ⟨congrFun (h₀ y hy).2 i,congrFun (ho y hy) i⟩)
  refine ⟨x,w,⟨?_,graph_glue hΩ ht.1 hτ.1 hτ.2 hs.2 hG hh⟩,h₀,?_,?_,fun i => (hh' i).1,?_⟩
  · intro r hr
    have hl : ContinuousOn x (Slab r t) := by
      refine ((hs.1 r hr).mono (prod_mono Subset.rfl (Icc_subset_Icc le_rfl ht.2.le))).congr ?_
      exact fun _ hy => (h₀ _ hy.2.2).1
    have hr' : ContinuousOn x (Slab t 1) := by
      refine hu.congr ?_
      intro y hy
      rcases lt_or_ge t y.2 with h|h
      · exact (h₁ y h).1
      · exact (h₀ y h).1.trans (hu₀ y hy (h.trans hτ.1.le)).symm
    refine (hl.union_of_isClosed hr' (isClosed_closure.prod isClosed_Icc)
      (isClosed_closure.prod isClosed_Icc)).mono ?_
    intro y hy
    rcases le_total y.2 t with h|h
    · exact Or.inl ⟨hy.1,hy.2.1,h⟩
    · exact Or.inr ⟨hy.1,h,hy.2.2⟩
  · intro y hy
    rw [(h₁ y hy.2.1).1]
    exact hcu y hy
  · intro i
    rw [(hh' i).2]
    exact (integral_congr_ae (hf.symm.mono fun _ hy => by simp only [hy])).trans_le (hcv i)
  · refine law_congr (Ω := Ω) (T := 1-t) hP ?_ ?_
    · exact (timeTranslate_map Ω t 1).quasiMeasurePreserving.ae_eq he
    · apply (timeTranslate_map Ω t 1).quasiMeasurePreserving.ae_eq
        (show S u e v c =ᵐ[volume.restrict (Later t)] S x e w c from ?_)
      filter_upwards [he,hf] with y hy hf
      funext i
      simp only [S,hy,hf]

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Pass the gradient and density estimates through gluing.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

open scoped ContDiff
lemma support_cancellation {N : ℕ}  :
    let X := E (N+1) × ℝ
    let F := X → Fin (N+1) → ℝ
    let div := fun (a : F) (p : X) => ∑ i, partialX (fun y => a y i) p i
    let psi := fun (f : ℝ → F) (k : ℝ) (y : X) => k + div (f k) y
    ∀ {K : Set X} {A : F} {f : ℝ → F}, IsCompact K →
    (∀ y ∉ K, A y = 0 ∧ ∀ k, f k y = 0) →
    ∀ y ∉ K, div A y = 0 ∧ partialX (div A) y = 0 ∧
      psi f 0 y = 0 ∧ partialX (psi f 0) y = 0 := by
  intro X F div psi K A f hk h y hy
  obtain ⟨h₁,h₂,_⟩ := PriceBridge.pulse_off hk (a := A) (fun p hp => (h p hp).1) hy
  obtain ⟨h₃,h₄,_⟩ := PriceBridge.pulse_off hk (a := f 0) (fun p hp => (h p hp).2 0) hy
  have hz : psi f 0 = div (f 0) := by funext x; simp [psi]
  rw [hz]
  exact ⟨h₁,h₂,h₃,h₄⟩

set_option maxHeartbeats 850000 in
lemma rejoin_pulse {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let CG := fun (s : X → ℝ) (g : F) =>
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn s (Slab t 1)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) s g)
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Span := fun (t : ℝ) (s : X → ℝ) (u : X → ℝ) (v : F) =>
      Evol (1-t) (fun x => s (x,t)) (fun p => u (p+(0,t))) (fun p => v (p+(0,t)))
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let Patch := fun (s : X → ℝ) (g : F) (e : X → ℝ) (c : F) (t : ℝ)
        (U : X → ℝ) (V : F) (m n : ℝ) =>
      ∃ (u : X → ℝ) (v : F), CG u v ∧ (∀ y : X, y.2 ≤ t → u y = s y ∧ v y = g y) ∧
        (∀ y ∈ Later t, |u y-U y| ≤ m) ∧ (∀ i, (∫ y in Y, |v y i-V y i|) ≤ n) ∧
        (∀ i, Integrable (fun y => v y i) μ) ∧ Span t s u (S u e v c)
    let div := fun (a : F) (p : X) => ∑ i, partialX (fun y => a y i) p i
    let vel := fun (a : F) (p : X) (i : Fin (N+1)) => partialT (fun y => a y i) p
    let psi := fun (f : ℝ → F) (k : ℝ) (y : X) => k + div (f k) y
    let Pulse := fun (s d : X → ℝ) (g b : F) (K : Set X) (C δ r : ℝ)
        (A : F) (f : ℝ → F) (B : ℝ) (W : Set X) =>
      W ⊆ K ∧ MeasurableSet W ∧ 1 ≤ B ∧ B^(2*(N+3))*volume.real W ≤ r ∧
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ (Function.uncurry f) ∧
      (∀ y ∉ K, A y = 0 ∧ ∀ k, f k y = 0) ∧
      (∀ y k, |deriv (psi f · y) k-1| ≤ 1/2) ∧
      (∀ y ∈ K, y ∉ W → |psi f 0 y|+|div A y| ≤ r) ∧
      (∀ y ∈ K, ∀ k, |k| ≤ δ →
        let u := s y + psi f k y
        let e := d y + div A y
        |e|+δ ≤ u ∧ u ≤ C ∧ ∀ i,
        |vel (f k) y i + S s d g b y i -
          M u e (g y i+partialX (psi f k) y i) (b y i+partialX (div A) y i)| ≤
            C*(|k|+r+W.indicator (fun _ => B) y))
    let Deform := fun (f : ℝ → F) (K : Set X) (C δ r : ℝ) =>
      ∀ z : X → ℝ, ∀ m, Measurable z → (∀ y, |z y| ≤ m) → m ≤ δ → ∀ i,
        (∫ y in K, |partialX (psi f (z y)) y i-partialX (psi f 0) y i|) ≤ C*(m+r)
    let rc := fun (s : X → ℝ) (f : ℝ → F) (z : X → ℝ) (y : X) => s y + psi f (z y) y
    let rv := fun (g : F) (f : ℝ → F) (z : X → ℝ) (w : F) (y : X) (i : Fin (N+1)) =>
      g y i + partialX (psi f (z y)) y i + w y i
    let Lifted := fun (s d : X → ℝ) (g b : F) (A : F) (f : ℝ → F) (t σ : ℝ) =>
      ∃ (z : X → ℝ) (w : F), ContinuousOn z (Slab t 1) ∧ (∀ y ∈ Later t, |z y| ≤ σ) ∧
        (∀ i, IntegrableOn (fun p => w p i) (Later t) ∧ (∫ y in Later t, |w y i|) ≤ σ) ∧
        let u := rc s f z
        let v := rv g f z w
        let e := d + div A
        let c := b + partialX (div A)
        Graph (Later t) u v ∧ Span t s u (S u e v c) ∧
        ∃ τ ∈ Ioo t 1, (∀ y ∈ Slab t 1, y.2 ≤ τ → u y = s y) ∧
          (∀ᵐ y ∂volume.restrict (Later t), y.2 ≤ τ → v y = g y)
    ∀ {s d : X → ℝ} {g b : F} {K : Set X} {t C δ r σ : ℝ}
      {A : F} {f : ℝ → F} {B : ℝ} {W : Set X},
    t ∈ Ioo (0:ℝ) 1 → IsCompact K → K ⊆ Later t → CG s g →
    (∀ i, Integrable (fun y => g y i) μ) →
    (∀ i, Integrable (fun y => (g+partialX (psi f 0)) y i) μ) →
    Pulse s d g b K C δ r A f B W → Deform f K C δ r → σ ∈ Ioc (0:ℝ) δ →
    Lifted s d g b A f t σ →
    Patch s g (d+div A) (b+partialX (div A)) t (s+psi f 0)
      (g+partialX (psi f 0)) (2*σ) (C*(σ+r)+σ) := by
  intro X Y μ F Slab Later Graph CG Evol Span M S Patch div vel psi Pulse Deform rc rv Lifted s d g b K t C δ r σ A f B W ht hk hs hcg hi hv hp hd hσ hR
  obtain ⟨_,_,_,_,_,hf,h₀,h₁,_⟩ := hp
  obtain ⟨z,w,hz,hz',hw,hG,hP,hE⟩ := hR
  obtain ⟨hu,hu',hv'⟩ := corrected_bounds (s := s) (g := g) (σ := σ) (r := r) (C := C)
    ht hk hs hf (fun y hy => (h₀ y hy).2) h₁ hσ.1 (fun a ha hb => hd a σ ha hb hσ.2)
    (hcg.1 t ht) hz hz' hw
  refine rejoin hΩ (U := s+psi f 0) (V := g+partialX (psi f 0))
    (e := d+div A) (c := b+partialX (div A)) (u := rc s f z) (v := rv g f z w)
    ht hcg hi hv ?_ hu hG hP hE hu' hv'
  intro p hpt
  have hout : p ∉ K := fun h => hpt.not_gt (hs h).2.1
  have h := (support_cancellation hk h₀ p hout).2.2.2
  change partialX (psi f 0) p = 0 at h
  change g p + partialX (psi f 0) p = g p
  rw [h,add_zero]

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal ContDiff
noncomputable section

namespace PriceBridge

theorem slice_entropy {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [T2Space X] {μ : Measure X} [IsLocallyFiniteMeasure μ] {Ω K : Set X}
    {u v : X → ℝ} {L ε : ℝ}
    (hm : MeasurableSet Ω) (hk : IsCompact K) (hsub : K ⊆ Ω)
    (hi : IntegrableOn (fun x => u x * Real.log (u x)) Ω μ)
    (hL : (∫ x in Ω, |u x * Real.log (u x)| ∂μ) ≤ L)
    (hc : ContinuousOn v Ω) (hoff : ∀ x ∈ Ω, x ∉ K → v x = u x)
    (he : (∫ x in K, |(|v x * Real.log (v x)| - |u x * Real.log (u x)|)| ∂μ) ≤ ε) :
    IntegrableOn (fun x => v x * Real.log (v x)) Ω μ ∧
      (∫ x in Ω, |v x * Real.log (v x)| ∂μ) ≤ L + ε := by
  have hv : IntegrableOn (fun x => v x * Real.log (v x)) Ω μ := pulse_modify hm hk hi
    (Real.continuous_mul_log.comp_continuousOn (hc.mono hsub))
    (by intro y hy h; simp [hoff y hy h])
  refine ⟨hv,?_⟩
  have h := abs_integral_le_integral_abs (μ := μ.restrict Ω)
    (f := fun x => |v x * Real.log (v x)| - |u x * Real.log (u x)|)
  rw [integral_sub hv.abs hi.abs,
    pulse_restrict hm hk.measurableSet hsub
      (f := fun x => |(|v x*Real.log (v x)| - |u x*Real.log (u x)|)|)
      (by intro x hx h; simp [hoff x hx h])] at h
  linarith only [hL,(abs_le.mp (h.trans he)).2]

end PriceBridge
open PriceBridge

lemma frozen_pay {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let V := X → E (N+1)
    let ct := fun (s d : X → ℝ) (i : Bool) (p : X) =>
      if i then (s p-d p)/2 else (s p+d p)/2
    let R := fun (s d g b : ℝ) => ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
    let Cost := fun (s d : X → ℝ) (g b : F) (k : Fin (N+1)) (p : X) =>
      R (s p) (d p) (g p k) (b p k)
    let J := fun (s l : ℝ) => (1+1/s)*l
    let En := fun z : ℝ => |z*Real.log z|
    let Ent := fun (u : X → ℝ) (L : ℝ) => ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      IntegrableOn (fun x => u (x,t) * Real.log (u (x,t))) Ω ∧ (∫ x in Ω, En (u (x,t))) ≤ L
    let Pay := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      (∀ k, Integrable (Cost s d g b k) μ) ∧ Integrable q μ ∧
      Integrable (fun p => J (s p) ‖q p‖) μ ∧ (∀ i, Ent (ct s d i) L)

    ∀ (s d : X → ℝ) (g b : F) (q : V) (L ε : ℝ) (K : Set X),
    Pay s d g b q L → 0 < ε → IsCompact K → K ⊆ Y →
    ∀ (a e : X → ℝ) (v c : F) (p : V),
    ContinuousOn a Y → ContinuousOn e Y → ContinuousOn v Y → ContinuousOn c Y →
    ContinuousOn p Y → (∀ y ∈ K, 0 < a y) →
    (∀ y ∈ Y, y ∉ K → a y=s y ∧ e y=d y ∧ v y=g y ∧ c y=b y ∧ p y=q y) →
    (∀ t, ∀ j : ℝ, |j|=1 →
      (∫ x in {x | (x,t) ∈ K},
        |En ((a (x,t)+j*e (x,t))/2) - En ((s (x,t)+j*d (x,t))/2)|) ≤ ε) →
    Pay a e v c p (L+ε) ∧
    ∀ k, (∫ y in Y, ‖Cost a e v c k y - Cost s d g b k y‖) =
      (∫ y in K, ‖Cost a e v c k y - Cost s d g b k y‖) := by
  intro X Y μ F V ct R Cost J En Ent Pay s d g b q L ε K h _ hK hKY a e v c p ha he hv hc hp hpos hout hdiff
  obtain ⟨hcost,hq,hJ,hent⟩ := h
  have hm : MeasurableSet Y := hΩ.1.measurableSet.prod measurableSet_Ioo
  have hRC (k : Fin (N+1)) : ContinuousOn (Cost a e v c k) Y := by
    have hw := continuousOn_pi.mp hv k
    have hb := continuousOn_pi.mp hc k
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact ha
    · exact he
    · exact hw
    · exact hb
    · exact (ha.add he).mul (hw.sub hb)
    · exact (ha.sub he).mul (hw.add hb)
  have hoff (k : Fin (N+1)) (y : X) (hy : y ∈ Y) (h : y ∉ K) :
      Cost a e v c k y = Cost s d g b k y := by
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hout y hy h
    simp only [Cost,h₁,h₂,h₃,h₄]
  refine ⟨⟨fun k => pulse_modify hm hK (hcost k) ((hRC k).mono hKY) (hoff k),
    pulse_modify hm hK hq (hp.mono hKY) (fun y hy h => (hout y hy h).2.2.2.2),
    pulse_weighted_modify hm hK hJ (ha.mono hKY) (hp.mono hKY) hpos
      (fun y hy h => ⟨(hout y hy h).1,(hout y hy h).2.2.2.2⟩),?_⟩,?_⟩
  · intro i
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo
      (a := (0:ℝ)) (b := 1)),hent i] with t ht hti
    let Z := {x | (x,t) ∈ K}
    have hs : Z ⊆ Ω := fun _ hx => (hKY hx).1
    have hz : IsClosed Z := hK.isClosed.preimage (continuous_id.prodMk continuous_const)
    have hk : IsCompact Z := (hK.image continuous_fst).of_isClosed_subset hz
      (fun x hx => ⟨(x,t),hx,rfl⟩)
    have hct : ContinuousOn (ct a e i) Y := by
      cases i
      · exact (ha.add he).div_const _
      · exact (ha.sub he).div_const _
    have hct' : ContinuousOn (fun x => ct a e i (x,t)) Ω := hct.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,ht⟩)
    refine slice_entropy hΩ.1.measurableSet hk hs hti.1 hti.2 hct' ?_ ?_
    · intro x hx hn
      obtain ⟨h₁,h₂,_⟩ := hout (x,t) ⟨hx,ht⟩ hn
      simp only [ct,h₁,h₂]
    · cases i
      · simpa [ct,En] using hdiff t 1 (by norm_num)
      · simpa [ct,En,sub_eq_add_neg] using hdiff t (-1) (by norm_num)
  · intro k
    exact pulse_restrict hm hK.measurableSet hKY
      (by intro y hy h; rw [hoff k y hy h,sub_self,norm_zero])

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal ContDiff
noncomputable section

namespace PriceBridge

lemma price_band {u d e : ℝ} (hu : 0 < u) (hd : u ≤ d) :
    0 ≤ 1+1/d ∧ 1+1/d ≤ 1+1/u ∧
    0 ≤ min 1 (max 0 (20*|e/d-1/2|-1))*(1+1/d) ∧
    min 1 (max 0 (20*|e/d-1/2|-1))*(1+1/d) ≤ 1+1/u := by
  have h := hu.trans_le hd
  have h₁ : 0 ≤ 1 + 1/d := by positivity
  have h₂ : 1 + 1/d ≤ 1+1/u := add_le_add le_rfl (one_div_le_one_div_of_le hu hd)
  exact ⟨h₁,h₂,mul_nonneg (le_min zero_le_one (le_max_left _ _)) h₁,
    (mul_le_of_le_one_left h₁ (min_le_left _ _)).trans h₂⟩

lemma small_band {C δ ν : ℝ} (hd : 0 < δ) (hn : 0 < ν) :
    ∃ η : ℝ, 0 < η ∧ ∀ a u e : ℝ, |e|+δ ≤ a → a ≤ C → |u-a| ≤ η →
      δ/2 ≤ u ∧ |(1+1/u)-(1+1/a)| ≤ ν ∧
      |min 1 (max 0 (20*|e/u-1/2|-1))*(1+1/u) -
       min 1 (max 0 (20*|e/a-1/2|-1))*(1+1/a)| ≤ ν ∧
      |(|(u+e)/2*Real.log ((u+e)/2)| - |(a+e)/2*Real.log ((a+e)/2)|)| ≤ ν ∧
      |(|(u-e)/2*Real.log ((u-e)/2)| - |(a-e)/2*Real.log ((a-e)/2)|)| ≤ ν := by
  let Q := Icc (δ/2) (C+1) ×ˢ Icc (-C) C
  let far (x : ℝ × ℝ) := min 1 (max 0 (20*|x.2/x.1-1/2|-1))
  let ent (a : ℝ) := |a*Real.log a|
  let f (x : ℝ × ℝ) :=
    ((1+1/x.1,far x*(1+1/x.1)),ent ((x.1+x.2)/2),ent ((x.1-x.2)/2))
  have hK : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hpos (x : ℝ × ℝ) (hx : x ∈ Q) : x.1 ≠ 0 :=
    ((half_pos hd).trans_le hx.1.1).ne'
  have h₁ : ContinuousOn (fun x : ℝ × ℝ => 1+1/x.1) Q :=
    continuousOn_const.add (continuousOn_const.div continuous_fst.continuousOn hpos)
  have h₂ : ContinuousOn far Q := by
    have hx : ContinuousOn (fun x : ℝ × ℝ => x.2/x.1) Q :=
      continuous_snd.continuousOn.div continuous_fst.continuousOn hpos
    unfold far
    fun_prop
  have he : Continuous ent := Real.continuous_mul_log.abs
  have hf : ContinuousOn f Q := (h₁.prodMk (h₂.mul h₁)).prodMk
    ((he.comp (by fun_prop : Continuous (fun x : ℝ × ℝ => (x.1+x.2)/2))).continuousOn.prodMk
      (he.comp (by fun_prop : Continuous (fun x : ℝ × ℝ => (x.1-x.2)/2))).continuousOn)
  obtain ⟨r,hr,hr'⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf) ν hn
  refine ⟨min (r/2) (min (δ/2) 1),by positivity,?_⟩
  intro a u e hg ha h
  obtain ⟨h₃,hh⟩ := le_min_iff.mp h
  obtain ⟨h₄,h₅⟩ := le_min_iff.mp hh
  have h₆ : δ/2 ≤ u := by linarith [(abs_le.mp h₄).1,abs_nonneg e]
  have h₇ : e ∈ Icc (-C) C := abs_le.mp (by linarith)
  have h₈ : (u,e) ∈ Q := ⟨⟨h₆,by linarith [(abs_le.mp h₅).2]⟩,h₇⟩
  have h₉ : (a,e) ∈ Q := ⟨⟨by linarith [abs_nonneg e],by linarith⟩,h₇⟩
  have hl := (hr' (u,e) h₈ (a,e) h₉ (by
    simp only [Prod.dist_eq,Real.dist_eq,sub_self,abs_zero,max_lt_iff]
    exact ⟨h₃.trans_lt (half_lt_self hr),hr⟩)).le
  simp only [Prod.dist_eq,Real.dist_eq,max_le_iff,f,far,ent] at hl
  exact ⟨h₆,hl.1.1,hl.1.2,hl.2⟩

lemma weight_est {A B M x y r ν : ℝ} (hA : 0 ≤ A) (hB : A ≤ M)
    (he : |A-B| ≤ ν) (hy : 0 ≤ y) (hr : |x-y| ≤ r) :
    |A*x-B*y| ≤ M*r+ν*y := by
  rw [show A*x-B*y = A*(x-y)+(A-B)*y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hA,abs_of_nonneg hy]
  exact add_le_add (mul_le_mul hB hr (abs_nonneg _) (hA.trans hB))
    (mul_le_mul_of_nonneg_right he hy)


end PriceBridge
end
end OMA.R_arxiv_2304_04329_R1_H2_R1

namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal ContDiff
noncomputable section

namespace PriceBridge

lemma product_slot {C M η a b x y : ℝ} (he : |a| ≤ η) (hx : |x| ≤ 2*M)
    (hb : |b| ≤ 1+2*C) :
    |a*x+b*y| ≤ η*(1+2*M)+(1+2*C)*|y| := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hn := (abs_nonneg _).trans he
  exact add_le_add (mul_le_mul he (hx.trans (le_add_of_nonneg_left zero_le_one))
    (abs_nonneg _) hn) (mul_le_mul_of_nonneg_right hb (abs_nonneg _))

lemma coordinate_cost {C η a e v c u w : ℝ} (hC : 1 ≤ C) (he : η ≤ 1)
    (h : (u = a ∧ w = v) ∨ (|e| ≤ C ∧ 0 ≤ a ∧ a ≤ C ∧ |u-a| ≤ η))
    (hn : 0 ≤ η) :
    let R := fun (s d g b : ℝ) => ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
    let m := ‖R a e v c‖
    let z := η*(1+2*m)+(1+2*C)*|w-v|
    ‖R u e w c-R a e v c‖ ≤ z ∧
      |(1+ -a/2)*c- -e*v/2-((1+ -u/2)*c- -e*w/2)| ≤ z := by
  intro R m z
  have hc := zero_le_one.trans hC
  have hm : 0 ≤ m := norm_nonneg _
  have hz : 0 ≤ z := by unfold z; positivity
  rcases h with ⟨rfl,rfl⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · simpa only [sub_self,norm_zero,abs_zero,and_self] using hz
  have hv : |v| ≤ m := norm_le_pi_norm (R a e v c) (2:Fin 6)
  have hb : |c| ≤ m := norm_le_pi_norm (R a e v c) (3:Fin 6)
  have hu : |u| ≤ 1+C := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h₄).1,(abs_le.mp h₄).2]
  have h₅ : |(u+e)*(w-c)-(a+e)*(v-c)| ≤ z := by
    rw [show (u+e)*(w-c)-(a+e)*(v-c)=(u-a)*(v-c)+(u+e)*(w-v) by ring]
    exact product_slot h₄ ((abs_sub _ _).trans (by linarith))
      ((abs_add_le _ _).trans (by linarith))
  have h₆ : |(u-e)*(w+c)-(a-e)*(v+c)| ≤ z := by
    rw [show (u-e)*(w+c)-(a-e)*(v+c)=(u-a)*(v+c)+(u-e)*(w-v) by ring]
    exact product_slot h₄ ((abs_add_le _ _).trans (by linarith))
      ((abs_sub _ _).trans (by linarith))
  constructor
  · have hs : |u-a| ≤ z := h₄.trans ((le_mul_of_one_le_right hn
        (show 1 ≤ 1+2*m by linarith)).trans (le_add_of_nonneg_right (by positivity)))
    have hg : |w-v| ≤ z := (le_mul_of_one_le_left (abs_nonneg _)
        (show 1 ≤ 1+2*C by linarith)).trans (le_add_of_nonneg_left (by positivity))
    refine (pi_norm_le_iff_of_nonneg hz).mpr fun i => ?_
    fin_cases i <;> simp [R,hs,hg,hz,h₅,h₆]
  · rw [show (1+ -a/2)*c- -e*v/2-((1+ -u/2)*c- -e*w/2) =
        (u-a)*(c/2)+(-e/2)*(w-v) by ring]
    refine product_slot h₄ ?_ ?_
    · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith
    · rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith

lemma residual_sum {N : ℕ} (v : E (N+1)) : ‖v‖ ≤ ∑ i, |v i| := by
  have h := (EuclideanSpace.basisFun (Fin (N+1)) ℝ).sum_repr v
  calc
    _ = ‖∑ i, v i • EuclideanSpace.single i (1:ℝ)‖ := by
      simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
        congrArg norm h.symm
    _ ≤ ∑ i, ‖v i • EuclideanSpace.single i (1:ℝ)‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_smul,EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one,
      Real.norm_eq_abs]


end PriceBridge
end
end OMA.R_arxiv_2304_04329_R1_H2_R1

namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal ContDiff
noncomputable section

namespace PriceBridge

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

lemma domination {F : Type*} [NormedAddCommGroup F]
    {f g : X → F} {b : X → ℝ} (hf : Integrable f μ)
    (hg : AEStronglyMeasurable g μ) (hb : Integrable b μ)
    (h : ∀ᵐ y ∂μ, ‖g y-f y‖ ≤ b y) :
    Integrable g μ ∧ (∫ y, ‖g y-f y‖ ∂μ) ≤ ∫ y, b y ∂μ := by
  refine ⟨(hf.norm.add hb).mono' hg ?_,
    integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hb h⟩
  filter_upwards [h] with y hy
  change ‖g y‖ ≤ ‖f y‖+b y
  linarith only [hy,(abs_le.mp (abs_norm_sub_norm_le (g y) (f y))).2]

lemma scalar_shift {f g b : X → ℝ} (hf : Integrable f μ)
    (hg : AEMeasurable g μ) (hb : Integrable b μ)
    (h : ∀ᵐ y ∂μ, |g y-f y| ≤ b y) :
    Integrable g μ ∧ |(∫ y, g y ∂μ) - ∫ y, f y ∂μ| ≤ ∫ y, b y ∂μ := by
  obtain ⟨hgi,hb'⟩ := domination hf hg.aestronglyMeasurable hb h
  refine ⟨hgi,?_⟩
  rw [← integral_sub hgi hf]
  exact abs_integral_le_integral_abs.trans hb'

lemma triangle_cost {F : Type*} [NormedAddCommGroup F]
    {f g u : X → F} (hf : Integrable f μ) (hg : Integrable g μ) (hu : Integrable u μ) :
    (∫ y, ‖g y-u y‖ ∂μ) ≤ (∫ y, ‖g y-f y‖ ∂μ) + (∫ y, ‖f y-u y‖ ∂μ) := by
  have h₁ : Integrable (fun y => ‖g y-f y‖) μ := (hg.sub hf).norm
  have h₂ : Integrable (fun y => ‖f y-u y‖) μ := (hf.sub hu).norm
  rw [← integral_add h₁ h₂]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (h₁.add h₂) (Eventually.of_forall fun y => ?_)
  simpa only [sub_add_sub_cancel] using norm_add_le (g y-f y) (f y-u y)

lemma coordinate_int {I : Type} [Fintype I] {f : X → I → ℝ} (h : Integrable f μ)
    (i : I) : Integrable (fun y => f y i) μ :=
  h.norm.mono' ((continuous_apply i).comp_aestronglyMeasurable h.1)
    (Eventually.of_forall fun y => norm_le_pi_norm (f y) i)

lemma prefactor {e a p : X → ℝ} (ha : AEMeasurable a μ) (he : AEMeasurable e μ)
    (hp : Integrable p μ) :
    Integrable (fun y => min 1 (max 0 (20*|e y/a y-1/2|-1))*p y) μ := by
  have h : Continuous (fun x : ℝ => min 1 (max 0 (20*|x-1/2|-1))) := by fun_prop
  refine hp.bdd_mul (c := 1)
    (h.measurable.comp_aemeasurable (he.div ha)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun y => (Real.norm_of_nonneg
    (le_min zero_le_one (le_max_left (0:ℝ) _))).le.trans (min_le_left _ _)

lemma entropy_step {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω)
    {u v : E (N+1) → ℝ} {L ν ε : ℝ}
    (h₁ : IntegrableOn (fun x => u x * Real.log (u x)) Ω)
    (h₂ : (∫ x in Ω, |u x * Real.log (u x)|) ≤ L+ε/2)
    (hc : ContinuousOn v Ω)
    (h : ∀ x ∈ Ω, |(|v x * Real.log (v x)| - |u x * Real.log (u x)|)| ≤ ν)
    (he : volume.real Ω*ν ≤ ε/2) :
    IntegrableOn (fun x => v x * Real.log (v x)) Ω ∧
    (∫ x in Ω, |v x * Real.log (v x)|) ≤ L+ε := by
  have hi : IntegrableOn (fun _ => ν) Ω := integrableOn_const hΩ.2.2.1.measure_lt_top.ne
  have hm := (Real.continuous_mul_log.comp_continuousOn hc).aestronglyMeasurable (μ := volume) hΩ.1.measurableSet
  have hh : ∀ᵐ x ∂volume.restrict Ω, |v x * Real.log (v x)| ≤ |u x * Real.log (u x)|+ν :=
    (ae_restrict_mem hΩ.1.measurableSet).mono fun x hx => by linarith [(abs_le.mp (h x hx)).2]
  refine ⟨(h₁.abs.add hi).mono' hm hh,?_⟩
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (h₁.abs.add hi) hh).trans ?_
  change (∫ x in Ω, |u x*Real.log (u x)|+ν) ≤ _
  rw [integral_add h₁.abs hi,setIntegral_const,smul_eq_mul]
  linarith


end PriceBridge
end
end OMA.R_arxiv_2304_04329_R1_H2_R1

namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal ContDiff
noncomputable section

namespace PriceBridge

lemma pay_shift {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] {a e u T : X → ℝ} {p r : X → F} {δ ν : ℝ}
    (hd : 0 < δ) (hn : 0 < ν)
    (ha : AEMeasurable a μ) (he : AEMeasurable e μ) (hu : AEMeasurable u μ)
    (hp : Integrable p μ) (hr : Integrable r μ) (ht : Integrable T μ)
    (hj : Integrable (fun y => (1+1/a y)*‖p y‖) μ)
    (hdiff : ∀ᵐ y ∂μ, ‖r y-p y‖ ≤ T y)
    (h : ∀ᵐ y ∂μ, (u y = a y ∧ r y = p y) ∨
      (δ/2 ≤ u y ∧ |(1+1/u y)-(1+1/a y)| ≤ ν ∧
        |min 1 (max 0 (20*|e y/u y-1/2|-1))*(1+1/u y) -
         min 1 (max 0 (20*|e y/a y-1/2|-1))*(1+1/a y)| ≤ ν)) :
    let J := fun (s : X → ℝ) (q : X → F) (y : X) => (1+1/s y)*‖q y‖
    let B := fun (s : X → ℝ) (q : X → F) (y : X) =>
      min 1 (max 0 (20*|e y/s y-1/2|-1))*J s q y
    let D := (1+1/(δ/2))*(∫ y, T y ∂μ)+ν*(∫ y, ‖p y‖ ∂μ)
    Integrable (J u r) μ ∧
      |(∫ y, J u r y ∂μ)-(∫ y, J a p y ∂μ)| ≤ D ∧
      |(∫ y, B u r y ∂μ)-(∫ y, B a p y ∂μ)| ≤ D := by
  intro J B D
  let W := 1+1/(δ/2)
  let U := fun y => W*T y + ν*‖p y‖
  have hW : 0 ≤ W := by unfold W; positivity
  have hU : Integrable U μ := (ht.const_mul W).add (hp.norm.const_mul _)
  have hUb : (∫ y,U y ∂μ) = D := by
    unfold U D
    rw [integral_add (ht.const_mul W) (hp.norm.const_mul ν),integral_const_mul,integral_const_mul]
  have hcost : ∀ᵐ y ∂μ, |J u r y - J a p y| ≤ U y ∧ |B u r y - B a p y| ≤ U y := by
    filter_upwards [hdiff,h] with y hy hq
    rcases hq with ⟨h₁,h₂⟩ | ⟨h₁,h₂,h₃⟩
    · have ht' := (norm_nonneg _).trans hy
      have hz : 0 ≤ U y := by unfold U; positivity
      simp only [B,J,h₁,h₂,sub_self,abs_zero,and_self,hz]
    have h₀ := (abs_norm_sub_norm_le _ _).trans hy
    obtain ⟨ha,hb,hc,hd⟩ := price_band (e := e y) (half_pos hd) h₁
    refine ⟨weight_est ha hb h₂ (norm_nonneg _) h₀,?_⟩
    unfold B J
    rw [← mul_assoc,← mul_assoc]
    exact weight_est hc hd h₃ (norm_nonneg _) h₀
  have hm : AEMeasurable (J u r) μ :=
    (aemeasurable_const.add (aemeasurable_const.div hu)).mul hr.norm.aemeasurable
  obtain ⟨hnew,h₁⟩ := scalar_shift hj hm hU (hcost.mono (fun _ h => h.1))
  have h₂ := (scalar_shift (prefactor ha he hj) (prefactor hu he hnew).aemeasurable
    hU (hcost.mono fun _ h => h.2)).2
  exact ⟨hnew,h₁.trans hUb.le,h₂.trans hUb.le⟩

end PriceBridge
end
end OMA.R_arxiv_2304_04329_R1_H2_R1

namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal ContDiff
noncomputable section

namespace PriceBridge

lemma small_pair (E a b : ℝ) (he : 0 < E) :
    ∃ t : ℝ, 0 < t ∧ a*t ≤ E ∧ b*t ≤ E := by
  refine ⟨E/(1+|a|+|b|),by positivity,?_,?_⟩ <;>
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] <;>
    nlinarith [le_abs_self a,le_abs_self b,abs_nonneg a,abs_nonneg b]

lemma envelope {N : ℕ} {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup F]
    {a : Fin (N+1) → X → F} {v w : X → Fin (N+1) → ℝ} {C M η : ℝ}
    (ha : ∀ i, Integrable (a i) μ) (hv : ∀ i, Integrable (fun y => v y i) μ)
    (hw : ∀ i, Integrable (fun y => w y i) μ)
    (hc : 1 ≤ C) (hh : 0 ≤ η)
    (hm : ∀ i, (∫ y, ‖a i y‖ ∂μ) ≤ M)
    (h : ∀ i, (∫ y, |w y i-v y i| ∂μ) ≤ η) :
    let T := fun y => ∑ i, (η*(1+2*‖a i y‖)+(1+2*C)*|w y i-v y i|)
    Integrable T μ ∧ (∫ y, T y ∂μ) ≤
      ((N+1:ℝ)*(μ.real univ+2*M+(1+2*C)))*η ∧
    ∀ i y, η*(1+2*‖a i y‖)+(1+2*C)*|w y i-v y i| ≤ T y := by
  intro T
  have hc₀ := zero_le_one.trans hc
  have ht (i : Fin (N+1)) :
      Integrable (fun y => η*(1+2*‖a i y‖)+(1+2*C)*|w y i-v y i|) μ :=
    (((integrable_const _).add ((ha i).norm.const_mul 2)).const_mul η).add
      (((hw i).sub (hv i)).abs.const_mul _)
  refine ⟨integrable_finsetSum _ (fun i _ => ht i),?_,?_⟩
  · unfold T
    rw [integral_finsetSum _ (fun i _ => ht i)]
    have hi (i : Fin (N+1)) :
        (∫ y, η*(1+2*‖a i y‖)+(1+2*C)*|w y i-v y i| ∂μ) ≤
          (μ.real univ+2*M+(1+2*C))*η := by
      have hA : Integrable (fun y => 1+2*‖a i y‖) μ :=
        (integrable_const _).add ((ha i).norm.const_mul 2)
      have hV : Integrable (fun y => |w y i-v y i|) μ := ((hw i).sub (hv i)).abs
      rw [integral_add (hA.const_mul η) (hV.const_mul (1+2*C)),
        integral_const_mul,integral_const_mul,
        integral_add (integrable_const _) ((ha i).norm.const_mul 2),integral_const_mul,
        integral_const,smul_eq_mul,mul_one]
      linarith only [mul_le_mul_of_nonneg_left (hm i) hh,
        mul_le_mul_of_nonneg_left (h i) (by positivity : 0 ≤ 1+2*C)]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one,mul_assoc] using hs
  · intro i y
    exact Finset.single_le_sum
      (f := fun j => η*(1+2*‖a j y‖)+(1+2*C)*|w y j-v y j|)
      (fun j _ => by positivity) (Finset.mem_univ i)

end PriceBridge
end
end OMA.R_arxiv_2304_04329_R1_H2_R1

namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal ContDiff
noncomputable section

namespace PriceBridge

lemma field_shift {N : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (a e u : X → ℝ) (v c w : X → Fin (N+1) → ℝ)
    (p : X → E (N+1)) {C L η : ℝ}
    (ha : AEMeasurable a μ) (he : AEMeasurable e μ) (hu : AEMeasurable u μ)
    (hp : Integrable p μ) (hw : ∀ i, Integrable (fun y => w y i) μ)
    (hc : 1 ≤ C) (hn : 0 ≤ η) (hη : η ≤ 1)
    (h : ∀ i, (∫ y, |w y i-v y i| ∂μ) ≤ η)
    (hs : ∀ᵐ y ∂μ, (u y = a y ∧ w y = v y) ∨
      (|e y| ≤ C ∧ 0 ≤ a y ∧ a y ≤ C ∧ |u y-a y| ≤ η)) :
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let D := fun (s d : X → ℝ) (g b : X → Fin (N+1) → ℝ) (p : X) (k : Fin (N+1)) =>
      M (-s p) (-d p) (b p k) (g p k)
    let R := fun (s d g b : ℝ) => ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
    let A := fun (i : Fin (N+1)) (y : X) => R (a y) (e y) (v y i) (c y i)
    let B := fun (i : Fin (N+1)) (y : X) => R (u y) (e y) (w y i) (c y i)
    let r := fun y => WithLp.toLp 2 (fun k => p y k+D a e v c y k-D u e w c y k)
    (∀ i, Integrable (A i) μ) → (∀ i, (∫ y, ‖A i y‖ ∂μ) ≤ L) →
    ∃ T : X → ℝ, Integrable T μ ∧ (∫ y,T y ∂μ) ≤
      ((N+1:ℝ)*(μ.real univ+2*L+(1+2*C)))*η ∧
      Integrable r μ ∧ (∀ᵐ y ∂μ, ‖r y-p y‖ ≤ T y) ∧
      ∀ i, Integrable (B i) μ ∧ (∫ y, ‖B i y-A i y‖ ∂μ) ≤ ∫ y,T y ∂μ := by
  intro M D R A B r hi hL
  have hv (i) : Integrable (fun y => v y i) μ := coordinate_int (hi i) (2:Fin 6)
  have hb (i) : Integrable (fun y => c y i) μ := coordinate_int (hi i) (3:Fin 6)
  let W := fun i y => η*(1+2*‖A i y‖)+(1+2*C)*|w y i-v y i|
  let T := fun y => ∑ i, W i y
  obtain ⟨ht,hT,hh⟩ := envelope (v := v) (w := w) hi hv hw hc hn hL h
  have hB (i) : AEMeasurable (B i) μ := by
    apply aemeasurable_pi_lambda
    intro j
    have hc' := (hw i).aemeasurable
    have hb' := (hb i).aemeasurable
    fin_cases j
    · exact hu
    · exact he
    · exact hc'
    · exact hb'
    · exact (hu.add he).mul (hc'.sub hb')
    · exact (hu.sub he).mul (hc'.add hb')
  have hD (s : X → ℝ) (g : X → Fin (N+1) → ℝ) (h₁ : AEMeasurable s μ)
      (h₂ : ∀ i, Integrable (fun y => g y i) μ) (i) :
      AEMeasurable (fun y => D s e g c y i) μ :=
    ((aemeasurable_const.add (h₁.neg.div_const 2)).mul (hb i).aemeasurable).sub
      ((he.neg.mul (h₂ i).aemeasurable).div_const _)
  have hr : AEStronglyMeasurable r μ := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (N+1) => ℝ)).comp_aestronglyMeasurable
    apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_pi_lambda
    intro i
    have hj := ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hp.1).aemeasurable
    exact (hj.add (hD a v ha hv i)).sub (hD u w hu hw i)
  have hpt : ∀ᵐ y ∂μ, ∀ i, ‖B i y - A i y‖ ≤ W i y ∧
      |(r y-p y) i| ≤ W i y := by
    filter_upwards [hs] with y hy
    intro i
    obtain ⟨h₁,h₂⟩ := coordinate_cost (a := a y) (e := e y) (v := v y i)
      (u := u y) (c := c y i) (w := w y i) hc hη
      (hy.imp_left fun h => ⟨h.1,congrFun h.2 i⟩) hn
    refine ⟨h₁,?_⟩
    change |p y i+D a e v c y i-D u e w c y i-p y i| ≤ _
    rw [show p y i+D a e v c y i-D u e w c y i-p y i =
      D a e v c y i-D u e w c y i by ring]
    exact h₂
  have hresp : ∀ᵐ y ∂μ, ‖r y-p y‖ ≤ T y := hpt.mono fun y hy =>
    (residual_sum _).trans (Finset.sum_le_sum fun i _ => (hy i).2)
  exact ⟨T,ht,hT,(domination hp hr ht hresp).1,hresp,
    fun i => domination (hi i) (hB i).aestronglyMeasurable ht
      (hpt.mono fun y hy => (hy i).1.trans (hh i y))⟩

end PriceBridge
end
end OMA.R_arxiv_2304_04329_R1_H2_R1

namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal ContDiff
noncomputable section

open PriceBridge

lemma price_continuity {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let V := X → E (N+1)
    let ct := fun (s d : X → ℝ) (i : Bool) (p : X) =>
      if i then (s p-d p)/2 else (s p+d p)/2
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let D := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (-s p) (-d p) (b p k) (g p k)
    let R := fun (s d g b : ℝ) => ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
    let Cost := fun (s d : X → ℝ) (g b : F) (k : Fin (N+1)) (p : X) =>
      R (s p) (d p) (g p k) (b p k)
    let J := fun (s l : ℝ) => (1+1/s)*l
    let En := fun z : ℝ => |z*Real.log z|
    let Ent := fun (u : X → ℝ) (L : ℝ) => ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      IntegrableOn (fun x => u (x,t) * Real.log (u (x,t))) Ω ∧ (∫ x in Ω, En (u (x,t))) ≤ L
    let B := fun (s d l : ℝ) => min 1 (max 0 (20*|d/s-1/2|-1))*J s l
    let Pot := fun (s : X → ℝ) (q : V) => ∫ p in Y, J (s p) ‖q p‖
    let Raw := fun q : V => ∫ p in Y, ‖q p‖
    let Far := fun (s d : X → ℝ) (q : V) => ∫ p in Y, B (s p) (d p) ‖q p‖
    let Price := fun (s d : X → ℝ) (g b : F) (q : V) (u e : X → ℝ) (v c : F) (p : V)
      (l : Bool) (ε : ℝ) =>
      Pot u p ≤ Pot s q + ε - (if l then 0 else 10^(-16:ℤ)*(Raw q-Far s d q)) ∧
      (l = true → |Raw p - Raw q| + Far u e p ≤ ε) ∧
      ∀ k, (∫ y in Y, ‖Cost u e v c k y - Cost s d g b k y‖) ≤ ε + if l then 0 else 64*Raw q
    let Pay := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      (∀ k, Integrable (Cost s d g b k) μ) ∧ Integrable q μ ∧
      Integrable (fun p => J (s p) ‖q p‖) μ ∧ (∀ i, Ent (ct s d i) L)
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    ∀ (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) (ε : ℝ) (l : Bool),
    Pay s d g b q L → 0 < ε →
    ∀ t ∈ Ioo (0:ℝ) 1, ∀ C δ : ℝ, 1 ≤ C → 0 < δ → 
    ∃ η : ℝ, 0 < η ∧
    ∀ (a e : X → ℝ) (v c : F) (p : V) (u : X → ℝ) (w : F),
    Pay a e v c p (L+ε/2) → Price s d g b q a e v c p l (ε/2) →
    (∀ y ∈ Y, 0 ≤ a y) →
    (∀ y ∈ Later t, |e y|+δ ≤ a y ∧ a y ≤ C) →
    (∀ y ∈ Later t, |u y-a y| ≤ η) →
    (∀ y ∈ Y, y.2 ≤ t → u y = a y) →
    (∀ᵐ y ∂μ, y.2 ≤ t → w y = v y) →
    (∀ k, (∫ y in Y, |w y k-v y k|) ≤ η) →
    ContinuousOn u Y → ContinuousOn a Y → ContinuousOn e Y →
    (∀ k, Integrable (fun y => w y k) μ) →
    let r := fun y => WithLp.toLp 2 (fun k =>
      p y k + D a e v c y k - D u e w c y k)
    Pay u e w c r (L+ε) ∧ Price s d g b q u e w c r l ε := by
  intro X Y μ F V ct M D R Cost J En Ent B Pot Raw Far Price Pay Later s d g b q L ε l hold he t _ C δ hC hδ
  have hm : MeasurableSet Y := hΩ.1.measurableSet.prod measurableSet_Ioo
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (hΩ.2.2.1.prod (isBounded_Ioo (a := (0:ℝ)) (b := 1))).measure_lt_top.ne
  have hmem : ∀ᵐ y ∂μ, y ∈ Y := ae_restrict_mem hm
  obtain ⟨D₀,hD₀⟩ := (finite_range (fun k => ∫ y, ‖Cost s d g b k y‖ ∂μ)).bddAbove
  have hrq : 0 ≤ Raw q := integral_nonneg fun _ => norm_nonneg _
  let M₀ := |D₀| + ε/2 + 64 * Raw q
  let Q := (N+1:ℝ)*(μ.real univ+2*M₀+(1+2*C))
  let W := 1+1/(δ/2)
  let P₀ := Pot s q + ε/2 - (if l then 0 else 10^(-16:ℤ)*(Raw q-Far s d q))
  have hQ : 0 ≤ Q := by
    have hc : 0 ≤ C := zero_le_one.trans hC
    unfold Q M₀
    positivity
  have hW : 0 ≤ W := by unfold W; positivity
  obtain ⟨ν,hν,hvol,hP⟩ := small_pair (ε/8) (volume.real Ω) P₀ (by positivity)
  obtain ⟨ξ,hξ,hband⟩ := small_band (C := C) hδ hν
  obtain ⟨τ,hτ,htQ,htW⟩ := small_pair (ε/8) Q (W*Q) (by positivity)
  let η := min τ (min ξ 1)
  have hη : 0 < η := lt_min hτ (lt_min hξ zero_lt_one)
  have hητ : η ≤ τ := min_le_left _ _
  have hηξ : η ≤ ξ := (min_le_right _ _).trans (min_le_left _ _)
  have hη₁ : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η,hη,?_⟩
  intro a e v c p u w hp hprice hpos hlate hsmall hearly hweak hdw hu ha hec hw r
  have hbound (k : Fin (N+1)) : (∫ y, ‖Cost a e v c k y‖ ∂μ) ≤ M₀ := by
    have hz : Integrable (fun _ : X => (0 : Fin 6 → ℝ)) μ := integrable_zero _ _ _
    have hh := triangle_cost (hold.1 k) (hp.1 k) hz
    simp only [sub_zero] at hh
    have h₁ : (∫ y, ‖Cost a e v c k y-Cost s d g b k y‖ ∂μ) ≤ ε/2+64*Raw q :=
      (hprice.2.2 k).trans (add_le_add le_rfl (by split <;> first | exact le_rfl | positivity))
    have h₂ : (∫ y, ‖Cost s d g b k y‖ ∂μ) ≤ D₀ := hD₀ ⟨k,rfl⟩
    unfold M₀
    linarith only [hh,h₁,h₂.trans (le_abs_self _)]
  have hraw : Raw p ≤ Pot a p := by
    refine integral_mono_ae hp.2.1.norm hp.2.2.1 ?_
    filter_upwards [hmem] with y hy
    have := hpos y hy
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (by positivity))
  have hraw' : Raw p ≤ P₀ := hraw.trans hprice.1
  have hma : AEMeasurable a μ := (ha.aestronglyMeasurable hm).aemeasurable
  have hme : AEMeasurable e μ := (hec.aestronglyMeasurable hm).aemeasurable
  have hmu : AEMeasurable u μ := (hu.aestronglyMeasurable hm).aemeasurable
  have hse : ∀ᵐ y ∂μ, (u y = a y ∧ w y = v y) ∨
      (|e y| ≤ C ∧ 0 ≤ a y ∧ a y ≤ C ∧ |u y-a y| ≤ η) := by
    filter_upwards [hmem,hweak] with y hy hy'
    rcases le_or_gt y.2 t with ht|ht
    · exact Or.inl ⟨hearly y hy ht,hy' ht⟩
    have hyL : y ∈ Later t := ⟨hy.1,ht,hy.2.2⟩
    obtain ⟨h₁,h₂⟩ := hlate y hyL
    exact Or.inr ⟨by linarith only [h₁,h₂,hδ],hpos y hy,h₂,hsmall y hyL⟩
  obtain ⟨T,hT,ht,hr,hresp,hnew⟩ := field_shift (μ := μ) a e u v c w p
    (L := M₀) (C := C) (η := η) hma hme hmu hp.2.1 hw hC hη.le hη₁ hdw hse hp.1 hbound
  change Integrable r μ at hr
  change ∀ᵐ y ∂μ, ‖r y-p y‖ ≤ T y at hresp
  change (∫ y, T y ∂μ) ≤ Q*η at ht
  change ∀ i, Integrable (Cost u e w c i) μ ∧
    (∫ y, ‖Cost u e w c i y-Cost a e v c i y‖ ∂μ) ≤ ∫ y, T y ∂μ at hnew
  obtain ⟨hrj,hj',hf'⟩ := pay_shift hδ hν hma hme hmu hp.2.1 hr hT hp.2.2.1 hresp (by
    filter_upwards [hmem,hweak] with y hy hy'
    rcases le_or_gt y.2 t with h|h
    · refine Or.inl ⟨hearly y hy h,?_⟩
      ext k
      change p y k+D a e v c y k-D u e w c y k = p y k
      simp only [D,hearly y hy h,hy' h,add_sub_cancel_right]
    have hyL : y ∈ Later t := ⟨hy.1,h,hy.2.2⟩
    obtain ⟨h₁,h₂⟩ := hlate y hyL
    obtain ⟨h₃,h₄,h₅,_⟩ := hband (a y) (u y) (e y) h₁ h₂ ((hsmall y hyL).trans hηξ)
    exact Or.inr ⟨h₃,h₄,h₅⟩)
  have ht₁ := ht.trans ((mul_le_mul_of_nonneg_left hητ hQ).trans htQ)
  have ht₂ : W*(∫ y,T y ∂μ) ≤ ε/8 := by
    refine (mul_le_mul_of_nonneg_left ht hW).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hητ (mul_nonneg hW hQ)).trans htW
  have herr : W*(∫ y,T y ∂μ)+ν*Raw p ≤ ε/4 := by
    have hp' := mul_le_mul_of_nonneg_left hraw' hν.le
    rw [mul_comm P₀] at hP
    linarith only [ht₂,hp',hP]
  have hj : |Pot u r-Pot a p| ≤ ε/4 := hj'.trans herr
  have hf : |Far u e r-Far a e p| ≤ ε/4 := hf'.trans herr
  have hrw : |Raw r-Raw p| ≤ ε/8 :=
    (scalar_shift hp.2.1.norm hr.norm.aemeasurable hT (hresp.mono fun y hy =>
      (abs_norm_sub_norm_le _ _).trans hy)).2.trans ht₁
  refine ⟨⟨fun k => (hnew k).1,hr,hrj,?_⟩,?_,?_,?_⟩
  · intro i
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo
      (a := (0:ℝ)) (b := 1)),hp.2.2.2 i] with z hz hzi
    have hct : ContinuousOn (ct u e i) Y := by
      cases i
      · exact (hu.add hec).div_const _
      · exact (hu.sub hec).div_const _
    have hct' : ContinuousOn (fun x => ct u e i (x,z)) Ω := hct.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,hz⟩)
    refine entropy_step hΩ hzi.1 hzi.2 hct' ?_ (show volume.real Ω * ν ≤ ε/2 by
      linarith only [he,hvol])
    intro x hx
    rcases le_or_gt z t with h|h
    · simp only [ct,hearly (x,z) ⟨hx,hz⟩ h,sub_self,abs_zero]
      exact hν.le
    have hy : (x,z) ∈ Later t := ⟨hx,h,hz.2⟩
    obtain ⟨h₁,h₂⟩ := hlate (x,z) hy
    obtain ⟨_,_,_,h₃,h₄⟩ := hband (a (x,z)) (u (x,z)) (e (x,z)) h₁ h₂
      ((hsmall (x,z) hy).trans hηξ)
    cases i
    · exact h₃
    · exact h₄
  · have h₀ : Pot a p ≤ Pot s q + ε/2 - (if l then 0 else 10^(-16:ℤ)*(Raw q-Far s d q)) :=
      hprice.1
    have hshift := (abs_le.mp hj).2
    exact (sub_le_iff_le_add.mp hshift).trans
      ((add_le_add le_rfl h₀).trans (by linarith only [he]))
  · intro hl
    have htri : |Raw r-Raw q| ≤ |Raw r-Raw p|+|Raw p-Raw q| := abs_sub_le _ _ _
    linarith only [he,htri,hprice.2.1 hl,hrw,(abs_le.mp hf).2]
  · intro k
    have htriangle := triangle_cost (hp.1 k) (hnew k).1 (hold.1 k)
    change (∫ y, ‖Cost u e w c k y-Cost s d g b k y‖ ∂μ) ≤ _
    have hprior := hprice.2.2 k
    change (∫ y, ‖Cost a e v c k y-Cost s d g b k y‖ ∂μ) ≤ _ at hprior
    linarith only [he,(hnew k).2.trans ht₁,hprior,htriangle]

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal ContDiff
noncomputable section

open PriceBridge

lemma select_pulse {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω)
    (h1 : H1) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let V := X → E (N+1)
    let ct := fun (s d : X → ℝ) (i : Bool) (p : X) =>
      if i then (s p-d p)/2 else (s p+d p)/2
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let div := fun (a : F) (p : X) => ∑ i, partialX (fun y => a y i) p i
    let vel := fun (a : F) (p : X) (i : Fin (N+1)) => partialT (fun y => a y i) p
    let psi := fun (f : ℝ → F) (k : ℝ) (y : X) => k + div (f k) y
    let Pulse := fun (s d : X → ℝ) (g b : F) (K : Set X) (C δ r : ℝ)
        (A : F) (f : ℝ → F) (B : ℝ) (W : Set X) =>
      W ⊆ K ∧ MeasurableSet W ∧ 1 ≤ B ∧ B^(2*(N+3))*volume.real W ≤ r ∧
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ (Function.uncurry f) ∧
      (∀ y ∉ K, A y = 0 ∧ ∀ k, f k y = 0) ∧
      (∀ y k, |deriv (psi f · y) k-1| ≤ 1/2) ∧
      (∀ y ∈ K, y ∉ W → |psi f 0 y|+|div A y| ≤ r) ∧
      (∀ y ∈ K, ∀ k, |k| ≤ δ →
        let u := s y + psi f k y
        let e := d y + div A y
        |e|+δ ≤ u ∧ u ≤ C ∧ ∀ i,
        |vel (f k) y i + S s d g b y i -
          M u e (g y i+partialX (psi f k) y i) (b y i+partialX (div A) y i)| ≤
            C*(|k|+r+W.indicator (fun _ => B) y))
    let D := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (-s p) (-d p) (b p k) (g p k)
    let R := fun (s d g b : ℝ) => ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
    let Cost := fun (s d : X → ℝ) (g b : F) (k : Fin (N+1)) (p : X) =>
      R (s p) (d p) (g p k) (b p k)
    let J := fun (s l : ℝ) => (1+1/s)*l
    let En := fun z : ℝ => |z*Real.log z|
    let Ent := fun (u : X → ℝ) (L : ℝ) => ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      IntegrableOn (fun x => u (x,t) * Real.log (u (x,t))) Ω ∧ (∫ x in Ω, En (u (x,t))) ≤ L
    let B := fun (s d l : ℝ) => min 1 (max 0 (20*|d/s-1/2|-1))*J s l
    let Pot := fun (s : X → ℝ) (q : V) => ∫ p in Y, J (s p) ‖q p‖
    let Raw := fun q : V => ∫ p in Y, ‖q p‖
    let Far := fun (s d : X → ℝ) (q : V) => ∫ p in Y, B (s p) (d p) ‖q p‖
    let Price := fun (s d : X → ℝ) (g b : F) (q : V) (u e : X → ℝ) (v c : F) (p : V)
      (l : Bool) (ε : ℝ) =>
      Pot u p ≤ Pot s q + ε - (if l then 0 else 10^(-16:ℤ)*(Raw q-Far s d q)) ∧
      (l = true → |Raw p - Raw q| + Far u e p ≤ ε) ∧
      ∀ k, (∫ y in Y, ‖Cost u e v c k y - Cost s d g b k y‖) ≤ ε + if l then 0 else 64*Raw q
    let Pay := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      (∀ k, Integrable (Cost s d g b k) μ) ∧ Integrable q μ ∧
      Integrable (fun p => J (s p) ‖q p‖) μ ∧ (∀ i, Ent (ct s d i) L)
    let Deform := fun (f : ℝ → F) (K : Set X) (C δ r : ℝ) =>
      ∀ z : X → ℝ, ∀ m, Measurable z → (∀ y, |z y| ≤ m) → m ≤ δ → ∀ i,
        (∫ y in K, |partialX (psi f (z y)) y i-partialX (psi f 0) y i|) ≤ C*(m+r)
    let move := fun (s d : X → ℝ) (g b : F) (q : V) (A : F) (u e : X → ℝ) (v c : F) (y : X) =>
      WithLp.toLp 2 (fun i => q y i + vel A y i + D s d g b y i - D u e v c y i)
    let Select := fun (s d : X → ℝ) (g b : F) (q : V) (L ε : ℝ) (l : Bool) =>
      ∃ (K : Set X) (C δ : ℝ), IsCompact K ∧ K ⊆ Y ∧ 0 < δ ∧
      ∀ r : ℝ, 0 < r → ∃ A f B W,
      Pulse s d g b K C δ r A f B W ∧ Deform f K C δ r ∧
      let u := s+psi f 0
      let v := g+partialX (psi f 0)
      let e := d+div A
      let c := b+partialX (div A)
      let p := move s d g b q A u e v c
      Pay u e v c p (L+ε) ∧ Price s d g b q u e v c p l ε
    ∀ (s d : X → ℝ) (g b : F) (q : V) (L : ℝ),
    (∀ y ∈ Y, |d y| < s y) → ContinuousOn s Y → ContinuousOn d Y →
    ContinuousOn g Y → ContinuousOn b Y → ContinuousOn q Y →
    (∀ K, IsCompact K → K ⊆ Y → ∃ C : ℝ, ∀ y ∈ K, ∀ z ∈ K,
      |s y-s z|+|d y-d z| ≤ C*(dist y.1 z.1+Real.sqrt |y.2-z.2|)) →
    Pay s d g b q L → ∀ ε : ℝ, ∀ l : Bool, 0 < ε → Select s d g b q L ε l := by
  intro X Y μ F V ct M S div vel psi Pulse D R Cost J En Ent B Pot Raw Far Price Pay Deform move Select
    s d g b q L hpos hs hd hg hb hq hlip hpay ε l he
  have hm : MeasurableSet Y := hΩ.1.measurableSet.prod measurableSet_Ioo
  have hgrad (i : Fin (N+1)) : IntegrableOn (fun y => (g y i,b y i)) Y := by
    have hgi : Integrable (fun y => g y i) μ := coordinate_int (hpay.1 i) (2 : Fin 6)
    have hbi : Integrable (fun y => b y i) μ := coordinate_int (hpay.1 i) (3 : Fin 6)
    exact hgi.prodMk hbi
  have hsplit : (∫ y in Y, ‖q y‖-B (s y) (d y) ‖q y‖) = Raw q-Far s d q :=
    integral_sub hpay.2.1.norm (prefactor
      (hs.aestronglyMeasurable hm).aemeasurable (hd.aestronglyMeasurable hm).aemeasurable hpay.2.2.1)
  obtain ⟨K,C,δ,hK,hKY,hδ,hsel⟩ := h1 N Ω hΩ s d g b q hpos (hg.prodMk (hb.prodMk hq))
    hlip hpay.2.2.1 hgrad ε l he
  refine ⟨K,C,δ,hK,hKY,hδ,?_⟩
  intro r hr
  obtain ⟨A,f,H,W,hWK,hW,hH,hsmall,hA,hf,hoff,hder,hout,hflux,hent,hdef,hpot,hfar,hcost⟩ :=
    hsel r hr
  refine ⟨A,f,H,W,⟨hWK,hW,hH,hsmall,hA,hf,hoff,hder,hout,hflux⟩,hdef,?_⟩
  intro u v e c p
  have hf₀ : ContDiff ℝ ∞ (f 0) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have hψ : psi f 0 = div (f 0) := funext fun _ => zero_add _
  have hψs : ContDiff ℝ ∞ (psi f 0) := hψ.symm ▸ pulse_div_smooth hf₀
  have hAs : ContDiff ℝ ∞ (div A) := pulse_div_smooth hA
  have hu : ContinuousOn u Y := hs.add hψs.continuous.continuousOn
  have hv : ContinuousOn v Y := hg.add (pulse_differentiated hψs).continuousOn
  have hed : ContinuousOn e Y := hd.add hAs.continuous.continuousOn
  have hc : ContinuousOn c Y := hb.add (pulse_differentiated hAs).continuousOn
  have hp : ContinuousOn p Y := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (N+1) => ℝ)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    have hj := (PiLp.continuous_apply 2 _ i).comp_continuousOn hq
    have ht : Continuous (fun y => partialT (A · i) y) :=
      ((contDiff_pi.mp hA i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hM : Continuous (Function.uncurry (fun x : ℝ × ℝ => fun y : ℝ × ℝ =>
        M (-x.1) (-x.2) y.2 y.1)) := by
      unfold Function.uncurry M
      fun_prop
    exact ((hj.add ht.continuousOn).add
      (hM.comp_continuousOn ((hs.prodMk hd).prodMk
        ((continuousOn_pi.mp hg i).prodMk (continuousOn_pi.mp hb i))))).sub
      (hM.comp_continuousOn ((hu.prodMk hed).prodMk
        ((continuousOn_pi.mp hv i).prodMk (continuousOn_pi.mp hc i))))
  have hup (y : X) (hy : y ∈ K) : 0 < u y := by
    have ha : |e y|+δ ≤ u y := (hflux y hy 0 (by simpa using hδ.le)).1
    exact (add_pos_of_nonneg_of_pos (abs_nonneg _) hδ).trans_le ha
  have outside (y : X) (_ : y ∈ Y) (h : y ∉ K) :
      u y=s y ∧ e y=d y ∧ v y=g y ∧ c y=b y ∧ p y=q y := by
    obtain ⟨h₁,h₂,h₃⟩ := pulse_off hK (a := A) (fun z hz => (hoff z hz).1) h
    obtain ⟨h₄,h₅,_⟩ := pulse_off hK (a := f 0) (fun z hz => (hoff z hz).2 0) h
    change div A y = 0 at h₁
    change partialX (div A) y = 0 at h₂
    change div (f 0) y = 0 at h₄
    change partialX (div (f 0)) y = 0 at h₅
    have hua : u y = s y := by simp only [u,Pi.add_apply,hψ,h₄,add_zero]
    have hea : e y = d y := by simp only [e,Pi.add_apply,h₁,add_zero]
    have hva : v y = g y := by
      change g y+partialX (psi f 0) y = _
      rw [hψ,h₅,add_zero]
    have hca : c y = b y := by
      change b y+partialX (div A) y = _
      rw [h₂,add_zero]
    refine ⟨hua,hea,hva,hca,?_⟩
    ext i
    change q y i + partialT (A · i) y + D s d g b y i - D u e v c y i = _
    simp only [D,h₃,hua,hea,hva,hca,add_zero,add_sub_cancel_right]
  obtain ⟨hpaid,hlocal⟩ := frozen_pay hΩ s d g b q L ε K hpay he hK hKY u e v c p
    hu hed hv hc hp hup outside hent
  refine ⟨hpaid,?_,hfar,fun i => (hlocal i).trans_le (hcost i)⟩
  change Pot u p ≤ Pot s q + ε - (if l then 0 else 10^(-16:ℤ)*
    (∫ y in Y, ‖q y‖-B (s y) (d y) ‖q y‖)) at hpot
  rw [hsplit] at hpot
  exact hpot

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Use H4 to obtain the required regularity and positive-time gradient bounds.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal

namespace HolderTools

lemma local_volume (n : ℕ) :
    (volume : Measure (E (n+1) × ℝ)).IsAddHaarMeasure := by
  change ((volume : Measure (E (n+1))).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance

lemma shift_integral {N : ℕ} (u : E (N+1) × ℝ → ℝ) (S : Set (E (N+1) × ℝ)) (w : E (N+1) × ℝ) :
    (∫ x in S, u (x+w)) = ∫ x in (fun y => y+w) '' S, u x := by
  let := local_volume N
  exact ((measurePreserving_add_right volume w).setIntegral_image_emb
    (MeasurableEquiv.addRight w).measurableEmbedding u S).symm

lemma shift_map {N : ℕ} {S V : Set (E (N+1) × ℝ)} {w : E (N+1) × ℝ}
    (hs : (fun x => x+w) '' S = V) :
    MeasurePreserving (fun p => p+w) (volume.restrict S) (volume.restrict V) := by
  let := local_volume N
  rw [← hs]
  exact (measurePreserving_add_right volume w).restrict_image_emb
    (MeasurableEquiv.addRight w).measurableEmbedding S

lemma shift_window {N : ℕ} (Ω : Set (E (N+1))) (a b : ℝ) :
    (fun p => p + ((0,a) : E (N+1) × ℝ)) '' spaceTime Ω (b-a) = Ω ×ˢ Ioo a b := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    simp only [Prod.fst_add,Prod.snd_add,add_zero,mem_prod,mem_Ioo]
    exact ⟨hq.1,by linarith [hq.2.1],by linarith [hq.2.2]⟩
  · intro hp
    refine ⟨p - (0,a),?_,sub_add_cancel _ _⟩
    simp only [spaceTime,Prod.fst_sub,Prod.snd_sub,sub_zero,mem_prod,mem_Ioo]
    exact ⟨hp.1,by linarith [hp.2.1],by linarith [hp.2.2]⟩

lemma holder_shift_back {N : ℕ} (Ω : Set (E (N+1))) (a b : ℝ) :
    (fun p => p+((0,-a) : E (N+1) × ℝ)) '' (Ω ×ˢ Ioo a b) = spaceTime Ω (b-a) := by
  rw [← shift_window, Set.image_image]
  simp only [add_assoc, Prod.mk_add_mk, add_neg_cancel, add_zero, Prod.mk_zero_zero]
  exact image_id _

lemma shift_ae_iff {N : ℕ} {Ω : Set (E (N+1))} {a b : ℝ} {Z : Type*}
    {f g : E (N+1) × ℝ → Z} :
    (fun p => f (p+(0,a))) =ᵐ[volume.restrict (spaceTime Ω (b-a))] (fun p => g (p+(0,a))) ↔
      f =ᵐ[volume.restrict (Ω ×ˢ Ioo a b)] g := by
  constructor
  · intro h
    have h' := (shift_map (holder_shift_back Ω a b)).quasiMeasurePreserving.ae_eq h
    simpa only [Function.comp_def,add_assoc,Prod.mk_add_mk,
      neg_add_cancel,add_zero,Prod.mk_zero_zero] using h'
  · exact fun h => (shift_map (shift_window Ω a b)).quasiMeasurePreserving.ae_eq h

lemma choose_time {T a : ℝ} {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Ioo 0 T), P t) (ha : 0 < a) (ha' : a ≤ T) :
    ∃ t ∈ Ioo 0 a, P t :=
  Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr ha)).ne'
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl ha') h)

lemma ae_exhaust {N : ℕ} {Ω : Set (E (N+1))} {T : ℝ} {P : E (N+1) × ℝ → Prop} (hT : 0 < T)
    (h : ∀ᵐ a ∂volume.restrict (Ioo 0 T), ∀ᵐ p ∂volume.restrict (Ω ×ˢ Ioo a T), P p) :
    ∀ᵐ p ∂volume.restrict (spaceTime Ω T), P p := by
  let b (n : ℕ) := (1/2:ℝ)^n * (T/2)
  have hpos (n : ℕ) : b n ∈ Ioo 0 T := by
    unfold b
    exact ⟨by positivity,(mul_le_of_le_one_left (half_pos hT).le
      (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt (half_lt_self hT)⟩
  choose c hc hd using fun n => choose_time h (hpos n).1 (hpos n).2.le
  have hcover : spaceTime Ω T = ⋃ n : ℕ, Ω ×ˢ Ioo (c n) T := by
    ext p
    rw [mem_iUnion]
    constructor
    · intro hp
      obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hp.2.1 (half_pos hT))
        (by norm_num : (1/2:ℝ) < 1)
      exact ⟨n,hp.1,(hc n).2.trans ((lt_div_iff₀ (half_pos hT)).mp hn),hp.2.2⟩
    · rintro ⟨n,hn⟩
      exact ⟨hn.1,(hc n).1.trans hn.2.1,hn.2.2⟩
  rw [hcover,ae_restrict_iUnion_iff]
  exact hd

lemma compact_late {N : ℕ} {Ω : Set (E (N+1))} {S : Set (E (N+1) × ℝ)}
    (hS : IsCompact S) (hs : S ⊆ spaceTime Ω 1) :
    ∃ t ∈ Ioo (0:ℝ) 1, S ⊆ Ω ×ˢ Ioo t 1 := by
  rcases S.eq_empty_or_nonempty with h₀|h₀
  · exact ⟨1/2,⟨by norm_num,by norm_num⟩,by simp [h₀]⟩
  obtain ⟨z,hz,hmin⟩ := hS.exists_isMinOn h₀ continuous_snd.continuousOn
  refine ⟨z.2/2,⟨half_pos (hs hz).2.1,(half_lt_self (hs hz).2.1).trans (hs hz).2.2⟩,?_⟩
  intro p hp
  exact ⟨(hs hp).1,lt_of_lt_of_le (half_lt_self (hs hz).2.1) (hmin hp),(hs hp).2.2⟩

lemma shift_fderiv {N : ℕ} {φ : E (N+1) × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (w p : E (N+1) × ℝ) :
    fderiv ℝ (fun x => φ (x+w)) p = fderiv ℝ φ (p+w) := by
  have h := ((hφ.differentiable one_ne_zero) (p+w)).hasFDerivAt.comp p
    ((hasFDerivAt_id (𝕜 := ℝ) p).add_const w)
  exact h.fderiv

set_option maxHeartbeats 600000 in
lemma shift_cyl {N : ℕ} (Ω : Set (E (N+1))) :
    let X := E (N+1) × ℝ
    let Cyl := fun (z : X) (r : ℝ) => (Ω ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    ∀ (z : X) (r a : ℝ), (fun p => p+((0,a) : X)) '' Cyl z r = Cyl (z+(0,a)) r := by
  intro X Cyl z r a
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    simp only [X,Cyl,Prod.fst_add,Prod.snd_add,add_zero,mem_prod,mem_Ioo]
    exact ⟨hq.1,by linarith [hq.2.1],by linarith [hq.2.2]⟩
  · intro hp
    refine ⟨p - (0,a),?_,sub_add_cancel _ _⟩
    simp only [X,Cyl,Prod.fst_sub,Prod.snd_sub,sub_zero,mem_prod,mem_Ioo]
    simp only [X,Cyl,Prod.fst_add,Prod.snd_add,add_zero,mem_prod,mem_Ioo] at hp
    exact ⟨hp.1,by linarith [hp.2.1],by linarith [hp.2.2]⟩

set_option maxHeartbeats 600000 in
lemma shift_graph {N : ℕ} :
    let X := E (N+1) × ℝ
    let F := X → Fin (N+1) → ℝ
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    ∀ {S D : Set X} {u : X → ℝ} {g : F} {w : X}, (fun p => p+w) '' S = D →
      Graph D u g → Graph S (fun p => u (p+w)) (fun p => g (p+w)) := by
  intro X F Graph S D u g w hs h
  obtain ⟨hu,hg,φ,hφ,ht,hx⟩ := h
  have mp := shift_map hs
  refine ⟨hu.comp_measurePreserving mp, fun i => (hg i).comp_measurePreserving mp,
    fun j p => φ j (p+w),fun j => (hφ j).comp (contDiff_id.add contDiff_const),?_,?_⟩
  · apply ht.congr
    intro j
    rw [shift_integral (fun p => (φ j p-u p)^2) S w,hs]
  intro i
  apply (hx i).congr
  intro j
  have hi (p : X) : partialX (fun x => φ j (x+w)) p i = partialX (φ j) (p+w) i := by
    rw [partialX,shift_fderiv (hφ j)]
    rfl
  have e := shift_integral (fun p => (partialX (φ j) p i-g p i)^2) S w
  rw [hs] at e
  refine e.symm.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
  exact congrArg (fun y => (y-g (p+w) i)^2) (hi p).symm

set_option maxHeartbeats 600000 in
lemma graph_congr {N : ℕ} :
    let X := E (N+1) × ℝ
    let F := X → Fin (N+1) → ℝ
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    ∀ {D : Set X} {u v : X → ℝ} {g d : F}, Graph D u g →
    u =ᵐ[volume.restrict D] v → g =ᵐ[volume.restrict D] d → Graph D v d := by
  intro X F Graph D u v g d hu he hd
  obtain ⟨hu,hg,φ,hφ,hs,hs'⟩ := hu
  have hd' (i) : (fun y => g y i) =ᵐ[volume.restrict D] fun y => d y i :=
    hd.mono fun _ h => congrFun h i
  refine ⟨hu.ae_eq he,fun i => (hg i).ae_eq (hd' i),φ,hφ,?_,?_⟩
  · apply hs.congr
    intro j
    exact integral_congr_ae (he.mono fun _ hp => by simp only [hp])
  intro i
  apply (hs' i).congr
  intro j
  exact integral_congr_ae (hd.mono fun _ hp => by simp only [hp])

lemma square_sub {P : Type*} [MeasurableSpace P] {ν : Measure P}
    {f j : P → ℝ} {p q : ℕ → P → ℝ}
    (hf : MemLp f 2 ν) (hp : ∀ n, MemLp (p n) 2 ν)
    (hj : MemLp j 2 ν) (hq : ∀ n, MemLp (q n) 2 ν)
    (ht : Tendsto (fun n => ∫ x, (p n x-f x)^2 ∂ν) atTop (𝓝 0))
    (hs : Tendsto (fun n => ∫ x, (q n x-j x)^2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (p n x-q n x-(f x-j x))^2 ∂ν) atTop (𝓝 0) := by
  have h := (ht.add hs).const_mul (2:ℝ)
  rw [zero_add,mul_zero] at h
  refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) ?_ h
  intro n
  have hl : Integrable (fun x => (p n x-f x)^2) ν := ((hp n).sub hf).integrable_sq
  have hr : Integrable (fun x => (q n x-j x)^2) ν := ((hq n).sub hj).integrable_sq
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    ((hl.add hr).const_mul 2) ?_) ?_
  · exact Eventually.of_forall fun x => by
      simp only [Pi.add_apply]
      nlinarith only [sq_nonneg (p n x-f x+(q n x-j x))]
  · simp only [Pi.add_apply,integral_const_mul,integral_add hl hr,le_refl]

lemma mem_cont {N : ℕ} {D : Set (E (N+1) × ℝ)} {f : E (N+1) × ℝ → ℝ}
    (hs : Bornology.IsBounded D) (hf : Continuous f) :
    MemLp f 2 (volume.restrict D) := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
  exact ((hf.pow 2).continuousOn.integrableOn_compact hs.isCompact_closure).mono_set
    subset_closure

lemma dx_cont {N : ℕ} {φ : E (N+1) × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (i : Fin (N+1)) :
    Continuous (fun p => partialX φ p i) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

set_option maxHeartbeats 900000 in
lemma graph_bin {N : ℕ} :
    let X := E (N+1) × ℝ
    let F := X → Fin (N+1) → ℝ
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    ∀ {D : Set X} {u v : X → ℝ} {g d : F}, Bornology.IsBounded D →
    Graph D u g → Graph D v d → Graph D (u+v) (g+d) ∧ Graph D (u-v) (g-d) := by
  intro X F Graph D u v g d hb hu hv
  have subG {u v : X → ℝ} {g d : F} (hp : Graph D u g) (hq : Graph D v d) :
      Graph D (u-v) (g-d) := by
    obtain ⟨hu,hg,φ,hφ,ht,hs⟩ := hp
    obtain ⟨hv,hG,ψ,hψ,he,hj⟩ := hq
    refine ⟨hu.sub hv, fun i => (hg i).sub (hG i), fun n => φ n-ψ n,
      fun n => (hφ n).sub (hψ n),
      square_sub hu (fun n => mem_cont hb (hφ n).continuous)
        hv (fun n => mem_cont hb (hψ n).continuous) ht he, ?_⟩
    intro i
    have hsub (n : ℕ) (p : X) : partialX (φ n-ψ n) p i =
        partialX (φ n) p i - partialX (ψ n) p i := by
      rw [partialX, fderiv_sub ((hφ n).differentiable one_ne_zero p)
        ((hψ n).differentiable one_ne_zero p)]
      rfl
    simp only [hsub]
    exact square_sub (hg i) (fun n => mem_cont hb (dx_cont (hφ n) i))
      (hG i) (fun n => mem_cont hb (dx_cont (hψ n) i)) (hs i) (hj i)
  refine ⟨?_,subG hu hv⟩
  have hneg : Graph D (-v) (-d) := by
    obtain ⟨hv,hd,ψ,hψ,ht,hx⟩ := hv
    refine ⟨hv.neg,fun i => (hd i).neg,fun n => -ψ n,fun n => (hψ n).neg,?_,?_⟩
    · simpa only [Pi.neg_apply,neg_sub_neg,sub_sq_comm] using ht
    intro i
    have he (n : ℕ) (p : X) : partialX (-ψ n) p i = -partialX (ψ n) p i := by
      rw [partialX, fderiv_neg]
      rfl
    apply (hx i).congr
    intro j
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change (partialX (ψ j) p i-d p i)^2 = (partialX (-ψ j) p i - -d p i)^2
    rw [he]
    ring
  simpa only [sub_neg_eq_add] using subG hu hneg

set_option maxHeartbeats 600000 in
lemma continuous_holder {N : ℕ} :
    let X := E (N+1) × ℝ
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    ∀ {S : Set X} {u : X → ℝ} {α K : ℝ}, 0 < α → Hol S u α K → ContinuousOn u S := by
  intro X Dist Hol S u α K hα hu p hp
  have hc : Continuous (fun q => Dist q p) := by
    exact (continuous_fst.dist continuous_const).add
      ((continuous_snd.sub continuous_const).abs.sqrt)
  have ht : Tendsto (fun q => K * Dist q p ^ α) (𝓝[S] p) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const hα.le).comp hc).continuousWithinAt
      (s := S) (x := p)
    have hp0 : Dist p p = 0 := by simp [Dist]
    simpa only [Function.comp_def, hp0, Real.zero_rpow hα.ne', mul_zero] using
      (h.tendsto.const_mul K)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [Real.dist_eq]
  exact hu q hq p hp

set_option maxHeartbeats 600000 in
lemma continuous_local {N : ℕ} :
    let X := E (N+1) × ℝ
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    let LH := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ Hol K u α C
    ∀ {Z : Set X} {u : X → ℝ}, IsOpen Z → LH Z u → ContinuousOn u Z := by
  intro X Dist Hol LH Z u ho hu z hz
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  obtain ⟨α,K,hα,_,hh⟩ := hu _ (isCompact_closedBall z r) h
  exact ((continuous_holder hα hh).continuousAt (closedBall_mem_nhds z hr)).continuousWithinAt

set_option maxHeartbeats 1400000 in
lemma holder_ops {N : ℕ} :
    let X := E (N+1) × ℝ
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    let LH := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ Hol K u α C
    let Lip := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ C : ℝ, 0 < C ∧ Hol K u 1 C
    ∀ (Z : Set X),
    (∀ c : ℝ, LH Z (fun _ => c)) ∧
    (∀ {u v}, LH Z u → LH Z v → LH Z (fun p => u p+v p)) ∧
    (∀ {u v}, LH Z u → LH Z v → LH Z (fun p => u p-v p)) ∧
    (∀ {u v}, LH Z u → LH Z v → LH Z (fun p => u p*v p)) ∧
    (∀ {u}, Lip Z u → LH Z u) ∧
    (∀ {u v}, Lip Z u → Lip Z v → Lip Z (fun p => u p+v p)) ∧
    (∀ {u v}, Lip Z u → Lip Z v → Lip Z (fun p => u p-v p)) := by
  intro X Dist Hol LH Lip Z
  have nonneg (p q : X) : 0 ≤ Dist p q := add_nonneg dist_nonneg (Real.sqrt_nonneg _)
  have bound {S : Set X} {u : X → ℝ} (hS : IsCompact S) (hu : ContinuousOn u S) :
      ∃ M : ℝ, 0 < M ∧ ∀ p ∈ S, |u p| ≤ M := by
    obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hu
    refine ⟨max M 1,lt_max_of_lt_right zero_lt_one,?_⟩
    exact fun p hp => by simpa only [Real.norm_eq_abs] using (hM p hp).trans (le_max_left M 1)
  have shrink {S : Set X} {α K β : ℝ} {u : X → ℝ} (hS : IsCompact S)
      (hα : 0 < α) (hK : 0 < K) (hu : Hol S u α K) (hβ : 0 < β) (h : β ≤ α) :
      ∃ C : ℝ, 0 < C ∧ Hol S u β C := by
    obtain ⟨M,hM,hm⟩ := bound hS (continuous_holder hα hu)
    refine ⟨max K (2*M),lt_max_of_lt_left hK,?_⟩
    intro p hp q hq
    rcases le_total (Dist p q) 1 with hs|hs
    · have hpow : Dist p q ^ α ≤ Dist p q ^ β := by
        rcases (nonneg p q).eq_or_lt with hd|hd
        · rw [← hd, Real.zero_rpow hβ.ne', Real.zero_rpow hα.ne']
        exact Real.rpow_le_rpow_of_exponent_ge hd hs h
      exact (hu p hp q hq).trans (mul_le_mul (le_max_left _ _) hpow
        (Real.rpow_nonneg (nonneg p q) _) (hK.le.trans (le_max_left _ _)))
    have h₂ : |u p - u q| ≤ 2*M := by linarith [abs_sub (u p) (u q),hm p hp,hm q hq]
    exact h₂.trans ((le_max_right K (2*M)).trans (le_mul_of_one_le_right
      (le_trans hK.le (le_max_left _ _)) (Real.one_le_rpow hs hβ.le)))
  have pair {S : Set X} {u v : X → ℝ} (hu : LH Z u) (hv : LH Z v) (hS : IsCompact S)
      (hs : S ⊆ Z) : ∃ α M K : ℝ, 0 < α ∧ 0 < M ∧ 0 < K ∧ Hol S u α M ∧ Hol S v α K := by
    obtain ⟨β,B,hβ,hB,hb⟩ := hu S hS hs
    obtain ⟨γ,C,hγ,hC,hc⟩ := hv S hS hs
    have hα := lt_min hβ hγ
    obtain ⟨M,hM,hm⟩ := shrink hS hβ hB hb hα (min_le_left _ _)
    obtain ⟨K,hK,hk⟩ := shrink hS hγ hC hc hα (min_le_right _ _)
    exact ⟨_,M,K,hα,hM,hK,hm,hk⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro c S _ _
    refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    intro p _ q _
    simpa only [sub_self, abs_zero, Real.rpow_one, one_mul] using nonneg p q
  · intro u v hu hv S hS hs
    obtain ⟨α,M,K,hα,hM,hK,hm,hk⟩ := pair hu hv hS hs
    refine ⟨α,M+K,hα,add_pos hM hK,?_⟩
    intro p hp q hq
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hm p hp q hq) (hk p hp q hq))
  · intro u v hu hv S hS hs
    obtain ⟨α,M,K,hα,hM,hK,hm,hk⟩ := pair hu hv hS hs
    refine ⟨α,M+K,hα,add_pos hM hK,?_⟩
    intro p hp q hq
    rw [sub_sub_sub_comm, add_mul]
    exact (abs_sub _ _).trans (add_le_add (hm p hp q hq) (hk p hp q hq))
  · intro u v hu hv S hS hs
    obtain ⟨α,M,K,hα,hM,hK,hm,hk⟩ := pair hu hv hS hs
    obtain ⟨B,hB,hb⟩ := bound hS (continuous_holder hα hm)
    obtain ⟨C,hC,hc⟩ := bound hS (continuous_holder hα hk)
    refine ⟨α,B*K + C*M,hα,by positivity,?_⟩
    intro p hp q hq
    rw [show u p * v p - u q * v q =
      u p * (v p - v q) + v q * (u p - u q) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc C]
    exact add_le_add (mul_le_mul (hb p hp) (hk p hp q hq) (abs_nonneg _) hB.le)
      (mul_le_mul (hc q hq) (hm p hp q hq) (abs_nonneg _) hC.le)
  · intro u hu S hS hs
    obtain ⟨C,hC,hh⟩ := hu S hS hs
    exact ⟨1,C,zero_lt_one,hC,hh⟩
  · intro u v hu hv S hS hs
    obtain ⟨L,hL,hl⟩ := hu S hS hs
    obtain ⟨M,hM,hm⟩ := hv S hS hs
    refine ⟨L+M,add_pos hL hM,?_⟩
    intro p hp q hq
    rw [add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hl p hp q hq) (hm p hp q hq))
  · intro u v hu hv S hS hs
    obtain ⟨L,hL,hl⟩ := hu S hS hs
    obtain ⟨M,hM,hm⟩ := hv S hS hs
    refine ⟨L+M,add_pos hL hM,?_⟩
    intro p hp q hq
    rw [sub_sub_sub_comm,add_mul]
    exact (abs_sub _ _).trans (add_le_add (hl p hp q hq) (hm p hp q hq))

lemma slab_bounds {N : ℕ} {Ω : Set (E (N+1))} {T a : ℝ} {u : E (N+1) × ℝ → ℝ}
    (hc : ContinuousOn u (closure Ω ×ˢ Icc a T)) (ho : IsOpen Ω)
    (ha : a ∈ Ioo 0 T) {δ K : ℝ}
    (hb : ∀ᵐ p ∂volume.restrict (Ω ×ˢ Ioo a T), δ ≤ u p ∧ u p ≤ K) :
    ∀ p ∈ closure Ω ×ˢ Icc a T, δ ≤ u p ∧ u p ≤ K := by
  have hs : Ω ×ˢ Ioo a T ⊆ closure Ω ×ˢ Icc a T :=
    Set.prod_mono subset_closure Ioo_subset_Icc_self
  have ht : closure Ω ×ˢ Icc a T ⊆ closure (Ω ×ˢ Ioo a T) := by
    rw [closure_prod_eq, closure_Ioo ha.2.ne]
  let L := fun p => max δ (u p)
  let U := fun p => min K (u p)
  have hL : L =ᵐ[volume.restrict (Ω ×ˢ Ioo a T)] u :=
    hb.mono fun _ hp => max_eq_right hp.1
  have hU : U =ᵐ[volume.restrict (Ω ×ˢ Ioo a T)] u :=
    hb.mono fun _ hp => min_eq_right hp.2
  have h₁ := (Measure.eqOn_open_of_ae_eq hL (ho.prod isOpen_Ioo)
    (continuousOn_const.sup (hc.mono hs)) (hc.mono hs)).of_subset_closure
    (continuousOn_const.sup hc) hc hs ht
  have h₂ := (Measure.eqOn_open_of_ae_eq hU (ho.prod isOpen_Ioo)
    (continuousOn_const.inf (hc.mono hs)) (hc.mono hs)).of_subset_closure
    (continuousOn_const.inf hc) hc hs ht
  exact fun _ hp => ⟨max_eq_right_iff.mp (h₁ hp),min_eq_right_iff.mp (h₂ hp)⟩

lemma sq_int {N : ℕ} {W : Set (E (N+1) × ℝ)} {G : E (N+1) × ℝ → Fin (N+1) → ℝ}
    (hG : ∀ i, MemLp (fun p => G p i) 2 (volume.restrict W)) :
    IntegrableOn (fun p => ∑ i, G p i ^ 2) W volume :=
  integrable_finsetSum _ (fun i _ => (hG i).integrable_sq)

lemma pressure_sq (L : ℝ) {y : ℝ} (hy : |y| ≤ L) (x : ℝ) :
    (-(y*x/2))^2 ≤ (L^2/4)*x^2 := by
  rw [neg_sq,div_pow,mul_pow]
  have h := mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hy.trans (le_abs_self L))) (sq_nonneg x)
  nlinarith only [h]

set_option maxHeartbeats 2500000 in
lemma morrey_ops {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsOpen Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Cyl := fun (z : X) (r : ℝ) => (Ω ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    let Mor := fun (K : Set X) (g : F) (α A R : ℝ) => ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ p in Cyl z r, ∑ i, (g p i)^2) ≤ A*r^((N+1:ℝ)+2*α)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let PM := fun g : F => ∀ t ∈ Ioo (0:ℝ) 1, ∃ α A R : ℝ,
      0 < α ∧ 0 < A ∧ 0 < R ∧ R^2 ≤ t ∧ Mor (Slab t 1) g α A R
    let Margin := fun s d : X → ℝ => ∀ t ∈ Ioo (0:ℝ) 1, ∃ δ C : ℝ, 0 < δ ∧
       ∀ y ∈ Slab t 1, |d y| + δ ≤ s y ∧ s y ≤ C
    PM (fun _ _ => 0) ∧
    (∀ {g d}, PM g → g =ᵐ[μ] d → PM d) ∧
    (∀ {g d : F}, (∀ t ∈ Ioo (0:ℝ) 1, ∀ i, MemLp (fun y => g y i) 2 (volume.restrict (Later t))) →
      (∀ t ∈ Ioo (0:ℝ) 1, ∀ i, MemLp (fun y => d y i) 2 (volume.restrict (Later t))) →
      PM g → PM d → PM (g-d)) ∧
    (∀ {u e c}, Margin u e → (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) e c) → PM c →
      PM (fun p i => -(e p*c p i/2)) ∧ ∀ t ∈ Ioo (0:ℝ) 1, ∀ i,
      MemLp (fun p => -(e p*c p i/2)) 2 (volume.restrict (Later t))) := by
  intro X Y μ F Graph Cyl Mor Slab Later PM Margin
  have half {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : t/2 ∈ Ioo (0:ℝ) 1 :=
    ⟨half_pos ht.1,(half_lt_self ht.1).trans ht.2⟩
  have cyl_late {z : X} {t r : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
      (hz : z ∈ Slab t 1) (hr : 0 < r) (hr' : r ≤ t/2) : Cyl z r ⊆ Later (t/2) := by
    have hr1 := hr'.trans (half ht).2.le
    intro p hp
    exact ⟨hp.1.1,by nlinarith [hz.2.1,hp.2.1],
      hp.2.2.trans_le hz.2.2⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    refine ⟨1,1,t,zero_lt_one,zero_lt_one,ht.1,?_,?_⟩
    · nlinarith [ht.1,ht.2]
    intro z hz r hr hr'
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero,
      integral_zero,one_mul]
    positivity
  · intro g d hg he t ht
    obtain ⟨α,K,R,hα,hK,hR,hr,hh⟩ := hg t ht
    refine ⟨α,K,R,hα,hK,hR,hr,?_⟩
    intro z hz r hr0 hr'
    have hs : Cyl z r ⊆ Y := by
      intro p hp
      exact ⟨hp.1.1,by linarith [hp.2.1,hz.2.1,pow_le_pow_left₀ hr0.le hr' 2],
        hp.2.2.trans_le hz.2.2⟩
    refine le_trans (le_of_eq ?_) (hh z hz r hr0 hr')
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hs he).mono
      fun p hp => by simp only [hp])
  · intro g d hg hd hm hn t ht
    obtain ⟨α,K,R,hα,hK,hR,htR,hh⟩ := hm t ht
    obtain ⟨β,B,S,hβ,hB,hS,_,hs⟩ := hn t ht
    let Q := min (min R S) (t/2)
    have hq : 0 < Q := lt_min (lt_min hR hS) (half ht).1
    have hqr : Q ≤ R := (min_le_left _ _).trans (min_le_left _ _)
    refine ⟨min α β,2*K+2*B,Q,lt_min hα hβ,by positivity,hq,
      (pow_le_pow_left₀ hq.le hqr 2).trans htR,?_⟩
    intro z hz r hr hr'
    have hr2 := hr'.trans (min_le_right (min R S) (t/2))
    have hr1 := hr2.trans (half ht).2.le
    have hw := cyl_late ht hz hr hr2
    have hi := (sq_int (hg _ (half ht))).mono_set hw
    have hj := (sq_int (hd _ (half ht))).mono_set hw
    have h₁ := (hh z hz r hr (hr'.trans hqr)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr hr1 (show (N+1:ℝ)+2*min α β ≤ (N+1:ℝ)+2*α
        by linarith [min_le_left α β])) hK.le)
    have h₂ := (hs z hz r hr (hr'.trans ((min_le_left _ _).trans (min_le_right _ _)))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1
        (show (N+1:ℝ)+2*min α β ≤ (N+1:ℝ)+2*β by linarith [min_le_right α β])) hB.le)
    refine le_trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ((hi.const_mul 2).add (hj.const_mul 2)) ?_) ?_
    · filter_upwards with p
      simp only [Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      change (g p i-d p i)^2 ≤ _
      nlinarith only [sq_nonneg (g p i+d p i)]
    · simp only [Pi.add_apply]
      rw [integral_add (hi.const_mul 2) (hj.const_mul 2),integral_const_mul,integral_const_mul]
      linarith only [h₁,h₂]
  intro u e c hgap hgr hm
  have bound {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
      ∃ L : ℝ, 0 < L ∧ ∀ᵐ p ∂volume.restrict (Later t), |e p| ≤ L := by
    obtain ⟨δ,C,hδ,hh⟩ := hgap t ht
    refine ⟨|C|+1,by positivity,?_⟩
    filter_upwards [ae_restrict_mem (μ := volume) (hΩ.measurableSet.prod measurableSet_Ioo)]
      with p hp
    obtain ⟨hx,hy⟩ := hh p ⟨subset_closure hp.1,hp.2.1.le,hp.2.2.le⟩
    linarith [le_abs_self C]
  constructor
  · intro t ht
    obtain ⟨α,K,R,hα,hK,hR,htR,hh⟩ := hm t ht
    obtain ⟨L,hL,hb⟩ := bound (half ht)
    have hq : 0 < min R (t/2) := lt_min hR (half ht).1
    refine ⟨α,L^2/4*K,min R (t/2),hα,by positivity,hq,
      (pow_le_pow_left₀ hq.le (min_le_left _ _) 2).trans htR,?_⟩
    intro z hz r hr hr'
    have hw := cyl_late ht hz hr (hr'.trans (min_le_right _ _))
    have hi := (sq_int (hgr _ (half ht)).2.1).mono_set hw
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hh z hz r hr (hr'.trans (min_le_left _ _))) (by positivity : 0 ≤ L^2/4))
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (hi.const_mul _) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hw hb] with p hp
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => pressure_sq L hp (c p i)
  intro t ht i
  obtain ⟨L,_,hb⟩ := bound ht
  have he := (hgr t ht).1
  have hc := (hgr t ht).2.1 i
  have hprod : MemLp (fun p => e p*c p i) 2 (volume.restrict (Later t)) := by
    refine hc.of_le_mul (he.1.mul hc.1) (c := L) ?_
    filter_upwards [hb] with p hp
    rw [norm_mul, Real.norm_eq_abs (e p)]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  apply (hprod.const_mul (-1/2:ℝ)).ae_eq
  filter_upwards with p
  ring

set_option maxHeartbeats 600000 in
lemma holder_move {N : ℕ} :
    let X := E (N+1) × ℝ
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    let LH := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ Hol K u α C
    let Lip := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ C : ℝ, 0 < C ∧ Hol K u 1 C
    ∀ {V D : Set X} {a : ℝ}, MapsTo (fun p => p+(0,a)) D V →
    (∀ {u α C}, Hol V u α C → Hol D (fun p => u (p+(0,a))) α C) ∧
    (∀ {u}, LH V u → LH D (fun p => u (p+(0,a)))) ∧
    (∀ {u}, Lip V u → Lip D (fun p => u (p+(0,a)))) ∧
    (∀ {u : X → ℝ}, ContinuousOn u V → ContinuousOn (fun p => u (p+(0,a))) D) := by
  intro X Dist Hol LH Lip V D a hm
  have ho {V D : Set X} (h : MapsTo (fun p => p+(0,a)) D V) {u α C} (hu : Hol V u α C) :
      Hol D (fun p => u (p+(0,a))) α C := by
    intro y hy z hz
    simpa only [X,Dist,Prod.fst_add,Prod.snd_add,add_zero,add_sub_add_right_eq_sub]
      using hu _ (h hy) _ (h hz)
  have hs : Continuous (fun p : X => p+(0,a)) := continuous_id.add continuous_const
  refine ⟨fun hu => ho hm hu,?_,?_,?_⟩
  · intro u hu S hS hsub
    obtain ⟨α,C,ha,hc,hh⟩ := hu _ (hS.image hs) (image_subset_iff.mpr (fun _ hp => hm (hsub hp)))
    exact ⟨α,C,ha,hc,ho (mapsTo_image _ _) hh⟩
  · intro u hu S hS hsub
    obtain ⟨C,hc,hh⟩ := hu _ (hS.image hs) (image_subset_iff.mpr (fun _ hp => hm (hsub hp)))
    exact ⟨C,hc,ho (mapsTo_image _ _) hh⟩
  exact fun hu => hu.comp hs.continuousOn hm

set_option maxHeartbeats 600000 in
lemma recenter {N : ℕ} (Ω : Set (E (N+1))) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Recover := fun P : (X → ℝ) → X → ℝ => ∀ {u : X → ℝ},
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab t 1)) → EqOn (P u) u Y
    ∀ P : (X → ℝ) → X → ℝ,
    (∀ (u : X → ℝ) (a : ℝ) (z : X), P (fun y => u (y+(0,a))) z = P u (z+(0,a))) →
    (∀ (u : X → ℝ) (T : ℝ), 0 < T → ContinuousOn u (Slab 0 T) →
      ∀ z ∈ closure Ω ×ˢ Ioc 0 T, P u z = u z) → Recover P := by
  intro X Y Slab Recover P hcov hrec u hc z hz
  let t := z.2/2
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨half_pos hz.2.1,(half_lt_self hz.2.1).trans hz.2.2⟩
  have hm : MapsTo (fun p => p+(0,t)) (Slab 0 (1-t)) (Slab t 1) := by
    intro p hp
    change p.1+0 ∈ closure Ω ∧ p.2+t ∈ Icc t 1
    rw [add_zero]
    exact ⟨hp.1,by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have hd := (holder_move hm).2.2.2 (hc t ht)
  have hz' : z + (0,-t) ∈ closure Ω ×ˢ Ioc 0 (1-t) := by
    change z.1+0 ∈ closure Ω ∧ z.2+ -t ∈ Ioc 0 (1-t)
    rw [add_zero]
    exact ⟨subset_closure hz.1,by linarith [show t < z.2 from half_lt_self hz.2.1],
      by linarith [hz.2.2]⟩
  have h := hrec _ _ (sub_pos.mpr ht.2) hd _ hz'
  rw [hcov] at h
  simpa only [X,add_assoc,Prod.mk_add_mk,neg_add_cancel,zero_add,Prod.mk_zero_zero,add_zero] using h

set_option maxHeartbeats 5000000 in
lemma during {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) (h4 : H4) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let F := X → Fin (N+1) → ℝ
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Cyl := fun (z : X) (r : ℝ) => (Ω ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    let Mor := fun (K : Set X) (g : F) (α A R : ℝ) => ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ p in Cyl z r, ∑ i, (g p i)^2) ≤ A*r^((N+1:ℝ)+2*α)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    let LH := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ Hol K u α C
    let Lip := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ C : ℝ, 0 < C ∧ Hol K u 1 C
    let PM := fun g : F => ∀ t ∈ Ioo (0:ℝ) 1, ∃ α A R : ℝ,
      0 < α ∧ 0 < A ∧ 0 < R ∧ R^2 ≤ t ∧ Mor (Slab t 1) g α A R
    let Path := fun (u A : X → ℝ) (g G : F) => ∀ t ∈ Ioo (0:ℝ) 1,
      Graph (Later t) u g ∧ (∀ i, MemLp (G · i) 2 (volume.restrict (Later t))) ∧
      AEStronglyMeasurable A (volume.restrict (Later t)) ∧
      ∃ Λ, ∀ᵐ p ∂volume.restrict (Later t), A p ∈ Icc 1 Λ
    let Law := fun (u A : X → ℝ) (g G : F) => ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      ∃ a : E (N+1) → ℝ, Evol (1-t) a (fun p => u (p+(0,t)))
        (fun p i => A (p+(0,t))*g (p+(0,t)) i+G (p+(0,t)) i)
    let Recover := fun P : (X → ℝ) → X → ℝ => ∀ {u : X → ℝ},
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab t 1)) → EqOn (P u) u Y
    let OnWindow := fun (P : (X → ℝ) → X → ℝ) (u A : X → ℝ) (g G : F) (t : ℝ) =>
      P u =ᵐ[volume.restrict (Later t)] u ∧
      (∃ β C r, 0 < β ∧ 0 < C ∧ 0 < r ∧ r^2 ≤ t ∧
        Hol (Slab t 1) (P u) β C ∧ Mor (Slab t 1) g β C r) ∧
      (LH Y A → (∀ i, LH Y (G · i)) →
        (fun p i => P (g · i) p) =ᵐ[volume.restrict (Later t)] g ∧
        (∀ i, LH (Later t) (P (g · i))) ∧ (ContinuousOn u Y → Lip (Later t) u))
    ∃ P : (X → ℝ) → X → ℝ, Recover P ∧
      ∀ (u A : X → ℝ) (g G : F), PM G → Path u A g G → Law u A g G →
      ∀ t ∈ Ioo (0:ℝ) 1, OnWindow P u A g G t := by
  intro X Y F Evol Graph Cyl Mor Slab Later Dist Hol LH Lip PM Path Law Recover OnWindow
  obtain ⟨P,hcov,hrec,hd⟩ := h4 N Ω hΩ
  refine ⟨P,recenter Ω P hcov hrec,?_⟩
  intro u A g G hpm hpath hlaw t ht
  obtain ⟨a,ha,b,hb⟩ := choose_time hlaw ht.1 ht.2.le
  have ha1 : a ∈ Ioo (0:ℝ) 1 := ⟨ha.1,ha.2.trans ht.2⟩
  have hT := sub_pos.mpr ha1.2
  let D := spaceTime Ω (1-a)
  let S := Slab (t-a) (1-a)
  have hs : MeasurableSet S := isClosed_closure.measurableSet.prod measurableSet_Icc
  have sub : Later t ⊆ Later a := prod_mono Subset.rfl (Ioo_subset_Ioo_left ha.2.le)
  have subY : Later a ⊆ Y := prod_mono Subset.rfl (Ioo_subset_Ioo_left ha.1.le)
  have subS : Later t ⊆ Slab t 1 := prod_mono subset_closure Ioo_subset_Icc_self
  have pos : MapsTo (fun p => p+(0,a)) S (Slab t 1) := by
    intro p hp
    change p.1+0 ∈ closure Ω ∧ p.2+a ∈ Icc t 1
    rw [add_zero]
    exact ⟨hp.1,by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have neg : MapsTo (fun p => p+(0,-a)) (Slab t 1) S := by
    intro p hp
    change p.1+0 ∈ closure Ω ∧ p.2+ -a ∈ Icc (t-a) (1-a)
    rw [add_zero]
    exact ⟨hp.1,by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have fw : MapsTo (fun p => p+(0,a)) D Y := by
    intro p hp
    exact subY (show p+(0,a) ∈ Later a by
      unfold Later
      rw [← shift_window]
      exact mem_image_of_mem _ hp)
  have bw : MapsTo (fun p => p+(0,-a)) (Later t) D := by
    intro p hp
    unfold D
    rw [← holder_shift_back]
    exact mem_image_of_mem _ (sub hp)
  have cancel (p : X) : p+(0,-a)+(0,a) = p := by
    simp only [X,add_assoc,Prod.mk_add_mk,neg_add_cancel,Prod.mk_zero_zero,add_zero]
  obtain ⟨hu,hG,hA,Λ,hΛ⟩ := hpath a ha1
  obtain ⟨α,K,L,hα,hK,hL,_,hForce⟩ := hpm t ht
  let R := min L (min 1 (t-a))
  have hR : 0 < R := lt_min hL (lt_min zero_lt_one (sub_pos.mpr ha.2))
  have hrad : R^2 ≤ t-a := by
    have h₁ : R ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h₂ : R ≤ t-a := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith
  have had : S ⊆ Slab 0 (1-a) ∧ ∀ p ∈ S, R^2 ≤ p.2 := by
    exact ⟨prod_mono Subset.rfl (Icc_subset_Icc_left (sub_nonneg.mpr ha.2.le)),
      fun p hp => hrad.trans hp.2.1⟩
  have hf : Mor S (fun p => G (p+(0,a))) α K R := by
    intro z hz r hr hr'
    rw [shift_integral (fun p => ∑ i, G p i ^ 2) (Cyl z r) (0,a),shift_cyl Ω]
    exact hForce _ (pos hz) r hr (hr'.trans (min_le_left _ _))
  let U := fun p => u (p+(0,a))
  let B := fun p => A (p+(0,a))
  let d := fun p => g (p+(0,a))
  let J := fun p => G (p+(0,a))
  let cost := ∫ p in D, (U p)^2
  have hc : 0 ≤ cost := integral_nonneg fun p => sq_nonneg _
  have mp := shift_map (shift_window Ω a 1)
  have hg : Graph D U d := shift_graph (shift_window Ω a 1) hu
  have flow : MemLp U 2 (volume.restrict D) ∧
      (∀ i, MemLp (d · i) 2 (volume.restrict D) ∧ MemLp (J · i) 2 (volume.restrict D)) ∧
      (∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ y in D, (f j y-U y)^2) atTop (𝓝 0) ∧
        ∀ i, Tendsto (fun j => ∫ y in D, (partialX (f j) y i-d y i)^2) atTop (𝓝 0)) ∧
      AEStronglyMeasurable B (volume.restrict D) ∧
      (∀ᵐ p ∂volume.restrict D, B p ∈ Icc 1 Λ) ∧ (∫ p in D, (U p)^2) ≤ cost ∧
      ∃ a₀, Evol (1-a) a₀ U (fun p i => B p*d p i + J p i) :=
    ⟨hg.1, fun i => ⟨hg.2.1 i,(hG i).comp_measurePreserving mp⟩,hg.2.2,
      hA.comp_quasiMeasurePreserving mp.quasiMeasurePreserving,mp.quasiMeasurePreserving.ae hΛ,
      le_rfl,b,hb⟩
  obtain ⟨⟨β,C,r,hβ,_,hC,hr,hr',hmain⟩,_,hint⟩ :=
    hd _ hT 1 Λ α K cost R zero_lt_one hα hK.le hc hR
  obtain ⟨he,hhol,hmo⟩ := hmain U B d J flow S hs had hf
  refine ⟨?_,⟨β,C,r,hβ,hC,hr,?_,?_,?_⟩,?_⟩
  · have he' : ∀ᵐ y ∂volume.restrict D, y ∈ S → P U y = U y :=
      (ae_restrict_iff' hs).mp he
    have he'' := (shift_map (holder_shift_back Ω a 1)).quasiMeasurePreserving.ae he'
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub he'',
      ae_restrict_mem (μ := volume) (hΩ.1.measurableSet.prod measurableSet_Ioo)] with p hp hp'
    simpa only [U,hcov,cancel] using hp (neg (subS hp'))
  · exact (pow_le_pow_left₀ hr.le hr' 2).trans (hrad.trans (sub_le_self t ha.1.le))
  · have hh : Hol S (P U) β C := hhol
    simpa only [U,hcov,cancel] using (holder_move neg).1 hh
  · intro z hz s hs₀ hs₁
    have hh : Mor S d β C r := hmo
    have hi := hh _ (neg hz) s hs₀ hs₁
    unfold d at hi
    rw [shift_integral (fun p => ∑ i, g p i^2) (Cyl (z+(0,-a)) s) (0,a),shift_cyl Ω,cancel] at hi
    exact hi
  intro hA' hG'
  obtain ⟨h₁,h₂,h₃⟩ := hint U B d J flow ((holder_move fw).2.1 hA')
    (fun i => (holder_move fw).2.1 (hG' i))
  refine ⟨?_,?_,?_⟩
  · have hh : (fun p => (fun y i => P (g · i) y) (p+(0,a))) =ᵐ[volume.restrict D] d := by
      have eq (p : X) (i : Fin (N+1)) : P (d · i) p = P (g · i) (p+(0,a)) :=
        hcov (g · i) a p
      simpa only [eq] using h₁
    exact ae_restrict_of_ae_restrict_of_subset sub (shift_ae_iff.mp hh)
  · intro i
    have hh : LH D (P (d · i)) := h₂ i
    have eq (p : X) : P (d · i) p = P (g · i) (p+(0,a)) := hcov (g · i) a p
    simpa only [eq,cancel] using (holder_move bw).2.1 hh
  intro hcu
  have hh : Lip D U := h₃ ((holder_move fw).2.2.2 hcu)
  simpa only [U,cancel] using (holder_move bw).2.2.1 hh

set_option maxHeartbeats 1800000 in
lemma transfer {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) (h4 : H4) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Cyl := fun (z : X) (r : ℝ) => (Ω ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    let Mor := fun (K : Set X) (g : F) (α A R : ℝ) => ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ p in Cyl z r, ∑ i, (g p i)^2) ≤ A*r^((N+1:ℝ)+2*α)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    let LH := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ Hol K u α C
    let Lip := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ C : ℝ, 0 < C ∧ Hol K u 1 C
    let PM := fun g : F => ∀ t ∈ Ioo (0:ℝ) 1, ∃ α A R : ℝ,
      0 < α ∧ 0 < A ∧ 0 < R ∧ R^2 ≤ t ∧ Mor (Slab t 1) g α A R
    let Path := fun (u A : X → ℝ) (g G : F) => ∀ t ∈ Ioo (0:ℝ) 1,
      Graph (Later t) u g ∧ (∀ i, MemLp (G · i) 2 (volume.restrict (Later t))) ∧
      AEStronglyMeasurable A (volume.restrict (Later t)) ∧
      ∃ Λ, ∀ᵐ p ∂volume.restrict (Later t), A p ∈ Icc 1 Λ
    let Law := fun (u A : X → ℝ) (g G : F) => ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      ∃ a : E (N+1) → ℝ, Evol (1-t) a (fun p => u (p+(0,t)))
        (fun p i => A (p+(0,t))*g (p+(0,t)) i+G (p+(0,t)) i)
    let Recover := fun P : (X → ℝ) → X → ℝ => ∀ {u : X → ℝ},
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab t 1)) → EqOn (P u) u Y
    let OnAll := fun (P : (X → ℝ) → X → ℝ) (u A : X → ℝ) (g G : F) =>
      P u =ᵐ[μ] u ∧ LH Y (P u) ∧ (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn (P u) (Slab t 1)) ∧
      PM g ∧ (LH Y A → (∀ i, LH Y (G · i)) →
        (fun p i => P (g · i) p) =ᵐ[μ] g ∧ (∀ i, LH Y (P (g · i))) ∧
        (ContinuousOn u Y → Lip Y u))
    ∃ P : (X → ℝ) → X → ℝ, Recover P ∧
      ∀ (u A : X → ℝ) (g G : F), PM G → Path u A g G → Law u A g G → OnAll P u A g G := by
  intro X Y μ F Evol Graph Cyl Mor Slab Later Dist Hol LH Lip PM Path Law Recover OnAll
  let OnWindow := fun (P : (X → ℝ) → X → ℝ) (u A : X → ℝ) (g G : F) (t : ℝ) =>
    P u =ᵐ[volume.restrict (Later t)] u ∧
    (∃ β C r, 0 < β ∧ 0 < C ∧ 0 < r ∧ r^2 ≤ t ∧
      Hol (Slab t 1) (P u) β C ∧ Mor (Slab t 1) g β C r) ∧
    (LH Y A → (∀ i, LH Y (G · i)) →
      (fun p i => P (g · i) p) =ᵐ[volume.restrict (Later t)] g ∧
      (∀ i, LH (Later t) (P (g · i))) ∧ (ContinuousOn u Y → Lip (Later t) u))
  obtain ⟨P,hrec,h⟩ := during hΩ h4
  refine ⟨P,hrec,?_⟩
  intro u A g G hm hp hl
  have step : ∀ t ∈ Ioo (0:ℝ) 1, OnWindow P u A g G t := h u A g G hm hp hl
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply ae_exhaust zero_lt_one
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    exact (step t ht).1
  · intro S hS hs
    obtain ⟨t,ht,hd⟩ := compact_late hS hs
    obtain ⟨β,C,r,hβ,hC,_,_,hh,_⟩ := (step t ht).2.1
    have w : S ⊆ Slab t 1 := hd.trans (prod_mono subset_closure Ioo_subset_Icc_self)
    exact ⟨β,C,hβ,hC,fun _ hy _ hz => hh _ (w hy) _ (w hz)⟩
  · intro t ht
    obtain ⟨_,_,_,hβ,_,_,_,hh,_⟩ := (step t ht).2.1
    exact continuous_holder hβ hh
  · intro t ht
    obtain ⟨β,C,r,hβ,hC,hr,h₁,_,hh⟩ := (step t ht).2.1
    exact ⟨β,C,r,hβ,hC,hr,h₁,hh⟩
  intro hA hG
  refine ⟨?_,?_,?_⟩
  · apply ae_exhaust zero_lt_one
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    exact ((step t ht).2.2 hA hG).1
  · intro i S hS hs
    obtain ⟨t,ht,hd⟩ := compact_late hS hs
    exact ((step t ht).2.2 hA hG).2.1 i S hS hd
  intro hc S hS hs
  obtain ⟨t,ht,hd⟩ := compact_late hS hs
  exact ((step t ht).2.2 hA hG).2.2 hc S hS hd

set_option maxHeartbeats 1000000 in
lemma reg_bin {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let F := X → Fin (N+1) → ℝ
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    let LH := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ Hol K u α C
    let Lip := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ C : ℝ, 0 < C ∧ Hol K u 1 C
    let Reg := fun (u : X → ℝ) (g : F) =>
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab t 1)) ∧
      Lip Y u ∧ (∀ k, LH Y (fun p => g p k)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) u g)
    ∀ {u v : X → ℝ} {g d : F}, Reg u g → Reg v d →
    Reg (u+v) (g+d) ∧ Reg (u-v) (g-d) := by
  intro X Y F Graph Slab Later Dist Hol LH Lip Reg u v g d hu hv
  obtain ⟨_,plus,minus,_,_,lip_add,lip_sub⟩ := holder_ops Y
  have gra (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      Graph (Later t) (u+v) (g+d) ∧ Graph (Later t) (u-v) (g-d) :=
    graph_bin (hΩ.2.2.1.prod (Metric.isBounded_Ioo _ _))
      (hu.2.2.2 t ht) (hv.2.2.2 t ht)
  exact ⟨⟨fun t ht => (hu.1 t ht).add (hv.1 t ht),lip_add hu.2.1 hv.2.1,
    fun i => plus (hu.2.2.1 i) (hv.2.2.1 i),fun t ht => (gra t ht).1⟩,
    ⟨fun t ht => (hu.1 t ht).sub (hv.1 t ht),lip_sub hu.2.1 hv.2.1,
    fun i => minus (hu.2.2.1 i) (hv.2.2.1 i),fun t ht => (gra t ht).2⟩⟩

set_option maxHeartbeats 1000000 in
lemma pm_bin {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let F := X → Fin (N+1) → ℝ
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Cyl := fun (z : X) (r : ℝ) => (Ω ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    let Mor := fun (K : Set X) (g : F) (α A R : ℝ) => ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ p in Cyl z r, ∑ i, (g p i)^2) ≤ A*r^((N+1:ℝ)+2*α)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    let LH := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ Hol K u α C
    let Lip := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ C : ℝ, 0 < C ∧ Hol K u 1 C
    let Reg := fun (u : X → ℝ) (g : F) =>
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab t 1)) ∧
      Lip Y u ∧ (∀ k, LH Y (fun p => g p k)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) u g)
    let PM := fun g : F => ∀ t ∈ Ioo (0:ℝ) 1, ∃ α A R : ℝ,
      0 < α ∧ 0 < A ∧ 0 < R ∧ R^2 ≤ t ∧ Mor (Slab t 1) g α A R
    ∀ {u v : X → ℝ} {g d : F}, Reg u g → Reg v d → PM g → PM d →
      PM (g+d) ∧ PM (g-d) := by
  intro X Y F Graph Cyl Mor Slab Later Dist Hol LH Lip Reg PM u v g d hu hv hm hn
  obtain ⟨_,_,sub,_⟩ := morrey_ops hΩ.1
  have hneg : PM (-d) := by
    intro t ht
    obtain ⟨α,K,R,hα,hK,hR,hr,hh⟩ := hn t ht
    refine ⟨α,K,R,hα,hK,hR,hr,?_⟩
    intro z hz r hr hr'
    change (∫ p in Cyl z r, ∑ i, (-d p i)^2) ≤ _
    simpa only [neg_sq] using hh z hz r hr hr'
  have hg := fun t ht => (hu.2.2.2 t ht).2.1
  have hd := fun t ht => (hv.2.2.2 t ht).2.1
  refine ⟨?_,sub hg hd hm hn⟩
  have hh : PM (g-(-d)) := sub hg (fun t ht i => (hd t ht i).neg) hm hneg
  simpa only [sub_neg_eq_add] using hh

set_option maxHeartbeats 600000 in
lemma smooth_lip {N : ℕ} (Ω : Set (E (N+1))) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    let Lip := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ C : ℝ, 0 < C ∧ Hol K u 1 C
    ∀ {u : X → ℝ}, ContDiff ℝ 1 u → Lip Y u := by
  intro X Y Dist Hol Lip u hu S hS hs
  obtain ⟨R,hr⟩ := hS.isBounded.subset_closedBall 0
  obtain ⟨M,hm⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn
    (hu.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max M 1,lt_max_of_lt_right zero_lt_one,?_⟩
  intro p hp q hq
  have h := (convex_closedBall (0 : X) R).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hu.differentiable one_ne_zero x) hm (hr hq) (hr hp)
  rw [Real.norm_eq_abs, ← dist_eq_norm] at h
  rw [Real.rpow_one]
  have ht : |p.2-q.2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(hs hp).2.1,(hs hp).2.2,(hs hq).2.1,(hs hq).2.2]
  refine h.trans (mul_le_mul (le_max_left _ _) ?_ dist_nonneg
    (le_max_of_le_right zero_le_one))
  rw [Prod.dist_eq,Real.dist_eq]
  refine max_le (le_add_of_nonneg_right (Real.sqrt_nonneg _)) ?_
  have hh : |p.2-q.2| ≤ Real.sqrt |p.2-q.2| := by
    have hsq := Real.sq_sqrt (abs_nonneg (p.2-q.2))
    have hnn := Real.sqrt_nonneg (|p.2-q.2|)
    nlinarith [abs_nonneg (p.2-q.2)]
  exact hh.trans (le_add_of_nonneg_left dist_nonneg)

set_option maxHeartbeats 600000 in
lemma cyl_size {N : ℕ} (Ω : Set (E (N+1))) :
    let X := E (N+1) × ℝ
    let Cyl := fun (z : X) (r : ℝ) => (Ω ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    ∀ (z : X) {r : ℝ}, 0 < r →
      volume.real (Cyl z r) ≤ volume.real (ball (0 : E (N+1)) 1) * r^(N+1+2) := by
  intro X Cyl z r hr
  have hp : volume.real (Ω ∩ ball z.1 r) ≤ volume.real (ball z.1 r) :=
    measureReal_mono inter_subset_right isBounded_ball.measure_lt_top.ne
  have hv : volume.real (ball z.1 r) = r^(N+1) * volume.real (ball (0 : E (N+1)) 1) := by
    rw [measureReal_def, Measure.addHaar_ball _ _ hr.le, ENNReal.toReal_mul,
      finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofReal (by positivity)]
    rfl
  have h : volume.real (Cyl z r) =
      volume.real (Ω ∩ ball z.1 r) * volume.real (Ioo (z.2-r^2) z.2) := by
    change ((volume.prod volume) ((Ω ∩ ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2)).toReal = _
    rw [Measure.prod_prod,ENNReal.toReal_mul]
    rfl
  rw [h,Real.volume_real_Ioo,sub_sub_cancel,max_eq_left (sq_nonneg _),pow_add,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (hp.trans_eq ?_) (sq_nonneg r)
  rw [hv,mul_comm]

set_option maxHeartbeats 1200000 in
lemma smooth_pm {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let F := X → Fin (N+1) → ℝ
    let Cyl := fun (z : X) (r : ℝ) => (Ω ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    let Mor := fun (K : Set X) (g : F) (α A R : ℝ) => ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ p in Cyl z r, ∑ i, (g p i)^2) ≤ A*r^((N+1:ℝ)+2*α)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let PM := fun g : F => ∀ t ∈ Ioo (0:ℝ) 1, ∃ α A R : ℝ,
      0 < α ∧ 0 < A ∧ 0 < R ∧ R^2 ≤ t ∧ Mor (Slab t 1) g α A R
    ∀ {φ : X → ℝ}, ContDiff ℝ 1 φ → PM (partialX φ) := by
  intro X F Cyl Mor Slab PM φ hφ
  let v (p : X) := ∑ i, partialX φ p i ^ 2
  have hc : Continuous v := continuous_finsetSum _ (fun i _ => (dx_cont hφ i).pow 2)
  have hb := hΩ.2.2.1.prod (Metric.isBounded_Ioo (0:ℝ) 1)
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  let V := volume.real (ball (0 : E (N+1)) 1)
  have hV : 0 < V :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' isBounded_ball.measure_lt_top.ne
  intro t ht
  have ht2 : t^2 ≤ t := by nlinarith [ht.1,ht.2]
  refine ⟨1,(|C|+1)*V,t,zero_lt_one,by positivity,ht.1,ht2,?_⟩
  intro z hz r hr hr'
  have hw : Cyl z r ⊆ spaceTime Ω 1 := by
    intro p hp
    exact ⟨hp.1.1,by linarith [hz.2.1,hp.2.1,pow_le_pow_left₀ hr.le hr' 2],
      hp.2.2.trans_le hz.2.2⟩
  have hi : IntegrableOn (fun _ => |C|+1) (Cyl z r) volume :=
    integrableOn_const (hb.subset hw).measure_lt_top.ne
  have m : MeasurableSet (Cyl z r) :=
    (hΩ.1.inter isOpen_ball).measurableSet.prod measurableSet_Ioo
  refine le_trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hi ?_) ?_
  · filter_upwards [ae_restrict_mem (μ := volume) m] with p hp
    exact (le_abs_self (v p)).trans ((show |v p| ≤ C by
      simpa only [Real.norm_eq_abs] using hC p (subset_closure (hw hp))).trans
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))
  · rw [setIntegral_const,smul_eq_mul]
    have he : r^((N+1:ℝ)+2*1) = r^(N+1+2) := by
      rw [← Real.rpow_natCast r (N+1+2)]
      push_cast
      rw [mul_one]
    rw [he,mul_assoc,mul_comm (volume.real (Cyl z r))]
    exact mul_le_mul_of_nonneg_left (cyl_size Ω z hr) (by positivity)

set_option maxHeartbeats 1000000 in
lemma regular_add {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let _μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let _Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Cyl := fun (z : X) (r : ℝ) => (Ω ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    let Mor := fun (K : Set X) (g : F) (α A R : ℝ) => ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ p in Cyl z r, ∑ i, (g p i)^2) ≤ A*r^((N+1:ℝ)+2*α)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    let LH := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ Hol K u α C
    let Lip := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ C : ℝ, 0 < C ∧ Hol K u 1 C
    let Reg := fun (u : X → ℝ) (g : F) =>
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab t 1)) ∧
      Lip Y u ∧ (∀ k, LH Y (fun p => g p k)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) u g)
    let PM := fun g : F => ∀ t ∈ Ioo (0:ℝ) 1, ∃ α A R : ℝ,
      0 < α ∧ 0 < A ∧ 0 < R ∧ R^2 ≤ t ∧ Mor (Slab t 1) g α A R
    let _Margin := fun s d : X → ℝ => ∀ t ∈ Ioo (0:ℝ) 1, ∃ δ C : ℝ, 0 < δ ∧
       ∀ y ∈ Slab t 1, |d y| + δ ≤ s y ∧ s y ≤ C
    ∀ {u φ : X → ℝ} {g : F}, Reg u g → PM g → ContDiff ℝ 2 φ →
      Reg (u+φ) (g+partialX φ) ∧ PM (g+partialX φ) := by
  intro X Y μ F Evol Graph Cyl Mor Slab Later Dist Hol LH Lip Reg PM Margin u φ g hu hm hφ
  have h₁ : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hs : Reg φ (partialX φ) := by
    refine ⟨fun _ _ => hφ.continuous.continuousOn,smooth_lip Ω h₁,?_,?_⟩
    · intro i
      obtain ⟨_,_,_,_,ofLip,_,_⟩ := holder_ops Y
      have hd : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
      exact ofLip (smooth_lip Ω (hd.clm_apply
        (contDiff_const (c := ((EuclideanSpace.single i 1,0) : X)))))
    intro t ht
    have hb := hΩ.2.2.1.prod (Metric.isBounded_Ioo t 1)
    exact ⟨mem_cont hb h₁.continuous,fun i => mem_cont hb (dx_cont h₁ i),
      fun _ => φ,fun _ => h₁,by simp,by simp⟩
  exact ⟨(reg_bin hΩ hu hs).1,(pm_bin hΩ hu hs hm (smooth_pm hΩ h₁)).1⟩

end HolderTools
open HolderTools

set_option maxHeartbeats 6000000 in
lemma regular_diagonal {N : ℕ} {Ω : Set (E (N+1))}
    (hΩ : IsBoundedLipschitzDomain Ω) (h4 : H4) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Cyl := fun (z : X) (r : ℝ) => (Ω ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    let Mor := fun (K : Set X) (g : F) (α A R : ℝ) => ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ p in Cyl z r, ∑ i, (g p i)^2) ≤ A*r^((N+1:ℝ)+2*α)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    let LH := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ Hol K u α C
    let Lip := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ C : ℝ, 0 < C ∧ Hol K u 1 C
    let Reg := fun (u : X → ℝ) (g : F) =>
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab t 1)) ∧
      Lip Y u ∧ (∀ k, LH Y (fun p => g p k)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) u g)
    let PM := fun g : F => ∀ t ∈ Ioo (0:ℝ) 1, ∃ α A R : ℝ,
      0 < α ∧ 0 < A ∧ 0 < R ∧ R^2 ≤ t ∧ Mor (Slab t 1) g α A R
    let Margin := fun s d : X → ℝ => ∀ t ∈ Ioo (0:ℝ) 1, ∃ δ C : ℝ, 0 < δ ∧
       ∀ y ∈ Slab t 1, |d y| + δ ≤ s y ∧ s y ≤ C
    ∀ (u : Bool → X → ℝ) (g : Bool → F),
    (∀ i, ∀ t ∈ Ioo (0:ℝ) 1, ∃ δ C : ℝ, 0 < δ ∧
      ∀ᵐ y ∂volume.restrict (Later t), δ ≤ u i y ∧ u i y ≤ C) →
    (∀ i, ∀ t ∈ Ioo (0:ℝ) 1, Graph (spaceTime Ω (1-t))
      (fun y => u i (y+(0,t))) (fun y => g i (y+(0,t)))) →
    (∀ i, ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      Evol (1-t) (fun x => u i (x,t)) (fun y => u i (y+(0,t)))
        (fun y k => (1+u (!i) (y+(0,t)))*g i (y+(0,t)) k)) →
    ∃ (x : Bool → X → ℝ) (h : Bool → F),
      (∀ i, x i =ᵐ[μ] u i ∧ h i =ᵐ[μ] g i) ∧
      Reg (x false + x true) (h false + h true) ∧
      Reg (x false - x true) (h false - h true) ∧
      PM (h false - h true) ∧ Margin (x false + x true) (x false - x true) ∧
      (∀ i, ContinuousOn (x i) Y ∧ ContinuousOn (h i) Y) := by
  intro X Y μ F Evol Graph Cyl Mor Slab Later Dist Hol LH Lip Reg PM Margin u g bounds graph evol
  let OnAll := fun (P : (X → ℝ) → X → ℝ) (u A : X → ℝ) (g G : F) =>
    P u =ᵐ[μ] u ∧ LH Y (P u) ∧ (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn (P u) (Slab t 1)) ∧
    PM g ∧ (LH Y A → (∀ i, LH Y (G · i)) →
      (fun p i => P (g · i) p) =ᵐ[μ] g ∧ (∀ i, LH Y (P (g · i))) ∧
      (ContinuousOn u Y → Lip Y u))
  obtain ⟨P,_,main⟩ := transfer hΩ h4
  obtain ⟨zeroPM,congrPM,_,_⟩ := morrey_ops hΩ.1
  obtain ⟨const,plus,_,_,_,_,_⟩ := holder_ops Y
  have gr (i : Bool) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : Graph (Later t) (u i) (g i) := by
    have hh := shift_graph (holder_shift_back Ω t 1) (graph i t ht)
    simpa only [X,add_assoc,Prod.mk_add_mk,neg_add_cancel,Prod.mk_zero_zero,add_zero] using hh
  have eq {Z : Type} {v w : X → Z} (h : v =ᵐ[μ] w) {t} (ht : t ∈ Ioo (0:ℝ) 1) :
      v =ᵐ[volume.restrict (Later t)] w :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono Subset.rfl (Ioo_subset_Ioo_left ht.1.le)) h
  have run (v : Bool → X → ℝ) (he : ∀ i, v i =ᵐ[μ] u i) (i : Bool) :
      OnAll P (v i) (fun p => 1+v (!i) p) (g i) (fun _ _ => 0) := by
    refine main (v i) (fun p => 1+v (!i) p) (g i) (fun _ _ => 0) zeroPM ?_ ?_
    · intro t ht
      have gg (j : Bool) : Graph (Later t) (v j) (g j) :=
        graph_congr (gr j t ht) (eq (he j) ht).symm EventuallyEq.rfl
      obtain ⟨δ,C,hδ,hb⟩ := bounds (!i) t ht
      refine ⟨gg i,fun _ => MemLp.zero, aestronglyMeasurable_const.add (gg (!i)).1.1,1+C,?_⟩
      filter_upwards [hb,eq (he (!i)) ht] with p hp hq
      rw [hq]
      exact ⟨by linarith [hp.1],by linarith [hp.2]⟩
    filter_upwards [evol i,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht ht'
    have aux (j : Bool) : (fun p => u j (p+(0,t))) =ᵐ[volume.restrict (spaceTime Ω (1-t))]
        (fun p => v j (p+(0,t))) := shift_ae_iff.mpr (eq (he j) ht').symm
    refine ⟨fun x => u i (x,t),?_⟩
    intro φ hφ hf
    have h₁ : (fun p => u i (p+(0,t))*partialT φ p) =ᵐ[volume.restrict (spaceTime Ω (1-t))]
        (fun p => v i (p+(0,t))*partialT φ p) :=
      (aux i).mono fun p hp => by simp only [hp]
    rw [← integral_congr_ae h₁,ht φ hφ hf]
    congr 1
    exact integral_congr_ae ((aux (!i)).mono fun p hp => by simp only [hp,add_zero])
  let x := fun i => P (u i)
  let h := fun (i : Bool) p k => P (g i · k) p
  have rough := run u (fun _ => EventuallyEq.rfl)
  have xe : ∀ i, x i =ᵐ[μ] u i := fun i => (rough i).1
  have xh : ∀ i, LH Y (x i) := fun i => (rough i).2.1
  have xc : ∀ i, ContinuousOn (x i) Y :=
    fun i => continuous_local (hΩ.1.prod isOpen_Ioo) (xh i)
  have data (i : Bool) : h i =ᵐ[μ] g i ∧ Reg (x i) (h i) ∧ PM (h i) := by
    have ha : LH Y (fun p => 1+x (!i) p) := plus (const 1) (xh (!i))
    obtain ⟨he,hg,hl⟩ := (run x xe i).2.2.2.2 ha (fun _ => const 0)
    have he' : h i =ᵐ[μ] g i := he
    refine ⟨he',⟨(rough i).2.2.1,hl (xc i),hg,?_⟩,
      congrPM (rough i).2.2.2.1 he'.symm⟩
    intro t ht
    exact graph_congr (gr i t ht) (eq (xe i) ht).symm (eq he' ht).symm
  obtain ⟨add,sub⟩ := reg_bin hΩ (data false).2.1 (data true).2.1
  have diff := (pm_bin hΩ (data false).2.1 (data true).2.1 (data false).2.2 (data true).2.2).2
  refine ⟨x,h,fun i => ⟨xe i,(data i).1⟩,add,sub,diff,?_,?_⟩
  · intro t ht
    have bb (i : Bool) : ∃ δ C : ℝ, 0 < δ ∧ ∀ p ∈ Slab t 1, δ ≤ x i p ∧ x i p ≤ C := by
      obtain ⟨δ,C,hδ,hb⟩ := bounds i t ht
      refine ⟨δ,C,hδ,slab_bounds ((data i).2.1.1 t ht) hΩ.1 ht ?_⟩
      filter_upwards [eq (xe i) ht,hb] with p hp hq
      rwa [hp]
    obtain ⟨δ,C,hδ,hf⟩ := bb false
    obtain ⟨η,D,hη,hg⟩ := bb true
    refine ⟨min δ η,C+D,lt_min hδ hη,?_⟩
    intro p hp
    simp only [Pi.add_apply,Pi.sub_apply]
    refine ⟨?_,add_le_add (hf p hp).2 (hg p hp).2⟩
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith [(hf p hp).1,(hg p hp).1,min_le_left δ η,min_le_right δ η]
  · intro i
    exact ⟨xc i,continuousOn_pi.mpr fun k =>
      continuous_local (hΩ.1.prod isOpen_Ioo) ((data i).2.1.2.2.1 k)⟩

set_option maxHeartbeats 4500000 in
lemma regular_sum {N : ℕ} {Ω : Set (E (N+1))}
    (hΩ : IsBoundedLipschitzDomain Ω) (h4 : H4) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Cyl := fun (z : X) (r : ℝ) => (Ω ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    let Mor := fun (K : Set X) (g : F) (α A R : ℝ) => ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ p in Cyl z r, ∑ i, (g p i)^2) ≤ A*r^((N+1:ℝ)+2*α)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    let LH := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ Hol K u α C
    let Lip := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ C : ℝ, 0 < C ∧ Hol K u 1 C
    let Reg := fun (u : X → ℝ) (g : F) =>
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab t 1)) ∧
      Lip Y u ∧ (∀ k, LH Y (fun p => g p k)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) u g)
    let PM := fun g : F => ∀ t ∈ Ioo (0:ℝ) 1, ∃ α A R : ℝ,
      0 < α ∧ 0 < A ∧ 0 < R ∧ R^2 ≤ t ∧ Mor (Slab t 1) g α A R
    let Margin := fun s d : X → ℝ => ∀ t ∈ Ioo (0:ℝ) 1, ∃ δ C : ℝ, 0 < δ ∧
       ∀ y ∈ Slab t 1, |d y| + δ ≤ s y ∧ s y ≤ C
    ∀ (u e : X → ℝ) (g c : F), Margin u e →
    (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab t 1)) →
    (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) u g) →
    Reg e c → PM c →
    (∀ t ∈ Ioo (0:ℝ) 1,
      Evol (1-t) (fun x => u (x,t)) (fun y => u (y+(0,t)))
        (fun y i => (1+u (y+(0,t))/2)*g (y+(0,t)) i-e (y+(0,t))*c (y+(0,t)) i/2)) →
    ∃ v : F, v =ᵐ[μ] g ∧ Reg u v := by
  intro X Y μ F Evol Graph Cyl Mor Slab Later Dist Hol LH Lip Reg PM Margin u e g c hgap hc hg he hm hlaw
  let OnAll := fun (P : (X → ℝ) → X → ℝ) (u A : X → ℝ) (g G : F) =>
    P u =ᵐ[μ] u ∧ LH Y (P u) ∧ (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn (P u) (Slab t 1)) ∧
    PM g ∧ (LH Y A → (∀ i, LH Y (G · i)) →
      (fun p i => P (g · i) p) =ᵐ[μ] g ∧ (∀ i, LH Y (P (g · i))) ∧
      (ContinuousOn u Y → Lip Y u))
  obtain ⟨P,hrec,main⟩ := transfer hΩ h4
  obtain ⟨_,_,_,force⟩ := morrey_ops hΩ.1
  obtain ⟨hpm,hmem⟩ := force hgap he.2.2.2 hm
  obtain ⟨const,plus,minus,times,ofLip,_,_⟩ := holder_ops Y
  let A := fun p => 1+u p/2
  let G := fun p i => -(e p*c p i/2)
  have hu : OnAll P u A g G := by
    refine main u A g G hpm ?_ ?_
    · intro t ht
      obtain ⟨δ,C,hδ,hh⟩ := hgap t ht
      refine ⟨hg t ht,hmem t ht,
        aestronglyMeasurable_const.add ((hg t ht).1.1.div₀ aestronglyMeasurable_const),1+C/2,?_⟩
      filter_upwards [ae_restrict_mem (μ := volume) (hΩ.1.measurableSet.prod measurableSet_Ioo)]
        with p hp
      obtain ⟨h₁,h₂⟩ := hh p ⟨subset_closure hp.1,hp.2.1.le,hp.2.2.le⟩
      unfold A
      exact ⟨by linarith [abs_nonneg (e p)],by linarith⟩
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    refine ⟨fun x => u (x,t),?_⟩
    simpa only [A,G,Evol,sub_eq_add_neg] using hlaw t ht
  have eq := hrec hc
  have huL : LH Y u := by
    intro S hS hs
    obtain ⟨α,C,hα,hC,hh⟩ := hu.2.1 S hS hs
    refine ⟨α,C,hα,hC,?_⟩
    intro p hp q hq
    rw [← eq (hs hp),← eq (hs hq)]
    exact hh p hp q hq
  have hA : LH Y A := by
    simpa only [A,div_eq_mul_inv] using plus (const 1) (times huL (const (2:ℝ)⁻¹))
  have hG (i : Fin (N+1)) : LH Y (G · i) := by
    simpa only [G,zero_sub,div_eq_mul_inv] using
      minus (const 0) (times (times (ofLip he.2.1) (he.2.2.1 i)) (const (2:ℝ)⁻¹))
  obtain ⟨h₁,h₂,h₃⟩ := hu.2.2.2.2 hA hG
  refine ⟨fun p i => P (g · i) p,h₁,hc,h₃ (continuous_local (hΩ.1.prod isOpen_Ioo) huL),h₂,?_⟩
  intro t ht
  have hs : Later t ⊆ Y := prod_mono Subset.rfl (Ioo_subset_Ioo_left ht.1.le)
  exact graph_congr (hg t ht) EventuallyEq.rfl (ae_restrict_of_ae_restrict_of_subset hs h₁.symm)

end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Choose common bounds before fixing the oscillation scale.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

open scoped ContDiff
lemma relax_pulse {N : ℕ}  :
    let X := E (N+1) × ℝ
    let F := X → Fin (N+1) → ℝ
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let div := fun (a : F) (p : X) => ∑ i, partialX (fun y => a y i) p i
    let vel := fun (a : F) (p : X) (i : Fin (N+1)) => partialT (fun y => a y i) p
    let psi := fun (f : ℝ → F) (k : ℝ) (y : X) => k + div (f k) y
    let Pulse := fun (s d : X → ℝ) (g b : F) (K : Set X) (C δ r : ℝ)
        (A : F) (f : ℝ → F) (B : ℝ) (W : Set X) =>
      W ⊆ K ∧ MeasurableSet W ∧ 1 ≤ B ∧ B^(2*(N+3))*volume.real W ≤ r ∧
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ (Function.uncurry f) ∧
      (∀ y ∉ K, A y = 0 ∧ ∀ k, f k y = 0) ∧
      (∀ y k, |deriv (psi f · y) k-1| ≤ 1/2) ∧
      (∀ y ∈ K, y ∉ W → |psi f 0 y|+|div A y| ≤ r) ∧
      (∀ y ∈ K, ∀ k, |k| ≤ δ →
        let u := s y + psi f k y
        let e := d y + div A y
        |e|+δ ≤ u ∧ u ≤ C ∧ ∀ i,
        |vel (f k) y i + S s d g b y i -
          M u e (g y i+partialX (psi f k) y i) (b y i+partialX (div A) y i)| ≤
            C*(|k|+r+W.indicator (fun _ => B) y))
    let Deform := fun (f : ℝ → F) (K : Set X) (C δ r : ℝ) =>
      ∀ z : X → ℝ, ∀ m, Measurable z → (∀ y, |z y| ≤ m) → m ≤ δ → ∀ i,
        (∫ y in K, |partialX (psi f (z y)) y i-partialX (psi f 0) y i|) ≤ C*(m+r)
    ∀ {s d : X → ℝ} {g b : F} {K : Set X} {C D δ ρ r : ℝ}
      {A : F} {f : ℝ → F} {B : ℝ} {W : Set X},
    Pulse s d g b K C δ r A f B W → Deform f K C δ r → 0 < r → C ≤ D → ρ ≤ δ →
    Pulse s d g b K D ρ r A f B W ∧ Deform f K D ρ r := by
  intro X F M S div vel psi Pulse Deform s d g b K C D δ ρ r A f B W hp he hr hC hd
  obtain ⟨hW,hm,hB,h₀,ha,hf,hz,hs,h₁,h₂⟩ := hp
  refine ⟨⟨hW,hm,hB,h₀,ha,hf,hz,hs,h₁,?_⟩,?_⟩
  · intro y hy k hk
    obtain ⟨h₃,h₄,h₅⟩ := h₂ y hy k (hk.trans hd)
    refine ⟨(add_le_add le_rfl hd).trans h₃,h₄.trans hC,fun i => (h₅ i).trans ?_⟩
    have hw : 0 ≤ W.indicator (fun _ => B) y :=
      Set.indicator_nonneg (fun _ _ => zero_le_one.trans hB) y
    exact mul_le_mul_of_nonneg_right hC (add_nonneg (add_nonneg (abs_nonneg k) hr.le) hw)
  · intro z m hz' hm' hmd i
    exact (he z m hz' hm' (hmd.trans hd) i).trans
      (mul_le_mul_of_nonneg_right hC (add_nonneg ((abs_nonneg _).trans (hm' 0)) hr.le))

set_option maxHeartbeats 700000 in
lemma prepared_pulse {N : ℕ} {Ω : Set (E (N+1))}  :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let V := X → E (N+1)
    let ct := fun (s d : X → ℝ) (i : Bool) (p : X) =>
      if i then (s p-d p)/2 else (s p+d p)/2
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let div := fun (a : F) (p : X) => ∑ i, partialX (fun y => a y i) p i
    let vel := fun (a : F) (p : X) (i : Fin (N+1)) => partialT (fun y => a y i) p
    let psi := fun (f : ℝ → F) (k : ℝ) (y : X) => k + div (f k) y
    let Pulse := fun (s d : X → ℝ) (g b : F) (K : Set X) (C δ r : ℝ)
        (A : F) (f : ℝ → F) (B : ℝ) (W : Set X) =>
      W ⊆ K ∧ MeasurableSet W ∧ 1 ≤ B ∧ B^(2*(N+3))*volume.real W ≤ r ∧
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ (Function.uncurry f) ∧
      (∀ y ∉ K, A y = 0 ∧ ∀ k, f k y = 0) ∧
      (∀ y k, |deriv (psi f · y) k-1| ≤ 1/2) ∧
      (∀ y ∈ K, y ∉ W → |psi f 0 y|+|div A y| ≤ r) ∧
      (∀ y ∈ K, ∀ k, |k| ≤ δ →
        let u := s y + psi f k y
        let e := d y + div A y
        |e|+δ ≤ u ∧ u ≤ C ∧ ∀ i,
        |vel (f k) y i + S s d g b y i -
          M u e (g y i+partialX (psi f k) y i) (b y i+partialX (div A) y i)| ≤
            C*(|k|+r+W.indicator (fun _ => B) y))
    let D := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (-s p) (-d p) (b p k) (g p k)
    let R := fun (s d g b : ℝ) => ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
    let Cost := fun (s d : X → ℝ) (g b : F) (k : Fin (N+1)) (p : X) =>
      R (s p) (d p) (g p k) (b p k)
    let J := fun (s l : ℝ) => (1+1/s)*l
    let En := fun z : ℝ => |z*Real.log z|
    let Ent := fun (u : X → ℝ) (L : ℝ) => ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      IntegrableOn (fun x => u (x,t) * Real.log (u (x,t))) Ω ∧ (∫ x in Ω, En (u (x,t))) ≤ L
    let B := fun (s d l : ℝ) => min 1 (max 0 (20*|d/s-1/2|-1))*J s l
    let Pot := fun (s : X → ℝ) (q : V) => ∫ p in Y, J (s p) ‖q p‖
    let Raw := fun q : V => ∫ p in Y, ‖q p‖
    let Far := fun (s d : X → ℝ) (q : V) => ∫ p in Y, B (s p) (d p) ‖q p‖
    let Price := fun (s d : X → ℝ) (g b : F) (q : V) (u e : X → ℝ) (v c : F) (p : V)
      (l : Bool) (ε : ℝ) =>
      Pot u p ≤ Pot s q + ε - (if l then 0 else 10^(-16:ℤ)*(Raw q-Far s d q)) ∧
      (l = true → |Raw p - Raw q| + Far u e p ≤ ε) ∧
      ∀ k, (∫ y in Y, ‖Cost u e v c k y - Cost s d g b k y‖) ≤ ε + if l then 0 else 64*Raw q
    let Pay := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      (∀ k, Integrable (Cost s d g b k) μ) ∧ Integrable q μ ∧
      Integrable (fun p => J (s p) ‖q p‖) μ ∧ (∀ i, Ent (ct s d i) L)
    let Deform := fun (f : ℝ → F) (K : Set X) (C δ r : ℝ) =>
      ∀ z : X → ℝ, ∀ m, Measurable z → (∀ y, |z y| ≤ m) → m ≤ δ → ∀ i,
        (∫ y in K, |partialX (psi f (z y)) y i-partialX (psi f 0) y i|) ≤ C*(m+r)
    let move := fun (s d : X → ℝ) (g b : F) (q : V) (A : F) (u e : X → ℝ) (v c : F) (y : X) =>
      WithLp.toLp 2 (fun i => q y i + vel A y i + D s d g b y i - D u e v c y i)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Margin := fun s d : X → ℝ => ∀ t ∈ Ioo (0:ℝ) 1, ∃ δ C : ℝ, 0 < δ ∧
       ∀ y ∈ Slab t 1, |d y| + δ ≤ s y ∧ s y ≤ C
    let MarginAt := fun (s d : X → ℝ) (Z : Set X) (δ C : ℝ) => ∀ y ∈ Z, |d y|+δ ≤ s y ∧ s y+δ ≤ C
    let Select := fun (s d : X → ℝ) (g b : F) (q : V) (L ε : ℝ) (l : Bool) =>
      ∃ (K : Set X) (C δ : ℝ), IsCompact K ∧ K ⊆ Y ∧ 0 < δ ∧
      ∀ r : ℝ, 0 < r → ∃ A f B W,
      Pulse s d g b K C δ r A f B W ∧ Deform f K C δ r ∧
      let u := s+psi f 0
      let v := g+partialX (psi f 0)
      let e := d+div A
      let c := b+partialX (div A)
      let p := move s d g b q A u e v c
      Pay u e v c p (L+ε) ∧ Price s d g b q u e v c p l ε
    let Ready := fun (s d : X → ℝ) (g b : F) (q : V) (L ε : ℝ) (l : Bool) =>
      ∃ (t : ℝ) (K : Set X) (C δ : ℝ), t ∈ Ioo (0:ℝ) 1 ∧ IsCompact K ∧ K ⊆ Later t ∧
      1 ≤ C ∧ 0 < δ ∧ MarginAt s d (Later t) δ C ∧
      ∀ r : ℝ, 0 < r → ∃ A f B W,
      Pulse s d g b K C δ r A f B W ∧ Deform f K C δ r ∧
      let u := s+psi f 0
      let v := g+partialX (psi f 0)
      let e := d+div A
      let c := b+partialX (div A)
      let p := move s d g b q A u e v c
      Pay u e v c p (L+ε) ∧ Price s d g b q u e v c p l ε
    ∀ {s d : X → ℝ} {g b : F} {q : V} {L ε : ℝ} {l : Bool},
    Margin s d → Select s d g b q L ε l → Ready s d g b q L ε l := by
  intro X Y μ F V ct M S div vel psi Pulse D R Cost J En Ent B Pot Raw Far Price Pay Deform move Slab Later Margin MarginAt Select Ready s d g b q L ε l hm h
  obtain ⟨K,C,δ,hK,hsub,hδ,hh⟩ := h
  have he : ∃ t ∈ Ioo (0:ℝ) 1, K ⊆ Later t := by
    by_cases hn : K.Nonempty
    · obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hn continuous_snd.continuousOn
      have ht := (hsub hp).2
      have hlt := half_lt_self ht.1
      refine ⟨p.2/2,⟨half_pos ht.1,hlt.trans ht.2⟩,?_⟩
      exact fun y hy => ⟨(hsub hy).1,hlt.trans_le (hmin hy),(hsub hy).2.2⟩
    · exact ⟨1/2,by constructor <;> norm_num,fun y hy => (hn ⟨y,hy⟩).elim⟩
  obtain ⟨t,ht,hs⟩ := he
  obtain ⟨d₀,c₀,hd₀,h₀⟩ := hm t ht
  let ρ := min δ d₀
  let M₀ := max 1 (max C (c₀+ρ))
  refine ⟨t,K,M₀,ρ,ht,hK,hs,le_max_left _ _,lt_min hδ hd₀,?_,?_⟩
  · intro y hy
    obtain ⟨h₁,h₂⟩ := h₀ y ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
    exact ⟨(add_le_add le_rfl (min_le_right _ _)).trans h₁,
      (add_le_add h₂ le_rfl).trans ((le_max_right C _).trans (le_max_right _ _))⟩
  · intro r hr
    obtain ⟨A,f,B,W,hp,he,hv⟩ := hh r hr
    have hk : C ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨hp',he'⟩ := relax_pulse hp he hr hk (min_le_left δ d₀)
    exact ⟨A,f,B,W,hp',he',hv⟩

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Use H1 on a regular state.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

open scoped ContDiff
lemma slab_cont {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    ∀ {u : X → ℝ}, (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab t 1)) → ContinuousOn u Y := by
  intro X Y Slab u h y hy
  have ht : y.2/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos hy.2.1,(half_lt_self hy.2.1).trans hy.2.2⟩
  have hh : Slab (y.2/2) 1 ∈ 𝓝 y := by
    have hv : Ω ×ˢ Ioo (y.2/2) 1 ∈ 𝓝 y :=
      (hΩ.1.prod isOpen_Ioo).mem_nhds ⟨hy.1,half_lt_self hy.2.1,hy.2.2⟩
    exact mem_of_superset hv (prod_mono subset_closure Ioo_subset_Icc_self)
  exact ((h _ ht).continuousAt hh).continuousWithinAt

lemma reg_cont {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let F := X → Fin (N+1) → ℝ
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    let LH := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ Hol K u α C
    let Lip := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ C : ℝ, 0 < C ∧ Hol K u 1 C
    let Reg := fun (u : X → ℝ) (g : F) =>
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab t 1)) ∧
      Lip Y u ∧ (∀ k, LH Y (fun p => g p k)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) u g)
    ∀ {u : X → ℝ} {g : F}, Reg u g → ContinuousOn u Y ∧ ContinuousOn g Y := by
  intro X Y F Graph Slab Later Dist Hol LH Lip Reg u g h
  exact ⟨slab_cont hΩ h.1,continuousOn_pi.mpr fun k =>
    HolderTools.continuous_local (hΩ.1.prod isOpen_Ioo) (h.2.2.1 k)⟩

lemma margin_strict {N : ℕ} {Ω : Set (E (N+1))}  :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Margin := fun s d : X → ℝ => ∀ t ∈ Ioo (0:ℝ) 1, ∃ δ C : ℝ, 0 < δ ∧
       ∀ y ∈ Slab t 1, |d y| + δ ≤ s y ∧ s y ≤ C
    ∀ {s d : X → ℝ}, Margin s d → ∀ y ∈ Y, |d y| < s y := by
  intro X Y Slab Margin s d h y hy
  obtain ⟨δ,C,hδ,hm⟩ := h y.2 hy.2
  exact (lt_add_of_pos_right _ hδ).trans_le (hm y ⟨subset_closure hy.1,le_rfl,hy.2.2.le⟩).1

set_option maxHeartbeats 710000 in
lemma ready_for_step {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω)
    (h1 : H1) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let V := X → E (N+1)
    let ct := fun (s d : X → ℝ) (i : Bool) (p : X) =>
      if i then (s p-d p)/2 else (s p+d p)/2
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let div := fun (a : F) (p : X) => ∑ i, partialX (fun y => a y i) p i
    let vel := fun (a : F) (p : X) (i : Fin (N+1)) => partialT (fun y => a y i) p
    let psi := fun (f : ℝ → F) (k : ℝ) (y : X) => k + div (f k) y
    let Pulse := fun (s d : X → ℝ) (g b : F) (K : Set X) (C δ r : ℝ)
        (A : F) (f : ℝ → F) (B : ℝ) (W : Set X) =>
      W ⊆ K ∧ MeasurableSet W ∧ 1 ≤ B ∧ B^(2*(N+3))*volume.real W ≤ r ∧
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ (Function.uncurry f) ∧
      (∀ y ∉ K, A y = 0 ∧ ∀ k, f k y = 0) ∧
      (∀ y k, |deriv (psi f · y) k-1| ≤ 1/2) ∧
      (∀ y ∈ K, y ∉ W → |psi f 0 y|+|div A y| ≤ r) ∧
      (∀ y ∈ K, ∀ k, |k| ≤ δ →
        let u := s y + psi f k y
        let e := d y + div A y
        |e|+δ ≤ u ∧ u ≤ C ∧ ∀ i,
        |vel (f k) y i + S s d g b y i -
          M u e (g y i+partialX (psi f k) y i) (b y i+partialX (div A) y i)| ≤
            C*(|k|+r+W.indicator (fun _ => B) y))
    let D := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (-s p) (-d p) (b p k) (g p k)
    let R := fun (s d g b : ℝ) => ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
    let Cost := fun (s d : X → ℝ) (g b : F) (k : Fin (N+1)) (p : X) =>
      R (s p) (d p) (g p k) (b p k)
    let J := fun (s l : ℝ) => (1+1/s)*l
    let En := fun z : ℝ => |z*Real.log z|
    let Ent := fun (u : X → ℝ) (L : ℝ) => ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      IntegrableOn (fun x => u (x,t) * Real.log (u (x,t))) Ω ∧ (∫ x in Ω, En (u (x,t))) ≤ L
    let B := fun (s d l : ℝ) => min 1 (max 0 (20*|d/s-1/2|-1))*J s l
    let Pot := fun (s : X → ℝ) (q : V) => ∫ p in Y, J (s p) ‖q p‖
    let Raw := fun q : V => ∫ p in Y, ‖q p‖
    let Far := fun (s d : X → ℝ) (q : V) => ∫ p in Y, B (s p) (d p) ‖q p‖
    let Price := fun (s d : X → ℝ) (g b : F) (q : V) (u e : X → ℝ) (v c : F) (p : V)
      (l : Bool) (ε : ℝ) =>
      Pot u p ≤ Pot s q + ε - (if l then 0 else 10^(-16:ℤ)*(Raw q-Far s d q)) ∧
      (l = true → |Raw p - Raw q| + Far u e p ≤ ε) ∧
      ∀ k, (∫ y in Y, ‖Cost u e v c k y - Cost s d g b k y‖) ≤ ε + if l then 0 else 64*Raw q
    let Pay := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      (∀ k, Integrable (Cost s d g b k) μ) ∧ Integrable q μ ∧
      Integrable (fun p => J (s p) ‖q p‖) μ ∧ (∀ i, Ent (ct s d i) L)
    let Deform := fun (f : ℝ → F) (K : Set X) (C δ r : ℝ) =>
      ∀ z : X → ℝ, ∀ m, Measurable z → (∀ y, |z y| ≤ m) → m ≤ δ → ∀ i,
        (∫ y in K, |partialX (psi f (z y)) y i-partialX (psi f 0) y i|) ≤ C*(m+r)
    let move := fun (s d : X → ℝ) (g b : F) (q : V) (A : F) (u e : X → ℝ) (v c : F) (y : X) =>
      WithLp.toLp 2 (fun i => q y i + vel A y i + D s d g b y i - D u e v c y i)
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    let LH := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ Hol K u α C
    let Lip := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ C : ℝ, 0 < C ∧ Hol K u 1 C
    let Reg := fun (u : X → ℝ) (g : F) =>
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab t 1)) ∧
      Lip Y u ∧ (∀ k, LH Y (fun p => g p k)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) u g)
    let Margin := fun s d : X → ℝ => ∀ t ∈ Ioo (0:ℝ) 1, ∃ δ C : ℝ, 0 < δ ∧
       ∀ y ∈ Slab t 1, |d y| + δ ≤ s y ∧ s y ≤ C
    let MarginAt := fun (s d : X → ℝ) (Z : Set X) (δ C : ℝ) => ∀ y ∈ Z, |d y|+δ ≤ s y ∧ s y+δ ≤ C
    let Ready := fun (s d : X → ℝ) (g b : F) (q : V) (L ε : ℝ) (l : Bool) =>
      ∃ (t : ℝ) (K : Set X) (C δ : ℝ), t ∈ Ioo (0:ℝ) 1 ∧ IsCompact K ∧ K ⊆ Later t ∧
      1 ≤ C ∧ 0 < δ ∧ MarginAt s d (Later t) δ C ∧
      ∀ r : ℝ, 0 < r → ∃ A f B W,
      Pulse s d g b K C δ r A f B W ∧ Deform f K C δ r ∧
      let u := s+psi f 0
      let v := g+partialX (psi f 0)
      let e := d+div A
      let c := b+partialX (div A)
      let p := move s d g b q A u e v c
      Pay u e v c p (L+ε) ∧ Price s d g b q u e v c p l ε
    ∀ {s d : X → ℝ} {g b : F} {q : V} {L ε : ℝ} {l : Bool},
    Reg s g → Reg d b → Margin s d → ContinuousOn q Y → Pay s d g b q L → 0 < ε →
    Ready s d g b q L ε l := by
  intro X Y μ F V ct M S div vel psi Pulse D R Cost J En Ent B Pot Raw Far Price Pay Deform move Graph Slab Later Dist Hol LH Lip Reg Margin MarginAt Ready s d g b q L ε l hs hd hm hq hp hε
  obtain ⟨hs₁,hg⟩ := reg_cont hΩ hs
  obtain ⟨hd₁,hb⟩ := reg_cont hΩ hd
  refine prepared_pulse (Ω := Ω) hm (select_pulse hΩ h1 s d g b q L
    (margin_strict (Ω := Ω) hm) hs₁ hd₁ hg hb hq ?_ hp ε l hε)
  intro K hk hsub
  obtain ⟨C,_,hc⟩ := hs.2.1 K hk hsub
  obtain ⟨D,_,hd⟩ := hd.2.1 K hk hsub
  refine ⟨C+D,?_⟩
  intro y hy z hz
  have h := add_le_add (hc y hy z hz) (hd y hy z hz)
  simpa only [Real.rpow_one,← add_mul] using h

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Preserve strict separation on every positive-time slab.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

open scoped ContDiff
lemma renew_margin {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Margin := fun s d : X → ℝ => ∀ t ∈ Ioo (0:ℝ) 1, ∃ δ C : ℝ, 0 < δ ∧
       ∀ y ∈ Slab t 1, |d y| + δ ≤ s y ∧ s y ≤ C
    ∀ {t δ : ℝ} {s d u e : X → ℝ},
    t ∈ Ioo (0:ℝ) 1 → 0 < δ → Margin s d →
    (∀ r ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab r 1)) →
    (∀ r ∈ Ioo (0:ℝ) 1, ContinuousOn e (Slab r 1)) →
    (∀ y ∈ Y, y.2 ≤ t → u y = s y ∧ e y = d y) →
    (∀ y ∈ Later t, |e y|+δ ≤ u y) → Margin u e := by
  intro X Y Slab Later Margin t δ s d u e _ht hδ hm hu he h₀ h₁ r hr
  obtain ⟨ε,_,hε,h⟩ := hm r hr
  obtain ⟨C,hC⟩ := (hΩ.2.2.1.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
    (hu r hr)
  let ρ := min ε δ
  have hh (y) (hy : y ∈ Later r) : |e y|+ρ ≤ u y := by
    have hy' : y ∈ Y := late_inclusion hr.1.le hy
    rcases le_or_gt y.2 t with h'|h'
    · obtain ⟨hx,hd⟩ := h₀ y hy' h'
      rw [hx,hd]
      exact (add_le_add le_rfl (min_le_left _ _)).trans
        (h y ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩).1
    · exact (add_le_add le_rfl (min_le_right _ _)).trans (h₁ y ⟨hy.1,h',hy.2.2⟩)
  let F := fun y => max (|e y| + ρ) (u y)
  have hF : ContinuousOn F (Slab r 1) := ((he r hr).abs.add continuousOn_const).sup (hu r hr)
  have eq : EqOn F u (Later r) := fun y hy => max_eq_right (hh y hy)
  have hs : Slab r 1 ⊆ closure (Later r) := by
    unfold Later Slab
    rw [closure_prod_eq,closure_Ioo hr.2.ne]
  have h' := eq.of_subset_closure hF (hu r hr) (prod_mono subset_closure Ioo_subset_Icc_self) hs
  exact ⟨ρ,C,lt_min hε hδ,fun y hy =>
    ⟨max_eq_right_iff.mp (h' hy),(le_abs_self _).trans (hC y hy)⟩⟩

set_option maxHeartbeats 650000 in
lemma frozen_gaps {N : ℕ} {Ω : Set (E (N+1))}  :
    let X := E (N+1) × ℝ
    let F := X → Fin (N+1) → ℝ
    let Y := spaceTime Ω 1
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let MarginAt := fun (s d : X → ℝ) (Z : Set X) (δ C : ℝ) => ∀ y ∈ Z, |d y|+δ ≤ s y ∧ s y+δ ≤ C
    let Margin := fun s d : X → ℝ => ∀ t ∈ Ioo (0:ℝ) 1, ∃ δ C : ℝ, 0 < δ ∧
       ∀ y ∈ Slab t 1, |d y| + δ ≤ s y ∧ s y ≤ C
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let div := fun (a : F) (p : X) => ∑ i, partialX (fun y => a y i) p i
    let vel := fun (a : F) (p : X) (i : Fin (N+1)) => partialT (fun y => a y i) p
    let psi := fun (f : ℝ → F) (k : ℝ) (y : X) => k + div (f k) y
    let Pulse := fun (s d : X → ℝ) (g b : F) (K : Set X) (C δ r : ℝ)
        (A : F) (f : ℝ → F) (B : ℝ) (W : Set X) =>
      W ⊆ K ∧ MeasurableSet W ∧ 1 ≤ B ∧ B^(2*(N+3))*volume.real W ≤ r ∧
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ (Function.uncurry f) ∧
      (∀ y ∉ K, A y = 0 ∧ ∀ k, f k y = 0) ∧
      (∀ y k, |deriv (psi f · y) k-1| ≤ 1/2) ∧
      (∀ y ∈ K, y ∉ W → |psi f 0 y|+|div A y| ≤ r) ∧
      (∀ y ∈ K, ∀ k, |k| ≤ δ →
        let u := s y + psi f k y
        let e := d y + div A y
        |e|+δ ≤ u ∧ u ≤ C ∧ ∀ i,
        |vel (f k) y i + S s d g b y i -
          M u e (g y i+partialX (psi f k) y i) (b y i+partialX (div A) y i)| ≤
            C*(|k|+r+W.indicator (fun _ => B) y))
    ∀ {s d : X → ℝ} {g b : F} {K : Set X} {C δ r t : ℝ}
      {A : F} {f : ℝ → F} {B : ℝ} {W : Set X},
    IsCompact K → 0 < δ → Margin s d → MarginAt s d (Later t) δ C →
    Pulse s d g b K C δ r A f B W →
    let U := s+psi f 0
    let e := d+div A
    (∀ y ∈ Y, 0 ≤ U y) ∧ (∀ y ∈ Later t, |e y|+δ ≤ U y ∧ U y ≤ C) := by
  intro X F Y Slab Later MarginAt Margin M S div vel psi Pulse s d g b K C δ r t A f B W hk hδ hs hm hp U e
  obtain ⟨_,_,_,_,_,_,h₀,_,_,h₃⟩ := hp
  have hin (p) (hy : p ∈ K) : |e p|+δ ≤ U p ∧ U p ≤ C := by
    obtain ⟨h₁,h₂,_⟩ := h₃ p hy 0 (by simpa using hδ.le)
    exact ⟨h₁,h₂⟩
  have hout (p) (hy : p ∉ K) : U p = s p ∧ e p = d p := by
    obtain ⟨h₁,_,h₂,_⟩ := support_cancellation hk h₀ p hy
    exact ⟨(congrArg (s p + ·) h₂).trans (add_zero _),(congrArg (d p + ·) h₁).trans (add_zero _)⟩
  constructor
  · intro p hy
    by_cases h : p ∈ K
    · exact (add_nonneg (abs_nonneg _) hδ.le).trans (hin p h).1
    · rw [(hout _ h).1]
      exact (abs_nonneg _).trans (margin_strict (Ω := Ω) hs p hy).le
  · intro p hy
    by_cases h : p ∈ K
    · exact hin p h
    · obtain ⟨h₁,h₂⟩ := hout p h
      rw [h₁,h₂]
      exact ⟨(hm p hy).1,(le_add_of_nonneg_right hδ.le).trans (hm p hy).2⟩

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Transfer the quantitative bounds to the corrected fields.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

open scoped ContDiff
lemma choose_tolerance {C δ η : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ σ ∈ Ioc (0:ℝ) δ, 2*σ ≤ δ/2 ∧ 2*σ ≤ η ∧ ∀ r ≤ σ, C*(σ+r)+σ ≤ η := by
  let σ := min (δ/4) (η/(2*C+1))
  have hc : 0 < 2*C+1 := by linarith
  have hp : 0 < σ := lt_min (by positivity) (div_pos hη hc)
  have hh : σ ≤ δ/4 := min_le_left _ _
  have hj : σ*(2*C+1) ≤ η := (le_div_iff₀ hc).mp (min_le_right _ _)
  refine ⟨σ,⟨hp,by linarith⟩,by linarith,?_,?_⟩
  · nlinarith
  · intro r hr
    nlinarith [mul_le_mul_of_nonneg_left hr (zero_le_one.trans hC)]

set_option maxHeartbeats 1800000 in
lemma pay_after_repair {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let V := X → E (N+1)
    let ct := fun (s d : X → ℝ) (i : Bool) (p : X) =>
      if i then (s p-d p)/2 else (s p+d p)/2
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let div := fun (a : F) (p : X) => ∑ i, partialX (fun y => a y i) p i
    let vel := fun (a : F) (p : X) (i : Fin (N+1)) => partialT (fun y => a y i) p
    let psi := fun (f : ℝ → F) (k : ℝ) (y : X) => k + div (f k) y
    let Pulse := fun (s d : X → ℝ) (g b : F) (K : Set X) (C δ r : ℝ)
        (A : F) (f : ℝ → F) (B : ℝ) (W : Set X) =>
      W ⊆ K ∧ MeasurableSet W ∧ 1 ≤ B ∧ B^(2*(N+3))*volume.real W ≤ r ∧
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ (Function.uncurry f) ∧
      (∀ y ∉ K, A y = 0 ∧ ∀ k, f k y = 0) ∧
      (∀ y k, |deriv (psi f · y) k-1| ≤ 1/2) ∧
      (∀ y ∈ K, y ∉ W → |psi f 0 y|+|div A y| ≤ r) ∧
      (∀ y ∈ K, ∀ k, |k| ≤ δ →
        let u := s y + psi f k y
        let e := d y + div A y
        |e|+δ ≤ u ∧ u ≤ C ∧ ∀ i,
        |vel (f k) y i + S s d g b y i -
          M u e (g y i+partialX (psi f k) y i) (b y i+partialX (div A) y i)| ≤
            C*(|k|+r+W.indicator (fun _ => B) y))
    let D := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (-s p) (-d p) (b p k) (g p k)
    let R := fun (s d g b : ℝ) => ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
    let Cost := fun (s d : X → ℝ) (g b : F) (k : Fin (N+1)) (p : X) =>
      R (s p) (d p) (g p k) (b p k)
    let J := fun (s l : ℝ) => (1+1/s)*l
    let En := fun z : ℝ => |z*Real.log z|
    let Ent := fun (u : X → ℝ) (L : ℝ) => ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      IntegrableOn (fun x => u (x,t) * Real.log (u (x,t))) Ω ∧ (∫ x in Ω, En (u (x,t))) ≤ L
    let B := fun (s d l : ℝ) => min 1 (max 0 (20*|d/s-1/2|-1))*J s l
    let Pot := fun (s : X → ℝ) (q : V) => ∫ p in Y, J (s p) ‖q p‖
    let Raw := fun q : V => ∫ p in Y, ‖q p‖
    let Far := fun (s d : X → ℝ) (q : V) => ∫ p in Y, B (s p) (d p) ‖q p‖
    let Price := fun (s d : X → ℝ) (g b : F) (q : V) (u e : X → ℝ) (v c : F) (p : V)
      (l : Bool) (ε : ℝ) =>
      Pot u p ≤ Pot s q + ε - (if l then 0 else 10^(-16:ℤ)*(Raw q-Far s d q)) ∧
      (l = true → |Raw p - Raw q| + Far u e p ≤ ε) ∧
      ∀ k, (∫ y in Y, ‖Cost u e v c k y - Cost s d g b k y‖) ≤ ε + if l then 0 else 64*Raw q
    let Pay := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      (∀ k, Integrable (Cost s d g b k) μ) ∧ Integrable q μ ∧
      Integrable (fun p => J (s p) ‖q p‖) μ ∧ (∀ i, Ent (ct s d i) L)
    let move := fun (s d : X → ℝ) (g b : F) (q : V) (A : F) (u e : X → ℝ) (v c : F) (y : X) =>
      WithLp.toLp 2 (fun i => q y i + vel A y i + D s d g b y i - D u e v c y i)
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Cyl := fun (z : X) (r : ℝ) => (Ω ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    let Mor := fun (K : Set X) (g : F) (α A R : ℝ) => ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ p in Cyl z r, ∑ i, (g p i)^2) ≤ A*r^((N+1:ℝ)+2*α)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    let LH := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ Hol K u α C
    let Lip := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ C : ℝ, 0 < C ∧ Hol K u 1 C
    let Reg := fun (u : X → ℝ) (g : F) =>
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab t 1)) ∧
      Lip Y u ∧ (∀ k, LH Y (fun p => g p k)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) u g)
    let PM := fun g : F => ∀ t ∈ Ioo (0:ℝ) 1, ∃ α A R : ℝ,
      0 < α ∧ 0 < A ∧ 0 < R ∧ R^2 ≤ t ∧ Mor (Slab t 1) g α A R
    let Margin := fun s d : X → ℝ => ∀ t ∈ Ioo (0:ℝ) 1, ∃ δ C : ℝ, 0 < δ ∧
       ∀ y ∈ Slab t 1, |d y| + δ ≤ s y ∧ s y ≤ C
    let MarginAt := fun (s d : X → ℝ) (Z : Set X) (δ C : ℝ) => ∀ y ∈ Z, |d y|+δ ≤ s y ∧ s y+δ ≤ C
    let Agree := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) (l : Bool) (ε : ℝ)
        (t C δ η : ℝ) =>
      ∀ (U e : X → ℝ) (V c : F) (p : X → E (N+1)) (u : X → ℝ) (w : F),
        Pay U e V c p (L+ε/2) → Price s d g b q U e V c p l (ε/2) →
        (∀ y ∈ Y, 0 ≤ U y) → (∀ y ∈ Later t, |e y|+δ ≤ U y ∧ U y ≤ C) →
        (∀ y ∈ Later t, |u y-U y| ≤ η) →
        (∀ y ∈ Y, y.2 ≤ t → u y = U y) →
        (∀ᵐ y ∂μ, y.2 ≤ t → w y = V y) →
        (∀ k, (∫ y in Y, |w y k-V y k|) ≤ η) →
        ContinuousOn u Y → ContinuousOn U Y → ContinuousOn e Y →
        (∀ k, Integrable (fun y => w y k) μ) →
        let p' := fun y => WithLp.toLp 2 (fun k => p y k + D U e V c y k - D u e w c y k)
        Pay u e w c p' (L+ε) ∧ Price s d g b q u e w c p' l ε
    let CG := fun (s : X → ℝ) (g : F) =>
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn s (Slab t 1)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) s g)
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Span := fun (t : ℝ) (s : X → ℝ) (u : X → ℝ) (v : F) =>
      Evol (1-t) (fun x => s (x,t)) (fun p => u (p+(0,t))) (fun p => v (p+(0,t)))
    let Patch := fun (s : X → ℝ) (g : F) (e : X → ℝ) (c : F) (t : ℝ)
        (U : X → ℝ) (V : F) (m n : ℝ) =>
      ∃ (u : X → ℝ) (v : F), CG u v ∧ (∀ y : X, y.2 ≤ t → u y = s y ∧ v y = g y) ∧
        (∀ y ∈ Later t, |u y-U y| ≤ m) ∧ (∀ i, (∫ y in Y, |v y i-V y i|) ≤ n) ∧
        (∀ i, Integrable (fun y => v y i) μ) ∧ Span t s u (S u e v c)
    let Result := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) (l : Bool) (ε : ℝ) =>
      ∃ (A : F) (t : ℝ) (K : Set X) (u : X → ℝ) (v : F),
      let e := d + div A
      let c := b + partialX (div A)
      t ∈ Ioo (0:ℝ) 1 ∧ IsCompact K ∧ K ⊆ Later t ∧ ContDiff ℝ ∞ A ∧ (∀ y ∉ K, A y = 0) ∧
      Reg e c ∧ PM c ∧ CG u v ∧ (∀ y : X, y.2 ≤ t → u y = s y ∧ v y = g y) ∧
      Span t s u (S u e v c) ∧ Margin u e ∧
      ∀ w, w =ᵐ[μ] v →
        let p := move s d g b q A u e w c
        Pay u e w c p (L+ε) ∧ Price s d g b q u e w c p l ε
    ∀ {s d : X → ℝ} {g b : F} {q : V} {L ε t C δ η r : ℝ} {l : Bool}
      {A : F} {f : ℝ → F} {K W : Set X} {B m n : ℝ},
    Reg s g → Reg d b → PM b → Margin s d →
    t ∈ Ioo (0:ℝ) 1 → IsCompact K → K ⊆ Later t → 0 < δ → MarginAt s d (Later t) δ C →
    Agree s d g b q L l ε t C δ η → m ≤ δ/2 → m ≤ η → n ≤ η →
    Pulse s d g b K C δ r A f B W →
    let U := s+psi f 0
    let G := g+partialX (psi f 0)
    let e := d+div A
    let c := b+partialX (div A)
    let p := move s d g b q A U e G c
    Pay U e G c p (L+ε/2) → Price s d g b q U e G c p l (ε/2) →
    Patch s g e c t U G m n → Result s d g b q L l ε := by
  intro X Y μ F V ct M S div vel psi Pulse D R Cost J En Ent B Pot Raw Far Price Pay move Graph Cyl Mor Slab Later Dist Hol LH Lip Reg PM Margin MarginAt Agree CG Evol Span Patch Result s d g b q L ε t C δ η r l A f K W B m n hs hd hpm hm ht hk hsub hδ hmg htest hm₁ hm₂ hn hp U G e c p hU hprice hpatch
  obtain ⟨u,v,hcg,h₀,hx,hv,hvi,hspan⟩ := hpatch
  obtain ⟨hpos,hcap⟩ := frozen_gaps (Ω := Ω) hk hδ hm hmg hp
  obtain ⟨_,_,_,_,ha,hf,hz,_⟩ := hp
  have hd₂ : ContDiff ℝ 2 (div A) := by
    simpa using contDiff_infty.mp (PriceBridge.pulse_div_smooth ha) 2
  obtain ⟨he,hc⟩ := HolderTools.regular_add hΩ (u := d) (φ := div A) (g := b) hd hpm hd₂
  have ho (y : X) (hy : y.2 ≤ t) : e y = d y ∧ U y = s y ∧ G y = g y := by
    have hK : y ∉ K := fun h => hy.not_gt (hsub h).2.1
    obtain ⟨h₁,_,h₂,h₃⟩ := support_cancellation hk hz y hK
    change div A y = 0 at h₁
    change psi f 0 y = 0 at h₂
    change partialX (psi f 0) y = 0 at h₃
    change d y+div A y = d y ∧ s y+psi f 0 y = s y ∧ g y+partialX (psi f 0) y = g y
    simp only [h₁,h₂,h₃,add_zero,and_self]
  have hu : ContinuousOn u Y := slab_cont hΩ hcg.1
  have hU' : ContinuousOn U Y := by
    have hφ : Continuous (psi f 0) :=
      continuous_const.add (PriceBridge.pulse_div_smooth (pst_smooth hf 0)).continuous
    exact (reg_cont hΩ hs).1.add hφ.continuousOn
  have hE : ContinuousOn e Y := (reg_cont hΩ he).1
  refine ⟨A,t,K,u,v,ht,hk,hsub,ha,(fun y hy => (hz y hy).1),he,hc,hcg,h₀,hspan,?_,?_⟩
  · refine renew_margin hΩ ht (half_pos hδ) hm hcg.1 he.1
      (fun y _ hy => ⟨(h₀ y hy).1,(ho y hy).1⟩) ?_
    intro y hy
    have h₁ : |e y| + δ ≤ U y := (hcap y hy).1
    have h₂ : |u y-U y| ≤ m := hx y hy
    linarith [(abs_le.mp h₂).1]
  intro w hw
  have h₁ : ∀ᵐ y ∂μ, y.2 ≤ t → w y = G y :=
    hw.mono fun y hy h => hy.trans ((h₀ y h).2.trans (ho y h).2.2.symm)
  have h₂ (i) : (∫ y in Y, |w y i-G y i|) ≤ η := by
    refine le_trans ?_ ((hv i).trans hn)
    exact (integral_congr_ae (hw.mono fun y hy => by simp only [hy])).le
  have hh := htest U e G c p u w hU hprice hpos hcap
    (fun y hy => (hx y hy).trans hm₂)
    (fun y _ hy => (h₀ y hy).1.trans (ho y hy).2.1.symm) h₁ h₂ hu hU' hE
    (fun k => (hvi k).congr (hw.symm.mono fun _ he => congrFun he k))
  have hq : (fun y => WithLp.toLp 2 (fun k =>
      p y k+D U e G c y k-D u e w c y k)) = move s d g b q A u e w c := by
    funext y
    ext k
    change q y k + vel A y k + D s d g b y k - D U e G c y k + D U e G c y k - D u e w c y k =
      q y k + vel A y k + D s d g b y k - D u e w c y k
    ring
  rw [hq] at hh
  exact hh

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Construct the correction with its tolerance chosen in advance.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

open scoped ContDiff
set_option maxHeartbeats 1600000 in
lemma make_correction {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω)
    (a : Bool → E (N+1) → ℝ)
    (h1 : H1) (h2 : H2) (h4 : H4) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let V := X → E (N+1)
    let ct := fun (s d : X → ℝ) (i : Bool) (p : X) =>
      if i then (s p-d p)/2 else (s p+d p)/2
    let data := fun (j : Bool) (x : E (N+1)) => volume.real Ω * a j x
    let ini := fun (j : Bool) (x : E (N+1)) =>
      if j then data false x - data true x else data false x + data true x
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let D := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (-s p) (-d p) (b p k) (g p k)
    let Diff := fun (s d : X → ℝ) (g b : F) (q : V) (p : X) (k : Fin (N+1)) =>
      D s d g b p k + q p k
    let R := fun (s d g b : ℝ) => ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
    let Cost := fun (s d : X → ℝ) (g b : F) (k : Fin (N+1)) (p : X) =>
      R (s p) (d p) (g p k) (b p k)
    let J := fun (s l : ℝ) => (1+1/s)*l
    let En := fun z : ℝ => |z*Real.log z|
    let Ent := fun (u : X → ℝ) (L : ℝ) => ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      IntegrableOn (fun x => u (x,t) * Real.log (u (x,t))) Ω ∧ (∫ x in Ω, En (u (x,t))) ≤ L
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Good := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      (∀ᵐ p ∂μ, |d p| ≤ s p) ∧ HasWeakSpatialGrad Ω 1 s g ∧ HasWeakSpatialGrad Ω 1 d b ∧
      (∀ k, Integrable (Cost s d g b k) μ) ∧ Integrable q μ ∧
      Integrable (fun p => J (s p) ‖q p‖) μ ∧ (∀ i, Ent (ct s d i) L) ∧
      Evol 1 (ini false) s (S s d g b) ∧ Evol 1 (ini true) d (Diff s d g b q)
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Cyl := fun (z : X) (r : ℝ) => (Ω ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    let Mor := fun (K : Set X) (g : F) (α A R : ℝ) => ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ p in Cyl z r, ∑ i, (g p i)^2) ≤ A*r^((N+1:ℝ)+2*α)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    let LH := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ Hol K u α C
    let Lip := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ C : ℝ, 0 < C ∧ Hol K u 1 C
    let Reg := fun (u : X → ℝ) (g : F) =>
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab t 1)) ∧
      Lip Y u ∧ (∀ k, LH Y (fun p => g p k)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) u g)
    let PM := fun g : F => ∀ t ∈ Ioo (0:ℝ) 1, ∃ α A R : ℝ,
      0 < α ∧ 0 < A ∧ 0 < R ∧ R^2 ≤ t ∧ Mor (Slab t 1) g α A R
    let Margin := fun s d : X → ℝ => ∀ t ∈ Ioo (0:ℝ) 1, ∃ δ C : ℝ, 0 < δ ∧
       ∀ y ∈ Slab t 1, |d y| + δ ≤ s y ∧ s y ≤ C
    let Stable := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      Good s d g b q L ∧ Reg s g ∧ Reg d b ∧ PM b ∧ Margin s d ∧ ContinuousOn q Y
    let B := fun (s d l : ℝ) => min 1 (max 0 (20*|d/s-1/2|-1))*J s l
    let Pot := fun (s : X → ℝ) (q : V) => ∫ p in Y, J (s p) ‖q p‖
    let Raw := fun q : V => ∫ p in Y, ‖q p‖
    let Far := fun (s d : X → ℝ) (q : V) => ∫ p in Y, B (s p) (d p) ‖q p‖
    let Price := fun (s d : X → ℝ) (g b : F) (q : V) (u e : X → ℝ) (v c : F) (p : V)
      (l : Bool) (ε : ℝ) =>
      Pot u p ≤ Pot s q + ε - (if l then 0 else 10^(-16:ℤ)*(Raw q-Far s d q)) ∧
      (l = true → |Raw p - Raw q| + Far u e p ≤ ε) ∧
      ∀ k, (∫ y in Y, ‖Cost u e v c k y - Cost s d g b k y‖) ≤ ε + if l then 0 else 64*Raw q
    let Pay := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      (∀ k, Integrable (Cost s d g b k) μ) ∧ Integrable q μ ∧
      Integrable (fun p => J (s p) ‖q p‖) μ ∧ (∀ i, Ent (ct s d i) L)
    let div := fun (a : F) (p : X) => ∑ i, partialX (fun y => a y i) p i
    let vel := fun (a : F) (p : X) (i : Fin (N+1)) => partialT (fun y => a y i) p
    let move := fun (s d : X → ℝ) (g b : F) (q : V) (A : F) (u e : X → ℝ) (v c : F) (y : X) =>
      WithLp.toLp 2 (fun i => q y i + vel A y i + D s d g b y i - D u e v c y i)
    let Span := fun (t : ℝ) (s : X → ℝ) (u : X → ℝ) (v : F) =>
      Evol (1-t) (fun x => s (x,t)) (fun p => u (p+(0,t))) (fun p => v (p+(0,t)))
    let CG := fun (s : X → ℝ) (g : F) =>
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn s (Slab t 1)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) s g)
    let Result := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) (l : Bool) (ε : ℝ) =>
      ∃ (A : F) (t : ℝ) (K : Set X) (u : X → ℝ) (v : F),
      let e := d + div A
      let c := b + partialX (div A)
      t ∈ Ioo (0:ℝ) 1 ∧ IsCompact K ∧ K ⊆ Later t ∧ ContDiff ℝ ∞ A ∧ (∀ y ∉ K, A y = 0) ∧
      Reg e c ∧ PM c ∧ CG u v ∧ (∀ y : X, y.2 ≤ t → u y = s y ∧ v y = g y) ∧
      Span t s u (S u e v c) ∧ Margin u e ∧
      ∀ w, w =ᵐ[μ] v →
        let p := move s d g b q A u e w c
        Pay u e w c p (L+ε) ∧ Price s d g b q u e w c p l ε
    ∀ {s d : X → ℝ} {g b : F} {q : V} {L ε : ℝ} {l : Bool},
    Stable s d g b q L → 0 < ε → Result s d g b q L l ε := by
  intro X Y μ F V ct data ini M S D Diff R Cost J En Ent Evol Good Graph Cyl Mor Slab Later Dist Hol LH Lip Reg PM Margin Stable B Pot Raw Far Price Pay div vel move Span CG Result s d g b q L ε l h hε
  obtain ⟨⟨_,hs,hD,hk,hq,hJ,hEnt,hS,_⟩,hrs,hrd,hpm,hm,hqc⟩ := h
  have hp : Pay s d g b q L := ⟨hk,hq,hJ,hEnt⟩
  obtain ⟨t,K,C,δ,ht,hK,hsub,hC,hδ,hmargin,hw⟩ :=
    ready_for_step hΩ h1 (l := l) hrs hrd hm hqc hp (half_pos hε)
  obtain ⟨η,hη,htest⟩ := price_continuity hΩ s d g b q L ε l hp hε t ht C δ hC hδ
  obtain ⟨σ,hσ,hm₁,hm₂,hn⟩ := choose_tolerance hC hδ hη
  have hf := (component_flows (Ω := Ω) (s := s) (d := d) (g := g) (b := b) hk hq).1
  have ht₁ : Span t s s (S s d g b) :=
    (time_equation_iff (Ω := Ω) (u := s) (v := S s d g b) (t := t)).mpr
      (positive_window hΩ hs.1 hf hS hrs.1 t ht)
  have hcg : CG s g := ⟨hrs.1,hrs.2.2.2⟩
  have hg := (reg_cont hΩ hrs).2.mono (late_inclusion ht.1.le)
  obtain ⟨r,hr,hfix⟩ := shifted_repair hΩ h2 h4 (s := s) (d := d) (g := g) (b := b) (C := C)
    ht hδ (hrs.2.2.2 t ht) (hrd.2.2.2 t ht) (hrs.1 t ht) (hrd.1 t ht) hg hmargin ht₁
    hK hsub hpm σ hσ
  obtain ⟨A,f,B,W,hA,hf,hpay,hprice⟩ := hw r hr.1
  have hl := hfix A f B W hA
  have hi (i : Fin (N+1)) : Integrable (fun y => (g+partialX (fun y => 0+
      div (f 0) y)) y i) μ := integrable_pi_iff.mp (hpay.1 i) 2
  have hj := rejoin_pulse hΩ ht hK hsub hcg hs.2.1 hi hA hf hσ hl
  exact pay_after_repair hΩ hrs hrd hpm hm ht hK hsub hδ hmargin (q := q) (l := l) (ε := ε)
    (L := L) (η := η) htest hm₁ hm₂ (hn r hr.2) hA hpay hprice hj

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Weak spatial derivatives, the residual and the difference equation.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

open scoped ContDiff
lemma move_continuous {N : ℕ} {Ω : Set (E (N+1))}  :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let F := X → Fin (N+1) → ℝ
    let V := X → E (N+1)
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let D := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (-s p) (-d p) (b p k) (g p k)
    let vel := fun (a : F) (p : X) (i : Fin (N+1)) => partialT (fun y => a y i) p
    let move := fun (s d : X → ℝ) (g b : F) (q : V) (A : F) (u e : X → ℝ) (v c : F) (y : X) =>
      WithLp.toLp 2 (fun i => q y i + vel A y i + D s d g b y i - D u e v c y i)
    ∀ {s d u e : X → ℝ} {g b v c : F} {q : V} {a : F},
    ContDiff ℝ ∞ a → ContinuousOn q Y →
    ContinuousOn s Y → ContinuousOn d Y → ContinuousOn g Y → ContinuousOn b Y →
    ContinuousOn u Y → ContinuousOn e Y → ContinuousOn v Y → ContinuousOn c Y →
    ContinuousOn (move s d g b q a u e v c) Y := by
  intro X Y F V M D vel move s d u e g b v c q a ha hq hs hd hg hb hu he hv hc
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (N+1) => ℝ)).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  have hj := (PiLp.continuous_apply 2 _ i).comp_continuousOn hq
  have ht : Continuous (fun y => partialT (a · i) y) :=
    ((contDiff_pi.mp ha i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hm : Continuous (Function.uncurry (fun x : ℝ × ℝ => fun y : ℝ × ℝ =>
      M (-x.1) (-x.2) y.2 y.1)) := by
    unfold Function.uncurry M
    fun_prop
  exact ((hj.add ht.continuousOn).add
    (hm.comp_continuousOn ((hs.prodMk hd).prodMk
      ((continuousOn_pi.mp hg i).prodMk (continuousOn_pi.mp hb i))))).sub
    (hm.comp_continuousOn ((hu.prodMk he).prodMk
      ((continuousOn_pi.mp hv i).prodMk (continuousOn_pi.mp hc i))))

set_option maxHeartbeats 480000 in
lemma graph_flows {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let V := X → E (N+1)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let CG := fun (s : X → ℝ) (g : F) =>
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn s (Slab t 1)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) s g)
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let D := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (-s p) (-d p) (b p k) (g p k)
    let Diff := fun (s d : X → ℝ) (g b : F) (q : V) (p : X) (k : Fin (N+1)) =>
      D s d g b p k + q p k
    let R := fun (s d g b : ℝ) => ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
    let Cost := fun (s d : X → ℝ) (g b : F) (k : Fin (N+1)) (p : X) =>
      R (s p) (d p) (g p k) (b p k)
    let Flo := fun (j : F) => ∀ k, Integrable (fun p => j p k) μ
    ∀ {s d : X → ℝ} {g b : F} {q : V},
    CG s g → CG d b → (∀ k, Integrable (Cost s d g b k) μ) → Integrable q μ →
    HasWeakSpatialGrad Ω 1 s g ∧ HasWeakSpatialGrad Ω 1 d b ∧ Flo (S s d g b) ∧ Flo (Diff s d g b q) := by
  intro X Y μ F V Slab Later Graph CG M S D Diff R Cost Flo s d g b q hs hd hk hq
  have hf := component_flows (Ω := Ω) (s := s) (d := d) (g := g) (b := b) hk hq
  have hi (j : Fin (N+1)) := integrable_pi_iff.mp (hk j)
  exact ⟨graph_has_weak hΩ (u := s) (g := g) (hi 0 0) (fun j => hi j 2) hs.2,
    graph_has_weak hΩ (u := d) (g := b) (hi 0 1) (fun j => hi j 3) hd.2,hf⟩

set_option maxHeartbeats 470000 in
lemma exact_difference {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let V := X → E (N+1)
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Flo := fun (j : F) => ∀ k, Integrable (fun p => j p k) μ
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let D := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (-s p) (-d p) (b p k) (g p k)
    let Diff := fun (s d : X → ℝ) (g b : F) (q : V) (p : X) (k : Fin (N+1)) =>
      D s d g b p k + q p k
    let div := fun (a : F) (p : X) => ∑ i, partialX (fun y => a y i) p i
    let vel := fun (a : F) (p : X) (i : Fin (N+1)) => partialT (fun y => a y i) p
    let move := fun (s d : X → ℝ) (g b : F) (q : V) (A : F) (u e : X → ℝ) (v c : F) (y : X) =>
      WithLp.toLp 2 (fun i => q y i + vel A y i + D s d g b y i - D u e v c y i)
    ∀ {s d u e : X → ℝ} {g b v c : F} {q : V} {A : F} {K : Set X} {j : E (N+1) → ℝ},
    IsCompact K → K ⊆ Y → ContDiff ℝ ∞ A → (∀ y ∉ K, A y = 0) →
    IntegrableOn j Ω → Integrable d μ → Flo (Diff s d g b q) →
    Evol 1 j d (Diff s d g b q) → e = d+div A →
    Evol 1 j e (Diff u e v c (move s d g b q A u e v c)) := by
  intro X Y μ F V Evol Flo M D Diff div vel move s d u e g b v c q A K j hk hs ha hz hj hd hf h he
  have h₀ := perturbed_law hΩ hk hs ha hz hj hd hf h
  refine law_congr (Ω := Ω) (T := 1) h₀ (Eventually.of_forall fun y => congrFun he.symm y) ?_
  filter_upwards with y
  funext k
  change D s d g b y k+q y k+vel A y k =
    D u e v c y k+(q y k+vel A y k+D s d g b y k-D u e v c y k)
  ring

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Restore regularity, choose the gradient representative and close the step.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

open scoped ContDiff
set_option maxHeartbeats 1900000 in
lemma corrected_step {N : ℕ} {Ω : Set (E (N+1))} (hΩ : IsBoundedLipschitzDomain Ω)
    (a : Bool → E (N+1) → ℝ)
    (ha : ∀ i, HasFiniteEntropy Ω (a i)) (h1 : H1) (h2 : H2) (h4 : H4) :
    let X := E (N+1) × ℝ
    let Y := spaceTime Ω 1
    let μ := volume.restrict Y
    let F := X → Fin (N+1) → ℝ
    let V := X → E (N+1)
    let ct := fun (s d : X → ℝ) (i : Bool) (p : X) =>
      if i then (s p-d p)/2 else (s p+d p)/2
    let data := fun (j : Bool) (x : E (N+1)) => volume.real Ω * a j x
    let ini := fun (j : Bool) (x : E (N+1)) =>
      if j then data false x - data true x else data false x + data true x
    let M := fun (s d g b : ℝ) => (1+s/2)*g-d*b/2
    let S := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (s p) (d p) (g p k) (b p k)
    let D := fun (s d : X → ℝ) (g b : F) (p : X) (k : Fin (N+1)) =>
      M (-s p) (-d p) (b p k) (g p k)
    let Diff := fun (s d : X → ℝ) (g b : F) (q : V) (p : X) (k : Fin (N+1)) =>
      D s d g b p k + q p k
    let R := fun (s d g b : ℝ) => ![s,d,g,b,(s+d)*(g-b),(s-d)*(g+b)]
    let Cost := fun (s d : X → ℝ) (g b : F) (k : Fin (N+1)) (p : X) =>
      R (s p) (d p) (g p k) (b p k)
    let J := fun (s l : ℝ) => (1+1/s)*l
    let En := fun z : ℝ => |z*Real.log z|
    let Ent := fun (u : X → ℝ) (L : ℝ) => ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      IntegrableOn (fun x => u (x,t) * Real.log (u (x,t))) Ω ∧ (∫ x in Ω, En (u (x,t))) ≤ L
    let Evol := fun (T : ℝ) (c : E (N+1) → ℝ) (u : X → ℝ) (v : F) =>
      ∀ φ : X → ℝ, ContDiff ℝ 1 φ → (∀ x ∈ Ω, φ (x,T) = 0) →
      (∫ p in spaceTime Ω T, u p * partialT φ p) =
        (∫ p in spaceTime Ω T, ∑ k, v p k * partialX φ p k) - (∫ x in Ω, c x*φ (x,0))
    let Good := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      (∀ᵐ p ∂μ, |d p| ≤ s p) ∧ HasWeakSpatialGrad Ω 1 s g ∧ HasWeakSpatialGrad Ω 1 d b ∧
      (∀ k, Integrable (Cost s d g b k) μ) ∧ Integrable q μ ∧
      Integrable (fun p => J (s p) ‖q p‖) μ ∧ (∀ i, Ent (ct s d i) L) ∧
      Evol 1 (ini false) s (S s d g b) ∧ Evol 1 (ini true) d (Diff s d g b q)
    let Graph := fun (Z : Set X) (u : X → ℝ) (g : F) =>
      MemLp u 2 (volume.restrict Z) ∧ (∀ k, MemLp (fun p => g p k) 2 (volume.restrict Z)) ∧
      ∃ f : ℕ → X → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => ∫ p in Z, (f j p-u p)^2) atTop (𝓝 0) ∧
        ∀ k, Tendsto (fun j => ∫ p in Z, (partialX (f j) p k-g p k)^2) atTop (𝓝 0)
    let Cyl := fun (z : X) (r : ℝ) => (Ω ∩ Metric.ball z.1 r) ×ˢ Ioo (z.2-r^2) z.2
    let Mor := fun (K : Set X) (g : F) (α A R : ℝ) => ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ p in Cyl z r, ∑ i, (g p i)^2) ≤ A*r^((N+1:ℝ)+2*α)
    let Slab := fun (t T : ℝ) => closure Ω ×ˢ Icc t T
    let Later := fun t : ℝ => Ω ×ˢ Ioo t 1
    let Dist := fun y z : X => dist y.1 z.1 + Real.sqrt |y.2-z.2|
    let Hol := fun (K : Set X) (u : X → ℝ) (α A : ℝ) => ∀ y ∈ K, ∀ z ∈ K,
      |u y-u z| ≤ A*Dist y z ^ α
    let LH := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ Hol K u α C
    let Lip := fun (Z : Set X) (u : X → ℝ) => ∀ K, IsCompact K → K ⊆ Z →
      ∃ C : ℝ, 0 < C ∧ Hol K u 1 C
    let Reg := fun (u : X → ℝ) (g : F) =>
      (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn u (Slab t 1)) ∧
      Lip Y u ∧ (∀ k, LH Y (fun p => g p k)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) u g)
    let PM := fun g : F => ∀ t ∈ Ioo (0:ℝ) 1, ∃ α A R : ℝ,
      0 < α ∧ 0 < A ∧ 0 < R ∧ R^2 ≤ t ∧ Mor (Slab t 1) g α A R
    let Margin := fun s d : X → ℝ => ∀ t ∈ Ioo (0:ℝ) 1, ∃ δ C : ℝ, 0 < δ ∧
       ∀ y ∈ Slab t 1, |d y| + δ ≤ s y ∧ s y ≤ C
    let Stable := fun (s d : X → ℝ) (g b : F) (q : V) (L : ℝ) =>
      Good s d g b q L ∧ Reg s g ∧ Reg d b ∧ PM b ∧ Margin s d ∧ ContinuousOn q Y
    let B := fun (s d l : ℝ) => min 1 (max 0 (20*|d/s-1/2|-1))*J s l
    let Pot := fun (s : X → ℝ) (q : V) => ∫ p in Y, J (s p) ‖q p‖
    let Raw := fun q : V => ∫ p in Y, ‖q p‖
    let Far := fun (s d : X → ℝ) (q : V) => ∫ p in Y, B (s p) (d p) ‖q p‖
    let Price := fun (s d : X → ℝ) (g b : F) (q : V) (u e : X → ℝ) (v c : F) (p : V)
      (l : Bool) (ε : ℝ) =>
      Pot u p ≤ Pot s q + ε - (if l then 0 else 10^(-16:ℤ)*(Raw q-Far s d q)) ∧
      (l = true → |Raw p - Raw q| + Far u e p ≤ ε) ∧
      ∀ k, (∫ y in Y, ‖Cost u e v c k y - Cost s d g b k y‖) ≤ ε + if l then 0 else 64*Raw q
    let next := ∀ (s d : X → ℝ) (g b : F) (q : V) (L : ℝ), Stable s d g b q L →
      ∀ (ε : ℝ) (l : Bool), 0 < ε →
      ∃ u e v c p, Stable u e v c p (L+ε) ∧ Price s d g b q u e v c p l ε
    next := by
  intro X Y μ F V ct data ini M S D Diff R Cost J En Ent Evol Good Graph Cyl Mor Slab Later Dist Hol LH Lip Reg PM Margin Stable B Pot Raw Far Price next s d g b q L h ε l hε
  obtain ⟨A,t,K,u,v,ht,hk,hsub,ha',h₀,hd,hb,hcg,hear,hsp,hm,hcost⟩ :=
    make_correction hΩ a h1 h2 h4 (l := l) h hε
  let div := fun (A : F) (y : X) => ∑ i, partialX (A · i) y i
  let e := d + div A
  let c := b + partialX (div A)
  let p := fun (w : F) (y : X) =>
    WithLp.toLp 2 (fun i => q y i + partialT (A · i) y + D s d g b y i - D u e w c y i)
  obtain ⟨⟨_,hsw,hdw,h₁,h₂,_,_,hS,hD⟩,hrs,hrd,_,_,hq⟩ := h
  have ho := component_flows (Ω := Ω) (s := s) (d := d) (g := g) (b := b) h₁ h₂
  let CG := fun (s : X → ℝ) (g : F) =>
    (∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn s (Slab t 1)) ∧
    (∀ t ∈ Ioo (0:ℝ) 1, Graph (Later t) s g)
  have he : CG e c := ⟨hd.1,hd.2.2.2⟩
  have hv := (hcost v EventuallyEq.rfl).1
  obtain ⟨hu,_,hf,_⟩ := graph_flows hΩ (s := u) (d := e) (g := v) (b := c) (q := p v)
    hcg he hv.1 hv.2.1
  have hr : Evol 1 (ini false) u (S u e v c) := by
    refine spliced_law hΩ ht hsw.1 ho.1 hS hrs.1 hu.1 hf (Eventually.of_forall fun y hy => ?_) hsp
    obtain ⟨hu₀,hv₀⟩ := hear y hy
    have hK : y ∉ K := fun hh => hy.not_gt (hsub hh).2.1
    obtain ⟨h₁,h₂,_⟩ := PriceBridge.pulse_off hk h₀ hK
    have he₀ : e y = d y := (congrArg (d y + ·) h₁).trans (add_zero _)
    have hc₀ : c y = b y := (congrArg (b y + ·) h₂).trans (add_zero _)
    refine ⟨hu₀,?_⟩
    funext i
    change u y = s y at hu₀
    change v y = g y at hv₀
    change S u e v c y i = S s d g b y i
    simp only [S,hu₀,hv₀,he₀,hc₀]
  obtain ⟨w,hw,hw'⟩ := regular_sum hΩ h4 u e v c hm hcg.1 hcg.2 hd hb (by
    intro a ha
    exact (time_equation_iff (Ω := Ω) (u := u) (v := S u e v c) (t := a)).mpr
      (positive_window hΩ hu.1 hf hr hcg.1 a ha))
  obtain ⟨⟨hR,hp,hJ,hEn⟩,hprice⟩ := hcost w hw
  obtain ⟨hu',he',_⟩ := graph_flows hΩ (s := u) (d := e) (g := w) (b := c) (q := p w)
    ⟨hw'.1,hw'.2.2.2⟩ he hR hp
  have hg : IntegrableOn (ini true) Ω :=
    ((ha false).2.1.const_mul (volume.real Ω)).sub ((ha true).2.1.const_mul (volume.real Ω))
  have hD' : Evol 1 (ini true) e (Diff u e w c (p w)) :=
    exact_difference hΩ (u := u) (v := w) (c := c) hk (hsub.trans (late_inclusion ht.1.le)) ha' h₀
      hg hdw.1 ho.2 hD rfl
  have hS' : Evol 1 (ini false) u (S u e w c) := by
    refine law_congr (Ω := Ω) (T := 1) hr EventuallyEq.rfl ?_
    filter_upwards [hw] with y hy
    funext i
    simp only [S,hy]
  have hm' : ∀ᵐ y ∂μ, |e y| ≤ u y := by
    have ht : MeasurableSet Y := hΩ.1.measurableSet.prod measurableSet_Ioo
    exact (ae_restrict_mem (μ := volume) ht).mono fun y hy => (margin_strict (Ω := Ω) hm y hy).le
  refine ⟨u,e,w,c,p w,⟨⟨hm',hu',he',hR,hp,hJ,hEn,hS',hD'⟩,hw',hd,hb,hm,?_⟩,hprice⟩
  obtain ⟨hs,hg⟩ := reg_cont hΩ hrs
  obtain ⟨hd₁,hb₁⟩ := reg_cont hΩ hrd
  obtain ⟨hu₁,hw₁⟩ := reg_cont hΩ hw'
  obtain ⟨he₁,hc₁⟩ := reg_cont hΩ hd
  exact move_continuous (Ω := Ω) ha' hq hs hd₁ hg hb₁ hu₁ he₁ hw₁ hc₁

end
end OMA.R_arxiv_2304_04329_R1_H2_R1

-- Combine the four independent hypotheses.
namespace OMA.R_arxiv_2304_04329_R1_H2_R1
open MeasureTheory Set Filter Topology Metric
open OMA.S_arxiv_2304_04329
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2304_04329_R1.H2 := by
  intro h₁ h₂ h₃ h₄ N Ω r m hΩ hr hm
  let a := fun i : Bool => if i then m else r
  have ha : ∀ i, HasFiniteEntropy Ω (a i) := by
    intro i
    cases i
    · exact hr
    · exact hm
  exact iteration_suffices hΩ a ha (initial_case hΩ a ha h₃ (regular_diagonal hΩ h₄))
    (corrected_step hΩ a ha h₁ h₂ h₄)

end
end OMA.R_arxiv_2304_04329_R1_H2_R1
