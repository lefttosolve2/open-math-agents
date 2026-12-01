import FormalConjectures.ErdosProblems.«323»
import Mathlib
-- Self-contained proof of Erdos323.erdos_323.variants.k_eq_2 (@Genbox; Arithmetica4 Apache-2.0)

section R1Part
open Filter Asymptotics
open scoped Asymptotics
namespace OMA.R_Erdos323_erdos_323_variants_k_eq_2_R1
lemma representable_iff (n:ℕ) :
   (∃ v:Fin 2→ℕ,n=∑ i,v i^2) ↔
     ∀ p:ℕ,p.Prime → p % 4=3→Even (n.factorization p):=by
 have hpair:(∃ v:Fin 2→ℕ,n=∑ i,v i^2) ↔
     ∃ a b:ℕ,n=a^2+b^2:=by
   simp only [Fin.sum_univ_two];constructor
   · rintro ⟨v,hv⟩
     exact ⟨v 0,v 1,hv⟩
   · rintro ⟨a,b,hab⟩
     exact ⟨![a,b],by simpa using hab⟩
 rw [hpair,Nat.eq_sq_add_sq_iff];constructor
 · intro h p hp hp4
   by_cases hp':p ∈ n.primeFactors
   · rw [Nat.factorization_def n hp]
     exact h p hp' hp4
   · have hzero:n.factorization p=0:=Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
     rw [hzero];exact Even.zero
 · intro h p hp hp4
   have hprime:=Nat.prime_of_mem_primeFactors hp;rw [←Nat.factorization_def n hprime];exact h p hprime hp4
lemma even_factorization_mul_iff {m n:ℕ} (hm:0 < m) (hn:0 < n)
   (hmn:m.Coprime n) {p:ℕ} (hp:p.Prime) :
   Even ((m*n).factorization p)↔Even (m.factorization p)∧Even (n.factorization p):=by
 rw [Nat.factorization_mul hm.ne' hn.ne',Finsupp.add_apply];by_cases hpm:p ∣ m
 · have hpn:¬ p ∣ n:=by
    intro hpn;have hpgcd:=Nat.dvd_gcd hpm hpn;rw [hmn.gcd_eq_one] at hpgcd;exact hp.not_dvd_one hpgcd
   simp [Nat.factorization_eq_zero_of_not_dvd hpn]
 · simp [Nat.factorization_eq_zero_of_not_dvd hpm]
lemma prime_even_factorizations_iff {p:ℕ} (hp:p.Prime) :
   (∀ q:ℕ,q.Prime → q % 4=3→Even (p.factorization q)) ↔ p % 4≠3:=by
 constructor
 · intro h hmod
   have hself:=h p hp hmod;simp [hp.factorization_self] at hself
 · intro h q hq hmod
   have hne:q ≠ p:=fun heq=>h (heq ▸ hmod);simp [hp.factorization,hne]
lemma count_insert_zero (x:ℕ) :
  Erdos323.f 2 2 x={n:ℕ | 0 < n ∧ n ≤ x ∧
    ∀ p:ℕ,p.Prime → p % 4=3→Even (n.factorization p)}.ncard+1:=by
 let B:Set ℕ:={n:ℕ | 0 < n ∧ n ≤ x∧∀ p:ℕ,p.Prime → p % 4=3→Even (n.factorization p)};have hBfin:B.Finite:=(Set.finite_le_nat x).subset fun _ hx=>hx.2.1;have hB0:0∉B:=fun h=>Nat.lt_irrefl 0 h.1
 have hset:{n:ℕ | n ≤ x∧∃ v:Fin 2→ℕ,n=∑ i,v i^2}=insert 0 B:=by
  ext n;simp only [Set.mem_ofPred_eq,Set.mem_insert_iff];obtain rfl | hn:=n.eq_zero_or_pos
  · exact iff_of_true ⟨Nat.zero_le _,⟨fun _=>0,by simp⟩⟩ (Or.inl rfl)
  · simp only [hn.ne',false_or,B,Set.mem_ofPred_eq,hn,true_and,representable_iff]
 unfold Erdos323.f;rw [hset,Set.ncard_insert_of_notMem hB0 hBfin]
lemma one_isLittleO_scale {c:ℝ} (hc:0 < c) :
  (fun _ : ℕ=>(1:ℝ)) =o[atTop]
   (fun x:ℕ=>c*(x:ℝ)/Real.sqrt (Real.log (x:ℝ))):=by
 apply (isLittleO_const_left_of_ne one_ne_zero).2;have hsqrt:Tendsto (fun x:ℕ=>c*Real.sqrt (x:ℝ)) atTop atTop:=(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc;refine tendsto_atTop_mono' atTop ?_ hsqrt
 filter_upwards [eventually_ge_atTop (2:ℕ)] with x hx
 have hx':(1:ℝ)<(x:ℝ):=by exact_mod_cast (show 1 < x by omega)
 have hx0:0≤(x:ℝ):=Nat.cast_nonneg _;have hspos:0<Real.sqrt (Real.log (x:ℝ)):=Real.sqrt_pos.2 (Real.log_pos hx')
 have hcomparison:c*Real.sqrt (x:ℝ) ≤ c*(x:ℝ)/Real.sqrt (Real.log (x:ℝ)):=by
  apply (le_div_iff₀ hspos).2
  calc
   _ ≤ c*Real.sqrt (x:ℝ)*Real.sqrt (x:ℝ):=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.log_le_self hx0)) (by positivity)
   _ = c*(x:ℝ):=by rw [mul_assoc,Real.mul_self_sqrt hx0]
 exact hcomparison.trans (le_abs_self _)
end OMA.R_Erdos323_erdos_323_variants_k_eq_2_R1
end R1Part

section H1Part
open Finset Real Filter Topology ArithmeticFunction
open scoped Asymptotics
namespace MV
lemma rearr (N:ℕ) (F:ℕ→ℕ→ℝ) :
   ∑ n∈Ioc 0 N,∑ d ∈ n.divisors,F d (n/d) =
     ∑ d∈Ioc 0 N,∑ m∈Ioc 0 (N/d),F d m:=by
 rw [Finset.sum_comm' (t':=Ioc 0 N) (s':=fun d=>(Ioc 0 N).filter (d ∣ ·))]
 · apply Finset.sum_congr rfl
   intro d hd
   have hd0:0 < d:=by simp only [mem_Ioc] at hd;omega
   symm
   apply Finset.sum_nbij' (fun m=>d*m) (fun n=>n/d)
   · intro m hm
     simp only [mem_Ioc,mem_filter] at hm ⊢;refine ⟨⟨Nat.mul_pos hd0 hm.1,?_⟩,dvd_mul_right _ _⟩;have:=(Nat.le_div_iff_mul_le hd0).1 hm.2;linarith [Nat.mul_comm m d]
   · intro n hn
     simp only [mem_Ioc,mem_filter] at hn ⊢;obtain ⟨⟨h1,h2⟩,k,rfl⟩:=hn;rw [Nat.mul_div_cancel_left _ hd0];refine ⟨Nat.pos_of_mul_pos_left h1 |> fun h=>?_,?_⟩
     · rcases Nat.eq_zero_or_pos k with hk | hk
       · subst hk;simp at h1
       · exact hk
     · rw [Nat.le_div_iff_mul_le hd0];linarith [Nat.mul_comm k d]
   · intro m _
     simp only [Nat.mul_div_cancel_left _ hd0]
   · intro n hn
     simp only [mem_filter] at hn;exact Nat.mul_div_cancel' hn.2
   · intro m _
     simp only [Nat.mul_div_cancel_left _ hd0]
 · intro n d
   simp only [mem_Ioc,Nat.mem_divisors,mem_filter];constructor
   · rintro ⟨⟨h1,h2⟩,h3,_⟩
     exact ⟨⟨⟨h1,h2⟩,h3⟩,Nat.pos_of_dvd_of_pos h3 h1,(Nat.le_of_dvd h1 h3).trans h2⟩
   · rintro ⟨⟨⟨h1,h2⟩,h3⟩,_,_⟩
     exact ⟨⟨h1,h2⟩,h3,by omega⟩
lemma rearr' (N:ℕ) (F:ℕ→ℕ→ℝ) :
  ∑ n∈Ioc 0 N,∑ d ∈ n.divisors,F d (n/d) =
   ∑ m∈Ioc 0 N,∑ d∈Ioc 0 (N/m),F d m:=by
 have h:∀ n∈Ioc 0 N,∑ d ∈ n.divisors,F d (n/d) =
   ∑ e ∈ n.divisors,(fun e k=>F k e) e (n/e):=by
  intro n _;rw [←Nat.sum_div_divisors n (fun e=>F e (n/e))];apply Finset.sum_congr rfl;intro e he
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) (Nat.ne_of_gt (Nat.pos_of_mem_divisors
   (by simpa using he) |> fun _=>by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0] at he
    · exact h0))]
 rw [Finset.sum_congr rfl h,rearr N (fun e k=>F k e)]
lemma abel (c w:ℕ→ℝ) (N:ℕ) :
   ∑ n∈Ioc 0 N,c n*w n=(∑ k∈Ioc 0 N,c k)*w N +
      ∑ n∈Ioc 0 (N-1),(∑ k∈Ioc 0 n,c k)*(w n-w (n+1)):=by
 induction N with
 | zero=>simp
 | succ N ih =>
   rw [Finset.sum_Ioc_succ_top (Nat.zero_le _),ih,Finset.sum_Ioc_succ_top (Nat.zero_le _)];rcases Nat.eq_zero_or_pos N with h0 | h0
   · subst h0;simp
   · have:N+1-1=(N-1)+1:=by omega
     rw [this,Finset.sum_Ioc_succ_top (Nat.zero_le _),Nat.sub_add_cancel h0];ring
lemma sum_log_div_le (N:ℕ):∑ n∈Ioc 0 N,Real.log ((N:ℝ)/n)≤N:=by
 induction N with
 | zero=>simp
 | succ N ih =>
   rw [Finset.sum_Ioc_succ_top (Nat.zero_le _)];rcases Nat.eq_zero_or_pos N with h0 | h0
   · subst h0;simp
   have hN:(0:ℝ)<N:=by exact_mod_cast h0
   have key:∀ n∈Ioc 0 N,Real.log (((N+1:ℕ):ℝ)/n) =
      Real.log ((N:ℝ)/n)+Real.log (((N:ℝ)+1)/N):=by
     intro n hn
     have hn0:(0:ℝ) < n:=by simp only [mem_Ioc] at hn;exact_mod_cast hn.1
     rw [←Real.log_mul (by positivity) (by positivity)]
     congr 1;push_cast;field_simp
   rw [Finset.sum_congr rfl key,Finset.sum_add_distrib,Finset.sum_const,Nat.card_Ioc,nsmul_eq_mul]
   have hl:Real.log (((N:ℝ)+1)/N)≤1/N:=by
     have:=Real.log_le_sub_one_of_pos (show (0:ℝ)<((N:ℝ)+1)/N by positivity)
     have e:((N:ℝ)+1)/N-1=1/N:=by field_simp;ring
     linarith
   have:((N-0:ℕ):ℝ)*Real.log (((N:ℝ)+1)/N)≤1:=by
     simp only [Nat.sub_zero]
     calc (N:ℝ)*Real.log (((N:ℝ)+1)/N)≤N*(1/N) :=
           mul_le_mul_of_nonneg_left hl hN.le
      _ = 1:=by field_simp
   simp only [Nat.cast_add,Nat.cast_one,div_self (by positivity:((N:ℝ)+1)≠0),Real.log_one,add_zero]
   linarith
section PartQ
variable (g:ℕ→ℝ)
noncomputable def Gs (N:ℕ):ℝ:=∑ n∈Ioc 0 N,g n
noncomputable def Ls (N:ℕ):ℝ:=∑ n∈Ioc 0 N,g n/n
noncomputable def Js (N:ℕ):ℝ:=∑ n∈Ioc 0 N,g n/n*Real.log ((N:ℝ)/n)
noncomputable def Psig (N:ℕ):ℝ:=∑ n∈Ioc 0 N,g n * Λ n
noncomputable def S1 (N:ℕ):ℝ:=∑ n∈Ioc 0 N,g n * Λ n/n
variable {g}
lemma log_split {N n:ℕ} (hn:0 < n) (hN:n≤N) :
  Real.log N=Real.log n+Real.log ((N:ℝ)/n):=by
 have hn':(0:ℝ) < n:=by exact_mod_cast hn
 have hN':(0:ℝ)<N:=by exact_mod_cast (lt_of_lt_of_le hn hN)
 rw [←Real.log_mul hn'.ne' (by positivity)]
 congr 1;field_simp
lemma I2 (hmul:∀ m n,g (m*n)=g m*g n) (N:ℕ) :
  Gs g N*Real.log N=∑ n∈Ioc 0 N,g n*Real.log ((N:ℝ)/n) +
   ∑ m∈Ioc 0 N,g m*Psig g (N/m):=by
 have h1:Gs g N*Real.log N=∑ n∈Ioc 0 N,g n*Real.log n +
   ∑ n∈Ioc 0 N,g n*Real.log ((N:ℝ)/n):=by
  unfold Gs;rw [Finset.sum_mul,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro n hn;simp only [mem_Ioc] at hn;rw [log_split hn.1 hn.2];ring
 have h2:∑ n∈Ioc 0 N,g n*Real.log n =
   ∑ n∈Ioc 0 N,∑ d ∈ n.divisors,g d * Λ d*g (n/d):=by
  apply Finset.sum_congr rfl;intro n _;rw [←vonMangoldt_sum,Finset.mul_sum];apply Finset.sum_congr rfl;intro d hd
  have:g n=g d*g (n/d):=by rw [←hmul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  rw [this];ring
 rw [h1,h2,rearr' N (fun d m=>g d * Λ d*g m),add_comm];congr 1;apply Finset.sum_congr rfl;intro m _;unfold Psig;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro d _;ring
lemma I1 (hmul:∀ m n,g (m*n)=g m*g n) (N:ℕ) :
  Ls g N*Real.log N=Js g N+∑ m∈Ioc 0 N,g m/m*S1 g (N/m):=by
 have h1:Ls g N*Real.log N=∑ n∈Ioc 0 N,g n/n*Real.log n+Js g N:=by
  unfold Ls Js;rw [Finset.sum_mul,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro n hn;simp only [mem_Ioc] at hn;rw [log_split hn.1 hn.2];ring
 have h2:∑ n∈Ioc 0 N,g n/n*Real.log n =
   ∑ n∈Ioc 0 N,∑ d ∈ n.divisors,g d * Λ d/d*(g (n/d)/((n/d:ℕ):ℝ)):=by
  apply Finset.sum_congr rfl;intro n hn;simp only [mem_Ioc] at hn;rw [←vonMangoldt_sum,Finset.mul_sum];apply Finset.sum_congr rfl;intro d hd;have hdn:=Nat.dvd_of_mem_divisors hd;have hd0:(d:ℝ)≠0:=Nat.cast_ne_zero.2 (Nat.pos_of_mem_divisors hd).ne'
  have:g n=g d*g (n/d):=by rw [←hmul,Nat.mul_div_cancel' hdn]
  have hn0:(n:ℝ)≠0:=Nat.cast_ne_zero.2 (by omega)
  rw [this,Nat.cast_div hdn hd0];field_simp
 rw [h1,h2,rearr' N (fun d m=>g d * Λ d/d*(g m/(m:ℝ))),add_comm];congr 1;apply Finset.sum_congr rfl;intro m _;unfold S1;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro d _;ring
lemma div_cast_bounds {N m:ℕ} (hm:0 < m) (hmN:m≤N) :
  1≤N/m∧((N/m:ℕ):ℝ)≤(N:ℝ)/m∧(N:ℝ)/m≤2*((N/m:ℕ):ℝ):=by
 have hq:1≤N/m:=(Nat.le_div_iff_mul_le hm).2 (by simpa using hmN)
 refine ⟨hq,Nat.cast_div_le,?_⟩;have hlt:=Nat.lt_div_mul_add (a:=N) hm
 have hm':(0:ℝ) < m:=by exact_mod_cast hm
 rw [div_le_iff₀ hm']
 have:(N:ℝ)<((N/m:ℕ):ℝ)*m+m:=by exact_mod_cast hlt
 have hq':(1:ℝ)≤((N/m:ℕ):ℝ):=by exact_mod_cast hq
 nlinarith
lemma log_div_cast_bounds {N m:ℕ} (hm:0 < m) (hmN:m≤N) :
   0≤Real.log ((N:ℝ)/m)-Real.log ((N/m:ℕ):ℝ) ∧
    Real.log ((N:ℝ)/m)-Real.log ((N/m:ℕ):ℝ)≤Real.log 2:=by
 obtain ⟨hq,h1,h2⟩:=div_cast_bounds hm hmN
 have hq':(0:ℝ)<((N/m:ℕ):ℝ):=by exact_mod_cast hq
 constructor
 · linarith [Real.log_le_log hq' h1]
 · have:=Real.log_le_log (lt_of_lt_of_le hq' h1) h2
   rw [Real.log_mul (by norm_num) hq'.ne'] at this
   linarith
lemma A1 (hmul:∀ m n,g (m*n)=g m*g n) (hg0:∀ n,0 ≤ g n) {τ C:ℝ} (hτ : 0 ≤ τ)
  (hS:∀ n,0 < n → |S1 g n - τ * Real.log n| ≤ C) (N:ℕ) :
  |Ls g N*Real.log N-(1 + τ)*Js g N| ≤ (C + τ * Real.log 2)*Ls g N:=by
 have e:Ls g N*Real.log N-(1 + τ)*Js g N =
   ∑ m∈Ioc 0 N,g m/m*(S1 g (N/m) - τ * Real.log ((N:ℝ)/m)):=by
  rw [I1 hmul];unfold Js
  have:∑ m∈Ioc 0 N,g m/m*(S1 g (N/m) - τ * Real.log ((N:ℝ)/m))=∑ m∈Ioc 0 N,g m/m*S1 g (N/m) -
     τ * ∑ m∈Ioc 0 N,g m/m*Real.log ((N:ℝ)/m):=by
   rw [Finset.mul_sum,←Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro i _;ring
  rw [this];ring
 rw [e];unfold Ls;rw [Finset.mul_sum];refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_);intro m hm;simp only [mem_Ioc] at hm;have hw:0 ≤ g m/m:=div_nonneg (hg0 m) (Nat.cast_nonneg _);rw [abs_mul,abs_of_nonneg hw,mul_comm (C + τ * Real.log 2)];apply mul_le_mul_of_nonneg_left _ hw;obtain ⟨hl1,hl2⟩:=log_div_cast_bounds hm.1 hm.2;have hq:=(div_cast_bounds hm.1 hm.2).1;have:=hS (N/m) hq
 have e2:S1 g (N/m) - τ * Real.log ((N:ℝ)/m)=(S1 g (N/m) - τ * Real.log ((N/m:ℕ):ℝ)) -
    τ * (Real.log ((N:ℝ)/m)-Real.log ((N/m:ℕ):ℝ)):=by ring
 rw [e2];refine (abs_sub _ _).trans ?_;rw [abs_of_nonneg (mul_nonneg hτ hl1)];nlinarith
lemma A2 (hg0:∀ n,0 ≤ g n) (N:ℕ) :
   Real.log 2*Ls g N≤Js g (2*N)-Js g N ∧
     Js g (2*N)-Js g N≤Real.log 2*Ls g (2*N):=by
 rcases Nat.eq_zero_or_pos N with h0 | hN
 · subst h0;simp [Ls,Js]
 have hNr:(0:ℝ)<N:=by exact_mod_cast hN
 have split:∀ f:ℕ→ℝ,∑ n∈Ioc 0 (2*N),f n=∑ n∈Ioc 0 N,f n+∑ n∈Ioc N (2*N),f n:=fun f =>
   (Finset.sum_Ioc_consecutive f (Nat.zero_le N) (by omega)).symm
 have hJ2:Js g (2*N)=Real.log 2*Ls g N+Js g N +
     ∑ n∈Ioc N (2*N),g n/n*Real.log (((2*N:ℕ):ℝ)/n):=by
   unfold Js Ls;rw [split,Finset.mul_sum,←Finset.sum_add_distrib];congr 1;apply Finset.sum_congr rfl;intro n hn;simp only [mem_Ioc] at hn
   have hn0:(0:ℝ) < n:=by exact_mod_cast hn.1
   rw [show (((2*N:ℕ):ℝ)/n)=2*((N:ℝ)/n) by push_cast;ring,Real.log_mul (by norm_num) (by positivity)]
   ring
 have hL2:Ls g (2*N)=Ls g N+∑ n∈Ioc N (2*N),g n/n:=by unfold Ls;rw [split]
 have bnd:∀ n∈Ioc N (2*N),0 ≤ g n/n*Real.log (((2*N:ℕ):ℝ)/n) ∧
     g n/n*Real.log (((2*N:ℕ):ℝ)/n)≤Real.log 2*(g n/n):=by
   intro n hn;simp only [mem_Ioc] at hn
   have hn0:(0:ℝ) < n:=by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hn.1)
   have hw:0 ≤ g n/n:=div_nonneg (hg0 n) hn0.le
   have h1:(1:ℝ)≤((2*N:ℕ):ℝ)/n:=by rw [le_div_iff₀ hn0];exact_mod_cast (by omega:1*n≤2*N)
   have h2:((2*N:ℕ):ℝ)/n≤2:=by
     rw [div_le_iff₀ hn0];push_cast
     have:(N:ℝ) < n:=by exact_mod_cast hn.1
     linarith
   constructor
   · exact mul_nonneg hw (Real.log_nonneg h1)
   · rw [mul_comm (Real.log 2)]
     exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h2) hw
 have s1:=Finset.sum_nonneg (fun n hn=>(bnd n hn).1);have s2:=Finset.sum_le_sum (fun n hn=>(bnd n hn).2);rw [←Finset.mul_sum] at s2;constructor
 · rw [hJ2];linarith
 · rw [hJ2,hL2];nlinarith [Real.log_pos (by norm_num:(1:ℝ)<2)]
end PartQ
lemma ode_lower (x c σ : ℝ) (hx:1 ≤ x) (hc:0 ≤ c) (hσ : 0 < σ) :
  -(2 * σ * (c + σ))/x^2 ≤ σ / (x+c + σ) - σ / x:=by
 have hx0:0 < x:=by linarith
 have e : σ / (x+c + σ) - σ / x=-(σ * (c + σ))/(x*(x+c + σ)):=by field_simp;ring
 rw [e,div_le_div_iff₀ (by positivity) (by positivity)]
 have:0 ≤ σ * (c + σ):=by positivity
 nlinarith [mul_nonneg this (mul_nonneg hx0.le (by linarith:0 ≤ x+c + σ)),mul_nonneg this (mul_nonneg hx0.le hx0.le),mul_nonneg this (mul_nonneg hx0.le hc),mul_nonneg this (mul_nonneg hx0.le hσ.le)]
lemma ode_upper (x c σ : ℝ) (hx:1 ≤ x) (hc:0 ≤ c) (hσ : 0 < σ)
  (hk:2*(c + σ) ≤ x+1) :
  σ / (x+1-c - σ) - σ / (x+1)≤2 * σ * (c + σ)/x^2:=by
 have hp:0 < x+1-c - σ := by linarith
 have e : σ / (x+1-c - σ) - σ / (x+1) = σ * (c + σ)/((x+1-c - σ)*(x+1)):=by field_simp;ring
 rw [e,div_le_div_iff₀ (by positivity) (by positivity)]
 have h1:(x+1)/2 ≤ x+1-c - σ := by linarith
 have h2:x^2≤(x+1-c - σ)*(x+1)*2:=by nlinarith
 have:0 ≤ σ * (c + σ):=by positivity
 nlinarith [mul_le_mul_of_nonneg_left h2 this]
lemma log_succ_div_bounds (k:ℕ) (hk:1 ≤ k) :
   1/((k:ℝ)+1)≤Real.log ((k:ℝ)+1)-Real.log k ∧
    Real.log ((k:ℝ)+1)-Real.log k≤1/k:=by
 have hk0:(0:ℝ) < k:=by exact_mod_cast hk
 rw [←Real.log_div (by positivity) hk0.ne']
 constructor
 · have:=Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<((k:ℝ)+1)/k by positivity)
   have e:1-(((k:ℝ)+1)/k)⁻¹ = 1/((k:ℝ)+1):=by field_simp;ring
   linarith
 · have:=Real.log_le_sub_one_of_pos (show (0:ℝ)<((k:ℝ)+1)/k by positivity)
   have e:((k:ℝ)+1)/k-1=1/k:=by field_simp;ring
   linarith
lemma ode (j l:ℕ→ℝ) (σ h C:ℝ) (hσ : 0 < σ) (hh:0 < h) (hC:0≤C)
  (hj:∀ k,1 ≤ k→0 < j k) (hl:∀ k,0 ≤ l k)
  (hE:∀ k,1 ≤ k → |l k*(k*h) - σ * j k| ≤ C*l k)
  (hD:∀ k,1 ≤ k → h*l k ≤ j (k+1)-j k ∧ j (k+1)-j k ≤ h*l (k+1)) :
  ∃ A:ℝ,Tendsto (fun k:ℕ=>Real.log (j k) - σ * Real.log k) atTop (𝓝 A):=by
 set c:=C/h with hc;have hc0:0 ≤ c:=div_nonneg hC hh.le;set K:=2 * σ * (c + σ) with hK;obtain ⟨k0,hk0⟩:=exists_nat_ge (2*(c + σ)+1)
 have hk01:1 ≤ k0:=by
  have:(1:ℝ) ≤ k0:=by linarith [show 0≤2*(c + σ) by positivity]
  exact_mod_cast this
 set a:ℕ→ℝ:=fun k=>Real.log (j k) - σ * Real.log k with ha
 have step:∀ k,k0 ≤ k → |a (k+1)-a k| ≤ K/(k:ℝ)^2:=by
  intro k hk;have hk1:1 ≤ k:=le_trans hk01 hk
  have hkr:(1:ℝ) ≤ k:=by exact_mod_cast hk1
  have hkr0:(k0:ℝ) ≤ k:=by exact_mod_cast hk
  have hjk:=hj k hk1
  have hjk1:=hj (k+1) (by omega)
  obtain ⟨hD1,hD2⟩:=hD k hk1;have hE0:=abs_le.1 (hE k hk1)
  have hE1:=abs_le.1 (hE (k+1) (by omega))
  push_cast at hE1;obtain ⟨lb,ub⟩:=log_succ_div_bounds k hk1
  have eA:a (k+1)-a k=Real.log (j (k+1)/j k) -
    σ * (Real.log ((k:ℝ)+1)-Real.log k):=by
   simp only [ha];push_cast;rw [Real.log_div hjk1.ne' hjk.ne'];ring
  rw [eA,abs_le];constructor
  ·
   have hlk : σ * j k ≤ l k*(k*h+C):=by nlinarith
   have hratio:1 + σ / (k+c) ≤ j (k+1)/j k:=by
    rw [le_div_iff₀ hjk]
    have hkc:0<(k:ℝ)+c:=by linarith
    have : σ / (k+c)*j k ≤ h*l k:=by
     rw [div_mul_eq_mul_div,div_le_iff₀ hkc]
     have:h*l k*(k+c)=l k*(k*h+C):=by rw [hc];field_simp
     rw [this];linarith
    nlinarith
   have hpos:0<1 + σ / (k+c):=by positivity
   have hlog:=Real.one_sub_inv_le_log_of_pos hpos;have hlog2:=Real.log_le_log hpos hratio
   have e1:1-(1 + σ / (k+c))⁻¹ = σ / (k+c + σ):=by field_simp;ring
   have:=ode_lower k c σ hkr hc0 hσ
   have hmul : σ * (Real.log ((k:ℝ)+1)-Real.log k) ≤ σ / k:=by
    have:=mul_le_mul_of_nonneg_left ub hσ.le
    rwa [mul_one_div] at this
   rw [hK,←neg_div];linarith
  ·
   have hpos:0<(k:ℝ)+1-c - σ := by linarith
   have hl1:l (k+1)*(((k:ℝ)+1)*h-C) ≤ σ * j (k+1):=by nlinarith
   have hratio:j (k+1)/j k≤((k:ℝ)+1-c)/((k:ℝ)+1-c - σ):=by
    rw [div_le_div_iff₀ hjk hpos]
    have hkc:0<(k:ℝ)+1-c:=by linarith
    have:h*l (k+1)*((k:ℝ)+1-c) ≤ σ * j (k+1):=by
     have e:h*l (k+1)*((k:ℝ)+1-c)=l (k+1)*(((k:ℝ)+1)*h-C):=by rw [hc];field_simp
     rw [e];exact hl1
    nlinarith
   have hlog:=Real.log_le_sub_one_of_pos (show 0<((k:ℝ)+1-c)/((k:ℝ)+1-c - σ)
    by apply div_pos <;> linarith)
   have hlog2:=Real.log_le_log (div_pos hjk1 hjk) hratio
   have e1:((k:ℝ)+1-c)/((k:ℝ)+1-c - σ)-1 = σ / ((k:ℝ)+1-c - σ):=by field_simp;ring
   have:=ode_upper k c σ hkr hc0 hσ (by linarith)
   have hmul : σ / ((k:ℝ)+1) ≤ σ * (Real.log ((k:ℝ)+1)-Real.log k):=by
    have:=mul_le_mul_of_nonneg_left lb hσ.le
    rwa [mul_one_div] at this
   rw [hK];linarith
 have hsum:Summable (fun n:ℕ=>K/((n:ℝ)+1)^2):=by
  have:=(summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num:1<2))
  have:=this.mul_left K;refine this.congr (fun n=>?_);push_cast;ring
 have hcs:CauchySeq (fun n=>a (n+k0)):=by
  apply cauchySeq_of_dist_le_of_summable _ _ hsum;intro n;rw [Real.dist_eq,abs_sub_comm]
  have:=step (n+k0) (by omega)
  rw [show n+k0+1=n.succ+k0 by omega] at this
  refine this.trans ?_
  have hK0:0≤K:=by positivity
  apply div_le_div_of_nonneg_left hK0 (by positivity)
  have:(n:ℝ)+1≤((n+k0:ℕ):ℝ):=by push_cast;exact_mod_cast (by omega:n+1 ≤ n+k0)
  nlinarith
 obtain ⟨A,hA⟩:=cauchySeq_tendsto_of_complete hcs;exact ⟨A,(tendsto_add_atTop_iff_nat k0).1 hA⟩
lemma ode2 (j l:ℕ→ℝ) (σ h C:ℝ) (hσ : 0 < σ) (hh:0 < h) (hC:0≤C)
  (hj:∀ k,1 ≤ k→0 < j k) (hl:∀ k,0 ≤ l k)
  (hE:∀ k,1 ≤ k → |l k*(k*h) - σ * j k| ≤ C*l k)
  (hD:∀ k,1 ≤ k → h*l k ≤ j (k+1)-j k ∧ j (k+1)-j k ≤ h*l (k+1)) :
  ∃ lam:ℝ,0 < lam∧Tendsto (fun k:ℕ=>l k/(k:ℝ)^(σ - 1)) atTop (𝓝 lam):=by
 obtain ⟨A,hA⟩:=ode j l σ h C hσ hh hC hj hl hE hD
 have hJ:Tendsto (fun k:ℕ=>j k/(k:ℝ) ^ σ) atTop (𝓝 (Real.exp A)):=by
  refine (Real.continuous_exp.tendsto A).comp hA |>.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0:(0:ℝ) < k:=by exact_mod_cast hk
  simp only [Function.comp];rw [Real.exp_sub,Real.exp_log (hj k hk),Real.rpow_def_of_pos hk0,mul_comm]
 have hlo:Tendsto (fun k:ℕ=>σ / (h+C/k)) atTop (𝓝 (σ / h)):=by
  have:=(tendsto_const_div_atTop_nhds_zero_nat C).const_add h;rw [add_zero] at this;exact (tendsto_const_nhds (x := σ)).div this hh.ne'
 have hhi:Tendsto (fun k:ℕ=>σ / (h-C/k)) atTop (𝓝 (σ / h)):=by
  have:=(tendsto_const_div_atTop_nhds_zero_nat C).const_sub h;rw [sub_zero] at this;exact (tendsto_const_nhds (x := σ)).div this hh.ne'
 have hR:Tendsto (fun k:ℕ=>l k*k/j k) atTop (𝓝 (σ / h)):=by
  obtain ⟨k1,hk1⟩:=exists_nat_gt (C/h);apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0:(0:ℝ) < k:=by exact_mod_cast hk
    have hjk:=hj k hk;have hE0:=abs_le.1 (hE k hk)
    have e : σ / (h+C/k) = σ * k/(k*h+C):=by field_simp
    rw [e,div_le_div_iff₀ (by positivity) hjk]
    nlinarith
  · filter_upwards [eventually_ge_atTop (max 1 k1)] with k hk
    have hk':1 ≤ k:=le_trans (le_max_left _ _) hk
    have hk0:(0:ℝ) < k:=by exact_mod_cast hk'
    have hkk:(k1:ℝ) ≤ k:=by exact_mod_cast le_trans (le_max_right _ _) hk
    have hpos:0<(k:ℝ)*h-C:=by
     have:=(div_lt_iff₀ hh).1 (lt_of_lt_of_le hk1 hkk);linarith
    have hjk:=hj k hk';have hE0:=abs_le.1 (hE k hk')
    have e : σ / (h-C/k) = σ * k/(k*h-C):=by
     have:h-C/k=(k*h-C)/k:=by field_simp
     rw [this];field_simp
    rw [e,div_le_div_iff₀ hjk hpos];nlinarith
 refine ⟨Real.exp A*(σ / h),by positivity,(hJ.mul hR).congr' ?_⟩
 filter_upwards [eventually_ge_atTop 1] with k hk
 have hk0:(0:ℝ) < k:=by exact_mod_cast hk
 have hjk:=hj k hk;rw [Real.rpow_sub_one hk0.ne'];have:(0:ℝ)<(k:ℝ) ^ σ := Real.rpow_pos_of_pos hk0 σ;field_simp
lemma tendsto_nat_log_two:Tendsto (Nat.log 2) atTop atTop:=tendsto_atTop_atTop.2 fun b=>⟨2^b,fun _ hN=>Nat.le_log_of_pow_le (by norm_num) hN⟩
lemma interp (F:ℕ→ℝ) (hF:Monotone F) (hF0:∀ n,0≤F n) (τ lam:ℝ) (hτ : 0 < τ)
   (hlim:Tendsto (fun k:ℕ=>F (2^k)/(k:ℝ) ^ τ) atTop (𝓝 lam)) :
   Tendsto (fun N:ℕ=>F N/(Real.log N) ^ τ) atTop (𝓝 (lam/(Real.log 2) ^ τ)):=by
 set h:=Real.log 2 with hhdef
 have hh:0 < h:=Real.log_pos (by norm_num)
 have hhτ : 0 < h ^ τ := Real.rpow_pos_of_pos hh τ
 have hratio:Tendsto (fun k:ℕ=>(((k:ℝ)+1)/k) ^ τ) atTop (𝓝 1):=by
   have:Tendsto (fun k:ℕ=>((k:ℝ)+1)/k) atTop (𝓝 1):=by
    have:=(tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_add 1;rw [add_zero] at this;refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0:(0:ℝ) < k:=by exact_mod_cast hk
    field_simp
   simpa using this.rpow_const (Or.inl one_ne_zero)
 have hratio':Tendsto (fun k:ℕ=>((k:ℝ)/(k+1)) ^ τ) atTop (𝓝 1):=by
   have:=hratio.inv₀ one_ne_zero;rw [inv_one] at this;refine this.congr' ?_
   filter_upwards [eventually_ge_atTop 1] with k hk
   have hk0:(0:ℝ) < k:=by exact_mod_cast hk
   rw [←Real.inv_rpow (by positivity),inv_div]
 have hlim1:Tendsto (fun k:ℕ=>F (2^(k+1))/((k:ℝ)+1) ^ τ) atTop (𝓝 lam):=by
   have:=(tendsto_add_atTop_iff_nat 1).2 hlim;simpa using this
 set U:ℕ→ℝ:=fun k=>F (2^(k+1))/((k:ℝ)*h) ^ τ with hU;set W:ℕ→ℝ:=fun k=>F (2^k)/(((k:ℝ)+1)*h) ^ τ with hW
 have hUlim:Tendsto U atTop (𝓝 (lam/h ^ τ)):=by
   have:=(hlim1.mul hratio).div_const (h ^ τ);rw [mul_one] at this;refine this.congr' ?_
   filter_upwards [eventually_ge_atTop 1] with k hk
   have hk0:(0:ℝ) < k:=by exact_mod_cast hk
   simp only [hU]
   rw [Real.mul_rpow hk0.le hh.le,Real.div_rpow (by positivity) hk0.le]
   have:(0:ℝ)<(k:ℝ) ^ τ := Real.rpow_pos_of_pos hk0 τ
   have:(0:ℝ)<((k:ℝ)+1) ^ τ := Real.rpow_pos_of_pos (by positivity) τ
   field_simp
 have hWlim:Tendsto W atTop (𝓝 (lam/h ^ τ)):=by
   have:=(hlim.mul hratio').div_const (h ^ τ);rw [mul_one] at this;refine this.congr' ?_
   filter_upwards [eventually_ge_atTop 1] with k hk
   have hk0:(0:ℝ) < k:=by exact_mod_cast hk
   simp only [hW]
   rw [Real.mul_rpow (by positivity) hh.le,Real.div_rpow hk0.le (by positivity)]
   have:(0:ℝ)<(k:ℝ) ^ τ := Real.rpow_pos_of_pos hk0 τ
   have:(0:ℝ)<((k:ℝ)+1) ^ τ := Real.rpow_pos_of_pos (by positivity) τ
   field_simp
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hWlim.comp tendsto_nat_log_two)
   (hUlim.comp tendsto_nat_log_two)
 · filter_upwards [eventually_ge_atTop 2] with N hN
   set k:=Nat.log 2 N
   have h1:2^k≤N:=Nat.pow_log_le_self 2 (by omega)
   have h2:N<2^(k+1):=Nat.lt_pow_succ_log_self (by norm_num) N
   have hN0:(0:ℝ)<N:=by exact_mod_cast (by omega:0<N)
   have hlogN:Real.log N≤((k:ℝ)+1)*h:=by
    have:(N:ℝ)≤(2:ℝ)^(k+1):=by exact_mod_cast h2.le
    have:=Real.log_le_log hN0 this;rw [Real.log_pow] at this;push_cast at this;linarith
   have hlogpos:0<Real.log N:=Real.log_pos (by exact_mod_cast (by omega:1<N))
   simp only [Function.comp,hW];apply div_le_div₀ (hF0 _) (hF h1) (Real.rpow_pos_of_pos hlogpos τ);exact Real.rpow_le_rpow hlogpos.le hlogN hτ.le
 · filter_upwards [eventually_ge_atTop 2] with N hN
   set k:=Nat.log 2 N
   have hk1:1 ≤ k:=Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
   have h1:2^k≤N:=Nat.pow_log_le_self 2 (by omega)
   have h2:N<2^(k+1):=Nat.lt_pow_succ_log_self (by norm_num) N
   have hk0:(0:ℝ) < k:=by exact_mod_cast hk1
   have hlogN:(k:ℝ)*h≤Real.log N:=by
    have:(2:ℝ)^k≤(N:ℝ):=by exact_mod_cast h1
    have:=Real.log_le_log (by positivity) this
    rw [Real.log_pow] at this;linarith
   simp only [Function.comp,hU]
   apply div_le_div₀ (hF0 _) (hF h2.le) (Real.rpow_pos_of_pos (by positivity) τ)
   exact Real.rpow_le_rpow (by positivity) hlogN hτ.le
section PartQ2
variable {g:ℕ→ℝ}
lemma Ls_nonneg (hg0:∀ n,0 ≤ g n) (N:ℕ):0≤Ls g N:=Finset.sum_nonneg fun n _=>div_nonneg (hg0 n) (Nat.cast_nonneg _)
lemma Ls_mono (hg0:∀ n,0 ≤ g n):Monotone (Ls g):=by
 intro a b hab
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hab)
  (fun n _ _=>div_nonneg (hg0 n) (Nat.cast_nonneg _))
lemma Js_pos (hg0:∀ n,0 ≤ g n) (hg1:g 1=1) {N:ℕ} (hN:2≤N):0<Js g N:=by
 have hmem:1∈Ioc 0 N:=by simp;omega
 refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f:=fun n=>g n/n*Real.log ((N:ℝ)/n))
   ?_ hmem)
 · simp only [hg1,Nat.cast_one,div_one,one_mul]
   exact Real.log_pos (by exact_mod_cast (by omega:1<N))
 · intro n hn
   simp only [mem_Ioc] at hn
   have hn0:(0:ℝ) < n:=by exact_mod_cast hn.1
   apply mul_nonneg (div_nonneg (hg0 n) hn0.le);apply Real.log_nonneg;rw [le_div_iff₀ hn0,one_mul];exact_mod_cast hn.2
lemma L_asymp (hmul:∀ m n,g (m*n)=g m*g n) (hg0:∀ n,0 ≤ g n) (hg1:g 1=1)
  {τ C:ℝ} (hτ : 0 < τ) (hS:∀ n,0 < n → |S1 g n - τ * Real.log n| ≤ C) :
  ∃ lam:ℝ,0 < lam∧Tendsto (fun N:ℕ=>Ls g N/(Real.log N) ^ τ) atTop (𝓝 lam):=by
 have hC:0≤C:=le_trans (abs_nonneg _) (hS 1 one_pos);set h:=Real.log 2 with hhdef
 have hh:0 < h:=Real.log_pos (by norm_num)
 obtain ⟨lam1,hlam1,hlim⟩:=ode2 (fun k=>Js g (2^k)) (fun k=>Ls g (2^k)) (1 + τ) h
  (C + τ * h) (by linarith) hh (by positivity)
  (fun k hk=>Js_pos hg0 hg1 (by
   calc 2=2^1:=by norm_num
    _ ≤ 2^k:=Nat.pow_le_pow_right (by norm_num) hk))
  (fun k=>Ls_nonneg hg0 _)
  (fun k _=>by
   have:=A1 hmul hg0 hτ.le hS (2^k);simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at this
   convert this using 2)
  (fun k _=>by
   have:=A2 hg0 (2^k)
   rw [show 2*2^k=2^(k+1) by ring] at this
   exact this)
 rw [show 1 + τ - 1 = τ by ring] at hlim
 exact ⟨lam1/h ^ τ,div_pos hlam1 (Real.rpow_pos_of_pos hh τ),interp (Ls g) (Ls_mono hg0) (Ls_nonneg hg0) τ lam1 hτ hlim⟩
lemma Psig_mono (hg0:∀ n,0 ≤ g n):Monotone (Psig g):=by
 intro a b hab
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hab)
  (fun n _ _=>mul_nonneg (hg0 n) vonMangoldt_nonneg)
lemma Psig_nonneg (hg0:∀ n,0 ≤ g n) (N:ℕ):0≤Psig g N:=Finset.sum_nonneg fun n _=>mul_nonneg (hg0 n) vonMangoldt_nonneg
lemma Gs_le (hg1:∀ n,g n≤1) (N:ℕ):Gs g N≤N:=by
 unfold Gs
 calc ∑ n∈Ioc 0 N,g n≤∑ n∈Ioc 0 N,(1:ℝ):=Finset.sum_le_sum fun n _=>hg1 n
  _ = N:=by simp
lemma G_bound (hmul:∀ m n,g (m*n)=g m*g n) (hg0:∀ n,0 ≤ g n)
  (hg1:∀ n,g n≤1) {τ ε B0:ℝ} {Y:ℕ} (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
  (hY:∀ q,Y ≤ q → |Psig g q - τ * q| ≤ ε * q) (hB:∀ q,q≤Y → |Psig g q - τ * q| ≤ B0)
  (N:ℕ) :
  |Gs g N*Real.log N - τ * N*Ls g N| ≤ N + ε * N*Ls g N+(B0 + τ)*N:=by
 rw [I2 hmul]
 have e : τ * N*Ls g N=∑ m∈Ioc 0 N,g m*(τ * ((N:ℝ)/m)):=by unfold Ls;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro m _;ring
 rw [e,add_sub_assoc,←Finset.sum_sub_distrib]
 have h1:0≤∑ n∈Ioc 0 N,g n*Real.log ((N:ℝ)/n) ∧
    ∑ n∈Ioc 0 N,g n*Real.log ((N:ℝ)/n)≤N:=by
  have hl:∀ n∈Ioc 0 N,0≤Real.log ((N:ℝ)/n):=by
    intro n hn;simp only [mem_Ioc] at hn
    have hn0:(0:ℝ) < n:=by exact_mod_cast hn.1
    apply Real.log_nonneg;rw [le_div_iff₀ hn0,one_mul];exact_mod_cast hn.2
  constructor
  · exact Finset.sum_nonneg fun n hn=>mul_nonneg (hg0 n) (hl n hn)
  · refine le_trans (Finset.sum_le_sum fun n hn=>?_) (sum_log_div_le N)
    calc g n*Real.log ((N:ℝ)/n)≤1*Real.log ((N:ℝ)/n) :=
          mul_le_mul_of_nonneg_right (hg1 n) (hl n hn)
      _ = _ := one_mul _
 have hB0:0≤B0:=le_trans (abs_nonneg _) (hB 0 (Nat.zero_le _))
 have h2 : |∑ m∈Ioc 0 N,(g m*Psig g (N/m)-g m*(τ * ((N:ℝ)/m)))| ≤
    ε * N*Ls g N+(B0 + τ)*N:=by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum:∑ m∈Ioc 0 N,g m*(ε * ((N:ℝ)/m)+(B0 + τ)) ≤
      ε * N*Ls g N+(B0 + τ)*N:=by
    have:∑ m∈Ioc 0 N,g m*(ε * ((N:ℝ)/m)+(B0 + τ)) =
       ε * N*Ls g N+(B0 + τ)*Gs g N:=by
      unfold Ls Gs;rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro m _;ring
    rw [this];nlinarith [Gs_le hg1 N]
  refine le_trans (Finset.sum_le_sum fun m hm=>?_) hsum;simp only [mem_Ioc] at hm;obtain ⟨hq,hq1,hq2⟩:=div_cast_bounds hm.1 hm.2;set q:=N/m;rw [←mul_sub,abs_mul,abs_of_nonneg (hg0 m)];apply mul_le_mul_of_nonneg_left _ (hg0 m)
  have hfrac:(N:ℝ)/m-q≤1:=by
    have hm':(0:ℝ) < m:=by exact_mod_cast hm.1
    have hlt:=Nat.lt_div_mul_add (a:=N) hm.1
    have:(N:ℝ)<(q:ℝ)*m+m:=by exact_mod_cast hlt
    rw [div_sub' hm'.ne',div_le_iff₀ hm'];linarith
  have e2:Psig g q - τ * ((N:ℝ)/m)=(Psig g q - τ * q) - τ * ((N:ℝ)/m-q):=by ring
  rw [e2];refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg hτ (by linarith))]
  have hmain : |Psig g q - τ * q| ≤ ε * ((N:ℝ)/m)+B0:=by
    rcases le_total Y q with hYq | hqY
    · have:=hY q hYq
      have : ε * (q:ℝ) ≤ ε * ((N:ℝ)/m):=mul_le_mul_of_nonneg_left hq1 hε;linarith
    · have:=hB q hqY
      have:0 ≤ ε * ((N:ℝ)/m):=by positivity
      linarith
  nlinarith
 have:=abs_add_le (∑ n∈Ioc 0 N,g n*Real.log ((N:ℝ)/n))
  (∑ m∈Ioc 0 N,(g m*Psig g (N/m)-g m*(τ * ((N:ℝ)/m))))
 rw [abs_of_nonneg h1.1] at this;linarith [h1.2]
lemma G_asymp (hmul:∀ m n,g (m*n)=g m*g n) (hg0:∀ n,0 ≤ g n)
  (hg1:∀ n,g n≤1) {τ lam:ℝ} (hτ : 0 < τ) (hlam:0 < lam)
  (hpsi:Tendsto (fun N:ℕ=>Psig g N/N) atTop (𝓝 τ))
  (hL:Tendsto (fun N:ℕ=>Ls g N/(Real.log N) ^ τ) atTop (𝓝 lam)) :
  Tendsto (fun N:ℕ=>Gs g N/(N*(Real.log N)^(τ - 1))) atTop (𝓝 (τ * lam)):=by
 have hlog:Tendsto (fun N:ℕ=>(Real.log N) ^ τ) atTop atTop:=(tendsto_rpow_atTop hτ).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
 have hLinf:Tendsto (fun N:ℕ=>Ls g N) atTop atTop:=by
  refine (hL.pos_mul_atTop hlam hlog).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have:0<Real.log N:=Real.log_pos (by exact_mod_cast (by omega:1<N))
  have:=Real.rpow_pos_of_pos this τ;field_simp
 have hQ:Tendsto (fun N:ℕ=>Gs g N*Real.log N/(N*Ls g N)) atTop (𝓝 τ):=by
  rw [Metric.tendsto_atTop];intro ε hε
  obtain ⟨Y,hY⟩:=(Metric.tendsto_atTop.1 hpsi) (ε / 3) (by positivity)
  have hY':∀ q,Y ≤ q → |Psig g q - τ * q| ≤ ε / 3*q:=by
   intro q hq;rcases Nat.eq_zero_or_pos q with h0 | hq0
   · subst h0;simp [Psig]
   have hq':(0:ℝ) < q:=by exact_mod_cast hq0
   have:=hY q hq;rw [Real.dist_eq] at this
   have e:Psig g q - τ * q=(Psig g q/q - τ)*q:=by field_simp
   rw [e,abs_mul,abs_of_pos hq'];exact mul_le_mul_of_nonneg_right this.le hq'.le
  set B0:=Psig g Y + τ * Y
  have hB:∀ q,q≤Y → |Psig g q - τ * q| ≤ B0:=by
   intro q hq;have h1:=Psig_nonneg hg0 q;have h2:=Psig_mono hg0 hq
   have h3:(q:ℝ)≤Y:=by exact_mod_cast hq
   have h4:(0:ℝ) ≤ q:=Nat.cast_nonneg _;rw [abs_le];constructor <;> nlinarith
  obtain ⟨N1,hN1⟩:=Filter.eventually_atTop.1 ((tendsto_atTop.1 hLinf) (3*(1+B0 + τ) / ε + 1));refine ⟨max N1 1,fun N hN=>?_⟩;have hN1':=hN1 N (le_trans (le_max_left _ _) hN)
  have hNpos:(0:ℝ)<N:=by exact_mod_cast (lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hN))
  have hB0:0≤B0:=by
   have:=Psig_nonneg hg0 Y;have:(0:ℝ)≤Y:=Nat.cast_nonneg _;positivity
  have hLpos:0<Ls g N:=by
   have:0<3*(1+B0 + τ) / ε + 1:=by positivity
   linarith
  have hb:=G_bound hmul hg0 hg1 hτ.le (by positivity:0 ≤ ε / 3) hY' hB N
  rw [Real.dist_eq]
  have e:Gs g N*Real.log N/(N*Ls g N) - τ = (Gs g N*Real.log N - τ * N*Ls g N)/(N*Ls g N):=by field_simp
  rw [e,abs_div,abs_of_pos (by positivity:(0:ℝ)<N*Ls g N),div_lt_iff₀ (by positivity)]
  have hk:3*(1+B0 + τ) ≤ ε * Ls g N:=by
   have:=(div_le_iff₀ hε).1 (by linarith:3*(1+B0 + τ) / ε ≤ Ls g N)
   linarith
  nlinarith
 refine (hQ.mul hL).congr' ?_
 filter_upwards [eventually_ge_atTop 2,hLinf.eventually_gt_atTop 0] with N hN hLp
 have hlogp:0<Real.log N:=Real.log_pos (by exact_mod_cast (by omega:1<N))
 have hNp:(0:ℝ)<N:=by exact_mod_cast (by omega:0<N)
 rw [Real.rpow_sub_one hlogp.ne'];have:=Real.rpow_pos_of_pos hlogp τ;field_simp
end PartQ2
section PartR
variable (A:Set ℕ)
open Classical in
noncomputable def aI (n:ℕ):ℝ:=if n≠0 ∧ n∈A then 1 else 0
open Classical in
noncomputable def gI (n:ℕ):ℝ:=if n≠0∧∀ p ∈ n.primeFactors,p∈A then 1 else 0
noncomputable def aF:ArithmeticFunction ℝ:=⟨aI A,by simp [aI]⟩
noncomputable def gF:ArithmeticFunction ℝ:=⟨gI A,by simp [gI]⟩
lemma aF_apply (n:ℕ):aF A n=aI A n:=rfl
lemma gF_apply (n:ℕ):gF A n=gI A n:=rfl
variable {A}
lemma gI_key (m n:ℕ) :
   (m*n≠0∧∀ p∈(m*n).primeFactors,p∈A) ↔
     (m≠0∧∀ p ∈ m.primeFactors,p∈A)∧(n≠0∧∀ p ∈ n.primeFactors,p∈A):=by
 constructor
 · rintro ⟨h0,h⟩
   have hm:m≠0:=left_ne_zero_of_mul h0;have hn:n≠0:=right_ne_zero_of_mul h0;rw [Nat.primeFactors_mul hm hn] at h;exact ⟨⟨hm,fun p hp=>h p (Finset.mem_union_left _ hp)⟩,⟨hn,fun p hp=>h p (Finset.mem_union_right _ hp)⟩⟩
 · rintro ⟨⟨hm,h1⟩,⟨hn,h2⟩⟩
   refine ⟨mul_ne_zero hm hn,?_⟩;rw [Nat.primeFactors_mul hm hn];intro p hp;rcases Finset.mem_union.1 hp with hp | hp
   · exact h1 p hp
   · exact h2 p hp
lemma gI_mul (m n:ℕ):gI A (m*n)=gI A m*gI A n:=by
 unfold gI
 rcases em (m≠0∧∀ p ∈ m.primeFactors,p∈A) with h1 | h1 <;>
   rcases em (n≠0∧∀ p ∈ n.primeFactors,p∈A) with h2 | h2
 · rw [if_pos ((gI_key m n).2 ⟨h1,h2⟩),if_pos h1,if_pos h2];ring
 · rw [if_neg (fun h=>h2 ((gI_key m n).1 h).2),if_pos h1,if_neg h2];ring
 · rw [if_neg (fun h=>h1 ((gI_key m n).1 h).1),if_neg h1,if_pos h2];ring
 · rw [if_neg (fun h=>h1 ((gI_key m n).1 h).1),if_neg h1,if_neg h2];ring
lemma gI_one:gI A 1=1:=by simp [gI]
lemma gI_nonneg (n:ℕ):0 ≤ gI A n:=by unfold gI;split_ifs <;> norm_num
lemma gI_le_one (n:ℕ):gI A n≤1:=by unfold gI;split_ifs <;> norm_num
lemma aI_nonneg (n:ℕ):0 ≤ aI A n:=by unfold aI;split_ifs <;> norm_num
lemma aI_le_one (n:ℕ):aI A n≤1:=by unfold aI;split_ifs <;> norm_num
lemma gI_prime {p:ℕ} (hp:p.Prime):gI A p=aI A p:=by
 unfold gI aI;rw [hp.primeFactors];by_cases hpA:p∈A
 · rw [if_pos ⟨hp.ne_zero,fun q hq=>by rw [Finset.mem_singleton.1 hq];exact hpA⟩,if_pos ⟨hp.ne_zero,hpA⟩]
 · rw [if_neg (fun h=>hpA (h.2 p (Finset.mem_singleton_self p))),if_neg (fun h=>hpA h.2)]
lemma gF_mult:(gF A).IsMultiplicative:=⟨by simp [gF_apply,gI_one],fun {m n} _=>by simp only [gF_apply];exact gI_mul m n⟩
lemma aF_mult (h1:1∈A)
   (hA:∀ m n:ℕ,0 < m→0 < n → m.Coprime n→(m*n∈A ↔ m∈A ∧ n∈A)) :
   (aF A).IsMultiplicative:=by
 refine ⟨by simp [aF_apply,aI,h1],fun {m n} hmn=>?_⟩
 simp only [aF_apply,aI];rcases Nat.eq_zero_or_pos m with rfl | hm
 · simp
 rcases Nat.eq_zero_or_pos n with rfl | hn
 · simp
 have:=hA m n hm hn hmn;have hmn0:m*n≠0:=mul_ne_zero hm.ne' hn.ne';by_cases h1:m∈A <;> by_cases h2:n∈A
 · rw [if_pos ⟨hmn0,this.2 ⟨h1,h2⟩⟩,if_pos ⟨hm.ne',h1⟩,if_pos ⟨hn.ne',h2⟩];ring
 · rw [if_neg (fun h=>h2 (this.1 h.2).2),if_pos ⟨hm.ne',h1⟩,if_neg (fun h=>h2 h.2)];ring
 · rw [if_neg (fun h=>h1 (this.1 h.2).1),if_neg (fun h=>h1 h.2)];ring
 · rw [if_neg (fun h=>h1 (this.1 h.2).1),if_neg (fun h=>h1 h.2)];ring
noncomputable def mugF (A:Set ℕ):ArithmeticFunction ℝ:=ArithmeticFunction.pmul ((ArithmeticFunction.moebius:ArithmeticFunction ℤ) :
 ArithmeticFunction ℝ) (gF A)
lemma mugF_apply (n:ℕ) :
  mugF A n=((ArithmeticFunction.moebius n:ℤ):ℝ)*gI A n:=by
 rw [mugF,ArithmeticFunction.pmul_apply,ArithmeticFunction.intCoe_apply,gF_apply]
lemma mugF_mult:(mugF A).IsMultiplicative:=(ArithmeticFunction.isMultiplicative_moebius.intCast).pmul gF_mult
lemma conv_mug_prime_pow (f:ArithmeticFunction ℝ) {p:ℕ} (hp:p.Prime) (k:ℕ) :
  (f*mugF A) (p^(k+1))=f (p^(k+1))-f (p^k)*gI A p:=by
 rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal' (fun x y=>f x*mugF A y),Nat.divisors_prime_pow hp,Finset.sum_map];simp only [Function.Embedding.coeFn_mk];rw [Finset.sum_range_succ',Finset.sum_range_succ']
 have hz:∀ i∈Finset.range k,f (p^(k+1)/p^(i+1+1))*mugF A (p^(i+1+1))
   = 0:=by
  intro i _
  rw [mugF_apply,ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
  simp
 rw [Finset.sum_eq_zero hz,Nat.pow_div (by omega) hp.pos,mugF_apply,mugF_apply]
 simp only [zero_add,pow_one,pow_zero,Nat.div_one,ArithmeticFunction.moebius_apply_one,ArithmeticFunction.moebius_apply_prime hp,gI_one,Nat.add_sub_cancel];push_cast;ring
lemma mug_mul_g:mugF A*gF A=1:=by
 refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
   (mugF_mult.mul gF_mult) _ ArithmeticFunction.isMultiplicative_one).2 ?_
 intro p i hp;rcases i with _ | k
 · simp only [pow_zero]
   rw [(mugF_mult.mul gF_mult).map_one,ArithmeticFunction.one_one]
 · rw [mul_comm,conv_mug_prime_pow (gF A) hp k,ArithmeticFunction.one_apply_ne
    (by have:=Nat.one_lt_pow (by omega:k+1≠0) hp.one_lt;omega)]
   simp only [gF_apply];rw [pow_succ,gI_mul];ring
noncomputable def hF (A:Set ℕ):ArithmeticFunction ℝ:=aF A*mugF A
lemma hF_mul_g:hF A*gF A=aF A:=by rw [hF,mul_assoc,mug_mul_g,mul_one]
lemma hF_mult (h1:1∈A)
  (hA:∀ m n:ℕ,0 < m→0 < n → m.Coprime n→(m*n∈A ↔ m∈A ∧ n∈A)) :
  (hF A).IsMultiplicative :=
 (aF_mult h1 hA).mul mugF_mult
lemma hF_prime (h1:1∈A) {p:ℕ} (hp:p.Prime):hF A p=0:=by
 have:=conv_mug_prime_pow (A:=A) (aF A) hp 0;simp only [zero_add,pow_one,pow_zero] at this;rw [hF,this,aF_apply,aF_apply,gI_prime hp];simp [aI,h1]
lemma hF_prime_pow_abs {p:ℕ} (hp:p.Prime) (k:ℕ) : |hF A (p^k)| ≤ 1:=by
 rcases k with _ | k
 · simp only [pow_zero]
   rw [hF,ArithmeticFunction.mul_apply,Nat.divisorsAntidiagonal_one,Finset.sum_singleton,mugF_apply];simp only [ArithmeticFunction.moebius_apply_one,gI_one,aF_apply,aI]
   split_ifs <;> norm_num
 · rw [hF,conv_mug_prime_pow (aF A) hp k,aF_apply,aF_apply]
   have:=aI_nonneg (A:=A) (p^(k+1));have:=aI_le_one (A:=A) (p^(k+1));have:=aI_nonneg (A:=A) (p^k);have:=aI_le_one (A:=A) (p^k);have:=gI_nonneg (A:=A) p;have:=gI_le_one (A:=A) p;rw [abs_le];constructor <;> nlinarith
lemma count_conv (N:ℕ) :
  ∑ n∈Ioc 0 N,aI A n=∑ d∈Ioc 0 N,hF A d*Gs (gI A) (N/d):=by
 have:∀ n∈Ioc 0 N,aI A n=∑ d ∈ n.divisors,hF A d*gI A (n/d):=by
  intro n _;rw [←aF_apply,←hF_mul_g,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y=>hF A x*gF A y)];rfl
 rw [Finset.sum_congr rfl this,rearr N (fun d m=>hF A d*gI A m)];apply Finset.sum_congr rfl;intro d _;rw [Gs,Finset.mul_sum]
end PartR
section PartR2
variable {A:Set ℕ}
lemma rpow_pow_swap (x:ℝ) (hx:0 ≤ x) (k:ℕ) (y:ℝ):(x^k)^y=(x^y)^k:=by rw [←Real.rpow_natCast,←Real.rpow_mul hx,mul_comm,Real.rpow_mul hx,Real.rpow_natCast]
lemma hF_summable (h1:1∈A)
  (hA:∀ m n:ℕ,0 < m→0 < n → m.Coprime n→(m*n∈A ↔ m∈A ∧ n∈A)) :
  Summable (fun d:ℕ=>|hF A d| * (d:ℝ)^(-(3/4:ℝ))):=by
 set F:ℕ→ℝ:=fun d=>|hF A d| * (d:ℝ)^(-(3/4:ℝ)) with hFdef;have hm:=hF_mult h1 hA
 have hF0:∀ d,0≤F d:=fun d=>mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by simp) _)
 have hF1:F 1=1:=by simp [hFdef,hm.map_one]
 have hFmul:∀ {m n:ℕ},m.Coprime n→F (m*n)=F m*F n:=by
  intro m n hmn;simp only [hFdef,hm.map_mul_of_coprime hmn,abs_mul,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)];ring
 set r0:ℝ:=(2:ℝ)^(-(3/4:ℝ)) with hr0
 have hr0lt:r0<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
 have hr0pos:0 < r0:=Real.rpow_pos_of_pos (by norm_num) _
 have hloc:∀ {p:ℕ},p.Prime→∀ k,F (p^k)≤((p:ℝ)^(-(3/4:ℝ)))^k:=by
  intro p hp k;simp only [hFdef,Nat.cast_pow];rw [rpow_pow_swap _ (Nat.cast_nonneg _)];have:=hF_prime_pow_abs (A:=A) hp k
  have:0≤((p:ℝ)^(-(3/4:ℝ)))^k:=pow_nonneg (Real.rpow_nonneg (by simp) _) _
  nlinarith
 have hr:∀ {p:ℕ},p.Prime→(p:ℝ)^(-(3/4:ℝ)) ≤ r0:=by
  intro p hp
  exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (by norm_num)
 have hsump:∀ {p:ℕ},p.Prime→Summable (fun n=>‖F (p^n)‖):=by
  intro p hp
  refine Summable.of_nonneg_of_le (fun n=>norm_nonneg _) (fun n=>?_)
   (summable_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg p) _)
     (lt_of_le_of_lt (hr hp) hr0lt))
  rw [Real.norm_eq_abs,abs_of_nonneg (hF0 _)];exact hloc hp n
 set K0:=(1-r0)⁻¹ with hK0
 have hK0pos:0<K0:=inv_pos.2 (by linarith)
 have hlocsum:∀ {p:ℕ},p.Prime→∑' n,F (p^n)≤1+K0*(p:ℝ)^(-(3/2:ℝ)):=by
  intro p hp;have hs:Summable (fun n=>F (p^n)):=(hsump hp).of_norm;have hs1:Summable (fun n=>F (p^(n+1))):=(summable_nat_add_iff 1).2 hs;have hs2:Summable (fun n=>F (p^(n+1+1))):=(summable_nat_add_iff 1).2 hs1;rw [hs.tsum_eq_zero_add,hs1.tsum_eq_zero_add];simp only [pow_zero,hF1,zero_add,pow_one]
  have hFp:F p=0:=by simp [hFdef,hF_prime h1 hp]
  rw [hFp];set r:=(p:ℝ)^(-(3/4:ℝ));have hrnn:0 ≤ r:=Real.rpow_nonneg (Nat.cast_nonneg _) _;have hrlt:r<1:=lt_of_le_of_lt (hr hp) hr0lt
  have hgeo:Summable (fun n:ℕ=>r^(n+1+1)):=(summable_geometric_of_lt_one hrnn hrlt).mul_left (r^2) |>.congr (fun n=>by ring)
  have hle:∑' n,F (p^(n+1+1))≤∑' n:ℕ,r^(n+1+1):=Summable.tsum_le_tsum (fun n=>hloc hp _) hs2 hgeo
  have hval:∑' n:ℕ,r^(n+1+1)=r^2*(1-r)⁻¹ := by
   rw [←tsum_geometric_of_lt_one hrnn hrlt,←tsum_mul_left];congr 1;ext n;ring
  have hr2:r^2=(p:ℝ)^(-(3/2:ℝ)):=by rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)];norm_num
  have hinv:(1-r)⁻¹ ≤ K0:=by rw [hK0];apply inv_anti₀ (by linarith) (by linarith [hr hp])
  have:r^2*(1-r)⁻¹ ≤ K0*(p:ℝ)^(-(3/2:ℝ)):=by rw [←hr2,mul_comm];exact mul_le_mul_of_nonneg_right hinv (by positivity)
  linarith
 set T:=∑' n:ℕ,(n:ℝ)^(-(3/2:ℝ))
 have hTs:Summable (fun n:ℕ=>(n:ℝ)^(-(3/2:ℝ))):=Real.summable_nat_rpow.2 (by norm_num)
 refine summable_of_sum_range_le hF0 (c:=Real.exp (K0*T)) (fun n=>?_)
 obtain ⟨hsub,hhas⟩:=EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
  hF1 hFmul hsump n
 have hsub':Summable (fun m:n.smoothNumbers=>F m):=hsub.of_norm;have hind:Summable ((n.smoothNumbers:Set ℕ).indicator F):=summable_subtype_iff_indicator.1 hsub'
 calc ∑ i∈Finset.range n,F i
   = ∑ i∈Finset.range n,(n.smoothNumbers:Set ℕ).indicator F i:=by
       apply Finset.sum_congr rfl;intro i hi;rcases Nat.eq_zero_or_pos i with h0 | hi0
       · subst h0
         have F0:F 0=0:=by simp [hFdef]
         rw [Set.indicator_apply];split_ifs <;> simp [F0]
       · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hi0 (Finset.mem_range.1 hi))]
  _ ≤ ∑' i,(n.smoothNumbers:Set ℕ).indicator F i:=hind.sum_le_tsum _ (fun i _=>Set.indicator_nonneg (fun j _=>hF0 j) i)
  _ = ∏ p ∈ n.primesBelow,∑' k:ℕ,F (p^k):=by rw [←_root_.tsum_subtype,hhas.tsum_eq]
  _ ≤ ∏ p ∈ n.primesBelow,Real.exp (K0*(p:ℝ)^(-(3/2:ℝ))):=by
       apply Finset.prod_le_prod
       · intro p _;exact tsum_nonneg (fun k=>hF0 _)
       · intro p hp
         have hpp:=Nat.prime_of_mem_primesBelow hp;refine (hlocsum hpp).trans ?_;linarith [Real.add_one_le_exp (K0*(p:ℝ)^(-(3/2:ℝ)))]
  _ = Real.exp (K0*∑ p ∈ n.primesBelow,(p:ℝ)^(-(3/2:ℝ))):=by rw [Finset.mul_sum,Real.exp_sum]
  _ ≤ Real.exp (K0*T):=by
       apply Real.exp_le_exp.2;apply mul_le_mul_of_nonneg_left _ hK0pos.le;exact hTs.sum_le_tsum _ (fun i _=>Real.rpow_nonneg (Nat.cast_nonneg _) _)
end PartR2
section Conv
noncomputable def Dn (N:ℕ):ℝ:=(N:ℝ)/Real.sqrt (Real.log N)
lemma Dn_pos {N:ℕ} (hN:2≤N):0<Dn N:=by
 have h1:(1:ℝ)<N:=by exact_mod_cast (by omega:1<N)
 exact div_pos (by linarith) (Real.sqrt_pos.2 (Real.log_pos h1))
lemma div_nat_ge {N e:ℕ} (he:1 ≤ e):(N:ℝ)/e-1≤((N/e:ℕ):ℝ):=by
 have he':(0:ℝ) < e:=by exact_mod_cast he
 have hlt:=Nat.lt_div_mul_add (a:=N) he
 have:(N:ℝ)<((N/e:ℕ):ℝ)*e+e:=by exact_mod_cast hlt
 rw [div_sub_one he'.ne',div_le_iff₀ he'];linarith
lemma ratioD {e:ℕ} (he:1 ≤ e) :
  Tendsto (fun N:ℕ=>Dn (N/e)/Dn N) atTop (𝓝 (1/e)):=by
 have he':(0:ℝ) < e:=by exact_mod_cast he
 have T1:Tendsto (fun N:ℕ=>((N/e:ℕ):ℝ)/N) atTop (𝓝 (1/e)):=by
  have hlo:Tendsto (fun N:ℕ=>1/(e:ℝ)-1/N) atTop (𝓝 (1/e)):=by
    have:=(tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_sub (1/(e:ℝ));simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN':(0:ℝ)<N:=by exact_mod_cast hN
    have:=div_nat_ge (N:=N) he;rw [le_div_iff₀ hN']
    have e1:(1/(e:ℝ)-1/N)*N=N/e-1:=by field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN':(0:ℝ)<N:=by exact_mod_cast hN
    rw [div_le_iff₀ hN'];have:=Nat.cast_div_le (α := ℝ) (m:=N) (n:=e)
    have e1:1/(e:ℝ)*N=N/e:=by ring
    linarith
 set c0:=Real.log (2*e) with hc0
 have hc0pos:0 ≤ c0:=Real.log_nonneg (by linarith [show (1:ℝ) ≤ e by exact_mod_cast he])
 have hlogN:Tendsto (fun N:ℕ=>Real.log N) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have T2:Tendsto (fun N:ℕ=>Real.log N/Real.log ((N/e:ℕ):ℝ)) atTop (𝓝 1):=by
  have hup:Tendsto (fun N:ℕ=>1/(1-c0/Real.log N)) atTop (𝓝 1):=by
    have h0:Tendsto (fun N:ℕ=>c0/Real.log N) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hlogN
    have h1:=((tendsto_const_nhds (x:=(1:ℝ))).sub h0).inv₀ (by norm_num)
    simpa [one_div] using h1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [eventually_ge_atTop (4*e)] with N hN
    have hM2:2≤N/e:=(Nat.le_div_iff_mul_le he).2 (by nlinarith)
    have hMpos:(1:ℝ)<((N/e:ℕ):ℝ):=by exact_mod_cast (by omega:1<N/e)
    have hlM:=Real.log_pos hMpos;rw [le_div_iff₀ hlM,one_mul]
    apply Real.log_le_log (by linarith)
    have:=Nat.cast_div_le (α := ℝ) (m:=N) (n:=e)
    have:(N:ℝ)/e≤N:=div_le_self (Nat.cast_nonneg _) (by exact_mod_cast he)
    linarith
  · filter_upwards [eventually_ge_atTop (4*e),hlogN.eventually_gt_atTop (2*c0)]
     with N hN hNl
    have hM2:2≤N/e:=(Nat.le_div_iff_mul_le he).2 (by nlinarith)
    have hMpos:(1:ℝ)<((N/e:ℕ):ℝ):=by exact_mod_cast (by omega:1<N/e)
    have hlM:=Real.log_pos hMpos
    have hNr:(0:ℝ)<N:=by exact_mod_cast (by omega:0<N)
    have hMge:(N:ℝ)/(2*e)≤((N/e:ℕ):ℝ):=by
     have:=div_nat_ge (N:=N) he
     have h4:(4*e:ℝ)≤N:=by exact_mod_cast hN
     have:(N:ℝ)/(2*e)=N/e-N/(2*e):=by field_simp;ring
     have:(1:ℝ)≤N/(2*e):=by rw [le_div_iff₀ (by positivity)];linarith
     linarith
    have hlogM:Real.log N-c0≤Real.log ((N/e:ℕ):ℝ):=by
     have:=Real.log_le_log (by positivity) hMge
     rw [Real.log_div hNr.ne' (by positivity)] at this
     linarith
    have hpos:0<Real.log N-c0:=by linarith
    have e1:1/(1-c0/Real.log N)=Real.log N/(Real.log N-c0):=by
     have:0<Real.log N:=by linarith
     field_simp
    rw [e1]
    exact div_le_div_of_nonneg_left (by linarith) hpos hlogM
 have T3:=T1.mul T2.sqrt;rw [Real.sqrt_one,mul_one] at T3;refine T3.congr' ?_
 filter_upwards [eventually_ge_atTop (2*e)] with N hN
 have hM2:2≤N/e:=(Nat.le_div_iff_mul_le he).2 (by nlinarith)
 have hMpos:(1:ℝ)<((N/e:ℕ):ℝ):=by exact_mod_cast (by omega:1<N/e)
 have hNpos:(1:ℝ)<N:=by exact_mod_cast (by omega:1<N)
 have hlM:=Real.log_pos hMpos;have hlN:=Real.log_pos hNpos;unfold Dn;rw [Real.sqrt_div' _ hlM.le];have:=Real.sqrt_pos.2 hlM;have:=Real.sqrt_pos.2 hlN;field_simp
lemma conv_limit (G:ℕ→ℝ) (c:ℝ) (hG0:∀ M,0≤G M) (hGle:∀ M,G M≤M)
  (hG:Tendsto (fun M:ℕ=>G M/Dn M) atTop (𝓝 c))
  (b:ℕ→ℝ) (e:ℕ→ℕ) (he:∀ i,i ≤ e i) (hb0:b 0=0)
  (hbs:Summable (fun i=>|b i| * (e i:ℝ)^(-(3/4:ℝ)))) :
  Tendsto (fun N:ℕ=>(∑ i∈Ioc 0 N,b i*G (N/e i))/Dn N) atTop
    (𝓝 (c*∑' i,b i/e i)):=by
 have hGz:G 0=0:=le_antisymm (by simpa using hGle 0) (hG0 0)
 have hc:0 ≤ c:=ge_of_tendsto hG (Eventually.of_forall fun M =>
  div_nonneg (hG0 M) (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
 obtain ⟨M0,hM0⟩:=Filter.eventually_atTop.1 (hG.eventually (gt_mem_nhds (lt_add_one c)));set K1:=c+1+Real.sqrt (Real.log (max M0 2)) with hK1
 have hK1pos:0<K1:=by positivity
 have hGK:∀ M,2≤M→G M≤K1*Dn M:=by
  intro M hM;have hD:=Dn_pos hM;rcases le_total M0 M with h | h
  · have:=hM0 M h
    rw [div_lt_iff₀ hD] at this;nlinarith [Real.sqrt_nonneg (Real.log (max M0 2))]
  · have hM1:(1:ℝ)<M:=by exact_mod_cast (by omega:1<M)
    have hl:=Real.log_pos hM1
    have:G M≤Real.sqrt (Real.log M)*Dn M:=by
     unfold Dn;rw [mul_div_assoc',mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hl).ne'];exact hGle M
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hD.le)
    have:Real.sqrt (Real.log M)≤Real.sqrt (Real.log (max M0 2)):=Real.sqrt_le_sqrt (Real.log_le_log (by linarith)
       (by exact_mod_cast le_trans h (le_max_left _ _)))
    linarith
 set K:=2*K1+3 with hK;set f:ℕ→ℕ→ℝ:=fun N i=>b i*G (N/e i)/Dn N with hf
 have hsumeq:∀ N,(∑ i∈Ioc 0 N,b i*G (N/e i))/Dn N=∑' i,f N i:=by
  intro N;rw [tsum_eq_sum (s:=Ioc 0 N),Finset.sum_div];intro i hi;simp only [mem_Ioc,not_and,not_le] at hi;rcases Nat.eq_zero_or_pos i with h0 | hi0
  · simp [hf,h0,hb0]
  · have:N/e i=0:=Nat.div_eq_of_lt (lt_of_lt_of_le (hi hi0) (he i))
    simp [hf,this,hGz]
 simp_rw [hsumeq]
 have hlim:∀ i,Tendsto (fun N=>f N i) atTop (𝓝 (c*(b i/e i))):=by
  intro i;rcases Nat.eq_zero_or_pos i with h0 | hi0
  · subst h0;simp [hf,hb0]
  have he1:1 ≤ e i:=le_trans hi0 (he i)
  have hcomp:=(hG.comp (Nat.tendsto_div_const_atTop (by omega:e i≠0))).mul (ratioD he1)
  have:=hcomp.const_mul (b i)
  rw [show c*(b i/e i)=b i*(c*(1/e i)) by ring]
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop (2*e i)] with N hN
  have hM2:2≤N/e i:=(Nat.le_div_iff_mul_le he1).2 (by nlinarith)
  have:=Dn_pos hM2;simp only [hf,Function.comp];field_simp
 have hbound:∀ᶠ N in atTop,∀ i,‖f N i‖≤K*(|b i| * (e i:ℝ)^(-(3/4:ℝ))):=by
  have hlogN:Tendsto (fun N:ℕ=>Real.log N) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16] with N hN i
  rcases Nat.eq_zero_or_pos i with h0 | hi0
  · subst h0;simp [hf,hb0]
  have he1:1 ≤ e i:=le_trans hi0 (he i);set E:=e i with hE
  have hEr:(1:ℝ)≤E:=by exact_mod_cast he1
  have hNr:(16:ℝ)≤N:=by exact_mod_cast hN
  have hDN:=Dn_pos (by omega:2≤N)
  have hlN:0<Real.log N:=Real.log_pos (by linarith)
  have hsN:=Real.sqrt_pos.2 hlN;rw [Real.norm_eq_abs,hf];simp only;rw [abs_div,abs_mul,abs_of_nonneg (hG0 _),abs_of_pos hDN,mul_div_assoc];rw [mul_comm K,mul_assoc];apply mul_le_mul_of_nonneg_left _ (abs_nonneg _);rw [mul_comm ((E:ℝ)^(-(3/4:ℝ))) K]
  have hE34:(0:ℝ)<(E:ℝ)^(-(3/4:ℝ)):=Real.rpow_pos_of_pos (by linarith) _
  have hEinv:(E:ℝ)⁻¹ ≤ (E:ℝ)^(-(3/4:ℝ)):=by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hEr (by norm_num)
  rcases le_or_gt (E*E) N with hsmall | hbig
  ·
    have hEN:(E:ℝ)*E≤N:=by exact_mod_cast hsmall
    have hM:(N:ℝ)/E-1≤((N/E:ℕ):ℝ):=div_nat_ge he1
    have hsq:(E:ℝ)≤Real.sqrt N:=Real.le_sqrt_of_sq_le (by nlinarith)
    have hsqN4:(4:ℝ)≤Real.sqrt N:=Real.le_sqrt_of_sq_le (by nlinarith)
    have hNE:Real.sqrt N≤(N:ℝ)/E:=by
     rw [le_div_iff₀ (by linarith)]
     have:=Real.mul_self_sqrt (show (0:ℝ)≤N by linarith)
     nlinarith [Real.sqrt_nonneg (N:ℝ)]
    have hM2:2≤N/E:=by
     have:(2:ℝ)≤((N/E:ℕ):ℝ):=by linarith
     exact_mod_cast this
    have hMr:(N:ℝ)/(2*E)≤((N/E:ℕ):ℝ):=by
     have:(N:ℝ)/(2*E)=N/E-N/(2*E):=by field_simp;ring
     have:(1:ℝ)≤N/(2*E):=by
       rw [le_div_iff₀ (by positivity)]
       nlinarith
     linarith
    have hlogM:Real.log N/4≤Real.log ((N/E:ℕ):ℝ):=by
     have h1:Real.sqrt N/2≤(N:ℝ)/(2*E):=by
       have:(N:ℝ)/(2*E)=N/E/2:=by field_simp
       rw [this];linarith
     have h2:=Real.log_le_log (by positivity) (h1.trans hMr)
     rw [Real.log_div (by positivity) (by norm_num),Real.log_sqrt (by linarith)] at h2
     have h3:Real.log 2≤Real.log N/4:=by
       have h16:Real.log 16≤Real.log N:=Real.log_le_log (by norm_num) hNr
       have:Real.log 16=4*Real.log 2:=by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow];norm_num
       linarith
     linarith
    have hGM:=hGK (N/E) hM2;have hMle:((N/E:ℕ):ℝ)≤(N:ℝ)/E:=Nat.cast_div_le
    have hlM:0<Real.log ((N/E:ℕ):ℝ):=by linarith
    have hsqrtM:Real.sqrt (Real.log N)/2≤Real.sqrt (Real.log ((N/E:ℕ):ℝ)):=by
     have:Real.sqrt (Real.log N/4)=Real.sqrt (Real.log N)/2:=by
       rw [Real.sqrt_div' _ (by norm_num)]
       rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
     rw [←this];exact Real.sqrt_le_sqrt hlogM
    have hDM:Dn (N/E)≤2*((N:ℝ)/E)/Real.sqrt (Real.log N):=by
     unfold Dn;rw [div_le_div_iff₀ (Real.sqrt_pos.2 hlM) hsN];have h0:(0:ℝ)≤((N/E:ℕ):ℝ):=Nat.cast_nonneg _;nlinarith [mul_le_mul_of_nonneg_left hsqrtM h0,mul_le_mul_of_nonneg_right hMle (Real.sqrt_nonneg (Real.log N))]
    have:G (N/E)/Dn N≤2*K1*(E:ℝ)⁻¹ := by
     rw [div_le_iff₀ hDN]
     calc G (N/E)≤K1*Dn (N/E):=hGM
       _ ≤ K1*(2*((N:ℝ)/E)/Real.sqrt (Real.log N)):=mul_le_mul_of_nonneg_left hDM hK1pos.le
       _ = 2*K1*(E:ℝ)⁻¹ * Dn N:=by unfold Dn;field_simp
    calc G (N/E)/Dn N≤2*K1*(E:ℝ)⁻¹ := this
     _ ≤ 2*K1*(E:ℝ)^(-(3/4:ℝ)):=mul_le_mul_of_nonneg_left hEinv (by positivity)
     _ ≤ K*(E:ℝ)^(-(3/4:ℝ)):=by apply mul_le_mul_of_nonneg_right _ hE34.le;linarith
  ·
    have hEN:(N:ℝ)<E*E:=by exact_mod_cast hbig
    have hGM:G (N/E)≤(N:ℝ)/E:=(hGle _).trans Nat.cast_div_le;set s:=(E:ℝ)^(1/4:ℝ) with hs
    have hs1:1 ≤ s:=Real.one_le_rpow hEr (by norm_num)
    have hs4:s^4=E:=by rw [hs,←Real.rpow_natCast,←Real.rpow_mul (by linarith)];norm_num
    have hlogE:Real.log E≤4*s:=by
     rw [←hs4,Real.log_pow]
     have:=Real.log_le_sub_one_of_pos (show 0 < s by linarith)
     push_cast;linarith
    have hlogN':Real.log N≤2*Real.log E:=by
     have:=Real.log_le_log (by linarith) hEN.le
     rw [Real.log_mul (by positivity) (by positivity)] at this
     linarith
    have hsqrt:Real.sqrt (Real.log N)≤3*s:=by
     rw [Real.sqrt_le_iff];constructor
     · linarith
     · nlinarith
    have hsE:s/E=(E:ℝ)^(-(3/4:ℝ)):=by rw [hs,←Real.rpow_sub_one (by linarith)];norm_num
    have:G (N/E)/Dn N≤3*(E:ℝ)^(-(3/4:ℝ)):=by
     rw [div_le_iff₀ hDN,←hsE]
     calc G (N/E)≤(N:ℝ)/E:=hGM
       _ = (N:ℝ)/Real.sqrt (Real.log N)*Real.sqrt (Real.log N)/E:=by field_simp
       _ ≤ (N:ℝ)/Real.sqrt (Real.log N)*(3*s)/E:=by
           apply div_le_div_of_nonneg_right _ (by linarith)
           exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
       _ = 3*(s/E)*Dn N:=by unfold Dn;ring
    calc G (N/E)/Dn N≤3*(E:ℝ)^(-(3/4:ℝ)):=this
     _ ≤ K*(E:ℝ)^(-(3/4:ℝ)):=by apply mul_le_mul_of_nonneg_right _ hE34.le;linarith
 have:=tendsto_tsum_of_dominated_convergence (hbs.mul_left K) hlim hbound;rw [tsum_mul_left] at this;exact this
end Conv
section PartT
variable {A:Set ℕ}
lemma sqfree_mem (h1:1∈A)
   (hA:∀ m n:ℕ,0 < m→0 < n → m.Coprime n→(m*n∈A ↔ m∈A ∧ n∈A)) (n:ℕ) :
   Squarefree n → n≠0→(∀ p ∈ n.primeFactors,p∈A) → n∈A:=by
 induction n using Nat.recOnPrimeCoprime with
 | zero=>intro _ h;exact absurd rfl h
 | prime_pow p k hp =>
   intro hsq _ hpf;rcases k with _ | _ | k
   · simpa using h1
   · simp only [zero_add,pow_one] at hpf ⊢
     exact hpf p (Nat.mem_primeFactors.2 ⟨hp,dvd_refl p,hp.ne_zero⟩)
   · exfalso
     apply Nat.squarefree_iff_prime_squarefree.1 hsq p hp;rw [←pow_two]
     exact pow_dvd_pow p (by omega)
 | coprime a b ha hb hab iha ihb =>
   intro hsq hne hpf
   have ha0:a≠0:=by omega
   have hb0:b≠0:=by omega
   refine (hA a b (by omega) (by omega) hab).2 ⟨iha hsq.of_mul_left ha0 ?_,ihb hsq.of_mul_right hb0 ?_⟩
   · exact fun p hp=>hpf p (Nat.primeFactors_mono (dvd_mul_right a b) hne hp)
   · exact fun p hp=>hpf p (Nat.primeFactors_mono (dvd_mul_left b a) hne hp)
lemma sum_dvd_reindex (F:ℕ→ℝ) (N d:ℕ) (hd:0 < d) :
   ∑ n∈Ioc 0 N,(if d ∣ n then F (n/d) else 0)=∑ m∈Ioc 0 (N/d),F m:=by
 rw [←Finset.sum_filter]
 symm
 apply Finset.sum_nbij' (fun m=>d*m) (fun n=>n/d)
 · intro m hm
   simp only [mem_Ioc,mem_filter] at hm ⊢;refine ⟨⟨Nat.mul_pos hd hm.1,?_⟩,dvd_mul_right _ _⟩;have:=(Nat.le_div_iff_mul_le hd).1 hm.2;linarith [Nat.mul_comm m d]
 · intro n hn
   simp only [mem_Ioc,mem_filter] at hn ⊢;obtain ⟨⟨h1,h2⟩,k,rfl⟩:=hn;rw [Nat.mul_div_cancel_left _ hd];refine ⟨?_,?_⟩
   · rcases Nat.eq_zero_or_pos k with hk | hk
     · subst hk;simp at h1
     · exact hk
   · rw [Nat.le_div_iff_mul_le hd];linarith [Nat.mul_comm k d]
 · intro m _;simp only [Nat.mul_div_cancel_left _ hd]
 · intro n hn
   simp only [mem_filter] at hn;exact Nat.mul_div_cancel' hn.2
 · intro m _;simp only [Nat.mul_div_cancel_left _ hd]
lemma gI_eq_zero_or_one (n:ℕ):gI A n=0 ∨ gI A n=1:=by unfold gI;split_ifs <;> simp
lemma G_le_A_add (h1:1∈A)
  (hA:∀ m n:ℕ,0 < m→0 < n → m.Coprime n→(m*n∈A ↔ m∈A ∧ n∈A)) (N:ℕ) :
  Gs (gI A) N≤∑ n∈Ioc 0 N,aI A n+∑ s∈Ioc 0 N,Gs (gI A) (N/(s+1)^2):=by
 have hpt:∀ n∈Ioc 0 N,gI A n ≤ aI A n +
    ∑ s∈Ioc 0 N,(if (s+1)^2 ∣ n then gI A (n/(s+1)^2) else 0):=by
  intro n hn;simp only [mem_Ioc] at hn
  have hsum0:0≤∑ s∈Ioc 0 N,(if (s+1)^2 ∣ n then gI A (n/(s+1)^2) else 0):=Finset.sum_nonneg fun s _=>by split_ifs <;> simp [gI_nonneg]
  rcases gI_eq_zero_or_one (A:=A) n with h0 | h1'
  · rw [h0];linarith [aI_nonneg (A:=A) n]
  by_cases hsq:Squarefree n
  · have hmem:n∈A:=by
     refine sqfree_mem h1 hA n hsq (by omega) ?_
     unfold gI at h1'
     split_ifs at h1' with h
     · exact h.2
     · simp at h1'
    have:aI A n=1:=by simp [aI,hmem,show n≠0 by omega]
    rw [h1',this];linarith
  · obtain ⟨p,hp,hpp⟩:∃ p,p.Prime ∧ p*p ∣ n:=by
     by_contra hc
     push Not at hc
     exact hsq (Nat.squarefree_iff_prime_squarefree.2 fun p hp=>hc p hp)
    have hpn:p≤N:=le_trans (Nat.le_of_dvd hn.1 (dvd_trans (dvd_mul_right p p) hpp)) hn.2
    have hs:p-1∈Ioc 0 N:=by simp only [mem_Ioc];have:=hp.two_le;omega
    have hsp:p-1+1=p:=by have:=hp.two_le;omega
    have hdvd:(p-1+1)^2 ∣ n:=by rw [hsp,pow_two];exact hpp
    have hg:gI A (n/(p-1+1)^2)=1:=by
     have e:=gI_mul (A:=A) ((p-1+1)^2) (n/(p-1+1)^2);rw [Nat.mul_div_cancel' hdvd,h1'] at e;rcases gI_eq_zero_or_one (A:=A) (n/(p-1+1)^2) with h | h
     · rw [h,mul_zero] at e;norm_num at e
     · exact h
    have hle:=Finset.single_le_sum (f:=fun s =>
     (if (s+1)^2 ∣ n then gI A (n/(s+1)^2) else 0))
     (fun s _=>by split_ifs <;> simp [gI_nonneg]) hs
    simp only [if_pos hdvd,hg] at hle;rw [h1'];linarith [aI_nonneg (A:=A) n]
 unfold Gs;refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_);rw [Finset.sum_add_distrib,Finset.sum_comm];congr 1;apply Finset.sum_congr rfl;intro s _
 exact sum_dvd_reindex (gI A) N ((s+1)^2) (by positivity)
lemma zeta_two_tail :
  HasSum (fun s:ℕ=>(if s=0 then (0:ℝ) else 1)/(((s+1)^2:ℕ):ℝ))
    (Real.pi^2/6-1):=by
 have h0:=(hasSum_nat_add_iff' 1).2 hasSum_zeta_two
 have h1:HasSum (fun s:ℕ=>1/((s:ℝ)+1)^2) (Real.pi^2/6):=by simpa using h0
 have h2:=h1.sub (hasSum_ite_eq 0 (1:ℝ))
 have e:(fun s:ℕ=>(if s=0 then (0:ℝ) else 1)/(((s+1)^2:ℕ):ℝ)) =
    (fun b:ℕ=>1/((b:ℝ)+1)^2-if b=0 then 1 else 0):=by
  funext s
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · simp [hs.ne']
 rw [e];exact h2
lemma mean_value_set (h1:1∈A)
  (hA:∀ m n:ℕ,0 < m→0 < n → m.Coprime n→(m*n∈A ↔ m∈A ∧ n∈A)) {c:ℝ}
  (hc:0 < c) (hG:Tendsto (fun N:ℕ=>Gs (gI A) N/Dn N) atTop (𝓝 c)) :
  ∃ C:ℝ,0<C∧Tendsto (fun N:ℕ=>(∑ n∈Ioc 0 N,aI A n)/Dn N) atTop (𝓝 C):=by
 have hG0:∀ M,0≤Gs (gI A) M:=fun M=>Finset.sum_nonneg fun n _=>gI_nonneg n;have hGle:∀ M,Gs (gI A) M≤M:=Gs_le gI_le_one
 have hmain:=conv_limit (Gs (gI A)) c hG0 hGle hG (fun d=>hF A d) id (fun i=>le_rfl)
  (by simp) (by simpa using hF_summable h1 hA)
 simp only [id] at hmain
 set H:=∑' i,hF A i/(i:ℝ) with hH
 have hmain':Tendsto (fun N:ℕ=>(∑ n∈Ioc 0 N,aI A n)/Dn N) atTop (𝓝 (c*H)):=by
  refine hmain.congr (fun N=>?_);rw [count_conv]
 set b:ℕ→ℝ:=fun s=>if s=0 then 0 else 1 with hb
 have hbs:Summable (fun i=>|b i| * (((i+1)^2:ℕ):ℝ)^(-(3/4:ℝ))):=by
  have hs:=(summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num:(-(3/2:ℝ)) < -1))
  refine Summable.of_nonneg_of_le (fun i=>by positivity) (fun i=>?_) hs
  simp only [hb,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  rw [rpow_pow_swap _ (by positivity),←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
  norm_num
  split_ifs <;> simp [Real.rpow_nonneg (by positivity:(0:ℝ)≤(i:ℝ)+1)]
 have hsq:=conv_limit (Gs (gI A)) c hG0 hGle hG b (fun s=>(s+1)^2)
  (fun i=>by nlinarith) (by simp [hb]) hbs
 have hS2:∑' i,b i/(((i+1)^2:ℕ):ℝ)=Real.pi^2/6-1:=zeta_two_tail.tsum_eq;rw [hS2] at hsq
 have hsq':Tendsto (fun N:ℕ=>(∑ s∈Ioc 0 N,Gs (gI A) (N/(s+1)^2))/Dn N) atTop
    (𝓝 (c*(Real.pi^2/6-1))):=by
  refine hsq.congr (fun N=>?_);congr 1;apply Finset.sum_congr rfl;intro s hs;simp only [mem_Ioc] at hs
  simp [hb,show s≠0 by omega]
 have hineq:c ≤ c*H+c*(Real.pi^2/6-1):=by
  refine le_of_tendsto_of_tendsto' hG (hmain'.add hsq') (fun N=>?_) |> fun h=>?_
  · exact h
  · rcases Nat.lt_or_ge N 2 with hN | hN
    · interval_cases N <;> simp [Gs,Dn]
    · have hD:=Dn_pos hN
      rw [←add_div];exact div_le_div_of_nonneg_right (G_le_A_add h1 hA N) hD.le
 have hpi:Real.pi^2/6-1<1:=by
  have:=Real.pi_lt_d2;have:=Real.pi_pos;nlinarith
 have hHpos:0<H:=by
  by_contra hneg
  push Not at hneg
  nlinarith
 exact ⟨c*H,mul_pos hc hHpos,hmain'⟩
end PartT

section Q2Part
lemma mertens_classic (N : ℕ) (hN : 0 < N) :
    |∑ d ∈ Ioc 0 N, Λ d / d - Real.log N| ≤ Real.log 4 + 5 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum_log : ∑ m ∈ Ioc 0 N, Real.log m = ∑ d ∈ Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
    have h1 : ∑ m ∈ Ioc 0 N, Real.log m = ∑ m ∈ Ioc 0 N, ∑ d ∈ m.divisors, Λ d :=
      Finset.sum_congr rfl fun m _ => (vonMangoldt_sum (n := m)).symm
    rw [h1, rearr N (fun d _ => Λ d)]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Nat.card_Ioc, mul_comm]
  have hpsi : ∑ d ∈ Ioc 0 N, Λ d ≤ (Real.log 4 + 4) * N := by
    have h := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (Nat.cast_nonneg N)
    simpa [Chebyshev.psi, Nat.floor_natCast] using h
  have hup : ∑ m ∈ Ioc 0 N, Real.log m ≤ (N : ℝ) * ∑ d ∈ Ioc 0 N, Λ d / d := by
    rw [hsum_log, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    calc Λ d * ((N / d : ℕ) : ℝ) ≤ Λ d * ((N : ℝ) / d) :=
          mul_le_mul_of_nonneg_left Nat.cast_div_le vonMangoldt_nonneg
      _ = (N : ℝ) * (Λ d / d) := by ring
  have hlo : (N : ℝ) * (∑ d ∈ Ioc 0 N, Λ d / d) - ∑ d ∈ Ioc 0 N, Λ d ≤ ∑ m ∈ Ioc 0 N, Real.log m := by
    rw [hsum_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (mem_Ioc.1 hd).1
    have hge := div_nat_ge (N := N) hd1
    have : (N : ℝ) * (Λ d / d) - Λ d = Λ d * ((N : ℝ) / d - 1) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hge vonMangoldt_nonneg
  have hdiff_eq : (N : ℝ) * Real.log N - ∑ m ∈ Ioc 0 N, Real.log m =
      ∑ m ∈ Ioc 0 N, Real.log ((N : ℝ) / m) := by
    have h1 : (N : ℝ) * Real.log N = ∑ _m ∈ Ioc 0 N, Real.log N := by simp [Nat.card_Ioc]
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (mem_Ioc.1 hm).1
    rw [Real.log_div hNpos.ne' hm0.ne']
  have hdiff_nn : 0 ≤ (N : ℝ) * Real.log N - ∑ m ∈ Ioc 0 N, Real.log m := by
    rw [hdiff_eq]
    refine Finset.sum_nonneg fun m hm => Real.log_nonneg ?_
    rw [one_le_div (by exact_mod_cast (mem_Ioc.1 hm).1)]
    exact_mod_cast (mem_Ioc.1 hm).2
  have hdiff_le : (N : ℝ) * Real.log N - ∑ m ∈ Ioc 0 N, Real.log m ≤ N := by
    rw [hdiff_eq]; exact sum_log_div_le N
  have habs : |(N : ℝ) * (∑ d ∈ Ioc 0 N, Λ d / d - Real.log N)| ≤ (Real.log 4 + 5) * N := by
    rw [mul_sub, abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hNpos] at habs
  nlinarith

-- 2. Character mod 4 and Twisted Mertens
def chi4 (n : ℕ) : ℝ := if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

lemma chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  unfold chi4
  have h2 : (m * n) % 2 = (m % 2 * (n % 2)) % 2 := Nat.mul_mod m n 2
  have h4 : (m * n) % 4 = (m % 4 * (n % 4)) % 4 := Nat.mul_mod m n 4
  have hm4 : m % 4 < 4 := Nat.mod_lt m (by omega)
  have hn4 : n % 4 < 4 := Nat.mod_lt n (by omega)
  have hm2 : m % 2 = (m % 4) % 2 := by omega
  have hn2 : n % 2 = (n % 4) % 2 := by omega
  rw [h2, h4, hm2, hn2]
  generalize m % 4 = a at hm4 ⊢
  generalize n % 4 = b at hn4 ⊢
  interval_cases a <;> interval_cases b <;> norm_num

lemma chi4_4m1 (m : ℕ) : chi4 (4 * m + 1) = 1 := by
  unfold chi4; rw [if_neg (by omega), if_pos (by omega)]
lemma chi4_4m2 (m : ℕ) : chi4 (4 * m + 2) = 0 := by
  unfold chi4; rw [if_pos (by omega)]
lemma chi4_4m3 (m : ℕ) : chi4 (4 * m + 3) = -1 := by
  unfold chi4; rw [if_neg (by omega), if_neg (by omega)]
lemma chi4_4m4 (m : ℕ) : chi4 (4 * m + 4) = 0 := by
  unfold chi4; rw [if_pos (by omega)]

lemma abs_chi4_le_one (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4; split_ifs <;> norm_num

noncomputable def L4sum (M : ℕ) : ℝ := ∑ k ∈ Ioc 0 M, chi4 k / k

noncomputable def pair4 (j : ℕ) : ℝ := 1 / (4 * j + 1 : ℝ) - 1 / (4 * j + 3 : ℝ)

lemma pair4_pos (j : ℕ) : 0 < pair4 j := by
  unfold pair4
  have h1 : (0 : ℝ) < 4 * j + 1 := by positivity
  have h2 : (4 * j + 1 : ℝ) < 4 * j + 3 := by linarith
  exact sub_pos.2 (one_div_lt_one_div_of_lt h1 h2)

lemma pair4_le_tele (j : ℕ) : pair4 j ≤ 1 / (4 * j + 1 : ℝ) - 1 / (4 * (j + 1 : ℕ) + 1 : ℝ) := by
  unfold pair4
  have h1 : (0 : ℝ) < 4 * j + 3 := by positivity
  have h2 : (4 * j + 3 : ℝ) ≤ 4 * (j + 1 : ℕ) + 1 := by push_cast; linarith
  linarith [one_div_le_one_div_of_le h1 h2]

lemma sum_pair4_le (m n : ℕ) :
    ∑ j ∈ Ico m n, pair4 j ≤ 1 / (4 * m + 1 : ℝ) := by
  rcases le_or_gt n m with hnm | hmn
  · rw [Ico_eq_empty_of_le hnm, sum_empty]; positivity
  have hle : ∑ j ∈ Ico m n, pair4 j ≤
      ∑ j ∈ Ico m n, (1 / (4 * j + 1 : ℝ) - 1 / (4 * (j + 1 : ℕ) + 1 : ℝ)) :=
    Finset.sum_le_sum fun j _ => pair4_le_tele j
  have htele : ∑ j ∈ Ico m n, (1 / (4 * j + 1 : ℝ) - 1 / (4 * (j + 1 : ℕ) + 1 : ℝ)) =
      1 / (4 * m + 1 : ℝ) - 1 / (4 * n + 1 : ℝ) := by
    have h := Finset.sum_Ico_sub (fun k : ℕ => 1 / (4 * (k : ℝ) + 1)) hmn.le
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ x ∈ Ico m n, 1 / (4 * (x + 1 : ℕ) + 1 : ℝ) - ∑ x ∈ Ico m n, 1 / (4 * (x : ℝ) + 1) =
        1 / (4 * (n : ℝ) + 1) - 1 / (4 * (m : ℝ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using h
    linarith
  rw [htele] at hle
  linarith [show (0 : ℝ) ≤ 1 / (4 * n + 1 : ℝ) by positivity]

lemma summable_pair4 : Summable pair4 :=
  summable_of_sum_range_le (fun j => (pair4_pos j).le) (fun n => by
    have := sum_pair4_le 0 n
    simpa [Nat.Ico_zero_eq_range] using this)

lemma sum_Ioc_4m_succ (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Ioc 0 (4 * (m + 1)), f k =
      ∑ k ∈ Ioc 0 (4 * m), f k + f (4 * m + 1) + f (4 * m + 2) + f (4 * m + 3) + f (4 * m + 4) := by
  have h1 : 4 * (m + 1) = 4 * m + 4 := by omega
  rw [h1, Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega),
    Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega)]

lemma L4sum_mul_four (m : ℕ) : L4sum (4 * m) = ∑ j ∈ range m, pair4 j := by
  induction m with
  | zero => simp [L4sum]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold L4sum
    rw [sum_Ioc_4m_succ, chi4_4m1, chi4_4m2, chi4_4m3, chi4_4m4]
    unfold pair4; push_cast; ring

lemma L4sum_approx : ∃ L₁ : ℝ, 2 / 3 ≤ L₁ ∧ ∀ M : ℕ, 1 ≤ M → |L4sum M - L₁| ≤ 4 / M := by
  refine ⟨∑' j, pair4 j, ?_, ?_⟩
  · have h0 : pair4 0 = 2 / 3 := by unfold pair4; norm_num
    rw [← h0]
    exact summable_pair4.le_tsum 0 fun j _ => (pair4_pos j).le
  · intro M hM
    set m := M / 4
    have htail_nn : 0 ≤ (∑' j, pair4 j) - ∑ j ∈ range m, pair4 j :=
      sub_nonneg.2 (summable_pair4.sum_le_tsum _ fun j _ => (pair4_pos j).le)
    have htail_le : (∑' j, pair4 j) - ∑ j ∈ range m, pair4 j ≤ 1 / (4 * m + 1 : ℝ) := by
      have hlim : Tendsto (fun n => ∑ j ∈ range n, pair4 j) atTop (𝓝 (∑' j, pair4 j)) :=
        summable_pair4.hasSum.tendsto_sum_nat
      have hlim2 : Tendsto (fun n => (∑ j ∈ range n, pair4 j) - ∑ j ∈ range m, pair4 j)
          atTop (𝓝 ((∑' j, pair4 j) - ∑ j ∈ range m, pair4 j)) := hlim.sub_const _
      refine le_of_tendsto hlim2 ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      have : (∑ j ∈ range n, pair4 j) - ∑ j ∈ range m, pair4 j = ∑ j ∈ Ico m n, pair4 j := by
        rw [sub_eq_iff_eq_add, add_comm, ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
          Finset.sum_Ico_consecutive _ (Nat.zero_le m) hn]
      rw [this]; exact sum_pair4_le m n
    have hrem : 0 ≤ L4sum M - L4sum (4 * m) ∧ L4sum M - L4sum (4 * m) ≤ 1 / (4 * m + 1 : ℝ) := by
      have hr : M % 4 < 4 := Nat.mod_lt M (by omega)
      have hM_eq : M = 4 * m + M % 4 := by omega
      unfold L4sum
      generalize hrem_eq : M % 4 = r at hr hM_eq
      rw [hM_eq]
      interval_cases r
      · simp; positivity
      · rw [Finset.sum_Ioc_succ_top (by omega), chi4_4m1]; push_cast
        exact ⟨by linarith [show (0 : ℝ) ≤ 1 / (4 * (m : ℝ) + 1) by positivity], by linarith⟩
      · rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega),
          chi4_4m2, chi4_4m1]; push_cast
        simp only [zero_div, add_zero, add_sub_cancel_left]
        exact ⟨by positivity, le_rfl⟩
      · rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega),
          Finset.sum_Ioc_succ_top (by omega), chi4_4m3, chi4_4m2, chi4_4m1]; push_cast
        have hpos : 0 < 1 / (4 * (m : ℝ) + 1) - 1 / (4 * (m : ℝ) + 3) := pair4_pos m
        have h3pos : (0 : ℝ) < 1 / (4 * (m : ℝ) + 3) := by positivity
        have heq : (∑ k ∈ Ioc 0 (4 * m), chi4 k / ↑k + 1 / (4 * (m : ℝ) + 1) +
            0 / (4 * (m : ℝ) + 1 + 1) + -1 / (4 * (m : ℝ) + 2 + 1)) -
            ∑ k ∈ Ioc 0 (4 * m), chi4 k / ↑k =
            1 / (4 * (m : ℝ) + 1) - 1 / (4 * (m : ℝ) + 3) := by ring
        rw [heq]; constructor <;> linarith
    rw [L4sum_mul_four] at hrem
    have habs1 : |L4sum M - ∑' j, pair4 j| ≤ 1 / (4 * m + 1 : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have hM_le : (M : ℝ) ≤ 4 * (4 * m + 1 : ℝ) := by
      have : M ≤ 4 * m + 3 := by omega
      have h1 : (M : ℝ) ≤ 4 * m + 3 := by exact_mod_cast this
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have h14 : 1 / (4 * m + 1 : ℝ) ≤ 4 / M := by
      have hMp : (0 : ℝ) < M := by exact_mod_cast hM
      rw [div_le_div_iff₀ (by positivity) hMp]; linarith
    exact habs1.trans h14

lemma log_div_anti {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x := by
  have hanti : AntitoneOn (fun t : ℝ => Real.log t / t) (Set.Ici (Real.exp 1)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le (Real.exp_pos 1) ht).ne').div
        continuousOn_id fun t ht => (lt_of_lt_of_le (Real.exp_pos 1) ht).ne'
    · intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) (interior_subset ht)
      exact ((Real.differentiableAt_log ht0.ne').div differentiableAt_id ht0.ne').differentiableWithinAt
    · intro t ht
      have ht_ge : Real.exp 1 ≤ t := interior_subset ht
      have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht_ge
      have h1 : HasDerivAt (fun u : ℝ => Real.log u / u) ((1 - Real.log t) / t ^ 2) t :=
        ((Real.hasDerivAt_log ht0.ne').div (hasDerivAt_id t) ht0.ne').congr_deriv (by
          simp [inv_mul_cancel₀ ht0.ne'])
      rw [h1.deriv]
      have hlog : 1 ≤ Real.log t := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ht_ge
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  exact hanti (he3.trans hx) (he3.trans (hx.trans hxy)) hxy

lemma chi4_log_div_bound (N : ℕ) : |∑ m ∈ Ioc 0 N, chi4 m * Real.log m / m| ≤ 4 := by
  set m := N / 4
  let g : ℕ → ℝ := fun k => Real.log k / k
  let b : ℕ → ℝ := fun j => g (4 * j + 1) - g (4 * j + 3)
  have h4m : ∑ k ∈ Ioc 0 (4 * m), chi4 k * Real.log k / k = ∑ j ∈ range m, b j := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih, sum_Ioc_4m_succ, chi4_4m1, chi4_4m2, chi4_4m3, chi4_4m4]
      simp only [b, g]; ring
  have hg_nn : ∀ k : ℕ, 0 ≤ g k := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [g]
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hk)) (Nat.cast_nonneg k)
  have hg_le_one : ∀ k : ℕ, g k ≤ 1 := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [g]
    · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      rw [show g k = Real.log k / k from rfl, div_le_one hk']
      linarith [Real.log_le_sub_one_of_pos hk']
  have hsum_b : |∑ j ∈ range m, b j| ≤ 2 := by
    rcases m with _ | m'
    · simp
    · rw [Finset.sum_range_succ']
      have hb0 : |b 0| ≤ 1 := by
        have : b 0 = -g 3 := by simp [b, g]
        rw [this, abs_neg, abs_of_nonneg (hg_nn 3)]
        exact hg_le_one 3
      have htail_nn : 0 ≤ ∑ j ∈ range m', b (j + 1) := by
        refine Finset.sum_nonneg fun j _ => ?_
        have h1 : (3 : ℝ) ≤ (4 * (j + 1) + 1 : ℕ) := by push_cast; linarith
        have h2 : ((4 * (j + 1) + 1 : ℕ) : ℝ) ≤ (4 * (j + 1) + 3 : ℕ) := by push_cast; linarith
        exact sub_nonneg.2 (log_div_anti h1 h2)
      have htail_le : ∑ j ∈ range m', b (j + 1) ≤ g 5 := by
        have hle : ∑ j ∈ range m', b (j + 1) ≤
            ∑ j ∈ range m', (g (4 * (j + 1) + 1) - g (4 * (j + 2) + 1)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 : (3 : ℝ) ≤ (4 * (j + 1) + 3 : ℕ) := by push_cast; linarith
          have h2 : ((4 * (j + 1) + 3 : ℕ) : ℝ) ≤ (4 * (j + 2) + 1 : ℕ) := by push_cast; linarith
          have := log_div_anti h1 h2
          simp only [b, g] at this ⊢; linarith
        have htele : ∀ K : ℕ, ∑ j ∈ range K, (g (4 * (j + 1) + 1) - g (4 * (j + 2) + 1)) =
            g 5 - g (4 * (K + 1) + 1) := fun K => by
          induction K with
          | zero => simp
          | succ k ihk => rw [Finset.sum_range_succ, ihk]; ring
        rw [htele m'] at hle
        linarith [hg_nn (4 * (m' + 1) + 1)]
      have htail_abs : |∑ j ∈ range m', b (j + 1)| ≤ 1 := by
        rw [abs_of_nonneg htail_nn]
        exact htail_le.trans (hg_le_one 5)
      calc |∑ j ∈ range m', b (j + 1) + b 0| ≤ |∑ j ∈ range m', b (j + 1)| + |b 0| := abs_add_le _ _
        _ ≤ 1 + 1 := by linarith
        _ = 2 := by norm_num
  have hrem_abs : |∑ k ∈ Ioc 0 N, chi4 k * Real.log k / k - ∑ k ∈ Ioc 0 (4 * m), chi4 k * Real.log k / k| ≤ 2 := by
    have hr : N % 4 < 4 := Nat.mod_lt N (by omega)
    have hN_eq : N = 4 * m + N % 4 := by omega
    generalize hrem_eq : N % 4 = r at hr hN_eq
    rw [hN_eq]
    interval_cases r
    · simp
    · rw [Finset.sum_Ioc_succ_top (by omega), chi4_4m1, one_mul, add_sub_cancel_left]
      rw [abs_of_nonneg (hg_nn _)]
      exact (hg_le_one _).trans (by norm_num)
    · rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega),
        chi4_4m2, chi4_4m1]
      simp only [zero_mul, zero_div, add_zero, one_mul, add_sub_cancel_left]
      rw [abs_of_nonneg (hg_nn _)]
      exact (hg_le_one _).trans (by norm_num)
    · rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega),
        Finset.sum_Ioc_succ_top (by omega), chi4_4m3, chi4_4m2, chi4_4m1]
      have : (∑ x ∈ Ioc 0 (4 * m), chi4 x * Real.log ↑x / ↑x +
          1 * Real.log ↑(4 * m + 1) / ↑(4 * m + 1) +
          0 * Real.log ↑(4 * m + 2) / ↑(4 * m + 2) +
          -1 * Real.log ↑(4 * m + 3) / ↑(4 * m + 3)) -
          ∑ x ∈ Ioc 0 (4 * m), chi4 x * Real.log ↑x / ↑x =
          g (4 * m + 1) - g (4 * m + 3) := by simp only [g]; ring
      rw [this, abs_le]
      constructor <;> linarith [hg_nn (4 * m + 1), hg_nn (4 * m + 3), hg_le_one (4 * m + 1), hg_le_one (4 * m + 3)]
  have htri := abs_add_le
    (∑ k ∈ Ioc 0 N, chi4 k * Real.log k / k - ∑ k ∈ Ioc 0 (4 * m), chi4 k * Real.log k / k)
    (∑ k ∈ Ioc 0 (4 * m), chi4 k * Real.log k / k)
  rw [sub_add_cancel, h4m] at htri
  rw [h4m] at hrem_abs
  linarith

lemma mertens_twisted : ∃ C : ℝ, ∀ N : ℕ, 0 < N →
    |∑ d ∈ Ioc 0 N, chi4 d * Λ d / d| ≤ C := by
  obtain ⟨L₁, hL₁, happrox⟩ := L4sum_approx
  refine ⟨(3 / 2) * (4 + 8 * (Real.log 4 + 4)), fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hconv : ∑ m ∈ Ioc 0 N, chi4 m * Real.log m / m =
      ∑ d ∈ Ioc 0 N, (chi4 d * Λ d / d) * L4sum (N / d) := by
    have h1 : ∑ m ∈ Ioc 0 N, chi4 m * Real.log m / m =
        ∑ m ∈ Ioc 0 N, ∑ d ∈ m.divisors, (chi4 d * Λ d / d) * (chi4 (m / d) / (m / d : ℕ)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← vonMangoldt_sum (n := m), Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hm_eq : m = d * (m / d) := (Nat.mul_div_cancel' hdvd).symm
      have hm_cast : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by exact_mod_cast hm_eq
      rw [hm_eq, chi4_mul, ← hm_eq, hm_cast]
      ring
    rw [h1, rearr N (fun d k => (chi4 d * Λ d / d) * (chi4 k / k))]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.mul_sum]; rfl
  have hsplit : L₁ * ∑ d ∈ Ioc 0 N, chi4 d * Λ d / d =
      (∑ m ∈ Ioc 0 N, chi4 m * Real.log m / m) -
        ∑ d ∈ Ioc 0 N, (chi4 d * Λ d / d) * (L4sum (N / d) - L₁) := by
    rw [hconv, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  have herr : |∑ d ∈ Ioc 0 N, (chi4 d * Λ d / d) * (L4sum (N / d) - L₁)| ≤
      8 * (Real.log 4 + 4) := by
    have hpsi : ∑ d ∈ Ioc 0 N, Λ d ≤ (Real.log 4 + 4) * N := by
      simpa [Chebyshev.psi, Nat.floor_natCast] using Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
    calc |∑ d ∈ Ioc 0 N, (chi4 d * Λ d / d) * (L4sum (N / d) - L₁)|
      _ ≤ ∑ d ∈ Ioc 0 N, |(chi4 d * Λ d / d) * (L4sum (N / d) - L₁)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Ioc 0 N, (8 / (N : ℝ)) * Λ d := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd0 : 0 < d := (mem_Ioc.1 hd).1
          have hdN : d ≤ N := (mem_Ioc.1 hd).2
          have hq1 : 1 ≤ N / d := Nat.div_pos hdN hd0
          have hdp : (0 : ℝ) < d := by exact_mod_cast hd0
          have hqp : (0 : ℝ) < (N / d : ℕ) := by exact_mod_cast hq1
          have hq_ge : (N : ℝ) ≤ 2 * (d : ℝ) * ((N / d : ℕ) : ℝ) := by
            have h1 : N < d * (N / d) + d := by
              have := Nat.lt_div_mul_add (a := N) hd0
              linarith [Nat.mul_comm (N / d) d]
            have h2 : d ≤ d * (N / d) := Nat.le_mul_of_pos_right d hq1
            have : N ≤ 2 * d * (N / d) := by nlinarith
            exact_mod_cast this
          have h4_le : 4 / ((N / d : ℕ) : ℝ) ≤ 8 * d / N := by
            rw [div_le_div_iff₀ hqp hNpos]; linarith
          rw [abs_mul, abs_div, abs_mul, abs_of_nonneg vonMangoldt_nonneg, abs_of_pos hdp]
          calc |chi4 d| * Λ d / d * |L4sum (N / d) - L₁|
            _ ≤ (1 * Λ d / d) * (4 / ((N / d : ℕ) : ℝ)) :=
                mul_le_mul (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (abs_chi4_le_one d) vonMangoldt_nonneg) hdp.le)
                  (happrox _ hq1) (abs_nonneg _) (by positivity)
            _ ≤ (Λ d / d) * (8 * d / N) := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_left h4_le (by positivity)
            _ = (8 / (N : ℝ)) * Λ d := by field_simp
      _ = (8 / (N : ℝ)) * ∑ d ∈ Ioc 0 N, Λ d := by rw [Finset.mul_sum]
      _ ≤ (8 / (N : ℝ)) * ((Real.log 4 + 4) * N) :=
          mul_le_mul_of_nonneg_left hpsi (by positivity)
      _ = 8 * (Real.log 4 + 4) := by field_simp
  have hmul : L₁ * |∑ d ∈ Ioc 0 N, chi4 d * Λ d / d| ≤ 4 + 8 * (Real.log 4 + 4) := by
    rw [← abs_of_pos (by linarith : 0 < L₁), ← abs_mul, hsplit]
    have htri := abs_sub (∑ m ∈ Ioc 0 N, chi4 m * Real.log m / m)
      (∑ d ∈ Ioc 0 N, (chi4 d * Λ d / d) * (L4sum (N / d) - L₁))
    linarith [chi4_log_div_bound N]
  have hnn : 0 ≤ |∑ d ∈ Ioc 0 N, chi4 d * Λ d / d| := abs_nonneg _
  nlinarith


def A4 : Set ℕ := {n | ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (n.factorization p)}

lemma prime_mem_A4_iff {p : ℕ} (hp : p.Prime) : p ∈ A4 ↔ p % 4 ≠ 3 :=
  OMA.R_Erdos323_erdos_323_variants_k_eq_2_R1.prime_even_factorizations_iff hp

lemma Q2_A4 : ∃ C : ℝ, ∀ N : ℕ, 0 < N → |S1 (gI A4) N - (1 / 2) * Real.log N| ≤ C := by
  classical
  obtain ⟨C₂, hC₂⟩ := mertens_twisted
  have hs := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  have hres : ∀ n, ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n = Λ n := fun n => by
    simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0]
  simp only [hres] at hs
  set T := ∑' n : ℕ, (if n.Prime then 0 else Λ n) / n
  refine ⟨(Real.log 4 + 5) / 2 + C₂ / 2 + (Real.log 2 / 2 + T), fun N hN => ?_⟩
  have hmain : |∑ n ∈ Ioc 0 N, ((1 + chi4 n) / 2) * Λ n / n - (1 / 2) * Real.log N| ≤
      (Real.log 4 + 5) / 2 + C₂ / 2 := by
    have heq : ∑ n ∈ Ioc 0 N, ((1 + chi4 n) / 2) * Λ n / n - (1 / 2) * Real.log N =
        (1 / 2) * (∑ n ∈ Ioc 0 N, Λ n / n - Real.log N) +
        (1 / 2) * (∑ n ∈ Ioc 0 N, chi4 n * Λ n / n) := by
      have : ∑ n ∈ Ioc 0 N, ((1 + chi4 n) / 2) * Λ n / n =
          (1 / 2) * (∑ n ∈ Ioc 0 N, Λ n / n) + (1 / 2) * (∑ n ∈ Ioc 0 N, chi4 n * Λ n / n) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [this]; ring
    rw [heq]
    have h1 := mertens_classic N hN
    have h2 := hC₂ N hN
    have htri := abs_add_le ((1 / 2) * (∑ n ∈ Ioc 0 N, Λ n / n - Real.log N))
      ((1 / 2) * (∑ n ∈ Ioc 0 N, chi4 n * Λ n / n))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
    linarith
  have hdiff : |S1 (gI A4) N - ∑ n ∈ Ioc 0 N, ((1 + chi4 n) / 2) * Λ n / n| ≤ Real.log 2 / 2 + T := by
    unfold S1
    rw [← Finset.sum_sub_distrib]
    calc |∑ n ∈ Ioc 0 N, (gI A4 n * Λ n / n - ((1 + chi4 n) / 2) * Λ n / n)|
      _ ≤ ∑ n ∈ Ioc 0 N, |gI A4 n * Λ n / n - ((1 + chi4 n) / 2) * Λ n / n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Ioc 0 N, ((if n = 2 then Real.log 2 / 2 else 0) +
            (if n.Prime then 0 else Λ n) / n) := by
          refine Finset.sum_le_sum fun n _ => ?_
          by_cases hp : n.Prime
          · by_cases h2 : n = 2
            · subst h2
              have hg2 : gI A4 2 = 1 := by
                rw [gI_prime Nat.prime_two]; simp [aI, (prime_mem_A4_iff Nat.prime_two).2 (by decide)]
              have hc2 : chi4 2 = 0 := by unfold chi4; norm_num
              rw [hg2, hc2, if_pos rfl, if_pos Nat.prime_two, vonMangoldt_apply_prime Nat.prime_two]
              simp only [zero_div, add_zero, one_mul, Nat.cast_ofNat]
              have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
              rw [show Real.log 2 / 2 - 1 / 2 * Real.log 2 / 2 = Real.log 2 / 4 by ring,
                abs_of_nonneg (by positivity)]
              linarith
            · have hodd : n % 2 = 1 := by
                rcases hp.eq_two_or_odd with rfl | hodd
                · exact absurd rfl h2
                · exact hodd
              have hval : gI A4 n = (1 + chi4 n) / 2 := by
                rw [gI_prime hp]; simp only [aI, hp.ne_zero, ne_eq, not_false_eq_true, true_and]
                have hiff := prime_mem_A4_iff hp
                unfold chi4
                have : n % 4 = 1 ∨ n % 4 = 3 := by omega
                rcases this with h1 | h3
                · rw [if_pos (hiff.2 (by omega)), if_neg (by omega), if_pos h1]; norm_num
                · rw [if_neg (by intro hm; exact hiff.1 hm h3), if_neg (by omega), if_neg (by omega)]
                  norm_num
              rw [hval, sub_self, abs_zero, if_neg h2, if_pos hp]; norm_num
          · rw [if_neg (by rintro rfl; exact hp Nat.prime_two), if_neg hp, zero_add]
            have hg0 := gI_nonneg (A := A4) n
            have hg1 := gI_le_one (A := A4) n
            have hc := abs_chi4_le_one n
            have hcoeff : |gI A4 n - (1 + chi4 n) / 2| ≤ 1 := by
              rw [abs_le] at hc ⊢; constructor <;> linarith
            rw [show gI A4 n * Λ n / n - (1 + chi4 n) / 2 * Λ n / n =
              (gI A4 n - (1 + chi4 n) / 2) * (Λ n / n) by ring, abs_mul,
              abs_of_nonneg (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n))]
            exact mul_le_of_le_one_left (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n)) hcoeff
      _ = (∑ n ∈ Ioc 0 N, if n = 2 then Real.log 2 / 2 else 0) +
          ∑ n ∈ Ioc 0 N, (if n.Prime then 0 else Λ n) / n := Finset.sum_add_distrib
      _ ≤ Real.log 2 / 2 + T := by
          gcongr
          · rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_rfl
            · positivity
          · exact hs.sum_le_tsum _ fun n _ =>
              div_nonneg (by split_ifs <;> simp [vonMangoldt_nonneg]) (Nat.cast_nonneg n)
  have htri := abs_add_le
    (S1 (gI A4) N - ∑ n ∈ Ioc 0 N, ((1 + chi4 n) / 2) * Λ n / n)
    (∑ n ∈ Ioc 0 N, ((1 + chi4 n) / 2) * Λ n / n - (1 / 2) * Real.log N)
  rw [sub_add_sub_cancel] at htri
  linarith
end Q2Part

section Q1Part
open Complex MeasureTheory Set
private lemma hasDerivAt_inv_sub_mul_I (c : ℝ) (hc : 0 < c) (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((Real.log (t ^ 2 + c ^ 2) / 2 : ℝ) : ℂ) + (Real.arctan (t / c) : ℂ) * I)
      (((x : ℂ) - c * I)⁻¹) x := by
  have hpos : 0 < x ^ 2 + c ^ 2 := by positivity
  have hd1 : HasDerivAt (fun t : ℝ => Real.log (t ^ 2 + c ^ 2) / 2) (x / (x ^ 2 + c ^ 2)) x := by
    have hpoly : HasDerivAt (fun t : ℝ => t ^ 2 + c ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).add_const (c ^ 2))
    exact ((hpoly.log hpos.ne').div_const 2).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ => Real.arctan (t / c)) (c / (x ^ 2 + c ^ 2)) x := by
    have hlin : HasDerivAt (fun t : ℝ => t / c) (1 / c) x := by
      simpa using (hasDerivAt_id x).div_const c
    refine (hlin.arctan).congr_deriv ?_
    have hc' : c ≠ 0 := hc.ne'
    have hpos' : x ^ 2 + c ^ 2 ≠ 0 := hpos.ne'
    field_simp; ring
  have hden : ((x : ℂ) - c * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hval : ((x / (x ^ 2 + c ^ 2) : ℝ) : ℂ) + ((c / (x ^ 2 + c ^ 2) : ℝ) : ℂ) * I =
      ((x : ℂ) - c * I)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    push_cast
    have hposC : ((x : ℂ) ^ 2 + (c : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
    ring_nf; simp [Complex.I_sq]
  exact ((hd1.ofReal_comp).add ((hd2.ofReal_comp).mul_const I)).congr_deriv hval

private lemma hasDerivAt_inv_add_mul_I (c : ℝ) (hc : 0 < c) (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((Real.log (t ^ 2 + c ^ 2) / 2 : ℝ) : ℂ) - (Real.arctan (t / c) : ℂ) * I)
      (((x : ℂ) + c * I)⁻¹) x := by
  have hpos : 0 < x ^ 2 + c ^ 2 := by positivity
  have hd1 : HasDerivAt (fun t : ℝ => Real.log (t ^ 2 + c ^ 2) / 2) (x / (x ^ 2 + c ^ 2)) x := by
    have hpoly : HasDerivAt (fun t : ℝ => t ^ 2 + c ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).add_const (c ^ 2))
    exact ((hpoly.log hpos.ne').div_const 2).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ => Real.arctan (t / c)) (c / (x ^ 2 + c ^ 2)) x := by
    have hlin : HasDerivAt (fun t : ℝ => t / c) (1 / c) x := by
      simpa using (hasDerivAt_id x).div_const c
    refine (hlin.arctan).congr_deriv ?_
    have hc' : c ≠ 0 := hc.ne'
    have hpos' : x ^ 2 + c ^ 2 ≠ 0 := hpos.ne'
    field_simp; ring
  have hden : ((x : ℂ) + c * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hval : ((x / (x ^ 2 + c ^ 2) : ℝ) : ℂ) - ((c / (x ^ 2 + c ^ 2) : ℝ) : ℂ) * I =
      ((x : ℂ) + c * I)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    push_cast
    have hposC : ((x : ℂ) ^ 2 + (c : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
    ring_nf; simp [Complex.I_sq]
  exact ((hd1.ofReal_comp).sub ((hd2.ofReal_comp).mul_const I)).congr_deriv hval

private lemma integral_inv_sub_mul_I {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    ∫ x : ℝ in u..v, ((x : ℂ) - c * I)⁻¹ =
      ((Real.log (v ^ 2 + c ^ 2) - Real.log (u ^ 2 + c ^ 2)) / 2 : ℂ) +
        ((Real.arctan (v / c) - Real.arctan (u / c) : ℝ) : ℂ) * I := by
  have hcont : Continuous (fun x : ℝ => ((x : ℂ) - c * I)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun x h => ?_
    have := congrArg Complex.im h; simp at this; linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_inv_sub_mul_I c hc x)
    (hcont.intervalIntegrable u v)]
  push_cast; ring

private lemma integral_inv_add_mul_I {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    ∫ x : ℝ in u..v, ((x : ℂ) + c * I)⁻¹ =
      ((Real.log (v ^ 2 + c ^ 2) - Real.log (u ^ 2 + c ^ 2)) / 2 : ℂ) -
        ((Real.arctan (v / c) - Real.arctan (u / c) : ℝ) : ℂ) * I := by
  have hcont : Continuous (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun x h => ?_
    have := congrArg Complex.im h; simp at this; linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_inv_add_mul_I c hc x)
    (hcont.intervalIntegrable u v)]
  push_cast; ring

private lemma rect_integral_inv {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (∫ x : ℝ in (-a)..b, ((x : ℂ) + (-c : ℝ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..b, ((x : ℂ) + (d : ℝ) * I)⁻¹) +
      I • (∫ y : ℝ in (-c)..d, ((b : ℂ) + (y : ℝ) * I)⁻¹) -
      I • (∫ y : ℝ in (-c)..d, (((-a : ℝ) : ℂ) + (y : ℝ) * I)⁻¹) =
      2 * Real.pi * I := by
  have e1 : (∫ x : ℝ in (-a)..b, ((x : ℂ) + (-c : ℝ) * I)⁻¹) =
      ∫ x : ℝ in (-a)..b, ((x : ℂ) - c * I)⁻¹ := by
    refine intervalIntegral.integral_congr fun x _ => ?_; push_cast; ring_nf
  have e3 : I • (∫ y : ℝ in (-c)..d, ((b : ℂ) + (y : ℝ) * I)⁻¹) =
      ∫ y : ℝ in (-c)..d, ((y : ℂ) - b * I)⁻¹ := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hb1 : (b : ℂ) + (y : ℂ) * I = I * ((y : ℂ) - b * I) := by ring_nf; simp [Complex.I_sq]
    rw [hb1, mul_inv, mul_left_comm, ← mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, one_mul]
  have e4 : I • (∫ y : ℝ in (-c)..d, (((-a : ℝ) : ℂ) + (y : ℝ) * I)⁻¹) =
      ∫ y : ℝ in (-c)..d, ((y : ℂ) + a * I)⁻¹ := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have ha1 : ((-a : ℝ) : ℂ) + (y : ℂ) * I = I * ((y : ℂ) + a * I) := by
      push_cast; ring_nf; simp [Complex.I_sq]
    rw [ha1, mul_inv, mul_left_comm, ← mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, one_mul]
  rw [e1, e3, e4, integral_inv_sub_mul_I hc, integral_inv_add_mul_I hd,
    integral_inv_sub_mul_I hb, integral_inv_add_mul_I ha]
  have hpi : ∀ {u v : ℝ}, 0 < u → 0 < v → Real.arctan (u / v) + Real.arctan (v / u) = Real.pi / 2 := by
    intro u v hu hv
    have := Real.arctan_inv_of_pos (div_pos hu hv)
    rw [inv_div] at this; linarith
  have h1 := hpi hb hc; have h2 := hpi ha hc; have h3 := hpi hb hd; have h4 := hpi ha hd
  have hn : ∀ u v : ℝ, Real.arctan (-u / v) = -Real.arctan (u / v) := fun u v => by
    rw [neg_div, Real.arctan_neg]
  simp only [neg_sq, hn, add_comm (b ^ 2) (c ^ 2), add_comm (a ^ 2) (c ^ 2),
    add_comm (b ^ 2) (d ^ 2), add_comm (a ^ 2) (d ^ 2)]
  have hsum : (Real.arctan (b / c) - -Real.arctan (a / c)) +
      (Real.arctan (b / d) - -Real.arctan (a / d)) +
      (Real.arctan (d / b) - -Real.arctan (c / b)) +
      (Real.arctan (d / a) - -Real.arctan (c / a)) = 2 * Real.pi := by linarith
  have hcast : (((Real.arctan (b / c) - -Real.arctan (a / c)) +
      (Real.arctan (b / d) - -Real.arctan (a / d)) +
      (Real.arctan (d / b) - -Real.arctan (c / b)) +
      (Real.arctan (d / a) - -Real.arctan (c / a)) : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by
    exact_mod_cast hsum
  push_cast at hcast ⊢
  linear_combination I * hcast

-- Part 2: Pure-Rectangle Newman's Tauberian Theorem
private noncomputable def gT (f : ℝ → ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * t)

private lemma differentiable_gT {f : ℝ → ℝ} {B : ℝ} (hf_meas : Measurable f)
    (hf_bd : ∀ t, 0 ≤ t → |f t| ≤ B) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (gT f T) := by
  intro z₀
  have hball : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ zero_lt_one
  have hB : 0 ≤ B := (abs_nonneg (f 0)).trans (hf_bd 0 le_rfl)
  let M : ℝ := B * T * Real.exp ((|z₀.re| + 1) * T)
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * t))
      (volume.restrict (Set.uIoc 0 T)) := fun z =>
    ((Complex.measurable_ofReal.comp hf_meas).mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.measurable_ofReal))).aestronglyMeasurable
  have hF_int : IntervalIntegrable (fun t : ℝ => (f t : ℂ) * Complex.exp (-z₀ * t)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine Integrable.mono' (integrableOn_const (C := B * Real.exp ((|z₀.re| + 1) * T)) (hs := measure_Ioc_lt_top.ne))
      (by simpa [Set.uIoc_of_le hT] using hF_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp
    rw [hre]
    refine mul_le_mul (hf_bd t ht.1.le) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) hB
    have h1 : -z₀.re ≤ |z₀.re| + 1 := by linarith [neg_le_abs z₀.re]
    have h2 : 0 ≤ |z₀.re| + 1 := by linarith [abs_nonneg z₀.re]
    nlinarith [ht.1, ht.2]
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ => (f t : ℂ) * (-(t : ℂ) * Complex.exp (-z₀ * t)))
      (volume.restrict (Set.uIoc 0 T)) :=
    ((Complex.measurable_ofReal.comp hf_meas).mul
      ((Complex.measurable_ofReal.neg).mul
        (Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.measurable_ofReal)))).aestronglyMeasurable
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => (f t : ℂ) * Complex.exp (-z * t))
    (F' := fun z t => (f t : ℂ) * (-(t : ℂ) * Complex.exp (-z * t)))
    (bound := fun _ => M) hball (Eventually.of_forall hF_meas) hF_int hF'_meas
    (by
      filter_upwards with t ht z hz
      rw [Set.uIoc_of_le hT] at ht
      have hdist : |z.re - z₀.re| ≤ 1 := by
        have h1 : ‖z - z₀‖ < 1 := by simpa [Complex.dist_eq] using Metric.mem_ball.1 hz
        exact (Complex.abs_re_le_norm (z - z₀)).trans h1.le
      have hre_bd : -z.re ≤ |z₀.re| + 1 := by
        rw [abs_le] at hdist; linarith [neg_le_abs z₀.re]
      have hre_nn : 0 ≤ |z₀.re| + 1 := by linarith [abs_nonneg z₀.re]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1.le, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [hre]
      calc |f t| * (t * Real.exp (-z.re * t))
        _ ≤ B * (T * Real.exp ((|z₀.re| + 1) * T)) :=
            mul_le_mul (hf_bd t ht.1.le)
              (mul_le_mul ht.2 (Real.exp_le_exp.2 (by nlinarith [ht.1, ht.2])) (Real.exp_nonneg _) hT)
              (mul_nonneg ht.1.le (Real.exp_nonneg _)) hB
        _ = M := by ring)
    intervalIntegrable_const
    (by
      filter_upwards with t _ z _
      have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using ((hasDerivAt_id z).neg).mul_const (t : ℂ)
      exact (h1.cexp.const_mul (f t : ℂ)).congr_deriv (by ring))
  exact hderiv.2.differentiableAt

private lemma norm_g_sub_gT_le {f : ℝ → ℝ} {B : ℝ} (hf_meas : Measurable f)
    (hf_bd : ∀ t, 0 ≤ t → |f t| ≤ B) {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.re) :
    ‖(∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * t)) - gT f T z‖ ≤
      B * Real.exp (-z.re * T) / z.re := by
  have hB : 0 ≤ B := (abs_nonneg (f 0)).trans (hf_bd 0 le_rfl)
  have hdom : IntegrableOn (fun t : ℝ => B * Real.exp (-z.re * t)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (show -z.re < 0 by linarith) (0 : ℝ)).const_mul B
  have hint_all : IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * t)) (Ioi (0 : ℝ)) := by
    refine Integrable.mono' hdom ?_ ?_
    · exact ((Complex.measurable_ofReal.comp hf_meas).mul
        (Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.measurable_ofReal))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [hre]; exact mul_le_mul_of_nonneg_right (hf_bd t ht.le) (Real.exp_nonneg _)
  have hsplit : (∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * t)) - gT f T z =
      ∫ t in Ioi T, (f t : ℂ) * Complex.exp (-z * t) := by
    unfold gT
    rw [intervalIntegral.integral_of_le hT]
    have hunion : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) T) (Ioi T) := Set.Ioc_disjoint_Ioi_same
    have h1 := setIntegral_union hdisj measurableSet_Ioi
      (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi hT))
    rw [← hunion] at h1
    rw [h1]; ring
  rw [hsplit]
  have hint_tail : IntegrableOn (fun t : ℝ => B * Real.exp (-z.re * t)) (Ioi T) :=
    hdom.mono_set (Ioi_subset_Ioi hT)
  have hle : ‖∫ t in Ioi T, (f t : ℂ) * Complex.exp (-z * t)‖ ≤
      ∫ t in Ioi T, B * Real.exp (-z.re * t) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on ?_ hint_tail measurableSet_Ioi fun t ht => ?_
    · exact (hint_all.mono_set (Ioi_subset_Ioi hT)).norm
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [hre]; exact mul_le_mul_of_nonneg_right (hf_bd t (hT.trans ht.le)) (Real.exp_nonneg _)
  have heval : ∫ t in Ioi T, B * Real.exp (-z.re * t) = B * Real.exp (-z.re * T) / z.re := by
    rw [integral_const_mul, integral_exp_mul_Ioi (show -z.re < 0 by linarith) T]
    field_simp
  exact hle.trans_eq heval

private lemma norm_gT_le_of_re_neg {f : ℝ → ℝ} {B : ℝ}
    (hf_bd : ∀ t, 0 ≤ t → |f t| ≤ B) {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z.re < 0) :
    ‖gT f T z‖ ≤ B * Real.exp (-z.re * T) / (-z.re) := by
  have hB : 0 ≤ B := (abs_nonneg (f 0)).trans (hf_bd 0 le_rfl)
  have hpos : 0 < -z.re := by linarith
  have hle : ‖gT f T z‖ ≤ ∫ t in (0 : ℝ)..T, B * Real.exp (-z.re * t) := by
    unfold gT
    refine intervalIntegral.norm_integral_le_of_norm_le hT ?_
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul B |>.intervalIntegrable 0 T)
    filter_upwards with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]; exact mul_le_mul_of_nonneg_right (hf_bd t ht.1.le) (Real.exp_nonneg _)
  have heval : ∫ t in (0 : ℝ)..T, B * Real.exp (-z.re * t) =
      B * (Real.exp (-z.re * T) - 1) / (-z.re) := by
    rw [intervalIntegral.integral_const_mul]
    have hd : ∀ t ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun u : ℝ => Real.exp (-z.re * u) / (-z.re)) (Real.exp (-z.re * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => -z.re * u) (-z.re) t := by
        simpa using (hasDerivAt_id t).const_mul (-z.re)
      exact ((h1.exp).div_const (-z.re)).congr_deriv (by
        have hne : z.re ≠ 0 := hz.ne
        field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)]
    simp; ring
  rw [heval] at hle
  have hsub : B * (Real.exp (-z.re * T) - 1) / (-z.re) ≤ B * Real.exp (-z.re * T) / (-z.re) := by
    apply div_le_div_of_nonneg_right _ hpos.le
    nlinarith
  exact hle.trans hsub

private noncomputable def newmanK (R : ℝ) (z : ℂ) : ℂ := (1 + z ^ 2 / (R : ℂ) ^ 2) / z

private lemma norm_newmanK_horiz {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R) (s : ℝ) (hs : |s| = R) :
    ‖newmanK R ((x : ℂ) + (s : ℂ) * I)‖ ≤ 3 * |x| / R ^ 2 := by
  set z : ℂ := (x : ℂ) + (s : ℂ) * I
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hs2 : s ^ 2 = R ^ 2 := by rw [← sq_abs s, hs]
  have hnum : 1 + z ^ 2 / (R : ℂ) ^ 2 = (x : ℂ) * ((x : ℂ) + 2 * (s : ℂ) * I) / (R : ℂ) ^ 2 := by
    have hs2C : (s : ℂ) ^ 2 = (R : ℂ) ^ 2 := by exact_mod_cast hs2
    field_simp
    simp only [z]; ring_nf; rw [Complex.I_sq, hs2C]; ring
  have hnorm_z : R ≤ ‖z‖ := by
    have : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    simpa [z, hs] using this
  have hnorm_fac : ‖(x : ℂ) + 2 * (s : ℂ) * I‖ ≤ 3 * R := by
    calc ‖(x : ℂ) + 2 * (s : ℂ) * I‖ ≤ ‖(x : ℂ)‖ + ‖2 * (s : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + 2 * |s| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 3 * R := by linarith
  unfold newmanK
  rw [hnum, norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hR.le]
  calc |x| * ‖(x : ℂ) + 2 * (s : ℂ) * I‖ / R ^ 2 / ‖z‖
    _ ≤ |x| * (3 * R) / R ^ 2 / R := by
        apply div_le_div₀ (by positivity)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_fac (abs_nonneg x)) (sq_nonneg R))
          hR hnorm_z
    _ = 3 * |x| / R ^ 2 := by field_simp

private lemma norm_newmanK_vert {R y : ℝ} (hR : 0 < R) (hy : |y| ≤ R) (s : ℝ) (hs : |s| = R) :
    ‖newmanK R ((s : ℂ) + (y : ℂ) * I)‖ ≤ 3 / R := by
  set z : ℂ := (s : ℂ) + (y : ℂ) * I
  have hnorm_z_ge : R ≤ ‖z‖ := by
    have : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    simpa [z, hs] using this
  have hnorm_z_sq : ‖z‖ ^ 2 ≤ 2 * R ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    have hs2 : s ^ 2 = R ^ 2 := by rw [← sq_abs s, hs]
    have hy2 : y ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
    nlinarith
  unfold newmanK
  rw [norm_div]
  have hnum : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 := by
    calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
      _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by simp [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
      _ ≤ 1 + (2 * R ^ 2) / R ^ 2 := by gcongr
      _ = 3 := by field_simp; ring
  exact div_le_div₀ (by positivity) hnum hR hnorm_z_ge

theorem newman_tauberian {f : ℝ → ℝ} {B : ℝ} {G : ℂ → ℂ} {U : Set ℂ}
    (hf_meas : Measurable f) (hf_bd : ∀ t, 0 ≤ t → |f t| ≤ B)
    (hU_open : IsOpen U) (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hG_diff : DifferentiableOn ℂ G U)
    (hG_eq : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * t)) :
    Tendsto (fun T : ℝ => gT f T 0) atTop (𝓝 (G 0)) := by
  have hB : 0 ≤ B := (abs_nonneg (f 0)).trans (hf_bd 0 le_rfl)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := max 1 (24 * B / (Real.pi * ε) + 1)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK : IsCompact (({0} : Set ℝ) ×ℂ Icc (-R) R) :=
    isCompact_singleton.reProdIm isCompact_Icc
  have hK_sub : (({0} : Set ℝ) ×ℂ Icc (-R) R) ⊆ U := fun z hz => hU_sub (by
    have : z.re = 0 := hz.1
    simp [this])
  obtain ⟨r, hr_pos, hr_sub⟩ := hK.exists_thickening_subset_open hU_open hK_sub
  set δ : ℝ := min (r / 2) (R / 2)
  have hδ : 0 < δ := lt_min (half_pos hr_pos) (half_pos hR)
  have hδR : δ < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hrect_sub : (Icc (-δ) R ×ℂ Icc (-R) R) ⊆ U := by
    intro z hz
    rcases le_or_gt 0 z.re with hre | hre
    · exact hU_sub hre
    · refine hr_sub ?_
      rw [Metric.mem_thickening_iff]
      refine ⟨(z.im : ℂ) * I, ⟨by simp, by simpa using hz.2⟩, ?_⟩
      rw [Complex.dist_eq]
      have hsub : z - (z.im : ℂ) * I = (z.re : ℂ) := by apply Complex.ext <;> simp
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hre]
      have : -z.re ≤ δ := by linarith [hz.1.1]
      exact this.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos))
  -- Helper for segment membership in [-δ, R] × [-R, R] \ {0}
  have hmem_horiz : ∀ (s : ℝ), |s| = R → ∀ x ∈ Icc (-δ) R,
      ((x : ℂ) + (s : ℂ) * I) ∈ Icc (-δ) R ×ℂ Icc (-R) R ∧ ((x : ℂ) + (s : ℂ) * I) ≠ 0 := by
    intro s hs x hx
    have hs_mem : s ∈ Icc (-R) R := abs_le.1 hs.le
    refine ⟨⟨by simpa using hx, by simpa using hs_mem⟩, fun h => ?_⟩
    have := congrArg Complex.im h; simp at this; rw [this, abs_zero] at hs; linarith
  have hmem_vert : ∀ (u : ℝ), u ∈ Icc (-δ) R → u ≠ 0 → ∀ y ∈ Icc (-R) R,
      ((u : ℂ) + (y : ℂ) * I) ∈ Icc (-δ) R ×ℂ Icc (-R) R ∧ ((u : ℂ) + (y : ℂ) * I) ≠ 0 := by
    intro u hu hu0 y hy
    refine ⟨⟨by simpa using hu, by simpa using hy⟩, fun h => ?_⟩
    have := congrArg Complex.re h; simp at this; exact hu0 this
  have hbd_seg : ∀ (γ : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn γ (Icc a b) →
      (∀ t ∈ Icc a b, γ t ∈ Icc (-δ) R ×ℂ Icc (-R) R ∧ γ t ≠ 0) →
      ∃ M ≥ 0, ∀ t ∈ Icc a b, ‖G (γ t) * newmanK R (γ t)‖ ≤ M := by
    intro γ a b _ hγc hγm
    have hc : ContinuousOn (fun t => ‖G (γ t) * newmanK R (γ t)‖) (Icc a b) := by
      refine ContinuousOn.norm ?_
      refine (hG_diff.continuousOn.comp hγc fun t ht => hrect_sub (hγm t ht).1).mul ?_
      refine ContinuousOn.div ?_ hγc fun t ht => (hγm t ht).2
      exact continuousOn_const.add ((hγc.pow 2).div_const _)
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc
    refine ⟨max M 0, le_max_right _ _, fun t ht => (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨M1, hM1_nn, hM1⟩ := hbd_seg (fun x => (x : ℂ) + (-R : ℝ) * I) (-δ) 0 (by linarith)
    (by fun_prop) (fun x hx => hmem_horiz (-R) (by rw [abs_neg, abs_of_pos hR]) x ⟨hx.1, hx.2.trans hR.le⟩)
  obtain ⟨M2, hM2_nn, hM2⟩ := hbd_seg (fun x => (x : ℂ) + (R : ℝ) * I) (-δ) 0 (by linarith)
    (by fun_prop) (fun x hx => hmem_horiz R (abs_of_pos hR) x ⟨hx.1, hx.2.trans hR.le⟩)
  obtain ⟨M3, hM3_nn, hM3⟩ := hbd_seg (fun y => ((-δ : ℝ) : ℂ) + (y : ℂ) * I) (-R) R (by linarith)
    (by fun_prop) (fun y hy => hmem_vert (-δ) ⟨le_rfl, by linarith⟩ (by linarith) y hy)
  set M : ℝ := max (max M1 M2) M3
  have hM_nn : 0 ≤ M := le_trans hM3_nn (le_max_right _ _)
  have hmain : ∀ T : ℝ, 0 < T →
      2 * Real.pi * ‖G 0 - gT f T 0‖ ≤
        24 * B / R + 2 * M / T + 2 * R * M * Real.exp (-δ * T) := by
    intro T hT
    set H : ℂ → ℂ := fun z => (G z - gT f T z) * Complex.exp (z * T) * (1 + z ^ 2 / (R : ℂ) ^ 2)
    have hH_diff : DifferentiableOn ℂ H U := by
      refine (((hG_diff.sub (differentiable_gT hf_meas hf_bd hT.le).differentiableOn).mul
        ((differentiable_id.mul_const (T : ℂ)).cexp.differentiableOn)).mul ?_)
      exact (differentiable_const 1).add ((differentiable_pow 2).div_const _) |>.differentiableOn
    have hH0 : H 0 = G 0 - gT f T 0 := by simp [H]
    have hH_diff0 : DifferentiableAt ℂ H 0 := hH_diff.differentiableAt (hU_open.mem_nhds (hU_sub (by simp)))
    let Q : ℂ → ℂ := Function.update (fun z => (H z - H 0) / z) 0 (deriv H 0)
    have hQ_cont : ContinuousOn Q (uIcc (-δ) R ×ℂ uIcc (-R) R) := by
      intro z hz
      rw [uIcc_of_le (by linarith : -δ ≤ R), uIcc_of_le (by linarith : -R ≤ R)] at hz
      rcases eq_or_ne z 0 with rfl | hz0
      · have hlim : Tendsto (fun w => (H w - H 0) / w) (𝓝[≠] 0) (𝓝 (deriv H 0)) := by
          simpa [slope_def_field, div_eq_inv_mul] using hH_diff0.hasDerivAt.tendsto_slope_zero
        exact (continuousAt_update_same.2 hlim).continuousWithinAt
      · have hdiffz : DifferentiableAt ℂ H z := hH_diff.differentiableAt (hU_open.mem_nhds (hrect_sub hz))
        have hcontz : ContinuousAt (fun w => (H w - H 0) / w) z :=
          ((hdiffz.continuousAt.sub continuousAt_const).div continuousAt_id hz0)
        refine (hcontz.congr ?_).continuousWithinAt
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw using (Function.update_of_ne hw _ _).symm
    have hQ_diff : ∀ z ∈ Ioo (min (-δ) R) (max (-δ) R) ×ℂ Ioo (min (-R) R) (max (-R) R) \ {0},
        DifferentiableAt ℂ Q z := by
      intro z hz
      have hz0 : z ≠ 0 := hz.2
      have hmem : z ∈ Icc (-δ) R ×ℂ Icc (-R) R := by
        rw [min_eq_left (by linarith), max_eq_right (by linarith),
          min_eq_left (by linarith), max_eq_right (by linarith)] at hz
        exact ⟨Ioo_subset_Icc_self hz.1.1, Ioo_subset_Icc_self hz.1.2⟩
      have hdiffz : DifferentiableAt ℂ H z := hH_diff.differentiableAt (hU_open.mem_nhds (hrect_sub hmem))
      have hd : DifferentiableAt ℂ (fun w => (H w - H 0) / w) z :=
        (hdiffz.sub (differentiableAt_const _)).div differentiableAt_id hz0
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw using Function.update_of_ne hw _ _
    have hrect0 := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable Q
      ((-δ : ℝ) + (-R : ℝ) * I) ((R : ℝ) + (R : ℝ) * I) {0} (Set.countable_singleton 0)
      (by simpa using hQ_cont) (by simpa using hQ_diff)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at hrect0
    have hK_eq : ∀ z : ℂ, z ≠ 0 → H z / z = (G z - gT f T z) * Complex.exp (z * T) * newmanK R z := by
      intro z _; unfold H newmanK; ring
    have hcont_Hz : ∀ (γ : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn γ (Icc a b) →
        (∀ t ∈ Icc a b, γ t ∈ Icc (-δ) R ×ℂ Icc (-R) R ∧ γ t ≠ 0) →
        IntervalIntegrable (fun t => H (γ t) / γ t) volume a b := by
      intro γ a b hab hγc hγm
      have hc : ContinuousOn (fun t => H (γ t) / γ t) (Icc a b) :=
        (hH_diff.continuousOn.comp hγc fun t ht => hrect_sub (hγm t ht).1).div hγc fun t ht => (hγm t ht).2
      exact hc.intervalIntegrable_of_Icc hab
    have hcont_inv : ∀ (γ : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn γ (Icc a b) →
        (∀ t ∈ Icc a b, γ t ≠ 0) →
        IntervalIntegrable (fun t => (γ t)⁻¹) volume a b := fun γ a b hab hγc hγ0 =>
      (hγc.inv₀ hγ0).intervalIntegrable_of_Icc hab
    have hQ_sub : ∀ (γ : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn γ (Icc a b) →
        (∀ t ∈ Icc a b, γ t ∈ Icc (-δ) R ×ℂ Icc (-R) R ∧ γ t ≠ 0) →
        (∫ t in a..b, Q (γ t)) = (∫ t in a..b, H (γ t) / γ t) - H 0 * (∫ t in a..b, (γ t)⁻¹) := by
      intro γ a b hab hγc hγm
      have hcongr : ∫ t in a..b, Q (γ t) = ∫ t in a..b, (H (γ t) / γ t - H 0 * (γ t)⁻¹) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hab] at ht
        have hne := (hγm t ht).2
        simp only [Q, Function.update_of_ne hne]; ring
      rw [hcongr, intervalIntegral.integral_sub (hcont_Hz γ a b hab hγc hγm)
        ((hcont_inv γ a b hab hγc fun t ht => (hγm t ht).2).const_mul _),
        intervalIntegral.integral_const_mul]
    have hbot := hQ_sub (fun x => (x : ℂ) + (-R : ℝ) * I) (-δ) R (by linarith) (by fun_prop)
      (hmem_horiz (-R) (by rw [abs_neg, abs_of_pos hR]))
    have htop := hQ_sub (fun x => (x : ℂ) + (R : ℝ) * I) (-δ) R (by linarith) (by fun_prop)
      (hmem_horiz R (abs_of_pos hR))
    have hright := hQ_sub (fun y => (R : ℂ) + (y : ℂ) * I) (-R) R (by linarith) (by fun_prop)
      (hmem_vert R ⟨by linarith, le_rfl⟩ hR.ne')
    have hleft := hQ_sub (fun y => ((-δ : ℝ) : ℂ) + (y : ℂ) * I) (-R) R (by linarith) (by fun_prop)
      (hmem_vert (-δ) ⟨le_rfl, by linarith⟩ (by linarith))
    rw [hbot, htop, hright, hleft] at hrect0
    have hinv := rect_integral_inv hδ hR hR hR
    have hformula : H 0 * (2 * Real.pi * I) =
        (∫ x : ℝ in (-δ)..R, H ((x : ℂ) + (-R : ℝ) * I) / ((x : ℂ) + (-R : ℝ) * I)) -
        (∫ x : ℝ in (-δ)..R, H ((x : ℂ) + (R : ℝ) * I) / ((x : ℂ) + (R : ℝ) * I)) +
        I • (∫ y : ℝ in (-R)..R, H ((R : ℂ) + (y : ℂ) * I) / ((R : ℂ) + (y : ℂ) * I)) -
        I • (∫ y : ℝ in (-R)..R, H (((-δ : ℝ) : ℂ) + (y : ℂ) * I) / (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) := by
      rw [← hinv]; simp only [smul_eq_mul] at hrect0 ⊢; linear_combination -hrect0
    have hsplit_bot : (∫ x : ℝ in (-δ)..R, H ((x : ℂ) + (-R : ℝ) * I) / ((x : ℂ) + (-R : ℝ) * I)) =
        (∫ x : ℝ in (-δ)..0, H ((x : ℂ) + (-R : ℝ) * I) / ((x : ℂ) + (-R : ℝ) * I)) +
        (∫ x : ℝ in (0 : ℝ)..R, H ((x : ℂ) + (-R : ℝ) * I) / ((x : ℂ) + (-R : ℝ) * I)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_Hz (fun x => (x : ℂ) + (-R : ℝ) * I) (-δ) 0 (by linarith) (by fun_prop)
          (fun x hx => hmem_horiz (-R) (by rw [abs_neg, abs_of_pos hR]) x ⟨hx.1, hx.2.trans hR.le⟩))
        (hcont_Hz (fun x => (x : ℂ) + (-R : ℝ) * I) 0 R hR.le (by fun_prop)
          (fun x hx => hmem_horiz (-R) (by rw [abs_neg, abs_of_pos hR]) x ⟨(by linarith : -δ ≤ 0).trans hx.1, hx.2⟩))).symm
    have hsplit_top : (∫ x : ℝ in (-δ)..R, H ((x : ℂ) + (R : ℝ) * I) / ((x : ℂ) + (R : ℝ) * I)) =
        (∫ x : ℝ in (-δ)..0, H ((x : ℂ) + (R : ℝ) * I) / ((x : ℂ) + (R : ℝ) * I)) +
        (∫ x : ℝ in (0 : ℝ)..R, H ((x : ℂ) + (R : ℝ) * I) / ((x : ℂ) + (R : ℝ) * I)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_Hz (fun x => (x : ℂ) + (R : ℝ) * I) (-δ) 0 (by linarith) (by fun_prop)
          (fun x hx => hmem_horiz R (abs_of_pos hR) x ⟨hx.1, hx.2.trans hR.le⟩))
        (hcont_Hz (fun x => (x : ℂ) + (R : ℝ) * I) 0 R hR.le (by fun_prop)
          (fun x hx => hmem_horiz R (abs_of_pos hR) x ⟨(by linarith : -δ ≤ 0).trans hx.1, hx.2⟩))).symm
    have hbd_right_horiz : ∀ s : ℝ, |s| = R →
        ‖∫ x : ℝ in (0 : ℝ)..R, H ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) + (s : ℂ) * I)‖ ≤ 3 * B / R := by
      intro s hs
      have h1 : ‖∫ x : ℝ in (0 : ℝ)..R, H ((x : ℂ) + (s : ℂ) * I) / ((x : ℂ) + (s : ℂ) * I)‖ ≤
          (3 * B / R ^ 2) * |R - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
        rw [uIoc_of_le hR.le] at hx
        set z : ℂ := (x : ℂ) + (s : ℂ) * I
        have hz_re : z.re = x := by simp [z]
        have hz_pos : 0 < z.re := by linarith [hx.1]
        have hz0 : z ≠ 0 := fun h => by
          have := congrArg Complex.im h; simp [z] at this; rw [this, abs_zero] at hs; linarith
        rw [hK_eq z hz0, norm_mul, norm_mul, hG_eq z hz_pos, Complex.norm_exp]
        have hexp : (z * (T : ℂ)).re = x * T := by simp [z]
        rw [hexp]
        have hdiff_bd := norm_g_sub_gT_le hf_meas hf_bd hT.le hz_pos
        rw [hz_re] at hdiff_bd
        have hK_bd := norm_newmanK_horiz hR (by rw [abs_of_pos hx.1]; exact hx.2) s hs
        rw [abs_of_pos hx.1] at hK_bd
        have hprod : B * Real.exp (-x * T) / x * Real.exp (x * T) * (3 * x / R ^ 2) = 3 * B / R ^ 2 := by
          have hexp1 : Real.exp (-x * T) * Real.exp (x * T) = 1 := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          have hx' : x ≠ 0 := hx.1.ne'
          calc B * Real.exp (-x * T) / x * Real.exp (x * T) * (3 * x / R ^ 2)
            _ = B * (Real.exp (-x * T) * Real.exp (x * T)) * (3 * x / x) / R ^ 2 := by ring
            _ = 3 * B / R ^ 2 := by rw [hexp1, mul_div_cancel_right₀ _ hx']; ring
        have hxpos : 0 < x := hx.1
        calc ‖(∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * t)) - gT f T z‖ *
              Real.exp (x * T) * ‖newmanK R z‖
          _ ≤ (B * Real.exp (-x * T) / x) * Real.exp (x * T) * (3 * x / R ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hdiff_bd (Real.exp_nonneg _)) hK_bd
                (norm_nonneg _) (by positivity)
          _ = 3 * B / R ^ 2 := hprod
      rw [sub_zero, abs_of_pos hR] at h1
      calc _ ≤ 3 * B / R ^ 2 * R := h1
        _ = 3 * B / R := by field_simp
    have hbd_right_vert : ‖I • (∫ y : ℝ in (-R)..R, H ((R : ℂ) + (y : ℂ) * I) / ((R : ℂ) + (y : ℂ) * I))‖ ≤
        6 * B / R := by
      rw [smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
      have h1 : ‖∫ y : ℝ in (-R)..R, H ((R : ℂ) + (y : ℂ) * I) / ((R : ℂ) + (y : ℂ) * I)‖ ≤
          (3 * B / R ^ 2) * |R - (-R)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
        rw [uIoc_of_le (by linarith : -R ≤ R)] at hy
        set z : ℂ := (R : ℂ) + (y : ℂ) * I
        have hz_re : z.re = R := by simp [z]
        have hz_pos : 0 < z.re := by linarith
        have hz0 : z ≠ 0 := fun h => by have := congrArg Complex.re h; simp [z] at this; linarith
        rw [hK_eq z hz0, norm_mul, norm_mul, hG_eq z hz_pos, Complex.norm_exp]
        have hexp : (z * (T : ℂ)).re = R * T := by simp [z]
        rw [hexp]
        have hdiff_bd := norm_g_sub_gT_le hf_meas hf_bd hT.le hz_pos
        rw [hz_re] at hdiff_bd
        have hy_abs : |y| ≤ R := abs_le.2 ⟨hy.1.le, hy.2⟩
        have hK_bd := norm_newmanK_vert hR hy_abs R (abs_of_pos hR)
        have hprod : B * Real.exp (-R * T) / R * Real.exp (R * T) * (3 / R) = 3 * B / R ^ 2 := by
          have hexp1 : Real.exp (-R * T) * Real.exp (R * T) = 1 := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          calc B * Real.exp (-R * T) / R * Real.exp (R * T) * (3 / R)
            _ = B * (Real.exp (-R * T) * Real.exp (R * T)) * 3 / R ^ 2 := by ring
            _ = 3 * B / R ^ 2 := by rw [hexp1]; ring
        calc ‖(∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * t)) - gT f T z‖ *
              Real.exp (R * T) * ‖newmanK R z‖
          _ ≤ (B * Real.exp (-R * T) / R) * Real.exp (R * T) * (3 / R) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hdiff_bd (Real.exp_nonneg _)) hK_bd
                (norm_nonneg _) (by positivity)
          _ = 3 * B / R ^ 2 := hprod
      have h2R : |R - (-R)| = 2 * R := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
      rw [h2R] at h1
      calc _ ≤ 3 * B / R ^ 2 * (2 * R) := h1
        _ = 6 * B / R := by field_simp; ring
    set F1 : ℂ → ℂ := fun z => G z * Complex.exp (z * T) * newmanK R z
    set F2 : ℂ → ℂ := fun z => gT f T z * Complex.exp (z * T) * newmanK R z
    have hF12_eq : ∀ z : ℂ, z ≠ 0 → H z / z = F1 z - F2 z := fun z hz0 => by
      rw [hK_eq z hz0]; simp only [F1, F2]; ring
    have hF1_int : ∀ (γ : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn γ (Icc a b) →
        (∀ t ∈ Icc a b, γ t ∈ Icc (-δ) R ×ℂ Icc (-R) R ∧ γ t ≠ 0) →
        IntervalIntegrable (fun t => F1 (γ t)) volume a b := by
      intro γ a b hab hγc hγm
      have hc : ContinuousOn (fun t => F1 (γ t)) (Icc a b) := by
        refine ((hG_diff.continuousOn.comp hγc fun t ht => hrect_sub (hγm t ht).1).mul
          (Complex.continuous_exp.comp_continuousOn (hγc.mul continuousOn_const))).mul ?_
        exact (continuousOn_const.add ((hγc.pow 2).div_const _)).div hγc fun t ht => (hγm t ht).2
      exact hc.intervalIntegrable_of_Icc hab
    have hF2_diff : DifferentiableOn ℂ F2 ({0}ᶜ) := by
      intro z hz
      have hz0 : z ≠ 0 := hz
      have hd1 : DifferentiableAt ℂ (gT f T) z := differentiable_gT hf_meas hf_bd hT.le z
      have hd2 : DifferentiableAt ℂ (fun w => Complex.exp (w * T)) z :=
        ((differentiableAt_id).mul_const (T : ℂ)).cexp
      have hd3 : DifferentiableAt ℂ (newmanK R) z :=
        ((differentiableAt_const 1).add ((differentiableAt_pow 2).div_const _)).div differentiableAt_id hz0
      exact ((hd1.mul hd2).mul hd3).differentiableWithinAt
    have hF2_int : ∀ (γ : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn γ (Icc a b) →
        (∀ t ∈ Icc a b, γ t ≠ 0) →
        IntervalIntegrable (fun t => F2 (γ t)) volume a b := fun γ a b hab hγc hγ0 =>
      (hF2_diff.continuousOn.comp hγc fun t ht => hγ0 t ht).intervalIntegrable_of_Icc hab
    have hleft_split : ∀ (γ : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn γ (Icc a b) →
        (∀ t ∈ Icc a b, γ t ∈ Icc (-δ) R ×ℂ Icc (-R) R ∧ γ t ≠ 0) →
        (∫ t in a..b, H (γ t) / γ t) = (∫ t in a..b, F1 (γ t)) - (∫ t in a..b, F2 (γ t)) := by
      intro γ a b hab hγc hγm
      rw [← intervalIntegral.integral_sub (hF1_int γ a b hab hγc hγm)
        (hF2_int γ a b hab hγc fun t ht => (hγm t ht).2)]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hab] at ht; exact hF12_eq _ (hγm t ht).2
    have hF2_cauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F2
      ((-R : ℝ) + (-R : ℝ) * I) ((-δ : ℝ) + (R : ℝ) * I) (hF2_diff.mono fun z hz => by
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, add_im, mul_im, zero_add] at hz
        rw [uIcc_of_le (by linarith : -R ≤ -δ)] at hz
        intro h0; subst h0
        have : (0 : ℝ) ≤ -δ := by simpa using hz.1.2
        linarith)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at hF2_cauchy
    have hF2_bot_join : (∫ x : ℝ in (-R)..(-δ), F2 ((x : ℂ) + (-R : ℝ) * I)) +
        (∫ x : ℝ in (-δ)..0, F2 ((x : ℂ) + (-R : ℝ) * I)) =
        ∫ x : ℝ in (-R)..0, F2 ((x : ℂ) + (-R : ℝ) * I) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hF2_int (fun x => (x : ℂ) + (-R : ℝ) * I) (-R) (-δ) (by linarith) (by fun_prop)
          (fun x _ h => by have := congrArg Complex.im h; simp at this; linarith))
        (hF2_int (fun x => (x : ℂ) + (-R : ℝ) * I) (-δ) 0 (by linarith) (by fun_prop)
          (fun x _ h => by have := congrArg Complex.im h; simp at this; linarith))
    have hF2_top_join : (∫ x : ℝ in (-R)..(-δ), F2 ((x : ℂ) + (R : ℝ) * I)) +
        (∫ x : ℝ in (-δ)..0, F2 ((x : ℂ) + (R : ℝ) * I)) =
        ∫ x : ℝ in (-R)..0, F2 ((x : ℂ) + (R : ℝ) * I) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hF2_int (fun x => (x : ℂ) + (R : ℝ) * I) (-R) (-δ) (by linarith) (by fun_prop)
          (fun x _ h => by have := congrArg Complex.im h; simp at this; linarith))
        (hF2_int (fun x => (x : ℂ) + (R : ℝ) * I) (-δ) 0 (by linarith) (by fun_prop)
          (fun x _ h => by have := congrArg Complex.im h; simp at this; linarith))
    have hF2_shift :
        (∫ x : ℝ in (-δ)..0, F2 ((x : ℂ) + (-R : ℝ) * I)) -
        (∫ x : ℝ in (-δ)..0, F2 ((x : ℂ) + (R : ℝ) * I)) -
        I • (∫ y : ℝ in (-R)..R, F2 (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) =
        (∫ x : ℝ in (-R)..0, F2 ((x : ℂ) + (-R : ℝ) * I)) -
        (∫ x : ℝ in (-R)..0, F2 ((x : ℂ) + (R : ℝ) * I)) -
        I • (∫ y : ℝ in (-R)..R, F2 (((-R : ℝ) : ℂ) + (y : ℂ) * I)) := by
      simp only [smul_eq_mul] at hF2_cauchy ⊢
      linear_combination hF2_bot_join - hF2_top_join - hF2_cauchy
    have hbd_F2_horiz : ∀ s : ℝ, |s| = R →
        ‖∫ x : ℝ in (-R)..0, F2 ((x : ℂ) + (s : ℂ) * I)‖ ≤ 3 * B / R := by
      intro s hs
      have h1 : ‖∫ x : ℝ in (-R)..0, F2 ((x : ℂ) + (s : ℂ) * I)‖ ≤ (3 * B / R ^ 2) * |0 - (-R)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
        have hne : ∀ᵐ (x : ℝ) ∂volume, x ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [hne] with x hne hx
        rw [uIoc_of_le (by linarith : -R ≤ 0)] at hx
        have hxneg : x < 0 := lt_of_le_of_ne hx.2 hne
        set z : ℂ := (x : ℂ) + (s : ℂ) * I
        have hz_re : z.re = x := by simp [z]
        simp only [F2]
        rw [norm_mul, norm_mul, Complex.norm_exp]
        have hexp : (z * (T : ℂ)).re = x * T := by simp [z]
        rw [hexp]
        have hgT_bd := norm_gT_le_of_re_neg hf_bd hT.le (z := z) (by linarith)
        rw [hz_re] at hgT_bd
        have hK_bd := norm_newmanK_horiz hR (by rw [abs_of_neg hxneg]; linarith [hx.1]) s hs
        rw [abs_of_neg hxneg] at hK_bd
        have hprod : B * Real.exp (-x * T) / (-x) * Real.exp (x * T) * (3 * (-x) / R ^ 2) = 3 * B / R ^ 2 := by
          have hexp1 : Real.exp (-x * T) * Real.exp (x * T) = 1 := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          have hnx : -x ≠ 0 := by linarith
          calc B * Real.exp (-x * T) / (-x) * Real.exp (x * T) * (3 * (-x) / R ^ 2)
            _ = B * (Real.exp (-x * T) * Real.exp (x * T)) * (3 * (-x) / (-x)) / R ^ 2 := by ring
            _ = 3 * B / R ^ 2 := by rw [hexp1, mul_div_cancel_right₀ _ hnx]; ring
        have hnx_pos : 0 < -x := by linarith
        calc ‖gT f T z‖ * Real.exp (x * T) * ‖newmanK R z‖
          _ ≤ (B * Real.exp (-x * T) / (-x)) * Real.exp (x * T) * (3 * (-x) / R ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hgT_bd (Real.exp_nonneg _)) hK_bd
                (norm_nonneg _) (by positivity)
          _ = 3 * B / R ^ 2 := hprod
      rw [sub_neg_eq_add, zero_add, abs_of_pos hR] at h1
      calc _ ≤ 3 * B / R ^ 2 * R := h1
        _ = 3 * B / R := by field_simp
    have hbd_F2_vert : ‖I • (∫ y : ℝ in (-R)..R, F2 (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤ 6 * B / R := by
      rw [smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
      have h1 : ‖∫ y : ℝ in (-R)..R, F2 (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          (3 * B / R ^ 2) * |R - (-R)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
        rw [uIoc_of_le (by linarith : -R ≤ R)] at hy
        set z : ℂ := ((-R : ℝ) : ℂ) + (y : ℂ) * I
        have hz_re : z.re = -R := by simp [z]
        simp only [F2]
        rw [norm_mul, norm_mul, Complex.norm_exp]
        have hexp : (z * (T : ℂ)).re = -R * T := by simp [z]
        rw [hexp]
        have hgT_bd := norm_gT_le_of_re_neg hf_bd hT.le (z := z) (by linarith)
        rw [hz_re, neg_neg] at hgT_bd
        have hK_bd := norm_newmanK_vert hR (abs_le.2 ⟨hy.1.le, hy.2⟩) (-R) (by rw [abs_neg, abs_of_pos hR])
        have hprod : B * Real.exp (R * T) / R * Real.exp (-R * T) * (3 / R) = 3 * B / R ^ 2 := by
          have hexp1 : Real.exp (R * T) * Real.exp (-R * T) = 1 := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          calc B * Real.exp (R * T) / R * Real.exp (-R * T) * (3 / R)
            _ = B * (Real.exp (R * T) * Real.exp (-R * T)) * 3 / R ^ 2 := by ring
            _ = 3 * B / R ^ 2 := by rw [hexp1]; ring
        have hRmul : - -R = R := neg_neg R
        calc ‖gT f T z‖ * Real.exp (-R * T) * ‖newmanK R z‖
          _ ≤ (B * Real.exp (R * T) / R) * Real.exp (-R * T) * (3 / R) := by
              have hgT_bd' : ‖gT f T z‖ ≤ B * Real.exp (R * T) / R := by
                simpa [neg_mul] using hgT_bd
              exact mul_le_mul (mul_le_mul_of_nonneg_right hgT_bd' (Real.exp_nonneg _)) hK_bd
                (norm_nonneg _) (by positivity)
          _ = 3 * B / R ^ 2 := hprod
      have h2R : |R - (-R)| = 2 * R := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
      rw [h2R] at h1
      calc _ ≤ 3 * B / R ^ 2 * (2 * R) := h1
        _ = 6 * B / R := by field_simp; ring
    have hbd_F1_horiz : ∀ (s : ℝ), (∀ x ∈ Icc (-δ) 0, ‖G ((x : ℂ) + (s : ℂ) * I) * newmanK R ((x : ℂ) + (s : ℂ) * I)‖ ≤ M) →
        ‖∫ x : ℝ in (-δ)..0, F1 ((x : ℂ) + (s : ℂ) * I)‖ ≤ M / T := by
      intro s hMs
      have hle : ‖∫ x : ℝ in (-δ)..0, F1 ((x : ℂ) + (s : ℂ) * I)‖ ≤
          ∫ x : ℝ in (-δ)..0, M * Real.exp (x * T) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
          ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).const_mul M |>.intervalIntegrable _ _)
        filter_upwards with x hx
        have hF1 : ‖F1 ((x : ℂ) + (s : ℂ) * I)‖ =
            ‖G ((x : ℂ) + (s : ℂ) * I) * newmanK R ((x : ℂ) + (s : ℂ) * I)‖ * Real.exp (x * T) := by
          simp only [F1]
          rw [show G ((x : ℂ) + (s : ℂ) * I) * Complex.exp (((x : ℂ) + (s : ℂ) * I) * T) *
              newmanK R ((x : ℂ) + (s : ℂ) * I) =
              (G ((x : ℂ) + (s : ℂ) * I) * newmanK R ((x : ℂ) + (s : ℂ) * I)) *
              Complex.exp (((x : ℂ) + (s : ℂ) * I) * T) by ring, norm_mul, Complex.norm_exp]
          have : (((x : ℂ) + (s : ℂ) * I) * (T : ℂ)).re = x * T := by simp
          rw [this]
        rw [hF1]
        exact mul_le_mul_of_nonneg_right (hMs x ⟨hx.1.le, hx.2⟩) (Real.exp_nonneg _)
      have heval : ∫ x : ℝ in (-δ)..0, M * Real.exp (x * T) = M * (1 - Real.exp (-δ * T)) / T := by
        rw [intervalIntegral.integral_const_mul]
        have hd : ∀ x ∈ uIcc (-δ) 0,
            HasDerivAt (fun u : ℝ => Real.exp (u * T) / T) (Real.exp (x * T)) x := by
          intro x _
          have h1 : HasDerivAt (fun u : ℝ => u * T) T x := by simpa using (hasDerivAt_id x).mul_const T
          exact ((h1.exp).div_const T).congr_deriv (by field_simp)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _)]
        simp; ring
      rw [heval] at hle
      refine hle.trans ?_
      apply div_le_div_of_nonneg_right _ hT.le
      nlinarith [Real.exp_pos (-δ * T)]
    have hbd_F1_vert : ‖I • (∫ y : ℝ in (-R)..R, F1 (((-δ : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
        2 * R * M * Real.exp (-δ * T) := by
      rw [smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
      have h1 : ‖∫ y : ℝ in (-R)..R, F1 (((-δ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          (M * Real.exp (-δ * T)) * |R - (-R)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
        rw [uIoc_of_le (by linarith : -R ≤ R)] at hy
        have hF1 : ‖F1 (((-δ : ℝ) : ℂ) + (y : ℂ) * I)‖ =
            ‖G (((-δ : ℝ) : ℂ) + (y : ℂ) * I) * newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I)‖ *
              Real.exp (-δ * T) := by
          simp only [F1]
          rw [show G (((-δ : ℝ) : ℂ) + (y : ℂ) * I) * Complex.exp ((((-δ : ℝ) : ℂ) + (y : ℂ) * I) * T) *
              newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I) =
              (G (((-δ : ℝ) : ℂ) + (y : ℂ) * I) * newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) *
              Complex.exp ((((-δ : ℝ) : ℂ) + (y : ℂ) * I) * T) by ring, norm_mul, Complex.norm_exp]
          have : ((((-δ : ℝ) : ℂ) + (y : ℂ) * I) * (T : ℂ)).re = -δ * T := by simp
          rw [this]
        rw [hF1]
        exact mul_le_mul_of_nonneg_right ((hM3 y ⟨hy.1.le, hy.2⟩).trans (le_max_right _ _)) (Real.exp_nonneg _)
      have h2R : |R - (-R)| = 2 * R := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
      rw [h2R] at h1; linarith
    have hbot_l := hleft_split (fun x => (x : ℂ) + (-R : ℝ) * I) (-δ) 0 (by linarith) (by fun_prop)
      (fun x hx => hmem_horiz (-R) (by rw [abs_neg, abs_of_pos hR]) x ⟨hx.1, hx.2.trans hR.le⟩)
    have htop_l := hleft_split (fun x => (x : ℂ) + (R : ℝ) * I) (-δ) 0 (by linarith) (by fun_prop)
      (fun x hx => hmem_horiz R (abs_of_pos hR) x ⟨hx.1, hx.2.trans hR.le⟩)
    have hvert_l := hleft_split (fun y => ((-δ : ℝ) : ℂ) + (y : ℂ) * I) (-R) R (by linarith) (by fun_prop)
      (hmem_vert (-δ) ⟨le_rfl, by linarith⟩ (by linarith))
    rw [hsplit_bot, hsplit_top, hbot_l, htop_l, hvert_l, smul_sub] at hformula
    have hdecomp : H 0 * (2 * Real.pi * I) =
        ((∫ x : ℝ in (0 : ℝ)..R, H ((x : ℂ) + (-R : ℝ) * I) / ((x : ℂ) + (-R : ℝ) * I)) -
         (∫ x : ℝ in (0 : ℝ)..R, H ((x : ℂ) + (R : ℝ) * I) / ((x : ℂ) + (R : ℝ) * I)) +
         I • (∫ y : ℝ in (-R)..R, H ((R : ℂ) + (y : ℂ) * I) / ((R : ℂ) + (y : ℂ) * I))) +
        ((∫ x : ℝ in (-δ)..0, F1 ((x : ℂ) + (-R : ℝ) * I)) -
         (∫ x : ℝ in (-δ)..0, F1 ((x : ℂ) + (R : ℝ) * I)) -
         I • (∫ y : ℝ in (-R)..R, F1 (((-δ : ℝ) : ℂ) + (y : ℂ) * I))) -
        ((∫ x : ℝ in (-R)..0, F2 ((x : ℂ) + (-R : ℝ) * I)) -
         (∫ x : ℝ in (-R)..0, F2 ((x : ℂ) + (R : ℝ) * I)) -
         I • (∫ y : ℝ in (-R)..R, F2 (((-R : ℝ) : ℂ) + (y : ℂ) * I))) := by
      rw [← hF2_shift]; linear_combination hformula
    have hnorm_lhs : ‖H 0 * (2 * Real.pi * I)‖ = 2 * Real.pi * ‖G 0 - gT f T 0‖ := by
      rw [hH0, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; ring
    rw [← hnorm_lhs, hdecomp]
    have hb1 := hbd_right_horiz (-R) (by rw [abs_neg, abs_of_pos hR])
    have hb2 := hbd_right_horiz R (abs_of_pos hR)
    have hb3 := hbd_right_vert
    have hb4 := hbd_F1_horiz (-R) fun x hx => (hM1 x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hb5 := hbd_F1_horiz R fun x hx => (hM2 x hx).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hb6 := hbd_F1_vert
    have hb7 := hbd_F2_horiz (-R) (by rw [abs_neg, abs_of_pos hR])
    have hb8 := hbd_F2_horiz R (abs_of_pos hR)
    have hb9 := hbd_F2_vert
    have ht1 : ‖(∫ x : ℝ in (0 : ℝ)..R, H ((x : ℂ) + (-R : ℝ) * I) / ((x : ℂ) + (-R : ℝ) * I)) -
         (∫ x : ℝ in (0 : ℝ)..R, H ((x : ℂ) + (R : ℝ) * I) / ((x : ℂ) + (R : ℝ) * I)) +
         I • (∫ y : ℝ in (-R)..R, H ((R : ℂ) + (y : ℂ) * I) / ((R : ℂ) + (y : ℂ) * I))‖ ≤ 12 * B / R :=
      (norm_add_le _ _).trans <| (add_le_add (norm_sub_le _ _) le_rfl).trans <|
        (add_le_add (add_le_add hb1 hb2) hb3).trans_eq (by ring)
    have ht2 : ‖(∫ x : ℝ in (-δ)..0, F1 ((x : ℂ) + (-R : ℝ) * I)) -
         (∫ x : ℝ in (-δ)..0, F1 ((x : ℂ) + (R : ℝ) * I)) -
         I • (∫ y : ℝ in (-R)..R, F1 (((-δ : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
         2 * M / T + 2 * R * M * Real.exp (-δ * T) :=
      (norm_sub_le _ _).trans <| (add_le_add (norm_sub_le _ _) le_rfl).trans <|
        (add_le_add (add_le_add hb4 hb5) hb6).trans_eq (by ring)
    have ht3 : ‖(∫ x : ℝ in (-R)..0, F2 ((x : ℂ) + (-R : ℝ) * I)) -
         (∫ x : ℝ in (-R)..0, F2 ((x : ℂ) + (R : ℝ) * I)) -
         I • (∫ y : ℝ in (-R)..R, F2 (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤ 12 * B / R :=
      (norm_sub_le _ _).trans <| (add_le_add (norm_sub_le _ _) le_rfl).trans <|
        (add_le_add (add_le_add hb7 hb8) hb9).trans_eq (by ring)
    exact (norm_sub_le _ _).trans <| (add_le_add (norm_add_le _ _) le_rfl).trans <|
      (add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring)
  have hterm1 : 24 * B / R < Real.pi * ε := by
    have hR_ge : 24 * B / (Real.pi * ε) + 1 ≤ R := le_max_right _ _
    have hpiε : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
    rw [div_lt_iff₀ hR]
    have := (div_le_iff₀ hpiε).1 (by linarith : 24 * B / (Real.pi * ε) ≤ R - 1)
    nlinarith
  have hlim_tail : Tendsto (fun T : ℝ => 2 * M / T + 2 * R * M * Real.exp (-δ * T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => 2 * M / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun T : ℝ => 2 * R * M * Real.exp (-δ * T)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun T : ℝ => -δ * T) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      have hexp : Tendsto (fun T : ℝ => Real.exp (-δ * T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hneg
      simpa using hexp.const_mul (2 * R * M)
    simpa using h1.add h2
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 (hlim_tail.eventually (gt_mem_nhds (mul_pos Real.pi_pos hε)))
  refine ⟨max T₀ 1, fun T hT => ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hT)
  have hT1 := hT₀ T (le_trans (le_max_left _ _) hT)
  have hm := hmain T hTpos
  rw [Complex.dist_eq, norm_sub_rev]
  have hpi2 : 0 < 2 * Real.pi := by positivity
  nlinarith

-- Part 3: Application to ψ₁(x) = ∑_{n ≤ x, n ≡ 1 [4]} Λ(n)
private noncomputable def psi1 (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) n

private lemma psi1_nonneg (x : ℝ) : 0 ≤ psi1 x :=
  Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg _ n

private lemma psi1_mono : Monotone psi1 := by
  intro x y hxy
  exact Finset.sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.floor_mono hxy))
    fun n _ _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg _ n

private lemma psi1_le (x : ℝ) (hx : 0 ≤ x) : psi1 x ≤ (Real.log 4 + 4) * x := by
  have h1 : psi1 x ≤ Chebyshev.psi x :=
    Finset.sum_le_sum fun n _ => ArithmeticFunction.vonMangoldt.residueClass_le _ n
  exact h1.trans (Chebyshev.psi_le_const_mul_self hx)

private lemma measurable_psi1 : Measurable psi1 := by
  have : psi1 = (fun k : ℕ => ∑ n ∈ Ioc 0 k, ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) n) ∘
      Nat.floor := rfl
  rw [this]
  exact (measurable_of_countable _).comp Nat.measurable_floor

private noncomputable def f4 (t : ℝ) : ℝ := psi1 (Real.exp t) * Real.exp (-t) - 1 / 2

private noncomputable def G4 (z : ℂ) : ℂ :=
  (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod 4) (z + 1) - 1 / 2) / (z + 1)

private def U4 : Set ℂ :=
  {z : ℂ | z + 1 ≠ 0 ∧ DirichletCharacter.LFunctionTrivChar₁ 4 (z + 1) ≠ 0 ∧
    ∀ χ : DirichletCharacter ℂ 4, χ ≠ 1 → DirichletCharacter.LFunction χ (z + 1) ≠ 0}

private lemma isOpen_U4 : IsOpen U4 := by
  have h1 : IsOpen {z : ℂ | z + 1 ≠ 0} :=
    isOpen_ne.preimage (continuous_id.add continuous_const)
  have h2 : IsOpen {z : ℂ | DirichletCharacter.LFunctionTrivChar₁ 4 (z + 1) ≠ 0} :=
    isOpen_ne.preimage ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 4).continuous.comp
      (continuous_id.add continuous_const))
  have h3 : IsOpen {z : ℂ | ∀ χ : DirichletCharacter ℂ 4, χ ≠ 1 →
      DirichletCharacter.LFunction χ (z + 1) ≠ 0} := by
    have : {z : ℂ | ∀ χ : DirichletCharacter ℂ 4, χ ≠ 1 →
        DirichletCharacter.LFunction χ (z + 1) ≠ 0} =
        ⋂ χ : {χ : DirichletCharacter ℂ 4 // χ ≠ 1},
          {z : ℂ | DirichletCharacter.LFunction χ.1 (z + 1) ≠ 0} := by
      ext z; simp
    rw [this]
    refine isOpen_iInter_of_finite fun χ => ?_
    exact isOpen_ne.preimage ((DirichletCharacter.differentiable_LFunction χ.2).continuous.comp
      (continuous_id.add continuous_const))
  exact h1.inter (h2.inter h3)

private lemma halfPlane_sub_U4 : {z : ℂ | 0 ≤ z.re} ⊆ U4 := by
  intro z hz
  change 0 ≤ z.re at hz
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨fun h => by have := congrArg Complex.re h; simp at this; linarith, ?_, fun χ hχ => ?_⟩
  · rcases eq_or_ne (z + 1) 1 with h1 | h1
    · rw [h1]; exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 4
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne h1]
      exact mul_ne_zero (sub_ne_zero.2 h1)
        (DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

private lemma differentiableOn_G4 : DifferentiableOn ℂ G4 U4 := by
  intro z hz
  obtain ⟨hz1, htriv, hchars⟩ := hz
  have hd_shift : Differentiable ℂ (fun w : ℂ => w + 1) := differentiable_id.add (differentiable_const 1)
  have hd_triv : Differentiable ℂ (DirichletCharacter.LFunctionTrivChar₁ 4) :=
    DirichletCharacter.differentiable_LFunctionTrivChar₁ 4
  have hd_aux : DifferentiableAt ℂ (fun w => ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod 4) (w + 1)) z := by
    unfold ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux
    refine (differentiableAt_const _).mul (DifferentiableAt.sub ?_ ?_)
    · exact ((hd_triv.deriv.comp hd_shift) z).neg.div ((hd_triv.comp hd_shift) z) htriv
    · refine DifferentiableAt.fun_sum fun χ hχ => ?_
      have hne : χ ≠ 1 := by simpa using hχ
      have hdχ : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
        DirichletCharacter.differentiable_LFunction hne
      exact ((differentiableAt_const _).mul ((hdχ.deriv.comp hd_shift) z)).div
        ((hdχ.comp hd_shift) z) (hchars χ hne)
  exact ((hd_aux.sub (differentiableAt_const _)).div (hd_shift z) hz1).differentiableWithinAt

private lemma hasDerivAt_cpow_neg (s : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t := by
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hfun : (fun u : ℝ => (u : ℂ) ^ (-s)) =ᶠ[𝓝 t] fun u : ℝ => Complex.exp ((Real.log u : ℂ) * (-s)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    rw [Complex.cpow_def_of_ne_zero huC, Complex.ofReal_log hu.le]
  have h1 : HasDerivAt (fun u : ℝ => Complex.exp ((Real.log u : ℂ) * (-s)))
      (Complex.exp ((Real.log t : ℂ) * (-s)) * (((t⁻¹ : ℝ) : ℂ) * (-s))) t :=
    (((Real.hasDerivAt_log ht.ne').ofReal_comp).mul_const (-s)).cexp
  refine (h1.congr_of_eventuallyEq hfun).congr_deriv ?_
  have hcp : Complex.exp ((Real.log t : ℂ) * (-s)) = (t : ℂ) ^ (-s) := by
    rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht.le]
  rw [hcp, Complex.cpow_sub _ _ htC, Complex.cpow_one]
  push_cast; field_simp

private lemma integral_cpow_Ioi {z : ℂ} (hz : 0 < z.re) :
    ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (-z - 1) = 1 / z := by
  have hz0 : z ≠ 0 := fun h => by subst h; simp at hz
  have hderiv : ∀ u ∈ Ici (1 : ℝ),
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-z) / (-z)) ((u : ℂ) ^ (-z - 1)) u := by
    intro u hu
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    exact ((hasDerivAt_cpow_neg z hu0).div_const (-z)).congr_deriv (by
      have hnz : -z ≠ 0 := neg_ne_zero.2 hz0
      field_simp)
  have hlim : Tendsto (fun t : ℝ => (t : ℂ) ^ (-z) / (-z)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun t : ℝ => t ^ (-z.re) / ‖-z‖) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop hz).div_const ‖-z‖
      simpa using this
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp
  have hint : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-z - 1)) (Ioi (1 : ℝ)) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (show -z.re - 1 < -1 by linarith) zero_lt_one)
      (Complex.measurable_ofReal.pow_const (-z - 1)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hu)]
    simp
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simpa [one_div, neg_div] using heval

private lemma laplace_f4_eq {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), (f4 t : ℂ) * Complex.exp (-z * t) = G4 z := by
  set s : ℂ := z + 1
  have hs : 1 < s.re := by simp [s]; linarith
  have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  -- Step 1: Change of variables t = log u (u ∈ Ioi 1)
  have hchg : ∫ t in Ioi (0 : ℝ), (f4 t : ℂ) * Complex.exp (-z * t) =
      ∫ u in Ioi (1 : ℝ), ((psi1 u : ℂ) * (u : ℂ) ^ (-s - 1) - (1 / 2 : ℂ) * (u : ℂ) ^ (-z - 1)) := by
    have h1 := MeasureTheory.integral_comp_log_Ioi
      (fun t : ℝ => (f4 t : ℂ) * Complex.exp (-z * t)) zero_lt_one
    rw [Real.log_one] at h1
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := zero_lt_one.trans hu
    have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    have hexp : Complex.exp (-z * (Real.log u : ℂ)) = (u : ℂ) ^ (-z) := by
      rw [Complex.cpow_def_of_ne_zero huC, Complex.ofReal_log hu0.le, mul_comm]
    have hsmul : (u⁻¹ : ℝ) • ((f4 (Real.log u) : ℂ) * Complex.exp (-z * (Real.log u : ℂ))) =
        (u : ℂ)⁻¹ * ((f4 (Real.log u) : ℂ) * (u : ℂ) ^ (-z)) := by
      rw [Complex.real_smul, hexp]; push_cast; rfl
    rw [hsmul]
    unfold f4
    rw [Real.exp_log hu0, Real.exp_neg, Real.exp_log hu0]
    have hp1 : (u : ℂ) ^ (-z - 1) = (u : ℂ)⁻¹ * (u : ℂ) ^ (-z) := by
      rw [Complex.cpow_sub _ _ huC, Complex.cpow_one]; ring
    have hp2 : (u : ℂ) ^ (-s - 1) = (u : ℂ)⁻¹ * (u : ℂ)⁻¹ * (u : ℂ) ^ (-z) := by
      have : -s - 1 = (-z - 1) - 1 := by simp [s]; ring
      rw [this, Complex.cpow_sub _ _ huC, Complex.cpow_one, hp1]; ring
    rw [hp1, hp2]; push_cast; ring
  -- Step 2: Integrability of the two terms on Ioi 1
  have hint1 : IntegrableOn (fun u : ℝ => (psi1 u : ℂ) * (u : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
    refine Integrable.mono'
      ((integrableOn_Ioi_rpow_of_lt (show -s.re < -1 by linarith) zero_lt_one).const_mul (Real.log 4 + 4))
      ((Complex.measurable_ofReal.comp measurable_psi1).mul
        (Complex.measurable_ofReal.pow_const (-s - 1))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (psi1_nonneg u),
      Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    calc psi1 u * u ^ (-s.re - 1)
      _ ≤ ((Real.log 4 + 4) * u) * u ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (psi1_le u hu0.le) (Real.rpow_nonneg hu0.le _)
      _ = (Real.log 4 + 4) * (u ^ (1 : ℝ) * u ^ (-s.re - 1)) := by rw [Real.rpow_one]; ring
      _ = (Real.log 4 + 4) * u ^ (-s.re) := by
          rw [← Real.rpow_add hu0]; congr 2; ring
  have hint2 : IntegrableOn (fun u : ℝ => (1 / 2 : ℂ) * (u : ℂ) ^ (-z - 1)) (Ioi (1 : ℝ)) := by
    refine Integrable.const_mul ?_ (1 / 2 : ℂ)
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (show -z.re - 1 < -1 by linarith) zero_lt_one)
      (Complex.measurable_ofReal.pow_const (-z - 1)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hu)]; simp
  rw [hchg, integral_sub hint1 hint2, integral_const_mul, integral_cpow_Ioi hz]
  -- Step 3: Abel summation relates ∫_{Ioi 1} psi1(u) u^{-s-1} du to LSeries / s
  have habel : ∫ u in Ioi (1 : ℝ), (psi1 u : ℂ) * (u : ℂ) ^ (-s - 1) =
      LSeries (fun n => (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) n : ℂ)) s / s := by
    let c : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) n : ℂ)
    have hc0 : c 0 = 0 := by simp [c]
    have hsum_eq : ∀ x : ℝ, ∑ k ∈ Icc 0 ⌊x⌋₊, c k = (psi1 x : ℂ) := fun x => by
      unfold psi1; push_cast
      rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]; simp [c]
    have hf_diff : ∀ t ∈ Ici (1 : ℝ), DifferentiableAt ℝ (fun u : ℝ => (u : ℂ) ^ (-s)) t := fun t ht =>
      (hasDerivAt_cpow_neg s (zero_lt_one.trans_le ht)).differentiableAt
    have hf_deriv : ∀ t ∈ Ici (1 : ℝ), deriv (fun u : ℝ => (u : ℂ) ^ (-s)) t = (-s) * (t : ℂ) ^ (-s - 1) :=
      fun t ht => (hasDerivAt_cpow_neg s (zero_lt_one.trans_le ht)).deriv
    have hf_cont : ContinuousOn (deriv (fun u : ℝ => (u : ℂ) ^ (-s))) (Ici (1 : ℝ)) := by
      have hc1 : ContinuousOn (fun u : ℝ => (-s) * (u : ℂ) ^ (-s - 1)) (Ici (1 : ℝ)) := by
        refine continuousOn_const.mul ?_
        have hce : ContinuousOn (fun u : ℝ => Complex.exp ((Real.log u : ℂ) * (-s - 1))) (Ici (1 : ℝ)) :=
          ContinuousOn.cexp ((Complex.continuous_ofReal.comp_continuousOn
            (Real.continuousOn_log.mono fun u hu => (zero_lt_one.trans_le hu).ne')).mul continuousOn_const)
        refine hce.congr fun u hu => ?_
        have hu0 : 0 < u := zero_lt_one.trans_le hu
        have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
        dsimp only
        rw [Complex.cpow_def_of_ne_zero huC, ← Complex.ofReal_log hu0.le]
      exact hc1.congr fun t ht => hf_deriv t ht
    have h_lim : Tendsto (fun n : ℕ => ((n : ℝ) : ℂ) ^ (-s) * ∑ k ∈ Icc 0 n, c k) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hup : Tendsto (fun n : ℕ => (Real.log 4 + 4) * (n : ℝ) ^ (1 - s.re)) atTop (𝓝 0) := by
        have h1 := (tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).comp tendsto_natCast_atTop_atTop
        simpa [show -(s.re - 1) = 1 - s.re by ring] using h1.const_mul (Real.log 4 + 4)
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hup
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hsum_n : ∑ k ∈ Icc 0 n, c k = (psi1 n : ℂ) := by
        simpa [Nat.floor_natCast] using hsum_eq n
      rw [hsum_n, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.norm_real,
        Real.norm_of_nonneg (psi1_nonneg n)]
      have hre : (-s).re = -s.re := by simp
      rw [hre]
      calc (n : ℝ) ^ (-s.re) * psi1 n
        _ ≤ (n : ℝ) ^ (-s.re) * ((Real.log 4 + 4) * n) :=
            mul_le_mul_of_nonneg_left (psi1_le n hn0.le) (Real.rpow_nonneg hn0.le _)
        _ = (Real.log 4 + 4) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-s.re)) := by rw [Real.rpow_one]; ring
        _ = (Real.log 4 + 4) * (n : ℝ) ^ (1 - s.re) := by rw [← Real.rpow_add hn0]; congr 2
    have hg_dom : (fun t : ℝ => deriv (fun u : ℝ => (u : ℂ) ^ (-s)) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
        =O[atTop] (fun t : ℝ => t ^ (-s.re)) := by
      refine Asymptotics.IsBigO.of_bound (‖-s‖ * (Real.log 4 + 4)) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := zero_lt_one.trans_le ht
      rw [hf_deriv t ht, hsum_eq t, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
        Complex.norm_real, Real.norm_of_nonneg (psi1_nonneg t),
        Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
      have hre : (-s - 1).re = -s.re - 1 := by simp
      rw [hre]
      calc ‖-s‖ * t ^ (-s.re - 1) * psi1 t
        _ ≤ ‖-s‖ * t ^ (-s.re - 1) * ((Real.log 4 + 4) * t) :=
            mul_le_mul_of_nonneg_left (psi1_le t ht0.le) (by positivity)
        _ = ‖-s‖ * (Real.log 4 + 4) * (t ^ (1 : ℝ) * t ^ (-s.re - 1)) := by rw [Real.rpow_one]; ring
        _ = ‖-s‖ * (Real.log 4 + 4) * t ^ (-s.re) := by rw [← Real.rpow_add ht0]; congr 2; ring
    have hg_int : IntegrableAtFilter (fun t : ℝ => t ^ (-s.re)) atTop :=
      ⟨Ioi (1 : ℝ), Ioi_mem_atTop 1, integrableOn_Ioi_rpow_of_lt (show -s.re < -1 by linarith) zero_lt_one⟩
    have ht1 := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ c hc0 hf_diff
      (hf_cont.locallyIntegrableOn measurableSet_Ici) h_lim hg_dom hg_int
    have hLsum : LSeriesSummable c s := LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one (1 : ZMod 4)).trans_lt (by exact_mod_cast hs))
    have ht2 : Tendsto (fun n : ℕ => ∑ k ∈ Icc 0 n, ((k : ℝ) : ℂ) ^ (-s) * c k) atTop (𝓝 (LSeries c s)) := by
      have hhas := hLsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      refine hhas.congr fun n => ?_
      change ∑ k ∈ Finset.range (n + 1), LSeries.term c s k = ∑ k ∈ Icc 0 n, ((k : ℝ) : ℂ) ^ (-s) * c k
      rw [Nat.range_succ_eq_Icc_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases eq_or_ne k 0 with rfl | hk
      · simp [LSeries.term_zero, hc0]
      · rw [LSeries.term_of_ne_zero hk, Complex.cpow_neg, div_eq_inv_mul]; push_cast; rfl
    have heq := tendsto_nhds_unique ht2 ht1
    have hint_eq : ∫ t in Ioi (1 : ℝ), deriv (fun u : ℝ => (u : ℂ) ^ (-s)) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
        (-s) * ∫ u in Ioi (1 : ℝ), (psi1 u : ℂ) * (u : ℂ) ^ (-s - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      rw [hf_deriv u (Ioi_subset_Ici_self hu), hsum_eq u]; ring
    rw [hint_eq] at heq
    rw [eq_div_iff hs0]
    linear_combination -heq
  rw [habel]
  have haux := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux (q := 4) (a := (1 : ZMod 4))
    isUnit_one hs
  have hphi : ((4 : ℕ).totient : ℂ) = 2 := by exact_mod_cast (by decide : (4 : ℕ).totient = 2)
  have hLs : LSeries (fun n => (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) n : ℂ)) s =
      ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod 4) s + (1 / 2 : ℂ) / z := by
    have : s - 1 = z := by simp [s]
    dsimp only at haux
    rw [hphi, this, ← one_div] at haux
    linear_combination -haux
  rw [hLs]
  unfold G4
  have hz0 : z ≠ 0 := fun h => by subst h; simp at hz
  change (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod 4) s + 1 / 2 / z) / s -
      1 / 2 * (1 / z) =
    (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod 4) s - 1 / 2) / s
  have : s = z + 1 := rfl
  field_simp
  rw [this]; ring

-- Part 4: Deduce psi1(N)/N → 1/2 and Psig(gI A_set, N)/N → 1/2
private lemma psi1_tendsto_half : Tendsto (fun x : ℝ => psi1 x / x) atTop (𝓝 (1 / 2)) := by
  have hf4_meas : Measurable f4 := by
    unfold f4
    exact ((measurable_psi1.comp Real.continuous_exp.measurable).mul
      (Real.continuous_exp.measurable.comp measurable_neg)).sub measurable_const
  have hf4_bd : ∀ t : ℝ, 0 ≤ t → |f4 t| ≤ Real.log 4 + 5 := by
    intro t _
    unfold f4
    have h1 : 0 ≤ psi1 (Real.exp t) * Real.exp (-t) :=
      mul_nonneg (psi1_nonneg _) (Real.exp_nonneg _)
    have h2 : psi1 (Real.exp t) * Real.exp (-t) ≤ Real.log 4 + 4 := by
      have hp := psi1_le (Real.exp t) (Real.exp_nonneg t)
      have hexp : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      calc psi1 (Real.exp t) * Real.exp (-t)
        _ ≤ (Real.log 4 + 4) * Real.exp t * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
        _ = Real.log 4 + 4 := by rw [mul_assoc, hexp, mul_one]
    rw [abs_le]; constructor <;> linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hnewman := newman_tauberian hf4_meas hf4_bd isOpen_U4 halfPlane_sub_U4 differentiableOn_G4
    (fun z hz => (laplace_f4_eq hz).symm)
  -- Take real parts: I(T) = ∫ t in 0..T, f4 t → (G4 0).re
  let I : ℝ → ℝ := fun T => ∫ t in (0 : ℝ)..T, f4 t
  have hI_lim : Tendsto I atTop (𝓝 (G4 0).re) := by
    have h1 := (Complex.continuous_re.tendsto (G4 0)).comp hnewman
    refine h1.congr fun T => ?_
    change (gT f4 T 0).re = I T
    unfold gT I
    simp only [neg_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  have hf4_int : ∀ a b : ℝ, IntervalIntegrable f4 volume a b := fun a b => by
    have hbd : ∀ t, |f4 t| ≤ Real.log 4 + 5 := fun t => by
      unfold f4
      have h1 : 0 ≤ psi1 (Real.exp t) * Real.exp (-t) := mul_nonneg (psi1_nonneg _) (Real.exp_nonneg _)
      have h2 : psi1 (Real.exp t) * Real.exp (-t) ≤ Real.log 4 + 4 := by
        have hp := psi1_le (Real.exp t) (Real.exp_nonneg t)
        have hexp : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
        calc psi1 (Real.exp t) * Real.exp (-t)
          _ ≤ (Real.log 4 + 4) * Real.exp t * Real.exp (-t) :=
              mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
          _ = Real.log 4 + 4 := by rw [mul_assoc, hexp, mul_one]
      rw [abs_le]; constructor <;> linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    rw [intervalIntegrable_iff]
    refine Integrable.mono' (integrableOn_const (C := Real.log 4 + 5) (hs := measure_Ioc_lt_top.ne))
      hf4_meas.aestronglyMeasurable ?_
    filter_upwards with t; rw [Real.norm_eq_abs]; exact hbd t
  -- Now Zagier's monotonicity step
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min (ε / 2) (1 / 4)
  have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη_le : η ≤ 1 / 4 := min_le_right _ _
  have hη_lt : η < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  -- For large T, |I(T + η) - I(T)| < η² / 4 and |I(T) - I(T - η)| < η² / 4
  have hdiff_plus : Tendsto (fun T : ℝ => I (T + η) - I T) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => I (T + η)) atTop (𝓝 (G4 0).re) :=
      hI_lim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := η)))
    simpa using h1.sub hI_lim
  have hdiff_minus : Tendsto (fun T : ℝ => I T - I (T - η)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => I (T + (-η))) atTop (𝓝 (G4 0).re) :=
      hI_lim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -η)))
    simpa [sub_eq_add_neg] using hI_lim.sub h1
  obtain ⟨T1, hT1⟩ := Filter.eventually_atTop.1
    (hdiff_plus.eventually (Metric.ball_mem_nhds 0 (show 0 < η ^ 2 / 4 by positivity)))
  obtain ⟨T2, hT2⟩ := Filter.eventually_atTop.1
    (hdiff_minus.eventually (Metric.ball_mem_nhds 0 (show 0 < η ^ 2 / 4 by positivity)))
  refine ⟨Real.exp (max (max T1 T2) 1), fun x hx => ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set T : ℝ := Real.log x
  have hT_ge : max (max T1 T2) 1 ≤ T := by
    rw [← Real.log_exp (max (max T1 T2) 1)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hT1' : |I (T + η) - I T| < η ^ 2 / 4 := by
    simpa [Real.dist_eq] using hT1 T ((le_max_left _ _).trans ((le_max_left _ _).trans hT_ge))
  have hT2' : |I T - I (T - η)| < η ^ 2 / 4 := by
    simpa [Real.dist_eq] using hT2 T ((le_max_right _ _).trans ((le_max_left _ _).trans hT_ge))
  have h_upper : psi1 x / x < 1 / 2 + η := by
    by_contra hcontra; push Not at hcontra
    have hge : ∀ t ∈ Icc T (T + η), (1 / 2 + η) * Real.exp (T - t) - 1 / 2 ≤ f4 t := by
      intro t ht
      unfold f4
      have hpsi_ge : psi1 x ≤ psi1 (Real.exp t) := by
        rw [← Real.exp_log hxpos]; exact psi1_mono (Real.exp_le_exp.2 ht.1)
      have hx_mul : (1 / 2 + η) * x ≤ psi1 x := (le_div_iff₀ hxpos).1 hcontra
      have h1 : (1 / 2 + η) * Real.exp T ≤ psi1 (Real.exp t) := by
        rw [Real.exp_log hxpos]; exact hx_mul.trans hpsi_ge
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-t))
      rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg] at h2
      linarith
    have hint_lo : ∫ t in T..(T + η), ((1 / 2 + η) * Real.exp (T - t) - 1 / 2) ≤
        ∫ t in T..(T + η), f4 t := by
      refine intervalIntegral.integral_mono_on (by linarith) ?_ (hf4_int T (T + η)) hge
      exact (((Real.continuous_exp.comp (continuous_const.sub continuous_id)).const_mul _).sub
        continuous_const).intervalIntegrable _ _
    have hint_eq : ∫ t in T..(T + η), f4 t = I (T + η) - I T := by
      unfold I
      have := intervalIntegral.integral_add_adjacent_intervals (hf4_int 0 T) (hf4_int T (T + η))
      linarith
    have heval : ∫ t in T..(T + η), ((1 / 2 + η) * Real.exp (T - t) - 1 / 2) =
        (1 / 2 + η) * (1 - Real.exp (-η)) - η / 2 := by
      have hd : ∀ t ∈ uIcc T (T + η),
          HasDerivAt (fun u : ℝ => -(1 / 2 + η) * Real.exp (T - u) - u / 2)
            ((1 / 2 + η) * Real.exp (T - t) - 1 / 2) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ => T - u) (-1) t := (hasDerivAt_id t).const_sub T
        have h2 : HasDerivAt (fun u : ℝ => -(1 / 2 + η) * Real.exp (T - u))
            ((1 / 2 + η) * Real.exp (T - t)) t :=
          (h1.exp.const_mul (-(1 / 2 + η))).congr_deriv (by ring)
        have h3 : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) t := by
          simpa using (hasDerivAt_id t).div_const 2
        exact h2.sub h3
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((((Real.continuous_exp.comp (continuous_const.sub continuous_id)).const_mul _).sub
          continuous_const).intervalIntegrable _ _)]
      have : T - (T + η) = -η := by ring
      rw [this, sub_self, Real.exp_zero]; ring
    have hexp_ge : 1 + η + η ^ 2 / 2 ≤ Real.exp η := by
      have := Real.sum_le_exp_of_nonneg hη.le 3
      simpa [Finset.sum_range_succ, Nat.factorial] using this
    have hexp_neg : Real.exp (-η) ≤ 1 / (1 + η + η ^ 2 / 2) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) hexp_ge
    have h1_sub : η - η ^ 2 ≤ 1 - Real.exp (-η) := by
      have hpos : 0 < 1 + η + η ^ 2 / 2 := by positivity
      have : 1 - 1 / (1 + η + η ^ 2 / 2) = (η + η ^ 2 / 2) / (1 + η + η ^ 2 / 2) := by field_simp; ring
      have hge1 : η - η ^ 2 ≤ (η + η ^ 2 / 2) / (1 + η + η ^ 2 / 2) := by
        rw [le_div_iff₀ hpos]; nlinarith
      linarith
    have hpos_val : η ^ 2 / 4 ≤ (1 / 2 + η) * (1 - Real.exp (-η)) - η / 2 := by
      nlinarith
    rw [heval, hint_eq] at hint_lo
    linarith [le_abs_self (I (T + η) - I T)]
  have h_lower : 1 / 2 - η < psi1 x / x := by
    by_contra hcontra; push Not at hcontra
    have hle : ∀ t ∈ Icc (T - η) T, f4 t ≤ (1 / 2 - η) * Real.exp (T - t) - 1 / 2 := by
      intro t ht
      unfold f4
      have hpsi_le : psi1 (Real.exp t) ≤ psi1 x := by
        rw [← Real.exp_log hxpos]; exact psi1_mono (Real.exp_le_exp.2 ht.2)
      have hx_mul : psi1 x ≤ (1 / 2 - η) * x := (div_le_iff₀ hxpos).1 hcontra
      have h1 : psi1 (Real.exp t) ≤ (1 / 2 - η) * Real.exp T := by
        rw [Real.exp_log hxpos]; exact hpsi_le.trans hx_mul
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-t))
      rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg] at h2
      linarith
    have hint_hi : ∫ t in (T - η)..T, f4 t ≤
        ∫ t in (T - η)..T, ((1 / 2 - η) * Real.exp (T - t) - 1 / 2) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hf4_int (T - η) T) ?_ hle
      exact (((Real.continuous_exp.comp (continuous_const.sub continuous_id)).const_mul _).sub
        continuous_const).intervalIntegrable _ _
    have hint_eq : ∫ t in (T - η)..T, f4 t = I T - I (T - η) := by
      unfold I
      have := intervalIntegral.integral_add_adjacent_intervals (hf4_int 0 (T - η)) (hf4_int (T - η) T)
      linarith
    have heval : ∫ t in (T - η)..T, ((1 / 2 - η) * Real.exp (T - t) - 1 / 2) =
        (1 / 2 - η) * (Real.exp η - 1) - η / 2 := by
      have hd : ∀ t ∈ uIcc (T - η) T,
          HasDerivAt (fun u : ℝ => -(1 / 2 - η) * Real.exp (T - u) - u / 2)
            ((1 / 2 - η) * Real.exp (T - t) - 1 / 2) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ => T - u) (-1) t := (hasDerivAt_id t).const_sub T
        have h2 : HasDerivAt (fun u : ℝ => -(1 / 2 - η) * Real.exp (T - u))
            ((1 / 2 - η) * Real.exp (T - t)) t :=
          (h1.exp.const_mul (-(1 / 2 - η))).congr_deriv (by ring)
        have h3 : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) t := by
          simpa using (hasDerivAt_id t).div_const 2
        exact h2.sub h3
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((((Real.continuous_exp.comp (continuous_const.sub continuous_id)).const_mul _).sub
          continuous_const).intervalIntegrable _ _)]
      have : T - (T - η) = η := by ring
      rw [this, sub_self, Real.exp_zero]; ring
    have hexp_le : Real.exp η ≤ 1 / (1 - η) := by
      have h1 := Real.add_one_le_exp (-η)
      rw [Real.exp_neg] at h1
      rw [le_div_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg η)
      rw [mul_inv_cancel₀ (Real.exp_pos η).ne'] at this
      linarith
    have hsub_le : Real.exp η - 1 ≤ η + (4 / 3) * η ^ 2 := by
      have h1 : 1 / (1 - η) - 1 ≤ η + (4 / 3) * η ^ 2 := by
        rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hneg_val : (1 / 2 - η) * (Real.exp η - 1) - η / 2 ≤ -(η ^ 2 / 4) := by
      nlinarith
    rw [heval, hint_eq] at hint_hi
    linarith [neg_abs_le (I T - I (T - η))]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith


lemma Q1_A4 : Tendsto (fun N : ℕ => Psig (gI A4) N / N) atTop (𝓝 (1 / 2)) := by
  classical
  have hpsi1 : Tendsto (fun N : ℕ => psi1 N / N) atTop (𝓝 (1 / 2)) :=
    psi1_tendsto_half.comp tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun N : ℕ => (Psig (gI A4) N - psi1 N) / N) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
    set K : ℝ := max C 0
    have hK : 0 ≤ K := le_max_right _ _
    have hup : Tendsto (fun N : ℕ => (Real.log 2 + K * Real.sqrt N) / N) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => Real.log 2 / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)
      have h2 : Tendsto (fun N : ℕ => K / Real.sqrt N) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h3 := h1.add h2; rw [add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNp : (0 : ℝ) < N := by exact_mod_cast hN
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNp.le
      have hsp : 0 < Real.sqrt N := Real.sqrt_pos.2 hNp
      rw [add_div]; congr 1
      rw [div_eq_div_iff hsp.ne' hNp.ne']; linear_combination -K * hsq
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hup
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hNp]
    refine div_le_div_of_nonneg_right ?_ hNp.le
    have hsub : |Psig (gI A4) N - psi1 N| ≤ Real.log 2 + (Chebyshev.psi N - Chebyshev.theta N) := by
      unfold Psig psi1
      rw [Nat.floor_natCast, ← Finset.sum_sub_distrib]
      calc |∑ n ∈ Ioc 0 N, (gI A4 n * Λ n - ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) n)|
        _ ≤ ∑ n ∈ Ioc 0 N, |gI A4 n * Λ n - ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Ioc 0 N, ((if n = 2 then Real.log 2 else 0) + (if n.Prime then 0 else Λ n)) := by
            refine Finset.sum_le_sum fun n _ => ?_
            by_cases hp : n.Prime
            · by_cases h2 : n = 2
              · subst h2
                have hg2 : gI A4 2 = 1 := by
                  rw [gI_prime Nat.prime_two]; simp [aI, (prime_mem_A4_iff Nat.prime_two).2 (by decide)]
                have hr2 : ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) 2 = 0 := by
                  simp [ArithmeticFunction.vonMangoldt.residueClass]; decide
                rw [hg2, hr2, if_pos rfl, if_pos Nat.prime_two, vonMangoldt_apply_prime Nat.prime_two]
                simp [abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
              · have hodd : n % 2 = 1 := by
                  rcases hp.eq_two_or_odd with rfl | hodd
                  · exact absurd rfl h2
                  · exact hodd
                have heq : gI A4 n * Λ n = ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) n := by
                  rw [gI_prime hp]; simp only [aI, hp.ne_zero, ne_eq, not_false_eq_true, true_and]
                  have hiff := prime_mem_A4_iff hp
                  have hmod : n % 4 = 1 ∨ n % 4 = 3 := by omega
                  rcases hmod with h1 | h3
                  · have hz : (n : ZMod 4) = 1 := by rw [← ZMod.natCast_mod n 4, h1]; rfl
                    rw [if_pos (hiff.2 (by omega)), one_mul]
                    simp [ArithmeticFunction.vonMangoldt.residueClass, hz]
                  · have hz : (n : ZMod 4) ≠ 1 := by rw [← ZMod.natCast_mod n 4, h3]; decide
                    rw [if_neg (by intro hm; exact hiff.1 hm h3), zero_mul]
                    simp [ArithmeticFunction.vonMangoldt.residueClass, hz]
                rw [heq, sub_self, abs_zero, if_neg h2, if_pos hp]; norm_num
            · rw [if_neg (by rintro rfl; exact hp Nat.prime_two), if_neg hp, zero_add]
              have h1 : 0 ≤ gI A4 n * Λ n := mul_nonneg (gI_nonneg n) vonMangoldt_nonneg
              have h2 : gI A4 n * Λ n ≤ Λ n := mul_le_of_le_one_left vonMangoldt_nonneg (gI_le_one n)
              have h3 : 0 ≤ ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) n :=
                ArithmeticFunction.vonMangoldt.residueClass_nonneg _ n
              have h4 : ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) n ≤ Λ n :=
                ArithmeticFunction.vonMangoldt.residueClass_le _ n
              rw [abs_le]; constructor <;> linarith
        _ = (∑ n ∈ Ioc 0 N, if n = 2 then Real.log 2 else 0) +
            ∑ n ∈ Ioc 0 N, (if n.Prime then 0 else Λ n) := Finset.sum_add_distrib
        _ ≤ Real.log 2 + (Chebyshev.psi N - Chebyshev.theta N) := by
            gcongr
            · rw [Finset.sum_ite_eq']
              split_ifs
              · exact le_rfl
              · exact Real.log_nonneg (by norm_num)
            · rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
              refine le_of_eq (Finset.sum_congr rfl fun n _ => ?_)
              split_ifs <;> rfl
    have hsqrt : Chebyshev.psi N - Chebyshev.theta N ≤ K * Real.sqrt N :=
      (hC N).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    linarith
  have hsum := hpsi1.add hdiff
  rw [add_zero] at hsum
  refine hsum.congr fun N => ?_
  rw [← add_div, add_sub_cancel]
end Q1Part

section Final

lemma ncard_count_eq (A:Set ℕ) (x:ℕ) :
  (({n:ℕ | 0 < n ∧ n ≤ x ∧ n∈A}.ncard:ℕ):ℝ)=∑ n∈Ioc 0 x,aI A n:=by
 classical
 have hset:{n:ℕ | 0 < n ∧ n ≤ x ∧ n∈A} = ↑((Ioc 0 x).filter (fun n=>n∈A)):=by
  ext n;simp only [Set.mem_ofPred_eq,coe_filter,mem_Ioc]
  tauto
 rw [hset,Set.ncard_coe_finset,Finset.card_filter];push_cast;apply Finset.sum_congr rfl;intro n hn;simp only [mem_Ioc] at hn;simp only [aI];split_ifs <;> simp_all <;> omega

lemma mean_value_A4 :
    ∃ c : ℝ, 0 < c ∧ (fun x : ℕ => ({n : ℕ | 0 < n ∧ n ≤ x ∧ n ∈ A4}.ncard : ℝ)) ~[atTop]
      (fun x : ℕ => c * (x : ℝ) / Real.sqrt (Real.log (x : ℝ))) := by
  have h1 : 1 ∈ A4 := by simp [A4]
  have hA : ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → (m * n ∈ A4 ↔ m ∈ A4 ∧ n ∈ A4) := by
    intro m n hm hn hmn
    have hloc (p : ℕ) (hp : p.Prime) :=
      OMA.R_Erdos323_erdos_323_variants_k_eq_2_R1.even_factorization_mul_iff hm hn hmn hp
    exact ⟨fun h => ⟨fun p hp hm4 => ((hloc p hp).mp (h p hp hm4)).1,
        fun p hp hm4 => ((hloc p hp).mp (h p hp hm4)).2⟩,
      fun ⟨hmA, hnA⟩ p hp hm4 => (hloc p hp).mpr ⟨hmA p hp hm4, hnA p hp hm4⟩⟩
  obtain ⟨C, hC⟩ := Q2_A4
  obtain ⟨lam, hlam, hL⟩ := L_asymp (g := gI A4) gI_mul gI_nonneg gI_one (by norm_num : (0 : ℝ) < 1 / 2) hC
  have hG := G_asymp (g := gI A4) gI_mul gI_nonneg gI_le_one (by norm_num : (0 : ℝ) < 1 / 2) hlam Q1_A4 hL
  have hG' : Tendsto (fun N : ℕ => Gs (gI A4) N / Dn N) atTop (𝓝 (1 / 2 * lam)) := by
    refine hG.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hl := Real.log_pos (by exact_mod_cast (by omega : 1 < N) : (1 : ℝ) < N)
    unfold Dn
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hl.le, ← Real.sqrt_eq_rpow]
    field_simp
  obtain ⟨c, hc, hcount⟩ := mean_value_set h1 hA (by positivity) hG'
  refine ⟨c, hc, Asymptotics.isEquivalent_of_tendsto_one ?_⟩
  have := hcount.div_const c; rw [div_self hc.ne'] at this; refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  simp only [Pi.div_apply]; rw [ncard_count_eq]
  have hl := Real.log_pos (by exact_mod_cast (by omega : 1 < N) : (1 : ℝ) < N)
  have := Real.sqrt_pos.2 hl
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold Dn; field_simp
end Final
end MV
end H1Part

theorem OMA.solution : type_of% @Erdos323.erdos_323.variants.k_eq_2 := by
  obtain ⟨c, hc, hcount⟩ := MV.mean_value_A4
  refine ⟨c, hc, (hcount.add_isLittleO (OMA.R_Erdos323_erdos_323_variants_k_eq_2_R1.one_isLittleO_scale hc)).congr_left ?_⟩
  exact Filter.Eventually.of_forall fun x => by
    change ({n : ℕ | 0 < n ∧ n ≤ x ∧ n ∈ MV.A4}.ncard : ℝ) + 1 = Erdos323.f 2 2 x
    simp only [OMA.R_Erdos323_erdos_323_variants_k_eq_2_R1.count_insert_zero, Nat.cast_add,
      Nat.cast_one, MV.A4, Set.mem_ofPred_eq]

