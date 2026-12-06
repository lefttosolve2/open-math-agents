import OMAReductions.R_oeis_a065026_R2_H1_R1

-- uses note #581644

/-! Distinct source indices bound the normalized product error by a geometric sum.
The 105-bit grid, its logarithms, the finite prefix and every interval comparison
are all checked by the kernel. The partition uses the number of seed factors. -/
-- uses note #503114
-- uses note #512874
-- uses note #519107
-- uses note #580742
/-! The state recurrence and Binet representation are due to @wtho704.
The sharp error estimate and its uniform summation over distinct indices are proved below. -/



namespace Barker065026
open OMA.S_oeis_a065026 OMA.R_oeis_a065026_R2 Finset

def seed : List ℕ := [1,2,4,9,17,25,59,67,176,226,578,628,1340,1876,4472,5728]

def state : ℕ → ℕ × ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (15208,3752,1256)
    (fun _ z => let x := z.1-z.2.2; (z.1+x+(x+z.2.1),z.1-z.2.1,z.2.1))

def s (k : ℕ) := (state k).1
def u (k : ℕ) := (state k).2.1
def v (k : ℕ) := (state k).2.2
def x (k : ℕ) := s k-v k
def y (k : ℕ) := x k+u k

def prefixSet : ℕ → Finset ℕ
  | 0 => seed.toFinset
  | k+1 => insert (y k) (insert (x k) (prefixSet k))

def b (n : ℕ) : ℕ :=
  if n<17 then (0::seed).getD n 0 else
    if (n-17)%2=0 then x ((n-17)/2) else y ((n-17)/2)

theorem bx (k : ℕ) : b (17+2*k)=x k := by simp [b,show ¬17+2*k<17 by omega]
theorem byval (k : ℕ) : b (18+2*k)=y k := by
  have nd : ¬18+2*k<17 := by omega
  have idx : (18+2*k-17)/2=k := by omega
  have mod : ¬(18+2*k-17)%2=0 := by omega
  simp [b,nd,idx,mod]

theorem bound (k) : 0<v k ∧ 2*v k<u k ∧ 3*u k<s k :=
  (envelope s u v prefixSet rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) k).1

theorem b_step (n : ℕ) (hn : 17 ≤ n) :
    (b (n+6):ℤ)+2*(b n:ℤ)=2*(b (n+4):ℤ)+4*(b (n+2):ℤ) := by
  let k := (n-17)/2
  have r := two_recurrences s u v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) bound k
  change x (k+3)+2*x k=2*x (k+2)+4*x (k+1) ∧ y (k+3)+2*y k=2*y (k+2)+4*y (k+1) at r
  rcases (show n=17+2*k ∨ n=18+2*k by dsimp [k]; omega) with h|h
  · rw [h,show 17+2*k+6=17+2*(k+3) by omega,show 17+2*k+4=17+2*(k+2) by omega,
      show 17+2*k+2=17+2*(k+1) by omega,bx,bx,bx,bx]; exact_mod_cast r.1
  · rw [h,show 18+2*k+6=18+2*(k+3) by omega,show 18+2*k+4=18+2*(k+2) by omega,
      show 18+2*k+2=18+2*(k+1) by omega,byval,byval,byval,byval]; exact_mod_cast r.2

theorem strict_b : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : n<17
  · exact (by decide : ∀ i : Fin 17, b i.val < b (i.val+1)) ⟨n,hn⟩
  let k := (n-17)/2
  have q := bound k
  rcases (show n=17+2*k ∨ n=18+2*k by dsimp [k]; omega) with h|h
  · rw [h,show 17+2*k+1=18+2*k by omega,bx,byval]; dsimp only [y]; omega
  · rw [h,show 18+2*k+1=17+2*(k+1) by omega,byval,bx]
    change s k-v k+u k < s k+(s k-v k)+(s k-v k+u k)-u k
    omega

theorem no_middle {z : ℕ} {i : ℕ} (lo : b i<z) (hi : z<b (i+1)) (n : ℕ) : b n≠z := by
  rcases Nat.lt_or_ge i n with h|h
  · have d := strict_b.monotone (show i+1 ≤ n by omega); omega
  · have d := strict_b.monotone h; omega

end Barker065026

namespace Barker065026
open Polynomial Set
def poly {K : Type*} [Ring K] (z : K) := z^3-2*z^2-4*z+2

def numer {K : Type*} [Ring K] (z : K) := 53932*z^2+57968*z-35792

def unitAt {K : Type*} [Ring K] (z : K) := z^2-3*z+1

theorem three_roots : ∃ L M N : ℝ, (3 < L ∧ L < 31/10) ∧ (-8/5 < M ∧ M < -3/2) ∧
    (2/5 < N ∧ N < 9/20) ∧ poly L=0 ∧ poly M=0 ∧ poly N=0 := by
  have c : Continuous (poly : ℝ → ℝ) := by unfold poly; fun_prop
  obtain ⟨L,sL,hL⟩ := intermediate_value_Ioo (by norm_num : (3:ℝ) ≤ 31/10) c.continuousOn
    (show (0:ℝ) ∈ Ioo (poly 3) (poly (31/10)) by constructor <;> norm_num [poly])
  obtain ⟨M,sM,hM⟩ := intermediate_value_Ioo (by norm_num : (-8/5:ℝ) ≤ -3/2) c.continuousOn
    (show (0:ℝ) ∈ Ioo (poly (-8/5)) (poly (-3/2)) by constructor <;> norm_num [poly])
  obtain ⟨N,sN,hN⟩ := intermediate_value_Ioo' (by norm_num : (2/5:ℝ) ≤ 9/20) c.continuousOn
    (show (0:ℝ) ∈ Ioo (poly (9/20)) (poly (2/5)) by constructor <;> norm_num [poly])
  exact ⟨L,M,N,sL,sM,sN,hL,hM,hN⟩

end Barker065026


namespace Barker065026
open Filter Topology

structure Roots where
  L : ℝ
  M : ℝ
  N : ℝ
  large : 3<L ∧ L<31/10
  negative : -8/5<M ∧ M< -3/2
  small : 2/5<N ∧ N<9/20
  rootL : poly L=0
  rootM : poly M=0
  rootN : poly N=0

noncomputable def roots : Roots :=
  let L := Classical.choose three_roots
  let M := Classical.choose (Classical.choose_spec three_roots)
  let h := Classical.choose_spec (Classical.choose_spec three_roots)
  let hh := Classical.choose_spec h
  ⟨L,M,Classical.choose h,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩

def traceP (L M N : ℝ) (k : ℕ) := L^k+M^k+N^k

theorem trace_initial (g : Roots) : traceP g.L g.M g.N 1=2 ∧ traceP g.L g.M g.N 2=12 := by
  obtain ⟨L,M,N,la,ne,sm,hl,hm,hn⟩ := g
  dsimp only [poly] at hl hm hn
  have divided (a b : ℝ) (h : a≠b) (ha : a^3-2*a^2-4*a+2=0) (hb : b^3-2*b^2-4*b+2=0) :
      a^2+a*b+b^2-2*a-2*b-4=0 := by
    apply (mul_eq_zero.mp (show (a-b)*(a^2+a*b+b^2-2*a-2*b-4)=0 by linear_combination ha-hb)).resolve_left
    exact sub_ne_zero.mpr h
  have d1 := divided L M (by linarith) hl hm
  have d2 := divided L N (by linarith) hl hn
  have sum : L+M+N-2=0 :=
    (mul_eq_zero.mp (show (M-N)*(L+M+N-2)=0 by linear_combination d1-d2)).resolve_left (by linarith)
  constructor
  · simpa [traceP] using (show L+M+N=2 by linarith)
  · change L^2+M^2+N^2=12
    linear_combination 2*d1+(N-L-M+2)*sum

theorem power_law (a : ℝ) (h : poly a=0) (k : ℕ) : a^(k+3)+2*a^k=2*a^(k+2)+4*a^(k+1) := by
  simp only [pow_add]
  unfold poly at h
  linear_combination a^k*h

noncomputable def amp (e : Bool) (t : ℝ) : ℝ :=
  if e then (68036*t^2+73624*t-43864)/47 else numer t/47

theorem amp_factor (g : Roots) (e : Bool) :
    amp e g.L=(numer g.L/47)*(unitAt g.L)^e.toNat := by
  cases e <;> simp [amp,numer,unitAt]
  have h := g.rootL; unfold poly at h
  linear_combination -(53932*g.L+4036)/47*h

def value (e : Bool) (k : ℕ) : ℕ := if e then y k else x k

theorem value_law (e : Bool) (k : ℕ) :
    (value e (k+3):ℝ)+2*(value e k:ℝ)=2*(value e (k+2):ℝ)+4*(value e (k+1):ℝ) := by
  have h := OMA.R_oeis_a065026_R2.two_recurrences s u v (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) bound k
  change x (k+3)+2*x k=2*x (k+2)+4*x (k+1) ∧ y (k+3)+2*y k=2*y (k+2)+4*y (k+1) at h
  cases e
  · exact_mod_cast h.1
  · exact_mod_cast h.2

noncomputable def formula (g : Roots) (e : Bool) (k : ℕ) : ℝ :=
  amp e g.L*g.L^k+amp e g.M*g.M^k+amp e g.N*g.N^k

theorem formula_law (g : Roots) (e : Bool) (k : ℕ) :
    formula g e (k+3)+2*formula g e k=2*formula g e (k+2)+4*formula g e (k+1) := by
  unfold formula
  linear_combination amp e g.L*power_law _ g.rootL k+amp e g.M*power_law _ g.rootM k
    +amp e g.N*power_law _ g.rootN k

theorem formula_start (g : Roots) (e : Bool) (k : Fin 3) : formula g e k=(value e k:ℝ) := by
  let T := traceP g.L g.M g.N
  have h0 : T 0=3 := by simp [T,traceP]; norm_num
  obtain ⟨h1,h2⟩ := trace_initial g
  change T 1=2 at h1
  change T 2=12 at h2
  have law (j : ℕ) : T (j+3)+2*T j=2*T (j+2)+4*T (j+1) := by
    dsimp [T,traceP]
    linarith [power_law _ g.rootL j,power_law _ g.rootM j,power_law _ g.rootN j]
  have h3 : T 3=26 := by linarith [law 0]
  have h4 : T 4=96 := by linarith [law 1]
  dsimp only [T,traceP] at h0 h1 h2 h3 h4
  cases e <;> fin_cases k <;> norm_num [formula,amp,numer,value,x,y,u,v,s,state] <;>
    first | linear_combination (53932*h2+57968*h1-35792*h0)/47
          | linear_combination (53932*h3+57968*h2-35792*h1)/47
          | linear_combination (53932*h4+57968*h3-35792*h2)/47
          | linear_combination (68036*h2+73624*h1-43864*h0)/47
          | linear_combination (68036*h3+73624*h2-43864*h1)/47
          | linear_combination (68036*h4+73624*h3-43864*h2)/47

theorem binet (g : Roots) (e : Bool) (k : ℕ) : (value e k:ℝ)=formula g e k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k<3
    · exact (formula_start g e ⟨k,small⟩).symm
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
    rw [Nat.add_comm 3 d]
    have a := value_law e d
    rw [ih d (by omega),ih (d+1) (by omega),ih (d+2) (by omega)] at a
    linarith [formula_law g e d]

theorem asymptotic_parity (g : Roots) (e : Bool) :
    Tendsto (fun k => (value e k:ℝ)/g.L^k) atTop (𝓝 (amp e g.L)) := by
  have lp := g.large
  have mp := g.negative
  have np := g.small
  have pos : 0<g.L := by linarith
  have away (t : ℝ) (ht : -g.L<t ∧ t<g.L) :
      Tendsto (fun k : ℕ => (t/g.L)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_lt]; constructor <;> first | exact (lt_div_iff₀ pos).mpr (by linarith) | exact (div_lt_iff₀ pos).mpr (by linarith))
  have hm := (away g.M (by constructor <;> linarith)).const_mul (amp e g.M)
  have hn := (away g.N (by constructor <;> linarith)).const_mul (amp e g.N)
  have all := (tendsto_const_nhds (x:=amp e g.L)).add hm |>.add hn
  simp only [mul_zero,add_zero] at all
  apply all.congr'
  apply Filter.Eventually.of_forall
  intro k; dsimp only; rw [binet g e k]
  dsimp [formula]; rw [div_pow,div_pow]
  field_simp [ne_of_gt pos]

end Barker065026


namespace Barker065026
open Finset Set

theorem precise_roots : ∃ g : Roots, ((3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.L ∧ g.L < (3086130197651494091249621637238599876979987827576729951381733131110228577080 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) ∧ ((-1514136929335291072693774866962217478052476300745404592221671394209341657293 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.M ∧ g.M < (-1514136929335291072693774866962217478052476300745404592221671394209341657290 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) ∧ ((428006731683796981444153229723617601072488473168674640839938263099113080211 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.N ∧ g.N < (428006731683796981444153229723617601072488473168674640839938263099113080214 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
  have cont : Continuous (poly : ℝ → ℝ) := by unfold poly; fun_prop
  obtain ⟨L,hL,pL⟩ := intermediate_value_Ioo (by norm_num : (3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (3086130197651494091249621637238599876979987827576729951381733131110228577080 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) cont.continuousOn
    (show (0:ℝ) ∈ Ioo (poly (3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) (poly (3086130197651494091249621637238599876979987827576729951381733131110228577080 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) by constructor <;> norm_num [poly])
  obtain ⟨M,hM,pM⟩ := intermediate_value_Ioo (by norm_num : (-1514136929335291072693774866962217478052476300745404592221671394209341657293 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (-1514136929335291072693774866962217478052476300745404592221671394209341657290 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) cont.continuousOn
    (show (0:ℝ) ∈ Ioo (poly (-1514136929335291072693774866962217478052476300745404592221671394209341657293 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) (poly (-1514136929335291072693774866962217478052476300745404592221671394209341657290 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) by constructor <;> norm_num [poly])
  obtain ⟨N,hN,pN⟩ := intermediate_value_Ioo' (by norm_num : (428006731683796981444153229723617601072488473168674640839938263099113080211 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (428006731683796981444153229723617601072488473168674640839938263099113080214 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) cont.continuousOn
    (show (0:ℝ) ∈ Ioo (poly (428006731683796981444153229723617601072488473168674640839938263099113080214 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) (poly (428006731683796981444153229723617601072488473168674640839938263099113080211 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) by constructor <;> norm_num [poly])
  exact ⟨⟨L,M,N,⟨by linarith [hL.1],by linarith [hL.2]⟩,
    ⟨by linarith [hM.1],by linarith [hM.2]⟩,⟨by linarith [hN.1],by linarith [hN.2]⟩,
    pL,pM,pN⟩,hL,hM,hN⟩

theorem amp_bound_L (g : Roots) (h : (3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.L ∧ g.L < (3086130197651494091249621637238599876979987827576729951381733131110228577080 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) :
    ((13973700594789869576895299420135260819877574520080800812759295519033252 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ amp false g.L ∧ amp false g.L ≤ (13973700594789869576895299420135260819877574520080800812759295519033255 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) ∧
    ((17688036030715298557573963060378915482591017909828255613624391570899053 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ amp true g.L ∧ amp true g.L ≤ (17688036030715298557573963060378915482591017909828255613624391570899056 / 1000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
  obtain ⟨l,u⟩ := h
  have low := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) l.le 2
  have high := pow_le_pow_left₀ (by linarith : 0 ≤ g.L) u.le 2
  norm_num [amp,numer] at * <;> constructor <;> constructor <;> linarith

theorem amp_bound_M (g : Roots) (h : (-1514136929335291072693774866962217478052476300745404592221671394209341657293 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.M ∧ g.M < (-1514136929335291072693774866962217478052476300745404592221671394209341657290 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) :
    ((-2 / 1 : ℝ) ≤ amp false g.M ∧ amp false g.M ≤ (2 / 1 : ℝ)) ∧
    ((-14 / 1 : ℝ) ≤ amp true g.M ∧ amp true g.M ≤ (14 / 1 : ℝ)) := by
  obtain ⟨l,u⟩ := h
  have low := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ -(-1514136929335291072693774866962217478052476300745404592221671394209341657290 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) (neg_le_neg u.le) 2
  have high := pow_le_pow_left₀ (by linarith : 0 ≤ -g.M) (neg_le_neg l.le) 2
  simp only [neg_sq] at low high
  norm_num [amp,numer] at * <;> constructor <;> constructor <;> linarith

theorem amp_bound_N (g : Roots) (h : (428006731683796981444153229723617601072488473168674640839938263099113080211 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.N ∧ g.N < (428006731683796981444153229723617601072488473168674640839938263099113080214 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) :
    ((-24 / 1 : ℝ) ≤ amp false g.N ∧ amp false g.N ≤ (24 / 1 : ℝ)) ∧
    ((-3 / 1 : ℝ) ≤ amp true g.N ∧ amp true g.N ≤ (3 / 1 : ℝ)) := by
  obtain ⟨l,u⟩ := h
  have low := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (428006731683796981444153229723617601072488473168674640839938263099113080211 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) l.le 2
  have high := pow_le_pow_left₀ (by linarith : 0 ≤ g.N) u.le 2
  norm_num [amp,numer] at * <;> constructor <;> constructor <;> linarith

end Barker065026


namespace Barker065026
open Finset

def Accurate (g : Roots) : Prop :=
  (∀ e, 13000 ≤ amp e g.L ∧ |amp e g.M|+|amp e g.N| ≤ 27) ∧
  |g.M/g.L| ≤ 1/2 ∧ |g.N/g.L| ≤ 1/2

theorem accurate_of_sharp (g : Roots)
    (lc : 13000 ≤ amp false g.L ∧ 13000 ≤ amp true g.L)
    (mc : |amp false g.M| ≤ 2 ∧ |amp true g.M| ≤ 14)
    (nc : |amp false g.N| ≤ 24 ∧ |amp true g.N| ≤ 3)
    (m : -(g.L/2) ≤ g.M) : Accurate g := by
  have l := g.large; have ne := g.negative; have sm := g.small
  have lp : 0<g.L := by linarith
  refine ⟨?_,?_,?_⟩
  · intro e; cases e <;> constructor <;> linarith [lc.1,lc.2,mc.1,mc.2,nc.1,nc.2]
  · rw [abs_div,abs_of_neg (by linarith : g.M<0),abs_of_pos lp,div_le_iff₀ lp]; linarith
  · rw [abs_div,abs_of_pos (by linarith : 0<g.N),abs_of_pos lp,div_le_iff₀ lp]; linarith

noncomputable def levelLog (g : Roots) (z : ℝ) : ℝ := Real.log z / Real.log g.L
noncomputable def error (g : Roots) (e : Bool) (k : ℕ) : ℝ :=
  levelLog g (value e k) - k - levelLog g (amp e g.L)

theorem half_le_log (g : Roots) : 1 ≤ Real.log g.L := by
  apply (Real.le_log_iff_exp_le (by linarith [g.large.1])).mpr
  linarith [Real.exp_one_lt_three,g.large.1]

theorem fractional_error (g : Roots) (acc : Accurate g) (e : Bool) (k : ℕ) :
    |(value e k:ℝ)/(amp e g.L*g.L^k)-1| ≤ (27/13000:ℝ)*(1/2:ℝ)^k := by
  have l := g.large
  have lp : 0<g.L := by linarith
  have al := (acc.1 e).1
  have ap : 0<amp e g.L := by linarith
  have t1 := pow_le_pow_left₀ (abs_nonneg _) acc.2.1 k
  have t2 := pow_le_pow_left₀ (abs_nonneg _) acc.2.2 k
  have ident : (value e k:ℝ)/(amp e g.L*g.L^k)-1 =
      (amp e g.M*(g.M/g.L)^k+amp e g.N*(g.N/g.L)^k)/amp e g.L := by
    rw [binet g e k]; unfold formula; rw [div_pow,div_pow]
    field_simp [lp.ne',ap.ne']; ring
  rw [ident,abs_div,abs_of_pos ap,div_le_iff₀ ap]
  calc _ ≤ |amp e g.M*(g.M/g.L)^k|+|amp e g.N*(g.N/g.L)^k| := abs_add_le _ _
       _ ≤ (|amp e g.M|+|amp e g.N|)*(1/2:ℝ)^k := by
         simp only [abs_mul,abs_pow,add_mul]
         exact add_le_add (mul_le_mul_of_nonneg_left t1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left t2 (abs_nonneg _))
       _ ≤ 27*(1/2:ℝ)^k := mul_le_mul_of_nonneg_right (acc.1 e).2 (by positivity)
       _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr al) (show 0 ≤ (1/2:ℝ)^k by positivity)]

theorem near_log {z : ℝ} (hz : 100/101 ≤ z) :
    |Real.log z| ≤ (101/100)*|z-1| := by
  have pos : 0<z := by linarith
  have a := le_abs_self (z-1)
  have b := neg_le_abs (z-1)
  apply abs_le.mpr
  constructor
  · have upper : 1/z ≤ (101/100)*|z-1|+1 := by
      apply (div_le_iff₀ pos).mpr
      nlinarith [mul_nonneg (abs_nonneg (z-1)) (show 0 ≤ (101/100)*z-1 by linarith)]
    have low := Real.one_sub_inv_le_log_of_pos pos
    rw [←one_div] at low
    linarith
  · linarith [Real.log_le_sub_one_of_pos pos,abs_nonneg (z-1)]

theorem level_error (g : Roots) (acc : Accurate g) (e : Bool) (k : ℕ) :
    |error g e k| ≤ (1/450:ℝ)*(1/2:ℝ)^k := by
  have ll := half_le_log g
  have lp : 0<g.L := by linarith [g.large.1]
  have ap : 0<amp e g.L := by linarith [(acc.1 e).1]
  let z := (value e k:ℝ)/(amp e g.L*g.L^k)
  have frac : |z-1| ≤ (27/13000:ℝ)*(1/2:ℝ)^k := fractional_error g acc e k
  have small := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n:=k)
  have near : 100/101 ≤ z := by linarith [(abs_le.mp frac).1]
  have zh : 0<z := by linarith
  have vp : 0<(value e k : ℝ) := (div_pos_iff_of_pos_right (mul_pos ap (pow_pos lp k))).mp zh
  have ident : error g e k = Real.log z / Real.log g.L := by
    dsimp [error,levelLog,z]
    rw [Real.log_div vp.ne' (mul_pos ap (pow_pos lp k)).ne',Real.log_mul ap.ne' (pow_pos lp k).ne',Real.log_pow]
    field_simp [(show 0<Real.log g.L by linarith).ne']; ring
  rw [ident,abs_div,abs_of_pos (by linarith : 0<Real.log g.L),div_le_iff₀ (by linarith : 0<Real.log g.L)]
  have h := near_log near
  nlinarith [mul_nonneg (sub_nonneg.mpr ll) (show 0 ≤ (1/2:ℝ)^k by positivity),
    (show 0 ≤ (1/2:ℝ)^k by positivity)]

end Barker065026


namespace Barker065026
open Finset

theorem sum_half (s : Finset ℕ) (K : ℕ) (hs : ∀ k ∈ s, K ≤ k) :
    ∑ k ∈ s, (1/2:ℝ)^k ≤ 2*(1/2:ℝ)^K := by
  let m := s.sup id+1
  have subset : s ⊆ Ico K m := by
    intro k hk
    have h : k ≤ s.sup id := le_sup (f:=id) hk
    exact mem_Ico.mpr ⟨hs k hk,by dsimp [m]; omega⟩
  calc
    _ ≤ ∑ k ∈ Ico K m, (1/2:ℝ)^k := sum_le_sum_of_subset_of_nonneg subset (by intros; positivity)
    _ ≤ (1/2:ℝ)^K/(1-1/2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by ring

theorem sum_error (g : Roots) (acc : Accurate g) (e : Bool) (s : Finset ℕ) (K : ℕ)
    (hs : ∀ k ∈ s, K ≤ k) :
    |∑ k ∈ s, error g e k| ≤ (1/225:ℝ)*(1/2:ℝ)^K := by
  calc _ ≤ ∑ k ∈ s, |error g e k| := by simpa only [Real.norm_eq_abs] using norm_sum_le s (fun k => error g e k)
       _ ≤ ∑ k ∈ s, (1/450:ℝ)*(1/2:ℝ)^k := sum_le_sum (fun k _ => level_error g acc e k)
       _ = (1/450:ℝ)*∑ k ∈ s,(1/2:ℝ)^k := (mul_sum ..).symm
       _ ≤ _ := by linarith [sum_half s K hs]

theorem level_value_pos (g : Roots) (acc : Accurate g) (e : Bool) (k : ℕ) : 0 < value e k := by
  have l := g.large; have lp : 0<g.L := by linarith
  have ap := (acc.1 e).1
  have pos : 0<amp e g.L*g.L^k := mul_pos (by linarith) (pow_pos lp k)
  have fr := (abs_le.mp (fractional_error g acc e k)).1
  have small := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n:=k)
  have q : 0<(value e k : ℝ)/(amp e g.L*g.L^k) := by linarith
  exact_mod_cast (div_pos_iff_of_pos_right pos).mp q

theorem log_product (g : Roots) (c : ℕ → ℕ) (s : Finset ℕ) (hp : ∀ k ∈ s, 0 < c k) :
    levelLog g (∏ k ∈ s,c k : ℕ) = ∑ k ∈ s,levelLog g (c k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [levelLog]
  | @insert a s fresh ih =>
    have h := fun k (hk : k ∈ s) => hp k (mem_insert_of_mem hk)
    have h1 : 0<(c a : ℝ) := by exact_mod_cast hp a (mem_insert_self ..)
    have h2 : 0<((∏ k ∈ s,c k : ℕ):ℝ) := by exact_mod_cast Finset.prod_pos h
    rw [prod_insert fresh,Nat.cast_mul,sum_insert fresh]
    change Real.log ((c a:ℝ)*(∏ k ∈ s,c k : ℕ))/Real.log g.L=_
    rw [Real.log_mul h1.ne' h2.ne',add_div]
    exact congrArg (levelLog g (c a)+·) (ih h)

theorem log_from_hit (g : Roots) (acc : Accurate g) (pre odd even : Finset ℕ)
    (hp : ∀ a∈pre,0<a) (o : Bool) (t : ℕ)
    (hit : (∏a∈pre,a)*(∏k∈odd,value false k)*(∏k∈even,value true k)=value o t) :
    (∑a∈pre,levelLog g a)+(odd.card:ℝ)*levelLog g (amp false g.L)+
    (even.card:ℝ)*levelLog g (amp true g.L)-levelLog g (amp o g.L)+
    (∑k∈odd,error g false k)+(∑k∈even,error g true k)-error g o t =
    (t:ℝ)-(∑k∈odd,(k:ℝ))-(∑k∈even,(k:ℝ)) := by
  have po := fun e k => level_value_pos g acc e k
  have p1 : (∏a∈pre,a : ℕ) ≠ 0 := (prod_pos hp).ne'
  have p2 : (∏k∈odd,value false k : ℕ) ≠ 0 := (prod_pos (fun k _ => po false k)).ne'
  have p3 : (∏k∈even,value true k : ℕ) ≠ 0 := (prod_pos (fun k _ => po true k)).ne'
  have mulLog (v w : ℕ) (hv : v≠0) (hw : w≠0) :
      levelLog g (v*w : ℕ)=levelLog g v+levelLog g w := by
    simp [levelLog,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hv) (Nat.cast_ne_zero.mpr hw),add_div]
  have eq := congrArg (fun z : ℕ => levelLog g z) hit
  rw [mulLog _ _ (mul_ne_zero p1 p2) p3,mulLog _ _ p1 p2,log_product g (fun k => k) pre hp,
    log_product g _ odd (fun k _ => po false k),log_product g _ even (fun k _ => po true k)] at eq
  dsimp only [error]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith

theorem uniform_phase (g : Roots) (acc : Accurate g) (pre odd even : Finset ℕ)
    (hp : ∀ a∈pre,0<a) (o : Bool) (t K : ℕ) (ho : ∀ k∈odd,K≤k) (he : ∀ k∈even,K≤k)
    (ht : K≤t)
    (hit : (∏a∈pre,a)*(∏k∈odd,value false k)*(∏k∈even,value true k)=value o t) :
    ∃ j : ℤ, |(∑a∈pre,levelLog g a)+(odd.card:ℝ)*levelLog g (amp false g.L)+
      (even.card:ℝ)*levelLog g (amp true g.L)-levelLog g (amp o g.L)-(j:ℝ)| ≤
      (1/90:ℝ)*(1/2:ℝ)^K := by
  refine ⟨(t:ℤ)-(∑k∈odd,(k:ℤ))-(∑k∈even,(k:ℤ)),?_⟩
  push_cast
  have eq := log_from_hit g acc pre odd even hp o t hit
  have h1 := abs_le.mp (sum_error g acc false odd K ho)
  have h2 := abs_le.mp (sum_error g acc true even K he)
  have h3 := abs_le.mp (level_error g acc o t)
  have h4 := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) ≤ 1) ht
  apply abs_le.mpr; constructor <;> linarith

end Barker065026
namespace Barker065026
open Finset

theorem calibrated : ∃ g : Roots, Accurate g ∧ ((3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.L ∧ g.L < (3086130197651494091249621637238599876979987827576729951381733131110228577080 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
  obtain ⟨g,l,m,n⟩ := precise_roots
  have h1 := amp_bound_L g l
  have h2 := amp_bound_M g m
  have h3 := amp_bound_N g n
  refine ⟨g,accurate_of_sharp g ?_ ?_ ?_ ?_,l⟩
  · constructor <;> linarith [h1.1.1,h1.2.1]
  · exact ⟨abs_le.mpr (by simpa using h2.1),abs_le.mpr (by simpa using h2.2)⟩
  · exact ⟨abs_le.mpr (by simpa using h3.1),abs_le.mpr (by simpa using h3.2)⟩
  · linarith [l.1,m.1]

end Barker065026

namespace BarkerGrid
def box (D : ℕ) (a : ℕ × ℕ) (x : ℝ) := (a.1:ℝ) ≤ x*D ∧ x*D ≤ a.2

def times (D : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  (a.1*b.1/D, a.2*b.2/D+1)

theorem times_sound {D : ℕ} (hD : 0<D) {a b : ℕ × ℕ} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : box D a x) (hb : box D b y) :
    box D (times D a b) (x*y) := by
  have dp : 0<(D:ℝ) := by exact_mod_cast hD
  have l : ((a.1*b.1/D : ℕ):ℝ)*D ≤ a.1*b.1 := by exact_mod_cast Nat.div_mul_le_self (a.1*b.1) D
  have h : (a.2:ℝ)*b.2 ≤ ((a.2*b.2/D+1 : ℕ):ℝ)*D := by
    have rem := Nat.mod_lt (a.2*b.2) hD
    have total := Nat.mod_add_div (a.2*b.2) D
    have bn : a.2*b.2 ≤ (a.2*b.2/D+1)*D := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a.2*b.2 / D) D]; omega
    exact_mod_cast bn
  have xl := mul_le_mul ha.1 hb.1 (by positivity) (by positivity)
  have xu := mul_le_mul ha.2 hb.2 (by positivity) (by positivity)
  change ((a.1*b.1/D:ℕ):ℝ) ≤ x*y*D ∧ x*y*D ≤ ((a.2*b.2/D+1:ℕ):ℝ)
  constructor
  · apply (mul_le_mul_iff_left₀ dp).mp
    exact l.trans (by convert xl using 1 <;> ring)
  · apply (mul_le_mul_iff_left₀ dp).mp
    calc x*y*D*D = x*D*(y*D) := by ring
         _ ≤ (a.2:ℝ)*b.2 := xu
         _ ≤ _ := h

def power (D : ℕ) (a : ℕ × ℕ) (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (D,D)
  | k+1 =>
    let r := power D a (n/2) k
    let s := times D r r
    if n%2=0 then s else times D s a

theorem power_sound {D : ℕ} (hD : 0<D) {a : ℕ × ℕ} {x : ℝ} (hx : 0 ≤ x)
    (ha : box D a x) (n k : ℕ) (hn : n<2^k) : box D (power D a n k) (x^n) := by
  induction k generalizing n with
  | zero =>
    have nz : n=0 := by simpa using hn
    simp [nz,power,box]
  | succ k ih =>
    have small : n/2<2^k := by rw [pow_succ] at hn; omega
    have hh := ih (n/2) small
    have sq := times_sound hD (pow_nonneg hx _) (pow_nonneg hx _) hh hh
    by_cases he : n%2=0
    · simpa only [power,he,if_true,←pow_add,show n/2+n/2=n by omega] using sq
    · have both := times_sound hD (mul_nonneg (pow_nonneg hx _) (pow_nonneg hx _)) hx sq ha
      simpa only [power,he,if_false,←pow_add,←pow_succ,show n/2+n/2+1=n by omega] using both

end BarkerGrid

namespace Barker065026
open BarkerGrid

def ticks : ℕ := 40564819207303340847894502572032
def scale : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def lowerUnit : ℕ := 100000000000000000000000000000002778067214028178181988886394729905079085707300000000000000000000000000000000000
def upperUnit : ℕ := 100000000000000000000000000000002778067214028178181988886394729905079085707600000000000000000000000000000000000

noncomputable def mesh (g : Roots) : ℝ := g.L ^ ((ticks:ℝ)⁻¹)
noncomputable def height (g : Roots) (v : ℝ) : ℝ := ticks * levelLog g v

theorem mesh_one (g : Roots) : 1 < mesh g := by
  unfold mesh
  exact Real.one_lt_rpow (by linarith [g.large.1]) (by norm_num [ticks])

theorem mesh_power (g : Roots) : mesh g^ticks = g.L :=
  Real.rpow_inv_natCast_pow (by linarith [g.large.1]) (by decide)

theorem mesh_log (g : Roots) (v : ℝ) : height g v=Real.log v/Real.log (mesh g) := by
  have lp : 0<g.L := by linarith [g.large.1]
  have ll : Real.log g.L ≠ 0 := by linarith [half_le_log g]
  have tq : (ticks:ℝ) ≠ 0 := by norm_num [ticks]
  dsimp [height,levelLog,mesh]
  rw [Real.log_rpow lp]
  field_simp

theorem exact_point (a : ℕ) : box scale (a,a) ((a:ℝ)/scale) := by
  unfold box
  have sc : (scale:ℝ) ≠ 0 := by norm_num [scale]
  simp [sc]

theorem mesh_box (g : Roots) (bounds : (3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.L ∧ g.L < (3086130197651494091249621637238599876979987827576729951381733131110228577080 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) :
    box scale (lowerUnit,upperUnit) (mesh g) := by
  have dp : 0<(scale:ℝ) := by norm_num [scale]
  have dl : 0 ≤ (lowerUnit:ℝ)/scale := by positivity
  have du : 0 ≤ (upperUnit:ℝ)/scale := by positivity
  have gp : 0 ≤ mesh g := by linarith [mesh_one g]
  have lo := (power_sound (D:=scale) (by decide) dl (exact_point lowerUnit) ticks 120 (by decide)).2
  have hi := (power_sound (D:=scale) (by decide) du (exact_point upperUnit) ticks 120 (by decide)).1
  have cl : (power scale (lowerUnit,lowerUnit) ticks 120).2*1000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ 3086130197651494091249621637238599876979987827576729951381733131110228577077*scale := by decide +kernel
  have ch : 3086130197651494091249621637238599876979987827576729951381733131110228577080*scale ≤ (power scale (upperUnit,upperUnit) ticks 120).1*1000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have rl : ((power scale (lowerUnit,lowerUnit) ticks 120).2:ℝ)*1000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ 3086130197651494091249621637238599876979987827576729951381733131110228577077*(scale:ℝ) := by exact_mod_cast cl
  have rh : 3086130197651494091249621637238599876979987827576729951381733131110228577080*(scale:ℝ) ≤ ((power scale (upperUnit,upperUnit) ticks 120).1:ℝ)*1000000000000000000000000000000000000000000000000000000000000000000000000000 := by exact_mod_cast ch
  have upper : ((lowerUnit:ℝ)/scale)^ticks ≤ g.L := by
    apply (mul_le_mul_iff_left₀ dp).mp
    calc _ ≤ _ := lo
         _ ≤ (3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)*scale := by linarith
         _ ≤ _ := mul_le_mul_of_nonneg_right bounds.1.le dp.le
  have lower : g.L ≤ ((upperUnit:ℝ)/scale)^ticks := by
    apply (mul_le_mul_iff_left₀ dp).mp
    calc _ ≤ (3086130197651494091249621637238599876979987827576729951381733131110228577080 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)*scale := mul_le_mul_of_nonneg_right bounds.2.le dp.le
         _ ≤ _ := by linarith only [rh]
         _ ≤ _ := hi
  rw [←mesh_power g] at upper lower
  constructor
  · exact (div_le_iff₀ dp).mp ((pow_le_pow_iff_left₀ dl gp (by decide : ticks≠0)).mp upper)
  · exact (le_div_iff₀ dp).mp ((pow_le_pow_iff_left₀ gp du (by decide : ticks≠0)).mp lower)

def certified (l u den v : ℕ) : Bool :=
  decide ((power scale (lowerUnit,upperUnit) v 120).2*den ≤ l*scale ∧
    u*scale ≤ (power scale (lowerUnit,upperUnit) (v+1) 120).1*den ∧ v+1<2^120)

theorem certified_height (g : Roots) (gb : box scale (lowerUnit,upperUnit) (mesh g))
    (l u den v : ℕ) (ds : 0<den) (x : ℝ) (xh : (l:ℝ)/den ≤ x ∧ x ≤ (u:ℝ)/den)
    (test : certified l u den v = true) :
    (v:ℝ) ≤ height g x ∧ height g x ≤ (v:ℝ)+1 := by
  obtain ⟨h1,h2,h3⟩ := of_decide_eq_true test
  have dp : 0<(scale:ℝ) := by norm_num [scale]
  have dn : 0<(den:ℝ) := by exact_mod_cast ds
  have gp := mesh_one g
  have gm : 0 < mesh g := by linarith
  have logpos := Real.log_pos gp
  have lo := (power_sound (D:=scale) (by decide) gm.le gb v 120 (by omega)).2
  have hi := (power_sound (D:=scale) (by decide) gm.le gb (v+1) 120 h3).1
  have ll : ((power scale (lowerUnit,upperUnit) v 120).2:ℝ)*den ≤ (l:ℝ)*scale := by exact_mod_cast h1
  have uu : (u:ℝ)*scale ≤ ((power scale (lowerUnit,upperUnit) (v+1) 120).1:ℝ)*den := by exact_mod_cast h2
  have lo' : mesh g^v ≤ (l:ℝ)/den := by
    apply (mul_le_mul_iff_left₀ dp).mp
    refine lo.trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ dn]; exact ll
  have hi' : (u:ℝ)/den ≤ mesh g^(v+1) := by
    apply (mul_le_mul_iff_left₀ dp).mp
    refine le_trans ?_ hi
    rw [div_mul_eq_mul_div,div_le_iff₀ dn]; exact uu
  have xl := lo'.trans xh.1
  have xu := xh.2.trans hi'
  have xp := lt_of_lt_of_le (pow_pos gm v) xl
  have a := Real.log_le_log (pow_pos gm v) xl
  have b := Real.log_le_log xp xu
  rw [Real.log_pow] at a b
  rw [mesh_log,le_div_iff₀ logpos,div_le_iff₀ logpos]
  exact ⟨a,by simpa using b⟩

end Barker065026

namespace BarkerSearch
open Finset

inductive Pick : List ℤ → ℕ → ℤ → Prop
  | nil (n : ℕ) : Pick [] n 0
  | skip (a : ℤ) {xs n z} : Pick xs n z → Pick (a::xs) n z
  | take (a : ℤ) {xs n z} : Pick xs n z → Pick (a::xs) (n+1) (z+a)

def lows (xs : List ℤ) : ℤ := (xs.map (min 0)).sum
def highs (xs : List ℤ) : ℤ := (xs.map (max 0)).sum

theorem pick_zero {xs n z} (p : Pick xs n z) (h : n=0) : z=0 := by
  induction p with
  | nil => rfl
  | skip _ _ ih => exact ih h
  | take => omega

theorem pick_bounds {xs n z} (p : Pick xs n z) : lows xs ≤ z ∧ z ≤ highs xs := by
  induction p with
  | nil => simp [lows,highs]
  | skip a _ ih =>
    simp only [lows,highs,List.map_cons,List.sum_cons] at *
    constructor <;> omega
  | take a _ ih =>
    simp only [lows,highs,List.map_cons,List.sum_cons] at *
    constructor <;> omega

structure Row where
  x : ℤ
  y : ℤ
  lx : ℤ
  ux : ℤ
  ly : ℤ
  uy : ℤ
  deriving DecidableEq

def record (xs : List (ℤ × ℤ)) (a : ℤ × ℤ) : Row :=
  ⟨a.1,a.2,lows ((a::xs).map Prod.fst),highs ((a::xs).map Prod.fst),
    lows ((a::xs).map Prod.snd),highs ((a::xs).map Prod.snd)⟩

def rows : List (ℤ × ℤ) → List Row
  | [] => []
  | a::xs => record xs a :: rows xs

def clear (period lower upper : ℤ) : Bool := decide (upper-lower < upper%period)

theorem clear_incompatible {period lower upper j : ℤ} (p : 0<period)
    (lo : lower ≤ j*period) (up : j*period ≤ upper) : clear period lower upper=false := by
  have pos : 0 ≤ upper-j*period := by omega
  have eq := Int.emod_add_mul_ediv (upper-j*period) period
  have divpos := Int.ediv_nonneg pos p.le
  have non := mul_nonneg p.le divpos
  have rem : (upper-j*period)%period=upper%period := by simp [Int.sub_emod]
  unfold clear; rw [decide_eq_false_iff_not]; omega

def safe (period err : ℤ) : List Row → ℕ → ℕ → ℤ → Bool
  | [],_,_,z => clear period (z-err) (z+err)
  | a::xs,o,e,z =>
    let lo := z+(if o=0 then 0 else a.lx)+(if e=0 then 0 else a.ly)-err
    let hi := z+(if o=0 then 0 else a.ux)+(if e=0 then 0 else a.uy)+err
    clear period lo hi ||
      (safe period err xs o e z &&
       (if o=0 then true else safe period err xs (o-1) e (z+a.x)) &&
       (if e=0 then true else safe period err xs o (e-1) (z+a.y)) &&
       (if o=0 ∨ e=0 then true else safe period err xs (o-1) (e-1) (z+a.x+a.y)))

theorem limited {xs n z} (p : Pick xs n z) :
    (if n=0 then 0 else lows xs) ≤ z ∧ z ≤ (if n=0 then 0 else highs xs) := by
  by_cases h : n=0
  · simp [h,pick_zero p h]
  · simpa [h] using pick_bounds p

theorem safe_sound {period err : ℤ} (per : 0<period)
    (xs : List (ℤ × ℤ)) (o e : ℕ) (base u v j : ℤ)
    (pu : Pick (xs.map Prod.fst) o u) (pv : Pick (xs.map Prod.snd) e v)
    (close : |j*period-(base+u+v)| ≤ err) : safe period err (rows xs) o e base=false := by
  induction xs generalizing o e base u v with
  | nil =>
    cases pu; cases pv
    simp only [rows,safe]
    apply clear_incompatible per (j:=j) <;> have h := abs_le.mp close <;> omega
  | cons a xs ih =>
    have bu := limited pu
    have bv := limited pv
    have errb := abs_le.mp close
    have gate : clear period
        (base+(if o=0 then 0 else (record xs a).lx)+(if e=0 then 0 else (record xs a).ly)-err)
        (base+(if o=0 then 0 else (record xs a).ux)+(if e=0 then 0 else (record xs a).uy)+err)=false := by
      apply clear_incompatible per (j:=j) <;> dsimp [record] <;> omega
    simp only [rows,safe,gate,Bool.false_or]
    cases pu with
    | skip _ pu =>
      cases pv with
      | skip _ pv => simp [ih _ _ _ _ _ pu pv close]
      | take _ pv =>
        have hh := ih _ _ (base+a.2) _ _ pu pv (by simpa only [add_assoc,add_comm,add_left_comm] using close)
        simp [record,hh]
    | take _ pu =>
      cases pv with
      | skip _ pv =>
        have hh := ih _ _ (base+a.1) _ _ pu pv (by simpa only [add_assoc,add_comm,add_left_comm] using close)
        simp [record,hh]
      | take _ pv =>
        have hh := ih _ _ (base+a.1+a.2) _ _ pu pv (by simpa only [add_assoc,add_comm,add_left_comm] using close)
        simp [record,hh]

end BarkerSearch

namespace BarkerSearch
open Finset

theorem pick_inter (l : List ℕ) (f : ℕ → ℤ) (s : Finset ℕ) :
    l.Nodup → Pick (l.map f) s.card (∑i∈s ∩ l.toFinset, f i) := by
  induction l generalizing s with
  | nil => simp [Pick.nil]
  | cons a l ih =>
    intro nd
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    by_cases ha : a∈s
    · have eq : s ∩ (a::l).toFinset = insert a ((s.erase a) ∩ l.toFinset) := by
        ext z; by_cases h : z=a <;> simp [h,ha,or_and_left]
      have fresh : a∉s.erase a ∩ l.toFinset := by simp
      rw [eq,sum_insert fresh,add_comm (f a)]
      have used := Pick.take (f a) (ih (s.erase a) nl)
      simpa only [List.map_cons,Finset.card_erase_add_one ha] using used
    · have eq : s ∩ (a::l).toFinset=s ∩ l.toFinset := by
        ext z; by_cases h : z=a <;> simp [h,ha]
      rw [eq]; exact Pick.skip _ (ih s nl)

inductive Chosen : List ℤ → ℕ → ℤ → Prop
  | nil : Chosen [] 0 0
  | skip (a : ℤ) {xs n z} : Chosen xs n z → Chosen (a::xs) n z
  | take (a : ℤ) {xs n z} : Chosen xs n z → Chosen (a::xs) (n+1) (z+a)

theorem chosen_sub (l : List ℕ) (f : ℕ → ℤ) (s : Finset ℕ) (sub : s ⊆ l.toFinset)
    (nd : l.Nodup) : Chosen (l.map f) s.card (∑i∈s,f i) := by
  induction l generalizing s with
  | nil =>
    have h : s=∅ := by simpa using sub
    simp [h,Chosen.nil]
  | cons a l ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    by_cases h : a∈s
    · have ss : s.erase a ⊆ l.toFinset := by
        intro i hi
        have mem := sub (mem_erase.mp hi).2
        simpa [(mem_erase.mp hi).1] using mem
      have n := Chosen.take (f a) (ih _ ss nl)
      simpa only [List.map_cons,Finset.card_erase_add_one h,Finset.sum_erase_add _ _ h] using n
    · have ss : s ⊆ l.toFinset := by
        intro i hi
        have hn : i≠a := fun e => h (e ▸ hi)
        simpa [hn] using sub hi
      exact Chosen.skip _ (ih s ss nl)

def enumerate (test : ℕ → ℤ → Bool) : List ℤ → ℕ → ℤ → Bool
  | [],n,z => test n z
  | a::as,n,z => enumerate test as n z && enumerate test as (n+1) (z+a)

theorem enumerate_sound (test : ℕ → ℤ → Bool) {xs s w} (sel : Chosen xs s w) (n : ℕ) (z : ℤ)
    (ok : enumerate test xs n z=true) : test (n+s) (z+w)=true := by
  induction sel generalizing n z with
  | nil => simpa [enumerate] using ok
  | skip _ _ ih => exact ih n z (Bool.and_eq_true_iff.mp ok).1
  | take a _ ih =>
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,add_assoc,add_comm,add_left_comm] using
      ih (n+1) (z+a) (Bool.and_eq_true_iff.mp ok).2

end BarkerSearch

namespace Barker065026
open Finset

def smallSeeds : List ℕ := [2,4,9,17,25,59,67,176,226,578,628,1340,1876,4472,5728]
def seedDigits : List (ℕ × ℕ) := [
  (2,24950698710953314469624670670000),
  (4,49901397421906628939249341340001),
  (9,79091843647305386584112621805751),
  (17,101985053844254415731204004928879),
  (25,115867456648064793957189436133693),
  (59,146776054348710967757944383338534),
  (67,151353163744882577551059272576605),
  (176,186118030871578008705362700757191),
  (226,195118929156956852198276221951558),
  (578,228920806399462145932032680527759),
  (628,231907281938170248328228245638960),
  (1340,259188289490821603468903331983453),
  (1876,271300028001760311908121212687113),
  (4472,302569749658680376085237705546673),
  (5728,311479926221565932306287356629557)]
def seedTick (v : ℕ) : ℕ := (seedDigits.lookup v).getD 0
def amplitudeTick (e : Bool) : ℕ := if e then 352066491053972790954205821411286 else 343581763062003817362464451940607
def digitTable : List (ℕ × ℕ) := [
  (343525818884379286867531083461553,352098964068897092555775282347404),
  (384136013906576778657362751525293,392618395057446674701934854336509),
  (424711316665175628469109528595697,433202883963710667746630417264049),
  (465275531521889993577048644138262,473757692494653775094704705818984),
  (505841276660380838444664181310777,514327373416639023030992853117623),
  (546405728877046433486462296680597,554889800466869234280004622690237),
  (586970740246407809845780938206700,595455792385093729420482097231642),
  (627535466853054265032038737747818,636020036100497040175592550302294),
  (668100331725568164606821671109016,676585137641917149916719170345405),
  (708665128560615120710599785585944,717149818326355236723897126456355),
  (749229958748818423695013429415416,757714705496342247825031305106267),
  (789794772569223981383005398374410,798279491359325749336035540428152),
  (830359594419567800511985113266637,838844326926229480613113016007299),
  (870924412330137694580955354182136,879409138107081057061217141281467),
  (911489232173654352762936407100652,919973961252373572866378032218421),
  (952054051068814879308261472974836,960538778527595521938334925830599),
  (992618870429263755661799503724626,1001103598682828998770908880201338),
  (1033183689561429859215961615876926,1041668417425052798296615957150060),
  (1073748508805597512461781400252822,1082233236860536437985001045837115),
  (1114313327994814248751706057261988,1122798055955888501875372273964884),
  (1154878147210991355180922057035236,1163362875218118094048629918575980),
  (1195442966413940992425100114334998,1203927694398473166300126987189099),
  (1236007785623380375171579010654423,1244492513618998038988196897571331),
  (1276572604829635717486045017978578,1285057332819814547350876963424604),
  (1317137424037453234074997393689919,1325622152030300499427616932980030),
  (1357702243244504306733334689652612,1366186971236042367205816949807832),
  (1398267062451931417013314959663979,1406751790444111807954750057207727),
  (1438831881659174033311096077938284,1447316609651039279970992833319595),
  (1479396700866507167226021245768702,1487881428858527031988262040952278),
  (1519961520073795890808881495888912,1528446248065739895849169971260338),
  (1560526339281106403272805383123035,1569011067273087627094901770658082),
  (1601091158488406225536590450812462,1609575886480369188841990849078133),
  (1641655977695711292694717464659349,1650140705687683215091571355857140),
  (1682220796903013786569248198002253,1690705524894981313399371512615364),
  (1722785616110317542964629719186304,1731270344102287226375806285740851),
  (1763350435317620679933959258372769,1771835163309589305269550965160160),
  (1803915254524924120810058839869715,1812399982516893265265458999126994),
  (1844480073732227412581475817164159,1852964801724196302342996461716156),
  (1885044892939530777507585503030819,1893529620931499792228645749106313),
  (1925609712146834106542072123702093,1934094440138803059954684097768353),
  (1966174531354137453185936332574400,1974659259346106436678091185140613),
  (2006739350561440791190175120200832,2015224078553409759924512326408524),
  (2047304169768744133433242171096021,2055788897760713109408154227889083),
  (2087868988976047473596628197707288,2096353716968016446019123127306385),
  (2128433808183350814780360625291016,2136918536175319788945765158892174),
  (2168998627390654155463484177849821,2177483355382623128773771257909674),
  (2209563446597957496392219657411917,2218048174589926470122049929885151),
  (2250128265805260837200451442980840,2258612993797229810724442751962599),
  (2290693085012564178067805521360102,2299177813004533151692786858680820),
  (2331257904219867518906152642431072,2339742632211836492481585606349074),
  (2371822723427170859758731342358164,2380307451419139833358474046032006),
  (2412387542634474200604327654074545,2420872270626443174192143357800408),
  (2452952361841777541453349709738099,2461437089833746515047017114435994),
  (2493517181049080882300691005003143,2502001909041049855891487410756170),
  (2534082000256384223148856925681166,2542566728248353196741061919292805),
  (2574646819463687563996618263366673,2583131547455656537588132166597044),
  (2615211638670990904844578100146747,2623696366662959878436431070558594),
  (2655776457878294245692440548031903,2664261185870263219284127163135283),
  (2696341277085597586540350777479358,2704826005077566560132119010887803),
  (2736906096292900927388237564031217,2745390824284869900979965753344989),
  (2777470915500204268236135852286400,2785955643492173241827883688289930),
  (2818035734707507609084028497502360,2826520462699476582675766694321346),
  (2858600553914810949931923911342303,2867085281906779923523666837399640),
  (2899165373122114290779817966822246,2907650101114083264371558572590426),
  (2939730192329417631627712688749458,2948214920321386605219454432912739),
  (2980295011536720972475607083700049,2988779739528689946067348269336647),
  (3020859830744024313323501639074000,3029344558735993286915243098738531),
  (3061424649951327654171396115740017,3069909377943296627763137440959211),
  (3101989469158630995019290631022224,3110474197150599968611032022203849),
  (3142554288365934335867185127358309,3151039016357903309458926486177024),
  (3183119107573237676715079632989861,3191603835565206650306821007686674),
  (3223683926780541017562974134060812,3232168654772509991154715500967411),
  (3264248745987844358410868637369314,3272733473979813332002610008097997),
  (3304813565195147699258763139580014,3313298293187116672850504508433482),
  (3345378384402451040106657642329325,3353863112394420013698399012102823),
  (3385943203609754380954552144814379,3394427931601723354546293514136486),
  (3426508022817057721802446647429085,3434992750809026695394188016972656),
  (3467072842024361062650341149980180,3475557570016330036242082519415095),
  (3507637661231664403498235652562484,3516122389223633377089977022050709),
  (3548202480438967744346130155129476,3556687208430936717937871524591546),
  (3588767299646271085194024657703981,3597252027638240058785766027178883),
  (3629332118853574426041919160274800,3637816846845543399633660529743406),
  (3669896938060877766889813662847427,3678381666052846740481555032319122),
  (3710461757268181107737708165419167,3718946485260150081329449534889347),
  (3751026576475484448585602667991342,3759511304467453422177344037462266),
  (3791591395682787789433497170563304,3800076123674756763025238540033862),
  (3832156214890091130281391673135371,3840640942882060103873133042606108),
  (3872721034097394471129286175707386,3881205762089363444721027545178035),
  (3913285853304697811977180678279426,3921770581296666785568922047750119),
  (3953850672512001152825075180851454,3962335400503970126416816550322125),
  (3994415491719304493672969683423488,4002900219711273467264711052894170),
  (4034980310926607834520864185995519,4043465038918576808112605555466196),
  (4075545130133911175368758688567551,4084029858125880148960500058038231),
  (4116109949341214516216653191139583,4124594677333183489808394560610261),
  (4156674768548517857064547693711615,4165159496540486830656289063182294),
  (4197239587755821197912442196283647,4205724315747790171504183565754326),
  (4237804406963124538760336698855679,4246289134955093512352078068326358),
  (4278369226170427879608231201427711,4286853954162396853199972570898390),
  (4318934045377731220456125703999743,4327418773369700194047867073470422),
  (4359498864585034561304020206571775,4367983592577003534895761576042454),
  (4400063683792337902151914709143807,4408548411784306875743656078614486),
  (4440628502999641242999809211715839,4449113230991610216591550581186518),
  (4481193322206944583847703714287871,4489678050198913557439445083758550),
  (4521758141414247924695598216859903,4530242869406216898287339586330582),
  (4562322960621551265543492719431935,4570807688613520239135234088902614),
  (4602887779828854606391387222003967,4611372507820823579983128591474646),
  (4643452599036157947239281724575999,4651937327028126920831023094046678),
  (4684017418243461288087176227148031,4692502146235430261678917596618710),
  (4724582237450764628935070729720063,4733066965442733602526812099190742),
  (4765147056658067969782965232292095,4773631784650036943374706601762774),
  (4805711875865371310630859734864127,4814196603857340284222601104334806),
  (4846276695072674651478754237436159,4854761423064643625070495606906838)]
def valueTick (e : Bool) (k : ℕ) : ℕ :=
  let pair := (digitTable[k]?).getD (0,0)
  if e then pair.2 else pair.1

def delta (e : Bool) (k : ℕ) : ℤ :=
  (valueTick e k:ℤ) - (k:ℤ)*ticks - amplitudeTick e

theorem amplitude_approx (g : Roots) (gb : BarkerGrid.box scale (lowerUnit,upperUnit) (mesh g))
    (l : (3086130197651494091249621637238599876979987827576729951381733131110228577077 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < g.L ∧ g.L < (3086130197651494091249621637238599876979987827576729951381733131110228577080 / 1000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) (e : Bool) :
    (amplitudeTick e:ℝ) ≤ height g (amp e g.L) ∧ height g (amp e g.L) ≤ (amplitudeTick e:ℝ)+1 := by
  have h := amp_bound_L g l
  cases e
  · exact certified_height g gb 13973700594789869576895299420135260819877574520080800812759295519033252 13973700594789869576895299420135260819877574520080800812759295519033255 1000000000000000000000000000000000000000000000000000000000000000000 _ (by decide) _ h.1 (by decide +kernel)
  · exact certified_height g gb 17688036030715298557573963060378915482591017909828255613624391570899053 17688036030715298557573963060378915482591017909828255613624391570899056 1000000000000000000000000000000000000000000000000000000000000000000 _ (by decide) _ h.2 (by decide +kernel)
theorem seed_approx (g : Roots) (gb : BarkerGrid.box scale (lowerUnit,upperUnit) (mesh g))
    (v : ℕ) (hv : v∈smallSeeds) :
    (seedTick v:ℝ) ≤ height g v ∧ height g v ≤ (seedTick v:ℝ)+1 := by
  have all : smallSeeds.all (fun z => certified z z 1 (seedTick z)) = true := by decide +kernel
  exact certified_height g gb v v 1 _ (by decide) _ (by simp) (List.all_eq_true.mp all _ hv)

set_option maxRecDepth 4096 in
theorem value_tests :
    (List.range 112).all (fun k => certified (value false k) (value false k) 1 (valueTick false k) &&
      certified (value true k) (value true k) 1 (valueTick true k)) = true := by decide +kernel

theorem value_approx (g : Roots) (gb : BarkerGrid.box scale (lowerUnit,upperUnit) (mesh g))
    (e : Bool) (k : ℕ) (hk : k<112) :
    (valueTick e k:ℝ) ≤ height g (value e k) ∧ height g (value e k) ≤ (valueTick e k:ℝ)+1 := by
  have pair := Bool.and_eq_true_iff.mp (List.all_eq_true.mp value_tests k (List.mem_range.mpr hk))
  cases e
  · exact certified_height g gb _ _ 1 _ (by decide) _ (by simp) pair.1
  · exact certified_height g gb _ _ 1 _ (by decide) _ (by simp) pair.2

end Barker065026

namespace Barker065026
open BarkerSearch Finset

def packed : List Row := [
  ⟨-55944177624530494933368479054,32473014924301601569460936118,-67457097715682092652001283526,318474380793391414138391722,-17207460978149902653729607899,41341521349673462440906789153⟩,
  ⟨-10568362730379552996202987346,-12915203829457100165469646809,-11512920091151597718632804472,318474380793391414138391722,-17207460978149902653729607899,8868506425371860871445853035⟩,
  ⟨-84811434870589143928488974,6754495131195096635590708699,-944557360772044722429817126,318474380793391414138391722,-4292257148692802488259961090,8868506425371860871445853035⟩,
  ⟨-689162023846329099315518441,-3256181229038403184623308398,-859745925901455578501328152,318474380793391414138391722,-4292257148692802488259961090,2114011294176764235855144336⟩,
  ⟨236769163657690621719082042,1605533452868685209021418209,-170583902055126479185809711,318474380793391414138391722,-1036075919654399303636652692,2114011294176764235855144336⟩,
  ⟨-130221474088115474668120170,-786623620260913673711581209,-170583902055126479185809711,81705217135700792419309680,-1036075919654399303636652692,508477841308079026833726127⟩,
  ⟨61940583947395949470833901,386087300893378909260388164,-40362427967011004517689541,81705217135700792419309680,-249452299393485629925071483,508477841308079026833726127⟩,
  ⟨-30660072938265687232197013,-189404599136713874789113216,-40362427967011004517689541,19764633188304842948475779,-249452299393485629925071483,122390540414700117573337963⟩,
  ⟨15005137620461201198592153,92929517632179357328357863,-9702355028745317285492528,19764633188304842948475779,-60047700256771755135958267,122390540414700117573337963⟩,
  ⟨-7367118764282915189502951,-45593347621861359218103219,-9702355028745317285492528,4759495567843641749883626,-60047700256771755135958267,29461022782520760244980100⟩,
  ⟨3613781197853603951754489,22369336048391880457974661,-2335236264462402095989577,4759495567843641749883626,-14454352634910395917855048,29461022782520760244980100⟩,
  ⟨-1773116585306298581858549,-10974983790945009809275486,-2335236264462402095989577,1145714369990037798129137,-14454352634910395917855048,7091686734128879787005439⟩,
  ⟨869923892974786630461646,5384616599484173163731629,-562119679156103514131028,1145714369990037798129137,-3479368843965386108579562,7091686734128879787005439⟩,
  ⟨-426809553804137631194887,-2641835164915617213566235,-562119679156103514131028,275790477015251167667491,-3479368843965386108579562,1707070134644706623273810⟩,
  ⟨209403763529948919151597,1296154010041649174798687,-135310125351965882936141,275790477015251167667491,-837533679049768895013327,1707070134644706623273810⟩,
  ⟨-102739050772620517546251,-635927381734288434161167,-135310125351965882936141,66386713485302248515894,-837533679049768895013327,410916124603057448475123⟩,
  ⟨50406484733023010631507,312002754250391017637540,-32571074579345365389890,66386713485302248515894,-201606297315480460852160,410916124603057448475123⟩,
  ⟨-24730752560709379788225,-153076787071796407985770,-32571074579345365389890,15980228752279237884387,-201606297315480460852160,98913370352666430837583⟩,
  ⟨12133559837215902015639,75103511768694178129253,-7840322018635985601665,15980228752279237884387,-48529510243684052866390,98913370352666430837583⟩,
  ⟨-5953044720753943547227,-36847765188829096315010,-7840322018635985601665,3846668915063335868748,-48529510243684052866390,23809858583972252708330⟩,
  ⟨2920720860567553653989,18078486136534045724054,-1887277297882042054438,3846668915063335868748,-11681745054854956551380,23809858583972252708330⟩,
  ⟨-1432982743148891618281,-8869782459863388234859,-1887277297882042054438,925948054495782214759,-11681745054854956551380,5731372447438206984276⟩,
  ⟨703059155435502129112,4351749380312019575341,-454294554733150436157,925948054495782214759,-2811962594991568316521,5731372447438206984276⟩,
  ⟨-344939377992993118765,-2135083104902417143418,-454294554733150436157,222888899060280085647,-2811962594991568316521,1379623067126187408935⟩,
  ⟨169236363064880020544,1047528123943049839976,-109355176740157317392,222888899060280085647,-676879490089151173103,1379623067126187408935⟩,
  ⟨-83031826492326588795,-513944945751435904254,-109355176740157317392,53652535995400065103,-676879490089151173103,332094943183137568959⟩,
  ⟨40737605593440850540,252154955287168923609,-26323350247830728597,53652535995400065103,-162934544337715268849,332094943183137568959⟩,
  ⟨-19986944519943447187,-123713876364557536555,-26323350247830728597,12914930401959214563,-162934544337715268849,79939987895968645350⟩,
  ⟨9806122510721811199,60697293010147524096,-6336405727887281410,12914930401959214563,-39220667973157732294,79939987895968645350⟩,
  ⟨-4811142523530640623,-29779693976424739876,-6336405727887281410,3108807891237403364,-39220667973157732294,19242694885821121254⟩,
  ⟨2360473505854021468,14610703860872085836,-1525263204356640787,3108807891237403364,-9440973996732992418,19242694885821121254⟩,
  ⟨-1158110603580861137,-7168396944552066145,-1525263204356640787,748334385383381896,-9440973996732992418,4631991024949035418⟩,
  ⟨568199628930413718,3517004741452140830,-367152600775779650,748334385383381896,-2272577052180926273,4631991024949035418⟩,
  ⟨-278773734838815410,-1725535352893672978,-367152600775779650,180134756452968178,-2272577052180926273,1114986283496894588⟩,
  ⟨136773752179796609,846593187376880477,-88378865936964240,180134756452968178,-547041699287253295,1114986283496894588⟩,
  ⟨-67104812783588958,-415360962446272246,-88378865936964240,43361004273171569,-547041699287253295,268393096120014111⟩,
  ⟨32923392295335956,203787051085122556,-21274053153375282,43361004273171569,-131680736840981049,268393096120014111⟩,
  ⟨-16153085229941632,-99983305954860314,-21274053153375282,10437611977835613,-131680736840981049,64606045034891555⟩,
  ⟨7925129953352996,49054448829957811,-5120967923433650,10437611977835613,-31697430886120735,64606045034891555⟩,
  ⟨-3888277928547762,-24067407323952181,-5120967923433650,2512482024482617,-31697430886120735,15551596204933744⟩,
  ⟨1907691777752513,11808105260848047,-1232689994885888,2512482024482617,-7630023562168554,15551596204933744⟩,
  ⟨-935963937193087,-5793368100456074,-1232689994885888,604790246730104,-7630023562168554,3743490944085697⟩,
  ⟨459208611130070,2842379298452453,-296726057692801,604790246730104,-1836655461712480,3743490944085697⟩,
  ⟨-225299864830695,-1394546304702277,-296726057692801,145581635600034,-1836655461712480,901111645633244⟩,
  ⟨110538060181001,684201224311480,-71426192862106,145581635600034,-442109157010203,901111645633244⟩,
  ⟨-54232889832226,-335687179243052,-71426192862106,35043575419033,-442109157010203,216910421321764⟩,
  ⟨26608087157838,164696990160393,-17193303029880,35043575419033,-106421977767151,216910421321764⟩,
  ⟨-13054629845271,-80804690334191,-17193303029880,8435488261195,-106421977767151,52213431161371⟩,
  ⟨6404945961959,39644913811998,-4138673184609,8435488261195,-25617287432960,52213431161371⟩,
  ⟨-3142435539103,-19450841091780,-4138673184609,2030542299236,-25617287432960,12568517349373⟩,
  ⟨1541761815957,9543096019120,-996237645506,2030542299236,-6166446341180,12568517349373⟩,
  ⟨-756429039694,-4682094784510,-996237645506,488780483279,-6166446341180,3025421330253⟩,
  ⟨371124051828,2297159279044,-239808605812,488780483279,-1484351556670,3025421330253⟩,
  ⟨-182083255160,-1127046972812,-239808605812,117656431451,-1484351556670,728262051209⟩,
  ⟨89334850831,552958991791,-57725350652,117656431451,-357304583858,728262051209⟩,
  ⟨-43830035694,-271296276002,-57725350652,28321580620,-357304583858,175303059418⟩,
  ⟨21504172348,133105113516,-13895314958,28321580620,-86008307856,175303059418⟩,
  ⟨-10550514528,-65304881827,-13895314958,6817408272,-86008307856,42197945902⟩,
  ⟨5176360895,32040298661,-3344800430,6817408272,-20703426029,42197945902⟩,
  ⟨-2539659278,-15719816185,-3344800430,1641047377,-20703426029,10157647241⟩,
  ⟨1246023873,7712556724,-805141152,1641047377,-4983609844,10157647241⟩,
  ⟨-611332199,-3783983892,-805141152,395023504,-4983609844,2445090517⟩,
  ⟨299935712,1856522370,-193808953,395023504,-1199625952,2445090517⟩,
  ⟨-147156377,-910858876,-193808953,95087792,-1199625952,588568147⟩,
  ⟨72198803,446891405,-46652576,95087792,-288767076,588568147⟩,
  ⟨-35422638,-219256719,-46652576,22888989,-288767076,141676742⟩,
  ⟨17379281,107573133,-11229938,22888989,-69510357,141676742⟩,
  ⟨-8526734,-52778219,-11229938,5509708,-69510357,34103609⟩,
  ⟨4183441,25894387,-2703204,5509708,-16732138,34103609⟩,
  ⟨-2052506,-12704470,-2703204,1326267,-16732138,8209222⟩,
  ⟨1007014,6233148,-650698,1326267,-4027668,8209222⟩,
  ⟨-494067,-3058147,-650698,319253,-4027668,1976074⟩,
  ⟨242403,1500407,-156631,319253,-969521,1976074⟩,
  ⟨-118929,-736140,-156631,76850,-969521,475667⟩,
  ⟨58350,361169,-37702,76850,-233381,475667⟩,
  ⟨-28628,-177200,-37702,18500,-233381,114498⟩,
  ⟨14046,86938,-9074,18500,-56181,114498⟩,
  ⟨-6891,-42655,-9074,4454,-56181,27560⟩,
  ⟨3381,20927,-2183,4454,-13526,27560⟩,
  ⟨-1659,-10268,-2183,1073,-13526,6633⟩,
  ⟨814,5037,-524,1073,-3258,6633⟩,
  ⟨-399,-2472,-524,259,-3258,1596⟩,
  ⟨196,1212,-125,259,-786,1596⟩,
  ⟨-96,-595,-125,63,-786,384⟩,
  ⟨47,292,-29,63,-191,384⟩,
  ⟨-23,-144,-29,16,-191,92⟩,
  ⟨12,70,-6,16,-47,92⟩,
  ⟨-5,-35,-6,4,-47,22⟩,
  ⟨3,17,-1,4,-12,22⟩,
  ⟨-1,-9,-1,1,-12,5⟩,
  ⟨1,4,0,1,-3,5⟩,
  ⟨0,-2,0,0,-3,1⟩,
  ⟨0,1,0,0,-1,1⟩,
  ⟨0,-1,0,0,-1,0⟩,
  ⟨0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0⟩]

set_option maxRecDepth 10000 in
theorem packed_eq : packed = rows ((List.range 112).map fun k => (delta false k,delta true k)) := by decide +kernel

def seedWeights : List ℤ := [24950698710953314469624670670000,49901397421906628939249341340001,79091843647305386584112621805751,101985053844254415731204004928879,115867456648064793957189436133693,146776054348710967757944383338534,151353163744882577551059272576605,186118030871578008705362700757191,195118929156956852198276221951558,228920806399462145932032680527759,231907281938170248328228245638960,259188289490821603468903331983453,271300028001760311908121212687113,302569749658680376085237705546673,311479926221565932306287356629557]
theorem seedWeights_eq : seedWeights = smallSeeds.map (fun z => (seedTick z:ℤ)) := by rfl

def checkPair (cap s : ℕ) (base : ℤ) (r e : ℕ) : Bool :=
  let o := r-e
  let B := base+(o:ℤ)*amplitudeTick false+(e:ℤ)*amplitudeTick true
  let tol : ℤ := 3*cap+4
  safe ticks tol packed o e (B-amplitudeTick false) && safe ticks tol packed o e (B-amplitudeTick true)

def checkSeed (cap s : ℕ) (base : ℤ) : Bool :=
  if cap<s then true else
    (List.range (cap-s+1)).all (fun r => if s+r<2 then true else
      (List.range (r+1)).all (checkPair cap s base r))

end Barker065026

namespace Barker065026
open Finset

theorem error_sum_one (s : Finset ℕ) (a b : ℕ → ℝ) (ok : ∀ i∈s,|a i-b i|≤1) :
    |(∑i∈s,a i)-(∑i∈s,b i)| ≤ s.card := by
  rw [←sum_sub_distrib]
  calc _ ≤ ∑i∈s,|a i-b i| := by simpa only [Real.norm_eq_abs] using norm_sum_le s (fun i => a i-b i)
       _ ≤ ∑_i∈s,(1:ℝ) := sum_le_sum ok
       _ = _ := by simp

theorem tick_individual (g : Roots) (e : Bool) (k : ℕ)
    (ha : (amplitudeTick e:ℝ) ≤ height g (amp e g.L) ∧ height g (amp e g.L) ≤ (amplitudeTick e:ℝ)+1)
    (hv : (valueTick e k:ℝ) ≤ height g (value e k) ∧ height g (value e k) ≤ (valueTick e k:ℝ)+1) :
    |(ticks:ℝ)*error g e k - (delta e k:ℝ)| ≤ 1 := by
  have id : (ticks:ℝ)*error g e k = height g (value e k) - (k:ℝ)*ticks - height g (amp e g.L) := by
    unfold height error; ring
  rw [id]; unfold delta; push_cast
  apply abs_le.mpr; constructor <;> linarith

theorem ticks_late (g : Roots) (acc : Accurate g) (e : Bool) (s : Finset ℕ)
    (hs : ∀ k∈s,112≤k) : |(ticks:ℝ)*(∑i∈s,error g e i)| ≤ 1 := by
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg ticks)]
  calc _ ≤ (ticks:ℝ)*((1/225:ℝ)*(1/2:ℝ)^112) :=
         mul_le_mul_of_nonneg_left (sum_error g acc e s 112 hs) (Nat.cast_nonneg _)
       _ ≤ _ := by norm_num [ticks]

theorem tick_set (g : Roots) (acc : Accurate g) (e : Bool) (s : Finset ℕ)
    (ha : (amplitudeTick e:ℝ) ≤ height g (amp e g.L) ∧ height g (amp e g.L) ≤ (amplitudeTick e:ℝ)+1)
    (gb : BarkerGrid.box scale (lowerUnit,upperUnit) (mesh g)) :
    |(ticks:ℝ)*(∑i∈s,error g e i) - ((∑i∈s∩range 112,delta e i:ℤ):ℝ)| ≤ (s.card:ℝ)+1 := by
  let a := s.filter (·<112)
  let b := s.filter (112≤·)
  have eq : s∩range 112=a := by ext k; simp [a]
  have piece : (∑i∈a,error g e i)+(∑i∈b,error g e i)=∑i∈s,error g e i := by
    simpa [a,b] using s.sum_filter_add_sum_filter_not (fun k => k<112) (error g e)
  have h1 := error_sum_one a (fun k => (ticks:ℝ)*error g e k) (fun k => (delta e k:ℝ))
    (fun k hk => tick_individual g e k ha (value_approx g gb e k (mem_filter.mp hk).2))
  rw [←mul_sum] at h1
  have h2 := ticks_late g acc e b (fun i hi => (mem_filter.mp hi).2)
  have ac : (a.card:ℝ) ≤ s.card := by exact_mod_cast card_le_card (filter_subset _ s)
  rw [eq,←piece]; push_cast
  apply abs_le.mpr
  have aa := abs_le.mp h1; have bb := abs_le.mp h2
  constructor <;> linarith

theorem integer_close (g : Roots) (acc : Accurate g)
    (gb : BarkerGrid.box scale (lowerUnit,upperUnit) (mesh g))
    (ha : ∀ e, (amplitudeTick e:ℝ) ≤ height g (amp e g.L) ∧ height g (amp e g.L) ≤ (amplitudeTick e:ℝ)+1)
    (pre odd even : Finset ℕ) (hp : pre ⊆ smallSeeds.toFinset) (q : Bool) (t : ℕ) (ht : 112≤t)
    (hit : (∏a∈pre,a)*(∏k∈odd,value false k)*(∏k∈even,value true k)=value q t) :
    ∃j : ℤ, |j*ticks-((∑a∈pre,(seedTick a:ℤ)) + (odd.card:ℤ)*amplitudeTick false +
      (even.card:ℤ)*amplitudeTick true-amplitudeTick q+
      (∑k∈odd∩range 112,delta false k)+(∑k∈even∩range 112,delta true k))| ≤
      3*(pre.card+odd.card+even.card:ℕ)+4 := by
  let j := (t:ℤ)-(∑k∈odd,(k:ℤ))-(∑k∈even,(k:ℤ))
  have sp : ∀ i∈pre,0 < i := by
    have good : smallSeeds.all (fun k => decide (0 < k))=true := by decide
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp good i (List.mem_toFinset.mp (hp hi)))
  have logeq := log_from_hit g acc pre odd even sp q t hit
  have eq : (j:ℝ)*ticks = (∑a∈pre,height g a)+(odd.card:ℝ)*height g (amp false g.L)+
      (even.card:ℝ)*height g (amp true g.L)-height g (amp q g.L)+
      (ticks:ℝ)*(∑k∈odd,error g false k)+(ticks:ℝ)*(∑k∈even,error g true k)-
      (ticks:ℝ)*error g q t := by
    dsimp only [j,height]; push_cast
    rw [←mul_sum]
    linear_combination -(ticks:ℝ)*logeq
  have hpre := error_sum_one pre (fun k => height g k) (fun k => (seedTick k:ℝ)) (by
    intro k hk
    have hh := seed_approx g gb k (List.mem_toFinset.mp (hp hk))
    exact abs_le.mpr ⟨by linarith,by linarith⟩)
  have ampB (e : Bool) (n : ℕ) :
      |(n:ℝ)*height g (amp e g.L) - (n:ℝ)*(amplitudeTick e:ℝ)| ≤ n := by
    have hh := ha e
    rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
    simpa using mul_le_mul_of_nonneg_left (show |height g (amp e g.L)-(amplitudeTick e:ℝ)| ≤ 1 by
      apply abs_le.mpr; constructor <;> linarith) (Nat.cast_nonneg n)
  have h0 := abs_le.mp (ampB false odd.card)
  have h1 := abs_le.mp (ampB true even.card)
  have out := ha q
  have p0 := abs_le.mp hpre
  have x0 := abs_le.mp (tick_set g acc false odd (ha false) gb)
  have x1 := abs_le.mp (tick_set g acc true even (ha true) gb)
  have outE := abs_le.mp (ticks_late g acc q {t} (by simpa using ht))
  simp only [sum_singleton] at outE
  push_cast at x0 x1
  refine ⟨j,?_⟩
  apply (Int.cast_le (R:=ℝ)).mp
  push_cast
  apply abs_le.mpr; constructor <;> linarith

end Barker065026

namespace Barker065026
open Finset

def priorProduct (q : Bool) (t : ℕ) : ℕ :=
  (∏a∈smallSeeds.toFinset,a)*(∏k∈range (t+q.toNat),value false k)*(∏k∈range t,value true k)

set_option maxRecDepth 4096 in
theorem early_check : (List.range 112).all (fun k =>
    decide (priorProduct false k % value false k ≠ 0) &&
    decide (priorProduct true k % value true k ≠ 0))=true := by decide +kernel

theorem early_exclusion (q : Bool) (t : ℕ) (ht : t<112) (p o e : Finset ℕ)
    (hp : p ⊆ smallSeeds.toFinset) (ho : o ⊆ range (t+q.toNat)) (he : e ⊆ range t) :
    (∏a∈p,a)*(∏k∈o,value false k)*(∏k∈e,value true k) ≠ value q t := by
  intro hit
  have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp early_check t (List.mem_range.mpr ht))
  have nz : priorProduct q t % value q t ≠ 0 := by
    cases q
    · exact of_decide_eq_true ok.1
    · exact of_decide_eq_true ok.2
  apply nz
  apply Nat.mod_eq_zero_of_dvd
  rw [←hit]; unfold priorProduct
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Finset.prod_dvd_prod_of_subset _ _ _ hp)
    (Finset.prod_dvd_prod_of_subset _ _ _ ho)) (Finset.prod_dvd_prod_of_subset _ _ _ he)

theorem b_value (q : Bool) (t : ℕ) : value q t=b (17+2*t+q.toNat) := by
  cases q
  · simpa [value] using (bx t).symm
  · simpa [value,show 17+2*t+1=18+2*t by omega] using (byval t).symm

theorem low_arity {z : ℕ} (hz : 1<z) (p o e : Finset ℕ) (f g : ℕ → ℕ)
    (hp : ∀ a∈p,a<z) (ho : ∀ k∈o,f k<z) (he : ∀ k∈e,g k<z)
    (card : p.card+o.card+e.card<2) : (∏a∈p,a)*(∏k∈o,f k)*(∏k∈e,g k)<z := by
  have single (v : Finset ℕ) (h : ℕ → ℕ) (hv : ∀k∈v,h k<z) (hc : v.card<2) :
      (∏k∈v,h k)<z := by
    by_cases zero : v.card=0
    · simpa [Finset.card_eq_zero.mp zero] using hz
    · obtain ⟨a,ea⟩ := Finset.card_eq_one.mp (by omega : v.card=1)
      simpa [ea] using hv a (by simp [ea])
  by_cases pp : p.card=0
  · have ep := card_eq_zero.mp pp
    by_cases oo : o.card=0
    · simpa [ep,card_eq_zero.mp oo] using single e g he (by omega)
    · have ee : e.card=0 := by omega
      simpa [ep,card_eq_zero.mp ee] using single o f ho (by omega)
  · have oo : o.card=0 := by omega
    have ee : e.card=0 := by omega
    simpa [card_eq_zero.mp oo,card_eq_zero.mp ee] using single p id hp (by omega)

theorem singleton_exclusion (q : Bool) (t : ℕ) (p o e : Finset ℕ)
    (hp : p ⊆ smallSeeds.toFinset) (ho : o ⊆ range (t+q.toNat)) (he : e ⊆ range t)
    (small : p.card+o.card+e.card<2) :
    (∏a∈p,a)*(∏k∈o,value false k)*(∏k∈e,value true k) ≠ value q t := by
  have lo : 5728 < value q t := by
    rw [b_value,←show b 16=5728 by decide]; apply strict_b; omega
  apply ne_of_lt (low_arity (by omega : 1<value q t) p o e _ _ ?_ ?_ ?_ small)
  · intro a ha
    have all : smallSeeds.all (fun z => decide (z≤5728))=true := by decide
    exact lt_of_le_of_lt (of_decide_eq_true (List.all_eq_true.mp all a (List.mem_toFinset.mp (hp ha)))) lo
  · intro k hk; rw [b_value,b_value]; apply strict_b
    have h := mem_range.mp (ho hk)
    cases q <;> simp_all <;> omega
  · intro k hk; rw [b_value,b_value]; apply strict_b
    have h := mem_range.mp (he hk)
    cases q <;> simp_all <;> omega

end Barker065026

namespace Barker065026
open BarkerSearch Finset

theorem checked_pair {cap s : ℕ} {base : ℤ} (test : checkSeed cap s base=true)
    (o e : ℕ) (low : 2 ≤ s+o+e) (top : s+o+e ≤ cap) (q : Bool) :
    safe ticks (3*(cap:ℤ)+4) packed o e
      (base+(o:ℤ)*amplitudeTick false+(e:ℤ)*amplitudeTick true-amplitudeTick q)=true := by
  have ns : ¬ cap < s := by omega
  simp only [checkSeed,ns,if_false] at test
  have r := List.all_eq_true.mp test (o+e) (List.mem_range.mpr (by omega))
  have ns' : ¬ s+(o+e) < 2 := by omega
  simp only [ns',if_false] at r
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp r e (List.mem_range.mpr (by omega)))
  have hh : o+e-e=o := by omega
  cases q
  · simpa [hh] using h.1
  · simpa [hh] using h.2

set_option maxRecDepth 10000 in
theorem capped_partial (cap rem : ℕ) (all : enumerate (fun n z => if n%4=rem then checkSeed cap n z else true) seedWeights 0 0=true)
    (g : Roots) (acc : Accurate g) (gb : BarkerGrid.box scale (lowerUnit,upperUnit) (mesh g))
    (ha : ∀ e, (amplitudeTick e:ℝ) ≤ height g (amp e g.L) ∧ height g (amp e g.L) ≤ (amplitudeTick e:ℝ)+1)
    (q : Bool) (t : ℕ) (p o e : Finset ℕ) (hp : p ⊆ smallSeeds.toFinset)
    (ho : o ⊆ range (t+q.toNat)) (he : e ⊆ range t) (size : p.card+o.card+e.card ≤ cap) (residue : p.card%4=rem) :
    (∏a∈p,a)*(∏k∈o,value false k)*(∏k∈e,value true k) ≠ value q t := by
  by_cases small : t < 112
  · exact early_exclusion q t small p o e hp ho he
  by_cases single : p.card+o.card+e.card < 2
  · exact singleton_exclusion q t p o e hp ho he single
  intro hit
  obtain ⟨j,jh⟩ := integer_close g acc gb ha p o e hp q t (by omega) hit
  have proposal := chosen_sub smallSeeds (fun z => (seedTick z:ℤ)) p hp (by decide)
  rw [←seedWeights_eq] at proposal
  have htest := enumerate_sound (fun n z => if n%4=rem then checkSeed cap n z else true) proposal 0 0 all
  simp only [zero_add,residue,if_true] at htest
  have certified := checked_pair htest o.card e.card (by omega) size q
  let xs := (List.range 112).map fun k => (delta false k,delta true k)
  have re : (List.range 112).toFinset=range 112 := by ext k; simp
  have op : Pick (xs.map Prod.fst) o.card (∑k∈o∩range 112,delta false k) := by
    simpa [xs,List.map_map,Function.comp_def,re] using pick_inter (List.range 112) (delta false) o (List.nodup_range)
  have ep : Pick (xs.map Prod.snd) e.card (∑k∈e∩range 112,delta true k) := by
    simpa [xs,List.map_map,Function.comp_def,re] using pick_inter (List.range 112) (delta true) e (List.nodup_range)
  have enlarged : (3*(p.card+o.card+e.card:ℕ)+4 : ℤ) ≤ 3*(cap:ℤ)+4 := by exact_mod_cast (by omega : 3*(p.card+o.card+e.card)+4 ≤ 3*cap+4)
  have impossible := safe_sound (period:=(ticks:ℤ)) (by decide) xs _ _ _ _ _ j op ep (jh.trans enlarged)
  rw [packed_eq] at certified
  change safe _ _ (rows xs) _ _ _ =true at certified
  rw [impossible] at certified
  contradiction

end Barker065026
namespace Barker065026
open Finset

theorem lattice_separation (u : ℝ)
    (approx : -(369/1000000000:ℝ) ≤ 5914*u-1237 ∧ 5914*u-1237 ≤ -(367/1000000000:ℝ))
    (d j : ℤ) (near : |(d:ℝ)*u-j| ≤ (1/45:ℝ)*(1/2:ℝ)^16) :
    d=0 ∨ 2700000 ≤ |d| := by
  by_contra! bad
  have ds : |(d:ℝ)| ≤ 2700000 := by exact_mod_cast bad.2.le
  have au : |5914*u-1237| ≤ (369/1000000000:ℝ) := abs_le.mpr ⟨approx.1,by linarith⟩
  have det : |((5914*j-1237*d:ℤ):ℝ)| < 1 := by
    push_cast
    rw [show (5914:ℝ)*j-1237*d=(d:ℝ)*(5914*u-1237)-5914*((d:ℝ)*u-j) by ring]
    calc _ ≤ |(d:ℝ)*(5914*u-1237)|+|5914*((d:ℝ)*u-j)| := abs_sub _ _
         _ ≤ 2700000*(369/1000000000:ℝ)+5914*((1/45:ℝ)*(1/2:ℝ)^16) := by
           rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5914)]
           exact add_le_add (mul_le_mul ds au (abs_nonneg _) (by norm_num)) (mul_le_mul_of_nonneg_left near (by norm_num))
         _ < _ := by norm_num
  have di : |5914*j-1237*d| < 1 := by exact_mod_cast det
  have de : 5914*j-1237*d=0 := by have h := abs_lt.mp di; omega
  let m : ℤ := 283*d-1353*j
  have id : d=5914*m := by dsimp [m]; omega
  have ij : j=1237*m := by dsimp [m]; omega
  have nz : m≠0 := by omega
  have om : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast (show 1 ≤ |m| from (abs_pos.mpr nz : 0 < |m|))
  have bound : (367/1000000000:ℝ) ≤ |5914*u-1237| := by linarith [neg_le_abs (5914*u-1237)]
  have eq : (d:ℝ)*u-j=(m:ℝ)*(5914*u-1237) := by
    have rd : (d:ℝ)=5914*m := by exact_mod_cast id
    have rj : (j:ℝ)=1237*m := by exact_mod_cast ij
    rw [rd,rj]; ring
  rw [eq,abs_mul] at near
  have bound' := mul_le_mul om bound (by norm_num : (0:ℝ)≤367/1000000000) (abs_nonneg (m:ℝ))
  norm_num at near bound'; linarith

theorem mix_separation (g : Roots) (u : ℝ)
    (defu : u=levelLog g (amp true g.L)-levelLog g (amp false g.L))
    (approx : -(369/1000000000:ℝ) ≤ 5914*u-1237 ∧ 5914*u-1237 ≤ -(367/1000000000:ℝ))
    (B : ℕ) (a b c d : ℕ) (q r : Bool) (same : a+b=c+d)
    (pass : ∀ (x y : ℕ) (o : Bool), (x=a ∧ y=b ∧ o=q) ∨ (x=c ∧ y=d ∧ o=r) →
      ∃ j : ℤ, |levelLog g B+(x:ℝ)*levelLog g (amp false g.L)+(y:ℝ)*levelLog g (amp true g.L)-
        levelLog g (amp o g.L)-(j:ℝ)| ≤ (1/90:ℝ)*(1/2:ℝ)^16) :
    (b:ℤ)-q.toNat=d-r.toNat ∨ 2700000 ≤ |((b:ℤ)-q.toNat)-((d:ℤ)-r.toNat)| := by
  obtain ⟨j,hj⟩ := pass a b q (Or.inl ⟨rfl,rfl,rfl⟩)
  obtain ⟨k,hk⟩ := pass c d r (Or.inr ⟨rfl,rfl,rfl⟩)
  let n : ℤ := ((b:ℤ)-q.toNat)-((d:ℤ)-r.toNat)
  have qamp (o : Bool) : levelLog g (amp o g.L)=levelLog g (amp false g.L)+(o.toNat:ℝ)*u := by
    cases o <;> simp [defu]
  have card : (a:ℝ)+b=c+d := by exact_mod_cast same
  have diff : (n:ℝ)*u-((j-k:ℤ):ℝ) =
      (levelLog g B+(a:ℝ)*levelLog g (amp false g.L)+(b:ℝ)*levelLog g (amp true g.L)-levelLog g (amp q g.L)-j)-
      (levelLog g B+(c:ℝ)*levelLog g (amp false g.L)+(d:ℝ)*levelLog g (amp true g.L)-levelLog g (amp r g.L)-k) := by
    rw [qamp q,qamp r]; dsimp only [n]; push_cast; rw [defu]
    linear_combination -(levelLog g (amp false g.L))*card
  have nn : |(n:ℝ)*u-((j-k:ℤ):ℝ)| ≤ (1/45:ℝ)*(1/2:ℝ)^16 := by
    rw [diff]
    exact (abs_sub _ _).trans (by linarith)
  rcases lattice_separation u approx n (j-k) nn with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr h

end Barker065026
namespace Barker065026
open Finset

theorem hits_spacing (g : Roots) (acc : Accurate g)
    (ha : ∀ e, (amplitudeTick e:ℝ) ≤ height g (amp e g.L) ∧ height g (amp e g.L) ≤ (amplitudeTick e:ℝ)+1)
    (B : ℕ) (bp : 0 < B) (O E V W : Finset ℕ) (q r : Bool) (t s : ℕ)
    (ht : 16 ≤ t) (hs : 16 ≤ s) (hO : ∀k∈O,16 ≤ k) (hE : ∀k∈E,16 ≤ k)
    (hV : ∀k∈V,16 ≤ k) (hW : ∀k∈W,16 ≤ k)
    (same : O.card+E.card=V.card+W.card)
    (x : B*(∏k∈O,value false k)*(∏k∈E,value true k)=value q t)
    (y : B*(∏k∈V,value false k)*(∏k∈W,value true k)=value r s) :
    (E.card:ℤ)-q.toNat=W.card-r.toNat ∨
      2700000 ≤ |((E.card:ℤ)-q.toNat)-((W.card:ℤ)-r.toNat)| := by
  let u := levelLog g (amp true g.L)-levelLog g (amp false g.L)
  have approx : -(369/1000000000:ℝ) ≤ 5914*u-1237 ∧ 5914*u-1237 ≤ -(367/1000000000:ℝ) := by
    have f := ha false; have b := ha true
    norm_num [height,ticks,amplitudeTick] at f b
    dsimp [u]; constructor <;> linarith
  apply mix_separation g u rfl approx B O.card E.card V.card W.card q r same
  intro a b z cond
  rcases cond with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have hit : (∏a∈({B} : Finset ℕ),a)*(∏i∈O,value false i)*(∏i∈E,value true i)=value z t := by simpa using x
    simpa using uniform_phase g acc {B} O E (by simpa) z t 16 hO hE ht hit
  · have hit : (∏a∈({B} : Finset ℕ),a)*(∏i∈V,value false i)*(∏i∈W,value true i)=value z s := by simpa using y
    simpa using uniform_phase g acc {B} V W (by simpa) z s 16 hV hW hs hit

end Barker065026
namespace Barker065026
open BarkerSearch

theorem enumerate_cons {f : ℕ → ℤ → Bool} {a : ℤ} {xs : List ℤ} {n : ℕ} {z : ℤ}
    (h : enumerate f xs n z=true) (t : enumerate f xs (n+1) (z+a)=true) :
    enumerate f (a::xs) n z=true := Bool.and_eq_true_iff.mpr ⟨h,t⟩

def uncheckedSeeds : List ℤ := [151353163744882577551059272576605,186118030871578008705362700757191,195118929156956852198276221951558,228920806399462145932032680527759,231907281938170248328228245638960,259188289490821603468903331983453,271300028001760311908121212687113,302569749658680376085237705546673,311479926221565932306287356629557]

def blockTest (n : ℕ) (z : ℤ) : Bool := if n%4=0 then checkSeed 10 n z else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment0 : enumerate blockTest uncheckedSeeds 0 0=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment1 : enumerate blockTest uncheckedSeeds 1 24950698710953314469624670670000=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment2 : enumerate blockTest uncheckedSeeds 1 49901397421906628939249341340001=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment3 : enumerate blockTest uncheckedSeeds 2 74852096132859943408874012010001=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment4 : enumerate blockTest uncheckedSeeds 1 79091843647305386584112621805751=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment5 : enumerate blockTest uncheckedSeeds 2 104042542358258701053737292475751=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment6 : enumerate blockTest uncheckedSeeds 2 128993241069212015523361963145752=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment7 : enumerate blockTest uncheckedSeeds 3 153943939780165329992986633815752=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment8 : enumerate blockTest uncheckedSeeds 1 101985053844254415731204004928879=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment9 : enumerate blockTest uncheckedSeeds 2 126935752555207730200828675598879=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment10 : enumerate blockTest uncheckedSeeds 2 151886451266161044670453346268880=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment11 : enumerate blockTest uncheckedSeeds 3 176837149977114359140078016938880=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment12 : enumerate blockTest uncheckedSeeds 2 181076897491559802315316626734630=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment13 : enumerate blockTest uncheckedSeeds 3 206027596202513116784941297404630=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment14 : enumerate blockTest uncheckedSeeds 3 230978294913466431254565968074631=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment15 : enumerate blockTest uncheckedSeeds 4 255928993624419745724190638744631=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment16 : enumerate blockTest uncheckedSeeds 1 115867456648064793957189436133693=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment17 : enumerate blockTest uncheckedSeeds 2 140818155359018108426814106803693=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment18 : enumerate blockTest uncheckedSeeds 2 165768854069971422896438777473694=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment19 : enumerate blockTest uncheckedSeeds 3 190719552780924737366063448143694=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment20 : enumerate blockTest uncheckedSeeds 2 194959300295370180541302057939444=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment21 : enumerate blockTest uncheckedSeeds 3 219909999006323495010926728609444=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment22 : enumerate blockTest uncheckedSeeds 3 244860697717276809480551399279445=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment23 : enumerate blockTest uncheckedSeeds 4 269811396428230123950176069949445=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment24 : enumerate blockTest uncheckedSeeds 2 217852510492319209688393441062572=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment25 : enumerate blockTest uncheckedSeeds 3 242803209203272524158018111732572=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment26 : enumerate blockTest uncheckedSeeds 3 267753907914225838627642782402573=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment27 : enumerate blockTest uncheckedSeeds 4 292704606625179153097267453072573=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment28 : enumerate blockTest uncheckedSeeds 3 296944354139624596272506062868323=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment29 : enumerate blockTest uncheckedSeeds 4 321895052850577910742130733538323=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment30 : enumerate blockTest uncheckedSeeds 4 346845751561531225211755404208324=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment31 : enumerate blockTest uncheckedSeeds 5 371796450272484539681380074878324=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment32 : enumerate blockTest uncheckedSeeds 1 146776054348710967757944383338534=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment33 : enumerate blockTest uncheckedSeeds 2 171726753059664282227569054008534=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment34 : enumerate blockTest uncheckedSeeds 2 196677451770617596697193724678535=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment35 : enumerate blockTest uncheckedSeeds 3 221628150481570911166818395348535=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment36 : enumerate blockTest uncheckedSeeds 2 225867897996016354342057005144285=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment37 : enumerate blockTest uncheckedSeeds 3 250818596706969668811681675814285=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment38 : enumerate blockTest uncheckedSeeds 3 275769295417922983281306346484286=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment39 : enumerate blockTest uncheckedSeeds 4 300719994128876297750931017154286=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment40 : enumerate blockTest uncheckedSeeds 2 248761108192965383489148388267413=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment41 : enumerate blockTest uncheckedSeeds 3 273711806903918697958773058937413=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment42 : enumerate blockTest uncheckedSeeds 3 298662505614872012428397729607414=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment43 : enumerate blockTest uncheckedSeeds 4 323613204325825326898022400277414=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment44 : enumerate blockTest uncheckedSeeds 3 327852951840270770073261010073164=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment45 : enumerate blockTest uncheckedSeeds 4 352803650551224084542885680743164=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment46 : enumerate blockTest uncheckedSeeds 4 377754349262177399012510351413165=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment47 : enumerate blockTest uncheckedSeeds 5 402705047973130713482135022083165=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment48 : enumerate blockTest uncheckedSeeds 2 262643510996775761715133819472227=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment49 : enumerate blockTest uncheckedSeeds 3 287594209707729076184758490142227=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment50 : enumerate blockTest uncheckedSeeds 3 312544908418682390654383160812228=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment51 : enumerate blockTest uncheckedSeeds 4 337495607129635705124007831482228=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment52 : enumerate blockTest uncheckedSeeds 3 341735354644081148299246441277978=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment53 : enumerate blockTest uncheckedSeeds 4 366686053355034462768871111947978=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment54 : enumerate blockTest uncheckedSeeds 4 391636752065987777238495782617979=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment55 : enumerate blockTest uncheckedSeeds 5 416587450776941091708120453287979=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment56 : enumerate blockTest uncheckedSeeds 3 364628564841030177446337824401106=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment57 : enumerate blockTest uncheckedSeeds 4 389579263551983491915962495071106=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment58 : enumerate blockTest uncheckedSeeds 4 414529962262936806385587165741107=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment59 : enumerate blockTest uncheckedSeeds 5 439480660973890120855211836411107=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment60 : enumerate blockTest uncheckedSeeds 4 443720408488335564030450446206857=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment61 : enumerate blockTest uncheckedSeeds 5 468671107199288878500075116876857=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment62 : enumerate blockTest uncheckedSeeds 5 493621805910242192969699787546858=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 100000000 in
theorem segment63 : enumerate blockTest uncheckedSeeds 6 518572504621195507439324458216858=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem all_certificates : enumerate blockTest seedWeights 0 0=true := by
  apply enumerate_cons
  · apply enumerate_cons
    · apply enumerate_cons
      · apply enumerate_cons
        · apply enumerate_cons
          · apply enumerate_cons
            · exact segment0
            · exact segment32
          · apply enumerate_cons
            · exact segment16
            · exact segment48
        · apply enumerate_cons
          · apply enumerate_cons
            · exact segment8
            · exact segment40
          · apply enumerate_cons
            · exact segment24
            · exact segment56
      · apply enumerate_cons
        · apply enumerate_cons
          · apply enumerate_cons
            · exact segment4
            · exact segment36
          · apply enumerate_cons
            · exact segment20
            · exact segment52
        · apply enumerate_cons
          · apply enumerate_cons
            · exact segment12
            · exact segment44
          · apply enumerate_cons
            · exact segment28
            · exact segment60
    · apply enumerate_cons
      · apply enumerate_cons
        · apply enumerate_cons
          · apply enumerate_cons
            · exact segment2
            · exact segment34
          · apply enumerate_cons
            · exact segment18
            · exact segment50
        · apply enumerate_cons
          · apply enumerate_cons
            · exact segment10
            · exact segment42
          · apply enumerate_cons
            · exact segment26
            · exact segment58
      · apply enumerate_cons
        · apply enumerate_cons
          · apply enumerate_cons
            · exact segment6
            · exact segment38
          · apply enumerate_cons
            · exact segment22
            · exact segment54
        · apply enumerate_cons
          · apply enumerate_cons
            · exact segment14
            · exact segment46
          · apply enumerate_cons
            · exact segment30
            · exact segment62
  · apply enumerate_cons
    · apply enumerate_cons
      · apply enumerate_cons
        · apply enumerate_cons
          · apply enumerate_cons
            · exact segment1
            · exact segment33
          · apply enumerate_cons
            · exact segment17
            · exact segment49
        · apply enumerate_cons
          · apply enumerate_cons
            · exact segment9
            · exact segment41
          · apply enumerate_cons
            · exact segment25
            · exact segment57
      · apply enumerate_cons
        · apply enumerate_cons
          · apply enumerate_cons
            · exact segment5
            · exact segment37
          · apply enumerate_cons
            · exact segment21
            · exact segment53
        · apply enumerate_cons
          · apply enumerate_cons
            · exact segment13
            · exact segment45
          · apply enumerate_cons
            · exact segment29
            · exact segment61
    · apply enumerate_cons
      · apply enumerate_cons
        · apply enumerate_cons
          · apply enumerate_cons
            · exact segment3
            · exact segment35
          · apply enumerate_cons
            · exact segment19
            · exact segment51
        · apply enumerate_cons
          · apply enumerate_cons
            · exact segment11
            · exact segment43
          · apply enumerate_cons
            · exact segment27
            · exact segment59
      · apply enumerate_cons
        · apply enumerate_cons
          · apply enumerate_cons
            · exact segment7
            · exact segment39
          · apply enumerate_cons
            · exact segment23
            · exact segment55
        · apply enumerate_cons
          · apply enumerate_cons
            · exact segment15
            · exact segment47
          · apply enumerate_cons
            · exact segment31
            · exact segment63

end Barker065026

open Barker065026

theorem OMA.solution : OMA.R_oeis_a065026_R2_H1_R1.H1 := by
  obtain ⟨g,acc,root⟩ := calibrated
  have gb := mesh_box g root
  intro q t p o e hp ho he residue cap
  exact capped_partial 10 0 all_certificates g acc gb (amplitude_approx g gb root) q t p o e hp ho he cap residue
