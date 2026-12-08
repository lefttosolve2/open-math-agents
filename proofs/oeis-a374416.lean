import OMAStatements.S_oeis_a374416
import Mathlib

/-!
# A practical number and two polygonal numbers

Somu and Tran proved representability of all sufficiently large integers
for any fixed polygonal order (https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.html).
Here an explicit construction handles all scales for the given order.

For D = 2^t and 1 ≤ q ≤ 2D, Dq is practical by two binary expansions.
It therefore suffices to choose small polygonal summands in a prescribed
residue class modulo D. At odd indices the polygonal polynomial is
F(x) = 2sx² + (s+2)x + 1, with s equal to the order minus two.
For D = BL, where B and L are powers of two near √D and L divides B,
first choose x,y modulo B with F(x)+F(y) equal to the desired low digit
and F'(y) congruent to C F'(x), with C equal to 9 or 13.
The changes from x,y to x+Bi,y+Bj then depend on i+Cj modulo L.
Representing the high digit by quotient and remainder on division by C
bounds both indices. The finite tables check the smaller powers of two
and the positive integers through 8192.
-/

namespace PolygonPractical
open Finset
def Practical (n : ℕ) : Prop := 0<n ∧ ∀ m : ℕ,m≤n → ∃ s ⊆ n.divisors, ∑ i ∈ s,i=m

lemma binary_sum (t m : ℕ) (lim : m<2*2^t) :
    ∃ s : Finset ℕ,(∀ x ∈ s, ∃ e≤t,x=2^e) ∧ ∑ x ∈ s,x=m := by
  induction t generalizing m with
  | zero =>
    norm_num at lim
    rcases (by omega : m=0 ∨ m=1) with rfl | rfl
    · exact ⟨∅,by simp,by simp⟩
    · exact ⟨{1},by simp,by simp⟩
  | succ t ih =>
    let d := 2^(t+1)
    have de : d=2*2^t := by simp [d,pow_succ']
    by_cases small : m<d
    · obtain ⟨s,valid,sum⟩ := ih m (de ▸ small)
      exact ⟨s,fun x hx => by obtain ⟨e,he,rfl⟩ := valid x hx; exact ⟨_,by omega,rfl⟩,sum⟩
    · obtain ⟨s,valid,sum⟩ := ih (m-d) (by change m<2*d at lim; omega)
      have fresh : d∉s := by
        intro mem
        obtain ⟨e,he,eq⟩ := valid d mem
        have le := Nat.pow_le_pow_right (by decide : 0<2) he
        have pos : 0<2^t := by positivity
        omega
      refine ⟨insert d s,?_,?_⟩
      · intro x h
        rcases Finset.mem_insert.mp h with rfl | mem
        · exact ⟨_,le_rfl,rfl⟩
        · obtain ⟨e,he,rfl⟩ := valid x mem
          exact ⟨e,by omega,rfl⟩
      · rw [Finset.sum_insert fresh,sum]; omega

lemma practical_two (t : ℕ) : Practical (2^t) := by
  have pos : 0<2^t := by positivity
  refine ⟨pos,?_⟩
  intro m lim
  obtain ⟨s,valid,sum⟩ := binary_sum t m (by omega)
  refine ⟨s,?_,sum⟩
  intro x hx
  obtain ⟨e,he,rfl⟩ := valid x hx
  exact Nat.mem_divisors.mpr ⟨pow_dvd_pow _ he,pos.ne'⟩

lemma practical_mul (t q : ℕ) (hq : 0<q) (lim : q≤2*2^t) : Practical (2^t*q) := by
  by_cases powQ : ∃ e : ℕ,q=2^e
  · obtain ⟨e,rfl⟩ := powQ
    simpa [pow_add] using practical_two (t+e)
  have dp : 0<2^t := by positivity
  have np := Nat.mul_pos dp hq
  refine ⟨np,?_⟩
  intro m le
  have quot : m/q≤2^t := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using le)
  obtain ⟨s,sv,hs⟩ := binary_sum t (m%q) ((Nat.mod_lt _ hq).trans_le lim)
  obtain ⟨u,uv,hu⟩ := binary_sum t (m/q) (by omega)
  let big := u.image (fun i => i*q)
  have split : Disjoint s big := by
    apply Finset.disjoint_left.mpr
    intro x xs xb
    obtain ⟨e,_,rfl⟩ := sv x xs
    obtain ⟨j,ju,eq⟩ := Finset.mem_image.mp xb
    have d : q∣2^e := eq ▸ dvd_mul_left q j
    obtain ⟨e',_,eq'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
    exact powQ ⟨e',eq'⟩
  refine ⟨s∪big,?_,?_⟩
  · intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_,np.ne'⟩
    rcases Finset.mem_union.mp hx with xs | xb
    · obtain ⟨e,he,rfl⟩ := sv x xs
      exact (pow_dvd_pow 2 he).trans (dvd_mul_right _ _)
    · obtain ⟨j,ju,rfl⟩ := Finset.mem_image.mp xb
      obtain ⟨e,he,rfl⟩ := uv j ju
      exact mul_dvd_mul_right (pow_dvd_pow _ he) q
  · rw [Finset.sum_union split,hs]
    have bs : ∑ x ∈ big,x=(m/q)*q := by
      rw [←hu,Finset.sum_mul]
      apply Finset.sum_image
      intro x _ y _ e
      exact Nat.eq_of_mul_eq_mul_right hq e
    rw [bs,Nat.mul_comm (m/q) q,Nat.mod_add_div]


lemma solve_quad (A E h : ℕ) (ea : Even A) (oe : Odd E) (target : ℤ) :
    ∃ x : ℕ, x < 2^h ∧ ∃ z : ℤ, target - (A*x^2+E*x : ℕ) = (2:ℤ)^h*z := by
  let f (x : ZMod (2^h)) := (A : ZMod (2^h))*x^2+E*x
  have inj : Function.Injective f := by
    intro x y eq
    let u := A*(x+y)+E
    have odd : Odd (A*(x+y).val+E) := (ea.mul_right _).add_odd oe
    have hu : IsUnit u := by
      simpa [u] using (ZMod.isUnit_iff_coprime (A*(x+y).val+E) (2^h)).mpr (odd.coprime_two_right.pow_right h)
    apply sub_eq_zero.mp
    apply hu.mul_right_cancel
    dsimp [u,f] at eq ⊢
    linear_combination eq
  obtain ⟨x,hx⟩ := (Finite.surjective_of_injective inj) (target : ZMod (2^h))
  refine ⟨x.val,x.val_lt,?_⟩
  have hcast : ((A*x.val^2+E*x.val : ℕ) : ZMod (2^h)) = target := by simpa [f] using hx
  have ideq := (ZMod.intCast_eq_intCast_iff ((A*x.val^2+E*x.val : ℕ) : ℤ) target (2^h)).mp (by simpa using hcast)
  obtain ⟨z,hz⟩ := ideq.dvd
  exact ⟨z,by simpa using hz⟩

def F (s x : ℕ) : ℕ := 2*s*x^2+(s+2)*x+1
def deriv (s x : ℕ) : ℕ := 4*s*x+(s+2)

lemma low_roots (s h n : ℕ) (hs : s=7 ∨ s=9) (hh : 0<h) :
    ∃ C x y : ℕ, (C=9 ∨ C=13) ∧ x<2^h ∧ y<2^h ∧
      ((2:ℤ)^h ∣ (n:ℤ)-F s x-F s y) ∧
      ((2:ℤ)^h ∣ (deriv s y:ℤ)-C*deriv s x) := by
  let K := 2+n%2
  let C := 1+4*K
  have range : C=9 ∨ C=13 := by dsimp [C,K]; omega
  have so : Odd s := by rcases hs with rfl | rfl <;> decide
  obtain ⟨k,hk,z,hz⟩ := solve_quad 0 s h (by decide) so (K*(s+2) : ℕ)
  push_cast at hz
  simp only [zero_mul,zero_add] at hz
  have be : Even ((2:ℤ)^h*z) := (Even.pow_of_ne_zero (by decide : Even (2:ℤ)) (by omega : h≠0)).mul_right _
  have parity : Even ((n:ℤ)-F s k-1) := by
    have rel := congrArg (fun v : ℤ => v%2) hz
    rw [Int.even_iff] at be ⊢
    rw [be] at rel
    rcases hs with rfl | rfl <;>
      simp [F,K,Int.add_emod,Int.sub_emod,Int.mul_emod] at rel ⊢ <;> omega
  obtain ⟨target,ht⟩ := parity
  let A := s*(1+C^2)
  let E := 2*s*C*k+(s+2)*(1+2*K)
  have ae : Even A := by
    apply Even.mul_left
    rcases range with c | c <;> rw [c] <;> decide
  have eo : Odd E := by
    apply Even.add_odd ((even_two.mul_right _).mul_right _ |>.mul_right _)
    apply Odd.mul (so.add_even (by decide : Even 2))
    exact ⟨K,by omega⟩
  obtain ⟨x,hx,w,hw⟩ := solve_quad A E h ae eo target
  let y := (C*x+k)%(2^h)
  have hy := Nat.mod_lt (C*x+k) (by positivity : 0<2^h)
  have hyz : (C*x+k : ℕ) = y+2^h*((C*x+k)/(2^h)) := (Nat.mod_add_div _ _).symm
  let q := (C*x+k)/(2^h)
  have hyInt : (C:ℤ)*x+k = y+(2:ℤ)^h*q := by exact_mod_cast hyz
  have hyy : (y:ℤ) = (C:ℤ)*x+k-(2:ℤ)^h*q := by linarith only [hyInt]
  refine ⟨C,x,y,range,hx,hy,?_,?_⟩
  · refine ⟨2*w+q*(2*s*((C:ℤ)*x+k+y)+(s+2)),?_⟩
    push_cast at hw ht ⊢
    dsimp [F] at ht ⊢
    dsimp [A,E,C] at hw hyy ⊢
    linear_combination 2*hw + ht - (2*(s:ℤ)*((1+4*(K:ℤ))*x+k+y)+(s+2))*hyy
  · refine ⟨-4*z-4*s*q,?_⟩
    dsimp [deriv,C] at hyy ⊢
    linear_combination -4*hz + 4*(s:ℤ)*hyy



lemma taylor (s x B i : ℕ) :
    (F s (x+B*i) : ℤ) = F s x+(B:ℤ)*i*deriv s x+2*s*(B:ℤ)^2*(i:ℤ)^2 := by
  simp [F,deriv]
  ring

lemma size_order (s x y D : ℕ) (hs : s≤9) (big : 16≤D)
    (x8 : 8*(x+1)≤D) (y11 : 11*(y+1)≤D) : 2*(F s x+F s y+D)≤D^2 := by
  have upper (v : ℕ) : F s v ≤ 18*(v+1)^2 := by
    unfold F
    have h := Nat.mul_le_mul_right (v^2) (Nat.mul_le_mul_left 2 hs)
    have h' := Nat.mul_le_mul_right v (Nat.add_le_add_right hs 2)
    nlinarith only [h,h',Nat.zero_le v]
  have xs := Nat.pow_le_pow_left x8 2
  have ys := Nat.pow_le_pow_left y11 2
  have ds := Nat.mul_le_mul_right D big
  nlinarith only [xs,ys,ds,upper x,upper y]

lemma big_cover (s h l n : ℕ) (hs : s=7 ∨ s=9) (hh : 0<h)
    (hl : l≤h) (large : 128≤2^l) :
    ∃ X Y : ℕ, ((2:ℤ)^h*2^l ∣ (n:ℤ)-F s X-F s Y) ∧
      2*(F s X+F s Y+2^h*2^l)≤(2^h*2^l)^2 := by
  let B := 2^h
  let L := 2^l
  obtain ⟨C,x,y,cs,hx,hy,⟨z,low⟩,⟨w,ratio⟩⟩ := low_roots s h n hs hh
  obtain ⟨m,hm⟩ := (pow_dvd_pow 2 hl : L∣B)
  have hmZ : (B:ℤ)=L*(m:ℤ) := by exact_mod_cast hm
  have so : Odd s := by rcases hs with rfl | rfl <;> decide
  have dOdd : Odd (deriv s x) := ((by decide : Even 4).mul_right s |>.mul_right x).add_odd (so.add_even (by decide))
  obtain ⟨q,hq,v,hv⟩ := solve_quad 0 (deriv s x) l (by decide) dOdd z
  simp only [zero_mul,zero_add,Nat.cast_mul] at hv
  let i := q%C
  let j := q/C
  have qeq : i+C*j=q := Nat.mod_add_div _ _
  have qZ : (i:ℤ)+C*(j:ℤ)=q := by exact_mod_cast qeq
  refine ⟨x+B*i,y+B*j,?_,?_⟩
  · refine ⟨v-(m:ℤ)*w*j-2*s*m*((i:ℤ)^2+(j:ℤ)^2),?_⟩
    rw [taylor,taylor]
    change (n:ℤ)-F s x-F s y=B*z at low
    change (deriv s y:ℤ)-C*deriv s x=B*w at ratio
    change z-(deriv s x:ℤ)*q=L*v at hv
    change _=(B:ℤ)*L*_ 
    calc
      _ = (B:ℤ)*(z-deriv s x*((i:ℤ)+C*j)-((deriv s y:ℤ)-C*deriv s x)*j-2*s*B*((i:ℤ)^2+(j:ℤ)^2)) := by linear_combination low
      _ = (B:ℤ)*(L*v-B*w*j-2*s*B*((i:ℤ)^2+(j:ℤ)^2)) := by rw [qZ,hv,ratio]
      _ = _ := by rw [hmZ]; ring
  · have ci : i<C := Nat.mod_lt _ (by omega)
    have Hx : x+B*i+1≤B*(i+1) := by change x<B at hx; rw [Nat.mul_add,Nat.mul_one]; omega
    have Hy : y+B*j+1≤B*(j+1) := by change y<B at hy; rw [Nat.mul_add,Nat.mul_one]; omega
    have size (k a : ℕ) (small : k*(a+1)≤L) (u : ℕ) (lm : u+1≤B*(a+1)) : k*(u+1)≤B*L := by
      calc
        _ ≤ k*(B*(a+1)) := Nat.mul_le_mul_left _ lm
        _ = B*(k*(a+1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ small
    have big : 16≤B*L := by
      have pos : 0<B := by dsimp [B]; positivity
      have le := Nat.le_mul_of_pos_left L pos
      change 128≤L at large
      omega
    change q<L at hq
    change 128≤L at large
    rcases cs with cc | cc
    · rw [cc] at ci qeq
      have kx := size 11 i (by omega) _ Hx
      have ky := size 8 j (by omega) _ Hy
      simpa only [Nat.add_comm (F s (y+B*j)) (F s (x+B*i))] using size_order s _ _ _ (by omega) big ky kx
    · rw [cc] at ci qeq
      have kx := size 8 i (by omega) _ Hx
      have ky := size 11 j (by omega) _ Hy
      exact size_order s _ _ _ (by omega) big kx ky

def P (s k : ℕ) := k*(s*k-(s-2))/2
def Rep (s n : ℕ) : Prop := ∃ p j k : ℕ, Practical p ∧ p+P s j+P s k=n

def practicalCheck (n : ℕ) : Prop := 0<n ∧ ∀ m : Fin (n+1),∃ u∈n.divisors.powerset,(∑ x ∈ u,x)=m.val
instance (n : ℕ) : Decidable (practicalCheck n) := by unfold practicalCheck; infer_instance
lemma practical_iff (n : ℕ) : Practical n ↔ practicalCheck n := by
  constructor
  · rintro ⟨h,r⟩
    exact ⟨h,fun m => by obtain ⟨u,sub,sm⟩ := r m (by omega); exact ⟨u,Finset.mem_powerset.mpr sub,sm⟩⟩
  · rintro ⟨h,r⟩
    exact ⟨h,fun m hm => by obtain ⟨u,sub,sm⟩ := r ⟨m,by omega⟩; exact ⟨u,Finset.mem_powerset.mp sub,sm⟩⟩

/-- Check 64 consecutive witnesses stored as digits of a natural number. -/
def block (test : ℕ → ℕ → Bool) (radix : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | len+1,start,w => test start (w%radix) && block test radix len (start+1) (w/radix)
def table (test : ℕ → ℕ → Bool) (radix len : ℕ) : List ℕ → ℕ → Bool
  | [],_ => true
  | w::ws,start => block test radix len start w && table test radix len ws (start+len)

lemma block_sound (test : ℕ → ℕ → Bool) (radix len start w n : ℕ)
    (ok : block test radix len start w=true) (lo : start≤n) (hi : n<start+len) :
    ∃ v,test n v=true := by
  induction len generalizing start w with
  | zero => omega
  | succ len ih =>
    simp only [block,Bool.and_eq_true] at ok
    by_cases e : n=start
    · exact ⟨_,e ▸ ok.1⟩
    · exact ih _ _ ok.2 (by omega) (by omega)

lemma table_sound (test : ℕ → ℕ → Bool) (radix len : ℕ) (ws : List ℕ) (start n : ℕ)
    (ok : table test radix len ws start=true) (lo : start≤n) (hi : n<start+len*ws.length) :
    ∃ v,test n v=true := by
  induction ws generalizing start with
  | nil => simp at hi; omega
  | cons w ws ih =>
    simp only [table,Bool.and_eq_true] at ok
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at hi
    by_cases small : n<start+len
    · exact block_sound _ _ _ _ _ _ ok.1 lo small
    · exact ih _ ok.2 (by omega) (by omega)

/-- A small-case witness stores two polygonal indices in base 32; the power of two is found from the remainder. -/
def smallTest (s bad n v : ℕ) : Bool :=
  let a := P s (v%32)+P s (v/32)
  let p := n-a
  let t := ((List.range 7).find? fun t => p%2^t=0 ∧ p≤2^(2*t+1)).getD 0
  let q := p/2^t
  decide (n=0 ∨ n=bad ∨ (p+a=n ∧ ((0<q ∧ q≤2*2^t ∧ 2^t*q=p) ∨ p=18 ∨ p=36 ∨ p=54)))

lemma small_sound {s bad n v : ℕ} (ok : smallTest s bad n v=true) (pos : 0<n) (ne : n≠bad) : Rep s n := by
  let a := P s (v%32)+P s (v/32)
  let p := n-a
  let t := ((List.range 7).find? fun t => p%2^t=0 ∧ p≤2^(2*t+1)).getD 0
  let q := p/2^t
  change decide (n=0 ∨ n=bad ∨ (p+a=n ∧ ((0<q ∧ q≤2*2^t ∧ 2^t*q=p) ∨ p=18 ∨ p=36 ∨ p=54)))=true at ok
  obtain ⟨eq,cases⟩ := ((of_decide_eq_true ok).resolve_left (by omega)).resolve_left ne
  refine ⟨p,v%32,v/32,?_,by simpa [a,Nat.add_assoc] using eq⟩
  rcases cases with ⟨qp,lim,eq⟩ | eq | eq | eq
  · exact eq ▸ practical_mul t q qp lim
  all_goals rw [eq,practical_iff]; decide +kernel

/-- A modular witness encodes its two polygonal indices in base 512. -/
def modTest (s D r code : ℕ) : Bool :=
  let v := P s (code%512)+P s (code/512)
  decide (v%D=r ∧ 2*(v+D)≤D^2)

def ModCover (s D : ℕ) : Prop :=
  ∀ r : ℕ,r<D → ∃ j k : ℕ, (P s j+P s k)%D=r ∧ 2*(P s j+P s k+D)≤D^2


lemma choose_scale (n : ℕ) (lo : 8192<n) :
    ∃ t : ℕ,7≤t ∧ n≤2*(2^t)^2 ∧ (2^t)^2<2*n := by
  have avail : ∃ t : ℕ,n≤2*(2^t)^2 := by
    refine ⟨n,?_⟩
    have gt := Nat.lt_two_pow_self (n := n)
    have high : 0<2^n := by positivity
    nlinarith only [gt,Nat.mul_le_mul_left (2^n) high]
  let t := Nat.find avail
  have top := Nat.find_spec avail
  change n≤2*(2^t)^2 at top
  have low : 7≤t := by
    by_contra! small
    have a := Nat.pow_le_pow_right (by decide : 0<2) (show t≤6 by omega)
    have b := Nat.pow_le_pow_left a 2
    norm_num at b
    omega
  refine ⟨t,low,top,?_⟩
  have nod := Nat.find_min avail (m := t-1) (by change t-1<t; omega)
  change ¬ n≤2*(2^(t-1))^2 at nod
  have e : 2^t=2^(t-1)*2 := by convert Nat.pow_succ 2 (t-1) using 2; omega
  rw [e]
  nlinarith only [nod]

lemma odd_index (s x : ℕ) (hs : 2 ≤ s) : P s (2*x+1)=F s x := by
  have sub : s*(2*x+1)-(s-2)=2*s*x+2 := by
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm s 2]
    omega
  unfold P
  rw [sub]
  have eq : (2*x+1)*(2*s*x+2)=F s x*2 := by unfold F; ring
  rw [eq,Nat.mul_div_cancel _ (by decide : 0<2)]

lemma assemble_rep (s n t j k : ℕ) (top : n≤2*(2^t)^2) (bottom : (2^t)^2<2*n)
    (cong : (2:ℤ)^t ∣ (n:ℤ)-P s j-P s k)
    (size : 2*(P s j+P s k+2^t)≤(2^t)^2) : Rep s n := by
  let a := P s j+P s k
  have enough : a+2^t≤n := by dsimp [a]; omega
  have dp : 0<2^t := by positivity
  let p := n-a
  have pa : p+a=n := by dsimp [p]; omega
  have pcast : (p:ℤ) = (n:ℤ)-P s j-P s k := by
    have h : (p:ℤ)+a=n := by exact_mod_cast pa
    dsimp [a] at h
    linarith only [h]
  rw [←pcast] at cong
  have d : 2^t∣p := by exact_mod_cast cong
  obtain ⟨q,eq⟩ := d
  have qp : 0<q := by
    by_contra! zero
    have qz : q=0 := by omega
    rw [qz,Nat.mul_zero] at eq
    omega
  have ub : 2^t*q≤2^t*(2*2^t) := by rw [←eq]; nlinarith only [pa,top,Nat.zero_le a]
  have small := Nat.le_of_mul_le_mul_left ub dp
  exact ⟨p,j,k,eq ▸ practical_mul t q qp small,by simpa [a,Nat.add_assoc] using pa⟩

lemma general_rep (s bad : ℕ) (hs : s=7 ∨ s=9)
    (base : ∀ n : ℕ, 0<n → n≤8192 → n≠bad → Rep s n)
    (medium : ∀ t : ℕ,7≤t → t<14 → ModCover s (2^t)) :
    ∀ n : ℕ,0<n → n≠bad → Rep s n := by
  intro n hn nb
  by_cases sm : n≤8192
  · exact base n hn sm nb
  obtain ⟨t,low,top,bottom⟩ := choose_scale n (by omega)
  by_cases md : t<14
  · obtain ⟨j,k,cong,size⟩ := medium t low md (n%(2^t)) (Nat.mod_lt _ (by positivity))
    apply assemble_rep s n t j k top bottom _ size
    have h : (P s j+P s k : ℕ) ≡ n [MOD 2^t] := cong
    have hz := (Int.natCast_modEq_iff.mpr h).dvd
    simpa [Int.sub_sub] using hz
  · let l := t/2
    let h := t-l
    have le : l≤h := by dsimp [h,l]; omega
    have eps : h+l=t := by dsimp [h,l]; omega
    have big : 128≤2^l := Nat.pow_le_pow_right (by decide : 0<2) (show 7≤l by dsimp [l]; omega)
    obtain ⟨x,y,d,z⟩ := big_cover s h l n hs (by dsimp [h,l]; omega) le big
    apply assemble_rep s n t (2*x+1) (2*y+1) top bottom
    · rw [odd_index _ _ (by omega),odd_index _ _ (by omega),←eps,pow_add]
      exact d
    · rw [odd_index _ _ (by omega),odd_index _ _ (by omega),←eps,pow_add]
      exact z

lemma excludes (s bad : ℕ) (hs : 2 ≤ s)
    (finite : ∀ j k : Fin (bad+1),∀ p : Fin (bad+1), 0<p.val →
      p.val+P s j+P s k=bad → ¬practicalCheck p.val) : ¬ Rep s bad := by
  rintro ⟨p,j,k,pr,e⟩
  have bounds (j : ℕ) : j≤P s j := by
    cases j with
    | zero => simp [P]
    | succ j =>
      unfold P
      apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
      apply Nat.mul_le_mul_left
      rw [Nat.mul_succ]
      omega
  exact finite ⟨j,by have := bounds j; omega⟩ ⟨k,by have := bounds k; omega⟩
    ⟨p,by omega⟩ pr.1 e ((practical_iff _).mp pr)


def small7 : List ℕ := [
0x4020061180812002000020000611808120020000801044018061180200006208420000620842000061180200004018020000000842000020000200004008420000401002000020000200002000000,
0xc0200a4284a008420000c0200c0284a008420000a020082284a008420000a020081200a008420000a0200a0284a008420000a0200a2284a020020000a0180a02808120020000812006218c8120020,
0xc0200c3284a038040180c0380e2284a038020000c0200e1380a038040180c0200c0284a038020000c0200e1380a010440180c0200a4284a008420000c0200c3284a010440180c0200a4284a008420,
0xc020101400a0380401808220d01400e138020000c020101400a038040180c020d01400e138020000c020101400a038040180c040901400e138020000c020100284a038040180c020cc4284a038020,
0xc020120400a0380401808248520400e208420000c020120400a0380401808248520400e208420000c020120400a0380401812048520400e138020000c020120400a0380401812048101400e138020,
0xc020120400a0380401808248520288e208420000c020120400a0380401808248520288e208420000c020120400a0380401814048520288e208420000c020120400a0380401814050120400e208420,
0xc020140400a0380401808248520580e208420000c020140400a0380401808248520580e208420000c020140400a03804018082485205816158020000c020140400a0380401808248520288e208420,
0xc020101400a03804018181601205818160020000c020101400a03804018181601205818160020000c020101400a0380401808248520580e208420000c020101400a03804018082485205816158020,
0xc048901400a038061181a048520685a0601a0680c020101400a03804030882485202898160020000c020101400a03806118082485202898160181600c020101400a03804018082485205818160020,
0x1a048901400e138061181a048520288e2109a4304c020101400a038040685a04852040ce208420000c048901400e138061181a048520685a060186304c020101400a038040685a048520685a060020,
0x1a048901401c0380611808248520705c010986304c020101400a060040685a048520705c008420001a0705c0401c038061181a048520705c0705c0304c0201c0400a038040685a04852040ce208420,
0x1a078161581c038061181e178120781c0781e1780c020101400a060040688c348520705c008420001a048961581c0380611808248520705c0109c4304c020101400a060040688c348520705c008420,
0x1a078161581c038061181e17814028982109c4304c020101400a060040689e178120780e208420001a078161581c038061181e178140289e1781c4304c020101400a060040689e178120705c078020,
0x1a078161581c0380611808278e018018210a01800c020101400a060040801e178120800e208420001a078161581c038200181e17810228982109e5304c020101400a060040689e178120708e208420,
0x1a078123705c0380611808278d022898210a01800c020101400a060040801e248520708e208420001a078123705c0380611808278d022898210a01800c020101400a060040801e248520708e208420,
0x1a078123705c0382201808288902289c388620304c020220400a010440801e248520708e208420001a078220705c03822018082886202898288620800c020220400a060040801e248520708e208420,
0x1e178123705c0382201808278d02289c388620304c020101400a010440801e248520708e208420001a078123705c0382201808278d02289c388620304c020101400a010440801e248520708e208420,
0x1e178123705c0382201824078d02289c390640304c020101400a010440801e248520708e208420001e178240705c03822018082906409064090640304c020240400a01044080240485209064090020,
0x1e178123210e1382201808278d022892490640304c020101400a010440801e24852040ce208420001e178123210e1382201808278d02289c390640304c020101400a010440801e248520708e208420,
0x2629912398ce13822018261981022892490640980c020101400a010440801e248520980e208420001e178261980e1382201808278e619826198240980c020101400a01044080261981209826198020,
0x24499123210e13822018082811022892490640980c020101400a010440800c34852040ce2084200024499123210e13822018082811022892490640980c020101400a010440800c34852040ce208420,
0x281a0281a00e13822018281a010228a8290640980c020101400a0a004098e81a012040e81a002000281a0123210e13822018281a010228a81a0240980c020101400a0a0040802804852040ce208420,
0x281a0123210e13822018281a01022892490640980c020101400a01044098e81a012040ce20842000281a0123210e13822018281a01022892490640980c020101400a01044098e81a012040ce208420,
0x282a0d23a86a038061182a0a0102a86a090640980c020101400a010440a86a0a0120a86a008420002a0a8aa2a86a0382a0182a0a02a0a812490640980c020101400a01044098e81a012040ce208420,
0x282a0d23a86a03806118281a0102a86a090640980c020101400a01044098e81a0120a86a00842000282a0d23a86a03806118281a0102a86a090640980c020101400a01044098e81a0120a86a008420,
0x2c0a0d23b06c0382c0182c0a0102a86a010a61980c0202c0400a010440b0281a0120a86a00842000282a0d23a88e13806118281a0102a86a010a61980c020101400a01044098e81a0120a86a008420,
0x2c0a0d23a88e138061182c0a0102a86a010a61980c020101400a010440b06c0a0120a86a008420002c0b06c0a88e138061182c0a0102a86a010a61980c020101400a010440b06c0a0120a86a008420,
0x282a0d23a88e138061182c0a0102a86a010aa4304c020101400a010440b06c0a0120a86a008420002c0a0d23a88e138061182c0a0102a86a010aa4304c020101400a010440b06c0a0120a86a008420,
0x282a0d23a88e138061182c0a0102a86a0b82a4304c020101400a0b8040b06c0a0120a86a0b8020002e1b82e2a88e138061182c0a02e1b82a0b82e2304c020101400a0b8040b82c0a0120b82a008420,
0x2c3a0d23a88e138061182c029502a86a0b82a4304c020101400a0b8040b06c0a0120a86a0b8020002c3a0d23a88e138061182c029502a86a0b82a4304c020101400a0b8040b06c0a0120a86a0b8020,
0x302a0f01c00e138061182c0c0301c02a0b8301c00c020101400a0c0040c02c0a0120a86a0b8020002c3a0d23a88e138061182c029502a86a0b82a4304c020101400a010440b06c0a0120a86a0b8020,
0x2c3a0f01c00e138061182c0c1301c02a0b82a4304c020101400a010440b06c0a0120c02e1b8020002c3a0f01c00e138061182c0c1301c02a0b8302304c020101400a010440c02c0a0120c02a0b8020,
0x2c3a0f02a88e138201802c029701c02a0b8285304c020101400a088620b06c0a0120c02e1b8240982c3a0f01c00e138061182c029701c02a0b8285304c020101400a010440b06c0a0120c02e1b8020,
0x2c3c8720a88e13820180082c8720c02a0b8320304c020320401c088620b06c0a0120c02e1b824098320c8720a88e138320182c0c8720c02a0b8320304c078101400a010440b06c0a0120c02e1b8020,
0x2c3c8720a89816020180082c8720c02a0b8324304c020320401c088620b06c0a0120c02e1b8240982c3c8720a88e138061181e2c8720c02a0b8285685a078320400a010440b06c0a0120c0320b8020,
0x340d0320a89816020180082c8b01c02a0b8285304c020320581c088620b06c0a0120c02e1b8240982c3c8720a88e138061181e2c8b01c02a0b8285685a078320400a010440b06c0a0120c02e1b8020,
0x2c3c8720a89816020180082d0740c02a088b43304c020320581c088620b06c0a0140c02e1b8240982c3c8720a88e138340181e2d0740c02a0d0740685a078320400a010440b06c0a0120c0340b8020,
0x2c3c8720a89816020180082d0740c02a088a85304c020320581c088620b06c0a0340c02e1b8240982c3c8720a88e138061181e2d0740c02a010a85685a078320400a010440b06c0a0120c02e1b8020,
0x362c8720d81816020180361d8360a86a088a85304c020320705c088620b06c0a0301c02e1b8240982c3c8720a88e138061181e2c8b01c02a010a85685a078320400a010440b06c0a0120c02e1b8020,
0x2c3c8720d8324b8e0180082c8b61d82a088a85304c020320d81c0d8220b06c0a0301c02e1b8240982c3c8720d80e138061181e2c8b61d82a010b61d81a078320400a010440d82c0a0120c02e1b8020,
0x2c3c8720a8b24b8e0180082c8b61d82a088a85304c020320d81c088620b06c0a0301c02e1b8240982c3c8720d80e138061181e2c8b61d82a010a85685a078320400a010440b06c0a0120c02e1b8020,
0x381e0340a8b81e020180381e0361d82a088a85304c020320705c088620b06c0a0301c02e1b8240982c3d0740a88e138061181e2c8b61d82a010a85b09e178320400a010440b06c0a0120c02e1b8020,
0x2c3d0740a8b81e020180082c8b61d82a0e0382304c020320d8f81e0220e02c0a0301c02e1b824098382d0740a88e13806118381e0361d82a0e0285b09e178320400a0e0040b06c0a0120c02e1b8020,
0x2c3d0740a8b82b8e0180082c8b61d82a0e0285304c020320d8f81e0220b06c0a0301c02e1b8240982c3d0740a88e138061181e2c8b61d82a0e0285b09e178320400a0e0040b06c0a0120c02e1b8020,
0x3a0d0740e87a0e87a080082c8b61d82a0e0285304c020320d8ee288620b06c0a0301c02e1b8240982c3d0740a88e13806118224c8b61d82a0e0285b0a82c8720400a010440b06c0a0120c02e1b8020,
0x3a0d0740a8b82b8e43e87a0c8b61d82a0e03a4304c020320d8ee288620b06c0a0301c02e1b8240983a0d0740e87a038061183a0c8b61d82a0e03a3e87a0c8720400a010440b06c0a0120c03a0b8020,
0x2c3d0740a8b82b8e43e87a0c8b61d82a0e0285304c020320d8ee288620b06c0a0301c02e1b8240983a0d0740a88e138061183a0c8b61d82a0e0285e87a0c8720400a010440b06c0a0120c02e1b8020,
0x2c3d0740a8b82b8e43e87a0c8b61d82a0e0285304c020320d8ee290a62b06c0a0301c02e1b8240982c3d0740a88e138061183a0c8b61d82a0e0285b0a82c8720400a010440b06c0a0120c02e1b8020,
0x2c3d0740f07c0f07c0e87a0c8b61d82a0e0285304c020320f07c090a62b06c0a0301c03c0b8240983c0d0740f07c038061183a0f07c0d82a0e0285f07c0c8720400a010440b06c0a0120c02e1b8020,
0x2c3d0740f07c0b8ca4e87a0c8b61d82a0e03c4304c020320f07c0e0e62b06c0a0301c03c0b8261982c3d0740f07c038061183a0c8b61d82a0e03c3b0a82c8720400a010440b06c0a0120c03c0b8020,
0x2c3d0740a8b82b8ca4e87a0c8b61d82a0e03c4304c020320f0ae2e0e62b06c0a0301c03c0b8261982c3d0740a88e138061183a0c8b61d82a0e03c4b0a82c8720400a010440b06c0a0120c03c0b8020,
0x3e1f8340a8be1f80a4e87a0f8361d82a0e03e2304c020320f0be1f83e1f82c0a0301c03c0b8062e8be1f8340f80e138061183a0c8b61d82a0e03c4b0a82c8720400a010440b06c0a0120c03c0b8020,
0x3e1f8340a8b82b8ca4e87a0f8361d82a0e03c4304c020320f0ae2e0fe5b06c0a0301c03c0b8062e8be1f8340a88e138061183a0f8361d82a0e03c4b0be1f8320400a010440b06c0a0120c03c0b8020,
0x3e2d0740a8b82b8ca4e87a0f8361d82a0e03c4304c020320f0ae2e0fe5b06c0f8301c03c0b8062e8be2d0740a88e138061183a0f8361d82a0e03c4b0be1f8320400a010440b06c0a0120c03c0b8020,
0x3e2d0740a8b82b8ca4e87a0f8361d82a0e03c4304c020320f0ae2e0f48b06c0f8301c03c0b8062e8be2d0740a88e138061183a0f8361d82a0e03c4b0a82c8720400a010440b06c0a0120c03c0b8020,
0x3e2d0740f0b82b8ca4e87a0f8361d83c0e03c4304c020320f0ae2e0f48b06c0f8301c03c0b8062e8be2d0740a88e138061183a0f8361d82a0e03c4b0a82c8720400a010440b06c0a0120c03c0b8020,
0x3e2d0740c0f82b8ca4e87a0f8361d8381e03c4304c020320f0ae2e0f48b06c0f8301c03c0b8062e8be2d0740a88e138061183a0f8361d82a0e03c4b0a82c8720400a010440b06c0a0120c03c0b8020,
0x3e2d0740c0f82b8ca4e87a0f8361d8381e03c4304c020320f0ae2e0f48b06c0f8301c03c0b8062e8be2d0740a88e138061183a0f8361d82a0e03c4b0a82c8720400a010440b06c0a0120c03c0b8020,
0x3e2d0740c0f82b8ca4e87a0f8361d8381e03c4304c020320f0ae2e0f48b06c0f8301c03c0b8062e8be2d0740a88e138061183a0f8361d82a0e03c4b9282c8720400a01044039281a0120c03c0b8020,
0x3e2d0740c0f82b8ca4e87a0f8361d8381e03c4304c020320f0ae2e0f48b06c0d0b01c03c0b8062e8be2d0740a88e138061183a0f8361d82a0e03c4b9282c8720400a01044039281a0120c03c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020320f0aa3e0f48b06c0d0b01c03c0d9062e8be2d0740a88e138061183a0f8361d82a0e03c4b9282c8720400a01044039281a0120c03c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020320f0aa3e0f48b06c0d0b01c03c0d9062e8be2d0740a88e138061183a0f8361d82a0e03c449682c8720400a01044039281a0120c03c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020320f0aa3e0f48b06c0d0b01c03c0d9062e8be2d0740a88e138061183a0f8361d82a0e03c449682c8720400a01044039281a0120c03c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020320f0aa3e0f48b06c0d0b01c03c0d9062e8be2d0740a88e138061183a0f8361d82a0e03c449682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020320f0aa3e0f48b06c0d0b01c03c0d9062e8be2d0740a88e138061183a0f8361d82a0e03c449682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020302f0aa3e0f48b06c0d0b01c03c0d9062e8be2d0740a88e138061183a0f8361d82a0e03c449682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020302f0aa3e0f48b06c0d0b01c03c0d9062e8be2d0740a88e138061183a0f8361d82a0e03c449682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020302f0aa3e0f48b06c0d0b01c03c0d9062e8be2d0740a88e138061183a0f8361d82a0e03c449682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020302f0aa3e0f48b06c0e9b01c03c0d9062e8be2a0f62a88e138061183a0f8361d82a0e03c449682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020302f0aa3e0f48b06c0e9b01c03c0d9062e8be2a0f62a88e138061183a0f8361d82a0e03c449682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020302f0aa3e0f48b06c0e9b01c03c0d9062e8be2a0f62a88e138061183a0f8361d82a0e03c449682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020302f0aa3e0f09b06c0e9b01c03c0d9062e8be2a0d23a88e138061183a0f8102a86a0e03c449682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020302f0aa3e0f09b06c0e9b01c03c0d9062e8be2a0d23a88e138061183a0f8102a86a0e03c449682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020302f0aa3e0f09b06c0e9b01c03c0d9062e8be2a0d23a88e138061183a0f8102a86a0e03c449682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020302f0aa3e4309b06c0e9b01c03c0d9062e8be2a0d23a88e138061183a0f8102a86a010bc449682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020302f0aa3e4309b06c0e9b01c03c0d9062e8be2a0d23a88e138061183a0f8102a86a010bc449682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020302f0aa3e4309b06c0e9b01c03c0d9062e8be2a0d23a88e138061183a0f8102a86a010bc449682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020302f0aa3e4309b06c0e9b01c03c0d9062e13e2a0d23a88e138061183e1f8102a86a010bc449682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020302f0aa3e4309b06c0e9b01c03c0d9062e13e2a0d23a88e138061183e1f8102a86a010bc449682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020302f0aa3e4309b06c0e9b01c03c0d9062e13e2a0d23a88e138061183e1f8102a86a010bc449682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020302d1aa3e4309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010bc449682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020302d1aa3e4309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x3e2d0740c0f82410a4e87a0f8361d8381e03c4304c020302d1aa3e4309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3e4309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3e4309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3e4309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3e4309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0fcf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0f5761d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020,
0x2c3d0740c0f82410a4e87a0ddf61d8381e03c4304c020302d1aa3c5309b06c0e9b01c00e2d9062e13e2a0d23a88e138061183e1f8102a86a010a8549682c8720400a01044039281a0120f07c0b8020]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma small7_ok : table (smallTest 7 23) 1024 64 small7 1=true := by decide +kernel
set_option maxRecDepth 10000 in
lemma small_all7 (n : ℕ) (lo : 0<n) (hi : n≤8192) (ne : n≠23) : Rep 7 n := by
  obtain ⟨v,h⟩ := table_sound _ _ _ _ _ n small7_ok (by omega)
    (by change n < 8193; omega)
  exact small_sound h lo ne

def residues7_7 : List ℕ := [
0x80580e18098680618030200a0602038040d010102e1b030500e070202406070685c0603008100004060541416080541024048602416098580e0b02830060b0101c1e1b0100c1814038240c0d02018080f0081c00070080c0003028200a050102c040e098540402040280a0a0885004090082c000b00038020200008080c018180209000242e170085c0201000040000,
0x185818180006820180302c08080201404060103c2820068500c0902028060c0305c020600018000f0385412160185428180b05c0216000580e080281c060801814081b010400e14038280c0601828080400830000c00840100b0282c0a0e010200405000540411040240a0901050040a00820020500014120a03030080701834060400028241e0905c0212000480013]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma residues7_7_ok : table (modTest 7 128) 262144 64 residues7_7 0=true := by decide +kernel
set_option maxRecDepth 10000 in
lemma cover7_7 : ModCover 7 128 := by
  intro r hr
  obtain ⟨w,hw⟩ := table_sound _ _ _ _ _ r residues7_7_ok (Nat.zero_le _) (by exact hr)
  exact ⟨w%512,w/512,of_decide_eq_true hw⟩

def residues7_8 : List ℕ := [
0x706c0e180b07c121d030202a160283c040d0101010270c0840e070202418100685c06030081000040d8881a1a080541024100882623098580e0b0283010100306c38200100c1814050300a1501824080f0604806170080c0003028201c0e018680a11030600402040284a2a08850040904048201b0284c020200008080c0485c0209000242e170085c0201000040000,
0x185818180886c1a19020640a0d0201404060a8603422068500c0902028001c0305c0206000183a1d038541216060842c1e0b05c0216000580e0806038261801814161f010401e1c058541a0d018280804080780e1300840100b040380419058440405060881219098840a0901050040a0285c020500014120a03030281701834060400028241e0905c021200048161b,
0x80581422098680618058340a0602038281c078442e1b030500c0a0907006070d06c20100509c1e130605414160c8900a260486024160c078100c00860060b0101c1e1b0c068081c038240c0d0201822150081c0007080481008038680a050102c040e0985422110482c0a0a0807416170082c000b00038140a0884c0e0f018180810010a0321d0a8802412048a02613,
0xb868021a0006820180302c08080506c1a110103c28200906c16230483c060c0c0641e170083c000f080a44225018542818050600c22038641c250281c060801030081b018440e14038280c06060781e0f00830000c0586406130282c0a0e01020021500054041104024140e0407812110082000080885c021103834080703040221a0484c1e1f0587426170084c0013]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma residues7_8_ok : table (modTest 7 256) 262144 64 residues7_8 0=true := by decide +kernel
set_option maxRecDepth 10000 in
lemma cover7_8 : ModCover 7 256 := by
  intro r hr
  obtain ⟨w,hw⟩ := table_sound _ _ _ _ _ r residues7_8_ok (Nat.zero_le _) (by exact hr)
  exact ⟨w%512,w/512,of_decide_eq_true hw⟩

def residues7_9 : List ℕ := [
0x706c0e180a89c121d088702a160b874040d0101062390c0841e140503c1a1e020780603008100004078b42a310409810241b0dc4e2f060640e0b0283010100306c38200100c2a19030800a1505884281f0604840270080c00030583822190f8b40a11030600402040284a2a0d89430270e87c041e0b060020200008080c0485c26140504c2e17040740201000040000,
0x185812220a0741a19020640a0d020140406008d034220e0780e0c00870001c0108c0206000183a1d038540638060842c1e0088c021600058483006038261801814161f0b8982e24180d81a0d0203408040d090201701848100b0c8b00419080680405148bc3e28160f4321e0f888021900064020500014120a0303028170183406040a870241e0a0680212000481c2a,
0xc8701422028700c19140b40a0602038442d078442e1b048802c190907006070d06c20100a8ac34320d0801e2f0909c1a2e04860241617908100c0a09828240101c1e1b0c068081c040540c0d0201824250081c00070689c0a190688c0a0504044040e098541e180482c362b080741617158c8020e00038140a0884c1a31018183e200a0b4142d190dc2412048a0101b,
0x138a4021a0006820180403408080506c2c210103c282005080062b0708c1c16078784a290083c000f0e0b842250d8742818050603a32038641c250281c06080c0b43229030700a29048300c06008ac18170384838230b0700613060680a0e010204e27140d816140502c2a1a0407812110082000080885c0c250383408071f904221a1289c1a29058742c250084c0013,
0xb4241a0b07c1620030203a1e0283c021d000741027158c40e070202418100685c081707848442a0d8881a1a080542627100882623098584229038383c410c87c422108044181405030643a01824080f0989406170a054160b028201c0e018684c2a0d898362406074522e08850040904048201b0284c2a1d0301c121e0e0a4020900024081f0085c00170904c221d,
0x788418180886c3c22048d002220703c241d0a8600624068500c0902028362f0305c06100d0701a2d0886012160f8a42e230b05c361b0f8840e08020742c1a128c03c26010401e1c058540614018284435080780e13008400010040381e23058443020060881219098840a0901050040a0285c2a220704c321a0a078301800850020a00028462b0905c2222058a8161b,
0x8058042a09868061805834080b01080281c05070022a030500c0a0f0803e2b0088000200509c1e130605414160c8900a260e0741a220c0782a1500860060b02840101f0a0941425038242c1d148c02215070cc122908048100803868261f0102c06280a0642211028500a0a05878181b0082c000b060c818201a8fc0e0f068400810010a0321d0a8800a1d0c0e42613,
0xb868161c0c8800a320302c341a038981a110204416270906c16230483c060c0c0641e17028603828080a4082f018541c26080840c22058944e2809060462801030081b018440e14038280820060781e0f00830000c058642e1f0282c2a1e140c4021500054041104024140e0d0dc101705848061b2011402110004406200304032220484c1e1f140f426170a0b82023]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma residues7_9_ok : table (modTest 7 512) 262144 64 residues7_9 0=true := by decide +kernel
set_option maxRecDepth 10000 in
lemma cover7_9 : ModCover 7 512 := by
  intro r hr
  obtain ⟨w,hw⟩ := table_sound _ _ _ _ _ r residues7_9_ok (Nat.zero_le _) (by exact hr)
  exact ⟨w%512,w/512,of_decide_eq_true hw⟩

def residues7_10 : List ℕ := [
0x706c0e180f11c121d070802a16098880c11010106239060941e140503c6e400207806030081000040f8d810400409820371b0dc0a390a8e0361c0b0bc10100e0c838200100c264009898243905884644e0b06c30340080c00030583822190f8b40a11030600402140a420430d89430270e87c041e1009402020000836380485c3c1e0d0c0021e040740201000040000,
0x10d012220a074141d02064160f020140406008d03422098a842350109c0c1e0108c02060001848330f09c02450608400270088c00230193448300603826180181404310a9102e24239241a0d048400804078e80231018485c39150f00419080680405148bc0647160f4321e0f88802190006402050001404120d8a428170505c06040a870241e0111c021200048323e,
0xa0881422120980c19140b40a06180c840300c89c2e1b0c88c403b0288c0607139580c12128e02c3d059481e2f0909c763f0486070381790832310a09814260101c1e1b0c0685c490887c20140201816330081c0007101080a190e1280a05040441630018b81850150ac163b1f9081617038f80a120f8a81a250884c525501818365c0a0b4142d068e02412040a80623,
0x1e940021a000682c290a0a808080910c2c211b9245c2e110a0062b0d8b41c16170d04a29100b40813028f042250d8742818050603a32038641c250281c0608118b818301a1144e340107c0c06008ac18170384834390b07006130087c001f010204e27140d84627078d44623040781211008200008058b45c4d0104c08071e124221a080e81a29058742c250084c0013,
0x68cc241a1c1084e37030206a3606098143e110bc1027158c40e070202418100685c16180304c68430d888406b080542627100882623088904229040c43c410c87c42210287c30280c8dc5e40018241c2104134583304064683c028201c0e0186836400d8982a2d060744c3208850040904048201b0284c2a1d0301c121e0e0a4020900024081f0e0840e230904c341e,
0x788418180886c0028048d038300703c342e0a86006241c1480c0902028284b0512c0e1f0489c1a2d0488c0c1a128cc58400b05c3445010900e080d08c6638128c0202c0f0901e1c008900614018284435150fc0e13140e4301b158b834310584430200608812190f8b80a0901050040a170dc2a22030ac321a0a0780a1a00850020a00028462b1a9001034058a83e27,
0x8058002f098682834050d0080b01080562b0d8785047030500c0a0f0803e2b0088000200509c28230508c3e1f0c89008280e0741a22048f02c2d148cc060b06044101f108cc246d038242c1d148c02215070cc4a2d108c0100803868261f0102c06280a0641419028500a0a058781a260082c000b0e8e06e43119042a2a068401412010a01043078a438330c1682613,
0x286c32320c8800a320302c341a199081a11140b816270906c16230c8fc060c090801e17151308044080a4082f018541c26080844236160e44e28058c4462801030081b048ac0e14038280820060781e0f00830000c0586474450282c2a1e140c4021500054384004024422d0d0dc205f05848061b1f924201c040680620028a046240484c26581e1041c1d0a0b8142e,
0xe8c02a450a89c262808870482b0b874040d10950584b0c0843e24060c41a1e1c0e4020d000340a35078b42a31100b81024179144e2f060640e0b0283022250306c282b050ac2a19030800a15088e0281f060484027118c84023178c4301c030fc2415010b01014040284a2a1d0f044290f0b01a390b0601209028bc080c058b826140504c2e1708930121a02054483c,
0x18585a2d040c81a19010700a0d0d0a06e3f029203a2d0e0780e0c00870001c098c81a12130cc3a1d0385406381c9102c1e1910c021600058263f0e0f8042504890161f0b8982030180d83c250203402250d09020171a0d4100b0c8b0363c028b01c11190f03e28241241834168cc0e1b07898161304850120a030301028018341e10078d818270a0680c150b8b41c2a,
0xc8704c260287048240d0bc8a4602038442d07844182b048802c19090700a160d06c20100a8ac34320d0803030048fc1a2e0a87c241617120100c068d028240183868480c8e0081c040540c0d1410424251a90c18130689c3c290688c3a2602058040e098541e180482c362b080741c1e158c8020e00038140a058681a310f8c83e20160b8423e190dc4037048a0101b,
0x138a46e48118a42018040340c0e0506c50280103c282005080542d0708c44220787834550083c000f0e0b83a2a050fc1624140e838340690c562c180e41c310c0b43229030700a290483032210b0d00a210c0743823088cc1215060680a0e0d9040e4c1193816140502c2a1a0b08c7848088ec1c120885c0c250383488471f90472421289c624e118942828050a02c31,
0xb4101c0b07c1620078643a1e0283c021d000740830080e4120d04058261c0a890081707848442a140c81a1a038843e380a0d42226098586e38038383c52158f4503f08044181405030643a0c088080f0989406170a054160b02108564c151004c2a0f0cc3624010c0522e048b04024080a80e1c0105c4657008c016280d0b0060f0b8780c290085c001703858221d,
0x30cc222a0b8b83c2219914022200088241d04870385806850140d030ec362f0305c06100d070402f0886012160f8a42e23078b8361b0f884160c020742c1a108dc3c260104040200585412620303c3a49080783c36008400010040381e23098a48445028c04c3e09884282c0b864382b0285c123d0704c162f090c03018078c48644090ec38370905c2222120d4161b,
0x118d8042a060d4061805834100f12094281c05070022a000a8180c1111c3a2e080c46236209101e13060541416068a00a26138b4543e0c0782a15008600018028400e300a09414250e88c0e3b1498c0e1702164122908048182f0d8d412210a1186435100d4221101888120e0694c181b06890322d060c818201a8fc0e0f0a86c0810020d8321d0a8800a1d0c0e4242d,
0xb868161c0c0c4043e0d8f4203c038981c3a02044242a018e4442e0483c0e100c064426d028603828068bc5633078685e48070900c22058943e3309060182c0686c6637018441a32068802e2b0a8b010330a0a41429038b42e1f0a0841421130d01030080b8041107050140e031001017018a8221e20114021100044582f0304032220b0901e1f140f42617138d82023]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma residues7_10_ok : table (modTest 7 1024) 262144 64 residues7_10 0=true := by decide +kernel
set_option maxRecDepth 10000 in
lemma cover7_10 : ModCover 7 1024 := by
  intro r hr
  obtain ⟨w,hw⟩ := table_sound _ _ _ _ _ r residues7_10_ok (Nat.zero_le _) (by exact hr)
  exact ⟨w%512,w/512,of_decide_eq_true hw⟩

def residues7_11 : List ℕ := [
0x88d00e180f11c5640070807c56179944a5a0101058480f8981e140889c6e40070fc06030081000041f11c1040101946a3d1b0dc84660a8e002491d9040c2a040d838200100c5445098982439058847e5f0b06c2a3d0080c00031310c48500f8b4184c0306004021f93820430c11454310e87c3023100940202000086a4a0485c3c1e0d0c040380891c0201000040000,
0x209bc12220a07418570206508880201404062d23034222c98c04451e92032490108c0206000181c350f09c0245060841e280088c00230193448300186480580181404310b9b42e24251301c15138f80804078e80231000c45c39150f00419110ac04051a0e40c5e24128024d038a802190006402050001492490d8a478540505c06040a870241e0f9644232060586c51,
0x39241422069100c19140b40a06180c8363b090d02e1b0c88c2c7a0288c06071395868472d1702c3d1896c1e2f0909ca85804860624d1790832310a0980a310101c003c0c06808770887c20140201814360081c0007101080a19241380a051c90c1630261881850150ac163b1f90816171192450330021410640884c5255018183e730a0b44255019142412040a80623,
0x1e940021a00068424e188f008080910c4e4f1b9245c2e0e8bc062b038c41c16170d04a29100b40e5b028f0422505150063705060125e0386456670281c06080a8cc1830031dc4e34179480c06008ac1817130a00c450b070423d0308c5441010204e27008dc0037078d446230913c5e330082000080796858800f8f808071e124845a080e81a29098782c25078541a21,
0x30218e0741b9140e3c0302046370a0f89a51068c02634158c40e07020242a260685c1618039a868430d888406b0805426270c8ac1e4c028ac6e5b040c4f2960a0e45a35001041c290c8dcd097018241c21041343a3504064ae5f02820202f018683640120a82a2d030f03e470885004091e1142e2c0d8d82a1d0301c20200e0a4020900024684f0e0840e230904c0837,
0x788418180b9941e4407a6438300888026430b0cc06242096c0c0902028284b0e9303c3a140f8103c0488c0c1a1692058400d8a83445010900e080d08c3e4f128c06461160d8743e008900024018286038261483654140e4301b18118343107858124d0608812190f8b80a09180f4040a241483e34030ac321a0a0780a1a15914020a00028462b071404c35058a83e27,
0x805836670106c283412900080b20188562b120c450470086c0c0a0f0800232000c8282720118302c0508c3e1f0c8900a6d028901a22048f02c2d148cc060b100f8608c108cc4a89038242c1d19a642215178e48e531f0fc100803868261f0102c144d070c01419239740a0a060a83e430082c000b13120a05c119042c52090501a36201282048078a50ea31c9ec2613,
0x286c3232159040a320302c341a039b40e24140b81e300892016231b904060c090801e170e9401251080a44c990e0884047080845c3a050f04e28058c41a2a01030081b048ac7e47038283e63161f8404b00830000c05864c2960282c2a1e06950442506860384004024422d0d0dc0c6d03090061b201384e53040683a21119b446240e9101e741e1046c4e0a0b86a39,
0xe8c0404f0a89c26280e8ec482b0b874040d1c1783e53131d05e34060c4805c07150020d00034163c098e8c265100b81024061344e2f060640e0b0283024350306c062c050ac0c320d91434411a91c281f019d44027118c86033050dc301c0f9982415010b02e33040284a2a1a92c54620d8c44a61008b01209150e0080c279c42614179581c2208930121a0c86c483c,
0x12104262f040c81a19010700a0d030b06c520097c5e43020f40e0c00870001c1a93c26200b96442390912006381c9102c1e009c0162b07888263f1299c04250489044420b8982030018f422290203402250d09020171a0d4100b0c8b0363c028b00038190f03e281e99c043d001180e1b138d45e4f038c8120a03030023d01834646a078d82c390f8e8141a0b8b41c2a,
0xc8700c460287048240f1408a4602038442d11918182b171304a310a0e87a450d06c3a22080d83432188e018371f1404a4d0a87c241617120100c0f15c0e2c0183868480c8e0081c028e00c0d0d94432461a90c1a45021383c290688c5a361c940040e098541e180482c362b211503a36158c8020e00038140a058681a31151703e200a198423e190dc08381f110101b,
0x138a42054128f02018040340c0e0506c50280103c282003894542d0708c04421e11834550083c000f2d1803a2a1a98c1624140e83a61101d8562c180e41c310c0b42c2e03070686c0483018580b0d058370c0743823299c41c19060680a0e0d90462651193824210502c4670091109657088ec845e0885c0c250383488471e1284a45150cc624e1189428281492ca653,
0xb4101c0b07c2e4707864502f0283c021d00074324219924120d171404c7e141a45638352302e4b128dc1a1a178e8124a0a0d40633098586e38038388275158f4503f1b9182236050305e53100e8080f041183a5e0a054160b021082064179744c2a040f43624008cc522e048b08449080a80e1c068ac08681711012750d0b0060f0b878282f0c0983e48068dc085c,
0x30cc222a0b8b83c2219914683b0a8fc46330487038581c104140d0d17c4e30341a806100d070402f088602e270f8a4144a188cc361b0f884160c020745e3f0f10064320104040200009812620303c3a49028cc3c36008400010040381e23098a484451f100565f098846a3a01874382b1490c123d1d9586c3e090c0042d078c48644090ec38370905c222203170161b,
0x3e268362c011e0764305834100f120943c2a050702a3504108180c1111c4838080c4144e13a240c2d0a0583226121e80a260f150543e0c0782a15080646455028403a45178d414250e88c6c561498c8265021648047050e05a310c0f8162c269fc1446100d454390a8bc120e07160181b06890322d060c80a2d1a8fc0e0f08990081001964321d0a8800a1d0c0e4284c,
0xa920161c15948043e0d8f4203c03898643d02044242a018e4442e0483c0e101094c4c72110d01242041485633078685e4807090285705894043909060182c0686c6637018441a322c9dc3e30000e410330a0a43e3b038b42e1f0a0846840119642c3a058f4041103874140e0d1700c261a0d83a6a269ac0211000442630030406a3515908263b081142617138d82023,
0x706c0a3e0a9b0121d130ac2a16098880c11108fc623906094341d0503c304f02078542e1612818380f8d8004b040982037061180a391917c361c0b0bc10100e0c82231060f42640138a834521a930644e018783034321b88043058382219048cc0a110e8ac2e60140a44e540d8943027108a0041e040b482420603436381113cea75190e0021e04074523a130f06446,
0x10d02e281d9c4141d000b8160f081045235008d00034098a842350109c0c1e1d0ec80600204848331510c7a4a0f08c00272a97c2a291b1802449060382618038440c3e0a9105a41239241a0d048403426118f8084b018483a410f16ca259080681a4a148bc0647160f4321e0f8880a1e13978181c0919c0412159642817121084269100a4122d0111c021200048323e,
0xa0884e5b12098084f179e41a0e158e440300c89c20240289c403b2493c2e200d1e00c12128e0603f0594824452ba44763f0908c70380d29c2840088ac14261c1181e1b068705c49078c88c46050401633088dc2431289cc08270e1287a4604044464b018b80a5604a20244d139242419038f80a120f8a81a25239341a620c91c365c0291c142d068e006271118c503b,
0x139a87241070702c290a0a8367f2293c2c211f1601c4e110a054660d8b498502f9945a3200a1008130e1943c510d87428181e1583a321a8ec1c25030d01610118b812391a1143e670107c46342192450400384834390309c06130087c001f0a85c5c31140d846271297c06430407812110e094b26d058b45c4d0104c180f26264221a1b8f83633058745e3b0084c0013,
0x68cc241a1c1084e37120e46a3606098143e110bc1027078f460480a9001810140a87a420304c2e481297034860991452291008826230889042290f9343c410c87c42210287c3028110fc5e400683c8844182545833060b4683c1da541c0e038b87c410d898c667060744c3209934141104048201b0284cec7e080c8121e100d87e400c90c081f0290c907406970341e,
0x58f83a3d0886c0028048d022320703c342e0a860043a1c1480814150bc606c0512c0e1f0489c1a2d000e82e6c128cc564f0b05c7a520d09c1a1d100a866383a264202c0f0901e1c199180614071704435150fc0e1307938025d158b84054058443020139445634120f81a52010503868170dc2a2208154303f07894141e0085012120307c4a421a90010340e8b00266,
0x8bc002f09868744d050d04a26010800a3a0d8782a5e030503c32080943e2b0088000200509c28230c94c20380294c08280e0743e370d8f84c3d11120643e06044101f14124246d090909271148c0262b070cc4a2d108c054350b8a46044108ec06280a0643a25028502e44058781a261e9fc10130e8e06e431a9502a2a068401412010a010431b12038330c168122e,
0x188fc1e330c8805a9a028800e53199081a110f90416270906ce0880c8fc2432028fcf8841513080441a99c082f018541c260aa7c4236160e47c551b110462807040665c099040e140e1640820060781e0f0487c3e58120b8744507908062f140c402150005484420e09830480314c205f0584822751f924201c0c8a00620028a0623a0484c2658081381c1d1c164142e,
0x1b8e82a45239d46235088707a3e0c0a44a3910950584b0c0843e24159741a1e1c0e432350d8b80a35078b42a31329cc3634179145a42190d0462f07874222504174282b061582a19030800a15088e02c2a06048164f2ba744023178c40e28030fc18470e9a01014020d460301d0f044290f0b01a390b0604222028bc763b058b82e3b0504c2e17041d81634020540a69,
0x18585a2d038d410200b88830740d0a06e3f029203a2d0e078261b1e92c123a098c81a12130cc3a1d038543643009b0343a1910c021600058244a0e0f8764003a08161f221f85e3c180d83c250d14c30501b0ec08480b8d8502b0f0e07451060b81c111c97c0c35241241834168cc5037078981613048500e20158e810280e8cc1e101196818270a0680c15081080e3f,
0x20844c26150c008440d0bc5249150ec0050078444249048802c19090700a16138f420100a8ac6c360d0803030048fc1a2e01884303b179442e18068d028240d0fc464c0c1e45c4a0405404291410424250312018130689c584f080b43a26020584648189300221000845e37080741c1e289ec402b05050361f2311c243d0f8c8b878160b814661c2184037048a05834,
0x1e90c6e48118a442450c0d8281b1088c10480a0c84644050802a410d99844220787864660684c52310e0b83c42050fc42311293c38340690c5c4e09928524d059743229078f80a29179043221219280a210c9104828088cc12150a9600c16139380e4c3925c1614128d02a1a0b08c78480e1b81c12078e4262c0f9545c7a1f90472421289c3660020a45c3d050a02c31,
0x49309858232101620121683a1e0b0dcde87148f00830080e50c8a04058261c0a890081707848442a140c8d673038843e380d12022260b924426a0f9183c522111c145a08044181411150643a0c088482f0989406170713c14150fa04564c1510026380f0cc5863010c0688c099184024010ec54360105c4657008c01628098f41c2e0687c0c290085c001703858221d,
0x51305251089e06c4927180022200088241d030c0066f068506e57030ec362f0305c4630178c81057108ac12160a1282e23078b8a456148dc5461119e42c1a108dc3c260707c043605854006f04084605b08078363f0c0a81e27000d818280c8c14ea7028c04c3e090cc282c0b86404890285ca8540704c162f161983018060e84e68089ac78570b0ac3c2d120d4f088,
0x118d8042a060d406181294c402c18900281c06168022a000a8743d081b83a2e0a1386236209101e13060541416068a0603c138b43e5c020882239008600018101540e300a0942426081580e3b181a80e1707180122908048182f0d8d412210a118643504910221101888c4760694c34210a0f4086f170cc18202a1782c410a86c502c020d82a3231994042233a74242d,
0xb8681e600c0c40a6127964703f1b0f01c3a098743c3e1f918526d05858505f0c064426d028603828068bc4844191308e7310a0c0c22141383e333da045630020a81c5d1108c3c39068802e2b0a8b0967329994142920940744e128a01421130d01030080b80818070502633031001017018a8221e201141c661309c582f0119032220b0901e1f140f420271c0e87a71]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma residues7_11_ok : table (modTest 7 2048) 262144 64 residues7_11 0=true := by decide +kernel
set_option maxRecDepth 10000 in
lemma cover7_11 : ModCover 7 2048 := by
  intro r hr
  obtain ⟨w,hw⟩ := table_sound _ _ _ _ _ r residues7_11_ok (Nat.zero_le _) (by exact hr)
  exact ⟨w%512,w/512,of_decide_eq_true hw⟩

def residues7_12 : List ℕ := [
0x1911064990f11c564007080566f0c1a84a5a0101058480f8991e94158d86e40382080603008100004261548c5a2f9a4749a1b0dcb48e0a8e122b9079d872560b90406670100c66601f12c2439058847e5f0b06c16440080c00031310cf48203150184c038880402229502043271ec4654048c01a5a100940202000086a4a4e2a42e58178f41c713aa4c0201000040000,
0x209bc12220a074ce77011dc40ac0201404062a28430372c98c04452595832490108c0206000185c3e0f09c0245060842c750088c002301934483014108805801814043126258a0a340a906a650d1000804078e80231000c4044d262e436570e0d404051a0e41ab524128024d001341e53050c002050001492490d8a47854138e406040a870241e04274423245aa86c51,
0x1314c142206910242e140b40a06180c82053119342e1b190ec2c7a0288c06071e9b1028d2d170509c1896c1e2f010f05c86019c8624d289912e98261380a310101c003c0c06808770887c1e200201936a30081c0007021145275081980a05129301630261880272150ac163b1f9083a5d0c1442c4a002143674231305eac018183e730a0b4425501914085b201040623,
0x21958589b149c0424e188f008080910c506b1b9247057071b02a52038c48647170d0b8a4331cc0e5b028f04225051504262148e04a992c178c4990281c06082ea201830031dc4246209900c060e8fc0a722e2440c450b070423d0308c5441010207a99119144281081c446230b1c05e33008200008079684a8d0f8f808071f948b677080e86245098785850118c41a21,
0x30218e074059840e3c03020e89811a84aa89068c0223a081680e07020241654349ac087c092106843389e11a9a039c844320c8ac1e4c0b92850a7040c53ad90a0e45a351d1e0105b0c8dd44ca018241c21041343a3507110ae5f02820202f2112036401f9642a2d030f03e471009804091e1142e2c0d8d82a1d0301c20200e0a40209000246a521f1800e23159240c72,
0x788452420b9941e4407a644e60088802643019b40624043080c0902028284b159a812451d938103c0488c44551692058400d8a84867010900e08381e43e4f128c06461160d8743e00890002401828e09b189f03c5d140e4301b181182e383ea10124d06088a08c0c9600a09180f4040a241483e341d8f4321a0a078387432a2c020a00028783c3ba84227134a203e27,
0x150b0d6973c24430901b944080b39a44562b120c452521a1980c0a2d9b40232000c82a392ca5c302c0508d10c01b0e00a6d028901a22048f02c2d0ca0c060b100f942a1108cc4a89038242c1d19a640e7c2ca3c8e531313010080d978261f0102c144d070c0204c2d1e00a0a070ec36870082c000b2115d00ac162b42c52088bc68602012910c31c8fd0ea316a5c1854,
0x90bc2843159040a320302c341a039b40e24140b81e302315016231b904060c0908042260e9409e53131104c990b908404708084ae7f050f03c35058c4444e010309c9d1695c5658038283e63161f8229500830000c0d0acc2960282c2a1e0695044253da183840040247c5a0d0dc0c6d030903a290f2c04e53018c84446119b4462415944448e2915c206c0a0b86a39,
0x319d8404f24a401c61381f8fe9b0b874040d1c178449a29aa45e34060c49e7b07150020d00034163c098e896931517c1024061344e2f0e0a80e0b02830ac5a0b948c898170fc0c320c1943441151c0281f1dad84027118c8603323968301c169d0663b442f47064040297b021a92c4e7b0e9d04a61019541209150e0080c279c47c95179581c220893052590c86c483c,
0x1c95c262f040c8183c091300a0d1c1246c52372ac9a96020f40e0c0189452390198826200b964dc95219a4024e001382c1e26218a6630788870b71299c0425048900c55369f02030018f45c350203402250009422212f17c100b0c8b028600e178048e190f03e281e99c043d001182a2e23a545e4f038c8120a03030023d0183516c7061142c392c9d018230b8b46c42,
0xc8700c46121b448240f1408a460203836581191812320c9c04a310a0e87a450d06c684c118f4e4b92d988c67b091b04a4d0a87c624617120100c0f15c4e4c018382cae0c8e0623d169000c0d0d94490a01a90c1a45021383c290688c5a361c940040e0b12c0a3d0482c362b11a583a360c108020e00038140a020941a310218836370a198423e01938a8681f1106296,
0x2127c2054128f09c72040340c0e3c2244e440103c282003894542d0708c30c41e118c89c0083c000f1e2383a2a059b41624140e8dc990ca30562c2d18c1c310c0b42c2e038f4686c0483026a4009a058370c0741c4d0f1d044260b2800a0e0d9044e6c1193824210502cba71091109657088ec845e1091c0c2503834884723a644a450c148624e118955cbd1492c1a72,
0x3324c08330b07c90601c9bc502f0283c1824041383242189a0120d1714046ac151ac5638352302e4b070f0402816104266c251600633040946e380383882750a168344a26970306b05030b6ac1715c080f041183a5e010cc160b042381c851797526b8040f42a66008cc522e120c884491e13836832f9a8086808184cc820d0b0060f0b878282f3e2483e4815928085c,
0x30cc60340b8b8dab919914683b1020846330189838581c104140d0d17c4e305d2ec06100d0704e3b341c8443e0f8a4ba95188cc361b34214160c101a45e3f0f10064320104012250009812620303c3a49028cc3c36008400010040381e230b2101246542d8565f098846a3a18158382b1490c123d1d958347a090c06e5f078c4824a090ec38371a94c2222031702a3a,
0x3e268362c011e1069805834100f120943c2a12188504c009e0180c1111c663c080c4144e13a244c4d12118205b3aa8c0a261223810680c0782c66120f46455028403e8b178d4142512204105c3e29482651c99050a41d12050ab2097c604f31a641446100d454390a8bc120e142543e5006890322d060c8966f209c00e0f1a9ec081014244321d0a88066770c0e4284c,
0x269cd56d715948043e029cc203c03898643d020446a951494c023e0483c0e10022784c72110d102d92a1585e8f239845e4807090425d05894344222174ba991109c0878018441a320c2b808730f21c103317100d0af0d9282e1f0a0843c7e2a2182c3a058f40411131dc140e24a9c0c26061543a6a1e344021100044263003040ba8d15908263b08114129a0f1902023,
0x1b9640a3e0a9b0342d0091c0047098880c11108fc3e4006094341d0503c0c9e0888c542e161288a9e0f8d8a68b040983239061183c491a184361c0b0bc1010031e02231060f43a510c0b834521a930644e158b4aa960f27c804305838866f048cc0a110e8ac2e60168dc4e541b10c5271108a04a32018f882420603436381113cea7509a24b673269e0523a130f06446,
0x10d01a46092a0382c0b9c4160f1c1283894008d000340215842350109c525a1a91080600204848331510c70900089c002724aec08471b180904c060382a21038440c3e0a9105a41019581a0d048403043118f82272018483a411c1d4a259050cc2285148bc06472492c321e389d028301a9b01e240919c0412159640256001584269100a42c5a0111c0212000488ce1,
0xa0884e5b12098084f179e41a0e158e470981b14c20240289c30602d1d02e2046a5c0c121b8e4603f101e424452ba44763f0908c70380d29c064f2291c14261aa004a3d0b1305c49078c88c460504016332b16c24313cba008270e1287a46040443e641891c0a5605a28244d0093c0634038f80a120f8a81a25239341a621234440740291c50301917006271118c503b,
0x149b072410313cb4a60f924367f2293c2c210a1841c4e110a054660d8b498502f994acc207a4808130e1943c510d87418331e158385f1a8ec1c25030d01610090f09e5b1a1154eb40f0ac46342192478470384834390309c06130a8ec9c4e0f0dc0e472e24846270b1b0445d188d012111d1001c811d1bc685b0104c180f08abc38381a1346c3a138c52ca50084c0013,
0x68cd2cb61c1082e4c2d1bc3a7506098143e129a01027078f460481095c18103e21876480304c4469129711496099153eb80d12c262308890422912ab03c410c87c543a0d9640663110fc5e400683c5e6f3ca90bc76098c4683c15ab81c0e178d8265b04158c6670c0e84c32099341411040484e3c0284cec7e080c8564b100d810470c90c0e2719954de7b06970341e,
0x58f8f687008a00028048d022320703c342e16164a69f1c1480814150bc4ab62422446630489c40640d2802e6c128cc6c95199884eaf071a0c269100a85a4a3a264302f1898c045d1991806140717044350e1080e1307938025d158b84ec80584430200298c4c55120f8745e010515eb3170dc2a2208154609707894307b0085012123a234c6a82997810340e8b0d874,
0xf944063f3ca007650050d04a26121b84c620d878026903051009b080943e2b0e0b4625d0509c28230c94c147d2d97408280e0743e37008fc4c3d11120643e060440a5d21944246d090909271148c05c41070cc804c148ec48472917ce8800a13406280b8847449028502e443aa201a261221810130e8e06e431a9509aa2068401412010a02a61101f8d6940c16952c5,
0x188fc1e330c880609b018d47e5b1e1741a110f90416271f934e088059f42432028fc22961513080441a99c0435018541c26362b44236160e47c551b110462807040665c01a080e140e164304c241841e0f3c2583e582090c5ab10a1c964c9140c402150005484420a214505b2023470c705848d476141344c4e139b44827028a016470484d249e081388a5d1c1646050,
0x1b8e82a45361f862350a88c7a3e351ec0c821a96c584b0c084224e122a430441c0e50c920d8b80a35009202a3122368325a4aa7c5a42190d1108c32a9c2225041741a3e061586633151b00a15261784c9a06048164f2ba7422461b2000e28030fc1847159d81014020d4223d129e044290f0b0646e0c8bc2e302d9a498cf142142e3b0504c9a69231e01634020540a69,
0x18585a2d038d4a8740b8890c8e0f17cfe9c029203a2d0e078425e3aa80103f098c81a12130cc3a1d0385436430f1c0343a0691c0216000584863211ac764003a08766f221f85a52180d87c4e0d14c125d1b0ec08482e9f03a520f0e07451159c41c111c97c0c352512c18340e0e44a3e0789816130485168b8158e810280ba241e10101a81827151100c15061f40e3f,
0x3923c4c26150c0328d0d0bc0657150ec0050078444249121744058221240a16138f42010040d4c2790d0803030048fc8c6e312cc303b17944dc8e068d028240095c4a560d1ec5c4a040540429291ac24250312018130689cdaa222920022902058464823988ac8e3924c5e37249b07441289ec402b05050361f2311c243d0c930b878160b8fab91dab44037048a0704b,
0x351b07252118a4f6830f92814692713c10480a0c8ae5b0709d08940d9981c7d2695c6ea40684c52310e0b83c42050fc64a21293c12351d97808501a9f0524d059741863078f80a29179043221219283e940c9104828088cc1215111bc0c161393930a03925c1614128d044360b08c784800a2c1c123e2090ca51aafc5c7a412bc72421289c3660020a45843050a02c31,
0x19a1898583b2500e573d2103a1e0a1542ca1148f110a7079590c8a04058163f0a890081707848442a140c8549d099383e381d924222603140426a269d03c5222940d49908044181443a24609f0c0885a390989406170713c141502a2c564c2112c3a3909170e8a81894034950991814822295c70430105c46570b0f01628098f480541f9b40c290085c0017038585245,
0xf1acba96089e01e4f1a2284e33089cc0640160e8066f068502e772718c362f0305c3c59058d41057108ac12161692c2e2301100ce6f0d1b05461119e43620108dd26bc040a4043605854006f301e8445e0b8c478501c9ac1e27000d818280c8c14ea7289b04c3e090cd1ad21e98cb6cc0285c3e5f0704c664716198381f0a2484e68031d07857341f43c2d120d49ca9,
0x118d8042a060d406184aa8c402c189001648189bc022a000a87053081b83a2e0a1386236209101e13060541416068a0c08c029bcaa690495c6c4d0086000181f1cc0a360a0942426081584449181a80e173b260122908048ba81039e4789b0a11864350718c22110d968828d061a434210a0f4086f0d11048482a178f2850a2046634020d82a32161c438603fab8183f,
0x1f98832610c0c47a69019780e401b0f0305b1690c1e631f918526d058580687038d9049602860364c1e8fc045e0e1c48e7310a0c5c59141387c3e41a645630020a81c5d381c43c390e0e93cee19120047e29994142921948e87c128a06e3b130d0027e001f80818070502633031001017018a814bd2011504921309c582f0119032220b090b080140f420271c0e8109b,
0x88d00e1801924625e2a1a87c561799494952d97888a30c1c81e140889c6a46070fc382f0f12c2a251f11c1040101946a3d181048466151dc02491d9040c2a040d83820058a4544509898366c118a83e7f051d02a3d4a25420131899048500f8b42a81030601a351f93822560c11454310e87c3023371cc22121c92c76580485c3c1e0d0c040380891c1a150d0ec0a2a,
0x2fa443c2e1116018570206508882496c6e542d23034221e1f88e471e920ea8d382441018060a41c35361d472cd3921c1e281a0f82c9219974828901864e47e049bc44510b9b42e24251301c15138f81236069202c551b1f05c39150f00419110ac1c82021240c5e27a78d2a5038a8021900064ee87110dc408c2114c94b50505c52320d884584c0f9643644060581c69,
0x392448401a1580c190f10c122a0723c363b090d0663f0c88cbca10b8c82c8e139586847081742c3d019a85a3a0909ca85804860247d1790832310a0983a3a0d150ac6e0c96c6a9a1694c201441a241436108b04441101080a19241381a161c90c1e3f4a2641850341a48a492895016171192450330724c10640884c525512921049a1e178ca911b9842412040a8169b,
0x1e940021a0006884952b988142a109c04e4f45b385c2e0e8bc062b198d41c16041244a29100b452621c980683447a68063705060125e038645667010ac52460a8cc70440e2344e34179483272008ac1817130a074590f07c127e061e45281279584e27008dc0037078d464a60913cfa7d29964d2b61ca1058802a9d08e4f1e124845a199a41a29049902c25078542c62,
0x4726cf2811b9146648080d446370a0f89a511e1a82634158c40a511710c2a260685c1618039a924ba0d888406b0805426271d928145e028ac6e5b231d0f296211300241001041c290521cd097028dc9e4f099b81e4804064147e0214424a9018683a5a120a8583019100669308850583b2715c4265181d4082b22194643623140041a130fc684f0e08430240904c0837,
0x1d99418183c2083c71162c8383016930d29e0b0cc0e2b2096c6e3c031604e630e9303c3a140f88ca60b9380c1a259981449349e034451497054320d08cfea40f14cce83041a902a6059f908a00b89460382614836542d1ac703b0722c3431078588a512015412190f8b938a402104264f0ba38344d030ac723a0b8f40a1a159143ea0088a0462b071404c35058a83a91,
0x805836670106c283412900725a201881cba311bc50470086c001b0f0804a36059242827201185a8d231bc3e1f0c89110a4169b0102b1e9006c46148cca6bb02a0c608c0e9b0faa20d0f010370ba942215178e4126a1f0fc245d038689e632c1c8645e1a9cc1419239740c41060a83e430705c824513120a05c119041c79090501a3635a442048078a4a0ac1c9ec2613,
0x286c32320c188543d2216470544526d0486219982469089204c290c1185034181081e171117c1251080a4cab20e0885e4b071bc5c3a090fc4e28279741a2a141f4081b048ac7e4744a302e6811260404b1714c146a05864c4ad048dc6a3e1fa18284f0686054b94522c422d2e1e434a1110e0061b20138ee83040683a210320c2c260e9101e741e1046c4e0f0bc4683,
0xe8c04a5e0a89c26280e8ec482b170bc082c4ca9c3e53131d07e4f1b1a0805c1b9b4221607060044a2ca00c265100b86a5618148deac0606412411d10c24350306c062c050ac544e0d914fc8e1a91c3623019d42a56129908653050dc3c950f9982415010b02e33462744a2a0c13854620d8c40475008b0002c04960365b0ba2826141c18454460d934121a1315c548e,
0x12104624a1d1801a19010703e7b030b0ee940097c5e43161148c4900870001c1a93c6640061a842390912006381c9104e93009c0162b198d8263f019e80098160c444420b898849d2e98c2229010e0346d0d09020171a0d45c5a2d9d4363c028b0003802128ae7302a5054a5301980e1b138d41e6f30a306a7d0a8d0a26d168c0646a078d922ae0f8e8141a0924c1c2a,
0x131010ad50287046380c2d8884b0486c442d269c0182b1713030330f9682e733c1e43a22080d83432188e018371f14098a002194241651b9832621e1d40e2c078a868480b11c081c028e040840a1743246161c864513a2780a7a299d84e481f15c3c21098541e180f1108a4a21150065f158c828143fa24061c05868523e151703e203299c5063190dc083808940101b,
0x138a434921f974201806104bcb60506c50282a960703c0b8f83ea4199780442041283455101980e382d180283f1a98c0242001083a61101d84459180e48c6a0915c929a03070d48e1c21418580b0d0a2550a98c3823299c41c1906068242949aa462651417464410b09c46701491c5e601d14c46980885cb65f1f1d01e871e128385b150cc1a6a030e028280e134a653,
0xb4101c1b9382e47078646a5d01948021d000744e8b199240a42069604c7e141a4764b39ab46850128dc1a1a178e8124a0a0d4988409858669f42a303496158f4503f1b91822360c9705e53100e8b4664527cf8900a0541a51021082064039944c2a0792436241d1ec3e4c048b0de73080a80e1c068ac78701711012750f0ecca853a9f0a67b0c0980e70068dc9c6a,
0x170ec222a081243c220497c62520a8fc2e340487004592916c1c511a1e42848341a8824627160402f088602e2746284144a161b4482c0f884108c020743e440fa642657121d44020140d4067f0c8cd0cba1f9a49e8b048e03425018b44439098a484451f100127a119081a41018750ca63cacc7e3f1e9606c3e1090c042d1593886442c204343d0905c62420e99c161b,
0x5b542c5d099e47643160c8b45a371bc0a59050702a35041083c611c1b448380592880b33d2f00c2d0a0583226121e85a450f150543e118b42a15080646e5c08a1c3a45091002ca20e88c6c561498c227e021648047050e05a310c0f8162c269fc066b1696c147a1b11c3a3107160181b10168824e1e1080a2d1a8fc1c1a089903a4d019644c49170c00a1d2d1ec1265,
0xa920161c1615454560d8f47499199445e4c3b200242a018e4442e209701e581094cb4951511c124204148563307868404c1128028571c99c043909060182c0686c6637168f016382c9dc3e30000e40c590a0a43e3b038b48a5907944684011964485f0c2187e480387438240d17052a21a0d8cc99269ac1e2b192404e6f029ac6a35289a0ec991e1482617138d81e37,
0x706c4044139f8121d130ac2a16068b156ab04a7062390112c202b42224304f020782c8221a7418380092c004b150d0203721ac80a391917c1252321f4245e0e0c906ac171502640138a85057239782c69018783034321b87c49098d822190aa5c66583da34107f140a4546e0d89430270d0cc041e040b42e634321c3aa103964e299190e0021e04074165f0c9e12693,
0x1c8f02e281d9c4141d000b8cea0081045235038e4baa6098a88c4a12a400c1e1d0ec40802c9f03c45281a47a4a0f08cb4992a97c2a29112102449128b026181316166b7279f97ec7239247e5041a2834262a9c0084b1611890480f16c98ab080681a4a01ab83c4d160f4185f0f8880a1e13978181c049fc2c35351e02817121081e83118e4122d1513c187010084323e,
0x1c138e2891e97cca8102a80a8b80e0f440300c89ca8602e9bc403b2493c22510d1e01c4a128e06c5d0594830631ea601a65020b82e3f5eb002840088ac986c1c1181e1b068712a993a2085a6d038788c7a088dc6442289ccf48e2292c3a6d0e890464b018b91ab504a20944e1392424192aa3056730a94054a9111807c6a0c91c365c1892c142d068e06e73049ac4c41,
0x139a80ccd070702c290a0a89880059641e2c1f16104ba10224d090071c04471079d45a3200a10061f171dd16c02f18c28183da243a32532c0443a0b8d49050118b812391d9683e670107d1a8d0e13850400c93c486b1114c1c7a0087c001f0a85c5c31140d864521297c0643040782c160e094b26d058b45c4d06a30884c26264221a1b8f83633058745e3b0110cea9a,
0x198241a0b1d04e37120e46a361b9f48446110bcb89819928848e0a9005a55140a87a420f8c42e482498c34863ca3c52291008806600310c705c0f93460ab2191442210287c3028109106459090ac8844182545833060b41a421da545647038b87c410d89878a006074006016229169709864201b1a1a8f49a0b15c121e219347e400f1f0081f0290c90740717c428d,
0x31803a3d0886c4a52229806858001c43e3c0a860043a069fc1c420d0d0606c0512c0e1f179841a2d000e8b88c0a124564f0b05c7a520d09c1a1d021d8663844a90202c0f0901e1c1a144de93199e8289f150fc78430c1a4346e0199840540c98c844e13944563410a001a52019d83868149405ca12b160303f3319c141e040b84e2b0307c4a421a9001e380f9140266,
0x8bc002f09868744d211702e50010800a3a060e42a5e281e43c32130e078600088000202093c0c66011ec20380294c5a4e0994506b30d8f80c76081e82e574121c101f14124de97119d914b1319a8262b020e84a2d108c054350b8a46044108ecb2960a0643a250a9903a620587864391e9fc804813904484b1f9782a2a0c0d45a3d018e810431b120383323270122e,
0x101347472160f85a9a028800e53199082a49272203c550906c3a9a0c8fc208c2898cf884029ec364724ac0082f2618490640aa7c0c712d19c045a312205663111b08ea30990498541d1dc0820060780c3a0487c6e63120b8744507908062f118e83eaf088b062710e09830480314c205f2d9c422751f924201c0c8a00620010bc623a211a026581e9ac1c1d1d16c142e,
0x2c9700e7b239d4127608870004c0c0a44a3910950625a0f9b43e24159741a1e1994832350a144aaae078b45c32329cc3634179140a5a4c278462f07874723d1b22c282b01a442a19030803627088e02c2a0507c86bc2d2a04023178c448430498002950e9a05e5b1697060301d0f0d09c179341a390b0604222028bc763b058b8184b0d18c2e17041d878533c1e8ae6f,
0x1e1681271110ec10202312c30740d0a06e3f03968a0642b9f8261b1e92c123a161f4107b301b43c4e151409456009b01e6b1910c1c390a104244a0e0f990d008a30161f372505e3c239283c25201e430500692c82a20b8d8502b1515c667f060b8345d14990403c2412508bc168cc503736a100c5a090b00e202c9a04c420e8cc30571196816430a068364f08108a25d,
0x20844e382b17c0844321e452490e158ae9f0b8a80eab048802c1909070143a40a80181f0a8ac6c3603a543847219541a2e01884dc7a42aac2e180a8dce4950d0fc464c0c1e416b8192104c2d1410416601a1280421211cc584f080b43a26090e0c87418930022100084eea4080741c1e1f2302c49151d0102f26134b4c50f8c846a40293014661c218563f110c05834,
0x1e90c6e480311042450c0d8281b1088c8a9949bd84644050802a41169e044220787864660c95c0880198e416530e9e04231051ec38340690c5c4e0992820882630832292aa1034350f1a06870221340a21131ac8a8d02910da710a9604a2e0f1700e4c23ac4466c2f9b82a1a381f44e980e1b86a51078e4262c0f95418841f9043482081646ad2048bc5c3d191808040,
0x493104aa2321016201216818530b0dcde872b9a80830080e454ad108f0261c0f89436280f98968c32518cd673038843a3e0d1200e440b92498c80f91826982111c145a2c9e0063011150643a0f8f4482f1faa81e4b0619884860fa045ca51510026380f0cc5863010c0688c101b44024010ec54360d974568f008c0222d219181c2e0687c003b050bc306f3ea30221d,
0x513052510da086c4927180022200088241d030c076773fa186e57030ecda95148ac4630178c81a661b27c463b0a128542a078b8a456148dc1a767dc042c1a20a5c3c260707c74551a108289004084605b08078363f0c0a8765b1813568c0319e8ecb9028c0fcad39200282c0b864048920920a85440214162f0a1d43018060e80289089ac846e0b0acb8a00f938f088,
0x161a40654091ac74461294c046129988281c061685241168d0743d0f1cc026117954583f2794824590e8d07e941c174603c138b43e5c0208822393da483236101540e300e89ce2960d15c0e3b4c2881a3a07180283814960182f0d8d412211d9c8565004910342901888c4760694c645a1c9cc1080170cc18203526c2c410a86c502c20124204b31994042233a74242d,
0xb8681e60311ec0a6127964703f2f27c1c3a098743c3e0892cec9a351bc505f0c064426d108903828068bc4844191312ea31aa500c22372203e333da0444451a164b8601108c3648068802e2b0a8b096730fa284c2e20940744e1396414211da841030080b844314d2e050381b9e4da8d1693c221e1f9281c660c1244a3a152dc164c0e93c1e1f2095c1c760a1947a71]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma residues7_12_ok : table (modTest 7 4096) 262144 64 residues7_12 0=true := by decide +kernel
set_option maxRecDepth 10000 in
lemma cover7_12 : ModCover 7 4096 := by
  intro r hr
  obtain ⟨w,hw⟩ := table_sound _ _ _ _ _ r residues7_12_ok (Nat.zero_le _) (by exact hr)
  exact ⟨w%512,w/512,of_decide_eq_true hw⟩

def residues7_13 : List ℕ := [
0x19110649914a8c266b24a7c566f0c1a84a5a0101058480f8991e94158d86e402c2e806030081000044126130b02638536b42918cb48e0e1a528c0079d87a5a0b90484a20100c66601f12c8279349c08a61110f016440080c000317988508c03150ce671e2c80402229502043271ec7e70048c0728610094020200008925e2535c767c0520044853aa4c0201000040000,
0x209bc9c950418434ad011dc40ac0201404062a284b87b23ab80445009dc10540b0b00206000184a950f09c0245001142c754729018440a148b8db29a28805801814043126258a0a3112fcb6670d100080425a180231000c48c91262e49ad6341c40405321a81ab535aa488fc34a301e53050c002050001412890d8a49c5a138e406044b290222e4b2ad58d027af86c51,
0x5539ca09406910242e783f80a06180c82053119340a451711c38970e8a00607422795ef72d170509c21ba41e2f04950e09732a3cb65b2899170dc261380a310101c905f683440877372ec9a4d020184cf90081c000702114e4d62338c0a05129301630259f438c00f13c9098081d83a5d0c14440682b2ec36742ea70e0c0018183e730a0b4c66b01914405c0890c302b,
0x21958589b149c0424e1815408080910cd0ab07a44785b071b02a52038c48647170d0b8a4331ccb8ab00b20422505150a482148e06e9f2c178c4990281c06085129c1830031dc345e209900c060e8fc428e4bac40c4508980423d110908a450102042f50da98288805a244623222045e33008200008189dc4a8d0f8f8080751a99229a0c1046245311b05c564024828c7,
0x16a4ce074059844c5a0302150af46ab0aa89068c0325126afc0e0702024165427451169814a3068431e21442a53f20c38500c8ad14b5362683eb3040c446eb3a1e85a352924ca0700622486d401824e4853bb082e9007110ae5f02820202f2112036401f9642a2d07ad452651009804091520c2e2c38b70463c0301c5a820e0a40209000246a52131eccc9e159242276,
0xf0a0ac76402681e4407a64666c0ea5c2643019b4de90043080c09020285e78239d812451d9383241109a07c7116920467c0d8a848671b9a80e080ea3c3e4f109706461160d8743e128ec123101828593710ab03c5d140e41e6c18118b67c3ea10e67b2a364a08c091800a090a9ac040a24148c6bb1d8f48e601820438743d330020a00028783c3ba84be8b2e2343e27,
0x1cb5c7a9d3c24430901b944080b462983c69051dc28a02122c0c0a1bb480232000c814452ca5c302c12134f30d3fb240a6d0f0fc504b299582c2d222d8060b100f942a10914c449603824143119a6474862ca3c8e531313010080d97844b90102c8c89070c072690e2980a0a332cc36870082c000b2115c28bb39d882c52088bc68602012910c31c8fd0ea3052a01854,
0x90bc2843262780a320302c808c039b45e47059141e302315002551b904060c21a8842260e94014c22896022b50b908987312214ae7f2a2042044058c4444e010309c9d1695c56580382834d22126c9cb200830000c0d0ad90c80282c68530695044253da183840040247c5a50abc0c6d1b17c3a295d3bc8a6d018c8586414a70462440228448e2915c206c0a0b8443d,
0x319d8404f24a401c61381f8fe9b41280040d1c178491029aa45e34060c49e7b07150020d0003470871f13138cc041b520b764b6092750e0a80e0b02830e8c40b948c898021540c3239a343441151c06445203944027179b86033101f414a12926c44a5442f4fe8b0402815051f2ac4e7b0e9d0b486019541209150e0080c279c47c9517958f87c04abc525900248483c,
0x291bc262f040c83e3f1724c0a0d359e46c523cb1c9a962719c0e0c3ba485239019880c920220496973f2308a9227968508426218a66301918aed81299c126d130ec0c550ebb020304e2e85c350203512b63d510026200188100b0c8b028600e178429e342743e281e99c0246001182a2e432906255038c8120a030302e7f0183516c706114b47d2c9d088780b8b46c42,
0x41540c460026848240f1408a460203886932133c1232403a476731c9d062622b1b00c81118f4e4b95f3308a81091b04a4d5db24624617120100c33a944e4c018382cae069dd5cc9079840c0d0d94490a01a90c1a4529a883c290e9005a361c940040e17aa4809c0482c362b11a582e880c108020e00038140a08a001a31021884eab3ea90423e3eaac64a121a09109b,
0x492bc2054128f09c72040340c0e3c22412550103c1432141c4cc691a9807ac52aabdc2e60083c000f1e2383a2a059b4307f140e8dc9915270ce681f9981c310c0b42c2e10acc686c0483122a92bab8583703a04d66f0f1d044260b2800a0e0d904ac99119387a850502cba71091102499201652505311dc48cb03834884723a645e630c148745d118955cbd1492c4286,
0x362a40833058c8906023320465c0283c14553b24c32421c348120d0a94c46ac472fc563835230d27106abc4028269a0266c111cc063320a50b65c0383978fc5c318545926970306b05030b6ac1715c080f041183a5e010cc160b002d8629a0d240fecf1d0fcaea0008cc003315b5484491e1390e9c113702a76081840a9a0d0b0060f00228282f1a2649674159283475,
0x30cc60340b8b874c619914b05f2f3d05c790b180568c1c104140d0d17cc66c3ac3c0610089504e3b341c8443e0f8a4ba95188ccb09834214160c101a45a490f1006432010401e773330012620303c1ca1028cc865700840001004038403f42ab01246542d8aa6d289c0b25e18158382b3e23866a825a987e7b090c06e5f078c4824a022d846681a94c6047452a0b27e,
0x7a84362c011e1069805834100f120943c2a0d9d4504c009e0180c1316cae60080c4286c1d25c4c4d185243e743aa8c0e3312238448638a3ca084120f4645502840debb178d4da8103a2814623e29482651d23c50a437ab850ab302f4886331a6414460e10454390a8bc120e142543e5005a48322d060c870b4209c00e0f17a08081012258868b1f96866773325c2680,
0x269cd56d71f19c66c84fb287cd640288ac61020442ab50fa98aa920483c0e10453204c72261a502d92a1586a91239845e4824b60425d09150344205988f4dd1109c0878018441a320c2b8d07c0f21c1033059181ec8171bcfab22732c3c7e2f47028440a264041104228140e24a9cbe83061543a6a1e344021100044263003040ba8d29b24e88408114129a592cc725e,
0x7244948c00a9b0342d0091c0047171900c11108fc3e402424422450503cd8b0281c4485c16128c8a052318a68b3b26c365f0611894751a184ee780b0bc1010031e022316f3903a510c0b8345242b7068540620512a90f27c467305838866f048cc0a110e8ac2e60168dc60631b10c5271108a0c26e2d23c64620603582fd1113c288009a24b6733b22c523a130f06446,
0x10d01a46092a0382c2a2a4160f0d1ac4ab9008d00034021584e67019b8525a1a9101a8102048c06f422b47090381d4d89324aec08471b180265406038046e038442e530a9105e57019581a0d048403043118f8c492018483a411c1d4a259050cca69b20a70064746b5c0456389d028301a9b0aa62483540412159640256001584269100a52cb90111c02120004986e3,
0x10a3c4e5b12099c6f8179e41a0e158e470981b14c4a2508b2030602d1d07a4e46a5c0c120b38ca8633036824452ba44763f0311c8c620d29c0a6e2291c08341aa004a3d5bb345c49078c88c460504016332517c24313cba09e6716a0c906c040457cd21891c0a5605a288c8115af8063449a640a120f8a85e8b021b81a621234440740291c7c722da19028100404503b,
0x30418724148a6cb4a6139c8367f051e0e47d0a184464f110a054660d8b498502f994acc207a48081301aa43c51180d418333a254385f16a8d1ca5030d0161023b089e5b1a11539040f0acbe702192432cd038481c46201c406132d3309c4e0d9480e4710a5c46270b1b0445d188d012111d1001c8128254705f0104c180f08abc4a4e3e2796cd92f9e92ca50084c0013,
0x68cc84ea1c108589c532ac3a750028834ae129a008632498060482b32018103e218784f0304c446912970d29d099153eb86341c226d041b8422912ab03c411e9a0543a122780663110fca6640683c5e6f5a329a2e1098c42a891fac81c0e178d932bd04158cc7e0118c0e342fac41411040484e3c0284caab6080c8564b0b34c10470c90c30531995506a7442a860c3,
0x511cf6875e3b85e64048d022320703c342e1616422d91c14808142298ca6b724224b2750b0c0a47a0d2802e6c0f9a990e41998948e7109d08cb6100a85a4a08438302f1898c126e1991806140c980bc710e1080e13151ed02b65e3a5c4f9058448c8a0298d46a7120f8745e01050f2f2170dc125608155209c109401c9a0085012123a234c6a80c3b410340e8b01678,
0xf94426af3ca007650050d04a264ba74d0682d21ceabe03051009b4bac83e2b0e0b47e6735b54b8680c94c2c892d9746057352e0be9c081184c3d47a74b85c060440e63251ac246d0a0c4a8c3522b4a465070cc804c148ec41704eb01309c1abdc6a61168e0545a028502e440ba641878122181013221e46e431a95044c60684014122494c2a61101f8d6944ca6d64c6,
0x2f2ac1e3328ae0609b018d47e5b1e1741a110f904bc951f934e08807a282432109005caa15130386b43a540435018552c9e6b35cba72160e4fc951b1104628070406e6001a080e143fac490f7241841e0f10b9c76743d2205ab128a104ecb1a1b402150005490542ca60505b2023470c70584912bd141344c4e359e848273224416470484cbec425b742e801b1b0b45e,
0x71e02a452eafc6235131a07a3e351ec0c821f9c8584b01120245522ac03044111403b220d8b80a35009202a3122368cec04aa7ca266190d1108c32a9c548d1728c2262061586633099b40a152617838a7060487c9633b1822461b200d68c19a28184702ac01014020d4868320a1044290f0b0646e0c8bc2e302d9a4dcd9142143c750504c9a69231e01634020540093,
0x1858507c038d4d8b723a050c8e0f17cfe9c029203a2d332d0425e11330b46a098c81a120324c04c903854364310a1cc6bc0691c021600058606f00324764003a08a27105aa48266180d87c4e0d14cdc922fb2808482e9f03a521e1a47451159c41c111c97c0c3518b0c1834111d04a3e0518c16130485168b8158e8783f0ba241e10101a8064853ac40c151ca60d285,
0x3923c4c263d28111200d0bc0657150eca68307844caae12174c46e221240a16138f42010040d4c2790e2b830300115c8c6e49b082e5410a7c44ba068d02aa10095c00576130c5c4a0405490776cbccdc8103120181310144daa2229208c56020581663239880ec313a585e37249b07441289ec402b050501a6e2311cac8113ae4229a18920fab91dab4b87317250567b,
0x3b247252118a4a2951895c088b2713c10480a0c85c6500a6c009b0a3648abd3aa115ab20684c3e900e0b83c420d9d864a21293c12351d9781c6e24a00524d171c018630ea9c3e2c3b28c76872192938a70c9104828088cc12151d9f80c16139395cb13925c1614101040857170e0128200a2c1c123c2d90ca550b0c5c7a412bc72421289c36600ea205e5809a482c31,
0x23a2846743b2500e570322c3e980a1542ca1148f142c9079588295040582a6d04920081707848442a18124549d021e4384327a94143536ac0426a269d03c5226144089b0804418146039858b81db885a3926348061709988141502a2c564c2112c3653121a47ecb0315c2cc20991814822295c70430105d18a031a486c61269400479219e8483f0085c00170385952ce,
0xf1acba96089e0e2751a2284251192c0c070160e8066f068502e7739a78362f0305c7475058d41057108ac12161692c80671ca20f0780d1b00e8b0b2bc1e340326d26bc3118c043605854006f301e8445e0b8c478501c9ac0236000d862790c8c016b01121c4c3e090cd1ad26d3dcb6cc0285c3e5f0704c6647161980a790a2484e680524cf897341f43c2d4bb9852c5,
0xf9080064060d406182aac0402c053e01648189bc7c9e2f9987053081b83a2e1924c6236201341e130605414160bb08c08c029bc966b0495cf2c20086000181f1cc0a361cb604897081587a5d45a840e170dc58dea808048108b039e487240a11864350718c221138a40828d0f2204c864ea7c086f0d110349933ab48ca20a2046634020d82a32161c438602dae82ad9,
0x5cb5c32610c0c47a692b1e0a68c04a6c0e6f0f9481e63091e104ce058590c9e038d896d8028608e781e8fc086420214869c5e2f45c59141387c3e41a64ce871792966dc43b58563b39a181ef319120d29629994603724364e87c128a06a553a3982a920ba8408180705026331e2e81017031bc14bd2495104921309c4640011900c3609a28b080140f46c451e298109b,
0x88d00e18019246a62119f876b41799464bd2d97888a34ca8c1e142e9a06a4654cac382f06a4c0449031902a6236a2c106f2e17484662d9f802491d904226e040d82a463aa909c6924154366c118a83e7f012dc4e7302b3c20131899048500f8b42a81030601a351f93822560c114446a31a286058179e822121516cf6980485c18480d0c0544d0891c1a15128fcd28e,
0x34ab03c2e2c9801857020650888162346e544aa60dcee1e1f88e470f280ea8d38244101815bf81c352420472cd3921cd6844b25c2c9225ab924c901864e47e049bc44510b9b420634bae41c15138f81236069202c553124c5c39150f00419110ac1c82021243e6b27a78d2a52324c021900064f8e711978dec82c22494b50505c547204c4c584c1f2cc3644060585485,
0x392448401a1580c190f10d12aa1b2f03245090d02c462c1848cc90b8c894996ec1c6847112d034612725c5a3a3f440a858048602c811712c32311926cb2760d150ac6e42a7c6a9a339a8201441a241436108b04441101080a190e94c1a161c90c0c494a264a69c341a48a49251b01617211ecb50d0724c10640884c24562e1a5049a1e178ca911b98424121f13c169b,
0x1e940021a0006884952b98826471d2204e4f45b3888700e8bcd6d0198d41c16041244a29100b41e931c9806834343180637050606a8a038645667329b0864b0a8cc70441c264528e282589eb34ba941817130a0f49919a082a8a061e48cbd3e1f84e27008dc0037078d459141fb44fa7d2996480cb3322152e947a9502bd3a384845a291ed8ae2049902501078542c62,
0x14278f2811b9146648080d43c760d2a09a511e1a8263440a6ca4955f40008580685c16185fc4544e918128406b080541249422b8e08046264d4723122c2c9a2113134c908208d67b4db38d097028dc9e4f099b81e4804064f89f1d29c24a9018684c69120a81cbd0fab8669308850583b011612eac68b5cd08f22194643609958041a130fc00580519022a20904c0837,
0x726c18183c2084475162c8383016930d29e0b0ccb0772096ca28503160e4d2149a0824d140f84cc6159c80c1a4bb441449172103445149707aa60d984fea40f14cfeab0120cb51e37a4908a01896060382614836542d1ac00830722c3431078592cba2829412190f8b820c302960a8a33126c8c7944a506c550918c0a1a34b703ea029b28462b0ba048e63030dc3a91,
0x8058ba7d0106c2834129005c662bad8d8c4311bc986b0086c001b573404252059246c62332805a8d231bc22351421910a400a8c7c691e9006c460c2491b2a02a0c608c0e9b0e8ac37a041037693ac2215178e4d6a41f0fc18640386956c709aa4a068643f41419112401e5735a543e430705c96531e144a05c119041c79090501a3626ad02048110b0a0ac162742613,
0x286c32320c188543d2216470544526dbcea219987eb3089204c290c1180e8347a781e171117d22ca1d90818b7079e45e4b071bc5c3a3baa84e2827974d286141f4081b5a314907844a30567c11260668b4c2744aad0586478b4048dc64491fa192edc0686054b94522c422d28afc34a131c28061b20138ee830406826630320c98880e9103a991e10456bf0f0bcca89,
0xe8c04a5e01928806810a9c482b0930cf8b46fc043e53131d07e4f4fae4805c1b9b4221607060044a2ca00c265100b86a5641a841cda06064024a1d10c24350306cce902a194544e0d914fc8e1a91cd27d0b1e02a56309c03854050dcfcf50e378241522a8c2e33163584a2a01250a8700d8c43c914dad8504f049616aca0ba2826141c184669b23a08121a43a58548e,
0x12104624a1d1801a190107012aa50a8cee9444a70cc76181648c4900870001c011c00a4a54354666f0912006381c9107299009c04043198d88e48019e91ce22c1b444420c268849d18a501637010e0346d3724c20171a0d45c5a2d9d4ae78008e00038021289a7502a5054a5301980e1b001e81e6f30a30767f0a8d056cb1214542aa078d906c8168ec141a0924c3255,
0x13100c6df028700c7a0c2d8884b0486c442d36a0c206f171303033029c0b2893c1e41c49080d83432188e018371f14098a0021942416013bc32621e1d47476098d468480b11c081c028e104a91ca003246161c844523a2780a7a251dc966c219683e2f098541e180f1108a4a773e0328120b2c28144d33c061c05868523e15170e6740da840465190dc08382727c101b,
0x138a434921f974201817be4e6e70506c50282a96094a1111aca8c42119c864c04128345542a600e382d18026481a98c0c652b15c3a61101d88a65180e438770915c929a03070d48e0fa4418580b0d08e570a98ce077299c41c190606886a449aa4626514174109431a089e9739a9866641d14c46980885cb65f1f1d0088c022c40a651b9545286030e02c6e189c04060,
0x1dab8101c299682e470786552c91321c021d000745ed019924604b069604c7e141a47a5139ab48e9b3bb941a1a178e8124a0a0d434ce0985864aa1c284cac2158f4503f1b9182236281f4b26148ae06aa253ac8f8900a0546857452dc2064039944c2a07924de78422d440530a20828b00922c0e1c0f0c0329a1920cc6932f9c88e8b3a9f0a67b15a580e70068dc9c6a,
0x170eca6a4081244a4142264847232abc2e340487004592916c84851a1e42848341a89a520b18c402f08860828e46284144a39bc4482c2e1a8108c020743e440fa642657121d4089c352b038c80c8cd0cba1f9a536d4048e030780131034623b2909c511f100127a11908ce7f018750ca63fb587e3f2aa0c98601090c3c89159389e502c2044a510905c4c5e643a8161b,
0x5b545097099e4764328970349a371bc0a59050702a350da483c611c1b46c6e0592880b33d2f0565c0a058da7a1aac0ae630f150543e118b42a1508064ee9c04bbc3a45109802ca2091bc6c5622a702a82021649853050e0243657ac43e80269fcfaba1696c147a1b11c3a3107160181b33c78824e1e108e687119481c1a08990ce6b01964946d1c9500a1d472d01265,
0xa920161c209a0c69b1d110749936a305e4c34a5c6084018e4442e209701e581094d86c3542f822493cbcc525d078685ac51128028574ea80043909060466b0686c6637168f016382c9dc3e30000e40c5926a20ca6d249e08a591d1b0644a34b00485f0aa4c965403874b66b29a34c4aa1a0d8cc99269ac4e404124c4276369c06a35289a08caa1e14826172c2681e37,
0x706c4044139f8121d130ac2a16041642ac904a7062390112c505042224887b020782c8221a7418380092c004b4d43c203721ac80a39061e8168c48aac90c30e0c80cbe54328eab9138a8786b39220547d018783034321b89455098d8221941a68665802328bc86140a51ed71a920d87b0d0cc041e020e42e634321c3aa103964e299190e0021e04074fc860c9e12693,
0x12148946236254141d28b70cea00c2a51a91038e4baa6180e88c4a12a400c1e27978408041ad83c45281a4925622168b4993824866830b24c2449128b0261847240d6bf279f97ec7239247e5041a283c312a9c0084b2b2dc90483bb2924ea080681a4a092dc5074160f504bd108bc0a1e13978181c192302c35293c02817121081e83351cc064b1513c1870169f0aa7a,
0x12a60e2891e97cca8183d04a8b80da2840302017542ca14b0042b50e20414590d1e01c4a1aa2cec9d1c18830631ea601a65040e4326e27b88c47a16294986c1c1181e1b068712a9930a109677038788c7a088dc4291289ccb6bb2292c3a6d1c20432560b1211ab5072506ca22dab824192aa305673349d09aae111807c6a0c91c6e781892ccc89068e08cd5181c44c41,
0x139a8450907070d47d109b0988005964104b01210e8c010224d090071c0c4b1333dcc26600a10061f1bbb936c35e40828183da243a3254adc58680b8d4829e118b812392717c6a790107d00a40c288504040a30486b1114c1c7a0087c001f0a85cc4654025426b71297c2a79040782c1608960b26d0e1885c4d06a30884c26264221a1fa983633058745e3b0e119a2dd,
0x198241a3e2b8726d079e86a3602a103a92110bcb89819928848e0b22d78e0140a87a420f8c42e482498c56b338bdc5229241e418c437a0860a40723060ab279a814390287c4643109106459170f0088418254c0671b958a286303586694201a47c41090dc78a006074849646b4d7abd09864201b15a18f49a0b15c121e219347e40994e0081f8dd342e933928020a3,
0x2622572c10886c4a52332a06858001c446600a860043a5fb34c8df0d0d0f8a00512c0e1f4bae8023a000e8a48e0a124564f0b05c7a520bb241a1d432d0663844a903c6d101841e1c14178de93199e8f0a3150fc784322a10346e0199840540c98c844e13944be6810a00a27d141f9bb1d1494076e32b160a87b219c8141e061644e2b0307c4a42159f41e380f9140266,
0x422842c36098688c59211705873010800a3a060e424aa38aa03c32399d478600088000202093c0c66011ec20387547c5a4e1d2a07ac1021c4aabe081e82e5735a58101f1a9904eb4119d914b13ead01a59020e84a2d108c0626642308ae9b61b6964b50a06426370a9903a620587864391e9fc9c52139040a661f978827d0c0d45a3d018e884a51b1203833232707e87,
0xb9e532b2160f94ac102880f2791b15c2a49272203c550906c3a9a29170208c299c8b6e8029ec364724ac0ba6a2618490640928c0c71271ac045a0aadc8a71111b08ea33627498541d1dc0820060780c3a0487c6e63120b87445129ac42891317c3eaf0819462714b29c304808a506883162789cc134a7c201c3ca2c062035a38623a211a026581e9ac1c1d4bab42070,
0x2bb680e7b2c2883a8a08870004c040e83ebc10950625a0f9b406ab159741a1e089c03235329e03cce25a48724601a543634313800a5a4c278462f0787486cb1b22c4077613402a19030807281088e0e0780507c36d42d2a0283735a9448432a2340295039c45e5b16970cca10d9b946d4179341a390b0616ec3100c46a49038e8184b0d18c2e173728c78533c1e8ae6f,
0x3ea4012711996410202312c16840c920825d0396898a83da84261b36ae0123a161f4107b14a1c48601514094561d2bcea7d1f17c1c3902aac244a1414590d008a30161f372505e3c23928b8882da443c620692d48a80b8d8502b1f26110ac3a2b46c793aacc3c462412508bc179c8b86b36a100c5a1b26c0e2017a144c420e8cc3057041c422650a068426102254a25d,
0x20844853053403663321e40a8d0e1580ea40712c0eab048802c1909070143a6ab90181f1c1b86c3603a5438471e244765401884dc7a69b582e180a8dc5ebf3b32c8e700c1e416b8192104c2d1410440c81a1280421211cc584f33a644aae090e0ac7a18930022100084eea4080741c1e032902c49151d0c88b22a906edf0f8c8d0a70293014660fb64563f110c04c52,
0x1e90c6e480d24c42450c0d8281b058e8a2c65545c464405080dcb109b549e980787864660c95c28a3198e4e89f0e9e04231051ec38341a9605c4e09928a49e26308125a2aa103435042546870221340a21131ac8a8d1331cda710a9604a2e21ae40e4c23ac4466c291cc2a1a1d2f04e980e1b8746d078e468380f95418841f904348208165d0f0371c05c3d5c3648040,
0x493104aa2321016200999480870b0dc98af302582259080e454ad201f8261c25a2878440f9897ee32518cd6730388444610d12026700b92498c80f9193cc121938145a2c9e106b011150643a06a10482f7c3f41e4b0619884860fa045ca51510026380f0cc60674aabc688c101b4c694010ec786c3e244568f03a343c8a2aae0104c0687c003b109dc306f0fb38221d,
0x513052510da086c4927180022200088241d2113c76773fa186e57030ecda95148ac46301d9141a664f29caa710a128542a059699cf912244f6fc02c1c2c1a20a5c30640707c745508bd0ec9604084605b08078ba7543ab506931813568c0319e8ecb913908fcad39200847d0b8644efb1717028944021432794cbac3018060e974e2172b070f320178b8a00ca6ccc92,
0x161a47e902f21c74461294ce28140b40281c061685241112a0ac594eaa0567410248583f2794824590e8d036c30c9bc603c138b41a710208822393da483236101549c762814546c30d15c0e3b1f29c1a3a0a3a82838261b4545e0d8d412214fab456500a1e83a6e01888887c1521c645a37270c8cf13948182001ac8a47d0a86c502c22c1c204b319940422122d4cc81,
0xb8686684311eccc9a05a34a85b2f27c1c3a098744e880892ce6bb231ec505f0c064426d27b0494820625448441913032da1aa500c221e2243e333da0444451a164b8603eb1c364806880b4922b3d01e840fa284c2e20941c316513bc14211da842e37069ec44314d2e0103b1b9e4da8d1693c221e2714c1c660c124486c23340164c47b741e1f06b6cf8800a1952ad9,
0xe98c5c9e0f11c564007080c69c3034408671a8e0b4624d340e4de4f280a65c382086e6f071ec201f261548c5a2f9a4749a1b0dc38df0a8e122b92524c72563ab00066766b702a7a492902439058847e5f0b06c9e88128be01031310cf4823d2c0184c03888eac603a7404d60b28c465451b241a5a0c9900067048ec6a4a4e2a42e58178f41c710734076af2c1e49a61,
0x2238412220a074ce772620528f80f0d0a45d3129030372c98c9c912595832490108d1a92131805c3e0912c065b060850cae0088c0023019344830141084a911899cb06f3da68e0c340a906a650116cc2c5078e82e8317a94044d203d836570e0d434361a0e53ccd24128024d001342a653d24c58971a9c09249050ec78543e22420840a870241e04274423245aa8845d,
0x1314c14225cb4ca27e140b4063c02214be9708a102e1b190ec2c7a0288c72a91e9b1028d159f84ebb1896c94bd010f05c86019c8624d241952e983ca8c0e67008f0003c0c06882ad0887c1e20098e536a3334ac321949ac4527508198082315bc49070261880272150ac163b1f9089cb54a2f42c4a002143e78231305eac259b9e6f42fb18425558394085b201040623,
0x28a7c9ea03ba148a72188f00c8522138506b1b92470572e2d45a69331e0569f2522c07102b9e80e5b028f0264b152d04262129104a99399d800bf138b862852ea202c656eb9c424659b34183b08ae00a722e24446770b070446d0308c54411e9107a99119144281081c4083c0b1c0a8f0392a0a25e0796890ef27ab8c48d1f948b677080e8bcd2098785850118c41a21,
0x30218388b504640e3c2bac4e89811a85a7030ea4c223a081681023068ec7e88349ac087c09210a05f389e11a9a039c84432249601e4c0b92850a703a153ad90a0e44e431d1e0105b0c8dd44ca130bc1c21041343a353d22d14950907cc8831aa7038571ac80366f030f03e471218518f81e1141ea40d8d82a1d1713c20201ea00dea30588848541f1800e230b2300c72,
0x788452420b9946c4a582f84e6008880ca79301f406240132c2e1c18138284b159a982c60e1e4103c0488c4455082545840339b44c9101090ec86381e44078128c0e4a164ca0885c0089000241d988e09b189f0ccee0496c301b042142e38092e0124d06088b6af0c9606a59180f4429a029f03e34062c8321a0a078709b32a2c864f1da04ecfa5533c227134a202a59,
0x150b0d69715b492ec71919c247139a44562b120c452521a19874562d9b4706f178f82a394db94243a0508d10c01b0e0d68f028901a22048f0225a0ca0c6e37182953ace108cc4a89224842c1d3a4f40e7c0bac4cc6e2416560e03ca30261f2fa98144d36344204c2d1e01285070ed189b4dac4082435b1900ac162b4fe973b2ccac663a43406cb251bceaad16a5c2466,
0xa92ca07f15904c28e2f240341a34aec0e24140b8c68425a081623392f01e3b09080da721a1c49e53131104c992b1ec404708084890c050f03c35091ec18671a0e896df1fab8165b242f83e63161f8229505934605c0d924c29622b2c2a1e1cb0c522d3e284a251613c0386f0d0dc107c030903c820f2c04e530e0d84446119b4de7015944c894422a432aa1da686a39,
0x1a58887339a6464851f38d7abe0b874b46e3f260449a01ae450432139ca0c71834438640f120163c098e896931517c1024061344e2f002584034179f4ac5a3c23470cf170fc589f0c194245a059c8281f1dad8d873118c928b723968301c169d0663b523a47064271517b021a92c5eb35e3144a61101b882511c920b058049f00ecb1916c1c22089301c9d0c86c644d,
0x1c95c1a4d4bab8183c09131309f1c124a85c372ad14b2020f48e4c01894324a04b2c26200b964dc95219a4024e001382c1e11a4884ad0788870b706214042504890e888369f0c4d6018f47e431f1b002250009422212f17c904b322c48eab0d20c048e190f0d67422278043d1e364e2a923a545e4f33a04924a20108023d000f55b3d109e02c392d35018232a294a4a6,
0xc8705aad121b4847e13bc81a850f8d43658119180c3d0c9c04a310a0e87a450d06c684c603348af52d988c67b442996cfe0a87c9a62272a00a250f15c4c890509032ea0c8e0623d1690054420996802a500294327a02138d4750688c0a8e1e15468a40b12c0a3d25b249a813bae43a36309a0506003b84fab50209564b619a7436370a198aa7201938a8681f1106296,
0x2127d9f2040baca0bb180f8264c352604e441b928282003894542d0708c30c41e118c89c40219089346b90426e163481624102892aa90ca30562c2d18cc4851e20406ac038f48c720b8e426a4009a050530c0741c4d14aec425652aa08a4e46b504e6c0097024210808852ae0f22c9657088ec845e1091c0c2502294326533a684a45301a4624e2121d42e1119881a72,
0x3324c76470b07c9ca11c9bc502f20a401824041387482189a06c391714004d1151acc0c009a342e4b070f01296161044e8025160a0a0040946e3811a6882750a168344a33ad8fe871b9e96cd602970884f31a5466673f1fc7aa1042381c851797526b8040f42a660c164522e120c8b8a83ba9436832f9a808685cb20cc82108d07e530b878a45e3e2483e4828a40085c,
0x2c194846a2520cdab94a2a8683b102084633018983858422f50c89179a44e305d2ec124e0d07044e93da080e5c2419940cc2a278361b042950e880d1c05e3f532ec20670f1bc12250009906940faf43a49311f03c362da28705824a701e230b2109a8a42324565f098846a3a359f8d0771490c123d1d958347a472bd0a9a229a0e8a0090ec38373e2042222031702a3a,
0x3e268ce7812af174cd19b142422011cc4c3112188a46a0a2347d121111c663c009cc144e13a2528a312118205b23ac80a2605ae410680c0782c66149807c612e2843e8b199c8142512204105c2c2c4f6c31c9905ca61d1200cd12097c604f44acc8ad1100d492598f5101e3c50298867406890143d41b54966f4b2f014f51a9ecda9614244321d0a88062d10c0e4284c,
0x4f2a0792b15948043e029cc203c03898643d059386a951494c023e000f9068c022781e7c110d07ee31a2745e8f3ca10966407091d10805894506c22174ba9908215089b2b9982c710b34008732d24c404817100d0af0d9282e1f0a08433022a2182c3a058f48451131dc304b04ab00c262528c5276063844c451c2a8a0604bc24ccbd15908263b00278f4aa0f1902023,
0x1b9640a3e1da88cc790e9607a5509888048647a44a67406094341d1fa640c9e0888c542e0d9948a9e0f8d958bc04098323936ab03c4905a94361c0623840f832a8ce677060f46ec4349b126a41a930644e158b4aa963e2d880430b0802eb843ab8582c49a54667c351ac4e541d15c0a9e0a9304a32018f882420e8dc36383e228ea755ab5c6e9c269e072490d9e85e97,
0x2b96808b31a35810730b9c4301f1c1283894563641a3d34a0042350109c947a2c16480600b8e848331510c9c920089c002743b341668001f4904c289ac2a21122280c3e1d26c5a41181747c45022184a9263b48227210ac0566b292d078781721c2285148bc40572492c321e27c484a550dac41e240919c283b2dba47a9201a18ae7b061382c5a221a482520b9988ce1,
0xa0884c6d10920084f47a648c4e36c3052b50a2c820240289c4a623c3982e205c3693aa21b8e4603f101e4185c644b44a460908c70384e2a8064f522f414263eaa046470b1307a624a2c40c86209ac4a812b16c1a4e663b408270e1287a460916c3e6428a9c308410a4c244d0093c004f038f9028e219f81a25239347a811c3553ea00b29050301917006271118c585f,
0x149b06e4b0313c76c30f924d2892293c2c21393501c4e051ccc4a516108acc51f2bcecf1463a8708c0e194be5f0d874c0871e15916ab1a8ec1c2523b14381c090f0b2aa1c9614eb40b9684634342487847282d434390309cac720a8ec0c7d0f0dd1ac92e2481c3d2d26ce0701c194869f1da0824851d1bc685b03a18ca7a09b5838381a1346c3a138c4eeb3142248053,
0x4eac12cb60ea502e4c2d1bca68706098143e321c41027078f46c5a1095d62b16d36c76481137c989b1418514961614924d10d12c262308890c09f4f2f0a4750c87c50540d9642ea4143785e400c1c410b33ca90bc763caac683c15ab8e2da1514c265b2e204c6670c0e84c3209934406f3333c388c069a0ec7e42b90ba61100d8988b352800e2748b30de7b06970341e,
0x58f840cf008a0002819938deab1124c687c49a74a69f1b2901486150bc4ab60ba3446630489c40645ab9c127d128cc6c95202444eaf071a0c2693eabc5c513a264263c191cc045d2117cfe900717044352a1a4104f07938025d158b84ec814a0030203eb204c55099c8286705a795eb3219a82a2209a14609707894307b38b3c8850282642ab2299785a75112c0d874,
0x5334c063f67370be7f05a18323a121b84c620d87802691697c58a7080943a6539a48625d0509c282332a70147d0f28c08280e0743e37008fc003f11120643e2a9cc0a5d219444c81090909271148c05c412d190285b319c848472917ce8800a13406280b88474490d8e5292c3aa201a262da8832660e8e0187307a949aa244a5c586b010a03a7a202d49cb60c16952c5,
0x188fd3abd0c880392c1e9e006d72898098643c3d41627299a87c92059f4be6b028fc2296109bc80441a99c5660030a01c26362b44236141147c554bb7944c5021a4665c342282c220e164304c0a99cfc913c2583e582090c2cb20a1c964c9140c448340d07c84420a214768b452b058d8060f8d4764e2c41e68139b5f6fb028a00c5d4c305249e081388a5d1c1646050,
0x1b8e8eaae361f856530a88cbed84fad492951a96c90670c084224e122a46a4d1c0e50c92211fc3e833223428bf23b84325a013005a420a96d9add4aadc2225041741a3e00b008a69151b026242da084c9a138c8164f2ba747e7726ac00e28030fc228e159d88c9e1f914223d129e06269222b532ad2cbbc8452311cc98cf2ca302e3b26b7d029e6ab80724a1d9e40a69,
0x6acc5a2d2c1c4a8740b88858a0259e8dcb91ca3034710e0786a723aa80103f1d1610286130cc3a1d39a6906b80f1c0343a281846040291fc4863211ac2a72422a8766f221f85a5224930a05413954125d1b0ecaa7d392c072650f0e053122eabd0485179a860e72512c3c7a0e0e41c9e078987c62118d484c12894c10283aaec52611c9c01827151107c46061f40e3f,
0x563a43ce5150c0328d0b16c126913918005008098424939a28405834abc9c560325c7c9a1b96960bf0d080244e048fddf0b312cc303b17944dc8e2393828242f2004a560d1ecee8f2ca700429291ac242508970562f0689cb0db3320c0229000a446483f200ac8e3924cd07827a487a5602a5cfe7f42a4c361f552e0243d0c930b878160b960eb42b0c4037048a0704b,
0x351b0ce9b63c78f6830f928146931b84d66b29b74ae5b0709d08940d9981c7d2695c6ea411af45231443050c9a050fc3abe16a9c90eb2798808501a9f188f4059746087078f80a291790432212313c3e94141b4b25940388c907111bc00740a9f130a019a78fe88128d044360b08c784811b251d013e208f8b01aafc0e8f39ad89c6e1d20d12ad020a45843050a06673,
0x19a1898582cb8146db3d2103a1e252e0b8d40d13110a72d20d0c8a2b9c8163f0a8904aa9038a4865f140c91eaf099383e381d924222603140d6a7102a8fa9a22940d4990d8e8b68b43a24609f0c08886980989458600713d10882c2548e681d28c3a3909170e8a81894034951ca7010974d2cc6e4c09a3846570b0f01628098f480541f9b40c29198f8f8935f3105245,
0x38a50fab6142481e4f653d04e33089cc064022144a29902bb0c0982718cccd55e3183c5914154788b0a258fa8a41a542e2301100ce6f59ad85461119e43620108dcd2d9040a400402a3c448933922c469b15150d0e4212801e27190fc1828079f54ea7289b00e500c8ed10d81e98d0734022989a79080f872595f3d0381f04a5c566c031d0785726a6c7084120d49ca9,
0x118d8042a04940223e4aa8c5a2e189013ce935ab8022a000a920e815cd8b66f0a138ba62209103067269bc16c0068a0f69428a00aa69331c06c4d27ad82e3c31a9410740a09424261e1e44449181a85c523b26012291311cba8101ab4789b10960bc611c198744a0d9691ebc061a434210a0f4cc7a209b048482a178f285082181a5d3926c1050592dd78c03fab8183f,
0x1f988867f0514110a0019780e401b0f0305b1690cd2811f918526d0c1340687181450496379c8364c37370045e0e1c48e7310a0c74651fa04204f53ab85630020a81c5d381c43c390e0e93cee4b37c047e049d014292194862ad3db546e3b130d0027e001f880771930036ab03100f88b018a870d0201140aad251ec582f41a3432220b090a6984cad020271c0e8d6bb,
0x1eb0c4a353dac4625e2a1a87c5614268949569b7446cf0c1c8243e0889c12ba070fc227d0f12c2a251f11c1040101946a3d181055ac2151dc46640ea100c2a0da343820058a45445098984e78532bc1897051d02a3d4a254285c281b4387b34289048e38a30b664021787a823f2a054310e87c3023371cc6a961c92c7658070a03c1e11b684038512b0945a0d0ec0a2a,
0x2fa446aa511160fcc23825446b72496d7ae12d230342246a50924d1e920d29a06a5c2673060a42aa5361d43ef42724c1e281a0f8c4c61997482890490104a51fa68167402a7c2e242513080af06a3c7683121e559331b1f0964b0893cc07f2f1dc32d6242580c5e5235542ad038a86a4e49420ee87110dc408c2114d8ada1ea4c52320d88416500f9649e78252ac1c69,
0x1a9a108e01fad8486f1d310122a0723c363b522c4663f0c88cbca10f8e42c8e139583a71081742c3d019a8384c0909d38d036b9c247d17908307c0a0983a3a079a498700c96ce6f31694c046a0aab0324d2e208a26132a90584424138026a001a81e3f412b01850221d4ea9928950704c1192450333bb88dc860faf852551292054a10e254e0ab40a5c5654040a958df,
0x4ba68203f168bd3ca21f18c142a109c16ebf6cb9c5c2e26394062b45a5804510f2117cf90c8f052622ba38164047a68025100144125e0e880b271010ac524628338409c0e2344e34179483272008ac002b0e9ec74590f07c127e382345281279582028262c42c4e1120c64a60913cd8980725cd2b61ca1058802a9d08e4f1e12468b3199a41a29021a82c2529b04c87c,
0x4726c668f2ba94faa91ea6c46370a0f85ec731a18be80158c40a511710c2a260b2b05078039a924ba0d8887ca210a3026271d928145e028ac6e5b231d0f296414300241001041c290521d9acd1016448644b26c968451ac8147e02144bed31337c3a5a1ea2c58301910026b32d270b0672715c4265181d4082b46234906823141711c069d0684f0e0843024019448a6a,
0x1d994605f4a2743c7137ae4624139a08c4a6211100e2b0a2186e3c2d3d04e630e9303c3a088fc8ca60b9380a412599922c1349e09c7945a9454320d08c08b41b9c8ce83041a902a6059f8e2ca0b8941aba289dc7e78062b4703b3daf872710ea908a512015466970d16d38a402104264f0ba38344d030ac723a0b8f4ea89159154ee8088a07a79071404c35058a896b8,
0x67b843667090a07c8203904725a201881cba4d330504704144c2750f0804a364345c282720118a4990a1f43e1f0c8901ca6169b0102b261641e50148cca6bb13a886c8e20204faa20d0f06c3d0ba94949d29ab8126a1d12c245d0f36c9e632c1c8645e1a9cca2c2239740c41060a83472100e482451312184d22caac348543b64208f35a44647e078a45ed81c9ecb295,
0xc09442596bbb8ac691ca90788337a95048608a3c24694b33c44651f24c5034181087295239a41251080a4cab20e0883eb83920c1ecc090fcd66c322581a2a41a14f08f048ac7e47382742e6811aa8404b1714c146a341e4c4ad141b86a3e28b20284f3fa656717522f8967b2e1e48cad110e05a990c25882c2271bc3a211927c2c261c2c81e74141586c4e0c2e44683,
0xda1456bc0a89c26280e8ecd06f170bc082c4ca9c769c6d40d5eb41b1a08c5e021d448372519c145133210c47e1a1a42c9e18148deac2f98412410d3c0bc810aacc062c050acc0601f1202d1d202683623019d488881299086531c9303c950f998fc81010b01a5e4627420500c138546207a980475008b0002c25968365b50ad0b07c1e99054460d9341a7e1315d0aaa,
0x117ccc66272dc38671faa43e7b030b01b110097c5e4316114944d4eca0ce701a93c6640061a84239012607a491fc284e9318304162b38a10263f0721c0098160c448580b899aee42e98c2229472dc62750d0902c3e322947cc9339e8363c028b120a81326cae73142a526b30f9c41e40138d5008828af06a7d149e0a26d168c0646a0d9c922ae0f8e892b94fb381c2a,
0x1f22d0ad51092c463806348904f7b3f02040269c0182b119e8f31d0f9682e734a3143a2202a607e6305904746611270f8a34e274322551b9912c1362b80e2c078a826d72d9e8bc9a089d040840a1749a7a25a34645132494328e299d84e481f15c3c21241f4f68442a50924e21150065f158c970d03fa24e8783723caa6a032403e203299c506322a4060c7089404a49,
0x281580e980e2144cda06104bcb609140f4c524970703c0b8f83ea419978044243ad85a6110198c46a2dac4283f54434024200108be771f26c4459169508c6a1199524d21c8ec26c01c214e47a15a48a25516284382345be8f485082b424291e354eaa10326064410b09c46701491c5e600c34454b62d2109a65222b81e871e128385b150cc1a6a0614428280e134a653,
0xb43ad61b938788c081786a5d019488c51492d04e8b159880a423ea2c2087371d0764b66b4c6850128dcf286159180452089009884251f0669f42a3034964326c0252001481c6a0c9705e53100e8b4664527c6c9e1b8f41a510210920af27af4383c281b836241d1ec3e4c048b0de73080a84e57068ac78701711012750f0ecca854a3981e9f0c098468c0190886e3,
0x10a10222a009ac3c220497c62520a8fc26502c99c32d141ae41c517457528cb132dc824627160c873020b42e2734b7ce07c161b4344e0f884aca606ad0f27d703f8da7532afc4020140d4067f422353aca211dc9e8b23a983425018b44439098a484451c398cc951f1bc1a410a8a072b23cacc68741e9606c3e11380042d009fc864414208343d182b862420e99c022d,
0x5aba02c5d42a709a59160c8b45a23ab4ee7f3da5446c4041086475261c448381f190c0d3494100c2d34b0c3226121e85a450526050481d1307e931112c6e5c08a1cb6c40910068ec0e88c88601498c227e3e2c4804715a685a310c0f8162c01220066b291dd54b9029fc2e4f059d4f087101688a520e96c0a2d1a8fc2a693c1f83a4d011ac4c49170c09e9b2d1ec7495,
0xda38423a1615454560d8f424f119944b2853b200242a02a9d4ca94728c768428288b4951511c1242041485633031ac404c41300e28d1c99d4ea81b13c182c0b0a03ac5241a4b06808a7cc674061d4748d0a0a43e3b038b408a707944684011964789c0c2187e480dae438240d17052a20136040ab2ebe01e2b192404e6f029ac4870221d8ec992720c3a85138d86043,
0x181d8bc6e16abd48a4002b948ab068b156ab723c49667109ec202b51330304f130dc6d314aaac14424a258724d150d0ac5e4cba04e641917c1252321f4245e2ea2d06ac1715026400d9385057239782c690921cac7e482487c49261680e6b0aa5c247e3da34107f1aa3c546e0d89430270b0fc332d040b4427110b4109072daf918cb1f2dcea9212a8c165f0aa3ca2b6,
0x1c8f02e281d9c4022e000b8b8a30810452352fa4810a7098a8984c362447e8b1d0ec948e2c9f0425a613607a4a0f08cf4b92a97c2a29112101452492606edc1316166b712a50ace2422c886542b27c342621b78908f1611810880f16c98ab30224ba7901ab83c4d47250185f0f88960ff1ea505e44049fcd10f351e07e5706a4066b4118e4122d1d999269710084323e,
0x1c139e0f41518c511302a8188cb0e0f400430c89ca8602e9bc403b2493c2251222d4ccb2128e06c5d0594940a8383d40cae020b82e3f5eb002840088ac429509978ca964a2949eb73a2085a6d289e114dd1c0f464420e258f48e2224522990e890464b018b9a10704a20944e139241c7546a90927d0a94054a90643406a031ab4365c592e0142d292f06e73049ac4a4a,
0x8ad00ccd1b0fc2c290a0a9168f12bbc1e2c1f16104ba12a3086a83fb644471079d45a320726054a2171dd16c02f18c0c2e0f2fcc276532c0443a462389050402d4c6871d9683e671c9f11a8d0e13884550c93c506f36b1cb89425b144a65209e05c31140d864520522006432f988784b0e095cf17058b50ef340245d70b162680a2e1b8f8a36e061087a650110cea9a,
0x3ca5c3e230b1d04e37120e450641b9f484461495d2e9b462954ab10a9005a55343a8a256482d8967c191ac34863ca3c24511008806600310c705c0f9345cc22191442214c26830280b140c69f090ac8844222645833060b41a421da545647038b8a4550d89896bf1890c00601622916970e2946c691a1a80ea036a9c166b1328ca6540f1f07e6f0290c90740717c428d,
0x31803a3d35a48925d22980a462422143e3c1d19cd08c069fc1c42321a4606c3fb388c52179841a2d37b18b88c2c1f4d4a90114c82560d09c1888021d85e54562c4202c0f0906e4f1a1443a963a2f4289f2091ca0570c1a4e6a3329a0445a099a8b49d72c0c56346532c1a52019d838682e1945ca11f20c303f3319d04ad040b8ccd632ab0385c1a9008462502840476,
0x8bc002f0490c744d06a202e501894cb28e3a9e02a5e281e47a59130e1baee262748cc136224ce7b0aa1c1c520294c0e600994506b30d8f80c76392e0325d4121c3a4e14124de97311fc18d8319a8262b1f28cdaae1b25c54350b8a46044108ecb2962d9983a25372d06276522c85a464424880480d13c484b14a6c2a2a3fa04665f1b23c1043339c40a760fb14122e,
0x1013474720510c5a9a333ac0e5319908b67b3cb3082a9192ed6ed70c8fcdcdd2898cf88467360848a5cb80082f45a98ccc50aa7c448d2d19c9e833122056630da1904e2099051ab24127ca49a172f010600a1a84c6506a9c9c5907908062f118e8c2b5088b0a6770e098cc720314c205f2d9c422751f9241c2d0c8a04a59010bc6a5e552cc30c0463444e831d16c142e,
0x2c970c299239d41276102142c7e0c0a44a39022449ea3391ec3e242a2656ec0199485e770a144aaae078b45c32329ccbe7817914728e0a348a48a332fc723d002d4282b01a443cb942b6c362733a542c2a309b086bc49b884023178c4a06f04981a9040e9a0049161b8860301d0f0d09c32b70467b54ad04222028bc763b058b8908740224405b041d880570eab0c897,
0x1e16920d4110ec1476389f030740d0a06e3f25a38a0642b9f88a911e92cb6a430a004e94301b43c4e3ea5152dd009b01e6b1910c2a6a0a104a8800e0f8d7232aa802e4043af43ad12b2403c25201e430502c17482a2092400e2f1515c667f060b8345d14990403c161589cca168cc5037182244884090b03c3d2c9a0724e1c0f8787b11968164369b78364f081087c7a,
0x158d44e382b17c08441c1f4524918184ae9f0b8a8f2f1029b0f47d2513c224240a808e5f0a8ac6054392acd0e0219541a2e1526cdee742aac06440514ce4950d0fc464c0e21800d33f22c207f1219816601099cfad53b2f0086c080b43a263524cc87435ad818434422924cd0091000441f230666b37ae8102f26134b4c51292c46a42b97846ab1c218066c35a285834,
0x3ba64965c031102c6a249d0f07f1088c8a9949bd89e704e2782a41169e04422142a8449d042d40880482a416532a224225228a4c64760690c62991096c208821b38322928b0c424d0f1a08ccd249403827279e86898029100680121c46cad0f1705c620cbfc4e702f9b8f27e381f50e9b0f2b06a51120e8262c012010cb13f26c1cae262146ad2048bc38b3191800080,
0x69820933322b44c3912168185342238de872b9a808301ea1190e3108f0ee800f89436280320168c34d2803cd122a003a3e07ab80e4403a65fcfe1f27026982111c42720fa38063024b3080640f8f442851faa91ac518a002e9f37bc4f2e2241446e97151bc5863010c0f6cb089fc402434a0c54360d975369f008c0222d219181c2e0c9403040050bc487b3ea30384f,
0x272e0565743310945d33ac860771691cec81030c13cbe21a68de9f1811480b73e234a2bd178c91ae61b27c463b48af02add078b8a456148dc1a767dc05eef715af43c26180c47c591a108289001a24ccb923948363f0c0a8765b2a184d8c808a2066bb028c15cb630204282c21350048920920a8542faa4162f0a1d42cd20cb300289089ac846e0b0adf9000f938f088,
0x2e9c00654091aca05834a50046129988748e3ba248e6b168d0743d0f1cc0261179548a892314d27040c9007e941c1749c66099083e5c00950763c04b4cba7a47aa80e300e89ce29619b343a7d4c288b286071804a6614960182f1a148e2b91d9c87496049103429321f8c4760694d810f1c9cc1080170cc6e503526c2c410c1785a562012554c61119c509433a74242d,
0x98b41e60062d40a6127964703f1938c927e100f43c3e2f2dcec9a351bc686b02950bab1108903828068bc6c6a0b9452ea317b38d2d5372206a753f2dc507006244368f1108d20b0021842e2b0a8b0967346b2c5449159e4744e139642a753731c1030080b8ba6502378503821ad920df1116cea821f928d0840e1744a3a152dc8e880e93ce28e2095c1c763dae47a71]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma residues7_13_ok : table (modTest 7 8192) 262144 64 residues7_13 0=true := by decide +kernel
set_option maxRecDepth 10000 in
lemma cover7_13 : ModCover 7 8192 := by
  intro r hr
  obtain ⟨w,hw⟩ := table_sound _ _ _ _ _ r residues7_13_ok (Nat.zero_le _) (by exact hr)
  exact ⟨w%512,w/512,of_decide_eq_true hw⟩

lemma medium7 (t : ℕ) (lo : 7≤t) (hi : t<14) : ModCover 7 (2^t) := by
  interval_cases t
  · exact cover7_7
  · exact cover7_8
  · exact cover7_9
  · exact cover7_10
  · exact cover7_11
  · exact cover7_12
  · exact cover7_13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma bad7 : ¬ Rep 7 23 := excludes _ _ (by decide) (by decide +kernel)

end PolygonPractical

open PolygonPractical in
theorem OMA.solution : type_of% @OMA.S_oeis_a374416.main := by
  intro n hn
  change (¬ Rep 7 n) ↔ n=23
  constructor
  · intro no
    by_contra ne
    exact no (general_rep 7 23 (by decide) small_all7 medium7 n (by omega) ne)
  · rintro rfl
    exact bad7
