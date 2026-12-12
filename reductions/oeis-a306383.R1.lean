import OMAStatements.S_oeis_a306383

/-! Z.-W. Sun, OEIS A306383. Kernel-checked sharp cutoffs and
the discriminant of an ordered triple at fixed coordinate sum. Scaling the shifted square norm links the two triangular
forms. Strictly positive pentagonal coordinates in the checked
range give an additional family of larger covered inputs. -/
namespace OMA.R_oeis_a306383_R1

def H1 : Prop := ∀ n : ℕ, 1000000 < n →
    ¬(∃ m k : ℕ, 138158 < m ∧ m < n ∧
      8*n+3=(4*k+1)^2*(8*m+3)) →
    ∃ S u v : ℕ, u ≤ v ∧ v ≤ S ∧ u%2=v%2 ∧ S%3=v%3 ∧
        6*(n)=4*S^2+6*S+2*(v^2+3*u^2)

def H2 : Prop := ∀ n : ℕ, 1000000 < n →
    ¬(∃ m k : ℕ, 138158 < m ∧ m < n ∧
      8*n+3=(4*k+3)^2*(8*m+3)) →
    ∃ S u v : ℕ, u ≤ v ∧ v ≤ S ∧ u%2=v%2 ∧ S%3=v%3 ∧
        6*(n+S)=4*S^2+2*(v^2+3*u^2)

def H3 : Prop := ∀ n : ℕ, 1000000 < n →
    ¬(∃ m k : ℕ, 33066 < m ∧ m ≤ 1000000 ∧
      24*n+3=(6*k+1)^2*(24*m+3)) →
    ∃ S u v : ℕ, u ≤ v ∧ v ≤ S ∧ u%2=v%2 ∧ S%3=v%3 ∧
        6*(2*n+S)=6*S^2+3*(v^2+3*u^2)

set_option maxRecDepth 6000 in
lemma mask1 :
    let triple := fun (f : ℕ → ℕ) =>
      let sh := fun (v : ℕ) => (List.range 820).foldr (fun i r => r ||| (v <<< f i)) 0
      sh (sh (sh 1))
    let b := triple (fun x => x*(2*x+1))
    ((b ||| (2^(138158+1)-1)) % 2^1000001 = 2^1000001-1) ∧ b.testBit 138158=false := by
  decide +kernel

set_option maxRecDepth 6000 in
lemma mask2 :
    let triple := fun (f : ℕ → ℕ) =>
      let sh := fun (v : ℕ) => (List.range 820).foldr (fun i r => r ||| (v <<< f i)) 0
      sh (sh (sh 1))
    let b := triple (fun x => x*(2*x-1))
    ((b ||| (2^(146858+1)-1)) % 2^1000001 = 2^1000001-1) ∧ b.testBit 146858=false := by
  decide +kernel

set_option maxRecDepth 6000 in
lemma mask3 :
    let triple := fun (f : ℕ → ℕ) =>
      let sh := fun (v : ℕ) => (List.range 820).foldr (fun i r => r ||| (v <<< f i)) 0
      sh (sh (sh 1))
    let b := triple (fun x => x*(3*x-1)/2)
    ((b ||| (2^(33066+1)-1)) % 2^1000001 = 2^1000001-1) ∧ b.testBit 33066=false := by
  decide +kernel
set_option maxRecDepth 6000 in
lemma mask4 :
    let triple := fun (f : ℕ → ℕ) =>
      let sh := fun (v : ℕ) => (List.range 820).foldr (fun i r => r ||| (v <<< f i)) 0
      sh (sh (sh 1))
    let b := triple (fun x => (x+1)*(3*(x+1)-1)/2)
    ((b ||| (2^(33066+1)-1)) % 2^1000001 = 2^1000001-1) ∧ b.testBit 33066=false := by
  decide +kernel

lemma sh (f : ℕ → ℕ) (L : List ℕ) (v n : ℕ) :
    (L.foldr (fun i r => r ||| (v <<< f i)) 0).testBit n ↔
    ∃ i ∈ L, ∃ j, v.testBit j ∧ f i + j=n := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,ih]
    simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (⟨k,h,j,t,e⟩|⟨p,q⟩)
      · exact ⟨k,List.mem_cons_of_mem _ h,j,t,e⟩
      · exact ⟨i,by simp,n-f i,q,by omega⟩
    · rintro ⟨k,h,j,t,e⟩
      rcases List.mem_cons.mp h with rfl|h
      · exact Or.inr ⟨by omega,by rw [←e,Nat.add_sub_cancel_left];exact t⟩
      · exact Or.inl ⟨k,h,j,t,e⟩

lemma code (f : ℕ → ℕ) (n : ℕ) :
    let triple := fun (f : ℕ → ℕ) =>
      let sh := fun (v : ℕ) => (List.range 820).foldr (fun i r => r ||| (v <<< f i)) 0
      sh (sh (sh 1))
    (triple f).testBit n ↔
    ∃ x y z, x<820 ∧ y<820 ∧ z<820 ∧ f x+f y+f z=n := by
  intro triple
  simp only [triple,sh,List.mem_range]
  constructor
  · rintro ⟨x,hx,i,⟨y,hy,j,⟨z,hz,k,hk,g⟩,h⟩,l⟩
    rw [show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq] at hk
    exact ⟨x,y,z,hx,hy,hz,by omega⟩
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    exact ⟨x,hx,f y+f z,⟨y,hy,f z,⟨z,hz,0,by decide,by omega⟩,rfl⟩,by omega⟩

lemma get (v n a b : ℕ) (lo : a ≤ n) (hi : n < b)
    (h : (v ||| (2^a-1)) % 2^b = 2^b-1) : v.testBit n := by
  have hh := congrArg (fun z : ℕ => z.testBit n) h
  simpa [Nat.testBit_or,Nat.testBit_mod_two_pow,hi,show ¬ n<a by omega] using hh


lemma finiteCheck (f : ℕ → ℕ) (m : ℕ) (bnd : m ≤ 146858) (low : ∀ i, i^2 ≤ f i)
  (h :
    let triple := fun (f : ℕ → ℕ) =>
      let sh := fun (v : ℕ) => (List.range 820).foldr (fun i r => r ||| (v <<< f i)) 0
      sh (sh (sh 1))
    let b := triple f
    ((b ||| (2^(m+1)-1)) % 2^1000001 = 2^1000001-1) ∧ b.testBit m=false) :
    (¬∃ x y z, f x+f y+f z=m) ∧
      (∀ n, m < n → n ≤ 1000000 → ∃ x y z, f x+f y+f z=n) := by
  let triple := fun (f : ℕ → ℕ) =>
    let sh := fun (v : ℕ) => (List.range 820).foldr (fun i r => r ||| (v <<< f i)) 0
    sh (sh (sh 1))
  let b := triple f
  change ((b ||| (2^(m+1)-1)) % 2^1000001 = 2^1000001-1) ∧ b.testBit m=false at h
  constructor
  · rintro ⟨x,y,z,e⟩
    have lt (j : ℕ) (t : f j ≤ m) : j < 820 := by
      by_contra bad
      have := low j
      have := Nat.pow_le_pow_left (by omega : 820 ≤ j) 2
      omega
    have hit : b.testBit m := (code f m).mpr ⟨x,y,z,lt x (by omega),lt y (by omega),lt z (by omega),e⟩
    rw [h.2] at hit
    contradiction
  · intro n lo hi
    have q := get b n (m+1) 1000001 (by omega) (by omega) h.1
    obtain ⟨x,y,z,_,_,_,ok⟩ := (code f n).mp q
    exact ⟨x,y,z,ok⟩

lemma negative (x : ℕ) : x*(2*x-1)+x=2*x^2 := by
  cases x with
  | zero => decide
  | succ n =>
    rw [show 2*(n+1)-1=2*n+1 by omega]
    ring

lemma pent (x : ℕ) : 2*(x*(3*x-1)/2)+x=3*x^2 := by
  have ev : x*(3*x-1)%2=0 := by
    rw [Nat.mul_mod]
    by_cases h : x%2=0
    · rw [h];simp
    · have t : (3*x-1)%2=0 := by omega
      rw [t];simp
  have h : x*(3*x-1)+x=3*x^2 := by
    cases x with
    | zero => decide
    | succ n =>
      rw [show 3*(n+1)-1=3*n+2 by omega]
      ring
  omega

lemma sort3 (f : ℕ → ℕ) (x y z : ℕ) :
    ∃ i j k, i ≤ j ∧ j ≤ k ∧ f i+f j+f k = f x+f y+f z := by
  rcases le_total x y with h|h
  · rcases le_total y z with g|g
    · exact ⟨x,y,z,h,g,rfl⟩
    rcases le_total x z with t|t
    · exact ⟨x,z,y,t,g,by omega⟩
    · exact ⟨z,x,y,t,h,by omega⟩
  rcases le_total x z with g|g
  · exact ⟨y,x,z,h,g,by omega⟩
  rcases le_total y z with t|t
  · exact ⟨y,z,x,t,g,by omega⟩
  · exact ⟨z,y,x,t,h,by omega⟩

lemma ordered (n a c d e : ℕ) (f : ℕ → ℕ) (hc : 0 < c)
    (form : ∀ i, c*f i+d*i=a*i^2+e*i) :
    (∃ x y z, f x+f y+f z=n) ↔
    ∃ S u v : ℕ, u ≤ v ∧ v ≤ S ∧ u%2=v%2 ∧ S%3=v%3 ∧
        6*(c*n+d*S)=2*a*S^2+6*e*S+a*(v^2+3*u^2) := by
  have norm (x i j : ℕ) :
      6*(c*(f x+f (x+i)+f (x+i+j))+d*(3*x+2*i+j)) =
        2*a*(3*x+2*i+j)^2+6*e*(3*x+2*i+j)+a*((2*i+j)^2+3*j^2) := by
    linear_combination 6*form x + 6*form (x+i) + 6*form (x+i+j)
  constructor
  · rintro ⟨x,y,z,h⟩
    obtain ⟨p,q,r,s,t,k⟩ := sort3 f x y z
    obtain ⟨i,rfl⟩ : ∃ i,q=p+i := ⟨q-p,by omega⟩
    obtain ⟨j,rfl⟩ : ∃ j,r=p+i+j := ⟨r-(p+i),by omega⟩
    refine ⟨3*p+2*i+j,j,2*i+j,by omega,by omega,by omega,by omega,?_⟩
    rw [←h,←k]
    exact norm p i j
  · rintro ⟨S,u,v,l,g,par,mod,h⟩
    obtain ⟨i,rfl⟩ : ∃ i, v=2*i+u := ⟨(v-u)/2,by omega⟩
    obtain ⟨x,rfl⟩ : ∃ x, S=3*x+2*i+u := ⟨(S-(2*i+u))/3,by omega⟩
    refine ⟨x,x+i,x+i+u,?_⟩
    have k := norm x i u
    have v : c*(f x+f (x+i)+f (x+i+u))=c*n := by omega
    exact mul_left_cancel₀ (ne_of_gt hc) v

set_option maxRecDepth 6000 in
theorem sharp1 : (¬∃ x y z : ℕ, x*(2*x+1)+y*(2*y+1)+z*(2*z+1)=138158) ∧
    (∀ n, 138158 < n → n ≤ 1000000 → ∃ x y z : ℕ, x*(2*x+1)+y*(2*y+1)+z*(2*z+1)=n) := by
  exact finiteCheck (fun x => x*(2*x+1)) 138158 (by decide) (by
    intro x
    nlinarith) mask1

lemma crit1 (n : ℕ) : (∃ x y z : ℕ, x*(2*x+1)+y*(2*y+1)+z*(2*z+1)=n) ↔
    ∃ S u v : ℕ, u ≤ v ∧ v ≤ S ∧ u%2=v%2 ∧ S%3=v%3 ∧
        6*(n)=4*S^2+6*S+2*(v^2+3*u^2) := by
  have k := ordered n 2 1 0 1 (fun x => x*(2*x+1)) (by decide)
    (by intro x;ring)
  simpa using k

set_option maxRecDepth 6000 in
theorem sharp2 : (¬∃ x y z : ℕ, x*(2*x-1)+y*(2*y-1)+z*(2*z-1)=146858) ∧
    (∀ n, 146858 < n → n ≤ 1000000 → ∃ x y z : ℕ, x*(2*x-1)+y*(2*y-1)+z*(2*z-1)=n) := by
  exact finiteCheck (fun x => x*(2*x-1)) 146858 (by decide) (by
    intro x
    have := negative x
    have := Nat.le_self_pow (by decide : 2 ≠ 0) x
    omega) mask2

lemma crit2 (n : ℕ) : (∃ x y z : ℕ, x*(2*x-1)+y*(2*y-1)+z*(2*z-1)=n) ↔
    ∃ S u v : ℕ, u ≤ v ∧ v ≤ S ∧ u%2=v%2 ∧ S%3=v%3 ∧
        6*(n+S)=4*S^2+2*(v^2+3*u^2) := by
  have k := ordered n 2 1 1 0 (fun x => x*(2*x-1)) (by decide)
    (by intro x;simpa using negative x)
  simpa using k

set_option maxRecDepth 6000 in
theorem sharp3 : (¬∃ x y z : ℕ, x*(3*x-1)/2+y*(3*y-1)/2+z*(3*z-1)/2=33066) ∧
    (∀ n, 33066 < n → n ≤ 1000000 → ∃ x y z : ℕ, x*(3*x-1)/2+y*(3*y-1)/2+z*(3*z-1)/2=n) := by
  exact finiteCheck (fun x => x*(3*x-1)/2) 33066 (by decide) (by
    intro x
    have := pent x
    have := Nat.le_self_pow (by decide : 2 ≠ 0) x
    omega) mask3

lemma crit3 (n : ℕ) : (∃ x y z : ℕ, x*(3*x-1)/2+y*(3*y-1)/2+z*(3*z-1)/2=n) ↔
    ∃ S u v : ℕ, u ≤ v ∧ v ≤ S ∧ u%2=v%2 ∧ S%3=v%3 ∧
        6*(2*n+S)=6*S^2+3*(v^2+3*u^2) := by
  have k := ordered n 3 2 1 0 (fun x => x*(3*x-1)/2) (by decide)
    (by intro x;simpa using pent x)
  simpa using k

lemma scale (f g h : ℕ → ℕ) (C T m n : ℕ) (pos : 0 < C)
    (hn : C*n+3=T*(C*m+3)) (tr : ∀ i, C*g (h i)+1=T*(C*f i+1))
    (hm : ∃ x y z, f x+f y+f z=m) : ∃ x y z, g x+g y+g z=n := by
  obtain ⟨x,y,z,rfl⟩ := hm
  refine ⟨h x,h y,h z,mul_left_cancel₀ (ne_of_gt pos) ?_⟩
  linear_combination tr x + tr y + tr z - hn

lemma scalePlus (m n k : ℕ) (g : 8*n+3=(4*k+1)^2*(8*m+3))
    (v : ∃ x y z : ℕ, x*(2*x+1)+y*(2*y+1)+z*(2*z+1)=m) :
    ∃ x y z : ℕ, x*(2*x+1)+y*(2*y+1)+z*(2*z+1)=n := by
  exact scale (fun x => x*(2*x+1)) (fun x => x*(2*x+1)) (fun x => (4*k+1)*x+k)
    _ _ _ _ (by decide) g (by intro x;ring) v

lemma scaleMinus (m n k : ℕ) (g : 8*n+3=(4*k+3)^2*(8*m+3))
    (v : ∃ x y z : ℕ, x*(2*x+1)+y*(2*y+1)+z*(2*z+1)=m) :
    ∃ x y z : ℕ, x*(2*x-1)+y*(2*y-1)+z*(2*z-1)=n := by
  refine scale (fun x => x*(2*x+1)) (fun x => x*(2*x-1)) (fun x => (4*k+3)*x+k+1)
    _ _ _ _ (by decide) g ?_ v
  intro x
  linear_combination 8*negative ((4*k+3)*x+k+1)

set_option maxRecDepth 6000 in
lemma positivePent (m : ℕ) (lo : 33066 < m) (hi : m ≤ 1000000) :
    let f := fun x : ℕ => (x+1)*(3*(x+1)-1)/2
    ∃ x y z, f x+f y+f z=m := by
  intro f
  exact (finiteCheck f 33066 (by decide) (by
    intro x
    dsimp [f]
    have h := pent (x+1)
    nlinarith only [h]) mask4).2 m lo hi

lemma scalePent (m n k : ℕ) (lo : 33066 < m) (hi : m ≤ 1000000)
    (g : 24*n+3=(6*k+1)^2*(24*m+3)) :
    ∃ x y z : ℕ, x*(3*x-1)/2+y*(3*y-1)/2+z*(3*z-1)/2=n := by
  refine scale (fun x => (x+1)*(3*(x+1)-1)/2) (fun x => x*(3*x-1)/2)
    (fun x => (6*k+1)*x+5*k+1) _ _ _ _ (by decide) g ?_ (positivePent m lo hi)
  intro x
  linear_combination 12*pent ((6*k+1)*x+5*k+1) - 12*(6*k+1)^2*pent (x+1)

theorem necessary (sol : type_of% @OMA.S_oeis_a306383.main) : H1 ∧ H2 ∧ H3 := by
  exact ⟨fun n h _ => (crit1 n).mp (sol.1 n (by omega)),
    fun n h _ => (crit2 n).mp (sol.2.1 n (by omega)),
    fun n h _ => (crit3 n).mp (sol.2.2 n (by omega))⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a306383.main := by
  intro h₁ h₂ h₃
  have plus (n : ℕ) : 138158 < n → ∃ x y z : ℕ, x*(2*x+1)+y*(2*y+1)+z*(2*z+1)=n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro lo
      by_cases hi : n ≤ 1000000
      · exact sharp1.2 n lo hi
      by_cases lift : ∃ m k : ℕ, 138158 < m ∧ m < n ∧
          8*n+3=(4*k+1)^2*(8*m+3)
      · obtain ⟨m,k,p,q,r⟩ := lift
        exact scalePlus m n k r (ih m q p)
      exact (crit1 n).mpr (h₁ n (by omega) lift)
  refine ⟨plus,?_,?_⟩
  · intro n lo
    by_cases hi : n ≤ 1000000
    · exact sharp2.2 n lo hi
    by_cases lift : ∃ m k : ℕ, 138158 < m ∧ m < n ∧
      8*n+3=(4*k+3)^2*(8*m+3)
    · obtain ⟨m,k,p,_,r⟩ := lift
      exact scaleMinus m n k r (plus m p)
    exact (crit2 n).mpr (h₂ n (by omega) lift)
  · intro n lo
    by_cases hi : n ≤ 1000000
    · exact sharp3.2 n lo hi
    by_cases lift : ∃ m k : ℕ, 33066 < m ∧ m ≤ 1000000 ∧
      24*n+3=(6*k+1)^2*(24*m+3)
    · obtain ⟨m,k,p,q,r⟩ := lift
      exact scalePent m n k p q r
    exact (crit3 n).mpr (h₃ n (by omega) lift)

end OMA.R_oeis_a306383_R1
