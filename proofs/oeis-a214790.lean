import OMAStatements.S_oeis_a214790

/-!
# The unique nonprime term of A214790

For an odd modulus, the available Fibonacci periods restrict first hits to
at most two prime bases. No prime cube can divide a term, and 3 and 13 are
the only primes which can repeat. Distinct semiprimes have an earlier hit.
The remaining squared cofactors are checked by modular periods and
explicit square-root certificates. The even branches isolate 10 and 26.

Source: https://oeis.org/A214790
Credit: @jh005479-sudo. The q15-reflection observation of @perturbedmuffin
in the A214792 desk discussion is used in the even argument.
-/


-- Match the modular q2 operation used by the Lean arithmetic checker.
local instance (priority := 2000) (n : Nat) [NeZero n] : HPow (Fin n) Nat (Fin n) :=
  Lean.Grind.Fin.instHPowFinNatOfNeZero
local instance (priority := 2000) (n : Nat) [NeZero n] : Pow (Fin n) Nat :=
  Lean.Grind.Fin.instPowFinNatOfNeZero

namespace A214791PrimePowers

def pair : Nat → Nat × Nat
  | 0 => (0,1)
  | i+1 => let (a,b) := pair i; (b,a+b)

/-- Adjacent Fibonacci residues, with reduction after each addition. -/
def q10 (m : Nat) : Nat → Nat × Nat
  | 0 => (0,1%m)
  | i+1 => let (a,b) := q10 m i; (b,(a+b)%m)

theorem q42 (m i : Nat) :
    q10 m i = ((pair i).1%m, (pair i).2%m) := by
  induction i with
  | zero => simp [q10,pair]
  | succ i ih =>
    simp only [q10, pair, ih, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem q173 (m T : Nat) (eq : q10 m T = q10 m 0) (i : Nat) :
    q10 m (T+i) = q10 m i := by
  induction i with
  | zero => exact eq
  | succ i ih =>
    exact congrArg (fun v : Nat × Nat => (v.2,(v.1+v.2)%m)) ih

theorem q21 (m T : Nat) (hT : 0 < T) (eq : q10 m T = q10 m 0) (i : Nat) :
    q10 m i = q10 m (i%T) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < T
    · rw [Nat.mod_eq_of_lt small]
    · have split : i = T+(i-T) := by omega
      have hm : i%T = (i-T)%T := by
        calc _ = (T+(i-T))%T := congrArg (· % T) split
             _ = _ := Nat.add_mod_left _ _
      calc
        _ = q10 m (i-T) := by conv => lhs; rw [split, q173 m T eq]
        _ = _ := by rw [hm]; exact ih _ (by omega)

private theorem q100 {n m i : Nat} (hm : m ∣ n) (hit : n ∣ (pair i).1+8) :
    ((q10 m i).1+8)%m=0 := by
  rw [q42, Nat.mod_add_mod]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hm hit)

private theorem q144 (base modulus step start : Nat)
    (anchor : base^(start+step)%modulus = base^start%modulus) (k : Nat) :
    base^(start+step+k)%modulus = base^(start+k)%modulus := by
  rw [Nat.pow_add base (start+step) k, Nat.pow_add base start k, Nat.mul_mod, anchor, ← Nat.mul_mod]

private theorem q61 (p T e : Nat) (h : p^(e+2)%T=p^e%T) (j : Nat) :
    p^(e+j)%T=p^e%T ∨ p^(e+j)%T=p^(e+1)%T := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
    | j+2 =>
      have eq := q144 p T 2 e h j
      rw [show e+(j+2)=e+2+j by omega, eq]
      exact ih j (by omega)

private theorem q38 {n m T : Nat} (hT : 0 < T) (ret : q10 m T=q10 m 0)
    (hm : m ∣ n) (hit : n ∣ (pair (n+7)).1+8) :
    ((q10 m ((n%T+7)%T)).1+8)%m=0 := by
  have witness := q100 hm hit
  rw [q21 m T hT ret (n+7), ← Nat.mod_add_mod n T 7] at witness
  exact witness

set_option maxRecDepth 6000 in
/-- Powers 2^e, 3^e and 13^e with e ≥ 2 fail even the congruence required at the proposed index. -/
theorem q161 (p e : Nat) (hp : p=2 ∨ p=3 ∨ p=13) (he : 2 ≤ e) :
    ¬ p^e ∣ (pair (p^e+7)).1+8 := by
  obtain ⟨j,rfl⟩ : ∃ j, e=2+j := ⟨e-2,by omega⟩
  intro hit
  rcases hp with rfl | rfl | rfl
  · have hm : 4 ∣ 2^(2+j) := ⟨2^j,Nat.pow_add 2 2 j⟩
    have h := q38 (T:=6) (by decide) (by decide) hm hit
    rcases q61 2 6 2 (by decide) j with r|r <;> rw [r] at h <;> revert h <;> decide
  · cases j with
    | zero => revert hit; decide
    | succ j =>
      have hm : 27 ∣ 3^(2+(j+1)) := ⟨3^j,by rw [show 2+(j+1)=3+j by omega, Nat.pow_add]⟩
      have h := q38 (T:=72) (by decide) (by decide) hm hit
      have rs := q61 3 72 3 (by decide) j
      rw [show 2+(j+1)=3+j by omega] at h
      rcases rs with r|r <;> rw [r] at h <;> revert h <;> decide
  · have hm : 169 ∣ 13^(2+j) := ⟨13^j,Nat.pow_add 13 2 j⟩
    have h := q38 (T:=364) (by decide) (by decide) hm hit
    rcases q61 13 364 2 (by decide) j with r|r <;> rw [r] at h <;> revert h <;> decide

private def disc (v : Nat × Nat) : Int :=
  (v.2:Int)^(2 : Nat) - (v.1:Int)*v.2 - (v.1:Int)^(2 : Nat)

theorem q143 (j : Nat) : disc (pair (2*j)) = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ, pair, pair]
    simp only [disc, Int.natCast_add] at *
    grind

/-- For an odd candidate n, the neighboring Fibonacci number z satisfies
    (z−5)(z+13) ≡ 0 modulo n. The q36 differ by exactly 18. -/
theorem q107 (n : Nat) (odd : n%2=1) (hit : n ∣ (pair (n+7)).1+8) :
    let z := ((pair (n+7)).2 : Int)
    (n:Int) ∣ (z-5)*(z+13) := by
  let f := ((pair (n+7)).1 : Int)
  let z := ((pair (n+7)).2 : Int)
  have cass := q143 ((n+7)/2)
  rw [show 2*((n+7)/2)=n+7 by omega] at cass
  change z^(2 : Nat) - f*z - f^(2 : Nat) = 1 at cass
  obtain ⟨u,hu⟩ := hit
  have e : f+8 = (n:Int)*u := by
    change ((pair (n+7)).1 : Int) + (8:Nat) = (n:Int)*(u:Int)
    rw [← Int.natCast_add, ← Int.natCast_mul, hu]
  refine ⟨(u:Int)*(z+f-8),?_⟩
  change (z-5)*(z+13) = _
  calc _ = (f+8)*(z+f-8) := by grind
       _ = _ := by rw [e, Int.mul_assoc]


private def next (v : Int × Int) : Int × Int := (v.2,v.1+v.2)
private def prev (v : Int × Int) : Int × Int := (v.2-v.1,v.1)
private def q46 (v : Int × Int) : Int × Int := (-v.1,-v.2)
private def walk (k : Nat) (v : Int × Int) : Int × Int :=
  match k with
  | 0 => v
  | j+1 => next (walk j v)

private def q28 (m : Nat) (a b : Int × Int) : Prop :=
  (m:Int) ∣ a.1-b.1 ∧ (m:Int) ∣ a.2-b.2

private theorem q162 {m : Nat} {a b c : Int × Int} (h : q28 m a b) (g : q28 m b c) :
    q28 m a c := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  obtain ⟨⟨w,hw⟩,⟨z,hz⟩⟩ := g
  exact ⟨⟨u+w,by grind⟩,⟨v+z,by grind⟩⟩

private theorem q163 {m : Nat} {a b : Int × Int} (h : q28 m a b) :
    q28 m (next a) (next b) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  exact ⟨⟨v,hv⟩,⟨u+v,by dsimp [next]; grind⟩⟩

private theorem q164 {m : Nat} {a b : Int × Int} (h : q28 m a b) :
    q28 m (prev a) (prev b) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  exact ⟨⟨v-u,by dsimp [prev]; grind⟩,⟨u,hu⟩⟩

private theorem q62 (a b : Nat) (v : Int × Int) : walk (a+b) v = walk b (walk a v) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg next ih

private theorem q81 {a b : Int × Int} {m : Nat} (k : Nat) :
    q28 m (walk k a) (walk k b) ↔ q28 m a b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    constructor
    · intro h
      have cancel (v : Int × Int) : prev (next v) = v := by
        cases v; simp [prev,next]
      apply ih.mp
      have e := q164 h
      change q28 m (prev (next (walk k a))) (prev (next (walk k b))) at e
      rwa [cancel,cancel] at e
    · intro h
      exact q163 (ih.mpr h)

private theorem q145 (k : Nat) (a : Int × Int) : walk k (q46 a) = q46 (walk k a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change next (walk k (q46 a)) = q46 (next (walk k a))
    rw [ih]
    simp [q46,next] <;> omega

private theorem q150 {m : Nat} {a b : Int × Int} (h : q28 m a b) :
    q28 m (q46 a) (q46 b) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  exact ⟨⟨-u,by dsimp [q46]; grind⟩,⟨-v,by dsimp [q46]; grind⟩⟩

private theorem q50 (k : Nat) :
    walk k (0,1) = (((pair k).1:Int),((pair k).2:Int)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [walk, next, ih, pair, Int.natCast_add]

/-- Return of the consecutive Fibonacci residues to (0,1). -/
def q12 (m T : Nat) : Prop :=
  (m:Int) ∣ ((pair T).1:Int) ∧ (m:Int) ∣ ((pair T).2:Int)-1

private theorem q94 (m T : Nat) : q28 m (walk T (0,1)) (0,1) ↔ q12 m T := by
  simp [q28,q50,q12]

/-- At index s+6 the two q36 for the neighboring residue give return times
    s+12 or 2s. This implication is valid for every modulus m. -/
theorem q84 (m s : Nat)
    (hit : (m:Int) ∣ ((pair (s+6)).1:Int)+8)
    (root : (m:Int) ∣ ((pair (s+6)).2:Int)-5 ∨ (m:Int) ∣ ((pair (s+6)).2:Int)+13) :
    q12 m (s+12) ∨ q12 m (2*s) := by
  rcases root with plus | neg
  · have h : q28 m (walk (s+6) (0,1)) (-8,5) := by
      rw [q50]
      exact ⟨by simpa using hit,plus⟩
    have e := (q81 6).mpr h
    rw [← q62] at e
    exact Or.inl ((q94 m _).mp e)
  · have h : q28 m (walk (s+6) (0,1)) (walk 6 (q46 (0,1))) := by
      rw [q50]
      change q28 m _ (-8,-13)
      exact ⟨by simpa using hit,by simpa using neg⟩
    rw [q62] at h
    have half := (q81 6).mp h
    have e := (q81 s).mpr half
    rw [q145] at e
    have both := q162 e (q150 half)
    rw [← q62] at both
    apply Or.inr
    rw [Nat.two_mul]
    exact (q94 m _).mp (by simpa [q46] using both)


theorem q47 (p a : Int) (nz : p ≠ 0)
    (prime : ∀ x y : Int, p ∣ x*y → p ∣ x ∨ p ∣ y) (unit : ¬p ∣ a)
    (e : Nat) (b : Int) (h : p^e ∣ a*b) : p^e ∣ b := by
  induction e generalizing b with
  | zero => simp
  | succ e ih =>
    obtain ⟨k,hk⟩ := h
    rw [Int.pow_succ] at hk
    have hb := (prime a b ⟨p^e*k, by rw [hk]; ac_rfl⟩).resolve_left unit
    obtain ⟨w,rfl⟩ := hb
    have hcancel : a*w = p^e*k := Int.eq_of_mul_eq_mul_left nz (by
      calc p*(a*w) = a*(p*w) := by ac_rfl
           _ = _ := hk
           _ = _ := by ac_rfl)
    obtain ⟨v,hv⟩ := ih w ⟨k,hcancel⟩
    exact ⟨v,by rw [hv,Int.pow_succ]; ac_rfl⟩

/-- For each prime q2 dividing an odd candidate, away from 2 and 3, one of
    the two explicit times is a q15. The prime hypothesis is Euclid's lemma. -/
theorem q88 (p e n : Nat) (nz : (p:Int) ≠ 0)
    (prime : ∀ x y : Int, (p:Int) ∣ x*y → (p:Int) ∣ x ∨ (p:Int) ∣ y)
    (away : ¬ (p:Int) ∣ 18) (divides : p^e ∣ n)
    (odd : n%2=1) (hit : n ∣ (pair (n+7)).1+8) :
    q12 (p^e) (n+13) ∨ q12 (p^e) (2*(n+1)) := by
  let z := ((pair (n+7)).2:Int)
  have iq := Int.ofNat_dvd.mpr divides
  have factors := Int.dvd_trans iq (q107 n odd hit)
  have ihit := Int.ofNat_dvd.mpr (Nat.dvd_trans divides hit)
  rw [Int.natCast_add] at ihit
  have q36 : (↑(p^e):Int) ∣ z-5 ∨ (↑(p^e):Int) ∣ z+13 := by
    rw [Int.natCast_pow] at factors ⊢
    change (p:Int)^e ∣ (z-5)*(z+13) at factors
    by_cases h : (p:Int) ∣ z-5
    · have h' : ¬ (p:Int) ∣ z+13 := by
        intro hh
        have diff := Int.dvd_sub hh h
        rw [show z+13-(z-5)=18 by omega] at diff
        exact away diff
      rw [Int.mul_comm] at factors
      exact Or.inl (q47 _ _ nz prime h' e _ factors)
    · exact Or.inr (q47 _ _ nz prime h e _ factors)
  exact q84 (p^e) (n+1) ihit q36


/-- The two columns of the Fibonacci transfer matrix are determined by its
    second column. This identity works over the integers without reduction. -/
private theorem q129 (r : Nat) (v : Int × Int) :
    walk r v =
      ((((pair r).2:Int) - (pair r).1)*v.1 + (pair r).1*v.2,
       ((pair r).1:Int)*v.1 + (pair r).2*v.2) := by
  induction r with
  | zero => simp [walk,pair]
  | succ r ih =>
    simp only [walk,next,ih,pair,Int.natCast_add]
    apply Prod.ext <;> dsimp <;> grind

/-- First-order expansion of a q2 of a matrix congruent to the identity.
    Both discarded coordinates are explicitly multiples of d². -/
private theorem q108 (r : Nat) (d u v : Int)
    (ha : ((pair r).1:Int) = d*u) (hb : ((pair r).2:Int) = 1+d*v) (t : Nat) :
    ∃ c b : Int, ((pair (r*t)).1:Int) = (t:Int)*d*u + d*d*c ∧
      ((pair (r*t)).2:Int) = 1+(t:Int)*d*v+d*d*b := by
  induction t with
  | zero => exact ⟨0,0,by simp [pair],by simp [pair]⟩
  | succ t ih =>
    obtain ⟨c,b,hc,hb'⟩ := ih
    have h := q62 (r*t) r (0,1)
    rw [q50,q50,q129,ha,hb,hc,hb'] at h
    refine ⟨c+(v-u)*((t:Int)*u+d*c)+u*((t:Int)*v+d*b),
      b+u*((t:Int)*u+d*c)+v*((t:Int)*v+d*b), ?_, ?_⟩
    · have h' := congrArg Prod.fst h
      dsimp at h'
      rw [Nat.mul_succ,Int.natCast_succ,h']
      grind
    · have h' := congrArg Prod.snd h
      dsimp at h'
      rw [Nat.mul_succ,Int.natCast_succ,h']
      grind

private theorem q103 {m T : Nat} (h : q12 m T) (r : Nat) :
    q12 m (T*r) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  obtain ⟨c,b,hc,hb⟩ := q108 T m u v hu (by omega) r
  exact ⟨⟨(r:Int)*u+m*c,by grind⟩,⟨(r:Int)*v+m*b,by grind⟩⟩

private theorem q122 {m n t : Nat} (dvd : m ∣ n) (h : q12 n t) : q12 m t :=
  ⟨Int.dvd_trans (Int.ofNat_dvd.mpr dvd) h.1, Int.dvd_trans (Int.ofNat_dvd.mpr dvd) h.2⟩

private theorem q69 {p d T u coeff z : Int} (nz : d ≠ 0)
    (prime : ∀ x y : Int, p ∣ x*y → p ∣ x ∨ p ∣ y) (cop : ¬ p ∣ T)
    (pd : p ∣ d) (dz : p*d ∣ z) (eq : z = T*d*u+d*d*coeff) : p ∣ u := by
  obtain ⟨k,hk⟩ := dz
  obtain ⟨w,hw⟩ := pd
  apply (Or.resolve_left · cop)
  apply prime T u
  refine ⟨k-w*coeff,?_⟩
  apply Int.eq_of_mul_eq_mul_left nz
  calc d*(T*u) = z-d*d*coeff := by rw [eq]; grind
       _ = d*(p*(k-w*coeff)) := by rw [hk,hw]; grind

/-- A return time prime to p at p^e makes every return at p lift unchanged.
    The prime hypothesis is Euclid's lemma for p. -/
theorem q53 (p e T r : Nat) (pos : 0 < p)
    (prime : ∀ x y : Int, (p:Int) ∣ x*y → (p:Int) ∣ x ∨ (p:Int) ∣ y)
    (cop : ¬ (p:Int) ∣ (T:Int)) (high : q12 (p^e) T) (base : q12 p r) :
    q12 (p^e) r := by
  cases e with
  | zero => exact ⟨Int.one_dvd _,Int.one_dvd _⟩
  | succ e =>
    induction e with
    | zero => simpa using base
    | succ e ih =>
      let d := p^(e+1)
      have dd : d ∣ p^(e+1+1) := ⟨p,Nat.pow_succ _ _⟩
      obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ih (q122 dd high)
      change ((pair r).1:Int) = (d:Int)*u at hu
      change ((pair r).2:Int)-1 = (d:Int)*v at hv
      have nz : (d:Int) ≠ 0 := by
        have hd : 0 < d := Nat.pow_pos pos
        exact Int.natCast_ne_zero_iff_pos.mpr hd
      have pd : (p:Int) ∣ (d:Int) := Int.ofNat_dvd.mpr
        ⟨p^e,by dsimp [d]; rw [Nat.pow_succ,Nat.mul_comm]⟩
      have h := q103 high r
      rw [Nat.mul_comm T r] at h
      obtain ⟨c,b,hc,hb⟩ := q108 r d u v hu (by omega) T
      change (↑(p^(e+1+1)):Int) ∣ _ ∧ (↑(p^(e+1+1)):Int) ∣ _ at h ⊢
      have cast : (↑(p^(e+1+1)):Int) = (p:Int)*d := by
        rw [Nat.pow_succ,Int.natCast_mul,Int.mul_comm]
      rw [cast] at h ⊢
      obtain ⟨k,hk⟩ := q69 nz prime cop pd h.1 hc
      obtain ⟨w,hw⟩ := q69 (u:=v) (coeff:=b) nz prime cop pd h.2 (by omega)
      exact ⟨⟨k,by rw [hu,hk]; ac_rfl⟩,⟨w,by rw [hv,hw]; ac_rfl⟩⟩


private theorem q91 (m i j : Nat) :
    q28 m (walk i (0,1)) (walk j (0,1)) ↔ q10 m i = q10 m j := by
  have coord (x y : Nat) : ((m:Int) ∣ (x:Int)-y) ↔ x%m=y%m := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      ← Int.natCast_emod, ← Int.natCast_emod]
    exact Int.ofNat_inj
  simp only [q28, q50,q42,Prod.mk.injEq,coord]

private theorem q175 (p : Nat) (hp : 0 < p) :
    ∃ r, 0 < r ∧ r ≤ p*p ∧ q12 p r := by
  let box := (List.range p).flatMap fun a => (List.range p).map (a, ·)
  have size : box.length = p*p := by
    simp [box, List.length_flatMap, List.map_const', List.sum_replicate_nat]
  have inside (i : Nat) : q10 p i ∈ box := by
    simp only [box,q42,List.mem_flatMap,List.mem_map,List.mem_range]
    exact ⟨_,Nat.mod_lt _ hp,_,Nat.mod_lt _ hp,rfl⟩
  suffices dup : ∃ i j, i < j ∧ j ≤ p*p ∧ q10 p j=q10 p i by
    obtain ⟨i,j,lt,le,eq⟩ := dup
    have e := (q91 p j i).mpr eq
    rw [show j = (j-i)+i by omega,q62] at e
    exact ⟨j-i,by omega,by omega,(q94 _ _).mp ((q81 i).mp e)⟩
  apply Classical.byContradiction
  intro none
  let indices := List.range (p*p+1)
  have nd : (indices.map (q10 p)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj lt eq
    exact none ⟨i,j,lt,by have := List.mem_range.mp hj; omega,eq.symm⟩
  have subset : indices.map (q10 p) ⊆ box := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact inside i
  have bound := nd.length_le_of_subset subset
  simp only [indices,List.length_map,List.length_range,size] at bound
  omega

private theorem q184 {n r : Nat} (pos : 0 < r) (small : r ≤ n) (ret : q12 n r)
    (hit : n ∣ (pair (n+7)).1+8) :
    ∃ i, 0 < i ∧ i < n+7 ∧ n ∣ (pair i).1+8 := by
  let i := n+7-r
  have back : r+i=n+7 := by dsimp [i]; omega
  have e := q173 n r ((q91 n r 0).mp ((q94 n r).mpr ret)) i
  rw [back] at e
  have h := q100 (Nat.dvd_refl n) hit
  rw [e, q42, Nat.mod_add_mod] at h
  exact ⟨i,by dsimp [i];omega,by dsimp [i];omega,Nat.dvd_of_mod_eq_zero h⟩


theorem q33 (p : Nat) (divisors : ∀ d, d ∣ p → d=1 ∨ d=p)
    (x y : Int) (h : (p:Int) ∣ x*y) : (p:Int) ∣ x ∨ (p:Int) ∣ y := by
  rw [Int.ofNat_dvd_left,Int.natAbs_mul] at h
  rw [Int.ofNat_dvd_left,Int.ofNat_dvd_left]
  rcases divisors _ (Nat.gcd_dvd_left p x.natAbs) with h1 | h2
  · exact Or.inr ((Nat.coprime_iff_gcd_eq_one.mpr h1).dvd_of_dvd_mul_left h)
  · exact Or.inl (h2 ▸ Nat.gcd_dvd_right p x.natAbs)

theorem q63 (p : Nat) (hp : 1 < p) (ne : ¬ (p=2 ∨ p=3 ∨ p=13))
    (divisors : ∀ d, d ∣ p → d=1 ∨ d=p) :
    p%2=1 ∧ ¬ (p:Int) ∣ 18 ∧ ¬ p ∣ 13 := by
  have odd : p%2=1 := by
    by_cases h : p%2=0
    · rcases divisors 2 (Nat.dvd_of_mod_eq_zero h) with bad|e <;> omega
    · omega
  refine ⟨odd,?_,?_⟩
  · intro h
    have hd : p ∣ 18 := Int.ofNat_dvd.mp h
    have q64 := (by decide : ∀ x < 19, x ∣ 18 →
      x=1 ∨ x=2 ∨ x=3 ∨ x=6 ∨ x=9 ∨ x=18) p (by have := Nat.le_of_dvd (by decide) hd; omega) hd
    rcases q64 with h|h|h|h|h|h <;> subst p <;> simp_all
    have := divisors 3 (by decide)
    omega
  · intro h
    have := (by decide : ∀ x < 14, x ∣ 13 → x=1 ∨ x=13) p
      (by have := Nat.le_of_dvd (by decide) h; omega) h
    omega

/-- A prime q2 dividing an odd congruence candidate has the same return
    times as its base prime, provided p is outside {2,3,13}. -/
theorem q96 (p e n r : Nat) (hp : 1 < p)
    (divisors : ∀ d, d ∣ p → d=1 ∨ d=p) (ne : ¬ (p=2 ∨ p=3 ∨ p=13))
    (pd : p ∣ n) (qd : p^e ∣ n) (odd : n%2=1) (hit : n ∣ (pair (n+7)).1+8)
    (base : q12 p r) : q12 (p^e) r := by
  obtain ⟨_,away,not13⟩ := q63 p hp ne divisors
  have prime := q33 p divisors
  rcases q88 p e n (Int.natCast_ne_zero_iff_pos.mpr (by omega))
    prime away qd odd hit with pos | neg
  · apply q53 p e (n+13) r (by omega) prime _ pos base
    intro h
    exact not13 ((Nat.dvd_add_iff_right pd).mpr (Int.ofNat_dvd.mp h))
  · apply q53 p e (2*(n+1)) r (by omega) prime _ neg base
    intro h
    rw [Int.natCast_mul] at h
    rcases prime _ _ h with h2 | h1
    · have := Nat.le_of_dvd (by decide : 0 < 2) (Int.ofNat_dvd.mp h2)
      omega
    · have := Nat.dvd_one.mp ((Nat.dvd_add_iff_right pd).mpr (Int.ofNat_dvd.mp h1))
      omega

end A214791PrimePowers

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

def q5 : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1,k+1 => q5 n k + q5 n (k+1)

private theorem q174 (n k : Nat) (h : n < k) : q5 n k=0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [q5]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [q5,ih k (by omega),ih (k+1) (by omega)]

private theorem q165 (n : Nat) : q5 n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [q5,ih,q174 n (n+1) (by omega)]

private theorem q166 (n k : Nat) :
    (k+1)*q5 (n+1) (k+1)=(n+1)*q5 n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [q5]
  | succ n ih =>
    cases k with
    | zero =>
      have step:=ih 0
      simp only [q5, Nat.zero_add, Nat.one_mul, Nat.mul_one] at step ⊢
      omega
    | succ k =>
      have left:=ih k
      have right:=ih (k+1)
      have mid : q5 (n+1) (k+1) = q5 n k + q5 n (k+1) := rfl
      rw [show q5 (n+2) (k+2) = q5 (n+1) (k+1)+q5 (n+1) (k+2) from rfl]
      grind only

def q8 (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => q8 f k+f k

private theorem q176 (f g : Nat → Nat) (n : Nat) :
    q8 (fun k => f k+g k) n = q8 f n + q8 g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [q8,ih];omega

private theorem drop (f : Nat → Nat) (n : Nat) :
    q8 f (n+1) = f 0 + q8 (fun k => f (k+1)) n := by
  induction n with
  | zero => simp [q8]
  | succ n ih => rw [show q8 f (n+2)=q8 f (n+1)+f (n+1) from rfl,ih,q8];omega

def q29 (n t : Nat) := q8 (fun k => q5 n k * fib (t+k)) (n+1)

private theorem q167 (n t : Nat) : q29 (n+1) t = q29 n t + q29 n (t+1) := by
  let left (k : Nat) := q5 n k * fib (t+1+k)
  let right (k : Nat) := q5 n (k+1) * fib (t+(k+1))
  have split (k : Nat) : q5 (n+1) (k+1)*fib (t+(k+1)) = left k+right k := by
    simp [left,right,q5,Nat.add_assoc,Nat.add_mul,Nat.add_comm 1 k]
  have all : (fun k => q5 (n+1) (k+1)*fib (t+(k+1)))=(fun k => left k+right k) := funext split
  have last : right n = 0 := by simp [right,q174 n (n+1) (by omega)]
  have middle : q29 n t=fib t+q8 right n := by
    unfold q29;rw [drop];simp [right,q5]
  change q8 _ (n+2)=_
  rw [drop,all,q176,show q8 right (n+1)=q8 right n+right n from rfl,last,middle]
  change 1*fib (t+0)+(q8 left (n+1)+(q8 right n+0)) = fib t+q8 right n+q8 left (n+1)
  simp only [Nat.add_zero,Nat.one_mul]
  omega

theorem q136 (n t : Nat) : q29 n t = fib (2*n+t) := by
  induction n generalizing t with
  | zero => simp [q29,q8,q5]
  | succ n ih =>
    rw [q167,ih,ih]
    have arg : 2*(n+1)+t=(2*n+t)+2 := by omega
    rw [arg,fib]
    simp [Nat.add_assoc]

def q4 (p : Nat) := 1 < p ∧ ∀ x y : Nat, p∣x*y → p∣x ∨ p∣y

private theorem q168 {p : Nat} (hp : q4 p) (k : Nat) (hk : 0 < k) (lt : k < p) :
    p ∣ q5 p k := by
  have w:=q166 (p-1) (k-1)
  rw [show p-1+1=p by omega,show k-1+1=k by omega] at w
  have h : p∣k*q5 p k := ⟨q5 (p-1) (k-1),w⟩
  rcases hp.2 _ _ h with bad|good
  · have := Nat.le_of_dvd hk bad;omega
  · exact good

private theorem q115 {p : Nat} (hp : q4 p) (t m : Nat) (hm : m < p) :
    p ∣ q8 (fun k => q5 p (k+1)*fib (t+(k+1))) m := by
  induction m with
  | zero => exact Nat.dvd_zero p
  | succ m ih =>
    apply Nat.dvd_add (ih (by omega))
    exact Nat.dvd_mul_right_of_dvd (q168 hp (m+1) (by omega) hm) _

/-- The congruence F_(2p+t) ≡ F_t + F_(p+t) for every prime p. -/
theorem q151 {p : Nat} (hp : q4 p) (t : Nat) :
    fib (2*p+t)%p = (fib t+fib (p+t))%p := by
  rw [← q136]
  unfold q29
  rw [q8,q165]
  have n := hp.1
  have split:=drop (fun k=>q5 p k*fib (t+k)) (p-1)
  rw [show p-1+1=p by omega] at split
  rw [split]
  have hm:=q115 hp t (p-1) (by omega)
  rcases hm with ⟨u,hu⟩
  simp only [q5,Nat.add_zero,Nat.one_mul] at *
  rw [hu,Nat.add_comm t p]
  rw [Nat.add_right_comm, Nat.add_mul_mod_self_left]

def q2 : Nat → Nat × Nat
  | 0 => (1,0)
  | n+1 => let (a,b):=q2 n; (b,a+b)

theorem q6 (n : Nat) : (q2 n).2 = fib n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    change (q2 n).2+(q2 (n+1)).2=fib n+fib (n+1)
    rw [q6 n,q6 (n+1)]

def q22 (x y : Nat × Nat) : Nat × Nat :=
  (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1+x.2*y.2)

theorem q55 (i j : Nat) : q2 (i+j) = q22 (q2 i) (q2 j) := by
  induction j with
  | zero => simp [q2,q22]
  | succ j ih =>
    rw [Nat.add_succ]
    change ((q2 (i+j)).2,(q2 (i+j)).1+(q2 (i+j)).2)=_
    rw [ih]
    simp only [q22,q2]
    congr 1 <;> grobner

theorem q152 (p : Nat) [NeZero p] (n : Nat) :
    let a : Fin p := (q2 n).1
    let b : Fin p := (q2 n).2
    (a^(2 : Nat)+a*b-b^(2 : Nat))^(2 : Nat)=1 := by
  induction n with
  | zero => change (((1:Fin p)^(2 : Nat)+1*0-0^(2 : Nat))^(2 : Nat))=1; grobner
  | succ n ih =>
    dsimp only [q2] at *
    have eq : (((q2 n).1+(q2 n).2 : Nat):Fin p)=
      ((q2 n).1:Fin p)+((q2 n).2:Fin p) := natCast_add ..
    rw [eq]
    grobner

theorem q25 {p : Nat} [NeZero p] (hp : q4 p) (x y : Fin p)
    (eq : x*y=0) : x=0 ∨ y=0 := by
  have val := congrArg Fin.val eq
  have h : p ∣ x.val*y.val := Nat.dvd_of_mod_eq_zero (by simpa [Fin.val_mul] using val)
  rcases hp.2 _ _ h with h|h
  · exact Or.inl (Fin.ext (by simpa [Nat.mod_eq_of_lt x.isLt] using Nat.mod_eq_zero_of_dvd h))
  · exact Or.inr (Fin.ext (by simpa [Nat.mod_eq_of_lt y.isLt] using Nat.mod_eq_zero_of_dvd h))

theorem q35 {p : Nat} [NeZero p] (hp : q4 p) (t : Nat) :
    (fib (2*p+t):Fin p)=(fib t:Fin p)+(fib (p+t):Fin p) := by
  rw [← natCast_add]
  apply Fin.ext
  exact q151 hp t

private theorem q177 {p : Nat} [NeZero p] (hp : q4 p) (a b : Fin p)
    (u : a^(2 : Nat)+b^(2 : Nat)=a+1) (v : 2*a*b+b^(2 : Nat)=b)
    (det : (a^(2 : Nat)+a*b-b^(2 : Nat))^(2 : Nat)=1) (hit : 13*a+21*b+21=0) :
    (5:Fin p)=0 ∨ (13:Fin p)=0 ∨ (42:Fin p)=0 := by
  have prod : b*(2*a+b-1)=0 := by clear u det hit hp; grobner
  rcases q25 hp _ _ prod with hb|trace
  · left
    subst b
    have eq : a^(2 : Nat)=a+1 := by clear det hit v prod hp; grobner
    have sq : (a^(2 : Nat))^(2 : Nat)=1 := by clear hit v prod hp u eq; grobner
    clear det hit u v prod hp
    rw [eq] at sq
    have lin : 3*a+1=0 := by grobner
    have k : (3*a)^(2 : Nat)=1 := by clear eq sq; grobner
    clear sq
    grobner
  · clear det prod v
    have prod : (5:Fin p)*(a*(a-1))=0 := by clear hp hit; grobner
    rcases q25 hp _ _ prod with h|h
    · exact Or.inl h
    rcases q25 hp _ _ h with zero|one
    · exact Or.inr (Or.inr (by clear u prod hp; grobner))
    · exact Or.inr (Or.inl (by clear u prod hp; grobner))

private theorem q169 (j : Nat) : fib (j+1)=(q2 j).1+(q2 j).2 := (q6 (j+1)).symm

private theorem q153 (j : Nat) : fib (j+7)=13*(q2 j).1+21*(q2 j).2 := by
  rw [← q6,q55,show q2 7=(8,13) from rfl]
  simp only [q22]
  grobner

theorem q30 {p : Nat} [NeZero p] {x : Nat} (h : p∣x) : (x : Fin p)=0 :=
  Fin.ext (Nat.mod_eq_zero_of_dvd h)

theorem q14 {p : Nat} [NeZero p] (x : Nat) (h : (x:Fin p)=0) : p∣x :=
  Nat.dvd_of_mod_eq_zero (congrArg Fin.val h)

private theorem q64 {p : Nat} (hp : q4 p) (hit : 2*p∣fib (2*p+7)+8) :
    p∣5 ∨ p∣13 ∨ p∣42 := by
  have hp1:=hp.1
  letI : NeZero p := ⟨by omega⟩
  let a : Fin p := (q2 p).1
  let b : Fin p := (q2 p).2
  have dbl : q2 (2*p) = q22 (q2 p) (q2 p) := by
    rw [show 2*p=p+p by omega,q55]
  have h0 := q35 hp 0
  simp only [Nat.add_zero,← q6,dbl,show q2 0=(1,0) from rfl,
    q22,natCast_add,natCast_mul,natCast_zero] at h0
  have v : 2*a*b+b^(2 : Nat)=b := by dsimp [a,b]; grobner
  have h1 := q35 hp 1
  simp only [q169,dbl,show q2 0=(1,0) from rfl,q22,natCast_add,natCast_mul,natCast_one,natCast_zero] at h1
  have u : a^(2 : Nat)+b^(2 : Nat)=a+1 := by dsimp [a,b] at *; grobner
  have h7 := q35 hp 7
  have h := q30 (p:=p) (Nat.dvd_trans (show p∣2*p from Nat.dvd_mul_left p 2) hit)
  rw [natCast_add] at h
  rw [h7,show fib 7=13 from rfl,q153] at h
  simp only [natCast_add,natCast_mul] at h
  have line : 13*a+21*b+21=0 := by dsimp [a,b]; grobner
  rcases q177 hp a b u v (q152 p p) line with h|h|h
  · exact Or.inl (q14 _ h)
  · exact Or.inr (Or.inl (q14 _ h))
  · exact Or.inr (Or.inr (q14 _ h))

/-- The necessary Fibonacci congruence alone forces p=13; first-hit minimality is unnecessary. -/
theorem q137 {p : Nat} (hp : q4 p) (hit : 2*p∣fib (2*p+7)+8) : p=13 := by
  have upper : p ≤ 42 := by
    rcases q64 hp hit with h|h|h
    · have := Nat.le_of_dvd (by decide : 0 < 5) h; omega
    · have := Nat.le_of_dvd (by decide : 0 < 13) h; omega
    · exact Nat.le_of_dvd (by decide : 0 < 42) h
  have small : ∀ i : Fin 43, 1 < i.val → 2*i.val ∣ (q2 (2*i.val+7)).2+8 → i.val=13 :=
    by decide +kernel
  apply small ⟨p,by omega⟩ hp.1
  simpa only [q6] using hit

end A214791TwicePrime

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

def q1 (m : Nat) [NeZero m] (k : Nat) : Fin m × Fin m :=
  ((q2 k).1,(q2 k).2)

def mul {m : Nat} (x y : Fin m × Fin m) :=
  (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1+x.2*y.2)

theorem q16 (m : Nat) [NeZero m] (i j : Nat) :
    q1 m (i+j)=mul (q1 m i) (q1 m j) := by
  simp only [q1,q55,q22,mul,natCast_add,natCast_mul]

theorem q15 {m T : Nat} [NeZero m] (ret : q1 m T=(1,0)) (k j : Nat) :
    q1 m (T*k+j)=q1 m j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show T*(k+1)+j=T+(T*k+j) by grobner,q16,ret,ih]
    apply Prod.ext <;> simp only [mul] <;> grobner

theorem q21 {m T : Nat} [NeZero m] (ret : q1 m T=(1,0)) (j : Nat) :
    q1 m j = q1 m (j%T) := by
  conv => lhs; rw [← Nat.div_add_mod j T]
  exact q15 ret (j/T) (j%T)

theorem q36 {p : Nat} (hp : q4 p) [NeZero p] :
    p∣5 ∨ q1 p p=(0,1) ∨ q1 p p=(1,-1) := by
  let a : Fin p := (q2 p).1
  let b : Fin p := (q2 p).2
  have dbl : q2 (2*p) = q22 (q2 p) (q2 p) := by
    rw [show 2*p=p+p by omega,q55]
  have h0 := q35 hp 0
  simp only [Nat.add_zero,← q6,dbl,show q2 0=(1,0) from rfl,
    q22,natCast_add,natCast_mul,natCast_zero] at h0
  have v : 2*a*b+b^(2 : Nat)=b := by dsimp [a,b]; grobner
  have h1 := q35 hp 1
  have fs (j : Nat) : fib (j+1)=(q2 j).1+(q2 j).2 := (q6 (j+1)).symm
  simp only [fs,dbl,show q2 0=(1,0) from rfl,q22,natCast_add,natCast_mul,natCast_one,natCast_zero] at h1
  have u : a^(2 : Nat)+b^(2 : Nat)=a+1 := by dsimp [a,b] at *; grobner
  have det : (a^(2 : Nat)+a*b-b^(2 : Nat))^(2 : Nat)=1 := q152 p p
  change p∣5 ∨ (a,b)=(0,1) ∨ (a,b)=(1,-1)
  clear h0 h1 dbl fs
  have split : b*(2*a+b-1)=0 := by clear det u hp; grobner
  rcases q25 hp _ _ split with hb|ht
  · apply Or.inl
    apply q14 5
    have eq : a^(2 : Nat)=a+1 := by clear det v split hp; grobner
    have sq : (a^(2 : Nat))^(2 : Nat)=1 := by clear u v split hp eq; grobner
    clear det u v split hp hb
    rw [eq] at sq
    have lin : 3*a+1=0 := by grobner
    have k : (3*a)^(2 : Nat)=1 := by clear eq sq; grobner
    clear sq
    grobner
  · clear det split v
    have q : (5:Fin p)*(a*(a-1))=0 := by clear hp; grobner
    rcases q25 hp _ _ q with h|h
    · exact Or.inl (q14 5 h)
    rcases q25 hp _ _ h with ha|ha
    · apply Or.inr;apply Or.inl;apply Prod.ext
      · exact ha
      · change b=1;clear u q hp h; grobner
    · apply Or.inr;apply Or.inr;apply Prod.ext
      · change a=1;clear u q hp h;grobner
      · change b= -1;clear u q hp h;grobner

theorem q17 {p : Nat} [NeZero p] (pos : 1 < p) (r : q1 p p=(0,1)) :
    q1 p (p-1)=(1,0) := by
  have step := q16 p (p-1) 1
  rw [show p-1+1=p by omega,r,show q1 p 1=(0,1) from rfl] at step
  have f:=congrArg Prod.fst step
  have g:=congrArg Prod.snd step
  apply Prod.ext <;> dsimp [mul] at * <;> grobner

theorem q18 {p : Nat} [NeZero p] (r : q1 p p=(1,-1)) :
    q1 p (2*(p+1))=(1,0) := by
  have half : q1 p (p+1)=(-1,0) := by
    rw [q16,r,show q1 p 1=(0,1) from rfl]
    apply Prod.ext <;> dsimp [mul] <;> grobner
  rw [show 2*(p+1)=(p+1)+(p+1) by omega,q16,half]
  apply Prod.ext <;> dsimp [mul] <;> grobner

theorem q73 {p : Nat} (pos : 1 < p) (e : Nat) : ∃ u, p^e=(p-1)*u+1 := by
  have eq : p=(p-1)+1 := by omega
  induction e with
  | zero => exact ⟨0,by simp⟩
  | succ e ih => obtain ⟨u,hu⟩:=ih;exact ⟨u*p+1,by rw [Nat.pow_succ,hu];grobner⟩

theorem q74 {p : Nat} (pos : 1 < p) (e : Nat) :
    (∃ u, p^e=(p+1)*u+1) ∨ (∃ u, p^e=(p+1)*u+p) := by
  have eq : p=(p-1)+1 := by omega
  induction e with
  | zero => exact Or.inl ⟨0,by simp⟩
  | succ e ih =>
    rw [Nat.pow_succ]
    rcases ih with ⟨u,hu⟩|⟨u,hu⟩
    · exact Or.inr ⟨u*p,by rw [hu];grobner⟩
    · exact Or.inl ⟨u*p+(p-1),by rw [hu];grobner⟩

/-- A candidate prime divides 5, 13 or 42, uniformly in the exponent. -/
theorem q116 {p : Nat} (hp : q4 p) (e : Nat)
    (hit : p∣fib (2*p^e+7)+8) : p∣5 ∨ p∣13 ∨ p∣42 := by
  have pos:=hp.1
  letI : NeZero p := ⟨by omega⟩
  have lift (j : Nat) (h : q1 p (2*p^e+7)=q1 p j) : p∣fib j+8 := by
    apply q14 (fib j+8)
    have eq := congrArg Prod.snd h
    change ((q2 (2*p^e+7)).2:Fin p)=((q2 j).2:Fin p) at eq
    rw [q6,q6] at eq
    have z := q30 hit
    rw [natCast_add,eq] at z
    simpa only [natCast_add] using z
  rcases q36 hp with hp5|split|inert
  · exact Or.inl hp5
  · obtain ⟨u,hu⟩:=q73 pos e
    have idx : 2*p^e+7=(p-1)*(2*u)+9 := by rw [hu];grobner
    exact Or.inr (Or.inr (lift 9 (by rw [idx,q15 (q17 pos split)])))
  · have ret:=q18 inert
    rcases q74 pos e with ⟨u,hu⟩|⟨u,hu⟩
    · have idx : 2*p^e+7=2*(p+1)*u+9 := by rw [hu];grobner
      exact Or.inr (Or.inr (lift 9 (by rw [idx,q15 ret])))
    · have idx : 2*p^e+7=2*(p+1)*(u+1)+5 := by rw [hu];grobner
      exact Or.inr (Or.inl (lift 5 (by rw [idx,q15 ret])))


private theorem q85 (p T k : Nat) (cycle : p^(4 : Nat)%T=p^(2 : Nat)%T) :
    p^(2+k)%T = p^(2 : Nat)%T ∨ p^(2+k)%T=p^(3 : Nat)%T := by
  match k with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | k+2 =>
    have recurs : p^(2+(k+2))%T=p^(2+k)%T := by
      rw [show 2+(k+2)=4+k by omega,Nat.pow_add p 4 k,Nat.mul_mod,cycle,← Nat.mul_mod,← Nat.pow_add]
    rw [recurs]
    exact q85 p T k cycle

private theorem q44 (p m T : Nat) [NeZero m] (k : Nat)
    (ret : q1 m T=(1,0)) (cycle : p^(4 : Nat)%T=p^(2 : Nat)%T)
    (fail2 : (q1 m ((2*(p^(2 : Nat)%T)+7)%T)).2+8≠0)
    (fail3 : (q1 m ((2*(p^(3 : Nat)%T)+7)%T)).2+8≠0) :
    ¬ m∣fib (2*p^(2+k)+7)+8 := by
  intro hit
  have z:=q30 hit
  rw [natCast_add,← q6] at z
  change (q1 m (2*p^(2+k)+7)).2+8=0 at z
  rw [q21 ret] at z
  have rem : (2*p^(2+k)+7)%T=(2*(p^(2+k)%T)+7)%T := by
    rw [Nat.add_mod (2*p^(2+k)),Nat.add_mod (2*(p^(2+k)%T)),
      Nat.mul_mod 2 (p^(2+k)),Nat.mul_mod 2 (p^(2+k)%T),Nat.mod_mod]
  rw [rem] at z
  rcases q85 p T k cycle with h|h
  · rw [h] at z; exact fail2 z
  · rw [h] at z; exact fail3 z

private theorem q182 (p k : Nat) : p^(2 : Nat) ∣ 2*p^(2+k) :=
  ⟨2*p^k,by rw [Nat.pow_add];grobner⟩

private theorem q109 (p k : Nat) (options : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=13) :
    ¬ 2*p^(2+k)∣fib (2*p^(2+k)+7)+8 := by
  intro hit
  have square := Nat.dvd_trans (q182 p k) hit
  rcases options with h|h|h|h|h <;> subst p
  · exact q44 2 4 6 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) square
  · have even := Nat.dvd_trans (Nat.dvd_mul_right 2 (3^(2+k))) hit
    exact q44 3 2 3 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) even
  · exact q44 5 25 100 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) square
  · exact q44 7 49 112 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) square
  · exact q44 13 169 364 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) square

/-- Among twice prime powers, only 2*13^(1 : Nat) passes the necessary Fibonacci congruence. -/
theorem q97 {p e : Nat} (hp : q4 p) (positive : 0 < e)
    (hit : 2*p^e ∣ fib (2*p^e+7)+8) : p=13 ∧ e=1 := by
  cases e with
  | zero => omega
  | succ k =>
    cases k with
    | zero => exact ⟨q137 hp (by simpa using hit),rfl⟩
    | succ k =>
      have changeExp : k+1+1=2+k := by omega
      rw [changeExp] at hit
      have divides : p∣2*p^(2+k) := ⟨2*p^(1+k),by rw [show 2+k=(1+k)+1 by omega,Nat.pow_succ];grobner⟩
      have bound := q116 hp (2+k) (Nat.dvd_trans divides hit)
      have picks : p∣2 ∨ p∣3 ∨ p∣5 ∨ p∣7 ∨ p∣13 := by
        rcases bound with h|h|h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        rcases hp.2 2 21 h with two|rest
        · exact Or.inl two
        rcases hp.2 3 7 rest with three|seven
        · exact Or.inr (Or.inl three)
        · exact Or.inr (Or.inr (Or.inr (Or.inl seven)))
      have upper : p ≤ 13 := by
        rcases picks with h|h|h|h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
      have table : ∀ i : Fin 14, 1 < i.val →
          (i.val∣2 ∨ i.val∣3 ∨ i.val∣5 ∨ i.val∣7 ∨ i.val∣13) →
          i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7 ∨ i.val=13 := by decide +kernel
      exact False.elim (q109 p k (table ⟨p,by omega⟩ hp.1 picks) hit)

end A214791TwicePrime

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

private def det {m : Nat} [NeZero m] (v : Fin m × Fin m) :=
  v.1^(2 : Nat)+v.1*v.2-v.2^(2 : Nat)

private theorem q178 (m : Nat) [NeZero m] (j : Nat) : det (q1 m (2*j+1))= -1 := by
  induction j with
  | zero => change det ((0,1):Fin m × Fin m)= -1; dsimp [det];grobner
  | succ j ih =>
    rw [show 2*(j+1)+1=(2*j+1)+2 by omega,q16,show q1 m 2=(1,1) from rfl]
    dsimp [mul,det] at *;grobner

theorem q54 {m : Nat} [NeZero m] (i j : Nat) (odd : j%2=1)
    (ret : q1 m (i+j)=(1,0)) : (q1 m i).2=(q1 m j).2 := by
  rw [q16] at ret
  have u:=congrArg Prod.fst ret
  have v:=congrArg Prod.snd ret
  have d:=q178 m (j/2)
  rw [show 2*(j/2)+1=j by omega] at d
  dsimp [mul,det] at u v d
  grobner

/-- A fixed even cofactor gives a finite list of primes that applies at all exponents. -/
theorem q123 {p : Nat} (hp : q4 p) (c e : Nat)
    (hit : p∣fib ((2*c)*p^e+7)+8) :
    p∣5 ∨ p∣fib (2*c+7)+8 ∨ p∣fib (if 2*c ≤ 7 then 7-2*c else 2*c-7)+8 := by
  have pos:=hp.1
  letI : NeZero p := ⟨by omega⟩
  let i:=(2*c)*p^e+7
  have lift (j : Nat) (h : (q1 p i).2=(q1 p j).2) : p∣fib j+8 := by
    apply q14 (fib j+8)
    change ((q2 i).2:Fin p)=((q2 j).2:Fin p) at h
    rw [q6,q6] at h
    have z:=q30 hit
    change ((fib i+8:Nat):Fin p)=0 at z
    rw [natCast_add,h] at z
    simpa only [natCast_add] using z
  rcases q36 hp with five|split|inert
  · exact Or.inl five
  · obtain ⟨u,hu⟩:=q73 pos e
    have idx : i=(p-1)*(2*c*u)+(2*c+7) := by dsimp [i];rw [hu];grobner
    exact Or.inr (Or.inl (lift _ (by rw [idx,q15 (q17 pos split)])))
  · have ret:=q18 inert
    rcases q74 pos e with ⟨u,hu⟩|⟨u,hu⟩
    · have idx : i=(2*(p+1))*(c*u)+(2*c+7) := by dsimp [i];rw [hu];grobner
      exact Or.inr (Or.inl (lift _ (by rw [idx,q15 ret])))
    · apply Or.inr;apply Or.inr
      by_cases short : 2*c ≤ 7
      · rw [if_pos short]
        have diff : 7-2*c+2*c=7 := by omega
        have idx : i=(2*(p+1))*(c*u+c)+(7-2*c) := by dsimp [i];rw [hu];grobner
        exact lift _ (by rw [idx,q15 ret])
      · rw [if_neg short]
        have diff : 2*c-7+7=2*c := by omega
        have idx : i+(2*c-7)=(2*(p+1))*(c*u+c)+0 := by dsimp [i];rw [hu];grobner
        exact lift _ (q54 i _ (by omega) (by rw [idx,q15 ret];rfl))


private def q48 : List Nat → Prop
  | [] => True
  | q::qs => (∀ i : Fin (q+1), 1 < i.val → i.val∣q → i.val=q) ∧ q48 qs

private theorem q31 (q cut : Nat) (big : q < (cut+1)^(2 : Nat))
    (trial : ∀ i : Fin (cut+1), 1 < i.val → ¬ i.val∣q) :
    ∀ i : Fin (q+1), 1 < i.val → i.val∣q → i.val=q := by
  intro i hi ⟨j,hj⟩
  by_cases one : j=1
  · simpa [one] using hj.symm
  have pos : 1 < j := by
    by_cases zero : j=0
    · simp [zero] at hj;omega
    · omega
  have a : cut < i.val := by
    by_cases small : i.val ≤ cut
    · exact False.elim (trial ⟨i.val,Nat.lt_succ_of_le small⟩ hi ⟨j,hj⟩)
    · omega
  have b : cut < j := by
    by_cases small : j ≤ cut
    · exact False.elim (trial ⟨j,Nat.lt_succ_of_le small⟩ pos ⟨i.val,hj.trans (Nat.mul_comm _ _)⟩)
    · omega
  have lower:=Nat.mul_le_mul (show cut+1 ≤ i.val by omega) (show cut+1 ≤ j by omega)
  rw [hj,Nat.pow_two] at big
  omega

private theorem q82 {p : Nat} (hp : q4 p) (qs : List Nat)
    (tab : q48 qs) (h : p∣qs.prod) (pos : ∀ q∈qs, 0 < q) : p∈qs := by
  induction qs with
  | nil =>
    have hl:=hp.1;have bad:=Nat.le_of_dvd (by decide : 0 < 1) (show p∣1 from h)
    omega
  | cons q qs ih =>
    rcases hp.2 q qs.prod h with a|b
    · have bound := Nat.le_of_dvd (pos q (by simp)) a
      have heq := tab.1 ⟨p,by omega⟩ hp.1 a
      exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons.mpr (Or.inr (ih tab.2 b (by intro r hr; exact pos r (List.mem_cons_of_mem _ hr))))

private theorem q104 {p : Nat} (hp : q4 p) (c j : Nat)
    (left right : List Nat) (ltab : q48 left) (rtab : q48 right)
    (positive : ∀ q∈left++right, 0 < q)
    (lprod : fib (2*c+7)+8=left.prod)
    (rprod : fib (if 2*c ≤ 7 then 7-2*c else 2*c-7)+8=right.prod)
    (hit : (2*c)*p^(j+1) ∣ fib ((2*c)*p^(j+1)+7)+8) : p=5 ∨ p∈left ∨ p∈right := by
  have pd : p∣(2*c)*p^(j+1) := ⟨(2*c)*p^j,by rw [Nat.pow_succ]; grobner⟩
  rcases q123 hp c (j+1) (Nat.dvd_trans pd hit) with h|h|h
  · have hm:=q82 hp [5] (by simp only [q48];decide +kernel) h (by simp)
    exact Or.inl (by simpa using hm)
  · rw [lprod] at h
    exact Or.inr (Or.inl (q82 hp left ltab h (by intro q hq;exact positive q (by simp [hq]))))
  · rw [rprod] at h
    exact Or.inr (Or.inr (q82 hp right rtab h (by intro q hq;exact positive q (by simp [hq]))))

/-- A certified cycle of exponent residues modulo a Fibonacci q15. -/
private theorem q26 (k p m T : Nat) [NeZero m] (rs : List Nat) (j : Nat)
    (positive : 0 < T) (md : m∣k*p) (ret : q1 m T=(1,0)) (seed : p%T∈rs)
    (closed : ∀ i : Fin T, i.val∈rs → (i.val*p)%T∈rs)
    (excluded : ∀ i : Fin T, i.val∈rs → (q1 m ((k*i.val+7)%T)).2+8≠0) :
    ¬ k*p^(j+1)∣fib (k*p^(j+1)+7)+8 := by
  have reach (b : Nat) : p^(b+1)%T∈rs := by
    induction b with
    | zero => simpa using seed
    | succ b ih =>
      rw [Nat.pow_succ]
      have c:=closed ⟨p^(b+1)%T,Nat.mod_lt _ positive⟩ ih
      simpa only [Nat.mod_mul_mod] using c
  intro hit
  have hdiv : k*p∣k*p^(j+1) := ⟨p^j,by rw [Nat.pow_succ];grobner⟩
  have z := q30 (Nat.dvd_trans (Nat.dvd_trans md hdiv) hit)
  rw [natCast_add,← q6] at z
  change (q1 m (k*p^(j+1)+7)).2+8=0 at z
  rw [q21 ret] at z
  have rem : (k*p^(j+1)+7)%T=(k*(p^(j+1)%T)+7)%T := by
    rw [Nat.add_mod (k*p^(j+1)),Nat.add_mod (k*(p^(j+1)%T)),
        Nat.mul_mod k (p^(j+1)),Nat.mul_mod k (p^(j+1)%T),Nat.mod_mod]
  rw [rem] at z
  exact excluded ⟨_,Nat.mod_lt _ positive⟩ (reach j) z

set_option maxRecDepth 50000 in
/-- No q2 of a prime works with cofactor 10. -/
theorem q146 {p : Nat} (hp : q4 p) (j : Nat) :
    ¬ 10*p^(j+1) ∣ fib (10*p^(j+1)+7)+8 := by
  intro hit
  have cases := q104 hp 5 j [3, 5, 107] [2, 5]
    ⟨q31 3 1 (by decide) (by decide +kernel),q31 5 2 (by decide) (by decide +kernel),q31 107 10 (by decide) (by decide +kernel),True.intro⟩
    ⟨q31 2 1 (by decide) (by decide +kernel),q31 5 2 (by decide) (by decide +kernel),True.intro⟩
    (by simp)
    (by rw [← q6]; decide +kernel)
    (by rw [← q6]; decide +kernel) hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with h|(h|h|h)|(h|h) <;> subst p
  · exact q26 10 5 25 100 [5, 25] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact q26 10 3 2 3 [0] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact q26 10 5 25 100 [5, 25] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact q26 10 107 214 72 [35, 1] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact q26 10 2 4 6 [2, 4] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact q26 10 5 25 100 [5, 25] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit

end A214791TwicePrime

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

def q3 (m t : Nat) : Prop :=
  ∃ a b : Nat, (q2 t).1=1+m*a ∧ (q2 t).2=m*b

theorem q9 {m t : Nat} [NeZero m] (hm : 1 < m) (ret : q1 m t=(1,0)) : q3 m t := by
  have x:=congrArg (fun z : Fin m × Fin m => z.1.val) ret
  have y:=congrArg (fun z : Fin m × Fin m => z.2.val) ret
  change (q2 t).1%m=1%m at x
  change (q2 t).2%m=0%m at y
  rw [Nat.mod_eq_of_lt hm] at x
  rw [Nat.zero_mod] at y
  refine ⟨(q2 t).1/m,(q2 t).2/m,?_,?_⟩
  · have h:=Nat.div_add_mod (q2 t).1 m;rw [x] at h;omega
  · have h:=Nat.div_add_mod (q2 t).2 m;rw [y] at h;omega

theorem q39 {m t : Nat} [NeZero m] (ret : q3 m t) : q1 m t=(1,0) := by
  obtain ⟨a,b,h,g⟩:=ret
  apply Prod.ext <;> apply Fin.ext
  · change (q2 t).1%m=1%m
    rw [h,Nat.add_mul_mod_self_left]
  · change (q2 t).2%m=0%m
    simp [g]

private theorem q154 {m T a b : Nat} (ha : (q2 T).1=1+m*a) (hb : (q2 T).2=m*b) (k : Nat) :
    ∃ c d, (q2 (T*k)).1=1+k*m*a+m*m*c ∧ (q2 (T*k)).2=k*m*b+m*m*d := by
  induction k with
  | zero => exact ⟨0,0,by simp [q2],by simp [q2]⟩
  | succ k ih =>
    obtain ⟨c,d,hu,hv⟩:=ih
    refine ⟨c+a*(k*a+m*c)+b*(k*b+m*d),d+b*(k*a+m*c)+(a+b)*(k*b+m*d),?_,?_⟩
    all_goals rw [Nat.mul_succ,q55];dsimp [q22];rw [ha,hb,hu,hv];grobner

theorem q7 {m T : Nat} (r : q3 m T) (k : Nat) : q3 m (T*k) := by
  obtain ⟨a,b,ha,hb⟩:=r
  obtain ⟨c,d,hu,hv⟩:=q154 ha hb k
  exact ⟨k*a+m*c,k*b+m*d,by grobner,by grobner⟩

theorem lift {m p T : Nat} (r : q3 m T) (div : p∣m) : q3 (m*p) (T*p) := by
  obtain ⟨a,b,ha,hb⟩:=r
  obtain ⟨c,d,hu,hv⟩:=q154 ha hb p
  obtain ⟨s,hs⟩:=div
  exact ⟨a+s*c,b+s*d,by grobner,by grobner⟩

theorem q19 {a b T : Nat} (cop : a.Coprime b) (ra : q3 a T) (rb : q3 b T) :
    q3 (a*b) T := by
  obtain ⟨u,v,h,g⟩:=ra
  obtain ⟨w,z,hb,gb⟩:=rb
  have adm : a ∣ (q2 T).1-1 := ⟨u,by omega⟩
  have bdm : b ∣ (q2 T).1-1 := ⟨w,by omega⟩
  obtain ⟨r,hr⟩:=cop.mul_dvd_of_dvd_of_dvd adm bdm
  obtain ⟨s,hs⟩:=cop.mul_dvd_of_dvd_of_dvd (show a∣(q2 T).2 from ⟨v,g⟩) (show b∣(q2 T).2 from ⟨z,gb⟩)
  exact ⟨r,s,by omega,hs⟩

def q13 (p : Nat) : Prop := 1 < p ∧ ∀ d : Nat, d∣p → d=1 ∨ d=p

theorem q65 (m : Nat) (hm : 1 < m) : ∃ p, q13 p ∧ p∣m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases reducible : ∃ d : Nat, d∣m ∧ 1 < d ∧ d < m
    · obtain ⟨d,hd,lo,lt⟩:=reducible
      obtain ⟨p,hp,pd⟩:=ih d lt lo
      exact ⟨p,hp,Nat.dvd_trans pd hd⟩
    · refine ⟨m,⟨hm,?_⟩,Nat.dvd_refl _⟩
      intro d hd
      have lt:=Nat.le_of_dvd (show 0 < m by omega) hd
      by_cases a : 1 < d
      · by_cases b : d < m
        · exact False.elim (reducible ⟨d,hd,a,b⟩)
        · exact Or.inr (by omega)
      · by_cases z : d=0
        · subst d;simp at hd;omega
        · exact Or.inl (by omega)

theorem q20 {p m : Nat} (prime : q13 p) (nd : ¬p∣m) : p.Coprime m := by
  rcases prime.2 _ (Nat.gcd_dvd_left p m) with h|h
  · exact h
  · exact False.elim (nd (h ▸ Nat.gcd_dvd_right p m))

theorem q33 {p : Nat} (prime : q13 p) : q4 p := by
  refine ⟨prime.1,?_⟩
  intro x y h
  by_cases hx : p∣x
  · exact Or.inl hx
  · exact Or.inr ((q20 prime hx).dvd_of_dvd_mul_left h)

theorem peel {p : Nat} (hp : 1 < p) (m : Nat) (hm : 0 < m) :
    ∃ e r, m=p^e*r ∧ ¬p∣r := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases div : p∣m
    · obtain ⟨q,hq⟩:=div
      have pos : 0 < q := by by_cases z:q=0 <;> simp_all <;> omega
      have lt : q < m := by
        have h:=Nat.mul_lt_mul_of_pos_right hp pos;simpa [hq] using h
      obtain ⟨e,r,g,nr⟩:=ih q lt pos
      exact ⟨e+1,r,by rw [hq,g,Nat.pow_succ];grobner,nr⟩
    · exact ⟨0,m,by simp,div⟩

def q37 (m : Nat) := ¬2∣m ∧ ¬3∣m ∧ ¬5∣m

theorem q70 {m r : Nat} (ok : q37 m) (d : r∣m) : q37 r :=
  ⟨fun h=>ok.1 (Nat.dvd_trans h d), fun h=>ok.2.1 (Nat.dvd_trans h d),
    fun h=>ok.2.2 (Nat.dvd_trans h d)⟩

private theorem q130 {p : Nat} (prime : q13 p) (ok : q37 p) :
    ∃ h, 0 < h ∧ q3 p (4*h) ∧ 7*h ≤ 4*p := by
  have pos:=prime.1
  obtain ⟨two,three,five⟩:=ok
  have large : 7 ≤ p := by
    by_cases sm : p < 7
    · have tab : ∀ i : Fin 7, 1 < i.val → 2∣i.val ∨ 3∣i.val ∨ 5∣i.val := by decide +kernel
      rcases tab ⟨p,sm⟩ pos with h|h|h <;> contradiction
    · omega
  letI : NeZero p := ⟨by omega⟩
  rcases q36 (q33 prime) with div|split|inert
  · have := Nat.le_of_dvd (by decide : 0 < 5) div;omega
  · refine ⟨(p-1)/2,by omega,?_,by omega⟩
    have ret:=q7 (q9 pos (q17 pos split)) 2
    rwa [show 4*((p-1)/2)=(p-1)*2 by omega]
  · refine ⟨(p+1)/2,by omega,?_,by omega⟩
    rw [show 4*((p+1)/2)=2*(p+1) by omega]
    exact q9 pos (q18 inert)

theorem q92 {p : Nat} (prime : q13 p) (ok : q37 p) (e : Nat) :
    ∃ h, 0 < h ∧ q3 (p^(e+1)) (4*h) ∧ 7*h ≤ 4*p^(e+1) := by
  induction e with
  | zero => simpa using q130 prime ok
  | succ e ih =>
    obtain ⟨h,pos,r,bd⟩:=ih
    have div : p∣p^(e+1) := ⟨p^e,by rw [Nat.pow_succ,Nat.mul_comm]⟩
    have ret:=lift r div
    refine ⟨h*p,Nat.mul_pos pos (by have := prime.1;omega),?_,?_⟩
    · rwa [Nat.pow_succ p (e+1),← Nat.mul_assoc]
    · have ht:=Nat.mul_le_mul_right p bd
      rw [Nat.pow_succ p (e+1)]
      simpa only [Nat.mul_assoc] using ht

/-- A clean modulus is a prime q2 or has a substantially shorter q15. -/
theorem q66 (m : Nat) (hm : 1 < m) (ok : q37 m) :
    ∃ h, 0 < h ∧ q3 m (4*h) ∧ 7*h ≤ 4*m ∧
      ((∃ p e, q4 p ∧ m=p^(e+1)) ∨ 49*h ≤ 16*m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    obtain ⟨p,prime,div⟩:=q65 m hm
    obtain ⟨e,r,eq,nd⟩:=peel prime.1 m (by omega)
    cases e with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq;exact False.elim (nd (eq ▸ div))
    | succ e =>
      let q:=p^(e+1)
      change m=q*r at eq
      have ph:=prime.1
      have qbig : 1 < q := by
        have a:=Nat.pow_pos (show 0 < p by omega) (n:=e)
        change 1 < p^(e+1);rw [Nat.pow_succ];have b:=Nat.mul_le_mul_right p (show 1 ≤ p^e by omega);omega
      have rpos : 0 < r := by by_cases z:r=0 <;> simp_all <;> omega
      obtain ⟨u,pu,ru,bu⟩:=q92 prime (q70 ok div) e
      change q3 q (4*u) at ru
      change 7*u ≤ 4*q at bu
      by_cases one : r=1
      · have mq : m=q := by simpa [one] using eq
        rw [mq]
        exact ⟨u,pu,ru,bu,Or.inl ⟨p,e,q33 prime,rfl⟩⟩
      · have lt : r < m := by simpa [eq] using Nat.mul_lt_mul_of_pos_right qbig rpos
        have rd : r∣m := ⟨q,eq.trans (Nat.mul_comm _ _)⟩
        obtain ⟨v,pv,rv,bv,_⟩:=ih r lt (by omega) (q70 ok rd)
        have cop:= (q20 prime nd).pow_left (e+1)
        have rqu:=q7 ru v
        have rrv:=q7 rv u
        rw [show 4*u*v=4*(u*v) by grobner] at rqu
        rw [show 4*v*u=4*(u*v) by grobner] at rrv
        have joined:= q19 cop rqu rrv
        have q22:=Nat.mul_le_mul bu bv
        have strong : 49*(u*v) ≤ 16*m := by
          rw [eq]; simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using q22
        refine ⟨u*v,Nat.mul_pos pu pv,eq ▸ joined,by omega,Or.inr strong⟩

private theorem q124 {m : Nat} (ok : q37 m) : Nat.Coprime 2 m ∧ Nat.Coprime 10 m := by
  have prime (p : Nat) (choice : p=2 ∨ p=5) : q13 p := by
    have pos : 1 < p := by rcases choice with h|h <;> omega
    refine ⟨pos,?_⟩
    intro d hd
    have bound:=Nat.le_of_dvd (show 0 < p by omega) hd
    have tab : ∀ i : Fin 6, ∀ j : Fin 6, (j.val=2 ∨ j.val=5) → i.val∣j.val → i.val=1 ∨ i.val=j.val := by decide +kernel
    have pp : p < 6 := by rcases choice with h|h <;> omega
    exact tab ⟨d,by omega⟩ ⟨p,pp⟩ choice hd
  have two:=q20 (prime 2 (Or.inl rfl)) ok.1
  have five:=q20 (prime 5 (Or.inr rfl)) ok.2.2
  exact ⟨two,two.mul_left five⟩

/-- For n equal to twice or ten times a clean m, the only exceptions to the
q15 bound are the single-prime-q2 cases. -/
theorem q110 (base m : Nat) (b : base=2 ∨ base=10) (hm : 0 < m) (ok : q37 m) :
    m=1 ∨ (∃ p j, q4 p ∧ m=p^(j+1)) ∨
      ∃ T, 0 < T ∧ T%2=0 ∧ q3 (base*m) T ∧ 49*T ≤ 96*(base*m) := by
  by_cases one : m=1
  · exact Or.inl one
  obtain ⟨h,pos,r,_,split⟩:=q66 m (by omega) ok
  rcases split with oneprime|short
  · exact Or.inr (Or.inl oneprime)
  apply Or.inr;apply Or.inr
  have cp:=q124 ok
  rcases b with b|b <;> subst base
  · refine ⟨12*h,by omega,by omega,?_,by omega⟩
    have two : q3 2 3 := q9 (by decide) (by decide +kernel)
    have a:=q7 two (4*h)
    have z:=q7 r 3
    rw [show 3*(4*h)=12*h by omega] at a
    rw [show 4*h*3=12*h by omega] at z
    exact q19 cp.1 a z
  · refine ⟨60*h,by omega,by omega,?_,by omega⟩
    have ten : q3 10 60 := q9 (by decide) (by decide +kernel)
    have z:=q7 r 15
    rw [show 4*h*15=60*h by omega] at z
    exact q19 cp.2 (q7 ten h) z

theorem q11 {n t i : Nat} [NeZero n] (hit : n∣fib t+8)
    (same : (q1 n t).2=(q1 n i).2) : n∣fib i+8 := by
  have h:=q30 hit
  apply q14 (fib i+8)
  change ((q2 t).2:Fin n)=((q2 i).2:Fin n) at same
  rw [q6,q6] at same
  simpa only [natCast_add,same] using h

/-- Reflection in an even q15 P < 2t gives an earlier positive hit at an odd t. -/
theorem q58 {n t P : Nat} (nz : 0 < n) (odd : t%2=1) (pp : 0 < P)
    (even : P%2=0) (short : P < 2*t) (ret : q3 n P) (hit : n∣fib t+8) :
    ∃ i, 0 < i ∧ i < t ∧ n∣fib i+8 := by
  letI : NeZero n := ⟨by omega⟩
  have rt:=q39 ret
  by_cases small : P ≤ t
  · have pos : 0 < t%P := by
      by_cases z : t%P=0
      · have d:=Nat.dvd_of_mod_eq_zero z
        have dt:=Nat.dvd_trans (Nat.dvd_of_mod_eq_zero even) d
        omega
      · omega
    exact ⟨t%P,pos,by have :=Nat.mod_lt t pp;omega,q11 hit (congrArg Prod.snd (q21 rt t))⟩
  · refine ⟨P-t,by omega,by omega,?_⟩
    apply q11 hit
    exact q54 t (P-t) (by omega) (by rw [show t+(P-t)=P by omega];exact rt)

private theorem q56 {n m T t : Nat} [NeZero m] (md : m∣n)
    (ret : q1 m T=(1,0)) (hit : n∣fib t+8) :
    (q1 m (t%T)).2+8=0 := by
  have h:=q30 (Nat.dvd_trans md hit)
  rw [natCast_add,← q6] at h
  change (q1 m t).2+8=0 at h
  rwa [q21 ret] at h

theorem q147 {n : Nat} (even : n%2=0) (hit : n∣fib (n+7)+8) :
    ∃ b m, (b=2 ∨ b=10) ∧ 0 < m ∧ q37 m ∧ n=b*m := by
  have h2:=q56 (Nat.dvd_of_mod_eq_zero even) (show q1 2 3=(1,0) by decide +kernel) hit
  have tab : ∀ i : Fin 3, (q1 2 i.val).2+8=0 → i.val=0 := by decide +kernel
  have t:=tab ⟨(n+7)%3,Nat.mod_lt _ (by decide)⟩ h2
  change (n+7)%3=0 at t
  have nn : ¬4∣n := by
    intro d
    have h:=q56 d (show q1 4 6=(1,0) by decide +kernel) hit
    have idx : (n+7)%6=3 := by omega
    rw [idx] at h
    exact (by decide +kernel : (q1 4 3).2+8≠0) h
  have n25 : ¬25∣n := by
    intro d
    have h:=q56 d (show q1 25 100=(1,0) by decide +kernel) hit
    have idx : (n+7)%100=57 := by omega
    rw [idx] at h
    exact (by decide +kernel : (q1 25 57).2+8≠0) h
  by_cases five : 5∣n
  · refine ⟨10,n/10,Or.inr rfl,by omega,⟨by omega,by omega,by omega⟩,by omega⟩
  · refine ⟨2,n/2,Or.inl rfl,by omega,⟨by omega,by omega,by omega⟩,by omega⟩

/-- Every even A214791 candidate other than 26 has an earlier positive hit. -/
theorem q183 (n : Nat) (even : n%2=0) (neq : n≠26) (hit : n∣fib (n+7)+8) :
    ∃ i, 0 < i ∧ i < n+7 ∧ n∣fib i+8 := by
  obtain ⟨b,m,bases,pos,ok,eq⟩:=q147 even hit
  rcases q110 b m bases pos ok with one|⟨p,j,hp,hj⟩|⟨T,hT,ev,ret,short⟩
  · subst m;simp only [Nat.mul_one] at eq;subst n
    rcases bases with h|h <;> subst b
    · exact ⟨3,by decide,by decide,by decide +kernel⟩
    · exact False.elim ((by decide +kernel : ¬10∣fib (10+7)+8) hit)
  · subst m;subst n
    rcases bases with h|h <;> subst b
    · obtain ⟨h,e⟩:=q97 hp (by omega : 0 < j+1) hit
      rw [h,e] at neq
      contradiction
    · exact False.elim (q146 hp j hit)
  · rw [←eq] at ret short
    exact q58 (by omega) (by omega) hT ev (by omega) ret hit

end A214791TwicePrime

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

private theorem q95 {n m T t : Nat} [NeZero m] (d : m∣n) (ret : q1 m T=(1,0))
    (hit : n∣fib t+8) : (q1 m (t%T)).2+8=0 := by
  have z:=q30 (Nat.dvd_trans d hit)
  rw [natCast_add,← q6] at z
  change (q1 m t).2+8=0 at z
  rwa [q21 ret] at z

private theorem q138 {n : Nat} (hn : 8 ≤ n) (even : n%2=0) (hit : n∣fib (n-7)+8) :
    n%3=1 ∧ ∃ b m, (b=2 ∨ b=10) ∧ 0 < m ∧ q37 m ∧ n=b*m := by
  have h2:=q95 (Nat.dvd_of_mod_eq_zero even) (show q1 2 3=(1,0) by decide +kernel) hit
  have tab : ∀ i : Fin 3, (q1 2 i.val).2+8=0 → i.val=0 := by decide +kernel
  have t:=tab ⟨(n-7)%3,Nat.mod_lt _ (by decide)⟩ h2
  change (n-7)%3=0 at t
  have nn : ¬4∣n := by
    intro d
    have h:=q95 d (show q1 4 6=(1,0) by decide +kernel) hit
    rw [show (n-7)%6=3 by omega] at h
    exact (by decide +kernel : (q1 4 3).2+8≠0) h
  have n25 : ¬25∣n := by
    intro d
    have h:=q95 d (show q1 25 100=(1,0) by decide +kernel) hit
    rw [show (n-7)%100=43 by omega] at h
    exact (by decide +kernel : (q1 25 43).2+8≠0) h
  refine ⟨by omega,?_⟩
  by_cases five : 5∣n
  · exact ⟨10,n/10,Or.inr rfl,by omega,⟨by omega,by omega,by omega⟩,by omega⟩
  · exact ⟨2,n/2,Or.inl rfl,by omega,⟨by omega,by omega,by omega⟩,by omega⟩

theorem q76 {p : Nat} (hp : q4 p) (c e : Nat) (big : 7 ≤ 2*c*p^e)
    (hit : p∣fib (2*c*p^e-7)+8) :
    p∣5 ∨ p∣fib (2*c+7)+8 ∨ p∣fib (if 2*c ≤ 7 then 7-2*c else 2*c-7)+8 := by
  have pos:=hp.1
  letI : NeZero p := ⟨by omega⟩
  let i:=2*c*p^e-7
  have hi : i+7=2*c*p^e := by dsimp [i];omega
  have atpos (T u : Nat) (ret : q1 p T=(1,0)) (eq : 2*c*p^e=T*u+2*c) :
      p∣fib (if 2*c ≤ 7 then 7-2*c else 2*c-7)+8 := by
    by_cases short : 2*c ≤ 7
    · rw [if_pos short]
      have idx : i+(7-2*c)=T*u+0 := by omega
      exact q11 (t:=i) hit (q54 i _ (by omega)
        (by rw [idx,q15 ret];rfl))
    · rw [if_neg short]
      have idx : i=T*u+(2*c-7) := by omega
      exact q11 (t:=i) hit (by rw [idx,q15 ret])
  rcases q36 hp with five|split|inert
  · exact Or.inl five
  · obtain ⟨u,hu⟩:=q73 pos e
    exact Or.inr (Or.inr (atpos (p-1) (2*c*u) (q17 pos split) (by rw [hu];grobner)))
  · have ret:=q18 inert
    rcases q74 pos e with ⟨u,hu⟩|⟨u,hu⟩
    · exact Or.inr (Or.inr (atpos _ (c*u) ret (by rw [hu];grobner)))
    · have eq : 2*c*p^e+2*c=2*(p+1)*(c*u+c) := by rw [hu];grobner
      have idx : i+(2*c+7)=2*(p+1)*(c*u+c)+0 := by omega
      exact Or.inr (Or.inl (q11 (t:=i) hit (q54 i _ (by omega)
        (by rw [idx,q15 ret];rfl))))

private theorem q131 (p j : Nat) (h : p%3=1) : p^j%3=1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.pow_succ,Nat.mul_mod,ih,h]

private theorem q117 (j : Nat) (big : 7 ≤ 10*107^(j+1)) :
    ¬10*107^(j+1)∣fib (10*107^(j+1)-7)+8 := by
  intro hit
  have dv : 214∣10*107^(j+1) := ⟨5*107^j,by rw [Nat.pow_succ];grobner⟩
  have h:=q95 dv (show q1 214 72=(1,0) by decide +kernel) hit
  have r (k : Nat) : 107^(k+1)%72=35 ∨ 107^(k+1)%72=1 := by
    induction k with
    | zero => exact Or.inl (by decide)
    | succ k ih =>
      rw [Nat.pow_succ,Nat.mul_mod]
      rcases ih with a|a <;> rw [a] <;> decide
  have mods := r j
  have rem : (10*107^(j+1)-7)%72=55 ∨ (10*107^(j+1)-7)%72=3 := by omega
  rcases rem with k|k <;> rw [k] at h
  · exact (by decide +kernel : (q1 214 55).2+8≠0) h
  · exact (by decide +kernel : (q1 214 3).2+8≠0) h

private theorem q105 (b p j : Nat) (base : b=2 ∨ b=10) (hp : q4 p)
    (ok : q37 (p^(j+1))) (hn : 8 ≤ b*p^(j+1)) (mod3 : (b*p^(j+1))%3=1)
    (hit : b*p^(j+1)∣fib (b*p^(j+1)-7)+8) : False := by
  have pd : p∣p^(j+1) := ⟨p^j,by rw [Nat.pow_succ,Nat.mul_comm]⟩
  have cp : q37 p := ⟨fun h=>ok.1 (Nat.dvd_trans h pd),
    fun h=>ok.2.1 (Nat.dvd_trans h pd),fun h=>ok.2.2 (Nat.dvd_trans h pd)⟩
  have div := Nat.dvd_trans (Nat.dvd_mul_left_of_dvd pd b) hit
  rcases base with h|h <;> subst b
  · have opts:=q76 hp 1 (j+1) (by omega) div
    change p∣5 ∨ p∣42 ∨ p∣13 at opts
    have le : p ≤ 42 := by rcases opts with h|h|h <;> have :=Nat.le_of_dvd (by decide) h <;> omega
    have tbl : ∀ i : Fin 43, 1 < i.val → ¬2∣i.val → ¬3∣i.val → ¬5∣i.val →
        (i.val∣5 ∨ i.val∣42 ∨ i.val∣13) → i.val%3=1 := by decide +kernel
    have pr:=tbl ⟨p,by omega⟩ hp.1 cp.1 cp.2.1 cp.2.2 opts
    rw [Nat.mul_mod,q131 p (j+1) pr] at mod3
    contradiction
  · have opts:=q76 hp 5 (j+1) (by omega) div
    change p∣5 ∨ p∣1605 ∨ p∣10 at opts
    have sel : p∣2 ∨ p∣3 ∨ p∣5 ∨ p∣107 := by
      rcases opts with five|x|y
      · exact Or.inr (Or.inr (Or.inl five))
      · rcases hp.2 3 535 x with three|rest
        · exact Or.inr (Or.inl three)
        rcases hp.2 5 107 rest with five|larger
        · exact Or.inr (Or.inr (Or.inl five))
        · exact Or.inr (Or.inr (Or.inr larger))
      · rcases hp.2 2 5 y with two|five
        · exact Or.inl two
        · exact Or.inr (Or.inr (Or.inl five))
    have le : p ≤ 107 := by rcases sel with h|h|h|h <;> have :=Nat.le_of_dvd (by decide) h <;> omega
    have tbl : ∀ i : Fin 108, 1 < i.val → ¬2∣i.val → ¬3∣i.val → ¬5∣i.val →
        (i.val∣2 ∨ i.val∣3 ∨ i.val∣5 ∨ i.val∣107) → i.val=107 := by decide +kernel
    have fin:=tbl ⟨p,by omega⟩ hp.1 cp.1 cp.2.1 cp.2.2 sel
    change p=107 at fin
    subst p
    exact q117 j (by omega) hit

/-- 10 is the only q64 even A214790 term. -/
theorem q93 (n : Nat) (start : 8 ≤ n) (even : n%2=0) (neq : n≠10)
    (hit : n∣fib (n-7)+8) : ∃ i, 0 < i ∧ i < n-7 ∧ n∣fib i+8 := by
  by_cases small : n ≤ 343
  · have tab : ∀ i : Fin 344, 8 ≤ i.val → i.val%2=0 →
        i.val∣(q2 (i.val-7)).2+8 → i.val=10 := by decide +kernel
    have eq:=tab ⟨n,by omega⟩ start even (by simpa only [q6] using hit)
    exact False.elim (neq eq)
  obtain ⟨mod3,b,m,base,pos,ok,eq⟩:=q138 start even hit
  rcases q110 b m base pos ok with one|⟨p,j,hp,hj⟩|⟨T,positive,ev,ret,short⟩
  · subst m;rcases base with h|h <;> omega
  · subst m;subst n;exact False.elim (q105 b p j base hp ok start mod3 hit)
  · rw [←eq] at ret short
    exact q58 (by omega) (by omega) positive ev (by omega) ret hit

def q40 (n t : Nat) : Prop := 0 < t ∧ n∣fib t+8 ∧ ∀ i, 0 < i → i < t → ¬ n∣fib i+8

theorem q77 (n : Nat) (start : 8 ≤ n) (even : n%2=0) : q40 n (n-7) ↔ n=10 := by
  constructor
  · intro h
    by_cases good : n=10
    · exact good
    obtain ⟨i,hi,lt,d⟩:=q93 n start even good h.2.1
    exact False.elim (h.2.2 i hi lt d)
  · rintro rfl
    refine ⟨by decide,by decide +kernel,?_⟩
    intro i hi lt
    have tab : ∀ k : Fin 3, 0 < k.val → ¬10∣(q2 k.val).2+8 := by decide +kernel
    simpa only [q6] using tab ⟨i,lt⟩ hi
/-- One can omit a prime by setting its exponent to zero. -/
def q51 (m : Nat) : Prop := ∃ p q a b : Nat, q4 p ∧ q4 q ∧ m=p^a*q^b

private theorem q120 (p : Nat) (h : p=3 ∨ p=5) : q13 p := by
  have large : 1 < p := by rcases h with h|h <;> omega
  refine ⟨large,?_⟩
  intro d hd
  have bound:=Nat.le_of_dvd (show 0 < p by omega) hd
  have top : p < 6 := by rcases h with h|h <;> omega
  have tab : ∀ i j : Fin 6, (i.val=3 ∨ i.val=5) → j.val∣i.val → j.val=1 ∨ j.val=i.val := by decide +kernel
  exact tab ⟨p,top⟩ ⟨d,by omega⟩ h hd

private theorem q132 {p : Nat} (hp : q4 p) (e : Nat) : q51 (p^e) :=
  ⟨p,p,e,0,hp,hp,by simp⟩

private theorem q83 {u v a b : Nat} (cop : Nat.Coprime a b)
    (ra : q3 a (4*u)) (rb : q3 b (4*v)) : q3 (a*b) (4*(u*v)) := by
  apply q19 cop
  · simpa only [Nat.mul_assoc] using q7 ra v
  · have e : 4*v*u=4*(u*v) := by grobner
    simpa only [e] using q7 rb u

private theorem q139 (m : Nat) (hm : 1 < m) (ok : q37 m) :
    q51 m ∨ ∃ h, 0 < h ∧ q3 m (4*h) ∧ 343*h ≤ 64*m := by
  obtain ⟨p,prime,pd⟩:=q65 m hm
  obtain ⟨e,r,eq,nd⟩:=peel prime.1 m (by omega)
  cases e with
  | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq;exact False.elim (nd (eq ▸ pd))
  | succ e =>
    have pp:=prime.1
    have pr : 0 < r := by by_cases z:r=0 <;> simp_all <;> omega
    by_cases one : r=1
    · left;rw [eq,one,Nat.mul_one];exact q132 (q33 prime) _
    have rd : r∣m := ⟨p^(e+1),eq.trans (Nat.mul_comm _ _)⟩
    obtain ⟨v,pv,rv,_,shape⟩:=q66 r (by omega) (q70 ok rd)
    rcases shape with ⟨q,j,hq,hj⟩|small
    · exact Or.inl ⟨p,q,e+1,j+1,q33 prime,hq,by rw [eq,hj]⟩
    · obtain ⟨u,pu,ru,bu⟩:=q92 prime (q70 ok pd) e
      have comb:=q83 ((q20 prime nd).pow_left (e+1)) ru rv
      have bound:=Nat.mul_le_mul bu small
      refine Or.inr ⟨u*v,Nat.mul_pos pu pv,eq ▸ comb,?_⟩
      rw [eq]
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bound

private theorem q121 (p h : Nat) (r : q3 p (4*h)) (e : Nat) :
    q3 (p^(e+1)) (4*(h*p^e)) := by
  induction e with
  | zero => simpa using r
  | succ e ih =>
    have pdiv : p∣p^(e+1) := ⟨p^e,by rw [Nat.pow_succ,Nat.mul_comm]⟩
    have l:=lift ih pdiv
    rw [Nat.pow_succ p (e+1),Nat.pow_succ p e]
    rw [Nat.pow_succ p e] at l
    simpa only [Nat.mul_assoc] using l

private theorem q140 (m : Nat) (pos : 0 < m) (odd : ¬2∣m) (five : ¬5∣m) :
    q51 m ∨ ∃ h, 0 < h ∧ q3 m (4*h) ∧ 147*h ≤ 32*m := by
  have p3:=q120 3 (Or.inl rfl)
  obtain ⟨a,s,eq,nd⟩:=peel p3.1 m pos
  have sd : s∣m := ⟨3^a,eq.trans (Nat.mul_comm _ _)⟩
  have ps : 0 < s := by by_cases z:s=0 <;> simp_all <;> omega
  have clean : q37 s := ⟨fun d=>odd (Nat.dvd_trans d sd),nd,fun d=>five (Nat.dvd_trans d sd)⟩
  by_cases one : s=1
  · left;rw [eq,one,Nat.mul_one];exact q132 (q33 p3) _
  cases a with
  | zero =>
    have same : m=s := by simpa using eq
    rw [same]
    rcases q139 s (by omega) clean with two|⟨h,ph,ret,small⟩
    · exact Or.inl two
    · exact Or.inr ⟨h,ph,ret,by omega⟩
  | succ a =>
    obtain ⟨v,pv,rv,_,sh⟩:=q66 s (by omega) clean
    rcases sh with ⟨q,j,hq,hj⟩|short
    · exact Or.inl ⟨3,q,a+1,j+1,q33 p3,hq,by rw [eq,hj]⟩
    · have rt : q3 3 (4*2) := q9 (by decide) (by decide +kernel)
      have combined:=q83 ((q20 p3 nd).pow_left (a+1)) (q121 3 2 rt a) rv
      have pa:=Nat.pow_pos (by decide : 0 < 3) (n:=a)
      refine Or.inr ⟨(2*3^a)*v,Nat.mul_pos (by omega) pv,eq ▸ combined,?_⟩
      rw [eq,Nat.pow_succ]
      calc
        _ = (6*3^a)*(49*v) := by grobner
        _ ≤ (6*3^a)*(16*s) := Nat.mul_le_mul_left _ short
        _ = _ := by grobner

/-- An odd modulus outside the two-base family (after removing powers of 5)
has a uniformly short Fibonacci q15. -/
theorem q155 (n : Nat) (pos : 0 < n) (odd : n%2=1) :
    (∃ a m, n=5^a*m ∧ q51 m) ∨ ∃ T, 0 < T ∧ q3 n T ∧ 147*T ≤ 128*n := by
  have p5:=q120 5 (Or.inr rfl)
  obtain ⟨a,m,eq,nd⟩:=peel p5.1 n pos
  have md : m∣n := ⟨5^a,eq.trans (Nat.mul_comm _ _)⟩
  have mpos : 0 < m := by by_cases z:m=0 <;> simp_all <;> omega
  have modd : ¬2∣m := by intro h;have d:=Nat.dvd_trans h md;omega
  rcases q140 m mpos modd nd with two|⟨h,ph,r,bd⟩
  · exact Or.inl ⟨a,m,eq,two⟩
  · cases a with
    | zero =>
      have same : n=m := by simpa using eq
      rw [same]
      exact Or.inr ⟨4*h,by omega,r,by omega⟩
    | succ a =>
      have rt : q3 5 (4*5) := q9 (by decide) (by decide +kernel)
      have joined:=q83 ((q20 p5 nd).pow_left (a+1)) (q121 5 5 rt a) r
      have pf:=Nat.pow_pos (by decide : 0 < 5) (n:=a)
      refine Or.inr ⟨4*((5*5^a)*h),Nat.mul_pos (by decide) (Nat.mul_pos (by omega) ph),eq ▸ joined,?_⟩
      rw [eq,Nat.pow_succ]
      calc
        _ = (4*5*5^a)*(147*h) := by grobner
        _ ≤ (4*5*5^a)*(32*m) := Nat.mul_le_mul_left _ bd
        _ = _ := by grobner

private def q34 : List Nat := [3,7,11,13,17,19,23,29,31,37,41,43,47,53]

private theorem q101 {p : Nat} (h : p∈q34) : q4 p := by
  have size : 1 < p ∧ p < 54 := by
    simp [q34] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
  apply q33
  refine ⟨size.1,?_⟩
  intro d hd
  have dsmall:=Nat.le_of_dvd (show 0 < p by omega) hd
  have tab : ∀ i j : Fin 54, j.val∈q34 → i.val∣j.val → i.val=1 ∨ i.val=j.val := by decide +kernel
  exact tab ⟨d,by omega⟩ ⟨p,size.2⟩ h hd

private theorem q133 (n : Nat) (odd : n%2=1) (small : n < 55) :
    ∃ a m, n=5^a*m ∧ q51 m := by
  let data : List (Nat × Nat × Nat × Nat × Nat) := [
    (0,3,0,3,0), (0,3,1,3,0), (1,3,0,3,0), (0,7,1,3,0),
    (0,3,2,3,0), (0,11,1,3,0), (0,13,1,3,0), (1,3,1,3,0),
    (0,17,1,3,0), (0,19,1,3,0), (0,3,1,7,1), (0,23,1,3,0),
    (2,3,0,3,0), (0,3,3,3,0), (0,29,1,3,0), (0,31,1,3,0),
    (0,3,1,11,1), (1,7,1,3,0), (0,37,1,3,0), (0,3,1,13,1),
    (0,41,1,3,0), (0,43,1,3,0), (1,3,2,3,0), (0,47,1,3,0),
    (0,7,2,3,0), (0,3,1,17,1), (0,53,1,3,0)]
  let row (i : Nat) := data[i/2]?.getD (0,3,0,3,0)
  have tab : ∀ i : Fin 55, i.val%2=1 →
      let (a,p,b,q,c):=row i.val
      p∈q34 ∧ q∈q34 ∧ i.val=5^a*(p^b*q^c) := by decide +kernel
  have result := tab ⟨n,small⟩ odd
  obtain ⟨a,p,b,q,c,h⟩ : ∃ a p b q c, row n=(a,p,b,q,c) := by
    obtain ⟨a,p,b,q,c⟩:=row n
    exact ⟨_,_,_,_,_,rfl⟩
  change (let (a,p,b,q,c):=row n; p∈q34 ∧ q∈q34 ∧ n=5^a*(p^b*q^c)) at result
  rw [h] at result
  exact ⟨a,p^b*q^c,result.2.2,p,q,b,c,q101 result.1,q101 result.2.1,rfl⟩

/-- Every odd term of either sequence has at most two prime bases apart from 5. -/
theorem q89 (n : Nat) (odd : n%2=1)
    (first : q40 n (n+7) ∨ q40 n (n-7)) :
    ∃ a p q b c : Nat, q4 p ∧ q4 q ∧ n=5^a*(p^b*q^c) := by
  suffices shaped : ∃ a m, n=5^a*m ∧ q51 m by
    obtain ⟨a,m,eq,p,q,b,c,hp,hq,fac⟩:=shaped
    exact ⟨a,p,q,b,c,hp,hq,by rw [eq,fac]⟩
  by_cases small : n < 55
  · exact q133 n odd small
  have pos : 0 < n := by omega
  letI : NeZero n := ⟨by omega⟩
  rcases q155 n pos odd with done|⟨T,pt,ret,short⟩
  · exact done
  have impossible (i : Nat) (firstHitAt : q40 n i) (bound : T < i) : False := by
    have hit:=q11 firstHitAt.2.1 (congrArg Prod.snd (q21 (q39 ret) i))
    have nz : 0 < i%T := by
      by_cases z : i%T=0
      · rw [z,show fib 0=0 from rfl,Nat.zero_add] at hit
        have l:=Nat.le_of_dvd (by decide : 0 < 8) hit;omega
      · omega
    exact firstHitAt.2.2 _ nz (by have :=Nat.mod_lt i pt;omega) hit
  rcases first with h|h <;> exact False.elim (impossible _ h (by omega))

end A214791TwicePrime

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

theorem q179 {m : Nat} [NeZero m] (B : Nat) (pos : 0 < B) (ret : q1 m B=(1,0)) :
    ∃ d, 0 < d ∧ q1 m d=(1,0) ∧ ∀ j, 0 < j → q1 m j=(1,0) → d ≤ j := by
  induction B using Nat.strongRecOn with
  | ind B ih =>
    by_cases smaller : ∃ j, 0 < j ∧ j < B ∧ q1 m j=(1,0)
    · obtain ⟨j,pj,lt,r⟩:=smaller;exact ih j lt pj r
    · refine ⟨B,pos,ret,?_⟩
      intro j pj r
      by_cases lt : j < B
      · exact False.elim (smaller ⟨j,pj,lt,r⟩)
      · omega

theorem q141 {m d : Nat} [NeZero m] (pos : 0 < d) (r : q1 m d=(1,0))
    (least : ∀ j,0 < j → q1 m j=(1,0) → d ≤ j) {a : Nat} (ha : q1 m a=(1,0)) :
    d∣a := by
  apply Nat.dvd_of_mod_eq_zero
  by_cases z : a%d=0
  · exact z
  · have lt:=Nat.mod_lt a pos
    have h : q1 m (a%d)=(1,0) := (q21 r a).symm.trans ha
    have bad:=least (a%d) (by omega) h
    omega

theorem q86 (m : Nat) [NeZero m] (k i j : Nat)
    (eq : q1 m (k+i)=q1 m (k+j)) : q1 m i=q1 m j := by
  induction k with
  | zero => simpa using eq
  | succ k ih =>
    apply ih
    rw [show k+1+i=(k+i)+1 by omega,show k+1+j=(k+j)+1 by omega,q16 m (k+i) 1,q16 m (k+j) 1,
        show q1 m 1=(0,1) from rfl] at eq
    have x:=congrArg Prod.fst eq
    have y:=congrArg Prod.snd eq
    apply Prod.ext <;> dsimp only [mul] at x y ⊢ <;> grobner

theorem q128 {n t T : Nat} (big : 8 < n) (pos : 0 < T) (lt : T < t) (r : q3 n T)
    (hit : n∣fib t+8) : ∃ i,0 < i ∧ i < t ∧ n∣fib i+8 := by
  letI : NeZero n := ⟨by omega⟩
  have d:=q11 hit (congrArg Prod.snd (q21 (q39 r) t))
  have nz : 0 < t%T := by
    by_cases z : t%T=0
    · rw [z,show fib 0=0 from rfl,Nat.zero_add] at d
      have :=Nat.le_of_dvd (by decide : 0 < 8) d;omega
    · omega
  exact ⟨t%T,nz,by have:=Nat.mod_lt t pos;omega,d⟩

theorem q134 (m : Nat) [NeZero m] (j : Nat) :
    let (a,b):=q1 m (2*j)
    a^(2 : Nat)+a*b-b^(2 : Nat)=1 := by
  induction j with
  | zero => change (1:Fin m)^(2 : Nat)+1*0-0^(2 : Nat)=1;grobner
  | succ j ih =>
    rw [show 2*(j+1)=2*j+2 by omega,q16,show q1 m 2=(1,1) from rfl]
    dsimp only [mul] at ih ⊢
    grobner

end A214791TwicePrime

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

theorem q59 (t : Nat) :
    A214791PrimePowers.pair t=((q2 t).2,(q2 t).1+(q2 t).2) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [A214791PrimePowers.pair,q2,ih]

theorem q78 {m t : Nat} (r : q3 m t) : A214791PrimePowers.q12 m t := by
  obtain ⟨a,b,x,y⟩:=r
  unfold A214791PrimePowers.q12
  rw [q59]
  constructor
  · exact Int.ofNat_dvd.mpr ⟨b,y⟩
  · refine ⟨(a:Int)+(b:Int),?_⟩
    rw [x,y];push_cast;grobner

theorem q67 {m t : Nat} (ht : 2 ≤ t) (r : A214791PrimePowers.q12 m t) :
    q3 m t := by
  unfold A214791PrimePowers.q12 at r
  rw [q59] at r
  have y : m∣(q2 t).2 := Int.ofNat_dvd.mp r.1
  have pos (s : Nat) : 0 < (q2 (s+1)).2 := by
    induction s with
    | zero => decide
    | succ s ih => change 0 < (q2 (s+1)).1+(q2 (s+1)).2;omega
  have one : 1 ≤ (q2 t).1 := by
    obtain ⟨s,rfl⟩ : ∃ s,t=s+2 := ⟨t-2,by omega⟩
    exact pos s
  have first : (m:Int)∣((q2 t).1:Int)-1 := by
    have z:=Int.dvd_sub r.2 r.1
    change (m:Int)∣(((q2 t).1+(q2 t).2:Nat):Int)-1-((q2 t).2:Int) at z
    rw [Int.natCast_add] at z
    rwa [show ((q2 t).1:Int)+(q2 t).2-1-(q2 t).2=((q2 t).1:Int)-1 by omega] at z
  have z : m∣(q2 t).1-1 := Int.ofNat_dvd.mp (by rw [Int.natCast_sub one];exact first)
  obtain ⟨a,ha⟩:=z;obtain ⟨b,hb⟩:=y
  exact ⟨a,b,by omega,hb⟩

theorem q75 {p : Nat} (pr : q13 p) (odd : ¬2∣p) :
    ∃ h,0 < h ∧ h ≤ p ∧ q3 p (4*h) := by
  by_cases three:p=3
  · subst p;exact ⟨2,by decide,by decide,q9 (by decide) (by decide +kernel)⟩
  by_cases five:p=5
  · subst p;exact ⟨5,by decide,by decide,q9 (by decide) (by decide +kernel)⟩
  have clean : q37 p := ⟨odd,fun d=>by rcases pr.2 3 d with e|e <;> omega,
    fun d=>by rcases pr.2 5 d with e|e <;> omega⟩
  obtain ⟨h,pos,ret,bound⟩:=q92 pr clean 0
  have boundp : 7*h ≤ 4*p := by simpa using bound
  have retp : q3 p (4*h) := by simpa using ret
  exact ⟨h,pos,by omega,retp⟩

theorem q102 (n : Nat) (nz : 0 < n) (odd : ¬2∣n) :
    ∃ h,0 < h ∧ h ≤ n ∧ q3 n (4*h) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases one:n=1
    · subst n;exact ⟨1,by decide,by decide,1,3,by decide,by decide⟩
    obtain ⟨p,pr,pd⟩:=q65 n (by omega)
    obtain ⟨e,m,eq,nd⟩:=peel pr.1 n nz
    cases e with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq;exact False.elim (nd (eq ▸ pd))
    | succ e =>
      obtain ⟨u,pu,bu,ru⟩:=q75 pr (fun z=>odd (Nat.dvd_trans z pd))
      have lifted (e : Nat) : q3 (p^(e+1)) (4*(u*p^e)) := by
        induction e with
        | zero => simpa using ru
        | succ e h =>
          have z:=lift h (show p∣p^(e+1) from ⟨p^e,by rw [Nat.pow_succ,Nat.mul_comm]⟩)
          rw [Nat.pow_succ p (e+1),Nat.pow_succ p e]
          rw [Nat.pow_succ p e] at z
          simpa only [Nat.mul_assoc] using z
      have pm : 0 < m := by by_cases z:m=0 <;> simp_all <;> omega
      have exp : 1 < p^(e+1) := Nat.one_lt_pow (by omega) pr.1
      have lt : m < n := by rw [eq];simpa using Nat.mul_lt_mul_of_pos_right exp pm
      have md : m∣n := ⟨p^(e+1),eq.trans (Nat.mul_comm _ _)⟩
      obtain ⟨v,pv,bv,rv⟩:=ih m lt pm (fun z=>odd (Nat.dvd_trans z md))
      have cop:=(q20 pr nd).pow_left (e+1)
      have holder:=q7 (lifted e) v
      have other:=q7 rv (u*p^e)
      rw [show 4*v*(u*p^e)=4*((u*p^e)*v) by grobner] at other
      rw [Nat.mul_assoc] at holder
      have bound:=Nat.mul_le_mul (Nat.mul_le_mul_right (p^e) bu) bv
      refine ⟨u*p^e*v,Nat.mul_pos (Nat.mul_pos pu (Nat.pow_pos (by have:=pr.1;omega))) pv,?_,eq ▸ q19 cop holder other⟩
      rw [eq,Nat.pow_succ,Nat.mul_comm (p^e) p];exact bound

/-- An odd first-hit term has no repeated prime factor other than 3 or 13. -/
theorem q125 {p n : Nat} (pr : q13 p) (away : p≠3 ∧ p≠13)
    (odd : n%2=1) (square : p^(2 : Nat)∣n) (hit : n∣fib (n+7)+8) :
    ∃ i,0 < i ∧ i < n+7 ∧ n∣fib i+8 := by
  have nz : 0 < n := by omega
  have p2 : p∣p^(2 : Nat) := ⟨p,by rw [Nat.pow_succ,Nat.pow_one]⟩
  have pd:=Nat.dvd_trans p2 square
  have no2 : ¬2∣n := by omega
  have oddp : ¬2∣p := fun d=>no2 (Nat.dvd_trans d pd)
  have large : 4 < p := by have:=pr.1;omega
  obtain ⟨e,m,eq,nd⟩:=peel pr.1 n nz
  have e2 : 2 ≤ e := by
    cases e with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq;exact False.elim (nd (eq ▸ pd))
    | succ e =>
      cases e with
      | zero =>
        rw [Nat.pow_one] at eq
        rw [eq,show p^(2 : Nat)=p*p by rw [Nat.pow_succ,Nat.pow_one]] at square
        exact False.elim (nd (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p) square))
      | succ e => omega
  have md : m∣n := ⟨p^e,eq.trans (Nat.mul_comm _ _)⟩
  have qd : p^e∣n := ⟨m,eq⟩
  have pm : 0 < m := by by_cases z:m=0 <;> simp_all <;> omega
  obtain ⟨u,pu,bu,ru⟩:=q75 pr oddp
  obtain ⟨v,pv,bv,rv⟩:=q102 m pm (fun d=>no2 (Nat.dvd_trans d md))
  have hit' : n∣(A214791PrimePowers.pair (n+7)).1+8 := by simpa only [q59,q6] using hit
  have kept:=A214791PrimePowers.q96 p e n (4*u) pr.1 pr.2 (by omega) pd qd odd hit' (q78 ru)
  have lift:=q67 (by omega) kept
  have a:=q7 lift v
  have b:=q7 rv u
  rw [Nat.mul_assoc] at a
  rw [show 4*v*u=4*(u*v) by grobner] at b
  have r : q3 n (4*(u*v)) := eq ▸ q19 ((q20 pr nd).pow_left e) a b
  have pbound : 4*p ≤ p^e := by
    have b:=Nat.mul_le_mul_right p (show 4 ≤ p by omega)
    have c:=Nat.pow_le_pow_right (n:=p) (by omega) e2
    rw [Nat.pow_succ p 1,Nat.pow_one] at c;omega
  have bd : 4*(u*v) ≤ n := by
    rw [eq,←Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul_left 4 bu) pbound) bv
  have big : 8 < n := by
    have bound:=Nat.le_of_dvd nz square
    have pp:=Nat.mul_le_mul (show 5 ≤ p by omega) (show 5 ≤ p by omega)
    rw [Nat.pow_succ,Nat.pow_one] at bound;omega
  letI : NeZero n := ⟨by omega⟩
  let T:=4*(u*v)
  have pos : 0 < T := Nat.mul_pos (by decide) (Nat.mul_pos pu pv)
  have z:=q11 hit (congrArg Prod.snd (q21 (q39 r) (n+7)))
  have gt : 0 < (n+7)%T := by
    by_cases zero : (n+7)%T=0
    · change n∣fib ((n+7)%T)+8 at z
      rw [zero,show fib 0=0 from rfl,Nat.zero_add] at z
      have :=Nat.le_of_dvd (by decide : 0 < 8) z;omega
    · omega
  exact ⟨(n+7)%T,gt,by have :=Nat.mod_lt (n+7) pos;dsimp only [T] at *;omega,z⟩

end A214791TwicePrime

namespace A214791TwicePrime
open A214791PrimePowers (q10 q42 pair)
private theorem q111 (t : Nat) : pair t=((q2 t).2,(q2 t).1+(q2 t).2) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [pair,q2,ih]

theorem q32 {n m P t : Nat} (div : m∣n) (hit : n∣fib t+8)
    (pos : 0 < P) (r : q10 m P=q10 m 0) : ((q10 m (t%P)).1+8)%m=0 := by
  rw [←A214791PrimePowers.q21 m P pos r t,q42,q111,q6]
  simpa only [Nat.mod_add_mod] using Nat.mod_eq_zero_of_dvd (Nat.dvd_trans div hit)

set_option maxRecDepth 12000 in
private theorem q180 : q10 2197 4732=q10 2197 0 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem q170 : ∀ i : Fin 28,
    ((q10 2197 (169*i.val+7)).1+8)%2197≠0 ∧
    ((q10 2197 (169*i.val+162)).1+8)%2197≠0 := by decide +kernel

/-- Neither terminal congruence is q64 for odd multiples of 27 or 2197. -/
theorem q98 {n t : Nat} (odd : n%2=1) (side : t=n+7 ∨ (7 ≤ n ∧ t=n-7))
    (hit : n∣fib t+8) : ¬27∣n ∧ ¬2197∣n := by
  constructor
  · intro d
    have h:=q32 d hit (by decide : 0 < 72) (by decide +kernel)
    have tab : ∀ i : Fin 72, i.val%2=0 → (i.val%9=7 ∨ i.val%9=2) →
        ((q10 27 i.val).1+8)%27≠0 := by decide +kernel
    apply tab ⟨t%72,Nat.mod_lt _ (by decide)⟩ _ _ h
    · change t%72%2=0;rcases side with e|⟨big,e⟩ <;> omega
    · change t%72%9=7 ∨ t%72%9=2;rcases side with e|⟨big,e⟩ <;> omega
  · intro d
    have h:=q32 d hit (by decide : 0 < 4732) q180
    let k:=(t%4732)/169
    have small : k < 28 := by dsimp only [k];omega
    have tab:=q170 ⟨k,small⟩
    rcases side with e|⟨big,e⟩
    · have red : t%4732=169*k+7 := by dsimp only [k];omega
      rw [red] at h;exact tab.1 h
    · have red : t%4732=169*k+162 := by dsimp only [k];omega
      rw [red] at h;exact tab.2 h

end A214791TwicePrime

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

private theorem q156 (n k : Nat) (h : n < k) : q5 n k=0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [q5]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [q5,ih k (by omega),ih (k+1) (by omega)]

private theorem q157 (n : Nat) : q5 n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [q5,ih,q156 n (n+1) (by omega)]

private theorem q158 (n k : Nat) :
    (k+1)*q5 (n+1) (k+1)=(n+1)*q5 n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [q5]
  | succ n ih =>
    cases k with
    | zero =>
      have step:=ih 0
      simp only [q5, Nat.zero_add, Nat.one_mul, Nat.mul_one] at step ⊢
      omega
    | succ k =>
      have left:=ih k
      have right:=ih (k+1)
      have mid : q5 (n+1) (k+1) = q5 n k + q5 n (k+1) := rfl
      rw [show q5 (n+2) (k+2) = q5 (n+1) (k+1)+q5 (n+1) (k+2) from rfl]
      grind only


private theorem q171 (f g : Nat → Nat) (n : Nat) :
    q8 (fun k => f k+g k) n = q8 f n + q8 g n := by
  induction n with
  | zero => simp [q8]
  | succ n ih => simp only [q8,ih];omega

private theorem q148 (f : Nat → Nat) (n : Nat) :
    q8 f (n+1) = f 0 + q8 (fun k => f (k+1)) n := by
  induction n with
  | zero => simp [q8]
  | succ n ih => rw [show q8 f (n+2)=q8 f (n+1)+f (n+1) from rfl,ih,q8];omega


private theorem q159 {p : Nat} (hp : q4 p) (k : Nat) (hk : 0 < k) (lt : k < p) :
    p ∣ q5 p k := by
  have w:=q158 (p-1) (k-1)
  rw [show p-1+1=p by omega,show k-1+1=k by omega] at w
  have h : p∣k*q5 p k := ⟨q5 (p-1) (k-1),w⟩
  rcases hp.2 _ _ h with bad|good
  · have := Nat.le_of_dvd hk bad;omega
  · exact good


private theorem q142 (f : Nat→Nat) (n x : Nat) :
    q8 (fun k=>f k*x) n=q8 f n*x := by
  induction n with
  | zero => simp [q8]
  | succ n ih => simp only [q8,ih,Nat.add_mul]

private def q52 (x n : Nat) := q8 (fun k=>q5 n k*x^k) (n+1)
private theorem q118 (x n : Nat) : q52 x n=(1+x)^n := by
  induction n with
  | zero => simp [q52,q8,q5]
  | succ n ih =>
    let left (k : Nat) := q5 n k*x^k*x
    let right (k : Nat) := q5 n (k+1)*x^(k+1)
    have split (k : Nat) : q5 (n+1) (k+1)*x^(k+1)=left k+right k := by
      simp only [left,right,q5,Nat.pow_succ,Nat.add_mul,Nat.mul_assoc]
    have all : (fun k=>q5 (n+1) (k+1)*x^(k+1))=(fun k=>left k+right k) := funext split
    have last : right n = 0 := by simp [right,q156 n (n+1) (by omega)]
    have middle : q52 x n=1+q8 right n := by
      unfold q52;rw [q148];simp [right,q5]
    have l : q8 left (n+1)=q52 x n*x := q142 (fun k=>q5 n k*x^k) (n+1) x
    change q8 _ (n+2)=_
    rw [q148,all,q171,l,show q8 right (n+1)=q8 right n+right n from rfl,last,Nat.pow_succ,←ih,middle]
    change 1*1+((1+q8 right n)*x+(q8 right n+0))=(1+q8 right n)*(1+x)
    grobner

private theorem q172 (p x : Nat) (pr : q4 p) :
    (1+x)^p%p=(1+x^p)%p := by
  rw [←q118];unfold q52;rw [q8,q157]
  have mid (m : Nat) (lt : m < p) : p∣q8 (fun k=>q5 p (k+1)*x^(k+1)) m := by
    induction m with
    | zero => exact Nat.dvd_zero p
    | succ m ih => exact Nat.dvd_add (ih (by omega)) (Nat.dvd_mul_right_of_dvd (q159 pr (m+1) (by omega) lt) _)
  have pp:=pr.1
  have h:=q148 (fun k=>q5 p k*x^k) (p-1)
  rw [show p-1+1=p by omega] at h
  rw [h];obtain ⟨u,e⟩:=mid (p-1) (by omega)
  rw [e];simp only [q5,Nat.pow_zero,Nat.one_mul]
  rw [Nat.add_right_comm,Nat.add_mul_mod_self_left]

private theorem q126 (p x : Nat) (pr : q4 p) : x^p%p=x%p := by
  induction x with
  | zero => rw [Nat.zero_pow (by have:=pr.1;omega)]
  | succ x ih =>
    rw [Nat.add_comm x 1,q172 p x pr,Nat.add_mod,ih,←Nat.add_mod]

/-- A prime equal to 3 modulo 4 cannot divide a number with a square root of -1. -/
theorem q68 {q R x : Nat} (prime : q4 q) (three : q%4=3)
    (cert : R∣x^(2 : Nat)+1) : ¬q∣R := by
  intro qr
  have qq:=prime.1
  letI : NeZero q:=⟨by omega⟩
  have eq:=q30 (Nat.dvd_trans qr cert)
  rw [natCast_add,natCast_pow] at eq
  have ss : (x:Fin q)^(2 : Nat)= -1 := by grobner
  have fp : (x:Fin q)^q=(x:Fin q) := by
    rw [←natCast_pow];apply Fin.ext;exact q126 q x prime
  have four : (x:Fin q)^(4 : Nat)=1 := by grobner
  have f (k : Nat) : (x:Fin q)^(4*k)=1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [show 4*(k+1)=4*k+4 by omega,Lean.Grind.Semiring.pow_add,ih,four];grobner
  have idx := congrArg (fun e : Nat => (x:Fin q)^e) (show q=4*(q/4)+3 by omega)
  rw [Lean.Grind.Semiring.pow_add,f] at idx
  rw [idx] at fp
  have twox : (2:Fin q)*x=0 := by grobner
  rcases q25 prime _ _ twox with bad|bad
  · have bd:=Nat.le_of_dvd (by decide : 0 < 2) (q14 2 bad);omega
  · have one : (1:Fin q)=0 := by grobner
    have bd:=Nat.le_of_dvd (by decide : 0 < 1) (q14 1 one);omega

theorem q87 {p : Nat} (hp : q4 p) : q13 p := by
  refine ⟨hp.1,?_⟩
  rintro d ⟨k,e⟩
  have pp:=hp.1
  have dp : 0 < d := by by_cases z:d=0 <;> simp_all <;> omega
  have kp : 0 < k := by by_cases z:k=0 <;> simp_all <;> omega
  rcases hp.2 d k (by simpa only [← e] using Nat.dvd_refl p) with x|x
  · have a:=Nat.le_of_dvd dp x
    have b:=Nat.le_of_dvd (show 0 < p by omega) (show d∣p from ⟨k,e⟩)
    exact Or.inr (by omega)
  · have a:=Nat.le_of_dvd kp x
    have b:=Nat.le_of_dvd (show 0 < p by omega) (show k∣p from ⟨d,e.trans (Nat.mul_comm _ _)⟩)
    have same : k=p := by omega
    rw [same] at e
    exact Or.inl (Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (by simpa only [Nat.one_mul] using e.symm : d*p=1*p))

private theorem q112 {q : Nat} [NeZero q] (a b u v : Fin q) : b*(u^(2 : Nat)+u*v-v^(2 : Nat))=u*(a*v+b*u+b*v)-v*(a*u+b*v) := by grobner

theorem q135 {q i j : Nat} [NeZero q] (even : j%2=0) (neg : q1 q (i+j)=(-1,0)) :
    (q1 q i).2=(q1 q j).2 := by
  let a:=(q1 q i).1;let b:=(q1 q i).2
  let u:=(q1 q j).1;let v:=(q1 q j).2
  have det (t : Nat) : (q1 q (2*t)).1^(2 : Nat)+(q1 q (2*t)).1*(q1 q (2*t)).2-(q1 q (2*t)).2^(2 : Nat)=1 := by
    induction t with
    | zero => change (1:Fin q)^(2 : Nat)+1*0-0^(2 : Nat)=1;grobner
    | succ t ih =>
      rw [show 2*(t+1)=2*t+2 by omega,q16 q (2*t) 2,show q1 q 2=(1,1) from rfl]
      dsimp only [mul] at ih ⊢;grobner
  have e:=det (j/2);rw [show 2*(j/2)=j by omega] at e
  change u^(2 : Nat)+u*v-v^(2 : Nat)=1 at e
  rw [q16] at neg
  have f:=congrArg Prod.fst neg;have g:=congrArg Prod.snd neg
  change a*u+b*v= -1 at f
  change a*v+b*u+b*v=0 at g
  change b=v
  calc
    b = b*(u^(2 : Nat)+u*v-v^(2 : Nat)) := by rw [e];grobner
    _ = u*(a*v+b*u+b*v)-v*(a*u+b*v) := q112 a b u v
    _ = v := by rw [g,f];grobner

theorem q41 {p i j : Nat} (le : i ≤ j) : p^i∣p^j := by
  refine ⟨p^(j-i),?_⟩
  have eq : j=i+(j-i) := by omega
  exact (congrArg (fun k : Nat=>p^k) eq).trans (Nat.pow_add p i (j-i))

end A214791TwicePrime

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

private theorem q79 {c q : Nat} [NeZero q] (cp : 7 ≤ c) (odd : c%2=1)
    (qp : 1 < q) (hit : q∣fib (c*q-7)+8) :
    (q1 q q=(0,1) → q∣fib (c-7)+8) ∧ (q1 q q=(1,-1) → q∣fib (c+7)+8) := by
  have hi : 7 ≤ c*q := Nat.le_trans cp (Nat.le_mul_of_pos_right _ (by omega))
  constructor
  · intro split
    have eq : c*q-7=(q-1)*c+(c-7) := by
      have h : q-1+1=q := by omega
      have sub : c*q-7+7=c*q := by omega
      have sub' : c-7+7=c := by omega
      grobner
    exact q11 hit (by rw [eq,q15 (q17 qp split)])
  · intro inert
    have half : q1 q (q+1)=(-1,0) := by
      rw [q16,inert,show q1 q 1=(0,1) from rfl];apply Prod.ext <;> dsimp only [mul] <;> grobner
    apply q11 hit;apply q135 (by omega)
    have idx : c*q-7+(c+7)=2*(q+1)*(c/2)+(q+1) := by
      have cs : 2*(c/2)+1=c := by omega
      have sub : c*q-7+7=c*q := by omega
      grobner
    rw [idx,q15 (q18 inert),half]

private theorem q181 : q1 83 83≠(0,1) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem q160 : q1 1427 1427≠(0,1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem q45 {p q : Nat} (choice : p=3 ∨ p=13) (hq : q4 q)
    (odd : q%2=1) (hit : p^(2 : Nat)*q∣fib (p^(2 : Nat)*q-7)+8) : False := by
  have qp:=hq.1
  letI : NeZero q:=⟨by omega⟩
  have hqhit:=Nat.dvd_trans (Nat.dvd_mul_left q (p^(2 : Nat))) hit
  have opts:=q36 hq
  rcases choice with h|h <;> subst p
  · have mod9:=q32 (Nat.dvd_mul_right 9 q) hit (by decide : 0 < 24) (by decide +kernel)
    change ((A214791PrimePowers.q10 9 ((9*q-7)%24)).1+8)%9=0 at mod9
    rw [show (9*q-7)%24=(9*(q%8)-7)%24 by omega] at mod9
    have tab : ∀ i : Fin 8,i.val%2=1 → ((A214791PrimePowers.q10 9 ((9*i.val-7)%24)).1+8)%9=0 → i.val=1 := by decide +kernel
    have res : q%8=1 := tab ⟨q%8,Nat.mod_lt _ (by decide)⟩ (by change q%8%2=1;omega) mod9
    have cases:=q79 (c:=9) (by decide) (by decide) qp hqhit
    have small : q∣5 ∨ q∣995 ∨ q∣9 := by
      rcases opts with d|s|i
      · exact Or.inl d
      · have z:=cases.1 s;rw [←q6] at z;exact Or.inr (Or.inr z)
      · have z:=cases.2 i;rw [←q6] at z;exact Or.inr (Or.inl z)
    have sel : q∣5 ∨ q∣199 ∨ q∣3 := by
      rcases small with d|d|d
      · exact Or.inl d
      · rcases hq.2 5 199 d with x|x
        · exact Or.inl x
        · exact Or.inr (Or.inl x)
      · rcases hq.2 3 3 d with x|x <;> exact Or.inr (Or.inr x)
    have bound : q ≤ 199 := by rcases sel with d|d|d <;> have :=Nat.le_of_dvd (by decide) d <;> omega
    have tab2 : ∀ i : Fin 200,1 < i.val → i.val%8=1 → ¬(i.val∣5 ∨ i.val∣199 ∨ i.val∣3) := by decide +kernel
    exact tab2 ⟨q,by omega⟩ qp res sel
  · have mod169:=q32 (Nat.dvd_mul_right 169 q) hit (by decide : 0 < 364) (by decide +kernel)
    change ((A214791PrimePowers.q10 169 ((169*q-7)%364)).1+8)%169=0 at mod169
    rw [show (169*q-7)%364=(169*(q%28)-7)%364 by omega] at mod169
    have tab : ∀ i : Fin 28,i.val%2=1 → ((A214791PrimePowers.q10 169 ((169*i.val-7)%364)).1+8)%169=0 → i.val=27 := by decide +kernel
    have res : q%28=27 := tab ⟨q%28,Nat.mod_lt _ (by decide)⟩ (by change q%28%2=1;omega) mod169
    have three : q%4=3 := by omega
    have cases:=q79 (c:=169) (by decide) (by decide) qp hqhit
    rcases opts with five|split|inert
    · have bd:=Nat.le_of_dvd (by decide : 0 < 5) five;omega
    · have z:=cases.1 split;rw [←q6] at z
      rw [show (q2 (169-7)).2+8=64776804192*49555652667603397244917 by decide +kernel] at z
      rcases hq.2 _ _ z with small|large
      · change q∣2^(5 : Nat)*3^(4 : Nat)*83*211*1427 at small
        have primePow (x k : Nat) (d:q∣x^k) : q∣x := by
          induction k with
          | zero => exact False.elim (by have :=Nat.dvd_one.mp d;omega)
          | succ k ih =>
            rw [Nat.pow_succ] at d;rcases hq.2 _ _ d with dx|dx
            · exact ih dx
            · exact dx
        have factors : q∣2 ∨ q∣3 ∨ q∣83 ∨ q∣211 ∨ q∣1427 := by
          rcases hq.2 _ _ small with u|v
          · rcases hq.2 _ _ u with u|v
            · rcases hq.2 _ _ u with u|v
              · rcases hq.2 _ _ u with u|v
                · exact Or.inl (primePow 2 5 u)
                · exact Or.inr (Or.inl (primePow 3 4 v))
              · exact Or.inr (Or.inr (Or.inl v))
            · exact Or.inr (Or.inr (Or.inr (Or.inl v)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr v)))
        have bd : q ≤ 1427 := by rcases factors with d|d|d|d|d <;> have :=Nat.le_of_dvd (by decide) d <;> omega
        have only : ∀ i : Fin 1428, i.val%28=27 → (i.val∣2 ∨ i.val∣3 ∨ i.val∣83 ∨ i.val∣211 ∨ i.val∣1427) → i.val=83 ∨ i.val=1427 := by decide +kernel
        have eq:=only ⟨q,by omega⟩ res factors;change q=83 ∨ q=1427 at eq
        rcases eq with h|h <;> subst q
        · exact q181 split
        · exact q160 split
      · exact q68 (x:=14305491317748295309159) hq three (by decide +kernel) large

    · have z:=cases.2 inert;rw [←q6] at z
      rw [show (q2 (169+7)).2+8=2706074082469569338358691163510069165 by decide +kernel] at z
      exact q68 (x:=1047719875027619403942473736537962137) hq three (by decide +kernel) z

end A214791TwicePrime

namespace A214791PrimePowers
private theorem q80 (n : Nat) (big : 13 ≤ n) (odd : n%2=1) (hit : n ∣ (pair (n-7)).1+8) :
    let z := ((pair (n-7)).2 : Int)
    (n:Int) ∣ (z-5)*(z+13) := by
  let f := ((pair (n-7)).1 : Int)
  let z := ((pair (n-7)).2 : Int)
  have cass := q143 ((n-7)/2)
  rw [show 2*((n-7)/2)=n-7 by omega] at cass
  change z^(2 : Nat) - f*z - f^(2 : Nat) = 1 at cass
  obtain ⟨u,hu⟩ := hit
  have e : f+8 = (n:Int)*u := by
    change ((pair (n-7)).1 : Int) + (8:Nat) = (n:Int)*(u:Int)
    rw [← Int.natCast_add, ← Int.natCast_mul, hu]
  refine ⟨(u:Int)*(z+f-8),?_⟩
  change (z-5)*(z+13) = _
  calc _ = (f+8)*(z+f-8) := by grind
       _ = _ := by rw [e, Int.mul_assoc]

private theorem q90 (p e n : Nat) (nz : (p:Int) ≠ 0)
    (prime : ∀ x y : Int, (p:Int) ∣ x*y → (p:Int) ∣ x ∨ (p:Int) ∣ y)
    (away : ¬ (p:Int) ∣ 18) (divides : p^e ∣ n)
    (big : 13 ≤ n) (odd : n%2=1) (hit : n ∣ (pair (n-7)).1+8) :
    q12 (p^e) (n-1) ∨ q12 (p^e) (2*(n-13)) := by
  let z := ((pair (n-7)).2:Int)
  have iq := Int.ofNat_dvd.mpr divides
  have factors := Int.dvd_trans iq (q80 n big odd hit)
  have ihit := Int.ofNat_dvd.mpr (Nat.dvd_trans divides hit)
  rw [Int.natCast_add] at ihit
  have q36 : (↑(p^e):Int) ∣ z-5 ∨ (↑(p^e):Int) ∣ z+13 := by
    rw [Int.natCast_pow] at factors ⊢
    change (p:Int)^e ∣ (z-5)*(z+13) at factors
    by_cases h : (p:Int) ∣ z-5
    · have h' : ¬ (p:Int) ∣ z+13 := by
        intro hh
        have diff := Int.dvd_sub hh h
        rw [show z+13-(z-5)=18 by omega] at diff
        exact away diff
      rw [Int.mul_comm] at factors
      exact Or.inl (q47 _ _ nz prime h' e _ factors)
    · exact Or.inr (q47 _ _ nz prime h e _ factors)
  have idx : (n-13)+6=n-7 := by omega
  have res:=q84 (p^e) (n-13) (by rw [idx];exact ihit) (by rw [idx];exact q36)
  rwa [show n-13+12=n-1 by omega] at res
theorem q113 (p e n r : Nat) (hp : 1 < p) (divs : ∀ d,d∣p → d=1 ∨ d=p)
    (ne : ¬(p=2 ∨ p=3 ∨ p=13)) (pd : p∣n) (qd : p^e∣n)
    (big : 13 ≤ n) (odd : n%2=1) (hit : n∣(pair (n-7)).1+8) (base : q12 p r) :
    q12 (p^e) r := by
  obtain ⟨_,away,not13⟩:=q63 p hp ne divs
  have prime:=q33 p divs
  rcases q90 p e n (Int.natCast_ne_zero_iff_pos.mpr (by omega)) prime away qd big odd hit with plus|neg
  · apply q53 p e (n-1) r (by omega) prime _ plus base
    intro h
    have d:=Nat.dvd_sub pd (Int.ofNat_dvd.mp h);rw [show n-(n-1)=1 by omega] at d
    have :=Nat.dvd_one.mp d;omega
  · apply q53 p e (2*(n-13)) r (by omega) prime _ neg base
    intro h
    rw [Int.natCast_mul] at h
    rcases prime _ _ h with h2|h13
    · have p2 : p∣2 := Int.ofNat_dvd.mp h2
      have bd:=Nat.le_of_dvd (by decide : 0 < 2) p2;omega
    · have d:=Nat.dvd_sub pd (Int.ofNat_dvd.mp h13)
      rw [show n-(n-13)=13 by omega] at d
      exact not13 d

end A214791PrimePowers

namespace A214791TwicePrime
theorem q57 {n : Nat} (big : 7 ≤ n) (odd : n%2=1) (hit : n∣fib (n-7)+8) : ¬5∣n := by
  intro d
  have z:=q32 d hit (by decide : 0 < 20) (by decide +kernel)
  have cases : (n-7)%20=8 ∨ (n-7)%20=18 := by omega
  rcases cases with r|r <;> rw [r] at z
  · exact (by decide +kernel : ((A214791PrimePowers.q10 5 8).1+8)%5≠0) z
  · exact (by decide +kernel : ((A214791PrimePowers.q10 5 18).1+8)%5≠0) z

theorem q23 {p n : Nat} (pr : q13 p) (away : p≠3 ∧ p≠13)
    (start : 8 ≤ n) (odd : n%2=1) (square : p^(2 : Nat)∣n) (hit : n∣fib (n-7)+8) :
    ∃ i,0 < i ∧ i < n-7 ∧ n∣fib i+8 := by
  have nz : 0 < n := by omega
  have p2 : p∣p^(2 : Nat) := ⟨p,by rw [Nat.pow_succ,Nat.pow_one]⟩
  have pd:=Nat.dvd_trans p2 square
  have no2 : ¬2∣n := by omega
  have oddp : ¬2∣p := fun d=>no2 (Nat.dvd_trans d pd)
  have large : 4 < p := by have:=pr.1;omega
  have nf:=q57 (by omega) odd hit
  have p5 : p≠5 := fun e=>nf (e ▸ pd)
  have six : 6 ≤ p := by omega
  have mr:=Nat.le_of_dvd nz square
  have ge:=Nat.mul_le_mul six six
  rw [Nat.pow_succ,Nat.pow_one] at mr
  have big13 : 13 ≤ n := by omega
  obtain ⟨e,m,eq,nd⟩:=peel pr.1 n nz
  have e2 : 2 ≤ e := by
    cases e with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq;exact False.elim (nd (eq ▸ pd))
    | succ e =>
      cases e with
      | zero =>
        rw [Nat.pow_one] at eq
        rw [eq,show p^(2 : Nat)=p*p by rw [Nat.pow_succ,Nat.pow_one]] at square
        exact False.elim (nd (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p) square))
      | succ e => omega
  have md : m∣n := ⟨p^e,eq.trans (Nat.mul_comm _ _)⟩
  have qd : p^e∣n := ⟨m,eq⟩
  have pm : 0 < m := by by_cases z:m=0 <;> simp_all <;> omega
  obtain ⟨u,pu,bu,ru⟩:=q75 pr oddp
  obtain ⟨v,pv,bv,rv⟩:=q102 m pm (fun d=>no2 (Nat.dvd_trans d md))
  have hit' : n∣(A214791PrimePowers.pair (n-7)).1+8 := by simpa only [q59,q6] using hit
  have kept:=A214791PrimePowers.q113 p e n (4*u) pr.1 pr.2 (by omega) pd qd big13 odd hit' (q78 ru)
  have lift:=q67 (by omega) kept
  have a:=q7 lift v
  have b:=q7 rv u
  rw [Nat.mul_assoc] at a
  rw [show 4*v*u=4*(u*v) by grobner] at b
  have r : q3 n (4*(u*v)) := eq ▸ q19 ((q20 pr nd).pow_left e) a b
  have pbound : 4*p+8 ≤ p^e := by
    have lhs:=Nat.mul_le_mul_right p six
    have rhs:=Nat.pow_le_pow_right (n:=p) (by omega) e2
    rw [Nat.pow_succ p 1,Nat.pow_one] at rhs;omega
  have b1:=Nat.mul_le_mul (Nat.mul_le_mul_left 4 bu) bv
  have b2:=Nat.mul_le_mul_right m pbound
  have me : (4*p+8)*m=4*p*m+8*m := by grobner
  have order : 4*(u*v) < n-7 := by rw [←Nat.mul_assoc,eq];omega
  have big : 8 < n := by omega
  letI : NeZero n := ⟨by omega⟩
  let T:=4*(u*v)
  have pos : 0 < T := Nat.mul_pos (by decide) (Nat.mul_pos pu pv)
  have z:=q11 hit (congrArg Prod.snd (q21 (q39 r) (n-7)))
  have gt : 0 < (n-7)%T := by
    by_cases zero : (n-7)%T=0
    · change n∣fib ((n-7)%T)+8 at z
      rw [zero,show fib 0=0 from rfl,Nat.zero_add] at z
      have :=Nat.le_of_dvd (by decide : 0 < 8) z;omega
    · omega
  exact ⟨(n-7)%T,gt,Nat.lt_trans (Nat.mod_lt _ pos) order,z⟩

end A214791TwicePrime

namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

private def q27 {q : Nat} (z : Fin q × Fin q) := (-z.1,-z.2)

private theorem q106 {q n : Nat} [NeZero q] (pr : q4 q) (big : 7 ≤ n)
    (odd : n%2=1) (hit : q∣fib (n-7)+8) :
    q1 q n=q1 q 1 ∨ q1 q n=q27 (q1 q 13) := by
  let t:=n-7;let a:=(q1 q t).1;let b:=(q1 q t).2
  have ev : t%2=0 := by dsimp only [t];omega
  have det:=q134 q (t/2);rw [show 2*(t/2)=t by omega] at det
  change a^(2 : Nat)+a*b-b^(2 : Nat)=1 at det
  have z:=q30 hit;rw [natCast_add,←q6] at z
  change b+8=0 at z
  have hb : b= -8 := by grobner
  have poly : (a-13)*(a+5)=0 := by grobner
  have idx : n=t+7 := by dsimp only [t];omega
  rw [idx,q16,show q1 q 7=(8,13) from rfl,show q1 q 1=(0,1) from rfl,
    show q1 q 13=(144,233) from rfl]
  change (a*8+b*13,a*13+b*8+b*13)=(0,1) ∨ (a*8+b*13,a*13+b*8+b*13)=(-144,-233)
  rcases q25 pr _ _ poly with pos|neg
  · have ha : a=13 := by grobner
    rw [ha,hb];left;apply Prod.ext <;> dsimp <;> grobner
  · have ha : a= -5 := by grobner
    rw [ha,hb];right;apply Prod.ext <;> dsimp <;> grobner

private theorem q114 {q : Nat} [NeZero q] (r : q1 q q=(1,-1)) :
    q1 q (q+1)=(-1,0) := by
  rw [q16,r,show q1 q 1=(0,1) from rfl]
  apply Prod.ext <;> dsimp only [mul] <;> grobner

private theorem q99 {p q : Nat} [NeZero q] (lt : p < q) (lo : 11 < q)
    (ro : p%2=1) (qi : q1 q q=(1,-1))
    (choice : q1 q (p*q)=q1 q 1 ∨ q1 q (p*q)=q27 (q1 q 13)) :
    ∃ S,0 < S ∧ S < 2*(q+1) ∧ q1 q S=(1,0) := by
  have idx : p*q+p=2*(q+1)*(p/2)+(q+1) := by
    have pp : 2*(p/2)+1=p := by omega
    grobner
  have mix:=q16 q (p*q) p
  rw [idx,q15 (q18 qi),q114 qi] at mix
  rcases choice with h|h
  · rw [h,←q16] at mix
    refine ⟨q-p,by omega,by omega,?_⟩
    apply q86 q (p+1) (q-p) 0
    rw [show (p+1)+(q-p)=q+1 by omega,Nat.add_zero,q114 qi,←Nat.add_comm 1 p]
    exact mix
  · rw [h] at mix
    refine ⟨13+p,by omega,by omega,?_⟩
    rw [q16]
    have f:=congrArg Prod.fst mix;have g:=congrArg Prod.snd mix
    apply Prod.ext <;> dsimp only [mul,q27] at f g ⊢ <;> grobner

private theorem q149 {q p t : Nat} [NeZero q] (rel : q1 q p=q27 (q1 q t)) (j : Nat) :
    q1 q (p*(2*j+1))=q27 (q1 q (t*(2*j+1))) := by
  have double : q1 q (2*p)=q1 q (2*t) := by
    rw [show 2*p=p+p by omega,show 2*t=t+t by omega,q16 q p p,q16 q t t,rel]
    apply Prod.ext <;> dsimp only [mul,q27] <;> grobner
  induction j with
  | zero => simpa using rel
  | succ j ih =>
    rw [show p*(2*(j+1)+1)=p*(2*j+1)+2*p by grobner,
      show t*(2*(j+1)+1)=t*(2*j+1)+2*t by grobner,q16 q (p*(2*j+1)) (2*p),
      q16 q (t*(2*j+1)) (2*t),ih,double]
    apply Prod.ext <;> dsimp only [mul,q27] <;> grobner

private theorem q127 {p q : Nat} [NeZero q] (oddp : p%2=1) (oddq : q%2=1) (qq : 2 < q)
    (qs : q1 q q=(0,1)) (rel : q1 q p=q27 (q1 q 13)) : (q-1)%4=0 := by
  let h:=(q-1)/2
  have full : 2*h=q-1 := by dsimp only [h];omega
  have periodq:=q17 (by omega) qs
  by_cases ev : h%2=0
  · omega
  have ho : h=2*(h/2)+1 := by omega
  have c:=q149 rel (h/2)
  rw [←ho] at c
  have reduce (a : Nat) (oa : a%2=1) : q1 q (a*h)=q1 q h := by
    have s : (q-1)*(a/2)+h=a*h := by
      have e : 2*(a/2)+1=a := by omega
      grobner
    rw [←s];exact q15 periodq _ _
  rw [reduce p oddp,reduce 13 (by decide)] at c
  have sq:=q16 q h h
  rw [show h+h=q-1 by omega,periodq] at sq
  have rel2 : mul (q1 q h) (q1 q h)=q27 (mul (q1 q h) (q1 q h)) := by
    calc
      mul (q1 q h) (q1 q h) = mul (q27 (q1 q h)) (q1 q h) := congrArg (fun z=>mul z (q1 q h)) c
      _ = q27 (mul (q1 q h) (q1 q h)) := by apply Prod.ext <;> dsimp only [mul,q27] <;> grobner
  rw [←sq] at rel2
  have x:=congrArg Prod.fst rel2;change (1:Fin q)= -1 at x
  have two : (2:Fin q)=0 := by grobner
  have b:=Nat.le_of_dvd (by decide : 0 < 2) (q14 (p:=q) 2 two)
  omega

private theorem q71 {p q S B : Nat} [NeZero p] [NeZero q] (big : 55 < p*q)
    (pp : 2 < p) (qq : 2 < q) (qo : q%2=1) (cp : p.Coprime q)
    (bp : 0 < B) (be : B%2=0) (boundB : B ≤ p+1) (pr : q3 p (2*B)) (qr : q1 q q=(1,-1))
    (sp : 0 < S) (short : S < 2*(q+1)) (sr : q1 q S=(1,0))
    (hit : p*q∣fib (p*q-7)+8) : ∃ i,0 < i ∧ i < p*q-7 ∧ p*q∣fib i+8 := by
  obtain ⟨d,dp,dr,minimal⟩:=q179 S sp sr
  have ds:=minimal S sp sr
  obtain ⟨k,eq⟩:=q141 dp dr minimal (q18 qr)
  have half : q1 q (q+1)=(-1,0) := by
    rw [q16,qr,show q1 q 1=(0,1) from rfl]
    apply Prod.ext <;> dsimp [mul] <;> grobner
  have nodiv : ¬ d∣q+1 := by
    rintro ⟨l,hl⟩
    have pos := q15 dr l 0
    rw [Nat.add_zero,← hl,half] at pos
    have imposs := congrArg Prod.fst pos
    change -(1:Fin q)=1 at imposs
    have z : (2:Fin q)=0 := by grobner
    have b:=Nat.le_of_dvd (by decide : 0 < 2) (q14 2 z)
    omega
  have ko : k%2=1 := by
    by_cases ev:k%2=0
    · have ks : k=2*(k/2) := by omega
      apply False.elim;apply nodiv;refine ⟨k/2,?_⟩
      have doubled : 2*(q+1)=2*(d*(k/2)) := by rw [eq,ks];grobner
      omega
    · omega
  have kbig : 3 ≤ k := by
    by_cases one:k=1
    · rw [one,Nat.mul_one] at eq;omega
    · omega
  have mod4 : d%4=0 := by
    have j : (2*(q+1))%4=0 := by omega
    rw [eq,Nat.mul_mod] at j
    have ko' : k%4%2=1 := by omega
    have tab : ∀ i j : Fin 4, j.val%2=1 → (i.val*j.val)%4=0 → i.val=0 := by decide +kernel
    exact tab ⟨d%4,Nat.mod_lt _ (by decide)⟩ ⟨k%4,Nat.mod_lt _ (by decide)⟩ ko' j
  let P := (B/2)*d
  have rp : q3 p P := by
    have pe : B=2*(B/2) := by omega
    have de : d=4*(d/4) := by omega
    have e : P=2*B*(d/4) := by dsimp only [P];grobner
    rw [e];exact q7 pr _
  have rq : q3 q P := by
    dsimp only [P];rw [Nat.mul_comm];exact q7 (q9 (by omega) dr) _
  have triple : 3*d ≤ 2*(q+1) := by
    rw [eq,Nat.mul_comm d k];exact Nat.mul_le_mul_right _ kbig
  have bound:=Nat.mul_le_mul_left (B/2) triple
  have pe : 2*(B/2)=B := by omega
  have b : 3*P ≤ B*(q+1) := by
    dsimp only [P];conv => rhs;rw [←pe]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bound
  have fullbound := Nat.le_trans b (Nat.mul_le_mul_right (q+1) boundB)
  have pq:=Nat.mul_le_mul_left p (show 3 ≤ q by omega)
  have qq':=Nat.mul_le_mul_right q (show 3 ≤ p by omega)
  have exp : (p+1)*(q+1)=p*q+p+q+1 := by grobner
  exact q128 (by omega) (Nat.mul_pos (by omega) dp) (by omega) (q19 cp rp rq) hit

/-- No q22 of two different odd primes first hits −8 at index pq−7. -/
theorem q43 {p q : Nat} (lt : p < q) (hp : q13 p) (hq : q13 q)
    (po : p%2=1) (qo : q%2=1) (hit : p*q∣fib (p*q-7)+8) :
    ∃ i,0 < i ∧ i < p*q-7 ∧ p*q∣fib i+8 := by
  have pp:=hp.1;have qq:=hq.1
  letI : NeZero p:=⟨by omega⟩;letI : NeZero q:=⟨by omega⟩
  have cop:=q20 hp (show ¬p∣q from fun d=>by rcases hq.2 p d with e|e <;> omega)
  have bd:=Nat.mul_le_mul (show 3 ≤ p by omega) (show 3 ≤ q by omega)
  have odd : (p*q)%2=1 := by rw [Nat.mul_mod,po,qo]
  have nf:=q57 (by omega) odd hit
  have five (u : Nat) (pr : q13 u) (d:u∣p*q) : ¬u∣5 := by
    intro fd;have bound:=Nat.le_of_dvd (by decide : 0 < 5) fd
    have tab : ∀ i : Fin 6,1 < i.val → i.val∣5 → i.val=5 := by decide +kernel
    exact nf ((tab ⟨u,by omega⟩ pr.1 fd) ▸ d)
  have dp:=Nat.dvd_mul_right p q;have dq:=Nat.dvd_mul_left q p
  by_cases small:p*q ≤ 55
  · have tab : ∀ n : Fin 56, ∀ i j : Fin 19,2 < i.val → i.val < j.val → i.val%2=1 → j.val%2=1 →
        n.val=i.val*j.val → n.val∣(q2 (n.val-7)).2+8 →
        ∃ k : Fin 50,0 < k.val ∧ k.val < n.val-7 ∧ n.val∣(q2 k.val).2+8 := by decide +kernel
    have qbound:=Nat.mul_le_mul_right q (show 3 ≤ p by omega)
    obtain ⟨k,pk,bk,dk⟩:=tab ⟨p*q,by omega⟩ ⟨p,by omega⟩ ⟨q,by omega⟩ (show 2 < p by omega)
      lt po qo rfl (by simpa only [q6] using hit)
    exact ⟨k.val,pk,bk,by simpa only [q6] using dk⟩
  have big : 55 < p*q := by omega
  have phases:=q106 (q33 hq) (by omega) odd (Nat.dvd_trans dq hit)
  have qlo : 11 < q := by
    by_cases smallq:q ≤ 11
    · have tab : ∀ i j : Fin 12, i.val < j.val → i.val%2=1 → j.val%2=1 →
          i.val*j.val > 55 → i.val*j.val∣(q2 (i.val*j.val-7)).2+8 → False := by decide +kernel
      exact False.elim (tab ⟨p,by omega⟩ ⟨q,by omega⟩ lt po qo big (by simpa only [q6] using hit))
    · omega
  rcases q36 (q33 hq) with div|qs|qi
  · exact False.elim (five q hq dq div)
  · have z : q1 q (p*q)=q1 q p := by
      have idx : p*q=(q-1)*p+p := by
        have h : q-1+1=q := by omega
        grobner
      rw [idx,q15 (q17 qq qs)]
    rw [z] at phases
    rcases q36 (q33 hp) with div|ps|pi
    · exact False.elim (five p hp dp div)
    · let T:=(p-1)*(q-1)
      have a : q3 p T := q7 (q9 pp (q17 pp ps)) _
      have b : q3 q T := by dsimp only [T];rw [Nat.mul_comm];exact q7 (q9 qq (q17 qq qs)) _
      have pe:p-1+1=p := by omega
      have qe:q-1+1=q := by omega
      have e : T+p+q=p*q+1 := by dsimp only [T];grobner
      exact q128 (by omega) (Nat.mul_pos (by omega) (by omega)) (by change T < p*q-7;omega) (q19 cop a b) hit
    · rcases phases with one|neg
      · have r : q1 q (p-1)=(1,0) := by
          apply q86 q 1 (p-1) 0
          rw [show 1+(p-1)=p by omega];exact one
        let T:=(p+1)*(p-1)
        have ev : p-1=2*((p-1)/2) := by omega
        have a : q3 p T := by
          rw [show T=2*(p+1)*((p-1)/2) by dsimp only [T];grobner]
          exact q7 (q9 pp (q18 pi)) _
        have b : q3 q T := by dsimp only [T];rw [Nat.mul_comm];exact q7 (q9 qq r) _
        have minq : p+2 ≤ q := by omega
        have lo :=Nat.mul_le_mul_left p minq
        have e : T+1=p*p := by
          dsimp only [T]
          have pe : p-1+1=p := by omega
          grobner
        have exp : p*(p+2)=p*p+2*p := by grobner
        have lr : T < p*q-7 := by
          by_cases sm:p=3
          · rw [sm] at e;omega
          · omega
        exact q128 (by omega) (Nat.mul_pos (by omega) (by omega)) lr (q19 cop a b) hit
      · have div4:=q127 po qo (by omega) qs neg
        let v:=(q-1)/4
        have ve : 4*v=q-1 := by dsimp only [v];omega
        let T:=2*(p+1)*v
        have a : q3 p T := q7 (q9 pp (q18 pi)) v
        have b : q3 q T := by
          have pe : p+1=2*((p+1)/2) := by omega
          rw [show T=(q-1)*((p+1)/2) by dsimp only [T];grobner]
          exact q7 (q9 qq (q17 qq qs)) _
        have qe:q-1+1=q := by omega
        have exp : 2*T+p+1=p*q+q := by dsimp only [T];grobner
        have lo:=Nat.mul_le_mul_right q (show 3 ≤ p by omega)
        exact q128 (by omega) (Nat.mul_pos (by omega) (by omega)) (by change T < p*q-7;omega) (q19 cop a b) hit
  · obtain ⟨S,sp,sh,sr⟩:=q99 lt qlo po qi phases
    rcases q36 (q33 hp) with div|ps|pi
    · exact False.elim (five p hp dp div)
    · have ret : q3 p (2*(p-1)) := by
        rw [Nat.mul_comm 2 (p-1)]
        exact q7 (q9 pp (q17 pp ps)) 2
      exact q71 big (by omega) (by omega) qo cop (B:=p-1) (by omega) (by omega) (by omega)
        ret qi sp sh sr hit
    · exact q71 big (by omega) (by omega) qo cop (B:=p+1) (by omega) (by omega) (by omega)
        (q9 pp (q18 pi)) qi sp sh sr hit
end A214791TwicePrime

namespace A214791TwicePrime

theorem q72 (n : Nat) (start : 8 ≤ n) (odd : n%2=1) (f : q40 n (n-7)) :
    ∀ p, q13 p → ¬p^(3 : Nat)∣n := by
  intro p pr d
  have obs:=q98 odd (Or.inr ⟨by omega,rfl⟩) f.2.1
  by_cases h:p=3
  · subst p;exact obs.1 d
  by_cases k:p=13
  · subst p;exact obs.2 d
  obtain ⟨i,pos,lt,hit⟩:=q23 pr ⟨h,k⟩ start odd
    (Nat.dvd_trans (q41 (i:=2) (j:=3) (by decide)) d) f.2.1
  exact f.2.2 i pos lt hit

private theorem q49 (p e : Nat) (pr : q13 p) (start : 8 ≤ p^e) (odd : p^e%2=1)
    (f : q40 (p^e) (p^e-7)) : q13 (p^e) := by
  have c:=q72 _ start odd f p pr
  by_cases high:3 ≤ e
  · exact False.elim (c (q41 high))
  have cases : e=0 ∨ e=1 ∨ e=2 := by omega
  rcases cases with e|e|e <;> subst e
  · simp only [Nat.pow_zero] at start;omega
  · simpa using pr
  · by_cases three:p=3
    · subst p;exact False.elim (f.2.2 1 (by decide) (by decide) (by decide))
    by_cases thirt:p=13
    · subst p;exact False.elim ((by rw [←q6];decide +kernel : ¬13^(2 : Nat)∣fib (13^(2 : Nat)-7)+8) f.2.1)
    obtain ⟨i,pos,lt,hit⟩:=q23 pr ⟨three,thirt⟩ start odd (Nat.dvd_refl _) f.2.1
    exact False.elim (f.2.2 i pos lt hit)

set_option maxRecDepth 10000 in
/-- On the odd branch the first positive Fibonacci hit at n−7 forces n to be prime. -/
theorem q60 (n : Nat) (start : 8 ≤ n) (odd : n%2=1) (first : q40 n (n-7)) : q13 n := by
  obtain ⟨a,p,q,b,c,hp,hq,eq⟩:=q89 n odd (Or.inr first)
  have notfive:=q57 (by omega) odd first.2.1
  cases a with
  | succ a =>
    exact False.elim (notfive (Nat.dvd_trans (show 5∣5^(a+1) from ⟨5^a,by rw [Nat.pow_succ,Nat.mul_comm]⟩)
      (show 5^(a+1)∣n from ⟨p^b*q^c,eq⟩)))
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at eq
    have primes := q87 hp
    have primeq := q87 hq
    by_cases same : p=q
    · subst q;rw [←Nat.pow_add] at eq;subst n;exact q49 p _ primes start odd first
    cases b with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul] at eq
      subst n;exact q49 q _ primeq start odd first
    | succ b =>
      cases c with
      | zero =>
        simp only [Nat.pow_zero,Nat.mul_one] at eq
        subst n;exact q49 p _ primes start odd first
      | succ c =>
        have pb : p^(b+1)∣n := ⟨q^(c+1),eq⟩
        have qc : q^(c+1)∣n := ⟨p^(b+1),eq.trans (Nat.mul_comm _ _)⟩
        have pp : p∣n := Nat.dvd_trans (by simpa using q41 (p:=p) (i:=1) (j:=b+1) (by omega)) pb
        have qq : q∣n := Nat.dvd_trans (by simpa using q41 (p:=q) (i:=1) (j:=c+1) (by omega)) qc
        have oddbase (x : Nat) (d : x∣n) : x%2=1 := by
          by_cases ev:x%2=0
          · have bad:=Nat.dvd_trans (Nat.dvd_of_mod_eq_zero ev) d;omega
          · omega
        have po:=oddbase p pp;have qo:=oddbase q qq
        have cubes:=q72 n start odd first
        have small (r j : Nat) (pr : q13 r) (d : r^(j+1)∣n) : j=0 ∨ j=1 := by
          by_cases big : 3 ≤ j+1
          · exact False.elim (cubes r pr (Nat.dvd_trans (q41 big) d))
          · omega
        have exception (r : Nat) (pr : q13 r) (d : r^(2 : Nat)∣n) : r=3 ∨ r=13 := by
          by_cases three:r=3
          · exact Or.inl three
          by_cases thirteen:r=13
          · exact Or.inr thirteen
          obtain ⟨i,pos,lt,h⟩:=q23 pr ⟨three,thirteen⟩ start odd d first.2.1
          exact False.elim (first.2.2 i pos lt h)
        rcases small p b primes pb with u|u <;> rcases small q c primeq qc with v|v <;> subst b <;> subst c
        · have finaleq : n=p*q := by simpa using eq
          clear eq;subst n
          by_cases lt : p < q
          · obtain ⟨i,pos,l,h⟩:=q43 lt primes primeq po qo first.2.1
            exact False.elim (first.2.2 i pos l h)
          · rw [Nat.mul_comm p q] at first
            obtain ⟨i,pos,l,h⟩:=q43 (p:=q) (q:=p) (by omega) primeq primes qo po first.2.1
            exact False.elim (first.2.2 i pos l h)
        · have finaleq : n=q^(2 : Nat)*p := by simpa using eq.trans (Nat.mul_comm _ _)
          clear eq;subst n
          exact False.elim (q45 (exception q primeq qc) hp po first.2.1)
        · have finaleq : n=p^(2 : Nat)*q := by simpa using eq
          clear eq;subst n
          exact False.elim (q45 (exception p primes pb) hq qo first.2.1)
        · have x:=exception p primes pb;have y:=exception q primeq qc
          rcases x with x|x <;> rcases y with y|y <;> subst p <;> subst q
          · exact False.elim (same rfl)
          · subst n;exact False.elim ((by rw [←q6];decide +kernel : ¬3^(2 : Nat)*13^(2 : Nat)∣fib (3^(2 : Nat)*13^(2 : Nat)-7)+8) first.2.1)
          · subst n;exact False.elim ((by rw [←q6];decide +kernel : ¬13^(2 : Nat)*3^(2 : Nat)∣fib (13^(2 : Nat)*3^(2 : Nat)-7)+8) first.2.1)
          · exact False.elim (same rfl)

end A214791TwicePrime

private theorem q24 (n : Nat) : A214791TwicePrime.fib n=Nat.fib n := by
  match n with
  | 0 => exact Nat.fib_zero.symm
  | 1 => exact Nat.fib_one.symm
  | k+2 =>
    change A214791TwicePrime.fib k+A214791TwicePrime.fib (k+1)=Nat.fib (k+2)
    rw [q24 k,q24 (k+1)]
    exact Nat.fib_add_two.symm


private theorem q119 (n k : Nat)
    (least : IsLeast (fun j : Nat => 2 ≤ j ∧ n∣Nat.fib (j-1)+8) k) :
    2 ≤ k ∧ A214791TwicePrime.q40 n (k-1) := by
  obtain ⟨⟨lo,hit⟩,minimal⟩:=least
  refine ⟨lo,by omega,by simpa only [q24] using hit,?_⟩
  intro i pos lt hi
  have mem : 2 ≤ i+1 ∧ n∣Nat.fib (i+1-1)+8 := by
    refine ⟨by omega,?_⟩
    simpa only [Nat.add_sub_cancel,q24] using hi
  have bd:=minimal mem
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a214790.main := by
  intro n pos
  constructor
  · rintro ⟨member,nonprime⟩
    obtain ⟨lo,first⟩:=q119 n (n-6) member
    rw [show n-6-1=n-7 by omega] at first
    by_cases even:n%2=0
    · exact (A214791TwicePrime.q77 n (by omega) even).mp first
    · exact False.elim (nonprime (Nat.prime_def.mpr (A214791TwicePrime.q60 n (by omega) (by omega) first)))
  · rintro rfl
    have first:=(A214791TwicePrime.q77 10 (by decide) (by decide)).mpr rfl
    constructor
    · refine ⟨⟨by decide,?_⟩,?_⟩
      · change 10∣Nat.fib 3+8
        exact (q24 3) ▸ first.2.1
      · intro k member
        obtain ⟨lo,hit⟩:=member
        by_cases lt : k < 4
        · exact False.elim (first.2.2 (k-1) (by omega) (by omega) (by simpa only [q24] using hit))
        · omega
    · intro h
      have bad:=(Nat.prime_def.mp h).2 2 (by decide)
      omega
