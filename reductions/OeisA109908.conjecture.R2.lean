import FormalConjectures.OEIS.«109908»

-- Reduction OeisA109908.conjecture.R2 of Conjectures associated with A109908
-- Credit: @vovakirdan
/-!
## Cubic sieve, affine obstructions and a sharp candidate for a mean bound

For m = k(n-k)-1 keep the indices with m < minFac(m)^3.
They give only primes and products of two primes. H1 asks that some
index survive. H2 bounds the average number of prime factors with
multiplicity by 7/4, after clearing denominators. This would give at
least one prime in every four survivors. The constant cannot be lowered
uniformly, as shown by n=40. H1 and H2 are open. H2 could be stronger
than needed.

The unconditional theorem avoid_bands rules out finding even a sieve
survivor by testing bounded neighborhoods of any fixed finite list
of rational slopes. In every arithmetic progression this obstruction
occurs on a subprogression, and infinitely many of its members
nevertheless have a prescribed first survivor which is prime.
The prescription argument builds on AItoBit, formal-conjectures
PR 10265. The new avoidance argument treats all affine lines at once
and makes even the cubic sieve fail on them.
-/
namespace OMA.R_OeisA109908_conjecture_R2

open Finset OeisA109908

private lemma product_floor {n k : ℕ} (a : 1 ≤ k) (b : k < n) :
    n-1 ≤ k*(n-k) := by
  have eq : k*(n-k) = (k-1+1)*(n-k-1+1) := by
    rw [Nat.sub_add_cancel a,Nat.sub_add_cancel (by omega : 1 ≤ n-k)]
  rw [eq,add_mul,mul_add,one_mul,mul_one]
  omega

/-- Propagate a fixed divisor along an affine line until its cube
is small relative to the value. -/
private theorem block {m n j k a b c d : ℕ} (big : 3 < m) (hb : 0 < b)
    (hj : 1 ≤ j) (jm : j < m) (jk : b*j+c = a*m+d)
    (pj : 1 < j*(m-j)-1)
    (higher : m+(j*(m-j)-1)^3 ≤ n) (step : m ≡ n [MOD b*(j*(m-j)-1)])
    (hk : 1 ≤ k) (kn : k < n) (ke : b*k+c = a*n+d) :
    (k*(n-k)-1).minFac ^ 3 ≤ k*(n-k)-1 := by
  let p := j*(m-j)-1
  have mn : m ≤ n := by omega
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' mn).mp step
  have ne : n = m + b*p*u := by change n-m = b*p*u at hu; omega
  have eq : k = j + p*(a*u) := by
    apply Nat.eq_of_mul_eq_mul_left hb
    apply Nat.add_right_cancel (m := c)
    calc b*k+c = a*(m+b*p*u)+d := by rw [ke,← ne]
         _ = a*m+d+b*(p*(a*u)) := by ring
         _ = b*(j+p*(a*u))+c := by rw [← jk]; ring
  have hstep : m ≡ n [MOD p] := step.of_dvd (dvd_mul_left _ _)
  have he : j ≡ k [MOD p] := by
    rw [eq, Nat.modEq_iff_dvd' (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _
  have sub := Nat.ModEq.sub jm.le kn.le hstep he
  have lt1 : 1 ≤ j*(m-j) := Nat.mul_pos hj (by omega)
  have lt2 : 1 ≤ k*(n-k) := Nat.mul_pos hk (by omega)
  have div : p ∣ k*(n-k)-1 :=
    ((Nat.ModEq.sub_right lt1 lt2 (he.mul sub)).dvd_iff dvd_rfl).mp dvd_rfl
  change 1 < p at pj
  have h' := product_floor hk kn
  have le : (k*(n-k)-1).minFac ≤ p := Nat.minFac_le_of_dvd pj div
  exact (Nat.pow_le_pow_left le 3).trans (by unfold p; omega)

/-- Every arithmetic progression has a subprogression on which all
cube-root sieve survivors simultaneously miss a given finite family of affine
lines, including rational slopes. -/
theorem avoid_lines (F : Finset (ℕ × ℕ × ℕ × ℕ)) (r q : ℕ) (hq : 0 < q) :
    ∃ s M T : ℕ, 0 < M ∧ 4 ≤ T ∧ ∀ n : ℕ, T ≤ n → s ≡ n [MOD M] →
      r ≡ n [MOD q] ∧ ∀ k : ℕ, 1 ≤ k → k < n → k*(n-k)-1 < (k*(n-k)-1).minFac^3 →
        ∀ z ∈ F, 0 < z.2.1 → z.2.1*k+z.2.2.1 ≠ z.1*n+z.2.2.2 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨r,q,4,hq,le_rfl,fun _ _ h => ⟨h,by simp⟩⟩
  | @insert z F _ ih =>
    obtain ⟨s,M,T,pos,large,ok⟩ := ih
    rcases z with ⟨a,b,c,d⟩
    by_cases hit : ∃ m j : ℕ, T ≤ m ∧ s ≡ m [MOD M] ∧ 1 ≤ j ∧ j < m ∧
        j*(m-j)-1 < (j*(m-j)-1).minFac^3 ∧ 0 < b ∧ b*j+c = a*m+d
    · obtain ⟨m,j,mt,ms,hj,jm,pj,hb,eq⟩ := hit
      let p := j*(m-j)-1
      have gt : 1 < p := by have := product_floor hj jm; unfold p; omega
      refine ⟨m,M*(b*p),m+p^3,Nat.mul_pos pos (Nat.mul_pos hb (by omega)),by omega,?_⟩
      intro n hn step
      obtain ⟨first,other⟩ := ok n (by omega) (ms.trans (step.of_dvd (dvd_mul_right _ _)))
      refine ⟨first,?_⟩
      intro k hk kn pk z mem hz
      rcases mem_insert.mp mem with rfl|prior
      · intro ke
        exact pk.not_ge (block (by omega) hb hj jm eq gt hn (step.of_dvd (dvd_mul_left _ _)) hk kn ke)
      exact other k hk kn pk z prior hz
    · refine ⟨s,M,T,pos,large,?_⟩
      intro n hn step
      obtain ⟨first,other⟩ := ok n hn step
      refine ⟨first,?_⟩
      intro k hk kn pk z mem hz
      rcases mem_insert.mp mem with rfl|prior
      · intro ke
        exact hit ⟨n,k,hn,step,hk,kn,pk,hz,ke⟩
      exact other k hk kn pk z prior hz

private theorem witness {n k : ℕ} (a : 1 ≤ k) (b : 2*k ≤ n)
    (p : (k*(n-k)-1).Prime) : 0 < OeisA109908.a n := by
  apply Finset.lt_sup_iff.mpr
  exact ⟨_,mem_filter.mpr ⟨mem_image.mpr ⟨k,mem_Icc.mpr ⟨a,by omega⟩,rfl⟩,p⟩,p.pos⟩

/-- A Dirichlet tail in a given progression with a prescribed first hit.
This uses the factorial construction of AItoBit in formal-conjectures
PR 10265. The proof here uses block on the constant test lines. -/
private theorem prescribed (r M : ℕ) (hr : 4 ≤ r) (hm : 0 < M) :
    Set.Infinite {n : ℕ | r ≤ n ∧ r ≡ n [MOD M] ∧ 0 < a n ∧ 2*r ≤ n ∧
      (r*(n-r)-1).Prime ∧ ∀ j, 1 ≤ j → j < r → (j*(n-j)-1).minFac^3 ≤ j*(n-j)-1} := by
  let Q := M*(r^2).factorial
  have qp : 0 < Q := Nat.mul_pos hm (Nat.factorial_pos _)
  have size : 1 ≤ r*Q := Nat.mul_pos (by omega) qp
  have cop : (r*Q-1).Coprime (r*Q) :=
    (Nat.coprime_self_sub_left size).mpr (Nat.coprime_one_left _)
  rw [Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨p,hp,prime,mode⟩ := Nat.forall_exists_prime_gt_and_modEq
    (r*Q*(B+(r^2)^3+2*r)+r*Q) (by omega : r*Q ≠ 0) cop
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (show r*Q-1 ≤ p by omega)).mp mode.symm
  have high : B+(r^2)^3+2*r < u := Nat.lt_of_mul_lt_mul_left (a := r*Q) (by omega)
  let n := r+Q*(u+1)
  have bound : B+(r^2)^3+2*r < n := by
    have low : u+1 ≤ Q*(u+1) := Nat.le_mul_of_pos_left _ qp
    unfold n
    omega
  have eq : r*(n-r)-1=p := by
    rw [show n-r = Q*(u+1) by simp [n], ← mul_assoc, mul_add, mul_one]
    omega
  have hit : (r*(n-r)-1).Prime := eq.symm ▸ prime
  have same : r ≡ n [MOD Q] := by
    rw [Nat.modEq_iff_dvd' (show r ≤ n by omega),show n-r = Q*(u+1) by simp [n]]
    exact dvd_mul_right _ _
  refine ⟨n,⟨by omega,same.of_dvd (dvd_mul_right _ _),witness (by omega) (by omega) hit,
      by omega,hit,?_⟩,by omega⟩
  intro j hj low
  let d := j*(r-j)-1
  have dl : 1 < d := by have := product_floor hj low; unfold d; omega
  have du : d ≤ r^2 := by
    unfold d
    rw [sq]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul low.le (Nat.sub_le _ _))
  have dm : 1*d ∣ Q := by
    rw [one_mul]
    exact dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) du) M
  exact block (a:=0) (b:=1) (c:=0) (d:=j) hr (by decide) hj low (by simp) dl
    (by change r+d^3 ≤ n; have := Nat.pow_le_pow_left du 3; omega) (same.of_dvd dm) hj (by omega) (by simp)

/-- In every progression, infinitely many prescribed first indices
admit infinitely many successful inputs, all of whose cube-root sieve survivors
avoid the strips of width H around every slope a/b with b at most B.
Slopes 0, 1/2 and 1 are included whenever their denominators fit. -/
theorem avoid_bands (B H s q : ℕ) (hq : 0 < q) :
    Set.Infinite {r : ℕ | s ≡ r [MOD q] ∧
      Set.Infinite {n : ℕ | s ≡ n [MOD q] ∧ 0 < a n ∧ 2*r ≤ n ∧
        (r*(n-r)-1).Prime ∧ (∀ j, 1 ≤ j → j < r → (j*(n-j)-1).minFac^3 ≤ j*(n-j)-1) ∧
        ∀ k, 1 ≤ k → k < n → k*(n-k)-1 < (k*(n-k)-1).minFac^3 →
          ∀ b, 0 < b → b ≤ B → ∀ u ≤ b, b*k+b*H < u*n ∨ u*n+b*H < b*k}} := by
  let R := range (B+1)
  let D := range (B*H+1)
  obtain ⟨s',M,T,mp,ht,avoid⟩ := avoid_lines (R ×ˢ R ×ˢ D ×ˢ D) s q hq
  rw [Set.infinite_iff_exists_gt]
  intro L
  let r := s'+M*(T+L+1)
  have rl : T+L+1 ≤ M*(T+L+1) := Nat.le_mul_of_pos_left _ mp
  have rs : s' ≡ r [MOD M] := by simp [r,Nat.ModEq]
  have rt : T ≤ r := by unfold r; omega
  refine ⟨r,⟨(avoid r rt rs).1,?_⟩,by unfold r; omega⟩
  refine (prescribed r M (by omega) mp).mono ?_
  rintro n ⟨lo,eq,yes,le,pr,first⟩
  obtain ⟨classN,none⟩ := avoid n (rt.trans lo) (rs.trans eq)
  refine ⟨classN,yes,le,pr,first,?_⟩
  intro k hk kn pk b hb bB u ub
  by_contra! h
  have bound := Nat.mul_le_mul_right H bB
  have z : (u,b,u*n-b*k,b*k-u*n) ∈ (R ×ˢ R ×ˢ D ×ˢ D) := by
    simp only [mem_product,R,D,mem_range]
    omega
  exact none k hk kn pk _ z hb (by dsimp; omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

open ArithmeticFunction

private lemma cost {x : ℕ} (gt : 1 < x) (ok : x < x.minFac^3) :
    cardFactors x + (if x.Prime then 1 else 0) = 2 := by
  by_cases hp : x.Prime
  · rw [if_pos hp,cardFactors_apply_prime hp]
  obtain ⟨q,hq,_,e⟩ := semiprime_of_rough_composite gt hp ok
  have pf := Nat.minFac_prime (show x ≠ 1 by omega)
  rw [if_neg hp,add_zero]
  calc
    cardFactors x = cardFactors (x.minFac*q) := congrArg _ e
    _ = 2 := by rw [cardFactors_mul pf.ne_zero hq.ne_zero,cardFactors_apply_prime pf,
      cardFactors_apply_prime hq]

theorem survivor_count {n : ℕ} (hn : 3 < n) :
    let f := fun k : ℕ => k*(n-k)-1
    let W := (Icc 1 (n/2)).filter fun k => f k < (f k).minFac^3
    (∑ k ∈ W, cardFactors (f k)) + (W.filter fun k => (f k).Prime).card = 2*W.card := by
  intro f W
  rw [card_filter,← sum_add_distrib,mul_comm 2]
  apply sum_const_nat
  intro k hk
  obtain ⟨mem,h⟩ := mem_filter.mp hk
  obtain ⟨lo,hi⟩ := mem_Icc.mp mem
  have bound := product_floor lo (by omega : k < n)
  exact cost (by unfold f; omega) h

/-- At n=40 the four survivors are 143,203,299,383. -/
theorem tight_at_forty :
    let f := fun k : ℕ => k*(40-k)-1
    let W := (Icc 1 (40/2)).filter fun k => f k < (f k).minFac^3
    W = {4,6,10,16} ∧ (∑ k ∈ W, cardFactors (f k)) = 7 := by
  intro f W
  have eq : W = {4,6,10,16} := by dsimp only [W,f]; decide +kernel
  refine ⟨eq,?_⟩
  have e := survivor_count (by decide : 3 < 40)
  change (∑ k ∈ W, cardFactors (f k)) + (W.filter fun k => (f k).Prime).card = 2*W.card at e
  have hp : (W.filter fun k => (f k).Prime).card = 1 := by rw [eq]; dsimp only [f]; decide +kernel
  have hw : W.card = 4 := by rw [eq]; decide
  omega

/-- Nonemptiness after sifting to the cube root of each value. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → ∃ k ∈ Icc 1 (n/2), k*(n-k)-1 < (k*(n-k)-1).minFac^3

/-- An upper bound on the first moment of the number of prime factors.
This allows an empty sifted set. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n →
    let f := fun k : ℕ => k*(n-k)-1
    let W := (Icc 1 (n/2)).filter fun k => f k < (f k).minFac^3
    4*(∑ k ∈ W, cardFactors (f k)) ≤ 7*W.card

theorem main : H1 → H2 → type_of% @OeisA109908.conjecture := by
  intro supply moment n hn
  let f := fun k : ℕ => k*(n-k)-1
  let W := (Icc 1 (n/2)).filter fun k => f k < (f k).minFac^3
  obtain ⟨k,mem,ok⟩ := supply n hn
  have wp : 0 < W.card := card_pos.mpr ⟨k,mem_filter.mpr ⟨mem,ok⟩⟩
  have eq : (∑ k ∈ W, cardFactors (f k)) + (W.filter fun k => (f k).Prime).card =
      2*W.card := survivor_count hn
  have bd : 4*(∑ k ∈ W, cardFactors (f k)) ≤ 7*W.card := moment n hn
  have pos : 0 < (W.filter fun k => (f k).Prime).card := by omega
  obtain ⟨j,hj⟩ := card_pos.mp pos
  obtain ⟨w,pr⟩ := mem_filter.mp hj
  obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp w).1
  exact witness lo (by omega) pr

theorem supply_necessary (h : type_of% @OeisA109908.conjecture) : H1 := by
  intro n hn
  obtain ⟨x,hx,_⟩ := Finset.lt_sup_iff.mp (h n hn)
  obtain ⟨mem,pr⟩ := mem_filter.mp hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp mem
  refine ⟨k,hk,?_⟩
  rw [pr.minFac_eq]
  exact lt_of_le_of_lt (by simp : k*(n-k)-1 ≤ (k*(n-k)-1)^1)
    (Nat.pow_lt_pow_right pr.one_lt (by decide))

end OMA.R_OeisA109908_conjecture_R2
