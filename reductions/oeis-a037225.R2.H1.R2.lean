import OMAReductions.R_oeis_a037225_R2

/-!
# Completing a cofactor by two primes in Lehmer's totient problem

Fix a positive squarefree cofactor a. Write the remaining primes as u+1 and v+1,
with u < v, and put B = kφ(a), d = B−a. Any solution has a < B < 4a.
The equation becomes (du−a)(dv−a) = a²+d(a−1). Enumerate the positive divisors x
strictly below the square root of the right-hand side. Only x requires the residue
test d ∣ x+a because coprimality forces the complementary divisor to pass as well.

The remaining conjecture excludes prime pairs reconstructed this way for every a.
Divisor-based prime completion has appeared in work on Lehmer's totient problem,
including https://zenodo.org/records/23171399. The algebraic equivalence below
allows arbitrary predicates on the reconstructed pair.
-/

namespace OMA.R_oeis_a037225_R2_H1_R2

/-- The complementary divisor automatically passes the residue test. -/
theorem complementary_residue {a d x y : ℕ} (hcop : d.Coprime a)
    (hxy : x*y = a*a + d*(a-1)) (hx : d ∣ x+a) : d ∣ y+a := by
  apply hcop.dvd_of_dvd_mul_left
  have h : d ∣ (x+a)*y := dvd_mul_of_dvd_left hx y
  have he : (x+a)*y = a*(y+a) + d*(a-1) := by rw [add_mul,hxy]; ring
  rw [he] at h
  exact (Nat.dvd_add_iff_left (dvd_mul_right d (a-1))).mpr h

/-- Parameterization by the smaller of two complementary divisors. -/
theorem completion_iff (a d : ℕ) (ha : 0 < a) (hd : 0 < d) (hc : d.Coprime a)
    (P Q : ℕ → Prop) :
    (∃ u v : ℕ, 0 < u ∧ u < v ∧ P u ∧ Q v ∧ d*u*v + 1 = a*(u+v+1)) ↔
    (let C := a*a + d*(a-1)
     ∃ x ∈ C.divisors, x*x < C ∧ d ∣ x+a ∧ P ((x+a)/d) ∧ Q ((C/x+a)/d)) := by
  let C := a*a + d*(a-1)
  change _ ↔ ∃ x ∈ C.divisors, x*x < C ∧ d ∣ x+a ∧ P ((x+a)/d) ∧ Q ((C/x+a)/d)
  have hC : 0 < C := by dsimp [C]; positivity
  have ha1 : a-1+1 = a := Nat.sub_add_cancel ha
  constructor
  · rintro ⟨u,v,hu,huv,hP,hQ,h⟩
    have hpos : a < d*u := by
      by_contra! hn
      have := Nat.mul_le_mul_right v hn
      nlinarith [Nat.mul_pos ha hu]
    have hlt : d*u < d*v := Nat.mul_lt_mul_of_pos_left huv hd
    let x := d*u-a
    let y := d*v-a
    have hx : x+a = d*u := Nat.sub_add_cancel (by omega)
    have hy : y+a = d*v := Nat.sub_add_cancel (by omega)
    have eqn : (x+a)*(y+a) = d*(d*u*v) := by rw [hx,hy]; ring
    have shift : d*(d*u*v)+d = d*(a*(u+v+1)) := by rw [← h]; ring
    have exh : a*(x+a) + a*(y+a) = d*(a*(u+v)) := by rw [hx,hy];ring
    have xy : x*y=C := by dsimp [C]; nlinarith [congrArg (d * ·) ha1]
    have xp : 0 < x := by omega
    have xlt : x < y := by omega
    have div : C/x = y := by rw [←xy,Nat.mul_div_cancel_left _ xp]
    refine ⟨x,Nat.mem_divisors.mpr ⟨⟨y,xy.symm⟩,hC.ne'⟩,?_,⟨u,hx⟩,?_,?_⟩
    · rw [←xy]; exact Nat.mul_lt_mul_of_pos_left xlt xp
    · simpa only [hx,Nat.mul_div_cancel_left _ hd] using hP
    · simpa only [div,hy,Nat.mul_div_cancel_left _ hd] using hQ
  · rintro ⟨x,hmem,hlt,hres,hP,hQ⟩
    obtain ⟨hxC,_⟩ := Nat.mem_divisors.mp hmem
    let y := C/x
    have xy : x*y = C := Nat.mul_div_cancel' hxC
    have hxy : x*y = a*a+d*(a-1) := xy
    have hyres := complementary_residue hc hxy hres
    let u := (x+a)/d
    let v := (y+a)/d
    have hx : d*u = x+a := Nat.mul_div_cancel' hres
    have hy : d*v = y+a := Nat.mul_div_cancel' hyres
    have huv : u<v := by
      have hlt' : x<y := by rw [← xy] at hlt; exact lt_of_mul_lt_mul_left' hlt
      by_contra! hh
      have := Nat.mul_le_mul_left d hh
      omega
    have hu : 0<u := by
      by_contra! hh
      have hzero := Nat.eq_zero_of_le_zero hh
      rw [hzero, Nat.mul_zero] at hx
      omega
    refine ⟨u,v,hu,huv,hP,hQ,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hd
    have e : d*(d*u*v) = (x+a)*(y+a) := by rw [←hx,←hy];ring
    have e' : d*(a*(u+v)) = a*(x+a)+a*(y+a) := by rw [←hx,←hy]; ring
    nlinarith [congrArg (d * ·) ha1]

/-- The index and the modulus are bounded before any divisors are enumerated. -/
theorem index_bounds {a B u v : ℕ} (ha : 0<a) (hu : 0<u) (huv : u<v)
    (h : B*u*v+1 = a*(u+1)*(v+1)) :
    a < B ∧ B < 4*a ∧ (B-a).Coprime a ∧ (B-a)*u*v+1 = a*(u+v+1) := by
  have hv : 0<v := by omega
  have hlarge : a<B := by
    by_contra! hb
    have hle := Nat.mul_le_mul_right v (Nat.mul_le_mul_right u hb)
    nlinarith [Nat.mul_pos ha hu,Nat.mul_pos ha hv]
  have hsmall : B<4*a := by
    have bound := Nat.mul_le_mul (Nat.mul_le_mul_left a (show u+1 ≤ 2*u by omega))
      (show v+1 ≤ 2*v by omega)
    by_contra! hb
    have hle := Nat.mul_le_mul_right v (Nat.mul_le_mul_right u hb)
    nlinarith only [hle,bound,h]
  have hba : (B-a)+a=B := Nat.sub_add_cancel hlarge.le
  have cop : B.Coprime a := by
    apply Nat.coprime_of_dvd'
    intro r hr hrB hra
    have hleft := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrB u) v
    have hright := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hra (u+1)) (v+1)
    rw [←h] at hright
    simpa using Nat.dvd_sub hright hleft
  have hh : (B-a)*u*v + a*u*v = B*u*v := by rw [←add_mul,←add_mul,hba]
  exact ⟨hlarge,hsmall,Nat.coprime_add_self_left.mp (by rwa [hba]),by nlinarith only [hh,h]⟩

/-- A counterexample has two distinct prime factors and a squarefree cofactor. -/
def H1 : Prop := ∀ n : ℕ, (∃ b : ℕ, b ∣ 2*n+1 ∧ 1<b ∧ b<2*n+1) → (2*n+1).totient ∣ 2*n →
    ∃ a k u v : ℕ, 0 < a ∧ Squarefree a ∧ 0<u ∧ u<v ∧
      (u+1).Prime ∧ (v+1).Prime ∧ (u+1).Coprime a ∧ (v+1).Coprime a ∧
      a*(u+1)*(v+1) = 2*n+1 ∧ k*a.totient*u*v + 1 = a*(u+1)*(v+1)

/-- Exclude the candidates of the finite sieve for each squarefree cofactor. -/
def H2 : Prop :=
  ∀ a k : ℕ, 0 < a → Squarefree a →
    let B := k*a.totient
    let d := B-a
    let C := a*a + d*(a-1)
    a < B → B < 4*a → d.Coprime a →
    ∀ x ∈ C.divisors, x*x < C → d ∣ x+a →
      let p := (x+a)/d+1
      let q := (C/x+a)/d+1
      ¬ (p.Prime ∧ p.Coprime a ∧ q.Prime ∧ q.Coprime a)

theorem main : H1 → H2 → OMA.R_oeis_a037225_R2.H1 := by
  intro he hs n hw hdiv
  obtain ⟨a,k,u,v,ha,hsf,hu,huv,hp,hq,hpa,hqa,_,h⟩ := he n hw hdiv
  let B := k*a.totient
  let d := B-a
  obtain ⟨hlo,hhi,hcop,heq⟩ := index_bounds ha hu huv h
  let P (i : ℕ) := (i+1).Prime ∧ (i+1).Coprime a
  obtain ⟨x,hx,hlt,hres,hp',hq'⟩ :=
    (completion_iff a d ha (Nat.sub_pos_of_lt hlo) hcop P P).mp
      ⟨u,v,hu,huv,⟨hp,hpa⟩,⟨hq,hqa⟩,heq⟩
  exact hs a k ha hsf hlo hhi hcop x hx hlt hres ⟨hp'.1,hp'.2,hq'.1,hq'.2⟩

end OMA.R_oeis_a037225_R2_H1_R2
