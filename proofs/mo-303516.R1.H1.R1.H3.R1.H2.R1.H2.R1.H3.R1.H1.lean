import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-!
# A shared factor of fifteen for m < 16φ(m)
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

For the odd input m and effective totient F, a counterexample
forces x=(m+4F)/15, y=(m+8F)/15 and z=(16F−m)/15 to have only
prime factors 3 and 5. Indeed, from a larger prime p in x or y
we would obtain a witness of the form k(p−1)F−m with k=4 or 8.
A larger prime in z makes 16F−m itself a witness.

Repeated factors of 3 or 5 in m give direct witnesses. Otherwise
x and y are powers of different primes. Both exponents are even
by x=y modulo 8. The relation z+6x=5y then contradicts either
z=1 or z=15, according to the order of the two prime powers.
-/

namespace SunFifteen

private theorem residue (x e : ℕ) (hx : x%2 = 1) :
    (x^e)%8 = if e%2 = 0 then 1 else x%8 := by
  have sq : x*x%8 = 1 := by
    rw [Nat.mul_mod]
    have : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [h]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases he : e%2 = 0
    · rw [if_pos he, if_neg (by omega : (e+1)%2 ≠ 0), one_mul, Nat.mod_mod]
    · rw [if_neg he, if_pos (by omega : (e+1)%2 = 0), ← Nat.mul_mod, sq]

private def Smooth (u : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ u → p=3 ∨ p=5

private theorem Smooth.one {u : ℕ} (s : Smooth u) (n3 : ¬ 3 ∣ u) (n5 : ¬ 5 ∣ u) :
    u=1 := by
  by_contra no
  obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd no
  rcases s p pr dv with rfl|rfl
  · exact n3 dv
  · exact n5 dv

private theorem pair {u v : ℕ} (hu : 1 < u) (hv : 1 < v) (s : Smooth u) (t : Smooth v)
    (n5 : ¬ 5 ∣ u) (n3 : ¬ 3 ∣ v) (same : u%8=v%8) :
    9 ∣ u ∧ 25 ∣ v ∧ v%3=1 ∧ u%8=1 ∧ v%8=1 := by
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, u=3^i := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p pr dv
    exact (s p pr dv).resolve_right (fun e => n5 (e ▸ dv))
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, v=5^j := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p pr dv
    exact (t p pr dv).resolve_left (fun e => n3 (e ▸ dv))
  have e : i%2=0 ∧ j%2=0 := by
    rw [residue 3 _ (by decide),residue 5 _ (by decide)] at same
    split_ifs at same <;> norm_num at same; omega
  have a : 2 ≤ i := by
    have ne : i ≠ 0 := by intro h; simp [h] at hu
    omega
  have b : 2 ≤ j := by
    have ne : j ≠ 0 := by intro h; simp [h] at hv
    omega
  refine ⟨pow_dvd_pow 3 a,pow_dvd_pow 5 b,?_,?_,?_⟩
  · have eq := (by decide : (5:ℕ)^2 ≡ 1 [MOD 3]).pow (j/2)
    rw [← pow_mul,show 2*(j/2)=j by omega,one_pow] at eq
    exact eq
  · rw [residue 3 _ (by decide),if_pos e.1]
  · rw [residue 5 _ (by decide),if_pos e.2]

set_option maxHeartbeats 900000 in
private theorem incompatible {x y z : ℕ} (hx : 1 < x) (hy : 1 < y)
    (a : Smooth x) (b : Smooth y) (c : Smooth z)
    (c3 : 3 ∣ x → ¬ 3 ∣ y) (c5 : 5 ∣ x → ¬ 5 ∣ y)
    (same : x%8=y%8) (eq : z+6*x=5*y) : False := by
  by_cases d : 3 ∣ x
  · have n3 := c3 d
    have n5 : ¬ 5 ∣ x := fun dv => (by omega : y ≠ 1) (b.one n3 (c5 dv))
    have one := c.one (by clear * - eq n3; omega) (by clear * - eq n5; omega)
    obtain ⟨_,_,_,r8,t8⟩ := pair hx hy a b n5 n3 same
    clear * - eq r8 t8 one
    omega
  · have n5 : ¬ 5 ∣ y := c5 (by
      by_contra no
      exact (by omega : x ≠ 1) (a.one d no))
    obtain ⟨p9,p25,r3,r8,t8⟩ := pair hy hx b a n5 d same.symm
    have dz : 15 ∣ z := by clear * - eq p9 p25; omega
    obtain ⟨w,rfl⟩ := dz
    have sw : Smooth w := fun p pr dv => c p pr (dvd_mul_of_dvd_right dv _)
    have one := sw.one (by clear * - eq d p9; omega) (by clear * - eq n5 p25; omega)
    clear * - eq one p9 r3
    omega

private structure Bad (m F : ℕ) : Prop where
  odd : Odd m
  even : 2 ∣ F
  lt : m < 16*F
  dm : 15 ∣ m
  df : 15 ∣ F
  none : ¬ ∃ n : ℕ, 0 < n ∧ (m+n) ∣ F*n.totient

variable {m F : ℕ}

private theorem Bad.reject (h : Bad m F) {k : ℕ} (lt : m < k*F)
    (dv : k ∣ (k*F-m).totient) : False := by
  apply h.none
  refine ⟨k*F-m,by omega,?_⟩
  rw [Nat.add_sub_of_le lt.le,mul_comm k F]
  exact Nat.mul_dvd_mul_left _ (by rwa [mul_comm F k])

private theorem common {p n : ℕ} (pr : p.Prime) (n3 : p≠3) (n5 : p≠5)
    (dv : p ∣ n) (dn : 15 ∣ n) : (p-1)*8 ∣ n.totient := by
  have cop : p.Coprime 15 :=
    ((Nat.coprime_primes pr (by decide : Nat.Prime 3)).mpr n3).mul_right
      ((Nat.coprime_primes pr (by decide : Nat.Prime 5)).mpr n5)
  have phi := Nat.totient_dvd_of_dvd (cop.mul_dvd_of_dvd_of_dvd dv dn)
  rwa [Nat.totient_mul cop,Nat.totient_prime pr,show Nat.totient 15=8 by decide] at phi

private theorem Bad.positive (h : Bad m F) {k : ℕ} (large : 4 ≤ k) (small : k ∣ 8) :
    Smooth (m+k*F) := by
  intro p pr dv
  by_contra! ne
  have odd := h.odd.not_two_dvd_nat
  have even : 2 ∣ k*F := dvd_mul_of_dvd_right h.even k
  have np : ¬ 2 ∣ p := fun e => (by omega : ¬ 2 ∣ m+k*F) (e.trans dv)
  have low := pr.two_le
  have high : 4 ≤ p-1 := by omega
  have sz := Nat.mul_le_mul_right F (Nat.mul_le_mul high large)
  have lt := h.lt.trans_le sz
  apply h.reject lt
  have dm : 15 ∣ (p-1)*k*F-m := Nat.dvd_sub (dvd_mul_of_dvd_right h.df _) h.dm
  have dn : p ∣ (p-1)*k*F-m := by
    have raw := Nat.dvd_sub (dvd_mul_right p (k*F)) dv
    rwa [show (p-1)*k*F-m=p*(k*F)-(m+k*F) by rw [mul_assoc,Nat.sub_mul,one_mul]; omega]
  exact (Nat.mul_dvd_mul_left (p-1) small).trans (common pr ne.1 ne.2 dn dm)

private theorem Bad.negative (h : Bad m F) : Smooth (16*F-m) := by
  intro p pr dv
  by_contra! ne
  have odd := h.odd.not_two_dvd_nat
  have lt := h.lt
  have np : ¬ 2 ∣ p := fun e => (by omega : ¬ 2 ∣ 16*F-m) (e.trans dv)
  have dn : 15 ∣ 16*F-m := Nat.dvd_sub (dvd_mul_of_dvd_right h.df _) h.dm
  apply h.reject lt
  exact (Nat.mul_dvd_mul (by omega : 2 ∣ p-1) (dvd_refl 8)).trans
    (common pr ne.1 ne.2 dv dn)

set_option maxHeartbeats 900000 in
private theorem impossible (h : Bad m F) : False := by
  have dm := h.dm
  have df := h.df
  have odd := h.odd.not_two_dvd_nat
  have even := h.even
  have lt := h.lt
  have n9 : ¬ 9 ∣ m := by
    intro dv
    apply h.reject (k:=24) (by omega)
    have d := Nat.totient_dvd_of_dvd (by omega : 45 ∣ 24*F-m)
    rwa [show Nat.totient 45=24 by decide] at d
  have n25 : ¬ 25 ∣ m := by
    intro dv
    apply h.reject (k:=40) (by omega)
    have d := Nat.totient_dvd_of_dvd (by omega : 75 ∣ 40*F-m)
    rwa [show Nat.totient 75=40 by decide] at d
  obtain ⟨x,sx⟩ := (by omega : 15 ∣ m+4*F)
  obtain ⟨y,sy⟩ := (by omega : 15 ∣ m+8*F)
  obtain ⟨z,sz⟩ := (by omega : 15 ∣ 16*F-m)
  have down {u v : ℕ} (s : Smooth u) (e : u=15*v) : Smooth v := by
    subst u
    exact fun p pr dp => s p pr (dvd_mul_of_dvd_right dp _)
  exact incompatible (by omega) (by omega)
    (down (h.positive (k:=4) (by decide) (by decide)) sx)
    (down (h.positive (k:=8) (by decide) (by decide)) sy)
    (down h.negative sz)
    (by intro a b; omega) (by intro a b; omega) (by omega) (by omega)

private theorem lift {s F : ℕ} (phi : (2*s).totient=2*F)
    (w : ∃ n : ℕ, 0 < n ∧ (s+n) ∣ F*n.totient) :
    ∃ n : ℕ, 0 < n ∧ (2*s+n) ∣ (2*s).totient*n.totient := by
  obtain ⟨n,hn,dv⟩ := w
  refine ⟨2*n,by omega,?_⟩
  rw [phi,← Nat.mul_add,mul_assoc]
  exact Nat.mul_dvd_mul_left 2 (dv.trans (Nat.mul_dvd_mul_left F
    (Nat.totient_dvd_of_dvd (dvd_mul_left n 2))))

private theorem eight {s : ℕ} (d : 15 ∣ s) : 8 ∣ s.totient := by
  have dv := Nat.totient_dvd_of_dvd d
  rwa [show Nat.totient 15=8 by decide] at dv

theorem close : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro m lt
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro dm df
    rcases Nat.even_or_odd m with he|ho
    · obtain ⟨s,rfl⟩ := he.two_dvd
      have ds : 15 ∣ s := by omega
      rcases Nat.even_or_odd s with se|so
      · have phi := Nat.totient_two_mul_of_even se
        have ne : s ≠ 0 := by intro e; subst s; simp at lt
        apply lift phi
        exact ih s (by omega) (by omega) ds (by omega)
      · have phi := Nat.totient_two_mul_of_odd so
        have d := eight ds
        apply lift (F:=s.totient/2) (by omega)
        by_contra none
        exact impossible (m:=s) (F:=s.totient/2)
          ⟨so,by omega,by omega,ds,by omega,none⟩
    · have d := eight dm
      by_contra none
      exact impossible (m:=m) (F:=m.totient) ⟨ho,by omega,lt,dm,df,none⟩

end SunFifteen

theorem OMA.solution : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 :=
  SunFifteen.close
