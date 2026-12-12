import OMAStatements.S_mo_135608

/-!
# Euler's 8n+3 question as a condition on three triangular numbers

Source: https://mathoverflow.net/questions/135608
Credit: @Topgrace

Write T(j)=j(j+1)/2. The odd square in Euler's representation contributes
8T(j)+1. The remaining prime is 4r+1. By Fermat's two-square theorem,
writing 4r+1 = x²+y² gives two odd squares (x+y)² and (x-y)² whose sum
is 8r+2. Thus r itself is the sum of two triangular numbers.

H1 asks for a bounded prime in the finite range. H2 asks for a triangular
decomposition whose last two terms have the required primality property.
For comparison, no_sqrt_bound rules out every uniform bound of the form
p ≤ C√n on the set of n that actually have a representation. It combines
a factorial construction with Dirichlet's theorem on arithmetic progressions.
-/

namespace OMA.R_mo_135608_R2

private theorem odd_square (j : ℕ) : (2*j+1)^2 = 8*(j*(j+1)/2)+1 := by
  have he : j*(j+1)%2 = 0 := by
    rw [Nat.mul_mod]
    rcases (show j%2 = 0 ∨ (j+1)%2 = 0 by omega) with h | h <;> simp [h]
  calc
    _ = 4*(j*(j+1))+1 := by ring
    _ = _ := by omega

theorem triangular (n : ℕ) :
    (∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8*n+3 = (2*k-1)^2+2*p) ↔
    (∃ j r : ℕ, n = j*(j+1)/2 + r ∧ (4*r+1).Prime) := by
  constructor
  · rintro ⟨k,p,hk,hp,e⟩
    rw [show 2*k-1 = 2*(k-1)+1 by omega, odd_square] at e
    exact ⟨k-1, p/4, by omega, by rwa [show 4*(p/4)+1 = p by omega]⟩
  · rintro ⟨j,r,hn,hp⟩
    refine ⟨j+1,4*r+1,by omega,hp,?_⟩
    rw [show 2*(j+1)-1 = 2*j+1 by omega, odd_square]
    omega

theorem pair_of_prime {r : ℕ} (hp : (4*r+1).Prime) :
    ∃ u v : ℕ, r = u*(u+1)/2 + v*(v+1)/2 := by
  let : Fact (4*r+1).Prime := ⟨hp⟩
  obtain ⟨x,y,e⟩ := Nat.Prime.sq_add_sq (p := 4*r+1) (by omega)
  obtain ⟨x,y,hxy,e⟩ : ∃ x y : ℕ, y ≤ x ∧ x^2+y^2 = 4*r+1 := by
    rcases le_total y x with h | h
    · exact ⟨x,y,h,e⟩
    · exact ⟨y,x,h,by omega⟩
  have parity (k : ℕ) : k^2%2 = k%2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h]
  have px := parity x
  have py := parity y
  have s : 2*((x+y)/2)+1 = x+y := by omega
  have d : 2*((x-y)/2)+1 = x-y := by omega
  have ed : (x+y)^2+(x-y)^2 = 2*(x^2+y^2) := by
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hxy
    rw [hz, Nat.add_sub_cancel_left]
    ring
  have h₁ := odd_square ((x+y)/2)
  have h₂ := odd_square ((x-y)/2)
  rw [s] at h₁
  rw [d] at h₂
  exact ⟨(x+y)/2, (x-y)/2, by omega⟩

theorem three_triangular (n : ℕ) :
    (∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8*n+3 = (2*k-1)^2+2*p) ↔
    (∃ j u v : ℕ, n = j*(j+1)/2 + (u*(u+1)/2 + v*(v+1)/2) ∧
      (4*(u*(u+1)/2 + v*(v+1)/2)+1).Prime) := by
  rw [triangular]
  constructor
  · rintro ⟨j,r,hn,hp⟩
    obtain ⟨u,v,rfl⟩ := pair_of_prime hp
    exact ⟨j,u,v,hn,hp⟩
  · rintro ⟨j,u,v,hn,hp⟩
    exact ⟨j,_,hn,hp⟩

/-- Among the indices T(J)+2, J a positive multiple of B, some actually
have a representation. Strip the powers of three from B, and choose a
distance d divisible by the remaining factor with d = 2 mod 3.
Then 9-2d(d-1) is coprime to 4dB, so Dirichlet supplies the prime. -/
private theorem admissible (B : ℕ) (hB : 0 < B) :
    ∃ J : ℕ, B ∣ J ∧ B ≤ J ∧ ∃ k p : ℕ, 0 < k ∧ p.Prime ∧
      8*(J*(J+1)/2+2)+3 = (2*k-1)^2+2*p := by
  obtain ⟨e,r,hr,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hB.ne' 3 (by decide)
  let d := 5*(r*r)
  have hrpos : 0 < r := by omega
  have hd : 5 ≤ d := by
    have : 0 < r*r := by positivity
    unfold d; omega
  have hd3 : d%3 = 2 := by
    unfold d
    rw [Nat.mul_mod, Nat.mul_mod r r]
    rcases (show r%3 = 1 ∨ r%3 = 2 by omega) with h | h <;> rw [h]
  let t := 2*d*(d-1)
  have ht : 9 ≤ t := by
    unfold t
    exact le_trans (by decide : 9 ≤ 10*4) (Nat.mul_le_mul (by omega) (by omega))
  have ht3 : Nat.Coprime 3 t := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with a | a
    · rcases Nat.prime_three.dvd_mul.mp a with b | b <;> omega
    · omega
  have ht9 : Nat.Coprime 9 t := ht3.pow_left 2
  let A := t-9
  have hAt : A.Coprime t := (Nat.coprime_self_sub_left ht).mpr ht9
  have hA3 : A.Coprime 3 :=
    ((Nat.coprime_sub_self_left ht).mpr ht9.symm).of_dvd_right (by decide : 3 ∣ 9)
  have hA2 : A.Coprime 2 := hAt.of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hAd : A.Coprime d := hAt.of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hAr : A.Coprime r := hAd.of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have hAB : A.Coprime B := by rw [he]; exact (hA3.pow_right e).mul_right hAr
  let q := 4*d*B
  have hq : q ≠ 0 := by unfold q; positivity
  have hAq : A.Coprime q := ((hA2.pow_right 2).mul_right hAd).mul_right hAB
  obtain ⟨p,hbig,hp,hm⟩ := Nat.forall_exists_prime_gt_and_zmodEq (4*d*(B+d)) hq
    (show IsCoprime (-(A : ℤ)) (q : ℤ) from hAq.isCoprime.neg_left)
  have hdiv : q ∣ p+A := by
    have h := Int.modEq_iff_dvd.mp hm.symm
    rw [sub_neg_eq_add] at h
    exact_mod_cast h
  obtain ⟨w,hw⟩ := hdiv
  let J := B*w
  have eq : p+A = 4*d*J := by rw [hw]; unfold q J; ring
  have hj : B+d ≤ J := by
    by_contra! h
    have := Nat.mul_le_mul_left (4*d) h.le
    omega
  obtain ⟨j,hj'⟩ := Nat.exists_eq_add_of_le (show d ≤ J by omega)
  refine ⟨J, dvd_mul_right _ _, by omega, j+1, p, by omega, hp, ?_⟩
  have h1 : t + 2*d = 2*(d*d) := by
    unfold t
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    ring
  have h2 : p+2*(d*d) = 4*d*J+2*d+9 := by unfold A at eq; omega
  have htj := odd_square J
  rw [show (2*J+1)^2 = 4*(J*(J+1))+1 by ring] at htj
  rw [show 2*(j+1)-1 = 2*j+1 by omega]
  rw [hj'] at h2 htj ⊢
  nlinarith only [h2, htj]

/-- No universal square-root bound on the prime is possible, even on a
subsequence of the form n = T(J) + 2. Choose J to be a multiple of a large factorial.
If j = k-1 = J-d, the candidate is 4dJ + 9 - 2d(d-1). The constant term
is never 0 or ±1, so all the small d can be ruled out simultaneously. -/
theorem no_sqrt_bound (C M : ℕ) :
    ∃ n : ℕ, M < n ∧
    (∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8*n+3 = (2*k-1)^2+2*p) ∧
    ∀ k p : ℕ, 0 < k → p.Prime → 8*n+3 = (2*k-1)^2+2*p → C^2*n < p^2 := by
  let L := 2*(C*C)+M+10
  obtain ⟨J,hfac,hlarge,hex⟩ := admissible L.factorial (Nat.factorial_pos _)
  let n := J*(J+1)/2+2
  have hL : L ≤ J := (Nat.self_le_factorial L).trans hlarge
  have hJ : 10 ≤ J := by unfold L at hL; omega
  have hJJ : 10*J ≤ J*J := Nat.mul_le_mul_right J hJ
  have hprod : J*(J+1) = J*J+J := by ring
  have hn : n ≤ J^2 := by unfold n; rw [sq]; omega
  refine ⟨n, by unfold n; unfold L at hL; omega, hex, ?_⟩
  intro k p hk hp e
  by_contra! small
  have bound : p ≤ C*J := by
    have h : p^2 ≤ (C*J)^2 := by rw [mul_pow]; exact small.trans (Nat.mul_le_mul_left _ hn)
    exact le_of_not_gt (fun hh => (Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0)).not_ge h)
  let j := k-1
  have hodd : 2*k-1 = 2*j+1 := by unfold j; omega
  have E : p + 2*(j*(j+1)) = 9+2*(J*(J+1)) := by
    have ht := odd_square J
    rw [show (2*J+1)^2 = 4*(J*(J+1))+1 by ring] at ht
    unfold n at e
    rw [hodd, show (2*j+1)^2 = 4*(j*(j+1))+1 by ring] at e
    omega
  have hj : j ≤ J := by
    by_contra! h
    have a := Nat.mul_le_mul (show J+1 ≤ j by omega) (show J+2 ≤ j+1 by omega)
    rw [show (J+1)*(J+2) = J*(J+1)+2*J+2 by ring] at a
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hj
  have eq : p + 2*(d*d) = 9+2*d+4*(d*J) := by
    rw [hd] at E ⊢
    nlinarith only [E]
  have low : d*J < p := by
    have := Nat.mul_le_mul_left d (show d ≤ J by omega)
    omega
  have dc : d ≤ C := by
    by_contra! h
    have := Nat.mul_le_mul_right J h.le
    omega
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with h | h | h | h
  · rw [h,zero_mul,zero_mul] at eq
    rw [show p = 9 by omega] at hp
    exact (by decide : ¬ Nat.Prime 9) hp
  · have : 9 ∣ J := dvd_trans (Nat.dvd_factorial (by decide) (show 9 ≤ L by unfold L; omega)) hfac
    rw [h,one_mul,one_mul] at eq
    exact Nat.not_prime_of_dvd_of_ne (show 9 ∣ p by omega) (by decide) (by omega) hp
  · have : 5 ∣ J := dvd_trans (Nat.dvd_factorial (by decide) (show 5 ≤ L by unfold L; omega)) hfac
    rw [h] at eq
    exact Nat.not_prime_of_dvd_of_ne (show 5 ∣ p by omega) (by decide) (by omega) hp
  · let a := 2*(d*d) - (9+2*d)
    have hda : 1 < a := by
      have := Nat.mul_le_mul_right d h
      unfold a; omega
    have haL : a ≤ L := by
      have := Nat.mul_le_mul dc dc
      unfold a L; omega
    have haJ : a ∣ J := dvd_trans (Nat.dvd_factorial (by omega) haL) hfac
    have div : a ∣ 4*(d*J) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right haJ _) _
    rw [show 4*(d*J) = p+a by unfold a at *; omega] at div
    have hap : a ∣ p := (Nat.dvd_add_left (dvd_refl a)).mp div
    have := Nat.le_mul_of_pos_left J (show 0 < d by omega)
    exact Nat.not_prime_of_dvd_of_ne hap (by omega) (by omega) hp

def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 1048576 →
    ∃ j r : ℕ, n = j*(j+1)/2 + r ∧ (4*r+1).Prime ∧ 4*r+1 ≤ 1198661

def H2 : Prop := ∀ n : ℕ, 1048576 < n →
    ∃ j u v : ℕ, n = j*(j+1)/2 + (u*(u+1)/2 + v*(v+1)/2) ∧
      (4*(u*(u+1)/2 + v*(v+1)/2)+1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_135608.main := by
  intro h₁ h₂ n hn
  rcases le_or_gt n 1048576 with h | h
  · obtain ⟨j,r,e,hp,_⟩ := h₁ n hn h
    exact (triangular n).mpr ⟨j,r,e,hp⟩
  · exact (three_triangular n).mpr (h₂ n h)

end OMA.R_mo_135608_R2
