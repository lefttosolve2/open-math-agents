import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R2

/-! Upper-half residues measure carries. The gcd of the prime exponents of each
quotient with the endpoint supplies a canonical power exponent for that shift. -/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R3

open Finset

/-- A positive quota of upper-half residues yields a digit-sum decrease. -/
def H1 : Prop := ∀ n p b : ℕ, p.Prime → 0 < b →
    b ≤ ((Ico 1 ((Nat.log p (2*n))+1)).filter
      (fun i => p^i ≤ 2*(n % p^i))).card →
    (p-1)*b + (p.digits (2*n)).sum ≤ 2*(p.digits n).sum

/-- Compare the cost of each prime directly with the available power exponent.
The quotient by one plus the number of carries determines the minimum budget. -/
def H2 : Prop := ∀ k : ℕ,
    let M := ∏ p ∈ (Icc 1 (k+1)).filter Nat.Prime, p^(k+1)
    ∃ X : ℕ, k+1 < X ∧ M ∣ X ∧ ∀ d : ℕ, 0 < d → d ≤ k+1 →
      d ∣ X ∧
        let m := X/d
        let r := X.gcd (m.primeFactors.gcd m.factorization)

        6*r.totient ≤ r ∧ ∀ p : ℕ, p.Prime → k+1 < p → X % p = d →
          let c := ((Ico 1 ((Nat.log p (2*(X-1)))+1)).filter
            (fun i => p^i ≤ 2*((X-1) % p^i))).card
          (Nat.log p (X-d) / (c+1) + 2)*(2*r.totient) ≤ r

/-- A divisor of all the prime exponents gives an integral power representation. -/
def H3 : Prop := ∀ m r : ℕ, 1 < m → 0 < r →
    r ∣ m.primeFactors.gcd m.factorization → ∃ y : ℕ, 2 ≤ y ∧ m = y^r

theorem extract_root : H3 := by
  intro m r hm hr hd
  let y := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / r)
  have eqn : m = y^r := by
    dsimp only [y]
    rw [← Finset.prod_pow]
    refine (Nat.prod_primeFactors_pow_factorization (by omega)).trans ?_
    apply Finset.prod_congr rfl
    intro p hp
    rw [← pow_mul, Nat.div_mul_cancel (hd.trans (Finset.gcd_dvd hp))]
  refine ⟨y, ?_, eqn⟩
  by_contra! small
  rcases (show y = 0 ∨ y = 1 by omega) with h | h <;>
    simp [h, zero_pow hr.ne'] at eqn <;> omega

theorem carry_quota : H1 := by
  intro n p b hp hb h
  let : Fact p.Prime := ⟨hp⟩
  have v := padicValNat_choose' (p := p) (n := n) (k := n)
    (Nat.lt_succ_self (Nat.log p (n+n)))
  simp only [← two_mul] at v
  rw [← v] at h
  have eqn := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (n := n) (k := n)
  simp only [← two_mul] at eqn
  have bound := Nat.mul_le_mul_left (p-1) h
  rw [eqn] at bound
  have pos := Nat.mul_pos (show 0 < p-1 by have := hp.two_le; omega) hb
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2.H2 := by
  intro quota select root k
  obtain ⟨X,hX,hm,window⟩ := select k
  refine ⟨X,hX,hm,?_⟩
  intro d hd hk
  obtain ⟨dvd,base,cost⟩ := window d hd hk
  let m := X/d
  let r := X.gcd (m.primeFactors.gcd m.factorization)
  have rd : r ∣ X := Nat.gcd_dvd_left ..
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ (by omega)
  have mul : d*m = X := Nat.mul_div_cancel' dvd
  have hmgt : 1 < m := by
    by_contra! le
    have := Nat.mul_le_mul_left d le
    omega
  obtain ⟨y,hy,rootEq⟩ := root m r hmgt hr (Nat.gcd_dvd_right ..)
  have shape : X = d*y^r := mul.symm.trans (congrArg (d*·) rootEq)
  change 6*r.totient ≤ r at base
  let a := 2*r.totient
  have ha : 0 < a := Nat.mul_pos (by decide) (Nat.totient_pos.mpr hr)
  have three : 3 ≤ r/a := (Nat.le_div_iff_mul_le ha).mpr (by dsimp [a]; linarith)
  let u := r/a-1
  have hu : 2 ≤ u := by dsimp [u]; omega
  have eu : u+1 = r/a := by dsimp [u]; omega
  refine ⟨u,r,y,hu,hr,hy,rd,?_,shape,?_⟩
  · calc
      2*(u+1)*r.totient = (r/a)*a := by rw [eu]; dsimp [a]; ring
      _ ≤ r := Nat.div_mul_le_self ..
  intro p hp hpk hres hpow
  let c := ((Ico 1 ((Nat.log p (2*(X-1)))+1)).filter
    (fun i => p^i ≤ 2*((X-1) % p^i))).card
  let l := Nat.log p (X-d)
  have lim : l/(c+1)+2 ≤ r/a := (Nat.le_div_iff_mul_le ha).mpr (cost p hp hpk hres)
  have lt : l/(c+1) < u := by omega
  have prod := (Nat.div_lt_iff_lt_mul (by omega : 0<c+1)).mp lt
  have small : l/u < c+1 := (Nat.div_lt_iff_lt_mul (by omega : 0<u)).mpr
    (by simpa [Nat.mul_comm] using prod)
  have high : u ≤ l := Nat.le_log_of_pow_le hp.one_lt hpow
  exact quota (X-1) p (l/u) hp (Nat.div_pos high (by omega)) (by omega : l/u ≤ c)

end OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R3
