import OMAStatements.S_mo_13805
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_13805.main := by
  intro R _ T hT m n hm hn
  let g := Nat.gcd m n
  let a := m/g
  let b := n/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have ha : a*g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  have hb : b*g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  have ha₀ : 0 < a := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at ha; omega)
  have hb₀ : 0 < b := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at hb; omega)
  have hab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  let F (k : ℕ) := T ((a*b)*k^2)
  let G (k : ℕ) := T (a*k)*T (b*k)
  have hsum (k : ℕ) (hk : 0 < k) : (∑ l ∈ k.divisors, F l) = G k := by
    have h := hT (a*k) (b*k) (Nat.mul_pos ha₀ hk) (Nat.mul_pos hb₀ hk)
    rw [Nat.gcd_mul_right, hab.gcd_eq_one,one_mul] at h
    unfold G
    rw [h, ← Nat.sum_div_divisors k F]
    apply Finset.sum_congr rfl
    intro d hd
    let q := k/d
    have hqd : q*d=k := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
    have hd₀ : 0 < d := Nat.pos_of_mem_divisors hd
    apply congrArg T
    change (a*b)*q^2 = (a*k*(b*k))/d^2
    calc
      _ = (d^2*((a*b)*q^2))/d^2 := (Nat.mul_div_cancel_left _ (pow_pos hd₀ 2)).symm
      _ = _ := by congr 1; rw [← hqd]; ring
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := F) (g := G)).mp hsum g hg
  rw [Nat.sum_divisorsAntidiagonal (fun d k => (ArithmeticFunction.moebius d : R) * G k)] at hinv
  have hF : F g = T (m*n) := by
    unfold F
    congr 1
    rw [← ha, ← hb]
    ring
  rw [← hF, ← hinv]
  apply Finset.sum_congr rfl
  intro d hd
  have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
  unfold G
  rw [← Nat.mul_div_assoc _ hdg, ← Nat.mul_div_assoc _ hdg, ha, hb]
