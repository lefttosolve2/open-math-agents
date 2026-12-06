import OMAReductions.R_Erdos396_erdos_396_R38
open Finset

private theorem val_carries {p n b : ℕ} (hp : p.Prime) (hb : Nat.log p (2*n) < b) :
    n.centralBinom.factorization p = ∑ i ∈ Ico 1 b, if p^i ≤ 2*(n % p^i) then 1 else 0 := by
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_choose hp (by omega) hb]
  simp [two_mul, Finset.sum_boole]

private theorem split_carries (p r q t : ℕ) (hp : p.Prime) (ht : 2*t < p^r) :
    ((p^r*q+t).centralBinom).factorization p = q.centralBinom.factorization p +
      t.centralBinom.factorization p := by
  let n := p^r*q+t
  let b := max (Nat.log p (2*n)) (Nat.log p (2*q)) + 1
  have hn : Nat.log p (2*n) < r+b := by
    have := le_max_left (Nat.log p (2*n)) (Nat.log p (2*q))
    omega
  have hq : Nat.log p (2*q) < b := Nat.lt_succ_of_le (le_max_right ..)
  have hb : 1 ≤ b := by omega
  have htl : Nat.log p (2*t) < r+1 := by
    by_cases hz : t = 0
    · simp [hz]
    · exact (Nat.log_lt_of_lt_pow (by omega) ht).trans (Nat.lt_succ_self _)
  have lo (i : ℕ) (hi : i ∈ Ico 1 (r+1)) : n % p^i = t % p^i := by
    have hir : i ≤ r := by have := (mem_Ico.mp hi).2; omega
    obtain ⟨s, hs⟩ := pow_dvd_pow p hir
    simp [n, hs, Nat.mul_assoc]
  have hi (j : ℕ) : p^(r+j) ≤ 2*(n % p^(r+j)) ↔ p^j ≤ 2*(q % p^j) := by
    let m := p^r
    let d := p^j
    have hm : 0 < m := pow_pos hp.pos _
    have hd : 0 < d := pow_pos hp.pos _
    have ha := Nat.mod_lt q hd
    have hlt : m*(q % d)+t < m*d := by
      have h := Nat.mul_le_mul_left m (show q % d + 1 ≤ d by omega)
      rw [Nat.mul_add, Nat.mul_one] at h
      change 2*t < m at ht
      omega
    have hmod : n % (m*d) = m*(q % d)+t := by
      conv_lhs => rw [show n=m*q+t from rfl, ← Nat.mod_add_div q d, Nat.mul_add]
      rw [show m*(q%d) + m*(d*(q/d)) + t = (m*(q%d)+t) + (m*d)*(q/d) by ring]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [pow_add]
    change m*d ≤ 2*(n % (m*d)) ↔ d ≤ 2*(q % d)
    rw [hmod]
    have hdis : 2*(m*(q%d)+t) = m*(2*(q%d))+2*t := by ring
    rw [hdis]
    constructor
    · intro h
      by_contra! hbad
      have h' := Nat.mul_le_mul_left m (show 2*(q%d)+1 ≤ d by omega)
      rw [Nat.mul_add, Nat.mul_one] at h'
      change 2*t < m at ht
      omega
    · intro h
      have h' := Nat.mul_le_mul_left m h
      omega
  change n.centralBinom.factorization p = _
  rw [val_carries hp hn, val_carries hp hq, val_carries hp htl]
  rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ r+1) (by omega : r+1 ≤ r+b)]
  have hlo : (∑ i ∈ Ico 1 (r+1), if p^i ≤ 2*(n % p^i) then 1 else 0) =
      ∑ i ∈ Ico 1 (r+1), if p^i ≤ 2*(t % p^i) then 1 else 0 := by
    exact Finset.sum_congr rfl fun i hi' => by rw [lo i hi']
  have hhi : (∑ i ∈ Ico (r+1) (r+b), if p^i ≤ 2*(n % p^i) then 1 else 0) =
      ∑ j ∈ Ico 1 b, if p^j ≤ 2*(q % p^j) then 1 else 0 := by
    rw [Nat.add_comm r 1, Nat.add_comm r b, ← Finset.sum_Ico_add]
    exact Finset.sum_congr rfl fun j _ => by simp only [hi j]
  rw [hlo, hhi, Nat.add_comm]


theorem OMA.solution : OMA.R_Erdos396_erdos_396_R38.H1 := by
  refine ⟨split_carries, ?_, ?_⟩
  · intro p r q hp
    simpa using split_carries p r q 0 hp (by simpa using pow_pos hp.pos r)
  · intro k n hkn h
    apply (Nat.factorization_le_iff_dvd (Nat.descFactorial_pos.mpr (by omega)).ne'
      (Nat.centralBinom_pos _).ne').1
    intro p
    by_cases hp : p.Prime
    · by_cases hd : p ∣ n.descFactorial (k+1)
      · rcases h p hp hd with ⟨r, hr, hval⟩ | hval
        · have e := split_carries p r (n / p^r) (n % p^r) hp hr
          rw [Nat.div_add_mod n (p^r)] at e
          omega
        · exact hval
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
