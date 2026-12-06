import OMAReductions.R_oeis_a339883_R1_H2_R2


namespace TotientSquarefreeCertificate

open FourEqualTotients

/-- A squarefree odd composite with totient indivisible by eight has exactly
two prime divisors. Both are 3 modulo 4. -/
lemma squarefree_pair {n : ℕ} (hn : 1<n) (ho : Odd n) (hs : Squarefree n)
    (hc : ¬n.Prime) (h8 : ¬8 ∣ n.totient) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p%4=3 ∧ q%4=3 ∧
      n=p*q ∧ n.totient=(p-1)*(q-1) := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨m,hm⟩ := Nat.minFac_dvd n
  change n=p*m at hm
  have hs' : Squarefree (p*m) := hm ▸ hs
  have hcop := Nat.coprime_of_squarefree_mul hs'
  have hm1 : 1 < m := by
    by_contra! h
    interval_cases m <;> simp_all
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t,ht⟩ := Nat.minFac_dvd m
  change m=q*t at ht
  have hmφ : n.totient=(p-1)*m.totient := by rw [hm,Nat.totient_mul hcop,Nat.totient_prime hp]
  have hmodd := Nat.odd_mul.mp (hm ▸ ho)
  have htodd := Nat.odd_mul.mp (ht ▸ hmodd.2)
  have hp2 := Nat.odd_iff.mp hmodd.1
  have hq2 := Nat.odd_iff.mp htodd.1
  have hp3 := hp.two_le
  have hq3 := hq.two_le
  have hcop2 := Nat.coprime_of_squarefree_mul (ht ▸ hs'.of_mul_right)
  have ht1 : t=1 := by
    by_contra ht1
    have ht2 : 2 < t := by have := Nat.odd_iff.mp htodd.2; omega
    obtain ⟨a,ha⟩ : 2 ∣ p-1 := by omega
    obtain ⟨b,hb⟩ : 2 ∣ q-1 := by omega
    obtain ⟨c,hc'⟩ := even_iff_two_dvd.mp (Nat.totient_even ht2)
    apply h8
    rw [hmφ,ht,Nat.totient_mul hcop2,Nat.totient_prime hq,ha,hb,hc']
    exact ⟨a*b*c,by ring⟩
  have hmq : m=q := by simpa [ht1] using ht
  rw [hmq,Nat.totient_prime hq] at hmφ
  have odd_res {u v : ℕ} (hu : 2≤u) (hv : 2≤v) (huo : u%2=1) (hvo : v%2=1)
      (h : ¬8∣(u-1)*(v-1)) : u%4=3 := by
    by_contra hh
    obtain ⟨a,ha⟩ : 4∣u-1 := by omega
    obtain ⟨b,hb⟩ : 2∣v-1 := by omega
    exact h ⟨a*b,by rw [ha,hb]; ring⟩
  rw [hmφ] at h8
  exact ⟨p,q,hp,hq,odd_res hp3 hq3 hp2 hq2 h8,
    odd_res hq3 hp3 hq2 hp2 (by rwa [Nat.mul_comm]),hmq ▸ hm,hmφ⟩

lemma common_residue {n : ℕ} (hn : 1<n) (ho : Odd n) (hs : Squarefree n)
    (hc : ¬n.Prime) (h8 : ¬8∣n.totient) : n%8 = (6*(n.totient/4)+3)%8 := by
  obtain ⟨p,q,_,_,hp,hq,hn',hf⟩ := squarefree_pair hn ho hs hc h8
  obtain ⟨a,ha⟩ : ∃ a, p=4*a+3 := ⟨p/4,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, q=4*b+3 := ⟨q/4,by omega⟩
  rw [hf,hn',ha,hb]
  have H (c : ℕ) : 4*c+3-1=4*c+2 := by omega
  rw [H,H,show (4*a+2)*(4*b+2)=4*(4*a*b+2*a+2*b+1) by ring,
    Nat.mul_div_cancel_left _ (by decide : 0<4)]
  ring_nf
  omega

theorem at_most_one_squarefree {x : ℕ} (h : OMA.S_oeis_a339883.IsStart x) (ho : Odd x) (h8 : ¬8∣x.totient)
    (i j : Fin 4) (hi : Squarefree (x+6*i.val)) (hj : Squarefree (x+6*j.val)) : i=j := by
  have hlarge := one_lt_start h
  have eqn (t : Fin 4) (hs : Squarefree (x+6*t.val)) :
      (x+6*t.val)%8=(6*(x.totient/4)+3)%8 := by
    rw [← totient_at h t] at h8 ⊢
    exact common_residue (by omega) (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ho; omega))
      hs (composite_at h t) h8
  have he := (eqn i hi).trans (eqn j hj).symm
  apply Fin.ext
  omega

end TotientSquarefreeCertificate

theorem OMA.solution : OMA.R_oeis_a339883_R1_H2_R2.H1 := by
  intro x h ho h8 i j hi hj
  exact TotientSquarefreeCertificate.at_most_one_squarefree h ho h8 i j hi hj
