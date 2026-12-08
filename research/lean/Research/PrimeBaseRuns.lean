import Research.BoundedBaseObstruction

/-! Exponent intervals on which all bounded bases fail in OEIS A283450. -/

namespace PrimeBaseRuns
open Finset

/-- Even when a prime dividing the base divides the polynomial value as well,
the latter has a prime divisor outside the base. -/
theorem outside_divisor (a h : ℕ) (ha : 2 ≤ a) (hh : 2 ≤ h) :
    ∃ q, q.Prime ∧ a.Coprime q ∧ q ∣ h*(a^h-1)+1 := by
  let v := h*(a^h-1)+1
  let g := Nat.gcd v (a^h)
  have hv : 0 < v := Nat.succ_pos _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hv
  have hp : h < a^h := Nat.lt_pow_self (by omega)
  have hrestore : v + (h-1) = h * a^h := by
    dsimp [v]
    rw [Nat.mul_sub, Nat.mul_one]
    have hm := Nat.mul_le_mul_left h (show 1 ≤ a^h by omega)
    omega
  have hgv : g ∣ v := Nat.gcd_dvd_left _ _
  have hga : g ∣ a^h := Nat.gcd_dvd_right _ _
  have hdiff : g ∣ h-1 := (Nat.dvd_add_iff_right hgv).mpr
    (hrestore ▸ dvd_mul_of_dvd_right hga h)
  have hsmall : g ≤ h-1 := Nat.le_of_dvd (by omega) hdiff
  have vlarge : g < v := by
    have hm := Nat.mul_le_mul_left h (show 1 ≤ a^h-1 by omega)
    dsimp [v]
    omega
  have hvq : v/g*g = v := Nat.div_mul_cancel hgv
  have hneq : v/g ≠ 1 := by intro e; rw [e,one_mul] at hvq; omega
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hneq
  refine ⟨q,hq,?_, hqd.trans (Nat.div_dvd_of_dvd hgv)⟩
  apply Nat.Coprime.symm
  apply hq.coprime_iff_not_dvd.mpr
  intro hqa
  have hc : (v/g).Coprime (a^h/g) := Nat.coprime_div_gcd_div_gcd hg
  have hcop : q.Coprime (a^h/g) := Nat.Coprime.of_dvd_left hqd hc
  have hpow : q^h ∣ g * (a^h/g) := by
    rw [Nat.mul_div_cancel' hga]
    exact pow_dvd_pow_of_dvd hqa h
  have hd : q^h ∣ g := (hcop.pow_left h).dvd_of_dvd_mul_right hpow
  have hl := Nat.le_of_dvd hg hd
  have he : h < q^h := Nat.lt_pow_self hq.one_lt
  omega

#print axioms outside_divisor
/-- For every rectangle of bounded bases and consecutive exponent offsets, one
arithmetic progression of starts makes every entry composite. Each entry has
a fixed prime divisor throughout the progression. -/
theorem rectangular_obstructions (B L : ℕ) :
    ∃ M > 0, ∀ a, 2 ≤ a → a ≤ B → ∀ j < L, ∃ q, q.Prime ∧
      ∀ t ≥ 1, let n := 2 + t*M + j
               q ∣ n*(a^n-1)+1 ∧ q < n*(a^n-1)+1 := by
  classical
  let R := (Icc 2 B) ×ˢ range L
  let q (x : ℕ × ℕ) := if e : 2 ≤ x.1 then
    (outside_divisor x.1 (2+x.2) e (by omega)).choose else 2
  have cert (x : ℕ × ℕ) (hx : x ∈ R) :
      (q x).Prime ∧ x.1.Coprime (q x) ∧ q x ∣ (2+x.2)*(x.1^(2+x.2)-1)+1 := by
    have hx' := (mem_Icc.mp (mem_product.mp hx).1).1
    simpa only [q,dif_pos hx'] using (outside_divisor x.1 (2+x.2) hx' (by omega)).choose_spec
  let M := ∏ x ∈ R, q x * (q x).totient
  have hpos : 0 < M := prod_pos fun x hx =>
    Nat.mul_pos (cert x hx).1.pos (Nat.totient_pos.mpr (cert x hx).1.pos)
  refine ⟨M,hpos,fun a ha hB j hj => ?_⟩
  let x := (a,j)
  have hx : x ∈ R := mem_product.mpr ⟨mem_Icc.mpr ⟨ha,hB⟩,mem_range.mpr hj⟩
  obtain ⟨hq,hcop,hd⟩ := cert x hx
  refine ⟨q x,hq,fun t ht => ?_⟩
  have hprod : q x * (q x).totient ∣ t*M :=
    (dvd_prod_of_mem (fun y : ℕ × ℕ => q y * (q y).totient) hx).trans (dvd_mul_left M t)
  have hv := BoundedBaseObstruction.anchor_divides (by omega : 0 < a) hcop hd
    ((dvd_mul_right _ _).trans hprod) ((dvd_mul_left _ _).trans hprod)
  have inc : 0 < t*M := Nat.mul_pos ht hpos
  have hlt := BoundedBaseObstruction.value_strict_exp ha (show 0 < 2+j by omega)
    (show 2+j < 2+j+t*M by omega)
  have hqle := Nat.le_of_dvd (by positivity : 0 < (2+j)*(a^(2+j)-1)+1) hd
  change q x ∣ (2+t*M+j)*(a^(2+t*M+j)-1)+1 ∧ q x < (2+t*M+j)*(a^(2+t*M+j)-1)+1
  rw [show 2+t*M+j=2+j+t*M by omega]
  exact ⟨hv, hqle.trans_lt hlt⟩

/-- When a prime witness exists at each exponent, all witnesses exceed B
throughout arbitrarily long periodically recurring runs. -/
theorem witness_gaps (B L : ℕ) :
    ∃ M > 0, ∀ t ≥ 1, ∀ j < L, ∀ p : ℕ, p.Prime →
      (let n := 2+t*M+j; (n*(p^n-1)+1).Prime) → B < p := by
  obtain ⟨M,hM,h⟩ := rectangular_obstructions B L
  refine ⟨M,hM,fun t ht j hj p hp hprime => ?_⟩
  by_contra! hB
  obtain ⟨q,hq,hqv⟩ := h p hp.two_le hB j hj
  obtain ⟨hd,hlt⟩ := hqv t ht
  rcases (Nat.dvd_prime hprime).mp hd with he|he
  · exact hq.ne_one he
  · exact hlt.ne he

#print axioms rectangular_obstructions
#print axioms witness_gaps

end PrimeBaseRuns
