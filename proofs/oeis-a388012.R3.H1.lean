import OMAReductions.R_oeis_a388012_R3

-- Credit: @magnusbjorklof


open ArithmeticFunction Finset
namespace AbundancyFermat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8690e791f79bbe0383c1ed9409c1a44fc93ba806/proofs/oeis-a246907.R1.H1.R2.H1.lean#L9-L35 (via LTS Wiki)
theorem geom_valuation {p q d : ℕ} (hp : p.Prime) (po : Odd p) (hq : 1 < q)
    (dn : d ≠ 0) (cop : d.Coprime (p-1)) :
    (∑ i ∈ range d, q^i).factorization p =
      if q ≡ 1 [MOD p] then d.factorization p else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  split_ifs with h
  · have sub := (Nat.modEq_iff_dvd' hq.le).mp h.symm
    have nd : ¬ p ∣ q := fun dv => hp.not_dvd_one ((h.dvd_iff dvd_rfl).mp dv)
    have lift := padicValNat.pow_sub_pow (p := p) po hq sub nd dn
    rw [one_pow,← geom_sum_mul_of_one_le hq.le,padicValNat.mul
      (geom_sum_pos (Nat.zero_le q) dn).ne' (Nat.sub_ne_zero_of_lt hq)] at lift
    rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp]
    omega
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro dv
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    simp only [Nat.cast_sum,Nat.cast_pow] at z
    have gm := geom_sum_mul (q : ZMod p) d
    rw [z,zero_mul,eq_comm,sub_eq_zero] at gm
    have nz : (q : ZMod p) ≠ 0 := fun eq => by rw [eq,zero_pow dn] at gm; exact zero_ne_one gm
    have ord := Nat.eq_one_of_dvd_coprimes cop (orderOf_dvd_of_pow_eq_one gm)
      (ZMod.orderOf_dvd_card_sub_one nz)
    exact h ((ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using orderOf_eq_one_iff.mp ord))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8690e791f79bbe0383c1ed9409c1a44fc93ba806/proofs/oeis-a246907.R1.H1.R2.H1.lean#L64-L74 (via LTS Wiki)
theorem square_valuation {s p t : ℕ} (hs : s ≠ 0) (hp : p.Prime) (po : Odd p)
    (twoPower : p-1=2^t) :
    (sigma 1 (s^2)).factorization p =
      ∑ q ∈ s.primeFactors, if q ≡ 1 [MOD p] then (2*s.factorization q+1).factorization p else 0 := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hs)]
  simp only [Nat.primeFactors_pow s (by decide : (2:ℕ)≠0),Nat.factorization_pow,
    Finsupp.smul_apply,nsmul_eq_mul,mul_one]
  rw [Nat.factorization_prod_apply]
  · apply sum_congr rfl
    intro q hq
    apply geom_valuation hp po (Nat.prime_of_mem_primeFactors hq).one_lt (by omega)
    rw [twoPower]
    exact (Odd.coprime_two_right (show Odd (2*s.factorization q+1) from ⟨_,rfl⟩)).pow_right _
  · exact fun q _ => (geom_sum_pos (Nat.zero_le q) (Nat.succ_ne_zero _)).ne'

theorem balance {s p t : ℕ} (hs : s ≠ 0) (hp : p.Prime) (po : Odd p) (tw : p-1=2^t)
    (eq : 3*sigma 1 (s^2)=5*s^2) :
    (if p=3 then 1 else 0) +
      (∑ q ∈ s.primeFactors, if q ≡ 1 [MOD p] then (2*s.factorization q+1).factorization p else 0) =
    (if p=5 then 1 else 0) + 2*s.factorization p := by
  have pos := (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero 2 hs)).ne'
  have e := congrArg (fun n : ℕ => n.factorization p) eq
  change (3*sigma 1 (s^2)).factorization p = (5*s^2).factorization p at e
  rw [Nat.factorization_mul (by decide) pos,Nat.factorization_mul (by decide) (pow_ne_zero _ hs),
    Finsupp.add_apply,Finsupp.add_apply,square_valuation hs hp po tw,Nat.factorization_pow,
    Finsupp.smul_apply,nsmul_eq_mul,Nat.Prime.factorization (by decide : Nat.Prime 3),
    Nat.Prime.factorization (by decide : Nat.Prime 5)] at e
  simpa [Finsupp.single_apply,eq_comm] using e

private theorem one_summand (S : Finset ℕ) (f : ℕ → ℕ) (one : ∑ q ∈ S, f q = 1) :
    ∃ r ∈ S, f r=1 ∧ ∀ q ∈ S, q ≠ r → f q=0 := by
  obtain ⟨r,hr,pos⟩ : ∃ r ∈ S, 0 < f r := by
    by_contra! h
    have z := sum_eq_zero fun q hq => Nat.eq_zero_of_le_zero (h q hq)
    omega
  have split := add_sum_erase S f hr
  rw [one] at split
  refine ⟨r,hr,by omega,?_⟩
  intro q hq ne
  have le := single_le_sum (f := f) (fun i _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,hq⟩)
  omega

theorem unique_five {s : ℕ} (hs : s ≠ 0) (skip : ¬ 5 ∣ s) (eq : 3*sigma 1 (s^2)=5*s^2) :
    ∃ r ∈ s.primeFactors, r ≡ 1 [MOD 5] ∧ (2*s.factorization r+1).factorization 5=1 ∧
      ∀ q ∈ s.primeFactors, q≠r → q ≡ 1 [MOD 5] → ¬ 5 ∣ (2*s.factorization q+1) := by
  let f (q : ℕ) := if q ≡ 1 [MOD 5] then (2*s.factorization q+1).factorization 5 else 0
  have one := balance (p := 5) (t := 2) hs (by decide) (by decide) (by decide) eq
  have hsum : ∑ q ∈ s.primeFactors, f q = 1 := by
    simpa [f,Nat.factorization_eq_zero_of_not_dvd skip] using one
  obtain ⟨r,hr,fr,rest⟩ := one_summand _ _ hsum
  by_cases cong : r ≡ 1 [MOD 5]
  · refine ⟨r,hr,cong,by simpa [f,cong] using fr,?_⟩
    intro q hq ne hmod dv
    have zero := rest q hq ne
    have pos := Nat.prime_five.factorization_pos_of_dvd (by omega : 2*s.factorization q+1 ≠ 0) dv
    simp [f,hmod] at zero
    omega
  · simp [f,cong] at fr

theorem geom_dvd_of_length_dvd (r : ℕ) {d n : ℕ} (dv : d ∣ n) :
    (∑ i ∈ range d, r^i) ∣ ∑ i ∈ range n, r^i := by
  obtain ⟨t,rfl⟩ := dv
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,sum_range_add]
    apply dvd_add ih
    simp only [pow_add,← mul_sum]
    exact dvd_mul_left _ _

theorem component_dvd {s r : ℕ} (hs : s≠0) (hr : r ∈ s.primeFactors) :
    (∑ i ∈ range (2*s.factorization r+1), r^i) ∣ sigma 1 (s^2) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hs)]
  simp only [Nat.primeFactors_pow s (by decide : (2:ℕ)≠0),Nat.factorization_pow,
    Finsupp.smul_apply,nsmul_eq_mul,mul_one]
  exact dvd_prod_of_mem _ hr

theorem second_five {s r : ℕ} (hs : s≠0) (eq : 3*sigma 1 (s^2)=5*s^2)
    (hr : r ∈ s.primeFactors) (cong : r ≡ 1 [MOD 5]) (length : 5 ∣ 2*s.factorization r+1) :
    ∃ q ∈ s.primeFactors, q≠r ∧ q ≡ 1 [MOD 5] ∧ q ∣ (∑ i ∈ range 5, r^i) := by
  let P := ∑ i ∈ range 5, r^i
  have rp := Nat.prime_of_mem_primeFactors hr
  have val := geom_valuation (p := 5) (q := r) (d := 5) Nat.prime_five
    (by decide) rp.one_lt (by decide) (by decide)
  rw [if_pos cong,Nat.Prime.factorization_self Nat.prime_five] at val
  change P.factorization 5=1 at val
  have large : 5 < P := by
    dsimp [P]
    simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one]
    have := rp.two_le
    nlinarith [Nat.one_le_pow 2 r rp.pos, Nat.one_le_pow 3 r rp.pos, Nat.one_le_pow 4 r rp.pos]
  have five : 5 ∣ P := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at val
    omega
  obtain ⟨u,hu⟩ := five
  have u2 : 1 < u := by omega
  obtain ⟨q,qp,qu⟩ := Nat.exists_prime_and_dvd u2.ne'
  have q5 : q ≠ 5 := by
    rintro rfl
    have dv : 5^2 ∣ P := hu ▸ Nat.mul_dvd_mul_left 5 qu
    have b := (Nat.prime_five.pow_dvd_iff_le_factorization (by omega : P≠0)).mp dv
    omega
  have qP : q ∣ P := qu.trans (hu ▸ dvd_mul_left u 5)
  have ds := qP.trans ((geom_dvd_of_length_dvd r length).trans (component_dvd hs hr))
  have right : q ∣ 5*s^2 := eq ▸ dvd_mul_of_dvd_right ds 3
  have qs := qp.dvd_of_dvd_pow ((qp.dvd_mul.mp right).resolve_left fun h => q5
    ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_five).mp h))
  let : Fact q.Prime := ⟨qp⟩
  have z := (ZMod.natCast_eq_zero_iff P q).mpr qP
  change ((∑ i ∈ range 5, r^i : ℕ):ZMod q)=0 at z
  simp only [Nat.cast_sum,Nat.cast_pow] at z
  have power := geom_sum_mul (r:ZMod q) 5
  rw [z,zero_mul,eq_comm,sub_eq_zero] at power
  have nonzero : (r:ZMod q) ≠ 0 := by rintro h; simp [h] at power
  have neone : (r:ZMod q) ≠ 1 := by
    intro h
    simp only [h,one_pow,sum_const,card_range,nsmul_one] at z
    exact q5 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_five).mp ((ZMod.natCast_eq_zero_iff 5 q).mp z))
  have ord := (Nat.dvd_prime Nat.prime_five).mp (orderOf_dvd_of_pow_eq_one power)
  have ord5 := ord.resolve_left fun h => neone (orderOf_eq_one_iff.mp h)
  have dv := ZMod.orderOf_dvd_card_sub_one nonzero
  rw [ord5] at dv
  refine ⟨q,Nat.mem_primeFactors.mpr ⟨qp,qs,hs⟩,?_,((Nat.modEq_iff_dvd' qp.one_le).mpr dv).symm,qP⟩
  rintro rfl
  exact nonzero (ZMod.natCast_self q)

end AbundancyFermat

theorem OMA.solution : OMA.R_oeis_a388012_R3.H1 := by
  intro s nz skip eq
  refine ⟨fun p t hp po tw => AbundancyFermat.balance nz hp po tw eq,?_⟩
  obtain ⟨r,hr,one,val,others⟩ := AbundancyFermat.unique_five nz skip eq
  have dv : 5 ∣ 2*s.factorization r+1 := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at val
    omega
  exact ⟨r,hr,one,val,others,AbundancyFermat.second_five nz eq hr one dv⟩
