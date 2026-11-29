import OMAStatements.S_oeis_a398282

-- Problem: oeis-a398282
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a398282.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A398282

noncomputable def unitCRT {a b : ℕ} (h : a.Coprime b) :
    (ZMod (a * b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans .prodUnits

private theorem cardPrimeUnits {a : ℕ} (h : (a + 1).Prime) :
    Nat.card (ZMod (a + 1))ˣ = a := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime h]
  simp

private noncomputable def splitPrimeUnits {p a : ℕ}
    (h : p.Coprime a) (hF : (a + 1).Prime) (hQ : (p * a + 1).Prime) :
    (ZMod (p * a + 1))ˣ ≃* Multiplicative (ZMod p) × (ZMod (a + 1))ˣ := by
  letI := ZMod.isCyclic_units_prime hF
  letI := ZMod.isCyclic_units_prime hQ
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := Nat.card_zmod p
  letI : IsCyclic (Multiplicative (ZMod p) × (ZMod (a + 1))ˣ) :=
    Group.isCyclic_prod_iff.mpr ⟨inferInstance, inferInstance, by
      simpa only [hcard, cardPrimeUnits hF] using h⟩
  apply mulEquivOfCyclicCardEq
  rw [Nat.card_prod, hcard, cardPrimeUnits hQ, cardPrimeUnits hF]

private theorem crossCoprime {p f g : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : (p * 2 ^ f + 1).Prime) (hG : (2 ^ g + 1).Prime) :
    Nat.Coprime (p * 2 ^ f + 1) (2 ^ g + 1) := by
  apply (Nat.coprime_primes hq hG).mpr
  intro he
  have he' : p * 2 ^ f = 2 ^ g := by omega
  have hd : p ∣ 2 ^ g := ⟨2 ^ f, he'.symm⟩
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))

private noncomputable def pairUnits {p f g : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hF : (2 ^ f + 1).Prime) (hG : (2 ^ g + 1).Prime) (hq : (p * 2 ^ f + 1).Prime) :
    (ZMod ((p * 2 ^ f + 1) * (2 ^ g + 1)))ˣ ≃*
      Multiplicative (ZMod p) × ((ZMod (2 ^ f + 1))ˣ × (ZMod (2 ^ g + 1))ˣ) := by
  have hc := ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right f
  exact (unitCRT (crossCoprime hp hp2 hq hG)).trans
    (((splitPrimeUnits hc hF hq).prodCongr (.refl _)).trans .prodAssoc)

private theorem oddPair {p f g : ℕ} (hf : 0 < f) (hg : 0 < g) :
    Odd ((p * 2 ^ f + 1) * (2 ^ g + 1)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  apply Odd.mul
  · exact ⟨p * 2 ^ i, by rw [pow_succ]; ring⟩
  · exact ⟨2 ^ j, by rw [pow_succ]; ring⟩

private theorem pairTotient {p f g : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hQ : (p * 2 ^ f + 1).Prime) (hG : (2 ^ g + 1).Prime) :
    Nat.totient ((p * 2 ^ f + 1) * (2 ^ g + 1)) = p * 2 ^ (f + g) := by
  rw [Nat.totient_mul (crossCoprime hp hp2 hQ hG), Nat.totient_prime hQ,
    Nat.totient_prime hG, pow_add]
  simp only [Nat.add_sub_cancel]
  ac_rfl

private theorem unequalPairs {p a b : ℕ} (hp : 1 < p) (hab : a ≠ b) :
    (p * a + 1) * (b + 1) ≠ (p * b + 1) * (a + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  intro he
  have he' : k * a = k * b := by nlinarith only [he]
  exact hab (Nat.mul_left_cancel (by omega : 0 < k) he')

theorem largeFiber (p f g r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : 0 < f) (hg : 0 < g) (hfg : f ≠ g)
    (hF : (2 ^ f + 1).Prime) (hG : (2 ^ g + 1).Prime)
    (hQf : (p * 2 ^ f + 1).Prime) (hQg : (p * 2 ^ g + 1).Prime)
    (hr : f + g ≤ r) :
    ∃ m n : ℕ, m ≠ n ∧ Nat.totient m = p * 2 ^ r ∧
      Nat.totient n = p * 2 ^ r ∧ Nonempty ((ZMod m)ˣ ≃* (ZMod n)ˣ) := by
  let d := r - (f + g)
  let t := 2 ^ (d + 1)
  let u := (p * 2 ^ f + 1) * (2 ^ g + 1)
  let v := (p * 2 ^ g + 1) * (2 ^ f + 1)
  have hu : t.Coprime u := (oddPair (p := p) hf hg).coprime_two_left.pow_left _
  have hv : t.Coprime v := (oddPair (p := p) hg hf).coprime_two_left.pow_left _
  have huv : u ≠ v := unequalPairs hp.one_lt (fun h => hfg (Nat.pow_right_injective (by decide : 2 ≤ 2) h))
  have ht : 0 < t := by dsimp [t]; positivity
  have htφ : t.totient = 2 ^ d := by
    simp [t, Nat.totient_prime_pow_succ Nat.prime_two]
  have huφ : u.totient = p * 2 ^ (f + g) := pairTotient hp hp2 hQf hG
  have hvφ : v.totient = p * 2 ^ (f + g) := by
    simpa only [Nat.add_comm g f] using pairTotient hp hp2 hQg hF
  have he : 2 ^ d * (p * 2 ^ (f + g)) = p * 2 ^ r := by
    conv_rhs => rw [show r = d + (f + g) by dsimp [d]; omega, pow_add]
    ac_rfl
  refine ⟨t * u, t * v, fun h => huv (Nat.mul_left_cancel ht h), ?_, ?_, ?_⟩
  · rw [Nat.totient_mul hu, htφ, huφ, he]
  · rw [Nat.totient_mul hv, htφ, hvφ, he]
  · let e : (ZMod u)ˣ ≃* (ZMod v)ˣ :=
      (pairUnits hp hp2 hF hG hQf).trans
        (((MulEquiv.refl _).prodCongr .prodComm).trans (pairUnits hp hp2 hG hF hQg).symm)
    exact ⟨(unitCRT hu).trans (((MulEquiv.refl _).prodCongr e).trans (unitCRT hv).symm)⟩


def FermatIndex (f : ℕ) : Prop :=
  f = 1 ∨ f = 2 ∨ f = 4 ∨ f = 8 ∨ f = 16

theorem classifyFermat {F : ℕ} (hF : OMA.S_oeis_a398282.SmallFermatPrime F) :
    ∃ f, FermatIndex f ∧ F = 2 ^ f + 1 := by
  obtain ⟨_, i, rfl, hle⟩ := hF
  have hi : i ≤ 4 := by
    by_contra! h
    have hpow : (2 : ℕ) ^ (2 ^ 5 : ℕ) ≤ 2 ^ (2 ^ i : ℕ) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)
    norm_num at hpow
    omega
  refine ⟨2 ^ i, ?_, rfl⟩
  unfold FermatIndex
  interval_cases i <;> decide

theorem onlyFirst {p f : ℕ} (hp : p.Prime) (hf : FermatIndex f)
    (hq : (p * 2 ^ f + 1).Prime) (hmod : p % 3 = 2) : f = 1 := by
  have hp' := hp.two_le
  by_contra hn
  have hd : 3 ∣ p * 2 ^ f + 1 := by
    rcases hf with h | h | h | h | h <;> subst f <;> norm_num at * <;> omega
  have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
  rcases hf with h | h | h | h | h <;> subst f <;> norm_num at heq <;> omega

theorem extractPrime {p m r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hmod : p % 3 ≠ 2)
    (hr : 0 < r) (hm : m.totient = p * 2 ^ r) :
    ∃ b, 0 < b ∧ b ≤ r ∧ (p * 2 ^ b + 1).Prime := by
  by_cases hp3 : p = 3
  · subst p
    exact ⟨1, by decide, hr, by decide⟩
  have hm1 : p % 3 = 1 := by
    by_contra h
    have hd : 3 ∣ p := by omega
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  have hn : ¬ p ∣ m := by
    intro hd
    have hd' := Nat.totient_dvd_of_dvd hd
    rw [Nat.totient_prime hp, hm] at hd'
    have h3 : 3 ∣ p - 1 := by omega
    rcases Nat.prime_three.dvd_mul.mp (h3.trans hd') with h | h
    · omega
    · have := Nat.prime_three.dvd_of_dvd_pow h
      omega
  have hd : p ∣ m.totient := hm ▸ dvd_mul_right p (2 ^ r)
  have allDvd := dvd_mul_of_dvd_left hd (∏ q ∈ m.primeFactors, q)
  rw [Nat.totient_mul_prod_primeFactors] at allDvd
  have hprod := (hp.dvd_mul.mp allDvd).resolve_left hn
  obtain ⟨q, hqm, hq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q - 1)).mp hprod
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hdiv := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hqm)
  rw [Nat.totient_prime hqp, hm] at hdiv
  obtain ⟨c, hc⟩ := hq
  rw [hc] at hdiv
  obtain ⟨b, hbr, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (Nat.dvd_of_mul_dvd_mul_left hp.pos hdiv)
  have he : q = p * 2 ^ b + 1 := by have := hqp.two_le; omega
  refine ⟨b, ?_, hbr, he ▸ hqp⟩
  by_contra! h
  have hb : b = 0 := by omega
  rw [hb] at he
  simp only [pow_zero, mul_one] at he
  have hpo := hp.odd_of_ne_two hp2
  have hqo := hqp.odd_of_ne_two (by have := hp.two_le; omega)
  obtain ⟨a, ha⟩ := hpo
  obtain ⟨c, hc⟩ := hqo
  omega

def OddRange (j : ℕ) : Prop :=
  ∀ d < j, ∃ k : ℕ, Odd k ∧ k.totient = 2 ^ d

theorem extendRange {j : ℕ} (hj : 0 < j) (hF : (2 ^ j + 1).Prime)
    (h : OddRange j) : OddRange (j + j) := by
  intro d hd
  by_cases hlt : d < j
  · exact h d hlt
  obtain ⟨k, hk, hphi⟩ := h (d-j) (by omega)
  have hcop : (2 ^ j + 1).Coprime k := by
    apply hF.coprime_iff_not_dvd.mpr
    intro hdiv
    have hbad := Nat.totient_dvd_of_dvd hdiv
    simp only [Nat.totient_prime hF, Nat.add_sub_cancel, hphi] at hbad
    have hle := Nat.le_of_dvd (by positivity) hbad
    have hstrict : (2 : ℕ) ^ (d-j) < 2 ^ j := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have htwo : 1 < (2 : ℕ) ^ j := one_lt_pow₀ (by decide) hj.ne'
  refine ⟨(2 ^ j + 1) * k, (hF.odd_of_ne_two (by omega)).mul hk, ?_⟩
  rw [Nat.totient_mul hcop, Nat.totient_prime hF, Nat.add_sub_cancel, hphi, ← pow_add]
  congr 1
  omega

set_option maxRecDepth 12000 in
theorem oddRange32 : OddRange 32 := by
  have h1 : OddRange 1 := by
    intro d hd
    have : d = 0 := by omega
    exact ⟨1, by decide, by simp [this]⟩
  have h2 := extendRange (j := 1) (by decide) (by decide) h1
  have h4 := extendRange (j := 2) (by decide) (by decide) h2
  have h8 := extendRange (j := 4) (by decide) (by decide) h4
  have h16 := extendRange (j := 8) (by decide) (by decide) h8
  exact extendRange (j := 16) (by decide) (by change Nat.Prime 65537; norm_num) h16

theorem smallFiber {p r b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hb : 0 < b)
    (hbr : b ≤ r) (hsmall : r - b < 32) (hq : (p * 2 ^ b + 1).Prime) :
    ∃ m n : ℕ, m ≠ n ∧ m.totient = p * 2 ^ r ∧ n.totient = p * 2 ^ r ∧
      Nonempty ((ZMod m)ˣ ≃* (ZMod n)ˣ) := by
  let q := p * 2 ^ b + 1
  obtain ⟨k, hk, hphi⟩ := oddRange32 (r-b) hsmall
  have hcop : q.Coprime k := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    have hbad := Nat.totient_dvd_of_dvd hd
    rw [Nat.totient_prime hq, hphi] at hbad
    have hpq : p ∣ q - 1 := by simp [q]
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (hpq.trans hbad)))
  have htwo : 1 < (2 : ℕ) ^ b := one_lt_pow₀ (by decide) hb.ne'
  have hodd : Odd (q * k) :=
    (hq.odd_of_ne_two (by have := hp.two_le; nlinarith)).mul hk
  have hcard : (q*k).totient = p * 2 ^ r := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hq, hphi]
    simp only [Nat.add_sub_cancel, mul_assoc, ← pow_add, Nat.add_sub_of_le hbr]
  refine ⟨q*k, 2*(q*k), ?_, hcard, (Nat.totient_two_mul_of_odd hodd).trans hcard, ?_⟩
  · obtain ⟨a, ha⟩ := hodd
    omega
  · have e := unitCRT (Nat.coprime_two_left.mpr hodd)
    exact ⟨(e.trans MulEquiv.uniqueProd).symm⟩

end A398282

theorem OMA.solution : type_of% @OMA.S_oeis_a398282.main := by
  intro p F G hp hF hG hne hQf hQg r hr hpre
  have hFp := hF.1
  have hGp := hG.1
  obtain ⟨f, hf, rfl⟩ := A398282.classifyFermat hF
  obtain ⟨g, hg, rfl⟩ := A398282.classifyFermat hG
  simp only [Nat.add_sub_cancel] at hQf hQg
  have hfg : f ≠ g := by
    rintro rfl
    exact hne rfl
  have hmod : p % 3 ≠ 2 := by
    intro he
    exact hfg ((A398282.onlyFirst hp hf hQf he).trans (A398282.onlyFirst hp hg hQg he).symm)
  have hp2 : p ≠ 2 := by omega
  by_cases hlarge : f + g ≤ r
  · apply A398282.largeFiber p f g r hp hp2 _ _ hfg hFp hGp hQf hQg hlarge
    · unfold A398282.FermatIndex at hf
      omega
    · unfold A398282.FermatIndex at hg
      omega
  · obtain ⟨m, hm⟩ := hpre
    obtain ⟨b, hb, hbr, hq⟩ := A398282.extractPrime hp hp2 hmod hr hm
    apply A398282.smallFiber hp hp2 hb hbr _ hq
    unfold A398282.FermatIndex at hf hg
    omega
