import FormalConjectures.OEIS.«191004»

/-!
# Separating Goldbach mass and Jacobi correlations
Credit: @Zihanbubu
The empty character gives the ordinary count. No local zero occurs,
so nonempty products measure the bias on the sign cube.
-/
namespace OMA.R_OeisA191004_conjecture_3_R2

def H1 : Prop :=
  ∀ m : ℕ, 8 < m → Even m →
    ((Finset.Icc 3 (m / 2)).filter fun q => q.Prime ∧ Odd q ∧ (m-q).Prime).Nonempty

/-- One-sided bound, relative to the number of ordinary pairs. The
sum is over all nonempty sets of prime divisors, not singletons only. -/
def H2 : Prop :=
  ∀ m : ℕ, 8 < m → Even m → m ∉ ({32,152} : Finset ℕ) →
    let G := (Finset.Icc 3 (m / 2)).filter fun q => q.Prime ∧ Odd q ∧ (m-q).Prime
    let D := (m+1).primeFactors;
    -((Nat.sqrt m : ℤ) * (G.card : ℤ)) ≤ ((Nat.sqrt m : ℤ) + 1) * (∑ S ∈ D.powerset.erase ∅, ∑ q ∈ G,
      ∏ r ∈ S, jacobiSym (((q+1)/2 : ℕ) : ℤ) r)

lemma unit_sign {m q r : ℕ} (he : Even m) (ho : Odd q)
    (hp : (m-q).Prime) (hq : q ≤ m/2) (hr : r ∈ (m+1).primeFactors) :
    jacobiSym (((q+1)/2 : ℕ) : ℤ) r = 1 ∨ jacobiSym (((q+1)/2 : ℕ) : ℤ) r = -1 := by
  apply jacobiSym.eq_one_or_neg_one
  have pr := Nat.prime_of_mem_primeFactors hr
  have hco : Nat.Coprime r ((q+1)/2) := by
    apply pr.coprime_iff_not_dvd.mpr
    intro hd
    obtain ⟨k,hk⟩ := ho
    obtain ⟨l,hl⟩ := he
    have hdq : r ∣ q+1 := by
      have eq : q+1 = (q+1)/2 * 2 := by omega
      rw [eq]; exact dvd_mul_of_dvd_left hd _
    have hdp : r ∣ m-q := by
      have eq : m-q = (m+1)-(q+1) := by omega
      rw [eq]; exact Nat.dvd_sub (Nat.dvd_of_mem_primeFactors hr) hdq
    have hpr := (Nat.dvd_prime hp).mp hdp
    have hr2 := pr.two_le
    have le := Nat.le_of_dvd (by omega : 0 < q+1) hdq
    have hlt : q+1 < 2*r := by omega
    obtain ⟨b,hb⟩ := hdq
    rcases b with _|(_|b)
    · simp at hb
    · simp only [Nat.zero_add,mul_one] at hb; omega
    · change q+1 = r*(b+2) at hb
      have hh := Nat.mul_le_mul_left r (by omega : 2 ≤ b+2)
      rw [mul_comm r 2] at hh
      omega
  simpa only [Int.gcd, Int.natAbs_natCast] using hco.symm.gcd_eq_one

lemma correlation (K : ℕ) (D G : Finset ℕ) (χ : ℕ → ℕ → ℤ)
    (hs : ∀ q ∈ G, ∀ r ∈ D, χ q r = 1 ∨ χ q r = -1)
    (hne : G.Nonempty)
    (hb : -((K : ℤ) * (G.card : ℤ)) ≤ ((K : ℤ) + 1) * (∑ S ∈ D.powerset.erase ∅,
      ∑ q ∈ G, ∏ r ∈ S, χ q r)) :
    ∃ q ∈ G, ∀ r ∈ D, χ q r = 1 := by
  by_contra! h
  have hz : (∑ S ∈ D.powerset, ∑ q ∈ G, ∏ r ∈ S, χ q r) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro q hq
    rw [← Finset.prod_one_add]
    obtain ⟨r,hr,hbad⟩ := h q hq
    apply Finset.prod_eq_zero hr
    rw [(hs q hq r hr).resolve_left hbad]
    norm_num
  rw [← Finset.add_sum_erase _ _ (show (∅ : Finset ℕ) ∈ D.powerset by simp)] at hz
  simp only [Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one] at hz
  have := Finset.card_pos.mpr hne
  have hp : (0:ℤ) < G.card := by exact_mod_cast this
  rw [show (∑ S ∈ D.powerset.erase ∅, ∑ q ∈ G, ∏ r ∈ S, χ q r) = -(G.card : ℤ) by linarith] at hb
  linarith

theorem main : H1 → H2 → type_of% @OeisA191004.conjecture_3 := by
  intro ordinary corr m hm he hx
  let G := (Finset.Icc 3 (m / 2)).filter fun q => q.Prime ∧ Odd q ∧ (m-q).Prime
  obtain ⟨q,hq,hgood⟩ := correlation (Nat.sqrt m) (m+1).primeFactors G
    (fun q r => jacobiSym (((q+1)/2 : ℕ) : ℤ) r)
    (by
      intro q hq r hr
      obtain ⟨hi,_,ho,hp⟩ := Finset.mem_filter.mp hq
      exact unit_sign he ho hp (Finset.mem_Icc.mp hi).2 hr)
    (ordinary m hm he) (corr m hm he hx)
  obtain ⟨hi,hq',_,hp⟩ := Finset.mem_filter.mp hq
  have hl := (Finset.mem_Icc.mp hi).2
  exact ⟨m-q,q,hp,hq',by omega,hl,hgood⟩

end OMA.R_OeisA191004_conjecture_3_R2
