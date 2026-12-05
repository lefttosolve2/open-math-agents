import OMAReductions.R_oeis_a236308_R1_H1_R2

-- Step oeis-a236308.R1.H1.R2.H1: hypothesis H1 of reduction oeis-a236308.R1.H1.R2
-- Credit: @markgoho

namespace OMA.A236308

def cat (q : ℕ) : ℕ := (2 * q).factorial / (q.factorial * (q + 1).factorial)

lemma cat_eq (q : ℕ) : catalan q = cat q := by
  rw [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_factorial_div_factorial (by omega), cat,
    show 2 * q - q = q by omega, Nat.div_div_eq_div_mul, Nat.factorial_succ]
  congr 1
  ring

lemma card_filter_range (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range n).filter P).card = ((List.range n).filter (fun k : ℕ => decide (P k))).length :=
  rfl

def tot (n : ℕ) : ℕ := ((List.range n).filter (fun a : ℕ => decide (n.Coprime a))).length

lemma tot_eq (n : ℕ) : n.totient = tot n := by
  rw [Nat.totient_eq_card_coprime]
  exact card_filter_range _ _

def R (p : ℕ) : List ℕ :=
  (List.range p).filter (fun r : ℕ => decide (r ∣ p - 1 ∧ r ≠ 2 ∧ r.Prime))

def good (p q : ℕ) : Bool :=
  (R p).all (fun r : ℕ => decide ((cat q % p) ^ ((p - 1) / r) % p ≠ 1))

def chk (p : ℕ) : Bool :=
  decide (((List.range p).filter (fun q : ℕ => decide (2 * q < p ∧ q.Prime))).length * tot (p - 1) ≤
    (p - 1) * ((List.range p).filter
      (fun q : ℕ => decide ((2 * q < p ∧ q.Prime) ∧ good p q = true))).length)

def excl (p : ℕ) : Bool :=
  decide (p = 2 * ((p - 1) / 2) + 1 ∧ ((p - 1) / 2).Prime) ||
  decide (p = 4 * ((p - 1) / 4) + 1 ∧ ((p - 1) / 4).Prime) ||
  decide (∃ a, a < 10 ∧ p - 1 = 2 ^ a)

lemma good_sound (p q : ℕ) (hp : p.Prime) (h : good p q = true) :
    ∀ r ∈ (p - 1).primeFactors.erase 2, (catalan q : ZMod p) ^ ((p - 1) / r) ≠ 1 := by
  intro r hr hone
  rw [Finset.mem_erase] at hr
  have hrp := Nat.prime_of_mem_primeFactors hr.2
  have hrd := Nat.dvd_of_mem_primeFactors hr.2
  have hp2 := hp.two_le
  have hrlt : r < p := by
    have := Nat.le_of_dvd (by omega) hrd
    omega
  have hmem : r ∈ R p := by
    unfold R
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hrlt, hrd, hr.1, hrp⟩
  have := List.all_eq_true.1 h r hmem
  rw [decide_eq_true_eq] at this
  apply this
  rw [cat_eq] at hone
  have h1 : ((cat q ^ ((p - 1) / r) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast
    exact hone
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
  rw [Nat.pow_mod, Nat.mod_eq_of_lt (by omega : 1 < p)] at h2
  exact h2

open Classical in
lemma chk_sound (p : ℕ) (hp : p.Prime) (h : chk p = true) :
    ((Finset.range p).filter (fun q : ℕ => q.Prime ∧ 2 * q < p)).card * (p - 1).totient ≤
      (p - 1) * (((Finset.range p).filter (fun q : ℕ => q.Prime ∧ 2 * q < p)).filter
        (fun q : ℕ => ∀ r ∈ (p - 1).primeFactors.erase 2,
          (catalan q : ZMod p) ^ ((p - 1) / r) ≠ 1)).card := by
  unfold chk at h
  rw [decide_eq_true_eq] at h
  have hQ : ((Finset.range p).filter (fun q : ℕ => q.Prime ∧ 2 * q < p)).card =
      ((List.range p).filter (fun q : ℕ => decide (2 * q < p ∧ q.Prime))).length := by
    rw [Finset.filter_congr (fun (q : ℕ) _ => (and_comm : q.Prime ∧ 2 * q < p ↔ 2 * q < p ∧ q.Prime))]
    exact card_filter_range _ _
  have hA : ((List.range p).filter
      (fun q : ℕ => decide ((2 * q < p ∧ q.Prime) ∧ good p q = true))).length ≤
      (((Finset.range p).filter (fun q : ℕ => q.Prime ∧ 2 * q < p)).filter
        (fun q : ℕ => ∀ r ∈ (p - 1).primeFactors.erase 2,
          (catalan q : ZMod p) ^ ((p - 1) / r) ≠ 1)).card := by
    rw [← card_filter_range p (fun q : ℕ => (2 * q < p ∧ q.Prime) ∧ good p q = true)]
    apply Finset.card_le_card
    intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    exact ⟨⟨hq.1, hq.2.1.2, hq.2.1.1⟩, good_sound p q hp hq.2.2⟩
  rw [hQ, tot_eq]
  exact h.trans (Nat.mul_le_mul_left _ hA)

set_option maxRecDepth 100000 in
lemma all_ok : (List.range 401).all (fun p =>
    !decide p.Prime || decide (p ≤ 3) || p == 41 || excl p || chk p) = true := by
  decide +kernel

end OMA.A236308

open OMA.A236308 in
theorem OMA.solution : OMA.R_oeis_a236308_R1_H1_R2.H1 := by
  intro p hp h3 h41 h2r h4r hpow h400
  have h := List.all_eq_true.1 all_ok p (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with (((h | h) | h) | h) | h
  · exact absurd hp h
  · omega
  · exact absurd h h41
  · unfold excl at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨he, hr⟩ | ⟨he, hr⟩) | ⟨a, -, he⟩
    · exact absurd he (h2r _ hr)
    · exact absurd he (h4r _ hr)
    · exact absurd he (hpow a)
  · intro N Q A
    convert chk_sound p hp h
