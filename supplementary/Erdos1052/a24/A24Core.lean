import A24

/-! Bounding the exact first powers using only the hypotheses of ExclusionAt24. -/

namespace Erdos1052.Fifth73
open Finset

def abundanceTerm (a : ℕ) : ℚ := 1 + 1 / (a : ℚ)

theorem term_one_le (a : ℕ) : 1 ≤ abundanceTerm a := by
  unfold abundanceTerm
  exact le_add_of_nonneg_right (by positivity)

theorem term_anti {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    abundanceTerm b ≤ abundanceTerm a := by
  unfold abundanceTerm
  have h : (0 : ℚ) < a := by exact_mod_cast ha
  have h' : (a : ℚ) ≤ b := by exact_mod_cast hab
  linarith [one_div_le_one_div_of_le h h']

theorem abundance_eq {n : ℕ} (h : IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, abundanceTerm (p ^ n.factorization p)) = 2 := by
  have hn := h.2.ne'
  have prodE := (unitaryProduct n h).2
  have prodN := Nat.prod_primeFactors_pow_factorization hn
  have rewriteFactor (p : ℕ) (hp : p ∈ n.primeFactors) :
      abundanceTerm (p ^ n.factorization p) =
        ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
    have hp0 := (Nat.prime_of_mem_primeFactors hp).pos
    have hx : (0 : ℚ) < (p ^ n.factorization p : ℕ) := by positivity
    unfold abundanceTerm
    push_cast at *
    field_simp
    ring
  rw [Finset.prod_congr rfl rewriteFactor, Finset.prod_div_distrib,
      ← Nat.cast_prod, ← Nat.cast_prod, prodE]
  rw [← prodN]
  push_cast
  field_simp

theorem factor_positive {n p : ℕ} (hp : p ∈ n.primeFactors) :
    0 < n.factorization p := by
  have he : p ∈ n.factorization.support := by simpa only [Nat.support_factorization] using hp
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)

theorem support_le_26 {n : ℕ} (h : IsUnitaryPerfect n) (ha : n.factorization 2 = 24) :
    n.primeFactors.card ≤ 26 := by
  let f := fun p : ℕ => (1+p^n.factorization p).factorization 2
  have hsum : ∑ p ∈ n.primeFactors, f p = 25 := by
    rw [show (∑ p ∈ n.primeFactors, f p) =
      (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization 2 from
        (Nat.factorization_prod_apply (fun _ _ => by positivity)).symm,
      (unitaryProduct n h).2, Nat.factorization_mul (by decide) h.2.ne',
      Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two, ha]
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, ha]
    decide
  have lower (p) (hp : p ∈ n.primeFactors.erase 2) : 1 ≤ f p := by
    obtain ⟨hp2,hp'⟩ := Finset.mem_erase.mp hp
    have ho := (Nat.prime_of_mem_primeFactors hp').eq_two_or_odd.resolve_left hp2
    have hpow : p^(n.factorization p) % 2 = 1 := by
      rw [Nat.pow_mod, ho, one_pow]
      decide
    apply (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp
    omega
  have hl := Finset.sum_le_sum lower
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hl
  have he := Finset.sum_erase_add n.primeFactors f h2
  have hc := Finset.card_erase_of_mem h2
  omega

def special : Finset ℕ := {3,5,7,11,13,17,19,23,73}
def window : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,73}

def lowSimple (n : ℕ) : Finset ℕ := special.filter (fun p => n.factorization p = 1)
def simplePrimes (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)

def windowTerm (S : Finset ℕ) (p : ℕ) : ℚ :=
  if p = 2 then abundanceTerm (2^24)
  else if p ∈ S then abundanceTerm p else abundanceTerm (p^2)

def coreEnvelope (S : Finset ℕ) : ℚ :=
  (∏ p ∈ window, windowTerm S p) * abundanceTerm (62^2)^26 * abundanceTerm 29^(5-S.card)

private theorem ge_of_outside_special {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p ∉ special) : 29 ≤ p := by
  by_contra! hl
  have hh : ∀ i : Fin 29, i.val.Prime → i.val ≠ 2 → i.val ∈ special := by decide +kernel
  exact h (hh ⟨p,hl⟩ hp hp2)

private theorem ge_of_outside_window {p : ℕ} (hp : p.Prime) (h : p ∉ window) :
    62 ≤ p := by
  by_contra! hl
  have hh : ∀ i : Fin 62, i.val.Prime → i.val ∈ window := by decide +kernel
  exact h (hh ⟨p,hl⟩ hp)

private theorem special_not_two (p : ℕ) (hp : p ∈ special) : p ≠ 2 := by
  rintro rfl
  exact (by decide : 2 ∉ special) hp

private theorem simple_low_subset (n : ℕ) : lowSimple n ⊆ simplePrimes n := by
  intro p h
  obtain ⟨hp,he⟩ := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨?_,special_not_two _ hp,he⟩
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, he]
  decide

private theorem windowTerm_ge (S : Finset ℕ) (p : ℕ) : 1 ≤ windowTerm S p := by
  unfold windowTerm
  split_ifs <;> apply term_one_le

theorem core_envelope_bound {n : ℕ} (h : IsUnitaryPerfect n) (ha : n.factorization 2 = 24)
    (hfive : (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card = 5) :
    2 ≤ coreEnvelope (lowSimple n) := by
  let D := n.primeFactors
  let L := lowSimple n
  let H := simplePrimes n \ L
  let w := fun p : ℕ => if p ∈ window then windowTerm L p else 1
  let tail := abundanceTerm (62^2)
  let oddBonus := abundanceTerm 29
  let v := fun p : ℕ => if p ∈ H then oddBonus else 1
  have w1 (p) : 1 ≤ w p := by dsimp [w]; split_ifs <;> first | apply windowTerm_ge | rfl
  have v1 (p) : 1 ≤ v p := by dsimp [v]; split_ifs <;> first | apply term_one_le | rfl
  have tail1 : 1 ≤ tail := term_one_le _
  have bonus1 : 1 ≤ oddBonus := term_one_le _
  have ph (p) (hp : p ∈ D) :
      abundanceTerm (p^n.factorization p) ≤ (w p * tail) * v p := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have he := factor_positive hp
    have wt := w1 p
    have vt := v1 p
    have hwt : 1 ≤ w p * tail := one_le_mul_of_one_le_of_one_le wt tail1
    have upperW : w p ≤ w p * tail * v p := by
      calc
        _ ≤ w p * tail := le_mul_of_one_le_right (by linarith) tail1
        _ ≤ _ := le_mul_of_one_le_right (by linarith) vt
    by_cases p2 : p = 2
    · subst p
      rw [ha]
      exact (show abundanceTerm (2^24) = w 2 by rfl).le.trans upperW
    by_cases simple : n.factorization p = 1
    · rw [simple,pow_one]
      by_cases hl : p ∈ special
      · have lp : p ∈ L := Finset.mem_filter.mpr ⟨hl,simple⟩
        have inW : p ∈ window := (by decide : special ⊆ window) hl
        simpa [w,windowTerm,inW,p2,lp] using upperW
      · have high : p ∈ H := Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨hp,p2,simple⟩, fun hh => hl (Finset.mem_filter.mp hh).1⟩
        have ub := term_anti (by decide : 0 < 29) (ge_of_outside_special prime p2 hl)
        have uv : oddBonus ≤ w p*tail*v p := by
          dsimp [v]
          rw [if_pos high]
          exact le_mul_of_one_le_left (by linarith) hwt
        exact ub.trans uv
    · have e2 : 2 ≤ n.factorization p := by omega
      have sq := term_anti (show 0 < p^2 from pow_pos prime.pos _)
        (Nat.pow_le_pow_right prime.pos e2)
      by_cases inW : p ∈ window
      · have lp : p ∉ L := fun hh => simple (Finset.mem_filter.mp hh).2
        exact sq.trans (by simpa [w,windowTerm,inW,p2,lp] using upperW)
      · have low := ge_of_outside_window prime inW
        have ub : abundanceTerm (p^2) ≤ tail :=
          term_anti (by decide : 0 < 62^2) (Nat.pow_le_pow_left low 2)
        have uv : tail ≤ w p * tail * v p := by
          calc
            _ ≤ w p * tail := le_mul_of_one_le_left (by linarith) wt
            _ ≤ _ := le_mul_of_one_le_right (by linarith) vt
        exact sq.trans (ub.trans uv)
  have hsimp : (simplePrimes n).card ≤ 5 := by
    rw [← hfive]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hm,hp2,he⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hm,hp2,by rw [he]; decide⟩
  have hH : H.card ≤ 5 - L.card := by
    dsimp [H]
    rw [Finset.card_sdiff_of_subset (simple_low_subset n)]
    exact Nat.sub_le_sub_right hsimp _
  have winProd : (∏ p ∈ D, w p) ≤ ∏ p ∈ window, windowTerm L p := by
    change (∏ p ∈ D, if p ∈ window then windowTerm L p else 1) ≤ _
    rw [← Finset.prod_filter]
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp; exact (Finset.mem_filter.mp hp).2
    · intro p _; linarith [windowTerm_ge L p]
    · intro p _ _; exact windowTerm_ge L p
  have hsub : H ⊆ D := by
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
  have vp : (∏ p ∈ D, v p) = oddBonus^H.card := by
    change (∏ p ∈ D, if p ∈ H then oddBonus else 1) = _
    rw [← Finset.prod_filter]
    have eq : (D.filter (· ∈ H)) = H := by ext p; simp only [Finset.mem_filter]; exact ⟨And.right, fun hp => ⟨hsub hp,hp⟩⟩
    rw [eq,Finset.prod_const]
  rw [← abundance_eq h]
  calc
    _ ≤ ∏ p ∈ D, ((w p * tail) * v p) :=
      Finset.prod_le_prod (fun p _ => by linarith [term_one_le (p^n.factorization p)]) ph
    _ = (∏ p ∈ D, w p) * tail^D.card * oddBonus^H.card := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, vp]
    _ ≤ _ := by
      apply mul_le_mul
      · apply mul_le_mul
        · exact winProd
        · exact pow_le_pow_right₀ tail1 (support_le_26 h ha)
        · positivity
        · exact Finset.prod_nonneg fun p _ => (zero_le_one.trans (windowTerm_ge L p))
      · exact pow_le_pow_right₀ bonus1 hH
      · exact pow_nonneg (zero_le_one.trans bonus1) _
      · exact mul_nonneg (Finset.prod_nonneg fun p _ => zero_le_one.trans (windowTerm_ge L p))
          (pow_nonneg (zero_le_one.trans tail1) _)

def fourCore : Finset ℕ := {3,5,7,73}
def possibleCore : Finset ℕ := {3,5,7,11,13,17,19,73}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem core_table : ∀ S ∈ special.powerset,
    73 ∈ S → S.card ≤ 5 → 2 ≤ coreEnvelope S →
    S.card = 5 ∧ fourCore ⊆ S ∧ S ⊆ possibleCore := by
  decide +kernel

theorem core_window {n : ℕ} (h : IsUnitaryPerfect n) (ha : n.factorization 2 = 24)
    (hx : n.factorization 73 = 1)
    (hfive : (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)).card = 5) :
    let S := lowSimple n
    S = (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)) ∧
      fourCore ⊆ S ∧ S ⊆ possibleCore := by
  have hsub : lowSimple n ⊆ (n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)) := by
    intro p hp
    obtain ⟨hm,h2,he⟩ := Finset.mem_filter.mp (simple_low_subset n hp)
    exact Finset.mem_filter.mpr ⟨hm,h2,by rw [he]; decide⟩
  have hx' : 73 ∈ lowSimple n := Finset.mem_filter.mpr ⟨by decide,hx⟩
  obtain ⟨hc,hsmall,hbig⟩ := core_table _ (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    hx' ((Finset.card_le_card hsub).trans hfive.le) (core_envelope_bound h ha hfive)
  exact ⟨Finset.eq_of_subset_of_card_le hsub (hfive.le.trans hc.ge),hsmall,hbig⟩

theorem has_supplier {n q : ℕ} (h : IsUnitaryPerfect n) (hq : q.Prime) (hd : q ∣ n) :
    ∃ p ∈ n.primeFactors, q ∣ 1 + p^n.factorization p := by
  apply (hq.prime.dvd_finsetProd_iff _).mp
  rw [(unitaryProduct n h).2]
  exact dvd_mul_of_dvd_right hd 2

theorem even_supplier_mod_four {z e q : ℕ} (hq : q.Prime) (hne : q ≠ 2)
    (he : Even e) (hd : q ∣ 1+z^e) : q % 4 = 1 := by
  obtain ⟨k,rfl⟩ := he
  have hz : ((1+z^(k+k) : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  rw [pow_add] at hz
  have hs : IsSquare (-1 : ZMod q) := ⟨(z : ZMod q)^k, by linear_combination -hz⟩
  have hm : q ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,dvd_rfl,hq.ne_zero⟩
  have hnot := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hm hs
  have odd := hq.eq_two_or_odd.resolve_left hne
  omega

def oddBases (n : ℕ) := n.primeFactors.filter fun p => p ≠ 2 ∧ Odd (n.factorization p)
def corePrimes : Finset ℕ := {3,5,7,13,73}

theorem forced_core {n : ℕ} (h : IsUnitaryPerfect n) (ha : n.factorization 2 = 24)
    (hx : n.factorization 73 = 1) (hfive : (oddBases n).card = 5) :
    oddBases n = corePrimes ∧ ∀ p ∈ corePrimes, n.factorization p = 1 := by
  obtain ⟨hL,hs,hb⟩ := core_window h ha hx hfive
  have h7 := hs (by decide : 7 ∈ fourCore)
  have h7p := (Finset.mem_filter.mp (simple_low_subset n h7)).1
  obtain ⟨p,hp,hd⟩ := has_supplier h (by decide : Nat.Prime 7) (Nat.dvd_of_mem_primeFactors h7p)
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [ha] at hd
    exact (by decide : ¬ 7 ∣ 1+2^24) hd
  have hodd : Odd (n.factorization p) := by
    by_contra no
    have he := (Nat.even_or_odd (n.factorization p)).resolve_right no
    have hh := even_supplier_mod_four (by decide : Nat.Prime 7) (by decide) he hd
    omega
  have inLow : p ∈ lowSimple n := hL ▸ Finset.mem_filter.mpr ⟨hp,hp2,hodd⟩
  have h1 := (Finset.mem_filter.mp inLow).2
  rw [h1,pow_one] at hd
  have h13 : p = 13 := (by decide : ∀ k ∈ possibleCore, 7 ∣ 1+k → k=13) p (hb inLow) hd
  have sub : corePrimes ⊆ lowSimple n := by
    intro r hr
    rcases (by decide : ∀ k ∈ corePrimes, k = 13 ∨ k ∈ fourCore) r hr with rfl | hmem
    · exact h13 ▸ inLow
    · exact hs hmem
  have cardLow : (lowSimple n).card = 5 := hL ▸ hfive
  have eq := Finset.eq_of_subset_of_card_le sub (cardLow.le.trans (by decide : 5 ≤ corePrimes.card))
  exact ⟨hL.symm.trans eq.symm,fun p hp => (Finset.mem_filter.mp (sub hp)).2⟩

theorem remaining_square_bases {n : ℕ} (h : IsUnitaryPerfect n) (ha : n.factorization 2 = 24)
    (hx : n.factorization 73 = 1) (hfive : (oddBases n).card = 5)
    {q : ℕ} (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hne : q ∉ corePrimes) :
    Even (n.factorization q) ∧ q % 4 = 1 ∧ 17 ≤ q := by
  obtain ⟨eq,simple⟩ := forced_core h ha hx hfive
  have even {r : ℕ} (hr : r ∈ n.primeFactors) (h2 : r ≠ 2) (hn : r ∉ corePrimes) :
      Even (n.factorization r) := by
    apply (Nat.even_or_odd _).resolve_right
    exact fun odd => hn (eq ▸ (show r ∈ oddBases n from Finset.mem_filter.mpr ⟨hr,h2,odd⟩))
  have qp := Nat.prime_of_mem_primeFactors hq
  obtain ⟨p,hp,hd⟩ := has_supplier h qp (Nat.dvd_of_mem_primeFactors hq)
  have mod4 : q % 4 = 1 := by
    by_cases p2 : p=2
    · subst p
      rw [ha] at hd
      exact even_supplier_mod_four qp hq2 (by decide : Even 24) hd
    by_cases hpc : p ∈ corePrimes
    · rw [simple _ hpc,pow_one] at hd
      have hmax : q ≤ 74 := by
        exact (Nat.le_of_dvd (by omega) hd).trans
          (by have := (by decide : ∀ p ∈ corePrimes, p ≤ 73) p hpc; omega)
      have cert : ∀ r : Fin 75, r.val.Prime → r.val ≠ 2 → r.val ∉ corePrimes →
          ∀ k ∈ corePrimes, r.val ∣ 1+k → r.val % 4 = 1 := by decide +kernel
      exact cert ⟨q,by omega⟩ qp hq2 hne p hpc hd
    · exact even_supplier_mod_four qp hq2 (even hp p2 hpc) hd
  refine ⟨even hq hq2 hne,mod4,?_⟩
  by_contra! low
  exact (by decide : ∀ r : Fin 17, r.val.Prime → r.val % 4 = 1 → r.val ∈ corePrimes)
    ⟨q,low⟩ qp mod4 |> hne

end Erdos1052.Fifth73
