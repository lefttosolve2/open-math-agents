import OMAStatements.S_oeis_a335080

open Finset
namespace OMA.Chain
open S_oeis_a335080

lemma pair {P p q : ℕ} (hp : p ∈ P.primeFactors) (hq : q ∈ P.primeFactors) (hne : p ≠ q) :
    (p^P.factorization p).Coprime (q^P.factorization q) := by
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow _ _

lemma modprod {s : Finset ℕ} {Q : ℕ → ℕ} {x y : ℕ}
    (hc : (s : Set ℕ).Pairwise (Function.onFun Nat.Coprime Q))
    (h : ∀ p ∈ s, Nat.ModEq (Q p) x y) : Nat.ModEq (∏ p ∈ s, Q p) x y := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert p s hp ih =>
    rw [prod_insert hp]
    have hco : (Q p).Coprime (∏ q ∈ s, Q q) :=
      Nat.Coprime.prod_right fun q hq => hc (mem_insert_self _ _) (mem_insert_of_mem hq) (by
        intro he
        subst q
        exact hp hq)
    exact (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨h p (mem_insert_self _ _), ih
      (fun a ha b hb hab => hc (mem_insert_of_mem ha) (mem_insert_of_mem hb) hab)
      (fun q hq => h q (mem_insert_of_mem hq))⟩

lemma basis_image {M : ℕ} {b : ℕ → ℕ} (hM : 0 < M)
    (hb : ∀ p ∈ M.primeFactors, b p < M ∧ ∀ q ∈ M.primeFactors,
      Nat.ModEq (q ^ M.factorization q) (b p) (if q = p then 1 else 0)) :
    spectralBasis M = M.primeFactors.image b ∧ Set.InjOn b (M.primeFactors : Set ℕ) := by
  constructor
  · ext x
    rw [spectralBasis, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, p, hp, hxp⟩
      have hm := modprod (s := M.primeFactors) (Q := fun q => q^M.factorization q)
        (fun _ ha _ hb' hab => pair ha hb' hab)
        (fun q hq => ((hb p hp).2 q hq).trans (hxp q hq).symm)
      rw [← Nat.prod_primeFactors_pow_factorization hM.ne'] at hm
      exact ⟨p, hp, hm.eq_of_lt_of_lt (hb p hp).1 hx⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(hb p hp).1, p, hp, (hb p hp).2⟩
  · intro p hp q hq he
    by_contra hne
    have h1 := (hb p hp).2 p hp
    have h0 := (hb q hq).2 p hp
    rw [if_pos rfl, he] at h1
    rw [if_neg hne] at h0
    rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hd, hM0⟩
    have hlarge := Nat.one_lt_pow (hpr.factorization_pos_of_dvd hM0 hd).ne' hpr.one_lt
    have hbad := (h1.symm.trans h0).eq_of_lt_of_lt hlarge (by omega)
    omega

lemma large_base (n : ℕ) : ∃ A : ℕ, 0 < A ∧ n.factorial ∣ A ∧ n + 1 ≤ A.primeFactors.card := by
  obtain ⟨s, hs, hc⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq (n + 1)
  let K := max n (s.sup id)
  refine ⟨K.factorial, Nat.factorial_pos _, Nat.factorial_dvd_factorial (le_max_left _ _), ?_⟩
  rw [← hc]
  apply Finset.card_le_card
  intro p hp
  exact (Nat.mem_primeFactors_of_ne_zero (Nat.factorial_ne_zero K)).mpr
    ⟨hs hp, Nat.dvd_factorial (hs hp : p.Prime).pos ((Finset.le_sup (f := id) hp).trans (le_max_right _ _))⟩

lemma supplies (n A : ℕ) (hA : 0 < A) :
    ∃ P : ℕ, 0 < P ∧ A*A ∣ P ∧ P.primeFactors = A.primeFactors ∧
      ∀ p ∈ P.primeFactors, 2*n*(P.primeFactors.card*p) < p^P.factorization p := by
  let L := 2*n*A.primeFactors.card
  let P := A^(L+2)
  have hs : P.primeFactors = A.primeFactors := Nat.primeFactors_pow _ (by omega)
  refine ⟨P, pow_pos hA _, ?_, hs, ?_⟩
  · dsimp [P]
    rw [show L+2=2+L by omega, pow_add, pow_two]
    exact dvd_mul_right _ _
  · intro p hp
    rw [hs] at hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hfa := hpr.factorization_pos_of_dvd hA.ne' (Nat.dvd_of_mem_primeFactors hp)
    have he : L+1 ≤ (L+2)*A.factorization p := by
      have := Nat.le_mul_of_pos_right (L+2) hfa
      omega
    rw [hs]
    change 2*n*(A.primeFactors.card*p) < p ^ (A^(L+2)).factorization p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    apply lt_of_lt_of_le ?_ (Nat.pow_le_pow_right hpr.pos he)
    have hbig : L < p^L := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hpr.two_le L)
    rw [pow_succ]
    simpa [L, Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right hbig hpr.pos

lemma small_coeff {n m p Q : ℕ} (hn : 0 < n) (hm : 0 < m) (hp : p.Prime)
    (hQ : 2 * n * (m * p) < Q) : ∃ c, c.Coprime p ∧ m*c < Q ∧ Q ≤ m*c + m*p := by
  let d := (Q - (m + 1)) / (m*p)
  let c := p*d+1
  have hmQ : m+1 ≤ Q := by
    have := Nat.le_mul_of_pos_right m hp.pos
    have := Nat.le_mul_of_pos_left (m*p) (show 0 < 2*n by positivity)
    omega
  have hd := Nat.div_add_mod (Q-(m+1)) (m*p)
  have hr := Nat.mod_lt (Q-(m+1)) (Nat.mul_pos hm hp.pos)
  change m*p*d + _ = _ at hd
  have hc : m*c = m*p*d+m := by dsimp [c]; ring
  refine ⟨c, hp.coprime_iff_not_dvd.mpr ?_ |>.symm, ?_, ?_⟩
  · intro h
    have h' := Nat.dvd_sub h (dvd_mul_right p d)
    have he : c - p*d = 1 := by dsimp [c]; omega
    exact hp.not_dvd_one (he ▸ h')
  · omega
  · omega

lemma terms {n P : ℕ} (hn : 0 < n) (hP : 0 < P) (hm : n+1 ≤ P.primeFactors.card)
    (hbig : ∀ p ∈ P.primeFactors, 2*n*(P.primeFactors.card*p) < p^P.factorization p) :
    ∃ a : ℕ → ℕ, (∀ p ∈ P.primeFactors, (a p).Coprime (p^P.factorization p)) ∧
      (∀ p ∈ P.primeFactors, ∀ q ∈ P.primeFactors, p ≠ q → q^P.factorization q ∣ a p) ∧
      (∀ p ∈ P.primeFactors, P.primeFactors.card*a p < P) ∧
      (∀ p ∈ P.primeFactors, 2*n*P ≤ 2*n*(P.primeFactors.card*a p)+P) := by
  classical
  let s := P.primeFactors
  let m := s.card
  let Q (p : ℕ) := p ^ P.factorization p
  let D (p : ℕ) := ∏ q ∈ s.erase p, Q q
  have hm0 : 0 < m := by dsimp [m, s]; omega
  have hcoef (p : ℕ) (hp : p ∈ s) := small_coeff hn hm0 (Nat.prime_of_mem_primeFactors hp) (hbig p hp)
  choose! c hc using hcoef
  have hsplit (p : ℕ) (hp : p ∈ s) : Q p * D p = P :=
    (Finset.mul_prod_erase s Q hp).trans (Nat.prod_primeFactors_pow_factorization hP.ne').symm
  let a (p : ℕ) := c p * D p
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro p hp
    apply Nat.Coprime.mul_left ((hc p hp).1.pow_right _)
    exact Nat.Coprime.prod_left (fun q hq => pair (Finset.mem_of_mem_erase hq) hp (Finset.ne_of_mem_erase hq))
  · intro p hp q hq hne
    exact (Finset.dvd_prod_of_mem Q (Finset.mem_erase.mpr ⟨hne.symm, hq⟩)).trans (dvd_mul_left _ _)
  · intro p hp
    have hD : 0 < D p := by
      have hh := hsplit p hp
      by_contra! h
      have hz : D p = 0 := by omega
      simp [hz] at hh
      omega
    change m*(c p*D p) < P
    rw [← hsplit p hp, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (hc p hp).2.1 hD
  · intro p hp
    have hh : 2*n*Q p ≤ 2*n*(m*c p)+Q p := calc
      _ ≤ (2*n)*(m*c p + m*p) := Nat.mul_le_mul_left _ (hc p hp).2.2
      _ = 2*n*(m*c p)+2*n*(m*p) := by ring
      _ ≤ _ := Nat.add_le_add_left (hbig p hp).le _
    change 2*n*P ≤ 2*n*(m*(c p*D p))+P
    rw [← hsplit p hp]
    convert Nat.mul_le_mul_right (D p) hh using 1 <;> ring

lemma avg_bounds {s : Finset ℕ} {a : ℕ → ℕ} {n P : ℕ} (hs : s.Nonempty)
    (h1 : ∀ p ∈ s, s.card * a p < P)
    (h2 : ∀ p ∈ s, (2*n)*P ≤ (2*n)*(s.card * a p) + P) :
    (∑ p ∈ s, a p) < P ∧ (2*n)*P ≤ (2*n)*(∑ p ∈ s, a p) + P := by
  have hw1 : s.card * (∑ p ∈ s, a p) < s.card * P := calc
    _ = ∑ p ∈ s, s.card * a p := by rw [Finset.mul_sum]
    _ < ∑ _p ∈ s, P := Finset.sum_lt_sum_of_nonempty hs h1
    _ = _ := by simp
  have hw2 : s.card * ((2*n)*P) ≤ s.card * ((2*n)*(∑ p ∈ s, a p) + P) := calc
    _ = ∑ _p ∈ s, (2*n)*P := by simp
    _ ≤ ∑ p ∈ s, ((2*n)*(s.card * a p) + P) := Finset.sum_le_sum h2
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; simp; ring
  exact ⟨Nat.lt_of_mul_lt_mul_left hw1, Nat.le_of_mul_le_mul_left hw2 (Finset.card_pos.mpr hs)⟩

lemma prime_inverse {P u : ℕ} (hP : P ≠ 0) (hu : u.Coprime P) (K : ℕ) :
    ∃ r > K, r.Prime ∧ Nat.ModEq P (r * u) 1 := by
  let : NeZero P := ⟨hP⟩
  let v := ZMod.unitOfCoprime u hu
  let a := ((↑(v⁻¹) : ZMod P)).val
  have ha : a.Coprime P := ZMod.val_coe_unit_coprime _
  have hv : Nat.ModEq P (a * u) 1 := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    change ((↑((↑(v⁻¹) : ZMod P).val) : ZMod P) * (u : ZMod P)) = 1
    rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime u hu]
    exact Units.inv_mul v
  obtain ⟨r, hr, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq K hP ha
  exact ⟨r, hr, hp, (hm.mul_right u).trans hv⟩

lemma extend {n P : ℕ} {a : ℕ → ℕ} (hP : 0 < P) (hm : n + 1 ≤ P.primeFactors.card)
    (hco : ∀ p ∈ P.primeFactors, (a p).Coprime (p^P.factorization p))
    (hoff : ∀ p ∈ P.primeFactors, ∀ q ∈ P.primeFactors, p ≠ q → q^P.factorization q ∣ a p)
    (h1 : ∀ p ∈ P.primeFactors, P.primeFactors.card*a p < P)
    (hw : (∑ p ∈ P.primeFactors, a p) < P)
    (hw2 : (2*n)*P ≤ (2*n)*(∑ p ∈ P.primeFactors, a p) + P) :
    ∃ r, r.Prime ∧ ∃ b : ℕ → ℕ,
      (∀ p ∈ (P*r).primeFactors, n*b p < P*r) ∧
      (∀ p ∈ (P*r).primeFactors, ∀ q ∈ (P*r).primeFactors,
        Nat.ModEq (q^(P*r).factorization q) (b p) (if q = p then 1 else 0)) ∧
      (∑ p ∈ (P*r).primeFactors, b p) = P*r+1 := by
  let s := P.primeFactors
  let w := ∑ p ∈ s, a p
  change (2*n)*P ≤ (2*n)*w+P at hw2
  let Q (p : ℕ) := p ^ P.factorization p
  have hQ (p : ℕ) (hp : p ∈ s) : Q p ∣ P :=
    (Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hP.ne' |>.mpr le_rfl
  have hwa (p : ℕ) (hp : p ∈ s) : Nat.ModEq (Q p) w (a p) := by
    have hd : Q p ∣ ∑ q ∈ s.erase p, a q := by
      apply Finset.dvd_sum
      intro q hq
      exact hoff q (Finset.mem_of_mem_erase hq) p hp (Finset.ne_of_mem_erase hq)
    have hx := hd.modEq_zero_nat.add_left (a p)
    rw [Finset.add_sum_erase s a hp, add_zero] at hx
    exact hx
  have hwco : w.Coprime P := by
    have hprod : (∏ p ∈ s, Q p) = P := (Nat.prod_primeFactors_pow_factorization hP.ne').symm
    rw [← hprod]
    apply Nat.Coprime.prod_right
    intro p hp
    have hh : w % Q p = a p % Q p := hwa p hp
    rw [← ZMod.coprime_mod_iff_coprime w (Q p), hh, ZMod.coprime_mod_iff_coprime]
    exact hco p hp
  obtain ⟨r, hrl, hr, hrw⟩ := prime_inverse hP.ne' hwco (max P (2*n))
  have hrP : P < r := (le_max_left _ _).trans_lt hrl
  have hrn : 2*n < r := (le_max_right _ _).trans_lt hrl
  have hrs : r ∉ s := fun h => (Nat.le_of_mem_primeFactors h).not_gt hrP
  have hNf : (P*r).primeFactors = insert r s := by
    rw [Nat.primeFactors_mul hP.ne' hr.ne_zero, hr.primeFactors, Finset.union_singleton]
  have hfr : (P*r).factorization r = 1 := by
    have hnd := Nat.not_dvd_of_pos_of_lt hP hrP
    rw [Nat.factorization_mul hP.ne' hr.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, hr.factorization_self, zero_add]
  have hf (q : ℕ) (hq : q ∈ s) : (P*r).factorization q = P.factorization q := by
    have hne : r ≠ q := fun h => hrs (h.symm ▸ hq)
    have hzero : r.factorization q = 0 := by
      by_contra h
      exact hne (hr.eq_of_factorization_pos h)
    rw [Nat.factorization_mul hP.ne' hr.ne_zero, Finsupp.add_apply, hzero, add_zero]
  let e := r*(P-w)+1
  let b (p : ℕ) := if p = r then e else r*a p
  have hbR : b r = e := if_pos rfl
  have hbS (p : ℕ) (hp : p ∈ s) : b p = r*a p := by
    exact if_neg (show p ≠ r from fun h => hrs (h ▸ hp))
  have he : r*w+e = P*r+1 := by
    dsimp [e]
    rw [← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hw.le, Nat.mul_comm]
  refine ⟨r, hr, b, ?_, ?_, ?_⟩
  · intro p hp
    rw [hNf, Finset.mem_insert] at hp
    rcases hp with hp | hp
    · subst p
      rw [hbR]
      have hsx : P-w+w = P := Nat.sub_add_cancel hw.le
      have hx := congrArg ((2*n)* ·) hsx
      rw [Nat.mul_add] at hx
      have hb : (2*n)*(P-w) ≤ P := by omega
      have hh := Nat.mul_le_mul_right r hb
      have hle : r ≤ P*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ P by omega)
      calc
        n*e = n*(P-w)*r+n := by dsimp [e]; ring
        _ < P*r := by
          have hk : 2*(n*(P-w)*r) ≤ P*r := by convert hh using 1 <;> ring
          omega
    · rw [hbS p hp]
      have hx := (Nat.mul_le_mul_right (a p) (show n ≤ s.card by dsimp [s]; omega)).trans_lt (h1 p hp)
      simpa [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hx hr.pos
  · intro p hp q hq
    have hwr (hq : q ∈ s) : Nat.ModEq (Q q) (r*w) 1 := hrw.of_dvd (hQ q hq)
    rw [hNf, Finset.mem_insert] at hp hq
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · subst p; subst q
      rw [hbR, hfr, pow_one, if_pos rfl]
      exact (dvd_mul_right r (P-w)).modEq_zero_nat.add_right 1
    · subst p
      rw [hbR, hf q hq, if_neg (fun h : q = r => hrs (h ▸ hq))]
      apply Nat.ModEq.add_left_cancel (hwr hq)
      rw [he, add_zero]
      have hd : Q q ∣ P*r := (hQ q hq).trans (dvd_mul_right _ _)
      exact hd.modEq_zero_nat.add_right 1
    · subst q
      rw [hbS p hp, hfr, pow_one, if_neg (fun h : r = p => hrs (h.symm ▸ hp))]
      exact (dvd_mul_right r (a p)).modEq_zero_nat
    · rw [hbS p hp, hf q hq]
      by_cases h : q = p
      · subst q
        rw [if_pos rfl]
        exact ((hwa p hp).symm.mul_left r).trans (hwr hq)
      · rw [if_neg h]
        exact ((hoff p hp q hq (Ne.symm h)).trans (dvd_mul_left _ _)).modEq_zero_nat
  · rw [hNf, Finset.sum_insert hrs, hbR]
    have hsum : (∑ p ∈ s, b p) = r*w := by
      change _ = r * ∑ p ∈ s, a p
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hbS
    rw [hsum, Nat.add_comm e, he]

lemma divide {n A P r : ℕ} {b : ℕ → ℕ} (hA : 0 < A) (hP : 0 < P)
    (hr : r.Prime) (had : n.factorial ∣ A) (hpow : A*A ∣ P)
    (hAP : P.primeFactors = A.primeFactors)
    (hsmall : ∀ p ∈ (P*r).primeFactors, n*b p < P*r)
    (hres : ∀ p ∈ (P*r).primeFactors, ∀ q ∈ (P*r).primeFactors,
      Nat.ModEq (q ^ (P*r).factorization q) (b p) (if q = p then 1 else 0)) :
    ∀ k, 0 < k → k ≤ n → 0 < P*r/k ∧ k*(P*r/k) = P*r ∧
      (P*r/k).primeFactors = (P*r).primeFactors ∧
      ∀ p ∈ (P*r/k).primeFactors, b p < P*r/k ∧ ∀ q ∈ (P*r/k).primeFactors,
        Nat.ModEq (q ^ (P*r/k).factorization q) (b p) (if q = p then 1 else 0) := by
  intro k hk hkn
  have hN := Nat.mul_pos hP hr.pos
  have hkA := (Nat.dvd_factorial hk hkn).trans had
  have hd : k*(A*r) ∣ P*r := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_dvd_mul ((Nat.mul_dvd_mul_right hkA A).trans hpow) (dvd_refl r)
  have hkN := (dvd_mul_right k (A*r)).trans hd
  have he := Nat.mul_div_cancel' hkN
  have hM : 0 < P*r/k := by
    by_contra h
    have hz := Nat.eq_zero_of_not_pos h
    rw [hz, mul_zero] at he
    exact hN.ne' he.symm
  have hMN : P*r/k ∣ P*r := ⟨k, by simpa [Nat.mul_comm] using he.symm⟩
  have hs : (P*r/k).primeFactors = (P*r).primeFactors := by
    apply Finset.Subset.antisymm (Nat.primeFactors_mono hMN hN.ne')
    rw [Nat.primeFactors_mul hP.ne' hr.ne_zero, hAP, ← Nat.primeFactors_mul hA.ne' hr.ne_zero]
    exact Nat.primeFactors_mono (Nat.dvd_div_of_mul_dvd hd) hM.ne'
  refine ⟨hM, he, hs, ?_⟩
  intro p hp
  rw [hs] at hp
  refine ⟨Nat.lt_of_mul_lt_mul_left (he ▸ ((Nat.mul_le_mul_right (b p) hkn).trans_lt (hsmall p hp))), ?_⟩
  intro q hq
  rw [hs] at hq
  exact (hres p hp q hq).of_dvd (Nat.ordProj_dvd_ordProj_of_dvd hN.ne' hMN q)

end OMA.Chain

open OMA.Chain OMA.S_oeis_a335080

theorem OMA.solution : type_of% @OMA.S_oeis_a335080.main := by
  intro n hn
  obtain ⟨A, hA, had, hmA⟩ := large_base n
  obtain ⟨P, hP, hpow, hAP, hbig⟩ := supplies n A hA
  have hm : n+1 ≤ P.primeFactors.card := hAP.symm ▸ hmA
  obtain ⟨a, hco, hoff, h1, h2⟩ := terms hn hP hm hbig
  have hne : P.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hw, hw2⟩ := avg_bounds hne h1 h2
  obtain ⟨r, hr, b, hsmall, hres, hsum⟩ := extend hP hm hco hoff h1 hw hw2
  have hN := Nat.mul_pos hP hr.pos
  have hdiv := divide hA hP hr had hpow hAP hsmall hres
  obtain ⟨hB, hInj⟩ := basis_image hN (fun p hp => ⟨
    (by simpa using (Nat.mul_le_mul_right (b p) (show 1 ≤ n by omega)).trans_lt (hsmall p hp)), hres p hp⟩)
  have hsumB : (spectralBasis (P*r)).sum id = P*r+1 := by
    rw [hB, Finset.sum_image hInj]
    exact hsum
  refine ⟨fun i => P*r/(i.val+1), ?_⟩
  intro i
  have hik : i.val+1 ≤ n := Nat.succ_le_of_lt i.isLt
  obtain ⟨hM, he, hs, hMb⟩ := hdiv (i.val+1) (Nat.succ_pos _) hik
  change 0 < P*r/(i.val+1) ∧ 2 ≤ (P*r/(i.val+1)).primeFactors.card ∧
    spectralBasis (P*r/(i.val+1)) = spectralBasis (P*r/1) ∧
    P*r/1 = (i.val+1)*(P*r/(i.val+1)) ∧
    (spectralBasis (P*r/(i.val+1))).sum id = (i.val+1)*(P*r/(i.val+1))+1
  rw [Nat.div_one, he]
  have hEq : spectralBasis (P*r/(i.val+1)) = spectralBasis (P*r) := by
    rw [(basis_image hM hMb).1, hB, hs]
  have hcard : 2 ≤ (P*r/(i.val+1)).primeFactors.card := by
    rw [hs]
    exact (show 2 ≤ P.primeFactors.card by omega).trans
      (Finset.card_le_card (Nat.primeFactors_mono (dvd_mul_right P r) hN.ne'))
  exact ⟨hM, hcard, hEq, rfl, hEq.symm ▸ hsumB⟩
