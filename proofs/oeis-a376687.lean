import OMAStatements.S_oeis_a376687
import Mathlib

section
open Finset

def U (n : ℕ) := (n.divisors.filter fun d => Nat.gcd d (n / d) = 1).card
def L (n : ℕ) := (n.divisors.filter fun d => Nat.gcd d (n / d) = d).card

lemma swap_c {n : ℕ} (hn : n ≠ 0) (R : ℕ → ℕ → Prop) [∀ a b, Decidable (R a b)] :
    (n.divisors.filter fun d => R d (n / d)).card = (n.divisors.filter fun d => R (n / d) d).card :=
  card_nbij' (n / ·) (n / ·)
    (fun d hd => by simp only [coe_filter, Set.mem_setOf_eq, Nat.mem_divisors] at hd ⊢; exact ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hn⟩, (Nat.div_div_self hd.1.1 hn).symm ▸ hd.2⟩)
    (fun d hd => by simp only [coe_filter, Set.mem_setOf_eq, Nat.mem_divisors] at hd ⊢; exact ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hn⟩, (Nat.div_div_self hd.1.1 hn).symm ▸ hd.2⟩)
    (fun d hd => by simp only [coe_filter, Set.mem_setOf_eq, Nat.mem_divisors] at hd; exact Nat.div_div_self hd.1.1 hn)
    (fun d hd => by simp only [coe_filter, Set.mem_setOf_eq, Nat.mem_divisors] at hd; exact Nat.div_div_self hd.1.1 hn)

lemma bds {n : ℕ} (hn : 1 < n) :
    n.divisors.card + 2 ≤ 2 * OMA.S_oeis_a376687.c n + U n + 2 * L n ∧
      2 * OMA.S_oeis_a376687.c n + U n + 2 * L n ≤ n.divisors.card + 3 := by
  have hn0 : n ≠ 0 := by omega
  have h2c : (n.divisors.filter fun d => Nat.gcd d (n / d) ≠ 1 ∧ Nat.gcd d (n / d) ≠ d ∧ Nat.gcd d (n / d) ≠ n / d).card =
      2 * OMA.S_oeis_a376687.c n := by
    have h1 := swap_c hn0 fun d e => e < d ∧ Nat.gcd d e ≠ 1 ∧ Nat.gcd d e ≠ d ∧ Nat.gcd d e ≠ e
    have hc : OMA.S_oeis_a376687.c n = (n.divisors.filter fun d => d < n / d ∧ Nat.gcd (n / d) d ≠ 1 ∧ Nat.gcd (n / d) d ≠ n / d ∧ Nat.gcd (n / d) d ≠ d).card := by
      unfold OMA.S_oeis_a376687.c; congr 1; exact filter_congr fun d _ => by rw [Nat.gcd_comm (n / d) d]; tauto
    have e1 : (n.divisors.filter fun d => Nat.gcd d (n / d) ≠ 1 ∧ Nat.gcd d (n / d) ≠ d ∧ Nat.gcd d (n / d) ≠ n / d).card =
        OMA.S_oeis_a376687.c n + (n.divisors.filter fun d => n / d < d ∧ Nat.gcd d (n / d) ≠ 1 ∧ Nat.gcd d (n / d) ≠ d ∧ Nat.gcd d (n / d) ≠ n / d).card := by
      simp only [OMA.S_oeis_a376687.c, card_filter, ← sum_add_distrib]
      exact sum_congr rfl fun d _ => by have : d = n / d → Nat.gcd d (n / d) = d := fun h => h ▸ Nat.gcd_self d; split_ifs <;> omega
    rw [e1, h1, ← hc]; omega
  have hgc : (n.divisors.filter fun d => Nat.gcd d (n / d) = n / d).card = L n := by
    rw [swap_c hn0 fun d e => Nat.gcd d e = e]; unfold L; congr 1; exact filter_congr fun _ _ => by rw [Nat.gcd_comm]
  have hq : (n.divisors.filter fun d => d = n / d).card ≤ 1 := card_le_one.2 fun a ha b hb => by
    simp only [mem_filter, Nat.mem_divisors] at ha hb
    have h1 := Nat.mul_div_cancel' ha.1.1; have h2 := Nat.mul_div_cancel' hb.1.1
    rw [← ha.2] at h1; rw [← hb.2] at h2; exact Nat.mul_self_inj.1 (h1.trans h2.symm)
  have key : (n.divisors.filter fun d => Nat.gcd d (n / d) ≠ 1 ∧ Nat.gcd d (n / d) ≠ d ∧ Nat.gcd d (n / d) ≠ n / d).card +
      U n + L n + (n.divisors.filter fun d => Nat.gcd d (n / d) = n / d).card =
      n.divisors.card + (n.divisors.filter (· = 1)).card + (n.divisors.filter (· = n)).card + (n.divisors.filter fun d => d = n / d).card := by
    simp only [U, L, card_filter]; rw [card_eq_sum_ones]; simp only [← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    have hde := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have : d = 1 → Nat.gcd d (n / d) = 1 := fun h => h ▸ Nat.gcd_one_left _
    have : n / d = 1 → Nat.gcd d (n / d) = 1 := fun h => by rw [h, Nat.gcd_one_right]
    have : d = n / d → Nat.gcd d (n / d) = d := fun h => h ▸ Nat.gcd_self d
    have : d = n ↔ n / d = 1 := ⟨fun h => h ▸ Nat.div_self (by omega), fun h => by rw [h] at hde; omega⟩
    have : ¬ (d = 1 ∧ n / d = 1) := fun ⟨h1, h2⟩ => by rw [h2, h1] at hde; omega
    split_ifs <;> omega
  have h1 : (n.divisors.filter (· = 1)).card = 1 := by rw [filter_eq']; simp [hn0]
  have h2 : (n.divisors.filter (· = n)).card = 1 := by rw [filter_eq']; simp [hn0]
  rw [h2c, hgc, h1, h2] at key; omega

lemma cnt_mul (R : ℕ → ℕ → Prop) [∀ a b, Decidable (R a b)] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b)
    (hR : ∀ d1 d2, d1 ∣ a → d2 ∣ b → (R (d1 * d2) (a / d1 * (b / d2)) ↔ R d1 (a / d1) ∧ R d2 (b / d2))) :
    ((a * b).divisors.filter fun d => R d (a * b / d)).card =
      (a.divisors.filter fun d => R d (a / d)).card * (b.divisors.filter fun d => R d (b / d)).card := by
  rw [← card_product]; symm
  refine card_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_
  · rintro ⟨d1, d2⟩ hx; simp only [mem_product, mem_filter, Nat.mem_divisors] at hx ⊢
    exact ⟨⟨Nat.mul_dvd_mul hx.1.1.1 hx.2.1.1, mul_ne_zero ha hb⟩, by rw [Nat.mul_div_mul_comm hx.1.1.1 hx.2.1.1]; exact (hR _ _ hx.1.1.1 hx.2.1.1).2 ⟨hx.1.2, hx.2.2⟩⟩
  · rintro ⟨d1, d2⟩ hx ⟨d3, d4⟩ hy heq; simp only [mem_product, mem_filter, Nat.mem_divisors] at hx hy
    change d1 * d2 = d3 * d4 at heq
    have e3 : d1 = d3 := Nat.dvd_antisymm
      ((hab.coprime_dvd_left hx.1.1.1 |>.coprime_dvd_right hy.2.1.1).dvd_of_dvd_mul_right ⟨d2, heq.symm⟩)
      ((hab.coprime_dvd_left hy.1.1.1 |>.coprime_dvd_right hx.2.1.1).dvd_of_dvd_mul_right ⟨d4, heq⟩)
    exact Prod.ext e3 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos hx.1.1.1 (Nat.pos_of_ne_zero ha)) (by rw [heq, e3]))
  · intro d hd; simp only [mem_filter, Nat.mem_divisors] at hd
    have hg : d.gcd a * d.gcd b = d := by rw [← hab.gcd_mul d]; exact Nat.gcd_eq_left hd.1.1
    have h1 := Nat.gcd_dvd_right d a; have h2 := Nat.gcd_dvd_right d b
    have h3 := (hR _ _ h1 h2).1 (by rw [← Nat.mul_div_mul_comm h1 h2, hg]; exact hd.2)
    exact ⟨(d.gcd a, d.gcd b), by simp only [mem_product, mem_filter, Nat.mem_divisors]; exact ⟨⟨⟨h1, ha⟩, h3.1⟩, ⟨⟨h2, hb⟩, h3.2⟩⟩, hg⟩

lemma u_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) : U (a * b) = U a * U b :=
  cnt_mul (fun d e => Nat.gcd d e = 1) ha hb hab fun d1 d2 h1 h2 => by
    have := (hab.coprime_dvd_left h1).coprime_dvd_right (Nat.div_dvd_of_dvd h2)
    have := (hab.symm.coprime_dvd_left h2).coprime_dvd_right (Nat.div_dvd_of_dvd h1)
    show Nat.Coprime (d1 * d2) (a / d1 * (b / d2)) ↔ Nat.Coprime d1 (a / d1) ∧ Nat.Coprime d2 (b / d2)
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]; tauto

lemma l_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) : L (a * b) = L a * L b :=
  cnt_mul (fun d e => Nat.gcd d e = d) ha hb hab fun d1 d2 h1 h2 => by
    have c12 := (hab.coprime_dvd_left h1).coprime_dvd_right (Nat.div_dvd_of_dvd h2)
    have c21 := (hab.symm.coprime_dvd_left h2).coprime_dvd_right (Nat.div_dvd_of_dvd h1)
    simp only [Nat.gcd_eq_left_iff_dvd]
    exact ⟨fun h => ⟨c12.dvd_of_dvd_mul_right ((Dvd.intro d2 rfl).trans h), c21.dvd_of_dvd_mul_left ((Dvd.intro_left d1 rfl).trans h)⟩,
      fun ⟨h3, h4⟩ => Nat.mul_dvd_mul h3 h4⟩

lemma tau_pp {p : ℕ} (hp : p.Prime) (f : ℕ) : (p ^ f).divisors.card = f + 1 := by rw [Nat.divisors_prime_pow hp, card_map, card_range]

lemma u_pp {p : ℕ} (hp : p.Prime) {f : ℕ} (hf : 1 ≤ f) : U (p ^ f) = 2 := by
  rw [U, Nat.divisors_prime_pow hp, filter_map, card_map]
  have h1 : (range (f + 1)).filter (fun x => Nat.gcd (p ^ x) (p ^ f / p ^ x) = 1) = {0, f} := by
    ext x; simp only [mem_filter, mem_range, mem_insert, mem_singleton]; constructor
    · rintro ⟨hx, hg⟩; rw [Nat.pow_div (by omega) hp.pos] at hg; by_contra hc
      exact hp.one_lt.ne' (Nat.dvd_one.1 (hg ▸ Nat.dvd_gcd (dvd_pow_self p (by omega)) (dvd_pow_self p (by omega))))
    · rintro (rfl | rfl) <;> simp [hp.pos]
  change ((range (f + 1)).filter fun x => Nat.gcd (p ^ x) (p ^ f / p ^ x) = 1).card = 2
  rw [h1, card_pair (by omega)]

lemma l_pp {p : ℕ} (hp : p.Prime) (f : ℕ) : L (p ^ f) = f / 2 + 1 := by
  rw [L, Nat.divisors_prime_pow hp, filter_map, card_map]
  have h1 : (range (f + 1)).filter (fun x => Nat.gcd (p ^ x) (p ^ f / p ^ x) = p ^ x) = range (f / 2 + 1) := by
    ext x; simp only [mem_filter, mem_range]
    refine ⟨fun ⟨hx, hg⟩ => ?_, fun hx => ⟨by omega, ?_⟩⟩
    · rw [Nat.pow_div (by omega) hp.pos, Nat.gcd_eq_left_iff_dvd, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hg; omega
    · rw [Nat.pow_div (by omega) hp.pos, Nat.gcd_eq_left_iff_dvd, Nat.pow_dvd_pow_iff_le_right hp.one_lt]; omega
  change ((range (f + 1)).filter fun x => Nat.gcd (p ^ x) (p ^ f / p ^ x) = p ^ x).card = _
  rw [h1, card_range]

lemma u_le_l (m : ℕ) (hm : ∀ p, p.Prime → p ∣ m → p ^ 2 ∣ m) : U m ≤ L m := by
  revert hm
  refine Nat.recOnPosPrimePosCoprime (motive := fun m => (∀ p, p.Prime → p ∣ m → p ^ 2 ∣ m) → U m ≤ L m) ?_ ?_ ?_ ?_ m
  · intro p n hp hn hm
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 (hm p hp (dvd_pow_self p (by omega)))
    rw [u_pp hp (by omega), l_pp hp]; omega
  · intro _; simp [U, L]
  · intro _; decide
  · intro a b ha hb hab iha ihb hm
    rw [u_mul (by omega) (by omega) hab, l_mul (by omega) (by omega) hab]
    exact Nat.mul_le_mul
      (iha fun p hp hpa => ((hab.coprime_dvd_left hpa).pow_left 2).dvd_of_dvd_mul_right (hm p hp (hpa.mul_right b)))
      (ihb fun p hp hpb => ((hab.symm.coprime_dvd_left hpb).pow_left 2).dvd_of_dvd_mul_left (hm p hp (hpb.mul_left a)))

theorem OMA.solution : type_of% @OMA.S_oeis_a376687.main := by
  intro k ⟨hk1, hrec⟩ ⟨d, hd, hpf, hnd1, hnd2⟩
  have hk0 : k ≠ 0 := by omega
  have hdd := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  generalize k / d = d2 at hpf hnd1 hnd2 hdd
  have hd0 : d ≠ 0 := fun h => hk0 (by rw [h, zero_mul] at hdd; exact hdd.symm)
  have hd20 : d2 ≠ 0 := fun h => hk0 (by rw [h, mul_zero] at hdd; exact hdd.symm)
  have hpow (p : ℕ) (hp : p.Prime) (hpk : p ∣ k) : p ^ 2 ∣ k := by
    rw [← hdd] at hpk ⊢; rw [pow_two]
    rcases hp.dvd_mul.1 hpk with h | h
    · exact Nat.mul_dvd_mul h (Nat.mem_primeFactors.1 (hpf ▸ Nat.mem_primeFactors.2 ⟨hp, h, hd0⟩)).2.1
    · exact Nat.mul_dvd_mul (Nat.mem_primeFactors.1 (hpf.symm ▸ Nat.mem_primeFactors.2 ⟨hp, h, hd20⟩)).2.1 h
  have hcube (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x.primeFactors = y.primeFactors) (hnd : ¬ x ∣ y) :
      ∃ p, p.Prime ∧ p ^ 2 ∣ x ∧ p ∣ y ∧ y.factorization p < x.factorization p := by
    rw [← Nat.factorization_le_iff_dvd hx hy, Finsupp.le_def] at hnd; push_neg at hnd; obtain ⟨p, hp⟩ := hnd
    have hpx : p ∈ x.primeFactors := by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    have hpp := (Nat.mem_primeFactors.1 hpx).1; have hpy := (Nat.mem_primeFactors.1 (hxy ▸ hpx)).2.1
    have := hpp.factorization_pos_of_dvd hy hpy
    exact ⟨p, hpp, (hpp.pow_dvd_iff_le_factorization hx).2 (by omega), hpy, hp⟩
  obtain ⟨p1, hp1, h1a, h1b, _⟩ := hcube d d2 hd0 hd20 hpf hnd1
  have hc1 : p1 ^ 3 ∣ k := by rw [← hdd, show p1 ^ 3 = p1 ^ 2 * p1 by ring]; exact Nat.mul_dvd_mul h1a h1b
  obtain ⟨P, hPmem, hPmax⟩ := exists_max_image k.primeFactors id ⟨p1, Nat.mem_primeFactors.2 ⟨hp1, (dvd_pow_self p1 (by decide)).trans hc1, hk0⟩⟩
  have hP := (Nat.mem_primeFactors.1 hPmem).1; have hPk := (Nat.mem_primeFactors.1 hPmem).2.1
  obtain ⟨q, hq, hPq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul P hP.ne_zero
  have hqk : ¬ q ∣ k := fun h => by have := hPmax q (Nat.mem_primeFactors.2 ⟨hq, h, hk0⟩); dsimp only [id] at this; omega
  have hpm (a m : ℕ) (hk : k = a * m) (cam : a.Coprime m) (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) : p ^ 2 ∣ m :=
    ((cam.symm.coprime_dvd_left hpm).pow_left 2).dvd_of_dvd_mul_left (hk ▸ hpow p hp (hk ▸ hpm.mul_left a))
  have fin (a b m : ℕ) (hk : k = a * m) (ha : 1 < a) (hb : 1 < b) (hba : b < a) (cam : a.Coprime m) (cbm : b.Coprime m)
      (H : a.divisors.card * m.divisors.card + U b * U m + 2 * (L b * L m) ≤
        b.divisors.card * m.divisors.card + U a * U m + 2 * (L a * L m)) : False := by
    have hm0 : m ≠ 0 := fun h => hk0 (by rw [h, mul_zero] at hk; exact hk)
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have h1 := (bds (by nlinarith : 1 < a * m)).2; have h2 := (bds (by nlinarith : 1 < b * m)).1
    rw [u_mul (by omega) hm0 cam, l_mul (by omega) hm0 cam, cam.card_divisors_mul] at h1
    rw [u_mul (by omega) hm0 cbm, l_mul (by omega) hm0 cbm, cbm.card_divisors_mul] at h2
    have h5 := hrec (b * m) (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hm0)) (hk ▸ mul_lt_mul_of_pos_right hba (Nat.pos_of_ne_zero hm0))
    rw [hk] at h5; omega
  by_cases h3 : P ^ 3 ∣ k
  · obtain ⟨e, m, hPm, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 P hP.ne_one
    have cPm := hP.coprime_iff_not_dvd.2 hPm
    have he : 3 ≤ e := (Nat.pow_dvd_pow_iff_le_right hP.one_lt).1 ((cPm.pow_left 3).dvd_of_dvd_mul_right (hkm ▸ h3))
    have cqm := hq.coprime_iff_not_dvd.2 fun h => hqk (hkm ▸ h.mul_left _)
    have cPq : (P ^ (e - 2)).Coprime (q ^ 1) := ((Nat.coprime_primes hP hq).2 (by omega)).pow _ _
    have hUL := u_le_l m (hpm _ _ hkm (cPm.pow_left e))
    refine fin (P ^ e) (P ^ (e - 2) * q ^ 1) m hkm (Nat.one_lt_pow (by omega) hP.one_lt)
      (by rw [pow_one]; exact lt_of_lt_of_le hq.one_lt (Nat.le_mul_of_pos_left _ (pow_pos hP.pos _))) ?_
      (cPm.pow_left e) ((cPm.pow_left (e - 2)).mul_left (cqm.pow_left 1)) ?_
    · have h8 : q < P ^ 2 := by
        have : q ≠ P * P := fun h => Nat.not_prime_mul hP.ne_one hP.ne_one (h ▸ hq)
        have := Nat.mul_le_mul_right P hP.two_le; rw [pow_two]; omega
      rw [show P ^ e = P ^ (e - 2) * P ^ 2 by rw [← pow_add]; congr 1; omega, pow_one]
      exact mul_lt_mul_of_pos_left h8 (pow_pos hP.pos _)
    · rw [tau_pp hP, u_pp hP (by omega), l_pp hP, cPq.card_divisors_mul,
        u_mul (pow_ne_zero _ hP.ne_zero) (pow_ne_zero _ hq.ne_zero) cPq, l_mul (pow_ne_zero _ hP.ne_zero) (pow_ne_zero _ hq.ne_zero) cPq,
        tau_pp hP, tau_pp hq, u_pp hP (by omega), u_pp hq (by omega), l_pp hP, l_pp hq,
        show (e - 2) / 2 + 1 = e / 2 by omega, show (1 / 2 + 1 : ℕ) = 1 by decide]
      have hT : (e + 1) * m.divisors.card ≤ (e - 2 + 1) * (1 + 1) * m.divisors.card := Nat.mul_le_mul_right _ (by omega)
      nlinarith
  · have hp1P : p1 ≠ P := fun h => h3 (h ▸ hc1)
    obtain ⟨e, m1, hPm1, hkm1⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 P hP.ne_one
    have cPm1 := hP.coprime_iff_not_dvd.2 hPm1
    have he : e = 2 := by
      have : 2 ≤ e := (Nat.pow_dvd_pow_iff_le_right hP.one_lt).1 ((cPm1.pow_left 2).dvd_of_dvd_mul_right (hkm1 ▸ hpow P hP hPk))
      have : ¬ 3 ≤ e := fun h => h3 (hkm1 ▸ (pow_dvd_pow P h).mul_right m1)
      omega
    subst he
    have hm10 : m1 ≠ 0 := fun h => hk0 (by rw [h, mul_zero] at hkm1; exact hkm1)
    obtain ⟨f, m, hpm1, hm1⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm10 p1 hp1.ne_one
    have cpm := hp1.coprime_iff_not_dvd.2 hpm1; have cp1P := (Nat.coprime_primes hp1 hP).2 hp1P
    have hf : 3 ≤ f := (Nat.pow_dvd_pow_iff_le_right hp1.one_lt).1
      ((cpm.pow_left 3).dvd_of_dvd_mul_right ((cp1P.pow 3 2).dvd_of_dvd_mul_left (by rw [← hm1, ← hkm1]; exact hc1)))
    have hkm : k = P ^ 2 * p1 ^ f * m := by rw [hkm1, hm1, mul_assoc]
    have cPm := cPm1.coprime_dvd_right (Dvd.intro_left (p1 ^ f) hm1.symm)
    have cqm := hq.coprime_iff_not_dvd.2 fun h => hqk (hkm ▸ h.mul_left _)
    have cPq0 := (Nat.coprime_primes hP hq).2 (by omega)
    have cp1q := (Nat.coprime_primes hp1 hq).2 fun h => hqk (h ▸ (dvd_pow_self p1 (by decide)).trans hc1)
    have cam := (cPm.pow_left 2).mul_left (cpm.pow_left f)
    have cbm := (cPm.pow_left 1).mul_left ((cpm.pow_left (f - 1)).mul_left (cqm.pow_left 1))
    have cA := cp1P.symm.pow 2 f; have cB1 := (cp1P.symm.pow 1 (f - 1)).mul_right (cPq0.pow 1 1); have cB2 := cp1q.pow (f - 1) 1
    have hUL := u_le_l m (hpm _ _ hkm cam)
    refine fin (P ^ 2 * p1 ^ f) (P ^ 1 * (p1 ^ (f - 1) * q ^ 1)) m hkm
      (lt_of_lt_of_le (Nat.one_lt_pow (by decide) hP.one_lt) (Nat.le_mul_of_pos_right _ (pow_pos hp1.pos _)))
      (lt_of_lt_of_le (by rw [pow_one]; exact hP.one_lt) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hq.pos _)))) ?_ cam cbm ?_
    · have h11 : q < P * p1 := by
        have : q ≠ P * p1 := fun h => Nat.not_prime_mul hP.ne_one hp1.ne_one (h ▸ hq)
        have := Nat.mul_le_mul_left P hp1.two_le; omega
      rw [show P ^ 2 * p1 ^ f = P ^ 1 * p1 ^ (f - 1) * (P * p1) by rw [show p1 ^ f = p1 ^ (f - 1) * p1 by rw [← pow_succ]; congr 1; omega]; ring,
        show P ^ 1 * (p1 ^ (f - 1) * q ^ 1) = P ^ 1 * p1 ^ (f - 1) * q by ring]
      exact mul_lt_mul_of_pos_left h11 (Nat.mul_pos (pow_pos hP.pos _) (pow_pos hp1.pos _))
    · rw [cA.card_divisors_mul, u_mul (pow_ne_zero _ hP.ne_zero) (pow_ne_zero _ hp1.ne_zero) cA, l_mul (pow_ne_zero _ hP.ne_zero) (pow_ne_zero _ hp1.ne_zero) cA,
        cB1.card_divisors_mul, u_mul (pow_ne_zero _ hP.ne_zero) (mul_ne_zero (pow_ne_zero _ hp1.ne_zero) (pow_ne_zero _ hq.ne_zero)) cB1,
        l_mul (pow_ne_zero _ hP.ne_zero) (mul_ne_zero (pow_ne_zero _ hp1.ne_zero) (pow_ne_zero _ hq.ne_zero)) cB1,
        cB2.card_divisors_mul, u_mul (pow_ne_zero _ hp1.ne_zero) (pow_ne_zero _ hq.ne_zero) cB2, l_mul (pow_ne_zero _ hp1.ne_zero) (pow_ne_zero _ hq.ne_zero) cB2,
        tau_pp hP, tau_pp hp1, tau_pp hP, tau_pp hp1, tau_pp hq, u_pp hP (by decide), u_pp hp1 (by omega), u_pp hP (by decide), u_pp hp1 (by omega),
        u_pp hq (by decide), l_pp hP, l_pp hp1, l_pp hP, l_pp hp1, l_pp hq, show (1 / 2 + 1 : ℕ) = 1 by decide, show (2 / 2 + 1 : ℕ) = 2 by decide]
      have hT : (2 + 1) * (f + 1) * m.divisors.card ≤ (1 + 1) * ((f - 1 + 1) * (1 + 1)) * m.divisors.card := Nat.mul_le_mul_right _ (by omega)
      have hL := Nat.mul_le_mul_right (L m) (show 2 * ((f - 1) / 2 + 1) + 4 ≤ 4 * (f / 2 + 1) by omega)
      nlinarith

end
