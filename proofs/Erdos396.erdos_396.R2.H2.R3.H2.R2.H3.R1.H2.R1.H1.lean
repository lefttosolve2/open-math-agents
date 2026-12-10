import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1_H2_R1

open Finset

namespace OMATplA6de


theorem sumVal (p L : ℕ) [Fact p.Prime] :
    ∑ i ∈ range L, padicValNat p (i + 1) = padicValNat p L.factorial := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero L) (Nat.factorial_ne_zero L), add_comm]

theorem padicValNat_sub_le_of_dvd_succ {p n i L : ℕ} (hp : p.Prime) (hi : i < n)
    (hdvd : p ^ L ∣ n + 1) (hlt : padicValNat p (i + 1) < L) :
    padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p (i + 1)
  by_contra hgt
  have hv1 : v + 1 ≤ padicValNat p (n - i) := by omega
  have hdvd_sub : p ^ (v + 1) ∣ n - i := by
    rw [padicValNat_dvd_iff_le (by omega : n - i ≠ 0)]
    exact hv1
  have hdvd_n1 : p ^ (v + 1) ∣ n + 1 :=
    (Nat.pow_dvd_pow p (by omega : v + 1 ≤ L)).trans hdvd
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hdvd_i1 : p ^ (v + 1) ∣ i + 1 :=
    (Nat.dvd_add_right hdvd_sub).mp (hsum.symm ▸ hdvd_n1)
  have hle : v + 1 ≤ padicValNat p (i + 1) :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero i)).mp hdvd_i1
  omega

theorem f5 : ∀ p k n : ℕ, p.Prime → k < n → p ^ (k + 1) ∣ n + 1 →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ k + 1 := by
  intro p k n hp hkn hd
  have : Fact p.Prime := ⟨hp⟩
  have hterm : ∀ i ∈ range (k + 1), padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hlt : padicValNat p (i + 1) < k + 1 := by
      have h1 : p ^ padicValNat p (i + 1) ≤ i + 1 :=
        Nat.le_of_dvd (Nat.succ_pos i) pow_padicValNat_dvd
      have h2 : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp.one_lt
      by_contra hc
      push_neg at hc
      have := Nat.pow_le_pow_right hp.pos hc
      omega
    exact padicValNat_sub_le_of_dvd_succ hp (by omega) hd hlt
  calc ∑ i ∈ range (k + 1), padicValNat p (n - i)
      ≤ ∑ i ∈ range (k + 1), padicValNat p (i + 1) := sum_le_sum hterm
    _ = padicValNat p (k + 1).factorial := sumVal p (k + 1)
    _ ≤ k + 1 := by
      have h := sub_one_mul_padicValNat_factorial (p := p) (k + 1)
      have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      have : padicValNat p (k + 1).factorial ≤ (p - 1) * padicValNat p (k + 1).factorial :=
        Nat.le_mul_of_pos_left _ hp1
      omega

section SqSieve
open scoped Classical


theorem f21 : ∀ p d : ℕ, 2 ≤ p → ((Finset.range (p ^ d)).filter
    (fun c => ∀ r ∈ Finset.range d, 2 * ((c / p ^ r) % p) < p)).card ≤ ((p + 1) / 2) ^ d := by
  intro p d hp
  induction d with
  | zero => simp
  | succ d ih =>
    have hp0 : 0 < p := by omega
    set A := (range p).filter (fun a => 2 * a < p) with hA
    set Sd := (range (p ^ d)).filter (fun c => ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p) with hSd
    have hsub : (range (p ^ (d + 1))).filter (fun c => ∀ r ∈ range (d + 1), 2 * ((c / p ^ r) % p) < p)
        ⊆ (A ×ˢ Sd).image (fun x => x.1 + p * x.2) := by
      intro c hc
      simp only [mem_filter, mem_range] at hc
      obtain ⟨hcl, hcr⟩ := hc
      rw [mem_image]
      refine ⟨(c % p, c / p), ?_, ?_⟩
      · simp only [mem_product, hA, hSd, mem_filter, mem_range]
        refine ⟨⟨Nat.mod_lt _ hp0, ?_⟩, ?_, ?_⟩
        · have := hcr 0 (by omega)
          simpa using this
        · rw [Nat.div_lt_iff_lt_mul hp0]
          rw [pow_succ] at hcl
          exact hcl
        · intro r hr
          have := hcr (r + 1) (by omega)
          rwa [Nat.div_div_eq_div_mul, ← pow_succ']
      · simp only
        exact Nat.mod_add_div c p
    have hAc : A.card ≤ (p + 1) / 2 := by
      calc A.card ≤ (range ((p + 1) / 2)).card := by
            apply card_le_card
            intro a ha
            simp only [hA, mem_filter, mem_range] at ha ⊢
            omega
        _ = (p + 1) / 2 := card_range _
    calc _ ≤ ((A ×ˢ Sd).image (fun x => x.1 + p * x.2)).card := by convert card_le_card hsub
      _ ≤ (A ×ˢ Sd).card := card_image_le
      _ = A.card * Sd.card := card_product _ _
      _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ d := Nat.mul_le_mul hAc ih
      _ = ((p + 1) / 2) ^ (d + 1) := by ring

end SqSieve


theorem desc9_zero (m p : ℕ) (hm : 9 ≤ m) (hp : p.Prime) (hmp : m < p) :
    (m.descFactorial 9).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have h2 : p ∣ m.factorial := by
    rw [← Nat.factorial_mul_descFactorial (by omega : 9 ≤ m)]
    exact Dvd.dvd.mul_left hd _
  have := (Nat.Prime.dvd_factorial hp).mp h2
  omega


theorem f28 : ∀ m p : ℕ, 9 ≤ m → p.Prime → m < p → (m.descFactorial 9).factorization p = 0 := desc9_zero

section Popcount


theorem pc_count_one_eq_sum : ∀ l : List ℕ, (∀ x ∈ l, x < 2) → l.count 1 = l.sum
  | [], _ => rfl
  | a :: l, h => by
    have ha : a < 2 := h a (by simp)
    have ih := pc_count_one_eq_sum l (fun x hx => h x (by simp [hx]))
    rw [List.count_cons, List.sum_cons, ih]
    interval_cases a <;> simp <;> omega

theorem f18 : ∀ m : ℕ, (Nat.factorial m).factorization 2 + (Nat.digits 2 m).count 1 = m := by
  intro m
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_factorial (p := 2) m
  have hle := Nat.digit_sum_le 2 m
  have hc : (Nat.digits 2 m).count 1 = (Nat.digits 2 m).sum :=
    pc_count_one_eq_sum _ (fun x hx => Nat.digits_lt_base (by norm_num) hx)
  rw [Nat.factorization_def _ Nat.prime_two, hc]
  simp only [show (2:ℕ) - 1 = 1 from rfl, one_mul] at h
  omega


end Popcount

section KummerDigit


theorem kd_aux (p n : ℕ) (hp : 0 < p) :
    ∀ j : ℕ, (∀ r < j, 2 * ((n / p ^ r) % p) < p) → 2 * (n % p ^ j) < p ^ j := by
  intro j
  induction j with
  | zero => intro _; simp [Nat.mod_one]
  | succ j ih =>
    intro h
    have h1 : 2 * (n % p ^ j) < p ^ j := ih (fun r hr => h r (by omega))
    have h2 : 2 * ((n / p ^ j) % p) < p := h j (by omega)
    have e : n % p ^ (j + 1) = n % p ^ j + p ^ j * ((n / p ^ j) % p) := Nat.mod_pow_succ
    have m : p ^ j * (2 * ((n / p ^ j) % p) + 1) ≤ p ^ j * p := Nat.mul_le_mul_left _ h2
    have e2 : p ^ j * (2 * ((n / p ^ j) % p) + 1) = 2 * (p ^ j * ((n / p ^ j) % p)) + p ^ j := by ring
    have e3 : p ^ (j + 1) = p ^ j * p := pow_succ p j
    rw [e, e3]
    omega

theorem kd_carry_to_digit : ∀ p n : ℕ, p.Prime → (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) →
    (p ≤ 2 * (n % p) ∨ ∃ r : ℕ, 1 ≤ r ∧ p ≤ 2 * ((n / p ^ r) % p)) := by
  intro p n hp ⟨j, _, hc⟩
  by_contra hne
  push Not at hne
  obtain ⟨h0, hr⟩ := hne
  have hall : ∀ r < j, 2 * ((n / p ^ r) % p) < p := by
    intro r _
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simpa using h0
    · exact hr r hr1
  have := kd_aux p n hp.pos j hall
  omega


theorem kd_digit_to_carry (p m s : ℕ) (hr : p ≤ 2 * (m / p ^ s % p)) : p ^ (s + 1) ≤ 2 * (m % p ^ (s + 1)) := by
  rw [Nat.mod_pow_succ, pow_succ]
  calc p ^ s * p = p * p ^ s := by ring
    _ ≤ 2 * (m / p ^ s % p) * p ^ s := Nat.mul_le_mul_right _ hr
    _ = 2 * (p ^ s * (m / p ^ s % p)) := by ring
    _ ≤ 2 * (m % p ^ s + p ^ s * (m / p ^ s % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)

theorem f20 : ∀ p n : ℕ, p.Prime → (p ∣ n.centralBinom ↔ ∃ r : ℕ, p ≤ 2 * ((n / p ^ r) % p)) := by
  intro p n hp
  haveI := Fact.mk hp
  have hv : padicValNat p n.centralBinom =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ n % p ^ i + (2 * n - n) % p ^ i)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact padicValNat_choose (by omega) (by omega)
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at hv
  rw [dvd_iff_padicValNat_ne_zero (Nat.centralBinom_ne_zero n), hv, Ne, Finset.card_eq_zero,
    ← Ne, ← Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨i, hi⟩
    rw [Finset.mem_filter, Finset.mem_Ico] at hi
    have hc : p ^ i ≤ 2 * (n % p ^ i) := by rw [two_mul]; exact hi.2
    rcases kd_carry_to_digit p n hp ⟨i, hi.1.1, hc⟩ with h0 | ⟨r, _, hr⟩
    · exact ⟨0, by simpa using h0⟩
    · exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩
    have hc := kd_digit_to_carry p n r hr
    have hle : 2 * (n % p ^ (r + 1)) ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.mod_le _ _)
    have hlog := Nat.le_log_of_pow_le hp.one_lt (hc.trans hle)
    refine ⟨r + 1, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [← two_mul]; exact hc


end KummerDigit


end OMATplA6de

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1_H2_R1.H1 := OMATplA6de.f21
