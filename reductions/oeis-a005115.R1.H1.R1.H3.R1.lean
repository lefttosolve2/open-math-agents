import OMAReductions.R_oeis_a005115_R1_H1_R1
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Primorial

namespace OMA.R_oeis_a005115_R1_H1_R1_H3_R1

open Finset

lemma box_size {n : ℕ} (hn : 1 ≤ n) (hc : ¬ n.Prime) :
    let w := primorial n
    let L := n.factorial / (n * w)
    0 < L ∧ n * L * w ≤ n.factorial := by
  dsimp only
  have hw : primorial n ≤ (n - 1).factorial := by
    unfold primorial
    rw [OMA.R_oeis_a005115_R1.primorial_succ_eq_of_not_prime hc]
    exact OMA.R_oeis_a005115_R1.primorial_le_factorial hn
  constructor
  · apply Nat.div_pos _ (Nat.mul_pos hn (primorial_pos n))
    exact (Nat.mul_le_mul_left n hw).trans_eq (Nat.mul_factorial_pred (by omega))
  · rw [mul_right_comm, mul_comm]
    exact Nat.div_mul_le_self _ _

lemma term_le {t k i L w : ℕ} (ht : t ≤ L) (hk : k ≤ L) :
    1 + (t + i * k) * w ≤ 1 + (i + 1) * L * w := by
  rw [Nat.succ_mul, add_comm (i * L) L]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right w
    (Nat.add_le_add ht (Nat.mul_le_mul_left i hk))) 1

lemma first_half_bound {n t k i L w : ℕ} (ho : Odd n) (hi : i < n / 2)
    (ht : 1 ≤ t) (htL : t ≤ L) (hk : k ≤ L) (hw : 0 < w)
    (hL : n * L * w ≤ n.factorial) :
    2 * (1 + (t + i * k) * w) ≤ n.factorial + 1 := by
  have hodd := Nat.odd_iff.mp ho
  have hindex : 2 * (i + 1) + 1 ≤ n := by omega
  have hscaled := Nat.mul_le_mul_right w (Nat.mul_le_mul_right L hindex)
  have hbase := Nat.mul_pos (ht.trans htL) hw
  have ht' := term_le (i := i) (w := w) htL hk
  rw [add_mul, one_mul, add_mul, mul_assoc 2, mul_assoc 2] at hscaled
  omega

lemma early_prime {x y : ℕ} (hx : 1 < x) (hr : y < x.minFac)
    (hu : x < (y + 1) ^ 2) : x.Prime := by
  by_contra hc
  exact hu.not_ge ((Nat.pow_le_pow_left hr 2).trans (Nat.minFac_sq_le_self (by omega) hc))

lemma balanced_factors {x y : ℕ} (hx : 1 < x) (hr : y < x.minFac)
    (hu : x < 2 * (y + 1) ^ 2) (hc : ¬ x.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ y < p ∧ p ≤ q ∧ q ≤ 2 * y + 1 ∧ x = p * q := by
  let q := x / x.minFac
  have hp := Nat.minFac_prime (show x ≠ 1 by omega)
  have hq : x.minFac ≤ q := Nat.minFac_le_div (by omega) hc
  have hfac : x.minFac * q = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hupper : q < 2 * (y + 1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := y + 1)
    calc
      (y + 1) * q ≤ x.minFac * q := Nat.mul_le_mul_right q hr
      _ = x := hfac
      _ < 2 * (y + 1) ^ 2 := hu
      _ = (y + 1) * (2 * (y + 1)) := by ring
  have hqprime : q.Prime := by
    have hq2 := hp.two_le.trans hq
    have hd : q ∣ x := ⟨x.minFac, by rw [mul_comm, hfac]⟩
    have hsmall := Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd q).trans hd)
    apply early_prime (y := x.minFac - 1) hq2 (by omega)
    rw [Nat.sub_add_cancel hp.pos]
    exact lt_of_lt_of_le (show q < 2 * x.minFac by omega)
      (by rw [pow_two]; exact Nat.mul_le_mul_right _ hp.two_le)
  exact ⟨x.minFac, q, hp, hqprime, hr, hq, by omega, hfac.symm⟩

lemma wheel_sieve {n t y : ℕ} (ht : 0 < t) :
    y < (1 + t * primorial n).minFac ↔
      ∀ p ∈ Ioc n y, Nat.Prime p → ¬ p ∣ 1 + t * primorial n := by
  constructor
  · intro h p hmem hp hd
    exact h.not_ge ((Nat.minFac_le_of_dvd hp.two_le hd).trans (mem_Ioc.mp hmem).2)
  · intro h
    let p := (1 + t * primorial n).minFac
    have hpos := Nat.mul_pos ht (primorial_pos n)
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ 1 + t * primorial n := Nat.minFac_dvd _
    have hlarge : n < p := by
      by_contra! hsmall
      have hw : p ∣ primorial n := by
        unfold primorial
        exact dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)
      have ht' : p ∣ t * primorial n := dvd_mul_of_dvd_right hw t
      exact hp.not_dvd_one ((Nat.dvd_add_iff_left ht').mpr hd)
    exact lt_of_not_ge (fun hpy => h p (mem_Ioc.mpr ⟨hlarge, hpy⟩) hp hd)

lemma factor_recovery {p q t k i w : ℕ} (hw : 0 < w)
    (hf : 1 + (t + i * k) * w = p * q) :
    w ∣ p * q - 1 ∧ (p * q - 1) / w = t + i * k := by
  rw [← hf, Nat.add_sub_cancel_left]
  exact ⟨dvd_mul_left _ _, Nat.mul_div_cancel _ hw⟩

lemma product_minFac {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    (p * q).minFac = p := by
  have ht : 1 < p * q := lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_right _ hq.pos)
  have hr := Nat.minFac_prime (show p * q ≠ 1 by omega)
  have hle := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases hr.dvd_mul.mp (Nat.minFac_dvd (p * q)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp h
  · exact le_antisymm hle (hpq.trans_eq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm)

lemma product_not_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ¬ (p * q).Prime := by
  intro h
  have he := (Nat.prime_dvd_prime_iff_eq hp h).mp (dvd_mul_right p q)
  exact (lt_mul_of_one_lt_right hp.pos hq.one_lt).ne he

lemma incidence_count {n L w y : ℕ} (ho : Odd n) (hw : 0 < w)
    (hL : n * L * w ≤ n.factorial) (hy : n.factorial + 1 < 2 * (y + 1) ^ 2) :
    let S := (Icc 1 L ×ˢ Icc 1 L).filter fun u =>
      u.1 < u.2 ∧ ∀ j : Fin n, y < (1 + (u.1 + j.val * u.2) * w).minFac
    let B := (S ×ˢ range n).filter fun u =>
      ¬ (1 + (u.1.1 + u.2 * u.1.2) * w).Prime
    let P := (Ioc y (2 * y + 1)).filter Nat.Prime
    let T := (Icc 1 L ×ˢ (P ×ˢ P)).filter fun z =>
      let b := (z.2.1 * z.2.2 - 1) / w
      z.2.1 ≤ z.2.2 ∧ w ∣ z.2.1 * z.2.2 - 1 ∧
      n / 2 ≤ b / z.1 ∧ b / z.1 < n ∧ 0 < b % z.1 ∧
      ∀ j : Fin n, j.val ≠ b / z.1 → y < (1 + (b % z.1 + j.val * z.1) * w).minFac
    B.card = T.card := by
  intro S B P T
  let g : ℕ × ℕ × ℕ → (ℕ × ℕ) × ℕ := fun z =>
    let b := (z.2.1 * z.2.2 - 1) / w
    ((b % z.1, z.1), b / z.1)
  let f : (ℕ × ℕ) × ℕ → ℕ × ℕ × ℕ := fun u =>
    let x := 1 + (u.1.1 + u.2 * u.1.2) * w
    (u.1.2, x.minFac, x / x.minFac)
  have hinv : ∀ z ∈ T, g z ∈ B ∧ f (g z) = z := by
    rintro ⟨k, p, q⟩ hz
    simp only [T, P, mem_filter, mem_product, mem_Icc, mem_Ioc] at hz
    obtain ⟨⟨⟨hk, hkL⟩, ⟨⟨⟨hpy, _⟩, hp⟩, ⟨_, hq⟩⟩⟩,
      hpq, hd, _, hi, ht, hr⟩ := hz
    let b := (p * q - 1) / w
    have hterm : 1 + (b % k + b / k * k) * w = p * q := by
      rw [Nat.mod_add_div', show b * w = p * q - 1 from Nat.div_mul_cancel hd]
      exact Nat.add_sub_of_le (Nat.mul_pos hp.pos hq.pos)
    have htk := Nat.mod_lt b hk
    constructor
    · simp only [B, S, g, mem_filter, mem_product, mem_Icc, mem_range]
      refine ⟨⟨⟨⟨⟨ht, htk.le.trans hkL⟩, hk, hkL⟩, htk, ?_⟩, hi⟩, ?_⟩
      · intro j
        by_cases hj : j.val = b / k
        · change y < (1 + (b % k + j.val * k) * w).minFac
          rw [hj, hterm, product_minFac hp hq hpq]
          exact hpy
        · exact hr j hj
      · change ¬ (1 + (b % k + b / k * k) * w).Prime
        rw [hterm]
        exact product_not_prime hp hq
    · change (k, (1 + (b % k + b / k * k) * w).minFac,
        (1 + (b % k + b / k * k) * w) / (1 + (b % k + b / k * k) * w).minFac) = _
      rw [hterm, product_minFac hp hq hpq, Nat.mul_div_cancel_left q hp.pos]
  apply le_antisymm
  · apply card_le_card_of_surjOn g
    rintro ⟨⟨t, k⟩, i⟩ hu
    change ((t, k), i) ∈ B at hu
    simp only [B, S, mem_filter, mem_product, mem_Icc, mem_range] at hu
    obtain ⟨⟨⟨⟨⟨ht, htL⟩, ⟨hk, hkL⟩⟩, htk, hr⟩, hi⟩, hc⟩ := hu
    have hx : 1 < 1 + (t + i * k) * w :=
      Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) hw)
    have hrough : y < (1 + (t + i * k) * w).minFac := hr ⟨i, hi⟩
    have hlate : n / 2 ≤ i := by
      by_contra! he
      have hearly := first_half_bound ho he ht htL hkL hw hL
      exact hc (early_prime hx hrough (by omega))
    have hupper : 1 + (t + i * k) * w < 2 * (y + 1) ^ 2 := by
      have hterm := term_le (i := i) (w := w) htL hkL
      have hlast : (i + 1) * L * w ≤ n * L * w :=
        Nat.mul_le_mul_right w (Nat.mul_le_mul_right L hi)
      omega
    obtain ⟨p, q, hp, hq, hpy, hpq, hqy, he⟩ := balanced_factors hx hrough hupper hc
    obtain ⟨hd, hb⟩ := factor_recovery hw he
    have hmod : (p * q - 1) / w % k = t := by
      rw [hb, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htk]
    have hdiv : (p * q - 1) / w / k = i := by
      rw [hb, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt htk, zero_add]
    refine ⟨(k, p, q), ?_, ?_⟩
    · change (k, p, q) ∈ T
      simp only [T, P, mem_filter, mem_product, mem_Icc, mem_Ioc, hmod, hdiv]
      exact ⟨⟨⟨hk, hkL⟩, ⟨⟨hpy, hpq.trans hqy⟩, hp⟩, ⟨hpy.trans_le hpq, hqy⟩, hq⟩,
        hpq, hd, hlate, hi, ht, fun j _ => hr j⟩
    · simp only [g, hmod, hdiv]
  · apply card_le_card_of_injOn g (fun z hz => (hinv z hz).1)
    intro z hz z' hz' he
    exact (hinv z hz).2.symm.trans ((congrArg f he).trans (hinv z' hz').2)

lemma obstruction_bound (S : Finset (ℕ × ℕ)) (n w : ℕ) :
    let G := S.filter fun u => ∀ j : Fin n, (1 + (u.1 + j.val * u.2) * w).Prime
    let B := (S ×ˢ range n).filter fun u =>
      ¬ (1 + (u.1.1 + u.2 * u.1.2) * w).Prime
    S.card ≤ G.card + B.card := by
  intro G B
  let bad := S.filter fun u => ¬ ∀ j : Fin n, (1 + (u.1 + j.val * u.2) * w).Prime
  have hbad : bad.card ≤ B.card := by
    apply card_le_card_of_surjOn Prod.fst
    intro u hu
    obtain ⟨hs, hfail⟩ := mem_filter.mp (show u ∈ bad from hu)
    obtain ⟨j, hj⟩ := not_forall.mp hfail
    refine ⟨(u, j.val), ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hs, mem_range.mpr j.isLt⟩, hj⟩
  have heq : G.card + bad.card = S.card :=
    card_filter_add_card_filter_not (s := S) (fun u : ℕ × ℕ => ∀ j : Fin n,
      (1 + (u.1 + j.val * u.2) * w).Prime)
  exact heq.ge.trans (Nat.add_le_add_left hbad _)

def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → Odd n → ¬ n.Prime →
    let w := primorial n
    let L := n.factorial / (n * w)
    let y := Nat.sqrt ((n.factorial + 1) / 2)
    let S := (Icc 1 L ×ˢ Icc 1 L).filter fun u =>
      u.1 < u.2 ∧ ∀ p ∈ Ioc n y, p.Prime →
        ∀ j : Fin n, ¬ p ∣ 1 + (u.1 + j.val * u.2) * w
    L ^ 2 ≤ n ^ n * S.card

def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n → Odd n → ¬ n.Prime →
    let w := primorial n
    let L := n.factorial / (n * w)
    let y := Nat.sqrt ((n.factorial + 1) / 2)
    let S := (Icc 1 L ×ˢ Icc 1 L).filter fun u =>
      u.1 < u.2 ∧ ∀ j : Fin n, y < (1 + (u.1 + j.val * u.2) * w).minFac
    let P := (Ioc y (2 * y + 1)).filter Nat.Prime
    let T := (Icc 1 L ×ˢ (P ×ˢ P)).filter fun z =>
      let b := (z.2.1 * z.2.2 - 1) / w
      z.2.1 ≤ z.2.2 ∧ w ∣ z.2.1 * z.2.2 - 1 ∧
      n / 2 ≤ b / z.1 ∧ b / z.1 < n ∧ 0 < b % z.1 ∧
      ∀ j : Fin n, j.val ≠ b / z.1 → y < (1 + (b % z.1 + j.val * z.1) * w).minFac
    2 * T.card ≤ S.card

lemma progression_count (h1 : H1) (h2 : H2) {n : ℕ} (hn : 28 ≤ n) (ho : Odd n)
    (hc : ¬ n.Prime) :
    let w := primorial n
    let L := n.factorial / (n * w)
    let y := Nat.sqrt ((n.factorial + 1) / 2)
    let S := (Icc 1 L ×ˢ Icc 1 L).filter fun u =>
      u.1 < u.2 ∧ ∀ j : Fin n, y < (1 + (u.1 + j.val * u.2) * w).minFac
    let G := S.filter fun u => ∀ j : Fin n, (1 + (u.1 + j.val * u.2) * w).Prime
    L ^ 2 ≤ n ^ n * (2 * G.card) := by
  intro w L y S G
  let B := (S ×ˢ range n).filter fun u =>
    ¬ (1 + (u.1.1 + u.2 * u.1.2) * w).Prime
  have hL : n * L * w ≤ n.factorial := (box_size (by omega) hc).2
  have hy : n.factorial + 1 < 2 * (y + 1) ^ 2 := by
    have h : (n.factorial + 1) / 2 < (y + 1) ^ 2 := Nat.lt_succ_sqrt' _
    omega
  have hcount : L ^ 2 ≤ n ^ n * S.card := by
    refine (h1 n hn ho hc).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro u hu
    obtain ⟨hbox, htk, hfree⟩ := mem_filter.mp hu
    have ht := (mem_Icc.mp (mem_product.mp hbox).1).1
    refine mem_filter.mpr ⟨hbox, htk, fun j => ?_⟩
    apply (wheel_sieve (n := n) (t := u.1 + j.val * u.2) (by omega)).mpr
    exact fun p hpy hp => hfree p hpy hp j
  have hbad : 2 * B.card ≤ S.card := by
    have hinc := incidence_count ho (primorial_pos n) hL hy
    exact (Nat.mul_le_mul_left 2 hinc.le).trans (h2 n hn ho hc)
  have hall : S.card ≤ G.card + B.card := obstruction_bound S n w
  exact hcount.trans (Nat.mul_le_mul_left _ (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a005115_R1_H1_R1.H3 := by
  intro h1 h2 n hn ho hc
  let w := primorial n
  let L := n.factorial / (n * w)
  let y := Nat.sqrt ((n.factorial + 1) / 2)
  let S := (Icc 1 L ×ˢ Icc 1 L).filter fun u =>
    u.1 < u.2 ∧ ∀ j : Fin n, y < (1 + (u.1 + j.val * u.2) * w).minFac
  let G := S.filter fun u => ∀ j : Fin n, (1 + (u.1 + j.val * u.2) * w).Prime
  obtain ⟨hpos, hL⟩ := box_size (by omega) hc
  have hcount : L ^ 2 ≤ n ^ n * (2 * G.card) := progression_count h1 h2 hn ho hc
  have hne : 0 < G.card := by
    by_contra! hempty
    rw [Nat.eq_zero_of_le_zero hempty, mul_zero, mul_zero] at hcount
    exact (Nat.pow_pos (show 0 < L from hpos)).not_ge hcount
  obtain ⟨⟨t, k⟩, hu⟩ := card_pos.mp hne
  simp only [G, S, mem_filter, mem_product, mem_Icc] at hu
  obtain ⟨⟨⟨⟨_, htL⟩, ⟨hk, hkL⟩⟩, _⟩, hap⟩ := hu
  have he (i : ℕ) : 1 + t * w + i * (k * w) = 1 + (t + i * k) * w := by ring
  refine ⟨1 + t * w, k, hk, ?_, ?_⟩
  · change 1 + t * w + (n - 1) * (k * w) ≤ n.factorial + 1
    rw [he]
    have hterm := term_le (i := n - 1) (w := w) htL hkL
    rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at hterm
    have hb : n * L * w ≤ n.factorial := hL
    omega
  · intro i
    change (1 + t * w + i.val * (k * w)).Prime
    rw [he]
    exact hap i

end OMA.R_oeis_a005115_R1_H1_R1_H3_R1
