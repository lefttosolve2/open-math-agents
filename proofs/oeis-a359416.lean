import OMAStatements.S_oeis_a359416
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof for OEIS A359416 (Sycamore's right-to-left Doudna variant)

We prove that the sequence defined by `OMA.S_oeis_a359416.sequence` is a bijection on positive
integers, maps primes in strictly increasing order, and satisfies `sequence (2 * n) = 2 * sequence n`.
-/

namespace OMA.A359416Proof

open Finset
open OMA.S_oeis_a359416

private lemma base_pos (n : ℕ) : 0 < base n :=
  Nat.pow_pos (by omega)

private lemma base_le {n : ℕ} (hn : 0 < n) : base n ≤ n :=
  Nat.pow_log_le_self 2 hn.ne'

private lemma lt_two_mul_base (n : ℕ) : n < 2 * base n := by
  have h := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  rw [pow_succ'] at h
  exact h

private lemma base_eq_of_bounds {n d : ℕ} (h1 : 2 ^ d ≤ n) (h2 : n < 2 ^ (d + 1)) :
    base n = 2 ^ d := by
  have hn : n ≠ 0 := by
    have : 0 < 2 ^ d := Nat.pow_pos (by omega)
    omega
  have hle : d ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) h1
  have hlt : Nat.log 2 n < d + 1 := Nat.log_lt_of_lt_pow hn h2
  have heq : Nat.log 2 n = d := by omega
  simp only [base, heq]

private lemma base_two : base 2 = 2 := by
  simpa using base_eq_of_bounds (n := 2) (d := 1) (by omega) (by omega)

private lemma base_two_mul {n : ℕ} (hn : 0 < n) : base (2 * n) = 2 * base n := by
  have h1 : 2 ^ (Nat.log 2 n + 1) ≤ 2 * n := by
    rw [pow_succ']
    have := base_le hn
    dsimp [base] at this
    omega
  have h2 : 2 * n < 2 ^ (Nat.log 2 n + 1 + 1) := by
    rw [pow_succ', pow_succ']
    have := lt_two_mul_base n
    dsimp [base] at this
    omega
  have hb := base_eq_of_bounds h1 h2
  rw [pow_succ'] at hb
  exact hb

private lemma base_mirror (n : ℕ) : base (mirror n) = base n := by
  unfold mirror
  split_ifs with h
  · rfl
  · push Not at h
    have hn : 0 < n := Nat.pos_of_ne_zero h.1
    have hne : n ≠ 2 ^ Nat.log 2 n := h.2
    have hle : 2 ^ Nat.log 2 n ≤ n := base_le hn
    have hlt : n < 2 * 2 ^ Nat.log 2 n := lt_two_mul_base n
    apply base_eq_of_bounds
    · change 2 ^ Nat.log 2 n ≤ 3 * 2 ^ Nat.log 2 n - n; omega
    · rw [pow_succ']; change 3 * 2 ^ Nat.log 2 n - n < 2 * 2 ^ Nat.log 2 n; omega

private lemma mirror_eq_zero_iff (n : ℕ) : mirror n = 0 ↔ n = 0 := by
  unfold mirror
  split_ifs with h
  · rfl
  · push Not at h
    have hlt := lt_two_mul_base n
    have hbp := base_pos n
    omega

private lemma mirror_eq_base_iff (n : ℕ) : mirror n = base n ↔ n = base n := by
  unfold mirror
  split_ifs with h
  · rcases h with rfl | h
    · simp [base]
    · exact ⟨fun _ => h, fun _ => h⟩
  · push Not at h
    have hlt := lt_two_mul_base n
    omega

private lemma mirror_invol (n : ℕ) : mirror (mirror n) = n := by
  by_cases h : n = 0 ∨ n = base n
  · have hm : mirror n = n := if_pos h
    rw [hm, hm]
  · push Not at h
    have hlt := lt_two_mul_base n
    have hm0 : mirror n ≠ 0 := mt (mirror_eq_zero_iff n).mp h.1
    have hmb : mirror n ≠ base (mirror n) := by
      rw [base_mirror]
      exact mt (mirror_eq_base_iff n).mp h.2
    have h1 : mirror n = 3 * base n - n := if_neg (by push Not; exact h)
    have h2 : mirror (mirror n) = 3 * base (mirror n) - mirror n :=
      if_neg (by push Not; exact ⟨hm0, hmb⟩)
    rw [h2, base_mirror, h1]
    omega

private lemma mirror_injective : Function.Injective mirror :=
  Function.Involutive.injective mirror_invol

private lemma mirror_two_mul (n : ℕ) : mirror (2 * n) = 2 * mirror n := by
  by_cases hn0 : n = 0
  · subst hn0; simp [mirror]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hb2 := base_two_mul hn
    by_cases hnb : n = base n
    · have h1 : mirror n = n := if_pos (Or.inr hnb)
      have h2 : mirror (2 * n) = 2 * n := if_pos (Or.inr (by rw [hb2, ← hnb]))
      rw [h1, h2]
    · have h1 : mirror n = 3 * base n - n := if_neg (by push Not; exact ⟨hn0, hnb⟩)
      have h2 : mirror (2 * n) = 3 * base (2 * n) - 2 * n :=
        if_neg (by push Not; exact ⟨by omega, by rw [hb2]; omega⟩)
      rw [h1, h2, hb2]
      have hlt := lt_two_mul_base n
      omega

private lemma mirror_lt_two_mul_base {k : ℕ} (hk : 0 < k) : mirror k < 2 * base k := by
  unfold mirror
  split_ifs with h
  · exact lt_two_mul_base k
  · push Not at h
    have hle := base_le hk
    have hbp := base_pos k
    omega

private lemma mirror_sub_base_lt {t : ℕ} (ht0 : t ≠ 0) (htb : t ≠ base t) :
    mirror (t - base t) < t := by
  have ht : 0 < t := Nat.pos_of_ne_zero ht0
  have hle := base_le ht
  have hlt := lt_two_mul_base t
  set k := t - base t
  have hk : 0 < k := by omega
  have hkb : k < base t := by omega
  have hlog : Nat.log 2 k < Nat.log 2 t := Nat.log_lt_of_lt_pow hk.ne' hkb
  have h2b : 2 * base k ≤ base t := by
    change 2 * 2 ^ Nat.log 2 k ≤ 2 ^ Nat.log 2 t
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) hlog
  have hm := mirror_lt_two_mul_base hk
  omega

private lemma exists_usable (s : Finset ℕ) {x : ℕ} (hx : 0 < x) : ∃ m, usable s x m := by
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (s.sup id + 3)
  refine ⟨x * p, ?_, p, hp, by omega, rfl⟩
  intro hmem
  have hle : x * p ≤ s.sup id := Finset.le_sup (f := id) hmem
  have hxp : p ≤ x * p := Nat.le_mul_of_pos_left p hx
  omega

open Classical in
private lemma next_spec (s : Finset ℕ) {x : ℕ} (hx : 0 < x) : usable s x (next s x) := by
  unfold next
  rw [dif_pos (exists_usable s hx)]
  exact Nat.find_spec (exists_usable s hx)

open Classical in
private lemma next_le (s : Finset ℕ) {x m : ℕ} (hm : usable s x m) : next s x ≤ m := by
  unfold next
  rw [dif_pos ⟨m, hm⟩]
  exact Nat.find_min' ⟨m, hm⟩ hm

private noncomputable def hist (t : ℕ) : Finset ℕ :=
  Finset.univ.image (fun i : Fin t => value i.val)

private lemma mem_hist_iff (t y : ℕ) : y ∈ hist t ↔ ∃ r < t, value r = y := by
  simp only [hist, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨r, hr⟩, h⟩; exact ⟨r, hr, h⟩
  · rintro ⟨r, hr, h⟩; exact ⟨⟨r, hr⟩, h⟩

private lemma value_zero : value 0 = 0 := by
  rw [value]; simp

private lemma value_base {t : ℕ} (ht : t = base t) : value t = t := by
  have ht0 : t ≠ 0 := by
    have := base_pos t
    omega
  rw [value, dif_neg ht0, dif_pos ht]

private lemma value_interior {t : ℕ} (ht0 : t ≠ 0) (htb : t ≠ base t) :
    value t = next (hist t) (value (mirror (t - base t))) := by
  have hlt := mirror_sub_base_lt ht0 htb
  rw [value]
  rw [dif_neg ht0, dif_neg htb, dif_pos hlt]
  rfl

private lemma value_pos : ∀ t, 0 < t → 0 < value t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases htb : t = base t
    · rw [value_base htb]; exact ht
    · rw [value_interior ht.ne' htb]
      have hle := base_le ht
      have hk : 0 < t - base t := by omega
      have hm0 : 0 < mirror (t - base t) :=
        Nat.pos_of_ne_zero ((mirror_eq_zero_iff _).not.mpr hk.ne')
      have hmlt := mirror_sub_base_lt ht.ne' htb
      have hx : 0 < value (mirror (t - base t)) := ih _ hmlt hm0
      obtain ⟨_, p, hp, _, heq⟩ := next_spec (hist t) hx
      rw [heq]
      exact Nat.mul_pos hx hp.pos

private lemma even_base_of_ne_base {n : ℕ} (hn : 0 < n) (hnb : n ≠ base n) : Even (base n) := by
  have hlog : 0 < Nat.log 2 n := by
    by_contra h0
    have hl : Nat.log 2 n = 0 := by omega
    have hlt := lt_two_mul_base n
    have hb : base n = 1 := by simp [base, hl]
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hlog.ne'
  refine ⟨2 ^ d, ?_⟩
  change 2 ^ Nat.log 2 n = 2 ^ d + 2 ^ d
  rw [hd, pow_succ']
  omega

private lemma mirror_odd {k : ℕ} (hk : Odd k) : Odd (mirror k) := by
  by_cases h : k = 0 ∨ k = base k
  · rwa [show mirror k = k from if_pos h]
  · push Not at h
    have hkpos : 0 < k := Nat.pos_of_ne_zero h.1
    have hm : mirror k = 3 * base k - k := if_neg (by push Not; exact h)
    have hlt := lt_two_mul_base k
    obtain ⟨b, hb⟩ := even_base_of_ne_base hkpos h.2
    obtain ⟨c, hc⟩ := hk
    rw [hm]
    refine ⟨3 * b - c - 1, ?_⟩
    omega

private lemma value_odd : ∀ t, Odd t → Odd (value t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    have ht0 : t ≠ 0 := by rintro rfl; exact Nat.not_odd_zero ht
    by_cases htb : t = base t
    · rw [value_base htb]; exact ht
    · rw [value_interior ht0 htb]
      have htpos : 0 < t := Nat.pos_of_ne_zero ht0
      have hle := base_le htpos
      have hkodd : Odd (t - base t) := by
        obtain ⟨b, hb⟩ := even_base_of_ne_base htpos htb
        obtain ⟨c, hc⟩ := ht
        exact ⟨c - b, by omega⟩
      have hmodd : Odd (mirror (t - base t)) := mirror_odd hkodd
      have hmlt := mirror_sub_base_lt ht0 htb
      have hxodd : Odd (value (mirror (t - base t))) := ih _ hmlt hmodd
      have hxpos : 0 < value (mirror (t - base t)) := by
        obtain ⟨c, hc⟩ := hxodd; omega
      obtain ⟨_, p, hp, hp2, heq⟩ := next_spec (hist t) hxpos
      rw [heq]
      exact hxodd.mul (hp.odd_of_ne_two hp2)

private lemma value_two_mul : ∀ t, value (2 * t) = 2 * value t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht0 : t = 0
    · subst ht0; simp [value_zero]
    · have ht : 0 < t := Nat.pos_of_ne_zero ht0
      have hb2 := base_two_mul ht
      by_cases htb : t = base t
      · have h2b : 2 * t = base (2 * t) := by rw [hb2, ← htb]
        rw [value_base htb, value_base h2b]
      · have h2b : 2 * t ≠ base (2 * t) := by rw [hb2]; omega
        rw [value_interior ht0 htb, value_interior (by omega) h2b]
        set k := t - base t
        have hsub : 2 * t - base (2 * t) = 2 * k := by rw [hb2]; omega
        rw [hsub, mirror_two_mul]
        have hmlt : mirror k < t := mirror_sub_base_lt ht0 htb
        rw [ih (mirror k) hmlt]
        set x := value (mirror k)
        have hle := base_le ht
        have hkpos : 0 < k := by omega
        have hmpos : 0 < mirror k := Nat.pos_of_ne_zero ((mirror_eq_zero_iff _).not.mpr hkpos.ne')
        have hxpos : 0 < x := value_pos _ hmpos
        have hhist : ∀ y, 2 * y ∈ hist (2 * t) ↔ y ∈ hist t := by
          intro y
          rw [mem_hist_iff, mem_hist_iff]
          constructor
          · rintro ⟨r, hr, hval⟩
            have heven : Even r := by
              by_contra hnot
              have hodd : Odd r := Nat.not_even_iff_odd.mp hnot
              have hvo : Odd (value r) := value_odd r hodd
              rw [hval] at hvo
              obtain ⟨c, hc⟩ := hvo
              omega
            obtain ⟨q, hq⟩ := heven
            have hqt : q < t := by omega
            refine ⟨q, hqt, ?_⟩
            have h2q : r = 2 * q := by omega
            rw [h2q, ih q hqt] at hval
            omega
          · rintro ⟨q, hqt, hval⟩
            exact ⟨2 * q, by omega, by rw [ih q hqt, hval]⟩
        have husable : ∀ y, usable (hist (2 * t)) (2 * x) (2 * y) ↔ usable (hist t) x y := by
          intro y
          simp only [usable, hhist]
          constructor
          · rintro ⟨hnot, p, hp, hp2, heq⟩
            exact ⟨hnot, p, hp, hp2, by nlinarith⟩
          · rintro ⟨hnot, p, hp, hp2, heq⟩
            exact ⟨hnot, p, hp, hp2, by nlinarith⟩
        apply le_antisymm
        · have hspec := next_spec (hist t) hxpos
          exact next_le (hist (2 * t)) ((husable _).mpr hspec)
        · have hspec2 := next_spec (hist (2 * t)) (by omega : 0 < 2 * x)
          obtain ⟨hnot2, p, hp, hp2, heq2⟩ := hspec2
          have h2eq : next (hist (2 * t)) (2 * x) = 2 * (x * p) := by rw [heq2]; ring
          have hu : usable (hist t) x (x * p) := by
            rw [← husable, ← h2eq]
            exact ⟨hnot2, p, hp, hp2, heq2⟩
          have hle1 := next_le (hist t) hu
          omega

private lemma sequence_two_mul (n : ℕ) : sequence (2 * n) = 2 * sequence n := by
  simp only [sequence, mirror_two_mul, value_two_mul]

private lemma not_odd_prime_dvd_pow_two {d p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 2 ^ d := by
  intro hdvd
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)

private lemma value_ne_of_lt {t₁ t₂ : ℕ} (h : t₁ < t₂) : value t₁ ≠ value t₂ := by
  by_cases ht₁ : t₁ = 0
  · subst ht₁
    rw [value_zero]
    exact (value_pos t₂ h).ne
  · by_cases hb₂ : t₂ = base t₂
    · rw [value_base hb₂]
      by_cases hb₁ : t₁ = base t₁
      · rw [value_base hb₁]; omega
      · rw [value_interior ht₁ hb₁]
        have h1pos : 0 < t₁ := Nat.pos_of_ne_zero ht₁
        have hle := base_le h1pos
        have hk : 0 < t₁ - base t₁ := by omega
        have hm : 0 < mirror (t₁ - base t₁) :=
          Nat.pos_of_ne_zero ((mirror_eq_zero_iff _).not.mpr hk.ne')
        obtain ⟨_, p, hp, hp2, heq⟩ := next_spec (hist t₁) (value_pos _ hm)
        intro hval
        have hdvd : p ∣ t₂ := by rw [← hval, heq]; exact dvd_mul_left p _
        rw [hb₂] at hdvd
        exact not_odd_prime_dvd_pow_two hp hp2 hdvd
    · rw [value_interior (by omega) hb₂]
      have h2pos : 0 < t₂ := by omega
      have hle := base_le h2pos
      have hk : 0 < t₂ - base t₂ := by omega
      have hm : 0 < mirror (t₂ - base t₂) :=
        Nat.pos_of_ne_zero ((mirror_eq_zero_iff _).not.mpr hk.ne')
      have hnot := (next_spec (hist t₂) (value_pos _ hm)).1
      intro hval
      apply hnot
      rw [← hval, mem_hist_iff]
      exact ⟨t₁, h, rfl⟩

private lemma value_injective : Function.Injective value := by
  intro a b hab
  rcases lt_trichotomy a b with h | rfl | h
  · exact absurd hab (value_ne_of_lt h)
  · rfl
  · exact absurd hab.symm (value_ne_of_lt h)

private lemma sequence_injective : Function.Injective sequence :=
  value_injective.comp mirror_injective

private lemma value_one : value 1 = 1 :=
  value_base (by simp [base])

private lemma mirror_two : mirror 2 = 2 :=
  if_pos (Or.inr base_two.symm)

private lemma prime_value_cases {t : ℕ} (hp : (value t).Prime) :
    (t = 2 ∧ value t = 2) ∨ (t ≠ 0 ∧ t ≠ base t ∧ t = base t + 1 ∧ value t ≠ 2) := by
  have ht0 : t ≠ 0 := by rintro rfl; rw [value_zero] at hp; exact Nat.not_prime_zero hp
  by_cases htb : t = base t
  · left
    rw [value_base htb] at hp ⊢
    have ht1 : t ≠ 1 := by rintro rfl; exact Nat.not_prime_one hp
    have hlog : 0 < Nat.log 2 t := by
      by_contra h0
      have hl : Nat.log 2 t = 0 := by omega
      simp [base, hl] at htb
      exact ht1 htb
    have h2dvd : 2 ∣ t := by
      rw [htb]
      exact dvd_pow_self 2 hlog.ne'
    have ht2 : t = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd).symm
    exact ⟨ht2, ht2⟩
  · right
    rw [value_interior ht0 htb] at hp ⊢
    have htpos : 0 < t := Nat.pos_of_ne_zero ht0
    have hle := base_le htpos
    have hk : 0 < t - base t := by omega
    have hm : 0 < mirror (t - base t) :=
      Nat.pos_of_ne_zero ((mirror_eq_zero_iff _).not.mpr hk.ne')
    obtain ⟨_, q, hq, hq2, heq⟩ := next_spec (hist t) (value_pos _ hm)
    rw [heq] at hp
    have hq_dvd : q ∣ value (mirror (t - base t)) * q := dvd_mul_left q _
    have hq_eq : q = value (mirror (t - base t)) * q :=
      (Nat.prime_dvd_prime_iff_eq hq hp).mp hq_dvd
    have hx1 : value (mirror (t - base t)) = 1 := by
      have hqp : 0 < q := hq.pos
      nlinarith
    have hm1 : mirror (t - base t) = 1 := value_injective (by rw [hx1, value_one])
    have hk1 : t - base t = 1 := mirror_injective (by rw [hm1]; simp [mirror, base])
    refine ⟨ht0, htb, by omega, ?_⟩
    rw [heq, hx1, one_mul]
    exact hq2

private lemma primes_increasing :
    ∀ i j, i < j → (sequence i).Prime → (sequence j).Prime → sequence i < sequence j := by
  intro i j hij hpi hpj
  have hne : sequence i ≠ sequence j := fun h => hij.ne (sequence_injective h)
  rcases prime_value_cases hpi with ⟨_, hsi2⟩ | ⟨hmi0, hmib, hmi1, _⟩
  · have h2le := hpj.two_le
    simp only [sequence] at h2le hne ⊢
    omega
  · rcases prime_value_cases hpj with ⟨hmj2, _⟩ | ⟨hmj0, hmjb, hmj1, hsj2⟩
    · have hj2 : j = 2 := by
        have := congrArg mirror hmj2
        rw [mirror_invol, mirror_two] at this
        exact this
      have hi_le : i = 0 ∨ i = 1 := by omega
      rcases hi_le with rfl | rfl
      · simp [sequence, mirror, value_zero] at hpi
        exact absurd hpi Nat.not_prime_zero
      · simp [sequence, mirror, base, value_one] at hpi
        exact absurd hpi Nat.not_prime_one
    · have hi_eq : i = 2 * base (mirror i) - 1 := by
        have h1 : mirror (mirror i) = 3 * base (mirror i) - mirror i := by
          unfold mirror
          rw [if_neg (by push Not; exact ⟨hmi0, hmib⟩)]
        rw [mirror_invol] at h1
        omega
      have hj_eq : j = 2 * base (mirror j) - 1 := by
        have h1 : mirror (mirror j) = 3 * base (mirror j) - mirror j := by
          unfold mirror
          rw [if_neg (by push Not; exact ⟨hmj0, hmjb⟩)]
        rw [mirror_invol] at h1
        omega
      have hblt : base (mirror i) < base (mirror j) := by omega
      have hmlt : mirror i < mirror j := by omega
      have hsi_eq : sequence i = next (hist (mirror i)) 1 := by
        simp only [sequence]
        rw [value_interior hmi0 hmib]
        have hsub : mirror i - base (mirror i) = 1 := by omega
        rw [hsub]
        have hm1 : mirror 1 = 1 := by simp [mirror, base]
        rw [hm1, value_one]
      have hsj_not : sequence j ∉ hist (mirror i) := by
        intro hmem
        rw [mem_hist_iff] at hmem
        obtain ⟨r, hr, hval⟩ := hmem
        exact value_ne_of_lt (hr.trans hmlt) hval
      have hus : usable (hist (mirror i)) 1 (sequence j) :=
        ⟨hsj_not, sequence j, hpj, hsj2, (one_mul _).symm⟩
      have hle : sequence i ≤ sequence j := by
        rw [hsi_eq]
        exact next_le (hist (mirror i)) hus
      omega

private lemma value_surj_odd : ∀ m, Odd m → ∃ t, value t = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · exact ⟨1, by rw [value_one, hm1]⟩
    · have hm_gt1 : 1 < m := by obtain ⟨c, hc⟩ := hm; omega
      set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpdvd : p ∣ m := Nat.minFac_dvd m
      have hp2 : p ≠ 2 := by
        rintro hp2
        rw [hp2] at hpdvd
        obtain ⟨c, hc⟩ := hm
        omega
      set x := m / p
      have hxm : x * p = m := Nat.div_mul_cancel hpdvd
      have hxpos : 0 < x := Nat.pos_of_ne_zero fun hx0 => by
        rw [hx0, zero_mul] at hxm
        omega
      have hxlt : x < m := by
        have hp_ge2 := hp.two_le
        nlinarith
      have hxodd : Odd x := by
        by_contra hnot
        obtain ⟨c, hc⟩ := Nat.not_odd_iff_even.mp hnot
        obtain ⟨d, hd⟩ := hm
        have h2m : 2 ∣ m := ⟨c * p, by rw [← hxm, hc]; ring⟩
        omega
      obtain ⟨t₀, ht₀⟩ := ih x hxlt hxodd
      have ht₀0 : t₀ ≠ 0 := by rintro rfl; rw [value_zero] at ht₀; omega
      set k := mirror t₀
      have hkpos : 0 < k := Nat.pos_of_ne_zero ((mirror_eq_zero_iff _).not.mpr ht₀0)
      have hmk : value (mirror k) = x := by rw [mirror_invol, ht₀]
      by_contra hnone
      push Not at hnone
      have hbound : ∀ i : ℕ, value (2 ^ (k + i) + k) ≤ m := by
        intro i
        have hlt2 : k < 2 ^ (k + i) :=
          Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
        set t := 2 ^ (k + i) + k
        have hb : base t = 2 ^ (k + i) := by
          apply base_eq_of_bounds (by omega)
          rw [pow_succ']
          omega
        have ht0 : t ≠ 0 := by omega
        have htb : t ≠ base t := by rw [hb]; omega
        rw [value_interior ht0 htb]
        have hsub : t - base t = k := by rw [hb]; omega
        rw [hsub, hmk]
        apply next_le (hist t)
        refine ⟨?_, p, hp, hp2, hxm.symm⟩
        intro hmem
        rw [mem_hist_iff] at hmem
        obtain ⟨r, _, hval⟩ := hmem
        exact hnone r hval
      let f : ℕ → ℕ := fun i => value (2 ^ (k + i) + k)
      have hfinj : Function.Injective f := by
        intro a b hab
        have heq : 2 ^ (k + a) + k = 2 ^ (k + b) + k := value_injective hab
        have hpow : 2 ^ (k + a) = 2 ^ (k + b) := by omega
        have hadd : k + a = k + b := Nat.pow_right_injective (by omega : 2 ≤ 2) hpow
        omega
      have hsub_img : (Finset.range (m + 2)).image f ⊆ Finset.range (m + 1) := by
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨i, _, rfl⟩ := hy
        rw [Finset.mem_range]
        have hbi := hbound i
        change value (2 ^ (k + i) + k) < m + 1
        omega
      have hcard := Finset.card_le_card hsub_img
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_range, Finset.card_range] at hcard
      omega

private lemma sequence_surj : ∀ m, 0 < m → ∃ n, 0 < n ∧ sequence n = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
    · have hkpos : 0 < k := by omega
      have hklt : k < m := by omega
      obtain ⟨n, hn, hsn⟩ := ih k hklt hkpos
      exact ⟨2 * n, by omega, by rw [sequence_two_mul, hsn]; omega⟩
    · obtain ⟨t, ht⟩ := value_surj_odd m hodd
      have ht0 : t ≠ 0 := by rintro rfl; rw [value_zero] at ht; omega
      have hmpos : 0 < mirror t := Nat.pos_of_ne_zero ((mirror_eq_zero_iff _).not.mpr ht0)
      exact ⟨mirror t, hmpos, by simp only [sequence, mirror_invol, ht]⟩

end OMA.A359416Proof

open OMA.A359416Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a359416.main :=
  ⟨⟨sequence_injective, sequence_surj⟩, primes_increasing, sequence_two_mul⟩
