import OMAStatements.S_oeis_a240542
import Mathlib

-- Problem: A240542: The midpoint of the (rotated) Dyck path from (0, n) to (n, 0) defined by A237593 has coordinates (a(n), a(n)).
-- Upstream: formal-conjectures statements/oeis-a240542.lean:0 (declaration OMA.S_oeis_a240542.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Write t_k = k(k+1)/2. Column k of A235791 grows by one exactly at the rows n ≥ t_k with
k | n - t_k, so a(n) - a(n-1) = #K_odd - #K_even, where K = {k ≥ 1 : t_k ≤ n, k | n - t_k}
(n is a sum of k consecutive positive integers). For odd k this means k | n and k^2 < 2n; for even
k it means 2n = k*d with d odd and k < d, and k ↦ 2n/k matches the even k with the odd divisors d of n
with d^2 > 2n. So a(n) - a(n-1) = #{odd d | n : d^2 ≤ 2n} - #{odd d | n : d^2 > 2n}, which is the number
of middle divisors of n by the lemma `key` (copied, with its helpers, from our proof of
OMA.S_oeis_a067742.main, Theorem 1 (i) of A067742). -/

namespace OMA.P_oeis_a240542

open OMA.S_oeis_a240542

private lemma sq_two_pow (j : ℕ) : (2 ^ j) ^ 2 = 4 ^ j := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma odd_dvd_of_dvd {e m o : ℕ} (ho : Odd o) (h : o ∣ 2 ^ e * m) : o ∣ m :=
  Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_two_left.mpr ho).symm.pow_right e) h

private lemma exp_le {e m a o : ℕ} (hm : Odd m) (h : 2 ^ a * o ∣ 2 ^ e * m) : a ≤ e := by
  have h1 : 2 ^ a ∣ 2 ^ e * m := Dvd.dvd.trans (Dvd.intro o rfl) h
  have h2 : 2 ^ a ∣ 2 ^ e :=
    Nat.Coprime.dvd_of_dvd_mul_right ((Nat.coprime_two_left.mpr hm).pow_left a) h1
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h2

private lemma two_pow_mul_odd_inj {a b o1 o2 : ℕ} (h1 : Odd o1) (h2 : Odd o2)
    (h : 2 ^ a * o1 = 2 ^ b * o2) : o1 = o2 := by
  rcases le_total a b with hab | hab
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_assoc] at h
    have h' := Nat.eq_of_mul_eq_mul_left (by positivity) h
    cases c with
    | zero => simpa using h'
    | succ c =>
      exfalso
      have he : Even o1 := ⟨2 ^ c * o2, by rw [h', pow_succ]; ring⟩
      exact (Nat.not_even_iff_odd.mpr h1) he
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_assoc] at h
    have h' := Nat.eq_of_mul_eq_mul_left (by positivity) h
    cases c with
    | zero => simpa using h'
    | succ c =>
      exfalso
      have he : Even o2 := ⟨2 ^ c * o1, by rw [← h', pow_succ]; ring⟩
      exact (Nat.not_even_iff_odd.mpr h2) he

private lemma key (e m : ℕ) (hm : Odd m) :
    ((Nat.divisors (2 ^ e * m)).filter
        (fun d => 2 ^ e * m ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * (2 ^ e * m))).card +
      ((Nat.divisors (2 ^ e * m)).filter (fun d => Odd d ∧ 2 * (2 ^ e * m) < d ^ 2)).card =
      ((Nat.divisors (2 ^ e * m)).filter (fun d => Odd d ∧ d ^ 2 ≤ 2 * (2 ^ e * m))).card := by
  set N := 2 ^ e * m with hN
  have hmpos : 0 < m := hm.pos
  have hN0 : N ≠ 0 := by rw [hN]; exact (Nat.mul_pos (by positivity) hmpos).ne'
  have hpar : ∀ x : ℕ, Odd x → x ^ 2 ≠ 2 * N := by
    intro x hx h
    have := hx.pow (n := 2)
    rw [h] at this
    exact (Nat.not_even_iff_odd.mpr this) (even_two_mul N)
  have ex : ∀ o : ℕ, ∃ j : ℕ, o = 0 ∨ 2 * N ≤ 4 ^ (j + 1) * o ^ 2 := by
    intro o
    rcases Nat.eq_zero_or_pos o with h0 | hpos
    · exact ⟨0, Or.inl h0⟩
    · refine ⟨N, Or.inr ?_⟩
      have h1 : N < 4 ^ N := Nat.lt_pow_self (by norm_num)
      have h2 : 0 < o ^ 2 := pow_pos hpos 2
      calc 2 * N ≤ 4 ^ (N + 1) := by rw [pow_succ]; linarith
        _ ≤ 4 ^ (N + 1) * o ^ 2 := Nat.le_mul_of_pos_right _ h2
  rw [← Finset.card_filter_add_card_filter_not
    (s := (Nat.divisors N).filter (fun d => Odd d ∧ d ^ 2 ≤ 2 * N)) (p := fun o => (m / o) ^ 2 < 2 * N)]
  congr 1
  · -- middle divisors ↔ odd divisors o with o^2 ≤ 2N and (m/o)^2 < 2N
    symm
    refine Finset.card_bij (fun o _ => 2 ^ Nat.find (ex o) * o) ?_ ?_ ?_
    · intro o ho
      simp only [Finset.mem_filter, Nat.mem_divisors] at ho ⊢
      obtain ⟨⟨⟨hoN, -⟩, hodd, hsq⟩, hQ⟩ := ho
      have hpos : 0 < o := hodd.pos
      have hspec : 2 * N ≤ 4 ^ (Nat.find (ex o) + 1) * o ^ 2 :=
        (Nat.find_spec (ex o)).resolve_left (by omega)
      have hmin : ∀ k < Nat.find (ex o), ¬(o = 0 ∨ 2 * N ≤ 4 ^ (k + 1) * o ^ 2) :=
        fun k hk => Nat.find_min (ex o) hk
      have hom : o ∣ m := odd_dvd_of_dvd hodd hoN
      obtain ⟨o', hm'⟩ := hom
      have hdiv : m / o = o' := by rw [hm', Nat.mul_div_cancel_left o' hpos]
      rw [hdiv] at hQ
      have ho'pos : 0 < o' := by
        rcases Nat.eq_zero_or_pos o' with h | h
        · rw [h, mul_zero] at hm'; omega
        · exact h
      have hlt : o' < 2 * 2 ^ e * o := by
        have : o' * o' < (2 * 2 ^ e * o) * o' := by
          calc o' * o' = o' ^ 2 := (sq o').symm
            _ < 2 * N := hQ
            _ = (2 * 2 ^ e * o) * o' := by rw [hN, hm']; ring
        exact Nat.lt_of_mul_lt_mul_right this
      have hPe : 2 * N ≤ 4 ^ (e + 1) * o ^ 2 := by
        have h4 : (4 : ℕ) ^ (e + 1) = (2 * 2 ^ e) * (2 * 2 ^ e) := by
          rw [pow_succ, ← sq_two_pow]; ring
        rw [h4, hN, hm']
        calc 2 * (2 ^ e * (o * o')) = (2 * 2 ^ e * o) * o' := by ring
          _ ≤ (2 * 2 ^ e * o) * (2 * 2 ^ e * o) := Nat.mul_le_mul_left _ hlt.le
          _ = (2 * 2 ^ e) * (2 * 2 ^ e) * o ^ 2 := by ring
      have hjle : Nat.find (ex o) ≤ e := Nat.find_min' (ex o) (Or.inr hPe)
      generalize Nat.find (ex o) = j at hspec hmin hjle ⊢
      refine ⟨⟨?_, hN0⟩, ?_, ?_⟩
      · rw [hN, hm']
        exact Nat.mul_dvd_mul (pow_dvd_pow 2 hjle) (Dvd.intro o' rfl)
      · rw [mul_pow, sq_two_pow]
        rw [pow_succ] at hspec
        nlinarith
      · rw [mul_pow, sq_two_pow]
        cases j with
        | zero =>
          simp only [pow_zero, one_mul]
          exact lt_of_le_of_ne hsq (hpar o hodd)
        | succ k =>
          have := hmin k (by omega)
          push_neg at this
          exact this.2
    · intro o1 ho1 o2 ho2 h
      simp only [Finset.mem_filter, Nat.mem_divisors] at ho1 ho2
      exact two_pow_mul_odd_inj ho1.1.2.1 ho2.1.2.1 h
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdN, -⟩, hmid1, hmid2⟩ := hd
      have hd0 : d ≠ 0 := by
        rintro rfl
        rw [zero_dvd_iff] at hdN
        exact hN0 hdN
      obtain ⟨a, o, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd0
      have hpos : 0 < o := hodd.pos
      have hoN : o ∣ N := Dvd.dvd.trans (Dvd.intro_left _ rfl) hdN
      have ha : a ≤ e := exp_le hm (hN ▸ hdN)
      have hsqd : (2 ^ a * o) ^ 2 = 4 ^ a * o ^ 2 := by rw [mul_pow, sq_two_pow]
      have hole : o ^ 2 ≤ (2 ^ a * o) ^ 2 := by
        rw [hsqd]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      refine ⟨o, ?_, ?_⟩
      · simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨⟨hoN, hN0⟩, hodd, le_of_lt (lt_of_le_of_lt hole hmid2)⟩, ?_⟩
        have hom : o ∣ m := odd_dvd_of_dvd hodd (hN ▸ hoN)
        obtain ⟨o', hm'⟩ := hom
        have hdiv : m / o = o' := by rw [hm', Nat.mul_div_cancel_left o' hpos]
        rw [hdiv]
        have hodd' : Odd o' := Nat.Odd.of_mul_right (hm' ▸ hm)
        have ho'pos : 0 < o' := hodd'.pos
        have h1 : 2 ^ e * (o * o') ≤ 2 * (4 ^ a * o ^ 2) := by
          rw [← hsqd, ← hm']
          exact hmid1
        have h2 : 2 ^ e * o' ≤ 2 * 4 ^ a * o := by
          have : o * (2 ^ e * o') ≤ o * (2 * 4 ^ a * o) := by
            calc o * (2 ^ e * o') = 2 ^ e * (o * o') := by ring
              _ ≤ 2 * (4 ^ a * o ^ 2) := h1
              _ = o * (2 * 4 ^ a * o) := by ring
          exact Nat.le_of_mul_le_mul_left this hpos
        have h3 : 4 ^ a ≤ 2 ^ e * 2 ^ e := by
          rw [← sq_two_pow, sq]
          exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha)
            (Nat.pow_le_pow_right (by norm_num) ha)
        have h4 : o' ≤ 2 * 2 ^ e * o := by
          have : 2 ^ e * o' ≤ 2 ^ e * (2 * 2 ^ e * o) := by
            calc 2 ^ e * o' ≤ 2 * 4 ^ a * o := h2
              _ ≤ 2 * (2 ^ e * 2 ^ e) * o := by gcongr
              _ = 2 ^ e * (2 * 2 ^ e * o) := by ring
          exact Nat.le_of_mul_le_mul_left this (by positivity)
        have h5 : o' < 2 * 2 ^ e * o := by
          rcases h4.lt_or_eq with h | h
          · exact h
          · exfalso
            rw [h] at hodd'
            exact (Nat.not_even_iff_odd.mpr hodd') ⟨2 ^ e * o, by ring⟩
        calc o' ^ 2 = o' * o' := sq o'
          _ < (2 * 2 ^ e * o) * o' := Nat.mul_lt_mul_of_pos_right h5 ho'pos
          _ = 2 * N := by rw [hN, hm']; ring
      · show 2 ^ Nat.find (ex o) * o = 2 ^ a * o
        have hfind : Nat.find (ex o) = a := by
          rw [Nat.find_eq_iff]
          refine ⟨Or.inr ?_, ?_⟩
          · rw [pow_succ]
            rw [hsqd] at hmid1
            nlinarith
          · intro k hk
            rintro (h | h)
            · omega
            · have hk4 : 4 ^ (k + 1) ≤ 4 ^ a := Nat.pow_le_pow_right (by norm_num) hk
              have : 4 ^ (k + 1) * o ^ 2 ≤ 4 ^ a * o ^ 2 := Nat.mul_le_mul_right _ hk4
              rw [hsqd] at hmid2
              linarith
        rw [hfind]
  · -- odd divisors d with d^2 > 2N ↔ odd divisors o with o^2 ≤ 2N and (m/o)^2 ≥ 2N, via o = m/d
    refine Finset.card_bij (fun d _ => m / d) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdN, -⟩, hodd, hd2⟩ := hd
      have hpos : 0 < d := hodd.pos
      have hdm : d ∣ m := odd_dvd_of_dvd hodd hdN
      obtain ⟨o, hm'⟩ := hdm
      have hdiv : m / d = o := by rw [hm', Nat.mul_div_cancel_left o hpos]
      rw [hdiv]
      have hoddo : Odd o := Nat.Odd.of_mul_right (hm' ▸ hm)
      have hopos : 0 < o := hoddo.pos
      have hdiv' : m / o = d := by rw [hm', Nat.mul_div_cancel d hopos]
      refine ⟨⟨⟨?_, hN0⟩, hoddo, ?_⟩, ?_⟩
      · rw [hN, hm']
        exact Dvd.dvd.mul_left (Dvd.intro_left d rfl) _
      · by_contra hc
        push_neg at hc
        have hmN : m ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left m (by positivity)
        have e1 : o ^ 2 * d ^ 2 = m * m := by rw [hm']; ring
        have e2 : m * m ≤ N * N := Nat.mul_le_mul hmN hmN
        have e3 : (2 * N) * (2 * N) < o ^ 2 * d ^ 2 := Nat.mul_lt_mul'' hc hd2
        nlinarith
      · rw [hdiv']
        exact not_lt.mpr hd2.le
    · intro d1 hd1 d2 hd2 h
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
      have h1 : d1 ∣ m := odd_dvd_of_dvd hd1.2.1 hd1.1.1
      have h2 : d2 ∣ m := odd_dvd_of_dvd hd2.2.1 hd2.1.1
      rw [← Nat.div_div_self h1 hmpos.ne', ← Nat.div_div_self h2 hmpos.ne']
      exact congrArg (fun x => m / x) h
    · intro o ho
      simp only [Finset.mem_filter, Nat.mem_divisors] at ho
      obtain ⟨⟨⟨hoN, -⟩, hodd, hsq⟩, hQ⟩ := ho
      have hpos : 0 < o := hodd.pos
      have hom : o ∣ m := odd_dvd_of_dvd hodd hoN
      obtain ⟨o', hm'⟩ := hom
      have hdiv : m / o = o' := by rw [hm', Nat.mul_div_cancel_left o' hpos]
      rw [hdiv] at hQ
      have hodd' : Odd o' := Nat.Odd.of_mul_right (hm' ▸ hm)
      have ho'pos : 0 < o' := hodd'.pos
      refine ⟨o', ?_, ?_⟩
      · simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨?_, hN0⟩, hodd', ?_⟩
        · rw [hN, hm']
          exact Dvd.dvd.mul_left (Dvd.intro_left o rfl) _
        · push_neg at hQ
          exact lt_of_le_of_ne hQ (hpar o' hodd').symm
      · show m / o' = o
        rw [hm', Nat.mul_div_cancel o ho'pos]


private def U (n k : ℕ) : ℕ := if k * (k + 1) / 2 ≤ n then T n k else 0

private lemma a_eq_U (n : ℕ) : a n = ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k + 1) * (U n k : ℤ) := by
  unfold a
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold U
  split_ifs <;> simp

private lemma a_pred (n : ℕ) (hn : 1 ≤ n) :
    a (n - 1) = ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k + 1) * (U (n - 1) k : ℤ) := by
  rw [a_eq_U]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, Finset.sum_Icc_succ_top (by omega)]
  have h0 : U m (m + 1) = 0 := by
    unfold U
    rw [if_neg]
    intro h
    have h2 : (m + 1) * 2 ≤ (m + 1) * (m + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : m + 1 ≤ (m + 1) * (m + 1 + 1) / 2 := (Nat.le_div_iff_mul_le (by norm_num)).2 h2
    omega
  rw [h0]
  simp

private lemma U_diff (n k : ℕ) (hn : 1 ≤ n) :
    (U n k : ℤ) - (U (n - 1) k : ℤ) =
      if k * (k + 1) / 2 ≤ n ∧ k ∣ n - k * (k + 1) / 2 then 1 else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  unfold U T
  by_cases h1 : k * (k + 1) / 2 ≤ m
  · rw [if_pos (by omega), if_pos h1,
      show m + 1 - k * (k + 1) / 2 = (m - k * (k + 1) / 2) + 1 by omega, Nat.succ_div]
    by_cases hd : k ∣ m - k * (k + 1) / 2 + 1
    · rw [if_pos hd, if_pos ⟨by omega, hd⟩]
      push_cast
      ring
    · rw [if_neg hd, if_neg (fun h => hd h.2)]
      push_cast
      ring
  · by_cases h2 : k * (k + 1) / 2 = m + 1
    · rw [if_pos (by omega), if_neg h1, if_pos ⟨by omega, by rw [h2, Nat.sub_self]; exact dvd_zero k⟩,
        h2, Nat.sub_self, Nat.zero_div]
      push_cast
    · rw [if_neg (by omega), if_neg h1, if_neg (fun h => by omega)]
      simp

private lemma alt_sum (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k + 1) * (if P k then 1 else 0) =
      (((Finset.Icc 1 n).filter (fun k => Odd k ∧ P k)).card : ℤ) -
        (((Finset.Icc 1 n).filter (fun k => Even k ∧ P k)).card : ℤ) := by
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rcases Nat.even_or_odd k with hk | hk
  · rw [(hk.add_one).neg_one_pow]
    have h' : ¬ Odd k := fun h => (Nat.not_even_iff_odd.mpr h) hk
    by_cases hp : P k <;> simp [hp, hk, h']
  · rw [(hk.add_one).neg_one_pow]
    have h' : ¬ Even k := Nat.not_even_iff_odd.mpr hk
    by_cases hp : P k <;> simp [hp, hk, h']

private lemma odd_char (n k : ℕ) (hk : Odd k) :
    (k * (k + 1) / 2 ≤ n ∧ k ∣ n - k * (k + 1) / 2) ↔ (k ∣ n ∧ k ^ 2 ≤ 2 * n) := by
  obtain ⟨r, rfl⟩ := hk
  have ht : (2 * r + 1) * (2 * r + 1 + 1) / 2 = (2 * r + 1) * (r + 1) := by
    rw [show (2 * r + 1) * (2 * r + 1 + 1) = 2 * ((2 * r + 1) * (r + 1)) by ring,
      Nat.mul_div_cancel_left _ two_pos]
  rw [ht]
  constructor
  · rintro ⟨h1, h2⟩
    have hdn : 2 * r + 1 ∣ n := by
      have := Nat.dvd_add h2 (dvd_mul_right (2 * r + 1) (r + 1))
      rwa [Nat.sub_add_cancel h1] at this
    obtain ⟨q, rfl⟩ := hdn
    refine ⟨dvd_mul_right _ _, ?_⟩
    have h3 : r + 1 ≤ q := Nat.le_of_mul_le_mul_left h1 (by omega)
    nlinarith
  · rintro ⟨⟨q, rfl⟩, h2⟩
    have h3 : 2 * r + 1 ≤ 2 * q := by
      apply Nat.le_of_mul_le_mul_left (c := 2 * r + 1) _ (by omega)
      calc (2 * r + 1) * (2 * r + 1) = (2 * r + 1) ^ 2 := by ring
        _ ≤ 2 * ((2 * r + 1) * q) := h2
        _ = (2 * r + 1) * (2 * q) := by ring
    have h4 : r + 1 ≤ q := by omega
    exact ⟨Nat.mul_le_mul_left _ h4, Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)⟩

private lemma even_char (n k : ℕ) (hk : Even k) :
    (k * (k + 1) / 2 ≤ n ∧ k ∣ n - k * (k + 1) / 2) ↔ ∃ d, Odd d ∧ 2 * n = k * d ∧ k < d := by
  obtain ⟨r, rfl⟩ := hk
  have ht : (r + r) * (r + r + 1) / 2 = r * (2 * r + 1) := by
    rw [show (r + r) * (r + r + 1) = 2 * (r * (2 * r + 1)) by ring, Nat.mul_div_cancel_left _ two_pos]
  rw [ht]
  constructor
  · rintro ⟨h1, ⟨w, hw⟩⟩
    have hn : n = r * (2 * r + 1) + (r + r) * w := by omega
    refine ⟨2 * r + 1 + 2 * w, ⟨r + w, by ring⟩, ?_, by omega⟩
    rw [hn]
    ring
  · rintro ⟨d, ⟨w, rfl⟩, hd, hlt⟩
    have hn : n = r * (2 * w + 1) := by linarith
    have hrw : r ≤ w := by omega
    subst hn
    refine ⟨Nat.mul_le_mul_left _ (by omega), ⟨w - r, ?_⟩⟩
    obtain ⟨c, rfl⟩ : ∃ c, w = r + c := ⟨w - r, by omega⟩
    rw [Nat.add_sub_cancel_left,
      show r * (2 * (r + c) + 1) = r * (2 * r + 1) + (r + r) * c by ring, Nat.add_sub_cancel_left]

private lemma Kodd_eq (n : ℕ) (hn : 1 ≤ n) :
    (Finset.Icc 1 n).filter (fun k => Odd k ∧ (k * (k + 1) / 2 ≤ n ∧ k ∣ n - k * (k + 1) / 2)) =
      (Nat.divisors n).filter (fun d => Odd d ∧ d ^ 2 ≤ 2 * n) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hk1, hkn⟩, hko, hC⟩
    have := (odd_char n k hko).1 hC
    exact ⟨⟨this.1, by omega⟩, hko, this.2⟩
  · rintro ⟨⟨hd, -⟩, hko, h2⟩
    exact ⟨⟨hko.pos, Nat.le_of_dvd (by omega) hd⟩, hko, (odd_char n k hko).2 ⟨hd, h2⟩⟩

private lemma Keven_card (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).filter (fun k => Even k ∧ (k * (k + 1) / 2 ≤ n ∧ k ∣ n - k * (k + 1) / 2))).card =
      ((Nat.divisors n).filter (fun d => Odd d ∧ 2 * n < d ^ 2)).card := by
  apply Finset.card_nbij' (fun k => 2 * n / k) (fun d => 2 * n / d)
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkn⟩, hke, hC⟩ := hk
    obtain ⟨d, hdo, h2n, hlt⟩ := (even_char n k hke).1 hC
    have hq : 2 * n / k = d := by rw [h2n, Nat.mul_div_cancel_left d (by omega)]
    dsimp only
    rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, hq]
    have hdn : d ∣ n := by
      have h' : d ∣ 2 ^ 1 * n := ⟨k, by rw [pow_one, h2n]; ring⟩
      exact odd_dvd_of_dvd hdo h'
    refine ⟨⟨hdn, by omega⟩, hdo, ?_⟩
    rw [h2n]
    nlinarith
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨⟨q, rfl⟩, -⟩, hdo, h2⟩ := hd
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · simp at hn
      · exact h
    have hd0 : 0 < d := hdo.pos
    have hk : 2 * (d * q) / d = 2 * q := by
      rw [show 2 * (d * q) = d * (2 * q) by ring, Nat.mul_div_cancel_left _ hd0]
    have hlt : 2 * q < d := by
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      calc d * (2 * q) = 2 * (d * q) := by ring
        _ < d ^ 2 := h2
        _ = d * d := by ring
    have hd3 : 3 ≤ d := by
      obtain ⟨s, rfl⟩ := hdo
      omega
    dsimp only
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, hk]
    refine ⟨⟨by omega, ?_⟩, ⟨q, by ring⟩, (even_char _ _ ⟨q, by ring⟩).2 ⟨d, hdo, by ring, hlt⟩⟩
    nlinarith
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkn⟩, hke, hC⟩ := hk
    obtain ⟨d, hdo, h2n, hlt⟩ := (even_char n k hke).1 hC
    exact Nat.div_div_self ⟨d, h2n⟩ (by omega)
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, -⟩, hdo, h2⟩ := hd
    exact Nat.div_div_self (Dvd.dvd.mul_left hdn 2) (by omega)

end OMA.P_oeis_a240542

open OMA.S_oeis_a240542 OMA.P_oeis_a240542 in
theorem OMA.solution : type_of% @OMA.S_oeis_a240542.main := by
  intro n hn
  have hdiff : a n - a (n - 1) = ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k + 1) *
      (if k * (k + 1) / 2 ≤ n ∧ k ∣ n - k * (k + 1) / 2 then 1 else 0) := by
    rw [a_eq_U, a_pred n hn, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← mul_sub, U_diff n k hn]
  rw [hdiff, alt_sum, Kodd_eq n hn, Keven_card n hn]
  have c1 : ∀ d : ℕ, (Real.sqrt ((n : ℝ) / 2) ≤ (d : ℝ) ∧ (d : ℝ) < Real.sqrt (2 * (n : ℝ))) ↔
      (n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n) := by
    intro d
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
      Real.lt_sqrt (by positivity)]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · have : (n : ℝ) ≤ ((2 * d ^ 2 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      · have : ((d ^ 2 : ℕ) : ℝ) < ((2 * n : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
    · rintro ⟨h1, h2⟩
      have h1' : (n : ℝ) ≤ ((2 * d ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
      have h2' : ((d ^ 2 : ℕ) : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h1' h2'
      constructor <;> linarith
  rw [md, Finset.filter_congr (fun d _ => c1 d)]
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have := key e m hm
  omega
