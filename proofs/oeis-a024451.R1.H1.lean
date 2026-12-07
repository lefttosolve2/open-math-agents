import OMAReductions.R_oeis_a024451_R1
import Mathlib

namespace OMA.A024451H1

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 => if n < d * d then true else if n % d = 0 then false else go n (d + 1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d + f) * (d + f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n)
  | 0, d, _, h => by
    simp only [Nat.add_zero] at h; simp only [go, true_iff]
    intro m hm hmm; have := Nat.mul_le_mul hm hm; omega
  | f + 1, d, hd, h => by
    simp only [go]
    if h1 : n < d * d then
      simp only [h1, if_true, true_iff]; intro m hm hmm; have := Nat.mul_le_mul hm hm; omega
    else
      simp only [h1, if_false]
      if h2 : n % d = 0 then
        simp only [h2, if_true, Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      else
        simp only [h2, if_false]
        rw [go_spec n f (d + 1) (by omega) (by rw [show d + 1 + f = d + (f + 1) by omega]; exact h)]
        exact ⟨fun H m hm hmm => (Nat.eq_or_lt_of_le hm).elim (fun e => e ▸ fun hd' => h2 (Nat.mod_eq_zero_of_dvd hd')) (fun e => H m e hmm),
          fun H m hm hmm => H m (by omega) hmm⟩

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff, go_spec n n 2 (by norm_num) (by nlinarith)]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.1 hs)⟩,
    fun ⟨h1, h2⟩ => ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.2 hs)⟩⟩

def P : List ℕ := (List.range 1000).filter ptest

lemma count_eq (m : ℕ) : Nat.count Nat.Prime m = ((List.range m).filter ptest).length := by
  unfold Nat.count; rw [List.countP_eq_length_filter]; congr 1
  exact List.filter_congr fun x _ => by rw [Bool.eq_iff_iff, decide_eq_true_iff, ptest_iff]

set_option maxRecDepth 100000 in
lemma table : ∀ i < 168, ptest (P.getD i 0) = true ∧ ((List.range (P.getD i 0)).filter ptest).length = i := by decide +kernel

set_option maxRecDepth 100000 in
lemma count1001 : ((List.range 1001).filter ptest).length = 168 := by decide +kernel

lemma nth_eq (i : ℕ) (hi : i < 168) : Nat.nth Nat.Prime i = P.getD i 0 := by
  obtain ⟨h1, h2⟩ := table i hi
  rw [← count_eq] at h2; conv_lhs => rw [← h2]
  exact Nat.nth_count ((ptest_iff _).1 h1)

def ndStep : List ℕ → ℕ × ℕ → ℕ × ℕ
  | [], s => s
  | p :: ps, (u, d) => ndStep ps (u * p + d, d * p)

noncomputable def nd (k : ℕ) : ℕ × ℕ := ndStep ((List.range k).map (Nat.nth Nat.Prime)) (0, 1)

lemma ndStep_snoc (ps : List ℕ) (p : ℕ) (s : ℕ × ℕ) :
    ndStep (ps ++ [p]) s = ((ndStep ps s).1 * p + (ndStep ps s).2, (ndStep ps s).2 * p) := by
  induction ps generalizing s with
  | nil => rfl
  | cons q qs ih => exact ih _

lemma nd_succ (k : ℕ) : nd (k + 1) = ((nd k).1 * Nat.nth Nat.Prime k + (nd k).2, (nd k).2 * Nat.nth Nat.Prime k) := by
  unfold nd; rw [List.range_succ, List.map_append, List.map_singleton, ndStep_snoc]

lemma nd_spec (k : ℕ) :
    (nd k).2 = ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i ∧
    0 < (nd k).2 ∧
    Nat.Coprime (nd k).1 (nd k).2 ∧
    ((nd k).1 : ℚ) / (nd k).2 = ∑ i ∈ Finset.range k, (1 : ℚ) / (Nat.nth Nat.Prime i : ℚ) := by
  induction k with
  | zero => simp [nd, ndStep]
  | succ k ih =>
    obtain ⟨hd, hpos, hcop, hsum⟩ := ih
    rw [nd_succ]; set p := Nat.nth Nat.Prime k
    have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime k
    have hpnd : ¬ p ∣ (nd k).2 := by
      rw [hd, hp.prime.dvd_finset_prod_iff]; rintro ⟨i, hi, hdi⟩
      have hi' : Nat.nth Nat.Prime i < p := Nat.nth_strictMono Nat.infinite_setOf_prime (Finset.mem_range.1 hi)
      have hle : p ≤ Nat.nth Nat.Prime i := Nat.le_of_dvd (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i).pos hdi
      omega
    have hpc : p.Coprime (nd k).2 := hp.coprime_iff_not_dvd.2 hpnd
    refine ⟨by rw [Finset.prod_range_succ, hd], Nat.mul_pos hpos hp.pos, ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · exact (Nat.coprime_add_self_left (m := (nd k).1 * p) (n := (nd k).2)).2 (hcop.mul_left hpc)
      · show ((nd k).1 * p + (nd k).2).Coprime p
        rw [add_comm]; exact (Nat.coprime_add_mul_right_left (nd k).2 p (nd k).1).2 hpc.symm
    · rw [Finset.sum_range_succ, ← hsum]
      have hd0 : ((nd k).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.pos.ne'
      dsimp only [p] at hp0 ⊢; push_cast; field_simp

lemma a_eq_nd (k : ℕ) : OMA.S_oeis_a024451.a k = (nd k).1 := by
  obtain ⟨_, hpos, hcop, hsum⟩ := nd_spec k
  unfold OMA.S_oeis_a024451.a; rw [← hsum]
  set q : ℚ := ((nd k).1 : ℚ) / (nd k).2
  have hqnn : 0 ≤ q := by positivity
  have hnum : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.2 hqnn)
  have hmulQ : (q.num : ℚ) * (nd k).2 = (nd k).1 * q.den := by
    have h1 : q * q.den = q.num := Rat.mul_den_eq_num q
    have h2 : q * (nd k).2 = (nd k).1 := div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hpos.ne')
    linear_combination -(nd k).2 * h1 + q.den * h2
  have hmul : q.num.natAbs * (nd k).2 = (nd k).1 * q.den := by
    have hZ : (q.num.natAbs : ℤ) * (nd k).2 = (nd k).1 * q.den := by rw [hnum]; exact_mod_cast hmulQ
    exact_mod_cast hZ
  exact Nat.dvd_antisymm
    (q.reduced.dvd_of_dvd_mul_right ⟨(nd k).2, hmul.symm⟩)
    (hcop.dvd_of_dvd_mul_right ⟨q.den, hmul⟩)

def ndMod (M : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | p :: ps, u, d =>
    let u' := (u * p + d) % M
    let d' := (d * p) % M
    decide (u' ≠ 0) && ndMod M ps u' d'

lemma ndMod_ok (M : ℕ) : ∀ (ps : List ℕ) (u d : ℕ), ndMod M ps (u % M) (d % M) = true →
    ∀ m < ps.length, (ndStep (ps.take (m + 1)) (u, d)).1 % M ≠ 0
  | [], _, _, _, _, hm => by simp at hm
  | p :: ps, u, d, h, m, hm => by
    simp only [ndMod, Bool.and_eq_true, decide_eq_true_eq] at h
    have hu : ((u % M) * p + d % M) % M = (u * p + d) % M := by simp [Nat.add_mod, Nat.mul_mod]
    have hd : ((d % M) * p) % M = (d * p) % M := by simp [Nat.mul_mod]
    cases m with
    | zero => simpa [ndStep, hu] using h.1
    | succ m =>
      have := ndMod_ok M ps (u * p + d) (d * p) (by rw [← hu, ← hd]; exact h.2) m (by simpa using hm)
      simpa [ndStep] using this

def checkAll : List ℕ → List ℕ → Bool
  | _, [] => true
  | pref, r :: rs => ndMod (r * r) pref 0 1 && checkAll (pref ++ [r]) rs

lemma checkAll_ok : ∀ (pref rest : List ℕ), checkAll pref rest = true →
    ∀ i < rest.length, ndMod ((rest.getD i 0) * (rest.getD i 0)) (pref ++ rest.take i) 0 1 = true
  | _, [], _, _, hi => by simp at hi
  | pref, r :: rs, h, i, hi => by
    simp only [checkAll, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := checkAll_ok (pref ++ [r]) rs h.2 i (by simpa using hi)
      simpa [List.append_assoc] using this

set_option maxRecDepth 100000 in
lemma P_ok : checkAll [] P = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma P_len : P.length = 168 := by decide +kernel

end OMA.A024451H1

open OMA.A024451H1 in
theorem OMA.solution : OMA.R_oeis_a024451_R1.H1 := by
  intro r n hr hr1000 hn1 hnc
  have hmono : Nat.count Nat.Prime (r + 1) ≤ Nat.count Nat.Prime 1001 := Nat.count_monotone _ (by omega)
  rw [Nat.count_succ, if_pos hr, count_eq 1001, count1001] at hmono
  set j := Nat.count Nat.Prime r
  have hj : j < 168 := by omega
  have hr' : P.getD j 0 = r := by rw [← nth_eq j hj]; exact Nat.nth_count hr
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a_eq_nd, Nat.dvd_iff_mod_eq_zero, ← hr']
  have htake : (List.range (m + 1)).map (Nat.nth Nat.Prime) = (P.take j).take (m + 1) := by
    apply List.ext_getElem (by simp [P_len]; omega)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    rw [nth_eq i (by simp at h1; omega), List.getD_eq_getElem P 0 (by simp [P_len] at h2 ⊢; omega)]
  have hmod := checkAll_ok [] P P_ok j (by rw [P_len]; omega)
  simp only [List.nil_append] at hmod
  have h01 : 0 % (P.getD j 0 * P.getD j 0) = 0 ∧ 1 % (P.getD j 0 * P.getD j 0) = 1 :=
    ⟨Nat.zero_mod _, Nat.mod_eq_of_lt (by rw [hr']; have := hr.two_le; nlinarith)⟩
  have := ndMod_ok (P.getD j 0 * P.getD j 0) (P.take j) 0 1 (by rwa [h01.1, h01.2]) m (by simp [P_len]; omega)
  simpa [nd, htake] using this
