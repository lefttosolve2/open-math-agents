import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2
import Mathlib

/-!
# Valuation-word encoding for nontrivial Collatz cycles

This file proves `OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2.H1`.
Given any positive periodic point `n` of `collatzStep` outside `{1, 2, 4}`, let `m` be the
minimum element of its cycle. Minimality forces `m > 1`, `Odd m`, and `Odd ((3 * m + 1) / 2)`.
Tracing the odd-to-odd halving exponents from `x₁ = (3 * m + 1) / 2` around the cycle back to
`m` and closing with the lone halving exponent `1` from `m` to `x₁` yields a nonempty word
`bs` of positive exponents satisfying `(2^(bs.sum + 1) - 3^(bs.length + 1)) * x₁ = C > 0`.
-/

namespace OMA.P_CollatzConjecture_collatz_conjecture_R1_H2_R2_H1

open CollatzConjecture

private lemma step_pos {n : ℕ} (hn : 0 < n) : 0 < collatzStep n := by
  unfold collatzStep
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    omega
  · omega

private lemma iterate_pos {n : ℕ} (hn : 0 < n) (m : ℕ) : 0 < collatzStep^[m] n := by
  induction m generalizing n with
  | zero => simpa using hn
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (step_pos hn)

private lemma orbit_one (t : ℕ) :
    collatzStep^[t] 1 = 1 ∨ collatzStep^[t] 1 = 2 ∨ collatzStep^[t] 1 = 4 := by
  induction t with
  | zero => left; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h
    · right; right; rw [h]; decide
    · left; rw [h]; decide
    · right; left; rw [h]; decide

private lemma iterate_mod_period {n k : ℕ} (hk : 0 < k) (hcyc : collatzStep^[k] n = n) :
    ∀ t : ℕ, collatzStep^[t] n = collatzStep^[t % k] n := by
  intro t
  have hmul : ∀ q : ℕ, collatzStep^[k * q] n = n := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hcyc, ih]
  have hdiv : t = k * (t / k) + t % k := (Nat.div_add_mod t k).symm
  conv_lhs => rw [hdiv, Nat.add_comm, Function.iterate_add_apply, hmul]

private lemma step_of_even {n : ℕ} (h : Even n) : collatzStep n = n / 2 := by
  unfold collatzStep
  exact if_pos h

private lemma step_of_odd {n : ℕ} (h : Odd n) : collatzStep n = 3 * n + 1 := by
  unfold collatzStep
  exact if_neg (Nat.not_even_iff_odd.mpr h)

private lemma iterate_halving :
    ∀ (b w : ℕ), 2 ^ b ∣ w → collatzStep^[b] w = w / 2 ^ b
  | 0, w, _ => by simp
  | b + 1, w, hdvd => by
    have h2 : Even w := by
      rw [even_iff_two_dvd]
      exact dvd_trans (by rw [pow_succ']; exact Nat.dvd_mul_right 2 (2 ^ b)) hdvd
    rw [Function.iterate_succ_apply, step_of_even h2]
    have hdvd' : 2 ^ b ∣ w / 2 := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have h1 : w = 2 * (2 ^ b * q) := by rw [hq, pow_succ']; ring
      rw [h1, Nat.mul_div_right _ (by omega)]
    rw [iterate_halving b (w / 2) hdvd', Nat.div_div_eq_div_mul, ← pow_succ']

private lemma exists_halving_decomp :
    ∀ w : ℕ, 0 < w → Even w →
      ∃ b u : ℕ, 1 ≤ b ∧ 0 < u ∧ Odd u ∧ 2 ^ b * u = w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw hev
    have hhalf_pos : 0 < w / 2 := by
      rcases hev with ⟨r, hr⟩
      omega
    have hhalf_lt : w / 2 < w := Nat.div_lt_self hw (by omega)
    have hmul2 : 2 * (w / 2) = w := Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)
    by_cases h2 : Even (w / 2)
    · obtain ⟨b', u, hb', hu_pos, hu_odd, heq⟩ := ih (w / 2) hhalf_lt hhalf_pos h2
      refine ⟨b' + 1, u, by omega, hu_pos, hu_odd, ?_⟩
      rw [pow_succ', mul_assoc, heq, hmul2]
    · refine ⟨1, w / 2, le_rfl, hhalf_pos, Nat.not_even_iff_odd.mp h2, ?_⟩
      simpa using hmul2

private def foldC (bs : List ℕ) : ℕ × ℤ :=
  List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2))
    ((0 : ℕ), (0 : ℤ)) bs

private lemma foldC_fst (bs : List ℕ) : (foldC bs).1 = bs.length := by
  induction bs with
  | nil => rfl
  | cons b l ih => simp [foldC] at ih ⊢; exact ih

private lemma foldC_cons (b : ℕ) (l : List ℕ) :
    (foldC (b :: l)).2 = (3 : ℤ) ^ l.length + (2 : ℤ) ^ b * (foldC l).2 := by
  have h1 := foldC_fst l
  change (3 : ℤ) ^ (foldC l).1 + (2 : ℤ) ^ b * (foldC l).2 = _
  rw [h1]

private lemma foldC_nonneg (bs : List ℕ) : 0 ≤ (foldC bs).2 := by
  induction bs with
  | nil => simp [foldC]
  | cons b l ih =>
    rw [foldC_cons]
    positivity

private lemma foldC_pos {bs : List ℕ} (hne : bs ≠ []) : 0 < (foldC bs).2 := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b l =>
    rw [foldC_cons]
    have h1 : (0 : ℤ) < (3 : ℤ) ^ l.length := by positivity
    have h2 : (0 : ℤ) ≤ (2 : ℤ) ^ b * (foldC l).2 :=
      mul_nonneg (by positivity) (foldC_nonneg l)
    linarith

private inductive OddPath : List ℕ → ℕ → ℕ → Prop
  | nil (u : ℕ) : OddPath [] u u
  | cons {b : ℕ} {bs : List ℕ} {u u' w : ℕ} :
      1 ≤ b → 2 ^ b * u' = 3 * u + 1 → OddPath bs u' w → OddPath (b :: bs) u w

private lemma oddPath_ge_one {bs : List ℕ} {u w : ℕ} (hp : OddPath bs u w) :
    ∀ d ∈ bs, 1 ≤ d := by
  induction hp with
  | nil _ => simp
  | cons hb _ _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd'
    · exact hb
    · exact ih d hd'

private lemma oddPath_append {l₁ l₂ : List ℕ} {u v w : ℕ}
    (h1 : OddPath l₁ u v) (h2 : OddPath l₂ v w) : OddPath (l₁ ++ l₂) u w := by
  induction h1 with
  | nil _ => exact h2
  | cons hb heq _ ih => exact OddPath.cons hb heq (ih h2)

private lemma oddPath_eq {bs : List ℕ} {u w : ℕ} (hp : OddPath bs u w) :
    (2 : ℤ) ^ bs.sum * (w : ℤ) = (3 : ℤ) ^ bs.length * (u : ℤ) + (foldC bs).2 := by
  induction hp with
  | nil u => simp [foldC]
  | @cons b l u u' w _ heq _ ih =>
    rw [List.sum_cons, List.length_cons, foldC_cons, pow_add, mul_assoc, ih]
    have heqz : (2 : ℤ) ^ b * (u' : ℤ) = 3 * (u : ℤ) + 1 := by exact_mod_cast heq
    calc
      (2 : ℤ) ^ b * ((3 : ℤ) ^ l.length * (u' : ℤ) + (foldC l).2)
          = (3 : ℤ) ^ l.length * ((2 : ℤ) ^ b * (u' : ℤ)) + (2 : ℤ) ^ b * (foldC l).2 := by ring
      _ = (3 : ℤ) ^ l.length * (3 * (u : ℤ) + 1) + (2 : ℤ) ^ b * (foldC l).2 := by rw [heqz]
      _ = (3 : ℤ) ^ (l.length + 1) * (u : ℤ) + ((3 : ℤ) ^ l.length + (2 : ℤ) ^ b * (foldC l).2) := by
          rw [pow_succ]; ring

private lemma collatz_odd_path :
    ∀ t u v : ℕ, 0 < t → 0 < u → Odd u → Odd v → collatzStep^[t] u = v →
      ∃ bs : List ℕ, bs ≠ [] ∧ OddPath bs u v := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro u v ht hu hoddU hoddV hstep
    have hev : Even (3 * u + 1) := by
      rcases hoddU with ⟨r, hr⟩
      exact ⟨3 * r + 2, by omega⟩
    obtain ⟨b, u', hb, hu'_pos, hu'_odd, hbu'⟩ := exists_halving_decomp (3 * u + 1) (by omega) hev
    have hdvd_b : 2 ^ b ∣ 3 * u + 1 := ⟨u', hbu'.symm⟩
    have hstep_b : collatzStep^[1 + b] u = u' := by
      rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_one, step_of_odd hoddU,
          iterate_halving b (3 * u + 1) hdvd_b, ← hbu', Nat.mul_div_right _ (by positivity)]
    have hle : 1 + b ≤ t := by
      by_contra hlt
      push Not at hlt
      have ht1 : 1 ≤ t := by omega
      have hjb : t - 1 < b := by omega
      have hdvd_t : 2 ^ (t - 1) ∣ 3 * u + 1 :=
        dvd_trans (pow_dvd_pow 2 (Nat.le_of_lt hjb)) hdvd_b
      have hst : collatzStep^[t] u = (3 * u + 1) / 2 ^ (t - 1) := by
        have ht_eq : t = (t - 1) + 1 := by omega
        conv_lhs => rw [ht_eq]
        rw [Function.iterate_add_apply, Function.iterate_one, step_of_odd hoddU,
            iterate_halving (t - 1) (3 * u + 1) hdvd_t]
      have hev_v : Even ((3 * u + 1) / 2 ^ (t - 1)) := by
        rw [even_iff_two_dvd]
        have hd2 : 2 ^ (t - 1) * 2 ∣ 3 * u + 1 := by
          rw [← pow_succ]
          exact dvd_trans (pow_dvd_pow 2 hjb) hdvd_b
        rcases hd2 with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [hq, mul_assoc, Nat.mul_div_right _ (by positivity)]
      rw [← hst, hstep] at hev_v
      exact (Nat.not_even_iff_odd.mpr hoddV) hev_v
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [hstep_b] at hstep
      subst hstep
      exact ⟨[b], by simp, OddPath.cons hb hbu' (OddPath.nil u')⟩
    · have hrem : collatzStep^[t - (1 + b)] u' = v := by
        rw [← hstep_b, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
        exact hstep
      obtain ⟨bs', _, hpath'⟩ :=
        ih (t - (1 + b)) (by omega) u' v (by omega) hu'_pos hu'_odd hoddV hrem
      exact ⟨b :: bs', by simp, OddPath.cons hb hbu' hpath'⟩

private theorem H1_proof : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2.H1 := by
  intro n k hn hk hcyc hn1 hn2 hn4
  let S : Finset ℕ := (Finset.range k).image (fun i => collatzStep^[i] n)
  have hS_ne : S.Nonempty := ⟨n, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, rfl⟩⟩
  let m : ℕ := S.min' hS_ne
  have hm_mem : m ∈ S := Finset.min'_mem S hS_ne
  obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := Finset.mem_image.mp hm_mem
  have hi₀_lt' : i₀ < k := Finset.mem_range.mp hi₀_lt
  have hm_pos : 0 < m := by rw [← hi₀_eq]; exact iterate_pos hn i₀
  have hm_cyc : collatzStep^[k] m = m := by
    rw [← hi₀_eq, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hcyc]
  have hm_min : ∀ t : ℕ, m ≤ collatzStep^[t] m := by
    intro t
    have hmem : collatzStep^[t] m ∈ S := by
      rw [← hi₀_eq, ← Function.iterate_add_apply, iterate_mod_period hk hcyc]
      exact Finset.mem_image.mpr ⟨(t + i₀) % k, Finset.mem_range.mpr (Nat.mod_lt _ hk), rfl⟩
    exact Finset.min'_le S _ hmem
  have hm_ne1 : m ≠ 1 := by
    intro hm1
    have hback : collatzStep^[k - i₀] m = n := by
      rw [← hi₀_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hi₀_lt'), hcyc]
    rw [hm1] at hback
    rcases orbit_one (k - i₀) with h | h | h
    · exact hn1 (hback.symm.trans h)
    · exact hn2 (hback.symm.trans h)
    · exact hn4 (hback.symm.trans h)
  have hm_gt1 : 1 < m := by omega
  have hm_odd : Odd m := by
    by_contra hnot
    have hev : Even m := Nat.not_odd_iff_even.mp hnot
    have hle := hm_min 1
    rw [Function.iterate_one, step_of_even hev] at hle
    have hlt : m / 2 < m := Nat.div_lt_self hm_pos (by omega)
    omega
  have hev3m : Even (3 * m + 1) := by
    rcases hm_odd with ⟨r, hr⟩
    exact ⟨3 * r + 2, by omega⟩
  let x₁ : ℕ := (3 * m + 1) / 2
  have hx1_eq : 2 * x₁ = 3 * m + 1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp hev3m)
  have hx1_step2 : collatzStep^[2] m = x₁ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_add_apply, Function.iterate_one,
        step_of_odd hm_odd, step_of_even hev3m]
  have hx1_pos : 0 < x₁ := by omega
  have hx1_odd : Odd x₁ := by
    by_contra hnot
    have hev1 : Even x₁ := Nat.not_odd_iff_even.mp hnot
    have hle := hm_min 3
    have hst3 : collatzStep^[3] m = x₁ / 2 := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, Function.iterate_add_apply, hx1_step2,
          Function.iterate_one, step_of_even hev1]
    rw [hst3] at hle
    omega
  have hk_ge3 : 3 ≤ k := by
    by_contra hlt
    push Not at hlt
    have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with rfl | rfl
    · rw [Function.iterate_one, step_of_odd hm_odd] at hm_cyc
      omega
    · rw [hx1_step2] at hm_cyc
      omega
  have hback : collatzStep^[k - 2] x₁ = m := by
    rw [← hx1_step2, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact hm_cyc
  obtain ⟨bs, hbs_ne, hpath_bs⟩ := collatz_odd_path (k - 2) x₁ m (by omega) hx1_pos hx1_odd hm_odd hback
  have hpath_last : OddPath [1] m x₁ :=
    OddPath.cons le_rfl (by simpa using hx1_eq) (OddPath.nil x₁)
  have hpath_full : OddPath (bs ++ [1]) x₁ x₁ := oddPath_append hpath_bs hpath_last
  have heq_full := oddPath_eq hpath_full
  have hsum : (bs ++ [1]).sum = bs.sum + 1 := by simp
  have hlen : (bs ++ [1]).length = bs.length + 1 := by simp
  rw [hsum, hlen] at heq_full
  refine ⟨bs, hbs_ne, oddPath_ge_one hpath_bs, ?_, ?_⟩
  · have hCpos : 0 < (foldC (bs ++ [1])).2 := foldC_pos (by simp)
    have hmul : ((2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)) * (x₁ : ℤ) =
        (foldC (bs ++ [1])).2 := by linarith
    have hx1z : (0 : ℤ) < (x₁ : ℤ) := by exact_mod_cast hx1_pos
    nlinarith
  · refine ⟨(x₁ : ℤ), ?_⟩
    change (foldC (bs ++ [1])).2 =
      ((2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)) * (x₁ : ℤ)
    linarith

end OMA.P_CollatzConjecture_collatz_conjecture_R1_H2_R2_H1

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2.H1 :=
  OMA.P_CollatzConjecture_collatz_conjecture_R1_H2_R2_H1.H1_proof
