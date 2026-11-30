import OMAStatements.S_oeis_a248982
import Mathlib

open OMA.S_oeis_a248982

namespace OMA.P248982

private def E (r : ℕ) : ℕ := Nat.fib (r + 2) + 2 * r * Nat.fib (r + 1)

private lemma E_not_fib {r : ℕ} (hr : 5 ≤ r) (j : ℕ) : E r ≠ Nat.fib j := by
  have hluc : 2 * (r + 1) ≤ Nat.fib r + Nat.fib (r + 2) := by
    induction r, hr using Nat.le_induction with
    | base => decide +kernel
    | succ r _ ih =>
      have h := Nat.fib_mono (show 3 ≤ r + 1 by omega); norm_num at h
      have := Nat.fib_le_fib_succ (n := r); rw [show r + 1 + 2 = r + 3 by omega, Nat.fib_add_two]; nlinarith
  intro he
  have hp : 0 < Nat.fib (r + 1) := Nat.fib_pos.mpr (by omega)
  have hf := Nat.fib_lt_fib_succ (show 2 ≤ r by omega)
  have hrec := Nat.fib_add_two (n := r)
  have hlo : Nat.fib (r + 3) < E r := by rw [E, Nat.fib_add_two]; nlinarith
  have hhi : E r < Nat.fib (2 * r + 2) := by
    have hd : Nat.fib (2 * r + 2) = Nat.fib (r + 1) * (Nat.fib r + Nat.fib (r + 2)) := by
      rw [show 2 * r + 2 = r + (r + 1) + 1 by omega, Nat.fib_add]; ring
    rw [E, hd]; nlinarith
  have hjlo : r + 3 < j := by_contra fun h => by have := Nat.fib_mono (show j ≤ r + 3 by omega); omega
  have hjhi : j < 2 * r + 2 := by_contra fun h => by have := Nat.fib_mono (show 2 * r + 2 ≤ j by omega); omega
  let t := j - (r + 1)
  have ht : 3 ≤ t ∧ t ≤ r := by dsimp [t]; omega
  have hft : 2 ≤ Nat.fib t := by have := Nat.fib_mono ht.1; norm_num at this; exact this
  have hlt : Nat.fib t < Nat.fib (r + 1) := (Nat.fib_mono ht.2).trans_lt hf
  have ha := Nat.fib_add r t; rw [show r + t + 1 = j by dsimp [t]; omega, ← he] at ha
  have hm : Nat.ModEq (Nat.fib (r + 1)) (Nat.fib r) (Nat.fib r * Nat.fib t) := by
    simpa [Nat.ModEq, E, hrec, Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using congrArg (· % Nat.fib (r + 1)) ha
  have hd : Nat.fib (r + 1) ∣ Nat.fib r * (Nat.fib t - 1) := by simpa [Nat.mul_sub] using hm.dvd'
  have := Nat.le_of_dvd (show 0 < Nat.fib t - 1 by omega) ((Nat.fib_coprime_fib_succ r).symm.dvd_of_dvd_mul_left hd)
  omega

private def e (n : ℕ) : ℕ :=
  if n < 10 then ([0, 1, 3, 2, 6, 13, 5, 26, 8, 53] : List ℕ)[n]?.getD 0
  else if n % 2 = 0 then E (n / 2) else Nat.fib (n / 2 + 3)

private lemma e_even {r : ℕ} (hr : 5 ≤ r) : e (2 * r) = E r := by simp [e, show ¬ 2 * r < 10 by omega]
private lemma e_odd {r : ℕ} (hr : 5 ≤ r) : e (2 * r + 1) = Nat.fib (r + 3) := by
  simp [e, show ¬ 2 * r + 1 < 10 by omega, Nat.add_div]

private lemma sum_even {r : ℕ} (hr : 5 ≤ r) :
    ∑ m ∈ Finset.Ico 1 (2 * r), e m = (2 * r - 1) * Nat.fib (r + 2) := by
  induction r, hr using Nat.le_induction with
  | base => decide +kernel
  | succ r hr ih =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), ih, e_even hr, e_odd hr]
    simp only [E, show r + 1 + 2 = r + 3 by omega, Nat.add_sub_cancel, Nat.fib_add_two]
    have : 2 * r - 1 + 1 = 2 * r := by omega
    nlinarith

private lemma fib_gap (j k : ℕ) (h : Nat.fib j < Nat.fib (k + 1)) : Nat.fib j ≤ Nat.fib k :=
  Nat.fib_mono (by_contra fun hn => by have := Nat.fib_mono (show k + 1 ≤ j by omega); omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma init_ok : ∀ n ∈ Finset.Icc 1 9,
    (0 < e n ∧ (∀ m ∈ Finset.Ico 1 n, e m ≠ e n) ∧
      ∃ j ∈ Finset.range 10, (∑ m ∈ Finset.Ico 1 n, e m) + e n = n * Nat.fib j) ∧
    (∑ m ∈ Finset.Ico 1 n, e m) + e n < n * Nat.fib 10 ∧
    (∀ y ∈ Finset.range (e n), ¬ (0 < y ∧ (∀ m ∈ Finset.Ico 1 n, e m ≠ y) ∧
      ∃ j ∈ Finset.range 10, (∑ m ∈ Finset.Ico 1 n, e m) + y = n * Nat.fib j)) := by decide +kernel

private lemma e_isSeq : IsSeq e := fun n hn => by
  have hEstr : StrictMono E := strictMono_nat_of_lt_succ fun r => by
    have := Nat.fib_le_fib_succ (n := r + 1); have := Nat.fib_le_fib_succ (n := r + 2)
    have : 0 < Nat.fib (r + 2) := Nat.fib_pos.mpr (by omega)
    unfold E; simp only [show r + 1 + 1 = r + 2 by omega, show r + 1 + 2 = (r + 2) + 1 by omega]; nlinarith
  have hib (m : ℕ) (hm : m < 10) : e m ≤ 53 := by interval_cases m <;> norm_num [e]
  by_cases h10 : n < 10
  · obtain ⟨⟨hp, hu, j, _, hj⟩, hb, hmin⟩ := init_ok n (Finset.mem_Icc.mpr ⟨hn, by omega⟩)
    refine ⟨⟨hp, fun m h1 h2 => hu m (Finset.mem_Ico.mpr ⟨h1, h2⟩), j, hj⟩, fun y ⟨hyp, hyu, k, hk⟩ => by_contra fun h => ?_⟩
    have hkb : k < 10 := by_contra fun h' => by have := Nat.mul_le_mul_left n (Nat.fib_mono (show 10 ≤ k by omega)); omega
    exact hmin y (Finset.mem_range.mpr (by omega))
      ⟨hyp, fun m hm => hyu m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2, k, Finset.mem_range.mpr hkb, hk⟩
  · have hr : 5 ≤ n / 2 := by omega
    by_cases hn2 : n % 2 = 0
    · obtain ⟨r, rfl⟩ : ∃ r, n = 2 * r := ⟨n / 2, by omega⟩
      have hr : 5 ≤ r := by omega
      rw [e_even hr]
      have hp : 0 < Nat.fib r := Nat.fib_pos.mpr (by omega)
      have hmono := Nat.fib_le_fib_succ (n := r)
      have hup : Nat.fib (r + 1) ≤ 2 * Nat.fib r := by
        have h := Nat.fib_add_two (n := r - 1); have := Nat.fib_mono (show r - 1 ≤ r by omega)
        rw [show r - 1 + 2 = r + 1 by omega, show r - 1 + 1 = r by omega] at h; omega
      have hrec := Nat.fib_add_two (n := r)
      have hfs : Nat.fib (r + 3) = Nat.fib (r + 1) + Nat.fib (r + 2) := Nat.fib_add_two
      have hsub : 2 * r - 1 + 1 = 2 * r := by omega
      refine ⟨⟨by unfold E; nlinarith, fun m _ hm => ?_, r + 3, by rw [sum_even hr, E, hfs]; nlinarith⟩,
        fun y ⟨hypos, hynew, j, hj⟩ => ?_⟩
      · by_cases hs : m < 10
        · have := hib m hs; have := hEstr.monotone hr
          have : E 5 = 93 := by decide +kernel
          omega
        · by_cases hev : m % 2 = 0
          · rw [show m = 2 * (m / 2) by omega, e_even (by omega)]; exact (hEstr (by omega)).ne
          · rw [show m = 2 * (m / 2) + 1 by omega, e_odd (by omega)]; exact (E_not_fib hr _).symm
      · rw [sum_even hr] at hj
        by_cases hlg : Nat.fib (r + 3) ≤ Nat.fib j
        · unfold E; rw [hfs] at hlg; nlinarith
        · have hsm := fib_gap j (r + 2) (by simpa only [Nat.add_assoc, Nat.reduceAdd] using not_le.mp hlg)
          by_cases heq : Nat.fib j = Nat.fib (r + 2)
          · have ⟨m, hm1, hm2, hm3⟩ : ∃ m, 1 ≤ m ∧ m < 2 * r ∧ e m = Nat.fib (r + 2) :=
              if h5 : r = 5 then h5 ▸ ⟨5, by decide, by decide, by decide +kernel⟩
              else ⟨2 * (r - 1) + 1, by omega, by omega, by rw [e_odd (by omega)]; congr 1; omega⟩
            exact (hynew m hm1 hm2 (hm3.trans (show y = Nat.fib (r + 2) by rw [heq] at hj; nlinarith).symm)).elim
          · have := fib_gap j (r + 1) (by simpa only [Nat.add_assoc, Nat.reduceAdd] using (show Nat.fib j < Nat.fib (r + 2) by omega))
            nlinarith
    · obtain ⟨r, rfl⟩ : ∃ r, n = 2 * r + 1 := ⟨n / 2, by omega⟩
      have hr : 5 ≤ r := by omega
      have hfs : Nat.fib (r + 3) = Nat.fib (r + 1) + Nat.fib (r + 2) := Nat.fib_add_two
      have hso : ∑ m ∈ Finset.Ico 1 (2 * r + 1), e m = 2 * r * Nat.fib (r + 3) := by
        rw [Finset.sum_Ico_succ_top (by omega), sum_even hr, e_even hr, E, hfs]
        have : 2 * r - 1 + 1 = 2 * r := by omega
        nlinarith
      rw [e_odd hr]
      refine ⟨⟨Nat.fib_pos.mpr (by omega), fun m _ hm => ?_, r + 3, by rw [hso]; ring⟩, fun y ⟨hypos, _, j, hj⟩ => ?_⟩
      · by_cases hs : m < 10
        · by_cases hj : r + 3 < 10
          · have h1 : r + 3 = 8 ∨ r + 3 = 9 := by omega
            rcases h1 with h1 | h1 <;> (rw [h1]; interval_cases m <;> norm_num [e, Nat.fib_add_two])
          · have hb := Nat.fib_mono (show 10 ≤ r + 3 by omega)
            have : Nat.fib 10 = 55 := by decide +kernel
            have := hib m hs; omega
        · by_cases hev : m % 2 = 0
          · rw [show m = 2 * (m / 2) by omega, e_even (by omega)]; exact E_not_fib (by omega) _
          · rw [show m = 2 * (m / 2) + 1 by omega, e_odd (by omega)]; exact ((Nat.fib_lt_fib (by omega)).mpr (by omega)).ne
      · rw [hso] at hj
        by_cases hlg : Nat.fib (r + 3) ≤ Nat.fib j
        · nlinarith
        · have := fib_gap j (r + 2) (by simpa only [Nat.add_assoc, Nat.reduceAdd] using not_le.mp hlg)
          have : 0 < Nat.fib (r + 1) := Nat.fib_pos.mpr (by omega); have := Nat.fib_le_fib_succ (n := r)
          have := Nat.fib_add_two (n := r); rw [hfs] at hj; nlinarith

end OMA.P248982

open OMA.P248982 in
theorem OMA.solution : type_of% @OMA.S_oeis_a248982.main := by
  refine ⟨⟨e, e_isSeq⟩, fun a ha => ?_⟩
  have he : ∀ n, 1 ≤ n → a n = e n := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hs : {y | Eligible a n y} = {y | Eligible e n y} := Set.ext fun y => by
        unfold Eligible
        rw [Finset.sum_congr rfl fun m hm => ih m (Finset.mem_Ico.mp hm).2 (Finset.mem_Ico.mp hm).1]
        exact and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun m => forall_congr' fun h1 =>
          forall_congr' fun h2 => by rw [ih m h2 h1]
      exact (hs ▸ ha n hn).unique (e_isSeq n hn)
  refine ⟨fun n hn => ?_, fun n hn => by rw [he (2 * n + 1) (by omega)]; exact e_odd (by omega)⟩
  rw [he n (by omega), he (n - 2) (by omega), he (n - 4) (by omega), he (n - 6) (by omega), he (n - 8) (by omega)]
  let r := n / 2 - 4; have hr : 5 ≤ r := by dsimp [r]; omega
  by_cases hp : n % 2 = 0
  · rw [show n - 2 = 2 * (r + 3) by dsimp [r]; omega, show n - 4 = 2 * (r + 2) by dsimp [r]; omega,
      show n - 6 = 2 * (r + 1) by dsimp [r]; omega, show n - 8 = 2 * r by dsimp [r]; omega,
      show n = 2 * (r + 4) by dsimp [r]; omega,
      e_even (by omega), e_even (by omega), e_even (by omega), e_even (by omega), e_even hr]
    have h2 := Nat.fib_add_two (n := r); have h3 := Nat.fib_add_two (n := r + 1)
    have h4 := Nat.fib_add_two (n := r + 2); have h5 := Nat.fib_add_two (n := r + 3); have h6 := Nat.fib_add_two (n := r + 4)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h3 h4 h5 h6
    simp only [E, Nat.add_assoc, Nat.reduceAdd, h6, h5, h4, h3, h2]; push_cast; ring
  · rw [show n - 2 = 2 * (r + 3) + 1 by dsimp [r]; omega, show n - 4 = 2 * (r + 2) + 1 by dsimp [r]; omega,
      show n - 6 = 2 * (r + 1) + 1 by dsimp [r]; omega, show n - 8 = 2 * r + 1 by dsimp [r]; omega,
      show n = 2 * (r + 4) + 1 by dsimp [r]; omega,
      e_odd (by omega), e_odd (by omega), e_odd (by omega), e_odd (by omega), e_odd hr]
    have h2 := Nat.fib_add_two (n := r + 3); have h3 := Nat.fib_add_two (n := r + 4); have h4 := Nat.fib_add_two (n := r + 5)
    norm_num [Nat.add_assoc] at h2 h3 h4 ⊢; zify at h2 h3 h4; linarith
