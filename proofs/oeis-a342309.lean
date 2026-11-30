import OMAStatements.S_oeis_a342309
import Mathlib

namespace OMA.P_oeis_a342309
open OMA.S_oeis_a342309

theorem exists_dvd (p q n : ℕ) [Fact p.Prime] (hn : ¬ p ∣ n) : ∃ j < p, p ∣ q + j * n := by
  have hn' : (n : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  refine ⟨((-(q : ZMod p)) * (n : ZMod p)⁻¹).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  field_simp
  ring

theorem run_start (p q n L : ℕ) (hp : p.Prime) (hn : ¬ p ∣ n) (hpL : p ≤ L + 1)
    (hnp : p ≤ n + 1) (hrun : ∀ j < L + 1, (q + j * n).Prime) : q = p := by
  haveI := Fact.mk hp
  obtain ⟨j, hj, hd⟩ := exists_dvd p q n hn
  have hpr := hrun j (by omega)
  have he := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hd
  have hq2 := (hrun 0 (by omega)).two_le
  simp only [zero_mul, add_zero] at hq2
  rcases j with _ | j
  · simpa using he.symm
  · have : q + n ≤ q + (j + 1) * n := by nlinarith
    omega

theorem sup_eq (n L q0 : ℕ) (hw : ∀ j < L, (q0 + j * n).Prime)
    (hub : ∀ q, ¬ ∀ j < L + 1, (q + j * n).Prime) : A123556 n = L := by
  unfold A123556
  apply IsGreatest.csSup_eq
  refine ⟨⟨q0, hw⟩, ?_⟩
  rintro L' ⟨q, hq⟩
  by_contra h
  push_neg at h
  exact hub q (fun j hj => hq j (by omega))

theorem inf342 (n L p : ℕ) (hL : A123556 n = L) (hp : ∀ j < L, (p + j * n).Prime)
    (hlow : ∀ q < p, ¬ ∀ j < L, (q + j * n).Prime) : A342309 n = p := by
  unfold A342309
  rw [hL]
  show sInf {q : ℕ | ∀ j < L, (q + j * n).Prime} = p
  apply le_antisymm (Nat.sInf_le (show p ∈ {q : ℕ | ∀ j < L, (q + j * n).Prime} from hp))
  apply le_csInf ⟨p, show p ∈ {q : ℕ | ∀ j < L, (q + j * n).Prime} from hp⟩
  intro q hq
  by_contra h
  push_neg at h
  exact hlow q h hq

theorem inf053 (n p : ℕ) (hp : p.Prime) (hnd : ¬ p ∣ n)
    (hlow : ∀ r < p, r.Prime → r ∣ n) : A053669 n = p := by
  unfold A053669
  show sInf {p : ℕ | p.Prime ∧ ¬ p ∣ n} = p
  apply le_antisymm (Nat.sInf_le (show p ∈ {p : ℕ | p.Prime ∧ ¬ p ∣ n} from ⟨hp, hnd⟩))
  apply le_csInf ⟨p, show p ∈ {p : ℕ | p.Prime ∧ ¬ p ∣ n} from ⟨hp, hnd⟩⟩
  rintro r ⟨hr, hrn⟩
  by_contra h
  push_neg at h
  exact hrn (hlow r h hr)

theorem A123556_1 : A123556 1 = 2 := by
  apply sup_eq 1 2 2
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 2 q 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 2 (by norm_num)) (by norm_num)

theorem A342309_1 : A342309 1 = 2 := by
  apply inf342 1 2 2 A123556_1
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)

theorem A053669_1 : A053669 1 = 2 := by
  apply inf053 1 2 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_2 : A123556 2 = 3 := by
  apply sup_eq 2 3 3
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 3 q 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 3 (by norm_num)) (by norm_num)

theorem A342309_2 : A342309 2 = 3 := by
  apply inf342 2 3 3 A123556_2
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)

theorem A053669_2 : A053669 2 = 3 := by
  apply inf053 2 3 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_3 : A123556 3 = 2 := by
  apply sup_eq 3 2 2
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 2 q 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 2 (by norm_num)) (by norm_num)

theorem A342309_3 : A342309 3 = 2 := by
  apply inf342 3 2 2 A123556_3
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)

theorem A053669_3 : A053669 3 = 2 := by
  apply inf053 3 2 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_4 : A123556 4 = 3 := by
  apply sup_eq 4 3 3
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 3 q 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 3 (by norm_num)) (by norm_num)

theorem A342309_4 : A342309 4 = 3 := by
  apply inf342 4 3 3 A123556_4
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)

theorem A053669_4 : A053669 4 = 3 := by
  apply inf053 4 3 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_5 : A123556 5 = 2 := by
  apply sup_eq 5 2 2
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 2 q 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 2 (by norm_num)) (by norm_num)

theorem A342309_5 : A342309 5 = 2 := by
  apply inf342 5 2 2 A123556_5
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)

theorem A053669_5 : A053669 5 = 2 := by
  apply inf053 5 2 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_6 : A123556 6 = 5 := by
  apply sup_eq 6 5 5
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 5 q 6 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 5 (by norm_num)) (by norm_num)

theorem A342309_6 : A342309 6 = 5 := by
  apply inf342 6 5 5 A123556_6
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)

theorem A053669_6 : A053669 6 = 5 := by
  apply inf053 6 5 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_7 : A123556 7 = 1 := by
  apply sup_eq 7 1 2
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 2 q 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 1 (by norm_num)) (by norm_num)

theorem A342309_7 : A342309 7 = 2 := by
  apply inf342 7 1 2 A123556_7
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)

theorem A053669_7 : A053669 7 = 2 := by
  apply inf053 7 2 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_8 : A123556 8 = 3 := by
  apply sup_eq 8 3 3
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 3 q 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 3 (by norm_num)) (by norm_num)

theorem A342309_8 : A342309 8 = 3 := by
  apply inf342 8 3 3 A123556_8
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)

theorem A053669_8 : A053669 8 = 3 := by
  apply inf053 8 3 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_9 : A123556 9 = 2 := by
  apply sup_eq 9 2 2
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 2 q 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 2 (by norm_num)) (by norm_num)

theorem A342309_9 : A342309 9 = 2 := by
  apply inf342 9 2 2 A123556_9
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)

theorem A053669_9 : A053669 9 = 2 := by
  apply inf053 9 2 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_10 : A123556 10 = 3 := by
  apply sup_eq 10 3 3
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 3 q 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 3 (by norm_num)) (by norm_num)

theorem A342309_10 : A342309 10 = 3 := by
  apply inf342 10 3 3 A123556_10
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)

theorem A053669_10 : A053669 10 = 3 := by
  apply inf053 10 3 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_11 : A123556 11 = 2 := by
  apply sup_eq 11 2 2
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 2 q 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 2 (by norm_num)) (by norm_num)

theorem A342309_11 : A342309 11 = 2 := by
  apply inf342 11 2 2 A123556_11
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)

theorem A053669_11 : A053669 11 = 2 := by
  apply inf053 11 2 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_12 : A123556 12 = 5 := by
  apply sup_eq 12 5 5
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 5 q 12 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 5 (by norm_num)) (by norm_num)

theorem A342309_12 : A342309 12 = 5 := by
  apply inf342 12 5 5 A123556_12
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)

theorem A053669_12 : A053669 12 = 5 := by
  apply inf053 12 5 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_13 : A123556 13 = 1 := by
  apply sup_eq 13 1 2
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 2 q 13 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 1 (by norm_num)) (by norm_num)

theorem A342309_13 : A342309 13 = 2 := by
  apply inf342 13 1 2 A123556_13
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)

theorem A053669_13 : A053669 13 = 2 := by
  apply inf053 13 2 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_14 : A123556 14 = 3 := by
  apply sup_eq 14 3 3
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 3 q 14 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 3 (by norm_num)) (by norm_num)

theorem A342309_14 : A342309 14 = 3 := by
  apply inf342 14 3 3 A123556_14
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)

theorem A053669_14 : A053669 14 = 3 := by
  apply inf053 14 3 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_15 : A123556 15 = 2 := by
  apply sup_eq 15 2 2
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 2 q 15 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 2 (by norm_num)) (by norm_num)

theorem A342309_15 : A342309 15 = 2 := by
  apply inf342 15 2 2 A123556_15
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)

theorem A053669_15 : A053669 15 = 2 := by
  apply inf053 15 2 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_16 : A123556 16 = 2 := by
  apply sup_eq 16 2 3
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 3 q 16 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 2 (by norm_num)) (by norm_num)

theorem A342309_16 : A342309 16 = 3 := by
  apply inf342 16 2 3 A123556_16
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)

theorem A053669_16 : A053669 16 = 3 := by
  apply inf053 16 3 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_17 : A123556 17 = 2 := by
  apply sup_eq 17 2 2
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 2 q 17 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 2 (by norm_num)) (by norm_num)

theorem A342309_17 : A342309 17 = 2 := by
  apply inf342 17 2 2 A123556_17
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)

theorem A053669_17 : A053669 17 = 2 := by
  apply inf053 17 2 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_18 : A123556 18 = 4 := by
  apply sup_eq 18 4 5
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 5 q 18 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 4 (by norm_num)) (by norm_num)

theorem A342309_18 : A342309 18 = 5 := by
  apply inf342 18 4 5 A123556_18
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)

theorem A053669_18 : A053669 18 = 5 := by
  apply inf053 18 5 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_19 : A123556 19 = 1 := by
  apply sup_eq 19 1 2
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 2 q 19 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 1 (by norm_num)) (by norm_num)

theorem A342309_19 : A342309 19 = 2 := by
  apply inf342 19 1 2 A123556_19
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)

theorem A053669_19 : A053669 19 = 2 := by
  apply inf053 19 2 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_20 : A123556 20 = 3 := by
  apply sup_eq 20 3 3
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 3 q 20 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 3 (by norm_num)) (by norm_num)

theorem A342309_20 : A342309 20 = 3 := by
  apply inf342 20 3 3 A123556_20
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)

theorem A053669_20 : A053669 20 = 3 := by
  apply inf053 20 3 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_21 : A123556 21 = 2 := by
  apply sup_eq 21 2 2
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 2 q 21 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 2 (by norm_num)) (by norm_num)

theorem A342309_21 : A342309 21 = 2 := by
  apply inf342 21 2 2 A123556_21
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)

theorem A053669_21 : A053669 21 = 2 := by
  apply inf053 21 2 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

theorem A123556_22 : A123556 22 = 2 := by
  apply sup_eq 22 2 7
  · intro j hj; interval_cases j <;> norm_num
  · intro q h
    have hq := run_start 3 q 22 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    subst hq
    exact absurd (h 1 (by norm_num)) (by norm_num)

theorem A342309_22 : A342309 22 = 7 := by
  apply inf342 22 2 7 A123556_22
  · intro j hj; interval_cases j <;> norm_num
  · intro q hq h
    interval_cases q
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)
    · exact absurd (h 0 (by norm_num)) (by norm_num)

theorem A053669_22 : A053669 22 = 3 := by
  apply inf053 22 3 (by norm_num) (by norm_num)
  intro r hr hrp
  interval_cases r <;> first | (exfalso; norm_num at hrp; done) | norm_num

end OMA.P_oeis_a342309

open OMA.S_oeis_a342309 OMA.P_oeis_a342309 in
theorem OMA.solution : type_of% @OMA.S_oeis_a342309.main := by
  refine ⟨fun n h1 h2 => ?_, A342309_22, A053669_22⟩
  interval_cases n
  · rw [A342309_1, A053669_1]
  · rw [A342309_2, A053669_2]
  · rw [A342309_3, A053669_3]
  · rw [A342309_4, A053669_4]
  · rw [A342309_5, A053669_5]
  · rw [A342309_6, A053669_6]
  · rw [A342309_7, A053669_7]
  · rw [A342309_8, A053669_8]
  · rw [A342309_9, A053669_9]
  · rw [A342309_10, A053669_10]
  · rw [A342309_11, A053669_11]
  · rw [A342309_12, A053669_12]
  · rw [A342309_13, A053669_13]
  · rw [A342309_14, A053669_14]
  · rw [A342309_15, A053669_15]
  · rw [A342309_16, A053669_16]
  · rw [A342309_17, A053669_17]
  · rw [A342309_18, A053669_18]
  · rw [A342309_19, A053669_19]
  · rw [A342309_20, A053669_20]
  · rw [A342309_21, A053669_21]
