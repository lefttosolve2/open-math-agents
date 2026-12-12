import OMAStatements.S_oeis_a352849

/-! Every positive target whose prime factors divide a selected term must have
appeared by the time a sufficiently large such term is selected. This gives a
necessary and sufficient inductive criterion on simultaneous prime factors. -/

namespace OMA.R_oeis_a352849_R2

namespace GreedyHistory
open OMA.S_oeis_a352849

lemma len (t : ℕ) : (terms t).length = t + 3 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [terms, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma pick (t : ℕ) (hpos : ∀ z ∈ terms t, 0 < z) :
    0 < next (terms t) ∧ next (terms t) ∉ terms t ∧
    (next (terms t)).Coprime ((terms t).getD 0 0) ∧
    (next (terms t)).Coprime ((terms t).getD 1 0) := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes ((terms t).sum + 1)
  have small {x : ℕ} (hx : x ∈ terms t) : x < p := by
    have h := List.le_sum_of_mem hx
    omega
  have headmem (i : ℕ) (hi : i < (terms t).length) : (terms t).getD i 0 ∈ terms t := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _
  have hc {x : ℕ} (hx : x ∈ terms t) : p.Coprime x :=
    hprime.coprime_iff_not_dvd.mpr (fun hd => (small hx).not_ge (Nat.le_of_dvd (hpos x hx) hd))
  apply Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ k ∉ terms t ∧
    k.Coprime ((terms t).getD 0 0) ∧ k.Coprime ((terms t).getD 1 0)})
  exact ⟨p, hprime.pos, fun h => (lt_irrefl p) (small h),
    hc (headmem 0 (by rw [len]; omega)), hc (headmem 1 (by rw [len]; omega))⟩

lemma positive (t : ℕ) : ∀ z ∈ terms t, 0 < z := by
  induction t with
  | zero => simp [terms]
  | succ t ih =>
    intro z hz
    rcases List.mem_cons.mp hz with h | h
    · exact h ▸ (pick t ih).1
    · exact ih z h

lemma spec (t : ℕ) : 0 < next (terms t) ∧ next (terms t) ∉ terms t ∧
    (next (terms t)).Coprime ((terms t).getD 0 0) ∧
    (next (terms t)).Coprime ((terms t).getD 1 0) := pick t (positive t)

lemma nodup (t : ℕ) : (terms t).Nodup := by
  induction t with
  | zero => decide
  | succ t ih => exact List.nodup_cons.mpr ⟨(spec t).2.1, ih⟩

lemma choose_le {t m : ℕ} (hm : 0 < m) (hu : m ∉ terms t)
    (h0 : m.Coprime ((terms t).getD 0 0)) (h1 : m.Coprime ((terms t).getD 1 0)) :
    next (terms t) ≤ m :=
  Nat.sInf_le (s := {k : ℕ | 0 < k ∧ k ∉ terms t ∧
    k.Coprime ((terms t).getD 0 0) ∧ k.Coprime ((terms t).getD 1 0)}) ⟨hm, hu, h0, h1⟩

lemma stable {s t i : ℕ} (hst : s ≤ t) (hi : i < s + 3) :
    (terms t).reverse.getD i 0 = (terms s).reverse.getD i 0 := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    rw [terms, List.reverse_cons, List.getD_append]
    · exact ih
    · rw [List.length_reverse, len]; omega

lemma lookup {t n : ℕ} (hn : 1 ≤ n) (hi : n ≤ t + 3) :
    (terms t).reverse.getD (n - 1) 0 = a n := by
  unfold a
  rcases le_total t n with h | h
  · exact (stable h (by omega)).symm
  · exact stable h (by omega)

lemma index_mem {t n : ℕ} (hn : 1 ≤ n) (hi : n ≤ t + 3) : a n ∈ terms t := by
  rw [← lookup hn hi, List.getD_eq_getElem _ _ (by rw [List.length_reverse, len]; omega)]
  exact List.mem_reverse.mp (List.getElem_mem _)

lemma mem_index {t m : ℕ} (h : m ∈ terms t) : ∃ n, 1 ≤ n ∧ n ≤ t + 3 ∧ a n = m := by
  have hr := List.mem_reverse.mpr h
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hr
  have hil : i < t + 3 := by simpa only [List.length_reverse, len] using hi
  refine ⟨i+1, by omega, by omega, ?_⟩
  rw [← lookup (t := t) (by omega) (by omega)]
  simpa only [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi] using he

lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := positive n _ (index_mem hn (by omega))

lemma a_inj : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  let t := i + j
  have hI : i - 1 < (terms t).reverse.length := by rw [List.length_reverse, len]; dsimp [t]; omega
  have hJ : j - 1 < (terms t).reverse.length := by rw [List.length_reverse, len]; dsimp [t]; omega
  rw [← lookup (t := t) hi (by dsimp [t]; omega), ← lookup (t := t) hj (by dsimp [t]; omega),
    List.getD_eq_getElem _ _ hI, List.getD_eq_getElem _ _ hJ] at he
  have h := (List.nodup_reverse.mpr (nodup t)).getElem_inj_iff.mp he
  omega

lemma at_next (t : ℕ) : a (t+4) = next (terms t) := by
  rw [← lookup (t := t+1) (by omega) (by omega), terms, List.reverse_cons,
    List.getD_append_right _ _ _ _ (by simp [len])]
  simp [len]

end GreedyHistory

open OMA.S_oeis_a352849

/-- Once a term appears, every smaller positive integer whose prime divisors
also divide that term is already present. -/
def H1 : Prop :=
  (∀ j : ℕ, 1 ≤ j → 0 < a j) ∧ Set.InjOn a {j : ℕ | 1 ≤ j} ∧
    ∀ j m : ℕ, 1 ≤ j → 0 < m → m ≤ a j →
      (∀ p : ℕ, p.Prime → p ∣ m → p ∣ a j) →
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ a i = m

/-- A single term contains all the prime factors through 13. -/
def H2 : Prop := ∃ j : ℕ, 1 ≤ j ∧
  ∀ p : ℕ, p.Prime → p ≤ 13 → p ∣ a j

/-- Extend a simultaneous occurrence to include the next prime. -/
def H3 : Prop := ∀ r : ℕ, r.Prime → 13 < r →
  (∃ i : ℕ, 1 ≤ i ∧ ∀ p : ℕ, p.Prime → p < r → p ∣ a i) →
   ∃ j : ℕ, 1 ≤ j ∧ ∀ p : ℕ, p.Prime → p ≤ r → p ∣ a j

lemma all_prime_thresholds (hbase : H2) (hext : H3) (B : ℕ) :
    ∃ j : ℕ, 1 ≤ j ∧ ∀ p : ℕ, p.Prime → p ≤ B → p ∣ a j := by
  induction B with
  | zero =>
    obtain ⟨j, hj, h⟩ := hbase
    exact ⟨j, hj, fun p hp hle => h p hp (by omega)⟩
  | succ n ih =>
    by_cases hsmall : n+1 ≤ 13
    · obtain ⟨j, hj, h⟩ := hbase
      exact ⟨j, hj, fun p hp hle => h p hp (hle.trans hsmall)⟩
    · obtain ⟨i, hi, h⟩ := ih
      by_cases hr : (n+1).Prime
      · exact hext (n+1) hr (by omega) ⟨i, hi, fun p hp hlt => h p hp (by omega)⟩
      · refine ⟨i, hi, fun p hp hle => h p hp ?_⟩
        by_contra! hgt
        exact hr ((show p = n+1 by omega) ▸ hp)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a352849.main := by
  rintro ⟨hpos, hinj, hprev⟩ hbase hext
  refine ⟨fun n hn => hpos n hn, hinj, ?_⟩
  intro m hm
  change 1 ≤ m at hm
  obtain ⟨q, hmq, hq⟩ := Nat.exists_infinite_primes m
  obtain ⟨j, hj, hall⟩ := all_prime_thresholds hbase hext q
  have hmj := hmq.trans (Nat.le_of_dvd (hpos j hj) (hall q hq le_rfl))
  obtain ⟨i, hi, _, he⟩ := hprev j m hj hm hmj
    (fun p hp hd => hall p hp ((Nat.le_of_dvd hm hd).trans hmq))
  exact ⟨i, hi, he⟩

lemma thresholds_of_surjective (h : Set.SurjOn a {i : ℕ | 1 ≤ i} {m : ℕ | 1 ≤ m})
    (B : ℕ) : ∃ j : ℕ, 1 ≤ j ∧ ∀ p : ℕ, p.Prime → p ≤ B → p ∣ a j := by
  obtain ⟨j, hj, he⟩ := h (show B.factorial ∈ {m : ℕ | 1 ≤ m} from Nat.factorial_pos _)
  refine ⟨j, hj, fun p hp hle => ?_⟩
  rw [he]
  exact Nat.dvd_factorial hp.pos hle

end OMA.R_oeis_a352849_R2
