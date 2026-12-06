import OMAReductions.R_oeis_a354255_R1

/-!
# Proof of `OMA.R_oeis_a354255_R1.H1`

If `b n` is even for some `n ≥ 1`, then for every `m` with `n < m ≤ 2 * n`,
`b n` lies in the trailing coprimality window of length `⌊m / 2⌋` inside `terms (m - 1)`.
Since the candidate set defining `next (terms (m - 1))` is always nonempty (containing any prime
exceeding the sum of previous terms), `b m` is coprime to `b n` and therefore odd.
-/

namespace OMA.P_oeis_a354255_R1_H1

open OMA.S_oeis_a354255

private lemma terms_length (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma terms_getD_eq (k i : ℕ) (hi : i < k) :
    (terms k).getD i 0 = (terms (i + 1)).getD i 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [← ih hlt]
      simp only [terms, List.getD_eq_getElem?_getD]
      have hlen : i < (terms k).length := by rw [terms_length]; exact hlt
      rw [List.getElem?_append_left hlen]
    · rfl

private lemma b_succ (k : ℕ) : b (k + 1) = next (terms k) := by
  simp only [b, Nat.add_sub_cancel, terms, List.getD_eq_getElem?_getD]
  have hlen : (terms k).length = k := terms_length k
  have hget : (terms k ++ [next (terms k)])[k]? = some (next (terms k)) := by
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl
  rw [hget]
  rfl

private lemma b_eq_getD (k n : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k) :
    b n = (terms k).getD (n - 1) 0 := by
  have hi : n - 1 < k := by omega
  have h1 := terms_getD_eq k (n - 1) hi
  have h2 : n - 1 + 1 = n := by omega
  rw [h2] at h1
  exact h1.symm

private lemma next_mem_pos (k : ℕ) :
    (∀ x ∈ terms k, 0 < x) ∧
      next (terms k) ∈
        {m : ℕ | 0 < m ∧ m ∉ terms k ∧
          ∀ x ∈ (terms k).drop ((terms k).length - ((terms k).length + 1) / 2),
            Nat.Coprime m x} := by
  induction k with
  | zero =>
    have hne : {m : ℕ | 0 < m ∧ m ∉ ([] : List ℕ) ∧
        ∀ x ∈ ([] : List ℕ).drop (([] : List ℕ).length - (([] : List ℕ).length + 1) / 2),
          Nat.Coprime m x}.Nonempty :=
      ⟨1, by simp⟩
    refine ⟨by simp [terms], ?_⟩
    simpa [terms, next] using Nat.sInf_mem hne
  | succ k ih =>
    obtain ⟨hpos, hmem⟩ := ih
    have hpos_next : 0 < next (terms k) := hmem.1
    have hpos' : ∀ x ∈ terms (k + 1), 0 < x := by
      intro x hx
      simp only [terms, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hpos x hx
      · exact hpos_next
    refine ⟨hpos', ?_⟩
    obtain ⟨q, hqge, hqp⟩ := Nat.exists_infinite_primes ((terms (k + 1)).sum + 2)
    have hq_pos : 0 < q := by omega
    have hq_not_mem : q ∉ terms (k + 1) := by
      intro hmemq
      have hle := List.le_sum_of_mem hmemq
      omega
    have hq_coprime :
        ∀ x ∈ (terms (k + 1)).drop
            ((terms (k + 1)).length - ((terms (k + 1)).length + 1) / 2),
          Nat.Coprime q x := by
      intro x hx
      have hx_mem : x ∈ terms (k + 1) := List.mem_of_mem_drop hx
      have hx_pos : 0 < x := hpos' x hx_mem
      have hx_le : x ≤ (terms (k + 1)).sum := List.le_sum_of_mem hx_mem
      have hndvd : ¬ q ∣ x := fun hd =>
        absurd (Nat.le_of_dvd hx_pos hd) (by omega)
      exact hqp.coprime_iff_not_dvd.mpr hndvd
    have hne :
        {m : ℕ | 0 < m ∧ m ∉ terms (k + 1) ∧
          ∀ x ∈ (terms (k + 1)).drop
              ((terms (k + 1)).length - ((terms (k + 1)).length + 1) / 2),
            Nat.Coprime m x}.Nonempty :=
      ⟨q, hq_pos, hq_not_mem, hq_coprime⟩
    exact Nat.sInf_mem hne

private lemma b_mem_window {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) (hm2n : m ≤ 2 * n) :
    b n ∈ (terms (m - 1)).drop ((terms (m - 1)).length - ((terms (m - 1)).length + 1) / 2) := by
  let k := m - 1
  have hlen : (terms k).length = k := terms_length k
  let d := (terms k).length - ((terms k).length + 1) / 2
  have hd_le : d ≤ n - 1 := by
    dsimp [d, k]
    rw [hlen]
    omega
  have hi_lt : n - 1 < (terms k).length := by
    dsimp [k]
    rw [hlen]
    omega
  have heq : b n = (terms k)[n - 1] := by
    rw [b_eq_getD k n hn (by omega)]
    simp [List.getD_eq_getElem?_getD, hi_lt]
  rw [heq]
  have hsub : n - 1 - d < ((terms k).drop d).length := by
    rw [List.length_drop]
    omega
  have hdrop : ((terms k).drop d)[n - 1 - d] = (terms k)[n - 1] := by
    rw [List.getElem_drop]
    congr 1
    omega
  rw [← hdrop]
  exact List.getElem_mem hsub

theorem main_proof : OMA.R_oeis_a354255_R1.H1 := by
  intro n m hn heven hnm hm2n
  have hm1 : 1 ≤ m := by omega
  have hbm : b m = next (terms (m - 1)) := by
    have := b_succ (m - 1)
    rwa [Nat.sub_add_cancel hm1] at this
  have hcop : Nat.Coprime (b m) (b n) := by
    rw [hbm]
    exact (next_mem_pos (m - 1)).2.2.2 (b n) (b_mem_window hn hnm hm2n)
  intro heven_m
  obtain ⟨u, hu⟩ := heven
  obtain ⟨v, hv⟩ := heven_m
  have hdvd1 : 2 ∣ b n := ⟨u, by omega⟩
  have hdvd2 : 2 ∣ b m := ⟨v, by omega⟩
  have hg : 2 ∣ Nat.gcd (b m) (b n) := Nat.dvd_gcd hdvd2 hdvd1
  rw [hcop.gcd_eq_one] at hg
  omega

end OMA.P_oeis_a354255_R1_H1

theorem OMA.solution : OMA.R_oeis_a354255_R1.H1 :=
  OMA.P_oeis_a354255_R1_H1.main_proof
