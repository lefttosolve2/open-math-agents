import OMAReductions.R_oeis_a354255_R1

-- Step oeis-a354255.R1.H1: hypothesis H1 of reduction oeis-a354255.R1
-- Credit: @Asynonymous
-- H1 := ∀ n m : ℕ, 1 ≤ n → Even (OMA.S_oeis_a354255.b n) → n < m → m ≤ 2 * n → ¬ Even (OMA.S_oeis_a354255.b m)

namespace OMA.R_oeis_a354255_R1

open OMA.S_oeis_a354255

lemma terms_length (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma terms_succ (k : ℕ) : terms (k + 1) = terms k ++ [next (terms k)] := rfl

lemma terms_prefix_of_le {a b : ℕ} (h : a ≤ b) : terms a <+: terms b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih =>
      have h1 : terms (a + (d + 1)) = terms (a + d) ++ [next (terms (a + d))] := by
        rw [show a + (d + 1) = a + d + 1 by omega, terms_succ]
      rw [h1]
      exact ih.trans (List.prefix_append _ _)

lemma next_mem_of_pos {L : List ℕ} (hpos : ∀ x ∈ L, 0 < x) :
    next L ∈ {m : ℕ | 0 < m ∧ m ∉ L ∧
      ∀ x ∈ L.drop (L.length - (L.length + 1) / 2), Nat.Coprime m x} := by
  unfold next
  apply Nat.sInf_mem
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (L.foldr max 0 + 1)
  refine ⟨p, hp_prime.pos, ?_, ?_⟩
  · intro hpL
    have hle : p ≤ L.foldr max 0 := List.le_max_of_le hpL (le_refl p)
    omega
  · intro x hx
    have hxL : x ∈ L := List.mem_of_mem_drop hx
    have hxmax : x ≤ L.foldr max 0 := List.le_max_of_le hxL (le_refl x)
    exact Nat.coprime_of_lt_prime (ne_of_gt (hpos x hxL)) (by omega) hp_prime

lemma terms_pos (k : ℕ) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
      intro x hx
      rw [terms_succ] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih x hx
      · rw [List.mem_singleton] at hx
        subst x
        exact (next_mem_of_pos ih).1

lemma b_succ (k : ℕ) : b (k + 1) = next (terms k) := by
  unfold b
  rw [terms_succ, Nat.add_sub_cancel]
  rw [List.getD_append_right _ _ _ _ (by rw [terms_length])]
  rw [terms_length]
  simp

lemma h1_proof : OMA.R_oeis_a354255_R1.H1 := by
  intro n m hn heven hnm hmn
  have hm2 : 2 ≤ m := by omega
  have hm1pos : 1 ≤ m := by omega
  let d := (m - 1) - ((m - 1) + 1) / 2
  have hd_le : d ≤ n - 1 := by
    dsimp [d]
    omega
  have hn1_lt : n - 1 < (terms (m - 1)).length := by
    rw [terms_length]
    omega
  have hpref : terms n <+: terms (m - 1) := terms_prefix_of_le (by omega)
  have hbn_get : b n = (terms (m - 1))[n - 1]'hn1_lt := by
    have hbn : b n = (terms n)[n - 1]'(by rw [terms_length]; omega) := by
      unfold b
      exact List.getD_eq_getElem _ _ (by rw [terms_length]; omega)
    rw [hbn]
    exact hpref.getElem (by rw [terms_length]; omega)
  have hdrop_len : n - 1 - d < (List.drop d (terms (m - 1))).length := by
    rw [List.length_drop, terms_length]
    omega
  have hget : (List.drop d (terms (m - 1)))[n - 1 - d]'hdrop_len =
      (terms (m - 1))[n - 1]'hn1_lt := by
    rw [List.getElem_drop]
    congr 1
    omega
  have hmem : b n ∈ List.drop d (terms (m - 1)) := by
    rw [hbn_get, ← hget]
    exact List.getElem_mem hdrop_len
  have hmem' : b n ∈ List.drop ((terms (m - 1)).length -
      ((terms (m - 1)).length + 1) / 2) (terms (m - 1)) := by
    simpa [d, terms_length] using hmem
  have hcop : Nat.Coprime (b m) (b n) := by
    have hnext : Nat.Coprime (next (terms (m - 1))) (b n) :=
      (next_mem_of_pos (terms_pos (m - 1))).2.2 (b n) hmem'
    have hbm : b m = next (terms (m - 1)) := by
      simpa [Nat.sub_add_cancel hm1pos] using b_succ (m - 1)
    simpa [hbm] using hnext
  intro hmeven
  exact (Nat.not_coprime_of_dvd_of_dvd (by norm_num : 1 < 2)
    (even_iff_two_dvd.mp hmeven) (even_iff_two_dvd.mp heven)) hcop

end OMA.R_oeis_a354255_R1

theorem OMA.solution : OMA.R_oeis_a354255_R1.H1 := OMA.R_oeis_a354255_R1.h1_proof
