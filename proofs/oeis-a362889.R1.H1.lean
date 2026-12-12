import OMAReductions.R_oeis_a362889_R1

open OMA.S_oeis_a362889

private lemma belowSum {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with h | h
    · omega
    · exact (ih h).trans (Nat.le_add_left _ _)


private lemma positiveBase (x : ℕ) : 0 < base x := by
  unfold base
  split
  · obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (gpf x + 1)
    have h : {p : ℕ | p.Prime ∧ gpf x < p}.Nonempty := ⟨p,hq,hp⟩
    exact (Nat.sInf_mem h).1.pos
  · unfold missingProd
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos

private lemma fresh (l : List ℕ) : 0 < next l ∧ next l ∉ l := by
  let b := base (l.getD 1 0 * l.getD 0 0)
  have hb : 1 ≤ b := positiveBase _
  have gt : l.sum < b * (l.sum + 1) := by
    have hx := Nat.mul_le_mul_right (l.sum+1) hb
    rw [one_mul] at hx
    omega
  have h : {m : ℕ | 0 < m ∧ m ∉ l ∧ b ∣ m}.Nonempty :=
    ⟨b * (l.sum+1), by omega, fun hx => (not_lt.mpr (belowSum hx)) gt, dvd_mul_right _ _⟩
  exact ⟨(Nat.sInf_mem h).1, (Nat.sInf_mem h).2.1⟩

private lemma len (k : ℕ) : (terms k).reverse.length = k + 2 := by
  rw [List.length_reverse]
  induction k with
  | zero => rfl
  | succ k ih => rw [terms, List.length_cons, ih]

private lemma positive (k x : ℕ) (h : x ∈ terms k) : 0 < x := by
  induction k with
  | zero => simp [terms] at h; omega
  | succ k ih =>
    rw [terms] at h
    rcases List.mem_cons.mp h with rfl | ht
    · exact (fresh _).1
    · exact ih ht

theorem OMA.solution : OMA.R_oeis_a362889_R1.H1 := by
  intro n hn
  change 1 ≤ a n
  unfold a
  have hi : n-1 < (terms n).reverse.length := by rw [len]; omega
  rw [List.getD_eq_getElem _ _ hi]
  exact positive n _ (List.mem_reverse.mp (List.getElem_mem hi))
