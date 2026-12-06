import OMAReductions.R_oeis_a097977_R1

private lemma prod_ne_zero_of_prime {l : List ℕ} (hl : ∀ q ∈ l, q.Prime) : l.prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    simp only [List.prod_cons]
    exact mul_ne_zero (hl q (by simp)).ne_zero (ih fun r hr => hl r (by simp [hr]))

private lemma dvd_list_prod_iff {q : ℕ} (hq : q.Prime) {l : List ℕ} (hl : ∀ r ∈ l, r.Prime) :
    q ∣ l.prod ↔ q ∈ l := by
  induction l with
  | nil =>
    simp only [List.prod_nil, List.not_mem_nil, iff_false]
    exact hq.not_dvd_one
  | cons r rs ih =>
    simp only [List.prod_cons, List.mem_cons]
    rw [hq.dvd_mul, ih (fun s hs => hl s (by simp [hs]))]
    constructor
    · rintro (h | h)
      · left
        have hr := hl r (by simp)
        exact (hr.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one
      · right; exact h
    · rintro (rfl | h)
      · left; exact dvd_refl q
      · right; exact h

private lemma squarefree_list_prod {l : List ℕ} (hnd : l.Nodup) (hl : ∀ q ∈ l, q.Prime) :
    Squarefree l.prod := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    rw [List.nodup_cons] at hnd
    have hq : q.Prime := hl q (by simp)
    have hqs : ∀ r ∈ qs, r.Prime := fun r hr => hl r (by simp [hr])
    have hcop : Nat.Coprime q qs.prod := by
      rw [hq.coprime_iff_not_dvd, dvd_list_prod_iff hq hqs]
      exact hnd.1
    rw [List.prod_cons, Nat.squarefree_mul_iff]
    exact ⟨hcop, hq.squarefree, ih hnd.2 hqs⟩

private lemma primeFactors_card_list_prod {l : List ℕ} (hnd : l.Nodup) (hl : ∀ q ∈ l, q.Prime) :
    l.prod.primeFactors.card = l.length := by
  have hne : l.prod ≠ 0 := prod_ne_zero_of_prime hl
  have hset : l.prod.primeFactors = l.toFinset := by
    ext q
    simp only [Nat.mem_primeFactors, List.mem_toFinset]
    constructor
    · rintro ⟨hq, hdvd, _⟩
      exact (dvd_list_prod_iff hq hl).mp hdvd
    · intro hmem
      have hq : q.Prime := hl q hmem
      exact ⟨hq, (dvd_list_prod_iff hq hl).mpr hmem, hne⟩
  rw [hset, List.toFinset_card_of_nodup hnd]

private lemma witness_of_factors {p n : ℕ} {l : List ℕ}
    (hp : p.Prime) (heq : p + n = l.prod) (hlen : l.length = n)
    (hnd : l.Nodup) (hl : ∀ q ∈ l, q.Prime) :
    ∃ p' : ℕ, p'.Prime ∧ Squarefree (p' + n) ∧ (p' + n).primeFactors.card = n :=
  ⟨p, hp, heq ▸ squarefree_list_prod hnd hl, heq ▸ hlen ▸ primeFactors_card_list_prod hnd hl⟩

theorem OMA.solution : OMA.R_oeis_a097977_R1.H1 := by
  intro n h1 h6
  interval_cases n
  · exact witness_of_factors (p := 2) (l := [3])
      (by norm_num) (by norm_num) (by simp) (by decide)
      (by intro q hq; simp at hq; subst hq; norm_num)
  · exact witness_of_factors (p := 13) (l := [3, 5])
      (by norm_num) (by norm_num) (by simp) (by decide)
      (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num)
  · exact witness_of_factors (p := 67) (l := [2, 5, 7])
      (by norm_num) (by norm_num) (by simp) (by decide)
      (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> norm_num)
  · exact witness_of_factors (p := 1151) (l := [3, 5, 7, 11])
      (by norm_num) (by norm_num) (by simp) (by decide)
      (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)
  · exact witness_of_factors (p := 9277) (l := [2, 3, 7, 13, 17])
      (by norm_num) (by norm_num) (by simp) (by decide)
      (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)
  · exact witness_of_factors (p := 1616609) (l := [5, 7, 11, 13, 17, 19])
      (by norm_num) (by norm_num) (by simp) (by decide)
      (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
