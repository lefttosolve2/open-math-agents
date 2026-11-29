import OMAStatements.S_oeis_a256414

namespace OMA.S_oeis_a256414

private noncomputable def b : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | k + 3 => next (terms k)

private lemma terms_length (k : ℕ) : (terms k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma reverse_get (k i : ℕ) (hi : i < k + 3) :
    (terms k).reverse[i]'(by simpa [terms_length] using hi) = b i := by
  induction k with
  | zero =>
    interval_cases i <;> rfl
  | succ k ih =>
    simp only [terms, List.reverse_cons]
    by_cases h : i < k + 3
    · rw [List.getElem_append_left (by simpa [terms_length] using h)]
      exact ih h
    · have e : i = k + 3 := by omega
      subst i
      rw [List.getElem_append_right (by simp [terms_length])]
      simp [terms_length, b]

private lemma mem_terms (k x : ℕ) :
    x ∈ terms k ↔ ∃ i < k + 3, b i = x := by
  rw [← List.mem_reverse, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have h : i < k + 3 := by simpa [terms_length] using hi
    exact ⟨i, h, (reverse_get k i h).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simpa [terms_length] using hi, reverse_get k i hi⟩

private lemma terms_get_one (k : ℕ) : (terms k).getD 1 0 = b (k + 1) := by
  rcases k with _ | _ | k <;> rfl

private lemma gcd_gt {r x y : ℕ} (hr : 1 < r) (hx : 0 < x)
    (hrx : r ∣ x) (hry : r ∣ y) : 1 < Nat.gcd x y :=
  hr.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd hrx hry))

private lemma next_spec (l : List ℕ) (h : 1 < l.getD 1 0) :
    0 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (l.getD 1 0) := by
  let m := (l.sum + 1) * l.getD 1 0
  have hm : l.sum < m := by
    dsimp [m]
    calc
      l.sum < l.sum + 1 := by omega
      _ = (l.sum + 1) * 1 := by simp
      _ ≤ (l.sum + 1) * l.getD 1 0 := Nat.mul_le_mul_left _ (by omega)
  change sInf {x : ℕ | 0 < x ∧ x ∉ l ∧ 1 < Nat.gcd x (l.getD 1 0)} ∈
    {x : ℕ | 0 < x ∧ x ∉ l ∧ 1 < Nat.gcd x (l.getD 1 0)}
  apply Nat.sInf_mem
  exact ⟨m, by omega, fun hm' => (not_le_of_gt hm) (List.le_sum_of_mem hm'),
    gcd_gt h (by omega) (by dsimp [m]; exact dvd_mul_left _ _) (dvd_refl _)⟩

private lemma b_spec (n : ℕ) (hn : 3 ≤ n) :
    1 < b n ∧ (∀ i < n, b i ≠ b n) ∧ 1 < Nat.gcd (b n) (b (n - 2)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have hprev : 1 < b (k + 1) := by
      by_cases hk : 3 ≤ k + 1
      · exact (ih (k + 1) (by omega) hk).1
      · have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> decide
    obtain ⟨hpos, hfresh, hg⟩ := next_spec (terms k) (by rwa [terms_get_one])
    change 1 < next (terms k) ∧ _ ∧ _
    refine ⟨?_, ?_, ?_⟩
    · have hd := Nat.gcd_dvd_left (next (terms k)) ((terms k).getD 1 0)
      exact hg.trans_le (Nat.le_of_dvd hpos hd)
    · intro i hi he
      exact hfresh ((mem_terms _ _).2 ⟨i, hi, he⟩)
    · simpa only [b, terms_get_one, show k + 3 - 2 = k + 1 by omega] using hg

private lemma b_min {n x : ℕ} (hn : 3 ≤ n) (hx : 0 < x)
    (hf : ∀ i < n, b i ≠ x) (hg : 1 < Nat.gcd x (b (n - 2))) : b n ≤ x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  apply Nat.sInf_le
  refine ⟨hx, ?_, ?_⟩
  · rw [mem_terms]
    rintro ⟨i, hi, he⟩
    exact hf i hi he
  · simpa only [terms_get_one, show k + 3 - 2 = k + 1 by omega] using hg

private lemma prime_common {x y : ℕ} (h : 1 < Nat.gcd x y) :
    ∃ r, r.Prime ∧ r ∣ x ∧ r ∣ y := by
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  exact ⟨r, hr, hd.trans (Nat.gcd_dvd_left _ _), hd.trans (Nat.gcd_dvd_right _ _)⟩

private lemma first_ge {p n : ℕ} (hp : 3 < p) (hd : p ∣ b n) : 3 ≤ n := by
  by_contra! h
  have hb : 0 < b n ∧ b n ≤ 3 := by interval_cases n <;> decide
  exact (not_le_of_gt hp) ((Nat.le_of_dvd hb.1 hd).trans hb.2)

-- The first multiple of p is p times a prime factor of the triggering term.
private lemma first_shape {p n : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hd : p ∣ b n) (hf : ∀ i < n, ¬ p ∣ b i) :
    ∃ r, r.Prime ∧ r ∣ b (n - 2) ∧ b n = p * r := by
  have hn := first_ge hp3 hd
  obtain ⟨hb, _, hg⟩ := b_spec n hn
  obtain ⟨r, hr, hrb, hrt⟩ := prime_common hg
  have hne : r ≠ p := by
    rintro rfl
    exact hf (n - 2) (by omega) hrt
  have hmul : p * r ∣ b n := hp.dvd_mul_of_dvd_ne hne.symm hr hd hrb
  have hpos := Nat.mul_pos hp.pos hr.pos
  have hle := b_min hn hpos
    (fun i hi he => hf i hi (he ▸ dvd_mul_right p r))
    (gcd_gt hr.one_lt hpos (dvd_mul_left r p) hrt)
  exact ⟨r, hr, hrt, le_antisymm hle (Nat.le_of_dvd (by omega) hmul)⟩

-- Two steps later, every smaller candidate shares the old factor and was used already.
private lemma first_prime {p n : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hd : p ∣ b n) (hf : ∀ i < n, ¬ p ∣ b i) : b (n + 2) = p := by
  have hn := first_ge hp3 hd
  obtain ⟨r, hr, hrt, he⟩ := first_shape hp hp3 hd hf
  have hnp : b n ≠ p := by
    rw [he]
    intro h
    have := Nat.mul_le_mul_left p hr.two_le
    rw [show p * 2 = p + p by omega, h] at this
    have := hp.pos
    omega
  have hprev : b (n + 1) ≠ p := by
    intro h
    obtain ⟨s, hs, hsp, hst⟩ := prime_common (b_spec (n + 1) (by omega)).2.2
    rw [h] at hsp
    have e := (Nat.dvd_prime_two_le hp hs.two_le).mp hsp
    subst s
    exact hf (n + 1 - 2) (by omega) hst
  have hle : b (n + 2) ≤ p := by
    apply b_min (by omega) hp.pos
    · intro i hi h
      rcases (show i < n ∨ i = n ∨ i = n + 1 by omega) with hi' | rfl | rfl
      · exact hf i hi' (h ▸ dvd_refl p)
      · exact hnp h
      · exact hprev h
    · rw [show n + 2 - 2 = n by omega]
      exact gcd_gt hp.one_lt hp.pos (dvd_refl _) hd
  by_contra hneq
  have hlt : b (n + 2) < p := lt_of_le_of_ne hle hneq
  obtain ⟨hx, hxFresh, hg⟩ := b_spec (n + 2) (by omega)
  rw [show n + 2 - 2 = n by omega, he] at hg
  obtain ⟨s, hs, hsx, hspr⟩ := prime_common hg
  rcases hs.dvd_mul.mp hspr with hsp | hsr
  · have e := (Nat.dvd_prime_two_le hp hs.two_le).mp hsp
    subst s
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (by omega) hsx)
  · have e := (Nat.dvd_prime_two_le hr hs.two_le).mp hsr
    subst s
    have hle' := b_min hn (by omega : 0 < b (n + 2))
      (fun i hi => hxFresh i (by omega)) (gcd_gt hr.one_lt (by omega) hsx hrt)
    rw [he] at hle'
    exact (not_le_of_gt hlt) ((Nat.le_of_dvd (Nat.mul_pos hp.pos hr.pos)
      (dvd_mul_right p r)).trans hle')

private lemma first_before {q p n : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hp3 : 3 < p) (hqp : q < p) (hd : p ∣ b n) (hf : ∀ i < n, ¬ p ∣ b i) :
    ∃ i < n, q ∣ b i := by
  have hn := first_ge hp3 hd
  obtain ⟨r, hr, hrt, he⟩ := first_shape hp hp3 hd hf
  by_contra h
  have hpos := Nat.mul_pos hq.pos hr.pos
  have hle := b_min hn hpos
    (fun i hi e => h ⟨i, hi, e ▸ dvd_mul_right q r⟩)
    (gcd_gt hr.one_lt hpos (dvd_mul_left r q) hrt)
  rw [he] at hle
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hqp hr.pos)) hle

private lemma b_injective : Function.Injective b := by
  suffices h : ∀ i j, i < j → b i ≠ b j by
    intro i j e
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim (h i j hij e)
    · exact hij
    · exact False.elim (h j i hij e.symm)
  intro i j hij
  by_cases hj : 3 ≤ j
  · exact (b_spec j hj).2.1 i hij
  · interval_cases j <;> interval_cases i <;> decide

private lemma b_initial_order {i j : ℕ} (hi : b i < b j) (hle : b i ≤ 3) : i < j := by
  have hi3 : i < 3 := by
    by_contra! h
    have he : b i = b 1 ∨ b i = b 2 := by
      have := (b_spec i h).1
      change b i = 2 ∨ b i = 3
      omega
    rcases he with he | he
    · have := b_injective he
      omega
    · have := b_injective he
      omega
  by_contra! h
  interval_cases i <;> interval_cases j <;> simp [b] at hi

private lemma b_order {i j : ℕ} (hi : (b i).Prime) (hj : (b j).Prime)
    (hij : b i < b j) : i < j := by
  by_cases h : b i ≤ 3
  · exact b_initial_order hij h
  have hi3 : 3 < b i := by omega
  have hj3 : 3 < b j := by omega
  have ei : ∃ k, b i ∣ b k := ⟨i, dvd_refl _⟩
  have ej : ∃ k, b j ∣ b k := ⟨j, dvd_refl _⟩
  have hfi : ∀ k < Nat.find ei, ¬ b i ∣ b k := fun _ => Nat.find_min ei
  have hfj : ∀ k < Nat.find ej, ¬ b j ∣ b k := fun _ => Nat.find_min ej
  have ei' := b_injective (first_prime hi hi3 (Nat.find_spec ei) hfi)
  have ej' := b_injective (first_prime hj hj3 (Nat.find_spec ej) hfj)
  obtain ⟨k, hk, hd⟩ := first_before hi hj hj3 hij (Nat.find_spec ej) hfj
  have hl := Nat.find_min' ei hd
  omega

private lemma A_eq (n : ℕ) : A121217 n = b (n - 1) := by
  unfold A121217
  rw [List.getD_eq_getElem _ _ (by simp [terms_length])]
  exact reverse_get _ _ (by omega)

end OMA.S_oeis_a256414

theorem OMA.solution : type_of% @OMA.S_oeis_a256414.main := by
  open OMA.S_oeis_a256414 in
  intro i j hi hj hpi hpj hlt
  rw [A_eq] at hpi hpj
  rw [A_eq, A_eq] at hlt
  have := b_order hpi hpj hlt
  omega
