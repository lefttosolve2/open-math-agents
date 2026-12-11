import OMAStatements.S_oeis_a301977

namespace OMA.OeisA301977

open OMA.S_oeis_a301977

private def f (m j : Nat) : Nat := Nat.stirlingSecond m (2 * j + 1) % 2

private lemma f_lt (m j : Nat) : f m j < 2 := Nat.mod_lt _ (by omega)

private lemma st_even (m j : Nat) : Nat.stirlingSecond (m + 1) (2 * j + 1 + 1) % 2 = f m j := by
  rw [Nat.stirlingSecond_succ_succ, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, Nat.mul_assoc]
  unfold f; omega

private lemma f_vanish {m j : Nat} (h : m < 2 * j + 1) : f m j = 0 := by
  simp [f, Nat.stirlingSecond_eq_zero_of_lt h]

private lemma f_zero {m : Nat} (h : 0 < m) : f m 0 = 1 := by
  cases m with | zero => omega | succ n => simp [f, Nat.stirlingSecond_one_right]

private lemma f_rec (n j : Nat) : f (n + 2) (j + 1) = (f (n + 1) (j + 1) + f n j) % 2 := by
  have h := st_even n j
  unfold f at h ⊢
  rw [Nat.stirlingSecond_succ_succ, Nat.add_mul, Nat.one_mul, Nat.mul_assoc,
    show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
  omega

private lemma dbl (m : Nat) :
    (∀ j, f (2 * m) (2 * j) = f m j) ∧ (∀ j, f (2 * m) (2 * j + 1) = 0) ∧
    (∀ j, f (2 * m + 1) (2 * j) = f (m + 1) j) ∧ (∀ j, f (2 * m + 1) (2 * j + 1) = f m j) := by
  induction m with
  | zero =>
    refine ⟨fun j => by simp [f_vanish], fun j => f_vanish (by omega),
      fun j => ?_, fun j => by simp [f_vanish]⟩
    cases j with
    | zero => simp [f_zero]
    | succ i => simp [f_vanish (by omega : 1 < 2 * (i + 1) + 1), f_vanish (by omega : 1 < 2 * (2 * (i + 1)) + 1)]
  | succ m ih =>
    obtain ⟨d1, d2, d3, d4⟩ := ih
    have e1 : ∀ j, f (2 * (m + 1)) (2 * j) = f (m + 1) j := fun j => by
      cases j with
      | zero => simp [f_zero]
      | succ i =>
        have h1 := f_rec (2 * m) (2 * i + 1); have h3 := d3 (i + 1); have h2 := d2 i; have := f_lt (m + 1) (i + 1)
        rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega] at h3 ⊢
        rw [show 2 * (m + 1) = 2 * m + 2 by omega]; omega
    have e2 : ∀ j, f (2 * (m + 1)) (2 * j + 1) = 0 := fun j => by
      have h1 := f_rec (2 * m) (2 * j); have := d4 j; have := d1 j
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]; omega
    refine ⟨e1, e2, fun j => ?_, fun j => ?_⟩
    · cases j with
      | zero => simp [f_zero]
      | succ i =>
        have h1 := f_rec (2 * m + 1) (2 * i + 1); have h2 := e1 (i + 1); have := d4 i; have := f_rec m i
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, show 2 * (i + 1) = 2 * i + 1 + 1 by omega] at h2
        rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, show 2 * (i + 1) = 2 * i + 1 + 1 by omega,
          show m + 1 + 1 = m + 2 by omega]; omega
    · have h1 := f_rec (2 * m + 1) (2 * j); have h2 := e2 j; have := d3 j; have := f_lt (m + 1) j
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega] at h2
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega]; omega

private def s (m : Nat) : Nat := ∑ j ∈ Finset.range m, f m j

private lemma sum_dbl (g : Nat → Nat) (t : Nat) :
    ∑ j ∈ Finset.range (2 * t), g j = ∑ i ∈ Finset.range t, (g (2 * i) + g (2 * i + 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]; omega

private lemma s_even (t : Nat) : s (2 * t) = s t := by
  obtain ⟨d1, d2, -, -⟩ := dbl t; simp [s, sum_dbl, d1, d2]

private lemma s_odd (t : Nat) : s (2 * t + 1) = s t + s (t + 1) := by
  obtain ⟨-, -, d3, d4⟩ := dbl t
  simp [s, Finset.sum_range_succ, sum_dbl, Finset.sum_add_distrib, d3, d4]; omega

private lemma rhs (n : Nat) :
    (∑ k ∈ Finset.range n, Nat.stirlingSecond (n + 1) (k + 1) % 2) + 1 = s n + s (n + 1) := by
  have h0 : ∑ k ∈ Finset.range (2 * (n + 1)), Nat.stirlingSecond (n + 1) (k + 1) % 2
      = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond (n + 1) (k + 1) % 2 := by
    rw [show 2 * (n + 1) = (n + 1) + (n + 1) by omega, Finset.sum_range_add]
    have : ∑ x ∈ Finset.range (n + 1), Nat.stirlingSecond (n + 1) (n + 1 + x + 1) % 2 = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : n + 1 < n + 1 + x + 1)]
    omega
  rw [sum_dbl] at h0
  have h1 : ∑ i ∈ Finset.range (n + 1),
      (Nat.stirlingSecond (n + 1) (2 * i + 1) % 2 + Nat.stirlingSecond (n + 1) (2 * i + 1 + 1) % 2)
      = s (n + 1) + s n := by
    simp only [st_even, Finset.sum_add_distrib, Finset.sum_range_succ (fun i => f n i),
      f_vanish (by omega : n < 2 * n + 1)]
    rfl
  rw [h1, Finset.sum_range_succ, Nat.stirlingSecond_self] at h0
  omega

private lemma half_mem (n : Nat) : ∀ x ∈ subseqs n, x / 2 ∈ subseqs n := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro x hx; rw [subseqs] at hx ⊢
  by_cases h : n = 0
  · subst h; simp_all
  · rw [if_neg h] at hx ⊢
    simp only [appendDigit, Finset.mem_union, Finset.mem_image] at hx ⊢
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact .inl (ih (n / 2) (by omega) x hx)
    · exact .inl (by rwa [show (2 * y + n % 2) / 2 = y by omega])

private def N (b n : Nat) : Nat := ((subseqs n).filter (· % 2 = b)).card

private lemma card_split (n : Nat) : (subseqs n).card = N 0 n + N 1 n := by
  have h := Finset.card_filter_add_card_filter_not (s := subseqs n) (· % 2 = 0)
  have h2 : (subseqs n).filter (fun x => ¬x % 2 = 0) = (subseqs n).filter (· % 2 = 1) :=
    Finset.filter_congr fun x _ => by omega
  unfold N; rw [← h2]; omega

private lemma N_same {n : Nat} (hn : n ≠ 0) : N (n % 2) n = (subseqs (n / 2)).card := by
  unfold N; rw [subseqs, if_neg hn]
  have h : (appendDigit (subseqs (n / 2)) (n % 2)).filter (· % 2 = n % 2) =
      (subseqs (n / 2)).image (fun x => 2 * x + n % 2) := by
    ext x; simp only [Finset.mem_filter, appendDigit, Finset.mem_union, Finset.mem_image]
    exact ⟨by rintro ⟨hx | h, hp⟩; exact ⟨x / 2, half_mem _ x hx, by omega⟩; exact h,
           by rintro ⟨y, hy, rfl⟩; exact ⟨.inr ⟨y, hy, rfl⟩, by omega⟩⟩
  rw [h]; exact Finset.card_image_of_injective _ fun x y h => by omega

private lemma N_other {n c : Nat} (hn : n ≠ 0) (hc : c ≠ n % 2) : N c n = N c (n / 2) := by
  unfold N; rw [subseqs, if_neg hn]; congr 1
  ext x; simp only [Finset.mem_filter, appendDigit, Finset.mem_union, Finset.mem_image]
  exact ⟨by rintro ⟨hx | ⟨y, _, rfl⟩, hp⟩; exact ⟨hx, hp⟩; omega, fun ⟨hx, hp⟩ => ⟨.inl hx, hp⟩⟩

private lemma main_LR (n : Nat) : N 1 n = s n ∧ N 0 n = s (n + 1) := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [N, s, subseqs, f_zero]; rfl
  · obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
    · have ⟨a1, a0⟩ := ih m (by omega); have := card_split m
      have h0 := N_same (n := 2 * m) (by omega); have h1 := N_other (n := 2 * m) (c := 1) (by omega) (by omega)
      rw [show 2 * m % 2 = 0 by omega] at h0; rw [show 2 * m / 2 = m by omega] at h0 h1
      rw [s_even, s_odd]; omega
    · have ⟨a1, a0⟩ := ih m (by omega); have := card_split m
      have h1 := N_same (n := 2 * m + 1) (by omega); have h0 := N_other (n := 2 * m + 1) (c := 0) (by omega) (by omega)
      rw [show (2 * m + 1) % 2 = 1 by omega] at h1; rw [show (2 * m + 1) / 2 = m by omega] at h0 h1
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, s_even, s_odd]; omega

lemma card_eq (n : Nat) : (subseqs n).card = s n + s (n + 1) := by
  have := main_LR n; have := card_split n; omega

end OMA.OeisA301977

theorem OMA.solution : type_of% @OMA.S_oeis_a301977.main := by
  intro n _; have := OMA.OeisA301977.card_eq n; have := OMA.OeisA301977.rhs n; omega
