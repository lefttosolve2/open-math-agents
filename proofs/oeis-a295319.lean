import OMAStatements.S_oeis_a295319

open Finset OMA.S_oeis_a295319

namespace A295319Proof

private def wrap (d : ℕ) (w : List ℕ) : List ℕ := d :: (w ++ [d])

private def words : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | 1 => (range 10).image ([·])
  | n + 2 => ((range 10) ×ˢ words n).image fun p => wrap p.1 p.2

private def proper (n : ℕ) : Finset (List ℕ) :=
  ((Icc 1 9) ×ˢ words n).image fun p => wrap p.1 p.2

private lemma wrap_inj : Function.Injective fun p : ℕ × List ℕ => wrap p.1 p.2 := by
  rintro ⟨a, u⟩ ⟨b, v⟩ h
  simp only [wrap, List.cons.injEq] at h
  obtain ⟨rfl, h⟩ := h
  exact Prod.ext rfl (List.append_cancel_right h)

private lemma split_pal {n : ℕ} {w : List ℕ} (hl : w.length = n + 2) (hp : w.reverse = w) :
    ∃ d v, v.length = n ∧ w = wrap d v := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < w.length)
  rcases List.eq_nil_or_concat' t with rfl | ⟨v, b, rfl⟩
  · simp at hl
  have hba : b = a := by
    simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append, List.cons_append, List.cons.injEq] at hp
    exact hp.1
  subst b; exact ⟨a, v, by simpa using hl, rfl⟩

private lemma mem_words (n : ℕ) (w : List ℕ) :
    w ∈ words n ↔ w.length = n ∧ (∀ d ∈ w, d < 10) ∧ w.reverse = w := by
  induction n using Nat.twoStepInduction generalizing w with
  | zero => cases w <;> simp [words]
  | one =>
    constructor
    · rintro h; obtain ⟨d, hd, rfl⟩ := mem_image.1 h; simp [mem_range.1 hd]
    · rintro ⟨hl, hd, -⟩; obtain ⟨d, rfl⟩ := List.length_eq_one_iff.1 hl
      exact mem_image.2 ⟨d, mem_range.2 (hd d (by simp)), rfl⟩
  | more n ih _ =>
    constructor
    · intro h
      obtain ⟨⟨d, v⟩, hp, rfl⟩ := mem_image.1 h
      obtain ⟨hd, hv⟩ := mem_product.1 hp
      obtain ⟨hl, hv, hpal⟩ := (ih v).1 hv
      refine ⟨by simp [wrap, hl], fun x hx => ?_, by simp [wrap, List.reverse_cons, List.reverse_append, List.cons_append, hpal]⟩
      simp only [wrap, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl <;> [exact mem_range.1 hd; exact hv x hx; exact mem_range.1 hd]
    · rintro ⟨hl, hd, hp⟩
      obtain ⟨d, v, hv, rfl⟩ := split_pal hl hp
      refine mem_image.2 ⟨(d, v), mem_product.2 ⟨mem_range.2 (hd d (by simp [wrap])),
        (ih v).2 ⟨hv, fun x hx => hd x (by simp [wrap, hx]),
          by simpa [wrap, List.reverse_cons, List.reverse_append, List.cons_append] using hp⟩⟩, rfl⟩

private lemma digits_wrap {n d : ℕ} {w : List ℕ} (hd : d ∈ Icc 1 9) (hw : w ∈ words n) :
    Nat.digits 10 (Nat.ofDigits 10 (wrap d w)) = wrap d w := by
  have hd' := mem_Icc.1 hd; have hw' := (mem_words n w).1 hw
  refine Nat.digits_ofDigits 10 (by decide) _ (fun x hx => ?_) fun _ => by simp [wrap, List.getLast_cons]; omega
  simp only [wrap, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | hx | rfl <;> [omega; exact hw'.2.1 x hx; omega]

private lemma sum_wraps (D : Finset ℕ) (n : ℕ) :
    ∑ w ∈ (D ×ˢ words n).image (fun p => wrap p.1 p.2), Nat.ofDigits 10 w =
      (∑ d ∈ D, d) * (words n).card * (10 ^ (n + 1) + 1) +
        D.card * 10 * ∑ w ∈ words n, Nat.ofDigits 10 w := by
  rw [sum_image wrap_inj.injOn, Finset.sum_product]
  have h1 : ∀ d ∈ D, ∀ w ∈ words n, Nat.ofDigits 10 (wrap d w) = d * (10 ^ (n + 1) + 1) + 10 * Nat.ofDigits 10 w := fun d _ w hw => by
    have hl := ((mem_words n w).1 hw).1
    simp only [wrap, Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_nil, hl, pow_succ]; ring
  rw [sum_congr rfl fun d hd => sum_congr rfl (h1 d hd)]
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← sum_mul]; ring

private lemma words_card (n : ℕ) : (words n).card = 10 ^ ((n + 1) / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [words]
  | one => decide
  | more n ih _ =>
    rw [words, card_image_of_injOn wrap_inj.injOn, card_product, card_range, ih,
      show (n + 2 + 1) / 2 = (n + 1) / 2 + 1 by omega, pow_succ]; ring

private lemma words_sum (n : ℕ) :
    2 * ∑ w ∈ words n, Nat.ofDigits 10 w + (words n).card = (words n).card * 10 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [words, Nat.ofDigits]
  | one => decide
  | more n ih _ =>
    rw [words, card_image_of_injOn wrap_inj.injOn, card_product, sum_wraps,
      show ∑ d ∈ range 10, d = 45 by decide, card_range]
    simp only [pow_succ]; nlinarith

private lemma a_formula (n : ℕ) : a (n + 2) = 495 * 10 ^ (n + (n + 1) / 2) := by
  have hset : (Ico (10 ^ (n + 1)) (10 ^ (n + 2))).filter IsPal = (proper n).image (Nat.ofDigits 10) := by
    ext m; constructor
    · intro hm
      obtain ⟨hm, hpal⟩ := mem_filter.1 hm; obtain ⟨hlo, hhi⟩ := mem_Ico.1 hm
      change (Nat.digits 10 m).reverse = Nat.digits 10 m at hpal
      have hlen : (Nat.digits 10 m).length = n + 2 := by
        have := (Nat.digits_length_le_iff (by decide : 1 < 10) m).2 hhi
        have := (Nat.lt_digits_length_iff (by decide : 1 < 10) m).2 hlo; omega
      obtain ⟨d, w, hwl, heq⟩ := split_pal hlen hpal
      have hd : d < 10 := Nat.digits_lt_base (by decide) (by rw [heq]; simp [wrap])
      have h10 : 0 < 10 ^ (n + 1) := by positivity
      have hdn : d ≠ 0 := by simpa [heq, wrap, List.getLast_cons] using Nat.getLast_digit_ne_zero 10 (show m ≠ 0 by omega)
      have hw : w ∈ words n := (mem_words n w).2 ⟨hwl,
        fun x hx => Nat.digits_lt_base (by decide) (by rw [heq]; simp [wrap, hx]),
        by rw [heq] at hpal; simpa [wrap, List.reverse_cons, List.reverse_append, List.cons_append] using hpal⟩
      exact mem_image.2 ⟨wrap d w, mem_image.2 ⟨(d, w), mem_product.2 ⟨mem_Icc.2 (by omega), hw⟩, rfl⟩,
        by rw [← heq, Nat.ofDigits_digits]⟩
    · intro hm
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hm
      obtain ⟨⟨d, w⟩, hp, rfl⟩ := mem_image.1 hu
      obtain ⟨hd, hw⟩ := mem_product.1 hp
      dsimp only [Prod.fst, Prod.snd]
      have hw' := (mem_words n w).1 hw
      have hdg := digits_wrap hd hw
      have hlen : (Nat.digits 10 (Nat.ofDigits 10 (wrap d w))).length = n + 2 := by rw [hdg]; simp [wrap, hw'.1]
      refine mem_filter.2 ⟨mem_Ico.2 ⟨(Nat.lt_digits_length_iff (by decide : 1 < 10) _).1 (by omega),
        (Nat.digits_length_le_iff (by decide : 1 < 10) _).1 (by omega)⟩, ?_⟩
      show (Nat.digits 10 (Nat.ofDigits 10 (wrap d w))).reverse = _
      rw [hdg]; simp [wrap, List.reverse_cons, List.reverse_append, List.cons_append, hw'.2.2]
  have hinj : Set.InjOn (Nat.ofDigits 10) (proper n) := fun u hu v hv he => by
    obtain ⟨⟨d, w⟩, hp, rfl⟩ := mem_image.1 hu; obtain ⟨hd, hw⟩ := mem_product.1 hp
    obtain ⟨⟨e, z⟩, hq, rfl⟩ := mem_image.1 hv; obtain ⟨he', hz⟩ := mem_product.1 hq
    simpa only [digits_wrap hd hw, digits_wrap he' hz] using congrArg (Nat.digits 10) he
  change ∑ m ∈ (Ico (10 ^ (n + 1)) (10 ^ (n + 2))).filter IsPal, m = _
  rw [hset, sum_image hinj, proper, sum_wraps, show ∑ d ∈ Icc 1 9, d = 45 by decide,
    show (Icc 1 9).card = 9 by decide, pow_add 10 n ((n + 1) / 2), pow_succ, ← words_card]
  nlinarith [words_sum n]

end A295319Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a295319.main := by
  ext x; constructor
  · rintro ⟨n, hn, hx⟩
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
    exact ⟨t + (t + 1) / 2, by omega, (A295319Proof.a_formula t ▸ hx).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨2 * k / 3 + 2, by omega, by rw [A295319Proof.a_formula]; congr 2; omega⟩
