import OMAStatements.S_mo_350802

namespace OMA.KKL

open Finset BigOperators

variable {N : ℕ}

def chi (S x : Finset (Fin N)) : ℝ := (-1 : ℝ) ^ (S ∩ x).card

lemma card_add_card_eq (A B : Finset (Fin N)) :
    A.card + B.card = (symmDiff A B).card + 2 * (A ∩ B).card := by
  rw [symmDiff_eq_sup_sdiff_inf]
  have h1 : (A ∩ B) ⊆ (A ∪ B) := fun x hx => mem_union_left _ (mem_inter.1 hx).1
  have := card_sdiff_of_subset h1
  have h2 := card_union_add_card_inter A B
  have h3 := card_le_card h1
  change A.card + B.card = ((A ∪ B) \ (A ∩ B)).card + 2 * (A ∩ B).card
  omega

lemma chi_symm (S x : Finset (Fin N)) : chi S x = chi x S := by
  unfold chi; rw [inter_comm]

lemma chi_mul (S U x : Finset (Fin N)) : chi S x * chi U x = chi (symmDiff S U) x := by
  unfold chi
  rw [← pow_add, card_add_card_eq (S ∩ x) (U ∩ x), pow_add, pow_mul]
  have : symmDiff (S ∩ x) (U ∩ x) = symmDiff S U ∩ x := by
    exact (inf_symmDiff_distrib_right S U x).symm
  rw [this]; norm_num

lemma chi_sq (S x : Finset (Fin N)) : chi S x * chi S x = 1 := by
  rw [chi_mul]; simp [chi]

lemma chi_flip (S x : Finset (Fin N)) (i : Fin N) (hi : i ∈ S) :
    chi S (symmDiff x {i}) = - chi S x := by
  have := chi_mul x {i} S
  rw [chi_symm, chi_symm S x, ← this, chi_symm]
  simp [chi, hi]

lemma chi_flip_of_not_mem (S x : Finset (Fin N)) (i : Fin N) (hi : i ∉ S) :
    chi S (symmDiff x {i}) = chi S x := by
  have := chi_mul x {i} S
  rw [chi_symm, chi_symm S x, ← this, chi_symm]
  simp [chi, hi]

lemma sum_flip (F : Finset (Fin N) → ℝ) (i : Fin N) :
    ∑ x, F (symmDiff x {i}) = ∑ x, F x := by
  apply Fintype.sum_equiv (Equiv.mk (fun x => symmDiff x {i}) (fun x => symmDiff x {i})
    (fun x => by simp [symmDiff_symmDiff_cancel_right]) (fun x => by simp [symmDiff_symmDiff_cancel_right]))
  intro x; rfl

lemma sum_chi (S : Finset (Fin N)) :
    ∑ x, chi S x = if S = ∅ then (2:ℝ) ^ N else 0 := by
  split_ifs with h
  · subst h; simp [chi, Fintype.card_finset]
  · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 h
    have := sum_flip (chi S) i
    simp only [chi_flip S _ i hi, sum_neg_distrib] at this
    linarith

noncomputable def fhat (f : Finset (Fin N) → ℝ) (S : Finset (Fin N)) : ℝ :=
  (∑ x, f x * chi S x) / 2 ^ N

lemma sum_chi_chi (x y : Finset (Fin N)) :
    ∑ S, chi S y * chi S x = if y = x then (2:ℝ) ^ N else 0 := by
  have : ∀ S, chi S y * chi S x = chi (symmDiff y x) S := by
    intro S; rw [chi_symm S y, chi_symm S x, chi_mul]
  simp only [this, sum_chi]
  congr 1
  simp

lemma inversion (f : Finset (Fin N) → ℝ) (x : Finset (Fin N)) :
    ∑ S, fhat f S * chi S x = f x := by
  unfold fhat
  have hM : (2:ℝ) ^ N ≠ 0 := by positivity
  simp_rw [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum, sum_chi_chi]
  simp [hM]

lemma sum_mul_chi (f : Finset (Fin N) → ℝ) (S : Finset (Fin N)) :
    ∑ x, f x * chi S x = 2 ^ N * fhat f S := by
  unfold fhat; field_simp

lemma parseval (f g : Finset (Fin N) → ℝ) :
    ∑ x, f x * g x = 2 ^ N * ∑ S, fhat f S * fhat g S := by
  calc ∑ x, f x * g x = ∑ x, f x * ∑ S, fhat g S * chi S x := by
        simp_rw [inversion]
    _ = ∑ S, fhat g S * ∑ x, f x * chi S x := by
        simp_rw [mul_sum]; rw [sum_comm]; congr 1; ext S; congr 1; ext x; ring
    _ = _ := by simp_rw [sum_mul_chi, mul_sum]; congr 1; ext S; ring

lemma sum_chi_mul_invariant (F : Finset (Fin N) → ℝ) (i : Fin N)
    (hF : ∀ x, F (symmDiff x {i}) = F x) : ∑ x, chi {i} x * F x = 0 := by
  have := sum_flip (fun x => chi {i} x * F x) i
  simp only [chi_flip {i} _ i (mem_singleton_self i), hF, neg_mul, sum_neg_distrib] at this
  linarith

noncomputable def lowdeg (J : Finset (Fin N)) (d : ℕ) (c : Finset (Fin N) → ℝ)
    (x : Finset (Fin N)) : ℝ :=
  ∑ S ∈ J.powerset, if S.card ≤ d then c S * chi S x else 0

lemma lowdeg_invariant (J : Finset (Fin N)) (d : ℕ) (c : Finset (Fin N) → ℝ) (i : Fin N)
    (hi : i ∉ J) (x : Finset (Fin N)) : lowdeg J d c (symmDiff x {i}) = lowdeg J d c x := by
  unfold lowdeg
  apply sum_congr rfl
  intro S hS
  have : i ∉ S := fun h => hi (mem_powerset.1 hS h)
  rw [chi_flip_of_not_mem S x i this]

lemma chi_insert (S x : Finset (Fin N)) (i : Fin N) (hi : i ∉ S) :
    chi (insert i S) x = chi {i} x * chi S x := by
  rw [chi_mul]; congr 1
  ext j; simp only [mem_insert, mem_symmDiff, mem_singleton]
  constructor
  · rintro (rfl | h)
    · left; exact ⟨rfl, hi⟩
    · by_cases hj : j = i
      · subst hj; exact absurd h hi
      · right; exact ⟨h, hj⟩
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · left; exact h1
    · right; exact h1

lemma lowdeg_insert (J : Finset (Fin N)) (d : ℕ) (c : Finset (Fin N) → ℝ) (i : Fin N)
    (hi : i ∉ J) (x : Finset (Fin N)) :
    lowdeg (insert i J) (d+1) c x = lowdeg J (d+1) c x
      + chi {i} x * lowdeg J d (fun S => c (insert i S)) x := by
  unfold lowdeg
  rw [sum_powerset_insert hi, mul_sum]
  congr 1
  apply sum_congr rfl
  intro S hS
  have : i ∉ S := fun h => hi (mem_powerset.1 hS h)
  rw [card_insert_of_notMem this, chi_insert S x i this]
  by_cases h : S.card ≤ d
  · rw [if_pos (by omega), if_pos h]; ring
  · rw [if_neg (by omega), if_neg h]; ring

lemma lowdeg_insert_zero (J : Finset (Fin N)) (c : Finset (Fin N) → ℝ) (i : Fin N)
    (hi : i ∉ J) (x : Finset (Fin N)) :
    lowdeg (insert i J) 0 c x = lowdeg J 0 c x := by
  unfold lowdeg
  rw [sum_powerset_insert hi]
  have : ∑ S ∈ J.powerset, (if (insert i S).card ≤ 0 then c (insert i S) * chi (insert i S) x else 0) = 0 := by
    apply sum_eq_zero; intro S _
    rw [if_neg]; simp
  rw [this, add_zero]

lemma bonami_step (h k : Finset (Fin N) → ℝ) (i : Fin N)
    (hh : ∀ x, h (symmDiff x {i}) = h x) (hk : ∀ x, k (symmDiff x {i}) = k x) (d : ℕ)
    (Hh : 2 ^ N * ∑ x, h x ^ 4 ≤ 9 ^ (d+1) * (∑ x, h x ^ 2) ^ 2)
    (Hk : 2 ^ N * ∑ x, k x ^ 4 ≤ 9 ^ d * (∑ x, k x ^ 2) ^ 2) :
    2 ^ N * ∑ x, (h x + chi {i} x * k x) ^ 4
      ≤ 9 ^ (d+1) * (∑ x, (h x + chi {i} x * k x) ^ 2) ^ 2 := by
  have c2 : ∀ x, chi {i} x ^ 2 = 1 := fun x => by rw [sq, chi_sq]
  have e4 : ∀ x, (h x + chi {i} x * k x) ^ 4 = h x ^ 4 + 6 * (h x ^ 2 * k x ^ 2) + k x ^ 4
      + chi {i} x * (4 * h x ^ 3 * k x + 4 * h x * k x ^ 3) := by
    intro x
    have : (h x + chi {i} x * k x) ^ 4 = h x ^ 4 + 4 * chi {i} x * h x ^ 3 * k x
      + 6 * (chi {i} x ^ 2) * h x ^ 2 * k x ^ 2 + 4 * chi {i} x * (chi {i} x ^ 2) * h x * k x ^ 3
      + (chi {i} x ^ 2) ^ 2 * k x ^ 4 := by ring
    rw [this, c2]; ring
  have e2 : ∀ x, (h x + chi {i} x * k x) ^ 2 = h x ^ 2 + k x ^ 2 + chi {i} x * (2 * h x * k x) := by
    intro x
    have : (h x + chi {i} x * k x) ^ 2 = h x ^ 2 + (chi {i} x ^ 2) * k x ^ 2
      + chi {i} x * (2 * h x * k x) := by ring
    rw [this, c2]; ring
  simp_rw [e4, e2, sum_add_distrib]
  rw [sum_chi_mul_invariant _ i (fun x => by simp only [hh, hk]),
    sum_chi_mul_invariant _ i (fun x => by simp only [hh, hk])]
  set A := ∑ x, h x ^ 4
  set B := ∑ x, k x ^ 4
  set a := ∑ x, h x ^ 2
  set b := ∑ x, k x ^ 2
  set C := ∑ x, 6 * (h x ^ 2 * k x ^ 2)
  have hC : (∑ x, h x ^ 2 * k x ^ 2) ^ 2 ≤ A * B := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun x => h x ^ 2) (fun x => k x ^ 2)
    simpa [← pow_mul] using this
  have hC0 : 0 ≤ ∑ x, h x ^ 2 * k x ^ 2 := sum_nonneg (fun x _ => by positivity)
  have hCe : C = 6 * ∑ x, h x ^ 2 * k x ^ 2 := by rw [mul_sum]
  set D := ∑ x, h x ^ 2 * k x ^ 2
  have ha : 0 ≤ a := sum_nonneg (fun x _ => by positivity)
  have hb : 0 ≤ b := sum_nonneg (fun x _ => by positivity)
  have hA : 0 ≤ A := sum_nonneg (fun x _ => by positivity)
  have hB : 0 ≤ B := sum_nonneg (fun x _ => by positivity)
  have hM : (0:ℝ) < 2 ^ N := by positivity
  have h9 : (0:ℝ) < 9 ^ d := by positivity
  -- (M D)^2 ≤ (M A)(M B) ≤ 9^(2d+1) a^2 b^2
  have key : (2 ^ N * D) ^ 2 ≤ (3 * 9 ^ d * a * b) ^ 2 := by
    have h1 : (2 ^ N * D) ^ 2 ≤ (2 ^ N * A) * (2 ^ N * B) := by
      have := mul_le_mul_of_nonneg_left hC (le_of_lt (pow_pos hM 2)); nlinarith
    have h2 : (2 ^ N * A) * (2 ^ N * B) ≤ (9 ^ (d+1) * a ^ 2) * (9 ^ d * b ^ 2) :=
      mul_le_mul Hh Hk (by positivity) (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := by ring
  have key2 : 2 ^ N * D ≤ 3 * 9 ^ d * a * b :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 key
  rw [hCe]
  have : (9:ℝ) ^ (d+1) = 9 * 9 ^ d := by ring
  rw [this] at Hh ⊢
  nlinarith

lemma bonami (J : Finset (Fin N)) : ∀ (d : ℕ) (c : Finset (Fin N) → ℝ),
    2 ^ N * ∑ x, lowdeg J d c x ^ 4 ≤ 9 ^ d * (∑ x, lowdeg J d c x ^ 2) ^ 2 := by
  induction J using Finset.induction_on with
  | empty =>
    intro d c
    have : ∀ x, lowdeg (∅ : Finset (Fin N)) d c x = c ∅ := by
      intro x; simp [lowdeg, chi]
    simp only [this, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have : (1:ℝ) ≤ 9 ^ d := one_le_pow₀ (by norm_num)
    have h0 : 0 ≤ ((2:ℝ) ^ N) ^ 2 * (c ∅) ^ 4 := by positivity
    nlinarith
  | insert i J hi IH =>
    intro d c
    cases d with
    | zero =>
      simp only [lowdeg_insert_zero J c i hi]; exact IH 0 c
    | succ d =>
      simp only [lowdeg_insert J d c i hi]
      exact bonami_step _ _ i (lowdeg_invariant J _ c i hi) (lowdeg_invariant J _ _ i hi) d
        (IH (d+1) c) (IH d _)

lemma sum_chi_mul_chi (U S : Finset (Fin N)) :
    ∑ x, chi U x * chi S x = if U = S then (2:ℝ) ^ N else 0 := by
  simp_rw [chi_mul, sum_chi]
  congr 1; simp

lemma fhat_expansion (a : Finset (Fin N) → ℝ) (S : Finset (Fin N)) :
    fhat (fun x => ∑ U, a U * chi U x) S = a S := by
  unfold fhat
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum, sum_chi_mul_chi]
  simp

noncomputable def D (i : Fin N) (f : Finset (Fin N) → ℝ) (x : Finset (Fin N)) : ℝ :=
  chi {i} x * (f x - f (symmDiff x {i}))

lemma fhat_D (i : Fin N) (f : Finset (Fin N) → ℝ) (S : Finset (Fin N)) :
    fhat (D i f) S = if i ∈ S then 0 else 2 * fhat f (insert i S) := by
  have hM : (2:ℝ) ^ N ≠ 0 := by positivity
  have key : ∑ x, D i f x * chi S x =
      ∑ x, f x * (chi {i} x * chi S x) - ∑ x, f (symmDiff x {i}) * (chi {i} x * chi S x) := by
    rw [← sum_sub_distrib]; congr 1; ext x; unfold D; ring
  have flip : ∑ x, f (symmDiff x {i}) * (chi {i} x * chi S x)
      = ∑ x, f x * (chi {i} (symmDiff x {i}) * chi S (symmDiff x {i})) := by
    rw [← sum_flip (fun x => f x * (chi {i} (symmDiff x {i}) * chi S (symmDiff x {i}))) i]
    simp [symmDiff_symmDiff_cancel_right]
  simp_rw [chi_flip {i} _ i (mem_singleton_self i)] at flip
  split_ifs with h
  · simp_rw [chi_flip S _ i h] at flip
    unfold fhat; rw [key, flip]; simp
  · simp_rw [chi_flip_of_not_mem S _ i h] at flip
    have : ∑ x, D i f x * chi S x = 2 * ∑ x, f x * chi (insert i S) x := by
      rw [key, flip]; simp_rw [chi_insert S _ i h]
      simp only [neg_mul, mul_neg, sum_neg_distrib, sub_neg_eq_add, mul_sum, ← sum_add_distrib]
      congr 1; ext x; ring
    unfold fhat; rw [this]; ring

lemma sum_reindex (i : Fin N) (G : Finset (Fin N) → ℝ) :
    ∑ S, (if i ∈ S then 0 else G (insert i S)) = ∑ U, (if i ∈ U then G U else 0) := by
  have := sum_flip (fun U => if i ∈ U then G U else 0) i
  rw [← this]
  apply sum_congr rfl
  intro S _
  by_cases h : i ∈ S
  · simp [h, mem_symmDiff]
  · have e : symmDiff S {i} = insert i S := by
      ext j; by_cases hj : j = i
      · subst hj; simp [mem_symmDiff, h]
      · simp [mem_symmDiff, hj]
    simp [h, e]

lemma D_sq (i : Fin N) (f : Finset (Fin N) → ℝ) (x : Finset (Fin N)) :
    D i f x ^ 2 = (f x - f (symmDiff x {i})) ^ 2 := by
  unfold D; rw [mul_pow, sq (chi {i} x), chi_sq, one_mul]

lemma D_four (i : Fin N) (f : Finset (Fin N) → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (x : Finset (Fin N)) : D i f x ^ 4 = D i f x ^ 2 := by
  have : D i f x ^ 4 = (D i f x ^ 2) ^ 2 := by ring
  rw [this, D_sq]
  rcases hf x with h | h <;> rcases hf (symmDiff x {i}) with h' | h' <;> rw [h, h'] <;> norm_num

lemma lowdeg_univ (d : ℕ) (c : Finset (Fin N) → ℝ) :
    lowdeg univ d c = fun x => ∑ U, (if U.card ≤ d then c U else 0) * chi U x := by
  ext x; unfold lowdeg; rw [powerset_univ]; congr 1; ext U; split_ifs <;> simp

lemma fhat_lowdeg (d : ℕ) (c : Finset (Fin N) → ℝ) (S : Finset (Fin N)) :
    fhat (lowdeg univ d c) S = if S.card ≤ d then c S else 0 := by
  rw [lowdeg_univ, fhat_expansion]

lemma inf_formula (i : Fin N) (f : Finset (Fin N) → ℝ) :
    ∑ x, D i f x ^ 2 = 2 ^ N * ∑ U, (if i ∈ U then 4 * fhat f U ^ 2 else 0) := by
  have := parseval (D i f) (D i f)
  simp_rw [← sq] at this
  rw [this, ← sum_reindex]
  congr 1; apply sum_congr rfl; intro S _
  rw [fhat_D]; split_ifs <;> ring

lemma W_formula (i : Fin N) (f : Finset (Fin N) → ℝ) (d : ℕ) :
    ∑ x, lowdeg univ d (fhat (D i f)) x ^ 2 =
      2 ^ N * ∑ U, (if i ∈ U then (if U.card ≤ d + 1 then 4 * fhat f U ^ 2 else 0) else 0) := by
  have := parseval (lowdeg univ d (fhat (D i f))) (lowdeg univ d (fhat (D i f)))
  simp_rw [← sq] at this
  rw [this, ← sum_reindex]
  congr 1; apply sum_congr rfl; intro S _
  rw [fhat_lowdeg, fhat_D]
  by_cases h : i ∈ S
  · simp [h]
  · rw [card_insert_of_notMem h]
    by_cases h2 : S.card ≤ d
    · simp [h, h2]; ring
    · simp [h, h2]

lemma W_cross (i : Fin N) (f : Finset (Fin N) → ℝ) (d : ℕ) :
    ∑ x, D i f x * lowdeg univ d (fhat (D i f)) x =
      ∑ x, lowdeg univ d (fhat (D i f)) x ^ 2 := by
  simp_rw [sq]
  rw [parseval (D i f), parseval (lowdeg univ d (fhat (D i f)))]
  congr 1; apply sum_congr rfl; intro S _
  rw [fhat_lowdeg]; split_ifs <;> simp

lemma W_bound (f : Finset (Fin N) → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1) (i : Fin N) (d : ℕ)
    (t : ℝ) (ht0 : 0 ≤ t) (hI : ∑ x, D i f x ^ 2 ≤ 2 ^ N * t) :
    ∑ x, lowdeg univ d (fhat (D i f)) x ^ 2 ≤ 3 ^ d * √t * ∑ x, D i f x ^ 2 := by
  set g := D i f
  set u := lowdeg univ d (fhat (D i f))
  set W := ∑ x, u x ^ 2
  set I := ∑ x, g x ^ 2
  have hW0 : 0 ≤ W := sum_nonneg (fun x _ => by positivity)
  have hI0 : 0 ≤ I := sum_nonneg (fun x _ => by positivity)
  have hcross : ∑ x, g x * u x = W := W_cross i f d
  have h1 : (∑ x, g x * u x) ^ 2 ≤ I * ∑ x, g x ^ 2 * u x ^ 2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro x _; positivity
    · intro x _; positivity
    · intro x _
      have := D_four i f hf x
      have e : (g x * u x) ^ 2 = g x ^ 2 * (g x ^ 2 * u x ^ 2) := by
        have : (g x * u x) ^ 2 = g x ^ 4 * u x ^ 2 := by
          rw [show g x ^ 4 = D i f x ^ 4 from rfl, this]; ring
        rw [this]; ring
      rw [e]
  have h2 : (∑ x, g x ^ 2 * u x ^ 2) ^ 2 ≤ I * ∑ x, u x ^ 4 := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun x => g x ^ 2) (fun x => u x ^ 2)
    have e : ∀ x, (g x ^ 2) ^ 2 = g x ^ 2 := fun x => by
      rw [← pow_mul]; exact D_four i f hf x
    simp only [e, ← pow_mul] at this
    exact this
  have h3 : 2 ^ N * ∑ x, u x ^ 4 ≤ 9 ^ d * W ^ 2 := bonami univ d _
  rw [hcross] at h1
  set Q := ∑ x, g x ^ 2 * u x ^ 2
  have hQ0 : 0 ≤ Q := sum_nonneg (fun x _ => by positivity)
  have hM : (0:ℝ) < 2 ^ N := by positivity
  -- W^4 ≤ I^2 Q^2 ≤ I^3 Σu^4
  have h4 : 2 ^ N * W ^ 4 ≤ I ^ 3 * (9 ^ d * W ^ 2) := by
    have a1 : W ^ 4 ≤ I ^ 2 * Q ^ 2 := by
      have : W ^ 4 = (W ^ 2) ^ 2 := by ring
      rw [this]
      have : I ^ 2 * Q ^ 2 = (I * Q) ^ 2 := by ring
      rw [this]
      exact pow_le_pow_left₀ (by positivity) h1 2
    have a2 : I ^ 2 * Q ^ 2 ≤ I ^ 3 * ∑ x, u x ^ 4 := by
      have := mul_le_mul_of_nonneg_left h2 (pow_nonneg hI0 2)
      calc _ = I ^ 2 * Q ^ 2 := rfl
        _ ≤ _ := this
        _ = _ := by ring
    calc 2 ^ N * W ^ 4 ≤ 2 ^ N * (I ^ 3 * ∑ x, u x ^ 4) :=
          mul_le_mul_of_nonneg_left (a1.trans a2) hM.le
      _ = I ^ 3 * (2 ^ N * ∑ x, u x ^ 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (pow_nonneg hI0 3)
  rcases eq_or_lt_of_le hW0 with hW | hW
  · rw [← hW]; positivity
  · have h5 : 2 ^ N * W ^ 2 ≤ 9 ^ d * I ^ 3 := by
      have : W ^ 2 * (2 ^ N * W ^ 2) ≤ W ^ 2 * (9 ^ d * I ^ 3) := by nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    have h6 : W ^ 2 ≤ (3 ^ d * √t * I) ^ 2 := by
      have hs : (√t) ^ 2 = t := Real.sq_sqrt ht0
      have : (3 ^ d * √t * I) ^ 2 = 9 ^ d * t * I ^ 2 := by
        rw [mul_pow, mul_pow, hs, ← pow_mul, mul_comm d 2, pow_mul]; norm_num
      rw [this]
      have : 9 ^ d * I ^ 3 ≤ 9 ^ d * I ^ 2 * (2 ^ N * t) := by
        have : I ^ 3 = I ^ 2 * I := by ring
        rw [this, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hI (by positivity)
      have h7 : 2 ^ N * W ^ 2 ≤ 2 ^ N * (9 ^ d * t * I ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left h7 hM
    exact (pow_le_pow_iff_left₀ hW0 (by positivity) two_ne_zero).1 h6

lemma sum_count (G : Finset (Fin N) → ℝ) :
    ∑ i : Fin N, ∑ U, (if i ∈ U then G U else 0) = ∑ U, (U.card : ℝ) * G U := by
  rw [sum_comm]; apply sum_congr rfl; intro U _
  rw [Fintype.sum_ite_mem, sum_const, nsmul_eq_mul]

theorem kkl_ineq (f : Finset (Fin N) → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : ∀ i, ∑ x, D i f x ^ 2 ≤ 2 ^ N * t) (d : ℕ) :
    4 * (2 ^ N * ∑ U, (if U = ∅ then 0 else fhat f U ^ 2))
      ≤ N * (2 ^ N * t) * (3 ^ d * √t + 1 / (d + 1)) := by
  have hW : ∑ i : Fin N, ∑ x, lowdeg univ d (fhat (D i f)) x ^ 2
      ≤ ∑ i : Fin N, 3 ^ d * √t * (2 ^ N * t) := by
    apply sum_le_sum; intro i _
    exact (W_bound f hf i d t ht0 (ht i)).trans
      (mul_le_mul_of_nonneg_left (ht i) (by positivity))
  have hI : ∑ i : Fin N, ∑ x, D i f x ^ 2 ≤ ∑ i : Fin N, 2 ^ N * t := sum_le_sum (fun i _ => ht i)
  simp only [W_formula, inf_formula, ← mul_sum, sum_count, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hW hI
  have hd : (0:ℝ) < d + 1 := by positivity
  have pw : ∀ U : Finset (Fin N), 4 * (if U = ∅ then 0 else fhat f U ^ 2) ≤
      (U.card : ℝ) * (if U.card ≤ d + 1 then 4 * fhat f U ^ 2 else 0)
        + (U.card : ℝ) * (4 * fhat f U ^ 2) / (d + 1) := by
    intro U
    have hc0 : (0:ℝ) ≤ U.card := by positivity
    have hf0 : 0 ≤ fhat f U ^ 2 := by positivity
    by_cases hU : U = ∅
    · simp only [hU, if_true, mul_zero, card_empty, Nat.cast_zero, zero_mul, zero_div]
      simp
    · have h1 : 1 ≤ U.card := card_pos.2 (nonempty_iff_ne_empty.2 hU)
      rw [if_neg hU]
      by_cases h2 : U.card ≤ d + 1
      · rw [if_pos h2]
        have : (1:ℝ) ≤ U.card := by exact_mod_cast h1
        have : 0 ≤ (U.card : ℝ) * (4 * fhat f U ^ 2) / (d + 1) := by positivity
        nlinarith
      · rw [if_neg h2]
        have : (d:ℝ) + 1 ≤ U.card := by
          have : d + 1 ≤ U.card := by omega
          exact_mod_cast this
        rw [mul_zero, zero_add, le_div_iff₀ hd]
        nlinarith
  have hsum := sum_le_sum (fun U (_ : U ∈ univ) => pw U)
  rw [← mul_sum, sum_add_distrib, ← sum_div] at hsum
  have hM : (0:ℝ) < 2 ^ N := by positivity
  have e1 : 4 * (2 ^ N * ∑ U, (if U = ∅ then 0 else fhat f U ^ 2))
      = 2 ^ N * (4 * ∑ U, (if U = ∅ then 0 else fhat f U ^ 2)) := by ring
  rw [e1]
  have : 2 ^ N * (4 * ∑ U, (if U = ∅ then 0 else fhat f U ^ 2)) ≤
      2 ^ N * ∑ U, (U.card : ℝ) * (if U.card ≤ d + 1 then 4 * fhat f U ^ 2 else 0)
        + (2 ^ N * ∑ U, (U.card : ℝ) * (4 * fhat f U ^ 2)) / (d + 1) := by
    rw [mul_div_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left hsum hM.le
  refine this.trans ?_
  have h3 : (2 ^ N * ∑ U, (U.card : ℝ) * (4 * fhat f U ^ 2)) / (d + 1)
      ≤ (N * (2 ^ N * t)) / (d + 1) :=
    div_le_div_of_nonneg_right (by linarith [hI]) hd.le
  have e2 : N * (2 ^ N * t) * (3 ^ d * √t + 1 / (d + 1)) =
      N * (3 ^ d * √t * (2 ^ N * t)) + (N * (2 ^ N * t)) / (d + 1) := by ring
  rw [e2]
  linarith

lemma var_formula (f : Finset (Fin N) → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1) :
    2 ^ N * ∑ U, (if U = ∅ then 0 else fhat f U ^ 2)
      = (∑ x, f x) - (∑ x, f x) ^ 2 / 2 ^ N := by
  have hM : (2:ℝ) ^ N ≠ 0 := by positivity
  have h1 := parseval f f
  have hff : ∀ x, f x * f x = f x := fun x => by rcases hf x with h | h <;> rw [h] <;> norm_num
  simp only [hff] at h1
  have h2 : ∑ U, (if U = ∅ then 0 else fhat f U ^ 2) = ∑ U, fhat f U ^ 2 - fhat f ∅ ^ 2 := by
    rw [← sum_erase_add _ _ (mem_univ (∅ : Finset (Fin N)))]
    rw [← sum_erase_add (s := univ) (a := ∅) _ (mem_univ _)]
    simp only [if_true]
    have : ∑ x ∈ univ.erase ∅, (if x = ∅ then (0:ℝ) else fhat f x ^ 2) = ∑ x ∈ univ.erase ∅, fhat f x ^ 2 := by
      apply sum_congr rfl; intro x hx; rw [if_neg (ne_of_mem_erase hx)]
    rw [this]; ring
  have h3 : fhat f ∅ = (∑ x, f x) / 2 ^ N := by
    unfold fhat; simp [chi]
  rw [h2, mul_sub, h3]
  simp_rw [sq] at h1 ⊢
  rw [← h1]; field_simp

theorem kkl_qual (v C : ℝ) (hv : 0 < v) (hC : 0 < C) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ f : Finset (Fin N) → ℝ, (∀ x, f x = 0 ∨ f x = 1) →
      v * 2 ^ N ≤ (∑ x, f x) - (∑ x, f x) ^ 2 / 2 ^ N →
      ∃ i : Fin N, 2 ^ N * (C / N) < ∑ x, D i f x ^ 2 := by
  set d : ℕ := ⌈C / v⌉₊
  have hd : C / (d + 1) < v := by
    rw [div_lt_iff₀ (by positivity)]
    have : C / v ≤ d := Nat.le_ceil _
    rw [div_le_iff₀ hv] at this
    nlinarith
  set K : ℝ := C * (C * 3 ^ d / v) ^ 2
  refine ⟨⌈K⌉₊ + 1, fun N hN f hf hvar => ?_⟩
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have hNpos : (0:ℝ) < N := by
    have : (1:ℕ) ≤ N := by omega
    exact_mod_cast this
  have hNK : K < N := by
    have : (⌈K⌉₊ : ℝ) + 1 ≤ N := by exact_mod_cast hN
    linarith [Nat.le_ceil K]
  set t := C / N
  have ht0 : 0 ≤ t := by positivity
  have key := kkl_ineq f hf t ht0 hcon d
  rw [var_formula f hf] at key
  have hM : (0:ℝ) < 2 ^ N := by positivity
  -- 4 v 2^N ≤ N 2^N t (3^d √t + 1/(d+1)) = 2^N C (3^d √t + 1/(d+1))
  have e : (N:ℝ) * (2 ^ N * t) = 2 ^ N * C := by
    simp only [t]; field_simp
  rw [e] at key
  have hsq : 3 ^ d * √t < v / C := by
    have : √t < v / (C * 3 ^ d) := by
      rw [Real.sqrt_lt' (by positivity)]
      simp only [t]
      rw [div_lt_iff₀ hNpos]
      have : (v / (C * 3 ^ d)) ^ 2 * K = C := by
        simp only [K]; field_simp
      have hpos : 0 < (v / (C * 3 ^ d)) ^ 2 := by positivity
      nlinarith
    rw [lt_div_iff₀ hC]
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith
  have : 2 ^ N * C * (3 ^ d * √t + 1 / (d + 1)) < 2 ^ N * (2 * v) := by
    have h1 : C * (3 ^ d * √t) < v := by
      have := mul_lt_mul_of_pos_left hsq hC
      rwa [mul_div_cancel₀ _ hC.ne'] at this
    have h2 : C * (1 / (d + 1)) < v := by rwa [mul_one_div]
    have e3 : 2 ^ N * C * (3 ^ d * √t + 1 / (d + 1)) =
        2 ^ N * (C * (3 ^ d * √t) + C * (1 / (d + 1))) := by ring
    rw [e3]; exact mul_lt_mul_of_pos_left (by linarith) hM
  nlinarith

open Classical in
noncomputable def ind (A : Set (Finset (Fin N))) (T x : Finset (Fin N)) : ℝ :=
  if ∃ U ∈ A, x \ T = U \ T then 1 else 0

lemma ind_01 (A : Set (Finset (Fin N))) (T x : Finset (Fin N)) : ind A T x = 0 ∨ ind A T x = 1 := by
  unfold ind; split_ifs <;> simp

lemma cl_insert (A : Set (Finset (Fin N))) (T x : Finset (Fin N)) (i : Fin N) :
    (∃ U ∈ A, x \ insert i T = U \ insert i T) ↔
      (∃ U ∈ A, x \ T = U \ T) ∨ (∃ U ∈ A, symmDiff x {i} \ T = U \ T) := by
  constructor
  · rintro ⟨U, hU, h⟩
    have h' : ∀ j, j ≠ i → j ∉ T → (j ∈ x ↔ j ∈ U) := by
      intro j hj hjT
      have := congrArg (fun s => j ∈ s) h
      simp [hj, hjT] at this; exact this
    by_cases hc : i ∈ T ∨ (i ∈ x ↔ i ∈ U)
    · left; refine ⟨U, hU, ?_⟩
      ext j; simp only [mem_sdiff]
      by_cases hjT : j ∈ T
      · simp [hjT]
      · by_cases hj : j = i
        · subst hj; rcases hc with hc | hc
          · exact absurd hc hjT
          · simp [hjT, hc]
        · simp [hjT, h' j hj hjT]
    · right; refine ⟨U, hU, ?_⟩
      push Not at hc
      ext j; simp only [mem_sdiff, mem_symmDiff, mem_singleton]
      by_cases hjT : j ∈ T
      · simp [hjT]
      · by_cases hj : j = i
        · subst hj; simp only [hjT, not_false_eq_true, and_true]
          tauto
        · simp [hjT, hj, h' j hj hjT]
  · rintro (⟨U, hU, h⟩ | ⟨U, hU, h⟩)
    · refine ⟨U, hU, ?_⟩
      ext j
      have := congrArg (fun s => j ∈ s) h
      simp only [mem_sdiff, mem_insert, eq_iff_iff] at this ⊢
      tauto
    · refine ⟨U, hU, ?_⟩
      ext j
      have := congrArg (fun s => j ∈ s) h
      simp only [mem_sdiff, mem_insert, mem_symmDiff, mem_singleton, eq_iff_iff] at this ⊢
      by_cases hj : j = i
      · simp [hj]
      · simp only [hj, false_or, not_false_eq_true, and_true, false_and, or_false] at this ⊢
        tauto

lemma ind_gain (A : Set (Finset (Fin N))) (T : Finset (Fin N)) (i : Fin N) :
    ∑ x, ind A (insert i T) x = ∑ x, ind A T x + (∑ x, D i (ind A T) x ^ 2) / 2 := by
  have pw : ∀ x, ind A (insert i T) x = ind A T x + D i (ind A T) x ^ 2 / 2
      + (ind A T (symmDiff x {i}) - ind A T x) / 2 := by
    intro x
    rw [D_sq]
    unfold ind
    by_cases h1 : ∃ U ∈ A, x \ T = U \ T <;>
    by_cases h2 : ∃ U ∈ A, symmDiff x {i} \ T = U \ T <;>
    simp only [cl_insert, h1, h2, if_true, if_false, or_true, or_false] <;> norm_num
  simp_rw [pw, sum_add_distrib, ← sum_div, sum_sub_distrib, sum_flip (ind A T) i]
  ring

lemma iter (A : Set (Finset (Fin N))) (c ε v C : ℝ) (hv : v ≤ c * ε) (hc : 0 ≤ c) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hK : ∀ f : Finset (Fin N) → ℝ, (∀ x, f x = 0 ∨ f x = 1) →
      v * 2 ^ N ≤ (∑ x, f x) - (∑ x, f x) ^ 2 / 2 ^ N →
      ∃ i : Fin N, 2 ^ N * (C / N) < ∑ x, D i f x ^ 2)
    (hA : c * 2 ^ N ≤ ∑ x, ind A ∅ x) :
    ∀ m : ℕ, ∃ T : Finset (Fin N), T.card ≤ m ∧ ((1 - ε) * 2 ^ N ≤ ∑ x, ind A T x ∨
      c * 2 ^ N + m * (2 ^ N * (C / N)) / 2 ≤ ∑ x, ind A T x) := by
  intro m
  induction m with
  | zero => exact ⟨∅, by simp, Or.inr (by simpa using hA)⟩
  | succ m IH =>
    obtain ⟨T, hT, h⟩ := IH
    by_cases h1 : (1 - ε) * 2 ^ N ≤ ∑ x, ind A T x
    · exact ⟨T, by omega, Or.inl h1⟩
    · have h2 := h.resolve_left h1
      push Not at h1
      set G := ∑ x, ind A T x
      have hM : (0:ℝ) < 2 ^ N := by positivity
      have hm0 : (0:ℝ) ≤ m * (2 ^ N * (C / N)) / 2 := by positivity
      have hG : c * 2 ^ N ≤ G := by linarith
      have hvar : v * 2 ^ N ≤ G - G ^ 2 / 2 ^ N := by
        have e : G - G ^ 2 / 2 ^ N = G * (2 ^ N - G) / 2 ^ N := by field_simp
        rw [e, le_div_iff₀ hM]
        have h3 : ε * 2 ^ N ≤ 2 ^ N - G := by linarith
        have hcM : 0 ≤ c * 2 ^ N := by positivity
        have h4 : c * 2 ^ N * (ε * 2 ^ N) ≤ G * (2 ^ N - G) :=
          mul_le_mul hG h3 (by positivity) (by linarith)
        have h5 : v * 2 ^ N * 2 ^ N ≤ c * ε * 2 ^ N * 2 ^ N := by
          have := mul_le_mul_of_nonneg_right hv (le_of_lt (mul_pos hM hM)); linarith
        nlinarith
      obtain ⟨i, hi⟩ := hK _ (ind_01 A T) hvar
      refine ⟨insert i T, (card_insert_le _ _).trans (by omega), Or.inr ?_⟩
      rw [ind_gain]
      push_cast
      linarith

open Classical in
lemma frac_eq (P : Finset (Fin N) → Prop) :
    OMA.S_mo_350802.fraction (univ : Finset (Finset (Fin N))) P
      = (∑ x, if P x then (1:ℝ) else 0) / 2 ^ N := by
  unfold OMA.S_mo_350802.fraction
  rw [card_univ, Fintype.card_finset, Fintype.card_fin]
  push_cast
  congr 1
  rw [card_filter]; push_cast
  congr 1

lemma frac_ind (A : Set (Finset (Fin N))) (T : Finset (Fin N)) :
    OMA.S_mo_350802.fraction (univ : Finset (Finset (Fin N))) (fun S => ∃ U ∈ A, S \ T = U \ T)
      = (∑ x, ind A T x) / 2 ^ N := by
  rw [frac_eq]; congr 1; apply sum_congr rfl; intro x _
  unfold ind; split_ifs <;> simp_all

lemma ind_empty (A : Set (Finset (Fin N))) (x : Finset (Fin N)) :
    ind A ∅ x = 1 ↔ x ∈ A := by
  unfold ind; split_ifs with h <;> simp_all

theorem agreement : OMA.S_mo_350802.AgreementQuestion := by
  intro c δ ε hc hδ hε
  obtain ⟨N₀, hN₀⟩ := kkl_qual (c * ε) (4 / δ) (by positivity) (by positivity)
  refine ⟨max N₀ (⌈2 / δ⌉₊ + 1), fun N hN A hA => ?_⟩
  have hN1 : N₀ ≤ N := le_of_max_le_left hN
  have hN2 : ⌈2 / δ⌉₊ + 1 ≤ N := le_of_max_le_right hN
  have hNδ : 2 < δ * N := by
    have : (⌈2 / δ⌉₊ : ℝ) + 1 ≤ N := by exact_mod_cast hN2
    have h := Nat.le_ceil (2 / δ)
    rw [div_le_iff₀ hδ] at h
    nlinarith
  have hNpos : (0:ℝ) < N := by
    by_contra h; push Not at h; nlinarith
  have hM : (0:ℝ) < 2 ^ N := by positivity
  have hA' : c * 2 ^ N ≤ ∑ x, ind A ∅ x := by
    have : OMA.S_mo_350802.fraction (univ : Finset (Finset (Fin N))) (fun S => S ∈ A)
        = (∑ x, ind A ∅ x) / 2 ^ N := by
      rw [frac_eq]; congr 1; apply sum_congr rfl; intro x _
      rcases ind_01 A ∅ x with h | h
      · have : x ∉ A := fun hx => by rw [(ind_empty A x).2 hx] at h; norm_num at h
        simp [this, h]
      · have : x ∈ A := (ind_empty A x).1 h
        simp [this, h]
    rw [this, le_div_iff₀ hM] at hA; exact hA
  set m₀ : ℕ := ⌊δ * N / 2⌋₊ + 1
  obtain ⟨T, hT, h⟩ := iter A c ε (c * ε) (4 / δ) le_rfl hc.le hε.le (by positivity)
    (hN₀ N hN1) hA' m₀
  have hm₀ : δ * N / 2 < m₀ := by simp only [m₀]; push_cast; exact Nat.lt_floor_add_one _
  have hm₀' : (m₀ : ℝ) ≤ δ * N / 2 + 1 := by
    have := Nat.floor_le (show 0 ≤ δ * N / 2 by positivity)
    simp only [m₀]; push_cast; linarith
  refine ⟨T, ?_, ?_⟩
  · have : (T.card : ℝ) ≤ m₀ := by exact_mod_cast hT
    linarith
  · rw [frac_ind, le_div_iff₀ hM]
    rcases h with h | h
    · exact h
    · exfalso
      have hle : ∑ x, ind A T x ≤ 2 ^ N := by
        calc ∑ x, ind A T x ≤ ∑ _x : Finset (Fin N), (1:ℝ) :=
              sum_le_sum (fun x _ => by rcases ind_01 A T x with h | h <;> rw [h] <;> norm_num)
          _ = 2 ^ N := by simp [Fintype.card_finset]
      have : (m₀ : ℝ) * (2 ^ N * (4 / δ / N)) / 2 > 2 ^ N := by
        have e : (m₀ : ℝ) * (2 ^ N * (4 / δ / N)) / 2 = 2 ^ N * (m₀ * 2 / (δ * N)) := by
          field_simp; ring
        rw [e]
        have : 1 < (m₀ : ℝ) * 2 / (δ * N) := by
          rw [lt_div_iff₀ (by positivity)]; linarith
        nlinarith
      have : 0 < c * 2 ^ N := by positivity
      linarith

end OMA.KKL

namespace OMA.PART

open Finset BigOperators

lemma count_dec {K : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (W : Finset α)
    (g : Finset (Fin K) → ℝ) :
    ∑ w : Fin K → α, g (univ.filter (fun j => w j ∈ W))
      = ∑ S : Finset (Fin K), g S * ((#W : ℝ) ^ #S * ((Fintype.card α - #W : ℕ) : ℝ) ^ (K - #S)) := by
  rw [← Finset.sum_fiberwise univ (fun w : Fin K → α => univ.filter (fun j => w j ∈ W))]
  apply sum_congr rfl; intro S _
  have h1 : ∀ w ∈ univ.filter (fun w : Fin K → α => univ.filter (fun j => w j ∈ W) = S),
      g (univ.filter (fun j => w j ∈ W)) = g S := by
    intro w hw; rw [(mem_filter.1 hw).2]
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have h2 : univ.filter (fun w : Fin K → α => univ.filter (fun j => w j ∈ W) = S)
      = Fintype.piFinset (fun j => if j ∈ S then W else univ \ W) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro rfl j; by_cases h : w j ∈ W <;> simp [h]
    · intro h; ext j; have := h j
      by_cases hj : j ∈ S <;> simp_all
  rw [h2, Fintype.card_piFinset]
  have h3 : ∀ i : Fin K, #(if i ∈ S then W else univ \ W)
      = if i ∈ S then #W else Fintype.card α - #W := by
    intro i; split_ifs <;> simp [card_sdiff]
  simp_rw [h3]
  rw [prod_ite]
  simp only [prod_const]
  push_cast
  congr 2
  · simp
  · rw [filter_not, card_sdiff]; simp

lemma sum_card_dec {K : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (W : Finset α) :
    ∑ w : Fin K → α, ((univ.filter (fun j => w j ∈ W)).card : ℝ)
      = K * #W * (Fintype.card α : ℝ) ^ (K - 1) := by
  simp_rw [card_filter]; push_cast
  rw [sum_comm]
  have : ∀ j : Fin K, ∑ w : Fin K → α, (if w j ∈ W then (1:ℝ) else 0)
      = #W * (Fintype.card α : ℝ) ^ (K - 1) := by
    intro j
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have h2 : univ.filter (fun w : Fin K → α => w j ∈ W)
        = Fintype.piFinset (fun i => if i = j then W else univ) := by
      ext w; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h i; split_ifs with hi
        · subst hi; exact h
        · exact mem_univ _
      · intro h; simpa using h j
    rw [h2, Fintype.card_piFinset]
    have h3 : ∀ i : Fin K, #(if i = j then W else univ)
        = if i = j then #W else Fintype.card α := by
      intro i; split_ifs <;> simp
    simp_rw [h3]
    rw [prod_ite]
    simp only [prod_const]
    push_cast
    have e1 : (univ.filter (fun i : Fin K => i = j)) = {j} := by ext; simp
    have e2 : #(univ.filter (fun i : Fin K => ¬ i = j)) = K - 1 := by
      rw [filter_ne']; simp
    rw [e1, e2]; simp
  rw [sum_congr rfl (fun j _ => this j)]
  simp; ring

lemma down_step {K : ℕ} (F : Finset (Finset (Fin K)))
    (hF : ∀ S T, S ⊆ T → T ∈ F → S ∈ F) (m : ℕ) (hm : m + 1 ≤ K) :
    #(F.filter (fun S => #S = m + 1)) * K.choose m
      ≤ #(F.filter (fun S => #S = m)) * K.choose (m + 1) := by
  set A := F.filter (fun S => #S = m + 1)
  have hs : (A : Set (Finset (Fin K))).Sized (m + 1) := by
    intro S hS; exact (mem_filter.1 hS).2
  have h1 := local_lubell_yamamoto_meshalkin_inequality_mul hs
  have hsub : shadow A ⊆ F.filter (fun S => #S = m) := by
    intro t ht
    rw [mem_shadow_iff] at ht
    obtain ⟨s, hs, a, ha, rfl⟩ := ht
    have := mem_filter.1 hs
    refine mem_filter.2 ⟨hF _ _ (erase_subset _ _) this.1, ?_⟩
    rw [card_erase_of_mem ha, this.2]; rfl
  have h2 := card_le_card hsub
  simp only [Fintype.card_fin] at h1
  have e : K - (m + 1) + 1 = K - m := by omega
  rw [e] at h1
  have h3 := Nat.choose_succ_right_eq K m
  have h4 : #A * (m + 1) * K.choose m ≤ #(F.filter (fun S => #S = m)) * K.choose (m + 1) * (m + 1) := by
    calc #A * (m + 1) * K.choose m ≤ #(shadow A) * (K - m) * K.choose m := by gcongr
      _ ≤ #(F.filter (fun S => #S = m)) * (K - m) * K.choose m := by gcongr
      _ = #(F.filter (fun S => #S = m)) * K.choose (m + 1) * (m + 1) := by
        rw [mul_assoc, mul_assoc, mul_comm (K - m), ← h3]
  have h5 : #A * K.choose m * (m + 1) ≤ #(F.filter (fun S => #S = m)) * K.choose (m + 1) * (m + 1) := by
    linarith [h4]
  exact Nat.le_of_mul_le_mul_right h5 (by omega)

lemma down_mono {K : ℕ} (F : Finset (Finset (Fin K)))
    (hF : ∀ S T, S ⊆ T → T ∈ F → S ∈ F) (m : ℕ) :
    ∀ n, m ≤ n → n ≤ K → #(F.filter (fun S => #S = n)) * K.choose m
      ≤ #(F.filter (fun S => #S = m)) * K.choose n := by
  intro n hmn hnK
  induction n, hmn using Nat.le_induction with
  | base => exact le_refl _
  | succ n hmn IH =>
    have IH := IH (by omega)
    have h := down_step F hF n hnK
    have hpos : 0 < K.choose n := Nat.choose_pos (by omega)
    have : #(F.filter (fun S => #S = n + 1)) * K.choose m * K.choose n
        ≤ #(F.filter (fun S => #S = m)) * K.choose (n + 1) * K.choose n := by
      calc #(F.filter (fun S => #S = n + 1)) * K.choose m * K.choose n
          = (#(F.filter (fun S => #S = n + 1)) * K.choose n) * K.choose m := by ring
        _ ≤ (#(F.filter (fun S => #S = n)) * K.choose (n + 1)) * K.choose m := by gcongr
        _ = (#(F.filter (fun S => #S = n)) * K.choose m) * K.choose (n + 1) := by ring
        _ ≤ (#(F.filter (fun S => #S = m)) * K.choose n) * K.choose (n + 1) := by gcongr
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hpos

lemma card_layer {K : ℕ} (m : ℕ) :
    #(univ.filter (fun S : Finset (Fin K) => #S = m)) = K.choose m := by
  have : univ.filter (fun S : Finset (Fin K) => #S = m) = powersetCard m univ := by
    ext S; simp [mem_powersetCard]
  rw [this, card_powersetCard, card_univ, Fintype.card_fin]

lemma layer_bound {K n : ℕ} (F : Finset (Finset (Fin K)))
    (hF : ∀ S T, S ⊆ T → T ∈ F → S ∈ F) (hn : n ≤ K) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (#(F.filter (fun S => #S = n)) : ℝ) / K.choose n *
        ∑ S : Finset (Fin K), (if #S ≤ n then a ^ #S * c ^ (K - #S) else 0)
      ≤ ∑ S : Finset (Fin K), (if S ∈ F then a ^ #S * c ^ (K - #S) else 0) := by
  set μ : ℝ := (#(F.filter (fun S => #S = n)) : ℝ) / K.choose n
  have hCn : (0:ℝ) < K.choose n := by exact_mod_cast Nat.choose_pos hn
  have hmaps : ∀ S ∈ (univ : Finset (Finset (Fin K))), #S ∈ range (K + 1) := by
    intro S _; rw [mem_range]; have := card_le_univ S; simp at this; omega
  rw [mul_sum, ← sum_fiberwise_of_maps_to hmaps, ← sum_fiberwise_of_maps_to hmaps]
  apply sum_le_sum; intro m hm
  have e1 : ∑ S ∈ univ.filter (fun S : Finset (Fin K) => #S = m),
      μ * (if #S ≤ n then a ^ #S * c ^ (K - #S) else 0)
      = (K.choose m : ℝ) * (μ * (if m ≤ n then a ^ m * c ^ (K - m) else 0)) := by
    rw [sum_congr rfl (g := fun _ => μ * (if m ≤ n then a ^ m * c ^ (K - m) else 0))]
    · rw [sum_const, card_layer, nsmul_eq_mul]
    · intro S hS; rw [(mem_filter.1 hS).2]
  have e2 : ∑ S ∈ univ.filter (fun S : Finset (Fin K) => #S = m),
      (if S ∈ F then a ^ #S * c ^ (K - #S) else 0)
      = (#(F.filter (fun S => #S = m)) : ℝ) * (a ^ m * c ^ (K - m)) := by
    rw [sum_congr rfl (g := fun S => if S ∈ F then a ^ m * c ^ (K - m) else 0)]
    · rw [← sum_filter, sum_const, nsmul_eq_mul]
      have : (univ.filter (fun S : Finset (Fin K) => #S = m)).filter (fun S => S ∈ F)
          = F.filter (fun S => #S = m) := by ext S; simp [and_comm]
      rw [this]
    · intro S hS; rw [(mem_filter.1 hS).2]
  rw [e1, e2]
  have hw : 0 ≤ a ^ m * c ^ (K - m) := by positivity
  split_ifs with hmn
  · have h := down_mono F hF m n hmn hn
    have h' : (#(F.filter (fun S => #S = n)) : ℝ) * K.choose m
        ≤ #(F.filter (fun S => #S = m)) * K.choose n := by exact_mod_cast h
    have : (K.choose m : ℝ) * μ ≤ #(F.filter (fun S => #S = m)) := by
      simp only [μ]; rw [mul_div_assoc', div_le_iff₀ hCn]; linarith
    calc (K.choose m : ℝ) * (μ * (a ^ m * c ^ (K - m)))
        = ((K.choose m : ℝ) * μ) * (a ^ m * c ^ (K - m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hw
  · simp; positivity

lemma slice_from_sample {K n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (W : Finset α)
    (hn : n ≤ K) (hK : 1 ≤ K) (F : Finset (Finset (Fin K)))
    (hF : ∀ S T, S ⊆ T → T ∈ F → S ∈ F) (η : ℝ)
    (h : ∑ w : Fin K → α, (if univ.filter (fun j => w j ∈ W) ∈ F then (1:ℝ) else 0)
        ≤ η * (Fintype.card α : ℝ) ^ K)
    (hsize : (K : ℝ) * #W ≤ (n + 1) * ((Fintype.card α : ℝ) - 1)) :
    (#(F.filter (fun S => #S = n)) : ℝ) / K.choose n ≤ η * Fintype.card α := by
  set M : ℝ := (Fintype.card α : ℝ)
  set a : ℝ := (#W : ℝ)
  set c : ℝ := ((Fintype.card α - #W : ℕ) : ℝ)
  set μ : ℝ := (#(F.filter (fun S => #S = n)) : ℝ) / K.choose n
  have hW : #W ≤ Fintype.card α := card_le_univ W
  have hM1 : (1:ℝ) ≤ M := by
    have : 0 < Fintype.card α := by
      by_contra h0; push Not at h0
      have h1 : Fintype.card α = 0 := by omega
      have ha : #W = 0 := by omega
      have hM0 : M = 0 := by simp only [M, h1, Nat.cast_zero]
      have ha0 : a = 0 := by simp only [a, ha, Nat.cast_zero]
      rw [hM0, ha0] at hsize
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    simp only [M]; exact_mod_cast this
  have hLB := layer_bound F hF hn a c (by positivity) (by positivity)
  have hA := count_dec W (fun S => if S ∈ F then (1:ℝ) else 0)
  have hB := count_dec (K := K) W (fun S => if #S ≤ n then (1:ℝ) else 0)
  have eA : ∑ S : Finset (Fin K), (if S ∈ F then (1:ℝ) else 0) * (a ^ #S * c ^ (K - #S))
      = ∑ S : Finset (Fin K), (if S ∈ F then a ^ #S * c ^ (K - #S) else 0) := by
    apply sum_congr rfl; intro S _; split_ifs <;> ring
  have eB : ∑ S : Finset (Fin K), (if #S ≤ n then (1:ℝ) else 0) * (a ^ #S * c ^ (K - #S))
      = ∑ S : Finset (Fin K), (if #S ≤ n then a ^ #S * c ^ (K - #S) else 0) := by
    apply sum_congr rfl; intro S _; split_ifs <;> ring
  rw [eA] at hA; rw [eB] at hB
  rw [← hA, ← hB] at hLB
  -- lower bound on the small-size count
  have hsz := sum_card_dec (K := K) W
  have hpt : ∀ w : Fin K → α, 1 - ((univ.filter (fun j => w j ∈ W)).card : ℝ) / (n + 1)
      ≤ (if #(univ.filter (fun j => w j ∈ W)) ≤ n then (1:ℝ) else 0) := by
    intro w
    split_ifs with hc
    · have : (0:ℝ) ≤ ((univ.filter (fun j => w j ∈ W)).card : ℝ) / (n + 1) := by positivity
      linarith
    · push Not at hc
      have : ((n:ℝ) + 1) ≤ (univ.filter (fun j => w j ∈ W)).card := by exact_mod_cast hc
      rw [sub_nonpos, le_div_iff₀ (by positivity)]; linarith
  have hsum := sum_le_sum (fun w (_ : w ∈ (univ : Finset (Fin K → α))) => hpt w)
  rw [sum_sub_distrib, ← sum_div, hsz] at hsum
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  push_cast at hsum
  have hMK : M ^ K = M * M ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hMK1 : (0:ℝ) < M ^ (K - 1) := by positivity
  have hlow : M ^ (K - 1) ≤ ∑ w : Fin K → α,
      (if #(univ.filter (fun j => w j ∈ W)) ≤ n then (1:ℝ) else 0) := by
    have : (K : ℝ) * a * M ^ (K - 1) / (n + 1) ≤ (M - 1) * M ^ (K - 1) := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hsize hMK1.le
      simp only [a, M] at this ⊢; nlinarith
    have e : (M : ℝ) ^ K = M * M ^ (K - 1) := hMK
    simp only [M] at e this hsum ⊢
    nlinarith
  have hμ0 : 0 ≤ μ := by positivity
  have : μ * M ^ (K - 1) ≤ η * (M * M ^ (K - 1)) := by
    rw [← hMK]
    calc μ * M ^ (K - 1) ≤ μ * ∑ w : Fin K → α,
        (if #(univ.filter (fun j => w j ∈ W)) ≤ n then (1:ℝ) else 0) :=
          mul_le_mul_of_nonneg_left hlow hμ0
      _ ≤ _ := hLB.trans h
  have : μ ≤ η * M := by
    by_contra hc; push Not at hc
    have := mul_lt_mul_of_pos_right hc hMK1
    nlinarith
  exact this

lemma cover_exists {α : Type*} [DecidableEq α] (L : ℕ) : ∀ (k : ℕ) (s : Finset α), #s ≤ k * L →
    ∃ W : Fin k → Finset α, (∀ i, #(W i) ≤ L) ∧ ∀ x ∈ s, ∃ i, x ∈ W i := by
  intro k
  induction k with
  | zero => intro s hs; refine ⟨Fin.elim0, fun i => i.elim0, fun x hx => ?_⟩
            simp at hs; subst hs; simp at hx
  | succ k IH =>
    intro s hs
    obtain ⟨t, hts, htc⟩ := exists_subset_card_eq (s := s) (min_le_right L #s)
    have h2 : #(s \ t) ≤ k * L := by
      rw [card_sdiff_of_subset hts, htc]
      rcases le_total L #s with h | h
      · rw [min_eq_left h]; rw [Nat.succ_mul] at hs; omega
      · rw [min_eq_right h]; simp
    obtain ⟨W, hW1, hW2⟩ := IH _ h2
    refine ⟨Fin.cons t W, fun i => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp [htc]
      · simpa using hW1 j
    · by_cases hxt : x ∈ t
      · exact ⟨0, by simpa using hxt⟩
      · obtain ⟨j, hj⟩ := hW2 x (mem_sdiff.2 ⟨hx, hxt⟩)
        exact ⟨j.succ, by simpa using hj⟩

open Classical in
lemma init_density {K k : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (D : Finset α)
    (hkD : Fintype.card α ≤ k * #D) (A : Set (Finset (Fin K)))
    (hPL : OMA.S_mo_350802.PartitionLarge k A) (hUC : OMA.S_mo_350802.UpwardClosed A) :
    (Fintype.card α : ℝ) ^ K ≤
      k * ∑ w : Fin K → α, (if univ.filter (fun j => w j ∈ D) ∈ A then (1:ℝ) else 0) := by
  obtain ⟨W, hW1, hW2⟩ := cover_exists #D k (univ : Finset α) (by simpa using hkD)
  have hD : #D ≤ Fintype.card α := card_le_univ D
  choose W' hW'1 hW'2 using fun i => exists_superset_card_eq (hW1 i) hD
  have heq : ∀ i, ∑ w : Fin K → α, (if univ.filter (fun j => w j ∈ W' i) ∈ A then (1:ℝ) else 0)
      = ∑ w : Fin K → α, (if univ.filter (fun j => w j ∈ D) ∈ A then (1:ℝ) else 0) := by
    intro i
    rw [count_dec (W' i) (fun S => if S ∈ A then (1:ℝ) else 0),
      count_dec D (fun S => if S ∈ A then (1:ℝ) else 0), hW'2]
  have hpt : ∀ w : Fin K → α, (1:ℝ) ≤ ∑ i : Fin k,
      (if univ.filter (fun j => w j ∈ W' i) ∈ A then (1:ℝ) else 0) := by
    intro w
    have hex : ∀ j, ∃ i, w j ∈ W' i := by
      intro j; obtain ⟨i, hi⟩ := hW2 (w j) (mem_univ _); exact ⟨i, hW'1 i hi⟩
    choose f hf using hex
    obtain ⟨i, hi⟩ := hPL f
    have hsub : univ.filter (fun x => f x = i) ⊆ univ.filter (fun j => w j ∈ W' i) := by
      intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢; rw [← hj]; exact hf j
    have hmem := hUC hsub hi
    calc (1:ℝ) = (if univ.filter (fun j => w j ∈ W' i) ∈ A then (1:ℝ) else 0) := by
          rw [if_pos hmem]
      _ ≤ _ := single_le_sum (f := fun i => (if univ.filter (fun j => w j ∈ W' i) ∈ A then (1:ℝ) else 0))
          (fun i _ => by split_ifs <;> norm_num) (mem_univ i)
  have hsum := sum_le_sum (fun w (_ : w ∈ (univ : Finset (Fin K → α))) => hpt w)
  rw [sum_comm, sum_congr rfl (fun i _ => heq i)] at hsum
  simpa [Fintype.card_fun] using hsum

open Classical in
lemma agreement_ft (c δ ε : ℝ) (hc : 0 < c) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι], N₀ ≤ Fintype.card ι →
      ∀ A : Set (Finset ι), c * 2 ^ Fintype.card ι ≤ ∑ z : Finset ι, (if z ∈ A then (1:ℝ) else 0) →
      ∃ T : Finset ι, (#T : ℝ) < δ * Fintype.card ι ∧
        (1 - ε) * 2 ^ Fintype.card ι ≤
          ∑ z : Finset ι, (if ∃ U ∈ A, z \ T = U \ T then (1:ℝ) else 0) := by
  obtain ⟨N₀, hN₀⟩ := OMA.KKL.agreement c δ ε hc hδ hε
  refine ⟨N₀, fun ι _ _ hι A hA => ?_⟩
  set N := Fintype.card ι
  let e : ι ≃ Fin N := Fintype.equivFin ι
  have hbij : Function.Bijective (fun z : Finset ι => z.map e.toEmbedding) :=
    (Equiv.finsetCongr e).bijective
  set A₀ : Set (Finset (Fin N)) := {s | s.map e.symm.toEmbedding ∈ A}
  have hM : (0:ℝ) < 2 ^ N := by positivity
  have hA₀ : c ≤ OMA.S_mo_350802.fraction (univ : Finset (Finset (Fin N))) (fun S => S ∈ A₀) := by
    rw [OMA.KKL.frac_eq, le_div_iff₀ hM]
    rw [← hbij.sum_comp]
    refine le_of_le_of_eq hA (sum_congr rfl fun z _ => ?_)
    have : (z.map e.toEmbedding).map e.symm.toEmbedding = z := by ext x; simp
    rw [show (z.map e.toEmbedding ∈ A₀) = ((z.map e.toEmbedding).map e.symm.toEmbedding ∈ A)
      from rfl, this]
  obtain ⟨T₀, hT₀, hfr⟩ := hN₀ N hι A₀ hA₀
  refine ⟨T₀.map e.symm.toEmbedding, by simpa using hT₀, ?_⟩
  rw [OMA.KKL.frac_eq, le_div_iff₀ hM, ← hbij.sum_comp] at hfr
  refine hfr.trans (sum_le_sum fun z _ => ?_)
  split_ifs with h1 h2 h2
  · norm_num
  · exfalso; apply h2
    obtain ⟨U, hU, hUe⟩ := h1
    refine ⟨U.map e.symm.toEmbedding, hU, ?_⟩
    have := congrArg (fun s => s.map e.symm.toEmbedding) hUe
    simp only [Finset.map_sdiff] at this
    have h' : (z.map e.toEmbedding).map e.symm.toEmbedding = z := by ext x; simp
    rw [h'] at this
    exact this
  · norm_num
  · norm_num

def cubeDec {K b : ℕ} (z : Finset (Fin K × Bool × Fin b)) :
    Fin K → Finset (Fin b) × Finset (Fin b) :=
  fun j => (univ.filter (fun t => (j, false, t) ∈ z), univ.filter (fun t => (j, true, t) ∈ z))

lemma cubeDec_bij {K b : ℕ} : Function.Bijective (cubeDec (K := K) (b := b)) := by
  constructor
  · intro z₁ z₂ h
    ext ⟨j, β, t⟩
    have := congrFun h j
    simp only [cubeDec, Prod.mk.injEq] at this
    cases β
    · have := congrArg (fun s => t ∈ s) this.1; simpa using this
    · have := congrArg (fun s => t ∈ s) this.2; simpa using this
  · intro w
    refine ⟨univ.filter (fun p : Fin K × Bool × Fin b =>
      p.2.2 ∈ (if p.2.1 then (w p.1).2 else (w p.1).1)), ?_⟩
    funext j
    simp only [cubeDec]
    ext t <;> simp

lemma cubeDec_agree {K b : ℕ} (z U T : Finset (Fin K × Bool × Fin b)) (h : z \ T = U \ T)
    (j : Fin K) (hj : j ∉ T.image Prod.fst) : cubeDec z j = cubeDec U j := by
  have key : ∀ β t, ((j, β, t) ∈ z ↔ (j, β, t) ∈ U) := by
    intro β t
    have hT : (j, β, t) ∉ T := fun hm => hj (mem_image.2 ⟨_, hm, rfl⟩)
    have := congrArg (fun s => (j, β, t) ∈ s) h
    simpa [hT] using this
  simp only [cubeDec, Prod.mk.injEq]
  constructor <;> ext t <;> simp [key]

lemma pick_y {Y : Type*} [Fintype Y] [Nonempty Y] (f g : Y → ℝ) (hf0 : ∀ y, 0 ≤ f y)
    (hg0 : ∀ y, 0 ≤ g y) (P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q)
    (hf : ∑ y, f y ≤ P * Fintype.card Y / 3) (hg : ∑ y, g y ≤ Q * Fintype.card Y / 3) :
    ∃ y, f y ≤ P ∧ g y ≤ Q := by
  by_contra hc
  push Not at hc
  have hpt : ∀ y, (1:ℝ) < f y / P + g y / Q := by
    intro y
    by_cases h : f y ≤ P
    · have := hc y h
      have : 1 < g y / Q := by rw [lt_div_iff₀ hQ]; linarith
      have : 0 ≤ f y / P := div_nonneg (hf0 y) hP.le
      linarith
    · push Not at h
      have : 1 < f y / P := by rw [lt_div_iff₀ hP]; linarith
      have : 0 ≤ g y / Q := div_nonneg (hg0 y) hQ.le
      linarith
  have hs := sum_lt_sum_of_nonempty (univ_nonempty (α := Y)) (fun y _ => hpt y)
  rw [sum_add_distrib, ← sum_div, ← sum_div] at hs
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hs
  have h1 : (∑ y, f y) / P ≤ Fintype.card Y / 3 := by
    rw [div_le_iff₀ hP]; linarith
  have h2 : (∑ y, g y) / Q ≤ Fintype.card Y / 3 := by
    rw [div_le_iff₀ hQ]; linarith
  have : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  linarith

lemma size_aux (K n a M k : ℕ) (hK : K = k * n) (hka : k * a ≤ M - 1) (hM : 1 ≤ M) :
    (K : ℝ) * a ≤ (n + 1) * ((M : ℝ) - 1) := by
  have h : K * a ≤ (n + 1) * (M - 1) := by
    subst hK
    calc k * n * a = n * (k * a) := by ring
      _ ≤ n * (M - 1) := Nat.mul_le_mul_left n hka
      _ ≤ (n + 1) * (M - 1) := Nat.mul_le_mul_right _ (Nat.le_succ n)
  have h2 : ((K * a : ℕ) : ℝ) ≤ (((n + 1) * (M - 1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast [Nat.cast_sub hM] at h2
  linarith

lemma r_aux (x K M δ : ℝ) (hδ : 0 < δ) (hK : 0 ≤ K) (hM : 12 / δ ≤ M) (hx : x ≤ 6 * K / M) :
    x ≤ δ * K / 2 := by
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have h12 : 12 ≤ δ * M := by rw [div_le_iff₀ hδ] at hM; linarith
  have : 6 * K / M ≤ δ * K / 2 := by
    rw [div_le_iff₀ hM0]; nlinarith
  linarith

open Classical in
lemma partition_finish {K n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (Qw : Finset α)
    (A : Set (Finset (Fin K))) (hUC : OMA.S_mo_350802.UpwardClosed A)
    (hKn : n ≤ K) (hK1 : 1 ≤ K) (δ ε : ℝ) (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hε : 0 < ε)
    (hsize : (K : ℝ) * #Qw ≤ (n + 1) * ((Fintype.card α : ℝ) - 1))
    (R T1 : Finset (Fin K))
    (hy1 : ∑ x : Fin K → α, (if univ.filter (fun j => x j ∈ Qw) ∪ R ∪ T1 ∈ A then (0:ℝ) else 1)
      ≤ (ε / Fintype.card α) * (Fintype.card α : ℝ) ^ K)
    (hRc : (#R : ℝ) ≤ δ * K / 2) (hT1c : (#T1 : ℝ) < δ * K / 4) :
    ∃ T : Finset (Fin K), T.card = ⌊δ * ((K : ℕ) : ℝ)⌋₊ ∧
      1 - ε ≤ OMA.S_mo_350802.fraction (Finset.univ.powersetCard n) (fun S => S ∪ T ∈ A) := by
  set F : Finset (Finset (Fin K)) := univ.filter (fun S => S ∪ R ∪ T1 ∉ A) with hFdef
  have hFdown : ∀ S S', S ⊆ S' → S' ∈ F → S ∈ F := by
    intro S S' hSS' hS'
    simp only [F, mem_filter, mem_univ, true_and] at hS' ⊢
    intro hS; apply hS'
    exact hUC (union_subset_union (union_subset_union hSS' (subset_refl _)) (subset_refl _)) hS
  have hMpos : (0:ℝ) < Fintype.card α := by
    by_contra h0; push Not at h0
    have : (Fintype.card α : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
    rw [this] at hsize
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have : (0:ℝ) ≤ #Qw := Nat.cast_nonneg _
    have : (1:ℝ) ≤ K := by exact_mod_cast hK1
    nlinarith
  have hslice := slice_from_sample (K := K) (n := n) Qw hKn hK1 F hFdown (ε / Fintype.card α)
    (by
      refine le_trans (le_of_eq ?_) hy1
      apply sum_congr rfl; intro x _
      simp only [F, mem_filter, mem_univ, true_and]
      split_ifs <;> simp_all) hsize
  have hεM : ε / Fintype.card α * (Fintype.card α : ℝ) = ε := by
    field_simp
  rw [hεM] at hslice
  have hKr : (0:ℝ) < K := by exact_mod_cast hK1
  have hR0c : (#(R ∪ T1) : ℝ) < δ * K := by
    have h1 : #(R ∪ T1) ≤ #R + #T1 := card_union_le _ _
    have h2 : (#(R ∪ T1) : ℝ) ≤ #R + #T1 := by exact_mod_cast h1
    nlinarith
  have hfloorK : ⌊δ * ((K : ℕ) : ℝ)⌋₊ ≤ K := by
    apply Nat.floor_le_of_le
    nlinarith
  have hR0fl : #(R ∪ T1) ≤ ⌊δ * ((K : ℕ) : ℝ)⌋₊ := Nat.le_floor hR0c.le
  obtain ⟨T', hRT', hT'c⟩ := exists_superset_card_eq hR0fl (by simpa using hfloorK)
  refine ⟨T', hT'c, ?_⟩
  have hCn : (0:ℝ) < K.choose n := by exact_mod_cast Nat.choose_pos hKn
  unfold OMA.S_mo_350802.fraction
  rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [le_div_iff₀ hCn]
  have hlay : F.filter (fun S => #S = n) = (powersetCard n univ).filter (fun S => S ∪ R ∪ T1 ∉ A) := by
    ext S; simp [F, mem_powersetCard, and_comm]
  rw [hlay, div_le_iff₀ hCn] at hslice
  have hsplit2 := card_filter_add_card_filter_not (s := powersetCard n (univ : Finset (Fin K)))
    (fun S => S ∪ T' ∈ A)
  rw [card_powersetCard, card_univ, Fintype.card_fin] at hsplit2
  have hsub : (powersetCard n univ).filter (fun S => ¬ (S ∪ T' ∈ A))
      ⊆ (powersetCard n univ).filter (fun S => S ∪ R ∪ T1 ∉ A) := by
    intro S hS
    simp only [mem_filter] at hS ⊢
    refine ⟨hS.1, fun h => hS.2 (hUC ?_ h)⟩
    rw [union_assoc]; exact union_subset_union (subset_refl _) hRT'
  have h3 := card_le_card hsub
  have h3' : ((#((powersetCard n univ).filter (fun S => ¬ (S ∪ T' ∈ A))) : ℕ) : ℝ)
      ≤ #((powersetCard n univ).filter (fun S => S ∪ R ∪ T1 ∉ A)) := by exact_mod_cast h3
  have h4 : ((#((powersetCard n univ).filter (fun S => S ∪ T' ∈ A)) : ℕ) : ℝ)
      + #((powersetCard n univ).filter (fun S => ¬ (S ∪ T' ∈ A))) = K.choose n := by
    exact_mod_cast hsplit2
  nlinarith


open Classical in
lemma partition_core (k : ℕ) (hk2 : 2 ≤ k) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (ε : ℝ) (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ A : Set (Finset (Fin (k * n))), OMA.S_mo_350802.PartitionLarge k A →
        OMA.S_mo_350802.UpwardClosed A →
        ∃ T : Finset (Fin (k * n)), T.card = ⌊δ * ((k * n : ℕ) : ℝ)⌋₊ ∧
          1 - ε ≤ OMA.S_mo_350802.fraction (Finset.univ.powersetCard n)
            (fun S => S ∪ T ∈ A) := by
  set b : ℕ := ⌈12 / δ⌉₊ + 2 with hb
  set M : ℕ := 2 ^ b with hMdef
  have hbM : b < M := Nat.lt_two_pow_self
  have hM2 : 2 ≤ M := by omega
  have hM12 : 12 / δ ≤ (M : ℝ) := by
    have h1 := Nat.le_ceil (12 / δ)
    have h2 : ((⌈12 / δ⌉₊ : ℕ) : ℝ) ≤ M := by exact_mod_cast (show ⌈12 / δ⌉₊ ≤ M by omega)
    linarith
  set a : ℕ := (M - 1) / k with ha
  have hka : k * a ≤ M - 1 := Nat.mul_div_le (M - 1) k
  have hka2 : M ≤ k * a + k := by
    have h1 := Nat.div_add_mod (M - 1) k
    have h2 := Nat.mod_lt (M - 1) (show 0 < k by omega)
    rw [← ha] at h1; omega
  have hcardβ : Fintype.card (Finset (Fin b)) = M := by simp [M]
  have haM : a ≤ M := by
    have : a ≤ k * a := Nat.le_mul_of_pos_left a (by omega)
    omega
  obtain ⟨Qw, -, hQw⟩ := exists_subset_card_eq
    (s := (univ : Finset (Finset (Fin b)))) (n := a) (by rw [card_univ, hcardβ]; exact haM)
  obtain ⟨Rw, -, hRw⟩ := exists_subset_card_eq
    (s := (univ : Finset (Finset (Fin b)))) (n := 2) (by rw [card_univ, hcardβ]; exact hM2)
  set D : Finset (Finset (Fin b) × Finset (Fin b)) := Qw ×ˢ univ ∪ univ ×ˢ Rw with hD
  have hDc : #D + (M - a) * (M - 2) = M * M := by
    have e : Dᶜ = (univ \ Qw) ×ˢ (univ \ Rw) := by
      ext ⟨u, v⟩; simp [D]
    have h1 := card_compl D
    rw [e, card_product, card_univ_sdiff, card_univ_sdiff, hQw, hRw, hcardβ] at h1
    simp only [Fintype.card_prod, hcardβ] at h1
    have h2 : #D ≤ M * M := by
      have := card_le_univ D; simpa [Fintype.card_prod, hcardβ] using this
    rw [h1]; omega
  have hkD : Fintype.card (Finset (Fin b) × Finset (Fin b)) ≤ k * #D := by
    simp only [Fintype.card_prod, hcardβ]
    obtain ⟨x, hx⟩ : ∃ x, M = x + a := ⟨M - a, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y, M = y + 2 := ⟨M - 2, by omega⟩
    have e1 : M - a = x := by omega
    have e2 : M - 2 = y := by omega
    rw [e1, e2] at hDc
    have h3 : k * x + M ≤ k * M + k := by
      rw [hx] at hka2 ⊢; nlinarith
    zify at hDc h3 hk2 hx hy ⊢
    have h4 := mul_le_mul_of_nonneg_right h3 (show (0:ℤ) ≤ y by positivity)
    have h5 : (k:ℤ) * #D = k * M * M - k * x * y := by linear_combination (k:ℤ) * hDc
    have h6 : (0:ℤ) ≤ (k - 2) * M + 2 * k := by nlinarith
    have hyM : (y:ℤ) = M - 2 := by linarith
    rw [hyM] at h4 h5
    nlinarith
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hMpos : (0:ℝ) < M := by positivity
  set ε' : ℝ := ε / (3 * M) with hε'
  set δ' : ℝ := δ / (8 * b) with hδ'
  obtain ⟨N₀, hN₀⟩ := agreement_ft (1 / k) δ' ε' (by positivity) (by positivity) (by positivity)
  refine ⟨N₀ + 1, fun n hn => ?_⟩
  set K : ℕ := k * n with hK
  intro A hPL hUC
  have hKn : n ≤ K := Nat.le_mul_of_pos_left n (by omega)
  have hK1 : 1 ≤ K := by omega
  have hcard : Fintype.card (Fin K × Bool × Fin b) = K * (2 * b) := by
    simp [Fintype.card_prod]
  have hpow : (2:ℝ) ^ (K * (2 * b)) = ((M * M : ℕ) : ℝ) ^ K := by
    rw [mul_comm K, pow_mul]; push_cast; simp only [M]; push_cast; ring
  let decD : (Fin K → Finset (Fin b) × Finset (Fin b)) → Finset (Fin K) :=
    fun w => univ.filter (fun j => w j ∈ D)
  set A' : Set (Finset (Fin K × Bool × Fin b)) := {z | decD (cubeDec z) ∈ A} with hA'
  have hInit := init_density D hkD A hPL hUC
  simp only [Fintype.card_prod, hcardβ] at hInit
  have hdens : 1 / (k:ℝ) * 2 ^ Fintype.card (Fin K × Bool × Fin b)
      ≤ ∑ z : Finset (Fin K × Bool × Fin b), (if z ∈ A' then (1:ℝ) else 0) := by
    have e := cubeDec_bij.sum_comp (fun w : Fin K → Finset (Fin b) × Finset (Fin b) =>
      if decD w ∈ A then (1:ℝ) else 0)
    have e2 : ∑ z : Finset (Fin K × Bool × Fin b), (if z ∈ A' then (1:ℝ) else 0)
        = ∑ z : Finset (Fin K × Bool × Fin b), (if decD (cubeDec z) ∈ A then (1:ℝ) else 0) := rfl
    rw [e2, e, hcard, hpow]
    have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk0]
    have h' : ((M * M : ℕ) : ℝ) ^ K ≤ k * ∑ w, if decD w ∈ A then (1:ℝ) else 0 := hInit
    linarith
  obtain ⟨T, hT, hfr⟩ := hN₀ (Fin K × Bool × Fin b)
    (by rw [hcard]; exact le_trans (by omega) (Nat.le_mul_of_pos_right K (by omega))) A' hdens
  set T1 : Finset (Fin K) := T.image Prod.fst with hT1
  have hclose : ∀ z, (∃ U ∈ A', z \ T = U \ T) → decD (cubeDec z) ∪ T1 ∈ A := by
    rintro z ⟨U, hU, hzU⟩
    apply hUC _ hU
    intro j hj
    by_cases hjT : j ∈ T1
    · exact mem_union_right _ hjT
    · apply mem_union_left
      have := cubeDec_agree z U T hzU j hjT
      simp only [decD, mem_filter, mem_univ, true_and] at hj ⊢
      rw [this]; exact hj
  set P : ℝ := ((M * M : ℕ) : ℝ) ^ K with hP
  have hfail : ∑ w : Fin K → Finset (Fin b) × Finset (Fin b),
      (if decD w ∪ T1 ∈ A then (0:ℝ) else 1) ≤ ε' * P := by
    rw [hcard, hpow] at hfr
    have h1 : ∑ z : Finset (Fin K × Bool × Fin b), (if ∃ U ∈ A', z \ T = U \ T then (1:ℝ) else 0)
        ≤ ∑ w : Fin K → Finset (Fin b) × Finset (Fin b), (if decD w ∪ T1 ∈ A then (1:ℝ) else 0) := by
      rw [← cubeDec_bij.sum_comp (fun w => if decD w ∪ T1 ∈ A then (1:ℝ) else 0)]
      apply sum_le_sum; intro z _
      split_ifs with h1 h2
      · norm_num
      · exact absurd (hclose z h1) h2
      · norm_num
      · norm_num
    have h2 : ∑ w : Fin K → Finset (Fin b) × Finset (Fin b),
        ((if decD w ∪ T1 ∈ A then (1:ℝ) else 0) + (if decD w ∪ T1 ∈ A then (0:ℝ) else 1)) = P := by
      rw [sum_congr rfl (g := fun _ => (1:ℝ))]
      · simp [P, hcardβ]
      · intro w _; split_ifs <;> norm_num
    rw [sum_add_distrib] at h2
    linarith
  have hsplit : ∀ G : (Fin K → Finset (Fin b) × Finset (Fin b)) → ℝ,
      ∑ w, G w = ∑ y : Fin K → Finset (Fin b), ∑ x : Fin K → Finset (Fin b),
        G (fun j => (x j, y j)) := by
    intro G
    rw [← (Equiv.arrowProdEquivProdArrow (Fin K) (fun _ => Finset (Fin b))
      (fun _ => Finset (Fin b))).symm.bijective.sum_comp, Fintype.sum_prod_type, sum_comm]
    rfl
  let decQ : (Fin K → Finset (Fin b)) → Finset (Fin K) := fun x => univ.filter (fun j => x j ∈ Qw)
  let decR : (Fin K → Finset (Fin b)) → Finset (Fin K) := fun y => univ.filter (fun j => y j ∈ Rw)
  have hdecD : ∀ x y : Fin K → Finset (Fin b), decD (fun j => (x j, y j)) = decQ x ∪ decR y := by
    intro x y; ext j; simp [decD, decQ, decR, D]
  set f : (Fin K → Finset (Fin b)) → ℝ := fun y => ∑ x : Fin K → Finset (Fin b),
    (if decQ x ∪ decR y ∪ T1 ∈ A then (0:ℝ) else 1) with hf
  set g : (Fin K → Finset (Fin b)) → ℝ := fun y => ((decR y).card : ℝ) with hg
  have hMK : (M:ℝ) ^ K = M * M ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
  have hcardY : Fintype.card (Fin K → Finset (Fin b)) = M ^ K := by
    simp [hcardβ]
  have hsf : ∑ y, f y ≤ (3 * ε' * M ^ K) * Fintype.card (Fin K → Finset (Fin b)) / 3 := by
    rw [hsplit] at hfail
    simp only [hdecD] at hfail
    rw [hcardY]; push_cast
    have : P = (M:ℝ) ^ K * M ^ K := by simp only [P]; push_cast; ring
    rw [this] at hfail
    simp only [f]; linarith
  have hsg : ∑ y, g y ≤ (6 * K / M) * Fintype.card (Fin K → Finset (Fin b)) / 3 := by
    have := sum_card_dec (K := K) Rw
    rw [hRw, hcardβ] at this
    simp only [g, decR]; rw [this, hcardY]; push_cast
    rw [hMK]
    have e : 6 * (K:ℝ) / M * (M * M ^ (K - 1)) / 3 = K * 2 * M ^ (K - 1) := by
      field_simp; ring
    rw [e]
  have hf0 : ∀ y, 0 ≤ f y := fun y => sum_nonneg fun x _ => by
    split_ifs
    · exact le_refl _
    · exact zero_le_one
  have hg0 : ∀ y, 0 ≤ g y := fun y => Nat.cast_nonneg _
  have hP0 : (0:ℝ) < 3 * ε' * M ^ K := by positivity
  have hQ0 : (0:ℝ) < 6 * K / M := by
    have : (0:ℝ) < K := by exact_mod_cast hK1
    positivity
  obtain ⟨y, hy1, hy2⟩ := pick_y f g hf0 hg0 _ _ hP0 hQ0 hsf hsg
  refine partition_finish Qw A hUC hKn hK1 δ ε hδ hδ2 hε ?_ (decR y) T1 ?_ ?_ ?_
  · rw [hcardβ, hQw]
    exact size_aux K n a M k hK hka (by omega)
  · rw [hcardβ]
    have e : 3 * ε' * (M:ℝ) ^ K = ε / M * (M:ℝ) ^ K := by
      simp only [ε']; field_simp
    rw [← e]
    exact hy1
  · exact r_aux _ _ _ δ hδ (Nat.cast_nonneg _) hM12 hy2
  · have h1 : #T1 ≤ #T := card_image_le
    have h2 : (#T1 : ℝ) ≤ #T := by exact_mod_cast h1
    rw [hcard] at hT
    have e : δ' * ((K * (2 * b) : ℕ) : ℝ) = δ * K / 4 := by
      simp only [δ']; push_cast; field_simp; ring
    linarith

end OMA.PART


theorem OMA.solution : type_of% @OMA.S_mo_350802.main := by
  classical
  refine ⟨?_, OMA.KKL.agreement⟩
  intro k δ hk hδ hδ2 ε hε
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · obtain rfl : k = 1 := by omega
    refine ⟨0, fun n _ A hPL hUC => ?_⟩
    obtain ⟨i, hi⟩ := hPL (fun _ => 0)
    have hu : (Finset.univ : Finset (Fin (1 * n))) ∈ A := by
      have : Finset.univ.filter (fun x : Fin (1 * n) => (fun _ => (0 : Fin 1)) x = i) = Finset.univ := by
        ext x; simp [Subsingleton.elim (0 : Fin 1) i]
      rwa [this] at hi
    have hfl : ⌊δ * ((1 * n : ℕ) : ℝ)⌋₊ ≤ (Finset.univ : Finset (Fin (1 * n))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      apply Nat.floor_le_of_le
      push_cast; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq hfl
    refine ⟨T, hT, ?_⟩
    unfold OMA.S_mo_350802.fraction
    have : (Finset.univ.powersetCard n).filter (fun S : Finset (Fin (1 * n)) => S ∪ T ∈ A)
        = Finset.univ.powersetCard n := by
      apply Finset.filter_true_of_mem
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hS.2])
      rw [hSu]; exact hUC Finset.subset_union_left hu
    rw [this, div_self]
    · linarith
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (Nat.choose_pos (by simp)).ne'
  · exact OMA.PART.partition_core k hk2 δ hδ hδ2 ε hε
