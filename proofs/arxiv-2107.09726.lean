import OMAStatements.S_arxiv_2107_09726

open OMA.S_arxiv_2107_09726 MvPolynomial

private def NonnegPoly {n : ℕ} (p : TreePoly n) : Prop :=
  ∀ m : Degree n →₀ ℕ, 0 ≤ coeff m p

private lemma nonneg_zero {n : ℕ} : NonnegPoly (0 : TreePoly n) := fun m => by simp

private lemma nonneg_one {n : ℕ} : NonnegPoly (1 : TreePoly n) := fun m => by
  rw [coeff_one]; split_ifs <;> norm_num

private lemma nonneg_X {n : ℕ} (j : Degree n) : NonnegPoly (X j : TreePoly n) := fun m => by
  rw [coeff_X']; split_ifs <;> norm_num

private lemma nonneg_natCast {n : ℕ} (k : ℕ) : NonnegPoly (k : TreePoly n) := by
  induction k with
  | zero => simpa using (nonneg_zero (n := n))
  | succ k ih =>
    intro m
    rw [Nat.cast_succ, coeff_add]
    exact add_nonneg (ih m) (nonneg_one m)

private lemma nonneg_add {n : ℕ} {p q : TreePoly n} (hp : NonnegPoly p) (hq : NonnegPoly q) :
    NonnegPoly (p + q) := fun m => by
  rw [coeff_add]; exact add_nonneg (hp m) (hq m)

private lemma nonneg_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → TreePoly n)
    (hf : ∀ i ∈ s, NonnegPoly (f i)) : NonnegPoly (∑ i ∈ s, f i) := fun m => by
  rw [coeff_sum]; exact Finset.sum_nonneg (fun i hi => hf i hi m)

private lemma nonneg_mul {n : ℕ} {p q : TreePoly n} (hp : NonnegPoly p) (hq : NonnegPoly q) :
    NonnegPoly (p * q) := fun m => by
  rw [coeff_mul]; exact Finset.sum_nonneg (fun x _ => mul_nonneg (hp x.1) (hq x.2))

private lemma nonneg_pow {n : ℕ} {p : TreePoly n} (hp : NonnegPoly p) (k : ℕ) :
    NonnegPoly (p ^ k) := by
  induction k with
  | zero => simpa using (nonneg_one (n := n))
  | succ k ih => rw [pow_succ]; exact nonneg_mul ih hp

private lemma nonneg_pderiv {n : ℕ} (i : Degree n) {p : TreePoly n} (hp : NonnegPoly p) :
    NonnegPoly (pderiv i p) := fun m => by
  rw [coeff_pderiv]
  exact mul_nonneg (hp _) (by positivity)

private lemma nonneg_mark {n : ℕ} (d : List (Degree n)) {p : TreePoly n} (hp : NonnegPoly p) :
    NonnegPoly (mark d p) := by
  induction d generalizing p with
  | nil => exact hp
  | cons i rest ih =>
    unfold mark at ih ⊢
    rw [List.foldl_cons]
    exact ih (nonneg_pderiv i hp)

private lemma nonneg_pow_sub {n : ℕ} {p q : TreePoly n} (hp : NonnegPoly p)
    (hsub : NonnegPoly (q - p)) (k : ℕ) :
    NonnegPoly (q ^ k - p ^ k) := by
  have hq : NonnegPoly q := by
    have : q = p + (q - p) := by ring
    rw [this]; exact nonneg_add hp hsub
  induction k with
  | zero => simpa using (nonneg_zero (n := n))
  | succ k ih =>
    have heq : q ^ (k + 1) - p ^ (k + 1) = q * (q ^ k - p ^ k) + (q - p) * p ^ k := by ring
    rw [heq]
    exact nonneg_add (nonneg_mul hq ih) (nonneg_mul hsub (nonneg_pow hp k))

private lemma trees_nonneg (n H : ℕ) : NonnegPoly (trees n H) := by
  induction H with
  | zero => exact nonneg_zero
  | succ h ih =>
    unfold trees
    exact nonneg_sum Finset.univ _ (fun j _ => nonneg_mul (nonneg_X j) (nonneg_pow ih j.val))

private lemma trees_step_nonneg (n h : ℕ) : NonnegPoly (trees n (h + 1) - trees n h) := by
  induction h with
  | zero => simpa [trees] using trees_nonneg n 1
  | succ h ih =>
    have heq : trees n (h + 2) - trees n (h + 1) =
        ∑ j : Degree n, X j * (trees n (h + 1) ^ j.val - trees n h ^ j.val) := by
      simp only [trees, ← Finset.sum_sub_distrib, mul_sub]
    rw [heq]
    exact nonneg_sum Finset.univ _ (fun j _ =>
      nonneg_mul (nonneg_X j) (nonneg_pow_sub (trees_nonneg n h) ih j.val))

private lemma trees_mono_nonneg (n : ℕ) {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    NonnegPoly (trees n h₂ - trees n h₁) := by
  induction hle with
  | refl => simpa using (nonneg_zero (n := n))
  | @step m _ ih =>
    have heq : trees n (m + 1) - trees n h₁ = (trees n (m + 1) - trees n m) + (trees n m - trees n h₁) := by
      ring
    rw [heq]
    exact nonneg_add (trees_step_nonneg n m) ih

private lemma pderiv_pow_eq {n : ℕ} (i : Degree n) (p : TreePoly n) (k : ℕ) :
    pderiv i (p ^ k) = (k : TreePoly n) * p ^ (k - 1) * pderiv i p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Derivation.leibniz, ih]
    cases k with
    | zero => simp
    | succ k =>
      have : p ^ (k + 1) = p ^ k * p := pow_succ p k
      simp only [Nat.add_sub_cancel, Nat.cast_succ, this]
      ring

private noncomputable def S (n h : ℕ) : TreePoly n :=
  ∑ j : Degree n, X j * (j.val : TreePoly n) * trees n h ^ (j.val - 1)

private noncomputable def S' (n h : ℕ) : TreePoly n :=
  ∑ j : Degree n, X j * (j.val : TreePoly n) * ((j.val - 1 : ℕ) : TreePoly n) * trees n h ^ (j.val - 2)

private lemma S_nonneg (n h : ℕ) : NonnegPoly (S n h) :=
  nonneg_sum Finset.univ _ (fun j _ =>
    nonneg_mul (nonneg_mul (nonneg_X j) (nonneg_natCast j.val))
      (nonneg_pow (trees_nonneg n h) (j.val - 1)))

private lemma S'_nonneg (n h : ℕ) : NonnegPoly (S' n h) :=
  nonneg_sum Finset.univ _ (fun j _ =>
    nonneg_mul
      (nonneg_mul (nonneg_mul (nonneg_X j) (nonneg_natCast j.val)) (nonneg_natCast (j.val - 1)))
      (nonneg_pow (trees_nonneg n h) (j.val - 2)))

private lemma pderiv_trees_succ (n h : ℕ) (i : Degree n) :
    pderiv i (trees n (h + 1)) = trees n h ^ i.val + S n h * pderiv i (trees n h) := by
  have hdef : trees n (h + 1) = ∑ j : Degree n, X j * trees n h ^ j.val := rfl
  rw [hdef]
  unfold S
  rw [map_sum, Finset.sum_mul]
  have hterm : ∀ j : Degree n,
      pderiv i (X j * trees n h ^ j.val) =
        (if j = i then trees n h ^ i.val else 0) +
          X j * (j.val : TreePoly n) * trees n h ^ (j.val - 1) * pderiv i (trees n h) := by
    intro j
    rw [Derivation.leibniz, pderiv_X, pderiv_pow_eq]
    by_cases hji : j = i
    · subst hji; simp [Pi.single_eq_same]; ring
    · simp [Pi.single_eq_of_ne hji, hji]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma pderiv_S (n h : ℕ) (u : Degree n) :
    pderiv u (S n h) = (u.val : TreePoly n) * trees n h ^ (u.val - 1) + S' n h * pderiv u (trees n h) := by
  unfold S S'
  rw [map_sum, Finset.sum_mul]
  have hterm : ∀ j : Degree n,
      pderiv u (X j * (j.val : TreePoly n) * trees n h ^ (j.val - 1)) =
        (if j = u then (u.val : TreePoly n) * trees n h ^ (u.val - 1) else 0) +
          X j * (j.val : TreePoly n) * ((j.val - 1 : ℕ) : TreePoly n) *
            trees n h ^ (j.val - 2) * pderiv u (trees n h) := by
    intro j
    rw [mul_assoc, Derivation.leibniz, pderiv_X, Derivation.leibniz,
      show (j.val : TreePoly n) = C (j.val : ℤ) by simp, pderiv_C,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      pderiv_pow_eq, Nat.sub_sub]
    by_cases hju : j = u
    · subst hju; simp [Pi.single_eq_same]; ring
    · simp [Pi.single_eq_of_ne hju, hju]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma pderiv_pderiv_trees_succ (n h : ℕ) (u v : Degree n) :
    pderiv u (pderiv v (trees n (h + 1))) =
      (v.val : TreePoly n) * trees n h ^ (v.val - 1) * pderiv u (trees n h) +
      (u.val : TreePoly n) * trees n h ^ (u.val - 1) * pderiv v (trees n h) +
      S' n h * (pderiv u (trees n h) * pderiv v (trees n h)) +
      S n h * pderiv u (pderiv v (trees n h)) := by
  rw [pderiv_trees_succ, map_add, pderiv_pow_eq, Derivation.leibniz, pderiv_S]
  ring

private noncomputable def W (n : ℕ) : ℕ → ℕ → TreePoly n
  | 0, _ => 0
  | h + 1, m => if m = h then 1 else S n h * W n h m

private lemma W_nonneg (n H m : ℕ) : NonnegPoly (W n H m) := by
  induction H with
  | zero => exact nonneg_zero
  | succ h ih =>
    unfold W
    split_ifs
    · exact nonneg_one
    · exact nonneg_mul (S_nonneg n h) ih

private lemma pderiv_trees_eq_sum (n H : ℕ) (i : Degree n) :
    pderiv i (trees n H) = ∑ m ∈ Finset.range H, W n H m * trees n m ^ i.val := by
  induction H with
  | zero => simp [trees]
  | succ h ih =>
    rw [pderiv_trees_succ, ih, Finset.sum_range_succ, Finset.mul_sum]
    have hlast : W n (h + 1) h * trees n h ^ i.val = trees n h ^ i.val := by
      simp [W]
    have hrest : ∑ m ∈ Finset.range h, W n (h + 1) m * trees n m ^ i.val =
        ∑ m ∈ Finset.range h, S n h * (W n h m * trees n m ^ i.val) := by
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hne : m ≠ h := ne_of_lt (Finset.mem_range.mp hm)
      simp [W, hne, mul_assoc]
    rw [hlast, hrest, add_comm]

private lemma pderiv_le_pow_mul_pderiv_zero (n H : ℕ) (i : Degree n) :
    NonnegPoly (trees n H ^ i.val * pderiv 0 (trees n H) - pderiv i (trees n H)) := by
  rw [pderiv_trees_eq_sum n H 0, pderiv_trees_eq_sum n H i, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine nonneg_sum (Finset.range H) _ (fun m hm => ?_)
  have hle : m ≤ H := le_of_lt (Finset.mem_range.mp hm)
  have h0 : (0 : Degree n).val = 0 := rfl
  have heq : trees n H ^ i.val * (W n H m * trees n m ^ (0 : Degree n).val) -
      W n H m * trees n m ^ i.val =
      W n H m * (trees n H ^ i.val - trees n m ^ i.val) := by
    rw [h0, pow_zero, mul_one]; ring
  rw [heq]
  exact nonneg_mul (W_nonneg n H m) (nonneg_pow_sub (trees_nonneg n m) (trees_mono_nonneg n hle) i.val)

private lemma chebyshev_pderiv (n H : ℕ) {a b c : Degree n} (hc : c.val = a.val + b.val) :
    NonnegPoly (pderiv c (trees n H) * pderiv 0 (trees n H) -
      pderiv a (trees n H) * pderiv b (trees n H)) := by
  have h2 : NonnegPoly (2 * (pderiv c (trees n H) * pderiv 0 (trees n H) -
      pderiv a (trees n H) * pderiv b (trees n H))) := by
    have h0 : (0 : Degree n).val = 0 := rfl
    have heq : 2 * (pderiv c (trees n H) * pderiv 0 (trees n H) -
        pderiv a (trees n H) * pderiv b (trees n H)) =
        ∑ m ∈ Finset.range H, ∑ k ∈ Finset.range H,
          W n H m * W n H k *
            ((trees n m ^ a.val - trees n k ^ a.val) * (trees n m ^ b.val - trees n k ^ b.val)) := by
      rw [pderiv_trees_eq_sum n H c, pderiv_trees_eq_sum n H 0,
          pderiv_trees_eq_sum n H a, pderiv_trees_eq_sum n H b]
      simp only [h0, pow_zero, mul_one, hc, pow_add]
      have hexp : ∀ m k : ℕ,
          W n H m * W n H k *
            ((trees n m ^ a.val - trees n k ^ a.val) * (trees n m ^ b.val - trees n k ^ b.val)) =
          (W n H m * (trees n m ^ a.val * trees n m ^ b.val)) * W n H k +
          W n H m * (W n H k * (trees n k ^ a.val * trees n k ^ b.val)) -
          (W n H m * trees n m ^ a.val) * (W n H k * trees n k ^ b.val) -
          (W n H m * trees n m ^ b.val) * (W n H k * trees n k ^ a.val) := fun m k => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have s1 : (∑ m ∈ Finset.range H, ∑ k ∈ Finset.range H,
            W n H m * (trees n m ^ a.val * trees n m ^ b.val) * W n H k) =
          (∑ m ∈ Finset.range H, W n H m * (trees n m ^ a.val * trees n m ^ b.val)) *
            (∑ k ∈ Finset.range H, W n H k) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => ?_; rw [Finset.mul_sum]
      have s2 : (∑ m ∈ Finset.range H, ∑ k ∈ Finset.range H,
            W n H m * (W n H k * (trees n k ^ a.val * trees n k ^ b.val))) =
          (∑ m ∈ Finset.range H, W n H m) *
            (∑ k ∈ Finset.range H, W n H k * (trees n k ^ a.val * trees n k ^ b.val)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => ?_; rw [Finset.mul_sum]
      have s3 : (∑ m ∈ Finset.range H, ∑ k ∈ Finset.range H,
            (W n H m * trees n m ^ a.val) * (W n H k * trees n k ^ b.val)) =
          (∑ m ∈ Finset.range H, W n H m * trees n m ^ a.val) *
            (∑ k ∈ Finset.range H, W n H k * trees n k ^ b.val) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => ?_; rw [Finset.mul_sum]
      have s4 : (∑ m ∈ Finset.range H, ∑ k ∈ Finset.range H,
            (W n H m * trees n m ^ b.val) * (W n H k * trees n k ^ a.val)) =
          (∑ m ∈ Finset.range H, W n H m * trees n m ^ b.val) *
            (∑ k ∈ Finset.range H, W n H k * trees n k ^ a.val) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => ?_; rw [Finset.mul_sum]
      rw [s1, s2, s3, s4]
      ring
    rw [heq]
    refine nonneg_sum (Finset.range H) _ (fun m _ => nonneg_sum (Finset.range H) _ (fun k _ => ?_))
    refine nonneg_mul (nonneg_mul (W_nonneg n H m) (W_nonneg n H k)) ?_
    rcases le_total m k with hmk | hkm
    · have hswap : (trees n m ^ a.val - trees n k ^ a.val) * (trees n m ^ b.val - trees n k ^ b.val) =
          (trees n k ^ a.val - trees n m ^ a.val) * (trees n k ^ b.val - trees n m ^ b.val) := by ring
      rw [hswap]
      exact nonneg_mul
        (nonneg_pow_sub (trees_nonneg n m) (trees_mono_nonneg n hmk) a.val)
        (nonneg_pow_sub (trees_nonneg n m) (trees_mono_nonneg n hmk) b.val)
    · exact nonneg_mul
        (nonneg_pow_sub (trees_nonneg n k) (trees_mono_nonneg n hkm) a.val)
        (nonneg_pow_sub (trees_nonneg n k) (trees_mono_nonneg n hkm) b.val)
  intro μ
  have hμ := h2 μ
  rw [show (2 : TreePoly n) = C (2 : ℤ) by simp, coeff_C_mul] at hμ
  omega

private lemma split_pderiv_nonneg (n H : ℕ) {a b c : Degree n}
    (ha : 0 < a.val) (hb : 0 < b.val) (hc : c.val = a.val + b.val) :
    NonnegPoly (pderiv c (pderiv 0 (trees n H)) - pderiv a (pderiv b (trees n H))) := by
  induction H with
  | zero => simpa [trees] using (nonneg_zero (n := n))
  | succ h ih =>
    rw [pderiv_pderiv_trees_succ n h c 0, pderiv_pderiv_trees_succ n h a b]
    have h0 : (0 : Degree n).val = 0 := rfl
    have hpow_a : trees n h ^ (c.val - 1) = trees n h ^ (a.val - 1) * trees n h ^ b.val := by
      rw [← pow_add]; congr 1; omega
    have hpow_b : trees n h ^ (c.val - 1) = trees n h ^ (b.val - 1) * trees n h ^ a.val := by
      rw [← pow_add]; congr 1; omega
    have heq :
        (((0 : Degree n).val : TreePoly n) * trees n h ^ ((0 : Degree n).val - 1) * pderiv c (trees n h) +
          (c.val : TreePoly n) * trees n h ^ (c.val - 1) * pderiv 0 (trees n h) +
          S' n h * (pderiv c (trees n h) * pderiv 0 (trees n h)) +
          S n h * pderiv c (pderiv 0 (trees n h))) -
        ((b.val : TreePoly n) * trees n h ^ (b.val - 1) * pderiv a (trees n h) +
          (a.val : TreePoly n) * trees n h ^ (a.val - 1) * pderiv b (trees n h) +
          S' n h * (pderiv a (trees n h) * pderiv b (trees n h)) +
          S n h * pderiv a (pderiv b (trees n h))) =
        ((a.val : TreePoly n) * trees n h ^ (a.val - 1) *
            (trees n h ^ b.val * pderiv 0 (trees n h) - pderiv b (trees n h)) +
          (b.val : TreePoly n) * trees n h ^ (b.val - 1) *
            (trees n h ^ a.val * pderiv 0 (trees n h) - pderiv a (trees n h))) +
        S' n h * (pderiv c (trees n h) * pderiv 0 (trees n h) -
            pderiv a (trees n h) * pderiv b (trees n h)) +
        S n h * (pderiv c (pderiv 0 (trees n h)) - pderiv a (pderiv b (trees n h))) := by
      rw [h0, Nat.cast_zero, zero_mul, zero_mul, zero_add]
      have hc_cast : (c.val : TreePoly n) = (a.val : TreePoly n) + (b.val : TreePoly n) := by
        rw [hc, Nat.cast_add]
      rw [hc_cast, add_mul, add_mul]
      conv_lhs =>
        rw [hpow_a]
      -- rewrite second occurrence with hpow_b
      have hsub_eq :
          (a.val : TreePoly n) * (trees n h ^ (a.val - 1) * trees n h ^ b.val) * pderiv 0 (trees n h) +
          (b.val : TreePoly n) * (trees n h ^ (a.val - 1) * trees n h ^ b.val) * pderiv 0 (trees n h) =
          (a.val : TreePoly n) * (trees n h ^ (a.val - 1) * trees n h ^ b.val) * pderiv 0 (trees n h) +
          (b.val : TreePoly n) * (trees n h ^ (b.val - 1) * trees n h ^ a.val) * pderiv 0 (trees n h) := by
        rw [← hpow_a, hpow_b]
      rw [hsub_eq]
      ring
    rw [heq]
    refine nonneg_add (nonneg_add (nonneg_add ?_ ?_) ?_) ?_
    · exact nonneg_mul (nonneg_mul (nonneg_natCast a.val) (nonneg_pow (trees_nonneg n h) (a.val - 1)))
        (pderiv_le_pow_mul_pderiv_zero n h b)
    · exact nonneg_mul (nonneg_mul (nonneg_natCast b.val) (nonneg_pow (trees_nonneg n h) (b.val - 1)))
        (pderiv_le_pow_mul_pderiv_zero n h a)
    · exact nonneg_mul (S'_nonneg n h) (chebyshev_pderiv n h hc)
    · exact nonneg_mul (S_nonneg n h) ih

private lemma pderiv_comm_eq {n : ℕ} (i j : Degree n) (p : TreePoly n) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  ext m
  simp only [coeff_pderiv, add_assoc]
  rw [add_comm (Finsupp.single j 1) (Finsupp.single i 1)]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij)]
    ring

private lemma mark_perm {n : ℕ} {d e : List (Degree n)} (hperm : d.Perm e) (p : TreePoly n) :
    mark d p = mark e p := by
  induction hperm generalizing p with
  | nil => rfl
  | cons x _ ih =>
    unfold mark at ih ⊢
    simp only [List.foldl_cons]
    exact ih _
  | swap x y l =>
    unfold mark
    simp only [List.foldl_cons]
    rw [pderiv_comm_eq]
  | trans _ _ ih1 ih2 =>
    exact (ih1 p).trans (ih2 p)

private lemma coeff_mark_split_le {n : ℕ} {d e : List (Degree n)} (hsplit : Split d e) (H : ℕ) :
    coeff 0 (mark e (trees n H)) ≤ coeff 0 (mark d (trees n H)) := by
  obtain ⟨a, b, c, rest, ha, hb, hc, hd, he⟩ := hsplit
  rw [mark_perm hd, mark_perm he]
  have h1 : mark (c :: 0 :: rest) (trees n H) - mark (a :: b :: rest) (trees n H) =
      mark rest (pderiv c (pderiv 0 (trees n H)) - pderiv a (pderiv b (trees n H))) := by
    have hlin : ∀ (l : List (Degree n)) (p q : TreePoly n),
        mark l (p - q) = mark l p - mark l q := by
      intro l
      induction l with
      | nil => intro p q; rfl
      | cons i ls ih =>
        intro p q
        unfold mark at ih ⊢
        simp only [List.foldl_cons, map_sub]
        exact ih _ _
    unfold mark
    simp only [List.foldl_cons]
    rw [pderiv_comm_eq 0 c, pderiv_comm_eq b a]
    exact (hlin rest _ _).symm
  have hnn := nonneg_mark rest (split_pderiv_nonneg n H ha hb hc)
  rw [← h1] at hnn
  have h0 := hnn 0
  rw [coeff_sub] at h0
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_09726.main := by
  intro n d e _ _ _ _ _ hrel t
  have hstep : ∀ u v : List (Degree n), (u.Perm v ∨ Split u v) → heightCDF v t ≤ heightCDF u t := by
    intro u v huv
    unfold heightCDF
    split_ifs with ht
    · exact le_rfl
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      rcases huv with hperm | hsplit
      · rw [mark_perm hperm]
      · exact_mod_cast coeff_mark_split_le hsplit (⌊t⌋₊ + 1)
  have hmain : ∀ u v : List (Degree n),
      Relation.ReflTransGen (fun u v => u.Perm v ∨ Split u v) u v → heightCDF v t ≤ heightCDF u t := by
    intro u v h
    induction h with
    | refl => exact le_rfl
    | tail _ hstep' ih => exact le_trans (hstep _ _ hstep') ih
  exact hmain d e hrel
