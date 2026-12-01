import OMAStatements.S_mo_291569

open scoped BigOperators
open Finset Real OMA.S_mo_291569

namespace OMA.X_mo_291569

private noncomputable def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private lemma coin_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (b : Bool) :
    0 ≤ coin p b := by
  cases b <;> simp [coin, hp.1, sub_nonneg.mpr hp.2]

private lemma coin_sum (p : ℝ) : ∑ b : Bool, coin p b = 1 := by
  rw [Fintype.sum_bool]
  simp [coin]

private noncomputable def product {I : Type*} [Fintype I] (p : I → ℝ)
    (x : I → Bool) : ℝ := ∏ i, coin (p i) (x i)

private lemma product_nonneg {I : Type*} [Fintype I] {p : I → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (x : I → Bool) : 0 ≤ product p x :=
  Finset.prod_nonneg fun i _ => coin_nonneg (hp i) (x i)

private lemma product_sum {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) :
    ∑ x : I → Bool, product p x = 1 := by
  classical
  simp only [product, ← Fintype.prod_sum, coin_sum, prod_const_one]

private noncomputable def tv {I : Type*} [Fintype I] (a b : I → ℝ) : ℝ :=
  (∑ i, |a i - b i|) / 2

private noncomputable def hell {I : Type*} [Fintype I] (a b : I → ℝ) : ℝ :=
  ∑ i, (√(a i) - √(b i)) ^ 2

private lemma hell_nonneg {I : Type*} [Fintype I] (a b : I → ℝ) :
    0 ≤ hell a b := Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma tv_sq_le_hell {I : Type*} [Fintype I] (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (sa : ∑ i, a i = 1) (sb : ∑ i, b i = 1) : tv a b ^ 2 ≤ hell a b := by
  have hident (i : I) :
      |a i - b i| = |√(a i) - √(b i)| * (√(a i) + √(b i)) := by
    rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)), ← abs_mul]
    congr 1
    nlinarith [sq_sqrt (ha i), sq_sqrt (hb i)]
  have hplus : (∑ i, (√(a i) + √(b i)) ^ 2) ≤ 4 := by
    calc
      _ ≤ ∑ i, (2 * a i + 2 * b i) := by
        apply sum_le_sum
        intro i _
        nlinarith [sq_nonneg (√(a i) - √(b i)), sq_sqrt (ha i), sq_sqrt (hb i)]
      _ = 4 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, sa, sb]; norm_num
  have h := sum_mul_sq_le_sq_mul_sq (R := ℝ) univ
    (fun i => |√(a i) - √(b i)|) (fun i => √(a i) + √(b i))
  simp only [sq_abs, ← hident] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left hplus (hell_nonneg a b))
  unfold tv hell at *
  nlinarith only [h']

private lemma hell_eq {I : Type*} [Fintype I] (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (sa : ∑ i, a i = 1) (sb : ∑ i, b i = 1) :
    hell a b = 2 * (1 - ∑ i, √(a i) * √(b i)) := by
  unfold hell
  calc
    _ = ∑ i, (a i + b i - 2 * (√(a i) * √(b i))) := by
      apply sum_congr rfl
      intro i _
      nlinarith [sq_sqrt (ha i), sq_sqrt (hb i)]
    _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sa, sb]; ring

private lemma hell_product_le {I : Type*} [Fintype I] [DecidableEq I] {p q : I → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1) :
    hell (product p) (product q) ≤ ∑ i, hell (coin (p i)) (coin (q i)) := by
  classical
  let affinity (i : I) := ∑ b : Bool, √(coin (p i) b) * √(coin (q i) b)
  have h_affinity (i : I) : affinity i ∈ Set.Icc 0 1 := by
    refine ⟨sum_nonneg fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _), ?_⟩
    have h := hell_nonneg (coin (p i)) (coin (q i))
    rw [hell_eq _ _ (coin_nonneg (hp i)) (coin_nonneg (hq i)) (coin_sum _) (coin_sum _)] at h
    change 2 * (1 - affinity i) ≥ 0 at h
    linarith
  rw [hell_eq _ _ (product_nonneg hp) (product_nonneg hq) (product_sum _) (product_sum _)]
  have hmul : (∑ x : I → Bool, √(product p x) * √(product q x)) = ∏ i, affinity i := by
    unfold affinity
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro x _
    rw [product, product, sqrt_prod _ (fun i _ => coin_nonneg (hp i) _),
      sqrt_prod _ (fun i _ => coin_nonneg (hq i) _), prod_mul_distrib]
  rw [hmul]
  conv_rhs =>
    arg 2
    ext i
    rw [hell_eq _ _ (coin_nonneg (hp i)) (coin_nonneg (hq i)) (coin_sum _) (coin_sum _)]
  change 2 * (1 - ∏ i, affinity i) ≤ ∑ i, 2 * (1 - affinity i)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hs (s : Finset I) : 1 - ∏ i ∈ s, affinity i ≤ ∑ i ∈ s, (1 - affinity i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, sum_insert hi]
      nlinarith [mul_nonneg (sub_nonneg.mpr (h_affinity i).2)
        (sub_nonneg.mpr (prod_le_one (fun j _ => (h_affinity j).1)
          (fun j _ => (h_affinity j).2) : ∏ j ∈ s, affinity j ≤ 1))]
  exact hs univ


private noncomputable def push {I K : Type*} [Fintype I] [DecidableEq K]
    (f : I → K) (a : I → ℝ) (k : K) : ℝ :=
  ∑ i, if f i = k then a i else 0

private lemma push_comp {I J K : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    [DecidableEq K] (f : I → J) (g : J → K) (a : I → ℝ) :
    push g (push f a) = push (g ∘ f) a := by
  funext k
  unfold push
  calc
    _ = ∑ j : J, ∑ i : I, if g j = k then (if f i = j then a i else 0) else 0 := by
      apply sum_congr rfl
      intro j _
      split <;> simp_all
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single (f i)]
      · simp
      · intro j _ hne
        simp [Ne.symm hne]
      · simp

private lemma push_l1_le {I K : Type*} [Fintype I] [DecidableEq K]
    (t : Finset K) (f : I → K) (a b : I → ℝ) :
    (∑ k ∈ t, |push f a k - push f b k|) ≤ ∑ i, |a i - b i| := by
  classical
  calc
    _ ≤ ∑ k ∈ t, ∑ i, if f i = k then |a i - b i| else 0 := by
      apply sum_le_sum
      intro k _
      simp only [push, ← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl (fun i _ => by
        by_cases h : f i = k <;> simp [h]))
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      by_cases hi : f i ∈ t
      · rw [sum_eq_single_of_mem (f i) hi (fun j _ hne => by simp [Ne.symm hne])]
        simp
      · calc
          (∑ j ∈ t, if f i = j then |a i - b i| else 0) = 0 :=
            sum_eq_zero fun j hj => if_neg (show f i ≠ j from fun hij => hi (hij ▸ hj))
          _ ≤ _ := abs_nonneg _

private def mask {I : Type*} (s : I → Bool) (x : I → Bool) (i : I) : Bool :=
  s i && x i

private lemma mask_product {I : Type*} [Fintype I] [DecidableEq I]
    (s : I → Bool) (p : I → ℝ) :
    push (mask s) (product p) = product (fun i => if s i then p i else 0) := by
  funext y
  unfold push product
  calc
    _ = ∑ x : I → Bool, ∏ i, if mask s x i = y i then coin (p i) (x i) else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases h : mask s x = y
      · simp [h]
      · rw [if_neg h]
        obtain ⟨i, hi⟩ : ∃ i, mask s x i ≠ y i := by
          by_contra! hn
          exact h (funext hn)
        symm
        exact prod_eq_zero (mem_univ i) (if_neg hi)
    _ = _ := by
      refine (Fintype.prod_sum (fun i (b : Bool) =>
        if (s i && b) = y i then coin (p i) b else 0)).symm.trans ?_
      apply prod_congr rfl
      intro i _
      cases hs : s i <;> cases hy : y i <;>
        simp [coin, hs]


private lemma hell_coin_bound {p q : ℝ} (hp : p ∈ Set.Ico 0 1)
    (hq : q ∈ Set.Icc 0 1) :
    max p q * hell (coin p) (coin q) ≤ 2 * (p-q)^2 / (1-p) := by
  have hm : max p q ≤ 1 := max_le hp.2.le hq.2
  have h₁ : max p q ≤ (√p + √q)^2 := by
    apply max_le
    · nlinarith [sq_sqrt hp.1, sq_nonneg (√q), mul_nonneg (sqrt_nonneg p) (sqrt_nonneg q)]
    · nlinarith [sq_sqrt hq.1, sq_nonneg (√p), mul_nonneg (sqrt_nonneg p) (sqrt_nonneg q)]
  have h₂ : 1-p ≤ (√(1-p) + √(1-q))^2 := by
    nlinarith [sq_sqrt (sub_nonneg.mpr hp.2.le), sq_nonneg (√(1-q)),
      mul_nonneg (sqrt_nonneg (1-p)) (sqrt_nonneg (1-q))]
  have ha : (√p - √q)^2 * (√p + √q)^2 = (p-q)^2 := by
    rw [← mul_pow]
    congr 1
    nlinarith [sq_sqrt hp.1, sq_sqrt hq.1]
  have hb : (√(1-p) - √(1-q))^2 * (√(1-p) + √(1-q))^2 = (p-q)^2 := by
    rw [← mul_pow, ← neg_sq (p-q)]
    congr 1
    nlinarith [sq_sqrt (sub_nonneg.mpr hp.2.le), sq_sqrt (sub_nonneg.mpr hq.2)]
  have hpa := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (√p - √q))
  have hqb := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (√(1-p) - √(1-q)))
  rw [ha] at hpa
  rw [hb] at hqb
  have h1p : 0 < 1-p := sub_pos.mpr hp.2
  have hfirst : max p q * (√p - √q)^2 ≤ (p-q)^2 / (1-p) := by
    rw [le_div_iff₀ h1p]
    calc
      _ ≤ (√p - √q)^2 * max p q := by
        rw [mul_comm (max p q) ((√p - √q)^2)]
        exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (le_max_of_le_left hp.1)) (by linarith [hp.1])
      _ ≤ _ := hpa
  have hsecond : max p q * (√(1-p) - √(1-q))^2 ≤ (p-q)^2 / (1-p) := by
    rw [le_div_iff₀ h1p]
    calc
      _ ≤ (√(1-p) - √(1-q))^2 * (1-p) := by
        gcongr
        exact mul_le_of_le_one_left (sq_nonneg _) hm
      _ ≤ _ := hqb
  simp only [hell, Fintype.sum_bool, coin, Bool.false_eq_true, if_false, if_true]
  rw [mul_add]
  exact (add_le_add hfirst hsecond).trans_eq (by ring)

private lemma push_masked_product {I K : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq K] (s : I → Bool) (f : (I → Bool) → K) (p : I → ℝ)
    (hf : ∀ x, f (mask s x) = f x) :
    push f (product p) = push f (product fun i => if s i then p i else 0) := by
  rw [← mask_product, push_comp]
  congr 1
  funext x
  apply (hf x).symm

private lemma push_mixed {B C K : Type*} [Fintype B] [Fintype C] [DecidableEq K]
    (f : B → C → K) (a : B → ℝ) (b : B → C → ℝ) (k : K) :
    push (fun z : B × C => f z.1 z.2) (fun z => a z.1 * b z.1 z.2) k =
      ∑ x, a x * push (f x) (b x) k := by
  unfold push
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  split <;> simp_all

private lemma mixed_l1_le {B C K : Type*} [Fintype B] [Fintype C] [DecidableEq K]
    (t : Finset K) (f : B → C → K) (a : B → ℝ) (b c : B → C → ℝ)
    (ha : ∀ x, 0 ≤ a x) :
    (∑ k ∈ t, |push (fun z : B × C => f z.1 z.2) (fun z => a z.1 * b z.1 z.2) k -
        push (fun z : B × C => f z.1 z.2) (fun z => a z.1 * c z.1 z.2) k|) / 2 ≤
      ∑ x, a x * tv (b x) (c x) := by
  calc
    _ ≤ (∑ k ∈ t, ∑ x, a x * |push (f x) (b x) k - push (f x) (c x) k|) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply sum_le_sum
      intro k _
      rw [push_mixed, push_mixed, ← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl (fun x _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (ha x)]))
    _ = ∑ x, a x * ((∑ k ∈ t, |push (f x) (b x) k - push (f x) (c x) k|) / 2) := by
      rw [sum_comm, sum_div]
      apply sum_congr rfl
      intro x _
      rw [← mul_sum, mul_div_assoc]
    _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (push_l1_le t (f x) (b x) (c x)) (by norm_num)) (ha x)

private lemma averaged_tv {B C : Type*} [Fintype B] [Fintype C]
    (a : B → ℝ) (b c : B → C → ℝ)
    (ha : ∀ x, 0 ≤ a x) (sa : ∑ x, a x = 1)
    (hb : ∀ x y, 0 ≤ b x y) (hc : ∀ x y, 0 ≤ c x y)
    (sb : ∀ x, ∑ y, b x y = 1) (sc : ∀ x, ∑ y, c x y = 1) :
    (∑ x, a x * tv (b x) (c x)) ^ 2 ≤ ∑ x, a x * hell (b x) (c x) := by
  have hn (x : B) := sq_sqrt (ha x)
  have he (x : B) : (√(a x) * tv (b x) (c x)) ^ 2 = a x * tv (b x) (c x) ^ 2 := by
    rw [mul_pow, hn]
  have ht (x : B) : √(a x) * (√(a x) * tv (b x) (c x)) = a x * tv (b x) (c x) := by
    rw [← mul_assoc, ← pow_two, hn]
  have h := sum_mul_sq_le_sq_mul_sq (R := ℝ) univ
    (fun x => √(a x)) (fun x => √(a x) * tv (b x) (c x))
  simp only [ht, hn, he, sa, one_mul] at h
  exact h.trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (tv_sq_le_hell _ _ (hb x) (hc x) (sb x) (sc x)) (ha x))


private lemma phase_le {B C K : Type*} [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [DecidableEq K]
    (t : Finset K) (f : (B → Bool) → (C → Bool) → K)
    (s : (B → Bool) → C → Bool) (hmask : ∀ x y, f x (mask (s x) y) = f x y)
    {n : ℕ} {p q r : ℝ} (hp : p ∈ Set.Ico 0 1) (hq : q ∈ Set.Icc 0 1)
    (hr : r ∈ Set.Icc 0 1) (hrm : r ≤ max p q)
    (hs : (∑ x : B → Bool, product (fun _ => r) x *
      (∑ i : C, if s x i then (1 : ℝ) else 0)) ≤ 2 * n * r) :
    (∑ k ∈ t, |push (fun z : (B → Bool) × (C → Bool) => f z.1 z.2)
        (fun z => product (fun _ => r) z.1 * product (fun _ => p) z.2) k -
      push (fun z : (B → Bool) × (C → Bool) => f z.1 z.2)
        (fun z => product (fun _ => r) z.1 * product (fun _ => q) z.2) k|) / 2 ≤
      2 * √((n : ℝ) / (1-p)) * |p-q| := by
  let a (x : B → Bool) := product (fun _ => r) x
  let b (x : B → Bool) := product (fun i => if s x i then p else 0)
  let c (x : B → Bool) := product (fun i => if s x i then q else 0)
  have ha (x) : 0 ≤ a x := product_nonneg (fun _ => hr) _
  have hpp : p ∈ Set.Icc 0 1 := ⟨hp.1, hp.2.le⟩
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hb (x : B → Bool) (i : C) : (if s x i then p else 0) ∈ Set.Icc 0 1 := by
    split <;> assumption
  have hc (x : B → Bool) (i : C) : (if s x i then q else 0) ∈ Set.Icc 0 1 := by
    split <;> assumption
  have hfirst (k : K) :
      push (fun z : (B → Bool) × (C → Bool) => f z.1 z.2)
        (fun z => a z.1 * product (fun _ => p) z.2) k =
      push (fun z : (B → Bool) × (C → Bool) => f z.1 z.2)
        (fun z => a z.1 * b z.1 z.2) k := by
    rw [push_mixed f a (fun _ => product (fun _ => p)) k, push_mixed f a b k]
    apply sum_congr rfl
    intro x _
    rw [push_masked_product (s x) (f x) (fun _ => p) (hmask x)]
  have hsecond (k : K) :
      push (fun z : (B → Bool) × (C → Bool) => f z.1 z.2)
        (fun z => a z.1 * product (fun _ => q) z.2) k =
      push (fun z : (B → Bool) × (C → Bool) => f z.1 z.2)
        (fun z => a z.1 * c z.1 z.2) k := by
    rw [push_mixed f a (fun _ => product (fun _ => q)) k, push_mixed f a c k]
    apply sum_congr rfl
    intro x _
    rw [push_masked_product (s x) (f x) (fun _ => q) (hmask x)]
  change (∑ k ∈ t, |push (fun z : (B → Bool) × (C → Bool) => f z.1 z.2)
        (fun z => a z.1 * product (fun _ => p) z.2) k -
      push (fun z : (B → Bool) × (C → Bool) => f z.1 z.2)
        (fun z => a z.1 * product (fun _ => q) z.2) k|) / 2 ≤ _
  simp only [hfirst, hsecond]
  refine (mixed_l1_le t f a b c ha).trans ?_
  have hh (x : B → Bool) : hell (b x) (c x) ≤
      (∑ i : C, if s x i then (1 : ℝ) else 0) * hell (coin p) (coin q) := by
    refine (hell_product_le (hb x) (hc x)).trans_eq ?_
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    cases s x i <;> simp [hell]
  have hsq := averaged_tv a b c ha (product_sum _) (fun x => product_nonneg (hb x))
    (fun x => product_nonneg (hc x)) (fun _ => product_sum _) (fun _ => product_sum _)
  have hbound : (∑ x, a x * tv (b x) (c x)) ^ 2 ≤
      4 * ((n : ℝ) / (1-p)) * (p-q)^2 := calc
    _ ≤ ∑ x, a x * hell (b x) (c x) := hsq
    _ ≤ ∑ x, a x * ((∑ i : C, if s x i then (1 : ℝ) else 0) * hell (coin p) (coin q)) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hh x) (ha x)
    _ = (∑ x, a x * (∑ i : C, if s x i then (1 : ℝ) else 0)) * hell (coin p) (coin q) := by
      simp only [sum_mul, mul_assoc]
    _ ≤ (2 * n * max p q) * hell (coin p) (coin q) :=
      mul_le_mul_of_nonneg_right (hs.trans (by gcongr)) (hell_nonneg ..)
    _ = (2 * n) * (max p q * hell (coin p) (coin q)) := by ring
    _ ≤ (2 * n) * (2 * (p-q)^2 / (1-p)) :=
      mul_le_mul_of_nonneg_left (hell_coin_bound hp hq) (by positivity)
    _ = _ := by ring
  apply le_of_sq_le_sq
  · rw [mul_pow, mul_pow, sq_sqrt (div_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hp.2.le)), sq_abs]
    nlinarith only [hbound]
  · positivity


private lemma product_bit_mean {I : Type*} [Fintype I] [DecidableEq I] (r : ℝ) (j : I) :
    (∑ x : I → Bool, product (fun _ => r) x * (if x j then (1 : ℝ) else 0)) = r := by
  calc
    _ = ∑ x : I → Bool, ∏ i, if i = j ∧ x i = false then 0 else coin r (x i) := by
      apply sum_congr rfl
      intro x _
      cases hj : x j
      · simp only [Bool.false_eq_true, if_false, mul_zero]
        symm
        exact prod_eq_zero (mem_univ j) (if_pos ⟨rfl, hj⟩)
      · simp only [if_true, mul_one, product]
        apply prod_congr rfl
        intro i _
        by_cases hi : i = j <;> simp [hi, hj]
    _ = _ := by
      refine (Fintype.prod_sum (fun i (b : Bool) =>
        if i = j ∧ b = false then 0 else coin r b)).symm.trans ?_
      rw [prod_eq_single j]
      · simp [coin]
      · intro i _ hi
        simp only [hi, false_and, if_false, coin_sum]
      · simp

private def adj {n : ℕ} (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

private instance {n : ℕ} (i j : Fin n) : Decidable (adj i j) :=
  inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

private def side {n : ℕ} (e : Fin 2) (i : Fin n) : Prop := i.val % 2 = e.val

private instance {n : ℕ} (e : Fin 2) (i : Fin n) : Decidable (side e i) :=
  inferInstanceAs (Decidable (i.val % 2 = e.val))

private lemma adj_cross {n : ℕ} (e : Fin 2) {i j : Fin n} (h : adj i j) :
    side e i ↔ ¬ side e j := by
  have he := e.isLt
  unfold adj at h
  unfold side
  omega

private abbrev Fixed {n : ℕ} (e : Fin 2) := {i : Fin n // side e i}
private abbrev Moving {n : ℕ} (e : Fin 2) := {i : Fin n // ¬ side e i}

private def active {n : ℕ} (e : Fin 2) (x : Fixed (n := n) e → Bool)
    (i : Moving (n := n) e) : Bool := decide (∃ j : Fixed (n := n) e, adj i.1 j.1 ∧ x j = true)

private lemma active_count {n : ℕ} (e : Fin 2) (x : Fixed (n := n) e → Bool) :
    (∑ i : Moving (n := n) e, if active e x i then (1 : ℝ) else 0) ≤
      2 * ∑ j : Fixed (n := n) e, if x j then (1 : ℝ) else 0 := by
  calc
    _ ≤ ∑ i : Moving (n := n) e, ∑ j : Fixed (n := n) e,
        if adj i.1 j.1 ∧ x j = true then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro i _
      by_cases hi : active e x i = true
      · rw [if_pos hi]
        obtain ⟨j, hj⟩ := of_decide_eq_true hi
        have hl := single_le_sum (f := fun j => if adj i.1 j.1 ∧ x j = true then (1 : ℝ) else 0)
          (fun j _ => by split <;> norm_num) (mem_univ j)
        simpa only [if_pos hj] using hl
      · simp [hi]
    _ = ∑ j : Fixed (n := n) e, ∑ i : Moving (n := n) e,
        if adj i.1 j.1 ∧ x j = true then (1 : ℝ) else 0 := sum_comm
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      cases hj : x j
      · simp
      · simp only [and_true, if_true, mul_one]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (show (univ.filter (fun i : Moving (n := n) e => adj i.1 j.1)).card ≤ 2 by
          have hdegree : (univ.filter (fun i : Moving (n := n) e => adj i.1 j.1)).card ≤
              (univ : Finset Bool).card := by
            apply card_le_card_of_injOn (fun i : Moving (n := n) e => decide (i.1.val < j.1.val))
            · intro i _; exact mem_univ _
            · intro i hi k hk h
              have hi' : adj i.1 j.1 := (mem_filter.mp hi).2
              have hk' : adj k.1 j.1 := (mem_filter.mp hk).2
              simp only [decide_eq_decide] at h
              apply Subtype.ext
              apply Fin.ext
              unfold adj at hi' hk'
              omega
          simpa using hdegree)

private lemma active_mean {n : ℕ} (e : Fin 2) {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    (∑ x : Fixed (n := n) e → Bool, product (fun _ => r) x *
      (∑ i : Moving (n := n) e, if active e x i then (1 : ℝ) else 0)) ≤ 2 * n * r := by
  have hcard : Fintype.card (Fixed (n := n) e) ≤ n := by
    simpa using Fintype.card_le_of_injective (fun i : Fixed (n := n) e => i.val) Subtype.val_injective
  calc
    _ ≤ ∑ x : Fixed (n := n) e → Bool, product (fun _ => r) x *
        (2 * ∑ j : Fixed (n := n) e, if x j then (1 : ℝ) else 0) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (active_count e x)
         (product_nonneg (fun _ => hr) x)
    _ = 2 * ∑ j : Fixed (n := n) e, ∑ x : Fixed (n := n) e → Bool,
        product (fun _ => r) x * (if x j then (1 : ℝ) else 0) := by
      rw [mul_sum]
      calc
        _ = ∑ x : Fixed (n := n) e → Bool, ∑ j : Fixed (n := n) e,
            (2 * (product (fun _ => r) x * (if x j then (1 : ℝ) else 0))) := by
          apply sum_congr rfl
          intro x _
          simp only [← mul_sum, mul_left_comm (product _ _)]
        _ = ∑ j : Fixed (n := n) e, ∑ x : Fixed (n := n) e → Bool,
            (2 * (product (fun _ => r) x * (if x j then (1 : ℝ) else 0))) := sum_comm
        _ = _ := by simp only [mul_sum]
    _ = 2 * Fintype.card (Fixed (n := n) e) * r := by
      simp only [product_bit_mean, sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := by gcongr; exact hr.1


private def splitWord {n : ℕ} (e : Fin 2) :
    (Fin n → Bool) ≃ ((Fixed (n := n) e → Bool) × (Moving (n := n) e → Bool)) :=
  Equiv.piEquivPiSubtypeProd (side e) (fun _ => Bool)

private lemma join_fixed {n : ℕ} (e : Fin 2) (x : Fixed (n := n) e → Bool)
    (y : Moving (n := n) e → Bool) (i : Fin n) (hi : side e i) :
    (splitWord e).symm (x,y) i = x ⟨i, hi⟩ := by
  simp [splitWord, Equiv.piEquivPiSubtypeProd_symm_apply, hi]

private lemma join_moving {n : ℕ} (e : Fin 2) (x : Fixed (n := n) e → Bool)
    (y : Moving (n := n) e → Bool) (i : Fin n) (hi : ¬side e i) :
    (splitWord e).symm (x,y) i = y ⟨i, hi⟩ := by
  simp [splitWord, Equiv.piEquivPiSubtypeProd_symm_apply, hi]

private lemma count_masked {n : ℕ} (e : Fin 2) (x : Fixed (n := n) e → Bool)
    (y : Moving (n := n) e → Bool) :
    pairCount ((splitWord e).symm (x, mask (active e x) y)) =
      pairCount ((splitWord e).symm (x,y)) := by
  unfold pairCount
  apply sum_congr rfl
  intro i _
  unfold edge
  split
  next h =>
    let j : Fin n := ⟨i.val + 1, h⟩
    change (if (splitWord e).symm (x, mask (active e x) y) i &&
      (splitWord e).symm (x, mask (active e x) y) j then 1 else 0) =
      (if (splitWord e).symm (x,y) i && (splitWord e).symm (x,y) j then 1 else 0)
    have hij : adj i j := Or.inl rfl
    by_cases hi : side e i
    · have hj := (adj_cross e hij).mp hi
      simp only [join_fixed e x _ i hi, join_moving e x _ j hj, mask]
      cases hx : x ⟨i, hi⟩
      · simp
      · have hs : active e x ⟨j, hj⟩ = true :=
          decide_eq_true ⟨⟨i, hi⟩, Or.inr rfl, hx⟩
        simp [hs]
    · have hj : side e j := by
        by_contra h
        exact hi ((adj_cross e hij).mpr h)
      simp only [join_fixed e x _ j hj, join_moving e x _ i hi, mask]
      cases hx : x ⟨j, hj⟩
      · simp
      · have hs : active e x ⟨i, hi⟩ = true := decide_eq_true ⟨⟨j, hj⟩, hij, hx⟩
        simp [hs]
  next _ => rfl

private lemma count_split_mass {n : ℕ} (e : Fin 2) (r s : ℝ) (k : ℕ) :
    push (@pairCount n) (product (fun i => if side e i then r else s)) k =
      push (fun z : (Fixed (n := n) e → Bool) × (Moving (n := n) e → Bool) =>
        pairCount ((splitWord e).symm z))
        (fun z => product (fun _ => r) z.1 * product (fun _ => s) z.2) k := by
  unfold push
  apply Fintype.sum_equiv (splitWord e)
  intro w
  simp only [Equiv.symm_apply_apply]
  split
  next _ =>
    unfold product
    rw [← Fintype.prod_subtype_mul_prod_subtype (side e)]
    congr 1
    · apply prod_congr rfl
      intro i _
      simp [i.2, splitWord]
    · apply prod_congr rfl
      intro i _
      simp [i.2, splitWord]
  next _ => rfl

private lemma count_phase {n : ℕ} (e : Fin 2) {p q r : ℝ}
    (hp : p ∈ Set.Ico 0 1) (hq : q ∈ Set.Icc 0 1)
    (hr : r ∈ Set.Icc 0 1) (hrm : r ≤ max p q) :
    (∑ k ∈ range (n+1),
      |push (@pairCount n) (product (fun i => if side e i then r else p)) k -
       push (@pairCount n) (product (fun i => if side e i then r else q)) k|) / 2 ≤
        2 * √((n : ℝ) / (1-p)) * |p-q| := by
  simp only [count_split_mass]
  exact phase_le (range (n+1)) (fun x y => pairCount ((splitWord e).symm (x,y)))
    (active e) (count_masked e) hp hq hr hrm (active_mean e hr)

end OMA.X_mo_291569

open OMA.X_mo_291569

theorem OMA.solution : type_of% @OMA.S_mo_291569.main := by
  intro n p q hp hq
  let middle : Fin n → ℝ := fun i => if side 0 i then p else q
  have hmiddle : (fun i : Fin n => if side 1 i then q else p) = middle := by
    funext i
    simp only [middle, side]
    have hi : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
    rcases hi with h | h <;> simp [h]
  have hpp : p ∈ Set.Icc 0 1 := ⟨hp.1, hp.2.le⟩
  have hleft := count_phase (n := n) 0 hp hq hpp (le_max_left p q)
  have hright := count_phase (n := n) 1 hp hq hq (le_max_right p q)
  simp only [ite_self] at hleft hright
  rw [hmiddle] at hright
  change (∑ k ∈ range (n+1), |push (@pairCount n) (product (fun _ => p)) k -
      push (@pairCount n) (product (fun _ => q)) k|) / 2 ≤ _
  refine le_trans ?_ (add_le_add hleft hright |>.trans_eq (by ring))
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro k _
  set a := push (@pairCount n) (product (fun _ => p)) k
  set b := push (@pairCount n) (product middle) k
  set c := push (@pairCount n) (product (fun _ => q)) k
  rw [show a - c = (a - b) + (b - c) by ring]
  exact abs_add_le _ _
