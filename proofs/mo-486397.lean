import OMAStatements.S_mo_486397

namespace MO486397Proof

open OMA.S_mo_486397

/-! ### Section 1: Basic `NCSeries` algebra -/

section NCAlgebra

variable {N : ℕ} {R : Type*}

private lemma ncOne_nil [Zero R] [One R] : ncOne N R [] = 1 := rfl

private lemma ncOne_ne_nil [Zero R] [One R] {w : List (Fin N)} (hw : w ≠ []) :
    ncOne N R w = 0 := if_neg hw

private lemma ncMul_nil [Semiring R] (f g : NCSeries N R) :
    ncMul f g [] = f [] * g [] := by
  simp [ncMul]

private lemma ncOne_ncMul [Semiring R] (f : NCSeries N R) :
    ncMul (ncOne N R) f = f := by
  funext w
  simp only [ncMul, ncOne]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hi0
    have hne : w.take i ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp only [List.length_take, List.length_nil] at hlen
      have := Finset.mem_range.mp hi
      omega
    simp [hne]
  · intro h; simp at h

private lemma ncMul_ncOne [Semiring R] (f : NCSeries N R) :
    ncMul f (ncOne N R) = f := by
  funext w
  simp only [ncMul, ncOne]
  rw [Finset.sum_eq_single w.length]
  · simp
  · intro i hi hne
    have hlt : i < w.length := by have := Finset.mem_range.mp hi; omega
    have hdrop : w.drop i ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at hlen
      omega
    simp [hdrop]
  · intro h; simp at h

private lemma ncMul_zero [Semiring R] (f : NCSeries N R) :
    ncMul f 0 = 0 := by
  funext w; simp [ncMul]

private lemma zero_ncMul [Semiring R] (f : NCSeries N R) :
    ncMul 0 f = 0 := by
  funext w; simp [ncMul]

private lemma ncMul_add [Semiring R] (f g h : NCSeries N R) :
    ncMul f (g + h) = ncMul f g + ncMul f h := by
  funext w; simp only [ncMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma add_ncMul [Semiring R] (f g h : NCSeries N R) :
    ncMul (f + g) h = ncMul f h + ncMul g h := by
  funext w; simp only [ncMul, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma ncMul_sub [Ring R] (f g h : NCSeries N R) :
    ncMul f (g - h) = ncMul f g - ncMul f h := by
  funext w; simp only [ncMul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma sub_ncMul [Ring R] (f g h : NCSeries N R) :
    ncMul (f - g) h = ncMul f h - ncMul g h := by
  funext w; simp only [ncMul, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma ncMul_neg [Ring R] (f g : NCSeries N R) :
    ncMul f (-g) = -(ncMul f g) := by
  funext w; simp only [ncMul, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private lemma neg_ncMul [Ring R] (f g : NCSeries N R) :
    ncMul (-f) g = -(ncMul f g) := by
  funext w; simp only [ncMul, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma smul_ncMul [CommSemiring R] (c : R) (f g : NCSeries N R) :
    ncMul (c • f) g = c • ncMul f g := by
  funext w; simp only [ncMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma ncMul_smul [CommSemiring R] (c : R) (f g : NCSeries N R) :
    ncMul f (c • g) = c • ncMul f g := by
  funext w
  simp only [ncMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma ncMul_sum_left {ι : Type*} [Semiring R] (s : Finset ι)
    (F : ι → NCSeries N R) (g : NCSeries N R) :
    ncMul (∑ a ∈ s, F a) g = ∑ a ∈ s, ncMul (F a) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_ncMul]
  | insert a s ha ih => rw [Finset.sum_insert ha, add_ncMul, ih, Finset.sum_insert ha]

private lemma ncMul_sum_right {ι : Type*} [Semiring R] (s : Finset ι)
    (f : NCSeries N R) (G : ι → NCSeries N R) :
    ncMul f (∑ a ∈ s, G a) = ∑ a ∈ s, ncMul f (G a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ncMul_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, ncMul_add, ih, Finset.sum_insert ha]

private lemma list_split_sum [AddCommMonoid R] (w : List (Fin N))
    (F : List (Fin N) → List (Fin N) → List (Fin N) → R) :
    ∑ j ∈ Finset.range (w.length + 1),
      ∑ i ∈ Finset.range ((w.take j).length + 1),
        F ((w.take j).take i) ((w.take j).drop i) (w.drop j) =
    ∑ i ∈ Finset.range (w.length + 1),
      ∑ k ∈ Finset.range ((w.drop i).length + 1),
        F (w.take i) ((w.drop i).take k) ((w.drop i).drop k) := by
  have lhs :
      ∑ j ∈ Finset.range (w.length + 1),
        ∑ i ∈ Finset.range ((w.take j).length + 1),
          F ((w.take j).take i) ((w.take j).drop i) (w.drop j) =
      ∑ p ∈ (Finset.range (w.length + 1)).sigma (fun j => Finset.range (j + 1)),
        F (w.take p.2) ((w.drop p.2).take (p.1 - p.2)) (w.drop p.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [List.length_take_of_le hjle]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hile : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [List.take_take, min_eq_left hile, List.drop_take]
  have rhs :
      ∑ i ∈ Finset.range (w.length + 1),
        ∑ k ∈ Finset.range ((w.drop i).length + 1),
          F (w.take i) ((w.drop i).take k) ((w.drop i).drop k) =
      ∑ q ∈ (Finset.range (w.length + 1)).sigma (fun i => Finset.range (w.length - i + 1)),
        F (w.take q.1) ((w.drop q.1).take q.2) (w.drop (q.1 + q.2)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.length_drop]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [List.drop_drop]
  rw [lhs, rhs]
  refine Finset.sum_nbij (fun p => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases p₁ with ⟨j₁, i₁⟩; rcases p₂ with ⟨j₂, i₂⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨h1, h2⟩ := heq; subst h1
    have hj : j₁ = j₂ := by omega
    subst hj; rfl
  · intro q hq
    rcases q with ⟨i, k⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨i + k, i⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; omega
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hadd : p.2 + (p.1 - p.2) = p.1 := by omega
    dsimp only
    rw [hadd]

private lemma ncMul_assoc [Semiring R] (f g h : NCSeries N R) :
    ncMul (ncMul f g) h = ncMul f (ncMul g h) := by
  funext w
  simp only [ncMul]
  calc
    ∑ j ∈ Finset.range (w.length + 1),
        (∑ i ∈ Finset.range ((w.take j).length + 1),
          f ((w.take j).take i) * g ((w.take j).drop i)) * h (w.drop j)
      = ∑ j ∈ Finset.range (w.length + 1),
          ∑ i ∈ Finset.range ((w.take j).length + 1),
            f ((w.take j).take i) * (g ((w.take j).drop i) * h (w.drop j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.sum_mul, mul_assoc]
    _ = ∑ i ∈ Finset.range (w.length + 1),
          ∑ k ∈ Finset.range ((w.drop i).length + 1),
            f (w.take i) * (g ((w.drop i).take k) * h ((w.drop i).drop k)) :=
        list_split_sum w (fun a b c => f a * (g b * h c))
    _ = ∑ i ∈ Finset.range (w.length + 1),
          f (w.take i) * ∑ k ∈ Finset.range ((w.drop i).length + 1),
            g ((w.drop i).take k) * h ((w.drop i).drop k) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]

private lemma ncMul_congr_le [Semiring R] {f₁ f₂ g₁ g₂ : NCSeries N R} {n : ℕ}
    (hf : ∀ u, u.length ≤ n → f₁ u = f₂ u) (hg : ∀ v, v.length ≤ n → g₁ v = g₂ v)
    {w : List (Fin N)} (hw : w.length ≤ n) :
    ncMul f₁ g₁ w = ncMul f₂ g₂ w := by
  simp only [ncMul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf (w.take i) (by rw [List.length_take]; omega),
      hg (w.drop i) (by rw [List.length_drop]; omega)]

private lemma ncPow_add [Semiring R] (f : NCSeries N R) (m n : ℕ) :
    ncPow f (m + n) = ncMul (ncPow f m) (ncPow f n) := by
  induction m with
  | zero => simp [ncPow, ncOne_ncMul]
  | succ m ih => rw [Nat.succ_add, ncPow, ncPow, ih, ncMul_assoc]

private lemma ncPow_succ_right [Semiring R] (f : NCSeries N R) (m : ℕ) :
    ncPow f (m + 1) = ncMul (ncPow f m) f := by
  have h := ncPow_add f m 1
  simpa [ncPow, ncMul_ncOne] using h

private lemma ncPow_one [Semiring R] (f : NCSeries N R) : ncPow f 1 = f := by
  simp [ncPow, ncMul_ncOne]

private lemma ncPow_zero_base [Semiring R] {m : ℕ} (hm : 1 ≤ m) :
    ncPow (0 : NCSeries N R) m = 0 := by
  cases m with
  | zero => omega
  | succ m => simp [ncPow, zero_ncMul]

private lemma ncPow_smul [CommSemiring R] (c : R) (f : NCSeries N R) (m : ℕ) :
    ncPow (c • f) m = (c ^ m) • ncPow f m := by
  induction m with
  | zero => simp [ncPow]
  | succ m ih => rw [ncPow, ncPow, ih, smul_ncMul, ncMul_smul, smul_smul, pow_succ']

private lemma ncPow_zero_of_lt [Semiring R] {a : NCSeries N R} (ha : a [] = 0) :
    ∀ (m : ℕ) (w : List (Fin N)), w.length < m → ncPow a m w = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, w, hw => by
    simp only [ncPow, ncMul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hile : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hi0 : i = 0
    · subst hi0; simp [ha]
    · have hdrop : (w.drop i).length < m := by rw [List.length_drop]; omega
      rw [ncPow_zero_of_lt ha m (w.drop i) hdrop, mul_zero]

private lemma ncPow_nil_of_zero [Semiring R] {a : NCSeries N R} (ha : a [] = 0)
    {m : ℕ} (hm : 1 ≤ m) : ncPow a m [] = 0 :=
  ncPow_zero_of_lt ha m [] (by simp; omega)

private lemma ncPow_congr_le [Semiring R] {f₁ f₂ : NCSeries N R} {n : ℕ}
    (hf : ∀ u, u.length ≤ n → f₁ u = f₂ u) (m : ℕ) :
    ∀ w, w.length ≤ n → ncPow f₁ m w = ncPow f₂ m w := by
  induction m with
  | zero => intro w _; rfl
  | succ m ih => intro w hw; exact ncMul_congr_le hf ih hw

private lemma ncMul_comm_ncPow_right [Semiring R] {f g : NCSeries N R}
    (hcomm : ncMul f g = ncMul g f) (m : ℕ) :
    ncMul f (ncPow g m) = ncMul (ncPow g m) f := by
  induction m with
  | zero => simp [ncPow, ncMul_ncOne, ncOne_ncMul]
  | succ m ih => rw [ncPow, ← ncMul_assoc, hcomm, ncMul_assoc, ih, ← ncMul_assoc]

private lemma ncPow_comm [Semiring R] {f g : NCSeries N R}
    (hcomm : ncMul f g = ncMul g f) (m n : ℕ) :
    ncMul (ncPow f m) (ncPow g n) = ncMul (ncPow g n) (ncPow f m) := by
  induction m with
  | zero => simp [ncPow, ncOne_ncMul, ncMul_ncOne]
  | succ m ih =>
    rw [ncPow, ncMul_assoc, ih, ← ncMul_assoc, ncMul_comm_ncPow_right hcomm, ncMul_assoc]

private lemma ncPow_add_of_comm [CommSemiring R] {f g : NCSeries N R}
    (hcomm : ncMul f g = ncMul g f) (n : ℕ) :
    ncPow (f + g) n =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : R) • ncMul (ncPow f k) (ncPow g (n - k)) := by
  induction n with
  | zero => simp [ncPow, ncOne_ncMul]
  | succ n ih =>
    rw [ncPow, ih, add_ncMul, ncMul_sum_right, ncMul_sum_right]
    have h1 :
        ∑ k ∈ Finset.range (n + 1),
          ncMul f ((Nat.choose n k : R) • ncMul (ncPow f k) (ncPow g (n - k))) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : R) • ncMul (ncPow f (k + 1)) (ncPow g (n - k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ncMul_smul, ← ncMul_assoc, ← ncPow]
    have h2 :
        ∑ k ∈ Finset.range (n + 1),
          ncMul g ((Nat.choose n k : R) • ncMul (ncPow f k) (ncPow g (n - k))) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : R) • ncMul (ncPow f k) (ncPow g (n + 1 - k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [ncMul_smul, ← ncMul_assoc, ncMul_comm_ncPow_right hcomm.symm, ncMul_assoc]
      have hsub : n - k + 1 = n + 1 - k := by omega
      rw [← hsub]; rfl
    rw [h1, h2]
    rw [Finset.sum_range_succ
      (fun k => (Nat.choose n k : R) • ncMul (ncPow f (k + 1)) (ncPow g (n - k))) n]
    rw [Finset.sum_range_succ'
      (fun k => (Nat.choose n k : R) • ncMul (ncPow f k) (ncPow g (n + 1 - k))) n]
    rw [Finset.sum_range_succ'
      (fun k => (Nat.choose (n + 1) k : R) • ncMul (ncPow f k) (ncPow g (n + 1 - k))) (n + 1)]
    rw [Finset.sum_range_succ
      (fun k => (Nat.choose (n + 1) (k + 1) : R) •
        ncMul (ncPow f (k + 1)) (ncPow g (n + 1 - (k + 1)))) n]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      Nat.cast_one, one_smul, Nat.add_sub_add_right]
    have hmid :
        (∑ k ∈ Finset.range n, (Nat.choose n k : R) • ncMul (ncPow f (k + 1)) (ncPow g (n - k))) +
        (∑ k ∈ Finset.range n,
          (Nat.choose n (k + 1) : R) • ncMul (ncPow f (k + 1)) (ncPow g (n - k))) =
        ∑ k ∈ Finset.range n,
          (Nat.choose (n + 1) (k + 1) : R) • ncMul (ncPow f (k + 1)) (ncPow g (n - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← add_smul, ← Nat.cast_add, Nat.choose_succ_succ]
    rw [← hmid]
    abel

private lemma ncInv_nil [Ring R] (f : NCSeries N R) : ncInv f [] = 1 := by
  simp [ncInv, ncPow, ncOne]

private lemma ncInv_ncMul_self [Ring R] {f : NCSeries N R} (hf : f [] = 1) :
    ncMul (ncInv f) f = ncOne N R := by
  funext w
  set n := w.length
  set a := f - ncOne N R
  have ha : a [] = 0 := by simp [a, hf, ncOne]
  set S : NCSeries N R := ∑ m ∈ Finset.range (n + 1), ((-1 : R) ^ m) • ncPow a m
  have hS : ∀ u, u.length ≤ n → ncInv f u = S u := by
    intro u hu
    simp only [ncInv, S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hu)) fun m _ hm => by
      have hlt : u.length < m := by simp only [Finset.mem_range] at hm; omega
      rw [ncPow_zero_of_lt ha m u hlt, mul_zero]
  rw [ncMul_congr_le hS (fun _ _ => rfl) (le_refl n)]
  have hf_eq : f = ncOne N R + a := by simp [a]
  rw [hf_eq, ncMul_add, ncMul_ncOne, Pi.add_apply]
  have hSa : ncMul S a = ∑ m ∈ Finset.range (n + 1), ((-1 : R) ^ m) • ncPow a (m + 1) := by
    simp only [S, ncMul_sum_left]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : ncMul (((-1 : R) ^ m) • ncPow a m) a = ((-1 : R) ^ m) • ncMul (ncPow a m) a := by
      funext u; simp [ncMul, Finset.mul_sum, mul_assoc]
    rw [this, ← ncPow_succ_right]
  rw [hSa]
  simp only [S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_range_succ' (fun m => (-1 : R) ^ m * ncPow a m w) n,
      Finset.sum_range_succ (fun m => (-1 : R) ^ m * ncPow a (m + 1) w) n]
  have hzero : ncPow a (n + 1) w = 0 := ncPow_zero_of_lt ha (n + 1) w (Nat.lt_succ_self n)
  rw [hzero, mul_zero, add_zero, pow_zero, one_mul]
  have h0 : ncPow a 0 w = ncOne N R w := rfl
  rw [h0]
  have hcancel :
      (∑ k ∈ Finset.range n, (-1 : R) ^ (k + 1) * ncPow a (k + 1) w) +
      (∑ k ∈ Finset.range n, (-1 : R) ^ k * ncPow a (k + 1) w) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [pow_succ, mul_neg_one, neg_mul, neg_add_cancel]
  calc
    (∑ k ∈ Finset.range n, (-1 : R) ^ (k + 1) * ncPow a (k + 1) w) + ncOne N R w +
      ∑ k ∈ Finset.range n, (-1 : R) ^ k * ncPow a (k + 1) w
      = ((∑ k ∈ Finset.range n, (-1 : R) ^ (k + 1) * ncPow a (k + 1) w) +
         ∑ k ∈ Finset.range n, (-1 : R) ^ k * ncPow a (k + 1) w) + ncOne N R w := by abel
    _ = ncOne N R w := by rw [hcancel, zero_add]

private lemma ncMul_ncInv_self [Ring R] {f : NCSeries N R} (hf : f [] = 1) :
    ncMul f (ncInv f) = ncOne N R := by
  have h1 : ncMul (ncInv (ncInv f)) (ncInv f) = ncOne N R := ncInv_ncMul_self (ncInv_nil f)
  have h2 : ncMul (ncInv f) f = ncOne N R := ncInv_ncMul_self hf
  have h3 : ncInv (ncInv f) = f := by
    calc ncInv (ncInv f) = ncMul (ncInv (ncInv f)) (ncOne N R) := (ncMul_ncOne _).symm
      _ = ncMul (ncInv (ncInv f)) (ncMul (ncInv f) f) := by rw [h2]
      _ = ncMul (ncMul (ncInv (ncInv f)) (ncInv f)) f := (ncMul_assoc _ _ _).symm
      _ = ncMul (ncOne N R) f := by rw [h1]
      _ = f := ncOne_ncMul f
  rw [h3] at h1
  exact h1

private lemma ncInv_unique_left [Ring R] {f g : NCSeries N R} (hf : f [] = 1)
    (h : ncMul g f = ncOne N R) : g = ncInv f := by
  calc g = ncMul g (ncOne N R) := (ncMul_ncOne g).symm
    _ = ncMul g (ncMul f (ncInv f)) := by rw [ncMul_ncInv_self hf]
    _ = ncMul (ncMul g f) (ncInv f) := (ncMul_assoc _ _ _).symm
    _ = ncMul (ncOne N R) (ncInv f) := by rw [h]
    _ = ncInv f := ncOne_ncMul _

private lemma ncMul_continuous [Semiring R] [TopologicalSpace R] [ContinuousAdd R]
    [ContinuousMul R] :
    Continuous (fun p : NCSeries N R × NCSeries N R => ncMul p.1 p.2) := by
  refine continuous_pi fun w => ?_
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_apply (w.take i)).comp continuous_fst).mul
    ((continuous_apply (w.drop i)).comp continuous_snd)

end NCAlgebra

/-! ### Section 2: Formal exponential & logarithm via truncated polynomial derivatives -/

section ExpLog

variable {N ℓ : ℕ} [Fact (Nat.Prime ℓ)]

private lemma ncExp_nil (L : NCSeries N ℚ_[ℓ]) : ncExp L [] = 1 := by
  simp [ncExp, ncPow, ncOne]

private lemma ncLog_nil (g : NCSeries N ℚ_[ℓ]) : ncLog g [] = 0 := by
  simp [ncLog]

private lemma ncExp_add_of_comm {L₁ L₂ : NCSeries N ℚ_[ℓ]}
    (h1 : L₁ [] = 0) (h2 : L₂ [] = 0) (hcomm : ncMul L₁ L₂ = ncMul L₂ L₁) :
    ncExp (L₁ + L₂) = ncMul (ncExp L₁) (ncExp L₂) := by
  funext w
  set n := w.length
  set E₁ : NCSeries N ℚ_[ℓ] :=
    ∑ j ∈ Finset.range (n + 1), ((j.factorial : ℚ_[ℓ])⁻¹) • ncPow L₁ j
  set E₂ : NCSeries N ℚ_[ℓ] :=
    ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℚ_[ℓ])⁻¹) • ncPow L₂ k
  have hE₁ : ∀ u, u.length ≤ n → ncExp L₁ u = E₁ u := by
    intro u hu
    simp only [ncExp, E₁, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hu)) fun m _ hm => by
      have hlt : u.length < m := by simp only [Finset.mem_range] at hm; omega
      rw [ncPow_zero_of_lt h1 m u hlt, mul_zero]
  have hE₂ : ∀ u, u.length ≤ n → ncExp L₂ u = E₂ u := by
    intro u hu
    simp only [ncExp, E₂, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hu)) fun m _ hm => by
      have hlt : u.length < m := by simp only [Finset.mem_range] at hm; omega
      rw [ncPow_zero_of_lt h2 m u hlt, mul_zero]
  rw [ncMul_congr_le hE₁ hE₂ (le_refl n)]
  simp only [E₁, E₂, ncMul_sum_left, ncMul_sum_right, smul_ncMul, ncMul_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ncExp]
  have hbin :
      ∑ m ∈ Finset.range (n + 1), ((m.factorial : ℚ_[ℓ])⁻¹) * ncPow (L₁ + L₂) m w =
      ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        ((j.factorial : ℚ_[ℓ])⁻¹ * ((m - j).factorial : ℚ_[ℓ])⁻¹) *
          ncMul (ncPow L₁ j) (ncPow L₂ (m - j)) w := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ncPow_add_of_comm hcomm m, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    congr 1
    have hfacQ : ((Nat.choose m j : ℚ_[ℓ]) * (j.factorial : ℚ_[ℓ]) *
        ((m - j).factorial : ℚ_[ℓ])) = (m.factorial : ℚ_[ℓ]) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
    have hj0 : (j.factorial : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hmj0 : ((m - j).factorial : ℚ_[ℓ]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
    have hch0 : (Nat.choose m j : ℚ_[ℓ]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hjm))
    rw [← hfacQ]
    field_simp [hj0, hmj0, hch0]
  rw [hbin]
  have hzero : ∀ j k, n < j + k → ncMul (ncPow L₁ j) (ncPow L₂ k) w = 0 := by
    intro j k hjk
    simp only [ncMul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hile : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hij : i < j
    · have hlt : (w.take i).length < j := by rw [List.length_take]; omega
      rw [ncPow_zero_of_lt h1 j (w.take i) hlt, zero_mul]
    · have hlt : (w.drop i).length < k := by rw [List.length_drop]; omega
      rw [ncPow_zero_of_lt h2 k (w.drop i) hlt, mul_zero]
  have hrhs :
      (∑ k ∈ Finset.range (n + 1), (k.factorial : ℚ_[ℓ])⁻¹ *
        ∑ j ∈ Finset.range (n + 1), (j.factorial : ℚ_[ℓ])⁻¹ * ncMul (ncPow L₁ j) (ncPow L₂ k) w) =
      ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        (((p.1.factorial : ℚ_[ℓ])⁻¹ * (p.2.factorial : ℚ_[ℓ])⁻¹) *
          ncMul (ncPow L₁ p.1) (ncPow L₂ p.2) w) := by
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hrhs]
  have hlhs :
      ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        ((j.factorial : ℚ_[ℓ])⁻¹ * ((m - j).factorial : ℚ_[ℓ])⁻¹) *
          ncMul (ncPow L₁ j) (ncPow L₂ (m - j)) w =
      ∑ q ∈ (Finset.range (n + 1)).sigma (fun m => Finset.range (m + 1)),
        ((q.2.factorial : ℚ_[ℓ])⁻¹ * ((q.1 - q.2).factorial : ℚ_[ℓ])⁻¹) *
          ncMul (ncPow L₁ q.2) (ncPow L₂ (q.1 - q.2)) w := by
    rw [Finset.sum_sigma]
  rw [hlhs]
  have hsub :
      ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        (((p.1.factorial : ℚ_[ℓ])⁻¹ * (p.2.factorial : ℚ_[ℓ])⁻¹) *
          ncMul (ncPow L₁ p.1) (ncPow L₂ p.2) w) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        (fun p => p.1 + p.2 ≤ n),
        (((p.1.factorial : ℚ_[ℓ])⁻¹ * (p.2.factorial : ℚ_[ℓ])⁻¹) *
          ncMul (ncPow L₁ p.1) (ncPow L₂ p.2) w) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
    simp only [Finset.mem_filter, not_and, not_le] at hnot
    rw [hzero p.1 p.2 (hnot hp), mul_zero]
  rw [hsub]
  refine Finset.sum_nbij (fun q => (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  · intro q₁ hq₁ q₂ hq₂ heq
    rcases q₁ with ⟨m₁, j₁⟩; rcases q₂ with ⟨m₂, j₂⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq₁ hq₂
    simp only [Prod.mk.injEq] at heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq]; omega
  · intro p hp
    rcases p with ⟨a, b⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    refine ⟨⟨a + b, a⟩, ?_, by simp⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
  · intro _ _; rfl

private noncomputable def evalNC (a : NCSeries N ℚ_[ℓ]) (p : Polynomial ℚ_[ℓ]) :
    NCSeries N ℚ_[ℓ] :=
  ∑ k ∈ p.support, (p.coeff k) • ncPow a k

private lemma evalNC_eq_sum_range {a : NCSeries N ℚ_[ℓ]} (p : Polynomial ℚ_[ℓ]) {M : ℕ}
    (hM : p.natDegree < M) :
    evalNC a p = ∑ k ∈ Finset.range M, (p.coeff k) • ncPow a k := by
  simp only [evalNC]
  refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr
    (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp k hk) hM)) fun k _ hk => ?_
  rw [Polynomial.notMem_support_iff.mp hk, zero_smul]

private lemma evalNC_zero (a : NCSeries N ℚ_[ℓ]) : evalNC a 0 = 0 := by
  simp [evalNC]

private lemma evalNC_C (a : NCSeries N ℚ_[ℓ]) (c : ℚ_[ℓ]) :
    evalNC a (Polynomial.C c) = c • ncOne N ℚ_[ℓ] := by
  rw [evalNC_eq_sum_range (M := 1) _ (by simp)]
  simp [ncPow]

private lemma evalNC_X (a : NCSeries N ℚ_[ℓ]) : evalNC a Polynomial.X = a := by
  rw [evalNC_eq_sum_range (M := 2) _ (by simp)]
  simp [Finset.sum_range_succ, ncPow_one]

private lemma evalNC_add (a : NCSeries N ℚ_[ℓ]) (p q : Polynomial ℚ_[ℓ]) :
    evalNC a (p + q) = evalNC a p + evalNC a q := by
  set M := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < M := by omega
  have hq : q.natDegree < M := by omega
  have hpq : (p + q).natDegree < M := lt_of_le_of_lt (Polynomial.natDegree_add_le p q) (by omega)
  rw [evalNC_eq_sum_range (p + q) hpq, evalNC_eq_sum_range p hp, evalNC_eq_sum_range q hq,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_add, add_smul]

private lemma evalNC_smul (a : NCSeries N ℚ_[ℓ]) (c : ℚ_[ℓ]) (p : Polynomial ℚ_[ℓ]) :
    evalNC a (c • p) = c • evalNC a p := by
  set M := p.natDegree + 1
  have hp : p.natDegree < M := Nat.lt_succ_self _
  have hcp : (c • p).natDegree < M := lt_of_le_of_lt (Polynomial.natDegree_smul_le c p) hp
  rw [evalNC_eq_sum_range (c • p) hcp, evalNC_eq_sum_range p hp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_smul, smul_eq_mul, smul_smul]

private lemma evalNC_monomial (a : NCSeries N ℚ_[ℓ]) (k : ℕ) (r : ℚ_[ℓ]) :
    evalNC a (Polynomial.monomial k r) = r • ncPow a k := by
  by_cases hr : r = 0
  · simp [hr, evalNC_zero]
  · simp [evalNC, Polynomial.support_monomial k hr]

private lemma evalNC_mul (a : NCSeries N ℚ_[ℓ]) (p q : Polynomial ℚ_[ℓ]) :
    evalNC a (p * q) = ncMul (evalNC a p) (evalNC a q) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_mul, evalNC_add, evalNC_add, add_ncMul, ih₁, ih₂]
  | monomial n c =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ jh₁ jh₂ =>
      rw [mul_add, evalNC_add, evalNC_add, ncMul_add, jh₁, jh₂]
    | monomial m d =>
      rw [Polynomial.monomial_mul_monomial, evalNC_monomial, evalNC_monomial, evalNC_monomial,
          smul_ncMul, ncMul_smul, smul_smul, ← ncPow_add]

private lemma evalNC_pow (a : NCSeries N ℚ_[ℓ]) (p : Polynomial ℚ_[ℓ]) (k : ℕ) :
    evalNC a (p ^ k) = ncPow (evalNC a p) k := by
  induction k with
  | zero => rw [pow_zero, ← Polynomial.C_1, evalNC_C, one_smul, ncPow]
  | succ k ih => rw [pow_succ', evalNC_mul, ih, ncPow]

private lemma evalNC_comp (a : NCSeries N ℚ_[ℓ]) (p q : Polynomial ℚ_[ℓ]) :
    evalNC a (p.comp q) = evalNC (evalNC a q) p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, evalNC_add, evalNC_add, ih₁, ih₂]
  | monomial n c =>
    rw [Polynomial.monomial_comp, evalNC_monomial, evalNC_mul, evalNC_C, evalNC_pow,
        smul_ncMul, ncOne_ncMul]

private lemma evalNC_congr_mod {a : NCSeries N ℚ_[ℓ]} (ha : a [] = 0)
    {p q : Polynomial ℚ_[ℓ]} {n : ℕ}
    (h : ∀ k ≤ n, p.coeff k = q.coeff k) {w : List (Fin N)} (hw : w.length ≤ n) :
    evalNC a p w = evalNC a q w := by
  set M := max (max p.natDegree q.natDegree) n + 1
  have hpM : p.natDegree < M := by omega
  have hqM : q.natDegree < M := by omega
  rw [evalNC_eq_sum_range p hpM, evalNC_eq_sum_range q hqM]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ≤ n
  · rw [h k hk]
  · have hlt : w.length < k := by omega
    rw [ncPow_zero_of_lt ha k w hlt, mul_zero, mul_zero]

private noncomputable def expPoly (n : ℕ) : Polynomial ℚ_[ℓ] :=
  ∑ m ∈ Finset.range (n + 1), Polynomial.monomial m ((m.factorial : ℚ_[ℓ])⁻¹)

private noncomputable def logPoly (n : ℕ) : Polynomial ℚ_[ℓ] :=
  ∑ m ∈ Finset.Icc 1 n, Polynomial.monomial m ((-1 : ℚ_[ℓ]) ^ (m - 1) * (m : ℚ_[ℓ])⁻¹)

private lemma coeff_expPoly (n k : ℕ) :
    (expPoly (ℓ := ℓ) n).coeff k = if k ≤ n then ((k.factorial : ℚ_[ℓ])⁻¹) else 0 := by
  simp only [expPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hk : k ≤ n
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro m _ hmk; simp [hmk]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun m hm => ?_
    have : m ≠ k := by have := Finset.mem_range.mp hm; omega
    simp [this]

private lemma coeff_logPoly (n k : ℕ) :
    (logPoly (ℓ := ℓ) n).coeff k =
      if 1 ≤ k ∧ k ≤ n then (-1 : ℚ_[ℓ]) ^ (k - 1) * (k : ℚ_[ℓ])⁻¹ else 0 := by
  simp only [logPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro m _ hmk; simp [hmk]
    · intro h; exact absurd (Finset.mem_Icc.mpr hk) h
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmem := Finset.mem_Icc.mp hm
    have : m ≠ k := by intro heq; subst heq; exact hk hmem
    simp [this]

private lemma deriv_expPoly_coeff (n k : ℕ) (hk : k < n) :
    (Polynomial.derivative (expPoly (ℓ := ℓ) n)).coeff k =
      (expPoly (ℓ := ℓ) n).coeff k := by
  rw [Polynomial.coeff_derivative, coeff_expPoly, coeff_expPoly,
      if_pos (by omega : k + 1 ≤ n), if_pos (by omega : k ≤ n)]
  have hk1 : ((k : ℚ_[ℓ]) + 1) ≠ 0 := by
    have : ((k + 1 : ℕ) : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simpa using this
  have hkf : (k.factorial : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hk1, hkf]

private lemma deriv_logPoly_coeff (n k : ℕ) (hk : k < n) :
    (Polynomial.derivative (logPoly (ℓ := ℓ) n)).coeff k = (-1 : ℚ_[ℓ]) ^ k := by
  rw [Polynomial.coeff_derivative, coeff_logPoly, if_pos ⟨by omega, by omega⟩]
  have hk1 : ((k : ℚ_[ℓ]) + 1) ≠ 0 := by
    have : ((k + 1 : ℕ) : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simpa using this
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp [hk1]

private lemma one_add_X_mul_deriv_logPoly (n k : ℕ) (hk : k < n) :
    ((1 + Polynomial.X) * Polynomial.derivative (logPoly (ℓ := ℓ) n)).coeff k =
      if k = 0 then 1 else 0 := by
  rw [add_mul, one_mul, Polynomial.coeff_add]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, add_zero, deriv_logPoly_coeff n 0 hk]
    simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Polynomial.coeff_X_mul, deriv_logPoly_coeff n (k + 1) hk,
        deriv_logPoly_coeff n k (by omega), pow_succ, mul_neg_one, neg_add_cancel]

private lemma coeff_mul_congr {p₁ p₂ q₁ q₂ : Polynomial ℚ_[ℓ]} {n : ℕ}
    (hp : ∀ k < n, p₁.coeff k = p₂.coeff k) (hq : ∀ k < n, q₁.coeff k = q₂.coeff k)
    {k : ℕ} (hk : k < n) :
    (p₁ * q₁).coeff k = (p₂ * q₂).coeff k := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsum : x.1 + x.2 = k := by simpa using hx
  rw [hp x.1 (by omega), hq x.2 (by omega)]

private lemma coeff_comp_congr_left {p₁ p₂ q : Polynomial ℚ_[ℓ]} {n : ℕ}
    (hq0 : q.coeff 0 = 0) (hp : ∀ k < n, p₁.coeff k = p₂.coeff k)
    {k : ℕ} (hk : k < n) :
    (p₁.comp q).coeff k = (p₂.comp q).coeff k := by
  have hpow0 : ∀ m, k < m → (q ^ m).coeff k = 0 := by
    intro m hm
    obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hq0
    rw [hr, mul_pow, Polynomial.coeff_X_pow_mul']
    exact if_neg (by omega)
  set M := max (max p₁.natDegree p₂.natDegree) n + 1
  have hcomp : ∀ p : Polynomial ℚ_[ℓ], p.natDegree < M →
      (p.comp q).coeff k = ∑ m ∈ Finset.range M, p.coeff m * (q ^ m).coeff k := by
    intro p hpM
    have hp_eq : p = ∑ m ∈ Finset.range M, Polynomial.monomial m (p.coeff m) := by
      ext j
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hj : j < M
      · rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hmj; simp [hmj]
        · intro h; exact absurd (Finset.mem_range.mpr hj) h
      · rw [Finset.sum_eq_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · intro m hm; have := Finset.mem_range.mp hm; simp [show m ≠ j by omega]
    conv_lhs => rw [hp_eq]
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul]
  rw [hcomp p₁ (by omega), hcomp p₂ (by omega)]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m < n
  · rw [hp m hm]
  · rw [hpow0 m (by omega), mul_zero, mul_zero]

private lemma expPoly_comp_logPoly_coeff (n : ℕ) :
    ∀ k ≤ n, ((expPoly (ℓ := ℓ) n).comp (logPoly (ℓ := ℓ) n)).coeff k =
      (1 + Polynomial.X : Polynomial ℚ_[ℓ]).coeff k := by
  set E := expPoly (ℓ := ℓ) n
  set L := logPoly (ℓ := ℓ) n
  set P := E.comp L
  have hL0 : L.coeff 0 = 0 := by simp [L, coeff_logPoly]
  have hP0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
        ← Polynomial.coeff_zero_eq_eval_zero, hL0, ← Polynomial.coeff_zero_eq_eval_zero,
        coeff_expPoly]
    simp
  have hdiff : ∀ k < n, ((1 + Polynomial.X) * Polynomial.derivative P).coeff k = P.coeff k := by
    intro k hk
    have hchain : Polynomial.derivative P =
        (Polynomial.derivative E).comp L * Polynomial.derivative L := by
      rw [Polynomial.derivative_comp, mul_comm]
    rw [hchain, ← mul_assoc, mul_comm (1 + Polynomial.X), mul_assoc]
    have h1 := coeff_mul_congr
      (p₁ := (Polynomial.derivative E).comp L) (p₂ := P)
      (q₁ := (1 + Polynomial.X) * Polynomial.derivative L) (q₂ := 1)
      (fun j hj => coeff_comp_congr_left hL0 (deriv_expPoly_coeff n) hj)
      (fun j hj => by
        rw [one_add_X_mul_deriv_logPoly n j hj]
        simp [Polynomial.coeff_one])
      hk
    simpa [mul_comm] using h1
  intro k hk
  induction k with
  | zero => simpa using hP0
  | succ k ih =>
    have hdk := hdiff k (by omega)
    rw [add_mul, one_mul, Polynomial.coeff_add] at hdk
    cases k with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, add_zero, Polynomial.coeff_derivative] at hdk
      simpa [hP0, Polynomial.coeff_one, Polynomial.coeff_X] using hdk
    | succ k =>
      have ih1 := ih (by omega)
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_derivative] at hdk
      cases k with
      | zero =>
        simp only [zero_add, Nat.cast_zero, Nat.cast_one, mul_one] at hdk
        have hP1 : P.coeff 1 = 1 := by
          simpa [Polynomial.coeff_one, Polynomial.coeff_X] using ih1
        rw [hP1] at hdk
        have h2 : (2 : ℚ_[ℓ]) ≠ 0 := by norm_num
        have hP2 : P.coeff 2 * (2 : ℚ_[ℓ]) = 0 := by
          have : P.coeff 2 * (1 + 1) + 1 = 1 := hdk
          have h11 : (1 : ℚ_[ℓ]) + 1 = 2 := by norm_num
          rw [h11] at this
          exact add_right_cancel (this.trans (zero_add 1).symm)
        have hzero := (mul_eq_zero.mp hP2).resolve_right h2
        simpa [Polynomial.coeff_one, Polynomial.coeff_X] using hzero
      | succ k =>
        have hPk : P.coeff (k + 2) = 0 := by
          simpa [Polynomial.coeff_one, Polynomial.coeff_X] using ih1
        rw [hPk, zero_mul, add_zero] at hdk
        have hne : ((k + 2 : ℕ) : ℚ_[ℓ]) + 1 ≠ 0 := by
          have h3 : ((k + 3 : ℕ) : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          intro h; apply h3; push_cast at h ⊢; linear_combination h
        have hzero := (mul_eq_zero.mp hdk).resolve_right hne
        simpa [Polynomial.coeff_one, Polynomial.coeff_X] using hzero

private lemma logPoly_comp_expPoly_sub_one_coeff (n : ℕ) :
    ∀ k ≤ n, ((logPoly (ℓ := ℓ) n).comp (expPoly (ℓ := ℓ) n - 1)).coeff k =
      (Polynomial.X : Polynomial ℚ_[ℓ]).coeff k := by
  set E := expPoly (ℓ := ℓ) n
  set L := logPoly (ℓ := ℓ) n
  set Q := L.comp (E - 1)
  have hE10 : (E - 1).coeff 0 = 0 := by simp [E, coeff_expPoly]
  have hQ0 : Q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
        ← Polynomial.coeff_zero_eq_eval_zero, hE10, ← Polynomial.coeff_zero_eq_eval_zero,
        coeff_logPoly]
    simp
  have hderivQ : ∀ k < n, (Polynomial.derivative Q).coeff k = (1 : Polynomial ℚ_[ℓ]).coeff k := by
    intro k hk
    have hchain : Polynomial.derivative Q =
        (Polynomial.derivative L).comp (E - 1) * Polynomial.derivative (E - 1) := by
      rw [Polynomial.derivative_comp, mul_comm]
    rw [hchain, Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero]
    have h1 := coeff_mul_congr
      (p₁ := (Polynomial.derivative L).comp (E - 1))
      (p₂ := (Polynomial.derivative L).comp (E - 1))
      (q₁ := Polynomial.derivative E) (q₂ := E)
      (fun _ _ => rfl) (deriv_expPoly_coeff n) hk
    rw [h1, mul_comm]
    have hEeq : E = (1 + Polynomial.X).comp (E - 1) := by
      simp [Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
    have hprod : E * (Polynomial.derivative L).comp (E - 1) =
        ((1 + Polynomial.X) * Polynomial.derivative L).comp (E - 1) := by
      rw [Polynomial.mul_comp, ← hEeq]
    rw [hprod]
    have h2 := coeff_comp_congr_left hE10
      (p₁ := (1 + Polynomial.X) * Polynomial.derivative L) (p₂ := 1)
      (fun j hj => by
        rw [one_add_X_mul_deriv_logPoly n j hj]
        simp [Polynomial.coeff_one])
      hk
    simpa [Polynomial.one_comp] using h2
  intro k hk
  cases k with
  | zero => simpa using hQ0
  | succ k =>
    have hd := hderivQ k (by omega)
    rw [Polynomial.coeff_derivative] at hd
    cases k with
    | zero =>
      simp only [Polynomial.coeff_one_zero, Polynomial.coeff_X_one, Nat.cast_zero, zero_add,
        mul_one] at hd ⊢
      exact hd
    | succ k =>
      have hne : ((k + 1 : ℕ) : ℚ_[ℓ]) + 1 ≠ 0 := by
        have h2 : ((k + 2 : ℕ) : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        intro h; apply h2; push_cast at h ⊢; linear_combination h
      simp only [Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte, Polynomial.coeff_X] at hd ⊢
      exact (mul_eq_zero.mp hd).resolve_right hne

private lemma ncExp_eq_evalNC {L : NCSeries N ℚ_[ℓ]} (hL : L [] = 0) {w : List (Fin N)}
    {n : ℕ} (hw : w.length ≤ n) :
    ncExp L w = evalNC L (expPoly n) w := by
  have hdeg : (expPoly (ℓ := ℓ) n).natDegree < n + 1 := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨Nat.zero_lt_succ n, fun m hm => ?_⟩
    exact lt_of_le_of_lt (Polynomial.natDegree_monomial_le _) (Finset.mem_range.mp hm)
  rw [evalNC_eq_sum_range _ hdeg]
  simp only [ncExp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hw)) fun m _ hm => ?_).trans ?_
  · have hlt : w.length < m := by simp only [Finset.mem_range] at hm; omega
    rw [ncPow_zero_of_lt hL m w hlt, mul_zero]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [coeff_expPoly, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]

private lemma ncLog_eq_evalNC {g : NCSeries N ℚ_[ℓ]} (hg : g [] = 1) {w : List (Fin N)}
    {n : ℕ} (hw : w.length ≤ n) :
    ncLog g w = evalNC (g - ncOne N ℚ_[ℓ]) (logPoly n) w := by
  have ha : (g - ncOne N ℚ_[ℓ]) [] = 0 := by simp [hg, ncOne]
  have hdeg : (logPoly (ℓ := ℓ) n).natDegree < n + 1 := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨Nat.zero_lt_succ n, fun m hm => ?_⟩
    exact lt_of_le_of_lt (Polynomial.natDegree_monomial_le _)
      (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
  rw [evalNC_eq_sum_range _ hdeg]
  simp only [ncLog, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsub : Finset.Icc 1 w.length ⊆ Finset.range (n + 1) := by
    intro m hm; have := Finset.mem_Icc.mp hm; exact Finset.mem_range.mpr (by omega)
  trans ∑ m ∈ Finset.Icc 1 w.length, (logPoly (ℓ := ℓ) n).coeff m * ncPow (g - ncOne N ℚ_[ℓ]) m w
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hmem := Finset.mem_Icc.mp hm
    rw [coeff_logPoly, if_pos ⟨hmem.1, le_trans hmem.2 hw⟩]
  · refine Finset.sum_subset hsub fun m hm hnot => ?_
    rw [coeff_logPoly]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hlt : w.length < m := by
        simp only [Finset.mem_Icc, not_and, not_le] at hnot
        exact hnot (by omega)
      rw [ncPow_zero_of_lt ha m w hlt, mul_zero]

private lemma ncExp_ncLog {g : NCSeries N ℚ_[ℓ]} (hg : g [] = 1) :
    ncExp (ncLog g) = g := by
  funext w
  set n := w.length
  set a := g - ncOne N ℚ_[ℓ]
  have ha : a [] = 0 := by simp [a, hg, ncOne]
  have hlog : ∀ u, u.length ≤ n → ncLog g u = evalNC a (logPoly n) u :=
    fun u hu => ncLog_eq_evalNC hg hu
  have hEL : evalNC a (logPoly n) [] = 0 := by rw [← hlog [] (Nat.zero_le n), ncLog_nil]
  have h1 : ncExp (ncLog g) w = ncExp (evalNC a (logPoly n)) w := by
    simp only [ncExp]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ncPow_congr_le hlog m w (le_refl n)]
  rw [h1, ncExp_eq_evalNC hEL (le_refl n), ← evalNC_comp]
  rw [evalNC_congr_mod ha (expPoly_comp_logPoly_coeff n) (le_refl n)]
  rw [evalNC_add, ← Polynomial.C_1, evalNC_C, one_smul, evalNC_X]
  simp [a]

private lemma ncLog_ncExp {L : NCSeries N ℚ_[ℓ]} (hL : L [] = 0) :
    ncLog (ncExp L) = L := by
  funext w
  set n := w.length
  have hexp : ∀ u, u.length ≤ n →
      (ncExp L - ncOne N ℚ_[ℓ]) u = evalNC L (expPoly n - 1) u := by
    intro u hu
    have hsub_poly : expPoly (ℓ := ℓ) n - 1 = expPoly n + (-1 : ℚ_[ℓ]) • Polynomial.C 1 := by
      simp [sub_eq_add_neg]
    rw [hsub_poly, evalNC_add, evalNC_smul, evalNC_C, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, ncExp_eq_evalNC hL hu]
    simp [sub_eq_add_neg]
  have hE1 : evalNC L (expPoly n - 1) [] = 0 := by
    rw [← hexp [] (Nat.zero_le n)]; simp [ncExp_nil, ncOne]
  have h1 : ncLog (ncExp L) w = evalNC (evalNC L (expPoly n - 1)) (logPoly n) w := by
    rw [ncLog_eq_evalNC (ncExp_nil L) (le_refl n)]
    have hdeg : (logPoly (ℓ := ℓ) n).natDegree < n + 1 := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.zero_lt_succ n, fun m hm => ?_⟩
      exact lt_of_le_of_lt (Polynomial.natDegree_monomial_le _)
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
    rw [evalNC_eq_sum_range _ hdeg, evalNC_eq_sum_range _ hdeg]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ncPow_congr_le hexp m w (le_refl n)]
  rw [h1, ← evalNC_comp, evalNC_congr_mod hL (logPoly_comp_expPoly_sub_one_coeff n) (le_refl n),
      evalNC_X]

private lemma ncLog_ncMul_of_comm {g₁ g₂ : NCSeries N ℚ_[ℓ]} (h1 : g₁ [] = 1) (h2 : g₂ [] = 1)
    (hcomm : ncMul g₁ g₂ = ncMul g₂ g₁) :
    ncLog (ncMul g₁ g₂) = ncLog g₁ + ncLog g₂ := by
  have hcomm_sub : ncMul (g₁ - ncOne N ℚ_[ℓ]) (g₂ - ncOne N ℚ_[ℓ]) =
      ncMul (g₂ - ncOne N ℚ_[ℓ]) (g₁ - ncOne N ℚ_[ℓ]) := by
    simp only [sub_ncMul, ncMul_sub, ncOne_ncMul, ncMul_ncOne, hcomm]
    abel
  have hcomm_log : ncMul (ncLog g₁) (ncLog g₂) = ncMul (ncLog g₂) (ncLog g₁) := by
    funext w
    set n := w.length
    have hl1 : ∀ u, u.length ≤ n → ncLog g₁ u = evalNC (g₁ - ncOne N ℚ_[ℓ]) (logPoly n) u :=
      fun u hu => ncLog_eq_evalNC h1 hu
    have hl2 : ∀ u, u.length ≤ n → ncLog g₂ u = evalNC (g₂ - ncOne N ℚ_[ℓ]) (logPoly n) u :=
      fun u hu => ncLog_eq_evalNC h2 hu
    rw [ncMul_congr_le hl1 hl2 (le_refl n), ncMul_congr_le hl2 hl1 (le_refl n)]
    simp only [evalNC, ncMul_sum_left, ncMul_sum_right, smul_ncMul, ncMul_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ncPow_comm hcomm_sub]
    ring
  have hexp := ncExp_add_of_comm (ncLog_nil g₁) (ncLog_nil g₂) hcomm_log
  rw [ncExp_ncLog h1, ncExp_ncLog h2] at hexp
  rw [← hexp, ncLog_ncExp (by simp [ncLog_nil])]

private lemma ncLog_ncOne : ncLog (ncOne N ℚ_[ℓ]) = 0 := by
  funext w
  simp only [ncLog, sub_self, Pi.zero_apply]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [ncPow_zero_base (Finset.mem_Icc.mp hm).1, Pi.zero_apply, mul_zero]

private lemma ncLog_ncPow {g : NCSeries N ℚ_[ℓ]} (hg : g [] = 1) (m : ℕ) :
    ncLog (ncPow g m) = (m : ℚ_[ℓ]) • ncLog g := by
  induction m with
  | zero => simp [ncPow, ncLog_ncOne]
  | succ m ih =>
    have hpow_nil : ncPow g m [] = 1 := by
      clear ih
      induction m with
      | zero => rfl
      | succ k hk => rw [ncPow, ncMul_nil, hg, hk, mul_one]
    rw [ncPow, ncLog_ncMul_of_comm hg hpow_nil (ncMul_comm_ncPow_right rfl m), ih]
    push_cast
    rw [add_smul, one_smul, add_comm]

private lemma ncLog_ncInv {g : NCSeries N ℚ_[ℓ]} (hg : g [] = 1) :
    ncLog (ncInv g) = -(ncLog g) := by
  have h1 : ncMul (ncInv g) g = ncMul g (ncInv g) := by
    rw [ncInv_ncMul_self hg, ncMul_ncInv_self hg]
  have h2 := ncLog_ncMul_of_comm (ncInv_nil g) hg h1
  rw [ncInv_ncMul_self hg, ncLog_ncOne] at h2
  exact eq_neg_of_add_eq_zero_left h2.symm

private lemma ncExp_continuous : Continuous (ncExp (N := N) (ℓ := ℓ)) := by
  refine continuous_pi fun w => ?_
  refine continuous_finsetSum _ fun m _ => ?_
  have hpow : ∀ k, Continuous (fun L : NCSeries N ℚ_[ℓ] => ncPow L k) := by
    intro k
    induction k with
    | zero => exact continuous_const
    | succ k ih => exact ncMul_continuous.comp (continuous_id.prodMk ih)
  exact Continuous.mul continuous_const ((continuous_apply w).comp (hpow m))

private lemma ncLog_continuous : Continuous (ncLog (N := N) (ℓ := ℓ)) := by
  refine continuous_pi fun w => ?_
  refine continuous_finsetSum _ fun m _ => ?_
  have hpow : ∀ k, Continuous (fun g : NCSeries N ℚ_[ℓ] => ncPow (g - ncOne N ℚ_[ℓ]) k) := by
    intro k
    induction k with
    | zero => exact continuous_const
    | succ k ih => exact ncMul_continuous.comp ((continuous_id.sub continuous_const).prodMk ih)
  exact Continuous.mul continuous_const ((continuous_apply w).comp (hpow m))

end ExpLog

/-! ### Section 3: Coproduct `ncCoprod`, `IsGroupLike`, `IsPrimitive`, and `magnusMap` -/

section Coprod

variable {N : ℕ} {R : Type*}

private abbrev NCTensor (N : ℕ) (R : Type*) := List (Fin N) × List (Fin N) → R

private def tOne (N : ℕ) (R : Type*) [Zero R] [One R] : NCTensor N R :=
  fun p => if p.1 = [] ∧ p.2 = [] then 1 else 0

private def tMul [Semiring R] (A B : NCTensor N R) : NCTensor N R :=
  fun p =>
    ∑ i ∈ Finset.range (p.1.length + 1),
      ∑ j ∈ Finset.range (p.2.length + 1),
        A (p.1.take i, p.2.take j) * B (p.1.drop i, p.2.drop j)

private def tPow [Semiring R] (A : NCTensor N R) : ℕ → NCTensor N R
  | 0 => tOne N R
  | n + 1 => tMul A (tPow A n)

private def tTensor [Mul R] (f g : NCSeries N R) : NCTensor N R :=
  fun p => f p.1 * g p.2

private def ncCoprodFn [Add R] [Zero R] (f : NCSeries N R) : NCTensor N R :=
  fun p => ncCoprod p.1 p.2 f

private lemma ncCoprod_nil_left [Add R] [Zero R] (v : List (Fin N)) (f : NCSeries N R) :
    ncCoprod [] v f = f v := rfl

private lemma ncCoprod_cons_nil [Add R] [Zero R] (a : Fin N) (u : List (Fin N))
    (f : NCSeries N R) :
    ncCoprod (a :: u) [] f = f (a :: u) := rfl

private lemma ncCoprod_cons_cons [Add R] [Zero R] (a : Fin N) (u : List (Fin N)) (b : Fin N)
    (v : List (Fin N)) (f : NCSeries N R) :
    ncCoprod (a :: u) (b :: v) f =
      ncCoprod u (b :: v) (fun w => f (a :: w)) +
      ncCoprod (a :: u) v (fun w => f (b :: w)) +
      if a = b then ncCoprod u v (fun w => f (a :: w)) else 0 := rfl

private def deltaWord (N : ℕ) (R : Type*) [Zero R] [One R] (w : List (Fin N)) : NCSeries N R :=
  fun u => if u = w then 1 else 0

private lemma ncCoprod_zero [AddCommMonoid R] (u v : List (Fin N)) :
    ncCoprod u v (0 : NCSeries N R) = 0 := by
  induction u generalizing v with
  | nil => exact rfl
  | cons a u ihu =>
    induction v with
    | nil => exact rfl
    | cons b v ihv =>
      rw [ncCoprod_cons_cons]
      have h1 : (fun w => (0 : NCSeries N R) (a :: w)) = 0 := rfl
      have h2 : (fun w => (0 : NCSeries N R) (b :: w)) = 0 := rfl
      rw [h1, h2, ihu (b :: v), ihv, ihu v]
      split_ifs <;> simp

private lemma ncCoprod_add [AddCommMonoid R] (u v : List (Fin N)) (f g : NCSeries N R) :
    ncCoprod u v (f + g) = ncCoprod u v f + ncCoprod u v g := by
  induction u generalizing v f g with
  | nil => exact rfl
  | cons a u ihu =>
    induction v generalizing f g with
    | nil => exact rfl
    | cons b v ihv =>
      rw [ncCoprod_cons_cons, ncCoprod_cons_cons, ncCoprod_cons_cons]
      have h1 : (fun w => (f + g) (a :: w)) = (fun w => f (a :: w)) + (fun w => g (a :: w)) := rfl
      have h2 : (fun w => (f + g) (b :: w)) = (fun w => f (b :: w)) + (fun w => g (b :: w)) := rfl
      rw [h1, h2, ihu, ihv, ihu]
      split_ifs <;> abel

private lemma ncCoprod_smul [Semiring R] (u v : List (Fin N)) (c : R) (f : NCSeries N R) :
    ncCoprod u v (c • f) = c * ncCoprod u v f := by
  induction u generalizing v f with
  | nil => exact rfl
  | cons a u ihu =>
    induction v generalizing f with
    | nil => exact rfl
    | cons b v ihv =>
      rw [ncCoprod_cons_cons, ncCoprod_cons_cons]
      have h1 : (fun w => (c • f) (a :: w)) = c • (fun w => f (a :: w)) := rfl
      have h2 : (fun w => (c • f) (b :: w)) = c • (fun w => f (b :: w)) := rfl
      rw [h1, h2, ihu, ihv, ihu]
      split_ifs <;> simp [mul_add]

private lemma ncCoprod_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (F : ι → NCSeries N R) (u v : List (Fin N)) :
    ncCoprod u v (∑ a ∈ s, F a) = ∑ a ∈ s, ncCoprod u v (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ncCoprod_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, ncCoprod_add, ih, Finset.sum_insert ha]

private lemma ncCoprod_congr_le [AddCommMonoid R] (u v : List (Fin N))
    {f g : NCSeries N R} (h : ∀ w, w.length ≤ u.length + v.length → f w = g w) :
    ncCoprod u v f = ncCoprod u v g := by
  induction u generalizing v f g with
  | nil => rw [ncCoprod_nil_left, ncCoprod_nil_left]; exact h v (by simp)
  | cons a u ihu =>
    induction v generalizing f g with
    | nil => rw [ncCoprod_cons_nil, ncCoprod_cons_nil]; exact h (a :: u) (by simp)
    | cons b v ihv =>
      rw [ncCoprod_cons_cons, ncCoprod_cons_cons]
      have h1 : ncCoprod u (b :: v) (fun w => f (a :: w)) =
          ncCoprod u (b :: v) (fun w => g (a :: w)) :=
        ihu (b :: v) (fun w hw => h (a :: w) (by simp at hw ⊢; omega))
      have h2 : ncCoprod (a :: u) v (fun w => f (b :: w)) =
          ncCoprod (a :: u) v (fun w => g (b :: w)) :=
        ihv (fun w hw => h (b :: w) (by simp at hw ⊢; omega))
      have h3 : ncCoprod u v (fun w => f (a :: w)) = ncCoprod u v (fun w => g (a :: w)) :=
        ihu v (fun w hw => h (a :: w) (by simp at hw ⊢; omega))
      rw [h1, h2, h3]

private lemma ncCoprod_delta_nil [Semiring R] :
    ncCoprodFn (deltaWord N R []) = tOne N R := by
  funext ⟨u, v⟩
  cases u with
  | nil => cases v <;> simp [ncCoprodFn, ncCoprod_nil_left, deltaWord, tOne]
  | cons a u =>
    cases v with
    | nil => simp [ncCoprodFn, ncCoprod_cons_nil, deltaWord, tOne]
    | cons b v =>
      simp only [ncCoprodFn, ncCoprod_cons_cons, tOne, List.cons_ne_nil, false_and, ↓reduceIte]
      have h0 : ∀ x : Fin N, (fun w => deltaWord N R [] (x :: w)) = 0 := by
        intro x; funext w; simp [deltaWord]
      rw [h0 a, h0 b, ncCoprod_zero, ncCoprod_zero, ncCoprod_zero]
      split_ifs <;> simp

private lemma ncCoprod_delta_singleton [Semiring R] (c : Fin N) (u v : List (Fin N)) :
    ncCoprod u v (deltaWord N R [c]) =
      (if u = [c] ∧ v = [] then 1 else 0) +
      (if u = [] ∧ v = [c] then 1 else 0) +
      (if u = [c] ∧ v = [c] then 1 else 0) := by
  cases u with
  | nil =>
    cases v with
    | nil => simp [ncCoprod_nil_left, deltaWord]
    | cons b v =>
      cases v with
      | nil => by_cases h : b = c <;> simp [ncCoprod_nil_left, deltaWord, h]
      | cons b' v => simp [ncCoprod_nil_left, deltaWord]
  | cons a u =>
    cases v with
    | nil =>
      cases u with
      | nil => by_cases h : a = c <;> simp [ncCoprod_cons_nil, deltaWord, h]
      | cons a' u => simp [ncCoprod_cons_nil, deltaWord]
    | cons b v =>
      rw [ncCoprod_cons_cons]
      have hsh : ∀ x : Fin N, (fun w => deltaWord N R [c] (x :: w)) =
          if x = c then deltaWord N R [] else 0 := by
        intro x; funext w; by_cases hx : x = c <;> simp [deltaWord, hx]
      rw [hsh a, hsh b]
      have hnil : ∀ u' v', ncCoprod u' v' (deltaWord N R []) =
          if u' = [] ∧ v' = [] then 1 else 0 := fun u' v' => by
        have := congrFun (ncCoprod_delta_nil (N := N) (R := R)) (u', v')
        simpa [ncCoprodFn, tOne] using this
      by_cases ha : a = c <;> by_cases hb : b = c
      · subst ha; subst hb; simp [hnil]
      · subst ha; simp [hb, Ne.symm hb, ncCoprod_zero, hnil]
      · subst hb; simp [ha, ncCoprod_zero, hnil]
      · simp [ha, hb, ncCoprod_zero]

private lemma tMul_delta_singleton_part1 [Semiring R] (c : Fin N) (B : NCTensor N R)
    (u v : List (Fin N)) :
    ∑ i ∈ Finset.range (u.length + 1), ∑ j ∈ Finset.range (v.length + 1),
      (if u.take i = [c] ∧ v.take j = [] then (1 : R) else 0) * B (u.drop i, v.drop j) =
    match u with | [] => 0 | a :: u' => if a = c then B (u', v) else 0 := by
  cases u with
  | nil => simp
  | cons a u' =>
    rw [Finset.sum_eq_single 1]
    · rw [Finset.sum_eq_single 0]
      · by_cases ha : a = c <;> simp [ha]
      · intro j hj hj0
        have hv : v.take j ≠ [] := by
          intro h; have := congrArg List.length h
          simp only [List.length_take, List.length_nil] at this
          have := Finset.mem_range.mp hj; omega
        simp [hv]
      · intro h; simp at h
    · intro i hi hi1
      have hile : i ≤ u'.length + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hu : (a :: u').take i ≠ [c] := by
        intro h; have := congrArg List.length h
        simp only [List.length_take, List.length_cons, List.length_nil] at this
        omega
      simp [hu]
    · intro h; simp at h

private lemma tMul_delta_singleton_part2 [Semiring R] (c : Fin N) (B : NCTensor N R)
    (u v : List (Fin N)) :
    ∑ i ∈ Finset.range (u.length + 1), ∑ j ∈ Finset.range (v.length + 1),
      (if u.take i = [] ∧ v.take j = [c] then (1 : R) else 0) * B (u.drop i, v.drop j) =
    match v with | [] => 0 | b :: v' => if b = c then B (u, v') else 0 := by
  cases v with
  | nil => simp
  | cons b v' =>
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 1]
      · by_cases hb : b = c <;> simp [hb]
      · intro j hj hj1
        have hjle : j ≤ v'.length + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hv : (b :: v').take j ≠ [c] := by
          intro h; have := congrArg List.length h
          simp only [List.length_take, List.length_cons, List.length_nil] at this
          omega
        simp [hv]
      · intro h; simp at h
    · intro i hi hi0
      have hu : u.take i ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [List.length_take, List.length_nil] at this
        have := Finset.mem_range.mp hi; omega
      simp [hu]
    · intro h; simp at h

private lemma tMul_delta_singleton_part3 [Semiring R] (c : Fin N) (B : NCTensor N R)
    (u v : List (Fin N)) :
    ∑ i ∈ Finset.range (u.length + 1), ∑ j ∈ Finset.range (v.length + 1),
      (if u.take i = [c] ∧ v.take j = [c] then (1 : R) else 0) * B (u.drop i, v.drop j) =
    match u, v with
    | a :: u', b :: v' => if a = c ∧ b = c then B (u', v') else 0
    | _, _ => 0 := by
  cases u with
  | nil => simp
  | cons a u' =>
    cases v with
    | nil => simp
    | cons b v' =>
      rw [Finset.sum_eq_single 1]
      · rw [Finset.sum_eq_single 1]
        · by_cases ha : a = c <;> by_cases hb : b = c <;> simp [ha, hb]
        · intro j hj hj1
          have hjle : j ≤ v'.length + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hv : (b :: v').take j ≠ [c] := by
            intro h; have := congrArg List.length h
            simp only [List.length_take, List.length_cons, List.length_nil] at this
            omega
          simp [hv]
        · intro h; simp at h
      · intro i hi hi1
        have hile : i ≤ u'.length + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hu : (a :: u').take i ≠ [c] := by
          intro h; have := congrArg List.length h
          simp only [List.length_take, List.length_cons, List.length_nil] at this
          omega
        simp [hu]
      · intro h; simp at h

private lemma tMul_delta_singleton [Semiring R] (c : Fin N) (B : NCTensor N R)
    (u v : List (Fin N)) :
    tMul (ncCoprodFn (deltaWord N R [c])) B (u, v) =
      (match u with | [] => 0 | a :: u' => if a = c then B (u', v) else 0) +
      (match v with | [] => 0 | b :: v' => if b = c then B (u, v') else 0) +
      (match u, v with
       | a :: u', b :: v' => if a = c ∧ b = c then B (u', v') else 0
       | _, _ => 0) := by
  simp only [tMul, ncCoprodFn, ncCoprod_delta_singleton, add_mul, Finset.sum_add_distrib]
  rw [tMul_delta_singleton_part1, tMul_delta_singleton_part2, tMul_delta_singleton_part3]

private lemma ncCoprod_nil_right [Add R] [Zero R] (u : List (Fin N)) (f : NCSeries N R) :
    ncCoprod u [] f = f u := by
  cases u with
  | nil => rfl
  | cons _ _ => rfl

private lemma ncCoprod_delta_cons [Semiring R] (c : Fin N) (w' : List (Fin N)) :
    ncCoprodFn (deltaWord N R (c :: w')) =
      tMul (ncCoprodFn (deltaWord N R [c])) (ncCoprodFn (deltaWord N R w')) := by
  funext ⟨u, v⟩
  rw [tMul_delta_singleton]
  have hsh : ∀ x : Fin N, (fun w => deltaWord N R (c :: w') (x :: w)) =
      if x = c then deltaWord N R w' else 0 := by
    intro x; funext w; by_cases hx : x = c <;> simp [deltaWord, hx]
  cases u with
  | nil =>
    cases v with
    | nil => simp [ncCoprodFn, ncCoprod_nil_left, deltaWord]
    | cons b v =>
      by_cases hb : b = c <;> simp [ncCoprodFn, ncCoprod_nil_left, deltaWord, hb]
  | cons a u =>
    cases v with
    | nil =>
      by_cases ha : a = c <;> simp [ncCoprodFn, ncCoprod_nil_right, deltaWord, ha]
    | cons b v =>
      simp only [ncCoprodFn, ncCoprod_cons_cons, hsh a, hsh b]
      by_cases ha : a = c <;> by_cases hb : b = c
      · subst ha; subst hb; simp
      · subst ha; simp [hb, Ne.symm hb, ncCoprod_zero]
      · subst hb; simp [ha, ncCoprod_zero]
      · simp [ha, hb, ncCoprod_zero]

private lemma tOne_tMul [Semiring R] (A : NCTensor N R) : tMul (tOne N R) A = A := by
  funext ⟨u, v⟩
  simp only [tMul, tOne]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      have hv : v.take j ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [List.length_take, List.length_nil] at this
        have := Finset.mem_range.mp hj; omega
      simp [hv]
    · intro h; simp at h
  · intro i hi hi0
    have hu : u.take i ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this
      have := Finset.mem_range.mp hi; omega
    simp [hu]
  · intro h; simp at h

private lemma tMul_tOne [Semiring R] (A : NCTensor N R) : tMul A (tOne N R) = A := by
  funext ⟨u, v⟩
  simp only [tMul, tOne]
  rw [Finset.sum_eq_single u.length]
  · rw [Finset.sum_eq_single v.length]
    · simp
    · intro j hj hjv
      have hv : v.drop j ≠ [] := by
        intro h; have := congrArg List.length h
        simp only [List.length_drop, List.length_nil] at this
        have := Finset.mem_range.mp hj; omega
      simp [hv]
    · intro h; simp at h
  · intro i hi hiu
    have hu : u.drop i ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at this
      have := Finset.mem_range.mp hi; omega
    simp [hu]
  · intro h; simp at h

private lemma tMul_add [Semiring R] (A B C : NCTensor N R) :
    tMul A (B + C) = tMul A B + tMul A C := by
  funext p; simp [tMul, mul_add, Finset.sum_add_distrib]

private lemma add_tMul [Semiring R] (A B C : NCTensor N R) :
    tMul (A + B) C = tMul A C + tMul B C := by
  funext p; simp [tMul, add_mul, Finset.sum_add_distrib]

private lemma tMul_zero [Semiring R] (A : NCTensor N R) : tMul A 0 = 0 := by
  funext p; simp [tMul]

private lemma zero_tMul [Semiring R] (A : NCTensor N R) : tMul 0 A = 0 := by
  funext p; simp [tMul]

private lemma smul_tMul [CommSemiring R] (c : R) (A B : NCTensor N R) :
    tMul (c • A) B = c • tMul A B := by
  funext p; simp [tMul, Finset.mul_sum, mul_assoc]

private lemma tMul_smul [CommSemiring R] (c : R) (A B : NCTensor N R) :
    tMul A (c • B) = c • tMul A B := by
  funext p
  simp only [tMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma tMul_sum_left {ι : Type*} [Semiring R] (s : Finset ι)
    (F : ι → NCTensor N R) (B : NCTensor N R) :
    tMul (∑ a ∈ s, F a) B = ∑ a ∈ s, tMul (F a) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_tMul]
  | insert a s ha ih => rw [Finset.sum_insert ha, add_tMul, ih, Finset.sum_insert ha]

private lemma tMul_sum_right {ι : Type*} [Semiring R] (s : Finset ι)
    (A : NCTensor N R) (G : ι → NCTensor N R) :
    tMul A (∑ a ∈ s, G a) = ∑ a ∈ s, tMul A (G a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tMul_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, tMul_add, ih, Finset.sum_insert ha]

private lemma tMul_assoc [Semiring R] (A B C : NCTensor N R) :
    tMul (tMul A B) C = tMul A (tMul B C) := by
  funext ⟨u, v⟩
  simp only [tMul]
  have step1 :
      ∑ i₂ ∈ Finset.range (u.length + 1), ∑ j₂ ∈ Finset.range (v.length + 1),
        (∑ i₁ ∈ Finset.range ((u.take i₂).length + 1),
          ∑ j₁ ∈ Finset.range ((v.take j₂).length + 1),
            A ((u.take i₂).take i₁, (v.take j₂).take j₁) *
              B ((u.take i₂).drop i₁, (v.take j₂).drop j₁)) *
          C (u.drop i₂, v.drop j₂) =
      ∑ i₂ ∈ Finset.range (u.length + 1),
        ∑ i₁ ∈ Finset.range ((u.take i₂).length + 1),
          ∑ j₂ ∈ Finset.range (v.length + 1),
            ∑ j₁ ∈ Finset.range ((v.take j₂).length + 1),
              A ((u.take i₂).take i₁, (v.take j₂).take j₁) *
                (B ((u.take i₂).drop i₁, (v.take j₂).drop j₁) * C (u.drop i₂, v.drop j₂)) := by
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    trans ∑ j₂ ∈ Finset.range (v.length + 1),
        ∑ i₁ ∈ Finset.range ((u.take i₂).length + 1),
          ∑ j₁ ∈ Finset.range ((v.take j₂).length + 1),
            A ((u.take i₂).take i₁, (v.take j₂).take j₁) *
              (B ((u.take i₂).drop i₁, (v.take j₂).drop j₁) * C (u.drop i₂, v.drop j₂))
    · refine Finset.sum_congr rfl fun j₂ _ => ?_
      simp only [Finset.sum_mul, mul_assoc]
    · rw [Finset.sum_comm]
  rw [step1]
  rw [list_split_sum u (fun u1 u2 u3 =>
    ∑ j₂ ∈ Finset.range (v.length + 1),
      ∑ j₁ ∈ Finset.range ((v.take j₂).length + 1),
        A (u1, (v.take j₂).take j₁) * (B (u2, (v.take j₂).drop j₁) * C (u3, v.drop j₂)))]
  trans ∑ i₁ ∈ Finset.range (u.length + 1),
      ∑ k ∈ Finset.range ((u.drop i₁).length + 1),
        ∑ j₁ ∈ Finset.range (v.length + 1),
          ∑ l ∈ Finset.range ((v.drop j₁).length + 1),
            A (u.take i₁, v.take j₁) *
              (B ((u.drop i₁).take k, (v.drop j₁).take l) *
                C ((u.drop i₁).drop k, (v.drop j₁).drop l))
  · refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun k _ => ?_
    exact list_split_sum v (fun v1 v2 v3 =>
      A (u.take i₁, v1) * (B ((u.drop i₁).take k, v2) * C ((u.drop i₁).drop k, v3)))
  · refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    simp only [Finset.mul_sum]

private lemma ncCoprod_delta_append [Semiring R] (w₁ w₂ : List (Fin N)) :
    ncCoprodFn (deltaWord N R (w₁ ++ w₂)) =
      tMul (ncCoprodFn (deltaWord N R w₁)) (ncCoprodFn (deltaWord N R w₂)) := by
  induction w₁ with
  | nil => simp [ncCoprod_delta_nil, tOne_tMul]
  | cons c w₁ ih =>
    rw [List.cons_append, ncCoprod_delta_cons, ih, ← tMul_assoc, ← ncCoprod_delta_cons]

private lemma ncMul_delta [Semiring R] (w₁ w₂ : List (Fin N)) :
    ncMul (deltaWord N R w₁) (deltaWord N R w₂) = deltaWord N R (w₁ ++ w₂) := by
  funext w
  simp only [ncMul, deltaWord]
  by_cases hw : w = w₁ ++ w₂
  · subst hw
    rw [if_pos rfl, Finset.sum_eq_single w₁.length]
    · simp
    · intro i hi hne
      have hile : i ≤ (w₁ ++ w₂).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne' : (w₁ ++ w₂).take i ≠ w₁ := by
        intro h; have := congrArg List.length h
        simp only [List.length_take, List.length_append] at this hile
        omega
      simp [hne']
    · intro h; simp only [Finset.mem_range, List.length_append] at h; omega
  · rw [if_neg hw]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : w.take i = w₁
    · have h2 : w.drop i ≠ w₂ := by
        intro h2; exact hw (by rw [← List.take_append_drop i w, h1, h2])
      simp [h2]
    · simp [h1]

private def wordsLe (N : ℕ) : ℕ → Finset (List (Fin N))
  | 0 => {[]}
  | n + 1 =>
      wordsLe N n ∪
        ((Finset.univ : Finset (Fin N)).biUnion fun a => (wordsLe N n).image (List.cons a))

private lemma mem_wordsLe {N : ℕ} :
    ∀ (n : ℕ) (w : List (Fin N)), w ∈ wordsLe N n ↔ w.length ≤ n
  | 0, w => by cases w <;> simp [wordsLe]
  | n + 1, w => by
    cases w with
    | nil => simp [wordsLe, (mem_wordsLe n []).mpr (Nat.zero_le n)]
    | cons a w' =>
      simp only [wordsLe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, List.cons.injEq, List.length_cons]
      constructor
      · rintro (h | ⟨b, u, hu, rfl, rfl⟩)
        · have := (mem_wordsLe n (a :: w')).mp h; simp at this; omega
        · have := (mem_wordsLe n u).mp hu; omega
      · intro h
        right
        exact ⟨a, w', (mem_wordsLe n w').mpr (by omega), rfl, rfl⟩

private lemma trunc_eq_sum_delta [Semiring R] (f : NCSeries N R) (M : ℕ)
    {w : List (Fin N)} (hw : w.length ≤ M) :
    (∑ u ∈ wordsLe N M, (f u) • deltaWord N R u) w = f w := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, deltaWord]
  rw [Finset.sum_eq_single w]
  · simp
  · intro u _ huw; simp [Ne.symm huw]
  · intro h; exact absurd ((mem_wordsLe M w).mpr hw) h

private lemma ncCoprod_ncMul [CommSemiring R] (f g : NCSeries N R) :
    ncCoprodFn (ncMul f g) = tMul (ncCoprodFn f) (ncCoprodFn g) := by
  funext ⟨u, v⟩
  set M := u.length + v.length
  set fM : NCSeries N R := ∑ w ∈ wordsLe N M, (f w) • deltaWord N R w
  set gM : NCSeries N R := ∑ w ∈ wordsLe N M, (g w) • deltaWord N R w
  have hfM : ∀ w, w.length ≤ M → f w = fM w := fun w hw => (trunc_eq_sum_delta f M hw).symm
  have hgM : ∀ w, w.length ≤ M → g w = gM w := fun w hw => (trunc_eq_sum_delta g M hw).symm
  have hlhs : ncCoprod u v (ncMul f g) = ncCoprod u v (ncMul fM gM) :=
    ncCoprod_congr_le u v fun w hw => ncMul_congr_le hfM hgM hw
  have hrhs : tMul (ncCoprodFn f) (ncCoprodFn g) (u, v) =
      tMul (ncCoprodFn fM) (ncCoprodFn gM) (u, v) := by
    simp only [tMul, ncCoprodFn]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : ncCoprod (u.take i) (v.take j) f = ncCoprod (u.take i) (v.take j) fM :=
      ncCoprod_congr_le _ _ fun w hw => hfM w (by
        simp only [List.length_take] at hw; omega)
    have h2 : ncCoprod (u.drop i) (v.drop j) g = ncCoprod (u.drop i) (v.drop j) gM :=
      ncCoprod_congr_le _ _ fun w hw => hgM w (by
        simp only [List.length_drop] at hw; omega)
    rw [h1, h2]
  simp only [ncCoprodFn] at hrhs ⊢
  rw [hlhs, hrhs]
  have hmul : ncMul fM gM =
      ∑ w₁ ∈ wordsLe N M, ∑ w₂ ∈ wordsLe N M,
        (f w₁ * g w₂) • deltaWord N R (w₁ ++ w₂) := by
    simp only [fM, gM, ncMul_sum_left, ncMul_sum_right, smul_ncMul, ncMul_smul, ncMul_delta]
    have hpull : ∀ w₂ : List (Fin N),
        g w₂ • ∑ w₁ ∈ wordsLe N M, f w₁ • deltaWord N R (w₁ ++ w₂) =
        ∑ w₁ ∈ wordsLe N M, (f w₁ * g w₂) • deltaWord N R (w₁ ++ w₂) := by
      intro w₂
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [smul_smul, mul_comm (g w₂) (f w₁)]
    simp_rw [hpull]
    rw [Finset.sum_comm]
  rw [hmul, ncCoprod_sum]
  have hfn : ∀ h : NCSeries N R,
      ncCoprodFn (∑ w ∈ wordsLe N M, (h w) • deltaWord N R w) =
      ∑ w ∈ wordsLe N M, (h w) • ncCoprodFn (deltaWord N R w) := by
    intro h; funext ⟨a, b⟩
    simp only [ncCoprodFn, ncCoprod_sum, ncCoprod_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  change ∑ w₁ ∈ wordsLe N M, ncCoprod u v _ = tMul (ncCoprodFn fM) (ncCoprodFn gM) (u, v)
  rw [hfn f, hfn g, tMul_sum_left]
  simp only [tMul_sum_right, smul_tMul, tMul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  rw [ncCoprod_sum]
  refine Finset.sum_congr rfl fun w₂ _ => ?_
  rw [ncCoprod_smul]
  have happ := congrFun (ncCoprod_delta_append (R := R) w₁ w₂) (u, v)
  simp only [ncCoprodFn] at happ
  rw [happ]
  ring

private lemma ncCoprod_ncPow [CommSemiring R] (f : NCSeries N R) (m : ℕ) :
    ncCoprodFn (ncPow f m) = tPow (ncCoprodFn f) m := by
  induction m with
  | zero =>
    have h1 : ncOne N R = deltaWord N R [] := rfl
    simp [ncPow, tPow, h1, ncCoprod_delta_nil]
  | succ m ih => rw [ncPow, tPow, ncCoprod_ncMul, ih]

private lemma tMul_tTensor [CommSemiring R] (f₁ g₁ f₂ g₂ : NCSeries N R) :
    tMul (tTensor f₁ g₁) (tTensor f₂ g₂) = tTensor (ncMul f₁ f₂) (ncMul g₁ g₂) := by
  funext ⟨u, v⟩
  simp only [tMul, tTensor, ncMul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma tPow_zero_of_lt [Semiring R] {A : NCTensor N R} (hA : A ([], []) = 0) :
    ∀ (m : ℕ) (p : List (Fin N) × List (Fin N)), p.1.length + p.2.length < m → tPow A m p = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, ⟨u, v⟩, hp => by
    simp only [tPow, tMul]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    have hile : i ≤ u.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjle : j ≤ v.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp [hA]
    · have hlt : (u.drop i).length + (v.drop j).length < m := by
        simp only [List.length_drop] at *; omega
      rw [tPow_zero_of_lt hA m (u.drop i, v.drop j) hlt, mul_zero]

private lemma tMul_comm_tPow_right [Semiring R] {A B : NCTensor N R}
    (hcomm : tMul A B = tMul B A) (m : ℕ) :
    tMul A (tPow B m) = tMul (tPow B m) A := by
  induction m with
  | zero => simp [tPow, tMul_tOne, tOne_tMul]
  | succ m ih => rw [tPow, ← tMul_assoc, hcomm, tMul_assoc, ih, ← tMul_assoc]

private lemma tPow_add_of_comm [CommSemiring R] {A B : NCTensor N R}
    (hcomm : tMul A B = tMul B A) (n : ℕ) :
    tPow (A + B) n =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : R) • tMul (tPow A k) (tPow B (n - k)) := by
  induction n with
  | zero => simp [tPow, tOne_tMul]
  | succ n ih =>
    rw [tPow, ih, add_tMul, tMul_sum_right, tMul_sum_right]
    have h1 :
        ∑ k ∈ Finset.range (n + 1),
          tMul A ((Nat.choose n k : R) • tMul (tPow A k) (tPow B (n - k))) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : R) • tMul (tPow A (k + 1)) (tPow B (n - k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [tMul_smul, ← tMul_assoc, ← tPow]
    have h2 :
        ∑ k ∈ Finset.range (n + 1),
          tMul B ((Nat.choose n k : R) • tMul (tPow A k) (tPow B (n - k))) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : R) • tMul (tPow A k) (tPow B (n + 1 - k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [tMul_smul, ← tMul_assoc, tMul_comm_tPow_right hcomm.symm, tMul_assoc]
      have hsub : n - k + 1 = n + 1 - k := by omega
      rw [← hsub]; rfl
    rw [h1, h2]
    rw [Finset.sum_range_succ
      (fun k => (Nat.choose n k : R) • tMul (tPow A (k + 1)) (tPow B (n - k))) n]
    rw [Finset.sum_range_succ'
      (fun k => (Nat.choose n k : R) • tMul (tPow A k) (tPow B (n + 1 - k))) n]
    rw [Finset.sum_range_succ'
      (fun k => (Nat.choose (n + 1) k : R) • tMul (tPow A k) (tPow B (n + 1 - k))) (n + 1)]
    rw [Finset.sum_range_succ
      (fun k => (Nat.choose (n + 1) (k + 1) : R) •
        tMul (tPow A (k + 1)) (tPow B (n + 1 - (k + 1)))) n]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      Nat.cast_one, one_smul, Nat.add_sub_add_right]
    have hmid :
        (∑ k ∈ Finset.range n, (Nat.choose n k : R) • tMul (tPow A (k + 1)) (tPow B (n - k))) +
        (∑ k ∈ Finset.range n,
          (Nat.choose n (k + 1) : R) • tMul (tPow A (k + 1)) (tPow B (n - k))) =
        ∑ k ∈ Finset.range n,
          (Nat.choose (n + 1) (k + 1) : R) • tMul (tPow A (k + 1)) (tPow B (n - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← add_smul, ← Nat.cast_add, Nat.choose_succ_succ]
    rw [← hmid]
    abel

section PadicCoprod

variable {ℓ : ℕ} [Fact (Nat.Prime ℓ)]

private noncomputable def tExp (A : NCTensor N ℚ_[ℓ]) : NCTensor N ℚ_[ℓ] :=
  fun p =>
    ∑ m ∈ Finset.range (p.1.length + p.2.length + 1),
      ((m.factorial : ℚ_[ℓ])⁻¹) * tPow A m p

private lemma ncCoprod_ncExp {L : NCSeries N ℚ_[ℓ]} (hL : L [] = 0) :
    ncCoprodFn (ncExp L) = tExp (ncCoprodFn L) := by
  funext ⟨u, v⟩
  set M := u.length + v.length
  set S : NCSeries N ℚ_[ℓ] :=
    ∑ m ∈ Finset.range (M + 1), ((m.factorial : ℚ_[ℓ])⁻¹) • ncPow L m
  have hS : ∀ w, w.length ≤ M → ncExp L w = S w := by
    intro w hw
    simp only [ncExp, S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hw)) fun m _ hm => by
      have hlt : w.length < m := by simp only [Finset.mem_range] at hm; omega
      rw [ncPow_zero_of_lt hL m w hlt, mul_zero]
  simp only [ncCoprodFn, tExp]
  rw [ncCoprod_congr_le u v hS, ncCoprod_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ncCoprod_smul]
  congr 1
  exact congrFun (ncCoprod_ncPow L m) (u, v)

private lemma tExp_add_of_comm {A B : NCTensor N ℚ_[ℓ]}
    (hA : A ([], []) = 0) (hB : B ([], []) = 0) (hcomm : tMul A B = tMul B A) :
    tExp (A + B) = tMul (tExp A) (tExp B) := by
  funext ⟨u, v⟩
  set n := u.length + v.length
  set EA : NCTensor N ℚ_[ℓ] :=
    ∑ j ∈ Finset.range (n + 1), ((j.factorial : ℚ_[ℓ])⁻¹) • tPow A j
  set EB : NCTensor N ℚ_[ℓ] :=
    ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℚ_[ℓ])⁻¹) • tPow B k
  have hEA : ∀ p : List (Fin N) × List (Fin N), p.1.length + p.2.length ≤ n → tExp A p = EA p := by
    intro p hp
    simp only [tExp, EA, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp)) fun m _ hm => by
      have hlt : p.1.length + p.2.length < m := by simp only [Finset.mem_range] at hm; omega
      rw [tPow_zero_of_lt hA m p hlt, mul_zero]
  have hEB : ∀ p : List (Fin N) × List (Fin N), p.1.length + p.2.length ≤ n → tExp B p = EB p := by
    intro p hp
    simp only [tExp, EB, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp)) fun m _ hm => by
      have hlt : p.1.length + p.2.length < m := by simp only [Finset.mem_range] at hm; omega
      rw [tPow_zero_of_lt hB m p hlt, mul_zero]
  have hmul_eq : tMul (tExp A) (tExp B) (u, v) = tMul EA EB (u, v) := by
    simp only [tMul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hEA (u.take i, v.take j) (by simp only [List.length_take]; omega),
        hEB (u.drop i, v.drop j) (by simp only [List.length_drop]; omega)]
  rw [hmul_eq]
  simp only [EA, EB, tMul_sum_left, tMul_sum_right, smul_tMul, tMul_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tExp]
  have hbin :
      ∑ m ∈ Finset.range (n + 1), ((m.factorial : ℚ_[ℓ])⁻¹) * tPow (A + B) m (u, v) =
      ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        ((j.factorial : ℚ_[ℓ])⁻¹ * ((m - j).factorial : ℚ_[ℓ])⁻¹) *
          tMul (tPow A j) (tPow B (m - j)) (u, v) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [tPow_add_of_comm hcomm m, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    congr 1
    have hfacQ : ((Nat.choose m j : ℚ_[ℓ]) * (j.factorial : ℚ_[ℓ]) *
        ((m - j).factorial : ℚ_[ℓ])) = (m.factorial : ℚ_[ℓ]) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
    have hj0 : (j.factorial : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hmj0 : ((m - j).factorial : ℚ_[ℓ]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
    have hch0 : (Nat.choose m j : ℚ_[ℓ]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hjm))
    rw [← hfacQ]
    field_simp [hj0, hmj0, hch0]
  rw [hbin]
  have hzero : ∀ j k, n < j + k → tMul (tPow A j) (tPow B k) (u, v) = 0 := by
    intro j k hjk
    simp only [tMul]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
    by_cases hlt : (u.take i).length + (v.take r).length < j
    · rw [tPow_zero_of_lt hA j _ hlt, zero_mul]
    · have hlt2 : (u.drop i).length + (v.drop r).length < k := by
        have h1 : (u.take i).length + (u.drop i).length = u.length := by
          rw [← List.length_append, List.take_append_drop]
        have h2 : (v.take r).length + (v.drop r).length = v.length := by
          rw [← List.length_append, List.take_append_drop]
        omega
      rw [tPow_zero_of_lt hB k _ hlt2, mul_zero]
  have hrhs :
      (∑ k ∈ Finset.range (n + 1), (k.factorial : ℚ_[ℓ])⁻¹ *
        ∑ j ∈ Finset.range (n + 1), (j.factorial : ℚ_[ℓ])⁻¹ * tMul (tPow A j) (tPow B k) (u, v)) =
      ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        (((p.1.factorial : ℚ_[ℓ])⁻¹ * (p.2.factorial : ℚ_[ℓ])⁻¹) *
          tMul (tPow A p.1) (tPow B p.2) (u, v)) := by
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hrhs]
  have hlhs :
      ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        ((j.factorial : ℚ_[ℓ])⁻¹ * ((m - j).factorial : ℚ_[ℓ])⁻¹) *
          tMul (tPow A j) (tPow B (m - j)) (u, v) =
      ∑ q ∈ (Finset.range (n + 1)).sigma (fun m => Finset.range (m + 1)),
        ((q.2.factorial : ℚ_[ℓ])⁻¹ * ((q.1 - q.2).factorial : ℚ_[ℓ])⁻¹) *
          tMul (tPow A q.2) (tPow B (q.1 - q.2)) (u, v) := by
    rw [Finset.sum_sigma]
  rw [hlhs]
  have hsub :
      ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        (((p.1.factorial : ℚ_[ℓ])⁻¹ * (p.2.factorial : ℚ_[ℓ])⁻¹) *
          tMul (tPow A p.1) (tPow B p.2) (u, v)) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        (fun p => p.1 + p.2 ≤ n),
        (((p.1.factorial : ℚ_[ℓ])⁻¹ * (p.2.factorial : ℚ_[ℓ])⁻¹) *
          tMul (tPow A p.1) (tPow B p.2) (u, v)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
    simp only [Finset.mem_filter, not_and, not_le] at hnot
    rw [hzero p.1 p.2 (hnot hp), mul_zero]
  rw [hsub]
  refine Finset.sum_nbij (fun q => (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  · intro q₁ hq₁ q₂ hq₂ heq
    rcases q₁ with ⟨m₁, j₁⟩; rcases q₂ with ⟨m₂, j₂⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq₁ hq₂
    simp only [Prod.mk.injEq] at heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq]; omega
  · intro p hp
    rcases p with ⟨a, b⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    refine ⟨⟨a + b, a⟩, ?_, by simp⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
  · intro _ _; rfl

private lemma tPow_congr_of_ge_two {A B : NCTensor N ℚ_[ℓ]}
    (hA : A ([], []) = 0) (hB : B ([], []) = 0) {d : ℕ}
    (hlt_eq : ∀ a b, a.length + b.length < d + 1 → A (a, b) = B (a, b)) :
    ∀ k (u' v' : List (Fin N)), u'.length + v'.length ≤ d + 1 → 2 ≤ k →
      tPow A k (u', v') = tPow B k (u', v') := by
  intro k
  induction k with
  | zero => intro _ _ _ hk; omega
  | succ k ihk =>
    intro u' v' hle hk
    simp only [tPow, tMul]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hile : i ≤ u'.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjle : j ≤ v'.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp [hA, hB]
    · by_cases hall : i = u'.length ∧ j = v'.length
      · rcases hall with ⟨rfl, rfl⟩
        have hdrop : (u'.drop u'.length, v'.drop v'.length) = ([], []) := by simp
        rw [hdrop, tPow_zero_of_lt hA k ([], []) (by simp; omega),
            tPow_zero_of_lt hB k ([], []) (by simp; omega), mul_zero, mul_zero]
      · have hlen1 : (u'.take i).length + (v'.take j).length < d + 1 := by
          simp only [List.length_take]; omega
        have hlen2 : (u'.drop i).length + (v'.drop j).length < d + 1 := by
          simp only [List.length_drop]; omega
        rw [hlt_eq _ _ hlen1]
        cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero =>
            simp only [tPow, tMul_tOne]
            rw [hlt_eq _ _ hlen2]
          | succ k'' =>
            rw [ihk _ _ (by omega) (by omega)]

private lemma tExp_inj {A B : NCTensor N ℚ_[ℓ]} (hA : A ([], []) = 0) (hB : B ([], []) = 0)
    (h : tExp A = tExp B) : A = B := by
  have hdeg : ∀ d (u v : List (Fin N)), u.length + v.length = d → A (u, v) = B (u, v) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro u v huv
      cases d with
      | zero =>
        have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hu; subst hv; rw [hA, hB]
      | succ d =>
        have heq := congrFun h (u, v)
        simp only [tExp, huv] at heq
        rw [Finset.sum_range_succ' (fun m => ((m.factorial : ℚ_[ℓ])⁻¹) * tPow A m (u, v)) (d + 1),
            Finset.sum_range_succ' (fun m => ((m.factorial : ℚ_[ℓ])⁻¹) * tPow B m (u, v)) (d + 1)]
          at heq
        rw [Finset.sum_range_succ'
              (fun m => (((m + 1).factorial : ℚ_[ℓ])⁻¹) * tPow A (m + 1) (u, v)) d,
            Finset.sum_range_succ'
              (fun m => (((m + 1).factorial : ℚ_[ℓ])⁻¹) * tPow B (m + 1) (u, v)) d]
          at heq
        have ht1 : ∀ X : NCTensor N ℚ_[ℓ], tPow X 1 = X := fun X => by
          simp [tPow, tMul_tOne]
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Nat.factorial_one,
          zero_add, ht1] at heq
        have htail :
            ∑ k ∈ Finset.range d, ((k + 2).factorial : ℚ_[ℓ])⁻¹ * tPow A (k + 2) (u, v) =
            ∑ k ∈ Finset.range d, ((k + 2).factorial : ℚ_[ℓ])⁻¹ * tPow B (k + 2) (u, v) :=
          Finset.sum_congr rfl fun k _ => by
            rw [tPow_congr_of_ge_two hA hB (fun a b hab => ih _ hab a b rfl)
                (k + 2) u v (by omega) (by omega)]
        change (∑ k ∈ Finset.range d, ((k + 2).factorial : ℚ_[ℓ])⁻¹ * tPow A (k + 2) (u, v)) +
            A (u, v) + tOne N ℚ_[ℓ] (u, v) =
          (∑ k ∈ Finset.range d, ((k + 2).factorial : ℚ_[ℓ])⁻¹ * tPow B (k + 2) (u, v)) +
            B (u, v) + tOne N ℚ_[ℓ] (u, v) at heq
        rw [htail] at heq
        linear_combination heq
  funext ⟨u, v⟩
  exact hdeg (u.length + v.length) u v rfl

private lemma tPow_tTensor_one_right (L : NCSeries N ℚ_[ℓ]) (m : ℕ) :
    tPow (tTensor L (ncOne N ℚ_[ℓ])) m = tTensor (ncPow L m) (ncOne N ℚ_[ℓ]) := by
  induction m with
  | zero =>
    funext ⟨u, v⟩; simp [tPow, ncPow, tTensor, tOne, ncOne]; split_ifs <;> simp_all
  | succ m ih =>
    rw [tPow, ih, tMul_tTensor, ncMul_ncOne]; rfl

private lemma tPow_tTensor_one_left (L : NCSeries N ℚ_[ℓ]) (m : ℕ) :
    tPow (tTensor (ncOne N ℚ_[ℓ]) L) m = tTensor (ncOne N ℚ_[ℓ]) (ncPow L m) := by
  induction m with
  | zero =>
    funext ⟨u, v⟩; simp [tPow, ncPow, tTensor, tOne, ncOne]; split_ifs <;> simp_all
  | succ m ih =>
    rw [tPow, ih, tMul_tTensor, ncOne_ncMul]; rfl

private lemma tExp_tTensor_one_right (L : NCSeries N ℚ_[ℓ]) :
    tExp (tTensor L (ncOne N ℚ_[ℓ])) = tTensor (ncExp L) (ncOne N ℚ_[ℓ]) := by
  funext ⟨u, v⟩
  simp only [tExp, tPow_tTensor_one_right, tTensor, ncExp, ncOne]
  by_cases hv : v = []
  · subst hv; simp
  · simp [hv]

private lemma tExp_tTensor_one_left (L : NCSeries N ℚ_[ℓ]) :
    tExp (tTensor (ncOne N ℚ_[ℓ]) L) = tTensor (ncOne N ℚ_[ℓ]) (ncExp L) := by
  funext ⟨u, v⟩
  simp only [tExp, tPow_tTensor_one_left, tTensor, ncExp, ncOne]
  by_cases hu : u = []
  · subst hu; simp
  · simp [hu]

private lemma isGroupLike_ncExp {L : NCSeries N ℚ_[ℓ]} (hP : IsPrimitive L) :
    IsGroupLike (ncExp L) := by
  refine ⟨ncExp_nil L, fun u v => ?_⟩
  have hcop : ncCoprodFn L =
      tTensor L (ncOne N ℚ_[ℓ]) + tTensor (ncOne N ℚ_[ℓ]) L := by
    funext ⟨a, b⟩
    simp only [ncCoprodFn, hP.2 a b, Pi.add_apply, tTensor, ncOne]
    split_ifs <;> simp
  have hcomm : tMul (tTensor L (ncOne N ℚ_[ℓ])) (tTensor (ncOne N ℚ_[ℓ]) L) =
      tMul (tTensor (ncOne N ℚ_[ℓ]) L) (tTensor L (ncOne N ℚ_[ℓ])) := by
    simp only [tMul_tTensor, ncMul_ncOne, ncOne_ncMul]
  have h1 : ncCoprodFn (ncExp L) = tTensor (ncExp L) (ncExp L) := by
    rw [ncCoprod_ncExp hP.1, hcop,
        tExp_add_of_comm (by simp [tTensor, hP.1]) (by simp [tTensor, hP.1]) hcomm,
        tExp_tTensor_one_right, tExp_tTensor_one_left,
        tMul_tTensor, ncMul_ncOne, ncOne_ncMul]
  exact congrFun h1 (u, v)

private lemma isPrimitive_ncLog {g : NCSeries N ℚ_[ℓ]} (hg : IsGroupLike g) :
    IsPrimitive (ncLog g) := by
  refine ⟨ncLog_nil g, fun u v => ?_⟩
  set L := ncLog g
  have hL0 : L [] = 0 := ncLog_nil g
  have hcomm : tMul (tTensor L (ncOne N ℚ_[ℓ])) (tTensor (ncOne N ℚ_[ℓ]) L) =
      tMul (tTensor (ncOne N ℚ_[ℓ]) L) (tTensor L (ncOne N ℚ_[ℓ])) := by
    simp only [tMul_tTensor, ncMul_ncOne, ncOne_ncMul]
  have hexp_eq : tExp (ncCoprodFn L) =
      tExp (tTensor L (ncOne N ℚ_[ℓ]) + tTensor (ncOne N ℚ_[ℓ]) L) := by
    rw [← ncCoprod_ncExp hL0, ncExp_ncLog hg.1,
        tExp_add_of_comm (by simp [tTensor, hL0]) (by simp [tTensor, hL0]) hcomm,
        tExp_tTensor_one_right, tExp_tTensor_one_left,
        tMul_tTensor, ncMul_ncOne, ncOne_ncMul, ncExp_ncLog hg.1]
    funext ⟨a, b⟩
    exact hg.2 a b
  have heq := tExp_inj (by simp [ncCoprodFn, ncCoprod_nil_left, hL0])
    (by simp [tTensor, hL0]) hexp_eq
  have hval := congrFun heq (u, v)
  simp only [ncCoprodFn, Pi.add_apply, tTensor, ncOne] at hval
  simpa using hval

private lemma isGroupLike_ncOne : IsGroupLike (ncOne N ℚ_[ℓ]) := by
  refine ⟨rfl, fun u v => ?_⟩
  have := congrFun (ncCoprod_delta_nil (N := N) (R := ℚ_[ℓ])) (u, v)
  simp only [ncCoprodFn, tOne] at this
  change ncCoprod u v (deltaWord N ℚ_[ℓ] []) = _
  rw [this]
  simp only [ncOne]
  split_ifs <;> simp_all

private lemma isGroupLike_one_add_varT (i : Fin N) :
    IsGroupLike (ncOne N ℚ_[ℓ] + varT N ℚ_[ℓ] i) := by
  refine ⟨by simp [ncOne, varT], fun u v => ?_⟩
  have h1 : ncOne N ℚ_[ℓ] = deltaWord N ℚ_[ℓ] [] := rfl
  have h2 : varT N ℚ_[ℓ] i = deltaWord N ℚ_[ℓ] [i] := rfl
  rw [ncCoprod_add, h1, h2]
  have hnil := congrFun (ncCoprod_delta_nil (N := N) (R := ℚ_[ℓ])) (u, v)
  simp only [ncCoprodFn, tOne] at hnil
  rw [hnil, ncCoprod_delta_singleton]
  simp only [Pi.add_apply, deltaWord]
  by_cases hu0 : u = [] <;> by_cases hu1 : u = [i] <;>
    by_cases hv0 : v = [] <;> by_cases hv1 : v = [i] <;>
    simp_all

private lemma isGroupLike_ncMul {f g : NCSeries N ℚ_[ℓ]}
    (hf : IsGroupLike f) (hg : IsGroupLike g) :
    IsGroupLike (ncMul f g) := by
  refine ⟨by rw [ncMul_nil, hf.1, hg.1, mul_one], fun u v => ?_⟩
  have h1 : ncCoprodFn f = tTensor f f := by funext ⟨a, b⟩; exact hf.2 a b
  have h2 : ncCoprodFn g = tTensor g g := by funext ⟨a, b⟩; exact hg.2 a b
  have h3 := congrFun (ncCoprod_ncMul f g) (u, v)
  rw [h1, h2, tMul_tTensor] at h3
  exact h3

private lemma isGroupLike_ncInv {f : NCSeries N ℚ_[ℓ]} (hf : IsGroupLike f) :
    IsGroupLike (ncInv f) := by
  have hprim : IsPrimitive (-(ncLog f)) := by
    have hp := isPrimitive_ncLog hf
    refine ⟨by simp [hp.1], fun u v => ?_⟩
    have hneg : -(ncLog f) = (-1 : ℚ_[ℓ]) • ncLog f := by simp
    rw [hneg, ncCoprod_smul, hp.2 u v]
    simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul]
    split_ifs <;> ring
  have hinv : ncInv f = ncExp (-(ncLog f)) := by
    refine (ncInv_unique_left hf.1 ?_).symm
    have hcomm : ncMul (-(ncLog f)) (ncLog f) = ncMul (ncLog f) (-(ncLog f)) := by
      rw [neg_ncMul, ncMul_neg]
    have hmul : ncMul (ncExp (-(ncLog f))) (ncExp (ncLog f)) = ncExp (-(ncLog f) + ncLog f) :=
      (ncExp_add_of_comm (by simp [ncLog_nil]) (ncLog_nil f) hcomm).symm
    rw [ncExp_ncLog hf.1, neg_add_cancel] at hmul
    rw [hmul]
    funext w
    simp only [ncExp]
    rw [Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, ncPow]
    rw [Finset.sum_eq_zero (fun k _ => by rw [zero_ncMul, Pi.zero_apply, mul_zero]),
        zero_add]
  rw [hinv]
  exact isGroupLike_ncExp hprim

private lemma isPrimitive_varX (i : Fin N) : IsPrimitive (varX N ℓ i) :=
  isPrimitive_ncLog (isGroupLike_one_add_varT i)

private lemma isPrimitive_zero : IsPrimitive (0 : NCSeries N ℚ_[ℓ]) :=
  ⟨rfl, fun u v => by simp [ncCoprod_zero]⟩

private lemma isPrimitive_add {f g : NCSeries N ℚ_[ℓ]}
    (hf : IsPrimitive f) (hg : IsPrimitive g) : IsPrimitive (f + g) := by
  refine ⟨by simp [hf.1, hg.1], fun u v => ?_⟩
  rw [ncCoprod_add, hf.2 u v, hg.2 u v]
  simp only [Pi.add_apply]
  split_ifs <;> ring

private lemma isPrimitive_smul (c : ℚ_[ℓ]) {f : NCSeries N ℚ_[ℓ]}
    (hf : IsPrimitive f) : IsPrimitive (c • f) := by
  refine ⟨by simp [hf.1], fun u v => ?_⟩
  rw [ncCoprod_smul, hf.2 u v]
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma isPrimitive_ncBracket {f g : NCSeries N ℚ_[ℓ]}
    (hf : IsPrimitive f) (hg : IsPrimitive g) : IsPrimitive (ncBracket f g) := by
  refine ⟨by simp [ncBracket, ncMul_nil, hf.1, hg.1], fun u v => ?_⟩
  have hsub : ncBracket f g = ncMul f g + (-1 : ℚ_[ℓ]) • ncMul g f := by
    funext w; simp [ncBracket, sub_eq_add_neg]
  rw [hsub, ncCoprod_add, ncCoprod_smul]
  have h1 : ncCoprodFn f = tTensor f (ncOne N ℚ_[ℓ]) + tTensor (ncOne N ℚ_[ℓ]) f := by
    funext ⟨a, b⟩; simp [ncCoprodFn, hf.2 a b, tTensor, ncOne]
  have h2 : ncCoprodFn g = tTensor g (ncOne N ℚ_[ℓ]) + tTensor (ncOne N ℚ_[ℓ]) g := by
    funext ⟨a, b⟩; simp [ncCoprodFn, hg.2 a b, tTensor, ncOne]
  have hfg : ncCoprodFn (ncMul f g) =
      tTensor (ncMul f g) (ncOne N ℚ_[ℓ]) + tTensor f g + tTensor g f +
      tTensor (ncOne N ℚ_[ℓ]) (ncMul f g) := by
    simp only [ncCoprod_ncMul, h1, h2, add_tMul, tMul_add, tMul_tTensor, ncMul_ncOne, ncOne_ncMul]
    abel
  have hgf : ncCoprodFn (ncMul g f) =
      tTensor (ncMul g f) (ncOne N ℚ_[ℓ]) + tTensor g f + tTensor f g +
      tTensor (ncOne N ℚ_[ℓ]) (ncMul g f) := by
    simp only [ncCoprod_ncMul, h2, h1, add_tMul, tMul_add, tMul_tTensor, ncMul_ncOne, ncOne_ncMul]
    abel
  have e1 := congrFun hfg (u, v)
  have e2 := congrFun hgf (u, v)
  simp only [ncCoprodFn, Pi.add_apply, tTensor, ncOne] at e1 e2
  rw [e1, e2]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma ncCoprod_continuous (u v : List (Fin N)) :
    Continuous (fun f : NCSeries N ℚ_[ℓ] => ncCoprod u v f) := by
  induction u generalizing v with
  | nil =>
    have : (fun f : NCSeries N ℚ_[ℓ] => ncCoprod [] v f) = fun f => f v := rfl
    rw [this]; exact continuous_apply v
  | cons a u ihu =>
    induction v with
    | nil =>
      have : (fun f : NCSeries N ℚ_[ℓ] => ncCoprod (a :: u) [] f) = fun f => f (a :: u) := rfl
      rw [this]; exact continuous_apply (a :: u)
    | cons b v ihv =>
      have hsh : ∀ x : Fin N,
          Continuous (fun (f : NCSeries N ℚ_[ℓ]) (w : List (Fin N)) => f (x :: w)) :=
        fun x => continuous_pi fun w => continuous_apply (x :: w)
      have hc1 := (ihu (b :: v)).comp (hsh a)
      have hc2 := ihv.comp (hsh b)
      have hc3 := (ihu v).comp (hsh a)
      have heq : (fun f : NCSeries N ℚ_[ℓ] => ncCoprod (a :: u) (b :: v) f) =
          fun f =>
            ncCoprod u (b :: v) (fun w => f (a :: w)) +
            ncCoprod (a :: u) v (fun w => f (b :: w)) +
            if a = b then ncCoprod u v (fun w => f (a :: w)) else 0 := rfl
      rw [heq]
      split_ifs
      · exact (hc1.add hc2).add hc3
      · exact (hc1.add hc2).add continuous_const

private lemma isClosed_proUnip : IsClosed (ProUnip N ℓ) := by
  have heq : ProUnip N ℓ =
      {g | g [] = 1} ∩ ⋂ (u : List (Fin N)) (v : List (Fin N)),
        {g | ncCoprod u v g = g u * g v} := by
    ext g; simp [ProUnip, IsGroupLike]
  rw [heq]
  refine IsClosed.inter (isClosed_eq (continuous_apply []) continuous_const) ?_
  refine isClosed_iInter fun u => isClosed_iInter fun v => ?_
  exact isClosed_eq (ncCoprod_continuous u v) ((continuous_apply u).mul (continuous_apply v))

private lemma isClosed_isPrimitive : IsClosed {L : NCSeries N ℚ_[ℓ] | IsPrimitive L} := by
  have heq : {L : NCSeries N ℚ_[ℓ] | IsPrimitive L} =
      {L | L [] = 0} ∩ ⋂ (u : List (Fin N)) (v : List (Fin N)),
        {L | ncCoprod u v L = (if v = [] then L u else 0) + (if u = [] then L v else 0)} := by
    ext L; simp [IsPrimitive]
  rw [heq]
  refine IsClosed.inter (isClosed_eq (continuous_apply []) continuous_const) ?_
  refine isClosed_iInter fun u => isClosed_iInter fun v => ?_
  refine isClosed_eq (ncCoprod_continuous u v) (Continuous.add ?_ ?_)
  · split_ifs
    · exact continuous_apply u
    · exact continuous_const
  · split_ifs
    · exact continuous_apply v
    · exact continuous_const

private lemma magnusWord_append (w₁ w₂ : List (Fin N × Bool)) :
    magnusWord (ℓ := ℓ) (w₁ ++ w₂) = ncMul (magnusWord w₁) (magnusWord w₂) := by
  induction w₁ with
  | nil => simp [magnusWord, ncOne_ncMul]
  | cons a w₁ ih =>
    rcases a with ⟨i, _ | _⟩ <;> simp [magnusWord, ih, ncMul_assoc]

private lemma magnusWord_red_step {w₁ w₂ : List (Fin N × Bool)}
    (h : FreeGroup.Red.Step w₁ w₂) :
    magnusWord (ℓ := ℓ) w₁ = magnusWord (ℓ := ℓ) w₂ := by
  cases h with
  | not =>
    rename_i L₁ L₂ x b
    rw [magnusWord_append, magnusWord_append]
    congr 1
    cases b
    · simp only [Bool.not_false, magnusWord, ← ncMul_assoc,
        ncInv_ncMul_self (show (ncOne N ℚ_[ℓ] + varT N ℚ_[ℓ] x) [] = 1 by simp [ncOne, varT]),
        ncOne_ncMul]
    · simp only [Bool.not_true, magnusWord, ← ncMul_assoc,
        ncMul_ncInv_self (show (ncOne N ℚ_[ℓ] + varT N ℚ_[ℓ] x) [] = 1 by simp [ncOne, varT]),
        ncOne_ncMul]

private lemma magnusWord_red {w₁ w₂ : List (Fin N × Bool)}
    (h : FreeGroup.Red w₁ w₂) :
    magnusWord (ℓ := ℓ) w₁ = magnusWord (ℓ := ℓ) w₂ := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (magnusWord_red_step step)

private lemma magnusMap_mk (w : List (Fin N × Bool)) :
    magnusMap N ℓ (FreeGroup.mk w) = magnusWord w := by
  simp only [magnusMap]
  rcases FreeGroup.Red.exact.mp (FreeGroup.mk_toWord (x := FreeGroup.mk w)) with ⟨u, hu1, hu2⟩
  exact (magnusWord_red hu1).trans (magnusWord_red hu2).symm

private lemma magnusMap_mul (g₁ g₂ : FreeGroup (Fin N)) :
    magnusMap N ℓ (g₁ * g₂) = ncMul (magnusMap N ℓ g₁) (magnusMap N ℓ g₂) := by
  rw [← FreeGroup.mk_toWord (x := g₁), ← FreeGroup.mk_toWord (x := g₂), FreeGroup.mul_mk,
      magnusMap_mk, magnusMap_mk, magnusMap_mk, magnusWord_append]

private lemma isGroupLike_magnusWord (w : List (Fin N × Bool)) :
    IsGroupLike (magnusWord (N := N) (ℓ := ℓ) w) := by
  induction w with
  | nil => exact isGroupLike_ncOne
  | cons a w ih =>
    rcases a with ⟨i, _ | _⟩
    · exact isGroupLike_ncMul (isGroupLike_ncInv (isGroupLike_one_add_varT i)) ih
    · exact isGroupLike_ncMul (isGroupLike_one_add_varT i) ih

private lemma isGroupLike_magnusMap (g : FreeGroup (Fin N)) :
    IsGroupLike (magnusMap N ℓ g) :=
  isGroupLike_magnusWord g.toWord

end PadicCoprod

end Coprod

/-! ### Section 4: Pro-`ℓ` completion, canonical embedding `ι`, and injectivity -/

section ProLEmbedding

variable {N ℓ : ℕ} [Fact (Nat.Prime ℓ)]

private lemma prime_pos : 0 < ℓ := (Fact.out : Nat.Prime ℓ).pos
private lemma prime_two_le : 2 ≤ ℓ := (Fact.out : Nat.Prime ℓ).two_le

-- Group operations on ProLCompletion
private def proLOne (G : Type*) [Group G] (ℓ : ℕ) : ProLCompletion G ℓ :=
  toProL 1

private def proLInv {G : Type*} [Group G] {ℓ : ℕ} (x : ProLCompletion G ℓ) :
    ProLCompletion G ℓ :=
  ⟨fun K =>
      letI : K.1.Normal := K.2.1
      (x.1 K)⁻¹,
   fun K₁ K₂ h =>
      letI : K₁.1.Normal := K₁.2.1
      letI : K₂.1.Normal := K₂.2.1
      Eq.trans (map_inv (proLProj K₁ K₂ h) (x.1 K₁))
        (congrArg Inv.inv (x.2 K₁ K₂ h))⟩

private def proLPow {G : Type*} [Group G] {ℓ : ℕ} (x : ProLCompletion G ℓ) :
    ℕ → ProLCompletion G ℓ
  | 0 => proLOne G ℓ
  | n + 1 => proLMul x (proLPow x n)

private def proLZPow {G : Type*} [Group G] {ℓ : ℕ} (x : ProLCompletion G ℓ) :
    ℤ → ProLCompletion G ℓ
  | Int.ofNat n => proLPow x n
  | Int.negSucc n => proLInv (proLPow x (n + 1))

private lemma proL_ext {G : Type*} [Group G] {ℓ : ℕ} {x y : ProLCompletion G ℓ}
    (h : ∀ K, x.1 K = y.1 K) : x = y := Subtype.ext (funext h)

private lemma proL_finite_quot {G : Type*} [Group G] (K : NormalLSubgroup G ℓ) :
    Finite (G ⧸ K.1) := by
  rcases K.2.2 with ⟨r, hr⟩
  have hpos : 0 < Nat.card (G ⧸ K.1) := by rw [hr]; exact pow_pos prime_pos r
  exact Nat.finite_of_card_ne_zero (Nat.ne_of_gt hpos)

private lemma proL_compactSpace (G : Type*) [Group G] :
    CompactSpace (ProLCompletion G ℓ) := by
  let _ : ∀ K : NormalLSubgroup G ℓ, TopologicalSpace (G ⧸ K.1) := fun _ => ⊥
  have _ : ∀ K : NormalLSubgroup G ℓ, DiscreteTopology (G ⧸ K.1) := fun _ => ⟨rfl⟩
  have _ : ∀ K : NormalLSubgroup G ℓ, Finite (G ⧸ K.1) := proL_finite_quot
  have _ : ∀ K : NormalLSubgroup G ℓ, CompactSpace (G ⧸ K.1) := fun _ => inferInstance
  have _ : ∀ K : NormalLSubgroup G ℓ, T2Space (G ⧸ K.1) := fun _ => inferInstance
  have hclosed : IsClosed {x : ∀ K : NormalLSubgroup G ℓ, G ⧸ K.1 | IsCompatibleProL x} := by
    have heq : {x : ∀ K : NormalLSubgroup G ℓ, G ⧸ K.1 | IsCompatibleProL x} =
        ⋂ (K₁ : NormalLSubgroup G ℓ) (K₂ : NormalLSubgroup G ℓ) (h : K₁.1 ≤ K₂.1),
          {x | proLProj K₁ K₂ h (x K₁) = x K₂} := by
      ext x; simp [IsCompatibleProL]
    rw [heq]
    refine isClosed_iInter fun K₁ => isClosed_iInter fun K₂ => isClosed_iInter fun h => ?_
    exact isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply K₁))
      (continuous_apply K₂)
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

private lemma denseRange_toProL (G : Type*) [Group G] :
    DenseRange (toProL (G := G) (ℓ := ℓ)) := by
  let _ : ∀ K : NormalLSubgroup G ℓ, TopologicalSpace (G ⧸ K.1) := fun _ => ⊥
  have _ : ∀ K : NormalLSubgroup G ℓ, DiscreteTopology (G ⧸ K.1) := fun _ => ⟨rfl⟩
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  intro x
  rw [mem_closure_iff]
  intro U hU hxU
  rcases (isOpen_induced_iff (f := (Subtype.val : ProLCompletion G ℓ →
      ∀ K : NormalLSubgroup G ℓ, G ⧸ K.1))).mp hU with ⟨V, hV, rfl⟩
  rw [isOpen_pi_iff] at hV
  rcases hV x.1 hxU with ⟨S, W, hW, hSW⟩
  let KS : Subgroup G := ⨅ K ∈ S, K.1
  have hKS_norm : KS.Normal := by
    refine Subgroup.normal_iInf_normal fun K => ?_
    exact Subgroup.normal_iInf_normal fun _ => K.2.1
  have hKS_le : ∀ K ∈ S, KS ≤ K.1 := fun K hK => iInf₂_le K hK
  let _ : KS.Normal := hKS_norm
  let _ : ∀ K : NormalLSubgroup G ℓ, K.1.Normal := fun K => K.2.1
  have _ : ∀ K : NormalLSubgroup G ℓ, Finite (G ⧸ K.1) := proL_finite_quot
  let φ : G →* (∀ K : S, G ⧸ K.1.1) :=
    MonoidHom.pi fun K => QuotientGroup.mk' K.1.1
  have hker : φ.ker = KS := by
    ext g
    simp only [MonoidHom.mem_ker, φ, KS, Subgroup.mem_iInf, funext_iff, MonoidHom.pi_apply,
      Pi.one_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subtype.forall]
  have hKS_card : ∃ r : ℕ, Nat.card (G ⧸ KS) = ℓ ^ r := by
    let ψ : G ⧸ KS →* (∀ K : S, G ⧸ K.1.1) :=
      QuotientGroup.lift KS φ (by rw [hker])
    have hinj : Function.Injective ψ := by
      rw [← MonoidHom.ker_eq_bot_iff]
      ext q
      induction q using QuotientGroup.induction_on with
      | H g =>
        simp only [MonoidHom.mem_ker, ψ, QuotientGroup.lift_mk, Subgroup.mem_bot,
          QuotientGroup.eq_one_iff]
        rw [← hker]; rfl
    have hprod_card : ∃ R : ℕ, Nat.card (∀ K : S, G ⧸ K.1.1) = ℓ ^ R := by
      have _ : Fintype S := Finset.fintypeCoeSort S
      have hcard_eq : Nat.card (∀ K : S, G ⧸ K.1.1) = ∏ K : S, Nat.card (G ⧸ K.1.1) :=
        Nat.card_pi
      choose rFn hrFn using fun K : S => K.1.2.2
      refine ⟨∑ K : S, rFn K, ?_⟩
      rw [hcard_eq, Finset.prod_congr rfl fun K _ => hrFn K, Finset.prod_pow_eq_pow_sum]
    rcases hprod_card with ⟨R, hR⟩
    have hsub_dvd : Nat.card (G ⧸ KS) ∣ Nat.card (∀ K : S, G ⧸ K.1.1) := by
      have heq : Nat.card (G ⧸ KS) = Nat.card ψ.range :=
        Nat.card_congr (Equiv.ofBijective (fun q : G ⧸ KS => (⟨ψ q, ⟨q, rfl⟩⟩ : ψ.range))
          ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩)
      rw [heq]
      exact Subgroup.card_subgroup_dvd_card ψ.range
    rw [hR] at hsub_dvd
    rcases (Nat.dvd_prime_pow (Fact.out : Nat.Prime ℓ)).mp hsub_dvd with ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  let K0 : NormalLSubgroup G ℓ := ⟨KS, hKS_norm, hKS_card⟩
  rcases QuotientGroup.mk_surjective (x.1 K0) with ⟨g, hg⟩
  refine ⟨toProL g, ?_, g, rfl⟩
  apply hSW
  intro K hK
  have hcomp : (toProL g).1 K = x.1 K := by
    have hproj := x.2 K0 K (hKS_le K hK)
    rw [← hg] at hproj
    exact hproj
  rw [hcomp]
  exact (hW K hK).2

-- Ring hom compatibility for NCSeries
private lemma ringHom_ncOne {S₁ S₂ : Type*} [Semiring S₁] [Semiring S₂] (φ : S₁ →+* S₂)
    (w : List (Fin N)) : φ (ncOne N S₁ w) = ncOne N S₂ w := by
  simp only [ncOne]; split_ifs <;> simp

private lemma ringHom_varT {S₁ S₂ : Type*} [Semiring S₁] [Semiring S₂] (φ : S₁ →+* S₂)
    (i : Fin N) (w : List (Fin N)) : φ (varT N S₁ i w) = varT N S₂ i w := by
  simp only [varT]; split_ifs <;> simp

private lemma ringHom_ncMul {S₁ S₂ : Type*} [Semiring S₁] [Semiring S₂] (φ : S₁ →+* S₂)
    (f g : NCSeries N S₁) (w : List (Fin N)) :
    φ (ncMul f g w) = ncMul (φ ∘ f) (φ ∘ g) w := by
  simp [ncMul, map_sum, map_mul]

private lemma ringHom_ncPow {S₁ S₂ : Type*} [Semiring S₁] [Semiring S₂] (φ : S₁ →+* S₂)
    (f : NCSeries N S₁) (m : ℕ) (w : List (Fin N)) :
    φ (ncPow f m w) = ncPow (φ ∘ f) m w := by
  induction m generalizing w with
  | zero => exact ringHom_ncOne φ w
  | succ m ih =>
    rw [ncPow, ringHom_ncMul, ncPow]
    have hfun : φ ∘ ncPow f m = ncPow (φ ∘ f) m := funext ih
    rw [hfun]

private lemma ringHom_ncInv {S₁ S₂ : Type*} [Ring S₁] [Ring S₂] (φ : S₁ →+* S₂)
    (f : NCSeries N S₁) (w : List (Fin N)) :
    φ (ncInv f w) = ncInv (φ ∘ f) w := by
  simp only [ncInv, map_sum, map_mul, map_pow, map_neg, map_one]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ringHom_ncPow]
  have hsub : φ ∘ (f - ncOne N S₁) = (φ ∘ f) - ncOne N S₂ := by
    funext u; simp [ringHom_ncOne]
  rw [hsub]

-- Integral Magnus map
private def magnusIntWord : List (Fin N × Bool) → NCSeries N ℤ
  | [] => ncOne N ℤ
  | (i, true) :: rest => ncMul (ncOne N ℤ + varT N ℤ i) (magnusIntWord rest)
  | (i, false) :: rest => ncMul (ncInv (ncOne N ℤ + varT N ℤ i)) (magnusIntWord rest)

private def magnusInt (N : ℕ) (g : FreeGroup (Fin N)) : NCSeries N ℤ :=
  magnusIntWord g.toWord

private lemma magnusIntWord_cast {S : Type*} [Ring S] (w : List (Fin N × Bool)) :
    ((Int.castRingHom S) ∘ magnusIntWord w) =
      match w with
      | [] => ncOne N S
      | (i, true) :: rest =>
          ncMul (ncOne N S + varT N S i) ((Int.castRingHom S) ∘ magnusIntWord rest)
      | (i, false) :: rest =>
          ncMul (ncInv (ncOne N S + varT N S i)) ((Int.castRingHom S) ∘ magnusIntWord rest) := by
  cases w with
  | nil => funext u; exact ringHom_ncOne (Int.castRingHom S) u
  | cons a rest =>
    rcases a with ⟨i, _ | _⟩
    · funext u
      have h1 : Int.castRingHom S ∘ (ncOne N ℤ + varT N ℤ i) = ncOne N S + varT N S i := by
        funext v
        change (Int.castRingHom S) (ncOne N ℤ v + varT N ℤ i v) = ncOne N S v + varT N S i v
        rw [map_add, ringHom_ncOne, ringHom_varT]
      have hinv : Int.castRingHom S ∘ ncInv (ncOne N ℤ + varT N ℤ i) =
          ncInv (ncOne N S + varT N S i) := by
        funext v
        rw [Function.comp_apply, ringHom_ncInv, h1]
      change (Int.castRingHom S) (ncMul (ncInv (ncOne N ℤ + varT N ℤ i)) (magnusIntWord rest) u) = _
      rw [ringHom_ncMul, hinv]
    · funext u
      have h1 : Int.castRingHom S ∘ (ncOne N ℤ + varT N ℤ i) = ncOne N S + varT N S i := by
        funext v
        change (Int.castRingHom S) (ncOne N ℤ v + varT N ℤ i v) = ncOne N S v + varT N S i v
        rw [map_add, ringHom_ncOne, ringHom_varT]
      change (Int.castRingHom S) (ncMul (ncOne N ℤ + varT N ℤ i) (magnusIntWord rest) u) = _
      rw [ringHom_ncMul, h1]

private lemma magnusIntWord_cast_padic (w : List (Fin N × Bool)) :
    (Int.castRingHom ℚ_[ℓ] ∘ magnusIntWord w) = magnusWord (N := N) (ℓ := ℓ) w := by
  induction w with
  | nil => funext u; exact ringHom_ncOne (Int.castRingHom ℚ_[ℓ]) u
  | cons a rest ih =>
    rw [magnusIntWord_cast]
    rcases a with ⟨i, _ | _⟩
    · dsimp only; rw [ih]; rfl
    · dsimp only; rw [ih]; rfl

private lemma magnusInt_cast_padic (g : FreeGroup (Fin N)) (w : List (Fin N)) :
    (magnusInt N g w : ℚ_[ℓ]) = magnusMap N ℓ g w :=
  congrFun (magnusIntWord_cast_padic g.toWord) w

private lemma magnusIntWord_nil (w : List (Fin N × Bool)) :
    magnusIntWord w [] = 1 := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨i, _ | _⟩
    · simp [magnusIntWord, ncMul_nil, ncInv_nil, ih]
    · simp [magnusIntWord, ncMul_nil, ncOne, varT, ih]

private lemma magnusInt_nil (g : FreeGroup (Fin N)) : magnusInt N g [] = 1 :=
  magnusIntWord_nil g.toWord

private lemma magnusIntWord_append (w₁ w₂ : List (Fin N × Bool)) :
    magnusIntWord (w₁ ++ w₂) = ncMul (magnusIntWord w₁) (magnusIntWord w₂) := by
  induction w₁ with
  | nil => simp [magnusIntWord, ncOne_ncMul]
  | cons a w₁ ih => rcases a with ⟨i, _ | _⟩ <;> simp [magnusIntWord, ih, ncMul_assoc]

private lemma magnusIntWord_red_step {w₁ w₂ : List (Fin N × Bool)}
    (h : FreeGroup.Red.Step w₁ w₂) : magnusIntWord w₁ = magnusIntWord w₂ := by
  cases h with
  | not =>
    rename_i L₁ L₂ x b
    rw [magnusIntWord_append, magnusIntWord_append]
    congr 1
    cases b
    · simp only [Bool.not_false, magnusIntWord, ← ncMul_assoc,
        ncInv_ncMul_self (show (ncOne N ℤ + varT N ℤ x) [] = 1 by simp [ncOne, varT]),
        ncOne_ncMul]
    · simp only [Bool.not_true, magnusIntWord, ← ncMul_assoc,
        ncMul_ncInv_self (show (ncOne N ℤ + varT N ℤ x) [] = 1 by simp [ncOne, varT]),
        ncOne_ncMul]

private lemma magnusIntWord_red {w₁ w₂ : List (Fin N × Bool)} (h : FreeGroup.Red w₁ w₂) :
    magnusIntWord w₁ = magnusIntWord w₂ := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (magnusIntWord_red_step step)

private lemma magnusInt_mk (w : List (Fin N × Bool)) :
    magnusInt N (FreeGroup.mk w) = magnusIntWord w := by
  simp only [magnusInt]
  rcases FreeGroup.Red.exact.mp (FreeGroup.mk_toWord (x := FreeGroup.mk w)) with ⟨u, hu1, hu2⟩
  exact (magnusIntWord_red hu1).trans (magnusIntWord_red hu2).symm

private lemma magnusInt_mul (g₁ g₂ : FreeGroup (Fin N)) :
    magnusInt N (g₁ * g₂) = ncMul (magnusInt N g₁) (magnusInt N g₂) := by
  rw [← FreeGroup.mk_toWord (x := g₁), ← FreeGroup.mk_toWord (x := g₂), FreeGroup.mul_mk,
      magnusInt_mk, magnusInt_mk, magnusInt_mk, magnusIntWord_append]

private abbrev TruncSeries (N ℓ m : ℕ) :=
  {w : List (Fin N) // w ∈ wordsLe N m} → ZMod (ℓ ^ (m + 1))

private def TruncUnit (N ℓ m : ℕ) :=
  {f : TruncSeries N ℓ m // f ⟨[], (mem_wordsLe m []).mpr (Nat.zero_le m)⟩ = 1}

private def extTrunc {m : ℕ} (f : TruncSeries N ℓ m) : NCSeries N (ZMod (ℓ ^ (m + 1))) :=
  fun w => if hw : w ∈ wordsLe N m then f ⟨w, hw⟩ else 0

private def resTrunc {m : ℕ} (f : NCSeries N (ZMod (ℓ ^ (m + 1)))) : TruncSeries N ℓ m :=
  fun w => f w.1

omit [Fact (Nat.Prime ℓ)] in
private lemma extTrunc_resTrunc {m : ℕ} (f : NCSeries N (ZMod (ℓ ^ (m + 1))))
    {w : List (Fin N)} (hw : w.length ≤ m) :
    extTrunc (resTrunc (N := N) (ℓ := ℓ) (m := m) f) w = f w := by
  simp [extTrunc, resTrunc, (mem_wordsLe m w).mpr hw]

omit [Fact (Nat.Prime ℓ)] in
private lemma extTrunc_apply {m : ℕ} (f : TruncSeries N ℓ m)
    (w : {w : List (Fin N) // w ∈ wordsLe N m}) : extTrunc f w.1 = f w := by
  simp [extTrunc, w.2]

private instance truncUnitGroup (m : ℕ) : Group (TruncUnit N ℓ m) where
  one := ⟨resTrunc (ncOne N (ZMod (ℓ ^ (m + 1)))), rfl⟩
  mul f g := ⟨resTrunc (ncMul (extTrunc f.1) (extTrunc g.1)), by
    let nilW : {w : List (Fin N) // w ∈ wordsLe N m} :=
      ⟨[], (mem_wordsLe m []).mpr (Nat.zero_le m)⟩
    change ncMul (extTrunc f.1) (extTrunc g.1) [] = 1
    rw [ncMul_nil, extTrunc_apply f.1 nilW, extTrunc_apply g.1 nilW, f.2, g.2, mul_one]⟩
  inv f := ⟨resTrunc (ncInv (extTrunc f.1)), by
    change ncInv (extTrunc f.1) [] = 1
    exact ncInv_nil _⟩
  mul_assoc f g h := by
    apply Subtype.ext; funext ⟨w, hw⟩
    have hle : w.length ≤ m := (mem_wordsLe m w).mp hw
    change ncMul (extTrunc (resTrunc (ncMul (extTrunc f.1) (extTrunc g.1)))) (extTrunc h.1) w =
           ncMul (extTrunc f.1) (extTrunc (resTrunc (ncMul (extTrunc g.1) (extTrunc h.1)))) w
    rw [ncMul_congr_le (fun u hu => extTrunc_resTrunc _ hu) (fun _ _ => rfl) hle,
        ncMul_congr_le (fun _ _ => rfl) (fun v hv => extTrunc_resTrunc _ hv) hle,
        ncMul_assoc]
  one_mul f := by
    apply Subtype.ext; funext ⟨w, hw⟩
    have hle : w.length ≤ m := (mem_wordsLe m w).mp hw
    change ncMul (extTrunc (resTrunc (ncOne N (ZMod (ℓ ^ (m + 1)))))) (extTrunc f.1) w = f.1 ⟨w, hw⟩
    rw [ncMul_congr_le (fun u hu => extTrunc_resTrunc _ hu) (fun _ _ => rfl) hle,
        ncOne_ncMul, extTrunc_apply f.1 ⟨w, hw⟩]
  mul_one f := by
    apply Subtype.ext; funext ⟨w, hw⟩
    have hle : w.length ≤ m := (mem_wordsLe m w).mp hw
    change ncMul (extTrunc f.1) (extTrunc (resTrunc (ncOne N (ZMod (ℓ ^ (m + 1)))))) w = f.1 ⟨w, hw⟩
    rw [ncMul_congr_le (fun _ _ => rfl) (fun v hv => extTrunc_resTrunc _ hv) hle,
        ncMul_ncOne, extTrunc_apply f.1 ⟨w, hw⟩]
  inv_mul_cancel f := by
    apply Subtype.ext; funext ⟨w, hw⟩
    have hle : w.length ≤ m := (mem_wordsLe m w).mp hw
    let nilW : {w : List (Fin N) // w ∈ wordsLe N m} :=
      ⟨[], (mem_wordsLe m []).mpr (Nat.zero_le m)⟩
    change ncMul (extTrunc (resTrunc (ncInv (extTrunc f.1)))) (extTrunc f.1) w =
           ncOne N (ZMod (ℓ ^ (m + 1))) w
    rw [ncMul_congr_le (fun u hu => extTrunc_resTrunc _ hu) (fun _ _ => rfl) hle,
        ncInv_ncMul_self (by rw [extTrunc_apply f.1 nilW, f.2])]

private lemma card_truncUnit (m : ℕ) :
    ∃ r : ℕ, Nat.card (TruncUnit N ℓ m) = ℓ ^ r := by
  have _ : NeZero (ℓ ^ (m + 1)) := ⟨pow_ne_zero _ (Nat.ne_of_gt prime_pos)⟩
  let nilW : {w : List (Fin N) // w ∈ wordsLe N m} := ⟨[], (mem_wordsLe m []).mpr (Nat.zero_le m)⟩
  let e : TruncUnit N ℓ m ≃ ({w : {w : List (Fin N) // w ∈ wordsLe N m} // w ≠ nilW} →
      ZMod (ℓ ^ (m + 1))) :=
    { toFun := fun f w => f.1 w.1
      invFun := fun g =>
        ⟨fun w => if hw : w = nilW then 1 else g ⟨w, hw⟩, by
          change (if h : nilW = nilW then (1 : ZMod (ℓ ^ (m + 1))) else g ⟨nilW, h⟩) = 1
          exact dif_pos rfl⟩
      left_inv := fun f => by
        apply Subtype.ext; funext w
        by_cases hw : w = nilW
        · subst hw; dsimp only; rw [dif_pos rfl]; exact f.2.symm
        · exact dif_neg hw
      right_inv := fun g => by
        funext ⟨w, hw⟩; exact dif_neg hw }
  refine ⟨(m + 1) * Fintype.card {w : {w : List (Fin N) // w ∈ wordsLe N m} // w ≠ nilW}, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, ← pow_mul]

private def truncMagnus (N ℓ m : ℕ) [Fact (Nat.Prime ℓ)] :
    FreeGroup (Fin N) →* TruncUnit N ℓ m where
  toFun g := ⟨resTrunc (Int.castRingHom (ZMod (ℓ ^ (m + 1))) ∘ magnusInt N g), by
    change (magnusInt N g [] : ZMod (ℓ ^ (m + 1))) = 1
    rw [magnusInt_nil, Int.cast_one]⟩
  map_one' := by
    apply Subtype.ext; funext ⟨w, hw⟩
    change ((magnusInt N 1 w : ℤ) : ZMod (ℓ ^ (m + 1))) = ncOne N (ZMod (ℓ ^ (m + 1))) w
    simp only [magnusInt, FreeGroup.toWord_one, magnusIntWord]
    exact ringHom_ncOne (Int.castRingHom (ZMod (ℓ ^ (m + 1)))) w
  map_mul' g₁ g₂ := by
    apply Subtype.ext; funext ⟨w, hw⟩
    have hle : w.length ≤ m := (mem_wordsLe m w).mp hw
    change ((magnusInt N (g₁ * g₂) w : ℤ) : ZMod (ℓ ^ (m + 1))) =
      ncMul (extTrunc (resTrunc (Int.castRingHom _ ∘ magnusInt N g₁)))
            (extTrunc (resTrunc (Int.castRingHom _ ∘ magnusInt N g₂))) w
    rw [magnusInt_mul, ncMul_congr_le (fun u hu => extTrunc_resTrunc _ hu)
        (fun v hv => extTrunc_resTrunc _ hv) hle]
    exact ringHom_ncMul (Int.castRingHom (ZMod (ℓ ^ (m + 1)))) (magnusInt N g₁) (magnusInt N g₂) w

private def truncKer (N ℓ m : ℕ) [Fact (Nat.Prime ℓ)] :
    NormalLSubgroup (FreeGroup (Fin N)) ℓ :=
  ⟨(truncMagnus N ℓ m).ker, (truncMagnus N ℓ m).normal_ker, by
    rcases card_truncUnit (N := N) (ℓ := ℓ) m with ⟨R, hR⟩
    have _ : Finite (TruncUnit N ℓ m) := by
      have hpos : 0 < Nat.card (TruncUnit N ℓ m) := by rw [hR]; exact pow_pos prime_pos R
      exact Nat.finite_of_card_ne_zero (Nat.ne_of_gt hpos)
    have hdvd : Nat.card (FreeGroup (Fin N) ⧸ (truncMagnus N ℓ m).ker) ∣
        Nat.card (TruncUnit N ℓ m) := by
      have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange (truncMagnus N ℓ m)).toEquiv
      rw [heq]
      exact Subgroup.card_subgroup_dvd_card (truncMagnus N ℓ m).range
    rw [hR] at hdvd
    rcases (Nat.dvd_prime_pow (Fact.out : Nat.Prime ℓ)).mp hdvd with ⟨k, _, hk⟩
    exact ⟨k, hk⟩⟩

private def truncProj {m₁ m₂ : ℕ} (h : m₂ ≤ m₁) :
    TruncUnit N ℓ m₁ →* TruncUnit N ℓ m₂ where
  toFun f :=
    ⟨fun w =>
      ZMod.castHom (pow_dvd_pow ℓ (Nat.succ_le_succ h)) (ZMod (ℓ ^ (m₂ + 1)))
        (f.1 ⟨w.1, (mem_wordsLe m₁ w.1).mpr (le_trans ((mem_wordsLe m₂ w.1).mp w.2) h)⟩),
     by
       change ZMod.castHom (pow_dvd_pow ℓ (Nat.succ_le_succ h)) (ZMod (ℓ ^ (m₂ + 1)))
         (f.1 ⟨[], (mem_wordsLe m₁ []).mpr (Nat.zero_le m₁)⟩) = 1
       rw [f.2, map_one]⟩
  map_one' := by
    apply Subtype.ext; funext ⟨w, hw⟩
    exact ringHom_ncOne (ZMod.castHom (pow_dvd_pow ℓ (Nat.succ_le_succ h)) _) w
  map_mul' f g := by
    apply Subtype.ext; funext ⟨w, hw⟩
    have hle2 : w.length ≤ m₂ := (mem_wordsLe m₂ w).mp hw
    let φ := ZMod.castHom (pow_dvd_pow ℓ (Nat.succ_le_succ h)) (ZMod (ℓ ^ (m₂ + 1)))
    change φ (ncMul (extTrunc f.1) (extTrunc g.1) w) =
      ncMul (extTrunc (fun u => φ (f.1 ⟨u.1, _⟩))) (extTrunc (fun u => φ (g.1 ⟨u.1, _⟩))) w
    rw [ringHom_ncMul]
    refine ncMul_congr_le (fun u hu => ?_) (fun v hv => ?_) hle2
    · simp only [Function.comp_apply, extTrunc, (mem_wordsLe m₁ u).mpr (le_trans hu h),
        (mem_wordsLe m₂ u).mpr hu, ↓reduceDIte]
    · simp only [Function.comp_apply, extTrunc, (mem_wordsLe m₁ v).mpr (le_trans hv h),
        (mem_wordsLe m₂ v).mpr hv, ↓reduceDIte]

private lemma truncProj_truncMagnus {m₁ m₂ : ℕ} (h : m₂ ≤ m₁) (g : FreeGroup (Fin N)) :
    truncProj (N := N) (ℓ := ℓ) h (truncMagnus N ℓ m₁ g) = truncMagnus N ℓ m₂ g := by
  apply Subtype.ext; funext ⟨w, hw⟩
  change ZMod.castHom (pow_dvd_pow ℓ (Nat.succ_le_succ h)) (ZMod (ℓ ^ (m₂ + 1)))
    ((magnusInt N g w : ℤ) : ZMod (ℓ ^ (m₁ + 1))) = ((magnusInt N g w : ℤ) : ZMod (ℓ ^ (m₂ + 1)))
  simp

private lemma truncKer_antitone {m₁ m₂ : ℕ} (h : m₂ ≤ m₁) :
    (truncKer N ℓ m₁).1 ≤ (truncKer N ℓ m₂).1 := by
  intro g hg
  simp only [truncKer, MonoidHom.mem_ker] at hg ⊢
  rw [← truncProj_truncMagnus h g, hg, map_one]

private def evalTruncAt (x : ProLCompletion (FreeGroup (Fin N)) ℓ) (m : ℕ) : TruncUnit N ℓ m :=
  letI : (truncKer N ℓ m).1.Normal := (truncKer N ℓ m).2.1
  QuotientGroup.lift (truncKer N ℓ m).1 (truncMagnus N ℓ m) le_rfl (x.1 (truncKer N ℓ m))

private lemma evalTruncAt_compat (x : ProLCompletion (FreeGroup (Fin N)) ℓ) {m₁ m₂ : ℕ}
    (h : m₂ ≤ m₁) :
    truncProj h (evalTruncAt x m₁) = evalTruncAt x m₂ := by
  let _ : (truncKer N ℓ m₁).1.Normal := (truncKer N ℓ m₁).2.1
  let _ : (truncKer N ℓ m₂).1.Normal := (truncKer N ℓ m₂).2.1
  have hcomp := x.2 (truncKer N ℓ m₁) (truncKer N ℓ m₂) (truncKer_antitone h)
  rcases QuotientGroup.mk_surjective (x.1 (truncKer N ℓ m₁)) with ⟨g, hg⟩
  have h2 : x.1 (truncKer N ℓ m₂) = QuotientGroup.mk g := by
    rw [← hcomp, ← hg]; rfl
  simp only [evalTruncAt, ← hg, h2]
  exact truncProj_truncMagnus h g

private def iotaSeq (x : ProLCompletion (FreeGroup (Fin N)) ℓ) (w : List (Fin N)) (m : ℕ) : ℤ :=
  let M := max m w.length
  ((evalTruncAt x M).1 ⟨w, (mem_wordsLe M w).mpr (le_max_right m w.length)⟩).val

private lemma iotaSeq_dvd (x : ProLCompletion (FreeGroup (Fin N)) ℓ) (w : List (Fin N))
    {m₁ m₂ : ℕ} (h : m₂ ≤ m₁) :
    ((ℓ : ℤ) ^ (m₂ + 1)) ∣ (iotaSeq x w m₁ - iotaSeq x w m₂) := by
  set M₁ := max m₁ w.length
  set M₂ := max m₂ w.length
  have hM : M₂ ≤ M₁ := max_le_max_right w.length h
  have hcompat := evalTruncAt_compat x hM
  have hval :
      ZMod.castHom (pow_dvd_pow ℓ (Nat.succ_le_succ hM)) (ZMod (ℓ ^ (M₂ + 1)))
        ((evalTruncAt x M₁).1 ⟨w, (mem_wordsLe M₁ w).mpr (le_max_right m₁ w.length)⟩) =
      (evalTruncAt x M₂).1 ⟨w, (mem_wordsLe M₂ w).mpr (le_max_right m₂ w.length)⟩ :=
    congrFun (congrArg Subtype.val hcompat)
      ⟨w, (mem_wordsLe M₂ w).mpr (le_max_right m₂ w.length)⟩
  have _ : NeZero (ℓ ^ (M₁ + 1)) := ⟨pow_ne_zero _ (Nat.ne_of_gt prime_pos)⟩
  have _ : NeZero (ℓ ^ (M₂ + 1)) := ⟨pow_ne_zero _ (Nat.ne_of_gt prime_pos)⟩
  have hdvdM : ℓ ^ (m₂ + 1) ∣ ℓ ^ (M₂ + 1) := pow_dvd_pow ℓ (Nat.succ_le_succ (le_max_left _ _))
  have hmod : (iotaSeq x w m₁ : ZMod (ℓ ^ (M₂ + 1))) = (iotaSeq x w m₂ : ZMod (ℓ ^ (M₂ + 1))) := by
    simp only [iotaSeq, Int.cast_natCast]
    have h1 : (((evalTruncAt x M₁).1 ⟨w, (mem_wordsLe M₁ w).mpr (le_max_right m₁ w.length)⟩).val :
        ZMod (ℓ ^ (M₂ + 1))) =
        ZMod.castHom (pow_dvd_pow ℓ (Nat.succ_le_succ hM)) (ZMod (ℓ ^ (M₂ + 1)))
          ((evalTruncAt x M₁).1 ⟨w, (mem_wordsLe M₁ w).mpr (le_max_right m₁ w.length)⟩) := by
      rw [← ZMod.natCast_zmod_val
        ((evalTruncAt x M₁).1 ⟨w, (mem_wordsLe M₁ w).mpr (le_max_right m₁ w.length)⟩)]
      simp
    change (((evalTruncAt x M₁).1 ⟨w, (mem_wordsLe M₁ w).mpr (le_max_right m₁ w.length)⟩).val :
        ZMod (ℓ ^ (M₂ + 1))) =
      (((evalTruncAt x M₂).1 ⟨w, (mem_wordsLe M₂ w).mpr (le_max_right m₂ w.length)⟩).val :
        ZMod (ℓ ^ (M₂ + 1)))
    rw [h1, hval, ZMod.natCast_zmod_val]
  have hdvdM2 : ((ℓ ^ (M₂ + 1) : ℕ) : ℤ) ∣ (iotaSeq x w m₁ - iotaSeq x w m₂) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, sub_self]
  exact dvd_trans (Int.ofNat_dvd.mpr hdvdM) (by simpa using hdvdM2)

private lemma padic_norm_dvd_pow (k : ℕ) (z : ℤ) (h : ((ℓ : ℤ) ^ k) ∣ z) :
    ‖(z : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(k : ℤ)) := by
  rcases h with ⟨q, rfl⟩
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, norm_mul, Padic.norm_p_pow]
  have hq : ‖(q : ℚ_[ℓ])‖ ≤ 1 := Padic.norm_int_le_one q
  have hp : (0 : ℝ) ≤ (ℓ : ℝ) ^ (-(k : ℤ)) := by positivity
  calc (ℓ : ℝ) ^ (-(k : ℤ)) * ‖(q : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(k : ℤ)) * 1 :=
        mul_le_mul_of_nonneg_left hq hp
    _ = (ℓ : ℝ) ^ (-(k : ℤ)) := mul_one _

private lemma iotaSeq_cauchy (x : ProLCompletion (FreeGroup (Fin N)) ℓ) (w : List (Fin N)) :
    CauchySeq (fun m : ℕ => (iotaSeq x w m : ℚ_[ℓ])) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hbase : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
  have htend : Filter.Tendsto (fun m : ℕ => ((ℓ : ℝ)⁻¹) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbase)
  rcases (htend.eventually (gt_mem_nhds hε)).exists with ⟨K, hK⟩
  refine ⟨K, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have hle : ‖(iotaSeq x w m : ℚ_[ℓ]) - (iotaSeq x w n : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(K : ℤ)) := by
    wlog hmn : n ≤ m generalizing m n
    · rw [norm_sub_rev]; exact this n hn m hm (le_of_not_ge hmn)
    have hdvd := iotaSeq_dvd x w hmn
    have hdvdK : ((ℓ : ℤ) ^ K) ∣ (iotaSeq x w m - iotaSeq x w n) :=
      dvd_trans (pow_dvd_pow (ℓ : ℤ) (by omega : K ≤ n + 1)) hdvd
    have hnorm := padic_norm_dvd_pow (ℓ := ℓ) K (iotaSeq x w m - iotaSeq x w n) hdvdK
    simpa [Int.cast_sub] using hnorm
  have hpow : (ℓ : ℝ) ^ (-(K : ℤ)) = ((ℓ : ℝ)⁻¹) ^ K := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hpow] at hle
  exact lt_of_le_of_lt hle hK

private noncomputable def iotaRaw (N ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (x : ProLCompletion (FreeGroup (Fin N)) ℓ) : NCSeries N ℚ_[ℓ] :=
  fun w => Filter.limUnder Filter.atTop (fun m : ℕ => (iotaSeq x w m : ℚ_[ℓ]))

private lemma iotaRaw_tendsto (x : ProLCompletion (FreeGroup (Fin N)) ℓ) (w : List (Fin N)) :
    Filter.Tendsto (fun m : ℕ => (iotaSeq x w m : ℚ_[ℓ])) Filter.atTop
      (nhds (iotaRaw N ℓ x w)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (iotaSeq_cauchy x w)
  have heq : iotaRaw N ℓ x w = L := hL.limUnder_eq
  rw [heq]; exact hL

private lemma iotaRaw_norm_le_one (x : ProLCompletion (FreeGroup (Fin N)) ℓ) (w : List (Fin N)) :
    ‖iotaRaw N ℓ x w‖ ≤ 1 := by
  have ht := (iotaRaw_tendsto x w).norm
  exact le_of_tendsto ht (Filter.Eventually.of_forall fun m => Padic.norm_int_le_one _)

private lemma iotaRaw_approx (x : ProLCompletion (FreeGroup (Fin N)) ℓ) (w : List (Fin N)) (m : ℕ) :
    ‖iotaRaw N ℓ x w - (iotaSeq x w m : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
  have ht : Filter.Tendsto (fun j : ℕ => ‖(iotaSeq x w j : ℚ_[ℓ]) - (iotaSeq x w m : ℚ_[ℓ])‖)
      Filter.atTop (nhds ‖iotaRaw N ℓ x w - (iotaSeq x w m : ℚ_[ℓ])‖) :=
    ((iotaRaw_tendsto x w).sub tendsto_const_nhds).norm
  refine le_of_tendsto ht ?_
  rw [Filter.eventually_atTop]
  refine ⟨m, fun j hj => ?_⟩
  have := padic_norm_dvd_pow (ℓ := ℓ) (m + 1) (iotaSeq x w j - iotaSeq x w m) (iotaSeq_dvd x w hj)
  simpa [Int.cast_sub] using this

private lemma iotaRaw_toProL (g : FreeGroup (Fin N)) :
    iotaRaw N ℓ (toProL g) = magnusMap N ℓ g := by
  funext w
  rw [← magnusInt_cast_padic g w]
  have ht1 := iotaRaw_tendsto (N := N) (ℓ := ℓ) (toProL g) w
  have ht2 : Filter.Tendsto (fun m : ℕ => (iotaSeq (toProL (ℓ := ℓ) g) w m : ℚ_[ℓ]))
      Filter.atTop (nhds (magnusInt N g w : ℚ_[ℓ])) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hbase : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
    have htend : Filter.Tendsto (fun m : ℕ => ((ℓ : ℝ)⁻¹) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbase)
    rcases (htend.eventually (gt_mem_nhds hε)).exists with ⟨K, hK⟩
    refine ⟨K, fun m hm => ?_⟩
    rw [dist_eq_norm]
    set M := max m w.length
    have _ : NeZero (ℓ ^ (M + 1)) := ⟨pow_ne_zero _ (Nat.ne_of_gt (prime_pos (ℓ := ℓ)))⟩
    have hseq : (iotaSeq (toProL (ℓ := ℓ) g) w m : ZMod (ℓ ^ (M + 1))) =
        (magnusInt N g w : ZMod (ℓ ^ (M + 1))) := by
      simp only [iotaSeq, evalTruncAt, toProL, QuotientGroup.lift_mk, truncMagnus,
        Int.cast_natCast, ZMod.natCast_zmod_val]
      rfl
    have hdvdM : ((ℓ ^ (M + 1) : ℕ) : ℤ) ∣ (iotaSeq (toProL (ℓ := ℓ) g) w m - magnusInt N g w) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hseq, sub_self]
    have hdvdK : ((ℓ : ℤ) ^ K) ∣ (iotaSeq (toProL (ℓ := ℓ) g) w m - magnusInt N g w) :=
      dvd_trans (pow_dvd_pow (ℓ : ℤ) (by omega : K ≤ M + 1)) (by simpa using hdvdM)
    have hnorm := padic_norm_dvd_pow (ℓ := ℓ) K
      (iotaSeq (toProL (ℓ := ℓ) g) w m - magnusInt N g w) hdvdK
    have hpow : (ℓ : ℝ) ^ (-(K : ℤ)) = ((ℓ : ℝ)⁻¹) ^ K := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [Int.cast_sub, hpow] at hnorm
    exact lt_of_le_of_lt hnorm hK
  exact tendsto_nhds_unique ht1 ht2

private lemma iotaRaw_continuous :
    Continuous (iotaRaw N ℓ) := by
  let _ : ∀ K : NormalLSubgroup (FreeGroup (Fin N)) ℓ,
      TopologicalSpace (FreeGroup (Fin N) ⧸ K.1) := fun _ => ⊥
  have _ : ∀ K : NormalLSubgroup (FreeGroup (Fin N)) ℓ,
      DiscreteTopology (FreeGroup (Fin N) ⧸ K.1) := fun _ => ⟨rfl⟩
  refine continuous_pi fun w => ?_
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hbase : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
  have htend : Filter.Tendsto (fun m : ℕ => ((ℓ : ℝ)⁻¹) ^ (m + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbase)).comp
      (Filter.tendsto_add_atTop_nat 1)
  rcases (htend.eventually (gt_mem_nhds hε)).exists with ⟨m, hm⟩
  set M := max m w.length
  have hopen : IsOpen {y : ProLCompletion (FreeGroup (Fin N)) ℓ |
      y.1 (truncKer N ℓ M) = x.1 (truncKer N ℓ M)} := by
    have hcont_proj : Continuous (fun y : ProLCompletion (FreeGroup (Fin N)) ℓ =>
        y.1 (truncKer N ℓ M)) := (continuous_apply (truncKer N ℓ M)).comp continuous_subtype_val
    exact (isOpen_discrete {x.1 (truncKer N ℓ M)}).preimage hcont_proj
  refine Filter.mem_of_superset (hopen.mem_nhds rfl) fun y hy => ?_
  have hseq_eq : iotaSeq y w m = iotaSeq x w m := by
    simp only [iotaSeq, evalTruncAt, M] at hy ⊢
    rw [hy]
  show dist (iotaRaw N ℓ y w) (iotaRaw N ℓ x w) < ε
  rw [dist_eq_norm]
  have hsub : iotaRaw N ℓ y w - iotaRaw N ℓ x w =
      (iotaRaw N ℓ y w - (iotaSeq y w m : ℚ_[ℓ])) +
      ((iotaSeq x w m : ℚ_[ℓ]) - iotaRaw N ℓ x w) := by
    rw [hseq_eq]; ring
  rw [hsub]
  have h1 := iotaRaw_approx y w m
  have h2 := iotaRaw_approx x w m
  rw [← norm_neg, neg_sub] at h2
  have hmax : ‖(iotaRaw N ℓ y w - (iotaSeq y w m : ℚ_[ℓ])) +
      ((iotaSeq x w m : ℚ_[ℓ]) - iotaRaw N ℓ x w)‖ ≤
      (ℓ : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) :=
    le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h1 h2)
  have hpow : (ℓ : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = ((ℓ : ℝ)⁻¹) ^ (m + 1) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hpow] at hmax
  exact lt_of_le_of_lt hmax hm

private lemma iotaRaw_isGroupLike (x : ProLCompletion (FreeGroup (Fin N)) ℓ) :
    IsGroupLike (iotaRaw N ℓ x) := by
  have hsub : Set.range (iotaRaw N ℓ) ⊆ ProUnip N ℓ := by
    have hdense := denseRange_toProL (FreeGroup (Fin N)) (ℓ := ℓ)
    have hpre : Set.range (toProL (G := FreeGroup (Fin N)) (ℓ := ℓ)) ⊆
        (iotaRaw N ℓ) ⁻¹' ProUnip N ℓ := by
      rintro _ ⟨g, rfl⟩
      simp only [Set.mem_preimage, iotaRaw_toProL, ProUnip, Set.mem_ofPred_eq]
      exact isGroupLike_magnusMap g
    have hcl := closure_minimal hpre (isClosed_proUnip.preimage iotaRaw_continuous)
    rw [hdense.closure_eq] at hcl
    rintro _ ⟨y, rfl⟩
    exact hcl (Set.mem_univ y)
  exact hsub ⟨x, rfl⟩

omit [Fact (Nat.Prime ℓ)] in
private lemma proLMul_continuous {G : Type*} [Group G] :
    Continuous (fun p : ProLCompletion G ℓ × ProLCompletion G ℓ => proLMul p.1 p.2) := by
  let _ : ∀ K : NormalLSubgroup G ℓ, TopologicalSpace (G ⧸ K.1) := fun _ => ⊥
  have _ : ∀ K : NormalLSubgroup G ℓ, DiscreteTopology (G ⧸ K.1) := fun _ => ⟨rfl⟩
  refine Continuous.subtype_mk (continuous_pi fun K => ?_) _
  let _ : K.1.Normal := K.2.1
  have h1 : Continuous (fun p : ProLCompletion G ℓ × ProLCompletion G ℓ => p.1.1 K) :=
    (continuous_apply K).comp (continuous_subtype_val.comp continuous_fst)
  have h2 : Continuous (fun p : ProLCompletion G ℓ × ProLCompletion G ℓ => p.2.1 K) :=
    (continuous_apply K).comp (continuous_subtype_val.comp continuous_snd)
  exact (continuous_of_discreteTopology (f := fun q : (G ⧸ K.1) × (G ⧸ K.1) => q.1 * q.2)).comp
    (h1.prodMk h2)

private lemma iotaRaw_proLMul (x y : ProLCompletion (FreeGroup (Fin N)) ℓ) :
    iotaRaw N ℓ (proLMul x y) = ncMul (iotaRaw N ℓ x) (iotaRaw N ℓ y) := by
  have hcont1 : Continuous (fun p : ProLCompletion (FreeGroup (Fin N)) ℓ ×
      ProLCompletion (FreeGroup (Fin N)) ℓ => iotaRaw N ℓ (proLMul p.1 p.2)) :=
    iotaRaw_continuous.comp proLMul_continuous
  have hcont2 : Continuous (fun p : ProLCompletion (FreeGroup (Fin N)) ℓ ×
      ProLCompletion (FreeGroup (Fin N)) ℓ => ncMul (iotaRaw N ℓ p.1) (iotaRaw N ℓ p.2)) :=
    ncMul_continuous.comp ((iotaRaw_continuous.comp continuous_fst).prodMk
      (iotaRaw_continuous.comp continuous_snd))
  have hdense : DenseRange (fun q : FreeGroup (Fin N) × FreeGroup (Fin N) =>
      (toProL (ℓ := ℓ) q.1, toProL (ℓ := ℓ) q.2)) :=
    (denseRange_toProL (FreeGroup (Fin N)) (ℓ := ℓ)).prodMap
      (denseRange_toProL (FreeGroup (Fin N)) (ℓ := ℓ))
  have heq : (fun p : ProLCompletion (FreeGroup (Fin N)) ℓ ×
      ProLCompletion (FreeGroup (Fin N)) ℓ => iotaRaw N ℓ (proLMul p.1 p.2)) =
      (fun p => ncMul (iotaRaw N ℓ p.1) (iotaRaw N ℓ p.2)) := by
    refine hdense.equalizer hcont1 hcont2 (funext fun ⟨g₁, g₂⟩ => ?_)
    have hmul : proLMul (toProL (ℓ := ℓ) g₁) (toProL (ℓ := ℓ) g₂) = toProL (g₁ * g₂) := by
      apply proL_ext; intro K; rfl
    dsimp only [Function.comp_apply]
    rw [hmul, iotaRaw_toProL, iotaRaw_toProL, iotaRaw_toProL, magnusMap_mul]
  exact congrFun heq (x, y)

private lemma iotaRaw_proLOne :
    iotaRaw N ℓ (proLOne (FreeGroup (Fin N)) ℓ) = ncOne N ℚ_[ℓ] := by
  rw [proLOne, iotaRaw_toProL]
  simp [magnusMap, FreeGroup.toWord_one, magnusWord]

private lemma iotaRaw_proLInv (x : ProLCompletion (FreeGroup (Fin N)) ℓ) :
    iotaRaw N ℓ (proLInv x) = ncInv (iotaRaw N ℓ x) := by
  refine ncInv_unique_left (iotaRaw_isGroupLike x).1 ?_
  rw [← iotaRaw_proLMul]
  have h1 : proLMul (proLInv x) x = proLOne (FreeGroup (Fin N)) ℓ := by
    apply proL_ext; intro K
    let _ : K.1.Normal := K.2.1
    exact inv_mul_cancel (x.1 K)
  rw [h1, iotaRaw_proLOne]

private lemma iotaRaw_proLPow (x : ProLCompletion (FreeGroup (Fin N)) ℓ) (k : ℕ) :
    iotaRaw N ℓ (proLPow x k) = ncPow (iotaRaw N ℓ x) k := by
  induction k with
  | zero => exact iotaRaw_proLOne
  | succ k ih => rw [proLPow, iotaRaw_proLMul, ih, ncPow]

private lemma ncLog_iotaRaw_proLZPow (x : ProLCompletion (FreeGroup (Fin N)) ℓ) (a : ℤ) :
    ncLog (iotaRaw N ℓ (proLZPow x a)) = (a : ℚ_[ℓ]) • ncLog (iotaRaw N ℓ x) := by
  cases a with
  | ofNat n =>
    simp only [proLZPow, iotaRaw_proLPow, Int.ofNat_eq_natCast, Int.cast_natCast]
    exact ncLog_ncPow (iotaRaw_isGroupLike x).1 n
  | negSucc n =>
    simp only [proLZPow, iotaRaw_proLInv, iotaRaw_proLPow, Int.cast_negSucc]
    have hpow_nil : ncPow (iotaRaw N ℓ x) (n + 1) [] = 1 := by
      rw [← iotaRaw_proLPow]; exact (iotaRaw_isGroupLike _).1
    rw [ncLog_ncInv hpow_nil, ncLog_ncPow (iotaRaw_isGroupLike x).1 (n + 1), neg_smul]

-- Nilpotency of the augmentation ideal in MonoidAlgebra (ZMod ℓ) P for any finite ℓ-group P
private noncomputable def augHom (P : Type*) [Group P] : MonoidAlgebra (ZMod ℓ) P →+* ZMod ℓ :=
  MonoidAlgebra.liftNCRingHom (RingHom.id (ZMod ℓ)) (1 : P →* ZMod ℓ) (fun _ _ => Commute.all _ _)

private lemma augHom_single {P : Type*} [Group P] (g : P) (c : ZMod ℓ) :
    augHom (ℓ := ℓ) P (MonoidAlgebra.single g c) = c := by
  simp [augHom]

private lemma monoidAlgebra_coeff_sum {α P : Type*} [Group P] (s : Finset α)
    (f : α → MonoidAlgebra (ZMod ℓ) P) (h : P) :
    (∑ a ∈ s, f a).coeff h = ∑ a ∈ s, (f a).coeff h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private lemma monoidAlgebra_sum_coeff {P : Type*} [Group P] (x : MonoidAlgebra (ZMod ℓ) P) :
    x = ∑ g ∈ x.coeff.support, x.coeff g • MonoidAlgebra.single g (1 : ZMod ℓ) := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb =>
    have hsub : (a + b).coeff.support ⊆ a.coeff.support ∪ b.coeff.support := by
      intro g hg
      rw [Finset.mem_union]
      by_contra h
      push Not at h
      simp only [Finsupp.mem_support_iff, ne_eq, not_not] at h hg
      have h0 : (a + b).coeff g = 0 := by simp [h.1, h.2]
      exact hg h0
    have hexp : ∀ y : MonoidAlgebra (ZMod ℓ) P, ∀ S : Finset P, y.coeff.support ⊆ S →
        ∑ g ∈ S, y.coeff g • MonoidAlgebra.single g (1 : ZMod ℓ) =
        ∑ g ∈ y.coeff.support, y.coeff g • MonoidAlgebra.single g (1 : ZMod ℓ) := by
      intro y S hS
      symm
      refine Finset.sum_subset hS fun g _ hg => ?_
      rw [Finsupp.notMem_support_iff.mp hg, zero_smul]
    rw [← hexp (a + b) (a.coeff.support ∪ b.coeff.support) hsub]
    conv_lhs => rw [iha, ihb]
    rw [← hexp a (a.coeff.support ∪ b.coeff.support) Finset.subset_union_left,
        ← hexp b (a.coeff.support ∪ b.coeff.support) Finset.subset_union_right,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [add_smul]
  | single g c =>
    by_cases hc : c = 0
    · subst hc; simp
    · have hsupp : (MonoidAlgebra.single g c : MonoidAlgebra (ZMod ℓ) P).coeff.support = {g} := by
        ext h; simp [hc, eq_comm]
      rw [hsupp, Finset.sum_singleton]
      simp

private lemma list_prod_aug_zero_of_pGroup :
    ∀ (r : ℕ) (P : Type*) [Group P] [Finite P],
      Nat.card P = ℓ ^ r →
      ∀ (L : List (MonoidAlgebra (ZMod ℓ) P)),
        L.length = ℓ ^ r → (∀ a ∈ L, augHom P a = 0) → L.prod = 0 := by
  intro r
  induction r with
  | zero =>
    intro P _ _ hcard L hlen haug
    have h1 : Nat.card P = 1 := by simpa using hcard
    have _ : Subsingleton P := (Nat.card_eq_one_iff_unique.mp h1).1
    cases L with
    | nil => simp at hlen
    | cons a rest =>
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons, pow_zero] at hlen; omega)
      subst hnil
      simp only [List.prod_cons, List.prod_nil, mul_one]
      have ha0 : augHom P a = 0 := haug a (by simp)
      have ha_eq : a = MonoidAlgebra.single (1 : P) (a.coeff 1) := by
        conv_lhs => rw [monoidAlgebra_sum_coeff a]
        by_cases h1mem : (1 : P) ∈ a.coeff.support
        · have hsupp : a.coeff.support = {1} := by
            ext x; simp [Subsingleton.elim x 1, h1mem]
          rw [hsupp, Finset.sum_singleton]; simp
        · have hsupp : a.coeff.support = ∅ := by
            ext x; simp [Subsingleton.elim x 1, h1mem]
          rw [hsupp, Finset.sum_empty, Finsupp.notMem_support_iff.mp h1mem]
          simp
      have hcoeff : a.coeff 1 = 0 := by
        rw [← augHom_single (ℓ := ℓ) (1 : P) (a.coeff 1), ← ha_eq, ha0]
      rw [ha_eq, hcoeff]; simp
  | succ r ih =>
    intro P _ _ hcard L hlen haug
    have hp : IsPGroup ℓ P := IsPGroup.of_card hcard
    have hcard_gt : 1 < Nat.card P := by
      rw [hcard]
      exact one_lt_pow₀ (Fact.out : Nat.Prime ℓ).one_lt (Nat.succ_ne_zero r)
    have _ : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp hcard_gt
    have _ : Nontrivial ↥(Subgroup.center P) := hp.center_nontrivial
    obtain ⟨⟨z, hz_cent⟩, hz_ne⟩ := exists_ne (1 : ↥(Subgroup.center P))
    have hz1 : z ≠ 1 := fun h => hz_ne (Subtype.ext h)
    obtain ⟨k0, hk0⟩ := hp z
    have hdvd_ord : orderOf z ∣ ℓ ^ k0 := orderOf_dvd_of_pow_eq_one hk0
    rcases (Nat.dvd_prime_pow (Fact.out : Nat.Prime ℓ)).mp hdvd_ord with ⟨k, _, hk⟩
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0' : k = 0 := by omega
      rw [hk0', pow_zero] at hk
      exact hz1 (orderOf_eq_one_iff.mp hk)
    let z₀ : P := z ^ (ℓ ^ (k - 1))
    have hz₀_cent : z₀ ∈ Subgroup.center P := Subgroup.pow_mem _ hz_cent _
    have hz₀_pow : z₀ ^ ℓ = 1 := by
      dsimp only [z₀]
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hk_pos, ← hk, pow_orderOf_eq_one]
    have hz₀_ne : z₀ ≠ 1 := by
      intro h
      have hdvd : orderOf z ∣ ℓ ^ (k - 1) := orderOf_dvd_of_pow_eq_one h
      rw [hk] at hdvd
      have hle := Nat.le_of_dvd (pow_pos prime_pos _) hdvd
      have hlt : ℓ ^ (k - 1) < ℓ ^ k :=
        Nat.pow_lt_pow_right (Fact.out : Nat.Prime ℓ).one_lt (by omega)
      omega
    have hz₀_ord : orderOf z₀ = ℓ := by
      have hdvd := orderOf_dvd_of_pow_eq_one hz₀_pow
      rcases (Nat.dvd_prime (Fact.out : Nat.Prime ℓ)).mp hdvd with h1 | hℓ
      · exact absurd (orderOf_eq_one_iff.mp h1) hz₀_ne
      · exact hℓ
    let Z : Subgroup P := Subgroup.zpowers z₀
    have hZ_norm : Z.Normal :=
      ⟨fun x hx g => by
        rcases Subgroup.mem_zpowers_iff.mp hx with ⟨n, rfl⟩
        have hcomm : g * z₀ ^ n = z₀ ^ n * g :=
          Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hz₀_cent n) g
        rw [hcomm, mul_inv_cancel_right]
        exact hx⟩
    let Q := P ⧸ Z
    have hZ_card : Nat.card Z = ℓ := by rw [Nat.card_zpowers, hz₀_ord]
    have hQ_card : Nat.card Q = ℓ ^ r := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [hcard, hZ_card, pow_succ] at hmul
      exact Nat.eq_of_mul_eq_mul_right prime_pos hmul.symm
    let π : MonoidAlgebra (ZMod ℓ) P →+* MonoidAlgebra (ZMod ℓ) Q :=
      MonoidAlgebra.mapDomainRingHom (ZMod ℓ) (QuotientGroup.mk' Z)
    let δ : MonoidAlgebra (ZMod ℓ) P :=
      MonoidAlgebra.single z₀ (1 : ZMod ℓ) - MonoidAlgebra.single (1 : P) (1 : ZMod ℓ)
    have hδ_comm : ∀ x : MonoidAlgebra (ZMod ℓ) P, x * δ = δ * x := by
      intro x
      have hsz_all : x * MonoidAlgebra.single z₀ (1 : ZMod ℓ) =
          MonoidAlgebra.single z₀ (1 : ZMod ℓ) * x := by
        induction x using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b iha ihb => rw [add_mul, mul_add, iha, ihb]
        | single g c =>
          simp only [MonoidAlgebra.single_mul_single, mul_one, one_mul]
          rw [(Subgroup.mem_center_iff.mp hz₀_cent g).symm]
      simp only [δ, ← MonoidAlgebra.one_def, mul_sub, sub_mul, mul_one, one_mul, hsz_all]
    have hδ_pow : δ ^ ℓ = 0 := by
      have hnat_zero : ∀ n : ℕ, ℓ ∣ n → (n : MonoidAlgebra (ZMod ℓ) P) = 0 := by
        intro n hn
        have h0 : (n : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff n ℓ).mpr hn
        have h1 : (n : MonoidAlgebra (ZMod ℓ) P) =
            (n : ZMod ℓ) • (1 : MonoidAlgebra (ZMod ℓ) P) := by
          rw [Nat.cast_smul_eq_nsmul, nsmul_one]
        rw [h1, h0, zero_smul]
      have hcomm1 : Commute (MonoidAlgebra.single z₀ (1 : ZMod ℓ))
          (-1 : MonoidAlgebra (ZMod ℓ) P) :=
        Commute.neg_right (Commute.one_right _)
      have hδ_eq : δ = MonoidAlgebra.single z₀ (1 : ZMod ℓ) + (-1 : MonoidAlgebra (ZMod ℓ) P) := by
        simp only [δ, ← MonoidAlgebra.one_def, sub_eq_add_neg]
      rw [hδ_eq, hcomm1.add_pow, Finset.sum_range_succ]
      have hmid : ∑ k ∈ Finset.range (ℓ - 1),
          (MonoidAlgebra.single z₀ (1 : ZMod ℓ)) ^ (k + 1) *
            (-1 : MonoidAlgebra (ZMod ℓ) P) ^ (ℓ - (k + 1)) * (ℓ.choose (k + 1)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hlt : k + 1 < ℓ := by have := Finset.mem_range.mp hk; omega
        have hdvd : ℓ ∣ ℓ.choose (k + 1) :=
          (Fact.out : Nat.Prime ℓ).dvd_choose_self (Nat.succ_ne_zero k) hlt
        rw [hnat_zero _ hdvd, mul_zero]
      have hsub1 : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel prime_pos
      have hrange : (∑ k ∈ Finset.range ℓ,
          (MonoidAlgebra.single z₀ (1 : ZMod ℓ)) ^ k *
            (-1 : MonoidAlgebra (ZMod ℓ) P) ^ (ℓ - k) * (ℓ.choose k)) =
          (-1 : MonoidAlgebra (ZMod ℓ) P) ^ ℓ := by
        conv_lhs => arg 1; rw [← hsub1]
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
          hmid, zero_add]
      have htop : (MonoidAlgebra.single z₀ (1 : ZMod ℓ)) ^ ℓ *
            (-1 : MonoidAlgebra (ZMod ℓ) P) ^ (ℓ - ℓ) * (ℓ.choose ℓ) = 1 := by
        rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
            MonoidAlgebra.single_pow, one_pow, hz₀_pow, ← MonoidAlgebra.one_def]
      have hneg1 : (-1 : MonoidAlgebra (ZMod ℓ) P) ^ ℓ = -1 := by
        by_cases h2 : ℓ = 2
        · subst h2
          rw [neg_one_sq]
          have h20 : (2 : MonoidAlgebra (ZMod 2) P) = 0 := hnat_zero 2 dvd_rfl
          have h11 : (1 : MonoidAlgebra (ZMod 2) P) + 1 = 0 := by
            simpa [one_add_one_eq_two] using h20
          exact eq_neg_of_add_eq_zero_left h11
        · exact ((Fact.out : Nat.Prime ℓ).odd_of_ne_two h2).neg_one_pow
      rw [hrange, htop, hneg1, neg_add_cancel]
    have hker_π : ∀ x : MonoidAlgebra (ZMod ℓ) P, π x = 0 → ∃ y, x = δ * y := by
      intro x hx
      have hrep_ex : ∀ q : Q, ∃ g : P, QuotientGroup.mk g = q := QuotientGroup.mk_surjective
      choose rep hrep using hrep_ex
      have hsingle_diff : ∀ g : P, ∃ y : MonoidAlgebra (ZMod ℓ) P,
          MonoidAlgebra.single g (1 : ZMod ℓ) - MonoidAlgebra.single (rep (QuotientGroup.mk g)) 1 =
            δ * y := by
        intro g
        have hmem : (rep (QuotientGroup.mk g))⁻¹ * g ∈ Z :=
          QuotientGroup.eq.mp (hrep (QuotientGroup.mk g))
        rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨t, ht⟩
        have ht_nat : ∃ m : ℕ, z₀ ^ m = (rep (QuotientGroup.mk g))⁻¹ * g := by
          refine ⟨(t % (ℓ : ℤ)).toNat, ?_⟩
          have hnonneg : 0 ≤ t % (ℓ : ℤ) :=
            Int.emod_nonneg t (by exact_mod_cast Nat.ne_of_gt prime_pos)
          have h1 : z₀ ^ (t % (ℓ : ℤ)).toNat = z₀ ^ (t % (ℓ : ℤ)) := by
            rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]
          rw [h1, ← ht]
          have hdiv : t = (ℓ : ℤ) * (t / ℓ) + t % ℓ := (Int.mul_ediv_add_emod t ℓ).symm
          conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hz₀_pow, one_zpow, one_mul]
        rcases ht_nat with ⟨m, hm⟩
        have hg_eq : g = rep (QuotientGroup.mk g) * z₀ ^ m := by
          rw [hm, mul_inv_cancel_left]
        have hgeom : ∀ m : ℕ, ∃ y : MonoidAlgebra (ZMod ℓ) P,
            MonoidAlgebra.single (z₀ ^ m) (1 : ZMod ℓ) - 1 = δ * y := by
          intro m
          induction m with
          | zero => exact ⟨0, by simp [← MonoidAlgebra.one_def]⟩
          | succ m ihm =>
            rcases ihm with ⟨y, hy⟩
            refine ⟨MonoidAlgebra.single (z₀ ^ m) 1 + y, ?_⟩
            rw [mul_add, ← hy, pow_succ']
            simp only [δ, ← MonoidAlgebra.one_def, sub_mul, MonoidAlgebra.single_mul_single,
              one_mul]
            abel
        rcases hgeom m with ⟨y, hy⟩
        refine ⟨MonoidAlgebra.single (rep (QuotientGroup.mk g)) 1 * y, ?_⟩
        conv_lhs => arg 1; rw [hg_eq]
        rw [← mul_assoc, ← hδ_comm, mul_assoc, ← hy, mul_sub, mul_one]
        simp only [MonoidAlgebra.single_mul_single, one_mul]
      choose yFn hyFn using hsingle_diff
      have hproj_zero :
          (∑ g ∈ x.coeff.support,
            x.coeff g • MonoidAlgebra.single (rep (QuotientGroup.mk g)) (1 : ZMod ℓ)) = 0 := by
        classical
        have hcoeff_eq : ∀ h : P,
            (∑ g ∈ x.coeff.support,
              x.coeff g • MonoidAlgebra.single (rep (QuotientGroup.mk g)) (1 : ZMod ℓ)).coeff h =
              0 := by
          intro h
          rw [monoidAlgebra_coeff_sum]
          by_cases hh : ∃ q : Q, rep q = h
          · rcases hh with ⟨q, rfl⟩
            have hπq : (π x).coeff q = 0 := by rw [hx]; simp
            have hπ_sum : (π x).coeff q =
                ∑ g ∈ x.coeff.support, if QuotientGroup.mk g = q then x.coeff g else 0 := by
              conv_lhs => rw [monoidAlgebra_sum_coeff x]
              rw [map_sum, monoidAlgebra_coeff_sum]
              refine Finset.sum_congr rfl fun g _ => ?_
              have hsmul : x.coeff g • MonoidAlgebra.single g (1 : ZMod ℓ) =
                  MonoidAlgebra.single g (x.coeff g) := by simp
              rw [hsmul]
              change (MonoidAlgebra.mapDomain (QuotientGroup.mk' Z)
                (MonoidAlgebra.single g (x.coeff g))).coeff q = _
              rw [MonoidAlgebra.mapDomain_single]
              by_cases hgq : QuotientGroup.mk g = q <;> simp [hgq]
            rw [← hπ_sum.symm.trans hπq]
            refine Finset.sum_congr rfl fun g _ => ?_
            by_cases hgq : QuotientGroup.mk g = q
            · simp [hgq]
            · have hrep_ne : rep (QuotientGroup.mk g) ≠ rep q := fun heq =>
                hgq (by rw [← hrep (QuotientGroup.mk g), heq, hrep q])
              simp [hgq, hrep_ne]
          · refine Finset.sum_eq_zero fun g _ => ?_
            have hne : rep (QuotientGroup.mk g) ≠ h := fun heq => hh ⟨QuotientGroup.mk g, heq⟩
            simp [hne]
        rw [monoidAlgebra_sum_coeff (∑ g ∈ x.coeff.support,
          x.coeff g • MonoidAlgebra.single (rep (QuotientGroup.mk g)) (1 : ZMod ℓ))]
        refine Finset.sum_eq_zero fun h _ => ?_
        rw [hcoeff_eq h, zero_smul]
      refine ⟨∑ g ∈ x.coeff.support, x.coeff g • yFn g, ?_⟩
      rw [Finset.mul_sum]
      calc x = (∑ g ∈ x.coeff.support, x.coeff g • MonoidAlgebra.single g (1 : ZMod ℓ)) -
               (∑ g ∈ x.coeff.support,
                 x.coeff g • MonoidAlgebra.single (rep (QuotientGroup.mk g)) (1 : ZMod ℓ)) := by
            rw [hproj_zero, sub_zero, ← monoidAlgebra_sum_coeff x]
        _ = ∑ g ∈ x.coeff.support, x.coeff g • (MonoidAlgebra.single g 1 -
              MonoidAlgebra.single (rep (QuotientGroup.mk g)) 1) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun g _ => (smul_sub _ _ _).symm
        _ = ∑ g ∈ x.coeff.support, δ * (x.coeff g • yFn g) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [hyFn g, mul_smul_comm]
    have hchunk : ∀ (t : ℕ) (M : List (MonoidAlgebra (ZMod ℓ) P)),
        M.length = t * ℓ ^ r → (∀ a ∈ M, augHom P a = 0) →
        ∃ y, M.prod = δ ^ t * y := by
      intro t
      induction t with
      | zero =>
        intro M hM _
        have : M = [] := List.eq_nil_of_length_eq_zero (by simpa using hM)
        subst this; exact ⟨1, by simp⟩
      | succ t iht =>
        intro M hM hMaug
        let M₁ := M.take (ℓ ^ r)
        let M₂ := M.drop (ℓ ^ r)
        have hM12 : M₁ ++ M₂ = M := List.take_append_drop _ _
        have hlen1 : M₁.length = ℓ ^ r := by
          simp only [M₁, List.length_take, hM]
          have : ℓ ^ r ≤ (t + 1) * ℓ ^ r := Nat.le_mul_of_pos_left _ (Nat.succ_pos t)
          exact min_eq_left this
        have hlen2 : M₂.length = t * ℓ ^ r := by
          simp only [M₂, List.length_drop, hM, Nat.succ_mul]; omega
        have haug1 : ∀ a ∈ M₁, augHom P a = 0 := fun a ha => hMaug a (List.mem_of_mem_take ha)
        have haug2 : ∀ a ∈ M₂, augHom P a = 0 := fun a ha => hMaug a (List.mem_of_mem_drop ha)
        have haug_π : ∀ a : MonoidAlgebra (ZMod ℓ) P, augHom Q (π a) = augHom P a := by
          intro a
          induction a using MonoidAlgebra.induction_linear with
          | zero => simp
          | add u v ihu ihv => simp [map_add, ihu, ihv]
          | single g c =>
            change augHom Q (MonoidAlgebra.mapDomain (QuotientGroup.mk' Z)
              (MonoidAlgebra.single g c)) = _
            rw [MonoidAlgebra.mapDomain_single, augHom_single, augHom_single]
        have hπM1 : π M₁.prod = 0 := by
          rw [map_list_prod]
          refine ih Q hQ_card (M₁.map π) (by simp [hlen1]) fun b hb => ?_
          rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
          rw [haug_π a, haug1 a ha]
        rcases hker_π M₁.prod hπM1 with ⟨y₁, hy₁⟩
        rcases iht M₂ hlen2 haug2 with ⟨y₂, hy₂⟩
        refine ⟨y₁ * y₂, ?_⟩
        rw [← hM12, List.prod_append, hy₁, hy₂]
        have hcomm_pow : ∀ k, y₁ * δ ^ k = δ ^ k * y₁ := by
          intro k; induction k with
          | zero => simp
          | succ k ihk => rw [pow_succ, ← mul_assoc, ihk, mul_assoc, hδ_comm, ← mul_assoc]
        rw [pow_succ', mul_assoc, ← mul_assoc y₁ (δ ^ t), hcomm_pow, mul_assoc, mul_assoc]
    have hlen' : L.length = ℓ * ℓ ^ r := by rw [hlen, pow_succ']
    rcases hchunk ℓ L hlen' haug with ⟨y, hy⟩
    rw [hy, hδ_pow, zero_mul]

private lemma truncKer_le_of_card (K : NormalLSubgroup (FreeGroup (Fin N)) ℓ) :
    ∃ m : ℕ, (truncKer N ℓ m).1 ≤ K.1 := by
  rcases K.2.2 with ⟨r, hr⟩
  let _ : K.1.Normal := K.2.1
  let P := FreeGroup (Fin N) ⧸ K.1
  have _ : Finite P := proL_finite_quot K
  set m := ℓ ^ r
  refine ⟨m, fun g hg => ?_⟩
  simp only [truncKer, MonoidHom.mem_ker] at hg
  let genElem : Fin N → MonoidAlgebra (ZMod ℓ) P :=
    fun i => MonoidAlgebra.single (QuotientGroup.mk (FreeGroup.of i)) (1 : ZMod ℓ) -
             MonoidAlgebra.single (1 : P) (1 : ZMod ℓ)
  let wordProd : List (Fin N) → MonoidAlgebra (ZMod ℓ) P :=
    fun w => (w.map genElem).prod
  have hwordProd_append : ∀ u v, wordProd (u ++ v) = wordProd u * wordProd v := by
    intro u v; simp [wordProd]
  have hwordProd_zero : ∀ w : List (Fin N), m ≤ w.length → wordProd w = 0 := by
    intro w hw
    have hsplit : w = w.take m ++ w.drop m := (List.take_append_drop m w).symm
    rw [hsplit, hwordProd_append]
    have h0 : wordProd (w.take m) = 0 := by
      refine list_prod_aug_zero_of_pGroup r P hr ((w.take m).map genElem)
        (by simp [List.length_take, hw, m]) fun a ha => ?_
      rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
      simp [genElem, map_sub, augHom_single]
    rw [h0, zero_mul]
  let Φ : NCSeries N (ZMod ℓ) → MonoidAlgebra (ZMod ℓ) P :=
    fun f => ∑ w ∈ wordsLe N m, f w • wordProd w
  have hΦ_one : Φ (ncOne N (ZMod ℓ)) = 1 := by
    simp only [Φ]
    rw [Finset.sum_eq_single []]
    · simp [ncOne, wordProd]
    · intro w _ hw; simp [ncOne, hw]
    · intro h; exact absurd ((mem_wordsLe m []).mpr (Nat.zero_le m)) h
  have hΦ_mul : ∀ f₁ f₂ : NCSeries N (ZMod ℓ), Φ (ncMul f₁ f₂) = Φ f₁ * Φ f₂ := by
    intro f₁ f₂
    have hlhs :
        Φ (ncMul f₁ f₂) =
        ∑ p ∈ (wordsLe N m ×ˢ wordsLe N m).filter (fun p => p.1.length + p.2.length ≤ m),
          (f₁ p.1 * f₂ p.2) • wordProd (p.1 ++ p.2) := by
      simp only [Φ, ncMul, Finset.sum_smul]
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij (fun q => (q.1.take q.2, q.1.drop q.2)) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_sigma, mem_wordsLe, Finset.mem_range] at hq
        simp only [Finset.mem_filter, Finset.mem_product, mem_wordsLe]
        have hlen : (q.1.take q.2).length + (q.1.drop q.2).length = q.1.length := by
          rw [← List.length_append, List.take_append_drop]
        refine ⟨⟨by rw [List.length_take]; omega, by rw [List.length_drop]; omega⟩, by omega⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        rcases q₁ with ⟨w₁, i₁⟩; rcases q₂ with ⟨w₂, i₂⟩
        simp only [Finset.mem_coe, Finset.mem_sigma, mem_wordsLe, Finset.mem_range] at hq₁ hq₂
        simp only [Prod.mk.injEq] at heq
        have hw : w₁ = w₂ := by
          rw [← List.take_append_drop i₁ w₁, ← List.take_append_drop i₂ w₂, heq.1, heq.2]
        subst hw
        have hi : i₁ = i₂ := by
          have := congrArg List.length heq.1
          simp only [List.length_take] at this
          omega
        subst hi; rfl
      · intro p hp
        rcases p with ⟨u, v⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_wordsLe] at hp
        refine ⟨⟨u ++ v, u.length⟩, ?_, by simp⟩
        simp only [Finset.mem_coe, Finset.mem_sigma, mem_wordsLe, Finset.mem_range,
          List.length_append]; omega
      · intro q _
        dsimp only
        rw [List.take_append_drop]
    have hrhs :
        Φ f₁ * Φ f₂ =
        ∑ p ∈ (wordsLe N m ×ˢ wordsLe N m).filter (fun p => p.1.length + p.2.length ≤ m),
          (f₁ p.1 * f₂ p.2) • wordProd (p.1 ++ p.2) := by
      have hexp :
          Φ f₁ * Φ f₂ =
          ∑ w₁ ∈ wordsLe N m, ∑ w₂ ∈ wordsLe N m,
            (f₁ w₁ * f₂ w₂) • wordProd (w₁ ++ w₂) := by
        dsimp only [Φ]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← hwordProd_append]
      rw [hexp, ← Finset.sum_product']
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
      simp only [Finset.mem_filter, not_and, not_le] at hnot
      have hgt : m < (p.1 ++ p.2).length := by rw [List.length_append]; exact hnot hp
      rw [hwordProd_zero _ (le_of_lt hgt), smul_zero]
    rw [hlhs, hrhs]
  have hΦ_magnus : ∀ h : FreeGroup (Fin N),
      Φ (Int.castRingHom (ZMod ℓ) ∘ magnusInt N h) =
        MonoidAlgebra.single (QuotientGroup.mk h) (1 : ZMod ℓ) := by
    have hgen : ∀ i : Fin N,
        Φ (ncOne N (ZMod ℓ) + varT N (ZMod ℓ) i) =
          MonoidAlgebra.single (QuotientGroup.mk (FreeGroup.of i)) (1 : ZMod ℓ) := by
      intro i
      have hadd : ∀ f₁ f₂, Φ (f₁ + f₂) = Φ f₁ + Φ f₂ := fun f₁ f₂ => by
        simp [Φ, add_smul, Finset.sum_add_distrib]
      rw [hadd, hΦ_one]
      have hvar : Φ (varT N (ZMod ℓ) i) = genElem i := by
        simp only [Φ]
        have h1m : 1 ≤ m := Nat.one_le_pow r ℓ prime_pos
        rw [Finset.sum_eq_single [i]]
        · simp [varT, wordProd]
        · intro w _ hw; simp [varT, hw]
        · intro h; exact absurd ((mem_wordsLe m [i]).mpr (by simpa using h1m)) h
      rw [hvar]
      simp [genElem, ← MonoidAlgebra.one_def]
    have hword : ∀ w : List (Fin N × Bool),
        Φ (Int.castRingHom (ZMod ℓ) ∘ magnusIntWord w) =
          MonoidAlgebra.single (QuotientGroup.mk (FreeGroup.mk w)) (1 : ZMod ℓ) := by
      intro w
      induction w with
      | nil =>
        have : Int.castRingHom (ZMod ℓ) ∘ magnusIntWord [] = ncOne N (ZMod ℓ) := by
          funext u; exact ringHom_ncOne _ u
        rw [this, hΦ_one, MonoidAlgebra.one_def]; rfl
      | cons a rest ih =>
        rw [magnusIntWord_cast]
        rcases a with ⟨i, _ | _⟩
        · dsimp only
          rw [hΦ_mul, ih]
          have hinv_eq : Φ (ncInv (ncOne N (ZMod ℓ) + varT N (ZMod ℓ) i)) =
              MonoidAlgebra.single (QuotientGroup.mk (FreeGroup.of i)⁻¹) (1 : ZMod ℓ) := by
            have hmul1 : Φ (ncInv (ncOne N (ZMod ℓ) + varT N (ZMod ℓ) i)) *
                MonoidAlgebra.single (QuotientGroup.mk (FreeGroup.of i)) (1 : ZMod ℓ) = 1 := by
              rw [← hgen i, ← hΦ_mul,
                  ncInv_ncMul_self (show (ncOne N (ZMod ℓ) + varT N (ZMod ℓ) i) [] = 1 by
                    simp [ncOne, varT]),
                  hΦ_one]
            calc Φ (ncInv (ncOne N (ZMod ℓ) + varT N (ZMod ℓ) i))
                = Φ (ncInv (ncOne N (ZMod ℓ) + varT N (ZMod ℓ) i)) *
                  (MonoidAlgebra.single (QuotientGroup.mk (FreeGroup.of i)) (1 : ZMod ℓ) *
                   MonoidAlgebra.single (QuotientGroup.mk (FreeGroup.of i)⁻¹) (1 : ZMod ℓ)) := by
                  simp [MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def]
              _ = (Φ (ncInv (ncOne N (ZMod ℓ) + varT N (ZMod ℓ) i)) *
                   MonoidAlgebra.single (QuotientGroup.mk (FreeGroup.of i)) (1 : ZMod ℓ)) *
                  MonoidAlgebra.single (QuotientGroup.mk (FreeGroup.of i)⁻¹) (1 : ZMod ℓ) :=
                  (mul_assoc _ _ _).symm
              _ = MonoidAlgebra.single (QuotientGroup.mk (FreeGroup.of i)⁻¹) (1 : ZMod ℓ) := by
                  rw [hmul1, one_mul]
          rw [hinv_eq, MonoidAlgebra.single_mul_single, one_mul]
          congr 1
        · dsimp only
          rw [hΦ_mul, hgen i, ih, MonoidAlgebra.single_mul_single, one_mul]
          congr 1
    intro h
    simpa [magnusInt, FreeGroup.mk_toWord (x := h)] using hword h.toWord
  have hzero_mod : ∀ w ∈ wordsLe N m,
      ((magnusInt N g w : ℤ) : ZMod ℓ) = ncOne N (ZMod ℓ) w := by
    intro w hw
    have hval := congrFun (congrArg Subtype.val hg) ⟨w, hw⟩
    change ((magnusInt N g w : ℤ) : ZMod (ℓ ^ (m + 1))) = ncOne N (ZMod (ℓ ^ (m + 1))) w at hval
    have hdvd : ℓ ∣ ℓ ^ (m + 1) := dvd_pow_self ℓ (Nat.succ_ne_zero m)
    have hcast := congrArg (ZMod.castHom hdvd (ZMod ℓ)) hval
    simpa [ringHom_ncOne] using hcast
  have hΦ_g : Φ (Int.castRingHom (ZMod ℓ) ∘ magnusInt N g) = 1 := by
    rw [← hΦ_one]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Function.comp_apply, eq_intCast, hzero_mod w hw]
  have hsingle : MonoidAlgebra.single (QuotientGroup.mk g : P) (1 : ZMod ℓ) =
      MonoidAlgebra.single (1 : P) (1 : ZMod ℓ) := by
    rw [← hΦ_magnus g, hΦ_g, ← MonoidAlgebra.one_def]
  have _ : Fact (1 < ℓ) := ⟨(Fact.out : Nat.Prime ℓ).one_lt⟩
  have hmk : (QuotientGroup.mk g : P) = 1 := by
    classical
    by_contra hne
    have h0 := congrArg (fun f : MonoidAlgebra (ZMod ℓ) P => f.coeff (QuotientGroup.mk g)) hsingle
    simp [Ne.symm hne] at h0
  exact (QuotientGroup.eq_one_iff g).mp hmk

private lemma evalTruncAt_val_congr (z : ProLCompletion (FreeGroup (Fin N)) ℓ) {m₁ m₂ : ℕ}
    (hm : m₁ = m₂) (w : List (Fin N)) (hw₁ : w ∈ wordsLe N m₁) (hw₂ : w ∈ wordsLe N m₂) :
    ((evalTruncAt z m₁).1 ⟨w, hw₁⟩).val = ((evalTruncAt z m₂).1 ⟨w, hw₂⟩).val := by
  subst hm; rfl

private lemma iotaRaw_injective :
    Function.Injective (iotaRaw N ℓ) := by
  intro x y hxy
  let z := proLMul x (proLInv y)
  have hz : iotaRaw N ℓ z = ncOne N ℚ_[ℓ] := by
    rw [iotaRaw_proLMul, iotaRaw_proLInv, hxy, ncMul_ncInv_self (iotaRaw_isGroupLike y).1]
  have hz_one : z = proLOne (FreeGroup (Fin N)) ℓ := by
    apply proL_ext
    intro K
    rcases truncKer_le_of_card K with ⟨m, hm⟩
    let _ : (truncKer N ℓ m).1.Normal := (truncKer N ℓ m).2.1
    let _ : K.1.Normal := K.2.1
    have hzm : evalTruncAt z m = 1 := by
      apply Subtype.ext; funext ⟨w, hw⟩
      have hle : w.length ≤ m := (mem_wordsLe m w).mp hw
      have hM : max m w.length = m := max_eq_left hle
      have happrox := iotaRaw_approx z w m
      rw [hz] at happrox
      have _ : NeZero (ℓ ^ (m + 1)) := ⟨pow_ne_zero _ (Nat.ne_of_gt prime_pos)⟩
      by_cases hw0 : w = []
      · subst hw0; exact (evalTruncAt z m).2
      · rw [ncOne_ne_nil hw0, zero_sub, norm_neg] at happrox
        have hseq_eq : iotaSeq z w m =
            (((evalTruncAt z m).1 ⟨w, hw⟩).val : ℤ) := by
          unfold iotaSeq
          exact congrArg Nat.cast (evalTruncAt_val_congr z hM w _ hw)
        rw [hseq_eq, Int.cast_natCast] at happrox
        have hv_lt : ((evalTruncAt z m).1 ⟨w, hw⟩).val < ℓ ^ (m + 1) := ZMod.val_lt _
        have hv0 : ((evalTruncAt z m).1 ⟨w, hw⟩).val = 0 := by
          by_contra hv_ne
          have hnorm_v : ‖((((evalTruncAt z m).1 ⟨w, hw⟩).val : ℕ) : ℚ_[ℓ])‖ =
              (ℓ : ℝ) ^ (-(padicValNat ℓ ((evalTruncAt z m).1 ⟨w, hw⟩).val : ℤ)) := by
            rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hv_ne),
                Padic.valuation_natCast]
          rw [hnorm_v] at happrox
          have hbase : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
          have hle_exp : (-(padicValNat ℓ ((evalTruncAt z m).1 ⟨w, hw⟩).val : ℤ)) ≤
              -((m + 1 : ℕ) : ℤ) :=
            (zpow_le_zpow_iff_right₀ hbase).mp happrox
          have hval_ge : m + 1 ≤ padicValNat ℓ ((evalTruncAt z m).1 ⟨w, hw⟩).val := by omega
          have hdvd_v : ℓ ^ (m + 1) ∣ ((evalTruncAt z m).1 ⟨w, hw⟩).val :=
            dvd_trans (pow_dvd_pow ℓ hval_ge) pow_padicValNat_dvd
          have hle_v := Nat.le_of_dvd (Nat.pos_of_ne_zero hv_ne) hdvd_v
          omega
        change (evalTruncAt z m).1 ⟨w, hw⟩ = ncOne N (ZMod (ℓ ^ (m + 1))) w
        rw [ncOne_ne_nil hw0, ← ZMod.natCast_zmod_val ((evalTruncAt z m).1 ⟨w, hw⟩), hv0,
            Nat.cast_zero]
    have hzk : z.1 (truncKer N ℓ m) = 1 := by
      rcases QuotientGroup.mk_surjective (z.1 (truncKer N ℓ m)) with ⟨g, hg⟩
      rw [← hg]
      have hmg : truncMagnus N ℓ m g = 1 := by
        have h1 : evalTruncAt z m = truncMagnus N ℓ m g := by
          unfold evalTruncAt; rw [← hg]; rfl
        rw [← h1]; exact hzm
      exact (QuotientGroup.eq_one_iff g).mpr hmg
    have hcomp := z.2 (truncKer N ℓ m) K hm
    rw [← hcomp, hzk, map_one]; rfl
  apply proL_ext; intro K
  let _ : K.1.Normal := K.2.1
  have hzK : x.1 K * (y.1 K)⁻¹ = 1 :=
    congrArg (fun u : ProLCompletion (FreeGroup (Fin N)) ℓ => u.1 K) hz_one
  exact mul_inv_eq_one.mp hzK

end ProLEmbedding

/-! ### Section 5: Ultrametric bounds, `adIter`, and Q1 (empty interior) -/

section UltrametricAndQ1

variable {N ℓ : ℕ} [Fact (Nat.Prime ℓ)]

private lemma norm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℚ_[ℓ]) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ a ∈ s, ‖f a‖ ≤ C) :
    ‖∑ a ∈ s, f a‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma norm_add_eq_left_of_lt {a b : ℚ_[ℓ]} (h : ‖b‖ < ‖a‖) :
    ‖a + b‖ = ‖a‖ := by
  refine le_antisymm
    (le_trans (IsUltrametricDist.norm_add_le_max a b) (max_le le_rfl (le_of_lt h))) ?_
  have h1 : ‖a‖ ≤ max ‖a + b‖ ‖b‖ := by
    have heq : a = (a + b) + (-b) := by ring
    calc ‖a‖ = ‖(a + b) + (-b)‖ := by rw [← heq]
      _ ≤ max ‖a + b‖ ‖-b‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max ‖a + b‖ ‖b‖ := by rw [norm_neg]
  rcases le_max_iff.mp h1 with hle | hle
  · exact hle
  · exact absurd (lt_of_le_of_lt hle h) (lt_irrefl _)

private lemma padic_norm_nat_inv_le (m : ℕ) (hm : 1 ≤ m) :
    ‖(m : ℚ_[ℓ])⁻¹‖ ≤ (ℓ : ℝ) ^ m := by
  have hm0 : (m : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation hm0, Padic.valuation_natCast,
      zpow_neg, inv_inv, zpow_natCast]
  have hval : padicValNat ℓ m ≤ m := by
    have h1 : padicValNat ℓ m < 2 ^ padicValNat ℓ m := Nat.lt_two_pow_self
    have h2 : 2 ^ padicValNat ℓ m ≤ ℓ ^ padicValNat ℓ m :=
      Nat.pow_le_pow_left (prime_two_le (ℓ := ℓ)) _
    have h3 : ℓ ^ padicValNat ℓ m ≤ m :=
      Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    omega
  have hbase : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt.le
  exact pow_le_pow_right₀ hbase hval

private lemma padic_norm_factorial_inv_le (m : ℕ) :
    ‖(m.factorial : ℚ_[ℓ])⁻¹‖ ≤ (ℓ : ℝ) ^ (m ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, norm_mul]
    have h1 := padic_norm_nat_inv_le (ℓ := ℓ) (m + 1) (Nat.succ_pos m)
    have hmul : ‖((m + 1 : ℕ) : ℚ_[ℓ])⁻¹‖ * ‖(m.factorial : ℚ_[ℓ])⁻¹‖ ≤
        (ℓ : ℝ) ^ (m + 1) * (ℓ : ℝ) ^ (m ^ 2) :=
      mul_le_mul h1 ih (norm_nonneg _) (by positivity)
    refine le_trans hmul ?_
    rw [← pow_add]
    have hbase : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt.le
    exact pow_le_pow_right₀ hbase (by nlinarith)

private lemma ncPow_varT (i : Fin N) :
    ∀ (m : ℕ) (w : List (Fin N)),
      ncPow (varT N ℚ_[ℓ] i) m w = if w = List.replicate m i then 1 else 0
  | 0, w => by simp [ncPow, ncOne]
  | m + 1, w => by
    simp only [ncPow, ncMul, varT]
    by_cases hw : w = List.replicate (m + 1) i
    · subst hw
      rw [if_pos rfl, Finset.sum_eq_single 1]
      · simp [List.replicate_succ, ncPow_varT i m]
      · intro k hk hk1
        have hkle : k ≤ (List.replicate (m + 1) i).length :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hne : (List.replicate (m + 1) i).take k ≠ [i] := by
          intro h; have := congrArg List.length h
          simp only [List.length_take, List.length_replicate, List.length_cons,
            List.length_nil] at this hkle
          omega
        rw [if_neg hne, zero_mul]
      · intro h; simp at h
    · rw [if_neg hw]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : w.take k = [i]
      · rw [ncPow_varT i m (w.drop k)]
        by_cases h2 : w.drop k = List.replicate m i
        · exfalso; apply hw
          rw [← List.take_append_drop k w, h1, h2]; rfl
        · simp [h2]
      · simp [h1]

private lemma varX_apply (i : Fin N) (w : List (Fin N)) :
    varX N ℓ i w =
      if 1 ≤ w.length ∧ w = List.replicate w.length i then
        (-1 : ℚ_[ℓ]) ^ (w.length - 1) * (w.length : ℚ_[ℓ])⁻¹
      else 0 := by
  have hsub : (ncOne N ℚ_[ℓ] + varT N ℚ_[ℓ] i) - ncOne N ℚ_[ℓ] = varT N ℚ_[ℓ] i := by abel
  simp only [varX, ncLog, hsub, ncPow_varT]
  by_cases hw : 1 ≤ w.length ∧ w = List.replicate w.length i
  · rw [if_pos hw, Finset.sum_eq_single w.length]
    · rw [if_pos hw.2, mul_one]
    · intro m _ hmw
      have hne : w ≠ List.replicate m i := by
        intro h; have := congrArg List.length h; simp at this; exact hmw this.symm
      rw [if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hw.1, le_refl _⟩) h
  · rw [if_neg hw]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmem := Finset.mem_Icc.mp hm
    have hne : w ≠ List.replicate m i := by
      intro h
      have hlen : w.length = m := by have := congrArg List.length h; simpa using this
      subst hlen
      exact hw ⟨hmem.1, h⟩
    rw [if_neg hne, mul_zero]

private lemma varX_support (i : Fin N) {w : List (Fin N)} (hw : varX N ℓ i w ≠ 0) :
    w ≠ [] ∧ ∀ a ∈ w, a = i := by
  rw [varX_apply] at hw
  split_ifs at hw with h
  · refine ⟨by intro hnil; subst hnil; simp at h, fun a ha => ?_⟩
    rw [h.2] at ha
    exact List.eq_of_mem_replicate ha
  · exact absurd rfl hw

private lemma varX_singleton (i : Fin N) : varX N ℓ i [i] = 1 := by
  rw [varX_apply]
  simp

private lemma varX_norm_le (i : Fin N) (w : List (Fin N)) :
    ‖varX N ℓ i w‖ ≤ (ℓ : ℝ) ^ w.length := by
  rw [varX_apply]
  split_ifs with h
  · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact padic_norm_nat_inv_le w.length h.1
  · rw [norm_zero]; positivity

private noncomputable def adIter (u : NCSeries N ℚ_[ℓ]) : ℕ → NCSeries N ℚ_[ℓ] → NCSeries N ℚ_[ℓ]
  | 0, v => v
  | j + 1, v => ncBracket u (adIter u j v)

private lemma adIter_freeLiePoly (i₀ i₁ : Fin N) (j : ℕ) :
    FreeLiePoly N ℓ (adIter (varX N ℓ i₀) j (varX N ℓ i₁)) := by
  induction j with
  | zero => exact FreeLiePoly.gen i₁
  | succ j ih => exact FreeLiePoly.bracket (FreeLiePoly.gen i₀) ih

private lemma adIter_isPrimitive (i₀ i₁ : Fin N) (j : ℕ) :
    IsPrimitive (adIter (varX N ℓ i₀) j (varX N ℓ i₁)) := by
  induction j with
  | zero => exact isPrimitive_varX i₁
  | succ j ih => exact isPrimitive_ncBracket (isPrimitive_varX i₀) ih

private lemma list_count_add_le_length {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ w : List α, w.count a + w.count b ≤ w.length
  | [] => by simp
  | x :: w => by
    have ih := list_count_add_le_length hab w
    simp only [List.count_cons, List.length_cons]
    by_cases h1 : x = a
    · subst h1; simp [hab]; omega
    · by_cases h2 : x = b
      · subst h2; simp [h1]; omega
      · simp [h1, h2]; omega

private lemma list_count_take_drop {α : Type*} [DecidableEq α] (a : α) (k : ℕ) (w : List α) :
    (w.take k).count a + (w.drop k).count a = w.count a := by
  rw [← List.count_append, List.take_append_drop]

private lemma adIter_count {i₀ i₁ : Fin N} (hne : i₀ ≠ i₁) :
    ∀ (j : ℕ) (w : List (Fin N)),
      adIter (varX N ℓ i₀) j (varX N ℓ i₁) w ≠ 0 →
      1 ≤ w.count i₁ ∧ j ≤ w.count i₀ ∧ j + 1 ≤ w.length
  | 0, w, hw => by
    obtain ⟨hnil, hall⟩ := varX_support i₁ hw
    have hcount : w.count i₁ = w.length := by
      have : w = List.replicate w.length i₁ := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
      conv_lhs => rw [this]
      simp
    have hlen : 1 ≤ w.length := List.length_pos_of_ne_nil hnil
    exact ⟨by omega, Nat.zero_le _, hlen⟩
  | j + 1, w, hw => by
    simp only [adIter, ncBracket, Pi.sub_apply] at hw
    have hor : ncMul (varX N ℓ i₀) (adIter (varX N ℓ i₀) j (varX N ℓ i₁)) w ≠ 0 ∨
               ncMul (adIter (varX N ℓ i₀) j (varX N ℓ i₁)) (varX N ℓ i₀) w ≠ 0 := by
      by_contra h; push Not at h; exact hw (by rw [h.1, h.2, sub_self])
    rcases hor with hL | hR
    · simp only [ncMul] at hL
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hL
      have h1 : varX N ℓ i₀ (w.take k) ≠ 0 := left_ne_zero_of_mul hk
      have h2 : adIter (varX N ℓ i₀) j (varX N ℓ i₁) (w.drop k) ≠ 0 := right_ne_zero_of_mul hk
      obtain ⟨hnil1, hall1⟩ := varX_support i₀ h1
      have hc0_1 : 1 ≤ (w.take k).count i₀ := by
        have hrep : w.take k = List.replicate (w.take k).length i₀ :=
          List.eq_replicate_iff.mpr ⟨rfl, hall1⟩
        rw [hrep, List.count_replicate_self]
        exact List.length_pos_of_ne_nil hnil1
      obtain ⟨hc1_2, hc0_2, _⟩ := adIter_count hne j (w.drop k) h2
      have hsum0 := list_count_take_drop i₀ k w
      have hsum1 := list_count_take_drop i₁ k w
      have hlen := list_count_add_le_length hne w
      exact ⟨by omega, by omega, by omega⟩
    · simp only [ncMul] at hR
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR
      have h1 : adIter (varX N ℓ i₀) j (varX N ℓ i₁) (w.take k) ≠ 0 := left_ne_zero_of_mul hk
      have h2 : varX N ℓ i₀ (w.drop k) ≠ 0 := right_ne_zero_of_mul hk
      obtain ⟨hnil2, hall2⟩ := varX_support i₀ h2
      have hc0_2 : 1 ≤ (w.drop k).count i₀ := by
        have hrep : w.drop k = List.replicate (w.drop k).length i₀ :=
          List.eq_replicate_iff.mpr ⟨rfl, hall2⟩
        rw [hrep, List.count_replicate_self]
        exact List.length_pos_of_ne_nil hnil2
      obtain ⟨hc1_1, hc0_1, _⟩ := adIter_count hne j (w.take k) h1
      have hsum0 := list_count_take_drop i₀ k w
      have hsum1 := list_count_take_drop i₁ k w
      have hlen := list_count_add_le_length hne w
      exact ⟨by omega, by omega, by omega⟩

private lemma norm_ncMul_pow_le {f g : NCSeries N ℚ_[ℓ]} {A : ℕ}
    (hf : ∀ u, ‖f u‖ ≤ (ℓ : ℝ) ^ (A * u.length))
    (hg : ∀ v, ‖g v‖ ≤ (ℓ : ℝ) ^ (A * v.length)) (w : List (Fin N)) :
    ‖ncMul f g w‖ ≤ (ℓ : ℝ) ^ (A * w.length) := by
  refine norm_finset_sum_le _ _ (by positivity) fun i _ => ?_
  rw [norm_mul]
  calc ‖f (w.take i)‖ * ‖g (w.drop i)‖
      ≤ (ℓ : ℝ) ^ (A * (w.take i).length) * (ℓ : ℝ) ^ (A * (w.drop i).length) :=
        mul_le_mul (hf _) (hg _) (norm_nonneg _) (by positivity)
    _ = (ℓ : ℝ) ^ (A * ((w.take i).length + (w.drop i).length)) := by rw [← pow_add, ← mul_add]
    _ = (ℓ : ℝ) ^ (A * w.length) := by rw [← List.length_append, List.take_append_drop]

private lemma adIter_norm_le (i₀ i₁ : Fin N) (j : ℕ) (w : List (Fin N)) :
    ‖adIter (varX N ℓ i₀) j (varX N ℓ i₁) w‖ ≤ (ℓ : ℝ) ^ w.length := by
  induction j generalizing w with
  | zero => exact varX_norm_le i₁ w
  | succ j ih =>
    simp only [adIter, ncBracket, Pi.sub_apply, sub_eq_add_neg]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · simpa [one_mul] using norm_ncMul_pow_le (A := 1)
        (fun u => by simpa using varX_norm_le i₀ u) (fun v => by simpa using ih v) w
    · rw [norm_neg]
      simpa [one_mul] using norm_ncMul_pow_le (A := 1)
        (fun u => by simpa using ih u) (fun v => by simpa using varX_norm_le i₀ v) w

private lemma adIter_eval_rep {i₀ i₁ : Fin N} (hne : i₀ ≠ i₁) :
    ∀ j : ℕ, adIter (varX N ℓ i₀) j (varX N ℓ i₁) (List.replicate j i₀ ++ [i₁]) = 1
  | 0 => by simpa [adIter] using varX_singleton (N := N) (ℓ := ℓ) i₁
  | j + 1 => by
    set w := List.replicate (j + 1) i₀ ++ [i₁]
    have hlen : w.length = j + 2 := by simp [w]
    simp only [adIter, ncBracket, Pi.sub_apply]
    -- Second term: (adIter j * varX i₀) w = 0 because every non-empty suffix of w contains i₁!
    have hR : ncMul (adIter (varX N ℓ i₀) j (varX N ℓ i₁)) (varX N ℓ i₀) w = 0 := by
      simp only [ncMul]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkle : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkw : k = w.length
      · subst hkw
        have hdrop : w.drop w.length = [] := List.drop_length
        rw [hdrop, varX_apply]; simp
      · have hmem : i₁ ∈ w.drop k := by
          have hlt : k ≤ j + 1 := by omega
          have heq : w.drop k = List.replicate (j + 1 - k) i₀ ++ [i₁] := by
            simp only [w, List.drop_append, List.length_replicate, List.drop_replicate]
            have : k - (j + 1) = 0 := by omega
            simp [this]
          rw [heq]; simp
        have h0 : varX N ℓ i₀ (w.drop k) = 0 := by
          by_contra hne0
          exact hne ((varX_support i₀ hne0).2 i₁ hmem).symm
        rw [h0, mul_zero]
    -- First term: (varX i₀ * adIter j) w = 1 (only k = 1 survives!)
    have hL : ncMul (varX N ℓ i₀) (adIter (varX N ℓ i₀) j (varX N ℓ i₁)) w = 1 := by
      simp only [ncMul]
      rw [Finset.sum_eq_single 1]
      · have ht1 : w.take 1 = [i₀] := by simp [w, List.replicate_succ]
        have hd1 : w.drop 1 = List.replicate j i₀ ++ [i₁] := by simp [w, List.replicate_succ]
        rw [ht1, hd1, varX_singleton, adIter_eval_rep hne j, one_mul]
      · intro k hk hk1
        have hkle : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hk0 : k = 0
        · subst hk0; simp [varX_apply]
        · have hge2 : 2 ≤ k := by omega
          have hdrop_lt : (w.drop k).length < j + 1 := by
            rw [List.length_drop, hlen]; omega
          have h0 : adIter (varX N ℓ i₀) j (varX N ℓ i₁) (w.drop k) = 0 := by
            by_contra hne0
            have := (adIter_count hne j (w.drop k) hne0).2.2
            omega
          rw [h0, mul_zero]
      · intro h; simp only [Finset.mem_range, hlen] at h; omega
    rw [hL, hR, sub_zero]

-- Q1: interior (Set.range ι) = ∅ and ¬ IsOpen (Set.range ι)
private lemma interior_range_iota_empty (hN : 2 ≤ N)
    (ι : ProLCompletion (FreeGroup (Fin N)) ℓ → ↥(ProUnip N ℓ))
    (hι : ∀ x, (ι x).1 = iotaRaw N ℓ x) :
    interior (Set.range ι) = ∅ := by
  ext g
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hg
  have hg_mem : g ∈ Set.range ι := interior_subset hg
  rcases hg_mem with ⟨x0, rfl⟩
  rw [mem_interior] at hg
  rcases hg with ⟨U, hU_sub, hU_open, hxU⟩
  rw [isOpen_induced_iff] at hU_open
  rcases hU_open with ⟨V, hV_open, rfl⟩
  rw [isOpen_pi_iff] at hV_open
  rcases hV_open (ι x0).1 hxU with ⟨S, W, hW, hSW⟩
  set M := S.sup List.length
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  let u : NCSeries N ℚ_[ℓ] := ((ℓ : ℚ_[ℓ])⁻¹) • adIter (varX N ℓ i₀) M (varX N ℓ i₁)
  have hu_prim : IsPrimitive u := isPrimitive_smul _ (adIter_isPrimitive i₀ i₁ M)
  have hexp_gl : IsGroupLike (ncExp u) := isGroupLike_ncExp hu_prim
  let h : NCSeries N ℚ_[ℓ] := ncMul (ι x0).1 (ncExp u)
  have hh_gl : IsGroupLike h := isGroupLike_ncMul (ι x0).2 hexp_gl
  -- Show u vanishes on all words of length ≤ M, so ncExp u agrees with ncOne on length ≤ M!
  have hu_zero : ∀ w : List (Fin N), w.length ≤ M → u w = 0 := by
    intro w hw
    simp only [u, Pi.smul_apply, smul_eq_mul]
    have h0 : adIter (varX N ℓ i₀) M (varX N ℓ i₁) w = 0 := by
      by_contra hne0
      have := (adIter_count hne M w hne0).2.2
      omega
    rw [h0, mul_zero]
  have hexp_agree : ∀ w : List (Fin N), w.length ≤ M → ncExp u w = ncOne N ℚ_[ℓ] w := by
    intro w hw
    simp only [ncExp]
    rw [Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, ncPow]
    have htail : ∀ k, ncPow u (k + 1) w = 0 := by
      intro k
      have hpow0 : ∀ v : List (Fin N), v.length ≤ M → ncPow u (k + 1) v = 0 := by
        intro v hv
        simp only [ncPow, ncMul]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hu_zero (v.take j) (by rw [List.length_take]; omega), zero_mul]
      exact hpow0 w hw
    rw [Finset.sum_eq_zero (fun k _ => by
      change (((k + 1).factorial : ℚ_[ℓ])⁻¹) * ncPow u (k + 1) w = 0
      rw [htail k, mul_zero]), zero_add]
  have hh_agree : ∀ w : List (Fin N), w.length ≤ M → h w = (ι x0).1 w := by
    intro w hw
    calc h w = ncMul (ι x0).1 (ncOne N ℚ_[ℓ]) w :=
          ncMul_congr_le (fun _ _ => rfl) hexp_agree hw
      _ = (ι x0).1 w := by rw [ncMul_ncOne]
  have hh_in_U : (⟨h, hh_gl⟩ : ↥(ProUnip N ℓ)) ∈ Subtype.val ⁻¹' V := by
    apply hSW
    intro w hwS
    have hwM : w.length ≤ M := Finset.le_sup (f := List.length) hwS
    change h w ∈ W w
    rw [hh_agree w hwM]
    exact (hW w hwS).2
  rcases hU_sub hh_in_U with ⟨x1, hx1⟩
  have hh_norm : ∀ w, ‖h w‖ ≤ 1 := by
    intro w
    have heq : h = iotaRaw N ℓ x1 := by
      have := congrArg Subtype.val hx1
      rw [hι x1] at this
      exact this.symm
    rw [heq]; exact iotaRaw_norm_le_one x1 w
  -- Now evaluate h at w₀ = replicate M i₀ ++ [i₁] (length M + 1)!
  set w₀ := List.replicate M i₀ ++ [i₁]
  have hw₀_len : w₀.length = M + 1 := by simp [w₀]
  have hexp_w₀ : ncExp u w₀ = (ℓ : ℚ_[ℓ])⁻¹ := by
    simp only [ncExp, hw₀_len]
    rw [Finset.sum_range_succ' _ (M + 1), Finset.sum_range_succ' _ M]
    simp only [zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      ncPow, ncMul_ncOne, ncOne_ne_nil (show w₀ ≠ [] by intro h0; simp [w₀] at h0), add_zero]
    have htail : ∀ k, ncPow u (k + 2) w₀ = 0 := by
      intro k
      -- Every word in support of u has length ≥ M + 1, so u^(k+2) has length ≥ 2*(M+1) > M + 1!
      have hmul_zero : ∀ f : NCSeries N ℚ_[ℓ], (∀ v, v.length ≤ M → f v = 0) →
          ncMul u f w₀ = 0 := by
        intro f hf
        simp only [ncMul]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjle : j ≤ M + 1 := by have := Finset.mem_range.mp hj; omega
        by_cases hjm : j ≤ M
        · rw [hu_zero (w₀.take j) (by rw [List.length_take]; omega), zero_mul]
        · have hj1 : j = M + 1 := by omega
          subst hj1
          rw [hf (w₀.drop (M + 1)) (by rw [List.length_drop, hw₀_len]; omega), mul_zero]
      exact hmul_zero (ncPow u (k + 1)) fun v hv => by
        simp only [ncPow, ncMul]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hu_zero (v.take j) (by rw [List.length_take]; omega), zero_mul]
    rw [Finset.sum_eq_zero (fun k _ => by
      have : ncMul u (ncMul u (ncPow u k)) w₀ = ncPow u (k + 2) w₀ := rfl
      rw [this, htail k, mul_zero]), zero_add]
    simp only [u, Pi.smul_apply, smul_eq_mul]
    dsimp only [w₀]
    rw [adIter_eval_rep hne M, mul_one]
  have hh_w₀ : h w₀ = (ι x0).1 w₀ + (ℓ : ℚ_[ℓ])⁻¹ := by
    simp only [h, ncMul, hw₀_len]
    rw [Finset.sum_range_succ _ (M + 1), Finset.sum_range_succ' _ M]
    have h0 : w₀.take 0 = [] := rfl
    have hd0 : w₀.drop 0 = w₀ := rfl
    have htM : w₀.take (M + 1) = w₀ := by rw [← hw₀_len, List.take_length]
    have hdM : w₀.drop (M + 1) = [] := by rw [← hw₀_len, List.drop_length]
    rw [h0, hd0, htM, hdM, (ι x0).2.1, one_mul, ncExp_nil, mul_one, hexp_w₀]
    have hmid :
        ∑ k ∈ Finset.range M, (ι x0).1 (w₀.take (k + 1)) * ncExp u (w₀.drop (k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkM : k < M := Finset.mem_range.mp hk
      have hlen_d : (w₀.drop (k + 1)).length ≤ M := by rw [List.length_drop, hw₀_len]; omega
      have hne_d : w₀.drop (k + 1) ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [List.length_drop, hw₀_len, List.length_nil] at this; omega
      rw [hexp_agree _ hlen_d, ncOne_ne_nil hne_d, mul_zero]
    rw [hmid, zero_add, add_comm]
  have hnorm_inv : ‖((ℓ : ℚ_[ℓ])⁻¹)‖ = (ℓ : ℝ) := by
    rw [norm_inv, Padic.norm_p, inv_inv]
  have hnorm_g : ‖(ι x0).1 w₀‖ ≤ 1 := by rw [hι x0]; exact iotaRaw_norm_le_one x0 w₀
  have hlt : ‖(ι x0).1 w₀‖ < ‖((ℓ : ℚ_[ℓ])⁻¹)‖ := by
    rw [hnorm_inv]
    have h1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
    exact lt_of_le_of_lt hnorm_g h1
  have hnorm_h : ‖h w₀‖ = (ℓ : ℝ) := by
    rw [hh_w₀, add_comm, norm_add_eq_left_of_lt hlt, hnorm_inv]
  have h1 : (ℓ : ℝ) ≤ 1 := by rw [← hnorm_h]; exact hh_norm w₀
  have h2 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
  linarith

end UltrametricAndQ1

/-! ### Section 6: `HasQuadGrowth`, `witnessL`, and Q2 + Q3 (algebraic) -/

section QuadGrowthAndQ2Q3

variable {N ℓ : ℕ} [Fact (Nat.Prime ℓ)]

private def HasQuadGrowth (f : NCSeries N ℚ_[ℓ]) : Prop :=
  ∃ C B : ℕ, ∀ w : List (Fin N), ‖f w‖ ≤ (ℓ : ℝ) ^ (C + B * w.length ^ 2)

private lemma padic_exists_norm_le_pow (c : ℚ_[ℓ]) : ∃ K : ℕ, ‖c‖ ≤ (ℓ : ℝ) ^ K := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  · rw [Padic.norm_eq_zpow_neg_valuation hc]
    refine ⟨(-c.valuation).toNat, ?_⟩
    rw [← zpow_natCast]
    have hbase : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt.le
    exact zpow_le_zpow_right₀ hbase (Int.self_le_toNat _)

private lemma hasQuadGrowth_zero : HasQuadGrowth (N := N) (ℓ := ℓ) 0 :=
  ⟨0, 0, fun _ => by simp⟩

private lemma hasQuadGrowth_ncOne : HasQuadGrowth (N := N) (ℓ := ℓ) (ncOne N ℚ_[ℓ]) :=
  ⟨0, 0, fun w => by simp [ncOne]; split_ifs <;> simp⟩

private lemma hasQuadGrowth_add {f g : NCSeries N ℚ_[ℓ]}
    (hf : HasQuadGrowth f) (hg : HasQuadGrowth g) : HasQuadGrowth (f + g) := by
  rcases hf with ⟨C₁, B₁, h1⟩
  rcases hg with ⟨C₂, B₂, h2⟩
  refine ⟨max C₁ C₂, max B₁ B₂, fun w => ?_⟩
  have hbase : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt.le
  refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
  · exact le_trans (h1 w) (pow_le_pow_right₀ hbase (by
      exact Nat.add_le_add (le_max_left _ _) (Nat.mul_le_mul_right _ (le_max_left _ _))))
  · exact le_trans (h2 w) (pow_le_pow_right₀ hbase (by
      exact Nat.add_le_add (le_max_right _ _) (Nat.mul_le_mul_right _ (le_max_right _ _))))

private lemma hasQuadGrowth_smul (c : ℚ_[ℓ]) {f : NCSeries N ℚ_[ℓ]} (hf : HasQuadGrowth f) :
    HasQuadGrowth (c • f) := by
  rcases padic_exists_norm_le_pow (ℓ := ℓ) c with ⟨K, hK⟩
  rcases hf with ⟨C, B, h⟩
  refine ⟨K + C, B, fun w => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
  calc ‖c‖ * ‖f w‖ ≤ (ℓ : ℝ) ^ K * (ℓ : ℝ) ^ (C + B * w.length ^ 2) :=
        mul_le_mul hK (h w) (norm_nonneg _) (by positivity)
    _ = (ℓ : ℝ) ^ (K + C + B * w.length ^ 2) := by rw [← pow_add, add_assoc]

private lemma hasQuadGrowth_ncMul {f g : NCSeries N ℚ_[ℓ]}
    (hf : HasQuadGrowth f) (hg : HasQuadGrowth g) : HasQuadGrowth (ncMul f g) := by
  rcases hf with ⟨C₁, B₁, h1⟩
  rcases hg with ⟨C₂, B₂, h2⟩
  have hbase : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt.le
  refine ⟨C₁ + C₂, max B₁ B₂, fun w => ?_⟩
  refine norm_finset_sum_le _ _ (by positivity) fun i _ => ?_
  rw [norm_mul]
  calc ‖f (w.take i)‖ * ‖g (w.drop i)‖
      ≤ (ℓ : ℝ) ^ (C₁ + B₁ * (w.take i).length ^ 2) *
        (ℓ : ℝ) ^ (C₂ + B₂ * (w.drop i).length ^ 2) :=
        mul_le_mul (h1 _) (h2 _) (norm_nonneg _) (by positivity)
    _ = (ℓ : ℝ) ^ (C₁ + B₁ * (w.take i).length ^ 2 + (C₂ + B₂ * (w.drop i).length ^ 2)) :=
        (pow_add _ _ _).symm
    _ ≤ (ℓ : ℝ) ^ (C₁ + C₂ + max B₁ B₂ * w.length ^ 2) := by
        refine pow_le_pow_right₀ hbase ?_
        have hlen : (w.take i).length + (w.drop i).length = w.length := by
          rw [← List.length_append, List.take_append_drop]
        have hsq : (w.take i).length ^ 2 + (w.drop i).length ^ 2 ≤ w.length ^ 2 := by
          rw [← hlen]; nlinarith
        have hB1 : B₁ * (w.take i).length ^ 2 ≤ max B₁ B₂ * (w.take i).length ^ 2 :=
          Nat.mul_le_mul_right _ (le_max_left _ _)
        have hB2 : B₂ * (w.drop i).length ^ 2 ≤ max B₁ B₂ * (w.drop i).length ^ 2 :=
          Nat.mul_le_mul_right _ (le_max_right _ _)
        have hsum : max B₁ B₂ * (w.take i).length ^ 2 + max B₁ B₂ * (w.drop i).length ^ 2 ≤
            max B₁ B₂ * w.length ^ 2 := by
          rw [← mul_add]; exact Nat.mul_le_mul_left _ hsq
        omega

private lemma norm_ncPow_quad_le {a : NCSeries N ℚ_[ℓ]} {B : ℕ}
    (ha : ∀ w, ‖a w‖ ≤ (ℓ : ℝ) ^ (B * w.length ^ 2)) (m : ℕ) (w : List (Fin N)) :
    ‖ncPow a m w‖ ≤ (ℓ : ℝ) ^ (B * w.length ^ 2) := by
  have hbase : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt.le
  induction m generalizing w with
  | zero =>
    simp only [ncPow, ncOne]
    split_ifs
    · rw [norm_one]; exact one_le_pow₀ hbase
    · rw [norm_zero]; positivity
  | succ m ih =>
    simp only [ncPow, ncMul]
    refine norm_finset_sum_le _ _ (by positivity) fun i _ => ?_
    rw [norm_mul]
    calc ‖a (w.take i)‖ * ‖ncPow a m (w.drop i)‖
        ≤ (ℓ : ℝ) ^ (B * (w.take i).length ^ 2) * (ℓ : ℝ) ^ (B * (w.drop i).length ^ 2) :=
          mul_le_mul (ha _) (ih _) (norm_nonneg _) (by positivity)
      _ = (ℓ : ℝ) ^ (B * ((w.take i).length ^ 2 + (w.drop i).length ^ 2)) := by
          rw [← pow_add, ← mul_add]
      _ ≤ (ℓ : ℝ) ^ (B * w.length ^ 2) := by
          refine pow_le_pow_right₀ hbase (Nat.mul_le_mul_left B ?_)
          have hlen : (w.take i).length + (w.drop i).length = w.length := by
            rw [← List.length_append, List.take_append_drop]
          rw [← hlen]; nlinarith

private lemma hasQuadGrowth_ncInv {f : NCSeries N ℚ_[ℓ]} (hf1 : f [] = 1)
    (hf : HasQuadGrowth f) : HasQuadGrowth (ncInv f) := by
  rcases hf with ⟨C, B, h⟩
  have hbase : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt.le
  have ha : ∀ w, ‖(f - ncOne N ℚ_[ℓ]) w‖ ≤ (ℓ : ℝ) ^ ((C + B) * w.length ^ 2) := by
    intro w
    by_cases hw : w = []
    · subst hw; simp [hf1, ncOne]
    · simp only [Pi.sub_apply, ncOne_ne_nil hw, sub_zero]
      have hpos : 1 ≤ w.length ^ 2 := by
        have := List.length_pos_of_ne_nil hw; nlinarith
      refine le_trans (h w) (pow_le_pow_right₀ hbase ?_)
      have hC : C ≤ C * w.length ^ 2 := Nat.le_mul_of_pos_right C hpos
      rw [add_mul]; omega
  refine ⟨0, C + B, fun w => ?_⟩
  rw [zero_add]
  refine norm_finset_sum_le _ _ (by positivity) fun m _ => ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact norm_ncPow_quad_le ha m w

private lemma norm_ncLog_of_le_one {g : NCSeries N ℚ_[ℓ]} (hg1 : g [] = 1)
    (hg : ∀ w, ‖g w‖ ≤ 1) (w : List (Fin N)) :
    ‖ncLog g w‖ ≤ (ℓ : ℝ) ^ w.length := by
  have hbase : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt.le
  have ha : ∀ u, ‖(g - ncOne N ℚ_[ℓ]) u‖ ≤ (ℓ : ℝ) ^ (0 * u.length ^ 2) := by
    intro u
    by_cases hu : u = []
    · subst hu; simp [hg1, ncOne]
    · simp only [Pi.sub_apply, ncOne_ne_nil hu, sub_zero, zero_mul, pow_zero]
      exact hg u
  refine norm_finset_sum_le _ _ (by positivity) fun m hm => ?_
  have hmem := Finset.mem_Icc.mp hm
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hpow : ‖ncPow (g - ncOne N ℚ_[ℓ]) m w‖ ≤ 1 := by
    simpa using norm_ncPow_quad_le ha m w
  calc ‖(m : ℚ_[ℓ])⁻¹‖ * ‖ncPow (g - ncOne N ℚ_[ℓ]) m w‖
      ≤ (ℓ : ℝ) ^ m * 1 :=
        mul_le_mul (padic_norm_nat_inv_le m hmem.1) hpow (norm_nonneg _) (by positivity)
    _ = (ℓ : ℝ) ^ m := mul_one _
    _ ≤ (ℓ : ℝ) ^ w.length := pow_le_pow_right₀ hbase hmem.2

private lemma hasQuadGrowth_ncLog_of_le_one {g : NCSeries N ℚ_[ℓ]} (hg1 : g [] = 1)
    (hg : ∀ w, ‖g w‖ ≤ 1) : HasQuadGrowth (ncLog g) := by
  have hbase : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt.le
  refine ⟨0, 1, fun w => ?_⟩
  rw [zero_add, one_mul]
  exact le_trans (norm_ncLog_of_le_one hg1 hg w)
    (pow_le_pow_right₀ hbase (by nlinarith))

private lemma hasQuadGrowth_ncExp_smul_ncLog {g : NCSeries N ℚ_[ℓ]} (hg1 : g [] = 1)
    (hg : ∀ w, ‖g w‖ ≤ 1) (c : ℚ_[ℓ]) :
    HasQuadGrowth (ncExp (c • ncLog g)) := by
  rcases padic_exists_norm_le_pow (ℓ := ℓ) c with ⟨K, hK⟩
  have hbase : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt.le
  have hL : ∀ w, ‖(c • ncLog g) w‖ ≤ (ℓ : ℝ) ^ ((K + 1) * w.length ^ 2) := by
    intro w
    by_cases hw : w = []
    · subst hw; simp [ncLog_nil]
    · simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      have hpos : 1 ≤ w.length := List.length_pos_of_ne_nil hw
      calc ‖c‖ * ‖ncLog g w‖ ≤ (ℓ : ℝ) ^ K * (ℓ : ℝ) ^ w.length :=
            mul_le_mul hK (norm_ncLog_of_le_one hg1 hg w) (norm_nonneg _) (by positivity)
        _ = (ℓ : ℝ) ^ (K + w.length) := (pow_add _ _ _).symm
        _ ≤ (ℓ : ℝ) ^ ((K + 1) * w.length ^ 2) := by
            refine pow_le_pow_right₀ hbase ?_
            have hsq : 1 ≤ w.length ^ 2 := by nlinarith
            have hK1 : K ≤ K * w.length ^ 2 := Nat.le_mul_of_pos_right K hsq
            have hw1 : w.length ≤ w.length ^ 2 := by nlinarith
            rw [add_mul, one_mul]; omega
  refine ⟨0, K + 2, fun w => ?_⟩
  rw [zero_add]
  refine norm_finset_sum_le _ _ (by positivity) fun m hm => ?_
  have hmw : m ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [norm_mul]
  calc ‖(m.factorial : ℚ_[ℓ])⁻¹‖ * ‖ncPow (c • ncLog g) m w‖
      ≤ (ℓ : ℝ) ^ (m ^ 2) * (ℓ : ℝ) ^ ((K + 1) * w.length ^ 2) :=
        mul_le_mul (padic_norm_factorial_inv_le m) (norm_ncPow_quad_le hL m w)
          (norm_nonneg _) (by positivity)
    _ = (ℓ : ℝ) ^ (m ^ 2 + (K + 1) * w.length ^ 2) := (pow_add _ _ _).symm
    _ ≤ (ℓ : ℝ) ^ ((K + 2) * w.length ^ 2) := pow_le_pow_right₀ hbase (by nlinarith)

private lemma ncGroupClosure_hasQuadGrowth {S : Set (NCSeries N ℚ_[ℓ])}
    (hS : ∀ f ∈ S, f [] = 1 ∧ HasQuadGrowth f) {f : NCSeries N ℚ_[ℓ]}
    (hf : NcGroupClosure S f) : f [] = 1 ∧ HasQuadGrowth f := by
  induction hf with
  | mem h => exact hS _ h
  | one => exact ⟨rfl, hasQuadGrowth_ncOne⟩
  | mul _ _ ih1 ih2 =>
    exact ⟨by rw [ncMul_nil, ih1.1, ih2.1, mul_one], hasQuadGrowth_ncMul ih1.2 ih2.2⟩
  | inv _ ih => exact ⟨ncInv_nil _, hasQuadGrowth_ncInv ih.1 ih.2⟩

private lemma ncAlgClosure_hasQuadGrowth {S : Set (NCSeries N ℚ_[ℓ])}
    (hS : ∀ f ∈ S, HasQuadGrowth f) {f : NCSeries N ℚ_[ℓ]}
    (hf : NcAlgClosure S f) : HasQuadGrowth f := by
  induction hf with
  | mem h => exact hS _ h
  | zero => exact hasQuadGrowth_zero
  | one => exact hasQuadGrowth_ncOne
  | add _ _ ih1 ih2 => exact hasQuadGrowth_add ih1 ih2
  | smul c _ ih => exact hasQuadGrowth_smul c ih
  | mul _ _ ih1 ih2 => exact hasQuadGrowth_ncMul ih1 ih2

-- Explicit witness Lie series L** = ∑_{j ≥ 1} ℓ^(-j^3) • adIter X₀ j X₁
private noncomputable def witnessL (i₀ i₁ : Fin N) : NCSeries N ℚ_[ℓ] :=
  fun w =>
    ∑ j ∈ Finset.Icc 1 w.length,
      ((ℓ : ℚ_[ℓ]) ^ (-(j ^ 3 : ℤ))) * adIter (varX N ℓ i₀) j (varX N ℓ i₁) w

private lemma witnessL_mem_completedFreeLie {i₀ i₁ : Fin N} (hne : i₀ ≠ i₁) :
    witnessL (N := N) (ℓ := ℓ) i₀ i₁ ∈ CompletedFreeLie N ℓ := by
  let partSum : ℕ → NCSeries N ℚ_[ℓ] := fun M =>
    ∑ j ∈ Finset.Icc 1 M,
      ((ℓ : ℚ_[ℓ]) ^ (-(j ^ 3 : ℤ))) • adIter (varX N ℓ i₀) j (varX N ℓ i₁)
  have hpart_mem : ∀ M, FreeLiePoly N ℓ (partSum M) := by
    intro M
    induction M with
    | zero => simpa [partSum] using FreeLiePoly.zero
    | succ M ih =>
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
      dsimp only [partSum]
      rw [hIcc, Finset.sum_insert hnot]
      exact FreeLiePoly.add (FreeLiePoly.smul _ (adIter_freeLiePoly i₀ i₁ (M + 1))) ih
  have htend : Filter.Tendsto partSum Filter.atTop (nhds (witnessL i₀ i₁)) := by
    rw [tendsto_pi_nhds]
    intro w
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨w.length, fun M hM => ?_⟩
    simp only [partSum, witnessL, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hM) fun j hj hnot => ?_
    have hgt : w.length < j := by
      have h1 := (Finset.mem_Icc.mp hj).1
      simp only [Finset.mem_Icc, not_and, not_le] at hnot
      exact hnot h1
    have h0 : adIter (varX N ℓ i₀) j (varX N ℓ i₁) w = 0 := by
      by_contra hne0
      have := (adIter_count hne j w hne0).2.2
      omega
    rw [h0, mul_zero]
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hpart_mem)

private lemma completedFreeLie_isPrimitive {L : NCSeries N ℚ_[ℓ]}
    (hL : L ∈ CompletedFreeLie N ℓ) : IsPrimitive L := by
  have hsub : {f : NCSeries N ℚ_[ℓ] | FreeLiePoly N ℓ f} ⊆ {f | IsPrimitive f} := by
    intro f hf
    induction hf with
    | gen i => exact isPrimitive_varX i
    | zero => exact isPrimitive_zero
    | add _ _ ih1 ih2 => exact isPrimitive_add ih1 ih2
    | smul c _ ih => exact isPrimitive_smul c ih
    | bracket _ _ ih1 ih2 => exact isPrimitive_ncBracket ih1 ih2
  exact closure_minimal hsub isClosed_isPrimitive hL

private lemma witnessL_norm_rep {i₀ i₁ : Fin N} (hne : i₀ ≠ i₁) {k : ℕ} (hk : 2 ≤ k) :
    ‖witnessL (N := N) (ℓ := ℓ) i₀ i₁ (List.replicate k i₀ ++ [i₁])‖ = (ℓ : ℝ) ^ (k ^ 3) := by
  set w := List.replicate k i₀ ++ [i₁]
  have hlen : w.length = k + 1 := by simp [w]
  have hsum :
      witnessL (N := N) (ℓ := ℓ) i₀ i₁ w =
      ((ℓ : ℚ_[ℓ]) ^ (-(k ^ 3 : ℤ))) +
      ∑ j ∈ Finset.Icc 1 (k - 1),
        ((ℓ : ℚ_[ℓ]) ^ (-(j ^ 3 : ℤ))) * adIter (varX N ℓ i₀) j (varX N ℓ i₁) w := by
    simp only [witnessL, hlen]
    have hsplit1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp; omega)]
    have hk1_zero : adIter (varX N ℓ i₀) (k + 1) (varX N ℓ i₁) w = 0 := by
      by_contra hne0
      have := (adIter_count hne (k + 1) w hne0).2.2
      omega
    rw [hk1_zero, mul_zero, zero_add, adIter_eval_rep hne k, mul_one]
  rw [hsum]
  have hlead : ‖((ℓ : ℚ_[ℓ]) ^ (-(k ^ 3 : ℤ)))‖ = (ℓ : ℝ) ^ (k ^ 3) := by
    rw [Padic.norm_p_zpow, neg_neg, ← Nat.cast_pow, zpow_natCast]
  have hrest :
      ‖∑ j ∈ Finset.Icc 1 (k - 1),
        ((ℓ : ℚ_[ℓ]) ^ (-(j ^ 3 : ℤ))) * adIter (varX N ℓ i₀) j (varX N ℓ i₁) w‖ ≤
      (ℓ : ℝ) ^ ((k - 1) ^ 3 + (k + 1)) := by
    have hbase : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt.le
    refine norm_finset_sum_le _ _ (by positivity) fun j hj => ?_
    have hj_le : j ≤ k - 1 := (Finset.mem_Icc.mp hj).2
    rw [norm_mul, Padic.norm_p_zpow, neg_neg, ← Nat.cast_pow, zpow_natCast]
    calc (ℓ : ℝ) ^ (j ^ 3) * ‖adIter (varX N ℓ i₀) j (varX N ℓ i₁) w‖
        ≤ (ℓ : ℝ) ^ ((k - 1) ^ 3) * (ℓ : ℝ) ^ w.length :=
          mul_le_mul (pow_le_pow_right₀ hbase (Nat.pow_le_pow_left hj_le 3))
            (adIter_norm_le i₀ i₁ j w) (norm_nonneg _) (by positivity)
      _ = (ℓ : ℝ) ^ ((k - 1) ^ 3 + (k + 1)) := by rw [← pow_add, hlen]
  have hexp_lt : (k - 1) ^ 3 + (k + 1) < k ^ 3 := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
    set t := k - 1
    have ht : 1 ≤ t := by omega
    rw [hk_eq]
    nlinarith
  have hlt :
      ‖∑ j ∈ Finset.Icc 1 (k - 1),
        ((ℓ : ℚ_[ℓ]) ^ (-(j ^ 3 : ℤ))) * adIter (varX N ℓ i₀) j (varX N ℓ i₁) w‖ <
      ‖((ℓ : ℚ_[ℓ]) ^ (-(k ^ 3 : ℤ)))‖ := by
    rw [hlead]
    have hbase : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
    exact lt_of_le_of_lt hrest (pow_lt_pow_right₀ hbase hexp_lt)
  rw [norm_add_eq_left_of_lt hlt, hlead]

private lemma witnessL_count_one {i₀ i₁ : Fin N} (hne : i₀ ≠ i₁) {w : List (Fin N)}
    (hw : witnessL (N := N) (ℓ := ℓ) i₀ i₁ w ≠ 0) : 1 ≤ w.count i₁ := by
  simp only [witnessL] at hw
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  exact (adIter_count hne j w (right_ne_zero_of_mul hj)).1

private lemma ncPow_witnessL_count_one {i₀ i₁ : Fin N} (hne : i₀ ≠ i₁) :
    ∀ (m : ℕ) (w : List (Fin N)),
      ncPow (witnessL (N := N) (ℓ := ℓ) i₀ i₁) m w ≠ 0 → m ≤ w.count i₁
  | 0, _, _ => Nat.zero_le _
  | m + 1, w, hw => by
    simp only [ncPow, ncMul] at hw
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have h1 := witnessL_count_one hne (left_ne_zero_of_mul hk)
    have h2 := ncPow_witnessL_count_one hne m (w.drop k) (right_ne_zero_of_mul hk)
    have hsum := list_count_take_drop i₁ k w
    omega

private lemma ncExp_witnessL_eval_rep {i₀ i₁ : Fin N} (hne : i₀ ≠ i₁) (k : ℕ) :
    ncExp (witnessL (N := N) (ℓ := ℓ) i₀ i₁) (List.replicate k i₀ ++ [i₁]) =
      witnessL (N := N) (ℓ := ℓ) i₀ i₁ (List.replicate k i₀ ++ [i₁]) := by
  set w := List.replicate k i₀ ++ [i₁]
  have hlen : w.length = k + 1 := by simp [w]
  have hcount : w.count i₁ = 1 := by
    simp [w, List.count_replicate, beq_iff_eq, hne]
  simp only [ncExp, hlen]
  rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ' _ k]
  simp only [zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
    ncPow, ncMul_ncOne, ncOne_ne_nil (show w ≠ [] by intro h0; simp [w] at h0), add_zero]
  rw [Finset.sum_eq_zero, zero_add]
  intro m _
  have h0 : ncPow (witnessL (N := N) (ℓ := ℓ) i₀ i₁) (m + 2) w = 0 := by
    by_contra hne0
    have := ncPow_witnessL_count_one hne (m + 2) w hne0
    omega
  change (((m + 2).factorial : ℚ_[ℓ])⁻¹) * ncPow (witnessL i₀ i₁) (m + 2) w = 0
  rw [h0, mul_zero]

private lemma not_hasQuadGrowth_witnessL {i₀ i₁ : Fin N} (hne : i₀ ≠ i₁) :
    ¬ HasQuadGrowth (witnessL (N := N) (ℓ := ℓ) i₀ i₁) := by
  rintro ⟨C, B, h⟩
  set k := C + 2 * B + 4
  have hk2 : 2 ≤ k := by omega
  have hnorm := witnessL_norm_rep (N := N) (ℓ := ℓ) hne hk2
  have hle := h (List.replicate k i₀ ++ [i₁])
  rw [hnorm] at hle
  have hlen : (List.replicate k i₀ ++ [i₁]).length = k + 1 := by simp
  rw [hlen] at hle
  have hbase : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
  have hexp : k ^ 3 ≤ C + B * (k + 1) ^ 2 := (pow_le_pow_iff_right₀ hbase).mp hle
  have hk4 : 4 ≤ k := by omega
  have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
  have h2 : B * (k + 1) ^ 2 ≤ B * (2 * k ^ 2) := Nat.mul_le_mul_left B h1
  have h3 : (2 * B) * k ^ 2 ≤ (k - 4) * k ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have h4 : k + (k - 4) * k ^ 2 < k ^ 3 := by
    have hk4 : k = (k - 4) + 4 := (Nat.sub_add_cancel (by omega : 4 ≤ k)).symm
    set t := k - 4
    rw [hk4]; nlinarith
  have h5 : C ≤ k := by omega
  nlinarith

private lemma not_hasQuadGrowth_ncExp_witnessL {i₀ i₁ : Fin N} (hne : i₀ ≠ i₁) :
    ¬ HasQuadGrowth (ncExp (witnessL (N := N) (ℓ := ℓ) i₀ i₁)) := by
  rintro ⟨C, B, h⟩
  set k := C + 2 * B + 4
  have hk2 : 2 ≤ k := by omega
  have hle := h (List.replicate k i₀ ++ [i₁])
  rw [ncExp_witnessL_eval_rep hne k, witnessL_norm_rep (N := N) (ℓ := ℓ) hne hk2] at hle
  have hlen : (List.replicate k i₀ ++ [i₁]).length = k + 1 := by simp
  rw [hlen] at hle
  have hbase : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
  have hexp : k ^ 3 ≤ C + B * (k + 1) ^ 2 := (pow_le_pow_iff_right₀ hbase).mp hle
  have hk4 : 4 ≤ k := by omega
  have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
  have h2 : B * (k + 1) ^ 2 ≤ B * (2 * k ^ 2) := Nat.mul_le_mul_left B h1
  have h3 : (2 * B) * k ^ 2 ≤ (k - 4) * k ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have h4 : k + (k - 4) * k ^ 2 < k ^ 3 := by
    have hk4 : k = (k - 4) + 4 := (Nat.sub_add_cancel (by omega : 4 ≤ k)).symm
    set t := k - 4
    rw [hk4]; nlinarith
  have h5 : C ≤ k := by omega
  nlinarith

end QuadGrowthAndQ2Q3

/-! ### Section 7: Q3 (topological density) and final theorem assembly -/

section TopologicalDensity

variable {N ℓ : ℕ} [Fact (Nat.Prime ℓ)]

-- Density of { a * ℓ^(-r) | a : ℤ, r : ℕ } in ℚ_[ℓ]
private lemma dense_z_inv_p (c : ℚ_[ℓ]) :
    c ∈ closure {q : ℚ_[ℓ] | ∃ (a : ℤ) (r : ℕ), q = (a : ℚ_[ℓ]) * (ℓ : ℚ_[ℓ]) ^ (-(r : ℤ))} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases padic_exists_norm_le_pow (ℓ := ℓ) c with ⟨r, hr⟩
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast prime_pos (ℓ := ℓ)
  have hz_norm : ‖(ℓ : ℚ_[ℓ]) ^ r * c‖ ≤ 1 := by
    rw [norm_mul, Padic.norm_p_pow]
    calc (ℓ : ℝ) ^ (-(r : ℤ)) * ‖c‖ ≤ (ℓ : ℝ) ^ (-(r : ℤ)) * (ℓ : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left hr (by positivity)
      _ = 1 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero r (ne_of_gt hℓ_pos))]
  let z : ℤ_[ℓ] := ⟨(ℓ : ℚ_[ℓ]) ^ r * c, hz_norm⟩
  have hbase : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
  have htend : Filter.Tendsto (fun m : ℕ => ((ℓ : ℝ)⁻¹) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbase)
  rcases (htend.eventually (gt_mem_nhds hε)).exists with ⟨d, hd⟩
  set m := r + d
  let a : ℕ := (PadicInt.toZModPow m z).val
  have hker : z - (a : ℤ_[ℓ]) ∈ RingHom.ker (PadicInt.toZModPow m) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
  rcases hker with ⟨q, hq⟩
  have hz_diff : ‖(z : ℚ_[ℓ]) - (a : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(m : ℤ)) := by
    have hcoe : (z : ℚ_[ℓ]) - (a : ℚ_[ℓ]) = ((ℓ : ℚ_[ℓ]) ^ m) * (q : ℚ_[ℓ]) := by
      have := congrArg (Subtype.val : ℤ_[ℓ] → ℚ_[ℓ]) hq
      simpa using this
    rw [hcoe, norm_mul, Padic.norm_p_pow]
    have hqn : ‖(q : ℚ_[ℓ])‖ ≤ 1 := PadicInt.norm_le_one q
    calc (ℓ : ℝ) ^ (-(m : ℤ)) * ‖(q : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(m : ℤ)) * 1 :=
          mul_le_mul_of_nonneg_left hqn (by positivity)
      _ = (ℓ : ℝ) ^ (-(m : ℤ)) := mul_one _
  refine ⟨((a : ℤ) : ℚ_[ℓ]) * (ℓ : ℚ_[ℓ]) ^ (-(r : ℤ)), ⟨(a : ℤ), r, rfl⟩, ?_⟩
  rw [dist_eq_norm, Int.cast_natCast]
  have hℓ0 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt prime_pos)
  have hdiff : c - (a : ℚ_[ℓ]) * (ℓ : ℚ_[ℓ]) ^ (-(r : ℤ)) =
      (ℓ : ℚ_[ℓ]) ^ (-(r : ℤ)) * ((z : ℚ_[ℓ]) - (a : ℚ_[ℓ])) := by
    change c - (a : ℚ_[ℓ]) * (ℓ : ℚ_[ℓ]) ^ (-(r : ℤ)) =
      (ℓ : ℚ_[ℓ]) ^ (-(r : ℤ)) * ((ℓ : ℚ_[ℓ]) ^ r * c - (a : ℚ_[ℓ]))
    rw [mul_sub, ← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero r hℓ0),
        one_mul, mul_comm ((ℓ : ℚ_[ℓ]) ^ r)⁻¹]
  rw [hdiff, norm_mul, Padic.norm_p_zpow, neg_neg, zpow_natCast]
  calc (ℓ : ℝ) ^ r * ‖(z : ℚ_[ℓ]) - (a : ℚ_[ℓ])‖
      ≤ (ℓ : ℝ) ^ r * (ℓ : ℝ) ^ (-(m : ℤ)) :=
        mul_le_mul_of_nonneg_left hz_diff (by positivity)
    _ = ((ℓ : ℝ)⁻¹) ^ d := by
        rw [zpow_neg, zpow_natCast, show m = r + d from rfl, pow_add, mul_inv,
            ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, inv_pow]
    _ < ε := hd

-- Uniform O(‖t‖^k) remainder bounds for ncExp (t • u) when ‖t‖ ≤ 1
private lemma ncExp_smul_sub_one_bound {u : NCSeries N ℚ_[ℓ]} (_hu : u [] = 0) (w : List (Fin N)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℚ_[ℓ], ‖t‖ ≤ 1 →
      ‖ncExp (t • u) w - ncOne N ℚ_[ℓ] w‖ ≤ ‖t‖ * C := by
  let C : ℝ := ∑ m ∈ Finset.Icc 1 w.length, ‖((m.factorial : ℚ_[ℓ])⁻¹) * ncPow u m w‖
  refine ⟨C, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun t ht => ?_⟩
  simp only [ncExp]
  rw [Finset.sum_range_succ']
  have hpow0 : ncPow (t • u) 0 w = ncOne N ℚ_[ℓ] w := rfl
  rw [hpow0]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, add_sub_cancel_right]
  have h1 :
      ∑ k ∈ Finset.range w.length, (((k + 1).factorial : ℚ_[ℓ])⁻¹) * ncPow (t • u) (k + 1) w =
      t * ∑ k ∈ Finset.range w.length,
        t ^ k * ((((k + 1).factorial : ℚ_[ℓ])⁻¹) * ncPow u (k + 1) w) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ncPow_smul, Pi.smul_apply, smul_eq_mul, pow_succ']
    ring
  rw [h1, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg t)
  refine le_trans (norm_sum_le _ _) ?_
  have hbij :
      ∑ k ∈ Finset.range w.length, ‖(((k + 1).factorial : ℚ_[ℓ])⁻¹) * ncPow u (k + 1) w‖ = C := by
    dsimp only [C]
    refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
    · intro a _ b _ h; dsimp only at h; omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      refine ⟨m - 1, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_range]; omega
    · intro _ _; rfl
  rw [← hbij]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, norm_pow]
  calc ‖t‖ ^ k * ‖(((k + 1).factorial : ℚ_[ℓ])⁻¹) * ncPow u (k + 1) w‖
      ≤ 1 * ‖(((k + 1).factorial : ℚ_[ℓ])⁻¹) * ncPow u (k + 1) w‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg t) ht) (norm_nonneg _)
    _ = ‖(((k + 1).factorial : ℚ_[ℓ])⁻¹) * ncPow u (k + 1) w‖ := one_mul _

private lemma ncExp_smul_sub_lin_bound {u : NCSeries N ℚ_[ℓ]} (hu : u [] = 0) (w : List (Fin N)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℚ_[ℓ], ‖t‖ ≤ 1 →
      ‖ncExp (t • u) w - ncOne N ℚ_[ℓ] w - t * u w‖ ≤ ‖t‖ ^ 2 * C := by
  by_cases hw : w.length < 2
  · refine ⟨0, le_rfl, fun t _ => ?_⟩
    simp only [mul_zero, norm_le_zero_iff]
    cases hlen : w.length with
    | zero =>
      have hnil : w = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil; simp [ncExp_nil, ncOne, hu]
    | succ k =>
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [ncExp, hlen, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
        ncPow, ncMul_ncOne, Pi.smul_apply, smul_eq_mul]
      ring
  · push Not at hw
    let C : ℝ := ∑ m ∈ Finset.Icc 2 w.length, ‖((m.factorial : ℚ_[ℓ])⁻¹) * ncPow u m w‖
    refine ⟨C, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun t ht => ?_⟩
    simp only [ncExp]
    have hsplit : w.length + 1 = (w.length - 1) + 2 := by omega
    rw [hsplit, Finset.sum_range_succ' _ ((w.length - 1) + 1),
        Finset.sum_range_succ' _ (w.length - 1)]
    have hpow0 : ncPow (t • u) 0 w = ncOne N ℚ_[ℓ] w := rfl
    have hpow1 : ncPow (t • u) 1 w = t * u w := by
      rw [ncPow_one, Pi.smul_apply, smul_eq_mul]
    have hcancel :
        (∑ k ∈ Finset.range (w.length - 1),
          (((k + 2).factorial : ℚ_[ℓ])⁻¹) * ncPow (t • u) (k + 2) w) +
          ((1 : ℕ).factorial : ℚ_[ℓ])⁻¹ * ncPow (t • u) 1 w +
          ((0 : ℕ).factorial : ℚ_[ℓ])⁻¹ * ncPow (t • u) 0 w -
          ncOne N ℚ_[ℓ] w - t * u w =
        t ^ 2 * ∑ k ∈ Finset.range (w.length - 1),
          t ^ k * ((((k + 2).factorial : ℚ_[ℓ])⁻¹) * ncPow u (k + 2) w) := by
      rw [hpow1, hpow0]
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
      have hsum_eq :
          ∑ k ∈ Finset.range (w.length - 1),
            (((k + 2).factorial : ℚ_[ℓ])⁻¹) * ncPow (t • u) (k + 2) w =
          t ^ 2 * ∑ k ∈ Finset.range (w.length - 1),
            t ^ k * ((((k + 2).factorial : ℚ_[ℓ])⁻¹) * ncPow u (k + 2) w) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ncPow_smul, Pi.smul_apply, smul_eq_mul, pow_add]
        ring
      rw [← hsum_eq]; ring
    change ‖(∑ k ∈ Finset.range (w.length - 1),
        (((k + 2).factorial : ℚ_[ℓ])⁻¹) * ncPow (t • u) (k + 2) w) +
        ((1 : ℕ).factorial : ℚ_[ℓ])⁻¹ * ncPow (t • u) 1 w +
        ((0 : ℕ).factorial : ℚ_[ℓ])⁻¹ * ncPow (t • u) 0 w -
        ncOne N ℚ_[ℓ] w - t * u w‖ ≤ ‖t‖ ^ 2 * C
    rw [hcancel, norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine le_trans (norm_sum_le _ _) ?_
    have hbij :
        ∑ k ∈ Finset.range (w.length - 1),
          ‖(((k + 2).factorial : ℚ_[ℓ])⁻¹) * ncPow u (k + 2) w‖ = C := by
      dsimp only [C]
      refine Finset.sum_nbij (fun k => k + 2) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
      · intro a _ b _ h; dsimp only at h; omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        refine ⟨m - 2, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_range]; omega
      · intro _ _; rfl
    rw [← hbij]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, norm_pow]
    calc ‖t‖ ^ k * ‖(((k + 2).factorial : ℚ_[ℓ])⁻¹) * ncPow u (k + 2) w‖
        ≤ 1 * ‖(((k + 2).factorial : ℚ_[ℓ])⁻¹) * ncPow u (k + 2) w‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg t) ht) (norm_nonneg _)
      _ = ‖(((k + 2).factorial : ℚ_[ℓ])⁻¹) * ncPow u (k + 2) w‖ := one_mul _

private lemma ncExp_smul_sub_quad_bound {u : NCSeries N ℚ_[ℓ]} (hu : u [] = 0) (w : List (Fin N)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℚ_[ℓ], ‖t‖ ≤ 1 →
      ‖ncExp (t • u) w - ncOne N ℚ_[ℓ] w - t * u w - (2 : ℚ_[ℓ])⁻¹ * t ^ 2 * ncPow u 2 w‖ ≤
        ‖t‖ ^ 3 * C := by
  by_cases hw : w.length < 3
  · refine ⟨0, le_rfl, fun t _ => ?_⟩
    simp only [mul_zero, norm_le_zero_iff]
    have h2f : ((2 : ℕ).factorial : ℚ_[ℓ]) = 2 := by norm_num
    cases hlen : w.length with
    | zero =>
      have hnil : w = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil; simp [ncExp_nil, ncOne, hu, ncPow_nil_of_zero hu]
    | succ k =>
      cases k with
      | zero =>
        have h0 : ncPow u 2 w = 0 := ncPow_zero_of_lt hu 2 w (by omega)
        rw [h0]
        simp only [ncExp, hlen, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
          ncPow, ncMul_ncOne, Pi.smul_apply, smul_eq_mul, mul_zero]
        ring
      | succ k' =>
        have hk0 : k' = 0 := by omega
        subst hk0
        simp only [ncExp, hlen, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add, Nat.factorial_zero, Nat.factorial_one, h2f, Nat.cast_one, inv_one, one_mul,
          ncPow_smul, Pi.smul_apply, smul_eq_mul, ncPow, ncMul_ncOne]
        ring
  · push Not at hw
    let C : ℝ := ∑ m ∈ Finset.Icc 3 w.length, ‖((m.factorial : ℚ_[ℓ])⁻¹) * ncPow u m w‖
    refine ⟨C, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun t ht => ?_⟩
    have h2f : ((2 : ℕ).factorial : ℚ_[ℓ]) = 2 := by norm_num
    simp only [ncExp]
    have hsplit : w.length + 1 = (w.length - 2) + 3 := by omega
    rw [hsplit, Finset.sum_range_succ' _ ((w.length - 2) + 2),
        Finset.sum_range_succ' _ ((w.length - 2) + 1),
        Finset.sum_range_succ' _ (w.length - 2)]
    have hpow2 : ncPow (t • u) 2 w = t ^ 2 * ncPow u 2 w := by
      rw [ncPow_smul, Pi.smul_apply, smul_eq_mul]
    have hpow1 : ncPow (t • u) 1 w = t * u w := by
      rw [ncPow_one, Pi.smul_apply, smul_eq_mul]
    have hpow0 : ncPow (t • u) 0 w = ncOne N ℚ_[ℓ] w := rfl
    have hcancel :
        (∑ k ∈ Finset.range (w.length - 2),
          (((k + 3).factorial : ℚ_[ℓ])⁻¹) * ncPow (t • u) (k + 3) w) +
          ((2 : ℕ).factorial : ℚ_[ℓ])⁻¹ * ncPow (t • u) 2 w +
          ((1 : ℕ).factorial : ℚ_[ℓ])⁻¹ * ncPow (t • u) 1 w +
          ((0 : ℕ).factorial : ℚ_[ℓ])⁻¹ * ncPow (t • u) 0 w -
          ncOne N ℚ_[ℓ] w - t * u w - (2 : ℚ_[ℓ])⁻¹ * t ^ 2 * ncPow u 2 w =
        t ^ 3 * ∑ k ∈ Finset.range (w.length - 2),
          t ^ k * ((((k + 3).factorial : ℚ_[ℓ])⁻¹) * ncPow u (k + 3) w) := by
      rw [hpow2, hpow1, hpow0, h2f]
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
      have hsum_eq :
          ∑ k ∈ Finset.range (w.length - 2),
            (((k + 3).factorial : ℚ_[ℓ])⁻¹) * ncPow (t • u) (k + 3) w =
          t ^ 3 * ∑ k ∈ Finset.range (w.length - 2),
            t ^ k * ((((k + 3).factorial : ℚ_[ℓ])⁻¹) * ncPow u (k + 3) w) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ncPow_smul, Pi.smul_apply, smul_eq_mul, pow_add]
        ring
      rw [← hsum_eq]; ring
    change ‖(∑ k ∈ Finset.range (w.length - 2),
        (((k + 3).factorial : ℚ_[ℓ])⁻¹) * ncPow (t • u) (k + 3) w) +
        ((2 : ℕ).factorial : ℚ_[ℓ])⁻¹ * ncPow (t • u) 2 w +
        ((1 : ℕ).factorial : ℚ_[ℓ])⁻¹ * ncPow (t • u) 1 w +
        ((0 : ℕ).factorial : ℚ_[ℓ])⁻¹ * ncPow (t • u) 0 w -
        ncOne N ℚ_[ℓ] w - t * u w - (2 : ℚ_[ℓ])⁻¹ * t ^ 2 * ncPow u 2 w‖ ≤ ‖t‖ ^ 3 * C
    rw [hcancel, norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (norm_sum_le _ _) ?_
    have hbij :
        ∑ k ∈ Finset.range (w.length - 2),
          ‖(((k + 3).factorial : ℚ_[ℓ])⁻¹) * ncPow u (k + 3) w‖ = C := by
      dsimp only [C]
      refine Finset.sum_nbij (fun k => k + 3) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
      · intro a _ b _ h; dsimp only at h; omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        refine ⟨m - 3, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_range]; omega
      · intro _ _; rfl
    rw [← hbij]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, norm_pow]
    calc ‖t‖ ^ k * ‖(((k + 3).factorial : ℚ_[ℓ])⁻¹) * ncPow u (k + 3) w‖
        ≤ 1 * ‖(((k + 3).factorial : ℚ_[ℓ])⁻¹) * ncPow u (k + 3) w‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg t) ht) (norm_nonneg _)
      _ = ‖(((k + 3).factorial : ℚ_[ℓ])⁻¹) * ncPow u (k + 3) w‖ := one_mul _

-- Generic bound: if ‖A(t) w‖ ≤ ‖t‖^p * C_w for ‖t‖ ≤ 1, then ‖ncPow (A(t)) m w‖ ≤ ‖t‖^(m*p) * C'_w
private lemma ncPow_uniform_bound (A : ℚ_[ℓ] → NCSeries N ℚ_[ℓ]) (p : ℕ)
    (hA : ∀ w : List (Fin N), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℚ_[ℓ], ‖t‖ ≤ 1 → ‖A t w‖ ≤ ‖t‖ ^ p * C) :
    ∀ (m : ℕ) (w : List (Fin N)),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℚ_[ℓ], ‖t‖ ≤ 1 → ‖ncPow (A t) m w‖ ≤ ‖t‖ ^ (m * p) * C := by
  intro m
  induction m with
  | zero =>
    intro w
    refine ⟨1, zero_le_one, fun t _ => ?_⟩
    simp only [zero_mul, pow_zero, one_mul, ncPow, ncOne]
    split_ifs <;> simp
  | succ m ih =>
    intro w
    choose C1 hC1_nn hC1 using fun i : Fin (w.length + 1) => hA (w.take i.1)
    choose C2 hC2_nn hC2 using fun i : Fin (w.length + 1) => ih (w.drop i.1)
    refine ⟨∑ i : Fin (w.length + 1), C1 i * C2 i,
      Finset.sum_nonneg fun i _ => mul_nonneg (hC1_nn i) (hC2_nn i), fun t ht => ?_⟩
    simp only [ncPow, ncMul]
    refine le_trans (norm_sum_le _ _) ?_
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
      (fun i => ‖A t (w.take i) * ncPow (A t) m (w.drop i)‖)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul]
    calc ‖A t (w.take i.1)‖ * ‖ncPow (A t) m (w.drop i.1)‖
        ≤ (‖t‖ ^ p * C1 i) * (‖t‖ ^ (m * p) * C2 i) :=
          mul_le_mul (hC1 i t ht) (hC2 i t ht) (norm_nonneg _)
            (mul_nonneg (by positivity) (hC1_nn i))
      _ = ‖t‖ ^ ((m + 1) * p) * (C1 i * C2 i) := by
          rw [Nat.succ_mul, pow_add]; ring

-- Sum limit: ℓ^(-k) • log(exp(ℓ^k • u) * exp(ℓ^k • v)) → u + v
private lemma tendsto_ncLog_mul_exp {u v : NCSeries N ℚ_[ℓ]} (hu : u [] = 0) (hv : v [] = 0) :
    Filter.Tendsto
      (fun k : ℕ =>
        ((ℓ : ℚ_[ℓ]) ^ (-(k : ℤ))) •
          ncLog (ncMul (ncExp (((ℓ : ℚ_[ℓ]) ^ k) • u)) (ncExp (((ℓ : ℚ_[ℓ]) ^ k) • v))))
      Filter.atTop (nhds (u + v)) := by
  rw [tendsto_pi_nhds]
  intro w
  let g : ℚ_[ℓ] → NCSeries N ℚ_[ℓ] := fun t =>
    ncMul (ncExp (t • u)) (ncExp (t • v)) - ncOne N ℚ_[ℓ]
  -- 1. Show ‖g t w' - t * (u + v) w'‖ ≤ ‖t‖^2 * C for every w' and ‖t‖ ≤ 1
  have hg_lin : ∀ w' : List (Fin N), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℚ_[ℓ], ‖t‖ ≤ 1 →
      ‖g t w' - t * (u + v) w'‖ ≤ ‖t‖ ^ 2 * C := by
    intro w'
    choose Cu1 hCu1_nn hCu1 using fun i : Fin (w'.length + 1) =>
      ncExp_smul_sub_one_bound hu (w'.take i.1)
    choose Cv1 hCv1_nn hCv1 using fun i : Fin (w'.length + 1) =>
      ncExp_smul_sub_one_bound hv (w'.drop i.1)
    obtain ⟨Cu2, hCu2_nn, hCu2⟩ := ncExp_smul_sub_lin_bound hu w'
    obtain ⟨Cv2, hCv2_nn, hCv2⟩ := ncExp_smul_sub_lin_bound hv w'
    refine ⟨Cu2 + Cv2 + ∑ i : Fin (w'.length + 1), Cu1 i * Cv1 i,
      add_nonneg (add_nonneg hCu2_nn hCv2_nn)
        (Finset.sum_nonneg fun i _ => mul_nonneg (hCu1_nn i) (hCv1_nn i)),
      fun t ht => ?_⟩
    -- Rewrite g t = (E_u - 1) + (E_v - 1) + (E_u - 1) * (E_v - 1)
    have hg_eq : g t = (ncExp (t • u) - ncOne N ℚ_[ℓ]) + (ncExp (t • v) - ncOne N ℚ_[ℓ]) +
        ncMul (ncExp (t • u) - ncOne N ℚ_[ℓ]) (ncExp (t • v) - ncOne N ℚ_[ℓ]) := by
      simp only [g, sub_ncMul, ncMul_sub, ncOne_ncMul, ncMul_ncOne]; abel
    have hdiff : g t w' - t * (u + v) w' =
        (ncExp (t • u) w' - ncOne N ℚ_[ℓ] w' - t * u w') +
        (ncExp (t • v) w' - ncOne N ℚ_[ℓ] w' - t * v w') +
        ncMul (ncExp (t • u) - ncOne N ℚ_[ℓ]) (ncExp (t • v) - ncOne N ℚ_[ℓ]) w' := by
      rw [hg_eq]; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [hdiff]
    refine le_trans (norm_add_le _ _) ?_
    refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
    have hmul_b :
        ‖ncMul (ncExp (t • u) - ncOne N ℚ_[ℓ]) (ncExp (t • v) - ncOne N ℚ_[ℓ]) w'‖ ≤
        ‖t‖ ^ 2 * ∑ i : Fin (w'.length + 1), Cu1 i * Cv1 i := by
      simp only [ncMul]
      refine le_trans (norm_sum_le _ _) ?_
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i =>
          ‖(ncExp (t • u) - ncOne N ℚ_[ℓ]) (w'.take i) *
           (ncExp (t • v) - ncOne N ℚ_[ℓ]) (w'.drop i)‖)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      calc ‖ncExp (t • u) (w'.take i.1) - ncOne N ℚ_[ℓ] (w'.take i.1)‖ *
           ‖ncExp (t • v) (w'.drop i.1) - ncOne N ℚ_[ℓ] (w'.drop i.1)‖
          ≤ (‖t‖ * Cu1 i) * (‖t‖ * Cv1 i) :=
            mul_le_mul (hCu1 i t ht) (hCv1 i t ht) (norm_nonneg _)
              (mul_nonneg (norm_nonneg t) (hCu1_nn i))
        _ = ‖t‖ ^ 2 * (Cu1 i * Cv1 i) := by ring
    linarith [hCu2 t ht, hCv2 t ht, hmul_b]
  -- 2. Deduce ‖g t w'‖ ≤ ‖t‖ * C' for every w' and ‖t‖ ≤ 1
  have hg_one : ∀ w' : List (Fin N), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℚ_[ℓ], ‖t‖ ≤ 1 →
      ‖g t w'‖ ≤ ‖t‖ ^ 1 * C := by
    intro w'
    obtain ⟨C, hC_nn, hC⟩ := hg_lin w'
    refine ⟨C + ‖(u + v) w'‖, add_nonneg hC_nn (norm_nonneg _), fun t ht => ?_⟩
    have heq : g t w' = (g t w' - t * (u + v) w') + t * (u + v) w' := by ring
    rw [heq, pow_one]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul]
    have hsq : ‖t‖ ^ 2 * C ≤ ‖t‖ * C := by
      have : ‖t‖ ^ 2 ≤ ‖t‖ := by nlinarith [norm_nonneg t]
      exact mul_le_mul_of_nonneg_right this hC_nn
    linarith [hC t ht, hsq]
  -- 3. Combine with ncPow_uniform_bound for m ≥ 2
  obtain ⟨C1, hC1_nn, hC1⟩ := hg_lin w
  choose Cm hCm_nn hCm using fun m : ℕ => ncPow_uniform_bound g 1 hg_one m w
  let B : ℝ := C1 + ∑ m ∈ Finset.Icc 2 w.length, ‖((m : ℚ_[ℓ])⁻¹)‖ * Cm m
  have hbound : ∀ t : ℚ_[ℓ], t ≠ 0 → ‖t‖ ≤ 1 →
      ‖t⁻¹ * ncLog (ncMul (ncExp (t • u)) (ncExp (t • v))) w - (u + v) w‖ ≤ ‖t‖ * B := by
    intro t ht0 ht1
    have hlog : ncLog (ncMul (ncExp (t • u)) (ncExp (t • v))) w =
        g t w + ∑ m ∈ Finset.Icc 2 w.length,
          (-1 : ℚ_[ℓ]) ^ (m - 1) * ((m : ℚ_[ℓ])⁻¹) * ncPow (g t) m w := by
      simp only [ncLog]
      by_cases hw0 : w.length = 0
      · have hnil : w = [] := List.eq_nil_of_length_eq_zero hw0
        subst hnil
        simp [g, ncMul_nil, ncExp_nil, ncOne]
      · have hsplit : Finset.Icc 1 w.length = insert 1 (Finset.Icc 2 w.length) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        simp [ncPow_one, g]
    have hdiff :
        t⁻¹ * ncLog (ncMul (ncExp (t • u)) (ncExp (t • v))) w - (u + v) w =
        t⁻¹ * (g t w - t * (u + v) w) +
        t⁻¹ * ∑ m ∈ Finset.Icc 2 w.length,
          (-1 : ℚ_[ℓ]) ^ (m - 1) * ((m : ℚ_[ℓ])⁻¹) * ncPow (g t) m w := by
      rw [hlog]; field_simp [ht0]; ring
    rw [hdiff]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, norm_inv, norm_mul, norm_inv]
    have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    have hterm1 : ‖t‖⁻¹ * ‖g t w - t * (u + v) w‖ ≤ ‖t‖ * C1 := by
      calc ‖t‖⁻¹ * ‖g t w - t * (u + v) w‖ ≤ ‖t‖⁻¹ * (‖t‖ ^ 2 * C1) :=
            mul_le_mul_of_nonneg_left (hC1 t ht1) (by positivity)
        _ = ‖t‖ * C1 := by field_simp [ne_of_gt ht_pos]
    have hterm2 :
        ‖t‖⁻¹ * ‖∑ m ∈ Finset.Icc 2 w.length,
          (-1 : ℚ_[ℓ]) ^ (m - 1) * ((m : ℚ_[ℓ])⁻¹) * ncPow (g t) m w‖ ≤
        ‖t‖ * ∑ m ∈ Finset.Icc 2 w.length, ‖((m : ℚ_[ℓ])⁻¹)‖ * Cm m := by
      refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hpow_le : ‖t‖ ^ (m * 1) ≤ ‖t‖ ^ 2 := by
        rw [mul_one]
        exact pow_le_pow_of_le_one (norm_nonneg t) ht1 hm2
      calc ‖t‖⁻¹ * (‖((m : ℚ_[ℓ])⁻¹)‖ * ‖ncPow (g t) m w‖)
          ≤ ‖t‖⁻¹ * (‖((m : ℚ_[ℓ])⁻¹)‖ * (‖t‖ ^ (m * 1) * Cm m)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hCm m t ht1) (norm_nonneg _)) (by positivity)
        _ ≤ ‖t‖⁻¹ * (‖((m : ℚ_[ℓ])⁻¹)‖ * (‖t‖ ^ 2 * Cm m)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_le (hCm_nn m)) (norm_nonneg _)) (by positivity)
        _ = ‖t‖ * (‖((m : ℚ_[ℓ])⁻¹)‖ * Cm m) := by field_simp [ne_of_gt ht_pos]
    dsimp only [B]; linarith
  -- Conclude via ‖(ℓ : ℚ_[ℓ]) ^ k‖ = (ℓ⁻¹)^k → 0!
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hbase : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
  have htend : Filter.Tendsto (fun k : ℕ => ((ℓ : ℝ)⁻¹) ^ k * B) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hbase)).mul_const B
  rcases Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε)) with ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have hℓ0 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt prime_pos)
  have ht0 : ((ℓ : ℚ_[ℓ]) ^ k) ≠ 0 := pow_ne_zero k hℓ0
  have ht_norm : ‖((ℓ : ℚ_[ℓ]) ^ k)‖ = ((ℓ : ℝ)⁻¹) ^ k := by
    rw [Padic.norm_p_pow, zpow_neg, zpow_natCast, inv_pow]
  have ht1 : ‖((ℓ : ℚ_[ℓ]) ^ k)‖ ≤ 1 := by
    rw [ht_norm]; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hbase.le)
  have hinv : ((ℓ : ℚ_[ℓ]) ^ (-(k : ℤ))) = ((ℓ : ℚ_[ℓ]) ^ k)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  simp only [Pi.smul_apply, smul_eq_mul, hinv]
  have hb := hbound ((ℓ : ℚ_[ℓ]) ^ k) ht0 ht1
  rw [ht_norm] at hb
  exact lt_of_le_of_lt hb (hK k hk)

-- Bracket limit: ℓ^(-2k) • log(exp(t•u) * exp(t•v) * exp(-t•u) * exp(-t•v)) → [u, v]
private lemma tendsto_ncLog_comm_exp {u v : NCSeries N ℚ_[ℓ]} (hu : u [] = 0) (hv : v [] = 0) :
    Filter.Tendsto
      (fun k : ℕ =>
        ((ℓ : ℚ_[ℓ]) ^ (-((2 * k : ℕ) : ℤ))) •
          ncLog (ncMul
            (ncMul (ncExp (((ℓ : ℚ_[ℓ]) ^ k) • u)) (ncExp (((ℓ : ℚ_[ℓ]) ^ k) • v)))
            (ncMul (ncExp (-(((ℓ : ℚ_[ℓ]) ^ k) • u))) (ncExp (-(((ℓ : ℚ_[ℓ]) ^ k) • v))))))
      Filter.atTop (nhds (ncBracket u v)) := by
  rw [tendsto_pi_nhds]
  intro w
  let D : ℚ_[ℓ] → NCSeries N ℚ_[ℓ] := fun t =>
    ncMul (ncExp (t • u)) (ncExp (t • v)) - ncMul (ncExp (t • v)) (ncExp (t • u))
  let Inv : ℚ_[ℓ] → NCSeries N ℚ_[ℓ] := fun t =>
    ncMul (ncExp (-(t • u))) (ncExp (-(t • v)))
  let c : ℚ_[ℓ] → NCSeries N ℚ_[ℓ] := fun t =>
    ncMul (ncMul (ncExp (t • u)) (ncExp (t • v))) (Inv t) - ncOne N ℚ_[ℓ]
  -- Crucial algebraic identity: c t = D t * Inv t!
  have hc_eq : ∀ t : ℚ_[ℓ], c t = ncMul (D t) (Inv t) := by
    intro t
    have hvu : ncMul (ncMul (ncExp (t • v)) (ncExp (t • u))) (Inv t) = ncOne N ℚ_[ℓ] := by
      have hu_inv : ncMul (ncExp (t • u)) (ncExp (-(t • u))) = ncOne N ℚ_[ℓ] := by
        have hcomm : ncMul (t • u) (-(t • u)) = ncMul (-(t • u)) (t • u) := by
          rw [ncMul_neg, neg_ncMul]
        rw [← ncExp_add_of_comm (by simp [hu]) (by simp [hu]) hcomm, add_neg_cancel]
        funext z; simp only [ncExp]; rw [Finset.sum_range_succ']
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, ncPow]
        rw [Finset.sum_eq_zero (fun m _ => by rw [zero_ncMul, Pi.zero_apply, mul_zero]), zero_add]
      have hv_inv : ncMul (ncExp (t • v)) (ncExp (-(t • v))) = ncOne N ℚ_[ℓ] := by
        have hcomm : ncMul (t • v) (-(t • v)) = ncMul (-(t • v)) (t • v) := by
          rw [ncMul_neg, neg_ncMul]
        rw [← ncExp_add_of_comm (by simp [hv]) (by simp [hv]) hcomm, add_neg_cancel]
        funext z; simp only [ncExp]; rw [Finset.sum_range_succ']
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, ncPow]
        rw [Finset.sum_eq_zero (fun m _ => by rw [zero_ncMul, Pi.zero_apply, mul_zero]), zero_add]
      dsimp only [Inv]
      rw [ncMul_assoc, ← ncMul_assoc (ncExp (t • u)), hu_inv, ncOne_ncMul, hv_inv]
    simp only [c, D, sub_ncMul, hvu]
  -- 1. Show ‖D t w' - t^2 * ncBracket u v w'‖ ≤ ‖t‖^3 * C for every w' and ‖t‖ ≤ 1
  have hD_quad : ∀ w' : List (Fin N), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℚ_[ℓ], ‖t‖ ≤ 1 →
      ‖D t w' - t ^ 2 * ncBracket u v w'‖ ≤ ‖t‖ ^ 3 * C := by
    -- Helper: for any a, b with a [] = b [] = 0, show E(t•a) * E(t•b) =
    --   1 + t(a+b) + t^2 (a^2/2 + a*b + b^2/2) + O(t^3)!
    have hprod_quad : ∀ (a b : NCSeries N ℚ_[ℓ]), a [] = 0 → b [] = 0 → ∀ w' : List (Fin N),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℚ_[ℓ], ‖t‖ ≤ 1 →
          ‖ncMul (ncExp (t • a)) (ncExp (t • b)) w' - ncOne N ℚ_[ℓ] w' - t * (a + b) w' -
            t ^ 2 * ((2 : ℚ_[ℓ])⁻¹ • ncPow a 2 + ncMul a b + (2 : ℚ_[ℓ])⁻¹ • ncPow b 2) w'‖ ≤
            ‖t‖ ^ 3 * C := by
      intro a b ha hb w'
      -- Write E_a = 1 + t•a + (t^2/2)•a^2 + R_a, E_b = 1 + t•b + (t^2/2)•b^2 + R_b
      let Qa : ℚ_[ℓ] → NCSeries N ℚ_[ℓ] := fun t =>
        ncOne N ℚ_[ℓ] + t • a + ((2 : ℚ_[ℓ])⁻¹ * t ^ 2) • ncPow a 2
      let Qb : ℚ_[ℓ] → NCSeries N ℚ_[ℓ] := fun t =>
        ncOne N ℚ_[ℓ] + t • b + ((2 : ℚ_[ℓ])⁻¹ * t ^ 2) • ncPow b 2
      let Ra : ℚ_[ℓ] → NCSeries N ℚ_[ℓ] := fun t => ncExp (t • a) - Qa t
      let Rb : ℚ_[ℓ] → NCSeries N ℚ_[ℓ] := fun t => ncExp (t • b) - Qb t
      have hRa : ∀ z : List (Fin N), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℚ_[ℓ], ‖t‖ ≤ 1 →
          ‖Ra t z‖ ≤ ‖t‖ ^ 3 * C := by
        intro z
        obtain ⟨C, hC_nn, hC⟩ := ncExp_smul_sub_quad_bound ha z
        refine ⟨C, hC_nn, fun t ht => ?_⟩
        have heq : Ra t z = ncExp (t • a) z - ncOne N ℚ_[ℓ] z - t * a z -
            (2 : ℚ_[ℓ])⁻¹ * t ^ 2 * ncPow a 2 z := by
          simp only [Ra, Qa, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [heq]; exact hC t ht
      have hRb : ∀ z : List (Fin N), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℚ_[ℓ], ‖t‖ ≤ 1 →
          ‖Rb t z‖ ≤ ‖t‖ ^ 3 * C := by
        intro z
        obtain ⟨C, hC_nn, hC⟩ := ncExp_smul_sub_quad_bound hb z
        refine ⟨C, hC_nn, fun t ht => ?_⟩
        have heq : Rb t z = ncExp (t • b) z - ncOne N ℚ_[ℓ] z - t * b z -
            (2 : ℚ_[ℓ])⁻¹ * t ^ 2 * ncPow b 2 z := by
          simp only [Rb, Qb, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [heq]; exact hC t ht
      have hQa_b : ∀ z : List (Fin N), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℚ_[ℓ], ‖t‖ ≤ 1 →
          ‖Qa t z‖ ≤ C := by
        intro z
        refine ⟨‖ncOne N ℚ_[ℓ] z‖ + ‖a z‖ + ‖(2 : ℚ_[ℓ])⁻¹‖ * ‖ncPow a 2 z‖, by positivity,
          fun t ht => ?_⟩
        simp only [Qa, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine le_trans (norm_add_le _ _)
          (add_le_add (le_trans (norm_add_le _ _) (add_le_add le_rfl ?_)) ?_)
        · rw [norm_mul]
          exact le_trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _)) (by rw [one_mul])
        · rw [norm_mul, norm_mul, norm_pow]
          have hsq : ‖t‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg t) ht
          calc ‖(2 : ℚ_[ℓ])⁻¹‖ * ‖t‖ ^ 2 * ‖ncPow a 2 z‖
              ≤ ‖(2 : ℚ_[ℓ])⁻¹‖ * 1 * ‖ncPow a 2 z‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsq (norm_nonneg _)) (norm_nonneg _)
            _ = ‖(2 : ℚ_[ℓ])⁻¹‖ * ‖ncPow a 2 z‖ := by ring
      have hEb_b : ∀ z : List (Fin N), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℚ_[ℓ], ‖t‖ ≤ 1 →
          ‖ncExp (t • b) z‖ ≤ C := by
        intro z
        obtain ⟨C, hC_nn, hC⟩ := ncExp_smul_sub_one_bound hb z
        refine ⟨‖ncOne N ℚ_[ℓ] z‖ + C, by positivity, fun t ht => ?_⟩
        have heq : ncExp (t • b) z =
            ncOne N ℚ_[ℓ] z + (ncExp (t • b) z - ncOne N ℚ_[ℓ] z) := by ring
        rw [heq]
        refine le_trans (norm_add_le _ _) (add_le_add le_rfl ?_)
        exact le_trans (hC t ht) (by nlinarith)
      choose CRa hCRa_nn hCRa using fun i : Fin (w'.length + 1) => hRa (w'.take i.1)
      choose CEb hCEb_nn hCEb using fun i : Fin (w'.length + 1) => hEb_b (w'.drop i.1)
      choose CQa hCQa_nn hCQa using fun i : Fin (w'.length + 1) => hQa_b (w'.take i.1)
      choose CRb hCRb_nn hCRb using fun i : Fin (w'.length + 1) => hRb (w'.drop i.1)
      let C_tail :=
        ‖(2 : ℚ_[ℓ])⁻¹ * ncMul a (ncPow b 2) w'‖ +
        ‖(2 : ℚ_[ℓ])⁻¹ * ncMul (ncPow a 2) b w'‖ +
        ‖(2 : ℚ_[ℓ])⁻¹ * (2 : ℚ_[ℓ])⁻¹ * ncMul (ncPow a 2) (ncPow b 2) w'‖ +
        (∑ i : Fin (w'.length + 1), CRa i * CEb i) +
        (∑ i : Fin (w'.length + 1), CQa i * CRb i)
      have hC_tail_nn : 0 ≤ C_tail :=
        add_nonneg
          (add_nonneg
            (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
            (Finset.sum_nonneg fun i _ => mul_nonneg (hCRa_nn i) (hCEb_nn i)))
          (Finset.sum_nonneg fun i _ => mul_nonneg (hCQa_nn i) (hCRb_nn i))
      refine ⟨C_tail, hC_tail_nn, fun t ht => ?_⟩
      -- Expand E_a * E_b = Q_a * Q_b + R_a * E_b + Q_a * R_b
      have hdecomp : ncMul (ncExp (t • a)) (ncExp (t • b)) =
          ncMul (Qa t) (Qb t) + ncMul (Ra t) (ncExp (t • b)) + ncMul (Qa t) (Rb t) := by
        have h1 : ncExp (t • a) = Qa t + Ra t := by simp [Ra]
        have h2 : ncExp (t • b) = Qb t + Rb t := by simp [Rb]
        conv_lhs => rw [h1]
        rw [add_ncMul]
        conv_lhs => lhs; rw [h2]
        rw [ncMul_add]
        abel
      have hQQ :
          ncMul (Qa t) (Qb t) =
          ncOne N ℚ_[ℓ] + t • (a + b) +
            t ^ 2 • ((2 : ℚ_[ℓ])⁻¹ • ncPow a 2 + ncMul a b + (2 : ℚ_[ℓ])⁻¹ • ncPow b 2) +
            t ^ 3 • ((2 : ℚ_[ℓ])⁻¹ • ncMul a (ncPow b 2) + (2 : ℚ_[ℓ])⁻¹ • ncMul (ncPow a 2) b) +
            t ^ 4 • (((2 : ℚ_[ℓ])⁻¹ * (2 : ℚ_[ℓ])⁻¹) • ncMul (ncPow a 2) (ncPow b 2)) := by
        simp only [Qa, Qb, add_ncMul, ncMul_add, ncOne_ncMul, ncMul_ncOne, smul_ncMul, ncMul_smul,
          smul_add, smul_smul]
        funext z
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hmain_diff :
          ncMul (ncExp (t • a)) (ncExp (t • b)) w' - ncOne N ℚ_[ℓ] w' - t * (a + b) w' -
            t ^ 2 * ((2 : ℚ_[ℓ])⁻¹ • ncPow a 2 + ncMul a b + (2 : ℚ_[ℓ])⁻¹ • ncPow b 2) w' =
          t ^ 3 * ((2 : ℚ_[ℓ])⁻¹ * ncMul a (ncPow b 2) w') +
          t ^ 3 * ((2 : ℚ_[ℓ])⁻¹ * ncMul (ncPow a 2) b w') +
          t ^ 4 * ((2 : ℚ_[ℓ])⁻¹ * (2 : ℚ_[ℓ])⁻¹ * ncMul (ncPow a 2) (ncPow b 2) w') +
          ncMul (Ra t) (ncExp (t • b)) w' +
          ncMul (Qa t) (Rb t) w' := by
        rw [hdecomp, hQQ]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hmain_diff]
      have hRE : ‖ncMul (Ra t) (ncExp (t • b)) w'‖ ≤
          ‖t‖ ^ 3 * ∑ i : Fin (w'.length + 1), CRa i * CEb i := by
        simp only [ncMul]
        refine le_trans (norm_sum_le _ _) ?_
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i =>
            ‖Ra t (w'.take i) * ncExp (t • b) (w'.drop i)‖)]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        calc ‖Ra t (w'.take i.1)‖ * ‖ncExp (t • b) (w'.drop i.1)‖
            ≤ (‖t‖ ^ 3 * CRa i) * CEb i :=
              mul_le_mul (hCRa i t ht) (hCEb i t ht) (norm_nonneg _)
                (mul_nonneg (pow_nonneg (norm_nonneg t) 3) (hCRa_nn i))
          _ = ‖t‖ ^ 3 * (CRa i * CEb i) := by ring
      have hQR : ‖ncMul (Qa t) (Rb t) w'‖ ≤
          ‖t‖ ^ 3 * ∑ i : Fin (w'.length + 1), CQa i * CRb i := by
        simp only [ncMul]
        refine le_trans (norm_sum_le _ _) ?_
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i =>
            ‖Qa t (w'.take i) * Rb t (w'.drop i)‖)]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        calc ‖Qa t (w'.take i.1)‖ * ‖Rb t (w'.drop i.1)‖
            ≤ CQa i * (‖t‖ ^ 3 * CRb i) :=
              mul_le_mul (hCQa i t ht) (hCRb i t ht) (norm_nonneg _) (hCQa_nn i)
          _ = ‖t‖ ^ 3 * (CQa i * CRb i) := by ring
      have ht4 : ‖t‖ ^ 4 ≤ ‖t‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg t) ht (by omega)
      have htr := norm_add_le
        (t ^ 3 * ((2 : ℚ_[ℓ])⁻¹ * ncMul a (ncPow b 2) w') +
         t ^ 3 * ((2 : ℚ_[ℓ])⁻¹ * ncMul (ncPow a 2) b w') +
         t ^ 4 * ((2 : ℚ_[ℓ])⁻¹ * (2 : ℚ_[ℓ])⁻¹ * ncMul (ncPow a 2) (ncPow b 2) w') +
         ncMul (Ra t) (ncExp (t • b)) w') (ncMul (Qa t) (Rb t) w')
      have htr1 := norm_add_le
        (t ^ 3 * ((2 : ℚ_[ℓ])⁻¹ * ncMul a (ncPow b 2) w') +
         t ^ 3 * ((2 : ℚ_[ℓ])⁻¹ * ncMul (ncPow a 2) b w') +
         t ^ 4 * ((2 : ℚ_[ℓ])⁻¹ * (2 : ℚ_[ℓ])⁻¹ * ncMul (ncPow a 2) (ncPow b 2) w'))
        (ncMul (Ra t) (ncExp (t • b)) w')
      have htr2 := norm_add_le
        (t ^ 3 * ((2 : ℚ_[ℓ])⁻¹ * ncMul a (ncPow b 2) w') +
         t ^ 3 * ((2 : ℚ_[ℓ])⁻¹ * ncMul (ncPow a 2) b w'))
        (t ^ 4 * ((2 : ℚ_[ℓ])⁻¹ * (2 : ℚ_[ℓ])⁻¹ * ncMul (ncPow a 2) (ncPow b 2) w'))
      have htr3 := norm_add_le
        (t ^ 3 * ((2 : ℚ_[ℓ])⁻¹ * ncMul a (ncPow b 2) w'))
        (t ^ 3 * ((2 : ℚ_[ℓ])⁻¹ * ncMul (ncPow a 2) b w'))
      simp only [norm_mul, norm_pow] at htr3 htr2
      have h4le :
          ‖t‖ ^ 4 * ‖(2 : ℚ_[ℓ])⁻¹ * (2 : ℚ_[ℓ])⁻¹ * ncMul (ncPow a 2) (ncPow b 2) w'‖ ≤
          ‖t‖ ^ 3 * ‖(2 : ℚ_[ℓ])⁻¹ * (2 : ℚ_[ℓ])⁻¹ * ncMul (ncPow a 2) (ncPow b 2) w'‖ :=
        mul_le_mul_of_nonneg_right ht4 (norm_nonneg _)
      dsimp only [C_tail]
      simp only [norm_mul] at h4le ⊢
      linarith
    intro w'
    obtain ⟨C1, hC1_nn, hC1⟩ := hprod_quad u v hu hv w'
    obtain ⟨C2, hC2_nn, hC2⟩ := hprod_quad v u hv hu w'
    refine ⟨C1 + C2, add_nonneg hC1_nn hC2_nn, fun t ht => ?_⟩
    have heq : D t w' - t ^ 2 * ncBracket u v w' =
        (ncMul (ncExp (t • u)) (ncExp (t • v)) w' - ncOne N ℚ_[ℓ] w' - t * (u + v) w' -
          t ^ 2 * ((2 : ℚ_[ℓ])⁻¹ • ncPow u 2 + ncMul u v + (2 : ℚ_[ℓ])⁻¹ • ncPow v 2) w') -
        (ncMul (ncExp (t • v)) (ncExp (t • u)) w' - ncOne N ℚ_[ℓ] w' - t * (v + u) w' -
          t ^ 2 * ((2 : ℚ_[ℓ])⁻¹ • ncPow v 2 + ncMul v u + (2 : ℚ_[ℓ])⁻¹ • ncPow u 2) w') := by
      simp only [D, ncBracket, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    have := norm_sub_le
      (ncMul (ncExp (t • u)) (ncExp (t • v)) w' - ncOne N ℚ_[ℓ] w' - t * (u + v) w' -
        t ^ 2 * ((2 : ℚ_[ℓ])⁻¹ • ncPow u 2 + ncMul u v + (2 : ℚ_[ℓ])⁻¹ • ncPow v 2) w')
      (ncMul (ncExp (t • v)) (ncExp (t • u)) w' - ncOne N ℚ_[ℓ] w' - t * (v + u) w' -
        t ^ 2 * ((2 : ℚ_[ℓ])⁻¹ • ncPow v 2 + ncMul v u + (2 : ℚ_[ℓ])⁻¹ • ncPow u 2) w')
    linarith [hC1 t ht, hC2 t ht]
  -- 2. Show ‖Inv t w' - ncOne w'‖ ≤ ‖t‖ * C
  have hInv_one : ∀ w' : List (Fin N), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℚ_[ℓ], ‖t‖ ≤ 1 →
      ‖Inv t w' - ncOne N ℚ_[ℓ] w'‖ ≤ ‖t‖ * C := by
    intro w'
    have hnu : (-u) [] = 0 := by simp [hu]
    have hnv : (-v) [] = 0 := by simp [hv]
    choose Cu hCu_nn hCu using fun i : Fin (w'.length + 1) =>
      ncExp_smul_sub_one_bound hnu (w'.take i.1)
    choose Cv hCv_nn hCv using fun i : Fin (w'.length + 1) =>
      ncExp_smul_sub_one_bound hnv (w'.drop i.1)
    obtain ⟨Cu0, hCu0_nn, hCu0⟩ := ncExp_smul_sub_one_bound hnu w'
    obtain ⟨Cv0, hCv0_nn, hCv0⟩ := ncExp_smul_sub_one_bound hnv w'
    refine ⟨Cu0 + Cv0 + ∑ i : Fin (w'.length + 1), Cu i * Cv i,
      add_nonneg (add_nonneg hCu0_nn hCv0_nn)
        (Finset.sum_nonneg fun i _ => mul_nonneg (hCu_nn i) (hCv_nn i)),
      fun t ht => ?_⟩
    have hneg : ∀ x : NCSeries N ℚ_[ℓ], -(t • x) = t • (-x) := fun x => by
      funext z; simp
    have hInv_eq : Inv t - ncOne N ℚ_[ℓ] =
        (ncExp (t • (-u)) - ncOne N ℚ_[ℓ]) + (ncExp (t • (-v)) - ncOne N ℚ_[ℓ]) +
        ncMul (ncExp (t • (-u)) - ncOne N ℚ_[ℓ]) (ncExp (t • (-v)) - ncOne N ℚ_[ℓ]) := by
      simp only [Inv, hneg, sub_ncMul, ncMul_sub, ncOne_ncMul, ncMul_ncOne]; abel
    have hval : Inv t w' - ncOne N ℚ_[ℓ] w' =
        (ncExp (t • (-u)) w' - ncOne N ℚ_[ℓ] w') + (ncExp (t • (-v)) w' - ncOne N ℚ_[ℓ] w') +
        ncMul (ncExp (t • (-u)) - ncOne N ℚ_[ℓ]) (ncExp (t • (-v)) - ncOne N ℚ_[ℓ]) w' := by
      simpa using congrFun hInv_eq w'
    rw [hval]
    have hmul_b :
        ‖ncMul (ncExp (t • (-u)) - ncOne N ℚ_[ℓ]) (ncExp (t • (-v)) - ncOne N ℚ_[ℓ]) w'‖ ≤
        ‖t‖ * ∑ i : Fin (w'.length + 1), Cu i * Cv i := by
      simp only [ncMul]
      refine le_trans (norm_sum_le _ _) ?_
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i =>
          ‖(ncExp (t • (-u)) - ncOne N ℚ_[ℓ]) (w'.take i) *
           (ncExp (t • (-v)) - ncOne N ℚ_[ℓ]) (w'.drop i)‖)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      have hsq : ‖t‖ * ‖t‖ ≤ ‖t‖ := by nlinarith [norm_nonneg t]
      calc ‖ncExp (t • (-u)) (w'.take i.1) - ncOne N ℚ_[ℓ] (w'.take i.1)‖ *
           ‖ncExp (t • (-v)) (w'.drop i.1) - ncOne N ℚ_[ℓ] (w'.drop i.1)‖
          ≤ (‖t‖ * Cu i) * (‖t‖ * Cv i) :=
            mul_le_mul (hCu i t ht) (hCv i t ht) (norm_nonneg _)
              (mul_nonneg (norm_nonneg t) (hCu_nn i))
        _ = (‖t‖ * ‖t‖) * (Cu i * Cv i) := by ring
        _ ≤ ‖t‖ * (Cu i * Cv i) := mul_le_mul_of_nonneg_right hsq (mul_nonneg (hCu_nn i) (hCv_nn i))
    have ht1 := norm_add_le
      ((ncExp (t • (-u)) w' - ncOne N ℚ_[ℓ] w') + (ncExp (t • (-v)) w' - ncOne N ℚ_[ℓ] w'))
      (ncMul (ncExp (t • (-u)) - ncOne N ℚ_[ℓ]) (ncExp (t • (-v)) - ncOne N ℚ_[ℓ]) w')
    have ht2 := norm_add_le
      (ncExp (t • (-u)) w' - ncOne N ℚ_[ℓ] w') (ncExp (t • (-v)) w' - ncOne N ℚ_[ℓ] w')
    linarith [hCu0 t ht, hCv0 t ht, hmul_b]
  -- 3. Deduce ‖c t w' - t^2 * ncBracket u v w'‖ ≤ ‖t‖^3 * C and ‖c t w'‖ ≤ ‖t‖^2 * C'
  have hD_two : ∀ w' : List (Fin N), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℚ_[ℓ], ‖t‖ ≤ 1 →
      ‖D t w'‖ ≤ ‖t‖ ^ 2 * C := by
    intro w'
    obtain ⟨C, hC_nn, hC⟩ := hD_quad w'
    refine ⟨C + ‖ncBracket u v w'‖, add_nonneg hC_nn (norm_nonneg _), fun t ht => ?_⟩
    have heq : D t w' = (D t w' - t ^ 2 * ncBracket u v w') + t ^ 2 * ncBracket u v w' := by ring
    rw [heq]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, norm_pow]
    have h3 : ‖t‖ ^ 3 ≤ ‖t‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg t) ht (by omega)
    have : ‖t‖ ^ 3 * C ≤ ‖t‖ ^ 2 * C := mul_le_mul_of_nonneg_right h3 hC_nn
    linarith [hC t ht]
  have hc_quad : ∀ w' : List (Fin N), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℚ_[ℓ], ‖t‖ ≤ 1 →
      ‖c t w' - t ^ 2 * ncBracket u v w'‖ ≤ ‖t‖ ^ 3 * C := by
    intro w'
    obtain ⟨CD, hCD_nn, hCD⟩ := hD_quad w'
    choose CD2 hCD2_nn hCD2 using fun i : Fin (w'.length + 1) => hD_two (w'.take i.1)
    choose CI hCI_nn hCI using fun i : Fin (w'.length + 1) => hInv_one (w'.drop i.1)
    refine ⟨CD + ∑ i : Fin (w'.length + 1), CD2 i * CI i,
      add_nonneg hCD_nn (Finset.sum_nonneg fun i _ => mul_nonneg (hCD2_nn i) (hCI_nn i)),
      fun t ht => ?_⟩
    have hsplit : c t = D t + ncMul (D t) (Inv t - ncOne N ℚ_[ℓ]) := by
      rw [hc_eq, ncMul_sub, ncMul_ncOne]; abel
    have hdiff : c t w' - t ^ 2 * ncBracket u v w' =
        (D t w' - t ^ 2 * ncBracket u v w') + ncMul (D t) (Inv t - ncOne N ℚ_[ℓ]) w' := by
      rw [hsplit]; simp only [Pi.add_apply]; ring
    rw [hdiff]
    refine le_trans (norm_add_le _ _) ?_
    have hmul_b :
        ‖ncMul (D t) (Inv t - ncOne N ℚ_[ℓ]) w'‖ ≤
        ‖t‖ ^ 3 * ∑ i : Fin (w'.length + 1), CD2 i * CI i := by
      simp only [ncMul]
      refine le_trans (norm_sum_le _ _) ?_
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i =>
          ‖D t (w'.take i) * (Inv t - ncOne N ℚ_[ℓ]) (w'.drop i)‖)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      calc ‖D t (w'.take i.1)‖ * ‖Inv t (w'.drop i.1) - ncOne N ℚ_[ℓ] (w'.drop i.1)‖
          ≤ (‖t‖ ^ 2 * CD2 i) * (‖t‖ * CI i) :=
            mul_le_mul (hCD2 i t ht) (hCI i t ht) (norm_nonneg _)
              (mul_nonneg (pow_nonneg (norm_nonneg t) 2) (hCD2_nn i))
        _ = ‖t‖ ^ 3 * (CD2 i * CI i) := by ring
    linarith [hCD t ht, hmul_b]
  have hc_two : ∀ w' : List (Fin N), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℚ_[ℓ], ‖t‖ ≤ 1 →
      ‖c t w'‖ ≤ ‖t‖ ^ 2 * C := by
    intro w'
    obtain ⟨C, hC_nn, hC⟩ := hc_quad w'
    refine ⟨C + ‖ncBracket u v w'‖, add_nonneg hC_nn (norm_nonneg _), fun t ht => ?_⟩
    have heq : c t w' = (c t w' - t ^ 2 * ncBracket u v w') + t ^ 2 * ncBracket u v w' := by ring
    rw [heq]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, norm_pow]
    have h3 : ‖t‖ ^ 3 ≤ ‖t‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg t) ht (by omega)
    have : ‖t‖ ^ 3 * C ≤ ‖t‖ ^ 2 * C := mul_le_mul_of_nonneg_right h3 hC_nn
    linarith [hC t ht]
  -- 4. Combine with ncPow_uniform_bound for m ≥ 2!
  obtain ⟨C1, hC1_nn, hC1⟩ := hc_quad w
  choose Cm hCm_nn hCm using fun m : ℕ => ncPow_uniform_bound c 2 hc_two m w
  let B : ℝ := C1 + ∑ m ∈ Finset.Icc 2 w.length, ‖((m : ℚ_[ℓ])⁻¹)‖ * Cm m
  have hbound : ∀ t : ℚ_[ℓ], t ≠ 0 → ‖t‖ ≤ 1 →
      ‖(t ^ 2)⁻¹ * ncLog (ncMul (ncMul (ncExp (t • u)) (ncExp (t • v))) (Inv t)) w -
        ncBracket u v w‖ ≤ ‖t‖ * B := by
    intro t ht0 ht1
    have hlog : ncLog (ncMul (ncMul (ncExp (t • u)) (ncExp (t • v))) (Inv t)) w =
        c t w + ∑ m ∈ Finset.Icc 2 w.length,
          (-1 : ℚ_[ℓ]) ^ (m - 1) * ((m : ℚ_[ℓ])⁻¹) * ncPow (c t) m w := by
      simp only [ncLog]
      by_cases hw0 : w.length = 0
      · have hnil : w = [] := List.eq_nil_of_length_eq_zero hw0
        subst hnil
        simp [c, Inv, ncMul_nil, ncExp_nil, ncOne]
      · have hsplit : Finset.Icc 1 w.length = insert 1 (Finset.Icc 2 w.length) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        simp [ncPow_one, c]
    have ht20 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
    have hdiff :
        (t ^ 2)⁻¹ * ncLog (ncMul (ncMul (ncExp (t • u)) (ncExp (t • v))) (Inv t)) w -
          ncBracket u v w =
        (t ^ 2)⁻¹ * (c t w - t ^ 2 * ncBracket u v w) +
        (t ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 2 w.length,
          (-1 : ℚ_[ℓ]) ^ (m - 1) * ((m : ℚ_[ℓ])⁻¹) * ncPow (c t) m w := by
      rw [hlog]; field_simp [ht20]; ring
    rw [hdiff]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, norm_inv, norm_pow, norm_mul, norm_inv, norm_pow]
    have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    have hterm1 : (‖t‖ ^ 2)⁻¹ * ‖c t w - t ^ 2 * ncBracket u v w‖ ≤ ‖t‖ * C1 := by
      calc (‖t‖ ^ 2)⁻¹ * ‖c t w - t ^ 2 * ncBracket u v w‖
          ≤ (‖t‖ ^ 2)⁻¹ * (‖t‖ ^ 3 * C1) :=
            mul_le_mul_of_nonneg_left (hC1 t ht1) (by positivity)
        _ = ‖t‖ * C1 := by field_simp [ne_of_gt ht_pos]
    have hterm2 :
        (‖t‖ ^ 2)⁻¹ * ‖∑ m ∈ Finset.Icc 2 w.length,
          (-1 : ℚ_[ℓ]) ^ (m - 1) * ((m : ℚ_[ℓ])⁻¹) * ncPow (c t) m w‖ ≤
        ‖t‖ * ∑ m ∈ Finset.Icc 2 w.length, ‖((m : ℚ_[ℓ])⁻¹)‖ * Cm m := by
      refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hpow_le : ‖t‖ ^ (m * 2) ≤ ‖t‖ ^ 3 :=
        pow_le_pow_of_le_one (norm_nonneg t) ht1 (by omega)
      calc (‖t‖ ^ 2)⁻¹ * (‖((m : ℚ_[ℓ])⁻¹)‖ * ‖ncPow (c t) m w‖)
          ≤ (‖t‖ ^ 2)⁻¹ * (‖((m : ℚ_[ℓ])⁻¹)‖ * (‖t‖ ^ (m * 2) * Cm m)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hCm m t ht1) (norm_nonneg _)) (by positivity)
        _ ≤ (‖t‖ ^ 2)⁻¹ * (‖((m : ℚ_[ℓ])⁻¹)‖ * (‖t‖ ^ 3 * Cm m)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_le (hCm_nn m)) (norm_nonneg _)) (by positivity)
        _ = ‖t‖ * (‖((m : ℚ_[ℓ])⁻¹)‖ * Cm m) := by field_simp [ne_of_gt ht_pos]
    dsimp only [B]; linarith
  -- Conclude via ‖(ℓ : ℚ_[ℓ]) ^ k‖ = (ℓ⁻¹)^k → 0!
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hbase : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
  have htend : Filter.Tendsto (fun k : ℕ => ((ℓ : ℝ)⁻¹) ^ k * B) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hbase)).mul_const B
  rcases Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε)) with ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have hℓ0 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt prime_pos)
  have ht0 : ((ℓ : ℚ_[ℓ]) ^ k) ≠ 0 := pow_ne_zero k hℓ0
  have ht_norm : ‖((ℓ : ℚ_[ℓ]) ^ k)‖ = ((ℓ : ℝ)⁻¹) ^ k := by
    rw [Padic.norm_p_pow, zpow_neg, zpow_natCast, inv_pow]
  have ht1 : ‖((ℓ : ℚ_[ℓ]) ^ k)‖ ≤ 1 := by
    rw [ht_norm]; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hbase.le)
  have hinv : ((ℓ : ℚ_[ℓ]) ^ (-((2 * k : ℕ) : ℤ))) = (((ℓ : ℚ_[ℓ]) ^ k) ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_natCast, ← pow_mul, mul_comm k 2]
  simp only [Pi.smul_apply, smul_eq_mul, hinv]
  have hb := hbound ((ℓ : ℚ_[ℓ]) ^ k) ht0 ht1
  rw [ht_norm] at hb
  exact lt_of_le_of_lt hb (hK k hk)

private lemma completedFreeLie_subset_closure_inv_ell
    (ι : ProLCompletion (FreeGroup (Fin N)) ℓ → ↥(ProUnip N ℓ))
    (hι : ∀ x, (ι x).1 = iotaRaw N ℓ x) :
    CompletedFreeLie N ℓ ⊆
      closure {L : NCSeries N ℚ_[ℓ] |
        ∃ (x : ProLCompletion (FreeGroup (Fin N)) ℓ) (k : ℕ),
          L = ((ℓ : ℚ_[ℓ]) ^ (-(k : ℤ))) • ncLog (ι x).1} := by
  let S₀ : Set (NCSeries N ℚ_[ℓ]) :=
    {L | ∃ (x : ProLCompletion (FreeGroup (Fin N)) ℓ) (k : ℕ),
      L = ((ℓ : ℚ_[ℓ]) ^ (-(k : ℤ))) • ncLog (iotaRaw N ℓ x)}
  have hS₀_eq : {L : NCSeries N ℚ_[ℓ] |
      ∃ (x : ProLCompletion (FreeGroup (Fin N)) ℓ) (k : ℕ),
        L = ((ℓ : ℚ_[ℓ]) ^ (-(k : ℤ))) • ncLog (ι x).1} = S₀ := by
    ext L; simp only [S₀, hι]
  rw [hS₀_eq]
  let S := closure S₀
  have hS_closed : IsClosed S := isClosed_closure
  -- Helper: S₀ is closed under scaling by (a : ℚ_[ℓ]) * ℓ^(-r)
  have hS₀_smul_z : ∀ (a : ℤ) (r : ℕ) {L : NCSeries N ℚ_[ℓ]}, L ∈ S₀ →
      ((a : ℚ_[ℓ]) * (ℓ : ℚ_[ℓ]) ^ (-(r : ℤ))) • L ∈ S₀ := by
    rintro a r _ ⟨x, k, rfl⟩
    refine ⟨proLZPow x a, r + k, ?_⟩
    rw [ncLog_iotaRaw_proLZPow, smul_smul, smul_smul]
    congr 1
    have hℓ0 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt prime_pos)
    rw [show -((r + k : ℕ) : ℤ) = -(r : ℤ) + -(k : ℤ) by push_cast; ring, zpow_add₀ hℓ0]
    ring
  -- S is closed under c • · for ALL c : ℚ_[ℓ]!
  have hS_smul : ∀ (c : ℚ_[ℓ]) {L : NCSeries N ℚ_[ℓ]}, L ∈ S → c • L ∈ S := by
    intro c L hL
    have hS₀_c : ∀ M ∈ S₀, c • M ∈ S := by
      intro M hM
      have hcont : Continuous (fun q : ℚ_[ℓ] => q • M) := continuous_id.smul continuous_const
      have hpre : {q : ℚ_[ℓ] | ∃ (a : ℤ) (r : ℕ), q = (a : ℚ_[ℓ]) * (ℓ : ℚ_[ℓ]) ^ (-(r : ℤ))} ⊆
          (fun q : ℚ_[ℓ] => q • M) ⁻¹' S := by
        rintro _ ⟨a, r, rfl⟩
        exact subset_closure (hS₀_smul_z a r hM)
      exact closure_minimal hpre (hS_closed.preimage hcont) (dense_z_inv_p c)
    have hcontL : Continuous (fun M : NCSeries N ℚ_[ℓ] => c • M) :=
      continuous_pi fun w => continuous_const.mul (continuous_apply w)
    exact closure_minimal hS₀_c (hS_closed.preimage hcontL) hL
  -- S is closed under +!
  have hS₀_add : ∀ {L₁ L₂ : NCSeries N ℚ_[ℓ]}, L₁ ∈ S₀ → L₂ ∈ S₀ → L₁ + L₂ ∈ S := by
    rintro _ _ ⟨x₁, k₁, rfl⟩ ⟨x₂, k₂, rfl⟩
    set L₁ := ((ℓ : ℚ_[ℓ]) ^ (-(k₁ : ℤ))) • ncLog (iotaRaw N ℓ x₁)
    set L₂ := ((ℓ : ℚ_[ℓ]) ^ (-(k₂ : ℤ))) • ncLog (iotaRaw N ℓ x₂)
    have h1 : L₁ [] = 0 := by simp [L₁, ncLog_nil]
    have h2 : L₂ [] = 0 := by simp [L₂, ncLog_nil]
    have htend := tendsto_ncLog_mul_exp h1 h2
    refine mem_closure_of_tendsto htend ?_
    rw [Filter.eventually_atTop]
    refine ⟨max k₁ k₂, fun m hm => ?_⟩
    have hm1 : k₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : k₂ ≤ m := le_trans (le_max_right _ _) hm
    let y₁ := proLPow x₁ (ℓ ^ (m - k₁))
    let y₂ := proLPow x₂ (ℓ ^ (m - k₂))
    have hℓ0 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt prime_pos)
    have hy1 : iotaRaw N ℓ y₁ = ncExp (((ℓ : ℚ_[ℓ]) ^ m) • L₁) := by
      have hlog : ncLog (iotaRaw N ℓ y₁) = ((ℓ : ℚ_[ℓ]) ^ m) • L₁ := by
        dsimp only [y₁, L₁]
        rw [iotaRaw_proLPow, ncLog_ncPow (iotaRaw_isGroupLike x₁).1, smul_smul, Nat.cast_pow]
        congr 1
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hℓ0]
        congr 1; omega
      rw [← hlog, ncExp_ncLog (iotaRaw_isGroupLike y₁).1]
    have hy2 : iotaRaw N ℓ y₂ = ncExp (((ℓ : ℚ_[ℓ]) ^ m) • L₂) := by
      have hlog : ncLog (iotaRaw N ℓ y₂) = ((ℓ : ℚ_[ℓ]) ^ m) • L₂ := by
        dsimp only [y₂, L₂]
        rw [iotaRaw_proLPow, ncLog_ncPow (iotaRaw_isGroupLike x₂).1, smul_smul, Nat.cast_pow]
        congr 1
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hℓ0]
        congr 1; omega
      rw [← hlog, ncExp_ncLog (iotaRaw_isGroupLike y₂).1]
    refine ⟨proLMul y₁ y₂, m, ?_⟩
    rw [iotaRaw_proLMul, hy1, hy2]
  have hS_add : ∀ {L₁ L₂ : NCSeries N ℚ_[ℓ]}, L₁ ∈ S → L₂ ∈ S → L₁ + L₂ ∈ S := by
    intro L₁ L₂ hL₁ hL₂
    have hstep1 : ∀ M₁ ∈ S₀, M₁ + L₂ ∈ S := fun M₁ hM₁ =>
      closure_minimal (fun M₂ hM₂ => hS₀_add hM₁ hM₂)
        (hS_closed.preimage (continuous_const.add continuous_id)) hL₂
    exact closure_minimal hstep1 (hS_closed.preimage (continuous_id.add continuous_const)) hL₁
  -- S is closed under ncBracket!
  have hS₀_bracket : ∀ {L₁ L₂ : NCSeries N ℚ_[ℓ]}, L₁ ∈ S₀ → L₂ ∈ S₀ → ncBracket L₁ L₂ ∈ S := by
    rintro _ _ ⟨x₁, k₁, rfl⟩ ⟨x₂, k₂, rfl⟩
    set L₁ := ((ℓ : ℚ_[ℓ]) ^ (-(k₁ : ℤ))) • ncLog (iotaRaw N ℓ x₁)
    set L₂ := ((ℓ : ℚ_[ℓ]) ^ (-(k₂ : ℤ))) • ncLog (iotaRaw N ℓ x₂)
    have h1 : L₁ [] = 0 := by simp [L₁, ncLog_nil]
    have h2 : L₂ [] = 0 := by simp [L₂, ncLog_nil]
    have htend := tendsto_ncLog_comm_exp h1 h2
    refine mem_closure_of_tendsto htend ?_
    rw [Filter.eventually_atTop]
    refine ⟨max k₁ k₂, fun m hm => ?_⟩
    have hm1 : k₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : k₂ ≤ m := le_trans (le_max_right _ _) hm
    let y₁ := proLPow x₁ (ℓ ^ (m - k₁))
    let y₂ := proLPow x₂ (ℓ ^ (m - k₂))
    have hℓ0 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt prime_pos)
    have hy1 : iotaRaw N ℓ y₁ = ncExp (((ℓ : ℚ_[ℓ]) ^ m) • L₁) := by
      have hlog : ncLog (iotaRaw N ℓ y₁) = ((ℓ : ℚ_[ℓ]) ^ m) • L₁ := by
        dsimp only [y₁, L₁]
        rw [iotaRaw_proLPow, ncLog_ncPow (iotaRaw_isGroupLike x₁).1, smul_smul, Nat.cast_pow]
        congr 1
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hℓ0]
        congr 1; omega
      rw [← hlog, ncExp_ncLog (iotaRaw_isGroupLike y₁).1]
    have hy2 : iotaRaw N ℓ y₂ = ncExp (((ℓ : ℚ_[ℓ]) ^ m) • L₂) := by
      have hlog : ncLog (iotaRaw N ℓ y₂) = ((ℓ : ℚ_[ℓ]) ^ m) • L₂ := by
        dsimp only [y₂, L₂]
        rw [iotaRaw_proLPow, ncLog_ncPow (iotaRaw_isGroupLike x₂).1, smul_smul, Nat.cast_pow]
        congr 1
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hℓ0]
        congr 1; omega
      rw [← hlog, ncExp_ncLog (iotaRaw_isGroupLike y₂).1]
    have hy1_inv : iotaRaw N ℓ (proLInv y₁) = ncExp (-(((ℓ : ℚ_[ℓ]) ^ m) • L₁)) := by
      have hlog : ncLog (iotaRaw N ℓ (proLInv y₁)) = -(((ℓ : ℚ_[ℓ]) ^ m) • L₁) := by
        rw [iotaRaw_proLInv, ncLog_ncInv (iotaRaw_isGroupLike y₁).1, hy1,
            ncLog_ncExp (by simp [h1])]
      rw [← hlog, ncExp_ncLog (iotaRaw_isGroupLike _).1]
    have hy2_inv : iotaRaw N ℓ (proLInv y₂) = ncExp (-(((ℓ : ℚ_[ℓ]) ^ m) • L₂)) := by
      have hlog : ncLog (iotaRaw N ℓ (proLInv y₂)) = -(((ℓ : ℚ_[ℓ]) ^ m) • L₂) := by
        rw [iotaRaw_proLInv, ncLog_ncInv (iotaRaw_isGroupLike y₂).1, hy2,
            ncLog_ncExp (by simp [h2])]
      rw [← hlog, ncExp_ncLog (iotaRaw_isGroupLike _).1]
    refine ⟨proLMul (proLMul y₁ y₂) (proLMul (proLInv y₁) (proLInv y₂)), 2 * m, ?_⟩
    rw [iotaRaw_proLMul, iotaRaw_proLMul, iotaRaw_proLMul, hy1, hy2, hy1_inv, hy2_inv]
  have hS_bracket : ∀ {L₁ L₂ : NCSeries N ℚ_[ℓ]}, L₁ ∈ S → L₂ ∈ S → ncBracket L₁ L₂ ∈ S := by
    intro L₁ L₂ hL₁ hL₂
    have hcontR : ∀ M₁ : NCSeries N ℚ_[ℓ], Continuous (fun M₂ => ncBracket M₁ M₂) := fun M₁ =>
      (ncMul_continuous.comp (continuous_const.prodMk continuous_id)).sub
        (ncMul_continuous.comp (continuous_id.prodMk continuous_const))
    have hcontL : ∀ M₂ : NCSeries N ℚ_[ℓ], Continuous (fun M₁ => ncBracket M₁ M₂) := fun M₂ =>
      (ncMul_continuous.comp (continuous_id.prodMk continuous_const)).sub
        (ncMul_continuous.comp (continuous_const.prodMk continuous_id))
    have hstep1 : ∀ M₁ ∈ S₀, ncBracket M₁ L₂ ∈ S := fun M₁ hM₁ =>
      closure_minimal (fun M₂ hM₂ => hS₀_bracket hM₁ hM₂)
        (hS_closed.preimage (hcontR M₁)) hL₂
    exact closure_minimal hstep1 (hS_closed.preimage (hcontL L₂)) hL₁
  -- Every FreeLiePoly lies in S!
  have hpoly : {L : NCSeries N ℚ_[ℓ] | FreeLiePoly N ℓ L} ⊆ S := by
    intro L hL
    induction hL with
    | gen i =>
      refine subset_closure ⟨toProL (FreeGroup.of i), 0, ?_⟩
      simp only [Nat.cast_zero, neg_zero, zpow_zero, one_smul, iotaRaw_toProL, varX]
      have hmag : magnusMap N ℓ (FreeGroup.of i) = ncOne N ℚ_[ℓ] + varT N ℚ_[ℓ] i := by
        change magnusMap N ℓ (FreeGroup.mk [(i, true)]) = ncOne N ℚ_[ℓ] + varT N ℚ_[ℓ] i
        rw [magnusMap_mk]
        simp [magnusWord, ncMul_ncOne]
      rw [hmag]
    | zero =>
      refine subset_closure ⟨proLOne (FreeGroup (Fin N)) ℓ, 0, ?_⟩
      simp [iotaRaw_proLOne, ncLog_ncOne]
    | add _ _ ih1 ih2 => exact hS_add ih1 ih2
    | smul c _ ih => exact hS_smul c ih
    | bracket _ _ ih1 ih2 => exact hS_bracket ih1 ih2
  exact closure_minimal hpoly hS_closed

-- Final assembly of the main theorem
private theorem main_proof :
    ∀ (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (N : ℕ), 2 ≤ N →
      ∃ ι : ProLCompletion (FreeGroup (Fin N)) ℓ → ↥(ProUnip N ℓ),
        (∀ ι' : ProLCompletion (FreeGroup (Fin N)) ℓ → ↥(ProUnip N ℓ),
          Continuous ι' →
          (∀ g : FreeGroup (Fin N), (ι' (toProL g)).1 = magnusMap N ℓ g) → ι' = ι) ∧
        Continuous ι ∧
        (∀ g : FreeGroup (Fin N), (ι (toProL g)).1 = magnusMap N ℓ g) ∧
        (∀ x y : ProLCompletion (FreeGroup (Fin N)) ℓ,
          (ι (proLMul x y)).1 = ncMul (ι x).1 (ι y).1) ∧
        Function.Injective ι ∧
        IsCompact (Set.range ι) ∧
        IsTotallyDisconnected (Set.range ι) ∧
        (Subtype.val '' Set.range ι = closure (Set.range (magnusMap N ℓ))) ∧
        interior (Set.range ι) = ∅ ∧
        ¬ IsOpen (Set.range ι) ∧
        (∃ h : NCSeries N ℚ_[ℓ], IsGroupLike h ∧
          ¬ NcGroupClosure
            {y : NCSeries N ℚ_[ℓ] |
              ∃ (x : ProLCompletion (FreeGroup (Fin N)) ℓ) (c : ℚ_[ℓ]),
                y = ncExp (c • ncLog (ι x).1)} h) ∧
        (∃ L : NCSeries N ℚ_[ℓ], IsPrimitive L ∧ L ∈ CompletedFreeLie N ℓ ∧
          ¬ NcAlgClosure (Set.range (fun x => ncLog (ι x).1)) L) ∧
        CompletedFreeLie N ℓ ⊆
          closure {L : NCSeries N ℚ_[ℓ] |
            ∃ (x : ProLCompletion (FreeGroup (Fin N)) ℓ) (k : ℕ),
              L = ((ℓ : ℚ_[ℓ]) ^ (-(k : ℤ))) • ncLog (ι x).1} := by
  intro ℓ _ N hN
  let ι : ProLCompletion (FreeGroup (Fin N)) ℓ → ↥(ProUnip N ℓ) :=
    fun x => ⟨iotaRaw N ℓ x, iotaRaw_isGroupLike x⟩
  have hcont : Continuous ι := Continuous.subtype_mk iotaRaw_continuous _
  have htoProL : ∀ g : FreeGroup (Fin N), (ι (toProL g)).1 = magnusMap N ℓ g :=
    fun g => iotaRaw_toProL g
  have hmul : ∀ x y, (ι (proLMul x y)).1 = ncMul (ι x).1 (ι y).1 :=
    fun x y => iotaRaw_proLMul x y
  have hinj : Function.Injective ι := fun x y h => iotaRaw_injective (congrArg Subtype.val h)
  have _ : CompactSpace (ProLCompletion (FreeGroup (Fin N)) ℓ) :=
    proL_compactSpace (FreeGroup (Fin N))
  have hcomp : IsCompact (Set.range ι) := isCompact_range hcont
  have htd : IsTotallyDisconnected (Set.range ι) :=
    isTotallyDisconnected_of_totallyDisconnectedSpace _
  have huniq : ∀ ι' : ProLCompletion (FreeGroup (Fin N)) ℓ → ↥(ProUnip N ℓ),
      Continuous ι' →
      (∀ g : FreeGroup (Fin N), (ι' (toProL g)).1 = magnusMap N ℓ g) → ι' = ι := by
    intro ι' hcont' hg'
    refine (denseRange_toProL (FreeGroup (Fin N)) (ℓ := ℓ)).equalizer hcont' hcont ?_
    funext g
    exact Subtype.ext ((hg' g).trans (htoProL g).symm)
  have hcl : Subtype.val '' Set.range ι = closure (Set.range (magnusMap N ℓ)) := by
    have hval_range : Subtype.val '' Set.range ι = Set.range (iotaRaw N ℓ) := by
      ext f; simp [ι]
    rw [hval_range]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have hsub : Set.range (toProL (G := FreeGroup (Fin N)) (ℓ := ℓ)) ⊆
          (iotaRaw N ℓ) ⁻¹' closure (Set.range (magnusMap N ℓ)) := by
        rintro _ ⟨g, rfl⟩
        exact subset_closure ⟨g, (iotaRaw_toProL g).symm⟩
      have hcl' := closure_minimal hsub (isClosed_closure.preimage iotaRaw_continuous)
      rw [(denseRange_toProL (FreeGroup (Fin N)) (ℓ := ℓ)).closure_eq] at hcl'
      exact hcl' (Set.mem_univ x)
    · have hclosed : IsClosed (Set.range (iotaRaw N ℓ)) :=
        (isCompact_range iotaRaw_continuous).isClosed
      refine closure_minimal ?_ hclosed
      rintro _ ⟨g, rfl⟩
      exact ⟨toProL g, iotaRaw_toProL g⟩
  have hint : interior (Set.range ι) = ∅ := interior_range_iota_empty hN ι (fun _ => rfl)
  have hnot_open : ¬ IsOpen (Set.range ι) := by
    intro hopen
    rw [hopen.interior_eq] at hint
    have hmem : ι (proLOne (FreeGroup (Fin N)) ℓ) ∈ Set.range ι := ⟨proLOne _ _, rfl⟩
    rw [hint] at hmem
    exact hmem
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  have hL_mem : witnessL (N := N) (ℓ := ℓ) i₀ i₁ ∈ CompletedFreeLie N ℓ :=
    witnessL_mem_completedFreeLie hne
  have hL_prim : IsPrimitive (witnessL (N := N) (ℓ := ℓ) i₀ i₁) :=
    completedFreeLie_isPrimitive hL_mem
  have hQ2 : ∃ h : NCSeries N ℚ_[ℓ], IsGroupLike h ∧
      ¬ NcGroupClosure
        {y : NCSeries N ℚ_[ℓ] |
          ∃ (x : ProLCompletion (FreeGroup (Fin N)) ℓ) (c : ℚ_[ℓ]),
            y = ncExp (c • ncLog (ι x).1)} h := by
    refine ⟨ncExp (witnessL i₀ i₁), isGroupLike_ncExp hL_prim, fun hmem => ?_⟩
    have hquad := (ncGroupClosure_hasQuadGrowth (fun y hy => by
      rcases hy with ⟨x, c, rfl⟩
      exact ⟨ncExp_nil _,
        hasQuadGrowth_ncExp_smul_ncLog (iotaRaw_isGroupLike x).1 (iotaRaw_norm_le_one x) c⟩)
      hmem).2
    exact not_hasQuadGrowth_ncExp_witnessL hne hquad
  have hQ3_alg : ∃ L : NCSeries N ℚ_[ℓ], IsPrimitive L ∧ L ∈ CompletedFreeLie N ℓ ∧
      ¬ NcAlgClosure (Set.range (fun x => ncLog (ι x).1)) L := by
    refine ⟨witnessL i₀ i₁, hL_prim, hL_mem, fun hmem => ?_⟩
    have hquad := ncAlgClosure_hasQuadGrowth (fun y hy => by
      rcases hy with ⟨x, rfl⟩
      exact hasQuadGrowth_ncLog_of_le_one (iotaRaw_isGroupLike x).1 (iotaRaw_norm_le_one x)) hmem
    exact not_hasQuadGrowth_witnessL hne hquad
  have hQ3_top := completedFreeLie_subset_closure_inv_ell ι (fun _ => rfl)
  exact ⟨ι, huniq, hcont, htoProL, hmul, hinj, hcomp, htd, hcl, hint, hnot_open,
    hQ2, hQ3_alg, hQ3_top⟩

end TopologicalDensity

end MO486397Proof

theorem OMA.solution : type_of% @OMA.S_mo_486397.main :=
  MO486397Proof.main_proof
