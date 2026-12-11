import OMAStatements.S_mo_384359

namespace OMA.P_mo_384359

open OMA.S_mo_384359

/-! ### Part 1: Finite integer sums and Cauchy products -/

private def sumInt : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | n + 1, f => sumInt n f + f (n + 1)

private def cauchyInt (f g : Nat → Int) (N : Nat) : Int :=
  sumInt N (fun k => f k * g (N - k))

private theorem sumInt_zero (N : Nat) : sumInt N (fun _ => (0 : Int)) = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp [sumInt, ih]

private theorem sumGaussInt_re (N : Nat) (f : Nat → GaussInt) :
    (sumGaussInt N f).re = sumInt N (fun k => (f k).re) := by
  induction N with
  | zero => rfl
  | succ n ih => simp [sumGaussInt, GaussInt.add, sumInt, ih]

private theorem sumGaussInt_im (N : Nat) (f : Nat → GaussInt) :
    (sumGaussInt N f).im = sumInt N (fun k => (f k).im) := by
  induction N with
  | zero => rfl
  | succ n ih => simp [sumGaussInt, GaussInt.add, sumInt, ih]

private theorem sumInt_add (N : Nat) (f g : Nat → Int) :
    sumInt N (fun k => f k + g k) = sumInt N f + sumInt N g := by
  induction N with
  | zero => rfl
  | succ n ih => simp [sumInt, ih]; omega

private theorem sumInt_sub (N : Nat) (f g : Nat → Int) :
    sumInt N (fun k => f k - g k) = sumInt N f - sumInt N g := by
  induction N with
  | zero => rfl
  | succ n ih => simp [sumInt, ih]; omega

private theorem sumInt_neg (N : Nat) (f : Nat → Int) :
    sumInt N (fun k => -f k) = -sumInt N f := by
  induction N with
  | zero => rfl
  | succ n ih => simp [sumInt, ih]; omega

private theorem sumInt_congr {N : Nat} {f g : Nat → Int} (h : ∀ k, k ≤ N → f k = g k) :
    sumInt N f = sumInt N g := by
  induction N with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun k hk => h k (Nat.le_succ_of_le hk)), h (n + 1) (Nat.le_refl _)]

private theorem sumInt_succ_left (N : Nat) (f : Nat → Int) :
    sumInt (N + 1) f = f 0 + sumInt N (fun k => f (k + 1)) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change sumInt (n + 1) f + f (n + 2) = f 0 + (sumInt n (fun k => f (k + 1)) + f (n + 2))
    rw [ih]
    omega

private theorem sumInt_reverse (N : Nat) (f : Nat → Int) :
    sumInt N (fun k => f (N - k)) = sumInt N f := by
  induction N generalizing f with
  | zero => rfl
  | succ n ih =>
    have h1 : sumInt n (fun k => f (n + 1 - k)) = sumInt n (fun k => f (n - k + 1)) := by
      apply sumInt_congr
      intro k hk
      have : n + 1 - k = n - k + 1 := by omega
      rw [this]
    change sumInt n (fun k => f (n + 1 - k)) + f (n + 1 - (n + 1)) = sumInt (n + 1) f
    rw [Nat.sub_self, h1, ih (fun j => f (j + 1)), sumInt_succ_left]
    omega

private theorem cauchyInt_comm (f g : Nat → Int) (N : Nat) :
    cauchyInt f g N = cauchyInt g f N := by
  unfold cauchyInt
  rw [← sumInt_reverse N (fun k => f k * g (N - k))]
  apply sumInt_congr
  intro k hk
  have : N - (N - k) = k := by omega
  rw [this, Int.mul_comm]

private theorem cauchyInt_add_left (f₁ f₂ g : Nat → Int) (N : Nat) :
    cauchyInt (fun k => f₁ k + f₂ k) g N = cauchyInt f₁ g N + cauchyInt f₂ g N := by
  unfold cauchyInt
  rw [← sumInt_add]
  apply sumInt_congr
  intro k _
  exact Int.add_mul (f₁ k) (f₂ k) (g (N - k))

private theorem cauchyInt_add_right (f g₁ g₂ : Nat → Int) (N : Nat) :
    cauchyInt f (fun k => g₁ k + g₂ k) N = cauchyInt f g₁ N + cauchyInt f g₂ N := by
  unfold cauchyInt
  rw [← sumInt_add]
  apply sumInt_congr
  intro k _
  exact Int.mul_add (f k) (g₁ (N - k)) (g₂ (N - k))

private theorem cauchyInt_sub_left (f₁ f₂ g : Nat → Int) (N : Nat) :
    cauchyInt (fun k => f₁ k - f₂ k) g N = cauchyInt f₁ g N - cauchyInt f₂ g N := by
  unfold cauchyInt
  rw [← sumInt_sub]
  apply sumInt_congr
  intro k _
  exact Int.sub_mul (f₁ k) (f₂ k) (g (N - k))

private theorem cauchyInt_sub_right (f g₁ g₂ : Nat → Int) (N : Nat) :
    cauchyInt f (fun k => g₁ k - g₂ k) N = cauchyInt f g₁ N - cauchyInt f g₂ N := by
  unfold cauchyInt
  rw [← sumInt_sub]
  apply sumInt_congr
  intro k _
  exact Int.mul_sub (f k) (g₁ (N - k)) (g₂ (N - k))

/-! ### Part 2: List counting, Nodup bijections, and range properties -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    rwa [Int.neg_mul_neg] at h'

private theorem nodup_filter {α : Type} (p : α → Bool) {L : List α} (h : L.Nodup) :
    (L.filter p).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hnd := List.nodup_cons.mp h
    cases hp : p a
    · simp only [List.filter_cons, hp]
      exact ih hnd.2
    · simp only [List.filter_cons, hp]
      refine List.nodup_cons.mpr ⟨?_, ih hnd.2⟩
      intro hmem
      exact hnd.1 (List.mem_filter.mp hmem).1

private theorem list_filter_partition {α : Type} (L : List α) (p : α → Bool) :
    L.length = (L.filter p).length + (L.filter (fun x => !p x)).length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases h : p a <;> simp [h, ih] <;> omega

private theorem list_map_parity_sum (L : List Int) :
    (L.map (fun n => if n % 2 = 0 then (1 : Int) else -1)).sum =
      ((L.filter (fun n => decide (n % 2 = 0))).length : Int) -
      ((L.filter (fun n => !decide (n % 2 = 0))).length : Int) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    by_cases h : a % 2 = 0
    · simp [h, ih]; omega
    · simp [h, ih]; omega

private theorem list_filter_filter {α : Type} (L : List α) (p q : α → Bool) :
    (L.filter p).filter q = L.filter (fun x => p x && q x) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq, ih]

private theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ (L₁ L₂ : List α), L₁.Nodup → (∀ x, x ∈ L₁ → x ∈ L₂) → L₁.length ≤ L₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, L₂, hnd, hsub => by
    have hnd_cons := List.nodup_cons.mp hnd
    have ha : a ∈ L₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x, x ∈ t → x ∈ L₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd_cons.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := nodup_length_le t (L₂.erase a) hnd_cons.2 hsub'
    have herase : (L₂.erase a).length + 1 = L₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < L₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem nodup_map_on {α β : Type} {L : List α} {f : α → β}
    (hinj : ∀ x, x ∈ L → ∀ y, y ∈ L → f x = f y → x = y) (hnd : L.Nodup) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hcons := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy) hcons.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
    have heq : b = a := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hba
    exact hcons.1 (heq ▸ hb)

private theorem nodup_bijection_length {α β : Type} [DecidableEq α] [DecidableEq β]
    {L₁ : List α} {L₂ : List β} (h₁ : L₁.Nodup) (h₂ : L₂.Nodup)
    (f : α → β) (g : β → α)
    (hf : ∀ a, a ∈ L₁ → f a ∈ L₂ ∧ g (f a) = a)
    (hg : ∀ b, b ∈ L₂ → g b ∈ L₁ ∧ f (g b) = b) :
    L₁.length = L₂.length := by
  have hmap₁ : (L₁.map f).Nodup := by
    refine nodup_map_on ?_ h₁
    intro x hx y hy hxy
    have hgx := (hf x hx).2
    have hgy := (hf y hy).2
    rw [← hgx, ← hgy, hxy]
  have hmap₂ : (L₂.map g).Nodup := by
    refine nodup_map_on ?_ h₂
    intro x hx y hy hxy
    have hfx := (hg x hx).2
    have hfy := (hg y hy).2
    rw [← hfx, ← hfy, hxy]
  have hle₁ : L₁.length ≤ L₂.length := by
    rw [← List.length_map (f := f)]
    apply nodup_length_le _ _ hmap₁
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact (hf x hx).1
  have hle₂ : L₂.length ≤ L₁.length := by
    rw [← List.length_map (f := g)]
    apply nodup_length_le _ _ hmap₂
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact (hg y hy).1
  omega

private theorem mem_intRange {k : Nat} {n : Int} :
    n ∈ intRange k ↔ -(k : Int) ≤ n ∧ n ≤ (k : Int) := by
  unfold intRange
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(n + (k : Int)).toNat, ?_, ?_⟩
    · rw [List.mem_range]; omega
    · omega

private theorem nodup_intRange (k : Nat) : (intRange k).Nodup := by
  unfold intRange
  refine nodup_map_on ?_ List.nodup_range
  intro a _ b _ h
  omega

private theorem sq_bound {n : Int} {k : Nat} (h : n * n ≤ (k : Int)) :
    -(k : Int) ≤ n ∧ n ≤ (k : Int) := by
  by_cases hn : 0 ≤ n
  · constructor
    · omega
    · by_cases h0 : n = 0
      · omega
      · have h1 : 1 ≤ n := by omega
        have h2 : n ≤ n * n := by
          have := Int.mul_le_mul_of_nonneg_right h1 hn
          simpa using this
        omega
  · constructor
    · have h1 : 1 ≤ -n := by omega
      have h2 : -n ≤ (-n) * (-n) := by
        have := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ -n)
        simpa using this
      have h3 : (-n) * (-n) = n * n := by
        rw [Int.neg_mul_neg]
      omega
    · omega

/-! ### Part 3: Even and odd square counts and exact half-difference -/

private def evenSqCount (k : Nat) : Int :=
  (((intRange k).filter (fun n => decide (n * n = (k : Int)) && decide (n % 2 = 0))).length : Int)

private def oddSqCount (k : Nat) : Int :=
  (((intRange k).filter (fun n => decide (n * n = (k : Int)) && !decide (n % 2 = 0))).length : Int)

private theorem thetaHalfCoeff_eq (k : Nat) :
    thetaHalfCoeff k = evenSqCount k + oddSqCount k := by
  unfold thetaHalfCoeff evenSqCount oddSqCount
  have h := list_filter_partition ((intRange k).filter (fun n => decide (n * n = (k : Int))))
    (fun n => decide (n % 2 = 0))
  rw [list_filter_filter, list_filter_filter] at h
  omega

private theorem thetaHalfShiftCoeff_eq (k : Nat) :
    thetaHalfShiftCoeff k = evenSqCount k - oddSqCount k := by
  unfold thetaHalfShiftCoeff evenSqCount oddSqCount
  rw [list_map_parity_sum, list_filter_filter, list_filter_filter]

private theorem half_diff_exact (k : Nat) :
    thetaHalfCoeff k - thetaHalfShiftCoeff k = 2 * oddSqCount k := by
  rw [thetaHalfCoeff_eq, thetaHalfShiftCoeff_eq]
  omega

private theorem half_diff_div2 (k : Nat) :
    (thetaHalfCoeff k - thetaHalfShiftCoeff k) / 2 = oddSqCount k := by
  rw [half_diff_exact]
  omega

private theorem thetaDoubleCoeff_eq_evenSqCount (k : Nat) :
    thetaDoubleCoeff k = evenSqCount k := by
  unfold thetaDoubleCoeff evenSqCount
  congr 1
  apply nodup_bijection_length
    (nodup_filter _ (nodup_intRange k))
    (nodup_filter _ (nodup_intRange k))
    (fun n => 2 * n) (fun u => u / 2)
  · intro n hn
    rw [List.mem_filter] at hn
    have hsq : 4 * (n * n) = (k : Int) := of_decide_eq_true hn.2
    have hsq2 : (2 * n) * (2 * n) = (k : Int) := by
      have h42 : (2 : Int) * 2 = 4 := rfl
      have : (2 * n) * (2 * n) = 4 * (n * n) := by
        rw [Int.mul_assoc, Int.mul_left_comm n 2 n, ← Int.mul_assoc, h42]
      omega
    have hbd := sq_bound (n := 2 * n) (k := k) (by omega)
    refine ⟨?_, by omega⟩
    rw [List.mem_filter, mem_intRange]
    exact ⟨hbd, by simp [hsq2]⟩
  · intro u hu
    rw [List.mem_filter] at hu
    have hu_and := Bool.and_eq_true_iff.mp hu.2
    have hsq : u * u = (k : Int) := of_decide_eq_true hu_and.1
    have hev : u % 2 = 0 := of_decide_eq_true hu_and.2
    have hu2 : 2 * (u / 2) = u := by omega
    have h4 : 4 * ((u / 2) * (u / 2)) = (k : Int) := by
      have h42 : (2 : Int) * 2 = 4 := rfl
      have : (2 * (u / 2)) * (2 * (u / 2)) = 4 * ((u / 2) * (u / 2)) := by
        rw [Int.mul_assoc, Int.mul_left_comm (u / 2) 2 (u / 2), ← Int.mul_assoc, h42]
      rw [← this, hu2, hsq]
    have hbd := sq_bound (n := u / 2) (k := k) (by
      have hnn : 0 ≤ (u / 2) * (u / 2) := int_sq_nonneg (u / 2)
      omega)
    refine ⟨?_, hu2⟩
    rw [List.mem_filter, mem_intRange]
    exact ⟨hbd, by simp [h4]⟩

/-! ### Part 4: Pair lists, range enlargement, and Cauchy product as pair count -/

private def pairList (N : Nat) : List (Int × Int) :=
  (intRange N).flatMap (fun u => (intRange N).map (fun v => (u, v)))

private theorem mem_pairList {N : Nat} {p : Int × Int} :
    p ∈ pairList N ↔ (-(N : Int) ≤ p.1 ∧ p.1 ≤ (N : Int)) ∧ (-(N : Int) ≤ p.2 ∧ p.2 ≤ (N : Int)) := by
  unfold pairList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨u, hu, hp⟩
    rw [List.mem_map] at hp
    rcases hp with ⟨v, hv, rfl⟩
    exact ⟨mem_intRange.mp hu, mem_intRange.mp hv⟩
  · rintro ⟨h1, h2⟩
    refine ⟨p.1, mem_intRange.mpr h1, ?_⟩
    rw [List.mem_map]
    exact ⟨p.2, mem_intRange.mpr h2, rfl⟩

private theorem nodup_append {α : Type} {L₁ L₂ : List α}
    (h₁ : L₁.Nodup) (h₂ : L₂.Nodup) (hdisj : ∀ x, x ∈ L₁ → x ∉ L₂) :
    (L₁ ++ L₂).Nodup := by
  induction L₁ with
  | nil => exact h₂
  | cons a t ih =>
    have hcons := List.nodup_cons.mp h₁
    simp only [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hcons.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with ht | h2
    · exact hcons.1 ht
    · exact hdisj a (List.mem_cons_self ..) h2

private theorem nodup_product {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap (fun x => ys.map (fun y => (x, y)))).Nodup := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have hcons := List.nodup_cons.mp hx
    simp only [List.flatMap_cons]
    apply nodup_append
    · refine nodup_map_on ?_ hy
      intro y₁ _ y₂ _ h
      exact (Prod.mk.inj h).2
    · exact ih hcons.2
    · intro p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨y₁, _, rfl⟩
      rcases List.mem_flatMap.mp hp2 with ⟨b, hb, hbp⟩
      rcases List.mem_map.mp hbp with ⟨y₂, _, h⟩
      have heq : b = a := (Prod.mk.inj h).1
      exact hcons.1 (heq ▸ hb)

private theorem nodup_pairList (N : Nat) : (pairList N).Nodup :=
  nodup_product (nodup_intRange N) (nodup_intRange N)

private theorem filter_map_pair_length {α β : Type} (a : α) (ys : List β)
    (p : α → Bool) (q : β → Bool) :
    ((ys.map (fun y => (a, y))).filter (fun z => p z.1 && q z.2)).length =
      if p a then (ys.filter q).length else 0 := by
  induction ys with
  | nil => cases p a <;> simp
  | cons b s ih =>
    cases hp : p a
    · simp only [hp, List.map_cons, List.filter_cons, Bool.false_and] at ih ⊢
      exact ih
    · simp only [hp, List.map_cons, List.filter_cons, Bool.true_and, ↓reduceIte] at ih ⊢
      cases hq : q b
      · simp [ih]
      · simp [ih]

private theorem filter_pairList_length {α β : Type} (xs : List α) (ys : List β)
    (p : α → Bool) (q : β → Bool) :
    ((xs.flatMap (fun x => ys.map (fun y => (x, y)))).filter (fun z => p z.1 && q z.2)).length =
      (xs.filter p).length * (ys.filter q).length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons]
    rw [filter_map_pair_length, ih]
    cases hp : p a
    · simp
    · simp only [↓reduceIte, List.length_cons, Nat.succ_mul]
      omega

private theorem sumInt_filter_partition {α : Type} (L : List α) (g : α → Int) (P : α → Bool) (N : Nat) :
    sumInt N (fun k => ((L.filter (fun x => decide (g x = (k : Int)) && P x)).length : Int)) =
      ((L.filter (fun x => decide (0 ≤ g x ∧ g x ≤ (N : Int)) && P x)).length : Int) := by
  induction N with
  | zero =>
    simp only [sumInt]
    congr 1
    apply congrArg List.length
    apply List.filter_congr
    intro x _
    by_cases h : g x = 0
    · simp [h]
    · have h' : ¬(0 ≤ g x ∧ g x ≤ 0) := by omega
      simp [h, h']
  | succ n ih =>
    simp only [sumInt]
    rw [ih]
    have hpart := list_filter_partition
      (L.filter (fun x => decide (0 ≤ g x ∧ g x ≤ ((n + 1 : Nat) : Int)) && P x))
      (fun x => decide (g x = ((n + 1 : Nat) : Int)))
    rw [list_filter_filter, list_filter_filter] at hpart
    have hf1 : L.filter (fun x =>
        (decide (0 ≤ g x ∧ g x ≤ ((n + 1 : Nat) : Int)) && P x) && decide (g x = ((n + 1 : Nat) : Int))) =
        L.filter (fun x => decide (g x = ((n + 1 : Nat) : Int)) && P x) := by
      apply List.filter_congr
      intro x _
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨_, hP⟩, hgx⟩; exact ⟨hgx, hP⟩
      · rintro ⟨hgx, hP⟩; exact ⟨⟨by omega, hP⟩, hgx⟩
    have hf2 : L.filter (fun x =>
        (decide (0 ≤ g x ∧ g x ≤ ((n + 1 : Nat) : Int)) && P x) && !decide (g x = ((n + 1 : Nat) : Int))) =
        L.filter (fun x => decide (0 ≤ g x ∧ g x ≤ (n : Int)) && P x) := by
      apply List.filter_congr
      intro x _
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      constructor
      · rintro ⟨⟨hbd, hP⟩, hne⟩; exact ⟨by omega, hP⟩
      · rintro ⟨hbd, hP⟩; exact ⟨⟨by omega, hP⟩, by omega⟩
    rw [hf1, hf2] at hpart
    omega

private theorem range_enlarge_count (c : Nat) (hc : 1 ≤ c) (P : Int → Bool) {k N : Nat} (hk : k ≤ N) :
    ((intRange k).filter (fun n => decide ((c : Int) * (n * n) = (k : Int)) && P n)).length =
    ((intRange N).filter (fun n => decide ((c : Int) * (n * n) = (k : Int)) && P n)).length := by
  apply nodup_bijection_length
    (nodup_filter _ (nodup_intRange k))
    (nodup_filter _ (nodup_intRange N))
    (fun n => n) (fun n => n)
  · intro n hn
    rw [List.mem_filter] at hn
    refine ⟨?_, rfl⟩
    rw [List.mem_filter, mem_intRange]
    have hbd := mem_intRange.mp hn.1
    exact ⟨by omega, hn.2⟩
  · intro n hn
    rw [List.mem_filter] at hn
    refine ⟨?_, rfl⟩
    rw [List.mem_filter, mem_intRange]
    have hand := Bool.and_eq_true_iff.mp hn.2
    have hsq : (c : Int) * (n * n) = (k : Int) := of_decide_eq_true hand.1
    have hle : n * n ≤ (k : Int) := by
      have hnn : 0 ≤ n * n := int_sq_nonneg n
      have hc1 : (1 : Int) ≤ (c : Int) := by omega
      have := Int.mul_le_mul_of_nonneg_right hc1 hnn
      simp at this
      omega
    exact ⟨sq_bound hle, hn.2⟩

private theorem cauchy_eq_pair_count (c : Nat) (hc : 1 ≤ c) (P Q : Int → Bool) (N : Nat) :
    cauchyInt
      (fun k => (((intRange k).filter (fun n => decide ((c : Int) * (n * n) = (k : Int)) && P n)).length : Int))
      (fun k => (((intRange k).filter (fun n => decide ((c : Int) * (n * n) = (k : Int)) && Q n)).length : Int))
      N =
    (((pairList N).filter (fun p =>
      decide ((c : Int) * (p.1 * p.1) + (c : Int) * (p.2 * p.2) = (N : Int)) && P p.1 && Q p.2)).length : Int) := by
  unfold cauchyInt
  have h1 : sumInt N (fun k =>
      (((intRange k).filter (fun n => decide ((c : Int) * (n * n) = (k : Int)) && P n)).length : Int) *
      (((intRange (N - k)).filter (fun n => decide ((c : Int) * (n * n) = ((N - k : Nat) : Int)) && Q n)).length : Int)) =
      sumInt N (fun k =>
        (((pairList N).filter (fun p =>
          decide ((c : Int) * (p.1 * p.1) = (k : Int)) &&
          (decide ((c : Int) * (p.1 * p.1) + (c : Int) * (p.2 * p.2) = (N : Int)) && P p.1 && Q p.2))).length : Int)) := by
    apply sumInt_congr
    intro k hk
    rw [range_enlarge_count c hc P hk, range_enlarge_count c hc Q (Nat.sub_le N k)]
    have hmul : (((intRange N).filter (fun n => decide ((c : Int) * (n * n) = (k : Int)) && P n)).length : Int) *
        (((intRange N).filter (fun n => decide ((c : Int) * (n * n) = ((N - k : Nat) : Int)) && Q n)).length : Int) =
        ((((intRange N).filter (fun n => decide ((c : Int) * (n * n) = (k : Int)) && P n)).length *
          ((intRange N).filter (fun n => decide ((c : Int) * (n * n) = ((N - k : Nat) : Int)) && Q n)).length : Nat) : Int) := by
      exact (Int.natCast_mul _ _).symm
    rw [hmul, ← filter_pairList_length]
    congr 1
    apply congrArg List.length
    apply List.filter_congr
    intro p _
    cases hP : P p.1
    · simp
    · cases hQ : Q p.2
      · simp
      · simp only [Bool.and_true]
        by_cases h1 : (c : Int) * (p.1 * p.1) = (k : Int)
        · by_cases h2 : (c : Int) * (p.2 * p.2) = ((N - k : Nat) : Int)
          · have h3 : (k : Int) + ((N - k : Nat) : Int) = (N : Int) := by omega
            simp [h1, h2, h3]
          · have h3 : ¬((k : Int) + (c : Int) * (p.2 * p.2) = (N : Int)) := by omega
            simp [h1, h2, h3]
        · simp [h1]
  rw [h1, sumInt_filter_partition]
  congr 1
  apply congrArg List.length
  apply List.filter_congr
  intro p _
  cases hP : P p.1
  · simp
  · cases hQ : Q p.2
    · simp
    · simp only [Bool.and_true]
      by_cases hsum : (c : Int) * (p.1 * p.1) + (c : Int) * (p.2 * p.2) = (N : Int)
      · have hnn1 : 0 ≤ (c : Int) * (p.1 * p.1) := Int.mul_nonneg (by omega) (int_sq_nonneg p.1)
        have hnn2 : 0 ≤ (c : Int) * (p.2 * p.2) := Int.mul_nonneg (by omega) (int_sq_nonneg p.2)
        have hbd : 0 ≤ (c : Int) * (p.1 * p.1) ∧ (c : Int) * (p.1 * p.1) ≤ (N : Int) := by omega
        simp [hsum, hbd]
      · simp [hsum]

/-! ### Part 5: The parity-split bijection `(m, n) ↔ (m + n, m - n)` on `ℤ²` -/

private def evenThetaCoeff (k : Nat) : Int :=
  (((intRange k).filter (fun n => decide (2 * (n * n) = (k : Int)) && decide (n % 2 = 0))).length : Int)

private def oddThetaCoeff (k : Nat) : Int :=
  (((intRange k).filter (fun n => decide (2 * (n * n) = (k : Int)) && !decide (n % 2 = 0))).length : Int)

private theorem thetaCoeff_eq (k : Nat) :
    thetaCoeff k = evenThetaCoeff k + oddThetaCoeff k := by
  unfold thetaCoeff evenThetaCoeff oddThetaCoeff
  have h := list_filter_partition ((intRange k).filter (fun n => decide (2 * (n * n) = (k : Int))))
    (fun n => decide (n % 2 = 0))
  rw [list_filter_filter, list_filter_filter] at h
  omega

private theorem thetaShiftCoeff_eq (k : Nat) :
    thetaShiftCoeff k = evenThetaCoeff k - oddThetaCoeff k := by
  unfold thetaShiftCoeff evenThetaCoeff oddThetaCoeff
  rw [list_map_parity_sum, list_filter_filter, list_filter_filter]

private theorem two_sq_sum_identity (m n : Int) :
    (m + n) * (m + n) + (m - n) * (m - n) = 2 * (m * m) + 2 * (n * n) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm n m]
  omega

private theorem half_sq_sum_identity {u v : Int} (hpar : u % 2 = v % 2) :
    2 * (((u + v) / 2) * ((u + v) / 2)) + 2 * (((u - v) / 2) * ((u - v) / 2)) = u * u + v * v := by
  let m := (u + v) / 2
  let n := (u - v) / 2
  have hu : m + n = u := by omega
  have hv : m - n = v := by omega
  have h := two_sq_sum_identity m n
  rw [hu, hv] at h
  exact h.symm

private theorem evenSq_cauchy_eq (N : Nat) :
    cauchyInt evenSqCount evenSqCount N =
      cauchyInt evenThetaCoeff evenThetaCoeff N + cauchyInt oddThetaCoeff oddThetaCoeff N := by
  have hL : cauchyInt evenSqCount evenSqCount N =
      (((pairList N).filter (fun p =>
        decide ((1 : Int) * (p.1 * p.1) + (1 : Int) * (p.2 * p.2) = (N : Int)) &&
        decide (p.1 % 2 = 0) && decide (p.2 % 2 = 0))).length : Int) := by
    have h := cauchy_eq_pair_count 1 (Nat.le_refl 1) (fun n => decide (n % 2 = 0)) (fun n => decide (n % 2 = 0)) N
    have hfun : (fun k => (((intRange k).filter (fun n => decide (((1 : Nat) : Int) * (n * n) = (k : Int)) && decide (n % 2 = 0))).length : Int)) = evenSqCount := by
      funext k; simp [evenSqCount]
    rw [hfun] at h
    exact h
  have hE : cauchyInt evenThetaCoeff evenThetaCoeff N =
      (((pairList N).filter (fun p =>
        decide ((2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int)) &&
        decide (p.1 % 2 = 0) && decide (p.2 % 2 = 0))).length : Int) := by
    exact cauchy_eq_pair_count 2 (by decide) (fun n => decide (n % 2 = 0)) (fun n => decide (n % 2 = 0)) N
  have hO : cauchyInt oddThetaCoeff oddThetaCoeff N =
      (((pairList N).filter (fun p =>
        decide ((2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int)) &&
        !decide (p.1 % 2 = 0) && !decide (p.2 % 2 = 0))).length : Int) := by
    exact cauchy_eq_pair_count 2 (by decide) (fun n => !decide (n % 2 = 0)) (fun n => !decide (n % 2 = 0)) N
  have hR_part := list_filter_partition
    ((pairList N).filter (fun p =>
      decide ((2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int)) &&
      decide ((p.1 + p.2) % 2 = 0)))
    (fun p => decide (p.1 % 2 = 0))
  rw [list_filter_filter, list_filter_filter] at hR_part
  have hR1 : (pairList N).filter (fun p =>
      (decide ((2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int)) &&
        decide ((p.1 + p.2) % 2 = 0)) && decide (p.1 % 2 = 0)) =
      (pairList N).filter (fun p =>
        decide ((2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int)) &&
        decide (p.1 % 2 = 0) && decide (p.2 % 2 = 0)) := by
    apply List.filter_congr
    intro p _
    by_cases h1 : (2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int) <;>
    by_cases h2 : p.1 % 2 = 0 <;> by_cases h3 : p.2 % 2 = 0 <;> simp [h1, h2, h3] <;> omega
  have hR2 : (pairList N).filter (fun p =>
      (decide ((2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int)) &&
        decide ((p.1 + p.2) % 2 = 0)) && !decide (p.1 % 2 = 0)) =
      (pairList N).filter (fun p =>
        decide ((2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int)) &&
        !decide (p.1 % 2 = 0) && !decide (p.2 % 2 = 0)) := by
    apply List.filter_congr
    intro p _
    by_cases h1 : (2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int) <;>
    by_cases h2 : p.1 % 2 = 0 <;> by_cases h3 : p.2 % 2 = 0 <;> simp [h1, h2, h3] <;> omega
  rw [hR1, hR2] at hR_part
  rw [hL, hE, hO]
  have hbij : ((pairList N).filter (fun p =>
        decide ((1 : Int) * (p.1 * p.1) + (1 : Int) * (p.2 * p.2) = (N : Int)) &&
        decide (p.1 % 2 = 0) && decide (p.2 % 2 = 0))).length =
      ((pairList N).filter (fun p =>
        decide ((2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int)) &&
        decide ((p.1 + p.2) % 2 = 0))).length := by
    apply nodup_bijection_length
      (nodup_filter _ (nodup_pairList N))
      (nodup_filter _ (nodup_pairList N))
      (fun p => ((p.1 + p.2) / 2, (p.1 - p.2) / 2))
      (fun q => (q.1 + q.2, q.1 - q.2))
    · intro p hp
      rw [List.mem_filter] at hp
      have hcond := hp.2
      simp only [Bool.and_eq_true, decide_eq_true_eq, Int.one_mul] at hcond
      rcases hcond with ⟨⟨hsq, hp1⟩, hp2⟩
      have hpar : p.1 % 2 = p.2 % 2 := by omega
      have hsq' : 2 * (((p.1 + p.2) / 2) * ((p.1 + p.2) / 2)) +
          2 * (((p.1 - p.2) / 2) * ((p.1 - p.2) / 2)) = (N : Int) := by
        rw [half_sq_sum_identity hpar, hsq]
      have hnn1 : 0 ≤ ((p.1 + p.2) / 2) * ((p.1 + p.2) / 2) := int_sq_nonneg _
      have hnn2 : 0 ≤ ((p.1 - p.2) / 2) * ((p.1 - p.2) / 2) := int_sq_nonneg _
      have hb1 := sq_bound (n := (p.1 + p.2) / 2) (k := N) (by omega)
      have hb2 := sq_bound (n := (p.1 - p.2) / 2) (k := N) (by omega)
      refine ⟨?_, ?_⟩
      · rw [List.mem_filter, mem_pairList]
        refine ⟨⟨hb1, hb2⟩, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hsq', by omega⟩
      · ext <;> dsimp <;> omega
    · intro q hq
      rw [List.mem_filter] at hq
      have hcond := hq.2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hsq, hpar⟩
      have hsq' : (q.1 + q.2) * (q.1 + q.2) + (q.1 - q.2) * (q.1 - q.2) = (N : Int) := by
        rw [two_sq_sum_identity, hsq]
      have hnn1 : 0 ≤ (q.1 + q.2) * (q.1 + q.2) := int_sq_nonneg _
      have hnn2 : 0 ≤ (q.1 - q.2) * (q.1 - q.2) := int_sq_nonneg _
      have hb1 := sq_bound (n := q.1 + q.2) (k := N) (by omega)
      have hb2 := sq_bound (n := q.1 - q.2) (k := N) (by omega)
      refine ⟨?_, ?_⟩
      · rw [List.mem_filter, mem_pairList]
        refine ⟨⟨hb1, hb2⟩, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, Int.one_mul]
        exact ⟨⟨hsq', by omega⟩, by omega⟩
      · ext <;> dsimp <;> omega
  omega

private theorem oddSq_cauchy_eq (N : Nat) :
    cauchyInt oddSqCount oddSqCount N =
      cauchyInt evenThetaCoeff oddThetaCoeff N + cauchyInt oddThetaCoeff evenThetaCoeff N := by
  have hL : cauchyInt oddSqCount oddSqCount N =
      (((pairList N).filter (fun p =>
        decide ((1 : Int) * (p.1 * p.1) + (1 : Int) * (p.2 * p.2) = (N : Int)) &&
        !decide (p.1 % 2 = 0) && !decide (p.2 % 2 = 0))).length : Int) := by
    have h := cauchy_eq_pair_count 1 (Nat.le_refl 1) (fun n => !decide (n % 2 = 0)) (fun n => !decide (n % 2 = 0)) N
    have hfun : (fun k => (((intRange k).filter (fun n => decide (((1 : Nat) : Int) * (n * n) = (k : Int)) && !decide (n % 2 = 0))).length : Int)) = oddSqCount := by
      funext k; simp [oddSqCount]
    rw [hfun] at h
    exact h
  have hEO : cauchyInt evenThetaCoeff oddThetaCoeff N =
      (((pairList N).filter (fun p =>
        decide ((2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int)) &&
        decide (p.1 % 2 = 0) && !decide (p.2 % 2 = 0))).length : Int) := by
    exact cauchy_eq_pair_count 2 (by decide) (fun n => decide (n % 2 = 0)) (fun n => !decide (n % 2 = 0)) N
  have hOE : cauchyInt oddThetaCoeff evenThetaCoeff N =
      (((pairList N).filter (fun p =>
        decide ((2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int)) &&
        !decide (p.1 % 2 = 0) && decide (p.2 % 2 = 0))).length : Int) := by
    exact cauchy_eq_pair_count 2 (by decide) (fun n => !decide (n % 2 = 0)) (fun n => decide (n % 2 = 0)) N
  have hR_part := list_filter_partition
    ((pairList N).filter (fun p =>
      decide ((2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int)) &&
      !decide ((p.1 + p.2) % 2 = 0)))
    (fun p => decide (p.1 % 2 = 0))
  rw [list_filter_filter, list_filter_filter] at hR_part
  have hR1 : (pairList N).filter (fun p =>
      (decide ((2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int)) &&
        !decide ((p.1 + p.2) % 2 = 0)) && decide (p.1 % 2 = 0)) =
      (pairList N).filter (fun p =>
        decide ((2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int)) &&
        decide (p.1 % 2 = 0) && !decide (p.2 % 2 = 0)) := by
    apply List.filter_congr
    intro p _
    by_cases h1 : (2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int) <;>
    by_cases h2 : p.1 % 2 = 0 <;> by_cases h3 : p.2 % 2 = 0 <;> simp [h1, h2, h3] <;> omega
  have hR2 : (pairList N).filter (fun p =>
      (decide ((2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int)) &&
        !decide ((p.1 + p.2) % 2 = 0)) && !decide (p.1 % 2 = 0)) =
      (pairList N).filter (fun p =>
        decide ((2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int)) &&
        !decide (p.1 % 2 = 0) && decide (p.2 % 2 = 0)) := by
    apply List.filter_congr
    intro p _
    by_cases h1 : (2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int) <;>
    by_cases h2 : p.1 % 2 = 0 <;> by_cases h3 : p.2 % 2 = 0 <;> simp [h1, h2, h3] <;> omega
  rw [hR1, hR2] at hR_part
  rw [hL, hEO, hOE]
  have hbij : ((pairList N).filter (fun p =>
        decide ((1 : Int) * (p.1 * p.1) + (1 : Int) * (p.2 * p.2) = (N : Int)) &&
        !decide (p.1 % 2 = 0) && !decide (p.2 % 2 = 0))).length =
      ((pairList N).filter (fun p =>
        decide ((2 : Int) * (p.1 * p.1) + (2 : Int) * (p.2 * p.2) = (N : Int)) &&
        !decide ((p.1 + p.2) % 2 = 0))).length := by
    apply nodup_bijection_length
      (nodup_filter _ (nodup_pairList N))
      (nodup_filter _ (nodup_pairList N))
      (fun p => ((p.1 + p.2) / 2, (p.1 - p.2) / 2))
      (fun q => (q.1 + q.2, q.1 - q.2))
    · intro p hp
      rw [List.mem_filter] at hp
      have hcond := hp.2
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Int.one_mul] at hcond
      rcases hcond with ⟨⟨hsq, hp1⟩, hp2⟩
      have hpar : p.1 % 2 = p.2 % 2 := by omega
      have hsq' : 2 * (((p.1 + p.2) / 2) * ((p.1 + p.2) / 2)) +
          2 * (((p.1 - p.2) / 2) * ((p.1 - p.2) / 2)) = (N : Int) := by
        rw [half_sq_sum_identity hpar, hsq]
      have hnn1 : 0 ≤ ((p.1 + p.2) / 2) * ((p.1 + p.2) / 2) := int_sq_nonneg _
      have hnn2 : 0 ≤ ((p.1 - p.2) / 2) * ((p.1 - p.2) / 2) := int_sq_nonneg _
      have hb1 := sq_bound (n := (p.1 + p.2) / 2) (k := N) (by omega)
      have hb2 := sq_bound (n := (p.1 - p.2) / 2) (k := N) (by omega)
      refine ⟨?_, ?_⟩
      · rw [List.mem_filter, mem_pairList]
        refine ⟨⟨hb1, hb2⟩, ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
        exact ⟨hsq', by omega⟩
      · ext <;> dsimp <;> omega
    · intro q hq
      rw [List.mem_filter] at hq
      have hcond := hq.2
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hcond
      rcases hcond with ⟨hsq, hpar⟩
      have hsq' : (q.1 + q.2) * (q.1 + q.2) + (q.1 - q.2) * (q.1 - q.2) = (N : Int) := by
        rw [two_sq_sum_identity, hsq]
      have hnn1 : 0 ≤ (q.1 + q.2) * (q.1 + q.2) := int_sq_nonneg _
      have hnn2 : 0 ≤ (q.1 - q.2) * (q.1 - q.2) := int_sq_nonneg _
      have hb1 := sq_bound (n := q.1 + q.2) (k := N) (by omega)
      have hb2 := sq_bound (n := q.1 - q.2) (k := N) (by omega)
      refine ⟨?_, ?_⟩
      · rw [List.mem_filter, mem_pairList]
        refine ⟨⟨hb1, hb2⟩, ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Int.one_mul]
        exact ⟨⟨hsq', by omega⟩, by omega⟩
      · ext <;> dsimp <;> omega
  omega

private theorem thetaSq_cauchy_eq (N : Nat) :
    cauchyInt thetaCoeff thetaCoeff N =
      cauchyInt evenSqCount evenSqCount N + cauchyInt oddSqCount oddSqCount N := by
  have h1 : cauchyInt thetaCoeff thetaCoeff N =
      cauchyInt (fun k => evenThetaCoeff k + oddThetaCoeff k)
        (fun k => evenThetaCoeff k + oddThetaCoeff k) N := by
    unfold cauchyInt
    apply sumInt_congr
    intro k _
    rw [thetaCoeff_eq, thetaCoeff_eq]
  rw [h1, cauchyInt_add_left, cauchyInt_add_right, cauchyInt_add_right,
      evenSq_cauchy_eq, oddSq_cauchy_eq]
  omega

private theorem thetaShiftSq_cauchy_eq (N : Nat) :
    cauchyInt thetaShiftCoeff thetaShiftCoeff N =
      cauchyInt evenSqCount evenSqCount N - cauchyInt oddSqCount oddSqCount N := by
  have h1 : cauchyInt thetaShiftCoeff thetaShiftCoeff N =
      cauchyInt (fun k => evenThetaCoeff k - oddThetaCoeff k)
        (fun k => evenThetaCoeff k - oddThetaCoeff k) N := by
    unfold cauchyInt
    apply sumInt_congr
    intro k _
    rw [thetaShiftCoeff_eq, thetaShiftCoeff_eq]
  rw [h1, cauchyInt_sub_left, cauchyInt_sub_right, cauchyInt_sub_right,
      evenSq_cauchy_eq, oddSq_cauchy_eq]
  omega

/-! ### Part 6: Assembling the Gaussian integer series identities -/

private theorem GPlus_eq (k : Nat) : GPlus k = ⟨evenSqCount k, oddSqCount k⟩ := by
  unfold GPlus
  rw [thetaDoubleCoeff_eq_evenSqCount, half_diff_div2]

private theorem GMinus_eq (k : Nat) : GMinus k = ⟨evenSqCount k, -oddSqCount k⟩ := by
  unfold GMinus
  rw [thetaDoubleCoeff_eq_evenSqCount, half_diff_div2]

private theorem GPlus_mul_GMinus (N : Nat) :
    cauchyMul GPlus GMinus N = cauchyMul thetaSeries thetaSeries N := by
  cases hL : cauchyMul GPlus GMinus N with
  | mk lre lim =>
  cases hR : cauchyMul thetaSeries thetaSeries N with
  | mk rre rim =>
  have hre : lre = rre := by
    have hl : lre = (cauchyMul GPlus GMinus N).re := by rw [hL]
    have hr : rre = (cauchyMul thetaSeries thetaSeries N).re := by rw [hR]
    rw [hl, hr]
    unfold cauchyMul
    rw [sumGaussInt_re, sumGaussInt_re]
    have h1 : sumInt N (fun k => (GaussInt.mul (GPlus k) (GMinus (N - k))).re) =
        cauchyInt evenSqCount evenSqCount N + cauchyInt oddSqCount oddSqCount N := by
      unfold cauchyInt
      rw [← sumInt_add]
      apply sumInt_congr
      intro k _
      rw [GPlus_eq, GMinus_eq]
      simp [GaussInt.mul, Int.mul_neg]
    have h2 : sumInt N (fun k => (GaussInt.mul (thetaSeries k) (thetaSeries (N - k))).re) =
        cauchyInt thetaCoeff thetaCoeff N := by
      unfold cauchyInt
      apply sumInt_congr
      intro k _
      simp [thetaSeries, GaussInt.ofInt, GaussInt.mul]
    rw [h1, h2, thetaSq_cauchy_eq]
  have him : lim = rim := by
    have hl : lim = (cauchyMul GPlus GMinus N).im := by rw [hL]
    have hr : rim = (cauchyMul thetaSeries thetaSeries N).im := by rw [hR]
    rw [hl, hr]
    unfold cauchyMul
    rw [sumGaussInt_im, sumGaussInt_im]
    have h1 : sumInt N (fun k => (GaussInt.mul (GPlus k) (GMinus (N - k))).im) =
        cauchyInt oddSqCount evenSqCount N - cauchyInt evenSqCount oddSqCount N := by
      unfold cauchyInt
      rw [← sumInt_sub]
      apply sumInt_congr
      intro k _
      rw [GPlus_eq, GMinus_eq]
      simp [GaussInt.mul, Int.mul_neg]
      omega
    have h2 : sumInt N (fun k => (GaussInt.mul (thetaSeries k) (thetaSeries (N - k))).im) = 0 := by
      rw [← sumInt_zero N]
      apply sumInt_congr
      intro k _
      simp [thetaSeries, GaussInt.ofInt, GaussInt.mul]
    rw [h1, h2, cauchyInt_comm oddSqCount evenSqCount N]
    omega
  rw [hre, him]

private theorem GPlus_sq_add_GMinus_sq (N : Nat) :
    GaussInt.add (cauchyMul GPlus GPlus N) (cauchyMul GMinus GMinus N) =
      GaussInt.smul 2 (cauchyMul thetaShiftSeries thetaShiftSeries N) := by
  cases hL : GaussInt.add (cauchyMul GPlus GPlus N) (cauchyMul GMinus GMinus N) with
  | mk lre lim =>
  cases hR : GaussInt.smul 2 (cauchyMul thetaShiftSeries thetaShiftSeries N) with
  | mk rre rim =>
  have hre : lre = rre := by
    have hl : lre = (GaussInt.add (cauchyMul GPlus GPlus N) (cauchyMul GMinus GMinus N)).re := by rw [hL]
    have hr : rre = (GaussInt.smul 2 (cauchyMul thetaShiftSeries thetaShiftSeries N)).re := by rw [hR]
    rw [hl, hr]
    simp only [GaussInt.add, GaussInt.smul, cauchyMul, sumGaussInt_re]
    have h1 : sumInt N (fun k => (GaussInt.mul (GPlus k) (GPlus (N - k))).re) =
        cauchyInt evenSqCount evenSqCount N - cauchyInt oddSqCount oddSqCount N := by
      unfold cauchyInt
      rw [← sumInt_sub]
      apply sumInt_congr
      intro k _
      rw [GPlus_eq, GPlus_eq]
      simp [GaussInt.mul]
    have h2 : sumInt N (fun k => (GaussInt.mul (GMinus k) (GMinus (N - k))).re) =
        cauchyInt evenSqCount evenSqCount N - cauchyInt oddSqCount oddSqCount N := by
      unfold cauchyInt
      rw [← sumInt_sub]
      apply sumInt_congr
      intro k _
      rw [GMinus_eq, GMinus_eq]
      simp [GaussInt.mul, Int.neg_mul_neg]
    have h3 : sumInt N (fun k => (GaussInt.mul (thetaShiftSeries k) (thetaShiftSeries (N - k))).re) =
        cauchyInt thetaShiftCoeff thetaShiftCoeff N := by
      unfold cauchyInt
      apply sumInt_congr
      intro k _
      simp [thetaShiftSeries, GaussInt.ofInt, GaussInt.mul]
    rw [h1, h2, h3, thetaShiftSq_cauchy_eq]
    omega
  have him : lim = rim := by
    have hl : lim = (GaussInt.add (cauchyMul GPlus GPlus N) (cauchyMul GMinus GMinus N)).im := by rw [hL]
    have hr : rim = (GaussInt.smul 2 (cauchyMul thetaShiftSeries thetaShiftSeries N)).im := by rw [hR]
    rw [hl, hr]
    simp only [GaussInt.add, GaussInt.smul, cauchyMul, sumGaussInt_im]
    have h1 : sumInt N (fun k => (GaussInt.mul (GPlus k) (GPlus (N - k))).im) =
        cauchyInt evenSqCount oddSqCount N + cauchyInt oddSqCount evenSqCount N := by
      unfold cauchyInt
      rw [← sumInt_add]
      apply sumInt_congr
      intro k _
      rw [GPlus_eq, GPlus_eq]
      simp [GaussInt.mul]
    have h2 : sumInt N (fun k => (GaussInt.mul (GMinus k) (GMinus (N - k))).im) =
        -(cauchyInt evenSqCount oddSqCount N + cauchyInt oddSqCount evenSqCount N) := by
      unfold cauchyInt
      rw [← sumInt_add, ← sumInt_neg]
      apply sumInt_congr
      intro k _
      rw [GMinus_eq, GMinus_eq]
      simp [GaussInt.mul, Int.mul_neg, Int.neg_mul]
      omega
    have h3 : sumInt N (fun k => (GaussInt.mul (thetaShiftSeries k) (thetaShiftSeries (N - k))).im) = 0 := by
      rw [← sumInt_zero N]
      apply sumInt_congr
      intro k _
      simp [thetaShiftSeries, GaussInt.ofInt, GaussInt.mul]
    rw [h1, h2, h3]
    omega
  rw [hre, him]

private theorem thetaHalf_mul_thetaHalfShift (N : Nat) :
    cauchyMul thetaHalfSeries thetaHalfShiftSeries N =
      cauchyMul thetaShiftSeries thetaShiftSeries N := by
  cases hL : cauchyMul thetaHalfSeries thetaHalfShiftSeries N with
  | mk lre lim =>
  cases hR : cauchyMul thetaShiftSeries thetaShiftSeries N with
  | mk rre rim =>
  have hre : lre = rre := by
    have hl : lre = (cauchyMul thetaHalfSeries thetaHalfShiftSeries N).re := by rw [hL]
    have hr : rre = (cauchyMul thetaShiftSeries thetaShiftSeries N).re := by rw [hR]
    rw [hl, hr]
    unfold cauchyMul
    rw [sumGaussInt_re, sumGaussInt_re]
    have h1 : sumInt N (fun k => (GaussInt.mul (thetaHalfSeries k) (thetaHalfShiftSeries (N - k))).re) =
        cauchyInt (fun k => evenSqCount k + oddSqCount k)
          (fun k => evenSqCount k - oddSqCount k) N := by
      unfold cauchyInt
      apply sumInt_congr
      intro k _
      simp [thetaHalfSeries, thetaHalfShiftSeries, GaussInt.ofInt, GaussInt.mul,
            thetaHalfCoeff_eq, thetaHalfShiftCoeff_eq]
    have h2 : sumInt N (fun k => (GaussInt.mul (thetaShiftSeries k) (thetaShiftSeries (N - k))).re) =
        cauchyInt thetaShiftCoeff thetaShiftCoeff N := by
      unfold cauchyInt
      apply sumInt_congr
      intro k _
      simp [thetaShiftSeries, GaussInt.ofInt, GaussInt.mul]
    rw [h1, h2, cauchyInt_add_left, cauchyInt_sub_right, cauchyInt_sub_right,
        cauchyInt_comm oddSqCount evenSqCount N, thetaShiftSq_cauchy_eq]
    omega
  have him : lim = rim := by
    have hl : lim = (cauchyMul thetaHalfSeries thetaHalfShiftSeries N).im := by rw [hL]
    have hr : rim = (cauchyMul thetaShiftSeries thetaShiftSeries N).im := by rw [hR]
    rw [hl, hr]
    unfold cauchyMul
    rw [sumGaussInt_im, sumGaussInt_im]
    apply sumInt_congr
    intro k _
    simp [thetaHalfSeries, thetaHalfShiftSeries, thetaShiftSeries, GaussInt.ofInt, GaussInt.mul]
  rw [hre, him]

end OMA.P_mo_384359

theorem OMA.solution : type_of% @OMA.S_mo_384359.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [OMA.P_mo_384359.half_diff_exact]
    omega
  · exact OMA.P_mo_384359.GPlus_mul_GMinus
  · exact OMA.P_mo_384359.GPlus_sq_add_GMinus_sq
  · exact OMA.P_mo_384359.thetaHalf_mul_thetaHalfShift
  · intro h
    have h1 := congrArg (fun f => f 1) h
    revert h1
    decide
  · intro h
    have h1 := congrArg (fun f => f 1) h
    revert h1
    decide
  · intro h
    have h1 := congrArg (fun f => f 1) h
    revert h1
    decide
