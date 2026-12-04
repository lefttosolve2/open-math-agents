import OMAReductions.R_OeisA77408_conjecture_R2

open OeisA77408

def OMA.aux_dgt (n i : ℕ) : ℕ := n / 3 ^ i % 3

def OMA.aux_car (x y i : ℕ) : ℕ := (x % 3 ^ i + y % 3 ^ i) / 3 ^ i

theorem OMA.aux_dgt_lt (n i : ℕ) : OMA.aux_dgt n i < 3 := Nat.mod_lt _ (by norm_num)

theorem OMA.aux_car_zero (x y : ℕ) : OMA.aux_car x y 0 = 0 := by
  simp [OMA.aux_car, Nat.mod_one]

theorem OMA.aux_car_le (x y i : ℕ) : OMA.aux_car x y i ≤ 1 := by
  have hP : 0 < 3 ^ i := by positivity
  have h1 : x % 3 ^ i < 3 ^ i := Nat.mod_lt _ hP
  have h2 : y % 3 ^ i < 3 ^ i := Nat.mod_lt _ hP
  have : (x % 3 ^ i + y % 3 ^ i) / 3 ^ i < 2 := by
    rw [Nat.div_lt_iff_lt_mul hP]; omega
  unfold OMA.aux_car; omega

theorem OMA.aux_add_div (x y i : ℕ) : (x + y) / 3 ^ i = x / 3 ^ i + y / 3 ^ i + OMA.aux_car x y i := by
  have hP : 0 < 3 ^ i := by positivity
  have hx := Nat.div_add_mod x (3 ^ i)
  have hy := Nat.div_add_mod y (3 ^ i)
  have e : x + y = (x % 3 ^ i + y % 3 ^ i) + 3 ^ i * (x / 3 ^ i + y / 3 ^ i) := by
    rw [Nat.mul_add]; omega
  unfold OMA.aux_car
  conv_lhs => rw [e]
  rw [Nat.add_mul_div_left _ _ hP]
  omega

theorem OMA.aux_add_dgt (x y i : ℕ) : OMA.aux_dgt (x + y) i = (OMA.aux_dgt x i + OMA.aux_dgt y i + OMA.aux_car x y i) % 3 := by
  unfold OMA.aux_dgt
  rw [OMA.aux_add_div]
  omega

theorem OMA.aux_car_succ (x y i : ℕ) : OMA.aux_car x y (i + 1) = (OMA.aux_dgt x i + OMA.aux_dgt y i + OMA.aux_car x y i) / 3 := by
  have hP : 0 < 3 ^ i := by positivity
  unfold OMA.aux_car OMA.aux_dgt
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ, pow_succ, ← Nat.div_div_eq_div_mul]
  have e : x % 3 ^ i + 3 ^ i * (x / 3 ^ i % 3) + (y % 3 ^ i + 3 ^ i * (y / 3 ^ i % 3)) =
      (x % 3 ^ i + y % 3 ^ i) + 3 ^ i * (x / 3 ^ i % 3 + y / 3 ^ i % 3) := by
    rw [Nat.mul_add]; omega
  rw [e, Nat.add_mul_div_left _ _ hP]
  congr 1
  omega

theorem OMA.aux_dgt_getD (n i : ℕ) : (Nat.digits 3 n).getD i 0 = OMA.aux_dgt n i :=
  Nat.getD_digits n i (by norm_num)

theorem OMA.aux_ofDigits_dgt : ∀ (l : List ℕ), (∀ d ∈ l, d < 3) → ∀ i : ℕ,
    OMA.aux_dgt (Nat.ofDigits 3 l) i = l.getD i 0 := by
  intro l
  induction l with
  | nil => intro _ i; simp [OMA.aux_dgt, Nat.ofDigits]
  | cons d t ih =>
    intro h i
    have hd : d < 3 := h d (by simp)
    have ht : ∀ e ∈ t, e < 3 := fun e he => h e (by simp [he])
    rw [Nat.ofDigits_cons]
    cases i with
    | zero =>
      simp only [OMA.aux_dgt, pow_zero, Nat.div_one, List.getD_cons_zero]
      omega
    | succ i =>
      have := ih ht i
      simp only [List.getD_cons_succ]
      rw [← this]
      unfold OMA.aux_dgt
      rw [pow_succ, mul_comm (3 ^ i) 3, ← Nat.div_div_eq_div_mul]
      congr 2
      omega

theorem OMA.aux_rev_dgt (m i : ℕ) (hi : i < (Nat.digits 3 m).length) :
    OMA.aux_dgt (revBase 3 m) i = OMA.aux_dgt m ((Nat.digits 3 m).length - 1 - i) := by
  unfold revBase
  rw [OMA.aux_ofDigits_dgt _ (fun d hd => Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)),
    List.getD_reverse _ hi, OMA.aux_dgt_getD]

theorem OMA.aux_rev_lt (m : ℕ) : revBase 3 m < 3 ^ (Nat.digits 3 m).length := by
  unfold revBase
  have := Nat.ofDigits_lt_base_pow_length (b := 3) (l := (Nat.digits 3 m).reverse) (by norm_num)
    (fun d hd => Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd))
  simpa using this

theorem OMA.aux_pal_dgt (n : ℕ) (hp : IsBasePalindrome 3 n) (i : ℕ) (hi : i < (Nat.digits 3 n).length) :
    OMA.aux_dgt n i = OMA.aux_dgt n ((Nat.digits 3 n).length - 1 - i) := by
  unfold IsBasePalindrome at hp
  have h : OMA.aux_dgt n i = OMA.aux_dgt (revBase 3 n) i := by rw [← hp]
  rw [h, OMA.aux_rev_dgt n i hi]

theorem OMA.aux_dgt_pal (n : ℕ)
    (h : ∀ i < (Nat.digits 3 n).length, OMA.aux_dgt n i = OMA.aux_dgt n ((Nat.digits 3 n).length - 1 - i)) :
    IsBasePalindrome 3 n := by
  unfold IsBasePalindrome revBase
  have hrev : (Nat.digits 3 n).reverse = Nat.digits 3 n := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    rw [List.getElem_reverse]
    have e1 : (Nat.digits 3 n)[i]'h2 = OMA.aux_dgt n i := by
      rw [← OMA.aux_dgt_getD, List.getD_eq_getElem _ _ h2]
    have hj : (Nat.digits 3 n).length - 1 - i < (Nat.digits 3 n).length := by omega
    have e2 : (Nat.digits 3 n)[(Nat.digits 3 n).length - 1 - i]'hj =
        OMA.aux_dgt n ((Nat.digits 3 n).length - 1 - i) := by
      rw [← OMA.aux_dgt_getD, List.getD_eq_getElem _ _ hj]
    rw [e1, e2]
    exact (h i h2).symm
  rw [hrev, Nat.ofDigits_digits]

theorem OMA.aux_dgt_zero_of_lt (n i : ℕ) (h : n < 3 ^ i) : OMA.aux_dgt n i = 0 := by
  unfold OMA.aux_dgt
  rw [Nat.div_eq_of_lt h]

theorem OMA.aux_step_arith (x d p1 p2 g e carj carLj sj sLj : ℕ) (hx : x < 3) (hd : d < 3)
    (hp1 : p1 < 3) (hp2 : p2 < 3) (hg : g ≤ 1) (he : e ≤ 1)
    (hcp : p1 + p2 = 0 ∨ p1 + p2 = 4) (h1 : carj = (p1 + p2 + g) / 3)
    (h2 : carLj = (d + x + e) / 3) (h3 : sj = (x + d + carj) % 3)
    (h4 : sLj = (p2 + p1 + carLj) % 3) (h5 : sj = sLj) : x + d = 0 ∨ x + d = 4 := by
  subst h1 h2 h3 h4
  interval_cases x <;> interval_cases d <;> interval_cases g <;> interval_cases e <;>
    rcases hcp with h | h <;> omega

theorem OMA.aux_core_grow (m r s L : ℕ) (hs : s = m + r) (hmL : m < 3 ^ L) (hrL : r < 3 ^ L)
    (hr : ∀ i < L, OMA.aux_dgt r i = OMA.aux_dgt m (L - 1 - i)) (hs1 : 3 ^ L ≤ s)
    (hpal : ∀ i < L + 1, OMA.aux_dgt s i = OMA.aux_dgt s (L - i)) :
    ∀ i < L, OMA.aux_dgt m i = OMA.aux_dgt m (L - 1 - i) := by
  have hcL : OMA.aux_car m r L = 1 := by
    have h := OMA.aux_add_div m r L
    rw [← hs, Nat.div_eq_of_lt hmL, Nat.div_eq_of_lt hrL] at h
    have h2 : s / 3 ^ L = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    omega
  have hsL : OMA.aux_dgt s L = 1 := by
    rw [hs, OMA.aux_add_dgt, OMA.aux_dgt_zero_of_lt m L hmL, OMA.aux_dgt_zero_of_lt r L hrL, hcL]
  have F1 : ∀ i < L, OMA.aux_dgt s i = (OMA.aux_dgt m i + OMA.aux_dgt m (L - 1 - i) + OMA.aux_car m r i) % 3 := by
    intro i hi
    rw [hs, OMA.aux_add_dgt, hr i hi]
  have F2 : ∀ i < L, OMA.aux_car m r (i + 1) = (OMA.aux_dgt m i + OMA.aux_dgt m (L - 1 - i) + OMA.aux_car m r i) / 3 := by
    intro i hi
    rw [OMA.aux_car_succ, hr i hi]
  have key : ∀ j, j < L → OMA.aux_dgt m j + OMA.aux_dgt m (L - 1 - j) = 0 ∨ OMA.aux_dgt m j + OMA.aux_dgt m (L - 1 - j) = 4 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have b1 := OMA.aux_dgt_lt m j
      have b2 := OMA.aux_dgt_lt m (L - 1 - j)
      have hk' := OMA.aux_car_le m r (L - 1 - j)
      have hcar' : OMA.aux_car m r (L - j) = (OMA.aux_dgt m (L - 1 - j) + OMA.aux_dgt m j + OMA.aux_car m r (L - 1 - j)) / 3 := by
        have := F2 (L - 1 - j) (by omega)
        have e1 : L - 1 - j + 1 = L - j := by omega
        have e2 : L - 1 - (L - 1 - j) = j := by omega
        rw [e1, e2] at this
        exact this
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        have hp := hpal 0 (by omega)
        have e0 : L - 0 = L := Nat.sub_zero L
        rw [e0] at hp hcar'
        have A := F1 0 hj
        rw [OMA.aux_car_zero] at A
        omega
      · have hprev := ih (j - 1) (by omega) (by omega)
        have b3 := OMA.aux_dgt_lt m (j - 1)
        have b4 := OMA.aux_dgt_lt m (L - 1 - (j - 1))
        have hkj : OMA.aux_car m r j = (OMA.aux_dgt m (j - 1) + OMA.aux_dgt m (L - 1 - (j - 1)) + OMA.aux_car m r (j - 1)) / 3 := by
          have := F2 (j - 1) (by omega)
          have e1 : j - 1 + 1 = j := by omega
          rw [e1] at this
          exact this
        have hk1 := OMA.aux_car_le m r (j - 1)
        have hp := hpal j (by omega)
        have A := F1 j hj
        have B := F1 (L - j) (by omega)
        have e3 : L - 1 - (L - j) = j - 1 := by omega
        rw [e3] at B
        have hx : OMA.aux_dgt m (L - j) = OMA.aux_dgt m (L - 1 - (j - 1)) := by
          have e4 : L - j = L - 1 - (j - 1) := by omega
          rw [e4]
        rw [hx] at B
        exact OMA.aux_step_arith _ _ _ _ _ _ _ _ _ _ b1 b2 b3 b4 hk1 hk' hprev hkj hcar' A B hp
  intro i hi
  have := key i hi
  have b1 := OMA.aux_dgt_lt m i
  have b2 := OMA.aux_dgt_lt m (L - 1 - i)
  omega

theorem OMA.aux_grow : ∀ m : ℕ, 0 < m → IsBasePalindrome 3 (m + revBase 3 m) →
    (Nat.digits 3 m).length < (Nat.digits 3 (m + revBase 3 m)).length →
    IsBasePalindrome 3 m := by
  intro m hm hp hlen
  have hmL : m < 3 ^ (Nat.digits 3 m).length := Nat.lt_base_pow_length_digits (by norm_num)
  have hrL := OMA.aux_rev_lt m
  have hs_lt : m + revBase 3 m < 3 ^ (Nat.digits 3 (m + revBase 3 m)).length :=
    Nat.lt_base_pow_length_digits (by norm_num)
  have hs_ge := Nat.base_pow_length_digits_le 3 (m + revBase 3 m) (by norm_num) (by omega)
  have hLs : (Nat.digits 3 (m + revBase 3 m)).length = (Nat.digits 3 m).length + 1 := by
    have h1 : 3 ^ (Nat.digits 3 (m + revBase 3 m)).length < 3 ^ ((Nat.digits 3 m).length + 2) := by
      have : 3 ^ ((Nat.digits 3 m).length + 2) = 9 * 3 ^ (Nat.digits 3 m).length := by ring
      omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp h1
    omega
  have hs1 : 3 ^ (Nat.digits 3 m).length ≤ m + revBase 3 m := by
    rw [hLs, pow_succ] at hs_ge
    omega
  apply OMA.aux_dgt_pal
  apply OMA.aux_core_grow m (revBase 3 m) (m + revBase 3 m) _ rfl hmL hrL (fun i hi => OMA.aux_rev_dgt m i hi) hs1
  intro i hi
  have := OMA.aux_pal_dgt _ hp i (by omega)
  rw [hLs] at this
  have e : (Nat.digits 3 m).length + 1 - 1 - i = (Nat.digits 3 m).length - i := by omega
  rw [e] at this
  exact this

theorem OMA.solution : OMA.R_OeisA77408_conjecture_R2.H2 := OMA.aux_grow
