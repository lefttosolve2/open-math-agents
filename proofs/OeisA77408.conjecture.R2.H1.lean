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

theorem OMA.aux_core_same (m r s L : ℕ) (hs : s = m + r) (hmL : m < 3 ^ L) (hrL : r < 3 ^ L)
    (hr : ∀ i < L, OMA.aux_dgt r i = OMA.aux_dgt m (L - 1 - i)) (hs1 : s < 3 ^ L)
    (hpal : ∀ i < L, OMA.aux_dgt s i = OMA.aux_dgt s (L - 1 - i)) :
    ∀ i < L, OMA.aux_dgt m i + OMA.aux_dgt m (L - 1 - i) < 3 := by
  have hcL : OMA.aux_car m r L = 0 := by
    have h := OMA.aux_add_div m r L
    rw [← hs, Nat.div_eq_of_lt hmL, Nat.div_eq_of_lt hrL, Nat.div_eq_of_lt hs1] at h
    omega
  have F1 : ∀ i < L, OMA.aux_dgt s i = (OMA.aux_dgt m i + OMA.aux_dgt m (L - 1 - i) + OMA.aux_car m r i) % 3 := by
    intro i hi
    rw [hs, OMA.aux_add_dgt, hr i hi]
  have F2 : ∀ i < L, OMA.aux_car m r (i + 1) = (OMA.aux_dgt m i + OMA.aux_dgt m (L - 1 - i) + OMA.aux_car m r i) / 3 := by
    intro i hi
    rw [OMA.aux_car_succ, hr i hi]
  have key : ∀ j, j ≤ L → OMA.aux_car m r j = 0 ∧ OMA.aux_car m r (L - j) = 0 ∧
      ∀ i < j, OMA.aux_dgt m i + OMA.aux_dgt m (L - 1 - i) < 3 := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨OMA.aux_car_zero m r, by rw [Nat.sub_zero]; exact hcL, fun i hi => by omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have b1 := OMA.aux_dgt_lt m j
      have b2 := OMA.aux_dgt_lt m (L - 1 - j)
      have hk' := OMA.aux_car_le m r (L - 1 - j)
      have hhigh : OMA.aux_car m r (L - j) = (OMA.aux_dgt m (L - 1 - j) + OMA.aux_dgt m j + OMA.aux_car m r (L - 1 - j)) / 3 := by
        have := F2 (L - 1 - j) (by omega)
        have e1 : L - 1 - j + 1 = L - j := by omega
        have e2 : L - 1 - (L - 1 - j) = j := by omega
        rw [e1, e2] at this
        exact this
      have hlow := F2 j (by omega)
      have hp := hpal j (by omega)
      rw [F1 j (by omega), F1 (L - 1 - j) (by omega)] at hp
      have e2 : L - 1 - (L - 1 - j) = j := by omega
      rw [e2] at hp
      have e5 : L - (j + 1) = L - 1 - j := by omega
      rw [h1] at hp hlow
      rw [h2] at hhigh
      refine ⟨by omega, by rw [e5]; omega, ?_⟩
      intro i hi
      rcases Nat.lt_or_ge i j with h | h
      · exact h3 i h
      · have : i = j := by omega
        rw [this]; omega
  intro i hi
  exact (key L le_rfl).2.2 i hi

theorem OMA.aux_same : ∀ m : ℕ, 0 < m → IsBasePalindrome 3 (m + revBase 3 m) →
    (Nat.digits 3 (m + revBase 3 m)).length = (Nat.digits 3 m).length →
    ∀ i < (Nat.digits 3 m).length,
      (Nat.digits 3 m).getD i 0 + (Nat.digits 3 m).reverse.getD i 0 < 3 := by
  intro m hm hp hlen i hi
  have hmL : m < 3 ^ (Nat.digits 3 m).length := Nat.lt_base_pow_length_digits (by norm_num)
  have hrL := OMA.aux_rev_lt m
  have hs_lt : m + revBase 3 m < 3 ^ (Nat.digits 3 m).length := by
    have := Nat.lt_base_pow_length_digits (b := 3) (m := m + revBase 3 m) (by norm_num)
    rw [hlen] at this
    exact this
  have hpal : ∀ i < (Nat.digits 3 m).length,
      OMA.aux_dgt (m + revBase 3 m) i = OMA.aux_dgt (m + revBase 3 m) ((Nat.digits 3 m).length - 1 - i) := by
    intro i hi
    have := OMA.aux_pal_dgt _ hp i (by omega)
    rw [hlen] at this
    exact this
  have := OMA.aux_core_same m (revBase 3 m) (m + revBase 3 m) _ rfl hmL hrL (fun i hi => OMA.aux_rev_dgt m i hi)
    hs_lt hpal i hi
  rw [List.getD_reverse _ hi, OMA.aux_dgt_getD, OMA.aux_dgt_getD]
  exact this

theorem OMA.solution : OMA.R_OeisA77408_conjecture_R2.H1 := OMA.aux_same
