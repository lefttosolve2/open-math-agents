import OMAReductions.R_OeisA77408_conjecture_R2

/-!
Proof of `OMA.R_OeisA77408_conjecture_R2.H1`: a base-3 reverse-and-add step of unchanged
digit length can produce a palindrome only when no column produces a carry.
-/

namespace OMA.R_OeisA77408_conjecture_R2

open OeisA77408

private lemma ofDigits_eq_sum_getD (b : ℕ) :
    ∀ l : List ℕ, Nat.ofDigits b l = ∑ i ∈ Finset.range l.length, l.getD i 0 * b ^ i
  | [] => by simp
  | x :: xs => by
    have ih := ofDigits_eq_sum_getD b xs
    rw [Nat.ofDigits_cons, List.length_cons, Finset.sum_range_succ', ih, Finset.mul_sum,
      add_comm x]
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, pow_succ']
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring

private lemma ofDigits_lt_pow (b : ℕ) (hb : 1 < b) :
    ∀ l : List ℕ, (∀ d ∈ l, d < b) → Nat.ofDigits b l < b ^ l.length
  | [], _ => by simp
  | x :: xs, hl => by
    have hx : x < b := hl x (by simp)
    have hxs : Nat.ofDigits b xs < b ^ xs.length :=
      ofDigits_lt_pow b hb xs (fun d hd => hl d (by simp [hd]))
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ']
    nlinarith

private lemma digits_sum_mod_eq {b : ℕ} (hb : 1 < b) (L : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < L, f i < b) (hg : ∀ i < L, g i < b)
    (heq : ∑ i ∈ Finset.range L, f i * b ^ i = ∑ i ∈ Finset.range L, g i * b ^ i) :
    ∀ i < L, f i = g i := by
  induction L generalizing f g with
  | zero => intro i hi; omega
  | succ L ih =>
    have factor (h : ℕ → ℕ) :
        ∑ i ∈ Finset.range (L + 1), h i * b ^ i =
          b * ∑ i ∈ Finset.range L, h (i + 1) * b ^ i + h 0 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ']
      ring
    rw [factor f, factor g] at heq
    have h0 : f 0 = g 0 := by
      have hmod := congrArg (· % b) heq
      rw [Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (hf 0 (by omega)), Nat.mod_eq_of_lt (hg 0 (by omega))] at hmod
      exact hmod
    have htail : ∑ i ∈ Finset.range L, f (i + 1) * b ^ i =
        ∑ i ∈ Finset.range L, g (i + 1) * b ^ i := by
      have hmul : b * ∑ i ∈ Finset.range L, f (i + 1) * b ^ i =
          b * ∑ i ∈ Finset.range L, g (i + 1) * b ^ i := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    have ih' := ih (fun i => f (i + 1)) (fun i => g (i + 1))
      (fun i hi => hf (i + 1) (by omega)) (fun i hi => hg (i + 1) (by omega)) htail
    intro i hi
    cases i with
    | zero => exact h0
    | succ i => exact ih' i (by omega)

private lemma ofDigits_append_zero (b : ℕ) :
    ∀ l : List ℕ, Nat.ofDigits b (l ++ [0]) = Nat.ofDigits b l
  | [] => by simp [Nat.ofDigits]
  | x :: xs => by
    rw [List.cons_append, Nat.ofDigits_cons, Nat.ofDigits_cons, ofDigits_append_zero b xs]

private lemma palindrome_digits_reverse {b n : ℕ} (hb : 1 < b) (hn : 0 < n)
    (hpal : IsBasePalindrome b n) :
    (Nat.digits b n).reverse = Nat.digits b n := by
  have hne : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  set l := (Nat.digits b n).reverse
  have hl_ne : l ≠ [] := List.reverse_ne_nil_iff.mpr hne
  have hl_lt : ∀ d ∈ l, d < b := fun d hd =>
    Nat.digits_lt_base hb (List.mem_reverse.mp hd)
  have hof : Nat.ofDigits b l = n := hpal.symm
  have hl_last : l.getLast hl_ne ≠ 0 := by
    intro hz
    have hcons : l.dropLast ++ [0] = l := by
      simpa [hz] using List.dropLast_append_getLast hl_ne
    have hl_len : l.length = l.dropLast.length + 1 := by
      have := congrArg List.length hcons
      simpa using this.symm
    have hlt1 : Nat.ofDigits b l = Nat.ofDigits b l.dropLast := by
      conv_lhs => rw [← hcons]
      exact ofDigits_append_zero b l.dropLast
    have hlt2 : n < b ^ l.dropLast.length := by
      rw [← hof, hlt1]
      exact ofDigits_lt_pow b hb l.dropLast (fun d hd =>
        hl_lt d (by rw [← hcons]; exact List.mem_append_left _ hd))
    have hpow : b ^ (Nat.digits b n).length ≤ b * n :=
      Nat.base_pow_length_digits_le b n hb hn.ne'
    have hlen_eq : (Nat.digits b n).length = l.dropLast.length + 1 := by
      simpa [l] using hl_len
    rw [hlen_eq, pow_succ'] at hpow
    have : b ^ l.dropLast.length ≤ n := Nat.le_of_mul_le_mul_left hpow (by omega)
    omega
  rw [← hof]
  exact (Nat.digits_ofDigits b hb l hl_lt (fun _ => hl_last)).symm

private lemma carry_decomp (b : ℕ) (s : ℕ → ℕ) :
    let c : ℕ → ℕ := Nat.rec 0 (fun i ci => (s i + ci) / b)
    let y : ℕ → ℕ := fun i => (s i + c i) % b
    ∀ k : ℕ, ∑ i ∈ Finset.range k, s i * b ^ i =
      (∑ i ∈ Finset.range k, y i * b ^ i) + c k * b ^ k := by
  intro c y k
  induction k with
  | zero => simp [c]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hc : c (k + 1) = (s k + c k) / b := rfl
    have hy : y k = (s k + c k) % b := rfl
    have hdiv : y k + b * c (k + 1) = s k + c k := by
      rw [hy, hc]
      exact Nat.mod_add_div (s k + c k) b
    calc
      (∑ i ∈ Finset.range k, y i * b ^ i) + c k * b ^ k + s k * b ^ k
        = (∑ i ∈ Finset.range k, y i * b ^ i) + (s k + c k) * b ^ k := by ring
      _ = (∑ i ∈ Finset.range k, y i * b ^ i) + (y k + b * c (k + 1)) * b ^ k := by rw [hdiv]
      _ = (∑ i ∈ Finset.range k, y i * b ^ i) + y k * b ^ k + c (k + 1) * b ^ (k + 1) := by
        rw [pow_succ']; ring

private lemma getD_reverse_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.reverse.getD i d = l.getD (l.length - 1 - i) d := by
  have hi' : i < l.reverse.length := by simpa using hi
  have hj : l.length - 1 - i < l.length := by omega
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj, List.getElem_reverse]

private theorem h1_proof : H1 := by
  intro m hm hpal hlen
  set L := (Nat.digits 3 m).length
  have hL : 0 < L := List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne')
  set N := m + revBase 3 m
  have hN : 0 < N := by omega
  have hb : (1 : ℕ) < 3 := by decide
  let d : ℕ → ℕ := fun i => (Nat.digits 3 m).getD i 0
  let r : ℕ → ℕ := fun i => (Nat.digits 3 m).reverse.getD i 0
  let s : ℕ → ℕ := fun i => d i + r i
  let y_N : ℕ → ℕ := fun i => (Nat.digits 3 N).getD i 0
  have hs_sym : ∀ i < L, s (L - 1 - i) = s i := by
    intro i hi
    have hj : L - 1 - i < L := by omega
    have hr1 : r i = d (L - 1 - i) := getD_reverse_eq (Nat.digits 3 m) 0 hi
    have hr2 : r (L - 1 - i) = d i := by
      have h := getD_reverse_eq (Nat.digits 3 m) 0 hj
      change r (L - 1 - i) = (Nat.digits 3 m).getD (L - 1 - (L - 1 - i)) 0 at h
      rw [show L - 1 - (L - 1 - i) = i by omega] at h
      exact h
    dsimp [s]
    omega
  have hm_sum : m = ∑ i ∈ Finset.range L, d i * 3 ^ i := by
    conv_lhs => rw [← Nat.ofDigits_digits 3 m]
    exact ofDigits_eq_sum_getD 3 (Nat.digits 3 m)
  have hr_sum : revBase 3 m = ∑ i ∈ Finset.range L, r i * 3 ^ i := by
    dsimp [revBase]
    rw [ofDigits_eq_sum_getD 3 (Nat.digits 3 m).reverse]
    simp [L, r]
  have hN_sum1 : N = ∑ i ∈ Finset.range L, s i * 3 ^ i := by
    dsimp [N, s]
    rw [add_comm m (revBase 3 m), hr_sum, hm_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hN_sum2 : N = ∑ i ∈ Finset.range L, y_N i * 3 ^ i := by
    conv_lhs => rw [← Nat.ofDigits_digits 3 N]
    rw [ofDigits_eq_sum_getD 3 (Nat.digits 3 N), hlen]
  let c : ℕ → ℕ := Nat.rec 0 (fun i ci => (s i + ci) / 3)
  let y : ℕ → ℕ := fun i => (s i + c i) % 3
  have hdecomp : N = (∑ i ∈ Finset.range L, y i * 3 ^ i) + c L * 3 ^ L := by
    rw [hN_sum1]
    exact carry_decomp 3 s L
  have hN_lt : N < 3 ^ L := by
    rw [← hlen]
    exact Nat.lt_base_pow_length_digits hb
  have hcL : c L = 0 := by
    rcases Nat.eq_zero_or_pos (c L) with hc0 | hc1
    · exact hc0
    · have : 3 ^ L ≤ N := by
        calc 3 ^ L = 1 * 3 ^ L := (one_mul _).symm
          _ ≤ c L * 3 ^ L := Nat.mul_le_mul_right _ hc1
          _ ≤ (∑ i ∈ Finset.range L, y i * 3 ^ i) + c L * 3 ^ L := Nat.le_add_left _ _
          _ = N := hdecomp.symm
      omega
  have hy_eq : ∀ i < L, y i = y_N i := by
    apply digits_sum_mod_eq hb L y y_N
    · intro i _; exact Nat.mod_lt _ (by decide)
    · intro i hi
      dsimp [y_N]
      have hiN : i < (Nat.digits 3 N).length := by omega
      rw [List.getD_eq_getElem _ _ hiN]
      exact Nat.digits_lt_base hb (List.getElem_mem hiN)
    · rw [← hN_sum2, hdecomp, hcL, zero_mul, add_zero]
  have hrevN : (Nat.digits 3 N).reverse = Nat.digits 3 N :=
    palindrome_digits_reverse hb hN hpal
  have hy_pal : ∀ i < L, y i = y (L - 1 - i) := by
    intro i hi
    have hj : L - 1 - i < L := by omega
    rw [hy_eq i hi, hy_eq (L - 1 - i) hj]
    dsimp [y_N]
    have hget := getD_reverse_eq (Nat.digits 3 N) 0 (by omega : i < (Nat.digits 3 N).length)
    rw [hrevN, hlen] at hget
    exact hget
  have hcarries : ∀ i : ℕ, 2 * i ≤ L → c i = 0 ∧ c (L - i) = 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨rfl, hcL⟩
    | succ i ih =>
      intro hle
      obtain ⟨hci, hcLi⟩ := ih (by omega)
      have hi : i < L := by omega
      have hj : L - 1 - i < L := by omega
      have hLi_eq : L - i = (L - 1 - i) + 1 := by omega
      have hstep : c (L - 1 - i + 1) = (s (L - 1 - i) + c (L - 1 - i)) / 3 := rfl
      rw [← hLi_eq, hcLi] at hstep
      have hlt3 : s (L - 1 - i) + c (L - 1 - i) < 3 := by
        rcases lt_or_ge (s (L - 1 - i) + c (L - 1 - i)) 3 with hlt | hge
        · exact hlt
        · have : 1 ≤ (s (L - 1 - i) + c (L - 1 - i)) / 3 := Nat.div_pos hge (by decide)
          omega
      rw [hs_sym i hi] at hlt3
      have hsi : s i < 3 := by omega
      have hci1 : c (i + 1) = 0 := by
        change (s i + c i) / 3 = 0
        rw [hci, add_zero]
        exact Nat.div_eq_of_lt hsi
      have hyi : y i = s i := by
        change (s i + c i) % 3 = s i
        rw [hci, add_zero]
        exact Nat.mod_eq_of_lt hsi
      have hyj : y (L - 1 - i) = s i + c (L - 1 - i) := by
        change (s (L - 1 - i) + c (L - 1 - i)) % 3 = s i + c (L - 1 - i)
        rw [hs_sym i hi]
        exact Nat.mod_eq_of_lt hlt3
      have hpal_i := hy_pal i hi
      rw [hyi, hyj] at hpal_i
      have hcj : c (L - 1 - i) = 0 := by omega
      rw [show L - (i + 1) = L - 1 - i by omega]
      exact ⟨hci1, hcj⟩
  intro i hi
  by_cases hhalf : 2 * i < L
  · have hcLi := (hcarries i (by omega)).2
    have hLi_eq : L - i = (L - 1 - i) + 1 := by omega
    have hstep : c (L - 1 - i + 1) = (s (L - 1 - i) + c (L - 1 - i)) / 3 := rfl
    rw [← hLi_eq, hcLi] at hstep
    have hlt3 : s (L - 1 - i) + c (L - 1 - i) < 3 := by
      rcases lt_or_ge (s (L - 1 - i) + c (L - 1 - i)) 3 with hlt | hge
      · exact hlt
      · have : 1 ≤ (s (L - 1 - i) + c (L - 1 - i)) / 3 := Nat.div_pos hge (by decide)
        omega
    rw [hs_sym i hi] at hlt3
    dsimp [s, d, r] at hlt3
    omega
  · set j := L - 1 - i
    have hj : j < L := by omega
    have hhalfj : 2 * j ≤ L := by omega
    have hLj : L - j = i + 1 := by omega
    have hcLj := (hcarries j hhalfj).2
    rw [hLj] at hcLj
    have hstep : c (i + 1) = (s i + c i) / 3 := rfl
    rw [hcLj] at hstep
    have hlt3 : s i + c i < 3 := by
      rcases lt_or_ge (s i + c i) 3 with hlt | hge
      · exact hlt
      · have : 1 ≤ (s i + c i) / 3 := Nat.div_pos hge (by decide)
        omega
    dsimp [s, d, r] at hlt3
    omega

end OMA.R_OeisA77408_conjecture_R2

theorem OMA.solution : OMA.R_OeisA77408_conjecture_R2.H1 :=
  OMA.R_OeisA77408_conjecture_R2.h1_proof
