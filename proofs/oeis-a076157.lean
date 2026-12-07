import OMAStatements.S_oeis_a076157
import Mathlib

namespace OMA.S_oeis_a076157
open BigOperators

private abbrev M2 := ℤ × ℤ × ℤ × ℤ
private abbrev fac := Nat.factorial

private noncomputable def eCF : List ℕ → ℝ → ℝ | [], r => r | a :: t, r => (a : ℝ) + (eCF t r)⁻¹
private def mM (X Y : M2) : M2 :=
  (X.1 * Y.1 + X.2.1 * Y.2.2.1, X.1 * Y.2.1 + X.2.1 * Y.2.2.2,
   X.2.2.1 * Y.1 + X.2.2.2 * Y.2.2.1, X.2.2.1 * Y.2.1 + X.2.2.2 * Y.2.2.2)
private def mI : M2 := (1, 0, 0, 1)
private def mT (X : M2) : M2 := (X.1, X.2.2.1, X.2.1, X.2.2.2)
private def mD (X : M2) : ℤ := X.1 * X.2.2.2 - X.2.1 * X.2.2.1
private def mCF : List ℕ → M2 | [] => mI | a :: t => mM ((a : ℤ), 1, 1, 0) (mCF t)

private lemma mCF_app (L₁ L₂ : List ℕ) : mCF (L₁ ++ L₂) = mM (mCF L₁) (mCF L₂) := by
  induction L₁ with
  | nil => simp only [List.nil_append, mCF, mM, mI]; rcases mCF L₂ with ⟨a, b, c, d⟩; simp
  | cons a t ih =>
    simp only [List.cons_append, mCF, ih]
    rcases mCF t with ⟨a₁, b₁, c₁, d₁⟩; rcases mCF L₂ with ⟨a₂, b₂, c₂, d₂⟩
    simp only [mM, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring⟩

private lemma mCF_rev (L : List ℕ) : mCF L.reverse = mT (mCF L) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.reverse_cons, mCF_app, ih]; simp only [mCF]
    rcases mCF t with ⟨a₁, b₁, c₁, d₁⟩
    simp only [mM, mT, mI, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring⟩

private lemma mD_cf (L : List ℕ) : mD (mCF L) = (-1 : ℤ) ^ L.length := by
  induction L with
  | nil => simp [mCF, mD, mI]
  | cons a t ih =>
    rw [mCF, List.length_cons, pow_succ, ← ih]
    rcases mCF t with ⟨a₁, b₁, c₁, d₁⟩; simp only [mD, mM]; ring

private lemma mCF_nn (L : List ℕ) : 0 ≤ (mCF L).1 ∧ 0 ≤ (mCF L).2.1 ∧ 0 ≤ (mCF L).2.2.1 ∧ 0 ≤ (mCF L).2.2.2 := by
  induction L with
  | nil => simp [mCF, mI]
  | cons a t ih => obtain ⟨_, _, _, _⟩ := ih; simp only [mCF, mM]; exact ⟨by positivity, by positivity, by positivity, by positivity⟩

private lemma mCF_bds (L : List ℕ) (hL : ∀ a ∈ L, 1 ≤ a) (hne : L ≠ []) :
    1 ≤ (mCF L).1 ∧ 1 ≤ (mCF L).2.2.1 ∧ (mCF L).2.2.2 ≤ (mCF L).2.2.1 ∧ (mCF L).2.1 ≤ (mCF L).1 := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    have ha := hL a (by simp)
    cases t with
    | nil => simp only [mCF, mM, mI]; omega
    | cons b t' =>
      obtain ⟨_, _, _, _⟩ := ih (fun x hx => hL x (by simp [hx])) (by simp)
      have := mCF_nn (b :: t'); rw [mCF]; simp only [mM]; exact ⟨by nlinarith, by omega, by linarith, by nlinarith⟩

private def Lm : ℕ → List ℕ
  | 0 => [3, 1, 3]
  | n + 1 => let l := if n = 0 then 4 else 3; Lm n ++ [l, 2 ^ ((n + 2) * fac (n + 3)) - 1, 1, l - 1] ++ (Lm n).reverse.dropLast
private def Ll (n : ℕ) : ℕ := if n = 0 then 4 else 3
private def Ls (n : ℕ) : List ℕ := 1 :: Lm n ++ [Ll n]
private noncomputable def pS (m : ℕ) : ℝ := ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / (2 : ℝ) ^ fac k

private lemma Lm_rev (n : ℕ) : (Lm n).reverse = (Lm n).reverse.dropLast ++ [3] := by
  have hd : ∀ k, ∃ t, Lm k = 3 :: t := fun k => by
    induction k with
    | zero => exact ⟨[1, 3], rfl⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨t ++ [if k = 0 then 4 else 3, 2 ^ ((k + 2) * fac (k + 3)) - 1, 1, (if k = 0 then 4 else 3) - 1] ++ (3 :: t).reverse.dropLast,
        by simp only [Lm, ht, List.cons_append]⟩
  obtain ⟨t, ht⟩ := hd n; rw [ht, List.reverse_cons, List.dropLast_concat]

private lemma Ls_succ (n : ℕ) :
    Ls (n + 1) = Ls n ++ [2 ^ ((n + 2) * fac (n + 3)) - 1, 1, Ll n - 1] ++ (Lm n).reverse := by
  simp only [Ls, Lm, Ll, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
  rw [Lm_rev n, List.dropLast_concat]

private lemma Lm_len (n : ℕ) : (Lm n).length = 3 * 2 ^ (n + 1) - 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hdl : ((Lm n).reverse.dropLast).length = (Lm n).length - 1 := by
      have := congrArg List.length (Lm_rev n)
      simp only [List.length_reverse, List.length_append, List.length_singleton] at this; omega
    have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
    simp only [Lm, List.length_append, List.length_cons, List.length_nil, hdl, ih]
    change 3 * 2 ^ (n + 1) - 3 + 4 + (3 * 2 ^ (n + 1) - 3 - 1) = 3 * 2 ^ (n + 2) - 3
    rw [pow_succ 2 (n + 1)]; omega

private lemma Ls_len (n : ℕ) : (Ls n).length = 3 * 2 ^ (n + 1) - 1 := by
  have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num); simp [Ls, Lm_len]; omega

private lemma Ls_pos (n : ℕ) : ∀ a ∈ Ls n, 1 ≤ a := by
  induction n with
  | zero => intro a ha; simp only [Ls, Lm, Ll, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha; rcases ha with (rfl | rfl | rfl | rfl) | rfl <;> norm_num
  | succ n ih =>
    rw [Ls_succ]; intro a ha; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at ha
    rcases ha with (ha | rfl | rfl | rfl) | ha
    · exact ih a ha
    · have : 2 ≤ 2 ^ ((n + 2) * fac (n + 3)) := Nat.le_self_pow (Nat.mul_ne_zero (by omega) (Nat.factorial_ne_zero _)) 2; omega
    · norm_num
    · simp only [Ll]; split_ifs <;> norm_num
    · exact ih a (by simp [Ls, ha])

private lemma mCF_Ls (n : ℕ) : (mCF (Ls n)).2.2.1 = (2 : ℤ) ^ fac (n + 3) ∧ ((mCF (Ls n)).1 : ℝ) / ((mCF (Ls n)).2.2.1 : ℝ) = pS (n + 3) := by
  induction n with
  | zero =>
    rw [show mCF (Ls 0) = (81, 19, 64, 15) by decide]
    exact ⟨by norm_num, by simp only [pS, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num [fac, Nat.factorial]⟩
  | succ n ih =>
    obtain ⟨hq, hrat⟩ := ih
    have hodd : Odd (Lm n).length := by
      rw [Lm_len]; have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num); exact ⟨3 * 2 ^ n - 2, by rw [pow_succ]; omega⟩
    have hl : 2 ≤ Ll n := by simp [Ll]; split_ifs <;> norm_num
    have hc : 2 ≤ 2 ^ ((n + 2) * fac (n + 3)) := Nat.le_self_pow (Nat.mul_ne_zero (by omega) (Nat.factorial_ne_zero _)) 2
    have hfold : (mCF (Ls (n + 1))).1 = ((2 ^ ((n + 2) * fac (n + 3)) : ℕ) : ℤ) * (mCF (Ls n)).1 * (mCF (Ls n)).2.2.1 + 1 ∧
        (mCF (Ls (n + 1))).2.2.1 = ((2 ^ ((n + 2) * fac (n + 3)) : ℕ) : ℤ) * (mCF (Ls n)).2.2.1 ^ 2 := by
      have h1 : Ls (n + 1) = [1] ++ Lm n ++ ([Ll n] ++ [2 ^ ((n + 2) * fac (n + 3)) - 1, 1, Ll n - 1]) ++ (Lm n).reverse := by
        rw [Ls_succ]; simp only [Ls, List.cons_append, List.nil_append, List.append_assoc]
      have h2 : mCF (Ls n) = mM (mM (mCF [1]) (mCF (Lm n))) (mCF [Ll n]) := by
        rw [show Ls n = [1] ++ Lm n ++ [Ll n] from rfl, mCF_app, mCF_app]
      have hdet : mD (mCF (Lm n)) = -1 := by rw [mD_cf, Odd.neg_one_pow hodd]
      rw [h1, mCF_app, mCF_app, mCF_app, mCF_rev, h2]
      rcases hm : mCF (Lm n) with ⟨v1, v2, v3, v4⟩; rw [hm] at hdet; simp only [mD] at hdet
      simp only [mCF, mM, mI, mT, List.cons_append, List.nil_append,
        show ((Ll n - 1 : ℕ) : ℤ) = (Ll n : ℤ) - 1 by omega,
        show ((2 ^ ((n + 2) * fac (n + 3)) - 1 : ℕ) : ℤ) = ((2 ^ ((n + 2) * fac (n + 3)) : ℕ) : ℤ) - 1 by omega]
      exact ⟨by linear_combination -hdet, by ring⟩
    have hexp : (n + 2) * fac (n + 3) + 2 * fac (n + 3) = fac (n + 4) := by rw [fac, Nat.factorial_succ (n + 3)]; ring
    refine ⟨by rw [hfold.2, hq, ← pow_mul, mul_comm (fac (n + 3)) 2, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, hexp], ?_⟩
    have hqR : ((mCF (Ls n)).2.2.1 : ℝ) = (2 : ℝ) ^ fac (n + 3) := by exact_mod_cast hq
    have hden : (2 : ℝ) ^ ((n + 2) * fac (n + 3)) * ((mCF (Ls n)).2.2.1 : ℝ) ^ 2 = (2 : ℝ) ^ fac (n + 4) := by
      rw [hqR, ← pow_mul, mul_comm (fac (n + 3)) 2, ← pow_add, hexp]
    rw [hfold.1, hfold.2, pS, Finset.sum_range_succ, ← pS, ← hrat]; push_cast
    rw [add_div, mul_assoc ((2 : ℝ) ^ ((n + 2) * fac (n + 3))), mul_div_mul_left _ _ (by positivity),
      sq, mul_div_mul_right _ _ (by rw [hqR]; positivity), ← sq, hden]

end OMA.S_oeis_a076157

theorem OMA.solution : type_of% @OMA.S_oeis_a076157.main := by
  open OMA.S_oeis_a076157 in
  intro n hn
  have oCF : ∀ (L : List ℕ), (∀ a ∈ L, 1 ≤ a) → ∀ {r : ℝ}, 1 < r → 1 < eCF L r := fun L => by
    induction L with
    | nil => exact fun _ _ hr => hr
    | cons a t ih =>
      intro hL r hr
      have h1 : 1 < eCF t r := ih (fun x hx => hL x (by simp [hx])) hr
      have h2 : 0 < (eCF t r)⁻¹ := inv_pos.mpr (by linarith)
      have ha : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hL a (by simp)
      simp only [eCF]; linarith
  have cfE : ∀ (L : List ℕ), (∀ a ∈ L, 1 ≤ a) → ∀ {r : ℝ}, 1 < r → ∀ (i : ℕ) (hi : i < L.length), cfCoeff (eCF L r) i = (L[i]'hi : ℤ) := fun L => by
    induction L with
    | nil => intro _ _ _ _ hi; simp at hi
    | cons a t ih =>
      intro hL r hr i hi
      have h1 : 1 < eCF t r := oCF t (fun x hx => hL x (by simp [hx])) hr
      have hfl : ⌊eCF (a :: t) r⌋ = (a : ℤ) := by
        rw [eCF, Int.floor_eq_iff]; push_cast
        have := inv_pos.mpr (by linarith : 0 < eCF t r); have := inv_lt_one_of_one_lt₀ h1; constructor <;> linarith
      cases i with
      | zero => simp only [cfCoeff, cfStep, hfl, List.getElem_cons_zero]
      | succ i =>
        have hst : ∀ k, cfStep (eCF (a :: t) r) (k + 1) = cfStep (eCF t r) k := fun k => by
          induction k with
          | zero => rw [cfStep, cfStep, cfStep, hfl, eCF]; push_cast; rw [add_sub_cancel_left, inv_inv]
          | succ k ihk => rw [cfStep, ihk, cfStep]
        simp only [cfCoeff, hst, List.getElem_cons_succ]
        exact ih (fun x hx => hL x (by simp [hx])) hr i (by simpa using hi)
  have mob : ∀ (L : List ℕ), (∀ a ∈ L, 1 ≤ a) → ∀ {r : ℝ}, 0 < r →
      eCF L r = (((mCF L).1 : ℝ) * r + ((mCF L).2.1 : ℝ)) / (((mCF L).2.2.1 : ℝ) * r + ((mCF L).2.2.2 : ℝ)) := fun L => by
    induction L with
    | nil => intro _ _ _; simp [eCF, mCF, mI]
    | cons a t ih =>
      intro hL r hr
      have hp : 0 < ((mCF t).1 : ℝ) * r + ((mCF t).2.1 : ℝ) := by
        cases t with
        | nil => simp [mCF, mI]; exact hr
        | cons b t' =>
          have h1 : (1 : ℝ) ≤ ((mCF (b :: t')).1 : ℝ) := by exact_mod_cast (mCF_bds _ (fun x hx => hL x (by simp [hx])) (by simp)).1
          have h2 : (0 : ℝ) ≤ ((mCF (b :: t')).2.1 : ℝ) := by exact_mod_cast (mCF_nn _).2.1
          nlinarith
      simp only [eCF, ih (fun x hx => hL x (by simp [hx])) hr, mCF, mM]
      push_cast; rw [inv_div, add_div' _ _ _ hp.ne']; congr 1 <;> ring
  set L := Ls n
  have hLp := Ls_pos n
  have hLne : L ≠ [] := by simp [L, Ls]
  have hLl := Ls_len n
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have hidx : 3 * 2 ^ n - 1 < L.length := by rw [hLl, pow_succ]; omega
  obtain ⟨hq, hrat⟩ := mCF_Ls n
  have hdet : mD (mCF L) = -1 := by rw [mD_cf, hLl]; exact Odd.neg_one_pow ⟨3 * 2 ^ n - 1, by rw [pow_succ]; omega⟩
  set p : ℝ := ((mCF L).1 : ℝ); set p' : ℝ := ((mCF L).2.1 : ℝ); set q : ℝ := ((mCF L).2.2.1 : ℝ); set q' : ℝ := ((mCF L).2.2.2 : ℝ)
  have hqR : q = (2 : ℝ) ^ fac (n + 3) := by dsimp only [q]; exact_mod_cast hq
  have hqP : 0 < q := by rw [hqR]; positivity
  have hq'le : q' ≤ q := by dsimp only [q', q]; exact_mod_cast (mCF_bds L hLp hLne).2.2.1
  have hdetR : p * q' - p' * q = -1 := by dsimp only [p, p', q, q']; exact_mod_cast hdet
  have hsum : Summable fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ fac k :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => by
      rw [one_div, one_div, inv_pow]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.self_le_factorial k))) summable_geometric_two
  set δ : ℝ := liouvilleTwo - pS (n + 3)
  have hsh := hsum.comp_injective (add_left_injective (n + 4))
  have hsp : δ = ∑' j : ℕ, (1 : ℝ) / (2 : ℝ) ^ fac (j + (n + 4)) := by
    have := hsum.sum_add_tsum_nat_add (n + 4); dsimp only [δ, liouvilleTwo, pS]; linarith
  have hdP : 0 < δ := by rw [hsp]; exact lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ fac (0 + (n + 4))) (hsh.le_tsum 0 fun _ _ => by dsimp only [Function.comp_apply]; positivity)
  have hdL : δ < (2 : ℝ) / (2 : ℝ) ^ fac (n + 4) := by
    rw [hsp]
    have hlt := hsh.tsum_lt_tsum (i := 1)
      (fun j => by
        have hf : fac (n + 4) + j ≤ fac (j + (n + 4)) := by
          induction j with
          | zero => simp
          | succ j ih =>
            rw [show j + 1 + (n + 4) = (j + (n + 4)) + 1 by omega]; simp only [fac] at ih ⊢
            rw [show (j + (n + 4) + 1).factorial = (j + (n + 4) + 1) * (j + (n + 4)).factorial from Nat.factorial_succ _]
            have := Nat.factorial_pos (j + (n + 4)); nlinarith
        rw [Function.comp_apply, one_div_pow, one_div_mul_one_div, ← pow_add, one_div, one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hf))
      (by
        have hf : fac (n + 4) + 1 < fac (1 + (n + 4)) := by
          rw [show 1 + (n + 4) = (n + 4) + 1 by omega]; simp only [fac, Nat.factorial_succ]
          have h2 : 2 ≤ (n + 4).factorial := le_trans (by decide : 2 ≤ Nat.factorial 2) (Nat.factorial_le (by omega))
          exact lt_of_lt_of_le (by omega : (n + 4).factorial + 1 < 2 * (n + 4).factorial) (Nat.mul_le_mul_right _ (by omega))
        rw [Function.comp_apply, pow_one, one_div_mul_one_div, ← pow_succ, one_div, one_div]
        exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) hf))
      (summable_geometric_two.mul_left _)
    rw [tsum_mul_left, tsum_geometric_two, one_div_mul_eq_div] at hlt
    simpa only [fac, Function.comp_apply] using hlt
  set r : ℝ := (1 / (q * δ) - q') / q
  have h2q2 : (2 : ℝ) * q ^ 2 < (2 : ℝ) ^ fac (n + 4) / 2 := by
    rw [hqR, ← pow_mul]
    have hlt : 2 * fac (n + 3) + 2 < fac (n + 4) := by
      rw [fac, Nat.factorial_succ (n + 3)]
      have : 6 ≤ fac (n + 3) := le_trans (by decide : 6 ≤ fac 3) (Nat.factorial_le (by omega)); nlinarith
    have hp := pow_lt_pow_right₀ (a := (2 : ℝ)) (by norm_num) hlt
    rw [pow_add, mul_comm 2 (fac (n + 3))] at hp; norm_num at hp; linarith
  have hqdL : q * δ < 1 / (2 * q) := lt_trans (mul_lt_mul_of_pos_left hdL hqP)
    (by rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hr1 : 1 < r := by
    have hinv : 2 * q < 1 / (q * δ) := by
      rw [lt_div_iff₀ (mul_pos hqP hdP)]; have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mp hqdL; linarith
    rw [show r = (1 / (q * δ) - q') / q from rfl, one_lt_div hqP]; linarith
  have hev : eCF L r = liouvilleTwo := by
    rw [mob L hLp (by linarith)]
    have hqr : q * r + q' = 1 / (q * δ) := by rw [show r = (1 / (q * δ) - q') / q from rfl, mul_div_cancel₀ _ hqP.ne', sub_add_cancel]
    have hqrN : q * r + q' ≠ 0 := by rw [hqr]; positivity
    have hd1 : (p * r + p') / (q * r + q') - p / q = 1 / (q * (q * r + q')) := by
      rw [div_sub_div _ _ hqrN hqP.ne', div_eq_div_iff (mul_ne_zero hqrN hqP.ne') (mul_ne_zero hqP.ne' hqrN)]
      linear_combination -q * (q * r + q') * hdetR
    have hd2 : (1 : ℝ) / (q * (q * r + q')) = δ := by rw [hqr]; field_simp [hqP.ne', (mul_pos hqP hdP).ne']
    have : p / q = pS (n + 3) := hrat; linarith
  rw [← hev, cfE L hLp hr1 (3 * 2 ^ n - 1) hidx]
  have hlp : (Ls (n - 1)).length = 3 * 2 ^ n - 1 := by rw [Ls_len, show n - 1 + 1 = n by omega]
  have hsc : L = Ls (n - 1) ++ [2 ^ ((n + 1) * fac (n + 2)) - 1, 1, Ll (n - 1) - 1] ++ (Lm (n - 1)).reverse := by
    have h := Ls_succ (n - 1)
    rwa [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega, show n - 1 + 3 = n + 2 by omega] at h
  have hg : L[3 * 2 ^ n - 1] = 2 ^ ((n + 1) * fac (n + 2)) - 1 := by
    simp only [hsc, List.append_assoc]; rw [List.getElem_append_right (by omega)]
    simp only [hlp, Nat.sub_self, List.cons_append, List.getElem_cons_zero]
  exact_mod_cast hg
