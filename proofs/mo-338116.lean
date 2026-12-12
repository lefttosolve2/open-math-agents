import OMAStatements.S_mo_338116
import Mathlib
-- Credit: @pankajarm

namespace OMA.X338116

open OMA.S_mo_338116

theorem finProd_eq : ∀ (n : ℕ) (f : Fin n → ℚ), finProd n f = ∏ i, f i
  | 0, f => by simp [finProd]
  | n + 1, f => by rw [finProd, finProd_eq n, Fin.prod_univ_castSucc]; rfl

theorem ratAbs_eq (x : ℚ) : ratAbs x = |x| := by
  unfold ratAbs
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · exact (abs_of_neg (not_le.mp h)).symm

theorem maxOneAbs_eq (x : ℚ) : maxOneAbs x = max 1 |x| := by
  unfold maxOneAbs
  rw [ratAbs_eq]
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_lt (not_le.mp h))).symm

theorem one_le_m (x : ℚ) : 1 ≤ max 1 |x| := le_max_left _ _

theorem pair_bound (a b : ℚ) :
    (a - b) * (a - b) ≤ 4 * (max 1 |a| * max 1 |a|) * (max 1 |b| * max 1 |b|) := by
  have h1 := one_le_m a
  have h2 := one_le_m b
  have h3 : |a - b| ≤ 2 * max 1 |a| * max 1 |b| := by
    calc |a - b| ≤ |a| + |b| := abs_sub _ _
      _ ≤ max 1 |a| + max 1 |b| := add_le_add (le_max_right _ _) (le_max_right _ _)
      _ ≤ 2 * max 1 |a| * max 1 |b| := by nlinarith
  have h4 : (a - b) * (a - b) = |a - b| * |a - b| := (abs_mul_abs_self _).symm
  rw [h4]
  have h5 := abs_nonneg (a - b)
  nlinarith

theorem pp_succ (n : ℕ) (α : Fin (n + 1) → ℚ) :
    pairProdSq (n + 1) α = pairProdSq n (fun i => α i.castSucc) *
      ∏ i : Fin n, (α i.castSucc - α (Fin.last n)) * (α i.castSucc - α (Fin.last n)) := by
  rw [pairProdSq, finProd_eq]; rfl

theorem pp_nonneg : ∀ (n : ℕ) (α : Fin n → ℚ), 0 ≤ pairProdSq n α
  | 0, α => by simp [pairProdSq]
  | n + 1, α => by
    rw [pp_succ]
    exact mul_nonneg (pp_nonneg n _) (Finset.prod_nonneg fun i _ => mul_self_nonneg _)

theorem row_bound (n : ℕ) (β : Fin n → ℚ) (x : ℚ) :
    ∏ i, (β i - x) * (β i - x) ≤
      4 ^ n * (∏ i, max 1 |β i|) ^ 2 * (max 1 |x|) ^ (2 * n) := by
  calc ∏ i, (β i - x) * (β i - x)
      ≤ ∏ i, (4 * (max 1 |β i| * max 1 |β i|) * (max 1 |x| * max 1 |x|)) :=
        Finset.prod_le_prod (fun i _ => mul_self_nonneg _) (fun i _ => pair_bound _ _)
    _ = 4 ^ n * (∏ i, max 1 |β i|) ^ 2 * (max 1 |x|) ^ (2 * n) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [pow_mul]; ring

theorem row_bound_excl (n : ℕ) (β : Fin n → ℚ) (x : ℚ) (k : Fin n) :
    (∏ i, (β i - x) * (β i - x)) * ((max 1 |β k| * max 1 |β k|) * (max 1 |x| * max 1 |x|)) ≤
      (β k - x) * (β k - x) * 4 ^ (n - 1) * (∏ i, max 1 |β i|) ^ 2 * (max 1 |x|) ^ (2 * n) := by
  set f : Fin n → ℚ := fun i => (β i - x) * (β i - x) with hf
  set g : Fin n → ℚ := fun i => 4 * (max 1 |β i| * max 1 |β i|) * (max 1 |x| * max 1 |x|) with hg
  have hfk : f k * ∏ i ∈ Finset.univ.erase k, f i = ∏ i, f i :=
    Finset.mul_prod_erase _ _ (Finset.mem_univ k)
  have hgk : g k * ∏ i ∈ Finset.univ.erase k, g i = ∏ i, g i :=
    Finset.mul_prod_erase _ _ (Finset.mem_univ k)
  have hle : ∏ i ∈ Finset.univ.erase k, f i ≤ ∏ i ∈ Finset.univ.erase k, g i :=
    Finset.prod_le_prod (fun i _ => mul_self_nonneg _) (fun i _ => pair_bound _ _)
  have hg_all : ∏ i, g i = 4 ^ n * (∏ i, max 1 |β i|) ^ 2 * (max 1 |x|) ^ (2 * n) := by
    simp only [hg]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [pow_mul]; ring
  have hn : 4 ^ n = 4 * (4 : ℚ) ^ (n - 1) := by
    have : n = (n - 1) + 1 := by have := k.2; omega
    conv_lhs => rw [this]
    rw [pow_succ]; ring
  have hfk0 : 0 ≤ f k := mul_self_nonneg _
  have hc0 : 0 ≤ (max 1 |β k| * max 1 |β k|) * (max 1 |x| * max 1 |x|) := by positivity
  rw [← hfk]
  have key : f k * (∏ i ∈ Finset.univ.erase k, f i) *
      ((max 1 |β k| * max 1 |β k|) * (max 1 |x| * max 1 |x|)) ≤
      f k * (∏ i ∈ Finset.univ.erase k, g i) *
      ((max 1 |β k| * max 1 |β k|) * (max 1 |x| * max 1 |x|)) := by
    apply mul_le_mul_of_nonneg_right _ hc0
    exact mul_le_mul_of_nonneg_left hle hfk0
  have e2 : 4 * ((∏ i ∈ Finset.univ.erase k, g i) *
      ((max 1 |β k| * max 1 |β k|) * (max 1 |x| * max 1 |x|))) = ∏ i, g i := by
    rw [← hgk]; simp only [hg]; ring
  rw [hg_all, hn] at e2
  have e3 : (∏ i ∈ Finset.univ.erase k, g i) *
      ((max 1 |β k| * max 1 |β k|) * (max 1 |x| * max 1 |x|)) =
      (4 : ℚ) ^ (n - 1) * (∏ i, max 1 |β i|) ^ 2 * (max 1 |x|) ^ (2 * n) := by
    linarith
  calc f k * (∏ i ∈ Finset.univ.erase k, f i) *
      ((max 1 |β k| * max 1 |β k|) * (max 1 |x| * max 1 |x|))
      ≤ f k * ((∏ i ∈ Finset.univ.erase k, g i) *
      ((max 1 |β k| * max 1 |β k|) * (max 1 |x| * max 1 |x|))) := by linarith
    _ = _ := by rw [e3]; simp only [hf]; ring

def T (n : ℕ) : ℕ := n * (n - 1) / 2

theorem T_succ (n : ℕ) : T (n + 1) = T n + n := by
  unfold T
  have : (n + 1) * (n + 1 - 1) = n * (n - 1) + 2 * n := by
    cases n with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [this, Nat.add_mul_div_left _ _ (by norm_num)]

def P (n : ℕ) (α : Fin n → ℚ) : ℚ := ∏ i, max 1 |α i|

theorem P_succ (n : ℕ) (α : Fin (n + 1) → ℚ) :
    P (n + 1) α = P n (fun i => α i.castSucc) * max 1 |α (Fin.last n)| := by
  unfold P; rw [Fin.prod_univ_castSucc]

theorem P_pos (n : ℕ) (α : Fin n → ℚ) : 1 ≤ P n α := by
  unfold P
  calc (1 : ℚ) = ∏ _i : Fin n, (1 : ℚ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i _ => one_le_m _)

theorem boundA : ∀ (n : ℕ) (α : Fin n → ℚ),
    pairProdSq n α ≤ 4 ^ T n * P n α ^ (2 * (n - 1))
  | 0, α => by simp [pairProdSq, T]
  | n + 1, α => by
    rw [pp_succ, T_succ, P_succ]
    have ih := boundA n (fun i => α i.castSucc)
    have hr := row_bound n (fun i => α i.castSucc) (α (Fin.last n))
    have h0 := pp_nonneg n (fun i => α i.castSucc)
    set Q := P n (fun i => α i.castSucc) with hQ
    have hQ1 : 1 ≤ Q := P_pos _ _
    change pairProdSq n (fun i => α i.castSucc) ≤ 4 ^ T n * Q ^ (2 * (n - 1)) at ih
    change _ ≤ 4 ^ n * Q ^ 2 * (max 1 |α (Fin.last n)|) ^ (2 * n) at hr
    cases n with
    | zero => simp [pairProdSq, T]
    | succ n =>
      have hrow0 : 0 ≤ ∏ i : Fin (n + 1), (α i.castSucc - α (Fin.last (n + 1))) *
          (α i.castSucc - α (Fin.last (n + 1))) :=
        Finset.prod_nonneg fun i _ => mul_self_nonneg _
      calc pairProdSq (n + 1) (fun i => α i.castSucc) *
            ∏ i : Fin (n + 1), (α i.castSucc - α (Fin.last (n + 1))) *
              (α i.castSucc - α (Fin.last (n + 1)))
          ≤ (4 ^ T (n + 1) * Q ^ (2 * (n + 1 - 1))) *
            (4 ^ (n + 1) * Q ^ 2 * (max 1 |α (Fin.last (n + 1))|) ^ (2 * (n + 1))) :=
            mul_le_mul ih hr hrow0 (by positivity)
        _ = 4 ^ (T (n + 1) + (n + 1)) * (Q * max 1 |α (Fin.last (n + 1))|) ^ (2 * (n + 1 + 1 - 1)) := by
            simp only [Nat.add_sub_cancel]; ring

theorem T_pos (n : ℕ) (h : 2 ≤ n) : 1 ≤ T n := by
  unfold T
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have : j + 2 - 1 = j + 1 := by omega
  rw [this]
  nlinarith

theorem boundB : ∀ (n : ℕ) (α : Fin n → ℚ) (k l : Fin n), k.val < l.val →
    pairProdSq n α * (max 1 |α k| * max 1 |α k|) * (max 1 |α l| * max 1 |α l|) ≤
      4 ^ (T n - 1) * ((α k - α l) * (α k - α l)) * P n α ^ (2 * (n - 1))
  | 0, _, k, _, _ => k.elim0
  | n + 1, α, k, l, hkl => by
    rw [pp_succ, P_succ]
    have h0 := pp_nonneg n (fun i => α i.castSucc)
    set Q := P n (fun i => α i.castSucc) with hQ
    have hQ1 : 1 ≤ Q := P_pos _ _
    have hrow0 : 0 ≤ ∏ i : Fin n, (α i.castSucc - α (Fin.last n)) *
          (α i.castSucc - α (Fin.last n)) :=
        Finset.prod_nonneg fun i _ => mul_self_nonneg _
    have hk : k = (⟨k.val, by omega⟩ : Fin n).castSucc := Fin.ext rfl
    by_cases hl : l.val < n
    · have hl' : l = (⟨l.val, hl⟩ : Fin n).castSucc := Fin.ext rfl
      have ih := boundB n (fun i => α i.castSucc) ⟨k.val, by omega⟩ ⟨l.val, hl⟩ hkl
      have hr := row_bound n (fun i => α i.castSucc) (α (Fin.last n))
      change _ ≤ 4 ^ n * Q ^ 2 * (max 1 |α (Fin.last n)|) ^ (2 * n) at hr
      change _ ≤ 4 ^ (T n - 1) * _ * Q ^ (2 * (n - 1)) at ih
      have hT := T_pos n (by omega)
      have hTe : T (n + 1) - 1 = (T n - 1) + n := by rw [T_succ]; omega
      rw [hTe]
      rw [← hk, ← hl'] at ih
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      calc pairProdSq (j + 1) (fun i => α i.castSucc) *
            (∏ i : Fin (j + 1), (α i.castSucc - α (Fin.last (j + 1))) *
              (α i.castSucc - α (Fin.last (j + 1)))) *
            (max 1 |α k| * max 1 |α k|) * (max 1 |α l| * max 1 |α l|)
          = (pairProdSq (j + 1) (fun i => α i.castSucc) *
            (max 1 |α k| * max 1 |α k|) * (max 1 |α l| * max 1 |α l|)) *
            (∏ i : Fin (j + 1), (α i.castSucc - α (Fin.last (j + 1))) *
              (α i.castSucc - α (Fin.last (j + 1)))) := by ring
        _ ≤ (4 ^ (T (j + 1) - 1) * ((α k - α l) * (α k - α l)) * Q ^ (2 * (j + 1 - 1))) *
            (4 ^ (j + 1) * Q ^ 2 * (max 1 |α (Fin.last (j + 1))|) ^ (2 * (j + 1))) :=
            mul_le_mul ih hr hrow0
              (mul_nonneg (mul_nonneg (by positivity) (mul_self_nonneg _)) (by positivity))
        _ = _ := by simp only [Nat.add_sub_cancel]; ring
    · have hl' : l = Fin.last n := Fin.ext (by simp; omega)
      subst hl'
      have hA := boundA n (fun i => α i.castSucc)
      change _ ≤ 4 ^ T n * Q ^ (2 * (n - 1)) at hA
      have hr := row_bound_excl n (fun i => α i.castSucc) (α (Fin.last n)) ⟨k.val, by omega⟩
      change _ ≤ _ * 4 ^ (n - 1) * Q ^ 2 * (max 1 |α (Fin.last n)|) ^ (2 * n) at hr
      rw [← hk] at hr
      have hTe : T (n + 1) - 1 = T n + (n - 1) := by rw [T_succ]; omega
      rw [hTe]
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      calc pairProdSq (j + 1) (fun i => α i.castSucc) *
            (∏ i : Fin (j + 1), (α i.castSucc - α (Fin.last (j + 1))) *
              (α i.castSucc - α (Fin.last (j + 1)))) *
            (max 1 |α k| * max 1 |α k|) *
            (max 1 |α (Fin.last (j + 1))| * max 1 |α (Fin.last (j + 1))|)
          = pairProdSq (j + 1) (fun i => α i.castSucc) *
            ((∏ i : Fin (j + 1), (α i.castSucc - α (Fin.last (j + 1))) *
              (α i.castSucc - α (Fin.last (j + 1)))) *
            ((max 1 |α k| * max 1 |α k|) *
            (max 1 |α (Fin.last (j + 1))| * max 1 |α (Fin.last (j + 1))|))) := by ring
        _ ≤ (4 ^ T (j + 1) * Q ^ (2 * (j + 1 - 1))) *
            ((α k - α (Fin.last (j + 1))) * (α k - α (Fin.last (j + 1))) * 4 ^ (j + 1 - 1) *
              Q ^ 2 * (max 1 |α (Fin.last (j + 1))|) ^ (2 * (j + 1))) :=
            mul_le_mul hA hr (mul_nonneg hrow0 (by positivity)) (by positivity)
        _ = _ := by simp only [Nat.add_sub_cancel]; ring

theorem mahler_eq (n : ℕ) (a0 : ℚ) (α : Fin n → ℚ) :
    mahlerMeasure n a0 α = |a0| * P n α := by
  unfold mahlerMeasure P
  rw [ratAbs_eq, finProd_eq]
  simp only [maxOneAbs_eq]

theorem pow_abs_even (a : ℚ) (k : ℕ) : |a| ^ (2 * k) = a ^ (2 * k) := by
  rw [pow_mul, pow_mul, sq_abs]

theorem even_nonneg (a : ℚ) (k : ℕ) : 0 ≤ a ^ (2 * k) := by
  rw [pow_mul]; exact pow_nonneg (sq_nonneg a) k

theorem part_two (n : ℕ) (_hn : 2 ≤ n) (a0 : ℚ) (α : Fin n → ℚ) (k l : Fin n) (hkl : k.val < l.val) :
      polyDisc n a0 α * (maxOneAbs (α k) * maxOneAbs (α k)) * (maxOneAbs (α l) * maxOneAbs (α l)) ≤
        ((4 : Rat) ^ (n * (n - 1) / 2 - 1)) *
          ((α k - α l) * (α k - α l)) * (mahlerMeasure n a0 α) ^ (2 * (n - 1)) ∧
      polyDisc n a0 α ≤
        ((4 : Rat) ^ (n * (n - 1) / 2 - 1)) *
          ((α k - α l) * (α k - α l)) * (mahlerMeasure n a0 α) ^ (2 * (n - 1)) := by
  have hB := boundB n α k l hkl
  have hA0 := pp_nonneg n α
  have he := even_nonneg a0 (n - 1)
  rw [mahler_eq, mul_pow, pow_abs_even]
  unfold polyDisc
  simp only [maxOneAbs_eq]
  change _ ≤ 4 ^ (n * (n - 1) / 2 - 1) * _ * _ at hB
  have h1 : a0 ^ (2 * (n - 1)) * pairProdSq n α * (max 1 |α k| * max 1 |α k|) *
      (max 1 |α l| * max 1 |α l|) ≤
      4 ^ (n * (n - 1) / 2 - 1) * ((α k - α l) * (α k - α l)) *
        (a0 ^ (2 * (n - 1)) * P n α ^ (2 * (n - 1))) := by
    have := mul_le_mul_of_nonneg_left hB he
    linarith [this]
  refine ⟨h1, ?_⟩
  have hk1 := one_le_m (α k)
  have hl1 := one_le_m (α l)
  have hD : 0 ≤ a0 ^ (2 * (n - 1)) * pairProdSq n α := mul_nonneg he hA0
  have hm : 1 ≤ (max 1 |α k| * max 1 |α k|) * (max 1 |α l| * max 1 |α l|) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk1 hk1)
      (one_le_mul_of_one_le_of_one_le hl1 hl1)
  have : a0 ^ (2 * (n - 1)) * pairProdSq n α ≤ a0 ^ (2 * (n - 1)) * pairProdSq n α *
      ((max 1 |α k| * max 1 |α k|) * (max 1 |α l| * max 1 |α l|)) := le_mul_of_one_le_right hD hm
  linarith

end OMA.X338116

theorem OMA.solution : type_of% @OMA.S_mo_338116.main := by
  refine ⟨?_, fun n hn a0 α k l hkl => OMA.X338116.part_two n hn a0 α k l hkl, ?_, ?_, ?_⟩
  · intro n a0 α
    unfold OMA.S_mo_338116.polyDisc
    rw [OMA.X338116.mahler_eq, OMA.X338116.mahler_eq, abs_one, one_mul, mul_pow,
      OMA.X338116.pow_abs_even]
    ring
  · intro a0 α
    have h := (OMA.X338116.part_two 2 le_rfl a0 α 0 1 (by decide)).2
    have e1 : (4 : ℚ) ^ (2 * (2 - 1) / 2 - 1) = 1 := by norm_num
    have e2 : 2 * (2 - 1) = 2 := rfl
    rw [e1, e2, one_mul] at h
    refine ⟨h, ?_⟩
    have hX : 0 ≤ (α 0 - α 1) * (α 0 - α 1) * OMA.S_mo_338116.mahlerMeasure 2 a0 α ^ 2 :=
      mul_nonneg (mul_self_nonneg _) (sq_nonneg _)
    norm_num
    linarith
  · intro a0 α k l hkl
    have h := (OMA.X338116.part_two 3 (by norm_num) a0 α k l hkl).2
    have e1 : (4 : ℚ) ^ (3 * (3 - 1) / 2 - 1) = 16 := by norm_num
    have e2 : 2 * (3 - 1) = 4 := rfl
    rw [e1, e2] at h
    refine ⟨h, ?_⟩
    have hX : 0 ≤ (α k - α l) * (α k - α l) * OMA.S_mo_338116.mahlerMeasure 3 a0 α ^ 4 :=
      mul_nonneg (mul_self_nonneg _) (by positivity)
    norm_num
    linarith
  · intro m hm
    dsimp only
    have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
    simp only [OMA.S_mo_338116.polyDisc, OMA.S_mo_338116.mahlerMeasure,
      OMA.S_mo_338116.pairProdSq, OMA.S_mo_338116.finProd, OMA.X338116.ratAbs_eq,
      OMA.X338116.maxOneAbs_eq]
    simp
    have hpos : (0 : ℚ) < m := by linarith
    have ha : |(m : ℚ) + 1| = m + 1 := abs_of_pos (by linarith)
    have hi1 : ((m : ℚ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm'
    have hi2 : ((m : ℚ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hd : ((m : ℚ) + 1)⁻¹ ≤ ((m : ℚ))⁻¹ := inv_anti₀ hpos (by linarith)
    rw [ha, max_eq_left hi1, max_eq_left hi2, abs_of_nonneg (by linarith)]
    refine ⟨?_, ?_, ?_⟩
    · field_simp; ring
    · ring
    · field_simp; ring
