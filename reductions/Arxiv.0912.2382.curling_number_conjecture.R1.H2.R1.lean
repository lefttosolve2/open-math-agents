import OMAReductions.R_Arxiv_0912_2382_curling_number_conjecture_R1
import Mathlib

/-!
归约 `Arxiv.0912.2382.curling_number_conjecture.R1.H2.R1`：
把封闭序列的 `R1.H2` 猜想进一步规范化为连续有限字母表核心情形：
- `H1`: 仅含 `{2, 3}` 且 2 与 3 均无穷次出现；
- `H2`: 仅含 `[2, K]` (`K ≥ 4`) 且 `[2, K]` 中每个整数均无穷次出现。
-/

-- Reduction Arxiv.0912.2382.curling_number_conjecture.R1.H2.R1 of step Arxiv.0912.2382.curling_number_conjecture.R1.H2
-- Credit: @Lzum1Guce

namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1_H2_R1

open Arxiv.«0912.2382»

private lemma sub_one_mul_add (r p : ℕ) (hr : 1 ≤ r) : (r - 1) * p + p = r * p := by
  rcases r with _ | r
  · omega
  · simp
    ring

private lemma succ_mul_eq (t p : ℕ) : (t + 1) * p = t * p + p := by
  ring

/-- 规范化二元字母表 {2, 3} 核心情形：若初始序列仅含 2 和 3，每步追加的 curling number 仍在序列中，且 2 与 3 均无穷次出现，则必达到 1。 -/
def H1 : Prop :=
  ∀ S₀ : List ℤ, S₀ ≠ [] →
    (∀ x ∈ S₀, x = 2 ∨ x = 3) →
    (∀ m, ((k (S S₀ m) : ℕ) : ℤ) ∈ S S₀ m) →
    (∀ N, ∃ m ≥ N, k (S S₀ m) = 2) →
    (∀ N, ∃ m ≥ N, k (S S₀ m) = 3) →
    ∃ m, k (S S₀ m) = 1

/-- 规范化连续字母表 [2, K] (K ≥ 4) 情形：若初始序列仅含 [2, K] 内整数，每步在序列中封闭，且 [2, K] 内每个整数均无穷次作为 curling number 出现，则必达到 1。 -/
def H2 : Prop :=
  ∀ K : ℕ, 4 ≤ K → ∀ S₀ : List ℤ, S₀ ≠ [] →
    (∀ x ∈ S₀, (2 : ℤ) ≤ x ∧ x ≤ (K : ℤ)) →
    (∀ m, ((k (S S₀ m) : ℕ) : ℤ) ∈ S S₀ m) →
    (∀ r : ℕ, 2 ≤ r → r ≤ K → ∀ N, ∃ m ≥ N, k (S S₀ m) = r) →
    ∃ m, k (S S₀ m) = 1

section Helpers

/- ### 模块 1：序列前缀性质、后缀重复周期刻画、step-up 上界与 Fine-Wilf 定理 -/

/-- 若 `m ≤ n`，则 `S S₀ m` 是 `S S₀ n` 的前缀。 -/
private lemma S_prefix_of_le (S₀ : List ℤ) :
    ∀ m n : ℕ, m ≤ n → ∃ tail : List ℤ, S S₀ n = S S₀ m ++ tail := by
  intro m n hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨tail, ht⟩ := ih (Nat.le_add_right m d)
    refine ⟨tail ++ [Int.ofNat (k (S S₀ (m + d)))], ?_⟩
    change S S₀ (m + d) ++ [Int.ofNat (k (S S₀ (m + d)))] = _
    rw [ht, List.append_assoc]

/-- 对非空初始序列，轨道上任意位置的值均可由 `S S₀ (i + 1)` 的第 `i` 项一致读出。 -/
private lemma S_getElem_eq (S₀ : List ℤ) (hS : S₀ ≠ []) (m i : ℕ)
    (hi : i < (S S₀ m).length) :
    (S S₀ m)[i] = (S S₀ (i + 1))[i]'(by
      rw [S_length]
      have hpos : 0 < S₀.length := List.length_pos_iff.mpr hS
      omega) := by
  by_cases hmi : m ≤ i + 1
  · obtain ⟨tail, ht⟩ := S_prefix_of_le S₀ m (i + 1) hmi
    have hl : (S S₀ m ++ tail)[i]'(by rw [← ht, S_length]; have := List.length_pos_iff.mpr hS; omega) =
        (S S₀ m)[i] := List.getElem_append_left hi
    calc
      (S S₀ m)[i] = (S S₀ m ++ tail)[i]'(by rw [← ht, S_length]; have := List.length_pos_iff.mpr hS; omega) := hl.symm
      _ = (S S₀ (i + 1))[i]'(by rw [S_length]; have := List.length_pos_iff.mpr hS; omega) := by
        simp [ht]
  · have him : i + 1 ≤ m := by omega
    obtain ⟨tail, ht⟩ := S_prefix_of_le S₀ (i + 1) m him
    have hi1 : i < (S S₀ (i + 1)).length := by
      rw [S_length]
      have := List.length_pos_iff.mpr hS
      omega
    have hr : (S S₀ (i + 1) ++ tail)[i]'(by rw [← ht]; exact hi) = (S S₀ (i + 1))[i] :=
      List.getElem_append_left hi1
    calc
      (S S₀ m)[i] = (S S₀ (i + 1) ++ tail)[i]'(by rw [← ht]; exact hi) := by
        simp [ht]
      _ = (S S₀ (i + 1))[i] := hr

/-- `(List.replicate r Y).flatten` 的长度公式。 -/
private lemma replicate_flatten_length (r : ℕ) (Y : List ℤ) :
    (List.replicate r Y).flatten.length = r * Y.length := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- `(List.replicate r Y).flatten` 的逐元素索引公式。 -/
private lemma replicate_flatten_getElem (r : ℕ) (Y : List ℤ) (hY : Y ≠ []) (i : ℕ)
    (hi : i < (List.replicate r Y).flatten.length) :
    (List.replicate r Y).flatten[i] =
      Y[i % Y.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hY)) := by
  induction r generalizing i with
  | zero => simp at hi
  | succ r ih =>
    have hlen_succ : (List.replicate (r + 1) Y).flatten =
        Y ++ (List.replicate r Y).flatten := by
      simp [List.replicate_succ]
    by_cases hlt : i < Y.length
    · have h1 : (List.replicate (r + 1) Y).flatten[i] =
          (Y ++ (List.replicate r Y).flatten)[i]'(by rw [← hlen_succ]; exact hi) := by
        simp [hlen_succ]
      rw [h1, List.getElem_append_left hlt]
      simp [Nat.mod_eq_of_lt hlt]
    · have hge : Y.length ≤ i := Nat.le_of_not_lt hlt
      have hirem : i - Y.length < (List.replicate r Y).flatten.length := by
        rw [replicate_flatten_length] at hi ⊢
        have := succ_mul_eq r Y.length
        omega
      have h1 : (List.replicate (r + 1) Y).flatten[i] =
          (Y ++ (List.replicate r Y).flatten)[i]'(by rw [← hlen_succ]; exact hi) := by
        simp [hlen_succ]
      rw [h1, List.getElem_append_right hge, ih (i - Y.length) hirem]
      have hmod : (i - Y.length) % Y.length = i % Y.length := by
        have hpos : 0 < Y.length := List.length_pos_iff.mpr hY
        calc
          (i - Y.length) % Y.length = ((i - Y.length) + Y.length) % Y.length := by
            rw [Nat.add_mod_right]
          _ = i % Y.length := by rw [Nat.sub_add_cancel hge]
      simp [hmod]

/-- 在 `[a, b)` 上具有正周期 `d`，则步进 `t * d` 依然相等。 -/
private lemma per_shift_nat (w : ℕ → ℤ) (a b d : ℕ) (hd : 1 ≤ d)
    (hper : ∀ i : ℕ, a ≤ i → i + d < b → w i = w (i + d)) :
    ∀ t i : ℕ, a ≤ i → i + t * d < b → w i = w (i + t * d) := by
  intro t
  induction t with
  | zero =>
    intro i _ _
    simp
  | succ t ih =>
    intro i hai hit
    have hmul_t := succ_mul_eq t d
    have hit1 : i + t * d < b := by omega
    have hstep : w (i + t * d) = w (i + t * d + d) := by
      apply hper
      · omega
      · omega
    have hprev := ih i hai hit1
    have hrw : i + (t + 1) * d = i + t * d + d := by ring
    rw [hrw]
    exact hprev.trans hstep

/-- 整数指标版本：在 `[a, b)` 上具有正周期 `d`，则步进 `t * d` 依然相等。 -/
private lemma per_shift_int (z : ℤ → ℤ) (a b : ℤ) (d : ℕ) (hd : 1 ≤ d)
    (hper : ∀ x : ℤ, a ≤ x → x + (d : ℤ) < b → z x = z (x + (d : ℤ))) :
    ∀ t : ℕ, ∀ x : ℤ, a ≤ x → x + ((t * d : ℕ) : ℤ) < b →
      z x = z (x + ((t * d : ℕ) : ℤ)) := by
  intro t
  induction t with
  | zero =>
    intro x _ _
    simp
  | succ t ih =>
    intro x hax hxt
    have h1 : x + ((t * d : ℕ) : ℤ) < b := by
      push_cast at hxt ⊢
      nlinarith
    have hstep : z (x + ((t * d : ℕ) : ℤ)) = z (x + ((t * d : ℕ) : ℤ) + (d : ℤ)) := by
      apply hper
      · omega
      · push_cast at hxt ⊢
        linarith [show ((t + 1 : ℕ) : ℤ) * (d : ℤ) = (t : ℤ) * (d : ℤ) + (d : ℤ) by push_cast; ring]
    have hprev := ih x hax h1
    have hrw : x + (((t + 1) * d : ℕ) : ℤ) = x + ((t * d : ℕ) : ℤ) + (d : ℤ) := by
      push_cast
      ring
    rw [hrw]
    exact hprev.trans hstep

/-- 列表版本周期充分条件：若 `L` 在最右长度为 `r * p` 的后缀上具有周期 `p`，则 `r ≤ k L` 且由长度为 `p` 的后缀生成。 -/
private lemma has_rep_of_per (L : List ℤ) (r p : ℕ) (hr : 1 ≤ r) (hp : 1 ≤ p)
    (hrp : r * p ≤ L.length)
    (hper : ∀ i : ℕ, (hi : i < (r - 1) * p) →
      L[L.length - r * p + i]'(by
        have := sub_one_mul_add r p hr
        omega) = L[L.length - (r - 1) * p + i]'(by
        have := sub_one_mul_add r p hr
        omega)) :
    ∃ X Y : List ℤ, Y ≠ [] ∧ Y.length = p ∧ L = X ++ (List.replicate r Y).flatten := by
  let X := L.take (L.length - r * p)
  let Y := (L.drop (L.length - r * p)).take p
  have hYlen : Y.length = p := by
    simp only [Y, List.length_take, List.length_drop]
    have : p ≤ r * p := Nat.le_mul_of_pos_left p hr
    omega
  have hYne : Y ≠ [] := by
    rw [← List.length_pos_iff, hYlen]
    omega
  refine ⟨X, Y, hYne, hYlen, ?_⟩
  have hlen_rhs : (X ++ (List.replicate r Y).flatten).length = L.length := by
    simp only [X, List.length_append, List.length_take, replicate_flatten_length, hYlen]
    omega
  refine List.ext_getElem hlen_rhs.symm ?_
  intro idx hidx_l hidx_r
  by_cases hlt : idx < L.length - r * p
  · have hxlen : idx < X.length := by
      simp only [X, List.length_take]
      omega
    rw [List.getElem_append_left hxlen]
    simp [X]
  · have hge : L.length - r * p ≤ idx := Nat.le_of_not_lt hlt
    have hxlen : X.length = L.length - r * p := by
      simp only [X, List.length_take]
      omega
    have hge' : X.length ≤ idx := by omega
    rw [List.getElem_append_right hge']
    have hsub_lt : idx - X.length < (List.replicate r Y).flatten.length := by
      rw [replicate_flatten_length, hYlen, hxlen]
      omega
    rw [replicate_flatten_getElem r Y hYne (idx - X.length) hsub_lt]
    simp only [hYlen]
    have hY_get : ∀ s : ℕ, (hs : s < p) →
        Y[s]'(by rw [hYlen]; exact hs) = L[L.length - r * p + s]'(by
          have : p ≤ r * p := Nat.le_mul_of_pos_left p hr
          omega) := by
      intro s hs
      dsimp only [Y]
      rw [List.getElem_take, List.getElem_drop]
    rw [hY_get ((idx - X.length) % p) (Nat.mod_lt _ hp)]
    let t := idx - (L.length - r * p)
    have ht_eq : idx - X.length = t := by omega
    rw [ht_eq]
    have hlen_flat : (List.replicate r Y).flatten.length = r * p := by
      rw [replicate_flatten_length, hYlen]
    rw [List.length_append, hlen_flat] at hlen_rhs
    have hdiv : t / p * p + t % p = t := Nat.div_add_mod' t p
    have hshift : ∀ q s : ℕ, (hs : s < p) → (hqps : q * p + s < r * p) →
        L[L.length - r * p + (q * p + s)]'(by omega) =
          L[L.length - r * p + s]'(by
            have : p ≤ r * p := Nat.le_mul_of_pos_left p hr
            omega) := by
      intro q s hs hqps
      induction q with
      | zero => simp
      | succ q ihq =>
        have hq_mul := succ_mul_eq q p
        have hr_mul := sub_one_mul_add r p hr
        have h1 : q * p + s < r * p := by omega
        have hstep : L[L.length - r * p + ((q + 1) * p + s)]'(by omega) =
            L[L.length - r * p + (q * p + s)]'(by omega) := by
          have hi_lt : q * p + s < (r - 1) * p := by omega
          have heq := hper (q * p + s) hi_lt
          have hstep1 : L[L.length - r * p + ((q + 1) * p + s)]'(by omega) =
              L[L.length - (r - 1) * p + (q * p + s)]'(by omega) := by
            congr 1
            omega
          exact hstep1.trans heq.symm
        exact hstep.trans (ihq h1)
    have ht_lt : t < r * p := by dsimp only [t]; omega
    have hidx_eq : idx = L.length - r * p + (t / p * p + t % p) := by
      dsimp only [t] at hdiv ⊢
      omega
    have hlt_rp : t / p * p + t % p < r * p := by omega
    have hfinal := hshift (t / p) (t % p) (Nat.mod_lt _ hp) hlt_rp
    have hres : L[idx]'hidx_l = L[L.length - r * p + (t / p * p + t % p)]'(by omega) := by
      congr 1
    exact hres.trans hfinal

/-- 列表版本周期必要条件：若 `L = X ++ Y^r` 且 `Y ≠ []`、`r ≥ 1`，则在末尾长 `r * Y.length` 处具周期 `Y.length`。 -/
private lemma per_of_rep (L X Y : List ℤ) (r : ℕ) (hY : Y ≠ []) (hr : 1 ≤ r)
    (hL : L = X ++ (List.replicate r Y).flatten) :
    r * Y.length ≤ L.length ∧
      ∀ i : ℕ, (hi : i < (r - 1) * Y.length) →
        L[L.length - r * Y.length + i]'(by
          have hlen' : L.length = X.length + r * Y.length := by
            rw [hL, List.length_append, replicate_flatten_length]
          have := sub_one_mul_add r Y.length hr
          omega) =
          L[L.length - (r - 1) * Y.length + i]'(by
            have hlen' : L.length = X.length + r * Y.length := by
              rw [hL, List.length_append, replicate_flatten_length]
            have := sub_one_mul_add r Y.length hr
            omega) := by
  have hlen : L.length = X.length + r * Y.length := by
    rw [hL, List.length_append, replicate_flatten_length]
  have hrp : r * Y.length ≤ L.length := by omega
  refine ⟨hrp, ?_⟩
  intro i hi
  have hmul := sub_one_mul_add r Y.length hr
  have hlt1 : i < (List.replicate r Y).flatten.length := by
    rw [replicate_flatten_length]
    omega
  have hlt2 : Y.length + i < (List.replicate r Y).flatten.length := by
    rw [replicate_flatten_length]
    omega
  have hg1 : L[L.length - r * Y.length + i]'(by omega) =
      (X ++ (List.replicate r Y).flatten)[X.length + i]'(by
        rw [List.length_append, replicate_flatten_length]; omega) := by
    subst hL
    congr 1
    rw [List.length_append, replicate_flatten_length]
    omega
  have hg2 : L[L.length - (r - 1) * Y.length + i]'(by omega) =
      (X ++ (List.replicate r Y).flatten)[X.length + (Y.length + i)]'(by
        rw [List.length_append, replicate_flatten_length]; omega) := by
    subst hL
    congr 1
    rw [List.length_append, replicate_flatten_length]
    omega
  rw [hg1, hg2, List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
  have hsub1 : X.length + i - X.length = i := by omega
  have hsub2 : X.length + (Y.length + i) - X.length = Y.length + i := by omega
  simp only [hsub1, hsub2]
  rw [replicate_flatten_getElem r Y hY i hlt1,
      replicate_flatten_getElem r Y hY (Y.length + i) hlt2]
  have hmod : (Y.length + i) % Y.length = i % Y.length := by
    rw [Nat.add_comm, Nat.add_mod_right]
  simp [hmod]

/-- 追加一个尚未出现的整数时，curling number 降为 1。 -/
private lemma curling_append_fresh (L : List ℤ) (c : ℤ) (hc : c ∉ L) :
    k (L ++ [c]) = 1 := by
  have hne : L ++ [c] ≠ [] := by simp
  have hge : 1 ≤ k (L ++ [c]) := one_le_k hne
  by_contra hne1
  have hr2 : 2 ≤ k (L ++ [c]) := by omega
  obtain ⟨X, Y, hY, hL⟩ := k_attained hne
  obtain ⟨hrp, hper⟩ := per_of_rep (L ++ [c]) X Y (k (L ++ [c])) hY (by omega) hL
  have hYpos : 1 ≤ Y.length := List.length_pos_iff.mpr hY
  have hi_pos : 1 ≤ (k (L ++ [c]) - 1) * Y.length := by
    have : 1 ≤ k (L ++ [c]) - 1 := by omega
    exact Nat.mul_pos this hYpos
  let i := (k (L ++ [c]) - 1) * Y.length - 1
  have hi_lt : i < (k (L ++ [c]) - 1) * Y.length := by omega
  have heq := hper i hi_lt
  have hlen : (L ++ [c]).length = L.length + 1 := by simp
  have hmul := sub_one_mul_add (k (L ++ [c])) Y.length (by omega)
  have hright_idx : (L ++ [c]).length - (k (L ++ [c]) - 1) * Y.length + i = L.length := by
    omega
  have hleft_idx : (L ++ [c]).length - k (L ++ [c]) * Y.length + i = L.length - Y.length := by
    omega
  have hYle : Y.length ≤ L.length := by
    have : 2 * Y.length ≤ k (L ++ [c]) * Y.length := Nat.mul_le_mul_right Y.length hr2
    omega
  have hleft_lt : L.length - Y.length < L.length := by omega
  have h1 : (L ++ [c])[(L ++ [c]).length - k (L ++ [c]) * Y.length + i]'(by omega) =
      L[L.length - Y.length] := by
    have ha : (L ++ [c])[L.length - Y.length]'(by simp) = L[L.length - Y.length] :=
      List.getElem_append_left hleft_lt
    have hc1 : (L ++ [c])[(L ++ [c]).length - k (L ++ [c]) * Y.length + i]'(by omega) =
        (L ++ [c])[L.length - Y.length]'(by simp) := by
      congr 1
    exact hc1.trans ha
  have h2 : (L ++ [c])[(L ++ [c]).length - (k (L ++ [c]) - 1) * Y.length + i]'(by omega) = c := by
    have hb : (L ++ [c])[L.length]'(by simp) = c := by simp
    have hc2 : (L ++ [c])[(L ++ [c]).length - (k (L ++ [c]) - 1) * Y.length + i]'(by omega) =
        (L ++ [c])[L.length]'(by simp) := by
      congr 1
    exact hc2.trans hb
  have hc_in : c ∈ L := by
    rw [← h2, ← heq, h1]
    exact List.getElem_mem _
  exact hc hc_in

/-- 每步追加后，curling number 至多增加 1。 -/
private lemma k_append_le_succ (L : List ℤ) (hL : L ≠ []) (c : ℤ) :
    k (L ++ [c]) ≤ k L + 1 := by
  by_cases hr2 : k (L ++ [c]) ≤ 2
  · have := one_le_k hL
    omega
  · have hr3 : 3 ≤ k (L ++ [c]) := by omega
    have hne : L ++ [c] ≠ [] := by simp
    obtain ⟨X, Y, hY, hrep⟩ := k_attained hne
    obtain ⟨hrp, hper⟩ := per_of_rep (L ++ [c]) X Y (k (L ++ [c])) hY (by omega) hrep
    have hYpos : 1 ≤ Y.length := List.length_pos_iff.mpr hY
    have hlen : (L ++ [c]).length = L.length + 1 := by simp
    have hmul := sub_one_mul_add (k (L ++ [c])) Y.length (by omega)
    have hmul2 := sub_one_mul_add (k (L ++ [c]) - 1) Y.length (by omega)
    have hr1_le : (k (L ++ [c]) - 1) * Y.length ≤ L.length := by omega
    have hsub_per : ∀ i : ℕ, (hi : i < (k (L ++ [c]) - 1 - 1) * Y.length) →
        L[L.length - (k (L ++ [c]) - 1) * Y.length + i]'(by omega) =
          L[L.length - (k (L ++ [c]) - 1 - 1) * Y.length + i]'(by omega) := by
      intro i hi
      have hi1 : L.length - (k (L ++ [c]) - 1) * Y.length + i < L.length := by omega
      have hi2 : L.length - (k (L ++ [c]) - 1 - 1) * Y.length + i < L.length := by omega
      let j := Y.length - 1 + i
      have hj_lt : j < (k (L ++ [c]) - 1) * Y.length := by omega
      have heq := hper j hj_lt
      have ha1 : L[L.length - (k (L ++ [c]) - 1) * Y.length + i] =
          (L ++ [c])[(L ++ [c]).length - k (L ++ [c]) * Y.length + j]'(by omega) := by
        have ht1 : L[L.length - (k (L ++ [c]) - 1) * Y.length + i] =
            (L ++ [c])[L.length - (k (L ++ [c]) - 1) * Y.length + i]'(by simp; omega) :=
          (List.getElem_append_left hi1).symm
        rw [ht1]
        congr 1
        dsimp only [j]
        omega
      have ha2 : L[L.length - (k (L ++ [c]) - 1 - 1) * Y.length + i] =
          (L ++ [c])[(L ++ [c]).length - (k (L ++ [c]) - 1) * Y.length + j]'(by omega) := by
        have ht1 : L[L.length - (k (L ++ [c]) - 1 - 1) * Y.length + i] =
            (L ++ [c])[L.length - (k (L ++ [c]) - 1 - 1) * Y.length + i]'(by simp; omega) :=
          (List.getElem_append_left hi2).symm
        rw [ht1]
        congr 1
        dsimp only [j]
        omega
      rw [ha1, ha2]
      exact heq
    obtain ⟨X', Y', hY', _, hL'⟩ := has_rep_of_per L (k (L ++ [c]) - 1) Y.length (by omega) hYpos hr1_le hsub_per
    have hle : k (L ++ [c]) - 1 ≤ k L := le_csSup (bddAbove_exponents L) ⟨X', Y', hY', hL'⟩
    omega

/-- 最大公约数与做差的关系（用于 Fine-Wilf 归纳）。 -/
private lemma gcd_sub_right_of_lt {p q : ℕ} (hpq : p < q) :
    Nat.gcd p (q - p) = Nat.gcd p q := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left p (q - p))
    have h1 := Nat.gcd_dvd_left p (q - p)
    have h2 := Nat.gcd_dvd_right p (q - p)
    have hq : q = (q - p) + p := (Nat.sub_add_cancel hpq.le).symm
    conv_rhs => rw [hq]
    exact Nat.dvd_add h2 h1
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left p q)
    exact Nat.dvd_sub (Nat.gcd_dvd_right p q) (Nat.gcd_dvd_left p q)

/-- Fine-Wilf 定理（从 0 开始的自然数区间版本）。 -/
private lemma fine_wilf_zero :
    ∀ s : ℕ, ∀ f : ℕ → ℤ, ∀ len p q : ℕ,
      p + q ≤ s → 1 ≤ p → 1 ≤ q → p + q - Nat.gcd p q ≤ len →
      (∀ i : ℕ, i + p < len → f i = f (i + p)) →
      (∀ i : ℕ, i + q < len → f i = f (i + q)) →
      ∀ i : ℕ, i + Nat.gcd p q < len → f i = f (i + Nat.gcd p q) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro f len p q hsum hp hq hlen hfp hfq i hid
    wlog hpq : p ≤ q generalizing p q
    · have hlt : q < p := by omega
      have hres := this q p (by omega) hq hp (by rw [Nat.gcd_comm]; omega) hfq hfp
        (by rw [Nat.gcd_comm]; exact hid) hlt.le
      rw [Nat.gcd_comm]
      exact hres
    rcases hpq.eq_or_lt with rfl | hlt
    · simp only [Nat.gcd_self] at hid ⊢
      exact hfp i hid
    · have hgcd : Nat.gcd p (q - p) = Nat.gcd p q := gcd_sub_right_of_lt hlt
      have hdvd_p : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
      have hdvd_q : Nat.gcd p q ∣ q := Nat.gcd_dvd_right p q
      have hd_pos : 1 ≤ Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp
      have h2p_le : 2 * p ≤ len := by
        have hqp : Nat.gcd p q ≤ q - p := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdvd_q hdvd_p)
        omega
      let g : ℕ → ℤ := fun t => f (t + p)
      have hgp : ∀ t : ℕ, t + p < len - p → g t = g (t + p) := by
        intro t ht
        dsimp only [g]
        exact hfp (t + p) (by omega)
      have hgq : ∀ t : ℕ, t + (q - p) < len - p → g t = g (t + (q - p)) := by
        intro t ht
        dsimp only [g]
        have h1 : f (t + p) = f t := (hfp t (by omega)).symm
        have h2 : f t = f (t + q) := hfq t (by omega)
        have h3 : t + q = (t + (q - p)) + p := by omega
        rw [h1, h2, h3]
      have hlen' : p + (q - p) - Nat.gcd p (q - p) ≤ len - p := by
        rw [hgcd]
        omega
      have hgd : ∀ t : ℕ, t + Nat.gcd p (q - p) < len - p → g t = g (t + Nat.gcd p (q - p)) :=
        ih (p + (q - p)) (by omega) g (len - p) p (q - p) le_rfl hp (by omega) hlen' hgp hgq
      rw [hgcd] at hgd
      have hfd_tail : ∀ x : ℕ, p ≤ x → x + Nat.gcd p q < len → f x = f (x + Nat.gcd p q) := by
        intro x hpx hxd
        have hg := hgd (x - p) (by omega)
        dsimp only [g] at hg
        have hx1 : x - p + p = x := by omega
        have hx2 : x - p + Nat.gcd p q + p = x + Nat.gcd p q := by omega
        rw [hx1, hx2] at hg
        exact hg
      by_cases hpx : p ≤ i
      · exact hfd_tail i hpx hid
      · have hiltp : i < p := by omega
        have hfp_i : f i = f (i + p) := hfp i (by omega)
        by_cases hidltp : i + Nat.gcd p q < p
        · have hfp_id : f (i + Nat.gcd p q) = f (i + Nat.gcd p q + p) := hfp (i + Nat.gcd p q) (by omega)
          have htail := hfd_tail (i + p) (by omega) (by omega)
          rw [hfp_i, hfp_id]
          have hadd : i + p + Nat.gcd p q = i + Nat.gcd p q + p := by omega
          rw [← hadd]
          exact htail
        · have hidp : p ≤ i + Nat.gcd p q := by omega
          by_cases hd_eq : Nat.gcd p q = p
          · rw [hd_eq]
            exact hfp i (by rw [← hd_eq]; exact hid)
          · set d := Nat.gcd p q
            have hd_lt : d < p := lt_of_le_of_ne (Nat.le_of_dvd hp hdvd_p) hd_eq
            obtain ⟨m, hm⟩ := hdvd_p
            have hm1 : 1 ≤ m := by
              by_contra hm0
              have hm_eq : m = 0 := by omega
              rw [hm_eq] at hm
              omega
            have hp_eq : p = m * d := by rw [Nat.mul_comm] at hm; exact hm
            have hmul := sub_one_mul_add m d hm1
            have hshift := per_shift_nat f p len d hd_pos hfd_tail (m - 1) (i + d) hidp (by omega)
            have hid_eq : i + d + (m - 1) * d = i + p := by omega
            rw [hid_eq] at hshift
            exact hfp_i.trans hshift.symm

/-- Fine-Wilf 定理（任意自然数区间 `[a, b)` 版本）。 -/
private lemma fine_wilf_nat (w : ℕ → ℤ) (a b p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hlen : a + (p + q - Nat.gcd p q) ≤ b)
    (hwp : ∀ i : ℕ, a ≤ i → i + p < b → w i = w (i + p))
    (hwq : ∀ i : ℕ, a ≤ i → i + q < b → w i = w (i + q)) :
    ∀ i : ℕ, a ≤ i → i + Nat.gcd p q < b → w i = w (i + Nat.gcd p q) := by
  intro i hai hid
  let f : ℕ → ℤ := fun t => w (a + t)
  have hfp : ∀ t : ℕ, t + p < b - a → f t = f (t + p) := by
    intro t ht
    dsimp only [f]
    have heq := hwp (a + t) (by omega) (by omega)
    rw [show a + (t + p) = a + t + p by omega]
    exact heq
  have hfq : ∀ t : ℕ, t + q < b - a → f t = f (t + q) := by
    intro t ht
    dsimp only [f]
    have heq := hwq (a + t) (by omega) (by omega)
    rw [show a + (t + q) = a + t + q by omega]
    exact heq
  have res := fine_wilf_zero (p + q) f (b - a) p q le_rfl hp hq (by omega) hfp hfq (i - a) (by omega)
  dsimp only [f] at res
  have hx1 : a + (i - a) = i := by omega
  have hx2 : a + (i - a + Nat.gcd p q) = i + Nat.gcd p q := by omega
  rw [hx1, hx2] at res
  exact res

/-- Fine-Wilf 定理（任意整数区间 `[a, b)` 版本）。 -/
private lemma fine_wilf_int (z : ℤ → ℤ) (a b : ℤ) (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hlen : a + ((p + q - Nat.gcd p q : ℕ) : ℤ) ≤ b)
    (hzp : ∀ x : ℤ, a ≤ x → x + (p : ℤ) < b → z x = z (x + (p : ℤ)))
    (hzq : ∀ x : ℤ, a ≤ x → x + (q : ℤ) < b → z x = z (x + (q : ℤ))) :
    ∀ x : ℤ, a ≤ x → x + ((Nat.gcd p q : ℕ) : ℤ) < b →
      z x = z (x + ((Nat.gcd p q : ℕ) : ℤ)) := by
  intro x hax hxd
  let len : ℕ := (b - a).toNat
  have hba : 0 ≤ b - a := by
    have hnonneg : (0 : ℤ) ≤ ((p + q - Nat.gcd p q : ℕ) : ℤ) := Int.natCast_nonneg _
    omega
  have hlen_eq : (len : ℤ) = b - a := Int.toNat_of_nonneg hba
  let f : ℕ → ℤ := fun t => z (a + (t : ℤ))
  have hfp : ∀ t : ℕ, t + p < len → f t = f (t + p) := by
    intro t ht
    dsimp only [f]
    have hlt : a + (t : ℤ) + (p : ℤ) < b := by omega
    have heq := hzp (a + (t : ℤ)) (by omega) hlt
    push_cast
    rw [show a + ((t : ℤ) + (p : ℤ)) = a + (t : ℤ) + (p : ℤ) by ring]
    exact heq
  have hfq : ∀ t : ℕ, t + q < len → f t = f (t + q) := by
    intro t ht
    dsimp only [f]
    have hlt : a + (t : ℤ) + (q : ℤ) < b := by omega
    have heq := hzq (a + (t : ℤ)) (by omega) hlt
    push_cast
    rw [show a + ((t : ℤ) + (q : ℤ)) = a + (t : ℤ) + (q : ℤ) by ring]
    exact heq
  have hlen_nat : p + q - Nat.gcd p q ≤ len := by omega
  let t : ℕ := (x - a).toNat
  have ht_eq : (t : ℤ) = x - a := Int.toNat_of_nonneg (by omega)
  have ht_lt : t + Nat.gcd p q < len := by omega
  have res := fine_wilf_zero (p + q) f len p q le_rfl hp hq hlen_nat hfp hfq t ht_lt
  dsimp only [f] at res
  have hx1 : a + (t : ℤ) = x := by omega
  have hx2 : a + ((t + Nat.gcd p q : ℕ) : ℤ) = x + ((Nat.gcd p q : ℕ) : ℤ) := by
    push_cast
    omega
  rw [hx1, hx2] at res
  exact res

/- ### 模块 2：后缀周期转换、单调性与循环半立方覆盖排除（MRS 立方定理） -/

/-- 自然数区间上同余位置在周期区间内相等。 -/
private lemma eq_of_mod_eq_on_per_nat (w : ℕ → ℤ) (a b P : ℕ) (hP : 1 ≤ P)
    (hper : ∀ i : ℕ, a ≤ i → i + P < b → w i = w (i + P))
    (u v : ℕ) (hu1 : a ≤ u) (hu2 : u < b) (hv1 : a ≤ v) (hv2 : v < b)
    (hmod : u % P = v % P) : w u = w v := by
  wlog huv : u ≤ v generalizing u v
  · exact (this v u hv1 hv2 hu1 hu2 hmod.symm (by omega)).symm
  have hdiv_le : u / P ≤ v / P := Nat.div_le_div_right huv
  have hu_eq : u = (u / P) * P + u % P := by
    have := Nat.div_add_mod u P
    nlinarith
  have hv_eq : v = (v / P) * P + v % P := by
    have := Nat.div_add_mod v P
    nlinarith
  let t : ℕ := v / P - u / P
  have hvt : v = u + t * P := by
    have hmul : (v / P - u / P) * P + u / P * P = v / P * P := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hdiv_le]
    dsimp only [t]
    omega
  rw [hvt]
  exact per_shift_nat w a b P hP hper t u hu1 (by rw [← hvt]; exact hv2)

/-- 若周期 `P` 区间 `[a, b)` 的一个长度不少于 `P` 的子区间有周期 `d ∣ P`，则整个 `[a, b)` 有周期 `d`。 -/
private lemma per_of_sub_period_nat (w : ℕ → ℤ) (a b a' b' P d : ℕ)
    (hP : 1 ≤ P) (hd : 1 ≤ d) (hdP : d ∣ P)
    (ha' : a ≤ a') (hb' : b' ≤ b) (hlen : a' + P ≤ b')
    (hperP : ∀ i : ℕ, a ≤ i → i + P < b → w i = w (i + P))
    (hperd : ∀ i : ℕ, a' ≤ i → i + d < b' → w i = w (i + d)) :
    ∀ i : ℕ, a ≤ i → i + d < b → w i = w (i + d) := by
  intro i hai hid
  by_cases hd_eq : d = P
  · subst hd_eq
    exact hperP i hai hid
  have hd_lt : d < P := lt_of_le_of_ne (Nat.le_of_dvd hP hdP) hd_eq
  let r : ℕ := i % P
  have hrP : r < P := Nat.mod_lt i hP
  let x₀ : ℕ := a' + ((i + P - a' % P) % P)
  have hx₀_mod : x₀ % P = i % P := by
    have ha'_lt : a' % P < P := Nat.mod_lt a' hP
    dsimp only [x₀]
    calc
      (a' + (i + P - a' % P) % P) % P
        = (a' + (i + P - a' % P)) % P := Nat.add_mod_mod _ _ _
      _ = (a' % P + (i + P - a' % P) % P) % P := Nat.add_mod _ _ _
      _ = (a' % P + (i + P - a' % P)) % P := Nat.add_mod_mod _ _ _
      _ = (i + P) % P := by
        have hsum : a' % P + (i + P - a' % P) = i + P := by omega
        rw [hsum]
      _ = i % P := Nat.add_mod_right i P
  have hx₀_ge : a' ≤ x₀ := by omega
  have hx₀_lt : x₀ < a' + P := by
    dsimp only [x₀]
    have := Nat.mod_lt (i + P - a' % P) hP
    omega
  have hw_x₀ : w i = w x₀ :=
    eq_of_mod_eq_on_per_nat w a b P hP hperP i x₀ hai (by omega) (by omega) (by omega) hx₀_mod.symm
  by_cases hx₀d : x₀ + d < a' + P
  · have hstep := hperd x₀ hx₀_ge (by omega)
    have hmod2 : (x₀ + d) % P = (i + d) % P := by
      calc
        (x₀ + d) % P = (x₀ % P + d % P) % P := Nat.add_mod _ _ _
        _ = (i % P + d % P) % P := by rw [hx₀_mod]
        _ = (i + d) % P := (Nat.add_mod _ _ _).symm
    have hw_x₀d : w (x₀ + d) = w (i + d) :=
      eq_of_mod_eq_on_per_nat w a b P hP hperP (x₀ + d) (i + d)
        (by omega) (by omega) (by omega) hid hmod2
    exact hw_x₀.trans (hstep.trans hw_x₀d)
  · obtain ⟨m, hm⟩ := hdP
    have hm2 : 2 ≤ m := by
      by_contra hm_lt
      have hm_le : m ≤ 1 := by omega
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · simp at hm; omega
      · simp at hm; exact hd_eq hm.symm
    have hP_eq : P = m * d := by rw [hm, Nat.mul_comm]
    let y₀ : ℕ := x₀ + d - P
    have hy₀_ge : a' ≤ y₀ := by omega
    have hy₀_shift : y₀ + (m - 1) * d = x₀ := by
      have hmul := sub_one_mul_add m d (by omega)
      omega
    have hy₀_eq : w y₀ = w x₀ := by
      have hsh := per_shift_nat w a' b' d hd hperd (m - 1) y₀ hy₀_ge (by omega)
      rw [hy₀_shift] at hsh
      exact hsh
    have hy₀_mod : y₀ % P = (i + d) % P := by
      have hy_add : y₀ + P = x₀ + d := by omega
      calc
        y₀ % P = (y₀ + P) % P := by rw [Nat.add_mod_right]
        _ = (x₀ + d) % P := by rw [hy_add]
        _ = (x₀ % P + d % P) % P := Nat.add_mod _ _ _
        _ = (i % P + d % P) % P := by rw [hx₀_mod]
        _ = (i + d) % P := (Nat.add_mod _ _ _).symm
    have hw_y₀ : w y₀ = w (i + d) :=
      eq_of_mod_eq_on_per_nat w a b P hP hperP y₀ (i + d)
        (by omega) (by omega) (by omega) hid hy₀_mod
    exact hw_x₀.trans (hy₀_eq.symm.trans hw_y₀)

/-- 整数指标上同余位置在周期区间内相等。 -/
private lemma eq_of_mod_eq_on_per_int (z : ℤ → ℤ) (a b : ℤ) (P : ℕ) (hP : 1 ≤ P)
    (hper : ∀ x : ℤ, a ≤ x → x + (P : ℤ) < b → z x = z (x + (P : ℤ)))
    (u v : ℤ) (hu1 : a ≤ u) (hu2 : u < b) (hv1 : a ≤ v) (hv2 : v < b)
    (hdvd : (P : ℤ) ∣ v - u) : z u = z v := by
  wlog huv : u ≤ v generalizing u v
  · have hdvd' : (P : ℤ) ∣ u - v := by
      obtain ⟨k, hk⟩ := hdvd
      exact ⟨-k, by linarith⟩
    exact (this v u hv1 hv2 hu1 hu2 hdvd' (by omega)).symm
  obtain ⟨k, hk⟩ := hdvd
  have hk_nonneg : 0 ≤ k := by
    have hPpos : (0 : ℤ) < (P : ℤ) := by omega
    nlinarith
  let t : ℕ := k.toNat
  have ht_eq : (t : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
  have hvt : v = u + ((t * P : ℕ) : ℤ) := by
    push_cast
    rw [ht_eq]
    linarith
  rw [hvt]
  exact per_shift_int z a b P hP hper t u hu1 (by rw [← hvt]; exact hv2)

/-- 整数指标：若周期 `P` 区间 `[a, b)` 的长度不少于 `P` 的子区间有周期 `d ∣ P`，则 `[a, b)` 全有周期 `d`。 -/
private lemma per_of_sub_period_int (z : ℤ → ℤ) (a b a' b' : ℤ) (P d : ℕ)
    (hP : 1 ≤ P) (hd : 1 ≤ d) (hdP : d ∣ P)
    (ha' : a ≤ a') (hb' : b' ≤ b) (hlen : a' + (P : ℤ) ≤ b')
    (hperP : ∀ x : ℤ, a ≤ x → x + (P : ℤ) < b → z x = z (x + (P : ℤ)))
    (hperd : ∀ x : ℤ, a' ≤ x → x + (d : ℤ) < b' → z x = z (x + (d : ℤ))) :
    ∀ x : ℤ, a ≤ x → x + (d : ℤ) < b → z x = z (x + (d : ℤ)) := by
  intro x hax hxd
  by_cases hd_eq : d = P
  · subst hd_eq
    exact hperP x hax hxd
  have hd_lt : d < P := lt_of_le_of_ne (Nat.le_of_dvd hP hdP) hd_eq
  let rem : ℤ := (x - a') % (P : ℤ)
  have hPpos : (0 : ℤ) < (P : ℤ) := by omega
  have hrem0 : 0 ≤ rem := Int.emod_nonneg _ (by omega)
  have hremP : rem < (P : ℤ) := Int.emod_lt_of_pos _ hPpos
  let x₀ : ℤ := a' + rem
  have hx₀_dvd : (P : ℤ) ∣ x₀ - x := by
    have hdiv := Int.mul_ediv_add_emod (x - a') (P : ℤ)
    refine ⟨-((x - a') / (P : ℤ)), ?_⟩
    dsimp only [x₀, rem]
    linarith
  have hz_x₀ : z x = z x₀ :=
    eq_of_mod_eq_on_per_int z a b P hP hperP x x₀ hax (by omega) (by omega) (by omega) hx₀_dvd
  by_cases hx₀d : x₀ + (d : ℤ) < a' + (P : ℤ)
  · have hstep := hperd x₀ (by omega) (by omega)
    have hdvd2 : (P : ℤ) ∣ (x + (d : ℤ)) - (x₀ + (d : ℤ)) := by
      obtain ⟨k, hk⟩ := hx₀_dvd
      exact ⟨-k, by linarith⟩
    have hz_x₀d : z (x₀ + (d : ℤ)) = z (x + (d : ℤ)) :=
      eq_of_mod_eq_on_per_int z a b P hP hperP (x₀ + (d : ℤ)) (x + (d : ℤ))
        (by omega) (by omega) (by omega) hxd hdvd2
    exact hz_x₀.trans (hstep.trans hz_x₀d)
  · obtain ⟨m, hm⟩ := hdP
    have hm2 : 2 ≤ m := by
      by_contra hm_lt
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · simp at hm; omega
      · simp at hm; exact hd_eq hm.symm
    have hP_eq : P = m * d := by rw [hm, Nat.mul_comm]
    let y₀ : ℤ := x₀ + (d : ℤ) - (P : ℤ)
    have hy₀_ge : a' ≤ y₀ := by omega
    have hy₀_shift : y₀ + (((m - 1) * d : ℕ) : ℤ) = x₀ := by
      have hmul := sub_one_mul_add m d (by omega)
      have h1 : (((m - 1) * d : ℕ) : ℤ) + (d : ℤ) = (P : ℤ) := by
        exact_mod_cast (by rw [hmul, ← hP_eq])
      dsimp only [y₀]
      linarith
    have hy₀_eq : z y₀ = z x₀ := by
      have hsh := per_shift_int z a' b' d hd hperd (m - 1) y₀ hy₀_ge (by rw [hy₀_shift]; omega)
      rw [hy₀_shift] at hsh
      exact hsh
    have hdvd2 : (P : ℤ) ∣ (x + (d : ℤ)) - y₀ := by
      obtain ⟨k, hk⟩ := hx₀_dvd
      exact ⟨1 - k, by dsimp only [y₀]; linarith⟩
    have hz_y₀ : z y₀ = z (x + (d : ℤ)) :=
      eq_of_mod_eq_on_per_int z a b P hP hperP y₀ (x + (d : ℤ))
        (by omega) (by omega) (by omega) hxd hdvd2
    exact hz_x₀.trans (hy₀_eq.symm.trans hz_y₀)

/-- 自然数指标立方等价于结尾周期。 -/
private lemma cube_iff_per_nat (w : ℕ → ℤ) (n p : ℕ) (hp : 1 ≤ p) (hpn : 3 * p ≤ n) :
    (∀ i : ℕ, i < 2 * p → w (n - 3 * p + i) = w (n - 2 * p + i)) ↔
      (∀ j : ℕ, n - 3 * p ≤ j → j + p < n → w j = w (j + p)) := by
  constructor
  · intro h j hj1 hj2
    have heq := h (j - (n - 3 * p)) (by omega)
    have h1 : n - 3 * p + (j - (n - 3 * p)) = j := by omega
    have h2 : n - 2 * p + (j - (n - 3 * p)) = j + p := by omega
    rw [h1, h2] at heq
    exact heq
  · intro h i hi
    have h1 : n - 3 * p + i + p = n - 2 * p + i := by omega
    rw [← h1]
    exact h (n - 3 * p + i) (by omega) (by omega)

/-- 整数指标立方等价于结尾周期。 -/
private lemma cube_iff_per_int (z : ℤ → ℤ) (c : ℤ) (p : ℕ) :
    (∀ i : ℕ, i < 2 * p → z (c - 3 * (p : ℤ) + (i : ℤ)) = z (c - 2 * (p : ℤ) + (i : ℤ))) ↔
      (∀ x : ℤ, c - 3 * (p : ℤ) ≤ x → x + (p : ℤ) < c → z x = z (x + (p : ℤ))) := by
  constructor
  · intro h x hx1 hx2
    have hnn : 0 ≤ x - (c - 3 * (p : ℤ)) := by omega
    let i : ℕ := (x - (c - 3 * (p : ℤ))).toNat
    have hi_eq : (i : ℤ) = x - (c - 3 * (p : ℤ)) := Int.toNat_of_nonneg hnn
    have hi_lt : i < 2 * p := by omega
    have heq := h i hi_lt
    have hx1' : c - 3 * (p : ℤ) + (i : ℤ) = x := by omega
    have hx2' : c - 2 * (p : ℤ) + (i : ℤ) = x + (p : ℤ) := by omega
    rw [hx1', hx2'] at heq
    exact heq
  · intro h i hi
    have h1 : c - 3 * (p : ℤ) + (i : ℤ) + (p : ℤ) = c - 2 * (p : ℤ) + (i : ℤ) := by ring
    rw [← h1]
    exact h (c - 3 * (p : ℤ) + (i : ℤ)) (by omega) (by omega)

/-- 最小立方周期倒退单调性：若 `p` 是位置 `n` 的最小立方周期，且 `n - p` 有立方周期 `r`，则 `p ≤ r`。 -/
private lemma cube_backward_mono (w : ℕ → ℤ) (n p r : ℕ)
    (hp : 1 ≤ p) (hp3 : 3 * p ≤ n)
    (hcp : ∀ i : ℕ, i < 2 * p → w (n - 3 * p + i) = w (n - 2 * p + i))
    (hp_min : ∀ q : ℕ, 1 ≤ q → 3 * q ≤ n →
      (∀ i : ℕ, i < 2 * q → w (n - 3 * q + i) = w (n - 2 * q + i)) → p ≤ q)
    (hr : 1 ≤ r) (hr3 : 3 * r ≤ n - p)
    (hcr : ∀ i : ℕ, i < 2 * r → w (n - p - 3 * r + i) = w (n - p - 2 * r + i)) :
    p ≤ r := by
  by_contra hlt
  have hrp : r < p := by omega
  have hper_p : ∀ j : ℕ, n - 3 * p ≤ j → j + p < n → w j = w (j + p) :=
    (cube_iff_per_nat w n p hp hp3).mp hcp
  have hper_r : ∀ j : ℕ, n - p - 3 * r ≤ j → j + r < n - p → w j = w (j + r) :=
    (cube_iff_per_nat w (n - p) r hr hr3).mp hcr
  by_cases h3r : 3 * r ≤ 2 * p
  · have hcr_n : ∀ i : ℕ, i < 2 * r → w (n - 3 * r + i) = w (n - 2 * r + i) := by
      intro i hi
      have h1 : w (n - p - 3 * r + i) = w (n - 3 * r + i) := by
        have := hper_p (n - p - 3 * r + i) (by omega) (by omega)
        have ha : n - p - 3 * r + i + p = n - 3 * r + i := by omega
        rw [ha] at this
        exact this
      have h2 : w (n - p - 2 * r + i) = w (n - 2 * r + i) := by
        have := hper_p (n - p - 2 * r + i) (by omega) (by omega)
        have ha : n - p - 2 * r + i + p = n - 2 * r + i := by omega
        rw [ha] at this
        exact this
      have hmid := hcr i hi
      exact h1.symm.trans (hmid.trans h2)
    have hle := hp_min r hr (by omega) hcr_n
    omega
  · have h2p3r : 2 * p < 3 * r := by omega
    have hfw : ∀ j : ℕ, n - 3 * p ≤ j → j + Nat.gcd p r < n - p →
        w j = w (j + Nat.gcd p r) := by
      apply fine_wilf_nat w (n - 3 * p) (n - p) p r hp hr
      · have := Nat.gcd_pos_of_pos_left r hp
        omega
      · intro j hj1 hj2
        exact hper_p j hj1 (by omega)
      · intro j hj1 hj2
        exact hper_r j (by omega) hj2
    let d := Nat.gcd p r
    have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_left r hp
    have hd_le : d ≤ r := Nat.gcd_le_right p hr
    have hd_lt : d < p := by omega
    have hd_dvd : d ∣ p := Nat.gcd_dvd_left p r
    have h3d : 3 * d ≤ 2 * p := by
      obtain ⟨m, hm⟩ := hd_dvd
      have hm2 : 2 ≤ m := by
        by_contra hmlt
        rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
        · simp at hm; omega
        · simp at hm; omega
      have : p = m * d := by rw [hm, Nat.mul_comm]
      nlinarith
    have hcd_n : ∀ i : ℕ, i < 2 * d → w (n - 3 * d + i) = w (n - 2 * d + i) := by
      intro i hi
      have h1 : w (n - 3 * d + i - p) = w (n - 3 * d + i) := by
        have := hper_p (n - 3 * d + i - p) (by omega) (by omega)
        have ha : n - 3 * d + i - p + p = n - 3 * d + i := by omega
        rw [ha] at this
        exact this
      have h2 : w (n - 2 * d + i - p) = w (n - 2 * d + i) := by
        have := hper_p (n - 2 * d + i - p) (by omega) (by omega)
        have ha : n - 2 * d + i - p + p = n - 2 * d + i := by omega
        rw [ha] at this
        exact this
      have hmid : w (n - 3 * d + i - p) = w (n - 2 * d + i - p) := by
        have := hfw (n - 3 * d + i - p) (by omega) (by omega)
        have ha : n - 3 * d + i - p + d = n - 2 * d + i - p := by omega
        rw [ha] at this
        exact this
      exact h1.symm.trans (hmid.trans h2)
    have hle := hp_min d hd1 (by omega) hcd_n
    omega

/-- 一致有界引理：在普遍局部立方存在性下，最小立方周期在 `[N₁, ∞)` 上一致有界。 -/
private lemma min_cube_period_bdd (w : ℕ → ℤ) (N : ℕ)
    (hcov : ∀ n : ℕ, N ≤ n → ∃ p : ℕ, 1 ≤ p ∧ 3 * p ≤ n ∧
      ∀ i : ℕ, i < 2 * p → w (n - 3 * p + i) = w (n - 2 * p + i)) :
    ∃ M N₁ : ℕ, 1 ≤ M ∧ 3 ≤ N₁ ∧ N ≤ N₁ ∧
      ∀ n : ℕ, N₁ ≤ n → ∃ p : ℕ, 1 ≤ p ∧ p ≤ M ∧ 3 * p ≤ n ∧
        ∀ i : ℕ, i < 2 * p → w (n - 3 * p + i) = w (n - 2 * p + i) := by
  classical
  let N₁ := max N 3
  have hN1_ge : N ≤ N₁ := le_max_left N 3
  have hN1_3 : 3 ≤ N₁ := le_max_right N 3
  let minP : ℕ → ℕ := fun n =>
    if h : ∃ p : ℕ, 1 ≤ p ∧ 3 * p ≤ n ∧
        ∀ i : ℕ, i < 2 * p → w (n - 3 * p + i) = w (n - 2 * p + i)
    then Nat.find h else 0
  have hminP_spec : ∀ n : ℕ, N ≤ n →
      1 ≤ minP n ∧ 3 * minP n ≤ n ∧
        (∀ i : ℕ, i < 2 * minP n → w (n - 3 * minP n + i) = w (n - 2 * minP n + i)) ∧
        (∀ q : ℕ, 1 ≤ q → 3 * q ≤ n →
          (∀ i : ℕ, i < 2 * q → w (n - 3 * q + i) = w (n - 2 * q + i)) → minP n ≤ q) := by
    intro n hn
    have hex := hcov n hn
    dsimp only [minP]
    rw [dif_pos hex]
    obtain ⟨hp1, hp3, hcp⟩ := Nat.find_spec hex
    refine ⟨hp1, hp3, hcp, ?_⟩
    intro q hq1 hq3 hcq
    exact Nat.find_min' hex ⟨hq1, hq3, hcq⟩
  let M : ℕ := (Finset.Ico N₁ (2 * N₁)).sup minP
  have hN1_mem : N₁ ∈ Finset.Ico N₁ (2 * N₁) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hM1 : 1 ≤ M := by
    have h1 := (hminP_spec N₁ hN1_ge).1
    have h2 : minP N₁ ≤ M := Finset.le_sup hN1_mem
    omega
  have hle_M : ∀ n : ℕ, N₁ ≤ n → minP n ≤ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h2n : n < 2 * N₁
      · exact Finset.le_sup (Finset.mem_Ico.mpr ⟨hn, h2n⟩)
      · have h2N1_le : 2 * N₁ ≤ n := by omega
        obtain ⟨hp1, hp3, hcp, hp_min⟩ := hminP_spec n (le_trans hN1_ge hn)
        have hstep_ge : N₁ ≤ n - minP n := by omega
        have hstep_lt : n - minP n < n := by omega
        obtain ⟨hr1, hr3, hcr, _⟩ := hminP_spec (n - minP n) (le_trans hN1_ge hstep_ge)
        have hmono : minP n ≤ minP (n - minP n) :=
          cube_backward_mono w n (minP n) (minP (n - minP n)) hp1 hp3 hcp hp_min hr1 hr3 hcr
        exact le_trans hmono (ih (n - minP n) hstep_lt hstep_ge)
  refine ⟨M, N₁, hM1, hN1_3, hN1_ge, ?_⟩
  intro n hn
  obtain ⟨hp1, hp3, hcp, _⟩ := hminP_spec n (le_trans hN1_ge hn)
  exact ⟨minP n, hp1, hle_M n hn, hp3, hcp⟩

/-- 双向序列在任意 `q` 整数倍平移下的周期性。 -/
private lemma z_shift_q (z : ℤ → ℤ) (q : ℕ) (hzq : ∀ x : ℤ, z x = z (x + (q : ℤ))) :
    ∀ k : ℤ, ∀ x : ℤ, z (x + k * (q : ℤ)) = z x := by
  have hnat : ∀ n : ℕ, ∀ x : ℤ, z (x + (n : ℤ) * (q : ℤ)) = z x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have heq : x + ((n + 1 : ℕ) : ℤ) * (q : ℤ) = (x + (n : ℤ) * (q : ℤ)) + (q : ℤ) := by
        push_cast; ring
      rw [heq, ← hzq, ih]
  have hneg : ∀ n : ℕ, ∀ x : ℤ, z (x - (n : ℤ) * (q : ℤ)) = z x := by
    intro n x
    have := hnat n (x - (n : ℤ) * (q : ℤ))
    have hadd : x - (n : ℤ) * (q : ℤ) + (n : ℤ) * (q : ℤ) = x := by ring
    rw [hadd] at this
    exact this.symm
  intro k x
  rcases Int.le_total 0 k with hk | hk
  · let n := k.toNat
    have hn : (n : ℤ) = k := Int.toNat_of_nonneg hk
    rw [← hn]
    exact hnat n x
  · let n := (-k).toNat
    have hn : (n : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have hk_eq : x + k * (q : ℤ) = x - (n : ℤ) * (q : ℤ) := by
      rw [hn]; ring
    rw [hk_eq]
    exact hneg n x

/-- 向左延拓直到撞上 `0`（精确给出 `c = k * P` 且 `[-2 * P, c)` 均具周期 `P`）。 -/
private lemma left_extend_until_zero (z : ℤ → ℤ) (q P c : ℕ)
    (hq : 2 ≤ q) (hP1 : 1 ≤ P) (hPq : 2 * P < q)
    (hc1 : 1 ≤ c) (hcq : c < q)
    (hzq : ∀ x : ℤ, z x = z (x + (q : ℤ)))
    (hz_min : ∀ d : ℕ, 1 ≤ d → d < q → ∃ x : ℤ, z x ≠ z (x + (d : ℤ)))
    (hcover : ∀ j : ℕ, 1 ≤ j → j < q → ∃ r : ℕ, 1 ≤ r ∧ r ≤ P ∧
      ∀ i : ℕ, i < 2 * r → z ((j : ℤ) - 3 * (r : ℤ) + (i : ℤ)) = z ((j : ℤ) - 2 * (r : ℤ) + (i : ℤ)))
    (hc_cube : ∀ i : ℕ, i < 2 * P → z ((c : ℤ) - 3 * (P : ℤ) + (i : ℤ)) = z ((c : ℤ) - 2 * (P : ℤ) + (i : ℤ)))
    (hc_min : ∀ r : ℕ, 1 ≤ r → r < P →
      ¬ ∀ i : ℕ, i < 2 * r → z ((c : ℤ) - 3 * (r : ℤ) + (i : ℤ)) = z ((c : ℤ) - 2 * (r : ℤ) + (i : ℤ))) :
    ∃ k : ℕ, 1 ≤ k ∧ (c : ℤ) = (k : ℤ) * (P : ℤ) ∧
      ∀ x : ℤ, -(2 * (P : ℤ)) ≤ x → x + (P : ℤ) < (c : ℤ) → z x = z (x + (P : ℤ)) := by
  have hext : ∀ t : ℕ,
      (∀ s : ℕ, 1 ≤ s → s ≤ t → ¬ ((q : ℤ) ∣ (c : ℤ) - (s : ℤ) * (P : ℤ))) →
      ∀ x : ℤ, (c : ℤ) - ((t + 3 : ℕ) : ℤ) * (P : ℤ) ≤ x → x + (P : ℤ) < (c : ℤ) →
        z x = z (x + (P : ℤ)) := by
    intro t
    induction t with
    | zero =>
      intro _ x hx1 hx2
      exact (cube_iff_per_int z (c : ℤ) P).mp hc_cube x (by push_cast at hx1 ⊢; linarith) hx2
    | succ t ih =>
      intro hnodvd x hx1 hx2
      have hper_prev := ih (fun s hs1 hst => hnodvd s hs1 (Nat.le_succ_of_le hst))
      let x₀ : ℤ := (c : ℤ) - ((t + 1 : ℕ) : ℤ) * (P : ℤ)
      have hx₀_ndvd : ¬ ((q : ℤ) ∣ x₀) := hnodvd (t + 1) (by omega) le_rfl
      let rem : ℤ := x₀ % (q : ℤ)
      have hqpos : (0 : ℤ) < (q : ℤ) := by omega
      have hrem0 : 0 ≤ rem := Int.emod_nonneg _ (by omega)
      have hremq : rem < (q : ℤ) := Int.emod_lt_of_pos _ hqpos
      have hrem_ne0 : rem ≠ 0 := by
        intro h0
        exact hx₀_ndvd (Int.dvd_of_emod_eq_zero h0)
      let m : ℕ := rem.toNat
      have hm1 : 1 ≤ m := by omega
      have hmq : m < q := by omega
      have hx₀_eq : ∃ k : ℤ, x₀ = (m : ℤ) + k * (q : ℤ) := by
        refine ⟨x₀ / (q : ℤ), ?_⟩
        have hdiv := Int.mul_ediv_add_emod x₀ (q : ℤ)
        have hm_eq : (m : ℤ) = rem := Int.toNat_of_nonneg hrem0
        rw [hm_eq]
        dsimp only [rem]
        linarith
      obtain ⟨k_q, hk_q⟩ := hx₀_eq
      obtain ⟨r, hr1, hrP, hcr_m⟩ := hcover m hm1 hmq
      have hcr_x₀ : ∀ i : ℕ, i < 2 * r →
          z (x₀ - 3 * (r : ℤ) + (i : ℤ)) = z (x₀ - 2 * (r : ℤ) + (i : ℤ)) := by
        intro i hi
        have ha : x₀ - 3 * (r : ℤ) + (i : ℤ) = (m : ℤ) - 3 * (r : ℤ) + (i : ℤ) + k_q * (q : ℤ) := by
          rw [hk_q]; ring
        have hb : x₀ - 2 * (r : ℤ) + (i : ℤ) = (m : ℤ) - 2 * (r : ℤ) + (i : ℤ) + k_q * (q : ℤ) := by
          rw [hk_q]; ring
        rw [ha, hb, z_shift_q z q hzq k_q, z_shift_q z q hzq k_q]
        exact hcr_m i hi
      by_cases hr_eq : r = P
      · subst r
        have hper_x₀ : ∀ y : ℤ, (c : ℤ) - ((t + 4 : ℕ) : ℤ) * (P : ℤ) ≤ y →
            y + (P : ℤ) < x₀ → z y = z (y + (P : ℤ)) := by
          intro y hy1 hy2
          apply (cube_iff_per_int z x₀ P).mp hcr_x₀
          · push_cast at hy1 ⊢
            dsimp only [x₀]
            push_cast
            linarith
          · exact hy2
        by_cases hx_left : x + (P : ℤ) < x₀
        · exact hper_x₀ x hx1 hx_left
        · have hge : (c : ℤ) - ((t + 3 : ℕ) : ℤ) * (P : ℤ) ≤ x := by
            dsimp only [x₀] at hx_left
            push_cast at hx_left ⊢
            linarith
          exact hper_prev x hge hx2
      · have hr_lt : r < P := lt_of_le_of_ne hrP hr_eq
        have hper_r : ∀ y : ℤ, x₀ - 3 * (r : ℤ) ≤ y → y + (r : ℤ) < x₀ →
            z y = z (y + (r : ℤ)) := (cube_iff_per_int z x₀ r).mp hcr_x₀
        have hx0_mul : (((t + 1 : ℕ) : ℤ)) * (P : ℤ) = (t : ℤ) * (P : ℤ) + (P : ℤ) := by
          push_cast; ring
        have h3_mul : (((t + 3 : ℕ) : ℤ)) * (P : ℤ) = (t : ℤ) * (P : ℤ) + 3 * (P : ℤ) := by
          push_cast; ring
        have htp_mul : (((t + 1) * P : ℕ) : ℤ) = (t : ℤ) * (P : ℤ) + (P : ℤ) := by
          push_cast; ring
        by_cases h3r : 3 * r ≤ 2 * P
        · exfalso
          apply hc_min r hr1 hr_lt
          intro i hi
          have hsh1 := per_shift_int z ((c : ℤ) - ((t + 3 : ℕ) : ℤ) * (P : ℤ)) (c : ℤ) P hP1
            hper_prev (t + 1) (x₀ - 3 * (r : ℤ) + (i : ℤ)) (by
              dsimp only [x₀]; rw [hx0_mul, h3_mul]; omega) (by
              dsimp only [x₀]; rw [hx0_mul, htp_mul]; omega)
          have hsh2 := per_shift_int z ((c : ℤ) - ((t + 3 : ℕ) : ℤ) * (P : ℤ)) (c : ℤ) P hP1
            hper_prev (t + 1) (x₀ - 2 * (r : ℤ) + (i : ℤ)) (by
              dsimp only [x₀]; rw [hx0_mul, h3_mul]; omega) (by
              dsimp only [x₀]; rw [hx0_mul, htp_mul]; omega)
          have ha : x₀ - 3 * (r : ℤ) + (i : ℤ) + (((t + 1) * P : ℕ) : ℤ) =
              (c : ℤ) - 3 * (r : ℤ) + (i : ℤ) := by
            dsimp only [x₀]; push_cast; ring
          have hb : x₀ - 2 * (r : ℤ) + (i : ℤ) + (((t + 1) * P : ℕ) : ℤ) =
              (c : ℤ) - 2 * (r : ℤ) + (i : ℤ) := by
            dsimp only [x₀]; push_cast; ring
          rw [ha] at hsh1
          rw [hb] at hsh2
          exact hsh1.symm.trans ((hcr_x₀ i hi).trans hsh2)
        · have h2P3r : 2 * P < 3 * r := by omega
          have hfw : ∀ y : ℤ, (c : ℤ) - ((t + 3 : ℕ) : ℤ) * (P : ℤ) ≤ y →
              y + ((Nat.gcd P r : ℕ) : ℤ) < x₀ → z y = z (y + ((Nat.gcd P r : ℕ) : ℤ)) := by
            apply fine_wilf_int z ((c : ℤ) - ((t + 3 : ℕ) : ℤ) * (P : ℤ)) x₀ P r hP1 hr1
            · have := Nat.gcd_pos_of_pos_left r hP1
              have hle_gcd : Nat.gcd P r ≤ P + r := le_trans (Nat.gcd_le_left r hP1) (Nat.le_add_right _ _)
              rw [Nat.cast_sub hle_gcd]
              dsimp only [x₀]; rw [hx0_mul, h3_mul]; push_cast; omega
            · intro y hy1 hy2
              exact hper_prev y hy1 (by dsimp only [x₀] at hy2; rw [hx0_mul] at hy2; omega)
            · intro y hy1 hy2
              exact hper_r y (by dsimp only [x₀] at hy1 ⊢; rw [h3_mul] at hy1; rw [hx0_mul]; omega) hy2
          let d := Nat.gcd P r
          have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_left r hP1
          have hd_le : d ≤ r := Nat.gcd_le_right P hr1
          have hd_lt : d < P := by omega
          have hd_dvd : d ∣ P := Nat.gcd_dvd_left P r
          have h3d : 3 * d ≤ 2 * P := by
            obtain ⟨m', hm'⟩ := hd_dvd
            have hm2 : 2 ≤ m' := by
              by_contra hmlt
              rcases (by omega : m' = 0 ∨ m' = 1) with rfl | rfl
              · simp at hm'; omega
              · simp at hm'; omega
            have : P = m' * d := by rw [hm', Nat.mul_comm]
            nlinarith
          exfalso
          apply hc_min d hd1 hd_lt
          intro i hi
          let l1 : ℤ := (c : ℤ) - 3 * (d : ℤ) + (i : ℤ) - (((t + 1) * P : ℕ) : ℤ)
          let l2 : ℤ := (c : ℤ) - 2 * (d : ℤ) + (i : ℤ) - (((t + 1) * P : ℕ) : ℤ)
          have hsh1 := per_shift_int z ((c : ℤ) - ((t + 3 : ℕ) : ℤ) * (P : ℤ)) (c : ℤ) P hP1
            hper_prev (t + 1) l1 (by dsimp only [l1]; rw [h3_mul, htp_mul]; omega)
            (by dsimp only [l1]; rw [htp_mul]; omega)
          have hsh2 := per_shift_int z ((c : ℤ) - ((t + 3 : ℕ) : ℤ) * (P : ℤ)) (c : ℤ) P hP1
            hper_prev (t + 1) l2 (by dsimp only [l2]; rw [h3_mul, htp_mul]; omega)
            (by dsimp only [l2]; rw [htp_mul]; omega)
          have ha : l1 + (((t + 1) * P : ℕ) : ℤ) = (c : ℤ) - 3 * (d : ℤ) + (i : ℤ) := by
            dsimp only [l1]; ring
          have hb : l2 + (((t + 1) * P : ℕ) : ℤ) = (c : ℤ) - 2 * (d : ℤ) + (i : ℤ) := by
            dsimp only [l2]; ring
          rw [ha] at hsh1
          rw [hb] at hsh2
          have hmid : z l1 = z l2 := by
            have := hfw l1 (by dsimp only [l1]; rw [h3_mul, htp_mul]; omega)
              (by dsimp only [l1, x₀]; rw [hx0_mul, htp_mul]; omega)
            have heq_l : l1 + ((d : ℕ) : ℤ) = l2 := by dsimp only [l1, l2]; ring
            rw [heq_l] at this
            exact this
          exact hsh1.symm.trans (hmid.trans hsh2)
  have hex_hit : ∃ s : ℕ, 1 ≤ s ∧ s ≤ q ∧ (q : ℤ) ∣ (c : ℤ) - (s : ℤ) * (P : ℤ) := by
    by_contra hno
    push Not at hno
    have hper_big := hext q hno
    let A : ℤ := (c : ℤ) - ((q + 3 : ℕ) : ℤ) * (P : ℤ)
    have hfw : ∀ x : ℤ, A ≤ x → x + ((Nat.gcd P q : ℕ) : ℤ) < (c : ℤ) →
        z x = z (x + ((Nat.gcd P q : ℕ) : ℤ)) := by
      apply fine_wilf_int z A (c : ℤ) P q hP1 (by omega)
      · have := Nat.gcd_pos_of_pos_left q hP1
        have hle_gcd : Nat.gcd P q ≤ P + q := le_trans (Nat.gcd_le_left q hP1) (Nat.le_add_right _ _)
        rw [Nat.cast_sub hle_gcd]
        dsimp only [A]; push_cast; nlinarith
      · exact hper_big
      · intro x _ _
        exact hzq x
    let d := Nat.gcd P q
    have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_left q hP1
    have hd_lt : d < q := by
      have : d ≤ P := Nat.gcd_le_left q hP1
      omega
    have hd_dvd : d ∣ q := Nat.gcd_dvd_right P q
    obtain ⟨x_bad, hbad⟩ := hz_min d hd1 hd_lt
    apply hbad
    apply per_of_sub_period_int z (min A x_bad) (max (c : ℤ) (x_bad + (d : ℤ) + 1)) A (c : ℤ) q d
      (by omega) hd1 hd_dvd (min_le_left _ _) (le_max_left _ _) (by
        dsimp only [A]; push_cast; nlinarith)
      (fun x _ _ => hzq x) hfw x_bad (min_le_right _ _) (by omega)
  let k := Nat.find hex_hit
  have hk_spec := Nat.find_spec hex_hit
  rcases hk_spec with ⟨hk1, hkq, hk_dvd⟩
  have hnodvd : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ¬ ((q : ℤ) ∣ (c : ℤ) - (s : ℤ) * (P : ℤ)) := by
    intro s hs1 hsk hs_dvd
    have hle := Nat.find_min' hex_hit ⟨hs1, by omega, hs_dvd⟩
    omega
  have hper_k := hext (k - 1) hnodvd
  have hk_sub : k - 1 + 3 = k + 2 := by omega
  rw [hk_sub] at hper_k
  obtain ⟨u, hu⟩ := hk_dvd
  have hu_le : u ≤ 0 := by
    by_contra hu_pos
    have hu1 : 1 ≤ u := by omega
    have hq1 : (c : ℤ) < (q : ℤ) := by omega
    have hP_ge1 : (1 : ℤ) ≤ (k : ℤ) * (P : ℤ) := by
      have : 1 ≤ k * P := Nat.mul_pos hk1 hP1
      exact_mod_cast this
    have : u * (q : ℤ) ≥ (q : ℤ) := by nlinarith
    linarith
  by_cases hu0 : u = 0
  · subst hu0
    have hc_eq : (c : ℤ) = (k : ℤ) * (P : ℤ) := by linarith
    refine ⟨k, hk1, hc_eq, ?_⟩
    intro x hx1 hx2
    apply hper_k
    · push_cast
      linarith
    · exact hx2
  · have hu_neg : u ≤ -1 := by omega
    let A : ℤ := (c : ℤ) - ((k + 2 : ℕ) : ℤ) * (P : ℤ)
    have hlen_big : A + ((P + q - Nat.gcd P q : ℕ) : ℤ) ≤ (c : ℤ) := by
      have := Nat.gcd_pos_of_pos_left q hP1
      have hle_gcd : Nat.gcd P q ≤ P + q := le_trans (Nat.gcd_le_left q hP1) (Nat.le_add_right _ _)
      rw [Nat.cast_sub hle_gcd]
      dsimp only [A]
      have huq : (u : ℤ) * (q : ℤ) ≤ -(q : ℤ) := by nlinarith
      push_cast
      nlinarith
    have hfw : ∀ x : ℤ, A ≤ x → x + ((Nat.gcd P q : ℕ) : ℤ) < (c : ℤ) →
        z x = z (x + ((Nat.gcd P q : ℕ) : ℤ)) := by
      apply fine_wilf_int z A (c : ℤ) P q hP1 (by omega) hlen_big hper_k (fun x _ _ => hzq x)
    let d := Nat.gcd P q
    have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_left q hP1
    have hd_lt : d < q := by
      have : d ≤ P := Nat.gcd_le_left q hP1
      omega
    have hd_dvd : d ∣ q := Nat.gcd_dvd_right P q
    obtain ⟨x_bad, hbad⟩ := hz_min d hd1 hd_lt
    exfalso
    apply hbad
    apply per_of_sub_period_int z (min A x_bad) (max (c : ℤ) (x_bad + (d : ℤ) + 1)) A (c : ℤ) q d
      (by omega) hd1 hd_dvd (min_le_left _ _) (le_max_left _ _) (by
        dsimp only [A]
        have huq : (u : ℤ) * (q : ℤ) ≤ -(q : ℤ) := by nlinarith
        push_cast
        linarith)
      (fun x _ _ => hzq x) hfw x_bad (min_le_right _ _) (by omega)

/-- 循环半立方覆盖不可存在定理：最小正周期为 `q ≥ 2` 的双向序列不可能对每个 `1 ≤ j < q` 都存在周期严格小于 `q/2` 的立方结尾。 -/
private lemma cyclic_no_half_cube_cover :
    ∀ q : ℕ, 2 ≤ q → ∀ z : ℤ → ℤ,
      (∀ x : ℤ, z x = z (x + (q : ℤ))) →
      (∀ d : ℕ, 1 ≤ d → d < q → ∃ x : ℤ, z x ≠ z (x + (d : ℤ))) →
      ¬ (∀ j : ℕ, 1 ≤ j → j < q → ∃ p : ℕ, 1 ≤ p ∧ 2 * p < q ∧
        ∀ i : ℕ, i < 2 * p → z ((j : ℤ) - 3 * (p : ℤ) + (i : ℤ)) = z ((j : ℤ) - 2 * (p : ℤ) + (i : ℤ))) := by
  intro q
  classical
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq z hzq hz_min hcover
    by_cases hq2 : q = 2
    · subst hq2
      obtain ⟨p, hp1, hp2, _⟩ := hcover 1 le_rfl (by omega)
      omega
    have hq3 : 3 ≤ q := by omega
    let minP : ℕ → ℕ := fun j =>
      if h : ∃ p : ℕ, 1 ≤ p ∧ 2 * p < q ∧
          ∀ i : ℕ, i < 2 * p → z ((j : ℤ) - 3 * (p : ℤ) + (i : ℤ)) = z ((j : ℤ) - 2 * (p : ℤ) + (i : ℤ))
      then Nat.find h else 0
    have hminP_spec : ∀ j : ℕ, 1 ≤ j → j < q →
        1 ≤ minP j ∧ 2 * minP j < q ∧
        (∀ i : ℕ, i < 2 * minP j →
          z ((j : ℤ) - 3 * (minP j : ℤ) + (i : ℤ)) = z ((j : ℤ) - 2 * (minP j : ℤ) + (i : ℤ))) ∧
        (∀ r : ℕ, 1 ≤ r → r < minP j →
          ¬ ∀ i : ℕ, i < 2 * r →
            z ((j : ℤ) - 3 * (r : ℤ) + (i : ℤ)) = z ((j : ℤ) - 2 * (r : ℤ) + (i : ℤ))) := by
      intro j hj1 hjq
      have hex := hcover j hj1 hjq
      dsimp only [minP]
      rw [dif_pos hex]
      obtain ⟨hp1, hp2, hcp⟩ := Nat.find_spec hex
      refine ⟨hp1, hp2, hcp, ?_⟩
      intro r hr1 hr_lt hcr
      have hle := Nat.find_min' hex ⟨hr1, by omega, hcr⟩
      omega
    have hne : (Finset.Ico 1 q).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image (Finset.Ico 1 q) minP hne
    have hj₀_1 : 1 ≤ j₀ := (Finset.mem_Ico.mp hj₀_mem).1
    have hj₀_q : j₀ < q := (Finset.mem_Ico.mp hj₀_mem).2
    let P := minP j₀
    obtain ⟨hP1, hPq, hP_cube, hP_min⟩ := hminP_spec j₀ hj₀_1 hj₀_q
    have hcover_P : ∀ j : ℕ, 1 ≤ j → j < q → ∃ r : ℕ, 1 ≤ r ∧ r ≤ P ∧
        ∀ i : ℕ, i < 2 * r → z ((j : ℤ) - 3 * (r : ℤ) + (i : ℤ)) = z ((j : ℤ) - 2 * (r : ℤ) + (i : ℤ)) := by
      intro j hj1 hjq
      obtain ⟨hr1, _, hcr, _⟩ := hminP_spec j hj1 hjq
      exact ⟨minP j, hr1, hj₀_max j (Finset.mem_Ico.mpr ⟨hj1, hjq⟩), hcr⟩
    by_cases hP_eq1 : P = 1
    · have h1_eq : ∀ j : ℕ, 1 ≤ j → j < q →
          z ((j : ℤ) - 3) = z ((j : ℤ) - 2) ∧ z ((j : ℤ) - 2) = z ((j : ℤ) - 1) := by
        intro j hj1 hjq
        obtain ⟨r, hr1, hrP, hcr⟩ := hcover_P j hj1 hjq
        have hr_eq : r = 1 := by omega
        subst hr_eq
        refine ⟨?_, ?_⟩
        · simpa using hcr 0 (by omega)
        · have h1_eq' := hcr 1 (by omega)
          rw [show (j : ℤ) - 3 * ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = (j : ℤ) - 2 by push_cast; ring,
              show (j : ℤ) - 2 * ((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = (j : ℤ) - 1 by push_cast; ring] at h1_eq'
          exact h1_eq'
      have hz_const : ∀ t : ℕ, t < q → z (t : ℤ) = z 0 := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t ih_t =>
          by_cases ht0 : t = 0
          · subst ht0
            have hp2 := h1_eq 2 (by omega) hq3
            norm_num at hp2
            exact hp2.2.symm
          · by_cases ht2 : t + 2 < q
            · have h2 := h1_eq (t + 2) (by omega) ht2
              have he1 : ((t + 2 : ℕ) : ℤ) - 2 = (t : ℤ) := by push_cast; ring
              have he2 : ((t + 2 : ℕ) : ℤ) - 1 = ((t + 1 : ℕ) : ℤ) := by push_cast; ring
              rw [he1, he2] at h2
              exact h2.2.symm.trans (ih_t (by omega))
            · have hq1 : ((t + 1 : ℕ) : ℤ) = -1 + (q : ℤ) := by
                have : t + 1 + 1 = q := by omega
                have : (t : ℤ) + 1 + 1 = (q : ℤ) := by exact_mod_cast this
                push_cast
                linarith
              rw [hq1, ← hzq (-1)]
              have hp1 := h1_eq 1 le_rfl (by omega)
              norm_num at hp1
              exact hp1.2
      obtain ⟨x_bad, hbad⟩ := hz_min 1 le_rfl (by omega)
      apply hbad
      have hz_all1 : ∀ x : ℤ, z x = z 0 := by
        intro x
        let rem := x % (q : ℤ)
        have hrem0 : 0 ≤ rem := Int.emod_nonneg _ (by omega)
        have hremq : rem < (q : ℤ) := Int.emod_lt_of_pos _ (by omega)
        let t := rem.toNat
        have ht : (t : ℤ) = rem := Int.toNat_of_nonneg hrem0
        have hx_eq : x = (t : ℤ) + (x / (q : ℤ)) * (q : ℤ) := by
          have := Int.mul_ediv_add_emod x (q : ℤ)
          rw [ht]
          dsimp only [rem]
          linarith
        rw [hx_eq, z_shift_q z q hzq]
        exact hz_const t (by omega)
      have h1 := hz_all1 x_bad
      have h2 := hz_all1 (x_bad + ((1 : ℕ) : ℤ))
      exact h1.trans h2.symm
    · have hP2 : 2 ≤ P := by omega
      obtain ⟨k, hk1, hk_eq, hper_P⟩ :=
        left_extend_until_zero z q P j₀ hq hP1 hPq hj₀_1 hj₀_q hzq hz_min hcover_P hP_cube hP_min
      have hP_le_j₀ : (P : ℤ) ≤ (j₀ : ℤ) := by
        have h1 : (1 : ℤ) * (P : ℤ) ≤ (k : ℤ) * (P : ℤ) := by
          have : 1 * P ≤ k * P := Nat.mul_le_mul_right P hk1
          exact_mod_cast this
        linarith
      have hper_P_short : ∀ x : ℤ, -2 * (P : ℤ) ≤ x → x + (P : ℤ) < (P : ℤ) →
          z x = z (x + (P : ℤ)) := by
        intro x hx1 hx2
        exact hper_P x (by linarith) (by linarith)
      have hprim_P : ∀ d : ℕ, 1 ≤ d → d < P →
          ∃ x : ℤ, -2 * (P : ℤ) ≤ x ∧ x + (d : ℤ) < (P : ℤ) ∧ z x ≠ z (x + (d : ℤ)) := by
        intro d hd1 hdP
        by_contra hno
        push Not at hno
        have hfw : ∀ x : ℤ, -2 * (P : ℤ) ≤ x → x + ((Nat.gcd P d : ℕ) : ℤ) < (P : ℤ) →
            z x = z (x + ((Nat.gcd P d : ℕ) : ℤ)) := by
          apply fine_wilf_int z (-2 * (P : ℤ)) (P : ℤ) P d hP1 hd1
          · have := Nat.gcd_pos_of_pos_left d hP1
            have hle_gcd : Nat.gcd P d ≤ P + d := le_trans (Nat.gcd_le_left d hP1) (Nat.le_add_right _ _)
            rw [Nat.cast_sub hle_gcd]
            push_cast; omega
          · exact hper_P_short
          · exact hno
        let d' := Nat.gcd P d
        have hd'1 : 1 ≤ d' := Nat.gcd_pos_of_pos_left d hP1
        have hd'_le : d' ≤ d := Nat.gcd_le_right P hd1
        have hd'_lt : d' < P := by omega
        have hd'_dvd : d' ∣ P := Nat.gcd_dvd_left P d
        have hfull := per_of_sub_period_int z (-2 * (P : ℤ)) (j₀ : ℤ) (-2 * (P : ℤ)) (P : ℤ) P d'
          hP1 hd'1 hd'_dvd le_rfl hP_le_j₀ (by omega)
          (fun x hx1 hx2 => hper_P x (by linarith) hx2) hfw
        apply hP_min d' hd'1 hd'_lt
        exact (cube_iff_per_int z (j₀ : ℤ) d').mpr (fun x hx1 hx2 => hfull x (by omega) hx2)
      let z' : ℤ → ℤ := fun x => z (x % (P : ℤ))
      have hz'P : ∀ x : ℤ, z' x = z' (x + (P : ℤ)) := by
        intro x
        dsimp only [z']
        rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
      have hz'_eq : ∀ x : ℤ, -2 * (P : ℤ) ≤ x → x < (P : ℤ) → z' x = z x := by
        intro x hx1 hx2
        dsimp only [z']
        let rem := x % (P : ℤ)
        have hPpos : (0 : ℤ) < (P : ℤ) := by omega
        have hrem0 : 0 ≤ rem := Int.emod_nonneg _ (by omega)
        have hremP : rem < (P : ℤ) := Int.emod_lt_of_pos _ hPpos
        have hdvd : (P : ℤ) ∣ x - rem := by
          refine ⟨x / (P : ℤ), ?_⟩
          have hdiv := Int.mul_ediv_add_emod x (P : ℤ)
          dsimp only [rem]
          linarith
        exact eq_of_mod_eq_on_per_int z (-2 * (P : ℤ)) (P : ℤ) P hP1 hper_P_short rem x
          (by omega) (by omega) hx1 hx2 hdvd
      have hz'_min : ∀ d : ℕ, 1 ≤ d → d < P → ∃ x : ℤ, z' x ≠ z' (x + (d : ℤ)) := by
        intro d hd1 hdP
        obtain ⟨x, hx1, hx2, hne_z⟩ := hprim_P d hd1 hdP
        refine ⟨x, ?_⟩
        rw [hz'_eq x hx1 (by omega), hz'_eq (x + (d : ℤ)) (by omega) hx2]
        exact hne_z
      have hcover' : ∀ j' : ℕ, 1 ≤ j' → j' < P → ∃ r : ℕ, 1 ≤ r ∧ 2 * r < P ∧
          ∀ i : ℕ, i < 2 * r → z' ((j' : ℤ) - 3 * (r : ℤ) + (i : ℤ)) =
            z' ((j' : ℤ) - 2 * (r : ℤ) + (i : ℤ)) := by
        intro j' hj'1 hj'P
        have hj'q : j' < q := by omega
        have hnot_P : ¬ ∀ r : ℕ, 1 ≤ r → r < P → ¬ ∀ i : ℕ, i < 2 * r →
            z ((j' : ℤ) - 3 * (r : ℤ) + (i : ℤ)) = z ((j' : ℤ) - 2 * (r : ℤ) + (i : ℤ)) := by
          intro hno_lt
          obtain ⟨r, hr1, hrP, hcr⟩ := hcover_P j' hj'1 hj'q
          have hr_eq : r = P := by
            by_contra hr_ne
            exact hno_lt r hr1 (by omega) hcr
          subst hr_eq
          obtain ⟨m, hm1, hm_eq, _⟩ :=
            left_extend_until_zero z q P j' hq hP1 hPq hj'1 hj'q hzq hz_min hcover_P hcr
              (fun r hr1 hrP => hno_lt r hr1 hrP)
          have hle_m : P ≤ m * P := by simpa using Nat.mul_le_mul_right P hm1
          have hle_mz : (P : ℤ) ≤ (m : ℤ) * (P : ℤ) := by exact_mod_cast hle_m
          omega
        push Not at hnot_P
        obtain ⟨r, hr1, hrP, hcr⟩ := hnot_P
        have h2r_lt : 2 * r < P := by
          by_contra h2r_ge
          have hP2r : P ≤ 2 * r := by omega
          let L : ℤ := max (-2 * (P : ℤ)) ((j' : ℤ) - 3 * (r : ℤ))
          have hfw : ∀ x : ℤ, L ≤ x → x + ((Nat.gcd P r : ℕ) : ℤ) < (j' : ℤ) →
              z x = z (x + ((Nat.gcd P r : ℕ) : ℤ)) := by
            apply fine_wilf_int z L (j' : ℤ) P r hP1 hr1
            · have := Nat.gcd_pos_of_pos_left r hP1
              have hle_gcd : Nat.gcd P r ≤ P + r := le_trans (Nat.gcd_le_left r hP1) (Nat.le_add_right _ _)
              rw [Nat.cast_sub hle_gcd]
              dsimp only [L]
              rcases max_choice (-2 * (P : ℤ)) ((j' : ℤ) - 3 * (r : ℤ)) with hmax | hmax
              · rw [hmax]; push_cast; omega
              · rw [hmax]; push_cast; omega
            · intro x hx1 hx2
              exact hper_P_short x (le_trans (le_max_left _ _) hx1) (by omega)
            · intro x hx1 hx2
              exact (cube_iff_per_int z (j' : ℤ) r).mp hcr x
                (le_trans (le_max_right _ _) hx1) hx2
          let d := Nat.gcd P r
          have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_left r hP1
          have hd_le : d ≤ r := Nat.gcd_le_right P hr1
          have hd_lt : d < P := by omega
          have hd_dvd : d ∣ P := Nat.gcd_dvd_left P r
          have hfull := per_of_sub_period_int z (-2 * (P : ℤ)) (P : ℤ) L (j' : ℤ) P d
            hP1 hd1 hd_dvd (le_max_left _ _) (by omega) (by
              dsimp only [L]
              rcases max_choice (-2 * (P : ℤ)) ((j' : ℤ) - 3 * (r : ℤ)) with hmax | hmax <;>
                · rw [hmax]; omega)
            hper_P_short hfw
          obtain ⟨x_bad, hx1, hx2, hbad⟩ := hprim_P d hd1 hd_lt
          exact hbad (hfull x_bad hx1 hx2)
        refine ⟨r, hr1, h2r_lt, ?_⟩
        intro i hi
        have h3r : 3 * r ≤ 2 * P := by omega
        rw [hz'_eq _ (by omega) (by omega), hz'_eq _ (by omega) (by omega)]
        exact hcr i hi
      exact ih P (by omega) hP2 z' hz'P hz'_min hcover'

/-- 最小立方周期同时是一个本原立方周期。 -/
private lemma min_cube_is_prim (w : ℕ → ℤ) (n p : ℕ) (hp : 1 ≤ p) (hp3 : 3 * p ≤ n)
    (_hcp : ∀ i : ℕ, i < 2 * p → w (n - 3 * p + i) = w (n - 2 * p + i))
    (hp_min : ∀ q : ℕ, 1 ≤ q → 3 * q ≤ n →
      (∀ i : ℕ, i < 2 * q → w (n - 3 * q + i) = w (n - 2 * q + i)) → p ≤ q) :
    ∀ d : ℕ, 1 ≤ d → d < p → ∃ j : ℕ, n - 3 * p ≤ j ∧ j + d < n ∧ w j ≠ w (j + d) := by
  intro d hd1 hdp
  by_contra hno
  push Not at hno
  have hcd : ∀ i : ℕ, i < 2 * d → w (n - 3 * d + i) = w (n - 2 * d + i) := by
    intro i hi
    have h1 : n - 3 * d + i + d = n - 2 * d + i := by omega
    rw [← h1]
    exact hno (n - 3 * d + i) (by omega) (by omega)
  have hle := hp_min d hd1 (by omega) hcd
  omega

/-- 跃迁引理：若 `n` 处是本原周期 `q ≤ M` 的立方而 `n - 1` 处不是，则 `[n - q, n - 1]` 中必存在本原立方周期严格大于 `q`（且不超过 `M`）的位置 `m`。 -/
private lemma jump_strict_gt (w : ℕ → ℤ) (M N₁ n q : ℕ)
    (hM : 1 ≤ M) (hN1 : 3 ≤ N₁) (hn : N₁ + 3 * M + 1 ≤ n)
    (h_min_bdd : ∀ m : ℕ, N₁ ≤ m → ∃ p : ℕ, 1 ≤ p ∧ p ≤ M ∧ 3 * p ≤ m ∧
      ∀ i : ℕ, i < 2 * p → w (m - 3 * p + i) = w (m - 2 * p + i))
    (hq1 : 1 ≤ q) (hqM : q ≤ M)
    (hc_q : ∀ i : ℕ, i < 2 * q → w (n - 3 * q + i) = w (n - 2 * q + i))
    (hprim_q : ∀ d : ℕ, 1 ≤ d → d < q → ∃ j : ℕ, n - 3 * q ≤ j ∧ j + d < n ∧ w j ≠ w (j + d))
    (hnot_prev : ¬ ((∀ i : ℕ, i < 2 * q → w (n - 1 - 3 * q + i) = w (n - 1 - 2 * q + i)) ∧
      (∀ d : ℕ, 1 ≤ d → d < q → ∃ j : ℕ, n - 1 - 3 * q ≤ j ∧ j + d < n - 1 ∧ w j ≠ w (j + d)))) :
    ∃ m p : ℕ, n - q ≤ m ∧ m ≤ n - 1 ∧ q < p ∧ p ≤ M ∧ 3 * p ≤ m ∧
      (∀ i : ℕ, i < 2 * p → w (m - 3 * p + i) = w (m - 2 * p + i)) ∧
      (∀ d : ℕ, 1 ≤ d → d < p → ∃ j : ℕ, m - 3 * p ≤ j ∧ j + d < m ∧ w j ≠ w (j + d)) := by
  classical
  let minP : ℕ → ℕ := fun m =>
    if h : ∃ p : ℕ, 1 ≤ p ∧ p ≤ M ∧ 3 * p ≤ m ∧
        ∀ i : ℕ, i < 2 * p → w (m - 3 * p + i) = w (m - 2 * p + i)
    then Nat.find h else 0
  have hminP_spec : ∀ m : ℕ, N₁ ≤ m →
      1 ≤ minP m ∧ minP m ≤ M ∧ 3 * minP m ≤ m ∧
      (∀ i : ℕ, i < 2 * minP m → w (m - 3 * minP m + i) = w (m - 2 * minP m + i)) ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ M → 3 * r ≤ m →
        (∀ i : ℕ, i < 2 * r → w (m - 3 * r + i) = w (m - 2 * r + i)) → minP m ≤ r) := by
    intro m hm
    have hex := h_min_bdd m hm
    dsimp only [minP]
    rw [dif_pos hex]
    obtain ⟨hp1, hpM, hp3, hcp⟩ := Nat.find_spec hex
    refine ⟨hp1, hpM, hp3, hcp, ?_⟩
    intro r hr1 hrM hr3 hcr
    exact Nat.find_min' hex ⟨hr1, hrM, hr3, hcr⟩
  have hprim_minP : ∀ m : ℕ, N₁ ≤ m →
      ∀ d : ℕ, 1 ≤ d → d < minP m → ∃ j : ℕ, m - 3 * minP m ≤ j ∧ j + d < m ∧ w j ≠ w (j + d) := by
    intro m hm d hd1 hdp
    obtain ⟨hp1, hpM, hp3, hcp, hp_min⟩ := hminP_spec m hm
    exact min_cube_is_prim w m (minP m) hp1 hp3 hcp
      (fun r hr1 hr3 hcr => by
        by_cases hrM : r ≤ M
        · exact hp_min r hr1 hrM hr3 hcr
        · exact le_trans hpM (by omega)) d hd1 hdp
  by_cases hq_eq1 : q = 1
  · subst hq_eq1
    have hn1 : N₁ ≤ n - 1 := by omega
    obtain ⟨hp1, hpM, hp3, hcp, _⟩ := hminP_spec (n - 1) hn1
    have hgt1 : 1 < minP (n - 1) := by
      by_contra hle1
      have hp_eq : minP (n - 1) = 1 := by omega
      apply hnot_prev
      refine ⟨?_, ?_⟩
      · simpa [hp_eq] using hcp
      · intro d hd1 hdlt; omega
    exact ⟨n - 1, minP (n - 1), by omega, le_rfl, hgt1, hpM, hp3, hcp, hprim_minP (n - 1) hn1⟩
  · have hq2 : 2 ≤ q := by omega
    by_contra hno_gt
    push Not at hno_gt
    have hle_q : ∀ m : ℕ, n - q + 1 ≤ m → m ≤ n - 1 → minP m ≤ q := by
      intro m hm1 hm2
      have hm_ge : N₁ ≤ m := by omega
      obtain ⟨hp1, hpM, hp3, hcp, _⟩ := hminP_spec m hm_ge
      by_contra hlt
      obtain ⟨d, hd1, hdp, hper_d⟩ := hno_gt m (minP m) (by omega) hm2 (by omega) hpM hp3 hcp
      obtain ⟨j, hj1, hj2, hne⟩ := hprim_minP m hm_ge d hd1 hdp
      exact hne (hper_d j hj1 hj2)
    have hne_q : ∀ m : ℕ, n - q + 1 ≤ m → m ≤ n - 1 → minP m ≠ q := by
      intro m hm1 hm2 h_eq
      have hm_ge : N₁ ≤ m := by omega
      obtain ⟨hp1, hpM, hp3, hcp, _⟩ := hminP_spec m hm_ge
      rw [h_eq] at hcp
      have hper_m : ∀ j : ℕ, m - 3 * q ≤ j → j + q < m → w j = w (j + q) :=
        (cube_iff_per_nat w m q hq1 (by omega)).mp hcp
      have hper_n : ∀ j : ℕ, n - 3 * q ≤ j → j + q < n → w j = w (j + q) :=
        (cube_iff_per_nat w n q hq1 (by omega)).mp hc_q
      have hper_union : ∀ j : ℕ, m - 3 * q ≤ j → j + q < n → w j = w (j + q) := by
        intro j hj1 hj2
        by_cases hjm : j + q < m
        · exact hper_m j hj1 hjm
        · exact hper_n j (by omega) hj2
      have hc_prev : ∀ i : ℕ, i < 2 * q → w (n - 1 - 3 * q + i) = w (n - 1 - 2 * q + i) :=
        (cube_iff_per_nat w (n - 1) q hq1 (by omega)).mpr (fun j hj1 hj2 => hper_union j (by omega) (by omega))
      have hnot_d : ¬ (∀ d : ℕ, 1 ≤ d → d < q →
          ∃ j : ℕ, n - 1 - 3 * q ≤ j ∧ j + d < n - 1 ∧ w j ≠ w (j + d)) := by
        intro hprim_prev
        exact hnot_prev ⟨hc_prev, hprim_prev⟩
      push Not at hnot_d
      obtain ⟨d, hd1, hdq, hperd⟩ := hnot_d
      have hfw : ∀ j : ℕ, n - 3 * q ≤ j → j + Nat.gcd q d < n - 1 → w j = w (j + Nat.gcd q d) := by
        apply fine_wilf_nat w (n - 3 * q) (n - 1) q d hq1 hd1
        · have := Nat.gcd_pos_of_pos_left d hq1; omega
        · intro j hj1 hj2; exact hper_n j hj1 (by omega)
        · intro j hj1 hj2; exact hperd j (by omega) hj2
      let d' := Nat.gcd q d
      have hd'1 : 1 ≤ d' := Nat.gcd_pos_of_pos_left d hq1
      have hd'_le : d' ≤ d := Nat.gcd_le_right q hd1
      have hd'_lt : d' < q := by omega
      have hd'_dvd : d' ∣ q := Nat.gcd_dvd_left q d
      have hfull := per_of_sub_period_nat w (n - 3 * q) n (n - 3 * q) (n - 1) q d'
        hq1 hd'1 hd'_dvd le_rfl (by omega) (by omega) hper_n hfw
      obtain ⟨j_bad, hj1, hj2, hbad⟩ := hprim_q d' hd'1 hd'_lt
      exact hbad (hfull j_bad hj1 hj2)
    have hlt_q : ∀ m : ℕ, n - q + 1 ≤ m → m ≤ n - 1 → minP m < q := by
      intro m hm1 hm2
      exact lt_of_le_of_ne (hle_q m hm1 hm2) (hne_q m hm1 hm2)
    have hhalf : ∀ m : ℕ, n - q + 1 ≤ m → m ≤ n - 1 → 2 * minP m < q := by
      intro m hm1 hm2
      by_contra h2ge
      have hm_ge : N₁ ≤ m := by omega
      obtain ⟨hp1, hpM, hp3, hcp, _⟩ := hminP_spec m hm_ge
      let p := minP m
      have hp_lt : p < q := hlt_q m hm1 hm2
      have hper_n : ∀ j : ℕ, n - 3 * q ≤ j → j + q < n → w j = w (j + q) :=
        (cube_iff_per_nat w n q hq1 (by omega)).mp hc_q
      have hper_m : ∀ j : ℕ, m - 3 * p ≤ j → j + p < m → w j = w (j + p) :=
        (cube_iff_per_nat w m p hp1 hp3).mp hcp
      let L : ℕ := max (n - 3 * q) (m - 3 * p)
      have hfw : ∀ j : ℕ, L ≤ j → j + Nat.gcd q p < m → w j = w (j + Nat.gcd q p) := by
        apply fine_wilf_nat w L m q p hq1 hp1
        · have := Nat.gcd_pos_of_pos_left p hq1
          dsimp only [L]
          rcases max_choice (n - 3 * q) (m - 3 * p) with hmax | hmax
          · rw [hmax]; omega
          · rw [hmax]; omega
        · intro j hj1 hj2
          exact hper_n j (le_trans (le_max_left _ _) hj1) (by omega)
        · intro j hj1 hj2
          exact hper_m j (le_trans (le_max_right _ _) hj1) hj2
      let d := Nat.gcd q p
      have hd1 : 1 ≤ d := Nat.gcd_pos_of_pos_left p hq1
      have hd_le : d ≤ p := Nat.gcd_le_right q hp1
      have hd_lt : d < q := by omega
      have hd_dvd : d ∣ q := Nat.gcd_dvd_left q p
      have hfull := per_of_sub_period_nat w (n - 3 * q) n L m q d
        hq1 hd1 hd_dvd (le_max_left _ _) (by omega) (by
          dsimp only [L]
          rcases max_choice (n - 3 * q) (m - 3 * p) with hmax | hmax <;>
            · rw [hmax]; omega) hper_n hfw
      obtain ⟨j_bad, hj1, hj2, hbad⟩ := hprim_q d hd1 hd_lt
      exact hbad (hfull j_bad hj1 hj2)
    have hper_n : ∀ j : ℕ, n - 3 * q ≤ j → j + q < n → w j = w (j + q) :=
      (cube_iff_per_nat w n q hq1 (by omega)).mp hc_q
    let z : ℤ → ℤ := fun x => w (n - q + (x % (q : ℤ)).toNat)
    have hzq : ∀ x : ℤ, z x = z (x + (q : ℤ)) := by
      intro x
      dsimp only [z]
      rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
    have hz_eq : ∀ k : ℕ, k < 3 * q → z ((k : ℤ) - 2 * (q : ℤ)) = w (n - 3 * q + k) := by
      intro k hk
      dsimp only [z]
      have hqpos : (0 : ℤ) < (q : ℤ) := by omega
      have hmod_int : ((k : ℤ) - 2 * (q : ℤ)) % (q : ℤ) = (k : ℤ) % (q : ℤ) := by
        have : (k : ℤ) - 2 * (q : ℤ) = (k : ℤ) + (-2 : ℤ) * (q : ℤ) := by ring
        rw [this, Int.add_mul_emod_self_right]
      have hrk_eq : (((k : ℤ) - 2 * (q : ℤ)) % (q : ℤ)).toNat = k % q := by
        rw [hmod_int]
        have hcast : (k : ℤ) % (q : ℤ) = ((k % q : ℕ) : ℤ) := by norm_cast
        rw [hcast, Int.toNat_natCast]
      rw [hrk_eq]
      have hmod_nat : (n - q + k % q) % q = (n - 3 * q + k) % q := by
        have hn_eq1 : n - q = (n - 3 * q) + 2 * q := by omega
        rw [hn_eq1, Nat.add_assoc, Nat.add_comm (2 * q), ← Nat.add_assoc]
        calc
          (n - 3 * q + k % q + 2 * q) % q = ((n - 3 * q + k % q) + 2 * q) % q := rfl
          _ = (n - 3 * q + k % q) % q := Nat.add_mul_mod_self_right _ 2 q
          _ = ((n - 3 * q) % q + (k % q) % q) % q := Nat.add_mod _ _ _
          _ = ((n - 3 * q) % q + k % q) % q := by rw [Nat.mod_mod]
          _ = (n - 3 * q + k) % q := (Nat.add_mod _ _ _).symm
      exact eq_of_mod_eq_on_per_nat w (n - 3 * q) n q hq1 hper_n
        (n - q + k % q) (n - 3 * q + k) (by omega) (by have := Nat.mod_lt k hq1; omega)
        (by omega) (by omega) hmod_nat
    have hz_min : ∀ d : ℕ, 1 ≤ d → d < q → ∃ x : ℤ, z x ≠ z (x + (d : ℤ)) := by
      intro d hd1 hdq
      obtain ⟨j_bad, hj1, hj2, hbad⟩ := hprim_q d hd1 hdq
      let k := j_bad - (n - 3 * q)
      have hk3 : k < 3 * q := by omega
      have hkd3 : k + d < 3 * q := by omega
      refine ⟨(k : ℤ) - 2 * (q : ℤ), ?_⟩
      have ha : (k : ℤ) - 2 * (q : ℤ) + (d : ℤ) = ((k + d : ℕ) : ℤ) - 2 * (q : ℤ) := by
        push_cast; ring
      rw [ha, hz_eq k hk3, hz_eq (k + d) hkd3]
      have h1 : n - 3 * q + k = j_bad := by omega
      have h2 : n - 3 * q + (k + d) = j_bad + d := by omega
      rw [h1, h2]
      exact hbad
    have hcover : ∀ j : ℕ, 1 ≤ j → j < q → ∃ p : ℕ, 1 ≤ p ∧ 2 * p < q ∧
        ∀ i : ℕ, i < 2 * p → z ((j : ℤ) - 3 * (p : ℤ) + (i : ℤ)) =
          z ((j : ℤ) - 2 * (p : ℤ) + (i : ℤ)) := by
      intro j hj1 hjq
      let m := n - q + j
      have hm1 : n - q + 1 ≤ m := by omega
      have hm2 : m ≤ n - 1 := by omega
      have hm_ge : N₁ ≤ m := by omega
      obtain ⟨hp1, _, hp3, hcp, _⟩ := hminP_spec m hm_ge
      have h2p : 2 * minP m < q := hhalf m hm1 hm2
      refine ⟨minP m, hp1, h2p, ?_⟩
      intro i hi
      have h3p : 3 * minP m ≤ 2 * q := by omega
      let k1 := 2 * q + j - 3 * minP m + i
      let k2 := 2 * q + j - 2 * minP m + i
      have hm_eq : m = n - q + j := rfl
      have hk1 : k1 < 3 * q := by dsimp only [k1]; omega
      have hk2 : k2 < 3 * q := by dsimp only [k2]; omega
      have ha : (j : ℤ) - 3 * (minP m : ℤ) + (i : ℤ) = (k1 : ℤ) - 2 * (q : ℤ) := by
        dsimp only [k1]; omega
      have hb : (j : ℤ) - 2 * (minP m : ℤ) + (i : ℤ) = (k2 : ℤ) - 2 * (q : ℤ) := by
        dsimp only [k2]; omega
      rw [ha, hb, hz_eq k1 hk1, hz_eq k2 hk2]
      have hi1 : n - 3 * q + k1 = m - 3 * minP m + i := by
        change n - 3 * q + (2 * q + j - 3 * minP m + i) = (n - q + j) - 3 * minP m + i
        omega
      have hi2 : n - 3 * q + k2 = m - 2 * minP m + i := by
        change n - 3 * q + (2 * q + j - 2 * minP m + i) = (n - q + j) - 2 * minP m + i
        omega
      rw [hi1, hi2]
      exact hcp i hi
    exact cyclic_no_half_cube_cover q hq2 z hzq hz_min hcover

/-- MRS 立方周期定理：若充分远之后每个位置都存在某种局部立方结尾，则序列最终周期。 -/
private lemma mrs_cube_ultimately_periodic (w : ℕ → ℤ) (N : ℕ)
    (hcov : ∀ n : ℕ, N ≤ n → ∃ p : ℕ, 1 ≤ p ∧ 3 * p ≤ n ∧
      ∀ i : ℕ, i < 2 * p → w (n - 3 * p + i) = w (n - 2 * p + i)) :
    ∃ N' P : ℕ, 1 ≤ P ∧ ∀ n : ℕ, N' ≤ n → w n = w (n + P) := by
  obtain ⟨M, N₁, hM1, hN1_3, _, h_min_bdd⟩ := min_cube_period_bdd w N hcov
  classical
  let IsPrimCube : ℕ → ℕ → Prop := fun n q =>
    1 ≤ q ∧ q ≤ M ∧ 3 * q ≤ n ∧
      (∀ i : ℕ, i < 2 * q → w (n - 3 * q + i) = w (n - 2 * q + i)) ∧
      (∀ d : ℕ, 1 ≤ d → d < q → ∃ j : ℕ, n - 3 * q ≤ j ∧ j + d < n ∧ w j ≠ w (j + d))
  let minP : ℕ → ℕ := fun n =>
    if h : ∃ p : ℕ, 1 ≤ p ∧ p ≤ M ∧ 3 * p ≤ n ∧
        ∀ i : ℕ, i < 2 * p → w (n - 3 * p + i) = w (n - 2 * p + i)
    then Nat.find h else 0
  have hminP_prim : ∀ n : ℕ, N₁ ≤ n → IsPrimCube n (minP n) := by
    intro n hn
    have hex := h_min_bdd n hn
    dsimp only [minP]
    rw [dif_pos hex]
    obtain ⟨hp1, hpM, hp3, hcp⟩ := Nat.find_spec hex
    refine ⟨hp1, hpM, hp3, hcp, ?_⟩
    exact min_cube_is_prim w n (Nat.find hex) hp1 hp3 hcp
      (fun r hr1 hr3 hcr => by
        by_contra hlt
        have hrM : r ≤ M := by omega
        have hle := Nat.find_min' hex ⟨hr1, hrM, hr3, hcr⟩
        omega)
  let Q : ℕ → ℕ := fun n => ((Finset.Icc 1 M).filter (fun q => IsPrimCube n q)).sup id
  have hQ_ge1 : ∀ n : ℕ, N₁ ≤ n → 1 ≤ Q n := by
    intro n hn
    have hp := hminP_prim n hn
    have hmem : minP n ∈ (Finset.Icc 1 M).filter (fun q => IsPrimCube n q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩, hp⟩
    have hle : minP n ≤ Q n := Finset.le_sup (f := id) hmem
    exact le_trans hp.1 hle
  have hQ_prim : ∀ n : ℕ, N₁ ≤ n → IsPrimCube n (Q n) := by
    intro n hn
    have hne : ((Finset.Icc 1 M).filter (fun q => IsPrimCube n q)).Nonempty := by
      have hp := hminP_prim n hn
      exact ⟨minP n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩, hp⟩⟩
    obtain ⟨q, hq_mem, hq_eq⟩ := Finset.exists_mem_eq_sup _ hne id
    dsimp only [Q]
    rw [hq_eq]
    exact (Finset.mem_filter.mp hq_mem).2
  have hQ_le_M : ∀ n : ℕ, Q n ≤ M := by
    intro n
    apply Finset.sup_le
    intro q hq
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  have hIsPrim_le_Q : ∀ n q : ℕ, IsPrimCube n q → q ≤ Q n := by
    intro n q hq
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.1, hq.2.1⟩, hq⟩)
  let Phi : ℕ → ℕ := fun n => (Finset.Icc (n - M) n).sup Q
  let L₀ : ℕ := N₁ + 3 * M + 1
  have hPhi_ge1 : ∀ n : ℕ, L₀ ≤ n → 1 ≤ Phi n := by
    intro n hn
    have hle : Q n ≤ Phi n := Finset.le_sup (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    exact le_trans (hQ_ge1 n (by omega)) hle
  have hPhi_le_M : ∀ n : ℕ, Phi n ≤ M := by
    intro n
    apply Finset.sup_le
    intro m _
    exact hQ_le_M m
  have hjump : ∀ n q : ℕ, L₀ ≤ n → IsPrimCube n q → ¬ IsPrimCube (n - 1) q →
      ∃ m : ℕ, n - M ≤ m ∧ m ≤ n - 1 ∧ q < Q m := by
    intro n q hn hq hnot
    have hnot' : ¬ ((∀ i : ℕ, i < 2 * q → w (n - 1 - 3 * q + i) = w (n - 1 - 2 * q + i)) ∧
        (∀ d : ℕ, 1 ≤ d → d < q → ∃ j : ℕ, n - 1 - 3 * q ≤ j ∧ j + d < n - 1 ∧ w j ≠ w (j + d))) := by
      intro hpair
      apply hnot
      exact ⟨hq.1, hq.2.1, by omega, hpair.1, hpair.2⟩
    obtain ⟨m, p, hm1, hm2, hqp, hpM, hp3, hcp, hprim⟩ :=
      jump_strict_gt w M N₁ n q hM1 hN1_3 hn h_min_bdd hq.1 hq.2.1 hq.2.2.2.1 hq.2.2.2.2 hnot'
    have hpm : IsPrimCube m p := ⟨by omega, hpM, hp3, hcp, hprim⟩
    exact ⟨m, by omega, hm2, lt_of_lt_of_le hqp (hIsPrim_le_Q m p hpm)⟩
  have hPhi_anti : ∀ n : ℕ, L₀ ≤ n → Phi n ≤ Phi (n - 1) := by
    intro n hn
    apply Finset.sup_le
    intro u hu
    have hu1 : n - M ≤ u := (Finset.mem_Icc.mp hu).1
    have hu2 : u ≤ n := (Finset.mem_Icc.mp hu).2
    by_cases hun : u ≤ n - 1
    · exact Finset.le_sup (Finset.mem_Icc.mpr ⟨by omega, hun⟩)
    · have hu_eq : u = n := by omega
      rw [hu_eq]
      have hQn := hQ_prim n (by omega)
      by_cases hprev : IsPrimCube (n - 1) (Q n)
      · have hle1 : Q n ≤ Q (n - 1) := hIsPrim_le_Q (n - 1) (Q n) hprev
        have hle2 : Q (n - 1) ≤ Phi (n - 1) :=
          Finset.le_sup (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        exact le_trans hle1 hle2
      · obtain ⟨m, hm1, hm2, hgt⟩ := hjump n (Q n) hn hQn hprev
        have hle : Q m ≤ Phi (n - 1) :=
          Finset.le_sup (Finset.mem_Icc.mpr ⟨by omega, hm2⟩)
        exact le_trans hgt.le hle
  have hPhi_le_of_le : ∀ a b : ℕ, L₀ ≤ a → a ≤ b → Phi b ≤ Phi a := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := hPhi_anti (a + d + 1) (by omega)
      have h2 := ih (Nat.le_add_right a d)
      exact le_trans h1 h2
  let S_vals : Set ℕ := { v : ℕ | ∃ n : ℕ, L₀ ≤ n ∧ Phi n = v }
  have hS_ne : S_vals.Nonempty := ⟨Phi L₀, L₀, le_rfl, rfl⟩
  let P := sInf S_vals
  have hP_mem : P ∈ S_vals := Nat.sInf_mem hS_ne
  obtain ⟨N₂, hN₂_ge, hN₂_eq⟩ := hP_mem
  have hP1 : 1 ≤ P := by
    rw [← hN₂_eq]
    exact hPhi_ge1 N₂ hN₂_ge
  have hP_M : P ≤ M := by
    rw [← hN₂_eq]
    exact hPhi_le_M N₂
  have hPhi_const : ∀ n : ℕ, N₂ ≤ n → Phi n = P := by
    intro n hn
    have hle : Phi n ≤ P := by
      rw [← hN₂_eq]
      exact hPhi_le_of_le N₂ n hN₂_ge hn
    have hge : P ≤ Phi n := Nat.sInf_le ⟨n, by omega, rfl⟩
    omega
  have hPrim_bwd : ∀ m : ℕ, N₂ + 1 ≤ m → IsPrimCube m P → IsPrimCube (m - 1) P := by
    intro m hm hpm
    by_contra hnot
    obtain ⟨m', hm'1, hm'2, hgt⟩ := hjump m P (by omega) hpm hnot
    have hm'_le : Q m' ≤ Phi (m - 1) := Finset.le_sup (Finset.mem_Icc.mpr ⟨by omega, hm'2⟩)
    have hconst : Phi (m - 1) = P := hPhi_const (m - 1) (by omega)
    omega
  have hPrim_all : ∀ n : ℕ, N₂ ≤ n → IsPrimCube n P := by
    intro n hn
    have hPhi_nM : Phi (n + M) = P := hPhi_const (n + M) (by omega)
    have hne_Icc : (Finset.Icc (n + M - M) (n + M)).Nonempty := ⟨n + M, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
    obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc (n + M - M) (n + M)) hne_Icc Q
    have hm₀_ge : n ≤ m₀ := by
      have := (Finset.mem_Icc.mp hm₀_mem).1
      omega
    have hQ_m₀ : Q m₀ = P := by
      have hphi_eq : Phi (n + M) = Q m₀ := hm₀_eq
      rw [← hphi_eq, hPhi_nM]
    have hPrim_m₀ : IsPrimCube m₀ P := by
      rw [← hQ_m₀]
      exact hQ_prim m₀ (by omega)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm₀_ge
    clear hPhi_nM hne_Icc hm₀_mem hm₀_eq hm₀_ge hQ_m₀
    have hdown : ∀ t : ℕ, IsPrimCube (n + t) P → IsPrimCube n P := by
      intro t
      induction t with
      | zero =>
        intro h
        simpa using h
      | succ t ih =>
        intro h
        exact ih (by simpa [Nat.add_assoc] using hPrim_bwd (n + t + 1) (by omega) h)
    exact hdown d hPrim_m₀
  refine ⟨N₂, P, hP1, ?_⟩
  intro n hn
  have hp := hPrim_all (n + 3 * P) (by omega)
  have heq := hp.2.2.2.1 0 (by omega)
  have h1 : n + 3 * P - 3 * P + 0 = n := by omega
  have h2 : n + 3 * P - 2 * P + 0 = n + P := by omega
  rw [h1, h2] at heq
  exact heq

/- ### 模块 3：封闭轨道性质、2 的无穷次出现、字母表稠密性与截断规范化 -/

/-- 在封闭条件下，轨道中出现的每一个整数都属于初始序列 `S₀`。 -/
private lemma orbit_mem_S0 (S₀ : List ℤ)
    (hclosed : ∀ m : ℕ, ((k (S S₀ m) : ℕ) : ℤ) ∈ S S₀ m) :
    ∀ m : ℕ, ∀ x : ℤ, x ∈ S S₀ m → x ∈ S₀ := by
  intro m
  induction m with
  | zero =>
    intro x hx
    exact hx
  | succ m ih =>
    intro x hx
    change x ∈ S S₀ m ++ [Int.ofNat (k (S S₀ m))] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih x hx
    · exact ih _ (hclosed m)

/-- 在封闭条件下，轨道各步的 curling number 一致有界。 -/
private lemma k_bdd_of_closed (S₀ : List ℤ)
    (hclosed : ∀ m : ℕ, ((k (S S₀ m) : ℕ) : ℤ) ∈ S S₀ m) :
    ∃ U : ℕ, 1 ≤ U ∧ ∀ m : ℕ, k (S S₀ m) ≤ U := by
  have hfold_ge1 : ∀ L : List ℤ, 1 ≤ L.foldr (fun a b => max a.natAbs b) 1 := by
    intro L
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.foldr_cons]
      exact le_trans ih (le_max_right _ _)
  have hfold_mem : ∀ (L : List ℤ) (x : ℤ), x ∈ L →
      x ≤ ((L.foldr (fun a b => max a.natAbs b) 1 : ℕ) : ℤ) := by
    intro L
    induction L with
    | nil => intro x hx; simp at hx
    | cons hd tl ih =>
      intro x hx
      simp only [List.mem_cons] at hx
      simp only [List.foldr_cons]
      rcases hx with rfl | hx_tl
      · have h1 : x ≤ (x.natAbs : ℤ) := Int.le_natAbs
        have h2 : x.natAbs ≤ max x.natAbs (tl.foldr (fun a b => max a.natAbs b) 1) :=
          le_max_left _ _
        have h3 : (x.natAbs : ℤ) ≤
            ((max x.natAbs (tl.foldr (fun a b => max a.natAbs b) 1) : ℕ) : ℤ) := by
          exact_mod_cast h2
        exact le_trans h1 h3
      · have h1 := ih x hx_tl
        have h2 : tl.foldr (fun a b => max a.natAbs b) 1 ≤
            max hd.natAbs (tl.foldr (fun a b => max a.natAbs b) 1) := le_max_right _ _
        have h3 : ((tl.foldr (fun a b => max a.natAbs b) 1 : ℕ) : ℤ) ≤
            ((max hd.natAbs (tl.foldr (fun a b => max a.natAbs b) 1) : ℕ) : ℤ) := by
          exact_mod_cast h2
        exact le_trans h1 h3
  let U : ℕ := S₀.foldr (fun a b => max a.natAbs b) 1
  refine ⟨U, hfold_ge1 S₀, ?_⟩
  intro m
  have hin : ((k (S S₀ m) : ℕ) : ℤ) ∈ S₀ := orbit_mem_S0 S₀ hclosed m _ (hclosed m)
  have hle := hfold_mem S₀ _ hin
  exact_mod_cast hle

/-- 若封闭轨道永不取到 1，则必无穷多次取到 2。 -/
private lemma two_infinitely_often (S₀ : List ℤ) (hS : S₀ ≠ [])
    (hclosed : ∀ m : ℕ, ((k (S S₀ m) : ℕ) : ℤ) ∈ S S₀ m)
    (hno1 : ∀ m : ℕ, k (S S₀ m) ≠ 1) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ k (S S₀ m) = 2 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨N, hN⟩ := hnot
  obtain ⟨U, _, hU⟩ := k_bdd_of_closed S₀ hclosed
  let w : ℕ → ℤ := fun i => (S S₀ (i + 1))[i]'(by
    rw [S_length]
    have := List.length_pos_iff.mpr hS
    omega)
  have hw_get : ∀ m i : ℕ, (hi : i < (S S₀ m).length) → (S S₀ m)[i] = w i :=
    fun m i hi => S_getElem_eq S₀ hS m i hi
  have hcov : ∀ n : ℕ, S₀.length + N ≤ n → ∃ p : ℕ, 1 ≤ p ∧ 3 * p ≤ n ∧
      ∀ i : ℕ, i < 2 * p → w (n - 3 * p + i) = w (n - 2 * p + i) := by
    intro n hn
    let m := n - S₀.length
    have hm_ge : N ≤ m := by omega
    have hlen_m : (S S₀ m).length = n := by
      rw [S_length]
      omega
    have hk_ge1 : 1 ≤ k (S S₀ m) := one_le_k (S_ne_nil hS m)
    have hk_ne1 : k (S S₀ m) ≠ 1 := hno1 m
    have hk_ne2 : k (S S₀ m) ≠ 2 := hN m hm_ge
    have hk_ge3 : 3 ≤ k (S S₀ m) := by omega
    obtain ⟨X, Y, hY, hL⟩ := k_attained (S_ne_nil hS m)
    obtain ⟨hrp, hper⟩ := per_of_rep (S S₀ m) X Y (k (S S₀ m)) hY (by omega) hL
    have hY1 : 1 ≤ Y.length := List.length_pos_iff.mpr hY
    have h3Y : 3 * Y.length ≤ n := by
      have : 3 * Y.length ≤ k (S S₀ m) * Y.length := Nat.mul_le_mul_right Y.length hk_ge3
      omega
    have hmul_k := sub_one_mul_add (k (S S₀ m)) Y.length (by omega)
    refine ⟨Y.length, hY1, h3Y, ?_⟩
    intro i hi
    let j := (k (S S₀ m) - 3) * Y.length + i
    have hk_sub3 : (k (S S₀ m) - 3) * Y.length + 3 * Y.length = k (S S₀ m) * Y.length := by
      have : (k (S S₀ m) - 3) + 3 = k (S S₀ m) := by omega
      rw [← Nat.add_mul, this]
    have hk_sub2 : (k (S S₀ m) - 3) * Y.length + 2 * Y.length = (k (S S₀ m) - 1) * Y.length := by
      have : (k (S S₀ m) - 3) + 2 = k (S S₀ m) - 1 := by omega
      rw [← Nat.add_mul, this]
    have hj_lt : j < (k (S S₀ m) - 1) * Y.length := by dsimp only [j]; omega
    have heq := hper j hj_lt
    have heq1 : (S S₀ m)[(S S₀ m).length - k (S S₀ m) * Y.length + j]'(by omega) =
        w (n - 3 * Y.length + i) := by
      rw [hw_get m _ (by omega)]
      congr 1
      dsimp only [j]
      omega
    have heq2 : (S S₀ m)[(S S₀ m).length - (k (S S₀ m) - 1) * Y.length + j]'(by omega) =
        w (n - 2 * Y.length + i) := by
      rw [hw_get m _ (by omega)]
      congr 1
      dsimp only [j]
      omega
    rw [heq1, heq2] at heq
    exact heq
  obtain ⟨N', P, hP1, hper⟩ := mrs_cube_ultimately_periodic w (S₀.length + N) hcov
  let m := N' + (U + 1) * P
  let L := S S₀ m
  have hL_len : (S S₀ m).length = S₀.length + m := S_length S₀ m
  have hmul_U : (U + 1 - 1) * P + P = (U + 1) * P := sub_one_mul_add (U + 1) P (by omega)
  have hm_eq : m = N' + (U + 1) * P := rfl
  have hL_eq : L = S S₀ m := rfl
  have hUP_le : (U + 1) * P ≤ L.length := by rw [hL_eq, hL_len, hm_eq]; omega
  have hL_per : ∀ i : ℕ, (hi : i < ((U + 1) - 1) * P) →
      L[L.length - (U + 1) * P + i]'(by omega) =
        L[L.length - ((U + 1) - 1) * P + i]'(by omega) := by
    intro i hi
    change (S S₀ m)[(S S₀ m).length - (U + 1) * P + i]'(by rw [← hL_eq]; omega) =
      (S S₀ m)[(S S₀ m).length - ((U + 1) - 1) * P + i]'(by rw [← hL_eq]; omega)
    rw [hw_get m _ (by omega), hw_get m _ (by omega)]
    have hge : N' ≤ (S S₀ m).length - (U + 1) * P + i := by rw [hL_len, hm_eq]; omega
    have hadd : (S S₀ m).length - (U + 1) * P + i + P = (S S₀ m).length - ((U + 1) - 1) * P + i := by
      rw [hL_len, hm_eq]; omega
    rw [← hadd]
    exact hper _ hge
  obtain ⟨X, Y, hY, _, hL_rep⟩ := has_rep_of_per L (U + 1) P (by omega) hP1 hUP_le hL_per
  have hU1_le : U + 1 ≤ k (S S₀ m) := le_csSup (bddAbove_exponents (S S₀ m)) ⟨X, Y, hY, hL_rep⟩
  have h_le_U := hU m
  omega

/-- 离散介值定理：每次至多增 1 的自然数函数必取遍初值与终值之间的一切整数。 -/
private lemma discrete_ivt (f : ℕ → ℕ) (hstep : ∀ m : ℕ, f (m + 1) ≤ f m + 1) :
    ∀ a b r : ℕ, a ≤ b → f a ≤ r → r ≤ f b → ∃ m : ℕ, a ≤ m ∧ m ≤ b ∧ f m = r := by
  intro a b r hab hfa hfb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact ⟨a, le_rfl, le_rfl, by simp at hfb; omega⟩
  | succ d ih =>
    by_cases hprev : r ≤ f (a + d)
    · obtain ⟨m, hm1, hm2, hm3⟩ := ih (Nat.le_add_right a d) hprev
      exact ⟨m, hm1, by omega, hm3⟩
    · have hlt : f (a + d) < r := by omega
      have hst := hstep (a + d)
      rw [← Nat.add_assoc] at hfb
      have heq : f (a + d + 1) = r := by omega
      exact ⟨a + d + 1, by omega, by omega, heq⟩

/-- 有限集阈值归并：若有限集内每个元素各自在某时刻之后不再出现，则存在统一时刻使它们都不再出现。 -/
private lemma finset_eventually_avoid (f : ℕ → ℕ) (s : Finset ℕ)
    (h : ∀ r ∈ s, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → f m ≠ r) :
    ∃ N₀ : ℕ, ∀ r ∈ s, ∀ m : ℕ, N₀ ≤ m → f m ≠ r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hx => by simp at hx⟩
  | @insert a s ha ih =>
    obtain ⟨N_a, hNa⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨N_s, hNs⟩ := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
    refine ⟨max N_a N_s, ?_⟩
    intro r hr m hm
    rcases Finset.mem_insert.mp hr with rfl | hrs
    · exact hNa m (le_trans (le_max_left _ _) hm)
    · exact hNs r hrs m (le_trans (le_max_right _ _) hm)

/-- 封闭无 1 轨道的极限频谱定理：存在 `K ≥ 3` 及阈值 `N₀`，自 `N₀` 起值域全落在 `[2, K]` 内且 `[2, K]` 每个值均无穷次出现。 -/
private lemma orbit_inf_spectrum (S₀ : List ℤ) (hS : S₀ ≠ [])
    (hclosed : ∀ m : ℕ, ((k (S S₀ m) : ℕ) : ℤ) ∈ S S₀ m)
    (hno1 : ∀ m : ℕ, k (S S₀ m) ≠ 1) :
    ∃ K N₀ : ℕ, 3 ≤ K ∧
      (∀ m : ℕ, N₀ ≤ m → 2 ≤ k (S S₀ m) ∧ k (S S₀ m) ≤ K) ∧
      (∀ r : ℕ, 2 ≤ r → r ≤ K → ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ k (S S₀ m) = r) := by
  obtain ⟨U, _, hU⟩ := k_bdd_of_closed S₀ hclosed
  let InfVals : Set ℕ := { r : ℕ | ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ k (S S₀ m) = r }
  have h2_mem : 2 ∈ InfVals := two_infinitely_often S₀ hS hclosed hno1
  have hbdd : BddAbove InfVals := by
    refine ⟨U, ?_⟩
    intro r hr
    obtain ⟨m, _, rfl⟩ := hr 0
    exact hU m
  let K := sSup InfVals
  have hK_mem : K ∈ InfVals := Nat.sSup_mem ⟨2, h2_mem⟩ hbdd
  have h2_le_K : 2 ≤ K := le_csSup hbdd h2_mem
  have havoid : ∀ r ∈ Finset.Icc (K + 1) U, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → k (S S₀ m) ≠ r := by
    intro r hr
    have hr_gt : K < r := (Finset.mem_Icc.mp hr).1
    have hr_not : r ∉ InfVals := by
      intro hin
      have hle := le_csSup hbdd hin
      omega
    change ¬ ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ k (S S₀ m) = r at hr_not
    push Not at hr_not
    exact hr_not
  obtain ⟨N₀, hN₀⟩ := finset_eventually_avoid (fun m => k (S S₀ m)) (Finset.Icc (K + 1) U) havoid
  have hbound : ∀ m : ℕ, N₀ ≤ m → 2 ≤ k (S S₀ m) ∧ k (S S₀ m) ≤ K := by
    intro m hm
    have hge1 := one_le_k (S_ne_nil hS m)
    have hne1 := hno1 m
    have hleU := hU m
    refine ⟨by omega, ?_⟩
    by_contra hgt
    have hr_mem : k (S S₀ m) ∈ Finset.Icc (K + 1) U := Finset.mem_Icc.mpr ⟨by omega, hleU⟩
    exact hN₀ (k (S S₀ m)) hr_mem m hm rfl
  have hK_ge3 : 3 ≤ K := by
    by_contra hK_lt
    have hK_eq2 : K = 2 := by omega
    have hall2 : ∀ m : ℕ, N₀ ≤ m → k (S S₀ m) = 2 := by
      intro m hm
      have hb := hbound m hm
      omega
    have hk0 : k (S S₀ N₀) = 2 := hall2 N₀ le_rfl
    have hk1 : k (S S₀ (N₀ + 1)) = 2 := hall2 (N₀ + 1) (by omega)
    have hk2 : k (S S₀ (N₀ + 2)) = 2 := hall2 (N₀ + 2) (by omega)
    have hk3 : k (S S₀ (N₀ + 3)) = 2 := hall2 (N₀ + 3) (by omega)
    have hrep3 : S S₀ (N₀ + 3) = S S₀ N₀ ++ (List.replicate 3 [(2 : ℤ)]).flatten := by
      change ((S S₀ N₀ ++ [Int.ofNat (k (S S₀ N₀))]) ++
          [Int.ofNat (k (S S₀ (N₀ + 1)))]) ++ [Int.ofNat (k (S S₀ (N₀ + 2)))] = _
      rw [hk0, hk1, hk2]
      simp [List.replicate, List.append_assoc]
    have h3_le : 3 ≤ k (S S₀ (N₀ + 3)) :=
      le_csSup (bddAbove_exponents (S S₀ (N₀ + 3))) ⟨S S₀ N₀, [2], by simp, hrep3⟩
    omega
  refine ⟨K, N₀, hK_ge3, hbound, ?_⟩
  intro r hr2 hrK N
  obtain ⟨m₁, hm₁_ge, hm₁_eq⟩ := h2_mem N
  obtain ⟨m₂, hm₂_ge, hm₂_eq⟩ := hK_mem m₁
  have hstep : ∀ m : ℕ, k (S S₀ (m + 1)) ≤ k (S S₀ m) + 1 := by
    intro m
    change k (S S₀ m ++ [Int.ofNat (k (S S₀ m))]) ≤ k (S S₀ m) + 1
    exact k_append_le_succ (S S₀ m) (S_ne_nil hS m) _
  obtain ⟨m, hm1, _, hm_eq⟩ := discrete_ivt (fun m => k (S S₀ m)) hstep m₁ m₂ r hm₂_ge
    (by omega) (by omega)
  exact ⟨m, le_trans hm₁_ge hm1, hm_eq⟩

/-- 截断前缀不改变充分长封闭后缀的 curling number（核心截断不变性）。 -/
private lemma k_drop_eq_of_suffix_bound (L : List ℤ) (P_cut K : ℕ)
    (h2P : 2 * P_cut ≤ L.length) (hL_ne : P_cut < L.length)
    (hbad : ∀ hpos : 1 ≤ P_cut,
      L[P_cut - 1]'(by omega) < 2 ∨ (K : ℤ) < L[P_cut - 1]'(by omega))
    (hsuf : ∀ i : ℕ, (hi : i < L.length) → P_cut ≤ i →
      (2 : ℤ) ≤ L[i] ∧ L[i] ≤ (K : ℤ)) :
    k (L.drop P_cut) = k L := by
  have hdrop_ne : L.drop P_cut ≠ [] := by
    rw [← List.length_pos_iff, List.length_drop]
    omega
  apply le_antisymm
  · obtain ⟨X, Y, hY, hdrop_rep⟩ := k_attained hdrop_ne
    have hrep : L = (L.take P_cut ++ X) ++ (List.replicate (k (L.drop P_cut)) Y).flatten := by
      calc
        L = L.take P_cut ++ L.drop P_cut := (List.take_append_drop P_cut L).symm
        _ = L.take P_cut ++ (X ++ (List.replicate (k (L.drop P_cut)) Y).flatten) := by
          conv_lhs => rw [hdrop_rep]
        _ = (L.take P_cut ++ X) ++ (List.replicate (k (L.drop P_cut)) Y).flatten := by
          rw [List.append_assoc]
    exact le_csSup (bddAbove_exponents L) ⟨L.take P_cut ++ X, Y, hY, hrep⟩
  · by_cases hr1 : k L ≤ 1
    · have := one_le_k hdrop_ne
      omega
    · have hr2 : 2 ≤ k L := by omega
      have hL_ne_nil : L ≠ [] := List.length_pos_iff.mp (by omega)
      obtain ⟨X, Y, hY, hrep⟩ := k_attained hL_ne_nil
      by_cases hPX : P_cut ≤ X.length
      · have hdrop_rep : L.drop P_cut = X.drop P_cut ++ (List.replicate (k L) Y).flatten := by
          conv_lhs => rw [hrep]
          rw [List.drop_append]
          have hsub0 : P_cut - X.length = 0 := Nat.sub_eq_zero_of_le hPX
          rw [hsub0, List.drop_zero]
        exact le_csSup (bddAbove_exponents (L.drop P_cut)) ⟨X.drop P_cut, Y, hY, hdrop_rep⟩
      · exfalso
        have hXP : X.length < P_cut := by omega
        have hP_pos : 1 ≤ P_cut := by omega
        let bad := P_cut - 1
        have hbad_lt : bad < P_cut := by omega
        have hbad_ge : X.length ≤ bad := by omega
        have hbad_cond := hbad hP_pos
        obtain ⟨hrp, hper⟩ := per_of_rep L X Y (k L) hY (by omega) hrep
        have hY_pos : 1 ≤ Y.length := List.length_pos_iff.mpr hY
        have hlen_rep : L.length = X.length + k L * Y.length := by
          conv_lhs => rw [hrep]
          rw [List.length_append, replicate_flatten_length]
        have hmul_k := sub_one_mul_add (k L) Y.length (by omega)
        have h2Y_le : 2 * Y.length ≤ L.length := by
          have : 2 * Y.length ≤ k L * Y.length := Nat.mul_le_mul_right Y.length hr2
          omega
        let i₀ := bad - X.length
        have hi₀_lt : i₀ < k L * Y.length := by omega
        let pos := (L.length - Y.length) + (i₀ % Y.length)
        have hpos_ge : P_cut ≤ pos := by
          dsimp only [pos]
          omega
        have hpos_lt : pos < L.length := by
          have := Nat.mod_lt i₀ hY_pos
          dsimp only [pos]
          omega
        have hsuf_pos := hsuf pos hpos_lt hpos_ge
        have hL_idx_eq : ∀ Z : List ℤ, L = Z → ∀ u : ℕ, (hu1 : u < L.length) → (hu2 : u < Z.length) →
            L[u]'hu1 = Z[u]'hu2 := by
          rintro Z rfl u hu1 hu2
          rfl
        have hget_bad : L[bad]'(by omega) = Y[i₀ % Y.length]'(Nat.mod_lt _ hY_pos) := by
          have hbad_pos : X.length + i₀ < (X ++ (List.replicate (k L) Y).flatten).length := by
            rw [← hrep]; omega
          have hb_eq : bad = X.length + i₀ := by dsimp only [i₀]; omega
          have h1 : L[bad]'(by omega) =
              (X ++ (List.replicate (k L) Y).flatten)[X.length + i₀]'hbad_pos := by
            have h0 := hL_idx_eq (X ++ (List.replicate (k L) Y).flatten) hrep bad (by omega)
              (by rw [← hrep]; omega)
            rw [h0]
            congr 1
          rw [h1, List.getElem_append_right (by omega)]
          have hsub : X.length + i₀ - X.length = i₀ := by omega
          simp only [hsub]
          exact replicate_flatten_getElem (k L) Y hY i₀ (by rw [replicate_flatten_length]; exact hi₀_lt)
        have hget_pos : L[pos]'hpos_lt = Y[i₀ % Y.length]'(Nat.mod_lt _ hY_pos) := by
          let j₀ := (k L - 1) * Y.length + (i₀ % Y.length)
          have hj₀_lt : j₀ < k L * Y.length := by
            have := Nat.mod_lt i₀ hY_pos
            dsimp only [j₀]
            omega
          have hp_pos : X.length + j₀ < (X ++ (List.replicate (k L) Y).flatten).length := by
            rw [List.length_append, replicate_flatten_length]
            omega
          have hp_eq : pos = X.length + j₀ := by
            dsimp only [pos, j₀]
            omega
          have h1 : L[pos]'hpos_lt =
              (X ++ (List.replicate (k L) Y).flatten)[X.length + j₀]'hp_pos := by
            have h0 := hL_idx_eq (X ++ (List.replicate (k L) Y).flatten) hrep pos hpos_lt (hp_eq ▸ hp_pos)
            rw [h0]
            congr 1
          rw [h1, List.getElem_append_right (by omega)]
          have hsub : X.length + j₀ - X.length = j₀ := by omega
          simp only [hsub]
          rw [replicate_flatten_getElem (k L) Y hY j₀ (by rw [replicate_flatten_length]; exact hj₀_lt)]
          have hmod : j₀ % Y.length = i₀ % Y.length := by
            dsimp only [j₀]
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_mod]
          simp [hmod]
        have heq_val : L[bad]'(by omega) = L[pos]'hpos_lt := hget_bad.trans hget_pos.symm
        rw [heq_val] at hbad_cond
        omega

/-- 截断序列归纳等价与最终反证闭合（独立引理，避免 `main` 局部定义展开超时）。 -/
private lemma main_drop_contradiction (hH1 : H1) (hH2 : H2) (S₀ : List ℤ) (hS : S₀ ≠ [])
    (hno1 : ∀ m : ℕ, k (S S₀ m) ≠ 1) (K N₀ P_cut M₀ : ℕ) (hK3 : 3 ≤ K)
    (hM₀ : N₀ + 2 * P_cut ≤ M₀)
    (hbound : ∀ m : ℕ, N₀ ≤ m → 2 ≤ k (S S₀ m) ∧ k (S S₀ m) ≤ K)
    (hinf : ∀ r : ℕ, 2 ≤ r → r ≤ K → ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ k (S S₀ m) = r)
    (w : ℕ → ℤ) (hw_get : ∀ m i : ℕ, (hi : i < (S S₀ m).length) → (S S₀ m)[i] = w i)
    (hP_cut_bad : 1 ≤ P_cut → w (P_cut - 1) < 2 ∨ (K : ℤ) < w (P_cut - 1))
    (hw_clean : ∀ i : ℕ, P_cut ≤ i → (2 : ℤ) ≤ w i ∧ w i ≤ (K : ℤ))
    (hr_in : ∀ r : ℕ, 2 ≤ r → r ≤ K → ((r : ℕ) : ℤ) ∈ (S S₀ M₀).drop P_cut) :
    False := by
  let S'₀ := (S S₀ M₀).drop P_cut
  have hS0_len_pos : 0 < S₀.length := List.length_pos_iff.mpr hS
  have hS0'_len_pos : P_cut < (S S₀ M₀).length := by
    rw [S_length]; omega
  have hS0'_ne : S'₀ ≠ [] := by
    dsimp only [S'₀]
    rw [← List.length_pos_iff, List.length_drop]
    omega
  have hS0'_range : ∀ x ∈ S'₀, (2 : ℤ) ≤ x ∧ x ≤ (K : ℤ) := by
    intro x hx
    obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hx
    have hlt : P_cut + idx < (S S₀ M₀).length := by
      dsimp only [S'₀] at hidx_lt
      rw [List.length_drop] at hidx_lt
      omega
    have heq1 : S'₀[idx]'hidx_lt = (S S₀ M₀)[P_cut + idx]'hlt := by
      dsimp only [S'₀]
      rw [List.getElem_drop]
    rw [heq1, hw_get M₀ (P_cut + idx) hlt]
    exact hw_clean (P_cut + idx) (by omega)
  have hS'_step : ∀ m : ℕ, S S'₀ m = (S S₀ (M₀ + m)).drop P_cut ∧
      k (S S'₀ m) = k (S S₀ (M₀ + m)) := by
    intro m
    induction m with
    | zero =>
      have h_eq : S S'₀ 0 = (S S₀ M₀).drop P_cut := rfl
      refine ⟨h_eq, ?_⟩
      rw [h_eq]
      exact k_drop_eq_of_suffix_bound (S S₀ M₀) P_cut K
        (by rw [S_length]; omega)
        hS0'_len_pos
        (fun hpos => by
          rw [hw_get M₀ (P_cut - 1) (by rw [S_length]; omega)]
          exact hP_cut_bad hpos)
        (fun i hi hip => by
          rw [hw_get M₀ i hi]
          exact hw_clean i hip)
    | succ m ih =>
      obtain ⟨ih_S, ih_k⟩ := ih
      have hlen_ge : P_cut ≤ (S S₀ (M₀ + m)).length := by
        rw [S_length]; omega
      have hnext : S S'₀ (m + 1) = (S S₀ (M₀ + (m + 1))).drop P_cut := by
        change S S'₀ m ++ [Int.ofNat (k (S S'₀ m))] =
          (S S₀ (M₀ + m) ++ [Int.ofNat (k (S S₀ (M₀ + m)))]).drop P_cut
        rw [ih_k, ih_S, List.drop_append]
        have hsub0 : P_cut - (S S₀ (M₀ + m)).length = 0 := Nat.sub_eq_zero_of_le hlen_ge
        rw [hsub0, List.drop_zero]
      refine ⟨hnext, ?_⟩
      rw [hnext]
      exact k_drop_eq_of_suffix_bound (S S₀ (M₀ + (m + 1))) P_cut K
        (by rw [S_length]; omega)
        (by rw [S_length]; omega)
        (fun hpos => by
          rw [hw_get (M₀ + (m + 1)) (P_cut - 1) (by rw [S_length]; omega)]
          exact hP_cut_bad hpos)
        (fun i hi hip => by
          rw [hw_get (M₀ + (m + 1)) i hi]
          exact hw_clean i hip)
  have hS'_closed : ∀ m : ℕ, ((k (S S'₀ m) : ℕ) : ℤ) ∈ S S'₀ m := by
    intro m
    have hk_eq := (hS'_step m).2
    have hb := hbound (M₀ + m) (by omega)
    rw [hk_eq]
    have hin : ((k (S S₀ (M₀ + m)) : ℕ) : ℤ) ∈ S'₀ := hr_in _ hb.1 hb.2
    obtain ⟨tail, ht⟩ := S_prefix_of_le S'₀ 0 m (Nat.zero_le m)
    change S S'₀ m = S'₀ ++ tail at ht
    rw [ht]
    exact List.mem_append_left tail hin
  have hS'_inf : ∀ r : ℕ, 2 ≤ r → r ≤ K → ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ k (S S'₀ m) = r := by
    intro r hr2 hrK N
    obtain ⟨m', hm'_ge, hm'_eq⟩ := hinf r hr2 hrK (M₀ + N)
    refine ⟨m' - M₀, by omega, ?_⟩
    rw [(hS'_step (m' - M₀)).2]
    have hm_add : M₀ + (m' - M₀) = m' := by omega
    rw [hm_add]
    exact hm'_eq
  by_cases hK_eq3 : K = 3
  · subst K
    have hS0'_23 : ∀ x ∈ S'₀, x = 2 ∨ x = 3 := by
      intro x hx
      have hrx := hS0'_range x hx
      omega
    obtain ⟨m, hm⟩ := hH1 S'₀ hS0'_ne hS0'_23 hS'_closed
      (hS'_inf 2 le_rfl (by omega)) (hS'_inf 3 (by omega) le_rfl)
    rw [(hS'_step m).2] at hm
    exact hno1 (M₀ + m) hm
  · have hK4 : 4 ≤ K := by omega
    obtain ⟨m, hm⟩ := hH2 K hK4 S'₀ hS0'_ne hS0'_range hS'_closed hS'_inf
    rw [(hS'_step m).2] at hm
    exact hno1 (M₀ + m) hm

end Helpers

theorem main : H1 → H2 → OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1.H2 := by
  intro hH1 hH2 S₀ hS hclosed
  by_contra hno1
  push Not at hno1
  obtain ⟨K, N₀, hK3, hbound, hinf⟩ := orbit_inf_spectrum S₀ hS hclosed hno1
  let w : ℕ → ℤ := fun i => (S S₀ (i + 1))[i]'(by
    rw [S_length]
    have := List.length_pos_iff.mpr hS
    omega)
  have hw_get : ∀ m i : ℕ, (hi : i < (S S₀ m).length) → (S S₀ m)[i] = w i :=
    fun m i hi => S_getElem_eq S₀ hS m i hi
  have hw_k : ∀ m : ℕ, w (S₀.length + m) = ((k (S S₀ m) : ℕ) : ℤ) := by
    intro m
    have hpos : 0 < S₀.length := List.length_pos_iff.mpr hS
    have hlt : S₀.length + m < (S S₀ (m + 1)).length := by
      rw [S_length]; omega
    have h1 := (hw_get (m + 1) (S₀.length + m) hlt).symm
    have hlen_m : (S S₀ m).length = S₀.length + m := S_length S₀ m
    have h2 : (S S₀ (m + 1))[S₀.length + m]'hlt =
        ((S S₀ m) ++ [Int.ofNat (k (S S₀ m))])[S₀.length + m]'(by rw [List.length_append, hlen_m]; simp) := rfl
    rw [h2, List.getElem_append_right (by rw [hlen_m])] at h1
    have hsub : S₀.length + m - (S S₀ m).length = 0 := by omega
    simpa [hsub] using h1
  have hw_tail : ∀ i : ℕ, S₀.length + N₀ ≤ i → (2 : ℤ) ≤ w i ∧ w i ≤ (K : ℤ) := by
    intro i hi
    have heq : i = S₀.length + (i - S₀.length) := by omega
    rw [heq, hw_k]
    have hb := hbound (i - S₀.length) (by omega)
    exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  let P₀ := S₀.length + N₀
  let Bads : Finset ℕ := (Finset.range P₀).filter (fun i => w i < 2 ∨ (K : ℤ) < w i)
  let P_cut : ℕ := if h : Bads.Nonempty then Bads.max' h + 1 else 0
  have hP_cut_le : P_cut ≤ P₀ := by
    dsimp only [P_cut]
    split_ifs with h
    · have hmem : Bads.max' h ∈ Finset.range P₀ := (Finset.mem_filter.mp (Bads.max'_mem h)).1
      exact Finset.mem_range.mp hmem
    · exact Nat.zero_le _
  have hP_cut_bad : ∀ hpos : 1 ≤ P_cut, w (P_cut - 1) < 2 ∨ (K : ℤ) < w (P_cut - 1) := by
    intro hpos
    dsimp only [P_cut] at hpos ⊢
    split_ifs at hpos ⊢ with h
    · have hmem : Bads.max' h ∈ Bads := Bads.max'_mem h
      have hpred := (Finset.mem_filter.mp hmem).2
      simpa [Nat.add_sub_cancel] using hpred
    · omega
  have hw_clean : ∀ i : ℕ, P_cut ≤ i → (2 : ℤ) ≤ w i ∧ w i ≤ (K : ℤ) := by
    intro i hi
    by_cases hip : i < P₀
    · by_contra hbad_i
      have hmem : i ∈ Bads := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hip, ?_⟩
        by_contra hok
        push Not at hok
        exact hbad_i hok
      have hne : Bads.Nonempty := ⟨i, hmem⟩
      have hmax : i ≤ Bads.max' hne := Finset.le_max' Bads i hmem
      have hP_eq : P_cut = Bads.max' hne + 1 := dif_pos hne
      omega
    · exact hw_tail i (by omega)
  have hex_full : ∀ b : ℕ, 2 ≤ b → b ≤ K → ∃ M : ℕ, ∀ r : ℕ, 2 ≤ r → r ≤ b →
      ∃ j : ℕ, j < M ∧ P_cut ≤ S₀.length + j ∧ k (S S₀ j) = r := by
    intro b hb2 hbK
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases hb1 : b < 2
      · have hb_eq1 : b = 1 := by omega
        subst hb_eq1
        obtain ⟨j, hj_ge, hj_eq⟩ := hinf 2 le_rfl (by omega) P_cut
        refine ⟨j + 1, ?_⟩
        intro r hr2 hr_le
        have hr_eq2 : r = 2 := by omega
        subst hr_eq2
        exact ⟨j, by omega, by omega, hj_eq⟩
      · have hb2' : 2 ≤ b := by omega
        obtain ⟨M₁, hM₁⟩ := ih hb2' (by omega)
        obtain ⟨j, hj_ge, hj_eq⟩ := hinf (b + 1) (by omega) hbK P_cut
        refine ⟨max M₁ (j + 1), ?_⟩
        intro r hr2 hr_le
        by_cases hrb : r ≤ b
        · obtain ⟨jr, hjr1, hjr2, hjr3⟩ := hM₁ r hr2 hrb
          exact ⟨jr, lt_of_lt_of_le hjr1 (le_max_left _ _), hjr2, hjr3⟩
        · have : r = b + 1 := by omega
          subst this
          exact ⟨j, lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _), by omega, hj_eq⟩
  obtain ⟨M_full, hM_full⟩ := hex_full K (by omega) le_rfl
  let M₀ := max (N₀ + 2 * P_cut) M_full
  have hM₀_ge : N₀ + 2 * P_cut ≤ M₀ := le_max_left _ _
  have hr_in_S0' : ∀ r : ℕ, 2 ≤ r → r ≤ K → ((r : ℕ) : ℤ) ∈ (S S₀ M₀).drop P_cut := by
    intro r hr2 hrK
    obtain ⟨j, hj_lt, hj_cut, hj_eq⟩ := hM_full r hr2 hrK
    have hM_le : M_full ≤ M₀ := le_max_right _ _
    have hj_len : S₀.length + j < (S S₀ M₀).length := by
      rw [S_length]
      omega
    have hget : (S S₀ M₀)[S₀.length + j]'hj_len = ((r : ℕ) : ℤ) := by
      rw [hw_get M₀ (S₀.length + j) hj_len, hw_k j, hj_eq]
    rw [← hget]
    have hidx : S₀.length + j - P_cut < ((S S₀ M₀).drop P_cut).length := by
      rw [List.length_drop]
      omega
    have hget' : ((S S₀ M₀).drop P_cut)[S₀.length + j - P_cut]'hidx =
        (S S₀ M₀)[S₀.length + j]'hj_len := by
      rw [List.getElem_drop]
      congr 1
      omega
    rw [← hget']
    exact List.getElem_mem _
  exact main_drop_contradiction hH1 hH2 S₀ hS hno1 K N₀ P_cut M₀ hK3 hM₀_ge hbound hinf w hw_get
    hP_cut_bad hw_clean hr_in_S0'

end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1_H2_R1


