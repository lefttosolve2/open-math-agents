import OMAReductions.R_oeis_a271620_R1

-- Step oeis-a271620.R1.H1: hypothesis H1 of reduction oeis-a271620.R1
-- Credit: @aren209
-- H1 := ∀ g : Position → ℕ, IsGrundy g → ∀ k j : ℕ, g ![0, 0, 2 ^ (2 * k) * (2 * j + 1)] = 0

open OMA.S_oeis_a271620

namespace OMA.R_oeis_a271620_R1_H1_Proof

private def evenV2 : ℕ → Prop
  | 0 => True
  | n + 1 => if (n + 1) % 2 = 1 then True else ¬ evenV2 ((n + 1) / 2)

private lemma evenV2_zero : evenV2 0 := by simp [evenV2]

private lemma evenV2_odd {n : ℕ} (h : n % 2 = 1) : evenV2 n := by
  cases n with
  | zero => simp at h
  | succ m => simp [evenV2, h]

private lemma evenV2_two_mul {m : ℕ} (hm : 0 < m) : evenV2 (2 * m) ↔ ¬ evenV2 m := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
  have hmod : (k + 1) % 2 ≠ 1 := by omega
  have hdiv : (k + 1) / 2 = m := by omega
  rw [hk, evenV2, if_neg hmod, hdiv]

private lemma evenV2_half {m : ℕ} (hm : 0 < m) (h : ¬ evenV2 (2 * m)) : evenV2 m := by
  by_contra hnm
  exact h ((evenV2_two_mul hm).mpr hnm)

private lemma evenV2_not_implies_even {n : ℕ} (hn : ¬ evenV2 n) : n % 2 = 0 ∧ 0 < n := by
  by_cases hz : n = 0
  · subst hz
    exact absurd evenV2_zero hn
  · by_cases ho : n % 2 = 1
    · exact absurd (evenV2_odd ho) hn
    · omega

private lemma evenV2_pow_two_mul (k j : ℕ) : evenV2 (2 ^ (2 * k) * (2 * j + 1)) := by
  induction k with
  | zero => exact evenV2_odd (by omega)
  | succ k ih =>
    have hm : 0 < 2 ^ (2 * k) * (2 * j + 1) := Nat.mul_pos (pow_pos (by decide) _) (by omega)
    have h4 : 2 ^ (2 * (k + 1)) * (2 * j + 1) = 2 * (2 * (2 ^ (2 * k) * (2 * j + 1))) := by
      have hp : 2 ^ (2 * (k + 1)) * (2 * j + 1) = 4 * (2 ^ (2 * k) * (2 * j + 1)) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
        ac_rfl
      omega
    rw [h4, evenV2_two_mul (by omega), evenV2_two_mul hm, not_not]
    exact ih

private def sumSq (p : Position) : ℕ := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2

private lemma sq_transfer {a b k : ℕ} (hk : 0 < k) (h : b + 2 * k ≤ a) :
    (a - k) ^ 2 + (b + k) ^ 2 < a ^ 2 + b ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hsub : b + 2 * k + d - k = b + k + d := by omega
  rw [hsub]
  nlinarith

private lemma sumSq_lt_of_isMove {p q : Position} (h : IsMove p q) : sumSq q < sumSq p := by
  obtain ⟨i, j, hij, k, hk, hle, hqi, hqj, hrest⟩ := h
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · exact absurd rfl hij
  · have h2 : q 2 = p 2 := hrest 2 (by decide) (by decide)
    have ht := sq_transfer hk hle
    dsimp [sumSq]; rw [hqi, hqj, h2]; omega
  · have h1 : q 1 = p 1 := hrest 1 (by decide) (by decide)
    have ht := sq_transfer hk hle
    dsimp [sumSq]; rw [hqi, hqj, h1]; omega
  · have h2 : q 2 = p 2 := hrest 2 (by decide) (by decide)
    have ht := sq_transfer hk hle
    dsimp [sumSq]; rw [hqi, hqj, h2]; omega
  · exact absurd rfl hij
  · have h0 : q 0 = p 0 := hrest 0 (by decide) (by decide)
    have ht := sq_transfer hk hle
    dsimp [sumSq]; rw [hqi, hqj, h0]; omega
  · have h1 : q 1 = p 1 := hrest 1 (by decide) (by decide)
    have ht := sq_transfer hk hle
    dsimp [sumSq]; rw [hqi, hqj, h1]; omega
  · have h0 : q 0 = p 0 := hrest 0 (by decide) (by decide)
    have ht := sq_transfer hk hle
    dsimp [sumSq]; rw [hqi, hqj, h0]; omega
  · exact absurd rfl hij

private def absDiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

private lemma absDiff_comm (a b : ℕ) : absDiff a b = absDiff b a := by
  simp only [absDiff]
  split_ifs <;> omega

private lemma absDiff_of_le {x y : ℕ} (h : x ≤ y) : absDiff x y = y - x := if_pos h

private lemma absDiff_of_ge {x y : ℕ} (h : y ≤ x) : absDiff x y = x - y := by
  rw [absDiff_comm]
  exact if_pos h

private def ZeroPos (p : Position) : Prop :=
  ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ p i = p j ∧ evenV2 (absDiff (p i) (p k))

private lemma zeroPos_iff (p : Position) :
    ZeroPos p ↔
      (p 0 = p 1 ∧ evenV2 (absDiff (p 0) (p 2))) ∨
      (p 0 = p 2 ∧ evenV2 (absDiff (p 0) (p 1))) ∨
      (p 1 = p 2 ∧ evenV2 (absDiff (p 1) (p 0))) := by
  constructor
  · rintro ⟨i, j, k, hij, hik, hjk, heq, hev⟩
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    all_goals
      first
      | exact absurd rfl hij
      | exact absurd rfl hik
      | exact absurd rfl hjk
      | exact Or.inl ⟨heq, hev⟩
      | exact Or.inl ⟨heq.symm, heq ▸ hev⟩
      | exact Or.inr (Or.inl ⟨heq, hev⟩)
      | exact Or.inr (Or.inl ⟨heq.symm, heq ▸ hev⟩)
      | exact Or.inr (Or.inr ⟨heq, hev⟩)
      | exact Or.inr (Or.inr ⟨heq.symm, heq ▸ hev⟩)
  · rintro (⟨h01, hev⟩ | ⟨h02, hev⟩ | ⟨h12, hev⟩)
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, hev⟩
    · exact ⟨0, 2, 1, by decide, by decide, by decide, h02, hev⟩
    · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, hev⟩

private lemma isMove_comp {p q : Position} (e : Equiv.Perm (Fin 3)) (h : IsMove p q) :
    IsMove (p ∘ e) (q ∘ e) := by
  obtain ⟨i, j, hij, k, hk, hle, hqi, hqj, hrest⟩ := h
  refine ⟨e.symm i, e.symm j, e.symm.injective.ne hij, k, hk, ?_, ?_, ?_, ?_⟩
  · simpa using hle
  · simpa using hqi
  · simpa using hqj
  · intro l hli hlj
    exact hrest (e l) (fun he => hli (by rw [← he, Equiv.symm_apply_apply]))
      (fun he => hlj (by rw [← he, Equiv.symm_apply_apply]))

private lemma zeroPos_comp {p : Position} (e : Equiv.Perm (Fin 3)) :
    ZeroPos (p ∘ e) ↔ ZeroPos p := by
  constructor
  · rintro ⟨i, j, k, hij, hik, hjk, heq, hev⟩
    exact ⟨e i, e j, e k, e.injective.ne hij, e.injective.ne hik, e.injective.ne hjk, heq, hev⟩
  · rintro ⟨i, j, k, hij, hik, hjk, heq, hev⟩
    refine ⟨e.symm i, e.symm j, e.symm k,
      e.symm.injective.ne hij, e.symm.injective.ne hik, e.symm.injective.ne hjk, ?_, ?_⟩
    · simpa using heq
    · simpa using hev

private lemma exists_sort_perm (p : Position) :
    ∃ e : Equiv.Perm (Fin 3), p (e 0) ≤ p (e 1) ∧ p (e 1) ≤ p (e 2) := by
  by_cases h01 : p 0 ≤ p 1 <;> by_cases h12 : p 1 ≤ p 2 <;> by_cases h02 : p 0 ≤ p 2
  · exact ⟨Equiv.refl (Fin 3), h01, h12⟩
  · omega
  · refine ⟨Equiv.swap 1 2, ?_, ?_⟩ <;> simp [Equiv.swap_apply_def] <;> omega
  · refine ⟨(Equiv.swap 0 2).trans (Equiv.swap 0 1), ?_, ?_⟩ <;>
      simp [Equiv.trans_apply, Equiv.swap_apply_def] <;> omega
  · refine ⟨Equiv.swap 0 1, ?_, ?_⟩ <;> simp [Equiv.swap_apply_def] <;> omega
  · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2), ?_, ?_⟩ <;>
      simp [Equiv.trans_apply, Equiv.swap_apply_def] <;> omega
  · omega
  · refine ⟨Equiv.swap 0 2, ?_, ?_⟩ <;> simp [Equiv.swap_apply_def] <;> omega

private lemma no_zero_move_sorted {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hz : ZeroPos ![a, b, c]) {q : Position} (hm : IsMove ![a, b, c] q) : ¬ ZeroPos q := by
  obtain ⟨i, j, hij, k, hk, hle, hqi, hqj, hrest⟩ := hm
  rw [zeroPos_iff] at hz ⊢
  change (a = b ∧ evenV2 (absDiff a c)) ∨ (a = c ∧ evenV2 (absDiff a b)) ∨
    (b = c ∧ evenV2 (absDiff b a)) at hz
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · exact absurd rfl hij
  · change b + 2 * k ≤ a at hle; omega
  · change c + 2 * k ≤ a at hle; omega
  · change a + 2 * k ≤ b at hle
    change q 1 = b - k at hqi
    change q 0 = a + k at hqj
    have hq2 : q 2 = c := hrest 2 (by decide) (by decide)
    rcases hz with ⟨rfl, _⟩ | ⟨hac, _⟩ | ⟨rfl, hev⟩
    · omega
    · omega
    · rintro (⟨hq01, hevq⟩ | ⟨hq02, _⟩ | ⟨hq12, _⟩)
      · have h2k : b - a = 2 * k := by omega
        rw [absDiff_of_le (by omega : q 0 ≤ q 2), show q 2 - q 0 = k by omega] at hevq
        rw [absDiff_of_ge hab, h2k] at hev
        exact (evenV2_two_mul hk).mp hev hevq
      · omega
      · omega
  · exact absurd rfl hij
  · change c + 2 * k ≤ b at hle; omega
  · change a + 2 * k ≤ c at hle
    change q 2 = c - k at hqi
    change q 0 = a + k at hqj
    have hq1 : q 1 = b := hrest 1 (by decide) (by decide)
    rcases hz with ⟨rfl, hev⟩ | ⟨hac, _⟩ | ⟨rfl, hev⟩
    · rintro (⟨hq01, _⟩ | ⟨hq02, hevq⟩ | ⟨hq12, _⟩)
      · omega
      · have h2k : c - a = 2 * k := by omega
        rw [absDiff_of_ge (by omega : q 1 ≤ q 0), show q 0 - q 1 = k by omega] at hevq
        rw [absDiff_of_le hbc, h2k] at hev
        exact (evenV2_two_mul hk).mp hev hevq
      · omega
    · omega
    · rintro (⟨hq01, _⟩ | ⟨hq02, hevq⟩ | ⟨hq12, _⟩)
      · omega
      · have h2k : b - a = 2 * k := by omega
        rw [absDiff_of_le (by omega : q 0 ≤ q 1), show q 1 - q 0 = k by omega] at hevq
        rw [absDiff_of_ge hab, h2k] at hev
        exact (evenV2_two_mul hk).mp hev hevq
      · omega
  · change b + 2 * k ≤ c at hle
    change q 2 = c - k at hqi
    change q 1 = b + k at hqj
    have hq0 : q 0 = a := hrest 0 (by decide) (by decide)
    rcases hz with ⟨rfl, hev⟩ | ⟨hac, _⟩ | ⟨rfl, _⟩
    · rintro (⟨hq01, _⟩ | ⟨hq02, _⟩ | ⟨hq12, hevq⟩)
      · omega
      · omega
      · have h2k : c - a = 2 * k := by omega
        rw [absDiff_of_ge (by omega : q 0 ≤ q 1), show q 1 - q 0 = k by omega] at hevq
        rw [absDiff_of_le hbc, h2k] at hev
        exact (evenV2_two_mul hk).mp hev hevq
    · omega
    · omega
  · exact absurd rfl hij

private lemma mk_move_20 (a b c k : ℕ) (hk : 0 < k) (hle : a + 2 * k ≤ c) :
    IsMove ![a, b, c] ![a + k, b, c - k] := by
  refine ⟨2, 0, by decide, k, hk, by simpa using hle, by simp, by simp, fun l hl2 hl0 => ?_⟩
  fin_cases l <;> simp_all

private lemma mk_move_21 (a b c k : ℕ) (hk : 0 < k) (hle : b + 2 * k ≤ c) :
    IsMove ![a, b, c] ![a, b + k, c - k] := by
  refine ⟨2, 1, by decide, k, hk, by simpa using hle, by simp, by simp, fun l hl2 hl1 => ?_⟩
  fin_cases l <;> simp_all

private lemma mk_move_10 (a b c k : ℕ) (hk : 0 < k) (hle : a + 2 * k ≤ b) :
    IsMove ![a, b, c] ![a + k, b - k, c] := by
  refine ⟨1, 0, by decide, k, hk, by simpa using hle, by simp, by simp, fun l hl1 hl0 => ?_⟩
  fin_cases l <;> simp_all

private lemma exists_zero_move_sorted {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hnz : ¬ ZeroPos ![a, b, c]) : ∃ q, IsMove ![a, b, c] q ∧ ZeroPos q := by
  rw [zeroPos_iff] at hnz
  push Not at hnz
  obtain ⟨h01, h02, h12⟩ := hnz
  change a = b → ¬ evenV2 (absDiff a c) at h01
  change a = c → ¬ evenV2 (absDiff a b) at h02
  change b = c → ¬ evenV2 (absDiff b a) at h12
  by_cases eab : a = b
  · subst eab
    have hne : ¬ evenV2 (c - a) := by
      rw [← absDiff_of_le (by omega : a ≤ c)]
      exact h01 rfl
    obtain ⟨hmod, hpos⟩ := evenV2_not_implies_even hne
    let k := (c - a) / 2
    have hk : 0 < k := by omega
    have h2k : 2 * k = c - a := by omega
    refine ⟨![a, a + k, c - k], mk_move_21 a a c k hk (by omega), ?_⟩
    rw [zeroPos_iff]
    refine Or.inr (Or.inr ⟨by change a + k = c - k; omega, ?_⟩)
    change evenV2 (absDiff (a + k) a)
    rw [absDiff_of_ge (by omega : a ≤ a + k), show a + k - a = k by omega]
    exact evenV2_half hk (h2k ▸ hne)
  · by_cases ebc : b = c
    · have hne : ¬ evenV2 (b - a) := by
        rw [← absDiff_of_ge hab]
        exact h12 ebc
      obtain ⟨hmod, hpos⟩ := evenV2_not_implies_even hne
      let k := (b - a) / 2
      have hk : 0 < k := by omega
      have h2k : 2 * k = b - a := by omega
      refine ⟨![a + k, b - k, c], mk_move_10 a b c k hk (by omega), ?_⟩
      rw [zeroPos_iff]
      refine Or.inl ⟨by change a + k = b - k; omega, ?_⟩
      change evenV2 (absDiff (a + k) c)
      rw [absDiff_of_le (by omega : a + k ≤ c), show c - (a + k) = k by omega]
      exact evenV2_half hk (h2k ▸ hne)
    · let u := b - a
      let v := c - b
      have hu : 0 < u := by omega
      have hv : 0 < v := by omega
      rcases lt_trichotomy u v with huv | huv | huv
      · by_cases hev : evenV2 (v - u)
        · refine ⟨![a + u, b, c - u], mk_move_20 a b c u hu (by omega), ?_⟩
          rw [zeroPos_iff]
          refine Or.inl ⟨by change a + u = b; omega, ?_⟩
          change evenV2 (absDiff (a + u) (c - u))
          rw [absDiff_of_le (by omega : a + u ≤ c - u), show c - u - (a + u) = v - u by omega]
          exact hev
        · obtain ⟨hmod, hpos⟩ := evenV2_not_implies_even hev
          let m := (v - u) / 2
          have hm : 0 < m := by omega
          have h2m : 2 * m = v - u := by omega
          let k := u + m
          refine ⟨![a + k, b, c - k], mk_move_20 a b c k (by omega) (by omega), ?_⟩
          rw [zeroPos_iff]
          refine Or.inr (Or.inl ⟨by change a + k = c - k; omega, ?_⟩)
          change evenV2 (absDiff (a + k) b)
          rw [absDiff_of_ge (by omega : b ≤ a + k), show a + k - b = m by omega]
          exact evenV2_half hm (h2m ▸ hev)
      · refine ⟨![a + u, b, c - u], mk_move_20 a b c u hu (by omega), ?_⟩
        rw [zeroPos_iff]
        refine Or.inl ⟨by change a + u = b; omega, ?_⟩
        change evenV2 (absDiff (a + u) (c - u))
        rw [absDiff_of_le (by omega : a + u ≤ c - u), show c - u - (a + u) = 0 by omega]
        exact evenV2_zero
      · by_cases hev : evenV2 (u - v)
        · refine ⟨![a + v, b, c - v], mk_move_20 a b c v hv (by omega), ?_⟩
          rw [zeroPos_iff]
          refine Or.inr (Or.inr ⟨by change b = c - v; omega, ?_⟩)
          change evenV2 (absDiff b (a + v))
          rw [absDiff_of_ge (by omega : a + v ≤ b), show b - (a + v) = u - v by omega]
          exact hev
        · obtain ⟨hmod, hpos⟩ := evenV2_not_implies_even hev
          let m := (u - v) / 2
          have hm : 0 < m := by omega
          have h2m : 2 * m = u - v := by omega
          let k := v + m
          refine ⟨![a + k, b, c - k], mk_move_20 a b c k (by omega) (by omega), ?_⟩
          rw [zeroPos_iff]
          refine Or.inr (Or.inl ⟨by change a + k = c - k; omega, ?_⟩)
          change evenV2 (absDiff (a + k) b)
          rw [absDiff_of_le (by omega : a + k ≤ b), show b - (a + k) = m by omega]
          exact evenV2_half hm (h2m ▸ hev)

private lemma grundy_zero_iff {g : Position → ℕ} (hg : IsGrundy g) (p : Position) :
    g p = 0 ↔ ZeroPos p := by
  have key : ∀ n : ℕ, ∀ p : Position, sumSq p = n → (g p = 0 ↔ ZeroPos p) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hp
      subst hp
      obtain ⟨e, he01, he12⟩ := exists_sort_perm p
      have hpe : p ∘ e = ![p (e 0), p (e 1), p (e 2)] := by
        ext x
        fin_cases x <;> rfl
      constructor
      · intro hgp
        by_contra hnz
        have hnz' : ¬ ZeroPos ![p (e 0), p (e 1), p (e 2)] := by
          rw [← hpe, zeroPos_comp]
          exact hnz
        obtain ⟨q', hmq', hzq'⟩ := exists_zero_move_sorted he01 he12 hnz'
        let q := q' ∘ e.symm
        have hmq : IsMove p q := by
          have h := isMove_comp e.symm hmq'
          have h1 : ![p (e 0), p (e 1), p (e 2)] ∘ e.symm = p := by
            rw [← hpe]
            ext x
            simp
          rwa [h1] at h
        have hzq : ZeroPos q := (zeroPos_comp e.symm).mpr hzq'
        have hgq0 : g q = 0 := (ih (sumSq q) (sumSq_lt_of_isMove hmq) q rfl).mpr hzq
        exact (hg p).1 q hmq (by rw [hgq0, hgp])
      · intro hzp
        have hzp' : ZeroPos ![p (e 0), p (e 1), p (e 2)] := by
          rw [← hpe, zeroPos_comp]
          exact hzp
        have hle : g p ≤ 0 := (hg p).2 fun q hmq => by
          have hmq' : IsMove ![p (e 0), p (e 1), p (e 2)] (q ∘ e) := by
            rw [← hpe]
            exact isMove_comp e hmq
          have hnz' : ¬ ZeroPos (q ∘ e) := no_zero_move_sorted he01 he12 hzp' hmq'
          have hnz : ¬ ZeroPos q := by rwa [zeroPos_comp] at hnz'
          intro hgq
          exact hnz ((ih (sumSq q) (sumSq_lt_of_isMove hmq) q rfl).mp hgq)
        omega
  exact key (sumSq p) p rfl

end OMA.R_oeis_a271620_R1_H1_Proof

theorem OMA.solution : OMA.R_oeis_a271620_R1.H1 := by
  intro g hg k j
  rw [OMA.R_oeis_a271620_R1_H1_Proof.grundy_zero_iff hg,
    OMA.R_oeis_a271620_R1_H1_Proof.zeroPos_iff]
  refine Or.inl ⟨rfl, ?_⟩
  change OMA.R_oeis_a271620_R1_H1_Proof.evenV2
    (OMA.R_oeis_a271620_R1_H1_Proof.absDiff 0 (2 ^ (2 * k) * (2 * j + 1)))
  rw [OMA.R_oeis_a271620_R1_H1_Proof.absDiff_of_le (Nat.zero_le _), Nat.sub_zero]
  exact OMA.R_oeis_a271620_R1_H1_Proof.evenV2_pow_two_mul k j
