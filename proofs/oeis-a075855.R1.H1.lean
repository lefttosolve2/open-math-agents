import OMAReductions.R_oeis_a075855_R1
import Mathlib

/-!
# Longest diagonal path on an odd-order chessboard (OEIS A075855)

We prove `OMA.R_oeis_a075855_R1.H1`: for every `k : ℕ`, the greatest length of a simple diagonal
path of black squares on a `(2k + 1) × (2k + 1)` chessboard is `2 * k ^ 2 + 1`.

1. Upper bound: every diagonal step flips the parity of the first coordinate, so at least `m / 2`
   vertices of any simple path of length `m` lie in the `k ^ 2`-element set of odd-odd black
   squares. Hence `m / 2 ≤ k ^ 2`, which forces `m ≤ 2 * k ^ 2 + 1`.
2. Construction: for `k = 0`, the 1-vertex path `(0, 0)` attains length `1`. For `k ≥ 1`, we
   traverse all `k ^ 2` odd-odd squares in a boustrophedon snake at odd indices `2t + 1`, connected
   at even indices `2t` by distinct even-even squares (interior squares `(2r, 2q)` along rows,
   edge squares `(2r, 0)` / `(2r, 2k)` at row turns, starting at `(0, 0)` and ending at
   `(2k, 0)` or `(2k, 2k)`).
-/

open OMA.S_oeis_a075855

namespace A075855H1Proof

private def oddSq (k t : ℕ) : Square :=
  let r := t / k
  let c := if r % 2 = 0 then t % k else k - 1 - t % k
  (2 * r + 1, 2 * c + 1)

private def evenSq (k t : ℕ) : Square :=
  if t = 0 then (0, 0)
  else if t = k ^ 2 then if k % 2 = 0 then (2 * k, 0) else (2 * k, 2 * k)
  else if t % k = 0 then
    if (t / k) % 2 = 1 then (2 * (t / k), 2 * k) else (2 * (t / k), 0)
  else
    if (t / k) % 2 = 0 then (2 * (t / k), 2 * (t % k)) else (2 * (t / k), 2 * (k - t % k))

private def snakePath (k i : ℕ) : Square :=
  if i % 2 = 0 then evenSq k (i / 2) else oddSq k (i / 2)

private lemma oddSq_black {k t : ℕ} (hk : 1 ≤ k) (ht : t < k ^ 2) :
    Black (2 * k + 1) (2 * k + 1) (oddSq k t) := by
  have hr : t / k < k := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    simpa [pow_two] using ht
  have hmod : t % k < k := Nat.mod_lt t (by omega)
  unfold oddSq Black
  dsimp only
  split_ifs <;> omega

private lemma evenSq_black {k t : ℕ} (hk : 1 ≤ k) (ht : t ≤ k ^ 2) :
    Black (2 * k + 1) (2 * k + 1) (evenSq k t) := by
  unfold evenSq Black
  split_ifs with h0 hk2 hmod hr1 hr0
  · omega
  · omega
  · omega
  · have hr : t / k < k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have : t < k ^ 2 := by omega
      simpa [pow_two] using this
    omega
  · have hr : t / k < k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have : t < k ^ 2 := by omega
      simpa [pow_two] using this
    omega
  · have hr : t / k < k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have : t < k ^ 2 := by omega
      simpa [pow_two] using this
    have hq : t % k < k := Nat.mod_lt t (by omega)
    omega
  · have hr : t / k < k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have : t < k ^ 2 := by omega
      simpa [pow_two] using this
    have hq : t % k < k := Nat.mod_lt t (by omega)
    omega

private lemma evenSq_fst_even (k t : ℕ) : (evenSq k t).1 % 2 = 0 := by
  unfold evenSq
  split_ifs <;> omega

private lemma oddSq_fst_odd (k t : ℕ) : (oddSq k t).1 % 2 = 1 := by
  unfold oddSq
  dsimp only
  omega

private lemma oddSq_inj {k t₁ t₂ : ℕ} (hk : 1 ≤ k) (_h1 : t₁ < k ^ 2) (_h2 : t₂ < k ^ 2)
    (heq : oddSq k t₁ = oddSq k t₂) : t₁ = t₂ := by
  have hm1 : t₁ % k < k := Nat.mod_lt t₁ (by omega)
  have hm2 : t₂ % k < k := Nat.mod_lt t₂ (by omega)
  have hdiv1 := Nat.div_add_mod t₁ k
  have hdiv2 := Nat.div_add_mod t₂ k
  unfold oddSq at heq
  dsimp only at heq
  have hfst : 2 * (t₁ / k) + 1 = 2 * (t₂ / k) + 1 := congrArg Prod.fst heq
  have hr : t₁ / k = t₂ / k := by omega
  have hsnd := congrArg Prod.snd heq
  rw [hr] at hsnd
  split_ifs at hsnd
  · have hmod : t₁ % k = t₂ % k := by omega
    nlinarith
  · have hmod : t₁ % k = t₂ % k := by omega
    nlinarith

private lemma evenSq_snd_edge {k t : ℕ} (hk : 1 ≤ k) (_ht : t ≤ k ^ 2) :
    (evenSq k t).2 = 0 ∨ (evenSq k t).2 = 2 * k ↔ t = 0 ∨ t = k ^ 2 ∨ t % k = 0 := by
  have hmod : t % k < k := Nat.mod_lt t (by omega)
  unfold evenSq
  split_ifs <;> dsimp only <;> omega

private lemma evenSq_fst_of_edge {k t : ℕ} (hk : 1 ≤ k) (_ht : t ≤ k ^ 2)
    (he : t = 0 ∨ t = k ^ 2 ∨ t % k = 0) : (evenSq k t).1 = 2 * (t / k) := by
  unfold evenSq
  split_ifs with h0 hk2 hmod hr1
  · simp [h0]
  · rw [hk2, pow_two, Nat.mul_div_right k (by omega)]
  · rw [hk2, pow_two, Nat.mul_div_right k (by omega)]
  · rfl
  · rfl
  · exfalso; rcases he with rfl | rfl | h <;> contradiction
  · exfalso; rcases he with rfl | rfl | h <;> contradiction

private lemma evenSq_inj {k t₁ t₂ : ℕ} (hk : 1 ≤ k) (h1 : t₁ ≤ k ^ 2) (h2 : t₂ ≤ k ^ 2)
    (heq : evenSq k t₁ = evenSq k t₂) : t₁ = t₂ := by
  by_cases he1 : t₁ = 0 ∨ t₁ = k ^ 2 ∨ t₁ % k = 0
  · have hsnd1 : (evenSq k t₁).2 = 0 ∨ (evenSq k t₁).2 = 2 * k :=
      (evenSq_snd_edge hk h1).2 he1
    rw [heq] at hsnd1
    have he2 : t₂ = 0 ∨ t₂ = k ^ 2 ∨ t₂ % k = 0 :=
      (evenSq_snd_edge hk h2).1 hsnd1
    have hf1 := evenSq_fst_of_edge hk h1 he1
    have hf2 := evenSq_fst_of_edge hk h2 he2
    have hdiv_eq : t₁ / k = t₂ / k := by
      have : (evenSq k t₁).1 = (evenSq k t₂).1 := congrArg Prod.fst heq
      omega
    have hm1 : t₁ % k = 0 := by
      rcases he1 with rfl | rfl | h
      · exact Nat.zero_mod k
      · rw [pow_two]; exact Nat.mul_mod_right k k
      · exact h
    have hm2 : t₂ % k = 0 := by
      rcases he2 with rfl | rfl | h
      · exact Nat.zero_mod k
      · rw [pow_two]; exact Nat.mul_mod_right k k
      · exact h
    have hd1 := Nat.div_add_mod t₁ k
    have hd2 := Nat.div_add_mod t₂ k
    nlinarith
  · have hnot2 : ¬ (t₂ = 0 ∨ t₂ = k ^ 2 ∨ t₂ % k = 0) := by
      intro he2
      have hsnd2 := (evenSq_snd_edge hk h2).2 he2
      rw [← heq] at hsnd2
      exact he1 ((evenSq_snd_edge hk h1).1 hsnd2)
    have hne1_0 : t₁ ≠ 0 := fun h => he1 (Or.inl h)
    have hne1_k : t₁ ≠ k ^ 2 := fun h => he1 (Or.inr (Or.inl h))
    have hne1_m : t₁ % k ≠ 0 := fun h => he1 (Or.inr (Or.inr h))
    have hne2_0 : t₂ ≠ 0 := fun h => hnot2 (Or.inl h)
    have hne2_k : t₂ ≠ k ^ 2 := fun h => hnot2 (Or.inr (Or.inl h))
    have hne2_m : t₂ % k ≠ 0 := fun h => hnot2 (Or.inr (Or.inr h))
    have hm1 : t₁ % k < k := Nat.mod_lt t₁ (by omega)
    have hm2 : t₂ % k < k := Nat.mod_lt t₂ (by omega)
    have hd1 := Nat.div_add_mod t₁ k
    have hd2 := Nat.div_add_mod t₂ k
    unfold evenSq at heq
    simp only [hne1_0, hne1_k, hne1_m, hne2_0, hne2_k, hne2_m, ↓reduceIte] at heq
    have hfst : 2 * (t₁ / k) = 2 * (t₂ / k) := by
      have := congrArg Prod.fst heq
      split_ifs at this <;> exact this
    have hr : t₁ / k = t₂ / k := by omega
    have hsnd := congrArg Prod.snd heq
    rw [hr] at hsnd
    split_ifs at hsnd
    · have hmod : t₁ % k = t₂ % k := by omega
      nlinarith
    · have hmod : t₁ % k = t₂ % k := by omega
      nlinarith

private lemma adj_even_odd {k t : ℕ} (hk : 1 ≤ k) (ht : t < k ^ 2) :
    Adjacent (evenSq k t) (oddSq k t) := by
  have hmod : t % k < k := Nat.mod_lt t (by omega)
  by_cases h0 : t = 0
  · subst h0
    simp [evenSq, oddSq, Adjacent, Step]
  · unfold evenSq oddSq Adjacent Step
    dsimp only
    split_ifs <;> dsimp only <;> omega

private lemma adj_odd_even {k t : ℕ} (hk : 1 ≤ k) (ht : t < k ^ 2) :
    Adjacent (oddSq k t) (evenSq k (t + 1)) := by
  have hmod : t % k < k := Nat.mod_lt t (by omega)
  by_cases hlast : t + 1 = k ^ 2
  · have ht_eq : t = k * (k - 1) + (k - 1) := by
      have hk2 : k * (k - 1) + (k - 1) + 1 = k ^ 2 := by
        cases k with
        | zero => omega
        | succ k' =>
          simp only [Nat.add_sub_cancel]
          ring
      omega
    have hdiv_last : t / k = k - 1 := by
      rw [ht_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hmod_last : t % k = k - 1 := by
      rw [ht_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    unfold oddSq evenSq Adjacent Step
    dsimp only
    rw [hdiv_last, hmod_last, hlast]
    have hne0 : k ^ 2 ≠ 0 := by positivity
    simp only [hne0, ↓reduceIte]
    split_ifs <;> omega
  · by_cases hwrap : t % k + 1 = k
    · have hmod_t : t % k = k - 1 := by omega
      have h1 : t + 1 = k * (t / k + 1) := by
        have hd := Nat.div_add_mod t k
        rw [Nat.mul_add, mul_one]
        omega
      have hdiv_succ : (t + 1) / k = t / k + 1 := by
        rw [h1, Nat.mul_div_right _ (by omega)]
      have hmod_succ : (t + 1) % k = 0 := by
        rw [h1, Nat.mul_mod_right]
      unfold oddSq evenSq Adjacent Step
      dsimp only
      have hne0 : t + 1 ≠ 0 := by omega
      simp only [hne0, hlast, hmod_succ, hdiv_succ, hmod_t, ↓reduceIte]
      split_ifs <;> omega
    · have hlt : t % k + 1 < k := by omega
      have h1 : t + 1 = k * (t / k) + (t % k + 1) := by
        have hd := Nat.div_add_mod t k
        omega
      have hdiv_same : (t + 1) / k = t / k := by
        rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, add_zero]
      have hmod_succ : (t + 1) % k = t % k + 1 := by
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hmod_ne0 : (t + 1) % k ≠ 0 := by omega
      unfold oddSq evenSq Adjacent Step
      have hne0 : t + 1 ≠ 0 := by omega
      rw [if_neg hne0, if_neg hlast, if_neg hmod_ne0]
      dsimp only
      rw [hdiv_same, hmod_succ]
      split_ifs <;> dsimp only <;> omega

private lemma mem_odd (k : ℕ) : 2 * k ^ 2 + 1 ∈ lengths (2 * k + 1) (2 * k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun _ => (0, 0), ?_, ?_, ?_⟩
    · intro i hi
      unfold Black
      dsimp only
      omega
    · intro i hi j hj _
      omega
    · intro i hi
      omega
  · refine ⟨snakePath k, ?_, ?_, ?_⟩
    · intro i hi
      unfold snakePath
      split_ifs
      · exact evenSq_black hk (by omega)
      · exact oddSq_black hk (by omega)
    · intro i hi j hj heq
      unfold snakePath at heq
      split_ifs at heq with hi2 hj2 hj2
      · have hdiv := evenSq_inj hk (by omega) (by omega) heq
        omega
      · exfalso
        have h1 := evenSq_fst_even k (i / 2)
        have h2 := oddSq_fst_odd k (j / 2)
        have hf := congrArg Prod.fst heq
        omega
      · exfalso
        have h1 := oddSq_fst_odd k (i / 2)
        have h2 := evenSq_fst_even k (j / 2)
        have hf := congrArg Prod.fst heq
        omega
      · have hdiv := oddSq_inj hk (by omega) (by omega) heq
        omega
    · intro i hi
      unfold snakePath
      by_cases hi2 : i % 2 = 0
      · have hi1 : (i + 1) % 2 ≠ 0 := by omega
        have hdiv : (i + 1) / 2 = i / 2 := by omega
        simp only [hi2, hi1, hdiv, ↓reduceIte]
        exact adj_even_odd hk (by omega)
      · have hi1 : (i + 1) % 2 = 0 := by omega
        have hdiv : (i + 1) / 2 = i / 2 + 1 := by omega
        simp only [hi2, hi1, hdiv, ↓reduceIte]
        exact adj_odd_even hk (by omega)

private lemma path_parity_alt {p : ℕ → Square} {m : ℕ}
    (hadj : ∀ i, i + 1 < m → Adjacent (p i) (p (i + 1))) :
    ∀ i < m, (p i).1 % 2 = ((p 0).1 + i) % 2 := by
  intro i
  induction i with
  | zero =>
    intro _
    simp
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hstep := (hadj i hi).1
    unfold Step at hstep
    omega

private lemma upper_odd (k : ℕ) :
    ∀ m ∈ lengths (2 * k + 1) (2 * k + 1), m ≤ 2 * k ^ 2 + 1 := by
  rintro m ⟨p, hblk, hinj, hadj⟩
  by_contra hgt
  have hm : 2 * k ^ 2 + 2 ≤ m := by omega
  let oddSet : Finset (ℕ × ℕ) := (Finset.range k) ×ˢ (Finset.range k)
  have hcard_odd : oddSet.card = k ^ 2 := by
    simp [oddSet, pow_two]
  have hstep_par := path_parity_alt hadj
  let offset : ℕ := if (p 0).1 % 2 = 1 then 0 else 1
  let f : ℕ → ℕ × ℕ := fun t => ((p (2 * t + offset)).1 / 2, (p (2 * t + offset)).2 / 2)
  have hmaps : ∀ t ∈ Finset.range (k ^ 2 + 1), f t ∈ oddSet := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hidx : 2 * t + offset < m := by dsimp [offset]; split_ifs <;> omega
    have hb := hblk (2 * t + offset) hidx
    unfold Black at hb
    have hpar := hstep_par (2 * t + offset) hidx
    have h1 : (p (2 * t + offset)).1 % 2 = 1 := by dsimp [offset] at hpar ⊢; split_ifs at hpar ⊢ <;> omega
    have h2 : (p (2 * t + offset)).2 % 2 = 1 := by omega
    simp only [oddSet, Finset.mem_product, Finset.mem_range, f]
    omega
  have hfinj : Set.InjOn f (Finset.range (k ^ 2 + 1)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    have hi1 : 2 * t₁ + offset < m := by dsimp [offset]; split_ifs <;> omega
    have hi2 : 2 * t₂ + offset < m := by dsimp [offset]; split_ifs <;> omega
    have hb1 := hblk (2 * t₁ + offset) hi1
    have hb2 := hblk (2 * t₂ + offset) hi2
    unfold Black at hb1 hb2
    have hp1 := hstep_par (2 * t₁ + offset) hi1
    have hp2 := hstep_par (2 * t₂ + offset) hi2
    have ho1 : (p (2 * t₁ + offset)).1 % 2 = 1 := by dsimp [offset] at hp1 ⊢; split_ifs at hp1 ⊢ <;> omega
    have ho2 : (p (2 * t₂ + offset)).1 % 2 = 1 := by dsimp [offset] at hp2 ⊢; split_ifs at hp2 ⊢ <;> omega
    have hpeq : p (2 * t₁ + offset) = p (2 * t₂ + offset) := by
      have hf1 : (p (2 * t₁ + offset)).1 / 2 = (p (2 * t₂ + offset)).1 / 2 := congrArg Prod.fst heq
      have hf2 : (p (2 * t₁ + offset)).2 / 2 = (p (2 * t₂ + offset)).2 / 2 := congrArg Prod.snd heq
      exact Prod.ext (by omega) (by omega)
    have hidx_eq := hinj (2 * t₁ + offset) hi1 (2 * t₂ + offset) hi2 hpeq
    omega
  have hle := Finset.card_le_card_of_injOn f hmaps hfinj
  rw [Finset.card_range, hcard_odd] at hle
  omega

end A075855H1Proof

theorem OMA.solution : OMA.R_oeis_a075855_R1.H1 := by
  intro k
  exact ⟨A075855H1Proof.mem_odd k, A075855H1Proof.upper_odd k⟩
