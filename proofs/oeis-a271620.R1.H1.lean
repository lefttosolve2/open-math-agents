-- Credit: @longvvy
import OMAReductions.R_oeis_a271620_R1

open OMA.S_oeis_a271620
open scoped BigOperators

namespace OMA.Proof_oeis_a271620_R1_H1

private def isEvenVal : ℕ → Bool
  | 0 => true
  | n + 1 =>
    if (n + 1) % 2 = 1 then true
    else if (n + 1) % 4 = 2 then false
    else isEvenVal ((n + 1) / 4)

private lemma isEvenVal_two_mul (k : ℕ) (hk : 0 < k) : isEvenVal (2 * k) = !isEvenVal k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h2k : 2 * k = (2 * k - 1) + 1 := by omega
    have hk1 : k = (k - 1) + 1 := by omega
    by_cases hmod2 : k % 2 = 1
    · rw [h2k, isEvenVal]
      have h1 : ¬ ((2 * k - 1 + 1) % 2 = 1) := by omega
      have h2 : (2 * k - 1 + 1) % 4 = 2 := by omega
      simp only [h1, ↓reduceIte, h2]
      rw [hk1, isEvenVal]
      have h3 : (k - 1 + 1) % 2 = 1 := by omega
      simp [h3]
    · by_cases hmod4 : k % 4 = 2
      · rw [h2k, isEvenVal]
        have h1 : ¬ ((2 * k - 1 + 1) % 2 = 1) := by omega
        have h2 : ¬ ((2 * k - 1 + 1) % 4 = 2) := by omega
        simp only [h1, ↓reduceIte, h2]
        have hdiv : (2 * k - 1 + 1) / 4 = ((2 * k / 4) - 1) + 1 := by omega
        rw [hdiv, isEvenVal]
        have hodd : ((2 * k / 4 - 1) + 1) % 2 = 1 := by omega
        simp only [hodd, ↓reduceIte]
        rw [hk1, isEvenVal]
        have hk2 : ¬ ((k - 1 + 1) % 2 = 1) := by omega
        have hk4 : (k - 1 + 1) % 4 = 2 := by omega
        simp [hk2, hk4]
      · have hmod4_0 : k % 4 = 0 := by omega
        have hm_pos : 0 < k / 4 := by omega
        have hm_lt : k / 4 < k := by omega
        have hih := ih (k / 4) hm_lt hm_pos
        rw [h2k, isEvenVal]
        have h1 : ¬ ((2 * k - 1 + 1) % 2 = 1) := by omega
        have h2 : ¬ ((2 * k - 1 + 1) % 4 = 2) := by omega
        simp only [h1, ↓reduceIte, h2]
        rw [show (2 * k - 1 + 1) / 4 = 2 * (k / 4) by omega, hih]
        conv_rhs => rw [hk1, isEvenVal]
        have hk2 : ¬ ((k - 1 + 1) % 2 = 1) := by omega
        have hk4 : ¬ ((k - 1 + 1) % 4 = 2) := by omega
        simp only [hk2, ↓reduceIte, hk4]
        rw [show (k - 1 + 1) / 4 = k / 4 by omega]

private lemma isEvenVal_false_even {n : ℕ} (hn : 0 < n) (hf : isEvenVal n = false) :
    n % 2 = 0 := by
  have h1 : n = (n - 1) + 1 := by omega
  rw [h1] at hf
  unfold isEvenVal at hf
  by_cases hodd : (n - 1 + 1) % 2 = 1
  · simp [hodd] at hf
  · omega

private lemma isEvenVal_pow2_mul_odd (k j : ℕ) :
    isEvenVal (2 ^ (2 * k) * (2 * j + 1)) = true := by
  induction k with
  | zero =>
    rw [show 2 ^ (2 * 0) * (2 * j + 1) = (2 * j) + 1 by simp, isEvenVal]
    have h1 : (2 * j + 1) % 2 = 1 := by omega
    simp [h1]
  | succ k ih =>
    have h4 : 2 ^ (2 * (k + 1)) * (2 * j + 1) = 4 * (2 ^ (2 * k) * (2 * j + 1)) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      have h22 : 2 ^ 2 = 4 := by decide
      rw [h22]
      ac_rfl
    have hpos : 0 < 2 ^ (2 * k) * (2 * j + 1) := by positivity
    have hsucc : 4 * (2 ^ (2 * k) * (2 * j + 1)) =
        (4 * (2 ^ (2 * k) * (2 * j + 1)) - 1) + 1 := by omega
    rw [h4, hsucc, isEvenVal]
    have h1 : ¬ ((4 * (2 ^ (2 * k) * (2 * j + 1)) - 1 + 1) % 2 = 1) := by omega
    have h2 : ¬ ((4 * (2 ^ (2 * k) * (2 * j + 1)) - 1 + 1) % 4 = 2) := by omega
    simp only [h1, ↓reduceIte, h2]
    rw [show (4 * (2 ^ (2 * k) * (2 * j + 1)) - 1 + 1) / 4 = 2 ^ (2 * k) * (2 * j + 1) by omega]
    exact ih

private def absDiff (x y : ℕ) : ℕ := if y ≤ x then x - y else y - x

private lemma absDiff_comm (x y : ℕ) : absDiff x y = absDiff y x := by
  unfold absDiff
  split_ifs <;> omega

private lemma absDiff_eq_of_add {x y : ℕ} (d : ℕ) (h : x = y + d ∨ y = x + d) : absDiff x y = d := by
  unfold absDiff
  split_ifs <;> omega

private lemma absDiff_self (x : ℕ) : absDiff x x = 0 := by
  unfold absDiff
  split_ifs <;> omega

private def hasPair (x y z : ℕ) : Prop :=
  x = y ∧ isEvenVal (absDiff x z) = true

private lemma hasPair_comm {x y z : ℕ} : hasPair x y z ↔ hasPair y x z := by
  constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩

private def IsP (p : Position) : Prop :=
  hasPair (p 0) (p 1) (p 2) ∨ hasPair (p 0) (p 2) (p 1) ∨ hasPair (p 1) (p 2) (p 0)

private def HasTriple (x y z : ℕ) : Prop :=
  hasPair x y z ∨ hasPair x z y ∨ hasPair y z x

private lemma hasTriple_swap12 {x y z : ℕ} : HasTriple x y z ↔ HasTriple y x z := by
  unfold HasTriple
  rw [@hasPair_comm x y z]
  tauto

private lemma hasTriple_swap23 {x y z : ℕ} : HasTriple x y z ↔ HasTriple x z y := by
  unfold HasTriple
  rw [@hasPair_comm y z x]
  tauto

private lemma isP_perm {p : Position} {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    IsP p ↔ hasPair (p i₀) (p i₁) (p i₂) ∨ hasPair (p i₀) (p i₂) (p i₁) ∨
      hasPair (p i₁) (p i₂) (p i₀) := by
  change HasTriple (p 0) (p 1) (p 2) ↔ HasTriple (p i₀) (p i₁) (p i₂)
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;>
    first
    | exact absurd rfl h01
    | exact absurd rfl h02
    | exact absurd rfl h12
    | exact Iff.rfl
    | exact hasTriple_swap23
    | exact hasTriple_swap12
    | exact hasTriple_swap12.trans hasTriple_swap23
    | exact hasTriple_swap23.trans hasTriple_swap12
    | exact hasTriple_swap12.trans (hasTriple_swap23.trans hasTriple_swap12)

private lemma no_move_triple (u v w k : ℕ) (hk : 0 < k) (hbound : v + 2 * k ≤ u)
    (hp : hasPair u v w ∨ hasPair u w v ∨ hasPair v w u) :
    ¬ (hasPair (u - k) (v + k) w ∨ hasPair (u - k) w (v + k) ∨ hasPair (v + k) w (u - k)) := by
  intro hq
  rcases hp with ⟨huv, _⟩ | ⟨huw, hev⟩ | ⟨hvw, hev⟩
  · omega
  · subst huw
    have hev' : isEvenVal (u - v) = true := by
      rwa [absDiff_eq_of_add (u - v) (Or.inl (by omega))] at hev
    have heq : u - k = v + k := by
      rcases hq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have h2k : u - v = 2 * k := by omega
    have hkq : isEvenVal k = true := by
      rcases hq with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · rwa [absDiff_eq_of_add k (Or.inr (by omega))] at h
      · omega
      · omega
    rw [h2k, isEvenVal_two_mul k hk, hkq] at hev'
    contradiction
  · subst hvw
    have hev' : isEvenVal (u - v) = true := by
      rwa [absDiff_eq_of_add (u - v) (Or.inr (by omega))] at hev
    have heq : u - k = v + k := by
      rcases hq with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have h2k : u - v = 2 * k := by omega
    have hkq : isEvenVal k = true := by
      rcases hq with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · rwa [absDiff_eq_of_add k (Or.inl (by omega))] at h
      · omega
      · omega
    rw [h2k, isEvenVal_two_mul k hk, hkq] at hev'
    contradiction

private lemma no_move_P_to_P {p q : Position} (hp : IsP p) (hm : IsMove p q) : ¬ IsP q := by
  obtain ⟨i, j, hij, k, hk, hbound, hqi, hqj, hrest⟩ := hm
  have hex : ∃ l : Fin 3, l ≠ i ∧ l ≠ j := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact absurd rfl hij
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact absurd rfl hij
  obtain ⟨l, hli, hlj⟩ := hex
  have hql : q l = p l := hrest l hli hlj
  rw [isP_perm hij hli.symm hlj.symm] at hp
  rw [isP_perm hij hli.symm hlj.symm, hqi, hqj, hql]
  exact no_move_triple (p i) (p j) (p l) k hk hbound hp

private lemma exists_sorted_perm (p : Position) :
    ∃ i₀ i₁ i₂ : Fin 3, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧ p i₀ ≤ p i₁ ∧ p i₁ ≤ p i₂ := by
  by_cases h01 : p 0 ≤ p 1
  · by_cases h12 : p 1 ≤ p 2
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12⟩
    · by_cases h02 : p 0 ≤ p 2
      · exact ⟨0, 2, 1, by decide, by decide, by decide, h02, by omega⟩
      · exact ⟨2, 0, 1, by decide, by decide, by decide, by omega, h01⟩
  · by_cases h02 : p 0 ≤ p 2
    · exact ⟨1, 0, 2, by decide, by decide, by decide, by omega, h02⟩
    · by_cases h12 : p 1 ≤ p 2
      · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, by omega⟩
      · exact ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega⟩

private lemma exists_move_nonP_to_P {p : Position} (hnp : ¬ IsP p) :
    ∃ q : Position, IsMove p q ∧ IsP q := by
  obtain ⟨i₀, i₁, i₂, h01, h02, h12, hle01, hle12⟩ := exists_sorted_perm p
  rw [isP_perm h01 h02 h12] at hnp
  let a := p i₀
  let b := p i₁
  let c := p i₂
  have mkMove (k : ℕ) (hk : 0 < k) (hcap : a + 2 * k ≤ c)
      (hres : hasPair (a + k) b (c - k) ∨ hasPair (a + k) (c - k) b ∨ hasPair b (c - k) (a + k)) :
      ∃ q : Position, IsMove p q ∧ IsP q := by
    let q : Position := Function.update (Function.update p i₂ (c - k)) i₀ (a + k)
    refine ⟨q, ⟨i₂, i₀, h02.symm, k, hk, hcap, ?_, ?_, ?_⟩, ?_⟩
    · simp [q, Function.update_of_ne h02.symm, c]
    · simp [q, a]
    · intro l hl2 hl0
      simp [q, Function.update_of_ne hl0, Function.update_of_ne hl2]
    · rw [isP_perm h01 h02 h12]
      have hq0 : q i₀ = a + k := by simp [q, a]
      have hq1 : q i₁ = b := by simp [q, Function.update_of_ne h01.symm, Function.update_of_ne h12, b]
      have hq2 : q i₂ = c - k := by simp [q, Function.update_of_ne h02.symm, c]
      rwa [hq0, hq1, hq2]
  by_cases hab : a = b
  · have hac : a < c := by
      by_contra hle
      have heq : a = c := by omega
      apply hnp
      left
      refine ⟨hab, ?_⟩
      rw [absDiff_eq_of_add 0 (Or.inl (by omega)), isEvenVal]
    have hfalse : isEvenVal (c - a) = false := by
      cases hval : isEvenVal (c - a)
      · rfl
      · exfalso
        apply hnp
        left
        refine ⟨hab, ?_⟩
        rwa [absDiff_eq_of_add (c - a) (Or.inr (by omega))]
    have heven := isEvenVal_false_even (by omega : 0 < c - a) hfalse
    let k := (c - a) / 2
    have hk_pos : 0 < k := by dsimp [k]; omega
    have h2k : c - a = 2 * k := by dsimp [k]; omega
    have hk_ev : isEvenVal k = true := by
      rw [h2k, isEvenVal_two_mul k hk_pos] at hfalse
      cases hkv : isEvenVal k <;> simp_all
    refine mkMove k hk_pos (by omega) (Or.inr (Or.inl ⟨by omega, ?_⟩))
    rwa [absDiff_eq_of_add k (Or.inl (by omega))]
  · by_cases hbc : b = c
    · have hfalse : isEvenVal (b - a) = false := by
        cases hval : isEvenVal (b - a)
        · rfl
        · exfalso
          apply hnp
          right; right
          refine ⟨hbc, ?_⟩
          rwa [absDiff_eq_of_add (b - a) (Or.inl (by omega))]
      have heven := isEvenVal_false_even (by omega : 0 < b - a) hfalse
      let k := (b - a) / 2
      have hk_pos : 0 < k := by dsimp [k]; omega
      have h2k : b - a = 2 * k := by dsimp [k]; omega
      have hk_ev : isEvenVal k = true := by
        rw [h2k, isEvenVal_two_mul k hk_pos] at hfalse
        cases hkv : isEvenVal k <;> simp_all
      refine mkMove k hk_pos (by omega) (Or.inr (Or.inl ⟨by omega, ?_⟩))
      rwa [absDiff_eq_of_add k (Or.inr (by omega))]
    · let x := b - a
      let y := c - b
      have hx : 0 < x := by dsimp [x]; omega
      have hy : 0 < y := by dsimp [y]; omega
      by_cases hxy : x = y
      · refine mkMove x hx (by dsimp [x, y] at *; omega) (Or.inl ⟨by dsimp [x]; omega, ?_⟩)
        have heq : c - x = a + x := by dsimp [x, y] at *; omega
        rw [absDiff_eq_of_add 0 (Or.inl (by omega)), isEvenVal]
      · by_cases hlt : x < y
        · by_cases hev : isEvenVal (y - x) = true
          · refine mkMove x hx (by dsimp [x, y] at *; omega) (Or.inl ⟨by dsimp [x]; omega, ?_⟩)
            have hdiff : absDiff (a + x) (c - x) = y - x := by
              unfold absDiff
              split_ifs <;> dsimp [x, y] at * <;> omega
            rwa [hdiff]
          · have hfalse : isEvenVal (y - x) = false := by
              cases hval : isEvenVal (y - x) <;> simp_all
            have heven := isEvenVal_false_even (by omega : 0 < y - x) hfalse
            have hca_even : (c - a) % 2 = 0 := by dsimp [x, y] at *; omega
            let k := (c - a) / 2
            have hk_pos : 0 < k := by dsimp [k]; omega
            have hd_pos : 0 < a + k - b := by dsimp [k, x, y] at *; omega
            have h2d : y - x = 2 * (a + k - b) := by dsimp [k, x, y] at *; omega
            have hd_ev : isEvenVal (a + k - b) = true := by
              rw [h2d, isEvenVal_two_mul _ hd_pos] at hfalse
              cases hdv : isEvenVal (a + k - b) <;> simp_all
            refine mkMove k hk_pos (by dsimp [k]; omega) (Or.inr (Or.inl ⟨by dsimp [k]; omega, ?_⟩))
            have hdiff : absDiff (a + k) b = a + k - b := by
              unfold absDiff
              split_ifs <;> omega
            rwa [hdiff]
        · have hyx : y < x := by omega
          by_cases hev : isEvenVal (x - y) = true
          · refine mkMove y hy (by dsimp [x, y] at *; omega) (Or.inr (Or.inr ⟨by dsimp [y]; omega, ?_⟩))
            have hdiff : absDiff b (a + y) = x - y := by
              unfold absDiff
              split_ifs <;> dsimp [x, y] at * <;> omega
            rwa [hdiff]
          · have hfalse : isEvenVal (x - y) = false := by
              cases hval : isEvenVal (x - y) <;> simp_all
            have heven := isEvenVal_false_even (by omega : 0 < x - y) hfalse
            have hca_even : (c - a) % 2 = 0 := by dsimp [x, y] at *; omega
            let k := (c - a) / 2
            have hk_pos : 0 < k := by dsimp [k]; omega
            have hd_pos : 0 < b - (a + k) := by dsimp [k, x, y] at *; omega
            have h2d : x - y = 2 * (b - (a + k)) := by dsimp [k, x, y] at *; omega
            have hd_ev : isEvenVal (b - (a + k)) = true := by
              rw [h2d, isEvenVal_two_mul _ hd_pos] at hfalse
              cases hdv : isEvenVal (b - (a + k)) <;> simp_all
            refine mkMove k hk_pos (by dsimp [k]; omega) (Or.inr (Or.inl ⟨by dsimp [k]; omega, ?_⟩))
            have hdiff : absDiff (a + k) b = b - (a + k) := by
              unfold absDiff
              split_ifs <;> omega
            rwa [hdiff]

private lemma energy_decreases {p q : Position} (h : IsMove p q) :
    (∑ i, q i ^ 2) < ∑ i, p i ^ 2 := by
  obtain ⟨i, j, hij, k, hk, hbound, hqi, hqj, hrest⟩ := h
  let s := ((Finset.univ : Finset (Fin 3)).erase i).erase j
  have hsum (x : Position) :
      (∑ l, x l ^ 2) = (∑ l ∈ s, x l ^ 2) + x j ^ 2 + x i ^ 2 := by
    have hj : j ∈ (Finset.univ : Finset (Fin 3)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ hj]
  have hsame : (∑ l ∈ s, q l ^ 2) = ∑ l ∈ s, p l ^ 2 := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hrest l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))
      (Finset.ne_of_mem_erase hl)]
  have hpi : p i = q i + k := by omega
  have hkj : p j + k ≤ q i := by omega
  rw [hsum q, hsum p, hsame, hpi, hqj]
  nlinarith [Nat.mul_le_mul_left k hkj, Nat.mul_pos hk hk]

private lemma grundy_zero_iff {g : Position → ℕ} (hg : IsGrundy g) (p : Position) :
    g p = 0 ↔ IsP p := by
  have main : ∀ E : ℕ, ∀ p : Position, (∑ i, p i ^ 2) = E → (g p = 0 ↔ IsP p) := by
    intro E
    induction E using Nat.strong_induction_on with
    | _ E ih =>
      intro p hpE
      constructor
      · intro hgp
        by_contra hnp
        obtain ⟨q, hm, hPq⟩ := exists_move_nonP_to_P hnp
        have hlt : (∑ i, q i ^ 2) < E := hpE ▸ energy_decreases hm
        have hgq : g q = 0 := (ih (∑ i, q i ^ 2) hlt q rfl).mpr hPq
        have hne := (hg p).1 q hm
        omega
      · intro hPp
        have hmem : (0 : ℕ) ∈ {m : ℕ | ∀ q : Position, IsMove p q → g q ≠ m} := by
          intro q hm
          have hnq : ¬ IsP q := no_move_P_to_P hPp hm
          have hlt : (∑ i, q i ^ 2) < E := hpE ▸ energy_decreases hm
          intro hgq0
          exact hnq ((ih (∑ i, q i ^ 2) hlt q rfl).mp hgq0)
        have hle := (hg p).2 hmem
        omega
  exact main (∑ i, p i ^ 2) p rfl

end OMA.Proof_oeis_a271620_R1_H1

theorem OMA.solution : OMA.R_oeis_a271620_R1.H1 := by
  intro g hg k j
  rw [OMA.Proof_oeis_a271620_R1_H1.grundy_zero_iff hg]
  left
  refine ⟨rfl, ?_⟩
  simpa [OMA.Proof_oeis_a271620_R1_H1.absDiff] using
    OMA.Proof_oeis_a271620_R1_H1.isEvenVal_pow2_mul_odd k j
