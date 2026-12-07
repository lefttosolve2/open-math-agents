import OMAStatements.S_oeis_a326663
import Mathlib

namespace OMA.A326663
open OMA.S_oeis_a326663

private lemma mex_eq {s : Finset ℕ} {m : ℕ} (hm : 0 < m) (hns : m ∉ s)
    (hall : ∀ k, 0 < k → k < m → k ∈ s) : leastNew s = m :=
  le_antisymm (Nat.sInf_le ⟨hm, hns⟩) <|
    le_csInf ⟨m, hm, hns⟩ fun k ⟨hk, hks⟩ => by_contra fun hlt => hks (hall k hk (by omega))

private def dl : ℕ → ℕ
  | n => if n = 0 then 0 else if n % 3 ≠ 0 then 2 else 3 - dl (n / 3)
decreasing_by omega

private lemma dl_range (n : ℕ) (hn : 1 ≤ n) : dl n = 1 ∨ dl n = 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [dl, if_neg (by omega)]
    split_ifs with h
    · exact Or.inr rfl
    · have := ih (n / 3) (by omega) (by omega); omega

private def Cc (n : ℕ) : ℕ := 7 * n - dl n

private def Af (m : ℕ) : ℕ :=
  if m % 3 = 1 then 7 * ((m + 2) / 3) - 6
  else if m % 3 = 2 then 7 * ((m + 2) / 3) - 4
  else 7 * (m / 3) - 3 + dl (m / 3)

private abbrev Good (U : Finset ℕ) (M n : ℕ) : Prop :=
  ∀ k, k ∈ U ↔ (1 ≤ k ∧ k ≤ M) ∨ ∃ i, 1 ≤ i ∧ i ≤ n ∧ k = Cc i

private abbrev Inv (n M : ℕ) : Prop :=
  ∃ (α β : ℕ → ℕ) (U : Finset ℕ), state n = (α, β, Cc n, U) ∧ Good U M n ∧
    ∀ m, 1 ≤ m → m ≤ 2 * n → α m = Af m

private lemma gen_step {n M M' w x y z : ℕ} (hinv : Inv n M)
    (hord : M < w ∧ w < x ∧ x < y ∧ y < z ∧ z ≤ M')
    (hnew : ∀ U, Good U M n → w ∉ U ∧ x ∉ U ∧ y ∉ U ∧ z ∉ U ∧
      ∀ k, M < k → k ≤ M' → k = w ∨ k = x ∨ k = y ∨ k = z ∨ k ∈ U)
    (hAw : Af (2 * n + 1) = w) (hAy : Af (2 * n + 2) = y) (hD : Cc (n + 1) = Af (n + 1) + z) :
    Inv (n + 1) M' := by
  obtain ⟨α0, β0, U, hst, hU, hα⟩ := hinv
  obtain ⟨hwU, hxU, hyU, hzU, hfill⟩ := hnew U hU
  have hall : ∀ k, 0 < k → k ≤ M' → k = w ∨ k = x ∨ k = y ∨ k = z ∨ k ∈ U := fun k hk1 hk2 =>
    if h : k ≤ M then Or.inr (Or.inr (Or.inr (Or.inr ((hU k).mpr (Or.inl ⟨hk1, h⟩)))))
    else hfill k (by omega) hk2
  have m1 : leastNew U = w := mex_eq (by omega) hwU fun k hk1 hk2 => by
    rcases hall k hk1 (by omega) with rfl | rfl | rfl | rfl | h <;> first | omega | exact h
  have m2 : leastNew (insert w U) = x := mex_eq (by omega) (by simp [hxU]; omega) fun k hk1 hk2 => by
    simp only [Finset.mem_insert]
    rcases hall k hk1 (by omega) with rfl | rfl | rfl | rfl | h <;> first | omega | exact Or.inl rfl | exact Or.inr h
  have m3 : leastNew (insert x (insert w U)) = y := mex_eq (by omega) (by simp [hyU]; omega) fun k hk1 hk2 => by
    simp only [Finset.mem_insert]
    rcases hall k hk1 (by omega) with rfl | rfl | rfl | rfl | h <;> first | omega | tauto
  have m4 : leastNew (insert y (insert x (insert w U))) = z := mex_eq (by omega) (by simp [hzU]; omega) fun k hk1 hk2 => by
    simp only [Finset.mem_insert]
    rcases hall k hk1 (by omega) with rfl | rfl | rfl | rfl | h <;> first | omega | tauto
  have hα' : ∀ m, 1 ≤ m → m ≤ 2 * (n + 1) →
      Function.update (Function.update α0 (2 * n + 1) w) (2 * n + 2) y m = Af m := fun m hm1 hm2 => by
    by_cases h2 : m = 2 * n + 2
    · rw [h2, Function.update_self, hAy]
    · rw [Function.update_of_ne h2]
      by_cases h1 : m = 2 * n + 1
      · rw [h1, Function.update_self, hAw]
      · rw [Function.update_of_ne h1]; exact hα m hm1 (by omega)
  refine ⟨Function.update (Function.update α0 (2 * n + 1) w) (2 * n + 2) y,
    Function.update (Function.update β0 (2 * n + 1) x) (2 * n + 2) z,
    insert (Cc (n + 1)) (insert z (insert y (insert x (insert w U)))), ?_, ?_, hα'⟩
  · rw [state, hst]; simp only [m1, m2, m3, m4]; rw [hα' (n + 1) (by omega) (by omega), Function.update_self, ← hD]
  · intro k
    simp only [Finset.mem_insert, hU]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨i, hi1, hi, rfl⟩)
      · exact Or.inr ⟨n + 1, by omega, le_rfl, rfl⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨i, hi1, by omega, rfl⟩
    · rintro (⟨hk1, hk2⟩ | ⟨i, hi1, hi, rfl⟩)
      · rcases hall k hk1 hk2 with rfl | rfl | rfl | rfl | h
        · tauto
        · tauto
        · tauto
        · tauto
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((hU k).mp h)))))
      · by_cases he : i = n + 1
        · exact Or.inl (by rw [he])
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi1, by omega, rfl⟩)))))

private lemma not_mem_mod {U : Finset ℕ} {M n k : ℕ} (hU : Good U M n) (hk : M < k)
    (hm : k % 7 ≠ 5 ∧ k % 7 ≠ 6) : k ∉ U := by
  rw [hU]; rintro (h | ⟨i, hi1, -, rfl⟩)
  · omega
  · have := dl_range i hi1; unfold Cc at *; omega

private lemma not_mem_other {U : Finset ℕ} {M n t k : ℕ} (hU : Good U M n) (hk : M < k)
    (h1 : 7 * t - 7 < k) (h2 : k ≤ 7 * t) (hne : k ≠ Cc t) : k ∉ U := by
  rw [hU]; rintro (h | ⟨i, hi1, -, rfl⟩)
  · omega
  · have := dl_range i hi1; unfold Cc at *; exact hne (by rw [show i = t by omega])

private lemma inv (J : ℕ) : Inv (3 * J) (14 * J) ∧ Inv (3 * J + 1) (14 * J + 4) ∧ Inv (3 * J + 2) (14 * J + 9) := by
  have s1 : ∀ J, Inv (3 * J) (14 * J) → Inv (3 * J + 1) (14 * J + 4) := fun J h =>
    gen_step (w := 14 * J + 1) (x := 14 * J + 2) (y := 14 * J + 3) (z := 14 * J + 4) h (by omega)
      (fun U hU => ⟨not_mem_mod hU (by omega) (by omega), not_mem_mod hU (by omega) (by omega),
        not_mem_mod hU (by omega) (by omega), not_mem_mod hU (by omega) (by omega), fun _ _ _ => by omega⟩)
      (by unfold Af; rw [if_pos (by omega)]; omega)
      (by unfold Af; rw [if_neg (by omega), if_pos (by omega)]; omega)
      (by unfold Cc Af; rw [dl, if_neg (by omega), if_pos (by omega), if_pos (by omega)]; omega)
  have s2 : ∀ J, Inv (3 * J + 1) (14 * J + 4) → Inv (3 * J + 2) (14 * J + 9) := fun J h => by
    have hd := dl_range (2 * J + 1) (by omega)
    have hC : Cc (2 * J + 1) = 7 * (2 * J + 1) - dl (2 * J + 1) := rfl
    refine gen_step (w := 14 * J + 4 + dl (2 * J + 1)) (x := 14 * J + 7) (y := 14 * J + 8) (z := 14 * J + 9) h (by omega)
      (fun U hU => ⟨not_mem_other (t := 2 * J + 1) hU (by omega) (by omega) (by omega) (by omega),
        not_mem_mod hU (by omega) (by omega), not_mem_mod hU (by omega) (by omega), not_mem_mod hU (by omega) (by omega),
        fun k h1 h2 => if hk : k = Cc (2 * J + 1) then Or.inr (Or.inr (Or.inr (Or.inr ((hU k).mpr (Or.inr ⟨2 * J + 1, by omega, by omega, hk⟩)))))
          else by omega⟩)
      (by unfold Af; rw [if_neg (by omega), if_neg (by omega), show (2 * (3 * J + 1) + 1) / 3 = 2 * J + 1 by omega]; omega)
      (by unfold Af; rw [if_pos (by omega)]; omega)
      (by unfold Cc Af; rw [show 3 * J + 1 + 1 = 3 * J + 2 by omega, dl, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]; omega)
  have s3 : ∀ J, Inv (3 * J + 2) (14 * J + 9) → Inv (3 * (J + 1)) (14 * (J + 1)) := fun J h => by
    have hd := dl_range (2 * J + 2) (by omega)
    have hd' := dl_range (J + 1) (by omega)
    have hC : Cc (2 * J + 2) = 7 * (2 * J + 2) - dl (2 * J + 2) := rfl
    rw [show 3 * (J + 1) = 3 * J + 2 + 1 by omega, show 14 * (J + 1) = 14 * J + 14 by omega]
    refine gen_step (w := 14 * J + 10) (x := 14 * J + 11) (y := 14 * J + 11 + dl (2 * J + 2)) (z := 14 * J + 14) h (by omega)
      (fun U hU => ⟨not_mem_mod hU (by omega) (by omega), not_mem_mod hU (by omega) (by omega),
        not_mem_other (t := 2 * J + 2) hU (by omega) (by omega) (by omega) (by omega), not_mem_mod hU (by omega) (by omega),
        fun k h1 h2 => if hk : k = Cc (2 * J + 2) then Or.inr (Or.inr (Or.inr (Or.inr ((hU k).mpr (Or.inr ⟨2 * J + 2, by omega, by omega, hk⟩)))))
          else by omega⟩)
      (by unfold Af; rw [if_neg (by omega), if_pos (by omega)]; omega)
      (by unfold Af; rw [if_neg (by omega), if_neg (by omega), show (2 * (3 * J + 2) + 2) / 3 = 2 * J + 2 by omega]; omega)
      (by unfold Cc Af; rw [show 3 * J + 2 + 1 = 3 * J + 3 by omega, dl, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            show (3 * J + 3) / 3 = J + 1 by omega]; omega)
  induction J with
  | zero =>
    have h0 : Inv 0 0 := ⟨fun _ => 0, fun _ => 0, ∅, by simp [Cc, dl, state], fun k => by simp; rintro (h | ⟨i, h1, h2, -⟩) <;> omega, fun _ _ _ => by omega⟩
    exact ⟨h0, s1 0 h0, s2 0 (s1 0 h0)⟩
  | succ J ih =>
    have h3 := s3 J ih.2.2
    exact ⟨h3, s1 (J + 1) h3, s2 (J + 1) (s1 (J + 1) h3)⟩

theorem main' (n : ℕ) (hn : 1 ≤ n) : c n + 1 = 7 * n ∨ c n + 2 = 7 * n := by
  have hc : c n = Cc n := by
    obtain ⟨⟨_, _, _, h0, -⟩, ⟨_, _, _, h1, -⟩, ⟨_, _, _, h2, -⟩⟩ := inv (n / 3)
    unfold c
    rcases (by omega : n = 3 * (n / 3) ∨ n = 3 * (n / 3) + 1 ∨ n = 3 * (n / 3) + 2) with h | h | h <;> rw [h]
    · rw [h0]
    · rw [h1]
    · rw [h2]
  have := dl_range n hn; rw [hc]; unfold Cc; omega

end OMA.A326663

theorem OMA.solution : type_of% @OMA.S_oeis_a326663.main := OMA.A326663.main'
