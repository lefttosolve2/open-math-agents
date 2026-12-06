import OMAStatements.S_oeis_a163875
import Mathlib

namespace OMA.P_oeis_a163875
open OMA.S_oeis_a163875

theorem a_rec (n : ℕ) : a n = if n ≤ 3 then 0 else n - a (a (n - 4)) := by
  unfold a
  conv_lhs => rw [aAux, Nat.strongRecOn, WellFounded.fix_eq]
  split_ifs with h
  · rfl
  · rfl

end OMA.P_oeis_a163875

namespace OMA.P_oeis_a163875
open OMA.S_oeis_a163875

noncomputable def G (m : ℕ) : ℕ := a (4 * m) / 4
noncomputable def e (m : ℕ) : ℕ := a (4 * m + 1) - a (4 * m)

theorem a_small (n : ℕ) (h : n ≤ 3) : a n = 0 := by rw [a_rec]; simp [h]

theorem a_big (n : ℕ) (h : 4 ≤ n) : a n = n - a (a (n - 4)) := by
  rw [a_rec]; simp [show ¬ n ≤ 3 by omega]

theorem struct : ∀ m, (∀ r < 4, a (4 * m + r) = 4 * G m + r * e m) ∧ e m ≤ 1 ∧ G m ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · have h0 : ∀ r < 4, a (4 * 0 + r) = 0 := fun r hr => a_small _ (by omega)
      have hG : G 0 = 0 := by
        show a (4 * 0) / 4 = 0
        rw [show 4 * 0 = 4 * 0 + 0 from rfl, h0 0 (by norm_num)]
      have he : e 0 = 0 := by
        simp only [e]; rw [h0 1 (by norm_num), show 4 * 0 = 4 * 0 + 0 by rfl, h0 0 (by norm_num)]
      refine ⟨fun r hr => ?_, by omega, by omega⟩
      rw [h0 r hr, hG, he]; ring
    · obtain ⟨h1, h2, h3⟩ := ih m (by omega)
      obtain ⟨h1', h2', h3'⟩ := ih (G m) (by omega)
      set P := e m * e (G m) with hP
      have hP1 : P ≤ 1 := by
        rw [hP]; rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with h | h <;> simp [h, h2']
      have hGG : G (G m) ≤ m := le_trans h3' h3
      have key : ∀ r < 4, a (4 * (m + 1) + r) = 4 * (m + 1 - G (G m)) + r * (1 - P) := by
        intro r hr
        rw [a_big _ (by omega), show 4 * (m + 1) + r - 4 = 4 * m + r by omega, h1 r hr]
        have hre : r * e m < 4 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with h | h <;> simp [h] <;> omega
        rw [h1' _ hre]
        have : r * e m * e (G m) = r * P := by rw [hP]; ring
        rw [this]
        have hrP : r * P ≤ r := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hP1 with h | h <;> simp [h]
        have : r * (1 - P) = r - r * P := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hP1 with h | h <;> simp [h]
        rw [this]
        omega
      have hGs : G (m + 1) = m + 1 - G (G m) := by
        rw [show G (m+1) = a (4 * (m+1) + 0) / 4 from rfl, key 0 (by norm_num)]; omega
      have hes : e (m + 1) = 1 - P := by
        rw [show e (m+1) = a (4 * (m+1) + 1) - a (4 * (m+1) + 0) from rfl, key 1 (by norm_num),
          key 0 (by norm_num)]
        omega
      refine ⟨fun r hr => ?_, by omega, by omega⟩
      rw [key r hr, hGs, hes]

theorem s0 (m : ℕ) : a (4 * m) = 4 * G m := by simpa using (struct m).1 0 (by norm_num)
theorem s1 (m : ℕ) : a (4 * m + 1) = 4 * G m + e m := by simpa using (struct m).1 1 (by norm_num)
theorem e_le (m : ℕ) : e m ≤ 1 := (struct m).2.1
theorem G_le (m : ℕ) : G m ≤ m := (struct m).2.2

theorem G_succ (m : ℕ) : G (m + 1) = m + 1 - G (G m) := by
  have := s0 (m + 1)
  rw [a_big _ (by omega), show 4 * (m + 1) - 4 = 4 * m by omega, s0, s0] at this
  have := le_trans (G_le (G m)) (G_le m)
  omega

theorem e_succ (m : ℕ) : e (m + 1) = 1 - e m * e (G m) := by
  have h := s1 (m + 1)
  rw [a_big _ (by omega), show 4 * (m + 1) + 1 - 4 = 4 * m + 1 by omega, s1] at h
  have h2 := e_le m
  have h3 := e_le (G m)
  have hGG := le_trans (G_le (G m)) (G_le m)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with h4 | h4
  · rw [h4, add_zero, s0, G_succ] at h
    rw [h4]; omega
  · rw [h4, s1, G_succ] at h
    rw [h4]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h3 with h5 | h5 <;> rw [h5] at h ⊢ <;> omega

theorem G_zero : G 0 = 0 := by have := s0 0; rw [a_small _ (by norm_num)] at this; omega
theorem e_zero : e 0 = 0 := by
  have := s1 0; rw [a_small _ (by norm_num), G_zero] at this; omega

theorem G_step : ∀ m, G (m + 1) = G m + e (m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [G_succ, e_succ, G_zero, e_zero, G_zero]
    · have h1 := ih m (by omega)
      have hGm := G_le m
      have hGG := G_le (G m)
      rw [G_succ (m + 1), e_succ (m + 1)]
      have hG1 := G_succ m
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (e_le (m + 1)) with h | h
      · rw [h, zero_mul]
        have : G (m + 1) = G m := by omega
        rw [this]; omega
      · rw [h, one_mul]
        have : G (m + 1) = G m + 1 := by omega
        rw [this, ih (G m) (by omega)]
        have h5 := G_le (G m + 1)
        rw [ih (G m) (by omega)] at h5
        have h6 := e_le (G m + 1)
        omega

theorem G_mono : Monotone G := monotone_nat_of_le_succ (fun m => by rw [G_step]; omega)

theorem G_plus2 (m : ℕ) : G m + 1 ≤ G (m + 2) := by
  rw [G_step (m + 1), G_step m, e_succ (m + 1)]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (e_le (m + 1)) with h | h
  · rw [h]; simp
  · rw [h]; omega

theorem G_surj (k : ℕ) : ∃ m, G m = k := by
  induction k with
  | zero => exact ⟨0, G_zero⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (e_le (m + 1)) with h | h
    · refine ⟨m + 2, ?_⟩
      rw [G_step (m + 1), G_step m, h, e_succ (m + 1), h]; omega
    · exact ⟨m + 1, by rw [G_step, h, hm]⟩

theorem a_formula (n : ℕ) : a n = 4 * G (n / 4) + (n % 4) * e (n / 4) := by
  have := (struct (n / 4)).1 (n % 4) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at this
  exact this

end OMA.P_oeis_a163875

open OMA.P_oeis_a163875 OMA.S_oeis_a163875 in
theorem OMA.solution : type_of% @OMA.S_oeis_a163875.main := by
  intro v hv
  classical
  set k := v / 4 with hk
  set r := v % 4 with hr
  have hk1 : 1 ≤ k := by omega
  have hex := G_surj k
  set m₀ := Nat.find hex with hm₀
  have hG0 : G m₀ = k := Nat.find_spec hex
  have hmin : ∀ m < m₀, G m ≠ k := fun m hm => Nat.find_min hex hm
  have hm0pos : m₀ ≠ 0 := by
    intro h; rw [h, G_zero] at hG0; omega
  have he0 : e m₀ = 1 := by
    obtain ⟨p, hp⟩ : ∃ p, m₀ = p + 1 := ⟨m₀ - 1, by omega⟩
    have h1 := G_step p
    have h2 := hmin p (by omega)
    rw [← hp] at h1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (e_le m₀) with h | h
    · rw [h] at h1; omega
    · exact h
  have hlevel : ∀ m, G m = k → m = m₀ ∨ (m = m₀ + 1 ∧ e (m₀ + 1) = 0) := by
    intro m hm
    rcases lt_trichotomy m m₀ with h | h | h
    · exact absurd hm (hmin m h)
    · exact Or.inl h
    · by_cases h' : m = m₀ + 1
      · right; refine ⟨h', ?_⟩
        subst h'
        have := G_step m₀; omega
      · have h1 := G_mono (show m₀ + 2 ≤ m by omega)
        have h2 := G_plus2 m₀
        omega
  have hdecomp : ∀ n, a n = v ↔ G (n / 4) = k ∧ (n % 4) * e (n / 4) = r := by
    intro n
    rw [a_formula]
    have h1 : (n % 4) * e (n / 4) ≤ 3 := by
      have := Nat.mod_lt n (show 4 > 0 by norm_num)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (e_le (n / 4)) with h | h <;> rw [h] <;> omega
    generalize (n % 4) * e (n / 4) = P at h1 ⊢
    omega
  by_cases hr0 : r = 0
  · by_cases he1 : e (m₀ + 1) = 0
    · right
      have hset : {n : ℕ | a n = v} = {4 * m₀, 4 * m₀ + 4, 4 * m₀ + 5, 4 * m₀ + 6, 4 * m₀ + 7} := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hdecomp]
        constructor
        · rintro ⟨h1, h2⟩
          rcases hlevel _ h1 with h | ⟨h, _⟩
          · rw [h, he0] at h2; omega
          · omega
        · intro h
          have hG1 : G (m₀ + 1) = k := by have := G_step m₀; omega
          rcases h with h | h | h | h | h <;> subst h <;>
            simp only [show ∀ c, (4 * m₀ + c) / 4 = m₀ + c / 4 by intro c; omega,
              show (4 * m₀) / 4 = m₀ by omega] <;> norm_num [hG0, hG1, he0, he1] <;> omega
      rw [hset]
      rw [Set.ncard_insert_of_notMem (by simp <;> omega), Set.ncard_insert_of_notMem (by simp <;> omega),
        Set.ncard_insert_of_notMem (by simp <;> omega), Set.ncard_pair (by omega)]
    · left
      have he1' : e (m₀ + 1) = 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (e_le (m₀ + 1)) with h | h
        · exact absurd h he1
        · exact h
      have hset : {n : ℕ | a n = v} = {4 * m₀} := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hdecomp]
        constructor
        · rintro ⟨h1, h2⟩
          rcases hlevel _ h1 with h | ⟨h, h'⟩
          · rw [h, he0] at h2; omega
          · exact absurd h' he1
        · intro h; subst h
          rw [show 4 * m₀ / 4 = m₀ by omega, hG0]; simp; omega
      rw [hset, Set.ncard_singleton]
  · left
    have hset : {n : ℕ | a n = v} = {4 * m₀ + r} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hdecomp]
      constructor
      · rintro ⟨h1, h2⟩
        rcases hlevel _ h1 with h | ⟨h, h'⟩
        · rw [h, he0] at h2; omega
        · rw [h, h'] at h2; omega
      · intro h; subst h
        have hr4 : r < 4 := Nat.mod_lt _ (by norm_num)
        rw [show (4 * m₀ + r) / 4 = m₀ by omega, show (4 * m₀ + r) % 4 = r by omega, hG0, he0]
        simp
    rw [hset, Set.ncard_singleton]
