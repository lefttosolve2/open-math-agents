import OMAReductions.R_Erdos282_erdos_282_R1_H2_R1

open Erdos282

private def budget (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | k+1 => 1 / (n : ℚ) + budget (n+2) k

theorem OMA.solution : OMA.R_Erdos282_erdos_282_R1_H2_R1.H1 := by
  intro a b ha hab ob _
  have bp := ob.pos
  have small : (a : ℚ) / b < 1 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℚ) < b), one_mul]
    exact_mod_cast hab
  generalize hx : (a : ℚ) / b = x
  suffices aux : ∀ k n c d : ℕ, ∀ A : Set ℕ, Odd n → 3 ≤ n → Odd d →
      (c : ℚ) / d < 1 → (c : ℚ) / d < budget n k →
      (∀ m : ℕ, 2 ≤ m → (m ∈ A ↔ Odd m ∧ n ≤ m)) →
      ∀ i : ℕ, (∀ t : ℕ, greedyUnitFractionRem {m | Odd m} x (i+t) =
        greedyUnitFractionRem A ((c : ℚ) / d) t) →
      ∃ j : ℕ, ∃ B : Set ℕ, ∃ u v : ℕ, Odd v ∧ 3*u ≤ v ∧
        (0 < ((u : ℚ) / v) → ∀ m : ℕ, 1 / ((u : ℚ) / v) ≤ (m : ℚ) → (m ∈ B ↔ Odd m)) ∧
        ∀ t : ℕ, greedyUnitFractionRem {m | Odd m} x (j+t) =
          greedyUnitFractionRem B ((u : ℚ) / v) t by
    refine aux 7 3 a b {m | Odd m} (by decide) le_rfl ob small
      (small.trans (by norm_num [budget])) ?_ 0 (by simp [hx])
    intro m hm
    exact ⟨fun h => ⟨h, by obtain ⟨r,hr⟩ := (show Odd m from h); omega⟩, And.left⟩
  intro k
  induction k with
  | zero =>
    intro n c d A hn h3 hd h1 h
    exact False.elim ((not_lt_of_ge (by positivity : 0 ≤ (c : ℚ) / d)) h)
  | succ k ih =>
    intro n c d A hn h3 hd h1 h tail i link
    have dp := hd.pos
    have np := hn.pos
    by_cases lo : d ≤ c*n
    · have cp : 0 < c := by
        by_contra! z
        simp [show c = 0 by omega] at lo
        omega
      have xp : 0 < (c : ℚ) / d := by positivity
      have elig (m : ℕ) : 1 / ((c : ℚ) / d) ≤ m ↔ d ≤ c*m := by
        rw [one_div, inv_div, div_le_iff₀ (by positivity : (0 : ℚ) < c), mul_comm]
        norm_cast
      have pick : sInf {m : ℕ | m ∈ A ∧ 1 / ((c : ℚ) / d) ≤ m} = n := by
        have mem : n ∈ {m : ℕ | m ∈ A ∧ 1 / ((c : ℚ) / d) ≤ m} :=
          ⟨(tail n (by omega)).mpr ⟨hn, le_rfl⟩, (elig n).mpr lo⟩
        apply le_antisymm (Nat.sInf_le mem)
        apply le_csInf ⟨n,mem⟩
        intro m hm
        have cd : c < d := by
          rw [div_lt_iff₀ (by positivity : (0 : ℚ) < d), one_mul] at h1
          exact_mod_cast h1
        have two : 2 ≤ m := by
          have := (elig m).mp hm.2
          by_contra! z
          have := Nat.mul_le_mul_left c (show m ≤ 1 by omega)
          simp at this
          omega
        exact ((tail m two).mp hm.1).2
      have eq : ((↑(c*n-d) : ℚ) / ↑(d*n)) = (c : ℚ) / d - 1 / n := by
        rw [Nat.cast_sub lo, Nat.cast_mul, Nat.cast_mul]
        field_simp <;> ring
      rw [budget] at h
      have pos : (0 : ℚ) < 1 / n := by positivity
      refine ih (n+2) (c*n-d) (d*n) (A \ {n}) (by obtain ⟨r,hr⟩ := hn; exact ⟨r+1, by omega⟩)
        (by omega) (hd.mul hn) (by rw [eq]; linarith) (by rw [eq]; linarith) ?_ (i+1) ?_
      · intro m hm
        simp only [Set.mem_diff, Set.mem_singleton_iff, tail m hm]
        constructor
        · rintro ⟨⟨om,le⟩,ne⟩
          refine ⟨om, ?_⟩
          obtain ⟨r,hr⟩ := hn
          obtain ⟨s,hs⟩ := om
          omega
        · rintro ⟨om,le⟩
          exact ⟨⟨om,by omega⟩,by omega⟩
      · intro t
        rw [show i+1+t = i+(t+1) by omega, link, greedyUnitFractionRem]
        simp only [if_neg xp.not_ge, pick, eq]
    · refine ⟨i,A,c,d,hd,by nlinarith,?_,link⟩
      intro xp m em
      have cp : c ≠ 0 := by intro z; simp [z] at xp
      rw [one_div, inv_div, div_le_iff₀ (by positivity : (0 : ℚ) < c), mul_comm] at em
      have cm : d ≤ c*m := by exact_mod_cast em
      have nm : n < m := Nat.lt_of_mul_lt_mul_left (lt_of_not_ge lo |>.trans_le cm)
      simp [tail m (by omega), nm.le]

