import OMAStatements.S_oeis_a228804
import Mathlib
open OMA.S_oeis_a228804
private theorem wm (n : ℕ) (s : List ℕ) : s ∈ words n ↔ s.length ≤ n ∧ ∀ b ∈ s, b = 1 ∨ b = 2 := by
  induction n generalizing s with
  | zero => cases s <;> simp [words]
  | succ n ih => cases s with
                 | nil => simp [words]
                 | cons a s => simp [words, ih]; aesop
private theorem bound (s : List ℕ) (h : ∀ b ∈ s, b = 1 ∨ b = 2) : s.length ≤ (tailCF s).den ∧ (s ≠ [] → 0 < (tailCF s).num) := by
  induction s with
  | nil => simp [tailCF]
  | cons a s ih =>
    have ha := h a (by simp)
    obtain ⟨hb,hp⟩ := ih (fun b hb => h b (by simp [hb]))
    cases s with
    | nil => rcases ha with rfl|rfl <;> norm_num [tailCF]
    | cons c t =>
      have hp' := hp (by simp)
      have hd := (tailCF (c::t)).den_pos
      let q := tailCF (c::t)
      change 0 < q.num at hp'
      change (c::t).length ≤ q.den at hb
      change (c::t).length + 1 ≤ (1 / ((a : ℚ) + q)).den ∧ _
      have hd' : ((a : ℚ) + q).den = q.den := by simp
      have eqn := Rat.num_div_den ((a : ℚ) + q)
      rw [hd'] at eqn
      have eqn' := Rat.num_div_den q
      have nz : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
      have hh : ((((a : ℚ) + q).num : ℤ) : ℚ) = a * (q.den : ℚ) + q.num := by
        field_simp [nz] at eqn eqn'
        linear_combination eqn - eqn'
      have hn : ((a : ℚ) + q).num = (a : ℤ) * q.den + q.num := by exact_mod_cast hh
      have hlarge : (q.den : ℤ) < ((a : ℚ) + q).num := by grind
      have hpos : 0 < ((a : ℚ) + q).num := by omega
      constructor
      · rw [one_div, Rat.den_inv, if_neg (ne_of_gt hpos)]
        have hab := Int.natAbs_of_nonneg hpos.le
        omega
      · intro _
        change 0 < (1 / ((a : ℚ) + q)).num
        apply Rat.num_pos.mpr
        exact one_div_pos.mpr (Rat.num_pos.mp hpos)
theorem OMA.solution : type_of% @OMA.S_oeis_a228804.main := by
  intro n hn
  simp only [omitted, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
  constructor
  · intro h ⟨a,s,ha,hs,he⟩
    have he' : (tailCF s).den = n := by simpa using he
    exact h s ((wm n s).2 ⟨he' ▸ (bound s hs).1,hs⟩) he'
  · intro h s hs he
    exact h ⟨1,s,Or.inl rfl,((wm n s).1 hs).2,by simpa using he⟩
