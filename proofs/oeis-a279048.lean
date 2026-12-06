import OMAStatements.S_oeis_a279048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a279048.main := by
  have practical_one : OMA.S_oeis_a279048.Practical 1 := by
    intro m hm hmle
    have hm_eq : m = 1 := by omega
    subst m
    exact ⟨{1}, by simp, by simp⟩
  have practical_mul :
      ∀ a b : ℕ, 0 < a → 0 < b →
        OMA.S_oeis_a279048.Practical a → b ≤ a + 1 →
        OMA.S_oeis_a279048.Practical (a * b) := by
    intro a b ha hb hpra hab
    have hrepr : ∀ t : ℕ, t ≤ a →
        ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ a) ∧ s.sum (fun d => d) = t := by
      intro t ht
      by_cases hzero : t = 0
      · subst t
        exact ⟨∅, by simp, by simp⟩
      · exact hpra t (Nat.pos_of_ne_zero hzero) ht
    intro x _ hxab
    have hq : x / b ≤ a := by
      calc
        x / b ≤ a * b / b := Nat.div_le_div_right hxab
        _ = a := Nat.mul_div_left a hb
    have hr : x % b ≤ a := by
      have hmod := Nat.mod_lt x hb
      omega
    obtain ⟨sq, hsqd, hsq⟩ := hrepr (x / b) hq
    obtain ⟨sr, hsrd, hsr⟩ := hrepr (x % b) hr
    have hdisj : Disjoint (sq.image (fun d => d * b)) sr := by
      refine Finset.disjoint_left.mpr ?_
      intro e heq her
      obtain ⟨d, hds, rfl⟩ := Finset.mem_image.mp heq
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (hsqd d hds) ha
      have hb_le : b ≤ d * b := by
        calc
          b = 1 * b := by simp
          _ ≤ d * b := Nat.mul_le_mul_right b (show 1 ≤ d from hdpos)
      have he_le : d * b ≤ sr.sum (fun d => d) := by
        exact Finset.single_le_sum (fun i _ => Nat.zero_le i) her
      rw [hsr] at he_le
      have hmod := Nat.mod_lt x hb
      omega
    have hsum_image :
        (sq.image (fun d => d * b)).sum (fun d => d) = (x / b) * b := by
      calc
        (sq.image (fun d => d * b)).sum (fun d => d) =
            sq.sum (fun d => d * b) := by
          apply Finset.sum_image
          intro c _ d _ hcd
          exact Nat.eq_of_mul_eq_mul_right hb hcd
        _ = sq.sum (fun d => d) * b := by rw [Finset.sum_mul]
        _ = (x / b) * b := by rw [hsq]
    refine ⟨sq.image (fun d => d * b) ∪ sr, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
        exact mul_dvd_mul_right (hsqd d hd) b
      · exact dvd_mul_of_dvd_left (hsrd e he) b
    · rw [Finset.sum_union hdisj, hsum_image, hsr]
      calc
        x / b * b + x % b = b * (x / b) + x % b := by rw [Nat.mul_comm]
        _ = x := Nat.div_add_mod x b
  have practical_pow : ∀ k : ℕ, OMA.S_oeis_a279048.Practical (2 ^ k) := by
    intro k
    induction k with
    | zero => simpa using practical_one
    | succ k ih =>
        have hk : 0 < 2 ^ k := pow_pos (by decide) k
        have hmul2 := practical_mul (2 ^ k) 2 hk (by decide) ih (by omega)
        simpa [pow_succ] using hmul2
  have le_pow_two : ∀ t : ℕ, t ≤ 2 ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        have ht : 0 < 2 ^ t := pow_pos (by decide) t
        have ht' : 1 ≤ 2 ^ t := by omega
        have hsum := Nat.add_le_add ih ht'
        simpa [pow_succ, Nat.mul_two] using hsum
  intro n hn
  have hn_le : n ≤ 2 ^ n := le_pow_two n
  have hpos : 0 < 2 ^ n := pow_pos (by decide) n
  exact ⟨n, practical_mul (2 ^ n) n hpos hn (practical_pow n) (by omega)⟩
