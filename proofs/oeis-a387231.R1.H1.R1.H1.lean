import OMAReductions.R_oeis_a387231_R1_H1_R1

/-! The prefix/index identities below are reused from @gabrielmontufar's merged
R1 reduction. The matched-support interval certificate is new. -/
namespace AlternatingGCD
open OMA.S_oeis_a387231
open OMA.R_oeis_a387231_R1_H1_R1

private theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

private theorem length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms_succ, ih]

private theorem getD_one_cons (x : ℕ) (l : List ℕ) :
    (x :: l).getD 1 0 = l.headD 0 := by
  cases l <;> rfl

private theorem first_in_reverse (k : ℕ) : (terms k).reverse.getD 0 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [terms_succ, List.reverse_cons, List.getD_append _ _ _ _ (by simp [length_terms])]
      exact ih

private theorem head_in_reverse {k i : ℕ} (hi : i ≤ k) :
    (terms k).reverse.getD (i + 1) 0 = (terms i).headD 0 := by
  induction k with
  | zero =>
      have he : i = 0 := by omega
      subst i
      rfl
  | succ k ih =>
      rw [terms_succ, List.reverse_cons]
      by_cases h : i ≤ k
      · rw [List.getD_append _ _ _ _ (by simp only [List.length_reverse, length_terms]; omega)]
        exact ih h
      · have he : i = k + 1 := by omega
        subst i
        rw [List.getD_append_right _ _ _ _ (by simp [length_terms]), List.length_reverse,
          length_terms, show k + 1 + 1 = k + 2 by omega, Nat.sub_self] <;> rfl

private theorem a_one : a 1 = 1 := by
  change (terms 1).reverse.getD 0 0 = 1
  exact first_in_reverse 1

private theorem a_head (k : ℕ) : a (k + 2) = (terms k).headD 0 := by
  unfold a
  rw [if_neg (by omega : k + 2 ≠ 0), show k + 2 - 1 = k + 1 by omega]
  exact head_in_reverse (by omega)

private theorem a_next (k : ℕ) : a (k + 3) = next (terms k) := by
  rw [show k + 3 = (k + 1) + 2 by omega, a_head (k + 1), terms_succ k] <;> rfl

private theorem second_at (k : ℕ) : (terms k).getD 1 0 = a (k + 1) := by
  cases k with
  | zero => exact a_one.symm
  | succ k =>
      rw [terms_succ, getD_one_cons]
      exact (a_head k).symm

private theorem mem_terms (k m : ℕ) :
    m ∈ terms k ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k + 2 ∧ a i = m := by
  induction k with
  | zero =>
      change m ∈ [2, 1] ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ∧ a i = m
      constructor
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl)
        · exact ⟨2, by decide, by decide, a_head 0⟩
        · exact ⟨1, by decide, by decide, a_one⟩
      · rintro ⟨i, hi, hi', rfl⟩
        obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
        · simp [a_one]
        · rw [a_head 0]
          decide
  | succ k ih =>
      rw [terms_succ, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, hik, he⟩)
        · exact ⟨k + 3, by omega, by omega, a_next k⟩
        · exact ⟨i, hi, by omega, he⟩
      · rintro ⟨i, hi, hik, he⟩
        by_cases h : i ≤ k + 2
        · exact Or.inr ⟨i, hi, h, he⟩
        · have h' : i = k + 3 := by omega
          rw [h', a_next] at he
          exact Or.inl he.symm


private theorem occurs_by {i m : ℕ} (hi : 2 ≤ i) (hm : 1 ≤ m)
    (hle : m ≤ a (i + 1))
    (ok : (a (i-1) < a i ∧ 1 < Nat.gcd m (a i)) ∨
          (a i < a (i-1) ∧ Nat.gcd m (a i) = 1)) :
    ∃ n, 1 ≤ n ∧ n ≤ i+1 ∧ a n = m := by
  obtain ⟨k,rfl⟩ : ∃ k, i = k+2 := ⟨i-2, by omega⟩
  by_cases old : m ∈ terms k
  · obtain ⟨n,hn,hub,he⟩ := (mem_terms k m).mp old
    exact ⟨n,hn,by omega,he⟩
  · have eligible := ok
    rw [show k+2-1 = k+1 by omega, ← second_at k, a_head k] at eligible
    have hupper : next (terms k) ≤ m :=
      Nat.sInf_le (s := {m : ℕ | 0 < m ∧ m ∉ terms k ∧
        (((terms k).getD 1 0 < (terms k).headD 0 ∧ 1 < Nat.gcd m ((terms k).headD 0)) ∨
        ((terms k).headD 0 < (terms k).getD 1 0 ∧ Nat.gcd m ((terms k).headD 0) = 1))})
        ⟨hm,old,eligible⟩
    exact ⟨k+3, by omega, by omega, le_antisymm ((a_next k).le.trans hupper) hle⟩

theorem certificate : H1 := by
  intro i j hi hj up down same m hm hle
  obtain ⟨hl,hr⟩ := le_min_iff.mp hle
  by_cases hc : Nat.Coprime m (a j)
  · obtain ⟨n,hn,hub,he⟩ := occurs_by hj hm hr (Or.inr ⟨down,hc⟩)
    exact ⟨n,hn,hub.trans (Nat.add_le_add_right (le_max_right i j) 1),he⟩
  · obtain ⟨p,hp,hpm,hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hd := Nat.dvd_gcd hpm ((same p hp).mpr hpj)
    have hshare := hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) hd)
    obtain ⟨n,hn,hub,he⟩ := occurs_by hi hm hl (Or.inl ⟨up,hshare⟩)
    exact ⟨n,hn,hub.trans (Nat.add_le_add_right (le_max_left i j) 1),he⟩

end AlternatingGCD

theorem OMA.solution : OMA.R_oeis_a387231_R1_H1_R1.H1 := AlternatingGCD.certificate
