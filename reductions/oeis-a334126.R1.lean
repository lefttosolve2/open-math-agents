import OMAStatements.S_oeis_a334126

namespace OMA.R_oeis_a334126_R1

open OMA.S_oeis_a334126

private theorem mem_step {x n : ℕ} (h : x ∈ terms n) : x ∈ terms (n + 1) := by
  exact List.mem_append_left _ h

private theorem mem_later {x s n : ℕ} (h : x ∈ terms s) (le : s ≤ n) : x ∈ terms n := by
  induction le with
  | refl => exact h
  | step _ ih => exact mem_step ih

private theorem appears_of_mem {m n : ℕ} (h : m ∈ terms n) :
    ∃ k : ℕ, 1 ≤ k ∧ a k = m := by
  induction n with
  | zero =>
    have hm : m = 1 := List.mem_singleton.mp h
    exact ⟨1, by decide, by simp [a, terms, hm]⟩
  | succ n ih =>
    rw [terms] at h
    rcases List.mem_append.mp h with before | last
    · exact ih before
    · have eq := List.mem_singleton.mp last
      refine ⟨n + 2, by omega, ?_⟩
      have arith : n + 2 - 1 = n + 1 := by omega
      simp [a, arith, terms, ← eq]

private theorem smallest_missing {m : ℕ}
    (small : ∀ x : ℕ, 1 ≤ x → x < m → ∃ k, 1 ≤ k ∧ a k = x) :
    ∃ s, ∀ n ≥ s, ∀ x : ℕ, 1 ≤ x → x < m → x ∈ terms n := by
  classical
  let U := Finset.Ico 1 m
  have witness (x : {x // x ∈ U}) : ∃ n, x.val ∈ terms n := by
    have hx := Finset.mem_Ico.mp x.property
    obtain ⟨k, _, eq⟩ := small x.val hx.1 hx.2
    refine ⟨k - 1, ?_⟩
    change (terms (k - 1)).getLastD 0 = x.val at eq
    rw [← eq]
    cases k - 1 with
    | zero => simp [terms]
    | succ j => rw [terms, List.getLastD_concat]; simp
  choose index where_at using witness
  refine ⟨U.attach.sup index, fun n hn x hx hxm => ?_⟩
  have mem : x ∈ U := Finset.mem_Ico.mpr ⟨hx, hxm⟩
  exact mem_later (where_at ⟨x, mem⟩) ((Finset.le_sup (f := index) (Finset.mem_attach _ _)).trans hn)

private theorem selected {m n : ℕ} (pos : 0 < m) (fresh : m ∉ terms n)
    (least : ∀ x : ℕ, 1 ≤ x → x < m → x ∈ terms n)
    (good : ∀ j, j < (terms n).length → ¬ IsPerfPow (m + ((terms n).drop j).sum)) :
    m ∈ terms (n + 1) := by
  let C := {x : ℕ | 0 < x ∧ x ∉ terms n ∧
    ∀ j, j < (terms n).length → ¬ IsPerfPow (x + ((terms n).drop j).sum)}
  have hm : m ∈ C := ⟨pos, fresh, good⟩
  have chosen : sInf C ∈ C := Nat.sInf_mem ⟨m, hm⟩
  have le : sInf C ≤ m := Nat.sInf_le hm
  have lower : m ≤ sInf C := by
    by_contra! h
    exact chosen.2.1 (least _ chosen.1 h)
  rw [terms]
  exact List.mem_append_right _ (List.mem_singleton.mpr (le_antisymm lower le))

/-- If every prefix misses `m`, stages where `m` avoids all square suffix sums
have positive lower density, even after discarding any fixed initial segment. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → (∀ n, m ∉ terms n) → ∀ s,
    ∃ (M L : ℕ), 0 < M ∧ ∀ N ≥ L,
      N ≤ M * ((Finset.Icc s N).filter fun n =>
        ∀ j < (terms n).length, ¬ IsSquare (m + ((terms n).drop j).sum)).card

/-- Among square-avoiding stages for a missing value, stages blocked by powers
with odd exponent at least three have density zero. -/
def H2 : Prop := by
  classical
  exact ∀ m : ℕ, 0 < m → (∀ n, m ∉ terms n) → ∀ s M, 0 < M →
    ∃ L : ℕ, ∀ N ≥ L,
      M * ((Finset.Icc s N).filter fun n =>
        (∀ j < (terms n).length, ¬ IsSquare (m + ((terms n).drop j).sum)) ∧
        ∃ j < (terms n).length, ∃ b e : ℕ, 3 ≤ e ∧ Odd e ∧
          b ^ e = m + ((terms n).drop j).sum).card < N

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334126.main := by
  classical
  intro lower upper m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_contra missing
    have fresh (n : ℕ) : m ∉ terms n := fun hn => missing (appears_of_mem hn)
    obtain ⟨s, least⟩ := smallest_missing fun x hx hxm => ih x hxm hx
    obtain ⟨M, L₁, hM, plenty⟩ := lower m hm fresh s
    obtain ⟨L₂, rare⟩ := upper m hm fresh s M hM
    let N := max L₁ L₂
    have lo := plenty N (le_max_left _ _)
    have hi := rare N (le_max_right _ _)
    have part : (Finset.Icc s N).filter (fun n =>
        ∀ j < (terms n).length, ¬ IsSquare (m + ((terms n).drop j).sum)) ⊆
        (Finset.Icc s N).filter (fun n =>
          (∀ j < (terms n).length, ¬ IsSquare (m + ((terms n).drop j).sum)) ∧
          ∃ j < (terms n).length, ∃ b e : ℕ, 3 ≤ e ∧ Odd e ∧
            b ^ e = m + ((terms n).drop j).sum) := by
      intro n hn
      have ⟨range, sqFree⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨range, sqFree, ?_⟩
      by_contra oddBlocked
      apply fresh (n + 1)
      apply selected hm (fresh n) (least n (Finset.mem_Icc.mp range).1)
      intro j hj
      rintro ⟨b, e, he, hpow⟩
      rcases Nat.even_or_odd e with ev | od
      · obtain ⟨u, eq⟩ := ev
        apply sqFree j hj
        refine ⟨b ^ u, ?_⟩
        rw [← hpow, eq, pow_add]
      · obtain ⟨u, eq⟩ := od
        have he' : 3 ≤ e := by omega
        exact oddBlocked ⟨j, hj, b, e, he', ⟨u, eq⟩, hpow⟩
    exact (not_lt_of_ge (lo.trans (Nat.mul_le_mul_left M (Finset.card_le_card part)))) hi

end OMA.R_oeis_a334126_R1
