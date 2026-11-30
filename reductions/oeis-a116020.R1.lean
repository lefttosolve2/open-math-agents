import OMAStatements.S_oeis_a116020

-- Reduction oeis-a116020.R1 of A116020, restricted to the p * q family of the entry.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a116020_R1

/-- Beyond n = 3 the pair 4 * 10 ^ n + 1 and (4 * 10 ^ n - 13) / 9 is never both prime,
so nothing new enters the family (the open core). -/
def H1 : Prop :=
  ∀ m : ℕ,
    (∃ n : ℕ, 1 ≤ n ∧ (_root_.OMA.S_oeis_a116020.p n).Prime ∧
      (_root_.OMA.S_oeis_a116020.q n).Prime ∧ m = _root_.OMA.S_oeis_a116020.p n *
        _root_.OMA.S_oeis_a116020.q n) →
    (m = 123 ∨ m = 17243 ∨ m = 1772443)

/-- The three listed numbers do arise, at n = 1, 2 and 3 (a finite check). -/
def H2 : Prop :=
  ∀ m : ℕ, (m = 123 ∨ m = 17243 ∨ m = 1772443) →
    ∃ n : ℕ, 1 ≤ n ∧ (_root_.OMA.S_oeis_a116020.p n).Prime ∧
      (_root_.OMA.S_oeis_a116020.q n).Prime ∧ m = _root_.OMA.S_oeis_a116020.p n *
        _root_.OMA.S_oeis_a116020.q n

lemma h2_true : H2 := by
  intro m hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨1, by norm_num,
      by simp only [_root_.OMA.S_oeis_a116020.p]; norm_num,
      by simp only [_root_.OMA.S_oeis_a116020.q]; norm_num,
      by simp only [_root_.OMA.S_oeis_a116020.p, _root_.OMA.S_oeis_a116020.q]; norm_num⟩
  · exact ⟨2, by norm_num,
      by simp only [_root_.OMA.S_oeis_a116020.p]; norm_num,
      by simp only [_root_.OMA.S_oeis_a116020.q]; norm_num,
      by simp only [_root_.OMA.S_oeis_a116020.p, _root_.OMA.S_oeis_a116020.q]; norm_num⟩
  · exact ⟨3, by norm_num,
      by simp only [_root_.OMA.S_oeis_a116020.p]; norm_num,
      by simp only [_root_.OMA.S_oeis_a116020.q]; norm_num,
      by simp only [_root_.OMA.S_oeis_a116020.p, _root_.OMA.S_oeis_a116020.q]; norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a116020.main := by
  intro h1 h2
  ext m
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 m h, fun h => h2 m h⟩

end OMA.R_oeis_a116020_R1
