import OMAStatements.S_mo_485555
open scoped BigOperators
open OMA.S_mo_485555
namespace OMA
private lemma max_principle {ι : Type*} [Fintype ι] (r : ι → ι → ℝ)
    (hr : ∀ i j, i ≠ j → 0 ≤ r i j)
    (hc : ∀ i j, Relation.ReflTransGen (fun i j => i ≠ j ∧ 0 < r i j) i j)
    (f : ι → ℝ) (m n : ι)
    (hh : ∀ i, i ≠ m → i ≠ n → generator r f i = 0)
    (hb : f n ≤ f m) : ∀ i, f i ≤ f m := by
  classical
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image Finset.univ f ⟨m, Finset.mem_univ m⟩
  intro i
  by_contra! hi
  have hma : f m < f a := lt_of_lt_of_le hi (hmax i (Finset.mem_univ i))
  have hna : f n < f a := lt_of_le_of_lt hb hma
  have prop : ∀ b, f b = f a → ∀ c, b ≠ c ∧ 0 < r b c → f c = f a := by
    intro b he c hbc
    have bm : b ≠ m := by intro h; subst b; linarith
    have bn : b ≠ n := by intro h; subst b; linarith
    have hnpos : ∀ j ∈ Finset.univ, r b j * (f j - f b) ≤ 0 := by
      intro j hj
      by_cases hbj : b = j
      · subst j; simp
      · exact mul_nonpos_of_nonneg_of_nonpos (hr b j hbj) (sub_nonpos.mpr (he ▸ hmax j hj))
    have hz := (Finset.sum_eq_zero_iff_of_nonpos hnpos).mp (hh b bm bn) c (Finset.mem_univ c)
    have heq : f c - f b = 0 := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hbc.2)
    linarith
  have along (z : ι) (path : Relation.ReflTransGen (fun b c => b ≠ c ∧ 0 < r b c) a z) :
      f z = f a := by
    induction path with
    | refl => rfl
    | @tail b c path edge ih => exact prop b ih c edge
  exact (ne_of_lt hma) (along m (hc a m))

private lemma stationary_hit {ι : Type*} [Fintype ι] (r : ι → ι → ℝ) (p : ι → ℝ)
    (t : ι → ι → ℝ) (hp : (∑ i, p i) = 1)
    (hs : ∀ f, (∑ i, p i * generator r f i) = 0)
    (ht : HittingTimes r t) (a : ι) : p a * generator r (t a) a = 1 - p a := by
  classical
  have he : (∑ i, p i * (generator r (t a) i + 1)) = p a * (generator r (t a) a + 1) := by
    apply Finset.sum_eq_single a
    · intro b hb hba
      rw [(ht a).2.2 b hba]; ring
    · simp
  have hs' := hs (t a)
  simp_rw [mul_add, mul_one] at he
  rw [Finset.sum_add_distrib, hs', hp] at he
  linarith
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_485555.main := by
  classical
  intro ι inst r p t hr hc hp hpsum hs ht
  have one : ∀ m n, m ≠ n → p m * r m n * (t n m + t m n) ≤ 1 := by
    intro m n hmn
    let f : ι → ℝ := fun i => t n i - t m i
    have gf : ∀ i, generator r f i = generator r (t n) i - generator r (t m) i := by
      intro i
      unfold generator f
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have fm : f m = t n m := by simp [f, (ht m).1]
    have fn : f n = -t m n := by simp [f, (ht n).1]
    have hmax : ∀ i, f i ≤ f m := by
      apply OMA.max_principle r hr hc f m n
      · intro i him hin
        rw [gf, (ht n).2.2 i hin, (ht m).2.2 i him]; ring
      · rw [fm, fn]; linarith [(ht m).2.1 n, (ht n).2.1 m]
    have hnon : ∀ j ∈ Finset.univ, 0 ≤ r m j * (f m - f j) := by
      intro j hj
      by_cases hmj : m = j
      · subst j; simp
      · exact mul_nonneg (hr m j hmj) (sub_nonneg.mpr (hmax j))
    have hle := Finset.single_le_sum hnon (Finset.mem_univ n)
    have hsum : (∑ j, r m j * (f m - f j)) = -generator r f m := by
      unfold generator
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hsum] at hle
    have hstation := OMA.stationary_hit r p t hpsum hs ht m
    have hgm : p m * generator r f m = -1 := by
      rw [gf, (ht n).2.2 m hmn]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (hp m))
    rw [fm, fn] at hmul
    nlinarith
  intro m n hmn
  exact ⟨one m n hmn, by simpa [add_comm] using one n m (Ne.symm hmn)⟩
