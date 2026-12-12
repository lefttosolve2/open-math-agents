import OMAStatements.S_mo_258536

/- Credit: @MattGaiser. Independent sine-doubling permutation proof.
Statement: @Genbox #87169. Known K1 identity only; the original higher-rank
asymptotics are outside this registered target. -/

namespace Trig258536

private def foldDouble (n j : ℕ) : ℕ :=
  if 2 * j ≤ n then 2 * j else 2 * n + 1 - 2 * j

private lemma double_maps (n : ℕ) :
    ∀ j ∈ Finset.Icc 1 n, foldDouble n j ∈ Finset.Icc 1 n := by
  intro j hj
  simp only [Finset.mem_Icc] at hj ⊢
  dsimp [foldDouble]
  split_ifs <;> constructor <;> omega

private lemma double_inj (n : ℕ) :
    Set.InjOn (foldDouble n) (Finset.Icc 1 n) := by
  intro j hj k hk he
  simp only [Finset.mem_coe, Finset.mem_Icc] at hj hk
  dsimp [foldDouble] at he
  split_ifs at he <;> omega

private lemma double_image (n : ℕ) :
    (Finset.Icc 1 n).image (foldDouble n) = Finset.Icc 1 n := by
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.image_subset_iff.mpr (double_maps n)
  · rw [Finset.card_image_of_injOn (double_inj n)]

private lemma sin_foldDouble (n j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
    Real.sin (Real.pi * (foldDouble n j : ℝ) / (2 * n + 1)) =
      Real.sin (Real.pi * j / (2 * n + 1)) *
        (2 * Real.cos (Real.pi * j / (2 * n + 1))) := by
  have hnz : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  by_cases h : 2 * j ≤ n
  · simp only [foldDouble, if_pos h, Nat.cast_mul, Nat.cast_ofNat]
    rw [show Real.pi * (2 * (j : ℝ)) / (2 * n + 1) =
      2 * (Real.pi * j / (2 * n + 1)) by ring, Real.sin_two_mul]
    ring
  · simp only [foldDouble, if_neg h]
    rw [Nat.cast_sub (by omega : 2 * j ≤ 2 * n + 1)]
    push_cast
    rw [show Real.pi * (2 * (n : ℝ) + 1 - 2 * j) / (2 * n + 1) =
      Real.pi - 2 * (Real.pi * j / (2 * n + 1)) by field_simp [hnz] <;> ring]
    rw [Real.sin_pi_sub, Real.sin_two_mul]
    ring

private lemma sine_pos (n j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
    0 < Real.sin (Real.pi * j / (2 * n + 1)) := by
  obtain ⟨hj0,hjn⟩ := Finset.mem_Icc.mp hj
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj0
  have hle : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hn : 0 ≤ (n : ℝ) := by positivity
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0 < 2 * (n : ℝ) + 1)).2
    nlinarith [Real.pi_pos]

lemma cosine_product (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, 2 * Real.cos (Real.pi * j / (2 * n + 1))) = 1 := by
  have hp : (∏ j ∈ Finset.Icc 1 n,
      Real.sin (Real.pi * j / (2 * n + 1))) ≠ 0 :=
    (Finset.prod_pos (fun j hj => sine_pos n j hj)).ne'
  have he :
      (∏ j ∈ Finset.Icc 1 n, Real.sin (Real.pi * j / (2 * n + 1))) *
        (∏ j ∈ Finset.Icc 1 n, 2 * Real.cos (Real.pi * j / (2 * n + 1))) =
      (∏ j ∈ Finset.Icc 1 n, Real.sin (Real.pi * j / (2 * n + 1))) := by
    rw [← Finset.prod_mul_distrib]
    calc
      _ = ∏ j ∈ Finset.Icc 1 n,
          Real.sin (Real.pi * (foldDouble n j : ℝ) / (2 * n + 1)) :=
        Finset.prod_congr rfl (fun j hj => (sin_foldDouble n j hj).symm)
      _ = ∏ j ∈ (Finset.Icc 1 n).image (foldDouble n),
          Real.sin (Real.pi * j / (2 * n + 1)) :=
        (Finset.prod_image (f := fun j : ℕ => Real.sin (Real.pi * j / (2 * n + 1)))
          (double_inj n)).symm
      _ = _ := by rw [double_image]
  exact (mul_left_cancel₀ hp (by simpa only [mul_one] using he))

lemma cosine_square_product (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, 4 * Real.cos (Real.pi * j / (2 * n + 1)) ^ 2) = 1 := by
  calc
    _ = ∏ j ∈ Finset.Icc 1 n, (2 * Real.cos (Real.pi * j / (2 * n + 1))) ^ 2 :=
      Finset.prod_congr rfl (fun _ _ => by ring)
    _ = (∏ j ∈ Finset.Icc 1 n, 2 * Real.cos (Real.pi * j / (2 * n + 1))) ^ 2 := by
      rw [Finset.prod_pow]
    _ = 1 := by rw [cosine_product]; norm_num

lemma whole : ∀ n : ℕ, OMA.S_mo_258536.K 1 n = 1 := by
  intro n
  unfold OMA.S_mo_258536.K
  calc
    _ = ∏ j ∈ Finset.Icc 1 n, 4 * Real.cos (Real.pi * j / (2 * n + 1)) ^ 2 := by
      refine Finset.prod_bij (fun l _ => l 0) ?_ ?_ ?_ ?_
      · intro l hl
        exact Fintype.mem_piFinset.mp hl 0
      · intro l hl k hk he
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        simpa only [hi] using he
      · intro j hj
        exact ⟨fun _ => j, Fintype.mem_piFinset.mpr (fun _ => hj), rfl⟩
      · intro l hl
        exact Fin.sum_univ_one _
    _ = 1 := cosine_square_product n

end Trig258536

theorem OMA.solution : type_of% @OMA.S_mo_258536.main := Trig258536.whole
