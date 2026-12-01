import OMAStatements.S_mo_485555
import Mathlib

-- Problem: pi_m q_mn (E_m T_n + E_n T_m) <= 1 for a stationary continuous-time chain
-- (MathOverflow 485555). With f = t n, g = t m and u = g - f, u is harmonic off {m, n}, so by the
-- minimum principle (along the irreducibility paths) u attains its minimum at m. Then
-- L u (m) >= q_mn (u n - u m) = q_mn (t m n + t n m), while stationarity applied to g gives
-- pi_m L g (m) = 1 - pi_m, so pi_m L u (m) = 1.

namespace OMA.P485555

open OMA.S_mo_485555

theorem gen_sub {ι : Type*} [Fintype ι] (rate : ι → ι → ℝ) (f g : ι → ℝ) (i : ι) :
    generator rate (g - f) i = generator rate g i - generator rate f i := by
  unfold generator
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.sub_apply]
  ring

theorem one_dir {ι : Type*} [Fintype ι] (rate : ι → ι → ℝ) (π : ι → ℝ) (t : ι → ι → ℝ)
    (hr : ∀ i j, i ≠ j → 0 ≤ rate i j)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j => i ≠ j ∧ 0 < rate i j) i j)
    (hπ : ∀ i, 0 < π i) (hπ1 : (∑ i, π i) = 1)
    (hstat : ∀ f : ι → ℝ, (∑ i, π i * generator rate f i) = 0)
    (ht : HittingTimes rate t) (m n : ι) (hmn : m ≠ n) :
    π m * rate m n * (t n m + t m n) ≤ 1 := by
  classical
  set f := t n with hf
  set g := t m with hg
  set u : ι → ℝ := g - f with hu
  obtain ⟨hfn, hf0, hfL⟩ := ht n
  obtain ⟨hgm, hg0, hgL⟩ := ht m
  have hLu : ∀ i, i ≠ m → i ≠ n → generator rate u i = 0 := by
    intro i him hin
    rw [hu, gen_sub, hgL i him, hfL i hin]; ring
  have hum : u m = - t n m := by simp [hu, hf, hg, hgm]
  have hun : u n = t m n := by simp [hu, hf, hg, hfn]
  have hmle : u m ≤ u n := by rw [hum, hun]; linarith [hf0 m, hg0 n]
  -- minimum principle
  have : Nonempty ι := ⟨m⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_min u
  have prop : ∀ j, Relation.ReflTransGen (fun i j => i ≠ j ∧ 0 < rate i j) i0 j →
      u j = u i0 ∨ u m = u i0 ∨ u n = u i0 := by
    intro j hj
    induction hj with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      rcases ih with hb | hb | hb
      · by_cases hbm : b = m
        · exact Or.inr (Or.inl (hbm ▸ hb))
        by_cases hbn : b = n
        · exact Or.inr (Or.inr (hbn ▸ hb))
        left
        have hz := hLu b hbm hbn
        unfold generator at hz
        have hnn : ∀ j ∈ Finset.univ, 0 ≤ rate b j * (u j - u b) := by
          intro j _
          by_cases hjb : j = b
          · rw [hjb]; simp
          · exact mul_nonneg (hr b j (Ne.symm hjb)) (by rw [hb]; linarith [hi0 j])
        have hc := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz c (Finset.mem_univ _)
        rcases mul_eq_zero.1 hc with h0 | h0
        · exact absurd h0 hbc.2.ne'
        · linarith
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr hb)
  have hmin : ∀ j, u m ≤ u j := by
    have := prop m (hirr i0 m)
    have hm0 : u m = u i0 := by
      rcases this with h | h | h
      · exact h
      · exact h
      · linarith [hi0 m]
    intro j; rw [hm0]; exact hi0 j
  -- L u (m) lower bound
  have hlow : rate m n * (u n - u m) ≤ generator rate u m := by
    unfold generator
    apply Finset.single_le_sum (f := fun j => rate m j * (u j - u m)) _ (Finset.mem_univ n)
    intro j _
    by_cases hjm : j = m
    · rw [hjm]; simp
    · exact mul_nonneg (hr m j (Ne.symm hjm)) (by linarith [hmin j])
  -- stationarity
  have hs := hstat g
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hs
  have hrest : ∑ i ∈ Finset.univ.erase m, π i * generator rate g i =
      ∑ i ∈ Finset.univ.erase m, -π i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hgL i (Finset.ne_of_mem_erase hi)]; ring
  rw [hrest, Finset.sum_neg_distrib, Finset.sum_erase_eq_sub (Finset.mem_univ m), hπ1] at hs
  have hLum : generator rate u m = generator rate g m + 1 := by
    rw [hu, gen_sub, hfL m hmn]; ring
  have key : π m * generator rate u m = 1 := by rw [hLum]; linarith
  have hκ : u n - u m = t n m + t m n := by rw [hum, hun]; ring
  calc π m * rate m n * (t n m + t m n) = π m * (rate m n * (u n - u m)) := by rw [hκ]; ring
    _ ≤ π m * generator rate u m := mul_le_mul_of_nonneg_left hlow (hπ m).le
    _ = 1 := key

end OMA.P485555

open OMA.P485555 in
theorem OMA.solution : type_of% @OMA.S_mo_485555.main := by
  intro ι _ rate π t hr hirr hπ hπ1 hstat ht m n hmn
  refine ⟨one_dir rate π t hr hirr hπ hπ1 hstat ht m n hmn, ?_⟩
  have := one_dir rate π t hr hirr hπ hπ1 hstat ht n m (Ne.symm hmn)
  linarith
