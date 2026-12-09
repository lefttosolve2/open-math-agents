import OMAStatements.S_mo_446513
import Mathlib.SetTheory.Cardinal.Free

/-!
Credit: @rautej1. The interpolation by piecewise affine maps follows
@Aryan-Poonacha (#91415) and @Interne52105110. Use the image of the free group on rational hinges
to obtain a countable subgroup directly. Three hinges give a bounded bump.
-/
theorem OMA.solution : type_of% @OMA.S_mo_446513.main := by
  let hf (a r x : ℚ) : ℚ := if x ≤ a then x else a + r * (x - a)
  have b {a r x : ℚ} (h : x ≤ a) : hf a r x = x := if_pos h
  have c {a r x : ℚ} (h : a < x) : hf a r x = a + r * (x - a) := if_neg (not_le.mpr h)
  have d (a : ℚ) {r : ℚ} (hr : 0 < r) : StrictMono (hf a r) := by
    intro x y hxy
    show hf a r x < hf a r y
    rcases le_or_gt x a with hx | hx
    · rw [b hx]
      rcases le_or_gt y a with hy | hy
      · rw [b hy]
        exact hxy
      · rw [c hy]
        have := mul_pos hr (sub_pos.mpr hy)
        linarith
    · rw [c hx, c (lt_trans hx hxy)]
      have := mul_pos hr (sub_pos.mpr hxy)
      nlinarith
  have e (a : ℚ) {r : ℚ} (hr : 0 < r) (x : ℚ) : hf a r (hf a r⁻¹ x) = x := by
    rcases le_or_gt x a with hx | hx
    · rw [b hx, b hx]
    · have h0 := mul_pos (inv_pos.mpr hr) (sub_pos.mpr hx)
      have h1 : a < a + r⁻¹ * (x - a) := by linarith
      have h2 : r * (r⁻¹ * (x - a)) = x - a := by
        rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      rw [c hx, c h1, add_sub_cancel_left, h2]
      ring
  let Idx : Type := ℚ × {r : ℚ // 0 < r}
  let G (p : Idx) : ℚ ≃o ℚ :=
    StrictMono.orderIsoOfRightInverse (hf p.1 p.2.1) (d p.1 p.2.2) (hf p.1 p.2.1⁻¹)
      (e p.1 p.2.2)
  have f (p : Idx) (x : ℚ) : G p x = hf p.1 p.2.1 x := rfl
  let F : FreeGroup Idx →* (ℚ ≃o ℚ) := FreeGroup.lift G
  let U := F.range
  have u (p : Idx) : G p ∈ U := ⟨FreeGroup.of p, by simp [F]⟩
  have v : Countable U := (Set.countable_range F).to_subtype
  have w (n : ℕ) (s t : Fin n → ℚ) (hs : StrictMono s) (ht : StrictMono t) (k : ℕ) :
      ∃ g ∈ U, ∀ i : Fin n, i.val < k → g (s i) = t i := by
    induction k with
    | zero => exact ⟨1, U.one_mem, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨g, hg, hgk⟩ := ih
      by_cases hk : k < n
      · obtain ⟨x, hx⟩ : ∃ x : ℚ, x = g (s ⟨k, hk⟩) := ⟨_, rfl⟩
        obtain ⟨y, hy⟩ : ∃ y : ℚ, y = t ⟨k, hk⟩ := ⟨_, rfl⟩
        have ha : ∃ a : ℚ, a < x ∧ a < y ∧ ∀ i : Fin n, i.val < k → t i ≤ a := by
          rcases Nat.eq_zero_or_pos k with h0 | h0
          · exact ⟨min x y - 1, by linarith [min_le_left x y], by linarith [min_le_right x y],
              fun i hi => by omega⟩
          · have hk1 : k - 1 < n := by omega
            refine ⟨t ⟨k - 1, hk1⟩, ?_, ?_, ?_⟩
            · have h1 : g (s ⟨k - 1, hk1⟩) = t ⟨k - 1, hk1⟩ :=
                hgk ⟨k - 1, hk1⟩ (show k - 1 < k by omega)
              have h2 : g (s ⟨k - 1, hk1⟩) < g (s ⟨k, hk⟩) :=
                g.strictMono (hs (Fin.mk_lt_mk.mpr (by omega)))
              rw [hx, ← h1]
              exact h2
            · rw [hy]
              exact ht (Fin.mk_lt_mk.mpr (by omega))
            · intro i hi
              exact ht.monotone (Fin.le_def.mpr (show i.val ≤ k - 1 by omega))
        obtain ⟨a, hax, hay, hat⟩ := ha
        have hr : 0 < (y - a) / (x - a) := div_pos (by linarith) (by linarith)
        refine ⟨G (a, ⟨(y - a) / (x - a), hr⟩) * g, U.mul_mem (u _) hg, fun i hi => ?_⟩
        show hf a ((y - a) / (x - a)) (g (s i)) = t i
        rcases Nat.lt_or_ge i.val k with h | h
        · rw [hgk i h]
          exact b (hat i h)
        · have hi' : i = ⟨k, hk⟩ := Fin.ext (by show i.val = k; omega)
          rw [hi', ← hx, ← hy, c hax]
          have hne : x - a ≠ 0 := by linarith
          have h1 : (y - a) / (x - a) * (x - a) = y - a := div_mul_cancel₀ _ hne
          rw [h1]
          ring
      · exact ⟨g, hg, fun i hi => hgk i (by have := i.isLt; omega)⟩
  refine ⟨U, v, ?_, ?_⟩
  · intro n s t hs ht
    obtain ⟨g, hg, h⟩ := w n s t hs ht n
    exact ⟨g, hg, fun i => h i i.isLt⟩
  · refine ⟨G (3, ⟨2, by norm_num⟩) * G (2, ⟨1 / 4, by norm_num⟩) * G (0, ⟨2, by norm_num⟩),
      U.mul_mem (U.mul_mem (u _) (u _)) (u _), 0, 3, by norm_num, ?_, ?_⟩
    · intro x hx
      change hf 3 2 (hf 2 (1 / 4) (hf 0 2 x)) = x
      change ¬ (0 < x ∧ x < 3) at hx
      have outside : x ≤ 0 ∨ 3 ≤ x := by
        rcases le_or_gt x 0 with h | h
        · exact Or.inl h
        · exact Or.inr (le_of_not_gt fun h' => hx ⟨h,h'⟩)
      simp only [hf]
      rcases outside with h | h <;> split_ifs <;> linarith
    · intro x hx
      change hf 3 2 (hf 2 (1 / 4) (hf 0 2 x)) ≠ x
      obtain ⟨lo,hi⟩ := hx
      simp only [hf]
      split_ifs <;> linarith
