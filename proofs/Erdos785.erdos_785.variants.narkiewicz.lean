import FormalConjectures.ErdosProblems.«785»

/-!
Erdős Problem 785, Narkiewicz variant. Shortened from the previous record (argument of @Goidelg and
later shortenings): `E` splits the counting function, `T` gives `A(x) → ∞`, `K` is the final squeeze,
`R` is the analysis on real sequences (`uv → 2`, `(u-1)(v-1) → 0`, then `u` stays below `4/3` from the
first time it is there, using `u(x+1) ≤ u(x) + 2/A(x)` and the gap `[4/3, 3/2)`), and the main theorem
proves the covering bound `2x ≤ N + A(x)B(2x) + |A ∩ (x,2x]| B(x)`.
-/

open Filter Topology Erdos785 Set Pointwise

theorem E (A : Set ℕ) (x k) : counting A (x + k) = counting A x + (A ∩ Ioc x (x + k)).ncard := by
  rw [counting, counting, ← ncard_union_eq]
  · congr 1; ext; simp; grind
  · exact Set.disjoint_left.2 fun n h l => by simp at h l; omega

theorem T {A : Set ℕ} (h : A.Infinite) (h0 : 0 ∉ A) : Tendsto (fun x => (counting A x : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp <| tendsto_atTop_atTop.2 fun M => by
    obtain ⟨s, hs, f, rfl⟩ := h.exists_subset_ncard_eq M
    obtain ⟨m, hm⟩ := f.bddAbove
    exact ⟨m, fun x hx => ncard_le_ncard fun a h =>
      ⟨hs h, Nat.pos_of_ne_zero (ne_of_mem_of_not_mem (hs h) h0), (hm h).trans hx⟩⟩

theorem K {u v : ℕ → ℝ} (hu : ∀ᶠ x in atTop, 1 ≤ u x) (hv : ∀ᶠ x in atTop, 4 / 3 ≤ v x)
    (hp : Tendsto (fun x => u x * v x) atTop (𝓝 2)) (hq : Tendsto (fun x => (u x - 1) * (v x - 1)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 1) ∧ Tendsto v atTop (𝓝 2) := by
  have h : Tendsto u atTop (𝓝 1) := by
    simpa using (squeeze_zero' (hu.mono fun x h => sub_nonneg.2 h) ((hu.and hv).mono fun x h =>
      (by nlinarith : u x - 1 ≤ 3 * ((u x - 1) * (v x - 1)))) (by simpa using hq.const_mul 3)).add_const 1
  exact ⟨h, by simpa using (hp.div h one_ne_zero).congr' (hu.mono fun x k => mul_div_cancel_left₀ _ (one_pos.trans_le k).ne')⟩

theorem R (a b : ℕ → ℝ) (N : ℝ) (h1 : ∀ x, a x ≤ a (x + 1) ∧ a (x + 1) ≤ a x + 1)
    (h2 : Monotone b) (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hf : Tendsto (fun x : ℕ => a x * b x / x) atTop (𝓝 1))
    (hS : ∀ x : ℕ, 2 * x ≤ N + a x * b (2 * x) + (a (2 * x) - a x) * b x) :
    (Tendsto (fun x => a (2 * x) / a x) atTop (𝓝 1) ∧ Tendsto (fun x => b (2 * x) / b x) atTop (𝓝 2)) ∨
    (Tendsto (fun x => b (2 * x) / b x) atTop (𝓝 1) ∧ Tendsto (fun x => a (2 * x) / a x) atTop (𝓝 2)) := by
  have P := (ha.eventually_gt_atTop 0).and ((hb.eventually_gt_atTop 0).and (eventually_gt_atTop 0))
  have U : ∀ᶠ x in atTop, 1 ≤ a (2 * x) / a x ∧ 1 ≤ b (2 * x) / b x :=
    P.mono fun x ⟨h, k, _⟩ => ⟨(one_le_div h).2 (monotone_nat_of_le_succ (fun x => (h1 x).1) (by omega)),
      (one_le_div k).2 (h2 (by omega))⟩
  have hp : Tendsto (fun x => a (2 * x) / a x * (b (2 * x) / b x)) atTop (𝓝 (2 * 1 / 1)) :=
    (((hf.comp (tendsto_id.const_mul_atTop' two_pos)).const_mul 2).div hf one_ne_zero).congr'
      (P.mono fun x ⟨h, k, l⟩ => by simp; field_simp)
  have hg : Tendsto (fun x : ℕ => (2 * x - N) / (a x * b x)) atTop (𝓝 ((2 - 0) / 1)) :=
    ((tendsto_const_nhds.sub ((tendsto_const_nhds (x := N)).div_atTop tendsto_natCast_atTop_atTop)).div
      hf one_ne_zero).congr' (P.mono fun x ⟨h, k, l⟩ => by simp; field_simp)
  rw [mul_one, div_one] at hp
  have hq := hp.sub hg
  rw [sub_zero, div_one, sub_self] at hq
  replace hq : Tendsto (fun x => (a (2 * x) / a x - 1) * (b (2 * x) / b x - 1)) atTop (𝓝 0) :=
    squeeze_zero' (U.mono fun x h => mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2)) (P.mono fun x ⟨h, k, l⟩ => by
      rw [div_sub_one h.ne', div_sub_one k.ne', div_mul_div_comm, div_mul_div_comm, ← sub_div,
        div_le_div_iff_of_pos_right (mul_pos h k)]
      linarith [hS x]) hq
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((U.and (ha.eventually_gt_atTop 12)).and ((hp.eventually
    (Ioo_mem_nhds (by norm_num : (19 / 10 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3))).and
    (hq.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 30)))))
  by_cases h : ∀ᶠ x in atTop, 4 / 3 ≤ a (2 * x) / a x
  · exact .inr (K (U.mono fun x h => h.2) h (by simpa only [mul_comm] using hp) (by simpa only [mul_comm] using hq))
  obtain ⟨Y, hY, h⟩ := frequently_atTop.1 (not_eventually.1 h) X
  have I : ∀ x ≥ Y, a (2 * x) / a x < 4 / 3 := fun x hx => by
    induction x, hx using Nat.le_induction with
    | base => exact not_le.1 h
    | succ n hn ih =>
      have := hX n (by omega)
      have := hX (n + 1) (by omega)
      rw [div_lt_iff₀ (by linarith)] at ih
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring] at *
      have : a (2 * n + 1 + 1) / a (n + 1) < 3 / 2 := by
        rw [div_lt_iff₀ (by linarith)]
        linarith [h1 n, h1 (2 * n), h1 (2 * n + 1)]
      nlinarith
  exact .inl (K (U.mono fun x h => h.1) (eventually_atTop.2 ⟨Y, fun x hx => by nlinarith [I x hx, hX x (by omega)]⟩) hp hq)

theorem OMA.solution : type_of% @Erdos785.erdos_785.variants.narkiewicz := by
  intro A B hA hB hA₀ hB₀ ⟨hN, hf⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hN
  have L (A : Set ℕ) (x) : (counting A x : ℝ) ≤ counting A (x + 1) ∧ (counting A (x + 1) : ℝ) ≤ counting A x + 1 := by
    have := E A x 1
    have := (ncard_inter_le_ncard_right A (Ioc x (x + 1))).trans_eq (ncard_Ioc_nat _ _)
    constructor <;> norm_cast <;> omega
  refine R _ _ N (L A) (monotone_nat_of_le_succ fun x => (L B x).1) (T hA hA₀) (T hB hB₀) hf fun x => ?_
  have C : x + x ≤ N + counting A x * counting B (x + x) + (A ∩ Ioc x (x + x)).ncard * counting B x := by
    have := ncard_le_ncard (show Iio (x + x) ⊆ Iio N ∪ (A ∩ Icc 1 x + B ∩ Icc 1 (x + x)) ∪ (A ∩ Ioc x (x + x) + B ∩ Icc 1 x)
      from fun n (h : n < x + x) => ?_) (((toFinite _).union ((toFinite _).add (toFinite _))).union ((toFinite _).add (toFinite _)))
    · grw [ncard_union_le, ncard_union_le] at this
      simpa [counting] using this.trans (add_le_add (Nat.add_le_add_left natCard_add_le _) natCard_add_le)
    · by_cases l : n < N
      · exact Or.inl (Or.inl l)
      obtain ⟨a, ha, b, hb, rfl⟩ := hN n (by omega)
      simp at h
      have := ne_of_mem_of_not_mem ha hA₀
      have := ne_of_mem_of_not_mem hb hB₀
      by_cases k : a ≤ x
      · exact Or.inl (Or.inr ⟨a, ⟨ha, by omega, k⟩, b, ⟨hb, by omega, by omega⟩, rfl⟩)
      · exact Or.inr ⟨a, ⟨ha, by omega, by omega⟩, b, ⟨hb, by omega, by omega⟩, rfl⟩
  rw [two_mul x, E A x x]
  rify at C
  push_cast
  linarith
