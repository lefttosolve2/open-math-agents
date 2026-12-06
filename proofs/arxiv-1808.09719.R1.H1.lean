import OMAReductions.R_arxiv_1808_09719_R1

/-!
Convergence of the sealed continued fractions in the Jimm algorithm.
Credit: @manolosake

For nonnegative tails at distance e, prepending any positive digit
reduces the distance of reciprocal fractions to at most e / (1 + e).
This gives uniform control of all extensions, even if the number of
steps between successive sealed digits is unbounded.
-/

open Filter OMA.S_arxiv_1808_09719

namespace JimmConvergence

private def PositiveWord (w : List ℕ) : Prop := ∀ a ∈ w, 1 ≤ a

private lemma positive_sealed (x : ℝ) (n : ℕ) :
    PositiveWord (convertedPrefix x n).1 ∧ 1 ≤ (convertedPrefix x n).2 := by
  induction n with
  | zero =>
    simp [convertedPrefix, PositiveWord, List.mem_replicate]
  | succ n ih =>
    obtain ⟨hw, hp⟩ := ih
    rw [convertedPrefix]
    generalize convertedPrefix x n = z at *
    obtain ⟨w, p⟩ := z
    simp only at hw hp ⊢
    split
    · exact ⟨hw, by omega⟩
    · refine ⟨?_, Nat.le_succ 1⟩
      intro a ha
      simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at ha
      rcases ha with (h | rfl) | ⟨_, rfl⟩
      · exact hw a h
      · exact hp
      · exact le_rfl

private lemma nested (x : ℝ) {n m : ℕ} (h : n ≤ m) :
    (convertedPrefix x n).1 <+: (convertedPrefix x m).1 := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k _ ih =>
    apply ih.trans
    rw [convertedPrefix]
    generalize convertedPrefix x k = z
    obtain ⟨w, p⟩ := z
    simp only
    split
    · exact List.prefix_refl _
    · exact ⟨_, List.append_assoc _ _ _ |>.symm⟩

private lemma cons_value (a : ℕ) (w : List ℕ) :
    finiteFraction (a :: w) = a + (finiteFraction w)⁻¹ := rfl

private lemma reciprocal_bounds (w : List ℕ) (hw : PositiveWord w) :
    0 ≤ (finiteFraction w)⁻¹ ∧ (finiteFraction w)⁻¹ ≤ 1 := by
  induction w with
  | nil => simp [finiteFraction]
  | cons a t ih =>
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast hw a (by simp)
    have ht := (ih (fun b h => hw b (List.mem_cons_of_mem _ h))).1
    rw [cons_value]
    exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩

private lemma gap_step {d x y k : ℝ} (hd : 1 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : |x - y| * k ≤ 1) :
    |(d + x)⁻¹ - (d + y)⁻¹| * (k + 1) ≤ 1 := by
  have hx' : 0 < d + x := by linarith
  have hy' : 0 < d + y := by linarith
  have hp := mul_pos hx' hy'
  have hprod : 1 + |x - y| ≤ (d + x) * (d + y) := by
    calc
      _ ≤ (1 + x) * (1 + y) := by
        rcases le_total y x with hxy | hxy
        · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
          nlinarith [mul_nonneg hx hy]
        · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
          nlinarith [mul_nonneg hx hy]
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by linarith) hx'.le
  have hid : (d + x)⁻¹ - (d + y)⁻¹ = (y - x) / ((d + x) * (d + y)) := by
    field_simp
    ring
  rw [hid, abs_div, abs_of_pos hp, abs_sub_comm, div_mul_eq_mul_div, div_le_iff₀ hp]
  linarith

private lemma extend_gap (w u : List ℕ) (hw : PositiveWord w) (hu : PositiveWord u) :
    |(finiteFraction (w ++ u))⁻¹ - (finiteFraction w)⁻¹| *
      ((w.length : ℝ) + 1) ≤ 1 := by
  induction w with
  | nil =>
    obtain ⟨h0, h1⟩ := reciprocal_bounds u hu
    rw [List.nil_append, show finiteFraction [] = 0 from rfl]
    simpa [abs_of_nonneg h0] using h1
  | cons a t ih =>
    have ht : PositiveWord t := fun b h => hw b (List.mem_cons_of_mem _ h)
    have htu : PositiveWord (t ++ u) := by
      intro b hb
      exact (List.mem_append.mp hb).elim (ht b) (hu b)
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast hw a (by simp)
    rw [List.cons_append, cons_value, cons_value, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact gap_step ha (reciprocal_bounds _ htu).1 (reciprocal_bounds _ ht).1 (ih ht)

private noncomputable def value (rev : Bool) (w : List ℕ) : ℝ :=
  if rev then (finiteFraction w)⁻¹ else finiteFraction w

private lemma word_bound (rev : Bool) (w u : List ℕ) (hw : PositiveWord w)
    (hu : PositiveWord u) :
    |value rev (w ++ u) - value rev w| * (w.length : ℝ) ≤ 1 := by
  cases rev with
  | true =>
    change |(finiteFraction (w ++ u))⁻¹ - (finiteFraction w)⁻¹| * _ ≤ _
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (abs_nonneg _)) (extend_gap w u hw hu)
  | false =>
    cases w with
    | nil => simp
    | cons a t =>
      change |finiteFraction ((a :: t) ++ u) - finiteFraction (a :: t)| * _ ≤ _
      rw [List.cons_append, cons_value, cons_value, add_sub_add_left_eq_sub,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      exact extend_gap t u (fun b h => hw b (List.mem_cons_of_mem _ h)) hu

private lemma prefix_limit (rev : Bool) (w : ℕ → List ℕ)
    (hw : ∀ n, PositiveWord (w n)) (hn : ∀ n m, n ≤ m → w n <+: w m) :
    ∃ y : ℝ, Tendsto (fun n => value rev (w n)) atTop (nhds y) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  by_cases bounded : ∃ k, ∀ n, (w n).length ≤ k
  · obtain ⟨k, hk⟩ := bounded
    let s := Set.range (fun n => (w n).length)
    have hs : BddAbove s := ⟨k, by rintro _ ⟨n, rfl⟩; exact hk n⟩
    obtain ⟨N, hN⟩ := Nat.sSup_mem (Set.range_nonempty (fun n => (w n).length)) hs
    refine ⟨N, ?_⟩
    intro m hm
    obtain ⟨u, hu⟩ := hn N m hm
    have hle : (w m).length ≤ sSup s := le_csSup hs ⟨m, rfl⟩
    change (w N).length = sSup s at hN
    rw [← hu, List.length_append, ← hN] at hle
    have hu0 : u = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [← hu, hu0, List.append_nil, dist_self]
    exact hε
  · push Not at bounded
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    obtain ⟨N, hN⟩ := bounded K
    have hlen : 1 < (w N).length * ε :=
      (div_lt_iff₀ hε).mp (hK.trans (by exact_mod_cast hN))
    refine ⟨N, ?_⟩
    intro m hm
    obtain ⟨u, hu⟩ := hn N m hm
    have hpos : PositiveWord u := by
      intro b hb
      apply hw m
      rw [← hu]
      exact List.mem_append_right _ hb
    rw [Real.dist_eq, ← hu]
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α := ℝ) (w N).length)
    exact (word_bound rev _ _ (hw N) hpos).trans_lt (by rwa [mul_comm ε])

private lemma jimm_limit (x : ℝ) : ∃ y : ℝ, Tendsto (jimmApproximation x) atTop (nhds y) := by
  have lim (a : ℝ) (rev : Bool) := prefix_limit rev (fun n => (convertedPrefix a n).1)
    (fun n => (positive_sealed a n).1) (fun _ _ h => nested a h)
  by_cases h : |x| < 1
  · by_cases g : x < 0
    · obtain ⟨y, hy⟩ := lim |x|⁻¹ false
      exact ⟨-y, by unfold jimmApproximation; simpa [h, g, value] using hy.neg⟩
    · obtain ⟨y, hy⟩ := lim |x|⁻¹ true
      exact ⟨y, by unfold jimmApproximation; simpa [h, g, value] using hy⟩
  · by_cases g : x < 0
    · obtain ⟨y, hy⟩ := lim |x| true
      exact ⟨-y, by unfold jimmApproximation; simpa [h, g, value] using hy.neg⟩
    · obtain ⟨y, hy⟩ := lim |x| false
      exact ⟨y, by unfold jimmApproximation; simpa [h, g, value] using hy⟩

end JimmConvergence

theorem OMA.solution : OMA.R_arxiv_1808_09719_R1.H1 := by
  intro x _ _
  exact JimmConvergence.jimm_limit x
