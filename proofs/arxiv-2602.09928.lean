import OMAStatements.S_arxiv_2602_09928

open OMA.S_arxiv_2602_09928

private theorem barrier_smooth {n m r : ℕ} {f : Phase n m → V n} {h : V n → ℝ}
    {β : ℝ} (hf : ContDiff ℝ (r+1 : ℕ) f) (hh : ContDiff ℝ (r+2 : ℕ) h)
    (i k : ℕ) (hi : i + k ≤ r+1) : ContDiff ℝ (k : ℕ) (barrier f h β i) := by
  induction i generalizing k with
  | zero =>
    exact (hh.of_le (by exact_mod_cast (show k ≤ r+2 by omega))).comp contDiff_fst
  | succ i ih =>
    have h1 := ih (k+1) (by omega)
    have h2 : ContDiff ℝ (k : ℕ) (fun z : Phase n m => (f z, (0 : V m))) :=
      (hf.of_le (by exact_mod_cast (show k ≤ r+1 by omega))).prodMk contDiff_const
    exact ((h1.fderiv_right (by simp)).clm_apply h2).add
      (contDiff_const.mul (ih k (by omega)))

private theorem barrier_nonneg {v : ℝ → ℝ} (c : ℝ) (h0 : 0 ≤ v 0)
    (hd : ∀ t ∈ Set.Ici (0 : ℝ), ∃ d, HasDerivWithinAt v d (Set.Ici 0) t ∧
      0 ≤ d + c * v t) : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ v t := by
  let d := fun t => derivWithin v (Set.Ici 0) t
  have hv (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) :
      HasDerivWithinAt v (d t) (Set.Ici 0) t ∧ 0 ≤ d t + c * v t := by
    obtain ⟨s, hs, hp⟩ := hd t ht
    have he : d t = s := hs.derivWithin (uniqueDiffOn_Ici 0 t ht)
    rw [he]
    exact ⟨hs,hp⟩
  let F := fun t => Real.exp (c*t) * v t
  have hF (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) :
      HasDerivWithinAt F (Real.exp (c*t) * (d t + c*v t)) (Set.Ici 0) t := by
    have he := (((hasDerivAt_id t).const_mul c).exp).hasDerivWithinAt (s := Set.Ici (0 : ℝ))
    have hh := he.mul (hv t ht).1
    change HasDerivWithinAt (fun x => Real.exp (c*x) * v x) _ _ _
    convert hh using 1 <;> first | rfl | (simp only [id_eq, mul_one]; ring)
  have hm : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      (fun x hx => (hF x hx).continuousWithinAt)
      (fun x hx => (hF x (interior_subset hx)).mono interior_subset)
    exact fun x hx => mul_nonneg (Real.exp_pos _).le (hv x (interior_subset hx)).2
  intro t ht
  have hvv := hm (show (0:ℝ) ∈ Set.Ici 0 from by simp) ht ht
  simp [F] at hvv
  exact nonneg_of_mul_nonneg_right (h0.trans hvv) (Real.exp_pos _)

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_09928.main := by
  intro n m r _ _ hr f h Φ b w β α γ ε hβ hα hγ hε
  dsimp only
  intro hf hh hb hΦ hw hne hreg hrel hbreg hfeas huniq z hsol hinit
  let H := barrier f h β
  have smooth (i : ℕ) (hi : i ≤ r) : Differentiable ℝ (H i) :=
    (barrier_smooth hf hh i 1 (by omega)).differentiable (by norm_num)
  have B : Differentiable ℝ (fun y : Phase n m => b y.2) :=
    (hb.differentiable (by norm_num)).comp differentiable_snd
  have bin : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ b (z t).2 := by
    apply barrier_nonneg α (hinit 0 (Nat.zero_le _)).1
    intro t ht
    obtain ⟨q, hz, hq, -⟩ := hsol t ht
    exact ⟨_, (B (z t)).hasFDerivAt.comp_hasDerivWithinAt t hz, hq.1⟩
  have top : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ H r (z t) := by
    apply barrier_nonneg γ (hinit r le_rfl).2
    intro t ht
    obtain ⟨q, hz, hq, -⟩ := hsol t ht
    exact ⟨_, (smooth r le_rfl (z t)).hasFDerivAt.comp_hasDerivWithinAt t hz, hq.2⟩
  have lower (i : ℕ) (hi : i < r)
      (hs : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ H (i+1) (z t)) :
      ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ H i (z t) := by
    apply barrier_nonneg β (hinit i hi.le).2
    intro t ht
    obtain ⟨q, hz, _, _⟩ := hsol t ht
    refine ⟨_, (smooth i hi.le (z t)).hasFDerivAt.comp_hasDerivWithinAt t hz, ?_⟩
    have he : (f (z t), q) = (f (z t), (0 : V m)) + ((0 : V n), q) := by simp
    rw [he, map_add, hrel (z t) ⟨bin t ht, top t ht⟩ i hi q, add_zero]
    exact hs t ht
  intro t ht i hi
  refine ⟨bin t ht, ?_⟩
  have step (k : ℕ) (hk : k ≤ r) : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ H (r-k) (z s) := by
    induction k with
    | zero => simpa using top
    | succ k ih =>
      apply lower _ (by omega)
      rw [show r-(k+1)+1 = r-k by omega]
      exact ih (by omega)
  simpa [Nat.sub_sub_self hi] using step (r-i) (Nat.sub_le ..) t ht
