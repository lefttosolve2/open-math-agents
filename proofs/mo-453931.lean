import OMAStatements.S_mo_453931

open Polynomial Filter Topology

namespace OMA.P_mo_453931

/-- Two `Antitone` functions `Fin n → ℝ` with equal multiset of values are equal. -/
private lemma antitone_eq_of_map_univ_eq {n : ℕ} {a b : Fin n → ℝ}
    (ha : Antitone a) (hb : Antitone b)
    (hmap : Multiset.map a (Finset.univ.val) = Multiset.map b (Finset.univ.val)) :
    a = b := by
  -- Prove by strong induction on `i : Fin n`, comparing counts of elements `≥ x`.
  funext i
  by_contra hne
  have hcount : ∀ x : ℝ, (Finset.univ.filter (fun j : Fin n => x ≤ a j)).card =
      (Finset.univ.filter (fun j : Fin n => x ≤ b j)).card := by
    intro x
    have h1 : (Finset.univ.filter (fun j : Fin n => x ≤ a j)).card =
        (Multiset.map a Finset.univ.val).countP (fun y => x ≤ y) := by
      rw [Multiset.countP_map]
      rfl
    have h2 : (Finset.univ.filter (fun j : Fin n => x ≤ b j)).card =
        (Multiset.map b Finset.univ.val).countP (fun y => x ≤ y) := by
      rw [Multiset.countP_map]
      rfl
    rw [h1, h2, hmap]
  -- Pick the least `i` where `a i ≠ b i`!
  have hex : ∃ k : ℕ, ∃ hk : k < n, a ⟨k, hk⟩ ≠ b ⟨k, hk⟩ := ⟨i.val, i.isLt, hne⟩
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  obtain ⟨hk_lt, hk_ne⟩ := hk_spec
  have hprev : ∀ j : Fin n, j.val < k → a j = b j := by
    intro j hj
    by_contra h
    exact Nat.find_min hex hj ⟨j.isLt, h⟩
  -- WLOG `b ⟨k, hk_lt⟩ < a ⟨k, hk_lt⟩` or vice versa.
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · -- `a k < b k`: count how many indices have value `≥ b k`.
    let x := b ⟨k, hk_lt⟩
    have hge_b : ∀ j : Fin n, j.val ≤ k → x ≤ b j := fun j hj => hb (Fin.mk_le_mk.mpr hj)
    have hlt_a : ∀ j : Fin n, k ≤ j.val → a j < x := fun j hj =>
      lt_of_le_of_lt (ha (Fin.mk_le_mk.mpr hj)) hlt
    have hsub_a : Finset.univ.filter (fun j : Fin n => x ≤ a j) ⊆
        Finset.univ.filter (fun j : Fin n => j.val < k) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      push_neg at hge
      linarith [hlt_a j hge]
    have hsub_b : Finset.univ.filter (fun j : Fin n => j.val ≤ k) ⊆
        Finset.univ.filter (fun j : Fin n => x ≤ b j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hge_b j hj
    have hcard_lt : (Finset.univ.filter (fun j : Fin n => j.val < k)).card <
        (Finset.univ.filter (fun j : Fin n => j.val ≤ k)).card := by
      refine Finset.card_lt_card ⟨fun j hj => ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
      · intro hsup
        have hmem : (⟨k, hk_lt⟩ : Fin n) ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k) := by
          simp
        have := hsup hmem
        simp at this
    have hle1 := Finset.card_le_card hsub_a
    have hle2 := Finset.card_le_card hsub_b
    have heq := hcount x
    omega
  · -- `b k < a k`: symmetric.
    let x := a ⟨k, hk_lt⟩
    have hge_a : ∀ j : Fin n, j.val ≤ k → x ≤ a j := fun j hj => ha (Fin.mk_le_mk.mpr hj)
    have hlt_b : ∀ j : Fin n, k ≤ j.val → b j < x := fun j hj =>
      lt_of_le_of_lt (hb (Fin.mk_le_mk.mpr hj)) hgt
    have hsub_b : Finset.univ.filter (fun j : Fin n => x ≤ b j) ⊆
        Finset.univ.filter (fun j : Fin n => j.val < k) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      push_neg at hge
      linarith [hlt_b j hge]
    have hsub_a : Finset.univ.filter (fun j : Fin n => j.val ≤ k) ⊆
        Finset.univ.filter (fun j : Fin n => x ≤ a j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hge_a j hj
    have hcard_lt : (Finset.univ.filter (fun j : Fin n => j.val < k)).card <
        (Finset.univ.filter (fun j : Fin n => j.val ≤ k)).card := by
      refine Finset.card_lt_card ⟨fun j hj => ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
      · intro hsup
        have hmem : (⟨k, hk_lt⟩ : Fin n) ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k) := by
          simp
        have := hsup hmem
        simp at this
    have hle1 := Finset.card_le_card hsub_b
    have hle2 := Finset.card_le_card hsub_a
    have heq := hcount x
    omega

/-- Pigeonhole root bound for a monic real-rooted polynomial of degree `n` evaluated at `0, 2, ..., 2n`. -/
private lemma root_abs_le_sum_eval {n : ℕ} {q : ℂ[X]} {r : Fin n → ℝ}
    (hq : q = ∏ i : Fin n, (X - C (r i : ℂ))) (i₀ : Fin n) :
    |r i₀| ≤ 2 * (n : ℝ) + ∑ k ∈ Finset.range (n + 1), ‖q.eval ((2 * k : ℕ) : ℂ)‖ := by
  -- Find `k ∈ range (n + 1)` whose open interval `(2k - 1, 2k + 1)` contains no root `r i`.
  let bad : Finset ℕ := (Finset.range (n + 1)).filter (fun k => ∃ i : Fin n, |r i - 2 * (k : ℝ)| < 1)
  have hbad_card : bad.card ≤ n := by
    have hchoose : ∀ k ∈ bad, ∃ i : Fin n, |r i - 2 * (k : ℝ)| < 1 := fun k hk =>
      (Finset.mem_filter.mp hk).2
    let f : ↥bad → Fin n := fun k => Classical.choose (hchoose k.1 k.2)
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ heq
      have h1 := Classical.choose_spec (hchoose k₁.1 k₁.2)
      have h2 := Classical.choose_spec (hchoose k₂.1 k₂.2)
      rw [show Classical.choose (hchoose k₁.1 k₁.2) = Classical.choose (hchoose k₂.1 k₂.2) from heq] at h1
      have hdiff : |(2 * (k₁.1 : ℝ)) - 2 * (k₂.1 : ℝ)| < 2 := by
        have htri := abs_sub_le (2 * (k₁.1 : ℝ)) (r (f k₂)) (2 * (k₂.1 : ℝ))
        rw [abs_sub_comm (2 * (k₁.1 : ℝ)) (r (f k₂))] at htri
        linarith
      have hk_eq : k₁.1 = k₂.1 := by
        by_contra hne
        have hge : (1 : ℝ) ≤ |(k₁.1 : ℝ) - (k₂.1 : ℝ)| := by
          rcases lt_or_gt_of_ne hne with h | h
          · have : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast h
            rw [abs_of_neg (by linarith)]; linarith
          · have : (k₂.1 : ℝ) + 1 ≤ (k₁.1 : ℝ) := by exact_mod_cast h
            rw [abs_of_pos (by linarith)]; linarith
        have : |(2 * (k₁.1 : ℝ)) - 2 * (k₂.1 : ℝ)| = 2 * |(k₁.1 : ℝ) - (k₂.1 : ℝ)| := by
          rw [← mul_sub, abs_mul, abs_of_pos two_pos]
        linarith
      exact Subtype.ext hk_eq
    have hle := Fintype.card_le_of_injective f hf_inj
    simpa using hle
  have hex_good : ∃ k ∈ Finset.range (n + 1), ∀ i : Fin n, 1 ≤ |r i - 2 * (k : ℝ)| := by
    by_contra hall
    push_neg at hall
    have hsub : Finset.range (n + 1) ⊆ bad := fun k hk => Finset.mem_filter.mpr ⟨hk, hall k hk⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega
  obtain ⟨k, hk_mem, hk_good⟩ := hex_good
  have hnorm_eval : ‖q.eval ((2 * k : ℕ) : ℂ)‖ = ∏ i : Fin n, |2 * (k : ℝ) - r i| := by
    rw [hq, eval_prod, norm_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [eval_sub, eval_X, eval_C]
    have : (((2 * k : ℕ) : ℂ) - (r i : ℂ)) = ((2 * (k : ℝ) - r i : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have hprod_ge : |2 * (k : ℝ) - r i₀| ≤ ∏ i : Fin n, |2 * (k : ℝ) - r i| := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest : ∀ s : Finset (Fin n), 1 ≤ ∏ i ∈ s, |2 * (k : ℝ) - r i| := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons]
        have ha1 : 1 ≤ |2 * (k : ℝ) - r a| := by rw [abs_sub_comm]; exact hk_good a
        nlinarith
    have hrest' := hrest (Finset.univ.erase i₀)
    nlinarith [abs_nonneg (2 * (k : ℝ) - r i₀)]
  have hle_sum : ‖q.eval ((2 * k : ℕ) : ℂ)‖ ≤
      ∑ j ∈ Finset.range (n + 1), ‖q.eval ((2 * j : ℕ) : ℂ)‖ :=
    Finset.single_le_sum (f := fun j => ‖q.eval ((2 * j : ℕ) : ℂ)‖)
      (fun _ _ => norm_nonneg _) hk_mem
  have hk_le : (k : ℝ) ≤ (n : ℝ) := by
    have : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    exact_mod_cast this
  have htri : |r i₀| ≤ |2 * (k : ℝ) - r i₀| + 2 * (k : ℝ) := by
    have := abs_sub_le (r i₀) (2 * (k : ℝ)) 0
    rw [sub_zero, sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)),
      abs_sub_comm (r i₀) (2 * (k : ℝ))] at this
    linarith
  linarith

/-- Sort any `r : Fin n → ℝ` into an `Antitone` tuple with the same multiset. -/
private lemma exists_antitone_perm {n : ℕ} (r : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (r ∘ σ) := by
  let r' : Fin n → ℝᵒᵈ := fun i => OrderDual.toDual (r i)
  refine ⟨Tuple.sort r', ?_⟩
  intro i j hij
  exact Tuple.monotone_sort r' hij

private lemma part1 (T : Type) [TopologicalSpace T] (n : ℕ)
    (p : T → ℂ[X]) (hp_cont : ∀ w : ℂ, Continuous (fun t => (p t).eval w))
    (hp_roots : ∀ t, ∃ r : Fin n → ℝ, p t = ∏ i, (X - C (r i : ℂ))) :
    ∃ r : T → Fin n → ℝ, Continuous r ∧
      (∀ t, Antitone (r t)) ∧ ∀ t, p t = ∏ i, (X - C (r t i : ℂ)) := by
  have hex : ∀ t : T, ∃ r : Fin n → ℝ, Antitone r ∧ p t = ∏ i, (X - C (r i : ℂ)) := by
    intro t
    obtain ⟨r₀, hr₀⟩ := hp_roots t
    obtain ⟨σ, hσ⟩ := exists_antitone_perm r₀
    refine ⟨r₀ ∘ σ, hσ, ?_⟩
    rw [hr₀]
    exact (Equiv.prod_comp σ (fun i => X - C (r₀ i : ℂ))).symm
  choose r hr_anti hr_eq using hex
  refine ⟨r, ?_, hr_anti, hr_eq⟩
  rw [continuous_iff_continuousAt]
  intro t₀
  -- Show `ContinuousAt r t₀` via ultrafilters: any ultrafilter `u ≤ 𝓝 t₀` has `u.map r → r t₀`.
  rw [ContinuousAt, tendsto_iff_forall_eventually_mem]
  intro s hs
  by_contra hnot
  -- Build an ultrafilter `u ≤ 𝓝 t₀` concentrated on `r ⁻¹' sᶜ`.
  let l : Filter T := 𝓝 t₀ ⊓ 𝓟 (r ⁻¹' sᶜ)
  have hl_neBot : l.NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : U ⊆ r ⁻¹' s := by
      intro t ht
      by_contra hns
      have : t ∈ U ∩ (r ⁻¹' sᶜ) := ⟨ht, hns⟩
      rw [hempty] at this
      exact this
    exact hnot (Filter.mem_of_superset hU hsub)
  let u : Ultrafilter T := Ultrafilter.of l
  have hu_nhds : (u : Filter T) ≤ 𝓝 t₀ := (Ultrafilter.of_le l).trans inf_le_left
  have hu_not_s : ∀ᶠ t in (u : Filter T), r t ∉ s :=
    (Ultrafilter.of_le l) (mem_inf_of_right (mem_principal_self _))
  -- Continuous bound `B t = 2n + ∑_{k=0}^n ‖(p t).eval (2k)‖` bounds `|r t i|` near `t₀`.
  let B : T → ℝ := fun t => 2 * (n : ℝ) + ∑ k ∈ Finset.range (n + 1), ‖(p t).eval ((2 * k : ℕ) : ℂ)‖
  have hB_cont : Continuous B := by
    refine continuous_const.add (continuous_finset_sum _ fun k _ => ?_)
    exact (hp_cont ((2 * k : ℕ) : ℂ)).norm
  let R : ℝ := B t₀ + 1
  have hB_ev : ∀ᶠ t in (u : Filter T), B t ≤ R := by
    have hmem : {t : T | B t < R} ∈ 𝓝 t₀ :=
      (isOpen_lt hB_cont continuous_const).mem_nhds (show B t₀ < B t₀ + 1 by linarith)
    exact Filter.mem_of_superset (hu_nhds hmem) (fun t (ht : B t < R) => le_of_lt ht)
  let box : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-R) R)
  have hbox_comp : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hmem_box : ∀ᶠ t in (u : Filter T), r t ∈ box := by
    filter_upwards [hB_ev] with t ht
    intro i _
    have h1 := root_abs_le_sum_eval (hr_eq t) i
    exact abs_le.mp (le_trans h1 ht)
  obtain ⟨rlim, _, hrlim_tendsto⟩ :=
    hbox_comp.ultrafilter_le_nhds (u.map r) (Filter.le_principal_iff.mpr hmem_box)
  -- `rlim` is `Antitone` as the pointwise limit of `Antitone` tuples `r t`.
  have hrlim_anti : Antitone rlim := by
    intro i j hij
    have hi : Tendsto (fun t => r t i) (u : Filter T) (𝓝 (rlim i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hrlim_tendsto
    have hj : Tendsto (fun t => r t j) (u : Filter T) (𝓝 (rlim j)) :=
      (continuous_apply j).continuousAt.tendsto.comp hrlim_tendsto
    exact le_of_tendsto_of_tendsto hj hi (Filter.Eventually.of_forall fun t => hr_anti t hij)
  -- Both `∏ (X - rlim i)` and `p t₀ = ∏ (X - r t₀ i)` agree at every `w : ℂ`, so they are equal!
  have hpoly_eq : (∏ i : Fin n, (X - C (rlim i : ℂ))) = ∏ i : Fin n, (X - C (r t₀ i : ℂ)) := by
    apply Polynomial.funext
    intro w
    have h1 : Tendsto (fun t => (p t).eval w) (u : Filter T) (𝓝 ((p t₀).eval w)) :=
      ((hp_cont w).tendsto t₀).mono_left hu_nhds
    have h2 : Tendsto (fun t => (p t).eval w) (u : Filter T)
        (𝓝 (∏ i : Fin n, (w - (rlim i : ℂ)))) := by
      have hprod : Tendsto (fun t => ∏ i : Fin n, (w - (r t i : ℂ)))
          (u : Filter T) (𝓝 (∏ i : Fin n, (w - (rlim i : ℂ)))) := by
        refine tendsto_finset_prod _ fun i _ => ?_
        have hi : Tendsto (fun t => r t i) (u : Filter T) (𝓝 (rlim i)) :=
          (continuous_apply i).continuousAt.tendsto.comp hrlim_tendsto
        exact tendsto_const_nhds.sub ((Complex.continuous_ofReal.tendsto (rlim i)).comp hi)
      refine hprod.congr fun t => ?_
      rw [hr_eq t, eval_prod]
      refine Finset.prod_congr rfl fun i _ => by simp
    have heq := tendsto_nhds_unique h2 h1
    rw [hr_eq t₀, eval_prod] at heq
    simp only [eval_sub, eval_X, eval_C] at heq
    simp only [eval_prod, eval_sub, eval_X, eval_C]
    exact heq
  -- Equal products of linear factors over `ℂ` have equal root multisets.
  have hroots_C : Multiset.map (fun i : Fin n => (rlim i : ℂ)) Finset.univ.val =
      Multiset.map (fun i : Fin n => (r t₀ i : ℂ)) Finset.univ.val := by
    have hprod_roots : ∀ f : Fin n → ℂ,
        (∏ i : Fin n, (X - C (f i))).roots = Multiset.map f Finset.univ.val := by
      intro f
      have h1 : (∏ i : Fin n, (X - C (f i))) =
          (Multiset.map (fun z : ℂ => X - C z) (Multiset.map f Finset.univ.val)).prod := by
        rw [Multiset.map_map]
        rfl
      rw [h1, Polynomial.roots_multiset_prod_X_sub_C]
    have h := congrArg Polynomial.roots hpoly_eq
    rwa [hprod_roots, hprod_roots] at h
  have hroots_R : Multiset.map rlim Finset.univ.val = Multiset.map (r t₀) Finset.univ.val := by
    have h := congrArg (Multiset.map Complex.re) hroots_C
    simpa [Multiset.map_map, Function.comp_def] using h
  have heq_r : rlim = r t₀ := antitone_eq_of_map_univ_eq hrlim_anti (hr_anti t₀) hroots_R
  rw [heq_r] at hrlim_tendsto
  have hu_in_s : ∀ᶠ t in (u : Filter T), r t ∈ s := hrlim_tendsto hs
  obtain ⟨t, ht1, ht2⟩ := (hu_in_s.and hu_not_s).exists
  exact ht2 ht1

theorem solution : type_of% @OMA.S_mo_453931.main := by
  intro T _ n
  refine ⟨part1 T n, ?_⟩
  intro a ha_cont ha_herm
  refine part1 T n (fun t => (a t).charpoly) ?_ ?_
  · intro w
    have hcont_eval : Continuous (fun t => ((a t).charpoly).eval w) := by
      have heq : (fun t : T => ((a t).charpoly).eval w) =
          fun t => Matrix.det (Matrix.diagonal (fun _ : Fin n => w) - a t) := by
        ext t
        rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom,
          RingHom.map_det (Polynomial.evalRingHom w) (a t).charmatrix]
        congr 1; ext i j
        simp [Matrix.charmatrix, Matrix.diagonal_apply, Matrix.scalar_apply]
        split_ifs <;> simp
      rw [heq]
      refine Continuous.matrix_det ?_
      exact continuous_const.sub ha_cont
    exact hcont_eval
  · intro t
    refine ⟨(ha_herm t).eigenvalues, ?_⟩
    exact (ha_herm t).charpoly_eq

end OMA.P_mo_453931

theorem OMA.solution : type_of% @OMA.S_mo_453931.main :=
  OMA.P_mo_453931.solution
