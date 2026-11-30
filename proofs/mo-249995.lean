import OMAStatements.S_mo_249995

namespace Clustering249995

open Filter Topology Finset
abbrev Vertex (n : ℕ) := Fin n → Bool

def flip {n : ℕ} (v : Vertex n) (i : Fin n) : Vertex n :=
  Function.update v i (!(v i))

@[simp] lemma flip_at {n : ℕ} (v : Vertex n) (i : Fin n) : flip v i i = !(v i) := by
  simp [flip]

lemma flip_away {n : ℕ} (v : Vertex n) {i j : Fin n} (h : j ≠ i) :
    flip v i j = v j := by
  simp [flip, h]

@[simp] lemma flip_flip {n : ℕ} (v : Vertex n) (i : Fin n) : flip (flip v i) i = v := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [flip_away, h]

def mismatches {n : ℕ} (v w : Vertex n) : Finset (Fin n) :=
  univ.filter fun i => v i ≠ w i

noncomputable def point {n : ℕ} (a : ℝ) (v : Vertex n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => if v i then a else 0)

lemma dist_sq {n : ℕ} (a : ℝ) (v w : Vertex n) :
    dist (point a v) (point a w) ^ 2 = ((mismatches v w).card : ℝ) * a ^ 2 := by
  rw [EuclideanSpace.dist_eq]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  unfold mismatches
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  change dist (if v i then a else 0) (if w i then a else 0) ^ 2 =
    (if v i ≠ w i then a ^ 2 else 0)
  cases v i <;> cases w i <;> simp [Real.dist_eq, sq_abs]

lemma mismatches_flip {n : ℕ} (v : Vertex n) (i : Fin n) : mismatches v (flip v i) = {i} := by
  ext j
  by_cases h : j = i
  · subst j
    simp [mismatches]
  · simp [mismatches, h, flip_away _ h]

lemma cluster_bound {n : ℕ} {ι : Type*} [DecidableEq ι]
    {g : Vertex n → ι} (anchor : ι → Vertex n)
    (h : ∀ v, 4 * (mismatches v (anchor (g v))).card ≤ n) :
    2 * (univ.filter (fun e : Vertex n × Fin n => g e.1 = g (flip e.1 e.2))).card ≤
      Fintype.card (Vertex n) * n := by
  classical
  let inside := univ.filter (fun e : Vertex n × Fin n => g e.1 = g (flip e.1 e.2))
  let down := inside.filter fun e => e.1 e.2 ≠ anchor (g e.1) e.2
  let up := inside.filter fun e => e.1 e.2 = anchor (g e.1) e.2
  have heq : down.card = up.card := by
    apply Finset.card_bij (fun e _ => (flip e.1 e.2, e.2))
    · intro e he
      have hi := (mem_filter.mp he).1
      have hd := (mem_filter.mp he).2
      have hg := (mem_filter.mp hi).2
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa using hg.symm
      · change flip e.1 e.2 e.2 = anchor (g (flip e.1 e.2)) e.2
        rw [← hg, flip_at]
        change e.1 e.2 ≠ anchor (g e.1) e.2 at hd
        cases h₁ : e.1 e.2 <;> cases h₂ : anchor (g e.1) e.2 <;> simp_all
    · rintro ⟨v,i⟩ _ ⟨w,j⟩ _ e
      change (flip v i, i) = (flip w j, j) at e
      injection e with e₁ e₂
      subst j
      exact Prod.ext (by simpa using congrArg (fun x => flip x i) e₁) rfl
    · rintro ⟨v,i⟩ he
      have hg := (mem_filter.mp (mem_filter.mp he).1).2
      have hu := (mem_filter.mp he).2
      refine ⟨(flip v i, i), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
      · simpa using hg.symm
      · change flip v i i ≠ anchor (g (flip v i)) i
        rw [← hg, flip_at, ← hu]
        change (!(v i)) ≠ v i
        cases v i <;> decide
      · simp
  have hsum : down.card + up.card = inside.card := by
    simpa [down, up] using
      (Finset.card_filter_add_card_filter_not
        (s := inside) (fun e => e.1 e.2 ≠ anchor (g e.1) e.2))
  let moves := fun v => mismatches v (anchor (g v))
  have hsub : down ⊆ (univ.sigma moves).map (Equiv.sigmaEquivProd _ _).toEmbedding := by
    intro e he
    have hd := (mem_filter.mp he).2
    apply Finset.mem_map.mpr
    exact ⟨⟨e.1, e.2⟩, by simp [moves, mismatches, hd], rfl⟩
  have hcard : down.card ≤ ∑ v, (moves v).card := by
    simpa using card_le_card hsub
  have htotal : 4 * (∑ v, (moves v).card) ≤ Fintype.card (Vertex n) * n := by
    rw [Finset.mul_sum]
    simpa using (Finset.sum_le_sum (fun v (_ : v ∈ (univ : Finset (Vertex n))) => h v))
  change 2 * inside.card ≤ _
  omega


noncomputable def edgeMass (n : ℕ) : ℝ := 1 / (Fintype.card (Vertex n) * (n : ℝ))

noncomputable def law {n : ℕ} (v w : Vertex n) : ℝ :=
  ∑ i : Fin n, if flip v i = w then edgeMass n else 0

lemma law_sum {n : ℕ} (T : Vertex n → Vertex n → Prop) [∀ v w, Decidable (T v w)] :
    (∑ v, ∑ w, if T v w then law v w else 0) =
      ((univ.filter (fun e : Vertex n × Fin n => T e.1 (flip e.1 e.2))).card : ℝ) *
        edgeMass n := by
  classical
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  change (∑ w, if T v w then law v w else 0) =
    ∑ i, if T v (flip v i) then edgeMass n else 0
  unfold law
  calc
    _ = ∑ w, ∑ i : Fin n, if flip v i = w then (if T v w then edgeMass n else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : T v w <;> simp [hw]
    _ = _ := by
      rw [Finset.sum_comm]
      simp

lemma distance_flip {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (v : Vertex n) (i : Fin n) :
    dist (point a v) (point a (flip v i)) = a := by
  have h := dist_sq a v (flip v i)
  rw [mismatches_flip] at h
  simp at h
  nlinarith [dist_nonneg (x := point a v) (y := point a (flip v i))]

end Clustering249995

open Filter Topology Finset Clustering249995

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249995.main) := by
  classical
  rintro ⟨radius, cut, hr, hc, hgroups⟩
  obtain ⟨ηr, hηr, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp hr (1/4) (by norm_num)
  obtain ⟨ηc, hηc, hc⟩ := Metric.tendsto_nhdsWithin_nhds.mp hc (1/2) (by norm_num)
  let η := min ηr ηc
  have hη : 0 < η := lt_min hηr hηc
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / η) ^ 2)
  have hnpos : 0 < (n : ℝ) := lt_of_le_of_lt (sq_nonneg _) hn
  let a : ℝ := 1 / (2 * Real.sqrt n)
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hsquare : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt hnpos.le
  have ha : 0 < a := by dsimp [a]; positivity
  have haη : a < η := by
    have hs : 1 / η < Real.sqrt n := by nlinarith
    have hh := (div_lt_iff₀ hη).mp hs
    dsimp [a]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith
  have hrad : radius a < 1/4 := by
    have h := hr (show a ∈ Set.Ioi (0 : ℝ) from ha)
      (by simpa [Real.dist_eq, abs_of_pos ha] using haη.trans_le (min_le_left ηr ηc))
    exact lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using h)
  have hcut : cut a < 1/2 := by
    have h := hc (show a ∈ Set.Ioi (0 : ℝ) from ha)
      (by simpa [Real.dist_eq, abs_of_pos ha] using haη.trans_le (min_le_right ηr ηc))
    exact lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using h)
  have han : (n : ℝ) * a ^ 2 = 1/4 := by
    rw [← hsquare]
    dsimp [a]
    field_simp; ring
  have hdist (v w : Vertex n) : dist (point a v) (point a w) < 1 := by
    have hcard : ((mismatches v w).card : ℝ) ≤ n := by
      exact_mod_cast (show (mismatches v w).card ≤ n by simpa using (Finset.card_le_univ (mismatches v w)))
    have hb := mul_le_mul_of_nonneg_right hcard (sq_nonneg a)
    rw [han, ← dist_sq] at hb
    nlinarith
  have hden : 0 < (Fintype.card (Vertex n) : ℝ) * n := by positivity
  have hmass : (∑ v : Vertex n, ∑ w : Vertex n, law v w) = 1 := by
    have h := law_sum (n := n) (fun _ _ => True)
    simp only [if_true, Finset.filter_true, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul, edgeMass] at h
    rw [h]
    exact mul_one_div_cancel hden.ne' 
  have hfar : (∑ v : Vertex n, ∑ w : Vertex n,
      if a < dist (point a v) (point a w) then law v w else 0) = 0 := by
    rw [law_sum]
    simp [distance_flip ha.le]
  let e := Fintype.equivFin (Vertex n)
  have reindex (f : Vertex n → Vertex n → ℝ) :
      (∑ i, ∑ j, f (e.symm i) (e.symm j)) = ∑ v, ∑ w, f v w := by
    calc
      _ = ∑ i, ∑ w, f (e.symm i) w := by
        apply Finset.sum_congr rfl
        intro i _
        exact e.symm.sum_comp (f (e.symm i))
      _ = _ := e.symm.sum_comp (fun v => ∑ w, f v w)
  obtain ⟨group, hsmall, hcross⟩ := hgroups a ha n (Fintype.card (Vertex n))
    (fun i => point a (e.symm i)) (fun i j => law (e.symm i) (e.symm j))
    (fun i j => hdist _ _) (fun i j => by
      unfold law
      apply Finset.sum_nonneg
      intro k _
      split_ifs
      · exact one_div_nonneg.mpr hden.le
      · exact le_rfl)
    ((reindex law).trans hmass)
    (by
      rw [reindex (fun v w => if a < dist (point a v) (point a w) then law v w else 0), hfar]
      exact ha)
  let g := fun v => group (e v)
  let anchor := fun j => if hj : ∃ v, g v = j then hj.choose else fun _ => false
  have hanchor (v : Vertex n) : g (anchor (g v)) = g v := by
    have hv : ∃ w, g w = g v := ⟨v, rfl⟩
    simp only [anchor, dif_pos hv, hv.choose_spec]
  have hmismatch (v : Vertex n) : 4 * (mismatches v (anchor (g v))).card ≤ n := by
    have h := hsmall (e v) (e (anchor (g v))) (hanchor v).symm
    simp only [Equiv.symm_apply_apply] at h
    have hp := h.trans hrad
    have hp' : dist (point a v) (point a (anchor (g v))) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      nlinarith [dist_nonneg (x := point a v) (y := point a (anchor (g v)))]
    rw [dist_sq] at hp'
    have hb : (4 * ((mismatches v (anchor (g v))).card : ℝ)) * a ^ 2 ≤ n * a ^ 2 := by
      rw [han]
      linarith
    exact_mod_cast le_of_mul_le_mul_right hb (by positivity)
  have hcounts := cluster_bound anchor hmismatch
  have hinside : (∑ v : Vertex n, ∑ w : Vertex n, if g v = g w then law v w else 0) ≤ 1/2 := by
    rw [law_sum, edgeMass, ← div_eq_mul_one_div]
    apply (div_le_iff₀ hden).2
    have hcounts' : (2 : ℝ) *
        ((univ.filter (fun e : Vertex n × Fin n => g e.1 = g (flip e.1 e.2))).card : ℝ) ≤
        (Fintype.card (Vertex n) : ℝ) * n := by exact_mod_cast hcounts
    linarith
  have hsplit :
      (∑ v : Vertex n, ∑ w : Vertex n, if g v = g w then law v w else 0) +
        (∑ v : Vertex n, ∑ w : Vertex n, if g v ≠ g w then law v w else 0) = 1 := by
    rw [← hmass, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : g v = g w <;> simp [h]
  have hcross' :
      (∑ v : Vertex n, ∑ w : Vertex n, if g v ≠ g w then law v w else 0) < cut a := by
    rw [← reindex]
    simpa [g] using hcross
  linarith
