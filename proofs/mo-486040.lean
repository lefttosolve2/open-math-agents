import OMAStatements.S_mo_486040

namespace OMA.Aux

open Set

variable {X : Type*}

def ext (s : List Bool) (z : ℕ → Bool) : ℕ → Bool :=
  fun n => if h : n < s.length then s[n] else z n

lemma ext_append (s : List Bool) (c : Bool) (z : ℕ → Bool) :
    ext (s ++ [c]) z = ext s (Function.update z s.length c) := by
  funext n
  unfold ext
  by_cases h1 : n < s.length
  · simp [h1, List.getElem_append_left, show n < s.length + 1 by omega]
  · by_cases h2 : n = s.length
    · subst h2; simp
    · have : ¬ n < s.length + 1 := by omega
      simp [h1, this, Function.update, h2]

lemma upd_const (s : List Bool) (c : Bool) :
    Function.update (fun _ : ℕ => c) s.length c = fun _ => c := by
  funext n; simp [Function.update]

def aP (f : (ℕ → Bool) → X) (s : List Bool) : X := f (ext s fun _ => false)
def bP (f : (ℕ → Bool) → X) (s : List Bool) : X := f (ext s fun _ => true)

lemma aP_append (f : (ℕ → Bool) → X) (s : List Bool) : aP f s = aP f (s ++ [false]) := by
  unfold aP; rw [ext_append, upd_const]

lemma bP_append (f : (ℕ → Bool) → X) (s : List Bool) : bP f s = bP f (s ++ [true]) := by
  unfold bP; rw [ext_append, upd_const]

variable [MetricSpace X]

noncomputable def P (f : (ℕ → Bool) → X) (geo : ∀ x y : X, Path x y) :
    ℕ → (s : List Bool) → Path (aP f s) (bP f s)
  | 0, _ => geo _ _
  | k+1, s => ((P f geo k (s ++ [false])).trans ((geo _ _).trans
      (P f geo k (s ++ [true])))).cast (aP_append f s) (bP_append f s)

def Osc (f : (ℕ → Bool) → X) (s : List Bool) (ε : ℝ) : Prop :=
  ∀ z w, dist (f (ext s z)) (f (ext s w)) ≤ ε

lemma Osc_append {f : (ℕ → Bool) → X} {s : List Bool} {ε : ℝ} (h : Osc f s ε) (c : Bool) :
    Osc f (s ++ [c]) ε := by
  intro z w; rw [ext_append, ext_append]; exact h _ _

lemma P_succ (f : (ℕ → Bool) → X) (geo : ∀ x y : X, Path x y) (k : ℕ) (s : List Bool) (t : unitInterval) :
    P f geo (k+1) s t = ((P f geo k (s ++ [false])).trans ((geo _ _).trans
      (P f geo k (s ++ [true])))) t := rfl

lemma P_inv (f : (ℕ → Bool) → X) (geo : ∀ x y : X, Path x y)
    (hgeo : ∀ x y t, dist (geo x y t) x ≤ dist x y) :
    ∀ k s ε, Osc f s ε → ∀ t, ∃ z, dist (P f geo k s t) (f (ext s z)) ≤ ε := by
  intro k
  induction k with
  | zero =>
    intro s ε h t
    exact ⟨fun _ => false, le_trans (hgeo _ _ t) (h _ _)⟩
  | succ k ih =>
    intro s ε h t
    rw [P_succ, Path.trans_apply]
    split_ifs with h1
    · obtain ⟨z, hz⟩ := ih (s ++ [false]) ε (Osc_append h false) ⟨2 * t, _⟩
      rw [ext_append] at hz
      exact ⟨_, hz⟩
    · rw [Path.trans_apply]
      split_ifs with h2
      · refine ⟨Function.update (fun _ => true) s.length false, ?_⟩
        have e1 : f (ext s (Function.update (fun _ => true) s.length false)) = bP f (s ++ [false]) := by
          simp only [bP, ext_append]
        have e2 : f (ext s (Function.update (fun _ => false) s.length true)) = aP f (s ++ [true]) := by
          simp only [aP, ext_append]
        rw [e1]
        refine le_trans (hgeo _ _ _) ?_
        have := h (Function.update (fun _ => true) s.length false)
          (Function.update (fun _ => false) s.length true)
        rwa [e1, e2] at this
      · obtain ⟨z, hz⟩ := ih (s ++ [true]) ε (Osc_append h true) _
        rw [ext_append] at hz
        exact ⟨_, hz⟩

lemma Osc_nonneg {f : (ℕ → Bool) → X} {s : List Bool} {ε : ℝ} (h : Osc f s ε) : 0 ≤ ε := by
  have := h (fun _ => false) (fun _ => false); simpa using this

lemma P_cauchy (f : (ℕ → Bool) → X) (geo : ∀ x y : X, Path x y)
    (hgeo : ∀ x y t, dist (geo x y t) x ≤ dist x y) :
    ∀ N s ε, (∀ u : List Bool, u.length = N → Osc f (s ++ u) ε) →
      ∀ k j t, dist (P f geo (N+k) s t) (P f geo (N+j) s t) ≤ 3 * ε := by
  intro N
  induction N with
  | zero =>
    intro s ε H k j t
    have hs : Osc f s ε := by simpa using H [] rfl
    obtain ⟨z1, h1⟩ := P_inv f geo hgeo (0+k) s ε hs t
    obtain ⟨z2, h2⟩ := P_inv f geo hgeo (0+j) s ε hs t
    have h3 := hs z1 z2
    calc _ ≤ dist (P f geo (0+k) s t) (f (ext s z1)) + dist (f (ext s z1)) (f (ext s z2))
          + dist (f (ext s z2)) (P f geo (0+j) s t) := dist_triangle4 _ _ _ _
      _ ≤ ε + ε + ε := by rw [dist_comm (f (ext s z2))]; gcongr
      _ = 3 * ε := by ring
  | succ N ih =>
    intro s ε H k j t
    have hε : 0 ≤ ε := Osc_nonneg (H (List.replicate (N+1) false) (by simp))
    have H0 : ∀ u : List Bool, u.length = N → Osc f ((s ++ [false]) ++ u) ε := by
      intro u hu; have := H (false :: u) (by simp [hu]); simpa using this
    have H1 : ∀ u : List Bool, u.length = N → Osc f ((s ++ [true]) ++ u) ε := by
      intro u hu; have := H (true :: u) (by simp [hu]); simpa using this
    rw [show N + 1 + k = (N + k) + 1 by omega, show N + 1 + j = (N + j) + 1 by omega,
      P_succ, P_succ, Path.trans_apply, Path.trans_apply]
    split_ifs with h1
    · exact ih _ ε H0 k j _
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs with h2
      · simp; linarith
      · exact ih _ ε H1 k j _

lemma P_pass (f : (ℕ → Bool) → X) (geo : ∀ x y : X, Path x y) :
    ∀ u s, ∃ t, ∀ k, P f geo (u.length + k) s t = aP f (s ++ u) := by
  intro u
  induction u with
  | nil => intro s; exact ⟨0, fun k => by simp⟩
  | cons c u ih =>
    intro s
    obtain ⟨t', ht'⟩ := ih (s ++ [c])
    have e : aP f (s ++ c :: u) = aP f ((s ++ [c]) ++ u) := by simp
    rw [e]
    cases c with
    | false =>
      refine ⟨⟨(t' : ℝ) / 2, by rw [Set.mem_Icc]; constructor <;> linarith [t'.2.1, t'.2.2]⟩, ?_⟩
      intro k
      rw [show (false :: u).length + k = (u.length + k) + 1 by simp; omega, P_succ,
        Path.trans_apply, dif_pos (by simp; linarith [t'.2.2])]
      rw [← ht' k]
      congr 1
      ext; simp; ring
    | true =>
      refine ⟨⟨(3 + (t' : ℝ)) / 4, by rw [Set.mem_Icc]; constructor <;> linarith [t'.2.1, t'.2.2]⟩, ?_⟩
      intro k
      rw [show (true :: u).length + k = (u.length + k) + 1 by simp; omega, P_succ,
        Path.trans_apply, dif_neg (by simp; linarith [t'.2.1]), Path.trans_apply]
      split_ifs with h2
      · have ht0 : (t' : ℝ) = 0 := by simp at h2; linarith [t'.2.1]
        have ht0' : t' = 0 := Subtype.ext ht0
        have h0 : P f geo (u.length + k) (s ++ [true]) t' = aP f (s ++ [true]) := by
          rw [ht0']; exact Path.source _
        rw [← ht' k, h0]
        convert Path.target (geo (bP f (s ++ [false])) (aP f (s ++ [true]))) using 2
        ext; simp [ht0]; norm_num
      · rw [← ht' k]
        congr 1
        ext; simp; ring

lemma modulus (f : (ℕ → Bool) → X) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ x y : ℕ → Bool, (∀ i < N, x i = y i) → dist (f x) (f y) < ε := by
  have hu := CompactSpace.uniformContinuous_of_continuous hf
  have hm := hu (Metric.dist_mem_uniformity hε)
  rw [Pi.uniformity] at hm
  obtain ⟨I, hI, V, hV, hU⟩ := Filter.mem_iInf.1 hm
  obtain ⟨N, hN⟩ := hI.bddAbove
  refine ⟨N+1, fun x y hxy => ?_⟩
  have : (x, y) ∈ ⋂ i, V i := by
    rw [Set.mem_iInter]; intro i
    obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.1 (hV i)
    apply hWV
    show (x i, y i) ∈ W
    rw [hxy i (Nat.lt_succ_of_le (hN i.2))]
    exact refl_mem_uniformity hW
  rw [← hU] at this; exact this

lemma ext_agree (u : List Bool) (z w : ℕ → Bool) : ∀ i < u.length, ext u z i = ext u w i := by
  intro i hi; simp [ext, hi]

theorem exists_surj_path [CompactSpace X] [Nonempty X] (geo : ∀ x y : X, Path x y)
    (hgeo : ∀ x y t, dist (geo x y t) x ≤ dist x y) :
    ∃ G : C(unitInterval, X), Function.Surjective G := by
  obtain ⟨f, hf, hsurj⟩ := exists_nat_bool_continuous_surjective_of_compact X
  let Gs : ℕ → C(unitInterval, X) := fun k => (P f geo k []).toContinuousMap
  have hGs : ∀ k t, Gs k t = P f geo k [] t := fun _ _ => rfl
  have hc : CauchySeq Gs := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := modulus f hf (ε/4) (by linarith)
    refine ⟨N, fun n hn => ?_⟩
    have H : ∀ u : List Bool, u.length = N → Osc f ([] ++ u) (ε/4) := by
      intro u hu z w
      exact (hN _ _ (fun i hi => ext_agree u z w i (by omega))).le
    have := P_cauchy f geo hgeo N [] (ε/4) H (n - N) 0
    have h2 : dist (Gs n) (Gs N) ≤ 3 * (ε/4) := by
      rw [ContinuousMap.dist_le (by linarith)]
      intro t
      have := this t
      rwa [Nat.add_sub_cancel' hn, Nat.add_zero] at this
    linarith
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hc
  have hpt : ∀ t, Filter.Tendsto (fun k => Gs k t) Filter.atTop (nhds (G t)) :=
    fun t => ((continuous_id.eval_const t).tendsto G).comp hG
  refine ⟨G, fun x => ?_⟩
  have hcl : IsClosed (range G) := (isCompact_range G.continuous).isClosed
  rw [← Set.mem_range, ← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨z, rfl⟩ := hsurj x
  obtain ⟨N, hN⟩ := modulus f hf ε hε
  set u := List.ofFn (fun i : Fin N => z i) with hu
  obtain ⟨t, ht⟩ := P_pass f geo u []
  have hGt : G t = aP f u := by
    have h1 := (Filter.tendsto_add_atTop_iff_nat u.length).2 (hpt t)
    have h2 : (fun k => Gs (k + u.length) t) = fun _ => aP f u := by
      funext k; rw [hGs, Nat.add_comm, ht k]; simp
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  refine ⟨G t, ⟨t, rfl⟩, ?_⟩
  rw [hGt]
  apply hN
  intro i hi
  have hi' : i < u.length := by simp [hu]; exact hi
  show z i = ext u (fun _ => false) i
  rw [show ext u (fun _ => false) i = u[i] from dif_pos hi']
  simp [hu]

end OMA.Aux

open OMA.S_mo_486040 in
theorem OMA.solution : type_of% @OMA.S_mo_486040.main := by
  intro X _ _ _ n hn hgeo_ex
  classical
  have hc0 : ∀ x y : X, ∃ c : unitInterval → X, IsConstantSpeedGeodesic x y c :=
    fun x y => (hgeo_ex x y).exists
  choose c hc using hc0
  have hcont : ∀ x y, Continuous (c x y) := by
    intro x y
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (dist x y)) fun s t => ?_).continuous
    rw [(hc x y).2.2 s t, Real.coe_toNNReal _ dist_nonneg, mul_comm]
  let geo : ∀ x y : X, Path x y := fun x y =>
    { toFun := c x y, continuous_toFun := hcont x y, source' := (hc x y).1, target' := (hc x y).2.1 }
  have hgeo : ∀ x y t, dist (geo x y t) x ≤ dist x y := by
    intro x y t
    have h := (hc x y).2.2 t 0
    rw [(hc x y).1] at h
    show dist (c x y t) x ≤ dist x y
    rw [h]
    have : dist t (0 : unitInterval) ≤ 1 := by
      rw [Subtype.dist_eq, Real.dist_eq]; simp [abs_of_nonneg t.2.1, t.2.2]
    exact mul_le_of_le_one_left dist_nonneg this
  by_cases h1 : n = 1
  · subst h1
    rw [if_pos rfl]
    have hw : ∀ w : stdSimplex ℝ (Fin 1), w = vertex 0 := by
      intro w
      apply Subtype.ext
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      have := w.2.2
      simp only [Fin.sum_univ_one] at this
      simp [vertex, this]
    constructor
    · rintro ⟨η, _, hv, m, tiles, _, hcov, _⟩
      refine Finite.of_surjective (fun j : Fin m => tiles j 0) fun a => ?_
      obtain ⟨j, w, hj⟩ := hcov a
      refine ⟨j, ?_⟩
      rw [← hj, hw w, hv]
    · intro hfin
      let e := Finite.equivFin X
      refine ⟨fun _ x => x 0, fun _ => uniformContinuous_const, fun x i => by
        rw [Subsingleton.elim i 0], Nat.card X, fun j _ => e.symm j,
        fun j => Function.injective_of_subsingleton _, fun a => ⟨e a, vertex 0, by simp⟩, ?_⟩
      intro j k _
      have hempty : {w : stdSimplex ℝ (Fin 1) | ∀ i, 0 < w.val i ∧ w.val i < 1} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_and,
          not_lt]
        refine ⟨0, fun _ => ?_⟩
        rw [hw w]; simp [vertex]
      rw [hempty, Set.image_empty]
      exact Set.empty_disjoint _
  · rw [if_neg h1]
    have hn2 : 1 < n := by omega
    constructor
    · rintro ⟨η, _, _, m, tiles, hinj, hcov, _⟩
      obtain ⟨j, _, _⟩ := hcov (Classical.arbitrary X)
      exact ⟨⟨tiles j, hinj j⟩⟩
    · rintro ⟨e⟩
      obtain ⟨G, hG⟩ := OMA.Aux.exists_surj_path geo hgeo
      let i0 : Fin n := ⟨0, hn⟩
      let i1 : Fin n := ⟨1, hn2⟩
      have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have he01 : e i1 ≠ e i0 := fun h => hi01 (e.injective h).symm
      let Gp : Path (G 0) (G 1) := { toContinuousMap := G, source' := rfl, target' := rfl }
      let H : Path (e i0) (e i1) := (geo (e i0) (G 0)).trans (Gp.trans (geo (G 1) (e i1)))
      have hH : Function.Surjective H := by
        intro y
        have : y ∈ Set.range H := by
          rw [Path.trans_range, Path.trans_range]
          obtain ⟨t, ht⟩ := hG y
          exact Or.inr (Or.inl ⟨t, ht⟩)
        exact this
      let τ : X → unitInterval := fun y =>
        if y = e i0 then 0 else if y = e i1 then 1 else Function.surjInv hH y
      have hτ : ∀ y, H (τ y) = y := by
        intro y
        simp only [τ]
        split_ifs with h0 h1'
        · rw [h0]; exact H.source
        · rw [h1']; exact H.target
        · exact Function.surjInv_eq hH y
      have hmem : ∀ (w : stdSimplex ℝ (Fin n)) (x : Fin n → X),
          (∑ i, w.val i * (τ (x i) : ℝ)) ∈ unitInterval := by
        intro w x
        have hw0 := w.2.1
        have hw1 := w.2.2
        constructor
        · exact Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (τ (x i)).2.1
        · calc (∑ i, w.val i * (τ (x i) : ℝ)) ≤ ∑ i, w.val i * 1 :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (τ (x i)).2.2 (hw0 i)
            _ = 1 := by simpa using hw1
      have : CompactSpace (stdSimplex ℝ (Fin n)) := isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin n))
      refine ⟨fun w x => H ⟨∑ i, w.val i * (τ (x i) : ℝ), hmem w x⟩, ?_, ?_, 1, fun _ => e,
        fun _ => e.injective, ?_, ?_⟩
      · intro x
        apply CompactSpace.uniformContinuous_of_continuous
        refine H.continuous.comp (Continuous.subtype_mk ?_ _)
        exact continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp continuous_subtype_val).mul continuous_const
      · intro x i
        have : (⟨∑ j, (vertex i : stdSimplex ℝ (Fin n)).val j * (τ (x j) : ℝ), hmem _ x⟩ :
            unitInterval) = τ (x i) := by
          ext; simp [vertex, Pi.single_apply]
        simp only [this, hτ]
      · intro a
        obtain ⟨s, rfl⟩ := hH a
        have hs0 := s.2.1
        have hs1 := s.2.2
        let wv : Fin n → ℝ := Pi.single i0 (1 - (s : ℝ)) + Pi.single i1 (s : ℝ)
        have hwv : wv ∈ stdSimplex ℝ (Fin n) := by
          constructor
          · intro i
            simp only [wv, Pi.add_apply, Pi.single_apply]
            split_ifs <;> linarith
          · simp [wv, Finset.sum_add_distrib]
        refine ⟨0, ⟨wv, hwv⟩, ?_⟩
        have t0 : τ (e i0) = 0 := by simp [τ]
        have t1 : τ (e i1) = 1 := by
          simp only [τ]; rw [if_neg he01]; simp
        have key : (∑ i, wv i * (τ (e i) : ℝ)) = s := by
          simp [wv, add_mul, Finset.sum_add_distrib, Pi.single_apply, t0, t1]
        exact congrArg H (Subtype.ext key)
      · intro j k hjk
        exact absurd (Subsingleton.elim j k) hjk
