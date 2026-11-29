import OMAReductions.R_Arxiv_0805_3777_isGenericRank_cube_R1

open Set Filter MvPolynomial Arxiv.«0805.3777»
open scoped Topology

private lemma eval_sub {I J : Type} (F : J → MvPolynomial I ℂ) (x : I → ℂ) (P : MvPolynomial J ℂ) :
    eval x (aeval F P) = eval (fun j => eval x (F j)) P :=
  DFunLike.congr_fun (by ext j; simp [aeval_eq_eval] :
    (aeval x).comp (aeval F) = aeval (fun j => eval x (F j))) P

private def cube_equiv (n : ℕ) : HolorIndex [n, n, n] ≃ Fin n × Fin n × Fin n where
  toFun := fun ⟨_, h⟩ => by
    cases h with | cons hi h => cases h with | cons hj h => cases h with | cons hl h => cases h; exact (⟨_, hi⟩, ⟨_, hj⟩, ⟨_, hl⟩)
  invFun := fun (i, j, l) => ⟨[i.val, j.val, l.val], .cons i.isLt (.cons j.isLt (.cons l.isLt .nil))⟩
  left_inv := by rintro ⟨_, h⟩; cases h with | cons _ h => cases h with | cons _ h => cases h with | cons _ h => cases h; rfl
  right_inv := by rintro ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl

private lemma zero_simple (ds : List ℕ) : Holor.CPRankMax1 (0 : Holor ℂ ds) := by
  induction ds with
  | nil => exact .nil _
  | cons n ds ih =>
    have h := Holor.CPRankMax1.cons (0 : Holor ℂ [n]) (0 : Holor ℂ ds) ih
    rwa [show Holor.mul (0 : Holor ℂ [n]) (0 : Holor ℂ ds) = 0 from funext fun _ => by change (0 : ℂ) * 0 = 0; simp] at h

private lemma finite_sum_simple {ds : List ℕ} {r : ℕ} {T : Holor ℂ ds} (h : Holor.CPRankMax r T) :
    ∃ u : Fin r → Holor ℂ ds, (∀ i, Holor.CPRankMax1 (u i)) ∧ ∑ i, u i = T := by
  induction h with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ k x y hx _ ih =>
    obtain ⟨u, hu, hs⟩ := ih
    exact ⟨Fin.cons x u, fun i => by refine Fin.cases ?_ (fun j => ?_) i; · simpa using hx; · simpa using hu j,
      by simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hs]⟩

private abbrev RawIdx (m r : ℕ) := Fin r × Fin 3 × Fin (m + 1)
private abbrev ChartIdx (m r : ℕ) := Fin r × (Fin m ⊕ (Fin m ⊕ Fin (m + 1)))

private noncomputable def raw_c (m r : ℕ) (q : HolorIndex [m + 1, m + 1, m + 1]) :
    MvPolynomial (RawIdx m r) ℂ :=
  let v := cube_equiv (m + 1) q
  ∑ t : Fin r, X (t, 0, v.1) * X (t, 1, v.2.1) * X (t, 2, v.2.2)

private noncomputable def chart_c (m r : ℕ) (q : HolorIndex [m + 1, m + 1, m + 1]) :
    MvPolynomial (ChartIdx m r) ℂ :=
  let v := cube_equiv (m + 1) q
  ∑ t : Fin r, Fin.cases 1 (fun i => X (t, Sum.inl i)) v.1 *
    Fin.cases 1 (fun j => X (t, Sum.inr (Sum.inl j))) v.2.1 * X (t, Sum.inr (Sum.inr v.2.2))

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_cube_R1.H1 := by
  classical
  intro n r hn hdim
  cases n with
  | zero => omega
  | succ m =>
    let _ : Fintype (HolorIndex [m + 1, m + 1, m + 1]) := Fintype.ofEquiv _ (cube_equiv (m + 1)).symm
    have hj : Fintype.card (HolorIndex [m + 1, m + 1, m + 1]) = (m + 1) ^ 3 := by
      rw [Fintype.card_congr (cube_equiv (m + 1))]; simp [pow_succ, Nat.mul_assoc]
    have hi : Fintype.card (ChartIdx m r) = (3 * (m + 1) - 2) * r := by
      rw [show 3 * (m + 1) - 2 = m + (m + (m + 1)) by omega]
      simp only [ChartIdx, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; exact Nat.mul_comm _ _
    have hnind : ¬ AlgebraicIndependent ℂ (chart_c m r) := fun h => by
      have hc := h.cardinalMk_le_trdeg; rw [trdeg_of_isDomain] at hc
      have : Fintype.card (HolorIndex [m + 1, m + 1, m + 1]) ≤ Fintype.card (ChartIdx m r) := by
        simpa [Cardinal.mk_fintype] using hc
      omega
    rw [algebraicIndependent_iff] at hnind; push Not at hnind
    obtain ⟨P, ha, hP⟩ := hnind
    have hpoly : aeval (raw_c m r) P = 0 := by
      apply funext_set (fun _ : RawIdx m r => ({0}ᶜ : Set ℂ))
        (fun _ => (Set.finite_singleton (0 : ℂ)).infinite_compl)
      intro x hx
      have hx0 (i : RawIdx m r) : x i ≠ 0 := hx i (Set.mem_univ _)
      let y : ChartIdx m r → ℂ := fun (t, s) => match s with
        | .inl i => x (t, 0, i.succ) / x (t, 0, 0)
        | .inr (.inl j) => x (t, 1, j.succ) / x (t, 1, 0)
        | .inr (.inr l) => x (t, 2, l) * x (t, 0, 0) * x (t, 1, 0)
      have hy : (fun q => eval x (raw_c m r q)) = fun q => eval y (chart_c m r q) := funext fun q => by
        simp only [raw_c, chart_c, map_sum, map_mul, eval_X]
        refine Finset.sum_congr rfl fun t _ => ?_
        have h1 (i : Fin (m + 1)) : eval y (Fin.cases 1 (fun i : Fin m => X (t, Sum.inl i)) i) =
            x (t, 0, i) / x (t, 0, 0) := by refine Fin.cases ?_ (fun _ => ?_) i; · simp [hx0]; · simp [y]
        have h2 (i : Fin (m + 1)) : eval y (Fin.cases 1 (fun j : Fin m => X (t, Sum.inr (Sum.inl j))) i) =
            x (t, 1, i) / x (t, 1, 0) := by refine Fin.cases ?_ (fun _ => ?_) i; · simp [hx0]; · simp [y]
        rw [h1, h2]; dsimp only [y]; field_simp [hx0]
      rw [eval_sub, hy, ← eval_sub, ha, map_zero, map_zero]
    let Z := {T : Holor ℂ [m + 1, m + 1, m + 1] | eval T P = 0}
    have hsub : {T : Holor ℂ [m + 1, m + 1, m + 1] | T.cprank ≤ r} ⊆ Z := fun T hT => by
      have hmin : Holor.CPRankMax T.cprank T :=
        Nat.find_spec (p := fun k => Holor.CPRankMax k T) ⟨_, Holor.cprankMax_upper_bound T⟩
      have hrm : ∀ k, T.cprank ≤ k → Holor.CPRankMax k T := fun k hk => by
        induction k, hk using Nat.le_induction with
        | base => exact hmin
        | succ k _ ih => simpa using Holor.CPRankMax.succ k 0 T (zero_simple _) ih
      obtain ⟨u, hu, hTu⟩ := finite_sum_simple (hrm r hT)
      have hsc (t : Fin r) : ∃ a b c : Fin (m + 1) → ℂ,
          ∀ i j l, u t ((cube_equiv (m + 1)).symm (i, j, l)) = a i * b j * c l := by
        cases hu t with
        | cons a yz hyz => cases hyz with
          | cons b zs hzs => cases hzs with
            | cons c z _ =>
              refine ⟨fun i => a ⟨[i.val], .cons i.isLt .nil⟩, fun j => b ⟨[j.val], .cons j.isLt .nil⟩,
                fun l => c ⟨[l.val], .cons l.isLt .nil⟩ * z ⟨[], .nil⟩, fun i j l => ?_⟩
              change a _ * (b _ * (c _ * z _)) = a _ * b _ * (c _ * z _); rw [mul_assoc]; rfl
      choose a b c habc using hsc
      let x : RawIdx m r → ℂ := fun (t, s, j) => if s = 0 then a t j else if s = 1 then b t j else c t j
      have he : (fun q => eval x (raw_c m r q)) = T := funext fun q => by
        let v := cube_equiv (m + 1) q
        calc eval x (raw_c m r q) = ∑ t : Fin r, a t v.1 * b t v.2.1 * c t v.2.2 := by simp [raw_c, v, x]
          _ = ∑ t : Fin r, u t q := Finset.sum_congr rfl fun t _ => by
              have ht := habc t v.1 v.2.1 v.2.2
              change u t ((cube_equiv (m + 1)).symm v) = _ at ht
              simpa only [v, Equiv.symm_apply_apply] using ht.symm
          _ = T q := (Finset.sum_apply (M := fun _ : HolorIndex [m + 1, m + 1, m + 1] => ℂ) q
              Finset.univ (fun t v => u t v)).symm.trans (congrFun hTu q)
      change eval T P = 0
      rw [← he, ← eval_sub, hpoly, map_zero]
    have hempty : interior Z = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a ha => by
      have hn := mem_interior_iff_mem_nhds.mp ha
      rw [nhds_pi, Filter.mem_pi] at hn
      obtain ⟨I, _, box, hin, hsub'⟩ := hn
      exact hP (funext_set box (fun j => infinite_of_mem_nhds (a j) (hin j)) fun y hy => by
        simpa only [map_zero] using hsub' (fun j _ => hy j (Set.mem_univ _)))
    exact Set.subset_empty_iff.mp (by simpa only [hempty] using interior_mono
      (closure_minimal hsub (isClosed_eq (continuous_eval P) continuous_const)))
