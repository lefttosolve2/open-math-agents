import OMAStatements.S_mo_290399

namespace OMA.S_mo_290399.Aux

open Metric Filter Topology

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

/-- Two admissible constraint balls are nested: the one with the smaller radius lies inside. -/
lemma nest (M : AddSubgroup V) (hM : ∀ c : ℚ_[p], ‖c‖ ≤ 1 → ∀ x ∈ M, c • x ∈ M)
    (f : V →ₗ.[ℚ_[p]] ℚ_[p]) (hf : ∀ x : f.domain, (x : V) ∈ M → ‖f x‖ ≤ 1) (y : V)
    (z₁ z₂ : f.domain) (t₁ t₂ : ℚ_[p]) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (h₁ : t₁ • (y - (z₁ : V)) ∈ M) (h₂ : t₂ • (y - (z₂ : V)) ∈ M) (hle : ‖t₁‖ ≤ ‖t₂‖) :
    closedBall (f z₂) ‖t₂‖⁻¹ ⊆ closedBall (f z₁) ‖t₁‖⁻¹ := by
  have h3 : t₁ • (y - (z₂ : V)) ∈ M := by
    have e : t₁ • (y - (z₂ : V)) = (t₁ / t₂) • (t₂ • (y - (z₂ : V))) := by
      rw [smul_smul, div_mul_cancel₀ _ ht₂]
    rw [e]
    apply hM _ _ _ h₂
    rw [norm_div]
    exact div_le_one_of_le₀ hle (norm_nonneg _)
  have h4 : ((t₁ • (z₁ - z₂) : f.domain) : V) ∈ M := by
    have e : ((t₁ • (z₁ - z₂) : f.domain) : V) = t₁ • (y - (z₂ : V)) - t₁ • (y - (z₁ : V)) := by
      simp only [Submodule.coe_smul, Submodule.coe_sub, smul_sub]
      abel
    rw [e]
    exact M.sub_mem h3 h₁
  have h5 := hf _ h4
  rw [LinearPMap.map_smul, LinearPMap.map_sub, smul_eq_mul, norm_mul] at h5
  have ht₁pos : 0 < ‖t₁‖ := norm_pos_iff.2 ht₁
  have hd : dist (f z₂) (f z₁) ≤ ‖t₁‖⁻¹ := by
    rw [dist_eq_norm, norm_sub_rev, ← one_div, le_div_iff₀ ht₁pos]
    linarith [mul_comm ‖t₁‖ ‖f z₁ - f z₂‖]
  have hinv : ‖t₂‖⁻¹ ≤ ‖t₁‖⁻¹ := inv_anti₀ ht₁pos hle
  intro a ha
  rw [mem_closedBall] at ha ⊢
  calc dist a (f z₁) ≤ max (dist a (f z₂)) (dist (f z₂) (f z₁)) := dist_triangle_max _ _ _
    _ ≤ ‖t₁‖⁻¹ := max_le (ha.trans hinv) hd

/-- One-step extension (spherical completeness of `ℚ_[p]` via compactness of closed balls). -/
lemma step (M : AddSubgroup V) (hM : ∀ c : ℚ_[p], ‖c‖ ≤ 1 → ∀ x ∈ M, c • x ∈ M)
    (f : V →ₗ.[ℚ_[p]] ℚ_[p]) (hf : ∀ x : f.domain, (x : V) ∈ M → ‖f x‖ ≤ 1) (y : V)
    (hy : y ∉ f.domain) :
    ∃ c : ℚ_[p], ∀ x : (f.supSpanSingleton y c hy).domain, (x : V) ∈ M →
      ‖f.supSpanSingleton y c hy x‖ ≤ 1 := by
  set S := {zt : f.domain × ℚ_[p] | zt.2 ≠ 0 ∧ zt.2 • (y - (zt.1 : V)) ∈ M} with hSdef
  obtain ⟨c, hc⟩ : ∃ c : ℚ_[p], ∀ zt ∈ S, ‖c - f zt.1‖ ≤ ‖zt.2‖⁻¹ := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · refine ⟨0, fun zt h => ?_⟩
      rw [hS] at h
      exact absurd h (Set.notMem_empty _)
    · have : Nonempty S := hS.to_subtype
      have hdir : Directed (· ⊇ ·) (fun i : S => closedBall (f i.1.1) ‖i.1.2‖⁻¹) := by
        intro i j
        rcases le_total ‖i.1.2‖ ‖j.1.2‖ with h | h
        · exact ⟨j, nest M hM f hf y i.1.1 j.1.1 i.1.2 j.1.2 i.2.1 j.2.1 i.2.2 j.2.2 h, le_rfl⟩
        · exact ⟨i, le_rfl, nest M hM f hf y j.1.1 i.1.1 j.1.2 i.1.2 j.2.1 i.2.1 j.2.2 i.2.2 h⟩
      obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun i : S => closedBall (f i.1.1) ‖i.1.2‖⁻¹) hdir
        (fun i => ⟨_, mem_closedBall_self (by positivity)⟩)
        (fun i => isCompact_closedBall _ _) (fun i => isClosed_closedBall)
      refine ⟨c, fun zt hzt => ?_⟩
      have := Set.mem_iInter.1 hc ⟨zt, hzt⟩
      rwa [mem_closedBall, dist_eq_norm] at this
  refine ⟨c, ?_⟩
  rintro ⟨x, hx⟩ hxM
  obtain ⟨x', hx', w, hw, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
  rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ hx', RingHom.id_apply, smul_eq_mul]
  simp only at hxM
  rcases eq_or_ne r 0 with hr | hr
  · subst hr
    simp only [zero_smul, add_zero] at hxM
    simpa using hf ⟨x', hx'⟩ hxM
  · set z : f.domain := -(r⁻¹ • (⟨x', hx'⟩ : f.domain)) with hz
    have hzS : (z, r) ∈ S := by
      refine ⟨hr, ?_⟩
      have e : r • (y - ((z : f.domain) : V)) = x' + r • y := by
        simp only [hz, Submodule.coe_neg, Submodule.coe_smul, sub_neg_eq_add, smul_add,
          smul_smul, mul_inv_cancel₀ hr, one_smul]
        abel
      simp only
      rw [e]
      exact hxM
    have h1 := hc _ hzS
    have hfz : f z = -(r⁻¹ * f ⟨x', hx'⟩) := by
      rw [hz, LinearPMap.map_neg, LinearPMap.map_smul, smul_eq_mul]
    simp only at h1
    rw [hfz, sub_neg_eq_add] at h1
    have e2 : f ⟨x', hx'⟩ + r * c = r * (c + r⁻¹ * f ⟨x', hx'⟩) := by
      field_simp
      ring
    rw [e2, norm_mul]
    have hrpos : 0 < ‖r‖ := norm_pos_iff.2 hr
    calc ‖r‖ * ‖c + r⁻¹ * f ⟨x', hx'⟩‖ ≤ ‖r‖ * ‖r‖⁻¹ :=
          mul_le_mul_of_nonneg_left h1 hrpos.le
      _ = 1 := mul_inv_cancel₀ hrpos.ne'

/-- Non-archimedean Hahn-Banach, lattice form. -/
lemma extend (M : AddSubgroup V) (hM : ∀ c : ℚ_[p], ‖c‖ ≤ 1 → ∀ x ∈ M, c • x ∈ M)
    (f₀ : V →ₗ.[ℚ_[p]] ℚ_[p]) (hf₀ : ∀ x : f₀.domain, (x : V) ∈ M → ‖f₀ x‖ ≤ 1) :
    ∃ g : V →ₗ[ℚ_[p]] ℚ_[p], (∀ x : f₀.domain, g x = f₀ x) ∧ ∀ x ∈ M, ‖g x‖ ≤ 1 := by
  set S := {f : V →ₗ.[ℚ_[p]] ℚ_[p] | ∀ x : f.domain, (x : V) ∈ M → ‖f x‖ ≤ 1}
  have hSc : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcs c_chain y hy
    have cne : c.Nonempty := ⟨y, hy⟩
    have hcd : DirectedOn (· ≤ ·) c := c_chain.directedOn
    refine ⟨LinearPMap.sSup c hcd, ?_, fun _ ↦ LinearPMap.le_sSup hcd⟩
    rintro ⟨x, hx⟩ hxs
    have hdir : DirectedOn (· ≤ ·) (LinearPMap.domain '' c) :=
      directedOn_image.2 (hcd.mono LinearPMap.domain_mono.monotone)
    rcases (Submodule.mem_sSup_of_directed (cne.image _) hdir).1 hx with ⟨_, ⟨f, hfc, rfl⟩, hfx⟩
    have : f ≤ LinearPMap.sSup c hcd := LinearPMap.le_sSup _ hfc
    have e : (LinearPMap.sSup c hcd) ⟨x, hx⟩ = f ⟨x, hfx⟩ :=
      (this.2 (x := ⟨x, hfx⟩) (y := ⟨x, hx⟩) rfl).symm
    rw [e]
    exact hcs hfc ⟨x, hfx⟩ hxs
  have htop : ∃ q, f₀ ≤ q ∧ q.domain = ⊤ ∧ q ∈ S := by
    obtain ⟨q, hpq, hqs, hq⟩ := zorn_le_nonempty₀ S hSc f₀ hf₀
    refine ⟨q, hpq, ?_, hqs⟩
    by_contra hne
    obtain ⟨y, -, hy⟩ : ∃ y ∈ ⊤, y ∉ q.domain :=
      SetLike.exists_of_lt (lt_top_iff_ne_top.2 hne)
    obtain ⟨c, hc⟩ := step M hM q hqs y hy
    have hle : q ≤ q.supSpanSingleton y c hy := LinearPMap.left_le_sup _ _ _
    have H := hq hc hle
    replace H := LinearPMap.domain_mono.monotone H
    rw [LinearPMap.domain_supSpanSingleton, sup_le_iff, Submodule.span_le,
      Set.singleton_subset_iff] at H
    exact hy H.2
  rcases htop with ⟨⟨g_dom, g⟩, ⟨-, hfg⟩, rfl : g_dom = ⊤, hgs⟩
  refine ⟨g.comp (LinearMap.id.codRestrict ⊤ fun _ ↦ trivial), ?_, ?_⟩
  · exact fun x => (hfg rfl).symm
  · exact fun x hx => hgs ⟨x, trivial⟩ hx

lemma mkSpan_apply (v : V) (hv0 : v ≠ 0)
    (x : (LinearPMap.mkSpanSingleton v (1 : ℚ_[p]) hv0 : V →ₗ.[ℚ_[p]] ℚ_[p]).domain) :
    ∃ c : ℚ_[p], (x : V) = c • v ∧
      (LinearPMap.mkSpanSingleton v (1 : ℚ_[p]) hv0 : V →ₗ.[ℚ_[p]] ℚ_[p]) x = c := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine ⟨c, rfl, ?_⟩
  rw [LinearPMap.mkSpanSingleton'_apply]
  simp

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[p] V]

/-- Separation: a point outside a closed subspace is separated by a continuous linear form. -/
lemma sep (hlc : IsLocallyConvex p V) (W : Submodule ℚ_[p] V)
    (hW : IsClosed (W : Set V)) (v : V) (hv : v ∉ W) :
    ∃ l : StrongDual ℚ_[p] V, (∀ w ∈ W, l w = 0) ∧ l v = 1 := by
  obtain ⟨ι, q, hq, hult⟩ := hlc
  have hU : {u : V | v + u ∉ W} ∈ 𝓝 (0 : V) := by
    have hc : Continuous (fun u : V => v + u) := continuous_const.add continuous_id
    have h0 : (W : Set V)ᶜ ∈ 𝓝 (v + 0) := hW.isOpen_compl.mem_nhds (by simpa using hv)
    exact hc.continuousAt.preimage_mem_nhds h0
  obtain ⟨⟨s, r⟩, hr, hsub⟩ := hq.hasBasis_zero_ball.mem_iff.1 hU
  simp only at hr hsub
  set Q := s.sup q with hQ
  have Qult : ∀ x y, Q x < r → Q y < r → Q (x + y) < r := fun x y hx hy =>
    Seminorm.finset_sup_apply_lt hr fun i hi => lt_of_le_of_lt (hult i x y)
      (max_lt (lt_of_le_of_lt (Seminorm.le_finset_sup_apply hi) hx)
        (lt_of_le_of_lt (Seminorm.le_finset_sup_apply hi) hy))
  let M : AddSubgroup V :=
    { carrier := {x | ∃ w ∈ W, Q (x - w) < r}
      add_mem' := by
        rintro a b ⟨wa, hwa, ha⟩ ⟨wb, hwb, hb⟩
        refine ⟨wa + wb, W.add_mem hwa hwb, ?_⟩
        have e : a + b - (wa + wb) = (a - wa) + (b - wb) := by abel
        rw [e]
        exact Qult _ _ ha hb
      zero_mem' := ⟨0, W.zero_mem, by simpa using hr⟩
      neg_mem' := by
        rintro a ⟨wa, hwa, ha⟩
        refine ⟨-wa, W.neg_mem hwa, ?_⟩
        have e : -a - -wa = -(a - wa) := by abel
        rw [e, map_neg_eq_map]
        exact ha }
  have hM : ∀ c : ℚ_[p], ‖c‖ ≤ 1 → ∀ x ∈ M, c • x ∈ M := by
    rintro c hc x ⟨w, hw, hxw⟩
    refine ⟨c • w, W.smul_mem c hw, ?_⟩
    rw [← smul_sub, map_smul_eq_mul]
    calc ‖c‖ * Q (x - w) ≤ 1 * Q (x - w) :=
          mul_le_mul_of_nonneg_right hc (apply_nonneg _ _)
      _ < r := by rw [one_mul]; exact hxw
  have hWM : ∀ w ∈ W, w ∈ M := fun w hw => ⟨w, hw, by simpa using hr⟩
  have hvM : v ∉ M := by
    rintro ⟨w, hw, hvw⟩
    have hu : w - v ∈ Q.ball 0 r := by
      rw [Seminorm.mem_ball_zero, ← map_neg_eq_map, neg_sub]
      exact hvw
    have := hsub hu
    simp only [Set.mem_ofPred_eq, add_sub_cancel] at this
    exact this hw
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hvM M.zero_mem
  let f₀ : V →ₗ.[ℚ_[p]] ℚ_[p] := LinearPMap.mkSpanSingleton v (1 : ℚ_[p]) hv0
  have hf₀ : ∀ x : f₀.domain, (x : V) ∈ M → ‖f₀ x‖ ≤ 1 := by
    intro x hxM
    obtain ⟨c, hxc, hfx⟩ := mkSpan_apply v hv0 x
    rw [hfx]
    rw [hxc] at hxM
    by_contra hc
    push Not at hc
    apply hvM
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hc
      linarith
    have e : v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [e]
    refine hM _ ?_ _ hxM
    rw [norm_inv]
    exact (inv_lt_one_of_one_lt₀ hc).le
  obtain ⟨g, hg₀, hgM⟩ := extend M hM f₀ hf₀
  have hgv : g v = 1 := by
    have := hg₀ ⟨v, Submodule.mem_span_singleton_self v⟩
    rw [this]
    exact LinearPMap.mkSpanSingleton_apply ℚ_[p] ℚ_[p] hv0 (1 : ℚ_[p])
  have hp1 : 1 < ‖(p : ℚ_[p])⁻¹‖ := by
    rw [norm_inv, Padic.norm_p, inv_inv]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hgW : ∀ w ∈ W, g w = 0 := by
    intro w hw
    by_contra hgw
    have hmem : ((p : ℚ_[p])⁻¹ * (g w)⁻¹) • w ∈ M := hWM _ (W.smul_mem _ hw)
    have := hgM _ hmem
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hgw, mul_one] at this
    linarith
  have hball : Q.ball 0 r ∈ 𝓝 (0 : V) := hq.hasBasis_zero_ball.mem_of_mem (i := (s, r)) hr
  have hMn : (M : Set V) ∈ 𝓝 (0 : V) := by
    refine mem_of_superset hball fun x hx => ⟨0, W.zero_mem, ?_⟩
    rw [Seminorm.mem_ball_zero] at hx
    simpa using hx
  have hMo : IsOpen (M : Set V) := AddSubgroup.isOpen_of_mem_nhds M hMn
  set v' : V := (p : ℚ_[p])⁻¹ • v
  have hgcont : Continuous g := by
    refine g.continuous_of_nonzero_on_open ((fun x => x - v') ⁻¹' (M : Set V))
      (hMo.preimage (continuous_id.sub continuous_const)) ⟨v', by simp⟩ ?_
    intro x hx hgx
    have h1 := hgM _ hx
    rw [map_sub, hgx, zero_sub, norm_neg] at h1
    have : g v' = (p : ℚ_[p])⁻¹ := by
      simp only [v', map_smul, smul_eq_mul, hgv, mul_one]
    rw [this] at h1
    linarith
  exact ⟨⟨g, hgcont⟩, hgW, hgv⟩

end OMA.S_mo_290399.Aux

theorem OMA.solution : type_of% @OMA.S_mo_290399.main := by
  intro p _ 𝔤 _ _ V _ _ _ _ _ _ _ _ hlc _ hcont hirr W hWc hWinv
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hbot, htop⟩ := hne
  let P : Submodule ℚ_[p] (StrongDual ℚ_[p] V) :=
    { carrier := {l | ∀ w ∈ W, l w = 0}
      add_mem' := fun {a b} ha hb w hw => by
        simp [ha w hw, hb w hw]
      zero_mem' := fun w _ => rfl
      smul_mem' := fun c l hl w hw => by
        simp [hl w hw] }
  have hPc : IsClosed (P : Set (StrongDual ℚ_[p] V)) := by
    have e : (P : Set (StrongDual ℚ_[p] V)) =
        ⋂ w ∈ W, {l : StrongDual ℚ_[p] V | l w = 0} := by
      ext l
      simp [P]
    rw [e]
    exact isClosed_biInter fun w _ => isClosed_eq (continuous_eval_const w) continuous_const
  have hPinv : ∀ X : 𝔤, ∀ l ∈ P, OMA.S_mo_290399.dualAct p hcont X l ∈ P := by
    intro X l hl w hw
    have := hl _ (hWinv X w hw)
    simp [OMA.S_mo_290399.dualAct, this]
  rcases hirr P hPc hPinv with h | h
  · obtain ⟨v, hv⟩ : ∃ v, v ∉ W := by
      by_contra h'
      push Not at h'
      exact htop (eq_top_iff.2 fun v _ => h' v)
    obtain ⟨l, hl0, hl1⟩ := OMA.S_mo_290399.Aux.sep hlc W hWc v hv
    have hlP : l ∈ P := hl0
    rw [h, Submodule.mem_bot] at hlP
    rw [hlP] at hl1
    simp at hl1
  · obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨l, -, hl1⟩ := OMA.S_mo_290399.Aux.sep hlc ⊥
      (by simp) w (by simpa using hw0)
    have hlP : l ∈ P := h ▸ Submodule.mem_top
    have := hlP w hw
    rw [hl1] at this
    exact one_ne_zero this
