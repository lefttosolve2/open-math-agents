import OMAStatements.S_mo_465987

namespace OMA.P_mo_465987

open OMA.S_mo_465987

private lemma pluckerQuadricPoly_homog : pluckerQuadricPoly.IsHomogeneous 2 := by
  unfold pluckerQuadricPoly
  have h05 : (MvPolynomial.X 0 * MvPolynomial.X 5 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 6)).mul
      (MvPolynomial.isHomogeneous_X ℂ (5 : Fin 6))
  have h14 : (MvPolynomial.X 1 * MvPolynomial.X 4 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 6)).mul
      (MvPolynomial.isHomogeneous_X ℂ (4 : Fin 6))
  have h23 : (MvPolynomial.X 2 * MvPolynomial.X 3 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 6)).mul
      (MvPolynomial.isHomogeneous_X ℂ (3 : Fin 6))
  exact (h05.sub h14).add h23

private lemma eval_pluckerQuadricPoly (p : Fin 6 → ℂ) :
    MvPolynomial.eval p pluckerQuadricPoly = p 0 * p 5 - p 1 * p 4 + p 2 * p 3 := by
  simp [pluckerQuadricPoly]

private lemma eval_pluckerQuadricPoly_smul (c : ℂ) (p : Fin 6 → ℂ) :
    MvPolynomial.eval (c • p) pluckerQuadricPoly =
      c ^ 2 * MvPolynomial.eval p pluckerQuadricPoly := by
  simp [pluckerQuadricPoly]
  ring

private lemma mk_mem_pluckerQuadric_iff (p : Fin 6 → ℂ) (hp : p ≠ 0) :
    Projectivization.mk ℂ p hp ∈ PluckerQuadric ↔
      MvPolynomial.eval p pluckerQuadricPoly = 0 := by
  dsimp [PluckerQuadric]
  have hrep := Projectivization.mk_rep (Projectivization.mk ℂ p hp)
  have hne : (Projectivization.mk ℂ p hp).rep ≠ 0 := Projectivization.rep_nonzero _
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ p hne hp).mp hrep
  rw [← hc, Units.smul_def, eval_pluckerQuadricPoly_smul, mul_eq_zero,
    pow_eq_zero_iff (by norm_num)]
  simp [Units.ne_zero c]

private lemma zariskiClosure_subset_pluckerQuadric {S : Set P5}
    (hS : S ⊆ PluckerQuadric) : zariskiClosure S ⊆ PluckerQuadric := by
  intro q hq
  have hq_eval := hq 2 pluckerQuadricPoly pluckerQuadricPoly_homog fun u hu huS =>
    (mk_mem_pluckerQuadric_iff u hu).mp (hS huS)
  exact hq_eval q.rep (Projectivization.rep_nonzero q) (Projectivization.mk_rep q)

private lemma pluckerVec_quadric {R : Type*} [CommRing R] (v w : Fin 4 → R) :
    let p := pluckerVec v w
    p 0 * p 5 - p 1 * p 4 + p 2 * p 3 = 0 := by
  dsimp [pluckerVec]
  ring

private lemma pluckerVec_mem_pluckerQuadric (v w : Fin 4 → ℂ) (hne : pluckerVec v w ≠ 0) :
    Projectivization.mk ℂ (pluckerVec v w) hne ∈ PluckerQuadric := by
  rw [mk_mem_pluckerQuadric_iff, eval_pluckerQuadricPoly]
  exact pluckerVec_quadric v w

private lemma pluckerVec_linear_comb {R : Type*} [CommRing R] (v w₁ w₂ : Fin 4 → R) (a b : R) :
    a • pluckerVec v w₁ + b • pluckerVec v w₂ = pluckerVec v (a • w₁ + b • w₂) := by
  ext i
  fin_cases i <;> simp [pluckerVec] <;> ring

private lemma pluckerVec_basis_change (v w : Fin 4 → ℂ) (a₁ b₁ a₂ b₂ : ℂ) :
    pluckerVec (a₁ • v + b₁ • w) (a₂ • v + b₂ • w) = (a₁ * b₂ - a₂ * b₁) • pluckerVec v w := by
  ext i
  fin_cases i <;> simp [pluckerVec] <;> ring

private lemma ext_fin4 {α : Type*} {f g : Fin 4 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma ext_fin6 {α : Type*} {f g : Fin 6 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) (h4 : f 4 = g 4) (h5 : f 5 = g 5) : f = g := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma close_eq {a b x : ℂ} (hx : x = 0) (hid : a - b = x) : a = b :=
  sub_eq_zero.mp (hid.trans hx)

private lemma close_eq_neg {a b x : ℂ} (hx : x = 0) (hid : a - b = -x) : a = b :=
  sub_eq_zero.mp (hid.trans (neg_eq_zero.mpr hx))

private lemma div_comb_eq {a b d vj wj uj : ℂ} (hd : d ≠ 0)
    (h : a * vj + b * wj = uj * d) : (a / d) * vj + (b / d) * wj = uj := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, h, mul_div_cancel_right₀ _ hd]

private lemma pluckerVec_ne_zero_of_linearIndependent {v w : Fin 4 → ℂ}
    (hli : LinearIndependent ℂ ![v, w]) : pluckerVec v w ≠ 0 := by
  intro hzero
  have hv0 : v ≠ 0 := hli.ne_zero 0
  have h01 : v 0 * w 1 - v 1 * w 0 = 0 := congrFun hzero 0
  have h02 : v 0 * w 2 - v 2 * w 0 = 0 := congrFun hzero 1
  have h03 : v 0 * w 3 - v 3 * w 0 = 0 := congrFun hzero 2
  have h12 : v 1 * w 2 - v 2 * w 1 = 0 := congrFun hzero 3
  have h13 : v 1 * w 3 - v 3 * w 1 = 0 := congrFun hzero 4
  have h23 : v 2 * w 3 - v 3 * w 2 = 0 := congrFun hzero 5
  have hv_nz : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0 := by
    by_contra h
    exact hv0 (ext_fin4
      (by_contra fun h0 => h (Or.inl h0))
      (by_contra fun h1 => h (Or.inr (Or.inl h1)))
      (by_contra fun h2 => h (Or.inr (Or.inr (Or.inl h2))))
      (by_contra fun h3 => h (Or.inr (Or.inr (Or.inr h3)))))
  have kill : ∀ a b : ℂ, a • v + b • w = 0 → b ≠ 0 → False := by
    intro a b hab hb
    have hsum : ∑ i : Fin 2, (![a, b] i) • (![v, w] i) = 0 := by
      rw [Fin.sum_univ_two]
      simpa using hab
    exact hb (Fintype.linearIndependent_iff.mp hli ![a, b] hsum 1)
  rcases hv_nz with hk | hk | hk | hk
  · refine kill (-w 0) (v 0) (ext_fin4 ?_ ?_ ?_ ?_) hk <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    · ring
    · exact close_eq h01 (by ring)
    · exact close_eq h02 (by ring)
    · exact close_eq h03 (by ring)
  · refine kill (-w 1) (v 1) (ext_fin4 ?_ ?_ ?_ ?_) hk <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    · exact close_eq_neg h01 (by ring)
    · ring
    · exact close_eq h12 (by ring)
    · exact close_eq h13 (by ring)
  · refine kill (-w 2) (v 2) (ext_fin4 ?_ ?_ ?_ ?_) hk <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    · exact close_eq_neg h02 (by ring)
    · exact close_eq_neg h12 (by ring)
    · ring
    · exact close_eq h23 (by ring)
  · refine kill (-w 3) (v 3) (ext_fin4 ?_ ?_ ?_ ?_) hk <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    · exact close_eq_neg h03 (by ring)
    · exact close_eq_neg h13 (by ring)
    · exact close_eq_neg h23 (by ring)
    · ring

private lemma linearIndependent_of_pluckerVec_ne_zero {v w : Fin 4 → ℂ}
    (hne : pluckerVec v w ≠ 0) : LinearIndependent ℂ ![v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc' : c 0 • v + c 1 • w = 0 := by
    simpa [Fin.sum_univ_two] using hc
  have h0 : c 0 • pluckerVec v w = 0 := by
    have hp : pluckerVec (c 0 • v + c 1 • w) w = 0 := by
      rw [hc']
      ext m; fin_cases m <;> simp [pluckerVec]
    have hid : pluckerVec (c 0 • v + c 1 • w) w = c 0 • pluckerVec v w := by
      ext m; fin_cases m <;> simp [pluckerVec] <;> ring
    rwa [hid] at hp
  have h1 : c 1 • pluckerVec v w = 0 := by
    have hp : pluckerVec v (c 0 • v + c 1 • w) = 0 := by
      rw [hc']
      ext m; fin_cases m <;> simp [pluckerVec]
    have hid : pluckerVec v (c 0 • v + c 1 • w) = c 1 • pluckerVec v w := by
      ext m; fin_cases m <;> simp [pluckerVec] <;> ring
    rwa [hid] at hp
  fin_cases i
  · exact (smul_eq_zero.mp h0).resolve_right hne
  · exact (smul_eq_zero.mp h1).resolve_right hne

private lemma mem_span_of_plucker_eqs {v w u : Fin 4 → ℂ} (hp : pluckerVec v w ≠ 0)
    (e012 : u 0 * pluckerVec v w 3 - u 1 * pluckerVec v w 1 + u 2 * pluckerVec v w 0 = 0)
    (e013 : u 0 * pluckerVec v w 4 - u 1 * pluckerVec v w 2 + u 3 * pluckerVec v w 0 = 0)
    (e023 : u 0 * pluckerVec v w 5 - u 2 * pluckerVec v w 2 + u 3 * pluckerVec v w 1 = 0)
    (e123 : u 1 * pluckerVec v w 5 - u 2 * pluckerVec v w 4 + u 3 * pluckerVec v w 3 = 0) :
    u ∈ Submodule.span ℂ {v, w} := by
  set p := pluckerVec v w
  have hp_nz : p 0 ≠ 0 ∨ p 1 ≠ 0 ∨ p 2 ≠ 0 ∨ p 3 ≠ 0 ∨ p 4 ≠ 0 ∨ p 5 ≠ 0 := by
    by_contra h
    exact hp (ext_fin6
      (by_contra fun h0 => h (Or.inl h0))
      (by_contra fun h1 => h (Or.inr (Or.inl h1)))
      (by_contra fun h2 => h (Or.inr (Or.inr (Or.inl h2))))
      (by_contra fun h3 => h (Or.inr (Or.inr (Or.inr (Or.inl h3)))))
      (by_contra fun h4 => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))))
      (by_contra fun h5 => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5)))))))
  have hmem : ∀ a b : ℂ, a • v + b • w = u → u ∈ Submodule.span ℂ {v, w} := by
    intro a b hab
    rw [← hab]
    exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))
  rcases hp_nz with hk | hk | hk | hk | hk | hk
  · refine hmem ((u 0 * w 1 - u 1 * w 0) / p 0) ((v 0 * u 1 - v 1 * u 0) / p 0) ?_
    apply ext_fin4 <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      apply div_comb_eq hk <;> dsimp [p, pluckerVec] at e012 e013 ⊢
    · ring
    · ring
    · exact close_eq_neg e012 (by ring)
    · exact close_eq_neg e013 (by ring)
  · refine hmem ((u 0 * w 2 - u 2 * w 0) / p 1) ((v 0 * u 2 - v 2 * u 0) / p 1) ?_
    apply ext_fin4 <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      apply div_comb_eq hk <;> dsimp [p, pluckerVec] at e012 e023 ⊢
    · ring
    · exact close_eq e012 (by ring)
    · ring
    · exact close_eq_neg e023 (by ring)
  · refine hmem ((u 0 * w 3 - u 3 * w 0) / p 2) ((v 0 * u 3 - v 3 * u 0) / p 2) ?_
    apply ext_fin4 <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      apply div_comb_eq hk <;> dsimp [p, pluckerVec] at e013 e023 ⊢
    · ring
    · exact close_eq e013 (by ring)
    · exact close_eq e023 (by ring)
    · ring
  · refine hmem ((u 1 * w 2 - u 2 * w 1) / p 3) ((v 1 * u 2 - v 2 * u 1) / p 3) ?_
    apply ext_fin4 <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      apply div_comb_eq hk <;> dsimp [p, pluckerVec] at e012 e123 ⊢
    · exact close_eq_neg e012 (by ring)
    · ring
    · ring
    · exact close_eq_neg e123 (by ring)
  · refine hmem ((u 1 * w 3 - u 3 * w 1) / p 4) ((v 1 * u 3 - v 3 * u 1) / p 4) ?_
    apply ext_fin4 <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      apply div_comb_eq hk <;> dsimp [p, pluckerVec] at e013 e123 ⊢
    · exact close_eq_neg e013 (by ring)
    · ring
    · exact close_eq e123 (by ring)
    · ring
  · refine hmem ((u 2 * w 3 - u 3 * w 2) / p 5) ((v 2 * u 3 - v 3 * u 2) / p 5) ?_
    apply ext_fin4 <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      apply div_comb_eq hk <;> dsimp [p, pluckerVec] at e023 e123 ⊢
    · exact close_eq_neg e023 (by ring)
    · exact close_eq_neg e123 (by ring)
    · ring
    · ring

private lemma plucker_mk_eq_of_same_span {v w v' w' : Fin 4 → ℂ}
    (hsame : Submodule.span ℂ {v', w'} = Submodule.span ℂ {v, w})
    (hne : pluckerVec v w ≠ 0) (hne' : pluckerVec v' w' ≠ 0) :
    Projectivization.mk ℂ (pluckerVec v w) hne =
      Projectivization.mk ℂ (pluckerVec v' w') hne' := by
  have hv' : v' ∈ Submodule.span ℂ {v, w} := by
    rw [← hsame]; exact Submodule.subset_span (by simp)
  have hw' : w' ∈ Submodule.span ℂ {v, w} := by
    rw [← hsame]; exact Submodule.subset_span (by simp)
  obtain ⟨a₁, b₁, h₁⟩ := Submodule.mem_span_pair.mp hv'
  obtain ⟨a₂, b₂, h₂⟩ := Submodule.mem_span_pair.mp hw'
  have hdet : a₁ * b₂ - a₂ * b₁ ≠ 0 := by
    intro hz
    apply hne'
    rw [← h₁, ← h₂, pluckerVec_basis_change, hz, zero_smul]
  symm
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 _ hdet, ?_⟩
  rw [Units.smul_def]
  change (a₁ * b₂ - a₂ * b₁) • pluckerVec v w = pluckerVec v' w'
  rw [← h₁, ← h₂, pluckerVec_basis_change]

private noncomputable def basisOfG24 (W : Grassmannian24) :
    { p : (Fin 4 → ℂ) × (Fin 4 → ℂ) //
      Submodule.span ℂ {p.1, p.2} = W.1 ∧ LinearIndependent ℂ ![p.1, p.2] } :=
  let b := Module.finBasisOfFinrankEq ℂ W.1 W.2
  ⟨((b 0 : Fin 4 → ℂ), (b 1 : Fin 4 → ℂ)), by
    have hli_fun : LinearIndependent ℂ (fun i : Fin 2 => (b i : Fin 4 → ℂ)) :=
      b.linearIndependent.map' W.1.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hli : LinearIndependent ℂ ![(b 0 : Fin 4 → ℂ), (b 1 : Fin 4 → ℂ)] := by
      rwa [show ![(b 0 : Fin 4 → ℂ), (b 1 : Fin 4 → ℂ)] = fun i : Fin 2 => (b i : Fin 4 → ℂ) by
        ext i j; fin_cases i <;> rfl]
    have hspan : Submodule.span ℂ {(b 0 : Fin 4 → ℂ), (b 1 : Fin 4 → ℂ)} = W.1 := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro x (rfl | rfl) <;> exact Submodule.coe_mem _
      · intro x hx
        have hmem : (⟨x, hx⟩ : W.1) ∈ (⊤ : Submodule ℂ W.1) := trivial
        rw [← b.span_eq] at hmem
        have hmap : x ∈ Submodule.map W.1.subtype (Submodule.span ℂ (Set.range b)) :=
          ⟨⟨x, hx⟩, hmem, rfl⟩
        rw [Submodule.map_span] at hmap
        have hrange : W.1.subtype '' Set.range b = {(b 0 : Fin 4 → ℂ), (b 1 : Fin 4 → ℂ)} := by
          ext y
          simp only [Set.mem_image, Set.mem_range, Submodule.coe_subtype,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; fin_cases i <;> simp
          · rintro (rfl | rfl)
            · exact ⟨b 0, ⟨0, rfl⟩, rfl⟩
            · exact ⟨b 1, ⟨1, rfl⟩, rfl⟩
        rwa [hrange] at hmap
    exact ⟨hspan, hli⟩⟩

private noncomputable def pluckerEmbed (W : Grassmannian24) : PluckerQuadric :=
  let b := basisOfG24 W
  let hne := pluckerVec_ne_zero_of_linearIndependent b.prop.2
  ⟨Projectivization.mk ℂ (pluckerVec b.val.1 b.val.2) hne,
    pluckerVec_mem_pluckerQuadric b.val.1 b.val.2 hne⟩

private lemma plucker_eqs_of_smul {v w v' w' : Fin 4 → ℂ} {c : ℂ}
    (hc : pluckerVec v w = c • pluckerVec v' w') {u : Fin 4 → ℂ} (hu : u = v' ∨ u = w') :
    u 0 * pluckerVec v w 3 - u 1 * pluckerVec v w 1 + u 2 * pluckerVec v w 0 = 0 ∧
    u 0 * pluckerVec v w 4 - u 1 * pluckerVec v w 2 + u 3 * pluckerVec v w 0 = 0 ∧
    u 0 * pluckerVec v w 5 - u 2 * pluckerVec v w 2 + u 3 * pluckerVec v w 1 = 0 ∧
    u 1 * pluckerVec v w 5 - u 2 * pluckerVec v w 4 + u 3 * pluckerVec v w 3 = 0 := by
  rw [hc]
  rcases hu with rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pluckerVec] <;> ring

private lemma pluckerEmbed_injective : Function.Injective pluckerEmbed := by
  intro W₁ W₂ hEq
  let b₁ := basisOfG24 W₁
  let b₂ := basisOfG24 W₂
  have hmk : Projectivization.mk ℂ (pluckerVec b₁.val.1 b₁.val.2)
      (pluckerVec_ne_zero_of_linearIndependent b₁.prop.2) =
      Projectivization.mk ℂ (pluckerVec b₂.val.1 b₂.val.2)
        (pluckerVec_ne_zero_of_linearIndependent b₂.prop.2) :=
    congrArg Subtype.val hEq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
  have hne1 : pluckerVec b₁.val.1 b₁.val.2 ≠ 0 :=
    pluckerVec_ne_zero_of_linearIndependent b₁.prop.2
  have hne2 : pluckerVec b₂.val.1 b₂.val.2 ≠ 0 :=
    pluckerVec_ne_zero_of_linearIndependent b₂.prop.2
  have hc_eq : pluckerVec b₂.val.1 b₂.val.2 = (c : ℂ)⁻¹ • pluckerVec b₁.val.1 b₁.val.2 := by
    rw [← hc, Units.smul_def, smul_smul, inv_mul_cancel₀ (Units.ne_zero c), one_smul]
  have hsub₁₂ : W₁.1 ≤ W₂.1 := by
    rw [← b₁.prop.1, ← b₂.prop.1, Submodule.span_le]
    rintro u (rfl | rfl)
    · obtain ⟨e1, e2, e3, e4⟩ := plucker_eqs_of_smul hc_eq (Or.inl rfl)
      exact mem_span_of_plucker_eqs hne2 e1 e2 e3 e4
    · obtain ⟨e1, e2, e3, e4⟩ := plucker_eqs_of_smul hc_eq (Or.inr rfl)
      exact mem_span_of_plucker_eqs hne2 e1 e2 e3 e4
  have hc_eq' : pluckerVec b₁.val.1 b₁.val.2 = (c : ℂ) • pluckerVec b₂.val.1 b₂.val.2 :=
    hc.symm
  have hsub₂₁ : W₂.1 ≤ W₁.1 := by
    rw [← b₁.prop.1, ← b₂.prop.1, Submodule.span_le]
    rintro u (rfl | rfl)
    · obtain ⟨e1, e2, e3, e4⟩ := plucker_eqs_of_smul hc_eq' (Or.inl rfl)
      exact mem_span_of_plucker_eqs hne1 e1 e2 e3 e4
    · obtain ⟨e1, e2, e3, e4⟩ := plucker_eqs_of_smul hc_eq' (Or.inr rfl)
      exact mem_span_of_plucker_eqs hne1 e1 e2 e3 e4
  exact Subtype.ext (le_antisymm hsub₁₂ hsub₂₁)

private lemma pluckerEmbed_surjective : Function.Surjective pluckerEmbed := by
  intro ⟨q, hq⟩
  set p := q.rep
  have hp : p ≠ 0 := Projectivization.rep_nonzero q
  have hquad : p 0 * p 5 - p 1 * p 4 + p 2 * p 3 = 0 := by
    rwa [← eval_pluckerQuadricPoly]
  have exists_pair : ∃ v w : Fin 4 → ℂ, ∃ c : ℂ, c ≠ 0 ∧ pluckerVec v w = c • p := by
    have hp_nz : p 0 ≠ 0 ∨ p 1 ≠ 0 ∨ p 2 ≠ 0 ∨ p 3 ≠ 0 ∨ p 4 ≠ 0 ∨ p 5 ≠ 0 := by
      by_contra h
      exact hp (ext_fin6
        (by_contra fun h0 => h (Or.inl h0))
        (by_contra fun h1 => h (Or.inr (Or.inl h1)))
        (by_contra fun h2 => h (Or.inr (Or.inr (Or.inl h2))))
        (by_contra fun h3 => h (Or.inr (Or.inr (Or.inr (Or.inl h3)))))
        (by_contra fun h4 => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))))
        (by_contra fun h5 => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5)))))))
    rcases hp_nz with hk | hk | hk | hk | hk | hk
    · refine ⟨![p 0, 0, -p 3, -p 4], ![0, p 0, p 1, p 2], p 0, hk, ?_⟩
      apply ext_fin6 <;> simp [pluckerVec] <;> (try ring)
      exact close_eq_neg hquad (by ring)
    · refine ⟨![p 1, p 3, 0, -p 5], ![0, p 0, p 1, p 2], p 1, hk, ?_⟩
      apply ext_fin6 <;> simp [pluckerVec] <;> (try ring)
      exact close_eq hquad (by ring)
    · refine ⟨![p 2, p 4, p 5, 0], ![0, p 0, p 1, p 2], p 2, hk, ?_⟩
      apply ext_fin6 <;> simp [pluckerVec] <;> (try ring)
      exact close_eq_neg hquad (by ring)
    · refine ⟨![-p 0, 0, p 3, p 4], ![-p 1, -p 3, 0, p 5], p 3, hk, ?_⟩
      apply ext_fin6 <;> simp [pluckerVec] <;> (try ring)
      exact close_eq_neg hquad (by ring)
    · refine ⟨![-p 0, 0, p 3, p 4], ![-p 2, -p 4, -p 5, 0], p 4, hk, ?_⟩
      apply ext_fin6 <;> simp [pluckerVec] <;> (try ring)
      exact close_eq hquad (by ring)
    · refine ⟨![-p 1, -p 3, 0, p 5], ![-p 2, -p 4, -p 5, 0], p 5, hk, ?_⟩
      apply ext_fin6 <;> simp [pluckerVec] <;> (try ring)
      exact close_eq_neg hquad (by ring)
  obtain ⟨v, w, c, hc0, hvw⟩ := exists_pair
  have hne : pluckerVec v w ≠ 0 := by
    rw [hvw]; exact smul_ne_zero hc0 hp
  have hli := linearIndependent_of_pluckerVec_ne_zero hne
  have hdim : Module.finrank ℂ (Submodule.span ℂ {v, w}) = 2 := by
    have hrange : {v, w} = Set.range ![v, w] := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]
  let W : Grassmannian24 := ⟨Submodule.span ℂ {v, w}, hdim⟩
  refine ⟨W, Subtype.ext ?_⟩
  let b := basisOfG24 W
  have hne_b := pluckerVec_ne_zero_of_linearIndependent b.prop.2
  have heq_b : Projectivization.mk ℂ (pluckerVec b.val.1 b.val.2) hne_b =
      Projectivization.mk ℂ (pluckerVec v w) hne :=
    plucker_mk_eq_of_same_span b.prop.1.symm hne_b hne
  change Projectivization.mk ℂ (pluckerVec b.val.1 b.val.2) hne_b = q
  rw [heq_b, ← Projectivization.mk_rep q, Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 c hc0, hvw.symm⟩

private lemma deriv_pluckerVec {A : Type} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (v : Fin 4 → A) (j : Fin 6) :
    D (pluckerVec v (fun i => D (v i)) j) = pluckerVec v (fun i => D (D (v i))) j := by
  fin_cases j <;> dsimp [pluckerVec] <;> simp [Derivation.leibniz] <;> ring

private lemma part2 :
    ∀ (A : Type) [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (v : Fin 4 → A),
      tangentVarietyDeriv D v ⊆ PluckerQuadric := by
  intro A _ _ D v
  refine zariskiClosure_subset_pluckerQuadric ?_
  rintro q ⟨_, ⟨x, rfl⟩, ⟨_, ⟨_, rfl⟩, a, b, hne, rfl⟩⟩
  have h1 : (fun j : Fin 6 => x (pluckerVec v (fun i => D (v i)) j)) =
      pluckerVec (evalVec x v) (evalVec x (fun i => D (v i))) := by
    ext j; fin_cases j <;> simp [pluckerVec, evalVec]
  have h2 : (fun j : Fin 6 => x (D (pluckerVec v (fun i => D (v i)) j))) =
      pluckerVec (evalVec x v) (evalVec x (fun i => D (D (v i)))) := by
    ext j
    rw [deriv_pluckerVec]
    fin_cases j <;> simp [pluckerVec, evalVec]
  have hcomb : a • (fun j => x (pluckerVec v (fun i => D (v i)) j)) +
      b • (fun j => x (D (pluckerVec v (fun i => D (v i)) j))) =
      pluckerVec (evalVec x v)
        (a • evalVec x (fun i => D (v i)) + b • evalVec x (fun i => D (D (v i)))) := by
    rw [h1, h2, pluckerVec_linear_comb]
  have hne' : pluckerVec (evalVec x v)
      (a • evalVec x (fun i => D (v i)) + b • evalVec x (fun i => D (D (v i)))) ≠ 0 := by
    rwa [← hcomb]
  have hmk : Projectivization.mk ℂ
      (a • (fun j => x (pluckerVec v (fun i => D (v i)) j)) +
        b • (fun j => x (D (pluckerVec v (fun i => D (v i)) j)))) hne =
      Projectivization.mk ℂ (pluckerVec (evalVec x v)
        (a • evalVec x (fun i => D (v i)) + b • evalVec x (fun i => D (D (v i))))) hne' := by
    congr 1
  rw [hmk]
  exact pluckerVec_mem_pluckerQuadric _ _ hne'

private lemma part3 :
    ∀ (v₀ v₁ v₂ : Fin 4 → ℂ),
      LinearIndependent ℂ ![v₀, v₁] →
      zariskiClosure (tangentLineJet v₀ v₁ v₂) ⊆ PluckerQuadric := by
  intro v₀ v₁ v₂ _
  refine zariskiClosure_subset_pluckerQuadric ?_
  rintro q ⟨a, b, hne, rfl⟩
  have hcomb : a • pluckerVec v₀ v₁ + b • ((2 : ℂ) • pluckerVec v₀ v₂) =
      pluckerVec v₀ (a • v₁ + (b * 2) • v₂) := by
    rw [smul_smul, pluckerVec_linear_comb]
  have hne' : pluckerVec v₀ (a • v₁ + (b * 2) • v₂) ≠ 0 := by
    rwa [← hcomb]
  have hmk : Projectivization.mk ℂ (a • pluckerVec v₀ v₁ + b • ((2 : ℂ) • pluckerVec v₀ v₂)) hne =
      Projectivization.mk ℂ (pluckerVec v₀ (a • v₁ + (b * 2) • v₂)) hne' := by
    congr 1
  rw [hmk]
  exact pluckerVec_mem_pluckerQuadric _ _ hne'

end OMA.P_mo_465987

open OMA.S_mo_465987 OMA.P_mo_465987 in
theorem OMA.solution : type_of% @OMA.S_mo_465987.main := by
  refine ⟨?_, part2, part3⟩
  refine ⟨pluckerEmbed, ⟨pluckerEmbed_injective, pluckerEmbed_surjective⟩, ?_⟩
  intro W v w hspan hli
  have hne := pluckerVec_ne_zero_of_linearIndependent hli
  refine ⟨hne, ?_⟩
  let b := basisOfG24 W
  have hne_b := pluckerVec_ne_zero_of_linearIndependent b.prop.2
  exact plucker_mk_eq_of_same_span (hspan.trans b.prop.1.symm) hne_b hne
