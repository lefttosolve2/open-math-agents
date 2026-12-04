import OMAStatements.S_mo_182129

-- Problem: Can one detect smoothness of $k$-forms with $k$-dimensional manifolds
-- Upstream: formal-conjectures statements/mo-182129.lean:0 (declaration OMA.S_mo_182129.main)
-- Credit: @Value-DD (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_182129

open Filter Topology

lemma key_eq (x y a b : ℝ → ℝ) (t₀ : ℝ) (n : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (hx : x t = (t - t₀) ^ n * a t) (hy : y t = (t - t₀) ^ n * b t) :
    x t ^ 3 / (x t ^ 2 + y t ^ 2) = (t - t₀) ^ n * (a t ^ 3 / (a t ^ 2 + b t ^ 2)) := by
  rw [hx, hy]
  by_cases hs : t - t₀ = 0
  · rw [hs, zero_pow (by omega)]; simp
  · have h2 : ((t - t₀) ^ n) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hs)
    rw [show ((t - t₀) ^ n * a t) ^ 3 = ((t - t₀) ^ n) ^ 2 * ((t - t₀) ^ n * a t ^ 3) by ring,
      show ((t - t₀) ^ n * a t) ^ 2 + ((t - t₀) ^ n * b t) ^ 2
        = ((t - t₀) ^ n) ^ 2 * (a t ^ 2 + b t ^ 2) by ring,
      mul_div_mul_left _ _ h2, mul_div_assoc]

lemma key_an (x y a b : ℝ → ℝ) (t₀ : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (ha : AnalyticAt ℝ a t₀) (hb : AnalyticAt ℝ b t₀) (hab : a t₀ ^ 2 + b t₀ ^ 2 ≠ 0)
    (hx : ∀ᶠ t in 𝓝 t₀, x t = (t - t₀) ^ n • a t)
    (hy : ∀ᶠ t in 𝓝 t₀, y t = (t - t₀) ^ n • b t) :
    AnalyticAt ℝ (fun t => x t ^ 3 / (x t ^ 2 + y t ^ 2)) t₀ := by
  have h : AnalyticAt ℝ (fun t => (t - t₀) ^ n * (a t ^ 3 / (a t ^ 2 + b t ^ 2))) t₀ := by
    apply AnalyticAt.mul (by fun_prop)
    exact (ha.pow 3).div ((ha.pow 2).add (hb.pow 2)) hab
  apply h.congr
  filter_upwards [hx, hy] with t h1 h2
  exact (key_eq x y a b t₀ n hn t (by simpa using h1) (by simpa using h2)).symm

lemma sq_add_ne (u v : ℝ) (h : u ≠ 0) : u ^ 2 + v ^ 2 ≠ 0 := by
  intro h0
  exact h (pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg u, sq_nonneg v]))

lemma core (x y : ℝ → ℝ) (t₀ : ℝ) (hx : AnalyticAt ℝ x t₀) (hy : AnalyticAt ℝ y t₀)
    (hx0 : x t₀ = 0) (hy0 : y t₀ = 0) :
    AnalyticAt ℝ (fun t => x t ^ 3 / (x t ^ 2 + y t ^ 2)) t₀ := by
  rcases le_total (analyticOrderAt x t₀) (analyticOrderAt y t₀) with h | h
  · by_cases htop : analyticOrderAt x t₀ = ⊤
    · rw [htop, top_le_iff] at h
      have e1 := analyticOrderAt_eq_top.mp htop
      have e2 := analyticOrderAt_eq_top.mp h
      apply (analyticAt_const (v := (0:ℝ))).congr
      filter_upwards [e1, e2] with t h1 h2
      simp [h1, h2]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      obtain ⟨a, ha, ha0, hxa⟩ := hx.analyticOrderAt_eq_natCast.mp hn.symm
      rw [← hn] at h
      obtain ⟨b, hb, hyb⟩ := (natCast_le_analyticOrderAt hy).mp h
      have hn1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exfalso; apply ha0
          have := hxa.self_of_nhds
          simpa [hx0] using this.symm
        · exact hpos
      exact key_an x y a b t₀ n hn1 ha hb (sq_add_ne _ _ ha0) hxa hyb
  · by_cases htop : analyticOrderAt y t₀ = ⊤
    · rw [htop, top_le_iff] at h
      have e1 := analyticOrderAt_eq_top.mp htop
      have e2 := analyticOrderAt_eq_top.mp h
      apply (analyticAt_const (v := (0:ℝ))).congr
      filter_upwards [e1, e2] with t h1 h2
      simp [h1, h2]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      obtain ⟨b, hb, hb0, hyb⟩ := hy.analyticOrderAt_eq_natCast.mp hn.symm
      rw [← hn] at h
      obtain ⟨a, ha, hxa⟩ := (natCast_le_analyticOrderAt hx).mp h
      have hn1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exfalso; apply hb0
          have := hyb.self_of_nhds
          simpa [hy0] using this.symm
        · exact hpos
      exact key_an x y a b t₀ n hn1 ha hb (by rw [add_comm]; exact sq_add_ne _ _ hb0) hxa hyb

noncomputable def gg (x : Coord 2) : ℝ := x 0 ^ 3 / (x 0 ^ 2 + x 1 ^ 2)

lemma gg_an (q : Coord 2) (hq : q 0 ^ 2 + q 1 ^ 2 ≠ 0) : AnalyticAt ℝ gg q := by
  have h0 : AnalyticAt ℝ (fun x : Coord 2 => x 0) q := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticAt q
  have h1 : AnalyticAt ℝ (fun x : Coord 2 => x 1) q := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).analyticAt q
  exact (h0.pow 3).div ((h0.pow 2).add (h1.pow 2)) hq

lemma gg_comp (f : Coord 1 → Coord 2) (U : Set (Coord 1)) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ⊤ f U) : ContDiffOn ℝ ⊤ (fun p => gg (f p)) U := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply AnalyticAt.contDiffAt
  have hfp : AnalyticAt ℝ f p := (hf.contDiffAt (hU.mem_nhds hp)).analyticAt
  by_cases hq : (f p) 0 ^ 2 + (f p) 1 ^ 2 ≠ 0
  · exact (gg_an (f p) hq).comp hfp
  · push Not at hq
    have hx0 : f p 0 = 0 := by nlinarith [sq_nonneg (f p 0), sq_nonneg (f p 1)]
    have hy0 : f p 1 = 0 := by nlinarith [sq_nonneg (f p 0), sq_nonneg (f p 1)]
    let e : ℝ →L[ℝ] Coord 1 := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℝ)
    have hep : e (p 0) = p := by
      funext i; fin_cases i; rfl
    have he : ∀ q : Coord 1, e (q 0) = q := by
      intro q; funext i; fin_cases i; rfl
    have hfe : AnalyticAt ℝ (fun t => f (e t)) (p 0) := by
      apply AnalyticAt.comp (g := f) (f := e)
      · rw [hep]; exact hfp
      · exact e.analyticAt _
    have hc := core (fun t => f (e t) 0) (fun t => f (e t) 1) (p 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).analyticAt _ |>.comp hfe)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).analyticAt _ |>.comp hfe)
      (by simp only [hep]; exact hx0) (by simp only [hep]; exact hy0)
    have hpr : AnalyticAt ℝ (fun q : Coord 1 => q 0) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).analyticAt p
    have := AnalyticAt.comp (f := fun q : Coord 1 => q 0) (x := p) hc hpr
    convert this using 1
    funext q
    simp only [Function.comp, he, gg]

lemma gg_not_diff : ¬ DifferentiableAt ℝ gg 0 := by
  intro h
  have hline : ∀ v : Coord 2, HasDerivAt (fun t : ℝ => gg (t • v)) (fderiv ℝ gg 0 v) 0 := by
    intro v
    have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const v
    have h2 : HasFDerivAt gg (fderiv ℝ gg 0) ((0:ℝ) • v) := by simpa using h.hasFDerivAt
    exact h2.comp_hasDerivAt (0:ℝ) h1
  have e1 : (fun t : ℝ => gg (t • ![1, 0])) = fun t => t := by
    funext t
    rcases eq_or_ne t 0 with rfl | ht
    · simp [gg]
    · simp [gg]; field_simp
  have e2 : (fun t : ℝ => gg (t • ![0, 1])) = fun t => 0 := by
    funext t
    simp [gg]
  have e3 : (fun t : ℝ => gg (t • ![1, 1])) = fun t => t / 2 := by
    funext t
    rcases eq_or_ne t 0 with rfl | ht
    · simp [gg]
    · simp [gg]; field_simp; ring
  have d1 := hline ![1, 0]
  have d2 := hline ![0, 1]
  have d3 := hline ![1, 1]
  rw [e1] at d1
  rw [e2] at d2
  rw [e3] at d3
  have u1 := d1.unique (hasDerivAt_id' 0)
  have u2 := d2.unique (hasDerivAt_const 0 (0:ℝ))
  have u3 := d3.unique ((hasDerivAt_id' (0:ℝ)).div_const 2)
  have hsum : (![1, 1] : Coord 2) = ![1, 0] + ![0, 1] := by
    funext i; fin_cases i <;> simp
  rw [hsum, map_add] at u3
  linarith

noncomputable def phi : Form 2 1 :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Coord 2) (F := ℝ) (ι := Fin 1) 0
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)

noncomputable def om (x : Coord 2) : Form 2 1 := gg x • phi

noncomputable def TT : (Coord 1 →L[ℝ] Coord 2) →L[ℝ] Form 1 1 :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Coord 1) (F := ℝ) (ι := Fin 1)
      0).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (ContinuousLinearMap.compL ℝ (Coord 1) (Coord 2) ℝ
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0))

lemma om_pull (x : Coord 2) (L : Coord 1 →L[ℝ] Coord 2) :
    (om x).compContinuousLinearMap L = gg x • TT L := by
  ext v
  simp [om, phi, TT]

theorem disproof_proof : ¬ (∀ (n k : ℕ), 1 ≤ k →
      ∀ (V : Set (Coord n)), IsOpen V →
        ∀ (ω : Coord n → Form n k),
          (∀ (m : ℕ), m ≤ k →
            ∀ (U : Set (Coord m)), IsOpen U →
              ∀ (f : Coord m → Coord n), ContDiffOn ℝ ⊤ f U → Set.MapsTo f U V →
                ContDiffOn ℝ ⊤
                  (fun p => (ω (f p)).compContinuousLinearMap (fderivWithin ℝ f U p)) U) →
          ContDiffOn ℝ ⊤ ω V) := by
  intro H
  have hom := H 2 1 le_rfl Set.univ isOpen_univ om ?_
  · apply gg_not_diff
    have hd : DifferentiableAt ℝ om 0 :=
      (hom.contDiffAt Filter.univ_mem).differentiableAt (by simp)
    have hv := (ContinuousAlternatingMap.apply (𝕜 := ℝ) (E := Coord 2) (F := ℝ) (ι := Fin 1)
      (fun _ => Pi.single 0 1)).differentiableAt.comp (0 : Coord 2) hd
    have heq : (ContinuousAlternatingMap.apply (𝕜 := ℝ) (E := Coord 2) (F := ℝ) (ι := Fin 1)
        (fun _ => Pi.single 0 1)) ∘ om = gg := by
      funext x
      simp [om, phi]
    rw [heq] at hv
    exact hv
  · intro m hm U hU f hf _
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · refine (contDiffOn_const (c := (om (f 0)).compContinuousLinearMap
        (fderivWithin ℝ f U 0))).congr ?_
      intro p _
      rw [Subsingleton.elim p 0]
    · have hd : ContDiffOn ℝ ⊤ (fderivWithin ℝ f U) U :=
        hf.fderivWithin hU.uniqueDiffOn le_top
      refine ((gg_comp f U hU hf).smul (TT.contDiff.comp_contDiffOn hd)).congr ?_
      intro p _
      exact om_pull (f p) _


end OMA.S_mo_182129

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182129.main) :=
  OMA.S_mo_182129.disproof_proof
