import OMAStatements.S_mo_212920

/-! Proof of MathOverflow 212920: for any Dold fibration `p : B → B'` and map `f : A' → B'`
in the category of all topological spaces, the canonical inclusion from the strict pullback
into the mapping-path homotopy pullback is a `HomotopyEquiv`, hence induces bijections on
`ZerothHomotopy` and all `HomotopyGroup.Pi`, giving weak homotopy equivalences in both directions. -/

open scoped unitInterval Topology Topology.Homotopy
open OMA.S_mo_212920 ContinuousMap

noncomputable section

private lemma dold_pullback_homotopyEquiv {B B' A' : Type} [TopologicalSpace B]
    [TopologicalSpace B'] [TopologicalSpace A'] (p : C(B, B')) (f : C(A', B'))
    (hp : DoldFibration p) :
    ∃ he : StrictPullback p f ≃ₕ MappingPullback p f, he.toFun = canonicalMap p f := by
  let g : C(MappingPullback p f, B) :=
    ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
  let H₀ : C(I × MappingPullback p f, B') :=
    ⟨fun tz => tz.2.1.2.1 tz.1,
      continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_snd))).prodMk continuous_fst)⟩
  obtain ⟨Htilde, K, hHp, hK0, hK1, hKp⟩ := hp (MappingPullback p f) g H₀ fun z => z.2.1.symm
  let r : C(MappingPullback p f, StrictPullback p f) :=
    ⟨fun z => ⟨(Htilde (1, z), z.1.2.2), (hHp 1 z).trans z.2.2⟩,
      Continuous.subtype_mk
        ((Htilde.continuous.comp (continuous_const.prodMk continuous_id)).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))) _⟩
  let i := canonicalMap p f
  have hleft : (r.comp i).Homotopic (ContinuousMap.id (StrictPullback p f)) := by
    have hmid : ∀ x : StrictPullback p f, p (Htilde (0, i x)) = f x.1.2 := fun x => by
      have h := hHp 0 (i x); change p (Htilde (0, i x)) = (i x).1.2.1 0 at h; rw [h]; exact x.2
    let mid : C(StrictPullback p f, StrictPullback p f) :=
      ⟨fun x => ⟨(Htilde (0, i x), x.1.2), hmid x⟩,
        Continuous.subtype_mk ((Htilde.continuous.comp (continuous_const.prodMk i.continuous)).prodMk
          (continuous_snd.comp continuous_subtype_val)) hmid⟩
    have hL1 : ∀ sx : I × StrictPullback p f, p (K (sx.1, i sx.2)) = f sx.2.1.2 := fun sx => by
      rw [hKp]; change p sx.2.1.1 = f sx.2.1.2; exact sx.2.2
    let L1 : (ContinuousMap.id (StrictPullback p f)).Homotopy mid :=
      { toFun := fun sx => ⟨(K (sx.1, i sx.2), sx.2.1.2), hL1 sx⟩
        continuous_toFun := Continuous.subtype_mk
          ((K.continuous.comp (continuous_fst.prodMk (i.continuous.comp continuous_snd))).prodMk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))) hL1
        map_zero_left := fun x => Subtype.ext (Prod.ext (hK0 (i x)) rfl)
        map_one_left := fun x => Subtype.ext (Prod.ext (hK1 (i x)) rfl) }
    have hL2 : ∀ sx : I × StrictPullback p f, p (Htilde (sx.1, i sx.2)) = f sx.2.1.2 := fun sx => by
      have h := hHp sx.1 (i sx.2); change p (Htilde (sx.1, i sx.2)) = (i sx.2).1.2.1 sx.1 at h
      rw [h]; exact sx.2.2
    let L2 : mid.Homotopy (r.comp i) :=
      { toFun := fun sx => ⟨(Htilde (sx.1, i sx.2), sx.2.1.2), hL2 sx⟩
        continuous_toFun := Continuous.subtype_mk
          ((Htilde.continuous.comp (continuous_fst.prodMk (i.continuous.comp continuous_snd))).prodMk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))) hL2
        map_zero_left := fun x => rfl
        map_one_left := fun x => rfl }
    exact ContinuousMap.Homotopic.symm ⟨L1.trans L2⟩
  have hright : (i.comp r).Homotopic (ContinuousMap.id (MappingPullback p f)) := by
    let mid : C(MappingPullback p f, MappingPullback p f) :=
      ⟨fun z => ⟨(Htilde (0, z), z.1.2.1, z.1.2.2),
          by have h := hHp 0 z; change p (Htilde (0, z)) = z.1.2.1 0 at h; exact h, z.2.2⟩,
        Continuous.subtype_mk
          ((Htilde.continuous.comp (continuous_const.prodMk continuous_id)).prodMk
            (continuous_snd.comp continuous_subtype_val)) _⟩
    let R1 : (ContinuousMap.id (MappingPullback p f)).Homotopy mid :=
      { toFun := fun sz => ⟨(K (sz.1, sz.2), sz.2.1.2.1, sz.2.1.2.2),
          by rw [hKp]; exact sz.2.2.1, sz.2.2.2⟩
        continuous_toFun := Continuous.subtype_mk
          ((K.continuous.comp continuous_id).prodMk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))) _
        map_zero_left := fun z => Subtype.ext (Prod.ext (hK0 z) rfl)
        map_one_left := fun z => Subtype.ext (Prod.ext (hK1 z) rfl) }
    let interp (s t : I) : I :=
      ⟨(s : ℝ) + (1 - (s : ℝ)) * (t : ℝ),
        ⟨by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2], by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩⟩
    have hinterp : Continuous (fun p : (I × MappingPullback p f) × I => p.1.2.1.2.1 (interp p.1.1 p.2)) :=
      continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).prodMk
          (Continuous.subtype_mk (by fun_prop) _))
    let pathFun (sz : I × MappingPullback p f) : C(I, B') :=
      ⟨fun t => sz.2.1.2.1 (interp sz.1 t), hinterp.comp (continuous_const.prodMk continuous_id)⟩
    have hpathCont : Continuous pathFun := continuous_of_continuous_uncurry pathFun hinterp
    let R2 : mid.Homotopy (i.comp r) :=
      { toFun := fun sz => ⟨(Htilde (sz.1, sz.2), pathFun sz, sz.2.1.2.2),
          ⟨by have h := hHp sz.1 sz.2
              change p (Htilde (sz.1, sz.2)) = sz.2.1.2.1 sz.1 at h
              change p (Htilde (sz.1, sz.2)) = sz.2.1.2.1 (interp sz.1 0)
              have hi0 : interp sz.1 0 = sz.1 := Subtype.ext (by dsimp [interp]; ring)
              rw [hi0, h],
            by change sz.2.1.2.1 (interp sz.1 1) = f sz.2.1.2.2
               have hi1 : interp sz.1 1 = 1 := Subtype.ext (by dsimp [interp]; ring)
               rw [hi1]; exact sz.2.2.2⟩⟩
        continuous_toFun := Continuous.subtype_mk
          (Htilde.continuous.prodMk (hpathCont.prodMk
            (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))) _
        map_zero_left := fun z => Subtype.ext (Prod.ext rfl (Prod.ext (by
          ext t; change z.1.2.1 (interp 0 t) = z.1.2.1 t
          congr 1; exact Subtype.ext (by dsimp [interp]; ring)) rfl))
        map_one_left := fun z => Subtype.ext (Prod.ext rfl (Prod.ext (by
          ext t; change z.1.2.1 (interp 1 t) = p (Htilde (1, z))
          have hi1 : interp 1 t = 1 := Subtype.ext (by dsimp [interp]; ring)
          have h1 := hHp 1 z
          change p (Htilde (1, z)) = z.1.2.1 1 at h1
          rw [hi1]; exact h1.symm) rfl)) }
    exact ContinuousMap.Homotopic.symm ⟨R1.trans R2⟩
  exact ⟨⟨i, r, hleft, hright⟩, rfl⟩

private def cubeMax {n : ℕ} (t : Fin (n + 1) → I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => |2 * (t i : ℝ) - 1|

private lemma continuous_cubeMax {n : ℕ} : Continuous (cubeMax (n := n)) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ =>
    ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const).abs

private lemma cubeMax_le_one {n : ℕ} (t : Fin (n + 1) → I) : cubeMax t ≤ 1 :=
  Finset.sup'_le _ _ fun i _ => abs_le.mpr
    ⟨by linarith [(t i).2.1, (t i).2.2], by linarith [(t i).2.1, (t i).2.2]⟩

private lemma cubeMax_nonneg {n : ℕ} (t : Fin (n + 1) → I) : 0 ≤ cubeMax t :=
  le_trans (abs_nonneg _) (Finset.le_sup' (fun i => |2 * (t i : ℝ) - 1|) (Finset.mem_univ 0))

private lemma cubeMax_eq_one_iff {n : ℕ} (t : Fin (n + 1) → I) :
    cubeMax t = 1 ↔ t ∈ Cube.boundary (Fin (n + 1)) := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty
      fun i => |2 * (t i : ℝ) - 1|
    change cubeMax t = |2 * (t i : ℝ) - 1| at hi; rw [h] at hi
    refine ⟨i, ?_⟩
    rcases abs_eq zero_le_one |>.mp hi.symm with hpos | hneg
    · exact Or.inr (Subtype.ext (by change (t i : ℝ) = 1; linarith))
    · exact Or.inl (Subtype.ext (by change (t i : ℝ) = 0; linarith))
  · rintro ⟨i, hi | hi⟩
    · refine le_antisymm (cubeMax_le_one t) ?_
      have hle := Finset.le_sup' (fun j => |2 * (t j : ℝ) - 1|) (Finset.mem_univ i)
      rw [hi] at hle; norm_num at hle; exact hle
    · refine le_antisymm (cubeMax_le_one t) ?_
      have hle := Finset.le_sup' (fun j => |2 * (t j : ℝ) - 1|) (Finset.mem_univ i)
      rw [hi] at hle; norm_num at hle; exact hle

private def rescale {n : ℕ} (r : ℝ) (t : Fin (n + 1) → I) : Fin (n + 1) → I :=
  fun i => Set.projIcc 0 1 zero_le_one (((t i : ℝ) - 1 / 2) / r + 1 / 2)

private lemma continuous_rescale {n : ℕ} {α : Type*} [TopologicalSpace α]
    {r : α → ℝ} (hr : Continuous r) (hr0 : ∀ a, r a ≠ 0)
    {t : α → Fin (n + 1) → I} (ht : Continuous t) :
    Continuous (fun a => rescale (r a) (t a)) :=
  continuous_pi fun i => continuous_projIcc.comp
    ((((continuous_subtype_val.comp ((continuous_apply i).comp ht)).sub continuous_const).div
      hr hr0).add continuous_const)

private lemma rescale_one {n : ℕ} (t : Fin (n + 1) → I) : rescale 1 t = t := by
  funext i; dsimp [rescale]; simp only [div_one, sub_add_cancel]
  exact Set.projIcc_of_mem zero_le_one (t i).2

private lemma rescale_eq_of_le {n : ℕ} {r : ℝ} (hr : 0 < r) {t : Fin (n + 1) → I}
    (ht : cubeMax t ≤ r) (i : Fin (n + 1)) :
    (rescale r t i : ℝ) = ((t i : ℝ) - 1 / 2) / r + 1 / 2 := by
  have hi := abs_le.mp <| le_trans (Finset.le_sup' (fun j => |2 * (t j : ℝ) - 1|) (Finset.mem_univ i)) ht
  have hmem : ((t i : ℝ) - 1 / 2) / r + 1 / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · rw [← sub_nonneg]; have : ((t i : ℝ) - 1 / 2) / r + 1 / 2 - 0 = (2 * (t i : ℝ) - 1 + r) / (2 * r) := by
        field_simp; ring
      rw [this]; exact div_nonneg (by linarith) (by linarith)
    · have : 1 - (((t i : ℝ) - 1 / 2) / r + 1 / 2) = (r - (2 * (t i : ℝ) - 1)) / (2 * r) := by
        field_simp; ring
      rw [← sub_nonneg, this]; exact div_nonneg (by linarith) (by linarith)
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

private lemma rescale_boundary {n : ℕ} {r : ℝ} (hr : 0 < r) {t : Fin (n + 1) → I}
    (ht : cubeMax t = r) : rescale r t ∈ Cube.boundary (Fin (n + 1)) := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty
    fun i => |2 * (t i : ℝ) - 1|
  change cubeMax t = |2 * (t i : ℝ) - 1| at hi; rw [ht] at hi
  refine ⟨i, ?_⟩
  rcases abs_eq hr.le |>.mp hi.symm with hpos | hneg
  · right; apply Subtype.ext; change (rescale r t i : ℝ) = 1; rw [rescale_eq_of_le hr ht.le i]
    have : 2 * (t i : ℝ) - 1 = r := hpos; field_simp; linarith
  · left; apply Subtype.ext; change (rescale r t i : ℝ) = 0; rw [rescale_eq_of_le hr ht.le i]
    have : 2 * (t i : ℝ) - 1 = -r := hneg; field_simp; linarith

private lemma cubeMax_rescale {n : ℕ} {r : ℝ} (hr : 0 < r) {t : Fin (n + 1) → I}
    (ht : cubeMax t ≤ r) : cubeMax (rescale r t) = cubeMax t / r := by
  dsimp [cubeMax]
  have h1 : (fun i => |2 * (rescale r t i : ℝ) - 1|) = (fun i => |2 * (t i : ℝ) - 1| / r) := by
    ext i; rw [rescale_eq_of_le hr ht i]
    have : 2 * (((t i : ℝ) - 1 / 2) / r + 1 / 2) - 1 = (2 * (t i : ℝ) - 1) / r := by field_simp; ring
    rw [this, abs_div, abs_of_pos hr]
  rw [h1]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i => |2 * (t i : ℝ) - 1| / r) * r =
      Finset.univ.sup' Finset.univ_nonempty (fun i => |2 * (t i : ℝ) - 1|) := by
    apply le_antisymm
    · rw [← le_div_iff₀ hr]
      exact Finset.sup'_le _ _ fun i _ => div_le_div_of_nonneg_right
        (Finset.le_sup' (fun j => |2 * (t j : ℝ) - 1|) (Finset.mem_univ i)) hr.le
    · rw [Finset.sup'_le_iff]; intro i _; rw [← div_le_iff₀ hr]
      exact Finset.le_sup' (fun j => |2 * (t j : ℝ) - 1| / r) (Finset.mem_univ i)
  exact eq_div_of_mul_eq hr.ne' hsup

private lemma rescale_half_half {n : ℕ} {t : Fin (n + 1) → I} (ht : cubeMax t ≤ 1 / 4) :
    rescale (1 / 2) (rescale (1 / 2) t) = rescale (1 / 4) t := by
  have ht1 : cubeMax t ≤ 1 / 2 := ht.trans (by norm_num)
  have ht2 : cubeMax (rescale (1 / 2) t) ≤ 1 / 2 := by rw [cubeMax_rescale (by norm_num) ht1]; linarith
  ext i
  rw [rescale_eq_of_le (by norm_num) ht2 i, rescale_eq_of_le (by norm_num) ht1 i,
    rescale_eq_of_le (by norm_num) ht i]
  ring

private def whiskerLoop {n : ℕ} {X : Type} [TopologicalSpace X] {a b : X}
    (γ : Path a b) (φ : Ω^ (Fin (n + 1)) X b) : Ω^ (Fin (n + 1)) X a :=
  ⟨⟨fun t => if cubeMax t ≤ 1 / 2 then φ (rescale (1 / 2) t) else γ.extend (2 * (1 - cubeMax t)), by
      refine Continuous.if_le ?_ ?_ continuous_cubeMax continuous_const fun t ht => ?_
      · exact φ.1.continuous.comp (continuous_rescale continuous_const (fun _ => by norm_num) continuous_id)
      · exact γ.continuous_extend.comp (continuous_const.mul (continuous_const.sub continuous_cubeMax))
      · have hφ : φ (rescale (1 / 2) t) = b := φ.2 _ (rescale_boundary (by norm_num) ht)
        have h1 : 2 * (1 - cubeMax t) = 1 := by linarith
        rw [hφ, h1, Path.extend_one]⟩,
    fun t ht => by
      have hm : cubeMax t = 1 := (cubeMax_eq_one_iff t).mpr ht
      change (if cubeMax t ≤ 1 / 2 then _ else γ.extend (2 * (1 - cubeMax t))) = a
      rw [if_neg (by linarith), hm, sub_self, mul_zero, Path.extend_zero]⟩

private lemma whiskerLoop_homotopy {n : ℕ} {X : Type} [TopologicalSpace X] {a b : X}
    (γ : Path a b) {φ₁ φ₂ : Ω^ (Fin (n + 1)) X b} (h : GenLoop.Homotopic φ₁ φ₂) :
    GenLoop.Homotopic (whiskerLoop γ φ₁) (whiskerLoop γ φ₂) := by
  obtain ⟨H⟩ := h
  refine ⟨{
    toFun := fun ut => if cubeMax ut.2 ≤ 1 / 2
      then H (ut.1, rescale (1 / 2) ut.2) else γ.extend (2 * (1 - cubeMax ut.2))
    continuous_toFun := by
      refine Continuous.if_le ?_ ?_ (continuous_cubeMax.comp continuous_snd) continuous_const fun ut hut => ?_
      · exact H.continuous.comp (continuous_fst.prodMk
          (continuous_rescale continuous_const (fun _ => by norm_num) continuous_snd))
      · exact γ.continuous_extend.comp
          (continuous_const.mul (continuous_const.sub (continuous_cubeMax.comp continuous_snd)))
      · have hH : H (ut.1, rescale (1 / 2) ut.2) = b :=
          (H.eq_fst ut.1 (rescale_boundary (by norm_num) hut)).trans
            (φ₁.2 _ (rescale_boundary (by norm_num) hut))
        have h1 : 2 * (1 - cubeMax ut.2) = 1 := by linarith
        rw [hH, h1, Path.extend_one]
    map_zero_left := fun t => by dsimp [whiskerLoop]; split_ifs with h1 <;> [exact H.apply_zero _; rfl]
    map_one_left := fun t => by dsimp [whiskerLoop]; split_ifs with h1 <;> [exact H.apply_one _; rfl]
    prop' := fun u t ht => by
      have hm : cubeMax t = 1 := (cubeMax_eq_one_iff t).mpr ht
      change (if cubeMax t ≤ 1 / 2 then _ else _) =
        if cubeMax t ≤ 1 / 2 then φ₁ (rescale (1 / 2) t) else γ.extend (2 * (1 - cubeMax t))
      rw [hm, if_neg (by norm_num : ¬((1 : ℝ) ≤ 1 / 2)), if_neg (by norm_num : ¬((1 : ℝ) ≤ 1 / 2))] }⟩

private def whiskerPi {n : ℕ} {X : Type} [TopologicalSpace X] {a b : X}
    (γ : Path a b) : π_ (n + 1) X b → π_ (n + 1) X a :=
  Quotient.lift (fun φ => Quotient.mk (GenLoop.Homotopic.setoid (Fin (n + 1)) a) (whiskerLoop γ φ))
    fun _ _ h => Quotient.sound (whiskerLoop_homotopy γ h)

private lemma whiskerPi_refl {n : ℕ} {X : Type} [TopologicalSpace X] (b : X)
    (u : π_ (n + 1) X b) : whiskerPi (n := n) (Path.refl b) u = u := by
  induction u using Quotient.ind with | _ φ =>
  apply Quotient.sound
  let r (u : I) : ℝ := (1 + (u : ℝ)) / 2
  have hr_pos : ∀ u : I, 0 < r u := fun u => by dsimp [r]; linarith [u.2.1]
  have hr_cont : Continuous (fun p : I × (Fin (n + 1) → I) => r p.1) :=
    ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const 2)
  refine ⟨{
    toFun := fun ut => if cubeMax ut.2 ≤ r ut.1 then φ (rescale (r ut.1) ut.2) else b
    continuous_toFun := by
      refine Continuous.if_le ?_ continuous_const (continuous_cubeMax.comp continuous_snd) hr_cont
        fun ut hut => ?_
      · exact φ.1.continuous.comp (continuous_rescale hr_cont (fun p => (hr_pos p.1).ne') continuous_snd)
      · exact φ.2 _ (rescale_boundary (hr_pos ut.1) hut)
    map_zero_left := fun t => by
      have hr0 : r 0 = 1 / 2 := by dsimp [r]; norm_num
      change (if cubeMax t ≤ r 0 then φ (rescale (r 0) t) else b) =
        if cubeMax t ≤ 1 / 2 then φ (rescale (1 / 2) t) else (Path.refl b).extend (2 * (1 - cubeMax t))
      rw [hr0]; by_cases h1 : cubeMax t ≤ 1 / 2
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1, Path.refl_extend]; rfl
    map_one_left := fun t => by
      have hr1 : r 1 = 1 := by dsimp [r]; norm_num
      rw [hr1, if_pos (cubeMax_le_one t), rescale_one]; rfl
    prop' := fun u t ht => by
      have hm : cubeMax t = 1 := (cubeMax_eq_one_iff t).mpr ht
      change (if cubeMax t ≤ r u then _ else b) =
        if cubeMax t ≤ 1 / 2 then φ (rescale (1 / 2) t) else (Path.refl b).extend (2 * (1 - cubeMax t))
      rw [hm, if_neg (by norm_num : ¬((1 : ℝ) ≤ 1 / 2)), Path.refl_extend]
      by_cases hle : (1 : ℝ) ≤ r u
      · have h1 : r u = 1 := le_antisymm (by dsimp [r]; linarith [u.2.2]) hle
        rw [if_pos hle, h1, rescale_one]; exact φ.2 t ht
      · rw [if_neg hle]; rfl }⟩

private lemma whiskerPi_homotopic {n : ℕ} {X : Type} [TopologicalSpace X] {a b : X}
    {γ₁ γ₂ : Path a b} (h : γ₁.Homotopic γ₂) (u : π_ (n + 1) X b) :
    whiskerPi (n := n) γ₁ u = whiskerPi (n := n) γ₂ u := by
  obtain ⟨H⟩ := h
  induction u using Quotient.ind with | _ φ =>
  apply Quotient.sound
  refine ⟨{
    toFun := fun ut => if cubeMax ut.2 ≤ 1 / 2
      then φ (rescale (1 / 2) ut.2)
      else H (ut.1, Set.projIcc 0 1 zero_le_one (2 * (1 - cubeMax ut.2)))
    continuous_toFun := by
      refine Continuous.if_le ?_ ?_ (continuous_cubeMax.comp continuous_snd) continuous_const fun ut hut => ?_
      · exact φ.1.continuous.comp (continuous_rescale continuous_const (fun _ => by norm_num) continuous_snd)
      · exact H.continuous.comp (continuous_fst.prodMk
          (continuous_projIcc.comp (continuous_const.mul (continuous_const.sub (continuous_cubeMax.comp continuous_snd)))))
      · have hφ : φ (rescale (1 / 2) ut.2) = b := φ.2 _ (rescale_boundary (by norm_num) hut)
        have hp1 : Set.projIcc 0 1 zero_le_one (2 * (1 - cubeMax ut.2)) = 1 :=
          Set.projIcc_of_right_le zero_le_one (by linarith)
        have hH1 : H (ut.1, 1) = b := (H.prop' ut.1 1 (by simp)).trans γ₁.target
        rw [hφ, hp1, hH1]
    map_zero_left := fun t => by
      change (if cubeMax t ≤ 1 / 2 then _ else _) =
        if cubeMax t ≤ 1 / 2 then φ (rescale (1 / 2) t) else γ₁.extend (2 * (1 - cubeMax t))
      by_cases h1 : cubeMax t ≤ 1 / 2
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1, H.apply_zero]; rfl
    map_one_left := fun t => by
      change (if cubeMax t ≤ 1 / 2 then _ else _) =
        if cubeMax t ≤ 1 / 2 then φ (rescale (1 / 2) t) else γ₂.extend (2 * (1 - cubeMax t))
      by_cases h1 : cubeMax t ≤ 1 / 2
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1, H.apply_one]; rfl
    prop' := fun u t ht => by
      have hm : cubeMax t = 1 := (cubeMax_eq_one_iff t).mpr ht
      change (if cubeMax t ≤ 1 / 2 then _ else _) =
        if cubeMax t ≤ 1 / 2 then φ (rescale (1 / 2) t) else γ₁.extend (2 * (1 - cubeMax t))
      have hp0 : Set.projIcc 0 1 zero_le_one (2 * (1 - (1 : ℝ))) = 0 := by
        rw [sub_self, mul_zero]; exact Set.projIcc_left zero_le_one
      have hH0 : H (u, 0) = a := (H.prop' u 0 (by simp)).trans γ₁.source
      dsimp only
      rw [hm, if_neg (by norm_num : ¬((1 : ℝ) ≤ 1 / 2)), if_neg (by norm_num : ¬((1 : ℝ) ≤ 1 / 2)),
        hp0, hH0, sub_self, mul_zero, Path.extend_zero] }⟩

private lemma whiskerPi_trans {n : ℕ} {X : Type} [TopologicalSpace X] {a b c : X}
    (γ : Path a b) (δ : Path b c) (u : π_ (n + 1) X c) :
    whiskerPi (n := n) (γ.trans δ) u = whiskerPi (n := n) γ (whiskerPi (n := n) δ u) := by
  induction u using Quotient.ind with | _ φ =>
  apply Quotient.sound; apply GenLoop.Homotopic.symm
  let r (u : I) : ℝ := (1 + (u : ℝ)) / 4
  let s (u : I) : ℝ := (2 + (u : ℝ)) / 4
  have hr_pos : ∀ u : I, 0 < r u := fun u => by dsimp [r]; linarith [u.2.1]
  have hs_lt : ∀ u : I, s u < 1 := fun u => by dsimp [s]; linarith [u.2.2]
  have hr_cont : Continuous (fun p : I × (Fin (n + 1) → I) => r p.1) :=
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const 4
  have hs_cont : Continuous (fun p : I × (Fin (n + 1) → I) => s p.1) :=
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const 4
  refine ⟨{
    toFun := fun ut =>
      if cubeMax ut.2 ≤ r ut.1 then φ (rescale (r ut.1) ut.2)
      else if cubeMax ut.2 ≤ s ut.1 then δ.extend (4 * (s ut.1 - cubeMax ut.2))
      else γ.extend ((1 - cubeMax ut.2) / (1 - s ut.1))
    continuous_toFun := by
      refine Continuous.if_le ?_ ?_ (continuous_cubeMax.comp continuous_snd) hr_cont fun ut hut => ?_
      · exact φ.1.continuous.comp (continuous_rescale hr_cont (fun p => (hr_pos p.1).ne') continuous_snd)
      · refine Continuous.if_le ?_ ?_ (continuous_cubeMax.comp continuous_snd) hs_cont fun ut hut2 => ?_
        · exact δ.continuous_extend.comp (continuous_const.mul (hs_cont.sub (continuous_cubeMax.comp continuous_snd)))
        · exact γ.continuous_extend.comp ((continuous_const.sub (continuous_cubeMax.comp continuous_snd)).div
            (continuous_const.sub hs_cont) (fun p => sub_ne_zero.mpr (hs_lt p.1).ne'))
        · have h0 : 4 * (s ut.1 - cubeMax ut.2) = 0 := by linarith
          have h1 : (1 - cubeMax ut.2) / (1 - s ut.1) = 1 := by
            rw [hut2]; exact div_self (sub_ne_zero.mpr (hs_lt ut.1).ne')
          rw [h0, h1, Path.extend_zero, Path.extend_one]
      · have hle : cubeMax ut.2 ≤ s ut.1 := by rw [hut]; dsimp [r, s]; linarith
        have hφ : φ (rescale (r ut.1) ut.2) = c := φ.2 _ (rescale_boundary (hr_pos ut.1) hut)
        have h1 : 4 * (s ut.1 - cubeMax ut.2) = 1 := by rw [hut]; dsimp [r, s]; ring
        rw [if_pos hle, hφ, h1, Path.extend_one]
    map_zero_left := fun t => by
      have hr0 : r 0 = 1 / 4 := by dsimp [r]; norm_num
      have hs0 : s 0 = 1 / 2 := by dsimp [s]; norm_num
      rw [hr0, hs0]
      change (if cubeMax t ≤ 1 / 4 then φ (rescale (1 / 4) t)
        else if cubeMax t ≤ 1 / 2 then δ.extend (4 * (1 / 2 - cubeMax t))
        else γ.extend ((1 - cubeMax t) / (1 - 1 / 2))) =
        if cubeMax t ≤ 1 / 2 then
          (if cubeMax (rescale (1 / 2) t) ≤ 1 / 2 then φ (rescale (1 / 2) (rescale (1 / 2) t))
          else δ.extend (2 * (1 - cubeMax (rescale (1 / 2) t))))
        else γ.extend (2 * (1 - cubeMax t))
      by_cases h2 : cubeMax t ≤ 1 / 2
      · have hsc : cubeMax (rescale (1 / 2) t) = 2 * cubeMax t := by rw [cubeMax_rescale (by norm_num) h2]; ring
        by_cases h1 : cubeMax t ≤ 1 / 4
        · have hsc' : cubeMax (rescale (1 / 2) t) ≤ 1 / 2 := by rw [hsc]; linarith
          rw [if_pos h1, if_pos h2, if_pos hsc', rescale_half_half h1]
        · have hsc' : ¬(cubeMax (rescale (1 / 2) t) ≤ 1 / 2) := by rw [hsc]; linarith
          rw [if_neg h1, if_pos h2, if_pos h2, if_neg hsc', hsc]; congr 1; ring
      · rw [if_neg (by linarith), if_neg h2, if_neg h2]; congr 1; ring
    map_one_left := fun t => by
      have hr1 : r 1 = 1 / 2 := by dsimp [r]; norm_num
      have hs1 : s 1 = 3 / 4 := by dsimp [s]; norm_num
      rw [hr1, hs1]
      dsimp [whiskerLoop]
      by_cases h1 : cubeMax t ≤ 1 / 2
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        have h21 : 2 * (1 - cubeMax t) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [cubeMax_le_one t], by linarith⟩
        rw [Path.extend_apply _ h21, Path.trans_apply]
        by_cases h34 : cubeMax t ≤ 3 / 4
        · rw [if_pos h34]; split_ifs with hle
          · dsimp at hle; rw [show 4 * (3 / 4 - cubeMax t) = 0 by linarith, Path.extend_zero]
            trans γ 1; · exact γ.target.symm
            · congr 1; exact Subtype.ext (by dsimp; change 1 = 2 * (2 * (1 - cubeMax t)); linarith)
          · dsimp at hle; have hm : 4 * (3 / 4 - cubeMax t) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
            rw [Path.extend_apply _ hm]; congr 1; exact Subtype.ext (by dsimp; ring)
        · rw [if_neg h34]; split_ifs with hle
          · dsimp at hle; have hm : (1 - cubeMax t) / (1 - 3 / 4) ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg (by linarith [cubeMax_le_one t]) (by norm_num), (div_le_one (by norm_num)).mpr (by linarith)⟩
            rw [Path.extend_apply _ hm]; congr 1; exact Subtype.ext (by dsimp; ring)
          · dsimp at hle; exfalso; exact hle (by linarith)
    prop' := fun u t ht => by
      have hm : cubeMax t = 1 := (cubeMax_eq_one_iff t).mpr ht
      change (if cubeMax t ≤ r u then _ else if cubeMax t ≤ s u then _ else _) =
        if cubeMax t ≤ 1 / 2 then (whiskerLoop δ φ) (rescale (1 / 2) t) else γ.extend (2 * (1 - cubeMax t))
      have hnr : ¬(1 ≤ r u) := by dsimp [r]; linarith [u.2.2]
      have hns : ¬(1 ≤ s u) := by dsimp [s]; linarith [u.2.2]
      rw [hm, if_neg hnr, if_neg hns, if_neg (by norm_num : ¬((1 : ℝ) ≤ 1 / 2)),
        sub_self, zero_div, mul_zero, Path.extend_zero] }⟩

private lemma whiskerPi_bijective {n : ℕ} {X : Type} [TopologicalSpace X] {a b : X}
    (γ : Path a b) : Function.Bijective (whiskerPi (n := n) γ) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨whiskerPi (n := n) γ.symm, fun u => ?_, fun u => ?_⟩
  · rw [← whiskerPi_trans, whiskerPi_homotopic (Path.Homotopic.symm_trans γ), whiskerPi_refl]
  · rw [← whiskerPi_trans, whiskerPi_homotopic (Path.Homotopic.trans_symm γ), whiskerPi_refl]

private lemma homotopyGroupMap_comp_eq_whisker {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X)) (H : (g.comp f).Homotopy (ContinuousMap.id X)) (n : ℕ) (x : X)
    (u : π_ (n + 1) X x) :
    homotopyGroupMap g n (f x) (homotopyGroupMap f n x u) =
      whiskerPi (n := n) ⟨⟨fun t => H (t, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        H.apply_zero x, H.apply_one x⟩ u := by
  let α : Path (g (f x)) x :=
    ⟨⟨fun t => H (t, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      H.apply_zero x, H.apply_one x⟩
  induction u using Quotient.ind with | _ φ =>
  apply Quotient.sound
  let r (u : I) : ℝ := 1 - (u : ℝ) / 2
  have hr_pos : ∀ u : I, 0 < r u := fun u => by dsimp [r]; linarith [u.2.2]
  have hr_cont : Continuous (fun p : I × (Fin (n + 1) → I) => r p.1) :=
    continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)
  refine ⟨{
    toFun := fun ut => if cubeMax ut.2 ≤ r ut.1
      then H (ut.1, φ (rescale (r ut.1) ut.2))
      else α.extend (2 * (1 - cubeMax ut.2))
    continuous_toFun := by
      refine Continuous.if_le ?_ ?_ (continuous_cubeMax.comp continuous_snd) hr_cont fun ut hut => ?_
      · exact H.continuous.comp (continuous_fst.prodMk (φ.1.continuous.comp
          (continuous_rescale hr_cont (fun p => (hr_pos p.1).ne') continuous_snd)))
      · exact α.continuous_extend.comp
          (continuous_const.mul (continuous_const.sub (continuous_cubeMax.comp continuous_snd)))
      · have hφ : φ (rescale (r ut.1) ut.2) = x := φ.2 _ (rescale_boundary (hr_pos ut.1) hut)
        have h2m : 2 * (1 - cubeMax ut.2) = (ut.1 : ℝ) := by rw [hut]; dsimp [r]; ring
        rw [hφ, h2m, Path.extend_apply _ ut.1.2]; rfl
    map_zero_left := fun t => by
      have hr0 : r 0 = 1 := by dsimp [r]; norm_num
      rw [hr0, if_pos (cubeMax_le_one t), rescale_one]; exact H.apply_zero (φ t)
    map_one_left := fun t => by
      have hr1 : r 1 = 1 / 2 := by dsimp [r]; norm_num
      rw [hr1]; dsimp [whiskerLoop]
      split_ifs with h1 <;> [exact H.apply_one _; rfl]
    prop' := fun u t ht => by
      have hm : cubeMax t = 1 := (cubeMax_eq_one_iff t).mpr ht
      have hφ : φ t = x := φ.2 t ht
      change (if cubeMax t ≤ r u then _ else _) = g (f (φ t))
      dsimp only; rw [hm, hφ]
      by_cases hle : (1 : ℝ) ≤ r u
      · have hu0 : u = 0 := Subtype.ext (by dsimp [r] at hle; change (u : ℝ) = 0; linarith [u.2.1])
        subst hu0; have hr0 : r 0 = 1 := by dsimp [r]; norm_num
        rw [if_pos hle, hr0, rescale_one, hφ, H.apply_zero x]; rfl
      · rw [if_neg hle, sub_self, mul_zero, Path.extend_zero] }⟩

private lemma homotopyEquiv_isWeakHomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) : IsWeakHomotopyEquiv e.toFun := by
  refine ⟨?_, fun n x => ?_⟩
  · refine Function.bijective_iff_has_inverse.mpr ⟨zerothHomotopyMap e.invFun, fun u => ?_, fun u => ?_⟩
    · induction u using ZerothHomotopy.rec with | mk x =>
      obtain ⟨H⟩ := e.left_inv
      exact ZerothHomotopy.sound ⟨⟨fun t => H (t, x),
        H.continuous.comp (continuous_id.prodMk continuous_const)⟩, H.apply_zero x, H.apply_one x⟩
    · induction u using ZerothHomotopy.rec with | mk y =>
      obtain ⟨H⟩ := e.right_inv
      exact ZerothHomotopy.sound ⟨⟨fun t => H (t, y),
        H.continuous.comp (continuous_id.prodMk continuous_const)⟩, H.apply_zero y, H.apply_one y⟩
  · obtain ⟨Hl⟩ := e.left_inv; obtain ⟨Hr⟩ := e.right_inv
    have hcomp_l : Function.Bijective (homotopyGroupMap e.invFun n (e.toFun x) ∘ homotopyGroupMap e.toFun n x) := by
      change Function.Bijective (fun u => homotopyGroupMap e.invFun n (e.toFun x) (homotopyGroupMap e.toFun n x u))
      rw [funext (homotopyGroupMap_comp_eq_whisker e.toFun e.invFun Hl n x)]
      exact whiskerPi_bijective _
    have hcomp_r : Function.Bijective (homotopyGroupMap e.toFun n (e.invFun (e.toFun x)) ∘
        homotopyGroupMap e.invFun n (e.toFun x)) := by
      change Function.Bijective
        (fun u => homotopyGroupMap e.toFun n (e.invFun (e.toFun x)) (homotopyGroupMap e.invFun n (e.toFun x) u))
      rw [funext (homotopyGroupMap_comp_eq_whisker e.invFun e.toFun Hr n (e.toFun x))]
      exact whiskerPi_bijective _
    have hinj_g : Function.Injective (homotopyGroupMap e.invFun n (e.toFun x)) := Function.Injective.of_comp hcomp_r.1
    exact ⟨Function.Injective.of_comp hcomp_l.1, fun y => by
      obtain ⟨a, ha⟩ := hcomp_l.2 (homotopyGroupMap e.invFun n (e.toFun x) y)
      exact ⟨a, hinj_g ha⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_212920.main := by
  intro B B' A' _ _ _ p f hp
  obtain ⟨he, hto⟩ := dold_pullback_homotopyEquiv p f hp
  exact ⟨he, hto, homotopyEquiv_isWeakHomotopyEquiv he, homotopyEquiv_isWeakHomotopyEquiv he.symm⟩

end
