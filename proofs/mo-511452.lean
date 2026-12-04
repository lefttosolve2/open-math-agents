import OMAStatements.S_mo_511452

open Set Filter MeasureTheory
open scoped ENNReal Topology Pointwise
open OMA.S_mo_511452
namespace OMA.CP

lemma period (a x : ℝ) (j : ℤ) : x + (j : ℝ) ∈ periodicCantor a ↔ x ∈ periodicCantor a := by
  simp only [periodicCantor, mem_iUnion, mem_image]
  constructor
  · rintro ⟨k, b, hb, he⟩
    refine ⟨k-j, b, hb, ?_⟩
    push_cast
    linarith
  · rintro ⟨k, b, hb, he⟩
    refine ⟨k+j, b, hb, ?_⟩
    push_cast
    linarith

lemma stage {a : ℝ} (ha : 0 < a) (ha' : a < 1/3) (k : ℕ) :
    (∀ p ∈ survivingIntervals a k, -(1/2) ≤ p.1 ∧ p.2 ≤ 1/2 ∧
      a^k ≤ p.2-p.1 ∧ p.2-p.1 ≤ (1/2)^k) ∧
    (survivingIntervals a k).Pairwise (fun p q => p.2 < q.1 ∨ q.2 < p.1) := by
  induction k with
  | zero => simp [survivingIntervals, Set.Pairwise]; norm_num
  | succ k ih =>
    have hp : 0 < a^(k+1) := pow_pos ha _
    have hd : 3 * a^(k+1) ≤ a^k := by
      rw [pow_succ]
      nlinarith [pow_pos ha k]
    obtain ⟨hb, hs⟩ := ih
    simp only [survivingIntervals, mem_union, mem_image]
    constructor
    · rintro _ (⟨p, h, rfl⟩ | ⟨p, h, rfl⟩) <;>
        obtain ⟨h₁,h₂,h₃,h₄⟩ := hb p h <;>
        simp only [pow_succ (1/2 : ℝ)] <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · intro x hx y hy hxy
      simp only [mem_union, mem_image] at hx hy
      rcases hx with ⟨p, hp', rfl⟩ | ⟨p, hp', rfl⟩ <;>
        rcases hy with ⟨q, hq', rfl⟩ | ⟨q, hq', rfl⟩ <;>
        obtain ⟨_,_,hpw,_⟩ := hb p hp' <;> obtain ⟨_,_,hqw,_⟩ := hb q hq'
      all_goals
        by_cases h : p = q
        · subst q
          first | exact (hxy rfl).elim | (left; linarith) | (right; linarith)
        · rcases hs hp' hq' h with h | h
          · left; linarith
          · right; linarith

lemma base_bound {a x : ℝ} (hx : x ∈ ⋂ k : ℕ, ⋃ p ∈ survivingIntervals a k, Icc p.1 p.2) :
    x ∈ Icc (-(1/2 : ℝ)) (1/2) := by
  simpa [survivingIntervals] using mem_iInter.mp hx 0

lemma local_gap {a : ℝ} (ha : 0 < a) (ha' : a < 1/3) {x : ℝ}
    (hx : x ∈ ⋂ k : ℕ, ⋃ p ∈ survivingIntervals a k, Icc p.1 p.2) (k : ℕ) :
    ∃ c : ℝ, c ∉ periodicCantor a ∧ dist c x ≤ (1/2)^k := by
  have hxk := mem_iInter.mp hx k
  simp only [mem_iUnion] at hxk
  obtain ⟨p, hp, hxk⟩ := hxk
  obtain ⟨hb, hd⟩ := stage ha ha' k
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hb p hp
  have pw : 0 < p.2-p.1 := (pow_pos ha k).trans_le h₃
  let c := (p.1+p.2)/2
  have hc₁ : -(1/2 : ℝ) < c := by dsimp [c]; linarith
  have hc₂ : c < 1/2 := by dsimp [c]; linarith
  refine ⟨c, ?_, ?_⟩
  · simp only [periodicCantor, mem_iUnion, mem_image]
    rintro ⟨j, b, hb', he⟩
    have hb0 := base_bound hb'
    have hj : j = 0 := by
      have jj : -(1:ℝ) < (j:ℝ) ∧ (j:ℝ) < 1 := ⟨by linarith [hb0.2], by linarith [hb0.1]⟩
      have jj' : (-1:ℤ) < j ∧ j < 1 := by exact_mod_cast jj
      omega
    subst j
    have he' : b = c := by simpa using he
    subst b
    have h := mem_iInter.mp hb' (k+1)
    simp only [survivingIntervals, mem_iUnion, mem_union, mem_image] at h
    obtain ⟨_, ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩, hh⟩ := h
    all_goals
      obtain ⟨_,_,hq',_⟩ := hb q hq
      have hpos := pow_pos ha (k+1)
      have hmon : a^(k+1) ≤ a^k := by rw [pow_succ]; nlinarith [pow_pos ha k]
      have hqL := hh.1
      have hqR := hh.2
      dsimp at hqL hqR
      dsimp [c] at hqL hqR
      by_cases hpq : p = q
      · subst q; linarith
      · rcases hd hp hq hpq with h | h <;> linarith
  · rw [Real.dist_eq, abs_le]
    dsimp [c]
    have hl : p.1 ≤ x := hxk.1
    have hr : x ≤ p.2 := hxk.2
    exact ⟨by linarith, by linarith⟩

lemma zero_gap {a : ℝ} (ha : 0 < a) : 0 ∉ periodicCantor a := by
  simp only [periodicCantor, mem_iUnion, mem_image]
  rintro ⟨j, b, hb, he⟩
  have hb0 := base_bound hb
  have hj : j = 0 := by
    have jj : -(1:ℝ) < (j:ℝ) ∧ (j:ℝ) < 1 := ⟨by linarith [hb0.2], by linarith [hb0.1]⟩
    have hj' : (-1:ℤ) < j ∧ j < 1 := by exact_mod_cast jj
    omega
  subst j
  have he' : b = 0 := by simpa using he
  subst b
  have hh := mem_iInter.mp hb 1
  simp [survivingIntervals] at hh
  rcases hh with hh | hh <;> linarith

lemma dense_gap {a : ℝ} (ha : 0 < a) (ha' : a < 1/3) : Dense (periodicCantor a)ᶜ := by
  apply Metric.dense_iff.mpr
  intro x ε hε
  by_cases hx : x ∈ periodicCantor a
  · simp only [periodicCantor, mem_iUnion, mem_image] at hx
    obtain ⟨j, b, hb, rfl⟩ := hx
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2 : ℝ) < 1)
    obtain ⟨c,hc, hd⟩ := local_gap ha ha' hb k
    exact ⟨c + (j:ℝ), by simpa [Metric.mem_ball] using hd.trans_lt hk, fun h => hc ((period a c j).mp h)⟩
  · exact ⟨x, by simpa [Metric.mem_ball], hx⟩

noncomputable def plen {n : ℕ} {x y : E n} (p : Path x y) :=
  eVariationOn (fun s : ↑unitInterval => p s) univ

variable {n : ℕ} {a : ℝ} {x y z : E n}

lemma plen_add (p : Path x y) (q : Path y z) : plen (p.trans q) ≤ plen p + plen q := by
  let m : ↑unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  have h₀ : Icc (0 : ↑unitInterval) 1 = univ := by
    ext t
    exact iff_of_true ⟨bot_le, le_top⟩ trivial
  have h₁ : (0 : ↑unitInterval) ≤ m := bot_le
  have h₂ : m ≤ (1 : ↑unitInterval) := le_top
  unfold plen
  have he := eVariationOn.Icc_add_Icc (s := univ) (p.trans q) h₁ h₂ (mem_univ m)
  simp only [univ_inter, h₀] at he
  rw [← he]
  apply add_le_add
  · let f : ↑unitInterval → ↑unitInterval := fun t => Set.projIcc (a := 0) (b := 1) zero_le_one (2 * (t:ℝ))
    have hm : Monotone f := fun a b h => (monotone_projIcc _) (by change 2 * (a:ℝ) ≤ 2 * (b:ℝ); exact mul_le_mul_of_nonneg_left h (by norm_num))
    calc
      _ = eVariationOn (p ∘ f) (Icc 0 m) := by
        apply eVariationOn.congr
        intro t ht
        have hh : (t:ℝ) ≤ 1/2 := ht.2
        rw [← Path.extend_extends' (p.trans q) t, Path.extend_trans_of_le_half _ _ hh]
        rfl
      _ ≤ _ := eVariationOn.comp_le_of_monotoneOn p f (hm.monotoneOn _) (mapsTo_univ _ _)
  · let f : ↑unitInterval → ↑unitInterval := fun t => Set.projIcc (a := (0:ℝ)) (b := 1) zero_le_one (2 * (t:ℝ)-1)
    have hm : Monotone f := by
      intro a b h
      apply monotone_projIcc _
      change 2 * (a:ℝ)-1 ≤ 2 * (b:ℝ)-1
      have hh : (a:ℝ) ≤ (b:ℝ) := h
      linarith
    calc
      _ = eVariationOn (q ∘ f) (Icc m 1) := by
        apply eVariationOn.congr
        intro t ht
        have hh : (1:ℝ)/2 ≤ (t:ℝ) := ht.1
        rw [← Path.extend_extends' (p.trans q) t, Path.extend_trans_of_half_le _ _ hh]
        rfl
      _ ≤ _ := eVariationOn.comp_le_of_monotoneOn q f (hm.monotoneOn _) (mapsTo_univ _ _)

lemma plen_seg : plen (Path.segment x y) ≤ edist x y := by
  have h (s t : ↑unitInterval) : edist (Path.segment x y s) (Path.segment x y t) =
      ENNReal.ofReal |(s:ℝ) - (t:ℝ)| * edist x y := by
    simp only [Path.segment_apply, AffineMap.lineMap_apply, edist_dist, dist_eq_norm, vsub_eq_sub, vadd_eq_add]
    rw [show (s:ℝ) • (y-x) + x - ((t:ℝ) • (y-x) + x) =
      ((s:ℝ)-(t:ℝ)) • (y-x) by module, norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _), norm_sub_rev]
  unfold plen eVariationOn
  refine iSup_le fun ⟨k,u⟩ => ?_
  simp_rw [h, ← Finset.sum_mul]
  apply mul_le_of_le_one_left'
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg ((u.1 (i+1):ℝ)-(u.1 i:ℝ)))]
  apply ENNReal.ofReal_le_ofReal
  have hh (i : ℕ) : |(u.1 (i+1):ℝ)-(u.1 i:ℝ)| = (u.1 (i+1):ℝ)-(u.1 i:ℝ) :=
    abs_of_nonneg (sub_nonneg.mpr (show (u.1 i:ℝ) ≤ (u.1 (i+1):ℝ) from u.2.1 (Nat.le_succ i)))
  simp_rw [hh]
  rw [Finset.sum_range_sub (fun i => (u.1 i:ℝ))]
  linarith [(u.1 k).2.2, (u.1 0).2.1]

lemma plen_iso {F : E n → E n} (h : Isometry F) (p : Path x y) :
    plen (p.map h.continuous) = plen p := by
  unfold plen eVariationOn
  simp only [Path.map_coe, Function.comp_apply, h.edist_eq]

lemma plen_symm (p : Path x y) : plen p.symm = plen p := by
  have h : Antitone (unitInterval.symm : ↑unitInterval → ↑unitInterval) := by
    intro a b hab
    change 1 - (b:ℝ) ≤ 1 - (a:ℝ)
    exact sub_le_sub_left (show (a:ℝ) ≤ (b:ℝ) from hab) _
  change eVariationOn (p ∘ unitInterval.symm) univ = eVariationOn p univ
  rw [eVariationOn.comp_eq_of_antitoneOn p _ (h.antitoneOn _), image_univ, unitInterval.symm_bijective.surjective.range_eq]

noncomputable abbrev D (T : Set (E n)) (x y : E n) := intrinsicEDist T x y

lemma d_path {T : Set (E n)} (p : Path x y) (hp : range p ⊆ T) (hl : plen p < ⊤) :
    D T x y ≤ plen p := sInf_le ⟨hl, p, hp, rfl⟩

lemma d_ge (T : Set (E n)) : edist x y ≤ D T x y := by
  apply le_sInf
  rintro l ⟨hl,p,hp,rfl⟩
  simpa using eVariationOn.edist_le p (s := univ) (x := 0) (y := 1) trivial trivial

lemma d_trans (T : Set (E n)) : D T x z ≤ D T x y + D T y z := by
  unfold D intrinsicEDist
  rw [sInf_eq_iInf', sInf_eq_iInf', ENNReal.iInf_add]
  refine le_iInf fun ⟨l, hl, p, hp, he⟩ => ?_
  rw [sInf_eq_iInf', ENNReal.add_iInf]
  refine le_iInf fun ⟨l', hl', q, hq, he'⟩ => ?_
  have h := plen_add p q
  rw [show plen p = l from he, show plen q = l' from he'] at h
  have hh : D T x z ≤ l + l' := (d_path (T := T) (p.trans q) (by rw [Path.trans_range]; exact union_subset hp hq)
    (h.trans_lt (ENNReal.add_lt_top.mpr ⟨hl,hl'⟩))).trans h
  unfold D intrinsicEDist at hh
  rw [sInf_eq_iInf'] at hh
  exact hh

lemma d_symm (T : Set (E n)) : D T x y = D T y x := by
  unfold D intrinsicEDist
  congr 1
  ext l
  constructor <;> rintro ⟨hl,p,hp,he⟩ <;>
    exact ⟨hl,p.symm,by change range p.symm ⊆ T; rwa [Path.symm_range],(plen_symm p).trans he⟩

lemma d_map {T : Set (E n)} {f : E n → E n} (hf : Isometry f)
    (hm : MapsTo f T T) : D T (f x) (f y) ≤ D T x y := by
  apply le_sInf
  rintro l ⟨hl,p,hp,he⟩
  have hh : plen (p.map hf.continuous) = l := (plen_iso hf p).trans he
  rw [← hh] at hl ⊢
  exact d_path _ (by rintro _ ⟨t,rfl⟩; exact hm (hp ⟨t,rfl⟩)) hl

lemma norm_cmp {v w : E n} (h : ∀ i, |v.ofLp i| ≤ |w.ofLp i|) : ‖v‖ ≤ ‖w‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (h i) 2

noncomputable def replaceCoord (x : E n) (i : Fin n) (c : ℝ) : E n :=
  x + PiLp.single 2 i (c - x.ofLp i)

lemma rc_same (i : Fin n) (c : ℝ) (x : E n) : (replaceCoord x i c).ofLp i = c := by
  simp [replaceCoord, PiLp.add_apply]

lemma rc_other {i j : Fin n} (h : j ≠ i) (c : ℝ) (x : E n) : (replaceCoord x i c).ofLp j = x.ofLp j := by
  simp [replaceCoord, PiLp.add_apply, h]

lemma rc_norm (i : Fin n) (c : ℝ) (x : E n) : dist (replaceCoord x i c) x = dist c (x.ofLp i) := by
  rw [dist_eq_norm, replaceCoord, add_sub_cancel_left, PiLp.norm_single, Real.dist_eq, Real.norm_eq_abs]

lemma rc_norm_le (i : Fin n) (c : ℝ) (x y : E n) :
    dist (replaceCoord x i c) (replaceCoord y i c) ≤ dist x y := by
  simp only [dist_eq_norm]
  apply norm_cmp
  intro j
  by_cases h : j = i
  · subst j; simp [PiLp.sub_apply, rc_same]
  · simp [PiLp.sub_apply, rc_other h]

lemma rc_norm_mix (i : Fin n) (x y : E n) : dist x (replaceCoord y i (x.ofLp i)) ≤ dist x y := by
  simp only [dist_eq_norm]
  apply norm_cmp
  intro j
  by_cases h : j = i
  · subst j; simp [PiLp.sub_apply, rc_same]
  · simp [PiLp.sub_apply, rc_other h]

lemma rc_norm_single (i : Fin n) (x y : E n) : dist y (replaceCoord y i (x.ofLp i)) ≤ dist x y := by
  rw [dist_comm y, rc_norm, dist_eq_norm, dist_eq_norm, ← PiLp.sub_apply]
  exact PiLp.norm_apply_le _ _

lemma tube_iff : x ∈ tubes a n ↔ ∃ i : Fin n, x.ofLp i ∉ periodicCantor a := by simp [tubes]

lemma seg_bound (i : Fin n) (hx : x.ofLp i ∉ periodicCantor a) (h : y.ofLp i = x.ofLp i) :
    D (tubes a n) x y ≤ edist x y := by
  refine (d_path (Path.segment x y) ?_ (plen_seg.trans_lt (edist_lt_top x y))).trans plen_seg
  rintro _ ⟨t, rfl⟩
  apply tube_iff.mpr
  refine ⟨i, ?_⟩
  simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, h] using hx

lemma dense_tubes (hn : 2 ≤ n) (hd : Dense (periodicCantor a)ᶜ) : Dense (tubes a n) := by
  apply Metric.dense_iff.mpr
  intro x ε he
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨c,hc,hc'⟩ := Metric.dense_iff.mp hd (x.ofLp i) ε he
  exact ⟨replaceCoord x i c, by simpa [Metric.mem_ball, rc_norm] using hc,
    tube_iff.mpr ⟨i, by simpa [rc_same] using hc'⟩⟩

lemma d_upper (hn : 2 ≤ n) (hd : Dense (periodicCantor a)ᶜ)
    (hx : x ∈ tubes a n) (hy : y ∈ tubes a n) :
    D (tubes a n) x y ≤ ENNReal.ofReal (2 * dist x y) := by
  obtain ⟨i,hi⟩ := tube_iff.mp hx
  obtain ⟨j,hj⟩ := tube_iff.mp hy
  have htrans (x y z : E n) := d_trans (x := x) (y := y) (z := z) (tubes a n)
  have aux (ε : ℝ) (he : 0 < ε) : D (tubes a n) x y ≤ ENNReal.ofReal (2 * dist x y + 2 * ε) := by
    by_cases hij : j = i
    · subst j
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
      obtain ⟨j,hj'⟩ := exists_ne i
      obtain ⟨c,hc,hc'⟩ := Metric.dense_iff.mp hd (x.ofLp j) ε he
      let v := replaceCoord x j c
      let w := replaceCoord y j c
      have h₁ := seg_bound i hi (rc_other (Ne.symm hj') c x)
      have h₂ := seg_bound (a := a) j (x := v) (y := w) (by simpa [v, rc_same] using hc') (by simp [v,w,rc_same])
      have h₃ := seg_bound (a := a) i (x := w) (y := y) (by simpa [w, rc_other (Ne.symm hj')] using hj) (rc_other (Ne.symm hj') c y).symm
      have h₄ : dist x v < ε := by simpa [v, dist_comm x, rc_norm, Metric.mem_ball] using hc
      have h₅ : dist v w ≤ dist x y := rc_norm_le ..
      have h₆ : dist w y ≤ ε + dist x y := by
        rw [show dist w y = dist c (y.ofLp j) from rc_norm ..]
        apply (dist_triangle c (x.ofLp j) (y.ofLp j)).trans
        exact add_le_add (le_of_lt hc) (by rw [dist_eq_norm,dist_eq_norm,← PiLp.sub_apply]; exact PiLp.norm_apply_le _ _)
      calc
        _ ≤ (edist x v + edist v w) + edist w y := (htrans x w y).trans (add_le_add ((htrans x v w).trans (add_le_add h₁ h₂)) h₃)
        _ ≤ _ := by
          rw [edist_dist,edist_dist,edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
            ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg]
          exact ENNReal.ofReal_le_ofReal (by linarith)
    · let w := replaceCoord y i (x.ofLp i)
      have h₁ := seg_bound i hi (rc_same i (x.ofLp i) y)
      have h₂ := seg_bound (a := a) j (x := w) (y := y) (by simpa [w, rc_other hij] using hj) (rc_other hij _ _).symm
      have h₃ : dist x w ≤ dist x y := rc_norm_mix ..
      have h₄ : dist w y ≤ dist x y := by rw [dist_comm]; exact rc_norm_single ..
      calc
        _ ≤ edist x w + edist w y := (htrans x w y).trans (add_le_add h₁ h₂)
        _ ≤ _ := by
          simp only [edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  have hc : Continuous (fun ε : ℝ => ENNReal.ofReal (2 * dist x y + 2 * ε)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (2 * dist x y + 2 * ε)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (2*dist x y))) := by
    simpa only [mul_zero,add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with ε he using aux ε he

lemma lat_add (z w : Fin n → ℤ) : latticePoint (z+w) = latticePoint z + latticePoint w := by
  ext i
  simp [latticePoint, PiLp.add_apply]
lemma lat_zero : latticePoint (0 : Fin n → ℤ) = 0 := by
  ext i
  simp [latticePoint]
lemma lat_inj : Function.Injective (latticePoint (n := n)) := by
  intro z w h
  funext i
  have hh : (z i : ℝ) = (w i : ℝ) := congrArg (fun x : E n => x.ofLp i) h
  exact_mod_cast hh
lemma lat_neg (z : Fin n → ℤ) : latticePoint (-z) = -latticePoint z := by
  ext i
  simp [latticePoint, PiLp.neg_apply]

lemma rounding (x : E n) : ∃ z : Fin n → ℤ, dist x (latticePoint z) ≤ (n:ℝ) + 1 := by
  refine ⟨fun i => ⌊x.ofLp i⌋, ?_⟩
  rw [PiLp.dist_eq_of_L2]
  have hh : ∀ i : Fin n, dist (x.ofLp i) ((latticePoint fun i => ⌊x.ofLp i⌋).ofLp i) ^ 2 ≤ 1 := by
    intro i
    rw [Real.dist_eq]
    change |x.ofLp i - (⌊x.ofLp i⌋ : ℤ)| ^ 2 ≤ 1
    have h₁ := Int.floor_le (x.ofLp i)
    have h₂ := Int.lt_floor_add_one (x.ofLp i)
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    nlinarith
  have h₁ := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ => hh i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h₁
  apply (Real.sqrt_le_sqrt h₁).trans
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith⟩

lemma mcshane {T : Set (E n)} (hd : Dense T) (f : E n → ℝ) (hf₀ : ∀ x ∈ T, 0 ≤ f x)
    (hf : ∀ x ∈ T, ∀ y ∈ T, f x ≤ f y + 2 * dist x y) :
    ∃ u : E n → ℝ, LipschitzWith 2 u ∧ EqOn u f T ∧ ∀ x, limUnder (nhdsWithin x T) f = u x := by
  let S (x : E n) := (fun y => f y + 2 * dist x y) '' T
  let u (x : E n) := sInf (S x)
  have ne (x : E n) : (S x).Nonempty := hd.nonempty.image _
  have bd (x : E n) : BddBelow (S x) := ⟨0, by rintro _ ⟨y,hy,rfl⟩; linarith [hf₀ y hy, dist_nonneg (x := x) (y := y)]⟩
  have ub (x y : E n) (hy : y ∈ T) : u x ≤ f y + 2 * dist x y := csInf_le (bd x) ⟨y,hy,rfl⟩
  have heq : EqOn u f T := by
    intro x hx
    refine (show u x ≤ f x by simpa using ub x x hx).antisymm (le_csInf (ne x) ?_)
    rintro _ ⟨y,hy,rfl⟩
    exact hf x hx y hy
  have hl : LipschitzWith 2 u := by
    apply LipschitzWith.of_le_add_mul
    intro x y
    have h : u x - 2 * dist x y ≤ u y := by
      apply le_csInf (ne y)
      rintro _ ⟨z,hz,rfl⟩
      linarith [ub x z hz, dist_triangle x y z]
    exact by norm_num; linarith
  refine ⟨u,hl,heq,fun x => ?_⟩
  have := mem_closure_iff_nhdsWithin_neBot.mp (hd x)
  apply Tendsto.limUnder_eq
  apply ((hl.continuous.tendsto x).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (a := x) (s := T)] with y hy using heq hy

lemma arrival_props (hd : Dense (tubes a n)) (h0 : (0 : E n) ∈ tubes a n)
    (hu : ∀ x ∈ tubes a n, ∀ y ∈ tubes a n, D (tubes a n) x y ≤ ENNReal.ofReal (2 * dist x y)) :
    LipschitzWith 2 (arrivalTime a n) ∧ (∀ x ∈ tubes a n, arrivalTime a n x = (D (tubes a n) x 0).toReal) ∧
      ∀ x, ‖x‖ ≤ arrivalTime a n x := by
  have fin (x y : E n) (hx : x ∈ tubes a n) (hy : y ∈ tubes a n) : D (tubes a n) x y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hu x hx y hy)
  obtain ⟨u,hl,he,hlm⟩ := mcshane hd (fun x => (D (tubes a n) x 0).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (fun x hx y hy => by
      have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin x y hx hy,fin y 0 hy h0⟩)
        (d_trans (x := x) (y := y) (z := 0) (tubes a n))
      rw [ENNReal.toReal_add (fin x y hx hy) (fin y 0 hy h0)] at h₁
      have h₂ := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu x hx y hy)
      rw [ENNReal.toReal_ofReal (by positivity)] at h₂
      linarith)
  have huv : arrivalTime a n = u := funext hlm
  rw [huv]
  refine ⟨hl,he,fun x => ?_⟩
  have h : IsClosed {x : E n | ‖x‖ ≤ u x} := isClosed_le continuous_norm hl.continuous
  apply (closure_minimal (t := {x : E n | ‖x‖ ≤ u x}) ?_ h) (hd x)
  intro y hy
  change ‖y‖ ≤ u y
  rw [he hy]
  simpa using ENNReal.toReal_mono (fin y 0 hy h0) (d_ge (x := y) (y := 0) (tubes a n))

lemma trans_tubes (x : E n) (z : Fin n → ℤ) : x + latticePoint z ∈ tubes a n ↔ x ∈ tubes a n := by
  simp only [tubes, mem_compl_iff, mem_ofPred_eq, PiLp.add_apply, latticePoint]
  simp_rw [period]

lemma shiftD (x y : E n) (z : Fin n → ℤ) : D (tubes a n) (x + latticePoint z) (y + latticePoint z) = D (tubes a n) x y := by
  apply le_antisymm
  · exact d_map (isometry_add_right _) (fun x hx => (trans_tubes x z).mpr hx)
  · have h := d_map (x := x+latticePoint z) (y := y+latticePoint z) (isometry_add_right (latticePoint (-z)))
      (fun x hx => (trans_tubes (a := a) x (-z)).mpr hx)
    simpa [lat_neg] using h

lemma sub_shift (hd : Dense (tubes a n)) (hl : LipschitzWith 2 (arrivalTime a n))
    (he : ∀ x ∈ tubes a n, arrivalTime a n x = (D (tubes a n) x 0).toReal)
    (h0 : (0 : E n) ∈ tubes a n)
    (hf : ∀ x ∈ tubes a n, ∀ y ∈ tubes a n, D (tubes a n) x y ≠ ⊤)
    (z : Fin n → ℤ) (x : E n) : arrivalTime a n (latticePoint z + x) ≤ arrivalTime a n (latticePoint z) + arrivalTime a n x := by
  let u := arrivalTime a n
  let v := latticePoint z
  have hc : IsClosed {x : E n | u (x+v) ≤ u v + u x} :=
    isClosed_le (hl.continuous.comp (continuous_id.add continuous_const)) (continuous_const.add hl.continuous)
  rw [add_comm]
  apply (closure_minimal (t := {x : E n | u (x+v) ≤ u v + u x}) ?_ hc) (hd x)
  intro y hy
  have hv : v ∈ tubes a n := by simpa using (trans_tubes 0 z).mpr h0
  have hyv := (trans_tubes y z).mpr hy
  change arrivalTime a n (y+v) ≤ arrivalTime a n v + arrivalTime a n y
  rw [he _ hyv, he _ hv, he _ hy]
  have h := d_trans (x := y+v) (y := v) (z := 0) (tubes a n)
  have hh := shiftD (a := a) y 0 z
  rw [zero_add] at hh
  rw [hh] at h
  have h₁ := hf y hy 0 h0
  have h₂ := hf v hv 0 h0
  have H := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩) h
  rw [ENNReal.toReal_add h₁ h₂] at H
  simpa only [add_comm ((D (tubes a n) y 0).toReal)] using H

structure Data (n : ℕ) where
  u : E n → ℝ
  lip : LipschitzWith 2 u
  ge : ∀ x, ‖x‖ ≤ u x
  zero : u 0 = 0
  la : ∀ (z : Fin n → ℤ) (x : E n), u (latticePoint z + x) ≤ u (latticePoint z) + u x
  even : ∀ z : Fin n → ℤ, u (latticePoint (-z)) = u (latticePoint z)

variable (d : Data n)

noncomputable def gens : Set (E n) := {v | ∃ z : Fin n → ℤ, z ≠ 0 ∧ v = (d.u (latticePoint z))⁻¹ • latticePoint z}
noncomputable def hull := closure (convexHull ℝ (gens d))

lemma hu_dist (x y : E n) : d.u x ≤ d.u y + 2 * dist x y := by
  simpa using d.lip.le_add_mul x y

lemma hu_pos {z : Fin n → ℤ} (hz : z ≠ 0) : 0 < d.u (latticePoint z) := by
  apply lt_of_lt_of_le _ (d.ge _)
  apply norm_pos_iff.mpr
  intro h
  exact hz (lat_inj (h.trans lat_zero.symm))

lemma hull_mem {z : Fin n → ℤ} (hz : z ≠ 0) : (d.u (latticePoint z))⁻¹ • latticePoint z ∈ hull d :=
  subset_closure (subset_convexHull ℝ _ ⟨z,hz,rfl⟩)

lemma hull_convex : Convex ℝ (hull d) := (convex_convexHull ℝ _).closure

lemma hull_sub : hull d ⊆ Metric.closedBall 0 1 := by
  refine closure_minimal (convexHull_min (fun x hx => ?_) (convex_closedBall _ _)) Metric.isClosed_closedBall
  obtain ⟨z,hz,rfl⟩ := hx
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hu_pos d hz)), ← div_eq_inv_mul]
  exact (div_le_one (hu_pos d hz)).mpr (d.ge _)

lemma hull_zero (hn : 2 ≤ n) : 0 ∈ hull d := by
  let z : Fin n → ℤ := fun _ => 1
  have hz : z ≠ 0 := by
    intro h
    have he := congrFun h ⟨0,by omega⟩
    norm_num [z] at he
  have h₁ := hull_mem d hz
  have h₂ := hull_mem d (neg_ne_zero.mpr hz)
  rw [d.even, lat_neg, smul_neg] at h₂
  have hh := hull_convex d h₁ h₂ (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simpa only [smul_neg, add_neg_cancel] using hh

lemma compact_hull : IsCompact (hull d) := (isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure (hull_sub d)

lemma approx_sub (x y : E n) : d.u (x+y) ≤ d.u x + d.u y + 4 * ((n:ℝ)+1) := by
  obtain ⟨z,hz⟩ := rounding x
  have h₁ := hu_dist d (x+y) (latticePoint z+y)
  rw [dist_add_right] at h₁
  have h₂ := d.la z y
  have h₃ := hu_dist d (latticePoint z) x
  rw [dist_comm (latticePoint z) x] at h₃
  linarith

lemma gen_bound (x : E n) (hx : x ∈ gens d) : ∃ C : ℝ, ∀ t ≥ 0, d.u (t • x) ≤ t+C := by
  obtain ⟨z,hz,rfl⟩ := hx
  let v := latticePoint z
  let b := d.u v
  have hb : 0 < b := hu_pos d hz
  have H : ∀ m : ℕ, d.u ((m:ℝ) • v) ≤ (m:ℝ) * b := by
    have he (m : ℕ) : latticePoint (m • z) = (m:ℝ) • v := by
      induction m with
      | zero => simpa using (lat_zero (n := n))
      | succ m ih => rw [succ_nsmul,lat_add,ih,Nat.cast_succ, add_smul, one_smul]
    intro m
    induction m with
    | zero => simp [d.zero]
    | succ m ih =>
      have hh := d.la (m • z) v
      rw [he] at hh
      rw [Nat.cast_succ, add_smul,one_smul, add_mul,one_mul]
      linarith
  refine ⟨2*‖v‖, fun t ht => ?_⟩
  let m := ⌊t / b⌋₊
  have hl : (m:ℝ) ≤ t/b := Nat.floor_le (div_nonneg ht hb.le)
  have hr : t/b < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hdist : dist ((t/b) • v) ((m:ℝ) • v) ≤ ‖v‖ := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl)]
    simpa using mul_le_mul_of_nonneg_right (show t/b-(m:ℝ) ≤ 1 by linarith) (norm_nonneg v)
  rw [smul_smul, ← div_eq_mul_inv]
  change d.u ((t / b) • v) ≤ t + 2 * ‖v‖
  have hh := hu_dist d ((t/b) • v) ((m:ℝ) • v)
  have hm := H m
  have he := (le_div_iff₀ hb).mp hl
  linarith

lemma hull_inner {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ t : ℝ in atTop, r • hull d ⊆ {x | d.u (t • x) ≤ t} := by
  classical
  let good : Set (E n) := {x | ∃ C : ℝ, ∀ t ≥ 0, d.u (t • x) ≤ t+C}
  have hc : Convex ℝ good := by
    intro x hx y hy a b ha hb hab
    obtain ⟨Cx,hx⟩ := hx
    obtain ⟨Cy,hy⟩ := hy
    refine ⟨Cx+Cy+4*((n:ℝ)+1),fun t ht => ?_⟩
    rw [smul_add,smul_smul,smul_smul]
    have h₁ := approx_sub d ((t*a) • x) ((t*b) • y)
    have h₂ := hx (t*a) (mul_nonneg ht ha)
    have h₃ := hy (t*b) (mul_nonneg ht hb)
    have he : t*a+t*b=t := by rw [← mul_add,hab,mul_one]
    linarith
  let H := convexHull ℝ (gens d)
  have hg : H ⊆ good := convexHull_min (gen_bound d) hc
  let ε := (1-r)/4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have cover : hull d ⊆ ⋃ y : H, Metric.ball (y:E n) ε := by
    intro x hx
    obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx ε hε
    exact mem_iUnion.mpr ⟨⟨y,hy⟩, by simpa [Metric.mem_ball, dist_comm] using hd⟩
  obtain ⟨s,hs⟩ := (compact_hull d).elim_finite_subcover (fun y : H => Metric.ball (y:E n) ε) (fun _ => Metric.isOpen_ball) cover
  have each (y : H) : ∀ᶠ t : ℝ in atTop, d.u ((t*r) • (y:E n)) ≤ (t*r) + t * ((1-r)/2) := by
    obtain ⟨C,hC⟩ := hg y.property
    filter_upwards [eventually_ge_atTop (max 0 (C / ((1-r)/2)))] with t ht
    have ht₀ := le_of_max_le_left ht
    have ht₁ := (div_le_iff₀ (show 0 < (1-r)/2 by linarith)).mp (le_of_max_le_right ht)
    exact (hC _ (mul_nonneg ht₀ hr.le)).trans (add_le_add le_rfl ht₁)
  have all : ∀ᶠ t : ℝ in atTop, ∀ y ∈ s, d.u ((t*r) • (y:E n)) ≤ (t*r) + t * ((1-r)/2) :=
    (eventually_all_finset s).mpr (fun y _ => each y)
  filter_upwards [all,eventually_ge_atTop (0:ℝ)] with t ht ht₀
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hys,hxy⟩ := mem_iUnion.mp hy
  change dist x (y:E n) < ε at hxy
  change d.u (t • r • x) ≤ t
  rw [smul_smul]
  have h₁ := hu_dist d ((t*r) • x) ((t*r) • (y:E n))
  have hdist : dist ((t*r) • x) ((t*r) • (y:E n)) ≤ t*ε := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht₀ hr.le), ← dist_eq_norm]
    calc
      _ ≤ (t*r)*ε := mul_le_mul_of_nonneg_left hxy.le (mul_nonneg ht₀ hr.le)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg ht₀ hε.le) (show 0 ≤ 1-r by linarith)]
  linarith [ht y hys, show 2*(t*ε) = t*((1-r)/2) by dsimp [ε]; ring]

lemma hull_outer (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    {x : E n | d.u (t • x) ≤ t} ⊆ Metric.cthickening (3*((n:ℝ)+1)/t) (hull d) := by
  intro x hx
  change d.u (t • x) ≤ t at hx
  obtain ⟨z,hz⟩ := rounding (t • x)
  let R : ℝ := (n:ℝ)+1
  let b := t+2*R
  let v := latticePoint z
  have hb : 0 < b := by dsimp [b,R]; positivity
  have hv : d.u v ≤ b := by
    have hh := hu_dist d v (t • x)
    rw [dist_comm v] at hh
    linarith
  have hmem : b⁻¹ • v ∈ hull d := by
    by_cases hz₀ : z = 0
    · simp [v,hz₀,lat_zero,hull_zero d hn]
    have hc : 0 < d.u v := hu_pos d hz₀
    have hq : 0 ≤ d.u v/b := div_nonneg hc.le hb.le
    have hq' : d.u v/b ≤ 1 := (div_le_one hb).mpr hv
    have hh := hull_convex d (hull_mem d hz₀) (hull_zero d hn) hq (sub_nonneg.mpr hq') (by ring : d.u v/b + (1-d.u v/b) = 1)
    rwa [smul_zero,add_zero,smul_smul, show d.u v/b * (d.u v)⁻¹ = b⁻¹ by field_simp [hc.ne',hb.ne']] at hh
  apply Metric.mem_cthickening_of_dist_le x _ _ _ hmem
  have h₁ : dist x (t⁻¹ • v) ≤ R/t := by
    have he : t⁻¹ • t • x = x := by rw [smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
    conv_lhs => rw [← he]
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), ← dist_eq_norm, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr ht.le)
  have h₂ : dist (t⁻¹ • v) (b⁻¹ • v) ≤ 2*R/t := by
    have hh := sub_nonneg.mpr (inv_anti₀ ht (show t ≤ b by dsimp [b,R]; linarith [Nat.cast_nonneg (α:=ℝ) n]))
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    apply (mul_le_mul_of_nonneg_left ((d.ge v).trans hv) hh).trans
    have he : (t⁻¹-b⁻¹)*b = 2*R/t := by field_simp [ht.ne',hb.ne']; dsimp [b]; ring
    exact he.le
  have hh := dist_triangle x (t⁻¹ • v) (b⁻¹ • v)
  change dist x (b⁻¹ • v) ≤ 3*R/t
  linarith [show R/t+2*R/t = 3*R/t by ring]

lemma vol_smul (r : ℝ) (hr : 0 ≤ r) (s : Set (E n)) :
    volume.real (r • s) = r ^ Module.finrank ℝ (E n) * volume.real s := by
  rw [Measure.real, Measure.addHaar_smul_of_nonneg _ hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _)]
  rfl

lemma volume_limit (u : E n → ℝ) (K : Set (E n)) (hK : IsCompact K) (hu : ∀ x, ‖x‖ ≤ u x)
    (hi : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ t : ℝ in atTop, r • K ⊆ {x | u (t • x) ≤ t})
    (ho : ∀ t : ℝ, 0 < t → {x | u (t • x) ≤ t} ⊆ Metric.cthickening (3*((n:ℝ)+1)/t) K) :
    Tendsto (fun t : ℝ => volume.real {x | u x ≤ t} / volume.real (Metric.closedBall (0:E n) t))
      atTop (𝓝 (volume.real K / volume.real (Metric.closedBall (0:E n) 1))) := by
  let A (t : ℝ) : Set (E n) := {x | u (t • x) ≤ t}
  let μ : Measure (E n) := volume
  have vt : Tendsto (fun t => μ.real (A t)) atTop (𝓝 (μ.real K)) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have l : Tendsto (fun r : ℝ => r ^ Module.finrank ℝ (E n) * μ.real K) (𝓝[<] 1) (𝓝 (μ.real K)) := by
        have h : Continuous (fun r : ℝ => r ^ Module.finrank ℝ (E n) * μ.real K) := by fun_prop
        simpa only [one_pow, one_mul] using (h.tendsto 1).mono_left nhdsWithin_le_nhds
      have J : ∀ᶠ r : ℝ in 𝓝[<] 1, a < r ^ Module.finrank ℝ (E n) * μ.real K := l.eventually (lt_mem_nhds ha)
      have H : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r := eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)
      obtain ⟨r,h₁,h₂,h₃⟩ := (J.and (H.and self_mem_nhdsWithin)).exists
      filter_upwards [hi r h₂ h₃, eventually_gt_atTop (0:ℝ)] with t hs ht
      have fin : μ (A t) ≠ ⊤ := by
        apply ne_top_of_le_ne_top ((isCompact_closedBall (0:E n) 1).measure_ne_top (μ := μ))
        apply measure_mono
        intro x hx
        have hh := hu (t • x)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hh
        rw [Metric.mem_closedBall, dist_zero_right, ← mul_le_mul_iff_right₀ ht, mul_one]
        exact hh.trans hx
      have h := measureReal_mono hs fin
      rw [show μ.real (r • K) = r ^ Module.finrank ℝ (E n) * μ.real K from vol_smul r h₂.le K] at h
      exact h₁.trans_le h
    · intro b hb
      have hR : Tendsto (fun t : ℝ => 3*((n:ℝ)+1)/t) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (3*((n:ℝ)+1))
      have hvol := (tendsto_measure_cthickening_of_isCompact (μ := μ) hK).comp hR
      have hl := (ENNReal.continuousAt_toReal (hK.measure_ne_top (μ := μ))).tendsto.comp hvol
      filter_upwards [hl.eventually (gt_mem_nhds hb), eventually_gt_atTop (0:ℝ)] with t ht ht₀
      exact (measureReal_mono (ho t ht₀) (hK.cthickening.measure_ne_top (μ := μ))).trans_lt ht
  have ht' : (fun t : ℝ => μ.real {x | u x ≤ t} / μ.real (Metric.closedBall (0:E n) t)) =ᶠ[atTop]
      (fun t : ℝ => μ.real (A t) / μ.real (Metric.closedBall (0:E n) 1)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hset : {x | u x ≤ t} = t • A t := by
      ext x
      constructor
      · intro hx
        have h : t • t⁻¹ • x = x := by rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
        exact ⟨t⁻¹ • x, by change u (t • t⁻¹ • x) ≤ t; rwa [h],h⟩
      · rintro ⟨x,hx,rfl⟩
        exact hx
    rw [hset, show μ.real (t • A t) = _ from vol_smul t ht.le (A t), μ.addHaar_real_closedBall' _ ht.le]
    exact mul_div_mul_left _ _ (pow_ne_zero _ ht.ne')
  exact (vt.div_const _).congr' ht'.symm

end OMA.CP

open OMA.CP

theorem OMA.solution : type_of% @OMA.S_mo_511452.main := by
  intro a ha ha' n hn
  have hd := dense_gap ha ha'
  have hdt := dense_tubes hn hd
  have hz (z : Fin n → ℤ) : latticePoint z ∈ tubes a n := by
    rw [← zero_add (latticePoint z), trans_tubes]
    exact tube_iff.mpr ⟨⟨0,by omega⟩, by simpa using zero_gap ha⟩
  have h0 : (0 : E n) ∈ tubes a n := by simpa only [lat_zero] using hz 0
  have up (x : E n) (hx : x ∈ tubes a n) (y : E n) (hy : y ∈ tubes a n) := d_upper hn hd hx hy
  have hf (x : E n) (hx : x ∈ tubes a n) (y : E n) (hy : y ∈ tubes a n) : D (tubes a n) x y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (up x hx y hy)
  obtain ⟨hl,he,hge⟩ := arrival_props hdt h0 up
  have hzero : D (tubes a n) 0 0 = 0 := by simpa using up 0 h0 0 h0
  let d : Data n :=
    ⟨arrivalTime a n, hl, hge,
      by rw [he 0 h0, hzero, ENNReal.toReal_zero],
      sub_shift hdt hl he h0 hf,
      fun z => by
        rw [he _ (hz (-z)), he _ (hz z)]
        have h := shiftD (a := a) (latticePoint (-z)) 0 z
        rw [lat_neg, neg_add_cancel, zero_add] at h
        rw [lat_neg, ← h, d_symm]⟩
  have hK : limitBody a n = hull d := by
    unfold limitBody hull gens
    congr 2
    ext x
    apply exists_congr
    intro z
    rw [show d.u (latticePoint z) = (D (tubes a n) (latticePoint z) 0).toReal from he _ (hz z), d_symm]
  rw [hK]
  exact volume_limit d.u (hull d) (compact_hull d) d.ge (fun _ => hull_inner d) (fun _ => hull_outer d hn)
