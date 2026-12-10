import OMAStatements.S_mo_407006

-- Credit: @para1lel

namespace OMA.R_mo_407006_R1

open OMA.S_mo_407006 Set

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev DiskMap (n : ℕ) := C(Disk n, Space n)

private theorem smallFibers {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {f : Disk n → Space n}
    (hf : Continuous f) (h : ∀ x y, r < dist x y → f x ≠ f y) : IsRMap r f := by
  refine ⟨hf, fun z ↦ Metric.diam_le_of_forall_dist_le hr ?_⟩
  intro x hx y hy
  exact le_of_not_gt fun hxy ↦ h x y hxy ((mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm)

private theorem separate {n : ℕ} {r : ℝ} {f : Disk n → Space n} (hf : IsRMap r f)
    {x y : Disk n} (hxy : r < dist x y) : f x ≠ f y := by
  intro heq
  let _ : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hBound : Bornology.IsBounded (f ⁻¹' {f x}) :=
    (isCompact_univ : IsCompact (univ : Set (Disk n))).isBounded.subset (subset_univ _)
  exact (not_le_of_gt hxy) ((Metric.dist_le_diam_of_mem hBound (by simp) (by simp [heq])).trans (hf.2 (f x)))

private noncomputable def affine {n : ℕ} (f g : DiskMap n) : f.Homotopy g where
  toFun p := (1 - (p.1 : ℝ)) • f p.2 + (p.1 : ℝ) • g p.2
  continuous_toFun := by fun_prop
  map_zero_left x := by simp
  map_one_left x := by simp

/-- For separated inputs, the vector differences at adjacent maps must have a
nonzero initial value and never point in opposite directions. -/
private def Compatible {n : ℕ} (r : ℝ) (f g : DiskMap n) : Prop :=
  ∀ x y : Disk n, r < dist x y → f x ≠ f y ∧
    ∀ a : ℝ, 0 ≤ a → g x - g y ≠ -a • (f x - f y)

private theorem affine_small {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {f g : DiskMap n}
    (hfg : Compatible r f g) (t : unitInterval) : IsRMap r (fun x ↦ affine f g (t, x)) := by
  refine smallFibers hr (map_continuous (affine f g) |>.comp (continuous_const.prodMk continuous_id)) ?_
  intro x y hxy heq
  obtain ⟨hf, hg⟩ := hfg x y hxy
  let u := (t : ℝ)
  by_cases ht : u = 0
  · apply hf
    change (1 - u) • f x + u • g x = (1 - u) • f y + u • g y at heq
    simpa [ht] using heq
  have hu : 0 < u := lt_of_le_of_ne t.property.1 (Ne.symm ht)
  apply hg ((1 - u) / u) (div_nonneg (sub_nonneg.mpr t.property.2) hu.le)
  have hdiff : (1 - u) • (f x - f y) + u • (g x - g y) = 0 := by
    rw [smul_sub, smul_sub]
    change (1 - u) • f x + u • g x = (1 - u) • f y + u • g y at heq
    abel_nf at heq ⊢
    rw [← sub_eq_zero] at heq
    abel_nf at heq
    exact heq
  have hs : u • (g x - g y) = -(1 - u) • (f x - f y) := by
    rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
    exact hdiff
  calc
    g x - g y = u⁻¹ • (u • (g x - g y)) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
    _ = -((1 - u) / u) • (f x - f y) := by rw [hs, smul_smul]; congr 1; ring

private inductive Chain {n : ℕ} (r : ℝ) : DiskMap n → DiskMap n → Prop
  | last (f g) : Compatible r f g → Chain r f g
  | more (f g h) : Compatible r f g → Chain r g h → Chain r f h

private theorem chain_homotopy {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {f g : DiskMap n}
    (h : Chain r f g) : ∃ H : f.Homotopy g, ∀ t : unitInterval, IsRMap r (fun x ↦ H (t, x)) := by
  induction h with
  | last f g h => exact ⟨affine f g, affine_small hr h⟩
  | more f g h hfg _ ih =>
    obtain ⟨G, hG⟩ := ih
    refine ⟨(affine f g).trans G, fun t ↦ ?_⟩
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · have he (x : Disk n) : ((affine f g).trans G) (t, x) =
          affine f g (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩, x) := by
        rw [ContinuousMap.Homotopy.trans_apply]
        exact dif_pos ht
      simp only [he]
      exact affine_small hr hfg _
    · have he (x : Disk n) : ((affine f g).trans G) (t, x) =
          G (⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.mp ht).le, t.2.2⟩⟩, x) := by
        rw [ContinuousMap.Homotopy.trans_apply]
        exact dif_neg ht
      simp only [he]
      exact hG _

private def Goal (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ f : Disk n → Space n, IsRMap δ f →
      ∃ H : unitInterval × Disk n → Space n,
        Continuous H ∧ (∀ x, H (0, x) = f x) ∧
        (∀ t : unitInterval, IsRMap ε (fun x => H (t, x))) ∧
        Function.Injective (fun x => H (1, x))

private theorem goal_of_chain {n : ℕ} {ε : ℝ} (he : 0 < ε) {f g : DiskMap n}
    (hg : Function.Injective g) (h : Chain ε f g) :
    ∃ H : unitInterval × Disk n → Space n,
      Continuous H ∧ (∀ x, H (0, x) = f x) ∧
      (∀ t : unitInterval, IsRMap ε (fun x ↦ H (t, x))) ∧ Function.Injective (fun x ↦ H (1, x)) := by
  obtain ⟨H, hH⟩ := chain_homotopy he.le h
  exact ⟨H, map_continuous H, H.apply_zero, hH, by simpa only [H.apply_one] using hg⟩

private theorem goal_zero : Goal 0 := by
  intro ε he
  refine ⟨ε, he, fun f hf ↦ ?_⟩
  have eq (x y : Disk 0) : x = y := by
    apply Subtype.ext
    ext i
    exact Fin.elim0 i
  exact ⟨fun p ↦ f p.2, hf.1.comp continuous_snd, fun _ ↦ rfl, fun _ ↦ hf,
    fun x y _ ↦ eq x y⟩

private def coord (x : Space 1) : ℝ := x 0

private theorem coord_injective : Function.Injective coord := by
  intro x y h
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  simpa only [hi, coord] using h

private theorem coord_continuous : Continuous coord := (EuclideanSpace.proj (0 : Fin 1)).continuous

private theorem dist_coord (x y : Space 1) : dist x y = |coord x - coord y| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq (dist_nonneg)]
  rfl

private noncomputable def endpoint (a : ℝ) (ha : |a| ≤ 1) : Disk 1 :=
  ⟨EuclideanSpace.single (0 : Fin 1) a, by
    rw [Metric.mem_closedBall, dist_coord]
    simpa [coord] using ha⟩

private noncomputable def leftEnd : Disk 1 := endpoint (-1) (by norm_num)
private noncomputable def rightEnd : Disk 1 := endpoint 1 (by norm_num)

private theorem left_coord : coord leftEnd.val = -1 := by simp [leftEnd, endpoint, coord]
private theorem right_coord : coord rightEnd.val = 1 := by simp [rightEnd, endpoint, coord]

private theorem coordinate_bounds (x : Disk 1) : -1 ≤ coord x.val ∧ coord x.val ≤ 1 := by
  have hx := Metric.mem_closedBall.mp x.property
  rw [dist_coord] at hx
  exact abs_le.mp (by simpa [coord] using hx)

private noncomputable def move (a b : Disk 1) (t : unitInterval) : Disk 1 :=
  ⟨(1 - (t : ℝ)) • a.val + (t : ℝ) • b.val,
    (convex_closedBall (0 : Space 1) 1) a.property b.property
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)⟩

private theorem move_continuous (a b : Disk 1) : Continuous (move a b) := by
  apply Continuous.subtype_mk
  fun_prop

private theorem move_coord (a b : Disk 1) (t : unitInterval) :
    coord (move a b t).val = (1 - (t : ℝ)) * coord a.val + (t : ℝ) * coord b.val := rfl

private theorem move_zero (a b : Disk 1) : move a b 0 = a := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) • a.val + (0 : ℝ) • b.val = a.val
  simp

private theorem move_one (a b : Disk 1) : move a b 1 = b := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) • a.val + (1 : ℝ) • b.val = b.val
  simp

private theorem ordered_images {f : Disk 1 → Space 1} {δ : ℝ} (hf : IsRMap δ f)
    {x y : Disk 1} (hδ : δ < coord y.val - coord x.val)
    (hs : 0 < coord y.val - coord x.val) :
    (coord (f x) < coord (f y) ↔ coord (f leftEnd) < coord (f rightEnd)) := by
  let gap (t : unitInterval) := coord (f (move y rightEnd t)) - coord (f (move x leftEnd t))
  have hgap : Continuous gap :=
    (coord_continuous.comp (hf.1.comp (move_continuous _ _))).sub
      (coord_continuous.comp (hf.1.comp (move_continuous _ _)))
  have hnever (t : unitInterval) : gap t ≠ 0 := by
    have hd : coord (move y rightEnd t).val - coord (move x leftEnd t).val ≥
        coord y.val - coord x.val := by
      rw [move_coord, move_coord, left_coord, right_coord]
      have hx : 0 ≤ coord x.val + 1 := by linarith [(coordinate_bounds x).1]
      nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr (coordinate_bounds y).2),
        mul_nonneg t.property.1 hx]
    have hdist : δ < dist (move y rightEnd t) (move x leftEnd t) := by
      rw [show dist (move y rightEnd t) (move x leftEnd t) =
        |coord (move y rightEnd t).val - coord (move x leftEnd t).val| from dist_coord _ _,
        abs_of_pos (hs.trans_le hd)]
      exact hδ.trans_le hd
    intro he
    exact separate hf hdist (coord_injective (sub_eq_zero.mp he))
  have sameSign : 0 < gap 0 ↔ 0 < gap 1 := by
    have hpre : IsPreconnected (range gap) := isPreconnected_range hgap
    have hzero (a b : unitInterval) (ha : gap a ≤ 0) (hb : 0 ≤ gap b) : False := by
      obtain ⟨c, hc⟩ : (0 : ℝ) ∈ range gap :=
        hpre.ordConnected.out (mem_range_self a) (mem_range_self b) ⟨ha, hb⟩
      exact hnever c hc
    exact ⟨fun h ↦ lt_of_not_ge fun hn ↦ hzero 1 0 hn h.le,
      fun h ↦ lt_of_not_ge fun hn ↦ hzero 0 1 hn h.le⟩
  simpa [gap, move_zero, move_one, sub_pos] using sameSign

private theorem goal_one : Goal 1 := by
  intro ε he
  refine ⟨ε, he, fun f hf ↦ ?_⟩
  let fc : DiskMap 1 := ⟨f, hf.1⟩
  let sign : ℝ := if coord (f leftEnd) < coord (f rightEnd) then 1 else -1
  let g : DiskMap 1 := ⟨fun x ↦ sign • x.val, by fun_prop⟩
  have hgi : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    dsimp [g, sign] at h
    split_ifs at h <;> simpa using h
  apply goal_of_chain (f := fc) he hgi
  apply Chain.last
  have forward (x y : Disk 1) (hxy : ε < coord y.val - coord x.val) :
      fc x ≠ fc y ∧ ∀ a : ℝ, 0 ≤ a → g x - g y ≠ -a • (fc x - fc y) := by
    have hpos := he.trans hxy
    have hne : f x ≠ f y := separate hf (x := x) (y := y) (by
      rw [dist_comm, show dist y x = |coord y.val - coord x.val| from dist_coord _ _, abs_of_pos hpos]
      exact hxy)
    refine ⟨hne, fun a ha h ↦ ?_⟩
    have hi : sign * (coord x.val - coord y.val) = -a * (coord (f x) - coord (f y)) := by
      have hp : sign * coord x.val - sign * coord y.val = -a * (coord (f x) - coord (f y)) :=
        congrArg coord h
      rwa [mul_sub]
    have hs := ordered_images hf hxy hpos
    by_cases hh : coord (f leftEnd) < coord (f rightEnd)
    · simp only [sign, if_pos hh, one_mul] at hi
      nlinarith [mul_nonneg ha (sub_nonneg.mpr (hs.mpr hh).le)]
    · simp only [sign, if_neg hh, neg_one_mul] at hi
      have hnonpos : coord (f y) - coord (f x) ≤ 0 :=
        sub_nonpos.mpr (le_of_not_gt fun hlt ↦ hh (hs.mp hlt))
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hnonpos]
  intro x y hxy
  have hd : ε < |coord x.val - coord y.val| := by
    simpa only [show dist x y = |coord x.val - coord y.val| from dist_coord _ _] using hxy
  rcases abs_cases (coord x.val - coord y.val) with ⟨h, _⟩ | ⟨h, _⟩
  · have h' : ε < coord x.val - coord y.val := h ▸ hd
    obtain ⟨hh, hg⟩ := forward y x h'
    refine ⟨Ne.symm hh, fun a ha hbad ↦ hg a ha ?_⟩
    have hneg := congrArg Neg.neg hbad
    simpa only [neg_sub, ← smul_neg] using hneg
  · have h' : ε < coord y.val - coord x.val := by linarith
    exact forward x y h'

private def ChainAssertion (dimensions : ℕ → Prop) : Prop :=
  ∀ n, dimensions n → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ f : DiskMap n, IsRMap δ f →
      ∃ g : DiskMap n, Function.Injective g ∧ Chain ε f g

/-- An affine chain of small-fibre stages in dimensions two through five. -/
def H1 : Prop := ChainAssertion fun n ↦ 2 ≤ n ∧ n < 6

/-- The same chain criterion in the dimensions covered by the manifold
approximation theorem motivating the source question. -/
def H2 : Prop := ChainAssertion fun n ↦ 6 ≤ n

theorem main : H1 → H2 → type_of% @OMA.S_mo_407006.main := by
  intro hlow hhigh n
  change Goal n
  rcases n with _ | n
  · exact goal_zero
  rcases n with _ | n
  · exact goal_one
  intro ε he
  have h : ∃ δ : ℝ, 0 < δ ∧ ∀ f : DiskMap (n + 2), IsRMap δ f →
      ∃ g : DiskMap (n + 2), Function.Injective g ∧ Chain ε f g := by
    by_cases hn : n + 2 < 6
    · exact hlow (n + 2) ⟨by omega, hn⟩ ε he
    · exact hhigh (n + 2) (by omega) ε he
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun f hf ↦ ?_⟩
  let fc : DiskMap (n + 2) := ⟨f, hf.1⟩
  obtain ⟨g, hg, hc⟩ := h fc hf
  exact goal_of_chain he hg hc

end OMA.R_mo_407006_R1
