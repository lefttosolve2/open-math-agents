import OMAStatements.S_mo_310458

-- Credit: @para1lel

namespace OMA.R_mo_310458_R1

open Set Filter OMA.S_mo_310458
open scoped Topology

private theorem compactRealization (k : ℕ) : CompactSpace (Realization k) := by
  classical
  let V := Fin (vertexCount (rawFaces k))
  let face (s : List ℕ) : Set (V → ℝ) := {f | ∀ i ∉ toFinsetFin (vertexCount (rawFaces k)) s, f i = 0}
  have faceClosed (s : List ℕ) : IsClosed (face s) := by
    have heq : face s = ⋂ i, ⋂ (_ : i ∉ toFinsetFin (vertexCount (rawFaces k)) s),
        {f : V → ℝ | f i = 0} := by
      ext f
      simp [face]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
  have eqSet : realizationSet k =
      ((⋂ i : V, {f : V → ℝ | 0 ≤ f i}) ∩ {f : V → ℝ | ∑ i, f i = 1}) ∩
        ⋃ s ∈ (rawFaces k).toFinset, face s := by
    ext f
    simp only [realizationSet, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_iUnion,
      List.mem_toFinset, face]
    constructor
    · rintro ⟨hPos, hSum, s, hs, hSupp⟩
      exact ⟨⟨hPos, hSum⟩, s, hs, fun i hi => not_not.mp fun hn => hi (hSupp hn)⟩
    · rintro ⟨⟨hPos, hSum⟩, s, hs, hZero⟩
      exact ⟨hPos, hSum, s, hs, fun i hi => by_contra fun hn => hi (hZero i hn)⟩
  have hClosed : IsClosed (realizationSet k) := by
    rw [eqSet]
    exact ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
      (isClosed_biUnion_finset fun s _ => faceClosed s)
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_univ_pi fun _ : V => isCompact_Icc (α := ℝ) (a := 0) (b := 1)).of_isClosed_subset hClosed
  intro f hf i _
  refine ⟨hf.1 i, ?_⟩
  rw [← hf.2.1]
  exact Finset.single_le_sum (fun j _ => hf.1 j) (Finset.mem_univ i)

private def Sample (k n : ℕ) (x : Realization k) : Prop :=
  ∀ i, ∃ q : ℚ, q.den ≤ n ∧ (q : ℝ) = x.val i

private abbrev Grid (k : ℕ) := {x : Realization k // ∃ n, Sample k n x}

private theorem sampleMono {k n n' : ℕ} {x : Realization k}
    (hn : n ≤ n') (hx : Sample k n x) : Sample k n' x := by
  intro i
  obtain ⟨q, hq, he⟩ := hx i
  exact ⟨q, hq.trans hn, he⟩

private theorem gridDense (k : ℕ) : DenseRange (Subtype.val : Grid k → Realization k) := by
  classical
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  let V := Fin (vertexCount (rawFaces k))
  let δ : ℝ := ε / (Fintype.card V + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hApprox (i : V) : ∃ q : ℚ, x.val i ≤ (q : ℝ) ∧ (q : ℝ) ≤ x.val i + δ ∧
      (x.val i = 0 → q = 0) := by
    by_cases hx : x.val i = 0
    · exact ⟨0, by simp [hx], by simpa [hx] using hδ.le, fun _ => rfl⟩
    · obtain ⟨q, ha, hb⟩ := exists_rat_btwn (lt_add_of_pos_right (x.val i) hδ)
      exact ⟨q, ha.le, hb.le, fun hz => (hx hz).elim⟩
  choose q hqLower hqUpper hqZero using hApprox
  let s : ℚ := ∑ i, q i
  have hsCast : (s : ℝ) = ∑ i, (q i : ℝ) := by simp [s]
  have hsLower : 1 ≤ (s : ℝ) := by
    rw [hsCast, ← x.property.2.1]
    exact Finset.sum_le_sum fun i _ => hqLower i
  have hsUpper : (s : ℝ) ≤ 1 + Fintype.card V * δ := by
    rw [hsCast]
    calc
      _ ≤ ∑ i : V, (x.val i + δ) := Finset.sum_le_sum fun i _ => hqUpper i
      _ = _ := by
        have hxSum : (∑ i : V, x.val i) = 1 := x.property.2.1
        simp [Finset.sum_add_distrib, hxSum, nsmul_eq_mul]
  have hs : 0 < (s : ℝ) := zero_lt_one.trans_le hsLower
  have hsRat : s ≠ 0 := by exact_mod_cast hs.ne'
  let r (i : V) : ℚ := q i / s
  let y (i : V) : ℝ := r i
  have hy (i : V) : y i = (q i : ℝ) / (s : ℝ) := by simp [y, r]
  have hyReal : y ∈ realizationSet k := by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rw [hy]
      exact div_nonneg ((x.property.1 i).trans (hqLower i)) hs.le
    · change (∑ i : V, (r i : ℝ)) = 1
      rw [← Rat.cast_sum]
      norm_cast
      change (∑ i : V, q i / s) = 1
      rw [← Finset.sum_div, div_self hsRat]
    · obtain ⟨f, hf, hx⟩ := x.property.2.2
      refine ⟨f, hf, fun i hi => ?_⟩
      by_contra hn
      have hz : x.val i = 0 := not_not.mp fun hne => hn (hx hne)
      exact hi (by simp [hy, hqZero i hz])
  let z : Realization k := ⟨y, hyReal⟩
  have hzGrid : ∃ n, Sample k n z := ⟨Finset.univ.sup fun i : V => (r i).den,
    fun i => ⟨r i, Finset.le_sup (f := fun i : V => (r i).den) (Finset.mem_univ i), rfl⟩⟩
  refine ⟨z, ⟨⟨z, hzGrid⟩, rfl⟩, ?_⟩
  change dist x.val y < ε
  apply (dist_pi_lt_iff hε).mpr
  intro i
  rw [Real.dist_eq, abs_sub_lt_iff, hy]
  have hxi0 := x.property.1 i
  have hxi1 : x.val i ≤ 1 := by
    rw [← x.property.2.1]
    exact Finset.single_le_sum (fun j _ => x.property.1 j) (Finset.mem_univ i)
  have hsmall : (Fintype.card V : ℝ) * δ < ε := by
    have he : (Fintype.card V + 1 : ℝ) * δ = ε := by
      dsimp [δ]
      field_simp
    linarith
  have hq0 := hxi0.trans (hqLower i)
  have hysmall : (q i : ℝ) / (s : ℝ) ≤ x.val i + δ :=
    (div_le_self hq0 hsLower).trans (hqUpper i)
  have hxsmall : x.val i - (q i : ℝ) / (s : ℝ) ≤ (Fintype.card V : ℝ) * δ := by
    have hmul : x.val i * ((s : ℝ) - 1) ≤ (Fintype.card V : ℝ) * δ :=
      (mul_le_mul_of_nonneg_right hxi1 (sub_nonneg.mpr hsLower)).trans (by linarith)
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hs]
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card V)) hδ.le) (sub_nonneg.mpr hsLower), hqLower i]
  refine ⟨hxsmall.trans_lt hsmall, ?_⟩
  have hStrict : δ < ε ∨ Fintype.card V = 0 := by
    by_cases hz : Fintype.card V = 0
    · exact Or.inr hz
    · left
      exact (div_lt_self hε (by exact_mod_cast Nat.lt_add_one_of_le (Nat.one_le_iff_ne_zero.mpr hz)))
  rcases hStrict with hlt | he
  · linarith
  · exact (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨i⟩) he).elim

private def Distorts {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (m : ℕ) (p q : X × Y) : Prop :=
  dist p.1 q.1 ^ (m + 1) ≤ (m + 1 : ℝ) * dist p.2 q.2 ∧
  dist p.2 q.2 ^ (m + 1) ≤ (m + 1 : ℝ) * dist p.1 q.1

private theorem closedDistorts {X Y : Type} [MetricSpace X] [MetricSpace Y] (m : ℕ) :
    IsClosed {pq : (X × Y) × (X × Y) | Distorts m pq.1 pq.2} := by
  have hF : Continuous fun pq : (X × Y) × (X × Y) => dist pq.1.1 pq.2.1 :=
    continuous_fst.fst.dist continuous_snd.fst
  have hS : Continuous fun pq : (X × Y) × (X × Y) => dist pq.1.2 pq.2.2 :=
    continuous_fst.snd.dist continuous_snd.snd
  exact (isClosed_le (hF.pow _) (continuous_const.mul hS)).inter
    (isClosed_le (hS.pow _) (continuous_const.mul hF))

private abbrev Index (k l : ℕ) := Grid k ⊕ Grid l

private def AtScale {k l : ℕ} (n : ℕ) : Index k l → Prop
  | .inl x => Sample k n x.val
  | .inr y => Sample l n y.val

private def Anchored {k l : ℕ} (i : Index k l) (z : Realization k × Realization l) : Prop :=
  match i with
  | .inl x => z.1 = x.val
  | .inr y => z.2 = y.val

private def Matches (k l m n : ℕ) : Set (Index k l → Realization k × Realization l) :=
  {g | (∀ i, AtScale n i → Anchored i (g i)) ∧
    ∀ i j, AtScale n i → AtScale n j → Distorts m (g i) (g j)}

private def FiniteFit (k l m n : ℕ) : Prop := (Matches k l m n).Nonempty

private theorem matchesClosed (k l m n : ℕ) : IsClosed (Matches k l m n) := by
  have hAnch (i : Index k l) : IsClosed {g : Index k l → Realization k × Realization l | Anchored i (g i)} := by
    cases i with
    | inl x => exact isClosed_eq (continuous_apply _).fst continuous_const
    | inr y => exact isClosed_eq (continuous_apply _).snd continuous_const
  have hDis (i j : Index k l) : IsClosed {g : Index k l → Realization k × Realization l |
      Distorts m (g i) (g j)} := by
    let ev (g : Index k l → Realization k × Realization l) := (g i, g j)
    have hev : Continuous ev := (continuous_apply i).prodMk (continuous_apply j)
    change IsClosed (ev ⁻¹' {pq | Distorts m pq.1 pq.2})
    exact (closedDistorts (X := Realization k) (Y := Realization l) m).preimage hev
  have heq : Matches k l m n =
      (⋂ i, ⋂ (_ : AtScale n i), {g | Anchored i (g i)}) ∩
        ⋂ i, ⋂ j, ⋂ (_ : AtScale n i), ⋂ (_ : AtScale n j), {g | Distorts m (g i) (g j)} := by
    ext g
    simp [Matches]
  rw [heq]
  exact (isClosed_iInter fun i => isClosed_iInter fun _ => hAnch i).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ => hDis i j)

private theorem atScaleMono {k l n n' : ℕ} (h : n ≤ n') (i : Index k l)
    (hi : AtScale n i) : AtScale n' i := by
  cases i <;> exact sampleMono h hi

private theorem atScaleSome {k l : ℕ} (i : Index k l) : ∃ n, AtScale n i := by
  cases i with
  | inl x => exact x.2
  | inr y => exact y.2

set_option maxHeartbeats 1200000 in
private theorem homeoOfMatches {k l m : ℕ} (h : ∀ n, FiniteFit k l m n) :
    RealizationsHomeomorphic k l := by
  classical
  letI := compactRealization k
  letI := compactRealization l
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (Matches k l m) (fun n _ hn => ⟨fun i hi => hn.1 i (atScaleMono (Nat.le_succ n) i hi),
      fun i j hi hj => hn.2 i j (atScaleMono (Nat.le_succ n) i hi) (atScaleMono (Nat.le_succ n) j hj)⟩)
    h (matchesClosed k l m 0).isCompact (matchesClosed k l m)
  have hgAnchor (i : Index k l) : Anchored i (g i) := by
    obtain ⟨n, hn⟩ := atScaleSome i
    exact (mem_iInter.mp hg n).1 i hn
  have hgDis (i j : Index k l) : Distorts m (g i) (g j) := by
    obtain ⟨a, ha⟩ := atScaleSome i
    obtain ⟨b, hb⟩ := atScaleSome j
    exact (mem_iInter.mp hg (max a b)).2 i j
      (atScaleMono (le_max_left _ _) i ha) (atScaleMono (le_max_right _ _) j hb)
  let S := closure (range g)
  have hCompact : IsCompact S := isClosed_closure.isCompact
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hCompact
  have hDist (p q : S) : Distorts m p.val q.val := by
    let R : Set ((Realization k × Realization l) × (Realization k × Realization l)) :=
      {z | Distorts m z.1 z.2}
    have he : range g ×ˢ range g ⊆ R := by
      rintro ⟨_, _⟩ ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
      exact hgDis i j
    have hp : (p.val, q.val) ∈ closure (range g ×ˢ range g) := by
      rw [closure_prod_eq]
      exact ⟨p.property, q.property⟩
    have hc : IsClosed R := closedDistorts (X := Realization k) (Y := Realization l) m
    show (p.val, q.val) ∈ R
    exact closure_minimal he hc hp
  let f (p : S) := p.val.1
  let t (p : S) := p.val.2
  have hf : Continuous f := continuous_subtype_val.fst
  have ht : Continuous t := continuous_subtype_val.snd
  have hfs : Function.Surjective f := by
    have hSubset : range (Subtype.val : Grid k → Realization k) ⊆ range f := by
      rintro x ⟨a, rfl⟩
      exact ⟨⟨g (.inl a), subset_closure (mem_range_self _)⟩, hgAnchor (.inl a)⟩
    intro x
    exact closure_minimal hSubset (isCompact_range hf).isClosed (gridDense k x)
  have hts : Function.Surjective t := by
    have hSubset : range (Subtype.val : Grid l → Realization l) ⊆ range t := by
      rintro y ⟨a, rfl⟩
      exact ⟨⟨g (.inr a), subset_closure (mem_range_self _)⟩, hgAnchor (.inr a)⟩
    intro y
    exact closure_minimal hSubset (isCompact_range ht).isClosed (gridDense l y)
  have hfInj : Function.Injective f := by
    intro p q hpq
    have hp : dist p.val.2 q.val.2 ^ (m + 1) ≤ 0 := by
      simpa [f, hpq] using (hDist p q).2
    have htEq : p.val.2 = q.val.2 := by
      by_contra hn
      exact (not_lt_of_ge hp) (pow_pos (dist_pos.mpr hn) _)
    exact Subtype.ext (Prod.ext hpq htEq)
  have htInj : Function.Injective t := by
    intro p q hpq
    have hp : dist p.val.1 q.val.1 ^ (m + 1) ≤ 0 := by
      simpa [t, hpq] using (hDist p q).1
    have hfEq : p.val.1 = q.val.1 := by
      by_contra hn
      exact (not_lt_of_ge hp) (pow_pos (dist_pos.mpr hn) _)
    exact Subtype.ext (Prod.ext hfEq hpq)
  let e₁ := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfInj, hfs⟩)
  let e₂ := ht.homeoOfEquivCompactToT2 (f := Equiv.ofBijective t ⟨htInj, hts⟩)
  exact ⟨e₁.symm.trans e₂⟩

private theorem fitOfHomeo {k l m : ℕ} (e : Realization k ≃ₜ Realization l)
    (h : ∀ x y, Distorts m (x, e x) (y, e y)) (n : ℕ) : FiniteFit k l m n := by
  let x : Index k l → Realization k := Sum.elim Subtype.val (fun y => e.symm y.val)
  refine ⟨fun i => (x i, e (x i)), ⟨?_, fun i j _ _ => h (x i) (x j)⟩⟩
  rintro (a | b) _
  · rfl
  · exact e.apply_symm_apply b.val

/-- Homeomorphic realizations admit a homeomorphism with a common finite exponent
and bound on distortion for both directions. -/
def H1 : Prop :=
  ∀ k l, Nonempty (Realization k ≃ₜ Realization l) →
    ∃ m : ℕ, ∃ e : Realization k ≃ₜ Realization l,
      ∀ x y, Distorts m (x, e x) (y, e y)

/-- Finite fit with fixed distortion and denominator bounds is effectively decidable. -/
def H2 : Prop :=
  ComputablePred fun p : ((ℕ × ℕ) × ℕ) × ℕ => FiniteFit p.1.1.1 p.1.1.2 p.1.2 p.2

/-- There is a computable denominator cutoff at which feasibility entails feasibility at every scale. -/
def H3 : Prop :=
  ∃ b : (ℕ × ℕ) × ℕ → ℕ, Computable b ∧
    ∀ p : (ℕ × ℕ) × ℕ, FiniteFit p.1.1 p.1.2 p.2 (b p) →
      ∀ n, FiniteFit p.1.1 p.1.2 p.2 n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_310458.main := by
  classical
  intro hHome hComp
  rintro ⟨b, hb, hCutoff⟩
  obtain ⟨d, hd, he⟩ := ComputablePred.computable_iff.mp hComp
  let P (p : (ℕ × ℕ) × ℕ) := FiniteFit p.1.1 p.1.2 p.2 (b p)
  have hP (p : (ℕ × ℕ) × ℕ) : P p ↔ d (p, b p) = true := by
    change (fun q : ((ℕ × ℕ) × ℕ) × ℕ => FiniteFit q.1.1.1 q.1.1.2 q.1.2 q.2) (p, b p) ↔ _
    rw [he]
  have hSearch : Partrec fun p : ℕ × ℕ => Nat.rfind (fun m => Part.some (d ((p, m), b (p, m)))) :=
    Partrec.rfind (hd.comp (Computable.id.pair hb)).partrec
  apply hSearch.dom_re.of_eq
  intro p
  constructor
  · intro hp
    obtain ⟨m, hm, _⟩ := Nat.rfind_dom.mp hp
    have hFit : P (p, m) := (hP (p, m)).mpr (by simpa using hm)
    exact homeoOfMatches (hCutoff (p, m) hFit)
  · intro hp
    obtain ⟨m, e, hm⟩ := hHome p.1 p.2 hp
    exact Nat.rfind_dom.mpr ⟨m, by simpa using (hP (p, m)).mp (fitOfHomeo e hm (b (p, m))), fun _ => trivial⟩

end OMA.R_mo_310458_R1
