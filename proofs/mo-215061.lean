import OMAStatements.S_mo_215061

-- Problem: mo-215061 (statement written in this run, statements/mo-215061.lean)
-- Credit: @julianibarz
open Set
open scoped BigOperators

namespace OMA.Mo215061

private theorem existsLog {ι : Type*} [Fintype ι] {s : Set (ι → ℝ)}
    (hs : Convex ℝ s) (hne : s.Nonempty) {g : s → ℂ} (hg : Continuous g)
    (hn : ∀ x, g x ≠ 0) :
    ∃ l : s → ℂ, Continuous l ∧ ∀ x, Complex.exp (l x) = g x := by
  let := hs.contractibleSpace hne
  let := hs.locallyPathConnectedSpace
  obtain ⟨x, hx⟩ := hne
  let x₀ : s := ⟨x, hx⟩
  let g' : C(s, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨g x, hn x⟩, hg.subtype_mk _⟩
  have h₀ : (⟨Complex.exp (Complex.log (g x₀)), Complex.exp_ne_zero _⟩ :
      {z : ℂ // z ≠ 0}) = g' x₀ := Subtype.ext (Complex.exp_log (hn x₀))
  obtain ⟨l, ⟨_, hl⟩, _⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g' x₀ _ h₀
  exact ⟨l, l.continuous, fun x => congrArg Subtype.val (congrFun hl x)⟩

private theorem constantLog {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {l : X → ℂ} (hl : Continuous l) (he : ∀ x y, Complex.exp (l x) = Complex.exp (l y))
    (x y : X) : l x = l y :=
  Complex.isCoveringMap_exp.const_of_comp hl (fun x y => Subtype.ext (he x y)) x y


private abbrev P := Equiv.Perm (Fin 4)
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Simplex := ↥(stdSimplex ℝ P)

private def supported (s : Set P) : Set (P → ℝ) :=
  {t | t ∈ stdSimplex ℝ P ∧ ∀ p ∉ s, t p = 0}

private theorem supportedConvex (s : Set P) : Convex ℝ (supported s) := by
  intro x hx y hy a b ha hb hab
  exact ⟨convex_stdSimplex ℝ P hx.1 hy.1 ha hb hab,
    fun p hp => by simp [Pi.add_apply, Pi.smul_apply, hx.2 p hp, hy.2 p hp]⟩

private theorem supportedClosed (s : Set P) : IsClosed (supported s) := by
  have he : supported s = stdSimplex ℝ P ∩ ⋂ p : P, ⋂ _ : p ∉ s, {t : P → ℝ | t p = 0} := by
    ext t
    simp [supported]
  rw [he]
  exact (isClosed_stdSimplex ℝ P).inter
    (isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply p) continuous_const)

private def vertex (p : P) : Simplex := ⟨Pi.single p 1, single_mem_stdSimplex ℝ p⟩

private theorem vertexIn {s : Set P} {p : P} (hp : p ∈ s) :
    (vertex p).val ∈ supported s := by
  refine ⟨(vertex p).2, fun q hq => ?_⟩
  have h : q ≠ p := by
    rintro rfl
    exact hq hp
  exact Pi.single_eq_of_ne h _

private theorem permEntry {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (p : Equiv.Perm n) (i j : n) : p.permMatrix R i j = if p i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

private theorem birkhoffEntry (t : P → ℝ) (i j : Fin 4) :
    OMA.S_mo_215061.birkhoff t i j = ∑ p : P, t p * (if p i = j then 1 else 0) := by
  simp only [OMA.S_mo_215061.birkhoff, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, permEntry]

private theorem birkhoffZero {s : Set P} {t : P → ℝ} (ht : t ∈ supported s) (i j : Fin 4)
    (h : ∀ p ∈ s, p i ≠ j) : OMA.S_mo_215061.birkhoff t i j = 0 := by
  rw [birkhoffEntry]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : p ∈ s
  · rw [if_neg (h p hp), mul_zero]
  · rw [ht.2 p hp, zero_mul]

private theorem birkhoffOne {s : Set P} {t : P → ℝ} (ht : t ∈ supported s) (i j : Fin 4)
    (h : ∀ p ∈ s, p i = j) : OMA.S_mo_215061.birkhoff t i j = 1 := by
  rw [birkhoffEntry]
  refine Eq.trans (Finset.sum_congr rfl ?_) ht.1.2
  intro p _
  by_cases hp : p ∈ s
  · rw [if_pos (h p hp), mul_one]
  · rw [ht.2 p hp, zero_mul]

private theorem birkhoffContinuous (i j : Fin 4) :
    Continuous (fun t : Simplex => OMA.S_mo_215061.birkhoff t.val i j) := by
  simp only [birkhoffEntry]
  exact continuous_finsetSum _ fun p _ =>
    ((continuous_apply p).comp continuous_subtype_val).mul continuous_const

private abbrev Fixed (i j : Fin 4) := supported {p | p i = j}

private theorem extendRowLog {f : Simplex → Mat} (hc : Continuous f)
    (hd : ∀ t, (f t).det ≠ 0)
    (hs : ∀ t i j, OMA.S_mo_215061.birkhoff t.val i j = 0 → f t i j = 0)
    (i j : Fin 4) :
    ∃ l : C(P → ℝ, ℂ), ∀ t : Simplex, t.val ∈ Fixed i j → Complex.exp (l t.val) = f t i j := by
  let sub (t : Fixed i j) : Simplex := ⟨t.val, t.2.1⟩
  have hsub : Continuous sub := continuous_subtype_val.subtype_mk _
  have hn (t : Fixed i j) : f (sub t) i j ≠ 0 := by
    intro h
    apply hd (sub t)
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro k
    by_cases hk : k = j
    · simpa [hk] using h
    · apply hs
      exact birkhoffZero t.2 i k (fun p hp => (show p i = j from hp) ▸ Ne.symm hk)
  have hne : (Fixed i j).Nonempty :=
    ⟨_, vertexIn (show Equiv.swap i j ∈ {p : P | p i = j} from Equiv.swap_apply_left _ _)⟩
  obtain ⟨l, hl, he⟩ := existsLog (supportedConvex _) hne ((hc.comp hsub).matrix_elem i j) hn
  obtain ⟨L, hL⟩ := (⟨l, hl⟩ : C(Fixed i j, ℂ)).exists_restrict_eq (supportedClosed _)
  refine ⟨L, fun t ht => ?_⟩
  have hx : L t.val = l ⟨t.val, ht⟩ := DFunLike.congr_fun hL ⟨t.val, ht⟩
  rw [hx]
  exact he ⟨t.val, ht⟩

private theorem normalize {f : Simplex → Mat} (hc : Continuous f)
    (hd : ∀ t, (f t).det ≠ 0)
    (hs : ∀ t i j, OMA.S_mo_215061.birkhoff t.val i j = 0 → f t i j = 0) :
    ∃ F : Simplex → Mat, Continuous F ∧ (∀ t, (F t).det ≠ 0) ∧
      (∀ t i j, OMA.S_mo_215061.birkhoff t.val i j = 0 → F t i j = 0) ∧
      ∀ t i j, t.val ∈ Fixed i j → F t i j = 1 := by
  choose l hl using extendRowLog hc hd hs
  let scale (t : Simplex) (i : Fin 4) :=
    Complex.exp (-∑ j : Fin 4, (OMA.S_mo_215061.birkhoff t.val i j : ℂ) * l i j t.val)
  let F (t : Simplex) : Mat := Matrix.of fun i j => scale t i * f t i j
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · apply continuous_matrix
    intro i j
    apply Continuous.mul _ (hc.matrix_elem i j)
    exact Complex.continuous_exp.comp (Continuous.neg (continuous_finsetSum _ fun k _ =>
      (Complex.continuous_ofReal.comp (birkhoffContinuous i k)).mul
        ((l i k).continuous.comp continuous_subtype_val)))
  · intro t
    change (Matrix.of fun i j => scale t i * f t i j).det ≠ 0
    rw [Matrix.det_mul_column]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => Complex.exp_ne_zero _) (hd t)
  · intro t i j h
    change scale t i * f t i j = 0
    rw [hs t i j h, mul_zero]
  · intro t i j ht
    have hsum : (∑ k : Fin 4, (OMA.S_mo_215061.birkhoff t.val i k : ℂ) * l i k t.val) =
        l i j t.val := by
      rw [Finset.sum_eq_single j]
      · rw [birkhoffOne ht i j (fun p hp => hp), Complex.ofReal_one, one_mul]
      · intro k _ hk
        rw [birkhoffZero ht i k (fun p hp => (show p i = j from hp) ▸ Ne.symm hk),
          Complex.ofReal_zero, zero_mul]
      · simp
    change scale t i * f t i j = 1
    rw [show scale t i = (f t i j)⁻¹ by simp only [scale, hsum, Complex.exp_neg, hl i j t ht]]
    apply inv_mul_cancel₀
    rw [← hl i j t ht]
    exact Complex.exp_ne_zero _

private def flip (b : Bool) : Equiv.Perm (Fin 2) :=
  if b then Equiv.swap 0 1 else 1

private def blockRows (r : P) : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
  finSumFinEquiv.trans r

private def corner (r p : P) (u : Bool × Bool) : P :=
  let e := blockRows r
  (e.symm.trans (Equiv.sumCongr (flip u.1) (flip u.2))).trans (e.trans p)

private theorem cornerApply (r p : P) (u : Bool × Bool) (x : Fin 2 ⊕ Fin 2) :
    corner r p u (blockRows r x) =
      p (blockRows r (Equiv.sumCongr (flip u.1) (flip u.2) x)) := by
  simp [corner]

private abbrev Square (r p : P) := supported (range (corner r p))
private abbrev Edge (r p : P) (c : Bool → Bool × Bool) := supported (range (corner r p ∘ c))

private def squareVertex (r p : P) (u : Bool × Bool) : Square r p :=
  ⟨(vertex (corner r p u)).val, vertexIn ⟨u, rfl⟩⟩

private def edgeToSquare {r p : P} {c : Bool → Bool × Bool} (t : Edge r p c) : Square r p :=
  ⟨t.val, t.2.1, fun q hq => t.2.2 q (fun ⟨b, hb⟩ => hq ⟨c b, hb⟩)⟩

private theorem edgeConstant {r p : P} {c : Bool → Bool × Bool} {l : Square r p → ℂ}
    (hl : Continuous l) {z : ℂ} (hz : ∀ t : Edge r p c, Complex.exp (l (edgeToSquare t)) = z) :
    l (squareVertex r p (c false)) = l (squareVertex r p (c true)) := by
  let x (b : Bool) : Edge r p c := ⟨(vertex (corner r p (c b))).val, vertexIn ⟨b, rfl⟩⟩
  let := (supportedConvex _).contractibleSpace ⟨_, (x false).2⟩
  exact constantLog (hl.comp (continuous_subtype_val.subtype_mk _))
    (fun a b => (hz a).trans (hz b).symm) (x false) (x true)

private def faceMat (F : Simplex → Mat) (r p : P) (t : Square r p) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  (F ⟨t.val, t.2.1⟩).submatrix (blockRows r) (p ∘ blockRows r)

private theorem faceMatContinuous {F : Simplex → Mat} (hc : Continuous F) (r p : P) :
    Continuous (faceMat F r p) :=
  continuous_matrix fun i j =>
    (hc.comp (continuous_subtype_val.subtype_mk _)).matrix_elem (blockRows r i) (p (blockRows r j))

private def firstBlock (F : Simplex → Mat) (r p : P) (t : Square r p) :
    Matrix (Fin 2) (Fin 2) ℂ := (faceMat F r p t).submatrix Sum.inl Sum.inl

private def secondBlock (F : Simplex → Mat) (r p : P) (t : Square r p) :
    Matrix (Fin 2) (Fin 2) ℂ := (faceMat F r p t).submatrix Sum.inr Sum.inr

private abbrev SupportedMap (F : Simplex → Mat) :=
  ∀ t i j, OMA.S_mo_215061.birkhoff t.val i j = 0 → F t i j = 0

private abbrev NormalizedMap (F : Simplex → Mat) :=
  ∀ t i j, t.val ∈ Fixed i j → F t i j = 1

private theorem blockFactor {F : Simplex → Mat} (hs : SupportedMap F) (r p : P)
    (t : Square r p) :
    (firstBlock F r p t).det * (secondBlock F r p t).det =
      ((Equiv.Perm.sign p : ℤ) : ℂ) * (F ⟨t.val, t.2.1⟩).det := by
  have hblocks : faceMat F r p t =
      Matrix.fromBlocks (firstBlock F r p t) 0 0 (secondBlock F r p t) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change F _ (blockRows r (.inl i)) (p (blockRows r (.inr j))) = 0
        apply hs
        apply birkhoffZero t.2
        rintro _ ⟨u, rfl⟩
        rw [cornerApply]
        intro h
        have he := (blockRows r).injective (p.injective h)
        change Sum.inl (flip u.1 i) = Sum.inr j at he
        cases he
    | inr i =>
      cases j with
      | inl j =>
        change F _ (blockRows r (.inr i)) (p (blockRows r (.inl j))) = 0
        apply hs
        apply birkhoffZero t.2
        rintro _ ⟨u, rfl⟩
        rw [cornerApply]
        intro h
        have he := (blockRows r).injective (p.injective h)
        change Sum.inr (flip u.2 i) = Sum.inl j at he
        cases he
      | inr j => rfl
  have hn : (faceMat F r p t).det =
      ((F ⟨t.val, t.2.1⟩).submatrix id p).det :=
    Matrix.det_submatrix_equiv_self (blockRows r) ((F ⟨t.val, t.2.1⟩).submatrix id p)
  calc
    _ = (Matrix.fromBlocks (firstBlock F r p t) 0 0 (secondBlock F r p t)).det :=
      (Matrix.det_fromBlocks_zero₂₁ _ _ _).symm
    _ = (faceMat F r p t).det := congrArg Matrix.det hblocks.symm
    _ = _ := hn.trans (Matrix.det_permute' p _)

private theorem normalizedVertex {F : Simplex → Mat}
    (hs : SupportedMap F) (hf : NormalizedMap F) (p : P) :
    F (vertex p) = p.permMatrix ℂ := by
  ext i j
  rw [permEntry]
  split_ifs with h
  · exact hf _ _ _ (vertexIn h)
  · apply hs
    exact birkhoffZero (vertexIn (s := {p}) rfl) i j (by simpa using h)

private theorem fixedEntry {F : Simplex → Mat}
    (hs : SupportedMap F) (hf : NormalizedMap F)
    {s : Set P} (t : supported s) (i j : Fin 4) (k : Fin 4)
    (h : ∀ q ∈ s, q i = k) :
    F ⟨t.val, t.2.1⟩ i j = if k = j then 1 else 0 := by
  split_ifs with he
  · subst j
    exact hf _ _ _ ⟨t.2.1, fun q hq => t.2.2 q (fun hqs => hq (h q hqs))⟩
  · exact hs _ _ _ (birkhoffZero t.2 i j fun q hq => (h q hq).trans_ne he)

private theorem firstBlockEdge {F : Simplex → Mat}
    (hs : SupportedMap F) (hf : NormalizedMap F) (r p : P) (b : Bool)
    (t : Edge r p (fun c => (b, c))) :
    firstBlock F r p (edgeToSquare t) = (flip b).permMatrix ℂ := by
  ext i j
  rw [permEntry]
  change F ⟨t.val, t.2.1⟩ (blockRows r (.inl i)) (p (blockRows r (.inl j))) = _
  have he (q : P) (hq : q ∈ range (corner r p ∘ fun c => (b, c))) :
      q (blockRows r (.inl i)) = p (blockRows r (.inl (flip b i))) := by
    obtain ⟨c, rfl⟩ := hq
    exact cornerApply r p (b, c) (.inl i)
  simpa only [p.apply_eq_iff_eq, (blockRows r).apply_eq_iff_eq, Sum.inl.injEq] using
    fixedEntry hs hf t _ (p (blockRows r (.inl j))) _ he

private theorem secondBlockEdge {F : Simplex → Mat}
    (hs : SupportedMap F) (hf : NormalizedMap F) (r p : P) (b : Bool)
    (t : Edge r p (fun c => (c, b))) :
    secondBlock F r p (edgeToSquare t) = (flip b).permMatrix ℂ := by
  ext i j
  rw [permEntry]
  change F ⟨t.val, t.2.1⟩ (blockRows r (.inr i)) (p (blockRows r (.inr j))) = _
  have he (q : P) (hq : q ∈ range (corner r p ∘ fun c => (c, b))) :
      q (blockRows r (.inr i)) = p (blockRows r (.inr (flip b i))) := by
    obtain ⟨c, rfl⟩ := hq
    exact cornerApply r p (c, b) (.inr i)
  simpa only [p.apply_eq_iff_eq, (blockRows r).apply_eq_iff_eq, Sum.inr.injEq] using
    fixedEntry hs hf t _ (p (blockRows r (.inr j))) _ he

private theorem squareIdentity {F : Simplex → Mat} (hc : Continuous F)
    (hs : SupportedMap F) (hf : NormalizedMap F)
    {L : Simplex → ℂ} (hL : Continuous L) (hexp : ∀ t, Complex.exp (L t) = (F t).det)
    (r p : P) :
    L (vertex (corner r p (false, false))) + L (vertex (corner r p (true, true))) =
      L (vertex (corner r p (true, false))) + L (vertex (corner r p (false, true))) := by
  let expA (t : Square r p) := (firstBlock F r p t).det
  let expB (t : Square r p) := (secondBlock F r p t).det
  let G (t : Square r p) := L ⟨t.val, t.2.1⟩
  have hca : Continuous expA :=
    (continuous_matrix fun i j => (faceMatContinuous hc r p).matrix_elem (.inl i) (.inl j)).matrix_det
  have hcb : Continuous expB :=
    (continuous_matrix fun i j => (faceMatContinuous hc r p).matrix_elem (.inr i) (.inr j)).matrix_det
  have hcG : Continuous G := hL.comp (continuous_subtype_val.subtype_mk _)
  have hfac (t : Square r p) :
      expA t * expB t = ((Equiv.Perm.sign p : ℤ) : ℂ) * Complex.exp (G t) := by
    exact (blockFactor hs r p t).trans (by rw [← hexp])
  have hsign : ((Equiv.Perm.sign p : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast (Equiv.Perm.sign p).ne_zero
  have hn (t : Square r p) : expA t * expB t ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero hsign (Complex.exp_ne_zero _)
  have hconv : Convex ℝ (Square r p) := supportedConvex _
  have hne : (Square r p).Nonempty := ⟨_, (squareVertex r p (false, false)).2⟩
  obtain ⟨a, ha, hea⟩ := existsLog hconv hne hca fun t => left_ne_zero_of_mul (hn t)
  obtain ⟨b, hb, heb⟩ := existsLog hconv hne hcb fun t => right_ne_zero_of_mul (hn t)
  let d (t : Square r p) := a t + b t - G t
  have hdexp (t : Square r p) : Complex.exp (d t) = ((Equiv.Perm.sign p : ℤ) : ℂ) := by
    simp only [d, Complex.exp_sub, Complex.exp_add, hea, heb, hfac]
    exact mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)
  let := hconv.contractibleSpace hne
  have hd (x y : Square r p) : d x = d y :=
    constantLog ((ha.add hb).sub hcG) (fun x y => (hdexp x).trans (hdexp y).symm) x y
  let v := squareVertex r p
  have haeq (i : Bool) : a (v (i, false)) = a (v (i, true)) :=
    edgeConstant (c := fun j => (i, j)) ha fun t => by
      rw [hea]
      exact congrArg Matrix.det (firstBlockEdge hs hf r p i t)
  have hbeq (j : Bool) : b (v (false, j)) = b (v (true, j)) :=
    edgeConstant (c := fun i => (i, j)) hb fun t => by
      rw [heb]
      exact congrArg Matrix.det (secondBlockEdge hs hf r p j t)
  have h₀ : a (v (false, false)) + b (v (false, false)) - G (v (false, false)) =
      a (v (true, false)) + b (v (true, false)) - G (v (true, false)) :=
    hd (v (false, false)) (v (true, false))
  have h₁ : a (v (true, true)) + b (v (true, true)) - G (v (true, true)) =
      a (v (false, true)) + b (v (false, true)) - G (v (false, true)) :=
    hd (v (true, true)) (v (false, true))
  rw [hbeq false, haeq false, haeq true] at h₀
  rw [← hbeq true] at h₁
  change G (v (false, false)) + G (v (true, true)) =
    G (v (true, false)) + G (v (false, true))
  linear_combination -h₀ - h₁

private def p0123 : P := 1
private def p0132 : P := Equiv.swap 2 3
private def p0213 : P := Equiv.swap 1 2
private def p0231 : P := Equiv.swap 1 2 * Equiv.swap 2 3
private def p0312 : P := Equiv.swap 1 2 * Equiv.swap 1 3
private def p0321 : P := Equiv.swap 1 3
private def p1023 : P := Equiv.swap 0 1
private def p1032 : P := Equiv.swap 0 1 * Equiv.swap 2 3
private def p1203 : P := Equiv.swap 0 1 * Equiv.swap 1 2
private def p1302 : P := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 1 3
private def p2013 : P := Equiv.swap 0 1 * Equiv.swap 0 2
private def p2031 : P := Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 2 3
private def p2103 : P := Equiv.swap 0 2
private def p2301 : P := Equiv.swap 0 2 * Equiv.swap 1 3
private def p3012 : P := Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 3
private def p3021 : P := Equiv.swap 0 1 * Equiv.swap 0 3
private def p3102 : P := Equiv.swap 0 2 * Equiv.swap 0 3
private def p3201 : P := Equiv.swap 0 1 * Equiv.swap 0 3 * Equiv.swap 1 2

private theorem squareAt (L : P → ℂ)
    (h : ∀ r p, L (corner r p (false, false)) + L (corner r p (true, true)) =
      L (corner r p (true, false)) + L (corner r p (false, true)))
    (r p a b c d : P)
    (ha : corner r p (false, false) = a) (hb : corner r p (true, true) = b)
    (hc : corner r p (true, false) = c) (hd : corner r p (false, true) = d) :
    L a + L b = L c + L d := by
  simpa only [ha, hb, hc, hd] using h r p

-- Each of these nine faces contains two even and two odd permutations.
-- Each permutation that occurs is counted twice, and nine of them are odd.
private theorem parityObstruction (L : P → ℂ)
    (he : ∀ p, Complex.exp (L p) = ((Equiv.Perm.sign p : ℤ) : ℂ))
    (h : ∀ r p, L (corner r p (false, false)) + L (corner r p (true, true)) =
      L (corner r p (true, false)) + L (corner r p (false, true))) : False := by
  have q1 := squareAt L h 1 p0123 p0123 p1032 p1023 p0132
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  have q2 := squareAt L h 1 p0213 p0213 p2031 p2013 p0231
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  have q3 := squareAt L h 1 p0312 p0312 p3021 p3012 p0321
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  have q4 := squareAt L h (Equiv.swap 1 2) p0123 p0123 p2301 p2103 p0321
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  have q5 := squareAt L h (Equiv.swap 1 2) p0132 p0132 p3201 p3102 p0231
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  have q6 := squareAt L h (Equiv.swap 1 2) p0213 p0213 p1302 p1203 p0312
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  have q7 := squareAt L h (Equiv.swap 1 3) p1023 p1023 p3201 p3021 p1203
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  have q8 := squareAt L h (Equiv.swap 1 3) p1032 p1032 p2301 p2031 p1302
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  have q9 := squareAt L h (Equiv.swap 1 3) p2013 p2013 p3102 p3012 p2103
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  have hz :
      L p0123 + L p0231 + L p0312 + L p1032 + L p1203 +
        L p2013 + L p2301 + L p3021 + L p3102 =
      L p0132 + L p0213 + L p0321 + L p1023 + L p1302 +
        L p2031 + L p2103 + L p3012 + L p3201 := by
    linear_combination (1 / 2 : ℂ) * (q1 - q2 + q3 + q4 - q5 - q6 - q7 + q8 + q9)
  have hexp := congrArg Complex.exp hz
  simp only [Complex.exp_add, he] at hexp
  norm_num [Equiv.Perm.sign_swap', p0123, p0132, p0213, p0231, p0312, p0321,
    p1023, p1032, p1203, p1302, p2013, p2031, p2103, p2301, p3012, p3021, p3102, p3201,
    show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
    show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 2 by decide,
    show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide] at hexp

private theorem noMap (f : Simplex → Mat) (hc : Continuous f)
    (hd : ∀ t, (f t).det ≠ 0) (hs : SupportedMap f) : False := by
  obtain ⟨F, hF, hdet, hsupport, hnorm⟩ := normalize hc hd hs
  have hne : (stdSimplex ℝ P).Nonempty := ⟨_, (vertex 1).2⟩
  obtain ⟨L, hL, he⟩ := existsLog (convex_stdSimplex ℝ P) hne hF.matrix_det hdet
  refine parityObstruction (fun p => L (vertex p)) (fun p => ?_) (fun r p => ?_)
  · rw [he, normalizedVertex hsupport hnorm, Matrix.det_permutation]
  · exact squareIdentity hF hsupport hnorm hL he r p

end OMA.Mo215061

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215061.main) := by
  intro h
  obtain ⟨f, hc, hf⟩ := h 4
  exact OMA.Mo215061.noMap (fun t => f t.val)
    (continuousOn_iff_continuous_domRestrict.mp hc) (fun t => (hf t.val t.2).1)
    (fun t i j => not_imp_not.mp ((hf t.val t.2).2 i j))
