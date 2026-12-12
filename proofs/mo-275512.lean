import OMAStatements.S_mo_275512

namespace OMA.S_mo_275512

open Function
open scoped BigOperators

private abbrev bit (b : Bool) : ℕ := if b then 1 else 0

private def total (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i : Fin n, LinearMap.proj i

private theorem total_apply (n : ℕ) (x : Fin n → ℂ) :
    total n x = ∑ i : Fin n, x i := by simp [total]

private theorem total_const (b : Bool) (z : ℂ) :
    total (bit b) (fun _ ↦ z) = if b then z else 0 := by
  rw [total_apply]
  cases b <;> simp [bit]

private theorem const_total (b : Bool) (x : Fin (bit b) → ℂ) :
    (fun _ : Fin (bit b) ↦ total (bit b) x) = x := by
  funext j
  cases b
  · exact j.elim0
  · change total 1 x = x j
    rw [total_apply, Fin.sum_univ_one]
    congr 1
    exact Subsingleton.elim (0 : Fin 1) j

private theorem total_inactive {b : Bool} (h : b = false) (x : Fin (bit b) → ℂ) :
    total (bit b) x = 0 := by
  rw [total_apply]
  subst b
  simp [bit]

private def thinArrow (n m : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
  (total n).smulRight (fun _ ↦ 1)

private theorem thinArrow_apply (n m : ℕ) (x : Fin n → ℂ) :
    thinArrow n m x = fun _ ↦ total n x := by
  funext i
  simp [thinArrow]

private theorem thinArrow_one : thinArrow 1 1 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rw [thinArrow_apply]
  exact const_total true x

private abbrev thin (fork : Bool) (m : Fin 3 → Bool) : Rep fork where
  dim i := bit (m i)
  arrow _ := thinArrow _ _

private abbrev masks : Fin 6 → Fin 3 → Bool :=
  ![![true, false, false], ![true, true, false], ![true, true, true],
    ![false, true, false], ![false, true, true], ![false, false, true]]

private def triple {D : Fin 3 → Type*} (a : D 0) (b : D 1) (c : D 2) : ∀ i, D i :=
  Fin.cases (motive := D) a
    (Fin.cases (motive := fun i ↦ D i.succ) b
      (Fin.cases (motive := fun i ↦ D i.succ.succ) c (fun i ↦ i.elim0)))

@[simp] private theorem triple_zero {D : Fin 3 → Type*} (a : D 0) (b : D 1) (c : D 2) :
    triple a b c 0 = a := rfl

@[simp] private theorem triple_one {D : Fin 3 → Type*} (a : D 0) (b : D 1) (c : D 2) :
    triple a b c 1 = b := rfl

@[simp] private theorem triple_two {D : Fin 3 → Type*} (a : D 0) (b : D 1) (c : D 2) :
    triple a b c 2 = c := rfl

private theorem exists_functional {n : ℕ} {v : Fin n → ℂ} (hv : v ≠ 0) :
    ∃ f : (Fin n → ℂ) →ₗ[ℂ] ℂ, f v = 1 := by
  have hi : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hi
  exact ⟨(v i)⁻¹ • LinearMap.proj i, by simp [hi]⟩

private theorem unit_vector_ne_zero {n : ℕ} (hn : 0 < n) :
    (fun _ : Fin n ↦ (1 : ℂ)) ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun h ⟨0, hn⟩)

private theorem exists_vector_of_ne_zero {n m : ℕ}
    {f : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)} (h : f ≠ 0) : ∃ x, f x ≠ 0 := by
  by_contra! hn
  exact h (LinearMap.ext hn)

private theorem iso_dims {b : Bool} {X Y : Rep b} (h : IsIso X Y) :
    X.dim = Y.dim := by
  obtain ⟨f, _⟩ := h
  funext i
  simpa using LinearEquiv.finrank_eq (f i)

private theorem iso_symm {b : Bool} {X Y : Rep b} (h : IsIso X Y) : IsIso Y X := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i ↦ (f i).symm, ?_⟩
  intro e v
  apply (f (finish b e)).injective
  simpa using (hf e ((f (start b e)).symm v)).symm

private theorem iso_trans {b : Bool} {X Y Z : Rep b} (h : IsIso X Y) (h' : IsIso Y Z) :
    IsIso X Z := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  refine ⟨fun i ↦ (f i).trans (g i), ?_⟩
  intro e v
  simpa only [LinearEquiv.trans_apply, hf, hg]

private theorem iso_of_split {X : Rep false} (hX : IsIndecomposable X)
    (m : Fin 3 → Bool) (v : ∀ i, VertexSpace X.dim i)
    (l : ∀ i, VertexSpace X.dim i →ₗ[ℂ] ℂ)
    (hactive : ∃ i, m i = true)
    (hnorm : ∀ i, l i (v i) = if m i then 1 else 0)
    (hzero : ∀ i, m i = false → v i = 0 ∧ l i = 0)
    (hforward : ∀ e, X.arrow e (v (start false e)) =
      if m (start false e) then v (finish false e) else 0)
    (hback : ∀ e x, l (finish false e) (X.arrow e x) =
      if m (finish false e) then l (start false e) x else 0) :
    IsIso (thin false m) X := by
  let proj : VertexHom X X := fun i ↦ (l i).smulRight (v i)
  have hcomm : difference X X proj = 0 := by
    funext e
    apply LinearMap.ext
    intro x
    change X.arrow e (l (start false e) x • v (start false e)) -
      l (finish false e) (X.arrow e x) • v (finish false e) = 0
    rw [map_smul, hforward, hback]
    have hv0 (i) (h : m i = false) := (hzero i h).1
    have hl0 (i) (h : m i = false) := (hzero i h).2
    cases h₁ : m (start false e) <;> cases h₂ : m (finish false e) <;>
      simp [h₁, h₂, hv0, hl0]
  have hidem : ∀ i, (proj i).comp (proj i) = proj i := by
    intro i
    apply LinearMap.ext
    intro x
    change l i (l i x • v i) • v i = l i x • v i
    cases h : m i
    · rw [(hzero i h).1]
      simp
    · simp [hnorm, h]
  have hproj : ∀ i, proj i = LinearMap.id := by
    rcases hX.2 proj hcomm hidem with hz | hid
    · obtain ⟨i, hi⟩ := hactive
      have hvi : v i ≠ 0 := by
        intro h
        have := hnorm i
        simp [h, hi] at this
      have hv := DFunLike.congr_fun (hz i) (v i)
      change l i (v i) • v i = 0 at hv
      exact False.elim (hvi (by simpa [hnorm, hi] using hv))
    · exact hid
  have hrec (i : Fin 3) (x : VertexSpace X.dim i) : l i x • v i = x :=
    DFunLike.congr_fun (hproj i) x
  let lin (i : Fin 3) : VertexSpace (thin false m).dim i →ₗ[ℂ] VertexSpace X.dim i :=
    (total (bit (m i))).smulRight (v i)
  have hright (i : Fin 3) (x : VertexSpace X.dim i) :
      lin i (fun _ ↦ l i x) = x := by
    change total (bit (m i)) (fun _ ↦ l i x) • v i = x
    rw [total_const]
    cases h : m i
    · simpa [h, (hzero i h).1] using hrec i x
    · simpa [h] using hrec i x
  have hleft (i : Fin 3) (x : VertexSpace (thin false m).dim i) :
      (fun _ : Fin (bit (m i)) ↦ l i (lin i x)) = x := by
    change (fun _ : Fin (bit (m i)) ↦ l i (total (bit (m i)) x • v i)) = x
    apply (Eq.trans ?_ (const_total (m i) x))
    funext j
    have h : m i = true := by
      by_contra hn
      have hz : m i = false := Bool.eq_false_of_not_eq_true hn
      have hj := j.isLt
      simp [bit, hz] at hj
    simp [hnorm, h]
  have hl i : Function.LeftInverse (fun y (_ : Fin (bit (m i))) ↦ l i y) (lin i) :=
    hleft i
  have hr i : Function.RightInverse (fun y (_ : Fin (bit (m i))) ↦ l i y) (lin i) :=
    hright i
  refine ⟨fun i ↦ LinearEquiv.ofBijective (lin i) ⟨(hl i).injective, (hr i).surjective⟩, ?_⟩
  intro e x
  change (Fin (bit (m (start false e))) → ℂ) at x
  change X.arrow e (total (bit (m (start false e))) x • v (start false e)) =
    total (bit (m (finish false e)))
      (thinArrow (bit (m (start false e))) (bit (m (finish false e))) x) • v (finish false e)
  rw [map_smul, hforward, thinArrow_apply, total_const]
  by_cases ht : m (finish false e) = true
  · by_cases hs : m (start false e) = true
    · simp [hs, ht]
    · have hs' := Bool.eq_false_of_not_eq_true hs
      simp [hs, ht, total_inactive hs' x]
  · have ht' := Bool.eq_false_of_not_eq_true ht
    simp [ht, (hzero _ ht').1]

private theorem chain_classify (X : Rep false) (hX : IsIndecomposable X) :
    ∃ i : Fin 6, IsIso (thin false (masks i)) X := by
  let a : VertexSpace X.dim 0 →ₗ[ℂ] VertexSpace X.dim 1 := X.arrow 0
  let b : VertexSpace X.dim 1 →ₗ[ℂ] VertexSpace X.dim 2 := X.arrow 1
  by_cases hab : b.comp a = 0
  · by_cases ha : a = 0
    · by_cases h0 : 0 < X.dim 0
      · let v : VertexSpace X.dim 0 := fun _ ↦ 1
        obtain ⟨l, hl⟩ := exists_functional (unit_vector_ne_zero h0)
        refine ⟨0, iso_of_split hX (masks 0)
          (triple v 0 0) (triple l 0 0) ⟨0, rfl⟩ ?_ ?_ ?_ ?_⟩
        · intro i
          fin_cases i <;> simp [masks, v, hl]
        · intro i
          fin_cases i <;> simp [masks]
        · intro e
          fin_cases e
          · change a v = 0
            rw [ha, LinearMap.zero_apply]
          · change b 0 = 0
            exact map_zero b
        · intro e x
          fin_cases e
          · change VertexSpace X.dim 0 at x
            simp [start, finish, masks] <;> rfl
          · change VertexSpace X.dim 1 at x
            simp [start, finish, masks] <;> rfl
      · have h0' : X.dim 0 = 0 := Nat.eq_zero_of_not_pos h0
        by_cases hb : b = 0
        · by_cases h1 : 0 < X.dim 1
          · let v : VertexSpace X.dim 1 := fun _ ↦ 1
            obtain ⟨l, hl⟩ := exists_functional (unit_vector_ne_zero h1)
            refine ⟨3, iso_of_split hX (masks 3)
              (triple 0 v 0) (triple 0 l 0) ⟨1, rfl⟩ ?_ ?_ ?_ ?_⟩
            · intro i
              fin_cases i <;> simp [masks, v, hl]
            · intro i
              fin_cases i <;> simp [masks]
            · intro e
              fin_cases e
              · exact map_zero a
              · change b v = 0
                rw [hb, LinearMap.zero_apply]
            · intro e x
              fin_cases e
              · change VertexSpace X.dim 0 at x
                change l (a x) = 0
                simp [ha]
              · simp [start, finish, masks] <;> rfl
          · have h1' : X.dim 1 = 0 := Nat.eq_zero_of_not_pos h1
            obtain ⟨i, hi⟩ := hX.1
            have h2 : 0 < X.dim 2 := by
              fin_cases i <;> simp_all
            let v : VertexSpace X.dim 2 := fun _ ↦ 1
            obtain ⟨l, hl⟩ := exists_functional (unit_vector_ne_zero h2)
            refine ⟨5, iso_of_split hX (masks 5)
              (triple 0 0 v) (triple 0 0 l) ⟨2, rfl⟩ ?_ ?_ ?_ ?_⟩
            · intro i
              fin_cases i <;> simp [masks, v, hl]
            · intro i
              fin_cases i <;> simp [masks]
            · intro e
              fin_cases e
              · exact map_zero a
              · exact map_zero b
            · intro e x
              fin_cases e
              · simp [start, finish, masks] <;> rfl
              · change VertexSpace X.dim 1 at x
                change l (b x) = 0
                simp [hb]
        · obtain ⟨v, hv⟩ := exists_vector_of_ne_zero hb
          obtain ⟨l, hl⟩ := exists_functional hv
          refine ⟨4, iso_of_split hX (masks 4)
            (triple 0 v (b v)) (triple 0 (l.comp b) l) ⟨1, rfl⟩ ?_ ?_ ?_ ?_⟩
          · intro i
            fin_cases i <;> simp [masks, hl]
          · intro i
            fin_cases i <;> simp [masks]
          · intro e
            fin_cases e
            · exact map_zero a
            · rfl
          · intro e x
            fin_cases e
            · change VertexSpace X.dim 0 at x
              change l (b (a x)) = 0
              simp [ha]
            · simp [start, finish, masks, b] <;> rfl
    · obtain ⟨v, hv⟩ := exists_vector_of_ne_zero ha
      obtain ⟨l, hl⟩ := exists_functional hv
      refine ⟨1, iso_of_split hX (masks 1)
        (triple v (a v) 0) (triple (l.comp a) l 0) ⟨0, rfl⟩ ?_ ?_ ?_ ?_⟩
      · intro i
        fin_cases i <;> simp [masks, hl]
      · intro i
        fin_cases i <;> simp [masks]
      · intro e
        fin_cases e
        · rfl
        · exact DFunLike.congr_fun hab v
      · intro e x
        fin_cases e
        · change VertexSpace X.dim 0 at x
          simp [start, finish, masks, a, LinearMap.comp_apply] <;> rfl
        · change VertexSpace X.dim 1 at x
          simp [start, finish, masks, b] <;> rfl
  · obtain ⟨v, hv⟩ := exists_vector_of_ne_zero hab
    obtain ⟨l, hl⟩ := exists_functional hv
    refine ⟨2, iso_of_split hX (masks 2)
      (triple v (a v) (b (a v))) (triple (l.comp (b.comp a)) (l.comp b) l)
      ⟨0, rfl⟩ ?_ ?_ ?_ ?_⟩
    · have hla : l (b (a v)) = 1 := hl
      intro i
      fin_cases i <;> simp [masks, hla]
    · intro i
      fin_cases i <;> simp [masks]
    · intro e
      fin_cases e <;> simp [start, finish, masks, a, b] <;> rfl
    · intro e x
      fin_cases e
      · change VertexSpace X.dim 0 at x
        simp [start, finish, masks, a, b, LinearMap.comp_apply] <;> rfl
      · change VertexSpace X.dim 1 at x
        simp [start, finish, masks, b, LinearMap.comp_apply] <;> rfl

private def differenceLinear {b : Bool} (X Y : Rep b) :
    VertexHom X Y →ₗ[ℂ] ArrowHom X Y where
  toFun := difference X Y
  map_add' f g := by
    funext e
    apply LinearMap.ext
    intro v
    change Y.arrow e (f _ v + g _ v) - (f _ (X.arrow e v) + g _ (X.arrow e v)) =
      (Y.arrow e (f _ v) - f _ (X.arrow e v)) +
      (Y.arrow e (g _ v) - g _ (X.arrow e v))
    rw [map_add]
    abel
  map_smul' a f := by
    funext e
    apply LinearMap.ext
    intro v
    change Y.arrow e (a • f _ v) - a • f _ (X.arrow e v) =
      a • (Y.arrow e (f _ v) - f _ (X.arrow e v))
    rw [map_smul, smul_sub]

private def dimensionEuler (b : Bool) (d e : Fin 3 → ℕ) : ℤ :=
  (∑ a : Fin 2, (d (start b a) : ℤ) * e (finish b a)) -
    ∑ i : Fin 3, (d i : ℤ) * e i

private theorem rigid_nonpositive {b : Bool} {X Y : Rep b}
    (h : Surjective (difference X Y)) : dimensionEuler b X.dim Y.dim ≤ 0 := by
  have hle := LinearMap.finrank_le_finrank_of_surjective
    (f := differenceLinear X Y) h
  have hd (d : Fin 3 → ℕ) (i : Fin 3) : Module.finrank ℂ (VertexSpace d i) = d i := by
    simp [VertexSpace]
  simp only [VertexHom, ArrowHom, Module.finrank_pi_fintype, Module.finrank_linearMap, hd] at hle
  unfold dimensionEuler
  rw [sub_nonpos]
  exact_mod_cast hle

private abbrev totalDim (a : Fin 3 → Fin 6) (i : Fin 3) : ℕ :=
  ∑ j : Fin 3, bit (masks (a j) i)

private def chainDims : Fin 5 → Fin 3 → ℕ :=
  ![![3, 2, 1], ![2, 1, 2], ![2, 3, 1], ![1, 3, 2], ![1, 2, 3]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem classify_totals :
    ∀ a : Fin 3 → Fin 6, (∀ i j : Fin 3, a i = a j → i = j) →
      (∀ i j : Fin 3, dimensionEuler false
        (fun k ↦ bit (masks (a i) k)) (fun k ↦ bit (masks (a j) k)) ≤ 0) →
      ∃ idx : Fin 5, totalDim a = chainDims idx := by
  decide +kernel

private theorem no_chain_value :
    ∀ i j : Fin 5, dimensionEuler false (chainDims i) (chainDims j) ≠ 5 := by
  decide +kernel

private theorem chain_total (T : BasicTilting false) :
    ∃ idx : Fin 5, (fun i ↦ ∑ j : Fin 3, (T.part j).dim i) = chainDims idx := by
  classical
  choose a ha using fun i ↦ chain_classify (T.part i) (T.indecomposable i)
  have hd (i : Fin 3) : (T.part i).dim = fun k ↦ bit (masks (a i) k) :=
    (iso_dims (ha i)).symm
  have hinj (i j : Fin 3) (h : a i = a j) : i = j := by
    by_contra hij
    apply T.distinct i j hij
    exact iso_trans (iso_symm (ha i)) (h.symm ▸ ha j)
  obtain ⟨idx, hidx⟩ := classify_totals a hinj (fun i j ↦ by
    rw [← hd i, ← hd j]
    exact rigid_nonpositive (T.rigid i j))
  refine ⟨idx, ?_⟩
  funext i
  simp_rw [hd]
  exact congrFun hidx i

private theorem total_euler {b : Bool} (T U : BasicTilting b) :
    euler T U = dimensionEuler b (fun i ↦ ∑ j : Fin 3, (T.part j).dim i)
      (fun i ↦ ∑ j : Fin 3, (U.part j).dim i) := by
  simp [euler, dimensionEuler]

private theorem scaled_thin {b : Bool} (m : Fin 3 → Bool)
    (f : VertexHom (thin b m) (thin b m)) (i : Fin 3)
    (x : VertexSpace (thin b m).dim i) :
    f i x = total _ (f i (fun _ ↦ 1)) • x := by
  let one : VertexSpace (thin b m).dim i := fun _ ↦ 1
  have hsum (y : VertexSpace (thin b m).dim i) : total _ y • one = y := by
    funext j
    simpa [one] using congrFun (const_total (m i) y) j
  calc
    f i x = total _ x • f i one := by rw [← map_smul, hsum]
    _ = total _ x • (total _ (f i one) • one) := by rw [hsum]
    _ = total _ (f i one) • (total _ x • one) := smul_comm _ _ _
    _ = total _ (f i one) • x := by rw [hsum]

private theorem thin_fork_indecomposable (m : Fin 3 → Bool) (hne : ∃ i, m i = true)
    (hconnected : m 1 = true ∨ ∃ j, ∀ i, m i = true → i = j) :
    IsIndecomposable (thin true m) := by
  obtain ⟨q, hq⟩ := hne
  refine ⟨⟨q, by simp [bit, hq]⟩, ?_⟩
  intro f hcomm hidem
  let c (i : Fin 3) := total _ (f i (fun _ ↦ 1))
  have hsc (i : Fin 3) (x : VertexSpace (thin true m).dim i) : f i x = c i • x :=
    scaled_thin m f i x
  have link (e : Fin 2) (hs : m (start true e) = true)
      (ht : m (finish true e) = true) : c (start true e) = c (finish true e) := by
    let v : VertexSpace (thin true m).dim (start true e) := fun _ ↦ 1
    let w : VertexSpace (thin true m).dim (finish true e) := fun _ ↦ 1
    have harrow : (thin true m).arrow e v = w := by
      change thinArrow _ _ v = w
      rw [thinArrow_apply]
      have hv : total (bit (m (start true e))) v = 1 := by
        simpa [v, hs] using (total_const (m (start true e)) (1 : ℂ))
      simp [hv, w]
    have h := DFunLike.congr_fun (congrFun hcomm e) v
    change (thin true m).arrow e (f _ v) - f _ ((thin true m).arrow e v) = 0 at h
    rw [sub_eq_zero, hsc, hsc, map_smul, harrow] at h
    let j : Fin ((thin true m).dim (finish true e)) := ⟨0, by simp [bit, ht]⟩
    simpa [w] using congrFun h j
  have same : ∀ i, m i = true → c i = c q := by
    rcases hconnected with hc | ⟨i, hi⟩
    · have eq_center (i : Fin 3) (h : m i = true) : c i = c 1 := by
        fin_cases i
        · exact link 0 h hc
        · rfl
        · exact link 1 h hc
      exact fun i hi ↦ (eq_center i hi).trans (eq_center q hq).symm
    · intro j hj
      rw [hi j hj, hi q hq]
  let v : VertexSpace (thin true m).dim q := fun _ ↦ 1
  have h := DFunLike.congr_fun (hidem q) v
  change f q (f q v) = f q v at h
  simp only [hsc, smul_smul] at h
  let j : Fin ((thin true m).dim q) := ⟨0, by simp [bit, hq]⟩
  have hsq : c q * c q = c q := by simpa [v] using congrFun h j
  have hprod : c q * (c q - 1) = 0 := by rw [mul_sub, mul_one, hsq, sub_self]
  have hinactive (i : Fin 3) (hi : ¬ m i = true)
      (x : VertexSpace (thin true m).dim i) : x = 0 := by
    funext k
    have hk := k.isLt
    simp [bit, hi] at hk
  rcases mul_eq_zero.mp hprod with hz | ho
  · left
    intro i
    apply LinearMap.ext
    intro x
    by_cases hi : m i = true
    · simp [hsc, same i hi, hz]
    · simp [hinactive i hi x]
  · right
    have ho' : c q = 1 := sub_eq_zero.mp ho
    intro i
    apply LinearMap.ext
    intro x
    by_cases hi : m i = true
    · simp [hsc, same i hi, ho']
    · simp [hinactive i hi x]

private abbrev forkT : Fin 3 → Fin 6 := ![0, 2, 5]
private abbrev forkU : Fin 3 → Fin 6 := ![1, 3, 4]

private theorem fork_mask_indec (k : Fin 6) :
    IsIndecomposable (thin true (masks k)) :=
  thin_fork_indecomposable (masks k) ((by decide :
    ∀ j : Fin 6, ∃ i : Fin 3, masks j i = true) k)
    ((by decide : ∀ j : Fin 6, masks j 1 = true ∨
      ∃ q : Fin 3, ∀ i : Fin 3, masks j i = true → i = q) k)

private theorem fork_distinct {i j : Fin 6} (h : i ≠ j) :
    ¬ IsIso (thin true (masks i)) (thin true (masks j)) := by
  intro hiso
  exact h ((by decide : ∀ k l : Fin 6,
    (fun z : Fin 3 ↦ bit (masks k z)) = (fun z : Fin 3 ↦ bit (masks l z)) → k = l)
    i j (iso_dims hiso))

private theorem hom_zero_target {n m : ℕ} (hm : m = 0)
    (f g : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) : f = g := by
  apply LinearMap.ext
  intro x
  funext j
  exact False.elim (Nat.not_lt_zero _ (j.isLt.trans_eq hm))

private theorem hom_zero_source {n m : ℕ} (hn : n = 0)
    (f g : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) : f = g := by
  apply LinearMap.ext
  intro x
  have hx : x = 0 := by
    funext j
    exact False.elim (Nat.not_lt_zero _ (j.isLt.trans_eq hn))
  simp [hx]

private theorem rigid_full_target (X : Rep true) :
    Surjective (difference X (thin true (masks 2))) := by
  intro g
  let f : VertexHom X (thin true (masks 2)) := triple (g 0) 0 (g 1)
  have h0 : f 0 = g 0 := rfl
  have h1 : f 1 = 0 := rfl
  have h2 : f 2 = g 1 := rfl
  refine ⟨f, ?_⟩
  funext e
  fin_cases e
  · apply LinearMap.ext
    intro x
    change VertexSpace X.dim 0 at x
    change thinArrow 1 1 (f 0 x) -
      (show Fin 1 → ℂ from f 1 (X.arrow 0 x)) = g 0 x
    have hval : thinArrow 1 1 (f 0 x) = (show Fin 1 → ℂ from g 0 x) :=
      (DFunLike.congr_fun thinArrow_one (f 0 x)).trans (DFunLike.congr_fun h0 x)
    have hzero : f 1 (X.arrow 0 x) = 0 := DFunLike.congr_fun h1 (X.arrow 0 x)
    exact (congrArg₂ (fun a b : Fin 1 → ℂ ↦ a - b) hval hzero).trans (sub_zero _)
  · apply LinearMap.ext
    intro x
    change VertexSpace X.dim 2 at x
    change thinArrow 1 1 (f 2 x) -
      (show Fin 1 → ℂ from f 1 (X.arrow 1 x)) = g 1 x
    have hval : thinArrow 1 1 (f 2 x) = (show Fin 1 → ℂ from g 1 x) :=
      (DFunLike.congr_fun thinArrow_one (f 2 x)).trans (DFunLike.congr_fun h2 x)
    have hzero : f 1 (X.arrow 1 x) = 0 := DFunLike.congr_fun h1 (X.arrow 1 x)
    exact (congrArg₂ (fun a b : Fin 1 → ℂ ↦ a - b) hval hzero).trans (sub_zero _)

private theorem rigid_forkT (i j : Fin 3) :
    Surjective (difference (thin true (masks (forkT i))) (thin true (masks (forkT j)))) := by
  fin_cases j
  · intro g
    refine ⟨0, ?_⟩
    funext e
    have he : finish true e = 1 := by fin_cases e <;> rfl
    apply hom_zero_target
    exact congrArg (thin true (masks 0)).dim he
  · exact rigid_full_target _
  · intro g
    refine ⟨0, ?_⟩
    funext e
    have he : finish true e = 1 := by fin_cases e <;> rfl
    apply hom_zero_target
    exact congrArg (thin true (masks 5)).dim he

private theorem rigid_left_source (Y : Rep true) :
    Surjective (difference (thin true (masks 1)) Y) := by
  intro g
  let f : VertexHom (thin true (masks 1)) Y := triple 0 (-g 0) 0
  have h0 : f 0 = 0 := rfl
  have h1 : f 1 = -g 0 := rfl
  refine ⟨f, ?_⟩
  funext e
  fin_cases e
  · apply LinearMap.ext
    intro x
    change (Fin 1 → ℂ) at x
    change (show VertexSpace Y.dim 1 from Y.arrow 0 (f 0 x)) -
      f 1 (thinArrow 1 1 x) = g 0 x
    rw [thinArrow_one, LinearMap.id_apply, h0, h1]
    change (show VertexSpace Y.dim 1 from Y.arrow 0 0) -
      (-(show VertexSpace Y.dim 1 from g 0 x)) = g 0 x
    have hzero : (show VertexSpace Y.dim 1 from Y.arrow 0 0) = 0 := map_zero (Y.arrow 0)
    have h := congrArg (fun y : VertexSpace Y.dim 1 ↦ y - (-(show VertexSpace Y.dim 1
      from g 0 x))) hzero
    exact h.trans ((zero_sub _).trans (neg_neg _))
  · exact hom_zero_source rfl _ _

private theorem rigid_right_source (Y : Rep true) :
    Surjective (difference (thin true (masks 4)) Y) := by
  intro g
  let f : VertexHom (thin true (masks 4)) Y := triple 0 (-g 1) 0
  have h1 : f 1 = -g 1 := rfl
  have h2 : f 2 = 0 := rfl
  refine ⟨f, ?_⟩
  funext e
  fin_cases e
  · exact hom_zero_source rfl _ _
  · apply LinearMap.ext
    intro x
    change (Fin 1 → ℂ) at x
    change (show VertexSpace Y.dim 1 from Y.arrow 1 (f 2 x)) -
      f 1 (thinArrow 1 1 x) = g 1 x
    rw [thinArrow_one, LinearMap.id_apply, h2, h1]
    change (show VertexSpace Y.dim 1 from Y.arrow 1 0) -
      (-(show VertexSpace Y.dim 1 from g 1 x)) = g 1 x
    have hzero : (show VertexSpace Y.dim 1 from Y.arrow 1 0) = 0 := map_zero (Y.arrow 1)
    have h := congrArg (fun y : VertexSpace Y.dim 1 ↦ y - (-(show VertexSpace Y.dim 1
      from g 1 x))) hzero
    exact h.trans ((zero_sub _).trans (neg_neg _))

private theorem rigid_forkU (i j : Fin 3) :
    Surjective (difference (thin true (masks (forkU i))) (thin true (masks (forkU j)))) := by
  fin_cases i
  · exact rigid_left_source _
  · intro g
    refine ⟨0, ?_⟩
    funext e
    fin_cases e <;> exact hom_zero_source rfl _ _
  · exact rigid_right_source _

private def tiltingT : BasicTilting true where
  part i := thin true (masks (forkT i))
  indecomposable i := fork_mask_indec (forkT i)
  distinct i j h := fork_distinct (fun he ↦ h ((by decide :
    ∀ k l : Fin 3, forkT k = forkT l → k = l) i j he))
  rigid := rigid_forkT

private def tiltingU : BasicTilting true where
  part i := thin true (masks (forkU i))
  indecomposable i := fork_mask_indec (forkU i)
  distinct i j h := fork_distinct (fun he ↦ h ((by decide :
    ∀ k l : Fin 3, forkU k = forkU l → k = l) i j he))
  rigid := rigid_forkU

end OMA.S_mo_275512

open OMA.S_mo_275512

theorem OMA.solution : type_of% @OMA.S_mo_275512.main := by
  have hfork : ∃ T U : BasicTilting true, euler T U = 5 := by
    refine ⟨tiltingT, tiltingU, ?_⟩
    rw [total_euler]
    have ht : (fun i ↦ ∑ j : Fin 3, (tiltingT.part j).dim i) = ![2, 1, 2] := by
      funext i
      fin_cases i <;> decide +kernel
    have hu : (fun i ↦ ∑ j : Fin 3, (tiltingU.part j).dim i) = ![1, 3, 1] := by
      funext i
      fin_cases i <;> decide +kernel
    rw [ht, hu]
    decide +kernel
  have hchain : ∀ T U : BasicTilting false, euler T U ≠ 5 := by
    intro T U
    obtain ⟨i, hi⟩ := chain_total T
    obtain ⟨j, hj⟩ := chain_total U
    rw [total_euler, hi, hj]
    exact no_chain_value i j
  refine ⟨hfork, hchain, ?_⟩
  rintro ⟨φ, -, hpres⟩
  obtain ⟨T, U, hTU⟩ := hfork
  exact hchain (φ T) (φ U) ((hpres T U).trans hTU)
