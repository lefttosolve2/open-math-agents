import OMAStatements.S_arxiv_2304_02043

/-!
The non-coordinate rays come from the monomial ideal (buv, auv, c),
with coordinate order (s, a, c, b, u, v). Seven unit-volume simplicial
cones triangulate the cone of these rays and the coordinate facet.
Their complementary ray products give the quadratic adjoint
(s + a + b + u + v) * (s + c + u + v) + a * b.

The normalized Hessian has orthogonal positive directions (1,0,0,0,0,0)
and (2,-2,-2,-2,1,1). By Proposition 4.6 the same quadratic is the
homogenized numerator of one minus the Segre zeta function of this ideal.
-/

open BigOperators Matrix

private abbrev P6 := Fin 6 → ℝ

def ray : Fin 8 → P6 :=
  ![![1,0,0,1,1,1], ![1,1,0,0,1,1], ![1,0,1,0,0,0],
    ![0,1,0,0,0,0], ![0,0,1,0,0,0], ![0,0,0,1,0,0], ![0,0,0,0,1,0], ![0,0,0,0,0,1]]

def cell : Fin 7 → Fin 6 → Fin 8 :=
  ![![0,3,4,5,6,7], ![0,2,3,4,5,6], ![0,2,3,4,5,7], ![0,1,2,4,6,7],
    ![0,1,3,4,6,7], ![0,1,2,3,4,6], ![0,1,2,3,4,7]]

def remaining : Fin 7 → Fin 2 → Fin 8 :=
  ![![1,2], ![1,7], ![1,6], ![3,5], ![2,5], ![5,7], ![5,6]]

def coordinates (s a c b u v : ℝ) : Fin 7 → P6 :=
  ![![s, a, c, b-s, u-s, v-s],
    ![v, s-v, a, c+v-s, b-v, u-v],
    ![u, s-u, a, c+u-s, b-u, v-u],
    ![b, a, s-a-b, c+a+b-s, u-a-b, v-a-b],
    ![b, s-b, a+b-s, c, u-s, v-s],
    ![b, v-b, s-v, a+b-v, c+v-s, u-v],
    ![b, u-b, s-u, a+b-u, c+u-s, v-u]]

theorem coordinates_reconstruct (s a c b u v : ℝ) (k : Fin 7) (j : Fin 6) :
    (∑ i, coordinates s a c b u v k i * ray (cell k i) j) = (![s,a,c,b,u,v] : P6) j := by
  fin_cases k <;> fin_cases j <;> simp [coordinates, ray, cell, Fin.sum_univ_succ] <;> ring

theorem has_cell (s a c b u v : ℝ) (hs : 0 ≤ s) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : s ≤ c+u) (hv' : s ≤ c+v)
    (hab : s ≤ a+b+c) : ∃ k, ∀ i, 0 ≤ coordinates s a c b u v k i := by
  by_cases h₁ : s ≤ u ∧ s ≤ v
  · by_cases h₂ : s ≤ b
    · exact ⟨0, fun i => by fin_cases i <;> simp [coordinates] <;> linarith [h₁.1,h₁.2]⟩
    · by_cases h₃ : s ≤ a+b
      · exact ⟨4, fun i => by fin_cases i <;> simp [coordinates] <;> linarith [h₁.1,h₁.2]⟩
      · exact ⟨3, fun i => by fin_cases i <;> simp [coordinates] <;> linarith [h₁.1,h₁.2]⟩
  · by_cases h₂ : u ≤ v
    · have h₃ : u ≤ s := by by_contra h; exact h₁ ⟨by linarith, by linarith⟩
      by_cases h₄ : u ≤ b
      · exact ⟨2, fun i => by fin_cases i <;> simp [coordinates] <;> linarith⟩
      · by_cases h₅ : u ≤ a+b
        · exact ⟨6, fun i => by fin_cases i <;> simp [coordinates] <;> linarith⟩
        · exact ⟨3, fun i => by fin_cases i <;> simp [coordinates] <;> linarith⟩
    · have h₃ : v ≤ s := by by_contra h; exact h₁ ⟨by linarith, by linarith⟩
      by_cases h₄ : v ≤ b
      · exact ⟨1, fun i => by fin_cases i <;> simp [coordinates] <;> linarith⟩
      · by_cases h₅ : v ≤ a+b
        · exact ⟨5, fun i => by fin_cases i <;> simp [coordinates] <;> linarith⟩
        · exact ⟨3, fun i => by fin_cases i <;> simp [coordinates] <;> linarith⟩


open OMA.S_arxiv_2304_02043

private def parts (k : Fin 7) : Cell 6 2 :=
  ⟨cell k, remaining k, by fin_cases k <;> decide⟩

set_option maxHeartbeats 4000000 in
private theorem hvol (k : Fin 7) : volume ray (parts k) = 1 := by
  fin_cases k
  · have h : (fun i j => ray (cell 0 j) i : Matrix (Fin 6) (Fin 6) ℝ) =
        (!![1,0,0,0,0,0;
      0,1,0,0,0,0;
      0,0,1,0,0,0;
      1,0,0,1,0,0;
      1,0,0,0,1,0;
      1,0,0,0,0,1] : Matrix (Fin 6) (Fin 6) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    unfold volume
    change |Matrix.det (fun i j => ray (cell 0 j) i : Matrix (Fin 6) (Fin 6) ℝ)| = 1
    rw [h]
    eval_det
    norm_num
  · have h : (fun i j => ray (cell 1 j) i : Matrix (Fin 6) (Fin 6) ℝ) =
        (!![1,1,0,0,0,0;
      0,0,1,0,0,0;
      0,1,0,1,0,0;
      1,0,0,0,1,0;
      1,0,0,0,0,1;
      1,0,0,0,0,0] : Matrix (Fin 6) (Fin 6) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    unfold volume
    change |Matrix.det (fun i j => ray (cell 1 j) i : Matrix (Fin 6) (Fin 6) ℝ)| = 1
    rw [h]
    eval_det
    norm_num
  · have h : (fun i j => ray (cell 2 j) i : Matrix (Fin 6) (Fin 6) ℝ) =
        (!![1,1,0,0,0,0;
      0,0,1,0,0,0;
      0,1,0,1,0,0;
      1,0,0,0,1,0;
      1,0,0,0,0,0;
      1,0,0,0,0,1] : Matrix (Fin 6) (Fin 6) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    unfold volume
    change |Matrix.det (fun i j => ray (cell 2 j) i : Matrix (Fin 6) (Fin 6) ℝ)| = 1
    rw [h]
    eval_det
    norm_num
  · have h : (fun i j => ray (cell 3 j) i : Matrix (Fin 6) (Fin 6) ℝ) =
        (!![1,1,1,0,0,0;
      0,1,0,0,0,0;
      0,0,1,1,0,0;
      1,0,0,0,0,0;
      1,1,0,0,1,0;
      1,1,0,0,0,1] : Matrix (Fin 6) (Fin 6) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    unfold volume
    change |Matrix.det (fun i j => ray (cell 3 j) i : Matrix (Fin 6) (Fin 6) ℝ)| = 1
    rw [h]
    eval_det
    norm_num
  · have h : (fun i j => ray (cell 4 j) i : Matrix (Fin 6) (Fin 6) ℝ) =
        (!![1,1,0,0,0,0;
      0,1,1,0,0,0;
      0,0,0,1,0,0;
      1,0,0,0,0,0;
      1,1,0,0,1,0;
      1,1,0,0,0,1] : Matrix (Fin 6) (Fin 6) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    unfold volume
    change |Matrix.det (fun i j => ray (cell 4 j) i : Matrix (Fin 6) (Fin 6) ℝ)| = 1
    rw [h]
    eval_det
    norm_num
  · have h : (fun i j => ray (cell 5 j) i : Matrix (Fin 6) (Fin 6) ℝ) =
        (!![1,1,1,0,0,0;
      0,1,0,1,0,0;
      0,0,1,0,1,0;
      1,0,0,0,0,0;
      1,1,0,0,0,1;
      1,1,0,0,0,0] : Matrix (Fin 6) (Fin 6) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    unfold volume
    change |Matrix.det (fun i j => ray (cell 5 j) i : Matrix (Fin 6) (Fin 6) ℝ)| = 1
    rw [h]
    eval_det
    norm_num
  · have h : (fun i j => ray (cell 6 j) i : Matrix (Fin 6) (Fin 6) ℝ) =
        (!![1,1,1,0,0,0;
      0,1,0,1,0,0;
      0,0,1,0,1,0;
      1,0,0,0,0,0;
      1,1,0,0,0,0;
      1,1,0,0,0,1] : Matrix (Fin 6) (Fin 6) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    unfold volume
    change |Matrix.det (fun i j => ray (cell 6 j) i : Matrix (Fin 6) (Fin 6) ℝ)| = 1
    rw [h]
    eval_det
    norm_num

private theorem recover (w : P6) (k : Fin 7) (i : Fin 6) :
    let z := cellPoint ray (parts k) w
    coordinates (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) k i = w i := by
  let z := cellPoint ray (parts k) w
  have hd : Matrix.det (fun a b => ray (cell k b) a : Matrix (Fin 6) (Fin 6) ℝ) ≠ 0 := by
    intro h
    have hv := hvol k
    change |Matrix.det (fun a b => ray (cell k b) a : Matrix (Fin 6) (Fin 6) ℝ)| = 1 at hv
    rw [h, abs_zero] at hv
    norm_num at hv
  have he := Matrix.mulVec_injective_of_det_ne_zero hd (a₁ := coordinates (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) k) (a₂ := w) (by
    funext j
    dsimp only [Matrix.mulVec, dotProduct]
    simp_rw [mul_comm (ray _ _)]
    change (∑ b, coordinates (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) k b * ray (cell k b) j) = z j
    rw [coordinates_reconstruct]
    fin_cases j <;> rfl)
  exact congrFun he i

private theorem coordinateform (w : Fin 8 → ℝ) (j : Fin 6) :
    (∑ i, w i * ray i j) =
      (![w 0 + w 1 + w 2, w 1 + w 3, w 2 + w 4, w 0 + w 5,
        w 0 + w 1 + w 6, w 0 + w 1 + w 7] : P6) j := by
  fin_cases j <;> simp [ray, Fin.sum_univ_succ, add_assoc]

private theorem ray_nonneg (i : Fin 8) (j : Fin 6) : 0 ≤ ray i j := by
  fin_cases i <;> fin_cases j <;> norm_num [ray]

private theorem covers (z : P6) (hz : z ∈ Cone ray Set.univ) :
    ∃ k w, (∀ j, 0 ≤ w j) ∧ cellPoint ray (parts k) w = z := by
  obtain ⟨w, hw, _, he⟩ := hz
  have hcoord (j : Fin 6) := (he j).trans (coordinateform w j)
  have hn (j : Fin 6) : 0 ≤ z j := he j ▸ Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ray_nonneg i j)
  have ha : z 0 ≤ z 2 + z 4 := by
    rw [hcoord 0, hcoord 2, hcoord 4]
    dsimp
    linarith [hw 4, hw 6]
  have hb : z 0 ≤ z 2 + z 5 := by
    rw [hcoord 0, hcoord 2, hcoord 5]
    dsimp
    linarith [hw 4, hw 7]
  have hc : z 0 ≤ z 1 + z 3 + z 2 := by
    rw [hcoord 0, hcoord 1, hcoord 3, hcoord 2]
    dsimp
    linarith [hw 3, hw 4, hw 5]
  obtain ⟨k, hk⟩ := has_cell (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)
    (hn 0) (hn 1) (hn 2) (hn 3) (hn 4) (hn 5) ha hb hc
  refine ⟨k, coordinates (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) k, hk, ?_⟩
  funext j
  rw [cellPoint]
  change (∑ i, coordinates (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) k i * ray (cell k i) j) = z j
  rw [coordinates_reconstruct]
  fin_cases j <;> rfl

private theorem vec5 {α : Type*} {n : ℕ} (a : α) (v : Fin (n+5) → α) :
    Matrix.vecCons a v 5 = v 4 := rfl

private theorem vec6 {α : Type*} {n : ℕ} (a : α) (v : Fin (n+6) → α) :
    Matrix.vecCons a v 6 = v 5 := rfl

private theorem vec7 {α : Type*} {n : ℕ} (a : α) (v : Fin (n+7) → α) :
    Matrix.vecCons a v 7 = v 6 := rfl

private def allCoordinates (s a c b u v : ℝ) : Fin 8 → ℝ :=
  let t := min s (min u v)
  let α := min b t
  let β := min a (t - α)
  let γ := s - α - β
  ![α, β, γ, a-β, c-γ, b-α, u-α-β, v-α-β]

set_option maxHeartbeats 1000000 in
private theorem allCoordinates_cell (s a c b u v : ℝ) (k : Fin 7)
    (h : ∀ n, 0 ≤ coordinates s a c b u v k n) :
    (∀ n, allCoordinates s a c b u v (cell k n) = coordinates s a c b u v k n) ∧
    (∀ n, allCoordinates s a c b u v (remaining k n) = 0) := by
  fin_cases k
  all_goals simp [coordinates, Fin.forall_fin_succ] at h
  · have ht : min s (min u v) = s := min_eq_left (le_min (by linarith [h.2.2.2.2.1]) (by linarith [h.2.2.2.2.2]))
    have ha : min b s = s := min_eq_right (by linarith [h.2.2.2.1])
    have hb : min a 0 = 0 := min_eq_right h.2.1
    norm_num [allCoordinates, ht, ha, hb, Fin.forall_fin_succ, cell, remaining, coordinates, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vec5, vec6, vec7] <;> (try ring_nf; simp)
  · have ht : min s (min u v) = v := by rw [min_eq_right (a := u) (b := v) h.2.2.2.2.2, min_eq_right h.2.1]
    have ha : min b v = v := min_eq_right (by linarith [h.2.2.2.2.1])
    have hb : min a 0 = 0 := min_eq_right h.2.2.1
    norm_num [allCoordinates, ht, ha, hb, Fin.forall_fin_succ, cell, remaining, coordinates, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vec5, vec6, vec7] <;> (try ring_nf; simp)
    ring
  · have ht : min s (min u v) = u := by rw [min_eq_left (a := u) (b := v) h.2.2.2.2.2, min_eq_right h.2.1]
    have ha : min b u = u := min_eq_right (by linarith [h.2.2.2.2.1])
    have hb : min a 0 = 0 := min_eq_right h.2.2.1
    norm_num [allCoordinates, ht, ha, hb, Fin.forall_fin_succ, cell, remaining, coordinates, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vec5, vec6, vec7] <;> (try ring_nf; simp)
    ring
  · have ht : a+b ≤ min s (min u v) := le_min
      (by linarith [h.2.2.1]) (le_min (by linarith [h.2.2.2.2.1]) (by linarith [h.2.2.2.2.2]))
    have ha : min b (min s (min u v)) = b := min_eq_left (by linarith [h.2.1])
    have hb : min a (min s (min u v) - b) = a := min_eq_left (by linarith)
    norm_num [allCoordinates, ha, hb, Fin.forall_fin_succ, cell, remaining, coordinates, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vec5, vec6, vec7] <;> (try ring_nf; simp)
  · have ht : min s (min u v) = s := min_eq_left (le_min (by linarith [h.2.2.2.2.1]) (by linarith [h.2.2.2.2.2]))
    have ha : min b s = b := min_eq_left (by linarith [h.2.1])
    have hb : min a (s-b) = s-b := min_eq_right (by linarith [h.2.2.1])
    norm_num [allCoordinates, ht, ha, hb, Fin.forall_fin_succ, cell, remaining, coordinates, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vec5, vec6, vec7] <;> (try ring_nf; simp)
    ring
  · have ht : min s (min u v) = v := by rw [min_eq_right (a := u) (b := v) h.2.2.2.2.2, min_eq_right h.2.2.1]
    have ha : min b v = b := min_eq_left (by linarith [h.2.1])
    have hb : min a (v-b) = v-b := min_eq_right (by linarith [h.2.2.2.1])
    norm_num [allCoordinates, ht, ha, hb, Fin.forall_fin_succ, cell, remaining, coordinates, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vec5, vec6, vec7] <;> (try ring_nf; simp)
  · have ht : min s (min u v) = u := by rw [min_eq_left (a := u) (b := v) h.2.2.2.2.2, min_eq_right h.2.2.1]
    have ha : min b u = b := min_eq_left (by linarith [h.2.1])
    have hb : min a (u-b) = u-b := min_eq_right (by linarith [h.2.2.2.1])
    norm_num [allCoordinates, ht, ha, hb, Fin.forall_fin_succ, cell, remaining, coordinates, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vec5, vec6, vec7] <;> (try ring_nf; simp)

private theorem geometric (i j : Fin 7) (w w' : P6) (hw : ∀ a, 0 ≤ w a)
    (hw' : ∀ a, 0 ≤ w' a) (he : cellPoint ray (parts i) w = cellPoint ray (parts j) w')
    (l : Fin 6) (hl : cell i l ∉ Set.range (cell j)) : w l = 0 := by
  let z := cellPoint ray (parts i) w
  have hi (n : Fin 6) : 0 ≤ coordinates (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) i n := by
    rw [show coordinates (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) i n = w n from recover w i n]
    exact hw n
  have hj (n : Fin 6) : 0 ≤ coordinates (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) j n := by
    dsimp [z]
    rw [he, recover w' j n]
    exact hw' n
  obtain ⟨n | n, hn⟩ := (parts j).partition.2 (cell i l)
  · exact (hl ⟨n, hn⟩).elim
  · change remaining j n = cell i l at hn
    rw [← recover w i l, ← (allCoordinates_cell _ _ _ _ _ _ i hi).1 l, ← hn]
    exact (allCoordinates_cell _ _ _ _ _ _ j hj).2 n

private theorem extreme (i : Fin 8) : ray i ∉ Cone ray {j | j ≠ i} := by
  rintro ⟨w, wn, wz, h⟩
  have hz : w i = 0 := wz i (by simp)
  have m (j : Fin 6) := (h j).trans (coordinateform w j)
  have h0 := m 0
  have h1 := m 1
  have h2 := m 2
  have h3 := m 3
  have h4 := m 4
  have h5 := m 5
  fin_cases i <;> simp [ray] at h0 h1 h2 h3 h4 h5
  all_goals
    first
    | change w 0 = 0 at hz
    | change w 1 = 0 at hz
    | change w 2 = 0 at hz
    | change w 3 = 0 at hz
    | change w 4 = 0 at hz
    | change w 5 = 0 at hz
    | change w 6 = 0 at hz
    | change w 7 = 0 at hz
    linarith only [hz, h0, h1, h2, h3, h4, h5, wn 0, wn 1, wn 2, wn 3, wn 4, wn 5, wn 6, wn 7]

private theorem coordinate_rays (j : Fin 5) :
    ∃ i, ray i = fun ℓ : Fin 6 => if ℓ = j.succ then 1 else 0 := by
  fin_cases j
  · exact ⟨3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨4, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨5, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨6, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨7, by funext i; fin_cases i <;> rfl⟩

private def hessian : Fin 6 → P6 :=
  ![![1,1,1,1,2,2], ![1,0,1,1,1,1], ![1,1,0,1,1,1],
    ![1,1,1,0,1,1], ![2,1,1,1,1,2], ![2,1,1,1,2,1]]

private theorem linearCoefficient (f : Fin 1 → P6) (i : Fin 6) :
    productCoefficient 1 f (Finsupp.single i 1) = f 0 i := by
  unfold productCoefficient
  rw [Finset.sum_eq_single i]
  · simp [productCoefficient]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem productOfTwo (f : Fin 2 → P6) (i j : Fin 6) :
    productCoefficient 2 f (Finsupp.single i 1 + Finsupp.single j 1) =
      f 0 i * f 1 j + if i = j then 0 else f 0 j * f 1 i := by
  unfold productCoefficient
  have hs (k : Fin 6) :
      (if (Finsupp.single i 1 + Finsupp.single j 1 : Exponent 6) k = 0 then 0 else
        f 0 k * productCoefficient 1 (fun l => f l.succ)
          (Finsupp.single i 1 + Finsupp.single j 1 - Finsupp.single k 1)) =
      (if k = i then f 0 i * f 1 j else 0) +
        (if k = j ∧ i ≠ j then f 0 j * f 1 i else 0) := by
    by_cases hi : k = i
    · subst k
      by_cases h : i = j
      · subst j
        simp [Finsupp.single_apply, add_tsub_cancel_left, linearCoefficient]
      · simp [Finsupp.single_apply, h, Ne.symm h, add_tsub_cancel_left, linearCoefficient]
    · by_cases hj : k = j
      · subst k
        simp [Finsupp.single_apply, hi, Ne.symm hi, linearCoefficient]
      · simp [Finsupp.single_apply, Ne.symm hi, Ne.symm hj, hi, hj]
  simp_rw [hs, Finset.sum_add_distrib]
  by_cases hij : i = j <;> simp [hij, Finset.sum_ite_eq']

set_option maxHeartbeats 700000 in
private theorem coefficient (i j : Fin 6) :
    adjointCoefficient ray parts (Finsupp.single i 1 + Finsupp.single j 1) = hessian i j := by
  simp only [adjointCoefficient, hvol, one_mul, productOfTwo]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ, parts, remaining, ray,
    hessian, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, vec5, vec6, vec7]

private def x : P6 := ![1,0,0,0,0,0]
private def y : P6 := ![2,-2,-2,-2,1,1]

private theorem plane :
    normalizedHessianForm (adjointCoefficient ray parts) 0 x x = 1 ∧
    normalizedHessianForm (adjointCoefficient ray parts) 0 x y = 0 ∧
    normalizedHessianForm (adjointCoefficient ray parts) 0 y y = 2 := by
  norm_num [normalizedHessianForm, coefficient, Fin.sum_univ_succ, hessian, x, y]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2304_02043.main) := by
  intro h
  have ht : Triangulation ray parts :=
    ⟨fun k => by rw [hvol]; norm_num, covers, geometric⟩
  have hsign := (h 5 2 7 ray parts ray_nonneg coordinate_rays extreme ht).2.2 0
    (by simp) x y plane.2.1
  rw [plane.1, plane.2.2] at hsign
  norm_num at hsign
