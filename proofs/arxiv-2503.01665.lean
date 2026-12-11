import OMAStatements.S_arxiv_2503_01665

/-!
The 24-edge integer witness is due to @marcusbuffett, GitHub pull request 95935.
The rank obstruction uses four independent infinitesimal motions on planar fans,
then passes the resulting vanishing minors from generic placements to all placements.
-/

open Matrix
open scoped BigOperators Matrix

namespace TriangleRigidity

def cm3 (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 1, 1; 1, 0, a, b; 1, a, 0, c; 1, b, c, 0]

theorem cm3_det (a b c : ℝ) :
    (cm3 a b c).det = a^2+b^2+c^2-2*a*b-2*a*c-2*b*c := by
  rw [Matrix.det_succ_row_zero]
  simp [cm3, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

theorem cm3_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : E → ℝ} {p : E}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (hc : DifferentiableAt ℝ c p) (w : E) :
    fderiv ℝ (fun q => (cm3 (a q) (b q) (c q)).det) p w =
      2*((a p-b p-c p)*fderiv ℝ a p w+
        (b p-a p-c p)*fderiv ℝ b p w+(c p-a p-b p)*fderiv ℝ c p w) := by
  simp_rw [cm3_det]
  have ra := ha.hasFDerivAt
  have rb := hb.hasFDerivAt
  have rc := hc.hasFDerivAt
  have h2 : HasFDerivAt (𝕜 := ℝ) (fun _ : E => (2 : ℝ)) 0 p := hasFDerivAt_const _ _
  have hm1 := (h2.mul ra).mul rb
  have hm2 := (h2.mul ra).mul rc
  have hm3 := (h2.mul rb).mul rc
  have hd := (((((ra.pow 2).add (rb.pow 2)).add (rc.pow 2)).sub hm1).sub hm2).sub hm3
  change fderiv ℝ
    ((((fun x : E => a x ^ 2) + (fun x => b x ^ 2)) + (fun x => c x ^ 2)) -
      (fun _ => (2 : ℝ)) * a * b - (fun _ => (2 : ℝ)) * a * c - (fun _ => (2 : ℝ)) * b * c) p w = _
  rw [hd.fderiv]
  simp
  ring

abbrev Placement (n : ℕ) := Fin n → Fin 3 → ℝ

def squaredLength {n : ℕ} (p : Placement n) (i j : Fin n) : ℝ :=
  ∑ c, (p i c-p j c)^2

def edgeVelocity {n : ℕ} (p w : Placement n) (i j : Fin n) : ℝ :=
  ∑ c, (p i c-p j c)*(w i c-w j c)

def triVelocity {n : ℕ} (p w : Placement n) (i j k : Fin n) : ℝ :=
  let a := squaredLength p i j
  let b := squaredLength p i k
  let c := squaredLength p j k
  (a-b-c)*edgeVelocity p w i j +
    (b-a-c)*edgeVelocity p w i k + (c-a-b)*edgeVelocity p w j k

theorem from_edge_velocities {n : ℕ} {p w : Placement n} {i j k : Fin n}
    (h₁ : edgeVelocity p w i j = 0) (h₂ : edgeVelocity p w i k = 0)
    (h₃ : edgeVelocity p w j k = 0) : triVelocity p w i j k = 0 := by
  simp [triVelocity, h₁, h₂, h₃]

abbrev Direction := Fin 3 → ℝ

def axis (p : Placement 10) : Direction := p 1-p 0

def cross (a b : Direction) : Direction :=
  ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]

def slide (p : Placement 10) : Placement 10 :=
  fun i => if i.val < 5 then 0 else axis p

def spin (p : Placement 10) : Placement 10 :=
  fun i => if i.val < 5 then 0 else cross (axis p) (p i-p 0)

theorem slide_internal (p : Placement 10) (i j k : Fin 10)
    (h : (i.val < 5 ∧ j.val < 5 ∧ k.val < 5) ∨
      (5 ≤ i.val ∧ 5 ≤ j.val ∧ 5 ≤ k.val)) : triVelocity p (slide p) i j k = 0 := by
  apply from_edge_velocities
  all_goals
    rcases h with ⟨hi,hj,hk⟩ | ⟨hi,hj,hk⟩
    · simp [edgeVelocity, slide, hi,hj,hk]
    · simp [edgeVelocity, slide, Nat.not_lt_of_ge hi, Nat.not_lt_of_ge hj, Nat.not_lt_of_ge hk]

private theorem spin_internal_edge (p : Placement 10) (i j : Fin 10)
    (h : (i.val < 5 ∧ j.val < 5) ∨ (5 ≤ i.val ∧ 5 ≤ j.val)) :
    edgeVelocity p (spin p) i j = 0 := by
  rcases h with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · simp [edgeVelocity, spin,hi,hj]
  · simp [edgeVelocity, spin, Nat.not_lt_of_ge hi, Nat.not_lt_of_ge hj,
      axis,cross,Fin.sum_univ_succ]
    ring

theorem spin_internal (p : Placement 10) (i j k : Fin 10)
    (h : (i.val < 5 ∧ j.val < 5 ∧ k.val < 5) ∨
      (5 ≤ i.val ∧ 5 ≤ j.val ∧ 5 ≤ k.val)) : triVelocity p (spin p) i j k = 0 := by
  apply from_edge_velocities
  all_goals apply spin_internal_edge
  all_goals tauto

theorem slide_bridge (p : Placement 10) (j : Fin 10) (hj : 5 ≤ j.val) :
    triVelocity p (slide p) 0 1 j = 0 := by
  simp [triVelocity, squaredLength, edgeVelocity, slide, axis, Nat.not_lt_of_ge hj,
    Fin.sum_univ_succ]
  ring

theorem spin_bridge (p : Placement 10) (j : Fin 10) (hj : 5 ≤ j.val) :
    triVelocity p (spin p) 0 1 j = 0 := by
  simp [triVelocity, squaredLength, edgeVelocity, spin, axis, cross, Nat.not_lt_of_ge hj,
    Fin.sum_univ_succ]
  ring

theorem triVelocity_linear {n : ℕ} (p u v : Placement n) (a b : ℝ) (i j k : Fin n) :
    triVelocity p (a • u + b • v) i j k =
      a * triVelocity p u i j k + b * triVelocity p v i j k := by
  simp [triVelocity, edgeVelocity, Fin.sum_univ_succ]
  ring

theorem cross_add_left (a b u : Direction) : cross (a+b) u = cross a u+cross b u := by
  funext i
  fin_cases i <;> simp [cross] <;> ring

theorem cross_smul_left (k : ℝ) (a u : Direction) : cross (k • a) u = k • cross a u := by
  funext i
  fin_cases i <;> simp [cross] <;> ring

theorem cross_sub_right (a u v : Direction) : cross a (u-v) = cross a u-cross a v := by
  funext i
  fin_cases i <;> simp [cross] <;> ring

theorem cross_zero_left (u : Direction) : cross 0 u = 0 := by
  funext i
  fin_cases i <;> simp [cross]

def frame (q : Fin 4 → Direction) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => q i.succ j - q 0 j

private def crossRight (r : Direction) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, r 2, -r 1; -r 2, 0, r 0; r 1, -r 0, 0]

private theorem crossRight_eq_zero {r : Direction} (h : crossRight r = 0) : r = 0 := by
  funext i
  fin_cases i
  · exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 2) h
  · exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 0) h
  · exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h

theorem affine_motion_vanishes (q : Fin 4 → Direction) (hq : (frame q).det ≠ 0)
    (t r : Direction) (h : ∀ i, t+cross r (q i)=0) : t=0 ∧ r=0 := by
  have hdiff (i : Fin 3) : cross r (q i.succ-q 0)=0 := by
    rw [cross_sub_right, sub_eq_zero]
    exact add_left_cancel ((h i.succ).trans (h 0).symm)
  have hm : frame q * crossRight r = 0 := by
    ext i j
    have he := congrFun (hdiff i) j
    rw [Matrix.mul_apply]
    fin_cases j <;>
      simp [frame,crossRight,cross,Fin.sum_univ_succ] at he ⊢ <;>
      linarith only [he]
  have hzero := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => (frame q)⁻¹*M) hm
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hq),
    Matrix.one_mul, Matrix.mul_zero] at hzero
  have hr := crossRight_eq_zero hzero
  exact ⟨by simpa [hr,cross_zero_left] using h 0, hr⟩

def front (i : Fin 4) : Fin 10 := ⟨i.val, by omega⟩

def back (i : Fin 4) : Fin 10 := ⟨i.val+5, by omega⟩

theorem axis_ne_zero (p : Placement 10) (h : (frame (p ∘ front)).det ≠ 0) : axis p ≠ 0 := by
  intro hz
  apply h
  apply Matrix.det_eq_zero_of_row_eq_zero (0 : Fin 3)
  intro j
  exact congrFun hz j

theorem parallel_motion_ne_zero (p : Placement 10)
    (hfront : (frame (p ∘ front)).det ≠ 0) (hback : (frame (p ∘ back)).det ≠ 0)
    (α β : ℝ) (hne : α ≠ 0 ∨ β ≠ 0) : α • slide p + β • spin p ≠ 0 := by
  intro hz
  let r := β • axis p
  let t := α • axis p - cross r (p 0)
  have hp (i : Fin 4) : t + cross r ((p ∘ back) i) = 0 := by
    have h := congrFun hz (back i)
    change α • slide p (back i) + β • spin p (back i) = 0 at h
    have hi : ¬ (back i).val < 5 := by simp [back]
    rw [show slide p (back i) = axis p by simp [slide, hi],
      show spin p (back i) = cross (axis p) (p (back i)-p 0) by simp [spin, hi]] at h
    rw [← cross_smul_left] at h
    rw [cross_sub_right] at h
    change α • axis p + (cross r (p (back i))-cross r (p 0)) = 0 at h
    calc
      _ = α • axis p + (cross r (p (back i))-cross r (p 0)) := by
        dsimp [t,Function.comp_def]
        abel
      _ = 0 := h
  obtain ⟨ht,hr⟩ := affine_motion_vanishes (p ∘ back) hback t r hp
  have ax := axis_ne_zero p hfront
  have hb : β = 0 := (smul_eq_zero.mp hr).resolve_right ax
  have ha0 : α • axis p = 0 := by simpa [t,hr,cross_zero_left] using ht
  have ha : α = 0 := (smul_eq_zero.mp ha0).resolve_right ax
  exact hne.elim (· ha) (· hb)

end TriangleRigidity


namespace TriangleRigidity

abbrev MotionData := (Direction × Direction) × ℝ

def globalMotion (p : Placement 10) (t r : Direction) : Placement 10 :=
  fun i => t+cross r (p i)

theorem global_motion_zero (p : Placement 10) (t r : Direction) (i j k : Fin 10) :
    triVelocity p (globalMotion p t r) i j k = 0 := by
  apply from_edge_velocities
  all_goals
    simp [edgeVelocity, globalMotion, cross, Fin.sum_univ_succ] <;> ring

def motionMap (p w : Placement 10) : MotionData →ₗ[ℝ] Placement 10 where
  toFun x := globalMotion p x.1.1 x.1.2+x.2 • w
  map_add' x y := by
    ext i j
    simp [globalMotion,cross_add_left]
    ring
  map_smul' c x := by
    ext i j
    simp [globalMotion,cross_smul_left]
    ring

theorem motionMap_injective (p w : Placement 10)
    (hfront : (frame (p ∘ front)).det ≠ 0)
    (hwfront : ∀ i : Fin 4, w (front i) = 0) (hwn : w ≠ 0) :
    Function.Injective (motionMap p w) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  rintro ⟨⟨t,r⟩,g⟩ h
  have hfrontZero (i : Fin 4) : t+cross r ((p ∘ front) i)=0 := by
    have he := congrFun h (front i)
    simpa [motionMap,globalMotion,hwfront i] using he
  obtain ⟨ht,hr⟩ := affine_motion_vanishes _ hfront t r hfrontZero
  have hz : g • w = 0 := by
    have e : globalMotion p t r = 0 := by
      funext i
      simp [globalMotion, ht, hr, cross_zero_left]
    simpa [motionMap,e] using h
  have hg : g = 0 := (smul_eq_zero.mp hz).resolve_right hwn
  simp [ht,hr,hg]

def triVelocityMap (p : Placement 10) (i j k : Fin 10) : Placement 10 →ₗ[ℝ] ℝ where
  toFun w := triVelocity p w i j k
  map_add' u v := by simpa only [one_smul,one_mul] using triVelocity_linear p u v 1 1 i j k
  map_smul' a u := by
    simpa using triVelocity_linear p u (0 : Placement 10) a 0 i j k

def trianglesMap (p : Placement 10) (f : Fin 24 → Fin 3 → Fin 10) :
    Placement 10 →ₗ[ℝ] (Fin 24 → ℝ) :=
  LinearMap.pi (fun i => triVelocityMap p (f i 0) (f i 1) (f i 2))

theorem common_motion (p : Placement 10) (f : Fin 24 → Fin 3 → Fin 10)
    (hshape : ∀ i : Fin 24, i ≠ 23 →
      (∀ j, (f i j).val < 5) ∨ (∀ j, 5 ≤ (f i j).val) ∨
        ∃ j : Fin 10, 5 ≤ j.val ∧ f i = ![0,1,j])
    (hfront : (frame (p ∘ front)).det ≠ 0) (hback : (frame (p ∘ back)).det ≠ 0) :
    ∃ w : Placement 10,
      w ≠ 0 ∧ (∀ i : Fin 4, w (front i)=0) ∧ trianglesMap p f w = 0 := by
  let V := fun w => triVelocity p w (f 23 0) (f 23 1) (f 23 2)
  have he : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a*V (slide p)+b*V (spin p)=0 := by
    by_cases hz : V (spin p)=0
    · exact ⟨0,1,Or.inr one_ne_zero,by simp [hz]⟩
    · exact ⟨V (spin p),-V (slide p),Or.inl hz,by ring⟩
  obtain ⟨a,b,hab,hV⟩ := he
  let w := a • slide p + b • spin p
  refine ⟨w, parallel_motion_ne_zero p hfront hback a b hab, ?_, ?_⟩
  · intro i
    have h : (front i).val < 5 := by change i.val < 5; omega
    simp [w,slide,spin,h]
  · funext i
    change triVelocity p w (f i 0) (f i 1) (f i 2) = 0
    change triVelocity p (a • slide p + b • spin p) (f i 0) (f i 1) (f i 2) = 0
    rw [triVelocity_linear]
    by_cases hi : i=23
    · subst i
      exact hV
    rcases hshape i hi with h | h | ⟨j,hj,hF⟩
    · rw [slide_internal p _ _ _ (Or.inl ⟨h 0,h 1,h 2⟩),
        spin_internal p _ _ _ (Or.inl ⟨h 0,h 1,h 2⟩)]
      simp
    · rw [slide_internal p _ _ _ (Or.inr ⟨h 0,h 1,h 2⟩),
        spin_internal p _ _ _ (Or.inr ⟨h 0,h 1,h 2⟩)]
      simp
    · rw [hF]
      change a * triVelocity p (slide p) 0 1 j + b * triVelocity p (spin p) 0 1 j = 0
      rw [slide_bridge p j hj, spin_bridge p j hj]
      simp

theorem framed_rank_upper (p : Placement 10) (f : Fin 24 → Fin 3 → Fin 10)
    (shapes : ∀ i : Fin 24, i ≠ 23 →
      (∀ j, (f i j).val < 5) ∨ (∀ j, 5 ≤ (f i j).val) ∨
        ∃ j : Fin 10, 5 ≤ j.val ∧ f i = ![0,1,j])
    (hfront : (frame (p ∘ front)).det ≠ 0) (hback : (frame (p ∘ back)).det ≠ 0) :
    Module.finrank ℝ (LinearMap.range (trianglesMap p f)) ≤ 23 := by
  obtain ⟨w,hwn,hwfront,hw⟩ := common_motion p f shapes hfront hback
  let L := trianglesMap p f
  let incl : MotionData →ₗ[ℝ] LinearMap.ker L :=
    (motionMap p w).codRestrict (LinearMap.ker L) (by
      intro x
      change L (globalMotion p x.1.1 x.1.2+x.2 • w)=0
      rw [L.map_add, L.map_smul, hw, smul_zero, add_zero]
      funext i
      exact global_motion_zero p _ _ _ _ _)
  have hInj : Function.Injective incl := by
    intro x y h
    apply motionMap_injective p w hfront hwfront hwn
    exact congrArg Subtype.val h
  have hd := LinearMap.finrank_le_finrank_of_injective hInj
  have hN := LinearMap.finrank_range_add_finrank_ker L
  have hData : Module.finrank ℝ MotionData = 7 := by
    simp [MotionData, Direction, Module.finrank_prod]
  have hP : Module.finrank ℝ (Placement 10) = 30 := by
    change Module.finrank ℝ ((i : Fin 10) → (fun _ : Fin 10 => Direction) i) = 30
    rw [Module.finrank_pi_fintype]
    simp [Direction]
  rw [hData] at hd
  rw [hP] at hN
  change Module.finrank ℝ (LinearMap.range L) ≤ 23
  omega

end TriangleRigidity


namespace TriangleRigidity

def coordinateEquiv : Placement 10 ≃ₗ[ℝ] (Fin 10 × Fin 3 → ℝ) where
  toFun p x := p x.1 x.2
  invFun q i j := q (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def placementBasis : Module.Basis (Fin 10 × Fin 3) ℝ (Placement 10) :=
  Module.Basis.ofEquivFun coordinateEquiv

theorem placementBasis_apply (c : Fin 10 × Fin 3) :
    placementBasis c = Pi.single c.1 (Pi.single c.2 1) := by
  apply coordinateEquiv.injective
  have he : placementBasis.equivFun = coordinateEquiv :=
    Module.Basis.equivFun_ofEquivFun coordinateEquiv
  ext ⟨i,j⟩
  have h := Module.Basis.equivFun_self placementBasis c (i,j)
  rw [he] at h
  rw [h]
  change (if c = (i,j) then (1 : ℝ) else 0) = (Pi.single c.1 (Pi.single c.2 (1 : ℝ)) : Placement 10) i j
  by_cases hi : c.1 = i <;> by_cases hj : c.2 = j <;>
    simp [Pi.single_apply, Prod.ext_iff, hi, hj]

noncomputable def triangleMatrix (p : Placement 10) (f : Fin 24 → Fin 3 → Fin 10) :
    Matrix (Fin 24) (Fin 10 × Fin 3) ℝ :=
  LinearMap.toMatrix placementBasis (Pi.basisFun ℝ (Fin 24)) (trianglesMap p f)

theorem triangleMatrix_apply (p : Placement 10) (f : Fin 24 → Fin 3 → Fin 10)
    (i : Fin 24) (j : Fin 10 × Fin 3) :
    triangleMatrix p f i j =
      triVelocity p (Pi.single j.1 (Pi.single j.2 1)) (f i 0) (f i 1) (f i 2) := by
  rw [triangleMatrix, LinearMap.toMatrix_apply, Pi.basisFun_repr, placementBasis_apply]
  rfl

theorem triangleMatrix_rank (p : Placement 10) (f : Fin 24 → Fin 3 → Fin 10) :
    (triangleMatrix p f).rank = Module.finrank ℝ (LinearMap.range (trianglesMap p f)) := by
  rw [Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℝ (Fin 24)) placementBasis,
    triangleMatrix, Matrix.toLin_toMatrix]

def reference : Placement 10 :=
  fun i j => if i.val = j.val+1 ∨ i.val = j.val+6 then 1 else 0

theorem reference_front : frame (reference ∘ front) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [frame, reference, front, Matrix.one_apply]

theorem reference_back : frame (reference ∘ back) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [frame, reference, back, Matrix.one_apply]

theorem shift_frame (p : Placement 10) (g : Fin 4 → Fin 10)
    (h : frame (reference ∘ g) = 1) (t : ℝ) :
    frame ((p + t • reference) ∘ g) = frame (p ∘ g) + t • 1 := by
  ext i j
  have he := congrFun (congrFun h i) j
  change reference (g i.succ) j - reference (g 0) j = (1 : Matrix _ _ ℝ) i j at he
  change p (g i.succ) j + t * reference (g i.succ) j -
    (p (g 0) j + t * reference (g 0) j) =
      p (g i.succ) j - p (g 0) j + t * (1 : Matrix _ _ ℝ) i j
  rw [← he]
  ring

theorem finite_singular_shifts (A : Matrix (Fin 3) (Fin 3) ℝ) :
    {t : ℝ | (A+t • 1).det = 0}.Finite := by
  classical
  let P := (-A).charpoly
  have hP : P ≠ 0 := (-A).charpoly_monic.ne_zero
  refine P.roots.toFinset.finite_toSet.subset ?_
  intro t ht
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hP).mpr
  change (-A).charpoly.eval t = 0
  rw [Matrix.eval_charpoly]
  have hs : Matrix.scalar (Fin 3) t = t • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    unfold Matrix.scalar
    by_cases hij : i=j <;> simp [Matrix.one_apply, Matrix.diagonal_apply, hij]
  change (A + t • 1).det = 0 at ht
  rwa [hs, sub_neg_eq_add, add_comm]

theorem full_rank_iff_gram_det {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix ι κ ℝ) :
    (A*Aᵀ).det ≠ 0 ↔ A.rank = Fintype.card ι := by
  have h := Matrix.rank_self_mul_transpose A
  constructor
  · intro hn
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
    rw [← h, ← hu, Matrix.rank_unit]
  · intro hr
    have hl : LinearIndependent ℝ (A*Aᵀ).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      rw [Set.finrank, ← Matrix.rank_eq_finrank_span_row, h, hr]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hl))

theorem triangleMatrix_continuous (p : Placement 10) (f : Fin 24 → Fin 3 → Fin 10) :
    Continuous (fun t : ℝ => triangleMatrix (p+t • reference) f) := by
  apply continuous_matrix
  intro i j
  simp only [triangleMatrix_apply, triVelocity, squaredLength, edgeVelocity,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ]
  fun_prop

theorem rank_upper (p : Placement 10) (f : Fin 24 → Fin 3 → Fin 10)
    (shapes : ∀ i : Fin 24, i ≠ 23 →
      (∀ j, (f i j).val < 5) ∨ (∀ j, 5 ≤ (f i j).val) ∨
        ∃ j : Fin 10, 5 ≤ j.val ∧ f i = ![0,1,j]) :
    (triangleMatrix p f).rank ≤ 23 := by
  have hmax : (triangleMatrix p f).rank ≤ 24 := by
    simpa using (triangleMatrix p f).rank_le_card_height
  by_contra h
  have he : (triangleMatrix p f).rank = Fintype.card (Fin 24) := by simp; omega
  let A := fun t : ℝ => triangleMatrix (p+t • reference) f
  let D := fun t : ℝ => (A t * (A t)ᵀ).det
  have ha : Continuous A := triangleMatrix_continuous p f
  have hd : Continuous D := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact continuous_finsetSum _ (fun k _ =>
      ((continuous_apply k).comp ((continuous_apply i).comp ha)).mul
        ((continuous_apply k).comp ((continuous_apply j).comp ha)))
  have h0 : D 0 ≠ 0 := by
    simpa [D,A] using (full_rank_iff_gram_det (triangleMatrix p f)).2 he
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_ne_fun hd continuous_const).mem_nhds h0)
  let bad := {t : ℝ | (frame (p ∘ front)+t • 1).det = 0} ∪
    {t : ℝ | (frame (p ∘ back)+t • 1).det = 0}
  have hbad : bad.Finite :=
    (finite_singular_shifts _).union (finite_singular_shifts _)
  obtain ⟨t, ht, hgood⟩ := (Set.Ioo_infinite hε).exists_notMem_finite hbad
  have htball : t ∈ Metric.ball (0 : ℝ) ε := by
    simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2
  have htD : D t ≠ 0 := hb htball
  have hf : (frame ((p+t • reference) ∘ front)).det ≠ 0 := by
    rw [shift_frame p front reference_front]
    exact fun hh => hgood (Or.inl hh)
  have hbk : (frame ((p+t • reference) ∘ back)).det ≠ 0 := by
    rw [shift_frame p back reference_back]
    exact fun hh => hgood (Or.inr hh)
  have hu := framed_rank_upper (p+t • reference) f shapes hf hbk
  have htFull := (full_rank_iff_gram_det (A t)).1 htD
  rw [triangleMatrix_rank] at htFull
  simp only [Fintype.card_fin] at htFull
  omega

end TriangleRigidity


/-! Integer placements and motions from Marcus Buffett, PR #95935. -/

namespace VolumeRigidityCertificate

open scoped BigOperators

private def triangles : Fin 24 → Fin 3 → Fin 10 :=
  ![
    ![0, 1, 2],
    ![0, 1, 3],
    ![0, 1, 4],
    ![0, 2, 3],
    ![0, 2, 4],
    ![0, 3, 4],
    ![1, 2, 3],
    ![1, 2, 4],
    ![1, 3, 4],
    ![5, 6, 7],
    ![5, 6, 8],
    ![5, 6, 9],
    ![5, 7, 8],
    ![5, 7, 9],
    ![5, 8, 9],
    ![6, 7, 8],
    ![6, 7, 9],
    ![6, 8, 9],
    ![0, 1, 5],
    ![0, 1, 6],
    ![0, 1, 7],
    ![0, 1, 8],
    ![0, 1, 9],
    ![0, 2, 5]
  ]

private def edges : Fin 24 → Fin 10 × Fin 10 :=
  ![
    (0, 1),
    (1, 3),
    (0, 4),
    (2, 3),
    (0, 2),
    (0, 3),
    (1, 2),
    (2, 4),
    (1, 4),
    (5, 6),
    (6, 8),
    (5, 9),
    (7, 8),
    (5, 7),
    (5, 8),
    (6, 7),
    (7, 9),
    (6, 9),
    (0, 5),
    (0, 6),
    (0, 7),
    (1, 8),
    (1, 9),
    (2, 5)
  ]

private def integerPoints : Fin 10 → Fin 3 → ℤ :=
  ![
    ![0, 0, 0],
    ![1, 0, 0],
    ![0, 1, 0],
    ![0, 0, 1],
    ![1, 1, 1],
    ![1, -1, -1],
    ![1, 0, -1],
    ![-1, 1, 0],
    ![0, 1, 0],
    ![0, 0, -1]
  ]

private def integerMotions : Fin 10 → Fin 3 → Fin 24 → ℤ :=
  ![
    ![
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 0, -1, -1, 0, 1, 1, -1, 1, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 0, -1, -1, 1, 1, 1, -1, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0]],
    ![
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 0, -1, -1, 0, 1, 1, -1, 1, 0, 0, 0], 
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 2, 0, -1, -2, 1, 2, 1, -1, 1, -1, 0, 0], 
      ![-1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -2, 0, -1, 0, 1, 1, 0, -1, -1, 1, -1, 0, 1, 0]],
    ![
      ![0, 0, 0, 0, 1, 0, -1, 0, 0, 1, 1, 0, 0, 0, -1, 0, 0, 0, 1, -1, 0, 1, 0, 0], 
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 2, 0, 1, 0, -1, -1, 1, 1, 1, -1, 0, 0, 0, 0], 
      ![0, 0, 0, 0, -1, 0, -1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 1, 0, 1]],
    ![
      ![2, -1, 0, 0, 0, 1, 0, 0, 0, 2, 4, 1, 2, -1, -2, -2, 1, 2, 3, -2, 3, 0, -1, 0], 
      ![0, 0, 0, -1, 2, 1, 1, 0, 0, 2, 3, 1, 1, -1, -1, -1, 2, 1, 3, -2, 1, -1, 0, -1], 
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0]],
    ![
      ![0, 0, 1, 0, 0, 0, 0, 0, -1, 2, 3, 1, 1, -1, -2, -1, 1, 1, 3, -2, 2, 1, -1, 0], 
      ![0, 0, 1, 0, 0, 0, 2, -1, 0, 2, 4, 1, 2, -1, -1, -2, 2, 2, 3, -2, 2, -2, 0, -1], 
      ![0, 0, -1, 0, 0, 0, -2, 1, 1, -2, -3, -1, -1, 1, 1, 1, -1, -1, -3, 2, -2, 1, 1, 1]],
    ![
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, -1, -2, 0, 2, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 2, 1, -1, -2, 0, 2, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]],
    ![
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, -1, 2, 1, -1, -2, 0, 2, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -2, 1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]],
    ![
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, -1, 1, 1, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  ]

private def integerPairing (i j : Fin 24) : ℤ :=
  ∑ c : Fin 3,
    (integerPoints (edges i).1 c - integerPoints (edges i).2 c) *
      (integerMotions (edges i).1 c j - integerMotions (edges i).2 c j)

/- The columns of integerMotions are a right inverse of the 24 matched edge rows. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem checkPairings : ∀ i j : Fin 24,
    integerPairing i j = if i = j then 1 else 0 := by decide


/-- The prescribed edge is one of the sides of its assigned triangle. -/
theorem edge_containment : ∀ i : Fin 24,
    (∃ j : Fin 3, triangles i j = (edges i).1) ∧
      (∃ j : Fin 3, triangles i j = (edges i).2) := by decide

theorem edges_distinct : Function.Injective edges := by decide

theorem triangles_increasing : ∀ i, StrictMono (triangles i) := by
  change ∀ (i : Fin 24) (j k : Fin 3), j < k → triangles i j < triangles i k
  decide

theorem triangles_distinct : Function.Injective triangles := by
  change ∀ i j : Fin 24, triangles i = triangles j → i = j
  decide

/-- Evaluate the matched edge rows on the 24 integer motions. -/
theorem matched_edge_certificate :
    ∀ i j : Fin 24,
      (∑ c : Fin 3,
        ((integerPoints (edges i).1 c : ℝ) - (integerPoints (edges i).2 c : ℝ)) *
        ((integerMotions (edges i).1 c j : ℝ) - (integerMotions (edges i).2 c j : ℝ))) =
        if i = j then 1 else 0 := by
  intro i j
  have h := congrArg (fun z : ℤ => (z : ℝ)) (checkPairings i j)
  by_cases he : i=j <;> simpa [integerPairing, Int.cast_sum, he] using h

theorem squared_distance_derivative {n d : ℕ} (p w : Fin n → Fin d → ℝ)
    (u v : Fin n) :
    fderiv ℝ (fun q : Fin n → Fin d → ℝ => ∑ c, (q u c - q v c)^2) p w =
      2 * ∑ c, (p u c-p v c)*(w u c-w v c) := by
  let C (i : Fin n) (j : Fin d) : (Fin n → Fin d → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin d → ℝ) i)
  have hC (i : Fin n) (j : Fin d) :
      HasFDerivAt (fun q : Fin n → Fin d → ℝ => q i j) (C i j) p :=
    (C i j).hasFDerivAt
  have h := HasFDerivAt.sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
    ((hC u j).sub (hC v j)).pow 2)
  have he : (∑ j : Fin d, fun q : Fin n → Fin d → ℝ =>
      ((fun x : Fin n → Fin d → ℝ => x u j) - (fun x : Fin n → Fin d → ℝ => x v j)) q ^ 2) =
      (fun q : Fin n → Fin d → ℝ => ∑ j, (q u j-q v j)^2) := by
    funext q
    simp
  rw [he] at h
  rw [h.fderiv, ContinuousLinearMap.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [C] <;> ring

noncomputable def matchedDerivative (i : Fin 24) : (Fin 10 → Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  (fderiv ℝ (fun q : Fin 10 → Fin 3 → ℝ =>
      ∑ c, (q (edges i).1 c-q (edges i).2 c)^2)
    (fun v c => (integerPoints v c : ℝ))).toLinearMap

theorem matched_derivatives_independent : LinearIndependent ℝ matchedDerivative := by
  have hw (i j : Fin 24) :
      matchedDerivative i (fun v c => (integerMotions v c j : ℝ)) = if i=j then 2 else 0 := by
    unfold matchedDerivative
    rw [ContinuousLinearMap.coe_coe, squared_distance_derivative, matched_edge_certificate]
    split_ifs <;> norm_num
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun L : (Fin 10 → Fin 3 → ℝ) →ₗ[ℝ] ℝ =>
    L (fun v c => (integerMotions v c j : ℝ))) hg
  have h' : g j * 2 = 0 := by
    simpa [LinearMap.sum_apply, hw, mul_ite] using h
  linarith

end VolumeRigidityCertificate


namespace VolumeRigidityCertificate

open Matrix TriangleRigidity

def triangleFace (i : Fin 24) : Finset (Fin 10) :=
  Finset.univ.image (triangles i)

def edgeFace (i : Fin 24) : Finset (Fin 10) :=
  {(edges i).1, (edges i).2}

theorem triangleFace_card (i : Fin 24) : (triangleFace i).card = 3 := by
  rw [triangleFace, Finset.card_image_of_injective _ (triangles_increasing i).injective]
  simp

theorem edge_ordered : ∀ i : Fin 24, (edges i).1 < (edges i).2 := by decide

theorem edgeFace_card (i : Fin 24) : (edgeFace i).card = 2 :=
  Finset.card_pair (ne_of_lt (edge_ordered i))

set_option maxHeartbeats 1000000 in
theorem triangleFace_injective : Function.Injective triangleFace := by
  change ∀ i j : Fin 24, triangleFace i = triangleFace j → i = j
  decide

set_option maxHeartbeats 1000000 in
theorem edgeFace_injective : Function.Injective edgeFace := by
  change ∀ i j : Fin 24, edgeFace i = edgeFace j → i = j
  decide

theorem edgeFace_subset (i : Fin 24) : edgeFace i ⊆ triangleFace i := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := edge_containment i
  intro x hx
  simp only [edgeFace, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩
  · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩

def complex : Finset (Finset (Fin 10)) :=
  Finset.univ.biUnion (fun i : Fin 24 => (triangleFace i).powerset) ∪
    Finset.univ.biUnion (fun v : Fin 10 => ({v} : Finset (Fin 10)).powerset)

theorem mem_complex (A : Finset (Fin 10)) : A ∈ complex ↔
    (∃ i : Fin 24, A ⊆ triangleFace i) ∨ (∃ v : Fin 10, A ⊆ {v}) := by
  simp [complex]

theorem complex_singleton (v : Fin 10) : {v} ∈ complex :=
  (mem_complex _).2 (Or.inr ⟨v, fun _ h => h⟩)

theorem complex_closed (A : Finset (Fin 10)) (hA : A ∈ complex)
    (B : Finset (Fin 10)) (hB : B ⊆ A) : B ∈ complex := by
  apply (mem_complex _).2
  rcases (mem_complex _).1 hA with ⟨i,hi⟩ | ⟨v,hv⟩
  · exact Or.inl ⟨i,hB.trans hi⟩
  · exact Or.inr ⟨v,hB.trans hv⟩

theorem complex_card_le (A : Finset (Fin 10)) (hA : A ∈ complex) : A.card ≤ 3 := by
  rcases (mem_complex _).1 hA with ⟨i,hi⟩ | ⟨v,hv⟩
  · simpa [triangleFace_card] using Finset.card_le_card hi
  · have h := Finset.card_le_card hv
    simp at h
    omega

theorem complex_dimension : ∃ A ∈ complex, Finset.card A = 3 :=
  ⟨triangleFace 0, (mem_complex _).2 (Or.inl ⟨0, fun _ h => h⟩), triangleFace_card 0⟩

def allFaces : Finset (Finset (Fin 10)) := complex.filter fun A => A.card = 3

def allEdges : Finset (Finset (Fin 10)) := complex.filter fun A => A.card = 2

def chosenEdges : Finset (Finset (Fin 10)) := Finset.univ.image edgeFace

theorem chosenEdges_subset : chosenEdges ⊆ allEdges := by
  intro A hA
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
  exact Finset.mem_filter.mpr
    ⟨(mem_complex _).2 (Or.inl ⟨i,edgeFace_subset i⟩), edgeFace_card i⟩

noncomputable def faceIndex : Fin 24 ≃ ↥allFaces := by
  refine Equiv.ofBijective (fun i => ⟨triangleFace i, Finset.mem_filter.mpr
    ⟨(mem_complex _).2 (Or.inl ⟨i, fun _ h => h⟩), triangleFace_card i⟩⟩) ⟨?_,?_⟩
  · intro i j h
    exact triangleFace_injective (congrArg Subtype.val h)
  · rintro ⟨A,hA⟩
    have h := Finset.mem_filter.mp hA
    rcases (mem_complex _).1 h.1 with ⟨i,hi⟩ | ⟨v,hv⟩
    · refine ⟨i, Subtype.ext ?_⟩
      exact (Finset.eq_of_subset_of_card_le hi (by rw [triangleFace_card,h.2])).symm
    · have hle := Finset.card_le_card hv
      rw [h.2, Finset.card_singleton] at hle
      omega

noncomputable def edgeIndex : Fin 24 ≃ ↥chosenEdges :=
  Equiv.ofBijective (fun i => ⟨edgeFace i, Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩)
    ⟨fun i j h => edgeFace_injective (congrArg Subtype.val h), by
      rintro ⟨A,hA⟩
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hA
      exact ⟨i,Subtype.ext hi⟩⟩

noncomputable def vertexIndex (i : Fin 24) : Fin 3 ≃ ↥(triangleFace i) :=
  Equiv.ofBijective
    (fun j => ⟨triangles i j, Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩⟩)
    ⟨fun j k h => (triangles_increasing i).injective (congrArg Subtype.val h), by
      rintro ⟨v,hv⟩
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hv
      exact ⟨j,Subtype.ext hj⟩⟩

theorem triangle_shapes : ∀ i : Fin 24, i ≠ 23 →
    (∀ j, (triangles i j).val < 5) ∨ (∀ j, 5 ≤ (triangles i j).val) ∨
      ∃ j : Fin 10, 5 ≤ j.val ∧ triangles i = ![0,1,j] := by decide

end VolumeRigidityCertificate

namespace VolumeRigidityCertificate

/- These definitions are definitionally equal to the private definitions of the
statement. This allows explicit reindexing of the two Jacobians. -/
open scoped BigOperators

private abbrev StatementPlacement (n d : ℕ) := Fin n → Fin d → ℝ

private def squaredDistance {n d : ℕ} (p : StatementPlacement n d) (u v : Fin n) : ℝ :=
  ∑ j : Fin d, (p u j - p v j) ^ 2

private noncomputable def squaredEdgeLength {n d : ℕ} (p : StatementPlacement n d)
    (edge : Finset (Fin n)) : ℝ :=
  ∑ u ∈ edge, ∑ v ∈ edge, if u < v then squaredDistance p u v else 0

/-- The Cayley–Menger determinant of a face. It is a fixed nonzero
multiple of its squared volume in each face dimension, so its
differential can be used to compute the same rigidity rank. -/
private noncomputable def cayleyMenger {n d : ℕ} (p : StatementPlacement n d)
    (face : Finset (Fin n)) : ℝ :=
  Matrix.det (fun
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some u, some v => squaredDistance p u.val v.val :
    Matrix (Option ↥face) (Option ↥face) ℝ)

/-- The Jacobian of a polynomial invariant has its maximum rank on
generic placements. Here the rows are the specified edges or faces. -/
private noncomputable def genericRank {n d : ℕ}
    (rows : Finset (Finset (Fin n)))
    (invariant : StatementPlacement n d → Finset (Fin n) → ℝ) : ℕ :=
  sSup (Set.range fun p : StatementPlacement n d =>
    Matrix.rank (fun (row : ↥rows) (col : Fin n × Fin d) =>
      fderiv ℝ (fun q : StatementPlacement n d => invariant q row.val) p
        (Pi.single col.1 (Pi.single col.2 1))))

/-- The largest size of a set of independent edges that can be assigned
injectively to incident faces. Taking just the edges used in a matching
is equivalent to maximizing the matching number over independent sets. -/
private noncomputable def independentMatchingRank {n : ℕ} (d : ℕ)
    (edges faces : Finset (Finset (Fin n))) : ℕ :=
  sSup {m | ∃ chosen : Finset (Finset (Fin n)),
    chosen ⊆ edges ∧ chosen.card = m ∧
    genericRank (d := d) chosen squaredEdgeLength = m ∧
    ∃ assign : ↥chosen → ↥faces,
      Function.Injective assign ∧ ∀ e : ↥chosen, e.val ⊆ (assign e).val}

end VolumeRigidityCertificate

namespace VolumeRigidityCertificate

open Matrix TriangleRigidity
open scoped BigOperators Matrix

theorem squaredEdgeLength_edge (p : TriangleRigidity.Placement 10) (i : Fin 24) :
    squaredEdgeLength p (edgeFace i) = squaredLength p (edges i).1 (edges i).2 := by
  have h := edge_ordered i
  simp [squaredEdgeLength, edgeFace, Finset.sum_pair (ne_of_lt h), h,
    not_lt_of_ge h.le, squaredDistance, squaredLength]

theorem squaredLength_differentiable (p : TriangleRigidity.Placement 10) (i j : Fin 10) :
    DifferentiableAt ℝ (fun q => squaredLength q i j) p := by
  simp only [squaredLength, Fin.sum_univ_succ]
  fun_prop

theorem squaredLength_derivative (p w : TriangleRigidity.Placement 10) (i j : Fin 10) :
    fderiv ℝ (fun q => squaredLength q i j) p w = 2 * edgeVelocity p w i j :=
  squared_distance_derivative p w i j

theorem cayleyMenger_triangle (p : TriangleRigidity.Placement 10) (i : Fin 24) :
    cayleyMenger p (triangleFace i) =
      (cm3 (squaredLength p (triangles i 0) (triangles i 1))
        (squaredLength p (triangles i 0) (triangles i 2))
        (squaredLength p (triangles i 1) (triangles i 2))).det := by
  let e : Fin 4 ≃ Option ↥(triangleFace i) :=
    (finSuccEquiv 3).trans (Equiv.optionCongr (vertexIndex i))
  let M : Matrix (Option ↥(triangleFace i)) (Option ↥(triangleFace i)) ℝ := fun
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some u, some v => squaredDistance p u.val v.val
  have h0 : e 0 = none := by simp [e, finSuccEquiv_zero]
  have hs (j : Fin 3) : e j.succ = some (vertexIndex i j) := by
    simp [e, finSuccEquiv_succ]
  have hv (j : Fin 3) : (vertexIndex i j).val = triangles i j := rfl
  calc
    cayleyMenger p (triangleFace i) = M.det := by
      unfold cayleyMenger
      congr 1
      ext x y
      cases x <;> cases y <;> rfl
    _ = (M.submatrix e e).det := (Matrix.det_submatrix_equiv_self e M).symm
    _ = _ := by
      congr 1
      ext x y
      rw [Matrix.submatrix_apply]
      refine Fin.cases ?_ (fun a => ?_) x
      · refine Fin.cases ?_ (fun b => ?_) y
        · simp [h0,M,cm3]
        · rw [h0,hs]
          fin_cases b <;> simp [M,cm3]
      · refine Fin.cases ?_ (fun b => ?_) y
        · rw [hs,h0]
          fin_cases a <;> simp [M,cm3]
        · rw [hs,hs]
          simp only [M, hv]
          fin_cases a <;> fin_cases b <;> simp [cm3, squaredDistance, squaredLength] <;>
            simp [Fin.sum_univ_succ] <;> ring

theorem cayleyMenger_derivative (p w : TriangleRigidity.Placement 10) (i : Fin 24) :
    fderiv ℝ (fun q : TriangleRigidity.Placement 10 => cayleyMenger q (triangleFace i)) p w =
      4 * triVelocity p w (triangles i 0) (triangles i 1) (triangles i 2) := by
  simp_rw [cayleyMenger_triangle]
  rw [cm3_derivative (squaredLength_differentiable p _ _) (squaredLength_differentiable p _ _)
    (squaredLength_differentiable p _ _) w]
  simp only [squaredLength_derivative, triVelocity]
  ring

theorem face_rank_upper : genericRank (d := 3) allFaces cayleyMenger ≤ 23 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p,rfl⟩
  let M : Matrix ↥allFaces (Fin 10 × Fin 3) ℝ := fun r c =>
    fderiv ℝ (fun q : TriangleRigidity.Placement 10 => cayleyMenger q r.val) p
      (Pi.single c.1 (Pi.single c.2 1))
  change M.rank ≤ 23
  rw [← Matrix.rank_submatrix M faceIndex (Equiv.refl _)]
  have hM : M.submatrix faceIndex (Equiv.refl _) = (4 : ℝ) • triangleMatrix p triangles := by
    ext i j
    change fderiv ℝ (fun q : TriangleRigidity.Placement 10 => cayleyMenger q (triangleFace i)) p
      (Pi.single j.1 (Pi.single j.2 1)) = 4 * triangleMatrix p triangles i j
    rw [cayleyMenger_derivative, triangleMatrix_apply]
  rw [hM, Matrix.rank_smul_of_mem_nonZeroDivisors _ (by norm_num [mem_nonZeroDivisors_iff_ne_zero] : (4 : ℝ) ∈ nonZeroDivisors ℝ)]
  exact rank_upper p triangles triangle_shapes

noncomputable def evaluateOnBasis : ((TriangleRigidity.Placement 10) →ₗ[ℝ] ℝ) →ₗ[ℝ]
    (Fin 10 × Fin 3 → ℝ) where
  toFun L c := L (placementBasis c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluateOnBasis_injective : Function.Injective evaluateOnBasis := by
  intro L L' h
  apply placementBasis.ext
  intro c
  exact congrFun h c

theorem chosen_card : chosenEdges.card = 24 := by
  rw [chosenEdges, Finset.card_image_of_injective _ edgeFace_injective]
  simp

theorem edge_rank_eq : genericRank (d := 3) chosenEdges squaredEdgeLength = 24 := by
  have b : ∀ p : TriangleRigidity.Placement 10,
      Matrix.rank (fun (r : ↥chosenEdges) (c : Fin 10 × Fin 3) =>
        fderiv ℝ (fun q : TriangleRigidity.Placement 10 => squaredEdgeLength q r.val) p
          (Pi.single c.1 (Pi.single c.2 1))) ≤ 24 := by
    intro p
    have h := Matrix.rank_le_card_height (fun (r : ↥chosenEdges) (c : Fin 10 × Fin 3) =>
      fderiv ℝ (fun q : TriangleRigidity.Placement 10 => squaredEdgeLength q r.val) p
        (Pi.single c.1 (Pi.single c.2 1)))
    simpa [Fintype.card_coe, chosen_card] using h
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨p,rfl⟩
    exact b p
  · apply le_csSup ⟨24, by rintro _ ⟨p,rfl⟩; exact b p⟩
    let p : TriangleRigidity.Placement 10 := fun v c => (integerPoints v c : ℝ)
    refine ⟨p,?_⟩
    let M : Matrix ↥chosenEdges (Fin 10 × Fin 3) ℝ := fun r c =>
      fderiv ℝ (fun q : TriangleRigidity.Placement 10 => squaredEdgeLength q r.val) p
        (Pi.single c.1 (Pi.single c.2 1))
    change M.rank = 24
    rw [← Matrix.rank_submatrix M edgeIndex (Equiv.refl _)]
    have hr : (M.submatrix edgeIndex (Equiv.refl _)).row =
        evaluateOnBasis ∘ matchedDerivative := by
      funext i c
      change fderiv ℝ (fun q : TriangleRigidity.Placement 10 => squaredEdgeLength q (edgeFace i))
        p (Pi.single c.1 (Pi.single c.2 1)) =
          matchedDerivative i (placementBasis c)
      simp_rw [squaredEdgeLength_edge, placementBasis_apply]
      rfl
    have h := matched_derivatives_independent.map' evaluateOnBasis
      (LinearMap.ker_eq_bot.mpr evaluateOnBasis_injective)
    rw [← hr] at h
    simpa using h.rank_matrix

theorem matching_rank_lower : 24 ≤ independentMatchingRank 3 allEdges allFaces := by
  apply le_csSup
  · use 24
    rintro m ⟨chosen,_,hcard,_,assign,hassign,_⟩
    have h := Fintype.card_le_of_injective assign hassign
    have hf := (Fintype.card_congr faceIndex).symm
    rw [Fintype.card_coe, hcard, hf, Fintype.card_fin] at h
    exact h
  · refine ⟨chosenEdges,chosenEdges_subset,chosen_card,edge_rank_eq,?_⟩
    let assign := edgeIndex.symm.trans faceIndex
    refine ⟨assign,assign.injective,?_⟩
    intro e
    let i := edgeIndex.symm e
    have h : edgeIndex i = e := edgeIndex.apply_symm_apply e
    rw [← h]
    have hidx : assign (edgeIndex i) = faceIndex i := by
      change faceIndex (edgeIndex.symm (edgeIndex i)) = faceIndex i
      rw [Equiv.symm_apply_apply]
    rw [hidx]
    exact edgeFace_subset i

end VolumeRigidityCertificate

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2503_01665.main) := by
  intro h
  open VolumeRigidityCertificate in
  have he := h 3 2 10 (by decide) (by decide) (by decide) (by decide)
    complex complex_singleton complex_closed complex_card_le complex_dimension
  open VolumeRigidityCertificate in
  change genericRank (d := 3) allFaces cayleyMenger =
    independentMatchingRank 3 allEdges allFaces at he
  have h₁ := VolumeRigidityCertificate.face_rank_upper
  have h₂ := VolumeRigidityCertificate.matching_rank_lower
  omega

