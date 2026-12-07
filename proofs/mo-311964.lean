import OMAStatements.S_mo_311964

-- Credit: @hooplajoop
/-!
Complete solution to MathOverflow 311964 (Chebyshev-like problem for Plucker coordinates).
Cases d = 1..4 and d >= 8 (vacuity) are adapted from mo-311964.R1 by @IbnouT.
Cases d = 5 (n = 11), d = 6 (n = 13), and d = 7 (n = 15) are proved below.
-/

open OMA.S_mo_311964

section MO311964_R1

/-! The signed objective is unbounded below for all odd sizes at least 17. Three smaller sizes suffice for the original. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem five_minimizers (A : Matrix (Fin 2) (Fin 5) ℝ) (ha : minimizesFarMaximum 2 A) :
    ∃ δ : ℝ, ∀ p ∈ chordPairs 5 2, pluckerCoordinate A p=δ := by
  let regular (t : ℝ) : Matrix (Fin 2) (Fin 5) ℝ := ![![1,0,-1,t,t], ![0,1,-t,-t,1]]
  have near_list : chordPairs 5 1 = {(0,1), (1,2), (2,3), (3,4), (0,4)} := by decide
  have reg_near (t : ℝ) (rt : t^2+t=1) (p : Fin 5 × Fin 5) (h : p ∈ chordPairs 5 1) : pluckerCoordinate (regular t) p = 1 := by
    rw [near_list] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · change (1)*(1)-(0)*(0) = 1
      nlinarith only [rt]
    · change (0)*(-t)-(-1)*(1) = 1
      nlinarith only [rt]
    · change (-1)*(-t)-(t)*(-t) = 1
      nlinarith only [rt]
    · change (t)*(1)-(t)*(-t) = 1
      nlinarith only [rt]
    · change (1)*(1)-(t)*(0) = 1
      nlinarith only [rt]
  have far_list : chordPairs 5 2 = {(0,2), (1,3), (2,4), (0,3), (1,4)} := by decide
  have reg_far (t : ℝ) (rt : t^2+t=1) (p : Fin 5 × Fin 5) (h : p ∈ chordPairs 5 2) : pluckerCoordinate (regular t) p = -t := by
    rw [far_list] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · change (1)*(-t)-(-1)*(0) = -t
      nlinarith only [rt]
    · change (0)*(-t)-(t)*(1) = -t
      nlinarith only [rt]
    · change (-1)*(1)-(t)*(-t) = -t
      nlinarith only [rt]
    · change (1)*(-t)-(t)*(0) = -t
      nlinarith only [rt]
    · change (0)*(1)-(t)*(1) = -t
      nlinarith only [rt]
  have pl (A : Matrix (Fin 2) (Fin 5) ℝ) (a b c d : Fin 5) :
      pluckerCoordinate A (a,c) * pluckerCoordinate A (b,d) =
      pluckerCoordinate A (a,b) * pluckerCoordinate A (c,d) +
      pluckerCoordinate A (a,d) * pluckerCoordinate A (b,c) := by
    unfold pluckerCoordinate
    ring
  let t := (Real.sqrt 5-1)/2
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have pos : 0 ≤ t := by dsimp [t]; nlinarith [Real.sqrt_nonneg 5]
  have rt : t^2+t=1 := by dsimp [t]; nlinarith only [sq]
  obtain ⟨hn,e,he,least⟩ := ha
  have reg : IsGreatest (farValues 2 (regular t)) (-t) := by
    constructor
    · exact ⟨(0,2),by decide,reg_far t rt _ (by decide)⟩
    · rintro _ ⟨p,hp,rfl⟩
      exact (reg_far t rt p hp).le
  have best := least (regular t) (reg_near t rt) _ reg
  have cap (p : Fin 5 × Fin 5) (h : p ∈ chordPairs 5 2) : pluckerCoordinate A p ≤ -t :=
    (he.2 ⟨p,h,rfl⟩).trans best
  have mulcap {x y : ℝ} (hx : x ≤ -t) (hy : y ≤ -t) : t*t ≤ x*y := by
    have a : t ≤ -x := by linarith only [hx]
    have b : t ≤ -y := by linarith only [hy]
    simpa only [neg_mul, mul_neg, neg_neg] using mul_le_mul a b pos (pos.trans a)

  have n01 := hn (0,1) (by decide)
  have n12 := hn (1,2) (by decide)
  have n23 := hn (2,3) (by decide)
  have n34 := hn (3,4) (by decide)
  have n04 := hn (0,4) (by decide)
  have f02 := cap (0,2) (by decide)
  have f13 := cap (1,3) (by decide)
  have f24 := cap (2,4) (by decide)
  have f03 := cap (0,3) (by decide)
  have f14 := cap (1,4) (by decide)
  have e03 := pl A 0 1 2 3
  rw [n01, n23, n12] at e03
  have eq03 : pluckerCoordinate A (0,3) = -t := by
    nlinarith only [e03, f03, rt, mulcap f02 f13]
  have e24 := pl A 0 1 2 4
  rw [n01, n04, n12] at e24
  have eq24 : pluckerCoordinate A (2,4) = -t := by
    nlinarith only [e24, f24, rt, mulcap f02 f14]
  have e13 := pl A 0 1 3 4
  rw [n01, n34, n04] at e13
  have eq13 : pluckerCoordinate A (1,3) = -t := by
    nlinarith only [e13, f13, rt, mulcap f03 f14]
  have e02 := pl A 0 2 3 4
  rw [n34, n04, n23] at e02
  have eq02 : pluckerCoordinate A (0,2) = -t := by
    nlinarith only [e02, f02, rt, mulcap f03 f24]
  have e14 := pl A 1 2 3 4
  rw [n12, n34, n23] at e14
  have eq14 : pluckerCoordinate A (1,4) = -t := by
    nlinarith only [e14, f14, rt, mulcap f13 f24]
  refine ⟨-t,?_⟩
  intro p h
  rw [far_list] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact eq02
  · exact eq13
  · exact eq24
  · exact eq03
  · exact eq14
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem seven_minimizers (A : Matrix (Fin 2) (Fin 7) ℝ) (ha : minimizesFarMaximum 3 A) :
    ∃ δ : ℝ, ∀ ij ∈ chordPairs 7 3, pluckerCoordinate A ij = δ := by
  let det (a b : (ℝ × ℝ)) := a.1*b.2 - a.2*b.1
  have det_quad (a b c d : (ℝ × ℝ)) :
      det a c * det b d = det a b * det c d + det a d * det b c := by unfold det; ring
  have det_flip (a b : (ℝ × ℝ)) : det a b = -det b a := by unfold det; ring

  have ratio_bound (T : ℝ) (pos : 0<T)
      (root : T^3+2*T^2-T-1=0)
      (a b c d h j : ℝ) (B : T≤b) (C : T≤c)
      (jupper : j ≤ (1-T^2)/T)
      (first : 1 = a*c+h*b) (second : h = d-c*j) :
      a/b + d/c ≤ 2 := by
    have bp : 0<b := lt_of_lt_of_le pos B
    have cp : 0<c := lt_of_lt_of_le pos C
    let U := (1-T^2)/T
    have eq : (2-U)*(T*T)=1 := by
      dsimp [U]; field_simp; nlinarith [root]
    have p : 0 < 2-U := by
      by_contra! hn
      have := mul_nonpos_of_nonpos_of_nonneg hn (mul_self_nonneg T)
      linarith
    have hbc := mul_le_mul B C pos.le bp.le
    have one := (mul_le_mul_of_nonneg_left hbc p.le)
    have bound := mul_le_mul_of_nonneg_left (show j≤U from jupper) (mul_nonneg bp.le cp.le)
    field_simp [bp.ne',cp.ne']
    nlinarith [congrArg (fun y : ℝ => y*b) second]

  have upper (T a b c h : ℝ) (pos : 0<T) (small : T≤1)
      (A : T≤a) (B : T≤b) (C : T≤c) (identity : 1=a*c+h*b) :
      h ≤ (1-T^2)/T := by
    have ac := mul_le_mul A C pos.le (pos.trans_le A).le
    have one : 0 ≤ 1-T^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr small) (show 0≤1+T by linarith)]
    apply (le_div_iff₀ pos).mpr
    by_cases hn : 0≤h
    · nlinarith [mul_le_mul_of_nonneg_left B hn]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) pos.le]

  have rigidity (T : ℝ) (pos : 0<T) (small : T≤1) (root : T^3+2*T^2-T-1=0)
      (w : Fin 7 → (ℝ × ℝ)) (near : ∀ i, det (w i) (w (i+2)) = 1)
      (lower : ∀ i, T ≤ det (w i) (w (i+1))) :
      ∀ i, det (w i) (w (i+1)) = det (w 0) (w 1) := by
    let t (i : Fin 7) := det (w i) (w (i+1))
    let h (i : Fin 7) := det (w i) (w (i+3))
    have cyc (i : Fin 7) : i+4+3=i := by omega
    have P (i : Fin 7) : 1 = t i * t (i+2) + h i * t (i+1) := by
      have e := det_quad (w i) (w (i+1)) (w (i+2)) (w (i+3))
      dsimp [t,h]
      simp only [add_assoc,Fin.reduceAdd] at *
      rw [near i, show det (w (i+1)) (w (i+3)) = 1 by simpa only [add_assoc,Fin.reduceAdd] using near (i+1)] at e
      simpa using e
    have H (i : Fin 7) : h i = t (i+3) - t (i+2)*h (i+4) := by
      have e := det_quad (w i) (w (i+2)) (w (i+3)) (w (i+4))
      have neg : det (w i) (w (i+4)) = -h (i+4) := by
        dsimp [h]; rw [cyc]; exact det_flip _ _
      rw [near i, show det (w (i+2)) (w (i+4)) = 1 by simpa only [add_assoc,Fin.reduceAdd] using near (i+2), neg] at e
      dsimp [t,h] at *
      simp only [add_assoc,Fin.reduceAdd, one_mul,mul_one] at *
      linarith
    have hu (i : Fin 7) := upper T _ _ _ _ pos small (lower i) (lower (i+1)) (lower (i+2)) (P i)
    have tp (i : Fin 7) : 0<t i := pos.trans_le (lower i)
    let r (i : Fin 7) := t i / t (i+1)
    have rp (i : Fin 7) : 0<r i := div_pos (tp _) (tp _)
    have eq (i : Fin 7) : r i + (r (i+2))⁻¹ ≤ 2 := by
      have e := ratio_bound T pos root _ _ _ _ _ _ (lower (i+1)) (lower (i+2)) (hu (i+4)) (P i) (H i)
      simpa [r,t,add_assoc] using e
    obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
    have maxr (i : Fin 7) := hm i (Finset.mem_univ _)
    have a := inv_anti₀ (rp (m+2)) (maxr (m+2))
    have b : r m + (r m)⁻¹ ≤ 2 := by linarith [eq m]
    have c := mul_le_mul_of_nonneg_right b (rp m).le
    rw [add_mul,inv_mul_cancel₀ (rp m).ne'] at c
    have rm : r m = 1 := by nlinarith [sq_nonneg (r m-1)]
    have inc (i : Fin 7) : t i ≤ t (i+1) := by
      have e := maxr i; rw [rm] at e
      exact (div_le_one (tp (i+1))).mp e
    have l0 : t 0 ≤ t 1 := inc 0
    have l1 : t 1 ≤ t 2 := inc 1
    have l2 : t 2 ≤ t 3 := inc 2
    have l3 : t 3 ≤ t 4 := inc 3
    have l4 : t 4 ≤ t 5 := inc 4
    have l5 : t 5 ≤ t 6 := inc 5
    have l6 : t 6 ≤ t 0 := inc 6
    intro i
    change t i = t 0
    fin_cases i
    · change t 0 = t 0
      rfl
    · change t 1 = t 0
      linarith only [l0,l1,l2,l3,l4,l5,l6]
    · change t 2 = t 0
      linarith only [l0,l1,l2,l3,l4,l5,l6]
    · change t 3 = t 0
      linarith only [l0,l1,l2,l3,l4,l5,l6]
    · change t 4 = t 0
      linarith only [l0,l1,l2,l3,l4,l5,l6]
    · change t 5 = t 0
      linarith only [l0,l1,l2,l3,l4,l5,l6]
    · change t 6 = t 0
      linarith only [l0,l1,l2,l3,l4,l5,l6]


  let col (A : Matrix (Fin 2) (Fin 7) ℝ) (j : Fin 7) : (ℝ × ℝ) := (A 0 j,A 1 j)
  let star (A : Matrix (Fin 2) (Fin 7) ℝ) : Fin 7 → (ℝ × ℝ) :=
    ![col A 0, -col A 3, col A 6, col A 2, -col A 5, -col A 1, col A 4]

  have near_list : chordPairs 7 1 = {(0,1), (1,2), (2,3), (3,4), (4,5), (5,6), (0,6)} := by decide

  have far_list : chordPairs 7 3 = {(0,3), (3,6), (2,6), (2,5), (1,5), (1,4), (0,4)} := by decide

  let opposite : Fin 7 → Fin 7 × Fin 7 := ![(0,3), (3,6), (2,6), (2,5), (1,5), (1,4), (0,4)]
  have star_near (A : Matrix (Fin 2) (Fin 7) ℝ) (ha : nearNormalized A) :
      ∀ i, det (star A i) (star A (i+2)) = 1 := by
    intro i
    fin_cases i
    · have e := ha (0,6) (by decide)
      change (A 0 0) * (A 1 6) - (A 1 0) * (A 0 6) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (2,3) (by decide)
      change -(A 0 3) * (A 1 2) - -(A 1 3) * (A 0 2) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (5,6) (by decide)
      change (A 0 6) * -(A 1 5) - (A 1 6) * -(A 0 5) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (1,2) (by decide)
      change (A 0 2) * -(A 1 1) - (A 1 2) * -(A 0 1) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (4,5) (by decide)
      change -(A 0 5) * (A 1 4) - -(A 1 5) * (A 0 4) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (0,1) (by decide)
      change -(A 0 1) * (A 1 0) - -(A 1 1) * (A 0 0) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (3,4) (by decide)
      change (A 0 4) * -(A 1 3) - (A 1 4) * -(A 0 3) = 1
      dsimp [pluckerCoordinate] at e
      linarith
  have star_far (A : Matrix (Fin 2) (Fin 7) ℝ) (i : Fin 7) :
      det (star A i) (star A (i+1)) = -pluckerCoordinate A (opposite i) := by
    fin_cases i
    · change (A 0 0) * -(A 1 3) - (A 1 0) * -(A 0 3) = -(A 0 0 * A 1 3 - A 0 3 * A 1 0)
      ring
    · change -(A 0 3) * (A 1 6) - -(A 1 3) * (A 0 6) = -(A 0 3 * A 1 6 - A 0 6 * A 1 3)
      ring
    · change (A 0 6) * (A 1 2) - (A 1 6) * (A 0 2) = -(A 0 2 * A 1 6 - A 0 6 * A 1 2)
      ring
    · change (A 0 2) * -(A 1 5) - (A 1 2) * -(A 0 5) = -(A 0 2 * A 1 5 - A 0 5 * A 1 2)
      ring
    · change -(A 0 5) * -(A 1 1) - -(A 1 5) * -(A 0 1) = -(A 0 1 * A 1 5 - A 0 5 * A 1 1)
      ring
    · change -(A 0 1) * (A 1 4) - -(A 1 1) * (A 0 4) = -(A 0 1 * A 1 4 - A 0 4 * A 1 1)
      ring
    · change (A 0 4) * (A 1 0) - (A 1 4) * (A 0 0) = -(A 0 0 * A 1 4 - A 0 4 * A 1 0)
      ring
  have far_member (i : Fin 7) : opposite i ∈ chordPairs 7 3 := by fin_cases i <;> dsimp only [opposite] <;> decide
  have far_covers (p : Fin 7 × Fin 7) (hp : p ∈ chordPairs 7 3) :
      ∃ i : Fin 7, opposite i = p := by
    rw [far_list] at hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨6,rfl⟩
  let regular (t : ℝ) : Matrix (Fin 2) (Fin 7) ℝ :=
    ![![1, t^2 + t - 2, -t^2 - 2*t + 1, 0, t^2 + 2*t - 1, -t^2 - t + 2, -1], ![0, 1, t^2 + t - 1, -t, -t, t^2 + t - 1, 1]]
  have regular_near (t : ℝ) (root : t^3+2*t^2-t-1=0) (ij : Fin 7 × Fin 7)
      (h : ij ∈ chordPairs 7 1) : pluckerCoordinate (regular t) ij = 1 := by
    rw [near_list] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1) * (1) - (t^2 + t - 2) * (0) = 1
      ring
    · change (t^2 + t - 2) * (t^2 + t - 1) - (-t^2 - 2*t + 1) * (1) = 1
      linear_combination (t) * root
    · change (-t^2 - 2*t + 1) * (-t) - (0) * (t^2 + t - 1) = 1
      linear_combination (1) * root
    · change (0) * (-t) - (t^2 + 2*t - 1) * (-t) = 1
      linear_combination (1) * root
    · change (t^2 + 2*t - 1) * (t^2 + t - 1) - (-t^2 - t + 2) * (-t) = 1
      linear_combination (t) * root
    · change (-t^2 - t + 2) * (1) - (-1) * (t^2 + t - 1) = 1
      ring
    · change (1) * (1) - (-1) * (0) = 1
      ring
  have regular_far (t : ℝ) (root : t^3+2*t^2-t-1=0) (ij : Fin 7 × Fin 7)
      (h : ij ∈ chordPairs 7 3) : pluckerCoordinate (regular t) ij = -t := by
    rw [far_list] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1) * (-t) - (0) * (0) = -t
      ring
    · change (0) * (1) - (-1) * (-t) = -t
      ring
    · change (-t^2 - 2*t + 1) * (1) - (-1) * (t^2 + t - 1) = -t
      ring
    · change (-t^2 - 2*t + 1) * (t^2 + t - 1) - (-t^2 - t + 2) * (t^2 + t - 1) = -t
      linear_combination (-1) * root
    · change (t^2 + t - 2) * (t^2 + t - 1) - (-t^2 - t + 2) * (1) = -t
      linear_combination (t) * root
    · change (t^2 + t - 2) * (-t) - (t^2 + 2*t - 1) * (1) = -t
      linear_combination (-1) * root
    · change (1) * (-t) - (t^2 + 2*t - 1) * (0) = -t
      ring
  let f : ℝ → ℝ := fun t => t^3+2*t^2-t-1
  obtain ⟨T,hT,root⟩ := intermediate_value_Icc (show (4/5:ℝ)≤1 by norm_num)
    (f := f) (by dsimp [f]; fun_prop) (show (0:ℝ) ∈ Set.Icc (f (4/5)) (f 1) by norm_num [f])
  change T^3+2*T^2-T-1=0 at root
  obtain ⟨hn,e,he,hmin⟩ := ha
  have reg : IsGreatest (farValues 3 (regular T)) (-T) := by
    constructor
    · exact ⟨opposite 0,far_member 0,regular_far T root _ (far_member 0)⟩
    · rintro _ ⟨p,hp,rfl⟩
      exact (regular_far T root p hp).le
  have best := hmin (regular T) (regular_near T root) (-T) reg
  have lower (i : Fin 7) : T ≤ det (star A i) (star A (i+1)) := by
    rw [star_far]
    have le := he.2 (show pluckerCoordinate A (opposite i) ∈ farValues 3 A from
      ⟨opposite i,far_member i,rfl⟩)
    linarith
  have same := rigidity T (by linarith [hT.1]) hT.2 root (star A) (star_near A hn) lower
  refine ⟨-det (star A 0) (star A 1),?_⟩
  intro ij mem
  obtain ⟨i,rfl⟩ := far_covers ij mem
  linarith [same i,star_far A i]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem nine_minimizers (A : Matrix (Fin 2) (Fin 9) ℝ) (ha : minimizesFarMaximum 4 A) :
    ∀ ij ∈ chordPairs 9 4, pluckerCoordinate A ij = -1 := by
  let det (a b : (ℝ × ℝ)) := a.1*b.2 - a.2*b.1
  have quad (a b c d : (ℝ × ℝ)) :
      det a c * det b d = det a b * det c d + det a d * det b c := by unfold det; ring
  have flip (a b : (ℝ × ℝ)) : det a b = det b (-a) := by unfold det; simp; ring

  have rigidity (w : ℕ → (ℝ × ℝ)) (anti : ∀ i, w (i+9) = -w i)
      (near : ∀ i, det (w i) (w (i+2)) = 1) (lower : ∀ i, 1 ≤ det (w i) (w (i+1))) :
      ∀ i, det (w i) (w (i+1)) = 1 := by
    let t (i : ℕ) := det (w i) (w (i+1))
    let h (i : ℕ) := det (w i) (w (i+3))
    let k (i : ℕ) := det (w i) (w (i+4))
    have lb (i : ℕ) : 1 ≤ t i := lower i
    have P (i : ℕ) : 1=t i*t (i+2)+h i*t (i+1) := by
      have e := quad (w i) (w (i+1)) (w (i+2)) (w (i+3))
      rw [near i, show det (w (i+1)) (w (i+3)) = 1 from near (i+1)] at e
      simpa [t,h] using e
    have hn (i : ℕ) : h i ≤ 0 := by
      by_contra! hp
      have H := mul_le_mul (lb i) (lb (i+2)) (by norm_num) (by linarith [lb i])
      have := mul_pos hp (show 0<t (i+1) by linarith [lb (i+1)])
      linarith [P i]
    have kn (i : ℕ) : k i < 0 := by
      have e := quad (w i) (w (i+2)) (w (i+3)) (w (i+4))
      rw [near i,show det (w (i+2)) (w (i+4)) = 1 from near (i+2)] at e
      have p : h i = t (i+3) + k i*t (i+2) := by simpa [h,t,k] using e
      by_contra! H
      have := mul_nonneg H (show 0 ≤ t (i+2) by linarith [lb (i+2)])
      linarith [lb (i+3),hn i]
    have five (i : ℕ) : det (w i) (w (i+5)) < 0 := by
      rw [flip,←anti i]
      exact kn (i+5)
    have six (i : ℕ) : det (w i) (w (i+6)) ≤ 0 := by
      rw [flip,←anti i]
      exact hn (i+6)
    have vanish (i : ℕ) : h i = 0 := by
      have e := quad (w i) (w (i+1)) (w (i+3)) (w (i+6))
      rw [show det (w (i+1)) (w (i+3))=1 from near (i+1),mul_one] at e
      have neg : det (w (i+1)) (w (i+6)) < 0 := five (i+1)
      have product := mul_nonpos_of_nonneg_of_nonpos (show 0≤t i by linarith [lb i]) (hn (i+3))
      by_contra H
      have v := mul_pos_of_neg_of_neg (lt_of_le_of_ne (hn i) H) neg
      change h i * _ = t i * h (i+3) + _ at e
      linarith [six i]
    intro i
    have p := P i
    rw [vanish i,zero_mul,add_zero] at p
    have bound := mul_le_mul_of_nonneg_left (lb (i+2)) (show 0≤t i by linarith [lb i])
    change t i = 1
    linarith [lb i]
  let col (A : Matrix (Fin 2) (Fin 9) ℝ) (j : Fin 9) : (ℝ × ℝ) := (A 0 j, A 1 j)
  let starFin (A : Matrix (Fin 2) (Fin 9) ℝ) : Fin 18 → (ℝ × ℝ) :=
    ![col A 0, -col A 4, col A 8, col A 3, -col A 7, -col A 2, col A 6, col A 1, -col A 5, -col A 0, col A 4, -col A 8, -col A 3, col A 7, col A 2, -col A 6, -col A 1, col A 5]
  let opposite : Fin 18 → Fin 9 × Fin 9 :=
    ![(0,4), (4,8), (3,8), (3,7), (2,7), (2,6), (1,6), (1,5), (0,5), (0,4), (4,8), (3,8), (3,7), (2,7), (2,6), (1,6), (1,5), (0,5)]
  have anti (A : Matrix (Fin 2) (Fin 9) ℝ) (i : Fin 18) : starFin A (i+9) = -starFin A i := by
    fin_cases i
    · change -(col A 0) = -(col A 0)
      rfl
    · change col A 4 = -(-(col A 4))
      simp
    · change -(col A 8) = -(col A 8)
      rfl
    · change -(col A 3) = -(col A 3)
      rfl
    · change col A 7 = -(-(col A 7))
      simp
    · change col A 2 = -(-(col A 2))
      simp
    · change -(col A 6) = -(col A 6)
      rfl
    · change -(col A 1) = -(col A 1)
      rfl
    · change col A 5 = -(-(col A 5))
      simp
    · change col A 0 = -(-(col A 0))
      simp
    · change -(col A 4) = -(col A 4)
      rfl
    · change col A 8 = -(-(col A 8))
      simp
    · change col A 3 = -(-(col A 3))
      simp
    · change -(col A 7) = -(col A 7)
      rfl
    · change -(col A 2) = -(col A 2)
      rfl
    · change col A 6 = -(-(col A 6))
      simp
    · change col A 1 = -(-(col A 1))
      simp
    · change -(col A 5) = -(col A 5)
      rfl
  have near (A : Matrix (Fin 2) (Fin 9) ℝ) (ha : nearNormalized A) (i : Fin 18) :
      det (starFin A i) (starFin A (i+2)) = 1 := by
    fin_cases i
    · have e := ha (0,8) (by decide)
      change (A 0 0) * (A 1 8) - (A 1 0) * (A 0 8) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (3,4) (by decide)
      change -(A 0 4) * (A 1 3) - -(A 1 4) * (A 0 3) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (7,8) (by decide)
      change (A 0 8) * -(A 1 7) - (A 1 8) * -(A 0 7) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (2,3) (by decide)
      change (A 0 3) * -(A 1 2) - (A 1 3) * -(A 0 2) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (6,7) (by decide)
      change -(A 0 7) * (A 1 6) - -(A 1 7) * (A 0 6) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (1,2) (by decide)
      change -(A 0 2) * (A 1 1) - -(A 1 2) * (A 0 1) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (5,6) (by decide)
      change (A 0 6) * -(A 1 5) - (A 1 6) * -(A 0 5) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (0,1) (by decide)
      change (A 0 1) * -(A 1 0) - (A 1 1) * -(A 0 0) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (4,5) (by decide)
      change -(A 0 5) * (A 1 4) - -(A 1 5) * (A 0 4) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (0,8) (by decide)
      change -(A 0 0) * -(A 1 8) - -(A 1 0) * -(A 0 8) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (3,4) (by decide)
      change (A 0 4) * -(A 1 3) - (A 1 4) * -(A 0 3) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (7,8) (by decide)
      change -(A 0 8) * (A 1 7) - -(A 1 8) * (A 0 7) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (2,3) (by decide)
      change -(A 0 3) * (A 1 2) - -(A 1 3) * (A 0 2) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (6,7) (by decide)
      change (A 0 7) * -(A 1 6) - (A 1 7) * -(A 0 6) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (1,2) (by decide)
      change (A 0 2) * -(A 1 1) - (A 1 2) * -(A 0 1) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (5,6) (by decide)
      change -(A 0 6) * (A 1 5) - -(A 1 6) * (A 0 5) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (0,1) (by decide)
      change -(A 0 1) * (A 1 0) - -(A 1 1) * (A 0 0) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (4,5) (by decide)
      change (A 0 5) * -(A 1 4) - (A 1 5) * -(A 0 4) = 1
      dsimp [pluckerCoordinate] at e
      linarith
  have far (A : Matrix (Fin 2) (Fin 9) ℝ) (i : Fin 18) :
      det (starFin A i) (starFin A (i+1)) = -pluckerCoordinate A (opposite i) := by
    fin_cases i
    · change (A 0 0) * -(A 1 4) - (A 1 0) * -(A 0 4) = -(A 0 0 * A 1 4 - A 0 4 * A 1 0)
      ring
    · change -(A 0 4) * (A 1 8) - -(A 1 4) * (A 0 8) = -(A 0 4 * A 1 8 - A 0 8 * A 1 4)
      ring
    · change (A 0 8) * (A 1 3) - (A 1 8) * (A 0 3) = -(A 0 3 * A 1 8 - A 0 8 * A 1 3)
      ring
    · change (A 0 3) * -(A 1 7) - (A 1 3) * -(A 0 7) = -(A 0 3 * A 1 7 - A 0 7 * A 1 3)
      ring
    · change -(A 0 7) * -(A 1 2) - -(A 1 7) * -(A 0 2) = -(A 0 2 * A 1 7 - A 0 7 * A 1 2)
      ring
    · change -(A 0 2) * (A 1 6) - -(A 1 2) * (A 0 6) = -(A 0 2 * A 1 6 - A 0 6 * A 1 2)
      ring
    · change (A 0 6) * (A 1 1) - (A 1 6) * (A 0 1) = -(A 0 1 * A 1 6 - A 0 6 * A 1 1)
      ring
    · change (A 0 1) * -(A 1 5) - (A 1 1) * -(A 0 5) = -(A 0 1 * A 1 5 - A 0 5 * A 1 1)
      ring
    · change -(A 0 5) * -(A 1 0) - -(A 1 5) * -(A 0 0) = -(A 0 0 * A 1 5 - A 0 5 * A 1 0)
      ring
    · change -(A 0 0) * (A 1 4) - -(A 1 0) * (A 0 4) = -(A 0 0 * A 1 4 - A 0 4 * A 1 0)
      ring
    · change (A 0 4) * -(A 1 8) - (A 1 4) * -(A 0 8) = -(A 0 4 * A 1 8 - A 0 8 * A 1 4)
      ring
    · change -(A 0 8) * -(A 1 3) - -(A 1 8) * -(A 0 3) = -(A 0 3 * A 1 8 - A 0 8 * A 1 3)
      ring
    · change -(A 0 3) * (A 1 7) - -(A 1 3) * (A 0 7) = -(A 0 3 * A 1 7 - A 0 7 * A 1 3)
      ring
    · change (A 0 7) * (A 1 2) - (A 1 7) * (A 0 2) = -(A 0 2 * A 1 7 - A 0 7 * A 1 2)
      ring
    · change (A 0 2) * -(A 1 6) - (A 1 2) * -(A 0 6) = -(A 0 2 * A 1 6 - A 0 6 * A 1 2)
      ring
    · change -(A 0 6) * -(A 1 1) - -(A 1 6) * -(A 0 1) = -(A 0 1 * A 1 6 - A 0 6 * A 1 1)
      ring
    · change -(A 0 1) * (A 1 5) - -(A 1 1) * (A 0 5) = -(A 0 1 * A 1 5 - A 0 5 * A 1 1)
      ring
    · change (A 0 5) * (A 1 0) - (A 1 5) * (A 0 0) = -(A 0 0 * A 1 5 - A 0 5 * A 1 0)
      ring
  let regular : Matrix (Fin 2) (Fin 9) ℝ := ![![1, 0, -1, -1, 0, 1, 1, 0, -1], ![0, 1, 1, 0, -1, -1, 0, 1, 1]]
  have near_list : chordPairs 9 1 = {(0,1), (1,2), (2,3), (3,4), (4,5), (5,6), (6,7), (7,8), (0,8)} := by decide
  have regular_near (ij : Fin 9 × Fin 9) (hp : ij ∈ chordPairs 9 1) :
      pluckerCoordinate regular ij = 1 := by
    rw [near_list] at hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1:ℝ) * (1) - (0) * (0) = 1
      norm_num
    · change (0:ℝ) * (1) - (-1) * (1) = 1
      norm_num
    · change (-1:ℝ) * (0) - (-1) * (1) = 1
      norm_num
    · change (-1:ℝ) * (-1) - (0) * (0) = 1
      norm_num
    · change (0:ℝ) * (-1) - (1) * (-1) = 1
      norm_num
    · change (1:ℝ) * (0) - (1) * (-1) = 1
      norm_num
    · change (1:ℝ) * (1) - (0) * (0) = 1
      norm_num
    · change (0:ℝ) * (1) - (-1) * (1) = 1
      norm_num
    · change (1:ℝ) * (1) - (-1) * (0) = 1
      norm_num
  have far_list : chordPairs 9 4 = {(0,4), (4,8), (3,8), (3,7), (2,7), (2,6), (1,6), (1,5), (0,5)} := by decide
  have regular_far (ij : Fin 9 × Fin 9) (hp : ij ∈ chordPairs 9 4) :
      pluckerCoordinate regular ij = -1 := by
    rw [far_list] at hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1:ℝ) * (-1) - (0) * (0) = -1
      norm_num
    · change (0:ℝ) * (1) - (-1) * (-1) = -1
      norm_num
    · change (-1:ℝ) * (1) - (-1) * (0) = -1
      norm_num
    · change (-1:ℝ) * (1) - (0) * (0) = -1
      norm_num
    · change (-1:ℝ) * (1) - (0) * (1) = -1
      norm_num
    · change (-1:ℝ) * (0) - (1) * (1) = -1
      norm_num
    · change (0:ℝ) * (0) - (1) * (1) = -1
      norm_num
    · change (0:ℝ) * (-1) - (1) * (1) = -1
      norm_num
    · change (1:ℝ) * (-1) - (1) * (0) = -1
      norm_num
  have far_mem (i : Fin 18) : opposite i ∈ chordPairs 9 4 := by fin_cases i <;> dsimp only [opposite] <;> decide
  have far_covers (p : Fin 9 × Fin 9) (hp : p ∈ chordPairs 9 4) :
      ∃ i : Fin 18, opposite i = p := by
    rw [far_list] at hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨6,rfl⟩
    · exact ⟨7,rfl⟩
    · exact ⟨8,rfl⟩
  obtain ⟨hn,e,he,hmin⟩ := ha
  have reg : IsGreatest (farValues 4 regular) (-1) := by
    constructor
    · exact ⟨opposite 0,far_mem 0,regular_far _ (far_mem 0)⟩
    · rintro _ ⟨p,hp,rfl⟩
      exact (regular_far p hp).le
  have best := hmin regular regular_near (-1) reg
  have lower (i : Fin 18) : 1 ≤ det (starFin A i) (starFin A (i+1)) := by
    rw [far]
    have le := he.2 (show pluckerCoordinate A (opposite i) ∈ farValues 4 A from
      ⟨opposite i,far_mem i,rfl⟩)
    linarith
  let wrap (k : ℕ) : Fin 18 := ⟨k%18,Nat.mod_lt _ (by decide)⟩
  have adv (i k : ℕ) : wrap (i+k) = wrap i + wrap k := by
    apply Fin.ext; exact Nat.add_mod _ _ _
  have anti' (i : ℕ) : starFin A (wrap (i+9)) = -starFin A (wrap i) := by
    rw [adv]; exact anti A (wrap i)
  have near' (i : ℕ) : det (starFin A (wrap i)) (starFin A (wrap (i+2)))=1 := by
    rw [adv]; exact near A hn (wrap i)
  have low' (i : ℕ) : 1≤det (starFin A (wrap i)) (starFin A (wrap (i+1))) := by
    rw [adv]; exact lower (wrap i)
  have all := rigidity (fun i => starFin A (wrap i)) anti' near' low'
  intro ij mem
  obtain ⟨i,rfl⟩ := far_covers ij mem
  have hi : wrap i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have v := all i.val
  change det (starFin A (wrap i.val)) (starFin A (wrap (i.val+1))) = 1 at v
  rw [adv,hi] at v
  change det (starFin A i) (starFin A (i+1)) = 1 at v
  rw [far] at v
  linarith
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem large_no_minimizer (d : ℕ) (hd : 8 ≤ d) (A : Matrix (Fin 2) (Fin (2*d+1)) ℝ) :
    ¬ minimizesFarMaximum d A := by
  let walk (a : ℕ → ℝ) : ℕ → ℝ := Nat.rec 0 (fun i v => a i-v)

  have log_bound {x : ℝ} (hx : 1/2≤x) (hX : x≤100) : |Real.log x| ≤ 100 := by
    have p : 0<x := by linarith
    have hi : x⁻¹ ≤ 2 := (inv_le_comm₀ p (by norm_num : (0:ℝ)<2)).2 (by norm_num; linarith)
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
    rw [Real.log_inv] at h
    exact abs_le.mpr ⟨by linarith,by linarith [Real.log_le_sub_one_of_pos p]⟩

  have walk_abs (a : ℕ → ℝ) (n : ℕ) (h : ∀ j<n, |a j|≤100) (j : ℕ) (hj : j≤n) :
      |walk a j| ≤ (j:ℝ)*100 := by
    induction j with
    | zero => simp [walk]
    | succ i ih =>
      calc
        |walk a (i+1)| ≤ |a i| + |walk a i| := abs_sub _ _
        _ ≤ 100 + (i:ℝ)*100 := add_le_add (h i (by omega)) (ih (by omega))
        _ = _ := by push_cast; ring


  have odd_gauge (d : ℕ) (D : ℕ → ℝ)
      (bound : ∀ i<2*d+1, 1/2≤D i ∧ D i≤100) :
      ∃ c : ℕ → ℝ, (∀ i≤2*d+1, Real.exp (-200*(2*d+1:ℕ):ℝ) ≤ c i) ∧
        (∀ i<2*d+1, c i*c (i+1)*D i=1) ∧ c (2*d+1)=c 0 := by
    let n := 2*d+1
    let a (i : ℕ) := -Real.log (D i)
    have ab (i : ℕ) (hi : i<n) : |a i|≤100 := by
      simpa [a] using log_bound (bound i hi).1 (bound i hi).2
    let z (i : ℕ) := walk a i + (-1:ℝ)^i * (walk a n/2)
    refine ⟨fun i => Real.exp (z i),?_,?_,?_⟩
    · intro i hi
      apply Real.exp_le_exp.mpr
      have e := walk_abs a n ab i hi
      have f := walk_abs a n ab n le_rfl
      have term : |(-1:ℝ)^i*(walk a n/2)| ≤ (n:ℝ)*100/2 := by
        rw [abs_mul,abs_pow]; norm_num; rw [abs_div]; norm_num
        linarith
      have zlb := (abs_le.mp term).1
      have wlb := (abs_le.mp e).1
      have num : (i:ℝ)≤(n:ℝ) := by exact_mod_cast hi
      change -200*(n:ℝ) ≤ walk a i + (-1:ℝ)^i*(walk a n/2)
      linarith
    · intro i hi
      have h : z i+z (i+1)=a i := by dsimp [z,walk]; rw [pow_succ]; ring
      rw [←Real.exp_add,h,show a i = -Real.log (D i) from rfl,Real.exp_neg,
        Real.exp_log (show 0<D i by linarith [(bound i hi).1])]
      exact inv_mul_cancel₀ (by linarith [(bound i hi).1])
    · change Real.exp (z n) = Real.exp (z 0)
      apply congrArg Real.exp
      have odd : (-1:ℝ)^n = -1 := by simp [n,pow_succ,pow_mul]
      simp [z,walk,odd]; ring


  let Pattern (d : ℕ) (g : ℕ → Fin 5) (s : ℕ → ℤ) : Prop :=
    g 0 = 0 ∧ g (2*d) = 4 ∧ s 0 + s (2*d) = 0 ∧
    (∀ i : Fin (2*d),
      (g (i.val+1)=g i.val ∧ (1:ℤ) ≤ s i.val+s (i.val+1)) ∨
      ((g (i.val+1)).val=(g i.val).val+1 ∧ s i.val+s (i.val+1)=0)) ∧
    (∀ i j : Fin (2*d+1), j.val=i.val+d ∨ j.val=i.val+d+1 →
      ((g j.val).val=(g i.val).val+2 ∨ (g j.val).val=(g i.val).val+3) ∧ (1:ℤ) ≤ s i.val+s j.val)
  let sector (n i : ℕ) : Fin 5 :=
    if 5*i < n then 0 else if 5*i < 2*n then 1 else if 5*i < 3*n then 2
    else if 5*i < 4*n then 3 else 4

  have sector_spec {n i : ℕ} (hi : i<n) :
      (sector n i).val*n  ≤  5*i ∧ 5*i < ((sector n i).val+1)*n := by
    unfold sector; split_ifs <;> simp <;> omega

  let offset (n i : ℕ) := 5*i-(sector n i).val*n
  let weight (n i : ℕ) : ℤ := if offset n i<5 ∨ n ≤ offset n i+5 then 0 else 1

  have offset_spec {n i : ℕ} (hi : i<n) :
      5*i=(sector n i).val*n+offset n i ∧ offset n i<n := by
    have ⟨a,b⟩ := sector_spec hi
    rw [Nat.add_mul] at b
    unfold offset; omega

  have next_sector {n i : ℕ} (hn : 26 ≤ n) (hi : i+1<n) :
      (sector n (i+1)).val=(sector n i).val ∨ (sector n (i+1)).val=(sector n i).val+1 := by
    have ⟨a,b⟩ := sector_spec (show i<n by omega)
    have ⟨c,e⟩ := sector_spec hi
    by_cases lo : (sector n (i+1)).val < (sector n i).val
    · have z := Nat.mul_le_mul_right n (show (sector n (i+1)).val+1  ≤  (sector n i).val by omega)
      omega
    by_cases up : (sector n i).val+2  ≤  (sector n (i+1)).val
    · have z := Nat.mul_le_mul_right n up
      rw [Nat.add_mul] at b z
      omega
    omega

  have far_sector {d i j : ℕ} (hd : 13 ≤ d) (hi : i<2*d+1) (hj : j<2*d+1)
      (sep : j=i+d ∨ j=i+d+1) :
      (sector (2*d+1) j).val=(sector (2*d+1) i).val+2 ∨
      (sector (2*d+1) j).val=(sector (2*d+1) i).val+3 := by
    let n := 2*d+1
    change (sector n j).val=(sector n i).val+2 ∨ (sector n j).val=(sector n i).val+3
    have ⟨a,b⟩ := sector_spec (show i<n from hi)
    have ⟨c,e⟩ := sector_spec (show j<n from hj)
    by_cases low : (sector n j).val  ≤  (sector n i).val+1
    · have z := Nat.mul_le_mul_right n (show (sector n j).val+1  ≤  (sector n i).val+2 by omega)
      rw [Nat.add_mul (sector n i).val] at z
      dsimp [n] at *; omega
    by_cases high : (sector n i).val+4  ≤  (sector n j).val
    · have z := Nat.mul_le_mul_right n high
      rw [Nat.add_mul] at z b
      dsimp [n] at *; omega
    omega

  have large_pattern (d : ℕ) (hd : 13 ≤ d) : Pattern d (sector (2*d+1)) (weight (2*d+1)) := by
    let n := 2*d+1
    have h0 : sector n 0=0 := by simp [sector,n]
    have hlast : sector n (2*d)=4 := by unfold sector; dsimp [n]; split_ifs <;> first | rfl | omega
    refine ⟨h0,hlast,?_,?_,?_⟩
    · change weight n 0 + weight n (2*d) = 0
      simp [weight,offset,h0,hlast,n,show 2*d+1  ≤  5*(2*d)-4*(2*d+1)+5 by omega]
    · intro i
      change (sector n (i.val+1)=sector n i.val ∧ _) ∨ ((sector n (i.val+1)).val=_ ∧ _)
      have hi : i.val+1<n := by dsimp [n]; omega
      have ⟨a,b⟩ := offset_spec hi
      have ⟨c,e⟩ := offset_spec (show i.val<n by omega)
      rcases next_sector (show 26 ≤ n by dsimp [n]; omega) hi with same|next
      · left; refine ⟨Fin.ext same,?_⟩
        rw [same] at a
        change (1:ℤ) ≤ weight n i.val+weight n (i.val+1)
        unfold weight; split_ifs <;> dsimp [n] at * <;> omega
      · right; refine ⟨next,?_⟩
        rw [next,Nat.add_mul] at a
        change weight n i.val+weight n (i.val+1)=0
        unfold weight; split_ifs <;> dsimp [n] at * <;> omega
    · intro i j h; have sep := far_sector hd i.isLt j.isLt h
      refine ⟨sep,?_⟩
      have ⟨a,b⟩ := offset_spec (show i.val<n from i.isLt)
      have ⟨c,e⟩ := offset_spec (show j.val<n from j.isLt)
      change (sector n j.val).val=_ ∨ (sector n j.val).val=_ at sep
      change (1:ℤ) ≤ weight n i.val+weight n j.val
      rcases sep with h2|h3
      · rw [h2,Nat.add_mul] at c
        unfold weight; split_ifs <;> dsimp [n] at * <;> omega
      · rw [h3,Nat.add_mul] at c
        unfold weight; split_ifs <;> dsimp [n] at * <;> omega
  let g17 (i : ℕ) : Fin 5 := (![ 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4 ] : Fin 17 → Fin 5) ⟨i%17, Nat.mod_lt _ (by decide)⟩
  let s17 (i : ℕ) : ℤ := (![ 2, 2, 0, 0, 2, 2, -2, 3, 3, -1, 1, 1, 1, -1, 3, 3, -2 ] : Fin 17 → ℤ) ⟨i%17, Nat.mod_lt _ (by decide)⟩
  have cert17 : Pattern 8 g17 s17 := by dsimp only [Pattern,g17,s17]; decide
  let g19 (i : ℕ) : Fin 5 := (![ 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4 ] : Fin 19 → Fin 5) ⟨i%19, Nat.mod_lt _ (by decide)⟩
  let s19 (i : ℕ) : ℤ := (![ 1, 1, 1, -1, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, -1, 1, 1, 2, -1 ] : Fin 19 → ℤ) ⟨i%19, Nat.mod_lt _ (by decide)⟩
  have cert19 : Pattern 9 g19 s19 := by dsimp only [Pattern,g19,s19]; decide
  let g21 (i : ℕ) : Fin 5 := (![ 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4 ] : Fin 21 → Fin 5) ⟨i%21, Nat.mod_lt _ (by decide)⟩
  let s21 (i : ℕ) : ℤ := (![ 0, 2, 2, -1, 1, 1, 1, 0, 0, 1, 1, 1, -1, 2, 2, 0, 0, 1, 1, 1, 0 ] : Fin 21 → ℤ) ⟨i%21, Nat.mod_lt _ (by decide)⟩
  have cert21 : Pattern 10 g21 s21 := by dsimp only [Pattern,g21,s21]; decide
  let g23 (i : ℕ) : Fin 5 := (![ 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4 ] : Fin 23 → Fin 5) ⟨i%23, Nat.mod_lt _ (by decide)⟩
  let s23 (i : ℕ) : ℤ := (![ 0, 2, 2, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, -1, 2, 1, 1, 0, 0, 1, 1, 1, 0 ] : Fin 23 → ℤ) ⟨i%23, Nat.mod_lt _ (by decide)⟩
  have cert23 : Pattern 11 g23 s23 := by dsimp only [Pattern,g23,s23]; decide
  let g25 (i : ℕ) : Fin 5 := (![ 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4 ] : Fin 25 → Fin 5) ⟨i%25, Nat.mod_lt _ (by decide)⟩
  let s25 (i : ℕ) : ℤ := (![ 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0 ] : Fin 25 → ℤ) ⟨i%25, Nat.mod_lt _ (by decide)⟩
  have cert25 : Pattern 12 g25 s25 := by dsimp only [Pattern,g25,s25]; decide
  have patterns (d : ℕ) (hd : 8 ≤ d) : ∃ g s, Pattern d g s := by
    by_cases big : 13≤d
    · exact ⟨_,_,large_pattern d big⟩
    push Not at big
    interval_cases d
    · exact ⟨_,_,cert17⟩
    · exact ⟨_,_,cert19⟩
    · exact ⟨_,_,cert21⟩
    · exact ⟨_,_,cert23⟩
    · exact ⟨_,_,cert25⟩
  let xdir : Fin 5 → ℝ := ![1,-1,-2,2,1]
  let ydir : Fin 5 → ℝ := ![0,3,-1,-1,3]
  let area (a b : Fin 5) (u v : ℝ) : ℝ :=
    xdir a * (ydir b+xdir b*v) - xdir b * (ydir a+xdir a*u)
  have diagonal_area (a : Fin 5) (u v : ℝ) : area a a u v = (xdir a)^2*(v-u) := by unfold area; ring
  have xbound (a : Fin 5) : 1 ≤ (xdir a)^2 ∧ (xdir a)^2 ≤ 100 := by
    fin_cases a <;> norm_num [xdir,Matrix.cons_val]
  have neighbor_area {a b : Fin 5} (h : b.val=a.val+1 ∨ a=0 ∧ b=4) {u v : ℝ}
      (hu : 0 ≤ u ∧ u ≤ 1/32) (hv : 0 ≤ v ∧ v ≤ 1/32) : 1/2 ≤ area a b u v ∧ area a b u v ≤ 100 := by
    fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | norm_num [area,xdir,ydir,Matrix.cons_val] <;> constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  have distant_area {a b : Fin 5} (h : b.val=a.val+2 ∨ b.val=a.val+3) {u v : ℝ}
      (hu : 0 ≤ u ∧ u ≤ 1/32) (hv : 0 ≤ v ∧ v ≤ 1/32) : area a b u v ≤  -(1/2) := by
    fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | norm_num [area,xdir,ydir,Matrix.cons_val] <;> linarith [hu.1,hu.2,hv.1,hv.2]

  let increment (R : ℝ) (g : ℕ → Fin 5) (s : ℕ → ℤ) (i : ℕ) :=
    if g (i+1)=g i then (R^(s i+s (i+1)))⁻¹ else 0
  let height (R : ℝ) (g : ℕ → Fin 5) (s : ℕ → ℤ) (i : ℕ) :=
    ∑ j∈Finset.range i, increment R g s j
  have height_succ (R : ℝ) (g : ℕ → Fin 5) (s : ℕ → ℤ) (i : ℕ) :
      height R g s (i+1)-height R g s i=increment R g s i := by simp [height,Finset.sum_range_succ]
  have exponent_lb {R : ℝ} (hR : 1 ≤ R) (a : ℤ) (ha : 1 ≤ a) : R ≤ R^a := by
    lift a to ℕ using (by omega : 0  ≤  a)
    rw [zpow_natCast]
    simpa using pow_le_pow_right₀ hR (show 1 ≤ a by omega)

  have height_bound {R : ℝ} (hR : 1 ≤ R) {g : ℕ → Fin 5} {s : ℕ → ℤ} (i n : ℕ)
      (size : 32*(n:ℝ) ≤ R) (hi : i ≤ n)
      (h : ∀ k < i, g (k+1)=g k → (1:ℤ) ≤ s k+s (k+1)) :
      0 ≤ height R g s i ∧ height R g s i  ≤  1/32 := by
    have rp : 0<R := by linarith
    have bd (j : ℕ) (hj : j < i) : 0 ≤ increment R g s j ∧ increment R g s j ≤ R⁻¹ := by
      unfold increment; split_ifs with eq
      · exact ⟨(inv_pos.mpr (zpow_pos rp _)).le, inv_anti₀ rp (exponent_lb hR _ (h j hj eq))⟩
      · exact ⟨le_rfl,(inv_pos.mpr rp).le⟩
    constructor
    · exact Finset.sum_nonneg fun j hj => (bd j (Finset.mem_range.mp hj)).1
    · have t := Finset.sum_le_sum (s := Finset.range i) (g := fun _ => R⁻¹)
          fun j hj => (bd j (Finset.mem_range.mp hj)).2
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at t
      have e : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
      have c : (i:ℝ)/R  ≤  1/32 := (div_le_iff₀ rp).2 (by linarith)
      exact t.trans (by simpa only [div_eq_mul_inv] using c)

  have chord_cases {n k : ℕ} (hk : 0<k) (hkn : k<n) {p : Fin n × Fin n} (hp : p∈chordPairs n k) :
      p.1.val<p.2.val ∧ (p.2.val=p.1.val+k ∨ p.2.val+k=p.1.val+n) := by
    obtain ⟨lt,pm⟩ := (Finset.mem_filter.mp hp).2
    have lt' : p.1.val<p.2.val := lt
    have dx := Int.emod_eq_of_lt (show 0 ≤ (p.2.val:ℤ)-p.1.val by omega)
      (show (p.2.val:ℤ)-p.1.val<(n:ℤ) by omega)
    have pos := Int.emod_eq_of_lt (show (0:ℤ) ≤ k by omega) (show (k:ℤ)<n by omega)
    have neg : (-(k:ℤ)) % n = (n:ℤ)-k := by
      have z := Int.add_emod_right (-(k:ℤ)) (n:ℤ)
      rw [←z,Int.emod_eq_of_lt (by omega) (by omega)]; omega
    refine ⟨lt',?_⟩
    rcases pm with h|h <;> unfold Int.ModEq at h
    · rw [dx,pos] at h; omega
    · rw [dx,neg] at h; omega


  have escape {d : ℕ} (hd : 1 ≤ d) {g : ℕ → Fin 5} {s : ℕ → ℤ} (P : Pattern d g s)
      (K : ℝ) : ∃ A : Matrix (Fin 2) (Fin (2*d+1)) ℝ, nearNormalized A ∧
          ∀ p ∈ chordPairs (2*d+1) d, pluckerCoordinate A p < K := by
    let n := 2*d+1
    let q : ℝ := Real.exp (-200*(n:ℝ))
    have qp : 0<q := Real.exp_pos _
    let R : ℝ := max (32*(n:ℝ)+1) (2*(|K|+1)/(q*q))
    have size := le_max_left (32*(n:ℝ)+1) (2*(|K|+1)/(q*q))
    change _ ≤ R at size
    have rn : 32*(n:ℝ) ≤ R := by linarith
    have hr : 1 ≤ R := by
      have : (0:ℝ) ≤ n := by positivity
      linarith
    have rp : 0<R := by linarith
    have big : 2*(|K|+1) ≤ R*(q*q) := (div_le_iff₀ (mul_pos qp qp)).1 (le_max_right _ _)
    let y := height R g s
    have bound (i : ℕ) (hi : i<n) : 0≤y i ∧ y i≤1/32 := by
      apply height_bound hr i n rn hi.le
      intro k hk same
      rcases P.2.2.2.1 ⟨k,by dsimp [n] at hi; omega⟩ with H | H
      · exact H.2
      · have h := H.1
        simp only at h
        rw [same] at h; omega
    let raw (i j : ℕ) := R^(s i+s j)*area (g i) (g j) (y i) (y j)
    let D (i : ℕ) := if i=2*d then raw 0 (2*d) else raw i (i+1)
    have bounds (i : ℕ) (hi : i<2*d+1) : 1/2 ≤ D i ∧ D i ≤ 100 := by
      by_cases last : i=2*d
      · subst i
        simp only [D,if_pos rfl,raw,P.2.2.1,zpow_zero,one_mul]
        exact neighbor_area (Or.inr ⟨P.1,P.2.1⟩) (bound 0 (by dsimp [n]; omega)) (bound (2*d) hi)
      · have hj : i<2*d := by omega
        simp only [D,if_neg last,raw]
        rcases P.2.2.2.1 ⟨i,hj⟩ with H | H
        · obtain ⟨same,large⟩ := H
          change g (i+1)=g i at same
          have dy : y (i+1)-y i=(R^(s i+s (i+1)))⁻¹ := by
            simpa [increment,same,y] using height_succ R g s i
          rw [same,diagonal_area,dy,mul_left_comm, mul_inv_cancel₀ (zpow_pos rp _).ne',mul_one]
          have h := xbound (g i)
          exact ⟨by linarith [h.1],h.2⟩
        · obtain ⟨next,zero⟩ := H
          change s i+s (i+1)=0 at zero
          rw [zero,zpow_zero,one_mul]
          exact neighbor_area (Or.inl next) (bound i hi) (bound (i+1) (by dsimp [n]; omega))
    obtain ⟨c,cb,edge,close⟩ := odd_gauge d D bounds
    let scale (i : ℕ) := c i * R^(s i)
    let A : Matrix (Fin 2) (Fin n) ℝ := fun k i =>
      if k=0 then scale i.val*xdir (g i.val)
      else scale i.val*(ydir (g i.val)+xdir (g i.val)*y i.val)
    have formula (i j : Fin n) :
        pluckerCoordinate A (i,j) = c i.val*c j.val*raw i.val j.val := by
      simp only [pluckerCoordinate,A,if_pos rfl, show (1:Fin 2)≠0 by decide,if_false,scale,raw,
        zpow_add₀ rp.ne',area]
      ring
    refine ⟨A,?_,?_⟩
    · intro ⟨i,j⟩ hp
      have ⟨lt,alt⟩ := chord_cases (by decide : 0<1) (show 1<n by dsimp [n]; omega) hp
      change j.val=i.val+1 ∨ j.val+1=i.val+n at alt
      rw [formula]
      rcases alt with adjacent|wrap
      · have less : i.val<2*d := by have := j.isLt; dsimp [n] at *; omega
        have eq := edge i.val (by omega)
        simpa only [adjacent,D,if_neg (show i.val≠2*d by omega)] using eq
      · have il : i.val=0 := by have := j.isLt; omega
        have jl : j.val=2*d := by dsimp [n] at wrap; omega
        have eq := edge (2*d) (by omega)
        rw [close,show D (2*d)=raw 0 (2*d) by simp [D]] at eq
        rw [il,jl,mul_comm (c 0)]; exact eq
    · intro ⟨i,j⟩ hp
      have ⟨lt,alt⟩ := chord_cases (show 0<d by omega) (show d<n by dsimp [n]; omega) hp
      have se : j.val=i.val+d ∨ j.val=i.val+d+1 := by
        change j.val=i.val+d ∨ j.val+d=i.val+n at alt; dsimp [n] at alt; omega
      have ⟨gap,high⟩ := P.2.2.2.2 i j se
      have neg := distant_area gap (bound i.val i.isLt) (bound j.val j.isLt)
      have powlb := exponent_lb hr _ high
      have ci := cb i.val i.isLt.le
      have cj := cb j.val j.isLt.le
      change q≤c i.val at ci
      change q≤c j.val at cj
      have mult := mul_le_mul ci cj qp.le (qp.trans_le ci).le
      have all := mul_le_mul mult powlb rp.le (mul_nonneg (qp.trans_le ci).le (qp.trans_le cj).le)
      have last := mul_le_mul_of_nonneg_left neg
        (mul_nonneg (mul_nonneg (qp.trans_le ci).le (qp.trans_le cj).le) (zpow_pos rp (s i.val+s j.val)).le)
      rw [formula]; dsimp only [raw]; rw [←mul_assoc]
      nlinarith [neg_abs_le K]
      
  have no_minimizer_of_pattern {d : ℕ} (hd : 1 ≤ d) {g : ℕ → Fin 5} {s : ℕ → ℤ}
      (P : Pattern d g s) (A : Matrix (Fin 2) (Fin (2*d+1)) ℝ) : ¬ minimizesFarMaximum d A := by
    rintro ⟨_,e,he,least⟩
    obtain ⟨B,norm,below⟩ := escape hd P e
    obtain ⟨u,hu,_⟩ := he.1
    obtain ⟨v,hv,mx⟩ := Finset.exists_max_image (chordPairs (2*d+1) d) (pluckerCoordinate B) ⟨u,hu⟩
    have maxB : IsGreatest (farValues d B) (pluckerCoordinate B v) := by
      refine ⟨⟨v,hv,rfl⟩,?_⟩
      rintro _ ⟨w,hw,rfl⟩
      exact mx w hw
    exact (below v hv).not_ge (least B norm _ maxB)


  have large_unbounded (d : ℕ) (hd : 8 ≤ d) (B : ℝ) :
      ∃ A : Matrix (Fin 2) (Fin (2*d+1)) ℝ, nearNormalized A ∧
         ∀ p ∈ chordPairs (2*d+1) d, pluckerCoordinate A p < B := by
    obtain ⟨_,_,h⟩ := patterns d hd
    exact escape (by omega) h B
  obtain ⟨_,_,h⟩ := patterns d hd
  exact no_minimizer_of_pattern (by omega) h A

end MO311964_R1

namespace MO311964_H1


private lemma fin11_sum_ge_of_prod_ge_one (f : Fin 11 → ℝ)
    (hpos : ∀ i, 0 < f i) (hprod : 1 ≤ ∏ i : Fin 11, f i) :
    (11 : ℝ) ≤ ∑ i : Fin 11, f i := by
  have h1 : (0 : ℝ) ≤ Real.log (∏ i : Fin 11, f i) :=
    Real.log_nonneg hprod
  rw [Real.log_prod (fun i _ => (hpos i).ne')] at h1
  have h2 : ∑ i : Fin 11, Real.log (f i) ≤ ∑ i : Fin 11, (f i - 1) :=
    Finset.sum_le_sum (fun i _ => Real.log_le_sub_one_of_pos (hpos i))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h2
  linarith

private lemma fin11_prod_shift (g : Fin 11 → ℝ) (k : Fin 11) :
    ∏ i : Fin 11, g (i + k) = ∏ i : Fin 11, g i :=
  Fintype.prod_equiv (Equiv.addRight k) _ _ (fun _ => rfl)

private lemma fin11_sum_shift (g : Fin 11 → ℝ) (k : Fin 11) :
    ∑ i : Fin 11, g (i + k) = ∑ i : Fin 11, g i :=
  Fintype.sum_equiv (Equiv.addRight k) _ _ (fun _ => rfl)

private lemma eleven_rigidity (c T : ℝ) (hc_pos : 0 < c) (hc_lt : c < 1)
    (hroot : c ^ 5 + c ^ 4 - 4 * c ^ 3 - 3 * c ^ 2 + 3 * c + 1 = 0)
    (hcT : c * T = 1)
    (w : Fin 11 → ℝ × ℝ)
    (near : ∀ i, (w i).1 * (w (i + 2)).2 - (w i).2 * (w (i + 2)).1 = 1)
    (lower : ∀ i, T ≤ (w i).1 * (w (i + 1)).2 - (w i).2 * (w (i + 1)).1) :
    ∀ i, (w i).1 * (w (i + 1)).2 - (w i).2 * (w (i + 1)).1 = T := by
  let det (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1
  have det_quad (a b c' d : ℝ × ℝ) :
      det a c' * det b d = det a b * det c' d + det a d * det b c' := by
    unfold det; ring
  have det_flip (a b : ℝ × ℝ) : det a b = -det b a := by
    unfold det; ring
  have hT_pos : 0 < T := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hc_pos.le h
    linarith [hcT]
  let t (i : Fin 11) : ℝ := det (w i) (w (i + 1))
  let H (i : Fin 11) : ℝ := -det (w i) (w (i + 3))
  let K (i : Fin 11) : ℝ := -det (w i) (w (i + 4))
  let r (i : Fin 11) : ℝ := t i / T
  have ht_ge (i : Fin 11) : T ≤ t i := lower i
  have ht_pos (i : Fin 11) : 0 < t i := hT_pos.trans_le (ht_ge i)
  have hr_ge (i : Fin 11) : 1 ≤ r i := (one_le_div hT_pos).mpr (ht_ge i)
  have hr_pos (i : Fin 11) : 0 < r i := lt_of_lt_of_le zero_lt_one (hr_ge i)
  have ht_eq (i : Fin 11) : t i = T * r i := by
    dsimp [r]; field_simp [hT_pos.ne']
  have ha_pos : 0 < 1 - c ^ 2 := by nlinarith
  let a : ℝ := 1 - c ^ 2

  -- Plucker identities
  have P1 (i : Fin 11) : H i * t (i + 1) = t i * t (i + 2) - 1 := by
    have e := det_quad (w i) (w (i + 1)) (w (i + 2)) (w (i + 3))
    have h1 : det (w i) (w (i + 2)) = 1 := near i
    have h2 : det (w (i + 1)) (w (i + 3)) = 1 := by
      simpa only [add_assoc, Fin.reduceAdd] using near (i + 1)
    have h3 : det (w (i + 2)) (w (i + 3)) = t (i + 2) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    have h4 : det (w (i + 1)) (w (i + 2)) = t (i + 1) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    rw [h1, h2, h3, h4] at e
    dsimp [t, H] at e ⊢
    linarith
  have P2 (i : Fin 11) : K i * t (i + 2) = H i + t (i + 3) := by
    have e := det_quad (w i) (w (i + 2)) (w (i + 3)) (w (i + 4))
    have h1 : det (w i) (w (i + 2)) = 1 := near i
    have h2 : det (w (i + 2)) (w (i + 4)) = 1 := by
      simpa only [add_assoc, Fin.reduceAdd] using near (i + 2)
    have h3 : det (w (i + 3)) (w (i + 4)) = t (i + 3) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    have h4 : det (w (i + 2)) (w (i + 3)) = t (i + 2) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    rw [h1, h2, h3, h4] at e
    dsimp [H, K]
    linarith
  have P3 (i : Fin 11) : H i * H (i + 2) = 1 + det (w i) (w (i + 5)) * t (i + 2) := by
    have e := det_quad (w i) (w (i + 2)) (w (i + 3)) (w (i + 5))
    have h1 : det (w i) (w (i + 2)) = 1 := near i
    have h2 : det (w (i + 3)) (w (i + 5)) = 1 := by
      simpa only [add_assoc, Fin.reduceAdd] using near (i + 3)
    have h3 : det (w (i + 2)) (w (i + 5)) = -H (i + 2) := by
      dsimp [H]; simp only [add_assoc, Fin.reduceAdd, neg_neg]
    have h4 : det (w (i + 2)) (w (i + 3)) = t (i + 2) := by
      dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
    rw [h1, h2, h3, h4] at e
    dsimp [H] at *
    linarith
  have P4 (i : Fin 11) : K (i + 5) * K (i + 7) = 1 - det (w i) (w (i + 5)) := by
    have e := det_quad (w (i + 5)) (w (i + 7)) (w (i + 9)) (w i)
    have h1 : det (w (i + 5)) (w (i + 7)) = 1 := by
      simpa only [add_assoc, Fin.reduceAdd] using near (i + 5)
    have h2 : det (w (i + 7)) (w (i + 9)) = 1 := by
      simpa only [add_assoc, Fin.reduceAdd] using near (i + 7)
    have h3 : det (w (i + 9)) (w i) = 1 := by
      have h9 := near (i + 9)
      have h9' : i + 9 + 2 = i := by
        calc i + 9 + 2 = i + (9 + 2) := add_assoc _ _ _
          _ = i + 0 := rfl
          _ = i := add_zero _
      rw [h9'] at h9; exact h9
    have h4 : det (w (i + 5)) (w (i + 9)) = -K (i + 5) := by
      dsimp [K]; simp only [add_assoc, Fin.reduceAdd, neg_neg]
    have h5 : det (w (i + 7)) (w i) = -K (i + 7) := by
      dsimp [K]
      have h7 : i + 7 + 4 = i := by
        calc i + 7 + 4 = i + (7 + 4) := add_assoc _ _ _
          _ = i + 0 := rfl
          _ = i := add_zero _
      rw [h7, neg_neg]
    have h6 : det (w (i + 5)) (w i) = -det (w i) (w (i + 5)) := det_flip _ _
    rw [h1, h2, h3, h4, h5, h6] at e
    linarith
  have main_id (i : Fin 11) :
      K (i + 5) * K (i + 7) + H i * H (i + 2) / t (i + 2) = 1 + 1 / t (i + 2) := by
    have hp3 := P3 i
    have hp4 := P4 i
    have ht2 := (ht_pos (i + 2)).ne'
    field_simp [ht2]
    linear_combination t (i + 2) * hp4 + hp3

  -- Lower bounds on H i and K i
  have hH_lb (i : Fin 11) : T * a * (r i * r (i + 2) / r (i + 1)) ≤ H i := by
    have h1 := P1 i
    rw [ht_eq i, ht_eq (i + 1), ht_eq (i + 2)] at h1
    have hprod_ge : 1 ≤ r i * r (i + 2) := by nlinarith [hr_ge i, hr_ge (i + 2)]
    have hnum : T * T * a * (r i * r (i + 2)) ≤ T * r i * (T * r (i + 2)) - 1 := by
      have hT2c2 : T * T * c ^ 2 = 1 := by
        calc T * T * c ^ 2 = (c * T) * (c * T) := by ring
          _ = 1 * 1 := by rw [hcT]
          _ = 1 := one_mul 1
      dsimp [a]
      nlinarith [hprod_ge, hT2c2]
    have hden_pos : 0 < T * r (i + 1) := mul_pos hT_pos (hr_pos (i + 1))
    rw [← h1] at hnum
    have hdiv := div_le_div_of_nonneg_right hnum hden_pos.le
    rw [mul_div_cancel_right₀ _ hden_pos.ne'] at hdiv
    have heq : T * T * a * (r i * r (i + 2)) / (T * r (i + 1)) =
        T * a * (r i * r (i + 2) / r (i + 1)) := by
      field_simp [hT_pos.ne', (hr_pos (i + 1)).ne']
    linarith [hdiv, heq]
  have hH_pos (i : Fin 11) : 0 < H i := by
    have hlb := hH_lb i
    have hpos : 0 < T * a * (r i * r (i + 2) / r (i + 1)) := by
      exact mul_pos (mul_pos hT_pos ha_pos) (div_pos (mul_pos (hr_pos i) (hr_pos (i + 2))) (hr_pos (i + 1)))
    linarith
  have hK_lb (i : Fin 11) : a * (r i / r (i + 1)) + r (i + 3) / r (i + 2) ≤ K i := by
    have h2 := P2 i
    have hlb := hH_lb i
    rw [ht_eq (i + 2), ht_eq (i + 3)] at h2
    have hden_pos : 0 < T * r (i + 2) := mul_pos hT_pos (hr_pos (i + 2))
    have hnum : T * a * (r i * r (i + 2) / r (i + 1)) + T * r (i + 3) ≤ K i * (T * r (i + 2)) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hden_pos.le
    rw [mul_div_cancel_right₀ _ hden_pos.ne'] at hdiv
    have heq : (T * a * (r i * r (i + 2) / r (i + 1)) + T * r (i + 3)) / (T * r (i + 2)) =
        a * (r i / r (i + 1)) + r (i + 3) / r (i + 2) := by
      field_simp [hT_pos.ne', (hr_pos (i + 1)).ne', (hr_pos (i + 2)).ne']
    linarith [hdiv, heq]

  -- Product lower bounds for H_i H_{i+2} / t_{i+2} and K_{i+5} K_{i+7}
  have hHH_lb (i : Fin 11) :
      T * a ^ 2 * (r i * r (i + 2) * r (i + 4) / (r (i + 1) * r (i + 3))) ≤
        H i * H (i + 2) / t (i + 2) := by
    have h1 := hH_lb i
    have h2 := hH_lb (i + 2)
    have h1p : 0 < T * a * (r i * r (i + 2) / r (i + 1)) :=
      mul_pos (mul_pos hT_pos ha_pos) (div_pos (mul_pos (hr_pos i) (hr_pos (i + 2))) (hr_pos (i + 1)))
    have h2p : 0 < T * a * (r (i + 2) * r (i + 2 + 2) / r (i + 2 + 1)) :=
      mul_pos (mul_pos hT_pos ha_pos)
        (div_pos (mul_pos (hr_pos (i + 2)) (hr_pos (i + 2 + 2))) (hr_pos (i + 2 + 1)))
    have hmul := mul_le_mul h1 h2 h2p.le (hH_pos i).le
    have hdiv := div_le_div_of_nonneg_right hmul (ht_pos (i + 2)).le
    have heq :
        T * a * (r i * r (i + 2) / r (i + 1)) * (T * a * (r (i + 2) * r (i + 2 + 2) / r (i + 2 + 1))) /
          t (i + 2) =
        T * a ^ 2 * (r i * r (i + 2) * r (i + 4) / (r (i + 1) * r (i + 3))) := by
      rw [ht_eq (i + 2)]
      simp only [add_assoc, Fin.reduceAdd]
      field_simp [hT_pos.ne', (hr_pos (i + 1)).ne', (hr_pos (i + 2)).ne', (hr_pos (i + 3)).ne']
    linarith [hdiv, heq]

  have hKK_lb (i : Fin 11) :
      a ^ 2 * (r (i + 5) * r (i + 7) / (r (i + 6) * r (i + 8))) +
      a * (r (i + 5) * r (i + 10) / (r (i + 6) * r (i + 9))) +
      a +
      r (i + 8) * r (i + 10) / (r (i + 7) * r (i + 9)) ≤ K (i + 5) * K (i + 7) := by
    have h1 := hK_lb (i + 5)
    have h2 := hK_lb (i + 7)
    have h1p : 0 ≤ a * (r (i + 5) / r (i + 5 + 1)) + r (i + 5 + 3) / r (i + 5 + 2) :=
      add_nonneg (mul_nonneg ha_pos.le (div_nonneg (hr_pos _).le (hr_pos _).le))
        (div_nonneg (hr_pos _).le (hr_pos _).le)
    have h2p : 0 ≤ a * (r (i + 7) / r (i + 7 + 1)) + r (i + 7 + 3) / r (i + 7 + 2) :=
      add_nonneg (mul_nonneg ha_pos.le (div_nonneg (hr_pos _).le (hr_pos _).le))
        (div_nonneg (hr_pos _).le (hr_pos _).le)
    have hmul := mul_le_mul h1 h2 h2p (h1p.trans h1)
    have heq :
        (a * (r (i + 5) / r (i + 5 + 1)) + r (i + 5 + 3) / r (i + 5 + 2)) *
        (a * (r (i + 7) / r (i + 7 + 1)) + r (i + 7 + 3) / r (i + 7 + 2)) =
        a ^ 2 * (r (i + 5) * r (i + 7) / (r (i + 6) * r (i + 8))) +
        a * (r (i + 5) * r (i + 10) / (r (i + 6) * r (i + 9))) +
        a +
        r (i + 8) * r (i + 10) / (r (i + 7) * r (i + 9)) := by
      simp only [add_assoc, Fin.reduceAdd]
      field_simp [(hr_pos (i + 6)).ne', (hr_pos (i + 7)).ne', (hr_pos (i + 8)).ne', (hr_pos (i + 9)).ne']
      ring
    linarith [hmul, heq]

  -- Cyclic AM-GM sums >= 11
  have hP_pos : 0 < ∏ i : Fin 11, r i := Finset.prod_pos (fun i _ => hr_pos i)
  have hP_ge : 1 ≤ ∏ i : Fin 11, r i := Finset.one_le_prod (fun i _ => hr_ge i)
  have hS0 : (11 : ℝ) ≤ ∑ i : Fin 11, r i * r (i + 2) * r (i + 4) / (r (i + 1) * r (i + 3)) := by
    apply fin11_sum_ge_of_prod_ge_one
    · intro i; exact div_pos (mul_pos (mul_pos (hr_pos _) (hr_pos _)) (hr_pos _)) (mul_pos (hr_pos _) (hr_pos _))
    · simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, fin11_prod_shift]
      have heq : (∏ i : Fin 11, r i) * (∏ i : Fin 11, r i) * (∏ i : Fin 11, r i) /
          ((∏ i : Fin 11, r i) * (∏ i : Fin 11, r i)) = ∏ i : Fin 11, r i := by
        field_simp [hP_pos.ne']
      rw [heq]; exact hP_ge
  have hS1 : (11 : ℝ) ≤ ∑ i : Fin 11, r (i + 5) * r (i + 7) / (r (i + 6) * r (i + 8)) := by
    apply fin11_sum_ge_of_prod_ge_one
    · intro i; exact div_pos (mul_pos (hr_pos _) (hr_pos _)) (mul_pos (hr_pos _) (hr_pos _))
    · simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, fin11_prod_shift]
      rw [div_self (mul_pos hP_pos hP_pos).ne']
  have hS2 : (11 : ℝ) ≤ ∑ i : Fin 11, r (i + 5) * r (i + 10) / (r (i + 6) * r (i + 9)) := by
    apply fin11_sum_ge_of_prod_ge_one
    · intro i; exact div_pos (mul_pos (hr_pos _) (hr_pos _)) (mul_pos (hr_pos _) (hr_pos _))
    · simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, fin11_prod_shift]
      rw [div_self (mul_pos hP_pos hP_pos).ne']
  have hS3 : (11 : ℝ) ≤ ∑ i : Fin 11, r (i + 8) * r (i + 10) / (r (i + 7) * r (i + 9)) := by
    apply fin11_sum_ge_of_prod_ge_one
    · intro i; exact div_pos (mul_pos (hr_pos _) (hr_pos _)) (mul_pos (hr_pos _) (hr_pos _))
    · simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, fin11_prod_shift]
      rw [div_self (mul_pos hP_pos hP_pos).ne']

  -- Sum main_id over Fin 11
  have hsum_eq :
      ∑ i : Fin 11, (K (i + 5) * K (i + 7) + H i * H (i + 2) / t (i + 2)) =
        ∑ i : Fin 11, (1 + 1 / t (i + 2)) :=
    Finset.sum_congr rfl (fun i _ => main_id i)

  have hsum_rhs : ∑ i : Fin 11, (1 + 1 / t (i + 2)) = 11 + c * ∑ i : Fin 11, (r i)⁻¹ := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    congr 1
    rw [fin11_sum_shift (fun i => 1 / t i) 2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ht_eq i]
    field_simp [hT_pos.ne', (hr_pos i).ne']
    linarith [hcT]

  have hsum_lhs :
      11 * ((a + 1) ^ 2 + T * a ^ 2) ≤
        ∑ i : Fin 11, (K (i + 5) * K (i + 7) + H i * H (i + 2) / t (i + 2)) := by
    rw [Finset.sum_add_distrib]
    have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => add_le_add (hKK_lb i) (hHH_lb i))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h1
    have h0 : 0 ≤ T * a ^ 2 := mul_nonneg hT_pos.le (sq_nonneg a)
    have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    nlinarith [h1, hS0, hS1, hS2, hS3, ha_pos]

  have halg : (a + 1) ^ 2 + T * a ^ 2 = 1 + c := by
    have h1 : c * ((a + 1) ^ 2 + T * a ^ 2 - (1 + c)) = 0 := by
      dsimp [a]
      linear_combination (1 - 2 * c ^ 2 + c ^ 4) * hcT + hroot
    have h2 := (mul_eq_zero.mp h1).resolve_left hc_pos.ne'
    linarith

  have hinv_sum : (11 : ℝ) ≤ ∑ i : Fin 11, (r i)⁻¹ := by
    have hcomb : 11 * (1 + c) ≤ 11 + c * ∑ i : Fin 11, (r i)⁻¹ := by
      rw [← halg]; linarith [hsum_lhs, hsum_eq, hsum_rhs]
    nlinarith [hc_pos]

  have hdiff_nonneg (i : Fin 11) : 0 ≤ 1 - (r i)⁻¹ := by
    have hle : (r i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hr_ge i)
    linarith
  have hdiff_sum : ∑ i : Fin 11, (1 - (r i)⁻¹) = 0 := by
    have hge : 0 ≤ ∑ i : Fin 11, (1 - (r i)⁻¹) := Finset.sum_nonneg (fun i _ => hdiff_nonneg i)
    have hle : ∑ i : Fin 11, (1 - (r i)⁻¹) ≤ 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      linarith [hinv_sum]
    linarith
  have hdiff_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hdiff_nonneg i)).mp hdiff_sum
  intro i
  have hi : 1 - (r i)⁻¹ = 0 := hdiff_zero i (Finset.mem_univ i)
  have hri : r i = 1 := by
    have hinv : (r i)⁻¹ = 1 := by linarith
    calc r i = ((r i)⁻¹)⁻¹ := (inv_inv _).symm
      _ = 1⁻¹ := by rw [hinv]
      _ = 1 := inv_one
  change t i = T
  rw [ht_eq i, hri, mul_one]

private theorem eleven_minimizers (A : Matrix (Fin 2) (Fin 11) ℝ) (ha : minimizesFarMaximum 5 A) :
    ∃ δ : ℝ, ∀ ij ∈ chordPairs 11 5, pluckerCoordinate A ij = δ := by
  let fc : ℝ → ℝ := fun c => c ^ 5 + c ^ 4 - 4 * c ^ 3 - 3 * c ^ 2 + 3 * c + 1
  have hfc_cont : ContinuousOn fc (Set.Icc (4 / 5 : ℝ) (9 / 10)) := by
    dsimp [fc]; fun_prop
  have hfc_val : (0 : ℝ) ∈ Set.Icc (fc (9 / 10)) (fc (4 / 5)) := by
    norm_num [fc]
  obtain ⟨c, hc_mem, hroot⟩ :=
    intermediate_value_Icc' (show (4 / 5 : ℝ) ≤ 9 / 10 by norm_num) hfc_cont hfc_val
  change c ^ 5 + c ^ 4 - 4 * c ^ 3 - 3 * c ^ 2 + 3 * c + 1 = 0 at hroot
  have hc_pos : 0 < c := by linarith [hc_mem.1]
  have hc_lt : c < 1 := by linarith [hc_mem.2]
  let T : ℝ := -(c ^ 4 + c ^ 3 - 4 * c ^ 2 - 3 * c + 3)
  have hcT : c * T = 1 := by dsimp [T]; linear_combination -hroot

  let p1 : ℝ := 2 - c ^ 2
  let p2 : ℝ := 3 - 4 * c ^ 2 + c ^ 4
  let p3 : ℝ := 3 - 2 * c - 4 * c ^ 2 + c ^ 3 + c ^ 4
  let p4 : ℝ := 3 - 3 * c - 4 * c ^ 2 + c ^ 3 + c ^ 4
  let regular : Matrix (Fin 2) (Fin 11) ℝ :=
    ![![1, p1, p2, p3, p4, p4, p3, p2, p1, 1, 0],
      ![0, 1, p1, p2, p3, p4, p4, p3, p2, p1, 1]]
  have near_list : chordPairs 11 1 =
      {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (0, 10)} := by
    decide
  have far_list : chordPairs 11 5 =
      {(0, 5), (5, 10), (4, 10), (4, 9), (3, 9), (3, 8), (2, 8), (2, 7), (1, 7), (1, 6), (0, 6)} := by
    decide
  have reg_near (ij : Fin 11 × Fin 11) (h : ij ∈ chordPairs 11 1) :
      pluckerCoordinate regular ij = 1 := by
    rw [near_list] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1 : ℝ) * 1 - p1 * 0 = 1; ring
    · change p1 * p1 - p2 * 1 = 1; dsimp [p1, p2]; ring
    · change p2 * p2 - p3 * p1 = 1; dsimp [p1, p2, p3]
      linear_combination (2 - 2 * c - c ^ 2 + c ^ 3) * hroot
    · change p3 * p3 - p4 * p2 = 1; dsimp [p2, p3, p4]
      linear_combination (-1 + c ^ 2) * hroot
    · change p4 * p4 - p4 * p3 = 1; dsimp [p3, p4]
      linear_combination (-1) * hroot
    · change p4 * p4 - p3 * p4 = 1; dsimp [p3, p4]
      linear_combination (-1) * hroot
    · change p3 * p3 - p2 * p4 = 1; dsimp [p2, p3, p4]
      linear_combination (-1 + c ^ 2) * hroot
    · change p2 * p2 - p1 * p3 = 1; dsimp [p1, p2, p3]
      linear_combination (2 - 2 * c - c ^ 2 + c ^ 3) * hroot
    · change p1 * p1 - 1 * p2 = 1; dsimp [p1, p2]; ring
    · change (1 : ℝ) * 1 - 0 * p1 = 1; ring
    · change (1 : ℝ) * 1 - 0 * 0 = 1; ring
  have reg_far (ij : Fin 11 × Fin 11) (h : ij ∈ chordPairs 11 5) :
      pluckerCoordinate regular ij = -T := by
    rw [far_list] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1 : ℝ) * p4 - p4 * 0 = -T; dsimp [p4, T]; ring
    · change p4 * 1 - 0 * p4 = -T; dsimp [p4, T]; ring
    · change p4 * 1 - 0 * p3 = -T; dsimp [p4, T]; ring
    · change p4 * p1 - 1 * p3 = -T; dsimp [p1, p3, p4, T]
      linear_combination (-c) * hroot
    · change p3 * p1 - 1 * p2 = -T; dsimp [p1, p2, p3, T]
      linear_combination (-c) * hroot
    · change p3 * p2 - p1 * p2 = -T; dsimp [p1, p2, p3, T]
      linear_combination (-3 * c + c ^ 3) * hroot
    · change p2 * p2 - p1 * p1 = -T; dsimp [p1, p2, T]
      linear_combination (2 - 3 * c - c ^ 2 + c ^ 3) * hroot
    · change p2 * p3 - p2 * p1 = -T; dsimp [p1, p2, p3, T]
      linear_combination (-3 * c + c ^ 3) * hroot
    · change p1 * p3 - p2 * 1 = -T; dsimp [p1, p2, p3, T]
      linear_combination (-c) * hroot
    · change p1 * p4 - p3 * 1 = -T; dsimp [p1, p3, p4, T]
      linear_combination (-c) * hroot
    · change (1 : ℝ) * p4 - p3 * 0 = -T; dsimp [p4, T]; ring

  let col (j : Fin 11) : ℝ × ℝ := (A 0 j, A 1 j)
  let star : Fin 11 → ℝ × ℝ :=
    ![col 0, -col 5, col 10, col 4, -col 9, -col 3, col 8, col 2, -col 7, -col 1, col 6]
  let opposite : Fin 11 → Fin 11 × Fin 11 :=
    ![(0, 5), (5, 10), (4, 10), (4, 9), (3, 9), (3, 8), (2, 8), (2, 7), (1, 7), (1, 6), (0, 6)]
  have far_member (i : Fin 11) : opposite i ∈ chordPairs 11 5 := by
    fin_cases i <;> dsimp only [opposite] <;> decide
  have far_covers (p : Fin 11 × Fin 11) (hp : p ∈ chordPairs 11 5) :
      ∃ i : Fin 11, opposite i = p := by
    rw [far_list] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨9, rfl⟩
    · exact ⟨10, rfl⟩
  have star_near (hn : nearNormalized A) :
      ∀ i : Fin 11, (star i).1 * (star (i + 2)).2 - (star i).2 * (star (i + 2)).1 = 1 := by
    intro i
    fin_cases i
    · have e := hn (0, 10) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 0 * A 1 10 - A 1 0 * A 0 10 = 1; linarith
    · have e := hn (4, 5) (by decide); dsimp [pluckerCoordinate] at e
      change -(A 0 5) * A 1 4 - -(A 1 5) * A 0 4 = 1; linarith
    · have e := hn (9, 10) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 10 * -(A 1 9) - A 1 10 * -(A 0 9) = 1; linarith
    · have e := hn (3, 4) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 4 * -(A 1 3) - A 1 4 * -(A 0 3) = 1; linarith
    · have e := hn (8, 9) (by decide); dsimp [pluckerCoordinate] at e
      change -(A 0 9) * A 1 8 - -(A 1 9) * A 0 8 = 1; linarith
    · have e := hn (2, 3) (by decide); dsimp [pluckerCoordinate] at e
      change -(A 0 3) * A 1 2 - -(A 1 3) * A 0 2 = 1; linarith
    · have e := hn (7, 8) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 8 * -(A 1 7) - A 1 8 * -(A 0 7) = 1; linarith
    · have e := hn (1, 2) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 2 * -(A 1 1) - A 1 2 * -(A 0 1) = 1; linarith
    · have e := hn (6, 7) (by decide); dsimp [pluckerCoordinate] at e
      change -(A 0 7) * A 1 6 - -(A 1 7) * A 0 6 = 1; linarith
    · have e := hn (0, 1) (by decide); dsimp [pluckerCoordinate] at e
      change -(A 0 1) * A 1 0 - -(A 1 1) * A 0 0 = 1; linarith
    · have e := hn (5, 6) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 6 * -(A 1 5) - A 1 6 * -(A 0 5) = 1; linarith
  have star_far (i : Fin 11) :
      (star i).1 * (star (i + 1)).2 - (star i).2 * (star (i + 1)).1 =
        -pluckerCoordinate A (opposite i) := by
    fin_cases i
    · change A 0 0 * -(A 1 5) - A 1 0 * -(A 0 5) = -(A 0 0 * A 1 5 - A 0 5 * A 1 0); ring
    · change -(A 0 5) * A 1 10 - -(A 1 5) * A 0 10 = -(A 0 5 * A 1 10 - A 0 10 * A 1 5); ring
    · change A 0 10 * A 1 4 - A 1 10 * A 0 4 = -(A 0 4 * A 1 10 - A 0 10 * A 1 4); ring
    · change A 0 4 * -(A 1 9) - A 1 4 * -(A 0 9) = -(A 0 4 * A 1 9 - A 0 9 * A 1 4); ring
    · change -(A 0 9) * -(A 1 3) - -(A 1 9) * -(A 0 3) = -(A 0 3 * A 1 9 - A 0 9 * A 1 3); ring
    · change -(A 0 3) * A 1 8 - -(A 1 3) * A 0 8 = -(A 0 3 * A 1 8 - A 0 8 * A 1 3); ring
    · change A 0 8 * A 1 2 - A 1 8 * A 0 2 = -(A 0 2 * A 1 8 - A 0 8 * A 1 2); ring
    · change A 0 2 * -(A 1 7) - A 1 2 * -(A 0 7) = -(A 0 2 * A 1 7 - A 0 7 * A 1 2); ring
    · change -(A 0 7) * -(A 1 1) - -(A 1 7) * -(A 0 1) = -(A 0 1 * A 1 7 - A 0 7 * A 1 1); ring
    · change -(A 0 1) * A 1 6 - -(A 1 1) * A 0 6 = -(A 0 1 * A 1 6 - A 0 6 * A 1 1); ring
    · change A 0 6 * A 1 0 - A 1 6 * A 0 0 = -(A 0 0 * A 1 6 - A 0 6 * A 1 0); ring

  obtain ⟨hn, e, he, hmin⟩ := ha
  have reg : IsGreatest (farValues 5 regular) (-T) := by
    constructor
    · exact ⟨opposite 0, far_member 0, reg_far _ (far_member 0)⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (reg_far p hp).le
  have best : e ≤ -T := hmin regular reg_near (-T) reg
  have lower (i : Fin 11) : T ≤ (star i).1 * (star (i + 1)).2 - (star i).2 * (star (i + 1)).1 := by
    rw [star_far]
    have le := he.2 ⟨opposite i, far_member i, rfl⟩
    linarith
  have same := eleven_rigidity c T hc_pos hc_lt hroot hcT star (star_near hn) lower
  refine ⟨-T, ?_⟩
  intro ij mem
  obtain ⟨i, rfl⟩ := far_covers ij mem
  linarith [same i, star_far i]
end MO311964_H1

namespace MO311964_H2


private lemma fin13_sum_ge_of_prod_ge_one (f : Fin 13 → ℝ)
    (hpos : ∀ i, 0 < f i) (hprod : 1 ≤ ∏ i : Fin 13, f i) :
    (13 : ℝ) ≤ ∑ i : Fin 13, f i := by
  have h1 : (0 : ℝ) ≤ Real.log (∏ i : Fin 13, f i) := Real.log_nonneg hprod
  rw [Real.log_prod (fun i _ => (hpos i).ne')] at h1
  have h2 : ∑ i : Fin 13, Real.log (f i) ≤ ∑ i : Fin 13, (f i - 1) :=
    Finset.sum_le_sum (fun i _ => Real.log_le_sub_one_of_pos (hpos i))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h2
  linarith

private lemma fin13_prod_shift (g : Fin 13 → ℝ) (k : Fin 13) :
    ∏ i : Fin 13, g (i + k) = ∏ i : Fin 13, g i :=
  Fintype.prod_equiv (Equiv.addRight k) _ _ (fun _ => rfl)

private lemma fin13_sum_shift (g : Fin 13 → ℝ) (k : Fin 13) :
    ∑ i : Fin 13, g (i + k) = ∑ i : Fin 13, g i :=
  Fintype.sum_equiv (Equiv.addRight k) _ _ (fun _ => rfl)

private lemma prod_four_ge_sum_sub_three {z1 z2 z3 z4 : ℝ}
    (h1 : 0 ≤ z1) (h1' : z1 ≤ 1) (h2 : 0 ≤ z2) (h2' : z2 ≤ 1)
    (h3 : 0 ≤ z3) (h3' : z3 ≤ 1) (h4 : 0 ≤ z4) (h4' : z4 ≤ 1) :
    z1 + z2 + z3 + z4 - 3 ≤ z1 * z2 * z3 * z4 := by
  have h12 : z1 + z2 - 1 ≤ z1 * z2 := by nlinarith
  have h12_nn : 0 ≤ z1 * z2 := mul_nonneg h1 h2
  have h12_le : z1 * z2 ≤ 1 := by nlinarith
  have h123 : z1 * z2 + z3 - 1 ≤ z1 * z2 * z3 := by nlinarith
  have h123_nn : 0 ≤ z1 * z2 * z3 := mul_nonneg h12_nn h3
  have h123_le : z1 * z2 * z3 ≤ 1 := by nlinarith
  nlinarith

private lemma k3_expand_alg (c r0 r1 r2 r3 r4 r5 r6 r7 : ℝ)
    (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) (h3 : r3 ≠ 0) (h4 : r4 ≠ 0) (h5 : r5 ≠ 0) (h6 : r6 ≠ 0) :
    ((r0 * r2 - c ^ 2) / (r1 * r2) + r3 / r2) *
    ((r2 * r4 - c ^ 2) / (r3 * r4) + r5 / r4) *
    ((r4 * r6 - c ^ 2) / (r5 * r6) + r7 / r6) -
    ((r0 * r2 - c ^ 2) / (r1 * r2) + r3 / r2) -
    ((r4 * r6 - c ^ 2) / (r5 * r6) + r7 / r6) =
      (r0 * r2 - c ^ 2) / (r1 * r2) * ((r2 * r4 - c ^ 2) / (r3 * r4)) * ((r4 * r6 - c ^ 2) / (r5 * r6)) +
      (r0 * r2 - c ^ 2) / (r1 * r2) * ((r2 * r4 - c ^ 2) / (r3 * r4)) * (r7 / r6) +
      (r0 * r2 - c ^ 2) / (r1 * r2) * ((r5 * r7 - c ^ 2) / (r4 * r6)) +
      (r3 * r5 * r7 - c ^ 2 * r7 - c ^ 2 * r3) / (r2 * r4 * r6) -
      c ^ 2 / (r2 * r5) + c ^ 4 / (r2 * r4 * r5 * r6) := by
  field_simp [h1, h2, h3, h4, h5, h6]
  ring

private lemma k3_lb_alg (c r0 r1 r2 r3 r4 r5 r6 r7 : ℝ)
    (ha_pos : 0 < 1 - c ^ 2) (h2c2_pos : 0 < 2 * c ^ 2 - 1)
    (h0 : 1 ≤ r0) (h1 : 1 ≤ r1) (h2 : 1 ≤ r2) (h3 : 1 ≤ r3)
    (h4 : 1 ≤ r4) (h5 : 1 ≤ r5) (h6 : 1 ≤ r6) (h7 : 1 ≤ r7) :
    let a := 1 - c ^ 2
    let u0 := (r0 * r2 - c ^ 2) / (r1 * r2)
    let u2 := (r2 * r4 - c ^ 2) / (r3 * r4)
    let u4 := (r4 * r6 - c ^ 2) / (r5 * r6)
    let v0 := r3 / r2
    let v2 := r5 / r4
    let v4 := r7 / r6
    a ^ 3 * (r0 * r2 * r4 / (r1 * r3 * r5)) +
    a ^ 2 * (r0 * r2 * r7 / (r1 * r3 * r6)) +
    a ^ 2 * (r0 * r5 * r7 / (r1 * r4 * r6)) -
    (2 * c ^ 2 - 1) * (r1 * r3 * r5 / (r2 * r4 * r6)) -
    c ^ 2 / (r2 * r5) + c ^ 4 / (r2 * r4 * r5 * r6) ≤
      (u0 + v0) * (u2 + v2) * (u4 + v4) - (u0 + v0) - (u4 + v4) := by
  dsimp only
  have p0 : 0 < r0 := by linarith
  have p1 : 0 < r1 := by linarith
  have p2 : 0 < r2 := by linarith
  have p3 : 0 < r3 := by linarith
  have p4 : 0 < r4 := by linarith
  have p5 : 0 < r5 := by linarith
  have p6 : 0 < r6 := by linarith
  have p7 : 0 < r7 := by linarith
  rw [k3_expand_alg c r0 r1 r2 r3 r4 r5 r6 r7 p1.ne' p2.ne' p3.ne' p4.ne' p5.ne' p6.ne']
  have u_lb {x y z : ℝ} (hx : 1 ≤ x) (hy : 0 < y) (hz : 1 ≤ z) :
      (1 - c ^ 2) * (x / y) ≤ (x * z - c ^ 2) / (y * z) := by
    have hxz : 1 ≤ x * z := by nlinarith
    have hnum : (1 - c ^ 2) * (x * z) ≤ x * z - c ^ 2 := by nlinarith [sq_nonneg c]
    have hdiv := div_le_div_of_nonneg_right hnum (mul_pos hy (by linarith : 0 < z)).le
    have heq : (1 - c ^ 2) * (x * z) / (y * z) = (1 - c ^ 2) * (x / y) := by
      field_simp [hy.ne', (show 0 < z by linarith).ne']
    linarith
  have b0 := u_lb h0 p1 h2
  have b2 := u_lb h2 p3 h4
  have b4 := u_lb h4 p5 h6
  have bw2 : (1 - c ^ 2) * (r5 * r7 / (r4 * r6)) ≤ (r5 * r7 - c ^ 2) / (r4 * r6) := by
    have h57 : 1 ≤ r5 * r7 := by nlinarith
    have hnum : (1 - c ^ 2) * (r5 * r7) ≤ r5 * r7 - c ^ 2 := by nlinarith [sq_nonneg c]
    have hdiv := div_le_div_of_nonneg_right hnum (mul_pos p4 p6).le
    have heq : (1 - c ^ 2) * (r5 * r7) / (r4 * r6) = (1 - c ^ 2) * (r5 * r7 / (r4 * r6)) := by ring
    linarith
  have q0 : 0 ≤ (1 - c ^ 2) * (r0 / r1) := mul_nonneg ha_pos.le (div_nonneg p0.le p1.le)
  have q2 : 0 ≤ (1 - c ^ 2) * (r2 / r3) := mul_nonneg ha_pos.le (div_nonneg p2.le p3.le)
  have q4 : 0 ≤ (1 - c ^ 2) * (r4 / r5) := mul_nonneg ha_pos.le (div_nonneg p4.le p5.le)
  have qw : 0 ≤ (1 - c ^ 2) * (r5 * r7 / (r4 * r6)) :=
    mul_nonneg ha_pos.le (div_nonneg (mul_nonneg p5.le p7.le) (mul_nonneg p4.le p6.le))
  have m02 := mul_le_mul b0 b2 q2 (q0.trans b0)
  have t1 : (1 - c ^ 2) ^ 3 * (r0 * r2 * r4 / (r1 * r3 * r5)) ≤
      (r0 * r2 - c ^ 2) / (r1 * r2) * ((r2 * r4 - c ^ 2) / (r3 * r4)) * ((r4 * r6 - c ^ 2) / (r5 * r6)) := by
    have m := mul_le_mul m02 b4 q4 (mul_nonneg (q0.trans b0) (q2.trans b2))
    have heq : (1 - c ^ 2) * (r0 / r1) * ((1 - c ^ 2) * (r2 / r3)) * ((1 - c ^ 2) * (r4 / r5)) =
        (1 - c ^ 2) ^ 3 * (r0 * r2 * r4 / (r1 * r3 * r5)) := by field_simp [p1.ne', p3.ne', p5.ne']
    linarith
  have t2 : (1 - c ^ 2) ^ 2 * (r0 * r2 * r7 / (r1 * r3 * r6)) ≤
      (r0 * r2 - c ^ 2) / (r1 * r2) * ((r2 * r4 - c ^ 2) / (r3 * r4)) * (r7 / r6) := by
    have m := mul_le_mul_of_nonneg_right m02 (div_nonneg p7.le p6.le)
    have heq : (1 - c ^ 2) * (r0 / r1) * ((1 - c ^ 2) * (r2 / r3)) * (r7 / r6) =
        (1 - c ^ 2) ^ 2 * (r0 * r2 * r7 / (r1 * r3 * r6)) := by field_simp [p1.ne', p3.ne', p6.ne']
    linarith
  have t3 : (1 - c ^ 2) ^ 2 * (r0 * r5 * r7 / (r1 * r4 * r6)) ≤
      (r0 * r2 - c ^ 2) / (r1 * r2) * ((r5 * r7 - c ^ 2) / (r4 * r6)) := by
    have m := mul_le_mul b0 bw2 qw (q0.trans b0)
    have heq : (1 - c ^ 2) * (r0 / r1) * ((1 - c ^ 2) * (r5 * r7 / (r4 * r6))) =
        (1 - c ^ 2) ^ 2 * (r0 * r5 * r7 / (r1 * r4 * r6)) := by field_simp [p1.ne', p4.ne', p6.ne']
    linarith
  have t4 : -(2 * c ^ 2 - 1) * (r1 * r3 * r5 / (r2 * r4 * r6)) ≤
      (r3 * r5 * r7 - c ^ 2 * r7 - c ^ 2 * r3) / (r2 * r4 * r6) := by
    have h35 : 1 ≤ r3 * r5 := by nlinarith only [h3, h5]
    have h57 : 1 ≤ r5 * r7 := by nlinarith only [h5, h7]
    have h15 : 1 ≤ r1 * r5 := by nlinarith only [h1, h5]
    have hA : 0 ≤ c ^ 2 * r7 * (r3 * r5 - 1) := mul_nonneg (mul_nonneg (sq_nonneg c) p7.le) (by linarith only [h35])
    have hB : 0 ≤ (1 - c ^ 2) * r3 * (r5 * r7 - 1) := mul_nonneg (mul_nonneg ha_pos.le p3.le) (by linarith only [h57])
    have hnum1 : -(2 * c ^ 2 - 1) * r3 ≤ r3 * r5 * r7 - c ^ 2 * r7 - c ^ 2 * r3 := by linarith only [hA, hB]
    have hnum2 : -(2 * c ^ 2 - 1) * (r1 * r3 * r5) ≤ -(2 * c ^ 2 - 1) * r3 := by
      have hle : r3 ≤ r1 * r3 * r5 := by nlinarith only [h15, p3]
      nlinarith only [hle, h2c2_pos]
    have hdiv := div_le_div_of_nonneg_right (hnum2.trans hnum1) (mul_pos (mul_pos p2 p4) p6).le
    have heq : -(2 * c ^ 2 - 1) * (r1 * r3 * r5) / (r2 * r4 * r6) =
        -(2 * c ^ 2 - 1) * (r1 * r3 * r5 / (r2 * r4 * r6)) := by ring
    linarith only [hdiv, heq]
  linarith only [t1, t2, t3, t4]

private lemma thirteen_ineq (c T : ℝ)
    (hc_lo : 177 / 250 ≤ c) (hc_hi : c ≤ 71 / 100)
    (hroot : c ^ 6 - c ^ 5 - 5 * c ^ 4 + 4 * c ^ 3 + 6 * c ^ 2 - 3 * c - 1 = 0)
    (hcT : c * T = 1)
    (r : Fin 13 → ℝ) (hr_ge : ∀ i, 1 ≤ r i)
    (hmain : ∀ i : Fin 13,
      let u (j : Fin 13) := (r j * r (j + 2) - c ^ 2) / (r (j + 1) * r (j + 2))
      let v (j : Fin 13) := r (j + 3) / r (j + 2)
      let K (j : Fin 13) := u j + v j
      let H (j : Fin 13) := T * (r j * r (j + 2) - c ^ 2) / r (j + 1)
      K i * K (i + 2) * K (i + 4) - K i - K (i + 4) +
        H (i + 8) * H (i + 10) / (T * r (i + 10)) = 1 / (T * r (i + 10))) :
    ∀ i : Fin 13, r i = 1 := by
  have hc_pos : 0 < c := by linarith
  have hT_pos : 0 < T := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hc_pos.le h
    linarith [hcT]
  let a : ℝ := 1 - c ^ 2
  have ha_pos : 0 < a := by dsimp [a]; nlinarith
  have h2c2_pos : 0 < 2 * c ^ 2 - 1 := by nlinarith
  have ha3_rem_pos : 0 < a ^ 3 - (2 * c ^ 2 - 1) := by
    have hc2_hi : c ^ 2 ≤ (71 / 100 : ℝ) ^ 2 := by nlinarith
    have ha_lo : 1 - (71 / 100 : ℝ) ^ 2 ≤ a := by dsimp [a]; linarith
    have ha2_lo : (1 - (71 / 100 : ℝ) ^ 2) ^ 2 ≤ a ^ 2 := by nlinarith
    have ha3_lo : (1 - (71 / 100 : ℝ) ^ 2) ^ 3 ≤ a ^ 3 := by nlinarith
    nlinarith
  have hcoef_pos : 0 < c ^ 2 + c - 4 * c ^ 4 := by
    have hc2_lo : (177 / 250 : ℝ) ^ 2 ≤ c ^ 2 := by nlinarith
    have hc2_hi : c ^ 2 ≤ (71 / 100 : ℝ) ^ 2 := by nlinarith
    have hc4_hi : c ^ 4 ≤ (71 / 100 : ℝ) ^ 4 := by nlinarith
    nlinarith
  have hr_pos (i : Fin 13) : 0 < r i := lt_of_lt_of_le zero_lt_one (hr_ge i)
  let u (j : Fin 13) : ℝ := (r j * r (j + 2) - c ^ 2) / (r (j + 1) * r (j + 2))
  let v (j : Fin 13) : ℝ := r (j + 3) / r (j + 2)
  let ww (j : Fin 13) : ℝ := (r (j + 3) * r (j + 5) - c ^ 2) / (r (j + 2) * r (j + 4))
  let K (j : Fin 13) : ℝ := u j + v j
  let H (j : Fin 13) : ℝ := T * (r j * r (j + 2) - c ^ 2) / r (j + 1)
  have hH_lb (i : Fin 13) : T * a * (r i * r (i + 2) / r (i + 1)) ≤ H i := by
    dsimp only [H]
    have hprod_ge : 1 ≤ r i * r (i + 2) := by nlinarith [hr_ge i, hr_ge (i + 2)]
    have hcore : 0 ≤ c ^ 2 * (r i * r (i + 2) - 1) := mul_nonneg (sq_nonneg c) (by linarith)
    have hnum : T * a * (r i * r (i + 2)) ≤ T * (r i * r (i + 2) - c ^ 2) := by
      dsimp [a]; nlinarith [hT_pos, hcore]
    have hdiv := div_le_div_of_nonneg_right hnum (hr_pos (i + 1)).le
    have heq : T * a * (r i * r (i + 2)) / r (i + 1) = T * a * (r i * r (i + 2) / r (i + 1)) := by ring
    linarith
  have hH_pos (i : Fin 13) : 0 < H i :=
    lt_of_lt_of_le (mul_pos (mul_pos hT_pos ha_pos) (div_pos (mul_pos (hr_pos _) (hr_pos _)) (hr_pos _)))
      (hH_lb i)
  have hK3_lb (i : Fin 13) :
      a ^ 3 * (r i * r (i + 2) * r (i + 4) / (r (i + 1) * r (i + 3) * r (i + 5))) +
      a ^ 2 * (r i * r (i + 2) * r (i + 7) / (r (i + 1) * r (i + 3) * r (i + 6))) +
      a ^ 2 * (r i * r (i + 5) * r (i + 7) / (r (i + 1) * r (i + 4) * r (i + 6))) -
      (2 * c ^ 2 - 1) * (r (i + 1) * r (i + 3) * r (i + 5) / (r (i + 2) * r (i + 4) * r (i + 6))) -
      c ^ 2 / (r (i + 2) * r (i + 5)) +
      c ^ 4 / (r (i + 2) * r (i + 4) * r (i + 5) * r (i + 6)) ≤
        K i * K (i + 2) * K (i + 4) - K i - K (i + 4) := by
    have e21 : (i + 2 : Fin 13) + 1 = i + 3 := by rw [add_assoc]; rfl
    have e22 : (i + 2 : Fin 13) + 2 = i + 4 := by rw [add_assoc]; rfl
    have e23 : (i + 2 : Fin 13) + 3 = i + 5 := by rw [add_assoc]; rfl
    have e41 : (i + 4 : Fin 13) + 1 = i + 5 := by rw [add_assoc]; rfl
    have e42 : (i + 4 : Fin 13) + 2 = i + 6 := by rw [add_assoc]; rfl
    have e43 : (i + 4 : Fin 13) + 3 = i + 7 := by rw [add_assoc]; rfl
    dsimp only [K, u, v, a]
    rw [e21, e22, e23, e41, e42, e43]
    exact k3_lb_alg c (r i) (r (i + 1)) (r (i + 2)) (r (i + 3)) (r (i + 4)) (r (i + 5))
      (r (i + 6)) (r (i + 7)) ha_pos h2c2_pos (hr_ge _) (hr_ge _) (hr_ge _) (hr_ge _)
      (hr_ge _) (hr_ge _) (hr_ge _) (hr_ge _)

  have hHH_lb (i : Fin 13) :
      T * a ^ 2 * (r i * r (i + 2) * r (i + 4) / (r (i + 1) * r (i + 3))) ≤
        H i * H (i + 2) / (T * r (i + 2)) := by
    have e21 : (i + 2 : Fin 13) + 1 = i + 3 := by rw [add_assoc]; rfl
    have e22 : (i + 2 : Fin 13) + 2 = i + 4 := by rw [add_assoc]; rfl
    have h1 := hH_lb i
    have h2 := hH_lb (i + 2); rw [e21, e22] at h2
    have h2p : 0 < T * a * (r (i + 2) * r (i + 4) / r (i + 3)) :=
      mul_pos (mul_pos hT_pos ha_pos) (div_pos (mul_pos (hr_pos _) (hr_pos _)) (hr_pos _))
    have hmul := mul_le_mul h1 h2 h2p.le (hH_pos i).le
    have hdiv := div_le_div_of_nonneg_right hmul (mul_pos hT_pos (hr_pos (i + 2))).le
    have heq : T * a * (r i * r (i + 2) / r (i + 1)) *
        (T * a * (r (i + 2) * r (i + 4) / r (i + 3))) / (T * r (i + 2)) =
        T * a ^ 2 * (r i * r (i + 2) * r (i + 4) / (r (i + 1) * r (i + 3))) := by
      field_simp [hT_pos.ne', (hr_pos _).ne']
    linarith

  have hP_pos : 0 < ∏ i : Fin 13, r i := Finset.prod_pos (fun i _ => hr_pos i)
  have hP_ge : 1 ≤ ∏ i : Fin 13, r i := Finset.one_le_prod (fun i _ => hr_ge i)
  have hS0 : (13 : ℝ) ≤ ∑ i : Fin 13, r i * r (i + 2) * r (i + 4) / (r (i + 1) * r (i + 3) * r (i + 5)) := by
    apply fin13_sum_ge_of_prod_ge_one
    · intro i
      exact div_pos (mul_pos (mul_pos (hr_pos _) (hr_pos _)) (hr_pos _))
        (mul_pos (mul_pos (hr_pos _) (hr_pos _)) (hr_pos _))
    · simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, fin13_prod_shift]
      rw [div_self (mul_pos (mul_pos hP_pos hP_pos) hP_pos).ne']
  have hS1 : (13 : ℝ) ≤ ∑ i : Fin 13, r i * r (i + 2) * r (i + 7) / (r (i + 1) * r (i + 3) * r (i + 6)) := by
    apply fin13_sum_ge_of_prod_ge_one
    · intro i
      exact div_pos (mul_pos (mul_pos (hr_pos _) (hr_pos _)) (hr_pos _))
        (mul_pos (mul_pos (hr_pos _) (hr_pos _)) (hr_pos _))
    · simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, fin13_prod_shift]
      rw [div_self (mul_pos (mul_pos hP_pos hP_pos) hP_pos).ne']
  have hS2 : (13 : ℝ) ≤ ∑ i : Fin 13, r i * r (i + 5) * r (i + 7) / (r (i + 1) * r (i + 4) * r (i + 6)) := by
    apply fin13_sum_ge_of_prod_ge_one
    · intro i
      exact div_pos (mul_pos (mul_pos (hr_pos _) (hr_pos _)) (hr_pos _))
        (mul_pos (mul_pos (hr_pos _) (hr_pos _)) (hr_pos _))
    · simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, fin13_prod_shift]
      rw [div_self (mul_pos (mul_pos hP_pos hP_pos) hP_pos).ne']
  have hS4 : (13 : ℝ) ≤ ∑ i : Fin 13, r i * r (i + 2) * r (i + 4) / (r (i + 1) * r (i + 3)) := by
    apply fin13_sum_ge_of_prod_ge_one
    · intro i
      exact div_pos (mul_pos (mul_pos (hr_pos _) (hr_pos _)) (hr_pos _))
        (mul_pos (hr_pos _) (hr_pos _))
    · simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, fin13_prod_shift]
      have heq : (∏ i : Fin 13, r i) * (∏ i : Fin 13, r i) * (∏ i : Fin 13, r i) /
          ((∏ i : Fin 13, r i) * (∏ i : Fin 13, r i)) = ∏ i : Fin 13, r i := by
        field_simp [hP_pos.ne']
      rw [heq]; exact hP_ge

  let z (i : Fin 13) : ℝ := (r i)⁻¹
  have hz_pos (i : Fin 13) : 0 < z i := inv_pos.mpr (hr_pos i)
  have hz_le (i : Fin 13) : z i ≤ 1 := inv_le_one_of_one_le₀ (hr_ge i)
  have hZ4 : ∑ i : Fin 13, (z (i + 2) + z (i + 4) + z (i + 5) + z (i + 6) - 3) ≤
      ∑ i : Fin 13, (1 / (r (i + 2) * r (i + 4) * r (i + 5) * r (i + 6))) := by
    apply Finset.sum_le_sum; intro i _
    have h4 := prod_four_ge_sum_sub_three
      (hz_pos (i + 2)).le (hz_le (i + 2)) (hz_pos (i + 4)).le (hz_le (i + 4))
      (hz_pos (i + 5)).le (hz_le (i + 5)) (hz_pos (i + 6)).le (hz_le (i + 6))
    have heq : z (i + 2) * z (i + 4) * z (i + 5) * z (i + 6) =
        1 / (r (i + 2) * r (i + 4) * r (i + 5) * r (i + 6)) := by
      dsimp [z]; field_simp [(hr_pos _).ne']
    linarith
  have hZ4' : 4 * (∑ i : Fin 13, z i) - 39 ≤
      ∑ i : Fin 13, (1 / (r (i + 2) * r (i + 4) * r (i + 5) * r (i + 6))) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, fin13_sum_shift,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hZ4
    linarith
  have hZ2 : ∑ i : Fin 13, (1 / (r (i + 2) * r (i + 5))) ≤ ∑ i : Fin 13, z i := by
    rw [← fin13_sum_shift z 2]
    apply Finset.sum_le_sum; intro i _
    have hle : z (i + 2) * z (i + 5) ≤ z (i + 2) := by nlinarith [hz_pos (i + 2), hz_le (i + 5)]
    have heq : 1 / (r (i + 2) * r (i + 5)) = z (i + 2) * z (i + 5) := by
      dsimp [z]; field_simp [(hr_pos _).ne']
    linarith

  have hsum_id :
      (∑ i : Fin 13, (K i * K (i + 2) * K (i + 4) - K i - K (i + 4))) +
      (∑ i : Fin 13, (H i * H (i + 2) / (T * r (i + 2)))) =
      c * ∑ i : Fin 13, z i := by
    have h0 : ∑ i : Fin 13, (K i * K (i + 2) * K (i + 4) - K i - K (i + 4) +
        H (i + 8) * H (i + 10) / (T * r (i + 10))) = ∑ i : Fin 13, (1 / (T * r (i + 10))) :=
      Finset.sum_congr rfl (fun i _ => hmain i)
    rw [Finset.sum_add_distrib] at h0
    have hsh1 : ∑ i : Fin 13, H (i + 8) * H (i + 10) / (T * r (i + 10)) =
        ∑ i : Fin 13, H i * H (i + 2) / (T * r (i + 2)) := by
      have := fin13_sum_shift (fun j => H j * H (j + 2) / (T * r (j + 2))) 8
      simpa only [add_assoc, Fin.reduceAdd] using this
    have hsh2 : ∑ i : Fin 13, 1 / (T * r (i + 10)) = c * ∑ i : Fin 13, z i := by
      rw [fin13_sum_shift (fun j => 1 / (T * r j)) 10, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; dsimp [z]
      field_simp [hT_pos.ne', (hr_pos i).ne']; linarith [hcT]
    rw [hsh1, hsh2] at h0
    exact h0

  have hsum_K3 :
      13 * (a ^ 3 - (2 * c ^ 2 - 1) + 2 * a ^ 2) - c ^ 2 * (∑ i : Fin 13, z i) +
        c ^ 4 * (4 * (∑ i : Fin 13, z i) - 39) ≤
        ∑ i : Fin 13, (K i * K (i + 2) * K (i + 4) - K i - K (i + 4)) := by
    simp only [Finset.sum_sub_distrib]
    have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hK3_lb i)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    have hsh0 : ∑ i : Fin 13, r (i + 1) * r (i + 3) * r (i + 5) /
        (r (i + 2) * r (i + 4) * r (i + 6)) =
        ∑ i : Fin 13, r i * r (i + 2) * r (i + 4) / (r (i + 1) * r (i + 3) * r (i + 5)) := by
      have := fin13_sum_shift
        (fun j => r j * r (j + 2) * r (j + 4) / (r (j + 1) * r (j + 3) * r (j + 5))) 1
      simpa only [add_assoc, Fin.reduceAdd] using this
    have hrew1 : ∑ i : Fin 13, c ^ 2 / (r (i + 2) * r (i + 5)) =
        c ^ 2 * ∑ i : Fin 13, 1 / (r (i + 2) * r (i + 5)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    have hrew2 : ∑ i : Fin 13, c ^ 4 / (r (i + 2) * r (i + 4) * r (i + 5) * r (i + 6)) =
        c ^ 4 * ∑ i : Fin 13, 1 / (r (i + 2) * r (i + 4) * r (i + 5) * r (i + 6)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hsh0, hrew1, hrew2] at h1
    have hc2_nn : 0 ≤ c ^ 2 := sq_nonneg c
    have hc4_nn : 0 ≤ c ^ 4 := by positivity
    have ha2_nn : 0 ≤ a ^ 2 := sq_nonneg a
    have m0 := mul_le_mul_of_nonneg_left hS0 ha3_rem_pos.le
    have m1 := mul_le_mul_of_nonneg_left hS1 ha2_nn
    have m2 := mul_le_mul_of_nonneg_left hS2 ha2_nn
    have mZ2 := mul_le_mul_of_nonneg_left hZ2 hc2_nn
    have mZ4 := mul_le_mul_of_nonneg_left hZ4' hc4_nn
    linarith only [h1, m0, m1, m2, mZ2, mZ4]

  have hsum_HH : 13 * (T * a ^ 2) ≤ ∑ i : Fin 13, H i * H (i + 2) / (T * r (i + 2)) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hHH_lb i)
    rw [← Finset.mul_sum] at h1
    have hTa2 : 0 ≤ T * a ^ 2 := mul_nonneg hT_pos.le (sq_nonneg a)
    nlinarith [h1, hS4, hTa2]

  have halg : a ^ 3 - (2 * c ^ 2 - 1) + 2 * a ^ 2 + T * a ^ 2 + c ^ 4 - c ^ 2 - c = 0 := by
    have h1 : c * (a ^ 3 - (2 * c ^ 2 - 1) + 2 * a ^ 2 + T * a ^ 2 + c ^ 4 - c ^ 2 - c) = 0 := by
      dsimp [a]
      linear_combination (1 - 2 * c ^ 2 + c ^ 4) * hcT + (-1 - c) * hroot
    exact (mul_eq_zero.mp h1).resolve_left hc_pos.ne'

  have hsum_diff : ∑ i : Fin 13, (1 - z i) = 0 := by
    have hcomb : (c ^ 2 + c - 4 * c ^ 4) * (13 - ∑ i : Fin 13, z i) ≤ 0 := by
      have htot : 13 * (a ^ 3 - (2 * c ^ 2 - 1) + 2 * a ^ 2 + T * a ^ 2) -
          c ^ 2 * (∑ i : Fin 13, z i) + c ^ 4 * (4 * (∑ i : Fin 13, z i) - 39) ≤
          c * ∑ i : Fin 13, z i := by linarith [hsum_K3, hsum_HH, hsum_id]
      linarith [htot, halg]
    have hle : 13 - ∑ i : Fin 13, z i ≤ 0 := by nlinarith [hcomb, hcoef_pos]
    have hge : 0 ≤ ∑ i : Fin 13, (1 - z i) :=
      Finset.sum_nonneg (fun i _ => by linarith [hz_le i])
    have heq : ∑ i : Fin 13, (1 - z i) = 13 - ∑ i : Fin 13, z i := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    linarith

  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by linarith [hz_le i])).mp hsum_diff
  intro i
  have hzi : 1 - z i = 0 := hzero i (Finset.mem_univ i)
  have hinv : (r i)⁻¹ = 1 := by dsimp [z] at hzi; linarith
  calc r i = ((r i)⁻¹)⁻¹ := (inv_inv _).symm
    _ = 1⁻¹ := by rw [hinv]
    _ = 1 := inv_one

private lemma thirteen_rigidity (c T : ℝ)
    (hc_lo : 177 / 250 ≤ c) (hc_hi : c ≤ 71 / 100)
    (hroot : c ^ 6 - c ^ 5 - 5 * c ^ 4 + 4 * c ^ 3 + 6 * c ^ 2 - 3 * c - 1 = 0)
    (hcT : c * T = 1)
    (w : ℕ → ℝ × ℝ)
    (anti : ∀ k, w (k + 13) = -w k)
    (near : ∀ k, (w k).1 * (w (k + 2)).2 - (w k).2 * (w (k + 2)).1 = 1)
    (lower : ∀ k, T ≤ (w k).1 * (w (k + 1)).2 - (w k).2 * (w (k + 1)).1) :
    ∀ k, (w k).1 * (w (k + 1)).2 - (w k).2 * (w (k + 1)).1 = T := by
  let det (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1
  have det_quad (a b c' d : ℝ × ℝ) :
      det a c' * det b d = det a b * det c' d + det a d * det b c' := by
    unfold det; ring
  have det_neg_left (a b : ℝ × ℝ) : det (-a) b = -det a b := by
    unfold det; simp; ring
  have det_neg_right (a b : ℝ × ℝ) : det a (-b) = -det a b := by
    unfold det; simp; ring
  have det_flip (a b : ℝ × ℝ) : det a b = -det b a := by
    unfold det; ring
  have det_per (m k : ℕ) : det (w (k + 13)) (w (k + 13 + m)) = det (w k) (w (k + m)) := by
    have h1 : k + 13 + m = k + m + 13 := by omega
    rw [h1, anti k, anti (k + m), det_neg_left, det_neg_right, neg_neg]
  have det_mod (m k : ℕ) : det (w (k % 13)) (w (k % 13 + m)) = det (w k) (w (k + m)) := by
    have hstep (q r : ℕ) : det (w (r + 13 * q)) (w (r + 13 * q + m)) = det (w r) (w (r + m)) := by
      induction q with
      | zero => simp
      | succ q ih =>
        have e1 : r + 13 * (q + 1) = r + 13 * q + 13 := by omega
        rw [e1, det_per m (r + 13 * q), ih]
    have e := hstep (k / 13) (k % 13)
    have h2 : k % 13 + 13 * (k / 13) = k := by omega
    rw [h2] at e; exact e.symm
  have hc_pos : 0 < c := by linarith
  have hT_pos : 0 < T := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hc_pos.le h
    linarith [hcT]
  let t (i : Fin 13) : ℝ := det (w i.val) (w (i.val + 1))
  let H (i : Fin 13) : ℝ := -det (w i.val) (w (i.val + 3))
  let K (i : Fin 13) : ℝ := -det (w i.val) (w (i.val + 4))
  let L (i : Fin 13) : ℝ := -det (w i.val) (w (i.val + 5))
  let M (i : Fin 13) : ℝ := det (w i.val) (w (i.val + 6))
  let r (i : Fin 13) : ℝ := t i / T
  have t_nat (k : ℕ) : det (w k) (w (k + 1)) = t ⟨k % 13, Nat.mod_lt _ (by decide)⟩ := by
    dsimp [t]; exact (det_mod 1 k).symm
  have H_nat (k : ℕ) : -det (w k) (w (k + 3)) = H ⟨k % 13, Nat.mod_lt _ (by decide)⟩ := by
    dsimp [H]; rw [det_mod 3 k]
  have K_nat (k : ℕ) : -det (w k) (w (k + 4)) = K ⟨k % 13, Nat.mod_lt _ (by decide)⟩ := by
    dsimp [K]; rw [det_mod 4 k]
  have L_nat (k : ℕ) : -det (w k) (w (k + 5)) = L ⟨k % 13, Nat.mod_lt _ (by decide)⟩ := by
    dsimp [L]; rw [det_mod 5 k]
  have M_nat (k : ℕ) : det (w k) (w (k + 6)) = M ⟨k % 13, Nat.mod_lt _ (by decide)⟩ := by
    dsimp [M]; exact (det_mod 6 k).symm
  have fadd1 (i : Fin 13) : (⟨(i.val + 1) % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) = i + 1 := by
    ext; simp [Fin.val_add]
  have fadd2 (i : Fin 13) : (⟨(i.val + 2) % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) = i + 2 := by
    ext; simp [Fin.val_add]
  have fadd3 (i : Fin 13) : (⟨(i.val + 3) % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) = i + 3 := by
    ext; simp [Fin.val_add]
  have fadd8 (i : Fin 13) : (⟨(i.val + 8) % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) = i + 8 := by
    ext; simp [Fin.val_add]
  have ht_ge (i : Fin 13) : T ≤ t i := lower i.val
  have ht_pos (i : Fin 13) : 0 < t i := hT_pos.trans_le (ht_ge i)
  have hr_ge (i : Fin 13) : 1 ≤ r i := (one_le_div hT_pos).mpr (ht_ge i)
  have hr_pos (i : Fin 13) : 0 < r i := lt_of_lt_of_le zero_lt_one (hr_ge i)
  have ht_eq (i : Fin 13) : t i = T * r i := by dsimp [r]; field_simp [hT_pos.ne']
  have P1 (i : Fin 13) : H i * t (i + 1) = t i * t (i + 2) - 1 := by
    have e := det_quad (w i.val) (w (i.val + 1)) (w (i.val + 2)) (w (i.val + 3))
    have h1 : det (w i.val) (w (i.val + 2)) = 1 := near i.val
    have h2 : det (w (i.val + 1)) (w (i.val + 3)) = 1 := near (i.val + 1)
    have h3 : det (w (i.val + 1)) (w (i.val + 2)) = t (i + 1) := by rw [t_nat, fadd1]
    have h4 : det (w (i.val + 2)) (w (i.val + 3)) = t (i + 2) := by rw [t_nat, fadd2]
    rw [h1, h2, h3, h4] at e; dsimp [t, H] at e ⊢; linarith
  have P2 (i : Fin 13) : K i * t (i + 2) = H i + t (i + 3) := by
    have e := det_quad (w i.val) (w (i.val + 2)) (w (i.val + 3)) (w (i.val + 4))
    have h1 : det (w i.val) (w (i.val + 2)) = 1 := near i.val
    have h2 : det (w (i.val + 2)) (w (i.val + 4)) = 1 := near (i.val + 2)
    have h3 : det (w (i.val + 2)) (w (i.val + 3)) = t (i + 2) := by rw [t_nat, fadd2]
    have h4 : det (w (i.val + 3)) (w (i.val + 4)) = t (i + 3) := by rw [t_nat, fadd3]
    rw [h1, h2, h3, h4] at e; dsimp [H, K] at e ⊢; linarith
  have P3 (i : Fin 13) : H i * H (i + 2) = 1 - L i * t (i + 2) := by
    have e := det_quad (w i.val) (w (i.val + 2)) (w (i.val + 3)) (w (i.val + 5))
    have h1 : det (w i.val) (w (i.val + 2)) = 1 := near i.val
    have h2 : det (w (i.val + 3)) (w (i.val + 5)) = 1 := near (i.val + 3)
    have h3 : det (w (i.val + 2)) (w (i.val + 5)) = -H (i + 2) := by
      have hh := H_nat (i.val + 2); rw [fadd2] at hh; linarith
    have h4 : det (w (i.val + 2)) (w (i.val + 3)) = t (i + 2) := by rw [t_nat, fadd2]
    rw [h1, h2, h3, h4] at e; dsimp [H, L] at e ⊢; linarith
  have P4 (i : Fin 13) : M i = K i * K (i + 2) - 1 := by
    have e := det_quad (w i.val) (w (i.val + 2)) (w (i.val + 4)) (w (i.val + 6))
    have h1 : det (w i.val) (w (i.val + 2)) = 1 := near i.val
    have h2 : det (w (i.val + 4)) (w (i.val + 6)) = 1 := near (i.val + 4)
    have h3 : det (w (i.val + 2)) (w (i.val + 4)) = 1 := near (i.val + 2)
    have h4 : det (w (i.val + 2)) (w (i.val + 6)) = -K (i + 2) := by
      have hk := K_nat (i.val + 2); rw [fadd2] at hk; linarith
    rw [h1, h2, h3, h4] at e; dsimp [K, M] at e ⊢; linarith
  have P5 (i : Fin 13) : M i * M (i + 2) = 1 + L (i + 8) * K (i + 2) := by
    have e := det_quad (w i.val) (w (i.val + 2)) (w (i.val + 6)) (w (i.val + 8))
    have h1 : det (w i.val) (w (i.val + 2)) = 1 := near i.val
    have h2 : det (w (i.val + 6)) (w (i.val + 8)) = 1 := near (i.val + 6)
    have h3 : det (w (i.val + 2)) (w (i.val + 8)) = M (i + 2) := by rw [M_nat, fadd2]
    have h4 : det (w (i.val + 2)) (w (i.val + 6)) = -K (i + 2) := by
      have hk := K_nat (i.val + 2); rw [fadd2] at hk; linarith
    have h5 : det (w i.val) (w (i.val + 8)) = -L (i + 8) := by
      have hl := L_nat (i.val + 8); rw [fadd8] at hl
      have ha' : w (i.val + 8 + 5) = -w i.val := by
        have h13 : i.val + 8 + 5 = i.val + 13 := by omega
        rw [h13]; exact anti i.val
      rw [ha', det_neg_right, det_flip] at hl; linarith
    rw [h1, h2, h3, h4, h5] at e; dsimp [M] at e ⊢; linarith
  have hT2c2 : T * T * c ^ 2 = 1 := by
    calc T * T * c ^ 2 = (c * T) * (c * T) := by ring
      _ = 1 * 1 := by rw [hcT]
      _ = 1 := one_mul 1
  have hH_eq (i : Fin 13) : H i = T * (r i * r (i + 2) - c ^ 2) / r (i + 1) := by
    have h1 := P1 i
    rw [ht_eq i, ht_eq (i + 1), ht_eq (i + 2)] at h1
    have hmul : T * (H i * r (i + 1) - T * (r i * r (i + 2) - c ^ 2)) = 0 := by
      linear_combination h1 + hT2c2
    have h0 := (mul_eq_zero.mp hmul).resolve_left hT_pos.ne'
    field_simp [(hr_pos (i + 1)).ne']; linarith
  have hK_eq (i : Fin 13) :
      K i = (r i * r (i + 2) - c ^ 2) / (r (i + 1) * r (i + 2)) + r (i + 3) / r (i + 2) := by
    have h2 := P2 i
    rw [hH_eq i, ht_eq (i + 2), ht_eq (i + 3)] at h2
    field_simp [hT_pos.ne', (hr_pos (i + 1)).ne', (hr_pos (i + 2)).ne'] at h2 ⊢
    nlinarith [hT_pos, h2]
  have hK_pos (i : Fin 13) : 0 < K i := by
    rw [hK_eq i]
    have h1 : 0 < r i * r (i + 2) - c ^ 2 := by nlinarith [hr_ge i, hr_ge (i + 2)]
    exact add_pos (div_pos h1 (mul_pos (hr_pos _) (hr_pos _))) (div_pos (hr_pos _) (hr_pos _))
  have hmain (i : Fin 13) :
      let u (j : Fin 13) := (r j * r (j + 2) - c ^ 2) / (r (j + 1) * r (j + 2))
      let v (j : Fin 13) := r (j + 3) / r (j + 2)
      let K' (j : Fin 13) := u j + v j
      let H' (j : Fin 13) := T * (r j * r (j + 2) - c ^ 2) / r (j + 1)
      K' i * K' (i + 2) * K' (i + 4) - K' i - K' (i + 4) +
        H' (i + 8) * H' (i + 10) / (T * r (i + 10)) = 1 / (T * r (i + 10)) := by
    dsimp only
    rw [← hK_eq i, ← hK_eq (i + 2), ← hK_eq (i + 4), ← hH_eq (i + 8), ← hH_eq (i + 10), ← ht_eq (i + 10)]
    have hm0 := P4 i
    have hm2 := P4 (i + 2)
    have h5 := P5 i
    have h3 := P3 (i + 8)
    have e22 : (i + 2 : Fin 13) + 2 = i + 4 := by rw [add_assoc]; rfl
    have e82 : (i + 8 : Fin 13) + 2 = i + 10 := by rw [add_assoc]; rfl
    rw [e22] at hm2
    rw [e82] at h3
    have hdivK : K i * K (i + 2) * K (i + 4) - K i - K (i + 4) = L (i + 8) := by
      have hmul : K (i + 2) * (K i * K (i + 2) * K (i + 4) - K i - K (i + 4) - L (i + 8)) = 0 := by
        linear_combination -(M (i + 2)) * hm0 - (K i * K (i + 2) - 1) * hm2 + h5
      have := (mul_eq_zero.mp hmul).resolve_left (hK_pos (i + 2)).ne'
      linarith
    rw [hdivK]
    field_simp [(ht_pos (i + 10)).ne']
    linarith [h3]
  have hr_one := thirteen_ineq c T hc_lo hc_hi hroot hcT r hr_ge hmain
  intro k
  have hk := t_nat k
  let idx : Fin 13 := ⟨k % 13, Nat.mod_lt _ (by decide)⟩
  change det (w k) (w (k + 1)) = T
  rw [hk, ht_eq idx, hr_one idx, mul_one]

private theorem thirteen_minimizers (A : Matrix (Fin 2) (Fin 13) ℝ) (ha : minimizesFarMaximum 6 A) :
    ∃ δ : ℝ, ∀ ij ∈ chordPairs 13 6, pluckerCoordinate A ij = δ := by
  let fc : ℝ → ℝ := fun c => c ^ 6 - c ^ 5 - 5 * c ^ 4 + 4 * c ^ 3 + 6 * c ^ 2 - 3 * c - 1
  have hfc_cont : ContinuousOn fc (Set.Icc (177 / 250 : ℝ) (71 / 100)) := by
    dsimp [fc]; fun_prop
  have hfc_val : (0 : ℝ) ∈ Set.Icc (fc (177 / 250)) (fc (71 / 100)) := by
    norm_num [fc]
  obtain ⟨c, hc_mem, hroot⟩ :=
    intermediate_value_Icc (show (177 / 250 : ℝ) ≤ 71 / 100 by norm_num) hfc_cont hfc_val
  change c ^ 6 - c ^ 5 - 5 * c ^ 4 + 4 * c ^ 3 + 6 * c ^ 2 - 3 * c - 1 = 0 at hroot
  let T : ℝ := c ^ 5 - c ^ 4 - 5 * c ^ 3 + 4 * c ^ 2 + 6 * c - 3
  have hcT : c * T = 1 := by dsimp [T]; linear_combination hroot

  let p1 : ℝ := 2 - c ^ 2
  let p2 : ℝ := 3 - 4 * c ^ 2 + c ^ 4
  let p3 : ℝ := 3 - 3 * c - 4 * c ^ 2 + 4 * c ^ 3 + c ^ 4 - c ^ 5
  let p4 : ℝ := 3 - 5 * c - 4 * c ^ 2 + 5 * c ^ 3 + c ^ 4 - c ^ 5
  let p5 : ℝ := 3 - 6 * c - 4 * c ^ 2 + 5 * c ^ 3 + c ^ 4 - c ^ 5
  let regular : Matrix (Fin 2) (Fin 13) ℝ :=
    ![![1, p1, p2, p3, p4, p5, p5, p4, p3, p2, p1, 1, 0],
      ![0, 1, p1, p2, p3, p4, p5, p5, p4, p3, p2, p1, 1]]
  have near_list : chordPairs 13 1 =
      {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10),
        (10, 11), (11, 12), (0, 12)} := by decide
  have far_list : chordPairs 13 6 =
      {(0, 6), (6, 12), (5, 12), (5, 11), (4, 11), (4, 10), (3, 10), (3, 9), (2, 9), (2, 8),
        (1, 8), (1, 7), (0, 7)} := by decide
  have reg_near (ij : Fin 13 × Fin 13) (h : ij ∈ chordPairs 13 1) :
      pluckerCoordinate regular ij = 1 := by
    rw [near_list] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1 : ℝ) * 1 - p1 * 0 = 1; ring
    · change p1 * p1 - p2 * 1 = 1; dsimp [p1, p2]; ring
    · change p2 * p2 - p3 * p1 = 1; dsimp [p1, p2, p3]
      linear_combination (-2 + c ^ 2) * hroot
    · change p3 * p3 - p4 * p2 = 1; dsimp [p2, p3, p4]
      linear_combination (1 - 3 * c ^ 2 + c ^ 4) * hroot
    · change p4 * p4 - p5 * p3 = 1; dsimp [p3, p4, p5]
      linear_combination (1 - c ^ 2) * hroot
    · change p5 * p5 - p5 * p4 = 1; dsimp [p4, p5]
      linear_combination 1 * hroot
    · change p5 * p5 - p4 * p5 = 1; dsimp [p4, p5]
      linear_combination 1 * hroot
    · change p4 * p4 - p3 * p5 = 1; dsimp [p3, p4, p5]
      linear_combination (1 - c ^ 2) * hroot
    · change p3 * p3 - p2 * p4 = 1; dsimp [p2, p3, p4]
      linear_combination (1 - 3 * c ^ 2 + c ^ 4) * hroot
    · change p2 * p2 - p1 * p3 = 1; dsimp [p1, p2, p3]
      linear_combination (-2 + c ^ 2) * hroot
    · change p1 * p1 - 1 * p2 = 1; dsimp [p1, p2]; ring
    · change (1 : ℝ) * 1 - 0 * p1 = 1; ring
    · change (1 : ℝ) * 1 - 0 * 0 = 1; ring
  have reg_far (ij : Fin 13 × Fin 13) (h : ij ∈ chordPairs 13 6) :
      pluckerCoordinate regular ij = -T := by
    rw [far_list] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1 : ℝ) * p5 - p5 * 0 = -T; dsimp [p5, T]; ring
    · change p5 * 1 - 0 * p5 = -T; dsimp [p5, T]; ring
    · change p5 * 1 - 0 * p4 = -T; dsimp [p5, T]; ring
    · change p5 * p1 - 1 * p4 = -T; dsimp [p1, p4, p5, T]
      linear_combination c * hroot
    · change p4 * p1 - 1 * p3 = -T; dsimp [p1, p3, p4, T]
      linear_combination c * hroot
    · change p4 * p2 - p1 * p3 = -T; dsimp [p1, p2, p3, p4, T]
      linear_combination (3 * c - c ^ 3) * hroot
    · change p3 * p2 - p1 * p2 = -T; dsimp [p1, p2, p3, T]
      linear_combination (3 * c - c ^ 3) * hroot
    · change p3 * p3 - p2 * p2 = -T; dsimp [p2, p3, T]
      linear_combination (3 + 3 * c - 4 * c ^ 2 - c ^ 3 + c ^ 4) * hroot
    · change p2 * p3 - p2 * p1 = -T; dsimp [p1, p2, p3, T]
      linear_combination (3 * c - c ^ 3) * hroot
    · change p2 * p4 - p3 * p1 = -T; dsimp [p1, p2, p3, p4, T]
      linear_combination (3 * c - c ^ 3) * hroot
    · change p1 * p4 - p3 * 1 = -T; dsimp [p1, p3, p4, T]
      linear_combination c * hroot
    · change p1 * p5 - p4 * 1 = -T; dsimp [p1, p4, p5, T]
      linear_combination c * hroot
    · change (1 : ℝ) * p5 - p4 * 0 = -T; dsimp [p5, T]; ring

  let col (j : Fin 13) : ℝ × ℝ := (A 0 j, A 1 j)
  let starHalf : Fin 13 → ℝ × ℝ :=
    ![col 0, -col 6, col 12, col 5, -col 11, -col 4, col 10, col 3, -col 9, -col 2, col 8, col 1, -col 7]
  let starFin (i : Fin 26) : ℝ × ℝ :=
    if h : i.val < 13 then starHalf ⟨i.val, h⟩ else -starHalf ⟨i.val - 13, by omega⟩
  let opposite : Fin 13 → Fin 13 × Fin 13 :=
    ![(0, 6), (6, 12), (5, 12), (5, 11), (4, 11), (4, 10), (3, 10), (3, 9), (2, 9), (2, 8),
      (1, 8), (1, 7), (0, 7)]
  have far_member (i : Fin 13) : opposite i ∈ chordPairs 13 6 := by
    fin_cases i <;> dsimp only [opposite] <;> decide
  have far_covers (p : Fin 13 × Fin 13) (hp : p ∈ chordPairs 13 6) :
      ∃ i : Fin 13, opposite i = p := by
    rw [far_list] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨9, rfl⟩
    · exact ⟨10, rfl⟩
    · exact ⟨11, rfl⟩
    · exact ⟨12, rfl⟩

  let wrap (k : ℕ) : Fin 26 := ⟨k % 26, Nat.mod_lt _ (by decide)⟩
  let w (k : ℕ) : ℝ × ℝ := starFin (wrap k)
  have anti (k : ℕ) : w (k + 13) = -w k := by
    dsimp [w, starFin, wrap]
    have hlt := Nat.mod_lt k (by decide : 0 < 26)
    by_cases h : k % 26 < 13
    · have hm : (k + 13) % 26 = k % 26 + 13 := by rw [Nat.add_mod]; omega
      have hnot : ¬ (k + 13) % 26 < 13 := by omega
      simp only [h, hnot, ↓reduceDIte]
      congr 2; ext; dsimp only; omega
    · have hm : (k + 13) % 26 = k % 26 - 13 := by rw [Nat.add_mod]; omega
      have hyes : (k + 13) % 26 < 13 := by omega
      simp only [h, hyes, ↓reduceDIte, neg_neg]
      congr 1; ext; dsimp only; omega
  have star_near_half (hn : nearNormalized A) (i : Fin 13) :
      (starFin ⟨i.val, by omega⟩).1 * (starFin ⟨i.val + 2, by omega⟩).2 -
      (starFin ⟨i.val, by omega⟩).2 * (starFin ⟨i.val + 2, by omega⟩).1 = 1 := by
    fin_cases i
    · have e := hn (0, 12) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 0 * A 1 12 - A 1 0 * A 0 12 = 1; linarith
    · have e := hn (5, 6) (by decide); dsimp [pluckerCoordinate] at e
      change -(A 0 6) * A 1 5 - -(A 1 6) * A 0 5 = 1; linarith
    · have e := hn (11, 12) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 12 * -(A 1 11) - A 1 12 * -(A 0 11) = 1; linarith
    · have e := hn (4, 5) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 5 * -(A 1 4) - A 1 5 * -(A 0 4) = 1; linarith
    · have e := hn (10, 11) (by decide); dsimp [pluckerCoordinate] at e
      change -(A 0 11) * A 1 10 - -(A 1 11) * A 0 10 = 1; linarith
    · have e := hn (3, 4) (by decide); dsimp [pluckerCoordinate] at e
      change -(A 0 4) * A 1 3 - -(A 1 4) * A 0 3 = 1; linarith
    · have e := hn (9, 10) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 10 * -(A 1 9) - A 1 10 * -(A 0 9) = 1; linarith
    · have e := hn (2, 3) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 3 * -(A 1 2) - A 1 3 * -(A 0 2) = 1; linarith
    · have e := hn (8, 9) (by decide); dsimp [pluckerCoordinate] at e
      change -(A 0 9) * A 1 8 - -(A 1 9) * A 0 8 = 1; linarith
    · have e := hn (1, 2) (by decide); dsimp [pluckerCoordinate] at e
      change -(A 0 2) * A 1 1 - -(A 1 2) * A 0 1 = 1; linarith
    · have e := hn (7, 8) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 8 * -(A 1 7) - A 1 8 * -(A 0 7) = 1; linarith
    · have e := hn (0, 1) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 1 * -(A 1 0) - A 1 1 * -(A 0 0) = 1; linarith
    · have e := hn (6, 7) (by decide); dsimp [pluckerCoordinate] at e
      change -(A 0 7) * -(-(A 1 6)) - -(A 1 7) * -(-(A 0 6)) = 1; linarith
  have star_far_half (i : Fin 13) :
      (starFin ⟨i.val, by omega⟩).1 * (starFin ⟨i.val + 1, by omega⟩).2 -
      (starFin ⟨i.val, by omega⟩).2 * (starFin ⟨i.val + 1, by omega⟩).1 =
        -pluckerCoordinate A (opposite i) := by
    fin_cases i
    · change A 0 0 * -(A 1 6) - A 1 0 * -(A 0 6) = -(A 0 0 * A 1 6 - A 0 6 * A 1 0); ring
    · change -(A 0 6) * A 1 12 - -(A 1 6) * A 0 12 = -(A 0 6 * A 1 12 - A 0 12 * A 1 6); ring
    · change A 0 12 * A 1 5 - A 1 12 * A 0 5 = -(A 0 5 * A 1 12 - A 0 12 * A 1 5); ring
    · change A 0 5 * -(A 1 11) - A 1 5 * -(A 0 11) = -(A 0 5 * A 1 11 - A 0 11 * A 1 5); ring
    · change -(A 0 11) * -(A 1 4) - -(A 1 11) * -(A 0 4) = -(A 0 4 * A 1 11 - A 0 11 * A 1 4); ring
    · change -(A 0 4) * A 1 10 - -(A 1 4) * A 0 10 = -(A 0 4 * A 1 10 - A 0 10 * A 1 4); ring
    · change A 0 10 * A 1 3 - A 1 10 * A 0 3 = -(A 0 3 * A 1 10 - A 0 10 * A 1 3); ring
    · change A 0 3 * -(A 1 9) - A 1 3 * -(A 0 9) = -(A 0 3 * A 1 9 - A 0 9 * A 1 3); ring
    · change -(A 0 9) * -(A 1 2) - -(A 1 9) * -(A 0 2) = -(A 0 2 * A 1 9 - A 0 9 * A 1 2); ring
    · change -(A 0 2) * A 1 8 - -(A 1 2) * A 0 8 = -(A 0 2 * A 1 8 - A 0 8 * A 1 2); ring
    · change A 0 8 * A 1 1 - A 1 8 * A 0 1 = -(A 0 1 * A 1 8 - A 0 8 * A 1 1); ring
    · change A 0 1 * -(A 1 7) - A 1 1 * -(A 0 7) = -(A 0 1 * A 1 7 - A 0 7 * A 1 1); ring
    · change -(A 0 7) * -(A 1 0) - -(A 1 7) * -(A 0 0) = -(A 0 0 * A 1 7 - A 0 7 * A 1 0); ring

  have w_near (hn : nearNormalized A) (k : ℕ) :
      (w k).1 * (w (k + 2)).2 - (w k).2 * (w (k + 2)).1 = 1 := by
    have hmod : (w (k % 13)).1 * (w (k % 13 + 2)).2 - (w (k % 13)).2 * (w (k % 13 + 2)).1 =
        (w k).1 * (w (k + 2)).2 - (w k).2 * (w (k + 2)).1 := by
      have hstep (q r : ℕ) :
          (w (r + 13 * q)).1 * (w (r + 13 * q + 2)).2 - (w (r + 13 * q)).2 * (w (r + 13 * q + 2)).1 =
            (w r).1 * (w (r + 2)).2 - (w r).2 * (w (r + 2)).1 := by
        induction q with
        | zero => simp
        | succ q ih =>
          have e1 : r + 13 * (q + 1) = r + 13 * q + 13 := by omega
          have e2 : r + 13 * q + 13 + 2 = r + 13 * q + 2 + 13 := by omega
          rw [e1, e2, anti, anti]; simp [ih]
      have e := hstep (k / 13) (k % 13)
      have h2 : k % 13 + 13 * (k / 13) = k := by omega
      rw [h2] at e; exact e.symm
    rw [← hmod]
    have hlt := Nat.mod_lt k (by decide : 0 < 13)
    have e1 : wrap (k % 13) = ⟨k % 13, by omega⟩ := by ext; dsimp [wrap]; omega
    have e2 : wrap (k % 13 + 2) = ⟨k % 13 + 2, by omega⟩ := by ext; dsimp [wrap]; omega
    dsimp [w]; rw [e1, e2]
    exact star_near_half hn ⟨k % 13, hlt⟩

  have w_far (k : ℕ) :
      (w k).1 * (w (k + 1)).2 - (w k).2 * (w (k + 1)).1 =
        -pluckerCoordinate A (opposite ⟨k % 13, Nat.mod_lt _ (by decide)⟩) := by
    have hmod : (w (k % 13)).1 * (w (k % 13 + 1)).2 - (w (k % 13)).2 * (w (k % 13 + 1)).1 =
        (w k).1 * (w (k + 1)).2 - (w k).2 * (w (k + 1)).1 := by
      have hstep (q r : ℕ) :
          (w (r + 13 * q)).1 * (w (r + 13 * q + 1)).2 - (w (r + 13 * q)).2 * (w (r + 13 * q + 1)).1 =
            (w r).1 * (w (r + 1)).2 - (w r).2 * (w (r + 1)).1 := by
        induction q with
        | zero => simp
        | succ q ih =>
          have e1 : r + 13 * (q + 1) = r + 13 * q + 13 := by omega
          have e2 : r + 13 * q + 13 + 1 = r + 13 * q + 1 + 13 := by omega
          rw [e1, e2, anti, anti]; simp [ih]
      have e := hstep (k / 13) (k % 13)
      have h2 : k % 13 + 13 * (k / 13) = k := by omega
      rw [h2] at e; exact e.symm
    rw [← hmod]
    have hlt := Nat.mod_lt k (by decide : 0 < 13)
    have e1 : wrap (k % 13) = ⟨k % 13, by omega⟩ := by ext; dsimp [wrap]; omega
    have e2 : wrap (k % 13 + 1) = ⟨k % 13 + 1, by omega⟩ := by ext; dsimp [wrap]; omega
    dsimp [w]; rw [e1, e2]
    exact star_far_half ⟨k % 13, hlt⟩

  obtain ⟨hn, e, he, hmin⟩ := ha
  have reg : IsGreatest (farValues 6 regular) (-T) := by
    constructor
    · exact ⟨opposite 0, far_member 0, reg_far _ (far_member 0)⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (reg_far p hp).le
  have best : e ≤ -T := hmin regular reg_near (-T) reg
  have lower (k : ℕ) : T ≤ (w k).1 * (w (k + 1)).2 - (w k).2 * (w (k + 1)).1 := by
    rw [w_far k]
    have le := he.2 ⟨opposite ⟨k % 13, Nat.mod_lt _ (by decide)⟩, far_member _, rfl⟩
    linarith
  have same := thirteen_rigidity c T hc_mem.1 hc_mem.2 hroot hcT w anti (w_near hn) lower
  refine ⟨-T, ?_⟩
  intro ij mem
  obtain ⟨i, rfl⟩ := far_covers ij mem
  have hs := same i.val
  rw [w_far i.val] at hs
  have hi : (⟨i.val % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) = i := by
    ext; exact Nat.mod_eq_of_lt i.isLt
  rw [hi] at hs
  linarith
end MO311964_H2



namespace MO311964_H3

abbrev ZPhi := Int × Int
abbrev Poly := List (Nat × ZPhi)

def zAdd (p q : ZPhi) : ZPhi := (p.1 + q.1, p.2 + q.2)
def zScaleNegPhiSq (p : ZPhi) : ZPhi := (-(p.1 + p.2), -(p.1 + 2 * p.2))
def zScaleInt (c : Int) (p : ZPhi) : ZPhi := (c * p.1, c * p.2)
def zScalePhi11 (p : ZPhi) : ZPhi := (55 * p.1 + 89 * p.2, 89 * p.1 + 144 * p.2)
def zScalePhi13 (p : ZPhi) : ZPhi := (144 * p.1 + 233 * p.2, 233 * p.1 + 377 * p.2)

def pow4 : Nat → Nat
  | 0 => 1
  | 1 => 4
  | 2 => 16
  | 3 => 64
  | 4 => 256
  | 5 => 1024
  | 6 => 4096
  | 7 => 16384
  | 8 => 65536
  | 9 => 262144
  | 10 => 1048576
  | 11 => 4194304
  | 12 => 16777216
  | 13 => 67108864
  | 14 => 268435456
  | _ => 1

def mergeAddAux (k1 : Nat) (v1 : ZPhi) (xs : Poly) (recX : Poly → Poly) : Poly → Poly
  | [] => (k1, v1) :: xs
  | (k2, v2) :: ys =>
    if Nat.blt k1 k2 then (k1, v1) :: recX ((k2, v2) :: ys)
    else if Nat.blt k2 k1 then (k2, v2) :: mergeAddAux k1 v1 xs recX ys
    else
      match zAdd v1 v2 with
      | (a, b) =>
        if a == 0 && b == 0 then recX ys
        else (k1, (a, b)) :: recX ys

def mergeAdd : Poly → Poly → Poly
  | [], ys => ys
  | (k1, v1) :: xs, ys => mergeAddAux k1 v1 xs (mergeAdd xs) ys

def shiftVarRaw (idx : Nat) (p : Poly) : Poly :=
  let step := pow4 idx
  p.map fun (k, v) => (k + step, v)

def mul1xRaw (idx : Nat) (p : Poly) : Poly :=
  mergeAdd p (shiftVarRaw idx p)

def scaleNegPhiSq (p : Poly) : Poly :=
  p.map fun (k, v) => (k, zScaleNegPhiSq v)

def scalePhi11 (p : Poly) : Poly :=
  p.map fun (k, v) => (k, zScalePhi11 v)

def scalePhi13 (p : Poly) : Poly :=
  p.map fun (k, v) => (k, zScalePhi13 v)

def qstep : Nat → Poly → Poly → Poly × Poly
  | 0, q1, q2 => (q1, q2)
  | n + 1, q1, q2 =>
    let k := 11 - n
    let t := scaleNegPhiSq (mul1xRaw (k + 2) (mul1xRaw k q1))
    qstep n q2 (mergeAdd q2 t)

def prodx : Nat → Poly → Poly
  | 0, p => p
  | n + 1, p => prodx n (mul1xRaw (n + 1) p)

def splitA : Poly → Poly × Poly
  | [] => ([], [])
  | (k, v) :: rest =>
    match splitA rest with
    | (p1, p2) => ((k, zScaleInt 3 v) :: p1, (k + 268435456, zScaleInt 2 v) :: p2)

def splitC : Poly → Poly × Poly × Poly
  | [] => ([], [], [])
  | (k, v) :: rest =>
    match splitC rest with
    | (p1, p2, p3) =>
      ((k, zScaleInt (-6) v) :: p1, (k + 67108864, zScaleInt (-2) v) :: p2,
        (k + 268435456, zScaleInt (-2) v) :: p3)

def buildF0 : Poly :=
  let one : Poly := [(0, (1, 0))]
  match qstep 12 one one with
  | (q13, q14) =>
    let p11 := prodx 11 one
    let e2 := mergeAdd q13 (scalePhi11 p11)
    let e1 := mergeAdd q14 (scalePhi13 (mul1xRaw 14 (mul1xRaw 12 p11)))
    let a := match splitA e1 with | (a1, a2) => mergeAdd a1 a2
    let c := match splitC e2 with | (c1, c2, c3) => mergeAdd (mergeAdd c1 c2) c3
    mergeAdd a c

def rotN (s k : Nat) : Nat :=
  match s with
  | 1  => (k / 4) + (k % 4) * 268435456
  | 2  => (k / 16) + (k % 16) * 67108864
  | 3  => (k / 64) + (k % 64) * 16777216
  | 4  => (k / 256) + (k % 256) * 4194304
  | 5  => (k / 1024) + (k % 1024) * 1048576
  | 6  => (k / 4096) + (k % 4096) * 262144
  | 7  => (k / 16384) + (k % 16384) * 65536
  | 8  => (k / 65536) + (k % 65536) * 16384
  | 9  => (k / 262144) + (k % 262144) * 4096
  | 10 => (k / 1048576) + (k % 1048576) * 1024
  | 11 => (k / 4194304) + (k % 4194304) * 256
  | 12 => (k / 16777216) + (k % 16777216) * 64
  | 13 => (k / 67108864) + (k % 67108864) * 16
  | 14 => (k / 268435456) + (k % 268435456) * 4
  | _  => k

def shiftWitness : List Nat := [
  0x2700000200b1010e1100000e0, 0x80300800000000000030000, 0xe00e4019e4400000e04000000000, 0xe4019e14063e1900000000e70,
  0x5000000e70000e00e70000e00, 0x5002a0000050500000000, 0x80000000000, 0x5002a0000020000740000020000,
  0x8000000000000000000000000000000, 0x8000000000000000000, 0xe900000e00e1019e1100000e660000, 0x66060060e1066e1166066e66000000,
  0xe1049e4100000e04e166ea166ea600, 0xe1099e11069e6900000000e100000e, 0x10000000e10000e00e10000e0000000, 0x30a3036000088080080e101001088080,
  0x166ea166ea6000033030010e1060e113, 0xe, 0xe69000000e10000e00e149ed10000e60, 0xe10000e00e144e410000e01e199ed166,
  0xe00e10000e0e199ed166e69000000, 0x2020000000000000700000000e10, 0x2a0, 0x1a747000007070000000000000000000,
  0x1a74403371c000000007700000200770, 0x770000b00770000b000000000770, 0x5a00000500000000000000000000, 0x200000000000000000000,
  0x200007a00000700000000000000, 0xaa, 0x0, 0x20099016944000002c00000000000000,
  0x99066969063966000000002700000, 0x770000020044017b440000040700000, 0xb0000000004401c44403321c0000000, 0x770000b0077000,
  0x0, 0x0, 0x5a0000e000, 0xa0000e00770000700000000000000000,
  0x55000050000000000000000000000a, 0x0, 0xaa0000e00770000700000, 0x0,
  0x0, 0x300000000000000000000, 0x60000600000000000000000, 0x0,
  0xcece00ccce04e00cc4e0400000000000, 0x80080000000088008000cc, 0x3300800800000000330030000000, 0x6000060000,
  0xc00000000000000000000000000000, 0x808000000000cc00000080800000000, 0x40000000006600000000000000000000, 0x8e8e8e0000880880,
  0x6e066040006600066000000000000000, 0xcecece0000ce0ce04e00000000, 0xcece04e00ce4e040000000000000000, 0xcecece0,
  0x330000000000000033000000000, 0x660006600, 0x6e6e04e000000066660000000000000, 0x6e6e040009900000000ceceee0,
  0x4e04009900000000ceceee00cece04e0, 0xdceceee00cece04e00ce, 0x0, 0x0,
  0x0, 0xc000000000000000000000000000000, 0x50500000c0, 0xd000000000000000000000,
  0x5050000000000000, 0xcc0000008080000000000c000000, 0x80800000, 0x0,
  0x0, 0x0, 0x0, 0xb0000006000088888800888808000,
  0x10000000886604000000000001000000, 0xee4e040000000000008e8e8e00888e04, 0xb0eeeeee00eeee04100, 0x1000bbbb00b000000000b000000,
  0xe8e8e008888061000000066000000000, 0x10000000000300000060608, 0xeeeeee00eeee041000000066660400, 0xeeeee00eeee04100ee4e0400b0000000,
  0xb0000000000000000000b0e, 0x66660000000000001000bbbb00b, 0x40000000000000eeeeee006e6e06100, 0xeeeeee00eeee04100000006666,
  0x909eeeeee00eeee04100ee4e04000000, 0xec000002009909e99900000, 0x0, 0x70000020088047744000004040000000,
  0x8801c84406cc3c000000009, 0x770000200770000b, 0x5c00000500000000, 0x0,
  0x2c00000200007700000200, 0x0, 0x0, 0xc900000200990999990000096900,
  0x6306309099099999630669990000, 0x20044049c4400000c04999699996999, 0x44099c99069c3900000000c90000, 0x3301e000000740000200740000400000,
  0x99930969960000830850109901919830, 0x999699996999000093033010990669, 0xd9000000000000000000000000000000, 0x969999000000990000900dd99d9d0000,
  0xd90000d00dd49d4d0000d04dd99d9, 0xdd0000d00dd0000d0dd99d9969999000, 0x6c000002000000000000000700000000, 0x0,
  0x77047747000007040000000000000000, 0x770cc77703c77c00000000ec00000200, 0x7700002007700007000000000, 0x5500000500000000000000000,
  0x0, 0xec00000200007700000700000000000, 0x0, 0x0,
  0x200990cc94900000cc00000000000, 0x9909699909c99c00000000cc00, 0xe700000200440cce4400000e0400, 0x7000000000440ccecc03cccc0000,
  0x77000020077, 0x0, 0x0, 0x5500002,
  0xaa0000200770000700000000000000, 0x550000500000000000000000000, 0x0, 0xaa0000200770000700,
  0x0, 0xd401e41408521e000000000000, 0x3010bb066bbbb3066866000000000000, 0x144400000204bbb6bbbb6bbb0000b303,
  0x44014140319000000007700000200440, 0x8000000770000d007700007000000000, 0xb8bbb0000bb0b8080bb01bbbbb0b80b, 0xb6bbbb6bbb0000b30b8080bb0b8bbbb3,
  0xbb, 0x2900000200dd099d46000096900, 0x6000063063010dd066ddd63066966000, 0x200d4049d4400000d04dd66d666666,
  0xd40994990699990000000099000, 0x3301e000000d70000d00d70000d0000, 0x46633036666000083085010440141483, 0xdd66d6666666000033033010d4066,
  0xd900000000000000000000000000000, 0x9969999000000990000900dd99d9d000, 0xd90000d00dd49d4d0000d04dd99d, 0xdd0000d00dd0000d0dd99d996999900,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x6c00002009900009000000, 0x1040000000000000000000000000000, 0x776cccc000000c40000200774c741000, 0x1400002001400002077cc7,
  0x5500005000000000000, 0x70000700000000000000000000000000, 0xcc00009007, 0x0,
  0xcc0000c00999c9990000cc0000, 0x200114c1410000c04999c99999999, 0x2001400002011ccccc6cccc000000cc0, 0x2000000000000700000000140000,
  0x66, 0x1400002007744747000070400000000, 0x20014000020777c7776c77700000, 0x5500005000000000000000000000014,
  0x0, 0xcc00002007700007000000, 0x0, 0xc00999c9990000cc0000000000000000,
  0x10000c04999c99999999000000cc0000, 0x1ccccc6cccc000000cc0000200114c14, 0x140000200140000201, 0x55000020000000,
  0x2007700007000000000000000000000, 0x5000000000000000000000014000, 0x55, 0x1400002007700007000000000,
  0x0, 0xd0100000a0000000000000000000000, 0xd00003000000d3000000000000000000, 0xaa0a000000000000000000000d0000,
  0xaaaaaa0000aa0a00a0000000, 0xa00aaaa0aa00aaaa04000000000000d0, 0x80050000d000d7000000aaaaa, 0x300a00800003000030030000000000,
  0x500000000d00d000000000000000, 0x0, 0x80000000000000, 0x8800000000000000000000080,
  0xaaaaaa0000880880800, 0x66040006000060000000000000000000, 0xaaacac0000aa0ac04000000000aa0, 0xac04c00ac4c040000000000009000000,
  0xd0000000000dacacac00ac, 0x3300300d0000600033003003000000, 0x600006000000, 0x66061000000066660000000000000000,
  0x6666040000000000000eeeeee0066, 0x4000000000000eeeeee00eeee0410000, 0xa0a00aeeeeee00eeee04100ee4e0, 0x300000000000000000000a0000d0,
  0xa00000000, 0xa, 0x5000000000000d00000000000000000, 0xd0,
  0xd00a00000000000000000000d000, 0xa0000d00a000a, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x6301088888800000000000000300000, 0xa0000a000000000000700d0000300000, 0xaa0000aa0aa0a000000000aa06006000, 0xaa4a040000000000000000000000aaaa,
  0x300088088080aaaaa100aaaa04100, 0x3000000030100000000000000080000, 0xd000, 0x0,
  0x8000888000000000058080000000000, 0x888000800000053, 0x8888810000880880800000300066000, 0x60000000000000000000b30000000000,
  0x8e08e04100000000660660400060000, 0x40000000000003000000000aeae11000, 0xeeee1100eeee04100ee4e0, 0x3000330a3000000000000000000000,
  0x600006000000003300000000, 0x66660000000000000000000000000000, 0x9000000000eeee110066660610000000, 0xeeee1100ee4e0410000000666604000,
  0xee1100eeee04100ee4e0400900000000, 0xa0000000d0000000d00dee, 0xd00000000000030000000, 0x0,
  0x500000000000000000000000000, 0x30000055550000000000050000000073, 0x60000000033000000000030003300, 0x555500003300000d00000000d00d0060,
  0x58080000000000000000000, 0x888000800000053080008880, 0x0, 0x0,
  0x0, 0x0, 0x88888800888808000000000000000000, 0x800000060000,
  0x88888100888804100000008866040, 0xeeee1100ee4e04100ee4104000000000, 0x530b000000000000000000000, 0x66000000000000000000bbb000,
  0x8000000000008888810088880610, 0x41000000066660400000000000000000, 0xee4104000000000000eeee11008e6e0, 0xeeee1100ee4e0410,
  0xbbb0000000000530b00000, 0xeeee1100666606100000006666000000, 0xe6e04100000006666040000000000000, 0x4100ee4104000000000000eeee11006,
  0x3000000000500000300eeee1100ee4e, 0x7000003000000, 0x0, 0x0,
  0x3000000000000000009000000000000, 0x0, 0x0, 0x0,
  0xa000000000000, 0x70007000000000000, 0x0, 0xa000000000000,
  0x3000000000000000300000000000000, 0x7000000000000, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x200bbebbbbb00e00e0b000000000000, 0x10060bb0b00e00b0b000000eeee0050, 0x4400200e04000000000000eeee00e00e, 0x81e66e6e00000074e40020020088e44e,
  0xb40000200b40000b0eeeee6ee88e1ee, 0xe2e0050020000e0000000800a0000000, 0x8008008000080000000800000000000e, 0x200ee4400e00201000000000000888,
  0xeeeeeeeeee4eeeee000000ee2e005, 0x0, 0x8e59e4100e06e6600000000000000000, 0x99e9966966e66000000e4ee00200200e,
  0xe04aaa6aaaa66aaeeee66966969e16, 0xe6900000094e400200200e4944e44002, 0x200e40000e099999699e49b9ebb966, 0x588e8ea4e1ee1e88e85e1e000000e400,
  0xeea3e13e1eaa616eaaa36a6ea6eeee88, 0xeeeeee58e5ee44eeeeaaa6aaaa66aaee, 0x200ee49e4d0000e6eeeeeeeeee44ee, 0xe440000e04ee99ed9669690000006400,
  0xee99ed966969000000e40000200ee44, 0x900200700000000e40000200e40000e, 0xa00000000000aa210020020000a007, 0xee5e00a0020000600000,
  0x77710020020077e4774700200704, 0x77000070eeeee3ee77e1e777e6ee1e00, 0xa0000000200000000000770000200, 0x30000000800000000000aa550020020,
  0xa00204000000000000aa5500a005000, 0xaaa77aa7a000000aaaa00200200aa770, 0xaaaaaaa, 0xe00ee000000000000000000000000000,
  0x6999000000eeee0050020099e1e94400, 0xe4eb4400700204eeeee3ee99696999e9, 0xe1e414e6ee1e00000077770020020044, 0x77000020077000070eeeee3ee44,
  0xeeee3ee6699e999eeee55e5ee99e3ee0, 0xeeee3eeee44e3eeeeee55e5ee44e3eee, 0x5a00002000000000000000e, 0x7000000000000000000000000000000,
  0xaa000020077000, 0x55000020000, 0x2007700007000000000000000000, 0xaa,
  0xe0b0000000000000000000000000000, 0xb000000bbee00500e0700b0be0b00b0, 0xbbbb00b0bb0b0060be0000600e, 0xee00200e02e4b4be4400e00e04000000,
  0xe0bbbbb6bbe4b1be8eb66e6b00000074, 0x800b00000000e40000e00e40000, 0x800000000000ee2e005002080080b, 0xe00000000000088880080080b0080000,
  0x32e000000ee2e00500505ee4e00e0b20, 0xee2ee32eee44e, 0x0, 0xb4ee00208e04eeb5be4e00e06e060,
  0xbbbb00b06b0b00b0be0e00b06e06000, 0xe02ee944e4400206e0400000000000, 0xbb6bbeeb1be8eb66e6b000000b4e4002, 0xb05e0b000000e40000e00e40000e0bbb,
  0xe00b0be0bbbbb00508b0b00b0be0e00, 0xbb000000000000bbbb00b0bb0b00b06e, 0xbbbbbbbbbb4bbbbbbbbb58bbbb4bbb, 0xce222200666204200000006666,
  0x22200ce4204200000006664040000000, 0xce4204200ce4404000000000000ce2, 0x2e0050050500e0ee0e00e00201ce2222, 0x2e00e020e006000000600e00000000ee,
  0x700707ee4e00703207000000000000ee, 0x800ee2ee32eee44e32e000000777700, 0xee28005008000800000080, 0x888800800808008000000080,
  0xee2e00500505ee4e00e0320e0000, 0xee2ee32eee44e32e00, 0x0, 0x2e66466366ee2e5555ee44e32e000000,
  0x2eee44e32e77777a7777447777ee2ee3, 0x2e66466366ee2e5555ee44e32eee2ee3, 0x2eee44e32eee2e5555ee44e32eee2ee3, 0x88888e0088880800000b000000ee2ee3,
  0x300003000000000bb080006b0b0, 0x8e8e2e00888e04e000000b8866040, 0xeeee2e00eeee04e00ee4e04000000000, 0xbb0bb000000000000b00000bb,
  0x66000000000300003000000000, 0xbb08000060608e8e8e00888e04e0, 0x4e000000066660400000030000300000, 0xee4e0400000000000beeee2e008e6e0,
  0xb00000bbeeee2e00eeee04e0, 0x3000030000000000000000bb0bb0000, 0xeeee2e006e6e04e00000006666000000, 0xe4e04e00000006e6e040000003000000,
  0x4e00ee4e04000003000000eeee2e00e, 0x20099e9999900200909eeee2e00eeee, 0xe0990900e00909000000e4640020, 0x4400200204000000000000eeee00e002,
  0x88e66e6e000000e4940020020088e447, 0xb40000200b4000020eeeee6ee88eee8, 0xe5e0020020000e000000020000000000, 0x500e0050000e0000000e00000000000e,
  0x200ee7700e00204000000000000ee5, 0xeeeeeeeeee77ee77000000eeee002, 0x0, 0x9e9999900e0096600000000000000000,
  0x9999966e66999000000e464002002009, 0x204999999999999eeee66e66e6999e, 0xe6e000000e4640020020011e44144002, 0x20014000020eeeee6ee11eee1e1e66,
  0xe85eee99e9e99999e99e9e0000001400, 0xee99e9eeee99e9999999e99999eeee88, 0xeeeeeee5eeee4eeeee999999999999ee, 0x2001149649000096eeeeeeeeee4eee,
  0x64400009041199999669690000009400, 0x1199999669690000009400002001144, 0x2007000000001400002001400002, 0x200000000000c4640020020000c007,
  0xcc550020050000c00000, 0xc4c40020020077c4474700200704, 0x74000020cccccccc77c7c777c6c77700, 0x30000000200000000000740000200,
  0x30000000200000000000a4550020020, 0x200704000000000000ee55002005000, 0xee777e777000000e4e400200200e7770, 0xeeeeeee,
  0xe00e6000000000000000000000000000, 0x9999000000eeee0020020099e9e99900, 0xe44b4400200204eeeeeeee99e99999e9, 0xe1e411e6ee6e000000e4e40020020044,
  0x74000020074000020eeeeeeee44, 0xeeeeeeee999e999eeeee5eeee99e9e90, 0xeeeeeeeee4eeeeeeeeee5eeee4eeeeee, 0x5500002000000000000000e,
  0x7000000000000000000000000000000, 0xa4000020077000, 0x55000020000, 0x2007700007000000000000000000,
  0xa4, 0x8e8e0000000000000000000000000000, 0x68bb000000eeee00e0020ebbe1e41ee8, 0xbbbbbbbbeeeebbebee1ebbebebbbbbeb,
  0xeee70020020044e4e44400e00204bbbb, 0x70eeeeeeee44e1e41ee6ee1e000000, 0xbebbbbbebbebe0000007400002007400, 0x8bb8bbbbbbb8bbbbbeeeebbebbebebbe,
  0xeee4eeeeebbbbbbbbbbbbeeeebbebb8b, 0x4100e6e66eeeeeeeeee4eeeeeeeee55e, 0x66e66e66000000eeee0020020484e1e6, 0x116666666666eeee66e6ee6e11e164d1,
  0x9494002002004494464400200204, 0x74000020eeeee6ee44e1e41196696900, 0xe44e1e41e88e8ee1e000000740000200, 0x3ee1e44e1646133e3ee3eeeee88585e1,
  0xe55eeee4eeeee116666666666eeee33e, 0x1149649000096eeeeeeeeee4eeeeeeee, 0x904119999966969000000940000200, 0x99966969000000940000200114464400,
  0xeeeee000000140000200140000201199, 0xeeeeeeeeeeeeee6bbebebeeee5beeee4, 0xbebeeeeeeeeeeee4eeeeee7777577ee4, 0xeeeeeee888b888bbb8bbbeeee5beeeeb,
  0xeeeeeeeeeeeeeee4eeeeeeeee55eeee4, 0xeeeeeeeeeeeee6646eeeeeeee55eeee4, 0xeeeeeeeeeeeeeee4eeeee77777577ee4, 0xeeeeeeeeeeeee6646eeeeeeee55eeee4,
  0x90eeeeeeeeee4eeeeeeeee55eeee4, 0x640000200990, 0x77447440000904000000000000000000, 0x20777c77766777000000940000200,
  0x140000200140, 0x550000200, 0xc4000020077000070000000000000000, 0x0,
  0x9600000000000000000000000000, 0x9999999999000000c400002009999999, 0xc000000c4000020011446440000c0499, 0x1400002001400002011ccccc66c6,
  0x640000200000000000070000, 0x4000000000000000000000000000000, 0x67777000000940000200774474700007, 0x140000200140000207777777,
  0x556000200000000000000, 0x70000000000000000000000000000, 0xc40000200770, 0x0,
  0xc400002009999999000096000000, 0x20011446440000c0499999999999900, 0x1400002011ccccc66c6c000000c4000, 0x200000000000000000000014000020,
  0x5400, 0x140000200770000700000000000, 0x550000200000000000000000, 0x70000000000000000000000000000000,
  0x140000200770000, 0x0, 0x0, 0xa0000000000000600000000000060000,
  0xaaaaaa00aaaa0a70000000aaa, 0xaaaaae00aaaa0ae00aaaa0400000, 0x2800008000000000000, 0x40000200000000000000000000000000,
  0x2100005004, 0x0, 0xaaeae008888049000000088000000000, 0x60000000a,
  0xaaaeae00aaae04e0000000aa660400, 0xeae2e00aeae04e00ae4e040000000000, 0xa, 0x666600000000000000000000000,
  0x40000000000000eeee2e006e6e04e00, 0xeeee2e00ee4e04e00000006e6e, 0xeeee2e00eeee04e00ee4e04000000, 0x2a00005000000000000,
  0x40000200000000000000000000000000, 0x7700007004, 0xaa0000a, 0xaa0000a004a0000a00000000000000,
  0x0, 0xb0000000000000000000000000000000, 0x60088888850000000000000, 0x88660600000000000000000000,
  0x4e04000000000000aaaeae00aaaa04e0, 0xb8000088aeaeae00aeae04e00ae, 0x3300030000000bb0000b000, 0xb00005004b0000b00066000660003300,
  0x88088000000000000000880880000002, 0x3000030000000000000000, 0x6888e8e00888804e000000066, 0x6666040000000000006000000000000,
  0xaeee2e008e6e04e000000, 0xeeee2e00eeee04e00ee4e040, 0x0, 0x6e6e04e0000000666600000000000006,
  0x6e6e040000000000000eeee2e00, 0xe04000000000000eeee2e00ee4e04e00, 0xeeee2e00eeee04e00ee4, 0x2700005000,
  0x70000700440000200000000000000000, 0x883300800000000000000000000007, 0x0, 0x88088000000210000500440000200000,
  0x88088000000000000000, 0x8880800000b000000000003000030000, 0x3000000000bb080006b0b088888e008, 0x888e04e000000b8866040000003000,
  0xeee04e00ee4e040000000000008e8e2e, 0xbb000000000000b00000bbeeee2e00e, 0x3000030000000000000000bb, 0x60608e8e8e00888e04e0000000660,
  0x666604000000300003000000000bb080, 0xbeeee2e008e6e04e0000000, 0xbbeeee2e00eeee04e00ee4e0400, 0xbb0bb000000000000b,
  0xe6e04e00000006666000000030000300, 0x6e6e040000003000000eeee2e006, 0x4000003000000eeee2e00ee4e04e000, 0x600000000eeee2e00eeee04e00ee4e,
  0x6003306000000000000000c0009906, 0xcc07007000000000000000009906, 0xcc09004003003000000000000000, 0xcc0000c00cc0000c00000,
  0x50000500003000330, 0x600000000338000050000000033003, 0x200050000200070000000000600, 0x0,
  0x8c0000800000000020008c000, 0xcc09004e000000b00000000, 0x3030090cc06006e33060060000000000, 0xc090c4c0000000099669696696600003,
  0xc090090030090000000000000000000c, 0xcc0000c00cc0000c000000000c, 0x60000033050055990b0040330330b0, 0x96966966000033033030990600603303,
  0x9966, 0xce0000c00ce99c9e0000ce0000, 0xc00ce99c1e0000c0cce99c9e96e99, 0xc00ce0000c0ce99c9e96e99000000ce0,
  0xa20000000000c00000000000ce0000, 0x330c300000000900000000, 0xa000aa00070000000000000000330000, 0x4003a0aa0000020000000000aa770aa0,
  0xb70000b00b70000b000000000770aa0, 0xc00005000000000000000000000, 0x500000000000000000000050, 0xc000000a0000a000000000000000,
  0x50000000, 0x0, 0x990c0040000000000000000000000000, 0x99060060030060000000000000500000,
  0xbb40700700000000700000000, 0xb40c00400300300000000000, 0xb70000b00b70000b0, 0x0,
  0x0, 0x5a00005000000, 0xe0077000a700000000000000007000, 0x5000050000000000000000000000aa00,
  0x5, 0xaa0000e0077000a700000000, 0x0, 0xee0b0010080080000000000000000000,
  0x6001033060060000000000000000000, 0xe163e1163e630000330330b2ee, 0xb0000000000000000000ee0b004000, 0xe00ee0000e000000000ee0b00b003,
  0x8080080e108008033080080000000ee0, 0x33838080e10800103308008000008, 0xe163e1163e130, 0xee0b001000000600000000000000,
  0xb0ee0b001e6606006000000000000000, 0x1000000000ee63e1e63e630000660600, 0x100600b0000000000000000000ee0900, 0xee0000e00ee0000e000000000ee0b00,
  0x880800b0ee0b00b0880b00b000000, 0xe630000330300b0ee0b0010330300b00, 0xee63e1e63, 0xee0000e00ee93e1e0000e3000000000,
  0xee44e1e0000e0eee93e1e66e6300000, 0xe0ee93e1e66e63000000ee0000e0, 0x500000000000000000ee0000e00ee, 0xa0000000000000000000,
  0x5c050000800000000000000000000, 0x5250000002000000800000000000, 0x0, 0x0,
  0x0, 0x0, 0x90c00c000c3000c00000000000000000, 0x9000000c0000c9,
  0xc00c0000000000000000000000000020, 0xc300c000000c00000000000c84070c7, 0xc70000c00c70000c000000c00840c004, 0x5000050000000000000000000000,
  0x800000000000000000000000000500, 0xc0000c0000000000000000, 0x5000c0050, 0x0,
  0x90c4c00c0c090000000000000000000, 0x9693303006000000000000000000ccc, 0xc009966969669660000330332c09966, 0x90000000000000000000cc090c9c0000,
  0xc00cc0000c000000009cc09009c9300, 0x50250990c0040330330c0000000cc000, 0x330330c099060060330300600000330, 0x996696966966000,
  0xc00cc99c9c0000cc000000000000000, 0x9c0000c0ccc99c9c99c99000000c9000, 0xcc99c9c99c99000000cc0000c00cc99c, 0x400007000000cc0000c00cc0000c0,
  0x7000000000000, 0xc00000000000000, 0x770c07c7004000000, 0x700004000000000770c00c00c00c0000,
  0x7700004077, 0x5, 0xc00000000000000000000000000, 0x0,
  0x0, 0x2c0000000000000000000000000000, 0xc0000000000000000200990c00c000c, 0xc00c000c0000c0000000c990c00600cc,
  0xc00c00300c0000000000000000000440, 0x7700004077700004000000000440, 0x0, 0x0,
  0x550000507000000000000000, 0x70d00000000000000000000000000000, 0xaa0000400770000, 0x550000505000,
  0x40077000070d00000000000000000, 0xd0000000000000000000aa0, 0x30d00000000000000000d0000000000, 0x60000000000000000200cc060040030,
  0x6b66c66000033030080cc06006033030, 0xc407007000000000cc66c, 0xc000000000c40900400300900000000, 0x8033030080000000c70000c00c7000,
  0xbb08006033080080000033050250bb08, 0xbb66b6b66b66000033030080, 0x90000000000000000000000000, 0x3030060000000000000000000cc09009,
  0xc66c6c66c66000033030090cc06006c3, 0xcc09009000000000c, 0xc0000c000000000cc090090090090000, 0xc406004033033030000000cc0000c00c,
  0x30cc06006033030060000033050050, 0xcc66c6c66c6600003303, 0xc99c9c0000cc00000000000000000000, 0xc0ccc99c9c99c99000000c90000c00c,
  0x9c99c99000000cc0000c00cc99c9c000, 0xcc0000c00cc0000c0cc99c, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x900000000000000000000000000000, 0xcc0000c009900, 0x7cc7cc0000c010000000000000000000,
  0x4077cc7ccccccc000000cc00009007, 0x1100004001100, 0x5c00005000, 0xc0000c00770000700000000000000000,
  0xc, 0xcc000000000000000000000000000, 0xc9c9cc9cc000000cc0000c0099cc9cc0, 0xcc0000c0011ccccc0000c0c99c,
  0x1100004001100004011cccccccccc, 0x6c0000c010000000000700000, 0x10000000000000000000000000000000, 0xc7cc000000cc000090077cc7c7000070,
  0x1100004001100004077cc7c7c, 0x5500005000000000000000, 0x700000000000000000000000000000, 0xcc0000c007700,
  0x0, 0xcc0000c0099cc9cc0000cc0000000, 0xc0011ccccc0000c0c99cc9c9cc9cc000, 0x1100004011cccccccccc000000cc0000,
  0x5000000000000000000000110000400, 0x55000, 0x1100004007700007000000000000, 0x5500005000000000000000000,
  0x0, 0x1100004007700007, 0x0, 0x30000000000030000000000000000,
  0x70500, 0x8000000000000000000000, 0x999000000000000aa0000, 0x0,
  0x0, 0x30000000000000000000000000000, 0x0, 0x300000a000000000a000000000000,
  0xa00000000aa0a0000070500, 0xc200000000000000000000, 0x202000000000000070000, 0xa00000000000000,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0xdd0000, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0xc05000003000000000000, 0x522000000000000000000, 0x0,
  0x0, 0x0, 0x0, 0x30000000520000000000000000000,
  0x90c0000000000, 0x500000003000000000000, 0x520000000200000000800, 0x0,
  0x0, 0x0, 0x0, 0x207702000000070000000000,
  0x2775e2000700070000000000, 0xa0000000a0000000000000, 0x20002200000a0a0000aa0000, 0x6000000000520000000200000000000,
  0x2004000400000000000, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x220005200bb66b440000220000000000,
  0x44774740000207bb66b6b36b68000005, 0xe0449944433292000000270000700, 0x770000e00770, 0x28000050,
  0x2200002004400002000000000000000, 0x0, 0x9000e990000000000000000000000000, 0x6e693339969000000290000b00ee99e9,
  0x9e9e0000e0eee66e6e66e66333399ee6, 0xe0ee99e9999299000000e90000e00ee9, 0xb44433332bb000000ee0000e00ee0000, 0xe663333b2ee66e663336266335555e4b,
  0xe90000e00ee99e9e0000eeee66e6e66, 0xee99e9e0000e0eee99e9e99e9900000, 0xe0ee99e9e99e99000000ee0000e0, 0x700000700000000ee0000e00ee,
  0x52a00005, 0x70074aa7a700007070000000000000, 0x7700007074aa7a43a2aa0000002700, 0x500000000000000000000007700007,
  0x5a00, 0x2a00002007a0000a00000000000, 0x0, 0xcc44400002c000000000000000000000,
  0x20799669663626600000022000020094, 0x4332c200000027000070044774740000, 0x7700007007700007044cc44, 0xaa0000a000000000000,
  0x70000700000000000000000000000000, 0xaa0000a007, 0x5500005, 0xaa0000a00770000700000000000000,
  0x0, 0xebe3b2bb000000000000000000000000, 0xee66e6e3336ebb0000002b000020eebb, 0xeebbebe0000e0eee66e6e66e6e3333bb,
  0xe0eebbeb43b2bb000000e70000e00, 0xee88e8b3333288000000ee0000e00ee0, 0xe66e6e338888ee88e6e3388e8b335555, 0xeb0000e00eebbebe00bebeee66e6,
  0x66e6e66e6633bbbbeebbebe33bbebb00, 0xb000000ee0000e00ee99e9e0000e0eee, 0xee0000e00ee0000e0eebbebebbeb, 0xe6e33bbebb3355bbeebbebb33bbbbb00,
  0x9e9e0000eeee66e6e66e6633bbbbeeb6, 0xeee99e9e99e99000000ee0000e00ee9, 0x99e99000000ee0000e00ee99e9e0000e, 0xc000000ee0000e00ee0000e0ee99e9e,
  0x900000002c000020099cc9c9000c9, 0xc7c70000409000000000000000000990, 0x7084cc4cc3c2cc00000097000090084c, 0x770000b01770000,
  0x2c0000500000, 0x2007c000020000000000000000000, 0x2c0, 0x99900000000000000000000000000000,
  0x33c96900000029000020091999990000, 0x401996696966966333ccc99669693, 0x94999999900000099000070044991910, 0x33c2cc00000077000040077000040449,
  0x33cc9966969333626633555c99cc9c43, 0x900119999900009999669696696633, 0x99900009091199999999990000009900, 0x1199999999990000009900009001199,
  0x70000007000000001100004001100004, 0xcc00005000000, 0x7cc7c700007070000000000000000000, 0x7077cc7c7cc7cc000000cc00009007,
  0x7700007007700, 0x5500005000, 0xc0000c00770000700000000000000000, 0xc,
  0xcc000000000000000000000000000, 0xc969cc9cc000000cc0000c0099cc9cc0, 0x27000070044cc4cc000040c99c, 0x7700007007700007044cc4cccc2cc,
  0x5a00005000000000000000000, 0x0, 0xaa0000a007700007, 0x5500005000000,
  0xa00770000700000000000000000000, 0xaa00, 0x32000000000000000000000000000000, 0x63336266000000270000204466444332,
  0x40000207bb66b6b66b66333388bb66b6, 0x49944433299000000770000700447747, 0x43333288000000770000700770000704, 0x338888bb88b6b3388888335555bb8848,
  0x2004499699009299bb66b6b66b66, 0x66663339994466666333926900000029, 0x9900007004499999000040911666666, 0x7007700007044994999999900000,
  0x62663355554466444333323200000077, 0x991166666666663333324466666333, 0x99999999000000990000900119999900, 0x990000900119999900009091199,
  0x110000400110000401199999999990, 0xcc0000c00990000900000, 0xc01000000000000000000000000000, 0x7ccccccc000000cc000090077cc7cc00,
  0x1100004001100004077cc, 0x5c0000500000000000, 0x77000070000000000000000000000000, 0xcc0000c00,
  0x0, 0xc000000cc0000c0099cc9cc0000cc000, 0xc0011ccccc0000c0c99cc9c9cc9c, 0x4001100004011cccccccccc000000cc,
  0xc0000c01000000000070000000011000, 0x6, 0xcc000090077cc7c700007010000000, 0x100004001100004077cc7c7cc7cc0000,
  0x550000500000000000000000000001, 0x0, 0xcc0000c00770000700000, 0x0,
  0xc0099cc9cc0000cc000000000000000, 0xcc0000c0c99cc9c9cc9cc000000cc000, 0x11cccccccccc000000cc0000c0011ccc, 0x11000040011000040,
  0x5500005000000, 0x400770000700000000000000000000, 0x50000500000000000000000000001100, 0x5,
  0x110000400770000700000000, 0x0, 0x0, 0x50000330000,
  0x4400000000000000000000, 0x900000000000000000000000000, 0x0, 0x0,
  0x0, 0x0, 0x400004400000000000000000000, 0x4000000050000330000,
  0xcc0000004400000000000000000000, 0xc000000007000000000000000000, 0xa0000000000000000000, 0xa000000000000000000,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0xaa0000000000000000000000000000, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0xc000000000000000000000000000, 0xcc0c0000000c000000000000000000,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x9400000074000000000000000000,
  0x4400000000000000000000, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x990000000000000000000000000000, 0x0, 0x0,
  0x0, 0x0, 0xaa0000004400000000000000000000, 0x0,
  0xcc0000000000000000000000000000, 0xc400000000000000000000000000, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x77000000000000,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x4400000000000000000000, 0x0, 0x0, 0x0,
  0x0, 0x0, 0xc000000000000000000000000000, 0xcc0c0000000c000000000000000000,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x9400000074000000000000000000,
  0x4400000000000000000000, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0, 0x0,
  0x0, 0x0, 0x0
]

def splitShiftAux : Poly → Nat → Nat → List Nat → List Poly → Poly × List Poly
  | [], _, _, _, moved => ([], moved)
  | (k, v) :: rest, 0, _, [], moved => ((k, v) :: rest, moved)
  | (k, v) :: rest, 0, _, w :: ws, moved =>
    let s := w % 16
    if s == 0 then
      match splitShiftAux rest 31 (w / 16) ws moved with
      | (stay, mv) => ((k, v) :: stay, mv)
    else
      splitShiftAux rest 31 (w / 16) ws ([(rotN s k, v)] :: moved)
  | (k, v) :: rest, rem + 1, w, ws, moved =>
    let s := w % 16
    if s == 0 then
      match splitShiftAux rest rem (w / 16) ws moved with
      | (stay, mv) => ((k, v) :: stay, mv)
    else
      splitShiftAux rest rem (w / 16) ws ([(rotN s k, v)] :: moved)

def mergePairs : List Poly → List Poly
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeAdd x y :: mergePairs rest

def mergeAllAux : Nat → List Poly → Poly
  | 0, xs => xs.foldl mergeAdd []
  | n + 1, xs =>
    match xs with
    | [] => []
    | [x] => x
    | _ => mergeAllAux n (mergePairs xs)

def applyShifts (p : Poly) (ws : List Nat) : Poly :=
  match splitShiftAux p 0 0 ws [] with
  | (stay, moved) => mergeAdd stay (mergeAllAux 14 moved)

def intNonneg : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intGeOne : Int → Bool
  | Int.ofNat (_ + 1) => true
  | _ => false

def checkPoly (hasLin : Bool) : Poly → Bool
  | [] => hasLin
  | (k, (a, b)) :: rest =>
    if intNonneg a && intNonneg b then
      checkPoly (hasLin || (k == 1 && intGeOne a)) rest
    else false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cert_eq_true : checkPoly false (applyShifts buildF0 shiftWitness) = true := by
  decide +kernel

-- ============================================================
-- Soundness of the polynomial ring & shift-witness evaluator
-- ============================================================

noncomputable def evalZPhi (φ : ℝ) (v : ZPhi) : ℝ := (v.1 : ℝ) + (v.2 : ℝ) * φ

noncomputable def evalMon (x : Fin 15 → ℝ) (k : Nat) : ℝ :=
  ∏ i : Fin 15, (x i) ^ ((k / pow4 i.val) % 4)

noncomputable def evalPoly (φ : ℝ) (x : Fin 15 → ℝ) : Poly → ℝ
  | [] => 0
  | (k, v) :: rest => evalZPhi φ v * evalMon x k + evalPoly φ x rest

noncomputable def cycEvalMon (x : Fin 15 → ℝ) (k : Nat) : ℝ :=
  ∑ b : Fin 15, evalMon (fun j => x (j + b)) k

noncomputable def cycEvalPoly (φ : ℝ) (x : Fin 15 → ℝ) : Poly → ℝ
  | [] => 0
  | (k, v) :: rest => evalZPhi φ v * cycEvalMon x k + cycEvalPoly φ x rest

private lemma evalZPhi_add (φ : ℝ) (u v : ZPhi) :
    evalZPhi φ (zAdd u v) = evalZPhi φ u + evalZPhi φ v := by
  dsimp [evalZPhi, zAdd]; push_cast; ring

private lemma evalZPhi_scaleNegPhiSq {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (v : ZPhi) :
    evalZPhi φ (zScaleNegPhiSq v) = -(φ ^ 2) * evalZPhi φ v := by
  dsimp [evalZPhi, zScaleNegPhiSq]; push_cast
  linear_combination ((v.1 : ℝ) + (v.2 : ℝ) * (φ + 1)) * hφ

private lemma evalZPhi_scaleInt (φ : ℝ) (c : Int) (v : ZPhi) :
    evalZPhi φ (zScaleInt c v) = (c : ℝ) * evalZPhi φ v := by
  dsimp [evalZPhi, zScaleInt]; push_cast; ring

private lemma evalZPhi_scalePhi11 {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (v : ZPhi) :
    evalZPhi φ (zScalePhi11 v) = φ ^ 11 * evalZPhi φ v := by
  have h11 : φ ^ 11 = 55 + 89 * φ := by
    have h2 : φ ^ 2 = 1 + φ := by linarith
    have h3 : φ ^ 3 = 1 + 2 * φ := by linear_combination φ * h2 + h2
    have h4 : φ ^ 4 = 2 + 3 * φ := by linear_combination φ * h3 + 2 * h2
    have h6 : φ ^ 6 = 5 + 8 * φ := by linear_combination (φ ^ 3) * h3 + (1 + 2 * φ) * h3 + 4 * h2
    have h10 : φ ^ 10 = 34 + 55 * φ := by
      linear_combination (φ ^ 4) * h6 + (5 + 8 * φ) * h4 + 24 * h2
    linear_combination φ * h10 + 55 * h2
  dsimp [evalZPhi, zScalePhi11]; push_cast
  linear_combination -((v.1 : ℝ) + (v.2 : ℝ) * φ) * h11 - 89 * (v.2 : ℝ) * hφ

private lemma evalZPhi_scalePhi13 {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (v : ZPhi) :
    evalZPhi φ (zScalePhi13 v) = φ ^ 13 * evalZPhi φ v := by
  have h13 : φ ^ 13 = 144 + 233 * φ := by
    have h2 : φ ^ 2 = 1 + φ := by linarith
    have h3 : φ ^ 3 = 1 + 2 * φ := by linear_combination φ * h2 + h2
    have h4 : φ ^ 4 = 2 + 3 * φ := by linear_combination φ * h3 + 2 * h2
    have h6 : φ ^ 6 = 5 + 8 * φ := by linear_combination (φ ^ 3) * h3 + (1 + 2 * φ) * h3 + 4 * h2
    have h10 : φ ^ 10 = 34 + 55 * φ := by
      linear_combination (φ ^ 4) * h6 + (5 + 8 * φ) * h4 + 24 * h2
    have h12 : φ ^ 12 = 89 + 144 * φ := by
      linear_combination (φ ^ 2) * h10 + (34 + 55 * φ) * h2 + 55 * h2
    linear_combination φ * h12 + 144 * h2
  dsimp [evalZPhi, zScalePhi13]; push_cast
  linear_combination -((v.1 : ℝ) + (v.2 : ℝ) * φ) * h13 - 233 * (v.2 : ℝ) * hφ


private lemma evalPoly_mergeAddAux (φ : ℝ) (x : Fin 15 → ℝ)
    (k1 : Nat) (v1 : ZPhi) (xs : Poly) (recX : Poly → Poly)
    (hrec : ∀ ys, evalPoly φ x (recX ys) = evalPoly φ x xs + evalPoly φ x ys) :
    ∀ ys : Poly, evalPoly φ x (mergeAddAux k1 v1 xs recX ys) =
      evalZPhi φ v1 * evalMon x k1 + evalPoly φ x xs + evalPoly φ x ys
  | [] => by simp [mergeAddAux, evalPoly]
  | (k2, v2) :: ys => by
    dsimp only [mergeAddAux]
    split_ifs with h1 h2 h0
    · simp only [evalPoly]; rw [hrec]; simp only [evalPoly]; ring
    · simp only [evalPoly]; rw [evalPoly_mergeAddAux φ x k1 v1 xs recX hrec ys]; ring
    · have hk : k1 = k2 := by simp only [Nat.blt_eq] at h1 h2; omega
      subst hk
      simp only [Bool.and_eq_true, beq_iff_eq] at h0
      have hv' : evalZPhi φ v1 + evalZPhi φ v2 = 0 := by
        have := evalZPhi_add φ v1 v2
        dsimp only [evalZPhi] at this ⊢
        rw [h0.1, h0.2] at this
        simp at this; linarith
      rw [hrec]; simp only [evalPoly]
      linear_combination -(evalMon x k1) * hv'
    · have hk : k1 = k2 := by simp only [Nat.blt_eq] at h1 h2; omega
      subst hk
      simp only [evalPoly]
      rw [hrec]
      have hadd := evalZPhi_add φ v1 v2
      dsimp only [evalZPhi] at hadd ⊢
      linear_combination (evalMon x k1) * hadd

private lemma evalPoly_mergeAdd (φ : ℝ) (x : Fin 15 → ℝ) :
    ∀ xs ys : Poly, evalPoly φ x (mergeAdd xs ys) = evalPoly φ x xs + evalPoly φ x ys
  | [], ys => by simp [mergeAdd, evalPoly]
  | (k1, v1) :: xs, ys => by
    dsimp only [mergeAdd]
    rw [evalPoly_mergeAddAux φ x k1 v1 xs (mergeAdd xs) (evalPoly_mergeAdd φ x xs) ys]
    simp only [evalPoly]

private lemma cycEvalPoly_eq_sum_evalPoly (φ : ℝ) (x : Fin 15 → ℝ) (p : Poly) :
    cycEvalPoly φ x p = ∑ b : Fin 15, evalPoly φ (fun j => x (j + b)) p := by
  induction p with
  | nil => simp [cycEvalPoly, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [cycEvalPoly, evalPoly, ih, Finset.sum_add_distrib, ← Finset.mul_sum, cycEvalMon]

private lemma cycEvalPoly_mergeAdd (φ : ℝ) (x : Fin 15 → ℝ) (xs ys : Poly) :
    cycEvalPoly φ x (mergeAdd xs ys) = cycEvalPoly φ x xs + cycEvalPoly φ x ys := by
  rw [cycEvalPoly_eq_sum_evalPoly, cycEvalPoly_eq_sum_evalPoly, cycEvalPoly_eq_sum_evalPoly,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun b _ => evalPoly_mergeAdd φ _ xs ys)

private lemma pow4_eq (i : Fin 15) : pow4 i.val = 4 ^ i.val := by
  fin_cases i <;> decide

private lemma digit_add_pow4 (k : Nat) (idx : Fin 15) (hnc : (k / pow4 idx.val) % 4 < 3)
    (j : Fin 15) :
    ((k + pow4 idx.val) / pow4 j.val) % 4 =
      if j = idx then (k / pow4 idx.val) % 4 + 1 else (k / pow4 j.val) % 4 := by
  rw [pow4_eq idx, pow4_eq j]
  rw [pow4_eq idx] at hnc
  by_cases hji : j = idx
  · subst hji
    rw [if_pos rfl]
    have hpos : 0 < 4 ^ j.val := by positivity
    rw [Nat.add_div_right _ hpos]
    omega
  · rw [if_neg hji]
    by_cases hlt : j.val < idx.val
    · have hdiv : 4 ^ (j.val + 1) ∣ 4 ^ idx.val := Nat.pow_dvd_pow 4 (by omega)
      rcases hdiv with ⟨q, hq⟩
      have hpow : 4 ^ (j.val + 1) = 4 ^ j.val * 4 := by rw [pow_succ]
      rw [hpow] at hq
      have hpos : 0 < 4 ^ j.val := by positivity
      have hmul : 4 ^ idx.val = (4 * q) * 4 ^ j.val := by linarith
      rw [hmul, Nat.add_mul_div_right _ _ hpos]
      omega
    · have hgt : idx.val < j.val := by
        have hne : j.val ≠ idx.val := fun h => hji (Fin.ext h)
        omega
      have hdiv : 4 ^ (idx.val + 1) ∣ 4 ^ j.val := Nat.pow_dvd_pow 4 (by omega)
      rcases hdiv with ⟨q, hq⟩
      have hrem : k % 4 ^ j.val + 4 ^ idx.val < 4 ^ j.val := by
        have hstep : 4 ^ (idx.val + 1) = 4 * 4 ^ idx.val := by rw [pow_succ]; ring
        have hqpos : 1 ≤ q := by
          rcases q with _ | q'
          · simp at hq
          · omega
        have hdiv_r : (k % 4 ^ j.val) / 4 ^ idx.val % 4 = (k / 4 ^ idx.val) % 4 := by
          have hdvd : 4 ^ (idx.val + 1) ∣ 4 ^ j.val := Nat.pow_dvd_pow 4 (by omega)
          rcases hdvd with ⟨m, hm⟩
          have h1 : k = 4 ^ j.val * (k / 4 ^ j.val) + k % 4 ^ j.val := (Nat.div_add_mod k _).symm
          have h2 : 4 ^ j.val * (k / 4 ^ j.val) = (4 * (m * (k / 4 ^ j.val))) * 4 ^ idx.val := by
            rw [hm, pow_succ]; ring
          have hpos : 0 < 4 ^ idx.val := by positivity
          conv_rhs => rw [h1, h2, Nat.add_comm, Nat.add_mul_div_right _ _ hpos]
          omega
        have hmod_lt : k % 4 ^ j.val < 4 ^ j.val := Nat.mod_lt _ (by positivity)
        have hq2 : (k % 4 ^ j.val) / 4 ^ (idx.val + 1) < q := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          linarith [hq]
        have h3 : (k % 4 ^ j.val) / 4 ^ idx.val =
            4 * ((k % 4 ^ j.val) / 4 ^ (idx.val + 1)) + ((k % 4 ^ j.val) / 4 ^ idx.val) % 4 := by
          have : 4 ^ (idx.val + 1) = 4 ^ idx.val * 4 := by rw [pow_succ]
          rw [this, ← Nat.div_div_eq_div_mul]
          omega
        have h4 : k % 4 ^ j.val =
            4 ^ idx.val * ((k % 4 ^ j.val) / 4 ^ idx.val) + (k % 4 ^ j.val) % 4 ^ idx.val :=
          (Nat.div_add_mod _ _).symm
        have h5 : (k % 4 ^ j.val) % 4 ^ idx.val < 4 ^ idx.val := Nat.mod_lt _ (by positivity)
        have h6 : (k % 4 ^ j.val) / 4 ^ idx.val + 2 ≤ 4 * q := by omega
        have h7 : 4 ^ idx.val * ((k % 4 ^ j.val) / 4 ^ idx.val + 2) ≤ 4 ^ idx.val * (4 * q) :=
          Nat.mul_le_mul_left _ h6
        have h8 : 4 ^ idx.val * (4 * q) = 4 ^ j.val := by rw [hq, pow_succ]; ring
        have h9 : 4 ^ idx.val * ((k % 4 ^ j.val) / 4 ^ idx.val + 2) =
            4 ^ idx.val * ((k % 4 ^ j.val) / 4 ^ idx.val) + 4 ^ idx.val + 4 ^ idx.val := by ring
        omega
      have hdiv_eq : (k + 4 ^ idx.val) / 4 ^ j.val = k / 4 ^ j.val := by
        have h1 : k + 4 ^ idx.val = (k % 4 ^ j.val + 4 ^ idx.val) + 4 ^ j.val * (k / 4 ^ j.val) := by
          have := Nat.div_add_mod k (4 ^ j.val); omega
        rw [h1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem, zero_add]
      rw [hdiv_eq]

private lemma evalMon_add_pow4 (x : Fin 15 → ℝ) (k : Nat) (idx : Fin 15)
    (hnc : (k / pow4 idx.val) % 4 < 3) :
    evalMon x (k + pow4 idx.val) = x idx * evalMon x k := by
  dsimp only [evalMon]
  have hcongr : ∏ i : Fin 15, (x i) ^ (((k + pow4 idx.val) / pow4 i.val) % 4) =
      ∏ i : Fin 15, (if i = idx then x idx * (x i) ^ ((k / pow4 i.val) % 4)
        else (x i) ^ ((k / pow4 i.val) % 4)) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [digit_add_pow4 k idx hnc i]
    split_ifs with hi
    · subst hi; rw [pow_succ']
    · rfl
  rw [hcongr]
  have hmem : idx ∈ (Finset.univ : Finset (Fin 15)) := Finset.mem_univ idx
  rw [← Finset.mul_prod_erase _ _ hmem, if_pos rfl]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin 15)) (fun i => (x i) ^ ((k / pow4 i.val) % 4)) hmem]
  rw [mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  rw [if_neg (Finset.mem_erase.mp hi).1]


private def polyDegLe (cap : Fin 15 → Nat) (p : Poly) : Prop :=
  ∀ kv ∈ p, kv.1 < 1073741824 ∧ ∀ i : Fin 15, (kv.1 / pow4 i.val) % 4 ≤ cap i

private lemma polyDegLe_mono {c1 c2 : Fin 15 → Nat} (hle : ∀ i, c1 i ≤ c2 i)
    {p : Poly} (hp : polyDegLe c1 p) : polyDegLe c2 p :=
  fun kv hkv => ⟨(hp kv hkv).1, fun i => le_trans ((hp kv hkv).2 i) (hle i)⟩

private lemma polyDegLe_mergeAddAux {cap : Fin 15 → Nat}
    (k1 : Nat) (v1 : ZPhi) (xs : Poly) (recX : Poly → Poly)
    (hk1 : k1 < 1073741824 ∧ ∀ i : Fin 15, (k1 / pow4 i.val) % 4 ≤ cap i)
    (hxs : polyDegLe cap xs)
    (hrec : ∀ ys, polyDegLe cap ys → polyDegLe cap (recX ys)) :
    ∀ ys : Poly, polyDegLe cap ys → polyDegLe cap (mergeAddAux k1 v1 xs recX ys)
  | [], _ => by
    intro kv hkv
    simp only [mergeAddAux, List.mem_cons] at hkv
    rcases hkv with rfl | hmem
    · exact hk1
    · exact hxs kv hmem
  | (k2, v2) :: ys, hys => by
    have hk2 : k2 < 1073741824 ∧ ∀ i : Fin 15, (k2 / pow4 i.val) % 4 ≤ cap i :=
      hys (k2, v2) (List.mem_cons_self ..)
    have hys_tl : polyDegLe cap ys := fun kv hkv => hys kv (List.mem_cons_of_mem _ hkv)
    intro kv hkv
    dsimp only [mergeAddAux] at hkv
    split_ifs at hkv with h1 h2 h0
    · simp only [List.mem_cons] at hkv
      rcases hkv with rfl | hmem
      · exact hk1
      · exact hrec ((k2, v2) :: ys) hys kv hmem
    · simp only [List.mem_cons] at hkv
      rcases hkv with rfl | hmem
      · exact hk2
      · exact polyDegLe_mergeAddAux k1 v1 xs recX hk1 hxs hrec ys hys_tl kv hmem
    · exact hrec ys hys_tl kv hkv
    · simp only [List.mem_cons] at hkv
      rcases hkv with rfl | hmem
      · exact hk1
      · exact hrec ys hys_tl kv hmem

private lemma polyDegLe_mergeAdd {cap : Fin 15 → Nat} :
    ∀ xs ys : Poly, polyDegLe cap xs → polyDegLe cap ys → polyDegLe cap (mergeAdd xs ys)
  | [], ys, _, hys => hys
  | (k1, v1) :: xs, ys, hxs, hys => by
    dsimp only [mergeAdd]
    exact polyDegLe_mergeAddAux k1 v1 xs (mergeAdd xs)
      (hxs (k1, v1) (List.mem_cons_self ..))
      (fun kv hkv => hxs kv (List.mem_cons_of_mem _ hkv))
      (fun zs hzs => polyDegLe_mergeAdd xs zs (fun kv hkv => hxs kv (List.mem_cons_of_mem _ hkv)) hzs)
      ys hys

private lemma polyDegLe_map_val {cap : Fin 15 → Nat} (f : ZPhi → ZPhi) {p : Poly}
    (hp : polyDegLe cap p) : polyDegLe cap (p.map fun (k, v) => (k, f v)) := by
  intro kv hkv
  rcases List.mem_map.mp hkv with ⟨⟨k, v⟩, hmem, rfl⟩
  exact hp (k, v) hmem

private lemma add_pow4_lt (k : Nat) (hk : k < 1073741824) (idx : Fin 15)
    (hnc : (k / pow4 idx.val) % 4 < 3) : k + pow4 idx.val < 1073741824 := by
  rw [pow4_eq idx] at hnc ⊢
  have h15 : (1073741824 : Nat) = 4 ^ 15 := by decide
  rw [h15] at hk ⊢
  have hsplit : 4 ^ 15 = 4 ^ (idx.val + 1) * 4 ^ (14 - idx.val) := by
    rw [← pow_add]; congr 1; omega
  have hpos1 : 0 < 4 ^ (idx.val + 1) := by positivity
  have hq_lt : k / 4 ^ (idx.val + 1) < 4 ^ (14 - idx.val) := by
    rw [Nat.div_lt_iff_lt_mul hpos1]; rw [hsplit] at hk; linarith
  have hdiv : k / 4 ^ idx.val = 4 * (k / 4 ^ (idx.val + 1)) + (k / 4 ^ idx.val) % 4 := by
    have hpow : 4 ^ (idx.val + 1) = 4 ^ idx.val * 4 := by rw [pow_succ]
    rw [hpow, ← Nat.div_div_eq_div_mul]; omega
  have hdecomp : k = 4 ^ idx.val * (k / 4 ^ idx.val) + k % 4 ^ idx.val := (Nat.div_add_mod _ _).symm
  have hrem : k % 4 ^ idx.val < 4 ^ idx.val := Nat.mod_lt _ (by positivity)
  have hstep : 4 ^ idx.val * (k / 4 ^ idx.val + 2) ≤ 4 ^ (idx.val + 1) * (k / 4 ^ (idx.val + 1) + 1) := by
    have hle : k / 4 ^ idx.val + 2 ≤ 4 * (k / 4 ^ (idx.val + 1) + 1) := by omega
    calc 4 ^ idx.val * (k / 4 ^ idx.val + 2)
        ≤ 4 ^ idx.val * (4 * (k / 4 ^ (idx.val + 1) + 1)) := Nat.mul_le_mul_left _ hle
      _ = 4 ^ (idx.val + 1) * (k / 4 ^ (idx.val + 1) + 1) := by rw [pow_succ]; ring
  have hbound : 4 ^ (idx.val + 1) * (k / 4 ^ (idx.val + 1) + 1) ≤ 4 ^ 15 := by
    rw [hsplit]
    exact Nat.mul_le_mul_left _ (by omega)
  have hcalc : k + 4 ^ idx.val < 4 ^ idx.val * (k / 4 ^ idx.val + 2) := by
    have : 4 ^ idx.val * (k / 4 ^ idx.val + 2) = 4 ^ idx.val * (k / 4 ^ idx.val) + 4 ^ idx.val + 4 ^ idx.val := by ring
    omega
  omega

private lemma polyDegLe_shiftVarRaw {cap : Fin 15 → Nat} (idx : Fin 15) (hcap : cap idx < 3)
    {p : Poly} (hp : polyDegLe cap p) :
    polyDegLe (Function.update cap idx (cap idx + 1)) (shiftVarRaw idx.val p) := by
  intro kv hkv
  rcases List.mem_map.mp hkv with ⟨⟨k, v⟩, hmem, rfl⟩
  have h1 := hp (k, v) hmem
  have hnc : (k / pow4 idx.val) % 4 < 3 := lt_of_le_of_lt (h1.2 idx) hcap
  refine ⟨add_pow4_lt k h1.1 idx hnc, fun j => ?_⟩
  rw [digit_add_pow4 k idx hnc j]
  by_cases hji : j = idx
  · subst hji; simp only [Function.update_self]; exact Nat.add_le_add_right (h1.2 j) 1
  · simp only [if_neg hji, Function.update_of_ne hji]; exact h1.2 j

private lemma polyDegLe_mul1xRaw {cap : Fin 15 → Nat} (idx : Fin 15) (hcap : cap idx < 3)
    {p : Poly} (hp : polyDegLe cap p) :
    polyDegLe (Function.update cap idx (cap idx + 1)) (mul1xRaw idx.val p) := by
  dsimp only [mul1xRaw]
  apply polyDegLe_mergeAdd
  · refine polyDegLe_mono (fun j => ?_) hp
    by_cases hji : j = idx
    · subst hji; simp
    · simp [Function.update_of_ne hji]
  · exact polyDegLe_shiftVarRaw idx hcap hp

private lemma evalPoly_shiftVarRaw (φ : ℝ) (x : Fin 15 → ℝ) (idx : Fin 15) (p : Poly)
    (hnc : ∀ kv ∈ p, (kv.1 / pow4 idx.val) % 4 < 3) :
    evalPoly φ x (shiftVarRaw idx.val p) = x idx * evalPoly φ x p := by
  induction p with
  | nil => simp [shiftVarRaw, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [shiftVarRaw, List.map_cons, evalPoly]
    have htl := ih (fun kv hkv => hnc kv (List.mem_cons_of_mem _ hkv))
    simp only [shiftVarRaw] at htl
    rw [htl, evalMon_add_pow4 x k idx (hnc (k, v) (List.mem_cons_self ..))]
    ring

private lemma evalPoly_mul1xRaw (φ : ℝ) (x : Fin 15 → ℝ) (idx : Fin 15) (p : Poly)
    (hnc : ∀ kv ∈ p, (kv.1 / pow4 idx.val) % 4 < 3) :
    evalPoly φ x (mul1xRaw idx.val p) = (1 + x idx) * evalPoly φ x p := by
  dsimp only [mul1xRaw]
  rw [evalPoly_mergeAdd, evalPoly_shiftVarRaw φ x idx p hnc]
  ring

private lemma evalPoly_scaleNegPhiSq {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (x : Fin 15 → ℝ) (p : Poly) :
    evalPoly φ x (scaleNegPhiSq p) = -(φ ^ 2) * evalPoly φ x p := by
  induction p with
  | nil => simp [scaleNegPhiSq, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [scaleNegPhiSq, List.map_cons, evalPoly]
    simp only [scaleNegPhiSq] at ih
    rw [ih, evalZPhi_scaleNegPhiSq hφ]; ring

private lemma evalPoly_scalePhi11 {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (x : Fin 15 → ℝ) (p : Poly) :
    evalPoly φ x (scalePhi11 p) = φ ^ 11 * evalPoly φ x p := by
  induction p with
  | nil => simp [scalePhi11, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [scalePhi11, List.map_cons, evalPoly]
    simp only [scalePhi11] at ih
    rw [ih, evalZPhi_scalePhi11 hφ]; ring

private lemma evalPoly_scalePhi13 {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (x : Fin 15 → ℝ) (p : Poly) :
    evalPoly φ x (scalePhi13 p) = φ ^ 13 * evalPoly φ x p := by
  induction p with
  | nil => simp [scalePhi13, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [scalePhi13, List.map_cons, evalPoly]
    simp only [scalePhi13] at ih
    rw [ih, evalZPhi_scalePhi13 hφ]; ring

private lemma splitA_spec (φ : ℝ) (x : Fin 15 → ℝ) (p : Poly)
    (hnc : ∀ kv ∈ p, (kv.1 / pow4 14) % 4 < 3) :
    evalPoly φ x (splitA p).1 + evalPoly φ x (splitA p).2 = (3 + 2 * x 14) * evalPoly φ x p := by
  induction p with
  | nil => simp [splitA, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have htl := ih (fun kv hkv => hnc kv (List.mem_cons_of_mem _ hkv))
    have hk := hnc (k, v) (List.mem_cons_self ..)
    have hmon := evalMon_add_pow4 x k 14 hk
    have hp14 : pow4 (14 : Fin 15).val = 268435456 := rfl
    rw [hp14] at hmon
    dsimp only [splitA]
    simp only [evalPoly, evalZPhi_scaleInt]
    rw [hmon]
    have h3 : ((3 : Int) : ℝ) = 3 := by norm_num
    have h2 : ((2 : Int) : ℝ) = 2 := by norm_num
    rw [h3, h2]
    linear_combination htl

private lemma splitA_degLe {cap : Fin 15 → Nat} (h14 : cap 14 < 3) {p : Poly} (hp : polyDegLe cap p) :
    polyDegLe (Function.update cap 14 (cap 14 + 1)) (splitA p).1 ∧
    polyDegLe (Function.update cap 14 (cap 14 + 1)) (splitA p).2 := by
  induction p with
  | nil => constructor <;> (intro _ h; cases h)
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have h1 := hp (k, v) (List.mem_cons_self ..)
    have htl := ih (fun kv hkv => hp kv (List.mem_cons_of_mem _ hkv))
    have hnc : (k / pow4 (14 : Fin 15).val) % 4 < 3 := lt_of_le_of_lt (h1.2 14) h14
    constructor
    · intro kv hkv
      dsimp only [splitA] at hkv
      simp only [List.mem_cons] at hkv
      rcases hkv with rfl | hmem
      · refine ⟨h1.1, fun j => ?_⟩
        by_cases hj : j = 14
        · subst hj; simp only [Function.update_self]; exact Nat.le_succ_of_le (h1.2 14)
        · simp only [Function.update_of_ne hj]; exact h1.2 j
      · exact htl.1 kv hmem
    · intro kv hkv
      dsimp only [splitA] at hkv
      simp only [List.mem_cons] at hkv
      rcases hkv with rfl | hmem
      · have hp14 : (268435456 : Nat) = pow4 (14 : Fin 15).val := rfl
        rw [hp14]
        refine ⟨add_pow4_lt k h1.1 14 hnc, fun j => ?_⟩
        rw [digit_add_pow4 k 14 hnc j]
        by_cases hj : j = 14
        · subst hj; simp only [Function.update_self]; exact Nat.add_le_add_right (h1.2 14) 1
        · simp only [if_neg hj, Function.update_of_ne hj]; exact h1.2 j
      · exact htl.2 kv hmem

private lemma splitC_spec (φ : ℝ) (x : Fin 15 → ℝ) (p : Poly)
    (hnc13 : ∀ kv ∈ p, (kv.1 / pow4 13) % 4 < 3)
    (hnc14 : ∀ kv ∈ p, (kv.1 / pow4 14) % 4 < 3) :
    evalPoly φ x (splitC p).1 + evalPoly φ x (splitC p).2.1 + evalPoly φ x (splitC p).2.2 =
      (-6 - 2 * x 13 - 2 * x 14) * evalPoly φ x p := by
  induction p with
  | nil => simp [splitC, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have htl := ih (fun kv hkv => hnc13 kv (List.mem_cons_of_mem _ hkv))
      (fun kv hkv => hnc14 kv (List.mem_cons_of_mem _ hkv))
    have hmon13 := evalMon_add_pow4 x k 13 (hnc13 (k, v) (List.mem_cons_self ..))
    have hmon14 := evalMon_add_pow4 x k 14 (hnc14 (k, v) (List.mem_cons_self ..))
    have hp13 : pow4 (13 : Fin 15).val = 67108864 := rfl
    have hp14 : pow4 (14 : Fin 15).val = 268435456 := rfl
    rw [hp13] at hmon13
    rw [hp14] at hmon14
    dsimp only [splitC]
    simp only [evalPoly, evalZPhi_scaleInt]
    rw [hmon13, hmon14]
    have hm6 : ((-6 : Int) : ℝ) = -6 := by norm_num
    have hm2 : ((-2 : Int) : ℝ) = -2 := by norm_num
    rw [hm6, hm2]
    linear_combination htl

private lemma splitC_degLe {cap : Fin 15 → Nat} (h13 : cap 13 < 3) (h14 : cap 14 < 3)
    {p : Poly} (hp : polyDegLe cap p) :
    let cap' := Function.update (Function.update cap 13 (cap 13 + 1)) 14 (cap 14 + 1)
    polyDegLe cap' (splitC p).1 ∧ polyDegLe cap' (splitC p).2.1 ∧ polyDegLe cap' (splitC p).2.2 := by
  induction p with
  | nil => refine ⟨?_, ?_, ?_⟩ <;> (intro _ h; cases h)
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have h1 := hp (k, v) (List.mem_cons_self ..)
    have htl := ih (fun kv hkv => hp kv (List.mem_cons_of_mem _ hkv))
    have hnc13 : (k / pow4 (13 : Fin 15).val) % 4 < 3 := lt_of_le_of_lt (h1.2 13) h13
    have hnc14 : (k / pow4 (14 : Fin 15).val) % 4 < 3 := lt_of_le_of_lt (h1.2 14) h14
    refine ⟨?_, ?_, ?_⟩
    · intro kv hkv
      dsimp only [splitC] at hkv
      simp only [List.mem_cons] at hkv
      rcases hkv with rfl | hmem
      · refine ⟨h1.1, fun j => ?_⟩
        by_cases hj14 : j = 14
        · subst hj14; simp only [Function.update_self]; exact Nat.le_succ_of_le (h1.2 14)
        · simp only [Function.update_of_ne hj14]
          by_cases hj13 : j = 13
          · subst hj13; simp only [Function.update_self]; exact Nat.le_succ_of_le (h1.2 13)
          · simp only [Function.update_of_ne hj13]; exact h1.2 j
      · exact htl.1 kv hmem
    · intro kv hkv
      dsimp only [splitC] at hkv
      simp only [List.mem_cons] at hkv
      rcases hkv with rfl | hmem
      · have hp13 : (67108864 : Nat) = pow4 (13 : Fin 15).val := rfl
        rw [hp13]
        refine ⟨add_pow4_lt k h1.1 13 hnc13, fun j => ?_⟩
        rw [digit_add_pow4 k 13 hnc13 j]
        by_cases hj14 : j = 14
        · subst hj14; simp only [if_neg (by decide : (14 : Fin 15) ≠ 13), Function.update_self]
          exact Nat.le_succ_of_le (h1.2 14)
        · simp only [Function.update_of_ne hj14]
          by_cases hj13 : j = 13
          · subst hj13; simp only [Function.update_self]; exact Nat.add_le_add_right (h1.2 13) 1
          · simp only [if_neg hj13, Function.update_of_ne hj13]; exact h1.2 j
      · exact htl.2.1 kv hmem
    · intro kv hkv
      dsimp only [splitC] at hkv
      simp only [List.mem_cons] at hkv
      rcases hkv with rfl | hmem
      · have hp14 : (268435456 : Nat) = pow4 (14 : Fin 15).val := rfl
        rw [hp14]
        refine ⟨add_pow4_lt k h1.1 14 hnc14, fun j => ?_⟩
        rw [digit_add_pow4 k 14 hnc14 j]
        by_cases hj14 : j = 14
        · subst hj14; simp only [Function.update_self]; exact Nat.add_le_add_right (h1.2 14) 1
        · simp only [if_neg hj14, Function.update_of_ne hj14]
          by_cases hj13 : j = 13
          · subst hj13; simp only [Function.update_self]; exact Nat.le_succ_of_le (h1.2 13)
          · simp only [Function.update_of_ne hj13]; exact h1.2 j
      · exact htl.2.2 kv hmem

-- Rotation soundness for rotN
private lemma rot_gen_digit (k : Nat) (hk : k < 1073741824) (s : Nat) (hs1 : 1 ≤ s) (hs14 : s ≤ 14)
    (i : Fin 15) :
    ((((k / 4 ^ s) + (k % 4 ^ s) * 4 ^ (15 - s)) / pow4 i.val) % 4) =
      (k / pow4 ((i + ⟨s, by omega⟩ : Fin 15).val)) % 4 := by
  rw [pow4_eq i, pow4_eq (i + ⟨s, by omega⟩)]
  have h15 : (1073741824 : Nat) = 4 ^ 15 := by decide
  rw [h15] at hk
  by_cases hlt : i.val + s < 15
  · have hadd : (i + ⟨s, by omega⟩ : Fin 15).val = i.val + s := by
      simp [Fin.val_add, Nat.mod_eq_of_lt hlt]
    rw [hadd]
    have hpow : 4 ^ (15 - s) = 4 ^ (15 - s - i.val) * 4 ^ i.val := by
      rw [← pow_add]; congr 1; omega
    have hpos : 0 < 4 ^ i.val := by positivity
    rw [hpow, ← mul_assoc, Nat.add_mul_div_right _ _ hpos, Nat.div_div_eq_div_mul]
    have hmul : 4 ^ s * 4 ^ i.val = 4 ^ (i.val + s) := by rw [← pow_add]; congr 1; omega
    rw [hmul]
    have hdvd4 : 4 ∣ 4 ^ (15 - s - i.val) := dvd_pow_self 4 (by omega)
    rcases hdvd4 with ⟨q, hq⟩
    have hq' : (k % 4 ^ s) * 4 ^ (15 - s - i.val) = 4 * ((k % 4 ^ s) * q) := by rw [hq]; ring
    rw [hq']; omega
  · have hge : 15 ≤ i.val + s := by omega
    have hadd : (i + ⟨s, by omega⟩ : Fin 15).val = i.val + s - 15 := by
      have hsub : (i.val + s) % 15 = i.val + s - 15 := by omega
      simp [Fin.val_add, hsub]
    rw [hadd]
    set j := i.val + s - 15
    have hi_eq : i.val = (15 - s) + j := by omega
    have hj_lt : j < s := by omega
    have hpow : 4 ^ i.val = 4 ^ (15 - s) * 4 ^ j := by rw [hi_eq, pow_add]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hpos1 : 0 < 4 ^ (15 - s) := by positivity
    rw [Nat.add_mul_div_right _ _ hpos1]
    have hk_div : k / 4 ^ s < 4 ^ (15 - s) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have : 4 ^ (15 - s) * 4 ^ s = 4 ^ 15 := by rw [← pow_add]; congr 1; omega
      omega
    rw [Nat.div_eq_of_lt hk_div, zero_add]
    have hdvd : 4 ^ (j + 1) ∣ 4 ^ s := Nat.pow_dvd_pow 4 (by omega)
    rcases hdvd with ⟨m, hm⟩
    have h1 : k = 4 ^ s * (k / 4 ^ s) + k % 4 ^ s := (Nat.div_add_mod k _).symm
    have h2 : 4 ^ s * (k / 4 ^ s) = (4 * (m * (k / 4 ^ s))) * 4 ^ j := by
      rw [hm, pow_succ]; ring
    have hposj : 0 < 4 ^ j := by positivity
    conv_rhs => rw [h1, h2, Nat.add_comm, Nat.add_mul_div_right _ _ hposj]
    omega

private lemma cycEvalMon_rot_gen (x : Fin 15 → ℝ) (k : Nat) (hk : k < 1073741824)
    (s : Nat) (hs1 : 1 ≤ s) (hs14 : s ≤ 14) :
    cycEvalMon x ((k / 4 ^ s) + (k % 4 ^ s) * 4 ^ (15 - s)) = cycEvalMon x k := by
  let sf : Fin 15 := ⟨s, by omega⟩
  have heval (y : Fin 15 → ℝ) :
      evalMon y ((k / 4 ^ s) + (k % 4 ^ s) * 4 ^ (15 - s)) = evalMon (fun j => y (j - sf)) k := by
    dsimp only [evalMon]
    have h1 : ∏ i : Fin 15, (y i) ^ ((((k / 4 ^ s) + (k % 4 ^ s) * 4 ^ (15 - s)) / pow4 i.val) % 4) =
        ∏ i : Fin 15, (y i) ^ ((k / pow4 (i + sf).val) % 4) :=
      Finset.prod_congr rfl (fun i _ => by rw [rot_gen_digit k hk s hs1 hs14 i])
    rw [h1]
    refine Fintype.prod_equiv (Equiv.addRight sf) _ _ (fun i => ?_)
    simp [add_sub_cancel_right]
  dsimp only [cycEvalMon]
  have hsum : ∑ b : Fin 15, evalMon (fun j => x (j + b)) ((k / 4 ^ s) + (k % 4 ^ s) * 4 ^ (15 - s)) =
      ∑ b : Fin 15, evalMon (fun j => x (j + (b - sf))) k := by
    apply Finset.sum_congr rfl
    intro b _
    rw [heval]
    congr 1; funext j; congr 1; rw [sub_add_eq_add_sub, add_sub_assoc]
  rw [hsum]
  exact Fintype.sum_equiv (Equiv.addRight (-sf)) _ _ (fun b => by simp [sub_eq_add_neg])

private lemma cycEvalMon_rotN (x : Fin 15 → ℝ) (k : Nat) (hk : k < 1073741824) (s : Nat) :
    cycEvalMon x (rotN s k) = cycEvalMon x k := by
  match s with
  | 1  => exact cycEvalMon_rot_gen x k hk 1 (by decide) (by decide)
  | 2  => exact cycEvalMon_rot_gen x k hk 2 (by decide) (by decide)
  | 3  => exact cycEvalMon_rot_gen x k hk 3 (by decide) (by decide)
  | 4  => exact cycEvalMon_rot_gen x k hk 4 (by decide) (by decide)
  | 5  => exact cycEvalMon_rot_gen x k hk 5 (by decide) (by decide)
  | 6  => exact cycEvalMon_rot_gen x k hk 6 (by decide) (by decide)
  | 7  => exact cycEvalMon_rot_gen x k hk 7 (by decide) (by decide)
  | 8  => exact cycEvalMon_rot_gen x k hk 8 (by decide) (by decide)
  | 9  => exact cycEvalMon_rot_gen x k hk 9 (by decide) (by decide)
  | 10 => exact cycEvalMon_rot_gen x k hk 10 (by decide) (by decide)
  | 11 => exact cycEvalMon_rot_gen x k hk 11 (by decide) (by decide)
  | 12 => exact cycEvalMon_rot_gen x k hk 12 (by decide) (by decide)
  | 13 => exact cycEvalMon_rot_gen x k hk 13 (by decide) (by decide)
  | 14 => exact cycEvalMon_rot_gen x k hk 14 (by decide) (by decide)
  | 0  => rfl
  | _ + 15 => rfl

private lemma cycEvalPoly_mergePairs (φ : ℝ) (x : Fin 15 → ℝ) :
    ∀ ps : List Poly, (mergePairs ps).foldl (fun acc p => acc + cycEvalPoly φ x p) 0 =
      ps.foldl (fun acc p => acc + cycEvalPoly φ x p) 0 := by
  have foldl_shift : ∀ (ps : List Poly) (init : ℝ),
      ps.foldl (fun acc p => acc + cycEvalPoly φ x p) init =
        init + ps.foldl (fun acc p => acc + cycEvalPoly φ x p) 0 := by
    intro ps
    induction ps with
    | nil => intro init; simp
    | cons p rest ih =>
      intro init
      simp only [List.foldl_cons, zero_add]
      rw [ih (init + cycEvalPoly φ x p), ih (cycEvalPoly φ x p)]
      ring
  intro ps
  induction hlen : ps.length using Nat.strong_induction_on generalizing ps with
  | h n ih =>
    match ps with
    | [] => rfl
    | [p] => rfl
    | p1 :: p2 :: rest =>
      simp only [mergePairs, List.foldl_cons, zero_add]
      rw [foldl_shift (mergePairs rest), foldl_shift rest (cycEvalPoly φ x p1 + cycEvalPoly φ x p2)]
      have hrest := ih rest.length (by simp at hlen; omega) rest rfl
      rw [cycEvalPoly_mergeAdd, hrest]

private lemma cycEvalPoly_mergeAllAux (φ : ℝ) (x : Fin 15 → ℝ) :
    ∀ n : Nat, ∀ ps : List Poly,
      cycEvalPoly φ x (mergeAllAux n ps) =
        ps.foldl (fun acc p => acc + cycEvalPoly φ x p) 0 := by
  have foldl_mergeAdd : ∀ (ps : List Poly) (acc : Poly),
      cycEvalPoly φ x (ps.foldl mergeAdd acc) =
        ps.foldl (fun a p => a + cycEvalPoly φ x p) (cycEvalPoly φ x acc) := by
    intro ps
    induction ps with
    | nil => intro acc; rfl
    | cons p rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (mergeAdd acc p), cycEvalPoly_mergeAdd]
  intro n
  induction n with
  | zero =>
    intro ps
    dsimp only [mergeAllAux]
    simpa [cycEvalPoly] using foldl_mergeAdd ps []
  | succ n ih =>
    intro ps
    match ps with
    | [] => simp [mergeAllAux, cycEvalPoly]
    | [p] => simp [mergeAllAux]
    | p1 :: p2 :: rest =>
      dsimp only [mergeAllAux]
      rw [ih (mergePairs (p1 :: p2 :: rest)), cycEvalPoly_mergePairs φ x (p1 :: p2 :: rest)]

private lemma foldl_add_cons (φ : ℝ) (x : Fin 15 → ℝ) (q : Poly) (qs : List Poly) :
    (q :: qs).foldl (fun acc r => acc + cycEvalPoly φ x r) 0 =
      cycEvalPoly φ x q + qs.foldl (fun acc r => acc + cycEvalPoly φ x r) 0 := by
  have shift : ∀ (ps : List Poly) (init : ℝ),
      ps.foldl (fun acc r => acc + cycEvalPoly φ x r) init =
        init + ps.foldl (fun acc r => acc + cycEvalPoly φ x r) 0 := by
    intro ps
    induction ps with
    | nil => intro init; simp
    | cons p rest ih =>
      intro init
      simp only [List.foldl_cons, zero_add]
      rw [ih (init + cycEvalPoly φ x p), ih (cycEvalPoly φ x p)]; ring
  simp only [List.foldl_cons, zero_add]
  exact shift qs (cycEvalPoly φ x q)

private lemma cycEvalPoly_splitShiftAux (φ : ℝ) (x : Fin 15 → ℝ) :
    ∀ (p : Poly) (rem w : Nat) (ws : List Nat) (moved : List Poly),
      (∀ kv ∈ p, kv.1 < 1073741824) →
      cycEvalPoly φ x (splitShiftAux p rem w ws moved).1 +
        (splitShiftAux p rem w ws moved).2.foldl (fun acc r => acc + cycEvalPoly φ x r) 0 =
        cycEvalPoly φ x p + moved.foldl (fun acc r => acc + cycEvalPoly φ x r) 0
  | [], _, _, _, _, _ => by simp [splitShiftAux, cycEvalPoly]
  | (k, v) :: rest, 0, _, [], _, _ => by simp [splitShiftAux]
  | (k, v) :: rest, 0, _, w :: ws, moved, hlt => by
    have hk : k < 1073741824 := hlt (k, v) (List.mem_cons_self ..)
    have hrest : ∀ kv ∈ rest, kv.1 < 1073741824 := fun kv hkv => hlt kv (List.mem_cons_of_mem _ hkv)
    dsimp only [splitShiftAux]
    split_ifs with hs
    · have ih := cycEvalPoly_splitShiftAux φ x rest 31 (w / 16) ws moved hrest
      simp only [cycEvalPoly]
      linear_combination ih
    · have ih := cycEvalPoly_splitShiftAux φ x rest 31 (w / 16) ws ([(rotN (w % 16) k, v)] :: moved) hrest
      rw [ih, foldl_add_cons]
      simp only [cycEvalPoly, add_zero, cycEvalMon_rotN x k hk]
      ring
  | (k, v) :: rest, rem + 1, w, ws, moved, hlt => by
    have hk : k < 1073741824 := hlt (k, v) (List.mem_cons_self ..)
    have hrest : ∀ kv ∈ rest, kv.1 < 1073741824 := fun kv hkv => hlt kv (List.mem_cons_of_mem _ hkv)
    dsimp only [splitShiftAux]
    split_ifs with hs
    · have ih := cycEvalPoly_splitShiftAux φ x rest rem (w / 16) ws moved hrest
      simp only [cycEvalPoly]
      linear_combination ih
    · have ih := cycEvalPoly_splitShiftAux φ x rest rem (w / 16) ws ([(rotN (w % 16) k, v)] :: moved) hrest
      rw [ih, foldl_add_cons]
      simp only [cycEvalPoly, add_zero, cycEvalMon_rotN x k hk]
      ring

private lemma cycEvalPoly_applyShifts (φ : ℝ) (x : Fin 15 → ℝ) (p : Poly) (ws : List Nat)
    (hlt : ∀ kv ∈ p, kv.1 < 1073741824) :
    cycEvalPoly φ x (applyShifts p ws) = cycEvalPoly φ x p := by
  dsimp only [applyShifts]
  rw [cycEvalPoly_mergeAdd, cycEvalPoly_mergeAllAux]
  simpa using cycEvalPoly_splitShiftAux φ x p 0 0 ws [] hlt

-- Nonnegativity & linear bound from checkPoly
private lemma evalMon_nonneg {x : Fin 15 → ℝ} (hx : ∀ i, 0 ≤ x i) (k : Nat) :
    0 ≤ evalMon x k :=
  Finset.prod_nonneg (fun i _ => pow_nonneg (hx i) _)

private lemma cycEvalMon_nonneg {x : Fin 15 → ℝ} (hx : ∀ i, 0 ≤ x i) (k : Nat) :
    0 ≤ cycEvalMon x k :=
  Finset.sum_nonneg (fun _ _ => evalMon_nonneg (fun j => hx (j + _)) k)

private lemma cycEvalMon_one (x : Fin 15 → ℝ) :
    cycEvalMon x 1 = ∑ i : Fin 15, x i := by
  dsimp only [cycEvalMon, evalMon]
  apply Finset.sum_congr rfl
  intro b _
  have h0 : (0 : Fin 15) ∈ (Finset.univ : Finset (Fin 15)) := Finset.mem_univ 0
  rw [← Finset.mul_prod_erase _ _ h0]
  have hd0 : (1 / pow4 (0 : Fin 15).val) % 4 = 1 := by decide
  rw [hd0, pow_one, zero_add]
  have hrest : ∏ i ∈ Finset.univ.erase (0 : Fin 15), (x (i + b)) ^ ((1 / pow4 i.val) % 4) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have hdi : (1 / pow4 i.val) % 4 = 0 := by
      fin_cases i
      · exact absurd rfl hne
      all_goals decide
    rw [hdi, pow_zero]
  rw [hrest, mul_one]

private lemma intNonneg_le {a : Int} (h : intNonneg a = true) : (0 : ℝ) ≤ (a : ℝ) := by
  cases a with
  | ofNat n => simp
  | negSucc n => simp [intNonneg] at h

private lemma intGeOne_le {a : Int} (h : intGeOne a = true) : (1 : ℝ) ≤ (a : ℝ) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => simp [intGeOne] at h
    | succ m =>
      change (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  | negSucc n => simp [intGeOne] at h

private lemma cycEvalPoly_ge_of_checkPoly {φ : ℝ} (hφ : 0 ≤ φ) {x : Fin 15 → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    ∀ (hasLin : Bool) (p : Poly), checkPoly hasLin p = true →
      (if hasLin then (0 : ℝ) else ∑ i : Fin 15, x i) ≤ cycEvalPoly φ x p
  | false, [], h => by simp [checkPoly] at h
  | true, [], _ => by simp [cycEvalPoly]
  | hasLin, (k, (a, b)) :: rest, h => by
    dsimp only [checkPoly] at h
    split_ifs at h with hnn
    have hnn' := Bool.and_eq_true _ _ |>.mp hnn
    have ha := intNonneg_le hnn'.1
    have hb := intNonneg_le hnn'.2
    have hzv : 0 ≤ evalZPhi φ (a, b) := by dsimp [evalZPhi]; nlinarith
    have hm : 0 ≤ cycEvalMon x k := cycEvalMon_nonneg hx k
    have htl := cycEvalPoly_ge_of_checkPoly hφ hx (hasLin || (k == 1 && intGeOne a)) rest h
    simp only [cycEvalPoly]
    cases hasLin with
    | true =>
      simp only [Bool.true_or, ite_true] at htl ⊢
      nlinarith
    | false =>
      simp only [Bool.false_or, Bool.false_eq_true, ite_false] at htl ⊢
      by_cases hhit : (k == 1 && intGeOne a) = true
      · rw [if_pos hhit] at htl
        have hhit' := Bool.and_eq_true _ _ |>.mp hhit
        have hk1 : k = 1 := beq_iff_eq.mp hhit'.1
        subst hk1
        have ha1 := intGeOne_le hhit'.2
        have hzv1 : 1 ≤ evalZPhi φ (a, b) := by dsimp [evalZPhi]; nlinarith
        have hsum_nn : 0 ≤ ∑ i : Fin 15, x i := Finset.sum_nonneg (fun i _ => hx i)
        rw [cycEvalMon_one]
        nlinarith
      · have hhit_f : (k == 1 && intGeOne a) = false := Bool.eq_false_iff.mpr hhit
        rw [hhit_f] at htl
        simp only [Bool.false_eq_true, ite_false] at htl
        nlinarith

-- ============================================================
-- Symbolic degree bounds & exact evaluation of prodx, qstep, buildF0
-- ============================================================

private def prodCap (n : Nat) (i : Fin 15) : Nat :=
  if 1 ≤ i.val ∧ i.val ≤ n then 1 else 0

private lemma prodx_spec (φ : ℝ) (x : Fin 15 → ℝ) :
    ∀ n : Nat, n ≤ 11 →
      polyDegLe (prodCap n) (prodx n [(0, (1, 0))]) ∧
      evalPoly φ x (prodx n [(0, (1, 0))]) =
        ∏ k ∈ Finset.range n, (1 + x (Fin.ofNat 15 (k + 1))) := by
  have aux : ∀ (m : Nat) (p : Poly) (cap : Fin 15 → Nat),
      m ≤ 11 →
      polyDegLe cap p →
      (∀ i : Fin 15, 1 ≤ i.val → i.val ≤ m → cap i = 0) →
      polyDegLe (fun i => if 1 ≤ i.val ∧ i.val ≤ m then 1 else cap i) (prodx m p) ∧
      evalPoly φ x (prodx m p) =
        (∏ k ∈ Finset.range m, (1 + x (Fin.ofNat 15 (k + 1)))) * evalPoly φ x p := by
    intro m
    induction m with
    | zero =>
      intro p cap _ hp _
      refine ⟨polyDegLe_mono (fun i => by split_ifs <;> omega) hp, by simp [prodx]⟩
    | succ m ih =>
      intro p cap hm hp hzero
      dsimp only [prodx]
      have hidx_lt : m + 1 < 15 := by omega
      let idx : Fin 15 := ⟨m + 1, hidx_lt⟩
      have hcap0 : cap idx = 0 := hzero idx (by dsimp [idx]; omega) (by dsimp [idx]; omega)
      have hp' : polyDegLe (Function.update cap idx (cap idx + 1)) (mul1xRaw (m + 1) p) :=
        polyDegLe_mul1xRaw idx (by omega) hp
      have hnc : ∀ kv ∈ p, (kv.1 / pow4 (m + 1)) % 4 < 3 := fun kv hkv => by
        have h := (hp kv hkv).2 idx
        rw [hcap0] at h
        change (kv.1 / pow4 (m + 1)) % 4 ≤ 0 at h
        omega
      have hev' : evalPoly φ x (mul1xRaw (m + 1) p) = (1 + x (Fin.ofNat 15 (m + 1))) * evalPoly φ x p := by
        have h := evalPoly_mul1xRaw φ x idx p hnc
        change evalPoly φ x (mul1xRaw (m + 1) p) = (1 + x idx) * evalPoly φ x p at h
        have hfin : idx = Fin.ofNat 15 (m + 1) := by
          ext; simp [idx, Fin.ofNat, Nat.mod_eq_of_lt hidx_lt]
        rw [hfin] at h; exact h
      have hzero' : ∀ i : Fin 15, 1 ≤ i.val → i.val ≤ m →
          Function.update cap idx (cap idx + 1) i = 0 := by
        intro i hi1 him
        have hne : i ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
        rw [Function.update_of_ne hne]
        exact hzero i hi1 (by omega)
      have ⟨hdeg, hev⟩ := ih (mul1xRaw (m + 1) p) _ (by omega) hp' hzero'
      refine ⟨polyDegLe_mono (fun i => ?_) hdeg, ?_⟩
      · by_cases hi : 1 ≤ i.val ∧ i.val ≤ m
        · simp [hi, Nat.le_succ_of_le hi.2]
        · by_cases hieq : i = idx
          · subst hieq; simp [idx, hcap0]
          · have hnot : ¬ (1 ≤ i.val ∧ i.val ≤ m + 1) := by
              intro h; apply hi; refine ⟨h.1, ?_⟩
              have hne : i.val ≠ m + 1 := fun he => hieq (Fin.ext he)
              omega
            simp [hi, hnot, Function.update_of_ne hieq]
      · rw [hev, hev', Finset.prod_range_succ]; ring
  intro n hn
  have h1_deg : polyDegLe (fun _ => 0) [(0, (1, 0))] := by
    intro kv hkv
    simp only [List.mem_singleton] at hkv
    subst hkv
    refine ⟨by decide, fun i => by simp⟩
  have h1_ev : evalPoly φ x [(0, (1, 0))] = 1 := by simp [evalPoly, evalZPhi, evalMon]
  have ⟨hd, he⟩ := aux n [(0, (1, 0))] (fun _ => 0) hn h1_deg (fun _ _ _ => rfl)
  exact ⟨hd, by rw [he, h1_ev, mul_one]⟩

private def Rrec (φ : ℝ) (x : Fin 15 → ℝ) : Nat → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 =>
    Rrec φ x (k + 1) -
      φ ^ 2 * (1 + x ⟨k % 15, Nat.mod_lt _ (by decide)⟩) *
        (1 + x ⟨(k + 2) % 15, Nat.mod_lt _ (by decide)⟩) * Rrec φ x k

private def qCap (t : Nat) (i : Fin 15) : Nat :=
  if t ≤ 1 then 0 else if i.val + 2 ≤ t then 2 else if i.val ≤ t then 1 else 0

private lemma qstep_spec {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (x : Fin 15 → ℝ) :
    ∀ n : Nat, n ≤ 12 → ∀ q1 q2 : Poly,
      polyDegLe (qCap (12 - n)) q1 →
      polyDegLe (qCap (13 - n)) q2 →
      evalPoly φ x q1 = Rrec φ x (12 - n) →
      evalPoly φ x q2 = Rrec φ x (13 - n) →
      polyDegLe (qCap 12) (qstep n q1 q2).1 ∧
      polyDegLe (qCap 13) (qstep n q1 q2).2 ∧
      evalPoly φ x (qstep n q1 q2).1 = Rrec φ x 12 ∧
      evalPoly φ x (qstep n q1 q2).2 = Rrec φ x 13
  | 0, _, q1, q2, hd1, hd2, he1, he2 => ⟨hd1, hd2, he1, he2⟩
  | n + 1, hn, q1, q2, hd1, hd2, he1, he2 => by
    dsimp only [qstep]
    set k := 11 - n
    have hk_lt : k < 15 := by omega
    have hk2_lt : k + 2 < 15 := by omega
    let i1 : Fin 15 := ⟨k, hk_lt⟩
    let i2 : Fin 15 := ⟨k + 2, hk2_lt⟩
    have h12sub : 12 - (n + 1) = k := by omega
    have h13sub : 13 - (n + 1) = k + 1 := by omega
    have h12n : 12 - n = k + 1 := by omega
    have h13n : 13 - n = k + 2 := by omega
    rw [h12sub] at hd1 he1
    rw [h13sub] at hd2 he2
    have hcap1 : qCap k i1 ≤ 1 := by dsimp [qCap, i1]; split_ifs <;> omega
    have hcap2 : qCap k i2 = 0 := by dsimp [qCap, i2]; split_ifs <;> omega
    have hne12 : i2 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
    have hs1_deg : polyDegLe (Function.update (qCap k) i1 (qCap k i1 + 1)) (mul1xRaw k q1) :=
      polyDegLe_mul1xRaw i1 (by omega) hd1
    have hcap2' : Function.update (qCap k) i1 (qCap k i1 + 1) i2 = 0 := by
      rw [Function.update_of_ne hne12]; exact hcap2
    have hs2_deg : polyDegLe
        (Function.update (Function.update (qCap k) i1 (qCap k i1 + 1)) i2
          (Function.update (qCap k) i1 (qCap k i1 + 1) i2 + 1))
        (mul1xRaw (k + 2) (mul1xRaw k q1)) :=
      polyDegLe_mul1xRaw i2 (by omega) hs1_deg
    have ht_deg : polyDegLe (qCap (k + 2))
        (scaleNegPhiSq (mul1xRaw (k + 2) (mul1xRaw k q1))) := by
      apply polyDegLe_map_val
      refine polyDegLe_mono (fun j => ?_) hs2_deg
      by_cases hj2 : j = i2
      · subst hj2; simp only [Function.update_self, hcap2']; dsimp [qCap, i2]; split_ifs <;> omega
      · simp only [Function.update_of_ne hj2]
        by_cases hj1 : j = i1
        · subst hj1; simp only [Function.update_self]; dsimp [qCap, i1]; split_ifs <;> omega
        · simp only [Function.update_of_ne hj1]; dsimp [qCap]; split_ifs <;> omega
    have hq2_le : polyDegLe (qCap (k + 2)) q2 :=
      polyDegLe_mono (fun j => by dsimp [qCap]; split_ifs <;> omega) hd2
    have hnext_deg : polyDegLe (qCap (13 - n))
        (mergeAdd q2 (scaleNegPhiSq (mul1xRaw (k + 2) (mul1xRaw k q1)))) := by
      rw [h13n]; exact polyDegLe_mergeAdd _ _ hq2_le ht_deg
    have hnc1 : ∀ kv ∈ q1, (kv.1 / pow4 k) % 4 < 3 := fun kv hkv => by
      have h := (hd1 kv hkv).2 i1
      change (kv.1 / pow4 k) % 4 ≤ qCap k i1 at h
      omega
    have hnc2 : ∀ kv ∈ mul1xRaw k q1, (kv.1 / pow4 (k + 2)) % 4 < 3 := fun kv hkv => by
      have h := (hs1_deg kv hkv).2 i2
      rw [hcap2'] at h
      change (kv.1 / pow4 (k + 2)) % 4 ≤ 0 at h
      omega
    have hnext_ev : evalPoly φ x (mergeAdd q2 (scaleNegPhiSq (mul1xRaw (k + 2) (mul1xRaw k q1)))) =
        Rrec φ x (13 - n) := by
      rw [evalPoly_mergeAdd, evalPoly_scaleNegPhiSq hφ,
        evalPoly_mul1xRaw φ x i2 _ hnc2, evalPoly_mul1xRaw φ x i1 _ hnc1, he1, he2, h13n, Rrec]
      have hf1 : i1 = ⟨k % 15, Nat.mod_lt _ (by decide)⟩ := by ext; simp [i1, Nat.mod_eq_of_lt hk_lt]
      have hf2 : i2 = ⟨(k + 2) % 15, Nat.mod_lt _ (by decide)⟩ := by ext; simp [i2, Nat.mod_eq_of_lt hk2_lt]
      rw [hf1, hf2]; ring
    exact qstep_spec hφ x n (by omega) q2 _ (by rw [h12n]; exact hd2) hnext_deg
      (by rw [h12n]; exact he2) hnext_ev

private lemma Rrec_eq_plucker {φ : ℝ} (_hφ : φ ^ 2 = φ + 1) (hφ_pos : 0 < φ)
    (w : Fin 15 → ℝ × ℝ)
    (near : ∀ i : Fin 15, (w i).1 * (w (i + 2)).2 - (w i).2 * (w (i + 2)).1 = 1)
    (b : Fin 15) :
    let det (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1
    let t (i : Fin 15) : ℝ := det (w i) (w (i + 1))
    let x (i : Fin 15) : ℝ := t i / φ - 1
    let xb (j : Fin 15) : ℝ := x (j + b)
    ∀ m : Nat, 1 ≤ m → m ≤ 13 →
      Rrec φ xb m =
        (∏ j ∈ Finset.range (m - 1), t (b + Fin.ofNat 15 (j + 1))) *
          det (w b) (w (b + Fin.ofNat 15 (m + 1))) := by
  intro det t x xb
  have det_quad (u1 u2 u3 u4 : ℝ × ℝ) :
      det u1 u3 * det u2 u4 = det u1 u2 * det u3 u4 + det u1 u4 * det u2 u3 := by
    dsimp [det]; ring
  have ht_eq (j : Fin 15) : φ * (1 + xb j) = t (b + j) := by
    dsimp only [xb, x]
    rw [add_comm j b]
    field_simp [hφ_pos.ne']; ring
  intro m hm1 hm13
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | m'
    · omega
    · rcases m' with _ | m''
      · -- m = 1
        simp only [Rrec, Nat.sub_self, Finset.prod_range_zero, one_mul]
        have h2 : (Fin.ofNat 15 2 : Fin 15) = 2 := rfl
        rw [h2]; exact (near b).symm
      · rcases m'' with _ | k
        · -- m = 2
          change Rrec φ xb 2 =
            (∏ j ∈ Finset.range 1, t (b + Fin.ofNat 15 (j + 1))) * det (w b) (w (b + Fin.ofNat 15 3))
          simp only [Rrec, Finset.prod_range_one]
          have h0 : (⟨0 % 15, Nat.mod_lt _ (by decide)⟩ : Fin 15) = 0 := rfl
          have h2 : (⟨2 % 15, Nat.mod_lt _ (by decide)⟩ : Fin 15) = 2 := rfl
          have h1f : (Fin.ofNat 15 1 : Fin 15) = 1 := rfl
          have h3f : (Fin.ofNat 15 3 : Fin 15) = 3 := rfl
          rw [h0, h2, h1f, h3f]
          have ht0 := ht_eq 0
          have ht2 := ht_eq 2
          rw [add_zero] at ht0
          have eq_pl := det_quad (w b) (w (b + 1)) (w (b + 2)) (w (b + 3))
          have hn0 : det (w b) (w (b + 2)) = 1 := near b
          have hn1 : det (w (b + 1)) (w (b + 3)) = 1 := by
            have := near (b + 1); simpa only [add_assoc, Fin.reduceAdd] using this
          have htb : det (w b) (w (b + 1)) = t b := rfl
          have htb1 : det (w (b + 1)) (w (b + 2)) = t (b + 1) := by
            dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
          have htb2 : det (w (b + 2)) (w (b + 3)) = t (b + 2) := by
            dsimp [t]; simp only [add_assoc, Fin.reduceAdd]
          rw [hn0, hn1, htb, htb1, htb2] at eq_pl
          have hmul : φ ^ 2 * (1 + xb 0) * (1 + xb 2) = t b * t (b + 2) := by
            calc φ ^ 2 * (1 + xb 0) * (1 + xb 2) = (φ * (1 + xb 0)) * (φ * (1 + xb 2)) := by ring
              _ = t b * t (b + 2) := by rw [ht0, ht2]
          rw [hmul]; linarith
        · -- m = k + 3 >= 3
          change Rrec φ xb (k + 3) =
            (∏ j ∈ Finset.range (k + 2), t (b + Fin.ofNat 15 (j + 1))) *
              det (w b) (w (b + Fin.ofNat 15 (k + 4)))
          have hm_eq : k + 3 = (k + 1) + 2 := by omega
          rw [hm_eq, Rrec]
          have ih1 := ih (k + 2) (by omega) (by omega) (by omega)
          have ih0 := ih (k + 1) (by omega) (by omega) (by omega)
          have hsub1 : k + 2 - 1 = k + 1 := by omega
          have hsub2 : k + 1 - 1 = k := by omega
          have hadd2 : k + 2 + 1 = k + 3 := by omega
          have hadd3 : k + 1 + 1 = k + 2 := by omega
          rw [hsub1, hadd2] at ih1
          rw [hsub2, hadd3] at ih0
          rw [ih1, ih0]
          have htA : φ * (1 + xb ⟨(k + 1) % 15, Nat.mod_lt _ (by decide)⟩) =
              t (b + Fin.ofNat 15 (k + 1)) := by
            have hidx : (⟨(k + 1) % 15, Nat.mod_lt _ (by decide)⟩ : Fin 15) = Fin.ofNat 15 (k + 1) := rfl
            rw [hidx]; exact ht_eq _
          have htB : φ * (1 + xb ⟨(k + 1 + 2) % 15, Nat.mod_lt _ (by decide)⟩) =
              t (b + Fin.ofNat 15 (k + 3)) := by
            have hidx : (⟨(k + 1 + 2) % 15, Nat.mod_lt _ (by decide)⟩ : Fin 15) = Fin.ofNat 15 (k + 3) := rfl
            rw [hidx]; exact ht_eq _
          have hprod_step :
              (∏ j ∈ Finset.range (k + 1), t (b + Fin.ofNat 15 (j + 1))) =
                (∏ j ∈ Finset.range k, t (b + Fin.ofNat 15 (j + 1))) * t (b + Fin.ofNat 15 (k + 1)) :=
            Finset.prod_range_succ _ k
          have hprod_next :
              (∏ j ∈ Finset.range (k + 2), t (b + Fin.ofNat 15 (j + 1))) =
                (∏ j ∈ Finset.range (k + 1), t (b + Fin.ofNat 15 (j + 1))) * t (b + Fin.ofNat 15 (k + 2)) :=
            Finset.prod_range_succ _ (k + 1)
          have hmul : φ ^ 2 * (1 + xb ⟨(k + 1) % 15, Nat.mod_lt _ (by decide)⟩) *
              (1 + xb ⟨(k + 1 + 2) % 15, Nat.mod_lt _ (by decide)⟩) =
              t (b + Fin.ofNat 15 (k + 1)) * t (b + Fin.ofNat 15 (k + 3)) := by
            calc φ ^ 2 * (1 + xb ⟨(k + 1) % 15, Nat.mod_lt _ (by decide)⟩) *
                  (1 + xb ⟨(k + 1 + 2) % 15, Nat.mod_lt _ (by decide)⟩)
                = (φ * (1 + xb ⟨(k + 1) % 15, Nat.mod_lt _ (by decide)⟩)) *
                  (φ * (1 + xb ⟨(k + 1 + 2) % 15, Nat.mod_lt _ (by decide)⟩)) := by ring
              _ = t (b + Fin.ofNat 15 (k + 1)) * t (b + Fin.ofNat 15 (k + 3)) := by rw [htA, htB]
          have hpl := det_quad (w b) (w (b + Fin.ofNat 15 (k + 2)))
            (w (b + Fin.ofNat 15 (k + 3))) (w (b + Fin.ofNat 15 (k + 4)))
          have hf1 : b + Fin.ofNat 15 (k + 3) = (b + Fin.ofNat 15 (k + 2)) + 1 := by
            rw [add_assoc]; congr 1; ext; simp [Fin.val_add, Fin.ofNat, Nat.add_mod]; omega
          have hf2 : b + Fin.ofNat 15 (k + 4) = (b + Fin.ofNat 15 (k + 2)) + 2 := by
            rw [add_assoc]; congr 1; ext; simp [Fin.val_add, Fin.ofNat, Nat.add_mod]; omega
          have hf3 : b + Fin.ofNat 15 (k + 4) = (b + Fin.ofNat 15 (k + 3)) + 1 := by
            rw [add_assoc]; congr 1; ext; simp [Fin.val_add, Fin.ofNat, Nat.add_mod]; omega
          have hn : det (w (b + Fin.ofNat 15 (k + 2))) (w (b + Fin.ofNat 15 (k + 4))) = 1 := by
            rw [hf2]; exact near _
          have ht_k2 : det (w (b + Fin.ofNat 15 (k + 2))) (w (b + Fin.ofNat 15 (k + 3))) =
              t (b + Fin.ofNat 15 (k + 2)) := by rw [hf1]
          have ht_k3 : det (w (b + Fin.ofNat 15 (k + 3))) (w (b + Fin.ofNat 15 (k + 4))) =
              t (b + Fin.ofNat 15 (k + 3)) := by rw [hf3]
          rw [hn, ht_k2, ht_k3, mul_one] at hpl
          rw [hmul, hprod_next, hprod_step]
          linear_combination (∏ j ∈ Finset.range k, t (b + Fin.ofNat 15 (j + 1))) *
            t (b + Fin.ofNat 15 (k + 1)) * hpl


set_option maxRecDepth 4000 in
private lemma fifteen_rigidity (φ : ℝ) (hφ : φ ^ 2 = φ + 1) (hφ_pos : 0 < φ)
    (w : Fin 15 → ℝ × ℝ)
    (near : ∀ i : Fin 15, (w i).1 * (w (i + 2)).2 - (w i).2 * (w (i + 2)).1 = 1)
    (lower : ∀ i : Fin 15, φ ≤ (w i).1 * (w (i + 1)).2 - (w i).2 * (w (i + 1)).1) :
    ∀ i : Fin 15, (w i).1 * (w (i + 1)).2 - (w i).2 * (w (i + 1)).1 = φ := by
  let det (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1
  let t (i : Fin 15) : ℝ := det (w i) (w (i + 1))
  let x (i : Fin 15) : ℝ := t i / φ - 1
  have hx_nn (i : Fin 15) : 0 ≤ x i := by
    dsimp [x]
    have h1 : 1 ≤ t i / φ := (one_le_div hφ_pos).mpr (lower i)
    linarith
  have h1_deg0 : polyDegLe (qCap 0) [(0, (1, 0))] := by
    intro kv hkv; simp only [List.mem_singleton] at hkv; subst hkv
    exact ⟨by decide, fun i => by simp [qCap]⟩
  have h1_deg1 : polyDegLe (qCap 1) [(0, (1, 0))] := by
    intro kv hkv; simp only [List.mem_singleton] at hkv; subst hkv
    exact ⟨by decide, fun i => by simp [qCap]⟩

  -- Degree bound for buildF0 (all keys < 4^15)
  have hF0_keys : ∀ kv ∈ buildF0, kv.1 < 1073741824 := by
    have ⟨hq13_d, hq14_d, _, _⟩ := qstep_spec hφ x 12 le_rfl [(0, (1, 0))] [(0, (1, 0))]
      h1_deg0 h1_deg1 (by simp [evalPoly, evalZPhi, evalMon, Rrec])
      (by simp [evalPoly, evalZPhi, evalMon, Rrec])
    have ⟨hp11_d, _⟩ := prodx_spec φ x 11 le_rfl
    dsimp only [buildF0]
    generalize hq_eq : qstep 12 [(0, (1, 0))] [(0, (1, 0))] = qp
    rcases qp with ⟨q13, q14⟩
    rw [hq_eq] at hq13_d hq14_d
    dsimp only at hq13_d hq14_d
    have he2_d : polyDegLe (qCap 12) (mergeAdd q13 (scalePhi11 (prodx 11 [(0, (1, 0))]))) := by
      apply polyDegLe_mergeAdd _ _ hq13_d
      apply polyDegLe_map_val
      exact polyDegLe_mono (fun i => by dsimp [prodCap, qCap]; split_ifs <;> omega) hp11_d
    have hp12_d : polyDegLe (Function.update (prodCap 11) 12 (prodCap 11 12 + 1))
        (mul1xRaw 12 (prodx 11 [(0, (1, 0))])) :=
      polyDegLe_mul1xRaw 12 (by dsimp [prodCap]; decide) hp11_d
    have hp13_d : polyDegLe (Function.update (Function.update (prodCap 11) 12 (prodCap 11 12 + 1)) 14
        (Function.update (prodCap 11) 12 (prodCap 11 12 + 1) 14 + 1))
        (mul1xRaw 14 (mul1xRaw 12 (prodx 11 [(0, (1, 0))]))) :=
      polyDegLe_mul1xRaw 14 (by simp [prodCap]) hp12_d
    have he1_d : polyDegLe (fun i => if i = 14 then 1 else qCap 13 i)
        (mergeAdd q14 (scalePhi13 (mul1xRaw 14 (mul1xRaw 12 (prodx 11 [(0, (1, 0))]))))) := by
      apply polyDegLe_mergeAdd
      · exact polyDegLe_mono (fun i => by split_ifs with h <;> simp [qCap, h]) hq14_d
      · apply polyDegLe_map_val
        refine polyDegLe_mono (fun i => ?_) hp13_d
        by_cases h14 : i = 14
        · subst h14; simp [prodCap]
        · simp only [if_neg h14, Function.update_of_ne h14]
          by_cases h12 : i = 12
          · subst h12; simp [prodCap, qCap]
          · simp only [Function.update_of_ne h12]; dsimp [prodCap, qCap]; split_ifs <;> omega
    have ha_d := splitA_degLe (by simp : (if (14 : Fin 15) = 14 then 1 else qCap 13 14) < 3) he1_d
    have hc_d := splitC_degLe (by dsimp [qCap]; decide) (by dsimp [qCap]; decide) he2_d
    generalize ha_eq : splitA (mergeAdd q14 (scalePhi13 (mul1xRaw 14 (mul1xRaw 12 (prodx 11 [(0, (1, 0))]))))) = sa
    rcases sa with ⟨a1, a2⟩
    rw [ha_eq] at ha_d; dsimp only at ha_d
    generalize hc_eq : splitC (mergeAdd q13 (scalePhi11 (prodx 11 [(0, (1, 0))]))) = sc
    rcases sc with ⟨c1, c2, c3⟩
    rw [hc_eq] at hc_d; dsimp only at hc_d
    have ha_m := polyDegLe_mergeAdd _ _ ha_d.1 ha_d.2
    have hc_m := polyDegLe_mergeAdd _ _ (polyDegLe_mergeAdd _ _ hc_d.1 hc_d.2.1) hc_d.2.2
    have hall := polyDegLe_mergeAdd _ _
      (polyDegLe_mono (fun i => show _ ≤ 3 by
        by_cases h14 : i = 14
        · subst h14; simp
        · simp [Function.update_of_ne h14]; dsimp [qCap]; split_ifs <;> omega) ha_m)
      (polyDegLe_mono (fun i => show _ ≤ 3 by
        by_cases h14 : i = 14
        · subst h14; simp [qCap]
        · simp only [Function.update_of_ne h14]
          by_cases h13 : i = 13
          · subst h13; simp [qCap]
          · simp [Function.update_of_ne h13]; dsimp [qCap]; split_ifs <;> omega) hc_m)
    intro kv hkv
    exact (hall kv hkv).1

  -- Show evalPoly φ (fun j => x (j + b)) buildF0 = 0 for every b : Fin 15
  have hF0_zero (b : Fin 15) : evalPoly φ (fun j => x (j + b)) buildF0 = 0 := by
    let xb : Fin 15 → ℝ := fun j => x (j + b)
    have h1_ev : evalPoly φ xb [(0, (1, 0))] = 1 := by simp [evalPoly, evalZPhi, evalMon]
    have ⟨hq13_d, hq14_d, hq13, hq14⟩ := qstep_spec hφ xb 12 le_rfl [(0, (1, 0))] [(0, (1, 0))]
      h1_deg0 h1_deg1 (by simpa [Rrec] using h1_ev) (by simpa [Rrec] using h1_ev)
    have ⟨hp11_d, hp11⟩ := prodx_spec φ xb 11 le_rfl
    have hR12 := Rrec_eq_plucker hφ hφ_pos w near b 12 (by decide) (by decide)
    have hR13 := Rrec_eq_plucker hφ hφ_pos w near b 13 (by decide) (by decide)
    have ht_eq (j : Fin 15) : φ * (1 + xb j) = t (b + j) := by
      dsimp only [xb, x]; rw [add_comm j b]; field_simp [hφ_pos.ne']; ring
    have hprod11 :
        ∏ j ∈ Finset.range 11, t (b + Fin.ofNat 15 (j + 1)) =
          φ ^ 11 * ∏ j ∈ Finset.range 11, (1 + xb (Fin.ofNat 15 (j + 1))) := by
      have hcongr : ∏ j ∈ Finset.range 11, t (b + Fin.ofNat 15 (j + 1)) =
          ∏ j ∈ Finset.range 11, (φ * (1 + xb (Fin.ofNat 15 (j + 1)))) :=
        Finset.prod_congr rfl (fun j _ => (ht_eq _).symm)
      rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hprod12 :
        ∏ j ∈ Finset.range 12, t (b + Fin.ofNat 15 (j + 1)) =
          φ ^ 12 * (1 + xb 12) * ∏ j ∈ Finset.range 11, (1 + xb (Fin.ofNat 15 (j + 1))) := by
      rw [Finset.prod_range_succ, hprod11]
      have h12 : (Fin.ofNat 15 12 : Fin 15) = 12 := rfl
      rw [h12, ← ht_eq 12]; ring
    have hdet13 : det (w b) (w (b + Fin.ofNat 15 13)) = -1 := by
      have h13 : (b + Fin.ofNat 15 13) + 2 = b := by
        rw [add_assoc]; change b + 0 = b; exact add_zero b
      have hn := near (b + Fin.ofNat 15 13)
      rw [h13] at hn
      dsimp [det] at hn ⊢; linarith
    have hdet14 : det (w b) (w (b + Fin.ofNat 15 14)) = -(φ * (1 + xb 14)) := by
      have h14 : (b + Fin.ofNat 15 14) + 1 = b := by
        rw [add_assoc]; change b + 0 = b; exact add_zero b
      have ht14 := ht_eq 14
      have h14f : (Fin.ofNat 15 14 : Fin 15) = 14 := rfl
      rw [h14f]
      dsimp [t, det] at ht14 ⊢
      rw [h14f] at h14
      rw [h14] at ht14
      linarith
    change evalPoly φ xb buildF0 = 0
    dsimp only [buildF0]
    generalize hq_eq : qstep 12 [(0, (1, 0))] [(0, (1, 0))] = qp
    rcases qp with ⟨q13, q14⟩
    rw [hq_eq] at hq13_d hq14_d hq13 hq14
    dsimp only at hq13_d hq14_d hq13 hq14
    have he2_d : polyDegLe (qCap 12) (mergeAdd q13 (scalePhi11 (prodx 11 [(0, (1, 0))]))) := by
      apply polyDegLe_mergeAdd _ _ hq13_d
      apply polyDegLe_map_val
      exact polyDegLe_mono (fun i => by dsimp [prodCap, qCap]; split_ifs <;> omega) hp11_d
    have hp12_d : polyDegLe (Function.update (prodCap 11) 12 (prodCap 11 12 + 1))
        (mul1xRaw 12 (prodx 11 [(0, (1, 0))])) :=
      polyDegLe_mul1xRaw 12 (by dsimp [prodCap]; decide) hp11_d
    have hp13_d : polyDegLe (Function.update (Function.update (prodCap 11) 12 (prodCap 11 12 + 1)) 14
        (Function.update (prodCap 11) 12 (prodCap 11 12 + 1) 14 + 1))
        (mul1xRaw 14 (mul1xRaw 12 (prodx 11 [(0, (1, 0))]))) :=
      polyDegLe_mul1xRaw 14 (by simp [prodCap]) hp12_d
    have he1_d : polyDegLe (fun i => if i = 14 then 1 else qCap 13 i)
        (mergeAdd q14 (scalePhi13 (mul1xRaw 14 (mul1xRaw 12 (prodx 11 [(0, (1, 0))]))))) := by
      apply polyDegLe_mergeAdd
      · exact polyDegLe_mono (fun i => by split_ifs with h <;> simp [qCap, h]) hq14_d
      · apply polyDegLe_map_val
        refine polyDegLe_mono (fun i => ?_) hp13_d
        by_cases h14 : i = 14
        · subst h14; simp [prodCap]
        · simp only [if_neg h14, Function.update_of_ne h14]
          by_cases h12 : i = 12
          · subst h12; simp [prodCap, qCap]
          · simp only [Function.update_of_ne h12]; dsimp [prodCap, qCap]; split_ifs <;> omega
    have he2_zero : evalPoly φ xb (mergeAdd q13 (scalePhi11 (prodx 11 [(0, (1, 0))]))) = 0 := by
      have hR12' : Rrec φ xb 12 =
          (∏ j ∈ Finset.range 11, t (b + Fin.ofNat 15 (j + 1))) *
            det (w b) (w (b + Fin.ofNat 15 13)) := hR12
      rw [evalPoly_mergeAdd, evalPoly_scalePhi11 hφ, hq13, hp11, hR12', hprod11, hdet13]
      ring
    have he1_zero :
        evalPoly φ xb (mergeAdd q14 (scalePhi13 (mul1xRaw 14 (mul1xRaw 12 (prodx 11 [(0, (1, 0))]))))) = 0 := by
      have hR13' : Rrec φ xb 13 =
          (∏ j ∈ Finset.range 12, t (b + Fin.ofNat 15 (j + 1))) *
            det (w b) (w (b + Fin.ofNat 15 14)) := hR13
      have hnc12 : ∀ kv ∈ prodx 11 [(0, (1, 0))], (kv.1 / pow4 (12 : Fin 15).val) % 4 < 3 := by
        intro kv hkv
        have h := (hp11_d kv hkv).2 12
        have hv : prodCap 11 12 = 0 := by decide
        omega
      have hnc14 : ∀ kv ∈ mul1xRaw 12 (prodx 11 [(0, (1, 0))]),
          (kv.1 / pow4 (14 : Fin 15).val) % 4 < 3 := by
        intro kv hkv
        have h := (hp12_d kv hkv).2 14
        have hv : Function.update (prodCap 11) 12 (prodCap 11 12 + 1) 14 = 0 := by decide
        omega
      have hm12 : evalPoly φ xb (mul1xRaw 12 (prodx 11 [(0, (1, 0))])) =
          (1 + xb 12) * evalPoly φ xb (prodx 11 [(0, (1, 0))]) :=
        evalPoly_mul1xRaw φ xb 12 _ hnc12
      have hm14 : evalPoly φ xb (mul1xRaw 14 (mul1xRaw 12 (prodx 11 [(0, (1, 0))]))) =
          (1 + xb 14) * evalPoly φ xb (mul1xRaw 12 (prodx 11 [(0, (1, 0))])) :=
        evalPoly_mul1xRaw φ xb 14 _ hnc14
      rw [evalPoly_mergeAdd, evalPoly_scalePhi13 hφ, hq14, hm14, hm12, hp11, hR13', hprod12, hdet14]
      ring
    have hncA : ∀ kv ∈ mergeAdd q14 (scalePhi13 (mul1xRaw 14 (mul1xRaw 12 (prodx 11 [(0, (1, 0))])))),
        (kv.1 / pow4 14) % 4 < 3 :=
      fun kv hkv => by have := (he1_d kv hkv).2 14; simp at this; omega
    have hncC13 : ∀ kv ∈ mergeAdd q13 (scalePhi11 (prodx 11 [(0, (1, 0))])),
        (kv.1 / pow4 13) % 4 < 3 := by
      intro kv hkv
      have h := (he2_d kv hkv).2 13
      have hv : qCap 12 13 = 0 := by decide
      change (kv.1 / pow4 13) % 4 ≤ qCap 12 13 at h
      omega
    have hncC14 : ∀ kv ∈ mergeAdd q13 (scalePhi11 (prodx 11 [(0, (1, 0))])),
        (kv.1 / pow4 14) % 4 < 3 := by
      intro kv hkv
      have h := (he2_d kv hkv).2 14
      have hv : qCap 12 14 = 0 := by decide
      change (kv.1 / pow4 14) % 4 ≤ qCap 12 14 at h
      omega
    have hA := splitA_spec φ xb _ hncA
    have hC := splitC_spec φ xb _ hncC13 hncC14
    generalize ha_eq : splitA (mergeAdd q14 (scalePhi13 (mul1xRaw 14 (mul1xRaw 12 (prodx 11 [(0, (1, 0))]))))) = sa
    rcases sa with ⟨a1, a2⟩
    rw [ha_eq] at hA; dsimp only at hA
    generalize hc_eq : splitC (mergeAdd q13 (scalePhi11 (prodx 11 [(0, (1, 0))]))) = sc
    rcases sc with ⟨c1, c2, c3⟩
    rw [hc_eq] at hC; dsimp only at hC
    rw [evalPoly_mergeAdd, evalPoly_mergeAdd, evalPoly_mergeAdd, evalPoly_mergeAdd]
    rw [hA, hC, he1_zero, he2_zero]
    ring

  have hcyc_zero : cycEvalPoly φ x (applyShifts buildF0 shiftWitness) = 0 := by
    rw [cycEvalPoly_applyShifts φ x buildF0 shiftWitness hF0_keys, cycEvalPoly_eq_sum_evalPoly]
    exact Finset.sum_eq_zero (fun b _ => hF0_zero b)
  have hsum_le : ∑ i : Fin 15, x i ≤ 0 := by
    have hge := cycEvalPoly_ge_of_checkPoly hφ_pos.le hx_nn false _ cert_eq_true
    simp only [Bool.false_eq_true, ite_false] at hge
    linarith
  have hsum_eq : ∑ i : Fin 15, x i = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg (fun i _ => hx_nn i))
  have hx_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hx_nn i)).mp hsum_eq
  intro i
  have hxi : x i = 0 := hx_zero i (Finset.mem_univ i)
  dsimp [x, t, det] at hxi ⊢
  have hdiv : ((w i).1 * (w (i + 1)).2 - (w i).2 * (w (i + 1)).1) / φ = 1 := by linarith
  exact (div_eq_one_iff_eq hφ_pos.ne').mp hdiv

theorem fifteen_minimizers (A : Matrix (Fin 2) (Fin 15) ℝ) (ha : minimizesFarMaximum 7 A) :
    ∃ δ : ℝ, ∀ ij ∈ chordPairs 15 7, pluckerCoordinate A ij = δ := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hφ : φ ^ 2 = φ + 1 := by dsimp [φ]; nlinarith [hsq5]
  have hφ_pos : 0 < φ := by dsimp [φ]; linarith [Real.sqrt_nonneg 5]

  let regular : Matrix (Fin 2) (Fin 15) ℝ :=
    ![![1, 0, -1, -φ, -φ, -1, 0, 1, φ, φ, 1, 0, -1, -φ, -φ],
      ![0, 1, φ, φ, 1, 0, -1, -φ, -φ, -1, 0, 1, φ, φ, 1]]
  have near_list : chordPairs 15 1 =
      {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10),
        (10, 11), (11, 12), (12, 13), (13, 14), (0, 14)} := by decide
  have far_list : chordPairs 15 7 =
      {(0, 7), (7, 14), (6, 14), (6, 13), (5, 13), (5, 12), (4, 12), (4, 11), (3, 11),
        (3, 10), (2, 10), (2, 9), (1, 9), (1, 8), (0, 8)} := by decide
  have reg_near (ij : Fin 15 × Fin 15) (h : ij ∈ chordPairs 15 1) :
      pluckerCoordinate regular ij = 1 := by
    rw [near_list] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [pluckerCoordinate, regular, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]; nlinarith [hφ])
  have reg_far (ij : Fin 15 × Fin 15) (h : ij ∈ chordPairs 15 7) :
      pluckerCoordinate regular ij = -φ := by
    rw [far_list] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [pluckerCoordinate, regular, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]; nlinarith [hφ])

  let col (j : Fin 15) : ℝ × ℝ := (A 0 j, A 1 j)
  let star : Fin 15 → ℝ × ℝ :=
    ![col 0, -col 7, col 14, col 6, -col 13, -col 5, col 12, col 4, -col 11, -col 3,
      col 10, col 2, -col 9, -col 1, col 8]
  let opposite : Fin 15 → Fin 15 × Fin 15 :=
    ![(0, 7), (7, 14), (6, 14), (6, 13), (5, 13), (5, 12), (4, 12), (4, 11), (3, 11),
      (3, 10), (2, 10), (2, 9), (1, 9), (1, 8), (0, 8)]
  have far_member (i : Fin 15) : opposite i ∈ chordPairs 15 7 := by
    fin_cases i <;> dsimp only [opposite] <;> decide
  have far_covers (p : Fin 15 × Fin 15) (hp : p ∈ chordPairs 15 7) :
      ∃ i : Fin 15, opposite i = p := by
    rw [far_list] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨9, rfl⟩
    · exact ⟨10, rfl⟩
    · exact ⟨11, rfl⟩
    · exact ⟨12, rfl⟩
    · exact ⟨13, rfl⟩
    · exact ⟨14, rfl⟩
  have star_near (hn : nearNormalized A) :
      ∀ i : Fin 15, (star i).1 * (star (i + 2)).2 - (star i).2 * (star (i + 2)).1 = 1 := by
    intro i
    fin_cases i
    · have e := hn (0, 14) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 0 * A 1 14 - A 1 0 * A 0 14 = 1; linarith
    · have e := hn (6, 7) (by decide); dsimp [pluckerCoordinate] at e
      change -(A 0 7) * A 1 6 - -(A 1 7) * A 0 6 = 1; linarith
    · have e := hn (13, 14) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 14 * -(A 1 13) - A 1 14 * -(A 0 13) = 1; linarith
    · have e := hn (5, 6) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 6 * -(A 1 5) - A 1 6 * -(A 0 5) = 1; linarith
    · have e := hn (12, 13) (by decide); dsimp [pluckerCoordinate] at e
      change -(A 0 13) * A 1 12 - -(A 1 13) * A 0 12 = 1; linarith
    · have e := hn (4, 5) (by decide); dsimp [pluckerCoordinate] at e
      change -(A 0 5) * A 1 4 - -(A 1 5) * A 0 4 = 1; linarith
    · have e := hn (11, 12) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 12 * -(A 1 11) - A 1 12 * -(A 0 11) = 1; linarith
    · have e := hn (3, 4) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 4 * -(A 1 3) - A 1 4 * -(A 0 3) = 1; linarith
    · have e := hn (10, 11) (by decide); dsimp [pluckerCoordinate] at e
      change -(A 0 11) * A 1 10 - -(A 1 11) * A 0 10 = 1; linarith
    · have e := hn (2, 3) (by decide); dsimp [pluckerCoordinate] at e
      change -(A 0 3) * A 1 2 - -(A 1 3) * A 0 2 = 1; linarith
    · have e := hn (9, 10) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 10 * -(A 1 9) - A 1 10 * -(A 0 9) = 1; linarith
    · have e := hn (1, 2) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 2 * -(A 1 1) - A 1 2 * -(A 0 1) = 1; linarith
    · have e := hn (8, 9) (by decide); dsimp [pluckerCoordinate] at e
      change -(A 0 9) * A 1 8 - -(A 1 9) * A 0 8 = 1; linarith
    · have e := hn (0, 1) (by decide); dsimp [pluckerCoordinate] at e
      change -(A 0 1) * A 1 0 - -(A 1 1) * A 0 0 = 1; linarith
    · have e := hn (7, 8) (by decide); dsimp [pluckerCoordinate] at e
      change A 0 8 * -(A 1 7) - A 1 8 * -(A 0 7) = 1; linarith
  have star_far (i : Fin 15) :
      (star i).1 * (star (i + 1)).2 - (star i).2 * (star (i + 1)).1 =
        -pluckerCoordinate A (opposite i) := by
    fin_cases i
    · change A 0 0 * -(A 1 7) - A 1 0 * -(A 0 7) = -(A 0 0 * A 1 7 - A 0 7 * A 1 0); ring
    · change -(A 0 7) * A 1 14 - -(A 1 7) * A 0 14 = -(A 0 7 * A 1 14 - A 0 14 * A 1 7); ring
    · change A 0 14 * A 1 6 - A 1 14 * A 0 6 = -(A 0 6 * A 1 14 - A 0 14 * A 1 6); ring
    · change A 0 6 * -(A 1 13) - A 1 6 * -(A 0 13) = -(A 0 6 * A 1 13 - A 0 13 * A 1 6); ring
    · change -(A 0 13) * -(A 1 5) - -(A 1 13) * -(A 0 5) = -(A 0 5 * A 1 13 - A 0 13 * A 1 5); ring
    · change -(A 0 5) * A 1 12 - -(A 1 5) * A 0 12 = -(A 0 5 * A 1 12 - A 0 12 * A 1 5); ring
    · change A 0 12 * A 1 4 - A 1 12 * A 0 4 = -(A 0 4 * A 1 12 - A 0 12 * A 1 4); ring
    · change A 0 4 * -(A 1 11) - A 1 4 * -(A 0 11) = -(A 0 4 * A 1 11 - A 0 11 * A 1 4); ring
    · change -(A 0 11) * -(A 1 3) - -(A 1 11) * -(A 0 3) = -(A 0 3 * A 1 11 - A 0 11 * A 1 3); ring
    · change -(A 0 3) * A 1 10 - -(A 1 3) * A 0 10 = -(A 0 3 * A 1 10 - A 0 10 * A 1 3); ring
    · change A 0 10 * A 1 2 - A 1 10 * A 0 2 = -(A 0 2 * A 1 10 - A 0 10 * A 1 2); ring
    · change A 0 2 * -(A 1 9) - A 1 2 * -(A 0 9) = -(A 0 2 * A 1 9 - A 0 9 * A 1 2); ring
    · change -(A 0 9) * -(A 1 1) - -(A 1 9) * -(A 0 1) = -(A 0 1 * A 1 9 - A 0 9 * A 1 1); ring
    · change -(A 0 1) * A 1 8 - -(A 1 1) * A 0 8 = -(A 0 1 * A 1 8 - A 0 8 * A 1 1); ring
    · change A 0 8 * A 1 0 - A 1 8 * A 0 0 = -(A 0 0 * A 1 8 - A 0 8 * A 1 0); ring

  obtain ⟨hn, e, he, hmin⟩ := ha
  have reg : IsGreatest (farValues 7 regular) (-φ) := by
    constructor
    · exact ⟨opposite 0, far_member 0, reg_far _ (far_member 0)⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (reg_far p hp).le
  have best : e ≤ -φ := hmin regular reg_near (-φ) reg
  have lower (i : Fin 15) : φ ≤ (star i).1 * (star (i + 1)).2 - (star i).2 * (star (i + 1)).1 := by
    rw [star_far]
    have le := he.2 ⟨opposite i, far_member i, rfl⟩
    linarith
  have same := fifteen_rigidity φ hφ hφ_pos star (star_near hn) lower
  refine ⟨-φ, ?_⟩
  intro ij mem
  obtain ⟨i, rfl⟩ := far_covers ij mem
  linarith [same i, star_far i]

end MO311964_H3

theorem OMA.solution : type_of% @OMA.S_mo_311964.main := by
  intro d hd A hA
  by_cases large : 8 ≤ d
  · exact False.elim (large_no_minimizer d large A hA)
  have small : d ≤ 7 := by omega
  interval_cases d
  · exact ⟨1, hA.1⟩
  · exact five_minimizers A hA
  · exact seven_minimizers A hA
  · exact ⟨-1, nine_minimizers A hA⟩
  · exact MO311964_H1.eleven_minimizers A hA
  · exact MO311964_H2.thirteen_minimizers A hA
  · exact MO311964_H3.fifteen_minimizers A hA
