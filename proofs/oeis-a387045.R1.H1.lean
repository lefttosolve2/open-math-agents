import OMAReductions.R_oeis_a387045_R1

-- Credit: @vincentkoc. This formalizes the local perturbation underlying
-- Jianqiang Zhao's Theorem 4 (arXiv:2505.06234) for @nixhound's reduction.

namespace LatticeDiskSupport

private def site (p : ℤ × ℤ) : ℂ := ⟨p.1, p.2⟩

private lemma distance_squared (p : ℤ × ℤ) (c : ℂ) :
    dist (site p) c ^ 2 = ((p.1 : ℝ) - c.re)^2 + ((p.2 : ℝ) - c.im)^2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp [site, pow_two]

private lemma finite_sites (c : ℂ) (R : ℝ) :
    {p : ℤ × ℤ | dist (site p) c ≤ R}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|c.re| + |c.im| + R)
  apply ((Set.finite_Icc (-(N:ℤ)) (N:ℤ)).prod (Set.finite_Icc (-(N:ℤ)) (N:ℤ))).subset
  intro p hp
  change dist (site p) c ≤ R at hp
  rw [Complex.dist_eq] at hp
  have hr := abs_le.mp ((Complex.abs_re_le_norm (site p-c)).trans hp)
  have hi := abs_le.mp ((Complex.abs_im_le_norm (site p-c)).trans hp)
  change -R ≤ (p.1:ℝ)-c.re ∧ (p.1:ℝ)-c.re ≤ R at hr
  change -R ≤ (p.2:ℝ)-c.im ∧ (p.2:ℝ)-c.im ≤ R at hi
  change (-(N:ℤ) ≤ p.1 ∧ p.1 ≤ N) ∧ (-(N:ℤ) ≤ p.2 ∧ p.2 ≤ N)
  have cr := abs_le.mp (le_refl |c.re|)
  have ci := abs_le.mp (le_refl |c.im|)
  constructor <;> constructor
  · exact_mod_cast (show -(N:ℝ) ≤ p.1 by linarith [abs_nonneg c.im])
  · exact_mod_cast (show (p.1:ℝ) ≤ N by linarith [abs_nonneg c.im])
  · exact_mod_cast (show -(N:ℝ) ≤ p.2 by linarith [abs_nonneg c.re])
  · exact_mod_cast (show (p.2:ℝ) ≤ N by linarith [abs_nonneg c.re])

private lemma open_sites (c : ℂ) {s : ℝ} (hs : 0 < s) :
    {p : ℤ × ℤ | dist (site p) c < s} =
    {p : ℤ × ℤ | ((p.1:ℝ)-c.re)^2+((p.2:ℝ)-c.im)^2 < s^2} := by
  ext p
  simp only [Set.mem_ofPred_eq, ← distance_squared]
  exact (sq_lt_sq₀ dist_nonneg hs.le).symm


private lemma finite_gap {α : Type*} (f : α → ℝ) (S : Finset α) :
    ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧ ∀ p ∈ S, f p ≠ 0 → g ≤ |f p| := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, le_rfl, by simp⟩
  | insert a S _ ih =>
    obtain ⟨g,hg,h1,h⟩ := ih
    by_cases ha : f a = 0
    · exact ⟨g,hg,h1,by simpa [ha] using h⟩
    · refine ⟨min g |f a|, lt_min hg (abs_pos.mpr ha), (min_le_left ..).trans h1, ?_⟩
      intro p hp hne
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact min_le_right ..
      · exact (min_le_left ..).trans (h p hp hne)

private lemma radial_gap (c : ℂ) (r : ℝ) :
    ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧ ∀ p, dist (site p) c ≠ r → g ≤ |dist (site p) c-r| := by
  obtain ⟨g,hg,h1,h⟩ := finite_gap (fun p => dist (site p) c-r) (finite_sites c (r+1)).toFinset
  refine ⟨g,hg,h1,?_⟩
  intro p hp
  by_cases hR : dist (site p) c ≤ r+1
  · exact h p ((Set.Finite.mem_toFinset _).2 hR) (sub_ne_zero.mpr hp)
  · rw [abs_of_pos (by linarith : 0 < dist (site p) c-r)]
    linarith

private def triangle (B : Set (ℤ × ℤ)) : Prop :=
  ∃ p u v : ℤ × ℤ, u.1*v.2-u.2*v.1 ≠ 0 ∧ ∀ z ∈ ({p,p+u,p+v} : Set (ℤ × ℤ)), z ∈ B

private lemma containing_line (B : Set (ℤ × ℤ)) (h : ¬triangle B) :
    ∃ a b w : ℝ, 0 < a^2+b^2 ∧ ∀ z ∈ B, a*z.1+b*z.2 = w := by
  classical
  by_cases hem : B.Nonempty
  · obtain ⟨p,hp⟩ := hem
    by_cases hmore : ∃ q ∈ B, q ≠ p
    · obtain ⟨q,hq,hne⟩ := hmore
      let u := q-p
      have hu : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
        by_contra! he
        apply hne
        apply Prod.ext <;> apply sub_eq_zero.mp
        · exact he.1
        · exact he.2
      refine ⟨u.2,-(u.1:ℝ), (u.2:ℝ)*p.1-(u.1:ℝ)*p.2, ?_, ?_⟩
      · rcases hu with hu | hu
        · have h' : (u.1:ℝ) ≠ 0 := by exact_mod_cast hu
          nlinarith [sq_pos_of_ne_zero h', sq_nonneg (u.2:ℝ)]
        · have h' : (u.2:ℝ) ≠ 0 := by exact_mod_cast hu
          nlinarith [sq_pos_of_ne_zero h', sq_nonneg (u.1:ℝ)]
      · intro z hz
        have hz' : u.1*(z.2-p.2)-u.2*(z.1-p.1)=0 := by
          by_contra ne
          apply h
          refine ⟨p,u,z-p,ne,?_⟩
          intro t ht
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht with rfl | rfl | rfl
          · exact hp
          · simpa [u] using hq
          · simpa using hz
        have hr : (u.1:ℝ)*((z.2:ℝ)-p.2)-(u.2:ℝ)*((z.1:ℝ)-p.1)=0 := by exact_mod_cast hz'
        linarith only [hr]
    · refine ⟨1,0,p.1,by norm_num,?_⟩
      intro z hz
      have he : z = p := by by_contra hn; exact hmore ⟨z,hz,hn⟩
      simp [he]
  · exact ⟨1,0,0,by norm_num,fun z hz => False.elim (hem ⟨z,hz⟩)⟩

private lemma direction (B : Set (ℤ × ℤ)) (h : ¬triangle B) (c : ℂ) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ p ∈ B, ((p.1:ℝ)-c.re)*w.re+((p.2:ℝ)-c.im)*w.im ≤ 0 := by
  obtain ⟨a,b,v,hn,he⟩ := containing_line B h
  have hw : (⟨a,b⟩ : ℂ) ≠ 0 := by
    intro e
    have ea : a=0 := congrArg Complex.re e
    have eb : b=0 := congrArg Complex.im e
    simp [ea,eb] at hn
  by_cases hv : v ≤ a*c.re + b*c.im
  · refine ⟨⟨a,b⟩,hw,?_⟩
    intro p hp
    change _*a+_*b ≤ 0
    linarith only [he p hp,hv]
  · refine ⟨-(⟨a,b⟩ : ℂ),neg_ne_zero.mpr hw,?_⟩
    intro p hp
    change _*(-a)+_*(-b) ≤ 0
    linarith only [he p hp,hv]

private lemma expand_off_boundary (c : ℂ) {r : ℝ}
    (off : ∀ p, dist (site p) c ≠ r) :
    ∃ s > r, ∀ p, dist (site p) c < s ↔ dist (site p) c < r := by
  obtain ⟨g,hg,_,hgap⟩ := radial_gap c r
  refine ⟨r+g, by linarith, ?_⟩
  intro p
  refine ⟨?_, fun hp => by linarith⟩
  intro hp
  by_contra! he
  have hh := hgap p (off p)
  rw [abs_of_nonneg (sub_nonneg.mpr he)] at hh
  linarith

private lemma shifted_disk (c : ℂ) {r : ℝ} (hr : 0 < r)
    (h : ¬triangle {p | dist (site p) c = r}) :
    ∃ C : ℂ, dist C c < 1 ∧ ∃ s > r,
      ∀ p, dist (site p) C < s ↔ dist (site p) c < r := by
  obtain ⟨w,hw,hside⟩ := direction _ h c
  obtain ⟨g,hg,hg1,hgap⟩ := radial_gap c r
  let e := g/(2*‖w‖)
  have hwn := norm_pos_iff.mpr hw
  have he : 0 < e := div_pos hg (by positivity)
  let C := c + e • w
  have hv : dist C c = g/2 := by
    rw [dist_eq_norm]
    simp only [C,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos he]
    dsimp [e]
    field_simp
  have forward (p) : dist (site p) C ≤ dist (site p) c + g/2 := by
    simpa [hv] using dist_triangle_right (site p) C c
  have backward (p) : dist (site p) c ≤ dist (site p) C + g/2 := by
    simpa [hv] using dist_triangle (site p) C c
  have boundary (p) (hp : dist (site p) c = r) : r < dist (site p) C := by
    have hdot := hside p hp
    have hd1 := distance_squared p c
    have hd2 := distance_squared p C
    have hcR : C.re = c.re+e*w.re := by simp [C]
    have hcI : C.im = c.im+e*w.im := by simp [C]
    rw [hcR,hcI] at hd2
    rw [hp] at hd1
    have hnorm : 0 < w.re^2 + w.im^2 := by
      have hn := sq_pos_of_pos hwn
      rw [Complex.sq_norm,Complex.normSq_apply] at hn
      simpa [pow_two] using hn
    have ds : r^2 < dist (site p) C ^2 := by
      rw [hd1,hd2]
      nlinarith only [mul_pos (sq_pos_of_pos he) hnorm,
        mul_nonpos_of_nonneg_of_nonpos he.le hdot]
    exact (sq_lt_sq₀ hr.le dist_nonneg).mp ds
  have inner (p) (hp : dist (site p) c < r) : dist (site p) C < r := by
    have hh := hgap p hp.ne
    rw [abs_of_neg (sub_neg.mpr hp)] at hh
    linarith [forward p]
  have outer (p) (hp : r < dist (site p) c) : r < dist (site p) C := by
    have hh := hgap p hp.ne'
    rw [abs_of_pos (sub_pos.mpr hp)] at hh
    linarith [backward p]
  have trich (p) : (dist (site p) C < r ∧ dist (site p) c < r) ∨
      (r < dist (site p) C ∧ r ≤ dist (site p) c) := by
    rcases lt_trichotomy (dist (site p) c) r with hp|hp|hp
    · exact Or.inl ⟨inner p hp,hp⟩
    · exact Or.inr ⟨boundary p hp,hp.ge⟩
    · exact Or.inr ⟨outer p hp,hp.le⟩
  obtain ⟨s,hs,hcut⟩ := expand_off_boundary C (r := r) (fun p => by
    rcases trich p with ⟨lt,_⟩|⟨gt,_⟩ <;> order)
  refine ⟨C,by rw [hv]; linarith,s,hs,?_⟩
  intro p
  rw [hcut p]
  rcases trich p with ⟨lt,hlt⟩|⟨gt,hge⟩ <;> constructor <;> intro h' <;> order

end LatticeDiskSupport
open LatticeDiskSupport OMA.S_oeis_a387045

theorem OMA.solution : OMA.R_oeis_a387045_R1.H1 := by
  classical
  intro x y r hr hmax
  let c : ℂ := ⟨x,y⟩
  have ht : triangle {p | dist (site p) c = r} := by
    by_contra h
    obtain ⟨C,hnear,s,hs,he⟩ := shifted_disk c hr h
    apply hmax C.re C.im s ?_ hs
    · have ids : Set.ncard {p : ℤ × ℤ | dist (site p) C < s} =
          Set.ncard {p : ℤ × ℤ | dist (site p) c < r} :=
        congrArg Set.ncard (Set.ext he)
      rw [open_sites C (hr.trans hs),open_sites c hr] at ids
      exact ids
    · have hh := (sq_lt_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr hnear
      rw [Complex.dist_eq,Complex.sq_norm,Complex.normSq_apply] at hh
      change (C.re-x)*(C.re-x)+(C.im-y)*(C.im-y) < (1:ℝ)^2 at hh
      nlinarith only [hh]
  obtain ⟨p,u,v,det,htri⟩ := ht
  refine ⟨p,u,v,det,?_⟩
  intro z hz
  have h : dist (site z) c = r := htri z hz
  exact (distance_squared z c).symm.trans (congrArg (fun a : ℝ => a^2) h)
