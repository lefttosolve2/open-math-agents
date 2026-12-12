import OMAStatements.S_mo_161453
open OMA.S_mo_161453

private lemma normPos (x : V) (h : x ≠ 0) : 0 < dot x x := by
  unfold dot
  by_cases h₁ : x.1 = 0
  · have h₂ : x.2 ≠ 0 := fun he => h (Prod.ext h₁ he)
    nlinarith [sq_pos_of_ne_zero h₂]
  · nlinarith [sq_pos_of_ne_zero h₁, sq_nonneg x.2]

private lemma inverses (y : V) (u v : ℝ) (h : detG y u v ≠ 0) (a : V) :
    G y u v (H y u v a) = a ∧ H y u v (G y u v a) = a := by
  constructor <;> apply Prod.ext <;> simp only [G,H,dot] <;>
    field_simp <;> simp only [detG,dot] <;> ring

private lemma symG (y : V) (u v : ℝ) (a b : V) :
    dot (G y u v a) b = dot a (G y u v b) := by
  simp only [G,dot]; ring

private lemma symH (y : V) (u v : ℝ) (a b : V) :
    dot (H y u v a) b = dot a (H y u v b) := by
  simp only [H,dot]; ring

private lemma posG (y : V) (u v : ℝ) (hu : 0 < u) (hr : 0 < radial y u v)
    (x : V) (hx : x ≠ 0) : 0 < dot (G y u v x) x := by
  rcases le_total 0 v with hv | hv
  · have he : dot (G y u v x) x = u * dot x x + v * (dot y x)^2 := by
      simp only [G,dot]; ring
    rw [he]
    exact add_pos_of_pos_of_nonneg (mul_pos hu (normPos x hx)) (mul_nonneg hv (sq_nonneg _))
  · have he : dot (G y u v x) x =
        radial y u v * dot x x + (-v) * (y.1*x.2-y.2*x.1)^2 := by
      simp only [G,dot,radial,energy]; ring
    rw [he]
    exact add_pos_of_pos_of_nonneg (mul_pos hr (normPos x hx))
      (mul_nonneg (neg_nonneg.mpr hv) (sq_nonneg _))

private lemma coordD (x a : ℝ) :
    HasDerivAt (fun s : ℝ => x + s*a) a 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add x)

private lemma profileD (f : ℝ → ℝ) (y a : V) (d : ℝ) (hf : HasDerivAt f d (energy y)) :
    HasDerivAt (fun s : ℝ => f (energy (y + s • a))) (d * dot y a) 0 := by
  have p := coordD y.1 a.1
  have q := coordD y.2 a.2
  have h : HasDerivAt (fun s : ℝ => energy (y + s • a)) (dot y a) 0 := by
    have k := ((p.mul p).add (q.mul q)).div_const 2
    have hv : dot y a = (a.1*(y.1+0*a.1)+(y.1+0*a.1)*a.1+
        (a.2*(y.2+0*a.2)+(y.2+0*a.2)*a.2))/2 := by unfold dot; ring
    rw [hv]
    exact k
  exact HasDerivAt.comp 0 (by simpa using hf : HasDerivAt f d (energy (y + (0:ℝ) • a))) h

private lemma colD (f g : ℝ → ℝ) (y a b : V) (d e : ℝ)
    (hf : HasDerivAt f d (energy y)) (hg : HasDerivAt g e (energy y)) :
    along (column f g b) y a =
      (d * dot y a * b.1 + (e * dot y a * dot y b + g (energy y) * dot a b) * y.1 +
        g (energy y) * dot y b * a.1,
       d * dot y a * b.2 + (e * dot y a * dot y b + g (energy y) * dot a b) * y.2 +
        g (energy y) * dot y b * a.2) := by
  have p := coordD y.1 a.1
  have q := coordD y.2 a.2
  have r := profileD f y a d hf
  have z := (profileD g y a e hg).mul ((p.mul_const b.1).add (q.mul_const b.2))
  have k := (((r.mul_const b.1).add (z.mul p)).prodMk
    ((r.mul_const b.2).add (z.mul q))).deriv
  unfold along column G
  simpa only [Pi.add_apply,Pi.mul_apply,zero_smul,add_zero,zero_mul,dot,add_assoc,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] using k

private lemma bracketEq (f g : ℝ → ℝ) (y : V) (d e : ℝ)
    (hf : HasDerivAt f d (energy y)) (hg : HasDerivAt g e (energy y)) :
    bracket f g y =
      (-(f (energy y)*d + g (energy y)*(2*energy y*d-f (energy y)))*y.2,
        (f (energy y)*d + g (energy y)*(2*energy y*d-f (energy y)))*y.1) := by
  unfold bracket
  rw [colD f g _ _ _ d e hf hg, colD f g _ _ _ d e hf hg]
  apply Prod.ext <;> simp only [column,G,energy,dot,Prod.fst_sub,Prod.snd_sub] <;> ring

private lemma chartD (f : ℝ → ℝ) (y a : V) (u v d : ℝ)
    (hf : HasDerivAt f d (energy y)) (he : f (energy y) = u)
    (hu : u ≠ 0) (hd : detG y u v ≠ 0) (hr : detG y u v * d = u^2 * v) :
    HasDerivAt (fun s : ℝ => imag f (y + s • a)) (H y u v a) 0 := by
  have r := profileD f y a d hf
  have hn : f (energy (y + (0:ℝ) • a)) ≠ 0 := by simpa [he] using hu
  have h := ((coordD y.1 a.1).div r hn).prodMk ((coordD y.2 a.2).div r hn)
  have hval : H y u v a =
      ((a.1*u-y.1*(d*dot y a))/u^2,(a.2*u-y.2*(d*dot y a))/u^2) := by
    apply Prod.ext <;> simp only [H] <;> field_simp
    all_goals simp only [detG,dot] at hr ⊢
    · linear_combination y.1 * (y.1*a.1+y.2*a.2) * hr
    · linear_combination y.2 * (y.1*a.1+y.2*a.2) * hr
  rw [hval]
  simp only [zero_smul,add_zero,zero_mul,he] at h
  exact h

private lemma crit (y : V) (u v d : ℝ) (hu : 0 < u) :
    (-(u*d+v*(2*energy y*d-u))*y.2,(u*d+v*(2*energy y*d-u))*y.1) = (0 : V) ↔
      y = 0 ∨ (2*energy y*d-u ≠ 0 ∧ v = prescription (energy y) u d) := by
  by_cases hy : y = 0
  · simp [hy]
  rw [or_iff_right hy]
  constructor
  · intro h
    have hz : u*d+v*(2*energy y*d-u) = 0 := by
      by_contra hn
      exact hy (Prod.ext (mul_eq_zero.mp (congrArg Prod.snd h) |>.resolve_left hn)
        (mul_eq_zero.mp (congrArg Prod.fst h) |>.resolve_left (neg_ne_zero.mpr hn)))
    have hd : 2*energy y*d-u ≠ 0 := by
      intro he
      rw [he,mul_zero,add_zero] at hz
      have := (mul_eq_zero.mp hz).resolve_left hu.ne'
      rw [this] at he
      linarith
    exact ⟨hd,(eq_div_iff hd).mpr (by linarith)⟩
  · rintro ⟨hd,hv⟩
    have hz := (eq_div_iff hd).mp hv
    rw [hz]
    simp [neg_mul]

theorem OMA.solution : type_of% @OMA.S_mo_161453.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y u v hu hr
    have hd : 0 < detG y u v := by
      rw [show detG y u v = u * radial y u v by unfold detG radial energy; ring]
      exact mul_pos hu hr
    have hi := inverses y u v hd.ne'
    have hg (x : V) := (hi x).1
    have hh (x : V) := (hi x).2
    refine ⟨hd,hi,?_,?_⟩
    · intro a ha
      have h₁ (x : V) : 0 ≤ dot (G y u v x) x := by
        by_cases h : x = 0
        · simp [h,dot]
        exact (posG y u v hu hr x h).le
      unfold metric
      rw [show dot (H y u v a.2) a.2 = dot (G y u v (H y u v a.2)) (H y u v a.2) by
        rw [hg]; unfold dot; ring]
      by_cases h : a.1 = 0
      · have hn : H y u v a.2 ≠ 0 := by
          intro he
          apply ha
          apply Prod.ext h
          have k := hg a.2
          rw [he] at k
          simp [G,dot] at k
          exact k.symm
        exact add_pos_of_nonneg_of_pos (h₁ _) (posG y u v hu hr _ hn)
      exact add_pos_of_pos_of_nonneg (posG y u v hu hr _ h) (h₁ _)
    · intro a b
      have gn (x : V) : G y u v (-x) = -G y u v x := by
        ext <;> simp [G,dot] <;> ring
      refine ⟨?_,?_,?_,?_⟩
      · unfold metric
        rw [symG,symH]; unfold dot; ring
      · simp [J,gn,hg,hh]; rfl
      · simp only [metric,J,gn,hg,hh]
        rw [← symG]
        have hb := symH y u v a.2 b.2
        unfold dot at hb
        simp [dot]; linarith
      · simp only [metric,J,gn,hg,hh]
        simp [dot]; ring
  · intro f g y d e hf he hu
    rw [bracketEq f g y d e hf he]
    exact crit y _ _ d hu
  · intro f y d v hf hu hn hv
    set u := f (energy y)
    have he := (eq_div_iff hn).mp hv
    have hr : radial y u v * (u - 2*energy y*d) = u^2 := by
      unfold radial
      linear_combination -2 * energy y * he
    have hp := sq_pos_of_ne_zero hu.ne'
    have hd : detG y u v ≠ 0 := by
      rw [show detG y u v = u * radial y u v by unfold detG radial energy; ring]
      exact mul_ne_zero hu.ne' (left_ne_zero_of_mul (hr.symm ▸ hp.ne' :
        radial y u v * (u - 2*energy y*d) ≠ 0))
    have hs : detG y u v * d = u^2*v := by
      unfold detG
      unfold energy at he
      linear_combination u * he
    have hi := inverses y u v hd
    refine ⟨?_,fun a => chartD f y a u v d hf rfl hu.ne' hd hs,?_,?_⟩
    · have ht : 0 < radial y u v * (u - 2*energy y*d) := hr.symm ▸ hp
      constructor
      · intro h
        exact sub_pos.mp (pos_of_mul_pos_right ht h.le)
      · intro h
        exact pos_of_mul_pos_left ht (sub_pos.mpr h).le
    · have left : Function.LeftInverse (fun a : W => (a.1,G y u v a.2)) (tangent y u v) :=
        fun a => Prod.ext rfl (hi a.2).1
      have right : Function.RightInverse (fun a : W => (a.1,G y u v a.2)) (tangent y u v) :=
        fun a => Prod.ext rfl (hi a.2).2
      exact ⟨left.injective,right.surjective⟩
    · intro a
      exact Prod.ext rfl (hi a.1).2
  · intro y
    refine ⟨?_,?_,?_,?_⟩
    · simpa using (hasDerivAt_id' (energy y)).const_mul (2:ℝ)
    · unfold energy dot; ring
    · rintro rfl; simp [energy,dot]
    · intro hy
      have ht : 0 < energy y := half_pos (normPos y hy)
      have hn : 2*energy y*2-2*energy y ≠ 0 := by linarith
      refine ⟨hn,(div_eq_iff hn).mpr (by ring),?_,?_⟩ <;> unfold radial <;> linarith
  · intro y
    refine ⟨hasDerivAt_const _ _,?_,?_,?_,?_⟩
    · simp [prescription]
    · simp [radial]
    · funext a; ext <;> simp [J,standard,G,H,detG]
    · intro a b; simp [metric,G,H,detG,dot]
