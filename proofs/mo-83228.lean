import OMAStatements.S_mo_83228
import Mathlib.Tactic.Positivity

open Set

theorem OMA.solution : type_of% @OMA.S_mo_83228.main := by
  intro N B S z dim pos cont inc shot scaling
  have large (l : ℕ) : 1 < N+2*l := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have zero (l) (f : ℝ → ℝ) (hf : f ∈ S l) (init : f 0 = 0) :
      ∀ x ∈ Icc (0:ℝ) 1, f x = 0 := by
    have steps (n : ℕ) : ∀ x ∈ Icc (0:ℝ) 1, B*x ≤ n → f x = 0 := by
      induction n with
      | zero =>
        intro x hx small
        obtain ⟨y,_,hy⟩ := inc l f hf 0 x le_rfl hx.1 hx.2
        rw [init,sub_zero,sub_zero] at hy
        rw [Nat.cast_zero] at small
        exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right
          (hy.trans (mul_nonpos_of_nonpos_of_nonneg small (abs_nonneg _)))
          (by linarith [large l])) (abs_nonneg _))
      | succ n ih =>
        intro x hx small
        by_cases short : B*x ≤ n
        · exact ih x hx short
        have bp : 0 < B := by
          by_contra! h
          exact short ((mul_nonpos_of_nonpos_of_nonneg h hx.1).trans (by positivity))
        let a := (n:ℝ)/B
        have ap : 0 ≤ a := by unfold a; positivity
        have ax : a ≤ x := (div_le_iff₀ bp).mpr (by linarith)
        have ba : B*a = n := mul_div_cancel₀ _ bp.ne'
        have fa := ih a ⟨ap,ax.trans hx.2⟩ ba.le
        have sub : Icc (0:ℝ) x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2
        obtain ⟨r,hr,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx.1)
          ((cont l f hf).mono sub).abs
        suffices f r = 0 by
          have h : |f x| ≤ |f r| := m (right_mem_Icc.mpr hx.1)
          simpa [this] using h
        rcases le_total r a with ra|ar
        · exact ih r (sub hr) ((mul_le_mul_of_nonneg_left ra pos).trans ba.le)
        obtain ⟨y,hy,le⟩ := inc l f hf a r ap ar (sub hr).2
        rw [fa,sub_zero] at le
        have b : B*(r-a) ≤ 1 := by
          rw [Nat.cast_succ] at small
          linarith [mul_le_mul_of_nonneg_left hr.2 pos]
        have my : |f y| ≤ |f r| := m ⟨hy.1,hy.2.trans hr.2⟩
        by_contra ne
        have strict := mul_lt_mul_of_pos_right (large l) (abs_pos.mpr ne)
        linarith [mul_le_mul_of_nonneg_right b (abs_nonneg (f y))]
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt (B*x)
    exact steps n x hx hn.le
  have endpoint (l) (f : ℝ → ℝ) (hf : f ∈ S l) : f 1 = f 0*z l 1 := by
    have h := zero l _ ((S l).sub_mem hf ((S l).smul_mem (f 0) (shot l).1))
      (by simp [(shot l).2]) 1 (right_mem_Icc.mpr zero_le_one)
    exact sub_eq_zero.mp h
  constructor
  · rintro ⟨l,f,hf,endpt,x,hx,nz⟩
    have ne : f 0 ≠ 0 := fun h => nz (zero l f hf h x hx)
    have root := (mul_eq_zero.mp ((endpoint l f hf).symm.trans endpt)).resolve_left ne
    refine ⟨l,Nat.pos_of_ne_zero ?_,?_,root⟩
    · rintro rfl
      obtain ⟨w,hw,wn⟩ := scaling
      exact wn (by rw [endpoint 0 w hw,root,mul_zero])
    · obtain ⟨r,hr,m⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.mpr zero_le_one) (cont l f hf).abs
      have rp : 0 < |f r| := (abs_pos.mpr nz).trans_le (m hx)
      obtain ⟨y,hy,le⟩ := inc l f hf r 1 hr.1 hr.2 le_rfl
      rw [endpt,zero_sub,abs_neg] at le
      apply le_of_mul_le_mul_right _ rp
      exact le.trans (mul_le_mul (mul_le_of_le_one_right pos (sub_le_self _ hr.1))
        (m hy) (abs_nonneg _) pos)
  · rintro ⟨l,_,_,root⟩
    exact ⟨l,z l,(shot l).1,root,0,left_mem_Icc.mpr zero_le_one,
      by rw [(shot l).2];exact one_ne_zero⟩
