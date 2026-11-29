import OMAStatements.S_mo_300271
import Mathlib

open Matrix OMA.S_mo_300271
open scoped MatrixGroups

private def shear (c : ℤ) : SL(2, ℤ) := ⟨triangle 1 c 1, by simp [triangle, Matrix.det_fin_two]⟩

private theorem shear_mul (a b : ℤ) : shear a * shear b = shear (a+b) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear, triangle, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private def shears (d : ℤ) : Subgroup SL(2, ℤ) where
  carrier := {g | ∃ k : ℤ, g = shear (d * k)}
  one_mem' := by
    refine ⟨0, ?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shear, triangle]
  mul_mem' := by
    rintro a b ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k+l, by rw [shear_mul, mul_add]⟩
  inv_mem' := by
    rintro a ⟨k, rfl⟩
    refine ⟨-k, inv_eq_of_mul_eq_one_right ?_⟩
    rw [shear_mul, mul_neg, add_neg_cancel]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shear, triangle]

private theorem shear_triangle (c r s t : ℤ) :
    (shear c : M) * triangle r s t = triangle r (s + c * t) t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear, triangle, Matrix.mul_apply, Fin.sum_univ_two]

private theorem primitive_shift {r s t : ℤ} (c : ℤ) (hp : primitive (triangle r s t)) :
    primitive (triangle r (s + c * t) t) := by
  intro a ha
  apply hp a
  have hr : a ∣ r := ha 0 0
  have ht : a ∣ t := ha 1 1
  have hs : a ∣ s + c * t := ha 0 1
  have hs' : a ∣ s := by simpa using dvd_sub hs (dvd_mul_of_dvd_right ht c)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [triangle, hr, ht, hs']

private def domain (n d : ℤ) : Set M :=
  {A | ∃ r s t, A = triangle r s t ∧ 0 < r ∧ r * t = n ∧ primitive A ∧ d ∣ s}

theorem OMA.solution : type_of% @OMA.S_mo_300271.main := by
  intro n d hn hd
  refine ⟨shears d, domain n d, ?_, ?_, ?_, ?_⟩
  · rintro A ⟨r,s,t,rfl,hr,ht,hp,hs,_,_⟩
    exact ⟨r,s,t,rfl,hr,ht,hp,hs⟩
  · rintro A ⟨r,s,t,rfl,hr,ht,hp,hs⟩
    simpa [triangle, Matrix.det_fin_two, ht] using hp
  · rintro A ⟨r,s,t,rfl,hr,ht,hp,hs⟩ g ⟨k,rfl⟩
    rw [shear_triangle]
    exact ⟨r,_,t,rfl,hr,ht,primitive_shift _ hp,
      dvd_add hs (by rw [mul_assoc]; exact dvd_mul_right _ _)⟩
  · rintro A ⟨r,s,t,rfl,hr,ht,hp,hs⟩
    have ht0 : 0 < t := pos_of_mul_pos_right (show 0 < r * t by rwa [ht]) hr.le
    let m := d * t
    have hm : 0 < m := mul_pos hd ht0
    let k := -(s / m)
    have he (k : ℤ) : s + (d * k) * t = s + k * m := by dsimp [m]; ring
    have hmod : s + k * m = s % m := by
      dsimp [k]
      linarith [Int.emod_add_mul_ediv s m]
    have hdiv (k : ℤ) : d ∣ s + (d * k) * t :=
      dvd_add hs (by rw [mul_assoc]; exact dvd_mul_right _ _)
    refine ⟨triangle r (s + (d*k)*t) t, ⟨?_, ⟨shear (d*k), ⟨k,rfl⟩, shear_triangle _ _ _ _⟩⟩, ?_⟩
    · refine ⟨r,_,t,rfl,hr,ht,primitive_shift _ hp,hdiv k,?_ ,?_⟩
      · rw [he, hmod]; exact Int.emod_nonneg _ hm.ne'
      · rw [he, hmod]; exact Int.emod_lt_of_pos _ hm
    · rintro R ⟨⟨r',s',t',hR,hr',ht',hp',hs',h0,hlt⟩, g, ⟨l, rfl⟩, hg⟩
      rw [shear_triangle] at hg
      have htt : t = t' := by
        have h := congrArg (fun A : M => A 1 1) (hg.trans hR)
        simpa [triangle] using h
      have hss : s + (d*l)*t = s' := by
        have h := congrArg (fun A : M => A 0 1) (hg.trans hR)
        simpa [triangle] using h
      subst t'
      have hss' : s' = s % m := by
        calc
          s' = s' % m := (Int.emod_eq_of_lt h0 hlt).symm
          _ = s % m := by rw [← hss, he, mul_comm l m, Int.add_mul_emod_self_left]
      rw [← hg, hss, hss', he, hmod]
