import OMAStatements.S_mo_89054
open OMA.S_mo_89054

theorem OMA.solution : type_of% @OMA.S_mo_89054.main := by
  refine ⟨?_, ⟨⟨1,0,0,0,by norm_num⟩,⟨0,1,0,0,by norm_num⟩,?_⟩,
    ⟨⟨1,0,0,0,by norm_num⟩,⟨1,1,0,0,by norm_num⟩,?_⟩⟩
  · rintro A B m n ⟨x,y,z,w,hm⟩ ⟨x',y',z',w',hn⟩
    refine ⟨x*x'-A*y*y'-B*z*z'-A*B*w*w',
      x*y'+y*x'+B*(z*w'-w*z'), x*z'+z*x'+A*(w*y'-y*w'),
      x*w'+w*x'+y*z'-z*y', ?_⟩
    rw [← hm, ← hn]
    ring
  · rintro ⟨x,y,z,w,h⟩
    have hbd (a : ℤ) (ha : a^2 ≤ 7) : -2 ≤ a ∧ a ≤ 2 := by
      constructor <;> by_contra! hc
      · have hp : 0 ≤ (a+3) * (a-3) := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        nlinarith only [hp, ha]
      · have hp : 0 ≤ (a+3) * (a-3) := mul_nonneg (by omega) (by omega)
        nlinarith only [hp, ha]
    obtain ⟨hx₀,hx₁⟩ := hbd x (by nlinarith [sq_nonneg y,sq_nonneg z,sq_nonneg w])
    obtain ⟨hz₀,hz₁⟩ := hbd z (by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg w])
    have hbw (a : ℤ) (ha : a^2 ≤ 3) : -1 ≤ a ∧ a ≤ 1 := by
      constructor <;> by_contra! hc
      · have hp : 0 ≤ (a+2)*(a-2) := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        nlinarith only [hp, ha]
      · have hp : 0 ≤ (a+2)*(a-2) := mul_nonneg (by omega) (by omega)
        nlinarith only [hp, ha]
    obtain ⟨hy₀,hy₁⟩ := hbw y (by nlinarith [sq_nonneg x,sq_nonneg z,sq_nonneg w])
    obtain ⟨hw₀,hw₁⟩ := hbw w (by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z])
    have hyw : y = 0 ∧ w = 0 := by
      interval_cases y <;> interval_cases w <;> norm_num at h ⊢ <;> omega
    rcases hyw with ⟨rfl,rfl⟩
    interval_cases x <;> interval_cases z <;> norm_num at h
  · rintro ⟨x,y,z,w,h⟩
    let P (u v : ℤ) := 3*u^2+u*v+3*v^2
    have hmin (u v : ℤ) : 5*(u^2+v^2) ≤ 2 * P u v := by
      dsimp [P]
      nlinarith only [sq_nonneg (u+v)]
    have hsum : P x y + P z w = 21 := by dsimp [P]; linarith only [h]
    have hbound (u v : ℤ) (hu : P u v ≤ 21) : -2 ≤ u ∧ u ≤ 2 := by
      have hu2 : u^2 < 9 := by nlinarith only [hmin u v, hu, sq_nonneg v]
      constructor <;> by_contra! hc
      · have hp : 0 ≤ (u+3)*(u-3) := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        nlinarith only [hp, hu2]
      · have hp : 0 ≤ (u+3)*(u-3) := mul_nonneg (by omega) (by omega)
        nlinarith only [hp, hu2]
    have hsym (u v : ℤ) : P u v = P v u := by dsimp [P]; ring
    have hvalues (u v : ℤ) (hu : P u v ≤ 21) :
        P u v = 0 ∨ P u v = 3 ∨ P u v = 5 ∨ P u v = 7 ∨ P u v = 12 ∨
        P u v = 13 ∨ P u v = 17 ∨ P u v = 20 := by
      obtain ⟨hu₀,hu₁⟩ := hbound u v hu
      obtain ⟨hv₀,hv₁⟩ := hbound v u (by rwa [← hsym])
      interval_cases u <;> interval_cases v <;> norm_num [P] at hu <;> norm_num [P]
    obtain hh := hvalues x y (by nlinarith only [hsum, hmin z w,sq_nonneg z,sq_nonneg w])
    obtain hj := hvalues z w (by nlinarith only [hsum, hmin x y,sq_nonneg x,sq_nonneg y])
    rcases hh with h₀|h₀|h₀|h₀|h₀|h₀|h₀|h₀ <;> rw [h₀] at hsum <;> try omega
