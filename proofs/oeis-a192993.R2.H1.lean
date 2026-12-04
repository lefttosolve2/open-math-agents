import OMAReductions.R_oeis_a192993_R2

namespace TwoRepresentations

private theorem bothEven (D u v x y p : ℤ)
    (fx : x^2 + D*u^2 = 2*p) (fy : y^2 + D*v^2 = 2*p) :
    (2 : ℤ) ∣ y*u - x*v ∧ (2 : ℤ) ∣ y*u + x*v := by
  have ex : (x : ZMod 2)^2 + (D : ZMod 2)*(u : ZMod 2)^2 = 0 := by
    have h := congrArg (Int.castRingHom (ZMod 2)) fx
    simpa [show (2 : ZMod 2) = 0 by decide] using h
  have ey : (y : ZMod 2)^2 + (D : ZMod 2)*(v : ZMod 2)^2 = 0 := by
    have h := congrArg (Int.castRingHom (ZMod 2)) fy
    simpa [show (2 : ZMod 2) = 0 by decide] using h
  have parity : ∀ d a b c e : ZMod 2, c^2 + d*a^2 = 0 → e^2 + d*b^2 = 0 →
      e*a - c*b = 0 ∧ e*a + c*b = 0 := by decide
  have h := parity _ _ _ _ _ ex ey
  constructor
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact h.1
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact h.2

private theorem impossible (D u v x y m : ℤ) (p : ℕ) (hp : p.Prime)
    (hD : 1 ≤ D) (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y)
    (hxy : x < y) (fx : x^2+D*u^2=m) (fy : y^2+D*v^2=m)
    (sy : y^2<D*v^2) (hm : m = (p : ℤ) ∨ (m = 2*p ∧ p ≠ 2)) : False := by
  have hpz : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have hvu : v < u := by
    by_contra! he
    have huv : u^2 ≤ v^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ v+u by omega)]
    have hlt : x^2 < y^2 := by nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < y+x by omega)]
    nlinarith [mul_le_mul_of_nonneg_left huv (show 0 ≤ D by omega)]
  have low : 0 < y*u-x*v := by
    nlinarith [mul_pos (sub_pos.mpr hxy) hu, mul_pos hx (sub_pos.mpr hvu)]
  have high : y*u+x*v < m := by
    by_cases hd : D = 1
    · subst D
      have hyv : y < v := by
        by_contra! h
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ y+v by omega)]
      have hxv : x-v ≠ 0 := by omega
      nlinarith [sq_nonneg (y-u), sq_pos_of_ne_zero hxv]
    · have du : 0 < (D-1)*u^2 := mul_pos (by omega) (sq_pos_of_pos hu)
      have dv : 0 ≤ (D-1)*v^2 := mul_nonneg (by omega) (sq_nonneg _)
      nlinarith [sq_nonneg (y-u), sq_nonneg (x-v)]
  have dm : (p : ℤ) ∣ m := by
    rcases hm with e | ⟨e,_⟩
    · rw [e]
    · rw [e]
      exact dvd_mul_left _ _
  have product : (p : ℤ) ∣ (y*u-x*v)*(y*u+x*v) := by
    have id : (y*u-x*v)*(y*u+x*v) = m*(u^2-v^2) := by
      linear_combination u^2 * fy - v^2 * fx
    rw [id]
    exact dvd_mul_of_dvd_left dm _
  have exclude (a : ℤ) (ha : 0 < a) (hb : a < m) (pd : (p : ℤ) ∣ a)
      (ev : m = 2*p → (2 : ℤ) ∣ a) : False := by
    rcases hm with e | ⟨e, hp2⟩
    · have h := Int.le_of_dvd ha pd
      omega
    · have h := ev e
      obtain ⟨r,hr⟩ := pd
      have hr0 : 0 < r := by
        by_contra! he
        have := mul_nonpos_of_nonneg_of_nonpos hpz.le he
        omega
      have hr2 : r < 2 := by
        by_contra! he
        have := mul_le_mul_of_nonneg_left he hpz.le
        nlinarith
      have h1 : r = 1 := by omega
      rw [h1, mul_one] at hr
      rw [hr] at h
      have hnat : 2 ∣ p := by exact_mod_cast h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hnat).symm
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd product with left | right
  · apply exclude _ low (by nlinarith [mul_pos hx hv]) left
    intro eq
    exact (bothEven D u v x y p (fx.trans eq) (fy.trans eq)).1
  · apply exclude _ (by nlinarith [mul_pos hx hv]) high right
    intro eq
    exact (bothEven D u v x y p (fx.trans eq) (fy.trans eq)).2
end TwoRepresentations

theorem OMA.solution : OMA.R_oeis_a192993_R2.H1 := by
  intro N D u v x y hD hu hv hx hy hxy fx fy _ sy
  zify at hD hu hv hx hy hxy fx fy sy
  constructor
  · intro prime
    exact TwoRepresentations.impossible D u v x y N N prime hD hu hv hx hy hxy fx fy sy (Or.inl rfl)
  · intro p prime hp hN
    have eq : (N : ℤ) = 2*(p : ℤ) := by exact_mod_cast hN
    exact TwoRepresentations.impossible D u v x y N p prime hD hu hv hx hy hxy fx fy sy (Or.inr ⟨eq,hp⟩)
