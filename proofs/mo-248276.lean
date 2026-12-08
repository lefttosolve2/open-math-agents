import OMAStatements.S_mo_248276
import Mathlib

-- Problem: mo-248276
-- Upstream: https://mathoverflow.net/questions/248276
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux248276

lemma four_dvd_of_even_even {u v : ℤ} (hu : Even u) (hv : Even v) : (4:ℤ) ∣ u * v := by
  obtain ⟨u', rfl⟩ := hu
  obtain ⟨v', rfl⟩ := hv
  exact ⟨u' * v', by ring⟩

lemma not_four_dvd_odd_sq_add_one {q : ℤ} (hq : Odd q) : ¬ (4:ℤ) ∣ q ^ 2 + 1 := by
  obtain ⟨r, rfl⟩ := hq
  rintro ⟨c, hc⟩
  have h : 4 * (r ^ 2 + r) + 2 = 4 * c := by linear_combination hc
  generalize r ^ 2 + r = t at h
  omega

lemma odd_sub_one_mul_ne_two {x y : ℤ} (hx : Odd x) (hy : Odd y) : (x - 1) * (y - 1) ≠ 2 := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  intro h
  have h' : 4 * (r * s) = 2 := by linear_combination h
  generalize r * s = t at h'
  omega

end OMA.Aux248276

open OMA.Aux248276 in
theorem OMA.solution : type_of% @OMA.S_mo_248276.main := by
  intro p a b x y hp hp2 ha hb hx0 hy0 hxo hyo _ _ _ heq
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hP3 : (3:ℤ) ≤ (p:ℤ) := by exact_mod_cast hp3
  have hPodd : Odd (p:ℤ) := by
    obtain ⟨r, hr⟩ := hpodd
    exact ⟨r, by rw [hr]; push_cast; ring⟩
  have hX1 : (1:ℤ) ≤ x := by exact_mod_cast hx0
  have hY1 : (1:ℤ) ≤ y := by exact_mod_cast hy0
  have hXo : Odd (x:ℤ) := by
    obtain ⟨r, hr⟩ := hxo
    exact ⟨r, by rw [hr]; push_cast; ring⟩
  have hYo : Odd (y:ℤ) := by
    obtain ⟨r, hr⟩ := hyo
    exact ⟨r, by rw [hr]; push_cast; ring⟩
  have hPpow : ∀ k : ℕ, 0 < k → (p:ℤ) ≤ (p:ℤ) ^ k :=
    fun k hk => le_self_pow₀ (by linarith) (by omega)
  have hPpos : ∀ k : ℕ, 0 < (p:ℤ) ^ k := fun k => pow_pos (by linarith) k
  -- parity
  have hpar : Odd (a + b) := by
    have hA : Odd ((p:ℤ) ^ a) := hPodd.pow
    have key : ((p:ℤ) ^ a * x - 1) * ((p:ℤ) ^ a * y - 1) = (p:ℤ) ^ (a + b) + 1 := by
      rw [pow_add, ← heq]; ring
    have h4 : (4:ℤ) ∣ (p:ℤ) ^ (a + b) + 1 := by
      rw [← key]
      apply four_dvd_of_even_even
      · exact (hA.mul hXo).sub_odd odd_one
      · exact (hA.mul hYo).sub_odd odd_one
    rcases Nat.even_or_odd (a + b) with ⟨k, hk⟩ | h
    · exfalso
      apply not_four_dvd_odd_sq_add_one (hPodd.pow : Odd ((p:ℤ) ^ k))
      rw [hk, ← mul_two, pow_mul] at h4
      exact h4
    · exact h
  have hxy1 : (1:ℤ) ≤ (x:ℤ) * y := by nlinarith
  have hxyge : (x:ℤ) + y - 1 ≤ (x:ℤ) * y := by
    nlinarith [mul_nonneg (sub_nonneg.2 hX1) (sub_nonneg.2 hY1)]
  -- a ≤ b
  have hab : a ≤ b := by
    by_contra h
    push Not at h
    have hsplit : (p:ℤ) ^ a = (p:ℤ) ^ b * (p:ℤ) ^ (a - b) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit] at heq
    have hB : 3 ≤ (p:ℤ) ^ b := le_trans hP3 (hPpow b hb)
    have hC : 3 ≤ (p:ℤ) ^ (a - b) := le_trans hP3 (hPpow _ (by omega))
    have hCxy : 3 * ((x:ℤ) * y) ≤ (p:ℤ) ^ (a - b) * ((x:ℤ) * y) :=
      mul_le_mul_of_nonneg_right hC (by linarith)
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ (p:ℤ) ^ b - 3)
      (by nlinarith : (0:ℤ) ≤ (p:ℤ) ^ (a - b) * ((x:ℤ) * y) - 1)]
  have hlt : a < b := by
    obtain ⟨k, hk⟩ := hpar
    omega
  have hPb : (p:ℤ) ^ b = (p:ℤ) ^ a * (p:ℤ) ^ (b - a) := by
    rw [← pow_add]; congr 1; omega
  have heq2 := heq
  rw [hPb] at heq2
  set A : ℤ := (p:ℤ) ^ a with hAdef
  set D : ℤ := (p:ℤ) ^ (b - a) with hDdef
  have hA3 : 3 ≤ A := le_trans hP3 (hPpow a ha)
  have hD3 : 3 ≤ D := le_trans hP3 (hPpow _ (by omega))
  have hm : (x:ℤ) + y = A * ((x:ℤ) * y - D) := by linear_combination -heq2
  have hm1 : 1 ≤ (x:ℤ) * y - D := by
    by_contra hc
    push Not at hc
    nlinarith
  have hdvd : ((p ^ a : ℕ) : ℤ) ∣ ((x:ℤ) + y) := by
    push_cast
    exact ⟨_, hm⟩
  have h2a : 2 * a ≤ b := by
    by_contra hc
    push Not at hc
    have hsplit : A = D * (p:ℤ) ^ (a - (b - a)) := by
      rw [hAdef, hDdef, ← pow_add]; congr 1; omega
    have hE : 3 ≤ (p:ℤ) ^ (a - (b - a)) := le_trans hP3 (hPpow _ (by omega))
    have h3D : 3 * D ≤ A := by rw [hsplit]; nlinarith
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ A - 1) (by linarith : (0:ℤ) ≤ (x:ℤ) * y - D - 1)]
  refine ⟨hpar, hab, by exact_mod_cast hdvd, h2a, ?_⟩
  intro h5
  by_contra hc
  have hba : b - a = a := by omega
  have hDA : D = A := by rw [hDdef, hAdef, hba]
  have hA5 : 5 ≤ A := le_trans (by exact_mod_cast h5) (hPpow a ha)
  rcases eq_or_lt_of_le hm1 with h1 | h2
  · apply odd_sub_one_mul_ne_two hXo hYo
    have : (x:ℤ) * y = D + 1 := by linarith
    rw [hDA] at this
    rw [← h1, mul_one] at hm
    linear_combination this - hm
  · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ A - 5) (by linarith : (0:ℤ) ≤ (x:ℤ) * y - D - 2)]
