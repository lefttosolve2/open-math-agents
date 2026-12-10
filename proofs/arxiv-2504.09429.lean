import OMAStatements.S_arxiv_2504_09429

open Polynomial

namespace OMA.P_arxiv_2504_09429

lemma dvd_central (p : ℕ) (hp : p.Prime) (n : ℕ) (h1 : p ≤ 2 * n) (h2 : n < p) :
    p ∣ (2 * n).choose n := by
  rw [two_mul]
  exact hp.dvd_choose_add h2 h2 (by omega)

lemma not_dvd_central (p : ℕ) (hp : p.Prime) (n : ℕ) (h1 : 2 * n < p) :
    ¬ p ∣ (2 * n).choose n := by
  intro h
  have h3 : p ∣ (2 * n).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
  rw [hp.dvd_factorial] at h3
  omega

lemma lucas_central (p : ℕ) (hp : p.Prime) (u v : ℕ) (hu : u < p) :
    (2 * (u + p * v)).choose (u + p * v) ≡ (2 * u).choose u * (2 * v).choose v [MOD p] := by
  haveI := Fact.mk hp
  have L := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := 2 * (u + p * v)) (k := u + p * v) (p := p)
  have hk1 : (u + p * v) % p = u := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have hk2 : (u + p * v) / p = v := by
    rw [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hu, zero_add]
  rw [hk1, hk2] at L
  rcases lt_or_ge (2 * u) p with h | h
  · have e : 2 * (u + p * v) = 2 * u + p * (2 * v) := by ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ hp.pos,
      Nat.div_eq_of_lt h, zero_add] at L
    rw [e]; exact L
  · have e : 2 * (u + p * v) = (2 * u - p) + p * (2 * v + 1) := by
      rw [Nat.mul_add p, mul_one, Nat.mul_add 2, show p * (2 * v) = 2 * (p * v) by ring]
      omega
    have hlt : 2 * u - p < p := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
      Nat.choose_eq_zero_of_lt (show 2 * u - p < u by omega), zero_mul] at L
    have hd := dvd_central p hp u h hu
    have : (2 * u).choose u * (2 * v).choose v ≡ 0 [MOD p] :=
      Nat.modEq_zero_iff_dvd.mpr (Dvd.dvd.mul_right hd _)
    rw [e]; exact L.trans this.symm

end OMA.P_arxiv_2504_09429

open OMA.P_arxiv_2504_09429 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_09429.main := by
  intro p hp
  refine ⟨fun u v hu => lucas_central p hp u v hu, fun u v hu => ?_,
    fun n h1 h2 => dvd_central p hp n h1 h2, ?_⟩
  · have := (lucas_central p hp u v hu).pow 2
    rw [mul_pow] at this
    exact this
  · intro hp2
    have hodd : p % 2 = 1 := (hp.eq_one_or_self_of_dvd 2 |>.mt (by omega) |> fun h => by
      rcases Nat.even_or_odd p with ⟨r, hr⟩ | ⟨r, hr⟩
      · exfalso
        have : 2 ∣ p := ⟨r, by omega⟩
        rcases hp.eq_one_or_self_of_dvd 2 this with h | h <;> omega
      · omega)
    have hcoeff : ∀ N, (OMA.S_arxiv_2504_09429.truncation p).coeff N =
        if N < p then ((((2 * N).choose N) ^ 2 : ℕ) : ZMod p) else 0 := by
      intro N
      unfold OMA.S_arxiv_2504_09429.truncation
      rw [finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_range]
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hcoeff]
      split_ifs with hNp
      · rw [ZMod.natCast_eq_zero_iff]
        exact Dvd.dvd.pow (dvd_central p hp N (by omega) hNp) (by norm_num)
      · rfl
    · rw [hcoeff, if_pos (by omega)]
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      exact not_dvd_central p hp _ (by omega) (hp.dvd_of_dvd_pow h)
