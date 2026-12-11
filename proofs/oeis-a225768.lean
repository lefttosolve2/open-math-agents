import OMAStatements.S_oeis_a225768

open OMA.S_oeis_a225768

open Polynomial AdjoinRoot


private theorem noLatePrime {k m : ℕ} (hm : 0 < m) (hk : m ^ 3 < k) :
    ¬ (k ^ 6 + m ^ 3).Prime := by
  intro hp
  have hmk : m < k := lt_of_le_of_lt (Nat.le_self_pow (by decide) m) hk
  have hsq : m < k ^ 2 := hmk.trans_le (Nat.le_self_pow (by decide) k)
  let b := k ^ 2 * (k ^ 2 - m) + m ^ 2
  have hk2 : 2 ≤ k := by omega
  have hb : 1 < b := by
    have hprod : 2 ≤ k ^ 2 * (k ^ 2 - m) := by
      calc
        2 ≤ k := hk2
        _ ≤ k ^ 2 := Nat.le_self_pow (by decide) _
        _ ≤ k ^ 2 * (k ^ 2 - m) := Nat.le_mul_of_pos_right _ (by omega)
    dsimp [b]
    omega
  have hfactor : k ^ 6 + m ^ 3 = (k ^ 2 + m) * b := by
    zify [b, hsq.le]
    ring
  rcases (Nat.dvd_prime hp).mp ⟨b, hfactor⟩ with h | h
  · omega
  · have hg : k ^ 2 + m < (k ^ 2 + m) * b := by
      calc
        k ^ 2 + m = (k ^ 2 + m) * 1 := by simp
        _ < _ := Nat.mul_lt_mul_of_pos_left hb (by omega)
    omega

/-- The degree of any irreducible factor is even, by positivity of an
even power of its root norm. A proper even degree is coprime to three,
which would make the constant a rational cube. -/
private theorem irreducibleSix {n : ℕ} (hn : 0 < n)
    (hcube : ∀ m : ℕ, m ^ 3 ≠ n) : Irreducible (X ^ 6 - C (-(n : ℚ))) := by
  let f : ℚ[X] := X ^ 6 - C (-(n : ℚ))
  have hdeg : f.natDegree = 6 := natDegree_X_pow_sub_C
  have hf : f ≠ 0 := X_pow_sub_C_ne_zero (by decide) _
  have hnunit : ¬ IsUnit f := by
    intro hu
    have hd : f.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some
      (Polynomial.isUnit_iff_degree_eq_zero.mp hu)
    omega
  obtain ⟨g, hg, hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hnunit hf
  have hle : g.natDegree ≤ 6 := (natDegree_le_of_dvd hdiv hf).trans_eq hdeg
  have hpos : 0 < g.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hg)
  suffices hd : g.natDegree = 6 from
    (associated_of_dvd_of_natDegree_le hdiv hf (hdeg.trans hd.symm).le).irreducible hg
  by_contra hne
  let : Fact (Irreducible g) := ⟨hg⟩
  have hroot := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hdiv (AdjoinRoot.eval₂_root g)
  change eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g) (X ^ 6 - C (-(n : ℚ))) = 0 at hroot
  rw [eval₂_sub, eval₂_pow, eval₂_C, eval₂_X, sub_eq_zero] at hroot
  have hnorm : (Algebra.norm ℚ (AdjoinRoot.root g)) ^ 6 = (-(n : ℚ)) ^ g.natDegree := by
    rw [← map_pow, hroot, ← AdjoinRoot.algebraMap_eq]
    calc
      _ = (-(n : ℚ)) ^ Module.finrank ℚ (AdjoinRoot g) :=
        Algebra.norm_algebraMap (R := ℚ) (S := AdjoinRoot g) _
      _ = _ := by rw [(powerBasis hg.ne_zero).finrank, powerBasis_dim hg.ne_zero]
  have heven : Even g.natDegree := by
    by_contra h
    have hodd := Nat.not_even_iff_odd.mp h
    have hl : 0 ≤ (Algebra.norm ℚ (AdjoinRoot.root g)) ^ 6 := by positivity
    have hneg : -(n : ℚ) < 0 := by exact neg_neg_of_pos (by exact_mod_cast hn)
    have hr : (-(n : ℚ)) ^ g.natDegree < 0 := hodd.pow_neg hneg
    linarith
  obtain ⟨e, he⟩ := heven
  have hcases : g.natDegree = 2 ∨ g.natDegree = 4 := by omega
  have hcop : g.natDegree.Coprime 3 := by rcases hcases with h | h <;> rw [h] <;> decide
  have hpower : (-(n : ℚ)) ^ g.natDegree ∈ Set.range (fun x : ℚ => x ^ 3) := by
    refine ⟨(Algebra.norm ℚ (AdjoinRoot.root g)) ^ 2, ?_⟩
    change ((Algebra.norm ℚ (AdjoinRoot.root g)) ^ 2) ^ 3 = _
    rw [← pow_mul]
    exact hnorm
  obtain ⟨c, hc⟩ := (pow_mem_range_pow_of_coprime hcop (-(n : ℚ))).mp hpower
  have hc' : c ^ 3 = -(n : ℚ) := hc
  have hden : c.den ^ 3 = 1 := by
    rw [← Rat.den_pow, hc', ← Int.cast_natCast, ← Int.cast_neg, Rat.den_intCast]
  have hd : c.den = 1 := (Nat.pow_eq_one.mp hden).resolve_right (by decide)
  have hcast : (c.num : ℚ) = c := by simpa [hd] using c.num_div_den
  have hnum : c.num ^ 3 = -(n : ℤ) := by
    exact_mod_cast (show (c.num : ℚ) ^ 3 = -(n : ℚ) by rw [hcast, hc'])
  exact hcube c.num.natAbs (by simpa [Int.natAbs_pow] using congrArg Int.natAbs hnum)

theorem OMA.solution : type_of% @OMA.S_oeis_a225768.main := by
  constructor
  · intro n hn hlate
    have hs : {k : ℕ | 0 < k ∧ (k ^ 6 + n).Prime}.Nonempty := by
      by_contra! h
      simp [firstPrimeValue, h] at hlate
    have hk := Nat.sInf_mem hs
    change 0 < firstPrimeValue n ∧ ((firstPrimeValue n) ^ 6 + n).Prime at hk
    rw [← sub_neg_eq_add, ← map_neg]
    apply irreducibleSix (by omega)
    intro m hm
    have hmpos : 0 < m := by
      by_contra! hz
      have hz' : m = 0 := by omega
      simp [hz'] at hm
      omega
    exact noLatePrime hmpos (hm ▸ hlate) (hm.symm ▸ hk.2)
  · intro hb n hirr
    let f := (X : ℤ[X]) ^ 6 + C (n : ℤ)
    have hfmap : f.map (Int.castRingHom ℚ) = X ^ 6 + C (n : ℚ) := by simp [f]
    have hfmonic : f.Monic := monic_X_pow_add_C (n : ℤ) (by decide)
    have hprimitive (p : ℕ) (hp : p.Prime) : ∃ x : ℕ, ¬ (p : ℤ) ∣ f.eval (x : ℤ) := by
      by_cases hd : p ∣ n
      · refine ⟨1, ?_⟩
        intro he
        have hdn : (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hd
        have hn1 : (p : ℤ) ∣ (n : ℤ) + 1 := by simpa [f, add_comm] using he
        have h1 : (p : ℤ) ∣ 1 := by
          have hh := dvd_sub hn1 hdn
          simpa using hh
        exact hp.not_dvd_one (by exact_mod_cast h1)
      · exact ⟨0, by simpa [f, Int.natCast_dvd_natCast] using hd⟩
    obtain ⟨x, hx, hxp⟩ :=
      hb f (hfmap ▸ hirr) (by simp [hfmonic.leadingCoeff]) hprimitive 1
    have heval : f.eval (x : ℤ) = ((x ^ 6 + n : ℕ) : ℤ) := by simp [f]
    rw [heval, Int.toNat_natCast] at hxp
    have hp : (x ^ 6 + n).Prime := hxp
    exact (Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ (k ^ 6 + n).Prime})
      ⟨x, hx, hp⟩).1
