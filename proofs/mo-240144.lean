import OMAStatements.S_mo_240144

open OMA.S_mo_240144

namespace OMA.X_mo_240144

theorem two_eq_zero (A : Type) [CommRing A] [Algebra K A] : (2 : A) = 0 := by
  rw [← map_ofNat (algebraMap K A) 2]
  have : (2 : K) = 0 := by decide
  rw [this, map_zero]

theorem sq_cycle (A : Type) [CommRing A] [Algebra K A] (δ : Derivation K A A) (a : A) :
    δ (a * a) = 0 := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  rw [← two_mul, two_eq_zero A, zero_mul]

end OMA.X_mo_240144

open OMA.X_mo_240144 in
theorem OMA.solution : type_of% @OMA.S_mo_240144.main := by
  constructor
  · rintro ⟨A, _, _, δ, φ, hsurj, -, hcomm, hcyc⟩
    obtain ⟨a, ha⟩ := hsurj (TrivSqZeroExt.inl Polynomial.X)
    obtain ⟨c, b, hab⟩ := hcyc _ (sq_cycle A δ a)
    have h := congrArg φ hab
    rw [map_add, hcomm, map_mul, ha, AlgHom.commutes] at h
    have h2 := congrArg (fun t : StrictDisk => (t.fst).coeff 2) h
    have e : (algebraMap K StrictDisk c).fst = Polynomial.C c :=
      (TrivSqZeroExt.fstHom K (Polynomial K) (Polynomial K)).commutes c
    simp only [TrivSqZeroExt.fst_add, e, strictDifferential, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, add_zero, Polynomial.coeff_C] at h2
    rw [← sq, Polynomial.coeff_X_pow] at h2
    simp at h2
  · rintro ⟨A, _, _, δ, φ, hsurj, -, hcomm, hcyc⟩
    obtain ⟨a, ha⟩ := hsurj (MvPolynomial.X false)
    obtain ⟨c, b, hab⟩ := hcyc _ (sq_cycle A δ a)
    have h := congrArg φ hab
    rw [map_add, hcomm, map_mul, ha, AlgHom.commutes] at h
    have h1 := congrArg (MvPolynomial.eval (fun i : Bool => if i then (0 : K) else 1)) h
    have h0 := congrArg (MvPolynomial.eval (fun _ : Bool => (0 : K))) h
    simp [gradedDifferential, MvPolynomial.algebraMap_eq] at h1 h0
    rw [← h0] at h1
    exact absurd h1 (by decide)
