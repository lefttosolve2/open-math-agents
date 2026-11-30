import OMAStatements.S_mo_18860
import Mathlib

open OMA.S_mo_18860

theorem X_necklace_shift {n : ℕ} (a : I n) (d : Exp n) : necklace (shift a d) = necklace d :=
  (Quotient.sound (s := rotations n) (a := d) (b := shift a d) ⟨a, rfl⟩).symm

theorem X_shift_shift {n : ℕ} (a : I n) (d : Exp n) : shift a (shift (-a) d) = d := by
  ext i; change d (- -a + (-a + i)) = d i; simp

theorem X_coeff_rename {n : ℕ} (a : I n) (p : Poly n) (d : Exp n) :
    (MvPolynomial.rename (Equiv.addLeft a) p).coeff d = p.coeff (shift (-a) d) := by
  conv_lhs => rw [← X_shift_shift a d]
  unfold shift
  rw [Finsupp.equivMapDomain_eq_mapDomain]
  exact MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _) _ _

theorem X_out {n : ℕ} (d : Exp n) : ∃ a : I n, shift a (necklace d).out = d :=
  Quotient.exact (Quotient.out_eq (necklace d))

theorem X_unique {n : ℕ} (p : Poly n) (b c : Necklace n →₀ K)
    (hb : coordinates p b) (hc : coordinates p c) : b = c := by
  ext N
  induction N using Quotient.inductionOn with
  | h d => exact (hb d).symm.trans (hc d)

theorem OMA.solution : type_of% @OMA.S_mo_18860.main := by
  intro n
  refine ⟨fun p => ⟨fun hp => ?_, fun ⟨c, hc, _⟩ => ?_⟩, fun c => ?_, ?_⟩
  · have hinv : ∀ a d, p.coeff (shift a d) = p.coeff d := by
      intro a d
      have h := congrArg (MvPolynomial.coeff d) (hp (-a))
      rw [X_coeff_rename, neg_neg] at h
      exact h
    let f : Necklace n → K := fun N => p.coeff N.out
    have hf : (Function.support f).Finite := by
      refine ((p.support.finite_toSet).image necklace).subset ?_
      intro N hN
      refine ⟨N.out, MvPolynomial.mem_support_iff.2 hN, Quotient.out_eq N⟩
    have hco : coordinates p (Finsupp.ofSupportFinite f hf) := by
      intro d
      obtain ⟨a, ha⟩ := X_out d
      rw [Finsupp.ofSupportFinite_coe]
      change p.coeff d = p.coeff (necklace d).out
      conv_lhs => rw [← ha]
      rw [hinv]
    exact ⟨Finsupp.ofSupportFinite f hf, hco, fun c' hc' => X_unique p _ _ hc' hco⟩
  · intro a
    ext d
    rw [X_coeff_rename, hc, hc, X_necklace_shift]
  · let f : Exp n → K := fun d => c (necklace d)
    have hf : (Function.support f).Finite := by
      refine (c.support.finite_toSet.biUnion fun N _ => Set.finite_range
        (fun a : I n => shift a N.out)).subset ?_
      intro d hd
      exact Set.mem_iUnion₂.2 ⟨necklace d, Finsupp.mem_support_iff.2 hd, X_out d⟩
    have hco : coordinates (AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite f hf) : Poly n) c := by
      intro d
      change Finsupp.ofSupportFinite f hf d = _
      rw [Finsupp.ofSupportFinite_coe]
    refine ⟨_, hco, fun q hq => ?_⟩
    ext d
    exact (hq d).trans (hco d).symm
  · intro p q b c hb hc d
    rw [MvPolynomial.coeff_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [hb, hc]
