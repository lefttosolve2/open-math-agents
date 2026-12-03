import OMAStatements.S_arxiv_2611_14105

namespace OMA.S_arxiv_2611_14105

open Polynomial

private lemma modByMonicHom_root_pow {B : Type} [CommRing B] (p : B[X]) (hp : p.Monic) (k : ℕ) :
    AdjoinRoot.modByMonicHom hp ((AdjoinRoot.root p) ^ k) = (X ^ k : B[X]) %ₘ p := by
  have hpow : (AdjoinRoot.root p) ^ k = AdjoinRoot.mk p (X ^ k) := by
    rw [map_pow, AdjoinRoot.mk_X]
  rw [hpow]
  exact AdjoinRoot.modByMonicHom_mk hp (X ^ k)

private lemma trace_root_pow_lt {B : Type} [CommRing B] [Nontrivial B] (p : B[X]) (hp : p.Monic)
    (r : ℕ) (hdeg : p.natDegree = r + 1) {k : ℕ} (hk : k < r) :
    trace p hp r ((AdjoinRoot.root p) ^ k) = 0 := by
  unfold trace
  simp only [LinearMap.comp_apply, lcoeff_apply, modByMonicHom_root_pow]
  have hlt : (X ^ k : B[X]).degree < p.degree := by
    rw [degree_X_pow, degree_eq_natDegree hp.ne_zero, hdeg]
    exact_mod_cast (show k < r + 1 by omega)
  rw [(modByMonic_eq_self_iff hp).mpr hlt, coeff_X_pow, if_neg (by omega)]

private lemma trace_root_pow_eq {B : Type} [CommRing B] [Nontrivial B] (p : B[X]) (hp : p.Monic)
    (r : ℕ) (hdeg : p.natDegree = r + 1) :
    trace p hp r ((AdjoinRoot.root p) ^ r) = 1 := by
  unfold trace
  simp only [LinearMap.comp_apply, lcoeff_apply, modByMonicHom_root_pow]
  have hlt : (X ^ r : B[X]).degree < p.degree := by
    rw [degree_X_pow, degree_eq_natDegree hp.ne_zero, hdeg]
    exact_mod_cast (show r < r + 1 by omega)
  rw [(modByMonic_eq_self_iff hp).mpr hlt, coeff_X_pow, if_pos rfl]

private noncomputable def dualCoeff {B : Type} [CommRing B] (p : B[X]) (hp : p.Monic) (r : ℕ)
    (φ : Module.Dual B (AdjoinRoot p)) : ℕ → B
  | d =>
    φ ((AdjoinRoot.root p) ^ d) -
      ∑ j ∈ (Finset.range d).attach,
        have _ : j.1 < d := Finset.mem_range.mp j.2
        dualCoeff p hp r φ j.1 * trace p hp r ((AdjoinRoot.root p) ^ (r - j.1 + d))
termination_by d => d

private lemma dualCoeff_add_sum {B : Type} [CommRing B] (p : B[X]) (hp : p.Monic) (r : ℕ)
    (φ : Module.Dual B (AdjoinRoot p)) (d : ℕ) :
    dualCoeff p hp r φ d +
      ∑ j ∈ Finset.range d,
        dualCoeff p hp r φ j * trace p hp r ((AdjoinRoot.root p) ^ (r - j + d)) =
      φ ((AdjoinRoot.root p) ^ d) := by
  conv_lhs => rw [dualCoeff]
  have hsum :
      (∑ j ∈ (Finset.range d).attach,
        dualCoeff p hp r φ j.1 * trace p hp r ((AdjoinRoot.root p) ^ (r - j.1 + d))) =
      ∑ j ∈ Finset.range d,
        dualCoeff p hp r φ j * trace p hp r ((AdjoinRoot.root p) ^ (r - j + d)) :=
    Finset.sum_attach (Finset.range d)
      (fun j => dualCoeff p hp r φ j * trace p hp r ((AdjoinRoot.root p) ^ (r - j + d)))
  rw [hsum, sub_add_cancel]

private lemma pairing_bijective_nontrivial {B : Type} [CommRing B] [Nontrivial B]
    (p : B[X]) (hp : p.Monic) (r : ℕ) (hdeg : p.natDegree = r + 1) :
    Function.Bijective (pairing p hp r) := by
  let pb := AdjoinRoot.powerBasis' hp
  let bas : Module.Basis (Fin (r + 1)) B (AdjoinRoot p) :=
    pb.basis.reindex (finCongr hdeg)
  have hbas : ∀ i : Fin (r + 1), bas i = (AdjoinRoot.root p) ^ i.val := by
    intro i
    simp [bas, pb, finCongr]
  have hpair_apply : ∀ s t : AdjoinRoot p, pairing p hp r s t = trace p hp r (s * t) :=
    fun _ _ => rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro s hs
    have hcoeff_zero : ∀ d : ℕ, d ≤ r → bas.repr s ⟨r - d, by omega⟩ = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro hd
        have heval : pairing p hp r s ((AdjoinRoot.root p) ^ d) = 0 := by
          rw [hs]; rfl
        rw [hpair_apply] at heval
        have hs_eq : s = ∑ i : Fin (r + 1), bas.repr s i • (AdjoinRoot.root p) ^ i.val := by
          conv_lhs => rw [← bas.sum_repr s]
          exact Finset.sum_congr rfl fun i _ => by rw [hbas i]
        rw [hs_eq, Finset.sum_mul, map_sum] at heval
        have hterm : ∀ i : Fin (r + 1),
            trace p hp r ((bas.repr s i • (AdjoinRoot.root p) ^ i.val) * (AdjoinRoot.root p) ^ d) =
              bas.repr s i * trace p hp r ((AdjoinRoot.root p) ^ (i.val + d)) := by
          intro i
          rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul, ← pow_add]
        simp_rw [hterm] at heval
        let idx : Fin (r + 1) := ⟨r - d, by omega⟩
        rw [Finset.sum_eq_single idx] at heval
        · have hadd : idx.val + d = r := by dsimp [idx]; omega
          rw [hadd, trace_root_pow_eq p hp r hdeg, mul_one] at heval
          exact heval
        · intro i _ hi
          have hne : i.val ≠ r - d := fun h => hi (Fin.ext h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [trace_root_pow_lt p hp r hdeg (by omega), mul_zero]
          · let d' := r - i.val
            have hd'lt : d' < d := by dsimp [d']; omega
            have hd'le : d' ≤ r := by dsimp [d']; omega
            have hi_eq : i = ⟨r - d', by omega⟩ := Fin.ext (by dsimp [d']; omega)
            rw [hi_eq, ih d' hd'lt hd'le, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ idx) hmem
    apply bas.repr.injective
    ext i
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    have hi : i = ⟨r - (r - i.val), by omega⟩ := Fin.ext (by simp; omega)
    rw [hi]
    exact hcoeff_zero (r - i.val) (by omega)
  · intro φ
    let s : AdjoinRoot p :=
      ∑ i : Fin (r + 1), dualCoeff p hp r φ (r - i.val) • (AdjoinRoot.root p) ^ i.val
    refine ⟨s, ?_⟩
    apply bas.ext
    intro d
    rw [hbas d, hpair_apply]
    dsimp [s]
    rw [Finset.sum_mul, map_sum]
    have hterm : ∀ i : Fin (r + 1),
        trace p hp r ((dualCoeff p hp r φ (r - i.val) • (AdjoinRoot.root p) ^ i.val) *
            (AdjoinRoot.root p) ^ d.val) =
          dualCoeff p hp r φ (r - i.val) * trace p hp r ((AdjoinRoot.root p) ^ (i.val + d.val)) := by
      intro i
      rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul, ← pow_add]
    simp_rw [hterm]
    let idx : Fin (r + 1) := ⟨r - d.val, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
    have hdiag :
        dualCoeff p hp r φ (r - idx.val) * trace p hp r ((AdjoinRoot.root p) ^ (idx.val + d.val)) =
          dualCoeff p hp r φ d.val := by
      have h1 : r - idx.val = d.val := by dsimp [idx]; omega
      have h2 : idx.val + d.val = r := by dsimp [idx]; omega
      rw [h1, h2, trace_root_pow_eq p hp r hdeg, mul_one]
    rw [hdiag]
    let hiSet : Finset (Fin (r + 1)) := Finset.univ.filter fun i => r - d.val < i.val
    have hsub : hiSet ⊆ Finset.univ.erase idx := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ i⟩
      intro heq
      have : i.val = r - d.val := congrArg Fin.val heq
      omega
    have hdrop :
        (∑ i ∈ Finset.univ.erase idx,
          dualCoeff p hp r φ (r - i.val) * trace p hp r ((AdjoinRoot.root p) ^ (i.val + d.val))) =
        ∑ i ∈ hiSet,
          dualCoeff p hp r φ (r - i.val) * trace p hp r ((AdjoinRoot.root p) ^ (i.val + d.val)) := by
      symm
      apply Finset.sum_subset hsub
      intro i hi hni
      rw [Finset.mem_erase] at hi
      rw [Finset.mem_filter] at hni
      have hne : i.val ≠ r - d.val := fun h => hi.1 (Fin.ext h)
      have hlt : i.val < r - d.val := by
        by_contra hge
        exact hni ⟨Finset.mem_univ i, by omega⟩
      rw [trace_root_pow_lt p hp r hdeg (by omega), mul_zero]
    rw [hdrop]
    have hbij :
        (∑ i ∈ hiSet,
          dualCoeff p hp r φ (r - i.val) * trace p hp r ((AdjoinRoot.root p) ^ (i.val + d.val))) =
        ∑ j ∈ Finset.range d.val,
          dualCoeff p hp r φ j * trace p hp r ((AdjoinRoot.root p) ^ (r - j + d.val)) := by
      refine Finset.sum_nbij'
        (fun i => r - i.val)
        (fun j => ⟨r - j, by omega⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_range]
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp
        omega
      · intro i hi
        rw [Finset.mem_filter] at hi
        apply Fin.ext
        dsimp
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        dsimp
        omega
      · intro i hi
        rw [Finset.mem_filter] at hi
        have h1 : r - (r - i.val) = i.val := by omega
        rw [h1]
    rw [hbij]
    exact dualCoeff_add_sum p hp r φ d.val

end OMA.S_arxiv_2611_14105

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14105.main := by
  intro B _ p hp r hdeg
  let pb := AdjoinRoot.powerBasis' hp
  refine ⟨Module.Free.of_basis pb.basis, Module.Finite.of_basis pb.basis, ?_⟩
  rcases subsingleton_or_nontrivial B with hsub | hnt
  · haveI : Subsingleton (AdjoinRoot p) := Module.subsingleton B (AdjoinRoot p)
    haveI : Subsingleton (Module.Dual B (AdjoinRoot p)) := inferInstance
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  · exact OMA.S_arxiv_2611_14105.pairing_bijective_nontrivial p hp r hdeg
