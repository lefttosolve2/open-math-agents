import OMAStatements.S_mo_226289
namespace OMA.X_mo_226289
open OMA.S_mo_226289 Finset

theorem key1 {n : ℕ} (x : Fin (n + 1) → ℂ) (k : Fin (n + 1)) (j : Fin n) :
    (complementCoeffs x j).eval (x k) = ((univ.erase k).val.map x).esymm (j.val + 1) := by
  unfold complementCoeffs
  simp only
  rw [← Polynomial.coe_evalRingHom, ← Polynomial.coeff_map, Polynomial.map_divByMonic _
    (Polynomial.monic_X_add_C _)]
  simp only [Polynomial.map_prod, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  rw [← Finset.mul_prod_erase univ (fun i => Polynomial.X + Polynomial.C (x i)) (mem_univ k),
    Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_add_C _),
    Finset.prod_eq_multiset_prod]
  have hcard : Multiset.card (univ.erase k).val = n := by
    rw [← Finset.card_def, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rfl
  rw [Multiset.prod_X_add_C_coeff' _ _ (by rw [hcard]; omega), hcard]
  congr 1
  have := j.2
  omega

theorem multiset_eq {n : ℕ} (x : Fin (n + 1) → ℂ) (σ : Equiv.Perm (Fin (n + 1))) :
    univ.val.map (fun i : Fin n => x (σ i.succ)) = (univ.erase (σ 0)).val.map x := by
  have h1 : univ.val.map (fun i : Fin (n + 1) => x (σ i)) = univ.val.map x := by
    rw [show (fun i => x (σ i)) = x ∘ σ from rfl, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  have h2 : univ.val.map (fun i : Fin (n + 1) => x (σ i)) =
      x (σ 0) ::ₘ univ.val.map (fun i : Fin n => x (σ i.succ)) := by
    rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
    rfl
  have h3 : univ.val.map x = x (σ 0) ::ₘ (univ.erase (σ 0)).val.map x := by
    rw [Finset.erase_val, ← Multiset.map_cons, Multiset.cons_erase (mem_univ _)]
  exact (Multiset.cons_inj_right _).mp (h2.symm.trans (h1.trans h3))

theorem eval_aeval {n : ℕ} (a : ℂ) (g : Fin n → Polynomial ℂ)
    (q : MvPolynomial (Fin n) (Polynomial ℂ)) :
    (MvPolynomial.aeval g q).eval a =
      MvPolynomial.eval₂ (Polynomial.evalRingHom a) (fun j => (g j).eval a) q := by
  rw [← Polynomial.coe_evalRingHom, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  rfl

theorem eval_eval {n : ℕ} (a : ℂ) (g : Fin n → Polynomial ℂ)
    (q : MvPolynomial (Fin n) (Polynomial ℂ)) :
    (MvPolynomial.eval g q).eval a =
      MvPolynomial.eval₂ (Polynomial.evalRingHom a) (fun j => (g j).eval a) q := by
  rw [show MvPolynomial.eval g q = MvPolynomial.eval₂ (RingHom.id _) g q from rfl,
    ← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  rfl

theorem esymm_C {n : ℕ} (a : ℂ) (f : Fin n → ℂ) (k : ℕ) :
    ((univ.val.map (fun i => Polynomial.C (f i))).esymm k).eval a = (univ.val.map f).esymm k := by
  rw [Finset.esymm_map_val, Finset.esymm_map_val, Polynomial.eval_finsetSum]
  apply sum_congr rfl
  intro t _
  rw [Polynomial.eval_prod]
  simp

end OMA.X_mo_226289

open OMA.X_mo_226289 in
theorem OMA.solution : type_of% @OMA.S_mo_226289.main := by
  intro n p hp
  classical
  obtain ⟨q, hq⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) (R := Polynomial ℂ) (n := n)
    (by simp) ⟨p, hp⟩
  have hpq : p = MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) (Polynomial ℂ) (i + 1)) q := by
    rw [← MvPolynomial.esymmAlgHom_apply, hq]
  refine ⟨q, fun x => ?_⟩
  have key2 : ∀ σ : Equiv.Perm (Fin (n + 1)),
      Polynomial.eval (x (σ 0)) (MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ))) p) =
      Polynomial.eval (x (σ 0)) (MvPolynomial.eval (OMA.S_mo_226289.complementCoeffs x) q) := by
    intro σ
    rw [hpq, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [MvPolynomial.aeval_esymm_eq_multiset_esymm]
    rw [eval_aeval, eval_eval]
    congr 1
    funext j
    rw [esymm_C, key1, multiset_eq]
  constructor
  · intro h
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact Polynomial.pairwise_coprime_X_sub_C (s := id) Function.injective_id hab
    · intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      have := h (Equiv.swap 0 k)
      rw [key2, Equiv.swap_apply_left] at this
      exact this
  · intro h σ
    rw [key2]
    have hd := dvd_trans (Finset.dvd_prod_of_mem (fun z => Polynomial.X - Polynomial.C z)
      (Finset.mem_image_of_mem x (Finset.mem_univ (σ 0)))) h
    exact Polynomial.dvd_iff_isRoot.mp hd
