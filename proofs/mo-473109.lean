import OMAStatements.S_mo_473109

open MvPolynomial OMA.S_mo_473109

namespace Mo473109

/-! ## Evaluation after substitution -/

theorem eval_aeval_sub {k : Type} [Field k] {σ τ : Type} (x : τ → k)
    (g : σ → MvPolynomial τ k) (φ : MvPolynomial σ k) :
    eval x (aeval g φ) = eval (fun i => eval x (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]

/-! ## The norm form of a finite extension -/

/-- The matrix `∑ l, X l • M(b l)` of multiplication by the generic element `∑ l, X l • b l`. -/
noncomputable def normMat {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ}
    (b : Module.Basis (Fin d) k L) : Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) k) :=
  fun i j => ∑ l, C (Algebra.leftMulMatrix b (b l) i j) * X l

theorem normMat_hom {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ}
    (b : Module.Basis (Fin d) k L) (i j : Fin d) : (normMat b i j).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)

theorem normDet_hom {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ}
    (b : Module.Basis (Fin d) k L) : (normMat b).det.IsHomogeneous d := by
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  have hp : (∏ i, normMat b (σ i) i).IsHomogeneous d := by
    have h := IsHomogeneous.prod Finset.univ (fun i => normMat b (σ i) i) (fun _ => 1)
      (fun i _ => normMat_hom b _ _)
    simpa using h
  have hc : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin d) k) =
      C ((Equiv.Perm.sign σ : ℤ) : k) :=
    (map_intCast (C : k →+* MvPolynomial (Fin d) k) _).symm
  rw [hc]
  exact hp.C_mul _

theorem normDet_eval {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ}
    (b : Module.Basis (Fin d) k L) (x : Fin d → k) :
    eval x (normMat b).det = Algebra.norm k (∑ l, x l • b l) := by
  rw [Algebra.norm_eq_matrix_det b, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, normMat, map_sum, map_mul, eval_C,
    eval_X, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)

theorem normDet_aniso {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ}
    (b : Module.Basis (Fin d) k L) (x : Fin d → k) (hx : x ≠ 0) :
    eval x (normMat b).det ≠ 0 := by
  rw [normDet_eval, Algebra.norm_ne_zero_iff_of_basis b]
  intro hsum
  apply hx
  funext l
  exact Fintype.linearIndependent_iff.mp b.linearIndependent x hsum l

/-! ## Iterated substitution: anisotropic forms in `d ^ r` variables -/

noncomputable def iter {k : Type} [Field k] {d : ℕ} (φ : MvPolynomial (Fin d) k) :
    (r : ℕ) → MvPolynomial (Fin r → Fin d) k
  | 0 => X (fun i => Fin.elim0 i)
  | r + 1 => aeval (fun j : Fin d =>
      rename (fun w : Fin r → Fin d => (Fin.cons j w : Fin (r + 1) → Fin d)) (iter φ r)) φ

theorem iter_zero {k : Type} [Field k] {d : ℕ} (φ : MvPolynomial (Fin d) k) :
    iter φ 0 = X (fun i => Fin.elim0 i) := rfl

theorem iter_succ {k : Type} [Field k] {d : ℕ} (φ : MvPolynomial (Fin d) k) (r : ℕ) :
    iter φ (r + 1) = aeval (fun j : Fin d =>
      rename (fun w : Fin r → Fin d => (Fin.cons j w : Fin (r + 1) → Fin d)) (iter φ r)) φ :=
  rfl

theorem iter_hom {k : Type} [Field k] {d : ℕ} (φ : MvPolynomial (Fin d) k)
    (hφ : φ.IsHomogeneous d) : ∀ r, (iter φ r).IsHomogeneous (d ^ r)
  | 0 => by
      rw [pow_zero, iter_zero]
      exact isHomogeneous_X _ _
  | r + 1 => by
      rw [pow_succ, iter_succ]
      exact hφ.aeval _ (fun _ => (iter_hom φ hφ r).rename_isHomogeneous)

theorem iter_aniso {k : Type} [Field k] {d : ℕ} (φ : MvPolynomial (Fin d) k)
    (hφ : ∀ y : Fin d → k, y ≠ 0 → eval y φ ≠ 0) :
    ∀ r (x : (Fin r → Fin d) → k), x ≠ 0 → eval x (iter φ r) ≠ 0
  | 0, x, hx => by
      rw [iter_zero, eval_X]
      intro h0
      apply hx
      funext w
      have hw : w = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
      rw [hw]
      exact h0
  | r + 1, x, hx => by
      rw [iter_succ, eval_aeval_sub]
      apply hφ
      obtain ⟨w, hw⟩ := Function.ne_iff.mp hx
      intro hzero
      have h1 := congrFun hzero (w 0)
      simp only [eval_rename, Pi.zero_apply] at h1
      refine iter_aniso φ hφ r _ ?_ h1
      intro hc
      apply hw
      have h2 := congrFun hc (Fin.tail w)
      simp only [Function.comp_apply, Fin.cons_self_tail, Pi.zero_apply] at h2
      exact h2

/-! ## Restriction to `n + 1` variables -/

def emb {D : ℕ} (hD : 2 ≤ D) (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) → Fin D :=
  fun j => if j = i then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem emb_inj {D : ℕ} (hD : 2 ≤ D) (n : ℕ) : Function.Injective (emb hD n) := by
  intro i i' h
  by_contra hne
  have h1 := congrFun h i
  simp [emb, hne] at h1

noncomputable def sel {k : Type} [Field k] {D : ℕ} (hD : 2 ≤ D) (n : ℕ)
    (w : Fin (n + 1) → Fin D) : MvPolynomial (Fin (n + 1)) k :=
  ∑ i, if emb hD n i = w then X i else 0

theorem from_aniso {k : Type} [Field k] {D : ℕ} (hD : 2 ≤ D) (φ : MvPolynomial (Fin D) k)
    (hφh : φ.IsHomogeneous D) (hφa : ∀ y : Fin D → k, y ≠ 0 → eval y φ ≠ 0) (n : ℕ) :
    ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) k), 0 < d ∧ F.IsHomogeneous d ∧
      (∀ x : Fin (n + 1) → k, x ≠ 0 → eval x F ≠ 0) := by
  refine ⟨1 * D ^ (n + 1), aeval (sel (k := k) hD n) (iter φ (n + 1)), ?_, ?_, ?_⟩
  · have : 0 < D ^ (n + 1) := pow_pos (by omega) _
    omega
  · apply (iter_hom φ hφh (n + 1)).aeval
    intro w
    apply IsHomogeneous.sum
    intro i _
    split_ifs
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
  · intro x hx
    rw [eval_aeval_sub]
    apply iter_aniso φ hφa
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    intro hz
    apply hi
    have h1 := congrFun hz (emb hD n i)
    simp only [sel, map_sum, apply_ite, eval_X, map_zero, Pi.zero_apply] at h1
    rw [Finset.sum_eq_single i] at h1
    · simpa using h1
    · intro b _ hb
      simp [(emb_inj hD n).ne hb]
    · intro h
      exact absurd (Finset.mem_univ i) h

/-! ## No line -/

theorem noLine_of_aniso {k : Type} [Field k] {n : ℕ} (F : MvPolynomial (Fin (n + 1)) k)
    (hF : ∀ x : Fin (n + 1) → k, x ≠ 0 → eval x F ≠ 0) : ContainsNoLine F := by
  intro u v huv hzero
  have hu : u ≠ 0 := by
    have h0 := huv.ne_zero 0
    simpa using h0
  have h1 := congrArg (eval ![(1 : k), 0]) hzero
  rw [restrictToLine, eval_aeval_sub] at h1
  simp at h1
  exact hF u hu h1

theorem ne_zero_of_aniso {k : Type} [Field k] {n : ℕ} (F : MvPolynomial (Fin (n + 1)) k)
    (hF : ∀ x : Fin (n + 1) → k, x ≠ 0 → eval x F ≠ 0) : F ≠ 0 := by
  intro h0
  have h1 := hF (fun _ => 1) (by
    intro h
    have := congrFun h 0
    simp at this)
  rw [h0, map_zero] at h1
  exact h1 rfl

/-! ## Non algebraically closed fields -/

theorem general (k : Type) [Field k] (hk : ¬ IsAlgClosed k) (n : ℕ) :
    ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) k),
      0 < d ∧ F.IsHomogeneous d ∧ F ≠ 0 ∧
      (∀ x : Fin (n + 1) → k, x ≠ 0 → eval x F ≠ 0) ∧ ContainsNoLine F := by
  have hex : ∃ p : Polynomial k, p.Monic ∧ Irreducible p ∧ ∀ x, p.eval x ≠ 0 := by
    by_contra hcon
    apply hk
    apply IsAlgClosed.of_exists_root
    intro p hm hirr
    by_contra hno
    push Not at hno
    exact hcon ⟨p, hm, hirr, hno⟩
  obtain ⟨p, _, hirr, hroot⟩ := hex
  have hd2 : 2 ≤ p.natDegree := by
    have hpos := hirr.natDegree_pos
    by_contra hlt
    have h1 : p.natDegree = 1 := by omega
    obtain ⟨x, hx⟩ := Polynomial.exists_root_of_degree_eq_one
      (by rw [Polynomial.degree_eq_natDegree hirr.ne_zero, h1]; rfl)
    exact hroot x hx.eq_zero
  have : Fact (Irreducible p) := ⟨hirr⟩
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have hdim : 2 ≤ pb.dim := by
    rw [AdjoinRoot.powerBasis_dim]
    exact hd2
  obtain ⟨d, F, hd, hFh, hFa⟩ := from_aniso hdim (normMat pb.basis).det (normDet_hom pb.basis)
    (normDet_aniso pb.basis) n
  exact ⟨d, F, hd, hFh, ne_zero_of_aniso F hFa, hFa, noLine_of_aniso F hFa⟩

end Mo473109

theorem OMA.solution : type_of% @OMA.S_mo_473109.main := by
  refine ⟨fun k _ hk n => Mo473109.general k hk n, ?_⟩
  intro p _ n
  have hk : ¬ IsAlgClosed (ZMod p) := by
    intro h
    have := h
    exact not_finite (ZMod p)
  obtain ⟨d, F, h1, h2, h3, _, h5⟩ := Mo473109.general (ZMod p) hk n
  exact ⟨d, F, h1, h2, h3, h5⟩
