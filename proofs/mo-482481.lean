import OMAStatements.S_mo_482481
import Mathlib

open Polynomial Module FiniteDimensional

namespace OMAH482481

def eqv (R : Type) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R ≃ₗ[R] (Fin n × Fin n → R) where
  toFun X p := X p.1 p.2
  invFun g i j := g (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem eqv_apply (R : Type) [CommRing R] (n : ℕ) (U : Matrix (Fin n) (Fin n) R) :
    eqv R n U = fun p => U p.1 p.2 := rfl

theorem eqv_symm_apply (R : Type) [CommRing R] (n : ℕ) (g : Fin n × Fin n → R) :
    (eqv R n).symm g = fun i j => g (i, j) := rfl

theorem ent (R : Type) [CommRing R] [Nontrivial R] (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (p q : Fin n × Fin n) :
    LinearMap.toMatrix (Basis.ofEquivFun (eqv R n)) (Basis.ofEquivFun (eqv R n))
      (LinearMap.mulLeft R A - LinearMap.mulRight R A) p q
      = A p.1 q.1 * (if q.2 = p.2 then 1 else 0) - (if p.1 = q.1 then 1 else 0) * A q.2 p.2 := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  have hlp : ∀ Y : Matrix (Fin n) (Fin n) R, eqv R n
      ((LinearMap.mulLeft R A - LinearMap.mulRight R A) Y) (p1, p2)
      = ∑ k, A p1 k * Y k p2 - ∑ k, Y p1 k * A k p2 := by
    intro Y
    simp [eqv_apply, Matrix.mul_apply]
  rw [LinearMap.toMatrix_apply, Basis.ofEquivFun_repr_apply, hlp, Basis.coe_ofEquivFun]
  simp only [eqv_symm_apply]
  by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2
  · subst h1; subst h2; simp [Pi.single_apply, Function.update_apply]
  · subst h1; simp [h2, Ne.symm h2, Pi.single_apply, Function.update_apply]
  · subst h2; simp [h1, Ne.symm h1, Pi.single_apply, Function.update_apply]
  · simp [h1, h2, Ne.symm h1, Ne.symm h2, Pi.single_apply, Function.update_apply]

theorem det_tri {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Nontrivial R] (M : Matrix ι ι R)
    (κ : ι → ℤ) (h : ∀ r c, r ≠ c → M r c ≠ 0 → κ c < κ r) : M.det = ∏ i, M i i := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp
  · intro σ _ hσ
    have hex : ∃ i, M (σ i) i = 0 := by
      by_contra hne
      push_neg at hne
      have hle : ∀ i, κ i ≤ κ (σ i) := fun i => by
        by_cases hi : σ i = i
        · rw [hi]
        · exact (h _ _ hi (hne i)).le
      obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
        by_contra hc
        push_neg at hc
        exact hσ (Equiv.ext fun x => by simpa using hc x)
      have hlt : ∑ i, κ i < ∑ i, κ (σ i) :=
        Finset.sum_lt_sum (fun i _ => hle i) ⟨i, Finset.mem_univ _, h _ _ hi (hne i)⟩
      rw [Equiv.sum_comp σ κ] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨i, hi⟩ := hex
    rw [Finset.prod_eq_zero (f := fun j => M (σ j) j) (Finset.mem_univ i) hi, smul_zero]
  · intro h1
    exact absurd (Finset.mem_univ _) h1

theorem charpoly_tri {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Nontrivial R] (M : Matrix ι ι R)
    (κ : ι → ℤ) (h : ∀ r c, r ≠ c → M r c ≠ 0 → κ c < κ r) :
    M.charpoly = ∏ i, (X - C (M i i)) := by
  unfold Matrix.charpoly
  rw [det_tri _ κ]
  · simp [Matrix.charmatrix_apply_eq]
  · intro r c hrc hne
    apply h r c hrc
    intro h0
    apply hne
    rw [Matrix.charmatrix_apply_ne _ _ _ hrc, h0]
    simp

theorem mul_ap {K V : Type} [Field K] [AddCommGroup V] [Module K V] (P Q : Module.End K V) (x : V) :
    (P * Q) x = P (Q x) := rfl

theorem alg_ap {K V : Type} [Field K] [AddCommGroup V] [Module K V] (c : K) (x : V) :
    algebraMap K (Module.End K V) c x = c • x := by simp

theorem tri {K : Type} [Field K] : ∀ (m : ℕ) (V : Type) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : V →ₗ[K] V), finrank K V = m →
    (∃ s : List K, (s.map fun c => f - algebraMap K (Module.End K V) c).prod = 0) →
    ∃ b : Basis (Fin m) K V, ∀ j k : Fin m, j < k → b.repr (f (b k)) j = 0 := by
  intro m
  induction m with
  | zero =>
    intro V _ _ _ f hV _
    exact ⟨finBasisOfFinrankEq K V hV, fun j => j.elim0⟩
  | succ m ih =>
    intro V _ _ _ f hV ⟨s, hs⟩
    haveI : Nontrivial V := nontrivial_of_finrank_eq_succ hV
    have hsurj : ∀ t : List K, (∀ c ∈ t, Function.Surjective
        (f - algebraMap K (Module.End K V) c)) →
        Function.Surjective ((t.map fun c => f - algebraMap K (Module.End K V) c).prod) := by
      intro t
      induction t with
      | nil => intro _ x; exact ⟨x, by simp⟩
      | cons a t iht =>
        intro ht
        rw [List.map_cons, List.prod_cons]
        intro y
        obtain ⟨z, hz⟩ := ht a (by simp) y
        obtain ⟨w, hw⟩ := iht (fun c hc => ht c (by simp [hc])) z
        exact ⟨w, by rw [mul_ap, hw, hz]⟩
    obtain ⟨c, -, hc⟩ : ∃ c ∈ s, ¬ Function.Surjective (f - algebraMap K (Module.End K V) c) := by
      by_contra hcon
      push_neg at hcon
      have := hsurj s hcon
      rw [hs] at this
      obtain ⟨x, hx⟩ := exists_ne (0 : V)
      obtain ⟨y, hy⟩ := this x
      exact hx (by simpa using hy.symm)
    have hlt : LinearMap.range (f - algebraMap K (Module.End K V) c) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro h
      exact hc (LinearMap.range_eq_top.mp h)
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    have hφf : ∀ x, φ (f x) = c * φ x := by
      intro x
      have : (f - algebraMap K (Module.End K V) c) x ∈ LinearMap.ker φ :=
        hφ (LinearMap.mem_range_self _ x)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, alg_ap, map_sub, map_smul,
        smul_eq_mul, sub_eq_zero] at this
      exact this
    obtain ⟨y, hy⟩ : ∃ y, φ y ≠ 0 := by
      by_contra h
      push_neg at h
      exact hφ0 (LinearMap.ext h)
    set y0 := (φ y)⁻¹ • y with hy0
    have hy01 : φ y0 = 1 := by rw [hy0, map_smul, smul_eq_mul, inv_mul_cancel₀ hy]
    set N := LinearMap.ker φ with hNdef
    have hN : ∀ x ∈ N, f x ∈ N := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [hφf, hx, mul_zero]
    have hrange : LinearMap.range φ = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro t
      exact ⟨t • y0, by rw [map_smul, hy01, smul_eq_mul, mul_one]⟩
    have hNr : finrank K N = m := by
      have := LinearMap.finrank_range_add_finrank_ker φ
      rw [hrange, finrank_top, finrank_self, hV] at this
      show finrank K (LinearMap.ker φ) = m
      omega
    set g := f.restrict hN with hgdef
    have key : ∀ t : List K, ∀ x : N,
        (((t.map fun c => g - algebraMap K (Module.End K N) c).prod x : N) : V)
          = (t.map fun c => f - algebraMap K (Module.End K V) c).prod (x : V) := by
      intro t
      induction t with
      | nil => intro x; simp
      | cons a t iht =>
        intro x
        simp only [List.map_cons, List.prod_cons, mul_ap]
        rw [← iht x]
        simp [g, LinearMap.restrict_apply, alg_ap]
    have hg : (s.map fun c => g - algebraMap K (Module.End K N) c).prod = 0 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      rw [key, hs]
      simp
    obtain ⟨b', hb'⟩ := ih N g hNr ⟨s, hg⟩
    have hli : ∀ (c : K), ∀ x ∈ N, c • y0 + x = 0 → c = 0 := by
      intro c x hx h
      have := congrArg φ h
      rw [map_add, map_smul, hy01, LinearMap.mem_ker.mp hx, map_zero] at this
      simpa using this
    have hsp : ∀ z : V, ∃ c : K, z + c • y0 ∈ N := by
      intro z
      refine ⟨-φ z, ?_⟩
      rw [LinearMap.mem_ker, map_add, map_smul, hy01]
      simp
    set b := Basis.mkFinCons y0 b' hli hsp with hbdef
    have hbs : ∀ i : Fin m, b i.succ = (b' i : V) := by
      intro i
      simp [b, Basis.coe_mkFinCons]
    have hx : ∀ x : N, (x : V) = ∑ i : Fin m, b'.repr x i • b i.succ := by
      intro x
      simp only [hbs]
      conv_lhs => rw [← b'.sum_repr x]
      rw [Submodule.coe_sum]
      rfl
    have h0 : ∀ x : N, b.repr (x : V) 0 = 0 := by
      intro x
      rw [hx x]
      simp [Finsupp.single_apply, Fin.succ_ne_zero]
    have hS : ∀ (x : N) (j : Fin m), b.repr (x : V) j.succ = b'.repr x j := by
      intro x j
      rw [hx x]
      simp [Finsupp.single_apply]
    refine ⟨b, ?_⟩
    intro j k hjk
    cases k using Fin.cases with
    | zero => exact absurd hjk (Fin.not_lt_zero _)
    | succ k' =>
      rw [hbs]
      have hfg : f (b' k') = ((g (b' k') : N) : V) := rfl
      rw [hfg]
      cases j using Fin.cases with
      | zero => exact h0 _
      | succ j' =>
        rw [hS]
        exact hb' j' k' (Fin.succ_lt_succ_iff.mp hjk)

theorem conj {K : Type} [Field K] {n : ℕ} (B : Matrix (Fin n) (Fin n) K)
    (E : Matrix (Fin n) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin n) K)
    (hE : ∀ U W, E (U * W) = E U * E W) :
    (LinearMap.mulLeft K B - LinearMap.mulRight K B).charpoly
      = (LinearMap.mulLeft K (E B) - LinearMap.mulRight K (E B)).charpoly := by
  set s := Basis.ofEquivFun (eqv K n)
  rw [← LinearMap.charpoly_toMatrix (LinearMap.mulLeft K B - LinearMap.mulRight K B) s,
    ← LinearMap.charpoly_toMatrix (LinearMap.mulLeft K (E B) - LinearMap.mulRight K (E B)) (s.map E)]
  congr 1
  ext p q
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Basis.map_apply, Basis.map_repr]
  simp only [LinearEquiv.trans_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, ← hE, ← map_sub, LinearEquiv.symm_apply_apply]

theorem adT {K : Type} [Field K] {n : ℕ} (T : Matrix (Fin n) (Fin n) K)
    (hT : ∀ j k, j < k → T j k = 0) :
    (LinearMap.mulLeft K T - LinearMap.mulRight K T).charpoly
      = ∏ p : Fin n × Fin n, (X - C (T p.1 p.1 - T p.2 p.2)) := by
  rw [← LinearMap.charpoly_toMatrix _ (Basis.ofEquivFun (eqv K n)),
    charpoly_tri _ (fun p => ((p.1 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ))]
  · simp only [ent]
    simp
  · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq hne
    rw [ent] at hne
    show ((q1 : ℕ) : ℤ) - ((q2 : ℕ) : ℤ) < ((p1 : ℕ) : ℤ) - ((p2 : ℕ) : ℤ)
    by_cases h2 : q2 = p2 <;> by_cases h1 : p1 = q1
    · subst h1; subst h2; exact absurd rfl hpq
    · subst h2
      simp [h1] at hne
      have h3 : ¬ p1 < q1 := fun h => hne (hT _ _ h)
      have h4 : (p1 : ℕ) ≠ q1 := fun h => h1 (Fin.ext h)
      rw [Fin.lt_iff_val_lt_val] at h3
      omega
    · subst h1
      simp [h2] at hne
      have h3 : ¬ q2 < p2 := fun h => hne (hT _ _ h)
      have h4 : (q2 : ℕ) ≠ p2 := fun h => h2 (Fin.ext h)
      rw [Fin.lt_iff_val_lt_val] at h3
      omega
    · simp [h1, h2] at hne

theorem hmap {F K : Type} [Field F] [Field K] [Algebra F K] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    (LinearMap.mulLeft F A - LinearMap.mulRight F A).charpoly.map (algebraMap F K)
      = (LinearMap.mulLeft K (A.map (algebraMap F K))
          - LinearMap.mulRight K (A.map (algebraMap F K))).charpoly := by
  rw [← LinearMap.charpoly_toMatrix (LinearMap.mulLeft F A - LinearMap.mulRight F A)
      (Basis.ofEquivFun (eqv F n)),
    ← LinearMap.charpoly_toMatrix (LinearMap.mulLeft K (A.map (algebraMap F K))
          - LinearMap.mulRight K (A.map (algebraMap F K))) (Basis.ofEquivFun (eqv K n)),
    ← Matrix.charpoly_map]
  congr 1
  ext p q
  simp only [Matrix.map_apply, ent]
  split_ifs <;> simp

theorem msplit {K : Type} [Field K] {n : ℕ} (g : Fin n → K) :
    ∏ i, (X - C (g i)) = ((Finset.univ.val.map g).map fun a => X - C a).prod := by
  rw [Multiset.map_map]
  rfl

theorem mdouble {K : Type} [Field K] {n : ℕ} (g : Fin n → K) :
    ∏ i, ∏ j, (X - C (g i - g j)) = ((Finset.univ.val.map g).map
      fun x => ((Finset.univ.val.map g).map fun y => X - C (x - y)).prod).prod := by
  simp only [Multiset.map_map]
  rfl

end OMAH482481

open OMAH482481 in
theorem OMA.solution : type_of% @OMA.S_mo_482481.main := by
  intro F K _ _ _ n A ev hA
  obtain ⟨B, hBdef⟩ : ∃ B, B = A.map (algebraMap F K) := ⟨_, rfl⟩
  have hB : B.charpoly = ∏ i, (X - C (ev i)) := by rw [hBdef, Matrix.charpoly_map]; exact hA
  obtain ⟨f, hfdef⟩ : ∃ f, f = Matrix.toLin' B := ⟨_, rfl⟩
  have hf : f.charpoly = B.charpoly := by
    rw [← LinearMap.charpoly_toMatrix f (Pi.basisFun K (Fin n)), LinearMap.toMatrix_eq_toMatrix',
      hfdef, LinearMap.toMatrix'_toLin']
  have hs : ∃ s : List K,
      (s.map fun c => f - algebraMap K (Module.End K (Fin n → K)) c).prod = 0 := by
    have h := LinearMap.aeval_self_charpoly f
    have e : ∏ i, (X - C (ev i)) = ((List.ofFn ev).map fun a => X - C a).prod := by
      rw [List.map_ofFn, List.prod_ofFn]; rfl
    have e2 : (⇑(Polynomial.aeval f) ∘ fun a => X - C a)
        = fun c => f - algebraMap K (Module.End K (Fin n → K)) c := by
      funext c; simp
    rw [hf, hB, e, map_list_prod, List.map_map, e2] at h
    exact ⟨List.ofFn ev, h⟩
  obtain ⟨b, hb⟩ := tri n (Fin n → K) f (by simp) hs
  let E : Matrix (Fin n) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin n) K :=
    Matrix.toLin'.trans (LinearMap.toMatrix b b)
  have hE : ∀ U W, E (U * W) = E U * E W := by
    intro U W
    simp only [E, LinearEquiv.trans_apply, Matrix.toLin'_mul, LinearMap.toMatrix_comp b b b]
  have hEB : E B = LinearMap.toMatrix b b f := by rw [hfdef]; rfl
  have hTl : ∀ j k, j < k → E B j k = 0 := by
    intro j k h
    rw [hEB, LinearMap.toMatrix_apply]
    exact hb j k h
  have hTc : (E B).charpoly = ∏ i, (X - C (E B i i)) := by
    apply charpoly_tri _ (fun i : Fin n => ((i : ℕ) : ℤ))
    intro r c hrc hne
    by_contra hlt
    have hlt' : ¬ ((c : ℕ) : ℤ) < ((r : ℕ) : ℤ) := hlt
    apply hne
    apply hTl
    have h4 : (r : ℕ) ≠ c := fun h => hrc (Fin.ext h)
    rw [Fin.lt_iff_val_lt_val]
    omega
  have hEc : (E B).charpoly = ∏ i, (X - C (ev i)) := by
    rw [hEB, LinearMap.charpoly_toMatrix, hf, hB]
  have hS : Finset.univ.val.map (fun i => E B i i) = Finset.univ.val.map ev := by
    have h := hTc.symm.trans hEc
    have m1 : ∏ i, (X - C (E B i i)) = _ := msplit (fun i => E B i i)
    rw [m1, msplit ev] at h
    have := congrArg Polynomial.roots h
    rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this
  rw [hmap, ← hBdef, conj B E hE, adT (E B) hTl, Fintype.prod_prod_type]
  have h1 : ∏ i, ∏ j, (X - C (E B i i - E B j j)) = _ := mdouble (fun i => E B i i)
  rw [h1, hS, ← mdouble ev]
