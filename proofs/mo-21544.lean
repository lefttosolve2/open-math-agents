import OMAStatements.S_mo_21544
import Mathlib

/-!
mo-21544: every square matrix over every field is congruent to its transpose.

Route. Work with bilinear forms on arbitrary finite-dimensional
spaces and prove that every form has an anti-isometry (a linear automorphism `e` with
`b (e x) (e y) = b y x`) by strong induction on the dimension, peeling off one two-sided
orthogonal summand at a time.
* Degenerate forms: split off a nilpotent Jordan block `J_k(0)` (Gabriel splitting in the
  elementary form of Dokovic, Szechtman and Zhao 2003, Prop 3.1); its anti-isometry is the
  reversal of the basis.
* Nondegenerate forms: with the asymmetry `s` (`b y x = b x (s y)`), find a nonzero
  `s`-invariant subspace on which `b` is nondegenerate; it splits off on both sides. Pieces come
  from one primary component `ker p(s)^k` and are of three kinds: a cyclic piece with a nonzero
  top pairing (Krylov basis reversal), a cyclic piece pairing `ker p(s)^k` with
  `ker p*(s)^k` when `p` is not self-reciprocal, and the hard case (all top self-pairings vanish,
  `p` self-reciprocal, characteristic 2 included), a free rank-2 piece with the twisted bar map
  `f v + g w ↦ f(s⁻¹) v + u(s) g(s⁻¹) w`.
-/

namespace OMA.P_mo_21544
open Matrix Polynomial Module

variable {F : Type} [Field F]

/-- The bilinear form `x, y ↦ x ⬝ᵥ A *ᵥ y` of a square matrix, with its type pinned. -/
noncomputable abbrev form {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) :
    LinearMap.BilinForm F (ι → F) :=
  Matrix.toLinearMap₂' F A

/-- `b` is isometric to its transpose through a linear automorphism (an anti-isometry). -/
def HasAnti {V : Type} [AddCommGroup V] [Module F V] (b : LinearMap.BilinForm F V) : Prop :=
  ∃ e : V ≃ₗ[F] V, ∀ x y, b (e x) (e y) = b y x

/-- The nilpotent Jordan block `J_k(0)`: ones just above the diagonal. -/
def jordan (k : ℕ) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i j => if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

/-- `b` has a two-sided orthogonal summand `U` (complement `W`) isometric to the form of some
`J_k(0)` with `k ≥ 1`. -/
def JSummand {V : Type} [AddCommGroup V] [Module F V] (b : LinearMap.BilinForm F V) : Prop :=
  ∃ (k : ℕ) (U W : Submodule F V), 0 < k ∧ IsCompl U W ∧
    (∀ u ∈ U, ∀ w ∈ W, b u w = 0 ∧ b w u = 0) ∧
    ∃ f : (Fin k → F) ≃ₗ[F] U, ∀ x y, (b.restrict U) (f x) (f y) = form (jordan (F := F) k) x y

/-- A nonzero `s`-invariant subspace on which `b` is (left) nondegenerate and has an
anti-isometry. For the asymmetry `s` of a nondegenerate form such a piece splits off on both
sides (`split_invariant`). -/
def GoodPiece {V : Type} [AddCommGroup V] [Module F V] (b : LinearMap.BilinForm F V)
    (s : V ≃ₗ[F] V) : Prop :=
  ∃ U : Submodule F V, U ≠ ⊥ ∧ (∀ x ∈ U, s x ∈ U) ∧
    (∀ x ∈ U, (∀ y ∈ U, b x y = 0) → x = 0) ∧ HasAnti (b.restrict U)

/-! ### Glue: matrices, transport, gluing, the Toeplitz trick, splitting -/

/-- The matrix of the flipped form is the transpose. -/
lemma toMatrix₂'_flip {n : ℕ} (B : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F) :
    LinearMap.toMatrix₂' F B.flip = (LinearMap.toMatrix₂' F B)ᵀ := by
  ext i j
  simp [LinearMap.toMatrix₂'_apply]

/-- (T1) An anti-isometry `e` of the form of `A` gives `P = LinearMap.toMatrix' e`:
it is a unit because `e` is bijective, and `LinearMap.toMatrix₂'_compl₁₂` turns
`b ∘ (e × e) = b.flip` into `Pᵀ A P = Aᵀ`. -/
lemma bridge (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (h : HasAnti (form A)) :
    ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P ∧ P.transpose * A * P = A.transpose := by
  obtain ⟨e, he⟩ := h
  set B := form A with hB
  refine ⟨LinearMap.toMatrix' (e : (Fin n → F) →ₗ[F] (Fin n → F)), ?_, ?_⟩
  · rw [LinearMap.isUnit_toMatrix'_iff, Module.End.isUnit_iff]
    exact e.bijective
  · have h1 : B.compl₁₂ (e : (Fin n → F) →ₗ[F] (Fin n → F)) (e : (Fin n → F) →ₗ[F] (Fin n → F))
        = LinearMap.flip B := by
      ext x y
      simp [he]
    have h2 := LinearMap.toMatrix₂'_compl₁₂ B (e : (Fin n → F) →ₗ[F] (Fin n → F))
      (e : (Fin n → F) →ₗ[F] (Fin n → F))
    rw [h1, toMatrix₂'_flip, hB, LinearMap.toMatrix'_toLinearMap₂'] at h2
    exact h2.symm

/-- (L2) If `f : V ≃ W` carries `b` to `c`, an anti-isometry `e` of `b` gives the
anti-isometry `f ∘ e ∘ f⁻¹` of `c`. -/
lemma hasAnti_congr {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (b : LinearMap.BilinForm F V) (c : LinearMap.BilinForm F W) (f : V ≃ₗ[F] W)
    (hf : ∀ x y, c (f x) (f y) = b x y) (h : HasAnti b) : HasAnti c := by
  obtain ⟨e, he⟩ := h
  refine ⟨(f.symm.trans e).trans f, fun x y => ?_⟩
  simp only [LinearEquiv.trans_apply]
  rw [hf, he, ← hf, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- (T2) If `V = U ⊕ W` with `b (U, W) = 0 = b (W, U)` and both restrictions have
anti-isometries, their sum through `Submodule.prodEquivOfIsCompl` is one for `b`: every cross
term vanishes on both sides. -/
lemma hasAnti_of_isCompl {V : Type} [AddCommGroup V] [Module F V]
    (b : LinearMap.BilinForm F V) (U W : Submodule F V) (hUW : IsCompl U W)
    (horth : ∀ u ∈ U, ∀ w ∈ W, b u w = 0 ∧ b w u = 0)
    (hU : HasAnti (b.restrict U)) (hW : HasAnti (b.restrict W)) : HasAnti b := by
  have h₁₂ : ∀ x ∈ U, ∀ y ∈ W, b x y = 0 := fun x hx y hy => (horth x hx y hy).1
  have h₂₁ : ∀ x ∈ W, ∀ y ∈ U, b x y = 0 := fun x hx y hy => (horth y hy x hx).2
  obtain ⟨e₁, he₁⟩ := hU
  obtain ⟨e₂, he₂⟩ := hW
  let E := Submodule.prodEquivOfIsCompl U W hUW
  refine ⟨E.symm.trans ((e₁.prodCongr e₂).trans E), ?_⟩
  intro x y
  obtain ⟨a, rfl⟩ := E.surjective x
  obtain ⟨c, rfl⟩ := E.surjective y
  have k1 := he₁ a.1 c.1
  have k2 := he₂ a.2 c.2
  simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at k1 k2
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  simp only [LinearEquiv.prodCongr_apply, E, Submodule.coe_prodEquivOfIsCompl', map_add,
    LinearMap.add_apply]
  rw [k1, k2, h₁₂ _ (e₁ a.1).2 _ (e₂ c.2).2, h₂₁ _ (e₂ a.2).2 _ (e₁ c.1).2,
    h₁₂ _ c.1.2 _ a.2.2, h₂₁ _ c.2.2 _ a.1.2]

/-- (T3) Powers of an isometry are isometries. -/
lemma iso_pow {V : Type} [AddCommGroup V] [Module F V] (B : LinearMap.BilinForm F V)
    (τ : Module.End F V) (hτ : ∀ x y, B (τ x) (τ y) = B x y) (n : ℕ) (x y : V) :
    B ((τ ^ n) x) ((τ ^ n) y) = B x y := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, hτ, ih]

/-- (T3) The Krylov Gram matrix of an isometry is Toeplitz. -/
lemma krylov_toeplitz {V : Type} [AddCommGroup V] [Module F V] (B : LinearMap.BilinForm F V)
    (τ : Module.End F V) (hτ : ∀ x y, B (τ x) (τ y) = B x y) (v : V) (i j : ℕ) :
    B ((τ ^ i) v) ((τ ^ j) v) =
      if i ≤ j then B v ((τ ^ (j - i)) v) else B ((τ ^ (i - j)) v) v := by
  split_ifs with h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, Module.End.mul_apply, iso_pow B τ hτ, Nat.add_sub_cancel_left]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h)
    rw [pow_add, Module.End.mul_apply, iso_pow B τ hτ, Nat.add_sub_cancel_left]

/-- (T3, the Toeplitz trick) If an isometry `τ` (not necessarily invertible) has a
Krylov basis `τ^i v`, reversing that basis is an anti-isometry, because the Gram matrix in a
Krylov basis is Toeplitz. -/
lemma hasAnti_of_krylov {V : Type} [AddCommGroup V] [Module F V] (B : LinearMap.BilinForm F V)
    (τ : Module.End F V) (hτ : ∀ x y, B (τ x) (τ y) = B x y) (k : ℕ)
    (b : Module.Basis (Fin k) F V) (v : V) (hb : ∀ i, b i = (τ ^ (i : ℕ)) v) : HasAnti B := by
  let e : V ≃ₗ[F] V := b.equiv b Fin.revPerm
  have key : ∀ i j, B.compl₁₂ (e : V →ₗ[F] V) (e : V →ₗ[F] V) (b i) (b j) =
      LinearMap.flip B (b i) (b j) := by
    intro i j
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, e, Module.Basis.equiv_apply,
      LinearMap.flip_apply]
    simp only [hb, krylov_toeplitz B τ hτ, Fin.revPerm_apply, Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    have h1 : (k - ((i : ℕ) + 1) ≤ k - ((j : ℕ) + 1)) ↔ ((j : ℕ) ≤ (i : ℕ)) := by omega
    have h2 : k - ((j : ℕ) + 1) - (k - ((i : ℕ) + 1)) = (i : ℕ) - (j : ℕ) := by omega
    have h3 : k - ((i : ℕ) + 1) - (k - ((j : ℕ) + 1)) = (j : ℕ) - (i : ℕ) := by omega
    simp only [h1, h2, h3]
  have hext := LinearMap.BilinForm.ext_basis b key
  refine ⟨e, fun x y => ?_⟩
  have := LinearMap.congr_fun₂ hext x y
  simpa using this

/-- (T4) Splitting without reflexivity: if `W` meets its right orthogonal only in
`0`, then `W` and its right orthogonal are complements
(`LinearMap.BilinForm.finrank_add_finrank_orthogonal'` needs no `IsRefl`). -/
lemma isCompl_orthogonal_of_sepRight {V : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (B : LinearMap.BilinForm F V) (W : Submodule F V)
    (hW : ∀ x ∈ W, (∀ n ∈ W, B n x = 0) → x = 0) : IsCompl W (B.orthogonal W) := by
  have hdis : Disjoint W (B.orthogonal W) := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    exact hW x hx (fun n hn => (LinearMap.BilinForm.mem_orthogonal_iff.1 hx') n hn)
  refine ⟨hdis, ?_⟩
  rw [codisjoint_iff]
  apply Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm _)
  calc finrank F V ≤ finrank F W + finrank F (B.orthogonal W) := by
        rw [LinearMap.BilinForm.finrank_add_finrank_orthogonal']
        exact le_self_add
    _ = finrank F ↥(W ⊔ B.orthogonal W) + finrank F ↥(W ⊓ B.orthogonal W) :=
        (Submodule.finrank_sup_add_finrank_inf_eq _ _).symm
    _ ≤ finrank F ↥(W ⊔ B.orthogonal W) := by simp [hdis.eq_bot]

/-! ### The singular part (Gabriel splitting) -/

/-- (G1) The form of `J_k(0)` is `x, y ↦ ∑ᵢ xᵢ y_(i+1)`, and
the reversal `i ↦ k - 1 - i` of coordinates (`LinearEquiv.funCongrLeft` with `Fin.revPerm`)
swaps the two arguments: reindex both sums by the reversal, use
`J (rev i) (rev j) = J j i` (the `omega` step of `congT_jordan`), and swap the sums. -/
lemma hasAnti_jordan (k : ℕ) : HasAnti (form (jordan (F := F) k)) := by
  refine ⟨LinearEquiv.funCongrLeft F F (Fin.revPerm (n := k)), fun x y => ?_⟩
  have key : ∀ i j : Fin k,
      jordan (F := F) k (Fin.revPerm i) (Fin.revPerm j) = jordan (F := F) k j i := by
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    have h : ((k - ((i : ℕ) + 1) + 1 = k - ((j : ℕ) + 1)) ↔ ((j : ℕ) + 1 = (i : ℕ))) := by
      omega
    simp [jordan, Fin.val_rev, h]
  simp only [form, Matrix.toLinearMap₂'_apply, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, smul_eq_mul]
  have h1 : (∑ i, ∑ j, x (Fin.revPerm i) * (y (Fin.revPerm j) * jordan (F := F) k i j)) =
      ∑ i, ∑ j, x i * (y j * jordan (F := F) k (Fin.revPerm i) (Fin.revPerm j)) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [key]
  ring

/-- The form of `J_k(0)` on standard basis vectors. -/
lemma r1p1_form_single (k : ℕ) (i j : Fin k) :
    form (jordan (F := F) k) (Pi.single i 1) (Pi.single j 1) = jordan (F := F) k i j := by
  rw [form, Matrix.toLinearMap₂'_apply', single_dotProduct, one_mul, Matrix.mulVec_single]
  simp

/-- The form of `J_k(0)` with a standard basis vector on the left. -/
lemma r1p1_form_left (k : ℕ) (i : Fin k) (y : Fin k → F) :
    form (jordan (F := F) k) (Pi.single i 1) y = ∑ a, jordan (F := F) k i a * y a := by
  rw [form, Matrix.toLinearMap₂'_apply', single_dotProduct, one_mul]
  rfl

/-- The form of `J_k(0)` with a standard basis vector on the right. -/
lemma r1p1_form_right (k : ℕ) (j : Fin k) (y : Fin k → F) :
    form (jordan (F := F) k) y (Pi.single j 1) = ∑ a, y a * jordan (F := F) k a j := by
  simp [Matrix.toLinearMap₂'_apply', dotProduct]

/-- A linearly independent family with Gram matrix `J_m(0)` whose span has a
complement orthogonal to it on both sides is a `J_m(0)` summand. -/
lemma r1p1_summand {V : Type} [AddCommGroup V] [Module F V]
    (b : LinearMap.BilinForm F V) (m : ℕ) (hm : 0 < m) (cf : Fin m → V)
    (hli : LinearIndependent F cf)
    (hgram : ∀ i j, b (cf i) (cf j) = jordan (F := F) m i j)
    (W : Submodule F V) (hW : IsCompl (Submodule.span F (Set.range cf)) W)
    (horth : ∀ k, ∀ w ∈ W, b (cf k) w = 0 ∧ b w (cf k) = 0) : JSummand b := by
  refine ⟨m, Submodule.span F (Set.range cf), W, hm, hW, ?_, ?_⟩
  · intro u hu w hw
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hu
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      (horth _ w hw).1, (horth _ w hw).2, smul_zero, Finset.sum_const_zero, and_self]
  · let B := Module.Basis.span hli
    let E : (Fin m → F) ≃ₗ[F] Submodule.span F (Set.range cf) :=
      (Pi.basisFun F (Fin m)).equiv B (Equiv.refl _)
    refine ⟨E, fun x y => ?_⟩
    have key : (b.restrict (Submodule.span F (Set.range cf))).compl₁₂
        (E : (Fin m → F) →ₗ[F] _) (E : (Fin m → F) →ₗ[F] _) = form (jordan (F := F) m) := by
      refine LinearMap.BilinForm.ext_basis (Pi.basisFun F (Fin m)) fun i j => ?_
      simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, E, Module.Basis.equiv_apply,
        Equiv.refl_apply, LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, B,
        Module.Basis.coe_span_apply]
      rw [hgram, Pi.basisFun_apply, Pi.basisFun_apply, r1p1_form_single]
    have := LinearMap.congr_fun₂ key x y
    simpa using this

/-- The chain criterion. If `c 0, …, c (m-1)` (`m ≥ 2`) has Gram matrix `J_m(0)`,
`c (m-1)` is in the left radical, `c 0` in the right radical, and `b (c i) · = b · (c (i+2))`,
then the chain is a `J_m(0)` summand, with complement its two-sided orthogonal. -/
lemma r1p1_chain {V : Type} [AddCommGroup V] [Module F V]
    (b : LinearMap.BilinForm F V) (m : ℕ) (hm : 2 ≤ m) (c : ℕ → V)
    (hgram : ∀ i j, i < m → j < m → b (c i) (c j) = if i + 1 = j then 1 else 0)
    (hL : ∀ x, b (c (m - 1)) x = 0) (hR : ∀ x, b x (c 0) = 0)
    (hmid : ∀ i, i + 2 < m → ∀ x, b (c i) x = b x (c (i + 2))) : JSummand b := by
  classical
  let cf : Fin m → V := fun k => c k
  have hrow : ∀ (β : Fin m → F) (i : ℕ) (hi : i + 1 < m),
      b (c i) (∑ k : Fin m, β k • cf k) = β ⟨i + 1, hi⟩ := by
    intro β i hi
    rw [map_sum, Finset.sum_eq_single ⟨i + 1, hi⟩]
    · simp [cf, hgram i (i + 1) (by omega) hi]
    · intro k _ hk
      have hne : ¬ (i + 1 = (k : ℕ)) := fun h => hk (Fin.ext h.symm)
      simp only [cf, map_smul, hgram i k (by omega) k.2, if_neg hne, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hcol : ∀ (β : Fin m → F) (j : ℕ) (hj : j < m) (hj1 : 1 ≤ j),
      b (∑ k : Fin m, β k • cf k) (c j) = β ⟨j - 1, by omega⟩ := by
    intro β j hj hj1
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_eq_single ⟨j - 1, by omega⟩]
    · simp only [cf]
      rw [hgram (j - 1) j (by omega) hj, if_pos (by omega), smul_eq_mul, mul_one]
    · intro k _ hk
      have hne : ¬ ((k : ℕ) + 1 = j) := fun h => hk (Fin.ext (by simp only; omega))
      simp only [cf]
      rw [hgram k j k.2 hj, if_neg hne, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hzero : ∀ β : Fin m → F,
      (∀ i, i + 1 < m → b (c i) (∑ k : Fin m, β k • cf k) = 0) →
      b (∑ k : Fin m, β k • cf k) (c 1) = 0 → β = 0 := by
    intro β h1 h2
    funext k
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
    · have h3 := hcol β 1 (by omega) le_rfl
      rw [h2] at h3
      have hk' : k = ⟨1 - 1, by omega⟩ := Fin.ext (by simp only; omega)
      rw [hk']
      exact h3.symm
    · have h3 := hrow β ((k : ℕ) - 1) (by omega)
      rw [h1 _ (by omega)] at h3
      have hk' : k = ⟨(k : ℕ) - 1 + 1, by omega⟩ := Fin.ext (by simp only; omega)
      rw [hk']
      exact h3.symm
  have hli : LinearIndependent F cf := by
    rw [Fintype.linearIndependent_iff]
    intro β hβ
    have h0 := hzero β (fun i _ => by rw [hβ, map_zero]) (by rw [hβ, map_zero, LinearMap.zero_apply])
    intro k
    rw [h0]
    rfl
  let W : Submodule F V :=
    ⨅ i : Fin m, (LinearMap.ker (b (c i)) ⊓ LinearMap.ker (LinearMap.flip b (c i)))
  have hmemW : ∀ x, x ∈ W ↔ ∀ i : Fin m, b (c i) x = 0 ∧ b x (c i) = 0 := by
    intro x
    simp [W, Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker]
  refine r1p1_summand b m (by omega) cf hli ?_ W ⟨?_, ?_⟩ ?_
  · intro i j
    rw [hgram i j i.2 j.2]
    simp [jordan]
  · rw [Submodule.disjoint_def]
    intro x hx hxW
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hx
    have hβ := hzero β (fun i hi => ((hmemW _).1 hxW ⟨i, by omega⟩).1)
      ((hmemW _).1 hxW ⟨1, by omega⟩).2
    simp [hβ]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let α : Fin m → F := fun k => if (k : ℕ) = 0 then b x (c 1) else b (c ((k : ℕ) - 1)) x
    have hp : (∑ k : Fin m, α k • cf k) ∈ Submodule.span F (Set.range cf) :=
      (Submodule.mem_span_range_iff_exists_fun F).2 ⟨α, rfl⟩
    have hq : x - ∑ k : Fin m, α k • cf k ∈ W := by
      rw [hmemW]
      intro i
      constructor
      · by_cases hi : (i : ℕ) + 1 < m
        · rw [map_sub, hrow α i hi]
          simp [α]
        · have hi' : (i : ℕ) = m - 1 := by omega
          rw [hi']
          exact hL _
      · rw [map_sub, LinearMap.sub_apply]
        rcases Nat.lt_or_ge (i : ℕ) 1 with hi | hi
        · have hi' : (i : ℕ) = 0 := by omega
          rw [hi', hR, hR, sub_zero]
        · rw [hcol α i i.2 hi]
          rcases Nat.lt_or_ge (i : ℕ) 2 with hi2 | hi2
          · have hi' : (i : ℕ) = 1 := by omega
            simp [α, hi']
          · have hne : (i : ℕ) - 1 ≠ 0 := by omega
            simp only [α, hne, if_false]
            rw [hmid ((i : ℕ) - 1 - 1) (by omega) x]
            have h2 : (i : ℕ) - 1 - 1 + 2 = i := by omega
            rw [h2, sub_self]
    have hx : x = (∑ k : Fin m, α k • cf k) + (x - ∑ k : Fin m, α k • cf k) := by abel
    rw [hx]
    exact Submodule.add_mem_sup hp hq
  · intro k w hw
    exact (hmemW w).1 hw k

/-- A nonzero vector in both radicals spans a `J_1(0)` summand. -/
lemma r1p1_J1 {V : Type} [AddCommGroup V] [Module F V]
    (b : LinearMap.BilinForm F V) (x : V) (hx : x ≠ 0) (hxL : ∀ y, b x y = 0)
    (hxR : ∀ y, b y x = 0) : JSummand b := by
  let cf : Fin 1 → V := fun _ => x
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span F (Set.range cf))
  refine r1p1_summand b 1 one_pos cf (linearIndependent_unique_iff.2 hx) ?_ W hW ?_
  · intro i j
    simp [cf, hxL, jordan]
  · intro k w _
    exact ⟨hxL w, hxR w⟩

/-- G2 THE J_2 SUMMAND. If `r` is in the right radical, `l` in the left
radical and `b r l ≠ 0`, then `U = span {r, l}` has Gram matrix `[[0, c], [0, 0]]` (`c = b r l`)
and splits off with complement `W = {x | b r x = 0 ∧ b x l = 0}`: `U ∩ W = 0` by pairing with
`r` and `l`, `dim W ≥ n - 2`, and both cross pairings vanish because `r`, `l` are radical. The
isometry from `J_2(0)` sends the basis to `r` and `c⁻¹ • l`. -/
lemma split_J2 {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (b : LinearMap.BilinForm F V) (r l : V) (hr : ∀ x, b x r = 0) (hl : ∀ y, b l y = 0)
    (hrl : b r l ≠ 0) : JSummand b := by
  refine r1p1_chain b 2 le_rfl (fun t => if t = 0 then r else (b r l)⁻¹ • l) ?_ ?_ ?_ ?_
  · intro i j hi hj
    interval_cases i <;> interval_cases j <;> simp [hr, hl, hrl]
  · intro x
    simp [hl]
  · intro x
    simp [hr]
  · intro i hi
    omega

/-- Duality: if no nonzero `g ∈ M` pairs to zero with all of `S`, every
functional on `M` is `b (·, y)` for some `y ∈ S` (`LinearMap.flip_surjective_iff₁`). -/
lemma r1p1_solve {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (b : LinearMap.BilinForm F V) (M S : Submodule F V)
    (hMS : ∀ g ∈ M, (∀ y ∈ S, b g y = 0) → g = 0) (ψ : M →ₗ[F] F) :
    ∃ y ∈ S, ∀ g : M, b g y = ψ g := by
  let B : M →ₗ[F] S →ₗ[F] F := b.domRestrict₁₂ M S
  have hB : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g hg
    rw [LinearMap.mem_ker] at hg
    have h0 := hMS g g.2 (fun y hy => by
      have := LinearMap.congr_fun hg ⟨y, hy⟩
      exact this)
    exact Subtype.ext h0
  obtain ⟨y, hy⟩ := (LinearMap.flip_surjective_iff₁ (B := B)).2 hB ψ
  refine ⟨y, y.2, fun g => ?_⟩
  have := LinearMap.congr_fun hy g
  exact this

/-- G3 GABRIEL SETUP (DSZ Prop 3.1 Step 2). Suppose the left radical `L` is
nonzero and meets the right radical only in `0`. Take a basis `e` of `L`; the functionals
`b (·, e j)` are independent (a relation puts a vector in `L ∩ R`), so there are `f i` with
`b (f i) (e j) = δ i j`, and replacing `f j` by `f j - ∑ b (f i) (f j) • e i` gives
`b (f i) (f j) = 0`. With `G = {g | b g (e j) = 0 ∧ b (f i) g = 0}` one has
`V = span e ⊕ span f ⊕ G`. -/
lemma gabriel_setup {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (b : LinearMap.BilinForm F V)
    (hLR : ∀ x, (∀ y, b x y = 0) → (∀ y, b y x = 0) → x = 0)
    (x₀ : V) (hx₀ : x₀ ≠ 0) (hrad : ∀ y, b x₀ y = 0) :
    ∃ (d : ℕ) (e f : Fin d → V) (G : Submodule F V), 0 < d ∧ LinearIndependent F e ∧
      (∀ i y, b (e i) y = 0) ∧
      (∀ x, (∀ y, b x y = 0) → x ∈ Submodule.span F (Set.range e)) ∧
      (∀ i j, b (f i) (e j) = if i = j then 1 else 0) ∧
      (∀ i j, b (f i) (f j) = 0) ∧
      (∀ g, g ∈ G ↔ (∀ j, b g (e j) = 0) ∧ ∀ i, b (f i) g = 0) ∧
      IsCompl (Submodule.span F (Set.range e ∪ Set.range f)) G := by
  classical
  let L : Submodule F V := LinearMap.ker b
  have hmemL : ∀ x, x ∈ L ↔ ∀ y, b x y = 0 := by
    intro x
    simp only [L, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
  let β := Module.finBasis F L
  let d := finrank F L
  let e : Fin d → V := fun i => (β i : V)
  have heL : ∀ i y, b (e i) y = 0 := fun i => (hmemL _).1 (β i).2
  have hd : 0 < d := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨x₀, (hmemL x₀).2 hrad⟩, fun h => hx₀ (congrArg Subtype.val h)⟩
  have he : LinearIndependent F e := β.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  have hLe : ∀ x, (∀ y, b x y = 0) → x ∈ Submodule.span F (Set.range e) := by
    intro x hx
    have hxL : x ∈ L := (hmemL x).2 hx
    refine (Submodule.mem_span_range_iff_exists_fun F).2 ⟨fun i => β.repr ⟨x, hxL⟩ i, ?_⟩
    have h := congrArg (fun v : L => (v : V)) (β.sum_repr ⟨x, hxL⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    exact h
  have hf₀ : ∀ i : Fin d, ∃ y : V, ∀ j, b y (e j) = if i = j then 1 else 0 := by
    intro i
    obtain ⟨y, -, hy⟩ := r1p1_solve (LinearMap.flip b) L ⊤
      (fun g hg h => hLR g ((hmemL g).1 hg) (fun y => by simpa using h y trivial)) (β.coord i)
    refine ⟨y, fun j => ?_⟩
    have h1 := hy (β j)
    simp only [LinearMap.flip_apply, Module.Basis.coord_apply, Module.Basis.repr_self] at h1
    rw [show b y (e j) = b y (β j) from rfl, h1, Finsupp.single_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  choose f₀ hf₀ using hf₀
  let f : Fin d → V := fun j => f₀ j - ∑ i, b (f₀ i) (f₀ j) • e i
  have hbf : ∀ j y, b (f j) y = b (f₀ j) y := by
    intro j y
    simp [f, heL, LinearMap.sum_apply]
  have hfe : ∀ i j, b (f i) (e j) = if i = j then 1 else 0 := by
    intro i j
    rw [hbf, hf₀]
  have hff : ∀ i j, b (f i) (f j) = 0 := by
    intro i j
    rw [hbf]
    simp [f, hf₀]
  let G : Submodule F V :=
    (⨅ j, LinearMap.ker (LinearMap.flip b (e j))) ⊓ ⨅ i, LinearMap.ker (b (f i))
  have hG : ∀ g, g ∈ G ↔ (∀ j, b g (e j) = 0) ∧ ∀ i, b (f i) g = 0 := by
    intro g
    simp [G, Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨d, e, f, G, hd, he, heL, hLe, hfe, hff, hG, ?_⟩
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hxG
    rw [Submodule.span_union] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hy
    obtain ⟨γ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hz
    have h1 := (hG _).1 hxG
    have hγ : ∀ j, γ j = 0 := by
      intro j
      have h2 := h1.1 j
      simpa [heL, hfe, LinearMap.sum_apply] using h2
    have hα : ∀ i, α i = 0 := by
      intro i
      have h2 := h1.2 i
      simpa [hγ, hfe] using h2
    simp [hα, hγ]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let x' := x - ∑ j, b x (e j) • f j
    let g := x' - ∑ i, b (f i) x' • e i
    have hgG : g ∈ G := by
      rw [hG]
      constructor
      · intro j
        simp [g, x', heL, hfe, LinearMap.sum_apply]
      · intro k
        simp [g, x', hff, hfe]
    have hx : x = (∑ j, b x (e j) • f j + ∑ i, b (f i) x' • e i) + g := by
      simp only [g, x']
      abel
    rw [hx]
    refine Submodule.add_mem_sup ?_ hgG
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
    · exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))

/-- A `J_s(0)` summand gives an ℕ-indexed chain `u 0, …, u (s-1)` with Gram
matrix `J_s(0)`, `u 0` in the right radical, `u (s-1)` in the left radical and
`b (u i) · = b · (u (i+2))` (decompose along the summand and its complement). -/
lemma r1p1_unchain {V : Type} [AddCommGroup V] [Module F V]
    (b : LinearMap.BilinForm F V) (h : JSummand b) :
    ∃ (s : ℕ) (u : ℕ → V), 0 < s ∧ u 0 ≠ 0 ∧
      (∀ i j, i < s → j < s → b (u i) (u j) = if i + 1 = j then 1 else 0) ∧
      (∀ x, b x (u 0) = 0) ∧ (∀ x, b (u (s - 1)) x = 0) ∧
      (∀ i, i + 2 < s → ∀ x, b (u i) x = b x (u (i + 2))) := by
  classical
  obtain ⟨k, U, W, hk, hUW, horth, φ, hφ⟩ := h
  let u : ℕ → V := fun t => if ht : t < k then ((φ (Pi.single ⟨t, ht⟩ 1) : U) : V) else 0
  have hu : ∀ t (ht : t < k), u t = ((φ (Pi.single ⟨t, ht⟩ 1) : U) : V) :=
    fun t ht => dif_pos ht
  have huU : ∀ t, u t ∈ U := by
    intro t
    by_cases ht : t < k
    · rw [hu t ht]
      exact (φ _).2
    · simp [u, ht]
  have hdec : ∀ x : V, ∃ y : Fin k → F, ∃ w ∈ W, x = ((φ y : U) : V) + w := by
    intro x
    have hx : x ∈ U ⊔ W := by
      rw [hUW.sup_eq_top]
      trivial
    obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
    exact ⟨φ.symm ⟨a, ha⟩, w, hw, by simp⟩
  have hR' : ∀ (y : Fin k → F) (t : ℕ) (ht : t < k),
      b ((φ y : U) : V) (u t) = ∑ a, y a * jordan (F := F) k a ⟨t, ht⟩ := by
    intro y t ht
    rw [hu t ht, ← r1p1_form_right, ← hφ]
    rfl
  have hL' : ∀ (y : Fin k → F) (t : ℕ) (ht : t < k),
      b (u t) ((φ y : U) : V) = ∑ a, jordan (F := F) k ⟨t, ht⟩ a * y a := by
    intro y t ht
    rw [hu t ht, ← r1p1_form_left, ← hφ]
    rfl
  refine ⟨k, u, hk, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu 0 hk]
    intro h0
    have h1 : φ (Pi.single ⟨0, hk⟩ 1) = 0 := Subtype.ext h0
    rw [LinearEquiv.map_eq_zero_iff] at h1
    have h2 := congrFun h1 ⟨0, hk⟩
    simp at h2
  · intro i j hi hj
    rw [hu i hi, hu j hj]
    have h1 := hφ (Pi.single ⟨i, hi⟩ 1) (Pi.single ⟨j, hj⟩ 1)
    rw [r1p1_form_single] at h1
    simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at h1
    rw [h1]
    simp [jordan]
  · intro x
    obtain ⟨y, w, hw, rfl⟩ := hdec x
    rw [map_add, LinearMap.add_apply, hR' y 0 hk, (horth _ (huU 0) w hw).2, add_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [jordan]
  · intro x
    obtain ⟨y, w, hw, rfl⟩ := hdec x
    rw [map_add, hL' y (k - 1) (by omega), (horth _ (huU _) w hw).1, add_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h1 : ¬ (k - 1 + 1 = (a : ℕ)) := by
      have := a.2
      omega
    simp [jordan, h1]
  · intro i hi x
    obtain ⟨y, w, hw, rfl⟩ := hdec x
    rw [map_add, map_add, LinearMap.add_apply, hL' y i (by omega), hR' y (i + 2) hi,
      (horth _ (huU _) w hw).1, (horth _ (huU _) w hw).2, add_zero, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ((i + 1 = (a : ℕ)) ↔ ((a : ℕ) + 1 = i + 2)) := by omega
    simp [jordan, h1, mul_comm]

/-- G4 GABRIEL CHAIN (DSZ Prop 3.1 Steps 3 to 5). In the setup of G3, with no
`J_2` summand available (`hno2`), use the given information on `b` restricted to `G`. If it is
nondegenerate, kill the block `X = (b g (f j))` by moving each `f j` into `f j - g`-terms and
repair with `e`'s; the pair `(e 1, f 1)` then has `f 1` in the right radical, contradicting
`hno2`. Otherwise `G = G₁ ⊥ G₂` with `G₁` a chain `h₁, …, h_s` of `J_s(0)`; after the
renormalizations of DSZ Step 5 (kill `b (h i) (f j)` for `i ≥ 2`, make the row `b (h₁) (f j)` a
unit vector, solve for `f 1` against `G₂`) the chain `e 1, f 1, h₁, …, h_s` is a `J_(s+2)(0)`
summand, two-sided orthogonal to the rest. The basis orders differ (DSZ uses lower blocks), so
reverse the chain to match `jordan`. -/
lemma gabriel_chain {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (b : LinearMap.BilinForm F V)
    (hLR : ∀ x, (∀ y, b x y = 0) → (∀ y, b y x = 0) → x = 0)
    (hno2 : ∀ r l, (∀ x, b x r = 0) → (∀ y, b l y = 0) → b r l = 0)
    (d : ℕ) (e f : Fin d → V) (G : Submodule F V) (hd : 0 < d) (he : LinearIndependent F e)
    (heL : ∀ i y, b (e i) y = 0)
    (hLe : ∀ x, (∀ y, b x y = 0) → x ∈ Submodule.span F (Set.range e))
    (hfe : ∀ i j, b (f i) (e j) = if i = j then 1 else 0)
    (hff : ∀ i j, b (f i) (f j) = 0)
    (hG : ∀ g, g ∈ G ↔ (∀ j, b g (e j) = 0) ∧ ∀ i, b (f i) g = 0)
    (hcompl : IsCompl (Submodule.span F (Set.range e ∪ Set.range f)) G)
    (hGcase : (∀ x : G, (∀ y : G, (b.restrict G) x y = 0) → x = 0) ∨
      JSummand (b.restrict G)) :
    JSummand b := by
  classical
  -- a functional vanishing on the `e`'s, the `f`'s and `G` vanishes
  have hext : ∀ φ : V →ₗ[F] F, (∀ i, φ (e i) = 0) → (∀ i, φ (f i) = 0) →
      (∀ g ∈ G, φ g = 0) → ∀ x, φ x = 0 := by
    intro φ h1 h2 h3 x
    have hx : x ∈ Submodule.span F (Set.range e ∪ Set.range f) ⊔ G := by
      rw [hcompl.sup_eq_top]
      trivial
    obtain ⟨a, ha, g, hg, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add, h3 g hg, add_zero]
    have hle : Submodule.span F (Set.range e ∪ Set.range f) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact h1 i
      · exact h2 i
    exact hle ha
  have hGe : ∀ g ∈ G, ∀ j, b g (e j) = 0 := fun g hg => ((hG g).1 hg).1
  have hfG : ∀ g ∈ G, ∀ i, b (f i) g = 0 := fun g hg => ((hG g).1 hg).2
  -- `G` meets the left radical only in `0`
  have hGL : ∀ g ∈ G, (∀ i, b g (f i) = 0) → (∀ g' ∈ G, b g g' = 0) → g = 0 := by
    intro g hg h1 h2
    have hgL : ∀ y, b g y = 0 := hext (b g) (fun j => hGe g hg j) h1 h2
    have hdis := hcompl.disjoint
    rw [Submodule.disjoint_def] at hdis
    exact hdis g (Submodule.span_mono Set.subset_union_left (hLe g hgL)) hg
  rcases hGcase with hnd | hJ
  · -- `b` nondegenerate on `G`: `f 0 - g₁` is right radical and pairs with `e 0`
    exfalso
    let i₀ : Fin d := ⟨0, hd⟩
    obtain ⟨g₁, hg₁G, hg₁⟩ := r1p1_solve b G G
      (fun g hg h => by
        have h1 := hnd ⟨g, hg⟩ (fun y => h y y.2)
        simpa using congrArg Subtype.val h1)
      ((LinearMap.flip b (f i₀)).domRestrict G)
    have hr : ∀ x, b x (f i₀ - g₁) = 0 := by
      intro x
      refine hext (LinearMap.flip b (f i₀ - g₁)) ?_ ?_ ?_ x
      · intro i
        simp [heL]
      · intro i
        simp [hff, hfG g₁ hg₁G]
      · intro g hg
        have h1 := hg₁ ⟨g, hg⟩
        simp only [LinearMap.domRestrict_apply, LinearMap.flip_apply] at h1
        simp [h1]
    have h1 := hno2 (f i₀ - g₁) (e i₀) hr (heL i₀)
    rw [map_sub, LinearMap.sub_apply, hfe, if_pos rfl, hGe g₁ hg₁G, sub_zero] at h1
    exact one_ne_zero h1
  · obtain ⟨s, u', hs, hu0, hgram', hR', hL', hmid'⟩ := r1p1_unchain (b.restrict G) hJ
    let u : ℕ → V := fun t => (u' t : V)
    have huG : ∀ t, u t ∈ G := fun t => (u' t).2
    have hgramu : ∀ i j, i < s → j < s → b (u i) (u j) = if i + 1 = j then 1 else 0 :=
      fun i j hi hj => hgram' i j hi hj
    have hRu : ∀ g ∈ G, b g (u 0) = 0 := fun g hg => hR' ⟨g, hg⟩
    have hLu : ∀ g ∈ G, b (u (s - 1)) g = 0 := fun g hg => hL' ⟨g, hg⟩
    have hmidu : ∀ i, i + 2 < s → ∀ g ∈ G, b (u i) g = b g (u (i + 2)) :=
      fun i hi g hg => hmid' i hi ⟨g, hg⟩
    have hu0' : u 0 ≠ 0 := fun h => hu0 (Subtype.ext h)
    -- `u 0` is in the right radical of `V`
    have hRV : ∀ x, b x (u 0) = 0 := by
      intro x
      refine hext (LinearMap.flip b (u 0)) ?_ ?_ ?_ x
      · intro i
        simp [heL]
      · intro i
        simp [hfG _ (huG 0)]
      · intro g hg
        simp [hRu g hg]
    -- corrections by `e`'s
    let ε : ℕ → V := fun t => if 2 ≤ t then ∑ k, b (u (t - 2)) (f k) • e k else 0
    have hεL : ∀ t y, b (ε t) y = 0 := by
      intro t y
      by_cases ht : 2 ≤ t
      · simp [ε, ht, heL, LinearMap.sum_apply]
      · simp [ε, ht]
    have hεG : ∀ t, ∀ g ∈ G, b g (ε t) = 0 := by
      intro t g hg
      by_cases ht : 2 ≤ t
      · simp [ε, ht, hGe g hg]
      · simp [ε, ht]
    have hεf : ∀ t m, 2 ≤ t → b (f m) (ε t) = b (u (t - 2)) (f m) := by
      intro t m ht
      simp [ε, ht, hfe]
    -- the chain `u 0 + ε 0, …, u (s-1) + ε (s-1), z + ε s, ε (s+1)`
    have hfinish : ∀ z : V, (∀ m, b (f m) z = 0) →
        (∀ i, i + 2 = s → ∀ g ∈ G, b g z = b (u i) g) →
        (∀ i, i < s → b (u i) z = if i + 1 = s then 1 else 0) →
        (1 < s → b z (u 1) = 0) → (s = 1 → b z z = 0) → JSummand b := by
      intro z hz1 hz2 hz3 hz4 hz5
      let w : ℕ → V := fun t => if t < s then u t else if t = s then z else 0
      let c : ℕ → V := fun t => w t + ε t
      have hcu : ∀ t, t < s → c t = u t + ε t := fun t ht => by simp [c, w, ht]
      have hcs : c s = z + ε s := by simp [c, w]
      have hcs1 : c (s + 1) = ε (s + 1) := by
        have h1 : ¬ (s + 1 < s) := by omega
        have h2 : s + 1 ≠ s := by omega
        simp [c, w, h1, h2]
      have hbc : ∀ t, t < s → ∀ y, b (c t) y = b (u t) y := by
        intro t ht y
        rw [hcu t ht, map_add, LinearMap.add_apply, hεL, add_zero]
      have hbs : ∀ y, b (c s) y = b z y := by
        intro y
        rw [hcs, map_add, LinearMap.add_apply, hεL, add_zero]
      have hc0 : ∀ x, b x (c 0) = 0 := by
        intro x
        rw [hcu 0 hs, map_add, hRV x]
        simp [ε]
      have hε01 : ∀ t, t < 2 → ε t = 0 := by
        intro t ht
        have h1 : ¬ (2 ≤ t) := by omega
        simp [ε, h1]
      have hwf : ∀ t, t < s + 2 → ∀ m, b (f m) (w t) = 0 := by
        intro t ht m
        show b (f m) (if t < s then u t else if t = s then z else 0) = 0
        by_cases h1 : t < s
        · rw [if_pos h1]
          exact hfG _ (huG t) m
        · by_cases h2 : t = s
          · rw [if_neg h1, if_pos h2]
            exact hz1 m
          · rw [if_neg h1, if_neg h2, map_zero]
      have hwG : ∀ i, i < s → ∀ g ∈ G, b g (w (i + 2)) = b (u i) g := by
        intro i hi g hg
        show b g (if i + 2 < s then u (i + 2) else if i + 2 = s then z else 0) = b (u i) g
        by_cases h1 : i + 2 < s
        · rw [if_pos h1]
          exact (hmidu i h1 g hg).symm
        · by_cases h2 : i + 2 = s
          · rw [if_neg h1, if_pos h2]
            exact hz2 i h2 g hg
          · have h3 : i = s - 1 := by omega
            rw [if_neg h1, if_neg h2, map_zero, h3, hLu g hg]
      have hmid : ∀ i, i + 2 < s + 2 → ∀ x, b (c i) x = b x (c (i + 2)) := by
        intro i hi x
        rw [hbc i (by omega)]
        have key := hext (b (u i) - LinearMap.flip b (c (i + 2))) ?_ ?_ ?_ x
        · simpa [sub_eq_zero] using key
        · intro m
          simp [hGe _ (huG i), heL]
        · intro m
          have h1 := hwf (i + 2) hi m
          have h2 := hεf (i + 2) m (by omega)
          simp only [Nat.add_sub_cancel] at h2
          simp [c, h1, h2]
        · intro g hg
          have h1 := hwG i (by omega) g hg
          simp [c, hεG _ g hg, h1]
      refine r1p1_chain b (s + 2) (by omega) c ?_ ?_ hc0 hmid
      · intro i j hi hj
        rcases Nat.lt_or_ge i s with his | his
        · rw [hbc i his]
          rcases Nat.lt_or_ge j s with hjs | hjs
          · rw [hcu j hjs, map_add, hεG _ _ (huG i), add_zero, hgramu i j his hjs]
          · rcases Nat.lt_or_ge j (s + 1) with hjs1 | hjs1
            · have hj' : j = s := by omega
              rw [hj', hcs, map_add, hεG _ _ (huG i), add_zero, hz3 i his]
            · have hj' : j = s + 1 := by omega
              rw [hj', hcs1, hεG _ _ (huG i), if_neg (show ¬ (i + 1 = s + 1) by omega)]
        · rcases Nat.lt_or_ge i (s + 1) with his1 | his1
          · have hi' : i = s := by omega
            rw [hi']
            rcases Nat.lt_or_ge j s with hjs | hjs
            · rcases Nat.lt_or_ge j 2 with hj2 | hj2
              · rcases Nat.lt_or_ge j 1 with hj1 | hj1
                · have hj' : j = 0 := by omega
                  rw [hj', hc0, if_neg (show ¬ (s + 1 = 0) by omega)]
                · have hj' : j = 1 := by omega
                  rw [hj', hbs, hcu 1 (by omega), map_add, hz4 (by omega), hε01 1 (by omega),
                    map_zero, add_zero, if_neg (show ¬ (s + 1 = 1) by omega)]
              · have h1 := hmid (j - 2) (by omega) (c s)
                have h2 : j - 2 + 2 = j := by omega
                rw [h2] at h1
                rw [← h1, hbc (j - 2) (by omega), hcs, map_add, hεG _ _ (huG _), add_zero,
                  hz3 (j - 2) (by omega), if_neg (show ¬ (j - 2 + 1 = s) by omega),
                  if_neg (show ¬ (s + 1 = j) by omega)]
            · rcases Nat.lt_or_ge j (s + 1) with hjs1 | hjs1
              · have hj' : j = s := by omega
                rw [hj']
                rcases Nat.lt_or_ge s 2 with hs2 | hs2
                · rw [hbs, hcs, hε01 s hs2, add_zero, hz5 (by omega),
                    if_neg (show ¬ (s + 1 = s) by omega)]
                · have h1 := hmid (s - 2) (by omega) (c s)
                  have h2 : s - 2 + 2 = s := by omega
                  rw [h2] at h1
                  rw [← h1, hbc (s - 2) (by omega), hcs, map_add, hεG _ _ (huG _), add_zero,
                    hz3 (s - 2) (by omega), if_neg (show ¬ (s - 2 + 1 = s) by omega),
                    if_neg (show ¬ (s + 1 = s) by omega)]
              · have hj' : j = s + 1 := by omega
                rw [hj']
                have h1 := hmid (s - 1) (by omega) (c s)
                have h2 : s - 1 + 2 = s + 1 := by omega
                rw [h2] at h1
                rw [← h1, hbc (s - 1) (by omega), hcs, map_add, hεG _ _ (huG _), add_zero,
                  hz3 (s - 1) (by omega), if_pos (show s - 1 + 1 = s by omega), if_pos rfl]
          · have hi' : i = s + 1 := by omega
            rw [hi', hcs1, hεL, if_neg (show ¬ (s + 1 + 1 = j) by omega)]
      · intro x
        rw [show s + 2 - 1 = s + 1 by omega, hcs1, hεL]
    rcases Nat.lt_or_ge s 2 with hs2 | hs2
    · -- `s = 1`: the chain `u 0, κ f j₀, e'`
      have hs1 : s = 1 := by omega
      have hex : ∃ j₀, b (u 0) (f j₀) ≠ 0 := by
        by_contra hcon
        have h0 : ∀ j, b (u 0) (f j) = 0 := fun j => by
          by_contra hj
          exact hcon ⟨j, hj⟩
        have hL0 : ∀ g' ∈ G, b (u 0) g' = 0 := by
          intro g' hg'
          have := hLu g' hg'
          rwa [hs1] at this
        exact hu0' (hGL (u 0) (huG 0) h0 hL0)
      obtain ⟨j₀, hj₀⟩ := hex
      refine hfinish ((b (u 0) (f j₀))⁻¹ • f j₀) ?_ ?_ ?_ ?_ ?_
      · intro m
        simp [hff]
      · intro i hi
        omega
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        rw [if_pos (by omega)]
        simp [hj₀]
      · intro h
        omega
      · intro _
        simp [hff]
    · -- `s ≥ 2`: solve for the `f`-slot against `G`
      let S : Submodule F V := ⨅ m, LinearMap.ker (b (f m))
      have hmemS : ∀ y, y ∈ S ↔ ∀ m, b (f m) y = 0 := by
        intro y
        simp [S, Submodule.mem_iInf, LinearMap.mem_ker]
      obtain ⟨y, hyS, hy⟩ := r1p1_solve b G S
        (fun g hg h => hGL g hg (fun i => h (f i) ((hmemS _).2 fun m => hff m i))
          (fun g' hg' => h g' ((hmemS _).2 fun m => hfG g' hg' m)))
        ((b (u (s - 2))).domRestrict G)
      have hy' : ∀ g ∈ G, b g y = b (u (s - 2)) g := fun g hg => hy ⟨g, hg⟩
      have hyf : ∀ m, b (f m) y = 0 := (hmemS y).1 hyS
      refine hfinish (y - b y (u 1) • u 0) ?_ ?_ ?_ ?_ ?_
      · intro m
        simp [hyf, hfG _ (huG 0)]
      · intro i hi g hg
        have hi' : i = s - 2 := by omega
        rw [hi', map_sub, map_smul, hy' g hg, hRu g hg, smul_zero, sub_zero]
      · intro i hi
        rw [map_sub, map_smul, hy' _ (huG i), hgramu (s - 2) i (by omega) hi,
          hgramu i 0 hi hs, if_neg (show ¬ (i + 1 = 0) by omega), smul_zero, sub_zero]
        by_cases h1 : i + 1 = s
        · rw [if_pos h1, if_pos (show s - 2 + 1 = i by omega)]
        · rw [if_neg h1, if_neg (show ¬ (s - 2 + 1 = i) by omega)]
      · intro _
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          hgramu 0 1 hs (by omega), if_pos rfl, smul_eq_mul, mul_one, sub_self]
      · intro h
        omega

/-- G5 GABRIEL SPLITTING. A form with a nonzero left-radical vector has
a `J_k(0)` summand. Strong induction on `finrank F V` generalizing `V`. If `L ∩ R ∋ x ≠ 0`, the
line `F x` is a `J_1(0)` summand with any complement (`Submodule.exists_isCompl`). If some
right-radical `r` and left-radical `l` have `b r l ≠ 0`, use G2. Otherwise G3 gives the setup,
`finrank G < finrank V` because `d > 0`, the induction hypothesis on `b.restrict G` (when it is
degenerate) supplies the case hypothesis, and G4 finishes. -/
lemma split_degenerate {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (b : LinearMap.BilinForm F V) (x₀ : V) (hx₀ : x₀ ≠ 0) (hrad : ∀ y, b x₀ y = 0) :
    JSummand b := by
  suffices H : ∀ n, ∀ (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      finrank F V = n → ∀ (b : LinearMap.BilinForm F V) (x₀ : V), x₀ ≠ 0 →
      (∀ y, b x₀ y = 0) → JSummand b from H _ V rfl b x₀ hx₀ hrad
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn b x₀ hx₀ hrad
  by_cases hLR : ∃ x, x ≠ 0 ∧ (∀ y, b x y = 0) ∧ ∀ y, b y x = 0
  · obtain ⟨x, hx, hxL, hxR⟩ := hLR
    exact r1p1_J1 b x hx hxL hxR
  have hLR' : ∀ x, (∀ y, b x y = 0) → (∀ y, b y x = 0) → x = 0 :=
    fun x h1 h2 => by_contra fun hx => hLR ⟨x, hx, h1, h2⟩
  by_cases h2 : ∃ r l, (∀ x, b x r = 0) ∧ (∀ y, b l y = 0) ∧ b r l ≠ 0
  · obtain ⟨r, l, hr, hl, hrl⟩ := h2
    exact split_J2 b r l hr hl hrl
  have hno2 : ∀ r l, (∀ x, b x r = 0) → (∀ y, b l y = 0) → b r l = 0 :=
    fun r l hr hl => by_contra fun h => h2 ⟨r, l, hr, hl, h⟩
  obtain ⟨d, e, f, G, hd, he, heL, hLe, hfe, hff, hG, hcompl⟩ :=
    gabriel_setup b hLR' x₀ hx₀ hrad
  refine gabriel_chain b hLR' hno2 d e f G hd he heL hLe hfe hff hG hcompl ?_
  by_cases hGnd : ∀ x : G, (∀ y : G, (b.restrict G) x y = 0) → x = 0
  · exact Or.inl hGnd
  · right
    obtain ⟨x, hx⟩ := not_forall.1 hGnd
    obtain ⟨hxrad, hx0⟩ := Classical.not_imp.1 hx
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    have hpos : 0 < finrank F (Submodule.span F (Set.range e ∪ Set.range f)) := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      refine ⟨⟨e ⟨0, hd⟩, Submodule.subset_span (Or.inl ⟨⟨0, hd⟩, rfl⟩)⟩, ?_⟩
      intro h
      exact he.ne_zero ⟨0, hd⟩ (congrArg Subtype.val h)
    have hlt : finrank F G < n := by omega
    exact ih _ hlt G rfl (b.restrict G) x hx0 hxrad

/-! ### Nondegenerate scaffolding, cyclic pieces, the `p ≠ p*` pieces -/

/-- (N1) A left-nondegenerate form on a finite-dimensional
space is nondegenerate on both sides (`Nondegenerate.ofSeparatingLeft`), so `x ↦ b x ·` and
`x ↦ b · x` are isomorphisms onto the dual (`toDual`), and `s` is the first composed with the
inverse of the second: `b y x = b x (s y)`. In matrices `s = A⁻¹ Aᵀ` (compare T5). -/
lemma exists_asymmetry {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (b : LinearMap.BilinForm F V) (hnd : ∀ x, (∀ y, b x y = 0) → x = 0) :
    ∃ s : V ≃ₗ[F] V, ∀ x y, b y x = b x (s y) := by
  have hN : b.Nondegenerate := LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft hnd
  have hN' : b.flip.Nondegenerate := hN.flip
  refine ⟨(b.toDual hN).trans (b.flip.toDual hN').symm, fun x y => ?_⟩
  have h1 := LinearMap.BilinForm.apply_toDual_symm_apply (B := b.flip) (hB := hN')
    (b.toDual hN y) x
  rw [LinearMap.BilinForm.flip_apply, LinearMap.BilinForm.toDual_def] at h1
  rw [LinearEquiv.trans_apply]
  exact h1.symm

/-- (N2, Szechtman Lemma 4.2) For the asymmetry `s` and an
`s`-invariant `U`, `s` maps `U` onto `U` (injective on a finite-dimensional space), and `hs`
turns `b u' w = 0` into `b w (s u') = 0`, so the left and right orthogonals of `U` agree. With
`b` nondegenerate on `U`, T4 gives `IsCompl U (b.orthogonal U)`, orthogonal on both sides. -/
lemma split_invariant {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (b : LinearMap.BilinForm F V) (s : V ≃ₗ[F] V) (hs : ∀ x y, b y x = b x (s y))
    (U : Submodule F V) (hU : ∀ x ∈ U, s x ∈ U)
    (hnd : ∀ x ∈ U, (∀ y ∈ U, b x y = 0) → x = 0) :
    IsCompl U (b.orthogonal U) ∧
      ∀ u ∈ U, ∀ w ∈ b.orthogonal U, b u w = 0 ∧ b w u = 0 := by
  have hsurj : ∀ u ∈ U, ∃ u' ∈ U, s u' = u := by
    let g : U →ₗ[F] U := (s : V →ₗ[F] V).restrict hU
    have hg : Function.Injective g := by
      intro a c h
      have h' : s a = s c := by simpa [g] using congrArg Subtype.val h
      exact Subtype.ext (s.injective h')
    have hgs : Function.Surjective g := LinearMap.injective_iff_surjective.1 hg
    intro u hu
    obtain ⟨⟨u', hu'⟩, h⟩ := hgs ⟨u, hu⟩
    exact ⟨u', hu', by simpa [g] using congrArg Subtype.val h⟩
  have key : ∀ w, (∀ n ∈ U, b n w = 0) → ∀ u ∈ U, b w u = 0 := by
    intro w hw u hu
    obtain ⟨u', hu', rfl⟩ := hsurj u hu
    rw [← hs]
    exact hw u' hu'
  refine ⟨isCompl_orthogonal_of_sepRight b U fun x hx hx' => hnd x hx (key x hx'), ?_⟩
  intro u hu w hw
  have hw' : ∀ n ∈ U, b n w = 0 := fun n hn => (LinearMap.BilinForm.mem_orthogonal_iff.1 hw) n hn
  exact ⟨hw' u hu, key w hw' u hu⟩

/-! Helpers for cyclic subspaces, adjoints and primary components. -/

/-- An invariant subspace is invariant under every polynomial in the map. -/
lemma r1p2_aeval_mem {V : Type} [AddCommGroup V] [Module F V] (τ : Module.End F V)
    (W : Submodule F V) (hW : ∀ x ∈ W, τ x ∈ W) (f : F[X]) : ∀ x ∈ W, aeval τ f x ∈ W := by
  have hpow : ∀ m : ℕ, ∀ y ∈ W, (τ ^ m) y ∈ W := by
    intro m
    induction m with
    | zero => intro y hy; simpa using hy
    | succ m ih => intro y hy; rw [pow_succ', Module.End.mul_apply]; exact hW _ (ih y hy)
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x hx
    rw [map_add, LinearMap.add_apply]
    exact W.add_mem (hp x hx) (hq x hx)
  | monomial n c =>
    intro x hx
    rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact W.smul_mem c (hpow n x hx)

/-- Polynomials in a restricted map act on the subspace as the original polynomials. -/
lemma r1p2_aeval_restrict {V : Type} [AddCommGroup V] [Module F V] (τ : Module.End F V)
    (U : Submodule F V) (hinv : ∀ x ∈ U, τ x ∈ U) (f : F[X]) (x : U) :
    ((aeval (τ.restrict hinv) f x : U) : V) = aeval τ f (x : V) := by
  have hpow : ∀ m : ℕ, ∀ y : U, ((((τ.restrict hinv) ^ m) y : U) : V) = (τ ^ m) (y : V) := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply,
        LinearMap.coe_restrict_apply, ih]
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq, map_add,
      LinearMap.add_apply]
  | monomial n c =>
    rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, Submodule.coe_smul,
      hpow, aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]

/-- The cyclic subspace `F[τ] v`. -/
def r1p2_cyc {V : Type} [AddCommGroup V] [Module F V] (τ : Module.End F V) (v : V) :
    Submodule F V where
  carrier := {x | ∃ f : F[X], x = aeval τ f v}
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, by rw [map_add, LinearMap.add_apply]⟩
  zero_mem' := ⟨0, by rw [map_zero, LinearMap.zero_apply]⟩
  smul_mem' := by
    rintro c _ ⟨f, rfl⟩
    exact ⟨c • f, by rw [map_smul, LinearMap.smul_apply]⟩

lemma r1p2_mem_cyc {V : Type} [AddCommGroup V] [Module F V] (τ : Module.End F V) (v x : V) :
    x ∈ r1p2_cyc τ v ↔ ∃ f : F[X], x = aeval τ f v := Iff.rfl

lemma r1p2_cyc_inv {V : Type} [AddCommGroup V] [Module F V] (τ : Module.End F V) (v : V) :
    ∀ x ∈ r1p2_cyc τ v, τ x ∈ r1p2_cyc τ v := by
  rintro _ ⟨f, rfl⟩
  exact ⟨X * f, by rw [map_mul, aeval_X, Module.End.mul_apply]⟩

lemma r1p2_self_mem_cyc {V : Type} [AddCommGroup V] [Module F V] (τ : Module.End F V) (v : V) :
    v ∈ r1p2_cyc τ v :=
  ⟨1, by rw [map_one, Module.End.one_apply]⟩

/-- N3 CYCLIC PIECES. If `τ` is an isometry and `U = F[τ] v`, then `τ`
restricts to `U`, the vectors `τ^i v` for `i < finrank U` form a basis of `U` (the first
dependent power closes up an invariant subspace containing `v`), and T3 (`hasAnti_of_krylov`)
gives an anti-isometry of `b` restricted to `U`. -/
lemma hasAnti_cyclic {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (b : LinearMap.BilinForm F V) (τ : Module.End F V) (hτ : ∀ x y, b (τ x) (τ y) = b x y)
    (v : V) (U : Submodule F V) (hU : ∀ x, x ∈ U ↔ ∃ f : F[X], x = aeval τ f v) :
    HasAnti (b.restrict U) := by
  have hinv : ∀ x ∈ U, τ x ∈ U := by
    intro x hx
    obtain ⟨f, rfl⟩ := (hU x).1 hx
    exact (hU _).2 ⟨X * f, by rw [map_mul, aeval_X, Module.End.mul_apply]⟩
  have hvU : v ∈ U := (hU v).2 ⟨1, by rw [map_one, Module.End.one_apply]⟩
  set τU : Module.End F U := τ.restrict hinv with hτUdef
  have hτU : ∀ x y : U, (b.restrict U) (τU x) (τU y) = (b.restrict U) x y := by
    intro x y
    simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, τU,
      LinearMap.coe_restrict_apply]
    exact hτ x y
  set k := finrank F U with hk
  set v' : U := ⟨v, hvU⟩ with hv'
  let fam : Fin k → U := fun i => (τU ^ (i : ℕ)) v'
  have hspan : ⊤ ≤ Submodule.span F (Set.range fam) := by
    rintro x -
    obtain ⟨f, hf⟩ := (hU x.1).1 x.2
    have hx : x = aeval τU f v' := by
      apply Subtype.ext
      rw [r1p2_aeval_restrict τ U hinv f v', hf]
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have : Subsingleton U := Module.finrank_zero_iff.1 hk0
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _
    · have hχ : (LinearMap.charpoly τU).natDegree = k := LinearMap.charpoly_natDegree τU
      have hχ1 : LinearMap.charpoly τU ≠ 1 := by
        intro h1
        rw [h1, natDegree_one] at hχ
        omega
      have hmod : (f %ₘ LinearMap.charpoly τU).natDegree < k := by
        rw [← hχ]
        exact natDegree_modByMonic_lt f (LinearMap.charpoly_monic τU) hχ1
      rw [hx, LinearMap.aeval_eq_aeval_mod_charpoly, aeval_eq_sum_range' hmod,
        LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun i hi => ?_
      rw [LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩)
  let B := basisOfTopLeSpanOfCardEqFinrank fam hspan (by rw [Fintype.card_fin])
  exact hasAnti_of_krylov (b.restrict U) τU hτU k B v'
    (fun i => congrFun (coe_basisOfTopLeSpanOfCardEqFinrank fam hspan _) i)

/-- The asymmetry is an isometry. -/
lemma r1p2_iso {V : Type} [AddCommGroup V] [Module F V] (b : LinearMap.BilinForm F V)
    (s : V ≃ₗ[F] V) (hs : ∀ x y, b y x = b x (s y)) (x y : V) : b (s x) (s y) = b x y := by
  rw [← hs (s x) y, ← hs y x]

/-- Its inverse is an isometry too. -/
lemma r1p2_iso_symm {V : Type} [AddCommGroup V] [Module F V] (b : LinearMap.BilinForm F V)
    (s : V ≃ₗ[F] V) (hs : ∀ x y, b y x = b x (s y)) (x y : V) :
    b (s.symm x) (s.symm y) = b x y := by
  rw [← r1p2_iso b s hs, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Moving a polynomial across the form: if `b (a x) y = b x (a' y)`, the same holds for
`f(a)` and `f(a')`. -/
lemma r1p2_adj_gen {V : Type} [AddCommGroup V] [Module F V] (b : LinearMap.BilinForm F V)
    (a a' : Module.End F V) (h : ∀ x y, b (a x) y = b x (a' y)) (f : F[X]) (x y : V) :
    b (aeval a f x) y = b x (aeval a' f y) := by
  have hpow : ∀ m : ℕ, ∀ x y : V, b ((a ^ m) x) y = b x ((a' ^ m) y) := by
    intro m
    induction m with
    | zero => intro x y; simp
    | succ m ih =>
      intro x y
      rw [pow_succ', Module.End.mul_apply, h, ih, pow_succ, Module.End.mul_apply]
  induction f using Polynomial.induction_on' generalizing x y with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
      map_add, hp, hq]
  | monomial n c =>
    rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, aeval_monomial,
      Module.End.mul_apply, Module.algebraMap_end_apply, map_smul, LinearMap.smul_apply,
      map_smul, hpow]

lemma r1p2_adj {V : Type} [AddCommGroup V] [Module F V] (b : LinearMap.BilinForm F V)
    (s : V ≃ₗ[F] V) (hs : ∀ x y, b y x = b x (s y)) (f : F[X]) (x y : V) :
    b (aeval (s : V →ₗ[F] V) f x) y = b x (aeval (s.symm : V →ₗ[F] V) f y) := by
  refine r1p2_adj_gen b _ _ (fun x y => ?_) f x y
  simp only [LinearEquiv.coe_coe]
  conv_lhs => rw [← s.apply_symm_apply y]
  exact r1p2_iso b s hs x (s.symm y)

lemma r1p2_adj' {V : Type} [AddCommGroup V] [Module F V] (b : LinearMap.BilinForm F V)
    (s : V ≃ₗ[F] V) (hs : ∀ x y, b y x = b x (s y)) (f : F[X]) (x y : V) :
    b (aeval (s.symm : V →ₗ[F] V) f x) y = b x (aeval (s : V →ₗ[F] V) f y) := by
  refine r1p2_adj_gen b _ _ (fun x y => ?_) f x y
  simp only [LinearEquiv.coe_coe]
  conv_lhs => rw [← s.symm_apply_apply y]
  exact r1p2_iso_symm b s hs x (s y)

/-- Right nondegeneracy comes for free. -/
lemma r1p2_right_nd {V : Type} [AddCommGroup V] [Module F V] (b : LinearMap.BilinForm F V)
    (hnd : ∀ x, (∀ y, b x y = 0) → x = 0) (s : V ≃ₗ[F] V) (hs : ∀ x y, b y x = b x (s y))
    (z : V) (hz : ∀ x, b x z = 0) : z = 0 := by
  apply hnd z
  intro y
  rw [← s.apply_symm_apply y, ← hs z (s.symm y)]
  exact hz _

/-- An `s`-invariant subspace of a finite-dimensional space is `s⁻¹`-invariant. -/
lemma r1p2_symm_mem {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (s : V ≃ₗ[F] V) (U : Submodule F V) (hU : ∀ x ∈ U, s x ∈ U) : ∀ u ∈ U, s.symm u ∈ U := by
  let g : U →ₗ[F] U := (s : V →ₗ[F] V).restrict hU
  have hg : Function.Injective g := by
    intro a c h
    have h' : s a = s c := by simpa [g] using congrArg Subtype.val h
    exact Subtype.ext (s.injective h')
  have hgs : Function.Surjective g := LinearMap.injective_iff_surjective.1 hg
  intro u hu
  obtain ⟨⟨u', hu'⟩, h⟩ := hgs ⟨u, hu⟩
  have h2 : s u' = u := by simpa [g] using congrArg Subtype.val h
  rw [← h2, LinearEquiv.symm_apply_apply]
  exact hu'

/-- The left radical of an `s`-invariant subspace is stable under polynomials in `s` and in
`s⁻¹`. -/
lemma r1p2_rad {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (b : LinearMap.BilinForm F V) (s : V ≃ₗ[F] V) (hs : ∀ x y, b y x = b x (s y))
    (U : Submodule F V) (hU : ∀ x ∈ U, s x ∈ U) (y : V) (hy : y ∈ U)
    (hyL : ∀ u ∈ U, b y u = 0) :
    (∀ t : F[X], aeval (s : V →ₗ[F] V) t y ∈ U ∧
      ∀ u ∈ U, b (aeval (s : V →ₗ[F] V) t y) u = 0) ∧
    (∀ t : F[X], aeval (s.symm : V →ₗ[F] V) t y ∈ U ∧
      ∀ u ∈ U, b (aeval (s.symm : V →ₗ[F] V) t y) u = 0) := by
  have hU' : ∀ x ∈ U, (s : V →ₗ[F] V) x ∈ U := fun x hx => hU x hx
  have hU'' : ∀ x ∈ U, (s.symm : V →ₗ[F] V) x ∈ U := fun x hx => r1p2_symm_mem s U hU x hx
  refine ⟨fun t => ⟨r1p2_aeval_mem _ U hU' t y hy, fun u hu => ?_⟩,
    fun t => ⟨r1p2_aeval_mem _ U hU'' t y hy, fun u hu => ?_⟩⟩
  · rw [r1p2_adj b s hs]
    exact hyL _ (r1p2_aeval_mem _ U hU'' t u hu)
  · rw [r1p2_adj' b s hs]
    exact hyL _ (r1p2_aeval_mem _ U hU' t u hu)

/-- The socle trick: if `p` is irreducible, `p(τ)^k x = 0` and `g(τ) x ≠ 0`, then
`p(τ)^(k-1) h(τ) x` is a polynomial in `τ` applied to `g(τ) x`. -/
lemma r1p2_socle {V : Type} [AddCommGroup V] [Module F V] (τ : Module.End F V) (p : F[X])
    (hp : Irreducible p) (k : ℕ) (x : V) (hx : aeval τ (p ^ k) x = 0) (g h : F[X])
    (hy : aeval τ g x ≠ 0) :
    ∃ t : F[X], aeval τ t (aeval τ g x) = aeval τ (p ^ (k - 1) * h) x := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hy
    rw [map_zero, LinearMap.zero_apply]
  obtain ⟨j, g', hndvd, rfl⟩ := WfDvdMonoid.max_power_factor hg0 hp
  have hj : j < k := by
    by_contra hjk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hjk)
    apply hy
    rw [show p ^ (k + i) * g' = p ^ i * g' * p ^ k by ring, map_mul, Module.End.mul_apply, hx,
      map_zero]
  have hcop : IsCoprime g' (p ^ k) := ((hp.coprime_iff_not_dvd).2 hndvd).symm.pow_right
  obtain ⟨a, c, hac⟩ := hcop
  refine ⟨a * p ^ (k - 1 - j) * h, ?_⟩
  rw [← Module.End.mul_apply, ← map_mul]
  have hp' : p ^ (k - 1) = p ^ (k - 1 - j) * p ^ j := by
    rw [← pow_add]
    congr 1
    omega
  have key : a * p ^ (k - 1 - j) * h * (p ^ j * g') =
      p ^ (k - 1) * h - p ^ (k - 1) * h * c * p ^ k := by
    rw [hp']
    linear_combination (p ^ (k - 1 - j) * p ^ j * h) * hac
  rw [key, map_sub, LinearMap.sub_apply, map_mul (aeval τ) _ (p ^ k), Module.End.mul_apply, hx,
    map_zero, sub_zero]

/-- `aeval a (reflect N f) = a ^ N * aeval a⁻¹ f` for `natDegree f ≤ N`, with `a` invertible in
the (noncommutative) endomorphism ring. -/
lemma r1p2_reflect {V : Type} [AddCommGroup V] [Module F V] (a a' : Module.End F V)
    (h1 : a * a' = 1) (h2 : a' * a = 1) (N : ℕ) (f : F[X]) (hf : f.natDegree ≤ N) :
    aeval a (reflect N f) = a ^ N * aeval a' f := by
  refine induction_with_natDegree_le (fun f => aeval a (reflect N f) = a ^ N * aeval a' f) N
    ?_ ?_ ?_ f hf
  · simp
  · intro n r _ hnN
    rw [reflect_C_mul_X_pow, revAt_le hnN]
    simp only [map_mul, aeval_C, map_pow, aeval_X]
    have hc : Commute a a' := by rw [Commute, SemiconjBy, h1, h2]
    have hpow : a ^ n * a' ^ n = 1 := by rw [← hc.mul_pow, h1, one_pow]
    calc algebraMap F (Module.End F V) r * a ^ (N - n)
        = algebraMap F (Module.End F V) r * (a ^ (N - n) * (a ^ n * a' ^ n)) := by
          rw [hpow, mul_one]
      _ = a ^ N * (algebraMap F (Module.End F V) r * a' ^ n) := by
          rw [← mul_assoc (a ^ (N - n)), ← pow_add, Nat.sub_add_cancel hnN, Algebra.left_comm]
  · intro f g _ _ hf hg
    rw [reflect_add, map_add, hf, hg, map_add, mul_add]

/-- `p.reverse ^ k` evaluated at `s` is `s ^ N` times `p ^ k` evaluated at `s⁻¹`. -/
lemma r1p2_rev_pow {V : Type} [AddCommGroup V] [Module F V] (s : V ≃ₗ[F] V) (p : F[X])
    (k : ℕ) :
    aeval (s : V →ₗ[F] V) (p.reverse ^ k) =
      (s : V →ₗ[F] V) ^ (p ^ k).natDegree * aeval (s.symm : V →ₗ[F] V) (p ^ k) := by
  have hrev : p.reverse ^ k = (p ^ k).reverse := by
    induction k with
    | zero => rw [pow_zero, pow_zero, ← C_1, reverse_C]
    | succ k ih => rw [pow_succ, pow_succ, reverse_mul_of_domain, ih]
  have h1 : (s : V →ₗ[F] V) * (s.symm : V →ₗ[F] V) = 1 := by
    ext x
    simp
  have h2 : (s.symm : V →ₗ[F] V) * (s : V →ₗ[F] V) = 1 := by
    ext x
    simp
  rw [hrev]
  exact r1p2_reflect _ _ h1 h2 _ _ le_rfl

/-- Powers of an injective map are injective. -/
lemma r1p2_pow_inj {V : Type} [AddCommGroup V] [Module F V] (s : V ≃ₗ[F] V) (n : ℕ) (u : V)
    (h : ((s : V →ₗ[F] V) ^ n) u = 0) : u = 0 := by
  induction n generalizing u with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply] at h
    have := ih _ h
    simpa using this

/-- N4 PRIMARY DATA. Take a monic irreducible factor `p` of `minpoly F s`
and its multiplicity `k` (`p ≠ X` since `s` is invertible). Some `v` has order exactly `p^k`
(`v = m'(s) x` with `m = p^k m'`). For `z ≠ 0` killed by `p(s)^k` pick `y` with `b z y ≠ 0`
and split `y` along `ker p*(s)^k ⊕ ker m''(s)` (`m = p*^k m''`, coprime kernels): the second
part pairs to `0` with `z`, because `b (r(s) x) y = b x (r(s⁻¹) y)` and `m(s⁻¹) = 0`
(the adjoint `s⁻¹` of `s` has the same minimal polynomial), so the first part is the `w`.
Here `p*` is `p.reverse` up to a unit (`Polynomial.eval₂_reverse_mul_pow`). -/
lemma exists_primary {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (b : LinearMap.BilinForm F V) (hnd : ∀ x, (∀ y, b x y = 0) → x = 0)
    (s : V ≃ₗ[F] V) (hs : ∀ x y, b y x = b x (s y)) (hV : 0 < finrank F V) :
    ∃ (p : F[X]) (k : ℕ), Irreducible p ∧ p.coeff 0 ≠ 0 ∧ 0 < k ∧
      (∃ v, aeval (s : V →ₗ[F] V) (p ^ k) v = 0 ∧ aeval (s : V →ₗ[F] V) (p ^ (k - 1)) v ≠ 0) ∧
      ∀ z, aeval (s : V →ₗ[F] V) (p ^ k) z = 0 → z ≠ 0 →
        ∃ w, aeval (s : V →ₗ[F] V) (p.reverse ^ k) w = 0 ∧ b z w ≠ 0 := by
  have hNT : Nontrivial V := Module.nontrivial_of_finrank_pos hV
  have hint : IsIntegral F (s : V →ₗ[F] V) := LinearMap.isIntegral _
  have hm0 : minpoly F (s : V →ₗ[F] V) ≠ 0 := minpoly.ne_zero hint
  have hmu : ¬ IsUnit (minpoly F (s : V →ₗ[F] V)) := minpoly.not_isUnit F _
  obtain ⟨p, hp, hpm⟩ := WfDvdMonoid.exists_irreducible_factor hmu hm0
  obtain ⟨k, m', hndvd, hmk⟩ := WfDvdMonoid.max_power_factor hm0 hp
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      rw [h0, pow_zero, one_mul] at hmk
      exact hndvd (hmk ▸ hpm)
    · exact h0
  have hinj : Function.Injective (s : V →ₗ[F] V) := fun a c h => s.injective h
  have hp0 : p.coeff 0 ≠ 0 := by
    intro h0
    have hX : X ∣ minpoly F (s : V →ₗ[F] V) := (X_dvd_iff.2 h0).trans hpm
    exact LinearMap.minpoly_coeff_zero_of_injective hinj (X_dvd_iff.1 hX)
  have hm'0 : m' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hmk
    exact hm0 hmk
  have hne : aeval (s : V →ₗ[F] V) (p ^ (k - 1) * m') ≠ 0 := by
    intro h0
    have hdvd : minpoly F (s : V →ₗ[F] V) ∣ p ^ (k - 1) * m' := minpoly.dvd F _ h0
    rw [hmk] at hdvd
    have h3 : p ^ (k - 1) * m' * p ∣ p ^ (k - 1) * m' * 1 := by
      rw [mul_one]
      convert hdvd using 1
      rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hk]
    have h4 : p ^ (k - 1) * m' ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm'0
    exact hp.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left h4).1 h3))
  obtain ⟨x, hx⟩ : ∃ x, aeval (s : V →ₗ[F] V) (p ^ (k - 1) * m') x ≠ 0 := by
    by_contra! hcon
    exact hne (LinearMap.ext hcon)
  refine ⟨p, k, hp, hp0, hk, ⟨aeval (s : V →ₗ[F] V) m' x, ?_, ?_⟩, ?_⟩
  · rw [← Module.End.mul_apply, ← map_mul, ← hmk, minpoly.aeval, LinearMap.zero_apply]
  · rw [← Module.End.mul_apply, ← map_mul]
    exact hx
  · intro z hz hz0
    obtain ⟨y, hy⟩ : ∃ y, b z y ≠ 0 := by
      by_contra! hcon
      exact hz0 (hnd z hcon)
    have hmσ' : aeval (s.symm : V →ₗ[F] V) (minpoly F (s : V →ₗ[F] V)) = 0 := by
      apply LinearMap.ext
      intro u
      rw [LinearMap.zero_apply]
      apply r1p2_right_nd b hnd s hs
      intro x'
      rw [← r1p2_adj b s hs, minpoly.aeval, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
    have hcop : IsCoprime (p ^ k) m' := ((hp.coprime_iff_not_dvd).2 hndvd).pow_left
    have hsup := Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime
      (s.symm : V →ₗ[F] V) hcop
    have hy' : y ∈ LinearMap.ker (aeval (s.symm : V →ₗ[F] V) (p ^ k)) ⊔
        LinearMap.ker (aeval (s.symm : V →ₗ[F] V) m') := by
      rw [hsup, ← hmk, hmσ', LinearMap.ker_zero]
      exact Submodule.mem_top
    obtain ⟨w, hw, y'', hy'', hwy⟩ := Submodule.mem_sup.1 hy'
    rw [LinearMap.mem_ker] at hw hy''
    refine ⟨w, ?_, ?_⟩
    · rw [r1p2_rev_pow s p k, Module.End.mul_apply, hw, map_zero]
    · have hz'' : b z y'' = 0 := by
        obtain ⟨a, c, hac⟩ := hcop
        have hac' : p ^ k * a + c * m' = 1 := by linear_combination hac
        have h5 := congrArg (fun f => aeval (s.symm : V →ₗ[F] V) f y'') hac'
        simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, hy'', map_zero,
          add_zero, map_one, Module.End.one_apply] at h5
        rw [← h5, ← r1p2_adj b s hs, hz, map_zero, LinearMap.zero_apply]
      rw [← hwy, map_add, hz'', add_zero] at hy
      exact hy

/-- N5 CASE B, A CYCLIC PIECE WITH A NONZERO TOP PAIRING. If `x` is killed by
`p(s)^k` and `b x (p(s)^(k-1) h(s) x) ≠ 0`, then `x` has order exactly `p^k` and `U = F[s] x`
is nondegenerate: its radical is an `s`-submodule of `F[X] ⧸ (p^k)`, so if nonzero it contains
the socle `p(s)^(k-1) F[s] x`, in particular `p(s)^(k-1) h(s) x`, against the hypothesis
(left and right radicals of an invariant subspace agree). N3 with `τ = s` gives the
anti-isometry. No self-reciprocity is needed. -/
lemma piece_cyclic {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (b : LinearMap.BilinForm F V) (hnd : ∀ x, (∀ y, b x y = 0) → x = 0)
    (s : V ≃ₗ[F] V) (hs : ∀ x y, b y x = b x (s y))
    (p : F[X]) (k : ℕ) (hp : Irreducible p) (hp0 : p.coeff 0 ≠ 0) (hk : 0 < k)
    (x : V) (hx : aeval (s : V →ₗ[F] V) (p ^ k) x = 0) (h : F[X])
    (hxh : b x (aeval (s : V →ₗ[F] V) (p ^ (k - 1) * h) x) ≠ 0) :
    GoodPiece b s := by
  have hUs : ∀ y ∈ r1p2_cyc (s : V →ₗ[F] V) x, s y ∈ r1p2_cyc (s : V →ₗ[F] V) x :=
    fun y hy => r1p2_cyc_inv _ x y hy
  have hxU : x ∈ r1p2_cyc (s : V →ₗ[F] V) x := r1p2_self_mem_cyc _ x
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hxh
    rw [map_zero, LinearMap.zero_apply]
  refine ⟨r1p2_cyc (s : V →ₗ[F] V) x, ?_, hUs, ?_, ?_⟩
  · intro hbot
    apply hx0
    have h1 := hxU
    rw [hbot] at h1
    exact (Submodule.mem_bot F).1 h1
  · intro y hy hyL
    by_contra hy0
    obtain ⟨g, rfl⟩ := hy
    obtain ⟨t, ht⟩ := r1p2_socle _ p hp k x hx g h hy0
    have hrad := (r1p2_rad b s hs _ hUs _ ⟨g, rfl⟩ hyL).1 t
    rw [ht] at hrad
    apply hxh
    rw [hs]
    exact hrad.2 _ (hUs x hxU)
  · exact hasAnti_cyclic b _ (fun x₁ x₂ => r1p2_iso b s hs x₁ x₂) x _ (fun y => Iff.rfl)

/-- N6 CASE A, `p` NOT SELF-RECIPROCAL. Put `z = p(s)^(k-1) v ≠ 0` and take
`w` from the primary data with `b z w ≠ 0`; then `p*(s)^(k-1) w ≠ 0`, so `w` has order
`p*^k`, and `U = F[s] (v + w) = F[s] v ⊕ F[s] w` (CRT, `p^k` and `p*^k` coprime). A nonzero
radical of `U` would contain a nonzero vector killed by `p` or by `p*`, that is
`p^(k-1) h v` or `p*^(k-1) h' w` with `h`, `h'` units mod `p`, `p*`; both pair nontrivially with
`U` (from `b z w ≠ 0`). N3 with `τ = s` and cyclic vector `v + w` gives the anti-isometry. -/
lemma piece_hyperbolic {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (b : LinearMap.BilinForm F V) (hnd : ∀ x, (∀ y, b x y = 0) → x = 0)
    (s : V ≃ₗ[F] V) (hs : ∀ x y, b y x = b x (s y))
    (p : F[X]) (k : ℕ) (hp : Irreducible p) (hp0 : p.coeff 0 ≠ 0) (hk : 0 < k)
    (hpp : ¬ Associated p p.reverse)
    (v : V) (hv : aeval (s : V →ₗ[F] V) (p ^ k) v = 0)
    (hv' : aeval (s : V →ₗ[F] V) (p ^ (k - 1)) v ≠ 0)
    (hF3 : ∀ z, aeval (s : V →ₗ[F] V) (p ^ k) z = 0 → z ≠ 0 →
      ∃ w, aeval (s : V →ₗ[F] V) (p.reverse ^ k) w = 0 ∧ b z w ≠ 0) :
    GoodPiece b s := by
  have hp0' : p ≠ 0 := hp.ne_zero
  have hpq : IsCoprime p p.reverse := by
    rw [hp.coprime_iff_not_dvd]
    rintro ⟨r, hr⟩
    apply hpp
    have hq0 : p.reverse ≠ 0 := by
      rw [Ne, reverse_eq_zero]
      exact hp0'
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hr
      exact hq0 hr
    have hdeg : p.reverse.natDegree = p.natDegree + r.natDegree := by
      rw [hr, natDegree_mul hp0' hr0]
    have hle := reverse_natDegree_le p
    have hr' : r.natDegree = 0 := by omega
    have hru : IsUnit r := by
      rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hr0, hr']
      rfl
    exact ⟨hru.unit, by rw [IsUnit.unit_spec]; exact hr.symm⟩
  obtain ⟨a, c, hac⟩ := (IsCoprime.pow hpq : IsCoprime (p ^ k) (p.reverse ^ k))
  have hz : aeval (s : V →ₗ[F] V) (p ^ k) (aeval (s : V →ₗ[F] V) (p ^ (k - 1)) v) = 0 := by
    rw [← Module.End.mul_apply, ← map_mul, show p ^ k * p ^ (k - 1) = p ^ (k - 1) * p ^ k by ring,
      map_mul, Module.End.mul_apply, hv, map_zero]
  obtain ⟨w, hw, hzw⟩ := hF3 _ hz hv'
  have hw' : aeval (s.symm : V →ₗ[F] V) (p ^ k) w = 0 := by
    have h6 := hw
    rw [r1p2_rev_pow s p k, Module.End.mul_apply] at h6
    exact r1p2_pow_inj s _ _ h6
  have hUs : ∀ y ∈ r1p2_cyc (s : V →ₗ[F] V) (v + w), s y ∈ r1p2_cyc (s : V →ₗ[F] V) (v + w) :=
    fun y hy => r1p2_cyc_inv _ _ y hy
  have hvU : v ∈ r1p2_cyc (s : V →ₗ[F] V) (v + w) := by
    refine ⟨c * p.reverse ^ k, ?_⟩
    have h7 := congrArg (fun f => aeval (s : V →ₗ[F] V) f v) hac
    simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, hv, map_zero,
      zero_add, map_one, Module.End.one_apply] at h7
    rw [map_add, map_mul, Module.End.mul_apply, Module.End.mul_apply, hw, map_zero, add_zero, h7]
  have hwU : w ∈ r1p2_cyc (s : V →ₗ[F] V) (v + w) := by
    refine ⟨a * p ^ k, ?_⟩
    have h7 := congrArg (fun f => aeval (s : V →ₗ[F] V) f w) hac
    simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, hw, map_zero,
      add_zero, map_one, Module.End.one_apply] at h7
    rw [map_add, map_mul, Module.End.mul_apply, Module.End.mul_apply, hv, map_zero, zero_add, h7]
  have hv0 : v ≠ 0 := by
    rintro rfl
    apply hv'
    rw [map_zero]
  refine ⟨r1p2_cyc (s : V →ₗ[F] V) (v + w), ?_, hUs, ?_, ?_⟩
  · intro hbot
    apply hv0
    have h1 := hvU
    rw [hbot] at h1
    exact (Submodule.mem_bot F).1 h1
  · intro y hy hyL
    by_contra hy0
    have hyU := hy
    obtain ⟨f, hf⟩ := hy
    have hrad := r1p2_rad b s hs _ hUs _ hyU hyL
    have hdec : aeval (s : V →ₗ[F] V) (a * p ^ k) y +
        aeval (s : V →ₗ[F] V) (c * p.reverse ^ k) y = y := by
      have h8 := congrArg (fun g => aeval (s : V →ₗ[F] V) g y) hac
      simpa only [map_add, LinearMap.add_apply, map_one, Module.End.one_apply] using h8
    have hyp : aeval (s : V →ₗ[F] V) (c * p.reverse ^ k) y =
        aeval (s : V →ₗ[F] V) (c * p.reverse ^ k * f) v := by
      have h9 : aeval (s : V →ₗ[F] V) (c * p.reverse ^ k * f) w = 0 := by
        rw [show c * p.reverse ^ k * f = c * f * p.reverse ^ k by ring, map_mul,
          Module.End.mul_apply, hw, map_zero]
      rw [hf, ← Module.End.mul_apply, ← map_mul, map_add, h9, add_zero]
    have hyq : aeval (s : V →ₗ[F] V) (a * p ^ k) y =
        aeval (s : V →ₗ[F] V) (a * p ^ k * f) w := by
      have h9 : aeval (s : V →ₗ[F] V) (a * p ^ k * f) v = 0 := by
        rw [show a * p ^ k * f = a * f * p ^ k by ring, map_mul, Module.End.mul_apply, hv,
          map_zero]
      rw [hf, ← Module.End.mul_apply, ← map_mul, map_add, h9, zero_add]
    by_cases hp_ne : aeval (s : V →ₗ[F] V) (c * p.reverse ^ k) y = 0
    · have hyq0 : aeval (s : V →ₗ[F] V) (a * p ^ k * f) w ≠ 0 := by
        rw [← hyq]
        intro h0
        apply hy0
        rw [← hdec, h0, hp_ne, add_zero]
      have hinv1 : ∀ u ∈ r1p2_cyc (s.symm : V →ₗ[F] V) w,
          s.symm u ∈ r1p2_cyc (s.symm : V →ₗ[F] V) w :=
        fun u hu => r1p2_cyc_inv _ _ u hu
      have hinv2 : ∀ u ∈ r1p2_cyc (s.symm : V →ₗ[F] V) w,
          (s : V →ₗ[F] V) u ∈ r1p2_cyc (s.symm : V →ₗ[F] V) w := by
        intro u hu
        have h11 := r1p2_symm_mem s.symm _ hinv1 u hu
        simpa using h11
      obtain ⟨g₃, hg₃⟩ := r1p2_aeval_mem _ _ hinv2 (a * p ^ k * f) w (r1p2_self_mem_cyc _ w)
      rw [hg₃] at hyq0
      obtain ⟨t, ht⟩ := r1p2_socle (s.symm : V →ₗ[F] V) p hp k w hw' g₃ 1 hyq0
      have hrad2 := (r1p2_rad b s hs _ hUs _ (hrad.1 (a * p ^ k)).1
        (hrad.1 (a * p ^ k)).2).2 t
      rw [hyq, hg₃, ht, mul_one] at hrad2
      apply hzw
      rw [r1p2_adj b s hs, hs]
      exact hrad2.2 _ (hUs v hvU)
    · rw [hyp] at hp_ne
      obtain ⟨t, ht⟩ := r1p2_socle (s : V →ₗ[F] V) p hp k v hv (c * p.reverse ^ k * f) 1 hp_ne
      have h10 := (hrad.1 (t * (c * p.reverse ^ k))).2 w hwU
      rw [map_mul, Module.End.mul_apply, hyp, ht, mul_one] at h10
      exact hzw h10
  · exact hasAnti_cyclic b _ (fun x₁ x₂ => r1p2_iso b s hs x₁ x₂) (v + w) _ (fun y => Iff.rfl)

/-! ### The hard self-reciprocal pieces (twisted bar map) -/

/-! Helpers for the twisted bar map. -/

/-- An invertible endomorphism of a finite-dimensional space has its inverse as a polynomial in
it: Cayley-Hamilton and `charpoly.coeff 0 ≠ 0` (it is `± det`). -/
lemma r1p3_inv_poly {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (s : V ≃ₗ[F] V) : ∃ q : F[X], aeval (s : V →ₗ[F] V) q = (s.symm : V →ₗ[F] V) := by
  set σ : Module.End F V := (s : V →ₗ[F] V) with hσ
  set c := LinearMap.charpoly σ with hc
  have hc0 : c.coeff 0 ≠ 0 := by
    intro h
    have h1 := LinearMap.det_eq_sign_charpoly_coeff σ
    rw [← hc, h, mul_zero] at h1
    exact (LinearEquiv.isUnit_det' s).ne_zero h1
  refine ⟨C (-(c.coeff 0)⁻¹) * divX c, ?_⟩
  have key : σ * aeval σ (divX c) + algebraMap F _ (c.coeff 0) = 0 := by
    have := congrArg (aeval σ) (X_mul_divX_add c)
    rw [map_add, map_mul, aeval_X, aeval_C, hc, LinearMap.aeval_self_charpoly] at this
    exact this
  have h1 : σ * aeval σ (C (-(c.coeff 0)⁻¹) * divX c) = 1 := by
    rw [map_mul, aeval_C, ← mul_assoc, ← Algebra.commutes, mul_assoc,
      eq_neg_of_add_eq_zero_left key, mul_neg, ← map_mul]
    simp [hc0]
  have h2 : (s.symm : V →ₗ[F] V) * σ = 1 := by
    ext x
    simp [σ]
  calc aeval σ (C (-(c.coeff 0)⁻¹) * divX c)
      = ((s.symm : V →ₗ[F] V) * σ) * aeval σ (C (-(c.coeff 0)⁻¹) * divX c) := by
        rw [h2, one_mul]
    _ = (s.symm : V →ₗ[F] V) := by rw [mul_assoc, h1, mul_one]

/-- Polynomial adjoints: if `b (σ x) y = b x (τ y)` then `b (f(σ) x) y = b x (f(τ) y)`. -/
lemma r1p3_adj {V : Type} [AddCommGroup V] [Module F V] (b : LinearMap.BilinForm F V)
    (σ τ : Module.End F V) (h : ∀ x y, b (σ x) y = b x (τ y)) (f : F[X]) (x y : V) :
    b (aeval σ f x) y = b x (aeval τ f y) := by
  have hp : ∀ n : ℕ, ∀ x y, b ((σ ^ n) x) y = b x ((τ ^ n) y) := by
    intro n
    induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      rw [pow_succ, Module.End.mul_apply, ih, h, pow_succ', Module.End.mul_apply]
  induction f using Polynomial.induction_on' with
  | add p q hp' hq' => simp only [map_add, LinearMap.add_apply, hp', hq']
  | monomial n a =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      map_smul, LinearMap.smul_apply, hp]

/-- Ideals of `F[X]` containing `p^k` (`p` irreducible) are `(p^j)` with `j ≤ k`. -/
lemma r1p3_ideal (p : F[X]) (hp : Irreducible p) (k : ℕ) (I : Ideal F[X]) (hI : p ^ k ∈ I) :
    ∃ j ≤ k, p ^ j ∈ I ∧ ∀ r ∈ I, p ^ j ∣ r := by
  obtain ⟨g, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
  rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hI
  obtain ⟨j, hj, hgj⟩ := (dvd_prime_pow hp.prime k).1 hI
  refine ⟨j, hj, ?_, ?_⟩
  · rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton]
    exact hgj.dvd
  · intro r hr
    rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hr
    exact hgj.symm.dvd.trans hr

/-- The annihilator ideal of a vector under `σ`. -/
def r1p3_annI {V : Type} [AddCommGroup V] [Module F V] (σ : Module.End F V) (x : V) :
    Ideal F[X] where
  carrier := {f | aeval σ f x = 0}
  add_mem' := by
    intro a c ha hc
    simp only [Set.mem_ofPred_eq, map_add, LinearMap.add_apply] at *
    rw [ha, hc, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, Module.End.mul_apply] at *
    rw [ha, map_zero]

/-- If `p^k x = 0` and `p^(k-1) x ≠ 0` then the annihilator of `x` is `(p^k)`. -/
lemma r1p3_ann_dvd {V : Type} [AddCommGroup V] [Module F V] (σ : Module.End F V) (p : F[X])
    (hp : Irreducible p) (k : ℕ) (hk : 0 < k) (x : V) (hx : aeval σ (p ^ k) x = 0)
    (hx' : aeval σ (p ^ (k - 1)) x ≠ 0) (f : F[X]) (hf : aeval σ f x = 0) : p ^ k ∣ f := by
  obtain ⟨j, hj, hjI, hdvd⟩ := r1p3_ideal p hp k (r1p3_annI σ x) hx
  have hjk : j = k := by
    by_contra hne
    apply hx'
    have h1 : p ^ (k - 1) = p ^ (k - 1 - j) * p ^ j := by
      rw [← pow_add]
      congr 1
      omega
    have hjI' : aeval σ (p ^ j) x = 0 := hjI
    rw [h1, map_mul, Module.End.mul_apply, hjI', map_zero]
  subst hjk
  exact hdvd f hf

/-- Socle generation in a cyclic `p`-primary module: if `p^k x = 0` and `g x ≠ 0` then
`a g x = p^(k-1) x` for some `a`. -/
lemma r1p3_socle {V : Type} [AddCommGroup V] [Module F V] (σ : Module.End F V) (p : F[X])
    (hp : Irreducible p) (k : ℕ) (hk : 0 < k) (x : V) (hx : aeval σ (p ^ k) x = 0) (g : F[X])
    (hg : aeval σ g x ≠ 0) : ∃ a : F[X], aeval σ (a * g) x = aeval σ (p ^ (k - 1)) x := by
  obtain ⟨j, hj, hjI, hdvd⟩ := r1p3_ideal p hp k (Ideal.span {g, p ^ k})
    (Ideal.subset_span (by simp))
  have hjk : j ≠ k := by
    rintro rfl
    apply hg
    obtain ⟨c, hc⟩ := hdvd g (Ideal.subset_span (by simp))
    rw [hc, mul_comm, map_mul, Module.End.mul_apply, hx, map_zero]
  have hmem : p ^ (k - 1) ∈ Ideal.span {g, p ^ k} := by
    have h1 : p ^ (k - 1) = p ^ (k - 1 - j) * p ^ j := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1]
    exact Ideal.mul_mem_left _ _ hjI
  obtain ⟨a, c, hac⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨a, ?_⟩
  rw [← hac, map_add, LinearMap.add_apply, map_mul (aeval σ) c, Module.End.mul_apply, hx,
    map_zero, add_zero]

/-- Nondegeneracy of `(r, t) ↦ b a ((r t)(σ) c)` modulo `p^k`. -/
lemma r1p3_rad_dvd {V : Type} [AddCommGroup V] [Module F V] (b : LinearMap.BilinForm F V)
    (σ : Module.End F V) (p : F[X]) (hp : Irreducible p) (k : ℕ) (hk : 0 < k) (a c : V)
    (hc : aeval σ (p ^ k) c = 0) (hac : b a (aeval σ (p ^ (k - 1)) c) ≠ 0) (r : F[X])
    (hr : ∀ t, b a (aeval σ (r * t) c) = 0) : p ^ k ∣ r := by
  let I : Ideal F[X] :=
    { carrier := {r | ∀ t, b a (aeval σ (r * t) c) = 0}
      add_mem' := by
        intro r₁ r₂ h₁ h₂ t
        simp only [Set.mem_ofPred_eq] at h₁ h₂
        rw [add_mul, map_add, LinearMap.add_apply, map_add, h₁, h₂, add_zero]
      zero_mem' := by
        intro t
        simp
      smul_mem' := by
        intro c' r₁ h₁ t
        simp only [Set.mem_ofPred_eq] at h₁
        simp only [smul_eq_mul]
        rw [mul_comm c' r₁, mul_assoc]
        exact h₁ _ }
  have hkI : p ^ k ∈ I := by
    intro t
    rw [mul_comm, map_mul, Module.End.mul_apply, hc, map_zero, map_zero]
  obtain ⟨j, hj, hjI, hdvd⟩ := r1p3_ideal p hp k I hkI
  have hjk : j = k := by
    by_contra hne
    apply hac
    have h1 : p ^ (k - 1) = p ^ j * p ^ (k - 1 - j) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1]
    exact hjI _
  subst hjk
  exact hdvd r hr

/-- `σ^N f(τ) = (reflect N f)(σ)` for `τ = σ⁻¹`. -/
lemma r1p3_rev {V : Type} [AddCommGroup V] [Module F V] (σ τ : Module.End F V)
    (h1 : σ * τ = 1) (h2 : τ * σ = 1) (N : ℕ) (f : F[X]) (hf : f.natDegree ≤ N) :
    σ ^ N * aeval τ f = aeval σ (reflect N f) := by
  have hc : Commute σ τ := by rw [Commute, SemiconjBy, h1, h2]
  refine Polynomial.induction_with_natDegree_le
    (fun f => σ ^ N * aeval τ f = aeval σ (reflect N f)) N ?_ ?_ ?_ f hf
  · simp
  · intro n r _ hn
    rw [reflect_C_mul_X_pow, revAt_le hn, map_mul, map_mul, aeval_C, aeval_C, map_pow, map_pow,
      aeval_X, aeval_X, ← mul_assoc, ← Algebra.commutes, mul_assoc]
    congr 1
    have : σ ^ N = σ ^ (N - n) * σ ^ n := by
      rw [← pow_add]
      congr 1
      omega
    rw [this, mul_assoc, ← hc.mul_pow, h1, one_pow, mul_one]
  · intro f g _ _ hf' hg'
    rw [map_add, mul_add, hf', hg', reflect_add, map_add]

/-- If `T` commutes with `S` and `T v = S v`, then `f(T) v = f(S) v`. -/
lemma r1p3_aeval_congr {V : Type} [AddCommGroup V] [Module F V] (T S : Module.End F V)
    (hc : Commute T S) (v : V) (h : T v = S v) (f : F[X]) : aeval T f v = aeval S f v := by
  have hp : ∀ n : ℕ, (T ^ n) v = (S ^ n) v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, ← Module.End.mul_apply, (hc.pow_right n).eq,
        Module.End.mul_apply, h, ← Module.End.mul_apply, ← pow_succ]
  induction f using Polynomial.induction_on' with
  | add p q hp' hq' => simp only [map_add, LinearMap.add_apply, hp', hq']
  | monomial n a => simp only [aeval_monomial, Module.End.mul_apply, hp]

/-- Equal classes modulo the annihilator of `x` give equal values at `x`. -/
lemma r1p3_aeval_eq {V : Type} [AddCommGroup V] [Module F V] (σ : Module.End F V) (x : V)
    (P P' : F[X])
    (h : Ideal.Quotient.mk (r1p3_annI σ x) P = Ideal.Quotient.mk (r1p3_annI σ x) P') :
    aeval σ P x = aeval σ P' x := by
  rw [Ideal.Quotient.eq] at h
  have h' : aeval σ (P - P') x = 0 := h
  rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at h'

/-- Equal values at `x` give equal classes modulo the annihilator of `x`. -/
lemma r1p3_mk_eq {V : Type} [AddCommGroup V] [Module F V] (σ : Module.End F V) (x : V)
    (P P' : F[X]) (h : aeval σ P x = aeval σ P' x) :
    Ideal.Quotient.mk (r1p3_annI σ x) P = Ideal.Quotient.mk (r1p3_annI σ x) P' := by
  rw [Ideal.Quotient.eq]
  show aeval σ (P - P') x = 0
  rw [map_sub, LinearMap.sub_apply, h, sub_self]

/-- C1 TWISTED BAR MAP. Let `U = F[s] v ⊕ F[s] w` (direct, `hfree`) with both
annihilators closed under `f ↦ f(s⁻¹)` (`hbarv`, `hbarw`), and `u` with
`b v (u r (s) w) = b v (s (r(s⁻¹) w))` for all `r` and `u(s) u(s⁻¹) w = w`. Then
`φ (f(s) v + g(s) w) = f(s⁻¹) v + u(s) g(s⁻¹) w` is a well-defined involution of `U` with
`b (φ x) (φ y) = b y x`: the `v v` terms agree by commutativity, the `w w` terms by
`u(s) u(s⁻¹) w = w`, and the cross terms by `b w (R v) = b v (R̄ s w)` plus the defining
identity of `u` (extended to `s⁻¹`-terms with `hbarw`). -/
lemma hasAnti_twisted {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (b : LinearMap.BilinForm F V) (s : V ≃ₗ[F] V) (hs : ∀ x y, b y x = b x (s y))
    (v w : V) (u : F[X]) (U : Submodule F V)
    (hU : ∀ x, x ∈ U ↔
      ∃ f g : F[X], x = aeval (s : V →ₗ[F] V) f v + aeval (s : V →ₗ[F] V) g w)
    (hfree : ∀ f g : F[X], aeval (s : V →ₗ[F] V) f v + aeval (s : V →ₗ[F] V) g w = 0 →
      aeval (s : V →ₗ[F] V) f v = 0 ∧ aeval (s : V →ₗ[F] V) g w = 0)
    (hbarv : ∀ f : F[X], aeval (s : V →ₗ[F] V) f v = 0 → aeval (s.symm : V →ₗ[F] V) f v = 0)
    (hbarw : ∀ f : F[X], aeval (s : V →ₗ[F] V) f w = 0 → aeval (s.symm : V →ₗ[F] V) f w = 0)
    (hu : ∀ r : F[X], b v (aeval (s : V →ₗ[F] V) (u * r) w) =
      b v (s (aeval (s.symm : V →ₗ[F] V) r w)))
    (huu : aeval (s : V →ₗ[F] V) u (aeval (s.symm : V →ₗ[F] V) u w) = w) :
    HasAnti (b.restrict U) := by
  classical
  set σ : Module.End F V := (s : V →ₗ[F] V) with hσ
  obtain ⟨q, hq⟩ := r1p3_inv_poly s
  rw [← hσ] at hq
  have hσq : σ * aeval σ q = 1 := by
    rw [hq]
    ext x
    simp [σ]
  have hbar : ∀ f : F[X], aeval (s.symm : V →ₗ[F] V) f = aeval σ (f.comp q) := by
    intro f
    rw [aeval_comp, hq]
  have hmul : ∀ (A B : F[X]) (x : V), aeval σ (A * B) x = aeval σ A (aeval σ B x) := by
    intro A B x
    rw [map_mul, Module.End.mul_apply]
  have hcomm : ∀ (A B : F[X]) (x : V), aeval σ A (aeval σ B x) = aeval σ B (aeval σ A x) := by
    intro A B x
    rw [← hmul, mul_comm, hmul]
  have hsX : ∀ x : V, s x = aeval σ (X : F[X]) x := by
    intro x
    rw [aeval_X]
    rfl
  have hiso : ∀ a c, b (s a) (s c) = b a c := fun a c => by rw [← hs (s a) c, ← hs c a]
  have hadj1 : ∀ x y, b (σ x) y = b x (aeval σ q y) := by
    intro x y
    rw [hq]
    show b (s x) y = b x (s.symm y)
    conv_lhs => rw [← s.apply_symm_apply y]
    exact hiso x (s.symm y)
  have hadj2 : ∀ x y, b (aeval σ q x) y = b x (σ y) := by
    intro x y
    rw [hq]
    show b (s.symm x) y = b x (s y)
    rw [← hiso (s.symm x) y, s.apply_symm_apply]
  have hadj : ∀ (f : F[X]) x y, b (aeval σ f x) y = b x (aeval σ (f.comp q) y) := by
    intro f x y
    rw [r1p3_adj b σ (aeval σ q) hadj1 f x y, aeval_comp]
  have hadj' : ∀ (f : F[X]) x y, b (aeval σ (f.comp q) x) y = b x (aeval σ f y) := by
    intro f x y
    rw [aeval_comp, r1p3_adj b (aeval σ q) σ hadj2 f x y]
  have hXq1 : aeval σ (X * q - 1) = 0 := by
    rw [map_sub, map_mul, aeval_X, hσq, map_one, sub_self]
  have hdbl : ∀ x, (∀ f : F[X], aeval σ f x = 0 → aeval (s.symm : V →ₗ[F] V) f x = 0) →
      ∀ f : F[X], aeval σ ((f.comp q).comp q) x = aeval σ f x := by
    intro x hx f
    have h1 : aeval σ ((X * q - 1).comp q) x = 0 := by
      rw [← hbar]
      apply hx
      rw [hXq1, LinearMap.zero_apply]
    rw [sub_comp, mul_comp, X_comp, one_comp, map_sub, map_mul, map_one, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.one_apply, sub_eq_zero] at h1
    have h2 : aeval σ (q.comp q) x = σ x := by
      have h3 := congrArg σ h1
      rwa [← Module.End.mul_apply σ (aeval σ q), hσq, Module.End.one_apply] at h3
    have hc : Commute (aeval σ (q.comp q)) σ := by
      have h4 := (Commute.all (q.comp q) X).map (aeval σ)
      rwa [aeval_X] at h4
    rw [comp_assoc, aeval_comp]
    exact r1p3_aeval_congr _ _ hc x h2 f
  have hvv := hdbl v hbarv
  have hww := hdbl w hbarw
  have hbarv' : ∀ f : F[X], aeval σ f v = 0 → aeval σ (f.comp q) v = 0 := fun f h => by
    rw [← hbar]
    exact hbarv f h
  have hbarw' : ∀ f : F[X], aeval σ f w = 0 → aeval σ (f.comp q) w = 0 := fun f h => by
    rw [← hbar]
    exact hbarw f h
  have huu' : aeval σ (u * u.comp q) w = w := by
    rw [hmul, ← hbar]
    exact huu
  have hu' : ∀ r : F[X], b v (aeval σ (u * r) w) = b v (aeval σ (X * r.comp q) w) := by
    intro r
    rw [hu, hbar, hmul, aeval_X]
    rfl
  have ev : ∀ h : F[X], Ideal.Quotient.mk (r1p3_annI σ v) ((h.comp q).comp q) =
      Ideal.Quotient.mk (r1p3_annI σ v) h := fun h => r1p3_mk_eq σ v _ _ (hvv h)
  have ew : ∀ h : F[X], Ideal.Quotient.mk (r1p3_annI σ w) ((h.comp q).comp q) =
      Ideal.Quotient.mk (r1p3_annI σ w) h := fun h => r1p3_mk_eq σ w _ _ (hww h)
  have eu : Ideal.Quotient.mk (r1p3_annI σ w) u * Ideal.Quotient.mk (r1p3_annI σ w) (u.comp q)
      = 1 := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (r1p3_annI σ w))]
    exact r1p3_mk_eq σ w _ _ (by rw [huu', map_one, Module.End.one_apply])
  have eX : ∀ x : V, Ideal.Quotient.mk (r1p3_annI σ x) X * Ideal.Quotient.mk (r1p3_annI σ x) q
      = 1 := by
    intro x
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (r1p3_annI σ x))]
    refine r1p3_mk_eq σ x _ _ ?_
    rw [map_mul, aeval_X, hσq, map_one]
  have Hvv : ∀ f f' : F[X], b (aeval σ (f.comp q) v) (aeval σ (f'.comp q) v) =
      b (aeval σ f' v) (aeval σ f v) := by
    intro f f'
    rw [hadj' f, hadj f', hcomm]
  have Hww : ∀ g g' : F[X], b (aeval σ (u * g.comp q) w) (aeval σ (u * g'.comp q) w) =
      b (aeval σ g' w) (aeval σ g w) := by
    intro g g'
    rw [hadj, hadj g', ← hmul, ← hmul]
    congr 1
    apply r1p3_aeval_eq
    simp only [mul_comp, map_mul]
    linear_combination (Ideal.Quotient.mk (r1p3_annI σ w) (g'.comp q) *
      Ideal.Quotient.mk (r1p3_annI σ w) (u.comp q) * Ideal.Quotient.mk (r1p3_annI σ w) u) * ew g +
      (Ideal.Quotient.mk (r1p3_annI σ w) (g'.comp q) * Ideal.Quotient.mk (r1p3_annI σ w) g) * eu
  have H3 : ∀ f g' : F[X], b (aeval σ (f.comp q) v) (aeval σ (u * g'.comp q) w) =
      b (aeval σ g' w) (aeval σ f v) := by
    intro f g'
    rw [hadj' f, ← hmul, show f * (u * g'.comp q) = u * (f * g'.comp q) by ring, hu',
      hs (aeval σ f v) (aeval σ g' w), hsX, hadj f, ← hmul, ← hmul]
    congr 1
    apply r1p3_aeval_eq
    simp only [mul_comp, map_mul]
    linear_combination (Ideal.Quotient.mk (r1p3_annI σ w) X *
      Ideal.Quotient.mk (r1p3_annI σ w) (f.comp q)) * ew g'
  have H4 : ∀ g f' : F[X], b (aeval σ (u * g.comp q) w) (aeval σ (f'.comp q) v) =
      b (aeval σ f' v) (aeval σ g w) := by
    intro g f'
    rw [hs (aeval σ (f'.comp q) v) (aeval σ (u * g.comp q) w), hsX, hadj' f', ← hmul, ← hmul,
      show f' * X * (u * g.comp q) = u * (X * f' * g.comp q) by ring, hu', hadj f', ← hmul]
    congr 1
    apply r1p3_aeval_eq
    simp only [mul_comp, X_comp, map_mul]
    linear_combination (Ideal.Quotient.mk (r1p3_annI σ w) (f'.comp q) *
      Ideal.Quotient.mk (r1p3_annI σ w) X * Ideal.Quotient.mk (r1p3_annI σ w) q) * ew g +
      (Ideal.Quotient.mk (r1p3_annI σ w) (f'.comp q) * Ideal.Quotient.mk (r1p3_annI σ w) g) * eX w
  let Ψ : F[X] × F[X] →ₗ[F] V :=
    { toFun := fun z => aeval σ z.1 v + aeval σ z.2 w
      map_add' := by
        intro z z'
        simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
        abel
      map_smul' := by
        intro c z
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
          RingHom.id_apply, smul_add] }
  let L : F[X] × F[X] →ₗ[F] F[X] × F[X] :=
    { toFun := fun z => (z.1.comp q, u * z.2.comp q)
      map_add' := by
        intro z z'
        simp only [Prod.fst_add, Prod.snd_add, add_comp, mul_add, Prod.mk_add_mk]
      map_smul' := by
        intro c z
        simp only [Prod.smul_fst, Prod.smul_snd, smul_comp, RingHom.id_apply, Prod.smul_mk,
          mul_smul_comm] }
  have hker : ∀ z, Ψ z = 0 → Ψ (L z) = 0 := by
    rintro ⟨f, g⟩ hz
    obtain ⟨h1, h2⟩ := hfree f g hz
    show aeval σ (f.comp q) v + aeval σ (u * g.comp q) w = 0
    rw [hbarv' f h1, hmul, hbarw' g h2, map_zero, add_zero]
  have hLL : ∀ z, Ψ (L (L z)) = Ψ z := by
    rintro ⟨f, g⟩
    show aeval σ ((f.comp q).comp q) v + aeval σ (u * (u * g.comp q).comp q) w =
      aeval σ f v + aeval σ g w
    rw [hvv f]
    congr 1
    apply r1p3_aeval_eq
    simp only [mul_comp, map_mul]
    linear_combination (Ideal.Quotient.mk (r1p3_annI σ w) u *
      Ideal.Quotient.mk (r1p3_annI σ w) (u.comp q)) * ew g +
      Ideal.Quotient.mk (r1p3_annI σ w) g * eu
  have hform : ∀ z z', b (Ψ (L z)) (Ψ (L z')) = b (Ψ z') (Ψ z) := by
    rintro ⟨f, g⟩ ⟨f', g'⟩
    show b (aeval σ (f.comp q) v + aeval σ (u * g.comp q) w)
        (aeval σ (f'.comp q) v + aeval σ (u * g'.comp q) w) =
      b (aeval σ f' v + aeval σ g' w) (aeval σ f v + aeval σ g w)
    simp only [map_add, LinearMap.add_apply]
    rw [Hvv, Hww, H3, H4]
    ring
  have hUeq : U = LinearMap.range Ψ := by
    ext x
    rw [hU, LinearMap.mem_range]
    constructor
    · rintro ⟨f, g, rfl⟩
      exact ⟨(f, g), rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z.1, z.2, rfl⟩
  subst hUeq
  obtain ⟨g₀, hg₀⟩ := Ψ.rangeRestrict.exists_rightInverse_of_surjective Ψ.range_rangeRestrict
  let φ : LinearMap.range Ψ →ₗ[F] LinearMap.range Ψ := Ψ.rangeRestrict ∘ₗ L ∘ₗ g₀
  have hφ : ∀ z, φ (Ψ.rangeRestrict z) = Ψ.rangeRestrict (L z) := by
    intro z
    apply Subtype.ext
    have h1 : Ψ (g₀ (Ψ.rangeRestrict z)) = Ψ z :=
      congrArg Subtype.val (LinearMap.congr_fun hg₀ (Ψ.rangeRestrict z))
    have h2 : Ψ (g₀ (Ψ.rangeRestrict z) - z) = 0 := by rw [map_sub, h1, sub_self]
    have h3 := hker _ h2
    rw [map_sub, map_sub, sub_eq_zero] at h3
    exact h3
  have hinv : Function.Involutive φ := by
    intro x
    obtain ⟨z, rfl⟩ := Ψ.surjective_rangeRestrict x
    rw [hφ, hφ]
    apply Subtype.ext
    exact hLL z
  refine ⟨LinearEquiv.ofInvolutive φ hinv, fun x y => ?_⟩
  obtain ⟨z, rfl⟩ := Ψ.surjective_rangeRestrict x
  obtain ⟨z', rfl⟩ := Ψ.surjective_rangeRestrict y
  simp only [LinearEquiv.coe_ofInvolutive, hφ, LinearMap.BilinForm.restrict_apply,
    LinearMap.domRestrict_apply]
  exact hform z z'

/-- Shared setup for the asymmetry `s`: `s⁻¹ = q(s)` and the polynomial adjoints
`b (f(s) x) y = b x (f(s⁻¹) y)` and `b (f(s⁻¹) x) y = b x (f(s) y)`. -/
lemma r1p3_setup {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (b : LinearMap.BilinForm F V) (s : V ≃ₗ[F] V) (hs : ∀ x y, b y x = b x (s y)) :
    ∃ q : F[X], aeval (s : V →ₗ[F] V) q = (s.symm : V →ₗ[F] V) ∧
      (∀ (f : F[X]) x y, b (aeval (s : V →ₗ[F] V) f x) y =
        b x (aeval (s : V →ₗ[F] V) (f.comp q) y)) ∧
      (∀ (f : F[X]) x y, b (aeval (s : V →ₗ[F] V) (f.comp q) x) y =
        b x (aeval (s : V →ₗ[F] V) f y)) := by
  obtain ⟨q, hq⟩ := r1p3_inv_poly s
  have hiso : ∀ a c, b (s a) (s c) = b a c := fun a c => by rw [← hs (s a) c, ← hs c a]
  have hadj1 : ∀ x y, b ((s : V →ₗ[F] V) x) y = b x (aeval (s : V →ₗ[F] V) q y) := by
    intro x y
    rw [hq]
    show b (s x) y = b x (s.symm y)
    conv_lhs => rw [← s.apply_symm_apply y]
    exact hiso x (s.symm y)
  have hadj2 : ∀ x y, b (aeval (s : V →ₗ[F] V) q x) y = b x ((s : V →ₗ[F] V) y) := by
    intro x y
    rw [hq]
    show b (s.symm x) y = b x (s y)
    rw [← hiso (s.symm x) y, s.apply_symm_apply]
  refine ⟨q, hq, fun f x y => ?_, fun f x y => ?_⟩
  · rw [r1p3_adj b _ _ hadj1 f x y, aeval_comp]
  · rw [aeval_comp, r1p3_adj b _ _ hadj2 f x y]

/-- C2 THE TWIST. With `μ r = b v (r(s) w)`, `p` self-reciprocal and
`μ (p^(k-1)) ≠ 0`, the pairing `(r, t) ↦ μ (r t)` on `R = F[X] ⧸ (p^k)` is nondegenerate (every
nonzero `r` is `p^j` times a unit, `j < k`), and `r ↦ b v (s (r(s⁻¹) w))` is well defined on
`R` (`p^k(s⁻¹)` is a unit times `s^(-dk) p^k(s)`). So some `u` has `μ (u r) = μ (X r̄)` for all
`r`, and `μ (u ū t) = μ (t)` for all `t` gives `u ū = 1` in `R`, hence
`u(s) u(s⁻¹) w = w`. -/
lemma twisted_unit {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (b : LinearMap.BilinForm F V) (s : V ≃ₗ[F] V) (hs : ∀ x y, b y x = b x (s y))
    (p : F[X]) (k : ℕ) (hp : Irreducible p) (hp0 : p.coeff 0 ≠ 0) (hk : 0 < k)
    (hpp : Associated p p.reverse) (v w : V)
    (hv : aeval (s : V →ₗ[F] V) (p ^ k) v = 0) (hw : aeval (s : V →ₗ[F] V) (p ^ k) w = 0)
    (hvw : b v (aeval (s : V →ₗ[F] V) (p ^ (k - 1)) w) ≠ 0) :
    ∃ u : F[X], (∀ r : F[X], b v (aeval (s : V →ₗ[F] V) (u * r) w) =
        b v (s (aeval (s.symm : V →ₗ[F] V) r w))) ∧
      aeval (s : V →ₗ[F] V) u (aeval (s.symm : V →ₗ[F] V) u w) = w := by
  classical
  obtain ⟨q, hq, hadj, hadj'⟩ := r1p3_setup b s hs
  set σ : Module.End F V := (s : V →ₗ[F] V) with hσ
  have hbar : ∀ f : F[X], aeval (s.symm : V →ₗ[F] V) f = aeval σ (f.comp q) := by
    intro f
    rw [aeval_comp, hq]
  have hmul : ∀ (A B : F[X]) (x : V), aeval σ (A * B) x = aeval σ A (aeval σ B x) := by
    intro A B x
    rw [map_mul, Module.End.mul_apply]
  have hsX : ∀ x : V, s x = aeval σ (X : F[X]) x := by
    intro x
    rw [aeval_X]
    rfl
  have hν : ∀ t : F[X], b v (s (aeval (s.symm : V →ₗ[F] V) t w)) = b w (aeval σ t v) := by
    intro t
    rw [← hs, hbar, hadj']
  have hnd : ∀ r : F[X], (∀ t, b v (aeval σ (r * t) w) = 0) → p ^ k ∣ r :=
    fun r hr => r1p3_rad_dvd b σ p hp k hk v w hw hvw r hr
  have hkv : ∀ r : F[X], p ^ k ∣ r → aeval σ r v = 0 := by
    rintro r ⟨c, rfl⟩
    rw [mul_comm, hmul, hv, map_zero]
  have hkw : ∀ r : F[X], p ^ k ∣ r → aeval σ r w = 0 := by
    rintro r ⟨c, rfl⟩
    rw [mul_comm, hmul, hw, map_zero]
  let ev : F[X] →ₗ[F] V :=
    { toFun := fun t => aeval σ t w
      map_add' := fun t t' => by simp only [map_add, LinearMap.add_apply]
      map_smul' := fun c t => by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  let Y := LinearMap.range ev
  let Λ : F[X] →ₗ[F] Module.Dual F Y :=
    { toFun := fun u => (b v) ∘ₗ (aeval σ u) ∘ₗ Y.subtype
      map_add' := fun u u' => by
        ext y
        simp [map_add]
      map_smul' := fun c u => by
        ext y
        simp [map_smul] }
  have hΛ : ∀ (u t : F[X]), Λ u (ev.rangeRestrict t) = b v (aeval σ (u * t) w) := by
    intro u t
    show b v (aeval σ u (aeval σ t w)) = _
    rw [hmul]
  have hco : (LinearMap.range Λ).dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_dualCoannihilator] at hy
    obtain ⟨t, rfl⟩ := ev.surjective_rangeRestrict y
    have h1 : ∀ u, b v (aeval σ (t * u) w) = 0 := by
      intro u
      have h2 := hy (Λ u) (LinearMap.mem_range_self Λ u)
      rwa [hΛ, mul_comm] at h2
    have h2 := hkw t (hnd t h1)
    rw [Submodule.mem_bot]
    exact Subtype.ext h2
  have htop : LinearMap.range Λ = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range Λ), hco,
      Submodule.dualAnnihilator_bot]
  obtain ⟨g₀, hg₀⟩ := ev.rangeRestrict.exists_rightInverse_of_surjective ev.range_rangeRestrict
  let νL : F[X] →ₗ[F] F :=
    { toFun := fun t => b w (aeval σ t v)
      map_add' := fun t t' => by simp only [map_add, LinearMap.add_apply]
      map_smul' := fun c t => by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul] }
  have hker : ∀ t, aeval σ t w = 0 → νL t = 0 := by
    intro t ht
    have h1 : ∀ u, b v (aeval σ (t * u) w) = 0 := by
      intro u
      rw [mul_comm, hmul, ht, map_zero, map_zero]
    show b w (aeval σ t v) = 0
    rw [hkv t (hnd t h1), map_zero]
  have hνt : ∀ t, νL (g₀ (ev.rangeRestrict t)) = νL t := by
    intro t
    have h1 : ev (g₀ (ev.rangeRestrict t)) = ev t :=
      congrArg Subtype.val (LinearMap.congr_fun hg₀ (ev.rangeRestrict t))
    have h2 : aeval σ (g₀ (ev.rangeRestrict t) - t) w = 0 := by
      show ev (g₀ (ev.rangeRestrict t) - t) = 0
      rw [map_sub, h1, sub_self]
    have h3 := hker _ h2
    rwa [map_sub, sub_eq_zero] at h3
  obtain ⟨u, hu⟩ := LinearMap.mem_range.1
    (show νL ∘ₗ g₀ ∈ LinearMap.range Λ by rw [htop]; exact Submodule.mem_top)
  have hu1 : ∀ r : F[X], b v (aeval σ (u * r) w) = b w (aeval σ r v) := by
    intro r
    rw [← hΛ, hu]
    exact hνt r
  refine ⟨u, fun r => by rw [hu1, hν], ?_⟩
  have hμ : ∀ t : F[X], b v (aeval σ ((u * u.comp q - 1) * t) w) = 0 := by
    intro t
    have e1 : b v (aeval σ (u * u.comp q * t) w) = b v (aeval σ t w) := by
      rw [mul_assoc, hu1, hmul, ← hadj, hs (aeval σ t v) (aeval σ u w), hsX, hadj t,
        ← hmul (t.comp q) X, ← hmul (t.comp q * X) u,
        show t.comp q * X * u = u * (X * t.comp q) by ring, hu1, hmul X, ← hsX, ← hs, hadj']
    rw [sub_mul, one_mul, map_sub, LinearMap.sub_apply, map_sub, e1, sub_self]
  have h1 := hkw _ (hnd _ hμ)
  rw [map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, hmul,
    ← hbar] at h1
  exact h1

/-- C3 CASE C, ALL TOP SELF-PAIRINGS VANISH. `p` is self-reciprocal and
`b x (p(s)^(k-1) h(s) x) = 0` for every `x` killed by `p(s)^k` and every `h`. From the primary
data, `w = s^(-d(k-1)) w'` (with `w'` paired against `p(s)^(k-1) v`) has
`b v (p(s)^(k-1) w) ≠ 0`. Then (DSZ-free, report ct-lit III Case C): `F[s] v ∩ F[s] w = 0`
(a common socle vector would make `b v (p^(k-1) w) = 0`), `U = F[s] v ⊕ F[s] w` is
nondegenerate (a radical socle vector `p^(k-1)(α v + β w)` is killed first in `β`, then in `α`,
by pairing with `F[s] v` and `F[s] w`), both annihilators are `(p^k)` and closed under
`f ↦ f(s⁻¹)`, C2 gives `u`, and C1 gives the anti-isometry. -/
lemma piece_twisted {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (b : LinearMap.BilinForm F V) (hnd : ∀ x, (∀ y, b x y = 0) → x = 0)
    (s : V ≃ₗ[F] V) (hs : ∀ x y, b y x = b x (s y))
    (p : F[X]) (k : ℕ) (hp : Irreducible p) (hp0 : p.coeff 0 ≠ 0) (hk : 0 < k)
    (hpp : Associated p p.reverse)
    (v : V) (hv : aeval (s : V →ₗ[F] V) (p ^ k) v = 0)
    (hv' : aeval (s : V →ₗ[F] V) (p ^ (k - 1)) v ≠ 0)
    (hF3 : ∀ z, aeval (s : V →ₗ[F] V) (p ^ k) z = 0 → z ≠ 0 →
      ∃ w, aeval (s : V →ₗ[F] V) (p.reverse ^ k) w = 0 ∧ b z w ≠ 0)
    (hC : ∀ x, aeval (s : V →ₗ[F] V) (p ^ k) x = 0 →
      ∀ h : F[X], b x (aeval (s : V →ₗ[F] V) (p ^ (k - 1) * h) x) = 0) :
    GoodPiece b s := by
  classical
  obtain ⟨q, hq, hadj, hadj'⟩ := r1p3_setup b s hs
  set σ : Module.End F V := (s : V →ₗ[F] V) with hσ
  have hbar : ∀ f : F[X], aeval (s.symm : V →ₗ[F] V) f = aeval σ (f.comp q) := by
    intro f
    rw [aeval_comp, hq]
  have hmul : ∀ (A B : F[X]) (x : V), aeval σ (A * B) x = aeval σ A (aeval σ B x) := by
    intro A B x
    rw [map_mul, Module.End.mul_apply]
  have hcomm : ∀ (A B : F[X]) (x : V), aeval σ A (aeval σ B x) = aeval σ B (aeval σ A x) := by
    intro A B x
    rw [← hmul, mul_comm, hmul]
  have hsX : ∀ x : V, s x = aeval σ (X : F[X]) x := by
    intro x
    rw [aeval_X]
    rfl
  have htrick : ∀ a c : V, b a c = b (aeval σ q c) a := by
    intro a c
    rw [hs a (aeval σ q c), hq]
    show b a c = b a (s (s.symm c))
    rw [s.apply_symm_apply]
  have hpsplit : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  -- `p(s⁻¹) = c s^(-d) p(s)` from `p ~ p.reverse`
  obtain ⟨cu, hcu⟩ := id hpp
  obtain ⟨c, hc, hcC⟩ := Polynomial.isUnit_iff.1 cu.isUnit
  have hc0 : c ≠ 0 := hc.ne_zero
  have hσq : σ * aeval σ q = 1 := by
    rw [hq]
    ext x
    simp [σ]
  have hqσ : aeval σ q * σ = 1 := by
    rw [hq]
    ext x
    simp [σ]
  have hrev := r1p3_rev σ (aeval σ q) hσq hqσ p.natDegree p le_rfl
  have hrefl : reflect p.natDegree p = p * C c := by
    rw [hcC, hcu]
    rfl
  rw [hrefl, ← aeval_comp] at hrev
  have hcq : Commute (aeval σ q) σ := by
    rw [Commute, SemiconjBy, hσq, hqσ]
  have hpbar : aeval σ (p.comp q) = aeval σ (q ^ p.natDegree * (p * C c)) := by
    rw [map_mul (aeval σ) (q ^ p.natDegree) (p * C c), ← hrev, ← mul_assoc, map_pow,
      ← hcq.mul_pow, hqσ, one_pow, one_mul]
  have hpbarj : ∀ j : ℕ, aeval σ ((p ^ j).comp q) =
      aeval σ ((C c) ^ j * q ^ (p.natDegree * j) * p ^ j) := by
    intro j
    rw [pow_comp, map_pow, hpbar, ← map_pow]
    congr 1
    ring
  have hpk : ∀ x : V, aeval σ (p ^ k) x = 0 → aeval σ ((p ^ k).comp q) x = 0 := by
    intro x hx
    rw [hpbarj, map_mul, Module.End.mul_apply, hx, map_zero]
  -- the partner `w`
  have hz : aeval σ (p ^ k) (aeval σ (p ^ (k - 1)) v) = 0 := by
    rw [hcomm, hv, map_zero]
  obtain ⟨w', hw'r, hzw'⟩ := hF3 _ hz hv'
  have hrevk : aeval σ (p.reverse ^ k) = (c ^ k) • aeval σ (p ^ k) := by
    rw [← hcu, ← hcC, mul_pow, ← C_pow, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
      mul_smul_comm, mul_one]
  have hw' : aeval σ (p ^ k) w' = 0 := by
    have h := hw'r
    rw [hrevk, LinearMap.smul_apply, smul_eq_zero] at h
    exact h.resolve_left (pow_ne_zero _ hc0)
  set w := aeval σ (q ^ (p.natDegree * (k - 1))) w' with hwdef
  have hw : aeval σ (p ^ k) w = 0 := by
    rw [hwdef, hcomm, hw', map_zero]
  have hvw : b v (aeval σ (p ^ (k - 1)) w) ≠ 0 := by
    intro h0
    apply hzw'
    rw [hadj, hpbarj, show (C c) ^ (k - 1) * q ^ (p.natDegree * (k - 1)) * p ^ (k - 1) =
      C (c ^ (k - 1)) * (p ^ (k - 1) * q ^ (p.natDegree * (k - 1))) by rw [C_pow]; ring,
      hmul, hmul, aeval_C, Module.algebraMap_end_apply, map_smul, ← hwdef, h0, smul_zero]
  have hvw' : aeval σ (p ^ (k - 1)) w ≠ 0 := by
    intro h0
    apply hvw
    rw [h0, map_zero]
  have hann_v : ∀ f : F[X], aeval σ f v = 0 → p ^ k ∣ f :=
    fun f hf => r1p3_ann_dvd σ p hp k hk v hv hv' f hf
  have hann_w : ∀ f : F[X], aeval σ f w = 0 → p ^ k ∣ f :=
    fun f hf => r1p3_ann_dvd σ p hp k hk w hw hvw' f hf
  have hrad_vw : ∀ r : F[X], (∀ t, b v (aeval σ (r * t) w) = 0) → p ^ k ∣ r :=
    fun r hr => r1p3_rad_dvd b σ p hp k hk v w hw hvw r hr
  have hkw : ∀ r : F[X], p ^ k ∣ r → aeval σ r w = 0 := by
    rintro r ⟨c', rfl⟩
    rw [mul_comm, hmul, hw, map_zero]
  have hbarv : ∀ f : F[X], aeval σ f v = 0 → aeval (s.symm : V →ₗ[F] V) f v = 0 := by
    intro f hf
    obtain ⟨g, rfl⟩ := hann_v f hf
    rw [hbar, mul_comp, mul_comm, hmul, hpk v hv, map_zero]
  have hbarw : ∀ f : F[X], aeval σ f w = 0 → aeval (s.symm : V →ₗ[F] V) f w = 0 := by
    intro f hf
    obtain ⟨g, rfl⟩ := hann_w f hf
    rw [hbar, mul_comp, mul_comm, hmul, hpk w hw, map_zero]
  -- freeness
  have hfree : ∀ f g : F[X], aeval σ f v + aeval σ g w = 0 →
      aeval σ f v = 0 ∧ aeval σ g w = 0 := by
    intro f g hfg
    have hgw : aeval σ g w = 0 := by
      by_contra hg
      obtain ⟨a, ha⟩ := r1p3_socle σ p hp k hk w hw g hg
      have h1 : aeval σ (p ^ (k - 1)) w = aeval σ (-(a * f)) v := by
        rw [← ha, hmul, eq_neg_of_add_eq_zero_right hfg, map_neg, map_neg, LinearMap.neg_apply,
          hmul]
      have h2 : aeval σ (p * -(a * f)) v = 0 := by
        rw [hmul, ← h1, ← hmul, ← pow_succ', Nat.sub_add_cancel hk, hw]
      have h3 := hann_v _ h2
      rw [hpsplit] at h3
      obtain ⟨h'', hh''⟩ := (mul_dvd_mul_iff_left hp.ne_zero).1 h3
      apply hvw
      rw [h1, hh'']
      exact hC v hv h''
    refine ⟨?_, hgw⟩
    rw [hgw, add_zero] at hfg
    exact hfg
  -- the piece
  let Ψ : F[X] × F[X] →ₗ[F] V :=
    { toFun := fun z => aeval σ z.1 v + aeval σ z.2 w
      map_add' := by
        intro z z'
        simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
        abel
      map_smul' := by
        intro c z
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
          RingHom.id_apply, smul_add] }
  have hU : ∀ x, x ∈ LinearMap.range Ψ ↔ ∃ f g : F[X], x = aeval σ f v + aeval σ g w := by
    intro x
    rw [LinearMap.mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.1, z.2, rfl⟩
    · rintro ⟨f, g, rfl⟩
      exact ⟨(f, g), rfl⟩
  have hUinv : ∀ (h : F[X]) (y : V), y ∈ LinearMap.range Ψ →
      aeval σ h y ∈ LinearMap.range Ψ := by
    intro h y hy
    obtain ⟨f, g, rfl⟩ := (hU y).1 hy
    exact (hU _).2 ⟨h * f, h * g, by rw [map_add, hmul, hmul]⟩
  have hwU : w ∈ LinearMap.range Ψ := (hU w).2 ⟨0, 1, by simp⟩
  -- nondegeneracy on the right
  have hR : ∀ x ∈ LinearMap.range Ψ, (∀ y ∈ LinearMap.range Ψ, b y x = 0) → x = 0 := by
    intro x hx hrad
    by_contra hx0
    have hrad' : ∀ (h : F[X]), ∀ y ∈ LinearMap.range Ψ, b y (aeval σ h x) = 0 := by
      intro h y hy
      rw [← hadj' h]
      exact hrad _ (hUinv _ y hy)
    have hkx : aeval σ (p ^ k) x = 0 := by
      obtain ⟨f, g, rfl⟩ := (hU x).1 hx
      rw [map_add, hcomm (p ^ k) f, hv, map_zero, hcomm (p ^ k) g, hw, map_zero, add_zero]
    obtain ⟨j, hj, hjI, hdvd⟩ := r1p3_ideal p hp k (r1p3_annI σ x) hkx
    have hjI' : aeval σ (p ^ j) x = 0 := hjI
    have hj0 : j ≠ 0 := by
      rintro rfl
      apply hx0
      rw [pow_zero, map_one, Module.End.one_apply] at hjI'
      exact hjI'
    set x' := aeval σ (p ^ (j - 1)) x with hx'def
    have hx'0 : x' ≠ 0 := by
      intro h0
      have h1 := hdvd (p ^ (j - 1)) h0
      rw [show p ^ j = p ^ (j - 1) * p by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]] at h1
      have h2 : p ∣ 1 := (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).1 (by rwa [mul_one])
      exact hp.not_isUnit (isUnit_of_dvd_one h2)
    have hpx' : aeval σ p x' = 0 := by
      rw [hx'def, ← hmul, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0), hjI']
    have hx'rad : ∀ (h : F[X]), ∀ y ∈ LinearMap.range Ψ, b y (aeval σ h x') = 0 := by
      intro h y hy
      rw [hx'def, ← hmul]
      exact hrad' _ y hy
    obtain ⟨f, g, hfg⟩ := (hU x').1 (hUinv _ x hx)
    have h1 : aeval σ (p * f) v + aeval σ (p * g) w = 0 := by
      rw [hmul, hmul, ← map_add, ← hfg, hpx']
    obtain ⟨h1v, h1w⟩ := hfree _ _ h1
    have hfv : p ^ (k - 1) ∣ f := by
      have h2 := hann_v _ h1v
      rw [hpsplit] at h2
      exact (mul_dvd_mul_iff_left hp.ne_zero).1 h2
    have hgw : p ^ (k - 1) ∣ g := by
      have h2 := hann_w _ h1w
      rw [hpsplit] at h2
      exact (mul_dvd_mul_iff_left hp.ne_zero).1 h2
    obtain ⟨α, rfl⟩ := hfv
    obtain ⟨β, rfl⟩ := hgw
    have hβ : aeval σ (p ^ (k - 1) * β) w = 0 := by
      apply hkw
      apply hrad_vw
      intro t
      have e := hx'rad 1 (aeval σ (t.comp q) v) ((hU _).2 ⟨t.comp q, 0, by simp⟩)
      rw [map_one, Module.End.one_apply, hfg, map_add, hadj', hadj',
        ← hmul t (p ^ (k - 1) * α) v, ← hmul t (p ^ (k - 1) * β) w,
        show t * (p ^ (k - 1) * α) = p ^ (k - 1) * (α * t) by ring, hC v hv, zero_add,
        mul_comm t] at e
      exact e
    have hx'v : x' = aeval σ (p ^ (k - 1) * α) v := by
      rw [hfg, hβ, add_zero]
    have hαv : aeval σ (p ^ (k - 1) * α) v ≠ 0 := by
      rw [← hx'v]
      exact hx'0
    obtain ⟨a, ha⟩ := r1p3_socle σ p hp k hk v hv _ hαv
    have hzrad : ∀ y ∈ LinearMap.range Ψ, b y (aeval σ (p ^ (k - 1)) v) = 0 := by
      intro y hy
      rw [← ha, hmul, ← hx'v]
      exact hx'rad a y hy
    apply hvw
    rw [← hadj', hpbarj, hmul, hadj, htrick]
    exact hzrad _ (hUinv _ _ (hUinv _ _ hwU))
  have hsinv : ∀ x ∈ LinearMap.range Ψ, s x ∈ LinearMap.range Ψ := by
    intro x hx
    rw [hsX]
    exact hUinv X x hx
  have hleft : ∀ x ∈ LinearMap.range Ψ, (∀ y ∈ LinearMap.range Ψ, b x y = 0) → x = 0 := by
    intro x hx hl
    apply hR x hx
    intro y hy
    rw [hs x y, hsX]
    exact hl _ (hUinv X y hy)
  have hne : LinearMap.range Ψ ≠ ⊥ := by
    intro hbot
    have hvU : v ∈ LinearMap.range Ψ := (hU v).2 ⟨1, 0, by simp⟩
    rw [hbot, Submodule.mem_bot] at hvU
    apply hv'
    rw [hvU, map_zero]
  obtain ⟨u, hu, huu⟩ := twisted_unit b s hs p k hp hp0 hk hpp v w hv hw hvw
  exact ⟨LinearMap.range Ψ, hne, hsinv, hleft,
    hasAnti_twisted b s hs v w u (LinearMap.range Ψ) hU hfree hbarv hbarw hu huu⟩

/-! ### Assembly -/

/-- A nondegenerate form on a nonzero space has a good piece: take the primary data
(N4); a cyclic piece with a nonzero top pairing (N5) if one exists, else the pair piece (N6) when
`p` is not self-reciprocal, else the twisted piece (C3). -/
lemma exists_piece {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (b : LinearMap.BilinForm F V) (hnd : ∀ x, (∀ y, b x y = 0) → x = 0)
    (s : V ≃ₗ[F] V) (hs : ∀ x y, b y x = b x (s y)) (hV : 0 < finrank F V) :
    GoodPiece b s := by
  obtain ⟨p, k, hp, hp0, hk, ⟨v, hv, hv'⟩, hF3⟩ := exists_primary b hnd s hs hV
  by_cases hB : ∃ x, aeval (s : V →ₗ[F] V) (p ^ k) x = 0 ∧
      ∃ h : F[X], b x (aeval (s : V →ₗ[F] V) (p ^ (k - 1) * h) x) ≠ 0
  · obtain ⟨x, hx, h, hxh⟩ := hB
    exact piece_cyclic b hnd s hs p k hp hp0 hk x hx h hxh
  · have hC : ∀ x, aeval (s : V →ₗ[F] V) (p ^ k) x = 0 →
        ∀ h : F[X], b x (aeval (s : V →ₗ[F] V) (p ^ (k - 1) * h) x) = 0 := by
      intro x hx h
      by_contra hne
      exact hB ⟨x, hx, h, hne⟩
    by_cases hpp : Associated p p.reverse
    · exact piece_twisted b hnd s hs p k hp hp0 hk hpp v hv hv' hF3 hC
    · exact piece_hyperbolic b hnd s hs p k hp hp0 hk hpp v hv hv' hF3

/-- Strong induction on the dimension over all finite-dimensional spaces. A
degenerate form splits off a `J_k(0)` summand (G5, with G1 and transport); a nondegenerate one
splits off a good piece (N1, `exists_piece`, N2); the complement is handled by induction and the
two anti-isometries glue (T2). -/
lemma hasAnti_all (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V],
    finrank F V = n → ∀ b : LinearMap.BilinForm F V, HasAnti b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn b
  have hpeel : ∀ U W : Submodule F V, IsCompl U W → U ≠ ⊥ →
      (∀ u ∈ U, ∀ w ∈ W, b u w = 0 ∧ b w u = 0) → HasAnti (b.restrict U) → HasAnti b := by
    intro U W hUW hU horth hUanti
    by_cases hW : W = ⊥
    · have hUtop : U = ⊤ := by
        rw [hW] at hUW
        exact eq_top_of_isCompl_bot hUW
      exact hasAnti_congr (b.restrict U) b (LinearEquiv.ofTop U hUtop) (fun x y => rfl) hUanti
    · have hsum := Submodule.finrank_add_eq_of_isCompl hUW
      have hU0 : finrank F U ≠ 0 := fun h => hU (Submodule.finrank_eq_zero.1 h)
      have hWlt : finrank F W < n := by omega
      exact hasAnti_of_isCompl b U W hUW horth hUanti (ih _ hWlt W rfl (b.restrict W))
  by_cases hdeg : ∃ x₀ : V, x₀ ≠ 0 ∧ ∀ y, b x₀ y = 0
  · obtain ⟨x₀, hx₀, hrad⟩ := hdeg
    obtain ⟨k, U, W, hk, hUW, horth, f, hf⟩ := split_degenerate b x₀ hx₀ hrad
    have hUanti : HasAnti (b.restrict U) :=
      hasAnti_congr (form (jordan (F := F) k)) (b.restrict U) f (fun x y => hf x y)
        (hasAnti_jordan k)
    have hUne : U ≠ ⊥ := by
      intro hU0
      have h1 := LinearEquiv.finrank_eq f
      rw [Module.finrank_fin_fun, hU0, finrank_bot] at h1
      omega
    exact hpeel U W hUW hUne horth hUanti
  · have hnd : ∀ x, (∀ y, b x y = 0) → x = 0 := fun x hx =>
      by_contra fun hne => hdeg ⟨x, hne, hx⟩
    by_cases h0 : finrank F V = 0
    · have : Subsingleton V := Module.finrank_zero_iff.1 h0
      exact ⟨LinearEquiv.refl F V, fun x y => by
        rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
        rfl⟩
    · obtain ⟨s, hs⟩ := exists_asymmetry b hnd
      obtain ⟨U, hU, hUs, hUnd, hUanti⟩ := exists_piece b hnd s hs (Nat.pos_of_ne_zero h0)
      obtain ⟨hUW, horth⟩ := split_invariant b s hs U hUs hUnd
      exact hpeel U (b.orthogonal U) hUW hU horth hUanti

end OMA.P_mo_21544

theorem OMA.solution : type_of% @OMA.S_mo_21544.main := by
  intro F _ n A
  exact OMA.P_mo_21544.bridge n A
    (OMA.P_mo_21544.hasAnti_all n (Fin n → F) (Module.finrank_fin_fun F)
      (OMA.P_mo_21544.form A))
