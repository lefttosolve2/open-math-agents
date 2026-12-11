import OMAStatements.S_mo_185597
import Mathlib

-- Problem: mo-185597
-- Upstream: https://mathoverflow.net/questions/185597
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_185597

open Module OMA.S_mo_185597

variable {k G V : Type} [Field k] [CharP k 2] [Group G]
  [AddCommGroup V] [Module k V]

def Generated (r s : G) : Prop :=
  ∀ g : G, ∃ n : ℕ, g = r ^ n ∨ g = s * r ^ n

omit [CharP k 2] in
lemma fixed_pow (ρ : Representation k G V) {r : G} {v : V} (h : ρ r v = v) :
    ∀ n : ℕ, ρ (r ^ n) v = v := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ, Module.End.mul_apply, h] using ih

lemma fixed_four (T : Module.End k V) (hT : T ^ 4 = 1) (v : V) (hv : v ≠ 0) :
    ∃ w : V, w ≠ 0 ∧ T w = w := by
  have hsq : ∀ (A : Module.End k V) (x : V), x ≠ 0 → A (A x) = x →
      ∃ w : V, w ≠ 0 ∧ A w = w := by
    intro A x hx hA
    by_cases he : A x = x
    · exact ⟨x, hx, he⟩
    · refine ⟨A x + x, ?_, ?_⟩
      · intro hz
        apply he
        have hxx : x + x = 0 := by rw [← two_smul k x, CharTwo.two_eq_zero, zero_smul]
        exact add_right_cancel (hz.trans hxx.symm)
      · rw [map_add, hA, add_comm]
  obtain ⟨w, hw, hwT⟩ := hsq (T ^ 2) v hv (by
    have hh : (T ^ 2) * (T ^ 2) = 1 := by rw [← pow_add]; exact hT
    exact congrArg (fun A : Module.End k V => A v) hh)
  exact hsq T w hw (by simpa [pow_two, Module.End.mul_apply] using hwT)

lemma common_fixed (ρ : Representation k G V) (r s : G)
    (hr : r ^ 4 = 1) (hs : s ^ 2 = 1 ∨ s ^ 2 = r ^ 2)
    (hc : r * s = s * r ^ 3) (hg : Generated r s)
    (v : V) (hv : v ≠ 0) :
    ∃ w : V, w ≠ 0 ∧ ∀ g, ρ g w = w := by
  have hR : ρ r ^ 4 = 1 := by rw [← map_pow, hr, map_one]
  obtain ⟨x, hx, hxr⟩ := fixed_four (ρ r) hR v hv
  have hxs : ρ r (ρ s x) = ρ s x := by
    rw [← Module.End.mul_apply, ← map_mul, hc, map_mul, Module.End.mul_apply,
      fixed_pow ρ hxr 3]
  have hss : ρ s (ρ s x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, ← pow_two]
    rcases hs with hs | hs
    · simp [hs]
    · rw [hs, fixed_pow ρ hxr]
  have hw : ∃ w : V, w ≠ 0 ∧ ρ r w = w ∧ ρ s w = w := by
    by_cases he : ρ s x = x
    · exact ⟨x, hx, hxr, he⟩
    · refine ⟨ρ s x + x, ?_, ?_, ?_⟩
      · intro hz
        apply he
        have hxx : x + x = 0 := by rw [← two_smul k x, CharTwo.two_eq_zero, zero_smul]
        exact add_right_cancel (hz.trans hxx.symm)
      · rw [map_add, hxs, hxr]
      · rw [map_add, hss, add_comm]
  obtain ⟨w, hw, hwr, hws⟩ := hw
  refine ⟨w, hw, fun g => ?_⟩
  obtain ⟨n, rfl | rfl⟩ := hg g
  · exact fixed_pow ρ hwr n
  · rw [map_mul, Module.End.mul_apply, fixed_pow ρ hwr, hws]

lemma triangular_aux (r s : G) (hr : r ^ 4 = 1)
    (hs : s ^ 2 = 1 ∨ s ^ 2 = r ^ 2) (hc : r * s = s * r ^ 3)
    (hg : Generated r s) (n : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V],
    ∀ (ρ : Representation k G V), finrank k V = n →
    ∃ b : Basis (Fin n) k V, ∀ g, Unitriangular (LinearMap.toMatrix b b (ρ g)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ ρ hn
    by_cases h0 : n = 0
    · refine ⟨Module.finBasisOfFinrankEq k V hn, fun g => ⟨?_, ?_⟩⟩
      · intro i; exact Fin.elim0 (Fin.cast h0 i)
      · intro i; exact Fin.elim0 (Fin.cast h0 i)
    · have : Nontrivial V := by
        by_contra! h
        exact h0 (hn.symm.trans (finrank_eq_zero_of_subsingleton k V))
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      obtain ⟨w, hw, hfix⟩ := common_fixed ρ r s hr hs hc hg v hv
      let W : Submodule k V := k ∙ w
      have hW : ∀ g, W ≤ W.comap (ρ g) := by
        intro g x hx
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        simpa only [Submodule.mem_comap, map_smul, hfix] using hx
      have hWfix : ∀ g x, x ∈ W → ρ g x = x := by
        intro g x hx
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        simp [hfix]
      have hdimW : finrank k W = 1 := finrank_span_singleton hw
      have hdim : 1 + finrank k (V ⧸ W) = n := by
        have h := W.finrank_quotient_add_finrank
        omega
      obtain ⟨bQ, hbQ⟩ := ih (finrank k (V ⧸ W)) (by omega)
        (V ⧸ W) (ρ.quotient W hW) rfl
      let bW := (Module.finBasis k W).reindex (finCongr hdimW)
      let bS := bW.sumQuot bQ
      let e : Fin 1 ⊕ Fin (finrank k (V ⧸ W)) ≃ Fin n :=
        finSumFinEquiv.trans (finCongr hdim)
      let b := bS.reindex e
      have hright (g : G) (i j : Fin (finrank k (V ⧸ W))) :
          bS.repr (ρ g (bS (Sum.inr j))) (Sum.inr i) =
            LinearMap.toMatrix bQ bQ (ρ.quotient W hW g) i j := by
        change (bW.sumQuot bQ).repr _ _ = _
        rw [Basis.sumQuot_repr_inr, LinearMap.toMatrix_apply]
        have hmk : W.mkQ (bS (Sum.inr j)) = bQ j :=
          Basis.sumQuot_inr bW bQ j
        rw [← hmk]
        rfl
      refine ⟨b, fun g => ⟨?_, ?_⟩⟩
      · intro i
        obtain ⟨i, rfl⟩ := e.surjective i
        simp only [LinearMap.toMatrix_apply, b, Basis.reindex_apply, Basis.repr_reindex_apply,
          Equiv.symm_apply_apply]
        cases i with
        | inl i =>
          have hmem : bS (Sum.inl i) ∈ W := by simp [bS]
          rw [hWfix g _ hmem, Basis.repr_self, Finsupp.single_eq_same]
        | inr i =>
          exact (hright g i i).trans ((hbQ g).1 i)
      · intro i j hij
        obtain ⟨i, rfl⟩ := e.surjective i
        obtain ⟨j, rfl⟩ := e.surjective j
        simp only [LinearMap.toMatrix_apply, b, Basis.reindex_apply, Basis.repr_reindex_apply,
          Equiv.symm_apply_apply]
        cases j with
        | inl j =>
          have hmem : bS (Sum.inl j) ∈ W := by simp [bS]
          rw [hWfix g _ hmem, Basis.repr_self, Finsupp.single_eq_of_ne]
          exact fun he => (ne_of_lt hij) (congrArg e he.symm)
        | inr j =>
          cases i with
          | inl i =>
            change 1 + j.val < i.val at hij
            omega
          | inr i =>
            have hlt : j < i := by
              change 1 + j.val < 1 + i.val at hij
              exact Fin.lt_def.mpr (by omega)
            exact (hright g i j).trans ((hbQ g).2 i j hlt)

lemma triangular (r s : G) (hr : r ^ 4 = 1)
    (hs : s ^ 2 = 1 ∨ s ^ 2 = r ^ 2) (hc : r * s = s * r ^ 3)
    (hg : Generated r s) :
    UnitriangularForm k G := by
  intro V _ _ _ ρ
  exact triangular_aux r s hr hs hc hg _ V ρ rfl


end OMA.Aux_mo_185597

namespace OMA.Aux_mo_185597

open Module OMA.S_mo_185597
variable {k G : Type} [Field k] [Group G]

lemma gen_intertwine {M : Type} [Monoid M] {r s : G} (hg : Generated r s)
    (φ ψ : G →* M) (P : M) (hr : P * φ r = ψ r * P)
    (hs : P * φ s = ψ s * P) : ∀ g, P * φ g = ψ g * P := by
  have hp : ∀ n : ℕ, P * φ (r ^ n) = ψ (r ^ n) * P := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, map_mul, map_mul, ← mul_assoc, ih, mul_assoc, hr, ← mul_assoc]
  intro g
  obtain ⟨n, rfl | rfl⟩ := hg g
  · exact hp n
  · rw [map_mul, map_mul, ← mul_assoc, hs, mul_assoc, hp, ← mul_assoc]

def matRep (ρ : Representation k G (Fin 2 → k)) : G →* Matrix (Fin 2) (Fin 2) k :=
  LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp ρ

lemma unitriangular_shear (A : Matrix (Fin 2) (Fin 2) k) (h : Unitriangular A) :
    A = shear (A 0 1) := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h.1 0
  · rfl
  · exact h.2 1 0 (by decide)
  · exact h.1 1

lemma normal_exists (ρ : Representation k G (Fin 2 → k)) (r s : G)
    (h : ∃ b : Basis (Fin 2) k (Fin 2 → k), ∀ g,
      Unitriangular (LinearMap.toMatrix b b (ρ g))) :
    ∃ (a b : k) (σ : Representation k G (Fin 2 → k)),
      HasDimTwoForm σ r s a b ∧ Isomorphic ρ σ := by
  obtain ⟨B, hB⟩ := h
  let e := B.equivFun
  let σ : Representation k G (Fin 2 → k) := e.conjRingEquiv.toMonoidHom.comp ρ
  have hσ (g : G) (v : Fin 2 → k) : σ g v = e (ρ g (e.symm v)) := rfl
  have hm (g : G) : LinearMap.toMatrix' (σ g) = LinearMap.toMatrix B B (ρ g) := by
    ext i j
    rw [LinearMap.toMatrix'_apply, hσ, LinearMap.toMatrix_apply]
    change B.equivFun (ρ g (B.equivFun.symm (Pi.single j 1))) i = _
    rw [Basis.equivFun_symm_single, Basis.equivFun_apply]
  refine ⟨LinearMap.toMatrix' (σ r) 0 1, LinearMap.toMatrix' (σ s) 0 1, σ,
    ⟨?_, ?_⟩, ⟨e, ?_⟩⟩
  · apply unitriangular_shear
    rw [hm]; exact hB r
  · apply unitriangular_shear
    rw [hm]; exact hB s
  · intro g v
    rw [hσ, e.symm_apply_apply]

lemma shear_zero : shear (0 : k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear]

lemma shear_add (a b : k) :
    (shear a : Matrix (Fin 2) (Fin 2) k) * shear b = shear (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shear, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma shear_intertwine_entries (P : Matrix (Fin 2) (Fin 2) k) (a a' : k)
    (h : P * shear a = shear a' * P) :
    a * P 1 0 = 0 ∧ a' * P 1 0 = 0 ∧ P 0 0 * a = a' * P 1 1 := by
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 0 0) h
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 1 1) h
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 0 1) h
  simp [shear, Matrix.mul_apply, Fin.sum_univ_two] at h00 h11 h01
  exact ⟨mul_eq_zero.mpr h11.symm, mul_eq_zero.mpr h00, by linear_combination h01⟩

lemma mat_idempotent_scalar {P : Matrix (Fin 2) (Fin 2) k} (a : k) (ha : a ≠ 0)
    (hP : P * P = P) (h : P * shear a = shear a * P) :
    P = 0 ∨ P = 1 := by
  obtain ⟨h10, _, hd⟩ := shear_intertwine_entries P a a h
  have hz : P 1 0 = 0 := (mul_eq_zero.mp h10).resolve_left ha
  have he : P 0 0 = P 1 1 := mul_right_cancel₀ ha (by simpa [mul_comm] using hd)
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 0 0) hP
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 0 1) hP
  simp [Matrix.mul_apply, Fin.sum_univ_two, hz] at h00 h01
  have hd0 : P 0 0 = 0 ∨ P 0 0 = 1 := by
    have hh : P 0 0 * (P 0 0 - 1) = 0 := by linear_combination h00
    exact (mul_eq_zero.mp hh).imp id (fun h => sub_eq_zero.mp h)
  rcases hd0 with hd0 | hd0
  · left
    have hd1 : P 1 1 = 0 := he.symm.trans hd0
    have h01z : P 0 1 = 0 := by simpa [hd0, hd1] using h01.symm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hd0, hd1, h01z, hz]
  · right
    have hd1 : P 1 1 = 1 := he.symm.trans hd0
    have h01z : P 0 1 = 0 := by simp [hd0, hd1] at h01; linear_combination h01
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hd0, hd1, h01z, hz]

lemma indecomp_normal {r s : G} (hg : Generated r s)
    (ρ : Representation k G (Fin 2 → k)) (a b : k) (h : HasDimTwoForm ρ r s a b) :
    Indecomposable ρ ↔ a ≠ 0 ∨ b ≠ 0 := by
  let φ := matRep ρ
  have hr : φ r = shear a := h.1
  have hs : φ s = shear b := h.2
  constructor
  · intro hi
    by_contra! hz
    have htriv (g : G) : ρ g = 1 := by
      have hr' : ρ r = 1 := by
        apply LinearMap.toMatrix'.injective
        rw [h.1, hz.1, shear_zero, LinearMap.toMatrix'_one]
      have hs' : ρ s = 1 := by
        apply LinearMap.toMatrix'.injective
        rw [h.2, hz.2, shear_zero, LinearMap.toMatrix'_one]
      obtain ⟨n, rfl | rfl⟩ := hg g <;> simp [hr', hs']
    let P : Matrix (Fin 2) (Fin 2) k := !![1, 0; 0, 0]
    let E : Module.End k (Fin 2 → k) := Matrix.toLin' P
    have hPP : P * P = P := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    have hE : E * E = E := by
      apply LinearMap.toMatrix'.injective
      rw [LinearMap.toMatrix'_mul]
      simpa only [E, LinearMap.toMatrix'_toLin'] using hPP
    rcases hi E hE (fun g => by rw [htriv]; exact Commute.one_right E) with h0 | h1
    · have hh := congrArg (fun L : Module.End k (Fin 2 → k) =>
        LinearMap.toMatrix' L 0 0) h0
      simp [E, P] at hh
    · have hh := congrArg (fun L : Module.End k (Fin 2 → k) =>
        LinearMap.toMatrix' L 1 1) h1
      simp [E, P] at hh
  · rintro ha E hE hc
    let P := LinearMap.toMatrix' E
    have hPP : P * P = P := by rw [← LinearMap.toMatrix'_mul, hE]
    have hcomm (g : G) : P * φ g = φ g * P := by
      change LinearMap.toMatrix' E * LinearMap.toMatrix' (ρ g) =
        LinearMap.toMatrix' (ρ g) * LinearMap.toMatrix' E
      rw [← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_mul, (hc g).eq]
    have hres : P = 0 ∨ P = 1 := by
      rcases ha with ha | hb
      · exact mat_idempotent_scalar a ha hPP (hr ▸ hcomm r)
      · exact mat_idempotent_scalar b hb hPP (hs ▸ hcomm s)
    rcases hres with h0 | h1
    · left
      apply LinearMap.toMatrix'.injective
      simpa only [map_zero] using h0
    · right
      apply LinearMap.toMatrix'.injective
      simpa only [LinearMap.toMatrix'_one] using h1


lemma iso_normal {r s : G} (hg : Generated r s)
    (ρ σ : Representation k G (Fin 2 → k)) (a b a' b' : k)
    (hρ : HasDimTwoForm ρ r s a b) (hσ : HasDimTwoForm σ r s a' b') :
    Isomorphic ρ σ ↔ ∃ c : k, c ≠ 0 ∧ a' = c * a ∧ b' = c * b := by
  constructor
  · rintro ⟨f, hf⟩
    let P := LinearMap.toMatrix' f.toLinearMap
    have hdet : P.det ≠ 0 := by
      apply Matrix.det_ne_zero_of_left_inverse (B := LinearMap.toMatrix' f.symm.toLinearMap)
      rw [← LinearMap.toMatrix'_mul]
      have he : f.symm.toLinearMap * f.toLinearMap = 1 := by
        apply LinearMap.ext
        intro v
        exact f.symm_apply_apply v
      rw [he, LinearMap.toMatrix'_one]
    have hmat (g : G) : P * LinearMap.toMatrix' (ρ g) = LinearMap.toMatrix' (σ g) * P := by
      rw [← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_mul]
      congr 1
      exact LinearMap.ext (hf g)
    obtain ⟨ha, ha', hra⟩ := shear_intertwine_entries P a a' (by simpa [hρ.1, hσ.1] using hmat r)
    obtain ⟨hb, hb', hrb⟩ := shear_intertwine_entries P b b' (by simpa [hρ.2, hσ.2] using hmat s)
    by_cases hz : P 1 0 = 0
    · have hd : P 0 0 * P 1 1 ≠ 0 := by simpa [Matrix.det_fin_two, hz] using hdet
      have h0 : P 0 0 ≠ 0 := left_ne_zero_of_mul hd
      have h1 : P 1 1 ≠ 0 := right_ne_zero_of_mul hd
      refine ⟨P 0 0 / P 1 1, div_ne_zero h0 h1, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, eq_div_iff h1]
        exact hra.symm
      · rw [div_mul_eq_mul_div, eq_div_iff h1]
        exact hrb.symm
    · have hA := (mul_eq_zero.mp ha).resolve_right hz
      have hA' := (mul_eq_zero.mp ha').resolve_right hz
      have hB := (mul_eq_zero.mp hb).resolve_right hz
      have hB' := (mul_eq_zero.mp hb').resolve_right hz
      exact ⟨1, one_ne_zero, by simp [hA, hA'], by simp [hB, hB']⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    let P : Matrix (Fin 2) (Fin 2) k := !![c, 0; 0, 1]
    have hdet : IsUnit P.det := by
      rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
      simpa [P] using hc
    let f := P.toLinearEquiv (Pi.basisFun k (Fin 2)) hdet
    have hf : LinearMap.toMatrix' f.toLinearMap = P := by
      change LinearMap.toMatrix' (Matrix.toLin (Pi.basisFun k (Fin 2))
        (Pi.basisFun k (Fin 2)) P) = P
      rw [Matrix.toLin_eq_toLin', LinearMap.toMatrix'_toLin']
    have hP (x : k) : P * shear x = shear (c * x) * P := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P, shear, Matrix.mul_apply, Fin.sum_univ_two]
    have hr : P * matRep ρ r = matRep σ r * P := by
      change P * LinearMap.toMatrix' (ρ r) = LinearMap.toMatrix' (σ r) * P
      rw [hρ.1, hσ.1, hP]
    have hs : P * matRep ρ s = matRep σ s * P := by
      change P * LinearMap.toMatrix' (ρ s) = LinearMap.toMatrix' (σ s) * P
      rw [hρ.2, hσ.2, hP]
    have hall := gen_intertwine hg (matRep ρ) (matRep σ) P hr hs
    refine ⟨f, fun g v => ?_⟩
    have hm := hall g
    change P * LinearMap.toMatrix' (ρ g) = LinearMap.toMatrix' (σ g) * P at hm
    rw [← hf, ← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_mul] at hm
    exact congrArg (fun L : Module.End k (Fin 2 → k) => L v) (LinearMap.toMatrix'.injective hm)

noncomputable def shearRep (f : G → k) (h0 : f 1 = 0)
    (hadd : ∀ x y, f (x * y) = f x + f y) : Representation k G (Fin 2 → k) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp
    { toFun := fun g => shear (f g)
      map_one' := by rw [h0, shear_zero]
      map_mul' := fun x y => by rw [hadd, shear_add] }

lemma shearRep_matrix (f : G → k) (h0 : f 1 = 0)
    (hadd : ∀ x y, f (x * y) = f x + f y) (g : G) :
    LinearMap.toMatrix' (shearRep f h0 hadd g) = shear (f g) := by
  change LinearMap.toMatrix' (Matrix.toLin' (shear (f g))) = _
  exact LinearMap.toMatrix'_toLin' _

lemma dim_two [CharP k 2] {r s : G}
    (hr : r ^ 4 = 1) (hs : s ^ 2 = 1 ∨ s ^ 2 = r ^ 2)
    (hc : r * s = s * r ^ 3) (hg : Generated r s)
    (hex : ∀ a b : k, ∃ ρ : Representation k G (Fin 2 → k), HasDimTwoForm ρ r s a b) :
    DimTwoNormalForms k G r s := by
  refine ⟨?_, hex, indecomp_normal hg, iso_normal hg⟩
  intro ρ
  apply normal_exists ρ r s
  exact triangular_aux r s hr hs hc hg 2 _ ρ (by simp)

lemma dihedral_gen : Generated (DihedralGroup.r 1 : DihedralGroup 4) (DihedralGroup.sr 0) := by
  intro g
  cases g with
  | r i => exact ⟨i.val, Or.inl (by rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val])⟩
  | sr i => exact ⟨i.val, Or.inr (by simp)⟩

lemma quaternion_gen : Generated (QuaternionGroup.a 1 : QuaternionGroup 2) (QuaternionGroup.xa 0) := by
  intro g
  cases g with
  | a i => exact ⟨i.val, Or.inl (by rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val])⟩
  | xa i => exact ⟨i.val, Or.inr (by simp)⟩

lemma dihedral_exists [CharP k 2] (a b : k) :
    ∃ ρ : Representation k (DihedralGroup 4) (Fin 2 → k),
      HasDimTwoForm ρ (DihedralGroup.r 1) (DihedralGroup.sr 0) a b := by
  let c : ZMod 4 →+* k := ZMod.castHom (by decide : 2 ∣ 4) k
  let f : DihedralGroup 4 → k
    | .r i => c i * a
    | .sr i => c i * a + b
  have h0 : f 1 = 0 := by
    change c 0 * a = 0
    simp
  have hadd : ∀ x y, f (x * y) = f x + f y := by
    rintro (i | i) (j | j) <;> simp [f, CharTwo.sub_eq_add, add_mul]
    · ring
    · ring
    · linear_combination -CharTwo.add_self_eq_zero b
  refine ⟨shearRep f h0 hadd, ?_, ?_⟩
  · rw [shearRep_matrix]; simp [f]
  · rw [shearRep_matrix]; simp [f]

lemma quaternion_exists [CharP k 2] (a b : k) :
    ∃ ρ : Representation k (QuaternionGroup 2) (Fin 2 → k),
      HasDimTwoForm ρ (QuaternionGroup.a 1) (QuaternionGroup.xa 0) a b := by
  let c : ZMod 4 →+* k := ZMod.castHom (by decide : 2 ∣ 4) k
  let f : QuaternionGroup 2 → k
    | .a i => c i * a
    | .xa i => c i * a + b
  have h0 : f 1 = 0 := by
    change c 0 * a = 0
    simp
  have hc2 : c 2 = 0 := by rw [map_ofNat, CharTwo.two_eq_zero]
  have hadd : ∀ x y, f (x * y) = f x + f y := by
    rintro (i | i) (j | j) <;> simp [f, CharTwo.sub_eq_add, add_mul, hc2]
    · ring
    · ring
    · linear_combination -CharTwo.add_self_eq_zero b
  refine ⟨shearRep f h0 hadd, ?_, ?_⟩
  · rw [shearRep_matrix]; simp [f]
  · rw [shearRep_matrix]; simp [f]

end OMA.Aux_mo_185597

theorem OMA.solution : type_of% @OMA.S_mo_185597.main := by
  intro k _ _
  open OMA.Aux_mo_185597 in
  exact ⟨⟨triangular _ _ (by decide) (Or.inl (by decide)) (by decide) dihedral_gen,
    dim_two (by decide) (Or.inl (by decide)) (by decide) dihedral_gen dihedral_exists⟩,
    ⟨triangular _ _ (by decide) (Or.inr (by decide)) (by decide) quaternion_gen,
    dim_two (by decide) (Or.inr (by decide)) (by decide) quaternion_gen quaternion_exists⟩⟩
