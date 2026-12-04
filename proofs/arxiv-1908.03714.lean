import OMAStatements.S_arxiv_1908_03714

/-!
Full eventual-range projection and integral/positive dimension-data lemma.
Source: Soren Eilers and Efren Ruiz, Refined moves for structure-preserving isomorphism of graph C*-algebras, Lemma3.4.2 and Definition3.4.1, https://arxiv.org/abs/1908.03714, https://doi.org/10.48550/arXiv.1908.03714, v3. Cited as an unrefereed preprint; no final refereed journal publication was verified.
The decomposition, commutation and integer-witness strategy is credited to the source.
All generic Fitting lemmas, matrix/cast assembly and Lean code are authored here.
No external target proof code or merged proof is reused. No removed Proposition5.3.4
is used, and no graph C-star classification conjecture is claimed.
-/

open Matrix

namespace OwnFitting
open OMA.S_arxiv_1908_03714

abbrev stableRange {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (f : Module.End k V) := ⨅ m : ℕ,LinearMap.range (f^m)
abbrev stableKernel {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (f : Module.End k V) := ⨆ m : ℕ,LinearMap.ker (f^m)
noncomputable def stableProjection {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (f : Module.End k V) : Module.End k V :=
  (stableRange f).projection (stableKernel f) f.isCompl_iSup_ker_pow_iInf_range_pow.symm

lemma kernel_finrank {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (f : Module.End k V) :
    stableKernel f=LinearMap.ker (f^Module.finrank k V) := by
  apply le_antisymm
  · exact iSup_le (fun m => Module.End.ker_pow_le_ker_pow_finrank f m)
  · exact le_iSup (fun m => LinearMap.ker (f^m)) (Module.finrank k V)

lemma powers_commute {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (f : Module.End k V) (a b : ℕ) (x : V) :
    (f^a) ((f^b) x)=(f^b) ((f^a) x) := by
  change (f^a*f^b) x=(f^b*f^a) x
  exact congrArg (fun g : Module.End k V => g x) ((Commute.refl f).pow_pow a b).eq

lemma range_invariant {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (f : Module.End k V) (m : ℕ) {x : V} (hx : x ∈ stableRange f) :
    (f^m) x ∈ stableRange f := by
  apply (Submodule.mem_iInf _).mpr
  intro l
  obtain ⟨z,hz⟩ := ((Submodule.mem_iInf _).mp hx) l
  exact ⟨(f^m) z,(powers_commute f l m z).trans (congrArg (f^m) hz)⟩

lemma kernel_invariant {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (f : Module.End k V) (m : ℕ) {x : V}
    (hx : x ∈ stableKernel f) : (f^m) x ∈ stableKernel f := by
  rw [kernel_finrank] at hx ⊢
  change (f^Module.finrank k V) ((f^m) x)=0
  rw [powers_commute f _ _ x]
  change (f^Module.finrank k V) x=0 at hx
  rw [hx,map_zero]

lemma projection_power {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (f : Module.End k V) (x : V) (m : ℕ) :
    stableProjection f ((f^m) x)=(f^m) (stableProjection f x) ∧
      (Module.finrank k V ≤ m → (f^m) x=(f^m) (stableProjection f x)) := by
  let hc := f.isCompl_iSup_ker_pow_iInf_range_pow.symm
  have hxK : x-stableProjection f x ∈ stableKernel f := Submodule.sub_projection_mem hc x
  have hxR : stableProjection f x ∈ stableRange f := Submodule.projection_apply_mem hc x
  have hleft : stableProjection f ((f^m) (stableProjection f x))=(f^m) (stableProjection f x) :=
    Submodule.projection_apply_of_mem_left hc (range_invariant f m hxR)
  have hzero : stableProjection f ((f^m) (x-stableProjection f x))=0 :=
    Submodule.projection_apply_of_mem_right hc (kernel_invariant f m hxK)
  constructor
  · exact sub_eq_zero.mp (by simpa only [map_sub,hleft] using hzero)
  · intro hm
    have hkill : (f^m) (x-stableProjection f x)=0 := by
      change x-stableProjection f x ∈ LinearMap.ker (f^m)
      rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le hm]
      exact kernel_finrank f ▸ hxK
    exact sub_eq_zero.mp (by simpa only [map_sub] using hkill)

lemma vecpower {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (m : ℕ) (v : Fin n → ℚ) :
    (B.vecMulLinear^m) v=v ᵥ* B^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,ih]
    change (v ᵥ* B^m) ᵥ* B=v ᵥ* B^(m+1)
    rw [Matrix.vecMul_vecMul,pow_succ]

lemma cast_row_power {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ) (m : ℕ) :
    (fun i => ((z ᵥ* A^m) i : ℚ))=(fun i => (z i : ℚ)) ᵥ* (OMA.S_arxiv_1908_03714.rationalMatrix A)^m := by
  ext i
  have h := (Int.castRingHom ℚ).map_vecMul (A^m) z i
  rw [Matrix.map_pow] at h
  simpa only [OMA.S_arxiv_1908_03714.rationalMatrix,RingHom.mapMatrix_apply,Int.coe_castRingHom,Function.comp_def] using h

lemma matrix_pow_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) : ∀ i j, 0 ≤ (A^m) i j := by
  induction m with
  | zero => intro i j; simp only [pow_zero,Matrix.one_apply];split_ifs <;> norm_num
  | succ m ih =>
    intro i j
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg (fun l _ => mul_nonneg (ih i l) (hA l j))

lemma own_root : type_of% @OMA.S_arxiv_1908_03714.main := by
  intro n A hA
  have hp : OMA.S_arxiv_1908_03714.rangeProjection A=stableProjection (OMA.S_arxiv_1908_03714.rationalMatrix A).vecMulLinear := by rfl
  have hfirst : ∀ (v : OMA.S_arxiv_1908_03714.Row n) (m : ℕ),
      OMA.S_arxiv_1908_03714.rangeProjection A (v ᵥ* (OMA.S_arxiv_1908_03714.rationalMatrix A)^m)=OMA.S_arxiv_1908_03714.rangeProjection A v ᵥ* (OMA.S_arxiv_1908_03714.rationalMatrix A)^m ∧
      (n ≤ m → v ᵥ* (OMA.S_arxiv_1908_03714.rationalMatrix A)^m=OMA.S_arxiv_1908_03714.rangeProjection A v ᵥ* (OMA.S_arxiv_1908_03714.rationalMatrix A)^m) := by
    intro v m
    have h := projection_power (OMA.S_arxiv_1908_03714.rationalMatrix A).vecMulLinear v m
    constructor
    · simpa only [vecpower,←hp] using h.1
    · intro hm
      have hm' : Module.finrank ℚ (OMA.S_arxiv_1908_03714.Row n) ≤ m := by simpa using hm
      simpa only [vecpower,←hp] using h.2 hm'
  refine ⟨hfirst,?_⟩
  intro z
  have hr : OMA.S_arxiv_1908_03714.rangeProjection A (fun i => (z i : ℚ)) ∈ OMA.S_arxiv_1908_03714.eventualRange A :=
    Submodule.projection_apply_mem _ _
  have hw : OMA.S_arxiv_1908_03714.rangeProjection A (fun i => (z i : ℚ)) ᵥ* (OMA.S_arxiv_1908_03714.rationalMatrix A)^n=
      fun i => ((z ᵥ* A^n) i : ℚ) :=
    ((hfirst (fun i => (z i : ℚ)) n).2 le_rfl).symm.trans (cast_row_power A z n).symm
  constructor
  · exact ⟨hr,n,z ᵥ* A^n,hw⟩
  · intro hz
    refine ⟨hr,n,z ᵥ* A^n,?_,hw⟩
    intro j
    change 0 ≤ ∑ i,z i*(A^n) i j
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hz i) (matrix_pow_nonneg A hA n i j))

end OwnFitting

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_03714.main := OwnFitting.own_root
