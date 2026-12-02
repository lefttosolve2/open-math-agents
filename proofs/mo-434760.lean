import OMAStatements.S_mo_434760
import Mathlib

namespace W285A

open MvPolynomial

noncomputable def pe {k : Type*} [Field k] {n : ℕ} (g : Fin n → k)
    (R : MvPolynomial (Fin n ⊕ Fin n) k) : MvPolynomial (Fin n) k :=
  aeval (Sum.elim X (fun i => C (g i))) R

theorem eval_pe {k : Type*} [Field k] {n : ℕ} (g x : Fin n → k)
    (R : MvPolynomial (Fin n ⊕ Fin n) k) : eval x (pe g R) = eval (Sum.elim x g) R := by
  unfold pe
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => cases v <;> simp only [map_mul, hp, aeval_X, Sum.elim_inl, Sum.elim_inr, eval_X, eval_C]

theorem pe_mul_X {k : Type*} [Field k] {n : ℕ} (g : Fin n → k)
    (R : MvPolynomial (Fin n ⊕ Fin n) k) (v : Fin n ⊕ Fin n) :
    pe g (R * X v) = pe g R * Sum.elim X (fun i => C (g i)) v := by
  unfold pe; simp

theorem L1 {k : Type*} [Field k] {n : ℕ} (R : MvPolynomial (Fin n ⊕ Fin n) k) :
    ∃ s : Finset (MvPolynomial (Fin n) k), ∀ g, pe g R ∈ Submodule.span k (s : Set _) := by
  induction R using MvPolynomial.induction_on with
  | C a => exact ⟨{C a}, fun g => Submodule.subset_span (by unfold pe; simp)⟩
  | add p q hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    classical
    refine ⟨s ∪ t, fun g => ?_⟩
    have : pe g (p + q) = pe g p + pe g q := by unfold pe; simp
    rw [this]
    refine Submodule.add_mem _ (Submodule.span_mono ?_ (hs g)) (Submodule.span_mono ?_ (ht g))
    · intro z hz; simp only [Finset.coe_union]; exact Or.inl hz
    · intro z hz; simp only [Finset.coe_union]; exact Or.inr hz
  | mul_X p v hp =>
    obtain ⟨s, hs⟩ := hp
    classical
    cases v with
    | inl i =>
      refine ⟨s.image (fun z => z * X i), fun g => ?_⟩
      rw [pe_mul_X]
      simp only [Sum.elim_inl, Finset.coe_image]
      have h := Submodule.mem_map_of_mem (f := LinearMap.mulRight k (X i : MvPolynomial (Fin n) k)) (hs g)
      rw [Submodule.map_span] at h
      exact h
    | inr i =>
      refine ⟨s, fun g => ?_⟩
      rw [pe_mul_X]
      simp only [Sum.elim_inr]
      rw [mul_comm, C_mul']
      exact Submodule.smul_mem _ _ (hs g)

theorem L2 {k : Type*} [Field k] {n : ℕ} (R : MvPolynomial (Fin n ⊕ Fin n) k) :
    ∀ ψ : MvPolynomial (Fin n) k →ₗ[k] k, ∃ Q : MvPolynomial (Fin n) k,
      ∀ g, ψ (pe g R) = eval g Q := by
  induction R using MvPolynomial.induction_on with
  | C a => exact fun ψ => ⟨C (ψ (C a)), fun g => by unfold pe; simp⟩
  | add p q hp hq =>
    intro ψ
    obtain ⟨Q1, h1⟩ := hp ψ
    obtain ⟨Q2, h2⟩ := hq ψ
    refine ⟨Q1 + Q2, fun g => ?_⟩
    have : pe g (p + q) = pe g p + pe g q := by unfold pe; simp
    rw [this, map_add, h1, h2, map_add]
  | mul_X p v hp =>
    intro ψ
    cases v with
    | inl i =>
      obtain ⟨Q, hQ⟩ := hp (ψ.comp (LinearMap.mulRight k (X i : MvPolynomial (Fin n) k)))
      refine ⟨Q, fun g => ?_⟩
      rw [pe_mul_X, ← hQ g]
      simp
    | inr i =>
      obtain ⟨Q, hQ⟩ := hp ψ
      refine ⟨X i * Q, fun g => ?_⟩
      rw [pe_mul_X]
      simp only [Sum.elim_inr]
      rw [mul_comm, C_mul', map_smul, hQ g, map_mul, eval_X, smul_eq_mul]

end W285A

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_434760.main := by
  intro k _ _ n I V
  rintro ⟨grp, hmul, hinv⟩
  apply hinv
  intro i0
  choose p hp using hmul
  classical
  let E : MvPolynomial (Fin n) k →ₗ[k] (V → k) :=
    LinearMap.pi (fun x : V => (aeval x.val).toLinearMap)
  have hE : ∀ q x, E q x = eval x.val q := fun q x => by simp [E]
  let gen : V × Fin n → V → k := fun q x => (x * q.1).val q.2
  let W : Submodule k (V → k) := Submodule.span k (Set.range gen)
  have hgen : ∀ h : V, ∀ i, gen (h, i) = E (W285A.pe h.val (p i)) := by
    intro h i; funext x; rw [hE, W285A.eval_pe, hp]
  choose s hs using fun i => W285A.L1 (p i)
  let S := Finset.univ.biUnion s
  have hWle : W ≤ (Submodule.span k (S : Set _)).map E := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨h, i⟩, rfl⟩
    rw [hgen]
    apply Submodule.mem_map_of_mem
    refine Submodule.span_mono ?_ (hs i h.val)
    intro z hz
    simp only [S, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion]
    exact ⟨i, hz⟩
  have : FiniteDimensional k W := Submodule.finiteDimensional_of_le hWle
  have hinvar : ∀ g : V, W ≤ W.comap (LinearMap.funLeft k k (fun x : V => x * g)) := by
    intro g
    rw [Submodule.span_le]
    rintro _ ⟨⟨h, i⟩, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    apply Submodule.subset_span
    refine ⟨(g * h, i), ?_⟩
    funext x
    simp [gen, LinearMap.funLeft_apply, mul_assoc]
  let T : V → (W →ₗ[k] W) := fun g =>
    (LinearMap.funLeft k k (fun x : V => x * g)).restrict (hinvar g)
  have hT : ∀ g (f : W) x, ((T g f : W) : V → k) x = (f : V → k) (x * g) := fun g f x => rfl
  let b := Module.finBasis k W
  let A : V → Matrix (Fin (Module.finrank k W)) (Fin (Module.finrank k W)) k := fun g =>
    LinearMap.toMatrix b b (T g)
  have hAA : ∀ g : V, A g * A g⁻¹ = 1 := by
    intro g
    simp only [A]
    rw [← LinearMap.toMatrix_mul]
    have : T g * T g⁻¹ = 1 := by
      apply LinearMap.ext; intro f; apply Subtype.ext; funext x
      show ((T g (T g⁻¹ f) : W) : V → k) x = (f : V → k) x
      rw [hT, hT, mul_inv_cancel_right]
    rw [this, LinearMap.toMatrix_one]
  have hpoly : ∀ a j, ∃ Q : MvPolynomial (Fin n) k, ∀ g : V, A g a j = eval g.val Q := by
    intro a j
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (b.coord a)
    have hbj : (b j : V → k) ∈ LinearMap.range E := by
      obtain ⟨q, -, hq⟩ := hWle (b j).2
      exact ⟨q, hq⟩
    obtain ⟨B, hB⟩ := hbj
    obtain ⟨Q, hQ⟩ := W285A.L2 (bind₁ p B) (φ.comp E)
    refine ⟨Q, fun g => ?_⟩
    rw [← hQ g.val]
    simp only [A, LinearMap.toMatrix_apply]
    have h1 : ((T g (b j) : W) : V → k) = E (W285A.pe g.val (bind₁ p B)) := by
      funext x
      rw [hT, ← hB, hE, hE, W285A.eval_pe]
      have h := aeval_bind₁ (R := k) (Sum.elim x.val g.val) p B
      show aeval (x * g).val B = aeval (Sum.elim x.val g.val) (bind₁ p B)
      rw [h]
      congr 2
      funext i
      exact (hp i x g).symm
    have h2 : b.repr (T g (b j)) a = φ ((T g (b j) : W) : V → k) := by
      rw [← Module.Basis.coord_apply, ← hφ]; rfl
    rw [h2, h1]; rfl
  choose Qm hQm using hpoly
  have hAm : ∀ g : V, A g = (Matrix.of Qm).map (eval g.val) := fun g => by
    ext a j; simp [hQm]
  let D := (Matrix.of Qm).det
  have hD : ∀ g : V, eval g.val D = (A g).det := by
    intro g; rw [hAm, RingHom.map_det]; rfl
  have hDne : ∀ g : V, eval g.val D ≠ 0 := by
    intro g h
    rw [hD] at h
    have := congrArg Matrix.det (hAA g)
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  obtain ⟨c, hc⟩ : ∃ c : MvPolynomial (Fin n) k, ∀ g : V, eval g.val c * eval g.val D = 1 := by
    have htop : I ⊔ Ideal.span {D} = ⊤ := by
      rw [← Ideal.radical_eq_top, ← vanishingIdeal_zeroLocus_eq_radical (K := k)]
      rw [eq_top_iff]
      intro f _
      rw [mem_vanishingIdeal_iff]
      intro x hx
      exfalso
      rw [mem_zeroLocus_iff] at hx
      have hxV : ∀ q ∈ I, eval x q = 0 := fun q hq => by
        have := hx q (Ideal.mem_sup_left hq); simpa using this
      exact hDne ⟨x, hxV⟩ (by
        have := hx D (Ideal.mem_sup_right (Ideal.mem_span_singleton_self D)); simpa using this)
    have h1 : (1 : MvPolynomial (Fin n) k) ∈ I ⊔ Ideal.span {D} := by rw [htop]; trivial
    obtain ⟨a, ha, d, hd, had⟩ := Submodule.mem_sup.mp h1
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hd
    refine ⟨c, fun g => ?_⟩
    have := congrArg (eval g.val) had
    rw [map_add, g.2 a ha, zero_add, map_mul, map_one] at this
    exact this
  let ξ : W := ⟨gen (1, i0), Submodule.subset_span ⟨(1, i0), rfl⟩⟩
  let r := b.repr ξ
  refine ⟨∑ a, ∑ j, C (r j * (b a : V → k) 1) * c * (Matrix.of Qm).adjugate a j, fun x => ?_⟩
  have key : (x⁻¹).val i0 = ((T x⁻¹ ξ : W) : V → k) 1 := by
    rw [hT]; simp [ξ, gen]
  have hinvA : A x⁻¹ = (eval x.val c) • (Matrix.of Qm).adjugate.map (eval x.val) := by
    rw [← Matrix.inv_eq_right_inv (hAA x), Matrix.inv_def, ← hD]
    have hcx : Ring.inverse (eval x.val D) = eval x.val c := by
      rw [Ring.inverse_eq_inv', eq_comm, ← mul_eq_one_iff_eq_inv₀ (hDne x)]
      exact hc x
    rw [hcx, hAm]
    congr 1
    exact (RingHom.map_adjugate (eval x.val) (Matrix.of Qm)).symm
  rw [key, ← b.sum_repr (T x⁻¹ ξ), ← LinearMap.toMatrix_mulVec_repr b b]
  change _ = (((∑ a, (Matrix.mulVec (A x⁻¹) r) a • b a) : W) : V → k) 1
  rw [hinvA]
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, map_sum,
    map_mul, eval_C, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  ring
