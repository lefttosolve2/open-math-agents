import OMAStatements.S_mo_294369
import Mathlib

/-!
# Proof of MathOverflow 294369: Codifferential and pullbacks

For all smooth oriented `d`-dimensional Riemannian manifolds `(M, g)` and `(N, h)`, every smooth
map `f : M → N`, and every `1 ≤ k ≤ d`, we prove that Property 1 (`f^*` preserves coclosed
`k`-forms) implies Property 2 (`δ_{∇^{Λ_k(f^* TN)}}(⋀^k df) = 0`), establishing the pointwise
pairing identity `δ^M(f^* α) = ⟨f^* α, δ_∇(⋀^k df)⟩` for every `α ∈ Ω^k(N)` that is coclosed and
covariantly constant at `f(p)`, paired with the parallel volume form when `k = d` and with bumped
quadratic-normal-coordinate coclosed forms `α = δ^N(χ x^a e^{I'})` having `(∇^N α)_{f(p)} = 0` and
prescribed single basis value at `f(p)` when `1 ≤ k < d`.
-/

namespace OMA.Mo294369Proof
open OMA.S_mo_294369 Bundle Filter Set Function exteriorPower Equiv
open scoped Manifold ContDiff Bundle Topology
section LinearAlgebra
noncomputable def b_1 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d m : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (I : Fin m ↪o Fin d) : V [⋀^Fin m]→ₗ[ℝ] ℝ :=
  (Matrix.detRowAlternating : (Fin m → ℝ) [⋀^Fin m]→ₗ[ℝ] ℝ).compLinearMap (LinearMap.pi fun j => innerₛₗ ℝ (b (I j)))
lemma b_2 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d m : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (I : Fin m ↪o Fin d) (v : Fin m → V) : b_1 b I v = Matrix.det (Matrix.of fun i j : Fin m => inner ℝ (b (I j)) (v i)) :=
  rfl
lemma b_3 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d m : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (I J : Fin m ↪o Fin d) : b_1 b I (b ∘ J) = if I = J then 1 else 0 := by
  have h1 : ∀ i : Fin d, (innerₛₗ ℝ (b i)) (b i) = 1 := fun i => by
    simp [b.orthonormal.1 i]
  have h0 : ∀ ⦃i j : Fin d⦄, i ≠ j → (innerₛₗ ℝ (b i)) (b j) = 0 := fun i j hij => by
    simp [b.orthonormal.2 hij]
  have hpair : b_1 b I (b ∘ J) = exteriorPower.pairingDual ℝ V m (ιMulti ℝ m ((fun i => innerₛₗ ℝ (b i)) ∘ I)) (ιMulti ℝ m (b ∘ J)) := by
    rw [exteriorPower.pairingDual_ιMulti_ιMulti, b_2]
    rfl
  rw [hpair]
  split_ifs with hIJ
  · subst hIJ
    exact exteriorPower.pairingDual_apply_apply_eq_one b (fun i => innerₛₗ ℝ (b i)) h1 h0 m I
  · exact exteriorPower.pairingDual_apply_apply_eq_one_zero b (fun i => innerₛₗ ℝ (b i)) h0 m I J hIJ
lemma a_4 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : Type*} [AddCommGroup F] [Module ℝ F] {d m : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (α β : V [⋀^Fin m]→ₗ[ℝ] F)
    (h : ∀ I : Fin m ↪o Fin d, α (b ∘ I) = β (b ∘ I)) : α = β := by
  have hidx : ∀ idx : Fin m → Fin d, α (b ∘ idx) = β (b ∘ idx) := by
    intro idx
    by_cases hinj : Injective idx
    · let s : Finset (Fin d) := Finset.univ.image idx
      have hs : s.card = m := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      let I : Fin m ↪o Fin d := s.orderEmbOfFin hs
      have hsurj : ∀ i : Fin m, ∃ j : Fin m, I j = idx i := by
        intro i
        have hmem : idx i ∈ Set.range I := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_image_of_mem idx (Finset.mem_univ i)
        exact hmem
      choose g hg using hsurj
      have hginj : Injective g := fun i₁ i₂ heq => hinj (by rw [← hg i₁, ← hg i₂, heq])
      let σ : Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
      have hcomp : b ∘ idx = (b ∘ I) ∘ σ := by
        ext i; exact (congrArg b (hg i)).symm
      rw [hcomp, α.map_perm, β.map_perm, h I]
    · simp only [Injective, not_forall] at hinj
      rcases hinj with ⟨i, j, hij, hne⟩
      rw [α.map_eq_zero_of_eq _ (congrArg b hij) hne, β.map_eq_zero_of_eq _ (congrArg b hij) hne]
  ext v
  have hv : v = fun i => ∑ a : Fin d, inner ℝ (b a) (v i) • b a := by
    ext i; exact (b.sum_repr' (v i)).symm
  rw [hv]
  change α.toMultilinearMap (fun i => ∑ a : Fin d, inner ℝ (b a) (v i) • b a) =
    β.toMultilinearMap (fun i => ∑ a : Fin d, inner ℝ (b a) (v i) • b a)
  rw [MultilinearMap.map_sum, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have hsmul : ∀ γ : V [⋀^Fin m]→ₗ[ℝ] F, γ.toMultilinearMap (fun i => inner ℝ (b (idx i)) (v i) • b (idx i)) =
        (∏ i : Fin m, inner ℝ (b (idx i)) (v i)) • γ (b ∘ idx) := fun γ =>
    γ.map_smul_univ (fun i => inner ℝ (b (idx i)) (v i)) (b ∘ idx)
  rw [hsmul α, hsmul β, hidx idx]
lemma o_5 {α β : Type*} [LinearOrder α] [Finite α] [LinearOrder β] (f g : α ↪o β) (h : Set.range f = Set.range g) : f = g := by
  have : WellFoundedLT α := Finite.to_wellFoundedLT
  exact DFunLike.ext f g (funext_iff.mp ((StrictMono.range_inj f.strictMono g.strictMono).mp h))
lemma a_6 {ι V F : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup F] [Module ℝ F] {m : ℕ} (s : Finset ι) (f : ι → V [⋀^Fin m]→ₗ[ℝ] F) (v : Fin m → V) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, AlternatingMap.add_apply, ih, Finset.sum_insert ha]
lemma a_7 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d m : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (α : V [⋀^Fin m]→ₗ[ℝ] ℝ) : α = ∑ I : Fin m ↪o Fin d, α (b ∘ I) • b_1 b I := by
  refine a_4 b _ _ fun J => ?_
  rw [a_6]
  simp only [AlternatingMap.smul_apply, b_3, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single J (fun I _ hIJ => if_neg hIJ) (fun hJ => False.elim (hJ (Finset.mem_univ J))), if_pos rfl]
lemma f_8 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d m : ℕ} (b b' : OrthonormalBasis (Fin d) ℝ V) (α β : V [⋀^Fin m]→ₗ[ℝ] ℝ) : formInner b α β = formInner b' α β := by
  by_cases hd : d = 0
  · subst hd
    cases m with
    | zero =>
      have heq : ∀ idx : Fin 0 → Fin 0, (fun i => b (idx i)) = (fun i => b' (idx i)) :=
        fun _ => funext fun i => Fin.elim0 i
      simp [formInner, heq]
    | succ r =>
      have : IsEmpty (Fin (r + 1) → Fin 0) := ⟨fun f => Fin.elim0 (f 0)⟩
      simp [formInner]
  let d₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  have step : ∀ (k : ℕ) (hk : k ≤ m), ∑ idx : Fin m → Fin d, α (fun i => if (i : ℕ) < k then b' (idx i) else b (idx i)) * β (fun i => if (i : ℕ) < k then b' (idx i) else b (idx i)) = ∑ idx : Fin m → Fin d, α (b ∘ idx) * β (b ∘ idx) := by
    intro k hk
    induction k with
    | zero => simp; rfl
    | succ k ih =>
      have hk' : k < m := Nat.lt_of_succ_le hk
      let i₀ : Fin m := ⟨k, hk'⟩
      rw [← ih (le_of_lt hk')]
      let e : (Fin m → Fin d) ≃ Fin d × ({i : Fin m // i ≠ i₀} → Fin d) :=
        { toFun := fun idx => (idx i₀, fun j => idx j.1)
          invFun := fun p i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
          left_inv := fun idx => by
            ext i; dsimp; by_cases h : i = i₀ <;> simp [h]
          right_inv := fun p => by
            ext
            · simp
            · next j => simp [j.2] }
      rw [Fintype.sum_equiv e _ (fun p =>
          α (update (fun i => if (i : ℕ) < k then b' (e.symm p i) else b (e.symm p i)) i₀ (b' p.1)) *
          β (update (fun i => if (i : ℕ) < k then b' (e.symm p i) else b (e.symm p i)) i₀ (b' p.1)))
        (fun idx => by
          congr 1 <;> congr 1 <;> ext i
          · by_cases hi : i = i₀
            · subst hi; simp [e, i₀]
            · have hne : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
              have hiff : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
              simp [e, hi, hiff]
          · by_cases hi : i = i₀
            · subst hi; simp [e, i₀]
            · have hne : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
              have hiff : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
              simp [e, hi, hiff])]
      rw [Fintype.sum_equiv e _ (fun p =>
          α (update (fun i => if (i : ℕ) < k then b' (e.symm p i) else b (e.symm p i)) i₀ (b p.1)) *
          β (update (fun i => if (i : ℕ) < k then b' (e.symm p i) else b (e.symm p i)) i₀ (b p.1)))
        (fun idx => by
          congr 1 <;> congr 1 <;> ext i
          · by_cases hi : i = i₀
            · subst hi; simp [e, i₀]
            · simp [e, hi]
          · by_cases hi : i = i₀
            · subst hi; simp [e, i₀]
            · simp [e, hi])]
      rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun rest _ => ?_
      set w : Fin m → V := fun i => if (i : ℕ) < k then b' (if h : i = i₀ then d₀ else rest ⟨i, h⟩)
        else b (if h : i = i₀ then d₀ else rest ⟨i, h⟩)
      have hw : ∀ a : Fin d, (fun i : Fin m => if (i : ℕ) < k then b' (e.symm (a, rest) i) else b (e.symm (a, rest) i)) = update w i₀ (b a) := by
        intro a; ext i
        by_cases hi : i = i₀
        · subst hi; simp [e, i₀]
        · simp [w, e, hi]
      have hupd : ∀ (a : Fin d) (u : V), update (fun i : Fin m =>
            if (i : ℕ) < k then b' (e.symm (a, rest) i) else b (e.symm (a, rest) i))
            i₀ u = update w i₀ u := fun a u => by rw [hw a, update_idem]
      simp_rw [hupd]
      let fα : V →ₗ[ℝ] ℝ := α.toMultilinearMap.toLinearMap w i₀
      let fβ : V →ₗ[ℝ] ℝ := β.toMultilinearMap.toLinearMap w i₀
      change ∑ a : Fin d, fα (b' a) * fβ (b' a) = ∑ a : Fin d, fα (b a) * fβ (b a)
      have hparseval : ∑ a : Fin d, fα (b' a) * fβ (b' a) = ∑ c₁ : Fin d, ∑ c₂ : Fin d, (∑ a : Fin d, inner ℝ (b c₁) (b' a) * inner ℝ (b c₂) (b' a)) * (fα (b c₁) * fβ (b c₂)) := by
        have hexp : ∀ a : Fin d, b' a = ∑ c : Fin d, inner ℝ (b c) (b' a) • b c := fun a => (b.sum_repr' (b' a)).symm
        calc ∑ a : Fin d, fα (b' a) * fβ (b' a)
            = ∑ a : Fin d, (∑ c₁ : Fin d, inner ℝ (b c₁) (b' a) * fα (b c₁)) *
                (∑ c₂ : Fin d, inner ℝ (b c₂) (b' a) * fβ (b c₂)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              conv_lhs => rw [hexp a]
              simp [map_sum, map_smul]
          _ = ∑ a : Fin d, ∑ c₁ : Fin d, ∑ c₂ : Fin d,
                (inner ℝ (b c₁) (b' a) * inner ℝ (b c₂) (b' a)) * (fα (b c₁) * fβ (b c₂)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun c₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c₂ _ => ?_
              ring
          _ = _ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c₂ _ => by rw [Finset.sum_mul]
      rw [hparseval]
      have horth : ∀ c₁ c₂ : Fin d, ∑ a : Fin d, inner ℝ (b c₁) (b' a) * inner ℝ (b c₂) (b' a) = if c₁ = c₂ then 1 else 0 := by
        intro c₁ c₂
        have h1 := b'.sum_inner_mul_inner (b c₁) (b c₂)
        have h2 : ∑ a : Fin d, inner ℝ (b c₁) (b' a) * inner ℝ (b c₂) (b' a) =
            ∑ a : Fin d, inner ℝ (b c₁) (b' a) * inner ℝ (b' a) (b c₂) :=
          Finset.sum_congr rfl fun a _ => by rw [real_inner_comm (b' a) (b c₂)]
        rw [h2, h1]
        by_cases hc : c₁ = c₂
        · subst hc; simp [b.orthonormal.1 c₁]
        · simp [hc, b.orthonormal.2 hc]
      simp [horth]
  have hm := step m le_rfl
  simp only [Fin.is_lt, ↓reduceIte] at hm
  unfold formInner
  exact congrArg (((m.factorial : ℕ) : ℝ)⁻¹ * ·) hm.symm
lemma f_9 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d m : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (α β : V [⋀^Fin m]→ₗ[ℝ] ℝ) : formInner b α β = ∑ I : Fin m ↪o Fin d, α (b ∘ I) * β (b ∘ I) := by
  unfold formInner
  have hfact : ((m.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [inv_mul_eq_iff_eq_mul₀ hfact, mul_comm, Finset.sum_mul]
  let injSet : Finset (Fin m → Fin d) := Finset.univ.filter Injective
  have hsub : ∑ idx : Fin m → Fin d, α (b ∘ idx) * β (b ∘ idx) = ∑ idx ∈ injSet, α (b ∘ idx) * β (b ∘ idx) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot => ?_
    simp only [injSet, Finset.mem_filter, Finset.mem_univ, true_and, Injective, not_forall] at hnot
    rcases hnot with ⟨i, j, hij, hne⟩
    have hz : α (b ∘ idx) = 0 := α.map_eq_zero_of_eq _ (congrArg b hij) hne
    simp [hz]
  change ∑ idx : Fin m → Fin d, α (b ∘ idx) * β (b ∘ idx) = _
  rw [hsub]
  let emb : (Fin m ↪o Fin d) × Perm (Fin m) ↪ (Fin m → Fin d) := {
      toFun := fun p => p.1 ∘ p.2
      inj' := by
        rintro ⟨I₁, σ₁⟩ ⟨I₂, σ₂⟩ heq
        have hrange : Finset.univ.image I₁ = Finset.univ.image I₂ := by
          ext a
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨σ₂ (σ₁.symm i), (by simpa using congrFun heq (σ₁.symm i) : I₁ i = _).symm⟩
          · rintro ⟨i, rfl⟩
            exact ⟨σ₁ (σ₂.symm i), (by simpa using congrFun heq (σ₂.symm i) : _ = I₂ i)⟩
        have hI : I₁ = I₂ := by
          rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image, Finset.coe_univ,
            Set.image_univ, Set.image_univ] at hrange
          exact o_5 I₁ I₂ hrange
        subst hI
        have hσ : σ₁ = σ₂ := Equiv.ext fun i => I₁.injective (congrFun heq i)
        subst hσ; rfl }
  have himg : Finset.univ.map emb = injSet := by
    ext idx
    simp only [Finset.mem_map, Finset.mem_univ, true_and, injSet, Finset.mem_filter, emb]
    constructor
    · rintro ⟨⟨I, σ⟩, rfl⟩; exact I.injective.comp σ.injective
    · intro hinj
      let s : Finset (Fin d) := Finset.univ.image idx
      have hs : s.card = m := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      let I : Fin m ↪o Fin d := s.orderEmbOfFin hs
      have hsurj : ∀ i : Fin m, ∃ j : Fin m, I j = idx i := fun i => by
        have : idx i ∈ Set.range I := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem idx (Finset.mem_univ i)
        exact this
      choose g hg using hsurj
      let σ : Perm (Fin m) := Equiv.ofBijective g
        (Finite.injective_iff_bijective.mp fun i₁ i₂ h => hinj (by rw [← hg i₁, ← hg i₂, h]))
      exact ⟨(I, σ), funext fun i => hg i⟩
  rw [← himg, Finset.sum_map, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hterm : ∀ σ : Perm (Fin m), α (b ∘ emb (I, σ)) * β (b ∘ emb (I, σ)) = α (b ∘ I) * β (b ∘ I) := by
    intro σ
    change α ((b ∘ I) ∘ σ) * β ((b ∘ I) ∘ σ) = _
    rw [α.map_perm, β.map_perm]
    have hs : ((Perm.sign σ : ℤ) : ℝ) * ((Perm.sign σ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
    simp only [Units.smul_def, zsmul_eq_mul]
    calc (((Perm.sign σ : ℤ) : ℝ) * α (b ∘ I)) * (((Perm.sign σ : ℤ) : ℝ) * β (b ∘ I))
        = (((Perm.sign σ : ℤ) : ℝ) * ((Perm.sign σ : ℤ) : ℝ)) * (α (b ∘ I) * β (b ∘ I)) := by ring
      _ = α (b ∘ I) * β (b ∘ I) := by rw [hs, one_mul]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  exact mul_comm _ _
lemma f_a {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d m : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (I : Fin m ↪o Fin d) (α : V [⋀^Fin m]→ₗ[ℝ] ℝ) : formInner b (b_1 b I) α = α (b ∘ I) := by
  rw [f_9]
  simp [b_3]
noncomputable def c_b {d m : ℕ} (I : Fin m ↪o Fin d) : Fin (d - m) ↪o Fin d := (Finset.univ.image I)ᶜ.orderEmbOfFin (by
    rw [Finset.card_compl, Finset.card_image_of_injective _ I.injective, Fintype.card_fin, Finset.card_fin])
lemma m_c {d m : ℕ} (I : Fin m ↪o Fin d) (a : Fin d) : a ∈ Set.range (c_b I) ↔ a ∉ Set.range I := by
  rw [c_b, Finset.range_orderEmbOfFin]
  simp
lemma c_d {m n : ℕ} (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro heq
  have := congrArg Fin.val heq
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega
noncomputable def s_e {d m : ℕ} (h : m + (d - m) = d) (I : Fin m ↪o Fin d) : Perm (Fin d) := Equiv.ofBijective
    (fun r : Fin d => Fin.addCases (motive := fun _ => Fin d) I (c_b I) (Fin.cast h.symm r))
    (Finite.injective_iff_bijective.mp (by
      intro r₁ r₂ heq
      dsimp only at heq
      generalize hs₁ : Fin.cast h.symm r₁ = s₁ at heq
      generalize hs₂ : Fin.cast h.symm r₂ = s₂ at heq
      have hs : s₁ = s₂ := by
        induction s₁ using Fin.addCases with
        | left i₁ =>
          induction s₂ using Fin.addCases with
          | left i₂ =>
            rw [Fin.addCases_left, Fin.addCases_left] at heq
            exact congrArg (Fin.castAdd (d - m)) (I.injective heq)
          | right j₂ =>
            rw [Fin.addCases_left, Fin.addCases_right] at heq
            exact False.elim (((m_c I (I i₁)).mp ⟨j₂, heq.symm⟩) ⟨i₁, rfl⟩)
        | right j₁ =>
          induction s₂ using Fin.addCases with
          | left i₂ =>
            rw [Fin.addCases_right, Fin.addCases_left] at heq
            exact False.elim (((m_c I (I i₂)).mp ⟨j₁, heq⟩) ⟨i₂, rfl⟩)
          | right j₂ =>
            rw [Fin.addCases_right, Fin.addCases_right] at heq
            exact congrArg (Fin.natAdd m) ((c_b I).injective heq)
      exact (Fin.castOrderIso h.symm).injective (by
        change Fin.cast h.symm r₁ = Fin.cast h.symm r₂; rw [hs₁, hs₂, hs])))
lemma s_f {d m : ℕ} (h : m + (d - m) = d) (I : Fin m ↪o Fin d) (i : Fin m) : s_e h I (Fin.cast h (Fin.castAdd (d - m) i)) = I i := by
  simp [s_e]
lemma s_g {d m : ℕ} (h : m + (d - m) = d) (I : Fin m ↪o Fin d) (j : Fin (d - m)) : s_e h I (Fin.cast h (Fin.natAdd m j)) = c_b I j := by
  simp [s_e]
lemma w_h {V : Type*} [AddCommGroup V] [Module ℝ V] {m n d : ℕ} (h : m + n = d) (α : V [⋀^Fin m]→ₗ[ℝ] ℝ) (β : V [⋀^Fin n]→ₗ[ℝ] ℝ) (v : Fin d → V) (τ : Perm (Fin d)) :
    wedgeEval h α β (v ∘ τ) = ((Perm.sign τ : ℤ) : ℝ) * wedgeEval h α β v := by
  unfold wedgeEval
  have hrw : ((Perm.sign τ : ℤ) : ℝ) * (((m.factorial * n.factorial : ℕ) : ℝ)⁻¹ * ∑ σ : Perm (Fin d), ((Perm.sign σ : ℤ) : ℝ) * α (fun i => v (σ (Fin.cast h (Fin.castAdd n i)))) * β (fun j => v (σ (Fin.cast h (Fin.natAdd m j))))) =
      ((m.factorial * n.factorial : ℕ) : ℝ)⁻¹ * ∑ σ : Perm (Fin d), ((Perm.sign τ : ℤ) : ℝ) * (((Perm.sign σ : ℤ) : ℝ) *
            α (fun i => v (σ (Fin.cast h (Fin.castAdd n i)))) *
            β (fun j => v (σ (Fin.cast h (Fin.natAdd m j))))) := by
    rw [← Finset.mul_sum]; ring
  rw [hrw]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  have hs : ((Perm.sign (Equiv.mulLeft τ σ) : ℤ) : ℝ) = ((Perm.sign τ : ℤ) : ℝ) * ((Perm.sign σ : ℤ) : ℝ) := by
    change ((Perm.sign (τ * σ) : ℤ) : ℝ) = _
    rw [Perm.sign_mul, Units.val_mul, Int.cast_mul]
  have hτ2 : ((Perm.sign τ : ℤ) : ℝ) * ((Perm.sign τ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign τ) with h' | h' <;> simp [h']
  have happ : ∀ r, (v ∘ τ) (σ r) = v (Equiv.mulLeft τ σ r) := fun _ => rfl
  simp only [hs, happ]
  calc ((Perm.sign σ : ℤ) : ℝ) * α (fun i => v (Equiv.mulLeft τ σ (Fin.cast h (Fin.castAdd n i)))) *
        β (fun j => v (Equiv.mulLeft τ σ (Fin.cast h (Fin.natAdd m j))))
      = (((Perm.sign τ : ℤ) : ℝ) * ((Perm.sign τ : ℤ) : ℝ)) * (((Perm.sign σ : ℤ) : ℝ) *
          α (fun i => v (Equiv.mulLeft τ σ (Fin.cast h (Fin.castAdd n i)))) *
          β (fun j => v (Equiv.mulLeft τ σ (Fin.cast h (Fin.natAdd m j))))) := by
        rw [hτ2, one_mul]
    _ = _ := by ring
noncomputable def w_i {V : Type*} [AddCommGroup V] [Module ℝ V] {m n d : ℕ} (h : m + n = d) (α : V [⋀^Fin m]→ₗ[ℝ] ℝ) (β : V [⋀^Fin n]→ₗ[ℝ] ℝ) : V [⋀^Fin d]→ₗ[ℝ] ℝ :=
  AlternatingMap.mk (MultilinearMap.mk (wedgeEval h α β) (fun v i x y => by
        classical
        unfold wedgeEval
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hi : ∃ a : Fin m, σ (Fin.cast h (Fin.castAdd n a)) = i
        · rcases hi with ⟨a, ha⟩
          have hβ : ∀ z, (fun j => update v i z (σ (Fin.cast h (Fin.natAdd m j)))) = (fun j => v (σ (Fin.cast h (Fin.natAdd m j)))) := by
            intro z; ext j
            have hne : σ (Fin.cast h (Fin.natAdd m j)) ≠ i := by
              rw [← ha]; intro heq
              have := (Fin.castOrderIso h).injective (σ.injective heq)
              exact c_d a j this.symm
            simp [hne]
          have hα : ∀ z, (fun a' => update v i z (σ (Fin.cast h (Fin.castAdd n a')))) = update (fun a' => v (σ (Fin.cast h (Fin.castAdd n a')))) a z := by
            intro z; ext a'
            by_cases ha' : a' = a
            · subst ha'; simp [ha]
            · have hne : σ (Fin.cast h (Fin.castAdd n a')) ≠ i := by
                rw [← ha]; intro heq
                exact ha' ((Fin.castAdd_injective m n) ((Fin.castOrderIso h).injective (σ.injective heq)))
              simp [ha', hne]
          simp only [hα, hβ, α.map_update_add]; ring
        · push Not at hi
          have hα : ∀ z, (fun a' => update v i z (σ (Fin.cast h (Fin.castAdd n a')))) = (fun a' => v (σ (Fin.cast h (Fin.castAdd n a')))) := fun z => by
            ext a'; simp [hi a']
          obtain ⟨b, hb⟩ : ∃ b : Fin n, σ (Fin.cast h (Fin.natAdd m b)) = i := by
            let r := Fin.cast h.symm (σ.symm i)
            have hr : σ (Fin.cast h r) = i := by simp [r]
            revert hr
            exact Fin.addCases (fun a ha => False.elim (hi a ha)) (fun b hb => ⟨b, hb⟩) r
          have hβ : ∀ z, (fun b' => update v i z (σ (Fin.cast h (Fin.natAdd m b')))) = update (fun b' => v (σ (Fin.cast h (Fin.natAdd m b')))) b z := by
            intro z; ext b'
            by_cases hb' : b' = b
            · subst hb'; simp [hb]
            · have hne : σ (Fin.cast h (Fin.natAdd m b')) ≠ i := by
                rw [← hb]; intro heq
                exact hb' ((Fin.natAdd_injective n m) ((Fin.castOrderIso h).injective (σ.injective heq)))
              simp [hb', hne]
          simp only [hα, hβ, β.map_update_add]; ring)
      (fun v i c => by
        intro x
        classical
        unfold wedgeEval
        rw [smul_eq_mul, ← mul_assoc, mul_comm c, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hi : ∃ a : Fin m, σ (Fin.cast h (Fin.castAdd n a)) = i
        · rcases hi with ⟨a, ha⟩
          have hβ : (fun j => update v i (c • x) (σ (Fin.cast h (Fin.natAdd m j)))) = (fun j => v (σ (Fin.cast h (Fin.natAdd m j)))) := by
            ext j
            have hne : σ (Fin.cast h (Fin.natAdd m j)) ≠ i := by
              rw [← ha]; intro heq
              have := (Fin.castOrderIso h).injective (σ.injective heq)
              exact c_d a j this.symm
            simp [hne]
          have hα : (fun a' => update v i (c • x) (σ (Fin.cast h (Fin.castAdd n a')))) = update (fun a' => v (σ (Fin.cast h (Fin.castAdd n a')))) a (c • x) := by
            ext a'
            by_cases ha' : a' = a
            · subst ha'; simp [ha]
            · have hne : σ (Fin.cast h (Fin.castAdd n a')) ≠ i := by
                rw [← ha]; intro heq
                exact ha' ((Fin.castAdd_injective m n) ((Fin.castOrderIso h).injective (σ.injective heq)))
              simp [ha', hne]
          have hsm := α.map_update_smul (fun a' => v (σ (Fin.cast h (Fin.castAdd n a')))) a c x
          have hαx : (fun a' => update v i x (σ (Fin.cast h (Fin.castAdd n a')))) = update (fun a' => v (σ (Fin.cast h (Fin.castAdd n a')))) a x := by
            ext a'
            by_cases ha' : a' = a
            · subst ha'; simp [ha]
            · have hne : σ (Fin.cast h (Fin.castAdd n a')) ≠ i := by
                rw [← ha]; intro heq
                exact ha' ((Fin.castAdd_injective m n) ((Fin.castOrderIso h).injective (σ.injective heq)))
              simp [ha', hne]
          have hβx : (fun j => update v i x (σ (Fin.cast h (Fin.natAdd m j)))) = (fun j => v (σ (Fin.cast h (Fin.natAdd m j)))) := by
            ext j
            have hne : σ (Fin.cast h (Fin.natAdd m j)) ≠ i := by
              rw [← ha]; intro heq
              exact c_d a j ((Fin.castOrderIso h).injective (σ.injective heq)).symm
            simp [hne]
          rw [hα, hβ, hαx, hβx, hsm, smul_eq_mul]; ring
        · push Not at hi
          have hα : ∀ z, (fun a' => update v i z (σ (Fin.cast h (Fin.castAdd n a')))) = (fun a' => v (σ (Fin.cast h (Fin.castAdd n a')))) := fun z => by
            ext a'; simp [hi a']
          obtain ⟨b, hb⟩ : ∃ b : Fin n, σ (Fin.cast h (Fin.natAdd m b)) = i := by
            let r := Fin.cast h.symm (σ.symm i)
            have hr : σ (Fin.cast h r) = i := by simp [r]
            revert hr
            exact Fin.addCases (fun a ha => False.elim (hi a ha)) (fun b hb => ⟨b, hb⟩) r
          have hβ : ∀ z, (fun b' => update v i z (σ (Fin.cast h (Fin.natAdd m b')))) = update (fun b' => v (σ (Fin.cast h (Fin.natAdd m b')))) b z := fun z => by
            ext b'
            by_cases hb' : b' = b
            · subst hb'; simp [hb]
            · have hne : σ (Fin.cast h (Fin.natAdd m b')) ≠ i := by
                rw [← hb]; intro heq
                exact hb' ((Fin.natAdd_injective n m) ((Fin.castOrderIso h).injective (σ.injective heq)))
              simp [hb', hne]
          have hsm := β.map_update_smul (fun b' => v (σ (Fin.cast h (Fin.natAdd m b')))) b c x
          rw [hα, hβ, hα, hβ, hsm, smul_eq_mul]; ring))
    (fun v i j hv hij => by
      classical
      have hswap : v ∘ Equiv.swap i j = v := by
        ext r
        by_cases hri : r = i
        · subst hri; simp [hv]
        · by_cases hrj : r = j
          · subst hrj; simp [hv.symm]
          · simp [Equiv.swap_apply_of_ne_of_ne hri hrj]
      have h1 := w_h h α β v (Equiv.swap i j)
      rw [hswap, Perm.sign_swap hij] at h1
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h1
      linarith)
lemma w_j {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d m : ℕ} (h : m + (d - m) = d) (b : OrthonormalBasis (Fin d) ℝ V) (I J : Fin m ↪o Fin d) :
    wedgeEval h (b_1 b I) (b_1 b (c_b J)) b = if I = J then ((Perm.sign (s_e h I) : ℤ) : ℝ) else 0 := by
  have eval_range : ∀ (p : ℕ) (K : Fin p ↪o Fin d) (f : Fin p → Fin d), b_1 b K (b ∘ f) ≠ 0 → Set.range f = Set.range K := by
    intro p K f hne
    have hinj : Injective f := by
      by_contra hni
      simp only [Injective, not_forall] at hni
      rcases hni with ⟨i, j, hij, hne'⟩
      exact hne ((b_1 b K).map_eq_zero_of_eq _ (congrArg b hij) hne')
    let s : Finset (Fin d) := Finset.univ.image f
    have hs : s.card = p := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let L : Fin p ↪o Fin d := s.orderEmbOfFin hs
    have hsurj : ∀ i, ∃ j, L j = f i := fun i => by
      have : f i ∈ Set.range L := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
      exact this
    choose g hg using hsurj
    let τ : Perm (Fin p) := Equiv.ofBijective g
      (Finite.injective_iff_bijective.mp fun i₁ i₂ he => hinj (by rw [← hg i₁, ← hg i₂, he]))
    have hcomp : b ∘ f = (b ∘ L) ∘ τ := funext fun i => (congrArg b (hg i)).symm
    rw [hcomp, (b_1 b K).map_perm, b_3] at hne
    have hKL : K = L := by by_contra h'; simp [h'] at hne
    subst hKL
    rw [Finset.range_orderEmbOfFin]
    ext a; simp [s]
  split_ifs with hIJ
  · subst hIJ
    unfold wedgeEval
    have hfact : ((m.factorial * (d - m).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero m.factorial_ne_zero (d - m).factorial_ne_zero)
    rw [inv_mul_eq_iff_eq_mul₀ hfact]
    let fsum : Fin m ⊕ Fin (d - m) ≃ Fin d := finSumFinEquiv.trans (Fin.castOrderIso h).toEquiv
    let e : Perm (Fin m) × Perm (Fin (d - m)) ↪ Perm (Fin d) := {
        toFun := fun p =>
          (s_e h I) * (Equiv.permCongr fsum (Perm.sumCongr p.1 p.2))
        inj' := by
          rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
          have h2 := (Equiv.permCongr fsum).injective (mul_left_cancel heq)
          refine Prod.ext (Equiv.ext fun i => ?_) (Equiv.ext fun j => ?_)
          · have := Equiv.congr_fun h2 (Sum.inl i); simpa using this
          · have := Equiv.congr_fun h2 (Sum.inr j); simpa using this }
    have he_left : ∀ p i, e p (Fin.cast h (Fin.castAdd (d - m) i)) = I (p.1 i) := fun p i => by
      change s_e h I (fsum (Perm.sumCongr p.1 p.2 (fsum.symm (fsum (Sum.inl i))))) = I (p.1 i)
      simp [fsum, s_f]
    have he_right : ∀ p j, e p (Fin.cast h (Fin.natAdd m j)) = c_b I (p.2 j) := fun p j => by
      change s_e h I (fsum (Perm.sumCongr p.1 p.2 (fsum.symm (fsum (Sum.inr j))))) = c_b I (p.2 j)
      simp [fsum, s_g]
    have hsub : ∑ σ : Perm (Fin d), ((Perm.sign σ : ℤ) : ℝ) * b_1 b I (fun i => b (σ (Fin.cast h (Fin.castAdd (d - m) i)))) * b_1 b (c_b I) (fun j => b (σ (Fin.cast h (Fin.natAdd m j)))) = ∑ σ ∈ Finset.univ.map e, ((Perm.sign σ : ℤ) : ℝ) *
          b_1 b I (fun i => b (σ (Fin.cast h (Fin.castAdd (d - m) i)))) *
          b_1 b (c_b I) (fun j => b (σ (Fin.cast h (Fin.natAdd m j)))) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
      by_contra hnz
      have hα : b_1 b I (fun i => b (σ (Fin.cast h (Fin.castAdd (d - m) i)))) ≠ 0 := fun hz => hnz (by simp [hz])
      have hβ : b_1 b (c_b I) (fun j => b (σ (Fin.cast h (Fin.natAdd m j)))) ≠ 0 := fun hz => hnz (by simp [hz])
      have hrα := eval_range m I (fun i => σ (Fin.cast h (Fin.castAdd (d - m) i))) hα
      have hrβ := eval_range (d - m) (c_b I) (fun j => σ (Fin.cast h (Fin.natAdd m j))) hβ
      have hτ₁ : ∀ i : Fin m, ∃ i', I i' = σ (Fin.cast h (Fin.castAdd (d - m) i)) := fun i => by
        rw [← Set.mem_range, ← hrα]; exact ⟨i, rfl⟩
      have hτ₂ : ∀ j : Fin (d - m), ∃ j', c_b I j' = σ (Fin.cast h (Fin.natAdd m j)) :=
        fun j => by rw [← Set.mem_range, ← hrβ]; exact ⟨j, rfl⟩
      choose g₁ hg₁ using hτ₁
      choose g₂ hg₂ using hτ₂
      let τ₁ : Perm (Fin m) := Equiv.ofBijective g₁ (Finite.injective_iff_bijective.mp fun i₁ i₂ he =>
          (Fin.castAdd_injective m (d - m)) ((Fin.castOrderIso h).injective (σ.injective (by
              have h1' := hg₁ i₁; have h2' := hg₁ i₂; rw [he] at h1'; exact h1'.symm.trans h2'))))
      let τ₂ : Perm (Fin (d - m)) := Equiv.ofBijective g₂ (Finite.injective_iff_bijective.mp fun j₁ j₂ he =>
          (Fin.natAdd_injective (d - m) m) ((Fin.castOrderIso h).injective (σ.injective (by
              have h1' := hg₂ j₁; have h2' := hg₂ j₂; rw [he] at h1'; exact h1'.symm.trans h2'))))
      apply hnot
      rw [Finset.mem_map]
      refine ⟨(τ₁, τ₂), Finset.mem_univ _, Equiv.ext fun r => ?_⟩
      let s := Fin.cast h.symm r
      have hr : r = Fin.cast h s := by simp [s]
      rw [hr]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) s
      · rw [he_left]; exact hg₁ i
      · rw [he_right]; exact hg₂ j
    rw [hsub, Finset.sum_map]
    have hterm : ∀ p : Perm (Fin m) × Perm (Fin (d - m)), ((Perm.sign (e p) : ℤ) : ℝ) * b_1 b I (fun i => b (e p (Fin.cast h (Fin.castAdd (d - m) i)))) * b_1 b (c_b I) (fun j => b (e p (Fin.cast h (Fin.natAdd m j)))) =
        ((Perm.sign (s_e h I) : ℤ) : ℝ) := by
      rintro ⟨τ₁, τ₂⟩
      have hsign : Perm.sign (e (τ₁, τ₂)) = Perm.sign (s_e h I) * Perm.sign τ₁ * Perm.sign τ₂ := by
        change Perm.sign (s_e h I * Equiv.permCongr fsum (Perm.sumCongr τ₁ τ₂)) = _
        rw [Perm.sign_mul, Perm.sign_permCongr, Perm.sign_sumCongr, ← mul_assoc]
      have h1 : (fun i => b (e (τ₁, τ₂) (Fin.cast h (Fin.castAdd (d - m) i)))) = (b ∘ I) ∘ τ₁ :=
        funext fun i => congrArg b (he_left (τ₁, τ₂) i)
      have h2 : (fun j => b (e (τ₁, τ₂) (Fin.cast h (Fin.natAdd m j)))) = (b ∘ c_b I) ∘ τ₂ :=
        funext fun j => congrArg b (he_right (τ₁, τ₂) j)
      rw [h1, h2, (b_1 b I).map_perm, (b_1 b (c_b I)).map_perm, b_3, b_3, hsign]
      simp only [↓reduceIte, Units.smul_def, zsmul_eq_mul, mul_one, Units.val_mul, Int.cast_mul]
      have hs₁ : ((Perm.sign τ₁ : ℤ) : ℝ) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Perm.sign τ₁) with h' | h' <;> simp [h']
      have hs₂ : ((Perm.sign τ₂ : ℤ) : ℝ) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Perm.sign τ₂) with h' | h' <;> simp [h']
      calc (((Perm.sign (s_e h I) : ℤ) : ℝ) * ((Perm.sign τ₁ : ℤ) : ℝ) * ((Perm.sign τ₂ : ℤ) : ℝ)) *
            ((Perm.sign τ₁ : ℤ) : ℝ) * ((Perm.sign τ₂ : ℤ) : ℝ)
          = ((Perm.sign (s_e h I) : ℤ) : ℝ) * (((Perm.sign τ₁ : ℤ) : ℝ) ^ 2) * (((Perm.sign τ₂ : ℤ) : ℝ) ^ 2) := by ring
        _ = ((Perm.sign (s_e h I) : ℤ) : ℝ) := by rw [hs₁, hs₂]; ring
    simp [hterm, Fintype.card_prod, Fintype.card_perm, Nat.cast_mul]
  · unfold wedgeEval
    convert mul_zero _
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_contra hnz
    have hα : b_1 b I (fun i => b (σ (Fin.cast h (Fin.castAdd (d - m) i)))) ≠ 0 := fun hz => hnz (by simp [hz])
    have hβ : b_1 b (c_b J) (fun j => b (σ (Fin.cast h (Fin.natAdd m j)))) ≠ 0 := fun hz => hnz (by simp [hz])
    have hrα := eval_range m I _ hα
    have hrβ := eval_range (d - m) (c_b J) _ hβ
    have hsub : Set.range I ⊆ Set.range J := by
      rintro a ⟨i, rfl⟩
      by_contra haJ
      have haC : I i ∈ Set.range (c_b J) := (m_c J (I i)).mpr haJ
      obtain ⟨i', hi'⟩ : ∃ i', σ (Fin.cast h (Fin.castAdd (d - m) i')) = I i := by
        rw [← Set.mem_range, hrα]; exact ⟨i, rfl⟩
      rw [← hrβ] at haC
      rcases haC with ⟨j', hj'⟩
      have heq := (Fin.castOrderIso h).injective (σ.injective (hi'.trans hj'.symm))
      exact c_d i' j' heq
    have hcard : (Finset.univ.image I) = (Finset.univ.image J) := by
      refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
      · simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha ⊢
        exact hsub ha
      · rw [Finset.card_image_of_injective _ I.injective, Finset.card_image_of_injective _ J.injective]
    have hrange : Set.range I = Set.range J := by
      ext a; simpa using Finset.ext_iff.mp hcard a
    exact hIJ (o_5 I J hrange)
noncomputable def s_k {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d m : ℕ} (h : m + (d - m) = d) (b : OrthonormalBasis (Fin d) ℝ V) (s₀ : ℝ) :
    (V [⋀^Fin m]→ₗ[ℝ] ℝ) →ₗ[ℝ] (V [⋀^Fin (d - m)]→ₗ[ℝ] ℝ) where
  toFun α := ∑ I : Fin m ↪o Fin d, (s₀ * ((Perm.sign (s_e h I) : ℤ) : ℝ) * α (b ∘ I)) • b_1 b (c_b I)
  map_add' α₁ α₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [AlternatingMap.add_apply, ← add_smul]; congr 1; ring
  map_smul' c α := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [AlternatingMap.smul_apply, smul_eq_mul, smul_smul]; congr 1; ring
lemma w_l {V : Type*} [AddCommGroup V] [Module ℝ V] {m n d : ℕ} (h : m + n = d) (α : V [⋀^Fin m]→ₗ[ℝ] ℝ) (β₁ β₂ : V [⋀^Fin n]→ₗ[ℝ] ℝ) (v : Fin d → V) : wedgeEval h α (β₁ + β₂) v = wedgeEval h α β₁ v + wedgeEval h α β₂ v := by
  unfold wedgeEval
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun σ _ => by simp [mul_add]
lemma w_m {V : Type*} [AddCommGroup V] [Module ℝ V] {m n d : ℕ} (h : m + n = d) (α : V [⋀^Fin m]→ₗ[ℝ] ℝ) (c : ℝ) (β : V [⋀^Fin n]→ₗ[ℝ] ℝ) (v : Fin d → V) : wedgeEval h α (c • β) v = c * wedgeEval h α β v := by
  unfold wedgeEval
  rw [← mul_assoc, mul_comm c, mul_assoc]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => by
    simp only [AlternatingMap.smul_apply, smul_eq_mul]; ring
lemma w_n {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} {m n d : ℕ} (h : m + n = d) (α : V [⋀^Fin m]→ₗ[ℝ] ℝ) (s : Finset ι) (β : ι → V [⋀^Fin n]→ₗ[ℝ] ℝ) (v : Fin d → V) :
    wedgeEval h α (∑ i ∈ s, β i) v = ∑ i ∈ s, wedgeEval h α (β i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wedgeEval]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, w_l, ih, Finset.sum_insert ha]
lemma w_o {V : Type*} [AddCommGroup V] [Module ℝ V] {m n d : ℕ} (h : m + n = d) (α₁ α₂ : V [⋀^Fin m]→ₗ[ℝ] ℝ) (β : V [⋀^Fin n]→ₗ[ℝ] ℝ) (v : Fin d → V) : wedgeEval h (α₁ + α₂) β v = wedgeEval h α₁ β v + wedgeEval h α₂ β v := by
  unfold wedgeEval
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun σ _ => by simp [add_mul, mul_add]
lemma w_p {V : Type*} [AddCommGroup V] [Module ℝ V] {m n d : ℕ} (h : m + n = d) (c : ℝ) (α : V [⋀^Fin m]→ₗ[ℝ] ℝ) (β : V [⋀^Fin n]→ₗ[ℝ] ℝ) (v : Fin d → V) : wedgeEval h (c • α) β v = c * wedgeEval h α β v := by
  unfold wedgeEval
  rw [← mul_assoc, mul_comm c, mul_assoc]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => by
    simp only [AlternatingMap.smul_apply, smul_eq_mul]; ring
lemma w_q {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} {m n d : ℕ} (h : m + n = d) (s : Finset ι) (α : ι → V [⋀^Fin m]→ₗ[ℝ] ℝ) (β : V [⋀^Fin n]→ₗ[ℝ] ℝ) (v : Fin d → V) :
    wedgeEval h (∑ i ∈ s, α i) β v = ∑ i ∈ s, wedgeEval h (α i) β v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wedgeEval]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, w_o, ih, Finset.sum_insert ha]
lemma w_r {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d m : ℕ} (h : m + (d - m) = d) (b b' : OrthonormalBasis (Fin d) ℝ V) (volx : V [⋀^Fin d]→ₗ[ℝ] ℝ) (hvol : |volx b| = 1) (α β : V [⋀^Fin m]→ₗ[ℝ] ℝ) (v : Fin d → V) :
    wedgeEval h β (s_k h b (volx b) α) v = formInner b' β α * volx v := by
  rw [f_8 b' b]
  suffices htop : w_i h β (s_k h b (volx b) α) = formInner b β α • volx from
    DFunLike.congr_fun htop v
  refine a_4 b _ _ fun K => ?_
  have hK : K = RelEmbedding.refl (· ≤ ·) := by
    have hsurj : Surjective K := Finite.injective_iff_bijective.mp K.injective |>.2
    exact o_5 K (RelEmbedding.refl (· ≤ ·)) (by rw [hsurj.range_eq]; ext x; simp)
  subst hK
  change wedgeEval h β (s_k h b (volx b) α) b = formInner b β α * volx b
  have hβ := a_7 b β
  conv_lhs => rw [hβ]
  rw [w_q, f_9, Finset.sum_mul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [w_p]
  simp only [s_k, LinearMap.coe_mk, AddHom.coe_mk, w_n, w_m, w_j]
  rw [Finset.sum_eq_single J (fun I _ hIJ => by simp [Ne.symm hIJ]) (fun hJ => False.elim (hJ (Finset.mem_univ J)))]
  simp only [↓reduceIte]
  have hs : ((Perm.sign (s_e h J) : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Perm.sign (s_e h J)) with h' | h' <;> simp [h']
  have _ := hvol
  calc β (b ∘ J) * (volx b * ((Perm.sign (s_e h J) : ℤ) : ℝ) * α (b ∘ J) * ((Perm.sign (s_e h J) : ℤ) : ℝ))
      = β (b ∘ J) * α (b ∘ J) * volx b * (((Perm.sign (s_e h J) : ℤ) : ℝ) ^ 2) := by ring
    _ = β (b ∘ J) * α (b ∘ J) * volx b := by rw [hs, mul_one]
lemma e_s {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d m : ℕ} (h : m + (d - m) = d) (b : OrthonormalBasis (Fin d) ℝ V) (volx : V [⋀^Fin d]→ₗ[ℝ] ℝ) (hvol : |volx b| = 1)
    (α : V [⋀^Fin m]→ₗ[ℝ] ℝ) (γ : V [⋀^Fin (d - m)]→ₗ[ℝ] ℝ) (hγ : ∀ β v, wedgeEval h β γ v = formInner b β α * volx v) :
    γ = s_k h b (volx b) α := by
  refine a_4 b _ _ fun L => ?_
  have hsurj : ∃ I : Fin m ↪o Fin d, c_b I = L := by
    let s : Finset (Fin d) := (Finset.univ.image L)ᶜ
    have hs : s.card = m := by
      rw [Finset.card_compl, Finset.card_image_of_injective _ L.injective, Fintype.card_fin, Finset.card_fin]; omega
    let I : Fin m ↪o Fin d := s.orderEmbOfFin hs
    refine ⟨I, ?_⟩
    have hr : Set.range (c_b I) = Set.range L := by
      ext a
      rw [m_c, Finset.range_orderEmbOfFin]
      simp [s]
    exact o_5 (c_b I) L hr
  rcases hsurj with ⟨I, rfl⟩
  have hdiff : wedgeEval h (b_1 b I) (γ - s_k h b (volx b) α) b = 0 := by
    have h1 := hγ (b_1 b I) b
    have h2 := w_r h b b volx hvol α (b_1 b I) b
    have hsub : γ - s_k h b (volx b) α = γ + (-1 : ℝ) • s_k h b (volx b) α := by
      ext v; simp [sub_eq_add_neg]
    rw [hsub, w_l, w_m, h1, h2]; ring
  set δ := γ - s_k h b (volx b) α
  have hδexp := a_7 b δ
  have hdiff' : wedgeEval h (b_1 b I) (∑ K : Fin (d - m) ↪o Fin d, δ (b ∘ K) • b_1 b K) b = 0 := hδexp ▸ hdiff
  rw [w_n] at hdiff'
  have hexp : ∑ K : Fin (d - m) ↪o Fin d, wedgeEval h (b_1 b I) (δ (b ∘ K) • b_1 b K) b = δ (b ∘ c_b I) * ((Perm.sign (s_e h I) : ℤ) : ℝ) := by
    rw [Finset.sum_eq_single (c_b I)]
    · rw [w_m, w_j]; simp
    · intro K _ hK
      obtain ⟨J, rfl⟩ : ∃ J : Fin m ↪o Fin d, c_b J = K := by
        let s : Finset (Fin d) := (Finset.univ.image K)ᶜ
        have hs : s.card = m := by
          rw [Finset.card_compl, Finset.card_image_of_injective _ K.injective, Fintype.card_fin, Finset.card_fin]; omega
        let J : Fin m ↪o Fin d := s.orderEmbOfFin hs
        refine ⟨J, o_5 (c_b J) K (by
          ext a; rw [m_c, Finset.range_orderEmbOfFin]; simp [s])⟩
      have hIJ : I ≠ J := fun he => hK (congrArg c_b he).symm
      rw [w_m, w_j, if_neg hIJ, mul_zero]
    · intro h'; exact False.elim (h' (Finset.mem_univ _))
  rw [hexp] at hdiff'
  have hsnz : ((Perm.sign (s_e h I) : ℤ) : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or (Perm.sign (s_e h I)) with h' | h' <;> simp [h']
  have hδ0 : δ (b ∘ c_b I) = 0 := (mul_eq_zero.mp hdiff').resolve_right hsnz
  exact sub_eq_zero.mp hδ0
lemma e_t {m n d : ℕ} (h₁ : m + n = d) (h₂ : n + m = d) : ∃ ε : ℝ, ε * ε = 1 ∧ ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (α : V [⋀^Fin m]→ₗ[ℝ] ℝ) (β : V [⋀^Fin n]→ₗ[ℝ] ℝ) (v : Fin d → V), wedgeEval h₂ β α v = ε * wedgeEval h₁ α β v := by
  let blockSwap : Perm (Fin d) := (finSumFinEquiv.trans (Fin.castOrderIso h₂).toEquiv).symm.trans
      ((Equiv.sumComm (Fin n) (Fin m)).trans (finSumFinEquiv.trans (Fin.castOrderIso h₁).toEquiv))
  refine ⟨((Perm.sign blockSwap : ℤ) : ℝ), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Perm.sign blockSwap) with hs | hs <;> simp [hs]
  · intro V _ _ α β v
    unfold wedgeEval
    rw [Nat.mul_comm n.factorial m.factorial, ← mul_assoc, mul_comm ((Perm.sign blockSwap : ℤ) : ℝ), mul_assoc]
    congr 1; rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight blockSwap.symm) _ _ fun σ => ?_
    have hm : Equiv.mulRight blockSwap.symm σ = σ * blockSwap.symm := rfl
    have hsb : σ * blockSwap.symm * blockSwap = σ := Equiv.ext fun x => by simp
    have hs : ((Perm.sign σ : ℤ) : ℝ) = ((Perm.sign (σ * blockSwap.symm) : ℤ) : ℝ) * ((Perm.sign blockSwap : ℤ) : ℝ) := by
      conv_lhs => rw [← hsb]
      rw [Perm.sign_mul, Units.val_mul, Int.cast_mul]
    have hL : ∀ j : Fin n, σ (Fin.cast h₂ (Fin.castAdd m j)) = (σ * blockSwap.symm) (Fin.cast h₁ (Fin.natAdd m j)) := by
      intro j
      change σ (Fin.cast h₂ (finSumFinEquiv (Sum.inl j))) =
        σ (blockSwap.symm (Fin.cast h₁ (finSumFinEquiv (Sum.inr j))))
      simp [blockSwap]
    have hR : ∀ i : Fin m, σ (Fin.cast h₂ (Fin.natAdd n i)) = (σ * blockSwap.symm) (Fin.cast h₁ (Fin.castAdd n i)) := by
      intro i
      change σ (Fin.cast h₂ (finSumFinEquiv (Sum.inr i))) =
        σ (blockSwap.symm (Fin.cast h₁ (finSumFinEquiv (Sum.inl i))))
      simp [blockSwap]
    rw [hm, hs]; simp only [hL, hR]; ring
lemma e_u {d m : ℕ} (h₁ : m + (d - m) = d) (h₂ : (d - m) + (d - (d - m)) = d) (hm : d - (d - m) = m) : ∃ ε : ℝ, ε * ε = 1 ∧ ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        (b : OrthonormalBasis (Fin d) ℝ V) (volx : V [⋀^Fin d]→ₗ[ℝ] ℝ),
        |volx b| = 1 →
        ∀ (α : V [⋀^Fin m]→ₗ[ℝ] ℝ) (v : Fin (d - (d - m)) → V), s_k h₂ b (volx b) (s_k h₁ b (volx b) α) v =
            ε * α (fun i => v (Fin.cast hm.symm i)) := by
  have h₁' : m + (d - m) = d := h₁
  have h₂' : (d - m) + m = d := by omega
  obtain ⟨ε, hε, hcomm⟩ := e_t h₁' h₂'
  refine ⟨ε, hε, fun {V} _ _ b volx hvol α => ?_⟩
  let γ : V [⋀^Fin (d - (d - m))]→ₗ[ℝ] ℝ := ε • (α.domDomCongr (Fin.castOrderIso hm.symm).toEquiv)
  suffices heq : γ = s_k h₂ b (volx b) (s_k h₁ b (volx b) α) by
    intro v; exact (DFunLike.congr_fun heq v).symm
  refine e_s h₂ b volx hvol (s_k h₁ b (volx b) α) γ fun β v => ?_
  have hγw : wedgeEval h₂ β γ v = ε * wedgeEval h₂' β α v := by
    unfold wedgeEval
    simp only [γ, AlternatingMap.smul_apply, AlternatingMap.domDomCongr_apply, smul_eq_mul]
    rw [← mul_assoc, mul_comm ε, mul_assoc]
    refine congrArg₂ (· * ·) (by rw [hm]) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have harg : ((fun j => v (σ (Fin.cast h₂ (Fin.natAdd (d - m) j)))) ∘ (Fin.castOrderIso hm.symm).toEquiv) = (fun i : Fin m => v (σ (Fin.cast h₂' (Fin.natAdd (d - m) i)))) := by
      ext i; exact congrArg (v ∘ σ) (Fin.ext (by simp))
    have harg1 : (fun i : Fin (d - m) => v (σ (Fin.cast h₂ (Fin.castAdd (d - (d - m)) i)))) = (fun i : Fin (d - m) => v (σ (Fin.cast h₂' (Fin.castAdd m i)))) := by
      ext i; exact congrArg (v ∘ σ) (Fin.ext (by simp))
    rw [harg, harg1]; ring
  rw [hγw, hcomm, ← mul_assoc, hε, one_mul]
  have hs2 : volx b * volx b = 1 := by
    have := sq_abs (volx b); rw [hvol, one_pow, sq] at this; exact this.symm
  suffices htop : w_i h₁ α β = formInner b β (s_k h₁ b (volx b) α) • volx from
    DFunLike.congr_fun htop v
  refine a_4 b _ _ fun K => ?_
  have hK : K = RelEmbedding.refl (· ≤ ·) := o_5 _ _ (by
    rw [(Finite.injective_iff_bijective.mp K.injective).2.range_eq]; ext; simp)
  subst hK
  change wedgeEval h₁ α β b = formInner b β (s_k h₁ b (volx b) α) * volx b
  have hαe := a_7 b α
  have hβe := a_7 b β
  conv_lhs => rw [hαe, hβe]
  rw [w_q, f_9, Finset.sum_mul]
  simp only [s_k, LinearMap.coe_mk, AddHom.coe_mk]
  calc ∑ I : Fin m ↪o Fin d, wedgeEval h₁ (α (b ∘ I) • b_1 b I)
          (∑ L : Fin (d - m) ↪o Fin d, β (b ∘ L) • b_1 b L) b
      = ∑ I : Fin m ↪o Fin d, α (b ∘ I) * β (b ∘ c_b I) * ((Perm.sign (s_e h₁ I) : ℤ) : ℝ) := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [w_p, w_n, Finset.sum_eq_single (c_b I)]
        · rw [w_m, w_j, if_pos rfl]; ring
        · intro L _ hL
          let s : Finset (Fin d) := (Finset.univ.image L)ᶜ
          have hs : s.card = m := by
            rw [Finset.card_compl, Finset.card_image_of_injective _ L.injective, Fintype.card_fin, Finset.card_fin]; omega
          let J : Fin m ↪o Fin d := s.orderEmbOfFin hs
          have hJL : c_b J = L := o_5 _ _ (by
            ext x; rw [m_c, Finset.range_orderEmbOfFin]; simp [s])
          rw [← hJL, w_m, w_j, if_neg (fun he => hL (hJL.symm.trans (congrArg c_b he.symm))), mul_zero]
        · intro h'; exact False.elim (h' (Finset.mem_univ _))
    _ = _ := by
        symm
        let eqC : (Fin m ↪o Fin d) ≃ (Fin (d - m) ↪o Fin d) := {
            toFun := c_b
            invFun := fun L => ((Finset.univ.image L)ᶜ).orderEmbOfFin (by
              rw [Finset.card_compl, Finset.card_image_of_injective _ L.injective, Fintype.card_fin, Finset.card_fin]; omega)
            left_inv := fun I => o_5 _ _ (by
              ext x; rw [Finset.range_orderEmbOfFin]
              simp only [Finset.coe_compl, Finset.coe_image, Finset.coe_univ, Set.image_univ,
                Set.mem_compl_iff, m_c, not_not])
            right_inv := fun L => o_5 _ _ (by
              ext x; rw [m_c, Finset.range_orderEmbOfFin]; simp) }
        rw [← Fintype.sum_equiv eqC _ _ (fun _ => rfl)]
        refine Finset.sum_congr rfl fun I _ => ?_
        dsimp [eqC]
        rw [a_6, Finset.sum_eq_single I (fun J _ hJI => by
            have hneC : c_b J ≠ c_b I := fun h => hJI (eqC.injective h)
            rw [AlternatingMap.smul_apply, b_3, if_neg hneC, smul_eq_mul, mul_zero])
          (fun h' => False.elim (h' (Finset.mem_univ _)))]
        rw [AlternatingMap.smul_apply, b_3, if_pos rfl, smul_eq_mul, mul_one]
        calc β (b ∘ c_b I) * (volx b * ((Perm.sign (s_e h₁ I) : ℤ) : ℝ) * α (b ∘ I)) * volx b
            = (volx b * volx b) * (α (b ∘ I) * β (b ∘ c_b I) * ((Perm.sign (s_e h₁ I) : ℤ) : ℝ)) := by ring
          _ = _ := by rw [hs2, one_mul]
lemma s_v {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    (b : OrthonormalBasis (Fin d) ℝ V) (s₀ : ℝ) (hs₀ : |s₀| = 1)
    (I : Fin k ↪o Fin d) (a : Fin d) (ha : a ∉ Set.range I) :
    ∃ (I' : Fin (k + 1) ↪o Fin d) (c : ℝ), c ≠ 0 ∧
      let h1 : (k + 1) + (d - (k + 1)) = d := by omega
      let hw : 1 + (d - (k + 1)) = d - k := by omega
      let h2 : (d - k) + (d - (d - k)) = d := by omega
      let hk : d - (d - k) = k := by omega
      let ea : V [⋀^Fin 1]→ₗ[ℝ] ℝ := b_1 b (OrderEmbedding.ofStrictMono (fun _ : Fin 1 => a) (fun i j hij => by omega))
      ∀ J : Fin k ↪o Fin d, s_k h2 b s₀ (w_i hw ea (s_k h1 b s₀ (b_1 b I')))
          ((b ∘ J) ∘ Fin.cast hk) = if J = I then c else 0 := by
  classical
  have _ := hk1
  have hs₀2 : s₀ * s₀ = 1 := by
    have := sq_abs s₀; rw [hs₀, one_pow, sq] at this; exact this.symm
  let s' : Finset (Fin d) := insert a (Finset.univ.image I)
  have ha' : a ∉ Finset.univ.image I := by simpa using ha
  have hs' : s'.card = k + 1 := by
    rw [Finset.card_insert_of_notMem ha', Finset.card_image_of_injective _ I.injective, Finset.card_fin]
  let I' : Fin (k + 1) ↪o Fin d := s'.orderEmbOfFin hs'
  have h1 : (k + 1) + (d - (k + 1)) = d := by omega
  have hw : 1 + (d - (k + 1)) = d - k := by omega
  have h2 : (d - k) + (d - (d - k)) = d := by omega
  have hk : d - (d - k) = k := by omega
  let aEmb : Fin 1 ↪o Fin d := OrderEmbedding.ofStrictMono (fun _ : Fin 1 => a) (fun i j hij => by omega)
  let ea : V [⋀^Fin 1]→ₗ[ℝ] ℝ := b_1 b aEmb
  have hst1 : s_k h1 b s₀ (b_1 b I') = (s₀ * ((Perm.sign (s_e h1 I') : ℤ) : ℝ)) • b_1 b (c_b I') := by
    simp only [s_k, LinearMap.coe_mk, AddHom.coe_mk, b_3]
    rw [Finset.sum_eq_single I' (fun K _ hK => by simp [Ne.symm hK]) (fun h' => False.elim (h' (Finset.mem_univ _)))]
    simp
  have hrC : Set.range (c_b I) = insert a (Set.range (c_b I')) := by
    ext x
    have hrI' : Set.range I' = insert a (Set.range I) := by
      rw [Finset.range_orderEmbOfFin]; ext z; simp [s']
    simp only [m_c, Set.mem_insert_iff, hrI', not_or]
    by_cases hxa : x = a
    · subst hxa; simp [ha]
    · simp [hxa]
  have hw_eval : ∃ εw : ℝ, εw ≠ 0 ∧ w_i hw ea (b_1 b (c_b I')) = εw • b_1 b (c_b I) := by
    have haC : a ∈ Set.range (c_b I) := by rw [hrC]; exact Set.mem_insert a _
    rcases haC with ⟨j₀, hj₀⟩
    have hsubC : ∀ j : Fin (d - (k + 1)), ∃ l : Fin (d - k), c_b I l = c_b I' j :=
      fun j => by change c_b I' j ∈ Set.range (c_b I); rw [hrC]; exact Set.mem_insert_of_mem a ⟨j, rfl⟩
    choose gC hgC using hsubC
    let τfun : Fin (d - k) → Fin (d - k) :=
      fun r => Fin.addCases (motive := fun _ => Fin (d - k)) (fun _ : Fin 1 => j₀) gC (Fin.cast hw.symm r)
    have hτinj : Injective τfun := by
      intro r₁ r₂ heq
      have hval : c_b I (τfun r₁) = c_b I (τfun r₂) := congrArg (c_b I) heq
      dsimp only [τfun] at hval
      generalize hu₁ : Fin.cast hw.symm r₁ = u₁ at hval
      generalize hu₂ : Fin.cast hw.symm r₂ = u₂ at hval
      have hu : u₁ = u₂ := by
        induction u₁ using Fin.addCases with
        | left i₁ =>
          induction u₂ using Fin.addCases with
          | left i₂ => exact congrArg (Fin.castAdd _) (Subsingleton.elim i₁ i₂)
          | right j₂ =>
            rw [Fin.addCases_left, Fin.addCases_right, hj₀, hgC] at hval
            have : a ∈ Set.range (c_b I') := ⟨j₂, hval.symm⟩
            rw [m_c, Finset.range_orderEmbOfFin] at this
            exact False.elim (this (by simp [s']))
        | right j₁ =>
          induction u₂ using Fin.addCases with
          | left i₂ =>
            rw [Fin.addCases_right, Fin.addCases_left, hj₀, hgC] at hval
            have : a ∈ Set.range (c_b I') := ⟨j₁, hval⟩
            rw [m_c, Finset.range_orderEmbOfFin] at this
            exact False.elim (this (by simp [s']))
          | right j₂ =>
            rw [Fin.addCases_right, Fin.addCases_right] at hval
            rw [hgC j₁, hgC j₂] at hval
            exact congrArg (Fin.natAdd 1) ((c_b I').injective hval)
      exact (Fin.castOrderIso hw.symm).injective (by
        change Fin.cast hw.symm r₁ = Fin.cast hw.symm r₂; rw [hu₁, hu₂, hu])
    let τ : Perm (Fin (d - k)) := Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτinj)
    refine ⟨((Perm.sign τ : ℤ) : ℝ), ?_, ?_⟩
    · rcases Int.units_eq_one_or (Perm.sign τ) with hs | hs <;> simp [hs]
    · refine a_4 b _ _ fun L => ?_
      change wedgeEval hw ea (b_1 b (c_b I')) (b ∘ L) = ((Perm.sign τ : ℤ) : ℝ) * b_1 b (c_b I) (b ∘ L)
      rw [b_3]
      by_cases hL : c_b I = L
      · rw [if_pos hL, mul_one, ← hL]
        unfold wedgeEval
        have hfact : ((Nat.factorial 1 * (d - (k + 1)).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero 1) (Nat.factorial_ne_zero _))
        rw [inv_mul_eq_iff_eq_mul₀ hfact]
        let fw : Fin 1 ⊕ Fin (d - (k + 1)) ≃ Fin (d - k) := finSumFinEquiv.trans (Fin.castOrderIso hw).toEquiv
        let emb : Perm (Fin (d - (k + 1))) ↪ Perm (Fin (d - k)) := {
            toFun := fun ρ =>
              τ * (Equiv.permCongr fw (Perm.sumCongr (1 : Perm (Fin 1)) ρ))
            inj' := fun ρ₁ ρ₂ he => by
              have h' := (Equiv.permCongr fw).injective (mul_left_cancel he)
              exact Equiv.ext fun j => by
                have := Equiv.congr_fun h' (Sum.inr j); simpa using this }
        have hemb0 : ∀ ρ (i : Fin 1), emb ρ (Fin.cast hw (Fin.castAdd _ i)) = j₀ := fun ρ i => by
          change τfun (fw (Perm.sumCongr 1 ρ (fw.symm (fw (Sum.inl i))))) = j₀
          simp [fw, τfun]
        have hemb1 : ∀ ρ j, emb ρ (Fin.cast hw (Fin.natAdd 1 j)) = gC (ρ j) := fun ρ j => by
          change τfun (fw (Perm.sumCongr 1 ρ (fw.symm (fw (Sum.inr j))))) = gC (ρ j)
          simp [fw, τfun]
        have hsub : ∑ σ : Perm (Fin (d - k)), ((Perm.sign σ : ℤ) : ℝ) * ea (fun i => b (c_b I (σ (Fin.cast hw (Fin.castAdd _ i))))) * b_1 b (c_b I') (fun j => b (c_b I (σ (Fin.cast hw (Fin.natAdd 1 j))))) =
            ∑ σ ∈ Finset.univ.map emb, ((Perm.sign σ : ℤ) : ℝ) *
              ea (fun i => b (c_b I (σ (Fin.cast hw (Fin.castAdd _ i))))) *
              b_1 b (c_b I') (fun j => b (c_b I (σ (Fin.cast hw (Fin.natAdd 1 j))))) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
          by_contra hnz
          have hea : ea (fun i => b (c_b I (σ (Fin.cast hw (Fin.castAdd _ i))))) ≠ 0 := fun hz => hnz (by simp [hz])
          have h0 : σ (Fin.cast hw (Fin.castAdd (d - (k + 1)) 0)) = j₀ := by
            by_contra hne
            have hne' : a ≠ c_b I (σ (Fin.cast hw (Fin.castAdd _ 0))) :=
              fun he => hne ((c_b I).injective (he.symm.trans hj₀.symm))
            have : ea (fun i => b (c_b I (σ (Fin.cast hw (Fin.castAdd _ i))))) = 0 := by
              rw [show ea = b_1 b aEmb from rfl, b_2, Matrix.det_fin_one]
              exact b.orthonormal.2 hne'
            exact hea this
          have hρ : ∀ j : Fin (d - (k + 1)), ∃ j' : Fin (d - (k + 1)), gC j' = σ (Fin.cast hw (Fin.natAdd 1 j)) := by
            intro j
            let r := σ (Fin.cast hw (Fin.natAdd 1 j))
            have hrne : r ≠ j₀ := by
              rw [← h0]; intro he
              exact c_d (0 : Fin 1) j ((Fin.castOrderIso hw).injective (σ.injective he)).symm
            have hmem : c_b I r ∈ insert a (Set.range (c_b I')) := by
              rw [← hrC]; exact ⟨r, rfl⟩
            rcases hmem with hca | ⟨j', hj'⟩
            · exact False.elim (hrne ((c_b I).injective (hca.trans hj₀.symm)))
            · exact ⟨j', (c_b I).injective ((hgC j').trans hj')⟩
          choose ρf hρf using hρ
          let ρ : Perm (Fin (d - (k + 1))) := Equiv.ofBijective ρf (Finite.injective_iff_bijective.mp fun j₁ j₂ he =>
              (Fin.natAdd_injective _ 1) ((Fin.castOrderIso hw).injective (σ.injective (by
                  have h1' := hρf j₁; have h2' := hρf j₂; rw [he] at h1'
                  exact h1'.symm.trans h2'))))
          apply hnot
          rw [Finset.mem_map]
          refine ⟨ρ, Finset.mem_univ _, Equiv.ext fun r => ?_⟩
          let u := Fin.cast hw.symm r
          have hru : r = Fin.cast hw u := by simp [u]
          rw [hru]
          refine Fin.addCases (fun i => ?_) (fun j => ?_) u
          · have hi : i = 0 := Subsingleton.elim _ _; subst hi
            exact (hemb0 ρ 0).trans h0.symm
          · exact (hemb1 ρ j).trans (hρf j)
        change ∑ σ : Perm (Fin (d - k)), ((Perm.sign σ : ℤ) : ℝ) *
            ea (fun i => b (c_b I (σ (Fin.cast hw (Fin.castAdd _ i))))) *
            b_1 b (c_b I') (fun j => b (c_b I (σ (Fin.cast hw (Fin.natAdd 1 j))))) = _
        rw [hsub, Finset.sum_map]
        have hterm : ∀ ρ : Perm (Fin (d - (k + 1))), ((Perm.sign (emb ρ) : ℤ) : ℝ) * ea (fun i => b (c_b I (emb ρ (Fin.cast hw (Fin.castAdd _ i))))) * b_1 b (c_b I') (fun j => b (c_b I (emb ρ (Fin.cast hw (Fin.natAdd 1 j))))) =
            ((Perm.sign τ : ℤ) : ℝ) := by
          intro ρ
          have hs : Perm.sign (emb ρ) = Perm.sign τ * Perm.sign ρ := by
            change Perm.sign (τ * Equiv.permCongr fw (Perm.sumCongr 1 ρ)) = _
            rw [Perm.sign_mul, Perm.sign_permCongr, Perm.sign_sumCongr, Perm.sign_one, one_mul]
          have h1e : (fun i : Fin 1 => b (c_b I (emb ρ (Fin.cast hw (Fin.castAdd _ i))))) =
              b ∘ aEmb := funext fun i => by rw [hemb0, hj₀]; rfl
          have h2e : (fun j => b (c_b I (emb ρ (Fin.cast hw (Fin.natAdd 1 j))))) =
              (b ∘ c_b I') ∘ ρ := funext fun j => by rw [hemb1, hgC]; rfl
          rw [h1e, h2e]
          have hea1 : ea (b ∘ aEmb) = 1 := by simp [ea, b_3]
          rw [hea1, (b_1 b (c_b I')).map_perm, b_3, hs]
          simp only [↓reduceIte, mul_one, Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul]
          have hρ2 : ((Perm.sign ρ : ℤ) : ℝ) ^ 2 = 1 := by
            rcases Int.units_eq_one_or (Perm.sign ρ) with h' | h' <;> simp [h']
          calc ((Perm.sign τ : ℤ) : ℝ) * ((Perm.sign ρ : ℤ) : ℝ) * ((Perm.sign ρ : ℤ) : ℝ)
              = ((Perm.sign τ : ℤ) : ℝ) * (((Perm.sign ρ : ℤ) : ℝ) ^ 2) := by ring
            _ = ((Perm.sign τ : ℤ) : ℝ) := by rw [hρ2, mul_one]
        simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          Nat.factorial_one, one_mul, nsmul_eq_mul]
      · rw [if_neg hL, mul_zero]
        unfold wedgeEval
        convert mul_zero _
        refine Finset.sum_eq_zero fun σ _ => ?_
        by_contra hnz
        have hea : ea (fun i => b (L (σ (Fin.cast hw (Fin.castAdd _ i))))) ≠ 0 := fun hz => hnz (by simp [hz])
        have hβ : b_1 b (c_b I') (fun j => b (L (σ (Fin.cast hw (Fin.natAdd 1 j))))) ≠ 0 := fun hz => hnz (by simp [hz])
        have haL : a = L (σ (Fin.cast hw (Fin.castAdd _ 0))) := by
          by_contra hne
          apply hea
          rw [show ea = b_1 b aEmb from rfl, b_2, Matrix.det_fin_one]
          exact b.orthonormal.2 hne
        have hsubL : Set.range (c_b I') ⊆ Set.range L := by
          have himg : ∀ j : Fin (d - (k + 1)), L (σ (Fin.cast hw (Fin.natAdd 1 j))) ∈ Set.range (c_b I') := by
            intro j
            by_contra hnm
            have hcol : ∀ l : Fin (d - (k + 1)),
                inner ℝ (b (c_b I' l)) (b (L (σ (Fin.cast hw (Fin.natAdd 1 j))))) = 0 :=
              fun l => b.orthonormal.2 fun he => hnm ⟨l, he⟩
            apply hβ
            rw [b_2]
            exact Matrix.det_eq_zero_of_row_eq_zero j fun l => hcol l
          let t : Finset (Fin d) := Finset.univ.image (fun j => L (σ (Fin.cast hw (Fin.natAdd 1 j))))
          have htsub : t ⊆ Finset.univ.image (c_b I') := by
            intro x hx
            simp only [t, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
            rcases hx with ⟨j, rfl⟩; exact himg j
          have hteq : t = Finset.univ.image (c_b I') := by
            refine Finset.eq_of_subset_of_card_le htsub ?_
            have htinj : Injective (fun j : Fin (d - (k + 1)) =>
                L (σ (Fin.cast hw (Fin.natAdd 1 j)))) := fun j₁ j₂ he =>
              (Fin.natAdd_injective _ 1) ((Fin.castOrderIso hw).injective (σ.injective (L.injective he)))
            rw [Finset.card_image_of_injective _ (c_b I').injective, Finset.card_image_of_injective Finset.univ htinj]
          rintro x ⟨l, rfl⟩
          have : c_b I' l ∈ t := hteq.symm ▸ Finset.mem_image_of_mem (c_b I') (Finset.mem_univ l)
          simp only [t, Finset.mem_image, Finset.mem_univ, true_and] at this
          rcases this with ⟨j, hj⟩; exact ⟨_, hj⟩
        have hCL : Finset.univ.image (c_b I) = Finset.univ.image L := by
          refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
          · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
            have hx' : x ∈ Set.range (c_b I) := hx
            rw [hrC] at hx'
            rcases hx' with rfl | hx''
            · exact ⟨_, haL.symm⟩
            · exact hsubL hx''
          · rw [Finset.card_image_of_injective _ (c_b I).injective, Finset.card_image_of_injective _ L.injective]
        have hrCL : Set.range (c_b I) = Set.range L := by
          ext x; simpa using Finset.ext_iff.mp hCL x
        exact hL (o_5 (c_b I) L hrCL)
  rcases hw_eval with ⟨εw, hεw, hw_eq⟩
  have hwad : w_i hw ea (s_k h1 b s₀ (b_1 b I')) = (s₀ * ((Perm.sign (s_e h1 I') : ℤ) : ℝ) * εw) • b_1 b (c_b I) := by
    rw [hst1]
    have : w_i hw ea ((s₀ * ((Perm.sign (s_e h1 I') : ℤ) : ℝ)) •
        b_1 b (c_b I')) =
        (s₀ * ((Perm.sign (s_e h1 I') : ℤ) : ℝ)) •
          w_i hw ea (b_1 b (c_b I')) := by
      ext v; exact w_m hw ea _ _ v
    rw [this, hw_eq, smul_smul]
  have hcc : ∀ J : Fin k ↪o Fin d, b_1 b (c_b (c_b I)) ((b ∘ J) ∘ Fin.cast hk) = if J = I then 1 else 0 := by
    intro J
    let J' : Fin (d - (d - k)) ↪o Fin d := (Fin.castOrderIso hk).toOrderEmbedding.trans J
    have hcomp : (b ∘ J) ∘ Fin.cast hk = b ∘ J' := rfl
    rw [hcomp, b_3]
    let I0 : Fin (d - (d - k)) ↪o Fin d := (Fin.castOrderIso hk).toOrderEmbedding.trans I
    have hccI : c_b (c_b I) = I0 := by
      refine o_5 _ _ ?_
      ext x
      rw [m_c, m_c, not_not]
      exact ⟨fun ⟨i, hi⟩ => ⟨Fin.cast hk.symm i, by change I (Fin.cast hk (Fin.cast hk.symm i)) = x; simpa using hi⟩,
        fun ⟨i, hi⟩ => ⟨Fin.cast hk i, hi⟩⟩
    rw [hccI]
    have hiff : (I0 = J') ↔ J = I := by
      constructor
      · intro he
        refine DFunLike.ext _ _ fun i => ?_
        have := DFunLike.congr_fun he (Fin.cast hk.symm i)
        change I (Fin.cast hk (Fin.cast hk.symm i)) = J (Fin.cast hk (Fin.cast hk.symm i)) at this
        simpa using this.symm
      · rintro rfl; rfl
    simp [hiff]
  let c : ℝ := ((Perm.sign (s_e h1 I') : ℤ) : ℝ) * εw * ((Perm.sign (s_e h2 (c_b I)) : ℤ) : ℝ)
  have hcnz : c ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ hεw) ?_
    · rcases Int.units_eq_one_or (Perm.sign (s_e h1 I')) with h' | h' <;> simp [h']
    · rcases Int.units_eq_one_or (Perm.sign (s_e h2 (c_b I))) with h' | h' <;>
        simp [h']
  refine ⟨I', c, hcnz, fun J => ?_⟩
  change s_k h2 b s₀ (w_i hw ea (s_k h1 b s₀ (b_1 b I'))) ((b ∘ J) ∘ Fin.cast hk) = if J = I then c else 0
  rw [hwad, map_smul, AlternatingMap.smul_apply, smul_eq_mul]
  have hst2 : s_k h2 b s₀ (b_1 b (c_b I)) = (s₀ * ((Perm.sign (s_e h2 (c_b I)) : ℤ) : ℝ)) • b_1 b (c_b (c_b I)) := by
    simp only [s_k, LinearMap.coe_mk, AddHom.coe_mk, b_3]
    rw [Finset.sum_eq_single (c_b I) (fun K _ hK => by simp [Ne.symm hK]) (fun h' => False.elim (h' (Finset.mem_univ _)))]
    simp
  rw [hst2, AlternatingMap.smul_apply, smul_eq_mul, hcc J]
  split_ifs with hJI
  · simp only [c, mul_one]
    calc s₀ * ((Perm.sign (s_e h1 I') : ℤ) : ℝ) * εw * (s₀ * ((Perm.sign (s_e h2 (c_b I)) : ℤ) : ℝ))
        = (s₀ * s₀) * (((Perm.sign (s_e h1 I') : ℤ) : ℝ) * εw * ((Perm.sign (s_e h2 (c_b I)) : ℤ) : ℝ)) := by ring
      _ = _ := by rw [hs₀2, one_mul]
  · ring
lemma extPowerInnerLinear_ιMulti {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (k : ℕ) (u v : Fin k → V) : extPowerInnerLinear k (ιMulti ℝ k u) (ιMulti ℝ k v) =
      Matrix.det (Matrix.of fun i j : Fin k => inner ℝ (u j) (v i)) := by
  simp only [extPowerInnerLinear, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.pairingDual_ιMulti_ιMulti]
  rfl
lemma e_w {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (k : ℕ) (I J : Fin k ↪o Fin d) : extPowerInnerLinear k (ιMulti ℝ k (b ∘ I)) (ιMulti ℝ k (b ∘ J)) = if I = J then 1 else 0 := by
  rw [extPowerInnerLinear_ιMulti, ← b_3 b I (J := J), b_2]
  rfl
lemma e_x {V F : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup F] [Module ℝ F] {k : ℕ} (f g : ⋀[ℝ]^k V →ₗ[ℝ] F) (h : ∀ v : Fin k → V, f (ιMulti ℝ k v) = g (ιMulti ℝ k v)) : f = g :=
  exteriorPower.alternatingMapLinearEquiv.symm.injective (AlternatingMap.ext h)
lemma e_y {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (k : ℕ) (ξ η : ⋀[ℝ]^k V) : extPowerInnerLinear k ξ η = extPowerInnerLinear k η ξ := by
  have hbil : extPowerInnerLinear (V := V) k = (extPowerInnerLinear (V := V) k).flip := by
    refine e_x _ _ fun u => e_x _ _ fun v => ?_
    simp only [LinearMap.flip_apply, extPowerInnerLinear_ιMulti]
    rw [← Matrix.det_transpose]
    congr 1; ext i j
    simp [Matrix.transpose_apply, real_inner_comm]
  exact DFunLike.congr_fun (DFunLike.congr_fun hbil ξ) η
lemma e_z {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (k : ℕ) (ξ : ⋀[ℝ]^k V) : ξ = ∑ I : Fin k ↪o Fin d, extPowerInnerLinear k ξ (ιMulti ℝ k (b ∘ I)) • ιMulti ℝ k (b ∘ I) := by
  let P : ⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^k V := {
      toFun := fun ζ => ∑ I : Fin k ↪o Fin d,
        extPowerInnerLinear k ζ (ιMulti ℝ k (b ∘ I)) •
          ιMulti ℝ k (b ∘ I)
      map_add' := fun ζ₁ ζ₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c ζ => by simp [Finset.smul_sum, mul_smul] }
  suffices hP : (LinearMap.id : ⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^k V) = P from DFunLike.congr_fun hP ξ
  refine e_x _ _ fun v => ?_
  have hv : v = fun i => ∑ a : Fin d, inner ℝ (b a) (v i) • b a := funext fun i => (b.sum_repr' (v i)).symm
  have hspan : ιMulti ℝ k v ∈ Submodule.span ℝ (Set.range fun I : Fin k ↪o Fin d => ιMulti ℝ k (b ∘ I)) := by
    rw [hv]
    change (ιMulti ℝ k).toMultilinearMap (fun i => ∑ a : Fin d, inner ℝ (b a) (v i) • b a) ∈ _
    rw [MultilinearMap.map_sum]
    refine Submodule.sum_mem _ fun idx _ => ?_
    have hsm : (ιMulti ℝ k).toMultilinearMap (fun i => inner ℝ (b (idx i)) (v i) • b (idx i)) =
        (∏ i : Fin k, inner ℝ (b (idx i)) (v i)) • ιMulti ℝ k (b ∘ idx) :=
      (ιMulti ℝ k).map_smul_univ _ _
    rw [hsm]
    refine Submodule.smul_mem _ _ ?_
    by_cases hinj : Injective idx
    · let s : Finset (Fin d) := Finset.univ.image idx
      have hs : s.card = k := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      let I : Fin k ↪o Fin d := s.orderEmbOfFin hs
      have hsurj : ∀ i, ∃ j, I j = idx i := fun i => by
        change idx i ∈ Set.range I; rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_image_of_mem idx (Finset.mem_univ i)
      choose g hg using hsurj
      let σ : Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp fun i₁ i₂ he =>
          hinj (by have h1 := hg i₁; have h2 := hg i₂; rw [he] at h1; exact h1.symm.trans h2))
      have hcomp : b ∘ idx = (b ∘ I) ∘ σ := funext fun i => (congrArg b (hg i)).symm
      rw [hcomp, (ιMulti ℝ k).map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)
    · simp only [Injective, not_forall] at hinj
      rcases hinj with ⟨i, j, hij, hne⟩
      rw [(ιMulti ℝ k).map_eq_zero_of_eq _ (congrArg b hij) hne]
      exact Submodule.zero_mem _
  refine Submodule.span_induction (p := fun x _ => x = P x) ?_ (map_zero P).symm
    (fun x y _ _ hx hy => by rw [map_add, ← hx, ← hy]) (fun c x _ hx => by rw [map_smul, ← hx]) hspan
  rintro _ ⟨I, rfl⟩
  simp [P, e_w]
lemma e_10 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (k : ℕ) (ξ : ⋀[ℝ]^k V) (h : ∀ I : Fin k ↪o Fin d, extPowerInnerLinear k (ιMulti ℝ k (b ∘ I)) ξ = 0) : ξ = 0 := by
  rw [e_z b k ξ]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [e_y, h I, zero_smul]
lemma e_11 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (k : ℕ) (φ : Module.Dual ℝ (⋀[ℝ]^k V)) : ∃ u : ⋀[ℝ]^k V, extPowerInnerLinear k u = φ := by
  refine ⟨∑ I : Fin k ↪o Fin d, φ (ιMulti ℝ k (b ∘ I)) •
    ιMulti ℝ k (b ∘ I), ?_⟩
  refine LinearMap.ext fun ξ => ?_
  conv_rhs => rw [e_z b k ξ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun I _ => by
    rw [e_y k (ιMulti ℝ k (b ∘ I)) ξ, mul_comm]
noncomputable def b_12 {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] {d k m : ℕ} (h : m + (d - m) = d)
    (bV : OrthonormalBasis (Fin d) ℝ V) (s₀ : ℝ) (bW : OrthonormalBasis (Fin d) ℝ W) (Φx : V [⋀^Fin m]→ₗ[ℝ] ⋀[ℝ]^k W) :
    V [⋀^Fin (d - m)]→ₗ[ℝ] ⋀[ℝ]^k W :=
  ∑ I : Fin k ↪o Fin d, (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (ιMulti ℝ k (bW ∘ I))).compAlternatingMap
      (s_k h bV s₀ ((extPowerInnerLinear k (ιMulti ℝ k (bW ∘ I))).compAlternatingMap Φx))
lemma p_13 {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] {d k m : ℕ} (h : m + (d - m) = d) (bV : OrthonormalBasis (Fin d) ℝ V) (s₀ : ℝ) (bW : OrthonormalBasis (Fin d) ℝ W)
    (Φx : V [⋀^Fin m]→ₗ[ℝ] ⋀[ℝ]^k W) (u : ⋀[ℝ]^k W) :
    (extPowerInnerLinear k u).compAlternatingMap (b_12 h bV s₀ bW Φx) =
      s_k h bV s₀ ((extPowerInnerLinear k u).compAlternatingMap Φx) := by
  have hu := e_z bW k u
  have hpair : (extPowerInnerLinear k u).compAlternatingMap Φx = ∑ I : Fin k ↪o Fin d, extPowerInnerLinear k u (ιMulti ℝ k (bW ∘ I)) • ((extPowerInnerLinear k (ιMulti ℝ k (bW ∘ I))).compAlternatingMap Φx) := by
    ext v
    rw [a_6]
    simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.smul_apply, smul_eq_mul]
    conv_lhs => rw [hu]
    simp
  rw [hpair, map_sum]
  ext v
  simp only [b_12, LinearMap.compAlternatingMap_apply]
  rw [a_6, a_6, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
    map_smul, smul_eq_mul, AlternatingMap.smul_apply]
  ring
lemma l_14 {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] {d k m : ℕ} (h : m + (d - m) = d) (bV : OrthonormalBasis (Fin d) ℝ V) (volx : V [⋀^Fin d]→ₗ[ℝ] ℝ) (hvol : |volx bV| = 1)
    (bW : OrthonormalBasis (Fin d) ℝ W) (Φx : V [⋀^Fin m]→ₗ[ℝ] ⋀[ℝ]^k W) (sΦx : V [⋀^Fin (d - m)]→ₗ[ℝ] ⋀[ℝ]^k W)
    (hsΦ : ∀ (u : ⋀[ℝ]^k W) (β : V [⋀^Fin m]→ₗ[ℝ] ℝ) (v : Fin d → V),
      wedgeEval h β ((extPowerInnerLinear k u).compAlternatingMap sΦx) v =
        formInner bV β ((extPowerInnerLinear k u).compAlternatingMap Φx) * volx v)
    (φ : Module.Dual ℝ (⋀[ℝ]^k W)) :
    φ.compAlternatingMap sΦx = s_k h bV (volx bV) (φ.compAlternatingMap Φx) := by
  obtain ⟨u, rfl⟩ := e_11 bW k φ
  exact e_s h bV volx hvol _ _ (hsΦ u)
lemma e_15 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d k : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (w : ⋀[ℝ]^k V) (idx : Fin k → Fin d) : extPowerInnerLinear k w (ιMulti ℝ k (fun i => b (idx i))) = ∑ I : Fin k ↪o Fin d,
        extPowerInnerLinear k w (ιMulti ℝ k (fun i => b (I i))) *
          Matrix.det (fun i j : Fin k => if I i = idx j then (1 : ℝ) else 0) := by
  let v0 : ⋀[ℝ]^k V := ιMulti ℝ k (fun i => b (idx i))
  rw [e_y k w v0]
  let φ0 : Module.Dual ℝ (⋀[ℝ]^k V) := extPowerInnerLinear k v0
  have h1 : φ0 w = ∑ I : Fin k ↪o Fin d, extPowerInnerLinear k w (ιMulti ℝ k (b ∘ I)) * φ0 (ιMulti ℝ k (b ∘ I)) := by
    conv_lhs => rw [e_z b k w]
    rw [map_sum]; exact Finset.sum_congr rfl fun I _ => by rw [map_smul, smul_eq_mul]
  rw [h1]; refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  change extPowerInnerLinear k v0 _ = _
  rw [e_y k v0, extPowerInnerLinear_ιMulti]
  rw [← Matrix.det_transpose]
  congr 1; ext i j
  dsimp only [Matrix.transpose_apply, Matrix.of_apply, comp_apply]
  exact orthonormal_iff_ite.mp b.orthonormal (I i) (idx j)
lemma e_16 {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} (k : ℕ) (r : ℝ) (s : Finset ι) (u : ι → ⋀[ℝ]^k V) : r • ∑ i ∈ s, u i = ∑ i ∈ s, r • u i :=
  Finset.smul_sum
lemma e_17 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (k : ℕ) (u₁ u₂ w : ⋀[ℝ]^k V) : extPowerInnerLinear k (u₁ + u₂) w = extPowerInnerLinear k u₁ w + extPowerInnerLinear k u₂ w := by
  rw [map_add, LinearMap.add_apply]
lemma e_18 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (k : ℕ) (r : ℝ) (u w : ⋀[ℝ]^k V) : extPowerInnerLinear k (r • u) w = r * extPowerInnerLinear k u w := by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
lemma e_19 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*} (k : ℕ) (s : Finset ι) (u : ι → ⋀[ℝ]^k V) (w : ⋀[ℝ]^k V) : extPowerInnerLinear k (∑ i ∈ s, u i) w = ∑ i ∈ s, extPowerInnerLinear k (u i) w := by
  rw [map_sum, LinearMap.sum_apply]
lemma e_1a {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d k : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (u : ⋀[ℝ]^k V) (w : Fin k → V) :
    extPowerInnerLinear k u (ιMulti ℝ k w) = ∑ idx : Fin k → Fin d, (∏ i : Fin k, inner ℝ (b (idx i)) (w i)) *
          extPowerInnerLinear k u (ιMulti ℝ k (fun i => b (idx i))) := by
  let φ : Module.Dual ℝ (⋀[ℝ]^k V) := extPowerInnerLinear k u
  have hw : w = fun i => ∑ a : Fin d, inner ℝ (b a) (w i) • b a := funext fun i => (b.sum_repr' (w i)).symm
  have hml := (ιMulti ℝ k).toMultilinearMap.map_sum_finset
    (fun i a => inner ℝ (b a) (w i) • b a) (fun _ => (Finset.univ : Finset (Fin d)))
  simp only [Fintype.piFinset_univ] at hml
  have hι : ιMulti ℝ k w = ∑ idx : Fin k → Fin d, (∏ i : Fin k, inner ℝ (b (idx i)) (w i)) • ιMulti ℝ k (fun i => b (idx i)) := by
    conv_lhs => rw [hw]
    change (ιMulti ℝ k).toMultilinearMap _ = _; rw [hml]
    exact Finset.sum_congr rfl fun idx _ => (ιMulti ℝ k).toMultilinearMap.map_smul_univ
        (fun i => inner ℝ (b (idx i)) (w i)) (fun i => b (idx i))
  change φ (ιMulti ℝ k w) = _
  rw [hι, map_sum]
  exact Finset.sum_congr rfl fun idx _ => by rw [map_smul, smul_eq_mul]
end LinearAlgebra
section ManifoldCalculus
noncomputable def e_1b (d : ℕ) : OrthonormalBasis (Fin d) ℝ (Euc d) := EuclideanSpace.basisFun (Fin d) ℝ
lemma f_1c (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] (x : M) : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Euc d) x) = d :=
  finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)
lemma f_1d (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] (x : M) : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, Euc d) x) :=
  inferInstanceAs (FiniteDimensional ℝ (Euc d))
noncomputable def s_1e (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] (x : M) : OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, Euc d) x) :=
  letI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, Euc d) x) := f_1d d M x
  (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, Euc d) x)).reindex (Fintype.equivFinOfCardEq (by simp [f_1c d M x]))
lemma m_1f (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] (x₀ : M) {y : Euc d} (hy : y ∈ (chartAt (Euc d) x₀).target) :
    (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀) ((chartAt (Euc d) x₀).symm y)).comp
      (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀).symm y) =
      ContinuousLinearMap.id ℝ (Euc d) := by
  let e := chartAt (Euc d) x₀
  have h1 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e (e.symm y) :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (x := x₀)).contMDiffAt
      (e.open_source.mem_nhds (e.map_target hy))).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm y :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (x := x₀)).contMDiffAt
      (e.open_target.mem_nhds hy)).mdifferentiableAt one_ne_zero
  rw [← mfderiv_comp y h1 h2]
  have hev : (e ∘ e.symm) =ᶠ[𝓝 y] id := by
    filter_upwards [e.open_target.mem_nhds hy] with u hu using e.right_inv hu
  rw [hev.mfderiv_eq, mfderiv_id]; rfl
lemma m_1g (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] (x₀ z : M) (hz : z ∈ (chartAt (Euc d) x₀).source) :
    (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀).symm (chartAt (Euc d) x₀ z)).comp
      (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀) z) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Euc d) z) := by
  let e := chartAt (Euc d) x₀
  have h1 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (x := x₀)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hz))).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e z :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (x := x₀)).contMDiffAt
      (e.open_source.mem_nhds hz)).mdifferentiableAt one_ne_zero
  rw [← mfderiv_comp z h1 h2]
  have hev : (e.symm ∘ e) =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_source.mem_nhds hz] with z' hz' using e.left_inv hz'
  rw [hev.mfderiv_eq, mfderiv_id]
lemma i_1h (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] (X : ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z) (x₀ x : M) (hx : x ∈ (chartAt (Euc d) x₀).source) :
    IsSmoothVecAt d M X x ↔ ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞
        (fun z => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀) z (X z)) x := by
  unfold IsSmoothVecAt
  rw [contMDiffAt_section (x₀ := x)]
  have hcc : ∀ a b : M, x ∈ (chartAt (Euc d) a).source → x ∈ (chartAt (Euc d) b).source → ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d →L[ℝ] Euc d) ∞ (fun z => fderiv ℝ ((chartAt (Euc d) b) ∘ (chartAt (Euc d) a).symm) (chartAt (Euc d) a z)) x := by
    intro a b ha hb
    let ea := chartAt (Euc d) a
    let eb := chartAt (Euc d) b
    have hca : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ ea.symm (ea x) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := a)).contMDiffAt
        (ea.open_target.mem_nhds (ea.map_source ha))
    have hcb : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ eb (ea.symm (ea x)) := by
      rw [ea.left_inv ha]
      exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := b)).contMDiffAt (eb.open_source.mem_nhds hb)
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (eb ∘ ea.symm)) (ea x) :=
      (hcb.comp (ea x) hca).contDiffAt.fderiv_right (by simp)
    exact hfd.contMDiffAt.comp x ((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := a)).contMDiffAt
        (ea.open_source.mem_nhds ha))
  have hcc_eq : ∀ a b z : M, z ∈ (chartAt (Euc d) a).source → z ∈ (chartAt (Euc d) b).source → ∀ v : Euc d, fderiv ℝ ((chartAt (Euc d) b) ∘ (chartAt (Euc d) a).symm) (chartAt (Euc d) a z) v =
        mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) b) z (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) a).symm
            (chartAt (Euc d) a z) v) := by
    intro a b z hza hzb v
    let ea := chartAt (Euc d) a
    let eb := chartAt (Euc d) b
    have h1 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) eb (ea.symm (ea z)) := by
      rw [ea.left_inv hza]
      exact ((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := b)).contMDiffAt
        (eb.open_source.mem_nhds hzb)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ea.symm (ea z) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := a)).contMDiffAt
        (ea.open_target.mem_nhds (ea.map_source hza))).mdifferentiableAt (by simp)
    have hmc := DFunLike.congr_fun (mfderiv_comp (ea z) h1 h2) v
    rw [ea.left_inv hza] at hmc
    rw [← mfderiv_eq_fderiv]; exact hmc
  have h1 := hcc x x₀ (mem_chart_source (Euc d) x) hx
  have h2 := hcc x₀ x hx (mem_chart_source (Euc d) x)
  have htriv : ∀ a z : M, z ∈ (chartAt (Euc d) a).source → ∀ v : TangentSpace 𝓘(ℝ, Euc d) z, (trivializationAt (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) a (TotalSpace.mk' (Euc d) z v)).2 =
          mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) a) z v := fun a z hz v => by
    rw [mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, Euc d)) hz]
    rfl
  constructor
  · intro h
    refine (h1.clm_apply h).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (Euc d) x).open_source.mem_nhds (mem_chart_source (Euc d) x),
      (chartAt (Euc d) x₀).open_source.mem_nhds hx] with z hzx hzx₀
    have htz := htriv x z hzx (X z)
    have hce := hcc_eq x x₀ z hzx hzx₀ (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x) z (X z))
    have hc : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x).symm (chartAt (Euc d) x z)
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x) z (X z)) = X z :=
      DFunLike.congr_fun (m_1g d M x z hzx) (X z)
    exact ((congrArg _ htz).trans (hce.trans (congrArg _ hc))).symm
  · intro h
    refine (h2.clm_apply h).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (Euc d) x₀).open_source.mem_nhds hx,
      (chartAt (Euc d) x).open_source.mem_nhds (mem_chart_source (Euc d) x)] with z hzx₀ hzx
    have htz := htriv x z hzx (X z)
    have hce := hcc_eq x₀ x z hzx₀ hzx (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀) z (X z))
    have hc : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀).symm (chartAt (Euc d) x₀ z)
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀) z (X z)) = X z :=
      DFunLike.congr_fun (m_1g d M x₀ z hzx₀) (X z)
    exact htz.trans ((hce.trans (congrArg _ hc)).symm)
noncomputable def c_1i (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] (x₀ : M) (v : Euc d) (z : M) : TangentSpace 𝓘(ℝ, Euc d) z :=
  mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀).symm (chartAt (Euc d) x₀ z) v
lemma c_1j (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] (x₀ z : M) (hz : z ∈ (chartAt (Euc d) x₀).source) (v : Euc d) :
    mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀) z (c_1i d M x₀ v z) = v := by
  have h := m_1f d M x₀ ((chartAt (Euc d) x₀).map_source hz)
  rw [(chartAt (Euc d) x₀).left_inv hz] at h
  exact DFunLike.congr_fun h v
lemma c_1k (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] (x₀ : M) (v : TangentSpace 𝓘(ℝ, Euc d) x₀) : c_1i d M x₀ (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀) x₀ v) x₀ = v :=
  DFunLike.congr_fun (m_1g d M x₀ x₀ (mem_chart_source (Euc d) x₀)) v
lemma c_1l (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] (x₀ x : M) (hx : x ∈ (chartAt (Euc d) x₀).source) (v : Euc d) : IsSmoothVecAt d M (c_1i d M x₀ v) x := by
  rw [i_1h d M _ x₀ x hx]
  refine (contMDiffAt_const (c := v)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (Euc d) x₀).open_source.mem_nhds hx] with z hz
  exact c_1j d M x₀ z hz v
lemma m_1m (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] (x₀ z : M) (hz : z ∈ (chartAt (Euc d) x₀).source) (v w : Euc d) :
    VectorField.mlieBracket 𝓘(ℝ, Euc d) (c_1i d M x₀ v) (c_1i d M x₀ w) z = 0 := by
  let e := chartAt (Euc d) x₀
  have hpull : ∀ u : Euc d, VectorField.mpullback 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (c_1i d M x₀ u) =ᶠ[𝓝 (e z)] fun _ => u := by
    intro u
    filter_upwards [e.open_target.mem_nhds (e.map_source hz)] with y hy
    simp only [VectorField.mpullback_apply]
    have hzy : e.symm y ∈ e.source := e.map_target hy
    change (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm y).inverse
      (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e (e.symm y)) u) = u
    rw [e.right_inv hy]
    have h1 := m_1f d M x₀ hy
    have h2 := m_1g d M x₀ (e.symm y) hzy
    rw [e.right_inv hy] at h2
    let eqv : Euc d ≃L[ℝ] TangentSpace 𝓘(ℝ, Euc d) (e.symm y) := ContinuousLinearEquiv.equivOfInverse
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm y)
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e (e.symm y))
        (fun a => DFunLike.congr_fun h1 a)
        (fun b => DFunLike.congr_fun h2 b)
    change (eqv : Euc d →L[ℝ] _).inverse (eqv u) = u
    simp [ContinuousLinearMap.inverse_equiv]
  have hV : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent (fun p => (TotalSpace.mk' (Euc d) p (c_1i d M x₀ v p) : TangentBundle 𝓘(ℝ, Euc d) M)) (e.symm (e z)) := by
    rw [e.left_inv hz]
    exact (c_1l d M x₀ z hz v).mdifferentiableAt (by simp)
  have hW : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent (fun p => (TotalSpace.mk' (Euc d) p (c_1i d M x₀ w p) : TangentBundle 𝓘(ℝ, Euc d) M)) (e.symm (e z)) := by
    rw [e.left_inv hz]
    exact (c_1l d M x₀ z hz w).mdifferentiableAt (by simp)
  have hf : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ e.symm (e z) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (x := x₀)).contMDiffAt (e.open_target.mem_nhds (e.map_source hz))
  have : IsManifold 𝓘(ℝ, Euc d) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have hbr := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, Euc d)) (I' := 𝓘(ℝ, Euc d))
    hV hW hf (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have hlhs : VectorField.mlieBracket 𝓘(ℝ, Euc d) (VectorField.mpullback 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (c_1i d M x₀ v)) (VectorField.mpullback 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (c_1i d M x₀ w)) (e z) = 0 := by
    let Pv : Euc d → Euc d := VectorField.mpullback 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (c_1i d M x₀ v)
    let Pw : Euc d → Euc d := VectorField.mpullback 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (c_1i d M x₀ w)
    have hPv : Pv =ᶠ[𝓝 (e z)] fun _ => v := hpull v
    have hPw : Pw =ᶠ[𝓝 (e z)] fun _ => w := hpull w
    have hml : VectorField.mlieBracket 𝓘(ℝ, Euc d) (VectorField.mpullback 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (c_1i d M x₀ v)) (VectorField.mpullback 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (c_1i d M x₀ w)) (e z) =
        VectorField.lieBracket ℝ Pv Pw (e z) := by
      rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
      exact congrFun VectorField.lieBracketWithin_univ (e z)
    rw [hml]
    change fderiv ℝ Pw (e z) (Pv (e z)) - fderiv ℝ Pv (e z) (Pw (e z)) = 0
    rw [hPw.fderiv_eq, hPv.fderiv_eq]; simp
  rw [hlhs] at hbr
  simp only [VectorField.mpullback_apply] at hbr
  rw [e.left_inv hz] at hbr
  have h1 := m_1f d M x₀ (e.map_source hz)
  rw [e.left_inv hz] at h1
  have h2 := m_1g d M x₀ z hz
  let eqv : Euc d ≃L[ℝ] TangentSpace 𝓘(ℝ, Euc d) z := ContinuousLinearEquiv.equivOfInverse
      (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z))
      (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e z)
      (fun a => DFunLike.congr_fun h1 a)
      (fun b => DFunLike.congr_fun h2 b)
  have hbr' : (eqv : Euc d →L[ℝ] _).inverse
      (VectorField.mlieBracket 𝓘(ℝ, Euc d) (c_1i d M x₀ v) (c_1i d M x₀ w) z) = 0 := hbr
  simpa [ContinuousLinearMap.inverse_equiv] using congrArg eqv hbr'
noncomputable def g_1n {d : ℕ} (g : Euc d → Euc d →L[ℝ] Euc d →L[ℝ] ℝ)
    (frame : Fin d → Euc d → Euc d) : (j : ℕ) → (hj : j < d) → Euc d → Euc d
  | j, hj => fun y =>
    let w := frame ⟨j, hj⟩ y -
      ∑ l : Fin j,
        let u := g_1n g frame l.1 (lt_trans l.2 hj) y
        g y u (frame ⟨j, hj⟩ y) • u
    (Real.sqrt (g y w w))⁻¹ • w
termination_by j => j
lemma g_1o {d : ℕ} {U : Set (Euc d)} (hU : IsOpen U) (g : Euc d → Euc d →L[ℝ] Euc d →L[ℝ] ℝ) (hg_smooth : ∀ p q : Fin d, ContDiffOn ℝ ∞ (fun y => g y (e_1b d p) (e_1b d q)) U)
    (hg_symm : ∀ y ∈ U, ∀ u v, g y u v = g y v u) (hg_pos : ∀ y ∈ U, ∀ u, u ≠ 0 → 0 < g y u u)
    (frame : Fin d → Euc d → Euc d) (hf_smooth : ∀ i, ContDiffOn ℝ ∞ (frame i) U)
    (hf_li : ∀ y ∈ U, LinearIndependent ℝ (fun i => frame i y)) :
    (∀ (j : ℕ) (hj : j < d), ContDiffOn ℝ ∞ (g_1n g frame j hj) U) ∧
    (∀ y ∈ U, ∀ (i j : ℕ) (hi : i < d) (hj : j < d), g y (g_1n g frame i hi y) (g_1n g frame j hj y) =
        if i = j then 1 else 0) ∧
    (∀ y ∈ U, ∀ (j : ℕ) (hj : j < d), g_1n g frame j hj y ∈
        Submodule.span ℝ ((fun i : Fin d => frame i y) '' {i : Fin d | (i : ℕ) ≤ j})) := by
  suffices hall : ∀ (m : ℕ) (hm : m ≤ d), (∀ (j : ℕ) (hj : j < m),
        ContDiffOn ℝ ∞ (g_1n g frame j (lt_of_lt_of_le hj hm)) U) ∧
      (∀ y ∈ U, ∀ (i j : ℕ) (hi : i < m) (hj : j < m), g y (g_1n g frame i (lt_of_lt_of_le hi hm) y)
            (g_1n g frame j (lt_of_lt_of_le hj hm) y) =
          if i = j then 1 else 0) ∧
      (∀ y ∈ U, ∀ (j : ℕ) (hj : j < m), g_1n g frame j (lt_of_lt_of_le hj hm) y ∈
          Submodule.span ℝ ((fun i : Fin d => frame i y) '' {i : Fin d | (i : ℕ) ≤ j})) by
    exact hall d le_rfl
  intro m hm
  induction m with
  | zero => exact ⟨fun _ h => by omega, fun _ _ _ _ h => by omega, fun _ _ _ h => by omega⟩
  | succ m ih =>
    have hm' : m < d := Nat.lt_of_succ_le hm
    rcases ih (le_of_lt hm') with ⟨ih_sm, ih_or, ih_sp⟩
    let w : Euc d → Euc d := fun y => frame ⟨m, hm'⟩ y -
        ∑ l : Fin m, g y (g_1n g frame l.1 (lt_trans l.2 hm') y) (frame ⟨m, hm'⟩ y) •
            g_1n g frame l.1 (lt_trans l.2 hm') y
    have hdef : ∀ y, g_1n g frame m hm' y = (Real.sqrt (g y (w y) (w y)))⁻¹ • w y := by
      intro y; rw [g_1n]
    have hw_sm : ContDiffOn ℝ ∞ w U := by
      refine (hf_smooth ⟨m, hm'⟩).sub (ContDiffOn.sum fun l _ => ?_)
      have hu := ih_sm l.1 l.2
      have hbil : ∀ {a b : Euc d → Euc d}, ContDiffOn ℝ ∞ a U → ContDiffOn ℝ ∞ b U → ContDiffOn ℝ ∞ (fun y => g y (a y) (b y)) U := fun {a b} ha hb => by
        have hexp : (fun y => g y (a y) (b y)) = fun y => ∑ p : Fin d, ∑ q : Fin d,
              (inner ℝ (e_1b d p) (a y) * inner ℝ (e_1b d q) (b y)) * g y (e_1b d p) (e_1b d q) := funext fun y => by
          have h1 : g y (a y) (b y) = ∑ p : Fin d, inner ℝ (e_1b d p) (a y) * g y (e_1b d p) (b y) := by
            conv_lhs => arg 1; arg 2; rw [← (e_1b d).sum_repr' (a y)]
            simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [h1]; refine Finset.sum_congr rfl fun p _ => ?_
          have h2 : g y (e_1b d p) (b y) = ∑ q : Fin d, inner ℝ (e_1b d q) (b y) * g y (e_1b d p) (e_1b d q) := by
            conv_lhs => arg 2; rw [← (e_1b d).sum_repr' (b y)]
            simp only [map_sum, map_smul, smul_eq_mul]
          rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
        rw [hexp]
        exact ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ =>
          (((innerSL ℝ (e_1b d p)).contDiff.comp_contDiffOn ha).mul
            ((innerSL ℝ (e_1b d q)).contDiff.comp_contDiffOn hb)).mul (hg_smooth p q)
      exact (hbil hu (hf_smooth ⟨m, hm'⟩)).smul hu
    have hw_ne : ∀ y ∈ U, w y ≠ 0 := by
      intro y hy hw0
      have hmem : frame ⟨m, hm'⟩ y ∈ Submodule.span ℝ ((fun i : Fin d => frame i y) '' {i : Fin d | (i : ℕ) < m}) := by
        rw [sub_eq_zero.mp hw0]
        refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
        refine Submodule.span_mono (Set.image_mono fun i hi => ?_) (ih_sp y hy l.1 l.2)
        exact lt_of_le_of_lt hi l.2
      have hnot : (⟨m, hm'⟩ : Fin d) ∉ {i : Fin d | (i : ℕ) < m} := by simp
      exact (LinearIndependent.notMem_span_image (hf_li y hy) hnot) hmem
    have hw_pos : ∀ y ∈ U, 0 < g y (w y) (w y) := fun y hy => hg_pos y hy (w y) (hw_ne y hy)
    have hw_orth : ∀ y ∈ U, ∀ l : Fin m, g y (g_1n g frame l.1 (lt_trans l.2 hm') y) (w y) = 0 := by
      intro y hy l
      simp only [w, map_sub, map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_eq_single l (fun l' _ hll' => by
          rw [ih_or y hy l.1 l'.1 l.2 l'.2, if_neg (fun h => hll' (Fin.ext h).symm), mul_zero])
        (fun hl => False.elim (hl (Finset.mem_univ l)))]
      rw [ih_or y hy l.1 l.1 l.2 l.2, if_pos rfl, mul_one, sub_self]
    have hum_sm : ContDiffOn ℝ ∞ (g_1n g frame m hm') U := by
      have hfun : g_1n g frame m hm' = fun y => (Real.sqrt (g y (w y) (w y)))⁻¹ • w y := funext hdef
      rw [hfun]
      have hgn : ContDiffOn ℝ ∞ (fun y => g y (w y) (w y)) U := by
        have hexp : (fun y => g y (w y) (w y)) = fun y => ∑ p : Fin d, ∑ q : Fin d,
              (inner ℝ (e_1b d p) (w y) * inner ℝ (e_1b d q) (w y)) * g y (e_1b d p) (e_1b d q) := funext fun y => by
          have h1 : g y (w y) (w y) = ∑ p : Fin d, inner ℝ (e_1b d p) (w y) * g y (e_1b d p) (w y) := by
            conv_lhs => arg 1; arg 2; rw [← (e_1b d).sum_repr' (w y)]
            simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [h1]; refine Finset.sum_congr rfl fun p _ => ?_
          have h2 : g y (e_1b d p) (w y) = ∑ q : Fin d, inner ℝ (e_1b d q) (w y) * g y (e_1b d p) (e_1b d q) := by
            conv_lhs => arg 2; rw [← (e_1b d).sum_repr' (w y)]
            simp only [map_sum, map_smul, smul_eq_mul]
          rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
        rw [hexp]
        exact ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ =>
          (((innerSL ℝ (e_1b d p)).contDiff.comp_contDiffOn hw_sm).mul
            ((innerSL ℝ (e_1b d q)).contDiff.comp_contDiffOn hw_sm)).mul (hg_smooth p q)
      have hsq : ContDiffOn ℝ ∞ (fun y => Real.sqrt (g y (w y) (w y))) U := fun y hy =>
        ((Real.contDiffAt_sqrt (n := ∞) (hw_pos y hy).ne').comp y (hgn.contDiffAt (hU.mem_nhds hy))).contDiffWithinAt
      have hinv : ContDiffOn ℝ ∞ (fun y => (Real.sqrt (g y (w y) (w y)))⁻¹) U :=
        hsq.inv fun y hy => (Real.sqrt_pos.mpr (hw_pos y hy)).ne'
      exact hinv.smul hw_sm
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact ih_sm j hlt
      · exact hum_sm
    · intro y hy i j hi hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
      · exact ih_or y hy i j hilt hjlt
      · rw [if_neg (ne_of_lt hilt), hdef y, map_smul, smul_eq_mul, hw_orth y hy ⟨i, hilt⟩, mul_zero]
      · rw [if_neg (ne_of_gt hjlt), hg_symm y hy, hdef y, map_smul, smul_eq_mul, hw_orth y hy ⟨j, hjlt⟩, mul_zero]
      · set s := Real.sqrt (g y (w y) (w y))
        have hs2 : s * s = g y (w y) (w y) := Real.mul_self_sqrt (hw_pos y hy).le
        have hsnz : s ≠ 0 := (Real.sqrt_pos.mpr (hw_pos y hy)).ne'
        rw [if_pos rfl, hdef y, map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        change s⁻¹ * (s⁻¹ * g y (w y) (w y)) = 1
        rw [← hs2]
        calc s⁻¹ * (s⁻¹ * (s * s)) = (s⁻¹ * s) * (s⁻¹ * s) := by ring
          _ = 1 := by rw [inv_mul_cancel₀ hsnz, one_mul]
    · intro y hy j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact ih_sp y hy j hlt
      · rw [hdef y]
        refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
        · exact Submodule.subset_span ⟨⟨j, hm'⟩, (le_rfl : j ≤ j), rfl⟩
        · refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
          exact Submodule.span_mono (Set.image_mono fun i hi => le_of_lt (lt_of_le_of_lt hi l.2)) (ih_sp y hy l.1 l.2)
lemma g_1p {d : ℕ} {U : Set (Euc d)} (hU : IsOpen U) {y₀ : Euc d} (hy₀ : y₀ ∈ U) (g : Euc d → Euc d →L[ℝ] Euc d →L[ℝ] ℝ) (hg_smooth : ∀ p q : Fin d, ContDiffOn ℝ ∞ (fun y => g y (e_1b d p) (e_1b d q)) U)
    (hg_pos : ∀ y ∈ U, ∀ u, u ≠ 0 → 0 < g y u u) (hg_symm : ∀ y ∈ U, ∀ u v, g y u v = g y v u)
    (hg0 : ∀ u v, g y₀ u v = inner ℝ u v) (hdg0 : ∀ u v, HasFDerivAt (fun y => g y u v) (0 : Euc d →L[ℝ] ℝ) y₀) :
    ∀ (j : ℕ) (hj : j < d), g_1n g (fun i _ => e_1b d i) j hj y₀ = e_1b d ⟨j, hj⟩ ∧
      fderiv ℝ (g_1n g (fun i _ => e_1b d i) j hj) y₀ = 0 := by
  let frame : Fin d → Euc d → Euc d := fun i _ => e_1b d i
  have hgs := (g_1o hU g hg_smooth hg_symm hg_pos frame
    (fun _ => contDiffOn_const) (fun _ _ => (e_1b d).toBasis.linearIndependent)).1
  have hbil_zero : ∀ (a b : Euc d → Euc d), HasFDerivAt a (0 : Euc d →L[ℝ] Euc d) y₀ → HasFDerivAt b (0 : Euc d →L[ℝ] Euc d) y₀ → HasFDerivAt (fun y => g y (a y) (b y)) (0 : Euc d →L[ℝ] ℝ) y₀ := by
    intro a b ha hb
    have hexp : (fun y => g y (a y) (b y)) = fun y => ∑ p : Fin d, ∑ q : Fin d, (inner ℝ (e_1b d p) (a y) * inner ℝ (e_1b d q) (b y)) * g y (e_1b d p) (e_1b d q) := by
      ext y
      have h1 : g y (a y) (b y) = ∑ p : Fin d, inner ℝ (e_1b d p) (a y) * g y (e_1b d p) (b y) := by
        conv_lhs => arg 1; arg 2; rw [← (e_1b d).sum_repr' (a y)]
        simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [h1]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h2 : g y (e_1b d p) (b y) = ∑ q : Fin d, inner ℝ (e_1b d q) (b y) * g y (e_1b d p) (e_1b d q) := by
        conv_lhs => arg 2; rw [← (e_1b d).sum_repr' (b y)]
        simp only [map_sum, map_smul, smul_eq_mul]
      rw [h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [hexp]
    have hterm : ∀ p q : Fin d, HasFDerivAt (fun y => (inner ℝ (e_1b d p) (a y) * inner ℝ (e_1b d q) (b y)) * g y (e_1b d p) (e_1b d q)) (0 : Euc d →L[ℝ] ℝ) y₀ := fun p q => by
      have hap : HasFDerivAt (fun y => inner ℝ (e_1b d p) (a y)) (0 : Euc d →L[ℝ] ℝ) y₀ := by
        have h0 := (innerSL ℝ (e_1b d p)).hasFDerivAt.comp y₀ ha
        rw [ContinuousLinearMap.comp_zero] at h0; exact h0
      have hbq : HasFDerivAt (fun y => inner ℝ (e_1b d q) (b y)) (0 : Euc d →L[ℝ] ℝ) y₀ := by
        have h0 := (innerSL ℝ (e_1b d q)).hasFDerivAt.comp y₀ hb
        rw [ContinuousLinearMap.comp_zero] at h0; exact h0
      have hprod : HasFDerivAt (fun y => inner ℝ (e_1b d p) (a y) * inner ℝ (e_1b d q) (b y)) (0 : Euc d →L[ℝ] ℝ) y₀ := by
        have h0 := hap.mul hbq
        rw [smul_zero, smul_zero, add_zero] at h0; exact h0
      have h0 := hprod.mul (hdg0 (e_1b d p) (e_1b d q))
      rw [smul_zero, smul_zero, add_zero] at h0; exact h0
    have hsp : ∀ p : Fin d, HasFDerivAt (fun y => ∑ q : Fin d, (inner ℝ (e_1b d p) (a y) * inner ℝ (e_1b d q) (b y)) * g y (e_1b d p) (e_1b d q)) (0 : Euc d →L[ℝ] ℝ) y₀ := fun p => by
      have h0 := HasFDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) => hterm p q
      rw [Finset.sum_const_zero] at h0; exact h0
    have h0 := HasFDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) => hsp p
    rw [Finset.sum_const_zero] at h0; exact h0
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    let w : Euc d → Euc d := fun y => e_1b d ⟨j, hj⟩ -
        ∑ l : Fin j, g y (g_1n g frame l.1 (lt_trans l.2 hj) y) (e_1b d ⟨j, hj⟩) •
            g_1n g frame l.1 (lt_trans l.2 hj) y
    have hdef : g_1n g frame j hj = fun y => (Real.sqrt (g y (w y) (w y)))⁻¹ • w y := by
      ext y; rw [g_1n]
    have hw0 : w y₀ = e_1b d ⟨j, hj⟩ := by
      simp only [w]
      have hsum : ∑ l : Fin j, g y₀ (g_1n g frame l.1 (lt_trans l.2 hj) y₀) (e_1b d ⟨j, hj⟩) • g_1n g frame l.1 (lt_trans l.2 hj) y₀ = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [(ih l.1 l.2 (lt_trans l.2 hj)).1, hg0,
          (e_1b d).orthonormal.2 (fun h => (ne_of_lt l.2) (congrArg Fin.val h)), zero_smul]
      rw [hsum, sub_zero]
    have hgw0 : g y₀ (w y₀) (w y₀) = 1 := by
      rw [hw0, hg0, real_inner_self_eq_norm_sq, (e_1b d).orthonormal.1, one_pow]
    have hu0 : g_1n g frame j hj y₀ = e_1b d ⟨j, hj⟩ := by
      rw [congrFun hdef y₀, hgw0, hw0]; simp
    have hul_hd : ∀ l : Fin j, HasFDerivAt (g_1n g frame l.1 (lt_trans l.2 hj)) (0 : Euc d →L[ℝ] Euc d) y₀ := fun l =>
      (ih l.1 l.2 (lt_trans l.2 hj)).2 ▸ (((hgs l.1 (lt_trans l.2 hj)).contDiffAt (hU.mem_nhds hy₀)).differentiableAt
          (by simp)).hasFDerivAt
    have hhw : HasFDerivAt w (0 : Euc d →L[ℝ] Euc d) y₀ := by
      have htl : ∀ l : Fin j, HasFDerivAt (fun y => g y (g_1n g frame l.1 (lt_trans l.2 hj) y) (e_1b d ⟨j, hj⟩) • g_1n g frame l.1 (lt_trans l.2 hj) y) (0 : Euc d →L[ℝ] Euc d) y₀ := fun l => by
        have hc0 := hbil_zero (g_1n g frame l.1 (lt_trans l.2 hj))
          (fun _ => e_1b d ⟨j, hj⟩) (hul_hd l) (hasFDerivAt_const (e_1b d ⟨j, hj⟩) y₀)
        have h0 := hc0.smul (hul_hd l)
        have hz : (g y₀ (g_1n g frame l.1 (lt_trans l.2 hj) y₀) (e_1b d ⟨j, hj⟩)) • (0 : Euc d →L[ℝ] Euc d) +
            (0 : Euc d →L[ℝ] ℝ).smulRight (g_1n g frame l.1 (lt_trans l.2 hj) y₀) = 0 := by ext; simp
        rw [hz] at h0; exact h0
      have hsum : HasFDerivAt (fun y => ∑ l : Fin j, g y (g_1n g frame l.1 (lt_trans l.2 hj) y) (e_1b d ⟨j, hj⟩) • g_1n g frame l.1 (lt_trans l.2 hj) y) (0 : Euc d →L[ℝ] Euc d) y₀ := by
        have h0 := HasFDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) => htl l
        rw [Finset.sum_const_zero] at h0; exact h0
      have h0 := (hasFDerivAt_const (e_1b d ⟨j, hj⟩) y₀).sub hsum
      rw [sub_zero] at h0; exact h0
    have hgn_hd : HasFDerivAt (fun y => g y (w y) (w y)) (0 : Euc d →L[ℝ] ℝ) y₀ := hbil_zero w w hhw hhw
    have hsq_hd : HasFDerivAt (fun y => Real.sqrt (g y (w y) (w y))) (0 : Euc d →L[ℝ] ℝ) y₀ := by
      have h0 := (Real.hasDerivAt_sqrt (by linarith [hgw0] : g y₀ (w y₀) (w y₀) ≠ 0)).comp_hasFDerivAt y₀ hgn_hd
      rw [smul_zero] at h0
      exact h0
    have hinv_hd : HasFDerivAt (fun y => (Real.sqrt (g y (w y) (w y)))⁻¹) (0 : Euc d →L[ℝ] ℝ) y₀ := by
      have h0 := (hasDerivAt_inv (by simp [hgw0] : Real.sqrt (g y₀ (w y₀) (w y₀)) ≠ 0)).comp_hasFDerivAt y₀ hsq_hd
      rw [smul_zero] at h0
      exact h0
    have hu_hd : HasFDerivAt (g_1n g frame j hj) (0 : Euc d →L[ℝ] Euc d) y₀ := by
      rw [hdef]
      have h0 := hinv_hd.smul hhw
      have hz : (Real.sqrt (g y₀ (w y₀) (w y₀)))⁻¹ • (0 : Euc d →L[ℝ] Euc d) +
          (0 : Euc d →L[ℝ] ℝ).smulRight (w y₀) = 0 := by ext; simp
      rw [hz] at h0; exact h0
    exact ⟨hu0, hu_hd.fderiv⟩
lemma c_1q {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc d) M] {m : ℕ} {A : M → Matrix (Fin m) (Fin m) ℝ} {x : M} (hA : ∀ i j, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => A z i j) x) :
    ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => (A z).det) x := by
  have heq : (fun z => (A z).det) = fun z => ∑ σ : Perm (Fin m), ((Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, A z (σ i) i := by
    ext z; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact ContMDiffAt.sum fun σ _ => contMDiffAt_const.mul (ContMDiffAt.prod fun i _ => hA (σ i) i)
lemma c_1r (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] (a b : M) {x : M} (ha : x ∈ (chartAt (Euc d) a).source) (hb : x ∈ (chartAt (Euc d) b).source) :
    ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d →L[ℝ] Euc d) ∞
      (fun z => fderiv ℝ ((chartAt (Euc d) b) ∘ (chartAt (Euc d) a).symm) (chartAt (Euc d) a z)) x := by
  let ea := chartAt (Euc d) a
  let eb := chartAt (Euc d) b
  have hca : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ ea.symm (ea x) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := a)).contMDiffAt
      (ea.open_target.mem_nhds (ea.map_source ha))
  have hcb : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ eb (ea.symm (ea x)) := by
    rw [ea.left_inv ha]
    exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := b)).contMDiffAt (eb.open_source.mem_nhds hb)
  have hcd : ContDiffAt ℝ ∞ (eb ∘ ea.symm) (ea x) := (hcb.comp (ea x) hca).contDiffAt
  exact (hcd.fderiv_right (by simp)).contMDiffAt.comp x
    ((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := a)).contMDiffAt (ea.open_source.mem_nhds ha))
lemma i_1s (d : ℕ) (M N : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (f : M → N) {s₁ s₂ : ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)} {x : M}
    (h1 : IsSmoothPullbackVecAt d M N f s₁ x) (h2 : IsSmoothPullbackVecAt d M N f s₂ x) :
    ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => inner ℝ (s₁ z) (s₂ z)) x :=
  ContMDiffAt.inner_bundle (IB := 𝓘(ℝ, Euc d)) (F := Euc d) (E := (TangentSpace 𝓘(ℝ, Euc d) : N → Type)) (b := f) h1 h2
lemma i_1t (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    {X Y : ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z} {x : M}
    (hX : IsSmoothVecAt d M X x) (hY : IsSmoothVecAt d M Y x) :
    ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => inner ℝ (X z) (Y z)) x :=
  i_1s d M M id hX hY
noncomputable def c_1u (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] (x₀ : M) (y : Euc d) : Euc d →L[ℝ] Euc d →L[ℝ] ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, inner ℝ (c_1i d M x₀ (e_1b d a) ((chartAt (Euc d) x₀).symm y))
      (c_1i d M x₀ (e_1b d b) ((chartAt (Euc d) x₀).symm y)) •
      (innerSL ℝ (e_1b d a)).smulRight (innerSL ℝ (e_1b d b))
lemma c_1v (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] (x₀ : M) {y : Euc d} (hy : y ∈ (chartAt (Euc d) x₀).target) (u v : Euc d) :
    c_1u d M x₀ y u v = inner ℝ (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀).symm y u)
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀).symm y v) := by
  let e := chartAt (Euc d) x₀
  have hcv : ∀ a : Fin d, c_1i d M x₀ (e_1b d a) (e.symm y) = mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm y (e_1b d a) := fun a => by
    change mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e (e.symm y)) (e_1b d a) = _
    rw [e.right_inv hy]
  have hexp : ∀ w : Euc d, mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm y w = ∑ a : Fin d, inner ℝ (e_1b d a) w • c_1i d M x₀ (e_1b d a) (e.symm y) := by
    intro w
    let L : Euc d →L[ℝ] TangentSpace 𝓘(ℝ, Euc d) (e.symm y) := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm y
    have hw : w = ∑ a : Fin d, inner ℝ (e_1b d a) w • e_1b d a := ((e_1b d).sum_repr' w).symm
    exact (congrArg L hw).trans ((map_sum L _ _).trans
      (Finset.sum_congr rfl fun a _ => (map_smul L _ _).trans (congrArg _ (hcv a).symm)))
  have hlhs : c_1u d M x₀ y u v = ∑ a : Fin d, ∑ b : Fin d, inner ℝ (c_1i d M x₀ (e_1b d a) (e.symm y)) (c_1i d M x₀ (e_1b d b) (e.symm y)) * (inner ℝ (e_1b d a) u * inner ℝ (e_1b d b) v) := by
    simp only [c_1u, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [hlhs, hexp u, hexp v, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]; ring
lemma c_1w (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    (x₀ : M) :
    (∀ a b : Fin d, ContDiffOn ℝ ∞ (fun y => c_1u d M x₀ y (e_1b d a) (e_1b d b)) (chartAt (Euc d) x₀).target) ∧
      (∀ y ∈ (chartAt (Euc d) x₀).target, ∀ u v, c_1u d M x₀ y u v = c_1u d M x₀ y v u) ∧
      (∀ y ∈ (chartAt (Euc d) x₀).target, ∀ u, u ≠ 0 → 0 < c_1u d M x₀ y u u) := by
  let e := chartAt (Euc d) x₀
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    have hpq : ∀ p q : Fin d, ContDiffOn ℝ ∞ (fun y => inner ℝ (c_1i d M x₀ (e_1b d p) (e.symm y)) (c_1i d M x₀ (e_1b d q) (e.symm y)) * (inner ℝ (e_1b d p) (e_1b d a) * inner ℝ (e_1b d q) (e_1b d b))) e.target := fun p q => by
      have h0 : ContDiffOn ℝ ∞ (fun y => inner ℝ (c_1i d M x₀ (e_1b d p) (e.symm y)) (c_1i d M x₀ (e_1b d q) (e.symm y))) e.target := fun y hy => by
        have hz : e.symm y ∈ e.source := e.map_target hy
        exact ((i_1t d M (c_1l d M x₀ (e.symm y) hz (e_1b d p)) (c_1l d M x₀ (e.symm y) hz (e_1b d q))).comp y
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := x₀)).contMDiffAt
            (e.open_target.mem_nhds hy))).contDiffAt.contDiffWithinAt
      exact h0.mul contDiffOn_const
    have hsm : ContDiffOn ℝ ∞ (fun y => ∑ p : Fin d, ∑ q : Fin d, inner ℝ (c_1i d M x₀ (e_1b d p) (e.symm y))
          (c_1i d M x₀ (e_1b d q) (e.symm y)) *
        (inner ℝ (e_1b d p) (e_1b d a) * inner ℝ (e_1b d q) (e_1b d b)))
        e.target := ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ => hpq p q
    refine hsm.congr fun y _ => ?_
    simp only [c_1u, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  · intro y hy u v
    rw [c_1v d M x₀ hy, c_1v d M x₀ hy, real_inner_comm]
  · intro y hy u hu
    rw [c_1v d M x₀ hy]
    refine real_inner_self_pos.mpr fun h0 => hu ?_
    have hc : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e (e.symm y) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm y u) = u :=
      DFunLike.congr_fun (m_1f d M x₀ hy) u
    rw [h0, map_zero] at hc
    exact hc.symm
noncomputable def l_1x (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] (x₀ : M) (i : Fin d) (z : M) : TangentSpace 𝓘(ℝ, Euc d) z :=
  mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀).symm (chartAt (Euc d) x₀ z)
    (g_1n (c_1u d M x₀) (fun a _ => e_1b d a) i.1 i.2 (chartAt (Euc d) x₀ z))
lemma l_1y (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    (x₀ : M) :
    (∀ (i : Fin d) {z : M}, z ∈ (chartAt (Euc d) x₀).source → IsSmoothVecAt d M (l_1x d M x₀ i) z) ∧
    (∀ {z : M}, z ∈ (chartAt (Euc d) x₀).source → Orthonormal ℝ (fun i : Fin d => l_1x d M x₀ i z)) := by
  let e := chartAt (Euc d) x₀
  obtain ⟨hsm, hsym, hpos⟩ := c_1w d M x₀
  obtain ⟨hgs_sm, hgs_on, _⟩ := g_1o e.open_target (c_1u d M x₀)
    hsm hsym hpos (fun a _ => e_1b d a) (fun _ => contDiffOn_const) (fun _ _ => (e_1b d).toBasis.linearIndependent)
  refine ⟨fun i z hz => ?_, fun {z} hz => ?_⟩
  · rw [i_1h d M (l_1x d M x₀ i) x₀ z hz]
    have hcomp : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞
        (fun w => g_1n (c_1u d M x₀) (fun a _ => e_1b d a) i.1 i.2 (e w)) z :=
      ((hgs_sm i.1 i.2).contDiffAt (e.open_target.mem_nhds (e.map_source hz))).contMDiffAt.comp z
        ((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := x₀)).contMDiffAt (e.open_source.mem_nhds hz))
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hz] with w hw
    have hc : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e (e.symm (e w)) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e w)
          (g_1n (c_1u d M x₀) (fun a _ => e_1b d a) i.1 i.2 (e w))) =
        g_1n (c_1u d M x₀) (fun a _ => e_1b d a) i.1 i.2 (e w) :=
      DFunLike.congr_fun (m_1f d M x₀ (e.map_source hw)) _
    rw [e.left_inv hw] at hc
    exact hc
  · have hy : e z ∈ e.target := e.map_source hz
    refine orthonormal_iff_ite.mpr fun i j => ?_
    have hcm : c_1u d M x₀ (e z) (g_1n (c_1u d M x₀) (fun a _ => e_1b d a) i.1 i.2 (e z)) (g_1n (c_1u d M x₀) (fun a _ => e_1b d a) j.1 j.2 (e z)) = inner ℝ (l_1x d M x₀ i z) (l_1x d M x₀ j z) := by
      have h0 := c_1v d M x₀ hy (g_1n (c_1u d M x₀) (fun a _ => e_1b d a) i.1 i.2 (e z))
        (g_1n (c_1u d M x₀) (fun a _ => e_1b d a) j.1 j.2 (e z))
      have heq_inner : ∀ {w₁ w₂ : M} (hw : w₁ = w₂) (u₁ u₂ : Euc d), @inner ℝ (TangentSpace 𝓘(ℝ, Euc d) w₁) _ (show TangentSpace 𝓘(ℝ, Euc d) w₁ from u₁) (show TangentSpace 𝓘(ℝ, Euc d) w₁ from u₂) =
          @inner ℝ (TangentSpace 𝓘(ℝ, Euc d) w₂) _ (show TangentSpace 𝓘(ℝ, Euc d) w₂ from u₁)
            (show TangentSpace 𝓘(ℝ, Euc d) w₂ from u₂) := by
        intro w₁ w₂ hw _ _; subst hw; rfl
      exact h0.trans (heq_inner (e.left_inv hz) _ _)
    have hif : (if i.1 = j.1 then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        simp only [if_neg hne, if_neg hij]
    exact hcm.symm.trans ((hgs_on (e z) hy i.1 j.1 i.2 j.2).trans hif)
noncomputable def l_1z (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    (x₀ : M) {z : M} (hz : z ∈ (chartAt (Euc d) x₀).source) :
    OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, Euc d) z) :=
  letI := f_1d d M z
  let hon := (l_1y d M x₀).2 hz
  let b0 := Module.Basis.mk hon.linearIndependent (by
    rw [top_le_iff]
    exact Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hon.linearIndependent).trans
        (by rw [Fintype.card_fin, f_1c d M z])))
  b0.toOrthonormalBasis (by simpa [b0] using hon)
lemma l_20 (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    (x₀ : M) {z : M} (hz : z ∈ (chartAt (Euc d) x₀).source) (i : Fin d) :
    l_1z d M x₀ hz i = l_1x d M x₀ i z := by
  simp [l_1z]
noncomputable def c_21 (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] (x₀ z : M) (a : Fin d) (v : TangentSpace 𝓘(ℝ, Euc d) z) : ℝ :=
  inner ℝ (e_1b d a) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀) z v)
lemma v_22 (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] (x₀ : M) {z : M} (hz : z ∈ (chartAt (Euc d) x₀).source) (v : TangentSpace 𝓘(ℝ, Euc d) z) :
    v = ∑ a : Fin d, c_21 d M x₀ z a v • c_1i d M x₀ (e_1b d a) z := by
  have hc : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀).symm (chartAt (Euc d) x₀ z)
      (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀) z v) = v :=
    DFunLike.congr_fun (m_1g d M x₀ z hz) v
  let u : Euc d := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀) z v
  have hu : u = ∑ a : Fin d, inner ℝ (e_1b d a) u • e_1b d a := ((e_1b d).sum_repr' u).symm
  let L : Euc d →L[ℝ] TangentSpace 𝓘(ℝ, Euc d) z :=
    mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀).symm (chartAt (Euc d) x₀ z)
  have hsum : L u = ∑ a : Fin d, c_21 d M x₀ z a v • c_1i d M x₀ (e_1b d a) z :=
    (congrArg L hu).trans ((map_sum L _ _).trans (Finset.sum_congr rfl fun a _ => map_smul L _ _))
  exact hc.symm.trans hsum
lemma c_23 (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] (x₀ : M) {x : M} (hx : x ∈ (chartAt (Euc d) x₀).source)
    {X : ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z} (hX : IsSmoothVecAt d M X x) (a : Fin d) :
    ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => c_21 d M x₀ z a (X z)) x :=
  (innerSL ℝ (e_1b d a)).contDiff.contDiffAt.contMDiffAt.comp x ((i_1h d M X x₀ x hx).mp hX)
lemma c_24 (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] (x₀ : M) {x : M} (hx : x ∈ (chartAt (Euc d) x₀).source) {X : ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z}
    (hX : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent
      (fun z : M => (TotalSpace.mk' (Euc d) z (X z) : TangentBundle 𝓘(ℝ, Euc d) M)) x)
    (a : Fin d) :
    MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (fun z => c_21 d M x₀ z a (X z)) x := by
  have : IsManifold 𝓘(ℝ, Euc d) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have htriv_x : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (fun z => (trivializationAt (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) x (TotalSpace.mk' (Euc d) z (X z))).2) x := by
    have hX' := hX; rw [mdifferentiableAt_totalSpace] at hX'; exact hX'.2
  have hcc := c_1r d M x x₀ (mem_chart_source (Euc d) x) hx
  have hcoord : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (fun z => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀) z (X z)) x := by
    refine ((hcc.mdifferentiableAt (by simp)).clm_apply htriv_x).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (Euc d) x).open_source.mem_nhds (mem_chart_source (Euc d) x),
      (chartAt (Euc d) x₀).open_source.mem_nhds hx] with z hzx hzx₀
    have h1 : (trivializationAt (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) x (TotalSpace.mk' (Euc d) z (X z))).2 = mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x) z (X z) := by
      rw [mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, Euc d)) hzx]; rfl
    have he1 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀) ((chartAt (Euc d) x).symm (chartAt (Euc d) x z)) := by
      rw [(chartAt (Euc d) x).left_inv hzx]
      exact ((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := x₀)).contMDiffAt
        ((chartAt (Euc d) x₀).open_source.mem_nhds hzx₀)).mdifferentiableAt (by simp)
    have he2 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x).symm (chartAt (Euc d) x z) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := x)).contMDiffAt
        ((chartAt (Euc d) x).open_target.mem_nhds ((chartAt (Euc d) x).map_source hzx))).mdifferentiableAt (by simp)
    have hmc : fderiv ℝ ((chartAt (Euc d) x₀) ∘ (chartAt (Euc d) x).symm) (chartAt (Euc d) x z) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x) z (X z)) = mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀) z
          (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x).symm (chartAt (Euc d) x z)
            (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x) z (X z))) := by
      have h0 := DFunLike.congr_fun (mfderiv_comp (chartAt (Euc d) x z) he1 he2)
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x) z (X z))
      rw [(chartAt (Euc d) x).left_inv hzx] at h0
      rw [← mfderiv_eq_fderiv]; exact h0
    have hc : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x).symm (chartAt (Euc d) x z)
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x) z (X z)) = X z :=
      DFunLike.congr_fun (m_1g d M x z hzx) (X z)
    exact ((congrArg _ h1).trans (hmc.trans (congrArg _ hc))).symm
  have hin : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (innerSL ℝ (e_1b d a))
      (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x₀) x (X x)) :=
    (innerSL ℝ (e_1b d a)).contDiff.contDiffAt.contMDiffAt
  exact (hin.mdifferentiableAt (by simp)).comp x hcoord
lemma a_25 {V F : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup F] [Module ℝ F] {d m : ℕ} (α : V [⋀^Fin m]→ₗ[ℝ] F) (c : Fin m → Fin d → ℝ) (e : Fin d → V) : α (fun i => ∑ a : Fin d, c i a • e a) =
      ∑ idx : Fin m → Fin d, (∏ i : Fin m, c i (idx i)) • α (fun i => e (idx i)) := by
  have hml := α.toMultilinearMap.map_sum_finset (fun i a => c i a • e a) (fun _ => (Finset.univ : Finset (Fin d)))
  simp only [Fintype.piFinset_univ] at hml
  change α.toMultilinearMap (fun i => ∑ a : Fin d, c i a • e a) = _
  rw [hml]
  exact Finset.sum_congr rfl fun idx _ => α.toMultilinearMap.map_smul_univ (fun i => c i (idx i)) _
lemma i_26 (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] {m : ℕ} {α : ScalarForm d M m} (h : ∀ (x : M) (idx : Fin m → Fin d), ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞
        (fun z => α z (fun i => c_1i d M x (e_1b d (idx i)) z)) x) :
    IsSmoothForm d M m α := by
  intro x X hX
  have hsum : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => ∑ idx : Fin m → Fin d,
        (∏ i : Fin m, c_21 d M x z (idx i) (X i z)) * α z (fun i => c_1i d M x (e_1b d (idx i)) z)) x :=
    ContMDiffAt.sum fun idx _ => (ContMDiffAt.prod fun i _ =>
        c_23 d M x (mem_chart_source (Euc d) x) (hX i) (idx i)).mul (h x idx)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (Euc d) x).open_source.mem_nhds (mem_chart_source (Euc d) x)] with z hz
  have hexp : (fun i => X i z) = fun i => ∑ a : Fin d, c_21 d M x z a (X i z) • c_1i d M x (e_1b d a) z :=
    funext fun i => v_22 d M x hz (X i z)
  have hrhs : α z (fun i => X i z) = ∑ idx : Fin m → Fin d, (∏ i : Fin m, c_21 d M x z (idx i) (X i z)) * α z (fun i => c_1i d M x (e_1b d (idx i)) z) := by
    rw [hexp, a_25]; simp [smul_eq_mul]
  exact hrhs
lemma i_27 (d : ℕ) (M N : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [TopologicalSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f)
    {s : ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)} {x : M} {y₀ : N}
    (hy₀ : f x ∈ (chartAt (Euc d) y₀).source) :
    IsSmoothPullbackVecAt d M N f s x ↔ ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞
        (fun z => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) y₀) (f z) (s z)) x := by
  rw [IsSmoothPullbackVecAt, contMDiffAt_totalSpace]
  have htriv : ∀ a y : N, y ∈ (chartAt (Euc d) a).source → ∀ v : TangentSpace 𝓘(ℝ, Euc d) y, (trivializationAt (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) a (TotalSpace.mk' (Euc d) y v)).2 =
          mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) a) y v := fun a y hy v => by
    rw [mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, Euc d)) hy]; rfl
  have hcc : ∀ a b : N, f x ∈ (chartAt (Euc d) a).source → f x ∈ (chartAt (Euc d) b).source →
      ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d →L[ℝ] Euc d) ∞
        (fun z => fderiv ℝ ((chartAt (Euc d) b) ∘ (chartAt (Euc d) a).symm)
          (chartAt (Euc d) a (f z))) x := fun a b ha hb =>
    (c_1r d N a b ha hb).comp x hf.contMDiffAt
  have hcc_eq : ∀ a b y : N, y ∈ (chartAt (Euc d) a).source → y ∈ (chartAt (Euc d) b).source → ∀ v : Euc d, fderiv ℝ ((chartAt (Euc d) b) ∘ (chartAt (Euc d) a).symm) (chartAt (Euc d) a y) v =
        mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) b) y (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) a).symm
            (chartAt (Euc d) a y) v) := fun a b y hya hyb v => by
    have h1 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) b) ((chartAt (Euc d) a).symm (chartAt (Euc d) a y)) := by
      rw [(chartAt (Euc d) a).left_inv hya]
      exact ((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := b)).contMDiffAt
        ((chartAt (Euc d) b).open_source.mem_nhds hyb)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) a).symm (chartAt (Euc d) a y) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := a)).contMDiffAt
        ((chartAt (Euc d) a).open_target.mem_nhds ((chartAt (Euc d) a).map_source hya))).mdifferentiableAt (by simp)
    have hmc := DFunLike.congr_fun (mfderiv_comp (chartAt (Euc d) a y) h1 h2) v
    rw [(chartAt (Euc d) a).left_inv hya] at hmc
    rw [← mfderiv_eq_fderiv]; exact hmc
  have hfx : f x ∈ (chartAt (Euc d) (f x)).source := mem_chart_source (Euc d) (f x)
  have hnhds : ∀ a : N, f x ∈ (chartAt (Euc d) a).source → ∀ᶠ z in 𝓝 x, f z ∈ (chartAt (Euc d) a).source := fun a ha =>
    hf.continuous.continuousAt.preimage_mem_nhds ((chartAt (Euc d) a).open_source.mem_nhds ha)
  constructor
  · rintro ⟨_, h⟩
    refine ((hcc (f x) y₀ hfx hy₀).clm_apply h).congr_of_eventuallyEq ?_
    filter_upwards [hnhds (f x) hfx, hnhds y₀ hy₀] with z hz1 hz2
    have ht := htriv (f x) (f z) hz1 (s z)
    have hce := hcc_eq (f x) y₀ (f z) hz1 hz2 (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) (f x)) (f z) (s z))
    have hc : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) (f x)).symm (chartAt (Euc d) (f x) (f z))
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) (f x)) (f z) (s z)) = s z :=
      DFunLike.congr_fun (m_1g d N (f x) (f z) hz1) (s z)
    exact ((congrArg _ ht).trans (hce.trans (congrArg _ hc))).symm
  · intro h
    refine ⟨hf.contMDiffAt, ((hcc y₀ (f x) hy₀ hfx).clm_apply h).congr_of_eventuallyEq ?_⟩
    filter_upwards [hnhds y₀ hy₀, hnhds (f x) hfx] with z hz2 hz1
    have ht := htriv (f x) (f z) hz1 (s z)
    have hce := hcc_eq y₀ (f x) (f z) hz2 hz1 (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) y₀) (f z) (s z))
    have hc : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) y₀).symm (chartAt (Euc d) y₀ (f z))
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) y₀) (f z) (s z)) = s z :=
      DFunLike.congr_fun (m_1g d N y₀ (f z) hz2) (s z)
    exact ht.trans ((hce.trans (congrArg _ hc)).symm)
lemma p_28 (d : ℕ) (M N : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [TopologicalSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f)
    {Y : ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y} {x : M} (hY : IsSmoothVecAt d N Y (f x)) :
    IsSmoothPullbackVecAt d M N f (fun z => Y (f z)) x :=
  hY.comp x hf.contMDiffAt
lemma m_29 (d : ℕ) (M N : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [TopologicalSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f)
    {X : ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z} {x : M} (hX : IsSmoothVecAt d M X x) :
    IsSmoothPullbackVecAt d M N f (fun z => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f z (X z)) x :=
  ((hf.contMDiff_tangentMap le_rfl).contMDiffAt).comp x hX
lemma i_2a (d : ℕ) (M N : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [TopologicalSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f)
    {k : ℕ} {α : ScalarForm d N k} (hα : IsSmoothForm d N k α) :
    IsSmoothForm d M k (pullbackForm d M N f α) := by
  intro x X hX
  have hs : ∀ i, IsSmoothPullbackVecAt d M N f (fun z => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f z (X i z)) x :=
    fun i => m_29 d M N hf (hX i)
  have hfx : f x ∈ (chartAt (Euc d) (f x)).source := mem_chart_source (Euc d) (f x)
  have hc : ∀ i a, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => c_21 d N (f x) (f z) a
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f z (X i z))) x := fun i a =>
    (innerSL ℝ (e_1b d a)).contDiff.contDiffAt.contMDiffAt.comp x ((i_27 d M N hf hfx).mp (hs i))
  have hsum : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => ∑ idx : Fin k → Fin d,
        (∏ i : Fin k, c_21 d N (f x) (f z) (idx i) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f z (X i z))) *
          α (f z) (fun i => c_1i d N (f x) (e_1b d (idx i)) (f z))) x :=
    ContMDiffAt.sum fun idx _ => (ContMDiffAt.prod fun i _ => hc i (idx i)).mul
        ((hα (f x) _ fun i => c_1l d N (f x) (f x) hfx (e_1b d (idx i))).comp x
          hf.contMDiffAt)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
    ((chartAt (Euc d) (f x)).open_source.mem_nhds hfx)] with z hz
  have hexp : (fun i => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f z (X i z)) = fun i => ∑ a : Fin d, c_21 d N (f x) (f z) a
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f z (X i z)) •
        c_1i d N (f x) (e_1b d a) (f z) :=
    funext fun i => v_22 d N (f x) hz _
  have hrhs : α (f z) (fun i => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f z (X i z)) = ∑ idx : Fin k → Fin d, (∏ i : Fin k, c_21 d N (f x) (f z) (idx i) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f z (X i z))) *
          α (f z) (fun i => c_1i d N (f x) (e_1b d (idx i)) (f z)) := by
    rw [hexp, a_25]; simp [smul_eq_mul]
  exact hrhs
lemma i_2b (d : ℕ) (M N : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f) {k : ℕ}
    {σ : ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))} {x : M} {y₀ : N}
    (hy₀ : f x ∈ (chartAt (Euc d) y₀).source) :
    IsSmoothExtSecAt d M N f k σ x ↔ ∀ I : Fin k ↪o Fin d, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞
        (fun z => extPowerInnerLinear k (σ z) (ιMulti ℝ k (fun i => l_1x d N y₀ (I i) (f z)))) x := by
  have hB : ∀ a : Fin d, IsSmoothPullbackVecAt d M N f (fun z => l_1x d N y₀ a (f z)) x := fun a => p_28 d M N hf
      ((l_1y d N y₀).1 a hy₀)
  refine ⟨fun h I => h _ (fun i => hB (I i)), fun h s hs => ?_⟩
  have hpair : ∀ i a, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => inner ℝ (l_1x d N y₀ a (f z)) (s i z)) x :=
    fun i a => i_1s d M N f (hB a) (hs i)
  have hidx_eq : ∀ {z : M} (hz : f z ∈ (chartAt (Euc d) y₀).source) (idx : Fin k → Fin d), extPowerInnerLinear k (σ z) (ιMulti ℝ k (fun i => l_1x d N y₀ (idx i) (f z))) = ∑ I : Fin k ↪o Fin d,
        extPowerInnerLinear k (σ z) (ιMulti ℝ k (fun i => l_1x d N y₀ (I i) (f z))) *
        Matrix.det (fun i j : Fin k => if I i = idx j then (1 : ℝ) else 0) := by
    intro z hz idx
    have hh := e_15 (l_1z d N y₀ hz) (σ z) idx
    simp only [l_20] at hh
    exact hh
  have hidx : ∀ idx : Fin k → Fin d, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => extPowerInnerLinear k (σ z)
        (ιMulti ℝ k (fun i => l_1x d N y₀ (idx i) (f z)))) x := fun idx =>
    (ContMDiffAt.sum fun I _ => (h I).mul contMDiffAt_const).congr_of_eventuallyEq (by
      filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
        ((chartAt (Euc d) y₀).open_source.mem_nhds hy₀)] with z hz
      exact hidx_eq hz idx)
  have hsum : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => ∑ idx : Fin k → Fin d,
        (∏ i : Fin k, inner ℝ (l_1x d N y₀ (idx i) (f z)) (s i z)) *
          extPowerInnerLinear k (σ z) (ιMulti ℝ k (fun i => l_1x d N y₀ (idx i) (f z)))) x :=
    ContMDiffAt.sum fun idx _ => (ContMDiffAt.prod fun i _ => hpair i (idx i)).mul (hidx idx)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
    ((chartAt (Euc d) y₀).open_source.mem_nhds hy₀)] with z hz
  have hh := e_1a (l_1z d N y₀ hz) (σ z) (fun i => s i z)
  simp only [l_20] at hh
  exact hh
lemma e_2c (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    {vol : ScalarForm d M d} (hvol : IsVolumeForm d M vol)
    {m : ℕ} (hm : m ≤ d) {α : ScalarForm d M m} (hα : IsSmoothForm d M m α) :
    ∃ sα : ScalarForm d M (d - m), IsHodgeStar d M vol m α sα := by
  have h : m + (d - m) = d := Nat.add_sub_of_le hm
  let sα : ScalarForm d M (d - m) := fun x => s_k h (s_1e d M x) (vol x (s_1e d M x)) (α x)
  have hchar : ∀ (x : M) (b : OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, Euc d) x))
      (β : TangentSpace 𝓘(ℝ, Euc d) x [⋀^Fin m]→ₗ[ℝ] ℝ)
      (v : Fin d → TangentSpace 𝓘(ℝ, Euc d) x),
      wedgeEval h β (sα x) v = formInner b β (α x) * vol x v := fun x b β v =>
    w_r h (s_1e d M x) b (vol x) (hvol.2 x (s_1e d M x)) (α x) β v
  refine ⟨sα, i_26 d M fun x idx => ?_, h, hchar⟩
  have hx : x ∈ (chartAt (Euc d) x).source := mem_chart_source (Euc d) x
  have hB : ∀ a, IsSmoothVecAt d M (l_1x d M x a) x := fun a => (l_1y d M x).1 a hx
  have hsum : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => ∑ I : Fin m ↪o Fin d,
        (vol z (fun a => l_1x d M x a z) * ((Perm.sign (s_e h I) : ℤ) : ℝ) * α z (fun i => l_1x d M x (I i) z)) *
          Matrix.det (fun j i : Fin (d - m) => inner ℝ (l_1x d M x (c_b I j) z) (c_1i d M x (e_1b d (idx i)) z))) x :=
    ContMDiffAt.sum fun I _ => (((hvol.1 x _ hB).mul contMDiffAt_const).mul (hα x _ fun i => hB (I i))).mul
        (c_1q fun j i => i_1t d M (hB (c_b I j)) (c_1l d M x x hx (e_1b d (idx i))))
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (Euc d) x).open_source.mem_nhds hx] with z hz
  have heq : sα z = s_k h (l_1z d M x hz) (vol z (l_1z d M x hz)) (α z) :=
    e_s h (l_1z d M x hz) (vol z) (hvol.2 z (l_1z d M x hz)) (α z) (sα z) fun β v => hchar z (l_1z d M x hz) β v
  have hsα_ev : sα z (fun i => c_1i d M x (e_1b d (idx i)) z) = ∑ I : Fin m ↪o Fin d, (vol z (fun a => l_1x d M x a z) * ((Perm.sign (s_e h I) : ℤ) : ℝ) * α z (fun i => l_1x d M x (I i) z)) *
          Matrix.det (fun j i : Fin (d - m) => inner ℝ (l_1x d M x (c_b I j) z) (c_1i d M x (e_1b d (idx i)) z)) := by
    rw [heq]
    simp only [s_k, LinearMap.coe_mk, AddHom.coe_mk, a_6, AlternatingMap.smul_apply, smul_eq_mul, b_2, comp_def, l_20]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hv : vol z (l_1z d M x hz) = vol z (fun a => l_1x d M x a z) :=
      congrArg (vol z) (funext (l_20 d M x hz))
    have hd : (Matrix.of fun i j : Fin (d - m) => inner ℝ (l_1x d M x (c_b I j) z) (c_1i d M x (e_1b d (idx i)) z)).det = (Matrix.of fun j i : Fin (d - m) => inner ℝ (l_1x d M x (c_b I j) z) (c_1i d M x (e_1b d (idx i)) z)).det := by
      rw [← Matrix.det_transpose]; rfl
    rw [hv]; exact congrArg (_ * ·) hd
  exact hsα_ev
lemma e_2d (d : ℕ) (M N : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {volM : ScalarForm d M d} (hvolM : IsVolumeForm d M volM) {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f)
    (k : ℕ) {m : ℕ} (hm : m ≤ d) {Φ : BundleForm d M N f k m}
    (hΦ : IsSmoothBundleForm d M N f k m Φ) :
    ∃ sΦ : BundleForm d M N f k (d - m), IsBundleHodgeStar d M N volM f k m Φ sΦ := by
  have h : m + (d - m) = d := Nat.add_sub_of_le hm
  let sΦ : BundleForm d M N f k (d - m) := fun x => b_12 h (s_1e d M x) (volM x (s_1e d M x)) (s_1e d N (f x)) (Φ x)
  have hchar : ∀ (x : M) (u : ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x))) (b : OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, Euc d) x)) (β : TangentSpace 𝓘(ℝ, Euc d) x [⋀^Fin m]→ₗ[ℝ] ℝ) (v : Fin d → TangentSpace 𝓘(ℝ, Euc d) x),
      wedgeEval h β ((extPowerInnerLinear k u).compAlternatingMap (sΦ x)) v =
        formInner b β ((extPowerInnerLinear k u).compAlternatingMap (Φ x)) * volM x v := by
    intro x u b β v
    rw [p_13 h (s_1e d M x) (volM x (s_1e d M x)) (s_1e d N (f x)) (Φ x) u]
    exact w_r h (s_1e d M x) b (volM x) (hvolM.2 x (s_1e d M x)) _ β v
  refine ⟨sΦ, fun x X hX => ?_, h, hchar⟩
  have hfx : f x ∈ (chartAt (Euc d) (f x)).source := mem_chart_source (Euc d) (f x)
  rw [i_2b d M N hf hfx]
  intro J
  let uJ : ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z)) := fun z => ιMulti ℝ k (fun i => l_1x d N (f x) (J i) (f z))
  let αJ : ScalarForm d M m := fun z => (extPowerInnerLinear k (uJ z)).compAlternatingMap (Φ z)
  have hB : ∀ a, IsSmoothVecAt d M (l_1x d M x a) x := fun a => (l_1y d M x).1 a (mem_chart_source (Euc d) x)
  have hBN : ∀ i, IsSmoothPullbackVecAt d M N f (fun z => l_1x d N (f x) (J i) (f z)) x := fun i => p_28 d M N hf
      ((l_1y d N (f x)).1 (J i) hfx)
  have hαJ : ∀ I : Fin m ↪o Fin d, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞
      (fun z => αJ z (fun i => l_1x d M x (I i) z)) x := fun I =>
    (hΦ x (fun i => l_1x d M x (I i)) (fun i => hB (I i))
      (fun i z => l_1x d N (f x) (J i) (f z)) hBN).congr_of_eventuallyEq
      (Eventually.of_forall fun z => e_y k (uJ z) (Φ z (fun i => l_1x d M x (I i) z)))
  have hsum : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => ∑ I : Fin m ↪o Fin d,
        (volM z (fun a => l_1x d M x a z) * ((Perm.sign (s_e h I) : ℤ) : ℝ) * αJ z (fun i => l_1x d M x (I i) z)) *
          Matrix.det (fun j i : Fin (d - m) => inner ℝ (l_1x d M x (c_b I j) z) (X i z))) x :=
    ContMDiffAt.sum fun I _ => (((hvolM.1 x _ hB).mul contMDiffAt_const).mul (hαJ I)).mul
        (c_1q fun j i => i_1t d M (hB (c_b I j)) (hX i))
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (Euc d) x).open_source.mem_nhds (mem_chart_source (Euc d) x)] with z hz
  have hsym := e_y k (sΦ z (fun i => X i z)) (uJ z)
  have heq : (extPowerInnerLinear k (uJ z)).compAlternatingMap (sΦ z) =
      s_k h (l_1z d M x hz) (volM z (l_1z d M x hz)) (αJ z) :=
    e_s h (l_1z d M x hz) (volM z) (hvolM.2 z (l_1z d M x hz)) (αJ z) _ fun β v => hchar z (uJ z) (l_1z d M x hz) β v
  have hev : ((extPowerInnerLinear k (uJ z)).compAlternatingMap (sΦ z)) (fun i => X i z) = ∑ I : Fin m ↪o Fin d, (volM z (fun a => l_1x d M x a z) * ((Perm.sign (s_e h I) : ℤ) : ℝ) * αJ z (fun i => l_1x d M x (I i) z)) *
          Matrix.det (fun j i : Fin (d - m) => inner ℝ (l_1x d M x (c_b I j) z) (X i z)) := by
    rw [heq]
    simp only [s_k, LinearMap.coe_mk, AddHom.coe_mk, a_6, AlternatingMap.smul_apply, smul_eq_mul, b_2, comp_def, l_20]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hv : volM z (l_1z d M x hz) = volM z (fun a => l_1x d M x a z) :=
      congrArg (volM z) (funext (l_20 d M x hz))
    have hd : (Matrix.of fun i j : Fin (d - m) => inner ℝ (l_1x d M x (c_b I j) z) (X i z)).det = (Matrix.of fun j i : Fin (d - m) => inner ℝ (l_1x d M x (c_b I j) z) (X i z)).det := by
      rw [← Matrix.det_transpose]; rfl
    rw [hv]; exact congrArg (_ * ·) hd
  exact hsym.trans hev
def i_2e {α : Type*} {r : ℕ} (p : Fin (r + 1)) (v₀ : α) (u : Fin r → α) (t : Fin (r + 1)) : α :=
  if h : (t : ℕ) < (p : ℕ) then u ⟨(t : ℕ), by omega⟩
  else if h2 : (t : ℕ) = (p : ℕ) then v₀
  else u ⟨(t : ℕ) - 1, by have := t.2; omega⟩
lemma a_2f {V F : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup F] [Module ℝ F] {r : ℕ} (α : V [⋀^Fin (r + 1)]→ₗ[ℝ] F) (v₀ : V) (u : Fin r → V) :
    ∀ (k : ℕ) (hk : k < r + 1), α (Fin.cons v₀ u) = ((-1 : ℝ) ^ k) • α (i_2e ⟨k, hk⟩ v₀ u)
  | 0, hk => by
    have h0 : i_2e (⟨0, hk⟩ : Fin (r + 1)) v₀ u = Fin.cons v₀ u := by
      ext t; refine Fin.cases (by simp [i_2e]) (fun q => by
        have h1 : ¬ ((q.succ : ℕ) < 0) := Nat.not_lt_zero _
        have h2 : (q.succ : ℕ) ≠ 0 := Nat.succ_ne_zero _
        change i_2e ⟨0, hk⟩ v₀ u q.succ = u q
        dsimp only [i_2e]; rw [dif_neg h1, dif_neg h2]
        exact congrArg u (Fin.ext (Nat.succ_sub_one q.1))) t
    rw [h0, pow_zero, one_smul]
  | k + 1, hk => by
    have hk0 : k < r + 1 := Nat.lt_of_succ_lt hk
    let p0 : Fin (r + 1) := ⟨k, hk0⟩
    let p1 : Fin (r + 1) := ⟨k + 1, hk⟩
    have hswap : i_2e p1 v₀ u ∘ Equiv.swap p0 p1 = i_2e p0 v₀ u := by
      ext t
      by_cases h1 : t = p0
      · subst h1
        simp only [comp_apply, Equiv.swap_apply_left, i_2e, p0, p1]
        simp
      · by_cases h2 : t = p1
        · subst h2
          simp only [comp_apply, Equiv.swap_apply_right, i_2e, p0, p1]
          simp
        · have hv1 : (t : ℕ) ≠ k := fun hv => h1 (Fin.ext hv)
          have hv2 : (t : ℕ) ≠ k + 1 := fun hv => h2 (Fin.ext hv)
          simp only [comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, i_2e, p0, p1]
          by_cases hlt : (t : ℕ) < k
          · have hlt' : (t : ℕ) < k + 1 := Nat.lt_succ_of_lt hlt
            rw [dif_pos hlt', dif_pos hlt]
          · have hlt' : ¬ ((t : ℕ) < k + 1) := fun h => hlt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hv1)
            rw [dif_neg hlt', dif_neg hv2, dif_neg hlt, dif_neg hv1]
    have hne : p0 ≠ p1 := fun h => Nat.ne_of_lt (Nat.lt_succ_self k) (congrArg Fin.val h)
    have hstep : α (i_2e p0 v₀ u) = -α (i_2e p1 v₀ u) := by
      rw [← hswap, α.map_swap _ hne]
    rw [a_2f α v₀ u k hk0]
    change ((-1 : ℝ) ^ k) • α (i_2e p0 v₀ u) = ((-1 : ℝ) ^ (k + 1)) • α (i_2e p1 v₀ u)
    rw [hstep, pow_succ, mul_comm ((-1 : ℝ) ^ k) (-1), mul_smul, neg_one_smul, smul_neg]
lemma i_2g {α : Type*} {r : ℕ} (w : Fin (r + 2) → α) (i : Fin (r + 1)) (j : Fin (r + 2)) (hij : (i : ℕ) < (j : ℕ)) : i_2e (⟨(j : ℕ) - 1, by omega⟩ : Fin (r + 1)) (w j) (i.removeNth (j.removeNth w)) = i.castSucc.removeNth w := by
  ext t
  simp only [i_2e, Fin.removeNth]
  have hsu : ∀ {n : ℕ} (a : Fin (n + 1)) (b : Fin n), ((a.succAbove b : Fin (n + 1)) : ℕ) = if (b : ℕ) < (a : ℕ) then (b : ℕ) else (b : ℕ) + 1 := by
    intro n a b
    by_cases h : (b : ℕ) < (a : ℕ)
    · have h' : b.castSucc < a := h
      simp [Fin.succAbove, h, h']
    · have h' : ¬ (b.castSucc < a) := h
      simp [Fin.succAbove, h, h']
  have _ := t.2; have _ := i.2; have _ := j.2
  have hvc : (i.castSucc : ℕ) = (i : ℕ) := rfl
  split_ifs with h1 h2 <;> (apply congrArg w; apply Fin.ext; simp only [hsu, hvc]; split_ifs <;> omega)
lemma i_2h {α : Type*} {r : ℕ} (w : Fin (r + 2) → α) (i : Fin (r + 1)) (j : Fin (r + 2)) (hij : (i : ℕ) < (j : ℕ)) : i_2e i (w i.castSucc) (i.removeNth (j.removeNth w)) = j.removeNth w := by
  ext t
  simp only [i_2e, Fin.removeNth]
  have hsu : ∀ {n : ℕ} (a : Fin (n + 1)) (b : Fin n), ((a.succAbove b : Fin (n + 1)) : ℕ) = if (b : ℕ) < (a : ℕ) then (b : ℕ) else (b : ℕ) + 1 := by
    intro n a b
    by_cases h : (b : ℕ) < (a : ℕ)
    · have h' : b.castSucc < a := h
      simp [Fin.succAbove, h, h']
    · have h' : ¬ (b.castSucc < a) := h
      simp [Fin.succAbove, h, h']
  have _ := t.2; have _ := i.2; have _ := j.2
  have hvc : (i.castSucc : ℕ) = (i : ℕ) := rfl
  split_ifs with h1 h2
  · apply congrArg w; apply Fin.ext; simp only [hsu]; split_ifs <;> omega
  · apply congrArg w; apply Fin.ext; simp only [hsu, hvc]; split_ifs <;> omega
  · have ht1 : 1 ≤ (t : ℕ) := by omega
    apply congrArg w; apply Fin.ext; simp only [hsu]; split_ifs <;> omega
lemma r_2i {α : Type*} {r : ℕ} (w : Fin (r + 2) → α) (i : Fin (r + 1)) (j : Fin (r + 2)) (hij : (i : ℕ) < (j : ℕ)) : (⟨(j : ℕ) - 1, by omega⟩ : Fin (r + 1)).removeNth (i.castSucc.removeNth w) = i.removeNth (j.removeNth w) := by
  ext t
  simp only [Fin.removeNth]
  have hsu : ∀ {n : ℕ} (a : Fin (n + 1)) (b : Fin n), ((a.succAbove b : Fin (n + 1)) : ℕ) = if (b : ℕ) < (a : ℕ) then (b : ℕ) else (b : ℕ) + 1 := by
    intro n a b
    by_cases h : (b : ℕ) < (a : ℕ)
    · have h' : b.castSucc < a := h
      simp [Fin.succAbove, h, h']
    · have h' : ¬ (b.castSucc < a) := h
      simp [Fin.succAbove, h, h']
  have _ := t.2; have _ := i.2; have _ := j.2
  apply congrArg w; apply Fin.ext
  simp only [hsu, Fin.val_castSucc]; split_ifs <;> omega
noncomputable def c_2j (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] {F : M → Type*} [∀ z, AddCommGroup (F z)] [∀ z, Module ℝ (F z)] (x : M) (D : (∀ z : M, F z) → TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] F x)
    (m : ℕ) (Ψ : ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z [⋀^Fin m]→ₗ[ℝ] F z)
    (X : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z) : F x :=
  (∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) •
    D (fun z => Ψ z (i.removeNth (fun t => X t z))) (X i x)) +
  cartanBracketSum d M x m (Ψ x) X
lemma c_2k (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] {F : M → Type*} [∀ z, AddCommGroup (F z)] [∀ z, Module ℝ (F z)] (Good : (∀ z : M, F z) → Prop)
    (x : M) (D : (∀ z : M, F z) → TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] F x)
    (hD_congr : ∀ {σ₁ σ₂}, Good σ₁ → (∀ᶠ z in 𝓝 x, σ₁ z = σ₂ z) → D σ₁ = D σ₂)
    (hD_add : ∀ {σ₁ σ₂}, Good σ₁ → Good σ₂ → D (σ₁ + σ₂) = D σ₁ + D σ₂)
    (hD_leib : ∀ (φ : M → ℝ) {σ}, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ x → Good σ →
      ∀ v, D (fun z => φ z • σ z) v = (mvfderiv 𝓘(ℝ, Euc d) φ x v) • σ x + φ x • D σ v)
    (m : ℕ) (Ψ : ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z [⋀^Fin m]→ₗ[ℝ] F z)
    (hΨ : ∀ Y : Fin m → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z,
      (∀ j, IsSmoothVecAt d M (Y j) x) → Good (fun z => Ψ z (fun j => Y j z))) :
    let cv : TangentSpace 𝓘(ℝ, Euc d) x → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z :=
      fun v => c_1i d M x (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x) x v)
    (∀ X : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z, (∀ i, IsSmoothVecAt d M (X i) x) → c_2j d M x D m Ψ X =
        ∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) •
          D (fun z => Ψ z (i.removeNth (fun t => cv (X t x) z))) (X i x)) ∧
    (∃ η : TangentSpace 𝓘(ℝ, Euc d) x [⋀^Fin (m + 1)]→ₗ[ℝ] F x, ∀ v : Fin (m + 1) → TangentSpace 𝓘(ℝ, Euc d) x,
        η v = ∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) •
          D (fun z => Ψ z (i.removeNth (fun t => cv (v t) z))) (v i)) := by
  classical
  let e := chartAt (Euc d) x
  intro cv
  have hcv_sm : ∀ v, IsSmoothVecAt d M (cv v) x := fun _ => c_1l d M x x (mem_chart_source (Euc d) x) _
  have hcv_at : ∀ v, cv v x = v := fun v => c_1k d M x v
  have hgood_congr : ∀ {X : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z}, (∀ t, IsSmoothVecAt d M (X t) x) → ∀ i₀ Y, IsSmoothVecAt d M Y x → Y =ᶠ[𝓝 x] X i₀ → c_2j d M x D m Ψ (update X i₀ Y) = c_2j d M x D m Ψ X := by
    intro X hX i₀ Y hY heq
    have hUp : ∀ t, IsSmoothVecAt d M (update X i₀ Y t) x := fun t => by
      by_cases ht : t = i₀
      · subst ht; simpa using hY
      · simpa [ht] using hX t
    have hUp_eq : ∀ t, update X i₀ Y t =ᶠ[𝓝 x] X t := fun t => by
      by_cases ht : t = i₀
      · subst ht; simpa only [update_self] using heq
      · exact Eventually.of_forall fun z => congrFun (update_of_ne ht Y X) z
    have hUp_at : ∀ t, update X i₀ Y t x = X t x := fun t => (hUp_eq t).self_of_nhds
    dsimp only [c_2j]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hfeq : ∀ᶠ z in 𝓝 x, Ψ z (i.removeNth (fun t => update X i₀ Y t z)) = Ψ z (i.removeNth (fun t => X t z)) := by
        filter_upwards [eventually_all.mpr hUp_eq] with z hz
        exact congrArg (Ψ z) (funext fun j => hz (i.succAbove j))
      have hgd_up : Good (fun z => Ψ z (i.removeNth (fun t => update X i₀ Y t z))) :=
        hΨ (i.removeNth (update X i₀ Y)) fun _ => hUp _
      rw [DFunLike.congr_fun (hD_congr hgd_up hfeq), hUp_at]
    · cases m with
      | zero => rfl
      | succ r =>
        dsimp only [cartanBracketSum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · rw [Filter.EventuallyEq.mlieBracket_vectorField_eq (hUp_eq i.castSucc) (hUp_eq j), funext hUp_at]
        · rfl
  have hslot_add : ∀ {X : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z}, (∀ t, IsSmoothVecAt d M (X t) x) → ∀ i₀ Y₁ Y₂, IsSmoothVecAt d M Y₁ x → IsSmoothVecAt d M Y₂ x → c_2j d M x D m Ψ (update X i₀ (Y₁ + Y₂)) =
        c_2j d M x D m Ψ (update X i₀ Y₁) + c_2j d M x D m Ψ (update X i₀ Y₂) := by
    intro X hX i₀ Y₁ Y₂ hY₁ hY₂
    have hU1 : ∀ t, IsSmoothVecAt d M (update X i₀ Y₁ t) x := fun t => by
      by_cases ht : t = i₀
      · subst ht; simpa using hY₁
      · simpa [ht] using hX t
    have hU2 : ∀ t, IsSmoothVecAt d M (update X i₀ Y₂ t) x := fun t => by
      by_cases ht : t = i₀
      · subst ht; simpa using hY₂
      · simpa [ht] using hX t
    have h1 : (∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) • D (fun z => Ψ z (i.removeNth (fun t => update X i₀ (Y₁ + Y₂) t z))) (update X i₀ (Y₁ + Y₂) i x)) = (∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) •
          D (fun z => Ψ z (i.removeNth (fun t => update X i₀ Y₁ t z))) (update X i₀ Y₁ i x)) +
        (∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) •
          D (fun z => Ψ z (i.removeNth (fun t => update X i₀ Y₂ t z))) (update X i₀ Y₂ i x)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_add]; congr 1
      by_cases hi : i = i₀
      · subst hi
        have hfn : ∀ Y, (fun z => Ψ z (i.removeNth (fun t => update X i Y t z))) = (fun z => Ψ z (i.removeNth (fun t => X t z))) := fun Y => by
          ext z; congr 1; ext j; simp [Fin.removeNth, Fin.succAbove_ne]
        simp only [hfn, update_self, Pi.add_apply, map_add]
      · have hfn : (fun z => Ψ z (i.removeNth (fun t => update X i₀ (Y₁ + Y₂) t z))) =
            (fun z => Ψ z (i.removeNth (fun t => update X i₀ Y₁ t z))) +
            (fun z => Ψ z (i.removeNth (fun t => update X i₀ Y₂ t z))) := by
          ext z
          obtain ⟨q, hq⟩ : ∃ q : Fin m, i.succAbove q = i₀ := Fin.exists_succAbove_eq (Ne.symm hi)
          have hupd : ∀ Y : ∀ z, TangentSpace 𝓘(ℝ, Euc d) z, i.removeNth (fun t => update X i₀ Y t z) = update (i.removeNth (fun t => X t z)) q (Y z) := fun Y => by
            ext j
            by_cases hj : j = q
            · subst hj; simp [Fin.removeNth, hq]
            · have hne : i.succAbove j ≠ i₀ := fun he => hj (Fin.succAbove_right_injective (he.trans hq.symm))
              simp [Fin.removeNth, hj, hne]
          simp only [Pi.add_apply, hupd, (Ψ z).map_update_add]
        have hg1 : Good (fun z => Ψ z (i.removeNth (fun t => update X i₀ Y₁ t z))) := hΨ (i.removeNth (update X i₀ Y₁)) fun _ => hU1 _
        have hg2 : Good (fun z => Ψ z (i.removeNth (fun t => update X i₀ Y₂ t z))) := hΨ (i.removeNth (update X i₀ Y₂)) fun _ => hU2 _
        rw [hfn, hD_add hg1 hg2]
        simp [hi]
    have h2 : cartanBracketSum d M x m (Ψ x) (update X i₀ (Y₁ + Y₂)) = cartanBracketSum d M x m (Ψ x) (update X i₀ Y₁) + cartanBracketSum d M x m (Ψ x) (update X i₀ Y₂) := by
      cases m with
      | zero => simp [cartanBracketSum]
      | succ r =>
        have : IsManifold 𝓘(ℝ, Euc d) 1 M := IsManifold.of_le (n := ∞) (by simp)
        dsimp only [cartanBracketSum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hij
        · rw [← smul_add]; congr 1
          by_cases hci : i.castSucc = i₀
          · have hnj : j ≠ i₀ := fun he => ne_of_lt hij (congrArg Fin.val (hci.trans he.symm))
            have htail : ∀ Y : ∀ z, TangentSpace 𝓘(ℝ, Euc d) z, i.removeNth (j.removeNth (fun t => update X i₀ Y t x)) = i.removeNth (j.removeNth (fun t => X t x)) := fun Y => by
              ext l; simp only [Fin.removeNth]
              have hne : j.succAbove (i.succAbove l) ≠ i₀ := by
                rw [← hci]; intro he
                by_cases hlt : (i.succAbove l).castSucc < j
                · rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at he
                  exact Fin.succAbove_ne i l (Fin.castSucc_injective _ he)
                · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)] at he
                  have h1 : (j : ℕ) ≤ (i.succAbove l : ℕ) := not_lt.mp hlt
                  have h2 : (i.succAbove l : ℕ) + 1 = (i : ℕ) := congrArg Fin.val he
                  omega
              exact congrFun (update_of_ne hne Y X) x
            rw [htail (Y₁ + Y₂), htail Y₁, htail Y₂, hci]
            simp only [update_self, update_of_ne hnj]
            rw [VectorField.mlieBracket_add_left (hY₁.mdifferentiableAt (by simp)) (hY₂.mdifferentiableAt (by simp))]
            let tail : Fin r → TangentSpace 𝓘(ℝ, Euc d) x := i.removeNth (j.removeNth (fun t => X t x))
            have hma := (Ψ x).map_update_add (Fin.cons (0 : TangentSpace 𝓘(ℝ, Euc d) x) tail) 0
              (VectorField.mlieBracket 𝓘(ℝ, Euc d) Y₁ (X j) x)
              (VectorField.mlieBracket 𝓘(ℝ, Euc d) Y₂ (X j) x)
            simp only [Fin.update_cons_zero] at hma
            exact hma
          · by_cases hcj : j = i₀
            · have htail : ∀ Y : ∀ z, TangentSpace 𝓘(ℝ, Euc d) z,
                  i.removeNth (j.removeNth (fun t => update X i₀ Y t x)) =
                    i.removeNth (j.removeNth (fun t => X t x)) := fun Y => by
                ext l; simp [Fin.removeNth, ← hcj, Fin.succAbove_ne]
              rw [htail (Y₁ + Y₂), htail Y₁, htail Y₂]
              have hni : i.castSucc ≠ i₀ := hci
              rw [hcj]; simp only [update_self, update_of_ne hni]
              rw [VectorField.mlieBracket_add_right (hY₁.mdifferentiableAt (by simp)) (hY₂.mdifferentiableAt (by simp))]
              let tail : Fin r → TangentSpace 𝓘(ℝ, Euc d) x := i.removeNth (i₀.removeNth (fun t => X t x))
              have hma := (Ψ x).map_update_add (Fin.cons (0 : TangentSpace 𝓘(ℝ, Euc d) x) tail) 0
                (VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i.castSucc) Y₁ x)
                (VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i.castSucc) Y₂ x)
              simp only [Fin.update_cons_zero] at hma
              exact hma
            · obtain ⟨q1, hq1⟩ := Fin.exists_succAbove_eq (Ne.symm hcj)
              have hq1_ne : q1 ≠ i := fun he => by
                rw [he, Fin.succAbove_of_castSucc_lt _ _ (show i.castSucc < j from hij)] at hq1
                exact hci hq1
              obtain ⟨q2, hq2⟩ := Fin.exists_succAbove_eq hq1_ne
              let base : Fin (r + 1) → TangentSpace 𝓘(ℝ, Euc d) x :=
                Fin.cons (VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i.castSucc) (X j) x)
                  (i.removeNth (j.removeNth (fun t => X t x)))
              have hcons : ∀ Y : ∀ z, TangentSpace 𝓘(ℝ, Euc d) z, (Fin.cons (VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i.castSucc) (X j) x) (i.removeNth (j.removeNth (fun t => update X i₀ Y t x))) : Fin (r + 1) → TangentSpace 𝓘(ℝ, Euc d) x) =
                  update base q2.succ (Y x) := fun Y => by
                ext l; refine Fin.cases ?_ (fun l' => ?_) l
                · exact (update_of_ne (f := base) (Fin.succ_ne_zero q2).symm (Y x)).symm
                · by_cases hl : l' = q2
                  · subst hl
                    have hu : update base l'.succ (Y x) l'.succ = Y x := update_self l'.succ (Y x) base
                    have hidx_eq : j.succAbove (i.succAbove l') = i₀ := (congrArg j.succAbove hq2).trans hq1
                    rw [hu]; change update X i₀ Y (j.succAbove (i.succAbove l')) x = Y x
                    rw [hidx_eq, update_self]
                  · have hne : j.succAbove (i.succAbove l') ≠ i₀ := fun he => hl (Fin.succAbove_right_injective
                        ((Fin.succAbove_right_injective (he.trans hq1.symm)).trans hq2.symm))
                    have hu : update base q2.succ (Y x) l'.succ = base l'.succ :=
                      update_of_ne (f := base) (Fin.succ_inj.not.mpr hl) (Y x)
                    rw [hu]; exact congrFun (update_of_ne hne Y X) x
              simp only [update_of_ne hci, update_of_ne hcj, hcons, Pi.add_apply, (Ψ x).map_update_add]
        · simp
    dsimp only [c_2j]; rw [h1, h2]; abel
  have hslot_smul : ∀ {X : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z}, (∀ t, IsSmoothVecAt d M (X t) x) → ∀ i₀ (φ : M → ℝ), ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ x →
      c_2j d M x D m Ψ (update X i₀ (fun z => φ z • X i₀ z)) = φ x • c_2j d M x D m Ψ X := by
    intro X hX i₀ φ hφ
    let X' := update X i₀ (fun z => φ z • X i₀ z)
    have h1 : (∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) • D (fun z => Ψ z (i.removeNth (fun t => X' t z))) (X' i x)) = φ x • (∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) • D (fun z => Ψ z (i.removeNth (fun t => X t z))) (X i x)) +
        ∑ i ∈ Finset.univ.erase i₀, ((-1 : ℝ) ^ (i : ℕ) * mvfderiv 𝓘(ℝ, Euc d) φ x (X i x)) •
          Ψ x (i.removeNth (fun t => X t x)) := by
      have hterm : ∀ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) • D (fun z => Ψ z (i.removeNth (fun t => X' t z))) (X' i x) = φ x • (((-1 : ℝ) ^ (i : ℕ)) • D (fun z => Ψ z (i.removeNth (fun t => X t z))) (X i x)) + (if i = i₀ then 0 else
            ((-1 : ℝ) ^ (i : ℕ) * mvfderiv 𝓘(ℝ, Euc d) φ x (X i x)) •
              Ψ x (i.removeNth (fun t => X t x))) := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          have hfn : (fun z => Ψ z (i.removeNth (fun t => X' t z))) = (fun z => Ψ z (i.removeNth (fun t => X t z))) := by
            ext z; congr 1; ext j; simp [X', Fin.removeNth, Fin.succAbove_ne]
          simp only [hfn, X', update_self, map_smul, ↓reduceIte, add_zero]
          rw [smul_comm]
        · obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
          have hfn : (fun z => Ψ z (i.removeNth (fun t => X' t z))) = fun z => φ z • Ψ z (i.removeNth (fun t => X t z)) := by
            ext z
            have hupd : i.removeNth (fun t => X' t z) = update (i.removeNth (fun t => X t z)) q (φ z • X i₀ z) := by
              ext j
              by_cases hj : j = q
              · subst hj; simp [X', Fin.removeNth, hq]
              · have hne : i.succAbove j ≠ i₀ := fun he => hj (Fin.succAbove_right_injective (he.trans hq.symm))
                simp [X', Fin.removeNth, hj, hne]
            rw [hupd, (Ψ z).map_update_smul]
            congr 2; ext j
            by_cases hj : j = q
            · subst hj; simp [Fin.removeNth, hq]
            · simp [hj]
          have hXi' : X' i x = X i x := by simp [X', hi]
          have hgd : Good (fun z => Ψ z (i.removeNth (fun t => X t z))) := hΨ (i.removeNth X) fun _ => hX _
          rw [if_neg hi, hfn, hXi', hD_leib φ hφ hgd, smul_add,
            smul_smul, smul_comm ((-1 : ℝ) ^ (i : ℕ)) (φ x), add_comm]
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.smul_sum]
      congr 1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)
    have h2 : cartanBracketSum d M x m (Ψ x) X' = φ x • cartanBracketSum d M x m (Ψ x) X - ∑ i ∈ Finset.univ.erase i₀, ((-1 : ℝ) ^ (i : ℕ) * mvfderiv 𝓘(ℝ, Euc d) φ x (X i x)) • Ψ x (i.removeNth (fun t => X t x)) := by
      cases m with
      | zero =>
        have hem : (Finset.univ : Finset (Fin 1)).erase i₀ = ∅ := by
          ext i; simp [Subsingleton.elim i i₀]
        rw [hem, Finset.sum_empty]; simp [cartanBracketSum]
      | succ r =>
        have : IsManifold 𝓘(ℝ, Euc d) 1 M := IsManifold.of_le (n := ∞) (by simp)
        let extra : Fin (r + 2) → F x := fun t => ((-1 : ℝ) ^ (t : ℕ) * mvfderiv 𝓘(ℝ, Euc d) φ x (X t x)) •
            Ψ x (t.removeNth (fun s => X s x))
        have hpair : ∀ (i : Fin (r + 1)) (j : Fin (r + 2)), (i : ℕ) < (j : ℕ) → ((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ))) • Ψ x (Fin.cons (VectorField.mlieBracket 𝓘(ℝ, Euc d) (X' i.castSucc) (X' j) x) (i.removeNth (j.removeNth (fun t => X' t x)))) =
            φ x • (((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ))) •
              Ψ x (Fin.cons (VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i.castSucc) (X j) x)
                (i.removeNth (j.removeNth (fun t => X t x))))) +
            (if i.castSucc = i₀ then -extra j
             else if j = i₀ then -extra i.castSucc
             else 0) := by
          intro i j hij
          by_cases hci : i.castSucc = i₀
          · have hnj : j ≠ i₀ := fun he => ne_of_lt hij (congrArg Fin.val (hci.trans he.symm))
            have htail : i.removeNth (j.removeNth (fun t => X' t x)) = i.removeNth (j.removeNth (fun t => X t x)) := by
              ext l; simp only [Fin.removeNth]
              have hne : j.succAbove (i.succAbove l) ≠ i₀ := by
                rw [← hci]; intro he
                by_cases hlt : (i.succAbove l).castSucc < j
                · rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at he
                  exact Fin.succAbove_ne i l (Fin.castSucc_injective _ he)
                · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)] at he
                  have h1 : (j : ℕ) ≤ (i.succAbove l : ℕ) := not_lt.mp hlt
                  have h2 : (i.succAbove l : ℕ) + 1 = (i : ℕ) := congrArg Fin.val he
                  omega
              exact congrFun (update_of_ne hne (fun z => φ z • X i₀ z) X) x
            have hbr : VectorField.mlieBracket 𝓘(ℝ, Euc d) (X' i.castSucc) (X' j) x = -(mvfderiv 𝓘(ℝ, Euc d) φ x (X j x)) • X i.castSucc x + φ x • VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i.castSucc) (X j) x := by
              have hX'i : X' i.castSucc = φ • X i.castSucc := by ext z; simp [X', hci]
              have hX'j : X' j = X j := by simp [X', hnj]
              rw [hX'i, hX'j]
              exact VectorField.mlieBracket_smul_left (hφ.mdifferentiableAt (by simp))
                ((hX i.castSucc).mdifferentiableAt (by simp))
            rw [if_pos hci, htail, hbr]
            let u := i.removeNth (j.removeNth (fun t => X t x))
            have hlin : Ψ x (Fin.cons (-(mvfderiv 𝓘(ℝ, Euc d) φ x (X j x)) • X i.castSucc x + φ x • VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i.castSucc) (X j) x) u) = (-(mvfderiv 𝓘(ℝ, Euc d) φ x (X j x))) • Ψ x (Fin.cons (X i.castSucc x) u) +
                φ x • Ψ x (Fin.cons (VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i.castSucc) (X j) x)
                  u) := by
              have hadd := (Ψ x).map_update_add (Fin.cons 0 u) 0 (-(mvfderiv 𝓘(ℝ, Euc d) φ x (X j x)) • X i.castSucc x)
                (φ x • VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i.castSucc) (X j) x)
              have hs1 := (Ψ x).map_update_smul (Fin.cons (X i.castSucc x) u) 0 (-(mvfderiv 𝓘(ℝ, Euc d) φ x (X j x)))
              have hs2 := (Ψ x).map_update_smul
                (Fin.cons (VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i.castSucc) (X j) x) u) 0 (φ x)
              simp only [Fin.update_cons_zero] at hadd hs1 hs2
              rw [hadd, hs1, hs2]
            rw [hlin, smul_add, smul_comm ((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ))) (φ x), add_comm]
            congr 1
            rw [a_2f (Ψ x) _ _ (i : ℕ) i.2, i_2h (fun t => X t x) i j hij, smul_smul, smul_smul]
            have hsign : (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) * (-mvfderiv 𝓘(ℝ, Euc d) φ x (X j x)) * (-1 : ℝ) ^ (i : ℕ) = -((-1 : ℝ) ^ (j : ℕ) * mvfderiv 𝓘(ℝ, Euc d) φ x (X j x)) := by
              have hi2 : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
                rw [← pow_add, ← two_mul, pow_mul]; norm_num
              rw [pow_add]
              linear_combination -((-1 : ℝ) ^ (j : ℕ) * mvfderiv 𝓘(ℝ, Euc d) φ x (X j x)) * hi2
            rw [hsign, neg_smul]
          · by_cases hcj : j = i₀
            · have htail : i.removeNth (j.removeNth (fun t => X' t x)) =
                  i.removeNth (j.removeNth (fun t => X t x)) := by
                ext l; simp [X', Fin.removeNth, ← hcj, Fin.succAbove_ne]
              have hbr : VectorField.mlieBracket 𝓘(ℝ, Euc d) (X' i.castSucc) (X' j) x = (mvfderiv 𝓘(ℝ, Euc d) φ x (X i.castSucc x)) • X j x + φ x • VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i.castSucc) (X j) x := by
                have hX'i : X' i.castSucc = X i.castSucc := by simp [X', hci]
                have hX'j : X' j = φ • X j := by ext z; simp [X', hcj]
                rw [hX'i, hX'j]
                exact VectorField.mlieBracket_smul_right (hφ.mdifferentiableAt (by simp))
                  ((hX j).mdifferentiableAt (by simp))
              rw [if_neg hci, if_pos hcj, htail, hbr]
              let u := i.removeNth (j.removeNth (fun t => X t x))
              have hlin : Ψ x (Fin.cons ((mvfderiv 𝓘(ℝ, Euc d) φ x (X i.castSucc x)) • X j x + φ x • VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i.castSucc) (X j) x) u) = (mvfderiv 𝓘(ℝ, Euc d) φ x (X i.castSucc x)) • Ψ x (Fin.cons (X j x) u) +
                  φ x • Ψ x (Fin.cons (VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i.castSucc) (X j) x)
                    u) := by
                have hadd := (Ψ x).map_update_add (Fin.cons 0 u) 0 ((mvfderiv 𝓘(ℝ, Euc d) φ x (X i.castSucc x)) • X j x)
                  (φ x • VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i.castSucc) (X j) x)
                have hs1 := (Ψ x).map_update_smul (Fin.cons (X j x) u) 0 (mvfderiv 𝓘(ℝ, Euc d) φ x (X i.castSucc x))
                have hs2 := (Ψ x).map_update_smul
                  (Fin.cons (VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i.castSucc) (X j) x) u) 0 (φ x)
                simp only [Fin.update_cons_zero] at hadd hs1 hs2
                rw [hadd, hs1, hs2]
              rw [hlin, smul_add, smul_comm ((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ))) (φ x), add_comm]
              congr 1
              rw [a_2f (Ψ x) _ _ ((j : ℕ) - 1) (by omega), i_2g (fun t => X t x) i j hij, smul_smul, smul_smul]
              have hjpos : (j : ℕ) = ((j : ℕ) - 1) + 1 := by omega
              have hsign : (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) * mvfderiv 𝓘(ℝ, Euc d) φ x (X i.castSucc x) * (-1 : ℝ) ^ ((j : ℕ) - 1) = -((-1 : ℝ) ^ (i : ℕ) * mvfderiv 𝓘(ℝ, Euc d) φ x (X i.castSucc x)) := by
                have hj2 : (-1 : ℝ) ^ ((j : ℕ) - 1) * (-1 : ℝ) ^ ((j : ℕ) - 1) = 1 := by
                  rw [← pow_add, ← two_mul, pow_mul]; norm_num
                have hsplit' : (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) = -((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ ((j : ℕ) - 1)) := by
                  rw [pow_add, hjpos, pow_succ]; norm_num
                rw [hsplit']
                linear_combination
                  -((-1 : ℝ) ^ (i : ℕ) * mvfderiv 𝓘(ℝ, Euc d) φ x (X i.castSucc x)) * hj2
              dsimp only [extra, Fin.val_castSucc]
              rw [hsign, neg_smul]
            · rw [if_neg hci, if_neg hcj, add_zero]
              have hX'i : X' i.castSucc = X i.castSucc := by simp [X', hci]
              have hX'j : X' j = X j := by simp [X', hcj]
              obtain ⟨q1, hq1⟩ := Fin.exists_succAbove_eq (Ne.symm hcj)
              have hq1_ne : q1 ≠ i := fun he => by
                rw [he, Fin.succAbove_of_castSucc_lt _ _ (show i.castSucc < j from hij)] at hq1
                exact hci hq1
              obtain ⟨q2, hq2⟩ := Fin.exists_succAbove_eq hq1_ne
              let base : Fin (r + 1) → TangentSpace 𝓘(ℝ, Euc d) x :=
                Fin.cons (VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i.castSucc) (X j) x)
                  (i.removeNth (j.removeNth (fun t => X t x)))
              have hidx_q : j.succAbove (i.succAbove q2) = i₀ := (congrArg j.succAbove hq2).trans hq1
              have hbq : base q2.succ = X i₀ x := congrFun (congrArg X hidx_q) x
              have hcons : (Fin.cons (VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i.castSucc) (X j) x) (i.removeNth (j.removeNth (fun t => X' t x))) : Fin (r + 1) → TangentSpace 𝓘(ℝ, Euc d) x) = update base q2.succ (φ x • base q2.succ) := by
                ext l; refine Fin.cases ?_ (fun l' => ?_) l
                · exact (update_of_ne (f := base) (Fin.succ_ne_zero q2).symm _).symm
                · by_cases hl : l' = q2
                  · subst hl
                    have hu : update base l'.succ (φ x • base l'.succ) l'.succ = φ x • X i₀ x := by
                      rw [update_self, hbq]
                    rw [hu]; change X' (j.succAbove (i.succAbove l')) x = φ x • X i₀ x
                    rw [hidx_q]; simp [X']
                  · have hne : j.succAbove (i.succAbove l') ≠ i₀ := fun he => hl (Fin.succAbove_right_injective
                        ((Fin.succAbove_right_injective (he.trans hq1.symm)).trans hq2.symm))
                    have hu : update base q2.succ (φ x • base q2.succ) l'.succ = base l'.succ :=
                      update_of_ne (f := base) (Fin.succ_inj.not.mpr hl) _
                    rw [hu]; exact congrFun (update_of_ne hne _ X) x
              rw [hX'i, hX'j, hcons, (Ψ x).map_update_smul base q2.succ (φ x),
                show update base q2.succ (base q2.succ) = base from update_eq_self q2.succ base,
                smul_comm]
        have hrw : cartanBracketSum d M x (r + 1) (Ψ x) X' = φ x • cartanBracketSum d M x (r + 1) (Ψ x) X + ∑ i : Fin (r + 1), ∑ j : Fin (r + 2), if (i : ℕ) < (j : ℕ) then (if i.castSucc = i₀ then -extra j
                 else if j = i₀ then -extra i.castSucc
                 else 0)
              else 0 := by
          dsimp only [cartanBracketSum]
          simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : (i : ℕ) < (j : ℕ)
          · simp only [if_pos hij]; exact hpair i j hij
          · simp [if_neg hij]
        rw [hrw, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        rw [Finset.sum_comm]
        have hswap_sum : (∑ j : Fin (r + 2), ∑ i : Fin (r + 1), if (i : ℕ) < (j : ℕ) then if i.castSucc = i₀ then -extra j else if j = i₀ then -extra i.castSucc else 0 else 0) =
            ∑ t : Fin (r + 2), if t ∈ Finset.univ.erase i₀ then -extra t else 0 := by
          calc _ = (∑ j : Fin (r + 2), ∑ i : Fin (r + 1), if (i : ℕ) < (j : ℕ) ∧ i.castSucc = i₀ then -extra j else 0) +
                (∑ j : Fin (r + 2), ∑ i : Fin (r + 1),
                  if (i : ℕ) < (j : ℕ) ∧ j = i₀ then -extra i.castSucc else 0) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hij : (i : ℕ) < (j : ℕ)
                · by_cases hci : i.castSucc = i₀
                  · have hnj : j ≠ i₀ := fun he => ne_of_lt hij (congrArg Fin.val (hci.trans he.symm))
                    simp [hij, hci, hnj]
                  · by_cases hcj : j = i₀ <;> simp [hij, hci, hcj]
                · simp [hij]
            _ = (∑ t : Fin (r + 2), if (i₀ : ℕ) < (t : ℕ) then -extra t else 0) +
                (∑ t : Fin (r + 2), if (t : ℕ) < (i₀ : ℕ) then -extra t else 0) := by
                congr 1
                · refine Finset.sum_congr rfl fun t _ => ?_
                  by_cases hgt : (i₀ : ℕ) < (t : ℕ)
                  · let i0' : Fin (r + 1) := ⟨(i₀ : ℕ), by omega⟩
                    rw [if_pos hgt, Finset.sum_eq_single i0']
                    · have hc : i0'.castSucc = i₀ := Fin.ext rfl
                      simp [i0', hgt, hc]
                    · intro i _ hne
                      have hnc : i.castSucc ≠ i₀ := fun hc => hne (Fin.ext (by simpa [i0'] using congrArg Fin.val hc))
                      simp [hnc]
                    · simp
                  · rw [if_neg hgt]
                    refine Finset.sum_eq_zero fun i _ => ?_
                    split_ifs with h
                    · exact False.elim (hgt (by rw [← h.2]; exact h.1))
                    · rfl
                · rw [Finset.sum_eq_single i₀]
                  · symm
                    calc (∑ t : Fin (r + 2), if (t : ℕ) < (i₀ : ℕ) then -extra t else 0)
                        = ∑ i : Fin (r + 1), if (i : ℕ) < (i₀ : ℕ) then -extra i.castSucc else 0 := by
                          rw [Fin.sum_univ_castSucc]
                          have hlast : ¬ ((Fin.last (r + 1) : ℕ) < (i₀ : ℕ)) := by
                            have := i₀.2; simp only [Fin.val_last, not_lt]; omega
                          rw [if_neg hlast, add_zero]; rfl
                      _ = _ := Finset.sum_congr rfl fun i _ => by
                          by_cases h : (i : ℕ) < (i₀ : ℕ)
                          · exact (if_pos h).trans (if_pos ⟨h, rfl⟩).symm
                          · exact (if_neg h).trans (if_neg (fun h' : (i : ℕ) < (i₀ : ℕ) ∧ i₀ = i₀ => h h'.1)).symm
                  · intro j _ hnj; exact Finset.sum_eq_zero fun _ _ => by simp [hnj]
                  · simp
            _ = ∑ t : Fin (r + 2), if t ∈ Finset.univ.erase i₀ then -extra t else 0 := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun t _ => ?_
                rcases lt_trichotomy (t : ℕ) (i₀ : ℕ) with hlt | heq | hgt
                · have hne : t ≠ i₀ := fun he => ne_of_lt hlt (congrArg Fin.val he)
                  have hng : ¬ ((i₀ : ℕ) < (t : ℕ)) := not_lt.mpr (le_of_lt hlt)
                  simp [hlt, hng, hne]
                · have he : t = i₀ := Fin.ext heq; subst he; simp
                · have hne : t ≠ i₀ := fun he => ne_of_gt hgt (congrArg Fin.val he)
                  have hnl : ¬ ((t : ℕ) < (i₀ : ℕ)) := not_lt.mpr (le_of_lt hgt)
                  simp [hgt, hnl, hne]
        rw [hswap_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext t; simp
    dsimp only [c_2j]; rw [h1, h2, smul_add]; abel
  have hslot_sum : ∀ (s : Finset (Fin d)) {X : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z}, (∀ t, IsSmoothVecAt d M (X t) x) → ∀ i₀ (Y : Fin d → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z), (∀ a ∈ s, IsSmoothVecAt d M (Y a) x) →
      c_2j d M x D m Ψ (update X i₀ (fun z => ∑ a ∈ s, Y a z)) = ∑ a ∈ s, c_2j d M x D m Ψ (update X i₀ (Y a)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro X hX i₀ _ _
      simp only [Finset.sum_empty]
      have hU0 : ∀ t, IsSmoothVecAt d M (update X i₀ 0 t) x := fun t => by
        by_cases ht : t = i₀
        · subst ht; simp only [update_self]
          rw [i_1h d M _ x x (mem_chart_source (Euc d) x)]
          exact (contMDiffAt_const (c := (0 : Euc d))).congr_of_eventuallyEq
            (Eventually.of_forall fun z => map_zero (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e z))
        · simpa only [update_of_ne ht] using hX t
      have h0 := hslot_smul hU0 i₀ (fun _ => (0 : ℝ)) contMDiffAt_const
      have hup0 : update (update X i₀ 0) i₀ (fun z => (0 : ℝ) • update X i₀ 0 i₀ z) =
          update X i₀ (fun _ => 0) := funext fun t => funext fun z => by
        by_cases ht : t = i₀
        · subst ht; simp
        · simp only [update_of_ne ht]
      rw [hup0, zero_smul] at h0; exact h0
    | insert a s ha ih =>
      intro X hX i₀ Y hY
      have hsum_sm : IsSmoothVecAt d M (fun z => ∑ b ∈ s, Y b z) x := by
        rw [i_1h d M _ x x (mem_chart_source (Euc d) x)]
        have hs' : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞
            (fun z => ∑ b ∈ s, mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e z (Y b z)) x :=
          ContMDiffAt.sum fun b hb => (i_1h d M _ x x (mem_chart_source (Euc d) x)).mp (hY b (Finset.mem_insert_of_mem hb))
        exact hs'.congr_of_eventuallyEq (Eventually.of_forall fun z => map_sum _ _ _)
      have hfn : (fun z => ∑ b ∈ insert a s, Y b z) = Y a + (fun z => ∑ b ∈ s, Y b z) := by
        ext z; simp [Finset.sum_insert ha]
      rw [hfn, hslot_add hX i₀ _ _ (hY a (Finset.mem_insert_self a s)) hsum_sm,
        ih hX i₀ Y (fun b hb => hY b (Finset.mem_insert_of_mem hb)), Finset.sum_insert ha]
  have hslot_repl : ∀ {X : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z}, (∀ t, IsSmoothVecAt d M (X t) x) → ∀ i₀, c_2j d M x D m Ψ X = c_2j d M x D m Ψ (update X i₀ (cv (X i₀ x))) := by
    intro X hX i₀
    let Y : Fin d → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z := fun a z => c_21 d M x z a (X i₀ z) • c_1i d M x (e_1b d a) z
    have hY_sm : ∀ a, IsSmoothVecAt d M (Y a) x := fun a =>
      (c_23 d M x (mem_chart_source (Euc d) x) (hX i₀) a).smul_section
        (c_1l d M x x (mem_chart_source (Euc d) x) (e_1b d a))
    have hsum_sm : IsSmoothVecAt d M (fun z => ∑ a : Fin d, Y a z) x := by
      rw [i_1h d M _ x x (mem_chart_source (Euc d) x)]
      exact (ContMDiffAt.sum fun a _ => (i_1h d M _ x x (mem_chart_source (Euc d) x)).mp
          (hY_sm a)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => map_sum _ _ _)
    have heq1 : (fun z => ∑ a : Fin d, Y a z) =ᶠ[𝓝 x] X i₀ := by
      filter_upwards [e.open_source.mem_nhds (mem_chart_source (Euc d) x)] with z hz
      exact (v_22 d M x hz (X i₀ z)).symm
    have hcv_exp : cv (X i₀ x) = fun z => ∑ a : Fin d, c_21 d M x x a (X i₀ x) • c_1i d M x (e_1b d a) z := by
      ext z; dsimp only [cv, c_1i, c_21]
      let L := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z)
      let u := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e x (X i₀ x)
      exact (congrArg L ((e_1b d).sum_repr' u).symm).trans
        ((map_sum L _ _).trans (Finset.sum_congr rfl fun a _ => map_smul L _ _))
    rw [(hgood_congr hX i₀ _ hsum_sm heq1).symm, hslot_sum Finset.univ hX i₀ Y (fun a _ => hY_sm a), hcv_exp,
      hslot_sum Finset.univ hX i₀ (fun a z => c_21 d M x x a (X i₀ x) • c_1i d M x (e_1b d a) z)
        (fun a _ => contMDiffAt_const.smul_section (c_1l d M x x (mem_chart_source (Euc d) x) (e_1b d a)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hU : ∀ t, IsSmoothVecAt d M (update X i₀ (c_1i d M x (e_1b d a)) t) x := fun t => by
      by_cases ht : t = i₀
      · subst ht; simpa using c_1l d M x x (mem_chart_source (Euc d) x) (e_1b d a)
      · simpa [ht] using hX t
    have hs1 := hslot_smul hU i₀ (fun z => c_21 d M x z a (X i₀ z)) (c_23 d M x (mem_chart_source (Euc d) x) (hX i₀) a)
    have hs2 := hslot_smul hU i₀ (fun _ => c_21 d M x x a (X i₀ x)) contMDiffAt_const
    simp only [update_self, update_idem] at hs1 hs2
    exact hs1.trans hs2.symm
  have hall_repl : ∀ (k : ℕ) (hk : k ≤ m + 1) (X : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z), (∀ t, IsSmoothVecAt d M (X t) x) → c_2j d M x D m Ψ X = c_2j d M x D m Ψ (fun t => if (t : ℕ) < k then cv (X t x) else X t) := by
    intro k
    induction k with
    | zero => intro _ _ _; simp
    | succ k ih =>
      intro hk X hX
      rw [ih (Nat.le_of_succ_le hk) X hX]
      let Xk : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z := fun t => if (t : ℕ) < k then cv (X t x) else X t
      have hXk : ∀ t, IsSmoothVecAt d M (Xk t) x := fun t => by
        dsimp only [Xk]; split_ifs <;> [exact hcv_sm _; exact hX t]
      let ik : Fin (m + 1) := ⟨k, hk⟩
      have hstep := hslot_repl hXk ik
      have hXik : Xk ik x = X ik x := by simp [Xk, ik]
      rw [hstep, hXik]
      congr 1; ext t z
      by_cases ht : t = ik
      · subst ht; simp [ik]
      · have hne : (t : ℕ) ≠ k := fun hv => ht (Fin.ext hv)
        have hiff : ((t : ℕ) < k + 1) ↔ ((t : ℕ) < k) := by omega
        simp [ht, Xk, hiff]
  have hbr_cv : ∀ v : Fin (m + 1) → TangentSpace 𝓘(ℝ, Euc d) x, cartanBracketSum d M x m (Ψ x) (fun t => cv (v t)) = 0 := by
    intro v
    cases m with
    | zero => rfl
    | succ r =>
      dsimp only [cartanBracketSum]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs
      · have hbr : VectorField.mlieBracket 𝓘(ℝ, Euc d) (cv (v i.castSucc)) (cv (v j)) x = 0 :=
          m_1m d M x x (mem_chart_source (Euc d) x) _ _
        let tail : Fin r → TangentSpace 𝓘(ℝ, Euc d) x := i.removeNth (j.removeNth fun t => cv (v t) x)
        have h0 := (Ψ x).map_update_smul (Fin.cons (0 : TangentSpace 𝓘(ℝ, Euc d) x) tail) 0 (0 : ℝ) 0
        simp only [Fin.update_cons_zero, zero_smul] at h0
        have hfc : Ψ x (Fin.cons (VectorField.mlieBracket 𝓘(ℝ, Euc d) (cv (v i.castSucc))
            (cv (v j)) x) tail) = 0 := by rw [hbr]; exact h0
        change ((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ))) • Ψ x (Fin.cons _ tail) = 0
        rw [hfc, smul_zero]
      · rfl
  have hmain : ∀ X : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z, (∀ i, IsSmoothVecAt d M (X i) x) → c_2j d M x D m Ψ X = ∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) • D (fun z => Ψ z (i.removeNth (fun t => cv (X t x) z))) (X i x) := by
    intro X hX
    rw [hall_repl (m + 1) le_rfl X hX]
    have hlt : (fun t : Fin (m + 1) => if (t : ℕ) < m + 1 then cv (X t x) else X t) =
        fun t => cv (X t x) := funext fun t => if_pos t.2
    rw [hlt]
    dsimp only [c_2j]
    rw [hbr_cv, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [hcv_at]
  refine ⟨hmain, ?_⟩
  let fn : (Fin (m + 1) → TangentSpace 𝓘(ℝ, Euc d) x) → F x := fun v => c_2j d M x D m Ψ (fun t => cv (v t))
  have hfn_eq : ∀ v, fn v = ∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) •
      D (fun z => Ψ z (i.removeNth (fun t => cv (v t) z))) (v i) :=
    fun v => by simpa [fn, hcv_at] using hmain (fun t => cv (v t)) (fun t => hcv_sm (v t))
  refine ⟨AlternatingMap.mk (MultilinearMap.mk' fn ?_ ?_) ?_, hfn_eq⟩
  · intro v i₀ w₁ w₂
    have hup : ∀ w, (fun t => cv (update v i₀ w t)) = update (fun t => cv (v t)) i₀ (cv w) :=
      fun w => funext fun t => by
        by_cases ht : t = i₀
        · subst ht; simp
        · simp [ht]
    have hcv_add : cv (w₁ + w₂) = cv w₁ + cv w₂ := funext fun z => by
      let L1 := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e x
      let L2 := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z)
      exact (congrArg L2 (map_add L1 w₁ w₂)).trans (map_add L2 _ _)
    dsimp only [fn]
    rw [hup (w₁ + w₂), hcv_add, hslot_add (fun _ => hcv_sm _) i₀ _ _ (hcv_sm w₁) (hcv_sm w₂), ← hup w₁, ← hup w₂]
  · intro v i₀ c w
    have hup : ∀ u, (fun t => cv (update v i₀ u t)) = update (fun t => cv (v t)) i₀ (cv u) :=
      fun u => funext fun t => by
        by_cases ht : t = i₀
        · subst ht; simp
        · simp [ht]
    have hcv_smul : cv (c • w) = fun z => c • cv w z := funext fun z => by
      let L1 := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e x
      let L2 := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z)
      exact (congrArg L2 (map_smul L1 c w)).trans (map_smul L2 c _)
    have hs := hslot_smul (X := update (fun t => cv (v t)) i₀ (cv w))
      (fun t => by rw [← hup w]; exact hcv_sm _) i₀ (fun _ => c) contMDiffAt_const
    simp only [update_self, update_idem] at hs
    dsimp only [fn]
    rw [hup (c • w), hcv_smul, hs, ← hup w]
  · intro v p q hv hne
    change fn v = 0; rw [hfn_eq]
    wlog hpq : (p : ℕ) < (q : ℕ) generalizing p q
    · exact this q p hv.symm hne.symm (lt_of_le_of_ne (not_lt.mp hpq) (fun h => hne (Fin.ext h).symm))
    cases m with
    | zero => exact False.elim (hne (Fin.ext (by omega)))
    | succ r =>
      let p' : Fin (r + 1) := ⟨(p : ℕ), by omega⟩
      have hp' : p'.castSucc = p := Fin.ext rfl
      have hpq' : (p' : ℕ) < (q : ℕ) := hpq
      have hzero : ∀ i : Fin (r + 2), i ≠ p → i ≠ q → (fun z => Ψ z (i.removeNth (fun t => cv (v t) z))) = 0 := by
        intro i hip hiq; ext z
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hip.symm
        obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hiq.symm
        have hab : a ≠ b := fun h => hne (ha.symm.trans (h ▸ hb))
        exact (Ψ z).map_eq_zero_of_eq _ (by simp [Fin.removeNth, ha, hb, hv]) hab
      have hD0 : D 0 = 0 := by
        have hg0 : Good 0 := by
          have hcz : (0 : ∀ z, F z) = fun z => Ψ z (fun _ => 0) := funext fun z => by
            let zf : Fin (r + 1) → TangentSpace 𝓘(ℝ, Euc d) z := fun _ => 0
            have h0 := (Ψ z).map_update_smul zf 0 (0 : ℝ) (zf 0)
            have hup : update zf 0 ((0 : ℝ) • zf 0) = zf := by
              rw [zero_smul]; exact update_eq_self 0 zf
            rw [hup, zero_smul] at h0; exact h0.symm
          rw [hcz]; refine hΨ _ fun _ => ?_
          rw [i_1h d M _ x x (mem_chart_source (Euc d) x)]
          exact (contMDiffAt_const (c := (0 : Euc d))).congr_of_eventuallyEq (Eventually.of_forall fun z =>
              map_zero (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x) z))
        exact add_left_cancel ((hD_add hg0 hg0).symm.trans (by simp))
      have hrest : ∑ i : Fin (r + 2), ((-1 : ℝ) ^ (i : ℕ)) • D (fun z => Ψ z (i.removeNth (fun t => cv (v t) z))) (v i) = ((-1 : ℝ) ^ (p : ℕ)) • D (fun z => Ψ z (p.removeNth (fun t => cv (v t) z))) (v p) +
          ((-1 : ℝ) ^ (q : ℕ)) • D (fun z => Ψ z (q.removeNth (fun t => cv (v t) z))) (v q) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ q⟩),
          ← add_assoc]
        convert add_zero _
        refine Finset.sum_eq_zero fun i hi => ?_
        have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
        have hip : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [hzero i hip hiq, hD0]; simp
      rw [hrest, ← hv]
      have hrel : (fun z => Ψ z (p.removeNth (fun t => cv (v t) z))) = fun z => ((-1 : ℝ) ^ (((q : ℕ) - 1) + (p : ℕ))) • Ψ z (q.removeNth (fun t => cv (v t) z)) := by
        ext z
        let w : Fin (r + 2) → TangentSpace 𝓘(ℝ, Euc d) z := fun t => cv (v t) z
        have hw : w p'.castSucc = w q := by simp [w, hp', hv]
        have hr := i_2g w p' q hpq'
        have hl := i_2h w p' q hpq'
        have c1 := a_2f (Ψ z) (w q) (p'.removeNth (q.removeNth w)) ((q : ℕ) - 1) (by omega)
        have c2 := a_2f (Ψ z) (w p'.castSucc) (p'.removeNth (q.removeNth w)) (p' : ℕ) p'.2
        rw [hr, hp'] at c1
        rw [hl, hw] at c2
        have hq2 : ((-1 : ℝ) ^ ((q : ℕ) - 1)) * ((-1 : ℝ) ^ ((q : ℕ) - 1)) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc Ψ z (p.removeNth w)
            = (((-1 : ℝ) ^ ((q : ℕ) - 1)) * ((-1 : ℝ) ^ ((q : ℕ) - 1))) • Ψ z (p.removeNth w) := by
              rw [hq2, one_smul]
          _ = ((-1 : ℝ) ^ ((q : ℕ) - 1)) • Ψ z (Fin.cons (w q) (p'.removeNth (q.removeNth w))) := by
              rw [mul_smul, ← c1]
          _ = ((-1 : ℝ) ^ (((q : ℕ) - 1) + (p : ℕ))) • Ψ z (q.removeNth w) := by
              rw [c2, smul_smul, pow_add]
      have hgdq : Good (fun z => Ψ z (q.removeNth (fun t => cv (v t) z))) :=
        hΨ (q.removeNth fun t => cv (v t)) fun _ => hcv_sm _
      have hld := hD_leib (fun _ => (-1 : ℝ) ^ (((q : ℕ) - 1) + (p : ℕ))) contMDiffAt_const hgdq (v p)
      rw [hrel]
      have hmv0 : mvfderiv 𝓘(ℝ, Euc d) (fun _ : M => (-1 : ℝ) ^ (((q : ℕ) - 1) + (p : ℕ))) x (v p) = 0 := by
        simp [mvfderiv]
      rw [hmv0, zero_smul, zero_add] at hld
      rw [hld, smul_smul, ← add_smul]
      have hsum0 : (-1 : ℝ) ^ (p : ℕ) * (-1 : ℝ) ^ ((q : ℕ) - 1 + (p : ℕ)) + (-1 : ℝ) ^ (q : ℕ) = 0 := by
        have hp2 : (-1 : ℝ) ^ (p : ℕ) * (-1 : ℝ) ^ (p : ℕ) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hqpos : (-1 : ℝ) ^ (q : ℕ) = -((-1 : ℝ) ^ ((q : ℕ) - 1)) := by
          conv_lhs => rw [show (q : ℕ) = ((q : ℕ) - 1) + 1 by omega, pow_succ]
          norm_num
        rw [pow_add, hqpos]
        linear_combination (-1 : ℝ) ^ ((q : ℕ) - 1) * hp2
      rw [hsum0, zero_smul]
lemma e_2l (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] {m : ℕ} {α : ScalarForm d M m} (hα : IsSmoothForm d M m α) : ∃ dα : ScalarForm d M (m + 1), IsExtDeriv d M m α dα := by
  let D : ∀ x : M, (M → ℝ) → TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] ℝ := fun x φ => (mvfderiv 𝓘(ℝ, Euc d) φ x).toLinearMap
  have hct : ∀ x : M, (∀ X : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z, (∀ i, IsSmoothVecAt d M (X i) x) → c_2j d M x (D x) m α X = ∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) • D x (fun z => α z (i.removeNth (fun t =>
              c_1i d M x (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x) x (X t x)) z)))
              (X i x)) ∧
      (∃ η : TangentSpace 𝓘(ℝ, Euc d) x [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ, ∀ v : Fin (m + 1) → TangentSpace 𝓘(ℝ, Euc d) x,
          η v = ∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) •
            D x (fun z => α z (i.removeNth (fun t =>
              c_1i d M x (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x) x (v t)) z)))
              (v i)) := by
    intro x
    refine c_2k d M (F := fun _ => ℝ) (fun φ => ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ x) x (D x) ?_ ?_ ?_ m α (hα x)
    · intro φ₁ φ₂ _ heq
      ext v; have hfe : Filter.EventuallyEq (𝓝 x) φ₁ φ₂ := heq
      exact DFunLike.congr_fun hfe.mfderiv_eq v
    · intro φ₁ φ₂ h1 h2
      ext v
      exact DFunLike.congr_fun (mfderiv_add (h1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp))) v
    · intro φ σ hφ hσ v
      have hmul := (hφ.mdifferentiableAt (by simp)).hasMFDerivAt.mul (hσ.mdifferentiableAt (by simp)).hasMFDerivAt
      have hv := DFunLike.congr_fun hmul.mfderiv v
      change mvfderiv 𝓘(ℝ, Euc d) (fun z => φ z * σ z) x v =
        mvfderiv 𝓘(ℝ, Euc d) φ x v * σ x + φ x * mvfderiv 𝓘(ℝ, Euc d) σ x v
      change mvfderiv 𝓘(ℝ, Euc d) (fun z => φ z * σ z) x v =
        φ x * mvfderiv 𝓘(ℝ, Euc d) σ x v + σ x * mvfderiv 𝓘(ℝ, Euc d) φ x v at hv
      linarith
  choose dα hdα using fun x => (hct x).2
  have hcartan : ∀ (x : M) (X : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z), (∀ i, IsSmoothVecAt d M (X i) x) → dα x (fun i => X i x) = (∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) *
          mvfderiv 𝓘(ℝ, Euc d) (fun z => α z (i.removeNth (fun t => X t z))) x (X i x)) +
        cartanBracketSum d M x m (α x) X := by
    intro x X hX
    have heq := (hdα x (fun i => X i x)).trans ((hct x).1 X hX).symm
    simpa [c_2j, D, smul_eq_mul] using heq
  refine ⟨dα, i_26 d M fun x idx => ?_, hcartan⟩
  let X : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z := fun i => c_1i d M x (e_1b d (idx i))
  have hsum : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => ∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) * mvfderiv 𝓘(ℝ, Euc d) (fun w => α w (i.removeNth (fun t => X t w))) z (X i z)) x := by
    refine ContMDiffAt.sum fun i _ => contMDiffAt_const.mul ?_
    let φ : M → ℝ := fun w => α w (i.removeNth (fun t => X t w))
    let e := chartAt (Euc d) x
    have hφ : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ (e.symm (e x)) := by
      rw [e.left_inv (mem_chart_source (Euc d) x)]
      exact hα x _ fun _ => c_1l d M x x (mem_chart_source (Euc d) x) _
    have hcomp : ContDiffAt ℝ ∞ (φ ∘ e.symm) (e x) := (hφ.comp (e x)
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := x)).contMDiffAt
          (e.open_target.mem_nhds (e.map_source (mem_chart_source (Euc d) x))))).contDiffAt
    have hfd : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (φ ∘ e.symm) y (e_1b d (idx i))) (e x) :=
      (hcomp.fderiv_right (by simp)).clm_apply contDiffAt_const
    have hmd : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => fderiv ℝ (φ ∘ e.symm) (e z) (e_1b d (idx i))) x :=
      hfd.contMDiffAt.comp x ((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := x)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source (Euc d) x)))
    refine hmd.congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds (mem_chart_source (Euc d) x)] with z hz
    have h1 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) φ (e.symm (e z)) := by
      rw [e.left_inv hz]
      exact (hα z _ fun _ => c_1l d M x z hz _).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := x)).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hz))).mdifferentiableAt (by simp)
    have hmc := DFunLike.congr_fun (mfderiv_comp (e z) h1 h2) (e_1b d (idx i))
    rw [e.left_inv hz] at hmc
    dsimp only [mvfderiv, X, c_1i]
    rw [← mfderiv_eq_fderiv]; exact hmc.symm
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (Euc d) x).open_source.mem_nhds (mem_chart_source (Euc d) x)] with z hz
  change dα z (fun i => X i z) = _
  rw [hcartan z X (fun _ => c_1l d M x z hz _)]
  have hbr0 : cartanBracketSum d M z m (α z) X = 0 := by
    cases m with
    | zero => rfl
    | succ r =>
      dsimp only [cartanBracketSum]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs
      · have hbr := m_1m d M x z hz (e_1b d (idx i.castSucc)) (e_1b d (idx j))
        let tail : Fin r → TangentSpace 𝓘(ℝ, Euc d) z := i.removeNth (j.removeNth fun t => X t z)
        have h0 := (α z).map_update_smul (Fin.cons (0 : TangentSpace 𝓘(ℝ, Euc d) z) tail) 0 (0 : ℝ) 0
        simp only [Fin.update_cons_zero, zero_smul] at h0
        change ((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ))) • α z (Fin.cons _ tail) = 0
        rw [hbr, h0, smul_zero]
      · rfl
  rw [hbr0, add_zero]
lemma e_2m (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] {m : ℕ} {α : ScalarForm d M m} (hα : IsSmoothForm d M m α) {dα : ScalarForm d M (m + 1)} (hdα : IsExtDeriv d M m α dα)
    {ddα : ScalarForm d M (m + 2)} (hddα : IsExtDeriv d M (m + 1) dα ddα) :
    ddα = 0 := by
  funext x
  refine AlternatingMap.ext fun v => ?_
  let e := chartAt (Euc d) x
  let w : Fin (m + 2) → Euc d := fun i => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e x (v i)
  let X : Fin (m + 2) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z := fun i => c_1i d M x (w i)
  have hXat : (fun i => X i x) = v := funext fun i => c_1k d M x (v i)
  have hbr0 : ∀ {n : ℕ} (z : M), z ∈ e.source → ∀ (βz : TangentSpace 𝓘(ℝ, Euc d) z [⋀^Fin n]→ₗ[ℝ] ℝ) (u : Fin (n + 1) → Euc d), cartanBracketSum d M z n βz (fun t => c_1i d M x (u t)) = 0 := by
    intro n z hz βz u
    cases n with
    | zero => rfl
    | succ r =>
      dsimp only [cartanBracketSum]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs
      · have hbr := m_1m d M x z hz (u i.castSucc) (u j)
        let tail : Fin r → TangentSpace 𝓘(ℝ, Euc d) z := i.removeNth (j.removeNth fun t => c_1i d M x (u t) z)
        have h0 := βz.map_update_smul (Fin.cons (0 : TangentSpace 𝓘(ℝ, Euc d) z) tail) 0 (0 : ℝ) 0
        simp only [Fin.update_cons_zero, zero_smul] at h0
        change ((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ))) • βz (Fin.cons _ tail) = 0
        rw [hbr, h0, smul_zero]
      · rfl
  have hch_deriv : ∀ (φ : M → ℝ) (z : M), z ∈ e.source → MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) φ z → ∀ u : Euc d, mvfderiv 𝓘(ℝ, Euc d) φ z (c_1i d M x u z) = fderiv ℝ (φ ∘ e.symm) (e z) u := by
    intro φ z hz hφ u
    have h1 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) φ (e.symm (e z)) := by rwa [e.left_inv hz]
    have h2 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := x)).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hz))).mdifferentiableAt (by simp)
    have hmc := DFunLike.congr_fun (mfderiv_comp (e z) h1 h2) u
    rw [e.left_inv hz] at hmc
    dsimp only [mvfderiv, c_1i]
    rw [← mfderiv_eq_fderiv]; exact hmc.symm
  change ddα x v = 0
  rw [← hXat, hddα.2 x X (fun _ => c_1l d M x x (mem_chart_source (Euc d) x) _),
    hbr0 x (mem_chart_source (Euc d) x), add_zero]
  let F : (Fin m → Euc d) → Euc d → ℝ := fun u y => α (e.symm y) (fun l => c_1i d M x (u l) (e.symm y))
  have hF_cd : ∀ u : Fin m → Euc d, ContDiffAt ℝ ∞ (F u) (e x) := fun u => by
    have h1 : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => α z (fun l => c_1i d M x (u l) z)) (e.symm (e x)) := by
      rw [e.left_inv (mem_chart_source (Euc d) x)]
      exact hα x _ fun _ => c_1l d M x x (mem_chart_source (Euc d) x) _
    exact (h1.comp (e x) ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := x)).contMDiffAt
        (e.open_target.mem_nhds (e.map_source (mem_chart_source (Euc d) x))))).contDiffAt
  have hterm : ∀ i : Fin (m + 2), mvfderiv 𝓘(ℝ, Euc d) (fun z => dα z (i.removeNth (fun t => X t z))) x (X i x) = ∑ j : Fin (m + 1), ((-1 : ℝ) ^ (j : ℕ)) * fderiv ℝ (fderiv ℝ (F (j.removeNth (i.removeNth w)))) (e x) (w i)
          (i.removeNth w j) := by
    intro i
    let ψ : M → ℝ := fun z => dα z (i.removeNth (fun t => X t z))
    have hψ_diff : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ψ x :=
      (hdα.1 x _ fun _ => c_1l d M x x (mem_chart_source (Euc d) x) _).mdifferentiableAt (by simp)
    rw [hch_deriv ψ x (mem_chart_source (Euc d) x) hψ_diff (w i)]
    have heq : ψ ∘ e.symm =ᶠ[𝓝 (e x)] fun y => ∑ j : Fin (m + 1), ((-1 : ℝ) ^ (j : ℕ)) * fderiv ℝ (F (j.removeNth (i.removeNth w))) y (i.removeNth w j) := by
      filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source (Euc d) x))] with y hy
      have hz : e.symm y ∈ e.source := e.map_target hy
      dsimp only [comp_apply, ψ]
      have hrm : i.removeNth (fun t => X t (e.symm y)) = fun t => c_1i d M x (i.removeNth w t) (e.symm y) := rfl
      rw [hrm, hdα.2 (e.symm y) (fun t => c_1i d M x (i.removeNth w t)) (fun _ => c_1l d M x (e.symm y) hz _),
        hbr0 (e.symm y) hz, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hch := hch_deriv (fun z => α z (j.removeNth (fun t => c_1i d M x (i.removeNth w t) z))) (e.symm y) hz
        ((hα (e.symm y) _ fun _ => c_1l d M x (e.symm y) hz _).mdifferentiableAt (by simp))
        (i.removeNth w j)
      rw [e.right_inv hy] at hch
      exact hch
    have hhd : ∀ j : Fin (m + 1), HasFDerivAt (fun y => ((-1 : ℝ) ^ (j : ℕ)) * fderiv ℝ (F (j.removeNth (i.removeNth w))) y (i.removeNth w j)) (((-1 : ℝ) ^ (j : ℕ)) • (ContinuousLinearMap.apply ℝ ℝ (i.removeNth w j)).comp
              (fderiv ℝ (fderiv ℝ (F (j.removeNth (i.removeNth w)))) (e x))) (e x) := by
      intro j
      have h2le : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
      have h12 : ((1 : ℕ∞ω) + 1) ≤ (∞ : ℕ∞ω) := h2le
      have hf2 : HasFDerivAt (fderiv ℝ (F (j.removeNth (i.removeNth w))))
          (fderiv ℝ (fderiv ℝ (F (j.removeNth (i.removeNth w)))) (e x)) (e x) :=
        (((hF_cd _).fderiv_right (m := 1) h12).differentiableAt one_ne_zero).hasFDerivAt
      exact ((ContinuousLinearMap.apply ℝ ℝ (i.removeNth w j)).hasFDerivAt.comp (e x) hf2).const_mul _
    have hsf := DFunLike.congr_fun (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hhd j).fderiv (w i)
    rw [heq.fderiv_eq, hsf, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => rfl
  have hdouble : (∑ i : Fin (m + 2), ((-1 : ℝ) ^ (i : ℕ)) * mvfderiv 𝓘(ℝ, Euc d) (fun z => dα z (i.removeNth (fun t => X t z))) x (X i x)) = ∑ i : Fin (m + 2), ∑ j : Fin (m + 1), ((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ))) *
        fderiv ℝ (fderiv ℝ (F (j.removeNth (i.removeNth w)))) (e x) (w i) (i.removeNth w j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hterm i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
  rw [hdouble]
  let term : Fin (m + 2) → Fin (m + 1) → ℝ := fun i j => ((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ))) *
      fderiv ℝ (fderiv ℝ (F (j.removeNth (i.removeNth w)))) (e x) (w i) (i.removeNth w j)
  change ∑ i : Fin (m + 2), ∑ j : Fin (m + 1), term i j = 0
  have hsplit : (∑ i : Fin (m + 2), ∑ j : Fin (m + 1), term i j) = (∑ i : Fin (m + 2), ∑ j : Fin (m + 1), if (j : ℕ) < (i : ℕ) then term i j else 0) + (∑ i : Fin (m + 2), ∑ j : Fin (m + 1), if (i : ℕ) ≤ (j : ℕ) then term i j else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (j : ℕ) < (i : ℕ)
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]
  rw [hsplit]
  have hsecond : (∑ i : Fin (m + 2), ∑ j : Fin (m + 1), if (i : ℕ) ≤ (j : ℕ) then term i j else 0) = -(∑ q : Fin (m + 2), ∑ p : Fin (m + 1), if (p : ℕ) < (q : ℕ) then term q p else 0) := by
    calc (∑ i : Fin (m + 2), ∑ j : Fin (m + 1), if (i : ℕ) ≤ (j : ℕ) then term i j else 0)
        = ∑ p : Fin (m + 1), ∑ j : Fin (m + 1), if (p : ℕ) ≤ (j : ℕ) then term p.castSucc j else 0 := by
          rw [Fin.sum_univ_castSucc]
          have hlast : (∑ j : Fin (m + 1),
              if (Fin.last (m + 1) : ℕ) ≤ (j : ℕ) then term (Fin.last (m + 1)) j else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => if_neg (by simp only [Fin.val_last, not_le]; exact j.2)
          rw [hlast, add_zero]; rfl
      _ = ∑ p : Fin (m + 1), ∑ q : Fin (m + 2), if (p : ℕ) < (q : ℕ) then -term q p else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          symm
          rw [Fin.sum_univ_succ, if_neg (by simp only [Fin.val_zero]; exact Nat.not_lt_zero _), zero_add]
          symm
          refine Finset.sum_congr rfl fun j _ => ?_
          have hiff : ((p : ℕ) ≤ (j : ℕ)) ↔ ((p : ℕ) < (j.succ : ℕ)) := by
            simp [Fin.val_succ]
          by_cases h : (p : ℕ) ≤ (j : ℕ)
          · have h' : (p : ℕ) < (j.succ : ℕ) := hiff.mp h
            rw [if_pos h, if_pos h']
            have hrm : j.removeNth (p.castSucc.removeNth w) = p.removeNth (j.succ.removeNth w) := by
              simpa [Fin.val_succ] using r_2i w p j.succ h'
            have hwi : p.castSucc.removeNth w j = w j.succ := by
              have hlt : ¬ (j.castSucc < p.castSucc) := not_lt.mpr h
              simp [Fin.removeNth, Fin.succAbove, hlt]
            have hwj : j.succ.removeNth w p = w p.castSucc := by
              have hlt : p.castSucc < j.succ := h'
              simp [Fin.removeNth, Fin.succAbove, hlt]
            have hsymm : fderiv ℝ (fderiv ℝ (F (p.removeNth (j.succ.removeNth w)))) (e x) (w p.castSucc) (w j.succ) =
                fderiv ℝ (fderiv ℝ (F (p.removeNth (j.succ.removeNth w)))) (e x)
                (w j.succ) (w p.castSucc) :=
              ((hF_cd _).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq (w p.castSucc) (w j.succ)
            dsimp only [term]
            rw [hrm, hwi, hwj, hsymm, Fin.val_castSucc, Fin.val_succ,
              show (j : ℕ) + 1 + (p : ℕ) = ((p : ℕ) + (j : ℕ)) + 1 by omega, pow_succ]
            ring
          · rw [if_neg h, if_neg (mt hiff.mpr h)]
      _ = -(∑ q : Fin (m + 2), ∑ p : Fin (m + 1), if (p : ℕ) < (q : ℕ) then term q p else 0) := by
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun p _ => by
            by_cases h : (p : ℕ) < (q : ℕ)
            · rw [if_pos h, if_pos h]
            · rw [if_neg h, if_neg h, neg_zero]
  rw [hsecond, add_neg_cancel]
lemma e_2n (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    {vol : ScalarForm d M d} (hvol : IsVolumeForm d M vol)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) {α : ScalarForm d M k} (hα : IsSmoothForm d M k α) :
    ∃ δα : ScalarForm d M (k - 1), IsSmoothForm d M (k - 1) δα ∧ IsCodifferential d M vol k α δα := by
  obtain ⟨sα, hsα⟩ := e_2c d M hvol hkd hα
  obtain ⟨dsα, hdsα⟩ := e_2l d M hsα.1
  obtain ⟨sdsα, hsdsα⟩ := e_2c d M hvol (by omega : d - k + 1 ≤ d) hdsα.1
  have hk : d - (d - k + 1) = k - 1 := by omega
  let castIso : Fin (k - 1) ≃ Fin (d - (d - k + 1)) := (Fin.castOrderIso hk.symm).toEquiv
  let δα : ScalarForm d M (k - 1) := fun x => ((-1 : ℝ) ^ (d * (k + 1) + 1)) • (sdsα x).domDomCongr castIso.symm
  have hsm : IsSmoothForm d M (k - 1) δα := fun x X hX =>
    contMDiffAt_const.mul (hsdsα.1 x (fun j => X (castIso.symm j)) (fun _ => hX _))
  refine ⟨δα, hsm, sα, dsα, sdsα, hk, hsα, hdsα, hsdsα, fun x v => ?_⟩
  change ((-1 : ℝ) ^ (d * (k + 1) + 1)) * sdsα x (v ∘ castIso.symm) =
    ((-1 : ℝ) ^ (d * (k + 1) + 1)) * sdsα x (v ∘ Fin.cast hk)
  rfl
lemma i_2o (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    {vol : ScalarForm d M d} (hvol : IsVolumeForm d M vol) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k + 1 ≤ d)
    {η : ScalarForm d M (k + 1)} {α : ScalarForm d M k}
    (hη : IsCodifferential d M vol (k + 1) η α) :
    IsCoclosed d M vol k α := by
  have _ := hk1
  rcases hη with ⟨sη, dsη, sdsη, hk', hsη, hdsη, hsdsη, hαeq⟩
  have hα_sm : IsSmoothForm d M k α := fun x X hX => (contMDiffAt_const.mul
      (hsdsη.1 x (fun j => X (Fin.cast hk' j)) (fun _ => hX _))).congr_of_eventuallyEq
      (Eventually.of_forall fun z => hαeq z (fun i => X i z))
  obtain ⟨sα, hsα⟩ := e_2c d M hvol (by omega : k ≤ d) hα_sm
  let m := d - (k + 1) + 1
  have hm1 : m + (d - m) = d := by omega
  have hm2 : (d - m) + (d - (d - m)) = d := by omega
  have hmm : d - (d - m) = m := by omega
  have hmk : m = d - k := by omega
  obtain ⟨ε, _, hε⟩ := e_u hm1 hm2 hmm
  let c : ℝ := ((-1 : ℝ) ^ (d * (k + 2) + 1)) * ε
  have hsα_eq : ∀ (x : M) (v : Fin (d - k) → TangentSpace 𝓘(ℝ, Euc d) x), sα x v = c * dsη x (v ∘ Fin.cast hmk) := by
    intro x v
    let b := s_1e d M x
    have hs1 : sdsη x = s_k hm1 b (vol x b) (dsη x) := e_s hm1 b (vol x) (hvol.2 x b) (dsη x) (sdsη x) fun β u => by
        rcases hsdsη.2 with ⟨h', hh'⟩
        have : h' = hm1 := Subsingleton.elim _ _; subst this
        exact hh' x b β u
    have hhk : k + (d - k) = d := by omega
    have hs2 : sα x = s_k hhk b (vol x b) (α x) := e_s hhk b (vol x) (hvol.2 x b) (α x) (sα x) fun β u => by
        rcases hsα.2 with ⟨h', hh'⟩
        have : h' = hhk := Subsingleton.elim _ _; subst this
        exact hh' x b β u
    have hss := hε b (vol x) (hvol.2 x b) (dsη x) (v ∘ Fin.cast (by omega))
    rw [← hs1] at hss
    have hα_lin : ∀ (n1 n2 : ℕ) (hn : n1 = n2) (hn1 : n1 + (d - n1) = d) (hn2 : n2 + (d - n2) = d) (hn' : d - n2 = d - n1) (γ₁ : TangentSpace 𝓘(ℝ, Euc d) x [⋀^Fin n1]→ₗ[ℝ] ℝ) (γ₂ : TangentSpace 𝓘(ℝ, Euc d) x [⋀^Fin n2]→ₗ[ℝ] ℝ) (s : ℝ),
        (∀ u : Fin n2 → TangentSpace 𝓘(ℝ, Euc d) x, γ₂ u = s * γ₁ (u ∘ Fin.cast hn)) →
        ∀ w : Fin (d - n2) → TangentSpace 𝓘(ℝ, Euc d) x, s_k hn2 b (vol x b) γ₂ w =
            s * s_k hn1 b (vol x b) γ₁ (w ∘ Fin.cast hn'.symm) := by
      intro n1 n2 hn hn1 hn2 _ γ₁ γ₂ s hγ w
      subst hn
      have : hn1 = hn2 := Subsingleton.elim _ _; subst this
      rw [show γ₂ = s • γ₁ from AlternatingMap.ext hγ, map_smul]; rfl
    rw [hs2, hα_lin (d - m) k hk' hm2 hhk (by omega) (sdsη x) (α x) ((-1 : ℝ) ^ (d * (k + 1 + 1) + 1)) (hαeq x) v, hss]
    dsimp only [c, AlternatingMap.smul_apply, smul_eq_mul]
    rw [mul_assoc]; rfl
  obtain ⟨ddsη, hddsη⟩ := e_2l d M hdsη.1
  have hdds0 : ddsη = 0 := e_2m d M hsη.1 hdsη hddsη
  have hdsα0 : IsExtDeriv d M (d - k) sα 0 := by
    refine ⟨fun _ _ _ => contMDiffAt_const, fun x X hX => ?_⟩
    have hcart := hddsη.2 x (fun i => X (Fin.cast (by omega) i)) (fun _ => hX _)
    rw [hdds0] at hcart
    simp only [Pi.zero_apply, AlternatingMap.zero_apply] at hcart ⊢
    have hscale : ∀ (n1 n2 : ℕ) (hn : n1 = n2) (γ₁ : ScalarForm d M n1) (γ₂ : ScalarForm d M n2),
        IsSmoothForm d M n1 γ₁ →
        (∀ z u, γ₂ z u = c * γ₁ z (u ∘ Fin.cast hn)) →
        ∀ Y : Fin (n2 + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z, (∀ i, IsSmoothVecAt d M (Y i) x) →
          (∑ i : Fin (n2 + 1), ((-1 : ℝ) ^ (i : ℕ)) *
            mvfderiv 𝓘(ℝ, Euc d) (fun z => γ₂ z (i.removeNth (fun t => Y t z))) x (Y i x)) +
          cartanBracketSum d M x n2 (γ₂ x) Y =
          c * ((∑ i : Fin (n1 + 1), ((-1 : ℝ) ^ (i : ℕ)) * mvfderiv 𝓘(ℝ, Euc d)
              (fun z => γ₁ z (i.removeNth (fun t => Y (Fin.cast (by rw [hn]) t) z))) x
              (Y (Fin.cast (by rw [hn]) i) x)) +
            cartanBracketSum d M x n1 (γ₁ x) (fun t => Y (Fin.cast (by rw [hn]) t))) := by
      intro n1 n2 hn γ₁ γ₂ hγ1 hγ Y hY
      subst hn
      have hγ' : ∀ z, γ₂ z = c • γ₁ z := fun z => AlternatingMap.ext (hγ z)
      have h1 : (∑ i : Fin (n1 + 1), ((-1 : ℝ) ^ (i : ℕ)) * mvfderiv 𝓘(ℝ, Euc d) (fun z => c * γ₁ z (i.removeNth (fun t => Y t z))) x (Y i x)) = c * ∑ i : Fin (n1 + 1), ((-1 : ℝ) ^ (i : ℕ)) *
            mvfderiv 𝓘(ℝ, Euc d) (fun z => γ₁ z (i.removeNth (fun t => Y t z))) x (Y i x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hd := ((hγ1 x (i.removeNth Y) fun _ => hY _).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul c
        have hv0 : mvfderiv 𝓘(ℝ, Euc d) (fun z => c * γ₁ z (i.removeNth (fun t => Y t z))) x (Y i x) = c * mvfderiv 𝓘(ℝ, Euc d) (fun z => γ₁ z (i.removeNth (fun t => Y t z))) x (Y i x) := by
          exact DFunLike.congr_fun hd.mfderiv (Y i x)
        rw [hv0]; ring
      have h2 : cartanBracketSum d M x n1 (c • γ₁ x) Y = c * cartanBracketSum d M x n1 (γ₁ x) Y := by
        cases n1 with
        | zero => simp [cartanBracketSum]
        | succ r =>
          simp only [cartanBracketSum, AlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          split_ifs <;> ring
      change (∑ i : Fin (n1 + 1), (-1 : ℝ) ^ (i : ℕ) *
          mvfderiv 𝓘(ℝ, Euc d) (fun z => γ₂ z (i.removeNth fun t => Y t z)) x (Y i x)) +
        cartanBracketSum d M x n1 (γ₂ x) Y =
        c * ((∑ i : Fin (n1 + 1), (-1 : ℝ) ^ (i : ℕ) *
          mvfderiv 𝓘(ℝ, Euc d) (fun z => γ₁ z (i.removeNth fun t => Y t z)) x (Y i x)) +
        cartanBracketSum d M x n1 (γ₁ x) Y)
      simp only [hγ', AlternatingMap.smul_apply, smul_eq_mul]
      rw [h1, h2, mul_add]
    rw [hscale m (d - k) hmk dsη sα hdsη.1 hsα_eq X hX, ← hcart, mul_zero]
  have hs0 : IsHodgeStar d M vol (d - k + 1) 0 0 :=
    ⟨fun _ _ _ => contMDiffAt_const, by omega, fun _ _ _ _ => by simp [wedgeEval, formInner]⟩
  exact ⟨0, ⟨sα, 0, 0, by omega, hsα, hdsα0, hs0, fun _ _ => by simp⟩, rfl⟩
end ManifoldCalculus
section Connections
lemma m_2p (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] {φ ψ : M → ℝ} {x : M} (hφ : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) φ x) (hψ : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ψ x) (v : TangentSpace 𝓘(ℝ, Euc d) x) :
    mvfderiv 𝓘(ℝ, Euc d) (fun z => φ z * ψ z) x v =
      φ x * mvfderiv 𝓘(ℝ, Euc d) ψ x v + mvfderiv 𝓘(ℝ, Euc d) φ x v * ψ x := by
  have hv := DFunLike.congr_fun (hφ.hasMFDerivAt.mul hψ.hasMFDerivAt).mfderiv v
  have hv' : mvfderiv 𝓘(ℝ, Euc d) (fun z => φ z * ψ z) x v =
      φ x * mvfderiv 𝓘(ℝ, Euc d) ψ x v + ψ x * mvfderiv 𝓘(ℝ, Euc d) φ x v := hv
  rw [hv']; ring
lemma c_2q (d : ℕ) (N : Type*) [TopologicalSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] (z : N) : IsSmoothVecAt d N (0 : ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y) z := by
  rw [i_1h d N _ z z (mem_chart_source (Euc d) z)]
  exact (contMDiffAt_const (c := (0 : Euc d))).congr_of_eventuallyEq
    (Eventually.of_forall fun w => map_zero (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) z) w))
lemma c_2r (d : ℕ) (N : Type*) [TopologicalSpace N] [ChartedSpace (Euc d) N] (y₀ w : N) (b : Fin d) (u₁ u₂ : TangentSpace 𝓘(ℝ, Euc d) w) : c_21 d N y₀ w b (u₁ + u₂) = c_21 d N y₀ w b u₁ + c_21 d N y₀ w b u₂ := by
  let L := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) y₀) w
  exact (congrArg (inner ℝ (e_1b d b)) (map_add L u₁ u₂)).trans (inner_add_right _ _ _)
lemma c_2s (d : ℕ) (N : Type*) [TopologicalSpace N] [ChartedSpace (Euc d) N] (y₀ w : N) (b : Fin d) (r : ℝ) (u : TangentSpace 𝓘(ℝ, Euc d) w) : c_21 d N y₀ w b (r • u) = r * c_21 d N y₀ w b u := by
  let L := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) y₀) w
  exact (congrArg (inner ℝ (e_1b d b)) (map_smul L r u)).trans (real_inner_smul_right _ _ _)
lemma m_2t (d : ℕ) (N : Type*) [TopologicalSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] {X Y : ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y} {z : N} (hX : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent
      (fun y => (TotalSpace.mk' (Euc d) y (X y) : TangentBundle 𝓘(ℝ, Euc d) N)) z)
    (hY : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent
      (fun y => (TotalSpace.mk' (Euc d) y (Y y) : TangentBundle 𝓘(ℝ, Euc d) N)) z) :
    MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent
      (fun y => (TotalSpace.mk' (Euc d) y ((X + Y) y) : TangentBundle 𝓘(ℝ, Euc d) N)) z := by
  have : IsManifold 𝓘(ℝ, Euc d) 1 N := IsManifold.of_le (n := ∞) (by simp)
  rw [mdifferentiableAt_totalSpace] at hX hY ⊢
  refine ⟨mdifferentiableAt_id, (hX.2.add hY.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [(chartAt (Euc d) z).open_source.mem_nhds (mem_chart_source (Euc d) z)] with w hw
  have ht : ∀ v : TangentSpace 𝓘(ℝ, Euc d) w, (trivializationAt (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) z (TotalSpace.mk' (Euc d) w v)).2 = mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) z) w v := fun v => by
    rw [mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, Euc d)) hw]; rfl
  have h1 := ht (X w); have h2 := ht (Y w); have h3 := ht (X w + Y w)
  let L := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) z) w
  exact (h3.trans (map_add L (X w) (Y w))).trans (congrArg₂ (· + ·) h1.symm h2.symm)
noncomputable def r_2u (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] (y₀ z : N) (φ : Fin d → ℝ) : TangentSpace 𝓘(ℝ, Euc d) z :=
  ∑ i : Fin d, (∑ c : Fin d, c_21 d N y₀ z c (l_1x d N y₀ i z) * φ c) •
    l_1x d N y₀ i z
lemma i_2v (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (y₀ : N) {z : N} (hz : z ∈ (chartAt (Euc d) y₀).source) (φ : Fin d → ℝ) (w : TangentSpace 𝓘(ℝ, Euc d) z) :
    inner ℝ (r_2u d N y₀ z φ) w = ∑ c : Fin d, φ c * c_21 d N y₀ z c w := by
  have hexp : ∀ c : Fin d, c_21 d N y₀ z c w = ∑ i : Fin d, inner ℝ (l_1x d N y₀ i z) w * c_21 d N y₀ z c (l_1x d N y₀ i z) := fun c => by
    have hw : w = ∑ i : Fin d, inner ℝ (l_1x d N y₀ i z) w • l_1x d N y₀ i z := by
      simpa only [l_20] using ((l_1z d N y₀ hz).sum_repr' w).symm
    let L : TangentSpace 𝓘(ℝ, Euc d) z →L[ℝ] Euc d := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) y₀) z
    have hLw : L w = ∑ i : Fin d, inner ℝ (l_1x d N y₀ i z) w • L (l_1x d N y₀ i z) :=
      (congrArg L hw).trans ((map_sum L _ _).trans (Finset.sum_congr rfl fun i _ => map_smul L _ _))
    change inner ℝ (e_1b d c) (L w) = _
    rw [hLw, inner_sum]
    exact Finset.sum_congr rfl fun i _ => real_inner_smul_right _ _ _
  simp only [r_2u, sum_inner, real_inner_smul_left, Finset.sum_mul, hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring
lemma i_2w (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (y₀ : N) {z : N} (hz : z ∈ (chartAt (Euc d) y₀).source) (φ : Fin d → ℝ) (c : Fin d) :
    inner ℝ (r_2u d N y₀ z φ) (c_1i d N y₀ (e_1b d c) z) = φ c := by
  rw [i_2v d N y₀ hz]
  have hcc : ∀ b : Fin d, c_21 d N y₀ z b (c_1i d N y₀ (e_1b d c) z) = if b = c then 1 else 0 := fun b => by
    let e := chartAt (Euc d) y₀
    have hc : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e (e.symm (e z))
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) (e_1b d c)) = e_1b d c :=
      DFunLike.congr_fun (m_1f d N y₀ (e.map_source hz)) (e_1b d c)
    rw [e.left_inv hz] at hc
    exact (congrArg (inner ℝ (e_1b d b)) hc).trans (orthonormal_iff_ite.mp (e_1b d).orthonormal b c)
  simp [hcc]
lemma m_2x (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] {φ : M → ℝ} {X : ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z} {x : M}
    (hφ : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ x) (hX : IsSmoothVecAt d M X x) :
    ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => mvfderiv 𝓘(ℝ, Euc d) φ z (X z)) x := by
  let e := chartAt (Euc d) x
  have hx : x ∈ e.source := mem_chart_source (Euc d) x
  have hφs : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ (e.symm (e x)) := by rwa [e.left_inv hx]
  have hcd : ContDiffAt ℝ ∞ (φ ∘ e.symm) (e x) :=
    (hφs.comp (e x) ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := x)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hx)))).contDiffAt
  have hfd : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d →L[ℝ] ℝ) ∞ (fun z => fderiv ℝ (φ ∘ e.symm) (e z)) x :=
    (hcd.fderiv_right (by simp)).contMDiffAt.comp x
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := x)).contMDiffAt (e.open_source.mem_nhds hx))
  have hXc := (i_1h d M X x x hx).mp hX
  have hφ_ev : ∀ᶠ z in 𝓝 x, MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) φ z := by
    have hdiff_ev : ∀ᶠ y in 𝓝 (e x), DifferentiableAt ℝ (φ ∘ e.symm) y :=
      ((hcd.of_le (m := (1 : ℕ)) (by simp)).eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
    have hpre : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (φ ∘ e.symm) (e z) :=
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := x)).contMDiffAt
        (e.open_source.mem_nhds hx)).continuousAt).preimage_mem_nhds hdiff_ev
    filter_upwards [e.open_source.mem_nhds hx, hpre] with z hz hdz
    have hcomp : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ((φ ∘ e.symm) ∘ e) z :=
      MDifferentiableAt.comp (I' := 𝓘(ℝ, Euc d)) z ((hdz.hasFDerivAt.hasMFDerivAt).mdifferentiableAt)
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := x)).contMDiffAt
          (e.open_source.mem_nhds hz)).mdifferentiableAt (by simp))
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hz] with w hw
    dsimp only [comp_apply]; rw [e.left_inv hw]
  refine (hfd.clm_apply hXc).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx, hφ_ev] with z hz hφz
  have h1 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) φ (e.symm (e z)) := by rwa [e.left_inv hz]
  have h2 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := x)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hz))).mdifferentiableAt (by simp)
  have hchain : ∀ {w : M} {y : Euc d} (hy : y ∈ e.target) (hw : e.symm y = w) (hφw : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) φ w) (u : Euc d),
      fderiv ℝ (φ ∘ e.symm) y u = mvfderiv 𝓘(ℝ, Euc d) φ w (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm y u) := by
    intro w y hy hw hφw u; subst hw
    rw [← mfderiv_eq_fderiv]
    exact DFunLike.congr_fun (mfderiv_comp y hφw
      (((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := x)).contMDiffAt
        (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp))) u
  have hc : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e z (X z)) = X z :=
    DFunLike.congr_fun (m_1g d M x z hz) (X z)
  exact ((hchain (e.map_source hz) (e.left_inv hz) hφz _).trans (congrArg (mvfderiv 𝓘(ℝ, Euc d) φ z) hc)).symm
noncomputable def c_2y (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] (y₀ : N) (a b : Fin d) (z : N) : TangentSpace 𝓘(ℝ, Euc d) z :=
  let g : Fin d → Fin d → N → ℝ := fun p q w => inner ℝ (c_1i d N y₀ (e_1b d p) w) (c_1i d N y₀ (e_1b d q) w)
  r_2u d N y₀ z fun c => (2 : ℝ)⁻¹ * (mvfderiv 𝓘(ℝ, Euc d) (g b c) z (c_1i d N y₀ (e_1b d a) z) +
      mvfderiv 𝓘(ℝ, Euc d) (g a c) z (c_1i d N y₀ (e_1b d b) z) -
      mvfderiv 𝓘(ℝ, Euc d) (g a b) z (c_1i d N y₀ (e_1b d c) z))
lemma c_2z (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (y₀ : N) :
    (∀ a b {z}, z ∈ (chartAt (Euc d) y₀).source → IsSmoothVecAt d N (c_2y d N y₀ a b) z) ∧
    (∀ a b z, c_2y d N y₀ a b z = c_2y d N y₀ b a z) ∧
    (∀ a b c {z}, z ∈ (chartAt (Euc d) y₀).source → inner ℝ (c_2y d N y₀ a b z) (c_1i d N y₀ (e_1b d c) z) +
        inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_2y d N y₀ a c z) =
      mvfderiv 𝓘(ℝ, Euc d) (fun w => inner ℝ (c_1i d N y₀ (e_1b d b) w)
        (c_1i d N y₀ (e_1b d c) w)) z (c_1i d N y₀ (e_1b d a) z)) := by
  let g : Fin d → Fin d → N → ℝ := fun p q w => inner ℝ (c_1i d N y₀ (e_1b d p) w) (c_1i d N y₀ (e_1b d q) w)
  have hgsym : ∀ p q, g p q = g q p := fun p q => funext fun _ => real_inner_comm _ _
  refine ⟨fun a b {z} hz => ?_, fun a b z => ?_, fun a b c {z} hz => ?_⟩
  · have hg_sm : ∀ p q, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (g p q) z := fun p q =>
      i_1t d N (c_1l d N y₀ z hz _) (c_1l d N y₀ z hz _)
    have hkoz : ∀ c : Fin d, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun w => (2 : ℝ)⁻¹ *
          (mvfderiv 𝓘(ℝ, Euc d) (g b c) w (c_1i d N y₀ (e_1b d a) w) +
            mvfderiv 𝓘(ℝ, Euc d) (g a c) w (c_1i d N y₀ (e_1b d b) w) -
            mvfderiv 𝓘(ℝ, Euc d) (g a b) w (c_1i d N y₀ (e_1b d c) w))) z := fun c =>
      contMDiffAt_const.mul (((m_2x d N (hg_sm b c) (c_1l d N y₀ z hz _)).add
          (m_2x d N (hg_sm a c) (c_1l d N y₀ z hz _))).sub
          (m_2x d N (hg_sm a b) (c_1l d N y₀ z hz _)))
    have hB : ∀ i, IsSmoothVecAt d N (l_1x d N y₀ i) z := fun i => (l_1y d N y₀).1 i hz
    rw [i_1h d N _ y₀ z hz]
    refine (ContMDiffAt.sum fun i _ => (ContMDiffAt.sum fun c _ => (c_23 d N y₀ hz (hB i) c).mul (hkoz c)).smul
        ((i_1h d N _ y₀ z hz).mp (hB i))).congr_of_eventuallyEq
      (Eventually.of_forall fun w => by
        simp only [c_2y, r_2u, map_sum, map_smul]; rfl)
  · unfold c_2y
    refine congrArg (r_2u d N y₀ z) (funext fun c => ?_)
    have hab : mvfderiv 𝓘(ℝ, Euc d) (g a b) z (c_1i d N y₀ (e_1b d c) z) =
        mvfderiv 𝓘(ℝ, Euc d) (g b a) z (c_1i d N y₀ (e_1b d c) z) := by rw [hgsym a b]
    dsimp only; linarith
  · rw [real_inner_comm (c_2y d N y₀ a c z) (c_1i d N y₀ (e_1b d b) z)]
    have h1 := i_2w d N y₀ hz (fun c' => (2 : ℝ)⁻¹ * (mvfderiv 𝓘(ℝ, Euc d) (g b c') z (c_1i d N y₀ (e_1b d a) z) +
        mvfderiv 𝓘(ℝ, Euc d) (g a c') z (c_1i d N y₀ (e_1b d b) z) -
        mvfderiv 𝓘(ℝ, Euc d) (g a b) z (c_1i d N y₀ (e_1b d c') z))) c
    have h2 := i_2w d N y₀ hz (fun c' => (2 : ℝ)⁻¹ * (mvfderiv 𝓘(ℝ, Euc d) (g c c') z (c_1i d N y₀ (e_1b d a) z) +
        mvfderiv 𝓘(ℝ, Euc d) (g a c') z (c_1i d N y₀ (e_1b d c) z) -
        mvfderiv 𝓘(ℝ, Euc d) (g a c) z (c_1i d N y₀ (e_1b d c') z))) b
    change inner ℝ (r_2u d N y₀ z _) _ + inner ℝ (r_2u d N y₀ z _) _ = _
    rw [h1, h2]
    have hcb : mvfderiv 𝓘(ℝ, Euc d) (g c b) z (c_1i d N y₀ (e_1b d a) z) =
        mvfderiv 𝓘(ℝ, Euc d) (g b c) z (c_1i d N y₀ (e_1b d a) z) := by rw [hgsym c b]
    linarith
noncomputable def c_30 (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] (y₀ : N) (σ : ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y) (z : N) :
    TangentSpace 𝓘(ℝ, Euc d) z →L[ℝ] TangentSpace 𝓘(ℝ, Euc d) z :=
  (∑ b : Fin d, (mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w b (σ w)) z).smulRight (c_1i d N y₀ (e_1b d b) z)) +
  (∑ a : Fin d, ∑ b : Fin d, c_21 d N y₀ z b (σ z) • ((innerSL ℝ (e_1b d a)).comp
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) y₀) z)).smulRight
        (c_2y d N y₀ a b z))
lemma c_31 (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] (y₀ : N) (σ : ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y) (z : N)
    (v : TangentSpace 𝓘(ℝ, Euc d) z) :
    c_30 d N y₀ σ z v = (∑ b : Fin d, mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w b (σ w)) z v •
        c_1i d N y₀ (e_1b d b) z) +
      (∑ a : Fin d, ∑ b : Fin d, (c_21 d N y₀ z a v * c_21 d N y₀ z b (σ z)) •
          c_2y d N y₀ a b z) := by
  unfold c_30
  rw [add_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hev : (c_21 d N y₀ z b (σ z) • ((innerSL ℝ (e_1b d a)).comp
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) y₀) z)).smulRight
        (c_2y d N y₀ a b z)) v =
      c_21 d N y₀ z b (σ z) • (c_21 d N y₀ z a v • c_2y d N y₀ a b z) := rfl
  rw [hev]
  rw [smul_smul, mul_comm]
lemma c_32 (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] (y₀ : N) :
    IsCovariantDerivativeOn (Euc d) (c_30 d N y₀) (chartAt (Euc d) y₀).source where
  add {σ σ' z} hσ hσ' hz := by
    ext v
    change c_30 d N y₀ (σ + σ') z v = c_30 d N y₀ σ z v + c_30 d N y₀ σ' z v
    rw [c_31, c_31, c_31]
    have hca : ∀ b : Fin d, (fun w => c_21 d N y₀ w b ((σ + σ') w)) =
        (fun w => c_21 d N y₀ w b (σ w)) + (fun w => c_21 d N y₀ w b (σ' w)) :=
      fun b => funext fun w => c_2r d N _ _ _ _ _
    have hd : ∀ b : Fin d, mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w b ((σ + σ') w)) z v = mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w b (σ w)) z v + mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w b (σ' w)) z v := fun b => by
      rw [hca b]
      exact DFunLike.congr_fun (mfderiv_add (c_24 d N y₀ hz hσ b) (c_24 d N y₀ hz hσ' b)) v
    have hcz : ∀ b : Fin d, c_21 d N y₀ z b ((σ + σ') z) = c_21 d N y₀ z b (σ z) + c_21 d N y₀ z b (σ' z) :=
      fun b => c_2r d N _ _ _ _ _
    simp only [hd, hcz, add_smul, mul_add, Finset.sum_add_distrib]
    abel
  leibniz {σ φ z} hσ hφ hz := by
    ext v
    change c_30 d N y₀ (φ • σ) z v = φ z • c_30 d N y₀ σ z v + mvfderiv 𝓘(ℝ, Euc d) φ z v • σ z
    rw [c_31, c_31]
    have hcm : ∀ b : Fin d, (fun w => c_21 d N y₀ w b ((φ • σ) w)) = fun w => φ w * c_21 d N y₀ w b (σ w) :=
      fun b => funext fun w => c_2s d N _ _ _ _ _
    have hd : ∀ b : Fin d, mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w b ((φ • σ) w)) z v = φ z * mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w b (σ w)) z v + mvfderiv 𝓘(ℝ, Euc d) φ z v * c_21 d N y₀ z b (σ z) := fun b => by
      rw [hcm b]
      exact m_2p d N hφ (c_24 d N y₀ hz hσ b) v
    have hcz : ∀ b : Fin d, c_21 d N y₀ z b ((φ • σ) z) = φ z * c_21 d N y₀ z b (σ z) := fun b => c_2s d N _ _ _ _ _
    have hσz : mvfderiv 𝓘(ℝ, Euc d) φ z v • σ z = ∑ b : Fin d, (mvfderiv 𝓘(ℝ, Euc d) φ z v * c_21 d N y₀ z b (σ z)) • c_1i d N y₀ (e_1b d b) z := by
      conv_lhs => rw [v_22 d N y₀ hz (σ z)]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => (mul_smul _ _ _).symm
    rw [hσz]
    simp only [hd, hcz, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_add, smul_smul]
    have h2 : (∑ a : Fin d, ∑ b : Fin d, (c_21 d N y₀ z a v * (φ z * c_21 d N y₀ z b (σ z))) •
            c_2y d N y₀ a b z) =
        ∑ a : Fin d, ∑ b : Fin d, (φ z * (c_21 d N y₀ z a v * c_21 d N y₀ z b (σ z))) •
            c_2y d N y₀ a b z :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        congrArg (· • c_2y d N y₀ a b z) (by ring)
    rw [h2]; abel
lemma c_33 (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (y₀ : N) :
    (∀ {σ τ : ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y} {z : N}, z ∈ (chartAt (Euc d) y₀).source →
      MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent
        (fun y => (TotalSpace.mk' (Euc d) y (σ y) : TangentBundle 𝓘(ℝ, Euc d) N)) z →
      MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent
        (fun y => (TotalSpace.mk' (Euc d) y (τ y) : TangentBundle 𝓘(ℝ, Euc d) N)) z →
      ∀ v : TangentSpace 𝓘(ℝ, Euc d) z, mvfderiv 𝓘(ℝ, Euc d) (fun w => inner ℝ (σ w) (τ w)) z v =
          inner ℝ (c_30 d N y₀ σ z v) (τ z) + inner ℝ (σ z) (c_30 d N y₀ τ z v)) ∧
    (∀ {X Y : ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y} {z : N}, z ∈ (chartAt (Euc d) y₀).source →
      MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent
        (fun y => (TotalSpace.mk' (Euc d) y (X y) : TangentBundle 𝓘(ℝ, Euc d) N)) z →
      MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent
        (fun y => (TotalSpace.mk' (Euc d) y (Y y) : TangentBundle 𝓘(ℝ, Euc d) N)) z →
      c_30 d N y₀ Y z (X z) - c_30 d N y₀ X z (Y z) = VectorField.mlieBracket 𝓘(ℝ, Euc d) X Y z) := by
  obtain ⟨_, hΓsym, hΓmet⟩ := c_2z d N y₀
  let E : Fin d → ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y := fun a => c_1i d N y₀ (e_1b d a)
  let g : Fin d → Fin d → N → ℝ := fun b c w => inner ℝ (E b w) (E c w)
  refine ⟨fun {σ τ z} hz hσ hτ v => ?_, fun {X Y z} hz hX hY => ?_⟩
  · let sb : Fin d → N → ℝ := fun b w => c_21 d N y₀ w b (σ w)
    let tc : Fin d → N → ℝ := fun c w => c_21 d N y₀ w c (τ w)
    have hsb : ∀ b, MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (sb b) z := fun b => c_24 d N y₀ hz hσ b
    have htc : ∀ c, MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (tc c) z := fun c => c_24 d N y₀ hz hτ c
    have hg : ∀ b c, MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (g b c) z := fun b c => (i_1t d N (c_1l d N y₀ z hz _)
        (c_1l d N y₀ z hz _)).mdifferentiableAt (by simp)
    have heq : (fun w => inner ℝ (σ w) (τ w)) =ᶠ[𝓝 z] fun w => ∑ b : Fin d, ∑ c : Fin d, (sb b w * tc c w) * g b c w := by
      filter_upwards [(chartAt (Euc d) y₀).open_source.mem_nhds hz] with w hw
      conv_lhs =>
        rw [v_22 d N y₀ hw (σ w), v_22 d N y₀ hw (τ w)]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [real_inner_smul_left, real_inner_smul_right, sb, tc, g, E]; ring
    have hterm : ∀ b c : Fin d, HasMFDerivAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (fun w => (sb b w * tc c w) * g b c w) z
        ((sb b z * tc c z) • mvfderiv 𝓘(ℝ, Euc d) (g b c) z + g b c z • (sb b z • mvfderiv 𝓘(ℝ, Euc d) (tc c) z +
            tc c z • mvfderiv 𝓘(ℝ, Euc d) (sb b) z)) := fun b c =>
      ((hsb b).hasMFDerivAt.mul (htc c).hasMFDerivAt).mul (hg b c).hasMFDerivAt
    have hsum_d : HasMFDerivAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (fun w => ∑ b : Fin d, ∑ c : Fin d, (sb b w * tc c w) * g b c w) z (∑ b : Fin d, ∑ c : Fin d, ((sb b z * tc c z) • mvfderiv 𝓘(ℝ, Euc d) (g b c) z +
            g b c z • (sb b z • mvfderiv 𝓘(ℝ, Euc d) (tc c) z + tc c z • mvfderiv 𝓘(ℝ, Euc d) (sb b) z))) := by
      have hfn : (fun w => ∑ b : Fin d, ∑ c : Fin d, (sb b w * tc c w) * g b c w) = ∑ b : Fin d, ∑ c : Fin d, fun w => (sb b w * tc c w) * g b c w := by
        ext w; simp [Finset.sum_apply]
      rw [hfn]
      exact HasMFDerivAt.sum fun b (_ : b ∈ Finset.univ) => HasMFDerivAt.sum fun c (_ : c ∈ Finset.univ) => hterm b c
    have hlhs : mvfderiv 𝓘(ℝ, Euc d) (fun w => inner ℝ (σ w) (τ w)) z v = ∑ b : Fin d, ∑ c : Fin d, (sb b z * tc c z * mvfderiv 𝓘(ℝ, Euc d) (g b c) z v + mvfderiv 𝓘(ℝ, Euc d) (sb b) z v * tc c z * g b c z +
            sb b z * mvfderiv 𝓘(ℝ, Euc d) (tc c) z v * g b c z) := by
      have hv := DFunLike.congr_fun (heq.mfderiv_eq.trans hsum_d.mfderiv) v
      change mvfderiv 𝓘(ℝ, Euc d) (fun w => inner ℝ (σ w) (τ w)) z v = _ at hv
      rw [hv]
      have hsum_ev : (∑ b : Fin d, ∑ c : Fin d, ((sb b z * tc c z) • mvfderiv 𝓘(ℝ, Euc d) (g b c) z + g b c z • (sb b z • mvfderiv 𝓘(ℝ, Euc d) (tc c) z + tc c z • mvfderiv 𝓘(ℝ, Euc d) (sb b) z))) v =
          ∑ b : Fin d, ∑ c : Fin d, ((sb b z * tc c z) * mvfderiv 𝓘(ℝ, Euc d) (g b c) z v +
              g b c z * (sb b z * mvfderiv 𝓘(ℝ, Euc d) (tc c) z v + tc c z * mvfderiv 𝓘(ℝ, Euc d) (sb b) z v)) := by
        rw [FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [FunLike.coe_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun c _ => rfl
      refine hsum_ev.trans ?_
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    have hdg : ∀ b c : Fin d, mvfderiv 𝓘(ℝ, Euc d) (g b c) z v = ∑ a : Fin d, c_21 d N y₀ z a v * (inner ℝ (c_2y d N y₀ a b z) (E c z) + inner ℝ (E b z) (c_2y d N y₀ a c z)) := fun b c => by
      let L := mvfderiv 𝓘(ℝ, Euc d) (g b c) z
      exact (congrArg L (v_22 d N y₀ hz v)).trans ((map_sum L _ _).trans (Finset.sum_congr rfl fun a _ => by
          rw [map_smul, smul_eq_mul, ← hΓmet a b c hz]))
    rw [hlhs, c_31, c_31]
    have hrhs_rw : ∀ (u₁ u₂ τ₁ σ₁ : TangentSpace 𝓘(ℝ, Euc d) z), τ z = τ₁ → σ z = σ₁ → inner ℝ u₁ (τ z) + inner ℝ (σ z) u₂ = inner ℝ u₁ τ₁ + inner ℝ σ₁ u₂ := by
      intro _ _ _ _ h1 h2; rw [h1, h2]
    rw [hrhs_rw _ _ _ _ (v_22 d N y₀ hz (τ z)) (v_22 d N y₀ hz (σ z))]
    simp only [inner_add_left, inner_add_right, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, hdg, sb, tc, g, E, Finset.mul_sum, Finset.sum_add_distrib]
    have hr1 : (∑ b : Fin d, ∑ c : Fin d, ∑ a : Fin d, c_21 d N y₀ z b (σ z) * c_21 d N y₀ z c (τ z) * (c_21 d N y₀ z a v * (inner ℝ (c_2y d N y₀ a b z) (c_1i d N y₀ (e_1b d c) z) +
                inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_2y d N y₀ a c z)))) =
        (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, c_21 d N y₀ z c (τ z) * (c_21 d N y₀ z a v * c_21 d N y₀ z b (σ z) *
              inner ℝ (c_2y d N y₀ a b z) (c_1i d N y₀ (e_1b d c) z))) +
        (∑ b : Fin d, ∑ a : Fin d, ∑ c : Fin d, c_21 d N y₀ z b (σ z) * (c_21 d N y₀ z a v * c_21 d N y₀ z c (τ z) *
              inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_2y d N y₀ a c z))) := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    have hr2 : (∑ b : Fin d, ∑ c : Fin d, c_21 d N y₀ z c (τ z) *
            (mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w b (σ w)) z v *
              inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_1i d N y₀ (e_1b d c) z))) =
        ∑ b : Fin d, ∑ c : Fin d, mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w b (σ w)) z v * c_21 d N y₀ z c (τ z) *
            inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_1i d N y₀ (e_1b d c) z) :=
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    have hr3 : (∑ b : Fin d, ∑ c : Fin d, c_21 d N y₀ z b (σ z) *
            (mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w c (τ w)) z v *
              inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_1i d N y₀ (e_1b d c) z))) =
        ∑ b : Fin d, ∑ c : Fin d, c_21 d N y₀ z b (σ z) * mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w c (τ w)) z v *
            inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_1i d N y₀ (e_1b d c) z) :=
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    have hswap1 : (∑ c : Fin d, ∑ b : Fin d, c_21 d N y₀ z c (τ z) * (mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w b (σ w)) z v * inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_1i d N y₀ (e_1b d c) z))) =
        ∑ b : Fin d, ∑ c : Fin d, mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w b (σ w)) z v * c_21 d N y₀ z c (τ z) *
            inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_1i d N y₀ (e_1b d c) z) := by
      rw [Finset.sum_comm]; exact hr2
    have hswap2 : (∑ c : Fin d, ∑ a : Fin d, ∑ b : Fin d, c_21 d N y₀ z c (τ z) * (c_21 d N y₀ z a v * c_21 d N y₀ z b (σ z) * inner ℝ (c_2y d N y₀ a b z) (c_1i d N y₀ (e_1b d c) z))) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, c_21 d N y₀ z c (τ z) * (c_21 d N y₀ z a v * c_21 d N y₀ z b (σ z) *
              inner ℝ (c_2y d N y₀ a b z) (c_1i d N y₀ (e_1b d c) z)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    have hswap3 : (∑ b : Fin d, ∑ a : Fin d, ∑ c : Fin d, c_21 d N y₀ z b (σ z) *
            (c_21 d N y₀ z a v * c_21 d N y₀ z c (τ z) * inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_2y d N y₀ a c z))) =
        ∑ b : Fin d, ∑ a : Fin d, ∑ c : Fin d, c_21 d N y₀ z b (σ z) * (c_21 d N y₀ z a v * c_21 d N y₀ z c (τ z) *
              inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_2y d N y₀ a c z)) := rfl
    have hswap3' : (∑ c : Fin d, ∑ b : Fin d, mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w c (τ w)) z v * (c_21 d N y₀ z b (σ z) * inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_1i d N y₀ (e_1b d c) z))) =
        ∑ b : Fin d, ∑ c : Fin d, c_21 d N y₀ z b (σ z) * mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w c (τ w)) z v *
            inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_1i d N y₀ (e_1b d c) z) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    have hswap4' : (∑ a : Fin d, ∑ c : Fin d, ∑ b : Fin d, c_21 d N y₀ z a v * c_21 d N y₀ z c (τ z) *
            (c_21 d N y₀ z b (σ z) * inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_2y d N y₀ a c z))) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, c_21 d N y₀ z a v * c_21 d N y₀ z b (σ z) * c_21 d N y₀ z c (τ z) *
            inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_2y d N y₀ a c z) :=
      Finset.sum_congr rfl fun a _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    have hr1' : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, c_21 d N y₀ z c (τ z) *
            (c_21 d N y₀ z a v * c_21 d N y₀ z b (σ z) * inner ℝ (c_2y d N y₀ a b z) (c_1i d N y₀ (e_1b d c) z))) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, c_21 d N y₀ z a v * c_21 d N y₀ z b (σ z) * c_21 d N y₀ z c (τ z) *
            inner ℝ (c_2y d N y₀ a b z) (c_1i d N y₀ (e_1b d c) z) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    dsimp only [E, sb, tc, g] at *
    have hr1a : (∑ b : Fin d, ∑ c : Fin d, ∑ a : Fin d, c_21 d N y₀ z b (σ z) * c_21 d N y₀ z c (τ z) * (c_21 d N y₀ z a v * (inner ℝ (c_2y d N y₀ a b z) (c_1i d N y₀ (e_1b d c) z) +
               inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_2y d N y₀ a c z)))) =
        (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, c_21 d N y₀ z a v * c_21 d N y₀ z b (σ z) * c_21 d N y₀ z c (τ z) *
            inner ℝ (c_2y d N y₀ a b z) (c_1i d N y₀ (e_1b d c) z)) +
        (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, c_21 d N y₀ z a v * c_21 d N y₀ z b (σ z) * c_21 d N y₀ z c (τ z) *
            inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_2y d N y₀ a c z)) := by
      have hperm : (∑ b : Fin d, ∑ c : Fin d, ∑ a : Fin d, c_21 d N y₀ z b (σ z) * c_21 d N y₀ z c (τ z) * (c_21 d N y₀ z a v * (inner ℝ (c_2y d N y₀ a b z) (c_1i d N y₀ (e_1b d c) z) +
                 inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_2y d N y₀ a c z)))) =
          ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, (c_21 d N y₀ z a v * c_21 d N y₀ z b (σ z) * c_21 d N y₀ z c (τ z) *
              inner ℝ (c_2y d N y₀ a b z) (c_1i d N y₀ (e_1b d c) z) +
             c_21 d N y₀ z a v * c_21 d N y₀ z b (σ z) * c_21 d N y₀ z c (τ z) *
              inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_2y d N y₀ a c z)) := by
        calc _ = ∑ b : Fin d, ∑ a : Fin d, ∑ c : Fin d, _ := Finset.sum_congr rfl fun b _ => Finset.sum_comm
          _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, _ := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
      rw [hperm]; simp only [Finset.sum_add_distrib]
    have hr1b : (∑ b : Fin d, ∑ a : Fin d, ∑ c : Fin d, c_21 d N y₀ z b (σ z) * (c_21 d N y₀ z a v * c_21 d N y₀ z c (τ z) * inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_2y d N y₀ a c z))) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, c_21 d N y₀ z a v * c_21 d N y₀ z b (σ z) * c_21 d N y₀ z c (τ z) *
            inner ℝ (c_1i d N y₀ (e_1b d b) z) (c_2y d N y₀ a c z) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hr1, hr1b, hswap1, hswap2, hr1', hswap3', hswap4']; abel
  · have : IsManifold 𝓘(ℝ, Euc d) 1 N := IsManifold.of_le (n := ∞) (by simp)
    rw [c_31, c_31]
    have hΓcancel : (∑ a : Fin d, ∑ b : Fin d, (c_21 d N y₀ z a (X z) * c_21 d N y₀ z b (Y z)) • c_2y d N y₀ a b z) = ∑ a : Fin d, ∑ b : Fin d, (c_21 d N y₀ z a (Y z) * c_21 d N y₀ z b (X z)) • c_2y d N y₀ a b z := by
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [mul_comm, hΓsym b a z]
    rw [hΓcancel, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    let xc : Fin d → N → ℝ := fun a w => c_21 d N y₀ w a (X w)
    let yc : Fin d → N → ℝ := fun b w => c_21 d N y₀ w b (Y w)
    let Xsum : Finset (Fin d) → ∀ y, TangentSpace 𝓘(ℝ, Euc d) y := fun s y => ∑ a ∈ s, xc a y • E a y
    let Ysum : Finset (Fin d) → ∀ y, TangentSpace 𝓘(ℝ, Euc d) y := fun s y => ∑ b ∈ s, yc b y • E b y
    have hsum_md : ∀ (c : Fin d → N → ℝ), (∀ a, MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (c a) z) → ∀ s : Finset (Fin d), MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent (fun y => (TotalSpace.mk' (Euc d) y (∑ a ∈ s, c a y • E a y) :
            TangentBundle 𝓘(ℝ, Euc d) N)) z := fun c hc s => by
      induction s using Finset.induction_on with
      | empty =>
        exact (c_2q d N z).mdifferentiableAt (by simp)
      | insert a s ha ihs =>
        have hm := m_2t d N (X := c a • E a) (Y := fun y => ∑ a' ∈ s, c a' y • E a' y)
          ((hc a).smul_section ((c_1l d N y₀ z hz _).mdifferentiableAt (by simp))) ihs
        refine hm.congr_of_eventuallyEq (Eventually.of_forall fun y =>
          congrArg (TotalSpace.mk' (Euc d) y) (Finset.sum_insert ha))
    have hXeq : X =ᶠ[𝓝 z] Xsum Finset.univ := by
      filter_upwards [(chartAt (Euc d) y₀).open_source.mem_nhds hz] with w hw
      exact v_22 d N y₀ hw (X w)
    have hYeq : Y =ᶠ[𝓝 z] Ysum Finset.univ := by
      filter_upwards [(chartAt (Euc d) y₀).open_source.mem_nhds hz] with w hw
      exact v_22 d N y₀ hw (Y w)
    have hbr_sum_r : ∀ (V : ∀ y, TangentSpace 𝓘(ℝ, Euc d) y) (s : Finset (Fin d)), VectorField.mlieBracket 𝓘(ℝ, Euc d) V (Ysum s) z = ∑ b ∈ s, VectorField.mlieBracket 𝓘(ℝ, Euc d) V (yc b • E b) z := fun V s => by
      induction s using Finset.induction_on with
      | empty => change VectorField.mlieBracket 𝓘(ℝ, Euc d) V 0 z = 0; simp
      | insert b s hb ih =>
        have hfn : Ysum (insert b s) = (yc b • E b) + Ysum s := funext fun y => Finset.sum_insert hb
        rw [hfn, VectorField.mlieBracket_add_right ((c_24 d N y₀ hz hY b).smul_section
            ((c_1l d N y₀ z hz _).mdifferentiableAt (by simp)))
          (hsum_md yc (fun c => c_24 d N y₀ hz hY c) s),
          ih, Finset.sum_insert hb]
    have hbr_sum_l : ∀ (b : Fin d) (s : Finset (Fin d)), VectorField.mlieBracket 𝓘(ℝ, Euc d) (Xsum s) (E b) z = ∑ a ∈ s, VectorField.mlieBracket 𝓘(ℝ, Euc d) (xc a • E a) (E b) z := fun b s => by
      induction s using Finset.induction_on with
      | empty => change VectorField.mlieBracket 𝓘(ℝ, Euc d) 0 (E b) z = 0; simp
      | insert a s ha ih =>
        have hfn : Xsum (insert a s) = (xc a • E a) + Xsum s := funext fun y => Finset.sum_insert ha
        rw [hfn, VectorField.mlieBracket_add_left ((c_24 d N y₀ hz hX a).smul_section
            ((c_1l d N y₀ z hz _).mdifferentiableAt (by simp)))
          (hsum_md xc (fun c => c_24 d N y₀ hz hX c) s),
          ih, Finset.sum_insert ha]
    rw [hXeq.mlieBracket_vectorField_eq hYeq, hbr_sum_r]
    have hXsum : Xsum Finset.univ z = X z := (v_22 d N y₀ hz (X z)).symm
    have hbr_term : ∀ b : Fin d, VectorField.mlieBracket 𝓘(ℝ, Euc d) (Xsum Finset.univ) (yc b • E b) z = mvfderiv 𝓘(ℝ, Euc d) (yc b) z (X z) • E b z - yc b z • ∑ a : Fin d, mvfderiv 𝓘(ℝ, Euc d) (xc a) z (E b z) • E a z := fun b => by
      rw [VectorField.mlieBracket_smul_right (c_24 d N y₀ hz hY b) ((c_1l d N y₀ z hz _).mdifferentiableAt (by simp)),
        hXsum, hbr_sum_l, sub_eq_add_neg, ← smul_neg, ← Finset.sum_neg_distrib]
      congr 2; refine Finset.sum_congr rfl fun a _ => ?_
      rw [VectorField.mlieBracket_smul_left (c_24 d N y₀ hz hX a) ((c_1l d N y₀ z hz _).mdifferentiableAt (by simp)),
        m_1m d N y₀ z hz, smul_zero, add_zero, neg_smul]
    simp only [hbr_term, Finset.sum_sub_distrib, Finset.smul_sum]
    rw [sub_eq_sub_iff_add_eq_add]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hexp : mvfderiv 𝓘(ℝ, Euc d) (xc a) z (Y z) = ∑ b : Fin d, yc b z * mvfderiv 𝓘(ℝ, Euc d) (xc a) z (E b z) := by
      let L := mvfderiv 𝓘(ℝ, Euc d) (xc a) z
      refine (congrArg L (v_22 d N y₀ hz (Y z))).trans ((map_sum L _ _).trans ?_)
      exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
    rw [show mvfderiv 𝓘(ℝ, Euc d) (xc a) z (Y z) • E a z =
      (∑ b : Fin d, yc b z * mvfderiv 𝓘(ℝ, Euc d) (xc a) z (E b z)) • E a z from
        congrArg (· • E a z) hexp, Finset.sum_smul]
    exact Finset.sum_congr rfl fun b _ => (mul_smul _ _ _).symm
lemma c_34 (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (y₀ y₁ : N) {σ : ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y} {z : N}
    (hz₀ : z ∈ (chartAt (Euc d) y₀).source) (hz₁ : z ∈ (chartAt (Euc d) y₁).source)
    (hσ : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent
      (fun y => (TotalSpace.mk' (Euc d) y (σ y) : TangentBundle 𝓘(ℝ, Euc d) N)) z) :
    c_30 d N y₀ σ z = c_30 d N y₁ σ z := by
  have hkoszul : ∀ (a : N), z ∈ (chartAt (Euc d) a).source → ∀ (X Z : ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y), MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent (fun y => (TotalSpace.mk' (Euc d) y (X y) : TangentBundle 𝓘(ℝ, Euc d) N)) z →
      MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent
        (fun y => (TotalSpace.mk' (Euc d) y (Z y) : TangentBundle 𝓘(ℝ, Euc d) N)) z →
      2 * inner ℝ (c_30 d N a σ z (X z)) (Z z) = mvfderiv 𝓘(ℝ, Euc d) (fun w => inner ℝ (σ w) (Z w)) z (X z) +
        mvfderiv 𝓘(ℝ, Euc d) (fun w => inner ℝ (X w) (Z w)) z (σ z) -
        mvfderiv 𝓘(ℝ, Euc d) (fun w => inner ℝ (X w) (σ w)) z (Z z) +
        inner ℝ (VectorField.mlieBracket 𝓘(ℝ, Euc d) X σ z) (Z z) -
        inner ℝ (σ z) (VectorField.mlieBracket 𝓘(ℝ, Euc d) X Z z) -
        inner ℝ (X z) (VectorField.mlieBracket 𝓘(ℝ, Euc d) σ Z z) := by
    intro a hza X Z hX hZ
    obtain ⟨hm, ht⟩ := c_33 d N a
    have m1 := hm hza hσ hZ (X z)
    have m2 := hm hza hX hZ (σ z)
    have m3 := hm hza hX hσ (Z z)
    have t1 : inner ℝ (c_30 d N a σ z (X z)) (Z z) - inner ℝ (c_30 d N a X z (σ z)) (Z z) = inner ℝ (VectorField.mlieBracket 𝓘(ℝ, Euc d) X σ z) (Z z) := by
      rw [← inner_sub_left, ht hza hX hσ]
    have t2 : inner ℝ (σ z) (c_30 d N a Z z (X z)) - inner ℝ (σ z) (c_30 d N a X z (Z z)) = inner ℝ (σ z) (VectorField.mlieBracket 𝓘(ℝ, Euc d) X Z z) := by
      rw [← inner_sub_right, ht hza hX hZ]
    have t3 : inner ℝ (X z) (c_30 d N a Z z (σ z)) - inner ℝ (X z) (c_30 d N a σ z (Z z)) = inner ℝ (X z) (VectorField.mlieBracket 𝓘(ℝ, Euc d) σ Z z) := by
      rw [← inner_sub_right, ht hza hσ hZ]
    have s1 : inner ℝ (c_30 d N a X z (Z z)) (σ z) = inner ℝ (σ z) (c_30 d N a X z (Z z)) := real_inner_comm _ _
    linarith
  ext v
  refine eq_of_sub_eq_zero ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
  let w := c_30 d N y₀ σ z v - c_30 d N y₁ σ z v
  let X := c_1i d N z (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) z) z v)
  let Z := c_1i d N z (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) z) z w)
  have hX : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent
      (fun y => (TotalSpace.mk' (Euc d) y (X y) : TangentBundle 𝓘(ℝ, Euc d) N)) z :=
    (c_1l d N z z (mem_chart_source (Euc d) z) _).mdifferentiableAt (by simp)
  have hZ : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent
      (fun y => (TotalSpace.mk' (Euc d) y (Z y) : TangentBundle 𝓘(ℝ, Euc d) N)) z :=
    (c_1l d N z z (mem_chart_source (Euc d) z) _).mdifferentiableAt (by simp)
  have hXv : X z = v := c_1k d N z v
  have hZw : Z z = w := c_1k d N z w
  have hk := (hkoszul y₀ hz₀ X Z hX hZ).trans (hkoszul y₁ hz₁ X Z hX hZ).symm
  rw [hXv, hZw] at hk
  change inner ℝ w w = 0
  rw [inner_sub_left]
  linarith
lemma e_35 (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] :
    ∃ connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type), IsLeviCivita d N connN := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) 1 (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  have : IsManifold 𝓘(ℝ, Euc d) 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : FiniteDimensional ℝ (Euc d) := inferInstance
  let connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type) :=
    { toFun := fun σ z => c_30 d N z σ z
      isCovariantDerivativeOnUniv := {
          add := fun {σ σ' z} hσ hσ' _ =>
            (c_32 d N z).add hσ hσ' (mem_chart_source (Euc d) z)
          leibniz := fun {σ g z} hσ hg _ => (c_32 d N z).leibniz hσ hg (mem_chart_source (Euc d) z) } }
  refine ⟨connN, ⟨⟨fun {σ} hσ y₀ _ => ?_⟩⟩, ?_, ?_⟩
  · have hσ_all : ∀ z : N, IsSmoothVecAt d N σ z := fun z => (hσ z trivial).contMDiffAt Filter.univ_mem
    refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩ |>.contMDiffWithinAt
    let e := chartAt (Euc d) y₀
    have hy₀ : y₀ ∈ e.source := mem_chart_source (Euc d) y₀
    have hsb : ∀ b, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun w => c_21 d N y₀ w b (σ w)) y₀ :=
      fun b => c_23 d N y₀ hy₀ (hσ_all y₀) b
    have hdsb : ∀ a b, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞
        (fun z => mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w b (σ w)) z (c_1i d N y₀ (e_1b d a) z)) y₀ :=
      fun a b => m_2x d N (hsb b) (c_1l d N y₀ y₀ hy₀ _)
    have hΓc : ∀ a b, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞
        (fun z => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e z (c_2y d N y₀ a b z)) y₀ :=
      fun a b => (i_1h d N _ y₀ y₀ hy₀).mp ((c_2z d N y₀).1 a b hy₀)
    have hsm : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d →L[ℝ] Euc d) ∞ (fun z => (∑ a : Fin d, ∑ b : Fin d,
            mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w b (σ w)) z (c_1i d N y₀ (e_1b d a) z) •
              (innerSL ℝ (e_1b d a)).smulRight (e_1b d b)) +
          (∑ a : Fin d, ∑ b : Fin d, c_21 d N y₀ z b (σ z) •
              (ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d) (innerSL ℝ (e_1b d a))
                (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e z (c_2y d N y₀ a b z))))) y₀ :=
      (ContMDiffAt.sum fun a _ => ContMDiffAt.sum fun b _ => (hdsb a b).smul contMDiffAt_const).add
        (ContMDiffAt.sum fun a _ => ContMDiffAt.sum fun b _ => (hsb b).smul
            ((ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d)
              (innerSL ℝ (e_1b d a))).contDiff.contDiffAt.contMDiffAt.comp y₀ (hΓc a b)))
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hy₀] with z hz
    have hag : connN σ z = c_30 d N y₀ σ z := c_34 d N z y₀ (mem_chart_source (Euc d) z) hz
        ((hσ_all z).mdifferentiableAt (by simp))
    have hin : ContinuousLinearMap.inCoordinates (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) y₀ z y₀ z (connN σ z) = (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e z).comp ((c_30 d N y₀ σ z).comp
            (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z))) := by
      ext u
      have ht : ∀ v : TangentSpace 𝓘(ℝ, Euc d) z, (trivializationAt (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) y₀).continuousLinearMapAt ℝ z v = mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e z v := fun v => by
        rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hz,
          mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, Euc d)) hz]; rfl
      have hs : (trivializationAt (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) y₀).symmL ℝ z u = mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) u := by
        have hinj : Injective ((trivializationAt (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) y₀).continuousLinearMapAt ℝ z) := by
          intro v₁ v₂ hv
          have h1 := (trivializationAt (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) y₀).symmL_continuousLinearMapAt (R := ℝ) hz v₁
          have h2 := (trivializationAt (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) y₀).symmL_continuousLinearMapAt (R := ℝ) hz v₂
          rw [← h1, ← h2, hv]
        apply hinj
        have hc1 := (trivializationAt (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) y₀).continuousLinearMapAt_symmL (R := ℝ) hz u
        have htr := ht (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) u)
        rw [hc1, htr]
        have h2 : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e (e.symm (e z))
            (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) u) = u :=
          DFunLike.congr_fun (m_1f d N y₀ (e.map_source hz)) u
        rw [e.left_inv hz] at h2; exact h2.symm
      rw [ContinuousLinearMap.inCoordinates_eq hz hz, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      let tr := trivializationAt (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) y₀
      have hzb : z ∈ tr.baseSet := hz
      have heq2 : ∀ w, tr.continuousLinearEquivAt ℝ z hzb w = tr.continuousLinearMapAt ℝ z w := fun w => by
        rw [Trivialization.continuousLinearMapAt_apply, tr.coe_linearMapAt_of_mem hzb]; rfl
      have heq1 : (tr.continuousLinearEquivAt ℝ z hzb).symm u = tr.symmL ℝ z u :=
        (tr.continuousLinearEquivAt ℝ z hzb).injective (by
          rw [ContinuousLinearEquiv.apply_symm_apply, heq2]
          exact (tr.continuousLinearMapAt_symmL (R := ℝ) hzb u).symm)
      have harg : (tr.continuousLinearEquivAt ℝ z hzb).symm u =
          mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) u := heq1.trans hs
      exact congrArg (fun p : Euc d => p.ofLp _) ((heq2 _).trans ((ht _).trans
          ((congrArg (fun w => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e z (connN σ z w)) harg).trans (by rw [hag]; rfl))))
    rw [hin]
    refine ContinuousLinearMap.ext fun u => ?_
    have hinv : ∀ w : Euc d, mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e z (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) w) = w := fun w => by
      have h0 : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e (e.symm (e z)) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) w) = w :=
        DFunLike.congr_fun (m_1f d N y₀ (e.map_source hz)) w
      rwa [e.left_inv hz] at h0
    have hu_exp : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) u = ∑ a : Fin d, inner ℝ (e_1b d a) u • c_1i d N y₀ (e_1b d a) z := by
      let L := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z)
      exact (congrArg L ((e_1b d).sum_repr' u).symm).trans
        ((map_sum L _ _).trans (Finset.sum_congr rfl fun a _ => map_smul L _ _))
    have hhcv : ∀ b, mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e z (c_1i d N y₀ (e_1b d b) z) =
        e_1b d b := fun b => hinv (e_1b d b)
    have hhcc : ∀ a, c_21 d N y₀ z a (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) u) =
        inner ℝ (e_1b d a) u := fun a => congrArg (inner ℝ (e_1b d a)) (hinv u)
    let Le : TangentSpace 𝓘(ℝ, Euc d) z →L[ℝ] Euc d := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e z
    let u' : Euc d := u
    have hclm_sum2 : ∀ (F : Fin d → Fin d → Euc d →L[ℝ] Euc d), (∑ a : Fin d, ∑ b : Fin d, F a b) u' = ∑ a : Fin d, ∑ b : Fin d, F a b u' := fun F => by
      have hs1 : ∀ (S : Finset (Fin d)) (G : Fin d → Euc d →L[ℝ] Euc d), (∑ x ∈ S, G x) u' = ∑ x ∈ S, G x u' := fun S G => by
        induction S using Finset.induction_on with
        | empty => rfl
        | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
      exact (hs1 Finset.univ _).trans (Finset.sum_congr rfl fun a _ => hs1 Finset.univ _)
    have hlhs : (∑ a : Fin d, ∑ b : Fin d, mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w b (σ w)) z (c_1i d N y₀ (e_1b d a) z) • (innerSL ℝ (e_1b d a)).smulRight (e_1b d b) + ∑ a : Fin d, ∑ b : Fin d, c_21 d N y₀ z b (σ z) •
            ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d) (innerSL ℝ (e_1b d a)) (Le (c_2y d N y₀ a b z))) u' =
      (∑ a : Fin d, ∑ b : Fin d, inner ℝ (e_1b d a) u' • (mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w b (σ w)) z
            (c_1i d N y₀ (e_1b d a) z) • e_1b d b)) +
      (∑ a : Fin d, ∑ b : Fin d, inner ℝ (e_1b d a) u' • (c_21 d N y₀ z b (σ z) • Le (c_2y d N y₀ a b z))) := by
      refine (add_apply _ _ u').trans (congrArg₂ (· + ·) ?_ ?_)
      · exact (hclm_sum2 _).trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            change mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w b (σ w)) z
                (c_1i d N y₀ (e_1b d a) z) • inner ℝ (e_1b d a) u' • e_1b d b = _
            exact smul_comm _ _ _)
      · exact (hclm_sum2 _).trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            change c_21 d N y₀ z b (σ z) • inner ℝ (e_1b d a) u' •
                Le (c_2y d N y₀ a b z) = _
            exact smul_comm _ _ _)
    refine Eq.trans ?_ hlhs.symm
    change Le (c_30 d N y₀ σ z (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) u)) = _
    refine Eq.trans (congrArg Le (c_31 d N y₀ σ z (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) u))) ?_
    rw [map_add, map_sum, map_sum]
    congr 1
    · symm; rw [Finset.sum_comm]; symm
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, show Le (c_1i d N y₀ (e_1b d b) z) = e_1b d b from hhcv b]
      let Lb := mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N y₀ w b (σ w)) z
      have hex : Lb (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) u) =
          ∑ a : Fin d, inner ℝ (e_1b d a) u' * Lb (c_1i d N y₀ (e_1b d a) z) :=
        (congrArg Lb hu_exp).trans ((map_sum Lb _ _).trans (Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]))
      change Lb _ • e_1b d b = _
      rw [hex, Finset.sum_smul]
      exact Finset.sum_congr rfl fun a _ => mul_smul _ _ _
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => by
        rw [map_smul, show c_21 d N y₀ z a (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) u) =
            inner ℝ (e_1b d a) u' from hhcc a, mul_smul]
  · refine connN.isMetricCompatible_iff.mpr fun {x X σ τ} _ hσ hτ =>
      (c_33 d N x).1 (mem_chart_source (Euc d) x) hσ hτ (X x)
  · refine connN.torsion_eq_zero_iff.mpr fun {X Y x} hX hY => (c_33 d N x).2 (mem_chart_source (Euc d) x) hX hY
lemma e_36 (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] {φ : M → ℝ} {x : M} (hφ : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ x) : ∀ᶠ z in 𝓝 x, MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) φ z := by
  let e := chartAt (Euc d) x
  have hx : x ∈ e.source := mem_chart_source (Euc d) x
  have hφs : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ (e.symm (e x)) := by rwa [e.left_inv hx]
  have hcd1 : ContDiffAt ℝ (1 : ℕ) (φ ∘ e.symm) (e x) := ((hφs.comp (e x)
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := x)).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hx)))).contDiffAt).of_le (by simp)
  have hev := (((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := x)).contMDiffAt
    (e.open_source.mem_nhds hx)).continuousAt).preimage_mem_nhds (hcd1.eventually (by simp))
  filter_upwards [e.open_source.mem_nhds hx, hev] with z hz hcz
  refine (((show ContDiffAt ℝ (1 : ℕ) (φ ∘ e.symm) (e z) from hcz).differentiableAt (by simp)).mdifferentiableAt.comp z
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := x)).contMDiffAt
        (e.open_source.mem_nhds hz)).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hz] with w hw
  change φ w = φ (e.symm (e w)); rw [e.left_inv hw]
lemma e_37 (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] (φ : M → ℝ) (z : M) (hφ : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) φ z) :
    ∃ ψ : M → ℝ, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ ψ z ∧ ψ z = φ z ∧
      mvfderiv 𝓘(ℝ, Euc d) ψ z = mvfderiv 𝓘(ℝ, Euc d) φ z := by
  let _ := hφ
  let e := chartAt (Euc d) z
  have hz : z ∈ e.source := mem_chart_source (Euc d) z
  let L : Euc d →L[ℝ] ℝ := (mvfderiv 𝓘(ℝ, Euc d) φ z).comp (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z))
  refine ⟨fun w => φ z + L (e w - e z), ?_, by simp, ?_⟩
  · exact contMDiffAt_const.add (L.contDiff.contDiffAt.contMDiffAt.comp z
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := z)).contMDiffAt
        (e.open_source.mem_nhds hz)).sub contMDiffAt_const))
  · have he : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e z :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := z)).contMDiffAt
        (e.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
    have hsub := he.hasMFDerivAt.sub (hasMFDerivAt_const (I := 𝓘(ℝ, Euc d)) (I' := 𝓘(ℝ, Euc d)) (e z) z)
    have hd := (hasMFDerivAt_const (I := 𝓘(ℝ, Euc d)) (I' := 𝓘(ℝ, ℝ)) (φ z) z).add
      (L.hasFDerivAt.hasMFDerivAt.comp z hsub)
    ext v
    have hdv := DFunLike.congr_fun hd.mfderiv v
    change mvfderiv 𝓘(ℝ, Euc d) (fun w => φ z + L (e w - e z)) z v = _ at hdv
    rw [hdv]
    have hinv : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e z v) = v :=
      DFunLike.congr_fun (m_1g d M z z hz) v
    change (0 : ℝ) + mvfderiv 𝓘(ℝ, Euc d) φ z (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e z)
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e z v - 0)) = mvfderiv 𝓘(ℝ, Euc d) φ z v
    rw [zero_add, sub_zero, hinv]
lemma c_38 (d : ℕ) (M N : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f)
    (connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type))
    (hconnN : CovariantDerivative.ContMDiffCovariantDerivative connN ∞)
    {Y : ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y} {x : M}
    (hY : IsSmoothVecAt d N Y (f x)) {V : ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)}
    (hV : IsSmoothPullbackVecAt d M N f V x) :
    IsSmoothPullbackVecAt d M N f (fun z => connN Y (f z) (V z)) x := by
  have : IsManifold 𝓘(ℝ, Euc d) 1 N := IsManifold.of_le (n := ∞) (by simp)
  let y₀ := f x
  let e := chartAt (Euc d) y₀
  have hfx : y₀ ∈ e.source := mem_chart_source (Euc d) y₀
  obtain ⟨χ, -, hχ_sub⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, Euc d)) y₀).mem_iff.mp
      (e.open_source.mem_nhds hfx)
  let E' : Fin d → ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y := fun b y => χ y • c_1i d N y₀ (e_1b d b) y
  have hE'_glob : ∀ b : Fin d, ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent ∞ (fun y => (TotalSpace.mk' (Euc d) y (E' b y) : TangentBundle 𝓘(ℝ, Euc d) N)) := fun b y => by
    by_cases hy : y ∈ tsupport χ
    · exact χ.contMDiff.contMDiffAt.smul_section (c_1l d N y₀ y (hχ_sub hy) (e_1b d b))
    · have h0 : ∀ᶠ w in 𝓝 y, (TotalSpace.mk' (Euc d) w (0 : TangentSpace 𝓘(ℝ, Euc d) w) :
            TangentBundle 𝓘(ℝ, Euc d) N) = TotalSpace.mk' (Euc d) w (E' b w) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with w hw
        simp [E', image_eq_zero_of_notMem_tsupport hw]
      exact (c_2q d N y).congr_of_eventuallyEq (Eventually.mono h0 fun _ h => h.symm)
  have hE'_pb : ∀ b : Fin d, IsSmoothPullbackVecAt d M N f (fun z => connN (E' b) (f z) (V z)) x := fun b => by
    have hcov_sm : ContMDiffOn 𝓘(ℝ, Euc d) (𝓘(ℝ, Euc d).prod 𝓘(ℝ, Euc d →L[ℝ] Euc d)) ∞
        (fun y => TotalSpace.mk' (Euc d →L[ℝ] Euc d) y (connN (E' b) y)) Set.univ :=
      hconnN.contMDiff.contMDiff (contMDiffOn_univ.mpr (hE'_glob b))
    have hcomp := (hcov_sm.contMDiffAt Filter.univ_mem).comp x hf.contMDiffAt
    have hL : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d →L[ℝ] Euc d) ∞
        (fun z => ContinuousLinearMap.inCoordinates (Euc d) (TangentSpace 𝓘(ℝ, Euc d))
          (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) y₀ (f z) y₀ (f z) (connN (E' b) (f z))) x :=
      (contMDiffAt_totalSpace.mp hcomp).2
    have hVc : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ (fun z => (trivializationAt (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) y₀
          (TotalSpace.mk' (Euc d) (f z) (V z))).2) x :=
      (contMDiffAt_totalSpace.mp hV).2
    unfold IsSmoothPullbackVecAt; rw [contMDiffAt_totalSpace]
    refine ⟨hf.contMDiffAt, (hL.clm_apply hVc).congr_of_eventuallyEq ?_⟩
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hfx)]
      with z hfz
    rw [ContinuousLinearMap.inCoordinates_eq hfz hfz, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    let eqv := (trivializationAt (Euc d) (TangentSpace 𝓘(ℝ, Euc d)) y₀).continuousLinearEquivAt
      ℝ (f z) hfz
    have htv : eqv.symm (eqv (V z)) = V z := eqv.symm_apply_apply (V z)
    exact (congrArg (fun w => eqv (connN (E' b) (f z) w)) htv).symm
  let yc : Fin d → N → ℝ := fun b y => c_21 d N y₀ y b (Y y)
  have hyc : ∀ b, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (yc b) y₀ := fun b => c_23 d N y₀ hfx hY b
  have hdyc_pb : ∀ b : Fin d, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => mvfderiv 𝓘(ℝ, Euc d) (yc b) (f z) (V z)) x := by
    intro b
    have hloc : ∀ a : Fin d, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞
        (fun z => mvfderiv 𝓘(ℝ, Euc d) (yc b) (f z) (c_1i d N y₀ (e_1b d a) (f z))) x :=
      fun a => (m_2x d N (hyc b) (c_1l d N y₀ y₀ hfx _)).comp x hf.contMDiffAt
    have hv_c : ∀ a : Fin d, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => c_21 d N y₀ (f z) a (V z)) x := fun a =>
      (innerSL ℝ (e_1b d a)).contDiff.contDiffAt.contMDiffAt.comp x ((i_27 d M N hf hfx).mp hV)
    have hsm0 : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => ∑ a : Fin d, c_21 d N y₀ (f z) a (V z) *
          mvfderiv 𝓘(ℝ, Euc d) (yc b) (f z) (c_1i d N y₀ (e_1b d a) (f z))) x :=
      ContMDiffAt.sum fun a _ => (hv_c a).mul (hloc a)
    refine hsm0.congr_of_eventuallyEq ?_
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hfx)]
      with z hfz
    let L := mvfderiv 𝓘(ℝ, Euc d) (yc b) (f z)
    refine (congrArg L (v_22 d N y₀ hfz (V z))).trans ((map_sum L _ _).trans ?_)
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
  rw [i_27 d M N hf hfx]
  have hsum_sm : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ (fun z => ∑ b : Fin d, (mvfderiv 𝓘(ℝ, Euc d) (yc b) (f z) (V z) •
          mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e (f z) (E' b (f z)) +
         yc b (f z) •
          mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e (f z) (connN (E' b) (f z) (V z)))) x :=
    ContMDiffAt.sum fun b _ => ((hdyc_pb b).smul ((i_27 d M N hf hfx).mp (p_28 d M N hf (hE'_glob b y₀)))).add
      (((hyc b).comp x hf.contMDiffAt).smul ((i_27 d M N hf hfx).mp (hE'_pb b)))
  refine hsum_sm.congr_of_eventuallyEq ?_
  have hcov_eq : ∀ᶠ y in 𝓝 y₀, ∀ v : TangentSpace 𝓘(ℝ, Euc d) y, connN Y y v = ∑ b : Fin d, (mvfderiv 𝓘(ℝ, Euc d) (yc b) y v • E' b y + yc b y • connN (E' b) y v) := by
    have hYeq : Y =ᶠ[𝓝 y₀] fun y => ∑ b : Fin d, yc b y • E' b y := by
      filter_upwards [e.open_source.mem_nhds hfx, χ.eventuallyEq_one] with y hye hχy
      have h1 : ∀ b, E' b y = c_1i d N y₀ (e_1b d b) y := fun b => by
        change χ y • _ = _; rw [show χ y = (1 : ℝ) from hχy, one_smul]
      exact (v_22 d N y₀ hye (Y y)).trans (Finset.sum_congr rfl fun b _ => by rw [h1 b])
    obtain ⟨O, hOsub, hOo, hyO⟩ := mem_nhds_iff.mp hYeq
    filter_upwards [hOo.mem_nhds hyO, eventually_all.mpr fun b => e_36 d N (hyc b)] with y hy hmd v
    have hsum_md : ∀ s : Finset (Fin d), MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent (fun w => (TotalSpace.mk' (Euc d) w (∑ b ∈ s, yc b w • E' b w) : TangentBundle 𝓘(ℝ, Euc d) N)) y := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using ((c_2q d N y
          ).mdifferentiableAt (by simp))
      | insert b s hb ih =>
        exact (m_2t d N ((hmd b).smul_section ((hE'_glob b y).mdifferentiableAt (by simp))) ih
          ).congr_of_eventuallyEq (Eventually.of_forall fun w =>
            congrArg (TotalSpace.mk' (Euc d) w) (Finset.sum_insert hb))
    have hYy : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent
        (fun w => (TotalSpace.mk' (Euc d) w (Y w) : TangentBundle 𝓘(ℝ, Euc d) N)) y :=
      (hsum_md Finset.univ).congr_of_eventuallyEq (Eventually.mono (hOo.mem_nhds hy) fun w hw =>
          congrArg (TotalSpace.mk' (Euc d) w) (hOsub hw))
    have hcg := connN.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hYy (hsum_md Finset.univ) Filter.univ_mem
      (Eventually.mono (hOo.mem_nhds hy) fun w hw => hOsub hw)
    have hsum_cov : ∀ s : Finset (Fin d), connN (fun w => ∑ b ∈ s, yc b w • E' b w) y v = ∑ b ∈ s, (mvfderiv 𝓘(ℝ, Euc d) (yc b) y v • E' b y + yc b y • connN (E' b) y v) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        have hz0 : connN (0 : ∀ w, TangentSpace 𝓘(ℝ, Euc d) w) y = 0 := by
          have ha := connN.isCovariantDerivativeOnUniv.add (σ := (0 : ∀ w, TangentSpace 𝓘(ℝ, Euc d) w)) (σ' := 0)
            ((c_2q d N y).mdifferentiableAt (by simp))
            ((c_2q d N y).mdifferentiableAt (by simp))
            trivial
          rw [add_zero] at ha; exact add_left_cancel (ha.symm.trans (add_zero _).symm)
        change connN (0 : ∀ w, TangentSpace 𝓘(ℝ, Euc d) w) y v = 0; simp [hz0]
      | insert b s hb ih =>
        have hfn : (fun w => ∑ c ∈ insert b s, yc c w • E' c w) = (yc b • E' b) + (fun w => ∑ c ∈ s, yc c w • E' c w) :=
          funext fun w => Finset.sum_insert hb
        have h1m : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent
            (fun w => (TotalSpace.mk' (Euc d) w (yc b w • E' b w) : TangentBundle 𝓘(ℝ, Euc d) N)) y :=
          (hmd b).smul_section ((hE'_glob b y).mdifferentiableAt (by simp))
        have hadd_eq := connN.isCovariantDerivativeOnUniv.add h1m (hsum_md s) trivial
        change connN (yc b • E' b + fun w => ∑ c ∈ s, yc c w • E' c w) y = _ at hadd_eq
        have hlb := connN.isCovariantDerivativeOnUniv.leibniz
          ((hE'_glob b y).mdifferentiableAt (by simp)) (hmd b) trivial
        change connN (fun x => yc b x • E' b x) y = _ at hlb
        rw [hfn, hadd_eq, add_apply, Finset.sum_insert hb, ← ih, hlb,
          add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]; abel
    rw [hcg, hsum_cov Finset.univ]
  filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds hcov_eq] with z hz
  let Le : TangentSpace 𝓘(ℝ, Euc d) (f z) →L[ℝ] Euc d := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e (f z)
  refine (congrArg Le (hz (V z))).trans ((map_sum Le _ _).trans (Finset.sum_congr rfl fun b _ => ?_))
  exact (map_add Le _ _).trans (congrArg₂ (· + ·) (Le.map_smul (mvfderiv 𝓘(ℝ, Euc d) (yc b) (f z) (V z)) (E' b (f z)))
    (Le.map_smul (yc b (f z)) (connN (E' b) (f z) (V z))))
lemma e_39 (d : ℕ) (M N : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f)
    (connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type))
    (hconnN : CovariantDerivative.ContMDiffCovariantDerivative connN ∞) :
    ∃ connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
        ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x),
      IsPullbackConnection d M N f connN connF := by
  let cfLoc : N → (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x) :=
    fun y₀ s x => (∑ b : Fin d, (mvfderiv 𝓘(ℝ, Euc d) (fun z => c_21 d N y₀ (f z) b (s z)) x).toLinearMap.smulRight
          (c_1i d N y₀ (e_1b d b) (f x))) +
      (∑ b : Fin d, c_21 d N y₀ (f x) b (s x) • ((connN (c_1i d N y₀ (e_1b d b)) (f x)).comp
            (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f x)).toLinearMap)
  have cfLoc_apply : ∀ y₀ s x v, cfLoc y₀ s x v = (∑ b : Fin d, mvfderiv 𝓘(ℝ, Euc d) (fun z => c_21 d N y₀ (f z) b (s z)) x v • c_1i d N y₀ (e_1b d b) (f x)) + (∑ b : Fin d, c_21 d N y₀ (f x) b (s x) •
        connN (c_1i d N y₀ (e_1b d b)) (f x) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f x v)) := fun y₀ s x v => by
    dsimp only [cfLoc]
    rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]; rfl
  let connF := fun s x => cfLoc (f x) s x
  have hsc : ∀ {y₀ s x}, f x ∈ (chartAt (Euc d) y₀).source → IsSmoothPullbackVecAt d M N f s x → ∀ b,
      ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => c_21 d N y₀ (f z) b (s z)) x :=
    fun {y₀ _ x} hy₀ hs b => (innerSL ℝ (e_1b d b)).contDiff.contDiffAt.contMDiffAt.comp x ((i_27 d M N hf hy₀).mp hs)
  have hadd : ∀ s₁ s₂ x, IsSmoothPullbackVecAt d M N f s₁ x → IsSmoothPullbackVecAt d M N f s₂ x → connF (s₁ + s₂) x = connF s₁ x + connF s₂ x := by
    intro s₁ s₂ x hs₁ hs₂
    have hfx : f x ∈ (chartAt (Euc d) (f x)).source := mem_chart_source (Euc d) (f x)
    ext v
    have hd : ∀ b, mvfderiv 𝓘(ℝ, Euc d) (fun z => c_21 d N (f x) (f z) b ((s₁ + s₂) z)) x v = mvfderiv 𝓘(ℝ, Euc d) (fun z => c_21 d N (f x) (f z) b (s₁ z)) x v +
        mvfderiv 𝓘(ℝ, Euc d) (fun z => c_21 d N (f x) (f z) b (s₂ z)) x v := fun b => by
      have hfn : (fun z => c_21 d N (f x) (f z) b ((s₁ + s₂) z)) = (fun z => c_21 d N (f x) (f z) b (s₁ z)) +
          (fun z => c_21 d N (f x) (f z) b (s₂ z)) :=
        funext fun z => c_2r d N _ _ _ _ _
      rw [hfn]
      exact DFunLike.congr_fun (mfderiv_add ((hsc hfx hs₁ b).mdifferentiableAt (by simp))
        ((hsc hfx hs₂ b).mdifferentiableAt (by simp))) v
    have hcz : ∀ b, c_21 d N (f x) (f x) b ((s₁ + s₂) x) =
        c_21 d N (f x) (f x) b (s₁ x) + c_21 d N (f x) (f x) b (s₂ x) :=
      fun b => c_2r d N _ _ _ _ _
    change cfLoc (f x) (s₁ + s₂) x v = cfLoc (f x) s₁ x v + cfLoc (f x) s₂ x v
    simp only [cfLoc_apply, hd, hcz, add_smul, Finset.sum_add_distrib]
    abel
  have hleib : ∀ (φ : M → ℝ) s x, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ x → IsSmoothPullbackVecAt d M N f s x → ∀ v, connF (fun z => φ z • s z) x v = (mvfderiv 𝓘(ℝ, Euc d) φ x v) • s x + φ x • connF s x v := by
    intro φ s x hφ hs v
    have hfx : f x ∈ (chartAt (Euc d) (f x)).source := mem_chart_source (Euc d) (f x)
    have hd : ∀ b, mvfderiv 𝓘(ℝ, Euc d) (fun z => c_21 d N (f x) (f z) b (φ z • s z)) x v = φ x * mvfderiv 𝓘(ℝ, Euc d) (fun z => c_21 d N (f x) (f z) b (s z)) x v + mvfderiv 𝓘(ℝ, Euc d) φ x v * c_21 d N (f x) (f x) b (s x) := fun b => by
      have hfn : (fun z => c_21 d N (f x) (f z) b (φ z • s z)) = fun z => φ z * c_21 d N (f x) (f z) b (s z) :=
        funext fun z => c_2s d N _ _ _ _ _
      rw [hfn]
      exact m_2p d M (hφ.mdifferentiableAt (by simp)) ((hsc hfx hs b).mdifferentiableAt (by simp)) v
    have hcz : ∀ b, c_21 d N (f x) (f x) b (φ x • s x) = φ x * c_21 d N (f x) (f x) b (s x) :=
      fun b => c_2s d N _ _ _ _ _
    have hsx : mvfderiv 𝓘(ℝ, Euc d) φ x v • s x = ∑ b : Fin d, (mvfderiv 𝓘(ℝ, Euc d) φ x v * c_21 d N (f x) (f x) b (s x)) • c_1i d N (f x) (e_1b d b) (f x) := by
      conv_lhs => rw [v_22 d N (f x) hfx (s x)]
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun b _ => (mul_smul _ _ _).symm
    rw [hsx]
    simp only [connF, cfLoc_apply, hd, hcz, add_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul]
    abel
  have hpb : ∀ (Y : ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y) x, IsSmoothVecAt d N Y (f x) → ∀ v, connF (fun z => Y (f z)) x v = connN Y (f x) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f x v) := by
    intro Y x hY v
    have : IsManifold 𝓘(ℝ, Euc d) 1 N := IsManifold.of_le (n := ∞) (by simp)
    have hfx : f x ∈ (chartAt (Euc d) (f x)).source := mem_chart_source (Euc d) (f x)
    let yc : Fin d → N → ℝ := fun b y => c_21 d N (f x) y b (Y y)
    let E : Fin d → ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y := fun b => c_1i d N (f x) (e_1b d b)
    let Ysum : Finset (Fin d) → ∀ y, TangentSpace 𝓘(ℝ, Euc d) y := fun s y => ∑ b ∈ s, yc b y • E b y
    have hYeq : Y =ᶠ[𝓝 (f x)] Ysum Finset.univ := by
      filter_upwards [(chartAt (Euc d) (f x)).open_source.mem_nhds hfx] with y hy
      exact v_22 d N (f x) hy (Y y)
    have hcov_sum : ∀ (s : Finset (Fin d)), connN (Ysum s) (f x) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f x v) = ∑ b ∈ s, connN (yc b • E b) (f x) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f x v) := fun s => by
      induction s using Finset.induction_on with
      | empty => change connN 0 (f x) _ = 0; simp
      | insert b s hb ih =>
        have h1 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent
            (fun y => (TotalSpace.mk' (Euc d) y ((yc b • E b) y) : TangentBundle 𝓘(ℝ, Euc d) N))
            (f x) :=
          ((c_23 d N (f x) hfx hY b).smul_section (c_1l d N (f x) (f x) hfx _)).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent (fun y => (TotalSpace.mk' (Euc d) y (Ysum s y) : TangentBundle 𝓘(ℝ, Euc d) N)) (f x) := by
          clear ih hb
          induction s using Finset.induction_on with
          | empty =>
            exact (c_2q d N (f x)).mdifferentiableAt (by simp)
          | insert c s hc ihs =>
            have hm := m_2t d N (X := yc c • E c) (Y := Ysum s) (((c_23 d N (f x) hfx hY c).smul_section
                (c_1l d N (f x) (f x) hfx _)).mdifferentiableAt (by simp)) ihs
            refine hm.congr_of_eventuallyEq (Eventually.of_forall fun y =>
              congrArg (TotalSpace.mk' (Euc d) y) (Finset.sum_insert hc))
        have hfn : Ysum (insert b s) = (yc b • E b) + Ysum s := funext fun y => Finset.sum_insert hb
        rw [hfn, connN.isCovariantDerivativeOnUniv.add h1 h2 trivial, add_apply, ih, Finset.sum_insert hb]
    have hchain : ∀ b, mvfderiv 𝓘(ℝ, Euc d) (fun z => yc b (f z)) x v =
        mvfderiv 𝓘(ℝ, Euc d) (yc b) (f x) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f x v) := fun b =>
      DFunLike.congr_fun (mfderiv_comp x ((c_23 d N (f x) hfx hY b).mdifferentiableAt (by simp))
        (hf.contMDiffAt.mdifferentiableAt (by simp))) v
    have hYsum_md : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent
        (fun y => (TotalSpace.mk' (Euc d) y (Ysum Finset.univ y) : TangentBundle 𝓘(ℝ, Euc d) N))
        (f x) :=
      (hY.mdifferentiableAt (by simp)).congr_of_eventuallyEq
        (hYeq.mono fun y hy => congrArg (TotalSpace.mk' (Euc d) y) hy.symm)
    rw [DFunLike.congr_fun (connN.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hY.mdifferentiableAt (by simp)) hYsum_md Filter.univ_mem hYeq), hcov_sum]
    simp only [connF, cfLoc_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [connN.isCovariantDerivativeOnUniv.leibniz ((c_1l d N (f x) (f x) hfx _).mdifferentiableAt (by simp))
        ((c_23 d N (f x) hfx hY b).mdifferentiableAt (by simp)) trivial,
      add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, hchain b, add_comm]
  have hcongr : ∀ {s₁ s₂ x}, IsSmoothPullbackVecAt d M N f s₁ x → IsSmoothPullbackVecAt d M N f s₂ x → (∀ᶠ z in 𝓝 x, s₁ z = s₂ z) → connF s₁ x = connF s₂ x := by
    intro s₁ s₂ x _ _ heq
    ext v
    have hceq : ∀ b, (fun z => c_21 d N (f x) (f z) b (s₁ z)) =ᶠ[𝓝 x]
        (fun z => c_21 d N (f x) (f z) b (s₂ z)) := fun b =>
      heq.mono fun z hz => by simp [hz]
    have hdeq : ∀ b, mvfderiv 𝓘(ℝ, Euc d) (fun z => c_21 d N (f x) (f z) b (s₁ z)) x v =
        mvfderiv 𝓘(ℝ, Euc d) (fun z => c_21 d N (f x) (f z) b (s₂ z)) x v :=
      fun b => DFunLike.congr_fun (hceq b).mfderiv_eq v
    have hsx : s₁ x = s₂ x := heq.self_of_nhds
    simp only [connF, cfLoc_apply, hdeq, hsx]
  have hsum_fn : ∀ (S : Finset (Fin d)) (g : Fin d → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) x, (∀ b ∈ S, IsSmoothPullbackVecAt d M N f (g b) x) → connF (fun z => ∑ b ∈ S, g b z) x = ∑ b ∈ S, connF (g b) x := by
    intro S g x hg
    induction S using Finset.induction_on with
    | empty =>
      ext v
      change cfLoc (f x) (fun _ => 0) x v = 0
      rw [cfLoc_apply]
      have h0z : ∀ z b, c_21 d N (f x) (f z) b 0 = 0 := fun z b => by
        change inner ℝ (e_1b d b) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) (f x)) (f z) 0) = 0
        exact (congrArg (inner ℝ (e_1b d b)) (map_zero _)).trans (inner_zero_right (e_1b d b))
      have h0d : mvfderiv 𝓘(ℝ, Euc d) (fun _ : M => (0 : ℝ)) x v = 0 := DFunLike.congr_fun
          (hasMFDerivAt_const (I := 𝓘(ℝ, Euc d)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) x).mfderiv v
      simp only [h0z, h0d, zero_smul, Finset.sum_const_zero, add_zero]
    | insert b S hb ih =>
      have hS_sm : IsSmoothPullbackVecAt d M N f (fun z => ∑ c ∈ S, g c z) x := by
        have hfx : f x ∈ (chartAt (Euc d) (f x)).source := mem_chart_source (Euc d) (f x)
        rw [i_27 d M N hf hfx]
        exact (ContMDiffAt.sum fun c hc => (i_27 d M N hf hfx).mp (hg c (Finset.mem_insert_of_mem hc))).congr_of_eventuallyEq
          (Eventually.of_forall fun z => map_sum (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) _) (f z)) _ _)
      have hfn : (fun z => ∑ c ∈ insert b S, g c z) = g b + (fun z => ∑ c ∈ S, g c z) := funext fun z => Finset.sum_insert hb
      rw [hfn, hadd _ _ x (hg b (Finset.mem_insert_self b S)) hS_sm,
        ih (fun c hc => hg c (Finset.mem_insert_of_mem hc)), Finset.sum_insert hb]
  have hchart_indep : ∀ y₀ s z, f z ∈ (chartAt (Euc d) y₀).source → IsSmoothPullbackVecAt d M N f s z → connF s z = cfLoc y₀ s z := by
    intro y₀ s z hz hs
    let g : Fin d → ∀ w : M, TangentSpace 𝓘(ℝ, Euc d) (f w) :=
      fun b w => c_21 d N y₀ (f w) b (s w) • c_1i d N y₀ (e_1b d b) (f w)
    have hg : ∀ b, IsSmoothPullbackVecAt d M N f (g b) z := fun b => by
      rw [i_27 d M N hf hz]
      exact ((hsc hz hs b).smul ((i_27 d M N hf hz).mp (p_28 d M N hf (c_1l d N y₀ (f z) hz _)))).congr_of_eventuallyEq
        (Eventually.of_forall fun w => map_smul (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) y₀) (f w)) _ _)
    have hsum_sm : IsSmoothPullbackVecAt d M N f (fun w => ∑ b : Fin d, g b w) z := by
      rw [i_27 d M N hf hz]
      exact (ContMDiffAt.sum fun b _ => (i_27 d M N hf hz).mp (hg b)).congr_of_eventuallyEq
        (Eventually.of_forall fun w => map_sum (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) _) (f w)) _ _)
    have heq : ∀ᶠ w in 𝓝 z, s w = ∑ b : Fin d, g b w := by
      filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
        ((chartAt (Euc d) y₀).open_source.mem_nhds hz)] with w hw
      exact v_22 d N y₀ hw (s w)
    rw [hcongr hs hsum_sm heq, hsum_fn Finset.univ g z (fun b _ => hg b)]
    ext v
    rw [LinearMap.sum_apply, cfLoc_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hleib _ _ z (hsc hz hs b) (p_28 d M N hf (c_1l d N y₀ (f z) hz _)) v, hpb _ z (c_1l d N y₀ (f z) hz _) v]
  refine ⟨connF, ?_, hadd, hleib, hpb⟩
  intro s x X hs hX
  have hfx : f x ∈ (chartAt (Euc d) (f x)).source := mem_chart_source (Euc d) (f x)
  have hsm_pb : ∀ (a b : ∀ z, TangentSpace 𝓘(ℝ, Euc d) (f z)), IsSmoothPullbackVecAt d M N f a x → IsSmoothPullbackVecAt d M N f b x → IsSmoothPullbackVecAt d M N f (a + b) x := fun a b ha hb => by
    rw [i_27 d M N hf hfx]
    exact (((i_27 d M N hf hfx).mp ha).add ((i_27 d M N hf hfx).mp hb)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => map_add (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) _) (f z)) _ _)
  have hsm_sc : ∀ (φ : M → ℝ) (a : ∀ z, TangentSpace 𝓘(ℝ, Euc d) (f z)), ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ x → IsSmoothPullbackVecAt d M N f a x → IsSmoothPullbackVecAt d M N f (fun z => φ z • a z) x := fun φ a hφ ha => by
    rw [i_27 d M N hf hfx]
    exact (hφ.smul ((i_27 d M N hf hfx).mp ha)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => map_smul (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) _) (f z)) _ _)
  have hsm_sum : ∀ (S : Finset (Fin d)) (g : Fin d → ∀ z, TangentSpace 𝓘(ℝ, Euc d) (f z)), (∀ b ∈ S, IsSmoothPullbackVecAt d M N f (g b) x) → IsSmoothPullbackVecAt d M N f (fun z => ∑ b ∈ S, g b z) x := fun S g hg => by
    rw [i_27 d M N hf hfx]
    exact (ContMDiffAt.sum fun b hb => (i_27 d M N hf hfx).mp (hg b hb)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => map_sum (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) _) (f z)) _ _)
  have hloc_sm : IsSmoothPullbackVecAt d M N f (fun z => cfLoc (f x) s z (X z)) x := (hsm_pb _ _
      (hsm_sum Finset.univ _ fun b _ => hsm_sc _ _ (m_2x d M (hsc hfx hs b) hX)
          (p_28 d M N hf (c_1l d N (f x) (f x) hfx _)))
      (hsm_sum Finset.univ _ fun b _ => hsm_sc _ _ (hsc hfx hs b) (c_38 d M N hf connN hconnN
            (c_1l d N (f x) (f x) hfx _)
            (m_29 d M N hf hX)))).congr_of_eventuallyEq
      (Eventually.of_forall fun z => congrArg (TotalSpace.mk' (Euc d) (f z)) (cfLoc_apply (f x) s z (X z)))
  refine hloc_sm.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds ((chartAt (Euc d) (f x)).open_source.mem_nhds hfx),
    eventually_all.mpr fun b => e_36 d M (hsc hfx hs b)]
    with z hfz hmd
  have hps : ∀ b, ∃ ψ : M → ℝ, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ ψ z ∧ ψ z = c_21 d N (f x) (f z) b (s z) ∧
      mvfderiv 𝓘(ℝ, Euc d) ψ z = mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N (f x) (f w) b (s w)) z :=
    fun b => e_37 d M _ z (hmd b)
  choose ψ hψ_sm hψ_val hψ_d using hps
  let s' : ∀ w : M, TangentSpace 𝓘(ℝ, Euc d) (f w) := fun w => ∑ b : Fin d, ψ b w • c_1i d N (f x) (e_1b d b) (f w)
  have hs'_sm : IsSmoothPullbackVecAt d M N f s' z := by
    rw [i_27 d M N hf hfz]
    exact (ContMDiffAt.sum fun b _ => (hψ_sm b).smul ((i_27 d M N hf hfz).mp
        (p_28 d M N hf (c_1l d N (f x) (f z) hfz _)))
      ).congr_of_eventuallyEq (Eventually.of_forall fun w => by
        let L := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) (f x)) (f w)
        exact (map_sum L _ _).trans (Finset.sum_congr rfl fun b _ => map_smul L _ _))
  have hcs' : ∀ b, (fun w => c_21 d N (f x) (f w) b (s' w)) =ᶠ[𝓝 z] ψ b := fun b => by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
      ((chartAt (Euc d) (f x)).open_source.mem_nhds hfz)] with w hfw
    change inner ℝ (e_1b d b) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) (f x)) (f w) (s' w)) = ψ b w
    let L : TangentSpace 𝓘(ℝ, Euc d) (f w) →L[ℝ] Euc d := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) (f x)) (f w)
    have hcv : ∀ c, L (c_1i d N (f x) (e_1b d c) (f w)) = e_1b d c := fun c => by
      have h0 := DFunLike.congr_fun (m_1f d N (f x) ((chartAt (Euc d) (f x)).map_source hfw)) (e_1b d c)
      have h1 : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) (f x))
          ((chartAt (Euc d) (f x)).symm ((chartAt (Euc d) (f x)) (f w)))
          (c_1i d N (f x) (e_1b d c) (f w)) = e_1b d c := h0
      rwa [(chartAt (Euc d) (f x)).left_inv hfw] at h1
    have hLs : L (s' w) = ∑ c : Fin d, ψ c w • e_1b d c :=
      (map_sum L _ _).trans (Finset.sum_congr rfl fun c _ => by rw [map_smul, hcv c])
    refine (congrArg (inner ℝ (e_1b d b)) hLs).trans ?_
    simp [inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp (e_1b d).orthonormal]
  have hcfx : cfLoc (f x) s' z (X z) = cfLoc (f x) s z (X z) := by
    simp only [cfLoc_apply]
    congr 1
    · exact Finset.sum_congr rfl fun b _ => by
        have hm : mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N (f x) (f w) b (s' w)) z =
            mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N (f x) (f w) b (s w)) z :=
          (hcs' b).mfderiv_eq.trans (hψ_d b)
        rw [hm]
    · exact Finset.sum_congr rfl fun b _ => by
        have hv : c_21 d N (f x) (f z) b (s' z) = c_21 d N (f x) (f z) b (s z) := (hcs' b).self_of_nhds.trans (hψ_val b)
        rw [hv]
  have hcfz : connF s' z (X z) = connF s z (X z) := by
    have hfz0 : f z ∈ (chartAt (Euc d) (f z)).source := mem_chart_source (Euc d) (f z)
    have hA_md : ∀ a b, MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ)
        (fun w => c_21 d N (f z) (f w) a (c_1i d N (f x) (e_1b d b) (f w))) z :=
      fun a b => (hsc hfz0 (p_28 d M N hf (c_1l d N (f x) (f z) hfz _)) a).mdifferentiableAt (by simp)
    have hexp_s : ∀ a, (fun w => c_21 d N (f z) (f w) a (s w)) =ᶠ[𝓝 z] fun w => ∑ b : Fin d, c_21 d N (f x) (f w) b (s w) * c_21 d N (f z) (f w) a (c_1i d N (f x) (e_1b d b) (f w)) := fun a => by
      filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
        ((chartAt (Euc d) (f x)).open_source.mem_nhds hfz)] with w hfw
      conv_lhs => rw [v_22 d N (f x) hfw (s w)]
      let L := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) (f z)) (f w)
      exact (congrArg (inner ℝ (e_1b d a)) (map_sum L _ _)).trans ((inner_sum Finset.univ _ (e_1b d a)).trans
          (Finset.sum_congr rfl fun b _ => by
            exact (congrArg (inner ℝ (e_1b d a)) (map_smul L _ _)).trans (real_inner_smul_right _ _ _)))
    have hexp_s' : ∀ a, (fun w => c_21 d N (f z) (f w) a (s' w)) =ᶠ[𝓝 z] fun w => ∑ b : Fin d, ψ b w *
          c_21 d N (f z) (f w) a (c_1i d N (f x) (e_1b d b) (f w)) := fun a =>
      Eventually.of_forall fun w => by
        let L := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) (f z)) (f w)
        exact (congrArg (inner ℝ (e_1b d a)) (map_sum L _ _)).trans ((inner_sum Finset.univ _ (e_1b d a)).trans
            (Finset.sum_congr rfl fun b _ => by
              exact (congrArg (inner ℝ (e_1b d a)) (map_smul L _ _)).trans (real_inner_smul_right _ _ _)))
    have hval_z : s' z = s z := by
      dsimp only [s']; simp_rw [hψ_val]; exact (v_22 d N (f x) hfz (s z)).symm
    have hd_z : ∀ a, mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N (f z) (f w) a (s' w)) z = mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N (f z) (f w) a (s w)) z := fun a => by
      have h1 := HasMFDerivAt.sum fun b (_ : b ∈ Finset.univ) =>
        ((hψ_sm b).mdifferentiableAt (by simp)).hasMFDerivAt.mul (hA_md a b).hasMFDerivAt
      have h2 := HasMFDerivAt.sum fun b (_ : b ∈ Finset.univ) => (hmd b).hasMFDerivAt.mul (hA_md a b).hasMFDerivAt
      have hf1 : (fun w => ∑ b : Fin d, ψ b w * c_21 d N (f z) (f w) a (c_1i d N (f x) (e_1b d b) (f w))) = ∑ b : Fin d, fun w => ψ b w * c_21 d N (f z) (f w) a (c_1i d N (f x) (e_1b d b) (f w)) := by
        ext w; simp [Finset.sum_apply]
      have hf2 : (fun w => ∑ b : Fin d, c_21 d N (f x) (f w) b (s w) * c_21 d N (f z) (f w) a (c_1i d N (f x) (e_1b d b) (f w))) = ∑ b : Fin d, fun w => c_21 d N (f x) (f w) b (s w) *
            c_21 d N (f z) (f w) a (c_1i d N (f x) (e_1b d b) (f w)) := by
        ext w; simp [Finset.sum_apply]
      have he1 : mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N (f z) (f w) a (s' w)) z = _ :=
        (hexp_s' a).mfderiv_eq.trans ((congrArg (fun g => mvfderiv 𝓘(ℝ, Euc d) g z) hf1).trans
          h1.mfderiv)
      have he2 : mvfderiv 𝓘(ℝ, Euc d) (fun w => c_21 d N (f z) (f w) a (s w)) z = _ :=
        (hexp_s a).mfderiv_eq.trans ((congrArg (fun g => mvfderiv 𝓘(ℝ, Euc d) g z) hf2).trans
          h2.mfderiv)
      refine he1.trans ((Finset.sum_congr rfl fun b _ => ?_).trans he2.symm)
      have hd1 : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (ψ b) z =
          mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (fun w => c_21 d N (f x) (f w) b (s w)) z := hψ_d b
      rw [hψ_val b, hd1]
    change cfLoc (f z) s' z (X z) = cfLoc (f z) s z (X z)
    simp only [cfLoc_apply, hd_z, hval_z]
  have hconn_eq : cfLoc (f x) s z (X z) = connF s z (X z) := hcfx.symm.trans ((congrArg (fun L => L (X z))
      (hchart_indep (f x) s' z hfz hs'_sm).symm).trans hcfz)
  exact congrArg (TotalSpace.mk' (Euc d) (f z)) hconn_eq.symm
lemma p_3a (d : ℕ) (M N : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f)
    {connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type)}
    {connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x)}
    (hF : IsPullbackConnection d M N f connN connF) {s₁ s₂ : ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)} {x : M}
    (hs₁ : IsSmoothPullbackVecAt d M N f s₁ x) (hs₂ : IsSmoothPullbackVecAt d M N f s₂ x)
    (heq : ∀ᶠ z in 𝓝 x, s₁ z = s₂ z) :
    connF s₁ x = connF s₂ x := by
  rcases hF with ⟨_, hadd, hleib, _⟩
  have hfx : f x ∈ (chartAt (Euc d) (f x)).source := mem_chart_source (Euc d) (f x)
  have hdiff_sm : IsSmoothPullbackVecAt d M N f (s₁ - s₂) x := by
    rw [i_27 d M N hf hfx]
    exact (((i_27 d M N hf hfx).mp hs₁).sub ((i_27 d M N hf hfx).mp hs₂)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => map_sub (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) (f x)) (f z)) (s₁ z) (s₂ z))
  obtain ⟨χ, hχ_sub, _⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, Euc d)) heq).mem_iff.mp Filter.univ_mem
  let φ : M → ℝ := fun z => 1 - χ z
  have hφ : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ x := contMDiffAt_const.sub χ.contMDiffAt
  have hφ_eq : (fun z => φ z • (s₁ - s₂) z) = s₁ - s₂ := by
    ext z
    by_cases hz : z ∈ tsupport χ
    · have : s₁ z = s₂ z := hχ_sub hz
      simp [this]
    · simp [φ, image_eq_zero_of_notMem_tsupport hz]
  have hφx : φ x = 0 := by simp [φ]
  have hdφ : mvfderiv 𝓘(ℝ, Euc d) φ x = 0 := by
    have h0 : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := χ.eventuallyEq_one.mono fun z hz => by simp [φ, hz]
    exact h0.mfderiv_eq.trans (hasMFDerivAt_const (I := 𝓘(ℝ, Euc d)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) x).mfderiv
  have hzero : connF (s₁ - s₂) x = 0 := by
    ext v
    have hl := hleib φ (s₁ - s₂) x hφ hdiff_sm v
    rw [hφ_eq, hφx, hdφ] at hl
    simpa using hl
  have hsplit : s₁ = (s₁ - s₂) + s₂ := funext fun z => by simp
  conv_lhs => rw [hsplit]
  rw [hadd _ _ x hdiff_sm hs₂, hzero, zero_add]
lemma p_3b (d : ℕ) (M N : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f)
    {connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type)}
    {connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x)}
    (hF : IsPullbackConnection d M N f connN connF)
    {ι : Type*} (S : Finset ι) (g : ι → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) (x : M)
    (hg : ∀ i ∈ S, IsSmoothPullbackVecAt d M N f (g i) x) :
    connF (fun z => ∑ i ∈ S, g i z) x = ∑ i ∈ S, connF (g i) x := by
  classical
  have hfx : f x ∈ (chartAt (Euc d) (f x)).source := mem_chart_source (Euc d) (f x)
  induction S using Finset.induction_on with
  | empty =>
    have h0sm : IsSmoothPullbackVecAt d M N f 0 x := by
      rw [i_27 d M N hf hfx]
      exact (contMDiffAt_const (c := (0 : Euc d))).congr_of_eventuallyEq
        (Eventually.of_forall fun z => map_zero (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) (f x)) (f z)))
    have hz0 : connF 0 x = 0 := LinearMap.ext fun v => add_left_cancel (by
        have h1 := DFunLike.congr_fun (hF.2.1 0 0 x h0sm h0sm) v
        rw [show (0 : ∀ z, TangentSpace 𝓘(ℝ, Euc d) (f z)) + 0 = 0 from add_zero 0, LinearMap.add_apply] at h1
        exact h1.symm.trans (add_zero _).symm)
    exact hz0
  | insert i S hi ih =>
    have hS : IsSmoothPullbackVecAt d M N f (fun z => ∑ j ∈ S, g j z) x := by
      rw [i_27 d M N hf hfx]
      exact (ContMDiffAt.sum fun j hj => (i_27 d M N hf hfx).mp (hg j (Finset.mem_insert_of_mem hj))).congr_of_eventuallyEq
        (Eventually.of_forall fun z => map_sum (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) _) (f z)) _ _)
    have hfn : (fun z => ∑ j ∈ insert i S, g j z) = g i + (fun z => ∑ j ∈ S, g j z) := funext fun z => Finset.sum_insert hi
    rw [hfn, hF.2.1 _ _ x (hg i (Finset.mem_insert_self i S)) hS, ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]
lemma e_3c (d : ℕ) (M N : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] {f : M → N} {k : ℕ}
    {connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x)}
    {connExt : (∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x))}
    (hE : IsExtPowerConnection d M N f k connF connExt)
    {σ₁ σ₂ : ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))} {x : M}
    (hσ₁ : IsSmoothExtSecAt d M N f k σ₁ x) (hσ₂ : IsSmoothExtSecAt d M N f k σ₂ x) (heq : ∀ᶠ z in 𝓝 x, σ₁ z = σ₂ z) :
    connExt σ₁ x = connExt σ₂ x := by
  rcases hE with ⟨_, hadd, hleib, _⟩
  have hdiff_sm : IsSmoothExtSecAt d M N f k (σ₁ - σ₂) x := fun s hs => by
    simpa only [Pi.sub_apply, map_sub, LinearMap.sub_apply] using (hσ₁ s hs).sub (hσ₂ s hs)
  obtain ⟨χ, hχ_sub, _⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, Euc d)) heq).mem_iff.mp Filter.univ_mem
  let φ : M → ℝ := fun z => 1 - χ z
  have hφ : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ x := contMDiffAt_const.sub χ.contMDiffAt
  have hφ_eq : (fun z => φ z • (σ₁ - σ₂) z) = σ₁ - σ₂ := funext fun z => by
    by_cases hz : z ∈ tsupport χ
    · have : σ₁ z = σ₂ z := hχ_sub hz
      simp [this]
    · simp [φ, image_eq_zero_of_notMem_tsupport hz]
  have hφx : φ x = 0 := by simp [φ]
  have hdφ : mvfderiv 𝓘(ℝ, Euc d) φ x = 0 := by
    have h0 : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := χ.eventuallyEq_one.mono fun z hz => by simp [φ, hz]
    exact h0.mfderiv_eq.trans (hasMFDerivAt_const (I := 𝓘(ℝ, Euc d)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) x).mfderiv
  have hzero : connExt (σ₁ - σ₂) x = 0 := by
    ext v
    have hl := hleib φ (σ₁ - σ₂) x hφ hdiff_sm v
    rw [hφ_eq, hφx, hdφ] at hl
    simpa using hl
  have hsplit : σ₁ = (σ₁ - σ₂) + σ₂ := funext fun z => by simp
  conv_lhs => rw [hsplit]
  rw [hadd _ _ x hdiff_sm hσ₂, hzero, zero_add]
lemma e_3d (d : ℕ) (M N : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] {f : M → N} {k : ℕ}
    {connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x)}
    {connExt : (∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x))}
    (hE : IsExtPowerConnection d M N f k connF connExt)
    {ι : Type*} (S : Finset ι) (g : ι → ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) (x : M)
    (hg : ∀ i ∈ S, IsSmoothExtSecAt d M N f k (g i) x) :
    connExt (fun z => ∑ i ∈ S, g i z) x = ∑ i ∈ S, connExt (g i) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : IsSmoothExtSecAt d M N f k 0 x := fun _ _ =>
      (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp)
    exact LinearMap.ext fun v => add_left_cancel (by
      have h1 := DFunLike.congr_fun (hE.2.1 0 0 x h0 h0) v
      rw [add_zero, LinearMap.add_apply] at h1
      exact h1.symm.trans (add_zero _).symm)
  | insert i S hi ih =>
    have hS : IsSmoothExtSecAt d M N f k (fun z => ∑ j ∈ S, g j z) x := fun s hs => by
      refine (ContMDiffAt.sum fun j hj => hg j (Finset.mem_insert_of_mem hj) s hs).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (e_19 k S (fun j => g j z) (ιMulti ℝ k (fun i => s i z))))
    have hfn : (fun z => ∑ j ∈ insert i S, g j z) = g i + (fun z => ∑ j ∈ S, g j z) := funext fun z => Finset.sum_insert hi
    rw [hfn, hE.2.1 _ _ x (hg i (Finset.mem_insert_self i S)) hS, ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]
lemma d_3e {k d : ℕ} {I I₀ : Fin k ↪o Fin d} (hne : I ≠ I₀) (τ : Perm (Fin k)) {idx : Fin k → Fin d} (hidx : idx = I₀ ∘ τ) : Matrix.det (Matrix.of fun i j : Fin k => if idx i = I j then (1 : ℝ) else 0) = 0 := by
  have hnot : ∃ j₀ : Fin k, I j₀ ∉ Finset.univ.image I₀ := by
    by_contra hall; push Not at hall
    have himg : Finset.univ.image I = Finset.univ.image I₀ := Finset.eq_of_subset_of_card_le
        (fun a ha => by rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩; exact hall j)
        (by rw [Finset.card_image_of_injective _ I.injective, Finset.card_image_of_injective _ I₀.injective])
    refine hne (o_5 (f := I) (g := I₀) ?_)
    ext a
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using Finset.ext_iff.mp himg a
  rcases hnot with ⟨j₀, hna⟩
  refine Matrix.det_eq_zero_of_column_eq_zero j₀ fun i => if_neg fun he => hna ?_
  rw [hidx] at he
  exact Finset.mem_image.mpr ⟨τ i, Finset.mem_univ _, he⟩
lemma e_3f {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V] (k : ℕ) (s : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ s) (c : ι → ℝ) (g : ι → ⋀[ℝ]^k V) (h0 : ∀ i ∈ s, i ≠ i₀ → c i = 0) : (∑ i ∈ s, c i • g i) = c i₀ • g i₀ :=
  Finset.sum_eq_single i₀ (fun i hi hne => by rw [h0 i hi hne, zero_smul]) (fun h => absurd hi₀ h)
lemma e_3g {V : Type*} [AddCommGroup V] [Module ℝ V] (k : ℕ) (u du : Fin k → V) (τ : Perm (Fin k)) : ((Perm.sign τ : ℤ) : ℝ) • (∑ j : Fin k, ιMulti ℝ k (update u j (du j))) = ∑ l : Fin k, ιMulti ℝ k (update (u ∘ τ) l (du (τ l))) := by
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv τ.symm _ _ fun j => ?_
  have hjl : j = τ (τ.symm j) := (Equiv.apply_symm_apply τ j).symm
  have hcomp : update (u ∘ τ) (τ.symm j) (du (τ (τ.symm j))) = update u j (du j) ∘ τ := by
    ext i
    by_cases hi : i = τ.symm j
    · subst hi; simp [← hjl]
    · have hne : τ i ≠ j := by rw [hjl]; exact τ.injective.ne hi
      simp [hi, hne]
  rw [hcomp, (ιMulti ℝ k).map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
lemma e_3h {d : ℕ} (k : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] (B dB : Fin d → V) (idx : Fin k → Fin d) (c : (Fin k ↪o Fin d) → ℝ) (hc : ∀ I : Fin k ↪o Fin d,
      c I = Matrix.det (Matrix.of fun i j : Fin k => if idx i = I j then (1 : ℝ) else 0)) :
    (∑ I : Fin k ↪o Fin d, c I •
      ∑ j : Fin k, ιMulti ℝ k (update (fun i => B (I i)) j (dB (I j)))) =
    ∑ j : Fin k, ιMulti ℝ k (update (fun i => B (idx i)) j (dB (idx j))) := by
  classical
  by_cases hinj : Injective idx
  · let S : Finset (Fin d) := Finset.univ.image idx
    have hcard : S.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let I₀ : Fin k ↪o Fin d := S.orderEmbOfFin hcard
    have hmem : ∀ i, ∃ j, I₀ j = idx i := fun i => by
      have : idx i ∈ Set.range I₀ := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem idx (Finset.mem_univ i)
      exact this
    choose τf hτf using hmem
    let τ : Perm (Fin k) := Equiv.ofBijective τf (Finite.injective_iff_bijective.mp fun i₁ i₂ he =>
        hinj ((hτf i₁).symm.trans ((congrArg I₀ he).trans (hτf i₂))))
    have hidx : idx = I₀ ∘ τ := funext fun i => (hτf i).symm
    have hσx : c I₀ = ((Perm.sign τ : ℤ) : ℝ) := by
      rw [hc I₀, hidx]
      have hperm : Matrix.det (Matrix.of fun i j : Fin k => if (I₀ ∘ τ) i = I₀ j then (1 : ℝ) else 0) = Matrix.det (Matrix.of fun i j : Fin k => if τ i = j then (1 : ℝ) else 0) := by
        congr 1; ext i j; simp [I₀.injective.eq_iff]
      have hsub : (Matrix.of fun i j : Fin k => if τ i = j then (1 : ℝ) else 0) = (1 : Matrix (Fin k) (Fin k) ℝ).submatrix τ id := by
        ext i j; simp [Matrix.one_apply]
      rw [hperm, hsub, Matrix.det_permute, Matrix.det_one, mul_one]
    have h0I : ∀ I ∈ (Finset.univ : Finset (Fin k ↪o Fin d)), I ≠ I₀ → c I = 0 :=
      fun I _ hne => (hc I).trans (d_3e hne τ hidx)
    have hsg := e_3f k Finset.univ I₀ (Finset.mem_univ I₀) c
      (fun I => ∑ j : Fin k, ιMulti ℝ k (update (fun i => B (I i)) j (dB (I j)))) h0I
    have h1 := e_3g k (fun j => B (I₀ j)) (fun j => dB (I₀ j)) τ
    have h2 : (∑ l : Fin k, ιMulti ℝ k (update ((fun j => B (I₀ j)) ∘ τ) l (dB (I₀ (τ l))))) =
        ∑ l : Fin k, ιMulti ℝ k (update (fun i => B (idx i)) l (dB (idx l))) :=
      Finset.sum_congr rfl fun l _ => by
        have ha : ((fun j => B (I₀ j)) ∘ τ) = fun i => B (idx i) := funext fun i => by rw [hidx]; rfl
        have hb : I₀ (τ l) = idx l := hτf l
        exact congrArg (ιMulti ℝ k) (by rw [ha, hb])
    exact hsg.trans ((congrArg (fun r : ℝ => r • _) hσx).trans (h1.trans h2))
  · simp only [Injective, not_forall] at hinj
    rcases hinj with ⟨p, q, hpq_eq, hpq_ne⟩
    have hlhs : (∑ I : Fin k ↪o Fin d, c I •
        ∑ j : Fin k, ιMulti ℝ k (update (fun i => B (I i)) j (dB (I j)))) = 0 :=
      Finset.sum_eq_zero fun I _ => by
        have hdet : c I = 0 := by
          rw [hc I]
          exact Matrix.det_zero_of_row_eq hpq_ne (funext fun j => by dsimp only [Matrix.of_apply]; rw [hpq_eq])
        rw [hdet, zero_smul]
    rw [hlhs]; symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hpq_ne, Finset.mem_univ q⟩),
      ← add_assoc]
    have hrest : (∑ j ∈ (Finset.univ.erase p).erase q, ιMulti ℝ k (update (fun i => B (idx i)) j (dB (idx j)))) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hjq : j ≠ q := (Finset.mem_erase.mp hj).1
        have hjp : j ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        exact (ιMulti ℝ k).map_eq_zero_of_eq _ (by simp [hjp.symm, hjq.symm, hpq_eq]) hpq_ne
    rw [hrest, add_zero]
    have hsw : update (fun i => B (idx i)) p (dB (idx p)) = update (fun i => B (idx i)) q (dB (idx q)) ∘ Equiv.swap p q := by
      ext i
      by_cases hip : i = p
      · subst hip; simp [hpq_eq]
      · by_cases hiq : i = q
        · subst hiq; simp [hip, hpq_ne, hpq_eq]
        · simp [hip, hiq, Equiv.swap_apply_of_ne_of_ne hip hiq]
    rw [hsw, (ιMulti ℝ k).map_perm, Perm.sign_swap hpq_ne]
    simp
lemma e_3i {d : ℕ} (k : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] (s : Fin k → V) (ds : Fin k → V) (B : Fin d → V) (dB : Fin d → V)
    (u0 : Fin k → Fin d → ℝ) (du0 : Fin k → Fin d → ℝ) (j : Fin k) (hs : ∀ i, s i = ∑ a : Fin d, u0 i a • B a)
    (hds : ds j = ∑ a : Fin d, (du0 j a • B a + u0 j a • dB a)) :
    (∑ idx : Fin k → Fin d, (∏ i ∈ Finset.univ.erase j, u0 i (idx i)) •
        ιMulti ℝ k (update (fun i => B (idx i)) j (du0 j (idx j) • B (idx j) + u0 j (idx j) • dB (idx j)))) =
    ιMulti ℝ k (update s j (ds j)) := by
  let c' : Fin k → Fin d → ℝ := fun i a => if i = j then 1 else u0 i a
  let vec : Fin k → Fin d → V := fun i a => if i = j then du0 j a • B a + u0 j a • dB a else B a
  have hup : update s j (ds j) = fun i => ∑ a : Fin d, c' i a • vec i a := by
    ext i
    by_cases hi : i = j
    · subst hi; simp [c', vec, hds]
    · simp only [update_of_ne hi, c', vec, if_neg hi]; exact hs i
  rw [hup]
  have hml := (ιMulti ℝ k).toMultilinearMap.map_sum_finset
    (fun i a => c' i a • vec i a) (fun _ => (Finset.univ : Finset (Fin d)))
  simp only [Fintype.piFinset_univ] at hml
  change _ = (ιMulti ℝ k).toMultilinearMap (fun i => ∑ a : Fin d, c' i a • vec i a)
  rw [hml]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [(ιMulti ℝ k).toMultilinearMap.map_smul_univ (fun i => c' i (idx i))]
  congr 1
  · rw [← Finset.mul_prod_erase Finset.univ (fun i => c' i (idx i)) (Finset.mem_univ j)]
    simp only [c', ↓reduceIte, one_mul]
    exact Finset.prod_congr rfl fun i hi => (if_neg (Finset.ne_of_mem_erase hi)).symm
  · change ιMulti ℝ k _ = ιMulti ℝ k _
    congr 1; ext i
    by_cases hi : i = j
    · subst hi; simp [vec]
    · simp [vec, hi]
lemma m_3j (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] {φ₁ φ₂ : M → ℝ} {x : M} (h : φ₁ =ᶠ[𝓝 x] φ₂) : mvfderiv 𝓘(ℝ, Euc d) φ₁ x = mvfderiv 𝓘(ℝ, Euc d) φ₂ x :=
  h.mfderiv_eq
lemma mvfderiv_finset_prod' (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] {ι : Type*} [DecidableEq ι] (S : Finset ι) (g : ι → M → ℝ) (x : M)
    (hg : ∀ i ∈ S, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (g i) x) (v : TangentSpace 𝓘(ℝ, Euc d) x) :
    mvfderiv 𝓘(ℝ, Euc d) (fun z => ∏ i ∈ S, g i z) x v =
      ∑ j ∈ S, (∏ i ∈ S.erase j, g i x) * mvfderiv 𝓘(ℝ, Euc d) (g j) x v := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : mvfderiv 𝓘(ℝ, Euc d) (fun _ : M => (1 : ℝ)) x v = 0 := DFunLike.congr_fun
        (hasMFDerivAt_const (I := 𝓘(ℝ, Euc d)) (I' := 𝓘(ℝ, ℝ)) (1 : ℝ) x).mfderiv v
    simpa only [Finset.prod_empty, Finset.sum_empty] using h0
  | insert j₀ S hj₀ ih =>
    have hfn : (fun z => ∏ i ∈ insert j₀ S, g i z) = fun z => g j₀ z * ∏ i ∈ S, g i z := funext fun z => Finset.prod_insert hj₀
    have hg0 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (g j₀) x :=
      (hg j₀ (Finset.mem_insert_self j₀ S)).mdifferentiableAt (by simp)
    have hS_cm : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => ∏ i ∈ S, g i z) x :=
      ContMDiffAt.prod fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hv := DFunLike.congr_fun (hg0.hasMFDerivAt.mul (hS_cm.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v
    change mvfderiv 𝓘(ℝ, Euc d) (fun z => g j₀ z * ∏ i ∈ S, g i z) x v =
      g j₀ x * mvfderiv 𝓘(ℝ, Euc d) (fun z => ∏ i ∈ S, g i z) x v +
      (∏ i ∈ S, g i x) * mvfderiv 𝓘(ℝ, Euc d) (g j₀) x v at hv
    rw [hfn, hv, ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hj₀, Finset.erase_insert hj₀, Finset.mul_sum, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      have hne : j ≠ j₀ := fun he => hj₀ (he ▸ hj)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (Finset.notMem_mono (Finset.erase_subset j S) hj₀)]
      ring
lemma p_3l (d : ℕ) (M N : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f)
    {connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type)}
    {connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x)}
    (hF : IsPullbackConnection d M N f connN connF) (sj : ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) (x : M)
    (hsj : IsSmoothPullbackVecAt d M N f sj x) (v : TangentSpace 𝓘(ℝ, Euc d) x) :
    connF sj x v = ∑ a : Fin d, (mvfderiv 𝓘(ℝ, Euc d) (fun z => inner ℝ (l_1x d N (f x) a (f z)) (sj z)) x v •
        l_1x d N (f x) a (f x) +
       inner ℝ (l_1x d N (f x) a (f x)) (sj x) •
        connF (fun z => l_1x d N (f x) a (f z)) x v) := by
  have hfx : f x ∈ (chartAt (Euc d) (f x)).source := mem_chart_source (Euc d) (f x)
  let B : Fin d → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z) := fun a z => l_1x d N (f x) a (f z)
  have hB : ∀ a, IsSmoothPullbackVecAt d M N f (B a) x := fun a => p_28 d M N hf ((l_1y d N (f x)).1 a hfx)
  let ua : Fin d → M → ℝ := fun a z => inner ℝ (B a z) (sj z)
  have hua : ∀ a, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (ua a) x := fun a => i_1s d M N f (hB a) hsj
  have hseq : ∀ᶠ z in 𝓝 x, sj z = ∑ a : Fin d, ua a z • B a z := by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
      ((chartAt (Euc d) (f x)).open_source.mem_nhds hfx)] with z hfz
    simpa only [ua, B, l_20] using ((l_1z d N (f x) hfz).sum_repr' (sj z)).symm
  have hterm_sm : ∀ a, IsSmoothPullbackVecAt d M N f (fun z => ua a z • B a z) x := fun a => by
    rw [i_27 d M N hf hfx]
    exact ((hua a).smul ((i_27 d M N hf hfx).mp (hB a))).congr_of_eventuallyEq (Eventually.of_forall fun z =>
        map_smul (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) (f x)) (f z)) _ _)
  have hsum_sm : IsSmoothPullbackVecAt d M N f (fun z => ∑ a : Fin d, ua a z • B a z) x := by
    rw [i_27 d M N hf hfx]
    have hcs : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ (fun z => ∑ a : Fin d,
          mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) (f x)) (f z) (ua a z • B a z)) x :=
      ContMDiffAt.sum fun a _ => (i_27 d M N hf hfx).mp (hterm_sm a)
    exact hcs.congr_of_eventuallyEq (Eventually.of_forall fun z =>
      map_sum (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) (f x)) (f z)) _ _)
  rw [DFunLike.congr_fun (p_3a d M N hf hF hsj hsum_sm hseq) v, DFunLike.congr_fun
      (p_3b d M N hf hF Finset.univ _ x fun a _ => hterm_sm a) v,
    LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun a _ => hF.2.2.1 (ua a) (B a) x (hua a) (hB a) v
lemma e_3m {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (u0 du0 : Fin k → ℝ) (b db : Fin k → V) : (∑ j : Fin k, (∏ i ∈ Finset.univ.erase j, u0 i) * du0 j) • ιMulti ℝ k b +
      (∏ i : Fin k, u0 i) • ∑ j : Fin k, ιMulti ℝ k (update b j (db j)) =
    ∑ j : Fin k, (∏ i ∈ Finset.univ.erase j, u0 i) •
      ιMulti ℝ k (update b j (du0 j • b j + u0 j • db j)) := by
  rw [Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(ιMulti ℝ k).map_update_add, (ιMulti ℝ k).map_update_smul, (ιMulti ℝ k).map_update_smul,
    update_eq_self, smul_add, smul_smul, smul_smul,
    ← Finset.mul_prod_erase Finset.univ u0 (Finset.mem_univ j), mul_comm (u0 j)]
lemma o_3n (d : ℕ) (M N : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f) (k : ℕ)
    {y₀ : N} {x : M} (hy₀ : f x ∈ (chartAt (Euc d) y₀).source) (idx : Fin k → Fin d) :
    IsSmoothExtSecAt d M N f k (fun z => ιMulti ℝ k (fun i => l_1x d N y₀ (idx i) (f z))) x := by
  rw [i_2b d M N hf hy₀]
  intro I
  refine (contMDiffAt_const (c := Matrix.det (Matrix.of fun i j : Fin k =>
      if idx j = I i then (1 : ℝ) else 0))).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
    ((chartAt (Euc d) y₀).open_source.mem_nhds hy₀)] with z hfz
  refine (extPowerInnerLinear_ιMulti k (fun i => l_1x d N y₀ (idx i) (f z)) (fun i => l_1x d N y₀ (I i) (f z))).trans ?_
  congr 1; ext i j
  exact orthonormal_iff_ite.mp ((l_1y d N y₀).2 hfz) (idx j) (I i)
lemma e_3o {ι W V : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V] (k : ℕ) (S : Finset ι) (L : ι → W →ₗ[ℝ] ⋀[ℝ]^k V) (v : W) : (∑ i ∈ S, L i) v = ∑ i ∈ S, L i v :=
  LinearMap.sum_apply S L v
lemma e_3p {ι₁ ι₂ V : Type*} [AddCommGroup V] [Module ℝ V] (k : ℕ) (S₁ : Finset ι₁) (S₂ : Finset ι₂) (F : ι₁ → ι₂ → ⋀[ℝ]^k V) : (∑ i ∈ S₁, ∑ j ∈ S₂, F i j) = ∑ j ∈ S₂, ∑ i ∈ S₁, F i j :=
  Finset.sum_comm
lemma e_3q (d : ℕ) (M N : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f) (k : ℕ)
    (connExt : (∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x)))
    (hcongr_loc : ∀ {σ₁ σ₂ : ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))} {x},
      (∀ᶠ z in 𝓝 x, σ₁ z = σ₂ z) → connExt σ₁ x = connExt σ₂ x)
    (hsum_loc : ∀ (S : Finset (Fin k → Fin d))
      (g : (Fin k → Fin d) → ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) (x : M),
      (∀ i ∈ S, IsSmoothExtSecAt d M N f k (g i) x) →
      connExt (fun z => ∑ i ∈ S, g i z) x = ∑ i ∈ S, connExt (g i) x)
    (s : Fin k → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) (x : M)
    (hs : ∀ i, IsSmoothPullbackVecAt d M N f (s i) x) (v : TangentSpace 𝓘(ℝ, Euc d) x) :
    connExt (fun z => ιMulti ℝ k (fun i => s i z)) x v = ∑ idx : Fin k → Fin d, connExt (fun z =>
          (∏ i : Fin k, inner ℝ (l_1x d N (f x) (idx i) (f z)) (s i z)) •
            ιMulti ℝ k (fun i => l_1x d N (f x) (idx i) (f z))) x v := by
  have hfx : f x ∈ (chartAt (Euc d) (f x)).source := mem_chart_source (Euc d) (f x)
  have hB : ∀ a, IsSmoothPullbackVecAt d M N f (fun z => l_1x d N (f x) a (f z)) x := fun a => p_28 d M N hf
      ((l_1y d N (f x)).1 a hfx)
  have hu : ∀ i a, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => inner ℝ (l_1x d N (f x) a (f z)) (s i z)) x :=
    fun i a => i_1s d M N f (hB a) (hs i)
  have heq : ∀ᶠ z in 𝓝 x, ιMulti ℝ k (fun i => s i z) = ∑ idx : Fin k → Fin d, (∏ i : Fin k, inner ℝ (l_1x d N (f x) (idx i) (f z)) (s i z)) • ιMulti ℝ k (fun i => l_1x d N (f x) (idx i) (f z)) := by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
      ((chartAt (Euc d) (f x)).open_source.mem_nhds hfx)] with z hfz
    have hexp : (fun i => s i z) = fun i => ∑ a : Fin d,
        inner ℝ (l_1x d N (f x) a (f z)) (s i z) • l_1x d N (f x) a (f z) :=
      funext fun i => by
        simpa only [l_20] using ((l_1z d N (f x) hfz).sum_repr' (s i z)).symm
    exact (congrArg (ιMulti ℝ k) hexp).trans (a_25 (ιMulti ℝ k) _ _)
  have hsm : ∀ idx : Fin k → Fin d, IsSmoothExtSecAt d M N f k
      (fun z => (∏ i : Fin k, inner ℝ (l_1x d N (f x) (idx i) (f z)) (s i z)) •
        ιMulti ℝ k (fun i => l_1x d N (f x) (idx i) (f z))) x :=
    fun idx r hr => ((ContMDiffAt.prod fun i _ => hu i (idx i)).mul
      (o_3n d M N hf k hfx idx r hr)).congr_of_eventuallyEq (Eventually.of_forall fun z => e_18 k _ _ _)
  exact (DFunLike.congr_fun (hcongr_loc heq) v).trans
    ((DFunLike.congr_fun (hsum_loc Finset.univ _ x fun idx _ => hsm idx) v).trans (e_3o k Finset.univ _ v))
lemma e_3r (d : ℕ) (M N : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f) (k : ℕ)
    {connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type)}
    {connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x)}
    (hF : IsPullbackConnection d M N f connN connF) (connExt : (∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x)))
    (hleib : ∀ (φ : M → ℝ) σ x, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ x → IsSmoothExtSecAt d M N f k σ x →
      ∀ v, connExt (fun z => φ z • σ z) x v = mvfderiv 𝓘(ℝ, Euc d) φ x v • σ x + φ x • connExt σ x v)
    (hcongr_loc : ∀ {σ₁ σ₂ : ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))} {x},
      (∀ᶠ z in 𝓝 x, σ₁ z = σ₂ z) → connExt σ₁ x = connExt σ₂ x)
    (hsum_loc : ∀ {ι : Type} (S : Finset ι) (g : ι → ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) (x : M),
      (∀ i ∈ S, IsSmoothExtSecAt d M N f k (g i) x) →
      connExt (fun z => ∑ i ∈ S, g i z) x = ∑ i ∈ S, connExt (g i) x)
    (hwedge_basis : ∀ x (idx : Fin k → Fin d) v, connExt (fun z => ιMulti ℝ k
        (fun i => l_1x d N (f x) (idx i) (f z))) x v =
      ∑ j : Fin k, ιMulti ℝ k (update (fun i => l_1x d N (f x) (idx i) (f x)) j
          (connF (fun z => l_1x d N (f x) (idx j) (f z)) x v)))
    (s : Fin k → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) (x : M)
    (hs : ∀ i, IsSmoothPullbackVecAt d M N f (s i) x) (v : TangentSpace 𝓘(ℝ, Euc d) x) :
    connExt (fun z => ιMulti ℝ k (fun i => s i z)) x v =
      ∑ i : Fin k, ιMulti ℝ k (update (fun j => s j x) i (connF (s i) x v)) := by
  have hfx : f x ∈ (chartAt (Euc d) (f x)).source := mem_chart_source (Euc d) (f x)
  let B : Fin d → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z) := fun a z => l_1x d N (f x) a (f z)
  have hB : ∀ a, IsSmoothPullbackVecAt d M N f (B a) x := fun a => p_28 d M N hf ((l_1y d N (f x)).1 a hfx)
  let u : Fin k → Fin d → M → ℝ := fun i a z => inner ℝ (B a z) (s i z)
  have hu : ∀ i a, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (u i a) x := fun i a => i_1s d M N f (hB a) (hs i)
  have hι_sm : ∀ idx : Fin k → Fin d, IsSmoothExtSecAt d M N f k (fun z => ιMulti ℝ k (fun i => B (idx i) z)) x :=
    fun idx => o_3n d M N hf k hfx idx
  have hprod_sm : ∀ idx : Fin k → Fin d, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => ∏ i : Fin k, u i (idx i) z) x :=
    fun idx => ContMDiffAt.prod fun i _ => hu i (idx i)
  have hprod_deriv : ∀ idx : Fin k → Fin d, mvfderiv 𝓘(ℝ, Euc d) (fun z => ∏ i : Fin k, u i (idx i) z) x v =
      ∑ j : Fin k, (∏ i ∈ Finset.univ.erase j, u i (idx i) x) * mvfderiv 𝓘(ℝ, Euc d) (u j (idx j)) x v :=
    fun idx => mvfderiv_finset_prod' d M Finset.univ (fun i => u i (idx i)) x (fun i _ => hu i (idx i)) v
  have hcf_s : ∀ j : Fin k, connF (s j) x v = ∑ a : Fin d, (mvfderiv 𝓘(ℝ, Euc d) (u j a) x v • B a x +
        u j a x • connF (B a) x v) :=
    fun j => p_3l d M N hf hF (s j) x (hs j) v
  have h1 : ∀ idx : Fin k → Fin d, connExt (fun z => (∏ i : Fin k, u i (idx i) z) •
        ιMulti ℝ k (fun i => B (idx i) z)) x v =
      ∑ j : Fin k, (∏ i ∈ Finset.univ.erase j, u i (idx i) x) •
        ιMulti ℝ k (update (fun i => B (idx i) x) j (mvfderiv 𝓘(ℝ, Euc d) (u j (idx j)) x v • B (idx j) x +
            u j (idx j) x • connF (B (idx j)) x v)) := fun idx =>
    (hleib _ _ x (hprod_sm idx) (hι_sm idx) v).trans ((congrArg₂ (fun r t => r • ιMulti ℝ k (fun i => B (idx i) x) +
          (∏ i : Fin k, u i (idx i) x) • t) (hprod_deriv idx) (hwedge_basis x idx v)).trans
        (e_3m (fun i => u i (idx i) x) (fun i => mvfderiv 𝓘(ℝ, Euc d) (u i (idx i)) x v)
          (fun i => B (idx i) x) (fun i => connF (B (idx i)) x v)))
  refine (e_3q d M N hf k connExt (fun h => hcongr_loc h) (fun S g x hg => hsum_loc S g x hg) s x hs v).trans
    ((Finset.sum_congr rfl fun idx _ => h1 idx).trans ((e_3p k Finset.univ Finset.univ _).trans ?_))
  refine Finset.sum_congr rfl fun j _ => e_3i k (fun i => s i x) (fun i => connF (s i) x v)
      (fun a => B a x) (fun a => connF (B a) x v)
      (fun i a => u i a x) (fun i a => mvfderiv 𝓘(ℝ, Euc d) (u i a) x v) j
      (fun i => by
        simpa only [u, B, l_20] using ((l_1z d N (f x) hfx).sum_repr' (s i x)).symm)
      (hcf_s j)
lemma e_3s {ι₁ ι₂ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (k : ℕ) (S₁ : Finset ι₁) (S₂ : Finset ι₂) (a b : ι₁ → ℝ) (e : ι₁ → ⋀[ℝ]^k V) (de : ι₁ → ι₂ → ⋀[ℝ]^k V) (u : ⋀[ℝ]^k V) :
    extPowerInnerLinear k (∑ I ∈ S₁, (a I • e I + b I • ∑ j ∈ S₂, de I j)) u =
      ∑ I ∈ S₁, (a I * extPowerInnerLinear k (e I) u + b I * ∑ j ∈ S₂, extPowerInnerLinear k (de I j) u) := by
  rw [e_19]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [e_y, map_add, map_smul, map_smul, map_sum, smul_eq_mul, smul_eq_mul, e_y k u (e I)]
  congr 2; exact Finset.sum_congr rfl fun j _ => e_y k u (de I j)
lemma e_3t (d : ℕ) (M N : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (f : M → N) (k : ℕ) (u v : Fin k → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) (x : M)
    (hu : ∀ i, IsSmoothPullbackVecAt d M N f (u i) x) (hv : ∀ i, IsSmoothPullbackVecAt d M N f (v i) x) :
    ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => extPowerInnerLinear k (ιMulti ℝ k (fun i => u i z))
        (ιMulti ℝ k (fun i => v i z))) x :=
  (c_1q fun i j => i_1s d M N f (hu j) (hv i)).congr_of_eventuallyEq (Eventually.of_forall fun z =>
      extPowerInnerLinear_ιMulti k (fun i => u i z) (fun i => v i z))
lemma m_3u (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] {ι : Type} (S : Finset ι) (φ₁ φ₂ : M → ℝ) (p q a : ι → M → ℝ) (z : M)
    (he₁ : φ₁ =ᶠ[𝓝 z] fun w => ∑ i ∈ S, p i w * a i w) (he₂ : φ₂ =ᶠ[𝓝 z] fun w => ∑ i ∈ S, q i w * a i w)
    (hp : ∀ i ∈ S, MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (p i) z)
    (hq : ∀ i ∈ S, MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (q i) z)
    (ha : ∀ i ∈ S, MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (a i) z) (hval : ∀ i ∈ S, p i z = q i z)
    (hd : ∀ i ∈ S, mvfderiv 𝓘(ℝ, Euc d) (p i) z = mvfderiv 𝓘(ℝ, Euc d) (q i) z) :
    mvfderiv 𝓘(ℝ, Euc d) φ₁ z = mvfderiv 𝓘(ℝ, Euc d) φ₂ z ∧ φ₁ z = φ₂ z := by
  have h1 : HasMFDerivAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (∑ i ∈ S, fun w => p i w * a i w) z _ :=
    HasMFDerivAt.sum fun i hi => (hp i hi).hasMFDerivAt.mul (ha i hi).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (∑ i ∈ S, fun w => q i w * a i w) z _ :=
    HasMFDerivAt.sum fun i hi => (hq i hi).hasMFDerivAt.mul (ha i hi).hasMFDerivAt
  have hf1 : (fun w => ∑ i ∈ S, p i w * a i w) = ∑ i ∈ S, fun w => p i w * a i w :=
    funext fun w => (Finset.sum_apply w S (fun i w => p i w * a i w)).symm
  have hf2 : (fun w => ∑ i ∈ S, q i w * a i w) = ∑ i ∈ S, fun w => q i w * a i w :=
    funext fun w => (Finset.sum_apply w S (fun i w => q i w * a i w)).symm
  have hmd1 : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) φ₁ z = _ := he₁.mfderiv_eq.trans (hf1 ▸ h1.mfderiv)
  have hmd2 : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) φ₂ z = _ := he₂.mfderiv_eq.trans (hf2 ▸ h2.mfderiv)
  refine ⟨hmd1.trans ((Finset.sum_congr rfl fun i hi => ?_).trans hmd2.symm),
    he₁.self_of_nhds.trans ((Finset.sum_congr rfl fun i hi => by rw [hval i hi]).trans
      he₂.self_of_nhds.symm)⟩
  have hdi : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (p i) z = mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (q i) z := hd i hi
  rw [hval i hi, hdi]
noncomputable def e_3v (d : ℕ) (M N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] (f : M → N) (k : ℕ) (y₀ : N) (I : Fin k ↪o Fin d)
    (σ : ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) (z : M) : ℝ :=
  extPowerInnerLinear k (σ z) (ιMulti ℝ k (fun i => l_1x d N y₀ (I i) (f z)))
noncomputable def e_3w {k : ℕ} {W V : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup V] [Module ℝ V] (b : Fin k → V) (j : Fin k) (L : W →ₗ[ℝ] V) :
    W →ₗ[ℝ] ⋀[ℝ]^k V where
  toFun v := ιMulti ℝ k (update b j (L v))
  map_add' v₁ v₂ := by rw [map_add, (ιMulti ℝ k).map_update_add]
  map_smul' r v := by rw [map_smul, (ιMulti ℝ k).map_update_smul, RingHom.id_apply]
noncomputable def e_3x (d : ℕ) (M N : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (f : M → N) (k : ℕ) (connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x))
    (y₀ : N) (σ : ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) (x : M) :
    TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x)) :=
  ∑ I : Fin k ↪o Fin d, ((mvfderiv 𝓘(ℝ, Euc d) (e_3v d M N f k y₀ I σ) x).toLinearMap.smulRight
      (ιMulti ℝ k (fun i => l_1x d N y₀ (I i) (f x))) +
     e_3v d M N f k y₀ I σ x •
      ∑ j : Fin k, e_3w (fun i => l_1x d N y₀ (I i) (f x)) j (connF (fun z => l_1x d N y₀ (I j) (f z)) x))
lemma e_3y (d : ℕ) (M N : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (f : M → N) (k : ℕ) (connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x))
    (y₀ : N) (σ : ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) (x : M) (v : TangentSpace 𝓘(ℝ, Euc d) x) :
    e_3x d M N f k connF y₀ σ x v = ∑ I : Fin k ↪o Fin d, (mvfderiv 𝓘(ℝ, Euc d) (e_3v d M N f k y₀ I σ) x v •
          ιMulti ℝ k (fun i => l_1x d N y₀ (I i) (f x)) +
         e_3v d M N f k y₀ I σ x • ∑ j : Fin k, ιMulti ℝ k (update (fun i => l_1x d N y₀ (I i) (f x)) j
            (connF (fun z => l_1x d N y₀ (I j) (f z)) x v))) := by
  dsimp only [e_3x]
  rw [e_3o]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, e_3o]; rfl
lemma e_3z (d : ℕ) (M N : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f) (k : ℕ)
    (connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x))
    (x z : M) (hfz : f z ∈ (chartAt (Euc d) (f x)).source) (σ : ∀ w : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f w)))
    (hmd : ∀ I : Fin k ↪o Fin d, MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (e_3v d M N f k (f x) I σ) z)
    (ψ : (Fin k ↪o Fin d) → M → ℝ) (hψ_sm : ∀ I, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (ψ I) z)
    (hψ_val : ∀ I, ψ I z = e_3v d M N f k (f x) I σ z) (hψ_d : ∀ I, mvfderiv 𝓘(ℝ, Euc d) (ψ I) z =
      mvfderiv 𝓘(ℝ, Euc d) (e_3v d M N f k (f x) I σ) z)
    (v : TangentSpace 𝓘(ℝ, Euc d) z) :
    e_3x d M N f k connF (f z) (fun w => ∑ I : Fin k ↪o Fin d, ψ I w •
        ιMulti ℝ k (fun i => l_1x d N (f x) (I i) (f w))) z v =
    e_3x d M N f k connF (f z) σ z v := by
  have hfz0 : f z ∈ (chartAt (Euc d) (f z)).source := mem_chart_source (Euc d) (f z)
  let bI : (Fin k ↪o Fin d) → ∀ w : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f w)) :=
    fun I w => ιMulti ℝ k (fun i => l_1x d N (f x) (I i) (f w))
  let bZ : (Fin k ↪o Fin d) → ∀ w : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f w)) :=
    fun L w => ιMulti ℝ k (fun i => l_1x d N (f z) (L i) (f w))
  let A : (Fin k ↪o Fin d) → (Fin k ↪o Fin d) → M → ℝ := fun I L w =>
    extPowerInnerLinear k (bI I w) (bZ L w)
  have hA_md : ∀ I L, MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (A I L) z := fun I L =>
    (e_3t d M N f k (fun i w => l_1x d N (f x) (I i) (f w)) (fun i w => l_1x d N (f z) (L i) (f w)) z
      (fun i => p_28 d M N hf ((l_1y d N (f x)).1 (I i) hfz))
      (fun i => p_28 d M N hf ((l_1y d N (f z)).1 (L i) hfz0))).mdifferentiableAt (by simp)
  have hjet : ∀ L : Fin k ↪o Fin d, mvfderiv 𝓘(ℝ, Euc d) (e_3v d M N f k (f z) L (fun w => ∑ I, ψ I w • bI I w)) z =
      mvfderiv 𝓘(ℝ, Euc d) (e_3v d M N f k (f z) L σ) z ∧
      e_3v d M N f k (f z) L (fun w => ∑ I, ψ I w • bI I w) z =
      e_3v d M N f k (f z) L σ z := fun L =>
    m_3u d M Finset.univ _ _ ψ (fun I => e_3v d M N f k (f x) I σ) (fun I => A I L) z (Eventually.of_forall fun w =>
        (e_19 k Finset.univ (fun I => ψ I w • bI I w) (bZ L w)).trans (Finset.sum_congr rfl fun I _ => e_18 k _ _ _))
      (by
        filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
          ((chartAt (Euc d) (f x)).open_source.mem_nhds hfz)] with w hfw
        have hb_eq : ∀ K : Fin k ↪o Fin d, ιMulti ℝ k (l_1z d N (f x) hfw ∘ K) = bI K w := fun K =>
          congrArg (ιMulti ℝ k) (funext fun i => l_20 d N (f x) hfw (K i))
        have hex : σ w = ∑ I : Fin k ↪o Fin d, e_3v d M N f k (f x) I σ w • bI I w :=
          (e_z (l_1z d N (f x) hfw) k (σ w)).trans (Finset.sum_congr rfl fun I _ => by rw [hb_eq I]; rfl)
        exact (congrArg (fun t => extPowerInnerLinear k t (bZ L w)) hex).trans ((e_19 k Finset.univ _ (bZ L w)).trans
            (Finset.sum_congr rfl fun I _ => e_18 k _ _ _)))
      (fun I _ => (hψ_sm I).mdifferentiableAt (by simp))
      (fun I _ => hmd I) (fun I _ => hA_md I L) (fun I _ => hψ_val I) (fun I _ => hψ_d I)
  rw [e_3y, e_3y]
  exact Finset.sum_congr rfl fun L _ => by rw [(hjet L).1, (hjet L).2]
lemma e_40 (d : ℕ) (M N : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f) (k : ℕ) {connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type)} {connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) → ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x)} (hF : IsPullbackConnection d M N f connN connF) (hchart_indep : ∀ y₀ σ z, f z ∈ (chartAt (Euc d) y₀).source → IsSmoothExtSecAt d M N f k σ z → e_3x d M N f k connF (f z) σ z = e_3x d M N f k connF y₀ σ z) (σ : ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) (x : M) (X : ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z) (hσ : IsSmoothExtSecAt d M N f k σ x) (hX : IsSmoothVecAt d M X x) :
    IsSmoothExtSecAt d M N f k (fun z => e_3x d M N f k connF (f z) σ z (X z)) x := by
  have hfx : f x ∈ (chartAt (Euc d) (f x)).source := mem_chart_source (Euc d) (f x)
  rw [i_2b d M N hf hfx]; intro J
  have hc : ∀ I, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (e_3v d M N f k (f x) I σ) x := (i_2b d M N hf hfx).mp hσ
  have hB : ∀ a, IsSmoothPullbackVecAt d M N f (fun z => l_1x d N (f x) a (f z)) x :=
    fun a => p_28 d M N hf ((l_1y d N (f x)).1 a hfx)
  let uJ := fun z => ιMulti ℝ k (fun i => l_1x d N (f x) (J i) (f z))
  have hpair1 : ∀ I : Fin k ↪o Fin d, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞
      (fun z => extPowerInnerLinear k (ιMulti ℝ k (fun i => l_1x d N (f x) (I i) (f z))) (uJ z)) x :=
    fun I => e_3t d M N f k _ _ x (fun i => hB (I i)) (fun i => hB (J i))
  have hpair2 : ∀ (I : Fin k ↪o Fin d) (j : Fin k), ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞
      (fun z => extPowerInnerLinear k (ιMulti ℝ k (update (fun i => l_1x d N (f x) (I i) (f z)) j
        (connF (fun w => l_1x d N (f x) (I j) (f w)) z (X z)))) (uJ z)) x :=
    fun I j => e_3t d M N f k (fun l z => update (fun i => l_1x d N (f x) (I i) (f z)) j
        (connF (fun w => l_1x d N (f x) (I j) (f w)) z (X z)) l) (fun i z => l_1x d N (f x) (J i) (f z)) x
      (fun l => by
        by_cases hl : l = j
        · subst hl; exact (hF.1 _ x X (hB (I l)) hX).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp)
        · exact (hB (I l)).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [hl]))
      (fun i => hB (J i))
  have hloc : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => ∑ I : Fin k ↪o Fin d,
      (mvfderiv 𝓘(ℝ, Euc d) (e_3v d M N f k (f x) I σ) z (X z) *
        extPowerInnerLinear k (ιMulti ℝ k (fun i => l_1x d N (f x) (I i) (f z))) (uJ z) +
       e_3v d M N f k (f x) I σ z * ∑ j : Fin k, extPowerInnerLinear k (ιMulti ℝ k
        (update (fun i => l_1x d N (f x) (I i) (f z)) j
          (connF (fun w => l_1x d N (f x) (I j) (f w)) z (X z)))) (uJ z))) x :=
    ContMDiffAt.sum fun I _ => ((m_2x d M (hc I) hX).mul (hpair1 I)).add
      ((hc I).mul (ContMDiffAt.sum fun j _ => hpair2 I j))
  refine hloc.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds ((chartAt (Euc d) (f x)).open_source.mem_nhds hfx),
    eventually_all.mpr fun I => e_36 d M (hc I)] with z hfz hmd
  choose ψ hψ_sm hψ_val hψ_d using fun I => e_37 d M _ z (hmd I)
  let bI : (Fin k ↪o Fin d) → ∀ w : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f w)) :=
    fun I w => ιMulti ℝ k (fun i => l_1x d N (f x) (I i) (f w))
  let σ' : ∀ w : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f w)) := fun w => ∑ I : Fin k ↪o Fin d, ψ I w • bI I w
  have hcs' : ∀ I : Fin k ↪o Fin d, e_3v d M N f k (f x) I σ' =ᶠ[𝓝 z] ψ I := fun I => by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
      ((chartAt (Euc d) (f x)).open_source.mem_nhds hfz)] with w hfw
    have hb_eq : ∀ K : Fin k ↪o Fin d, ιMulti ℝ k (l_1z d N (f x) hfw ∘ K) = bI K w :=
      fun K => congrArg (ιMulti ℝ k) (funext fun i => l_20 d N (f x) hfw (K i))
    have horth : ∀ L : Fin k ↪o Fin d, extPowerInnerLinear k (bI L w) (bI I w) = if L = I then 1 else 0 := fun L => by
      rw [← hb_eq L, ← hb_eq I]; exact e_w (l_1z d N (f x) hfw) k L I
    refine ((e_19 k Finset.univ (fun L => ψ L w • bI L w) (bI I w)).trans
      (Finset.sum_congr rfl fun L _ => e_18 k _ _ _)).trans ?_
    simp [horth]
  have hσ'_sm : IsSmoothExtSecAt d M N f k σ' z :=
    (i_2b d M N hf hfz).mpr fun I => (hψ_sm I).congr_of_eventuallyEq (hcs' I)
  have hcex : e_3x d M N f k connF (f x) σ' z (X z) = e_3x d M N f k connF (f x) σ z (X z) := by
    rw [e_3y, e_3y]; refine Finset.sum_congr rfl fun I _ => ?_
    rw [m_3j d M (hcs' I), hψ_d I, (hcs' I).self_of_nhds, hψ_val I]
  have hconn_eq : e_3x d M N f k connF (f z) σ z (X z) = e_3x d M N f k connF (f x) σ z (X z) :=
    (e_3z d M N hf k connF x z hfz σ hmd ψ hψ_sm hψ_val hψ_d (X z)).symm.trans
      ((congrArg (fun L => L (X z)) (hchart_indep (f x) σ' z hfz hσ'_sm)).trans hcex)
  exact (congrArg (fun t => extPowerInnerLinear k t (uJ z))
    (hconn_eq.trans (e_3y d M N f k connF (f x) σ z (X z)))).trans
    (e_3s k Finset.univ Finset.univ _ _ _ _ (uJ z))
lemma e_41 (d : ℕ) (M N : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f) (k : ℕ)
    (connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x))
    (coeff : N → (Fin k ↪o Fin d) → (∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) → M → ℝ)
    (hcoeff : ∀ y₀ I σ z, coeff y₀ I σ z = extPowerInnerLinear k (σ z) (ιMulti ℝ k (fun i => l_1x d N y₀ (I i) (f z))))
    (ceLoc : N → (∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) →
      ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z →ₗ[ℝ] ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z)))
    (ceLoc_apply : ∀ y₀ σ z v, ceLoc y₀ σ z v = ∑ I : Fin k ↪o Fin d, (mvfderiv 𝓘(ℝ, Euc d) (coeff y₀ I σ) z v •
          ιMulti ℝ k (fun i => l_1x d N y₀ (I i) (f z)) +
         coeff y₀ I σ z • ∑ j : Fin k, ιMulti ℝ k
          (update (fun i => l_1x d N y₀ (I i) (f z)) j (connF (fun w => l_1x d N y₀ (I j) (f w)) z v))))
    (connExt : (∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x)))
    (hleib : ∀ (φ : M → ℝ) σ x, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ x → IsSmoothExtSecAt d M N f k σ x →
      ∀ v, connExt (fun z => φ z • σ z) x v = mvfderiv 𝓘(ℝ, Euc d) φ x v • σ x + φ x • connExt σ x v)
    (hcongr_loc : ∀ {σ₁ σ₂ : ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))} {x},
      (∀ᶠ z in 𝓝 x, σ₁ z = σ₂ z) → connExt σ₁ x = connExt σ₂ x)
    (hsum_loc : ∀ (S : Finset (Fin k ↪o Fin d))
      (g : (Fin k ↪o Fin d) → ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) (x : M),
      (∀ i ∈ S, IsSmoothExtSecAt d M N f k (g i) x) →
      connExt (fun z => ∑ i ∈ S, g i z) x = ∑ i ∈ S, connExt (g i) x)
    (hwedge : ∀ (s : Fin k → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) x, (∀ i, IsSmoothPullbackVecAt d M N f (s i) x) →
      ∀ v, connExt (fun z => ιMulti ℝ k (fun i => s i z)) x v =
        ∑ i : Fin k, ιMulti ℝ k (update (fun j => s j x) i (connF (s i) x v)))
    (y₀ : N) (σ : ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) (z : M)
    (hfz : f z ∈ (chartAt (Euc d) y₀).source) (hσ : IsSmoothExtSecAt d M N f k σ z) :
    connExt σ z = ceLoc y₀ σ z := by
  have hc : ∀ I, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (coeff y₀ I σ) z := fun I =>
    (((i_2b d M N hf hfz).mp hσ) I).congr_of_eventuallyEq (Eventually.of_forall fun w => hcoeff y₀ I σ w)
  have hB : ∀ a, IsSmoothPullbackVecAt d M N f (fun w => l_1x d N y₀ a (f w)) z := fun a => p_28 d M N hf
      ((l_1y d N y₀).1 a hfz)
  have hι : ∀ I : Fin k ↪o Fin d, IsSmoothExtSecAt d M N f k
      (fun w => ιMulti ℝ k (fun i => l_1x d N y₀ (I i) (f w))) z :=
    fun I => o_3n d M N hf k hfz I
  let bI : (Fin k ↪o Fin d) → ∀ w : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f w)) :=
    fun I w => ιMulti ℝ k (fun i => l_1x d N y₀ (I i) (f w))
  have heq : ∀ᶠ w in 𝓝 z, σ w = ∑ I : Fin k ↪o Fin d, coeff y₀ I σ w • bI I w := by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
      ((chartAt (Euc d) y₀).open_source.mem_nhds hfz)] with w hfw
    have hb_eq : ∀ K : Fin k ↪o Fin d, ιMulti ℝ k (l_1z d N y₀ hfw ∘ K) = bI K w := fun K =>
      congrArg (ιMulti ℝ k) (funext fun i => l_20 d N y₀ hfw (K i))
    exact (e_z (l_1z d N y₀ hfw) k (σ w)).trans (Finset.sum_congr rfl fun I _ => by rw [hb_eq I, ← hcoeff y₀ I σ w])
  have hsm_I : ∀ I : Fin k ↪o Fin d, IsSmoothExtSecAt d M N f k (fun w => coeff y₀ I σ w • bI I w) z := fun I r hr =>
    ((hc I).mul (hι I r hr)).congr_of_eventuallyEq (Eventually.of_forall fun w => e_18 k _ _ _)
  refine (hcongr_loc heq).trans ((hsum_loc Finset.univ _ z fun I _ => hsm_I I).trans ?_)
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.sum_apply, ceLoc_apply]
  exact Finset.sum_congr rfl fun I _ => (hleib _ _ z (hc I) (hι I) v).trans
      (congrArg (fun t => _ + coeff y₀ I σ z • t) (hwedge _ z (fun i => hB (I i)) v))
lemma e_42a (d : ℕ) (M N : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f) (k : ℕ) (connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) → ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x)) (x : M) (idx : Fin k → Fin d) (v : TangentSpace 𝓘(ℝ, Euc d) x) : e_3x d M N f k connF (f x) (fun z => ιMulti ℝ k (fun i => l_1x d N (f x) (idx i) (f z))) x v = ∑ j : Fin k, ιMulti ℝ k (update (fun i => l_1x d N (f x) (idx i) (f x)) j (connF (fun z => l_1x d N (f x) (idx j) (f z)) x v)) := by
  have hfx : f x ∈ (chartAt (Euc d) (f x)).source := mem_chart_source (Euc d) (f x)
  let σ := fun z => ιMulti ℝ k (fun i => l_1x d N (f x) (idx i) (f z))
  have hc_const : ∀ I, e_3v d M N f k (f x) I σ =ᶠ[𝓝 x] fun _ => Matrix.det (fun i j : Fin k => if idx i = I j then (1 : ℝ) else 0) := fun I => by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds ((chartAt (Euc d) (f x)).open_source.mem_nhds hfx)] with z hfz
    dsimp only [e_3v, σ]; rw [extPowerInnerLinear_ιMulti, ← Matrix.det_transpose]; congr 1; ext i j
    dsimp only [Matrix.transpose_apply, Matrix.of_apply]
    exact orthonormal_iff_ite.mp ((l_1y d N (f x)).2 hfz) (idx i) (I j)
  have hd0 : ∀ I, mvfderiv 𝓘(ℝ, Euc d) (e_3v d M N f k (f x) I σ) x v = 0 := fun I =>
    DFunLike.congr_fun ((hc_const I).mfderiv_eq.trans (hasMFDerivAt_const (I := 𝓘(ℝ, Euc d)) (I' := 𝓘(ℝ, ℝ)) _ x).mfderiv) v
  change e_3x d M N f k connF (f x) σ x v = _
  rw [e_3y]; simp only [hd0, zero_smul, zero_add]
  exact e_3h k (fun a => l_1x d N (f x) a (f x)) (fun a => connF (fun z => l_1x d N (f x) a (f z)) x v) idx (fun I => e_3v d M N f k (f x) I σ x) (fun I => (hc_const I).self_of_nhds)
lemma e_42 (d : ℕ) (M N : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f) (k : ℕ)
    {connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type)}
    {connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x)}
    (hF : IsPullbackConnection d M N f connN connF) :
    ∃ connExt : (∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) →
        ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x)),
      IsExtPowerConnection d M N f k connF connExt := by
  classical
  have ceLoc_apply := e_3y d M N f k connF
  let connExt := fun σ x => e_3x d M N f k connF (f x) σ x
  have hadd : ∀ σ₁ σ₂ x, IsSmoothExtSecAt d M N f k σ₁ x → IsSmoothExtSecAt d M N f k σ₂ x → connExt (σ₁ + σ₂) x = connExt σ₁ x + connExt σ₂ x := by
    intro σ₁ σ₂ x h1 h2
    have hfx : f x ∈ (chartAt (Euc d) (f x)).source := mem_chart_source (Euc d) (f x)
    have hc1 := (i_2b d M N hf hfx).mp h1
    have hc2 := (i_2b d M N hf hfx).mp h2
    refine LinearMap.ext fun v => ?_
    have hd : ∀ I, mvfderiv 𝓘(ℝ, Euc d) (e_3v d M N f k (f x) I (σ₁ + σ₂)) x v = mvfderiv 𝓘(ℝ, Euc d) (e_3v d M N f k (f x) I σ₁) x v + mvfderiv 𝓘(ℝ, Euc d) (e_3v d M N f k (f x) I σ₂) x v := fun I => by
      have hfn : e_3v d M N f k (f x) I (σ₁ + σ₂) = e_3v d M N f k (f x) I σ₁ + e_3v d M N f k (f x) I σ₂ :=
        funext fun z => e_17 k _ _ _
      rw [hfn]
      exact DFunLike.congr_fun (mfderiv_add ((hc1 I).mdifferentiableAt (by simp))
        ((hc2 I).mdifferentiableAt (by simp))) v
    have hcz : ∀ I, e_3v d M N f k (f x) I (σ₁ + σ₂) x = e_3v d M N f k (f x) I σ₁ x + e_3v d M N f k (f x) I σ₂ x :=
      fun I => e_17 k _ _ _
    change e_3x d M N f k connF (f x) (σ₁ + σ₂) x v = e_3x d M N f k connF (f x) σ₁ x v + e_3x d M N f k connF (f x) σ₂ x v
    simp only [ceLoc_apply, hd, hcz, add_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun I _ => by abel
  have hleib : ∀ (φ : M → ℝ) σ x, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ x → IsSmoothExtSecAt d M N f k σ x → ∀ v, connExt (fun z => φ z • σ z) x v = (mvfderiv 𝓘(ℝ, Euc d) φ x v) • σ x + φ x • connExt σ x v := by
    intro φ σ x hφ hσ v
    have hfx : f x ∈ (chartAt (Euc d) (f x)).source := mem_chart_source (Euc d) (f x)
    have hc := (i_2b d M N hf hfx).mp hσ
    have hd : ∀ I, mvfderiv 𝓘(ℝ, Euc d) (e_3v d M N f k (f x) I (fun z => φ z • σ z)) x v = φ x * mvfderiv 𝓘(ℝ, Euc d) (e_3v d M N f k (f x) I σ) x v + mvfderiv 𝓘(ℝ, Euc d) φ x v * e_3v d M N f k (f x) I σ x := fun I => by
      have hfn : e_3v d M N f k (f x) I (fun z => φ z • σ z) = fun z => φ z * e_3v d M N f k (f x) I σ z :=
        funext fun z => e_18 k _ _ _
      rw [hfn]
      exact m_2p d M (hφ.mdifferentiableAt (by simp)) ((hc I).mdifferentiableAt (by simp)) v
    have hcz : ∀ I, e_3v d M N f k (f x) I (fun z => φ z • σ z) x = φ x * e_3v d M N f k (f x) I σ x :=
      fun I => e_18 k _ _ _
    have hσx : mvfderiv 𝓘(ℝ, Euc d) φ x v • σ x = ∑ I : Fin k ↪o Fin d, (mvfderiv 𝓘(ℝ, Euc d) φ x v * e_3v d M N f k (f x) I σ x) • ιMulti ℝ k (fun i => l_1x d N (f x) (I i) (f x)) := by
      conv_lhs => rw [e_z (l_1z d N (f x) hfx) k (σ x)]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun I _ => by
        simp only [smul_smul, e_3v, Function.comp_def, l_20]
    rw [hσx]
    simp only [connExt, ceLoc_apply, hd, hcz, add_smul, Finset.smul_sum, smul_add, smul_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun I _ => by abel
  have hcongr_loc : ∀ {σ₁ σ₂ x}, (∀ᶠ z in 𝓝 x, σ₁ z = σ₂ z) → connExt σ₁ x = connExt σ₂ x := by
    intro σ₁ σ₂ x heq
    refine LinearMap.ext fun v => ?_
    have hd : ∀ I, mvfderiv 𝓘(ℝ, Euc d) (e_3v d M N f k (f x) I σ₁) x v = mvfderiv 𝓘(ℝ, Euc d) (e_3v d M N f k (f x) I σ₂) x v := fun I => by
      have hce : e_3v d M N f k (f x) I σ₁ =ᶠ[𝓝 x] e_3v d M N f k (f x) I σ₂ := heq.mono fun z hz =>
          congrArg (fun u => extPowerInnerLinear k u (ιMulti ℝ k (fun i => l_1x d N (f x) (I i) (f z)))) hz
      exact DFunLike.congr_fun hce.mfderiv_eq v
    have hx : σ₁ x = σ₂ x := heq.self_of_nhds
    simp only [connExt, ceLoc_apply, hd]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hcx : e_3v d M N f k (f x) I σ₁ x = e_3v d M N f k (f x) I σ₂ x :=
      congrArg (fun u => extPowerInnerLinear k u (ιMulti ℝ k (fun i => l_1x d N (f x) (I i) (f x)))) hx
    rw [hcx]
  have hsum_loc : ∀ {ι : Type} (S : Finset ι) (g : ι → ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) x, (∀ i ∈ S, IsSmoothExtSecAt d M N f k (g i) x) → connExt (fun z => ∑ i ∈ S, g i z) x = ∑ i ∈ S, connExt (g i) x := by
    intro ι S g x hg
    induction S using Finset.induction_on with
    | empty =>
      have h0 : IsSmoothExtSecAt d M N f k 0 x := fun _ _ => (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => by simp)
      exact LinearMap.ext fun v => add_left_cancel (by
        have h1 := DFunLike.congr_fun (hadd 0 0 x h0 h0) v
        rw [add_zero, LinearMap.add_apply] at h1
        exact h1.symm.trans (add_zero _).symm)
    | insert i S hi ih =>
      have hS : IsSmoothExtSecAt d M N f k (fun z => ∑ j ∈ S, g j z) x := fun s hs => (ContMDiffAt.sum fun j hj =>
          hg j (Finset.mem_insert_of_mem hj) s hs).congr_of_eventuallyEq
          (Eventually.of_forall fun z => (e_19 k S (fun j => g j z) (ιMulti ℝ k (fun i => s i z))))
      have hfn : (fun z => ∑ j ∈ insert i S, g j z) = g i + (fun z => ∑ j ∈ S, g j z) := funext fun z => Finset.sum_insert hi
      have h1 := hadd (g i) (fun z => ∑ j ∈ S, g j z) x (hg i (Finset.mem_insert_self i S)) hS
      have h2 := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
      exact (congrArg (fun σ => connExt σ x) hfn).trans
        (h1.trans ((congrArg (connExt (g i) x + ·) h2).trans (Finset.sum_insert hi).symm))
  have hwedge_basis := e_42a d M N hf k connF
  have hwedge : ∀ (s : Fin k → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) x,
      (∀ i, IsSmoothPullbackVecAt d M N f (s i) x) →
      ∀ v, connExt (fun z => ιMulti ℝ k (fun i => s i z)) x v = ∑ i : Fin k, ιMulti ℝ k
          (update (fun j => s j x) i (connF (s i) x v)) :=
    e_3r d M N hf k hF connExt hleib (fun h => hcongr_loc h) (fun S g x hg => hsum_loc S g x hg) hwedge_basis
  have hchart_indep : ∀ y₀ σ z, f z ∈ (chartAt (Euc d) y₀).source →
      IsSmoothExtSecAt d M N f k σ z → connExt σ z = e_3x d M N f k connF y₀ σ z :=
    e_41 d M N hf k connF (e_3v d M N f k) (fun _ _ _ _ => rfl) (e_3x d M N f k connF) ceLoc_apply
      connExt hleib (fun h => hcongr_loc h) (fun S g x hg => hsum_loc S g x hg) hwedge
  exact ⟨connExt, e_40 d M N hf k hF hchart_indep, hadd, hleib, hwedge⟩
lemma e_43 {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (k : ℕ) (s : Finset ι) (c : ι → ℝ) (g : ι → ⋀[ℝ]^k V) (w : ⋀[ℝ]^k V) : extPowerInnerLinear k (∑ i ∈ s, c i • g i) w = ∑ i ∈ s, c i * extPowerInnerLinear k (g i) w := by
  rw [e_19]
  exact Finset.sum_congr rfl fun i _ => e_18 k (c i) (g i) w
lemma a_44 {V : Type*} [AddCommGroup V] [Module ℝ V] (k : ℕ) (u : ⋀[ℝ]^k V) : u + 0 = u := add_zero u
lemma b_45 {d : ℕ} {M G : Type*} [TopologicalSpace M] [ChartedSpace (Euc d) M] [AddCommGroup G] [Module ℝ G] (z : M) (m : ℕ) (η : TangentSpace 𝓘(ℝ, Euc d) z [⋀^Fin m]→ₗ[ℝ] G) (E : Fin (m + 1) → ∀ w : M, TangentSpace 𝓘(ℝ, Euc d) w)
    (hbr : ∀ i j, VectorField.mlieBracket 𝓘(ℝ, Euc d) (E i) (E j) z = 0) :
    cartanBracketSum d M z m η E = 0 := by
  cases m with
  | zero => rfl
  | succ r =>
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs
    · have h0 := η.map_update_smul (Fin.cons (0 : TangentSpace 𝓘(ℝ, Euc d) z)
          (i.removeNth (j.removeNth fun t => E t z))) 0 (0 : ℝ) 0
      simp only [zero_smul, Fin.update_cons_zero] at h0
      change ((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ))) • η (Fin.cons _ _) = 0
      rw [hbr i.castSucc j, h0, smul_zero]
    · rfl
lemma c_46 (d : ℕ) (M N : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {f : M → N} (_hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f) (k : ℕ)
    {connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x)}
    {connExt : (∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x))}
    (hE : IsExtPowerConnection d M N f k connF connExt)
    {m : ℕ} {Ψ : BundleForm d M N f k m} (hΨ : IsSmoothBundleForm d M N f k m Ψ) (dΨ : BundleForm d M N f k (m + 1))
    (hcartan : ∀ (x : M) (X : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z), (∀ i, IsSmoothVecAt d M (X i) x) →
      dΨ x (fun i => X i x) = (∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) •
          connExt (fun z => Ψ z (i.removeNth (fun t => X t z))) x (X i x)) +
        cartanBracketSum d M x m (Ψ x) X) :
    IsSmoothBundleForm d M N f k (m + 1) dΨ := by
  intro x X hX s hs
  have hx : x ∈ (chartAt (Euc d) x).source := mem_chart_source (Euc d) x
  have hidx_sm : ∀ idx : Fin (m + 1) → Fin d, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => extPowerInnerLinear k (dΨ z (fun i => c_1i d M x (e_1b d (idx i)) z)) (ιMulti ℝ k (fun l => s l z))) x := fun idx => by
    let E : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z := fun i => c_1i d M x (e_1b d (idx i))
    have hterm_sm : ∀ i : Fin (m + 1), ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞
        (fun z => (-1 : ℝ) ^ (i : ℕ) * extPowerInnerLinear k
          (connExt (fun w => Ψ w (i.removeNth fun t => E t w)) z (E i z))
          (ιMulti ℝ k (fun l => s l z))) x := fun i =>
      (contMDiffAt_const (c := (-1 : ℝ) ^ (i : ℕ))).mul (hE.1 (fun z => Ψ z (i.removeNth fun t => E t z)) x (E i)
          (hΨ x (i.removeNth E) fun j => c_1l d M x x hx (e_1b d (idx (i.succAbove j))))
          (c_1l d M x x hx (e_1b d (idx i))) s hs)
    have hsum_sm : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞
        (fun z => ∑ i : Fin (m + 1), (-1 : ℝ) ^ (i : ℕ) * extPowerInnerLinear k
          (connExt (fun w => Ψ w (i.removeNth fun t => E t w)) z (E i z))
          (ιMulti ℝ k (fun l => s l z))) x :=
      ContMDiffAt.sum fun i _ => hterm_sm i
    refine hsum_sm.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (Euc d) x).open_source.mem_nhds hx] with z hz
    change extPowerInnerLinear k (dΨ z (fun i => E i z)) _ = _
    have hbr0 : cartanBracketSum d M z m (Ψ z) E = 0 := b_45 z m (Ψ z) E (fun _ _ => m_1m d M x z hz _ _)
    have hdz : dΨ z (fun i => E i z) = ∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) •
          connExt (fun w => Ψ w (i.removeNth fun t => E t w)) z (E i z) :=
      (hcartan z E (fun _ => c_1l d M x z hz _)).trans ((congrArg (_ + ·) hbr0).trans (a_44 k _))
    exact (congrArg (fun u => extPowerInnerLinear k u _) hdz).trans (e_43 k Finset.univ _ _ _)
  have hprod_sm : ∀ idx : Fin (m + 1) → Fin d, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => ∏ i : Fin (m + 1), c_21 d M x z (idx i) (X i z)) x := fun idx => by
    suffices ∀ S : Finset (Fin (m + 1)), ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞
        (fun z => ∏ i ∈ S, c_21 d M x z (idx i) (X i z)) x from this Finset.univ
    intro S; induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contMDiffAt_const (c := (1 : ℝ)))
    | insert a S ha ih =>
      exact ((c_23 d M x hx (hX a) (idx a)).mul ih).congr_of_eventuallyEq (Eventually.of_forall fun _ => Finset.prod_insert ha)
  have htot_sm : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => ∑ idx : Fin (m + 1) → Fin d,
        (∏ i : Fin (m + 1), c_21 d M x z (idx i) (X i z)) *
          extPowerInnerLinear k (dΨ z (fun i => c_1i d M x (e_1b d (idx i)) z)) (ιMulti ℝ k (fun l => s l z))) x :=
    ContMDiffAt.sum fun idx _ => (hprod_sm idx).mul (hidx_sm idx)
  refine htot_sm.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (Euc d) x).open_source.mem_nhds hx] with z hz
  have hexp : (fun i => X i z) = fun i => ∑ a : Fin d, c_21 d M x z a (X i z) • c_1i d M x (e_1b d a) z :=
    funext fun i => v_22 d M x hz (X i z)
  have hdz : dΨ z (fun i => X i z) = ∑ idx : Fin (m + 1) → Fin d, (∏ i : Fin (m + 1), c_21 d M x z (idx i) (X i z)) •
        dΨ z (fun i => c_1i d M x (e_1b d (idx i)) z) :=
    (congrArg (dΨ z) hexp).trans (a_25 (dΨ z) _ (fun a => c_1i d M x (e_1b d a) z))
  exact (congrArg (fun u => extPowerInnerLinear k u _) hdz).trans (e_43 k Finset.univ _ _ _)
lemma e_47 (d : ℕ) (M N : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f) (k : ℕ)
    {connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x)}
    {connExt : (∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x))}
    (hE : IsExtPowerConnection d M N f k connF connExt)
    {m : ℕ} {Ψ : BundleForm d M N f k m} (hΨ : IsSmoothBundleForm d M N f k m Ψ) :
    ∃ dΨ : BundleForm d M N f k (m + 1), IsCovExtDeriv d M N f k connExt m Ψ dΨ := by
  have hct : ∀ x : M, (∀ X : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z, (∀ i, IsSmoothVecAt d M (X i) x) →
        c_2j d M x (fun σ => connExt σ x) m Ψ X = ∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) •
            connExt (fun z => Ψ z (i.removeNth (fun t =>
              c_1i d M x (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x) x (X t x)) z)))
              x (X i x)) ∧
      (∃ η : TangentSpace 𝓘(ℝ, Euc d) x [⋀^Fin (m + 1)]→ₗ[ℝ]
          ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x)),
        ∀ v : Fin (m + 1) → TangentSpace 𝓘(ℝ, Euc d) x, η v = ∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) •
            connExt (fun z => Ψ z (i.removeNth (fun t =>
              c_1i d M x (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) x) x (v t)) z)))
              x (v i)) := fun x =>
    c_2k d M (IsSmoothExtSecAt d M N f k · x) x (fun σ => connExt σ x) (fun {σ₁ σ₂} h1 heq => e_3c d M N hE h1
        (fun s hs => (h1 s hs).congr_of_eventuallyEq (heq.mono fun z hz => congrArg (fun u => extPowerInnerLinear k u _) hz.symm)) heq)
      (fun h1 h2 => hE.2.1 _ _ x h1 h2)
      (fun φ {_} hφ hσ v => hE.2.2.1 φ _ x hφ hσ v)
      m Ψ (hΨ x)
  choose dΨ hdΨ using fun x => (hct x).2
  have hcartan : ∀ (x : M) (X : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z), (∀ i, IsSmoothVecAt d M (X i) x) →
      dΨ x (fun i => X i x) = (∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) •
          connExt (fun z => Ψ z (i.removeNth (fun t => X t z))) x (X i x)) +
        cartanBracketSum d M x m (Ψ x) X :=
    fun x X hX => (hdΨ x (fun i => X i x)).trans ((hct x).1 X hX).symm
  clear hdΨ hct
  exact ⟨dΨ, c_46 d M N hf k hE hΨ dΨ hcartan, hcartan⟩
lemma e_48 (d : ℕ) (M N : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {volM : ScalarForm d M d} (hvolM : IsVolumeForm d M volM) {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) {connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x)}
    {connExt : (∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x))}
    (hE : IsExtPowerConnection d M N f k connF connExt) :
    ∃ δΦ : BundleForm d M N f k (k - 1), IsCovCodifferential d M N volM f k connExt (wedgeDf d M N f k) δΦ := by
  have hΦ : IsSmoothBundleForm d M N f k k (wedgeDf d M N f k) := fun x X hX s hs => (c_1q fun i j => i_1s d M N f
        (m_29 d M N hf (hX j)) (hs i)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => extPowerInnerLinear_ιMulti k (fun i => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f z (X i z))
        (fun i => s i z))
  obtain ⟨sΦ, hsΦ⟩ := e_2d d M N hvolM hf k hkd hΦ
  obtain ⟨dsΦ, hdsΦ⟩ := e_47 d M N hf k hE hsΦ.1
  obtain ⟨sdsΦ, hsdsΦ⟩ := e_2d d M N hvolM hf k (by omega : d - k + 1 ≤ d) hdsΦ.1
  have hk : d - (d - k + 1) = k - 1 := by omega
  let castIso : Fin (k - 1) ≃ Fin (d - (d - k + 1)) := (Fin.castOrderIso hk.symm).toEquiv
  let δΦ : BundleForm d M N f k (k - 1) := fun x => ((-1 : ℝ) ^ (d * (k + 1) + 1)) • (sdsΦ x).domDomCongr castIso.symm
  refine ⟨δΦ, sΦ, dsΦ, sdsΦ, hk, hsΦ, hdsΦ, hsdsΦ, fun x v => ?_⟩
  change ((-1 : ℝ) ^ (d * (k + 1) + 1)) • sdsΦ x (v ∘ castIso.symm) =
    ((-1 : ℝ) ^ (d * (k + 1) + 1)) • sdsΦ x (v ∘ Fin.cast hk)
  rfl
end Connections
section MainProof
noncomputable def f_49 {W : Type*} [AddCommGroup W] [Module ℝ W] {k : ℕ} (αq : W [⋀^Fin k]→ₗ[ℝ] ℝ) : Module.Dual ℝ (⋀[ℝ]^k W) :=
  exteriorPower.alternatingMapLinearEquiv αq
lemma formDual_ιMulti {W : Type*} [AddCommGroup W] [Module ℝ W] {k : ℕ} (αq : W [⋀^Fin k]→ₗ[ℝ] ℝ) (u : Fin k → W) : f_49 αq (ιMulti ℝ k u) = αq u :=
  DFunLike.congr_fun (exteriorPower.alternatingMapLinearEquiv_comp_ιMulti αq) u
def i_4a (d : ℕ) (N : Type*) [TopologicalSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] (connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type)) (k : ℕ) (α : ScalarForm d N k) (q : N) : Prop :=
  ∀ (Y : Fin k → ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y), (∀ i, IsSmoothVecAt d N (Y i) q) →
    ∀ w : TangentSpace 𝓘(ℝ, Euc d) q, mvfderiv 𝓘(ℝ, Euc d) (fun y => α y (fun i => Y i y)) q w =
        ∑ i : Fin k, α q (update (fun j => Y j q) i (connN (Y i) q w))
lemma a_4b {V G : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup G] [Module ℝ G] {d k : ℕ} (η : V [⋀^Fin k]→ₗ[ℝ] G) (F : Fin d → V) (c : Fin k → Fin d → ℝ) : η (fun i => ∑ a : Fin d, c i a • F a) =
      ∑ idx : Fin k → Fin d, (∏ i : Fin k, c i (idx i)) • η (fun i => F (idx i)) := by
  induction k with
  | zero =>
    rw [Fintype.sum_unique]
    have hfn : (fun i : Fin 0 => ∑ a : Fin d, c i a • F a) =
        fun i : Fin 0 => F ((default : Fin 0 → Fin d) i) := funext fun i => Fin.elim0 i
    simp [hfn]
  | succ r ih =>
    let head : V := ∑ a : Fin d, c 0 a • F a
    let tail : Fin r → V := fun j => ∑ a : Fin d, c j.succ a • F a
    have hcons : (fun i : Fin (r + 1) => ∑ a : Fin d, c i a • F a) = Fin.cons head tail := by
      ext i; refine Fin.cases rfl (fun _ => rfl) i
    have hhead : η (Fin.cons head tail) = ∑ a : Fin d, c 0 a • η (Fin.cons (F a) tail) := by
      let L : V →ₗ[ℝ] G := {
          toFun := fun v => η (Fin.cons v tail)
          map_add' := fun v₁ v₂ => by
            simpa [Fin.update_cons_zero] using η.map_update_add (Fin.cons 0 tail) 0 v₁ v₂
          map_smul' := fun s v => by
            simpa [Fin.update_cons_zero] using η.map_update_smul (Fin.cons 0 tail) 0 s v }
      change L (∑ a : Fin d, c 0 a • F a) = _
      rw [map_sum]; exact Finset.sum_congr rfl fun a _ => map_smul L _ _
    rw [hcons, hhead]
    have hstep : ∀ a : Fin d, η (Fin.cons (F a) tail) = ∑ t : Fin r → Fin d, (∏ j : Fin r, c j.succ (t j)) •
          η (Fin.cons (F a) (fun j => F (t j))) := fun a =>
      ih (η.curryLeft (F a)) (fun j => c j.succ)
    simp_rw [hstep, Finset.smul_sum, smul_smul]
    let eqv : Fin d × (Fin r → Fin d) ≃ (Fin (r + 1) → Fin d) := {
        toFun := fun p => Fin.cons p.1 p.2
        invFun := fun idx => (idx 0, Fin.tail idx)
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := fun idx => Fin.cons_self_tail idx }
    let fp : Fin d × (Fin r → Fin d) → G := fun p => (c 0 p.1 * ∏ j : Fin r, c j.succ (p.2 j)) •
        η (Fin.cons (F p.1) (fun j => F (p.2 j)))
    refine (Fintype.sum_prod_type fp).symm.trans (Fintype.sum_equiv eqv fp
      (fun idx : Fin (r + 1) → Fin d => (∏ i : Fin (r + 1), c i (idx i)) • η (fun i => F (idx i)))
      fun ⟨a, t⟩ => ?_)
    have hfn : (Fin.cons (F a) (fun j => F (t j)) : Fin (r + 1) → V) = fun i => F (eqv (a, t) i) := by
      ext i; refine Fin.cases rfl (fun _ => rfl) i
    dsimp only [fp]; rw [hfn, Fin.prod_univ_succ]; rfl
lemma m_3k (d : ℕ) (N : Type*) [TopologicalSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → N → ℝ) (q : N)
    (hu : ∀ i ∈ s, MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (u i) q) (w : TangentSpace 𝓘(ℝ, Euc d) q) :
    mvfderiv 𝓘(ℝ, Euc d) (fun y => ∏ i ∈ s, u i y) q w =
      ∑ i ∈ s, mvfderiv 𝓘(ℝ, Euc d) (u i) q w * ∏ j ∈ s.erase i, u j q := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : mvfderiv 𝓘(ℝ, Euc d) (fun _ : N => (1 : ℝ)) q w = 0 := DFunLike.congr_fun
        (hasMFDerivAt_const (I := 𝓘(ℝ, Euc d)) (I' := 𝓘(ℝ, ℝ)) (1 : ℝ) q).mfderiv w
    simpa only [Finset.prod_empty, Finset.sum_empty] using h0
  | insert i₀ s hi₀ ih =>
    have hprod_md : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (fun y => ∏ i ∈ s, u i y) q := by
      have hs' : ∀ j ∈ s, MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (u j) q := fun j hj => hu j (Finset.mem_insert_of_mem hj)
      clear ih hu hi₀
      induction s using Finset.induction_on with
      | empty => exact mdifferentiableAt_const
      | insert a t ha iht =>
        exact ((hs' a (Finset.mem_insert_self a t)).mul (iht fun j hj => hs' j (Finset.mem_insert_of_mem hj))).congr_of_eventuallyEq
          (Eventually.of_forall fun y => Finset.prod_insert ha)
    have hfn : (fun y => ∏ i ∈ insert i₀ s, u i y) = fun y => u i₀ y * ∏ i ∈ s, u i y := funext fun y => Finset.prod_insert hi₀
    have hd := (hu i₀ (Finset.mem_insert_self i₀ s)).hasMFDerivAt.mul hprod_md.hasMFDerivAt
    have hv := DFunLike.congr_fun hd.mfderiv w
    change mvfderiv 𝓘(ℝ, Euc d) (fun y => u i₀ y * ∏ i ∈ s, u i y) q w =
      u i₀ q * mvfderiv 𝓘(ℝ, Euc d) (fun y => ∏ i ∈ s, u i y) q w +
        (∏ i ∈ s, u i q) * mvfderiv 𝓘(ℝ, Euc d) (u i₀) q w at hv
    rw [hfn, hv, ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi₀, Finset.erase_insert hi₀, Finset.mul_sum, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ i₀ := fun he => hi₀ (he ▸ hj)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (fun h => hi₀ (Finset.mem_of_mem_erase h))]
      ring
lemma i_4c (d : ℕ) (N : Type*) [TopologicalSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] (connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type))
    {k : ℕ} {α : ScalarForm d N k} (hα : IsSmoothForm d N k α) {q : N}
    (F : Fin d → ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y) (hF : ∀ a, IsSmoothVecAt d N (F a) q)
    (hexp : ∀ Y : ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y, IsSmoothVecAt d N Y q →
      ∃ c : Fin d → N → ℝ, (∀ a, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (c a) q) ∧
        (∀ᶠ y in 𝓝 q, Y y = ∑ a : Fin d, c a y • F a y))
    (hframe : ∀ (idx : Fin k → Fin d) (w : TangentSpace 𝓘(ℝ, Euc d) q),
      mvfderiv 𝓘(ℝ, Euc d) (fun y => α y (fun i => F (idx i) y)) q w =
        ∑ i : Fin k, α q (update (fun j => F (idx j) q) i (connN (F (idx i)) q w))) :
    i_4a d N connN k α q := by
  have : IsManifold 𝓘(ℝ, Euc d) 1 N := IsManifold.of_le (n := ∞) (by simp)
  intro Y hY w
  choose c hc_sm hc_eq using fun i => hexp (Y i) (hY i)
  have hcovY : ∀ i : Fin k, connN (Y i) q w = ∑ a : Fin d, (mvfderiv 𝓘(ℝ, Euc d) (c i a) q w • F a q + c i a q • connN (F a) q w) := fun i => by
    have hsum_md : ∀ s : Finset (Fin d), MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent (fun y => (TotalSpace.mk' (Euc d) y (∑ a ∈ s, c i a y • F a y) : TangentBundle 𝓘(ℝ, Euc d) N)) q := fun s => by
      induction s using Finset.induction_on with
      | empty => exact (c_2q d N q).mdifferentiableAt (by simp)
      | insert a s ha ih =>
        exact (m_2t d N (((hc_sm i a).mdifferentiableAt (by simp)).smul_section
            ((hF a).mdifferentiableAt (by simp))) ih).congr_of_eventuallyEq
          (Eventually.of_forall fun y =>
            congrArg (TotalSpace.mk' (Euc d) y) (Finset.sum_insert ha))
    rw [connN.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hY i).mdifferentiableAt (by simp)) (hsum_md Finset.univ) Filter.univ_mem (hc_eq i)]
    suffices hs : ∀ s : Finset (Fin d), connN (fun y => ∑ a ∈ s, c i a y • F a y) q w =
          ∑ a ∈ s, (mvfderiv 𝓘(ℝ, Euc d) (c i a) q w • F a q + c i a q • connN (F a) q w) from hs Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty =>
      have h0m := (c_2q d N q).mdifferentiableAt (by simp)
      have ha := connN.isCovariantDerivativeOnUniv.add
        (σ := (0 : ∀ y, TangentSpace 𝓘(ℝ, Euc d) y)) (σ' := 0) h0m h0m trivial
      rw [add_zero] at ha
      have hz0 : connN (0 : ∀ y, TangentSpace 𝓘(ℝ, Euc d) y) q = 0 := add_left_cancel (ha.symm.trans (add_zero _).symm)
      change connN (0 : ∀ y, TangentSpace 𝓘(ℝ, Euc d) y) q w = 0; simp [hz0]
    | insert a s ha ih =>
      have h1m : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent
          (fun y => (TotalSpace.mk' (Euc d) y (c i a y • F a y) : TangentBundle 𝓘(ℝ, Euc d) N)) q :=
        ((hc_sm i a).mdifferentiableAt (by simp)).smul_section ((hF a).mdifferentiableAt (by simp))
      have hadd := connN.isCovariantDerivativeOnUniv.add h1m (hsum_md s) trivial
      change connN ((fun y => c i a y • F a y) + fun y => ∑ b ∈ s, c i b y • F b y) q = _ at hadd
      have hfn : (fun y => ∑ b ∈ insert a s, c i b y • F b y) =
          (fun y => c i a y • F a y) + fun y => ∑ b ∈ s, c i b y • F b y :=
        funext fun y => Finset.sum_insert ha
      have hlb := connN.isCovariantDerivativeOnUniv.leibniz
        ((hF a).mdifferentiableAt (by simp)) ((hc_sm i a).mdifferentiableAt (by simp)) trivial
      change connN (fun x => c i a x • F a x) q = _ at hlb
      rw [hfn, hadd, add_apply, Finset.sum_insert ha, ← ih, hlb,
        add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]; abel
  let P : (Fin k → Fin d) → N → ℝ := fun idx y => ∏ i : Fin k, c i (idx i) y
  let A : (Fin k → Fin d) → N → ℝ := fun idx y => α y (fun i => F (idx i) y)
  have hP_md : ∀ idx, MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (P idx) q := fun idx => by
    suffices ∀ s : Finset (Fin k), MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (fun y => ∏ i ∈ s, c i (idx i) y) q from
      this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => exact mdifferentiableAt_const
    | insert i s hi ih =>
      exact (((hc_sm i (idx i)).mdifferentiableAt (by simp)).mul ih).congr_of_eventuallyEq
        (Eventually.of_forall fun y => Finset.prod_insert hi)
  have hA_md : ∀ idx, MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (A idx) q := fun idx =>
    (hα q (fun i => F (idx i)) fun i => hF (idx i)).mdifferentiableAt (by simp)
  have hev : (fun y => α y (fun i => Y i y)) =ᶠ[𝓝 q] fun y => ∑ idx : Fin k → Fin d, P idx y * A idx y := by
    filter_upwards [eventually_all.mpr hc_eq] with y hy
    rw [show (fun i => Y i y) = fun i => ∑ a : Fin d, c i a y • F a y from funext hy,
      a_4b (α y) (fun a => F a y) (fun i a => c i a y)]
    rfl
  have hsum_hd := HasMFDerivAt.sum fun (idx : Fin k → Fin d) (_ : idx ∈ Finset.univ) =>
    (hP_md idx).hasMFDerivAt.mul (hA_md idx).hasMFDerivAt
  have hfn_sum : (fun y => ∑ idx : Fin k → Fin d, P idx y * A idx y) = ∑ idx : Fin k → Fin d, fun y => P idx y * A idx y := by
    ext y; simp [Finset.sum_apply]
  have hlhs : mvfderiv 𝓘(ℝ, Euc d) (fun y => α y (fun i => Y i y)) q w = ∑ idx : Fin k → Fin d, (P idx q * mvfderiv 𝓘(ℝ, Euc d) (A idx) q w + A idx q * mvfderiv 𝓘(ℝ, Euc d) (P idx) q w) := by
    have h1 := DFunLike.congr_fun (hev.mfderiv_eq.trans ((congrArg (fun g => mvfderiv 𝓘(ℝ, Euc d) g q) hfn_sum).trans
        hsum_hd.mfderiv)) w
    refine h1.trans ?_
    have hse : ∀ (S : Finset (Fin k → Fin d)) (L : (Fin k → Fin d) → TangentSpace 𝓘(ℝ, Euc d) q →L[ℝ] ℝ), (∑ idx ∈ S, L idx) w = ∑ idx ∈ S, L idx w := fun S L => by
      induction S using Finset.induction_on with
      | empty => rfl
      | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
    exact hse Finset.univ _
  rw [hlhs]
  have hterm : ∀ idx : Fin k → Fin d, P idx q * mvfderiv 𝓘(ℝ, Euc d) (A idx) q w + A idx q * mvfderiv 𝓘(ℝ, Euc d) (P idx) q w = ∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, c j (idx j) q) *
        (mvfderiv 𝓘(ℝ, Euc d) (c i (idx i)) q w * α q (fun j => F (idx j) q) +
          c i (idx i) q * α q (update (fun j => F (idx j) q) i (connN (F (idx i)) q w))) := by
    intro idx
    have hdP := m_3k d N Finset.univ (fun i => c i (idx i)) q
      (fun i _ => (hc_sm i (idx i)).mdifferentiableAt (by simp)) w
    change mvfderiv 𝓘(ℝ, Euc d) (P idx) q w = _ at hdP
    rw [hframe idx w, hdP, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hPi : P idx q = c i (idx i) q * ∏ j ∈ Finset.univ.erase i, c j (idx j) q :=
      (Finset.mul_prod_erase Finset.univ (fun j => c j (idx j) q) (Finset.mem_univ i)).symm
    change P idx q * _ + A idx q * _ = _
    dsimp only [A]; rw [hPi]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hYq : ∀ j, Y j q = ∑ a : Fin d, c j a q • F a q := fun j => (hc_eq j).self_of_nhds
  let Li : TangentSpace 𝓘(ℝ, Euc d) q →ₗ[ℝ] ℝ := {
      toFun := fun u => α q (update (fun j => Y j q) i u)
      map_add' := fun u₁ u₂ => (α q).map_update_add _ i u₁ u₂
      map_smul' := fun r u => by rw [(α q).map_update_smul, RingHom.id_apply] }
  have hrhs : α q (update (fun j => Y j q) i (connN (Y i) q w)) = ∑ a : Fin d, (mvfderiv 𝓘(ℝ, Euc d) (c i a) q w * Li (F a q) + c i a q * Li (connN (F a) q w)) := by
    change Li (connN (Y i) q w) = _
    rw [hcovY i, map_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hLi : ∀ u : TangentSpace 𝓘(ℝ, Euc d) q, Li u = ∑ idx' : {j : Fin k // j ≠ i} → Fin d, (∏ j : {j : Fin k // j ≠ i}, c j.1 (idx' j) q) * α q (fun j => if h : j = i then u else F (idx' ⟨j, h⟩) q) := fun u => by
    by_cases hd0 : d = 0
    · subst hd0
      have hu0 : u = 0 := by
        have hv := v_22 0 N q (mem_chart_source (Euc 0) q) u
        simp at hv; exact hv
      by_cases hex : ∃ j : Fin k, j ≠ i
      · rcases hex with ⟨j₀, hj₀⟩
        have : IsEmpty ({j : Fin k // j ≠ i} → Fin 0) := ⟨fun g => Fin.elim0 (g ⟨j₀, hj₀⟩)⟩
        simp only [Fintype.sum_empty]
        change α q (update (fun j => Y j q) i u) = 0
        have h0 := (α q).map_update_smul (update (fun j => Y j q) i 0) i (0 : ℝ) 0
        simp only [zero_smul, update_idem] at h0
        rw [hu0]; exact h0
      · have hsub : ∀ j : Fin k, j = i := fun j => by_contra fun h => hex ⟨j, h⟩
        let d0 : {j : Fin k // j ≠ i} → Fin 0 := fun j => False.elim (j.2 (hsub j.1))
        have hsing : (Finset.univ : Finset ({j : Fin k // j ≠ i} → Fin 0)) = {d0} := by
          ext g; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          ext j; exact False.elim (j.2 (hsub j.1))
        change α q (update (fun j => Y j q) i u) = ∑ idx' ∈ (Finset.univ : Finset ({j : Fin k // j ≠ i} → Fin 0)), _
        rw [hsing, Finset.sum_singleton]
        have hpr : (∏ j : {j : Fin k // j ≠ i}, c j.1 (d0 j) q) = 1 :=
          Finset.prod_eq_one fun j _ => False.elim (j.2 (hsub j.1))
        rw [hpr, one_mul]; congr 1; ext j; rw [hsub j]; simp
    · let a0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
      let Fi : Fin k → Fin d → TangentSpace 𝓘(ℝ, Euc d) q := fun j a => if j = i then u else F a q
      let ci : Fin k → Fin d → ℝ := fun j a => if j = i then (if a = a0 then 1 else 0) else c j a q
      have hvec : update (fun j => Y j q) i u = fun j => ∑ a : Fin d, ci j a • Fi j a := by
        ext j; by_cases hj : j = i
        · subst hj; simp [ci, Fi]
        · simp [hj, ci, Fi, hYq j]
      have hind : ∀ (m : ℕ) (η : TangentSpace 𝓘(ℝ, Euc d) q [⋀^Fin m]→ₗ[ℝ] ℝ) (Fm : Fin m → Fin d → TangentSpace 𝓘(ℝ, Euc d) q) (cm : Fin m → Fin d → ℝ), η (fun j => ∑ a : Fin d, cm j a • Fm j a) =
            ∑ idx : Fin m → Fin d, (∏ j : Fin m, cm j (idx j)) * η (fun j => Fm j (idx j)) := by
        intro m; induction m with
        | zero =>
          intro η Fm cm; rw [Fintype.sum_unique]
          have hf : (fun j : Fin 0 => ∑ a, cm j a • Fm j a) =
              fun j => Fm j ((default : Fin 0 → Fin d) j) := funext fun j => Fin.elim0 j
          simp [hf]
        | succ r ihr =>
          intro η Fm cm
          let tail : Fin r → TangentSpace 𝓘(ℝ, Euc d) q := fun j => ∑ a : Fin d, cm j.succ a • Fm j.succ a
          have hcs : (fun j : Fin (r + 1) => ∑ a, cm j a • Fm j a) = Fin.cons (∑ a, cm 0 a • Fm 0 a) tail := by
            ext j; refine Fin.cases rfl (fun _ => rfl) j
          let L0 : TangentSpace 𝓘(ℝ, Euc d) q →ₗ[ℝ] ℝ := {
              toFun := fun v => η (Fin.cons v tail)
              map_add' := fun v₁ v₂ => by
                simpa [Fin.update_cons_zero] using η.map_update_add (Fin.cons 0 tail) 0 v₁ v₂
              map_smul' := fun s v => by
                simpa [Fin.update_cons_zero] using η.map_update_smul (Fin.cons 0 tail) 0 s v }
          have hh : η (Fin.cons (∑ a, cm 0 a • Fm 0 a) tail) = ∑ a, cm 0 a * η (Fin.cons (Fm 0 a) tail) := by
            change L0 _ = _; rw [map_sum]
            exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]; rfl
          rw [hcs, hh]
          have hst : ∀ a, η (Fin.cons (Fm 0 a) tail) = ∑ t : Fin r → Fin d, (∏ j : Fin r, cm j.succ (t j)) *
                η (Fin.cons (Fm 0 a) (fun j => Fm j.succ (t j))) := fun a =>
            ihr (η.curryLeft (Fm 0 a)) (fun j => Fm j.succ) (fun j => cm j.succ)
          simp_rw [hst, Finset.mul_sum, ← mul_assoc]
          let eqv : Fin d × (Fin r → Fin d) ≃ (Fin (r + 1) → Fin d) := {
              toFun := fun p => Fin.cons p.1 p.2
              invFun := fun idx => (idx 0, Fin.tail idx)
              left_inv := fun ⟨_, _⟩ => by simp
              right_inv := fun idx => Fin.cons_self_tail idx }
          let fp : Fin d × (Fin r → Fin d) → ℝ := fun p => (cm 0 p.1 * ∏ j : Fin r, cm j.succ (p.2 j)) *
              η (Fin.cons (Fm 0 p.1) (fun j => Fm j.succ (p.2 j)))
          refine (Fintype.sum_prod_type fp).symm.trans (Fintype.sum_equiv eqv fp (fun idx : Fin (r + 1) → Fin d =>
              (∏ j : Fin (r + 1), cm j (idx j)) * η (fun j => Fm j (idx j))) fun ⟨a, t⟩ => ?_)
          have hf : (Fin.cons (Fm 0 a) (fun j => Fm j.succ (t j)) : Fin (r + 1) → _) = fun j => Fm j (eqv (a, t) j) := by
            ext j; refine Fin.cases rfl (fun _ => rfl) j
          dsimp only [fp]; rw [hf, Fin.prod_univ_succ]; rfl
      change α q (update (fun j => Y j q) i u) = _
      rw [hvec, hind k (α q) Fi ci]
      let splitEqv : (Fin d × ({j : Fin k // j ≠ i} → Fin d)) ≃ (Fin k → Fin d) :=
        { toFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
          invFun := fun idx => (idx i, fun j => idx j.1)
          left_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun j => by simp [j.2])
          right_inv := fun idx => by ext j; by_cases h : j = i <;> simp [h] }
      rw [← Fintype.sum_equiv splitEqv _ (fun idx =>
        (∏ j : Fin k, ci j (idx j)) * α q (fun j => Fi j (idx j))) (fun _ => rfl),
        Fintype.sum_prod_type, Finset.sum_eq_single a0]
      · refine Finset.sum_congr rfl fun idx' _ => ?_
        congr 1
        · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hi0 : ci i (splitEqv (a0, idx') i) = 1 := by simp [ci, splitEqv]
          rw [hi0, one_mul]
          symm
          refine Finset.prod_bij (fun (j : {j : Fin k // j ≠ i}) _ => j.1)
            (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩)
            (fun j₁ _ j₂ _ h => Subtype.ext h)
            (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
            (fun j _ => by simp [ci, splitEqv, j.2])
        · congr 1; ext j; by_cases h : j = i <;> simp [Fi, splitEqv, h]
      · intro a _ hne
        refine Finset.sum_eq_zero fun idx' _ => ?_
        have h0 : (∏ j : Fin k, ci j (splitEqv (a, idx') j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ci, splitEqv, hne])
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ a0) h
  rw [hrhs]
  let splitEqv : (Fin d × ({j : Fin k // j ≠ i} → Fin d)) ≃ (Fin k → Fin d) :=
    { toFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
      invFun := fun idx => (idx i, fun j => idx j.1)
      left_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun j => by simp [j.2])
      right_inv := fun idx => by ext j; by_cases h : j = i <;> simp [h] }
  symm
  rw [← Fintype.sum_equiv splitEqv _ (fun idx => (∏ j ∈ Finset.univ.erase i, c j (idx j) q) *
        (mvfderiv 𝓘(ℝ, Euc d) (c i (idx i)) q w * α q (fun j => F (idx j) q) +
          c i (idx i) q * α q (update (fun j => F (idx j) q) i (connN (F (idx i)) q w)))) (fun _ => rfl),
    Fintype.sum_prod_type]; symm
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hLi (F a q), hLi (connN (F a) q w), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx' _ => ?_
  have hpr : (∏ j ∈ Finset.univ.erase i, c j (splitEqv (a, idx') j) q) = ∏ j : {j : Fin k // j ≠ i}, c j.1 (idx' j) q :=
    (Finset.prod_subtype (Finset.univ.erase i) (p := fun j => j ≠ i)
      (fun j => by simp) (fun j => c j (splitEqv (a, idx') j) q)).trans
      (Finset.prod_congr rfl fun j _ => by simp [splitEqv, j.2])
  have hidx_i : splitEqv (a, idx') i = a := dif_pos rfl
  have hf1 : (fun j => F (splitEqv (a, idx') j) q) = fun j => if h : j = i then F a q else F (idx' ⟨j, h⟩) q := by
    ext j; by_cases h : j = i <;> simp [splitEqv, h]
  have hf2 : update (fun j => F (splitEqv (a, idx') j) q) i (connN (F (splitEqv (a, idx') i)) q w) = fun j => if h : j = i then connN (F a) q w else F (idx' ⟨j, h⟩) q := by
    ext j; by_cases h : j = i <;> simp [splitEqv, h]
  rw [hpr, hf2, hf1, hidx_i]; ring
lemma m_4d (d : ℕ) (M N : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f)
    {connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type)}
    {connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x)}
    {k : ℕ}
    {connExt : (∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x))}
    (hF : IsPullbackConnection d M N f connN connF) (hE : IsExtPowerConnection d M N f k connF connExt)
    {α : ScalarForm d N k} (hα : IsSmoothForm d N k α) {p : M}
    (hcov : i_4a d N connN k α (f p)) {σ : ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))}
    (hσ : IsSmoothExtSecAt d M N f k σ p) (v : TangentSpace 𝓘(ℝ, Euc d) p) :
    mvfderiv 𝓘(ℝ, Euc d) (fun z => f_49 (α (f z)) (σ z)) p v = f_49 (α (f p)) (connExt σ p v) := by
  classical
  let q := f p
  have hq : q ∈ (chartAt (Euc d) q).source := mem_chart_source (Euc d) q
  let B : Fin d → ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y := fun a => l_1x d N q a
  have hBq : ∀ a, IsSmoothVecAt d N (B a) q := fun a => (l_1y d N q).1 a hq
  have hBpb : ∀ a, IsSmoothPullbackVecAt d M N f (fun z => B a (f z)) p := fun a => p_28 d M N hf (hBq a)
  let bI : (Fin k ↪o Fin d) → ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z)) :=
    fun I z => ιMulti ℝ k (fun i => B (I i) (f z))
  have hbI_sm : ∀ I, IsSmoothExtSecAt d M N f k (bI I) p := fun I s hs => (c_1q fun i j =>
      i_1s d M N f (hBpb (I j)) (hs i)).congr_of_eventuallyEq
      (Eventually.of_forall fun z =>
        extPowerInnerLinear_ιMulti k (fun i => B (I i) (f z)) (fun i => s i z))
  let c : (Fin k ↪o Fin d) → M → ℝ := fun I z => extPowerInnerLinear k (σ z) (bI I z)
  have hc_sm : ∀ I, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (c I) p := (i_2b d M N hf hq).mp hσ
  let g : (Fin k ↪o Fin d) → ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z)) := fun I z => c I z • bI I z
  have hg_sm : ∀ I, IsSmoothExtSecAt d M N f k (g I) p := fun I s hs =>
    ((hc_sm I).mul (hbI_sm I s hs)).congr_of_eventuallyEq (Eventually.of_forall fun z => e_18 k _ _ _)
  have hsum_sm : IsSmoothExtSecAt d M N f k (fun z => ∑ I, g I z) p := fun s hs =>
    (ContMDiffAt.sum fun I _ => hg_sm I s hs).congr_of_eventuallyEq
      (Eventually.of_forall fun z => e_19 k Finset.univ (fun I => g I z) _)
  have heq : ∀ᶠ z in 𝓝 p, σ z = ∑ I, g I z := by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
      ((chartAt (Euc d) q).open_source.mem_nhds hq)] with z hfz
    simpa only [g, c, bI, B, comp_def, l_20] using
      e_z (l_1z d N q hfz) k (σ z)
  have hrhs : f_49 (α q) (connExt σ p v) = ∑ I : Fin k ↪o Fin d, (mvfderiv 𝓘(ℝ, Euc d) (c I) p v * α q (fun i => B (I i) q) + c I p * ∑ i : Fin k, α q (update (fun j => B (I j) q) i
          (connN (B (I i)) q (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f p v)))) := by
    rw [e_3c d M N hE hσ hsum_sm heq, e_3d d M N hE Finset.univ g p (fun I _ => hg_sm I), LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hE.2.2.1 (c I) (bI I) p (hc_sm I) (hbI_sm I) v, hE.2.2.2 (fun i z => B (I i) (f z)) p (fun i => hBpb (I i)) v,
      map_add, map_smul, smul_eq_mul, map_smul, smul_eq_mul, map_sum, formDual_ιMulti]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [formDual_ιMulti, hF.2.2.2 (B (I i)) p (hBq (I i)) v]
  let αI : (Fin k ↪o Fin d) → N → ℝ := fun I y => α y (fun i => B (I i) y)
  have hαI_sm : ∀ I, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (αI I) q := fun I => hα q (fun i => B (I i)) fun i => hBq (I i)
  have hev_pair : (fun z => f_49 (α (f z)) (σ z)) =ᶠ[𝓝 p] fun z => ∑ I : Fin k ↪o Fin d, c I z * αI I (f z) :=
    heq.mono fun z hz => by
      change f_49 (α (f z)) (σ z) = _
      rw [hz, map_sum]
      exact Finset.sum_congr rfl fun I _ => by
        dsimp only [g, bI, αI]; rw [map_smul, smul_eq_mul, formDual_ιMulti]
  have hhd := HasMFDerivAt.sum fun (I : Fin k ↪o Fin d) (_ : I ∈ Finset.univ) =>
    ((hc_sm I).mdifferentiableAt (by simp)).hasMFDerivAt.mul
      (((hαI_sm I).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        (hf.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt)
  have hfn : (fun z => ∑ I : Fin k ↪o Fin d, c I z * αI I (f z)) = ∑ I : Fin k ↪o Fin d, fun z => c I z * (αI I ∘ f) z := by
    ext z; simp [Finset.sum_apply]
  have h1 := DFunLike.congr_fun (hev_pair.mfderiv_eq.trans ((congrArg (fun h => mvfderiv 𝓘(ℝ, Euc d) h p) hfn).trans
      hhd.mfderiv)) v
  rw [hrhs]; refine h1.trans ?_
  have hse : ∀ (S : Finset (Fin k ↪o Fin d)) (L : (Fin k ↪o Fin d) → TangentSpace 𝓘(ℝ, Euc d) p →L[ℝ] ℝ), (∑ I ∈ S, L I) v = ∑ I ∈ S, L I v := fun S L => by
    induction S using Finset.induction_on with
    | empty => rfl
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  refine (hse Finset.univ _).trans (Finset.sum_congr rfl fun I _ => ?_)
  have hcovI := hcov (fun i => B (I i)) (fun i => hBq (I i)) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f p v)
  change c I p * mvfderiv 𝓘(ℝ, Euc d) (αI I) q (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f p v) +
    αI I q * mvfderiv 𝓘(ℝ, Euc d) (c I) p v = _
  rw [hcovI]; dsimp only [αI]; ring
lemma c_4e {d : ℕ} {M G : Type*} [TopologicalSpace M] [ChartedSpace (Euc d) M] [AddCommGroup G] [Module ℝ G] (p : M) (m : ℕ) (η : TangentSpace 𝓘(ℝ, Euc d) p [⋀^Fin m]→ₗ[ℝ] G) (Y : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z)
    (hbr : ∀ i j, VectorField.mlieBracket 𝓘(ℝ, Euc d) (Y i) (Y j) p = 0) :
    cartanBracketSum d M p m η Y = 0 := by
  cases m with
  | zero => rfl
  | succ r =>
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hij
    · let tail := i.removeNth (j.removeNth fun t => Y t p)
      have h0 := η.map_update_smul (Fin.cons (0 : TangentSpace 𝓘(ℝ, Euc d) p) tail) 0 (0 : ℝ) 0
      simp only [Fin.update_cons_zero, zero_smul] at h0
      change ((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ))) • η (Fin.cons _ tail) = 0
      rw [hbr i.castSucc j, h0, smul_zero]
    · rfl
lemma c_4f (d : ℕ) (M N : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {volM : ScalarForm d M d} (hvolM : IsVolumeForm d M volM) {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f)
    {k : ℕ}
    {connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type)}
    {connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x)}
    {connExt : (∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x))}
    (hF : IsPullbackConnection d M N f connN connF) (hE : IsExtPowerConnection d M N f k connF connExt)
    {α : ScalarForm d N k} (hα : IsSmoothForm d N k α) {p : M}
    (hcov : i_4a d N connN k α (f p)) {δαM : ScalarForm d M (k - 1)}
    (hcodM : IsCodifferential d M volM k (pullbackForm d M N f α) δαM) {δΦ : BundleForm d M N f k (k - 1)}
    (hcodΦ : IsCovCodifferential d M N volM f k connExt (wedgeDf d M N f k) δΦ)
    (v : Fin (k - 1) → TangentSpace 𝓘(ℝ, Euc d) p) :
    δαM p v = f_49 (α (f p)) (δΦ p v) := by
  rcases hcodM with ⟨sα, dsα, sdsα, hkM, hsα, hdsα, hsdsα, hδα⟩
  rcases hcodΦ with ⟨sΦ, dsΦ, sdsΦ, hkΦ, hsΦ, hdsΦ, hsdsΦ, hδΦ⟩
  have hpb_eq : ∀ z : M, pullbackForm d M N f α z = (f_49 (α (f z))).compAlternatingMap (wedgeDf d M N f k z) :=
    fun z => AlternatingMap.ext fun _ => (formDual_ιMulti (α (f z)) _).symm
  have hs_eq : ∀ z : M, sα z = (f_49 (α (f z))).compAlternatingMap (sΦ z) := fun z => by
    rcases hsα.2 with ⟨h1, hc1⟩
    rcases hsΦ.2 with ⟨h1', hc1'⟩
    have hh : h1 = h1' := Subsingleton.elim _ _
    subst hh
    let bM := s_1e d M z
    let bN := s_1e d N (f z)
    rw [e_s h1 bM (volM z) (hvolM.2 z bM) _ _ (hc1 z bM), l_14 h1 bM (volM z) (hvolM.2 z bM) bN _ _
        (fun u β w => hc1' z u bM β w) (f_49 (α (f z))),
      hpb_eq z]
  have hds_eq : dsα p = (f_49 (α (f p))).compAlternatingMap (dsΦ p) := by
    have : IsManifold 𝓘(ℝ, Euc d) 1 M := IsManifold.of_le (n := ∞) (by simp)
    ext u
    have hp : p ∈ (chartAt (Euc d) p).source := mem_chart_source (Euc d) p
    let X : Fin (d - k + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z :=
      fun i => c_1i d M p (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) (chartAt (Euc d) p) p (u i))
    have hX_sm : ∀ i, IsSmoothVecAt d M (X i) p := fun i => c_1l d M p p hp _
    have hX_at : ∀ i, X i p = u i := fun i => DFunLike.congr_fun (m_1g d M p p hp) (u i)
    have hXbr : ∀ i j, VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i) (X j) p = 0 := fun i j => m_1m d M p p hp _ _
    have h1 := hdsα.2 p X hX_sm
    have h2 := hdsΦ.2 p X hX_sm
    rw [c_4e p (d - k) (sα p) X hXbr, add_zero] at h1
    rw [c_4e p (d - k) (sΦ p) X hXbr, add_zero] at h2
    have hXu : (fun i => X i p) = u := funext hX_at
    rw [hXu] at h1 h2; simp only [hX_at] at h1 h2
    change dsα p u = f_49 (α (f p)) (dsΦ p u)
    rw [h1, h2, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    have hfn : (fun z => sα z (i.removeNth fun t => X t z)) =
        fun z => f_49 (α (f z)) (sΦ z (i.removeNth fun t => X t z)) :=
      funext fun z => by rw [hs_eq z]; rfl
    rw [hfn]
    exact m_4d d M N hf hF hE hα hcov (hsΦ.1 p (i.removeNth X) fun _ => hX_sm _) (u i)
  have hsds_eq : sdsα p = (f_49 (α (f p))).compAlternatingMap (sdsΦ p) := by
    rcases hsdsα.2 with ⟨h2, hc2⟩
    rcases hsdsΦ.2 with ⟨h2', hc2'⟩
    have hh : h2 = h2' := Subsingleton.elim _ _
    subst hh
    let bM := s_1e d M p
    let bN := s_1e d N (f p)
    rw [e_s h2 bM (volM p) (hvolM.2 p bM) _ _ (hc2 p bM), l_14 h2 bM (volM p) (hvolM.2 p bM) bN _ _
        (fun u β w => hc2' p u bM β w) (f_49 (α (f p))),
      hds_eq]
  have hhk : hkM = hkΦ := Subsingleton.elim _ _
  subst hhk
  rw [hδα p v, hδΦ p v, map_smul, smul_eq_mul, hsds_eq]; rfl
lemma e_4g {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {φ : X → ℝ} (hφ : ContinuousOn φ S) (habs : ∀ y ∈ S, |φ y| = 1) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : φ y = φ x := by
  have hpm : ∀ z ∈ S, φ z = 1 ∨ φ z = -1 := fun z hz => (abs_eq (by norm_num)).mp (habs z hz)
  by_contra hne
  have h0 : (0 : ℝ) ∈ Set.Icc (min (φ x) (φ y)) (max (φ x) (φ y)) := by
    rcases hpm x hx with h1 | h1 <;> rcases hpm y hy with h2 | h2
    · exact False.elim (hne (h2.trans h1.symm))
    · simp [h1, h2]
    · simp [h1, h2]
    · exact False.elim (hne (h2.trans h1.symm))
  have himg : (0 : ℝ) ∈ φ '' S := by
    rcases le_total (φ x) (φ y) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at h0
      exact (hS.image φ hφ).Icc_subset (mem_image_of_mem φ hx) (mem_image_of_mem φ hy) h0
    · rw [min_eq_right hle, max_eq_left hle] at h0
      exact (hS.image φ hφ).Icc_subset (mem_image_of_mem φ hy) (mem_image_of_mem φ hx) h0
  rcases himg with ⟨z, hz, hz0⟩
  have := habs z hz; rw [hz0, abs_zero] at this; norm_num at this
lemma o_4h {d : ℕ} (I : Fin d ↪o Fin d) : I = (RelEmbedding.refl (· ≤ ·) : Fin d ↪o Fin d) := by
  refine o_5 (f := I) (g := (RelEmbedding.refl (· ≤ ·) : Fin d ↪o Fin d)) ?_
  have hfin : (Finset.univ.image I : Finset (Fin d)) = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_image_of_injective _ I.injective, Finset.card_univ, Fintype.card_fin])
  simpa using congrArg (fun s : Finset (Fin d) => (s : Set (Fin d))) hfin
lemma i_4i (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (hd : 1 ≤ d) {volN : ScalarForm d N d} (hvolN : IsVolumeForm d N volN) :
    IsCoclosed d N volN d volN := by
  obtain ⟨sα, hsα⟩ := e_2c d N hvolN le_rfl hvolN.1
  have hsα_one : ∀ (y : N) (u : Fin (d - d) → TangentSpace 𝓘(ℝ, Euc d) y), sα y u = 1 := by
    intro y u
    rcases hsα.2 with ⟨h, hc⟩
    let b := s_1e d N y
    rw [e_s h b (volN y) (hvolN.2 y b) _ _ (hc y b)]
    simp only [s_k, LinearMap.coe_mk, AddHom.coe_mk, a_6, AlternatingMap.smul_apply, smul_eq_mul, b_2]
    rw [Finset.sum_eq_single ((RelEmbedding.refl (· ≤ ·) : Fin d ↪o Fin d))]
    · have hsp : s_e h ((RelEmbedding.refl (· ≤ ·) : Fin d ↪o Fin d)) = 1 := by
        ext i
        obtain ⟨j, rfl⟩ : ∃ j : Fin d, Fin.cast h (Fin.castAdd (d - d) j) = i := ⟨Fin.cast (by omega) i, by ext; simp⟩
        simp [s_e]
      have : IsEmpty (Fin (d - d)) := ⟨fun i => by have := i.2; omega⟩
      have hdet : (Matrix.of fun i j : Fin (d - d) =>
          inner ℝ (b (c_b ((RelEmbedding.refl (· ≤ ·) : Fin d ↪o Fin d)) j)) (u i)).det = 1 :=
        Matrix.det_isEmpty
      have hsq : volN y b * volN y b = 1 := by
        have h1 : |volN y b| ^ 2 = 1 := by rw [hvolN.2 y b]; norm_num
        rwa [sq_abs, sq] at h1
      have hrefl : (b ∘ ((RelEmbedding.refl (· ≤ ·) : Fin d ↪o Fin d) : Fin d → Fin d)) = b := rfl
      rw [hsp, Perm.sign_one, hdet, hrefl]; simp [hsq]
    · intro I _ hne; exact False.elim (hne (o_4h I))
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hzero_sm : ∀ m : ℕ, IsSmoothForm d N m (0 : ScalarForm d N m) := fun _ _ _ _ => contMDiffAt_const
  have hds : IsExtDeriv d N (d - d) sα 0 := by
    refine ⟨hzero_sm _, fun y X _ => ?_⟩
    have hbr : cartanBracketSum d N y (d - d) (sα y) X = 0 := by
      have hgen : ∀ (m : ℕ), m = 0 → ∀ (η : TangentSpace 𝓘(ℝ, Euc d) y [⋀^Fin m]→ₗ[ℝ] ℝ)
          (Y : Fin (m + 1) → ∀ z : N, TangentSpace 𝓘(ℝ, Euc d) z),
          cartanBracketSum d N y m η Y = 0 := by rintro m rfl _ _; rfl
      exact hgen (d - d) (Nat.sub_self d) (sα y) X
    rw [hbr, add_zero]
    symm; refine Finset.sum_eq_zero fun i _ => ?_
    have hc : (fun z => sα z (i.removeNth fun t => X t z)) = fun _ => (1 : ℝ) := funext fun z => hsα_one z _
    have h0 : mvfderiv 𝓘(ℝ, Euc d) (fun _ : N => (1 : ℝ)) y (X i y) = 0 := DFunLike.congr_fun
        (hasMFDerivAt_const (I := 𝓘(ℝ, Euc d)) (I' := 𝓘(ℝ, ℝ)) (1 : ℝ) y).mfderiv (X i y)
    rw [hc, h0, mul_zero]
  have hsds : IsHodgeStar d N volN (d - d + 1) 0 0 := by
    refine ⟨hzero_sm _, ⟨by omega, fun y b β v => ?_⟩⟩
    simp [wedgeEval, formInner]
  exact ⟨0, ⟨sα, 0, 0, by omega, hsα, hds, hsds, fun _ _ => by simp⟩, rfl⟩
lemma i_4j (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {volN : ScalarForm d N d} (hvolN : IsVolumeForm d N volN)
    {connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type)}
    (hLC : IsLeviCivita d N connN) (q : N) :
    i_4a d N connN d volN q := by
  have : IsManifold 𝓘(ℝ, Euc d) 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) 1 (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  let e := chartAt (Euc d) q
  have hq : q ∈ e.source := mem_chart_source (Euc d) q
  let F : Fin d → ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y := fun a => l_1x d N q a
  have hF_sm : ∀ a, ∀ y ∈ e.source, IsSmoothVecAt d N (F a) y := fun a y hy => (l_1y d N q).1 a hy
  have hF_on : ∀ y ∈ e.source, Orthonormal ℝ (fun a => F a y) := fun y hy => (l_1y d N q).2 hy
  have hskew : ∀ a (w : TangentSpace 𝓘(ℝ, Euc d) q), inner ℝ (F a q) (connN (F a) q w) = 0 := by
    intro a w
    let W := c_1i d N q (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e q w)
    have hW_sm : IsSmoothVecAt d N W q := c_1l d N q q hq _
    have hW_at : W q = w := DFunLike.congr_fun (m_1g d N q q hq) w
    have hmet := (connN.isMetricCompatible_iff.mp hLC.2.1) (hW_sm.mdifferentiableAt (by simp))
      ((hF_sm a q hq).mdifferentiableAt (by simp))
      ((hF_sm a q hq).mdifferentiableAt (by simp))
    have hconst : (fun y => inner ℝ (F a y) (F a y)) =ᶠ[𝓝 q] fun _ => (1 : ℝ) := by
      filter_upwards [e.open_source.mem_nhds hq] with y hy
      simpa using orthonormal_iff_ite.mp (hF_on y hy) a a
    have h0 : mvfderiv 𝓘(ℝ, Euc d) (fun y => inner ℝ (F a y) (F a y)) q (W q) = 0 :=
      DFunLike.congr_fun (hconst.mfderiv_eq.trans
        (hasMFDerivAt_const (I := 𝓘(ℝ, Euc d)) (I' := 𝓘(ℝ, ℝ)) (1 : ℝ) q).mfderiv) (W q)
    change mvfderiv 𝓘(ℝ, Euc d) (fun y => inner ℝ (F a y) (F a y)) q (W q) =
      inner ℝ (connN (F a) q (W q)) (F a q) + inner ℝ (F a q) (connN (F a) q (W q)) at hmet
    rw [h0, hW_at] at hmet
    have hcomm : inner ℝ (connN (F a) q w) (F a q) = inner ℝ (F a q) (connN (F a) q w) := real_inner_comm _ _
    linarith
  have hvol_const : (fun y => volN y (fun a => F a y)) =ᶠ[𝓝 q] fun _ => volN q (fun a => F a q) := by
    let φ : N → ℝ := fun y => volN y (fun a => F a y)
    have hφ_sm : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ q := hvolN.1 q F fun a => hF_sm a q hq
    have hcd1 : ContDiffAt ℝ (1 : ℕ) (φ ∘ e.symm) (e q) := by
      have h1 : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ (e.symm (e q)) := by rwa [e.left_inv hq]
      exact ((h1.comp (e q) ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := q)
        ).contMDiffAt (e.open_target.mem_nhds (e.map_source hq)))).contDiffAt).of_le (by simp)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (e.open_target.mem_nhds (e.map_source hq)) (hcd1.eventually (by simp)))
    have hcon : ContinuousOn (φ ∘ e.symm) (Metric.ball (e q) r) :=
      fun u hu => (show ContDiffAt ℝ (1 : ℕ) (φ ∘ e.symm) u from (hball hu).2).continuousAt.continuousWithinAt
    have habs : ∀ u ∈ Metric.ball (e q) r, |(φ ∘ e.symm) u| = 1 := fun u hu => by
      have hz : e.symm u ∈ e.source := e.map_target (hball hu).1
      have heqF : (fun a => F a (e.symm u)) = l_1z d N q hz := funext fun a => (l_20 d N q hz a).symm
      simpa only [φ, comp_apply, heqF] using hvolN.2 (e.symm u) (l_1z d N q hz)
    have hpre := (e.continuousOn.continuousAt (e.open_source.mem_nhds hq)).preimage_mem_nhds
      (Metric.ball_mem_nhds (e q) hr)
    filter_upwards [e.open_source.mem_nhds hq, hpre] with y hy hye
    have heq := e_4g (convex_ball (e q) r).isPreconnected hcon habs (Metric.mem_ball_self hr) hye
    simpa only [comp_apply, e.left_inv hy, e.left_inv hq] using heq
  refine i_4c d N connN hvolN.1 F (fun a => hF_sm a q hq) (fun Y hY => ⟨fun a y => inner ℝ (F a y) (Y y),
      fun a => i_1t d N (hF_sm a q hq) hY, ?_⟩) ?_
  · filter_upwards [e.open_source.mem_nhds hq] with y hy
    simpa only [F, l_20] using ((l_1z d N q hy).sum_repr' (Y y)).symm
  · intro idx w
    by_cases hinj : Injective idx
    · let τ : Perm (Fin d) := Equiv.ofBijective idx (Finite.injective_iff_bijective.mp hinj)
      have hev : (fun y => volN y (fun i => F (idx i) y)) =ᶠ[𝓝 q]
          fun _ => ((Perm.sign τ : ℤ) : ℝ) * volN q (fun a => F a q) :=
        hvol_const.mono fun y hy => by
          have hp := (volN y).map_perm (fun a => F a y) τ
          simp only [Units.smul_def, zsmul_eq_mul] at hp
          exact hp.trans (congrArg _ hy)
      have hlhs : mvfderiv 𝓘(ℝ, Euc d) (fun y => volN y (fun i => F (idx i) y)) q w = 0 :=
        DFunLike.congr_fun (hev.mfderiv_eq.trans (hasMFDerivAt_const (I := 𝓘(ℝ, Euc d)) (I' := 𝓘(ℝ, ℝ)) _ q).mfderiv) w
      rw [hlhs]; symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hexp : connN (F (idx i)) q w = ∑ b : Fin d, inner ℝ (F b q) (connN (F (idx i)) q w) • F b q := by
        simpa only [F, l_20] using ((l_1z d N q hq).sum_repr' (connN (F (idx i)) q w)).symm
      let L : TangentSpace 𝓘(ℝ, Euc d) q →ₗ[ℝ] ℝ := {
          toFun := fun u => volN q (update (fun j => F (idx j) q) i u)
          map_add' := fun u₁ u₂ => (volN q).map_update_add _ i u₁ u₂
          map_smul' := fun r u => by rw [(volN q).map_update_smul, RingHom.id_apply] }
      change L (connN (F (idx i)) q w) = 0
      rw [hexp, map_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [map_smul, smul_eq_mul]
      by_cases hb : b = idx i
      · rw [hb, hskew (idx i) w, zero_mul]
      · obtain ⟨j, hj⟩ : ∃ j, idx j = b := τ.surjective b
        have hji : j ≠ i := fun he => hb (hj.symm.trans (congrArg idx he))
        have h0 : L (F b q) = 0 := (volN q).map_eq_zero_of_eq _ (by rw [update_self, update_of_ne hji, hj]) hji.symm
        rw [h0, mul_zero]
    · obtain ⟨i₁, i₂, hi_eq, hi_ne⟩ := Function.not_injective_iff.mp hinj
      have hlhs : mvfderiv 𝓘(ℝ, Euc d) (fun y => volN y (fun i => F (idx i) y)) q w = 0 := by
        have h0 : (fun y => volN y (fun i => F (idx i) y)) = fun _ => (0 : ℝ) :=
          funext fun y => (volN y).map_eq_zero_of_eq _ (by rw [hi_eq]) hi_ne
        rw [h0]
        exact DFunLike.congr_fun (hasMFDerivAt_const (I := 𝓘(ℝ, Euc d)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) q).mfderiv w
      rw [hlhs]; symm
      have hrest : ∀ i : Fin d, i ≠ i₁ → i ≠ i₂ →
          volN q (update (fun j => F (idx j) q) i (connN (F (idx i)) q w)) = 0 :=
        fun i h1 h2 => (volN q).map_eq_zero_of_eq _ (by simp [h1.symm, h2.symm, hi_eq]) hi_ne
      let u := connN (F (idx i₁)) q w
      have hu2 : connN (F (idx i₂)) q w = u := by dsimp only [u]; rw [hi_eq]
      have hsum2 : (∑ i : Fin d, volN q (update (fun j => F (idx j) q) i (connN (F (idx i)) q w))) = volN q (update (fun j => F (idx j) q) i₁ u) + volN q (update (fun j => F (idx j) q) i₂ u) := by
        classical
        rw [← Finset.sum_subset (s₁ := {i₁, i₂}) (Finset.subset_univ _) (fun i _ hi => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            exact hrest i hi.1 hi.2),
          Finset.sum_pair hi_ne, hu2]
      rw [hsum2]
      have hsw : update (fun j => F (idx j) q) i₂ u = update (fun j => F (idx j) q) i₁ u ∘ Equiv.swap i₁ i₂ := by
        ext j
        have hne' : i₂ ≠ i₁ := Ne.symm hi_ne
        by_cases h1 : j = i₁
        · rw [h1]; simp [hi_ne, hne', hi_eq]
        · by_cases h2 : j = i₂
          · rw [h2]; simp
          · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hsw, (volN q).map_perm, Perm.sign_swap hi_ne]; simp
lemma c_4k (d : ℕ) (M N : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {volM : ScalarForm d M d} (hvolM : IsVolumeForm d M volM) {volN : ScalarForm d N d} (hvolN : IsVolumeForm d N volN)
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f) (hd : 1 ≤ d) (hP1 : Property1 d M N volM volN f d)
    {connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type)}
    {connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x)}
    {connExt : (∀ z : M, ⋀[ℝ]^d (TangentSpace 𝓘(ℝ, Euc d) (f z))) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] ⋀[ℝ]^d (TangentSpace 𝓘(ℝ, Euc d) (f x))}
    {δΦ : BundleForm d M N f d (d - 1)}
    (hLC : IsLeviCivita d N connN) (hF : IsPullbackConnection d M N f connN connF)
    (hE : IsExtPowerConnection d M N f d connF connExt)
    (hcodΦ : IsCovCodifferential d M N volM f d connExt (wedgeDf d M N f d) δΦ) :
    δΦ = 0 := by
  rcases hP1 volN hvolN.1 (i_4i d N hd hvolN) with ⟨δαM, hcodM, rfl⟩
  funext p; refine AlternatingMap.ext fun v => ?_
  have hpair := c_4f d M N hvolM hf hF hE hvolN.1 (i_4j d N hvolN hLC (f p)) hcodM hcodΦ v
  change 0 = f_49 (volN (f p)) (δΦ p v) at hpair
  let b := s_1e d N (f p)
  have hex := e_z b d (δΦ p v)
  rw [Finset.sum_eq_single ((RelEmbedding.refl (· ≤ ·) : Fin d ↪o Fin d)) (fun I _ hne => False.elim (hne (o_4h I)))
    (fun h0 => absurd (Finset.mem_univ _) h0)] at hex
  have hval : f_49 (volN (f p)) (δΦ p v) =
      extPowerInnerLinear d (δΦ p v) (ιMulti ℝ d b) * volN (f p) b :=
    (congrArg (f_49 (volN (f p))) hex).trans ((LinearMap.map_smul (f_49 (volN (f p))) _ _).trans
        (congrArg (_ * ·) (formDual_ιMulti (volN (f p)) b)))
  rw [hval] at hpair
  have hvb : volN (f p) b ≠ 0 := fun h0 => by
    have := hvolN.2 (f p) b; rw [h0, abs_zero] at this; norm_num at this
  have hc0 : extPowerInnerLinear d (δΦ p v) (ιMulti ℝ d b) = 0 := (mul_eq_zero.mp hpair.symm).resolve_right hvb
  change δΦ p v = 0
  rw [hex]; change extPowerInnerLinear d (δΦ p v) (ιMulti ℝ d b) • _ = 0
  rw [hc0, zero_smul]
lemma w_4l {V : Type*} [AddCommGroup V] [Module ℝ V] {m n : ℕ} (hw : 1 + m = n) (hn : n = m + 1) (ea : V [⋀^Fin 1]→ₗ[ℝ] ℝ) (β : V [⋀^Fin m]→ₗ[ℝ] ℝ) (u : Fin (m + 1) → V) : w_i hw ea β (u ∘ Fin.cast hn) =
      ∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) * ea (fun _ => u i) * β (i.removeNth u) := by
  subst hn
  change wedgeEval hw ea β u = _
  let cycFun : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) := fun i => Fin.cases i (fun j => i.succAbove j)
  have hcyc_inj : ∀ i, Injective (cycFun i) := fun i a b => by
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
    · intro _; rfl
    · intro hab; exact False.elim ((Fin.succAbove_ne i b') hab.symm)
    · intro hab; exact False.elim ((Fin.succAbove_ne i a') hab)
    · intro hab; exact congrArg Fin.succ (Fin.succAbove_right_injective hab)
  let cyc : Fin (m + 1) → Perm (Fin (m + 1)) :=
    fun i => Equiv.ofBijective (cycFun i) (Finite.injective_iff_bijective.mp (hcyc_inj i))
  have hcyc_sign : ∀ i : Fin (m + 1), ((Perm.sign (cyc i) : ℤ) : ℝ) = (-1 : ℝ) ^ (i : ℕ) := fun i => by
    let b := e_1b (m + 1)
    let ω₀ : Euc (m + 1) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ := b_1 b ((RelEmbedding.refl (· ≤ ·) : Fin (m + 1) ↪o Fin (m + 1)))
    have hωb : ω₀ b = 1 := by
      have hid : (Matrix.of fun p q : Fin (m + 1) => inner ℝ (b q) (b p)) = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
        ext p q; simp [orthonormal_iff_ite.mp b.orthonormal, Matrix.one_apply, eq_comm]
      change (Matrix.of fun p q : Fin (m + 1) => inner ℝ (b q) (b p)).det = 1
      rw [hid, Matrix.det_one]
    have h1 : ω₀ (b ∘ cyc i) = ((Perm.sign (cyc i) : ℤ) : ℝ) := by
      rw [ω₀.map_perm, hωb, Units.smul_def, zsmul_eq_mul, mul_one]
    have hcons : (b ∘ cyc i : Fin (m + 1) → Euc (m + 1)) = Fin.cons (b i) (i.removeNth b) := by
      ext l; refine Fin.cases rfl (fun _ => rfl) l
    have hins : i_2e ⟨(i : ℕ), i.isLt⟩ (b i) (i.removeNth b) = b := by
      refine funext fun t => ?_; dsimp only [i_2e]
      by_cases h1 : (t : ℕ) < (i : ℕ)
      · rw [dif_pos h1]
        change b (i.succAbove ⟨(t : ℕ), by omega⟩) = b t
        let j1 : Fin m := ⟨(t : ℕ), by omega⟩
        have hlt : j1.castSucc < i := Fin.lt_def.mpr h1
        have hv := congrArg Fin.val (i.succAbove_of_castSucc_lt j1 hlt)
        exact congrArg b (Fin.ext (by simpa [j1] using hv))
      · rw [dif_neg h1]
        by_cases h2 : (t : ℕ) = (i : ℕ)
        · rw [dif_pos h2]; exact congrArg b (Fin.ext h2).symm
        · rw [dif_neg h2]
          let j2 : Fin m := ⟨(t : ℕ) - 1, by have := t.2; omega⟩
          have hle : i ≤ j2.castSucc := Fin.le_def.mpr (by change (i : ℕ) ≤ (t : ℕ) - 1; omega)
          have hv := congrArg Fin.val (i.succAbove_of_le_castSucc j2 hle)
          exact congrArg b (Fin.ext (by
            have hv' : (i.succAbove j2 : ℕ) = ((t : ℕ) - 1) + 1 := hv
            change (i.succAbove j2 : ℕ) = (t : ℕ)
            rw [hv']
            have hpos : (i : ℕ) < (t : ℕ) := Nat.lt_of_le_of_ne (Nat.not_lt.mp h1) (Ne.symm h2)
            omega))
    have h2 := a_2f ω₀ (b i) (i.removeNth b) (i : ℕ) i.isLt
    rw [hins, hωb, smul_eq_mul, mul_one] at h2
    exact h1.symm.trans ((congrArg ω₀ hcons).trans h2)
  let emb : Perm (Fin m) → Perm (Fin (m + 1)) := fun τ => Perm.decomposeFin.symm (0, τ)
  have hemb0 : ∀ τ, emb τ 0 = 0 := fun τ => Perm.decomposeFin_symm_apply_zero 0 τ
  have hembS : ∀ τ (j : Fin m), emb τ j.succ = (τ j).succ := fun τ j => by simp [emb]
  have hemb_sign : ∀ τ, Perm.sign (emb τ) = Perm.sign τ := fun τ => by simp [emb]
  let φ : Fin (m + 1) × Perm (Fin m) → Perm (Fin (m + 1)) := fun p => cyc p.1 * emb p.2
  have hφ0 : ∀ p, φ p 0 = p.1 := fun ⟨i, τ⟩ => by
    simp [φ, Perm.mul_apply, hemb0, cyc, cycFun]
  have hφS : ∀ p (j : Fin m), φ p j.succ = p.1.succAbove (p.2 j) := fun ⟨i, τ⟩ j => by
    simp [φ, Perm.mul_apply, hembS, cyc, cycFun]
  have hφ_inj : Injective φ := by
    intro ⟨i₁, τ₁⟩ ⟨i₂, τ₂⟩ he
    have hi : i₁ = i₂ := (hφ0 (i₁, τ₁)).symm.trans ((congrArg (· 0) he).trans (hφ0 (i₂, τ₂)))
    subst hi
    refine Prod.ext rfl (Equiv.ext fun j => Fin.succAbove_right_injective (p := i₁) ?_)
    exact (hφS (i₁, τ₁) j).symm.trans ((congrArg (· j.succ) he).trans (hφS (i₁, τ₂) j))
  have hφ_bij : Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
      simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]⟩
  let eqv := Equiv.ofBijective φ hφ_bij
  dsimp only [wedgeEval]
  have hc0 : ∀ i : Fin 1, Fin.cast hw (Fin.castAdd m i) = 0 := fun i => by ext; simp
  have hcS : ∀ j : Fin m, Fin.cast hw (Fin.natAdd 1 j) = j.succ := fun j => by
    ext; simp [Fin.val_succ]
  rw [← Fintype.sum_equiv eqv _ (fun σ => ((Perm.sign σ : ℤ) : ℝ) *
        ea (fun l => u (σ (Fin.cast hw (Fin.castAdd m l)))) *
        β (fun j => u (σ (Fin.cast hw (Fin.natAdd 1 j))))) (fun _ => rfl),
    Fintype.sum_prod_type]
  have hinner : ∀ i : Fin (m + 1), (∑ τ : Perm (Fin m), ((Perm.sign (eqv (i, τ)) : ℤ) : ℝ) * ea (fun l => u (eqv (i, τ) (Fin.cast hw (Fin.castAdd m l)))) * β (fun j => u (eqv (i, τ) (Fin.cast hw (Fin.natAdd 1 j))))) =
      (m.factorial : ℝ) * (((-1 : ℝ) ^ (i : ℕ)) * ea (fun _ => u i) * β (i.removeNth u)) := by
    intro i
    have hterm : ∀ τ : Perm (Fin m), ((Perm.sign (eqv (i, τ)) : ℤ) : ℝ) * ea (fun l => u (eqv (i, τ) (Fin.cast hw (Fin.castAdd m l)))) * β (fun j => u (eqv (i, τ) (Fin.cast hw (Fin.natAdd 1 j)))) =
        ((-1 : ℝ) ^ (i : ℕ)) * ea (fun _ => u i) * β (i.removeNth u) := fun τ => by
      have hsgn : ((Perm.sign (eqv (i, τ)) : ℤ) : ℝ) = ((-1 : ℝ) ^ (i : ℕ)) * ((Perm.sign τ : ℤ) : ℝ) := by
        change ((Perm.sign (cyc i * emb τ) : ℤ) : ℝ) = _
        rw [Perm.sign_mul, Units.val_mul, Int.cast_mul, hemb_sign, hcyc_sign]
      have hea : (fun l : Fin 1 => u (eqv (i, τ) (Fin.cast hw (Fin.castAdd m l)))) =
          fun _ => u i := funext fun l => by rw [hc0 l]; exact congrArg u (hφ0 (i, τ))
      have hβf : (fun j : Fin m => u (eqv (i, τ) (Fin.cast hw (Fin.natAdd 1 j)))) =
          i.removeNth u ∘ τ := funext fun j => by
        rw [hcS j]; exact congrArg u (hφS (i, τ) j)
      have hsq : ((Perm.sign τ : ℤ) : ℝ) * ((Perm.sign τ : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> simp [h]
      rw [hsgn, hea, hβf, β.map_perm, Units.smul_def, zsmul_eq_mul]
      calc ((-1 : ℝ) ^ (i : ℕ) * (Perm.sign τ : ℤ)) * ea (fun _ => u i) * ((Perm.sign τ : ℤ) * β (i.removeNth u))
          = (((Perm.sign τ : ℤ) : ℝ) * (Perm.sign τ : ℤ)) *
              ((-1 : ℝ) ^ (i : ℕ) * ea (fun _ => u i) * β (i.removeNth u)) := by ring
        _ = _ := by rw [hsq, one_mul]
    rw [Finset.sum_congr rfl fun τ _ => hterm τ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner, ← Finset.mul_sum]
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp only [Nat.factorial_one, one_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
lemma l_4m {d : ℕ} (ℓ : Euc d →L[ℝ] ℝ) {G : Euc d → ℝ} (hG : ContDiffAt ℝ ∞ G 0) (hdG : HasFDerivAt G (0 : Euc d →L[ℝ] ℝ) 0) (v : Euc d) : fderiv ℝ (fun y => ℓ y * G y) 0 v = ℓ v * G 0 ∧
      HasFDerivAt (fun y => fderiv ℝ (fun y' => ℓ y' * G y') y v) (0 : Euc d →L[ℝ] ℝ) 0 := by
  have hd0 : HasFDerivAt (fun y => ℓ y * G y) (ℓ 0 • (0 : Euc d →L[ℝ] ℝ) + G 0 • ℓ) 0 := ℓ.hasFDerivAt.mul hdG
  refine ⟨by rw [hd0.fderiv]; simp [mul_comm], ?_⟩
  have hG2 : ContDiffAt ℝ (2 : ℕ) G 0 := hG.of_le (WithTop.coe_le_coe.mpr le_top)
  have hev : (fun y => fderiv ℝ (fun y' => ℓ y' * G y') y v) =ᶠ[𝓝 0] fun y => ℓ v * G y + ℓ y * fderiv ℝ G y v := by
    filter_upwards [hG2.eventually (by simp)] with y hy
    have hdy := ℓ.hasFDerivAt.mul (hy.differentiableAt (by simp)).hasFDerivAt
    have hv := DFunLike.congr_fun hdy.fderiv v
    change fderiv ℝ (fun y' => ℓ y' * G y') y v = ℓ y * fderiv ℝ G y v + G y * ℓ v at hv
    linarith
  have hdG_diff : DifferentiableAt ℝ (fun y => fderiv ℝ G y v) 0 :=
    ((hG2.fderiv_right (m := (1 : ℕ)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have ht1 : HasFDerivAt (fun y => ℓ v * G y) (0 : Euc d →L[ℝ] ℝ) 0 := by
    simpa using hdG.const_mul (ℓ v)
  have ht2 : HasFDerivAt (fun y => ℓ y * fderiv ℝ G y v) (0 : Euc d →L[ℝ] ℝ) 0 := by
    have h := ℓ.hasFDerivAt.mul hdG_diff.hasFDerivAt
    have h0 : fderiv ℝ G 0 v = 0 := by rw [hdG.fderiv]; rfl
    have hl0 : ℓ 0 • fderiv ℝ (fun y => fderiv ℝ G y v) 0 + fderiv ℝ G 0 v • ℓ = 0 := by
      rw [map_zero, h0, zero_smul, zero_smul, add_zero]
    rwa [hl0] at h
  have ht12 := ht1.add ht2
  rw [add_zero] at ht12
  exact ht12.congr_of_eventuallyEq hev
lemma h_4n {d n : ℕ} (M : Fin n → Fin n → Euc d → ℝ) (hM : ∀ i j, HasFDerivAt (M i j) (0 : Euc d →L[ℝ] ℝ) 0) : HasFDerivAt (fun y => (Matrix.of fun i j => M i j y).det) (0 : Euc d →L[ℝ] ℝ) 0 := by
  have hprod : ∀ (σ : Perm (Fin n)) (s : Finset (Fin n)), HasFDerivAt (fun y => ∏ i ∈ s, M (σ i) i y) (0 : Euc d →L[ℝ] ℝ) 0 := by
    intro σ s; induction s using Finset.induction_on with
    | empty => simpa using hasFDerivAt_const (1 : ℝ) (0 : Euc d)
    | insert a s ha ih =>
      have h := (hM (σ a) a).mul ih
      simp only [smul_zero, add_zero] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => Finset.prod_insert ha)
  have hsum : HasFDerivAt (fun y => ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M (σ i) i y) (0 : Euc d →L[ℝ] ℝ) 0 := by
    have h := HasFDerivAt.sum fun (σ : Perm (Fin n)) (_ : σ ∈ Finset.univ) =>
      (hprod σ Finset.univ).const_mul ((Perm.sign σ : ℤ) : ℝ)
    simp only [smul_zero, Finset.sum_const_zero] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [Finset.sum_apply])
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun _ => by
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul])
lemma h_4o {d : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → Euc d → ℝ) (hu : ∀ i ∈ s, HasFDerivAt (u i) (0 : Euc d →L[ℝ] ℝ) 0) : HasFDerivAt (fun y => ∏ i ∈ s, u i y) (0 : Euc d →L[ℝ] ℝ) 0 := by
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) (0 : Euc d)
  | insert a s ha ih =>
    have h := (hu a (Finset.mem_insert_self a s)).mul (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))
    simp only [smul_zero, add_zero] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => Finset.prod_insert ha)
lemma n_4p {d : ℕ} (u₁ u₂ h : Fin d → Fin d → Euc d → ℝ) (γ : Fin d → Fin d → Fin d → ℝ) (b c : Fin d) (hu₁0 : ∀ p, u₁ p b 0 = if p = b then 1 else 0) (hu₂0 : ∀ s, u₂ s c 0 = if s = c then 1 else 0)
    (hh0 : ∀ p s, h p s 0 = if p = s then 1 else 0)
    (hu₁d : ∀ p, HasFDerivAt (u₁ p b) (- ∑ i : Fin d, γ i b p • innerSL ℝ (e_1b d i)) 0)
    (hu₂d : ∀ s, HasFDerivAt (u₂ s c) (- ∑ i : Fin d, γ i c s • innerSL ℝ (e_1b d i)) 0)
    (hhd : ∀ p s, ∃ L : Euc d →L[ℝ] ℝ, HasFDerivAt (h p s) L 0 ∧ ∀ a, L (e_1b d a) = γ a p s + γ a s p) :
    HasFDerivAt (fun y => ∑ p : Fin d, ∑ s : Fin d, u₁ p b y * u₂ s c y * h p s y) (0 : Euc d →L[ℝ] ℝ) 0 := by
  choose Lh hLh hLh_val using hhd
  have hs := HasFDerivAt.sum fun (p : Fin d) (_ : p ∈ Finset.univ) =>
    HasFDerivAt.sum fun (s : Fin d) (_ : s ∈ Finset.univ) => ((hu₁d p).mul (hu₂d s)).mul (hLh p s)
  have hsum_a : ∀ a x y : Fin d, ((- ∑ i : Fin d, γ i x y • innerSL ℝ (e_1b d i)) : Euc d →L[ℝ] ℝ) (e_1b d a) = - γ a x y := fun a x y => by
    simp [innerSL_apply_apply, orthonormal_iff_ite.mp (e_1b d).orthonormal]
  refine (hs.congr_of_eventuallyEq (Eventually.of_forall fun _ => by
    simp [Finset.sum_apply])).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  rw [← (e_1b d).sum_repr' v, map_sum, zero_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_smul, smul_eq_mul, mul_eq_zero]; right
  simp only [FunLike.coe_sum, Finset.sum_apply]
  have hps_eq : ∀ p s : Fin d, (((u₁ p b * u₂ s c) 0 • Lh p s + h p s 0 • (u₁ p b 0 • (- ∑ i : Fin d, γ i c s • innerSL ℝ (e_1b d i)) + u₂ s c 0 • (- ∑ i : Fin d, γ i b p • innerSL ℝ (e_1b d i)))) : Euc d →L[ℝ] ℝ) (e_1b d a) =
      ((if p = b then 1 else 0) * ((if s = c then 1 else 0) * (γ a p s + γ a s p))) +
      ((if p = b then 1 else 0) * ((if p = s then 1 else 0) * (- γ a c s))) +
      ((if s = c then 1 else 0) * ((if p = s then 1 else 0) * (- γ a b p))) := fun p s => by
    simp only [add_apply, smul_apply, Pi.mul_apply, smul_eq_mul,
      hu₁0 p, hu₂0 s, hh0 p s, hLh_val p s a, hsum_a a b p, hsum_a a c s]
    ring
  simp_rw [hps_eq, Finset.sum_add_distrib]
  have hs1 : (∑ p : Fin d, ∑ s : Fin d,
      (if p = b then (1 : ℝ) else 0) * ((if s = c then 1 else 0) * (γ a p s + γ a s p))) =
      γ a b c + γ a c b := by simp
  have hs2 : (∑ p : Fin d, ∑ s : Fin d, (if p = b then (1 : ℝ) else 0) * ((if p = s then 1 else 0) * (- γ a c s))) =
      - γ a c b := by simp
  have hs3 : (∑ p : Fin d, ∑ s : Fin d, (if s = c then (1 : ℝ) else 0) * ((if p = s then 1 else 0) * (- γ a b p))) = - γ a b c := by
    rw [Finset.sum_comm]; simp
  rw [hs1, hs2, hs3]; ring
lemma n_4q (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type)}
    (hLC : IsLeviCivita d N connN) (q : N) {r : ℝ} (hr : 0 < r) {ψ : Euc d → N} (hψ0 : ψ 0 = q)
    (hψ_at : ∀ y ∈ Metric.ball (0 : Euc d) (3 * r), ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ ψ y)
    {ψinv : N → Euc d} {V : Set N} (hqV : q ∈ V) (hleft : ∀ y ∈ Metric.ball (0 : Euc d) (3 * r), ψinv (ψ y) = y)
    {gN : Euc d → Euc d →L[ℝ] Euc d →L[ℝ] ℝ}
    (hgN_inner : ∀ y ∈ Metric.ball (0 : Euc d) (3 * r), ∀ u v,
      gN y u v = inner ℝ (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y u) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y v))
    (hgN_fd_b : ∀ b c : Fin d, HasFDerivAt (fun y => gN y (e_1b d b) (e_1b d c)) (0 : Euc d →L[ℝ] ℝ) 0)
    (F : Fin d → ∀ z : N, TangentSpace 𝓘(ℝ, Euc d) z)
    (hF_def : ∀ a z, F a z = mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ (ψinv z) (e_1b d a))
    (hF_sm : ∀ a, ∀ z ∈ V, IsSmoothVecAt d N (F a) z)
    (hF_br : ∀ a b, ∀ z ∈ V, VectorField.mlieBracket 𝓘(ℝ, Euc d) (F a) (F b) z = 0)
    (hF_on : Orthonormal ℝ (fun a => F a q)) :
    ∀ a (w : TangentSpace 𝓘(ℝ, Euc d) q), connN (F a) q w = 0 := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) 1 (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  have : IsManifold 𝓘(ℝ, Euc d) 1 N := IsManifold.of_le (n := ∞) (by simp)
  have h0B3 : (0 : Euc d) ∈ Metric.ball (0 : Euc d) (3 * r) := Metric.mem_ball_self (by positivity)
  have hmet : ∀ a b c : Fin d, inner ℝ (connN (F a) q (F c q)) (F b q) + inner ℝ (F a q) (connN (F b) q (F c q)) = 0 := fun a b c => by
    have hm := (connN.isMetricCompatible_iff.mp hLC.2.1) ((hF_sm c q hqV).mdifferentiableAt (by simp))
      ((hF_sm a q hqV).mdifferentiableAt (by simp))
      ((hF_sm b q hqV).mdifferentiableAt (by simp))
    change mvfderiv 𝓘(ℝ, Euc d) (fun z => inner ℝ (F a z) (F b z)) q (F c q) = _ at hm
    let hfn : N → ℝ := fun z => inner ℝ (F a z) (F b z)
    have hcomp_ev : hfn ∘ ψ =ᶠ[𝓝 0] fun y => gN y (e_1b d a) (e_1b d b) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0B3] with y hy
      dsimp only [hfn, comp_apply]
      rw [hF_def, hF_def, hleft y hy, hgN_inner y hy]
    have hchain : mvfderiv 𝓘(ℝ, Euc d) hfn q (F c q) = fderiv ℝ (fun y => gN y (e_1b d a) (e_1b d b)) 0 (e_1b d c) := by
      have hFc : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ 0 (e_1b d c) = F c (ψ 0) := by
        rw [hF_def, hleft 0 h0B3]
      have hfn_md : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) hfn (ψ 0) := by
        rw [hψ0]; exact (i_1t d N (hF_sm a q hqV) (hF_sm b q hqV)).mdifferentiableAt (by simp)
      have hc := DFunLike.congr_fun (mfderiv_comp (0 : Euc d) hfn_md ((hψ_at 0 h0B3).mdifferentiableAt (by simp)))
        (e_1b d c)
      have h1 : mvfderiv 𝓘(ℝ, Euc d) (hfn ∘ ψ) 0 (e_1b d c) =
          mvfderiv 𝓘(ℝ, Euc d) hfn (ψ 0) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ 0 (e_1b d c)) := hc
      rw [hFc] at h1
      have h2 : mvfderiv 𝓘(ℝ, Euc d) hfn (ψ 0) (F c (ψ 0)) = mvfderiv 𝓘(ℝ, Euc d) hfn q (F c q) :=
        congrArg (fun x => mvfderiv 𝓘(ℝ, Euc d) hfn x (F c x)) hψ0
      have h3 : mvfderiv 𝓘(ℝ, Euc d) (hfn ∘ ψ) 0 (e_1b d c) = fderiv ℝ (fun y => gN y (e_1b d a) (e_1b d b)) 0 (e_1b d c) := by
        rw [← mfderiv_eq_fderiv]; exact DFunLike.congr_fun hcomp_ev.mfderiv_eq (e_1b d c)
      exact (h1.trans h2).symm.trans h3
    rw [hchain, (hgN_fd_b a b).fderiv, zero_apply] at hm
    exact hm.symm
  have htor : ∀ a b : Fin d, connN (F b) q (F a q) = connN (F a) q (F b q) := fun a b => by
    have ht := (connN.torsion_eq_zero_iff.mp hLC.2.2) ((hF_sm a q hqV).mdifferentiableAt (by simp))
      ((hF_sm b q hqV).mdifferentiableAt (by simp))
    rw [hF_br a b q hqV] at ht
    exact sub_eq_zero.mp ht
  have hinner0 : ∀ a b c : Fin d, inner ℝ (connN (F a) q (F c q)) (F b q) = 0 := fun a b c => by
    have h1 := hmet a b c
    have h2 := hmet b c a
    have h3 := hmet c a b
    have e1 : inner ℝ (F a q) (connN (F b) q (F c q)) =
        inner ℝ (connN (F c) q (F b q)) (F a q) := by rw [htor c b, real_inner_comm]
    have e2 : inner ℝ (F b q) (connN (F c) q (F a q)) =
        inner ℝ (connN (F a) q (F c q)) (F b q) := by rw [htor a c, real_inner_comm]
    have e3 : inner ℝ (F c q) (connN (F a) q (F b q)) =
        inner ℝ (connN (F b) q (F a q)) (F c q) := by rw [htor b a, real_inner_comm]
    linarith
  have := f_1d d N q
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range fun b => F b q) := by
    rw [top_le_iff]
    exact Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hF_on.linearIndependent).trans
        (by rw [Fintype.card_fin, f_1c d N q]))
  let b0 := Module.Basis.mk hF_on.linearIndependent hsp
  let bF := b0.toOrthonormalBasis (by rwa [Module.Basis.coe_mk])
  have hbF : ∀ b, bF b = F b q := fun b => by simp [bF, b0]
  have hFb0 : ∀ a c : Fin d, connN (F a) q (F c q) = 0 := fun a c => by
    rw [← bF.sum_repr' (connN (F a) q (F c q))]
    exact Finset.sum_eq_zero fun b _ => by rw [hbF b, real_inner_comm, hinner0 a b c, zero_smul]
  intro a w
  rw [← bF.sum_repr' w, map_sum]
  exact Finset.sum_eq_zero fun c _ => by rw [map_smul, hbF c, hFb0 a c, smul_zero]
lemma q_4r {d : ℕ} (γ : Fin d → Fin d → Fin d → ℝ) (hγ_sym : ∀ a b c, γ a b c = γ b a c) (Q : Euc d → Euc d) (DQ : Euc d → Euc d →L[ℝ] Euc d) (hQ : Q = fun y => y - ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        ((2 : ℝ)⁻¹ * γ a b c * inner ℝ (e_1b d a) y * inner ℝ (e_1b d b) y) • e_1b d c)
    (hDQ : DQ = fun y => ContinuousLinearMap.id ℝ (Euc d) -
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, (((2 : ℝ)⁻¹ * γ a b c * inner ℝ (e_1b d a) y) • innerSL ℝ (e_1b d b) +
           ((2 : ℝ)⁻¹ * γ a b c * inner ℝ (e_1b d b) y) • innerSL ℝ (e_1b d a)).smulRight
            (e_1b d c)) :
    Q 0 = 0 ∧ DQ 0 = ContinuousLinearMap.id ℝ (Euc d) ∧ ContDiff ℝ ∞ Q ∧ (∀ y, HasFDerivAt Q (DQ y) y) ∧
      (∀ p s : Fin d, HasFDerivAt (fun y => inner ℝ (e_1b d p) (DQ y (e_1b d s)))
        (- ∑ a : Fin d, γ a s p • innerSL ℝ (e_1b d a)) 0) ∧
      ContDiff ℝ ∞ DQ := by
  have hQ0 : Q 0 = 0 := by rw [hQ]; simp [@inner_zero_right ℝ]
  have hDQ0 : DQ 0 = ContinuousLinearMap.id ℝ (Euc d) := by
    rw [hDQ]; ext v; simp [@inner_zero_right ℝ]
  have hQ_cd : ContDiff ℝ ∞ Q := by
    rw [hQ]
    exact contDiff_id.sub (ContDiff.sum fun a _ => ContDiff.sum fun b _ => ContDiff.sum fun c _ =>
      ((contDiff_const.mul (innerSL ℝ (e_1b d a)).contDiff).mul (innerSL ℝ (e_1b d b)).contDiff).smul contDiff_const)
  have hQ_fd : ∀ y : Euc d, HasFDerivAt Q (DQ y) y := fun y => by
    rw [hQ, hDQ]
    refine (hasFDerivAt_id y).sub ?_
    have hterm : ∀ a b c : Fin d, HasFDerivAt (fun w => ((2 : ℝ)⁻¹ * γ a b c * inner ℝ (e_1b d a) w * inner ℝ (e_1b d b) w) • e_1b d c) ((((2 : ℝ)⁻¹ * γ a b c * inner ℝ (e_1b d a) y) • innerSL ℝ (e_1b d b) +
          ((2 : ℝ)⁻¹ * γ a b c * inner ℝ (e_1b d b) y) • innerSL ℝ (e_1b d a)).smulRight
          (e_1b d c)) y := fun a b c => by
      have h1 := (((innerSL ℝ (e_1b d a)).hasFDerivAt (x := y)).const_mul
        ((2 : ℝ)⁻¹ * γ a b c)).mul ((innerSL ℝ (e_1b d b)).hasFDerivAt (x := y))
      refine (h1.smul_const (e_1b d c)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, add_apply,
        innerSL_apply_apply, smul_eq_mul, add_smul, smul_smul]
      exact congrArg₂ (· + ·) (congrArg (· • e_1b d c) (by ring)) (congrArg (· • e_1b d c) (by ring))
    have hs := HasFDerivAt.sum fun (a : Fin d) (_ : a ∈ Finset.univ) =>
      HasFDerivAt.sum fun (b : Fin d) (_ : b ∈ Finset.univ) =>
        HasFDerivAt.sum fun (c : Fin d) (_ : c ∈ Finset.univ) => hterm a b c
    exact hs.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [Finset.sum_apply])
  have hDQ_coord : ∀ (p s : Fin d) (y : Euc d), inner ℝ (e_1b d p) (DQ y (e_1b d s)) = (if p = s then 1 else 0) - ∑ a : Fin d, γ a s p * inner ℝ (e_1b d a) y := by
    intro p s y; rw [hDQ]
    simp only [sub_apply, ContinuousLinearMap.id_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, inner_sub_right, inner_sum, real_inner_smul_right,
      orthonormal_iff_ite.mp (e_1b d).orthonormal]
    congr 1
    have hsimp : ∀ a b : Fin d, (∑ c : Fin d, ((2 : ℝ)⁻¹ * γ a b c * inner ℝ (e_1b d a) y * (if b = s then 1 else 0) + (2 : ℝ)⁻¹ * γ a b c * inner ℝ (e_1b d b) y * (if a = s then 1 else 0)) * (if p = c then 1 else 0)) =
        (2 : ℝ)⁻¹ * γ a b p * inner ℝ (e_1b d a) y * (if b = s then 1 else 0) +
        (2 : ℝ)⁻¹ * γ a b p * inner ℝ (e_1b d b) y * (if a = s then 1 else 0) := fun a b => by
      rw [Finset.sum_eq_single p (fun c _ hc => by simp [hc.symm]) (fun h => absurd (Finset.mem_univ p) h)]; simp
    simp_rw [hsimp, Finset.sum_add_distrib]
    have hs1 : (∑ a : Fin d, ∑ b : Fin d, (2 : ℝ)⁻¹ * γ a b p * inner ℝ (e_1b d a) y * (if b = s then 1 else 0)) =
        ∑ a : Fin d, (2 : ℝ)⁻¹ * γ a s p * inner ℝ (e_1b d a) y :=
      Finset.sum_congr rfl fun a _ => by simp
    have hs2 : (∑ a : Fin d, ∑ b : Fin d, (2 : ℝ)⁻¹ * γ a b p * inner ℝ (e_1b d b) y * (if a = s then 1 else 0)) = ∑ a : Fin d, (2 : ℝ)⁻¹ * γ a s p * inner ℝ (e_1b d a) y := by
      rw [Finset.sum_eq_single s (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ s) h)]
      exact Finset.sum_congr rfl fun a _ => by simp [hγ_sym s a p]
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hDQ_fd : ∀ p s : Fin d, HasFDerivAt (fun y => inner ℝ (e_1b d p) (DQ y (e_1b d s))) (- ∑ a : Fin d, γ a s p • innerSL ℝ (e_1b d a)) 0 := fun p s => by
    rw [funext (hDQ_coord p s)]
    have hs := HasFDerivAt.sum fun (a : Fin d) (_ : a ∈ Finset.univ) =>
      ((innerSL ℝ (e_1b d a)).hasFDerivAt (x := (0 : Euc d))).const_mul (γ a s p)
    have hs' : HasFDerivAt (fun y => ∑ a : Fin d, γ a s p * inner ℝ (e_1b d a) y)
        (∑ a : Fin d, γ a s p • innerSL ℝ (e_1b d a)) 0 :=
      hs.congr_of_eventuallyEq (Eventually.of_forall fun _ => by
        simp [Finset.sum_apply, innerSL_apply_apply])
    exact ((hasFDerivAt_const (if p = s then (1 : ℝ) else 0) (0 : Euc d)).sub hs').congr_fderiv (zero_sub _)
  have hDQ_smooth : ContDiff ℝ ∞ DQ := by
    rw [hDQ]
    exact contDiff_const.sub (ContDiff.sum fun a _ => ContDiff.sum fun b _ => ContDiff.sum fun c _ =>
      ((ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d)).flip (e_1b d c)).contDiff.comp
        (((contDiff_const.mul (innerSL ℝ (e_1b d a)).contDiff).smul contDiff_const).add
         ((contDiff_const.mul (innerSL ℝ (e_1b d b)).contDiff).smul contDiff_const)))
  exact ⟨hQ0, hDQ0, hQ_cd, hQ_fd, hDQ_fd, hDQ_smooth⟩
lemma p_4s (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] {B3 : Set (Euc d)} (hB3_open : IsOpen B3) {V : Set N} {ψ : Euc d → N} {ψinv : N → Euc d}
    (hψ_maps : MapsTo ψ B3 V) (hψinv_maps : MapsTo ψinv V B3)
    (hleft : ∀ y ∈ B3, ψinv (ψ y) = y) (hright : ∀ z ∈ V, ψ (ψinv z) = z)
    (hψ_at : ∀ y ∈ B3, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ ψ y)
    (hd_left : ∀ y ∈ B3, ∀ u, mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv (ψ y) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y u) = u)
    (hd_right : ∀ z ∈ V, ∀ w, mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ (ψinv z) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv z w) = w)
    (F : Fin d → ∀ z : N, TangentSpace 𝓘(ℝ, Euc d) z)
    (hF_def : ∀ a z, F a z = mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ (ψinv z) (e_1b d a))
    (hF_sm : ∀ a, ∀ z ∈ V, IsSmoothVecAt d N (F a) z) :
    ∀ a b, ∀ z ∈ V, VectorField.mlieBracket 𝓘(ℝ, Euc d) (F a) (F b) z = 0 := by
  have : IsManifold 𝓘(ℝ, Euc d) (minSmoothness ℝ 2) N :=
    IsManifold.of_le (n := ∞) (by simp; exact WithTop.coe_le_coe.mpr le_top)
  intro a b z hz
  have hy : ψinv z ∈ B3 := hψinv_maps hz
  have hzy : ψ (ψinv z) = z := hright z hz
  have hpb_eq : ∀ c, VectorField.mpullback 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ (F c) =ᶠ[𝓝 (ψinv z)] fun _ => e_1b d c := fun c => by
    filter_upwards [hB3_open.mem_nhds hy] with y' hy'
    let eqvψ : Euc d ≃L[ℝ] TangentSpace 𝓘(ℝ, Euc d) (ψ y') := ContinuousLinearEquiv.equivOfInverse
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y')
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv (ψ y'))
        (fun u => hd_left y' hy' u)
        (fun w => by have h := hd_right (ψ y') (hψ_maps hy') w; rwa [hleft y' hy'] at h)
    have hFψ : F c (ψ y') = eqvψ (e_1b d c) := by rw [hF_def, hleft y' hy']; rfl
    change (eqvψ : Euc d →L[ℝ] TangentSpace 𝓘(ℝ, Euc d) (ψ y')).inverse (F c (ψ y')) = e_1b d c
    rw [hFψ, ContinuousLinearMap.inverse_equiv]; exact eqvψ.symm_apply_apply (e_1b d c)
  have hmp := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, Euc d)) (I' := 𝓘(ℝ, Euc d)) (x₀ := ψinv z)
    (by rw [hzy]; exact (hF_sm a z hz).mdifferentiableAt (by simp))
    (by rw [hzy]; exact (hF_sm b z hz).mdifferentiableAt (by simp))
    (hψ_at (ψinv z) hy) (by simp; exact WithTop.coe_le_coe.mpr le_top)
  let Pa : Euc d → Euc d := VectorField.mpullback 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ (F a)
  let Pb : Euc d → Euc d := VectorField.mpullback 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ (F b)
  have hPa : Pa =ᶠ[𝓝 (ψinv z)] fun _ => e_1b d a := hpb_eq a
  have hPb : Pb =ᶠ[𝓝 (ψinv z)] fun _ => e_1b d b := hpb_eq b
  have hbr_const : VectorField.mlieBracket 𝓘(ℝ, Euc d) (VectorField.mpullback 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ (F a)) (VectorField.mpullback 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ (F b)) (ψinv z) = 0 := by
    have hml : VectorField.mlieBracket 𝓘(ℝ, Euc d) (VectorField.mpullback 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ (F a)) (VectorField.mpullback 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ (F b)) (ψinv z) = VectorField.lieBracket ℝ Pa Pb (ψinv z) := by
      rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
      exact congrFun VectorField.lieBracketWithin_univ (ψinv z)
    rw [hml]
    change fderiv ℝ Pb (ψinv z) (Pa (ψinv z)) - fderiv ℝ Pa (ψinv z) (Pb (ψinv z)) = 0
    rw [hPb.fderiv_eq, hPa.fderiv_eq]; simp
  rw [hbr_const] at hmp
  let eqv0 : Euc d ≃L[ℝ] TangentSpace 𝓘(ℝ, Euc d) (ψ (ψinv z)) := ContinuousLinearEquiv.equivOfInverse
      (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ (ψinv z))
      (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv (ψ (ψinv z)))
      (fun u => hd_left (ψinv z) hy u)
      (fun w => by
        have h := hd_right (ψ (ψinv z)) (hψ_maps hy) w; rwa [hleft (ψinv z) hy] at h)
  change (eqv0 : Euc d →L[ℝ] TangentSpace 𝓘(ℝ, Euc d) (ψ (ψinv z))).inverse
    (VectorField.mlieBracket 𝓘(ℝ, Euc d) (F a) (F b) (ψ (ψinv z))) = 0 at hmp
  rw [ContinuousLinearMap.inverse_equiv] at hmp
  have h0 : VectorField.mlieBracket 𝓘(ℝ, Euc d) (F a) (F b) (ψ (ψinv z)) = 0 :=
    eqv0.symm.injective (hmp.trans (map_zero _).symm)
  rwa [hzy] at h0
lemma e_4t (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type)}
    (hLC : IsLeviCivita d N connN) (q : N) :
    ∃ (r : ℝ) (ψ : Euc d → N) (ψinv : N → Euc d) (V : Set N) (gN : Euc d → Euc d →L[ℝ] Euc d →L[ℝ] ℝ),
      let B3 := Metric.ball (0 : Euc d) (3 * r)
      let F : Fin d → ∀ z : N, TangentSpace 𝓘(ℝ, Euc d) z :=
        fun a z => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ (ψinv z) (e_1b d a)
      0 < r ∧ IsOpen V ∧ ψ 0 = q ∧
      MapsTo ψ B3 V ∧ MapsTo ψinv V B3 ∧
      (∀ y ∈ B3, ψinv (ψ y) = y) ∧ (∀ z ∈ V, ψ (ψinv z) = z) ∧
      ContMDiffOn 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ ψ B3 ∧
      ContMDiffOn 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ ψinv V ∧
      (∀ y ∈ B3, ∀ u, mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv (ψ y) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y u) = u) ∧
      (∀ z ∈ V, ∀ w, mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ (ψinv z) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv z w) = w) ∧
      (∀ y ∈ B3, ∀ u v, gN y u v = inner ℝ (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y u)
          (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y v)) ∧
      (∀ a b : Fin d, ContDiffOn ℝ ∞ (fun y => gN y (e_1b d a) (e_1b d b)) B3) ∧
      (∀ y ∈ B3, ∀ u v, gN y u v = gN y v u) ∧
      (∀ y ∈ B3, ∀ u, u ≠ 0 → 0 < gN y u u) ∧
      (∀ u v, gN 0 u v = inner ℝ u v) ∧
      (∀ u v, HasFDerivAt (fun y => gN y u v) (0 : Euc d →L[ℝ] ℝ) 0) ∧
      (∀ a, ∀ z ∈ V, IsSmoothVecAt d N (F a) z) ∧
      (∀ a b, ∀ z ∈ V, VectorField.mlieBracket 𝓘(ℝ, Euc d) (F a) (F b) z = 0) ∧
      Orthonormal ℝ (fun a => F a q) ∧
      (∀ a (w : TangentSpace 𝓘(ℝ, Euc d) q), connN (F a) q w = 0) := by
  have : IsManifold 𝓘(ℝ, Euc d) 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) 1 (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  let e := chartAt (Euc d) q
  have hq : q ∈ e.source := mem_chart_source (Euc d) q
  let bq := s_1e d N q
  let Alin : Euc d →ₗ[ℝ] Euc d := (e_1b d).toBasis.constr ℝ fun a => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e q (bq a)
  have hAlin_b : ∀ a, Alin (e_1b d a) = mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e q (bq a) :=
    fun a => (e_1b d).toBasis.constr_basis ℝ _ a
  have hAlin_eq : ∀ u : Euc d, mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e q) (Alin u) = ∑ a : Fin d, inner ℝ (e_1b d a) u • bq a := fun u => by
    let Ls : Euc d →L[ℝ] TangentSpace 𝓘(ℝ, Euc d) (e.symm (e q)) := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e q)
    refine (congrArg (fun w => Ls (Alin w)) ((e_1b d).sum_repr' u).symm).trans ?_
    rw [map_sum Alin, map_sum Ls]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul Alin, map_smul Ls, hAlin_b a]
    exact congrArg (inner ℝ (e_1b d a) u • ·) (DFunLike.congr_fun (m_1g d N q q hq) (bq a))
  have hAlin_inj : Injective Alin := fun u₁ u₂ hu => by
    have h := (hAlin_eq u₁).symm.trans ((congrArg _ hu).trans (hAlin_eq u₂))
    have hc : ∀ a, inner ℝ (e_1b d a) u₁ = inner ℝ (e_1b d a) u₂ := fun a => by
      have ha := congrArg (inner ℝ (bq a)) h
      simp [inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp bq.orthonormal] at ha
      exact ha
    rw [← (e_1b d).sum_repr' u₁, ← (e_1b d).sum_repr' u₂]
    exact Finset.sum_congr rfl fun a _ => by rw [hc a]
  let A : Euc d ≃L[ℝ] Euc d := (LinearEquiv.ofInjectiveEndo Alin hAlin_inj).toContinuousLinearEquiv
  have hA_b : ∀ a, A (e_1b d a) = mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e q (bq a) := hAlin_b
  let U₁ : Set (Euc d) := {u | e q + A u ∈ e.target}
  have hU₁_open : IsOpen U₁ := e.open_target.preimage (continuous_const.add A.continuous)
  have h0U₁ : (0 : Euc d) ∈ U₁ := by
    change e q + A 0 ∈ e.target; rw [map_zero, add_zero]; exact e.map_source hq
  have hcm := c_1w d N q
  let g₁ : Fin d → Fin d → Euc d → ℝ := fun b c u => c_1u d N q (e q + A u) (A (e_1b d b)) (A (e_1b d c))
  have hg₁_cd : ∀ b c, ContDiffOn ℝ ∞ (g₁ b c) U₁ := fun b c => by
    have hexp : ∀ u, g₁ b c u = ∑ p : Fin d, ∑ s : Fin d, (inner ℝ (e_1b d p) (A (e_1b d b)) * inner ℝ (e_1b d s) (A (e_1b d c))) * c_1u d N q (e q + A u) (e_1b d p) (e_1b d s) := fun u => by
      dsimp only [g₁]
      conv_lhs =>
        rw [← (e_1b d).sum_repr' (A (e_1b d b)), ← (e_1b d).sum_repr' (A (e_1b d c))]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => by ring
    have hps : ∀ p s : Fin d, ContDiffOn ℝ ∞ (fun u =>
        (inner ℝ (e_1b d p) (A (e_1b d b)) * inner ℝ (e_1b d s) (A (e_1b d c))) *
          c_1u d N q (e q + A u) (e_1b d p) (e_1b d s)) U₁ := fun p s =>
      contDiffOn_const.mul ((hcm.1 p s).comp (contDiff_const.add A.contDiff).contDiffOn (fun _ hu => hu))
    exact (ContDiffOn.sum fun p _ => ContDiffOn.sum fun s _ => hps p s).congr fun u _ => hexp u
  have hg₁_sym : ∀ b c, ∀ u ∈ U₁, g₁ b c u = g₁ c b u := fun _ _ u hu => hcm.2.1 (e q + A u) hu _ _
  have hg₁_0 : ∀ b c, g₁ b c 0 = if b = c then 1 else 0 := fun b c => by
    dsimp only [g₁]; rw [map_zero, add_zero, c_1v d N q (e.map_source hq)]
    have h1 : ∀ a, mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e q) (A (e_1b d a)) = bq a := fun a => by
        rw [hA_b a]; exact DFunLike.congr_fun (m_1g d N q q hq) (bq a)
    have hbc : ∀ (y : N) (hy : y = q) (u₁ u₂ : TangentSpace 𝓘(ℝ, Euc d) y) (v₁ v₂ : TangentSpace 𝓘(ℝ, Euc d) q), HEq u₁ v₁ → HEq u₂ v₂ → inner ℝ u₁ u₂ = inner ℝ v₁ v₂ := by
      rintro y rfl u₁ u₂ v₁ v₂ h₁ h₂; cases h₁; cases h₂; rfl
    exact (hbc (e.symm (e q)) (e.left_inv hq) _ _ (bq b) (bq c)
      (heq_of_eq (h1 b)) (heq_of_eq (h1 c))).trans (orthonormal_iff_ite.mp bq.orthonormal b c)
  let dg₁ : Fin d → Fin d → Fin d → ℝ := fun a b c => fderiv ℝ (g₁ b c) 0 (e_1b d a)
  have hdg₁_sym : ∀ a b c, dg₁ a b c = dg₁ a c b := fun a b c => by
    have hev : g₁ b c =ᶠ[𝓝 0] g₁ c b := Eventually.mono (hU₁_open.mem_nhds h0U₁) fun u hu => hg₁_sym b c u hu
    dsimp only [dg₁]; rw [hev.fderiv_eq]
  let γ : Fin d → Fin d → Fin d → ℝ := fun a b c => (2 : ℝ)⁻¹ * (dg₁ a b c + dg₁ b a c - dg₁ c a b)
  have hγ_sym : ∀ a b c, γ a b c = γ b a c := fun a b c => by
    dsimp only [γ]; rw [hdg₁_sym c a b]; ring
  have hγ_sum : ∀ a b c, γ a b c + γ a c b = dg₁ a b c := fun a b c => by
    dsimp only [γ]; rw [hdg₁_sym a c b]; ring
  obtain ⟨Q, DQ, hQ0, hDQ0, hQ_cd, hQ_fd, hDQ_fd, hDQ_smooth⟩ : ∃ (Q : Euc d → Euc d) (DQ : Euc d → Euc d →L[ℝ] Euc d),
        Q 0 = 0 ∧ DQ 0 = ContinuousLinearMap.id ℝ (Euc d) ∧ ContDiff ℝ ∞ Q ∧
        (∀ y, HasFDerivAt Q (DQ y) y) ∧
        (∀ p s : Fin d, HasFDerivAt (fun y => inner ℝ (e_1b d p) (DQ y (e_1b d s)))
          (- ∑ a : Fin d, γ a s p • innerSL ℝ (e_1b d a)) 0) ∧
        ContDiff ℝ ∞ DQ :=
    ⟨_, _, q_4r γ hγ_sym _ _ rfl rfl⟩
  have hQ0_equiv : HasFDerivAt Q (ContinuousLinearEquiv.refl ℝ (Euc d) : Euc d →L[ℝ] Euc d) 0 := by
    change HasFDerivAt Q (ContinuousLinearMap.id ℝ (Euc d)) 0
    rw [← hDQ0]; exact hQ_fd 0
  let φQ : OpenPartialHomeomorph (Euc d) (Euc d) :=
    (hQ_cd.contDiffAt (x := 0)).toOpenPartialHomeomorph Q hQ0_equiv (by simp)
  have hφQ_coe : (φQ : Euc d → Euc d) = Q := ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
  let Ω : Set (Euc d) := (φQ.source ∩ Q ⁻¹' U₁) ∩ {y | ‖DQ y - ContinuousLinearMap.id ℝ (Euc d)‖ < (2 : ℝ)⁻¹}
  have hΩ_open : IsOpen Ω := (φQ.open_source.inter (hU₁_open.preimage hQ_cd.continuous)).inter
      (isOpen_lt (hDQ_smooth.continuous.sub continuous_const).norm continuous_const)
  have h0Ω : (0 : Euc d) ∈ Ω := ⟨⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, by rwa [Set.mem_preimage, hQ0]⟩,
      by simp [hDQ0]⟩
  obtain ⟨R, hR, hR_sub⟩ := Metric.isOpen_iff.mp hΩ_open 0 h0Ω
  let r : ℝ := R / 3
  have hr : 0 < r := by positivity
  let B3 : Set (Euc d) := Metric.ball 0 (3 * r)
  have hB3_sub : B3 ⊆ Ω := fun y hy => hR_sub (by convert hy using 2; ring)
  have hDQ_equiv : ∀ y ∈ B3, ∃ L : Euc d ≃L[ℝ] Euc d, (L : Euc d →L[ℝ] Euc d) = DQ y := by
    intro y hy
    have hlt : ‖DQ y - ContinuousLinearMap.id ℝ (Euc d)‖ < (2 : ℝ)⁻¹ := (hB3_sub hy).2
    have hinj : Injective (DQ y).toLinearMap := fun u₁ u₂ hu => by
      let v := u₁ - u₂
      have hv0 : DQ y v = 0 := by change DQ y (u₁ - u₂) = 0; rw [map_sub, sub_eq_zero]; exact hu
      have hveq : (DQ y - ContinuousLinearMap.id ℝ (Euc d)) v = -v := by simp [sub_apply, hv0]
      have hle : ‖v‖ ≤ (2 : ℝ)⁻¹ * ‖v‖ :=
        calc ‖v‖ = ‖-v‖ := (norm_neg v).symm
          _ = ‖(DQ y - ContinuousLinearMap.id ℝ (Euc d)) v‖ := by rw [hveq]
          _ ≤ ‖DQ y - ContinuousLinearMap.id ℝ (Euc d)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
          _ ≤ (2 : ℝ)⁻¹ * ‖v‖ := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg v)
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg v)))
    exact ⟨(LinearEquiv.ofInjectiveEndo (DQ y).toLinearMap hinj).toContinuousLinearEquiv, rfl⟩
  let W : Set (Euc d) := φQ.target ∩ φQ.symm ⁻¹' B3
  have hW_open : IsOpen W := φQ.symm.continuousOn.isOpen_inter_preimage φQ.open_target Metric.isOpen_ball
  have hφQ_symm_cd : ∀ u ∈ W, ContDiffAt ℝ ∞ φQ.symm u := fun u hu => by
    obtain ⟨L, hL⟩ := hDQ_equiv (φQ.symm u) hu.2
    refine φQ.contDiffAt_symm (f₀' := L) hu.1 ?_ ?_
    · rw [hφQ_coe, hL]; exact hQ_fd (φQ.symm u)
    · rw [hφQ_coe]; exact hQ_cd.contDiffAt
  let V : Set N := e.source ∩ (fun z => A.symm (e z - e q)) ⁻¹' W
  have hV_open : IsOpen V := (A.symm.continuous.comp_continuousOn
      (e.continuousOn.sub continuousOn_const)).isOpen_inter_preimage e.open_source hW_open
  let ψ : Euc d → N := fun y => e.symm (e q + A (Q y))
  let ψinv : N → Euc d := fun z => φQ.symm (A.symm (e z - e q))
  have hψ0 : ψ 0 = q := by
    dsimp only [ψ]; rw [hQ0, map_zero, add_zero]; exact e.left_inv hq
  have hψ_maps : MapsTo ψ B3 V := fun y hy => by
    have hys : y ∈ φQ.source := (hB3_sub hy).1.1
    have hyt : e q + A (Q y) ∈ e.target := (hB3_sub hy).1.2
    refine ⟨e.map_target hyt, ?_⟩
    change A.symm (e (ψ y) - e q) ∈ W
    rw [e.right_inv hyt, add_sub_cancel_left, A.symm_apply_apply, show Q y = φQ y by rw [hφQ_coe]]
    exact ⟨φQ.map_source hys, by change φQ.symm (φQ y) ∈ B3; rwa [φQ.left_inv hys]⟩
  have hψinv_maps : MapsTo ψinv V B3 := fun _ hz => hz.2.2
  have hleft : ∀ y ∈ B3, ψinv (ψ y) = y := fun y hy => by
    have hys : y ∈ φQ.source := (hB3_sub hy).1.1
    have hyt : e q + A (Q y) ∈ e.target := (hB3_sub hy).1.2
    dsimp only [ψinv, ψ]
    rw [e.right_inv hyt, add_sub_cancel_left, A.symm_apply_apply, show Q y = φQ y by rw [hφQ_coe], φQ.left_inv hys]
  have hright : ∀ z ∈ V, ψ (ψinv z) = z := fun z hz => by
    dsimp only [ψ, ψinv]
    rw [show Q (φQ.symm (A.symm (e z - e q))) = φQ (φQ.symm (A.symm (e z - e q))) by
      rw [hφQ_coe], φQ.right_inv hz.2.1, A.apply_symm_apply, add_sub_cancel, e.left_inv hz.1]
  have hψ_at : ∀ y ∈ B3, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ ψ y := fun y hy =>
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := q)).contMDiffAt
      (e.open_target.mem_nhds (hB3_sub hy).1.2)).comp y
      (contDiff_const.add (A.contDiff.comp hQ_cd)).contDiffAt.contMDiffAt
  have hψinv_at : ∀ z ∈ V, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ ψinv z := fun z hz =>
    (hφQ_symm_cd _ hz.2).contMDiffAt.comp z (A.symm.contDiff.contDiffAt.contMDiffAt.comp z
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := q)).contMDiffAt
          (e.open_source.mem_nhds hz.1)).sub contMDiffAt_const))
  have hd_left : ∀ y ∈ B3, ∀ u, mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv (ψ y) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y u) = u := fun y hy u => by
    have hev : ψinv ∘ ψ =ᶠ[𝓝 y] id := Eventually.mono (Metric.isOpen_ball.mem_nhds hy) fun y' hy' => hleft y' hy'
    have hc := (mfderiv_comp y ((hψinv_at (ψ y) (hψ_maps hy)).mdifferentiableAt (by simp))
      ((hψ_at y hy).mdifferentiableAt (by simp))).symm.trans (hev.mfderiv_eq.trans mfderiv_id)
    exact DFunLike.congr_fun hc u
  have hd_right : ∀ z ∈ V, ∀ w, mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ (ψinv z) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv z w) = w := fun z hz w => by
    have hev : ψ ∘ ψinv =ᶠ[𝓝 z] id := Eventually.mono (hV_open.mem_nhds hz) fun z' hz' => hright z' hz'
    have hc := (mfderiv_comp z ((hψ_at (ψinv z) (hψinv_maps hz)).mdifferentiableAt (by simp))
      ((hψinv_at z hz).mdifferentiableAt (by simp))).symm.trans (hev.mfderiv_eq.trans mfderiv_id)
    exact DFunLike.congr_fun hc w
  have hdψ : ∀ y ∈ B3, ∀ u, mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y u = mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e q + A (Q y)) (A (DQ y u)) := fun y hy u => by
    let h0 : Euc d → Euc d := fun w => e q + A (Q w)
    have hh0 : HasFDerivAt h0 ((A : Euc d →L[ℝ] Euc d).comp (DQ y)) y := by
      have h1 := (hasFDerivAt_const (e q) y).add (A.toContinuousLinearMap.hasFDerivAt.comp y (hQ_fd y))
      rwa [zero_add] at h1
    have hc := mfderiv_comp y (((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := q)).contMDiffAt
        (e.open_target.mem_nhds (hB3_sub hy).1.2)).mdifferentiableAt (by simp))
      hh0.differentiableAt.mdifferentiableAt
    rw [hh0.hasMFDerivAt.mfderiv] at hc
    exact DFunLike.congr_fun hc u
  obtain ⟨gN, hgN_apply⟩ : ∃ gN : Euc d → Euc d →L[ℝ] Euc d →L[ℝ] ℝ,
      ∀ y u v, gN y u v = c_1u d N q (e q + A (Q y)) (A (DQ y u)) (A (DQ y v)) :=
    ⟨fun y => ∑ b : Fin d, ∑ c : Fin d, (c_1u d N q (e q + A (Q y)) (A (DQ y (e_1b d b))) (A (DQ y (e_1b d c)))) •
        (innerSL ℝ (e_1b d b)).smulRight (innerSL ℝ (e_1b d c)), fun y u v => by
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
      conv_rhs => rw [← (e_1b d).sum_repr' u, ← (e_1b d).sum_repr' v]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring⟩
  have hgN_inner : ∀ y ∈ B3, ∀ u v, gN y u v = inner ℝ (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y u) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y v) := fun y hy u v => by
    rw [hgN_apply, c_1v d N q (hB3_sub hy).1.2, hdψ y hy u, hdψ y hy v]
  have hgN_basis : ∀ b c y, gN y (e_1b d b) (e_1b d c) = ∑ p : Fin d, ∑ s : Fin d, inner ℝ (e_1b d p) (DQ y (e_1b d b)) * inner ℝ (e_1b d s) (DQ y (e_1b d c)) * g₁ p s (Q y) := fun b c y => by
    rw [hgN_apply]; dsimp only [g₁]
    conv_lhs =>
      rw [← (e_1b d).sum_repr' (DQ y (e_1b d b)), ← (e_1b d).sum_repr' (DQ y (e_1b d c))]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => by ring
  have hgN_cd : ∀ b c : Fin d, ContDiffOn ℝ ∞ (fun y => gN y (e_1b d b) (e_1b d c)) B3 := fun b c => by
      have hps : ∀ p s : Fin d, ContDiffOn ℝ ∞ (fun y => inner ℝ (e_1b d p) (DQ y (e_1b d b)) *
            inner ℝ (e_1b d s) (DQ y (e_1b d c)) * g₁ p s (Q y)) B3 := fun p s =>
        (((innerSL ℝ (e_1b d p)).contDiff.comp (hDQ_smooth.clm_apply contDiff_const)).contDiffOn.mul
          ((innerSL ℝ (e_1b d s)).contDiff.comp (hDQ_smooth.clm_apply contDiff_const)).contDiffOn).mul
          ((hg₁_cd p s).comp hQ_cd.contDiffOn fun _ hy => (hB3_sub hy).1.2)
      exact (ContDiffOn.sum fun p _ => ContDiffOn.sum fun s _ => hps p s).congr fun y _ => hgN_basis b c y
  have h0B3 : (0 : Euc d) ∈ B3 := Metric.mem_ball_self (by positivity)
  have hgN_sym : ∀ y ∈ B3, ∀ u v, gN y u v = gN y v u := fun y hy u v => by
    rw [hgN_inner y hy, hgN_inner y hy, real_inner_comm]
  have hgN_pos : ∀ y ∈ B3, ∀ u, u ≠ 0 → 0 < gN y u u := fun y hy u hu => by
    rw [hgN_inner y hy]
    refine real_inner_self_pos.mpr fun h0 => hu ?_
    have h := hd_left y hy u; rw [h0, map_zero] at h; exact h.symm
  have hgN_0 : ∀ u v, gN 0 u v = inner ℝ u v := fun u v => by
    have hb : ∀ b c, gN 0 (e_1b d b) (e_1b d c) = if b = c then 1 else 0 := fun b c => by
      rw [hgN_apply, hQ0, hDQ0, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
      exact hg₁_0 b c
    conv_lhs => rw [← (e_1b d).sum_repr' u, ← (e_1b d).sum_repr' v]
    conv_rhs => rw [← (e_1b d).sum_repr' u, ← (e_1b d).sum_repr' v]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hb,
      orthonormal_iff_ite.mp (e_1b d).orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hgN_fd_b : ∀ b c : Fin d, HasFDerivAt (fun y => gN y (e_1b d b) (e_1b d c)) (0 : Euc d →L[ℝ] ℝ) 0 := by
    intro b c
    have h0_u : ∀ x z : Fin d, inner ℝ (e_1b d x) (DQ 0 (e_1b d z)) = if x = z then 1 else 0 := fun x z => by
      rw [hDQ0, ContinuousLinearMap.id_apply, orthonormal_iff_ite.mp (e_1b d).orthonormal]
    have hhd : ∀ p s : Fin d, ∃ L : Euc d →L[ℝ] ℝ, HasFDerivAt (fun y => g₁ p s (Q y)) L 0 ∧ ∀ a, L (e_1b d a) = γ a p s + γ a s p := fun p s => by
      refine ⟨fderiv ℝ (g₁ p s) 0, ?_, fun a => (hγ_sum a p s).symm⟩
      have h1 : HasFDerivAt (g₁ p s) (fderiv ℝ (g₁ p s) 0) (Q 0) := by
        rw [hQ0]
        exact (((hg₁_cd p s).contDiffAt (hU₁_open.mem_nhds h0U₁)).differentiableAt (by simp)).hasFDerivAt
      have h2 := h1.comp 0 (hQ_fd 0)
      rwa [hDQ0, ContinuousLinearMap.comp_id] at h2
    exact (n_4p (fun x z y => inner ℝ (e_1b d x) (DQ y (e_1b d z))) (fun x z y => inner ℝ (e_1b d x) (DQ y (e_1b d z)))
      (fun p s y => g₁ p s (Q y)) γ b c
      (fun p => h0_u p b) (fun s => h0_u s c)
      (fun p s => by rw [hQ0]; exact hg₁_0 p s)
      (fun p => hDQ_fd p b) (fun s => hDQ_fd s c) hhd).congr_of_eventuallyEq
      (Eventually.of_forall fun y => hgN_basis b c y)
  have hgN_fd : ∀ u v, HasFDerivAt (fun y => gN y u v) (0 : Euc d →L[ℝ] ℝ) 0 := fun u v => by
    have hs := HasFDerivAt.sum fun (b : Fin d) (_ : b ∈ Finset.univ) =>
      HasFDerivAt.sum fun (c : Fin d) (_ : c ∈ Finset.univ) =>
        (hgN_fd_b b c).const_mul (inner ℝ (e_1b d b) u * inner ℝ (e_1b d c) v)
    simp only [smul_zero, Finset.sum_const_zero] at hs
    refine hs.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [Finset.sum_apply]
    rw [hgN_apply]
    conv_lhs => rw [← (e_1b d).sum_repr' u, ← (e_1b d).sum_repr' v]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
      rw [hgN_apply]; ring
  let F : Fin d → ∀ z : N, TangentSpace 𝓘(ℝ, Euc d) z :=
    fun a z => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ (ψinv z) (e_1b d a)
  have hF_chart : ∀ a, ∀ z ∈ V, mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e z (F a z) = A (DQ (ψinv z) (e_1b d a)) := by
    intro a z hz
    have hy : ψinv z ∈ B3 := hψinv_maps hz
    have hyt : e q + A (Q (ψinv z)) ∈ e.target := (hB3_sub hy).1.2
    have hze : e.symm (e q + A (Q (ψinv z))) = z := hright z hz
    dsimp only [F]; rw [hdψ (ψinv z) hy (e_1b d a)]
    have h0 := DFunLike.congr_fun (m_1f d N q hyt) (A (DQ (ψinv z) (e_1b d a)))
    change mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e (e.symm (e q + A (Q (ψinv z))))
      (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) e.symm (e q + A (Q (ψinv z)))
        (A (DQ (ψinv z) (e_1b d a)))) = A (DQ (ψinv z) (e_1b d a)) at h0
    rwa [hze] at h0
  have hF_sm : ∀ a, ∀ z ∈ V, IsSmoothVecAt d N (F a) z := fun a z hz => by
    rw [i_1h d N (F a) q z hz.1]
    have hDQ_a : ContDiff ℝ ∞ (fun y => A (DQ y (e_1b d a))) := A.contDiff.comp (hDQ_smooth.clm_apply contDiff_const)
    exact (hDQ_a.contDiffAt.contMDiffAt.comp z (hψinv_at z hz)).congr_of_eventuallyEq
      (Eventually.mono (hV_open.mem_nhds hz) fun w hw => hF_chart a w hw)
  have hF_br : ∀ a b, ∀ z ∈ V, VectorField.mlieBracket 𝓘(ℝ, Euc d) (F a) (F b) z = 0 :=
    p_4s d N Metric.isOpen_ball hψ_maps hψinv_maps hleft hright
      hψ_at hd_left hd_right F (fun _ _ => rfl) hF_sm
  have hqV : q ∈ V := by rw [← hψ0]; exact hψ_maps h0B3
  have hψinv_q : ψinv q = 0 := by rw [← hψ0]; exact hleft 0 h0B3
  have hF_on : Orthonormal ℝ (fun a => F a q) := orthonormal_iff_ite.mpr fun a b => by
    rw [← hψ0]; dsimp only [F]; rw [hleft 0 h0B3, ← hgN_inner 0 h0B3, hgN_0]
    exact orthonormal_iff_ite.mp (e_1b d).orthonormal a b
  have hF_cov : ∀ a (w : TangentSpace 𝓘(ℝ, Euc d) q), connN (F a) q w = 0 :=
    n_4q d N hLC q hr hψ0 hψ_at hqV hleft hgN_inner hgN_fd_b F (fun _ _ => rfl) hF_sm hF_br hF_on
  exact ⟨r, ψ, ψinv, V, gN, hr, hV_open, hψ0, hψ_maps, hψinv_maps, hleft, hright,
    fun y hy => (hψ_at y hy).contMDiffWithinAt, fun z hz => (hψinv_at z hz).contMDiffWithinAt,
    hd_left, hd_right, hgN_inner, hgN_cd, hgN_sym, hgN_pos, hgN_0, hgN_fd,
    hF_sm, hF_br, hF_on, hF_cov⟩
lemma s_4u {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d m₁ m₂ : ℕ} (hm : m₁ = m₂) (h₁ : m₁ + (d - m₁) = d) (h₂ : m₂ + (d - m₂) = d)
    (b : OrthonormalBasis (Fin d) ℝ V) (s₀ : ℝ) (γ₁ : V [⋀^Fin m₁]→ₗ[ℝ] ℝ) (γ₂ : V [⋀^Fin m₂]→ₗ[ℝ] ℝ)
    (hγ : ∀ u : Fin m₂ → V, γ₁ (u ∘ Fin.cast hm) = γ₂ u) (v : Fin (d - m₂) → V) :
    s_k h₁ b s₀ γ₁ (v ∘ Fin.cast (by rw [hm])) = s_k h₂ b s₀ γ₂ v := by
  subst hm
  have hh : h₁ = h₂ := Subsingleton.elim _ _
  subst hh
  rw [show γ₁ = γ₂ from AlternatingMap.ext hγ]; rfl
lemma b_4v (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] {r : ℝ} (hr : 0 < r) {ψ : Euc d → N} {ψinv : N → Euc d} {V : Set N} [DecidablePred (· ∈ V)] (hV_open : IsOpen V)
    (hψ_sm : ContMDiffOn 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ ψ (Metric.ball 0 (3 * r)))
    (hψ_maps : MapsTo ψ (Metric.ball 0 (3 * r)) V) (hψinv_sm : ContMDiffOn 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ ψinv V)
    (hright : ∀ z ∈ V, ψ (ψinv z) = z) (χ : ContDiffBump (0 : Euc d)) (hχ_out : χ.rOut = 2 * r)
    (a : Fin d) {m : ℕ} (I' : Fin m ↪o Fin d) :
    IsSmoothForm d N m (fun z => if z ∈ V then
        ((χ (ψinv z) * inner ℝ (e_1b d a) (ψinv z)) • b_1 (e_1b d) I').compLinearMap
          (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv z).toLinearMap
      else 0) := by
  let β₀ : Euc d [⋀^Fin m]→ₗ[ℝ] ℝ := b_1 (e_1b d) I'
  let η : ScalarForm d N m := fun z => if z ∈ V then
      ((χ (ψinv z) * inner ℝ (e_1b d a) (ψinv z)) • β₀).compLinearMap
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv z).toLinearMap
    else 0
  let K : Set N := ψ '' Metric.closedBall 0 (2 * r)
  have hcb_sub : Metric.closedBall (0 : Euc d) (2 * r) ⊆ Metric.ball 0 (3 * r) := fun y hy =>
    Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith))
  have hK_closed : IsClosed K := ((isCompact_closedBall (0 : Euc d) (2 * r)).image_of_continuousOn
      (hψ_sm.continuousOn.mono hcb_sub)).isClosed
  intro z X hX
  by_cases hz : z ∈ V
  · have hψi : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ ψinv z := (hψinv_sm z hz).contMDiffAt (hV_open.mem_nhds hz)
    have hdX : ∀ i, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ (fun w => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv w (X i w)) z := fun i => by
      let ez := chartAt (Euc d) z
      have hze : z ∈ ez.source := mem_chart_source (Euc d) z
      have hcomp : ContDiffAt ℝ ∞ (ψinv ∘ ez.symm) (ez z) :=
        ((by rwa [ez.left_inv hze] : ContMDiffAt _ _ ∞ ψinv (ez.symm (ez z))).comp (ez z)
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := z)).contMDiffAt
            (ez.open_target.mem_nhds (ez.map_source hze)))).contDiffAt
      have hfd : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d →L[ℝ] Euc d) ∞ (fun w => fderiv ℝ (ψinv ∘ ez.symm) (ez w)) z :=
        (hcomp.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp z
          ((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := z)).contMDiffAt (ez.open_source.mem_nhds hze))
      refine (hfd.clm_apply ((i_1h d N (X i) z z hze).mp (hX i))
        ).congr_of_eventuallyEq ?_
      filter_upwards [ez.open_source.mem_nhds hze, hV_open.mem_nhds hz] with w hwe hwV
      have h1 : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ ψinv (ez.symm (ez w)) := by
        rw [ez.left_inv hwe]; exact (hψinv_sm w hwV).contMDiffAt (hV_open.mem_nhds hwV)
      have hc := DFunLike.congr_fun (mfderiv_comp (ez w) (h1.mdifferentiableAt (by simp))
        (((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := z)).contMDiffAt
          (ez.open_target.mem_nhds (ez.map_source hwe))).mdifferentiableAt (by simp)))
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ez w (X i w))
      have hinv := DFunLike.congr_fun (m_1g d N z w hwe) (X i w)
      rw [mfderiv_eq_fderiv] at hc
      have hc' : fderiv ℝ (ψinv ∘ ez.symm) (ez w) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ez w (X i w)) =
          mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv (ez.symm (ez w)) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ez.symm (ez w)
              (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ez w (X i w))) := hc
      have hi' : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ez.symm (ez w)
          (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ez w (X i w)) = X i w := hinv
      rw [hi', ez.left_inv hwe] at hc'; exact hc'.symm
    have hcoef : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun w => χ (ψinv w) * inner ℝ (e_1b d a) (ψinv w)) z :=
      (χ.contDiff.contDiffAt.contMDiffAt.comp z hψi).mul
        ((innerSL ℝ (e_1b d a)).contDiff.contDiffAt.contMDiffAt.comp z hψi)
    have hβ_sm : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun w => (Matrix.of fun i j : Fin m => inner ℝ (e_1b d (I' j))
            (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv w (X i w))).det) z :=
      c_1q fun i j => (innerSL ℝ (e_1b d (I' j))).contDiff.contDiffAt.contMDiffAt.comp z (hdX i)
    refine (hcoef.mul hβ_sm).congr_of_eventuallyEq ?_
    filter_upwards [hV_open.mem_nhds hz] with w hw
    change η w (fun i => X i w) = _
    have hηw : η w = ((χ (ψinv w) * inner ℝ (e_1b d a) (ψinv w)) • β₀).compLinearMap
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv w).toLinearMap := if_pos hw
    rw [hηw]; rfl
  · have hzK : z ∈ Kᶜ := fun ⟨y, hy, he⟩ => hz (he ▸ hψ_maps (hcb_sub hy))
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK_closed.isOpen_compl.mem_nhds hzK] with w hw
    change η w (fun i => X i w) = 0
    by_cases hwV : w ∈ V
    · have hdist : χ.rOut ≤ dist (ψinv w) 0 := by
        rw [hχ_out]; by_contra hlt; push Not at hlt
        exact hw ⟨ψinv w, Metric.mem_closedBall.mpr hlt.le, hright w hwV⟩
      dsimp only [η]; rw [if_pos hwV, χ.zero_of_le_dist hdist, zero_mul, zero_smul]; rfl
    · dsimp only [η]; rw [if_neg hwV]; rfl
lemma e_4w (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {volN : ScalarForm d N d} (hvolN : IsVolumeForm d N volN)
    {connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type)}
    (hLC : IsLeviCivita d N connN) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d) (q : N) :
    ∃ bq : OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, Euc d) q), ∀ I : Fin k ↪o Fin d,
        ∃ (α : ScalarForm d N k) (c₀ : ℝ), c₀ ≠ 0 ∧ IsSmoothForm d N k α ∧ IsCoclosed d N volN k α ∧
          i_4a d N connN k α q ∧
          ∀ J : Fin k ↪o Fin d, α q (bq ∘ J) = if J = I then c₀ else 0 := by
  classical
  obtain ⟨r, ψ, ψinv, V, gN, hr, hV_open, hψ0, hψ_maps, hψinv_maps, hleft, hright,
    hψ_sm, hψinv_sm, hd_left, hd_right, hgN_inner, hgN_cd, hgN_sym, hgN_pos, hgN_0, hgN_fd,
    hF_sm, hF_br, hF_on, hF_cov⟩ := e_4t d N hLC q
  let B3 : Set (Euc d) := Metric.ball 0 (3 * r)
  let B1 : Set (Euc d) := Metric.ball 0 r
  have h0B3 : (0 : Euc d) ∈ B3 := Metric.mem_ball_self (by positivity)
  have h0B1 : (0 : Euc d) ∈ B1 := Metric.mem_ball_self hr
  have hB1_sub : B1 ⊆ B3 := Metric.ball_subset_ball (by linarith)
  let F : Fin d → ∀ z : N, TangentSpace 𝓘(ℝ, Euc d) z :=
    fun a z => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ (ψinv z) (e_1b d a)
  have hF_ψ : ∀ a, ∀ y ∈ B3, F a (ψ y) = mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y (e_1b d a) :=
    fun a y hy => by dsimp only [F]; rw [hleft y hy]
  have hqV : q ∈ V := by rw [← hψ0]; exact hψ_maps h0B3
  have hF_span : Submodule.span ℝ (Set.range fun a => F a q) = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hw : w = ∑ a : Fin d, inner ℝ (e_1b d a) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv q w) • F a q := by
      let L : Euc d →L[ℝ] TangentSpace 𝓘(ℝ, Euc d) q := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ (ψinv q)
      exact (hd_right q hqV w).symm.trans ((congrArg L ((e_1b d).sum_repr' _).symm).trans
        ((map_sum L _ _).trans (Finset.sum_congr rfl fun a _ => map_smul L _ _)))
    rw [hw]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hF_on' : Orthonormal ℝ (fun a => F a q) := hF_on
  let bq0 := Module.Basis.mk hF_on'.linearIndependent hF_span.ge
  let bq : OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, Euc d) q) :=
    bq0.toOrthonormalBasis (by rwa [Module.Basis.coe_mk])
  have hbq_apply : ∀ a : Fin d, bq a = F a q := fun a => by simp [bq, bq0]
  have gs := g_1o (U := B3) Metric.isOpen_ball gN hgN_cd hgN_sym hgN_pos
    (fun i _ => e_1b d i) (fun _ => contDiffOn_const) (fun _ _ => (e_1b d).toBasis.linearIndependent)
  have gsn := g_1p (U := B3) Metric.isOpen_ball h0B3 gN hgN_cd hgN_pos hgN_sym
    hgN_0 hgN_fd
  let u : Fin d → Euc d → Euc d := fun j => g_1n gN (fun i _ => e_1b d i) j.1 j.2
  have hu_cd : ∀ j, ContDiffOn ℝ ∞ (u j) B3 := fun j => gs.1 j.1 j.2
  have hu_0 : ∀ j, u j 0 = e_1b d j := fun j => (gsn j.1 j.2).1
  have hu_fd : ∀ j, HasFDerivAt (u j) (0 : Euc d →L[ℝ] Euc d) 0 := fun j => by
    have hf := (((hu_cd j).contDiffAt (Metric.isOpen_ball.mem_nhds h0B3)).differentiableAt (by simp)).hasFDerivAt
    rwa [(gsn j.1 j.2).2] at hf
  have hbu_on : ∀ y ∈ B3, Orthonormal ℝ (fun j => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y (u j y)) := fun y hy =>
    orthonormal_iff_ite.mpr fun i j => by
      rw [← hgN_inner y hy]
      simpa only [u, Fin.ext_iff] using gs.2.1 y hy i.1 j.1 i.2 j.2
  have hbu_span : ∀ y ∈ B3, ⊤ ≤ Submodule.span ℝ (Set.range fun j => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y (u j y)) := by
    intro y hy; rw [top_le_iff]
    have := f_1d d N (ψ y)
    exact Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card (hbu_on y hy).linearIndependent).trans
        (by rw [Fintype.card_fin, f_1c d N (ψ y)]))
  let bu : ∀ y : Euc d, y ∈ B3 → OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, Euc d) (ψ y)) := fun y hy =>
      let b0 := Module.Basis.mk (hbu_on y hy).linearIndependent (hbu_span y hy)
      b0.toOrthonormalBasis (by simpa [b0] using hbu_on y hy)
  have hbu_apply : ∀ y (hy : y ∈ B3) j,
      bu y hy j = mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y (u j y) := fun _ _ _ => by simp [bu]
  let s₀ : ℝ := volN q bq
  have hs₀ : |s₀| = 1 := hvolN.2 q bq
  have hvol_bu : ∀ y (hy : y ∈ B3), volN (ψ y) (bu y hy) = s₀ := by
    let φ : Euc d → ℝ := fun y => volN (ψ y) (fun j => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y (u j y))
    have hφ_eq : ∀ y ∈ B3, φ y = ∑ idx : Fin d → Fin d, (∏ j : Fin d, inner ℝ (e_1b d (idx j)) (u j y)) * volN (ψ y) (fun j => F (idx j) (ψ y)) := fun y hy => by
      dsimp only [φ]
      have hfn : (fun j => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y (u j y)) =
          fun j => ∑ a : Fin d, inner ℝ (e_1b d a) (u j y) • F a (ψ y) := funext fun j => by
        let M : Euc d →L[ℝ] TangentSpace 𝓘(ℝ, Euc d) (ψ y) := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y
        exact (congrArg M ((e_1b d).sum_repr' (u j y)).symm).trans ((map_sum M _ _).trans
          (Finset.sum_congr rfl fun a _ => (map_smul M _ _).trans (congrArg (inner ℝ (e_1b d a) _ • ·) (hF_ψ a y hy).symm)))
      rw [hfn, a_4b (volN (ψ y)) (fun a => F a (ψ y))]; rfl
    have hφ_cont : ContinuousOn φ B3 := (continuousOn_finsetSum Finset.univ fun idx _ =>
      (continuousOn_finsetProd Finset.univ fun j _ =>
        (innerSL ℝ (e_1b d (idx j))).continuous.comp_continuousOn (hu_cd j).continuousOn).mul
        (fun y hy => ((hvolN.1 (ψ y) (fun j => F (idx j)) (fun j => hF_sm (idx j) (ψ y) (hψ_maps hy))).comp y
          ((hψ_sm y hy).contMDiffAt (Metric.isOpen_ball.mem_nhds hy))
          ).continuousAt.continuousWithinAt)).congr fun y hy => hφ_eq y hy
    have hφ_abs : ∀ y ∈ B3, |φ y| = 1 := fun y hy => by
      have hfn : (fun j => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y (u j y)) = bu y hy :=
        funext fun j => (hbu_apply y hy j).symm
      simpa only [φ, hfn] using hvolN.2 (ψ y) (bu y hy)
    have hφ0 : φ 0 = s₀ := by
      have h1 : φ 0 = volN (ψ 0) (fun j => F j (ψ 0)) :=
        congrArg (volN (ψ 0)) (funext fun j => by rw [hu_0 j, hF_ψ j 0 h0B3])
      have h2 : volN (ψ 0) (fun j => F j (ψ 0)) = volN q (fun j => F j q) :=
        congrArg (fun x => volN x (fun j => F j x)) hψ0
      exact h1.trans (h2.trans (congrArg (volN q) (funext fun j => (hbq_apply j).symm)))
    intro y hy
    have heq := e_4g (convex_ball (0 : Euc d) (3 * r)).isPreconnected
      hφ_cont hφ_abs h0B3 hy
    exact (congrArg (volN (ψ y)) (funext (hbu_apply y hy))).trans (heq.trans hφ0)
  have hstar_norm : ∀ {m : ℕ} {γ : ScalarForm d N m} {sγ : ScalarForm d N (d - m)} (h : m + (d - m) = d), (∀ (x : N) (b : OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, Euc d) x)) (β : TangentSpace 𝓘(ℝ, Euc d) x [⋀^Fin m]→ₗ[ℝ] ℝ)
        (v : Fin d → TangentSpace 𝓘(ℝ, Euc d) x),
        wedgeEval h β (sγ x) v = formInner b β (γ x) * volN x v) →
      ∀ y ∈ B3, ∀ idx : Fin (d - m) → Fin d, sγ (ψ y) (fun i => F (idx i) (ψ y)) =
          ∑ L : Fin m ↪o Fin d, ∑ p : Fin m → Fin d, (s₀ * ((Perm.sign (s_e h L) : ℤ) : ℝ) *
              (∏ i : Fin m, inner ℝ (e_1b d (p i)) (u (L i) y)) *
              γ (ψ y) (fun i => F (p i) (ψ y))) *
            (Matrix.of fun i j : Fin (d - m) => gN y (u (c_b L j) y) (e_1b d (idx i))).det := by
    intro m γ sγ h hc y hy idx
    rw [e_s h (bu y hy) (volN (ψ y)) (hvolN.2 (ψ y) (bu y hy)) _ _ (hc (ψ y) (bu y hy))]
    simp only [s_k, LinearMap.coe_mk, AddHom.coe_mk, a_6, AlternatingMap.smul_apply, smul_eq_mul, b_2, hvol_bu y hy]
    refine Finset.sum_congr rfl fun L _ => ?_
    have hγu : γ (ψ y) (bu y hy ∘ L) = ∑ p : Fin m → Fin d, (∏ i : Fin m, inner ℝ (e_1b d (p i)) (u (L i) y)) * γ (ψ y) (fun i => F (p i) (ψ y)) := by
      have hfn : (bu y hy ∘ L : Fin m → _) =
          fun i => ∑ a : Fin d, inner ℝ (e_1b d a) (u (L i) y) • F a (ψ y) := funext fun i => by
        let M : Euc d →L[ℝ] TangentSpace 𝓘(ℝ, Euc d) (ψ y) := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y
        exact (hbu_apply y hy (L i)).trans ((congrArg M ((e_1b d).sum_repr' (u (L i) y)).symm).trans
          ((map_sum M _ _).trans (Finset.sum_congr rfl fun a _ =>
            (map_smul M _ _).trans (congrArg (inner ℝ (e_1b d a) _ • ·) (hF_ψ a y hy).symm))))
      rw [hfn, a_4b (γ (ψ y)) (fun a => F a (ψ y))]; rfl
    have hdet : (Matrix.of fun i j : Fin (d - m) => inner ℝ (bu y hy (c_b L j)) (F (idx i) (ψ y))).det = (Matrix.of fun i j : Fin (d - m) => gN y (u (c_b L j) y) (e_1b d (idx i))).det := by
      congr 1; ext i j; dsimp only [Matrix.of_apply]
      rw [hbu_apply y hy, hF_ψ (idx i) y hy, hgN_inner y hy]
    rw [hγu, hdet, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hgu_cd : ∀ j l : Fin d, ContDiffAt ℝ ∞ (fun y => gN y (u j y) (e_1b d l)) 0 := by
    intro j l
    have hexp : ∀ y, gN y (u j y) (e_1b d l) = ∑ p : Fin d, inner ℝ (e_1b d p) (u j y) * gN y (e_1b d p) (e_1b d l) :=
      fun y => by
        conv_lhs => rw [← (e_1b d).sum_repr' (u j y)]
        simp [map_sum, map_smul, smul_eq_mul]
    have hp : ∀ p : Fin d, ContDiffAt ℝ ∞ (fun y => inner ℝ (e_1b d p) (u j y) * gN y (e_1b d p) (e_1b d l)) 0 :=
      fun p => ((innerSL ℝ (e_1b d p)).contDiff.contDiffAt.comp 0
        ((hu_cd j).contDiffAt (Metric.isOpen_ball.mem_nhds h0B3))).mul
        ((hgN_cd p l).contDiffAt (Metric.isOpen_ball.mem_nhds h0B3))
    exact (show ContDiffAt ℝ ∞ (fun y => ∑ p : Fin d, inner ℝ (e_1b d p) (u j y) * gN y (e_1b d p) (e_1b d l)) 0 from
      ContDiffAt.sum fun p _ => hp p).congr_of_eventuallyEq
      (Eventually.of_forall hexp)
  have hgu_fd : ∀ j l : Fin d, HasFDerivAt (fun y => gN y (u j y) (e_1b d l)) (0 : Euc d →L[ℝ] ℝ) 0 := fun j l => by
    have hs := HasFDerivAt.sum fun (p : Fin d) (_ : p ∈ Finset.univ) =>
      ((innerSL ℝ (e_1b d p)).hasFDerivAt.comp 0 (hu_fd j)).mul (hgN_fd (e_1b d p) (e_1b d l))
    simp only [smul_zero, ContinuousLinearMap.comp_zero, add_zero, Finset.sum_const_zero] at hs
    exact hs.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      change gN y (u j y) (e_1b d l) = _
      conv_lhs => rw [← (e_1b d).sum_repr' (u j y)]
      simp [map_sum, map_smul, smul_eq_mul, Finset.sum_apply])
  have hstar_at0 : ∀ {m : ℕ} (h : m + (d - m) = d) (γ₀ : Euc d [⋀^Fin m]→ₗ[ℝ] ℝ) (idx : Fin (d - m) → Fin d), (∑ L : Fin m ↪o Fin d, ∑ p : Fin m → Fin d, (s₀ * ((Perm.sign (s_e h L) : ℤ) : ℝ) *
          (∏ i : Fin m, inner ℝ (e_1b d (p i)) (u (L i) 0)) *
          γ₀ (e_1b d ∘ p)) *
        (Matrix.of fun i j : Fin (d - m) => gN 0 (u (c_b L j) 0) (e_1b d (idx i))).det) =
      s_k h (e_1b d) s₀ γ₀ (e_1b d ∘ idx) := by
    intro m h γ₀ idx
    simp only [hu_0, hgN_0, s_k, LinearMap.coe_mk, AddHom.coe_mk, a_6, AlternatingMap.smul_apply, smul_eq_mul, b_2]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [← Finset.sum_mul]; congr 1
    rw [Finset.sum_eq_single (L : Fin m → Fin d)]
    · have hpr : (∏ i : Fin m, inner ℝ (e_1b d (L i)) (e_1b d (L i))) = 1 := Finset.prod_eq_one fun i _ => by simp
      rw [hpr, mul_one]
    · intro p _ hne
      obtain ⟨i₀, hi₀⟩ : ∃ i, p i ≠ L i := not_forall.mp fun hall => hne (funext hall)
      have hpr : (∏ i : Fin m, inner ℝ (e_1b d (p i)) (e_1b d (L i))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by
          simp [orthonormal_iff_ite.mp (e_1b d).orthonormal, hi₀])
      rw [hpr, mul_zero, zero_mul]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hext_norm : ∀ {m : ℕ} {γ : ScalarForm d N m} {dγ : ScalarForm d N (m + 1)}, IsSmoothForm d N m γ → IsExtDeriv d N m γ dγ → ∀ y ∈ B3, ∀ idx : Fin (m + 1) → Fin d, dγ (ψ y) (fun i => F (idx i) (ψ y)) =
          ∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) *
            fderiv ℝ (fun y' => γ (ψ y') (fun j => F (i.removeNth idx j) (ψ y'))) y (e_1b d (idx i)) := by
    intro m γ dγ hγ hdγ y hy idx
    have : IsManifold 𝓘(ℝ, Euc d) 1 N := IsManifold.of_le (n := ∞) (by simp)
    rw [hdγ.2 (ψ y) (fun i => F (idx i)) (fun i => hF_sm (idx i) (ψ y) (hψ_maps hy))]
    have hbr : cartanBracketSum d N (ψ y) m (γ (ψ y)) (fun i => F (idx i)) = 0 := by
      cases m with
      | zero => rfl
      | succ r' =>
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hij
        · let tail := i.removeNth (j.removeNth fun t => F (idx t) (ψ y))
          have h0 := (γ (ψ y)).map_update_smul (Fin.cons (0 : TangentSpace 𝓘(ℝ, Euc d) (ψ y)) tail) 0 (0 : ℝ) 0
          simp only [Fin.update_cons_zero, zero_smul] at h0
          change ((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ))) • γ (ψ y) (Fin.cons _ tail) = 0
          rw [hF_br _ _ (ψ y) (hψ_maps hy), h0, smul_zero]
        · rfl
    rw [hbr, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    let gfn : N → ℝ := fun z => γ z (fun j => F (i.removeNth idx j) z)
    have hg_md : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) gfn (ψ y) :=
      (hγ (ψ y) _ fun _ => hF_sm _ (ψ y) (hψ_maps hy)).mdifferentiableAt (by simp)
    have hψ_md : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ y :=
      ((hψ_sm y hy).contMDiffAt (Metric.isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp)
    have hc := DFunLike.congr_fun (mfderiv_comp y hg_md hψ_md) (e_1b d (idx i))
    rw [hF_ψ (idx i) y hy, ← mfderiv_eq_fderiv]; exact hc.symm
  refine ⟨bq, fun I => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin d, a ∉ Set.range I := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset (Fin d)) ⊆ Finset.univ.image I := fun a _ => by
      rcases hall a with ⟨i, rfl⟩; exact Finset.mem_image_of_mem I (Finset.mem_univ i)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ I.injective,
      Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨I', c, hc_ne, hI'⟩ := s_v hk1 hkd (e_1b d) s₀ hs₀ I a ha
  let χ : ContDiffBump (0 : Euc d) := { rIn := r, rOut := 2 * r, rIn_pos := hr, rIn_lt_rOut := by linarith }
  let β₀ : Euc d [⋀^Fin (k + 1)]→ₗ[ℝ] ℝ := b_1 (e_1b d) I'
  let η : ScalarForm d N (k + 1) := fun z => if z ∈ V then
      ((χ (ψinv z) * inner ℝ (e_1b d a) (ψinv z)) • β₀).compLinearMap
        (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv z).toLinearMap
    else 0
  have hη_sm : IsSmoothForm d N (k + 1) η := b_4v d N hr hV_open hψ_sm hψ_maps hψinv_sm hright χ rfl a I'
  obtain ⟨α, hα_sm, hcod⟩ := e_2n d N hvolN (by omega : 1 ≤ k + 1) hkd hη_sm
  have hα_cocl : IsCoclosed d N volN k α := i_2o d N hvolN hk1 hkd hcod
  rcases hcod with ⟨sη, dsη, sdsη, hk_sub, hsη, hdsη, hsdsη, hα_eq⟩
  rcases hsη.2 with ⟨h1, hc1⟩
  rcases hsdsη.2 with ⟨h2, hc2⟩
  let ℓ : Euc d →L[ℝ] ℝ := innerSL ℝ (e_1b d a)
  have hη_B1 : ∀ y ∈ B1, ∀ p : Fin (k + 1) → Fin d, η (ψ y) (fun i => F (p i) (ψ y)) = ℓ y * β₀ (e_1b d ∘ p) := fun y hy p => by
    have hy3 : y ∈ B3 := hB1_sub hy
    have hχ1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hy).le)
    dsimp only [η, ℓ]
    rw [if_pos (hψ_maps hy3), hleft y hy3, hχ1, one_mul, innerSL_apply_apply]
    change inner ℝ (e_1b d a) y * β₀ (fun i => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv (ψ y) (F (p i) (ψ y))) =
      inner ℝ (e_1b d a) y * β₀ (e_1b d ∘ p)
    refine congrArg (_ * ·) (congrArg β₀ (funext fun i => ?_))
    change mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv (ψ y) (F (p i) (ψ y)) = e_1b d (p i)
    exact (congrArg (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv (ψ y)) (hF_ψ (p i) y hy3)).trans (hd_left y hy3 (e_1b d (p i)))
  let G : (Fin (d - (k + 1)) → Fin d) → Euc d → ℝ := fun idx y => ∑ L : Fin (k + 1) ↪o Fin d, ∑ p : Fin (k + 1) → Fin d,
      (s₀ * ((Perm.sign (s_e h1 L) : ℤ) : ℝ) * (∏ i : Fin (k + 1), inner ℝ (e_1b d (p i)) (u (L i) y)) *
        β₀ (e_1b d ∘ p)) *
      (Matrix.of fun i j : Fin (d - (k + 1)) => gN y (u (c_b L j) y) (e_1b d (idx i))).det
  have hsη_B1 : ∀ y ∈ B1, ∀ idx : Fin (d - (k + 1)) → Fin d, sη (ψ y) (fun i => F (idx i) (ψ y)) = ℓ y * G idx y := fun y hy idx => by
    rw [hstar_norm h1 hc1 y (hB1_sub hy) idx]
    simp only [G, hη_B1 y hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun p _ => by ring
  have hG_cd : ∀ idx, ContDiffAt ℝ ∞ (G idx) 0 := fun idx => by
    have hLp : ∀ (L : Fin (k + 1) ↪o Fin d) (p : Fin (k + 1) → Fin d), ContDiffAt ℝ ∞ (fun y => (s₀ * ((Perm.sign (s_e h1 L) : ℤ) : ℝ) * (∏ i : Fin (k + 1), inner ℝ (e_1b d (p i)) (u (L i) y)) * β₀ (e_1b d ∘ p)) *
          (Matrix.of fun i j : Fin (d - (k + 1)) => gN y (u (c_b L j) y) (e_1b d (idx i))).det) 0 := fun L p => by
      have hpr : ContDiffAt ℝ ∞ (fun y => ∏ i : Fin (k + 1), inner ℝ (e_1b d (p i)) (u (L i) y)) 0 := by
        suffices ∀ S : Finset (Fin (k + 1)), ContDiffAt ℝ ∞
            (fun y => ∏ i ∈ S, inner ℝ (e_1b d (p i)) (u (L i) y)) 0 from this Finset.univ
        intro S; induction S using Finset.induction_on with
        | empty => simpa only [Finset.prod_empty] using (contDiffAt_const (c := (1 : ℝ)))
        | insert i S hi ih =>
          exact (((innerSL ℝ (e_1b d (p i))).contDiff.contDiffAt.comp 0
            ((hu_cd (L i)).contDiffAt (Metric.isOpen_ball.mem_nhds h0B3))).mul ih
            ).congr_of_eventuallyEq (Eventually.of_forall fun _ => Finset.prod_insert hi)
      exact ((contDiffAt_const.mul hpr).mul contDiffAt_const).mul
        ((c_1q fun i j => (hgu_cd (c_b L j) (idx i)).contMDiffAt).contDiffAt)
    exact ContDiffAt.sum fun L _ => ContDiffAt.sum fun p _ => hLp L p
  have hG_fd : ∀ idx, HasFDerivAt (G idx) (0 : Euc d →L[ℝ] ℝ) 0 := fun idx => by
    have hs := HasFDerivAt.sum fun (L : Fin (k + 1) ↪o Fin d) (_ : L ∈ Finset.univ) =>
      HasFDerivAt.sum fun (p : Fin (k + 1) → Fin d) (_ : p ∈ Finset.univ) =>
        show HasFDerivAt _ (0 : Euc d →L[ℝ] ℝ) 0 from by
          have hp := h_4o Finset.univ (fun i y => inner ℝ (e_1b d (p i)) (u (L i) y)) fun i _ => by
              have h0 := (innerSL ℝ (e_1b d (p i))).hasFDerivAt.comp 0 (hu_fd (L i))
              rwa [ContinuousLinearMap.comp_zero] at h0
          have hd := h_4n (fun i j y => gN y (u (c_b L j) y) (e_1b d (idx i))) fun i j => hgu_fd (c_b L j) (idx i)
          have hm := ((hp.const_mul (s₀ * ((Perm.sign (s_e h1 L) : ℤ) : ℝ))).mul_const (β₀ (e_1b d ∘ p))).mul hd
          simpa only [smul_zero, add_zero] using hm
    simp only [Finset.sum_const_zero] at hs
    exact hs.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [G, Finset.sum_apply])
  have hG_0 : ∀ idx, G idx 0 = s_k h1 (e_1b d) s₀ β₀ (e_1b d ∘ idx) := fun idx => hstar_at0 h1 β₀ idx
  have hw : 1 + (d - (k + 1)) = d - k := by omega
  let ea : Euc d [⋀^Fin 1]→ₗ[ℝ] ℝ :=
    b_1 (e_1b d) (OrderEmbedding.ofStrictMono (fun _ : Fin 1 => a) fun i j hij => by omega)
  have hdsη_jet : ∀ idx : Fin (d - (k + 1) + 1) → Fin d, dsη (ψ 0) (fun i => F (idx i) (ψ 0)) =
        w_i hw ea (s_k h1 (e_1b d) s₀ β₀) ((e_1b d ∘ idx) ∘ Fin.cast (by omega)) ∧
      HasFDerivAt (fun y => dsη (ψ y) (fun i => F (idx i) (ψ y))) (0 : Euc d →L[ℝ] ℝ) 0 := by
    intro idx
    have hev_ds : (fun y => dsη (ψ y) (fun i => F (idx i) (ψ y))) =ᶠ[𝓝 0] fun y => ∑ i : Fin (d - (k + 1) + 1), ((-1 : ℝ) ^ (i : ℕ)) * fderiv ℝ (fun y' => ℓ y' * G (i.removeNth idx) y') y (e_1b d (idx i)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0B1] with y hy
      rw [hext_norm hsη.1 hdsη y (hB1_sub hy) idx]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hev_i : (fun y' => sη (ψ y') (fun j => F (i.removeNth idx j) (ψ y'))) =ᶠ[𝓝 y]
          fun y' => ℓ y' * G (i.removeNth idx) y' :=
        Eventually.mono (Metric.isOpen_ball.mem_nhds hy) fun y' hy' => hsη_B1 y' hy' (i.removeNth idx)
      rw [hev_i.fderiv_eq]
    have hjet := fun i : Fin (d - (k + 1) + 1) => l_4m ℓ (hG_cd (i.removeNth idx)) (hG_fd (i.removeNth idx))
        (e_1b d (idx i))
    refine ⟨?_, ?_⟩
    · have hds0_eq : dsη (ψ 0) (fun i => F (idx i) (ψ 0)) = _ := hev_ds.self_of_nhds
      rw [hds0_eq, w_4l hw (by omega) ea (s_k h1 (e_1b d) s₀ β₀) (e_1b d ∘ idx)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hea_i : ea (fun _ => e_1b d (idx i)) = ℓ (e_1b d (idx i)) := by
        simp only [ea, b_2, Matrix.det_unique, ℓ, innerSL_apply_apply]; rfl
      have hrm : i.removeNth (e_1b d ∘ idx) = e_1b d ∘ i.removeNth idx := rfl
      rw [(hjet i).1, hG_0, ← hea_i, hrm]; dsimp only [comp_apply]; ring
    · have hs := HasFDerivAt.sum fun (i : Fin (d - (k + 1) + 1)) (_ : i ∈ Finset.univ) =>
        (hjet i).2.const_mul ((-1 : ℝ) ^ (i : ℕ))
      simp only [smul_zero, Finset.sum_const_zero] at hs
      exact (hs.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [Finset.sum_apply])).congr_of_eventuallyEq
        hev_ds
  let sgn : ℝ := (-1 : ℝ) ^ (d * (k + 1 + 1) + 1)
  have hsgn_ne : sgn ≠ 0 := pow_ne_zero _ (by norm_num)
  have hα_jet : ∀ idx : Fin k → Fin d, HasFDerivAt (fun y => α (ψ y) (fun i => F (idx i) (ψ y))) (0 : Euc d →L[ℝ] ℝ) 0 := by
    intro idx
    let idx' : Fin (d - (d - (k + 1) + 1)) → Fin d := idx ∘ Fin.cast hk_sub
    have hev : (fun y => α (ψ y) (fun i => F (idx i) (ψ y))) =ᶠ[𝓝 0] fun y => sgn * ∑ L : Fin (d - (k + 1) + 1) ↪o Fin d, ∑ p : Fin (d - (k + 1) + 1) → Fin d,
            (s₀ * ((Perm.sign (s_e h2 L) : ℤ) : ℝ) * (∏ i, inner ℝ (e_1b d (p i)) (u (L i) y)) *
              dsη (ψ y) (fun i => F (p i) (ψ y))) *
            (Matrix.of fun i j => gN y (u (c_b L j) y) (e_1b d (idx' i))).det := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0B3] with y hy
      rw [hα_eq (ψ y)]; exact congrArg (sgn * ·) (hstar_norm h2 hc2 y hy idx')
    have hs := HasFDerivAt.sum fun (L : Fin (d - (k + 1) + 1) ↪o Fin d) (_ : L ∈ Finset.univ) =>
      HasFDerivAt.sum fun (p : Fin (d - (k + 1) + 1) → Fin d) (_ : p ∈ Finset.univ) =>
        show HasFDerivAt _ (0 : Euc d →L[ℝ] ℝ) 0 from by
          have hp := h_4o Finset.univ (fun i y => inner ℝ (e_1b d (p i)) (u (L i) y)) fun i _ => by
              have h0 := (innerSL ℝ (e_1b d (p i))).hasFDerivAt.comp 0 (hu_fd (L i))
              rwa [ContinuousLinearMap.comp_zero] at h0
          have hd := h_4n (fun i j y => gN y (u (c_b L j) y) (e_1b d (idx' i))) fun i j => hgu_fd (c_b L j) (idx' i)
          have hm := ((hp.const_mul (s₀ * ((Perm.sign (s_e h2 L) : ℤ) : ℝ))).mul (hdsη_jet p).2).mul hd
          simpa only [smul_zero, add_zero] using hm
    simp only [Finset.sum_const_zero] at hs
    have hsc := hs.const_mul sgn
    rw [smul_zero] at hsc
    exact (hsc.congr_of_eventuallyEq (Eventually.of_forall fun _ => by
      simp [Finset.sum_apply])).congr_of_eventuallyEq hev
  have hα_cov : i_4a d N connN k α q := by
    refine i_4c d N connN hα_sm F (fun a' => hF_sm a' q hqV) ?_ ?_
    · intro Y hY
      have hψi : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ ψinv q := (hψinv_sm q hqV).contMDiffAt (hV_open.mem_nhds hqV)
      let eq := chartAt (Euc d) q
      have hqe : q ∈ eq.source := mem_chart_source (Euc d) q
      have hcomp : ContDiffAt ℝ ∞ (ψinv ∘ eq.symm) (eq q) :=
        ((by rwa [eq.left_inv hqe] : ContMDiffAt _ _ ∞ ψinv (eq.symm (eq q))).comp (eq q)
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := q)).contMDiffAt
            (eq.open_target.mem_nhds (eq.map_source hqe)))).contDiffAt
      have hdY : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ (fun z => mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv z (Y z)) q := by
        have hfd : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d →L[ℝ] Euc d) ∞ (fun z => fderiv ℝ (ψinv ∘ eq.symm) (eq z)) q :=
          (hcomp.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp q
            ((contMDiffOn_chart (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := q)).contMDiffAt (eq.open_source.mem_nhds hqe))
        refine (hfd.clm_apply ((i_1h d N Y q q hqe).mp hY)
          ).congr_of_eventuallyEq ?_
        filter_upwards [eq.open_source.mem_nhds hqe, hV_open.mem_nhds hqV] with w hwe hwV
        have h1 : ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ ψinv (eq.symm (eq w)) := by
          rw [eq.left_inv hwe]; exact (hψinv_sm w hwV).contMDiffAt (hV_open.mem_nhds hwV)
        have hc := DFunLike.congr_fun (mfderiv_comp (eq w) (h1.mdifferentiableAt (by simp))
          (((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc d)) (n := ∞) (x := q)).contMDiffAt
            (eq.open_target.mem_nhds (eq.map_source hwe))).mdifferentiableAt (by simp)))
          (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) eq w (Y w))
        have hinv := DFunLike.congr_fun (m_1g d N q w hwe) (Y w)
        rw [mfderiv_eq_fderiv] at hc
        have hc' : fderiv ℝ (ψinv ∘ eq.symm) (eq w) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) eq w (Y w)) =
            mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv (eq.symm (eq w)) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) eq.symm (eq w)
                (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) eq w (Y w))) := hc
        have hi' : mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) eq.symm (eq w)
            (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) eq w (Y w)) = Y w := hinv
        rw [hi', eq.left_inv hwe] at hc'; exact hc'.symm
      refine ⟨fun b z => inner ℝ (e_1b d b) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv z (Y z)),
        fun b => (innerSL ℝ (e_1b d b)).contDiff.contDiffAt.contMDiffAt.comp q hdY, ?_⟩
      filter_upwards [hV_open.mem_nhds hqV] with w hw
      let L : Euc d →L[ℝ] TangentSpace 𝓘(ℝ, Euc d) w := mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψ (ψinv w)
      exact (hd_right w hw (Y w)).symm.trans ((congrArg L ((e_1b d).sum_repr' _).symm).trans
        ((map_sum L _ _).trans (Finset.sum_congr rfl fun b _ => map_smul L _ _)))
    · intro idx w
      have hrhs : (∑ i : Fin k, α q (update (fun j => F (idx j) q) i (connN (F (idx i)) q w))) =
          0 := Finset.sum_eq_zero fun i _ => by
        rw [hF_cov (idx i) w]
        have h0 := (α q).map_update_smul (fun j => F (idx j) q) i (0 : ℝ) 0
        simpa only [zero_smul] using h0
      let gfn : N → ℝ := fun z => α z (fun i => F (idx i) z)
      have hψinv_q : ψinv q = 0 := by rw [← hψ0]; exact hleft 0 h0B3
      have hev : (gfn ∘ ψ) ∘ ψinv =ᶠ[𝓝 q] gfn := Eventually.mono (hV_open.mem_nhds hqV) fun z hz => by
          simp only [comp_apply, hright z hz]
      have hmd1 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) (gfn ∘ ψ) (ψinv q) := by
        rw [hψinv_q]; exact (hα_jet idx).differentiableAt.mdifferentiableAt
      have hmd2 : MDifferentiableAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv q :=
        ((hψinv_sm q hqV).contMDiffAt (hV_open.mem_nhds hqV)).mdifferentiableAt (by simp)
      have hmc := hev.symm.mfderiv_eq.trans (mfderiv_comp q hmd1 hmd2)
      have h0f : mvfderiv 𝓘(ℝ, Euc d) (gfn ∘ ψ) (ψinv q) = 0 := by
        revert hmc hmd1; rw [hψinv_q]; intro _ _; exact (hα_jet idx).hasMFDerivAt.mfderiv
      have h0 : mvfderiv 𝓘(ℝ, Euc d) gfn q w = 0 := by
        have hmcw : mvfderiv 𝓘(ℝ, Euc d) gfn q w =
            mvfderiv 𝓘(ℝ, Euc d) (gfn ∘ ψ) (ψinv q) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ψinv q w) :=
          DFunLike.congr_fun hmc w
        rw [hmcw, h0f, zero_apply]
      exact h0.trans hrhs.symm
  have hα_val : ∀ J : Fin k ↪o Fin d, α q (bq ∘ J) = if J = I then sgn * c else 0 := fun J => by
    have hq_eq : α q (bq ∘ J) = sgn * sdsη (ψ 0) (fun i => F (J (Fin.cast hk_sub i)) (ψ 0)) := by
      have h1 : α q (bq ∘ J) = α q (fun i => F (J i) q) :=
        congrArg (α q) (funext fun i => hbq_apply (J i))
      rw [h1, hα_eq q]
      exact congrArg (sgn * ·) (congrArg (fun x => sdsη x (fun i => F (J (Fin.cast hk_sub i)) x)) hψ0.symm)
    let ω1 : Euc d [⋀^Fin (d - k)]→ₗ[ℝ] ℝ := w_i hw ea (s_k h1 (e_1b d) s₀ β₀)
    have hm_eq : d - (k + 1) + 1 = d - k := by omega
    let ω1' : Euc d [⋀^Fin (d - (k + 1) + 1)]→ₗ[ℝ] ℝ := ω1.domDomCongr (finCongr hm_eq.symm)
    have hds0 : ∀ p : Fin (d - (k + 1) + 1) → Fin d,
        dsη (ψ 0) (fun i => F (p i) (ψ 0)) = ω1' (e_1b d ∘ p) := fun p => (hdsη_jet p).1
    have hsn := hstar_norm h2 hc2 0 h0B3 (J ∘ Fin.cast hk_sub)
    dsimp only [comp_apply] at hsn
    rw [hq_eq, hsn]
    simp_rw [hds0]
    have hs0 := hstar_at0 h2 ω1' (J ∘ Fin.cast hk_sub)
    dsimp only [comp_apply] at hs0
    rw [hs0]
    have h2' : (d - k) + (d - (d - k)) = d := by omega
    have hk' : d - (d - k) = k := by omega
    have hsub_eq : d - (d - (k + 1) + 1) = d - (d - k) := by rw [hm_eq]
    have hcast_eq : s_k h2 (e_1b d) s₀ ω1' (e_1b d ∘ (J ∘ Fin.cast hk_sub)) = s_k h2' (e_1b d) s₀ ω1 ((e_1b d ∘ J) ∘ Fin.cast hk') := by
      have harg : (e_1b d ∘ (J ∘ Fin.cast hk_sub)) = ((e_1b d ∘ J) ∘ Fin.cast hk') ∘ Fin.cast hsub_eq := rfl
      rw [harg]
      exact s_4u hm_eq h2 h2' (e_1b d) s₀ ω1' ω1 (fun w => congrArg ω1 (funext fun _ => rfl)) _
    rw [hcast_eq]
    have hres : s_k h2' (e_1b d) s₀ ω1 ((e_1b d ∘ J) ∘ Fin.cast hk') = if J = I then c else 0 := hI' J
    rw [hres]; split_ifs <;> ring
  exact ⟨α, sgn * c, mul_ne_zero hsgn_ne hc_ne, hα_sm, hα_cocl, hα_cov, hα_val⟩
lemma c_4x (d : ℕ) (M N : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    {volM : ScalarForm d M d} (hvolM : IsVolumeForm d M volM) {volN : ScalarForm d N d} (hvolN : IsVolumeForm d N volN)
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    (hP1 : Property1 d M N volM volN f k)
    {connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d) (TangentSpace 𝓘(ℝ, Euc d) : N → Type)}
    {connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x)}
    {connExt : (∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x))}
    {δΦ : BundleForm d M N f k (k - 1)}
    (hLC : IsLeviCivita d N connN) (hF : IsPullbackConnection d M N f connN connF)
    (hE : IsExtPowerConnection d M N f k connF connExt)
    (hcodΦ : IsCovCodifferential d M N volM f k connExt (wedgeDf d M N f k) δΦ) :
    δΦ = 0 := by
  classical
  funext p; refine AlternatingMap.ext fun v => ?_
  obtain ⟨bq, htest⟩ := e_4w d N hvolN hLC hk1 hkd (f p)
  refine e_10 bq k (δΦ p v) fun I => ?_
  obtain ⟨α, c₀, hc₀, hα_sm, hα_cocl, hα_cov, hα_val⟩ := htest I
  rcases hP1 α hα_sm hα_cocl with ⟨δαM, hcodM, rfl⟩
  have hpair := c_4f d M N hvolM hf hF hE hα_sm hα_cov hcodM hcodΦ v
  change 0 = f_49 (α (f p)) (δΦ p v) at hpair
  have hexp : f_49 (α (f p)) (δΦ p v) = extPowerInnerLinear k (δΦ p v) (ιMulti ℝ k (bq ∘ I)) * c₀ := by
    refine (congrArg (f_49 (α (f p))) (e_z bq k (δΦ p v))).trans ?_
    rw [map_sum]
    have hts : ∀ J : Fin k ↪o Fin d, f_49 (α (f p)) (extPowerInnerLinear k (δΦ p v)
          (ιMulti ℝ k (bq ∘ J)) • ιMulti ℝ k (bq ∘ J)) =
        extPowerInnerLinear k (δΦ p v) (ιMulti ℝ k (bq ∘ J)) * (if J = I then c₀ else 0) := fun J =>
      (LinearMap.map_smul (f_49 (α (f p))) _ _).trans
        (congrArg (_ * ·) ((formDual_ιMulti (α (f p)) (bq ∘ J)).trans (hα_val J)))
    simp [hts]
  rw [hexp] at hpair
  rw [e_y]
  exact (mul_eq_zero.mp hpair.symm).resolve_right hc₀
theorem main_proof (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M] [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    [IsRiemannianManifold 𝓘(ℝ, Euc d) M]
    (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    [IsRiemannianManifold 𝓘(ℝ, Euc d) N] (volM : ScalarForm d M d) (hvolM : IsVolumeForm d M volM)
    (volN : ScalarForm d N d) (hvolN : IsVolumeForm d N volN) (f : M → N) (hf : ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f)
    (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    Property1 d M N volM volN f k → Property2 d M N volM f k := by
  intro hP1
  refine ⟨?_, ?_⟩
  · obtain ⟨connN, hLC⟩ := e_35 d N
    obtain ⟨connF, hF⟩ := e_39 d M N hf connN hLC.1
    obtain ⟨connExt, hE⟩ := e_42 d M N hf k hF
    obtain ⟨δΦ, hcodΦ⟩ := e_48 d M N hvolM hf hk1 hkd hE
    exact ⟨connN, connF, connExt, δΦ, hLC, hF, hE, hcodΦ⟩
  · intro connN connF connExt δΦ hLC hF hE hcodΦ
    rcases lt_or_eq_of_le hkd with hlt | rfl
    · exact c_4x d M N hvolM hvolN hf hk1 hlt hP1 hLC hF hE hcodΦ
    · exact c_4k k M N hvolM hvolN hf hk1 hP1 hLC hF hE hcodΦ
end MainProof
end OMA.Mo294369Proof

theorem OMA.solution : type_of% @OMA.S_mo_294369.main :=
  OMA.Mo294369Proof.main_proof
