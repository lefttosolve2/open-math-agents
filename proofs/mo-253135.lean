import OMAStatements.S_mo_253135

namespace OMA.Aux

open Module Submodule

variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype ι] [DecidableEq ι]

noncomputable def rk (f : ι → V) (s : Finset ι) : ℕ := finrank K (span K (f '' ↑s))

lemma rk_mono (f : ι → V) {s t : Finset ι} (h : s ⊆ t) : rk (K := K) f s ≤ rk (K := K) f t := by
  unfold rk
  apply Submodule.finrank_mono
  apply span_mono
  exact Set.image_mono (by exact_mod_cast h)

lemma rk_submod (f : ι → V) (s t : Finset ι) :
    rk (K := K) f (s ∪ t) + rk (K := K) f (s ∩ t) ≤ rk (K := K) f s + rk (K := K) f t := by
  unfold rk
  have h1 : span K (f '' ↑(s ∪ t)) = span K (f '' ↑s) ⊔ span K (f '' ↑t) := by
    rw [Finset.coe_union, Set.image_union, span_union]
  have h2 : span K (f '' ↑(s ∩ t)) ≤ span K (f '' ↑s) ⊓ span K (f '' ↑t) := by
    apply le_inf <;> apply span_mono <;> apply Set.image_mono <;> simp
  have e := Submodule.finrank_sup_add_finrank_inf_eq (span K (f '' ↑s)) (span K (f '' ↑t))
  rw [h1]
  have := Submodule.finrank_mono h2
  omega

lemma indep_of_card_le (f : ι → V) (s : Finset ι) (h : s.card ≤ rk (K := K) f s) :
    LinearIndepOn K f (↑s : Set ι) := by
  rw [LinearIndepOn, linearIndependent_iff_card_le_finrank_span]
  unfold rk at h
  have : Set.range (fun x : (↑s : Set ι) => f x) = f '' ↑s := by
    ext; simp
  rw [this, Set.finrank]
  simpa using h

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional K V] in
lemma rk_empty (f : ι → V) : rk (K := K) f ∅ = 0 := by
  unfold rk; rw [Finset.coe_empty, Set.image_empty, span_empty]; simp

noncomputable def R {k : ℕ} (f : ι → V) (T : ι → Finset (Fin k)) (J : Finset ι) : ℕ :=
  ∑ j, rk (K := K) f (J.filter (fun i => j ∈ T i))

lemma base {k : ℕ} (f : ι → V) (T : ι → Finset (Fin k)) (hT : ∀ i, (T i).card ≤ 1)
    (hc : ∀ J : Finset ι, J.card ≤ R (K := K) f T J) :
    ∃ c : ι → Fin k, (∀ i, c i ∈ T i) ∧ ∀ j, LinearIndepOn K f {i | c i = j} := by
  have hne : ∀ i, (T i).Nonempty := by
    intro i
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have := hc {i}
    unfold R at this
    have e : ∀ j, ({i} : Finset ι).filter (fun x => j ∈ T x) = ∅ := by
      intro j; ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      intro hx; subst hx; simp [hE]
    simp only [e, rk_empty] at this
    simp at this
  choose c hcm using hne
  have hTc : ∀ i, T i = {c i} := by
    intro i
    rw [Finset.eq_singleton_iff_unique_mem]
    exact ⟨hcm i, fun x hx => Finset.card_le_one.mp (hT i) x hx (c i) (hcm i)⟩
  refine ⟨c, hcm, fun j => ?_⟩
  have := hc (Finset.univ.filter (fun i => c i = j))
  unfold R at this
  rw [Finset.sum_eq_single j] at this
  · have e : (Finset.univ.filter (fun i => c i = j)).filter (fun i => j ∈ T i)
        = Finset.univ.filter (fun i => c i = j) := by
      ext i; simp [hTc]; intro h; exact h.symm
    rw [e] at this
    have := indep_of_card_le f _ this
    simpa using this
  · intro b _ hb
    have e : (Finset.univ.filter (fun i => c i = j)).filter (fun i => b ∈ T i) = ∅ := by
      ext i; simp [hTc]; intro h; rw [h]; exact hb
    rw [e, rk_empty]
  · simp


lemma rado {k : ℕ} (f : ι → V) : ∀ (N : ℕ) (T : ι → Finset (Fin k)), ∑ i, (T i).card ≤ N →
    (∀ J : Finset ι, J.card ≤ R (K := K) f T J) →
    ∃ c : ι → Fin k, (∀ i, c i ∈ T i) ∧ ∀ j, LinearIndepOn K f {i | c i = j} := by
  intro N
  induction N with
  | zero =>
    intro T hs hc
    apply base f T _ hc
    intro i
    have := (Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hs)) i (Finset.mem_univ _)
    omega
  | succ N ih =>
    intro T hs hc
    by_cases hall : ∀ i, (T i).card ≤ 1
    · exact base f T hall hc
    push_neg at hall
    obtain ⟨i0, hi0⟩ := hall
    obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp hi0
    -- the two reduced families
    have key : ∀ x ∈ T i0, (∀ J : Finset ι, J.card ≤
        R (K := K) f (Function.update T i0 ((T i0).erase x)) J) →
        ∃ c : ι → Fin k, (∀ i, c i ∈ T i) ∧ ∀ j, LinearIndepOn K f {i | c i = j} := by
      intro x hx hcx
      have hlt : ∑ i, (Function.update T i0 ((T i0).erase x) i).card < ∑ i, (T i).card := by
        apply Finset.sum_lt_sum
        · intro i _
          by_cases h : i = i0
          · subst h; simp only [Function.update_self]; exact Finset.card_erase_le
          · rw [Function.update_of_ne h]
        · exact ⟨i0, Finset.mem_univ _, by
            simp only [Function.update_self]; exact Finset.card_erase_lt_of_mem hx⟩
      obtain ⟨c, hc1, hc2⟩ := ih _ (by omega) hcx
      refine ⟨c, fun i => ?_, hc2⟩
      have := hc1 i
      by_cases h : i = i0
      · subst h; simp only [Function.update_self] at this; exact Finset.mem_of_mem_erase this
      · rwa [Function.update_of_ne h] at this
    by_cases h1 : ∀ J : Finset ι, J.card ≤ R (K := K) f (Function.update T i0 ((T i0).erase x1)) J
    · exact key x1 hx1 h1
    by_cases h2 : ∀ J : Finset ι, J.card ≤ R (K := K) f (Function.update T i0 ((T i0).erase x2)) J
    · exact key x2 hx2 h2
    exfalso
    push_neg at h1 h2
    obtain ⟨J1, hJ1⟩ := h1
    obtain ⟨J2, hJ2⟩ := h2
    set T1 := Function.update T i0 ((T i0).erase x1) with hT1
    set T2 := Function.update T i0 ((T i0).erase x2) with hT2
    have mem : ∀ (x : Fin k) (J : Finset ι),
        R (K := K) f (Function.update T i0 ((T i0).erase x)) J < J.card → i0 ∈ J := by
      intro x J hJ
      by_contra hn
      have : R (K := K) f (Function.update T i0 ((T i0).erase x)) J = R (K := K) f T J := by
        unfold R
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        apply Finset.filter_congr
        intro i hi
        have : i ≠ i0 := fun h => hn (h ▸ hi)
        rw [Function.update_of_ne this]
      have := hc J
      omega
    have m1 := mem x1 J1 hJ1
    have m2 := mem x2 J2 hJ2
    have per : ∀ j : Fin k,
        rk (K := K) f ((J1 ∪ J2).filter (fun i => j ∈ T i)) +
        rk (K := K) f (((J1 ∩ J2).erase i0).filter (fun i => j ∈ T i)) ≤
        rk (K := K) f (J1.filter (fun i => j ∈ T1 i)) +
        rk (K := K) f (J2.filter (fun i => j ∈ T2 i)) := by
      intro j
      refine le_trans (add_le_add (rk_mono f ?_) (rk_mono f ?_)) (rk_submod f _ _)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_union] at hi ⊢
        obtain ⟨hiJ, hjT⟩ := hi
        by_cases h : i = i0
        · subst h
          by_cases hj : j = x1
          · right; refine ⟨m2, ?_⟩
            rw [hT2, Function.update_self, Finset.mem_erase]
            exact ⟨hj ▸ hx12, hjT⟩
          · left; refine ⟨m1, ?_⟩
            rw [hT1, Function.update_self, Finset.mem_erase]
            exact ⟨hj, hjT⟩
        · rw [hT1, hT2, Function.update_of_ne h, Function.update_of_ne h]
          rcases hiJ with h' | h'
          · exact Or.inl ⟨h', hjT⟩
          · exact Or.inr ⟨h', hjT⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_erase] at hi ⊢
        obtain ⟨⟨hne, hiJ1, hiJ2⟩, hjT⟩ := hi
        rw [hT1, hT2, Function.update_of_ne hne, Function.update_of_ne hne]
        exact ⟨⟨hiJ1, hjT⟩, ⟨hiJ2, hjT⟩⟩
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => per j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have c1 := hc (J1 ∪ J2)
    have c2 := hc ((J1 ∩ J2).erase i0)
    unfold R at c1 c2 hJ1 hJ2
    have e1 := Finset.card_union_add_card_inter J1 J2
    have e2 := Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨m1, m2⟩)
    have e3 : 0 < (J1 ∩ J2).card := Finset.card_pos.mpr ⟨i0, Finset.mem_inter.mpr ⟨m1, m2⟩⟩
    omega

end OMA.Aux

namespace OMA.Aux2
open Module Submodule OMA.Aux

variable {k G V : Type} [Field k] [Group G] [Fintype G] [DecidableEq G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

lemma orbit_span (ρ : Representation k G V) [ρ.IsIrreducible] (v : V) (hv : v ≠ 0) :
    span k (Set.range fun g => ρ g v) = ⊤ := by
  let W : Subrepresentation ρ := ⟨span k (Set.range fun g => ρ g v), by
    intro g x hx
    refine span_induction (p := fun x _ => ρ g x ∈ span k (Set.range fun g => ρ g v)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨h, rfl⟩
      exact subset_span ⟨g * h, by simp [map_mul]⟩
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro a x _ hx; rw [map_smul]; exact smul_mem _ _ hx⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top W with h | h
  · exfalso
    have hm : v ∈ W.toSubmodule := subset_span ⟨1, by simp⟩
    rw [h] at hm
    exact hv hm
  · have := congrArg Subrepresentation.toSubmodule h
    exact this

lemma rk_translate_le (ρ : Representation k G V) (v : V) (h : G) (S : Finset G) :
    rk (K := k) (fun g => ρ g v) (S.image (h * ·)) ≤ rk (K := k) (fun g => ρ g v) S := by
  unfold rk
  have e : (fun g => ρ g v) '' ↑(S.image (h * ·)) = (ρ h) '' ((fun g => ρ g v) '' ↑S) := by
    ext x
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, by simp [map_mul]⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, by simp [map_mul]⟩
  rw [e, Submodule.span_image]
  exact Submodule.finrank_map_le _ _

lemma rk_translate (ρ : Representation k G V) (v : V) (h : G) (S : Finset G) :
    rk (K := k) (fun g => ρ g v) (S.image (h * ·)) = rk (K := k) (fun g => ρ g v) S := by
  apply le_antisymm (rk_translate_le ρ v h S)
  have := rk_translate_le ρ v h⁻¹ (S.image (h * ·))
  rwa [Finset.image_image, show ((h⁻¹ * ·) ∘ (h * ·) : G → G) = id by ext; simp,
    Finset.image_id] at this

lemma rk_pos (ρ : Representation k G V) (v : V) (hv : v ≠ 0) (S : Finset G) (hS : S.Nonempty) :
    0 < rk (K := k) (fun g => ρ g v) S := by
  obtain ⟨g, hg⟩ := hS
  unfold rk
  apply Nat.pos_of_ne_zero
  rw [Ne, Submodule.finrank_eq_zero]
  intro hb
  have : ρ g v ∈ span k ((fun g => ρ g v) '' ↑S) := subset_span ⟨g, hg, rfl⟩
  rw [hb, Submodule.mem_bot] at this
  apply hv
  have h2 := congrArg (ρ g⁻¹) this
  simpa [← Module.End.mul_apply, ← map_mul] using h2

lemma rk_univ (ρ : Representation k G V) [ρ.IsIrreducible] (v : V) (hv : v ≠ 0) :
    rk (K := k) (fun g => ρ g v) Finset.univ = finrank k V := by
  unfold rk
  rw [Finset.coe_univ, Set.image_univ, orbit_span ρ v hv, finrank_top]

lemma density (ρ : Representation k G V) [ρ.IsIrreducible] (v : V) (hv : v ≠ 0) (S : Finset G) :
    S.card * finrank k V ≤ Fintype.card G * rk (K := k) (fun g => ρ g v) S := by
  set F : G → V := fun g => ρ g v with hF
  have hPne : (Finset.univ.powerset.filter (fun S : Finset G => S.Nonempty)).Nonempty :=
    ⟨Finset.univ, by simp⟩
  obtain ⟨S0, hS0, hmax⟩ := Finset.exists_max_image _
    (fun S : Finset G => (S.card : ℚ) / (rk (K := k) F S : ℚ)) hPne
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS0
  set p := S0.card with hp
  set q := rk (K := k) F S0 with hq
  have qpos : 0 < q := rk_pos ρ v hv S0 hS0.2
  have hratio : ∀ S : Finset G, S.card * q ≤ p * rk (K := k) F S := by
    intro S
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    have := hmax S (by simp [h])
    have r := rk_pos ρ v hv S h
    rw [div_le_div_iff₀ (by exact_mod_cast r) (by exact_mod_cast qpos)] at this
    exact_mod_cast this
  have hZne : (Finset.univ.powerset.filter
      (fun S : Finset G => S.card * q = p * rk (K := k) F S)).Nonempty :=
    ⟨S0, by simp [hp, hq, Nat.mul_comm]⟩
  obtain ⟨S1, hS1, hmax1⟩ := Finset.exists_max_image _ (fun S : Finset G => S.card) hZne
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS1
  have hS1' := hS1.2
  have inv : ∀ h : G, S1.image (h * ·) ⊆ S1 := by
    intro h
    set B := S1.image (h * ·)
    have cB : B.card = S1.card := Finset.card_image_of_injective _ (mul_right_injective h)
    have rB : rk (K := k) F B = rk (K := k) F S1 := rk_translate ρ v h S1
    have sub := rk_submod (K := k) F S1 B
    have sub' := Nat.mul_le_mul_left p sub
    have ce := Finset.card_union_add_card_inter S1 B
    have ce' := congrArg (· * q) ce
    simp only [Nat.add_mul, Nat.mul_add] at ce' sub'
    have r1 := hratio (S1 ∪ B)
    have r2 := hratio (S1 ∩ B)
    have e : (S1 ∪ B).card * q = p * rk (K := k) F (S1 ∪ B) := by
      have cB' : B.card * q = S1.card * q := by rw [cB]
      have rB' : p * rk (K := k) F B = p * rk (K := k) F S1 := by rw [rB]
      linarith
    have := hmax1 (S1 ∪ B) (by simp [e])
    have := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₂ := B)) this
    rw [this]; exact Finset.subset_union_right
  have pos1 : 0 < S1.card := by
    have := hmax1 S0 (by simp [hp, hq, Nat.mul_comm])
    have : 0 < S0.card := Finset.card_pos.mpr hS0.2
    omega
  obtain ⟨g0, hg0⟩ := Finset.card_pos.mp pos1
  have huniv : S1 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro g
    apply inv (g * g0⁻¹)
    exact Finset.mem_image.mpr ⟨g0, hg0, by simp⟩
  rw [huniv, Finset.card_univ, rk_univ ρ v hv] at hS1'
  have := hratio S
  have h3 : S.card * finrank k V * q ≤ Fintype.card G * rk (K := k) F S * q := by
    calc S.card * finrank k V * q = (S.card * q) * finrank k V := by ring
      _ ≤ (p * rk (K := k) F S) * finrank k V := Nat.mul_le_mul_right _ this
      _ = (Fintype.card G * q) * rk (K := k) F S := by rw [hS1']; ring
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h3 qpos

end OMA.Aux2

namespace OMA.Aux3
open Module

variable {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

lemma char_integral (ρ : Representation ℂ G V) (g : G) : IsIntegral ℤ (ρ.character g) := by
  unfold Representation.character
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits (LinearMap.charpoly (ρ g)))]
  apply IsIntegral.multiset_sum
  intro μ hμ
  have hroot := Polynomial.isRoot_of_mem_roots hμ
  have he := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).mpr hroot
  obtain ⟨x, hx⟩ := he.exists_hasEigenvector
  have h1 := hx.pow_apply (Fintype.card G)
  rw [← map_pow, pow_card_eq_one, map_one, Module.End.one_apply] at h1
  have h2 : μ ^ Fintype.card G = 1 := by
    have : (μ ^ Fintype.card G - 1) • x = 0 := by rw [sub_smul, ← h1, one_smul, sub_self]
    rcases smul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hx.2
  apply IsIntegral.of_pow (Fintype.card_pos (α := G))
  rw [h2]; exact isIntegral_one

lemma T_scalar (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    ∃ c : ℂ, (∑ g, ρ.character g⁻¹ • ρ g) = c • (1 : Module.End ℂ V) ∧
      c * finrank ℂ V = Fintype.card G := by
  set T : Module.End ℂ V := ∑ g, ρ.character g⁻¹ • ρ g with hT
  have hcomm : ∀ h x, T (ρ h x) = ρ h (T x) := by
    intro h x
    simp only [T, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    apply Fintype.sum_equiv (MulAut.conj h⁻¹).toEquiv
    intro g
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, inv_inv]
    congr 1
    · rw [show (h⁻¹ * g * h)⁻¹ = h⁻¹ * g⁻¹ * h⁻¹⁻¹ by group, Representation.char_conj]
    · rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
      congr 2; group
  let I := LinearMap.intertwiningMap_of_isIntertwiningMap (ρ := ρ) (σ := ρ) T hcomm
  obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 I
  have hTc : T = c • (1 : Module.End ℂ V) := by
    ext x
    have := congrArg (fun f : Representation.IntertwiningMap ρ ρ => f x) hc
    simpa [I] using this.symm
  refine ⟨c, hTc, ?_⟩
  have htr := congrArg (LinearMap.trace ℂ V) hTc
  rw [map_smul, LinearMap.trace_one, smul_eq_mul] at htr
  rw [← htr]
  have ho := Representation.char_orthonormal (ρ := ρ) (σ := ρ)
  rw [if_pos ⟨Representation.Equiv.refl ρ⟩, Nat.card_eq_fintype_card] at ho
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have : ∑ g : G, ρ.character g * ρ.character g⁻¹ = Fintype.card G := by
    field_simp at ho; simpa using ho
  rw [← this, hT, map_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

lemma c_integral (ρ : Representation ℂ G V) (v : V) (hv : v ≠ 0) (c : ℂ)
    (hT : (∑ g, ρ.character g⁻¹ • ρ g) = c • (1 : Module.End ℂ V)) : IsIntegral ℤ c := by
  classical
  let O : Subalgebra ℤ ℂ := Algebra.adjoin ℤ (Set.range ρ.character)
  have hOfg : (Subalgebra.toSubmodule O).FG :=
    fg_adjoin_of_finite (Set.finite_range _) (by rintro _ ⟨g, rfl⟩; exact char_integral ρ g)
  obtain ⟨s, hs⟩ := hOfg
  let N : Submodule ℤ (Module.End ℂ V) :=
    Submodule.span ℤ (Set.range (fun p : (↑s : Set ℂ) × G => (p.1 : ℂ) • ρ p.2))
  have memO : ∀ a, a ∈ O ↔ a ∈ Submodule.span ℤ (↑s : Set ℂ) := by
    intro a; rw [hs]; rfl
  have memN : ∀ a ∈ O, ∀ g, a • ρ g ∈ N := by
    intro a ha g
    rw [memO] at ha
    induction ha using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨(⟨x, hx⟩, g), rfl⟩
    | zero => rw [zero_smul]; exact N.zero_mem
    | add x y _ _ hx hy => rw [add_smul]; exact N.add_mem hx hy
    | smul z x _ hx => rw [smul_assoc]; exact N.smul_mem z hx
  have hc1 : ∀ g, c • ρ g = ∑ h, ρ.character h⁻¹ • ρ (h * g) := by
    intro g
    have : c • ρ g = (c • (1 : Module.End ℂ V)) * ρ g := by rw [smul_mul_assoc, one_mul]
    rw [this, ← hT, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h _
    rw [smul_mul_assoc, map_mul]
  have hmem : ∀ x ∈ N, c • x ∈ N := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨⟨a, ha⟩, g⟩, rfl⟩ := hx
      simp only
      rw [smul_comm, hc1, Finset.smul_sum]
      apply N.sum_mem
      intro h _
      rw [smul_smul]
      apply memN
      apply O.mul_mem
      · rw [memO]; exact Submodule.subset_span ha
      · exact Algebra.subset_adjoin ⟨h⁻¹, rfl⟩
    | zero => rw [smul_zero]; exact N.zero_mem
    | add x y _ _ hx hy => rw [smul_add]; exact N.add_mem hx hy
    | smul z x _ hx => rw [smul_comm]; exact N.smul_mem z hx
  have hNfg : N.FG := Submodule.fg_span (Set.finite_range _)
  have hN : N ≠ ⊥ := by
    intro hb
    have h1 := memN 1 O.one_mem 1
    rw [hb, Submodule.mem_bot, one_smul, map_one] at h1
    apply hv
    have := congrArg (fun f : Module.End ℂ V => f v) h1
    simpa using this
  exact isIntegral_of_smul_mem_submodule N hN hNfg c hmem

lemma dvd_card (ρ : Representation ℂ G V) [ρ.IsIrreducible] (v : V) (hv : v ≠ 0) :
    finrank ℂ V ∣ Fintype.card G := by
  obtain ⟨c, hT, hc⟩ := T_scalar ρ
  have hci := c_integral ρ v hv c hT
  haveI : Nontrivial V := ⟨⟨v, 0, hv⟩⟩
  have hn : (finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
  set q : ℚ := (Fintype.card G : ℚ) / finrank ℂ V with hq
  have hcq : c = algebraMap ℚ ℂ q := by
    rw [hq, map_div₀, map_natCast, map_natCast, ← hc]
    field_simp
  rw [hcq] at hci
  have hqi : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℂ) (RingHom.injective _)).mp hci
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqi
  have hn' : (finrank ℂ V : ℚ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
  have : (Fintype.card G : ℚ) = (y : ℚ) * finrank ℂ V := by
    rw [show (y : ℚ) = algebraMap ℤ ℚ y by simp, hy, hq]; field_simp
  have hz : (Fintype.card G : ℤ) = y * finrank ℂ V := by exact_mod_cast this
  have : (finrank ℂ V : ℤ) ∣ (Fintype.card G : ℤ) := ⟨y, by rw [hz, mul_comm]⟩
  exact_mod_cast this

end OMA.Aux3

theorem OMA.solution : type_of% @OMA.S_mo_253135.main := by
  intro G V _ _ _ _ _ ρ _ v hv
  classical
  haveI : Nontrivial V := ⟨⟨v, 0, hv⟩⟩
  set n := Module.finrank ℂ V with hn
  set k := Fintype.card G / n with hk
  have npos : 0 < n := Module.finrank_pos
  have hkn : k * n = Fintype.card G := Nat.div_mul_cancel (OMA.Aux3.dvd_card ρ v hv)
  set F : G → V := fun g => ρ g v with hF
  have hcond : ∀ J : Finset G, J.card ≤ OMA.Aux.R (K := ℂ) F (fun _ => (Finset.univ : Finset (Fin k))) J := by
    intro J
    unfold OMA.Aux.R
    simp only [Finset.mem_univ, Finset.filter_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    have := OMA.Aux2.density ρ v hv J
    rw [← hkn] at this
    have h2 : J.card * n ≤ (k * OMA.Aux.rk (K := ℂ) F J) * n := by
      calc J.card * n ≤ k * n * OMA.Aux.rk (K := ℂ) F J := this
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h2 npos
  obtain ⟨c, -, hind⟩ := OMA.Aux.rado (K := ℂ) F _ _ le_rfl hcond
  refine ⟨c, fun j => ⟨hind j, ?_⟩⟩
  -- cardinality
  have hle : ∀ j, (Finset.univ.filter (fun g => c g = j)).card ≤ n := by
    intro j
    have h := (hind j)
    have : LinearIndepOn ℂ F (↑(Finset.univ.filter (fun g => c g = j)) : Set G) := by
      simpa using h
    have h3 := LinearIndependent.fintype_card_le_finrank this
    simpa using h3
  have hsum : ∑ j : Fin k, (Finset.univ.filter (fun g => c g = j)).card = Fintype.card G :=
    (Finset.card_eq_sum_card_fiberwise (fun g _ => Finset.mem_univ (c g))).symm
  have heq : ∀ j, (Finset.univ.filter (fun g => c g = j)).card = n := by
    have h := (Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin k)))
      (f := fun j => (Finset.univ.filter (fun g => c g = j)).card) (g := fun _ => n)
      (fun j _ => hle j)).mp (by simp [hsum, ← hkn])
    exact fun j => h j (Finset.mem_univ _)
  have hli : LinearIndependent ℂ (fun x : (↑(Finset.univ.filter (fun g => c g = j)) : Set G) => F x) := by
    have : LinearIndepOn ℂ F (↑(Finset.univ.filter (fun g => c g = j)) : Set G) := by
      simpa using hind j
    exact this
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by simpa using heq j)
  have e : Set.range (fun x : (↑(Finset.univ.filter (fun g => c g = j)) : Set G) => F x) =
      (fun g => ρ g v) '' {g | c g = j} := by
    ext x; simp [hF]
  rw [← e]; exact hsp
