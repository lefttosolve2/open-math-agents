import OMAStatements.S_mo_98703
import Mathlib

namespace M98703

theorem cone_closed {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (ι → ℝ) →ₗ[ℝ] E) :
    ∀ s : Finset ι, IsClosed (T '' {t | (∀ k, 0 ≤ t k) ∧ ∀ k ∉ s, t k = 0}) := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  let V : Submodule ℝ (ι → ℝ) :=
    { carrier := {t | ∀ k ∉ s, t k = 0}
      add_mem' := by intro a b ha hb k hk; simp [ha k hk, hb k hk]
      zero_mem' := by intro k _; rfl
      smul_mem' := by intro c a ha k hk; simp [ha k hk] }
  by_cases hinj : LinearMap.ker (T.domRestrict V) = ⊥
  · have hce := LinearMap.isClosedEmbedding_of_injective hinj
    have hcl : IsClosed {v : V | ∀ k, 0 ≤ (v : ι → ℝ) k} := by
      have : IsClosed {t : ι → ℝ | ∀ k, 0 ≤ t k} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)
      exact this.preimage continuous_subtype_val
    have := hce.isClosedMap _ hcl
    convert this using 1
    ext y
    constructor
    · rintro ⟨t, ⟨h0, hs⟩, rfl⟩
      exact ⟨⟨t, hs⟩, h0, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, ⟨hv, v.2⟩, rfl⟩
  · obtain ⟨⟨μ, hμV⟩, hμker, hμ0⟩ := (Submodule.ne_bot_iff _).mp hinj
    have hTμ : T μ = 0 := by simpa using hμker
    have hμne : μ ≠ 0 := by
      intro h; apply hμ0; ext1; simpa using h
    -- choose a sign with a positive coordinate
    have key : ∀ ν : ι → ℝ, T ν = 0 → (∀ k ∉ s, ν k = 0) → (∃ k, 0 < ν k) →
        T '' {t | (∀ k, 0 ≤ t k) ∧ ∀ k ∉ s, t k = 0} =
          ⋃ k ∈ s.filter (fun k => 0 < ν k),
            T '' {t | (∀ k, 0 ≤ t k) ∧ ∀ l ∉ s.erase k, t l = 0} := by
      intro ν hTν hνs hpos
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop]
      constructor
      · rintro ⟨t, ⟨h0, hs⟩, rfl⟩
        have hne : (Finset.univ.filter (fun k => 0 < ν k)).Nonempty := by
          obtain ⟨k, hk⟩ := hpos; exact ⟨k, by simp [hk]⟩
        obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image _ (fun k => t k / ν k) hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk0 hmin
        have hk0s : k0 ∈ s := by
          by_contra h; have := hνs k0 h; linarith
        set lam := t k0 / ν k0 with hlam
        have hlam0 : 0 ≤ lam := div_nonneg (h0 k0) hk0.le
        refine ⟨k0, ⟨hk0s, hk0⟩, t - lam • ν, ⟨?_, ?_⟩, ?_⟩
        · intro k
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rcases lt_or_ge 0 (ν k) with hk | hk
          · have := hmin k hk
            rw [le_div_iff₀ hk] at this
            linarith
          · nlinarith [h0 k]
        · intro l hl
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hls : l ∈ s
          · have : l = k0 := by
              by_contra h; exact hl (Finset.mem_erase.mpr ⟨h, hls⟩)
            subst this
            rw [hlam]; field_simp; ring
          · rw [hs l hls, hνs l hls]; ring
        · rw [map_sub, map_smul, hTν, smul_zero, sub_zero]
      · rintro ⟨k, ⟨hks, _⟩, t, ⟨h0, hs⟩, rfl⟩
        refine ⟨t, ⟨h0, fun l hl => hs l (fun h => hl (Finset.mem_of_mem_erase h))⟩, rfl⟩
    have hcl : ∀ ν : ι → ℝ, T ν = 0 → (∀ k ∉ s, ν k = 0) → (∃ k, 0 < ν k) →
        IsClosed (T '' {t | (∀ k, 0 ≤ t k) ∧ ∀ k ∉ s, t k = 0}) := by
      intro ν h1 h2 h3
      rw [key ν h1 h2 h3]
      refine isClosed_biUnion_finset (fun k hk => ?_)
      simp only [Finset.mem_filter] at hk
      exact ih _ (Finset.erase_ssubset hk.1)
    by_cases hp : ∃ k, 0 < μ k
    · exact hcl μ hTμ hμV hp
    · push Not at hp
      obtain ⟨k, hk⟩ : ∃ k, μ k ≠ 0 := by
        by_contra h; push Not at h; exact hμne (funext h)
      refine hcl (-μ) (by simp [hTμ]) (fun k hk => by simp [hμV k hk]) ⟨k, ?_⟩
      have := hp k
      simp only [Pi.neg_apply]
      exact neg_pos.mpr (lt_of_le_of_ne this hk)


theorem farkas (n : ℕ) (x w : Fin n → Fin n → ℝ)
    (hFOC : ∀ Z : Fin n → Fin n → ℝ, (∀ i, ∑ j, Z i j = 0) → (∀ j, ∑ i, Z i j = 0) →
      (∀ i j, x i j = 0 → 0 ≤ Z i j) → ∑ i, ∑ j, w i j * Z i j ≤ 0) :
    ∃ α β : Fin n → ℝ, ∃ N : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ N i j) ∧
      (∀ i j, x i j ≠ 0 → N i j = 0) ∧ ∀ i j, w i j = α i + β j - N i j := by
  classical
  let T : ((Fin n × Bool) ⊕ ((Fin n × Bool) ⊕ (Fin n × Fin n)) → ℝ) →ₗ[ℝ]
      (Fin n → Fin n → ℝ) :=
    { toFun := fun t i j => (t (Sum.inl (i, true)) - t (Sum.inl (i, false))) +
          (t (Sum.inr (Sum.inl (j, true))) - t (Sum.inr (Sum.inl (j, false)))) -
          (if x i j = 0 then t (Sum.inr (Sum.inr (i, j))) else 0)
      map_add' := by
        intro a b; funext i j; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := by
        intro c a; funext i j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  set A := {t : (Fin n × Bool) ⊕ ((Fin n × Bool) ⊕ (Fin n × Fin n)) → ℝ |
    (∀ k, 0 ≤ t k) ∧ ∀ k ∉ (Finset.univ : Finset _), t k = 0} with hA
  have hcl : IsClosed (T '' A) := cone_closed T Finset.univ
  have hconv : Convex ℝ (T '' A) := by
    refine Convex.linear_image ?_ T
    intro a ha b hb p q hp hq _
    refine ⟨fun k => ?_, fun k hk => absurd (Finset.mem_univ k) hk⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := ha.1 k; have := hb.1 k; positivity
  by_cases hw : w ∈ T '' A
  · obtain ⟨t, ht, htw⟩ := hw
    refine ⟨fun i => t (Sum.inl (i, true)) - t (Sum.inl (i, false)),
      fun j => t (Sum.inr (Sum.inl (j, true))) - t (Sum.inr (Sum.inl (j, false))),
      fun i j => if x i j = 0 then t (Sum.inr (Sum.inr (i, j))) else 0, ?_, ?_, ?_⟩
    · intro i j; dsimp only; split_ifs
      · exact ht.1 _
      · exact le_rfl
    · intro i j h; simp [h]
    · intro i j; rw [← htw]; rfl
  · exfalso
    obtain ⟨f, u, hfu, hK⟩ := geometric_hahn_banach_point_closed hconv hcl hw
    have hu : u < 0 := by
      have := hK 0 ⟨0, ⟨fun k => le_rfl, fun k _ => rfl⟩, map_zero T⟩
      simpa using this
    have hfK : ∀ t, (∀ k, 0 ≤ t k) → 0 ≤ f (T t) := by
      intro t ht
      by_contra hneg
      push Not at hneg
      have hs : 0 < u / f (T t) := div_pos_of_neg_of_neg hu hneg
      have := hK (T ((u / f (T t)) • t))
        ⟨(u / f (T t)) • t, ⟨fun k => by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hs.le (ht k),
          fun k hk => absurd (Finset.mem_univ k) hk⟩, rfl⟩
      rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at this
      exact lt_irrefl _ this
    let E : Fin n → Fin n → (Fin n → Fin n → ℝ) := fun i j a b => if a = i ∧ b = j then 1 else 0
    let Y : Fin n → Fin n → ℝ := fun i j => f (E i j)
    have hdec : ∀ M : Fin n → Fin n → ℝ, f M = ∑ i, ∑ j, M i j * Y i j := by
      intro M
      have hM : M = ∑ i, ∑ j, M i j • E i j := by
        funext a b
        simp [E, Finset.sum_apply, ite_and]
      conv_lhs => rw [hM]
      simp [map_sum, map_smul, Y]
    have hrow : ∀ i, ∑ j, Y i j = 0 := by
      intro i
      have h1 := hfK (Pi.single (Sum.inl (i, true)) 1) (fun k => by
        simp only [Pi.single_apply]; split_ifs <;> norm_num)
      have h2 := hfK (Pi.single (Sum.inl (i, false)) 1) (fun k => by
        simp only [Pi.single_apply]; split_ifs <;> norm_num)
      rw [hdec] at h1 h2
      simp [T, Pi.single_apply] at h1 h2
      linarith
    have hcol : ∀ j, ∑ i, Y i j = 0 := by
      intro j
      have h1 := hfK (Pi.single (Sum.inr (Sum.inl (j, true))) 1) (fun k => by
        simp only [Pi.single_apply]; split_ifs <;> norm_num)
      have h2 := hfK (Pi.single (Sum.inr (Sum.inl (j, false))) 1) (fun k => by
        simp only [Pi.single_apply]; split_ifs <;> norm_num)
      rw [hdec] at h1 h2
      simp [T, Pi.single_apply] at h1 h2
      linarith
    have hzero : ∀ i j, x i j = 0 → Y i j ≤ 0 := by
      intro i j hx
      have h1 := hfK (Pi.single (Sum.inr (Sum.inr (i, j))) 1) (fun k => by
        simp only [Pi.single_apply]; split_ifs <;> norm_num)
      rw [hdec] at h1
      simp [T, Pi.single_apply] at h1
      have hh : ∀ a b, (if x a b = 0 then if a = i ∧ b = j then Y a b else 0 else 0) =
          if a = i ∧ b = j then Y i j else 0 := by
        intro a b
        by_cases h : a = i ∧ b = j
        · obtain ⟨rfl, rfl⟩ := h; simp [hx]
        · simp [h]
      simp only [hh] at h1
      simp [ite_and] at h1
      linarith
    have := hFOC (fun i j => -Y i j)
      (fun i => by simp [Finset.sum_neg_distrib, hrow i])
      (fun j => by simp [Finset.sum_neg_distrib, hcol j])
      (fun i j hx => by simpa using hzero i j hx)
    have hfw := hdec w
    simp only [mul_neg, Finset.sum_neg_distrib] at this
    linarith


theorem L_eq {n : ℕ} (c y : Matrix (Fin n) (Fin n) ℝ) (h : ∀ i j, c i j ≠ 0 → 0 < y i j) :
    OMA.S_mo_98703.emissionLikelihood c y = Real.exp (∑ i, ∑ j, c i j * Real.log (y i j)) := by
  unfold OMA.S_mo_98703.emissionLikelihood
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  by_cases hc : c i j = 0
  · simp [hc]
  · rw [show Real.rpow (y i j) (c i j) = y i j ^ c i j from rfl, Real.rpow_def_of_pos (h i j hc),
      mul_comm]

theorem L_nonneg {n : ℕ} (c y : Matrix (Fin n) (Fin n) ℝ) (hy : ∀ i j, 0 ≤ y i j) :
    0 ≤ OMA.S_mo_98703.emissionLikelihood c y := by
  unfold OMA.S_mo_98703.emissionLikelihood
  exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hy i j) _

theorem exists_max {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (hc : ∀ i j, 0 ≤ c i j) :
    ∃ emissions ∈ doublyStochastic ℝ (Fin n),
      ∀ candidate ∈ doublyStochastic ℝ (Fin n),
        OMA.S_mo_98703.emissionLikelihood c candidate ≤
          OMA.S_mo_98703.emissionLikelihood c emissions := by
  have hcomp : IsCompact (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    rw [doublyStochastic_eq_convexHull_permMatrix]
    exact (Set.finite_range (fun σ : Equiv.Perm (Fin n) => σ.permMatrix ℝ)).isCompact_convexHull ℝ
  have hcont : Continuous (OMA.S_mo_98703.emissionLikelihood c) := by
    unfold OMA.S_mo_98703.emissionLikelihood
    refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
    exact Continuous.rpow_const (continuous_id.matrix_elem i j) (fun _ => Or.inr (hc i j))
  obtain ⟨x, hx, hmax⟩ := hcomp.exists_isMaxOn ⟨1, (doublyStochastic ℝ (Fin n)).one_mem⟩
    hcont.continuousOn
  exact ⟨x, hx, fun y hy => hmax hy⟩


theorem suff {n : ℕ} (c x : Matrix (Fin n) (Fin n) ℝ) (hc : ∀ i j, 0 ≤ c i j)
    (hx : x ∈ doublyStochastic ℝ (Fin n)) (α β : Fin n → ℝ)
    (H : ∀ i j, 0 ≤ α i + β j ∧ c i j = x i j * (α i + β j)) :
    ∀ y ∈ doublyStochastic ℝ (Fin n),
      OMA.S_mo_98703.emissionLikelihood c y ≤ OMA.S_mo_98703.emissionLikelihood c x := by
  intro y hy
  rw [mem_doublyStochastic_iff_sum] at hx hy
  obtain ⟨hx0, hxr, hxc⟩ := hx
  obtain ⟨hy0, hyr, hyc⟩ := hy
  have hpt : ∀ i j, Real.rpow (y i j) (c i j) ≤
      Real.rpow (x i j) (c i j) * Real.exp ((α i + β j) * (y i j - x i j)) := by
    intro i j
    obtain ⟨hs, hcx⟩ := H i j
    by_cases hc0 : c i j = 0
    · have : 0 ≤ (α i + β j) * (y i j - x i j) := by
        by_cases hx0' : x i j = 0
        · rw [hx0', sub_zero]; exact mul_nonneg hs (hy0 i j)
        · have : α i + β j = 0 := by
            rcases mul_eq_zero.mp (hcx.symm.trans hc0) with h | h
            · exact absurd h hx0'
            · exact h
          rw [this, zero_mul]
      show y i j ^ c i j ≤ x i j ^ c i j * Real.exp ((α i + β j) * (y i j - x i j))
      rw [hc0, Real.rpow_zero, Real.rpow_zero, one_mul]
      exact Real.one_le_exp this
    · have hxp : 0 < x i j := by
        rcases (hx0 i j).lt_or_eq with h | h
        · exact h
        · exfalso; apply hc0; rw [hcx, ← h, zero_mul]
      have hcpos : 0 < c i j := lt_of_le_of_ne (hc i j) (Ne.symm hc0)
      have hyx : y i j / x i j ≤ Real.exp (y i j / x i j - 1) := by
        linarith [Real.add_one_le_exp (y i j / x i j - 1)]
      have h1 : (y i j / x i j) ^ (c i j) ≤ (Real.exp (y i j / x i j - 1)) ^ (c i j) :=
        Real.rpow_le_rpow (div_nonneg (hy0 i j) hxp.le) hyx hcpos.le
      rw [← Real.exp_mul] at h1
      have h2 : (y i j / x i j - 1) * c i j = (α i + β j) * (y i j - x i j) := by
        rw [hcx]; field_simp
      rw [h2] at h1
      have h3 : y i j ^ c i j = x i j ^ c i j * (y i j / x i j) ^ c i j := by
        rw [← Real.mul_rpow hxp.le (div_nonneg (hy0 i j) hxp.le)]
        congr 1; field_simp
      show y i j ^ c i j ≤ x i j ^ c i j * Real.exp ((α i + β j) * (y i j - x i j))
      rw [h3]
      exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hxp.le _)
  have hsum : ∑ i, ∑ j, (α i + β j) * (y i j - x i j) = 0 := by
    have e1 : ∀ i, ∑ j, (y i j - x i j) = 0 := by
      intro i; rw [Finset.sum_sub_distrib, hyr i, hxr i, sub_self]
    have e2 : ∀ j, ∑ i, (y i j - x i j) = 0 := by
      intro j; rw [Finset.sum_sub_distrib, hyc j, hxc j, sub_self]
    have : ∑ i, ∑ j, (α i + β j) * (y i j - x i j) =
        ∑ i, α i * ∑ j, (y i j - x i j) + ∑ j, β j * ∑ i, (y i j - x i j) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun i j => β j * (y i j - x i j))]
    rw [this]; simp [e1, e2]
  unfold OMA.S_mo_98703.emissionLikelihood
  calc ∏ i, ∏ j, Real.rpow (y i j) (c i j)
      ≤ ∏ i, ∏ j, (Real.rpow (x i j) (c i j) * Real.exp ((α i + β j) * (y i j - x i j))) := by
        refine Finset.prod_le_prod (fun i _ => Finset.prod_nonneg fun j _ =>
          Real.rpow_nonneg (hy0 i j) _) (fun i _ => ?_)
        exact Finset.prod_le_prod (fun j _ => Real.rpow_nonneg (hy0 i j) _) (fun j _ => hpt i j)
    _ = (∏ i, ∏ j, Real.rpow (x i j) (c i j)) *
          Real.exp (∑ i, ∑ j, (α i + β j) * (y i j - x i j)) := by
        rw [Real.exp_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    _ = ∏ i, ∏ j, Real.rpow (x i j) (c i j) := by rw [hsum, Real.exp_zero, mul_one]


theorem pos_of_max {n : ℕ} (c x : Matrix (Fin n) (Fin n) ℝ)
    (hx : x ∈ doublyStochastic ℝ (Fin n))
    (hmax : ∀ y ∈ doublyStochastic ℝ (Fin n),
      OMA.S_mo_98703.emissionLikelihood c y ≤ OMA.S_mo_98703.emissionLikelihood c x) :
    ∀ i j, c i j ≠ 0 → 0 < x i j := by
  intro i j hc
  have hx0 := (mem_doublyStochastic_iff_sum.mp hx).1
  rcases (hx0 i j).lt_or_eq with h | h
  · exact h
  exfalso
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
  let J : Matrix (Fin n) (Fin n) ℝ := fun _ _ => 1 / (n : ℝ)
  have hJ : J ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ => by positivity, fun _ => ?_, fun _ => ?_⟩ <;>
    · simp only [J, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
  have hLJ : 0 < OMA.S_mo_98703.emissionLikelihood c J := by
    unfold OMA.S_mo_98703.emissionLikelihood
    exact Finset.prod_pos fun a _ => Finset.prod_pos fun b _ =>
      Real.rpow_pos_of_pos (by simp only [J]; positivity) _
  have hLx : OMA.S_mo_98703.emissionLikelihood c x = 0 := by
    unfold OMA.S_mo_98703.emissionLikelihood
    refine Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
    show x i j ^ c i j = 0
    rw [← h]; exact Real.zero_rpow hc
  have := hmax J hJ
  linarith

theorem foc {n : ℕ} (c x : Matrix (Fin n) (Fin n) ℝ)
    (hx : x ∈ doublyStochastic ℝ (Fin n))
    (hmax : ∀ y ∈ doublyStochastic ℝ (Fin n),
      OMA.S_mo_98703.emissionLikelihood c y ≤ OMA.S_mo_98703.emissionLikelihood c x)
    (hpos : ∀ i j, c i j ≠ 0 → 0 < x i j) :
    ∀ Z : Fin n → Fin n → ℝ, (∀ i, ∑ j, Z i j = 0) → (∀ j, ∑ i, Z i j = 0) →
      (∀ i j, x i j = 0 → 0 ≤ Z i j) → ∑ i, ∑ j, (c i j / x i j) * Z i j ≤ 0 := by
  intro Z hr hcl hz
  by_contra hD
  push Not at hD
  obtain ⟨hx0, hxr, hxc⟩ := mem_doublyStochastic_iff_sum.mp hx
  let g : ℝ → ℝ := fun t => ∑ i, ∑ j, c i j * Real.log (x i j + t * Z i j)
  have hg : HasDerivAt g (∑ i, ∑ j, (c i j / x i j) * Z i j) 0 := by
    show HasDerivAt (fun t => ∑ i, ∑ j, c i j * Real.log (x i j + t * Z i j)) _ 0
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    by_cases hc : c i j = 0
    · simp only [hc, zero_mul, zero_div]
      exact hasDerivAt_const _ _
    · have hxp := hpos i j hc
      have h1 : HasDerivAt (fun t : ℝ => x i j + t * Z i j) (Z i j) 0 :=
        (hasDerivAt_mul_const (Z i j)).const_add (x i j)
      have h2 := (h1.log (by simp [hxp.ne'])).const_mul (c i j)
      refine h2.congr_deriv ?_
      simp only [zero_mul, add_zero]
      ring
  have hslope := hg.tendsto_slope_zero_right
  have ev1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < t⁻¹ • (g (0 + t) - g 0) := hslope.eventually (lt_mem_nhds hD)
  have ev2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i j,
      0 ≤ x i j + t * Z i j ∧ (x i j ≠ 0 → 0 < x i j + t * Z i j) := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases h0 : x i j = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine ⟨?_, fun h => absurd h0 h⟩
      rw [h0, zero_add]; exact mul_nonneg (le_of_lt ht) (hz i j h0)
    · have hxp : 0 < x i j := lt_of_le_of_ne (hx0 i j) (Ne.symm h0)
      have ht : Filter.Tendsto (fun t : ℝ => x i j + t * Z i j) (nhds 0) (nhds (x i j)) := by
        have hc : Continuous (fun t : ℝ => x i j + t * Z i j) := by fun_prop
        exact hc.tendsto' 0 (x i j) (by simp)
      have : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < x i j + t * Z i j :=
        (ht.eventually (lt_mem_nhds hxp)).filter_mono nhdsWithin_le_nhds
      filter_upwards [this] with t htt
      exact ⟨htt.le, fun _ => htt⟩
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := ((ev1.and ev2).and self_mem_nhdsWithin).exists
  let y : Matrix (Fin n) (Fin n) ℝ := fun i j => x i j + t * Z i j
  have hy : y ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => (h2 i j).1, fun i => ?_, fun j => ?_⟩
    · simp only [y, Finset.sum_add_distrib, ← Finset.mul_sum, hr i, hxr i]; ring
    · simp only [y, Finset.sum_add_distrib, ← Finset.mul_sum, hcl j, hxc j]; ring
  have hLy : OMA.S_mo_98703.emissionLikelihood c y = Real.exp (g t) :=
    L_eq c y fun i j hc => (h2 i j).2 (hpos i j hc).ne'
  have hLx : OMA.S_mo_98703.emissionLikelihood c x = Real.exp (g 0) := by
    rw [L_eq c x hpos]; simp [g]
  have hgt : g 0 < g t := by
    rw [zero_add, smul_eq_mul] at h1
    have ht' : (0 : ℝ) < t := ht
    have := (mul_pos_iff_of_pos_left (inv_pos.mpr ht')).mp h1
    linarith
  have := hmax y hy
  rw [hLy, hLx, Real.exp_le_exp] at this
  linarith

end M98703

theorem OMA.solution : type_of% @OMA.S_mo_98703.main := by
  intro n c hc
  refine ⟨M98703.exists_max c hc, fun x hx => ⟨fun hmax => ?_, fun ⟨α, β, H⟩ => M98703.suff c x hc hx α β H⟩⟩
  have hpos := M98703.pos_of_max c x hx hmax
  have hx0 := (mem_doublyStochastic_iff_sum.mp hx).1
  obtain ⟨α, β, N, hN0, hNx, hw⟩ :=
    M98703.farkas n (fun i j => x i j) (fun i j => c i j / x i j) (M98703.foc c x hx hmax hpos)
  refine ⟨α, β, fun i j => ⟨?_, ?_⟩⟩
  · have := hw i j
    have : 0 ≤ c i j / x i j := div_nonneg (hc i j) (hx0 i j)
    linarith [hN0 i j, hw i j]
  · by_cases h0 : x i j = 0
    · have : c i j = 0 := by
        by_contra hc0; have := hpos i j hc0; rw [h0] at this; exact lt_irrefl _ this
      rw [this, h0, zero_mul]
    · have h1 : c i j / x i j = α i + β j - N i j := hw i j
      have h2 : N i j = 0 := hNx i j h0
      rw [h2, sub_zero] at h1
      rw [← h1, mul_div_cancel₀ _ h0]
