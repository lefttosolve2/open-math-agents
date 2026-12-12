import OMAStatements.S_arxiv_2604_28116

-- Reduction arxiv-2604.28116.R2 of The proportion of permutations fixing a k-set
-- Credit: @nikcron
-- The open part becomes a test on two explicit finite-dimensional integrals.
-- The two directions are proved, including the passage from square diagonals
-- to fixed-k limits, so the test loses no information under the transfer formula.
--
-- Reference: B. Green and M. Sawhney, https://arxiv.org/abs/2604.28116,
-- Theorem 1.1, Propositions 1.3 and 1.4, and Lemma 10.1. H1 is the analytic
-- number theory input from this work, recast on a finite diagonal. H2 isolates
-- the unsolved part. Neither hypothesis presupposes a smooth periodic profile.
--
-- We use the periodization of exp(a*t)*(1-exp(-exp(-t))). Its multiplier
-- never vanishes in the whole range 0 < a < 1 and positive log period L.
-- Normal convergence in a complex strip yields analyticity before averaging.
-- The phase distribution may have atoms. All differentiation is on the kernel.
-- The converse uses Fourier uniqueness and sampling along floor(2^(n+x)).
--
-- For the remaining numerical difficulty we also give an exact sampling
-- identity. The lower power in H2 can be estimated without storing an
-- exponentially large set. See lower_power_by_sampling and first_mode_weight.
-- This is a finite-length result. It supplies no bound on convergence in H2.

open Filter
open scoped Topology ContDiff Classical

namespace OMA.R_arxiv_2604_28116_R2

-- The orbit decomposition through the recurrence and the initial averaging bounds
-- are due to @Corcholog. We strengthen the limit with a uniform two-sided bracket.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/arxiv-2604.28116.R1.lean#L16-L36 (via LTS Wiki)
private lemma fixedSetProbability_eq (m k : ℕ) :
    OMA.S_arxiv_2604_28116.fixedSetProbability m k =
      (((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun (σ : Equiv.Perm (Fin m)) =>
        ∃ A : Finset (Fin m), A.card = k ∧ A.image ⇑σ = A)).card : ℝ) / (m.factorial : ℝ) := by
  unfold OMA.S_arxiv_2604_28116.fixedSetProbability
  dsimp only
  congr 2
  symm
  refine Finset.card_bij (fun (σ : Equiv.Perm (Fin m)) _ => (⇑σ : Fin m → Fin m)) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    refine ⟨?_, hσ⟩
    simp [Bind.bind, Pure.pure]
  · intro σ₁ _ σ₂ _ h
    exact DFunLike.coe_injective h
  · intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hmem, hgood⟩
    simp only [Bind.bind, Pure.pure, Finset.mem_sup, Finset.mem_univ, Finset.mem_singleton,
      true_and] at hmem
    rcases hmem with ⟨σ, rfl⟩
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/arxiv-2604.28116.R1.lean#L38-L78 (via LTS Wiki)
private lemma card_good_on_equiv {α : Type*} [Fintype α] [DecidableEq α] (j k : ℕ)
    (hcard : Fintype.card α = j) :
    ((Finset.univ : Finset (Equiv.Perm α)).filter (fun (τ : Equiv.Perm α) =>
      ∃ A : Finset α, A.card = k ∧ A.image ⇑τ = A)).card =
    ((Finset.univ : Finset (Equiv.Perm (Fin j))).filter (fun (τ : Equiv.Perm (Fin j)) =>
      ∃ A : Finset (Fin j), A.card = k ∧ A.image ⇑τ = A)).card := by
  let e : α ≃ Fin j := Fintype.equivFinOfCardEq hcard
  let conj : Equiv.Perm α ≃ Equiv.Perm (Fin j) := Equiv.permCongr e
  refine Finset.card_bij (fun τ _ => conj τ) ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rcases hτ with ⟨A, hAcard, hAimg⟩
    refine ⟨A.image e, by rw [Finset.card_image_of_injective _ e.injective, hAcard], ?_⟩
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, ⟨a, ha, rfl⟩, rfl⟩
      have hτa : τ a ∈ A := by rw [← hAimg]; exact Finset.mem_image_of_mem τ ha
      exact ⟨τ a, hτa, by simp [conj]⟩
    · rintro ⟨a, ha, rfl⟩
      have hpre : a ∈ A.image τ := by rw [hAimg]; exact ha
      rcases Finset.mem_image.mp hpre with ⟨b, hb, rfl⟩
      exact ⟨e b, ⟨b, hb, rfl⟩, by simp [conj]⟩
  · intro τ₁ _ τ₂ _ h
    exact conj.injective h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rcases hσ with ⟨B, hBcard, hBimg⟩
    refine ⟨conj.symm σ, ?_, conj.apply_symm_apply σ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨B.image e.symm, by rw [Finset.card_image_of_injective _ e.symm.injective, hBcard], ?_⟩
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, ⟨b, hb, rfl⟩, rfl⟩
      have hσb : σ b ∈ B := by rw [← hBimg]; exact Finset.mem_image_of_mem σ hb
      exact ⟨σ b, hσb, by simp [conj]⟩
    · rintro ⟨b, hb, rfl⟩
      have hpre : b ∈ B.image σ := by rw [hBimg]; exact hb
      rcases Finset.mem_image.mp hpre with ⟨c, hc, rfl⟩
      exact ⟨e.symm c, ⟨c, hc, rfl⟩, by simp [conj]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/arxiv-2604.28116.R1.lean#L80-L259 (via LTS Wiki)
private lemma card_fullCycles {n : ℕ} (S : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∈ S) :
    ((Finset.univ : Finset (Equiv.Perm S)).filter
      (fun τ => ∀ x : S, τ.SameCycle ⟨0, h0⟩ x)).card = (S.card - 1).factorial := by
  have hlpos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, S.card = m + 1 := ⟨S.card - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel]
  let z0 : S := ⟨0, h0⟩
  let shift : Equiv.Perm (Fin (m + 1)) := Equiv.addRight (1 : Fin (m + 1))
  have hshift_pow : ∀ k : ℕ, (shift ^ k) (0 : Fin (m + 1)) = Fin.ofNat (m + 1) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      ext
      simp [shift, Fin.val_add, Nat.add_mod]
  let E := {e : Fin (m + 1) ≃ S // e 0 = z0}
  let toPerm : E → Equiv.Perm S := fun e => e.1.symm.trans (shift.trans e.1)
  have htoPerm_pow : ∀ (e : E) (k : ℕ), (toPerm e ^ k) z0 = e.1 (Fin.ofNat (m + 1) k) := by
    intro e k
    have hconj : ∀ t : ℕ, (toPerm e ^ t) z0 = e.1 ((shift ^ t) 0) := by
      intro t
      induction t with
      | zero => simp [e.2]
      | succ t ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        simp [toPerm, pow_succ']
    rw [hconj k, hshift_pow k]
  have hbij_card : ((Finset.univ : Finset (Equiv.Perm S)).filter
      (fun τ => ∀ x : S, τ.SameCycle z0 x)).card = Fintype.card E := by
    symm
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun e _ => toPerm e) ?_ ?_ ?_
    · intro e _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x
      refine ⟨((e.1.symm x : Fin (m + 1)) : ℕ), ?_⟩
      change (toPerm e ^ ((e.1.symm x : Fin (m + 1)) : ℕ)) z0 = x
      rw [htoPerm_pow e, show Fin.ofNat (m + 1) ((e.1.symm x : Fin (m + 1)) : ℕ) = e.1.symm x from
        Fin.ext (Nat.mod_eq_of_lt (e.1.symm x).isLt), Equiv.apply_symm_apply]
    · intro e₁ _ e₂ _ h
      apply Subtype.ext
      apply Equiv.ext
      intro i
      have h1 := htoPerm_pow e₁ i.val
      have h2 := htoPerm_pow e₂ i.val
      have hi : Fin.ofNat (m + 1) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [hi] at h1 h2
      rw [← h1, ← h2, h]
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      let d := Function.minimalPeriod (⇑τ) z0
      have hd_pos : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts (by
        rw [Function.mem_periodicPts]
        refine ⟨orderOf τ, orderOf_pos τ, ?_⟩
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
        rfl)
      have hpow_d : (τ ^ d) z0 = z0 := by
        rw [Equiv.Perm.coe_pow]
        exact Function.iterate_minimalPeriod
      have hsurj : ∀ x : S, ∃ r : ℕ, r < d ∧ (τ ^ r) z0 = x := by
        intro x
        rcases hτ x with ⟨k, rfl⟩
        have hmod : (τ ^ k) z0 = (τ ^ (k % (d : ℤ)).toNat) z0 := by
          have hdiv : (d : ℤ) * (k / (d : ℤ)) + k % (d : ℤ) = k := by
            rw [Int.emod_def]; ring
          have hnn : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (by omega)
          have h1 : (τ ^ k) z0 = (τ ^ ((d : ℤ) * (k / (d : ℤ)) + k % (d : ℤ))) z0 := by
            rw [hdiv]
          rw [h1, zpow_add, Equiv.Perm.mul_apply, ← Int.toNat_of_nonneg hnn, zpow_natCast]
          have hfix : ∀ t : ℤ, (τ ^ ((d : ℤ) * t)) z0 = z0 := by
            intro t
            have hpow_z : (τ ^ (d : ℤ)) z0 = z0 := by simpa [zpow_natCast] using hpow_d
            rw [zpow_mul]
            exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hpow_z t
          have hcomm : (τ ^ ((d : ℤ) * (k / (d : ℤ)))) ((τ ^ (k % (d : ℤ)).toNat) z0) =
              (τ ^ (k % (d : ℤ)).toNat) ((τ ^ ((d : ℤ) * (k / (d : ℤ)))) z0) := by
            rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_natCast,
              ← zpow_add, ← zpow_add, add_comm ((d : ℤ) * (k / (d : ℤ)))]
          rw [hcomm, hfix]
          simp [max_eq_left hnn]
        refine ⟨(k % (d : ℤ)).toNat, ?_, hmod.symm⟩
        have hlt := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < d)
        omega
      let f : Fin d → S := fun i => (τ ^ i.val) z0
      have hf_inj : Function.Injective f := by
        intro i j hij
        have := Function.iterate_injOn_Iio_minimalPeriod (f := ⇑τ) (x := z0) i.isLt j.isLt
          (by simpa [f, Equiv.Perm.coe_pow] using hij)
        exact Fin.ext this
      have hf_surj : Function.Surjective f := by
        intro x
        rcases hsurj x with ⟨r, hr, rfl⟩
        exact ⟨⟨r, hr⟩, rfl⟩
      let ef : Fin d ≃ S := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      have hd_eq : d = m + 1 := by
        have h1 := Fintype.card_congr ef
        rw [Fintype.card_fin, Fintype.card_coe, hm] at h1
        exact h1
      let e : Fin (m + 1) ≃ S := (finCongr hd_eq.symm).trans ef
      have he0 : e 0 = z0 := by
        change f ((finCongr hd_eq.symm) 0) = z0
        simp [f]
      refine ⟨⟨e, he0⟩, Finset.mem_univ _, ?_⟩
      apply Equiv.ext
      intro x
      obtain ⟨i, rfl⟩ := e.surjective x
      simp only [toPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
      have hi : e i = (τ ^ i.val) z0 := by
        change f ((finCongr hd_eq.symm) i) = (τ ^ i.val) z0
        simp [f]
      have hsucc : e (shift i) = (τ ^ (i.val + 1)) z0 := by
        change f ((finCongr hd_eq.symm) (shift i)) = (τ ^ (i.val + 1)) z0
        dsimp only [f]
        by_cases hlast : i.val + 1 < m + 1
        · have hval : (shift i).val = i.val + 1 := by
            simp [shift, Fin.val_add, Nat.mod_eq_of_lt hlast]
          have hcast : ((finCongr hd_eq.symm) (shift i)).val = i.val + 1 := by
            simpa using hval
          rw [hcast]
        · have heqm : i.val + 1 = m + 1 := by omega
          have hval : (shift i).val = 0 := by
            simp [shift, Fin.val_add, heqm]
          have hcast : ((finCongr hd_eq.symm) (shift i)).val = 0 := by
            simpa using hval
          rw [hcast, pow_zero, Equiv.Perm.coe_one, id_eq, heqm, ← hd_eq, hpow_d]
      rw [hsucc, hi, pow_succ', Equiv.Perm.mul_apply]
  rw [hbij_card]
  let S' := {x : S // x ≠ z0}
  have hcardS' : Fintype.card S' = m := by
    have h1 := Fintype.card_subtype_compl (fun x : S => x = z0)
    simp only [Fintype.card_unique, Fintype.card_coe, hm] at h1
    simpa [S'] using h1
  let eE : E ≃ (Fin m ≃ S') :=
    { toFun := fun e =>
        Equiv.ofBijective
          (fun i => ⟨e.1 i.succ, fun h => by
            have := e.1.injective (h.trans e.2.symm)
            exact Fin.succ_ne_zero i this⟩)
          ⟨fun a b h => Fin.succ_injective _ (e.1.injective (Subtype.ext_iff.mp h)),
           fun ⟨x, hx⟩ => by
             let j := e.1.symm x
             have hj0 : j ≠ 0 := fun h => hx (by
               have := congrArg e.1 h
               simpa [j, e.2] using this)
             obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero hj0
             exact ⟨i, Subtype.ext (by dsimp only; rw [← hi]; simp [j])⟩⟩
      invFun := fun g =>
        ⟨Equiv.ofBijective
          (fun i => if h : i = 0 then z0 else (g (i.pred h)).1)
          ⟨fun a b hab => by
             by_cases ha : a = 0 <;> by_cases hb : b = 0
             · rw [ha, hb]
             · simp only [ha, hb, ↓reduceDIte] at hab
               exact absurd hab.symm (g (b.pred hb)).2
             · simp only [ha, hb, ↓reduceDIte] at hab
               exact absurd hab (g (a.pred ha)).2
             · simp only [ha, hb, ↓reduceDIte] at hab
               have hpred := g.injective (Subtype.ext hab)
               rw [← Fin.succ_pred a ha, ← Fin.succ_pred b hb, hpred],
           fun x => by
             by_cases hx : x = z0
             · exact ⟨0, by simp [hx]⟩
             · refine ⟨(g.symm ⟨x, hx⟩).succ, ?_⟩
               simp⟩,
         by simp⟩
      left_inv := fun e => by
        apply Subtype.ext; apply Equiv.ext; intro i
        by_cases hi : i = 0
        · simp [hi, e.2]
        · simp only [Equiv.ofBijective_apply, hi, ↓reduceDIte]
          change e.1 (i.pred hi).succ = e.1 i
          rw [Fin.succ_pred]
      right_inv := fun g => by
        apply Equiv.ext; intro i
        apply Subtype.ext
        simp }
  rw [Fintype.card_congr eE,
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin m)) (Fintype.equivFinOfCardEq hcardS')),
    Fintype.card_perm, Fintype.card_fin]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/arxiv-2604.28116.R1.lean#L261-L491 (via LTS Wiki)
private lemma fiber_bounds {n k : ℕ} (S : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∈ S) :
    let goodS := (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
      (fun (σ : Equiv.Perm (Fin (n + 1))) =>
        (Finset.univ.filter (fun x => σ.SameCycle 0 x)) = S ∧
        ∃ A : Finset (Fin (n + 1)), A.card = k ∧ A.image ⇑σ = A)
    let goodComp := (Finset.univ : Finset (Equiv.Perm (Fin Sᶜ.card))).filter
      (fun (τ : Equiv.Perm (Fin Sᶜ.card)) =>
        ∃ A : Finset (Fin Sᶜ.card), A.card = k ∧ A.image ⇑τ = A)
    (S.card - 1).factorial * goodComp.card ≤ goodS.card ∧
    goodS.card ≤ (S.card - 1).factorial * goodComp.card +
      if S.card ≤ k then (S.card - 1).factorial * Sᶜ.card.factorial else 0 := by
  intro goodS goodComp
  let FC := (Finset.univ : Finset (Equiv.Perm S)).filter
    (fun τ => ∀ x : S, τ.SameCycle ⟨0, h0⟩ x)
  let G2 := (Finset.univ : Finset (Equiv.Perm (Sᶜ : Finset (Fin (n + 1))))).filter
    (fun (τ : Equiv.Perm (Sᶜ : Finset (Fin (n + 1)))) =>
      ∃ A : Finset (Sᶜ : Finset (Fin (n + 1))), A.card = k ∧ A.image ⇑τ = A)
  have hFC : FC.card = (S.card - 1).factorial := card_fullCycles S h0
  have hG2 : G2.card = goodComp.card := card_good_on_equiv Sᶜ.card k (Fintype.card_coe Sᶜ)
  let eSum : Fin (n + 1) ≃ (S : Type) ⊕ (Sᶜ : Finset (Fin (n + 1))) :=
    { toFun := fun x => if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      invFun := fun s => match s with | Sum.inl a => a.1 | Sum.inr b => b.1
      left_inv := fun x => by by_cases hx : x ∈ S <;> simp [hx]
      right_inv := fun s => by
        rcases s with ⟨a, ha⟩ | ⟨b, hb⟩
        · simp [ha]
        · simp [Finset.mem_compl.mp hb] }
  let combine : Equiv.Perm S × Equiv.Perm (Sᶜ : Finset (Fin (n + 1))) →
      Equiv.Perm (Fin (n + 1)) :=
    fun p => eSum.trans ((Equiv.sumCongr p.1 p.2).trans eSum.symm)
  have hcombine_inj : Function.Injective combine := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    have h1 : a1 = a2 := by
      apply Equiv.ext; intro x
      have hx := congrArg (fun σ => σ x.1) h
      simp only [combine, Equiv.trans_apply, eSum, Equiv.coe_fn_mk, x.2, ↓reduceDIte,
        Equiv.sumCongr_apply, Sum.map_inl] at hx
      exact Subtype.ext hx
    have h2 : b1 = b2 := by
      apply Equiv.ext; intro x
      have hx := congrArg (fun σ => σ x.1) h
      have hxnot : x.1 ∉ S := Finset.mem_compl.mp x.2
      simp only [combine, Equiv.trans_apply, eSum, Equiv.coe_fn_mk, hxnot, ↓reduceDIte,
        Equiv.sumCongr_apply, Sum.map_inr] at hx
      exact Subtype.ext hx
    exact Prod.ext h1 h2
  have hcombine_orbit : ∀ p : Equiv.Perm S × Equiv.Perm (Sᶜ : Finset (Fin (n + 1))),
      p.1 ∈ FC →
      Finset.univ.filter (fun x => (combine p).SameCycle 0 x) = S := by
    intro ⟨τ₁, τ₂⟩ hτ₁
    simp only [FC, Finset.mem_filter, Finset.mem_univ, true_and] at hτ₁
    have hpow : ∀ (m : ℤ) (a : S), ((combine (τ₁, τ₂)) ^ m) a.1 = ((τ₁ ^ m) a).1 := by
      intro m
      have hstep : ∀ (a : S), combine (τ₁, τ₂) a.1 = (τ₁ a).1 := fun a => by
        simp [combine, eSum, a.2]
      have hinv : ∀ (a : S), (combine (τ₁, τ₂))⁻¹ a.1 = (τ₁⁻¹ a).1 := fun a => by
        have := hstep (τ₁⁻¹ a)
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
        exact (Equiv.Perm.eq_inv_iff_eq.mpr this).symm
      induction m using Int.induction_on with
      | zero => intro a; rfl
      | succ k ih =>
        intro a
        rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply,
          ih, hstep, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      | pred k ih =>
        intro a
        rw [show (-k : ℤ) - 1 = (-1 : ℤ) + (-k : ℤ) by ring, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply, ih, hinv, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨m, rfl⟩
      have := hpow m ⟨0, h0⟩
      rw [this]
      exact ((τ₁ ^ m) ⟨0, h0⟩).2
    · intro hx
      rcases hτ₁ ⟨x, hx⟩ with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [hpow m ⟨0, h0⟩, hm]
  have hlower : (S.card - 1).factorial * goodComp.card ≤ goodS.card := by
    rw [← hFC, ← hG2, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn combine ?_ (fun a _ b _ h => hcombine_inj h)
    intro ⟨τ₁, τ₂⟩ hp
    rw [Finset.mem_coe] at hp ⊢
    simp only [Finset.mem_product] at hp
    simp only [goodS, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hcombine_orbit (τ₁, τ₂) hp.1, ?_⟩
    rcases (Finset.mem_filter.mp hp.2).2 with ⟨A, hAcard, hAimg⟩
    refine ⟨A.image Subtype.val, by rw [Finset.card_image_of_injective _ Subtype.val_injective, hAcard], ?_⟩
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
      have ha' : τ₂ a ∈ A := by rw [← hAimg]; exact Finset.mem_image_of_mem τ₂ ha
      refine ⟨τ₂ a, ha', ?_⟩
      simp [combine, eSum, Finset.mem_compl.mp a.2]
    · rintro ⟨a, ha, rfl⟩
      have hpre : a ∈ A.image τ₂ := by rw [hAimg]; exact ha
      rcases Finset.mem_image.mp hpre with ⟨b, hb, rfl⟩
      refine ⟨b.1, ⟨b, hb, rfl⟩, ?_⟩
      simp [combine, eSum, Finset.mem_compl.mp b.2]
  have hupper : goodS.card ≤ (S.card - 1).factorial * goodComp.card +
      if S.card ≤ k then (S.card - 1).factorial * Sᶜ.card.factorial else 0 := by
    let target := FC ×ˢ (if S.card ≤ k then (Finset.univ : Finset (Equiv.Perm (Sᶜ : Finset (Fin (n + 1))))) else G2)
    have hcard_target : target.card ≤ (S.card - 1).factorial * goodComp.card +
        if S.card ≤ k then (S.card - 1).factorial * Sᶜ.card.factorial else 0 := by
      simp only [target, Finset.card_product, hFC]
      split_ifs with hle
      · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_coe]; omega
      · rw [hG2]; omega
    refine le_trans ?_ hcard_target
    let split : Equiv.Perm (Fin (n + 1)) →
        Equiv.Perm S × Equiv.Perm (Sᶜ : Finset (Fin (n + 1))) := fun σ =>
      if h : (Finset.univ.filter (fun x => σ.SameCycle 0 x)) = S then
        (Equiv.Perm.subtypePerm σ (fun x => by
           have hmem : ∀ y, y ∈ S ↔ σ.SameCycle 0 y := fun y => by rw [← h]; simp
           rw [hmem, hmem]; exact ⟨fun hc => hc.trans (Equiv.Perm.SameCycle.rfl.apply_left),
             fun hc => hc.trans (Equiv.Perm.SameCycle.rfl.apply_right)⟩),
         Equiv.Perm.subtypePerm σ (fun x => by
           have hmem : ∀ y, y ∈ Sᶜ ↔ ¬ σ.SameCycle 0 y := fun y => by
             rw [Finset.mem_compl, ← h]; simp
           rw [hmem, hmem]; exact not_congr ⟨fun hc => hc.trans (Equiv.Perm.SameCycle.rfl.apply_left),
             fun hc => hc.trans (Equiv.Perm.SameCycle.rfl.apply_right)⟩))
      else (1, 1)
    have hsplit_inv : ∀ σ ∈ goodS, combine (split σ) = σ := by
      intro σ hσ
      have horb : Finset.univ.filter (fun x => σ.SameCycle 0 x) = S :=
        (Finset.mem_filter.mp hσ).2.1
      ext x
      by_cases hx : x ∈ S
      · simp [combine, split, horb, eSum, hx]
      · simp [combine, split, horb, eSum, hx]
    refine Finset.card_le_card_of_injOn split ?_ (fun σ₁ h₁ σ₂ h₂ heq => by
      rw [← hsplit_inv σ₁ h₁, ← hsplit_inv σ₂ h₂, heq])
    intro σ hσ
    rw [Finset.mem_coe] at hσ ⊢
    rcases (Finset.mem_filter.mp hσ).2 with ⟨horb, A, hAcard, hAimg⟩
    simp only [target, Finset.mem_product]
    have h1 : (split σ).1 ∈ FC := by
      simp only [FC, Finset.mem_filter, Finset.mem_univ, true_and]
      intro ⟨x, hx⟩
      have hsc : σ.SameCycle 0 x := by
        have : x ∈ Finset.univ.filter (fun y => σ.SameCycle 0 y) := by rw [horb]; exact hx
        exact (Finset.mem_filter.mp this).2
      rcases hsc with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      apply Subtype.ext
      have hpow : ∀ t : ℤ, (((split σ).1 ^ t) ⟨0, h0⟩ : S).1 = (σ ^ t) 0 := by
        intro t
        have hstep : ∀ (a : S), ((split σ).1 a).1 = σ a.1 := fun a => by
          simp [split, horb]
        have hinv : ∀ (a : S), (((split σ).1)⁻¹ a).1 = σ⁻¹ a.1 := fun a => by
          have := hstep ((split σ).1⁻¹ a)
          simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
          exact (Equiv.Perm.eq_inv_iff_eq.mpr this.symm)
        induction t using Int.induction_on with
        | zero => rfl
        | succ k ih =>
          rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply,
            hstep, ih, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        | pred k ih =>
          rw [show (-k : ℤ) - 1 = (-1 : ℤ) + (-k : ℤ) by ring, zpow_add, zpow_neg_one,
            Equiv.Perm.mul_apply, hinv, ih, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      rw [hpow m, hm]
    refine ⟨h1, ?_⟩
    split_ifs with hle
    · exact Finset.mem_univ _
    · have hinvA : ∀ t : ℤ, ∀ a ∈ A, (σ ^ t) a ∈ A := by
        intro t
        induction t using Int.induction_on with
        | zero => intro a ha; exact ha
        | succ k ih =>
          intro a ha
          rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply,
            ← hAimg]
          exact Finset.mem_image_of_mem ⇑σ (ih a ha)
        | pred k ih =>
          intro a ha
          rw [show (-k : ℤ) - 1 = (-1 : ℤ) + (-k : ℤ) by ring, zpow_add, zpow_neg_one,
            Equiv.Perm.mul_apply]
          have hpre : (σ ^ (-k : ℤ)) a ∈ A.image ⇑σ := by rw [hAimg]; exact ih a ha
          rcases Finset.mem_image.mp hpre with ⟨b, hb, hσb⟩
          have : σ⁻¹ ((σ ^ (-k : ℤ)) a) = b := by rw [← hσb]; simp
          rw [this]; exact hb
      have h0notA : (0 : Fin (n + 1)) ∉ A := by
        intro h0A
        have hSsubA : S ⊆ A := by
          intro x hx
          have hsc : σ.SameCycle 0 x := by
            have : x ∈ Finset.univ.filter (fun y => σ.SameCycle 0 y) := by rw [horb]; exact hx
            exact (Finset.mem_filter.mp this).2
          rcases hsc with ⟨m, rfl⟩
          exact hinvA m 0 h0A
        have := Finset.card_le_card hSsubA
        omega
      have hdisjSA : ∀ a ∈ A, a ∉ S := by
        intro a haA haS
        have hsc : σ.SameCycle 0 a := by
          have : a ∈ Finset.univ.filter (fun y => σ.SameCycle 0 y) := by rw [horb]; exact haS
          exact (Finset.mem_filter.mp this).2
        rcases hsc.symm with ⟨m, hm⟩
        exact h0notA (hm ▸ hinvA m a haA)
      simp only [G2, Finset.mem_filter, Finset.mem_univ, true_and]
      let A' : Finset (Sᶜ : Finset (Fin (n + 1))) :=
        A.attach.image (fun a => ⟨a.1, Finset.mem_compl.mpr (hdisjSA a.1 a.2)⟩)
      refine ⟨A', ?_, ?_⟩
      · dsimp only [A']
        have hinj : Function.Injective (fun a : {x // x ∈ A} =>
            (⟨a.1, Finset.mem_compl.mpr (hdisjSA a.1 a.2)⟩ : (Sᶜ : Finset (Fin (n + 1))))) :=
          fun a b h => Subtype.ext (congrArg (Subtype.val (p := fun x => x ∈ Sᶜ)) h)
        rw [Finset.card_image_of_injective A.attach hinj, Finset.card_attach, hAcard]
      · ext ⟨x, hx⟩
        simp only [A', Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨y, ⟨⟨a, haA⟩, rfl⟩, hxy⟩
          have hσa : σ a = x := by
            have := congrArg Subtype.val hxy
            simpa [split, horb] using this
          refine ⟨⟨x, ?_⟩, rfl⟩
          rw [← hσa, ← hAimg]
          exact Finset.mem_image_of_mem ⇑σ haA
        · rintro ⟨⟨a, haA⟩, hax⟩
          have hax' : a = x := congrArg Subtype.val hax
          subst hax'
          have hpre : a ∈ A.image ⇑σ := by rw [hAimg]; exact haA
          rcases Finset.mem_image.mp hpre with ⟨b, hbA, rfl⟩
          refine ⟨⟨b, Finset.mem_compl.mpr (hdisjSA b hbA)⟩, ⟨⟨b, hbA⟩, rfl⟩, ?_⟩
          apply Subtype.ext
          simp [split, horb]
  exact ⟨hlower, hupper⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/arxiv-2604.28116.R1.lean#L493-L648 (via LTS Wiki)
private lemma prob_recurrence (n k : ℕ) :
    (∑ j ∈ Finset.range (n + 1), OMA.S_arxiv_2604_28116.fixedSetProbability j k) ≤
      (n + 1 : ℝ) * OMA.S_arxiv_2604_28116.fixedSetProbability (n + 1) k ∧
    (n + 1 : ℝ) * OMA.S_arxiv_2604_28116.fixedSetProbability (n + 1) k ≤
      (∑ j ∈ Finset.range (n + 1), OMA.S_arxiv_2604_28116.fixedSetProbability j k) + (k : ℝ) := by
  let good : ℕ → ℕ := fun m =>
    ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun (σ : Equiv.Perm (Fin m)) =>
      ∃ A : Finset (Fin m), A.card = k ∧ A.image ⇑σ = A)).card
  have hprob : ∀ m : ℕ,
      OMA.S_arxiv_2604_28116.fixedSetProbability m k = (good m : ℝ) / (m.factorial : ℝ) :=
    fun m => fixedSetProbability_eq m k
  let orbSet : Finset (Finset (Fin (n + 1))) := Finset.univ.filter (fun S => (0 : Fin (n + 1)) ∈ S)
  have hpart : good (n + 1) = ∑ S ∈ orbSet,
      ((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter (fun (σ : Equiv.Perm (Fin (n + 1))) =>
        (Finset.univ.filter (fun x => σ.SameCycle 0 x)) = S ∧
        ∃ A : Finset (Fin (n + 1)), A.card = k ∧ A.image ⇑σ = A)).card := by
    have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
        (fun (σ : Equiv.Perm (Fin (n + 1))) =>
          ∃ A : Finset (Fin (n + 1)), A.card = k ∧ A.image ⇑σ = A),
        (Finset.univ.filter (fun x => σ.SameCycle 0 x)) ∈ orbSet := by
      intro σ _
      simp [orbSet, Equiv.Perm.SameCycle.rfl]
    dsimp only [good]
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    congr 1; funext S; congr 1; ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hlow_sum : ∑ S ∈ orbSet, (S.card - 1).factorial * good Sᶜ.card ≤ good (n + 1) := by
    rw [hpart]
    refine Finset.sum_le_sum (fun S hS => ?_)
    exact (fiber_bounds S (Finset.mem_filter.mp hS).2).1
  have hhigh_sum : good (n + 1) ≤
      (∑ S ∈ orbSet, (S.card - 1).factorial * good Sᶜ.card) +
      (∑ S ∈ orbSet, if S.card ≤ k then (S.card - 1).factorial * Sᶜ.card.factorial else 0) := by
    rw [hpart, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun S hS => ?_)
    exact (fiber_bounds S (Finset.mem_filter.mp hS).2).2
  have hgroup : ∀ f : ℕ → ℕ,
      ∑ S ∈ orbSet, f S.card =
        ∑ l ∈ Finset.Icc 1 (n + 1), n.choose (l - 1) * f l := by
    intro f
    have hmaps : ∀ S ∈ orbSet, S.card ∈ Finset.Icc 1 (n + 1) := by
      intro S hS
      have h0S : (0 : Fin (n + 1)) ∈ S := (Finset.mem_filter.mp hS).2
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
      have hle : S.card ≤ n + 1 := by
        simpa using Finset.card_le_univ S
      simp only [Finset.mem_Icc]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2]),
      Finset.sum_const, smul_eq_mul]
    congr 1
    have hcard_l : (orbSet.filter (fun S => S.card = l)).card =
        ((Finset.univ.erase (0 : Fin (n + 1))).powersetCard (l - 1)).card := by
      refine Finset.card_bij (fun S _ => S.erase 0) ?_ ?_ ?_
      · intro S hS
        have h0S : (0 : Fin (n + 1)) ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
        have hScard : S.card = l := (Finset.mem_filter.mp hS).2
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩,
          by rw [Finset.card_erase_of_mem h0S, hScard]⟩
      · intro S₁ h₁ S₂ h₂ heq
        have h01 : (0 : Fin (n + 1)) ∈ S₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
        have h02 : (0 : Fin (n + 1)) ∈ S₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
        rw [← Finset.insert_erase h01, ← Finset.insert_erase h02, heq]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have h0notT : (0 : Fin (n + 1)) ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        refine ⟨insert 0 T, ?_, Finset.erase_insert h0notT⟩
        simp only [Finset.mem_filter, orbSet, Finset.mem_univ, true_and, Finset.mem_insert_self,
          Finset.card_insert_of_notMem h0notT, hT.2]
        simp only [Finset.mem_Icc] at hl
        omega
    rw [hcard_l, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    simp
  have hcompl_card : ∀ S : Finset (Fin (n + 1)), Sᶜ.card = n + 1 - S.card := by
    intro S
    rw [Finset.card_compl, Fintype.card_fin]
  have hsum1 : ((∑ S ∈ orbSet, (S.card - 1).factorial * good Sᶜ.card : ℕ) : ℝ) / (n.factorial : ℝ) =
      ∑ j ∈ Finset.range (n + 1), OMA.S_arxiv_2604_28116.fixedSetProbability j k := by
    have hrew : ∑ S ∈ orbSet, (S.card - 1).factorial * good Sᶜ.card =
        ∑ S ∈ orbSet, (S.card - 1).factorial * good (n + 1 - S.card) := by
      congr 1; funext S; rw [hcompl_card S]
    rw [hrew, hgroup (fun l => (l - 1).factorial * good (n + 1 - l))]
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_bij (fun l _ => n + 1 - l) ?_ ?_ ?_ ?_
    · intro l hl; simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨n + 1 - j, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro l hl
      simp only [Finset.mem_Icc] at hl
      rw [hprob]
      have hch := Nat.choose_mul_factorial_mul_factorial (by omega : l - 1 ≤ n)
      have hsub : n - (l - 1) = n + 1 - l := by omega
      rw [hsub] at hch
      have hchR : (n.choose (l - 1) : ℝ) * ((l - 1).factorial : ℝ) * ((n + 1 - l).factorial : ℝ) =
          (n.factorial : ℝ) := by exact_mod_cast hch
      have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
      have hjf : ((n + 1 - l).factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hnf, hjf]
      linear_combination (good (n + 1 - l) : ℝ) * hchR
  have hsum2 : (∑ S ∈ orbSet, if S.card ≤ k then (S.card - 1).factorial * Sᶜ.card.factorial else 0) ≤
      k * n.factorial := by
    have hrew : (∑ S ∈ orbSet, if S.card ≤ k then (S.card - 1).factorial * Sᶜ.card.factorial else 0) =
        ∑ S ∈ orbSet, if S.card ≤ k then (S.card - 1).factorial * (n + 1 - S.card).factorial else 0 := by
      congr 1; funext S; rw [hcompl_card S]
    rw [hrew, hgroup (fun l => if l ≤ k then (l - 1).factorial * (n + 1 - l).factorial else 0)]
    have hle : ∑ l ∈ Finset.Icc 1 (n + 1),
        n.choose (l - 1) * (if l ≤ k then (l - 1).factorial * (n + 1 - l).factorial else 0) ≤
        ∑ l ∈ Finset.Icc 1 k, n.factorial := by
      have hterm : ∀ l ∈ Finset.Icc 1 (n + 1),
          n.choose (l - 1) * (if l ≤ k then (l - 1).factorial * (n + 1 - l).factorial else 0) =
          if l ≤ k then n.factorial else 0 := by
        intro l hl
        simp only [Finset.mem_Icc] at hl
        split_ifs with hlk
        · have hch := Nat.choose_mul_factorial_mul_factorial (by omega : l - 1 ≤ n)
          have hsub : n - (l - 1) = n + 1 - l := by omega
          rw [hsub] at hch
          linarith
        · simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset (fun l hl => ?_)
      simp only [Finset.mem_filter, Finset.mem_Icc] at hl ⊢
      omega
    have hcard_k : (Finset.Icc 1 k).card = k := by simp
    rw [Finset.sum_const, hcard_k, smul_eq_mul] at hle
    exact hle
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hfac_succ : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hlhs : (n + 1 : ℝ) * OMA.S_arxiv_2604_28116.fixedSetProbability (n + 1) k =
      (good (n + 1) : ℝ) / (n.factorial : ℝ) := by
    rw [hprob, hfac_succ]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hn1]
  rw [hlhs, ← hsum1]
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hlow_sum) (le_of_lt hnf_pos)
  · have hhighR : (good (n + 1) : ℝ) ≤
        ((∑ S ∈ orbSet, (S.card - 1).factorial * good Sᶜ.card : ℕ) : ℝ) +
        (k : ℝ) * (n.factorial : ℝ) := by
      have h1 : (good (n + 1) : ℝ) ≤
          ((∑ S ∈ orbSet, (S.card - 1).factorial * good Sᶜ.card : ℕ) : ℝ) +
          ((∑ S ∈ orbSet, if S.card ≤ k then (S.card - 1).factorial * Sᶜ.card.factorial else 0 : ℕ) : ℝ) := by
        exact_mod_cast hhigh_sum
      have h2 : ((∑ S ∈ orbSet, if S.card ≤ k then (S.card - 1).factorial * Sᶜ.card.factorial else 0 : ℕ) : ℝ) ≤
          (k : ℝ) * (n.factorial : ℝ) := by exact_mod_cast hsum2
      linarith
    have hdiv := div_le_div_of_nonneg_right hhighR (le_of_lt hnf_pos)
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hnf_pos)] at hdiv
    exact hdiv

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/arxiv-2604.28116.R1.lean#L650-L709 (via LTS Wiki)
lemma fixed_bracket (k : ℕ) :
    ∃ p : ℝ, Tendsto (fun n => OMA.S_arxiv_2604_28116.fixedSetProbability n k) atTop (𝓝 p) ∧
      ∀ n : ℕ, 0 < n → |OMA.S_arxiv_2604_28116.fixedSetProbability n k - p| ≤ (k : ℝ) / n := by
  let a : ℕ → ℝ := fun n => OMA.S_arxiv_2604_28116.fixedSetProbability n k
  let m : ℕ → ℝ := fun n => (∑ j ∈ Finset.range (n + 1), a j) / (n + 1 : ℝ)
  have ha_le_one : ∀ n, a n ≤ 1 := by
    intro n
    dsimp only [a]
    rw [fixedSetProbability_eq]
    have hle : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun (σ : Equiv.Perm (Fin n)) =>
        ∃ A : Finset (Fin n), A.card = k ∧ A.image ⇑σ = A)).card ≤ n.factorial := by
      have := Finset.card_filter_le (Finset.univ : Finset (Equiv.Perm (Fin n)))
        (fun (σ : Equiv.Perm (Fin n)) => ∃ A : Finset (Fin n), A.card = k ∧ A.image ⇑σ = A)
      simpa [Fintype.card_perm] using this
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hle)
  have hm_le_one : ∀ n, m n ≤ 1 := by
    intro n
    unfold m
    have hsum : ∑ j ∈ Finset.range (n + 1), a j ≤ ∑ _j ∈ Finset.range (n + 1), (1 : ℝ) :=
      Finset.sum_le_sum (fun j _ => ha_le_one j)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hsum)
  have hrec : ∀ n, m n ≤ a (n + 1) ∧ a (n + 1) ≤ m n + (k : ℝ) / (n + 1 : ℝ) := by
    intro n
    have ⟨hlo, hhi⟩ := prob_recurrence n k
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    constructor
    · unfold m
      rw [div_le_iff₀ hn1, mul_comm]
      exact hlo
    · unfold m
      rw [← add_div, le_div_iff₀ hn1, mul_comm]
      exact hhi
  have step (n : ℕ) :
      m (n+1) = ((n+1 : ℝ) * m n + a (n+1)) / (n+2 : ℝ) := by
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hsum : (∑ j ∈ Finset.range (n + 2), a j) =
        (n + 1 : ℝ) * m n + a (n + 1) := by
      rw [Finset.sum_range_succ]
      unfold m
      rw [mul_div_cancel₀ _ (ne_of_gt hn1)]
    unfold m
    rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n + 2 : ℝ) by push_cast; ring, hsum]
  let M := fun n : ℕ => m n + (k : ℝ) / (n+1 : ℝ)
  have hlo : Monotone m := by
    refine monotone_nat_of_le_succ (fun n => ?_)
    rw [step n, le_div_iff₀ (by positivity)]
    nlinarith [(hrec n).1]
  have hhi : Antitone M := by
    refine antitone_nat_of_succ_le (fun n => ?_)
    unfold M
    rw [step n, show ((n+1 : ℕ) : ℝ)+1 = (n+2 : ℝ) by push_cast; ring,
      ← add_div, div_le_iff₀ (by positivity)]
    have hk : (k : ℝ) / (n+1 : ℝ) * (n+1 : ℝ) = k := div_mul_cancel₀ _ (by positivity)
    linarith [(hrec n).2]
  have hb : BddAbove (Set.range m) := ⟨1, by rintro _ ⟨n, rfl⟩; exact hm_le_one n⟩
  let p := ⨆ n, m n
  have ht : Tendsto m atTop (𝓝 p) := tendsto_atTop_ciSup hlo hb
  have ht' : Tendsto M atTop (𝓝 p) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [M, div_eq_mul_inv] using ht.add (hinv.const_mul (k : ℝ))
  refine ⟨p, ?_, ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht ht' (fun n => (hrec n).1)
      (fun n => (hrec n).2)
  · rintro (_|n) hn
    · omega
    have hm : m n ≤ p := le_ciSup hb n
    have hM : p ≤ M n := le_of_tendsto ht' ((eventually_ge_atTop n).mono fun _ h => hhi h)
    change |a (n+1) - p| ≤ _
    rw [Nat.cast_add, Nat.cast_one, abs_le]
    unfold M at hM
    constructor <;> linarith [(hrec n).1, (hrec n).2]

open MeasureTheory Set Asymptotics
open scoped Real FourierTransform

/-- Sharp at the two ends of the positive half line. -/
lemma kernel_le {x : ℝ} (hx : 0 < x) :
    ‖(1 : ℂ) - Real.exp (-x)‖ ≤ 1 ∧ ‖(1 : ℂ) - Real.exp (-x)‖ ≤ x := by
  have he : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg (by linarith)]
  constructor
  · linarith [Real.exp_pos (-x)]
  · linarith [Real.add_one_le_exp (-x)]

/-- Mellin transform of the single-scale occupancy probability.  We work in the
whole open strip.  In particular the complex power at the lower endpoint
cannot be treated as a continuous function by itself. -/
lemma occupancy_mellin {s : ℂ} (hl : -1 < s.re) (hr : s.re < 0) :
    mellin (fun x : ℝ => (1 : ℂ) - Real.exp (-x)) s = -Complex.Gamma s ∧
    Complex.Gamma s ≠ 0 := by
  have hs : s ≠ 0 := by rintro rfl; simp at hr
  have hp : 0 < (s+1).re := by simp; linarith
  have hg := Complex.Gamma_ne_zero_of_re_pos hp
  rw [Complex.Gamma_add_one s hs] at hg
  refine ⟨?_, (mul_ne_zero_iff.mp hg).2⟩
  let v : ℝ → ℂ := fun x => 1 - Real.exp (-x)
  let u : ℝ → ℂ := fun x => (x : ℂ) ^ s
  let du : ℝ → ℂ := fun x => s * (x : ℂ) ^ (s-1)
  let dv : ℝ → ℂ := fun x => Real.exp (-x)
  have hc : Continuous v := by unfold v; fun_prop
  have hcvg : MellinConvergent v s := by
    refine mellinConvergent_of_isBigO_rpow
      (hc.locallyIntegrable.locallyIntegrableOn _) ?_ hr ?_ hl
    · refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simpa [v] using (kernel_le hx).1
    · refine IsBigO.of_bound 1 ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : 0 < x := hx
      simpa [v, Real.norm_of_nonneg hx'.le] using (kernel_le hx').2
  have hdu (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : HasDerivAt u (du x) x :=
    hasDerivAt_ofReal_cpow_const (ne_of_gt hx) hs
  have hdv (x : ℝ) (_ : x ∈ Ioi (0 : ℝ)) : HasDerivAt v (dv x) x := by
    simpa [dv, v] using (((hasDerivAt_id' x).neg.exp).ofReal_comp.const_sub (1 : ℂ))
  have hgamma : u * dv = (fun x : ℝ => (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s + 1 - 1)) := by
    ext1 x
    simp [u, dv, mul_comm]
  have hi : IntegrableOn (u * dv) (Ioi 0) := by
    rw [hgamma]
    exact Complex.GammaIntegral_convergent hp
  have hduv : du * v = (fun x : ℝ => s * ((x : ℂ) ^ (s - 1) • v x)) := by
    ext1 x
    simp [du, mul_assoc]
  have hj : IntegrableOn (du * v) (Ioi 0) := by
    rw [hduv]
    exact Integrable.const_mul hcvg s
  have h0 : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have hc' : 0 < s.re+1 := by linarith
    have hlim : Tendsto (fun x : ℝ => x ^ (s.re + 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hc'.ne'] using
        (Real.continuousAt_rpow_const 0 (s.re + 1) (.inr hc'.le)).continuousWithinAt
          (s := Ioi 0) |>.tendsto
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    rw [Pi.mul_apply, norm_mul, Real.rpow_add_one hx'.ne']
    change ‖(x : ℂ) ^ s‖ * ‖v x‖ ≤ _
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx']
    exact mul_le_mul_of_nonneg_left (kernel_le hx').2 (by positivity)
  have htop : Tendsto (u * v) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => x ^ s.re) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (neg_pos.mpr hr)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Pi.mul_apply, norm_mul]
    change ‖(x : ℂ) ^ s‖ * ‖v x‖ ≤ _
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    exact mul_le_of_le_one_right (by positivity) (kernel_le hx).1
  have hparts := integral_Ioi_mul_deriv_eq_deriv_mul hdu hdv hi hj h0 htop
  change (∫ x in Ioi 0, (u * dv) x) = 0 - 0 - ∫ x in Ioi 0, (du * v) x at hparts
  rw [hgamma, hduv, integral_const_mul, sub_zero, zero_sub] at hparts
  change Complex.GammaIntegral (s+1) = -(s * mellin v s) at hparts
  rw [← Complex.Gamma_eq_integral hp, Complex.Gamma_add_one s hs] at hparts
  apply mul_left_cancel₀ hs
  change s * mellin v s = _
  rw [mul_neg, hparts, neg_neg]

/-- An arbitrary positive logarithmic period is allowed. -/
lemma scale_fourier (F : ℝ → ℂ) {L : ℝ} (hL : 0 < L) (w : ℝ) :
    𝓕 (fun t => F (L * t)) w = (L : ℂ)⁻¹ * 𝓕 F (w / L) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← Complex.ofReal_inv, ← Complex.real_smul, ← abs_of_pos (inv_pos.mpr hL),
    ← Measure.integral_comp_mul_left]
  congr 1 with t
  rw [show -2 * π * (L * t) * (w / L) = -2 * π * t * w by field_simp]

/-- Every real frequency survives the single-scale kernel, with the exact multiplier. -/
lemma occupancy_fourier {a L : ℝ} (ha : 0 < a) (ha' : a < 1) (hL : 0 < L) (w : ℝ) :
    let F : ℝ → ℂ := fun t => Real.exp (a * (L * t)) *
      ((1 : ℂ) - Real.exp (-Real.exp (-(L * t))))
    let s : ℂ := -(a : ℂ) + ↑(2 * π * (w / L)) * Complex.I
    𝓕 F w = (L : ℂ)⁻¹ * -Complex.Gamma s ∧ 𝓕 F w ≠ 0 := by
  intro F s
  have hs : s.re = -a := by simp [s]
  have hi : s.im / (2 * π) = w / L := by simp [s]
  have H := occupancy_mellin (s := s) (by linarith) (by linarith)
  rw [mellin_eq_fourier, hs, neg_neg, hi] at H
  have HE : 𝓕 F w = (L : ℂ)⁻¹ * -Complex.Gamma s := by
    rw [← H.1, ← scale_fourier _ hL]
    simp [F, Complex.real_smul]
  exact ⟨HE, HE ▸ mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hL.ne'))
    (neg_ne_zero.mpr H.2)⟩

/-- Exponential decay in a complex strip, uniform all the way to its edges. -/
lemma strip_decay {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {z : ℂ} (hz : |z.im| ≤ π / 2) :
    ‖Complex.exp (↑a * z) * (1 - Complex.exp (-Complex.exp (-z)))‖ ≤
      2 * Real.exp (-(min a (1-a)) * |z.re|) := by
  rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
  rcases le_total 0 z.re with h | h
  · have hsmall : ‖-Complex.exp (-z)‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
      exact neg_nonpos.mpr h
    rw [norm_sub_rev]
    refine le_trans (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hsmall)
      (Real.exp_pos _).le) ?_
    rw [norm_neg, Complex.norm_exp, Complex.neg_re, mul_left_comm, ← Real.exp_add, abs_of_nonneg h]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    nlinarith [min_le_right a (1-a)]
  · have c : 0 ≤ Real.cos (-z).im := by
      apply Real.cos_nonneg_of_mem_Icc
      rw [Complex.neg_im]
      obtain ⟨hl, hh⟩ := abs_le.mp hz
      exact ⟨by linarith, by linarith⟩
    have hexp : ‖Complex.exp (-Complex.exp (-z))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, Complex.exp_re]
      exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le c)
    have hdiff : ‖1 - Complex.exp (-Complex.exp (-z))‖ ≤ 2 := by
      have hh := norm_sub_le (1 : ℂ) (Complex.exp (-Complex.exp (-z)))
      rw [norm_one] at hh
      linarith
    rw [mul_comm, abs_of_nonpos h, neg_mul_neg]
    apply mul_le_mul hdiff _ (Real.exp_pos _).le (by norm_num)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (min_le_left _ _) h)

lemma strip_majorant {a L : ℝ} (ha : 0 < a) (ha' : a < 1) (hL : 0 < L)
    (R : ℝ) :
    ∃ B : ℤ → ℝ, Summable B ∧ ∀ n : ℤ, 0 ≤ B n ∧
      ∀ z : ℂ, |L * z.im| < π / 2 → |z.re| ≤ R →
        let u := (L : ℂ) * (z + n)
        ‖Complex.exp (↑a * u) * (1 - Complex.exp (-Complex.exp (-u)))‖ ≤ B n := by
  let b := min a (1-a)
  have hb : 0 < b := lt_min ha (by linarith)
  refine ⟨fun n => (2 * Real.exp (b * L * R)) * Real.exp (|(n : ℝ)| * (-(b*L))), ?_, ?_⟩
  · apply Summable.mul_left
    have hs := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr (mul_pos hb hL))
    rw [summable_int_iff_summable_nat_and_neg]
    push_cast
    simpa [abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (_ : ℝ))] using And.intro hs hs
  · intro n
    refine ⟨by positivity, ?_⟩
    intro z hz hR u
    have hi : |u.im| ≤ π / 2 := by simpa [u] using hz.le
    refine (strip_decay ha ha' hi).trans ?_
    dsimp only
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hzn : |(n : ℝ)| ≤ |z.re + n| + R := by
      have hd := abs_sub (z.re + n) z.re
      rw [add_sub_cancel_left] at hd
      linarith
    have hre : |u.re| = L * |z.re + n| := by
      simp [u, abs_mul, abs_of_pos hL]
    rw [hre]
    change -b * (L * |z.re + n|) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hzn (mul_pos hb hL).le]

open TopologicalSpace

/-- All the translates converge normally on compacta, including in an open
complex strip around the real axis. -/
lemma sum_translates {a L : ℝ} (ha : 0 < a) (ha' : a < 1) (hL : 0 < L)
    (F : ℝ → ℝ)
    (hF : ∀ t, F t = Real.exp (a * (L * t)) * (1 - Real.exp (-Real.exp (-(L * t))))) :
    (∀ x : ℝ, Summable (fun n : ℤ => F (x+n))) ∧
    (∀ x, AnalyticAt ℝ (fun x : ℝ => ∑' n : ℤ, F (x+n)) x) ∧
    ∀ f : C(ℝ, ℂ), (∀ x, f x = (F x : ℂ)) →
      ∀ K : Compacts ℝ, Summable (fun n : ℤ => ‖(f.comp (ContinuousMap.addRight n)).restrict K‖) := by
  let G : ℤ → ℂ → ℂ := fun n z =>
    let u := (L : ℂ) * (z + n)
    Complex.exp (↑a * u) * (1 - Complex.exp (-Complex.exp (-u)))
  have hGr (n : ℤ) (x : ℝ) : G n x = (F (x+n) : ℂ) := by
    simp [G, hF]
  have hsum (x : ℝ) : Summable (fun n : ℤ => F (x+n)) := by
    obtain ⟨B,hB,h⟩ := strip_majorant ha ha' hL |x|
    refine .of_norm_bounded hB (fun n => ?_)
    rw [← Complex.norm_real, ← hGr]
    exact (h n).2 x (by simp; positivity) (by simp)
  refine ⟨hsum, ?_, ?_⟩
  · intro x
    let R := |x|+1
    let U : Set ℂ := {z | |L * z.im| < π / 2} ∩ {z | |z.re| < R}
    have hU : IsOpen U := (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)
    have hx : (x : ℂ) ∈ U := by
      exact ⟨by simp; positivity, by simp [R]⟩
    obtain ⟨B, hB, h⟩ := strip_majorant ha ha' hL R
    have han : AnalyticAt ℂ (fun z => ∑' n : ℤ, G n z) (x : ℂ) := by
      apply DifferentiableOn.analyticAt _ (hU.mem_nhds hx)
      refine Complex.differentiableOn_tsum_of_summable_norm hB ?_ hU
        (fun n z hz => (h n).2 z hz.1 (le_of_lt hz.2))
      intro n
      unfold G
      fun_prop
    have hr : (fun x : ℝ => (∑' n : ℤ, G n x).re) =
        (fun x : ℝ => ∑' n : ℤ, F (x+n)) := by
      ext1 t
      simp_rw [hGr, ← Complex.ofReal_tsum, Complex.ofReal_re]
    rw [← hr]
    exact han.re_ofReal
  · intro f hf K
    obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨B, hB, h⟩ := strip_majorant ha ha' hL R
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hB
    intro n
    apply (ContinuousMap.norm_le _ (h n).1).mpr
    intro x
    change ‖f ((x : ℝ) + n)‖ ≤ _
    rw [hf, ← hGr]
    apply (h n).2 _ (by simp; positivity)
    simpa [Metric.mem_closedBall, Real.dist_eq] using hR x.2

/-- The nonzero multiplier formula for the periodized occupancy kernel. -/
lemma periodized_kernel {a L : ℝ} (ha : 0 < a) (ha' : a < 1) (hL : 0 < L)
    (g : ℝ → ℝ) (hg : ∀ x, g x = ∑' n : ℤ, Real.exp (a * (L * (x+n))) *
      (1 - Real.exp (-Real.exp (-(L * (x+n)))))) :
    ContDiff ℝ ∞ g ∧ Function.Periodic g 1 ∧ (∀ x, 0 < g x) ∧
      ∀ m : ℤ, (∫ x in (0 : ℝ)..1, fourier (-m) (x : UnitAddCircle) * (g x : ℂ)) ≠ 0 := by
  let F : ℝ → ℝ := fun x => Real.exp (a * (L * x)) *
    (1 - Real.exp (-Real.exp (-(L * x))))
  let f : C(ℝ,ℂ) := ⟨fun x => F x, by unfold F; fun_prop⟩
  obtain ⟨hsum,han,hnorm⟩ := sum_translates ha ha' hL F (fun _ => rfl)
  have he : g = fun x => ∑' n : ℤ, F (x+n) := funext hg
  have hc : ∀ x, f x = (F x : ℂ) := fun _ => rfl
  have hN := hnorm f hc
  have hl (x : ℝ) : (f.periodic_tsum_comp_add_zsmul 1).lift (x : UnitAddCircle) =
      (g x : ℂ) := by
    rw [Function.Periodic.lift_coe]
    simp only [zsmul_one, ← ContinuousMap.tsum_apply
      (ContinuousMap.summable_of_locally_summable_norm hN), ContinuousMap.comp_apply,
      ContinuousMap.coe_addRight, hc, he, Complex.ofReal_tsum]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he, contDiff_iff_contDiffAt]
    exact fun x => (han x).contDiffAt
  · intro x
    apply Complex.ofReal_injective
    rw [← hl, ← hl, AddCircle.coe_add_period]
  · intro x
    rw [he]
    have hpos (t : ℝ) : 0 < F t := by
      refine mul_pos (Real.exp_pos _) (sub_pos.mpr ?_)
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _))
    exact (hsum x).tsum_pos (fun _ => (hpos _).le) 0 (hpos _)
  · intro m
    have h := Real.fourierCoeff_tsum_comp_add hN m
    rw [fourierCoeff_eq_intervalIntegral _ m 0] at h
    simp only [div_one, one_smul, zero_add, hl, smul_eq_mul] at h
    rw [h]
    have hf : ⇑f = fun t => Real.exp (a * (L * t)) *
        ((1 : ℂ) - Real.exp (-Real.exp (-(L * t)))) := by
      ext1 t
      simp [hc, F]
    rw [hf]
    exact (occupancy_fourier ha ha' hL m).2

lemma per_bound {g : ℝ → ℝ} (hc : Continuous g) (hp : Function.Periodic g 1) :
    ∃ B, ∀ x, ‖g x‖ ≤ B := by
  obtain ⟨B,hB⟩ := (hp.compact_of_continuous one_ne_zero hc).exists_bound_of_continuousOn
    (continuousOn_id (s := range g))
  exact ⟨B, fun x => hB _ (mem_range_self x)⟩

lemma translate_integrable {g : ℝ → ℝ} (hc : Continuous g) (hp : Function.Periodic g 1)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (x : ℝ) :
    Integrable (fun y => g (x-y)) ν := by
  obtain ⟨B,hB⟩ := per_bound hc hp
  exact Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) B
    (.of_forall fun _ => hB _)

/-- The averaging measure can be singular. Differentiation always falls on the kernel. -/
lemma smooth_average {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hp : Function.Periodic g 1)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ContDiff ℝ ∞ (fun x => ∫ y, g (x-y) ∂ν) := by
  have Hder : ∀ f : ℝ → ℝ, Function.Periodic f 1 → Function.Periodic (deriv f) 1 := by
    intro f h x
    rw [← deriv_comp_add_const, show (fun t => f (t+1)) = f from funext h]
  have HD : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → Function.Periodic f 1 →
      ∀ t, HasDerivAt (fun x => ∫ y, f (x-y) ∂ν) (∫ y, deriv f (t-y) ∂ν) t := by
    intro f hf hpf t
    have hc := hf.continuous
    have hcd := hf.continuous_deriv (by simp)
    obtain ⟨B,hB⟩ := per_bound hcd (Hder f hpf)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x y => f (x-y)) (F' := fun x y => deriv f (x-y))
      (bound := fun _ => B) univ_mem ?_ (translate_integrable hc hpf ν t) ?_
      (.of_forall fun _ _ _ => hB _) (integrable_const B) ?_).2
    · exact .of_forall fun _ => Continuous.aestronglyMeasurable (by fun_prop)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · exact .of_forall fun y x _ =>
        HasDerivAt.comp_sub_const x y ((hf.differentiable (by simp) _).hasDerivAt)
  rw [contDiff_infty]
  intro n
  induction n generalizing g with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t => (HD g hg hp t).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (HD g hg hp t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun x => ∫ y, g (x-y) ∂ν) =
      fun x => ∫ y, deriv g (x-y) ∂ν from funext (fun t => (HD g hg hp t).deriv)]
    refine ih ?_ (Hder g hp)
    rw [contDiff_infty]
    intro m
    have hh := contDiff_infty.mp hg (m+1)
    rw [Nat.cast_succ, contDiff_succ_iff_deriv] at hh
    exact hh.2.2

lemma per_average {g : ℝ → ℝ} (hp : Function.Periodic g 1) (ν : Measure ℝ) :
    Function.Periodic (fun x => ∫ y, g (x-y) ∂ν) 1 := by
  intro x
  simp only [add_sub_right_comm x 1, hp _]

lemma pos_average {g : ℝ → ℝ} (hc : Continuous g) (hp : Function.Periodic g 1)
    (hpos : ∀ t, 0 < g t) (ν : Measure ℝ) [IsFiniteMeasure ν] (hm : 0 < ν univ)
    (x : ℝ) : 0 < ∫ y, g (x-y) ∂ν := by
  rw [integral_pos_iff_support_of_nonneg (fun _ => (hpos _).le) (translate_integrable hc hp ν x)]
  rwa [show Function.support (fun y => g (x-y)) = univ by ext; simp [(hpos _).ne']]

/-- No absolute continuity is required of the averaging measure. -/
lemma harmonic_average {g : ℝ → ℝ} (hc : Continuous g) (hp : Function.Periodic g 1)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (m : ℤ) :
    let χ : ℝ → ℂ := fun x => fourier (-m) (x : UnitAddCircle)
    (∫ x in (0 : ℝ)..1, χ x * ↑(∫ y, g (x-y) ∂ν)) =
      (∫ y, χ y ∂ν) * ∫ x in (0 : ℝ)..1, χ x * (g x : ℂ) := by
  intro χ
  have hcχ : Continuous χ := (fourier (-m)).continuous.comp (AddCircle.continuous_mk' 1)
  have heχ (x y : ℝ) : χ x = χ y * χ (x-y) := by
    unfold χ
    simp only [fourier_coe_apply, ← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  let G : ℝ → ℂ := fun x => χ x * (g x : ℂ)
  have hpG : Function.Periodic G 1 := by
    intro x
    simp only [G, χ, AddCircle.coe_add_period, hp x]
  have hi (y : ℝ) : (∫ x in (0 : ℝ)..1, χ x * (g (x-y) : ℂ)) =
      χ y * ∫ x in (0 : ℝ)..1, G x := by
    calc
      _ = ∫ x in (0 : ℝ)..1, χ y * G (x - y) := by
        congr 1 with x
        rw [heχ x y, mul_assoc]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right,
          show (1 : ℝ) - y = (0 - y) + 1 by ring, hpG.intervalIntegral_add_eq _ 0, zero_add]
  let F : ℝ → ℝ → ℂ := fun x y => χ x * (g (x-y) : ℂ)
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Ioc (0 : ℝ) 1)).prod ν) := by
    obtain ⟨B,hB⟩ := per_bound hc hp
    have hcF : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
    apply Integrable.of_bound hcF.aestronglyMeasurable B
    refine .of_forall fun p => ?_
    have hn : ‖χ p.1‖ = 1 := Circle.norm_coe _
    change ‖χ p.1 * (g (p.1-p.2) : ℂ)‖ ≤ _
    rw [norm_mul, hn, one_mul, Complex.norm_real]
    exact hB _
  calc
    _ = ∫ x in (0 : ℝ)..1, ∫ y, F x y ∂ν := by
      simp only [F, integral_const_mul, integral_complex_ofReal]
    _ = ∫ y, (∫ x in (0 : ℝ)..1, F x y) ∂ν := by
      simp only [intervalIntegral.integral_of_le zero_le_one]
      exact integral_integral_swap hint
    _ = _ := by
      simp only [F, hi, integral_mul_const, G]

lemma zero_mean {m : ℤ} (hm : m ≠ 0) :
    (∫ x in (0 : ℝ)..1, fourier (-m) (x : UnitAddCircle)) = 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) 0) m
  rw [fourierCoeff_eq_intervalIntegral _ m 0, Pi.single_eq_of_ne hm] at h
  simpa only [div_one, one_smul, zero_add, fourier_zero, smul_eq_mul, mul_one] using h

/-- A nonzero phase moment produces an actual oscillation. -/
lemma harmonic_witness {g : ℝ → ℝ} (hc : Continuous g) (hp : Function.Periodic g 1)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (m : ℤ) (hm : m ≠ 0)
    (hν : (∫ y, fourier (-m) (y : UnitAddCircle) ∂ν) ≠ 0)
    (hg : (∫ x in (0 : ℝ)..1, fourier (-m) (x : UnitAddCircle) * (g x : ℂ)) ≠ 0) :
    ∃ x z : ℝ, (∫ y, g (x-y) ∂ν) ≠ ∫ y, g (z-y) ∂ν := by
  by_contra! h
  have hn := mul_ne_zero hν hg
  rw [← harmonic_average hc hp ν m] at hn
  simp_rw [fun x => h x 0, intervalIntegral.integral_mul_const, zero_mean hm, zero_mul] at hn
  exact hn rfl

open OMA.S_arxiv_2604_28116

lemma parameter_bounds :
    let L := Real.log 2
    let a := -Real.log L / L
    0 < L ∧ 0 < a ∧ a < 1 ∧ δ < 1 := by
  intro L a
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hlo : (2 : ℝ)⁻¹ < L := by unfold L; linarith [Real.log_two_gt_d9]
  have hhi : L < 1 := by unfold L; linarith [Real.log_two_lt_d9]
  have hh : -L < Real.log L := by
    simpa [L, Real.log_inv] using Real.log_lt_log (by norm_num : (0 : ℝ) < 2⁻¹) hlo
  refine ⟨hL, div_pos (neg_pos.mpr (Real.log_neg hL hhi)) hL, ?_, ?_⟩
  · exact (div_lt_one hL).mpr (by linarith)
  · change 1 - (1 + Real.log L) / L < 1
    exact sub_lt_self _ (div_pos (by linarith) hL)

/-- On the square diagonal the error is bounded by
(log k)^(3/2) / k^(1-δ), with no asymptotic assumption on the probabilities. -/
lemma square_diagonal (p : ℕ → ℝ)
    (hp : ∀ k n : ℕ, 0 < n → |fixedSetProbability n k - p k| ≤ (k : ℝ) / n) :
    Tendsto (fun k : ℕ =>
      fixedSetProbability (k^2) k * (k : ℝ)^δ * Real.log (k : ℝ) ^ (3 / 2 : ℝ) -
        p k * (k : ℝ)^δ * Real.log (k : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
  have hd : 0 < 1-δ := sub_pos.mpr parameter_bounds.2.2.2
  have ht := (isLittleO_log_rpow_rpow_atTop (3/2 : ℝ) hd).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 1] with k hk
  have hx : (1 : ℝ) < k := by exact_mod_cast hk
  have hk' : (0 : ℝ) < k := lt_trans zero_lt_one hx
  have hlog := Real.log_pos hx
  dsimp only [Function.comp_apply]
  rw [← sub_mul, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hlog _), abs_of_pos (Real.rpow_pos_of_pos hk' _)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hp k (k^2) (by nlinarith)) (by positivity)) (by positivity)) ?_
  rw [Nat.cast_pow, Real.rpow_sub hk', Real.rpow_one]
  have hkδ := Real.rpow_pos_of_pos hk' δ
  exact le_of_eq (by field_simp)

/-- A positive continuous periodic denominator is uniformly separated from zero. -/
lemma relative_limit {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f 1)
    (hpos : ∀ x, 0 < f x) {u v : ℕ → ℝ}
    (h : Tendsto (fun n => u n - f (v n)) atTop (𝓝 0)) :
    Tendsto (fun n => u n / f (v n)) atTop (𝓝 1) := by
  obtain ⟨c, ⟨x, hx⟩, hmin⟩ := (hp.compact_of_continuous one_ne_zero hc).exists_isMinOn
    (range_nonempty f) (continuousOn_id (s := range f))
  have hc' : 0 < c := hx ▸ hpos x
  have hlim : Tendsto (fun n => ‖u n - f (v n)‖ / c) atTop (𝓝 0) := by
    simpa using h.norm.div_const c
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => norm_nonneg _) (fun n => ?_)
  rw [div_sub_one (hpos _).ne', norm_div, Real.norm_of_nonneg (hpos _).le]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hc' (hmin (mem_range_self _))

lemma shifted_binomial_weight {r : ℕ} (hr : 0 < r) (s : ℂ) (j : ℕ) :
    ((r-1+j).choose j : ℂ) * (∏ i ∈ Finset.range j, (1 - s / ((r : ℂ) + i))) =
      Ring.choose ((r : ℂ) - s + j - 1) j := by
  have prod (z : ℂ) : (j.factorial : ℂ) * Ring.choose (z + j - 1) j =
      ∏ i ∈ Finset.range j, (z + (i : ℂ)) := by
    rw [← Ring.multichoose_eq, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih, Finset.prod_range_succ]
      simp
  rw [← Ring.choose_natCast, Nat.cast_add, Nat.cast_sub hr, Nat.cast_one, sub_add_eq_add_sub]
  apply mul_left_cancel₀ (show (j.factorial : ℂ) ≠ 0 by exact_mod_cast j.factorial_ne_zero)
  rw [← mul_assoc, prod, prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : (r : ℂ) + i ≠ 0 := by exact_mod_cast (show r+i ≠ 0 by omega)
  field_simp
  ring

/-- A random mask represents its sum minimally with probability p equal to
the ratio of distinct sums to masks. If j failures precede the r-th success,
the product below is an unbiased estimator of p^s even for complex s.
This avoids taking a nonlinear power of a noisy empirical proportion. -/
lemma negative_binomial_moment {r : ℕ} (hr : 0 < r) (s : ℂ)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    HasSum (fun j : ℕ => ((r-1+j).choose j : ℂ) * (p : ℂ)^r * (1-(p : ℂ))^j *
      ∏ i ∈ Finset.range j, (1 - s / ((r : ℂ) + i))) ((p : ℂ)^s) := by
  have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hu : 1 - (p : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg (by linarith)]
    linarith
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero ((r : ℂ)-s)).hasSum hu
  simp only [zero_add, sub_sub_cancel, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    Complex.cpow_sub _ _ hp0, Complex.cpow_natCast] at h
  have hpw : (p : ℂ)^r * (1 / ((p : ℂ)^r / (p : ℂ)^s)) = (p : ℂ)^s := by
    rw [one_div, inv_div, mul_div_cancel₀ _ (pow_ne_zero _ hp0)]
  have h' := h.mul_left ((p : ℂ)^r)
  rw [hpw] at h'
  convert! h' using 1
  ext1 j
  rw [← shifted_binomial_weight hr s]
  ring

/-- In particular, if r is large enough every realization is in the closed
unit disk. This uniform bound is independent of the number of failures. -/
lemma negative_binomial_bound {r : ℕ} (hr : 0 < r) {s : ℂ} (hs : 0 < s.re)
    (h : ‖s‖ ^ 2 ≤ 2 * r * s.re) (j : ℕ) :
    ‖∏ i ∈ Finset.range j, (1 - s / ((r : ℂ) + i))‖ ≤ 1 := by
  rw [norm_prod]
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro i _
  let u := (r : ℝ) + i
  have hu : 0 < u := by unfold u; positivity
  have he : (r : ℂ) + i = (u : ℂ) := by simp [u]
  rw [he, ← div_self (Complex.ofReal_ne_zero.mpr hu.ne'), ← sub_div, norm_div,
    Complex.norm_of_nonneg hu.le, div_le_one hu]
  have h' : ‖s‖ ^ 2 ≤ 2 * u * s.re := h.trans (by unfold u; nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  rw [Complex.sq_norm, Complex.normSq_apply] at h'
  have hh : ‖(u : ℂ) - s‖ ^ 2 ≤ u ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    nlinarith
  nlinarith [norm_nonneg ((u : ℂ) - s)]

/-- Choose one representative, of least rank, for every attainable value.
The input can also be the product of distinct prefix sums and tail masks. -/
lemma canonical_card {ι : Type} (A : Finset ι) (value rank : ι → ℕ)
    (hinj : Function.Injective rank) :
    (A.filter (fun x => ∀ y ∈ A, value y = value x → rank x ≤ rank y)).card =
      (A.image value).card := by
  classical
  refine Finset.card_bij (fun x _ => value x) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_image_of_mem value (Finset.mem_filter.mp hx).1
  · intro x hx y hy hxy
    obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
    exact hinj (le_antisymm (hx' y hy hxy.symm) (hy' x hx hxy))
  · intro z hz
    obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp hz
    let B := A.filter (fun y => value y = z)
    have hne : B.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx,hxz⟩⟩
    obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image B rank hne
    obtain ⟨hw,hwz⟩ := Finset.mem_filter.mp hw
    refine ⟨w,Finset.mem_filter.mpr ⟨hw,?_⟩,hwz⟩
    exact fun y hy hyw => hmin y (Finset.mem_filter.mpr ⟨hy,hyw.trans hwz⟩)

/-- Exact inner expectation for the distinct subset-sum power in H2.
Only a comparison oracle for individual masks is needed to sample a summand
according to the negative binomial weights. No list of all distinct sums
is required. The dependence of the cost on the input remains. -/
lemma lower_power_by_sampling {l r : ℕ} (hr : 0 < r) (s : ℂ)
    (z : Fin l → ℕ) (rank : Finset (Fin l) → ℕ) (hinj : Function.Injective rank) :
    let V := fun A : Finset (Fin l) => ∑ i ∈ A, z i
    let p : ℝ := ((Finset.univ.filter (fun A : Finset (Fin l) =>
      ∀ B ∈ Finset.univ, V B = V A → rank A ≤ rank B)).card : ℝ) / 2^l
    HasSum (fun j : ℕ => ((r-1+j).choose j : ℂ) * (p : ℂ)^r * (1-(p : ℂ))^j *
      ∏ i ∈ Finset.range j, (1 - s / ((r : ℂ) + i)))
        ((↑(((Finset.univ.image V).card : ℝ) / 2^l) : ℂ)^s) := by
  intro V p
  have he : p = ((Finset.univ.image V).card : ℝ) / 2^l := by
    unfold p
    apply congrArg (fun c : ℕ => (c : ℝ) / 2^l)
    convert! canonical_card Finset.univ V rank hinj using 3
  have hp : 0 < p := by
    rw [he]
    have hn : (Finset.univ.image V).Nonempty :=
      ⟨V ∅, Finset.mem_image_of_mem V (Finset.mem_univ _)⟩
    have := Finset.card_pos.mpr hn
    positivity
  have hp' : p ≤ 1 := by
    rw [he, div_le_one (by positivity)]
    have hb : (Finset.univ.image V).card ≤ 2^l := by
      simpa using (Finset.card_image_le (s := Finset.univ) (f := V))
    exact_mod_cast hb
  rw [← he]
  exact negative_binomial_moment hr s hp hp'

/-- At frequency one, 128 successes suffice for the unit-disk bound. -/
lemma first_mode_weight (j : ℕ) :
    let L := Real.log 2
    let a := -Real.log L / L
    let s : ℂ := a - 2 * π * Complex.I / L
    ‖∏ i ∈ Finset.range j, (1 - s / ((128 : ℂ) + i))‖ ≤ 1 := by
  intro L a s
  obtain ⟨hl,ha,ha',_⟩ := parameter_bounds
  have hL : 0 < L := hl
  have hlt : L < 0.7 := by unfold L; linarith [Real.log_two_lt_d9]
  have hgt : 0.69 < L := by unfold L; linarith [Real.log_two_gt_d9]
  have lb : 2/5 < a := by
    refine (lt_div_iff₀ hL).mpr ?_
    linarith [Real.log_le_sub_one_of_pos hL]
  have ub : a < 1 := ha'
  have him : 2 * π / L < 10 := (div_lt_iff₀ hL).mpr (by linarith [Real.pi_lt_d2])
  have him' : 0 ≤ 2 * π / L := by positivity
  have hre : s.re = a := by simp [s, Complex.div_ofReal_re]
  have hi : s.im = -(2 * π / L) := by simp [s, Complex.div_ofReal_im]
  have hb : ‖s‖ ^ 2 ≤ 2 * (128 : ℕ) * s.re := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, hi]
    push_cast
    nlinarith
  exact negative_binomial_bound (r := 128) (by decide : 0 < (128 : ℕ))
    (by rw [hre]; linarith) hb j

/-- Square-diagonal transfer at the critical exponent, with the phase law
specified by its moments. This is the known part of Green and Sawhney.
Taking ν to be c₀ times the convolution of their two measures, lifted to
a period in ℝ, gives b = π/(2 c₀). The summation variable below is the
negative of the index in their (1.2). The absolute error on the diagonal
is justified by fixed_bracket and square_diagonal.

Here l = n + 1 and T gives ordered Poisson arrival times on a unit cube
using independent negative log uniforms. X inverts the cumulative intensity
of the discrete lower process. Its jump at j has size 1/(j log 2).
The upper statistic counts masks with multiplicity. For the lower statistic
image counts distinct sums. The two integrals in D are independent factors,
with the common normalization sqrt(2/π) left out of each one. -/
def H1 : Prop :=
  let L := Real.log 2
  let a := -Real.log L / L
  let X (t : ℝ) := sInf {j : ℕ | 0 < j ∧ t * L ≤ ∑ i ∈ Finset.range j, ((i : ℝ)+1)⁻¹}
  let D (m : ℤ) (n : ℕ) :=
    let s : ℂ := a - 2 * π * Complex.I * m / L
    let C := Set.pi univ (fun _ : Fin (n+1) => Ioc (0 : ℝ) 1)
    let T (u : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
      ∑ j ∈ Finset.Iic i, -Real.log (u j)
    let e := Fin.last n
    let l : ℝ := n+1
    (∫ u in C,
      let t := T u e
      let S := Finset.univ.filter (fun A : Finset (Fin (n+1)) =>
        (∑ i ∈ A, Real.exp (-(T u i) * L)) ∈ Icc (1-Real.exp (-t*L)) 1)
      ↑(max (l-t) 0) * (↑(Real.exp ((t-l)*L) * S.card) : ℂ) ^ s) *
    (∫ u in C,
      let z := fun i => X (T u i)
      let S := Finset.univ.image (fun A : Finset (Fin (n+1)) => ∑ i ∈ A, z i)
      ↑(max (Real.log (z e) / L - l) 0) * (↑((S.card : ℝ) / 2^(n+1)) : ℂ) ^ s)
  let g (x : ℝ) := ∑' n : ℤ, Real.exp (a * (L * (x+n))) *
    (1 - Real.exp (-Real.exp (-(L * (x+n)))))
  ∃ (ν : Measure ℝ) (b : ℝ), IsFiniteMeasure ν ∧ 0 < ν univ ∧ 0 < b ∧
    (∀ m : ℤ, Tendsto (D m) atTop (𝓝 ((b : ℂ) * ∫ y, fourier (-m) (y : UnitAddCircle) ∂ν))) ∧
    Tendsto (fun k : ℕ =>
      OMA.S_arxiv_2604_28116.fixedSetProbability (k^2) k * (k : ℝ)^OMA.S_arxiv_2604_28116.δ *
        Real.log (k : ℝ) ^ (3 / 2 : ℝ) -
        ∫ y, g (Real.log (k : ℝ) / L - y) ∂ν) atTop (𝓝 0)

/-- Open finite-moment test. At one fixed nonzero integer frequency,
the product of the two complex moments does not tend to zero.
Equivalently its modulus exceeds a fixed positive threshold infinitely
often. There are no permutations, unknown limit measures, periodic profiles
or differentiability hypotheses in this condition. -/
def H2 : Prop :=
  let L := Real.log 2
  let a := -Real.log L / L
  let X (t : ℝ) := sInf {j : ℕ | 0 < j ∧ t * L ≤ ∑ i ∈ Finset.range j, ((i : ℝ)+1)⁻¹}
  let D (m : ℤ) (n : ℕ) :=
    let s : ℂ := a - 2 * π * Complex.I * m / L
    let C := Set.pi univ (fun _ : Fin (n+1) => Ioc (0 : ℝ) 1)
    let T (u : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
      ∑ j ∈ Finset.Iic i, -Real.log (u j)
    let e := Fin.last n
    let l : ℝ := n+1
    (∫ u in C,
      let t := T u e
      let S := Finset.univ.filter (fun A : Finset (Fin (n+1)) =>
        (∑ i ∈ A, Real.exp (-(T u i) * L)) ∈ Icc (1-Real.exp (-t*L)) 1)
      ↑(max (l-t) 0) * (↑(Real.exp ((t-l)*L) * S.card) : ℂ) ^ s) *
    (∫ u in C,
      let z := fun i => X (T u i)
      let S := Finset.univ.image (fun A : Finset (Fin (n+1)) => ∑ i ∈ A, z i)
      ↑(max (Real.log (z e) / L - l) 0) * (↑((S.card : ℝ) / 2^(n+1)) : ℂ) ^ s)
  ∃ m : ℤ, m ≠ 0 ∧ ¬ Tendsto (D m) atTop (𝓝 0)

/-- Vanishing of all nonzero frequencies is also necessary for constancy.
This direction uses uniqueness of Fourier series on the unit circle. -/
lemma constant_of_no_harmonic {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f 1)
    (hz : ∀ m : ℤ, m ≠ 0 →
      (∫ x in (0 : ℝ)..1, fourier (-m) (x : UnitAddCircle) * (f x : ℂ)) = 0) :
    ∀ x y, f x = f y := by
  have hp' : Function.Periodic (fun x => (f x : ℂ)) 1 := hp.comp Complex.ofReal
  let F : C(UnitAddCircle, ℂ) := ⟨hp'.lift,
    (Complex.continuous_ofReal.comp hc).quotient_lift _⟩
  have hcoe (x : ℝ) : F (x : UnitAddCircle) = f x := hp'.lift_coe x
  have hcoeff : ∀ m : ℤ, m ≠ 0 → fourierCoeff F m = 0 := by
    intro m hm
    rw [fourierCoeff_eq_intervalIntegral _ m 0]
    simpa only [div_one, one_smul, zero_add, hcoe, smul_eq_mul] using hz m hm
  have hs : Summable (fourierCoeff F) := (hasSum_single 0 hcoeff).summable
  have H (x : ℝ) : (f x : ℂ) = fourierCoeff F 0 := by
    rw [← hcoe, ← (has_pointwise_sum_fourier_series_of_summable hs x).tsum_eq,
      tsum_eq_single 0 (fun m hm => by rw [hcoeff m hm, zero_smul]), fourier_zero, smul_eq_mul,
      mul_one]
  exact fun x y => Complex.ofReal_injective ((H x).trans (H y).symm)

/-- In particular, if the limiting phase moments vanish away from zero, the
averaged profile must be constant, even for an arbitrary continuous kernel. -/
lemma flat_average {g : ℝ → ℝ} (hc : ContDiff ℝ ∞ g) (hp : Function.Periodic g 1)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hz : ∀ m : ℤ, m ≠ 0 → (∫ y, fourier (-m) (y : UnitAddCircle) ∂ν) = 0) :
    ∀ x z, (∫ y, g (x-y) ∂ν) = ∫ y, g (z-y) ∂ν := by
  refine constant_of_no_harmonic (smooth_average hc hp ν).continuous (per_average hp ν) ?_
  intro m hm
  rw [harmonic_average hc.continuous hp ν m, hz m hm, zero_mul]

/-- Every phase is sampled along the explicit unbounded sequence floor(2^(n+x)).
Convergence on all integers thus determines a continuous periodic profile uniquely. -/
lemma sample_phase {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f 1) (x : ℝ) :
    let k (n : ℕ) := ⌊(2 : ℝ) ^ ((n : ℝ) + x)⌋₊
    Tendsto k atTop atTop ∧
    Tendsto (fun n => f (Real.log (k n : ℝ) / Real.log 2)) atTop (𝓝 (f x)) := by
  intro k
  let t (n : ℕ) := (2 : ℝ) ^ ((n : ℝ) + x)
  have ht : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hk : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp ht
  refine ⟨hk, ?_⟩
  have hh : Tendsto (fun n => Real.log ((k n : ℝ) / t n)) atTop (𝓝 0) := by
    simpa only [Real.log_one, Function.comp_apply, k, t] using (tendsto_nat_floor_div_atTop.comp ht).log one_ne_zero
  have hd : Tendsto (fun n => Real.log ((k n : ℝ) / t n) / Real.log 2 + x) atTop (𝓝 x) := by
    simpa using (hh.div_const (Real.log 2)).add_const x
  apply ((hc.tendsto x).comp hd).congr'
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
  have hk' : (k n : ℝ) ≠ 0 := by positivity
  have ht' : t n ≠ 0 := by unfold t; positivity
  have hL : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  dsimp only [Function.comp_apply]
  rw [Real.log_div hk' ht', show Real.log (t n) = ((n : ℝ)+x) * Real.log 2 from
    Real.log_rpow (by norm_num) _, ← hp.sub_nat_mul_eq (x := Real.log (k n : ℝ) / Real.log 2) n]
  congr 1
  field_simp
  ring

lemma unique_phase_limit {u : ℕ → ℝ} {f v : ℝ → ℝ} (hcf : Continuous f)
    (hpf : Function.Periodic f 1) (hcv : Continuous v) (hpv : Function.Periodic v 1)
    (hf : Tendsto (fun k : ℕ => u k - f (Real.log k / Real.log 2)) atTop (𝓝 0))
    (hv : Tendsto (fun k : ℕ => u k / v (Real.log k / Real.log 2)) atTop (𝓝 1))
    (hpos : ∀ t, 0 < v t) : f = v := by
  ext1 x
  obtain ⟨hk,hfx⟩ := sample_phase hcf hpf x
  have hvx := (sample_phase hcv hpv x).2
  have hf' := (hf.comp hk).add hfx
  have hv' := (hv.comp hk).mul hvx
  simp only [Function.comp_def, sub_add_cancel, zero_add] at hf'
  simp only [Function.comp_def, div_mul_cancel₀ _ (hpos _).ne', one_mul] at hv'
  exact tendsto_nhds_unique hf' hv'

/-- Under the asymptotic transfer formula, the finite-moment condition is necessary
as well as sufficient. This rules out a loss from the choice of oscillation test. -/
lemma common_mode_necessary (h1 : H1) (p : ℕ → ℝ) (v : ℝ → ℝ)
    (hp : ∀ k, Tendsto (fun n => fixedSetProbability n k) atTop (𝓝 (p k)))
    (hc : Continuous v) (hv : Function.Periodic v 1) (hpos : ∀ t, 0 < v t)
    (hvlim : Tendsto (fun k : ℕ => p k * (k : ℝ)^δ * Real.log (k : ℝ) ^ (3 / 2 : ℝ) /
      v (Real.log (k : ℝ) / Real.log 2)) atTop (𝓝 1)) (hne : ∃ x y, v x ≠ v y) : H2 := by
  obtain ⟨ν,b,hν,_,hb,hD,hk⟩ := h1
  let L := Real.log 2
  let a := -Real.log L / L
  let g (x : ℝ) := ∑' n : ℤ, Real.exp (a * (L * (x+n))) *
    (1 - Real.exp (-Real.exp (-(L * (x+n)))))
  let f (x : ℝ) := ∫ y, g (x-y) ∂ν
  obtain ⟨hL,ha,ha',_⟩ := parameter_bounds
  obtain ⟨hs,hper,_,_⟩ := periodized_kernel ha ha' hL g (fun _ => rfl)
  have he : f = v := by
    refine unique_phase_limit (smooth_average hs hper ν).continuous (per_average hper ν)
      hc hv (u := fun k : ℕ => p k * (k : ℝ)^δ * Real.log (k : ℝ) ^ (3 / 2 : ℝ))
      ?_ hvlim hpos
    have hbound (k n : ℕ) (hn : 0 < n) :
        |fixedSetProbability n k - p k| ≤ (k : ℝ) / n := by
      obtain ⟨q,hq,hb'⟩ := fixed_bracket k
      rw [tendsto_nhds_unique (hp k) hq]
      exact hb' n hn
    have h := hk.sub (square_diagonal p hbound)
    rw [sub_zero] at h
    exact h.congr' (.of_forall fun k => by dsimp [g,a,L]; ring)
  obtain ⟨x,y,hxy⟩ := hne
  rw [← he] at hxy
  have hw : ∃ m : ℤ, m ≠ 0 ∧ (∫ y, fourier (-m) (y : UnitAddCircle) ∂ν) ≠ 0 := by
    by_contra! h
    exact hxy (flat_average hs hper ν h x y)
  obtain ⟨m,hm,hphase⟩ := hw
  refine ⟨m,hm,fun h => ?_⟩
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne') hphase
    (tendsto_nhds_unique (hD m) h)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2604_28116.main := by
  rintro ⟨ν,b,hν,hmass,_,hD,hk⟩ ⟨m,hm,hneq⟩
  let L := Real.log 2
  let a := -Real.log L / L
  let g (x : ℝ) := ∑' n : ℤ, Real.exp (a * (L * (x+n))) *
    (1 - Real.exp (-Real.exp (-(L * (x+n)))))
  let f (x : ℝ) := ∫ y, g (x-y) ∂ν
  have hphase : (∫ y, fourier (-m) (y : UnitAddCircle) ∂ν) ≠ 0 := by
    intro he
    have hz := hD m
    rw [he, mul_zero] at hz
    exact hneq hz
  obtain ⟨hL,ha,ha',_⟩ := parameter_bounds
  obtain ⟨hs,hper,hpos,hcoeff⟩ := periodized_kernel ha ha' hL g (fun _ => rfl)
  have hs' : ContDiff ℝ ∞ f := smooth_average hs hper ν
  have hper' : Function.Periodic f 1 := per_average hper ν
  have hpos' : ∀ t, 0 < f t := pos_average hs.continuous hper hpos ν hmass
  choose p hp hbound using fixed_bracket
  refine ⟨p, f, hp, hs', hper', hpos', ?_,
    harmonic_witness hs.continuous hper ν m hm hphase (hcoeff m)⟩
  refine relative_limit hs'.continuous hper' hpos'
    (u := fun k : ℕ => p k * (k : ℝ)^δ * Real.log (k : ℝ) ^ (3 / 2 : ℝ))
    (v := fun k : ℕ => Real.log (k : ℝ) / L) ?_
  have h := hk.sub (square_diagonal p hbound)
  rw [sub_zero] at h
  exact h.congr' (.of_forall fun k => by dsimp [f,g,a,L]; ring)

end OMA.R_arxiv_2604_28116_R2
