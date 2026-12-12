import OMAStatements.S_mo_476399

open OMA.S_mo_476399

namespace OMA.P_mo_476399

private lemma idxCast_del (K : Type) [Ring K] (F : ℕ → Type)
    [∀ q, AddCommGroup (F q)] [∀ q, Module K (F q)]
    (del : ∀ q, F (q + 1) →ₗ[K] F q) {a b : ℕ} (h : a = b) (x : F (a + 1)) :
    idxCastEquiv K F h (del a x) = del b (idxCastEquiv K F (congrArg (· + 1) h) x) := by
  subst h
  rfl

private lemma idxCast_comp (K : Type) [Ring K] (F : ℕ → Type)
    [∀ q, AddCommGroup (F q)] [∀ q, Module K (F q)]
    {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : F a) :
    idxCastEquiv K F h2 (idxCastEquiv K F h1 x) = idxCastEquiv K F (h1.trans h2) x := by
  subst h1
  subst h2
  rfl

private lemma exactAt_conj {K A B C A' B' C' : Type} [Ring K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B'] [AddCommGroup C'] [Module K C']
    (f : A →ₗ[K] B) (g : B →ₗ[K] C)
    (f' : A' →ₗ[K] B') (g' : B' →ₗ[K] C')
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B') (eC : C ≃ₗ[K] C')
    (hf : eB.toLinearMap.comp f = f'.comp eA.toLinearMap)
    (hg : eC.toLinearMap.comp g = g'.comp eB.toLinearMap) :
    ExactAt f g ↔ ExactAt f' g' := by
  have hrange : LinearMap.range f' = (LinearMap.range f).map eB.toLinearMap := by
    ext y
    constructor
    · rintro ⟨a', rfl⟩
      refine ⟨f (eA.symm a'), ⟨eA.symm a', rfl⟩, ?_⟩
      have h := congrArg (fun φ => φ (eA.symm a')) hf
      simpa using h
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨eA a, ?_⟩
      have h := congrArg (fun φ => φ a) hf
      simpa using h.symm
  have hker : LinearMap.ker g' = (LinearMap.ker g).map eB.toLinearMap := by
    ext y
    constructor
    · intro hy
      refine ⟨eB.symm y, ?_, eB.apply_symm_apply y⟩
      change g (eB.symm y) = 0
      have h := congrArg (fun φ => φ (eB.symm y)) hg
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eB.apply_symm_apply] at h
      have hy' : g' y = 0 := hy
      rw [hy'] at h
      exact eC.injective (by simpa using h)
    · rintro ⟨b, hb, rfl⟩
      simp only [LinearMap.mem_ker] at hb ⊢
      have h := congrArg (fun φ => φ b) hg
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
      rw [hb, map_zero] at h
      exact h.symm
  simp only [ExactAt, hrange, hker]
  constructor
  · intro heq
    rw [heq]
  · intro heq
    ext b
    have hmem : eB b ∈ (LinearMap.range f).map eB.toLinearMap ↔
        eB b ∈ (LinearMap.ker g).map eB.toLinearMap := by rw [heq]
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, eB.injective.eq_iff, exists_eq_right] at hmem
    exact hmem

private lemma general_gorenstein_koszul {K : Type} [CommRing K] (m : ℕ)
    (A : ℕ → Type) [∀ p, AddCommGroup (A p)] [∀ p, Module K (A p)]
    (pair : ∀ p, p ≤ m + 1 → A p →ₗ[K] (A (m + 1 - p) →ₗ[K] K))
    (C : ℕ → Type) [∀ p, AddCommGroup (C p)] [∀ p, Module K (C p)]
    (δ : ∀ p, C p →ₗ[K] C (p + 1))
    (Kcx : ℕ → Type) [∀ q, AddCommGroup (Kcx q)] [∀ q, Module K (Kcx q)]
    (del : ∀ q, Kcx (q + 1) →ₗ[K] Kcx q)
    (e : ∀ p, p ≤ m + 1 → C p ≃ₗ[K] Kcx (m + 1 - p))
    (hpair : ∀ p (hp : p ≤ m + 1), Function.Bijective (pair p hp))
    (hchain : ∀ p (hp : p < m + 1),
      (e (p + 1) hp).toLinearMap.comp (δ p) =
        ((del (m + 1 - (p + 1))).comp
          (idxCastEquiv K Kcx (by omega : m + 1 - p = m + 1 - (p + 1) + 1)).toLinearMap).comp
          (e p (by omega)).toLinearMap) :
    (∀ p (hp : p ≤ m + 1), Nonempty (A p ≃ₗ[K] (A (m + 1 - p) →ₗ[K] K))) ∧
    ((Function.Injective (del m) ∧
      (∀ q, q + 1 < m + 1 → ExactAt (del (q + 1)) (del q)) ∧
      Nonempty ((Kcx 0 ⧸ LinearMap.range (del 0)) ≃ₗ[K] K)) ↔
     (Function.Injective (δ 0) ∧
      (∀ p, p + 1 < m + 1 → ExactAt (δ p) (δ (p + 1))) ∧
      Nonempty ((C (m + 1) ⧸ LinearMap.range (δ m)) ≃ₗ[K] K))) := by
  refine ⟨fun p hp => ⟨LinearEquiv.ofBijective (pair p hp) (hpair p hp)⟩, ?_⟩
  have hinj_iff : Function.Injective (del m) ↔ Function.Injective (δ 0) := by
    have hc := hchain 0 (by omega)
    have h_eq :
        ((idxCastEquiv K Kcx (by omega : m + 1 - 1 = m)).toLinearMap.comp
          ((e 1 (by omega)).toLinearMap.comp (δ 0))) =
        (del m).comp
          ((idxCastEquiv K Kcx (by omega : m + 1 - 0 = m + 1)).toLinearMap.comp
            (e 0 (by omega)).toLinearMap) := by
      ext x
      have hx := congrArg (fun φ => φ x) hc
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx ⊢
      rw [hx, idxCast_del K Kcx del (by omega : m + 1 - (0 + 1) = m),
        idxCast_comp K Kcx (by omega) (by omega)]
    have hL_inj : Function.Injective
        ((idxCastEquiv K Kcx (by omega : m + 1 - 1 = m)).toLinearMap.comp
          (e 1 (by omega)).toLinearMap) :=
      (idxCastEquiv K Kcx (by omega : m + 1 - 1 = m)).injective.comp (e 1 (by omega)).injective
    have hR_bij : Function.Bijective
        ((idxCastEquiv K Kcx (by omega : m + 1 - 0 = m + 1)).toLinearMap.comp
          (e 0 (by omega)).toLinearMap) :=
      (idxCastEquiv K Kcx (by omega : m + 1 - 0 = m + 1)).bijective.comp (e 0 (by omega)).bijective
    constructor
    · intro hdel x y hxy
      have h1 :
          ((idxCastEquiv K Kcx (by omega : m + 1 - 1 = m)).toLinearMap.comp
            ((e 1 (by omega)).toLinearMap.comp (δ 0))) x =
          ((idxCastEquiv K Kcx (by omega : m + 1 - 1 = m)).toLinearMap.comp
            ((e 1 (by omega)).toLinearMap.comp (δ 0))) y := by
        simp only [LinearMap.comp_apply, hxy]
      rw [h_eq] at h1
      exact hR_bij.1 (hdel h1)
    · intro hδ u v huv
      rcases hR_bij.2 u with ⟨x, rfl⟩
      rcases hR_bij.2 v with ⟨y, rfl⟩
      have h1 :
          ((idxCastEquiv K Kcx (by omega : m + 1 - 1 = m)).toLinearMap.comp
            ((e 1 (by omega)).toLinearMap.comp (δ 0))) x =
          ((idxCastEquiv K Kcx (by omega : m + 1 - 1 = m)).toLinearMap.comp
            ((e 1 (by omega)).toLinearMap.comp (δ 0))) y := by
        rw [h_eq]
        exact huv
      have h2 := hL_inj h1
      rw [hδ h2]
  have hex_iff :
      (∀ q, q + 1 < m + 1 → ExactAt (del (q + 1)) (del q)) ↔
      (∀ p, p + 1 < m + 1 → ExactAt (δ p) (δ (p + 1))) := by
    have h_step : ∀ p (hp : p + 1 < m + 1),
        ExactAt (δ p) (δ (p + 1)) ↔
          ExactAt (del (m - (p + 1) + 1)) (del (m - (p + 1))) := by
      intro p hp
      let q := m - (p + 1)
      have hq1 : m + 1 - (p + 1) = q + 1 := by omega
      have hq0 : m + 1 - (p + 1 + 1) = q := by omega
      let e0 : C p ≃ₗ[K] Kcx (q + 2) :=
        (e p (by omega)).trans (idxCastEquiv K Kcx (by omega : m + 1 - p = q + 2))
      let e1 : C (p + 1) ≃ₗ[K] Kcx (q + 1) :=
        (e (p + 1) (by omega)).trans (idxCastEquiv K Kcx hq1)
      let e2 : C (p + 2) ≃ₗ[K] Kcx q :=
        (e (p + 2) (by omega)).trans (idxCastEquiv K Kcx hq0)
      have hf : e1.toLinearMap.comp (δ p) = (del (q + 1)).comp e0.toLinearMap := by
        ext x
        have hx := congrArg (fun φ => φ x) (hchain p (by omega))
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e0, e1, LinearEquiv.trans_apply]
          at hx ⊢
        rw [hx, idxCast_del K Kcx del hq1, idxCast_comp]
      have hg : e2.toLinearMap.comp (δ (p + 1)) = (del q).comp e1.toLinearMap := by
        ext x
        have hx := congrArg (fun φ => φ x) (hchain (p + 1) hp)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e1, e2, LinearEquiv.trans_apply]
          at hx ⊢
        rw [hx, idxCast_del K Kcx del hq0, idxCast_comp]
      exact exactAt_conj (δ p) (δ (p + 1)) (del (q + 1)) (del q) e0 e1 e2 hf hg
    constructor
    · intro hdel p hp
      exact (h_step p hp).mpr (hdel (m - (p + 1)) (by omega))
    · intro hδ q hq
      have hsub : m - ((m - (q + 1)) + 1) = q := by omega
      have hres := (h_step (m - (q + 1)) (by omega)).mp (hδ (m - (q + 1)) (by omega))
      rwa [hsub] at hres
  have hquot_iff :
      Nonempty ((Kcx 0 ⧸ LinearMap.range (del 0)) ≃ₗ[K] K) ↔
      Nonempty ((C (m + 1) ⧸ LinearMap.range (δ m)) ≃ₗ[K] K) := by
    let eC : C (m + 1) ≃ₗ[K] Kcx 0 :=
      (e (m + 1) (le_refl _)).trans (idxCastEquiv K Kcx (by omega : m + 1 - (m + 1) = 0))
    have hmap : (LinearMap.range (δ m)).map eC.toLinearMap = LinearMap.range (del 0) := by
      have hc := hchain m (by omega)
      ext y
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        have hx := congrArg (fun φ => φ x) hc
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eC, LinearEquiv.trans_apply]
          at hx ⊢
        refine ⟨(idxCastEquiv K Kcx (by omega : m + 1 - m = 0 + 1)) (e m (by omega) x), ?_⟩
        rw [hx, idxCast_del K Kcx del (by omega : m + 1 - (m + 1) = 0), idxCast_comp]
      · rintro ⟨z, rfl⟩
        let x : C m :=
          (e m (by omega)).symm ((idxCastEquiv K Kcx (by omega : 0 + 1 = m + 1 - m)) z)
        refine ⟨δ m x, ⟨x, rfl⟩, ?_⟩
        have hx := congrArg (fun φ => φ x) hc
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eC, LinearEquiv.trans_apply]
          at hx ⊢
        rw [hx, idxCast_del K Kcx del (by omega : m + 1 - (m + 1) = 0), idxCast_comp]
        have hxz : (idxCastEquiv K Kcx (by omega : m + 1 - m = 0 + 1)) (e m (by omega) x) = z := by
          simp only [x, LinearEquiv.apply_symm_apply]
          rw [idxCast_comp]
          rfl
        rw [hxz]
    let qEq : (C (m + 1) ⧸ LinearMap.range (δ m)) ≃ₗ[K] (Kcx 0 ⧸ LinearMap.range (del 0)) :=
      Submodule.Quotient.equiv (LinearMap.range (δ m)) (LinearMap.range (del 0)) eC hmap
    constructor
    · rintro ⟨ek⟩
      exact ⟨qEq.trans ek⟩
    · rintro ⟨ec⟩
      exact ⟨qEq.symm.trans ec⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hinj_iff.mp h1, hex_iff.mp h2, hquot_iff.mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hinj_iff.mpr h1, hex_iff.mpr h2, hquot_iff.mpr h3⟩

private lemma quadPair_symm (u v : Fin 2 → Fin 2 → ℚ) : quadPair u v = quadPair v u := by
  unfold quadPair
  ring

private lemma quadDual_relQExt_double : quadDual (quadDual relQExt) = relQExt := by
  let g1 : Fin 2 → Fin 2 → ℚ := fun i j => if i = 0 ∧ j = 0 then 1 else 0
  let g2 : Fin 2 → Fin 2 → ℚ := fun i j => if i = 1 ∧ j = 1 then 1 else 0
  let g3 : Fin 2 → Fin 2 → ℚ := fun i j => if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 0 then 1 else 0
  apply le_antisymm
  · intro r hr
    let w : Fin 2 → Fin 2 → ℚ :=
      fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -2 else 0
    have hw : w ∈ quadDual relQExt := by
      intro x hx
      refine Submodule.span_induction (p := fun y _ => quadPair y w = 0) ?_ ?_ ?_ ?_ hx
      · intro y hy
        rcases hy with rfl | rfl | rfl <;> (simp [quadPair, w]; try ring)
      · simp [quadPair]
      · intro a b _ _ ha hb
        simp only [quadPair, Pi.add_apply] at ha hb ⊢
        calc
          (a 0 0 + b 0 0) * w 0 0 + (a 0 1 + b 0 1) * w 0 1 +
            (a 1 0 + b 1 0) * w 1 0 + (a 1 1 + b 1 1) * w 1 1
              = (a 0 0 * w 0 0 + a 0 1 * w 0 1 + a 1 0 * w 1 0 + a 1 1 * w 1 1) +
                (b 0 0 * w 0 0 + b 0 1 * w 0 1 + b 1 0 * w 1 0 + b 1 1 * w 1 1) := by ring
          _ = 0 + 0 := by rw [ha, hb]
          _ = 0 := zero_add 0
      · intro c a _ ha
        simp only [quadPair, Pi.smul_apply, smul_eq_mul] at ha ⊢
        calc
          (c * a 0 0) * w 0 0 + (c * a 0 1) * w 0 1 + (c * a 1 0) * w 1 0 + (c * a 1 1) * w 1 1
              = c * (a 0 0 * w 0 0 + a 0 1 * w 0 1 + a 1 0 * w 1 0 + a 1 1 * w 1 1) := by ring
          _ = c * 0 := by rw [ha]
          _ = 0 := mul_zero c
    have hrw : quadPair r w = 0 := by
      rw [quadPair_symm]
      exact hr w hw
    simp only [quadPair, w] at hrw
    have h01 : r 0 1 = 2 * r 1 0 := by
      have hrw' : r 0 1 - 2 * r 1 0 = 0 := by
        calc r 0 1 - 2 * r 1 0 = r 0 0 * 0 + r 0 1 * 1 + r 1 0 * (-2) + r 1 1 * 0 := by ring
          _ = 0 := hrw
      exact sub_eq_zero.mp hrw'
    have hr_eq : r = r 0 0 • g1 + r 1 1 • g2 + r 1 0 • g3 := by
      funext i j
      match i, j with
      | 0, 0 => simp [g1, g2, g3]
      | 0, 1 => simp [g1, g2, g3, h01]; ring
      | 1, 0 => simp [g1, g2, g3]
      | 1, 1 => simp [g1, g2, g3]
    rw [hr_eq]
    have hg1 : g1 ∈ relQExt := Submodule.subset_span (Or.inl rfl)
    have hg2 : g2 ∈ relQExt := Submodule.subset_span (Or.inr (Or.inl rfl))
    have hg3 : g3 ∈ relQExt := Submodule.subset_span (Or.inr (Or.inr rfl))
    exact add_mem (add_mem (Submodule.smul_mem _ _ hg1) (Submodule.smul_mem _ _ hg2))
      (Submodule.smul_mem _ _ hg3)
  · intro r hr w hw
    rw [quadPair_symm]
    exact hw r hr

private lemma quadDual_relNonGor_double : quadDual (quadDual relNonGor) = relNonGor := by
  let g1 : Fin 2 → Fin 2 → ℚ := fun i j => if i = 0 ∧ j = 0 then 1 else 0
  let g2 : Fin 2 → Fin 2 → ℚ := fun i j => if i = 1 ∧ j = 1 then 1 else 0
  let g3 : Fin 2 → Fin 2 → ℚ := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  apply le_antisymm
  · intro r hr
    let w : Fin 2 → Fin 2 → ℚ := fun i j => if i = 1 ∧ j = 0 then 1 else 0
    have hw : w ∈ quadDual relNonGor := by
      intro x hx
      refine Submodule.span_induction (p := fun y _ => quadPair y w = 0) ?_ ?_ ?_ ?_ hx
      · intro y hy
        rcases hy with rfl | rfl | rfl <;> (simp [quadPair, w]; try ring)
      · simp [quadPair]
      · intro a b _ _ ha hb
        simp only [quadPair, Pi.add_apply] at ha hb ⊢
        calc
          (a 0 0 + b 0 0) * w 0 0 + (a 0 1 + b 0 1) * w 0 1 +
            (a 1 0 + b 1 0) * w 1 0 + (a 1 1 + b 1 1) * w 1 1
              = (a 0 0 * w 0 0 + a 0 1 * w 0 1 + a 1 0 * w 1 0 + a 1 1 * w 1 1) +
                (b 0 0 * w 0 0 + b 0 1 * w 0 1 + b 1 0 * w 1 0 + b 1 1 * w 1 1) := by ring
          _ = 0 + 0 := by rw [ha, hb]
          _ = 0 := zero_add 0
      · intro c a _ ha
        simp only [quadPair, Pi.smul_apply, smul_eq_mul] at ha ⊢
        calc
          (c * a 0 0) * w 0 0 + (c * a 0 1) * w 0 1 + (c * a 1 0) * w 1 0 + (c * a 1 1) * w 1 1
              = c * (a 0 0 * w 0 0 + a 0 1 * w 0 1 + a 1 0 * w 1 0 + a 1 1 * w 1 1) := by ring
          _ = c * 0 := by rw [ha]
          _ = 0 := mul_zero c
    have hrw : quadPair r w = 0 := by
      rw [quadPair_symm]
      exact hr w hw
    simp only [quadPair, w] at hrw
    have h10 : r 1 0 = 0 := by
      calc r 1 0 = r 0 0 * 0 + r 0 1 * 0 + r 1 0 * 1 + r 1 1 * 0 := by ring
        _ = 0 := hrw
    have hr_eq : r = r 0 0 • g1 + r 1 1 • g2 + r 0 1 • g3 := by
      funext i j
      match i, j with
      | 0, 0 => simp [g1, g2, g3]
      | 0, 1 => simp [g1, g2, g3]
      | 1, 0 => simp [g1, g2, g3, h10]
      | 1, 1 => simp [g1, g2, g3]
    rw [hr_eq]
    have hg1 : g1 ∈ relNonGor := Submodule.subset_span (Or.inl rfl)
    have hg2 : g2 ∈ relNonGor := Submodule.subset_span (Or.inr (Or.inl rfl))
    have hg3 : g3 ∈ relNonGor := Submodule.subset_span (Or.inr (Or.inr rfl))
    exact add_mem (add_mem (Submodule.smul_mem _ _ hg1) (Submodule.smul_mem _ _ hg2))
      (Submodule.smul_mem _ _ hg3)
  · intro r hr w hw
    rw [quadPair_symm]
    exact hw r hr

private lemma qExt_concrete :
    (∀ a b c : Fin 4 → ℚ, mulQExt (mulQExt a b) c = mulQExt a (mulQExt b c)) ∧
    (∀ a : Fin 4 → ℚ,
       mulQExt (fun | 0 => 1 | _ => 0) a = a ∧ mulQExt a (fun | 0 => 1 | _ => 0) = a) ∧
    (∀ v : Fin 4 → ℚ,
       (mulQExt (fun | 1 => 1 | _ => 0) v = 0 ∧ mulQExt (fun | 2 => 1 | _ => 0) v = 0) ↔
         (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0)) ∧
    (∀ u : Fin 2 → ℚ, (∀ v : Fin 2 → ℚ,
       mulQExt (fun | 1 => u 0 | 2 => u 1 | _ => 0)
               (fun | 1 => v 0 | 2 => v 1 | _ => 0) 3 = 0) → u = 0) ∧
    quadDual (quadDual relQExt) = relQExt ∧
    (∀ f : Fin 2 → ℚ,
       (fun g : Fin 2 → ℚ => mulQExtDual11 f g) = 0 → f = 0) ∧
    (∀ g₁ g₂ : Fin 2 → ℚ,
       (fun i : Fin 3 => mulQExtDual11 g₁ (fun | 0 => 0 | 1 => -2) i +
         mulQExtDual11 g₂ (fun | 0 => 1 | 1 => 0) i) = 0 →
       ∃ f : ℚ, g₁ = (fun i => f * (if i = 0 then 1 else 0)) ∧
                  g₂ = (fun i => f * (if i = 1 then 1 else 0))) := by
  refine ⟨?_, ?_, ?_, ?_, quadDual_relQExt_double, ?_, ?_⟩
  · intro a b c
    funext i
    match i with
    | 0 | 1 | 2 | 3 => simp [mulQExt]; ring
  · intro a
    constructor <;> (funext i; match i with | 0 | 1 | 2 | 3 => simp [mulQExt])
  · intro v
    constructor
    · rintro ⟨hx, hy⟩
      have hx1 : v 0 = 0 := by simpa [mulQExt] using congrFun hx 1
      have hx3 : v 2 = 0 := by simpa [mulQExt, hx1] using congrFun hx 3
      have hy3 : -2 * v 1 = 0 := by simpa [mulQExt] using congrFun hy 3
      have hv1 : v 1 = 0 := by
        rcases mul_eq_zero.mp hy3 with hneg | hv
        · exfalso; revert hneg; decide
        · exact hv
      exact ⟨hx1, hv1, hx3⟩
    · rintro ⟨h0, h1, h2⟩
      constructor <;> (funext i; match i with | 0 | 1 | 2 | 3 => simp [mulQExt, h0, h1, h2])
  · intro u hu
    have h0 := hu (fun | 0 => 0 | 1 => 1)
    have h1 := hu (fun | 0 => 1 | 1 => 0)
    simp only [mulQExt] at h0 h1
    have hu0 : u 0 = 0 := by simpa using h0
    have hu1 : u 1 = 0 := by
      have h1' : (-2 : ℚ) * u 1 = 0 := by
        calc (-2 : ℚ) * u 1 = 0 * 0 + 0 * 0 + u 0 * 0 - 2 * u 1 * 1 := by ring
          _ = 0 := h1
      rcases mul_eq_zero.mp h1' with hneg | hu
      · exfalso; revert hneg; decide
      · exact hu
    funext i
    match i with
    | 0 => exact hu0
    | 1 => exact hu1
  · intro f hf
    have h0 := congrFun (congrFun hf (fun | 0 => 1 | 1 => 0)) 0
    have h1 := congrFun (congrFun hf (fun | 0 => 0 | 1 => 1)) 2
    simp only [mulQExtDual11, Pi.zero_apply] at h0 h1
    have hf0 : f 0 = 0 := by simpa using h0
    have hf1 : f 1 = 0 := by simpa using h1
    funext i
    match i with
    | 0 => exact hf0
    | 1 => exact hf1
  · intro g₁ g₂ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [mulQExtDual11, Pi.zero_apply] at h0 h1 h2
    have hg₂0 : g₂ 0 = 0 := by
      calc g₂ 0 = g₁ 0 * 0 + g₂ 0 * 1 := by ring
        _ = 0 := h0
    have hg₁1 : g₁ 1 = 0 := by
      have h2' : (-2 : ℚ) * g₁ 1 = 0 := by
        calc (-2 : ℚ) * g₁ 1 = g₁ 1 * (-2) + g₂ 1 * 0 := by ring
          _ = 0 := h2
      rcases mul_eq_zero.mp h2' with hneg | hg
      · exfalso; revert hneg; decide
      · exact hg
    have hg₂1 : g₂ 1 = g₁ 0 := by
      have h1' : 2 * (g₂ 1 - g₁ 0) = 0 := by
        calc 2 * (g₂ 1 - g₁ 0) = (g₁ 0 * (-2) + 2 * g₁ 1 * 0) + (g₂ 0 * 0 + 2 * g₂ 1 * 1) := by
                rw [hg₂0]; ring
          _ = 0 := h1
      rcases mul_eq_zero.mp h1' with h2z | hdiff
      · exfalso; revert h2z; decide
      · exact sub_eq_zero.mp hdiff
    refine ⟨g₁ 0, ?_, ?_⟩
    · funext i
      match i with
      | 0 => simp
      | 1 => simp [hg₁1]
    · funext i
      match i with
      | 0 => simp [hg₂0]
      | 1 => simp [hg₂1]

private lemma nonGor_concrete :
    (∀ a b c : Fin 4 → ℚ, mulNonGor (mulNonGor a b) c = mulNonGor a (mulNonGor b c)) ∧
    (∀ a : Fin 4 → ℚ,
       mulNonGor (fun | 0 => 1 | _ => 0) a = a ∧ mulNonGor a (fun | 0 => 1 | _ => 0) = a) ∧
    quadDual (quadDual relNonGor) = relNonGor ∧
    (∀ v : Fin 4 → ℚ,
       (mulNonGor (fun | 1 => 1 | _ => 0) v = 0 ∧ mulNonGor (fun | 2 => 1 | _ => 0) v = 0) ↔
         (v 0 = 0 ∧ v 1 = 0)) ∧
    (∃ y : Fin 2 → ℚ, y ≠ 0 ∧ ∀ x : Fin 2 → ℚ,
       mulNonGor (fun | 1 => x 0 | 2 => x 1 | _ => 0)
                 (fun | 1 => y 0 | 2 => y 1 | _ => 0) 3 = 0) ∧
    (∃ g₁ g₂ : Fin 2 → ℚ,
       (∀ i : Fin 3, mulNonGorDual11 g₂ (fun | 0 => 1 | 1 => 0) i = 0) ∧
       ¬ ∃ f : ℚ, g₁ = (fun i => f * (if i = 0 then 1 else 0)) ∧
                  g₂ = (fun i => f * (if i = 1 then 1 else 0))) := by
  refine ⟨?_, ?_, quadDual_relNonGor_double, ?_, ?_, ?_⟩
  · intro a b c
    funext i
    match i with
    | 0 | 1 | 2 | 3 => simp [mulNonGor]; ring
  · intro a
    constructor <;> (funext i; match i with | 0 | 1 | 2 | 3 => simp [mulNonGor])
  · intro v
    constructor
    · rintro ⟨hx, hy⟩
      have hx1 : v 0 = 0 := by simpa [mulNonGor] using congrFun hx 1
      have hy3 : v 1 = 0 := by simpa [mulNonGor] using congrFun hy 3
      exact ⟨hx1, hy3⟩
    · rintro ⟨h0, h1⟩
      constructor <;> (funext i; match i with | 0 | 1 | 2 | 3 => simp [mulNonGor, h0, h1])
  · refine ⟨fun | 0 => 0 | 1 => 1, ?_, ?_⟩
    · intro h
      have h1 := congrFun h 1
      simp only [Pi.zero_apply] at h1
      exact one_ne_zero h1
    · intro x
      simp [mulNonGor]
  · refine ⟨0, fun | 0 => 0 | 1 => 1, ?_, ?_⟩
    · intro i
      match i with
      | 0 | 1 | 2 => simp [mulNonGorDual11]
    · rintro ⟨f, hf1, hf2⟩
      have h1 := congrFun hf1 0
      have h2 := congrFun hf2 1
      simp only [Pi.zero_apply, ↓reduceIte, mul_one] at h1 h2
      rw [← h1] at h2
      exact one_ne_zero h2

private theorem main_proof : type_of% @OMA.S_mo_476399.main :=
  ⟨fun {_} _ m A _ _ pair C _ _ δ Kcx _ _ del e hpair hchain =>
     general_gorenstein_koszul m A pair C δ Kcx del e hpair hchain,
   qExt_concrete,
   nonGor_concrete⟩

end OMA.P_mo_476399

theorem OMA.solution : type_of% @OMA.S_mo_476399.main := OMA.P_mo_476399.main_proof
