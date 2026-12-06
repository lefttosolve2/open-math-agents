import OMAStatements.S_mo_201516

namespace OMA.X_mo_201516

open scoped BigOperators Classical

section NilpotentUtils

variable {F : Type} [Field F]

noncomputable instance instFintypeLinearMap {V W : Type*} [AddCommGroup V] [Module F V]
    [Fintype V] [AddCommGroup W] [Module F W] [Fintype W] : Fintype (V →ₗ[F] W) :=
  @Fintype.ofFinite _ (Finite.of_injective DFunLike.coe DFunLike.coe_injective)

noncomputable instance instFintypeSubmodule {V : Type*} [AddCommGroup V] [Module F V]
    [Fintype V] (S : Submodule F V) : Fintype S :=
  @Fintype.ofFinite _ (Finite.of_injective Subtype.val Subtype.val_injective)

lemma pow_finrank_eq_zero_of_isNilpotent {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] {T : V →ₗ[F] V} (hT : IsNilpotent T) :
    T ^ Module.finrank F V = 0 := by
  obtain ⟨k, hk⟩ := hT
  have hchain : ∀ m : ℕ, Module.finrank F (LinearMap.range (T ^ (m + 1))) <
      Module.finrank F (LinearMap.range (T ^ m)) ∨ LinearMap.range (T ^ m) = ⊥ := by
    intro m
    have hle : LinearMap.range (T ^ (m + 1)) ≤ LinearMap.range (T ^ m) := by
      rintro _ ⟨v, rfl⟩
      rw [pow_succ]
      exact ⟨T v, rfl⟩
    by_cases heq : Module.finrank F (LinearMap.range (T ^ (m + 1))) =
        Module.finrank F (LinearMap.range (T ^ m))
    · right
      have hsub_eq : LinearMap.range (T ^ (m + 1)) = LinearMap.range (T ^ m) :=
        Submodule.eq_of_le_of_finrank_eq hle heq
      have hstab : ∀ j : ℕ, LinearMap.range (T ^ (m + j)) = LinearMap.range (T ^ m) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [← add_assoc, pow_succ']
          change (T.comp (T ^ (m + j))).range = (T ^ m).range
          rw [LinearMap.range_comp, ih, ← LinearMap.range_comp]
          have h1 : T.comp (T ^ m) = T ^ (m + 1) := (pow_succ' T m).symm
          rw [h1]
          exact hsub_eq
      have hzero : LinearMap.range (T ^ (m + k)) = ⊥ := by
        rw [pow_add, hk, mul_zero]
        simp
      rw [← hstab k, hzero]
    · left
      exact lt_of_le_of_ne (Submodule.finrank_mono hle) heq
  have hdec : ∀ m : ℕ, Module.finrank F (LinearMap.range (T ^ m)) + m ≤ Module.finrank F V ∨
      LinearMap.range (T ^ m) = ⊥ := by
    intro m
    induction m with
    | zero =>
      left
      simp [Submodule.finrank_le]
    | succ m ih =>
      rcases ih with hle | hbot
      · rcases hchain m with hlt | hbot
        · left; omega
        · right
          have hsub : LinearMap.range (T ^ (m + 1)) ≤ LinearMap.range (T ^ m) := by
            rintro _ ⟨v, rfl⟩
            rw [pow_succ]; exact ⟨T v, rfl⟩
          exact le_bot_iff.mp (hsub.trans (le_of_eq hbot))
      · right
        have hsub : LinearMap.range (T ^ (m + 1)) ≤ LinearMap.range (T ^ m) := by
          rintro _ ⟨v, rfl⟩
          rw [pow_succ]; exact ⟨T v, rfl⟩
        exact le_bot_iff.mp (hsub.trans (le_of_eq hbot))
  rcases hdec (Module.finrank F V) with hle | hbot
  · have h0 : Module.finrank F (LinearMap.range (T ^ Module.finrank F V)) = 0 := by omega
    have hbot : LinearMap.range (T ^ Module.finrank F V) = ⊥ :=
      Submodule.finrank_eq_zero.mp h0
    ext v
    have hv : (T ^ Module.finrank F V) v ∈ (⊥ : Submodule F V) := hbot ▸ ⟨v, rfl⟩
    simpa using hv
  · ext v
    have hv : (T ^ Module.finrank F V) v ∈ (⊥ : Submodule F V) := hbot ▸ ⟨v, rfl⟩
    simpa using hv

lemma isNilpotent_iff_pow_finrank_eq_zero {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (T : V →ₗ[F] V) :
    IsNilpotent T ↔ T ^ Module.finrank F V = 0 :=
  ⟨pow_finrank_eq_zero_of_isNilpotent, fun h => ⟨Module.finrank F V, h⟩⟩

lemma isNilpotent_conj {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) (T : V →ₗ[F] V) :
    IsNilpotent (e.toLinearMap.comp (T.comp e.symm.toLinearMap)) ↔ IsNilpotent T := by
  have hpow : ∀ k : ℕ, (e.toLinearMap.comp (T.comp e.symm.toLinearMap)) ^ k =
      e.toLinearMap.comp ((T ^ k).comp e.symm.toLinearMap) := by
    intro k
    induction k with
    | zero =>
      ext w; simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext w; simp
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    ext v
    have hv := congrArg (fun f => e.symm (f (e v))) (hpow k ▸ hk)
    simpa using hv
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hpow k, hk]
    ext w; simp

lemma isNilpotent_quot_iff {V : Type*} [AddCommGroup V] [Module F V]
    (W : Submodule F V) (T : V →ₗ[F] V) (hW : ∀ x ∈ W, T x ∈ W) :
    IsNilpotent T ↔ IsNilpotent (T.restrict hW) ∧ IsNilpotent (W.mapQ W T (fun x hx => hW x hx)) := by
  set Tsub := T.restrict hW
  set Tquot := W.mapQ W T (fun x hx => hW x hx)
  have hpow_sub : ∀ k : ℕ, ∀ x : W, ((Tsub ^ k) x : V) = (T ^ k) x.1 := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ']
      change (Tsub ((Tsub ^ k) x) : V) = T ((T ^ k) x.1)
      rw [← ih x]
      rfl
  have hpow_quot : ∀ k : ℕ, ∀ v : V, (Tquot ^ k) (W.mkQ v) = W.mkQ ((T ^ k) v) := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [pow_succ', pow_succ']
      change Tquot ((Tquot ^ k) (W.mkQ v)) = W.mkQ (T ((T ^ k) v))
      rw [ih v]
      rfl
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨⟨k, ?_⟩, ⟨k, ?_⟩⟩
    · ext x
      rw [hpow_sub k x, hk]
      rfl
    · apply Submodule.linearMap_qext
      ext v
      change (Tquot ^ k) (W.mkQ v) = 0
      rw [hpow_quot k v, hk]
      simp
  · rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
    refine ⟨k1 + k2, ?_⟩
    ext v
    rw [pow_add]
    change (T ^ k1) ((T ^ k2) v) = 0
    have hmem : (T ^ k2) v ∈ W := by
      have h0 : W.mkQ ((T ^ k2) v) = 0 := by
        rw [← hpow_quot k2 v, hk2]
        rfl
      exact Submodule.Quotient.mk_eq_zero W |>.mp h0
    have hsub0 := congrArg (fun f => (f ⟨(T ^ k2) v, hmem⟩ : V)) hk1
    rw [hpow_sub k1 ⟨(T ^ k2) v, hmem⟩] at hsub0
    exact hsub0

/-! ### Companion Uniqueness Lemma (no determinants needed!) -/

def compOp {m : ℕ} [NeZero m] (a h : Fin m → F) : (Fin m → F) →ₗ[F] (Fin m → F) where
  toFun y i :=
    (if hi : i.1 + 1 < m then y ⟨i.1 + 1, hi⟩ else ∑ j : Fin m, a j * y j) - h i * y 0
  map_add' y₁ y₂ := by
    ext i
    simp only [Pi.add_apply]
    split_ifs
    · ring
    · simp only [mul_add, Finset.sum_add_distrib]; ring
  map_smul' c y := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · ring
    · have hsum : ∑ j : Fin m, a j * (c * y j) = ∑ j : Fin m, c * (a j * y j) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, ← Finset.mul_sum]
      ring

lemma compOp_eq_zero_at_y0 {m : ℕ} [NeZero m] (a h : Fin m → F) (y : Fin m → F) (hy0 : y 0 = 0) :
    compOp a h y = compOp a 0 y := by
  ext i
  simp [compOp, hy0]

lemma compOp_zero_pow_eLast {m : ℕ} [NeZero m] (a : Fin m → F) (k : ℕ) (hk : k < m) :
    let hm : 0 < m := NeZero.pos m
    let eLast : Fin m → F := Pi.single ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ 1
    (∀ i : Fin m, i.1 < m - 1 - k → ((compOp a 0 ^ k) eLast) i = 0) ∧
    ((compOp a 0 ^ k) eLast) ⟨m - 1 - k, by omega⟩ = 1 := by
  intro hm eLast
  induction k with
  | zero =>
    constructor
    · intro i hi
      simp only [pow_zero, Module.End.one_apply, eLast]
      rw [Pi.single_eq_of_ne]
      intro heq
      have := congrArg Fin.val heq
      dsimp at this
      omega
    · simp [eLast]
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih (by omega)
    constructor
    · intro i hi
      rw [pow_succ']
      change (if hlt : i.1 + 1 < m then ((compOp a 0 ^ k) eLast) ⟨i.1 + 1, hlt⟩
        else ∑ j, a j * ((compOp a 0 ^ k) eLast) j) - (0 : Fin m → F) i * ((compOp a 0 ^ k) eLast) 0 = 0
      have hlt : i.1 + 1 < m := by omega
      rw [dif_pos hlt, Pi.zero_apply, zero_mul, sub_zero]
      exact ih0 ⟨i.1 + 1, hlt⟩ (by dsimp; omega)
    · rw [pow_succ']
      change (if hlt : (m - 1 - (k + 1)) + 1 < m then ((compOp a 0 ^ k) eLast) ⟨(m - 1 - (k + 1)) + 1, hlt⟩
        else ∑ j, a j * ((compOp a 0 ^ k) eLast) j) - (0 : Fin m → F) ⟨m - 1 - (k + 1), by omega⟩ * ((compOp a 0 ^ k) eLast) 0 = 1
      have hlt : m - 1 - (k + 1) + 1 < m := by omega
      rw [dif_pos hlt, Pi.zero_apply, zero_mul, sub_zero]
      have heq : (⟨m - 1 - (k + 1) + 1, hlt⟩ : Fin m) = ⟨m - 1 - k, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [heq]
      exact ih1

lemma existsUnique_isNilpotent_compOp {m : ℕ} [NeZero m] (a : Fin m → F) :
    ∃! h : Fin m → F, IsNilpotent (compOp a h) := by
  have hm : 0 < m := NeZero.pos m
  let eLast : Fin m → F := Pi.single ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ 1
  let q : Fin m → (Fin m → F) := fun j => (compOp a 0 ^ (m - 1 - j.1)) eLast
  let h₀ : Fin m → F := compOp a 0 (q ⟨0, hm⟩)
  have hq0_zero : ∀ j : Fin m, 0 < j.1 → q j ⟨0, hm⟩ = 0 := by
    intro j hj
    exact (compOp_zero_pow_eLast a (m - 1 - j.1) (by omega)).1 ⟨0, hm⟩ (by dsimp; omega)
  have hq0_one : q ⟨0, hm⟩ ⟨0, hm⟩ = 1 := by
    have h := (compOp_zero_pow_eLast a (m - 1) (by omega)).2
    have hidx : (⟨m - 1 - (m - 1), by omega⟩ : Fin m) = ⟨0, hm⟩ := by apply Fin.ext; dsimp; omega
    rw [hidx] at h
    simpa [q] using h
  have hstep : ∀ (h : Fin m → F) (j : Fin m) (hj : 0 < j.1),
      compOp a h (q j) = q ⟨j.1 - 1, by omega⟩ := by
    intro h j hj
    have hy0 : q j 0 = 0 := by
      have : (0 : Fin m) = ⟨0, hm⟩ := by apply Fin.ext; rfl
      rw [this]; exact hq0_zero j hj
    rw [compOp_eq_zero_at_y0 a h (q j) hy0]
    simp only [q]
    have hexp : m - 1 - (j.1 - 1) = (m - 1 - j.1) + 1 := by omega
    rw [hexp, pow_succ']
    rfl
  have hpow_q : ∀ (h : Fin m → F) (k : ℕ) (hk : k < m),
      (compOp a h ^ k) eLast = q ⟨m - 1 - k, by omega⟩ := by
    intro h k hk
    induction k with
    | zero =>
      simp [q]
    | succ k ih =>
      rw [pow_succ']
      change compOp a h ((compOp a h ^ k) eLast) = _
      rw [ih (by omega), hstep h ⟨m - 1 - k, by omega⟩ (by dsimp; omega)]
      congr 1
  have hq_span : ∀ y : Fin m → F, y ∈ Submodule.span F (Set.range q) := by
    have hcoord : ∀ j : Fin m,
        (∀ i : Fin m, i.1 < j.1 → q j i = 0) ∧ q j j = 1 := by
      intro j
      have h := compOp_zero_pow_eLast a (m - 1 - j.1) (by omega)
      constructor
      · intro i hi
        exact h.1 i (by omega)
      · have heq : (⟨m - 1 - (m - 1 - j.1), by omega⟩ : Fin m) = j := by
          apply Fin.ext; dsimp; omega
        simpa [q, heq] using h.2
    have haux : ∀ k : ℕ, ∀ y : Fin m → F, (∀ i : Fin m, i.1 < k → y i = 0) →
        y ∈ Submodule.span F (Set.range q) := by
      intro k
      have hk_ind : ∀ d : ℕ, ∀ y : Fin m → F, (∀ i : Fin m, i.1 < m - d → y i = 0) →
          y ∈ Submodule.span F (Set.range q) := by
        intro d
        induction d with
        | zero =>
          intro y hy
          have hy0 : y = 0 := by
            ext i; exact hy i (by omega)
          rw [hy0]; exact Submodule.zero_mem _
        | succ d ih =>
          intro y hy
          by_cases hd : m ≤ d
          · exact ih y fun i hi => hy i (by omega)
          · let idx : Fin m := ⟨m - (d + 1), by omega⟩
            let y' : Fin m → F := y - (y idx) • q idx
            have hy' : ∀ i : Fin m, i.1 < m - d → y' i = 0 := by
              intro i hi
              by_cases hilt : i.1 < m - (d + 1)
              · simp [y', hy i hilt, (hcoord idx).1 i hilt]
              · have heq : i = idx := by apply Fin.ext; dsimp [idx]; omega
                subst heq
                simp [y', (hcoord idx).2]
            have hmem' : y' ∈ Submodule.span F (Set.range q) := ih y' hy'
            have hmemq : (y idx) • q idx ∈ Submodule.span F (Set.range q) :=
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
            have hsum : y = y' + (y idx) • q idx := by simp [y']
            rw [hsum]
            exact Submodule.add_mem _ hmem' hmemq
      intro y hy
      by_cases hkm : k ≤ m
      · exact hk_ind (m - k) y (fun i hi => hy i (by omega))
      · exact hk_ind 0 y (fun i hi => hy i (by omega))
    intro y
    exact haux 0 y (fun i hi => by omega)
  refine ⟨h₀, ?_, ?_⟩
  · -- Existence: (compOp a h₀)^m = 0
    refine ⟨m, ?_⟩
    have hkill_q : ∀ j : Fin m, (compOp a h₀ ^ (j.1 + 1)) (q j) = 0 := by
      intro j
      obtain ⟨jval, hjlt⟩ := j
      induction jval with
      | zero =>
        simp only [zero_add, pow_one]
        have h0eq : (0 : Fin m) = ⟨0, hm⟩ := by apply Fin.ext; rfl
        ext i
        simp only [compOp, LinearMap.coe_mk, AddHom.coe_mk, h0eq, hq0_one, mul_one, Pi.zero_apply]
        have hh0 : h₀ i = (if hi : i.1 + 1 < m then q ⟨0, hm⟩ ⟨i.1 + 1, hi⟩
            else ∑ k : Fin m, a k * q ⟨0, hm⟩ k) := by
          simp [h₀, compOp]
        rw [hh0, sub_self]
      | succ jval ih =>
        rw [pow_succ]
        change (compOp a h₀ ^ (jval + 1)) (compOp a h₀ (q ⟨jval + 1, hjlt⟩)) = 0
        rw [hstep h₀ ⟨jval + 1, hjlt⟩ (Nat.succ_pos jval)]
        simpa using ih (by omega)
    apply LinearMap.ext
    intro y
    have hy_mem : y ∈ Submodule.span F (Set.range q) := hq_span y
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy_mem
    · rintro _ ⟨j, rfl⟩
      have hexp : m = (m - (j.1 + 1)) + (j.1 + 1) := by omega
      rw [show compOp a h₀ ^ m = compOp a h₀ ^ ((m - (j.1 + 1)) + (j.1 + 1)) from
        congrArg (compOp a h₀ ^ ·) hexp, pow_add]
      change (compOp a h₀ ^ (m - (j.1 + 1))) ((compOp a h₀ ^ (j.1 + 1)) (q j)) = 0
      rw [hkill_q j, map_zero]
    · simp
    · intro x₁ x₂ _ _ hx₁ hx₂
      simp [map_add, hx₁, hx₂]
    · intro c x _ hx
      simp [map_smul, hx]
  · -- Uniqueness
    intro h' hh'
    have hpowm : compOp a h' ^ m = 0 := by
      have h := pow_finrank_eq_zero_of_isNilpotent hh'
      simpa [Module.finrank_pi_fintype] using h
    have hm1 : compOp a h' (q ⟨0, hm⟩) = 0 := by
      have h1 := hpow_q h' (m - 1) (by omega)
      have hidx : (⟨m - 1 - (m - 1), by omega⟩ : Fin m) = ⟨0, hm⟩ := by apply Fin.ext; dsimp; omega
      rw [hidx] at h1
      rw [← h1]
      have hexp : m - 1 + 1 = m := by omega
      have hpowm' : compOp a h' ^ (m - 1 + 1) = 0 := by rw [hexp]; exact hpowm
      rw [pow_succ'] at hpowm'
      exact congrArg (fun f => f eLast) hpowm'
    ext i
    have hi := congrFun hm1 i
    have h0eq : (0 : Fin m) = ⟨0, hm⟩ := by apply Fin.ext; rfl
    simp only [compOp, LinearMap.coe_mk, AddHom.coe_mk, h0eq, hq0_one, mul_one, Pi.zero_apply] at hi
    have hh0 : h₀ i = (if hi : i.1 + 1 < m then q ⟨0, hm⟩ ⟨i.1 + 1, hi⟩
        else ∑ k : Fin m, a k * q ⟨0, hm⟩ k) := by
      simp [h₀, compOp]
    rw [hh0]
    exact (sub_eq_zero.mp hi).symm

/-! ### Key Nilpotent-Extension Count Equality -/

def borderMap {H' : Type*} [AddCommGroup H'] [Module F H']
    (A : H' →ₗ[F] H') (φ : H' →ₗ[F] F) (u : H') (d : F) :
    (H' × F) →ₗ[F] (H' × F) where
  toFun p := (A p.1 + p.2 • u, φ p.1 + p.2 * d)
  map_add' p₁ p₂ := by
    ext
    · simp [map_add, add_smul]; abel
    · simp [map_add, add_mul]; ring
  map_smul' c p := by
    ext
    · simp [map_smul, smul_add, mul_smul]
    · simp [map_smul, mul_add, mul_assoc]

def rankOneMap {H' : Type*} [AddCommGroup H'] [Module F H']
    (A : H' →ₗ[F] H') (φ : H' →ₗ[F] F) (h₀ : H') : H' →ₗ[F] H' where
  toFun h := A h - φ h • h₀
  map_add' h₁ h₂ := by simp [map_add, add_smul]; abel
  map_smul' c h := by simp [map_smul, smul_sub, mul_smul]

lemma card_nilpotent_border_eq_rankOne [Fintype F] [DecidableEq F]
    {H' : Type*} [AddCommGroup H'] [Module F H'] [Fintype H'] [DecidableEq H']
    (A : H' →ₗ[F] H') (φ : H' →ₗ[F] F) :
    (Finset.univ.filter (fun p : H' × F => IsNilpotent (borderMap A φ p.1 p.2))).card =
    (Finset.univ.filter (fun h₀ : H' => IsNilpotent (rankOneMap A φ h₀))).card := by
  classical
  by_cases hφ : φ = 0
  · subst hφ
    have hT : ∀ h₀ : H', rankOneMap A 0 h₀ = A := fun h₀ => by
      ext h; simp [rankOneMap]
    have hM : ∀ p : H' × F, IsNilpotent (borderMap A 0 p.1 p.2) ↔ IsNilpotent A ∧ p.2 = 0 := by
      intro p
      have hpow : ∀ k : ℕ, ∀ x : H' × F,
          ((borderMap A 0 p.1 p.2 ^ k) x).2 = p.2 ^ k * x.2 := by
        intro k
        induction k with
        | zero => intro x; simp
        | succ k ih =>
          intro x
          rw [pow_succ']
          change (0 : H' →ₗ[F] F) _ + ((borderMap A 0 p.1 p.2 ^ k) x).2 * p.2 = _
          rw [ih x]; simp [pow_succ]; ring
      constructor
      · intro hnil
        obtain ⟨k, hk⟩ := hnil
        have hd0 : p.2 = 0 := by
          have h1 := congrArg (fun f => (f (0, 1)).2) hk
          rw [hpow k (0, 1)] at h1
          simp only [mul_one, LinearMap.zero_apply, Prod.snd_zero] at h1
          exact eq_zero_of_pow_eq_zero h1
        refine ⟨⟨k, ?_⟩, hd0⟩
        have hpow1 : ∀ m : ℕ, ∀ h : H', (borderMap A 0 p.1 0 ^ m) (h, 0) = ((A ^ m) h, 0) := by
          intro m
          induction m with
          | zero => intro h; rfl
          | succ m ih =>
            intro h
            rw [pow_succ', pow_succ']
            change borderMap A 0 p.1 0 ((borderMap A 0 p.1 0 ^ m) (h, 0)) = (A ((A ^ m) h), 0)
            rw [ih h]
            simp [borderMap]
        ext h
        have h1 := congrArg (fun f => (f (h, 0)).1) (hd0 ▸ hk)
        rw [hpow1 k h] at h1
        exact h1
      · rintro ⟨⟨k, hk⟩, hd0⟩
        rw [hd0]
        refine ⟨k + 1, ?_⟩
        have hpow1 : ∀ m : ℕ, ∀ h : H', (borderMap A 0 p.1 0 ^ m) (h, 0) = ((A ^ m) h, 0) := by
          intro m
          induction m with
          | zero => intro h; rfl
          | succ m ih =>
            intro h
            rw [pow_succ', pow_succ']
            change borderMap A 0 p.1 0 ((borderMap A 0 p.1 0 ^ m) (h, 0)) = (A ((A ^ m) h), 0)
            rw [ih h]
            simp [borderMap]
        apply LinearMap.ext
        intro x
        apply Prod.ext
        · rw [pow_succ]
          change ((borderMap A 0 p.1 0 ^ k) (borderMap A 0 p.1 0 x)).1 = 0
          have hfst : borderMap A 0 p.1 0 x = (A x.1 + x.2 • p.1, 0) := by simp [borderMap]
          rw [hfst, hpow1 k, hk]
          simp
        · have h2 := hpow (k + 1) x
          rw [hd0, zero_pow (Nat.succ_ne_zero k), zero_mul] at h2
          exact h2
    simp_rw [hT, hM]
    by_cases hA : IsNilpotent A
    · simp only [hA, true_and, Finset.filter_true]
      have hbij : (Finset.univ.filter (fun p : H' × F => p.2 = 0)).card =
          (Finset.univ : Finset H').card := by
        refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ heq => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            exact Prod.ext heq (hp₁.trans hp₂.symm))
          (fun h _ => ⟨(h, 0), by simp, rfl⟩)
      exact hbij
    · simp [hA]
  · -- Case φ ≠ 0: quotient by the unobservable subspace W₀ = ⨅ j, ker (φ ∘ A^j)
    let W₀ : Submodule F H' := ⨅ j : ℕ, LinearMap.ker (φ.comp (A ^ j))
    have hW₀_inv : ∀ x ∈ W₀, A x ∈ W₀ := by
      intro x hx
      rw [Submodule.mem_iInf] at hx ⊢
      intro j
      have h := hx (j + 1)
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, pow_succ] at h ⊢
      exact h
    have hW₀_ker : ∀ x ∈ W₀, φ x = 0 := by
      intro x hx
      rw [Submodule.mem_iInf] at hx
      simpa using hx 0
    -- Induced maps on Q = H' ⧸ W₀
    let Q := H' ⧸ W₀
    let _ : Fintype W₀ := Fintype.ofFinite W₀
    let _ : Fintype Q := Fintype.ofFinite Q
    let Abar : Q →ₗ[F] Q := W₀.mapQ W₀ A (fun x hx => hW₀_inv x hx)
    let φbar : Q →ₗ[F] F := W₀.liftQ φ (fun x hx => hW₀_ker x hx)
    have hAbar_mk : ∀ x : H', Abar (W₀.mkQ x) = W₀.mkQ (A x) := fun _ => rfl
    have hφbar_mk : ∀ x : H', φbar (W₀.mkQ x) = φ x := fun _ => rfl
    have hAbar_pow : ∀ j : ℕ, ∀ x : H', (Abar ^ j) (W₀.mkQ x) = W₀.mkQ ((A ^ j) x) := by
      intro j
      induction j with
      | zero => intro x; rfl
      | succ j ih =>
        intro x
        rw [pow_succ', pow_succ']
        change Abar ((Abar ^ j) (W₀.mkQ x)) = W₀.mkQ (A ((A ^ j) x))
        rw [ih x]; rfl
    -- Q is observable: (∀ j, φbar (Abar^j q) = 0) → q = 0
    have hobs_inj : ∀ q : Q, (∀ j : ℕ, φbar ((Abar ^ j) q) = 0) → q = 0 := by
      intro q hq
      obtain ⟨x, rfl⟩ := W₀.mkQ_surjective q
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rw [Submodule.mem_iInf]
      intro j
      have hj := hq j
      rw [hAbar_pow j x, hφbar_mk] at hj
      exact hj
    -- k = finrank F Q > 0 since φ ≠ 0
    set k : ℕ := Module.finrank F Q
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have hsub : Subsingleton Q := Module.finrank_zero_iff.mp hk0
      apply hφ
      ext x
      have hx0 : W₀.mkQ x = 0 := Subsingleton.elim _ _
      have hxW : x ∈ W₀ := (Submodule.Quotient.mk_eq_zero W₀).mp hx0
      exact hW₀_ker x hxW
    have : NeZero k := ⟨Nat.ne_of_gt hk_pos⟩
    -- Observability map Q →ₗ[F] (Fin k → F) is an isomorphism
    let obsMap : Q →ₗ[F] (Fin k → F) :=
      { toFun := fun q j => φbar ((Abar ^ j.1) q)
        map_add' := fun q₁ q₂ => by ext j; simp
        map_smul' := fun c q => by ext j; simp }
    have hobs_ker : LinearMap.ker obsMap = ⊥ := by
      let K : ℕ → Submodule F Q := fun m => ⨅ (j : ℕ) (_ : j < m), LinearMap.ker (φbar.comp (Abar ^ j))
      have hK_anti : ∀ m : ℕ, K (m + 1) ≤ K m := fun m q hq => by
        simp only [K, Submodule.mem_iInf] at hq ⊢
        intro j hj; exact hq j (by omega)
      have hK_stab : ∀ m : ℕ, K (m + 1) = K m → K m = ⊥ := by
        intro m hm
        have hinv : ∀ q ∈ K m, Abar q ∈ K m := by
          intro q hq
          have hq' : q ∈ K (m + 1) := hm.symm ▸ hq
          simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at hq' ⊢
          intro j hj
          have h := hq' (j + 1) (by omega)
          rwa [pow_succ] at h
        have hall : ∀ q ∈ K m, ∀ j : ℕ, φbar ((Abar ^ j) q) = 0 := by
          intro q hq j
          induction j generalizing q with
          | zero =>
            by_cases hm0 : m = 0
            · have hq0 : q ∈ K 0 := by simp [K]
              have hq1 : q ∈ K 1 := (hm0 ▸ hm).symm ▸ hq0
              simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at hq1
              exact hq1 0 Nat.zero_lt_one
            · simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at hq
              exact hq 0 (by omega)
          | succ j ih =>
            rw [pow_succ]
            exact ih (Abar q) (hinv q hq)
        rw [eq_bot_iff]
        intro q hq
        exact hobs_inj q (hall q hq)
      have hK_fin : ∀ m : ℕ, Module.finrank F (K m) + m ≤ k ∨ K m = ⊥ := by
        intro m
        induction m with
        | zero =>
          left
          simpa [k] using Submodule.finrank_le (K 0)
        | succ m ih =>
          rcases ih with hle | hbot
          · by_cases heq : Module.finrank F (K (m + 1)) = Module.finrank F (K m)
            · right
              have hEq : K (m + 1) = K m := Submodule.eq_of_le_of_finrank_eq (hK_anti m) heq
              rw [hEq]
              exact hK_stab m hEq
            · left
              have hlt : Module.finrank F (K (m + 1)) < Module.finrank F (K m) :=
                lt_of_le_of_ne (Submodule.finrank_mono (hK_anti m)) heq
              omega
          · right
            exact le_bot_iff.mp ((hK_anti m).trans (le_of_eq hbot))
      have hKk_bot : K k = ⊥ := by
        rcases hK_fin k with hle | hbot
        · exact Submodule.finrank_eq_zero.mp (by omega)
        · exact hbot
      rw [eq_bot_iff]
      intro q hq
      have hqK : q ∈ K k := by
        simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
        intro j hj
        have h := congrFun hq ⟨j, hj⟩
        simpa [obsMap] using h
      exact hKk_bot ▸ hqK
    have hobs_bij : Function.Bijective obsMap := by
      have hinj : Function.Injective obsMap := LinearMap.ker_eq_bot.mp hobs_ker
      have hsurj : Function.Surjective obsMap :=
        LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by simp [k, Module.finrank_pi_fintype]) |>.mp hinj
      exact ⟨hinj, hsurj⟩
    let eQ : Q ≃ₗ[F] (Fin k → F) := LinearEquiv.ofBijective obsMap hobs_bij
    -- Express Abar and φbar in coordinates via eQ
    let a : Fin k → F := fun j => φbar ((Abar ^ k) (eQ.symm (Pi.single j 1)))
    have hφ_coord : ∀ y : Fin k → F, φbar (eQ.symm y) = y ⟨0, hk_pos⟩ := by
      intro y
      have h := congrFun (eQ.apply_symm_apply y) ⟨0, hk_pos⟩
      change φbar ((Abar ^ (0 : ℕ)) (eQ.symm y)) = y ⟨0, hk_pos⟩ at h
      simpa [pow_zero] using h
    have hA_coord : ∀ y : Fin k → F, eQ (Abar (eQ.symm y)) = compOp a 0 y := by
      intro y
      ext i
      by_cases hi : i.1 + 1 < k
      · simp only [eQ, LinearEquiv.ofBijective_apply, obsMap, LinearMap.coe_mk, AddHom.coe_mk,
          compOp, dif_pos hi, Pi.zero_apply, zero_mul, sub_zero]
        have h := congrFun (eQ.apply_symm_apply y) ⟨i.1 + 1, hi⟩
        change φbar ((Abar ^ (i.1 + 1)) (eQ.symm y)) = y ⟨i.1 + 1, hi⟩ at h
        rw [pow_succ] at h
        exact h
      · have hik : i.1 = k - 1 := by omega
        simp only [eQ, LinearEquiv.ofBijective_apply, obsMap, LinearMap.coe_mk, AddHom.coe_mk,
          compOp, dif_neg hi, Pi.zero_apply, zero_mul, sub_zero]
        have hy_decomp : y = ∑ j : Fin k, y j • Pi.single j (1 : F) := by
          ext l; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hy_decomp]
        rw [map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, map_smul, map_smul, smul_eq_mul, mul_comm]
        congr 1
        have hexp : i.1 + 1 = k := by omega
        show φbar ((Abar ^ i.1) (Abar (eQ.symm (Pi.single j 1)))) = φbar ((Abar ^ k) (eQ.symm (Pi.single j 1)))
        rw [← Module.End.mul_apply, ← pow_succ, hexp]
    -- Count nilpotent rankOneMap Abar φbar q₀ on Q: equals 1!
    have hcard_Q_rankOne :
        (Finset.univ.filter (fun q₀ : Q => IsNilpotent (rankOneMap Abar φbar q₀))).card = 1 := by
      have hiff : ∀ q₀ : Q,
          IsNilpotent (rankOneMap Abar φbar q₀) ↔ IsNilpotent (compOp a (eQ q₀)) := by
        intro q₀
        rw [← isNilpotent_conj eQ (rankOneMap Abar φbar q₀)]
        have heq : eQ.toLinearMap.comp ((rankOneMap Abar φbar q₀).comp eQ.symm.toLinearMap) =
            compOp a (eQ q₀) := by
          apply LinearMap.ext
          intro y
          ext i
          rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
            rankOneMap, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul]
          have h1 := congrFun (hA_coord y) i
          simp only [compOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_mul, sub_zero] at h1 ⊢
          rw [h1, hφ_coord y]
          have h0eq : (0 : Fin k) = ⟨0, hk_pos⟩ := by apply Fin.ext; rfl
          rw [h0eq, mul_comm]
        rw [heq]
      obtain ⟨hStar, hhStar, huniq⟩ := existsUnique_isNilpotent_compOp a
      have hset : Finset.univ.filter (fun q₀ : Q => IsNilpotent (rankOneMap Abar φbar q₀)) =
          {eQ.symm hStar} := by
        ext q₀
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hiff]
        constructor
        · intro h
          have heq := huniq (eQ q₀) h
          exact (eQ.eq_symm_apply).mpr heq
        · rintro rfl
          simpa using hhStar
      rw [hset, Finset.card_singleton]
    -- Count nilpotent borderMap Abar φbar u d on Q × F: also equals 1!
    have hcard_Q_border :
        (Finset.univ.filter (fun p : Q × F => IsNilpotent (borderMap Abar φbar p.1 p.2))).card = 1 := by
      let eQF : (Q × F) ≃ₗ[F] (Fin (k + 1) → F) :=
        { toFun := fun p => Fin.cons p.2 (eQ p.1)
          invFun := fun y => (eQ.symm (Fin.tail y), y 0)
          map_add' := fun p₁ p₂ => by
            ext i; cases i using Fin.cases <;> simp
          map_smul' := fun c p => by
            ext i; cases i using Fin.cases <;> simp
          left_inv := fun p => by
            ext <;> simp
          right_inv := fun y => by
            ext i; cases i using Fin.cases <;> simp [Fin.tail] }
      let a' : Fin (k + 1) → F := Fin.cons 0 a
      have hiff : ∀ p : Q × F,
          IsNilpotent (borderMap Abar φbar p.1 p.2) ↔
            IsNilpotent (compOp a' (Fin.cons (-p.2) (-eQ p.1))) := by
        intro p
        rw [← isNilpotent_conj eQF (borderMap Abar φbar p.1 p.2)]
        have heq : eQF.toLinearMap.comp ((borderMap Abar φbar p.1 p.2).comp eQF.symm.toLinearMap) =
            compOp a' (Fin.cons (-p.2) (-eQ p.1)) := by
          apply LinearMap.ext
          intro y
          ext i
          cases i using Fin.cases with
          | zero =>
            change φbar (eQ.symm (Fin.tail y)) + y 0 * p.2 =
              compOp a' (Fin.cons (-p.2) (-eQ p.1)) y 0
            simp only [compOp, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero, zero_add,
              Nat.lt_add_left_iff_pos, hk_pos, ↓reduceDIte, Fin.cons_zero, neg_mul, sub_neg_eq_add]
            rw [hφ_coord (Fin.tail y), mul_comm]
            rfl
          | succ j =>
            change eQ (Abar (eQ.symm (Fin.tail y)) + y 0 • p.1) j =
              compOp a' (Fin.cons (-p.2) (-eQ p.1)) y j.succ
            rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h1 := congrFun (hA_coord (Fin.tail y)) j
            simp only [compOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_mul, sub_zero] at h1
            rw [h1]
            simp only [compOp, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ, Pi.neg_apply,
              neg_mul, sub_neg_eq_add]
            by_cases hj : j.1 + 1 < k
            · have hj' : (j.succ).1 + 1 < k + 1 := by simp; omega
              rw [dif_pos hj, dif_pos hj']
              congr 1
              ring
            · have hj' : ¬ (j.succ).1 + 1 < k + 1 := by simp; omega
              rw [dif_neg hj, dif_neg hj']
              congr 1
              · rw [Fin.sum_univ_succ]
                simp [a', Fin.tail]
              · ring
        rw [heq]
      obtain ⟨hStar, hhStar, huniq⟩ := existsUnique_isNilpotent_compOp a'
      let pStar : Q × F := (eQ.symm (-(Fin.tail hStar)), -(hStar 0))
      have hset : Finset.univ.filter (fun p : Q × F => IsNilpotent (borderMap Abar φbar p.1 p.2)) =
          {pStar} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hiff]
        constructor
        · intro h
          have heq := huniq (Fin.cons (-p.2) (-eQ p.1)) h
          have h0 : -p.2 = hStar 0 := by simpa using congrFun heq 0
          have htl : -eQ p.1 = Fin.tail hStar := by
            ext j; simpa [Fin.tail] using congrFun heq j.succ
          apply Prod.ext
          · apply eQ.injective
            simp only [pStar, LinearEquiv.apply_symm_apply]
            exact neg_eq_iff_eq_neg.mp htl
          · simp only [pStar]
            exact neg_eq_iff_eq_neg.mp h0
        · rintro rfl
          have hcons : Fin.cons (-pStar.2) (-eQ pStar.1) = hStar := by
            ext i
            cases i using Fin.cases <;> simp [pStar, Fin.tail]
          rw [hcons]
          exact hhStar
      rw [hset, Finset.card_singleton]
    -- Lift both counts from Q back to H' via fibers of W₀.mkQ (each fiber has size card W₀)
    have hT_iff : ∀ h₀ : H',
        IsNilpotent (rankOneMap A φ h₀) ↔
          IsNilpotent (A.restrict hW₀_inv) ∧ IsNilpotent (rankOneMap Abar φbar (W₀.mkQ h₀)) := by
      intro h₀
      have hW₀_T : ∀ x ∈ W₀, rankOneMap A φ h₀ x ∈ W₀ := fun x hx => by
        simp [rankOneMap, hW₀_ker x hx, hW₀_inv x hx]
      rw [isNilpotent_quot_iff W₀ (rankOneMap A φ h₀) hW₀_T]
      have hsub_eq : (rankOneMap A φ h₀).restrict hW₀_T = A.restrict hW₀_inv := by
        ext ⟨x, hx⟩
        simp [rankOneMap, hW₀_ker x hx]
      have hq_eq : W₀.mapQ W₀ (rankOneMap A φ h₀) (fun x hx => hW₀_T x hx) =
          rankOneMap Abar φbar (W₀.mkQ h₀) := by
        apply LinearMap.ext
        intro q
        obtain ⟨x, rfl⟩ := W₀.mkQ_surjective q
        change W₀.mkQ (A x - φ x • h₀) = W₀.mkQ (A x) - φ x • W₀.mkQ h₀
        simp [map_sub, map_smul]
      rw [hsub_eq, hq_eq]
    have hM_iff : ∀ p : H' × F,
        IsNilpotent (borderMap A φ p.1 p.2) ↔
          IsNilpotent (A.restrict hW₀_inv) ∧ IsNilpotent (borderMap Abar φbar (W₀.mkQ p.1) p.2) := by
      intro p
      let W₁ : Submodule F (H' × F) :=
        W₀.comap (LinearMap.fst F H' F) ⊓ LinearMap.ker (LinearMap.snd F H' F)
      have hW₁_mem : ∀ x : H' × F, x ∈ W₁ ↔ x.1 ∈ W₀ ∧ x.2 = 0 := fun _ => Iff.rfl
      have hW₁_M : ∀ x ∈ W₁, borderMap A φ p.1 p.2 x ∈ W₁ := by
        rintro ⟨x, t⟩ ⟨hx, ht⟩
        have ht0 : t = 0 := ht
        subst ht0
        exact ⟨by simpa [borderMap] using hW₀_inv x hx, by simpa [borderMap] using hW₀_ker x hx⟩
      rw [isNilpotent_quot_iff W₁ (borderMap A φ p.1 p.2) hW₁_M]
      let eSub : W₀ ≃ₗ[F] W₁ :=
        { toFun := fun x => ⟨(x.1, 0), x.2, rfl⟩
          invFun := fun y => ⟨y.1.1, y.2.1⟩
          map_add' := fun _ _ => by ext <;> simp
          map_smul' := fun _ _ => by ext <;> simp
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨_, t⟩, _, ht⟩ => by
            have ht0 : t = 0 := ht; subst ht0; rfl }
      have hsub_nil : IsNilpotent ((borderMap A φ p.1 p.2).restrict hW₁_M) ↔
          IsNilpotent (A.restrict hW₀_inv) := by
        rw [← isNilpotent_conj eSub (A.restrict hW₀_inv)]
        refine iff_of_eq (congrArg IsNilpotent ?_)
        apply LinearMap.ext
        rintro ⟨⟨x, t⟩, hx, ht⟩
        have ht0 : t = 0 := ht
        subst ht0
        apply Subtype.ext
        apply Prod.ext
        · simp [eSub, borderMap]
        · simp [eSub, borderMap, hW₀_ker x hx]
      let eQuot : ((H' × F) ⧸ W₁) ≃ₗ[F] (Q × F) :=
        { toFun := W₁.liftQ (LinearMap.prodMap W₀.mkQ LinearMap.id) (by
            rintro ⟨x, t⟩ ⟨hx, ht⟩
            have ht0 : t = 0 := ht; subst ht0
            apply Prod.ext
            · exact (Submodule.Quotient.mk_eq_zero W₀).mpr hx
            · rfl)
          invFun := fun qf =>
            W₁.mkQ (Quotient.out qf.1, qf.2)
          map_add' := map_add _
          map_smul' := map_smul _
          left_inv := fun z => by
            obtain ⟨⟨x, t⟩, rfl⟩ := W₁.mkQ_surjective z
            change W₁.mkQ (Quotient.out (W₀.mkQ x), t) = W₁.mkQ (x, t)
            simp only [Submodule.mkQ_apply]
            rw [Submodule.Quotient.eq]
            refine ⟨?_, by simp⟩
            have hq : W₀.mkQ (Quotient.out (W₀.mkQ x)) = W₀.mkQ x := Quotient.out_eq _
            exact (Submodule.Quotient.eq W₀).mp hq
          right_inv := fun ⟨q, t⟩ => by
            apply Prod.ext
            · exact Quotient.out_eq q
            · rfl }
      have hq_nil : IsNilpotent (W₁.mapQ W₁ (borderMap A φ p.1 p.2) (fun x hx => hW₁_M x hx)) ↔
          IsNilpotent (borderMap Abar φbar (W₀.mkQ p.1) p.2) := by
        rw [← isNilpotent_conj eQuot]
        refine iff_of_eq (congrArg IsNilpotent ?_)
        apply LinearMap.ext
        rintro ⟨q, t⟩
        obtain ⟨x, rfl⟩ := W₀.mkQ_surjective q
        have hinv : eQuot.symm (W₀.mkQ x, t) = W₁.mkQ (x, t) := by
          apply eQuot.injective
          rw [eQuot.apply_symm_apply]
          rfl
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hinv]
        change eQuot (W₁.mkQ (borderMap A φ p.1 p.2 (x, t))) = borderMap Abar φbar (W₀.mkQ p.1) p.2 (W₀.mkQ x, t)
        apply Prod.ext
        · simp only [eQuot, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            Submodule.liftQ_apply, LinearMap.prodMap_apply, borderMap, map_add, map_smul,
            hAbar_mk, hφbar_mk]
          rfl
        · simp only [eQuot, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            Submodule.liftQ_apply, LinearMap.prodMap_apply, borderMap, map_add, map_smul,
            hAbar_mk, hφbar_mk]
          rfl
      rw [hsub_nil, hq_nil]
    by_cases hsub : IsNilpotent (A.restrict hW₀_inv)
    · -- Both counts equal Fintype.card W₀ * 1!
      have hfib_card : ∀ q : Q, (Finset.univ.filter (fun x : H' => W₀.mkQ x = q)).card =
          Fintype.card W₀ := by
        intro q
        obtain ⟨x₀, rfl⟩ := W₀.mkQ_surjective q
        refine Finset.card_bij
          (fun x hx => (⟨x - x₀, (Submodule.Quotient.eq W₀).mp (Finset.mem_filter.mp hx).2⟩ : W₀))
          (fun _ _ => Finset.mem_univ _)
          (fun x₁ _ x₂ _ heq => by
            have := congrArg Subtype.val heq
            dsimp at this; exact sub_left_injective this)
          (fun w _ => ⟨w.1 + x₀, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add]
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W₀).mpr w.2, zero_add],
            by apply Subtype.ext; simp⟩)
      have hL : (Finset.univ.filter (fun p : H' × F => IsNilpotent (borderMap A φ p.1 p.2))).card =
          Fintype.card W₀ := by
        have hfilt : Finset.univ.filter (fun p : H' × F => IsNilpotent (borderMap A φ p.1 p.2)) =
            Finset.univ.filter (fun p : H' × F => IsNilpotent (borderMap Abar φbar (W₀.mkQ p.1) p.2)) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hM_iff, hsub]
        rw [hfilt]
        obtain ⟨p0, hp0⟩ := Finset.card_eq_one.mp hcard_Q_border
        have hpred : ∀ p : H' × F, IsNilpotent (borderMap Abar φbar (W₀.mkQ p.1) p.2) ↔
            W₀.mkQ p.1 = p0.1 ∧ p.2 = p0.2 := by
          intro p
          have hmem : (W₀.mkQ p.1, p.2) ∈ Finset.univ.filter
              (fun q : Q × F => IsNilpotent (borderMap Abar φbar q.1 q.2)) ↔
              (W₀.mkQ p.1, p.2) = p0 := by
            rw [hp0, Finset.mem_singleton]
          simpa [Prod.ext_iff] using hmem
        have hbij : (Finset.univ.filter (fun p : H' × F => IsNilpotent (borderMap Abar φbar (W₀.mkQ p.1) p.2))).card =
            (Finset.univ.filter (fun x : H' => W₀.mkQ x = p0.1)).card := by
          refine Finset.card_bij (fun p _ => p.1)
            (fun p hp => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpred] at hp ⊢
              exact hp.1)
            (fun p₁ hp₁ p₂ hp₂ heq => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpred] at hp₁ hp₂
              exact Prod.ext heq (hp₁.2.trans hp₂.2.symm))
            (fun x hx => ⟨(x, p0.2), by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact (hpred (x, p0.2)).mpr ⟨hx, rfl⟩, rfl⟩)
        rw [hbij, hfib_card]
      have hR : (Finset.univ.filter (fun h₀ : H' => IsNilpotent (rankOneMap A φ h₀))).card =
          Fintype.card W₀ := by
        have hfilt : Finset.univ.filter (fun h₀ : H' => IsNilpotent (rankOneMap A φ h₀)) =
            Finset.univ.filter (fun h₀ : H' => IsNilpotent (rankOneMap Abar φbar (W₀.mkQ h₀))) := by
          ext h₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT_iff, hsub]
        rw [hfilt]
        obtain ⟨q0, hq0⟩ := Finset.card_eq_one.mp hcard_Q_rankOne
        have hpred : ∀ h₀ : H', IsNilpotent (rankOneMap Abar φbar (W₀.mkQ h₀)) ↔
            W₀.mkQ h₀ = q0 := by
          intro h₀
          have hmem : W₀.mkQ h₀ ∈ Finset.univ.filter
              (fun q : Q => IsNilpotent (rankOneMap Abar φbar q)) ↔ W₀.mkQ h₀ = q0 := by
            rw [hq0, Finset.mem_singleton]
          simpa using hmem
        simp_rw [hpred]
        exact hfib_card q0
      rw [hL, hR]
    · have hL : (Finset.univ.filter (fun p : H' × F => IsNilpotent (borderMap A φ p.1 p.2))).card = 0 := by
        simp [hM_iff, hsub]
      have hR : (Finset.univ.filter (fun h₀ : H' => IsNilpotent (rankOneMap A φ h₀))).card = 0 := by
        simp [hT_iff, hsub]
      rw [hL, hR]

/-! ### The Left-Inverse Kernel c on End(V) -/

noncomputable def kernelEnd [Fintype F] {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (N : V →ₗ[F] V) : ℂ :=
  let r := Module.finrank F V
  let d := Module.finrank F (LinearMap.ker (N - LinearMap.id))
  let d0 := Module.finrank F (LinearMap.ker (N ^ r))
  if d + d0 = r then
    (-1 : ℂ) ^ (r - d) * (Fintype.card F : ℂ) ^ (d * (d - 1) / 2)
  else 0

lemma finrank_ker_sub_id_conj {V W : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup W] [Module F W] [Module.Finite F W] (e : V ≃ₗ[F] W) (N : V →ₗ[F] V) :
    Module.finrank F (LinearMap.ker (e.toLinearMap.comp (N.comp e.symm.toLinearMap) - LinearMap.id)) =
    Module.finrank F (LinearMap.ker (N - LinearMap.id)) := by
  let N' := e.toLinearMap.comp (N.comp e.symm.toLinearMap)
  let e1 : LinearMap.ker (N - LinearMap.id) ≃ₗ[F] LinearMap.ker (N' - LinearMap.id) :=
    { toFun := fun x => ⟨e x.1, by
        have hx : N x.1 = x.1 := sub_eq_zero.mp x.2
        simp [N', hx]⟩
      invFun := fun y => ⟨e.symm y.1, by
        have hy : e (N (e.symm y.1)) = y.1 := sub_eq_zero.mp y.2
        have : N (e.symm y.1) = e.symm y.1 := e.injective (by simpa using hy)
        exact sub_eq_zero.mpr this⟩
      map_add' := fun _ _ => by apply Subtype.ext; simp
      map_smul' := fun _ _ => by apply Subtype.ext; simp
      left_inv := fun _ => by apply Subtype.ext; simp
      right_inv := fun _ => by apply Subtype.ext; simp }
  exact e1.symm.finrank_eq

lemma finrank_ker_pow_conj {V W : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup W] [Module F W] [Module.Finite F W] (e : V ≃ₗ[F] W) (N : V →ₗ[F] V) (k : ℕ) :
    Module.finrank F (LinearMap.ker ((e.toLinearMap.comp (N.comp e.symm.toLinearMap)) ^ k)) =
    Module.finrank F (LinearMap.ker (N ^ k)) := by
  let N' := e.toLinearMap.comp (N.comp e.symm.toLinearMap)
  have hpow : ∀ m : ℕ, N' ^ m = e.toLinearMap.comp ((N ^ m).comp e.symm.toLinearMap) := by
    intro m
    induction m with
    | zero => apply LinearMap.ext; intro w; simp
    | succ m ih => rw [pow_succ, pow_succ, ih]; apply LinearMap.ext; intro w; simp [N']
  change Module.finrank F (LinearMap.ker (N' ^ k)) = _
  rw [hpow k]
  let e0 : LinearMap.ker (N ^ k) ≃ₗ[F]
      LinearMap.ker (e.toLinearMap.comp ((N ^ k).comp e.symm.toLinearMap)) :=
    { toFun := fun x => ⟨e x.1, by simp [LinearMap.mem_ker.mp x.2]⟩
      invFun := fun y => ⟨e.symm y.1, by
        have hy : e ((N ^ k) (e.symm y.1)) = 0 := y.2
        exact e.injective (by simpa using hy)⟩
      map_add' := fun _ _ => by apply Subtype.ext; simp
      map_smul' := fun _ _ => by apply Subtype.ext; simp
      left_inv := fun _ => by apply Subtype.ext; simp
      right_inv := fun _ => by apply Subtype.ext; simp }
  exact e0.symm.finrank_eq

lemma kernelEnd_conj [Fintype F] {V W : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup W] [Module F W] [Module.Finite F W] (e : V ≃ₗ[F] W) (N : V →ₗ[F] V) :
    kernelEnd (e.toLinearMap.comp (N.comp e.symm.toLinearMap)) = kernelEnd N := by
  have hdim : Module.finrank F W = Module.finrank F V := e.symm.finrank_eq
  have h1 := finrank_ker_sub_id_conj e N
  have h0 := finrank_ker_pow_conj e N (Module.finrank F V)
  dsimp only [kernelEnd]
  rw [hdim, h1, h0]

/-- Block upper triangular operator `(u, y) ↦ (u + C y, M y)` on `U × V'` has
`finrank ker(N - 1) + finrank ker(N^r) = r` with `ker(N - 1) = U × 0` iff `M` is nilpotent. -/
lemma blockUpper_good_iff {U V' : Type*} [AddCommGroup U] [Module F U] [Module.Finite F U]
    [AddCommGroup V'] [Module F V'] [Module.Finite F V']
    (C : V' →ₗ[F] U) (M : V' →ₗ[F] V')
    (N : (U × V') →ₗ[F] (U × V')) (hN : ∀ u y, N (u, y) = (u + C y, M y)) :
    let r := Module.finrank F (U × V')
    let d := Module.finrank F U
    (Module.finrank F (LinearMap.ker (N - LinearMap.id)) = d ∧
      Module.finrank F (LinearMap.ker (N ^ r)) = r - d) ↔ IsNilpotent M := by
  intro r d
  have hr : r = d + Module.finrank F V' := Module.finrank_prod
  have hU_le : LinearMap.ker (LinearMap.snd F U V') ≤ LinearMap.ker (N - LinearMap.id) := by
    rintro ⟨u, y⟩ hy
    have hy0 : y = 0 := hy
    subst hy0
    simp [LinearMap.mem_ker, hN]
  have hpow : ∀ k : ℕ, ∀ u y,
      (N ^ k) (u, y) = (u + C (∑ j ∈ Finset.range k, (M ^ j) y), (M ^ k) y) := by
    intro k
    induction k with
    | zero => intro u y; simp
    | succ k ih =>
      intro u y
      rw [pow_succ']
      change N ((N ^ k) (u, y)) = _
      rw [ih u y, hN, Finset.sum_range_succ, map_add, add_assoc]
      apply Prod.ext
      · rfl
      · rw [pow_succ']; rfl
  constructor
  · rintro ⟨hd1, hd0⟩
    have hker1_eq : LinearMap.ker (N - LinearMap.id) = LinearMap.ker (LinearMap.snd F U V') := by
      refine (Submodule.eq_of_le_of_finrank_eq hU_le ?_).symm
      have hfin_snd : Module.finrank F (LinearMap.ker (LinearMap.snd F U V')) = d := by
        let e : U ≃ₗ[F] LinearMap.ker (LinearMap.snd F U V') :=
          { toFun := fun u => ⟨(u, 0), by simp⟩
            invFun := fun x => x.1.1
            map_add' := fun _ _ => by apply Subtype.ext; apply Prod.ext <;> simp
            map_smul' := fun _ _ => by apply Subtype.ext; apply Prod.ext <;> simp
            left_inv := fun _ => rfl
            right_inv := fun ⟨⟨_, y⟩, hy⟩ => by
              have hy0 : y = 0 := hy; subst hy0; rfl }
        exact e.symm.finrank_eq
      rw [hfin_snd, hd1]
    -- Show snd restricted to ker(N^r) is injective (so surjective onto V')
    let proj : LinearMap.ker (N ^ r) →ₗ[F] V' := (LinearMap.snd F U V').comp (Submodule.subtype _)
    have hproj_inj : Function.Injective proj := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨⟨u, y⟩, hmem⟩ hy0
      have hy : y = 0 := hy0
      subst hy
      have hNr : (N ^ r) (u, 0) = 0 := hmem
      rw [hpow r u 0] at hNr
      have hu : u = 0 := by simpa using congrArg Prod.fst hNr
      subst hu
      rfl
    have hproj_surj : Function.Surjective proj := by
      refine LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_ |>.mp hproj_inj
      rw [hd0]; omega
    refine ⟨r, ?_⟩
    ext y
    obtain ⟨⟨⟨u, y'⟩, hmem⟩, hy'⟩ := hproj_surj y
    have hy_eq : y' = y := hy'
    subst hy_eq
    have hNr : (N ^ r) (u, y') = 0 := hmem
    rw [hpow r u y'] at hNr
    exact congrArg Prod.snd hNr
  · intro hM
    have hMr : M ^ r = 0 := by
      have h1 := pow_finrank_eq_zero_of_isNilpotent hM
      have hle : Module.finrank F V' ≤ r := by omega
      have : r = (r - Module.finrank F V') + Module.finrank F V' := by omega
      rw [this, pow_add, h1, mul_zero]
    have hker1 : LinearMap.ker (N - LinearMap.id) = LinearMap.ker (LinearMap.snd F U V') := by
      refine le_antisymm ?_ hU_le
      rintro ⟨u, y⟩ hmem
      have hNy : M y = y := by
        have h := sub_eq_zero.mp hmem
        simpa [hN] using congrArg Prod.snd h
      have hMky : ∀ k : ℕ, (M ^ k) y = y := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ']; exact (congrArg M ih).trans hNy
      have hy0 : y = 0 := by
        rw [← hMky r, hMr]; rfl
      exact hy0
    have hfin1 : Module.finrank F (LinearMap.ker (N - LinearMap.id)) = d := by
      rw [hker1]
      let e : U ≃ₗ[F] LinearMap.ker (LinearMap.snd F U V') :=
        { toFun := fun u => ⟨(u, 0), by simp⟩
          invFun := fun x => x.1.1
          map_add' := fun _ _ => by apply Subtype.ext; apply Prod.ext <;> simp
          map_smul' := fun _ _ => by apply Subtype.ext; apply Prod.ext <;> simp
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨_, y⟩, hy⟩ => by
            have hy0 : y = 0 := hy; subst hy0; rfl }
      exact e.symm.finrank_eq
    have hfin0 : Module.finrank F (LinearMap.ker (N ^ r)) = r - d := by
      let S : V' →ₗ[F] U := C.comp (∑ j ∈ Finset.range r, M ^ j)
      let e0 : V' ≃ₗ[F] LinearMap.ker (N ^ r) :=
        { toFun := fun y => ⟨(-S y, y), by
            rw [LinearMap.mem_ker, hpow r (-S y) y, hMr]
            apply Prod.ext
            · simp [S]
            · rfl⟩
          invFun := fun x => x.1.2
          map_add' := fun x y => by
            apply Subtype.ext; apply Prod.ext
            · simp only [Prod.fst_add, map_add, neg_add_rev]
              exact add_comm (-S y) (-S x)
            · rfl
          map_smul' := fun c x => by
            apply Subtype.ext; apply Prod.ext
            · simp [map_smul]
            · rfl
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨u, y⟩, hmem⟩ => by
            apply Subtype.ext
            apply Prod.ext
            · have hNr : (N ^ r) (u, y) = 0 := hmem
              rw [hpow r u y] at hNr
              have hu := congrArg Prod.fst hNr
              dsimp at hu
              have : u + S y = 0 := by simpa [S, LinearMap.sum_apply] using hu
              exact (eq_neg_of_add_eq_zero_left this).symm
            · rfl }
      rw [← e0.finrank_eq]; omega
    exact ⟨hfin1, hfin0⟩

/-- Helper for Case B in hyperplane vanishing: changing basis from `U_H × (H' × F)` to
`(U_H × F) × H'` via `((u, t), h') ↦ (u, (h' + t • h₀, t))` puts `Nof (wB h₀)` in block
upper triangular form with lower-right block `rankOneMap A φ h₀`. -/
lemma blockUpper_caseB_good_iff {U_H H' : Type*} [AddCommGroup U_H] [Module F U_H]
    [Module.Finite F U_H] [AddCommGroup H'] [Module F H'] [Module.Finite F H']
    (B : H' →ₗ[F] U_H) (A : H' →ₗ[F] H') (φ : H' →ₗ[F] F) (h₀ : H')
    (N : (U_H × (H' × F)) →ₗ[F] (U_H × (H' × F)))
    (hN : ∀ u h' t, N (u, (h', t)) =
      (u + B h' + t • (-B h₀), (A h' + t • (h₀ - A h₀), φ h' + t * (1 - φ h₀)))) :
    let r := Module.finrank F (U_H × (H' × F))
    let d := Module.finrank F U_H
    (Module.finrank F (LinearMap.ker (N - LinearMap.id)) = d + 1 ∧
      Module.finrank F (LinearMap.ker (N ^ r)) = r - (d + 1)) ↔
    IsNilpotent (rankOneMap A φ h₀) := by
  intro r d
  let eB : (U_H × (H' × F)) ≃ₗ[F] ((U_H × F) × H') :=
    { toFun := fun p => ((p.1, p.2.2), p.2.1 - p.2.2 • h₀)
      invFun := fun q => (q.1.1, (q.2 + q.1.2 • h₀, q.1.2))
      map_add' := fun p₁ p₂ => by
        apply Prod.ext
        · rfl
        · simp [add_smul]; abel
      map_smul' := fun c p => by
        apply Prod.ext
        · rfl
        · simp [smul_sub, mul_smul]
      left_inv := fun ⟨u, ⟨h', t⟩⟩ => by apply Prod.ext <;> simp
      right_inv := fun ⟨⟨u, t⟩, h'⟩ => by apply Prod.ext <;> simp }
  let N' : ((U_H × F) × H') →ₗ[F] ((U_H × F) × H') :=
    eB.toLinearMap.comp (N.comp eB.symm.toLinearMap)
  let C' : H' →ₗ[F] (U_H × F) := LinearMap.prod B φ
  have hN'_eq : ∀ ut : U_H × F, ∀ h' : H', N' (ut, h') = (ut + C' h', rankOneMap A φ h₀ h') := by
    rintro ⟨u, t⟩ h'
    change eB (N (u, (h' + t • h₀, t))) = ((u + B h', t + φ h'), A h' - φ h' • h₀)
    rw [hN u (h' + t • h₀) t]
    apply Prod.ext
    · apply Prod.ext
      · simp [eB, map_add, map_smul]; abel
      · simp [eB, map_add, map_smul]; ring
    · simp [eB, map_add, map_smul, sub_smul, add_smul, mul_smul]
      module
  have hbu := blockUpper_good_iff C' (rankOneMap A φ h₀) N' hN'_eq
  have hdim_UF : Module.finrank F (U_H × F) = d + 1 := by simp [Module.finrank_prod, d]
  have hdim_tot : Module.finrank F ((U_H × F) × H') = r := eB.symm.finrank_eq
  have hker1_eq : Module.finrank F (LinearMap.ker (N' - LinearMap.id)) =
      Module.finrank F (LinearMap.ker (N - LinearMap.id)) :=
    finrank_ker_sub_id_conj eB N
  have hker0_eq : Module.finrank F (LinearMap.ker (N' ^ r)) =
      Module.finrank F (LinearMap.ker (N ^ r)) :=
    finrank_ker_pow_conj eB N r
  dsimp only at hbu
  rw [hdim_UF, hdim_tot, hker1_eq, hker0_eq] at hbu
  exact hbu

/-- Block-extended operator on `U_H × (H' × F)` parameterized by `w`. -/
def blockExtMap {U_H H' : Type*} [AddCommGroup U_H] [Module F U_H]
    [AddCommGroup H'] [Module F H']
    (B : H' →ₗ[F] U_H) (A : H' →ₗ[F] H') (φ : H' →ₗ[F] F)
    (w : U_H × (H' × F)) : (U_H × (H' × F)) →ₗ[F] (U_H × (H' × F)) :=
  { toFun := fun p => (p.1 + B p.2.1 + p.2.2 • w.1, borderMap A φ w.2.1 w.2.2 p.2)
    map_add' := fun p₁ p₂ => by
      apply Prod.ext
      · simp [map_add, add_smul]; abel
      · apply Prod.ext
        · simp [borderMap, map_add]
        · simp [borderMap, map_add]
    map_smul' := fun c p => by
      apply Prod.ext
      · simp [map_smul, smul_add, mul_smul]
      · apply Prod.ext
        · simp [borderMap, map_smul, smul_add]
        · simp [borderMap, map_smul, mul_add] }

/-- Core algebraic identity for hyperplane vanishing on `U_H × (H' × F)`. -/
lemma sum_kernelEnd_blockExt [Fintype F] [DecidableEq F]
    {U_H H' : Type*} [AddCommGroup U_H] [Module F U_H] [Fintype U_H] [DecidableEq U_H]
    [AddCommGroup H'] [Module F H'] [Fintype H'] [DecidableEq H']
    (B : H' →ₗ[F] U_H) (A : H' →ₗ[F] H') (φ : H' →ₗ[F] F)
    (hno_fix_H' : ∀ h' : H', B h' = 0 → A h' = h' → φ h' = 0 → h' = 0) :
    ∑ w : U_H × (H' × F), kernelEnd (blockExtMap B A φ w) = 0 := by
  classical
  set r := Module.finrank F (U_H × (H' × F))
  set d := Module.finrank F U_H
  have hd_lt : d < r := by
    have hr : r = d + (Module.finrank F H' + 1) := by
      simp [r, d, Module.finrank_prod]
    omega
  -- For every w, finrank ker(blockExtMap B A φ w - id) is either d or d + 1
  have hker_dim : ∀ w : U_H × (H' × F),
      Module.finrank F (LinearMap.ker (blockExtMap B A φ w - LinearMap.id)) = d ∨
      Module.finrank F (LinearMap.ker (blockExtMap B A φ w - LinearMap.id)) = d + 1 := by
    intro w
    set K := LinearMap.ker (blockExtMap B A φ w - LinearMap.id)
    have hge : d ≤ Module.finrank F K := by
      let emb : U_H →ₗ[F] K :=
        { toFun := fun u => ⟨(u, (0, 0)), by simp [K, blockExtMap, borderMap]⟩
          map_add' := fun _ _ => by apply Subtype.ext; apply Prod.ext <;> simp
          map_smul' := fun _ _ => by apply Subtype.ext; apply Prod.ext <;> simp }
      have hinj : Function.Injective emb := fun u₁ u₂ h => congrArg (fun x => x.1.1) h
      exact LinearMap.finrank_le_finrank_of_injective hinj
    have hle : Module.finrank F K ≤ d + 1 := by
      let proj : K →ₗ[F] (U_H × F) :=
        { toFun := fun x => (x.1.1, x.1.2.2)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective proj := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨⟨u, ⟨h', t⟩⟩, hmem⟩ h0
        have hu0 : u = 0 := congrArg Prod.fst h0
        have ht0 : t = 0 := congrArg Prod.snd h0
        subst hu0; subst ht0
        have hfix : blockExtMap B A φ w (0, (h', 0)) = (0, (h', 0)) := sub_eq_zero.mp hmem
        have hB : B h' = 0 := by simpa [blockExtMap] using congrArg Prod.fst hfix
        have hA : A h' = h' := by simpa [blockExtMap, borderMap] using congrArg (fun p => p.2.1) hfix
        have hφ0 : φ h' = 0 := by simpa [blockExtMap, borderMap] using congrArg (fun p => p.2.2) hfix
        have hh'0 := hno_fix_H' h' hB hA hφ0
        subst hh'0; rfl
      have hle' := LinearMap.finrank_le_finrank_of_injective hinj
      simpa [Module.finrank_prod, Module.finrank_self, d] using hle'
    omega
  -- Case A predicate
  have hcaseA : ∀ w : U_H × (H' × F),
      (Module.finrank F (LinearMap.ker (blockExtMap B A φ w - LinearMap.id)) = d ∧
        Module.finrank F (LinearMap.ker (blockExtMap B A φ w ^ r)) = r - d) ↔
      IsNilpotent (borderMap A φ w.2.1 w.2.2) := by
    intro w
    let Cw : (H' × F) →ₗ[F] U_H :=
      { toFun := fun p => B p.1 + p.2 • w.1
        map_add' := fun p₁ p₂ => by simp [map_add, add_smul]; abel
        map_smul' := fun c p => by simp [map_smul, smul_add, mul_smul] }
    exact blockUpper_good_iff Cw (borderMap A φ w.2.1 w.2.2) (blockExtMap B A φ w) (fun u y => by
      apply Prod.ext
      · simp [blockExtMap, Cw, add_assoc]
      · rfl)
  -- Case B parametrization
  let wB : H' → U_H × (H' × F) := fun h₀ => (-B h₀, (h₀ - A h₀, 1 - φ h₀))
  have hwB_fix : ∀ h₀ : H', blockExtMap B A φ (wB h₀) (0, (h₀, 1)) = (0, (h₀, 1)) := by
    intro h₀
    apply Prod.ext
    · simp [blockExtMap, wB]
    · apply Prod.ext <;> simp [blockExtMap, wB, borderMap]
  have hwB_good : ∀ h₀ : H',
      (Module.finrank F (LinearMap.ker (blockExtMap B A φ (wB h₀) - LinearMap.id)) = d + 1 ∧
        Module.finrank F (LinearMap.ker (blockExtMap B A φ (wB h₀) ^ r)) = r - (d + 1)) ↔
      IsNilpotent (rankOneMap A φ h₀) := fun h₀ =>
    blockUpper_caseB_good_iff B A φ h₀ (blockExtMap B A φ (wB h₀)) (fun u h' t => rfl)
  have hcaseB_param : ∀ w : U_H × (H' × F),
      Module.finrank F (LinearMap.ker (blockExtMap B A φ w - LinearMap.id)) = d + 1 →
      ∃! h₀ : H', w = wB h₀ := by
    intro w hdim
    have hU_sub : LinearMap.ker (LinearMap.snd F U_H (H' × F)) <
        LinearMap.ker (blockExtMap B A φ w - LinearMap.id) := by
      refine lt_of_le_of_ne ?_ ?_
      · rintro ⟨u, ⟨h', t⟩⟩ h0
        have : (h', t) = (0, 0) := h0
        rcases Prod.mk.inj this with ⟨rfl, rfl⟩
        simp [blockExtMap, borderMap]
      · intro heq
        have hfin_snd : Module.finrank F (LinearMap.ker (LinearMap.snd F U_H (H' × F))) = d := by
          let e : U_H ≃ₗ[F] LinearMap.ker (LinearMap.snd F U_H (H' × F)) :=
            { toFun := fun u => ⟨(u, (0, 0)), rfl⟩
              invFun := fun x => x.1.1
              map_add' := fun _ _ => by apply Subtype.ext; apply Prod.ext <;> simp
              map_smul' := fun _ _ => by apply Subtype.ext; apply Prod.ext <;> simp
              left_inv := fun _ => rfl
              right_inv := fun ⟨⟨_, ⟨h', t⟩⟩, hy⟩ => by
                rcases Prod.mk.inj hy with ⟨rfl, rfl⟩; rfl }
          exact e.symm.finrank_eq
        rw [← heq, hfin_snd] at hdim
        omega
    obtain ⟨⟨u, ⟨h', t⟩⟩, hmem, hnot⟩ := SetLike.exists_of_lt hU_sub
    have hfix : blockExtMap B A φ w (u, (h', t)) = (u, (h', t)) := sub_eq_zero.mp hmem
    have ht0 : t ≠ 0 := by
      intro ht
      subst ht
      have hB : B h' = 0 := by simpa [blockExtMap] using congrArg Prod.fst hfix
      have hA : A h' = h' := by simpa [blockExtMap, borderMap] using congrArg (fun p => p.2.1) hfix
      have hφ0 : φ h' = 0 := by simpa [blockExtMap, borderMap] using congrArg (fun p => p.2.2) hfix
      have hh'0 := hno_fix_H' h' hB hA hφ0
      subst hh'0
      exact hnot rfl
    have h1 : B h' + t • w.1 = 0 := by
      simpa [blockExtMap, add_assoc] using congrArg Prod.fst hfix
    have h2 : A h' + t • w.2.1 = h' := by
      simpa [blockExtMap, borderMap] using congrArg (fun p => p.2.1) hfix
    have h3 : φ h' + t * w.2.2 = t := by
      simpa [blockExtMap, borderMap] using congrArg (fun p => p.2.2) hfix
    let h₀ : H' := t⁻¹ • h'
    have hw_eq : w = wB h₀ := by
      apply Prod.ext
      · simp only [wB, h₀, map_smul]
        have := congrArg (t⁻¹ • ·) h1
        simp only [smul_add, inv_smul_smul₀ ht0, smul_zero] at this
        exact eq_neg_of_add_eq_zero_right this
      · apply Prod.ext
        · simp only [wB, h₀, map_smul]
          have := congrArg (t⁻¹ • ·) h2
          simp only [smul_add, inv_smul_smul₀ ht0] at this
          exact eq_sub_of_add_eq' this
        · simp only [wB, h₀, map_smul, smul_eq_mul]
          have := congrArg (t⁻¹ * ·) h3
          simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul] at this
          exact eq_sub_of_add_eq' this
    refine ⟨h₀, hw_eq, ?_⟩
    intro h₁ hw1
    have hfix0 : blockExtMap B A φ w (0, (h₀, 1)) = (0, (h₀, 1)) := hw_eq.symm ▸ hwB_fix h₀
    have hfix1 : blockExtMap B A φ w (0, (h₁, 1)) = (0, (h₁, 1)) := hw1.symm ▸ hwB_fix h₁
    have hdiff : blockExtMap B A φ w (0, (h₁ - h₀, 0)) = (0, (h₁ - h₀, 0)) := by
      have := congrArg₂ (· - ·) hfix1 hfix0
      rw [← map_sub] at this
      simpa using this
    have hB : B (h₁ - h₀) = 0 := by simpa [blockExtMap] using congrArg Prod.fst hdiff
    have hA : A (h₁ - h₀) = h₁ - h₀ := by simpa [blockExtMap, borderMap] using congrArg (fun p => p.2.1) hdiff
    have hφ0 : φ (h₁ - h₀) = 0 := by simpa [blockExtMap, borderMap] using congrArg (fun p => p.2.2) hdiff
    exact sub_eq_zero.mp (hno_fix_H' (h₁ - h₀) hB hA hφ0)
  -- Split the sum into SA and SB
  let SA : Finset (U_H × (H' × F)) :=
    Finset.univ.filter (fun w => Module.finrank F (LinearMap.ker (blockExtMap B A φ w - LinearMap.id)) = d ∧
      Module.finrank F (LinearMap.ker (blockExtMap B A φ w ^ r)) = r - d)
  let SB : Finset (U_H × (H' × F)) :=
    Finset.univ.filter (fun w => Module.finrank F (LinearMap.ker (blockExtMap B A φ w - LinearMap.id)) = d + 1 ∧
      Module.finrank F (LinearMap.ker (blockExtMap B A φ w ^ r)) = r - (d + 1))
  have hdisj : Disjoint SA SB := by
    rw [Finset.disjoint_left]
    intro w hA hB
    simp only [SA, SB, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    omega
  have hsum_split : ∑ w : U_H × (H' × F), kernelEnd (blockExtMap B A φ w) =
      (∑ w ∈ SA, kernelEnd (blockExtMap B A φ w)) + (∑ w ∈ SB, kernelEnd (blockExtMap B A φ w)) := by
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hnot => ?_).symm
    dsimp only [kernelEnd]
    change (if Module.finrank F (LinearMap.ker (blockExtMap B A φ w - LinearMap.id)) +
        Module.finrank F (LinearMap.ker (blockExtMap B A φ w ^ r)) = r then _ else 0) = 0
    split_ifs with hgood
    · exfalso
      apply hnot
      rw [Finset.mem_union]
      rcases hker_dim w with h1 | h1
      · left
        simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h1, by omega⟩
      · right
        simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h1, by omega⟩
    · rfl
  rw [hsum_split]
  have hvalA : ∀ w ∈ SA, kernelEnd (blockExtMap B A φ w) =
      (-1 : ℂ) ^ (r - d) * (Fintype.card F : ℂ) ^ (d * (d - 1) / 2) := by
    intro w hw
    simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    change (if Module.finrank F (LinearMap.ker (blockExtMap B A φ w - LinearMap.id)) +
        Module.finrank F (LinearMap.ker (blockExtMap B A φ w ^ r)) = r then
      (-1 : ℂ) ^ (r - Module.finrank F (LinearMap.ker (blockExtMap B A φ w - LinearMap.id))) *
        (Fintype.card F : ℂ) ^ (Module.finrank F (LinearMap.ker (blockExtMap B A φ w - LinearMap.id)) *
          (Module.finrank F (LinearMap.ker (blockExtMap B A φ w - LinearMap.id)) - 1) / 2) else 0) = _
    rw [hw.1, hw.2, if_pos (by omega)]
  have hvalB : ∀ w ∈ SB, kernelEnd (blockExtMap B A φ w) =
      (-1 : ℂ) ^ (r - (d + 1)) * (Fintype.card F : ℂ) ^ ((d + 1) * d / 2) := by
    intro w hw
    simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    change (if Module.finrank F (LinearMap.ker (blockExtMap B A φ w - LinearMap.id)) +
        Module.finrank F (LinearMap.ker (blockExtMap B A φ w ^ r)) = r then
      (-1 : ℂ) ^ (r - Module.finrank F (LinearMap.ker (blockExtMap B A φ w - LinearMap.id))) *
        (Fintype.card F : ℂ) ^ (Module.finrank F (LinearMap.ker (blockExtMap B A φ w - LinearMap.id)) *
          (Module.finrank F (LinearMap.ker (blockExtMap B A φ w - LinearMap.id)) - 1) / 2) else 0) = _
    rw [hw.1, hw.2, if_pos (by omega)]
    simp only [Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hvalA, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_congr rfl hvalB, Finset.sum_const, nsmul_eq_mul]
  have hcardSA : SA.card = Fintype.card U_H *
      (Finset.univ.filter (fun p : H' × F => IsNilpotent (borderMap A φ p.1 p.2))).card := by
    have hSA_eq : SA = (Finset.univ : Finset U_H) ×ˢ
        (Finset.univ.filter (fun p : H' × F => IsNilpotent (borderMap A φ p.1 p.2))) := by
      ext ⟨u, p⟩
      simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, hcaseA]
    rw [hSA_eq, Finset.card_product, Finset.card_univ]
  have hcardSB : SB.card =
      (Finset.univ.filter (fun h₀ : H' => IsNilpotent (rankOneMap A φ h₀))).card := by
    refine Finset.card_bij (fun w hw => (hcaseB_param w ((Finset.mem_filter.mp hw).2.1)).choose)
      (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_) (fun h₀ hh₀ => ?_)
    · simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hspec := (hcaseB_param w hw.1).choose_spec.1
      exact (hwB_good _).mp (hspec ▸ hw)
    · have h1 := (hcaseB_param w₁ ((Finset.mem_filter.mp hw₁).2.1)).choose_spec.1
      have h2 := (hcaseB_param w₂ ((Finset.mem_filter.mp hw₂).2.1)).choose_spec.1
      rw [h1, h2, heq]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh₀
      have hgood := (hwB_good h₀).mpr hh₀
      refine ⟨wB h₀, by simp [SB, hgood], ?_⟩
      have huniq := (hcaseB_param (wB h₀) hgood.1).choose_spec.2 h₀ rfl
      exact huniq.symm
  rw [hcardSA, hcardSB, card_nilpotent_border_eq_rankOne A φ]
  have hcard_UH : (Fintype.card U_H : ℂ) = (Fintype.card F : ℂ) ^ d := by
    have hnat : Fintype.card U_H = Fintype.card F ^ d := Module.card_eq_pow_finrank (K := F) (V := U_H)
    exact_mod_cast hnat
  have hexp_q : d + d * (d - 1) / 2 = (d + 1) * d / 2 := by
    have hmul : 2 * d + d * (d - 1) = (d + 1) * d := by
      cases d with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    have h2 : 2 ∣ d * (d - 1) := (Nat.even_mul_pred_self d).two_dvd
    have h2' : 2 ∣ (d + 1) * d := by simpa using (Nat.even_mul_pred_self (d + 1)).two_dvd
    omega
  have hsign : (-1 : ℂ) ^ (r - d) = -((-1 : ℂ) ^ (r - (d + 1))) := by
    have hexp : r - d = (r - (d + 1)) + 1 := by omega
    rw [hexp, pow_succ]; ring
  push_cast
  rw [hcard_UH, hsign]
  have hpow_combine : (Fintype.card F : ℂ) ^ d * (Fintype.card F : ℂ) ^ (d * (d - 1) / 2) =
      (Fintype.card F : ℂ) ^ ((d + 1) * d / 2) := by
    rw [← pow_add, hexp_q]
  linear_combination
    (((Finset.univ.filter fun h₀ => IsNilpotent (rankOneMap A φ h₀)).card : ℂ) *
      (-((-1 : ℂ) ^ (r - (d + 1))))) * hpow_combine

/-- Hyperplane vanishing: fixing the restriction of `N` to a hyperplane `H` and summing `kernelEnd N`
over all extensions to `V` yields `0`. -/
lemma sum_kernelEnd_hyperplane [Fintype F] [DecidableEq F]
    {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    (H : Submodule F V) (hH : Module.finrank F H + 1 = Module.finrank F V)
    (L : H →ₗ[F] V) :
    ∑ N ∈ Finset.univ.filter (fun N : V →ₗ[F] V => N.comp H.subtype = L), kernelEnd N = 0 := by
  classical
  -- Pick v ∉ H
  have hv_exists : ∃ v : V, v ∉ H := by
    by_contra hall
    push Not at hall
    have htop : H = ⊤ := eq_top_iff.mpr fun v _ => hall v
    rw [htop, finrank_top] at hH
    omega
  obtain ⟨v, hv⟩ := hv_exists
  -- U_H = ker(L - H.subtype) ≤ H, and complement H' in H
  let U_H : Submodule F H := LinearMap.ker (L - H.subtype)
  obtain ⟨H', hH'_compl⟩ := Submodule.exists_isCompl U_H
  -- Linear equivalence V ≃ₗ[F] U_H × (H' × F)
  let hH_equiv : H ≃ₗ[F] U_H × H' := (Submodule.prodEquivOfIsCompl U_H H' hH'_compl).symm
  have hspan_v : IsCompl H (Submodule.span F {v}) := by
    have hdisj : Disjoint H (Submodule.span F {v}) := by
      rw [Submodule.disjoint_def]
      intro x hxH hxv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxv
      by_cases hc0 : c = 0
      · simp [hc0]
      · exfalso
        have : v ∈ H := by
          have := H.smul_mem c⁻¹ hxH
          rwa [inv_smul_smul₀ hc0] at this
        exact hv this
    refine isCompl_iff.mpr ⟨hdisj, codisjoint_iff.mpr ?_⟩
    apply Submodule.eq_top_of_finrank_eq
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq H (Submodule.span F {v})
    have hv0 : v ≠ 0 := fun h0 => hv (h0 ▸ H.zero_mem)
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv0] at hsum
    omega
  let fFv : F →ₗ[F] Submodule.span F {v} :=
    { toFun := fun t => ⟨t • v, Submodule.mem_span_singleton.mpr ⟨t, rfl⟩⟩
      map_add' := fun t₁ t₂ => by apply Subtype.ext; simp [add_smul]
      map_smul' := fun c t => by apply Subtype.ext; simp [mul_smul] }
  let eFv : F ≃ₗ[F] Submodule.span F {v} :=
    LinearEquiv.ofBijective fFv
      ⟨fun t₁ t₂ h => by
        have hv0 : v ≠ 0 := fun h0 => hv (h0 ▸ H.zero_mem)
        have h1 : (t₁ - t₂) • v = 0 := by
          have := congrArg Subtype.val h
          dsimp [fFv] at this; rw [sub_smul, this, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hv0),
       fun ⟨x, hx⟩ => by
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
        exact ⟨t, rfl⟩⟩
  let eHV : V ≃ₗ[F] H × F :=
    (Submodule.prodEquivOfIsCompl H (Submodule.span F {v}) hspan_v).symm.trans
      (LinearEquiv.prodCongr (LinearEquiv.refl F H) eFv.symm)
  let eV : V ≃ₗ[F] U_H × (H' × F) :=
    eHV.trans ((LinearEquiv.prodCongr hH_equiv (LinearEquiv.refl F F)).trans
      (LinearEquiv.prodAssoc F U_H H' F))
  have heV_symm : ∀ u : U_H, ∀ h' : H', ∀ t : F,
      eV.symm (u, (h', t)) = (u.1 : V) + (h'.1 : V) + t • v := by
    intro u h' t
    change ((u.1 : V) + (h'.1 : V)) + (fFv t).1 = _
    rfl
  have heV_H : ∀ u : U_H, ∀ h' : H', eV ((u.1 : V) + (h'.1 : V)) = (u, (h', 0)) := by
    intro u h'
    apply eV.symm.injective
    rw [eV.symm_apply_apply, heV_symm]
    simp
  have heV_v : eV v = (0, (0, 1)) := by
    apply eV.symm.injective
    rw [eV.symm_apply_apply, heV_symm]
    simp
  -- Components of L on H': B : H' → U_H, A : H' → H', φ : H' → F
  let L_H' : H' →ₗ[F] U_H × (H' × F) := eV.toLinearMap.comp (L.comp H'.subtype)
  let B : H' →ₗ[F] U_H := (LinearMap.fst F U_H (H' × F)).comp L_H'
  let A : H' →ₗ[F] H' := ((LinearMap.fst F H' F).comp (LinearMap.snd F U_H (H' × F))).comp L_H'
  let φ : H' →ₗ[F] F := ((LinearMap.snd F H' F).comp (LinearMap.snd F U_H (H' × F))).comp L_H'
  have hbij_N :
      ∑ N ∈ Finset.univ.filter (fun N : V →ₗ[F] V => N.comp H.subtype = L), kernelEnd N =
      ∑ w : U_H × (H' × F), kernelEnd (blockExtMap B A φ w) := by
    refine Finset.sum_bij (fun N _ => eV (N v)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro N₁ hN₁ N₂ hN₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hN₁ hN₂
      have hv_eq : N₁ v = N₂ v := eV.injective heq
      ext x
      obtain ⟨⟨u, ⟨h', t⟩⟩, rfl⟩ := eV.symm.surjective x
      rw [heV_symm]
      have hu1 : N₁ (u.1 : V) = L u.1 := congrArg (fun f => f u.1) hN₁
      have hu2 : N₂ (u.1 : V) = L u.1 := congrArg (fun f => f u.1) hN₂
      have hh1 : N₁ (h'.1 : V) = L h'.1 := congrArg (fun f => f h'.1) hN₁
      have hh2 : N₂ (h'.1 : V) = L h'.1 := congrArg (fun f => f h'.1) hN₂
      simp [map_add, map_smul, hu1, hu2, hh1, hh2, hv_eq]
    · intro w _
      let N : V →ₗ[F] V := eV.symm.toLinearMap.comp ((blockExtMap B A φ w).comp eV.toLinearMap)
      refine ⟨N, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext h
        obtain ⟨⟨u, h'⟩, hh⟩ := hH_equiv.symm.surjective h
        have hh_val : (h : V) = (u.1 : V) + (h'.1 : V) := by
          rw [← hh]; simp [hH_equiv]
        change eV.symm (blockExtMap B A φ w (eV (h : V))) = L h
        rw [hh_val, heV_H]
        apply eV.injective
        rw [eV.apply_symm_apply]
        have hLu : L u.1 = (u.1 : V) := sub_eq_zero.mp u.2
        have heLu : eV (L u.1) = (u, (0, 0)) := by
          rw [hLu]; simpa using heV_H u 0
        have hLh : L h = L u.1 + L h'.1 := by
          have : h = u.1 + h'.1 := Subtype.ext hh_val
          rw [this, map_add]
        rw [hLh, map_add, heLu]
        apply Prod.ext
        · simp [blockExtMap, B, L_H']
        · apply Prod.ext <;> simp [blockExtMap, borderMap, A, φ, L_H']
      · change eV (eV.symm (blockExtMap B A φ w (eV v))) = w
        rw [eV.apply_symm_apply, heV_v]
        apply Prod.ext
        · simp [blockExtMap]
        · apply Prod.ext <;> simp [blockExtMap, borderMap]
    · intro N hN
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hN
      rw [← kernelEnd_conj eV N]
      congr 1
      apply LinearMap.ext
      rintro ⟨u, ⟨h', t⟩⟩
      change eV (N (eV.symm (u, (h', t)))) = _
      rw [heV_symm, map_add, map_add, map_smul, map_add, map_add, map_smul]
      have hLu : L u.1 = (u.1 : V) := sub_eq_zero.mp (show L u.1 - (u.1 : V) = 0 from u.2)
      have hu : N (u.1 : V) = (u.1 : V) :=
        (congrArg (fun f => f u.1) hN).trans hLu
      have heu : eV (N (u.1 : V)) = (u, (0, 0)) := by rw [hu]; simpa using heV_H u 0
      have hh' : N (h'.1 : V) = L h'.1 := congrArg (fun f => f h'.1) hN
      rw [heu, hh']
      apply Prod.ext
      · simp [blockExtMap, B, L_H']
      · apply Prod.ext
        · simp [blockExtMap, borderMap, A, L_H']
        · simp [blockExtMap, borderMap, φ, L_H']
  rw [hbij_N]
  have hno_fix_H' : ∀ h' : H', B h' = 0 → A h' = h' → φ h' = 0 → h' = 0 := by
    intro h' hB hA hφ0
    have hL : eV (L h'.1) = eV (h'.1 : V) := by
      have h1 : eV (h'.1 : V) = (0, (h', 0)) := by simpa using heV_H 0 h'
      rw [h1]
      apply Prod.ext
      · exact hB
      · apply Prod.ext
        · exact hA
        · exact hφ0
    have hLh : L h'.1 = (h'.1 : V) := eV.injective hL
    have hmemU : h'.1 ∈ U_H := sub_eq_zero.mpr hLh
    have hbot : h'.1 ∈ U_H ⊓ H' := ⟨hmemU, h'.2⟩
    rw [hH'_compl.disjoint.eq_bot] at hbot
    exact Subtype.ext hbot
  exact sum_kernelEnd_blockExt B A φ hno_fix_H'

/-- Proper-subspace vanishing: fixing `N` on any proper subspace `K < ⊤` and summing `kernelEnd N`
yields `0`. -/
lemma sum_kernelEnd_proper_subspace [Fintype F] [DecidableEq F]
    {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    (K : Submodule F V) (hK : K < ⊤) (L : K →ₗ[F] V) :
    ∑ N ∈ Finset.univ.filter (fun N : V →ₗ[F] V => N.comp K.subtype = L), kernelEnd N = 0 := by
  classical
  -- Pick a hyperplane H ≥ K (a complement to a 1D subspace inside a complement of K)
  obtain ⟨K', hK'_compl⟩ := Submodule.exists_isCompl K
  have hK'_ne : K' ≠ ⊥ := by
    intro hbot
    have : K = ⊤ := eq_top_iff.mpr fun v _ => by
      have hmem : v ∈ K ⊔ K' := hK'_compl.sup_eq_top ▸ Submodule.mem_top
      rw [hbot, sup_bot_eq] at hmem; exact hmem
    exact ne_of_lt hK this
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK'_ne
  let L1 : Submodule F K' := Submodule.span F {⟨v, hv_mem⟩}
  obtain ⟨K'', hK''_compl⟩ := Submodule.exists_isCompl L1
  let H : Submodule F V := K ⊔ K''.map K'.subtype
  have hK_le_H : K ≤ H := le_sup_left
  have hH_dim : Module.finrank F H + 1 = Module.finrank F V := by
    have hdisj : Disjoint K (K''.map K'.subtype) := by
      rw [Submodule.disjoint_def]
      intro x hxK hx2
      obtain ⟨y, _, rfl⟩ := hx2
      exact (Submodule.disjoint_def.mp hK'_compl.disjoint) y.1 hxK y.2
    have hfinH : Module.finrank F H = Module.finrank F K + Module.finrank F K'' := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq K (K''.map K'.subtype)
      have hinf : K ⊓ K''.map K'.subtype = ⊥ := hdisj.eq_bot
      have hmap : Module.finrank F (K''.map K'.subtype) = Module.finrank F K'' :=
        (K''.equivMapOfInjective K'.subtype K'.injective_subtype).symm.finrank_eq
      rw [hinf, finrank_bot, add_zero, hmap] at h
      exact h
    have hfinK' : Module.finrank F K' = 1 + Module.finrank F K'' := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq L1 K''
      rw [hK''_compl.sup_eq_top, hK''_compl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
      have hv1 : (⟨v, hv_mem⟩ : K') ≠ 0 := fun h0 => hv0 (congrArg Subtype.val h0)
      have hL1 : Module.finrank F L1 = 1 := finrank_span_singleton hv1
      omega
    have hfinV : Module.finrank F V = Module.finrank F K + Module.finrank F K' := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq K K'
      rw [hK'_compl.sup_eq_top, hK'_compl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
      exact h
    omega
  -- Partition the filter by N.comp H.subtype
  let incl : K →ₗ[F] H := Submodule.inclusion hK_le_H
  let exts : Finset (H →ₗ[F] V) := Finset.univ.filter (fun M : H →ₗ[F] V => M.comp incl = L)
  have hpart : Finset.univ.filter (fun N : V →ₗ[F] V => N.comp K.subtype = L) =
      exts.biUnion (fun M => Finset.univ.filter (fun N : V →ₗ[F] V => N.comp H.subtype = M)) := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, exts]
    constructor
    · intro hN
      refine ⟨N.comp H.subtype, ?_, rfl⟩
      ext ⟨x, hx⟩; exact congrArg (fun f => f ⟨x, hx⟩) hN
    · rintro ⟨M, hM, rfl⟩
      ext ⟨x, hx⟩; exact congrArg (fun f => f ⟨x, hx⟩) hM
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_eq_zero fun M _ => sum_kernelEnd_hyperplane H hH_dim M
  · intro M₁ _ M₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro N h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

lemma kernelEnd_of_bijective [Fintype F] {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] (N : V →ₗ[F] V) (hN : Function.Bijective N) :
    kernelEnd N = if N = LinearMap.id then
      (Fintype.card F : ℂ) ^ (Module.finrank F V * (Module.finrank F V - 1) / 2)
    else 0 := by
  set r := Module.finrank F V
  have hpow_inj : Function.Injective (N ^ r) := by
    have : ∀ k : ℕ, Function.Injective (N ^ k) := by
      intro k
      induction k with
      | zero => exact Function.injective_id
      | succ k ih => rw [pow_succ']; exact hN.1.comp ih
    exact this r
  have hker0 : Module.finrank F (LinearMap.ker (N ^ r)) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hpow_inj, finrank_bot]
  by_cases hId : N = LinearMap.id
  · subst hId
    have hker1 : Module.finrank F (LinearMap.ker ((LinearMap.id : V →ₗ[F] V) - LinearMap.id)) = r := by
      rw [sub_self, LinearMap.ker_zero, finrank_top]
    dsimp only [kernelEnd]
    rw [hker0, hker1, add_zero, if_pos rfl, if_pos rfl]
    simp [r]
  · have hlt : Module.finrank F (LinearMap.ker (N - LinearMap.id)) < r := by
      have hne_top : LinearMap.ker (N - LinearMap.id) ≠ ⊤ := by
        intro htop
        apply hId
        ext v
        have hv : v ∈ LinearMap.ker (N - LinearMap.id) := htop ▸ Submodule.mem_top
        exact sub_eq_zero.mp hv
      exact Submodule.finrank_lt hne_top
    dsimp only [kernelEnd]
    rw [hker0, add_zero, if_neg (ne_of_lt hlt), if_neg hId]

/-! ### Left-Inverse Sum Evaluation on Full-Rank Matrices -/

lemma sum_kernel_leftInv [Fintype F] [DecidableEq F] {n r : ℕ}
    (A₀ A : OMA.S_mo_201516.FullRankMat F n r) :
    ∑ B ∈ Finset.univ.filter (fun B : Matrix (Fin r) (Fin n) F => B * A.1 = 1),
      kernelEnd (B * A₀.1).mulVecLin =
    if A = A₀ then
      (Fintype.card F : ℂ) ^ (r * (n - r)) *
        (Fintype.card F : ℂ) ^ (r * (r - 1) / 2)
    else 0 := by
  classical
  -- Decompose (Fin n → F) = range(A.mulVecLin) ⊕ W
  let U : Submodule F (Fin n → F) := LinearMap.range A.1.mulVecLin
  obtain ⟨W, hW_compl⟩ := Submodule.exists_isCompl U
  let eU : (Fin r → F) ≃ₗ[F] U := LinearEquiv.ofInjective A.1.mulVecLin A.2
  let eDom : (Fin n → F) ≃ₗ[F] (Fin r → F) × W :=
    (Submodule.prodEquivOfIsCompl U W hW_compl).symm.trans
      (LinearEquiv.prodCongr eU.symm (LinearEquiv.refl F W))
  have heDom_symm : ∀ (x : Fin r → F) (w : W), eDom.symm (x, w) = A.1.mulVecLin x + w.1 :=
    fun _ _ => rfl
  have heDom_A : ∀ x : Fin r → F, eDom (A.1.mulVecLin x) = (x, 0) := by
    intro x
    apply eDom.symm.injective
    rw [eDom.symm_apply_apply, heDom_symm]
    simp
  -- Matrices B with B * A.1 = 1 correspond bijectively to linear maps C : W →ₗ[F] (Fin r → F)
  -- via B.mulVecLin v = (eDom v).1 + C (eDom v).2
  let P : (Fin r → F) →ₗ[F] (Fin r → F) :=
    (LinearMap.fst F (Fin r → F) W).comp (eDom.toLinearMap.comp A₀.1.mulVecLin)
  let Q : (Fin r → F) →ₗ[F] W :=
    (LinearMap.snd F (Fin r → F) W).comp (eDom.toLinearMap.comp A₀.1.mulVecLin)
  have hbij_B :
      ∑ B ∈ Finset.univ.filter (fun B : Matrix (Fin r) (Fin n) F => B * A.1 = 1),
        kernelEnd (B * A₀.1).mulVecLin =
      ∑ C : W →ₗ[F] (Fin r → F), kernelEnd (P + C.comp Q) := by
    let toC : Matrix (Fin r) (Fin n) F → (W →ₗ[F] (Fin r → F)) :=
      fun B => B.mulVecLin.comp W.subtype
    let fromC : (W →ₗ[F] (Fin r → F)) → Matrix (Fin r) (Fin n) F :=
      fun C => Matrix.toLin'.symm ((LinearMap.fst F (Fin r → F) W + C.comp (LinearMap.snd F (Fin r → F) W)).comp eDom.toLinearMap)
    have hfromC_lin : ∀ C, (fromC C).mulVecLin =
        (LinearMap.fst F (Fin r → F) W + C.comp (LinearMap.snd F (Fin r → F) W)).comp eDom.toLinearMap :=
      fun C => Matrix.toLin'.apply_symm_apply _
    refine Finset.sum_bij (fun B _ => toC B) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro B₁ hB₁ B₂ hB₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB₁ hB₂
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      obtain ⟨⟨x, w⟩, rfl⟩ := eDom.symm.surjective v
      change B₁.mulVecLin (eDom.symm (x, w)) = B₂.mulVecLin (eDom.symm (x, w))
      rw [heDom_symm, map_add, map_add]
      have h1 : B₁.mulVecLin (A.1.mulVecLin x) = x := by
        rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hB₁, Matrix.mulVecLin_one]; rfl
      have h2 : B₂.mulVecLin (A.1.mulVecLin x) = x := by
        rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hB₂, Matrix.mulVecLin_one]; rfl
      have hw : B₁.mulVecLin w.1 = B₂.mulVecLin w.1 := congrArg (fun f => f w) heq
      rw [h1, h2, hw]
    · intro C _
      refine ⟨fromC C, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Matrix.toLin'.injective
        apply LinearMap.ext
        intro x
        change (fromC C * A.1).mulVecLin x = (1 : Matrix (Fin r) (Fin r) F).mulVecLin x
        rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, Matrix.mulVecLin_one, LinearMap.id_apply, hfromC_lin]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, heDom_A, LinearMap.add_apply,
          LinearMap.fst_apply, LinearMap.snd_apply, map_zero, add_zero]
      · apply LinearMap.ext
        intro w
        change (fromC C).mulVecLin w.1 = C w
        rw [hfromC_lin]
        have hew : eDom w.1 = (0, w) := by
          apply eDom.symm.injective
          rw [eDom.symm_apply_apply, heDom_symm]
          simp
        simp [hew]
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      congr 1
      apply LinearMap.ext
      intro x
      rw [Matrix.mulVecLin_mul, LinearMap.comp_apply]
      have hdecomp : A₀.1.mulVecLin x = A.1.mulVecLin (P x) + (Q x).1 := by
        have h1 : eDom (A₀.1.mulVecLin x) = (P x, Q x) := rfl
        have h2 := congrArg eDom.symm h1
        rw [eDom.symm_apply_apply, heDom_symm] at h2
        exact h2
      rw [hdecomp, map_add]
      have hBA : B.mulVecLin (A.1.mulVecLin (P x)) = P x := by
        rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hB, Matrix.mulVecLin_one]; rfl
      rw [hBA]
      rfl
  rw [hbij_B]
  -- Case split on whether Q = 0 (i.e. colspan(A₀) = colspan(A))
  by_cases hQ : Q = 0
  · -- Q = 0: P is bijective, and A₀ = A * P!
    have hA₀_eq : A₀.1.mulVecLin = A.1.mulVecLin.comp P := by
      apply LinearMap.ext
      intro x
      have h1 : eDom (A₀.1.mulVecLin x) = (P x, 0) := by
        show (P x, Q x) = (P x, 0); rw [hQ]; rfl
      have h2 := congrArg eDom.symm h1
      rw [eDom.symm_apply_apply, heDom_symm] at h2
      simpa using h2
    have hP_inj : Function.Injective P := by
      intro x y hxy
      apply A₀.2
      change A₀.1.mulVecLin x = A₀.1.mulVecLin y
      simp only [hA₀_eq, LinearMap.comp_apply, hxy]
    have hP_bij : Function.Bijective P :=
      ⟨hP_inj, LinearMap.injective_iff_surjective.mp hP_inj⟩
    have hP_id_iff : P = LinearMap.id ↔ A = A₀ := by
      constructor
      · intro hP
        apply Subtype.ext
        apply Matrix.toLin'.injective
        change A.1.mulVecLin = A₀.1.mulVecLin
        rw [hA₀_eq, hP, LinearMap.comp_id]
      · rintro rfl
        apply LinearMap.ext
        intro x
        apply A.2
        change A.1.mulVecLin (P x) = A.1.mulVecLin x
        have := congrArg (fun f => f x) hA₀_eq
        exact this.symm
    have hterm : ∀ C : W →ₗ[F] (Fin r → F), kernelEnd (P + C.comp Q) = kernelEnd P := by
      intro C; rw [hQ, LinearMap.comp_zero, add_zero]
    rw [Finset.sum_congr rfl (fun C _ => hterm C), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [kernelEnd_of_bijective P hP_bij, hP_id_iff]
    have hfin_W : Module.finrank F W = n - r := by
      have h1 := eDom.finrank_eq
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
      omega
    have hcard_hom : (Fintype.card (W →ₗ[F] (Fin r → F)) : ℂ) = (Fintype.card F : ℂ) ^ (r * (n - r)) := by
      have hfin_hom : Module.finrank F (W →ₗ[F] (Fin r → F)) = r * (n - r) := by
        rw [Module.finrank_linearMap, hfin_W, Module.finrank_fin_fun]
        ring
      have hnat : Fintype.card (W →ₗ[F] (Fin r → F)) = Fintype.card F ^ (r * (n - r)) := by
        rw [← hfin_hom]; exact Module.card_eq_pow_finrank
      exact_mod_cast hnat
    rw [hcard_hom, Module.finrank_fin_fun]
    split_ifs <;> simp
  · -- Q ≠ 0: so A ≠ A₀, and K = ker Q is a proper subspace!
    have hne : A ≠ A₀ := by
      rintro rfl
      apply hQ
      apply LinearMap.ext
      intro x
      change (eDom (A.1.mulVecLin x)).2 = 0
      rw [heDom_A]
    rw [if_neg hne]
    let K : Submodule F (Fin r → F) := LinearMap.ker Q
    have hK_lt : K < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hQ
      apply LinearMap.ext
      intro x
      have hx : x ∈ K := htop ▸ Submodule.mem_top
      exact hx
    -- Map C ↦ P + C.comp Q lands uniformly on {N | N.comp K.subtype = P.comp K.subtype}
    let L : K →ₗ[F] (Fin r → F) := P.comp K.subtype
    let target : Finset ((Fin r → F) →ₗ[F] (Fin r → F)) :=
      Finset.univ.filter (fun N => N.comp K.subtype = L)
    let Φ : (W →ₗ[F] (Fin r → F)) →ₗ[F] ((Fin r → F) →ₗ[F] (Fin r → F)) :=
      { toFun := fun C => C.comp Q
        map_add' := fun C₁ C₂ => by ext x; simp
        map_smul' := fun c C => by ext x; simp }
    have hrange_Φ : ∀ N : (Fin r → F) →ₗ[F] (Fin r → F),
        N ∈ target ↔ ∃ C : W →ₗ[F] (Fin r → F), P + Φ C = N := by
      intro N
      simp only [target, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hN
        have hker_le : LinearMap.ker Q ≤ LinearMap.ker (N - P) := by
          intro x hx
          have := congrArg (fun f => f ⟨x, hx⟩) hN
          exact sub_eq_zero.mpr this
        -- Factor N - P through range Q ≤ W, then extend to W
        let R := LinearMap.range Q
        obtain ⟨R', hR'_compl⟩ := Submodule.exists_isCompl R
        let eW : W ≃ₗ[F] R × R' := (Submodule.prodEquivOfIsCompl R R' hR'_compl).symm
        let fR : R →ₗ[F] (Fin r → F) :=
          (LinearMap.ker Q).liftQ (N - P) hker_le |>.comp (Q.quotKerEquivRange.symm.toLinearMap)
        let C : W →ₗ[F] (Fin r → F) := fR.comp ((LinearMap.fst F R R').comp eW.toLinearMap)
        refine ⟨C, ?_⟩
        apply LinearMap.ext
        intro x
        have heQx : eW (Q x) = (⟨Q x, ⟨x, rfl⟩⟩, 0) := by
          apply eW.symm.injective
          rw [eW.symm_apply_apply]
          simp [eW]
        have hCQ : C (Q x) = (N - P) x := by
          simp only [C, LinearMap.comp_apply, LinearEquiv.coe_coe, heQx, LinearMap.fst_apply, fR]
          have hq : Q.quotKerEquivRange.symm ⟨Q x, ⟨x, rfl⟩⟩ = (LinearMap.ker Q).mkQ x := by
            apply Q.quotKerEquivRange.injective
            rw [LinearEquiv.apply_symm_apply]
            rfl
          rw [hq]
          rfl
        simp only [LinearMap.add_apply, Φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
          hCQ, LinearMap.sub_apply, add_sub_cancel]
      · rintro ⟨C, rfl⟩
        ext ⟨x, hx⟩
        have hQx : Q x = 0 := hx
        simp [L, Φ, hQx]
    have hfib_card : ∀ N ∈ target,
        (Finset.univ.filter (fun C : W →ₗ[F] (Fin r → F) => P + Φ C = N)).card =
        Fintype.card (LinearMap.ker Φ) := by
      intro N hN
      obtain ⟨C₀, hC₀⟩ := (hrange_Φ N).mp hN
      refine Finset.card_bij
        (fun C hC => (⟨C - C₀, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
          rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
          exact add_left_cancel (hC.trans hC₀.symm)⟩ : LinearMap.ker Φ))
        (fun _ _ => Finset.mem_univ _)
        (fun C₁ _ C₂ _ heq => sub_left_injective (congrArg Subtype.val heq))
        (fun D _ => ⟨D.1 + C₀, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add,
            LinearMap.mem_ker.mp D.2, zero_add, hC₀], by ext; simp⟩)
    -- Group sum by fibers over target
    have hpart : (Finset.univ : Finset (W →ₗ[F] (Fin r → F))) =
        target.biUnion (fun N => Finset.univ.filter (fun C => P + Φ C = N)) := by
      ext C
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨P + Φ C, (hrange_Φ (P + Φ C)).mpr ⟨C, rfl⟩, rfl⟩
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion]
    · have hinner : ∀ N ∈ target,
          ∑ C ∈ Finset.univ.filter (fun C : W →ₗ[F] (Fin r → F) => P + Φ C = N), kernelEnd (P + C.comp Q) =
          (Fintype.card (LinearMap.ker Φ) : ℂ) * kernelEnd N := by
        intro N hN
        have hconst : ∀ C ∈ Finset.univ.filter (fun C : W →ₗ[F] (Fin r → F) => P + Φ C = N),
            kernelEnd (P + C.comp Q) = kernelEnd N := fun C hC => by
          have hEq : P + C.comp Q = N := (Finset.mem_filter.mp hC).2
          rw [hEq]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib_card N hN]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      dsimp only [target]
      rw [sum_kernelEnd_proper_subspace K hK_lt L, mul_zero]
    · intro N₁ _ N₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro C h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)

/-! ### Extending a Full-Row-Rank Matrix to GL(n, F) and Closing the Main Theorem -/

lemma exists_gl_topRows [Fintype F] [DecidableEq F] {n r : ℕ} (hrn : r ≤ n)
    (B : Matrix (Fin r) (Fin n) F) (A : Matrix (Fin n) (Fin r) F) (hBA : B * A = 1) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) F,
      ∀ (i : Fin r) (j : Fin n), (g : Matrix (Fin n) (Fin n) F) (Fin.castLE hrn i) j = B i j := by
  classical
  -- The rows of B (i.e. columns of Bᵀ) are linearly independent since Aᵀ * Bᵀ = 1
  let rows : Fin r → (Fin n → F) := fun i => B i
  have hli : LinearIndependent F rows := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 : ∀ j : Fin n, (∑ k : Fin r, c k * B k j) = 0 := fun j => by
      have := congrFun hc j
      simpa [Finset.sum_apply, rows] using this
    have h2 : ∑ j : Fin n, (∑ k : Fin r, c k * B k j) * A j i = 0 := by
      simp [h1]
    have h3 : ∑ j : Fin n, (∑ k : Fin r, c k * B k j) * A j i =
        ∑ k : Fin r, c k * (B * A) k i := by
      simp_rw [Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h3, hBA] at h2
    simpa [Matrix.one_apply] using h2
  -- Extend rows to a basis of Fin n → F via a complement of span(rows)
  let S : Submodule F (Fin n → F) := Submodule.span F (Set.range rows)
  obtain ⟨C, hC_compl⟩ := Submodule.exists_isCompl S
  have hfinS : Module.finrank F S = r := by
    have := finrank_span_eq_card hli
    simpa [S] using this
  have hfinC : Module.finrank F C = n - r := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S C
    rw [hC_compl.sup_eq_top, hC_compl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun, hfinS] at h
    omega
  let bC : Module.Basis (Fin (n - r)) F C :=
    (Module.finBasis F C).reindex (finCongr hfinC)
  let M : Matrix (Fin n) (Fin n) F := fun i =>
    if hi : i.1 < r then rows ⟨i.1, hi⟩ else (bC ⟨i.1 - r, by omega⟩).1
  have hli_M : LinearIndependent F (fun i : Fin n => M i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum_split :
        (∑ j : Fin n, c j • M j) =
        (∑ k : Fin r, c (Fin.castLE hrn k) • rows k) +
        (∑ l : Fin (n - r), c ⟨r + l.1, by omega⟩ • (bC l).1) := by
      have hpart : (Finset.univ : Finset (Fin n)) =
          (Finset.univ.image (Fin.castLE hrn)) ∪
          (Finset.univ.image (fun l : Fin (n - r) => (⟨r + l.1, by omega⟩ : Fin n))) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
        by_cases hj : j.1 < r
        · left; exact ⟨⟨j.1, hj⟩, by apply Fin.ext; rfl⟩
        · right; exact ⟨⟨j.1 - r, by omega⟩, by apply Fin.ext; dsimp; omega⟩
      have hdisj : Disjoint (Finset.univ.image (Fin.castLE hrn))
          (Finset.univ.image (fun l : Fin (n - r) => (⟨r + l.1, by omega⟩ : Fin n))) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨l, _, hl⟩ := Finset.mem_image.mp h2
        have := congrArg Fin.val hl
        dsimp at this; omega
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective hrn h),
        Finset.sum_image (fun a _ b _ h => by
          have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hk : (Fin.castLE hrn k).1 < r := k.2
        simp [M, hk]
      · refine Finset.sum_congr rfl fun l _ => ?_
        have hl : ¬ r + l.1 < r := by omega
        have hsub : (⟨r + l.1 - r, by omega⟩ : Fin (n - r)) = l := by apply Fin.ext; dsimp; omega
        simp [M, hl, hsub]
    rw [hsum_split] at hc
    have hmemS : (∑ k : Fin r, c (Fin.castLE hrn k) • rows k) ∈ S :=
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hmemC : (∑ l : Fin (n - r), c ⟨r + l.1, by omega⟩ • (bC l).1) ∈ C :=
      Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (bC l).2
    have hS0 : (∑ k : Fin r, c (Fin.castLE hrn k) • rows k) = 0 := by
      have hneg : (∑ k : Fin r, c (Fin.castLE hrn k) • rows k) =
          -(∑ l : Fin (n - r), c ⟨r + l.1, by omega⟩ • (bC l).1) := eq_neg_of_add_eq_zero_left hc
      have hboth : (∑ k : Fin r, c (Fin.castLE hrn k) • rows k) ∈ S ⊓ C :=
        ⟨hmemS, hneg ▸ C.neg_mem hmemC⟩
      rw [hC_compl.disjoint.eq_bot] at hboth
      exact hboth
    have hC0 : (∑ l : Fin (n - r), c ⟨r + l.1, by omega⟩ • (bC l).1) = 0 := by
      rw [hS0, zero_add] at hc; exact hc
    by_cases hi : i.1 < r
    · have h0 := Fintype.linearIndependent_iff.mp hli (fun k => c (Fin.castLE hrn k)) hS0 ⟨i.1, hi⟩
      have heq : Fin.castLE hrn ⟨i.1, hi⟩ = i := by apply Fin.ext; rfl
      rwa [heq] at h0
    · have hC0' : (∑ l : Fin (n - r), c ⟨r + l.1, by omega⟩ • bC l) = 0 := by
        apply Subtype.ext
        simpa [AddSubmonoidClass.coe_finset_sum] using hC0
      have h0 := Fintype.linearIndependent_iff.mp bC.linearIndependent
        (fun l => c ⟨r + l.1, by omega⟩) hC0' ⟨i.1 - r, by omega⟩
      have heq : (⟨r + (i.1 - r), by omega⟩ : Fin n) = i := by apply Fin.ext; dsimp; omega
      rwa [heq] at h0
  have hMT_inj : Function.Injective M.transpose.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum : (∑ i : Fin n, c i • M i) = 0 := by
      ext j
      have hj := congrFun hc j
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
        Finset.sum_apply, mul_comm] using hj
    ext i
    exact Fintype.linearIndependent_iff.mp hli_M c hsum i
  have hMT_bij : Function.Bijective M.transpose.mulVecLin :=
    ⟨hMT_inj, LinearMap.injective_iff_surjective.mp hMT_inj⟩
  let eMT : (Fin n → F) ≃ₗ[F] (Fin n → F) := LinearEquiv.ofBijective M.transpose.mulVecLin hMT_bij
  let N : Matrix (Fin n) (Fin n) F := (Matrix.toLin'.symm eMT.symm.toLinearMap).transpose
  have hNM : N * M = 1 := by
    have h1 : M.transpose * N.transpose = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro x
      rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply]
      dsimp only [N]
      rw [Matrix.transpose_transpose, Matrix.toLin'.apply_symm_apply]
      exact eMT.apply_symm_apply x
    have h2 := congrArg Matrix.transpose h1
    simpa [Matrix.transpose_mul] using h2
  have hMN : M * N = 1 := by
    have h1 : N.transpose * M.transpose = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro x
      rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply]
      dsimp only [N]
      rw [Matrix.transpose_transpose, Matrix.toLin'.apply_symm_apply]
      exact eMT.symm_apply_apply x
    have h2 := congrArg Matrix.transpose h1
    simpa [Matrix.transpose_mul] using h2
  refine ⟨⟨M, N, hMN, hNM⟩, ?_⟩
  intro i j
  have hi : (Fin.castLE hrn i).1 < r := i.2
  simp [M, hi, rows]

lemma sum_leftInv_eq_zero [Fintype F] [DecidableEq F] {n r : ℕ} (hrn : r ≤ n)
    (W : Submodule ℂ (OMA.S_mo_201516.FullRankMat F n r → ℂ))
    (hW : ∀ g : Matrix.GeneralLinearGroup (Fin n) F, ∀ f ∈ W, OMA.S_mo_201516.actVec g f ∈ W)
    (hker : W ≤ LinearMap.ker (OMA.S_mo_201516.mapT hrn))
    (f : OMA.S_mo_201516.FullRankMat F n r → ℂ) (hf : f ∈ W)
    (B : Matrix (Fin r) (Fin n) F) :
    ∑ A ∈ Finset.univ.filter (fun A : OMA.S_mo_201516.FullRankMat F n r => B * A.1 = 1), f A = 0 := by
  classical
  by_cases hne : (Finset.univ.filter (fun A : OMA.S_mo_201516.FullRankMat F n r => B * A.1 = 1)).Nonempty
  · obtain ⟨A₀, hA₀⟩ := hne
    have hBA₀ : B * A₀.1 = 1 := (Finset.mem_filter.mp hA₀).2
    obtain ⟨g, hg⟩ := exists_gl_topRows hrn B A₀.1 hBA₀
    have hgf : OMA.S_mo_201516.actVec g f ∈ LinearMap.ker (OMA.S_mo_201516.mapT hrn) :=
      hker (hW g f hf)
    have h0 : OMA.S_mo_201516.mapT hrn (OMA.S_mo_201516.actVec g f) 1 = 0 :=
      congrFun hgf 1
    simp only [OMA.S_mo_201516.mapT, LinearMap.coe_mk, AddHom.coe_mk,
      OMA.S_mo_201516.actVec, Units.val_one] at h0
    -- Reindex A ↦ actMat g A
    have hreindex :
        (∑ A : OMA.S_mo_201516.FullRankMat F n r,
          if OMA.S_mo_201516.topRows hrn A.1 = 1 then f (OMA.S_mo_201516.actMat g⁻¹ A) else 0) =
        ∑ A : OMA.S_mo_201516.FullRankMat F n r,
          if B * A.1 = 1 then f A else 0 := by
      refine Fintype.sum_equiv
        { toFun := OMA.S_mo_201516.actMat g⁻¹
          invFun := OMA.S_mo_201516.actMat g
          left_inv := fun A => by
            apply Subtype.ext
            simp [OMA.S_mo_201516.actMat, ← Matrix.mul_assoc]
          right_inv := fun A => by
            apply Subtype.ext
            simp [OMA.S_mo_201516.actMat, ← Matrix.mul_assoc] }
        _ _ (fun A => ?_)
      dsimp only [Equiv.coe_fn_mk]
      have htop : OMA.S_mo_201516.topRows hrn A.1 = B * (OMA.S_mo_201516.actMat g⁻¹ A).1 := by
        ext i j
        simp only [OMA.S_mo_201516.topRows, OMA.S_mo_201516.actMat]
        have hmul : (g : Matrix (Fin n) (Fin n) F) * ((↑g⁻¹ : Matrix (Fin n) (Fin n) F) * A.1) = A.1 := by
          rw [← Matrix.mul_assoc]; simp
        have hentry := congrFun (congrFun hmul (Fin.castLE hrn i)) j
        rw [← hentry, Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hg i k]
      rw [htop]
    rw [hreindex, ← Finset.sum_filter] at h0
    exact h0
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]

theorem main_proof {F : Type} [Field F] [Fintype F] [DecidableEq F] {n r : ℕ}
    (hrn : r ≤ n) (W : Submodule ℂ (OMA.S_mo_201516.FullRankMat F n r → ℂ))
    (hW : ∀ g : Matrix.GeneralLinearGroup (Fin n) F, ∀ f ∈ W, OMA.S_mo_201516.actVec g f ∈ W)
    (hker : W ≤ LinearMap.ker (OMA.S_mo_201516.mapT hrn)) :
    W = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro f hf
  ext A₀
  have hsum0 : ∑ B : Matrix (Fin r) (Fin n) F,
      kernelEnd (B * A₀.1).mulVecLin *
        (∑ A ∈ Finset.univ.filter (fun A : OMA.S_mo_201516.FullRankMat F n r => B * A.1 = 1), f A) = 0 := by
    refine Finset.sum_eq_zero fun B _ => ?_
    rw [sum_leftInv_eq_zero hrn W hW hker f hf B, mul_zero]
  have hswap :
      (∑ B : Matrix (Fin r) (Fin n) F,
        kernelEnd (B * A₀.1).mulVecLin *
          (∑ A ∈ Finset.univ.filter (fun A : OMA.S_mo_201516.FullRankMat F n r => B * A.1 = 1), f A)) =
      ∑ A : OMA.S_mo_201516.FullRankMat F n r,
        (∑ B ∈ Finset.univ.filter (fun B : Matrix (Fin r) (Fin n) F => B * A.1 = 1),
          kernelEnd (B * A₀.1).mulVecLin) * f A := by
    simp_rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    split_ifs <;> simp
  rw [hswap] at hsum0
  simp_rw [sum_kernel_leftInv A₀] at hsum0
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum0
  have hq_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcoeff_ne : (Fintype.card F : ℂ) ^ (r * (n - r)) *
      (Fintype.card F : ℂ) ^ (r * (r - 1) / 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hq_ne) (pow_ne_zero _ hq_ne)
  exact (mul_eq_zero.mp hsum0).resolve_left hcoeff_ne

end NilpotentUtils

end OMA.X_mo_201516

theorem OMA.solution : type_of% @OMA.S_mo_201516.main :=
  fun _ hrn W hW hker => OMA.X_mo_201516.main_proof hrn W hW hker
