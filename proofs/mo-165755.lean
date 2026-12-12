import OMAStatements.S_mo_165755
import Mathlib

namespace OMA.W2659
open OMA.S_mo_165755

abbrev ringOf {K : Type} (R : CommRingData K) : CommRing K :=
  letI : Add K := ⟨R.add⟩
  letI : Mul K := ⟨R.mul⟩
  letI : Neg K := ⟨R.neg⟩
  letI : Zero K := ⟨R.zero⟩
  letI : One K := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc R.mul_comm R.one_mul R.left_distrib

abbrev grpOf {K M : Type} {R : CommRingData K} (Mod : ModData R M) : AddCommGroup M :=
  letI : Add M := ⟨Mod.add⟩
  letI : Neg M := ⟨Mod.neg⟩
  letI : Zero M := ⟨Mod.zero⟩
  { AddGroup.ofLeftAxioms Mod.add_assoc Mod.zero_add
      (fun a => (Mod.add_comm _ _).trans (Mod.add_neg a)) with
    add_comm := Mod.add_comm }

abbrev modOf {K M : Type} {R : CommRingData K} (Mod : ModData R M) :
    @Module K M (ringOf R).toSemiring (grpOf Mod).toAddCommMonoid :=
  letI := ringOf R
  letI := grpOf Mod
  letI : SMul K M := ⟨Mod.smul⟩
  Module.ofMinimalAxioms Mod.smul_add Mod.add_smul Mod.smul_mul Mod.smul_one

theorem msum_eq {K M : Type} {R : CommRingData K} (Mod : ModData R M) :
    ∀ {n : Nat} (f : Fin n → M), msum Mod f = @Finset.sum _ _ (grpOf Mod).toAddCommMonoid Finset.univ f := by
  let _ := grpOf Mod
  intro n
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f
    rw [Fin.sum_univ_castSucc, ← ih]
    rfl

theorem natK_eq {K : Type} (R : CommRingData K) (n : Nat) :
    natK R n = @Nat.cast K (ringOf R).toNatCast n := by
  let _ := ringOf R
  induction n with
  | zero => exact (Nat.cast_zero (R := K)).symm
  | succ n ih =>
    rw [Nat.cast_succ, ← ih]
    rfl

theorem rey_eq {K M : Type} {R : CommRingData K} (Mod : ModData R M)
    {n : Nat} (G : FinGrp n) (A : RightModAction Mod G) (φ : CharData R G)
    (invN : K) (x : M) :
    reynolds Mod G A φ invN x =
      (letI := ringOf R; letI := grpOf Mod; letI := modOf Mod;
        invN • ∑ g, φ.val (G.inv g) • A.act x g) := by
  unfold reynolds
  rw [msum_eq]
  rfl

theorem absP {K M : Type} [CommRing K] [AddCommGroup M] [Module K M] {n : ℕ}
    (one : Fin n) (mul : Fin n → Fin n → Fin n) (inv : Fin n → Fin n)
    (mul_assoc' : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (one_mul' : ∀ a, mul one a = a) (mul_one' : ∀ a, mul a one = a)
    (inv_mul : ∀ a, mul (inv a) a = one) (mul_inv : ∀ a, mul a (inv a) = one)
    (φ : Fin n → K) (φ1 : φ one = 1) (φm : ∀ g h, φ (mul g h) = φ g * φ h)
    (act : M → Fin n → M) (a1 : ∀ x, act x one = x)
    (am : ∀ x g h, act (act x g) h = act x (mul g h))
    (aadd : ∀ x y g, act (x + y) g = act x g + act y g)
    (asmul : ∀ (a : K) x g, act (a • x) g = a • act x g)
    (invN : K) (hN : invN * (n : K) = 1)
    (P : M → M) (hP : ∀ x, P x = invN • ∑ g, φ (inv g) • act x g) :
    (∀ x h, act (P x) h = φ h • P x) ∧
    (∀ x, (∀ g, act x g = φ g • x) → P x = x) ∧
    (∀ x y, P (x + y) = P x + P y) ∧
    (∀ (c : K) x, P (c • x) = c • P x) ∧
    (∀ x g, P (act x g) = φ g • P x) := by
  have hinv : ∀ g, φ (inv g) * φ g = 1 := fun g => by rw [← φm, inv_mul, φ1]
  let eR : Fin n → Fin n ≃ Fin n := fun h =>
    ⟨fun g => mul g h, fun g => mul g (inv h),
      fun g => by simp only [mul_assoc', mul_inv, mul_one'],
      fun g => by simp only [mul_assoc', inv_mul, mul_one']⟩
  let eL : Fin n → Fin n ≃ Fin n := fun g =>
    ⟨fun h => mul g h, fun h => mul (inv g) h,
      fun h => by simp only [← mul_assoc', inv_mul, one_mul'],
      fun h => by simp only [← mul_assoc', mul_inv, one_mul']⟩
  let actL : Fin n → M →ₗ[K] M := fun h =>
    { toFun := fun x => act x h
      map_add' := fun x y => aadd x y h
      map_smul' := fun c x => asmul c x h }
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x h
    rw [hP]
    have step : act (invN • ∑ g, φ (inv g) • act x g) h =
        invN • ∑ g, φ (inv g) • act x (mul g h) := by
      show actL h (invN • ∑ g, φ (inv g) • act x g) = _
      rw [map_smul, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      rw [map_smul]
      show _ • act (act x g) h = _
      rw [am]
    have e : ∑ g, φ (inv g) • act x g = ∑ g, φ (inv (mul g h)) • act x (mul g h) :=
      (Equiv.sum_comp (eR h) (fun g => φ (inv g) • act x g)).symm
    rw [step, e, smul_comm (φ h)]
    conv_rhs => rw [Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [smul_smul]
    congr 1
    have A := hinv g
    have B := hinv (mul g h)
    rw [φm] at B
    linear_combination (-(φ (inv g))) * B + (φ (inv (mul g h)) * φ h) * A
  · intro x hx
    rw [hP]
    simp only [hx, smul_smul, hinv, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, hN, one_smul]
  · intro x y
    simp only [hP, aadd, smul_add, Finset.sum_add_distrib]
  · intro c x
    simp only [hP, asmul, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro g _
    congr 1
    ring
  · intro x g
    simp only [hP]
    have e : ∑ h, φ (inv h) • act x h = ∑ h, φ (inv (mul g h)) • act x (mul g h) :=
      (Equiv.sum_comp (eL g) (fun h => φ (inv h) • act x h)).symm
    rw [e, smul_comm (φ g)]
    conv_rhs => rw [Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro h _
    rw [am, smul_smul]
    congr 1
    have A := hinv h
    have B := hinv (mul g h)
    rw [φm] at B
    linear_combination (-(φ (inv h))) * B + (φ (inv (mul g h)) * φ g) * A

theorem absOrth {K M : Type} [CommRing K] [AddCommGroup M] [Module K M] {n : ℕ}
    (act : M → Fin n → M) (φ ψ : Fin n → K) (P Q : M → M)
    (hQ : ∀ x h, act (Q x) h = ψ h • Q x)
    (hPs : ∀ (c : K) x, P (c • x) = c • P x)
    (hPa : ∀ x g, P (act x g) = φ g • P x)
    (g₀ : Fin n) (dinv : K) (hd : dinv * (φ g₀ + -ψ g₀) = 1) (x : M) : P (Q x) = 0 := by
  have h1 : φ g₀ • P (Q x) = ψ g₀ • P (Q x) := by rw [← hPa, hQ, hPs]
  calc P (Q x) = (1 : K) • P (Q x) := (one_smul _ _).symm
    _ = (dinv * (φ g₀ + -ψ g₀)) • P (Q x) := by rw [hd]
    _ = 0 := by rw [mul_smul, add_smul, neg_smul, h1, add_neg_cancel, smul_zero]

theorem absAbsorb {K M₂ M₃ : Type} [CommRing K] [AddCommGroup M₂] [Module K M₂]
    [AddCommGroup M₃] [Module K M₃] {n₂ n₃ : ℕ}
    (one : Fin n₂) (mul : Fin n₂ → Fin n₂ → Fin n₂) (inv : Fin n₂ → Fin n₂)
    (inv_mul : ∀ a, mul (inv a) a = one)
    (φ₂ : Fin n₂ → K) (φ1 : φ₂ one = 1) (φm : ∀ g h, φ₂ (mul g h) = φ₂ g * φ₂ h)
    (φ₃ : Fin n₃ → K)
    (act₂ : M₂ → Fin n₂ → M₂) (act₃ : M₃ → Fin n₃ → M₃)
    (inv₂ : K) (hN : inv₂ * (n₂ : K) = 1) (ι : Fin n₂ → Fin n₃)
    (D : M₂ → M₃) (hDa : ∀ x y, D (x + y) = D x + D y) (hDs : ∀ (c : K) x, D (c • x) = c • D x)
    (hφ : ∀ g, φ₃ (ι g) = φ₂ g) (hD : ∀ y g, D (act₂ y g) = act₃ (D y) (ι g))
    (P₂ : M₂ → M₂) (hP₂ : ∀ x, P₂ x = inv₂ • ∑ g, φ₂ (inv g) • act₂ x g)
    (P₃ : M₃ → M₃) (hPadd : ∀ x y, P₃ (x + y) = P₃ x + P₃ y)
    (hPs : ∀ (c : K) x, P₃ (c • x) = c • P₃ x)
    (hPa : ∀ x g, P₃ (act₃ x g) = φ₃ g • P₃ x) (y : M₂) :
    P₃ (D (P₂ y)) = P₃ (D y) := by
  have hinv : ∀ g, φ₂ (inv g) * φ₂ g = 1 := fun g => by rw [← φm, inv_mul, φ1]
  let DL : M₂ →ₗ[K] M₃ := { toFun := D, map_add' := hDa, map_smul' := hDs }
  let PL : M₃ →ₗ[K] M₃ := { toFun := P₃, map_add' := hPadd, map_smul' := hPs }
  have e : ∀ g, PL (DL (act₂ y g)) = φ₂ g • P₃ (D y) := fun g => by
    show P₃ (D (act₂ y g)) = _
    rw [hD, hPa, hφ]
  rw [hP₂]
  show PL (DL (inv₂ • ∑ g, φ₂ (inv g) • act₂ y g)) = _
  simp only [map_smul, map_sum, e, smul_smul, hinv, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, hN, one_smul, one_smul]

theorem absNil {K M₃ : Type} [CommRing K] [AddCommGroup M₃] [Module K M₃] {n₃ : ℕ}
    (φ₃ : Fin n₃ → K) (act₃ : M₃ → Fin n₃ → M₃) (half : K) (hh : (1 + 1) * half = 1)
    (P₃ : M₃ → M₃) (hPa : ∀ x g, P₃ (act₃ x g) = φ₃ g • P₃ x)
    (τ : Fin n₃) (hτ : φ₃ τ = -1) (z : M₃) (hz : act₃ z τ = z) : P₃ z = 0 := by
  have h1 : P₃ z = -P₃ z := by
    conv_lhs => rw [← hz, hPa, hτ, neg_smul, one_smul]
  have h2 : P₃ z + P₃ z = 0 := by
    nth_rewrite 1 [h1]; exact neg_add_cancel _
  calc P₃ z = (1 : K) • P₃ z := (one_smul _ _).symm
    _ = (half * (1 + 1)) • P₃ z := by rw [mul_comm, hh]
    _ = 0 := by rw [mul_smul, add_smul, one_smul, h2, smul_zero]

theorem p2core {K M : Type} (R : CommRingData K) (Mod : ModData R M)
    (n : Nat) (G : FinGrp n) (A : RightModAction Mod G)
    (φ : CharData R G) (invN : K) (hN : R.mul invN (natK R n) = R.one) :
    (∀ x, IsCharInv A φ (reynolds Mod G A φ invN x)) ∧
    (∀ x, IsCharInv A φ x → reynolds Mod G A φ invN x = x) ∧
    (∀ x y, reynolds Mod G A φ invN (Mod.add x y) =
        Mod.add (reynolds Mod G A φ invN x) (reynolds Mod G A φ invN y)) ∧
    (∀ c x, reynolds Mod G A φ invN (Mod.smul c x) =
        Mod.smul c (reynolds Mod G A φ invN x)) ∧
    (∀ x g, reynolds Mod G A φ invN (A.act x g) =
        Mod.smul (φ.val g) (reynolds Mod G A φ invN x)) := by
  rw [natK_eq] at hN
  exact @absP K M (ringOf R) (grpOf Mod) (modOf Mod) n G.one G.mul G.inv G.mul_assoc G.one_mul
    G.mul_one G.inv_mul G.mul_inv φ.val φ.val_one φ.val_mul A.act A.act_one A.act_mul A.act_add
    A.act_smul invN hN (reynolds Mod G A φ invN) (rey_eq Mod G A φ invN)

theorem snoc1 {E : Type} {k : Nat} (T : (Fin k → E) → (Fin k → E)) (v : Fin (k + 1) → E) (z : E) :
    stabMap T (fun j => if j = Fin.last k then z else v j) =
      fun j => if j = Fin.last k then z else stabMap T v j := by
  funext j
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp [stabMap]
  · simp [stabMap, Fin.castSucc_ne_last]

theorem snoc2 {E : Type} {k : Nat} (T : (Fin k → E) → (Fin k → E)) (v : Fin (k + 1) → E) (z : E)
    (i : Fin k) :
    stabMap T (fun j => if j = i.castSucc then z else v j) =
      fun j => Fin.lastCases (v (Fin.last k))
        (fun l => T (fun j => if j = i then z else v j.castSucc) l) j := by
  funext j
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp [stabMap, (Fin.castSucc_lt_last i).ne']
  · simp [stabMap, (Fin.castSucc_lt_last i).ne']

theorem snoc3 {E : Type} {k : Nat} (w : Fin k → E) (e z : E) (i : Fin k) :
    (fun j : Fin (k + 1) => Fin.lastCases e (fun l => (fun j => if j = i then z else w j) l) j) =
      fun j => if j = i.castSucc then z
        else (fun j : Fin (k + 1) => Fin.lastCases e (fun l => w l) j) j := by
  funext j
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp [(Fin.castSucc_lt_last i).ne']
  · simp

theorem p1 (K E : Type) (R : CommRingData K) (ModE : ModData R E) (k : Nat) :
      IsTensorial ModE k id ∧
      (∀ T₁ T₂, IsTensorial ModE k T₁ → IsTensorial ModE k T₂ →
        IsTensorial ModE k (fun v => T₁ (T₂ v))) ∧
      (∀ T, IsTensorial ModE k T → IsTensorial ModE (k + 1) (stabMap T)) ∧
      (∀ (T₁ T₂ : (Fin k → E) → (Fin k → E)) (v : Fin (k + 1) → E), stabMap (fun w => T₁ (T₂ w)) v = stabMap T₁ (stabMap T₂ v)) := by
  refine ⟨fun α h => h, fun T₁ T₂ h1 h2 α hα => h2 _ (h1 α hα), ?_, ?_⟩
  · intro T hT α hα
    have hβ : ∀ e : E, IsMultilinear ModE k
        (fun w => α (fun j : Fin (k + 1) => Fin.lastCases e (fun l => w l) j)) := by
      intro e
      constructor
      · intro w i x y
        show α _ = R.add (α _) (α _)
        rw [snoc3, snoc3, snoc3]
        exact hα.1 _ i.castSucc x y
      · intro w i a x
        show α _ = R.mul a (α _)
        rw [snoc3, snoc3]
        exact hα.2 _ i.castSucc a x
    constructor
    · intro v i x y
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · show α _ = R.add (α _) (α _)
        rw [snoc1, snoc1, snoc1]
        exact hα.1 _ _ x y
      · show α _ = R.add (α _) (α _)
        rw [snoc2, snoc2, snoc2]
        exact (hT _ (hβ (v (Fin.last k)))).1 (fun j => v j.castSucc) i' x y
    · intro v i a x
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · show α _ = R.mul a (α _)
        rw [snoc1, snoc1]
        exact hα.2 _ _ a x
      · show α _ = R.mul a (α _)
        rw [snoc2, snoc2]
        exact (hT _ (hβ (v (Fin.last k)))).2 (fun j => v j.castSucc) i' a x
  · intro T₁ T₂ v
    funext j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [stabMap]
    · simp [stabMap]

end OMA.W2659

open OMA.S_mo_165755 OMA.W2659 in
theorem OMA.solution : type_of% @OMA.S_mo_165755.main := by
  refine ⟨p1, ?_, ?_, ?_⟩
  · intro K M R Mod n G A φ invN hN
    obtain ⟨ha, hb, hc, hd, he⟩ := p2core R Mod n G A φ invN hN
    refine ⟨ha, hb, fun x => hb _ (ha x), hc, hd, he, ?_⟩
    intro ψ g₀ dinv hdinv x
    exact @absOrth K M (ringOf R) (grpOf Mod) (modOf Mod) n A.act φ.val ψ.val
      (reynolds Mod G A φ invN) (reynolds Mod G A ψ invN)
      (p2core R Mod n G A ψ invN hN).1 hd he g₀ dinv hdinv x
  · intro K M₁ M₂ M₃ R Mod₂ Mod₃ n₂ n₃ G₂ G₃ A₂ A₃ φ₂ φ₃ inv₂ inv₃ half ι D₁ D₂ h2 h3 hh hDa hDs hφ hD
    obtain ⟨ha, hb, hc, hd, he⟩ := p2core R Mod₃ n₃ G₃ A₃ φ₃ inv₃ h3
    rw [natK_eq] at h2
    have abs : ∀ y, reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (reynolds Mod₂ G₂ A₂ φ₂ inv₂ y)) =
        reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ y) :=
      @absAbsorb K M₂ M₃ (ringOf R) (grpOf Mod₂) (modOf Mod₂) (grpOf Mod₃) (modOf Mod₃) n₂ n₃
        G₂.one G₂.mul G₂.inv G₂.inv_mul φ₂.val φ₂.val_one φ₂.val_mul φ₃.val A₂.act A₃.act
        inv₂ h2 ι D₂ hDa hDs hφ hD (reynolds Mod₂ G₂ A₂ φ₂ inv₂) (rey_eq Mod₂ G₂ A₂ φ₂ inv₂)
        (reynolds Mod₃ G₃ A₃ φ₃ inv₃) hc hd he
    refine ⟨abs, ?_⟩
    intro τ hτ x hx
    rw [abs]
    exact @absNil K M₃ (ringOf R) (grpOf Mod₃) (modOf Mod₃) n₃ φ₃.val A₃.act half hh
      (reynolds Mod₃ G₃ A₃ φ₃ inv₃) he τ hτ _ hx
  · intro K R half hh hne
    let _ := ringOf R
    have hh' : half * (1 + 1) = 1 := hh
    have hne' : (1 : K) ≠ 0 := hne
    intro P_sgn P_triv hess
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · funext u v
      show half * ((0 + 1 * (u * v)) + (-1) * (v * u)) = 0
      ring
    · funext u v
      show half * ((0 + 1 * (u * v)) + 1 * (v * u)) = u * v
      linear_combination (u * v) * hh'
    · show half * ((0 + 1 * ((1 : K) * 1)) + 1 * ((1 : K) * 1)) ≠ 0
      have e : half * ((0 + 1 * ((1 : K) * 1)) + 1 * ((1 : K) * 1)) = 1 := by
        linear_combination hh'
      rw [e]
      exact hne'
    · intro α
      funext u v
      show half * ((0 + 1 * (half * ((0 + 1 * α u v) + 1 * α v u))) +
        (-1) * (half * ((0 + 1 * α v u) + 1 * α u v))) = 0
      ring
    · intro α
      funext u v
      show half * ((0 + 1 * α u v) + (-1) * α v u) + half * ((0 + 1 * α u v) + 1 * α v u) = α u v
      linear_combination (α u v) * hh'
