import OMAStatements.S_mo_504791
import Mathlib

namespace OMA.MO504791

open Polynomial

/-- The underlying abelian group: finitely supported integer functions on `ℕ × ℕ`
(basis `b_{k,j}`). -/
abbrev M0 : Type := (ℕ × ℕ) →₀ ℤ

/-- Weights of the shift: `y b_{k,1} = 2^k b_{k,0}`, `y b_{k,j+1} = b_{k,j}` for `j ≥ 1`. -/
def wt (p : ℕ × ℕ) : ℤ := if p.2 = 0 then 2 ^ p.1 else 1

/-- The operator `y`: `(Y f)(k, j) = wt(k, j) * f(k, j + 1)`. -/
noncomputable def Y : M0 →ₗ[ℤ] M0 where
  toFun f := Finsupp.ofSupportFinite (fun p => wt p * f (p.1, p.2 + 1)) (by
    refine Set.Finite.subset
      ((f.support.finite_toSet).image (fun q : ℕ × ℕ => (q.1, q.2 - 1))) ?_
    intro p hp
    have hp' : wt p * f (p.1, p.2 + 1) ≠ 0 := hp
    exact ⟨(p.1, p.2 + 1),
      Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hp')), by simp⟩)
  map_add' f g := by
    ext p
    simp [Finsupp.ofSupportFinite_coe, mul_add]
  map_smul' c f := by
    ext p
    simp [Finsupp.ofSupportFinite_coe]
    ring

theorem Y_apply (f : M0) (p : ℕ × ℕ) : Y f p = wt p * f (p.1, p.2 + 1) := rfl

/-- `M0` as a module over `ℤ[y]`. -/
abbrev M : Type := Module.AEval' Y

/-- Coefficients of an element of `M`. -/
noncomputable def co (m : M) (p : ℕ × ℕ) : ℤ := (Module.AEval'.of Y).symm m p

theorem co_add (m n : M) (p : ℕ × ℕ) : co (m + n) p = co m p + co n p := by
  simp [co]

theorem co_sub (m n : M) (p : ℕ × ℕ) : co (m - n) p = co m p - co n p := by
  simp [co]

theorem co_X_smul (m : M) (p : ℕ × ℕ) : co ((X : ℤ[X]) • m) p = wt p * co m (p.1, p.2 + 1) := by
  unfold co
  rw [Module.AEval'.of_symm_X_smul]
  rfl

theorem co_C_smul (a : ℤ) (m : M) (p : ℕ × ℕ) : co ((C a : ℤ[X]) • m) p = a * co m p := by
  unfold co
  rw [Module.AEval.C_smul]
  simp

theorem co_sum (t : Finset ℕ) (f : ℕ → M) (p : ℕ × ℕ) :
    co (∑ i ∈ t, f i) p = ∑ i ∈ t, co (f i) p := by
  induction t using Finset.induction_on with
  | empty => simp [co]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, co_add, ih]

/-- `I = (2)` and `J = (y)` in `ℤ[y]`. -/
noncomputable abbrev I : Ideal ℤ[X] := Ideal.span {(C 2 : ℤ[X])}
noncomputable abbrev J : Ideal ℤ[X] := Ideal.span {(X : ℤ[X])}

theorem dvd_co {j : ℕ} {n : M} (hn : n ∈ (I ^ j • ⊤ : Submodule ℤ[X] M)) (p : ℕ × ℕ) :
    (2 : ℤ) ^ j ∣ co n p := by
  refine Submodule.smul_induction_on hn ?_ ?_
  · intro r hr m _
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
    obtain ⟨q, rfl⟩ := hr
    rw [mul_smul, ← C_pow, co_C_smul]
    exact dvd_mul_right _ _
  · intro x y hx hy
    rw [co_add]
    exact dvd_add hx hy

/-- The basis vectors `b_{k,j}`. -/
noncomputable def b (k j : ℕ) : M := Module.AEval'.of Y (Finsupp.single (k, j) 1)

theorem co_b (k j : ℕ) (p : ℕ × ℕ) : co (b k j) p = if (k, j) = p then 1 else 0 := by
  simp [co, b, Finsupp.single_apply]

theorem X_smul_b (k j : ℕ) : (X : ℤ[X]) • b k (j + 1) = C (wt (k, j)) • b k j := by
  unfold b
  rw [Module.AEval'.X_smul_of, Module.AEval.C_smul, ← map_smul]
  congr 1
  ext p
  rw [Y_apply, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : (k, j) = p
  · subst h
    simp
  · have h' : ¬ ((k, j + 1) = (p.1, p.2 + 1)) := by
      intro e
      apply h
      have e1 : k = p.1 := congrArg Prod.fst e
      have e2 : j + 1 = p.2 + 1 := congrArg Prod.snd e
      exact Prod.ext e1 (by simpa using e2)
    simp [h, h']

theorem pow_smul_b (k m : ℕ) :
    (X : ℤ[X]) ^ (m + 1) • b k (m + 1) = C ((2 : ℤ) ^ k) • b k 0 := by
  induction m with
  | zero =>
    rw [zero_add, pow_one, X_smul_b]
    simp [wt]
  | succ m ih =>
    rw [pow_succ, mul_smul, X_smul_b]
    have hw : wt (k, m + 1) = 1 := by simp [wt]
    rw [hw, map_one, one_smul]
    exact ih

theorem term_mem (k : ℕ) (x : M) :
    (C ((2 : ℤ) ^ k) : ℤ[X]) • x ∈ (I ^ k • ⊤ : Submodule ℤ[X] M) := by
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [C_pow]
  exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k

/-- Partial sums of `∑ 2^k b_{k,0}`. -/
noncomputable def s (n : ℕ) : M := ∑ k ∈ Finset.range n, (C ((2 : ℤ) ^ k) : ℤ[X]) • b k 0

/-- Partial sums of the shifted tails `∑_k 2^k b_{K+k,0}`. -/
noncomputable def sK (K n : ℕ) : M :=
  ∑ k ∈ Finset.range n, (C ((2 : ℤ) ^ k) : ℤ[X]) • b (K + k) 0

theorem hs (n : ℕ) : s n ≡ s (n + 1) [SMOD (I ^ n • ⊤ : Submodule ℤ[X] M)] := by
  rw [SModEq.sub_mem]
  have : s n - s (n + 1) = -((C ((2 : ℤ) ^ n) : ℤ[X]) • b n 0) := by
    unfold s
    rw [Finset.sum_range_succ]
    abel
  rw [this]
  exact neg_mem (term_mem n _)

theorem hsK (K n : ℕ) : sK K n ≡ sK K (n + 1) [SMOD (I ^ n • ⊤ : Submodule ℤ[X] M)] := by
  rw [SModEq.sub_mem]
  have : sK K n - sK K (n + 1) = -((C ((2 : ℤ) ^ n) : ℤ[X]) • b (K + n) 0) := by
    unfold sK
    rw [Finset.sum_range_succ]
    abel
  rw [this]
  exact neg_mem (term_mem n _)

theorem sK_eq (K n : ℕ) : (C 2 : ℤ[X]) ^ K • sK K n + s K = s (K + n) := by
  induction n with
  | zero => simp [sK]
  | succ n ih =>
    have e1 : sK K (n + 1) = sK K n + (C ((2 : ℤ) ^ n) : ℤ[X]) • b (K + n) 0 := by
      unfold sK
      rw [Finset.sum_range_succ]
    have e2 : s (K + (n + 1)) = s (K + n) + (C ((2 : ℤ) ^ (K + n)) : ℤ[X]) • b (K + n) 0 := by
      unfold s
      rw [← add_assoc, Finset.sum_range_succ]
    rw [e1, e2, ← ih, smul_add, smul_smul, ← C_pow, ← C_mul, ← pow_add]
    abel

/-- `z = ∑_k 2^k b_{k,0}` in the `2`-adic completion of `M`. -/
noncomputable def z : AdicCompletion I M :=
  AdicCompletion.mk I M (AdicCompletion.AdicCauchySequence.mk I M s hs)

noncomputable def zK (K : ℕ) : AdicCompletion I M :=
  AdicCompletion.mk I M (AdicCompletion.AdicCauchySequence.mk I M (sK K) (hsK K))

theorem z_val (n : ℕ) : z.val n = Submodule.Quotient.mk (s n) := rfl
theorem zK_val (K n : ℕ) : (zK K).val n = Submodule.Quotient.mk (sK K n) := rfl

theorem z_eq (K : ℕ) : z = (C 2 : ℤ[X]) ^ K • zK K + AdicCompletion.of I M (s K) := by
  apply AdicCompletion.ext
  intro n
  rw [AdicCompletion.val_add_apply, AdicCompletion.val_smul_apply, AdicCompletion.of_apply,
    z_val, zK_val, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_add, sK_eq]
  exact (AdicCompletion.AdicCauchySequence.mk I M s hs).property (Nat.le_add_left n K)

theorem sdiv (K m : ℕ) : s K = (X : ℤ[X]) ^ (m + 1) • ∑ k ∈ Finset.range K, b k (m + 1) := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => (pow_smul_b k m).symm

theorem of_s_mem (K m : ℕ) :
    AdicCompletion.of I M (s K) ∈ (J ^ m • ⊤ : Submodule ℤ[X] (AdicCompletion I M)) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [sdiv K m, map_smul]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)
      Submodule.mem_top

/-- The element of `(M^∧I)^∧J` that is `2`-divisible to all orders. -/
noncomputable def w : AdicCompletion J (AdicCompletion I M) :=
  AdicCompletion.of J (AdicCompletion I M) z

theorem ofJ_zero (n : AdicCompletion I M)
    (h : ∀ m, n ∈ (J ^ m • ⊤ : Submodule ℤ[X] (AdicCompletion I M))) :
    AdicCompletion.of J (AdicCompletion I M) n = 0 := by
  apply AdicCompletion.ext
  intro m
  rw [AdicCompletion.of_apply, AdicCompletion.val_zero_apply, Submodule.mkQ_apply]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (h m)

theorem w_mem (K : ℕ) :
    w ∈ (I ^ K • ⊤ : Submodule ℤ[X] (AdicCompletion J (AdicCompletion I M))) := by
  unfold w
  rw [z_eq K, map_add, map_smul, ofJ_zero _ (of_s_mem K), add_zero]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) K)
    Submodule.mem_top

theorem co_s (k : ℕ) : co (s (k + 1)) (k, 0) = 2 ^ k := by
  unfold s
  rw [co_sum]
  simp only [co_C_smul, co_b]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hk
    simp at hk

theorem z_not_mem : z ∉ (J • ⊤ : Submodule ℤ[X] (AdicCompletion I M)) := by
  intro hz
  rw [Submodule.ideal_span_singleton_smul] at hz
  obtain ⟨g, -, hg⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I M g
  have key : ∀ k : ℕ, co (a 1) (k, 1) ≠ 0 := by
    intro k
    have h1 : z.val (k + 1) = ((X : ℤ[X]) • AdicCompletion.mk I M a).val (k + 1) := by rw [hg]
    have h2 : s (k + 1) - (X : ℤ[X]) • a (k + 1) ∈ (I ^ (k + 1) • ⊤ : Submodule ℤ[X] M) := by
      rw [← Submodule.Quotient.eq]
      exact h1
    have h3 := dvd_co h2 (k, 0)
    rw [co_sub, co_X_smul, co_s] at h3
    have h4 : a 1 - a (k + 1) ∈ (I ^ 1 • ⊤ : Submodule ℤ[X] M) :=
      SModEq.sub_mem.mp (a.property (Nat.le_add_left 1 k))
    have h5 := dvd_co h4 (k, 1)
    rw [co_sub] at h5
    intro h0
    rw [h0] at h5
    have hw : wt (k, 0) = 2 ^ k := by simp [wt]
    rw [hw] at h3
    have h6 : (2 : ℤ) ^ k * 2 ∣ 2 ^ k * (1 - co (a (k + 1)) (k, 0 + 1)) := by
      rw [← pow_succ]
      convert h3 using 1
      ring
    have h7 : (2 : ℤ) ∣ 1 - co (a (k + 1)) (k, 0 + 1) :=
      (mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num))).mp h6
    simp only [pow_one, zero_add, zero_sub] at h5 h7
    omega
  have hinf : Set.Infinite (↑((Module.AEval'.of Y).symm (a 1)).support : Set (ℕ × ℕ)) :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k, 1))
      (fun x y h => congrArg Prod.fst h)
      (fun k => Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (key k)))
  exact hinf (Finset.finite_toSet _)

theorem w_ne : w ≠ 0 := by
  intro h
  have h1 : w.val 1 = 0 := by rw [h]; rfl
  have h2 : z ∈ (J ^ 1 • ⊤ : Submodule ℤ[X] (AdicCompletion I M)) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    exact h1
  rw [pow_one] at h2
  exact z_not_mem h2

theorem no_iso (K : Ideal ℤ[X]) (hK : I ≤ K)
    (e : AdicCompletion J (AdicCompletion I M) ≃ₗ[ℤ[X]] AdicCompletion K M) : False := by
  have h0 : e w = 0 := by
    refine IsHausdorff.haus (inferInstance : IsHausdorff K (AdicCompletion K M)) _ fun n => ?_
    rw [SModEq.zero]
    have hw := w_mem n
    have hmem : e w ∈ (I ^ n • ⊤ : Submodule ℤ[X] (AdicCompletion K M)) := by
      refine Submodule.smul_induction_on hw ?_ ?_
      · intro r hr x _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      · intro x y hx hy
        rw [map_add]
        exact add_mem hx hy
    exact Submodule.smul_mono_left (Ideal.pow_right_mono hK n) hmem
  exact w_ne (e.map_eq_zero_iff.mp h0)

end OMA.MO504791

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504791.main) := by
  intro h
  rcases h with hC | hP
  · obtain ⟨e⟩ := hC ℤ[X] [C 2, X] (ModuleCat.of ℤ[X] OMA.MO504791.M)
    refine OMA.MO504791.no_iso (Ideal.span {a | a ∈ [(C 2 : ℤ[X]), X]}) ?_ e
    exact Ideal.span_mono (by intro x hx; simp only [Set.mem_singleton_iff] at hx; simp [hx])
  · obtain ⟨e⟩ := hP ℤ[X] OMA.MO504791.I OMA.MO504791.J ⟨{C 2}, by rw [Finset.coe_singleton]⟩ ⟨{X}, by rw [Finset.coe_singleton]⟩
      OMA.MO504791.M
    exact OMA.MO504791.no_iso _ le_sup_left e
