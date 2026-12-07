import OMAStatements.S_mo_449784
import Mathlib

namespace MO449784Proof

open OMA.S_mo_449784

/-! ### 1. Every indecomposable injective module over any ring is uniform -/

private def IsEss {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (L B : Submodule A M) : Prop :=
  L ≤ B ∧ ∀ U : Submodule A M, U ≤ B → U ≠ ⊥ → L ⊓ U ≠ ⊥

theorem uniform_of_indecomposable_injective {A M : Type} [Ring A]
    [AddCommGroup M] [Module A M] (hind : IsIndecomposable A M) [Module.Injective A M]
    {L₁ L₂ : Submodule A M} (h₁ : L₁ ≠ ⊥) (h₂ : L₂ ≠ ⊥) : L₁ ⊓ L₂ ≠ ⊥ := by
  classical
  intro hdisj
  have hmaxH : ∃ H : Submodule A M, L₁ ≤ H ∧ Maximal (IsEss L₁) H := by
    refine zorn_le_nonempty₀ {B : Submodule A M | IsEss L₁ B} ?_ L₁
      ⟨le_rfl, fun U hU hUne => by rwa [inf_eq_right.mpr hU]⟩
    intro c hc hchain B₀ hB₀
    refine ⟨sSup c, ⟨(hc hB₀).1.trans (le_sSup hB₀), ?_⟩, fun B hB => le_sSup hB⟩
    intro U hU hUne
    obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
    have hmem : u ∈ sSup c := hU huU
    rw [Submodule.mem_sSup_of_directed ⟨B₀, hB₀⟩ hchain.directedOn] at hmem
    obtain ⟨B, hBc, huB⟩ := hmem
    let V : Submodule A M := Submodule.span A {u}
    have hVB : V ≤ B := (Submodule.span_singleton_le_iff_mem u B).mpr huB
    have hVU : V ≤ U := (Submodule.span_singleton_le_iff_mem u U).mpr huU
    have hVne : V ≠ ⊥ := fun h0 => hu0 <| by
      have : u ∈ (⊥ : Submodule A M) := h0 ▸ Submodule.subset_span rfl
      exact (Submodule.mem_bot A).mp this
    have hne := (hc hBc).2 V hVB hVne
    exact fun h0 => hne (le_bot_iff.mp ((inf_le_inf_left L₁ hVU).trans (le_of_eq h0)))
  obtain ⟨H, -, hHess, hHmax⟩ := hmaxH
  have hHL₂ : H ⊓ L₂ = ⊥ := by
    by_contra hne
    have := hHess.2 (H ⊓ L₂) inf_le_left hne
    rw [← inf_assoc, inf_eq_left.mpr hHess.1] at this
    exact this hdisj
  have hmaxQ : ∃ Q : Submodule A M, L₂ ≤ Q ∧ Maximal (fun Q => L₂ ≤ Q ∧ H ⊓ Q = ⊥) Q := by
    refine zorn_le_nonempty₀ {Q : Submodule A M | L₂ ≤ Q ∧ H ⊓ Q = ⊥} ?_ L₂ ⟨le_rfl, hHL₂⟩
    intro c hc hchain Q₀ hQ₀
    refine ⟨sSup c, ⟨(hc hQ₀).1.trans (le_sSup hQ₀), ?_⟩, fun Q hQ => le_sSup hQ⟩
    rw [eq_bot_iff]
    intro x ⟨hxH, hxS⟩
    change x ∈ sSup c at hxS
    rw [Submodule.mem_sSup_of_directed ⟨Q₀, hQ₀⟩ hchain.directedOn] at hxS
    obtain ⟨Q, hQc, hxQ⟩ := hxS
    have : x ∈ H ⊓ Q := ⟨hxH, hxQ⟩
    rwa [(hc hQc).2] at this
  obtain ⟨Q, -, ⟨hL₂Q, hHQ⟩, hQmax⟩ := hmaxQ
  let π : H →ₗ[A] M ⧸ Q := Q.mkQ.comp H.subtype
  have hπ_inj : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hQ : x.1 ∈ Q := (Submodule.Quotient.mk_eq_zero Q).mp hx
    have h0 : x.1 ∈ (⊥ : Submodule A M) := hHQ ▸ ⟨x.2, hQ⟩
    exact (Submodule.mem_bot A).mpr (Subtype.ext ((Submodule.mem_bot A).mp h0))
  obtain ⟨φ, hφ⟩ := Module.Injective.out π hπ_inj H.subtype
  have hφ_apply : ∀ x : H, φ (Q.mkQ x.1) = x.1 := fun x =>
    hφ x
  have hQ_ess : ∀ m : M, m ∉ Q → ∃ (a : A) (q : M), q ∈ Q ∧ a • m + q ∈ H ∧ a • m + q ≠ 0 := by
    intro m hm
    let W : Submodule A M := Q ⊔ Submodule.span A {m}
    have hQW : Q ≤ W := le_sup_left
    have hHW : H ⊓ W ≠ ⊥ := fun h0 => hm <|
      hQmax ⟨hL₂Q.trans hQW, h0⟩ hQW (Submodule.mem_sup_right (Submodule.subset_span rfl))
    obtain ⟨x, ⟨hxH, hxW⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hHW
    change x ∈ Q ⊔ Submodule.span A {m} at hxW
    rw [Submodule.mem_sup] at hxW
    obtain ⟨q, hqQ, y, hy, rfl⟩ := hxW
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨a, rfl⟩ := hy
    exact ⟨a, q, hqQ, by rwa [add_comm], by rwa [add_comm]⟩
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective Q z
    change φ (Q.mkQ m) = 0 at hz
    by_contra hne
    have hm : m ∉ Q := fun h => hne ((Submodule.Quotient.mk_eq_zero Q).mpr h)
    obtain ⟨a, q, hqQ, hxH, hx0⟩ := hQ_ess m hm
    have h1 : φ (Q.mkQ (a • m + q)) = a • m + q := hφ_apply ⟨a • m + q, hxH⟩
    have hq0 : Q.mkQ q = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr hqQ
    rw [map_add, map_smul, hq0, add_zero, map_smul, hz, smul_zero] at h1
    exact hx0 h1.symm
  let H' : Submodule A M := LinearMap.range φ
  have hHH' : H ≤ H' := fun x hx => ⟨Q.mkQ x, hφ_apply ⟨x, hx⟩⟩
  have hH'ess : IsEss L₁ H' := by
    refine ⟨hHess.1.trans hHH', fun U hU hUne => ?_⟩
    obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
    obtain ⟨z, rfl⟩ := hU huU
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective Q z
    have hm : m ∉ Q := fun h => hu0 (by
      have hm0 : Q.mkQ m = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr h
      change φ (Q.mkQ m) = 0; rw [hm0, map_zero])
    obtain ⟨a, q, hqQ, hxH, hx0⟩ := hQ_ess m hm
    have hxeq : a • m + q = a • φ (Q.mkQ m) := by
      have h1 := (hφ_apply ⟨a • m + q, hxH⟩).symm
      have hq0 : Q.mkQ q = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr hqQ
      rwa [map_add, map_smul, hq0, add_zero, map_smul] at h1
    have hHU : H ⊓ U ≠ ⊥ := fun h0 => hx0 <| by
      have : a • m + q ∈ H ⊓ U := ⟨hxH, hxeq ▸ U.smul_mem a huU⟩
      rw [h0] at this; exact (Submodule.mem_bot A).mp this
    have hLU := hHess.2 (H ⊓ U) inf_le_left hHU
    rw [← inf_assoc, inf_eq_left.mpr hHess.1] at hLU
    exact hLU
  have hH'eq : H' = H := le_antisymm (hHmax hH'ess hHH') hHH'
  have hcompl : IsCompl H Q := by
    refine IsCompl.of_eq hHQ (eq_top_iff.mpr fun m _ => ?_)
    have hmem : φ (Q.mkQ m) ∈ H := hH'eq ▸ ⟨Q.mkQ m, rfl⟩
    have hsub : m - φ (Q.mkQ m) ∈ Q := by
      refine (Submodule.Quotient.mk_eq_zero Q).mp (hφ_inj ?_)
      have he : φ (Q.mkQ (φ (Q.mkQ m))) = φ (Q.mkQ m) := hφ_apply ⟨φ (Q.mkQ m), hmem⟩
      change φ (Q.mkQ (m - φ (Q.mkQ m))) = φ 0
      rw [map_sub, map_sub, map_zero, he, sub_self]
    rw [show m = φ (Q.mkQ m) + (m - φ (Q.mkQ m)) by abel]
    exact Submodule.add_mem_sup hmem hsub
  rcases hind.2 H Q hcompl with hH0 | hQ0
  · exact h₁ (le_bot_iff.mp (hHess.1.trans (le_of_eq hH0)))
  · exact h₂ (le_bot_iff.mp (hL₂Q.trans (le_of_eq hQ0)))

/-! ### 2. Basic identities and PBW representation of the Weyl algebra `A_n(ℂ)` -/

theorem weylD_comm (n : ℕ) (i j : Fin n) :
    weylD n i * weylD n j = weylD n j * weylD n i := by
  simpa only [weylD, map_mul] using RingQuot.mkAlgHom_rel ℂ (WeylRel.comm_d i j)

theorem weylD_weylX_sub (n : ℕ) (i j : Fin n) :
    weylD n i * weylX n j - weylX n j * weylD n i = if i = j then 1 else 0 := by
  have h := RingQuot.mkAlgHom_rel ℂ (WeylRel.comm_dx i j)
  rw [map_sub, map_mul, map_mul] at h
  change weylD n i * weylX n j - weylX n j * weylD n i = _ at h
  rw [h]; split_ifs <;> simp

@[simp]
theorem polyToWeyl_X (n : ℕ) (i : Fin n) :
    polyToWeyl n (MvPolynomial.X i) = weylX n i := by
  simp [polyToWeyl]

theorem polyToWeyl_C (n : ℕ) (c : ℂ) :
    polyToWeyl n (MvPolynomial.C c) = algebraMap ℂ (WeylAlgebra n) c :=
  (polyToWeyl n).commutes c

noncomputable def weylLift {n : ℕ} {B : Type} [Ring B] [Algebra ℂ B]
    (x d : Fin n → B)
    (hxx : ∀ i j, x i * x j = x j * x i)
    (hdd : ∀ i j, d i * d j = d j * d i)
    (hdx : ∀ i j, d i * x j - x j * d i = if i = j then 1 else 0) :
    WeylAlgebra n →ₐ[ℂ] B :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (Sum.elim x d), by
    rintro _ _ (⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · simp [hxx i j]
    · simp [hdd i j]
    · rw [map_sub, map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      simp only [Sum.elim_inl, Sum.elim_inr, hdx i j]
      split_ifs <;> simp⟩

@[simp]
theorem weylLift_X {n : ℕ} {B : Type} [Ring B] [Algebra ℂ B]
    (x d : Fin n → B) (hxx hdd hdx) (i : Fin n) :
    weylLift x d hxx hdd hdx (weylX n i) = x i := by
  simp [weylLift, weylX]

@[simp]
theorem weylLift_D {n : ℕ} {B : Type} [Ring B] [Algebra ℂ B]
    (x d : Fin n → B) (hxx hdd hdx) (i : Fin n) :
    weylLift x d hxx hdd hdx (weylD n i) = d i := by
  simp [weylLift, weylD]

theorem weyl_induction {n : ℕ} (S : Subalgebra ℂ (WeylAlgebra n))
    (hX : ∀ i, weylX n i ∈ S) (hD : ∀ i, weylD n i ∈ S) (a : WeylAlgebra n) : a ∈ S := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (WeylRel n) a
  let S' : Subalgebra ℂ (FreeAlgebra ℂ (Fin n ⊕ Fin n)) :=
    S.comap (RingQuot.mkAlgHom ℂ (WeylRel n))
  change u ∈ S'
  exact FreeAlgebra.induction ℂ (Fin n ⊕ Fin n) (motive := fun v => v ∈ S')
    (fun c => S'.algebraMap_mem c)
    (fun g => Sum.casesOn g hX hD)
    (fun _ _ => S'.mul_mem)
    (fun _ _ => S'.add_mem) u

theorem pderiv_comm {n : ℕ} (i j : Fin n) (p : PolyRing n) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    have hX : ∀ u v : Fin n, MvPolynomial.pderiv u (MvPolynomial.X v : PolyRing n) =
        if v = u then 1 else 0 := fun u v => by rw [MvPolynomial.pderiv_X, Pi.single_apply]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, hX, hp]
    by_cases hkj : k = j <;> by_cases hki : k = i <;>
      simp only [hkj, hki, if_true, if_false, mul_one, mul_zero, add_zero, map_zero,
        Derivation.map_one_eq_zero] <;>
      (try split_ifs) <;>
      (try simp only [Derivation.map_one_eq_zero, map_zero, mul_zero, add_zero]) <;> ring

theorem weylD_polyToWeyl_sub (n : ℕ) (i : Fin n) (f : PolyRing n) :
    weylD n i * polyToWeyl n f - polyToWeyl n f * weylD n i =
      polyToWeyl n (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [polyToWeyl_C, Algebra.commutes, sub_self, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul]
    calc weylD n i * polyToWeyl n p + weylD n i * polyToWeyl n q -
          (polyToWeyl n p * weylD n i + polyToWeyl n q * weylD n i)
        = (weylD n i * polyToWeyl n p - polyToWeyl n p * weylD n i) +
            (weylD n i * polyToWeyl n q - polyToWeyl n q * weylD n i) := by abel
      _ = polyToWeyl n (MvPolynomial.pderiv i p) + polyToWeyl n (MvPolynomial.pderiv i q) := by
            rw [hp, hq]
  | mul_X p j hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      polyToWeyl_X, MvPolynomial.pderiv_X, Pi.single_apply]
    have h1 : weylD n i * (polyToWeyl n p * weylX n j) -
        polyToWeyl n p * weylX n j * weylD n i =
        (weylD n i * polyToWeyl n p - polyToWeyl n p * weylD n i) * weylX n j +
          polyToWeyl n p * (weylD n i * weylX n j - weylX n j * weylD n i) := by
      simp only [mul_sub, sub_mul, mul_assoc]; abel
    rw [h1, hp, weylD_weylX_sub]
    by_cases hij : i = j
    · subst hij
      simp only [if_true, mul_one, map_one, ← polyToWeyl_X, ← map_mul]
      rw [mul_comm (MvPolynomial.pderiv i p) (MvPolynomial.X i), add_comm]
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, if_false, mul_zero, add_zero, map_zero, zero_add,
        ← polyToWeyl_X, ← map_mul]
      rw [mul_comm (MvPolynomial.pderiv i p) (MvPolynomial.X j)]

theorem weylD_mul_polyToWeyl (n : ℕ) (i : Fin n) (f : PolyRing n) :
    weylD n i * polyToWeyl n f =
      polyToWeyl n (MvPolynomial.pderiv i f) + polyToWeyl n f * weylD n i := by
  rw [eq_add_of_sub_eq (weylD_polyToWeyl_sub n i f), add_comm]

theorem exists_pow_smul_eq_zero (n : ℕ) (a : WeylAlgebra n) :
    ∃ d : ℕ, ∀ {M : Type} [AddCommGroup M] [Module (WeylAlgebra n) M]
      (f : PolyRing n) (m : M),
      polyToWeyl n f • m = 0 → polyToWeyl n (f ^ (d + 1)) • (a • m) = 0 := by
  have pow_mono : ∀ {M : Type} [AddCommGroup M] [Module (WeylAlgebra n) M]
      {k l : ℕ}, k ≤ l → ∀ (f : PolyRing n) (x : M),
      polyToWeyl n (f ^ k) • x = 0 → polyToWeyl n (f ^ l) • x = 0 := by
    intro M _ _ k l hkl f x hx
    rw [show l = (l - k) + k by omega, pow_add, map_mul, mul_smul, hx, smul_zero]
  let S : Subalgebra ℂ (WeylAlgebra n) :=
    { carrier := {b | ∃ d : ℕ, ∀ {M : Type} [AddCommGroup M] [Module (WeylAlgebra n) M]
        (f : PolyRing n) (m : M),
        polyToWeyl n f • m = 0 → polyToWeyl n (f ^ (d + 1)) • (b • m) = 0}
      algebraMap_mem' := fun c => ⟨0, fun f m hm => by
        rw [pow_one, ← mul_smul, ← Algebra.commutes, mul_smul, hm, smul_zero]⟩
      add_mem' := fun {b₁ b₂} ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ => ⟨max d₁ d₂, fun f m hm => by
        rw [add_smul, smul_add,
          pow_mono (Nat.add_le_add_right (le_max_left d₁ d₂) 1) f _ (h₁ f m hm),
          pow_mono (Nat.add_le_add_right (le_max_right d₁ d₂) 1) f _ (h₂ f m hm), add_zero]⟩
      mul_mem' := fun {b₁ b₂} ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ =>
        ⟨(d₂ + 1) * (d₁ + 1) - 1, fun f m hm => by
          have hk : (d₂ + 1) * (d₁ + 1) - 1 + 1 = (d₂ + 1) * (d₁ + 1) := by
            have : 1 ≤ (d₂ + 1) * (d₁ + 1) := Nat.succ_le_of_lt (by positivity)
            omega
          rw [hk, pow_mul, mul_smul]
          exact h₁ (f ^ (d₂ + 1)) (b₂ • m) (h₂ f m hm)⟩ }
  refine weyl_induction S (fun i => ?_) (fun i => ?_) a
  · refine ⟨0, fun f m hm => ?_⟩
    rw [pow_one, ← mul_smul, ← polyToWeyl_X, ← map_mul, mul_comm, map_mul, polyToWeyl_X,
      mul_smul, hm, smul_zero]
  · refine ⟨1, fun f m hm => ?_⟩
    have hcomm : polyToWeyl n f * weylD n i =
        weylD n i * polyToWeyl n f - polyToWeyl n (MvPolynomial.pderiv i f) :=
      eq_sub_of_add_eq' (weylD_mul_polyToWeyl n i f).symm
    rw [sq, map_mul, mul_smul, ← mul_smul (polyToWeyl n f) (weylD n i) m, hcomm, sub_smul, mul_smul, hm, smul_zero, zero_sub,
      smul_neg, ← mul_smul, ← map_mul, mul_comm, map_mul, mul_smul, hm, smul_zero, neg_zero]

/-! #### PBW basis `∑ f_α ∂^α` and right-regularity of each `∂_i` -/

section PBW

private abbrev PBW (n : ℕ) : Type := (Fin n →₀ ℕ) →₀ PolyRing n

private noncomputable def pbwActX (n : ℕ) (j : Fin n) : Module.End ℂ (PBW n) :=
  Finsupp.lsum ℂ fun α =>
    { toFun := fun f => Finsupp.single α (MvPolynomial.X j * f)
      map_add' := fun f g => by simp [mul_add]
      map_smul' := fun c f => by rw [RingHom.id_apply, mul_smul_comm, ← Finsupp.smul_single] }

private noncomputable def pbwActD (n : ℕ) (j : Fin n) : Module.End ℂ (PBW n) :=
  Finsupp.lsum ℂ fun α =>
    { toFun := fun f =>
        Finsupp.single α (MvPolynomial.pderiv j f) +
          Finsupp.single (α + Finsupp.single j 1) f
      map_add' := fun f g => by simp only [map_add, Finsupp.single_add]; abel
      map_smul' := fun c f => by
        rw [RingHom.id_apply, (MvPolynomial.pderiv j).map_smul, ← Finsupp.smul_single,
          ← Finsupp.smul_single, smul_add] }

private lemma pbwActX_single (n : ℕ) (j : Fin n) (α : Fin n →₀ ℕ) (f : PolyRing n) :
    pbwActX n j (Finsupp.single α f) = Finsupp.single α (MvPolynomial.X j * f) :=
  Finsupp.lsum_single _ _ _ _

private lemma pbwActD_single (n : ℕ) (j : Fin n) (α : Fin n →₀ ℕ) (f : PolyRing n) :
    pbwActD n j (Finsupp.single α f) =
      Finsupp.single α (MvPolynomial.pderiv j f) + Finsupp.single (α + Finsupp.single j 1) f :=
  Finsupp.lsum_single _ _ _ _

private lemma pbwActX_comm (n : ℕ) (i j : Fin n) :
    pbwActX n i * pbwActX n j = pbwActX n j * pbwActX n i := by
  refine Finsupp.lhom_ext fun α f => ?_
  simp only [Module.End.mul_apply, pbwActX_single, mul_left_comm]

private lemma pbwActD_comm (n : ℕ) (i j : Fin n) :
    pbwActD n i * pbwActD n j = pbwActD n j * pbwActD n i := by
  refine Finsupp.lhom_ext fun α f => ?_
  simp only [Module.End.mul_apply, pbwActD, Finsupp.lsum_apply, Finsupp.sum_single_index,
    map_zero, Finsupp.single_zero, add_zero, LinearMap.coe_mk, AddHom.coe_mk, map_add,
    pderiv_comm i j f, add_assoc, add_comm (Finsupp.single j 1) (Finsupp.single i 1)]
  abel

private lemma pbwActD_pbwActX_sub (n : ℕ) (i j : Fin n) :
    pbwActD n i * pbwActX n j - pbwActX n j * pbwActD n i = if i = j then 1 else 0 := by
  refine Finsupp.lhom_ext fun α f => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, pbwActX_single, pbwActD_single, map_add,
    Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, Finsupp.single_add]
  by_cases hij : i = j
  · subst hij; simp only [if_true, mul_one, Module.End.one_apply]; abel
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, if_false, mul_zero, Finsupp.single_zero,
      LinearMap.zero_apply]; abel

private noncomputable def pbwRep (n : ℕ) : WeylAlgebra n →ₐ[ℂ] Module.End ℂ (PBW n) :=
  weylLift (pbwActX n) (pbwActD n) (pbwActX_comm n) (pbwActD_comm n) (pbwActD_pbwActX_sub n)

private noncomputable def monD (n : ℕ) (α : Fin n →₀ ℕ) : WeylAlgebra n :=
  (List.ofFn (fun k : Fin n => weylD n k ^ α k)).prod

private lemma weylD_mul_list {n : ℕ} (j : Fin n) :
    ∀ (L : List (Fin n)), L.Nodup → j ∈ L → ∀ g : Fin n → ℕ,
      weylD n j * (L.map (fun k => weylD n k ^ g k)).prod =
        (L.map (fun k => weylD n k ^ (g k + if k = j then 1 else 0))).prod
  | [], _, hj, _ => (List.not_mem_nil hj).elim
  | k :: ks, hnd, hj, g => by
    obtain ⟨hk_not, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.prod_cons]
    by_cases hkj : k = j
    · subst hkj
      simp only [if_true, ← mul_assoc, ← pow_succ']
      congr 2; refine List.map_congr_left fun m hm => ?_
      have hmk : m ≠ k := fun e => hk_not (e ▸ hm)
      simp [hmk]
    · have hj' : j ∈ ks := (List.mem_cons.mp hj).resolve_left (Ne.symm hkj)
      have hc : Commute (weylD n j) (weylD n k ^ g k) :=
        Commute.pow_right (weylD_comm n j k) (g k)
      rw [if_neg hkj, add_zero, ← mul_assoc, hc.eq, mul_assoc, weylD_mul_list j ks hnd' hj' g]

private lemma weylD_mul_monD (n : ℕ) (j : Fin n) (α : Fin n →₀ ℕ) :
    weylD n j * monD n α = monD n (α + Finsupp.single j 1) := by
  unfold monD
  rw [List.ofFn_eq_map, List.ofFn_eq_map,
    weylD_mul_list j (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j) α]
  congr 1; refine List.map_congr_left fun k _ => ?_
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj, Finsupp.single_eq_of_ne hkj]

private noncomputable def pbwToWeyl (n : ℕ) : PBW n →ₗ[ℂ] WeylAlgebra n :=
  Finsupp.lsum ℂ fun α =>
    { toFun := fun f => polyToWeyl n f * monD n α
      map_add' := fun f g => by rw [map_add, add_mul]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, map_smul, Algebra.smul_def, Algebra.smul_def, mul_assoc] }

private lemma pbwToWeyl_actX (n : ℕ) (j : Fin n) (v : PBW n) :
    pbwToWeyl n (pbwActX n j v) = weylX n j * pbwToWeyl n v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp [hu, hw, mul_add]
  | single α f =>
    have hW : ∀ β g, pbwToWeyl n (Finsupp.single β g) = polyToWeyl n g * monD n β :=
      fun β g => Finsupp.lsum_single _ _ _ _
    rw [pbwActX_single, hW, hW, map_mul, polyToWeyl_X, mul_assoc]

private lemma pbwToWeyl_actD (n : ℕ) (j : Fin n) (v : PBW n) :
    pbwToWeyl n (pbwActD n j v) = weylD n j * pbwToWeyl n v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp [hu, hw, mul_add]
  | single α f =>
    simp only [pbwActD, pbwToWeyl, map_add, Finsupp.lsum_apply, Finsupp.sum_single_index,
      zero_mul, map_zero, Finsupp.single_zero, add_zero, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← mul_assoc, weylD_mul_polyToWeyl, add_mul, mul_assoc, weylD_mul_monD]

private lemma pbw_shift (n : ℕ) (a : WeylAlgebra n) (β : Fin n →₀ ℕ) :
    pbwRep n a (Finsupp.single β 1) =
      (pbwRep n a (Finsupp.single 0 1)).mapDomain (· + β) := by
  have shiftX : ∀ (j : Fin n) (v : PBW n),
      pbwActX n j (v.mapDomain (· + β)) = (pbwActX n j v).mapDomain (· + β) := fun j v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp [Finsupp.mapDomain_add, hu, hw]
    | single α f => simp only [pbwActX_single, Finsupp.mapDomain_single]
  have shiftD : ∀ (j : Fin n) (v : PBW n),
      pbwActD n j (v.mapDomain (· + β)) = (pbwActD n j v).mapDomain (· + β) := fun j v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp [Finsupp.mapDomain_add, hu, hw]
    | single α f =>
      simp only [pbwActD_single, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        add_right_comm α (Finsupp.single j 1) β]
  let S : Subalgebra ℂ (WeylAlgebra n) :=
    { carrier := {b | ∀ v : PBW n,
        pbwRep n b (v.mapDomain (· + β)) = (pbwRep n b v).mapDomain (· + β)}
      algebraMap_mem' := fun c v => by
        have hc : ∀ w, pbwRep n (algebraMap ℂ (WeylAlgebra n) c) w = c • w := fun w => by
          rw [AlgHom.commutes]; rfl
        rw [hc, hc, Finsupp.mapDomain_smul]
      add_mem' := fun h₁ h₂ v => by
        rw [map_add, LinearMap.add_apply, LinearMap.add_apply, Finsupp.mapDomain_add, h₁ v, h₂ v]
      mul_mem' := fun h₁ h₂ v => by
        rw [map_mul, Module.End.mul_apply, Module.End.mul_apply, h₂ v, h₁] }
  have hmem := weyl_induction S
    (fun j v => by rw [pbwRep, weylLift_X]; exact shiftX j v)
    (fun j v => by rw [pbwRep, weylLift_D]; exact shiftD j v) a (Finsupp.single 0 1)
  simpa using hmem

private lemma pbwToWeyl_pbwRep (n : ℕ) (a : WeylAlgebra n) :
    pbwToWeyl n (pbwRep n a (Finsupp.single 0 1)) = a := by
  have hrep : ∀ b : WeylAlgebra n, ∀ v : PBW n,
      pbwToWeyl n (pbwRep n b v) = b * pbwToWeyl n v := by
    let S : Subalgebra ℂ (WeylAlgebra n) :=
      { carrier := {b | ∀ v : PBW n, pbwToWeyl n (pbwRep n b v) = b * pbwToWeyl n v}
        algebraMap_mem' := fun c v => by
          have hc : pbwRep n (algebraMap ℂ (WeylAlgebra n) c) v = c • v := by
            rw [AlgHom.commutes]; rfl
          rw [hc, map_smul, Algebra.smul_def]
        add_mem' := fun h₁ h₂ v => by rw [map_add, LinearMap.add_apply, map_add, h₁ v, h₂ v, add_mul]
        mul_mem' := fun h₁ h₂ v => by rw [map_mul, Module.End.mul_apply, h₁, h₂, mul_assoc] }
    exact weyl_induction S
      (fun j v => by rw [pbwRep, weylLift_X]; exact pbwToWeyl_actX n j v)
      (fun j v => by rw [pbwRep, weylLift_D]; exact pbwToWeyl_actD n j v)
  have h0 : pbwToWeyl n (Finsupp.single 0 1) = 1 := by
    have hW : pbwToWeyl n (Finsupp.single 0 1) = polyToWeyl n 1 * monD n 0 :=
      Finsupp.lsum_single _ _ _ _
    rw [hW, map_one, one_mul]
    simp [monD, List.ofFn_const]
  rw [hrep a (Finsupp.single 0 1), h0, mul_one]

theorem mul_weylD_eq_zero {n : ℕ} (i : Fin n) {a : WeylAlgebra n}
    (ha : a * weylD n i = 0) : a = 0 := by
  have h0 : pbwRep n (a * weylD n i) (Finsupp.single 0 1) = 0 := by simp [ha]
  have hd : pbwRep n (weylD n i) (Finsupp.single 0 1) =
      Finsupp.single (Finsupp.single i 1) 1 := by
    simp [pbwRep, pbwActD]
  rw [map_mul, Module.End.mul_apply, hd, pbw_shift n] at h0
  have hinj : Function.Injective (fun α : Fin n →₀ ℕ => α + Finsupp.single i 1) :=
    add_left_injective _
  have hv : pbwRep n a (Finsupp.single 0 1) = 0 :=
    Finsupp.mapDomain_injective hinj (by simpa using h0)
  rw [← pbwToWeyl_pbwRep n a, hv, map_zero]

end PBW

/-! ### 3. Basic properties of `LocalizedWeylAlgebra n q` -/

section LocWeyl

variable {n : ℕ} {q : Ideal (PolyRing n)} [q.IsPrime]

noncomputable def locIn (r : Localization.AtPrime q) : LocalizedWeylAlgebra n q :=
  RingQuot.mkAlgHom ℂ (LocalizedWeylRel n q) (FreeAlgebra.ι ℂ (Sum.inl r))

noncomputable def locD (i : Fin n) : LocalizedWeylAlgebra n q :=
  RingQuot.mkAlgHom ℂ (LocalizedWeylRel n q) (FreeAlgebra.ι ℂ (Sum.inr i))

noncomputable def locToLocalizedWeyl (n : ℕ) (q : Ideal (PolyRing n)) [q.IsPrime] :
    Localization.AtPrime q →ₐ[ℂ] LocalizedWeylAlgebra n q where
  toFun := locIn
  map_one' := by
    have h := RingQuot.mkAlgHom_rel ℂ (LocalizedWeylRel.loc_alg (n := n) (q := q) 1)
    simpa [locIn] using h
  map_mul' r s := by
    simpa [locIn, map_mul] using RingQuot.mkAlgHom_rel ℂ (LocalizedWeylRel.loc_mul r s)
  map_zero' := by
    have h := RingQuot.mkAlgHom_rel ℂ (LocalizedWeylRel.loc_alg (n := n) (q := q) 0)
    simpa [locIn] using h
  map_add' r s := by
    simpa [locIn, map_add] using RingQuot.mkAlgHom_rel ℂ (LocalizedWeylRel.loc_add r s)
  commutes' c := by
    simpa [locIn] using RingQuot.mkAlgHom_rel ℂ (LocalizedWeylRel.loc_alg (n := n) (q := q) c)

@[simp]
theorem weylToLocalizedWeyl_X (i : Fin n) :
    weylToLocalizedWeyl n q (weylX n i) =
      locToLocalizedWeyl n q (algebraMap (PolyRing n) (Localization.AtPrime q) (MvPolynomial.X i)) := by
  simp [weylToLocalizedWeyl, weylX, locToLocalizedWeyl, locIn]

@[simp]
theorem weylToLocalizedWeyl_D (i : Fin n) :
    weylToLocalizedWeyl n q (weylD n i) = locD (q := q) i := by
  simp [weylToLocalizedWeyl, weylD, locD]

theorem weylToLocalizedWeyl_poly (p : PolyRing n) :
    weylToLocalizedWeyl n q (polyToWeyl n p) =
      locToLocalizedWeyl n q (algebraMap (PolyRing n) (Localization.AtPrime q) p) := by
  have heq : (weylToLocalizedWeyl n q).comp (polyToWeyl n) =
      (locToLocalizedWeyl n q).comp (IsScalarTower.toAlgHom ℂ (PolyRing n) (Localization.AtPrime q)) :=
    MvPolynomial.algHom_ext fun i => by simp
  exact AlgHom.congr_fun heq p

noncomputable def locWeylLift {B : Type} [Ring B] [Algebra ℂ B]
    (φ : Localization.AtPrime q →ₐ[ℂ] B) (d : Fin n → B)
    (hdd : ∀ i j, d i * d j = d j * d i)
    (hdx : ∀ i j,
      d i * φ (algebraMap (PolyRing n) (Localization.AtPrime q) (MvPolynomial.X j)) -
        φ (algebraMap (PolyRing n) (Localization.AtPrime q) (MvPolynomial.X j)) * d i =
        if i = j then 1 else 0) :
    LocalizedWeylAlgebra n q →ₐ[ℂ] B :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (Sum.elim φ d), by
    rintro _ _ (⟨c⟩ | ⟨r, s⟩ | ⟨r, s⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · simp [AlgHom.commutes]
    · simp [map_add]
    · simp [map_mul]
    · simp [hdd i j]
    · rw [map_sub, map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      simp only [Sum.elim_inl, Sum.elim_inr, hdx i j]
      split_ifs <;> simp⟩

@[simp]
theorem locWeylLift_loc {B : Type} [Ring B] [Algebra ℂ B]
    (φ : Localization.AtPrime q →ₐ[ℂ] B) (d : Fin n → B) (hdd hdx)
    (r : Localization.AtPrime q) :
    locWeylLift φ d hdd hdx (locToLocalizedWeyl n q r) = φ r := by
  simp [locWeylLift, locToLocalizedWeyl, locIn]

@[simp]
theorem locWeylLift_D {B : Type} [Ring B] [Algebra ℂ B]
    (φ : Localization.AtPrime q →ₐ[ℂ] B) (d : Fin n → B) (hdd hdx) (i : Fin n) :
    locWeylLift φ d hdd hdx (locD (q := q) i) = d i := by
  simp [locWeylLift, locD]

theorem locWeyl_induction (S : Subalgebra ℂ (LocalizedWeylAlgebra n q))
    (hL : ∀ r : Localization.AtPrime q, locToLocalizedWeyl n q r ∈ S)
    (hD : ∀ i : Fin n, locD (q := q) i ∈ S)
    (b : LocalizedWeylAlgebra n q) : b ∈ S := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (LocalizedWeylRel n q) b
  let S' : Subalgebra ℂ (FreeAlgebra ℂ (Localization.AtPrime q ⊕ Fin n)) :=
    S.comap (RingQuot.mkAlgHom ℂ (LocalizedWeylRel n q))
  change u ∈ S'
  exact FreeAlgebra.induction ℂ (Localization.AtPrime q ⊕ Fin n) (motive := fun v => v ∈ S')
    (fun c => S'.algebraMap_mem c)
    (fun g => Sum.casesOn g hL hD)
    (fun _ _ => S'.mul_mem)
    (fun _ _ => S'.add_mem) u

end LocWeyl

/-! ### 4. Part 1: Maximal associated prime `q ⊂ R` and `A ⊗_R R_q`-injectivity -/

section Part1

private def rAnn {n : ℕ} {M : Type} [AddCommGroup M] [Module (WeylAlgebra n) M] (m : M) :
    Ideal (PolyRing n) where
  carrier := {r | polyToWeyl n r • m = 0}
  add_mem' ha hb := by change polyToWeyl n _ • m = 0 at ha hb ⊢; rw [map_add, add_smul, ha, hb, add_zero]
  zero_mem' := by change polyToWeyl n 0 • m = 0; rw [map_zero, zero_smul]
  smul_mem' c r hr := by
    change polyToWeyl n _ • m = 0 at hr ⊢
    rw [smul_eq_mul, map_mul, mul_smul, hr, smul_zero]

private lemma isPrime_of_maximal_rAnn {n : ℕ} {M : Type} [AddCommGroup M]
    [Module (WeylAlgebra n) M] {P : M → Prop}
    (hclosed : ∀ r : PolyRing n, ∀ m : M, P m → polyToWeyl n r • m ≠ 0 → P (polyToWeyl n r • m))
    {q : Ideal (PolyRing n)}
    (hq : Maximal (fun I => ∃ m : M, P m ∧ m ≠ 0 ∧ I = rAnn m) q) : q.IsPrime := by
  rcases hq.1 with ⟨m₀, hmP, hm0, rfl⟩
  refine ⟨fun htop => hm0 ?_, fun {a b} hab => ?_⟩
  · have h1 : (1 : PolyRing n) ∈ rAnn m₀ := htop ▸ Submodule.mem_top
    simpa [rAnn] using h1
  · rw [or_iff_not_imp_right]
    intro hb
    have hbm0 : polyToWeyl n b • m₀ ≠ 0 := hb
    have hle : rAnn m₀ ≤ rAnn (polyToWeyl n b • m₀) := fun r hr => by
      change polyToWeyl n r • (polyToWeyl n b • m₀) = 0
      rw [← mul_smul, ← map_mul, mul_comm, map_mul, mul_smul]
      have hr' : polyToWeyl n r • m₀ = 0 := hr
      rw [hr', smul_zero]
    have heq : rAnn (polyToWeyl n b • m₀) = rAnn m₀ :=
      le_antisymm (hq.2 ⟨polyToWeyl n b • m₀, hclosed b m₀ hmP hbm0, hbm0, rfl⟩ hle) hle
    have ha : a ∈ rAnn (polyToWeyl n b • m₀) := by
      change polyToWeyl n a • (polyToWeyl n b • m₀) = 0
      rw [← mul_smul, ← map_mul]; exact hab
    rwa [heq] at ha

/-- Construct the quotient-rule localization `S⁻¹ M` of an `S`-torsion-free left `A_n(ℂ)`-module. -/
private def fracSetoid {n : ℕ} {M : Type} [AddCommGroup M] [Module (WeylAlgebra n) M]
    (q : Ideal (PolyRing n)) [q.IsPrime]
    (hreg : ∀ s : q.primeCompl, ∀ m : M, polyToWeyl n s.1 • m = 0 → m = 0) :
    Setoid (M × q.primeCompl) where
  r x y := polyToWeyl n y.2.1 • x.1 = polyToWeyl n x.2.1 • y.1
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun {x y z} h₁ h₂ => sub_eq_zero.mp <| hreg y.2 _ <| by
        have smul_comm_p : ∀ (r t : PolyRing n) (m : M),
            polyToWeyl n r • (polyToWeyl n t • m) = polyToWeyl n t • (polyToWeyl n r • m) :=
          fun r t m => by rw [← mul_smul, ← map_mul, mul_comm, map_mul, mul_smul]
        rw [smul_sub, smul_comm_p y.2.1 z.2.1, h₁, smul_comm_p z.2.1 x.2.1, h₂,
          smul_comm_p x.2.1 y.2.1, sub_self] }

private def FracMod {n : ℕ} (M : Type) [AddCommGroup M] [Module (WeylAlgebra n) M]
    (q : Ideal (PolyRing n)) [q.IsPrime]
    (hreg : ∀ s : q.primeCompl, ∀ m : M, polyToWeyl n s.1 • m = 0 → m = 0) : Type :=
  Quotient (fracSetoid q hreg)

private def mkFrac {n : ℕ} {M : Type} [AddCommGroup M] [Module (WeylAlgebra n) M]
    {q : Ideal (PolyRing n)} [q.IsPrime]
    (hreg : ∀ s : q.primeCompl, ∀ m : M, polyToWeyl n s.1 • m = 0 → m = 0)
    (m : M) (s : q.primeCompl) : FracMod M q hreg :=
  Quotient.mk (fracSetoid q hreg) (m, s)

private lemma mkFrac_eq {n : ℕ} {M : Type} [AddCommGroup M] [Module (WeylAlgebra n) M]
    {q : Ideal (PolyRing n)} [q.IsPrime]
    {hreg : ∀ s : q.primeCompl, ∀ m : M, polyToWeyl n s.1 • m = 0 → m = 0}
    {m₁ m₂ : M} {s₁ s₂ : q.primeCompl} :
    mkFrac hreg m₁ s₁ = mkFrac hreg m₂ s₂ ↔
      polyToWeyl n s₂.1 • m₁ = polyToWeyl n s₁.1 • m₂ :=
  Quotient.eq (r := fracSetoid q hreg)

private noncomputable instance fracAddCommGroup {n : ℕ} {M : Type} [AddCommGroup M]
    [Module (WeylAlgebra n) M] {q : Ideal (PolyRing n)} [q.IsPrime]
    (hreg : ∀ s : q.primeCompl, ∀ m : M, polyToWeyl n s.1 • m = 0 → m = 0) :
    AddCommGroup (FracMod M q hreg) :=
  let zeroN : FracMod M q hreg := mkFrac hreg 0 1
  let negN : FracMod M q hreg → FracMod M q hreg :=
    Quotient.lift (fun x => mkFrac hreg (-x.1) x.2) fun _ _ h =>
      mkFrac_eq.mpr (by change _ = _ at h; simp [smul_neg, h])
  let addN : FracMod M q hreg → FracMod M q hreg → FracMod M q hreg :=
    Quotient.lift₂
      (fun x y => mkFrac hreg (polyToWeyl n y.2.1 • x.1 + polyToWeyl n x.2.1 • y.1) (x.2 * y.2))
      fun x₁ y₁ x₂ y₂ hx hy => mkFrac_eq.mpr <| by
        have spm : ∀ (r t : PolyRing n) (m : M),
            polyToWeyl n (r * t) • m = polyToWeyl n r • (polyToWeyl n t • m) :=
          fun r t m => by rw [map_mul, mul_smul]
        change polyToWeyl n x₂.2.1 • x₁.1 = polyToWeyl n x₁.2.1 • x₂.1 at hx
        change polyToWeyl n y₂.2.1 • y₁.1 = polyToWeyl n y₁.2.1 • y₂.1 at hy
        change polyToWeyl n (x₂.2.1 * y₂.2.1) •
            (polyToWeyl n y₁.2.1 • x₁.1 + polyToWeyl n x₁.2.1 • y₁.1) =
          polyToWeyl n (x₁.2.1 * y₁.2.1) •
            (polyToWeyl n y₂.2.1 • x₂.1 + polyToWeyl n x₂.2.1 • y₂.1)
        simp only [smul_add, ← spm]
        congr 1
        · rw [show x₂.2.1 * y₂.2.1 * y₁.2.1 = (y₁.2.1 * y₂.2.1) * x₂.2.1 by ring,
            show x₁.2.1 * y₁.2.1 * y₂.2.1 = (y₁.2.1 * y₂.2.1) * x₁.2.1 by ring,
            spm, hx, ← spm]
        · rw [show x₂.2.1 * y₂.2.1 * x₁.2.1 = (x₁.2.1 * x₂.2.1) * y₂.2.1 by ring,
            show x₁.2.1 * y₁.2.1 * x₂.2.1 = (x₁.2.1 * x₂.2.1) * y₁.2.1 by ring,
            spm, hy, ← spm]
  letI : Zero (FracMod M q hreg) := ⟨zeroN⟩
  letI : Neg (FracMod M q hreg) := ⟨negN⟩
  letI : Add (FracMod M q hreg) := ⟨addN⟩
  { zero := zeroN
    neg := negN
    add := addN
    add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => mkFrac_eq.mpr <| by
      have spm : ∀ (r t : PolyRing n) (m : M),
          polyToWeyl n (r * t) • m = polyToWeyl n r • (polyToWeyl n t • m) :=
        fun r t m => by rw [map_mul, mul_smul]
      change polyToWeyl n (x.2.1 * (y.2.1 * z.2.1)) •
          (polyToWeyl n z.2.1 • (polyToWeyl n y.2.1 • x.1 + polyToWeyl n x.2.1 • y.1) +
            polyToWeyl n (x.2.1 * y.2.1) • z.1) =
        polyToWeyl n (x.2.1 * y.2.1 * z.2.1) •
          (polyToWeyl n (y.2.1 * z.2.1) • x.1 +
            polyToWeyl n x.2.1 • (polyToWeyl n z.2.1 • y.1 + polyToWeyl n y.2.1 • z.1))
      simp only [smul_add, ← spm]; rw [add_assoc]; congr 1
      · congr 2; ring
      · congr 1 <;> congr 2 <;> ring
    zero_add := fun a => Quotient.inductionOn a fun x => mkFrac_eq.mpr <| by
      change polyToWeyl n x.2.1 • (polyToWeyl n x.2.1 • 0 + polyToWeyl n 1 • x.1) =
        polyToWeyl n (1 * x.2.1) • x.1; simp
    add_zero := fun a => Quotient.inductionOn a fun x => mkFrac_eq.mpr <| by
      change polyToWeyl n x.2.1 • (polyToWeyl n 1 • x.1 + polyToWeyl n x.2.1 • 0) =
        polyToWeyl n (x.2.1 * 1) • x.1; simp
    neg_add_cancel := fun a => Quotient.inductionOn a fun x => mkFrac_eq.mpr <| by
      change polyToWeyl n 1 • (polyToWeyl n x.2.1 • (-x.1) + polyToWeyl n x.2.1 • x.1) =
        polyToWeyl n (x.2.1 * x.2.1) • 0; simp [smul_neg]
    add_comm := fun a b => Quotient.inductionOn₂ a b fun x y => mkFrac_eq.mpr <| by
      have spm : ∀ (r t : PolyRing n) (m : M),
          polyToWeyl n (r * t) • m = polyToWeyl n r • (polyToWeyl n t • m) :=
        fun r t m => by rw [map_mul, mul_smul]
      change polyToWeyl n (y.2.1 * x.2.1) • (polyToWeyl n y.2.1 • x.1 + polyToWeyl n x.2.1 • y.1) =
        polyToWeyl n (x.2.1 * y.2.1) • (polyToWeyl n x.2.1 • y.1 + polyToWeyl n y.2.1 • x.1)
      simp only [smul_add, ← spm]; rw [add_comm]; congr 1 <;> congr 2 <;> ring
    nsmul := nsmulRec
    zsmul := zsmulRec }

private lemma mkFrac_mul_left {n : ℕ} {M : Type} [AddCommGroup M] [Module (WeylAlgebra n) M]
    {q : Ideal (PolyRing n)} [q.IsPrime]
    (hreg : ∀ (s : q.primeCompl) (m : M), polyToWeyl n s.1 • m = 0 → m = 0)
    (m : M) (s t : q.primeCompl) :
    mkFrac hreg (polyToWeyl n t.1 • m) (t * s) = mkFrac hreg m s :=
  mkFrac_eq.mpr <| by
    change polyToWeyl n s.1 • (polyToWeyl n t.1 • m) = polyToWeyl n (t.1 * s.1) • m
    rw [mul_comm t.1 s.1, map_mul, mul_smul]

private lemma addFrac_same {n : ℕ} {M : Type} [AddCommGroup M] [Module (WeylAlgebra n) M]
    {q : Ideal (PolyRing n)} [q.IsPrime]
    (hreg : ∀ (s : q.primeCompl) (m : M), polyToWeyl n s.1 • m = 0 → m = 0)
    (m₁ m₂ : M) (s : q.primeCompl) :
    mkFrac hreg m₁ s + mkFrac hreg m₂ s = mkFrac hreg (m₁ + m₂) s := by
  change mkFrac hreg (polyToWeyl n s.1 • m₁ + polyToWeyl n s.1 • m₂) (s * s) =
    mkFrac hreg (m₁ + m₂) s
  rw [← smul_add]
  exact mkFrac_mul_left hreg (m₁ + m₂) s s

private noncomputable def smulFracAux {n : ℕ} {M : Type} [AddCommGroup M]
    [Module (WeylAlgebra n) M] {q : Ideal (PolyRing n)} [q.IsPrime]
    (hreg : ∀ (s : q.primeCompl) (m : M), polyToWeyl n s.1 • m = 0 → m = 0)
    (r : PolyRing n) (t : q.primeCompl) : FracMod M q hreg → FracMod M q hreg :=
  Quotient.lift (fun x => mkFrac hreg (polyToWeyl n r • x.1) (t * x.2)) fun x y h =>
    mkFrac_eq.mpr <| by
      have spm : ∀ (a b : PolyRing n) (m : M),
          polyToWeyl n (a * b) • m = polyToWeyl n a • (polyToWeyl n b • m) :=
        fun a b m => by rw [map_mul, mul_smul]
      change polyToWeyl n y.2.1 • x.1 = polyToWeyl n x.2.1 • y.1 at h
      change polyToWeyl n (t.1 * y.2.1) • (polyToWeyl n r • x.1) =
        polyToWeyl n (t.1 * x.2.1) • (polyToWeyl n r • y.1)
      simp only [← spm]
      rw [show t.1 * y.2.1 * r = (t.1 * r) * y.2.1 by ring,
        show t.1 * x.2.1 * r = (t.1 * r) * x.2.1 by ring, spm, h, ← spm]

private noncomputable def smulLocAux {n : ℕ} {M : Type} [AddCommGroup M]
    [Module (WeylAlgebra n) M] {q : Ideal (PolyRing n)} [q.IsPrime]
    (hreg : ∀ (s : q.primeCompl) (m : M), polyToWeyl n s.1 • m = 0 → m = 0)
    (z : Localization.AtPrime q) (a : FracMod M q hreg) : FracMod M q hreg :=
  Localization.liftOn z (fun r t => smulFracAux hreg r t a) fun {r₁ r₂ t₁ t₂} h => by
    have spm : ∀ (u v : PolyRing n) (m : M),
        polyToWeyl n (u * v) • m = polyToWeyl n u • (polyToWeyl n v • m) :=
      fun u v m => by rw [map_mul, mul_smul]
    obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp h
    dsimp only at hc
    refine Quotient.inductionOn a fun x => mkFrac_eq.mpr ?_
    change polyToWeyl n (t₂.1 * x.2.1) • (polyToWeyl n r₁ • x.1) =
      polyToWeyl n (t₁.1 * x.2.1) • (polyToWeyl n r₂ • x.1)
    refine sub_eq_zero.mp (hreg c _ ?_)
    rw [smul_sub, ← spm, ← spm, ← spm, ← spm,
      show c.1 * (t₂.1 * x.2.1) * r₁ = x.2.1 * (c.1 * (t₂.1 * r₁)) by ring,
      hc, show x.2.1 * (c.1 * (t₁.1 * r₂)) = c.1 * (t₁.1 * x.2.1) * r₂ by ring, sub_self]

private lemma smulLocAux_mk {n : ℕ} {M : Type} [AddCommGroup M] [Module (WeylAlgebra n) M]
    {q : Ideal (PolyRing n)} [q.IsPrime]
    (hreg : ∀ (s : q.primeCompl) (m : M), polyToWeyl n s.1 • m = 0 → m = 0)
    (r : PolyRing n) (t : q.primeCompl) (m : M) (s : q.primeCompl) :
    smulLocAux hreg (Localization.mk r t) (mkFrac hreg m s) =
      mkFrac hreg (polyToWeyl n r • m) (t * s) :=
  rfl

private lemma smulLocAux_add_right {n : ℕ} {M : Type} [AddCommGroup M] [Module (WeylAlgebra n) M]
    {q : Ideal (PolyRing n)} [q.IsPrime]
    (hreg : ∀ (s : q.primeCompl) (m : M), polyToWeyl n s.1 • m = 0 → m = 0)
    (z : Localization.AtPrime q) (a b : FracMod M q hreg) :
    smulLocAux hreg z (a + b) = smulLocAux hreg z a + smulLocAux hreg z b := by
  have spm : ∀ (u v : PolyRing n) (m : M),
      polyToWeyl n (u * v) • m = polyToWeyl n u • (polyToWeyl n v • m) :=
    fun u v m => by rw [map_mul, mul_smul]
  refine Localization.induction_on z fun ⟨r, t⟩ =>
    Quotient.inductionOn₂ a b fun x y => mkFrac_eq.mpr ?_
  change polyToWeyl n (t.1 * x.2.1 * (t.1 * y.2.1)) •
      (polyToWeyl n r • (polyToWeyl n y.2.1 • x.1 + polyToWeyl n x.2.1 • y.1)) =
    polyToWeyl n (t.1 * (x.2.1 * y.2.1)) •
      (polyToWeyl n (t.1 * y.2.1) • (polyToWeyl n r • x.1) +
        polyToWeyl n (t.1 * x.2.1) • (polyToWeyl n r • y.1))
  simp only [smul_add, ← spm]
  congr 1 <;> congr 2 <;> ring

private lemma smulLocAux_add_left {n : ℕ} {M : Type} [AddCommGroup M] [Module (WeylAlgebra n) M]
    {q : Ideal (PolyRing n)} [q.IsPrime]
    (hreg : ∀ (s : q.primeCompl) (m : M), polyToWeyl n s.1 • m = 0 → m = 0)
    (z₁ z₂ : Localization.AtPrime q) (a : FracMod M q hreg) :
    smulLocAux hreg (z₁ + z₂) a = smulLocAux hreg z₁ a + smulLocAux hreg z₂ a :=
  Localization.induction_on z₁ fun ⟨r₁, t₁⟩ =>
    Localization.induction_on z₂ fun ⟨r₂, t₂⟩ =>
      Quotient.inductionOn a fun ⟨m, s⟩ => by
        change smulLocAux hreg (Localization.mk r₁ t₁ + Localization.mk r₂ t₂) (mkFrac hreg m s) =
          smulLocAux hreg (Localization.mk r₁ t₁) (mkFrac hreg m s) +
            smulLocAux hreg (Localization.mk r₂ t₂) (mkFrac hreg m s)
        rw [Localization.add_mk, smulLocAux_mk, smulLocAux_mk, smulLocAux_mk]
        have ht : t₁ * t₂ * s = t₂ * (t₁ * s) := by rw [mul_comm t₁ t₂, mul_assoc]
        have e1 : mkFrac hreg (polyToWeyl n r₁ • m) (t₁ * s) =
            mkFrac hreg (polyToWeyl n t₂.1 • (polyToWeyl n r₁ • m)) (t₁ * t₂ * s) := by
          rw [ht]; exact (mkFrac_mul_left hreg _ _ _).symm
        have e2 : mkFrac hreg (polyToWeyl n r₂ • m) (t₂ * s) =
            mkFrac hreg (polyToWeyl n t₁.1 • (polyToWeyl n r₂ • m)) (t₁ * t₂ * s) := by
          rw [mul_assoc]; exact (mkFrac_mul_left hreg _ _ _).symm
        rw [e1, e2, addFrac_same, map_add, add_smul, map_mul, mul_smul, map_mul, mul_smul, add_comm]

private lemma smulLocAux_C {n : ℕ} {M : Type} [AddCommGroup M] [Module (WeylAlgebra n) M]
    {q : Ideal (PolyRing n)} [q.IsPrime]
    (hreg : ∀ (s : q.primeCompl) (m : M), polyToWeyl n s.1 • m = 0 → m = 0)
    (c : ℂ) (m : M) (s : q.primeCompl) :
    smulLocAux hreg (algebraMap ℂ (Localization.AtPrime q) c) (mkFrac hreg m s) =
      mkFrac hreg (polyToWeyl n (MvPolynomial.C c) • m) s := by
  rw [IsScalarTower.algebraMap_apply ℂ (PolyRing n) (Localization.AtPrime q),
    MvPolynomial.algebraMap_eq, ← Localization.mk_one_eq_algebraMap, smulLocAux_mk, one_mul]

private lemma mkFrac_zero {n : ℕ} {M : Type} [AddCommGroup M] [Module (WeylAlgebra n) M]
    {q : Ideal (PolyRing n)} [q.IsPrime]
    (hreg : ∀ (s : q.primeCompl) (m : M), polyToWeyl n s.1 • m = 0 → m = 0)
    (s : q.primeCompl) :
    mkFrac hreg (0 : M) s = 0 :=
  mkFrac_eq.mpr <| by
    change polyToWeyl n 1 • (0 : M) = polyToWeyl n s.1 • (0 : M)
    rw [smul_zero, smul_zero]

private noncomputable instance fracModuleC {n : ℕ} {M : Type} [AddCommGroup M]
    [Module (WeylAlgebra n) M] {q : Ideal (PolyRing n)} [q.IsPrime]
    (hreg : ∀ (s : q.primeCompl) (m : M), polyToWeyl n s.1 • m = 0 → m = 0) :
    Module ℂ (FracMod M q hreg) where
  smul c a := smulLocAux hreg (algebraMap ℂ (Localization.AtPrime q) c) a
  one_smul a := Quotient.inductionOn a fun ⟨m, s⟩ => by
    change smulLocAux hreg _ (mkFrac hreg m s) = mkFrac hreg m s
    rw [smulLocAux_C, map_one, map_one, one_smul]
  mul_smul c₁ c₂ a := Quotient.inductionOn a fun ⟨m, s⟩ => by
    change smulLocAux hreg _ (mkFrac hreg m s) =
      smulLocAux hreg _ (smulLocAux hreg _ (mkFrac hreg m s))
    rw [smulLocAux_C, smulLocAux_C, smulLocAux_C, map_mul, map_mul, mul_smul]
  smul_zero c := by
    change smulLocAux hreg _ (mkFrac hreg 0 1) = mkFrac hreg 0 1
    rw [smulLocAux_C, smul_zero]
  smul_add c a b := smulLocAux_add_right hreg _ a b
  add_smul c₁ c₂ a := Quotient.inductionOn a fun ⟨m, s⟩ => by
    change smulLocAux hreg _ (mkFrac hreg m s) =
      smulLocAux hreg _ (mkFrac hreg m s) + smulLocAux hreg _ (mkFrac hreg m s)
    rw [smulLocAux_C, smulLocAux_C, smulLocAux_C, addFrac_same, map_add, map_add, add_smul]
  zero_smul a := Quotient.inductionOn a fun ⟨m, s⟩ => by
    change smulLocAux hreg _ (mkFrac hreg m s) = 0
    rw [smulLocAux_C, map_zero, map_zero, zero_smul, mkFrac_zero]

private noncomputable def fracLocEnd {n : ℕ} {M : Type} [AddCommGroup M]
    [Module (WeylAlgebra n) M] {q : Ideal (PolyRing n)} [q.IsPrime]
    (hreg : ∀ (s : q.primeCompl) (m : M), polyToWeyl n s.1 • m = 0 → m = 0)
    (z : Localization.AtPrime q) :
    @Module.End ℂ (FracMod M q hreg) _ _ (fracModuleC hreg) :=
  letI : Module ℂ (FracMod M q hreg) := fracModuleC hreg
  { toFun := smulLocAux hreg z
    map_add' := smulLocAux_add_right hreg z
    map_smul' := fun c a =>
      Localization.induction_on z fun ⟨r, t⟩ =>
        Quotient.inductionOn a fun ⟨m, s⟩ => by
          change smulLocAux hreg (Localization.mk r t) (smulLocAux hreg _ (mkFrac hreg m s)) =
            smulLocAux hreg _ (smulLocAux hreg (Localization.mk r t) (mkFrac hreg m s))
          rw [RingHom.id_apply, smulLocAux_C, smulLocAux_mk, smulLocAux_mk, smulLocAux_C,
            ← mul_smul, ← map_mul, ← mul_smul, ← map_mul, mul_comm r] }

private noncomputable def fracLocAlgHom {n : ℕ} {M : Type} [AddCommGroup M]
    [Module (WeylAlgebra n) M] {q : Ideal (PolyRing n)} [q.IsPrime]
    (hreg : ∀ (s : q.primeCompl) (m : M), polyToWeyl n s.1 • m = 0 → m = 0) :
    letI : Module ℂ (FracMod M q hreg) := fracModuleC hreg
    Localization.AtPrime q →ₐ[ℂ] Module.End ℂ (FracMod M q hreg) :=
  letI : Module ℂ (FracMod M q hreg) := fracModuleC hreg
  { toFun := fracLocEnd hreg
    map_one' := LinearMap.ext fun a => Quotient.inductionOn a fun ⟨m, s⟩ => by
      change smulLocAux hreg 1 (mkFrac hreg m s) = mkFrac hreg m s
      have h1 : (1 : Localization.AtPrime q) = Localization.mk 1 1 := by
        rw [Localization.mk_one_eq_algebraMap, map_one]
      rw [h1, smulLocAux_mk, map_one, one_smul, one_mul]
    map_mul' := fun z₁ z₂ => LinearMap.ext fun a =>
      Localization.induction_on z₁ fun ⟨r₁, t₁⟩ =>
        Localization.induction_on z₂ fun ⟨r₂, t₂⟩ =>
          Quotient.inductionOn a fun ⟨m, s⟩ => by
            change smulLocAux hreg (Localization.mk r₁ t₁ * Localization.mk r₂ t₂)
                (mkFrac hreg m s) =
              smulLocAux hreg (Localization.mk r₁ t₁)
                (smulLocAux hreg (Localization.mk r₂ t₂) (mkFrac hreg m s))
            rw [Localization.mk_mul, smulLocAux_mk, smulLocAux_mk, smulLocAux_mk,
              map_mul, mul_smul, mul_assoc]
    map_zero' := LinearMap.ext fun a => Quotient.inductionOn a fun ⟨m, s⟩ => by
      change smulLocAux hreg 0 (mkFrac hreg m s) = 0
      have h0 : (0 : Localization.AtPrime q) = Localization.mk 0 1 := by
        rw [Localization.mk_zero]
      rw [h0, smulLocAux_mk, map_zero, zero_smul, mkFrac_zero]
    map_add' := fun z₁ z₂ => LinearMap.ext fun a => smulLocAux_add_left hreg z₁ z₂ a
    commutes' := fun _ => rfl }

private theorem build_frac_group (n : ℕ) (M : Type) [AddCommGroup M] [Module (WeylAlgebra n) M]
    (q : Ideal (PolyRing n)) [q.IsPrime]
    (hreg : ∀ (s : q.primeCompl) (m : M), polyToWeyl n s.1 • m = 0 → m = 0) :
    ∃ (instModC : Module ℂ (FracMod M q hreg)),
      letI : Module ℂ (FracMod M q hreg) := instModC
      ∃ (φLoc : Localization.AtPrime q →ₐ[ℂ] Module.End ℂ (FracMod M q hreg)),
      (∀ (m₁ m₂ : M) (s : q.primeCompl),
        mkFrac hreg m₁ s + mkFrac hreg m₂ s = mkFrac hreg (m₁ + m₂) s) ∧
      (∀ (m : M) (s t : q.primeCompl),
        mkFrac hreg (polyToWeyl n t.1 • m) (t * s) = mkFrac hreg m s) ∧
      (∀ (r : PolyRing n) (m : M) (s : q.primeCompl),
        φLoc (algebraMap (PolyRing n) (Localization.AtPrime q) r) (mkFrac hreg m s) =
          mkFrac hreg (polyToWeyl n r • m) s) ∧
      (∀ (s : q.primeCompl) {a : FracMod M q hreg},
        φLoc (algebraMap (PolyRing n) (Localization.AtPrime q) s.1) a = 0 → a = 0) ∧
      (∀ z : FracMod M q hreg, ∃ (m : M) (s : q.primeCompl), z = mkFrac hreg m s) := by
  let instModC : Module ℂ (FracMod M q hreg) := fracModuleC hreg
  let φLoc : Localization.AtPrime q →ₐ[ℂ] Module.End ℂ (FracMod M q hreg) := fracLocAlgHom hreg
  have pAct_mk : ∀ (r : PolyRing n) (m : M) (s : q.primeCompl),
      φLoc (algebraMap (PolyRing n) (Localization.AtPrime q) r) (mkFrac hreg m s) =
        mkFrac hreg (polyToWeyl n r • m) s := fun r m s => by
    change smulLocAux hreg (algebraMap (PolyRing n) (Localization.AtPrime q) r)
      (mkFrac hreg m s) = _
    rw [← Localization.mk_one_eq_algebraMap, smulLocAux_mk, one_mul]
  have pAct_inj : ∀ (s : q.primeCompl) {a : FracMod M q hreg},
      φLoc (algebraMap (PolyRing n) (Localization.AtPrime q) s.1) a = 0 → a = 0 :=
    fun s {a} ha => by
      have hinv : φLoc (Localization.mk 1 s)
          (φLoc (algebraMap (PolyRing n) (Localization.AtPrime q) s.1) a) = a := by
        change (φLoc (Localization.mk 1 s) *
          φLoc (algebraMap (PolyRing n) (Localization.AtPrime q) s.1)) a = a
        have hmul : Localization.mk 1 s *
            algebraMap (PolyRing n) (Localization.AtPrime q) s.1 = 1 := by
          rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one,
            Localization.mk_self]
        rw [← map_mul, hmul, map_one, Module.End.one_apply]
      rw [← hinv, ha, map_zero]
  refine ⟨instModC, ?_⟩
  exact ⟨φLoc, addFrac_same hreg, mkFrac_mul_left hreg, pAct_mk, pAct_inj,
    fun z => Quotient.inductionOn z fun ⟨m, s⟩ => ⟨m, s, rfl⟩⟩

private lemma exists_actDFun (n : ℕ) (M : Type) [AddCommGroup M] [Module (WeylAlgebra n) M]
    (q : Ideal (PolyRing n)) [q.IsPrime]
    (hreg : ∀ (s : q.primeCompl) (m : M), polyToWeyl n s.1 • m = 0 → m = 0)
    (i : Fin n) :
    ∃ actDFun : FracMod M q hreg → FracMod M q hreg,
      ∀ (m : M) (s : q.primeCompl), actDFun (mkFrac hreg m s) =
        mkFrac hreg (polyToWeyl n s.1 • (weylD n i • m) -
          polyToWeyl n (MvPolynomial.pderiv i s.1) • m) (s * s) := by
  have smul_p_mul : ∀ (r t : PolyRing n) (m : M),
      polyToWeyl n (r * t) • m = polyToWeyl n r • (polyToWeyl n t • m) :=
    fun r t m => by rw [map_mul, mul_smul]
  have d_smul_p : ∀ (r : PolyRing n) (m : M),
      weylD n i • (polyToWeyl n r • m) =
        polyToWeyl n (MvPolynomial.pderiv i r) • m + polyToWeyl n r • (weylD n i • m) :=
    fun r m => by rw [← mul_smul, weylD_mul_polyToWeyl, add_smul, mul_smul]
  refine ⟨Quotient.lift
      (fun x => mkFrac hreg (polyToWeyl n x.2.1 • (weylD n i • x.1) -
        polyToWeyl n (MvPolynomial.pderiv i x.2.1) • x.1) (x.2 * x.2))
      fun x y h => mkFrac_eq.mpr <| by
        change polyToWeyl n y.2.1 • x.1 = polyToWeyl n x.2.1 • y.1 at h
        have hd := congr_arg (fun w : M => weylD n i • w) h
        simp only [d_smul_p] at hd
        have hd' : polyToWeyl n y.2.1 • (weylD n i • x.1) =
            polyToWeyl n (MvPolynomial.pderiv i x.2.1) • y.1 +
              polyToWeyl n x.2.1 • (weylD n i • y.1) -
              polyToWeyl n (MvPolynomial.pderiv i y.2.1) • x.1 :=
          eq_sub_of_add_eq' hd
        change polyToWeyl n (y.2.1 * y.2.1) •
            (polyToWeyl n x.2.1 • (weylD n i • x.1) -
              polyToWeyl n (MvPolynomial.pderiv i x.2.1) • x.1) =
          polyToWeyl n (x.2.1 * x.2.1) •
            (polyToWeyl n y.2.1 • (weylD n i • y.1) -
              polyToWeyl n (MvPolynomial.pderiv i y.2.1) • y.1)
        have hL : polyToWeyl n (y.2.1 * y.2.1) • (polyToWeyl n x.2.1 • (weylD n i • x.1)) =
            polyToWeyl n (x.2.1 * y.2.1) • (polyToWeyl n y.2.1 • (weylD n i • x.1)) := by
          simp only [← smul_p_mul]; congr 2; ring
        rw [smul_sub, smul_sub, hL, hd', smul_sub, smul_add]
        have h1 : polyToWeyl n (x.2.1 * y.2.1) •
              (polyToWeyl n (MvPolynomial.pderiv i x.2.1) • y.1) =
            polyToWeyl n (y.2.1 * y.2.1) •
              (polyToWeyl n (MvPolynomial.pderiv i x.2.1) • x.1) := by
          rw [← smul_p_mul, ← smul_p_mul,
            show x.2.1 * y.2.1 * MvPolynomial.pderiv i x.2.1 =
              (y.2.1 * MvPolynomial.pderiv i x.2.1) * x.2.1 by ring,
            show y.2.1 * y.2.1 * MvPolynomial.pderiv i x.2.1 =
              (y.2.1 * MvPolynomial.pderiv i x.2.1) * y.2.1 by ring,
            smul_p_mul _ x.2.1, smul_p_mul _ y.2.1, h]
        have h2 : polyToWeyl n (x.2.1 * y.2.1) •
              (polyToWeyl n (MvPolynomial.pderiv i y.2.1) • x.1) =
            polyToWeyl n (x.2.1 * x.2.1) •
              (polyToWeyl n (MvPolynomial.pderiv i y.2.1) • y.1) := by
          rw [← smul_p_mul, ← smul_p_mul,
            show x.2.1 * y.2.1 * MvPolynomial.pderiv i y.2.1 =
              (x.2.1 * MvPolynomial.pderiv i y.2.1) * y.2.1 by ring,
            show x.2.1 * x.2.1 * MvPolynomial.pderiv i y.2.1 =
              (x.2.1 * MvPolynomial.pderiv i y.2.1) * x.2.1 by ring,
            smul_p_mul _ y.2.1, smul_p_mul _ x.2.1, h]
        have h3 : polyToWeyl n (x.2.1 * y.2.1) • (polyToWeyl n x.2.1 • (weylD n i • y.1)) =
            polyToWeyl n (x.2.1 * x.2.1) • (polyToWeyl n y.2.1 • (weylD n i • y.1)) := by
          simp only [← smul_p_mul]; congr 2; ring
        rw [h1, h2, h3]; abel
    , fun _ _ => rfl⟩

private theorem build_loc_module (n : ℕ) (M : Type) [AddCommGroup M] [Module (WeylAlgebra n) M]
    (q : Ideal (PolyRing n)) [q.IsPrime]
    (hreg : ∀ (s : q.primeCompl) (m : M), polyToWeyl n s.1 • m = 0 → m = 0) :
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module (LocalizedWeylAlgebra n q) N),
      letI : Module (WeylAlgebra n) N :=
        Module.compHom N (weylToLocalizedWeyl n q).toRingHom
      ∃ ιM : M →ₗ[WeylAlgebra n] N,
        Function.Injective ιM ∧
        ∀ z : N, ∃ (m : M) (s : q.primeCompl),
          (polyToWeyl n s.1 : WeylAlgebra n) • z = ιM m := by
  classical
  let N := FracMod M q hreg
  let mkN : M → q.primeCompl → N := mkFrac hreg
  have mkN_eq : ∀ {m₁ m₂ : M} {s₁ s₂ : q.primeCompl},
      mkN m₁ s₁ = mkN m₂ s₂ ↔ polyToWeyl n s₂.1 • m₁ = polyToWeyl n s₁.1 • m₂ := mkFrac_eq
  obtain ⟨instModC, φLoc, addN_same, mkN_mul_left, pAct_mk, pAct_inj,
    hsurj⟩ := build_frac_group n M q hreg
  have hactD := exists_actDFun n M q hreg
  let : Module ℂ N := instModC
  have smul_p_mul : ∀ (r t : PolyRing n) (m : M),
      polyToWeyl n (r * t) • m = polyToWeyl n r • (polyToWeyl n t • m) :=
    fun r t m => by rw [map_mul, mul_smul]
  have d_smul_p : ∀ (i : Fin n) (r : PolyRing n) (m : M),
      weylD n i • (polyToWeyl n r • m) =
        polyToWeyl n (MvPolynomial.pderiv i r) • m + polyToWeyl n r • (weylD n i • m) :=
    fun i r m => by rw [← mul_smul, weylD_mul_polyToWeyl, add_smul, mul_smul]
  let actDFun : Fin n → N → N := fun i => (hactD i).choose
  have actDFun_mk : ∀ (i : Fin n) (m : M) (s : q.primeCompl), actDFun i (mkN m s) =
      mkN (polyToWeyl n s.1 • (weylD n i • m) -
        polyToWeyl n (MvPolynomial.pderiv i s.1) • m) (s * s) :=
    fun i => (hactD i).choose_spec
  let pAct : PolyRing n → N → N := fun r a =>
    φLoc (algebraMap (PolyRing n) (Localization.AtPrime q) r) a
  have pAct_add : ∀ (r : PolyRing n) (a b : N), pAct r (a + b) = pAct r a + pAct r b :=
    fun r => map_add (φLoc _)
  have pAct_sub : ∀ (r : PolyRing n) (a b : N), pAct r (a - b) = pAct r a - pAct r b :=
    fun r => map_sub (φLoc _)
  have actD_leib : ∀ (i : Fin n) (r : PolyRing n) (a : N),
      actDFun i (pAct r a) = pAct (MvPolynomial.pderiv i r) a + pAct r (actDFun i a) := by
    intro i r a
    obtain ⟨m, s, rfl⟩ := hsurj a
    dsimp only [pAct]
    rw [pAct_mk, actDFun_mk, actDFun_mk]
    rw [pAct_mk, pAct_mk, ← mkN_mul_left (polyToWeyl n (MvPolynomial.pderiv i r) • m) s s,
      addN_same]
    congr 1
    rw [d_smul_p, smul_add, smul_sub]
    simp only [← smul_p_mul]
    rw [show r * s.1 = s.1 * r by ring,
      show MvPolynomial.pderiv i s.1 * r = r * MvPolynomial.pderiv i s.1 by ring]
    abel
  have actD_mk1 : ∀ (i : Fin n) (m : M), actDFun i (mkN m 1) = mkN (weylD n i • m) 1 :=
    fun i m => by
      rw [actDFun_mk]
      simp
  let actD : Fin n → Module.End ℂ N := fun i =>
    { toFun := actDFun i
      map_add' := fun a b => by
        obtain ⟨m₁, s₁, rfl⟩ := hsurj a
        obtain ⟨m₂, s₂, rfl⟩ := hsurj b
        have hs : ∀ (x : M) (t : q.primeCompl), pAct t.1 (mkN x t) = mkN x 1 := fun x t => by
          dsimp only [pAct]; rw [pAct_mk]; exact mkN_eq.mpr (by simp)
        refine sub_eq_zero.mp (pAct_inj (s₁ * s₂) ?_)
        change pAct (s₁ * s₂).1 (_ - _) = 0
        rw [pAct_sub]
        have hsum : pAct (s₁ * s₂).1 (mkN m₁ s₁ + mkN m₂ s₂) =
            mkN (polyToWeyl n s₂.1 • m₁ + polyToWeyl n s₁.1 • m₂) 1 := by
          have hmv : mkN m₁ s₁ + mkN m₂ s₂ =
              mkN (polyToWeyl n s₂.1 • m₁ + polyToWeyl n s₁.1 • m₂) (s₁ * s₂) := by
            have e1 : mkN m₁ s₁ = mkN (polyToWeyl n s₂.1 • m₁) (s₁ * s₂) := by
              rw [mul_comm s₁ s₂]; exact (mkN_mul_left m₁ s₁ s₂).symm
            have e2 : mkN m₂ s₂ = mkN (polyToWeyl n s₁.1 • m₂) (s₁ * s₂) :=
              (mkN_mul_left m₂ s₂ s₁).symm
            rw [e1, e2, addN_same]
          rw [hmv]; exact hs _ (s₁ * s₂)
        have h1 : actDFun i (pAct (s₁ * s₂).1 (mkN m₁ s₁ + mkN m₂ s₂)) =
            pAct (MvPolynomial.pderiv i (s₁ * s₂).1) (mkN m₁ s₁ + mkN m₂ s₂) +
              pAct (s₁ * s₂).1 (actDFun i (mkN m₁ s₁ + mkN m₂ s₂)) :=
          actD_leib i (s₁ * s₂).1 _
        have h2 : actDFun i (pAct (s₁ * s₂).1 (mkN m₁ s₁)) +
              actDFun i (pAct (s₁ * s₂).1 (mkN m₂ s₂)) =
            pAct (MvPolynomial.pderiv i (s₁ * s₂).1) (mkN m₁ s₁ + mkN m₂ s₂) +
              pAct (s₁ * s₂).1 (actDFun i (mkN m₁ s₁) + actDFun i (mkN m₂ s₂)) := by
          rw [actD_leib, actD_leib, pAct_add, pAct_add]; abel
        have h12 : actDFun i (pAct (s₁ * s₂).1 (mkN m₁ s₁ + mkN m₂ s₂)) =
            actDFun i (pAct (s₁ * s₂).1 (mkN m₁ s₁)) +
              actDFun i (pAct (s₁ * s₂).1 (mkN m₂ s₂)) := by
          have ha1 : pAct (s₁ * s₂).1 (mkN m₁ s₁) = mkN (polyToWeyl n s₂.1 • m₁) 1 := by
            dsimp only [pAct]; rw [pAct_mk]; exact mkN_eq.mpr (by
              change polyToWeyl n 1 • (polyToWeyl n (s₁.1 * s₂.1) • m₁) =
                polyToWeyl n s₁.1 • (polyToWeyl n s₂.1 • m₁)
              rw [map_one, one_smul, smul_p_mul])
          have ha2 : pAct (s₁ * s₂).1 (mkN m₂ s₂) = mkN (polyToWeyl n s₁.1 • m₂) 1 := by
            dsimp only [pAct]; rw [pAct_mk]; exact mkN_eq.mpr (by
              change polyToWeyl n 1 • (polyToWeyl n (s₁.1 * s₂.1) • m₂) =
                polyToWeyl n s₂.1 • (polyToWeyl n s₁.1 • m₂)
              rw [map_one, one_smul, mul_comm s₁.1 s₂.1, smul_p_mul])
          rw [hsum, ha1, ha2, actD_mk1, actD_mk1, actD_mk1, smul_add, addN_same]
        have := (eq_sub_of_add_eq' h1.symm).trans (h12 ▸ eq_sub_of_add_eq' h2.symm).symm
        rw [this, sub_self]
      map_smul' := fun c a => by
        have hca : ∀ b : N, pAct (MvPolynomial.C c) b = c • b := fun b => by
          dsimp only [pAct]
          rw [← MvPolynomial.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply ℂ (PolyRing n) (Localization.AtPrime q),
            AlgHom.commutes]
          rfl
        have h := actD_leib i (MvPolynomial.C c) a
        have hp0 : pAct 0 a = 0 := by
          dsimp only [pAct]; rw [map_zero, map_zero, LinearMap.zero_apply]
        rw [MvPolynomial.pderiv_C, hp0, zero_add, hca, hca] at h
        simpa only [RingHom.id_apply] using h }
  have hdd : ∀ i j : Fin n, actD i * actD j = actD j * actD i := fun i j => by
    refine LinearMap.ext fun a => by
      obtain ⟨m, s, rfl⟩ := hsurj a; exact id (by
    have hsz : pAct s.1 (mkN m s) = mkN m 1 := by
      dsimp only [pAct]; rw [pAct_mk]; exact mkN_eq.mpr (by simp)
    have expand : ∀ u v : Fin n,
        actDFun u (actDFun v (mkN m 1)) =
          pAct (MvPolynomial.pderiv u (MvPolynomial.pderiv v s.1)) (mkN m s) +
            pAct (MvPolynomial.pderiv v s.1) (actDFun u (mkN m s)) +
            pAct (MvPolynomial.pderiv u s.1) (actDFun v (mkN m s)) +
            pAct s.1 (actDFun u (actDFun v (mkN m s))) := fun u v => by
      calc actDFun u (actDFun v (mkN m 1))
          = actDFun u (actDFun v (pAct s.1 (mkN m s))) := by rw [hsz]
        _ = actDFun u (pAct (MvPolynomial.pderiv v s.1) (mkN m s) +
              pAct s.1 (actDFun v (mkN m s))) := by rw [actD_leib]
        _ = actDFun u (pAct (MvPolynomial.pderiv v s.1) (mkN m s)) +
              actDFun u (pAct s.1 (actDFun v (mkN m s))) := map_add (actD u) _ _
        _ = _ := by rw [actD_leib, actD_leib]; abel
    have hlhs : actDFun i (actDFun j (mkN m 1)) = actDFun j (actDFun i (mkN m 1)) := by
      simp only [actD_mk1, ← mul_smul, weylD_comm n i j]
    rw [expand i j, expand j i, pderiv_comm i j s.1] at hlhs
    have hsub : pAct s.1 (actDFun i (actDFun j (mkN m s)) -
        actDFun j (actDFun i (mkN m s))) = 0 := by
      rw [pAct_sub, sub_eq_zero]
      exact add_left_cancel (by
        calc _ + pAct s.1 (actDFun i (actDFun j (mkN m s)))
            = _ + pAct s.1 (actDFun j (actDFun i (mkN m s))) := by
              convert hlhs using 1; abel)
    exact sub_eq_zero.mp (pAct_inj s hsub))
  have hdx : ∀ i j : Fin n,
      actD i * φLoc (algebraMap (PolyRing n) (Localization.AtPrime q) (MvPolynomial.X j)) -
        φLoc (algebraMap (PolyRing n) (Localization.AtPrime q) (MvPolynomial.X j)) * actD i =
        if i = j then 1 else 0 := fun i j => by
    refine LinearMap.ext fun a => ?_
    change actDFun i (pAct (MvPolynomial.X j) a) - pAct (MvPolynomial.X j) (actDFun i a) = _
    rw [actD_leib, add_sub_cancel_right, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases hij : i = j
    · subst hij; simp [pAct]
    · have hji : j ≠ i := Ne.symm hij; simp [hij, hji, pAct]
  let locRep : LocalizedWeylAlgebra n q →ₐ[ℂ] Module.End ℂ N :=
    locWeylLift φLoc actD hdd hdx
  let instModB : Module (LocalizedWeylAlgebra n q) N :=
    Module.compHom N locRep.toRingHom
  let instModA : Module (WeylAlgebra n) N :=
    Module.compHom N (weylToLocalizedWeyl n q).toRingHom
  -- Step 3: Canonical `A`-linear embedding `ιM : M →ₗ[A] N` is an isomorphism!
  have ι_smul : ∀ (a : WeylAlgebra n) (m : M),
      (weylToLocalizedWeyl n q a : LocalizedWeylAlgebra n q) • mkN m 1 = mkN (a • m) 1 := by
    let S : Subalgebra ℂ (WeylAlgebra n) :=
      { carrier := {a | ∀ m : M,
          (weylToLocalizedWeyl n q a : LocalizedWeylAlgebra n q) • mkN m 1 = mkN (a • m) 1}
        algebraMap_mem' := fun c m => by
          rw [AlgHom.commutes]
          change locRep (algebraMap ℂ _ c) (mkN m 1) = mkN (algebraMap ℂ _ c • m) 1
          have hc : algebraMap ℂ (LocalizedWeylAlgebra n q) c =
              locToLocalizedWeyl n q
                (algebraMap (PolyRing n) (Localization.AtPrime q) (MvPolynomial.C c)) := by
            rw [← MvPolynomial.algebraMap_eq,
              ← IsScalarTower.algebraMap_apply ℂ (PolyRing n) (Localization.AtPrime q),
              AlgHom.commutes]
          rw [hc, locWeylLift_loc, pAct_mk, polyToWeyl_C]
        add_mem' := fun h₁ h₂ m => by
          rw [map_add, add_smul, h₁ m, h₂ m, add_smul, addN_same]
        mul_mem' := fun h₁ h₂ m => by
          rw [map_mul, mul_smul, h₂ m, h₁, mul_smul] }
    refine weyl_induction S (fun j m => ?_) (fun j m => ?_)
    · change locRep (weylToLocalizedWeyl n q (weylX n j)) (mkN m 1) = mkN (weylX n j • m) 1
      rw [weylToLocalizedWeyl_X, locWeylLift_loc, pAct_mk, polyToWeyl_X]
    · change locRep (weylToLocalizedWeyl n q (weylD n j)) (mkN m 1) = mkN (weylD n j • m) 1
      rw [weylToLocalizedWeyl_D, locWeylLift_D]; exact actD_mk1 j m
  let ιM : M →ₗ[WeylAlgebra n] N :=
    { toFun := fun m => mkN m 1
      map_add' := fun m₁ m₂ => (addN_same m₁ m₂ 1).symm
      map_smul' := fun a m => (ι_smul a m).symm }
  have hι_inj : Function.Injective ιM := fun m₁ m₂ h => by
    have := mkN_eq.mp h; simpa using this
  refine ⟨N, inferInstance, instModB, ιM, hι_inj, fun z => ?_⟩
  obtain ⟨m, s, rfl⟩ := hsurj z; refine ⟨m, s, ?_⟩
  change locRep (weylToLocalizedWeyl n q (polyToWeyl n s.1)) (mkN m s) = mkN m 1
  rw [weylToLocalizedWeyl_poly, locWeylLift_loc, pAct_mk]
  exact mkN_eq.mpr (by simp)

private theorem injective_of_loc_embedding (n : ℕ) (M : Type) [AddCommGroup M]
    [Module (WeylAlgebra n) M] [Module.Injective (WeylAlgebra n) M]
    (q : Ideal (PolyRing n)) [q.IsPrime]
    (N : Type) [AddCommGroup N] [Module (LocalizedWeylAlgebra n q) N]
    (hN : letI : Module (WeylAlgebra n) N :=
        Module.compHom N (weylToLocalizedWeyl n q).toRingHom
      ∃ ιM : M →ₗ[WeylAlgebra n] N,
        Function.Injective ιM ∧
        ∀ z : N, ∃ (m : M) (s : q.primeCompl),
          (polyToWeyl n s.1 : WeylAlgebra n) • z = ιM m) :
    letI : Module (WeylAlgebra n) N :=
      Module.compHom N (weylToLocalizedWeyl n q).toRingHom
    Module.Injective (LocalizedWeylAlgebra n q) N ∧
      Nonempty (N ≃ₗ[WeylAlgebra n] M) := by
  let : Module (WeylAlgebra n) N :=
    Module.compHom N (weylToLocalizedWeyl n q).toRingHom
  obtain ⟨ιM, hι_inj, hclear⟩ := hN
  obtain ⟨π, hπ⟩ := Module.Injective.out ιM hι_inj (LinearMap.id : M →ₗ[WeylAlgebra n] M)
  have hπ_inj : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    change π z = 0 at hz
    obtain ⟨m, s, hs⟩ := hclear z
    have hm0 : m = 0 := by
      have h1 : polyToWeyl n s.1 • π z = 0 := by rw [hz, smul_zero]
      rw [← π.map_smul, hs] at h1
      exact (hπ m).symm.trans h1
    rw [hm0, map_zero] at hs
    have hinv : locToLocalizedWeyl n q (Localization.mk 1 s) *
        weylToLocalizedWeyl n q (polyToWeyl n s.1) = 1 := by
      rw [weylToLocalizedWeyl_poly, ← map_mul, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, one_mul, mul_one, Localization.mk_self, map_one]
    have hz0 : locToLocalizedWeyl n q (Localization.mk 1 s) •
        (weylToLocalizedWeyl n q (polyToWeyl n s.1) • z) = 0 := by
      change locToLocalizedWeyl n q (Localization.mk 1 s) •
        ((polyToWeyl n s.1 : WeylAlgebra n) • z) = 0
      rw [hs, smul_zero]
    rwa [← mul_smul, hinv, one_smul] at hz0
  let eNM : N ≃ₗ[WeylAlgebra n] M :=
    { toLinearMap := π
      invFun := ιM
      left_inv := fun z => hπ_inj (hπ (π z))
      right_inv := fun m => hπ m }
  have s_inj : ∀ (s : q.primeCompl) {w : N},
      weylToLocalizedWeyl n q (polyToWeyl n s.1) • w = 0 → w = 0 := fun s {w} hw => by
    have hinv : locToLocalizedWeyl n q (Localization.mk 1 s) *
        weylToLocalizedWeyl n q (polyToWeyl n s.1) = 1 := by
      rw [weylToLocalizedWeyl_poly, ← map_mul, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, one_mul, mul_one, Localization.mk_self, map_one]
    calc w = (1 : LocalizedWeylAlgebra n q) • w := (one_smul _ w).symm
      _ = (locToLocalizedWeyl n q (Localization.mk 1 s) *
            weylToLocalizedWeyl n q (polyToWeyl n s.1)) • w := by rw [hinv]
      _ = locToLocalizedWeyl n q (Localization.mk 1 s) •
            (weylToLocalizedWeyl n q (polyToWeyl n s.1) • w) := mul_smul _ _ _
      _ = 0 := by rw [hw, smul_zero]
  refine ⟨⟨fun {X Y} _ _ _ _ f hf g => ?_⟩, ⟨eNM⟩⟩
  let : Module (WeylAlgebra n) X :=
    Module.compHom X (weylToLocalizedWeyl n q).toRingHom
  let : Module (WeylAlgebra n) Y :=
    Module.compHom Y (weylToLocalizedWeyl n q).toRingHom
  let fA : X →ₗ[WeylAlgebra n] Y :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun a x => f.map_smul (weylToLocalizedWeyl n q a) x }
  let gN : X →ₗ[WeylAlgebra n] N :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun a x => g.map_smul (weylToLocalizedWeyl n q a) x }
  let gA : X →ₗ[WeylAlgebra n] M := eNM.toLinearMap.comp gN
  obtain ⟨hM, hhM⟩ := Module.Injective.out fA hf gA
  let hA : Y →ₗ[WeylAlgebra n] N := eNM.symm.toLinearMap.comp hM
  have hB_smul : ∀ (b : LocalizedWeylAlgebra n q) (y : Y), hA (b • y) = b • hA y := by
    let S : Subalgebra ℂ (LocalizedWeylAlgebra n q) :=
      { carrier := {b | ∀ y : Y, hA (b • y) = b • hA y}
        algebraMap_mem' := fun c y => by
          rw [← (weylToLocalizedWeyl n q).commutes c]
          exact hA.map_smul (algebraMap ℂ (WeylAlgebra n) c) y
        add_mem' := fun h₁ h₂ y => by rw [add_smul, map_add, h₁ y, h₂ y, add_smul]
        mul_mem' := fun h₁ h₂ y => by rw [mul_smul, h₁, h₂, mul_smul] }
    refine locWeyl_induction S (fun z => ?_) (fun i y => ?_)
    · refine Localization.induction_on z fun ⟨r, s⟩ y => ?_
      have hsplit : Localization.mk r s =
          algebraMap (PolyRing n) (Localization.AtPrime q) r * Localization.mk 1 s := by
        rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]
      rw [hsplit, map_mul, mul_smul, ← weylToLocalizedWeyl_poly r]
      change hA ((polyToWeyl n r : WeylAlgebra n) •
          (locToLocalizedWeyl n q (Localization.mk 1 s) • y)) =
        (weylToLocalizedWeyl n q (polyToWeyl n r) *
          locToLocalizedWeyl n q (Localization.mk 1 s)) • hA y
      rw [hA.map_smul, mul_smul]
      change weylToLocalizedWeyl n q (polyToWeyl n r) •
          hA (locToLocalizedWeyl n q (Localization.mk 1 s) • y) = _
      congr 1
      refine sub_eq_zero.mp (s_inj s ?_)
      rw [smul_sub, ← mul_smul]
      change (polyToWeyl n s.1 : WeylAlgebra n) •
          hA (locToLocalizedWeyl n q (Localization.mk 1 s) • y) -
        (weylToLocalizedWeyl n q (polyToWeyl n s.1) *
          locToLocalizedWeyl n q (Localization.mk 1 s)) • hA y = 0
      rw [← hA.map_smul]
      have hmul : weylToLocalizedWeyl n q (polyToWeyl n s.1) *
          locToLocalizedWeyl n q (Localization.mk 1 s) = 1 := by
        rw [weylToLocalizedWeyl_poly, ← map_mul, ← Localization.mk_one_eq_algebraMap,
          Localization.mk_mul, mul_one, one_mul, Localization.mk_self, map_one]
      have hsm : (polyToWeyl n s.1 : WeylAlgebra n) •
          (locToLocalizedWeyl n q (Localization.mk 1 s) • y) =
          (weylToLocalizedWeyl n q (polyToWeyl n s.1) *
            locToLocalizedWeyl n q (Localization.mk 1 s)) • y := (mul_smul _ _ _).symm
      rw [hsm, hmul, one_smul, one_smul, sub_self]
    · rw [← weylToLocalizedWeyl_D]; exact hA.map_smul (weylD n i) y
  refine ⟨{ toFun := hA, map_add' := hA.map_add, map_smul' := hB_smul }, fun x => ?_⟩
  change eNM.symm (hM (fA x)) = g x
  rw [hhM x]; exact eNM.symm_apply_apply (g x)

theorem part1 (n : ℕ) (M : Type) [AddCommGroup M] [Module (WeylAlgebra n) M]
    (hind : IsIndecomposable (WeylAlgebra n) M) [Module.Injective (WeylAlgebra n) M] :
    ∃ (q : Ideal (PolyRing n)) (_ : q.IsPrime)
      (N : Type) (_ : AddCommGroup N) (_ : Module (LocalizedWeylAlgebra n q) N),
      letI : Module (WeylAlgebra n) N :=
        Module.compHom N (weylToLocalizedWeyl n q).toRingHom
      Module.Injective (LocalizedWeylAlgebra n q) N ∧
        Nonempty (N ≃ₗ[WeylAlgebra n] M) := by
  classical
  have smul_p_comm : ∀ (r t : PolyRing n) (m : M),
      polyToWeyl n r • (polyToWeyl n t • m) = polyToWeyl n t • (polyToWeyl n r • m) :=
    fun r t m => by rw [← mul_smul, ← map_mul, mul_comm, map_mul, mul_smul]
  have smul_p_mul : ∀ (r t : PolyRing n) (m : M),
      polyToWeyl n (r * t) • m = polyToWeyl n r • (polyToWeyl n t • m) :=
    fun r t m => by rw [map_mul, mul_smul]
  have : Nontrivial M := hind.1
  obtain ⟨m_ne, hm_ne⟩ := exists_ne (0 : M)
  have hexq : ∃ q : Ideal (PolyRing n),
      Maximal (fun I : Ideal (PolyRing n) => ∃ m : M, True ∧ m ≠ 0 ∧ I = rAnn m) q := by
    obtain ⟨q, hqmem, hqmax'⟩ := (set_has_maximal_iff_noetherian.mpr
      (inferInstance : IsNoetherianRing (PolyRing n)))
      {I : Ideal (PolyRing n) | ∃ m : M, True ∧ m ≠ 0 ∧ I = rAnn m}
      ⟨rAnn m_ne, m_ne, trivial, hm_ne, rfl⟩
    exact ⟨q, hqmem, fun I hI hle => le_of_eq (eq_of_le_of_not_lt hle (hqmax' I hI)).symm⟩
  obtain ⟨q, hqmax⟩ := hexq
  have hq : q.IsPrime := isPrime_of_maximal_rAnn (fun _ _ _ _ => trivial) hqmax
  obtain ⟨m₀, -, hm₀, hqm₀⟩ := hqmax.1
  -- Step 1: Every `s ∈ q.primeCompl` acts injectively on `A • m₀`, hence on all of `M`.
  have hreg_cyc : ∀ (s : q.primeCompl) (a : WeylAlgebra n),
      polyToWeyl n s.1 • (a • m₀) = 0 → a • m₀ = 0 := by
    intro s a hsu
    by_contra hu0
    let u := a • m₀
    obtain ⟨p, hpmem, hpmax'⟩ := (set_has_maximal_iff_noetherian.mpr
      (inferInstance : IsNoetherianRing (PolyRing n)))
      {I : Ideal (PolyRing n) | ∃ m : M, (∃ r : PolyRing n, m = polyToWeyl n r • u) ∧ m ≠ 0 ∧ I = rAnn m}
      ⟨rAnn u, u, ⟨1, by simp⟩, hu0, rfl⟩
    have hpmax : Maximal (fun I : Ideal (PolyRing n) =>
        ∃ m : M, (∃ r : PolyRing n, m = polyToWeyl n r • u) ∧ m ≠ 0 ∧ I = rAnn m) p :=
      ⟨hpmem, fun I hI hle => le_of_eq (eq_of_le_of_not_lt hle (hpmax' I hI)).symm⟩
    have hp : Ideal.IsPrime p := isPrime_of_maximal_rAnn
      (fun r _ ⟨t, ht⟩ _ => ⟨r * t, by rw [ht, smul_p_mul]⟩) hpmax
    obtain ⟨v, ⟨r, rfl⟩, hv0, hpv⟩ := hpmax.1
    obtain ⟨d, hd⟩ := exists_pow_smul_eq_zero n a
    have hqp : q ≤ p := fun g hg => by
      have hgm : polyToWeyl n g • m₀ = 0 := by have : g ∈ rAnn m₀ := hqm₀ ▸ hg; exact this
      have hgu : polyToWeyl n (g ^ (d + 1)) • u = 0 := hd g m₀ hgm
      have hgv : g ^ (d + 1) ∈ p := by
        rw [hpv]; change polyToWeyl n (g ^ (d + 1)) • (polyToWeyl n r • u) = 0
        rw [smul_p_comm, hgu, smul_zero]
      exact hp.mem_of_pow_mem (d + 1) hgv
    have hsp : s.1 ∈ p := by
      rw [hpv]; change polyToWeyl n s.1 • (polyToWeyl n r • u) = 0
      rw [smul_p_comm, hsu, smul_zero]
    have hpq : p ≤ q := hqmax.2 ⟨polyToWeyl n r • u, trivial, hv0, hpv⟩ hqp
    exact s.2 (hpq hsp)
  have hreg : ∀ (s : q.primeCompl) (m : M), polyToWeyl n s.1 • m = 0 → m = 0 := by
    intro s m hsm
    by_contra hm0
    let L₁ : Submodule (WeylAlgebra n) M := Submodule.span (WeylAlgebra n) {m₀}
    let L₂ : Submodule (WeylAlgebra n) M := Submodule.span (WeylAlgebra n) {m}
    have hL₁ : L₁ ≠ ⊥ := fun h0 => hm₀ <|
      (Submodule.mem_bot (WeylAlgebra n)).mp (by rw [← h0]; exact Submodule.subset_span rfl)
    have hL₂ : L₂ ≠ ⊥ := fun h0 => hm0 <|
      (Submodule.mem_bot (WeylAlgebra n)).mp (by rw [← h0]; exact Submodule.subset_span rfl)
    obtain ⟨w, ⟨hw₁, hw₂⟩, hw0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (uniform_of_indecomposable_injective hind hL₁ hL₂)
    obtain ⟨a₁, ha₁⟩ := Submodule.mem_span_singleton.mp hw₁
    obtain ⟨a₂, ha₂⟩ := Submodule.mem_span_singleton.mp hw₂
    obtain ⟨d, hd⟩ := exists_pow_smul_eq_zero n a₂
    have hkill : polyToWeyl n ((s ^ (d + 1)).1) • (a₁ • m₀) = 0 := by
      rw [ha₁, ← ha₂]; exact hd s.1 m hsm
    exact hw0 (ha₁ ▸ hreg_cyc (s ^ (d + 1)) a₁ hkill)
  obtain ⟨N, instAddN, instModB, hN⟩ := build_loc_module n M q hreg
  exact ⟨q, hq, N, instAddN, instModB,
    @injective_of_loc_embedding n M _ _ _ q hq N instAddN instModB hN⟩

end Part1

/-! ### 5. Part 2: Every nontrivial injective `A_n(ℂ)`-module has an `R`-torsion-free element -/

section Part2

open Polynomial

/-- Clearing denominators of a polynomial over `FractionRing R₀`. -/
private lemma clear_denom_poly {R₀ : Type} [CommRing R₀] [IsDomain R₀]
    (P : Polynomial (FractionRing R₀)) :
    ∃ (c : R₀) (p : Polynomial R₀),
      c ≠ 0 ∧ p.map (algebraMap R₀ (FractionRing R₀)) = algebraMap R₀ (FractionRing R₀) c • P := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    obtain ⟨c₁, p₁, hc₁, hp₁⟩ := h₁
    obtain ⟨c₂, p₂, hc₂, hp₂⟩ := h₂
    refine ⟨c₁ * c₂, C c₂ * p₁ + C c₁ * p₂, mul_ne_zero hc₁ hc₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hp₁, hp₂,
      ← Polynomial.C_mul', map_mul]
    ring
  | monomial k z =>
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R₀) z
    refine ⟨s.1, monomial k a, mem_nonZeroDivisors_iff_ne_zero.mp s.2, ?_⟩
    rw [Polynomial.map_monomial, smul_monomial, smul_eq_mul, IsLocalization.mul_mk'_eq_mk'_of_mul,
      mul_comm s.1 a, IsLocalization.mk'_mul_cancel_right]

/-- One-variable differential step: given a surjective derivation `D` and an `R₀`-torsion-free
element `v₀`, there exists a `Polynomial R₀`-torsion-free element `v`. -/
private lemma step_torsionFree {R₀ : Type} [CommRing R₀] [IsDomain R₀] [CharZero R₀]
    {M : Type} [AddCommGroup M] [Module (Polynomial R₀) M]
    (D : M →+ M)
    (hcomm : ∀ (p : Polynomial R₀) (m : M), D (p • m) = derivative p • m + p • D m)
    (hdiv : Function.Surjective D)
    {v₀ : M} (hv₀ : ∀ a : R₀, C a • v₀ = 0 → a = 0) :
    ∃ v : M, ∀ p : Polynomial R₀, p • v = 0 → p = 0 := by
  classical
  let K := FractionRing R₀
  let ι : R₀ →+* K := algebraMap R₀ K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R₀ K
  have hmap_inj : Function.Injective (Polynomial.map ι) := Polynomial.map_injective ι hι_inj
  have : CharZero K := ⟨fun a b h =>
    Nat.cast_injective (R := R₀) (hι_inj (by simpa only [map_natCast] using h))⟩
  let annIdeal : M → Ideal (Polynomial K) := fun x =>
    { carrier := {P | ∃ (a : R₀) (p : Polynomial R₀),
        a ≠ 0 ∧ p.map ι = ι a • P ∧ p • x = 0}
      zero_mem' := ⟨1, 0, one_ne_zero, by simp, zero_smul _ x⟩
      add_mem' := fun ⟨a₁, p₁, ha₁, hp₁, h₁⟩ ⟨a₂, p₂, ha₂, hp₂, h₂⟩ =>
        ⟨a₁ * a₂, C a₂ * p₁ + C a₁ * p₂, mul_ne_zero ha₁ ha₂, by
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hp₁, hp₂,
            ← Polynomial.C_mul', map_mul]; ring,
          by rw [add_smul, mul_smul, h₁, smul_zero, mul_smul, h₂, smul_zero, add_zero]⟩
      smul_mem' := fun Q {P} ⟨a, p, ha, hp, hx⟩ => by
        obtain ⟨b, q, hb, hq⟩ := clear_denom_poly Q
        refine ⟨b * a, q * p, mul_ne_zero hb ha, ?_, by rw [mul_smul, hx, smul_zero]⟩
        rw [smul_eq_mul, Polynomial.map_mul, hq, hp, ← Polynomial.C_mul', ← Polynomial.C_mul',
          ← Polynomial.C_mul', map_mul, map_mul]
        ring }
  by_cases hJ0 : annIdeal v₀ = ⊥
  · refine ⟨v₀, fun p hp => ?_⟩
    have hmem : p.map ι ∈ annIdeal v₀ := ⟨1, p, one_ne_zero, by simp, hp⟩
    rw [hJ0, Ideal.mem_bot] at hmem
    exact hmap_inj (by simpa using hmem)
  -- `annIdeal v₀ = (G)` with `G ≠ 0`, `¬ IsUnit G`
  let G : Polynomial K := Submodule.IsPrincipal.generator (annIdeal v₀)
  have hspanG : Ideal.span {G} = annIdeal v₀ := Submodule.IsPrincipal.span_singleton_generator _
  have hG0 : G ≠ 0 := fun h0 => hJ0 (by rw [← hspanG, h0, Ideal.span_singleton_zero])
  have hG_nu : ¬ IsUnit G := fun hu => by
    have h1 : (1 : Polynomial K) ∈ annIdeal v₀ := by
      rw [← hspanG]; exact Ideal.span_singleton_eq_top.mpr hu ▸ Submodule.mem_top
    obtain ⟨a, p, ha, hp, hpx⟩ := h1
    have hpeq : p = C a := hmap_inj (by simpa [← Polynomial.C_mul'] using hp)
    exact ha (hv₀ a (hpeq ▸ hpx))
  obtain ⟨F, hFirr, H, hGFH⟩ := WfDvdMonoid.exists_irreducible_factor hG_nu hG0
  have hH0 : H ≠ 0 := right_ne_zero_of_mul (hGFH ▸ hG0)
  have hF_pos : 0 < F.natDegree := hFirr.natDegree_pos
  have hHG_deg : H.natDegree < G.natDegree := by
    rw [hGFH, Polynomial.natDegree_mul hFirr.ne_zero hH0]; omega
  obtain ⟨cF, f₀, hcF, hf₀⟩ := clear_denom_poly F
  obtain ⟨cH, h, hcH, hh⟩ := clear_denom_poly H
  obtain ⟨aG, g, haG, hg, hgv⟩ : G ∈ annIdeal v₀ := by
    rw [← hspanG]; exact Ideal.subset_span rfl
  let w : M := h • v₀
  have hw_tf : ∀ a : R₀, C a • w = 0 → a = 0 := fun a haw => by
    by_contra ha
    have hHmem : H ∈ annIdeal v₀ :=
      ⟨a * cH, C a * h, mul_ne_zero ha hcH, by
        rw [Polynomial.map_mul, Polynomial.map_C, hh, ← C_mul', ← C_mul', ι.map_mul, C_mul]; ring,
        by rwa [mul_smul]⟩
    rw [← hspanG, Ideal.mem_span_singleton] at hHmem
    exact not_le_of_gt hHG_deg (Polynomial.natDegree_le_of_dvd hHmem hH0)
  let f : Polynomial R₀ := C aG * f₀
  have hfw : f • w = 0 := by
    have heq : f * h = C (cF * cH) * g := hmap_inj <| by
      change (C aG * f₀ * h).map ι = (C (cF * cH) * g).map ι
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hf₀, hh,
        Polynomial.map_mul, Polynomial.map_C, hg, hGFH, ← C_mul', ← C_mul', ← C_mul',
        ι.map_mul, C_mul]
      ring
    change f • (h • v₀) = 0
    rw [← mul_smul, heq, mul_smul, hgv, smul_zero]
  have hf_map : f.map ι = ι (aG * cF) • F := by
    rw [Polynomial.map_mul, Polynomial.map_C, hf₀, ← C_mul', ← C_mul', ι.map_mul, C_mul]; ring
  have haF : aG * cF ≠ 0 := mul_ne_zero haG hcF
  -- Pick `v` with `D v = w`; claim `annIdeal v = ⊥`!
  obtain ⟨v, hv⟩ := hdiv w
  refine ⟨v, fun p hp => ?_⟩
  have hI0 : annIdeal v = ⊥ := by
    by_contra hne
    let P₀ : Polynomial K := Submodule.IsPrincipal.generator (annIdeal v)
    have hspanP : Ideal.span {P₀} = annIdeal v :=
      Submodule.IsPrincipal.span_singleton_generator _
    have hP0 : P₀ ≠ 0 := fun h0 => hne (by rw [← hspanP, h0, Ideal.span_singleton_zero])
    have hP_nu : ¬ IsUnit P₀ := fun hu => by
      have h1 : (1 : Polynomial K) ∈ annIdeal v := by
        rw [← hspanP]; exact Ideal.span_singleton_eq_top.mpr hu ▸ Submodule.mem_top
      obtain ⟨a, p₁, ha, hp₁, hp₁v⟩ := h1
      have hpeq : p₁ = C a := hmap_inj (by simpa [← Polynomial.C_mul'] using hp₁)
      have hCa : C a • v = 0 := hpeq ▸ hp₁v
      have hdw := congr_arg D hCa
      rw [map_zero, hcomm, derivative_C, zero_smul, zero_add, hv] at hdw
      exact ha (hw_tf a hdw)
    have hP_pos : 0 < P₀.natDegree := Nat.pos_of_ne_zero fun hd0 => hP_nu <| by
      have hc0 : P₀.coeff 0 ≠ 0 := fun h0 => hP0 <| by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h0, map_zero]
      exact Polynomial.isUnit_iff.mpr ⟨P₀.coeff 0, hc0.isUnit,
        (Polynomial.eq_C_of_natDegree_eq_zero hd0).symm⟩
    have hdP0 : derivative P₀ ≠ 0 := fun h0 => by
      have hc := congr_arg (fun Q => Q.coeff (P₀.natDegree - 1)) h0
      simp only [coeff_zero, coeff_derivative, Nat.sub_add_cancel hP_pos] at hc
      have hlc : P₀.coeff P₀.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
      have hdeg : (P₀.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
      have hcast : ((P₀.natDegree - 1 : ℕ) : K) + 1 = (P₀.natDegree : K) := by
        have := congr_arg (Nat.cast (R := K)) (Nat.sub_add_cancel hP_pos)
        simpa only [Nat.cast_add, Nat.cast_one] using this
      exact mul_ne_zero hlc hdeg (hcast ▸ hc)
    have hdP_lt : (derivative P₀).natDegree < P₀.natDegree :=
      Polynomial.natDegree_derivative_lt hP_pos.ne'
    have hnot_dvd : ¬ (P₀ ∣ derivative P₀) := fun hdvd =>
      not_le_of_gt hdP_lt (Polynomial.natDegree_le_of_dvd hdvd hdP0)
    obtain ⟨a₀, p₀, ha₀, hp₀, hp₀v⟩ : P₀ ∈ annIdeal v := by
      rw [← hspanP]; exact Ideal.subset_span rfl
    have hdp₀_map : (derivative p₀).map ι = ι a₀ • derivative P₀ := by
      rw [← Polynomial.derivative_map, hp₀, derivative_smul]
    have hrel : derivative p₀ • v + p₀ • w = 0 := by
      have := congr_arg D hp₀v
      rwa [map_zero, hcomm, hv] at this
    have hf_dp₀ : (f * derivative p₀) • v = 0 := by
      rw [mul_smul, eq_neg_of_add_eq_zero_left hrel, smul_neg, ← mul_smul, mul_comm f p₀,
        mul_smul, hfw, smul_zero, neg_zero]
    have hFdP_mem : F * derivative P₀ ∈ annIdeal v :=
      ⟨(aG * cF) * a₀, f * derivative p₀, mul_ne_zero haF ha₀, by
        simp only [Polynomial.map_mul, hf_map, hdp₀_map, ← Polynomial.C_mul', map_mul]; ring, hf_dp₀⟩
    rw [← hspanP, Ideal.mem_span_singleton] at hFdP_mem
    have hFP_dvd : F ∣ P₀ := by
      by_contra hnd
      have hcop : IsCoprime P₀ F := (Irreducible.coprime_iff_not_dvd hFirr).mpr hnd |>.symm
      exact hnot_dvd (hcop.dvd_of_dvd_mul_left hFdP_mem)
    obtain ⟨Q, hPFQ⟩ := hFP_dvd
    obtain ⟨b, q, hb, hq⟩ := clear_denom_poly Q
    have hqp₀ : C (b * (aG * cF)) * p₀ = C a₀ * q * f := hmap_inj <| by
      rw [Polynomial.map_mul, Polynomial.map_C, hp₀, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_C, hq, hf_map, hPFQ, ← C_mul', ← C_mul', ← C_mul',
        ι.map_mul, ι.map_mul, C_mul, C_mul]; ring
    have hdp₀_kill : (C (b * (aG * cF)) * derivative p₀) • v = 0 := by
      rw [mul_smul, eq_neg_of_add_eq_zero_left hrel, smul_neg, ← mul_smul, hqp₀, mul_smul,
        hfw, smul_zero, neg_zero]
    have hdP_mem : derivative P₀ ∈ annIdeal v :=
      ⟨b * (aG * cF) * a₀, C (b * (aG * cF)) * derivative p₀,
        mul_ne_zero (mul_ne_zero hb haF) ha₀, by
          simp only [Polynomial.map_mul, Polynomial.map_C, hdp₀_map, ← Polynomial.C_mul', map_mul]; ring, hdp₀_kill⟩
    rw [← hspanP, Ideal.mem_span_singleton] at hdP_mem
    exact hnot_dvd hdP_mem
  have hmem : p.map ι ∈ annIdeal v := ⟨1, p, one_ne_zero, by simp, hp⟩
  rw [hI0, Ideal.mem_bot] at hmem
  exact hmap_inj (by simpa using hmem)

private lemma div_weylD {n : ℕ} {M : Type} [AddCommGroup M] [Module (WeylAlgebra n) M]
    [Module.Injective (WeylAlgebra n) M] (i : Fin n) (w : M) :
    ∃ v : M, weylD n i • v = w := by
  let rmul : WeylAlgebra n →ₗ[WeylAlgebra n] WeylAlgebra n :=
    { toFun := fun a => a * weylD n i
      map_add' := fun a b => add_mul a b _
      map_smul' := fun a b => by simp [mul_assoc] }
  have hinj : Function.Injective rmul := fun a b h =>
    sub_eq_zero.mp (mul_weylD_eq_zero i (by rw [sub_mul]; exact sub_eq_zero.mpr h))
  let fw : WeylAlgebra n →ₗ[WeylAlgebra n] M :=
    { toFun := fun a => a • w
      map_add' := fun a b => add_smul a b w
      map_smul' := fun a b => by simp [mul_smul] }
  obtain ⟨g, hg⟩ := Module.Injective.out rmul hinj fw
  refine ⟨g 1, ?_⟩
  calc weylD n i • g 1 = g (weylD n i • (1 : WeylAlgebra n)) := (g.map_smul _ _).symm
    _ = g (rmul 1) := by simp [rmul]
    _ = fw 1 := hg 1
    _ = w := one_smul _ w

theorem exists_poly_torsionFree (n : ℕ) (M : Type) [AddCommGroup M] [Module (WeylAlgebra n) M]
    [Nontrivial M] [Module.Injective (WeylAlgebra n) M] :
    ∃ v : M, ∀ r : PolyRing n, polyToWeyl n r • v = 0 → r = 0 := by
  have aux : ∀ k : ℕ, (hk : k ≤ n) →
      ∃ v : M, ∀ p : MvPolynomial (Fin k) ℂ,
        polyToWeyl n (MvPolynomial.rename (fun i : Fin k => (⟨n - k + i.1, by omega⟩ : Fin n)) p) •
          v = 0 → p = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨v, hv⟩ := exists_ne (0 : M)
      refine ⟨v, fun p hp => ?_⟩
      have hpc : p = MvPolynomial.C (MvPolynomial.eval 0 p) := by
        ext α
        have hα : α = 0 := Finsupp.ext fun i => Fin.elim0 i
        subst hα
        rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq]
        have hpr : ∀ β : Fin 0 →₀ ℕ, (∏ i ∈ β.support, (0 : Fin 0 → ℂ) i ^ β i) = 1 :=
          fun β => Finset.prod_eq_one fun i _ => Fin.elim0 i
        have hβ0 : ∀ β : Fin 0 →₀ ℕ, β = 0 := fun _ => Finsupp.ext fun i => Fin.elim0 i
        simp only [hpr, mul_one]
        by_cases h0 : (0 : Fin 0 →₀ ℕ) ∈ p.support
        · exact (Finset.sum_eq_single 0 (fun β _ hβ => absurd (hβ0 β) hβ)
            (fun h => absurd h0 h)).symm
        · rw [Finset.sum_eq_zero fun β hβ => absurd (hβ0 β ▸ hβ) h0,
            MvPolynomial.notMem_support_iff.mp h0]
      rw [hpc, MvPolynomial.rename_C, polyToWeyl_C] at hp
      by_contra hne
      have hc0 : MvPolynomial.eval 0 p ≠ 0 := fun h0 => hne (by rw [hpc, h0, map_zero])
      have := congr_arg (fun x : M => algebraMap ℂ (WeylAlgebra n) (MvPolynomial.eval 0 p)⁻¹ • x) hp
      rw [smul_zero, ← mul_smul, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_smul] at this
      exact hv this
    | succ k ih =>
      intro hk1
      obtain ⟨v₀, hv₀⟩ := ih (Nat.le_of_succ_le hk1)
      let R₀ := MvPolynomial (Fin k) ℂ
      let emb0 : Fin k → Fin n := fun i => ⟨n - k + i.1, by omega⟩
      let emb1 : Fin (k + 1) → Fin n := fun i => ⟨n - (k + 1) + i.1, by omega⟩
      let idx : Fin n := ⟨n - (k + 1), by omega⟩
      let e : MvPolynomial (Fin (k + 1)) ℂ ≃ₐ[ℂ] Polynomial R₀ := MvPolynomial.finSuccEquiv ℂ k
      let ψ : Polynomial R₀ →ₐ[ℂ] PolyRing n :=
        (MvPolynomial.rename emb1).comp e.symm.toAlgHom
      have hψ_C : ∀ a : R₀, ψ (C a) = MvPolynomial.rename emb0 a := by
        intro a
        induction a using MvPolynomial.induction_on with
        | C c =>
          have heC : e.symm (C (MvPolynomial.C c)) = MvPolynomial.C c := e.injective <| by
            rw [e.apply_symm_apply]
            exact (e.commutes c).symm
          simp [ψ, heC]
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp =>
          have heX : e.symm (C (MvPolynomial.X i)) = MvPolynomial.X i.succ :=
            e.injective (by rw [e.apply_symm_apply]; exact (MvPolynomial.finSuccEquiv_X_succ).symm)
          rw [map_mul, map_mul, hp, map_mul, MvPolynomial.rename_X]
          simp only [ψ, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply, heX,
            MvPolynomial.rename_X]
          congr 2; simp only [emb0, emb1, Fin.val_succ, Fin.ext_iff]; omega
      have hψ_X : ψ X = MvPolynomial.X idx := by
        have heX : e.symm X = MvPolynomial.X 0 :=
          e.injective (by rw [e.apply_symm_apply]; exact (MvPolynomial.finSuccEquiv_X_zero).symm)
        simp only [ψ, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply, heX,
          MvPolynomial.rename_X]
        congr 1
      have hpderiv_C : ∀ a : R₀, MvPolynomial.pderiv idx (MvPolynomial.rename emb0 a) = 0 := by
        intro a
        induction a using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp =>
          have hne : emb0 i ≠ idx := by simp [emb0, idx, Fin.ext_iff]; omega
          simp [Derivation.leibniz, hp, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne]
      have hpderiv_ψ : ∀ p : Polynomial R₀,
          MvPolynomial.pderiv idx (ψ p) = ψ (derivative p) := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
        | monomial m a =>
          rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hψ_C, hψ_X, Derivation.leibniz,
            hpderiv_C, smul_zero, add_zero, derivative_C_mul_X_pow]
          cases m with
          | zero => simp
          | succ m =>
            have hpow : MvPolynomial.pderiv idx (MvPolynomial.X idx ^ (m + 1)) =
                ((m + 1 : ℕ) : PolyRing n) * MvPolynomial.X idx ^ m := by
              induction m with
              | zero => simp
              | succ l ihl =>
                rw [pow_succ, Derivation.leibniz, ihl, MvPolynomial.pderiv_X, Pi.single_eq_same,
                  smul_eq_mul, smul_eq_mul]; push_cast; ring
            rw [hpow, smul_eq_mul, Nat.add_sub_cancel, C_mul, map_natCast, map_mul, map_mul,
              map_pow, map_natCast, hψ_C, hψ_X]; ring
      let φP : Polynomial R₀ →+* WeylAlgebra n := (polyToWeyl n).toRingHom.comp ψ.toRingHom
      let : Module (Polynomial R₀) M := Module.compHom M φP
      let D : M →+ M :=
        { toFun := fun m => weylD n idx • m
          map_zero' := smul_zero _
          map_add' := smul_add _ }
      have hcomm : ∀ (p : Polynomial R₀) (m : M),
          D (p • m) = derivative p • m + p • D m := fun p m => by
        change weylD n idx • (polyToWeyl n (ψ p) • m) =
          polyToWeyl n (ψ (derivative p)) • m + polyToWeyl n (ψ p) • (weylD n idx • m)
        rw [← mul_smul, weylD_mul_polyToWeyl, hpderiv_ψ, add_smul, mul_smul]
      have hv₀' : ∀ a : R₀, (C a : Polynomial R₀) • v₀ = 0 → a = 0 := fun a ha => by
        change polyToWeyl n (ψ (C a)) • v₀ = 0 at ha
        rw [hψ_C] at ha
        exact hv₀ a ha
      obtain ⟨v, hv⟩ := step_torsionFree D hcomm (div_weylD idx) hv₀'
      refine ⟨v, fun q hq => ?_⟩
      have : (e q : Polynomial R₀) • v = 0 := by
        change polyToWeyl n (MvPolynomial.rename emb1 (e.symm (e q))) • v = 0
        rwa [e.symm_apply_apply]
      exact e.injective (by simpa using hv (e q) this)
  obtain ⟨v, hv⟩ := aux n le_rfl
  refine ⟨v, fun r hr => hv r ?_⟩
  have hid : (fun i : Fin n => (⟨n - n + i.1, by omega⟩ : Fin n)) = id := by
    ext i; simp
  rwa [hid, MvPolynomial.rename_id]

theorem part2 (n : ℕ) (M : Type) [AddCommGroup M] [Module (WeylAlgebra n) M]
    (hind : IsIndecomposable (WeylAlgebra n) M) [Module.Injective (WeylAlgebra n) M] :
    letI : Module (PolyRing n) M := Module.compHom M (polyToWeyl n).toRingHom
    IsClosed (Module.support (PolyRing n) M) ∧
      IsIrreducible (Module.support (PolyRing n) M) := by
  let : Module (PolyRing n) M := Module.compHom M (polyToWeyl n).toRingHom
  have : Nontrivial M := hind.1
  obtain ⟨v, hv⟩ := exists_poly_torsionFree n M
  have hsupp : Module.support (PolyRing n) M = Set.univ := by
    ext p
    simp only [Set.mem_univ, iff_true, Module.mem_support_iff]
    refine ⟨⟨LocalizedModule.mk v 1, LocalizedModule.mk 0 1, fun heq => ?_⟩⟩
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp heq
    have hu0 : (u.1 : PolyRing n) • v = 0 := by
      simpa only [Submonoid.smul_def, one_smul, smul_zero] using hu
    have h0 : u.1 = 0 := hv u.1 hu0
    exact u.2 (h0 ▸ p.asIdeal.zero_mem)
  rw [hsupp]
  exact ⟨isClosed_univ, IrreducibleSpace.isIrreducible_univ (PrimeSpectrum (PolyRing n))⟩

end Part2


end MO449784Proof

theorem OMA.solution : type_of% @OMA.S_mo_449784.main := by
  intro n _ M _ _ hind hinj
  have : Module.Injective (OMA.S_mo_449784.WeylAlgebra n) M := hinj
  exact ⟨MO449784Proof.part1 n M hind, MO449784Proof.part2 n M hind⟩
