import OMAStatements.S_mo_317033
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Henselian

open scoped Polynomial

private def FinCocycle2 {Γ A : Type*} [Group Γ] [CommGroup A] (f : Γ → Γ → A) : Prop :=
  ∀ g₁ g₂ g₃ : Γ, f g₂ g₃ * f g₁ (g₂ * g₃) = f (g₁ * g₂) g₃ * f g₁ g₂

private def finCob2 {Γ A : Type*} [Group Γ] [CommGroup A] (b : Γ → A) (g₁ g₂ : Γ) : A :=
  b g₁ * b g₂ * (b (g₁ * g₂))⁻¹

private def FinCohom2 {Γ A : Type*} [Group Γ] [CommGroup A] (f₁ f₂ : Γ → Γ → A) : Prop :=
  ∃ b : Γ → A, ∀ g₁ g₂ : Γ, f₂ g₁ g₂ = f₁ g₁ g₂ * finCob2 b g₁ g₂

private lemma finCohom2_refl {Γ A : Type*} [Group Γ] [CommGroup A] (f : Γ → Γ → A) :
    FinCohom2 f f :=
  ⟨fun _ => 1, fun _ _ => by simp [finCob2]⟩

private lemma finCohom2_symm {Γ A : Type*} [Group Γ] [CommGroup A] {f₁ f₂ : Γ → Γ → A}
    (h : FinCohom2 f₁ f₂) : FinCohom2 f₂ f₁ := by
  obtain ⟨b, hb⟩ := h
  refine ⟨fun g => (b g)⁻¹, fun g₁ g₂ => ?_⟩
  rw [hb g₁ g₂]; dsimp only [finCob2]
  have : (b g₁ * b g₂ * (b (g₁ * g₂))⁻¹) * ((b g₁)⁻¹ * (b g₂)⁻¹ * ((b (g₁ * g₂))⁻¹)⁻¹) = 1 := by
    rw [mul_comm (b g₁) (b g₂), ← mul_inv_rev, mul_comm ((b g₂ * b g₁)⁻¹),
      ← mul_inv_rev, mul_inv_cancel]
  rw [mul_assoc, this, mul_one]

private lemma finCohom2_trans {Γ A : Type*} [Group Γ] [CommGroup A] {f₁ f₂ f₃ : Γ → Γ → A}
    (h₁ : FinCohom2 f₁ f₂) (h₂ : FinCohom2 f₂ f₃) : FinCohom2 f₁ f₃ := by
  obtain ⟨b₁, hb₁⟩ := h₁; obtain ⟨b₂, hb₂⟩ := h₂
  refine ⟨fun g => b₁ g * b₂ g, fun g₁ g₂ => ?_⟩
  rw [hb₂ g₁ g₂, hb₁ g₁ g₂]; simp only [finCob2, mul_inv]
  simp only [mul_assoc, mul_left_comm, mul_comm]

private lemma finCocycle2_of_cohom {Γ A : Type*} [Group Γ] [CommGroup A] {f₁ f₂ : Γ → Γ → A}
    (hf : FinCocycle2 f₁) (h : FinCohom2 f₁ f₂) : FinCocycle2 f₂ := by
  obtain ⟨b, hb⟩ := h
  intro g₁ g₂ g₃
  simp only [hb, finCob2]
  have hc := hf g₁ g₂ g₃
  calc (f₁ g₂ g₃ * (b g₂ * b g₃ * (b (g₂ * g₃))⁻¹)) *
        (f₁ g₁ (g₂ * g₃) * (b g₁ * b (g₂ * g₃) * (b (g₁ * (g₂ * g₃)))⁻¹))
      = (f₁ g₂ g₃ * f₁ g₁ (g₂ * g₃)) *
          (b g₁ * b g₂ * b g₃ * ((b (g₂ * g₃))⁻¹ * b (g₂ * g₃)) *
            (b (g₁ * g₂ * g₃))⁻¹) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = (f₁ (g₁ * g₂) g₃ * f₁ g₁ g₂) *
          (b g₁ * b g₂ * b g₃ * ((b (g₁ * g₂))⁻¹ * b (g₁ * g₂)) *
            (b (g₁ * g₂ * g₃))⁻¹) := by
          rw [hc, inv_mul_cancel, inv_mul_cancel]
    _ = (f₁ (g₁ * g₂) g₃ * (b (g₁ * g₂) * b g₃ * (b (g₁ * g₂ * g₃))⁻¹)) *
          (f₁ g₁ g₂ * (b g₁ * b g₂ * (b (g₁ * g₂))⁻¹)) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]

private lemma finCocycle2_one_left {Γ A : Type*} [Group Γ] [CommGroup A] {f : Γ → Γ → A}
    (hf : FinCocycle2 f) (g : Γ) : f 1 g = f 1 1 := by
  have h := hf 1 1 g
  simp only [one_mul] at h
  exact mul_left_cancel h

private lemma finCocycle2_one_right {Γ A : Type*} [Group Γ] [CommGroup A] {f : Γ → Γ → A}
    (hf : FinCocycle2 f) (g : Γ) : f g 1 = f 1 1 := by
  have h := hf g 1 1
  simp only [mul_one] at h
  exact mul_right_cancel h.symm

private lemma finCocycle2_normalize {Γ A : Type*} [Group Γ] [CommGroup A] {f : Γ → Γ → A}
    (hf : FinCocycle2 f) :
    ∃ f' : Γ → Γ → A, FinCocycle2 f' ∧ FinCohom2 f f' ∧
      (∀ g, f' 1 g = 1) ∧ (∀ g, f' g 1 = 1) := by
  let b : Γ → A := fun _ => (f 1 1)⁻¹
  let f' : Γ → Γ → A := fun g₁ g₂ => f g₁ g₂ * finCob2 b g₁ g₂
  have hcoh : FinCohom2 f f' := ⟨b, fun _ _ => rfl⟩
  have hf' : FinCocycle2 f' := finCocycle2_of_cohom hf hcoh
  have h11 : f' 1 1 = 1 := by simp [f', finCob2, b]
  exact ⟨f', hf', hcoh, fun g => (finCocycle2_one_left hf' g).trans h11,
    fun g => (finCocycle2_one_right hf' g).trans h11⟩

private lemma exists_pow_inv_of_coprime {p n : ℕ} (hcop : Nat.Coprime p n) :
    ∃ m : ℕ, ∀ {A : Type*} [CommGroup A] [Fintype A], Fintype.card A = n →
      ∀ a : A, (a ^ p) ^ m = a := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨0, fun hA => (Fintype.card_ne_zero hA).elim⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · refine ⟨0, fun {A} _ _ hA a => ?_⟩
    have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hA.le
    exact Subsingleton.elim _ _
  refine ⟨(p.gcdA n).natMod n, fun {A} _ _ hA a => ?_⟩
  have hbez : (p : ℤ) * p.gcdA n + (n : ℤ) * p.gcdB n = 1 := by
    have := Nat.gcd_eq_gcd_ab p n
    rw [hcop.gcd_eq_one, Nat.cast_one] at this; linarith
  set m : ℕ := (p.gcdA n).natMod n
  have hm_eq : (m : ℤ) = p.gcdA n % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hn0))
  have ht : (m : ℤ) = p.gcdA n - (n : ℤ) * (p.gcdA n / (n : ℤ)) := by
    rw [hm_eq]; have := Int.mul_ediv_add_emod (p.gcdA n) (n : ℤ); linarith
  have heq : ((p * m : ℕ) : ℤ) = 1 + (n : ℤ) * (-(p : ℤ) * (p.gcdA n / (n : ℤ)) - p.gcdB n) := by
    push_cast; rw [ht]; linear_combination hbez
  have han : a ^ (n : ℤ) = 1 := by rw [zpow_natCast, ← hA, pow_card_eq_one]
  rw [← pow_mul, ← zpow_natCast, heq, zpow_add, zpow_one, zpow_mul, han, one_zpow, mul_one]

private lemma h2_deflate_coprime {Γ A : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    [CommGroup A] [Fintype A] (P : Subgroup Γ) [DecidablePred (· ∈ P)] [P.Normal]
    (hcop : Nat.Coprime (Fintype.card P) (Fintype.card A))
    {f : Γ → Γ → A} (hf : FinCocycle2 f) :
    ∃ fbar : (Γ ⧸ P) → (Γ ⧸ P) → A, FinCocycle2 fbar ∧
      FinCohom2 f (fun g₁ g₂ => fbar (QuotientGroup.mk g₁) (QuotientGroup.mk g₂)) := by
  obtain ⟨f₀, hf₀, hcoh₀, h0l, h0r⟩ := finCocycle2_normalize hf
  obtain ⟨m, hm⟩ := exists_pow_inv_of_coprime hcop
  have hpm : ∀ a : A, (a ^ Fintype.card P) ^ m = a := hm rfl
  let b₁ : Γ → A := fun g => ((∏ u : P, f₀ u.1 g) ^ m)⁻¹
  let f₁ : Γ → Γ → A := fun g₁ g₂ => f₀ g₁ g₂ * finCob2 b₁ g₁ g₂
  have hcoh₁ : FinCohom2 f₀ f₁ := ⟨b₁, fun _ _ => rfl⟩
  have hf₁ : FinCocycle2 f₁ := finCocycle2_of_cohom hf₀ hcoh₁
  have hb₁_one : b₁ 1 = 1 := by simp [b₁, h0r]
  have hf₁_1r : ∀ g, f₁ g 1 = 1 := fun g => by simp [f₁, finCob2, h0r, hb₁_one]
  have hf₁_Pl : ∀ v ∈ P, ∀ g : Γ, f₁ v g = 1 := fun v hv g => by
    have hprod : (f₀ v g) ^ Fintype.card P * ∏ u : P, f₀ u.1 (v * g) =
        (∏ u : P, f₀ u.1 g) * ∏ u : P, f₀ u.1 v := by
      have hfc : (f₀ v g) ^ Fintype.card P = ∏ _u : P, f₀ v g := by
        rw [Finset.prod_const, Finset.card_univ]
      rw [hfc, ← Finset.prod_mul_distrib]
      have hstep : ∏ u : P, (f₀ v g * f₀ u.1 (v * g)) =
          ∏ u : P, (f₀ (u.1 * v) g * f₀ u.1 v) :=
        Finset.prod_congr rfl fun u _ => hf₀ u.1 v g
      rw [hstep, Finset.prod_mul_distrib]
      congr 1
      exact Fintype.prod_equiv (Equiv.mulRight (⟨v, hv⟩ : P)) _ _ fun _ => rfl
    have hpow := congrArg (· ^ m) hprod
    simp only [mul_pow, hpm] at hpow
    dsimp only [f₁, finCob2, b₁]
    set Xvg := (∏ u : P, f₀ u.1 (v * g)) ^ m
    set Xg := (∏ u : P, f₀ u.1 g) ^ m
    set Xv := (∏ u : P, f₀ u.1 v) ^ m
    rw [inv_inv]
    calc f₀ v g * (Xv⁻¹ * Xg⁻¹ * Xvg)
        = (f₀ v g * Xvg) * (Xg⁻¹ * Xv⁻¹) := by simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = (Xg * Xv) * (Xg⁻¹ * Xv⁻¹) := by rw [hpow]
      _ = 1 := by rw [← mul_inv, mul_inv_cancel]
  let b₂ : Γ → A := fun g => ((∏ w : P, f₁ g w.1) ^ m)⁻¹
  have hb₂_P : ∀ v ∈ P, b₂ v = 1 := fun v hv => by simp [b₂, hf₁_Pl v hv]
  have hb₂_mul_left : ∀ v ∈ P, ∀ g : Γ, b₂ (v * g) = b₂ g := fun v hv g => by
    have heq : ∀ w : P, f₁ (v * g) w.1 = f₁ g w.1 := fun w => by
      have hc := hf₁ v g w.1
      rw [hf₁_Pl v hv (g * w.1), hf₁_Pl v hv g, mul_one, mul_one] at hc
      exact hc.symm
    simp only [b₂, heq]
  have hb₂_mul_right : ∀ g : Γ, ∀ v ∈ P, b₂ (g * v) = b₂ g * f₁ g v := fun g v hv => by
    have hprod : ∏ w : P, f₁ (g * v) w.1 =
        (∏ w : P, f₁ g w.1) * ((f₁ g v) ^ Fintype.card P)⁻¹ := by
      have hstep : ∀ w : P, f₁ (g * v) w.1 = f₁ g (v * w.1) * (f₁ g v)⁻¹ := fun w => by
        have hc := hf₁ g v w.1
        rw [hf₁_Pl v hv w.1, one_mul] at hc
        exact eq_mul_inv_of_mul_eq hc.symm
      simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, inv_pow]
      congr 1
      exact Fintype.prod_equiv (Equiv.mulLeft (⟨v, hv⟩ : P)) _ _ fun _ => rfl
    dsimp only [b₂]
    rw [hprod, mul_pow, inv_pow, hpm, mul_inv, inv_inv]
  let f₂ : Γ → Γ → A := fun g₁ g₂ => f₁ g₁ g₂ * finCob2 b₂ g₁ g₂
  have hcoh₂ : FinCohom2 f₁ f₂ := ⟨b₂, fun _ _ => rfl⟩
  have hf₂ : FinCocycle2 f₂ := finCocycle2_of_cohom hf₁ hcoh₂
  have hf₂_Pl : ∀ v ∈ P, ∀ g : Γ, f₂ v g = 1 := fun v hv g => by
    simp [f₂, finCob2, hf₁_Pl v hv g, hb₂_P v hv, hb₂_mul_left v hv g]
  have hf₂_Pr : ∀ g : Γ, ∀ v ∈ P, f₂ g v = 1 := fun g v hv => by
    dsimp only [f₂, finCob2]
    rw [hb₂_P v hv, hb₂_mul_right g v hv, mul_one, mul_inv]
    simp only [mul_left_comm, mul_comm, mul_inv_cancel, mul_one]
  have hf₂_inv_l : ∀ g₁ g₂ : Γ, ∀ v ∈ P, f₂ (g₁ * v) g₂ = f₂ g₁ g₂ := fun g₁ g₂ v hv => by
    have hv' : g₁ * v * g₁⁻¹ ∈ P := Subgroup.Normal.conj_mem ‹_› v hv g₁
    have h1 : g₁ * v = (g₁ * v * g₁⁻¹) * g₁ := by group
    have hc := hf₂ (g₁ * v * g₁⁻¹) g₁ g₂
    rw [hf₂_Pl _ hv' (g₁ * g₂), hf₂_Pl _ hv' g₁, mul_one, mul_one, ← h1] at hc
    exact hc.symm
  have hf₂_inv_r : ∀ g₁ g₂ : Γ, ∀ v ∈ P, f₂ g₁ (g₂ * v) = f₂ g₁ g₂ := fun g₁ g₂ v hv => by
    have hc := hf₂ g₁ g₂ v
    rw [hf₂_Pr g₂ v hv, hf₂_Pr (g₁ * g₂) v hv, one_mul, one_mul] at hc
    exact hc
  let fbar : (Γ ⧸ P) → (Γ ⧸ P) → A :=
    Quotient.lift₂ f₂ fun a₁ a₂ b₁ b₂ h₁ h₂ => by
      have hm₁ : a₁⁻¹ * b₁ ∈ P := QuotientGroup.leftRel_apply.mp h₁
      have hm₂ : a₂⁻¹ * b₂ ∈ P := QuotientGroup.leftRel_apply.mp h₂
      have e₁ : b₁ = a₁ * (a₁⁻¹ * b₁) := by group
      have e₂ : b₂ = a₂ * (a₂⁻¹ * b₂) := by group
      calc f₂ a₁ a₂ = f₂ (a₁ * (a₁⁻¹ * b₁)) a₂ := (hf₂_inv_l a₁ a₂ _ hm₁).symm
        _ = f₂ b₁ a₂ := by rw [← e₁]
        _ = f₂ b₁ (a₂ * (a₂⁻¹ * b₂)) := (hf₂_inv_r b₁ a₂ _ hm₂).symm
        _ = f₂ b₁ b₂ := by rw [← e₂]
  have hfbar : FinCocycle2 fbar := fun x₁ x₂ x₃ => by
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective x₂
    obtain ⟨g₃, rfl⟩ := QuotientGroup.mk_surjective x₃
    exact hf₂ g₁ g₂ g₃
  exact ⟨fbar, hfbar, finCohom2_trans hcoh₀ (finCohom2_trans hcoh₁ hcoh₂)⟩

private lemma pow_mod_eq_of_pow_eq_one {H : Type*} [Monoid H] {x : H} {m : ℕ}
    (hx : x ^ m = 1) (k : ℕ) : x ^ (k % m) = x ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, hx, one_pow, one_mul]

private lemma metacyclic_rel {H A : Type*} [Group H] [CommGroup A]
    (j : A →* H) (hj : ∀ a : A, ∀ h : H, j a * h = h * j a)
    {U V : H} {w : A} {n M' d q q' : ℕ}
    (hwn : w ^ n = 1) (hU : U ^ (n * M') = 1) (hV : V ^ (n * d) = 1)
    (hUV : U * V = j w * V ^ q * U)
    (hqn : q ≡ 1 [MOD n]) (hqq' : q * q' ≡ 1 [MOD n * d]) (hq'n : q' ≡ 1 [MOD n])
    (a₁ b₁ a₂ b₂ : ℕ) :
    (U ^ a₁ * V ^ b₁) * (U ^ a₂ * V ^ b₂) =
      j ((w ^ (a₂ * b₁))⁻¹) *
        (U ^ ((a₁ + a₂) % (n * M')) * V ^ ((q' ^ a₂ * b₁ + b₂) % (n * d))) := by
  have hUV_pow : ∀ c : ℕ, U * V ^ c = j (w ^ c) * V ^ (q * c) * U := fun c => by
    have hconj : U * V * U⁻¹ = j w * V ^ q := by rw [hUV, mul_inv_cancel_right]
    have hcp : (U * V * U⁻¹) ^ c = j (w ^ c) * V ^ (q * c) := by
      induction c with
      | zero => simp
      | succ c ih =>
        rw [pow_succ, ih, hconj, pow_succ, map_mul, Nat.mul_succ, pow_add]
        calc j (w ^ c) * V ^ (q * c) * (j w * V ^ q)
            = j (w ^ c) * (V ^ (q * c) * j w) * V ^ q := by simp only [mul_assoc]
          _ = j (w ^ c) * (j w * V ^ (q * c)) * V ^ q := by rw [hj w]
          _ = (j (w ^ c) * j w) * (V ^ (q * c) * V ^ q) := by simp only [mul_assoc]
    have hcp' : (U * V * U⁻¹) ^ c = U * V ^ c * U⁻¹ := by
      clear hcp
      induction c with
      | zero => simp
      | succ c ih =>
        rw [pow_succ, ih, pow_succ]
        calc U * V ^ c * U⁻¹ * (U * V * U⁻¹)
            = U * V ^ c * (U⁻¹ * (U * (V * U⁻¹))) := by simp only [mul_assoc]
          _ = U * V ^ c * (V * U⁻¹) := by rw [inv_mul_cancel_left]
          _ = U * (V ^ c * V) * U⁻¹ := by rw [← mul_assoc (U * V ^ c) V U⁻¹, mul_assoc U (V ^ c) V]
    rw [hcp'] at hcp
    exact eq_mul_of_mul_inv_eq hcp
  have hUa_Vc : ∀ a c : ℕ, U ^ a * V ^ c = j (w ^ (a * c)) * V ^ (q ^ a * c) * U ^ a := by
    intro a
    induction a with
    | zero => intro c; simp
    | succ a ih =>
      intro c
      have hwq : w ^ (q ^ a * c) = w ^ c := by
        rw [← pow_mod_eq_of_pow_eq_one hwn (q ^ a * c), ← pow_mod_eq_of_pow_eq_one hwn c]
        have : q ^ a * c ≡ c [MOD n] := by simpa using (hqn.pow a).mul_right c
        rw [this]
      calc U ^ (a + 1) * V ^ c = U * (U ^ a * V ^ c) := by rw [pow_succ']; group
        _ = U * (j (w ^ (a * c)) * V ^ (q ^ a * c) * U ^ a) := by rw [ih c]
        _ = j (w ^ (a * c)) * (U * V ^ (q ^ a * c)) * U ^ a := by
            calc U * (j (w ^ (a * c)) * V ^ (q ^ a * c) * U ^ a)
                = (U * j (w ^ (a * c))) * V ^ (q ^ a * c) * U ^ a := by simp only [mul_assoc]
              _ = j (w ^ (a * c)) * (U * V ^ (q ^ a * c)) * U ^ a := by
                  rw [← hj]; simp only [mul_assoc]
        _ = j (w ^ (a * c)) * (j (w ^ (q ^ a * c)) * V ^ (q * (q ^ a * c)) * U) * U ^ a := by
            rw [hUV_pow]
        _ = j (w ^ ((a + 1) * c)) * V ^ (q ^ (a + 1) * c) * U ^ (a + 1) := by
            rw [hwq, Nat.succ_mul, pow_add, map_mul, pow_succ', pow_succ']
            simp only [mul_assoc]
  have hcomm : V ^ b₁ * U ^ a₂ = j ((w ^ (a₂ * b₁))⁻¹) * U ^ a₂ * V ^ (q' ^ a₂ * b₁) := by
    have h1 := hUa_Vc a₂ (q' ^ a₂ * b₁)
    have hVeq : V ^ (q ^ a₂ * (q' ^ a₂ * b₁)) = V ^ b₁ := by
      rw [← mul_assoc, ← mul_pow, ← pow_mod_eq_of_pow_eq_one hV ((q * q') ^ a₂ * b₁),
        ← pow_mod_eq_of_pow_eq_one hV b₁]
      have : (q * q') ^ a₂ * b₁ ≡ b₁ [MOD n * d] := by simpa using (hqq'.pow a₂).mul_right b₁
      rw [this]
    have hweq : w ^ (a₂ * (q' ^ a₂ * b₁)) = w ^ (a₂ * b₁) := by
      rw [← pow_mod_eq_of_pow_eq_one hwn (a₂ * (q' ^ a₂ * b₁)),
        ← pow_mod_eq_of_pow_eq_one hwn (a₂ * b₁)]
      have : a₂ * (q' ^ a₂ * b₁) ≡ a₂ * b₁ [MOD n] := by
        simpa using ((hq'n.pow a₂).mul_right b₁).mul_left a₂
      rw [this]
    rw [hVeq, hweq] at h1
    rw [map_inv]
    calc V ^ b₁ * U ^ a₂ = (j (w ^ (a₂ * b₁)))⁻¹ * (j (w ^ (a₂ * b₁)) * (V ^ b₁ * U ^ a₂)) := by
          rw [inv_mul_cancel_left]
      _ = (j (w ^ (a₂ * b₁)))⁻¹ * (U ^ a₂ * V ^ (q' ^ a₂ * b₁)) := by
          rw [← mul_assoc (j _), ← h1]
      _ = (j (w ^ (a₂ * b₁)))⁻¹ * U ^ a₂ * V ^ (q' ^ a₂ * b₁) := by rw [mul_assoc]
  rw [pow_mod_eq_of_pow_eq_one hU, pow_mod_eq_of_pow_eq_one hV, pow_add, pow_add]
  calc (U ^ a₁ * V ^ b₁) * (U ^ a₂ * V ^ b₂)
      = U ^ a₁ * (V ^ b₁ * U ^ a₂) * V ^ b₂ := by simp only [mul_assoc]
    _ = U ^ a₁ * (j ((w ^ (a₂ * b₁))⁻¹) * U ^ a₂ * V ^ (q' ^ a₂ * b₁)) * V ^ b₂ := by rw [hcomm]
    _ = (U ^ a₁ * j ((w ^ (a₂ * b₁))⁻¹)) * U ^ a₂ * (V ^ (q' ^ a₂ * b₁) * V ^ b₂) := by
        simp only [mul_assoc]
    _ = j ((w ^ (a₂ * b₁))⁻¹) * (U ^ a₁ * U ^ a₂ * (V ^ (q' ^ a₂ * b₁) * V ^ b₂)) := by
        rw [← hj]; simp only [mul_assoc]

private lemma clockGL_mul_inv {k : Type*} [Field k] (n : ℕ) (z : kˣ) :
    Matrix.diagonal (fun i : Fin n => ((z⁻¹ : kˣ) : k) ^ (i.1 : ℕ)) *
      Matrix.diagonal (fun i : Fin n => (z : k) ^ (i.1 : ℕ)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  refine (congrArg Matrix.diagonal (funext fun i => ?_)).trans Matrix.diagonal_one
  rw [← mul_pow, Units.inv_mul, one_pow]

private lemma clockGL_inv_mul {k : Type*} [Field k] (n : ℕ) (z : kˣ) :
    Matrix.diagonal (fun i : Fin n => (z : k) ^ (i.1 : ℕ)) *
      Matrix.diagonal (fun i : Fin n => ((z⁻¹ : kˣ) : k) ^ (i.1 : ℕ)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  refine (congrArg Matrix.diagonal (funext fun i => ?_)).trans Matrix.diagonal_one
  rw [← mul_pow, Units.mul_inv, one_pow]

private def clockGL {k : Type*} [Field k] (n : ℕ) (z : kˣ) :
    Matrix.GeneralLinearGroup (Fin n) k :=
  ⟨Matrix.diagonal (fun i : Fin n => ((z⁻¹ : kˣ) : k) ^ (i.1 : ℕ)),
   Matrix.diagonal (fun i : Fin n => (z : k) ^ (i.1 : ℕ)),
   clockGL_mul_inv n z,
   clockGL_inv_mul n z⟩

private lemma shiftPerm_left_inv {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (⟨((i.1 + 1) % n + (n - 1)) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
  ext; dsimp only
  rw [Nat.mod_add_mod, show i.1 + 1 + (n - 1) = i.1 + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

private lemma shiftPerm_right_inv {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (⟨((i.1 + (n - 1)) % n + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
  ext; dsimp only
  rw [Nat.mod_add_mod, show i.1 + (n - 1) + 1 = i.1 + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

private def shiftPerm (n : ℕ) (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.1 + (n - 1)) % n, Nat.mod_lt _ hn⟩
  left_inv := shiftPerm_left_inv hn
  right_inv := shiftPerm_right_inv hn

private lemma permMatrix_mul_symm {k : Type*} [Field k] {n : ℕ} (e : Equiv.Perm (Fin n)) :
    Matrix.of (fun i j : Fin n => if e i = j then (1 : k) else 0) *
      Matrix.of (fun i j : Fin n => if e.symm i = j then (1 : k) else 0) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e i)
    (fun b _ hb => by rw [if_neg hb.symm, zero_mul])
    (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl, one_mul]
  by_cases h : i = j
  · subst h; rw [if_pos (Equiv.symm_apply_apply _ _), if_pos rfl]
  · rw [if_neg fun he => h ((Equiv.symm_apply_apply _ i).symm.trans he), if_neg h]

private def shiftGL (k : Type*) [Field k] (n : ℕ) (hn : 0 < n) :
    Matrix.GeneralLinearGroup (Fin n) k :=
  ⟨Matrix.of (fun i j : Fin n => if shiftPerm n hn i = j then (1 : k) else 0),
   Matrix.of (fun i j : Fin n => if (shiftPerm n hn).symm i = j then (1 : k) else 0),
   permMatrix_mul_symm (shiftPerm n hn),
   permMatrix_mul_symm (shiftPerm n hn).symm⟩

private lemma clock_shift_props {k : Type*} [Field k] [Fintype k] (z : kˣ) :
    let n := Fintype.card k - 1
    let hn : 0 < n := Nat.sub_pos_of_lt Fintype.one_lt_card
    let A := clockGL n z
    let B := shiftGL k n hn
    A ^ n = 1 ∧ B ^ n = 1 ∧
      A * B = Units.map (Matrix.scalar (Fin n)).toMonoidHom z * B ^ (Fintype.card k) * A := by
  intro n hn A B
  let _ : DecidableEq k := Classical.decEq k
  have hcard : Fintype.card kˣ = n := Fintype.card_units k
  have hzn : z ^ n = 1 := by rw [← hcard, pow_card_eq_one]
  have hzinv : (z⁻¹ : kˣ) ^ n = 1 := by rw [inv_pow, hzn, inv_one]
  have hAn : A ^ n = 1 := by
    apply Units.ext
    change (Matrix.diagonal (fun i : Fin n => ((z⁻¹ : kˣ) : k) ^ i.1)) ^ n = 1
    rw [Matrix.diagonal_pow]
    refine (congrArg Matrix.diagonal (funext fun i => ?_)).trans Matrix.diagonal_one
    rw [Pi.pow_apply, ← pow_mul, mul_comm, pow_mul, ← Units.val_pow_eq_pow_val,
      hzinv, Units.val_one, one_pow]
  have hBpow : ∀ m : ℕ, (B ^ m).1 =
      Matrix.of (fun i j : Fin n => if i.1 + m ≡ j.1 [MOD n] then (1 : k) else 0) := by
    intro m
    induction m with
    | zero =>
      ext i j
      simp only [pow_zero, Units.val_one, Matrix.one_apply, add_zero, Matrix.of_apply,
        Nat.ModEq, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2, Fin.ext_iff]
    | succ m ih =>
      ext i j
      rw [pow_succ, Units.val_mul, ih, Matrix.mul_apply]
      let j₀ : Fin n := ⟨(i.1 + m) % n, Nat.mod_lt _ hn⟩
      rw [Finset.sum_eq_single j₀
        (fun t _ ht => by
          have hne : ¬ (i.1 + m ≡ t.1 [MOD n]) := by
            intro he; apply ht; ext
            change t.1 = (i.1 + m) % n
            rw [Nat.ModEq, Nat.mod_eq_of_lt t.2] at he; exact he.symm
          simp [hne])
        (fun h => (h (Finset.mem_univ j₀)).elim)]
      have hmod : i.1 + m ≡ j₀.1 [MOD n] := by
        simp [j₀, Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt _ hn)]
      simp only [Matrix.of_apply, if_pos hmod, one_mul, B, shiftGL, shiftPerm,
        Equiv.coe_fn_mk, Fin.ext_iff, j₀]
      have hiff : ((i.1 + m) % n + 1) % n = j.1 ↔ i.1 + (m + 1) ≡ j.1 [MOD n] := by
        rw [Nat.mod_add_mod, ← add_assoc, Nat.ModEq, Nat.mod_eq_of_lt j.2]
      by_cases h : i.1 + (m + 1) ≡ j.1 [MOD n]
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h]
  have hBn : B ^ n = 1 := by
    apply Units.ext
    rw [hBpow n]
    ext i j
    change (if (i.1 + n) % n = j.1 % n then (1 : k) else 0) = (1 : Matrix (Fin n) (Fin n) k) i j
    rw [Matrix.one_apply, Nat.add_mod_right, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (Fin.val_ne_of_ne h), if_neg h]
  have hBq : B ^ (Fintype.card k) = B := by
    have hq : Fintype.card k = n + 1 := by have := Fintype.one_lt_card (α := k); omega
    rw [hq, pow_succ, hBn, one_mul]
  refine ⟨hAn, hBn, ?_⟩
  rw [hBq]
  apply Units.ext
  ext i j
  change (A.1 * B.1) i j = (Matrix.scalar (Fin n) (z : k) * B.1 * A.1) i j
  change (Matrix.diagonal (fun t : Fin n => ((z⁻¹ : kˣ) : k) ^ t.1) * B.1) i j =
    (Matrix.diagonal (fun _ : Fin n => (z : k)) * B.1 *
      Matrix.diagonal (fun t : Fin n => ((z⁻¹ : kˣ) : k) ^ t.1)) i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [B, shiftGL, Matrix.of_apply, mul_ite, mul_zero, mul_one, ite_mul, zero_mul]
  by_cases hij : shiftPerm n hn i = j
  · rw [if_pos hij, if_pos hij]
    have hj_eq : j.1 = (i.1 + 1) % n := by simpa [shiftPerm, Fin.ext_iff] using hij.symm
    have hpow_j : ((z⁻¹ : kˣ) : k) ^ j.1 = ((z⁻¹ : kˣ) : k) ^ (i.1 + 1) := by
      rw [hj_eq, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
        pow_mod_eq_of_pow_eq_one hzinv]
    rw [hpow_j, pow_succ', ← mul_assoc, Units.mul_inv, one_mul]
  · rw [if_neg hij, if_neg hij]

private structure ExtPair (A Γ : Type*) where
  fst : A
  snd : Γ

private lemma central_ext_surj {k Γ₀ Γ₁ : Type*} [Field k] [Fintype k]
    [Group Γ₀] [Group Γ₁] (res : Γ₁ →* Γ₀)
    {f₀ : Γ₀ → Γ₀ → kˣ} (hf₀ : FinCocycle2 f₀)
    {M' d : ℕ} (hM' : 0 < M') (hd : 0 < d) (hcop_qd : Nat.Coprime (Fintype.card k) d)
    {φ₁ τ₁ : Γ₁}
    (hφ₁ : φ₁ ^ ((Fintype.card k - 1) * M') = 1)
    (hτ₁ : τ₁ ^ ((Fintype.card k - 1) * d) = 1)
    (hconj₁ : φ₁ * τ₁ * φ₁⁻¹ = τ₁ ^ Fintype.card k)
    (hbij : Function.Bijective
      (fun p : Fin ((Fintype.card k - 1) * M') × Fin ((Fintype.card k - 1) * d) =>
        φ₁ ^ p.1.1 * τ₁ ^ p.2.1))
    (hφ₀ : (res φ₁) ^ M' = 1) (hτ₀ : (res τ₁) ^ d = 1) :
    let n := Fintype.card k - 1
    let j := Units.map (Matrix.scalar (Fin n)).toMonoidHom
    ∃ (s₁ : Γ₁ → Matrix.GeneralLinearGroup (Fin n) k)
      (fρ : Γ₁ → Γ₁ → kˣ),
      (∀ g₁ g₂ : Γ₁, s₁ g₁ * s₁ g₂ = j (fρ g₁ g₂) * s₁ (g₁ * g₂)) ∧
      FinCohom2 fρ (fun g₁ g₂ => f₀ (res g₁) (res g₂)) := by
  intro n j
  let _ : DecidableEq k := Classical.decEq k
  have hq_gt : 1 < Fintype.card k := Fintype.one_lt_card
  set q := Fintype.card k
  have hn_pos : 0 < n := Nat.sub_pos_of_lt hq_gt
  have hqn_eq : q = n + 1 := by omega
  have hcard_u : Fintype.card kˣ = n := Fintype.card_units k
  have hpow_n : ∀ a : kˣ, a ^ n = 1 := fun a => by rw [← hcard_u, pow_card_eq_one]
  have hnM' : 0 < n * M' := Nat.mul_pos hn_pos hM'
  have hnd : 0 < n * d := Nat.mul_pos hn_pos hd
  have hcop_qnd : Nat.Coprime q (n * d) := by
    refine Nat.Coprime.mul_right ?_ hcop_qd
    rw [hqn_eq]; exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left n)
  set q' : ℕ := (Nat.gcdA q (n * d)).natMod (n * d)
  have hqq' : q * q' ≡ 1 [MOD n * d] := by
    rcases eq_or_ne (n * d) 1 with h1 | hne1
    · rw [h1]; exact Nat.modEq_one
    have hbez : (q : ℤ) * q.gcdA (n * d) + ((n * d : ℕ) : ℤ) * q.gcdB (n * d) = 1 := by
      have := Nat.gcd_eq_gcd_ab q (n * d)
      rw [hcop_qnd.gcd_eq_one, Nat.cast_one] at this; linarith
    rw [← Int.natCast_modEq_iff]
    have hq'_eq : (q' : ℤ) = Nat.gcdA q (n * d) % ((n * d : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
    rw [Int.ModEq, Nat.cast_mul q q', Nat.cast_one, hq'_eq, Int.mul_emod, Int.emod_emod,
      ← Int.mul_emod,
      show (q : ℤ) * Nat.gcdA q (n * d) = 1 + (-Nat.gcdB q (n * d)) * ((n * d : ℕ) : ℤ) by
        linarith,
      Int.add_mul_emod_self_right]
  have hqn : q ≡ 1 [MOD n] := by
    rw [hqn_eq, Nat.ModEq, add_comm n 1, Nat.add_mod_right]
  have hq'n : q' ≡ 1 [MOD n] := by
    have h1 : q * q' ≡ 1 [MOD n] := Nat.ModEq.of_dvd (dvd_mul_right n d) hqq'
    have h2 : 1 * q' ≡ q * q' [MOD n] := (hqn.mul_right q').symm
    simpa only [one_mul] using h2.trans h1
  obtain ⟨fn, hfn, hcohn, hfn1l, hfn1r⟩ := finCocycle2_normalize hf₀
  let extEq : ∀ {x y : ExtPair kˣ Γ₀}, x.fst = y.fst → x.snd = y.snd → x = y :=
    fun {x y} h1 h2 => by cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl
  let _ : Group (ExtPair kˣ Γ₀) :=
    { mul := fun x y => ⟨x.fst * y.fst * fn x.snd y.snd, x.snd * y.snd⟩
      one := ⟨1, 1⟩
      inv := fun x => ⟨(x.fst * fn x.snd x.snd⁻¹)⁻¹, x.snd⁻¹⟩
      mul_assoc := fun x y z => extEq (by
        have hc := hfn x.snd y.snd z.snd
        calc (x.fst * y.fst * fn x.snd y.snd) * z.fst * fn (x.snd * y.snd) z.snd
            = x.fst * y.fst * z.fst * (fn (x.snd * y.snd) z.snd * fn x.snd y.snd) := by
              simp only [mul_left_comm, mul_comm]
          _ = x.fst * y.fst * z.fst * (fn y.snd z.snd * fn x.snd (y.snd * z.snd)) := by rw [hc]
          _ = x.fst * (y.fst * z.fst * fn y.snd z.snd) * fn x.snd (y.snd * z.snd) := by
              simp only [mul_left_comm, mul_comm])
        (mul_assoc x.snd y.snd z.snd)
      one_mul := fun x =>
        extEq (by show 1 * x.fst * fn 1 x.snd = x.fst; simp [hfn1l]) (one_mul x.snd)
      mul_one := fun x =>
        extEq (by show x.fst * 1 * fn x.snd 1 = x.fst; simp [hfn1r]) (mul_one x.snd)
      inv_mul_cancel := fun x => extEq (by
        show (x.fst * fn x.snd x.snd⁻¹)⁻¹ * x.fst * fn x.snd⁻¹ x.snd = 1
        have hc := hfn x.snd x.snd⁻¹ x.snd
        simp only [inv_mul_cancel, mul_inv_cancel, hfn1l, hfn1r, one_mul, mul_one] at hc
        rw [← hc, mul_assoc, inv_mul_cancel])
        (inv_mul_cancel x.snd) }
  let ι : kˣ →* ExtPair kˣ Γ₀ :=
    { toFun := fun a => ⟨a, 1⟩
      map_one' := rfl
      map_mul' := fun a b => extEq (by show a * b = a * b * fn 1 1; simp [hfn1l]) (one_mul 1).symm }
  have hι_comm : ∀ (a : kˣ) (x : ExtPair kˣ Γ₀), ι a * x = x * ι a := fun a x =>
    extEq (by show a * x.fst * fn 1 x.snd = x.fst * a * fn x.snd 1; simp [hfn1l, hfn1r, mul_comm])
      ((one_mul x.snd).trans (mul_one x.snd).symm)
  have hsnd_pow : ∀ (x : ExtPair kˣ Γ₀) (m : ℕ), (x ^ m).snd = x.snd ^ m := fun x m => by
    induction m with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ m ih => rw [pow_succ, pow_succ]; exact congrArg (· * x.snd) ih
  let Φ : ExtPair kˣ Γ₀ := ⟨1, res φ₁⟩
  let T : ExtPair kˣ Γ₀ := ⟨1, res τ₁⟩
  have hΦ_pow : Φ ^ (n * M') = 1 := by
    have heq : Φ ^ M' = ι (Φ ^ M').fst := extEq rfl ((hsnd_pow Φ M').trans hφ₀)
    rw [mul_comm, pow_mul, heq, ← map_pow, hpow_n, map_one]
  have hT_pow : T ^ (n * d) = 1 := by
    have heq : T ^ d = ι (T ^ d).fst := extEq rfl ((hsnd_pow T d).trans hτ₀)
    rw [mul_comm, pow_mul, heq, ← map_pow, hpow_n, map_one]
  let zE : ExtPair kˣ Γ₀ := Φ * T * Φ⁻¹ * (T ^ q)⁻¹
  have hzE_snd : zE.snd = 1 := by
    change res φ₁ * res τ₁ * (res φ₁)⁻¹ * (T ^ q).snd⁻¹ = 1
    rw [hsnd_pow T q]
    change res φ₁ * res τ₁ * (res φ₁)⁻¹ * ((res τ₁) ^ q)⁻¹ = 1
    rw [← map_inv, ← map_mul, ← map_mul, hconj₁, map_pow, mul_inv_cancel]
  set z : kˣ := zE.fst
  have hΦT : Φ * T = ι z * T ^ q * Φ :=
    eq_mul_of_mul_inv_eq (eq_mul_of_mul_inv_eq (extEq rfl hzE_snd : zE = ι z))
  let e : Γ₁ ≃ Fin (n * M') × Fin (n * d) := (Equiv.ofBijective _ hbij).symm
  have he_spec : ∀ g : Γ₁, φ₁ ^ (e g).1.1 * τ₁ ^ (e g).2.1 = g := fun g =>
    (Equiv.ofBijective _ hbij).apply_symm_apply g
  have he_mul : ∀ g₁ g₂ : Γ₁,
      e (g₁ * g₂) =
        (⟨((e g₁).1.1 + (e g₂).1.1) % (n * M'), Nat.mod_lt _ hnM'⟩,
         ⟨(q' ^ (e g₂).1.1 * (e g₁).2.1 + (e g₂).2.1) % (n * d), Nat.mod_lt _ hnd⟩) := by
    intro g₁ g₂
    apply (Equiv.ofBijective _ hbij).injective
    rw [(Equiv.ofBijective _ hbij).apply_symm_apply]
    have hrel := metacyclic_rel (1 : kˣ →* Γ₁) (fun _ h => by simp)
      (U := φ₁) (V := τ₁) (w := 1) (one_pow n) hφ₁ hτ₁
      (by simpa using eq_mul_of_mul_inv_eq hconj₁) hqn hqq' hq'n
      (e g₁).1.1 (e g₁).2.1 (e g₂).1.1 (e g₂).2.1
    simp only [MonoidHom.one_apply, one_mul] at hrel
    exact (hrel.symm.trans (congrArg₂ (· * ·) (he_spec g₁) (he_spec g₂))).symm
  have hcs := clock_shift_props z
  set A := clockGL n z
  set B := shiftGL k n hn_pos
  have hA_pow : A ^ (n * M') = 1 := by rw [pow_mul, hcs.1, one_pow]
  have hB_pow : B ^ (n * d) = 1 := by rw [pow_mul, hcs.2.1, one_pow]
  have hj_comm : ∀ (a : kˣ) (M : Matrix.GeneralLinearGroup (Fin n) k), j a * M = M * j a :=
    fun a M => Units.ext (Matrix.scalar_commute (a : k) (fun b => mul_comm _ b) M.1)
  let s₁ : Γ₁ → Matrix.GeneralLinearGroup (Fin n) k :=
    fun g => A ^ (e g).1.1 * B ^ (e g).2.1
  let fρ : Γ₁ → Γ₁ → kˣ := fun g₁ g₂ => (z ^ ((e g₂).1.1 * (e g₁).2.1))⁻¹
  have hs₁_mul : ∀ g₁ g₂ : Γ₁, s₁ g₁ * s₁ g₂ = j (fρ g₁ g₂) * s₁ (g₁ * g₂) := fun g₁ g₂ => by
    dsimp only [s₁, fρ]
    rw [he_mul g₁ g₂]
    exact metacyclic_rel j hj_comm (hpow_n z) hA_pow hB_pow hcs.2.2 hqn hqq' hq'n _ _ _ _
  let E₁ : Γ₁ → ExtPair kˣ Γ₀ := fun g => Φ ^ (e g).1.1 * T ^ (e g).2.1
  have hE₁_snd : ∀ g : Γ₁, (E₁ g).snd = res g := fun g => by
    change (Φ ^ (e g).1.1).snd * (T ^ (e g).2.1).snd = res g
    rw [hsnd_pow, hsnd_pow]
    change (res φ₁) ^ (e g).1.1 * (res τ₁) ^ (e g).2.1 = res g
    rw [← map_pow, ← map_pow, ← map_mul, he_spec g]
  have hE₁_mul : ∀ g₁ g₂ : Γ₁, E₁ g₁ * E₁ g₂ = ι (fρ g₁ g₂) * E₁ (g₁ * g₂) := fun g₁ g₂ => by
    dsimp only [E₁, fρ]
    rw [he_mul g₁ g₂]
    exact metacyclic_rel ι hι_comm (hpow_n z) hΦ_pow hT_pow hΦT hqn hqq' hq'n _ _ _ _
  have hcoh_fn : FinCohom2 fρ (fun g₁ g₂ => fn (res g₁) (res g₂)) := by
    refine ⟨fun g => ((E₁ g).fst)⁻¹, fun g₁ g₂ => ?_⟩
    have hfst := congrArg ExtPair.fst (hE₁_mul g₁ g₂)
    change (E₁ g₁).fst * (E₁ g₂).fst * fn (E₁ g₁).snd (E₁ g₂).snd =
      fρ g₁ g₂ * (E₁ (g₁ * g₂)).fst * fn 1 (E₁ (g₁ * g₂)).snd at hfst
    rw [hE₁_snd g₁, hE₁_snd g₂, hfn1l, mul_one] at hfst
    dsimp only [finCob2]
    rw [inv_inv]
    set x₁ := (E₁ g₁).fst
    set x₂ := (E₁ g₂).fst
    set x₁₂ := (E₁ (g₁ * g₂)).fst
    set w := fρ g₁ g₂
    set v := fn (res g₁) (res g₂)
    apply mul_left_cancel (a := x₁ * x₂)
    calc (x₁ * x₂) * v = x₁ * x₂ * v := rfl
      _ = w * x₁₂ := hfst
      _ = w * ((x₁ * x₂) * ((x₁)⁻¹ * (x₂)⁻¹) * x₁₂) := by
          rw [mul_comm x₁ x₂, ← mul_inv_rev, mul_inv_cancel, one_mul]
      _ = (x₁ * x₂) * (w * ((x₁)⁻¹ * (x₂)⁻¹ * x₁₂)) := by
          rw [mul_assoc (x₁ * x₂), mul_left_comm w (x₁ * x₂)]
  have hcoh_back : FinCohom2 (fun g₁ g₂ => fn (res g₁) (res g₂))
      (fun g₁ g₂ => f₀ (res g₁) (res g₂)) := by
    obtain ⟨b₀, hb₀⟩ := finCohom2_symm hcohn
    exact ⟨fun g => b₀ (res g),
      fun g₁ g₂ => by simpa [finCob2, map_mul] using hb₀ (res g₁) (res g₂)⟩
  exact ⟨s₁, fρ, hs₁_mul, finCohom2_trans hcoh_fn hcoh_back⟩

private lemma krull_z2_factors {K L A : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {f : (L ≃ₐ[K] L) → (L ≃ₐ[K] L) → A}
    (hlc : IsLocallyConstant (Function.uncurry f)) :
    ∃ (E : IntermediateField K L) (_ : FiniteDimensional K E) (_ : Normal K E),
      ∀ σ₁ σ₂ τ₁ τ₂ : L ≃ₐ[K] L,
        AlgEquiv.restrictNormalHom E σ₁ = AlgEquiv.restrictNormalHom E σ₂ →
        AlgEquiv.restrictNormalHom E τ₁ = AlgEquiv.restrictNormalHom E τ₂ →
        f σ₁ τ₁ = f σ₂ τ₂ := by
  let G := L ≃ₐ[K] L
  have hopen : ∀ p : G × G, ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧
      ∀ n₁ ∈ N, ∀ n₂ ∈ N, f (p.1 * n₁) (p.2 * n₂) = f p.1 p.2 := fun p => by
    have hev : ∀ᶠ q : G × G in nhds p, f q.1 q.2 = f p.1 p.2 :=
      (IsLocallyConstant.iff_eventually_eq (Function.uncurry f)).mp hlc p
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
    obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := hev
    have hU₁' : {x | U₁ x} ∈ nhds (p.1 * 1) := by rw [mul_one]; exact hU₁
    have hU₂' : {y | U₂ y} ∈ nhds (p.2 * 1) := by rw [mul_one]; exact hU₂
    have h1 : (fun g => p.1 * g) ⁻¹' {x | U₁ x} ∈ nhds (1 : G) :=
      (continuous_const_mul p.1).continuousAt.preimage_mem_nhds hU₁'
    have h2 : (fun g => p.2 * g) ⁻¹' {y | U₂ y} ∈ nhds (1 : G) :=
      (continuous_const_mul p.2).continuousAt.preimage_mem_nhds hU₂'
    have h12 : ((fun g => p.1 * g) ⁻¹' {x | U₁ x}) ∩
        ((fun g => p.2 * g) ⁻¹' {y | U₂ y}) ∈ nhds (1 : G) :=
      Filter.inter_mem h1 h2
    rw [krullTopology_mem_nhds_one_iff_of_normal K L] at h12
    obtain ⟨E, hEf, hEn, hEsub⟩ := h12
    have hnorm : E.fixingSubgroup.Normal :=
      (E.restrictNormalHom_ker ▸ MonoidHom.normal_ker _)
    refine ⟨E.fixingSubgroup, hnorm, E.fixingSubgroup_isOpen, fun n₁ hn₁ n₂ hn₂ =>
      hU (hEsub hn₁).1 (hEsub hn₂).2⟩
  choose N hNn hNo hNeq using hopen
  let V : G × G → Set (G × G) := fun p =>
    ((fun g => p.1 * g) '' (N p : Set G)) ×ˢ ((fun g => p.2 * g) '' (N p : Set G))
  have hVo : ∀ p, IsOpen (V p) := fun p =>
    ((isOpenMap_mul_left p.1) _ (hNo p)).prod ((isOpenMap_mul_left p.2) _ (hNo p))
  have hVmem : ∀ p, p ∈ V p := fun p =>
    ⟨⟨1, (N p).one_mem, mul_one p.1⟩, ⟨1, (N p).one_mem, mul_one p.2⟩⟩
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover V hVo
    fun p _ => Set.mem_iUnion.mpr ⟨p, hVmem p⟩
  let H : Subgroup G := ⨅ p ∈ S, N p
  have hHo : IsOpen (H : Set G) := by
    have : (H : Set G) = ⋂ p ∈ S, (N p : Set G) := by simp [H]
    rw [this]
    exact isOpen_biInter_finset fun p _ => hNo p
  obtain ⟨E, hEf, hEn, hEsub⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal K L _).mp (hHo.mem_nhds H.one_mem)
  refine ⟨E, hEf, hEn, fun σ₁ σ₂ τ₁ τ₂ hσ hτ => ?_⟩
  have hmem1 : σ₁⁻¹ * σ₂ ∈ H := hEsub (by
    change σ₁⁻¹ * σ₂ ∈ E.fixingSubgroup
    rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, hσ,
      inv_mul_cancel])
  have hmem2 : τ₁⁻¹ * τ₂ ∈ H := hEsub (by
    change τ₁⁻¹ * τ₂ ∈ E.fixingSubgroup
    rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, hτ,
      inv_mul_cancel])
  obtain ⟨p, hpS, hp1, hp2⟩ := Set.mem_iUnion₂.mp (hScov (Set.mem_univ (σ₁, τ₁)))
  obtain ⟨n₁, hn₁, rfl⟩ := hp1
  obtain ⟨n₂, hn₂, rfl⟩ := hp2
  have hHle : H ≤ N p := biInf_le N hpS
  have hm1 : n₁ * ((p.1 * n₁)⁻¹ * σ₂) ∈ N p := (N p).mul_mem hn₁ (hHle hmem1)
  have hm2 : n₂ * ((p.2 * n₂)⁻¹ * τ₂) ∈ N p := (N p).mul_mem hn₂ (hHle hmem2)
  have e1 : σ₂ = p.1 * (n₁ * ((p.1 * n₁)⁻¹ * σ₂)) := by group
  have e2 : τ₂ = p.2 * (n₂ * ((p.2 * n₂)⁻¹ * τ₂)) := by group
  rw [hNeq p n₁ hn₁ n₂ hn₂, e1, e2, hNeq p _ hm1 _ hm2]

private lemma monic_coprime_lift_ps {k : Type*} [Field k]
    {P : (PowerSeries k)[X]} (hPm : P.Monic)
    {g₀ h₀ : k[X]} (hgm : g₀.Monic) (hhm : h₀.Monic) (hcop : IsCoprime g₀ h₀)
    (hmod : P.map ((PowerSeries.constantCoeff : PowerSeries k →+* k)) = g₀ * h₀) :
    ∃ G H : (PowerSeries k)[X], G.Monic ∧ H.Monic ∧
      G.map ((PowerSeries.constantCoeff : PowerSeries k →+* k)) = g₀ ∧
      H.map ((PowerSeries.constantCoeff : PowerSeries k →+* k)) = h₀ ∧ P = G * H := by
  let R := PowerSeries k
  let cc : R →+* k := (PowerSeries.constantCoeff : PowerSeries k →+* k)
  let r := g₀.natDegree
  let s := h₀.natDegree
  have hdegP : P.natDegree = r + s := by
    have : (P.map cc).natDegree = P.natDegree := hPm.natDegree_map cc
    rw [← this, hmod, hgm.natDegree_mul hhm]
  obtain ⟨u₀, v₀, huv⟩ := hcop
  let liftPoly : k[X] → R[X] := Polynomial.map PowerSeries.C
  have hcc_lift : ∀ q : k[X], (liftPoly q).map cc = q := fun q => by
    rw [Polynomial.map_map, show cc.comp PowerSeries.C = RingHom.id k from
      RingHom.ext PowerSeries.constantCoeff_C, Polynomial.map_id]
  have hdeg_lift : ∀ q : k[X], (liftPoly q).degree = q.degree := fun q =>
    Polynomial.degree_map_eq_of_injective PowerSeries.C_injective q
  have hstep : ∀ (m : ℕ) (gm hm : R[X]),
      gm.Monic → hm.Monic → gm.natDegree = r → hm.natDegree = s →
      gm.map cc = g₀ → hm.map cc = h₀ →
      (∀ i, ∀ j < m + 1, PowerSeries.coeff j ((P - gm * hm).coeff i) = 0) →
      ∃ α β : k[X], α.degree < (r : WithBot ℕ) ∧ β.degree < (s : WithBot ℕ) ∧
        let gm' := gm + Polynomial.C (PowerSeries.X ^ (m + 1) : R) * liftPoly α
        let hm' := hm + Polynomial.C (PowerSeries.X ^ (m + 1) : R) * liftPoly β
        gm'.Monic ∧ hm'.Monic ∧ gm'.natDegree = r ∧ hm'.natDegree = s ∧
        gm'.map cc = g₀ ∧ hm'.map cc = h₀ ∧
        (∀ i, ∀ j < m + 2, PowerSeries.coeff j ((P - gm' * hm').coeff i) = 0) := by
    intro m gm hm hgmm hhmm hgdr hgds hgcc hhcc hvan
    let Δ : k[X] := ∑ i ∈ Finset.range (r + s),
      Polynomial.monomial i (PowerSeries.coeff (m + 1) ((P - gm * hm).coeff i))
    have hΔ_coeff : ∀ i, Δ.coeff i =
        PowerSeries.coeff (m + 1) ((P - gm * hm).coeff i) := fun i => by
      simp only [Δ, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        Finset.sum_ite_eq', Finset.mem_range]
      split_ifs with hi
      · rfl
      · symm
        have hlt : r + s ≤ i := not_lt.mp hi
        have hghm : (gm * hm).Monic := hgmm.mul hhmm
        have hghd : (gm * hm).natDegree = r + s := by rw [hgmm.natDegree_mul hhmm, hgdr, hgds]
        rcases eq_or_lt_of_le hlt with rfl | hgt
        · rw [Polynomial.coeff_sub, ← hdegP, ← Polynomial.leadingCoeff, hPm.leadingCoeff,
            hdegP, ← hghd, ← Polynomial.leadingCoeff, hghm.leadingCoeff, sub_self, map_zero]
        · rw [Polynomial.coeff_sub,
            Polynomial.coeff_eq_zero_of_natDegree_lt (hdegP ▸ hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hghd ▸ hgt), sub_self, map_zero]
    have hΔ_deg : Δ.degree < ((r + s : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe (r + s))).mpr ?_)
      intro i hi
      exact (Polynomial.degree_monomial_le i _).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
    let α : k[X] := (v₀ * Δ) %ₘ g₀
    let qd : k[X] := (v₀ * Δ) /ₘ g₀
    let β : k[X] := u₀ * Δ + qd * h₀
    have hα_deg : α.degree < (r : WithBot ℕ) := by
      rw [show (r : WithBot ℕ) = g₀.degree from (Polynomial.degree_eq_natDegree hgm.ne_zero).symm]
      exact Polynomial.degree_modByMonic_lt _ hgm
    have hαβ : α * h₀ + β * g₀ = Δ := by
      have hdiv : α + g₀ * qd = v₀ * Δ := Polynomial.modByMonic_add_div (v₀ * Δ) g₀
      calc α * h₀ + (u₀ * Δ + qd * h₀) * g₀
          = (α + g₀ * qd) * h₀ + u₀ * g₀ * Δ := by ring
        _ = (u₀ * g₀ + v₀ * h₀) * Δ := by rw [hdiv]; ring
        _ = Δ := by rw [huv, one_mul]
    have hβ_deg : β.degree < (s : WithBot ℕ) := by
      have hbg : (β * g₀).degree < ((r + s : ℕ) : WithBot ℕ) := by
        have heq : β * g₀ = Δ - α * h₀ := eq_sub_of_add_eq' hαβ
        rw [heq]
        refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt hΔ_deg ?_)
        rcases eq_or_ne α 0 with hα0 | hα0
        · simp [hα0]
        · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hhm.ne_zero]
          have : α.natDegree < r := by
            rw [Polynomial.degree_eq_natDegree hα0] at hα_deg
            exact WithBot.coe_lt_coe.mp hα_deg
          rw [Polynomial.degree_eq_natDegree hα0]
          exact_mod_cast (show α.natDegree + s < r + s by omega)
      rcases eq_or_ne β 0 with hβ0 | hβ0
      · simp [hβ0]
      · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hβ0,
          Polynomial.degree_eq_natDegree hgm.ne_zero] at hbg
        have : β.natDegree + r < r + s := by exact_mod_cast hbg
        rw [Polynomial.degree_eq_natDegree hβ0]
        exact_mod_cast (show β.natDegree < s by omega)
    have hadd_monic : ∀ (pm : R[X]) (γ : k[X]) (d : ℕ),
        pm.Monic → pm.natDegree = d → γ.degree < (d : WithBot ℕ) →
        let pm' := pm + Polynomial.C (PowerSeries.X ^ (m + 1) : R) * liftPoly γ
        pm'.Monic ∧ pm'.natDegree = d ∧ pm'.map cc = pm.map cc := by
      intro pm γ d hpmm hpmd hγd pm'
      have hlt : (Polynomial.C (PowerSeries.X ^ (m + 1) : R) * liftPoly γ).degree < pm.degree := by
        refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        have hC : (Polynomial.C (PowerSeries.X ^ (m + 1) : R)).degree ≤ 0 := Polynomial.degree_C_le
        rw [hdeg_lift, Polynomial.degree_eq_natDegree hpmm.ne_zero, hpmd]
        exact (add_le_add_left hC _).trans_lt (by simpa only [zero_add] using hγd)
      refine ⟨hpmm.add_of_left hlt, ?_, ?_⟩
      · rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hpmd]
      · have hccX : cc (PowerSeries.X ^ (m + 1)) = 0 := by
          rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero m)]
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hccX,
          map_zero, zero_mul, add_zero]
    obtain ⟨hgm'm, hgm'd, hgm'c⟩ := hadd_monic gm α r hgmm hgdr hα_deg
    obtain ⟨hhm'm, hhm'd, hhm'c⟩ := hadd_monic hm β s hhmm hgds hβ_deg
    refine ⟨α, β, hα_deg, hβ_deg, hgm'm, hhm'm, hgm'd, hhm'd,
      hgm'c.trans hgcc, hhm'c.trans hhcc, fun i j hj => ?_⟩
    set Xm : R := PowerSeries.X ^ (m + 1)
    have hexp : P - (gm + Polynomial.C Xm * liftPoly α) * (hm + Polynomial.C Xm * liftPoly β) =
        (P - gm * hm) - Polynomial.C Xm * (liftPoly α * hm + gm * liftPoly β) -
          Polynomial.C (Xm * Xm) * (liftPoly α * liftPoly β) := by rw [Polynomial.C_mul]; ring
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, map_sub, map_sub]
    have hsq : PowerSeries.coeff j (Xm * Xm * (liftPoly α * liftPoly β).coeff i) = 0 := by
      dsimp only [Xm]
      rw [← pow_add, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    rw [hsq, sub_zero]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
    · rw [hvan i j hlt, PowerSeries.coeff_X_pow_mul', if_neg (by omega), sub_zero]
    · rw [PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff, ← Polynomial.coeff_map,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        hcc_lift, hcc_lift, hgcc, hhcc, mul_comm g₀ β, hαβ, hΔ_coeff, sub_self]
  let gInit : R[X] := liftPoly g₀
  let hInit : R[X] := liftPoly h₀
  have hgIm : gInit.Monic := hgm.map PowerSeries.C
  have hhIm : hInit.Monic := hhm.map PowerSeries.C
  have hgId : gInit.natDegree = r := hgm.natDegree_map PowerSeries.C
  have hhId : hInit.natDegree = s := hhm.natDegree_map PowerSeries.C
  have hgIc : gInit.map cc = g₀ := hcc_lift g₀
  have hhIc : hInit.map cc = h₀ := hcc_lift h₀
  have hIvan : ∀ i, ∀ j < 1, PowerSeries.coeff j ((P - gInit * hInit).coeff i) = 0 := by
    intro i j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [PowerSeries.coeff_zero_eq_constantCoeff, ← Polynomial.coeff_map,
      Polynomial.map_sub, Polynomial.map_mul, hmod, hgIc, hhIc, sub_self, Polynomial.coeff_zero]
  let State (m : ℕ) := { p : R[X] × R[X] //
    p.1.Monic ∧ p.2.Monic ∧ p.1.natDegree = r ∧ p.2.natDegree = s ∧
    p.1.map cc = g₀ ∧ p.2.map cc = h₀ ∧
    ∀ i, ∀ j < m + 1, PowerSeries.coeff j ((P - p.1 * p.2).coeff i) = 0 }
  have nextSt : ∀ m : ℕ, ∀ st : State m, { st' : State (m + 1) //
      (∃ α : k[X], st'.1.1 = st.1.1 + Polynomial.C (PowerSeries.X ^ (m + 1) : R) * liftPoly α) ∧
      (∃ β : k[X], st'.1.2 = st.1.2 + Polynomial.C (PowerSeries.X ^ (m + 1) : R) * liftPoly β) } :=
    fun m st => by
      let hs := hstep m st.1.1 st.1.2 st.2.1 st.2.2.1 st.2.2.2.1
        st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2
      let α := hs.choose
      let β := hs.choose_spec.choose
      have hrest := hs.choose_spec.choose_spec.2.2
      exact ⟨⟨(st.1.1 + Polynomial.C (PowerSeries.X ^ (m + 1) : R) * liftPoly α,
        st.1.2 + Polynomial.C (PowerSeries.X ^ (m + 1) : R) * liftPoly β), hrest⟩,
        ⟨α, rfl⟩, ⟨β, rfl⟩⟩
  let seq : ∀ m : ℕ, State m := Nat.rec
    ⟨(gInit, hInit), hgIm, hhIm, hgId, hhId, hgIc, hhIc, hIvan⟩
    fun m st => (nextSt m st).1
  have hstab1 : ∀ m i j, j ≤ m →
      PowerSeries.coeff j ((seq (m + 1)).1.1.coeff i) =
        PowerSeries.coeff j ((seq m).1.1.coeff i) := fun m i j hj => by
    obtain ⟨α, hα⟩ := (nextSt m (seq m)).2.1
    change PowerSeries.coeff j (((nextSt m (seq m)).1).1.1.coeff i) = _
    rw [hα, Polynomial.coeff_add, Polynomial.coeff_C_mul, map_add,
      PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero]
  have hstab2 : ∀ m i j, j ≤ m →
      PowerSeries.coeff j ((seq (m + 1)).1.2.coeff i) =
        PowerSeries.coeff j ((seq m).1.2.coeff i) := fun m i j hj => by
    obtain ⟨β, hβ⟩ := (nextSt m (seq m)).2.2
    change PowerSeries.coeff j (((nextSt m (seq m)).1).1.2.coeff i) = _
    rw [hβ, Polynomial.coeff_add, Polynomial.coeff_C_mul, map_add,
      PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero]
  have hstab1_le : ∀ i j m, j ≤ m →
      PowerSeries.coeff j ((seq m).1.1.coeff i) =
        PowerSeries.coeff j ((seq j).1.1.coeff i) := fun i j m hjm => by
    induction m, hjm using Nat.le_induction with
    | base => rfl
    | succ m hjm ih => rw [hstab1 m i j hjm, ih]
  have hstab2_le : ∀ i j m, j ≤ m →
      PowerSeries.coeff j ((seq m).1.2.coeff i) =
        PowerSeries.coeff j ((seq j).1.2.coeff i) := fun i j m hjm => by
    induction m, hjm using Nat.le_induction with
    | base => rfl
    | succ m hjm ih => rw [hstab2 m i j hjm, ih]
  let G : R[X] := ∑ i ∈ Finset.range (r + 1),
    Polynomial.monomial i (PowerSeries.mk fun j => PowerSeries.coeff j ((seq j).1.1.coeff i))
  let H : R[X] := ∑ i ∈ Finset.range (s + 1),
    Polynomial.monomial i (PowerSeries.mk fun j => PowerSeries.coeff j ((seq j).1.2.coeff i))
  have hG_coeff : ∀ i j, PowerSeries.coeff j (G.coeff i) =
      PowerSeries.coeff j ((seq j).1.1.coeff i) := fun i j => by
    simp only [G, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hi
    · exact PowerSeries.coeff_mk j _
    · have hlt : (seq j).1.1.natDegree < i := by rw [(seq j).2.2.2.1]; omega
      rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero]
  have hH_coeff : ∀ i j, PowerSeries.coeff j (H.coeff i) =
      PowerSeries.coeff j ((seq j).1.2.coeff i) := fun i j => by
    simp only [H, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hi
    · exact PowerSeries.coeff_mk j _
    · have hlt : (seq j).1.2.natDegree < i := by rw [(seq j).2.2.2.2.1]; omega
      rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero]
  have hGr : G.coeff r = 1 := PowerSeries.ext fun j => by
    let Pj : R[X] := (seq j).1.1
    have hd : Pj.natDegree = r := (seq j).2.2.2.1
    have hm : Pj.Monic := (seq j).2.1
    have hlc : Pj.coeff r = 1 := by rw [← hd]; exact hm.leadingCoeff
    rw [hG_coeff, hlc]
  have hG_hi : ∀ i > r, G.coeff i = 0 := fun i hi => PowerSeries.ext fun j => by
    have hlt : (seq j).1.1.natDegree < i := by rw [(seq j).2.2.2.1]; exact hi
    rw [hG_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  have hGm : G.Monic := by
    have hd : G.natDegree = r :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hG_hi) (by rw [hGr]; exact one_ne_zero)
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, hGr]
  have hHs : H.coeff s = 1 := PowerSeries.ext fun j => by
    let Qj : R[X] := (seq j).1.2
    have hd : Qj.natDegree = s := (seq j).2.2.2.2.1
    have hm : Qj.Monic := (seq j).2.2.1
    have hlc : Qj.coeff s = 1 := by rw [← hd]; exact hm.leadingCoeff
    rw [hH_coeff, hlc]
  have hH_hi : ∀ i > s, H.coeff i = 0 := fun i hi => PowerSeries.ext fun j => by
    have hlt : (seq j).1.2.natDegree < i := by rw [(seq j).2.2.2.2.1]; exact hi
    rw [hH_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  have hHm : H.Monic := by
    have hd : H.natDegree = s :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hH_hi) (by rw [hHs]; exact one_ne_zero)
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, hHs]
  have hGcc : G.map cc = g₀ := Polynomial.ext fun i => by
    rw [Polynomial.coeff_map, ← PowerSeries.coeff_zero_eq_constantCoeff, hG_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff, ← Polynomial.coeff_map, (seq 0).2.2.2.2.2.1]
  have hHcc : H.map cc = h₀ := Polynomial.ext fun i => by
    rw [Polynomial.coeff_map, ← PowerSeries.coeff_zero_eq_constantCoeff, hH_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff, ← Polynomial.coeff_map, (seq 0).2.2.2.2.2.2.1]
  have hPGH : P = G * H := Polynomial.ext fun i => PowerSeries.ext fun m => by
    have hmul_eq : PowerSeries.coeff m ((G * H).coeff i) =
        PowerSeries.coeff m (((seq m).1.1 * (seq m).1.2).coeff i) := by
      simp only [Polynomial.coeff_mul, map_sum]
      refine Finset.sum_congr rfl fun pq _ => ?_
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun uv huv => ?_
      have huv_eq : uv.1 + uv.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      have hu : uv.1 ≤ m := by omega
      have hv : uv.2 ≤ m := by omega
      rw [hG_coeff, hH_coeff, hstab1_le pq.1 uv.1 m hu, hstab2_le pq.2 uv.2 m hv]
    rw [hmul_eq]
    have h0 := (seq m).2.2.2.2.2.2.2 i m (Nat.lt_succ_self m)
    rw [Polynomial.coeff_sub, map_sub] at h0
    exact sub_eq_zero.mp h0
  exact ⟨G, H, hGm, hHm, hGcc, hHcc, hPGH⟩

private lemma ps_X_ne_and_not_unit {k E : Type*} [Field k] [Field E]
    [Algebra (PowerSeries k) E] [Algebra (LaurentSeries k) E]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) E] :
    algebraMap (PowerSeries k) (integralClosure (PowerSeries k) E) PowerSeries.X ≠ 0 ∧
      ¬ IsUnit (algebraMap (PowerSeries k) (integralClosure (PowerSeries k) E) PowerSeries.X) := by
  let R := PowerSeries k
  let K := LaurentSeries k
  let O := integralClosure R E
  have hinjRK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hXK0 : algebraMap R K PowerSeries.X ≠ 0 :=
    fun h => PowerSeries.X_ne_zero (hinjRK (h.trans (map_zero _).symm))
  refine ⟨fun h0 => ?_, fun ⟨u, hu⟩ => ?_⟩
  · have hinj : Function.Injective (algebraMap R E) := by
      rw [IsScalarTower.algebraMap_eq R K E]
      exact (algebraMap K E).injective.comp hinjRK
    exact PowerSeries.X_ne_zero (hinj ((congrArg Subtype.val h0).trans (map_zero _).symm))
  · have hXinv : IsIntegral R ((algebraMap R K PowerSeries.X)⁻¹) := by
      have heq : algebraMap K E (algebraMap R K PowerSeries.X)⁻¹ = (((u⁻¹ : Oˣ) : O) : E) := by
        apply mul_left_cancel₀ (a := algebraMap K E (algebraMap R K PowerSeries.X))
        · exact fun h => hXK0 ((algebraMap K E).injective (h.trans (map_zero _).symm))
        · rw [← map_mul, mul_inv_cancel₀ hXK0, map_one, ← IsScalarTower.algebraMap_apply R K E]
          have hmul : algebraMap R O PowerSeries.X * ((u⁻¹ : Oˣ) : O) = 1 := by
            rw [← hu]; exact Units.mul_inv u
          exact (congrArg Subtype.val hmul).symm
      exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K E)
        (algebraMap K E).injective).mp (heq ▸ ((u⁻¹ : Oˣ) : O).2)
    obtain ⟨r₀, hr₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp hXinv
    have h1 : PowerSeries.X * r₀ = 1 :=
      hinjRK (by rw [map_mul, hr₀, mul_inv_cancel₀ hXK0, map_one])
    have := congrArg (PowerSeries.constantCoeff : R →+* k) h1
    simp at this

private lemma intClosure_max_comap_ps {k E : Type*} [Field k] [Field E]
    [Algebra (PowerSeries k) E] [Algebra (LaurentSeries k) E]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) E]
    [FiniteDimensional (LaurentSeries k) E]
    {m : Ideal (integralClosure (PowerSeries k) E)} (hm : m.IsMaximal) (r : PowerSeries k) :
    algebraMap (PowerSeries k) (integralClosure (PowerSeries k) E) r ∈ m ↔
      (PowerSeries.constantCoeff : PowerSeries k →+* k) r = 0 := by
  let R := PowerSeries k
  let K := LaurentSeries k
  let O := integralClosure R E
  obtain ⟨hX_ne, hX_nu⟩ := ps_X_ne_and_not_unit (k := k) (E := E)
  have hprime : (Ideal.comap (algebraMap R O) m).IsPrime := hm.isPrime.comap _
  have hm_ne : m ≠ ⊥ := fun hm0 => by
    have hm' : (⊥ : Ideal O).IsMaximal := hm0 ▸ hm
    have hqf : IsField (O ⧸ (⊥ : Ideal O)) :=
      (Ideal.Quotient.maximal_ideal_iff_isField_quotient ⊥).mp hm'
    have hf : IsField O := (RingEquiv.quotientBot O).symm.toMulEquiv.isField hqf
    obtain ⟨y, hy⟩ := hf.mul_inv_cancel hX_ne
    exact hX_nu (IsUnit.of_mul_eq_one y hy)
  have hne_bot : Ideal.comap (algebraMap R O) m ≠ ⊥ := fun hbot => by
    obtain ⟨x, hx, hne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm_ne
    let p := minpoly R (x : E)
    have hmin := minpoly.aeval R (x : E)
    have hm_mon : p.Monic := minpoly.monic x.2
    have hxK : IsIntegral K (x : E) := Algebra.IsIntegral.isIntegral (x : E)
    have hirr : Irreducible (p.map (algebraMap R K)) := by
      rw [← minpoly.isIntegrallyClosed_eq_field_fractions' K x.2]
      exact minpoly.irreducible hxK
    have hc0 : p.coeff 0 ≠ 0 := fun hc0 => by
      have hdvd : Polynomial.X ∣ p.map (algebraMap R K) :=
        Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_map, hc0, map_zero])
      obtain ⟨Q, hQ⟩ := hdvd
      rcases hirr.isUnit_or_isUnit hQ with hu | hu
      · exact Polynomial.not_isUnit_X hu
      · have hQd : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hdeg : (p.map (algebraMap R K)).natDegree = 1 := by
          rw [hQ, Polynomial.natDegree_mul Polynomial.X_ne_zero hu.ne_zero,
            Polynomial.natDegree_X, hQd]
        have hmon : (p.map (algebraMap R K)).Monic := hm_mon.map (algebraMap R K)
        have h0' : p.map (algebraMap R K) = Polynomial.X := by
          ext i
          rcases i with _ | _ | i
          · rw [Polynomial.coeff_map, hc0, map_zero, Polynomial.coeff_X_zero]
          · have h1 : (p.map (algebraMap R K)).coeff 1 = 1 := by
              rw [← hdeg]; exact hmon.leadingCoeff
            rw [h1, Polynomial.coeff_X_one]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
              Polynomial.coeff_X_of_ne_one (by omega)]
        have hx0 : (x : E) = 0 := by
          have := minpoly.aeval K (x : E)
          rw [minpoly.isIntegrallyClosed_eq_field_fractions' K x.2, h0', Polynomial.aeval_X] at this
          exact this
        exact hne0 (Subtype.ext hx0)
    have hc0_mem : algebraMap R O (p.coeff 0) ∈ m := by
      have haev : Polynomial.eval₂ (algebraMap R O) x p = 0 := Subtype.ext (by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at hmin
        rw [Polynomial.eval₂_eq_sum_range, AddSubmonoidClass.coe_finsetSum]
        exact (Finset.sum_congr rfl fun _ _ => rfl).trans hmin)
      rw [Polynomial.eval₂_eq_sum_range] at haev
      rcases eq_or_ne p.natDegree 0 with hd0 | hd0
      · have hp1 : p.coeff 0 = 1 := by
          have : p.leadingCoeff = 1 := hm_mon
          rwa [Polynomial.leadingCoeff, hd0] at this
        rw [hd0, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, hp1, map_one] at haev
        exact (one_ne_zero haev).elim
      · rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm] at haev
        have hsp : ∑ i ∈ Finset.range p.natDegree, algebraMap R O (p.coeff (i + 1)) * x ^ (i + 1) =
            x * ∑ i ∈ Finset.range p.natDegree, algebraMap R O (p.coeff (i + 1)) * x ^ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_succ']; ring
        rw [hsp] at haev
        rw [eq_neg_of_add_eq_zero_left haev]
        exact m.neg_mem (m.mul_mem_right _ hx)
    have hmem0 : p.coeff 0 ∈ (⊥ : Ideal R) := hbot ▸ hc0_mem
    exact hc0 (Ideal.mem_bot.mp hmem0)
  have hmaxR : Ideal.comap (algebraMap R O) m = IsLocalRing.maximalIdeal R :=
    (Ring.DimensionLEOne.maximalOfPrime hne_bot hprime).eq_of_le
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top (IsLocalRing.le_maximalIdeal hprime.ne_top)
  change r ∈ Ideal.comap (algebraMap R O) m ↔ r ∈ RingHom.ker PowerSeries.constantCoeff
  rw [hmaxR, PowerSeries.ker_coeff_eq_max_ideal]

private lemma monic_split_roots_zero_one {k : Type*} [Field k] {Q : k[X]}
    (hQm : Q.Monic) (h0 : Q.eval 0 = 0) (h1 : Q.eval 1 = 0) :
    ∃ g₀ h₀ : k[X], g₀.Monic ∧ h₀.Monic ∧ 0 < g₀.natDegree ∧ 0 < h₀.natDegree ∧
      IsCoprime g₀ h₀ ∧ Q = g₀ * h₀ := by
  have hr_pos : 0 < Q.rootMultiplicity 0 := (Polynomial.rootMultiplicity_pos hQm.ne_zero).mpr h0
  have hdv : (Polynomial.X - Polynomial.C (0 : k)) ^ Q.rootMultiplicity 0 ∣ Q :=
    Polynomial.pow_rootMultiplicity_dvd Q 0
  have hndv : ¬ ((Polynomial.X - Polynomial.C (0 : k)) ^ (Q.rootMultiplicity 0 + 1) ∣ Q) :=
    Polynomial.pow_rootMultiplicity_not_dvd hQm.ne_zero 0
  rw [map_zero, sub_zero] at hdv hndv
  generalize Q.rootMultiplicity 0 = r at hr_pos hdv hndv
  obtain ⟨h₀, hh₀⟩ := hdv
  have hgm : (Polynomial.X ^ r : k[X]).Monic := Polynomial.monic_X_pow r
  have hhm : h₀.Monic := Polynomial.Monic.of_mul_monic_left hgm (hh₀ ▸ hQm)
  have hh0_ne : h₀.eval 0 ≠ 0 := fun he0 => hndv (by
    obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.mpr he0
    rw [map_zero, sub_zero] at hu
    exact ⟨u, by rw [hh₀, hu, pow_succ, mul_assoc]⟩)
  have hcop : IsCoprime (Polynomial.X ^ r : k[X]) h₀ :=
    ((Polynomial.irreducible_X.coprime_iff_not_dvd).mpr
      fun hd => hh0_ne
        (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hd Polynomial.eval_X)).pow_left
  have hh1 : h₀.eval 1 = 0 := by
    rw [hh₀, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul] at h1
    exact h1
  refine ⟨Polynomial.X ^ r, h₀, hgm, hhm, ?_,
    Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_root hhm.ne_zero hh1),
    hcop, hh₀⟩
  rwa [Polynomial.natDegree_X_pow]

private lemma intClosure_unique_maximal {k E : Type*} [Field k] [Field E]
    [Algebra (PowerSeries k) E] [Algebra (LaurentSeries k) E]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) E]
    [FiniteDimensional (LaurentSeries k) E] [Algebra.IsSeparable (LaurentSeries k) E]
    (m₁ m₂ : Ideal (integralClosure (PowerSeries k) E))
    (hm₁ : m₁.IsMaximal) (hm₂ : m₂.IsMaximal) : m₁ = m₂ := by
  let R := PowerSeries k
  let K := LaurentSeries k
  let O := integralClosure R E
  let cc : R →+* k := PowerSeries.constantCoeff
  by_contra hne
  have hsup : m₁ ⊔ m₂ = ⊤ := by
    by_contra hnt
    have heq1 : m₁ = m₁ ⊔ m₂ := hm₁.eq_of_le hnt le_sup_left
    have hle : m₂ ≤ m₁ := le_sup_right.trans heq1.symm.le
    exact hne (hm₂.eq_of_le hm₁.ne_top hle).symm
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top : (1 : O) ∈ _)
  have ha1 : a - 1 ∈ m₂ := by
    have : a - 1 = -b := by linear_combination hab
    rw [this]; exact m₂.neg_mem hb
  have hker : ∀ (m : Ideal O), m.IsMaximal → ∀ r : R,
      algebraMap R O r ∈ m ↔ cc r = 0 := fun _ hm r => intClosure_max_comap_ps hm r
  let P : R[X] := minpoly R (a : E)
  have hPm : P.Monic := minpoly.monic a.2
  have haK : IsIntegral K (a : E) := Algebra.IsIntegral.isIntegral (a : E)
  have hPirr : Irreducible (P.map (algebraMap R K)) := by
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' K a.2]
    exact minpoly.irreducible haK
  have hPa : Polynomial.eval₂ (algebraMap R O) a P = 0 := Subtype.ext (by
    have h0 := minpoly.aeval R (a : E)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at h0
    rw [Polynomial.eval₂_eq_sum_range, AddSubmonoidClass.coe_finsetSum]
    exact (Finset.sum_congr rfl fun _ _ => rfl).trans h0)
  have heval_mod : ∀ (m : Ideal O), m.IsMaximal → ∀ (c : k),
      a - algebraMap R O (PowerSeries.C c) ∈ m → (P.map cc).eval c = 0 := by
    intro m hm c hac
    let qm := Ideal.Quotient.mk m
    have hqa : qm a = qm (algebraMap R O (PowerSeries.C c)) :=
      Ideal.Quotient.eq.mpr (by simpa using hac)
    have h0 : qm (Polynomial.eval₂ (algebraMap R O) a P) = 0 := by rw [hPa, map_zero]
    rw [Polynomial.hom_eval₂, hqa] at h0
    have hcomp : qm.comp (algebraMap R O) =
        ((qm.comp (algebraMap R O)).comp PowerSeries.C).comp cc := by
      ext r
      change qm (algebraMap R O r) = qm (algebraMap R O (PowerSeries.C (cc r)))
      refine (Submodule.Quotient.eq m).mpr ?_
      rw [← map_sub, hker m hm, map_sub, PowerSeries.constantCoeff_C, sub_self]
    have hrc : Polynomial.eval₂ (qm.comp (algebraMap R O))
          (qm (algebraMap R O (PowerSeries.C c))) P =
        qm (algebraMap R O (PowerSeries.C ((P.map cc).eval c))) := by
      rw [hcomp, ← Polynomial.eval₂_map]
      exact (Polynomial.hom_eval₂ (P.map cc) (RingHom.id k)
        ((qm.comp (algebraMap R O)).comp PowerSeries.C) c).symm
    rw [hrc] at h0
    have hmem : algebraMap R O (PowerSeries.C ((P.map cc).eval c)) ∈ m :=
      Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hcc0 := (hker m hm _).mp hmem
    rwa [PowerSeries.constantCoeff_C] at hcc0
  set Pbar : k[X] := P.map cc
  have hPbm : Pbar.Monic := hPm.map cc
  have hPb0 : Pbar.eval 0 = 0 := heval_mod m₁ hm₁ 0 (by simpa using ha)
  have hPb1 : Pbar.eval 1 = 0 := heval_mod m₂ hm₂ 1 (by simpa using ha1)
  obtain ⟨g₀, h₀, hgm, hhm, hr_pos, hs_pos, hcop, hh₀⟩ :=
    monic_split_roots_zero_one hPbm hPb0 hPb1
  obtain ⟨G, H, hGm, hHm, hGc, hHc, hPGH⟩ := monic_coprime_lift_ps hPm hgm hhm hcop hh₀
  have hGd : G.natDegree = g₀.natDegree := by rw [← hGm.natDegree_map cc, hGc]
  have hHd : H.natDegree = h₀.natDegree := by rw [← hHm.natDegree_map cc, hHc]
  have hmap : P.map (algebraMap R K) = G.map (algebraMap R K) * H.map (algebraMap R K) := by
    rw [hPGH, Polynomial.map_mul]
  rcases hPirr.isUnit_or_isUnit hmap with hu | hu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hGm.natDegree_map, hGd] at this; omega
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hHm.natDegree_map, hHd] at this; omega

private lemma intClosure_isDVR {k E : Type*} [Field k] [Field E]
    [Algebra (PowerSeries k) E] [Algebra (LaurentSeries k) E]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) E]
    [FiniteDimensional (LaurentSeries k) E] [Algebra.IsSeparable (LaurentSeries k) E] :
    IsDiscreteValuationRing (integralClosure (PowerSeries k) E) ∧
      Module.Finite (PowerSeries k) (integralClosure (PowerSeries k) E) ∧
      HenselianLocalRing (integralClosure (PowerSeries k) E) := by
  let R := PowerSeries k
  let K := LaurentSeries k
  let O := integralClosure R E
  have hfin : Module.Finite R O := IsIntegralClosure.finite R K E O
  have _ : IsDedekindDomain O := integralClosure.isDedekindDomain R K E
  have hX_not_unit : ¬ IsUnit (algebraMap R O PowerSeries.X) := by
    rintro ⟨u, hu⟩
    have hinjRK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
    have hXK0 : algebraMap R K PowerSeries.X ≠ 0 :=
      fun h => PowerSeries.X_ne_zero (hinjRK (h.trans (map_zero _).symm))
    have hXinv : IsIntegral R ((algebraMap R K PowerSeries.X)⁻¹) := by
      have heq : algebraMap K E (algebraMap R K PowerSeries.X)⁻¹ = (((u⁻¹ : Oˣ) : O) : E) := by
        apply mul_left_cancel₀ (a := algebraMap K E (algebraMap R K PowerSeries.X))
        · exact fun h => hXK0 ((algebraMap K E).injective (h.trans (map_zero _).symm))
        · rw [← map_mul, mul_inv_cancel₀ hXK0, map_one, ← IsScalarTower.algebraMap_apply R K E]
          have hmul : algebraMap R O PowerSeries.X * ((u⁻¹ : Oˣ) : O) = 1 := by
            rw [← hu]; exact Units.mul_inv u
          exact (congrArg Subtype.val hmul).symm
      exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K E)
        (algebraMap K E).injective).mp (heq ▸ ((u⁻¹ : Oˣ) : O).2)
    obtain ⟨r₀, hr₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp hXinv
    have h1 : PowerSeries.X * r₀ = 1 :=
      hinjRK (by rw [map_mul, hr₀, mul_inv_cancel₀ hXK0, map_one])
    have := congrArg (PowerSeries.constantCoeff : R →+* k) h1
    simp at this
  have hX_ne : algebraMap R O PowerSeries.X ≠ 0 := by
    intro h0
    have hinj : Function.Injective (algebraMap R E) := by
      rw [IsScalarTower.algebraMap_eq R K E]
      exact (algebraMap K E).injective.comp (IsFractionRing.injective R K)
    exact PowerSeries.X_ne_zero (hinj ((congrArg Subtype.val h0).trans (map_zero _).symm))
  obtain ⟨m₀, hm₀, hXm₀⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap R O PowerSeries.X})
    (Ideal.span_singleton_ne_top hX_not_unit)
  have huniq_max : ∀ m : Ideal O, m.IsMaximal → m = m₀ :=
    fun m hm => intClosure_unique_maximal m m₀ hm hm₀
  have hfin_max : {m : Ideal O | m.IsMaximal}.Finite :=
    (Set.finite_singleton m₀).subset fun m hm => huniq_max m hm
  have _ : IsPrincipalIdealRing O := IsPrincipalIdealRing.of_finite_maximals hfin_max
  have hm₀_ne : m₀ ≠ ⊥ := fun hb => by
    have hm : algebraMap R O PowerSeries.X ∈ (⊥ : Ideal O) :=
      hb ▸ hXm₀ (Ideal.subset_span (Set.mem_singleton _))
    exact hX_ne (Ideal.mem_bot.mp hm)
  have hdvr : IsDiscreteValuationRing O :=
    (IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime O).mpr
      ⟨inferInstance, m₀, ⟨hm₀_ne, hm₀.isPrime⟩, fun P ⟨hP0, hPp⟩ =>
        huniq_max P (Ring.DimensionLEOne.maximalOfPrime hP0 hPp)⟩
  have _ : IsDiscreteValuationRing O := hdvr
  have hm₀_eq : IsLocalRing.maximalIdeal O = m₀ :=
    huniq_max _ (IsLocalRing.maximalIdeal.isMaximal O)
  have hX_mem : algebraMap R O PowerSeries.X ∈ IsLocalRing.maximalIdeal O :=
    hm₀_eq ▸ hXm₀ (Ideal.subset_span (Set.mem_singleton _))
  have _ : Module.IsTorsionFree R O := Module.IsTorsionFree.of_smul_eq_zero fun r x hrx => by
    rw [Algebra.smul_def] at hrx
    rcases mul_eq_zero.mp hrx with hr0 | hx0
    · left
      have hinj : Function.Injective (algebraMap R E) := by
        rw [IsScalarTower.algebraMap_eq R K E]
        exact (algebraMap K E).injective.comp (IsFractionRing.injective R K)
      exact hinj ((congrArg Subtype.val hr0).trans (map_zero _).symm)
    · exact Or.inr hx0
  have _ : Module.Free R O := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis R O
  let _ : Fintype (Module.Free.ChooseBasisIndex R O) := Module.Free.ChooseBasisIndex.fintype R O
  let IX : Ideal R := Ideal.span {PowerSeries.X}
  let JO : Ideal O := Ideal.map (algebraMap R O) IX
  have hJO_eq : JO = Ideal.span {algebraMap R O PowerSeries.X} := by
    simp [JO, IX, Ideal.map_span]
  have hJO_pow : ∀ t : ℕ, ∀ x : O,
      x ∈ JO ^ t ↔ ∀ i, b.repr x i ∈ IX ^ t := fun t x => by
    have hIXp : IX ^ t = Ideal.span {PowerSeries.X ^ t} := Ideal.span_singleton_pow _ t
    have hJOp : JO ^ t = Ideal.span {(algebraMap R O PowerSeries.X) ^ t} := by
      rw [hJO_eq, Ideal.span_singleton_pow]
    rw [hIXp, hJOp, Ideal.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩ i
      rw [Ideal.mem_span_singleton, ← map_pow, ← Algebra.smul_def, map_smul,
        Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _
    · intro hall
      have hall' : ∀ i, ∃ c : R, b.repr x i = PowerSeries.X ^ t * c := fun i =>
        Ideal.mem_span_singleton.mp (hall i)
      choose c hc using hall'
      refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm c), ?_⟩
      apply b.repr.injective; refine Finsupp.ext fun i => ?_
      rw [← map_pow, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
        LinearEquiv.apply_symm_apply, show (Finsupp.equivFunOnFinite.symm c) i = c i from rfl,
        hc i]
  have hX_adic : IsAdicComplete IX R := inferInstance
  have hJO_pre : IsPrecomplete JO O := ⟨fun f hf => by
    have hfi : ∀ i, ∀ {m n}, m ≤ n → b.repr (f m) i - b.repr (f n) i ∈ IX ^ m :=
      fun i {m n} hmn => by
        have hsub : f m - f n ∈ JO ^ m := by
          simpa [SModEq.sub_mem, smul_eq_mul] using hf hmn
        rw [← Finsupp.sub_apply, ← map_sub]
        exact (hJO_pow m (f m - f n)).mp hsub i
    have hex : ∀ i, ∃ L : R, ∀ m, b.repr (f m) i - L ∈ IX ^ m := fun i => by
      obtain ⟨L, hL⟩ := hX_adic.toIsPrecomplete.prec (f := fun m => b.repr (f m) i) fun hmn => by
        simpa [SModEq.sub_mem, smul_eq_mul] using hfi i hmn
      exact ⟨L, fun m => by simpa [SModEq.sub_mem, smul_eq_mul] using hL m⟩
    choose L hL using hex
    refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm L), fun m => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hJO_pow]
    intro i
    rw [map_sub, Finsupp.sub_apply, LinearEquiv.apply_symm_apply]
    exact hL i m⟩
  have hJO_haus : IsHausdorff JO O := ⟨fun x hx => by
    apply b.repr.injective; refine Finsupp.ext fun i => ?_
    rw [map_zero, Finsupp.zero_apply]
    refine hX_adic.toIsHausdorff.haus (b.repr x i) fun m => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have hm : x ∈ JO ^ m := by simpa [SModEq.zero, smul_eq_mul] using hx m
    exact (hJO_pow m x).mp hm i⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hm_span : IsLocalRing.maximalIdeal O = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  obtain ⟨e, u, hXu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hX_ne hϖ
  have he_pos : 0 < e := by
    rcases eq_or_ne e 0 with rfl | he0
    · rw [pow_zero, mul_one] at hXu; exact (hX_not_unit (hXu ▸ u.isUnit)).elim
    · exact Nat.pos_of_ne_zero he0
  have hJO_me : JO = IsLocalRing.maximalIdeal O ^ e := by
    rw [hJO_eq, hm_span, Ideal.span_singleton_pow, hXu]
    exact Ideal.span_singleton_eq_span_singleton.mpr
      ⟨u⁻¹, by rw [mul_right_comm, Units.mul_inv, one_mul]⟩
  have hm_adic : IsAdicComplete (IsLocalRing.maximalIdeal O) O :=
    { haus' := fun x hx => hJO_haus.haus x fun m => by
        rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, hJO_me, ← pow_mul]
        simpa [SModEq.zero, smul_eq_mul] using hx (e * m)
      prec' := fun f hf => by
        obtain ⟨L, hL⟩ := hJO_pre.prec (f := fun m => f (e * m)) fun {m n} hmn => by
          rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hJO_me, ← pow_mul]
          simpa [SModEq.sub_mem, smul_eq_mul] using hf (Nat.mul_le_mul_left e hmn)
        refine ⟨L, fun m => ?_⟩
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
        have hle : m ≤ e * m := Nat.le_mul_of_pos_left m he_pos
        have h1 : f m - f (e * m) ∈ IsLocalRing.maximalIdeal O ^ m := by
          simpa [SModEq.sub_mem, smul_eq_mul] using hf hle
        have h2 : f (e * m) - L ∈ IsLocalRing.maximalIdeal O ^ (e * m) := by
          have := hL m
          rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hJO_me, ← pow_mul] at this
        have h2' : f (e * m) - L ∈ IsLocalRing.maximalIdeal O ^ m :=
          Ideal.pow_le_pow_right hle h2
        simpa using Ideal.add_mem _ h1 h2' }
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal O) O := hm_adic
  have hhens : HenselianLocalRing O :=
    { is_henselian := fun f hf a₀ h1 h2 =>
        (IsAdicComplete.henselianRing O (IsLocalRing.maximalIdeal O)).is_henselian
          f hf a₀ h1 (h2.map _) }
  exact ⟨hdvr, hfin, hhens⟩

private lemma ps_res_equiv (k : Type*) [Field k] :
    Nonempty (IsLocalRing.ResidueField (PowerSeries k) ≃ₐ[k] k) := by
  let R := PowerSeries k
  let mR := IsLocalRing.maximalIdeal R
  let cc : R →ₐ[k] k :=
    { PowerSeries.constantCoeff with commutes' := fun a => PowerSeries.constantCoeff_C a }
  have hker : RingHom.ker cc.toRingHom = mR := PowerSeries.ker_coeff_eq_max_ideal
  have hsurj : Function.Surjective cc := fun a => ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩
  let φ : IsLocalRing.ResidueField R →ₐ[k] k :=
    Ideal.Quotient.liftₐ mR cc (fun r hr => RingHom.mem_ker.mp (hker.symm ▸ hr))
  refine ⟨AlgEquiv.ofBijective φ ⟨fun x y hxy => ?_, fun a =>
    ⟨Ideal.Quotient.mk mR (PowerSeries.C a), PowerSeries.constantCoeff_C a⟩⟩⟩
  obtain ⟨rx, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨ry, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h0 : rx - ry ∈ RingHom.ker cc.toRingHom := by
    change cc (rx - ry) = 0; rw [map_sub, sub_eq_zero]; exact hxy
  exact (Submodule.Quotient.eq mR).mpr (hker ▸ h0)

private lemma dvr_quot_pow_finrank {k O : Type*} [Field k] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra k O]
    {ϖ₀ : O} (hϖ₀ : Irreducible ϖ₀)
    (hfd_k : FiniteDimensional k (IsLocalRing.ResidueField O)) (t : ℕ) :
    FiniteDimensional k (O ⧸ IsLocalRing.maximalIdeal O ^ t) ∧
      Module.finrank k (O ⧸ IsLocalRing.maximalIdeal O ^ t) =
        t * Module.finrank k (IsLocalRing.ResidueField O) := by
  let mO := IsLocalRing.maximalIdeal O
  have hmO_span : mO = Ideal.span {ϖ₀} := hϖ₀.maximalIdeal_eq
  induction t with
  | zero =>
    have htop : mO ^ 0 = ⊤ := by rw [pow_zero, Ideal.one_eq_top]
    have hss : Subsingleton (O ⧸ mO ^ 0) := ⟨fun a b => by
      obtain ⟨ra, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨rb, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact (Submodule.Quotient.eq _).mpr (htop.symm ▸ Submodule.mem_top)⟩
    have hfd0 : FiniteDimensional k (O ⧸ mO ^ 0) :=
      ⟨⟨{0}, eq_top_iff.mpr fun x _ => by rw [hss.elim x 0]; exact Submodule.zero_mem _⟩⟩
    exact ⟨hfd0, by rw [zero_mul]; exact Module.finrank_zero_of_subsingleton⟩
  | succ t ih =>
    obtain ⟨hfdt, hdimt⟩ := ih
    let proj : (O ⧸ mO ^ (t + 1)) →ₗ[k] (O ⧸ mO ^ t) :=
      { toFun := Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ t))
        map_add' := map_add _
        map_smul' := fun _ z => by obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective z; rfl }
    have hproj_surj : Function.Surjective proj := fun z => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨Ideal.Quotient.mk _ x, rfl⟩
    let injRaw : O →ₗ[k] (O ⧸ mO ^ (t + 1)) :=
      { toFun := fun x => Ideal.Quotient.mk (mO ^ (t + 1)) (ϖ₀ ^ t * x)
        map_add' := fun x y => by rw [mul_add, map_add]
        map_smul' := fun a x => by
          change Ideal.Quotient.mk _ (ϖ₀ ^ t * (a • x)) = a • Ideal.Quotient.mk _ (ϖ₀ ^ t * x)
          rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def]; rfl }
    let inj : (O ⧸ mO) →ₗ[k] (O ⧸ mO ^ (t + 1)) :=
      (mO.restrictScalars k).liftQ injRaw fun x hx => by
        have hx' : x ∈ mO := hx
        rw [hmO_span, Ideal.mem_span_singleton] at hx'
        obtain ⟨c, rfl⟩ := hx'
        change Ideal.Quotient.mk (mO ^ (t + 1)) (ϖ₀ ^ t * (ϖ₀ * c)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, hmO_span, Ideal.span_singleton_pow]
        exact Ideal.mem_span_singleton.mpr ⟨c, by rw [pow_succ]; ring⟩
    have hinj : Function.Injective inj := fun a b hab => by
      obtain ⟨ra, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨rb, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hm : ϖ₀ ^ t * (ra - rb) ∈ mO ^ (t + 1) := by
        have h0 : inj (Ideal.Quotient.mk mO (ra - rb)) = 0 := by
          change inj (Ideal.Quotient.mk mO ra - Ideal.Quotient.mk mO rb) = 0
          rw [map_sub, sub_eq_zero]; exact hab
        exact Ideal.Quotient.eq_zero_iff_mem.mp h0
      rw [hmO_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
      obtain ⟨c, hc⟩ := hm
      refine (Submodule.Quotient.eq mO).mpr ?_
      rw [hmO_span, Ideal.mem_span_singleton]
      exact ⟨c, mul_left_cancel₀ (pow_ne_zero t hϖ₀.ne_zero)
        (by rw [pow_succ] at hc; linear_combination hc)⟩
    have hexact : LinearMap.range inj = LinearMap.ker proj := by
      ext z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      change (∃ a : O ⧸ mO, inj a = Ideal.Quotient.mk (mO ^ (t + 1)) x) ↔
        Ideal.Quotient.mk (mO ^ t) x = 0
      have hiff_t : Ideal.Quotient.mk (mO ^ t) x = 0 ↔ ∃ c : O, x = ϖ₀ ^ t * c := by
        rw [Ideal.Quotient.eq_zero_iff_mem, hmO_span, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton]; rfl
      rw [hiff_t]
      refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨c, hc⟩ => ⟨Ideal.Quotient.mk mO c, by rw [hc]; rfl⟩⟩
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hm : ϖ₀ ^ t * c - x ∈ mO ^ (t + 1) := (Submodule.Quotient.eq _).mp ha
      rw [hmO_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
      obtain ⟨w, hw⟩ := hm
      exact ⟨c - ϖ₀ * w, by rw [pow_succ] at hw; linear_combination -hw⟩
    have _ : FiniteDimensional k (O ⧸ mO) := hfd_k
    have _ : FiniteDimensional k (LinearMap.range inj) :=
      Module.Finite.of_surjective inj.rangeRestrict inj.surjective_rangeRestrict
    have _ : FiniteDimensional k (LinearMap.ker proj) := hexact ▸ ‹_›
    have hfd_succ : FiniteDimensional k (O ⧸ mO ^ (t + 1)) := by
      obtain ⟨s1, hs1⟩ := Module.Finite.fg_top (R := k) (M := LinearMap.ker proj)
      obtain ⟨s2, hs2⟩ := Module.Finite.fg_top (R := k) (M := O ⧸ mO ^ t)
      classical
      choose liftFn hliftFn using hproj_surj
      let S : Finset (O ⧸ mO ^ (t + 1)) := s1.image Subtype.val ∪ s2.image liftFn
      refine ⟨⟨S, eq_top_iff.mpr fun z _ => ?_⟩⟩
      have hpz : proj z ∈ Submodule.span k (s2 : Set (O ⧸ mO ^ t)) := hs2.symm ▸ trivial
      have hlin : ∃ w ∈ Submodule.span k (S : Set (O ⧸ mO ^ (t + 1))), proj w = proj z :=
        Submodule.span_induction (fun y hy =>
          ⟨liftFn y, Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_union_right _ (Finset.mem_image_of_mem liftFn hy))), hliftFn y⟩)
          ⟨0, Submodule.zero_mem _, map_zero _⟩
          (fun _ _ _ _ ⟨w1, hw1, he1⟩ ⟨w2, hw2, he2⟩ =>
            ⟨w1 + w2, Submodule.add_mem _ hw1 hw2, by rw [map_add, he1, he2]⟩)
          (fun a _ _ ⟨w1, hw1, he1⟩ =>
            ⟨a • w1, Submodule.smul_mem _ a hw1, by rw [map_smul, he1]⟩) hpz
      obtain ⟨w, hw, hwz⟩ := hlin
      have hker_zw : z - w ∈ LinearMap.ker proj := by
        rw [LinearMap.mem_ker, map_sub, hwz, sub_self]
      have hsp1 : (⟨z - w, hker_zw⟩ : LinearMap.ker proj) ∈
          Submodule.span k (s1 : Set (LinearMap.ker proj)) := hs1.symm ▸ trivial
      have hzwS : z - w ∈ Submodule.span k (S : Set (O ⧸ mO ^ (t + 1))) :=
        Submodule.span_induction
          (p := fun (u : LinearMap.ker proj) _ =>
            (u : O ⧸ mO ^ (t + 1)) ∈ Submodule.span k (S : Set (O ⧸ mO ^ (t + 1))))
          (fun u hu => Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_union_left _ (Finset.mem_image_of_mem Subtype.val hu))))
          (Submodule.zero_mem _)
          (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2)
          (fun a _ _ h1 => Submodule.smul_mem _ a h1) hsp1
      simpa using Submodule.add_mem _ hzwS hw
    have _ : FiniteDimensional k (O ⧸ mO ^ (t + 1)) := hfd_succ
    have hrr := LinearMap.finrank_range_add_finrank_ker proj
    rw [LinearMap.range_eq_top.mpr hproj_surj, finrank_top, hdimt, ← hexact,
      LinearMap.finrank_range_of_inj hinj] at hrr
    have hrr' : (t + 1) * Module.finrank k (IsLocalRing.ResidueField O) =
        Module.finrank k (O ⧸ mO ^ (t + 1)) := by
      rw [Nat.succ_mul]; exact hrr
    exact ⟨hfd_succ, hrr'.symm⟩

private lemma intClosure_ram_inertia {k E : Type*} [Field k] [Fintype k] [Field E]
    [Algebra (PowerSeries k) E] [Algebra (LaurentSeries k) E]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) E]
    [FiniteDimensional (LaurentSeries k) E] [Algebra.IsSeparable (LaurentSeries k) E] :
    let R := PowerSeries k
    let O := integralClosure R E
    have _ : IsDiscreteValuationRing O := (intClosure_isDVR (k := k) (E := E)).1
    let κ := IsLocalRing.ResidueField O
    let _ : Algebra k O := ((algebraMap R O).comp PowerSeries.C).toAlgebra
    ∃ (e M : ℕ), 0 < e ∧ 0 < M ∧
      e * M = Module.finrank (LaurentSeries k) E ∧
      FiniteDimensional k κ ∧
      (∀ ϖ : O, Irreducible ϖ →
        ∃ u : Oˣ, algebraMap R O PowerSeries.X = (u : O) * ϖ ^ e) ∧
      Module.finrank k κ = M := by
  intro R O _ κ
  let mO := IsLocalRing.maximalIdeal O
  let K := LaurentSeries k
  let _ : Algebra k O := ((algebraMap R O).comp PowerSeries.C).toAlgebra
  have _ : IsScalarTower k R O := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ⟨_, hfin, _⟩ := intClosure_isDVR (k := k) (E := E)
  have _ : Module.Finite R O := hfin
  have _ : IsDedekindDomain O := integralClosure.isDedekindDomain R K E
  have _ : Module.IsTorsionFree R O := Module.IsTorsionFree.of_smul_eq_zero fun r x hrx => by
    rw [Algebra.smul_def] at hrx
    rcases mul_eq_zero.mp hrx with hr0 | hx0
    · left
      have hinj : Function.Injective (algebraMap R E) := by
        rw [IsScalarTower.algebraMap_eq R K E]
        exact (algebraMap K E).injective.comp (IsFractionRing.injective R K)
      exact hinj ((congrArg Subtype.val hr0).trans (map_zero _).symm)
    · exact Or.inr hx0
  have _ : Module.Free R O := Module.free_of_finite_type_torsion_free'
  let mR := IsLocalRing.maximalIdeal R
  have hmR_eq : mR = Ideal.span {PowerSeries.X} := PowerSeries.maximalIdeal_eq_span_X
  obtain ⟨hX_ne, _⟩ := ps_X_ne_and_not_unit (k := k) (E := E)
  let _ := hmR_eq
  have hrank_eq : Module.finrank R O = Module.finrank K E := by
    have _ : IsLocalization (Algebra.algebraMapSubmonoid O (nonZeroDivisors R)) E :=
      IsIntegralClosure.isLocalization R K E O
    let b := Module.Free.chooseBasis R O
    let _ : Fintype (Module.Free.ChooseBasisIndex R O) :=
      Module.Free.ChooseBasisIndex.fintype R O
    have hli : LinearIndependent K (fun i => (b i : E)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hden : ∀ i, ∃ (a : R) (s : nonZeroDivisors R),
          g i * algebraMap R K s.1 = algebraMap R K a := fun i => by
        obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors R) (g i)
        exact ⟨a, s, hs⟩
      choose a s has using hden
      let S : nonZeroDivisors R := ∏ i, s i
      have hmul : ∀ i, ∃ c : R, g i * algebraMap R K S.1 = algebraMap R K c := fun i => by
        classical
        refine ⟨a i * ∏ j ∈ Finset.univ.erase i, (s j).1, ?_⟩
        have hS : S.1 = (s i).1 * ∏ j ∈ Finset.univ.erase i, (s j).1 := by
          rw [Submonoid.coe_finsetProd]
          rw [← Finset.mul_prod_erase Finset.univ (fun j => (s j).1) (Finset.mem_univ i)]
        rw [hS, map_mul, ← mul_assoc, has i, map_mul]
      choose c hc using hmul
      have hsumO : ∑ i, c i • b i = 0 := Subtype.ext (by
        push_cast
        have h1 : (∑ i, g i • (b i : E)) * algebraMap K E (algebraMap R K S.1) = 0 := by
          rw [hg, zero_mul]
        rw [Finset.sum_mul] at h1
        convert h1 using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, mul_right_comm (algebraMap K E (g i)),
          ← map_mul, hc i, ← IsScalarTower.algebraMap_apply R K E])
      have hc0 : ∀ i, c i = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent c hsumO
      have hSK_ne : algebraMap R K S.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors S.2
      intro i
      exact mul_right_cancel₀ hSK_ne (by rw [hc i, hc0 i, map_zero, zero_mul])
    have hsp : ⊤ ≤ Submodule.span K (Set.range fun i => (b i : E)) := by
      intro z _
      obtain ⟨⟨y, s⟩, hys⟩ :=
        IsLocalization.surj (Algebra.algebraMapSubmonoid O (nonZeroDivisors R)) z
      obtain ⟨r, hr, hrs⟩ := s.2
      have hrK_ne : algebraMap R K r ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr
      have hy_eq : (y : E) = ∑ i, algebraMap R K (b.repr y i) • (b i : E) := by
        have := congrArg (Subtype.val : O → E) (b.sum_repr y).symm
        push_cast at this
        convert this using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply R K E]
      have hz_eq : z = (algebraMap R K r)⁻¹ • (y : E) := by
        apply mul_right_cancel₀ (b := algebraMap K E (algebraMap R K r))
        · exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr hrK_ne
        · rw [Algebra.smul_def, mul_right_comm, ← map_mul, inv_mul_cancel₀ hrK_ne,
            map_one, one_mul, ← IsScalarTower.algebraMap_apply R K E]
          have hse : (s.1 : E) = algebraMap R E r := by
            rw [← hrs]; rfl
          rwa [← hse]
      rw [hz_eq, hy_eq]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    let bK : Module.Basis (Module.Free.ChooseBasisIndex R O) K E :=
      Module.Basis.mk hli hsp
    rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis bK]
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨e, u₀, hXu₀⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hX_ne hϖ₀
  have he_pos : 0 < e := by
    rcases eq_or_ne e 0 with rfl | he0
    · rw [pow_zero, mul_one] at hXu₀
      exact ((ps_X_ne_and_not_unit (k := k) (E := E)).2 (hXu₀ ▸ u₀.isUnit)).elim
    · exact Nat.pos_of_ne_zero he0
  have hmO_span : mO = Ideal.span {ϖ₀} := hϖ₀.maximalIdeal_eq
  have hmap_X : Ideal.span {algebraMap R O PowerSeries.X} = mO ^ e := by
    rw [hmO_span, Ideal.span_singleton_pow, hXu₀]
    exact Ideal.span_singleton_eq_span_singleton.mpr
      ⟨u₀⁻¹, by rw [mul_right_comm, Units.mul_inv, one_mul]⟩
  let bO := Module.Free.chooseBasis R O
  let ιO := Module.Free.ChooseBasisIndex R O
  let _ : Fintype ιO := Module.Free.ChooseBasisIndex.fintype R O
  let toVec : O →ₗ[k] (ιO → k) :=
    { toFun := fun x i => PowerSeries.constantCoeff (bO.repr x i)
      map_add' := fun x y => funext fun i => by
        change PowerSeries.constantCoeff (bO.repr (x + y) i) =
          PowerSeries.constantCoeff (bO.repr x i) + PowerSeries.constantCoeff (bO.repr y i)
        rw [map_add, Finsupp.add_apply, map_add]
      map_smul' := fun a x => funext fun i => by
        change PowerSeries.constantCoeff (bO.repr (algebraMap R O (PowerSeries.C a) * x) i) =
          a * PowerSeries.constantCoeff (bO.repr x i)
        rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
          PowerSeries.constantCoeff_C] }
  have htoVec_surj : Function.Surjective toVec := fun v => by
    refine ⟨bO.repr.symm (Finsupp.equivFunOnFinite.symm fun i => PowerSeries.C (v i)), ?_⟩
    ext i
    change PowerSeries.constantCoeff
      ((bO.repr (bO.repr.symm
        (Finsupp.equivFunOnFinite.symm fun j => PowerSeries.C (v j)))) i) = v i
    rw [LinearEquiv.apply_symm_apply]
    exact PowerSeries.constantCoeff_C (v i)
  have htoVec_ker : ∀ x : O, toVec x = 0 ↔ x ∈ mO ^ e := fun x => by
    rw [← hmap_X, Ideal.mem_span_singleton, funext_iff]
    refine ⟨fun hall => ?_, fun ⟨y, hy⟩ i => ?_⟩
    · have hdvd : ∀ i, PowerSeries.X ∣ bO.repr x i := fun i =>
        PowerSeries.X_dvd_iff.mpr (hall i)
      choose c hc using hdvd
      refine ⟨bO.repr.symm (Finsupp.equivFunOnFinite.symm c),
        bO.repr.injective (Finsupp.ext fun i => ?_)⟩
      rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
        LinearEquiv.apply_symm_apply, show (Finsupp.equivFunOnFinite.symm c) i = c i from rfl,
        hc i]
    · subst hy
      change PowerSeries.constantCoeff (bO.repr (algebraMap R O PowerSeries.X * y) i) = 0
      rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
        PowerSeries.constantCoeff_X, zero_mul]
  let qEquiv : (O ⧸ mO ^ e) ≃ₗ[k] (ιO → k) := LinearEquiv.ofBijective
    (((mO ^ e).restrictScalars k).liftQ toVec fun x hx => (htoVec_ker x).mpr hx)
    ⟨fun x y hxy => by
      obtain ⟨rx, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨ry, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      refine (Submodule.Quotient.eq _).mpr ((htoVec_ker (rx - ry)).mp ?_)
      rw [map_sub, sub_eq_zero]; exact hxy,
     fun v => let ⟨x, hx⟩ := htoVec_surj v; ⟨Submodule.Quotient.mk x, hx⟩⟩
  have _ : FiniteDimensional k (O ⧸ mO ^ e) := Module.Finite.equiv qEquiv.symm
  have hdim_qe : Module.finrank k (O ⧸ mO ^ e) = Module.finrank R O := by
    rw [qEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Module.finrank_eq_card_basis bO]
  have hle_e1 : mO ^ e ≤ mO := (Ideal.pow_le_pow_right he_pos).trans_eq (pow_one mO)
  let fac1 : (O ⧸ mO ^ e) →ₗ[k] κ :=
    { toFun := Ideal.Quotient.factor hle_e1
      map_add' := map_add _
      map_smul' := fun a z => by obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z; rfl }
  have hfac1_surj : Function.Surjective fac1 := fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk (mO ^ e) x, rfl⟩
  have hfd_k : FiniteDimensional k κ := Module.Finite.of_surjective fac1 hfac1_surj
  set M := Module.finrank k κ
  have hM_pos : 0 < M := Module.finrank_pos
  have hfilt := dvr_quot_pow_finrank (k := k) hϖ₀ hfd_k e
  have heM : e * M = Module.finrank K E := by
    rw [← hfilt.2, hdim_qe, hrank_eq]
  refine ⟨e, M, he_pos, hM_pos, heM, hfd_k, fun ϖ hϖ => ?_, rfl⟩
  have hassoc : Associated ϖ₀ ϖ := by
    rw [← Ideal.span_singleton_eq_span_singleton, ← hϖ₀.maximalIdeal_eq, ← hϖ.maximalIdeal_eq]
  obtain ⟨v, rfl⟩ := hassoc
  refine ⟨u₀ * v⁻¹ ^ e, ?_⟩
  rw [hXu₀, mul_pow, Units.val_mul, Units.val_pow_eq_pow_val]
  calc (u₀ : O) * ϖ₀ ^ e
      = (u₀ : O) * ((v⁻¹ : Oˣ) ^ e * (v : O) ^ e) * ϖ₀ ^ e := by
        rw [← mul_pow, Units.inv_mul, one_pow, mul_one]
    _ = (u₀ : O) * (v⁻¹ : Oˣ) ^ e * (ϖ₀ ^ e * (v : O) ^ e) := by ring

private lemma teichmuller_lift {k O : Type*} [Field k] [Fintype k] [CommRing O] [IsDomain O]
    [Algebra k O] [HenselianLocalRing O]
    [FiniteDimensional k (IsLocalRing.ResidueField O)] :
    let q := Fintype.card k
    let κ := IsLocalRing.ResidueField O
    let M := Module.finrank k κ
    let _ : Fintype κ := Module.fintypeOfFintype (Module.Free.chooseBasis k κ)
    Fintype.card κ = q ^ M ∧
      (∀ u : κ, u ≠ 0 → ∃ ζ : O, ζ ^ (q ^ M - 1) = 1 ∧ IsLocalRing.residue O ζ = u) ∧
      (∀ ζ₁ ζ₂ : O, ζ₁ ^ (q ^ M - 1) = 1 → ζ₂ ^ (q ^ M - 1) = 1 →
        IsLocalRing.residue O ζ₁ = IsLocalRing.residue O ζ₂ → ζ₁ = ζ₂) := by
  intro q κ M _
  let _ : DecidableEq κ := Classical.decEq κ
  have hcard : Fintype.card κ = q ^ M := Module.card_eq_pow_finrank
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hM_pos : 0 < M := Module.finrank_pos
  have hqM_gt : 1 < q ^ M := one_lt_pow₀ hq_gt hM_pos.ne'
  set N := q ^ M - 1
  have hN_pos : 0 < N := by omega
  have hq_zero : ((q : ℕ) : κ) = 0 := by
    have : ((q : ℕ) : k) = 0 := Nat.cast_card_eq_zero k
    simpa using congrArg (algebraMap k κ) this
  have hN_cast : ((N : ℕ) : κ) = -1 := by
    have h1 : ((N + 1 : ℕ) : κ) = 0 := by
      rw [show N + 1 = q ^ M by omega, Nat.cast_pow, hq_zero, zero_pow hM_pos.ne']
    rw [Nat.cast_add, Nat.cast_one] at h1
    exact eq_neg_of_add_eq_zero_left h1
  refine ⟨hcard, fun u hu => ?_, fun ζ₁ ζ₂ h1 h2 hres => ?_⟩
  · obtain ⟨a₀, ha₀⟩ := IsLocalRing.residue_surjective u
    let F : O[X] := Polynomial.X ^ N - 1
    have hFm : F.Monic := Polynomial.monic_X_pow_sub_C 1 hN_pos.ne'
    have hev : F.eval a₀ ∈ IsLocalRing.maximalIdeal O := by
      rw [← IsLocalRing.residue_eq_zero_iff]
      simp only [F, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, map_sub, map_pow, map_one, ha₀]
      let uu : κˣ := Units.mk0 u hu
      have hcu : Fintype.card κˣ = N := by rw [Fintype.card_units κ, hcard]
      have : uu ^ N = 1 := by rw [← hcu, pow_card_eq_one]
      exact sub_eq_zero.mpr (congrArg Units.val this)
    have hder : IsUnit (F.derivative.eval a₀) := by
      rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
      simp only [F, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_one, sub_zero, Polynomial.eval_mul,
        Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, map_mul,
        map_natCast, map_pow, ha₀, hN_cast, neg_one_mul, neg_eq_zero]
      exact pow_ne_zero _ hu
    obtain ⟨ζ, hζr, hζm⟩ := HenselianLocalRing.is_henselian F hFm a₀ hev hder
    refine ⟨ζ, sub_eq_zero.mp (by simpa [F] using hζr), ?_⟩
    rw [← ha₀, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]; exact hζm
  · have hu2 : IsUnit ζ₂ := IsUnit.of_mul_eq_one (ζ₂ ^ (N - 1))
      (by rw [← pow_succ', show N - 1 + 1 = N by omega, h2])
    obtain ⟨v₂, hv₂⟩ := hu2
    set w : O := ζ₁ * (v₂⁻¹ : Oˣ)
    have hwN : w ^ N = 1 := by
      rw [mul_pow, h1, one_mul, ← Units.val_pow_eq_pow_val, inv_pow]
      have : v₂ ^ N = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hv₂, h2, Units.val_one])
      rw [this, inv_one, Units.val_one]
    have hwm : w - 1 ∈ IsLocalRing.maximalIdeal O := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, map_mul, hres, ← hv₂,
        ← map_mul, Units.mul_inv, map_one, sub_self]
    set y : O := w - 1
    have hwy : w = 1 + y := by dsimp only [y]; ring
    have hexp : ∃ z : O, (1 + y) ^ N = 1 + (N : O) * y + y ^ 2 * z := by
      clear hwN hwm hwy
      induction N with
      | zero => exact ⟨0, by simp⟩
      | succ m ih =>
        obtain ⟨z, hz⟩ := ih
        exact ⟨(m : O) + z + y * z, by rw [pow_succ, hz]; push_cast; ring⟩
    obtain ⟨z, hz⟩ := hexp
    rw [hwy, hz] at hwN
    have hmul : ((N : O) + y * z) * y = 0 := by linear_combination hwN
    have hunit : ((N : O) + y * z) ≠ 0 := by
      intro h0
      have := congrArg (IsLocalRing.residue O) h0
      rw [map_add, map_natCast, hN_cast, map_mul,
        (IsLocalRing.residue_eq_zero_iff _).mpr hwm, zero_mul, add_zero, map_zero] at this
      exact neg_ne_zero.mpr one_ne_zero this
    have hy0 : y = 0 := (mul_eq_zero.mp hmul).resolve_left hunit
    have hw1 : w = 1 := by rw [hwy, hy0, add_zero]
    calc ζ₁ = w * (v₂ : O) := by simp [w, mul_assoc]
      _ = ζ₂ := by rw [hw1, one_mul, hv₂]

private lemma prime_dvd_card_quot_add_char {G κ : Type*} [Group G] [Fintype G]
    [Field κ] {p : ℕ} (hp : p.Prime) [CharP κ p]
    (H : Subgroup G) [Fintype H] (φ : G →* Multiplicative κ) (hker : ∀ g, g ∈ H ↔ φ g = 1)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ Fintype.card G / Fintype.card H) : ℓ = p := by
  have _ : H.Normal := by
    have heq : H = φ.ker := Subgroup.ext hker
    rw [heq]; exact φ.normal_ker
  let _ : DecidablePred (· ∈ H) := Classical.decPred _
  let _ : Fintype (G ⧸ H) := QuotientGroup.fintype H
  have hcard : Fintype.card (G ⧸ H) = Fintype.card G / Fintype.card H := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    simp only [Nat.card_eq_fintype_card] at h
    exact Nat.eq_div_of_mul_eq_left Fintype.card_ne_zero h.symm
  rw [← hcard] at hdvd
  have _ : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card ℓ hdvd
  let ψ : (G ⧸ H) →* Multiplicative κ := QuotientGroup.lift H φ fun g hg => (hker g).mp hg
  have hψ_inj : Function.Injective ψ := fun a b hab => by
    obtain ⟨ga, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨gb, rfl⟩ := QuotientGroup.mk_surjective b
    refine QuotientGroup.eq.mpr ((hker _).mpr ?_)
    rw [map_mul, map_inv]; exact inv_mul_eq_one.mpr hab
  have hx_ne : ψ x ≠ 1 := fun h1 => by
    have : x = 1 := hψ_inj (h1.trans (map_one ψ).symm)
    rw [this, orderOf_one] at hx; exact hℓ.ne_one hx.symm
  have hxp : (ψ x) ^ p = 1 := by
    change Multiplicative.ofAdd (p • Multiplicative.toAdd (ψ x)) = Multiplicative.ofAdd 0
    rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have hxl : (ψ x) ^ ℓ = 1 := by rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one]
  have hord : orderOf (ψ x) = ℓ :=
    (hℓ.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hxl)).resolve_left
      fun h1 => hx_ne (orderOf_eq_one_iff.mp h1)
  have hlp : ℓ ∣ p := hord ▸ orderOf_dvd_of_pow_eq_one hxp
  exact (hp.eq_one_or_self_of_dvd ℓ hlp).resolve_left hℓ.ne_one

private lemma irred_map_laurentSeries {k : Type*} [Field k] {P : k[X]}
    (hPm : P.Monic) (hPirr : Irreducible P) :
    Irreducible (P.map (algebraMap k (LaurentSeries k))) := by
  let R := PowerSeries k
  let K := LaurentSeries k
  have hPR : P.map (algebraMap k K) = (P.map PowerSeries.C).map (algebraMap R K) := by
    rw [Polynomial.map_map]; rfl
  rw [hPR]
  have hPRm : (P.map (PowerSeries.C : k →+* R)).Monic := hPm.map _
  rw [← hPRm.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := K)]
  refine ⟨Polynomial.not_isUnit_of_natDegree_pos _
    (by rw [hPm.natDegree_map]; exact hPirr.natDegree_pos), fun a b hab => ?_⟩
  have hcc := congrArg (Polynomial.map (PowerSeries.constantCoeff : R →+* k)) hab
  have hPl : (P.map PowerSeries.C).map (PowerSeries.constantCoeff : R →+* k) = P := by
    rw [Polynomial.map_map, show (PowerSeries.constantCoeff : R →+* k).comp PowerSeries.C =
      RingHom.id k from RingHom.ext PowerSeries.constantCoeff_C, Polynomial.map_id]
  rw [hPl, Polynomial.map_mul] at hcc
  have hmon_ab : (a * b).Monic := hab ▸ hPRm
  have hua : IsUnit a.leadingCoeff := IsUnit.of_mul_eq_one b.leadingCoeff
    (by rw [← Polynomial.leadingCoeff_mul, hmon_ab.leadingCoeff])
  have hub : IsUnit b.leadingCoeff := IsUnit.of_mul_eq_one a.leadingCoeff
    (by rw [mul_comm, ← Polynomial.leadingCoeff_mul, hmon_ab.leadingCoeff])
  rcases hPirr.isUnit_or_isUnit hcc with hu | hu
  · left
    have hd0 : a.natDegree = 0 := by
      have h1 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rwa [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hua.map _).ne_zero] at h1
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
    exact Polynomial.isUnit_C.mpr (by simpa [Polynomial.leadingCoeff, hd0] using hua)
  · right
    have hd0 : b.natDegree = 0 := by
      have h1 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rwa [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hub.map _).ne_zero] at h1
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
    exact Polynomial.isUnit_C.mpr (by simpa [Polynomial.leadingCoeff, hd0] using hub)

private lemma dvr_tame_uniformizer_of_ram {k O : Type*} [Field k] [Fintype k]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [HenselianLocalRing O] [Algebra k O]
    [FiniteDimensional k (IsLocalRing.ResidueField O)]
    {M d : ℕ} (hM_pos : 0 < M) (hd_pos : 0 < d) (hd_cop_p : Nat.Coprime d (ringChar k))
    (hM_eq : Module.finrank k (IsLocalRing.ResidueField O) = M)
    {x₀ : O} (hx₀ : ∃ ϖ : O, Irreducible ϖ ∧ ∃ u : Oˣ, x₀ = (u : O) * ϖ ^ d) :
    ∃ ζ₀ π₁ : O, ζ₀ ^ (Fintype.card k ^ M - 1) = 1 ∧ Irreducible π₁ ∧ ζ₀ * π₁ ^ d = x₀ := by
  set q := Fintype.card k
  let p := ringChar k
  have hp : p.Prime := CharP.char_is_prime k p
  have _ : CharP k p := ringChar.charP k
  have hqM_gt : 1 < q ^ M := one_lt_pow₀ Fintype.one_lt_card hM_pos.ne'
  obtain ⟨ϖt, hϖt, ut, hut⟩ := hx₀
  obtain ⟨_, hteich_t, _⟩ := teichmuller_lift (k := k) (O := O)
  rw [hM_eq] at hteich_t
  have hut_res : IsLocalRing.residue O (ut : O) ≠ 0 := fun h0 =>
    IsLocalRing.notMem_maximalIdeal.mpr ut.isUnit ((IsLocalRing.residue_eq_zero_iff _).mp h0)
  obtain ⟨ζ₀, hζ₀1, hζ₀r⟩ := hteich_t _ hut_res
  obtain ⟨uζ, huζ⟩ : IsUnit ζ₀ := IsUnit.of_mul_eq_one (ζ₀ ^ (q ^ M - 1 - 1))
    (by rw [← pow_succ', show q ^ M - 1 - 1 + 1 = q ^ M - 1 by omega, hζ₀1])
  set u₁ : O := (ut : O) * ((uζ⁻¹ : Oˣ) : O)
  have hu₁_res : IsLocalRing.residue O u₁ = 1 := by
    change IsLocalRing.residue O (ut : O) * IsLocalRing.residue O ((uζ⁻¹ : Oˣ) : O) = 1
    rw [← hζ₀r, ← huζ, ← map_mul, Units.mul_inv, map_one]
  let Fd : O[X] := Polynomial.X ^ d - Polynomial.C u₁
  have hFdm : Fd.Monic := Polynomial.monic_X_pow_sub_C u₁ hd_pos.ne'
  have hFdev : Fd.eval 1 ∈ IsLocalRing.maximalIdeal O := by
    rw [← IsLocalRing.residue_eq_zero_iff]; simp [Fd, hu₁_res]
  have hFdder : IsUnit (Fd.derivative.eval 1) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    have _ : CharP (IsLocalRing.ResidueField O) p :=
      charP_of_injective_algebraMap (algebraMap k (IsLocalRing.ResidueField O)).injective p
    simp only [Fd, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_C, sub_zero, Polynomial.eval_mul, Polynomial.eval_natCast,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, map_natCast]
    intro hd0
    have hpd : p ∣ d := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField O) p d).mp hd0
    exact hp.ne_one (Nat.eq_one_of_dvd_one (hd_cop_p.gcd_eq_one ▸ Nat.dvd_gcd hpd (dvd_refl p)))
  obtain ⟨v₁, hv₁r, _⟩ := HenselianLocalRing.is_henselian Fd hFdm 1 hFdev hFdder
  have hv₁d : v₁ ^ d = u₁ := sub_eq_zero.mp (by simpa [Fd] using hv₁r)
  have hv₁_unit : IsUnit v₁ :=
    (isUnit_pow_iff hd_pos.ne').mp (hv₁d.symm ▸ ut.isUnit.mul (uζ⁻¹).isUnit)
  refine ⟨ζ₀, ϖt * v₁, hζ₀1, (associated_mul_unit_right ϖt v₁ hv₁_unit).irreducible hϖt, ?_⟩
  rw [hut, mul_pow, hv₁d]; dsimp only [u₁]; rw [← huζ]
  calc (uζ : O) * (ϖt ^ d * ((ut : O) * ((uζ⁻¹ : Oˣ) : O)))
      = ((uζ : O) * ((uζ⁻¹ : Oˣ) : O)) * ((ut : O) * ϖt ^ d) := by ring
    _ = (ut : O) * ϖt ^ d := by rw [Units.mul_inv, one_mul]

private lemma isIntegral_of_val_eq {R K L : Type*} [CommRing R] [Field K] [Field L]
    [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    {E₁ E₂ : IntermediateField K L} {x : E₁} {y : E₂} (hxy : (x : L) = y)
    (hy : IsIntegral R y) : IsIntegral R x := by
  obtain ⟨P, hPm, hPy⟩ := hy
  refine ⟨P, hPm, Subtype.ext ?_⟩
  have h0 := congrArg (Subtype.val : E₂ → L) hPy
  rw [Polynomial.eval₂_eq_sum_range, AddSubmonoidClass.coe_finsetSum] at h0
  rw [Polynomial.eval₂_eq_sum_range, AddSubmonoidClass.coe_finsetSum]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h0
  change ((algebraMap R E₁ (P.coeff i) : E₁) : L) * (x : L) ^ i =
    ((algebraMap R E₂ (P.coeff i) : E₂) : L) * (y : L) ^ i
  rw [hxy, IsScalarTower.algebraMap_apply R K E₁, IsScalarTower.algebraMap_apply R K E₂]; rfl

private def intClosureIncl {R K L : Type*} [CommRing R] [Field K] [Field L]
    [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    {E₁ E₂ : IntermediateField K L} (h : E₁ ≤ E₂) :
    integralClosure R E₁ →+* integralClosure R E₂ where
  toFun x := ⟨⟨x.1.1, h x.1.2⟩, isIntegral_of_val_eq (y := x.1) rfl x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def mkIntClosureOfMem {R K L : Type*} [CommRing R] [Field K] [Field L]
    [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    {E₁ E₂ : IntermediateField K L} (z : integralClosure R E₂) (hz : (z.1 : L) ∈ E₁) :
    integralClosure R E₁ :=
  ⟨⟨(z.1 : L), hz⟩, isIntegral_of_val_eq (y := z.1) rfl z.2⟩

private lemma intClosureIncl_mem_max {R K L : Type*} [CommRing R] [Field K] [Field L]
    [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    {E₁ E₂ : IntermediateField K L} (h : E₁ ≤ E₂)
    [IsLocalRing (integralClosure R E₁)] [IsLocalRing (integralClosure R E₂)]
    (hinv : ∀ x ∈ IsLocalRing.maximalIdeal (integralClosure R E₁),
      ∀ u : (integralClosure R E₂)ˣ, (u : integralClosure R E₂) = intClosureIncl h x →
        (((u⁻¹ : (integralClosure R E₂)ˣ) : integralClosure R E₂).1 : L) ∈ E₁)
    (x : integralClosure R E₁) (hx : x ∈ IsLocalRing.maximalIdeal (integralClosure R E₁)) :
    intClosureIncl h x ∈ IsLocalRing.maximalIdeal (integralClosure R E₂) := by
  by_contra hnm
  obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hnm
  let v : integralClosure R E₁ := mkIntClosureOfMem ((u⁻¹ : _) : integralClosure R E₂)
    (hinv x hx u hu)
  have h1 : intClosureIncl (R := R) h (x * v) = 1 := by
    rw [map_mul]
    change intClosureIncl h x * ((u⁻¹ : _) : integralClosure R E₂) = 1
    rw [← hu, Units.mul_inv]
  exact IsLocalRing.notMem_maximalIdeal.mpr (IsUnit.of_mul_eq_one v
    (Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) h1)))) hx

private lemma residue_deg_eq_of_local_lift {Ot O : Type*} [CommRing Ot] [IsLocalRing Ot]
    [CommRing O] [IsLocalRing O] (inclO : Ot →+* O)
    (hincl_max : ∀ x ∈ IsLocalRing.maximalIdeal Ot, inclO x ∈ IsLocalRing.maximalIdeal O)
    {q Mt M : ℕ} (hq : 1 < q)
    (hft : Fintype (IsLocalRing.ResidueField Ot)) (hf : Fintype (IsLocalRing.ResidueField O))
    (hct : @Fintype.card _ hft = q ^ Mt) (hc : @Fintype.card _ hf = q ^ M)
    (hlift : ∀ z : IsLocalRing.ResidueField O, z ≠ 0 →
      ∃ w : Ot, IsLocalRing.residue O (inclO w) = z) :
    Mt = M := by
  let _ : Fintype (IsLocalRing.ResidueField Ot) := hft
  let _ : Fintype (IsLocalRing.ResidueField O) := hf
  let embκ : IsLocalRing.ResidueField Ot →+* IsLocalRing.ResidueField O :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal Ot) ((IsLocalRing.residue O).comp inclO)
      fun x hx => (IsLocalRing.residue_eq_zero_iff _).mpr (hincl_max x hx)
  have hle : Mt ≤ M := (Nat.pow_le_pow_iff_right hq).mp (by
    rw [← hct, ← hc]; exact Fintype.card_le_of_injective embκ embκ.injective)
  have hge : M ≤ Mt := by
    let _ : DecidableEq (IsLocalRing.ResidueField O) := Classical.decEq _
    let liftFn : IsLocalRing.ResidueField O → Ot :=
      fun z => if hz : z = 0 then 0 else (hlift z hz).choose
    have hcomp : ∀ z, embκ (IsLocalRing.residue Ot (liftFn z)) = z := fun z => by
      by_cases hz : z = 0
      · subst hz; simp [liftFn]
      · simp only [liftFn, dif_neg hz]; exact (hlift z hz).choose_spec
    have hinj : Function.Injective (fun z => IsLocalRing.residue Ot (liftFn z)) :=
      fun z₁ z₂ h => by
        have h' : IsLocalRing.residue Ot (liftFn z₁) = IsLocalRing.residue Ot (liftFn z₂) := h
        rw [← hcomp z₁, ← hcomp z₂, h']
    exact (Nat.pow_le_pow_iff_right hq).mp (by
      rw [← hc, ← hct]; exact Fintype.card_le_of_injective _ hinj)
  exact le_antisymm hle hge

private lemma intClosure_res_deg_eq {k R K L : Type*} [Field k] [Fintype k]
    [CommRing R] [Field K] [Field L] [Algebra R K] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] {E Et : IntermediateField K L}
    [IsLocalRing (integralClosure R Et)] [IsLocalRing (integralClosure R E)]
    [Algebra k (integralClosure R Et)]
    [FiniteDimensional k (IsLocalRing.ResidueField (integralClosure R Et))]
    (hEtE : Et ≤ E) {Mt M : ℕ}
    (hMt_def : Module.finrank k (IsLocalRing.ResidueField (integralClosure R Et)) = Mt)
    (fκ : Fintype (IsLocalRing.ResidueField (integralClosure R E)))
    (hcardκ : @Fintype.card _ fκ = Fintype.card k ^ M)
    (hinv_mem : ∀ (x : integralClosure R Et) (u : (integralClosure R E)ˣ),
      (u : integralClosure R E) = intClosureIncl hEtE x →
      (((u⁻¹ : (integralClosure R E)ˣ) : integralClosure R E).1 : L) ∈ Et)
    (hlift : ∀ z : IsLocalRing.ResidueField (integralClosure R E), z ≠ 0 →
      ∃ ζ : integralClosure R E, (ζ.1 : L) ∈ Et ∧
        IsLocalRing.residue (integralClosure R E) ζ = z) :
    Mt = M := by
  let fκt : Fintype (IsLocalRing.ResidueField (integralClosure R Et)) :=
    Module.fintypeOfFintype (Module.Free.chooseBasis k _)
  have hcardκt : @Fintype.card _ fκt = Fintype.card k ^ Mt := by
    let _ := fκt; rw [Module.card_eq_pow_finrank (K := k), hMt_def]
  exact residue_deg_eq_of_local_lift (intClosureIncl (R := R) hEtE)
    (intClosureIncl_mem_max (R := R) hEtE fun x _ u hu => hinv_mem x u hu)
    Fintype.one_lt_card fκt fκ hcardκt hcardκ
    fun z hz => let ⟨ζ, hζm, hζr⟩ := hlift z hz; ⟨mkIntClosureOfMem ζ hζm, hζr⟩

private lemma tame_uniformizer {k L : Type*} [Field k] [Fintype k] [Field L]
    [Algebra (PowerSeries k) L] [Algebra (LaurentSeries k) L]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) L]
    [Algebra.IsSeparable (LaurentSeries k) L]
    {E Et : IntermediateField (LaurentSeries k) L}
    [FiniteDimensional (LaurentSeries k) Et]
    [IsLocalRing (integralClosure (PowerSeries k) E)]
    (hEtE : Et ≤ E)
    {M d : ℕ} (hM_pos : 0 < M) (hd_pos : 0 < d) (hd_cop_p : Nat.Coprime d (ringChar k))
    (fκ : Fintype (IsLocalRing.ResidueField (integralClosure (PowerSeries k) E)))
    (hcardκ : @Fintype.card _ fκ = Fintype.card k ^ M)
    (hinv_mem : ∀ (x : integralClosure (PowerSeries k) Et)
      (u : (integralClosure (PowerSeries k) E)ˣ),
      (u : integralClosure (PowerSeries k) E) = intClosureIncl hEtE x →
      (((u⁻¹ : (integralClosure (PowerSeries k) E)ˣ) :
          integralClosure (PowerSeries k) E).1 : L) ∈ Et)
    (hlift : ∀ z : IsLocalRing.ResidueField (integralClosure (PowerSeries k) E), z ≠ 0 →
      ∃ ζ : integralClosure (PowerSeries k) E, (ζ.1 : L) ∈ Et ∧
        IsLocalRing.residue (integralClosure (PowerSeries k) E) ζ = z)
    (hEt_dim : Module.finrank (LaurentSeries k) Et = M * d) :
    ∃ ζ₀ π₁ : integralClosure (PowerSeries k) Et,
      ζ₀ ^ (Fintype.card k ^ M - 1) = 1 ∧ Irreducible π₁ ∧
      ζ₀ * π₁ ^ d =
        algebraMap (PowerSeries k) (integralClosure (PowerSeries k) Et) PowerSeries.X := by
  let Ot := integralClosure (PowerSeries k) Et
  have _ : IsDiscreteValuationRing Ot := (intClosure_isDVR (k := k) (E := Et)).1
  have _ : HenselianLocalRing Ot := (intClosure_isDVR (k := k) (E := Et)).2.2
  let _ : Algebra k Ot := ((algebraMap (PowerSeries k) Ot).comp PowerSeries.C).toAlgebra
  obtain ⟨et, Mt, _, _, hetMt, hfdκt, hX_et, hMt_def⟩ := intClosure_ram_inertia (k := k) (E := Et)
  have _ : FiniteDimensional k (IsLocalRing.ResidueField Ot) := hfdκt
  have hMt_eq : Mt = M :=
    intClosure_res_deg_eq hEtE hMt_def fκ hcardκ hinv_mem hlift
  have het_eq : et = d := Nat.eq_of_mul_eq_mul_right hM_pos
    (by rw [hMt_eq, hEt_dim, mul_comm M d] at hetMt; exact hetMt)
  obtain ⟨ϖt, hϖt⟩ := IsDiscreteValuationRing.exists_irreducible Ot
  exact dvr_tame_uniformizer_of_ram (k := k) hM_pos hd_pos hd_cop_p (hMt_def.trans hMt_eq)
    ⟨ϖt, hϖt, het_eq ▸ hX_et ϖt hϖt⟩

private lemma teichmuller_minpoly_frob_roots {k O : Type*} [Field k] [Fintype k]
    [CommRing O] [IsDomain O] [HenselianLocalRing O] [Algebra k O]
    {N : ℕ} (hfκ : Fintype (IsLocalRing.ResidueField O))
    (hcard : @Fintype.card _ hfκ = N)
    (hteich_uniq : ∀ ζ₁ ζ₂ : O, ζ₁ ^ (N - 1) = 1 → ζ₂ ^ (N - 1) = 1 →
      IsLocalRing.residue O ζ₁ = IsLocalRing.residue O ζ₂ → ζ₁ = ζ₂)
    (gκ : (IsLocalRing.ResidueField O)ˣ) {α : O}
    (hα1 : α ^ (N - 1) = 1) (hαr : IsLocalRing.residue O α = (gκ : IsLocalRing.ResidueField O)) :
    Polynomial.aeval α (minpoly k (gκ : IsLocalRing.ResidueField O)) = 0 ∧
    Polynomial.aeval (α ^ Fintype.card k) (minpoly k (gκ : IsLocalRing.ResidueField O)) = 0 := by
  let _ : Fintype (IsLocalRing.ResidueField O) := hfκ
  have _ : Finite (IsLocalRing.ResidueField O) := Finite.of_fintype _
  have _ : Algebra.IsIntegral k (IsLocalRing.ResidueField O) :=
    ⟨fun x => isIntegral_of_noetherian (IsNoetherian.iff_fg.mpr inferInstance) x⟩
  let P : k[X] := minpoly k (gκ : IsLocalRing.ResidueField O)
  have hPm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hPirr : Irreducible P := minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  have hPα : Polynomial.aeval α P = 0 := by
    let PO : O[X] := P.map (algebraMap k O)
    have hev : PO.eval α ∈ IsLocalRing.maximalIdeal O := by
      rw [← IsLocalRing.residue_eq_zero_iff, Polynomial.eval_map, Polynomial.hom_eval₂]
      change Polynomial.aeval (IsLocalRing.residue O α) P = 0
      rw [hαr]; exact minpoly.aeval k _
    have hder : IsUnit (PO.derivative.eval α) := by
      rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
      have hrd : IsLocalRing.residue O (PO.derivative.eval α) =
          Polynomial.aeval (gκ : IsLocalRing.ResidueField O) P.derivative := by
        rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.hom_eval₂, hαr]; rfl
      rw [hrd]; intro hd0
      obtain ⟨a, b, hab⟩ := PerfectField.separable_of_irreducible hPirr
      have h1 := congrArg (Polynomial.aeval (gκ : IsLocalRing.ResidueField O)) hab
      have h0 : Polynomial.aeval (gκ : IsLocalRing.ResidueField O) P = 0 := minpoly.aeval k _
      rw [map_add, map_mul, map_mul, h0, hd0, mul_zero, mul_zero, add_zero, map_one] at h1
      exact zero_ne_one h1
    obtain ⟨β, hβr, hβm⟩ := HenselianLocalRing.is_henselian PO (hPm.map _) α hev hder
    have hβP : Polynomial.aeval β P = 0 := by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hβr
    obtain ⟨Q, hQ⟩ : P ∣ Polynomial.X ^ (N - 1) - 1 := minpoly.dvd k _ (by
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
      let _ : DecidableEq (IsLocalRing.ResidueField O) := Classical.decEq _
      have hg1 : gκ ^ (N - 1) = 1 := by
        rw [← hcard, ← Fintype.card_units (IsLocalRing.ResidueField O), pow_card_eq_one]
      exact sub_eq_zero.mpr (congrArg Units.val hg1))
    have hβ1 : β ^ (N - 1) = 1 := sub_eq_zero.mp (by
      have hv := congrArg (Polynomial.aeval β) hQ
      simpa only [map_sub, map_pow, Polynomial.aeval_X, map_one, map_mul, hβP, zero_mul] using hv)
    rwa [hteich_uniq β α hβ1 hα1 (sub_eq_zero.mp ((IsLocalRing.residue_eq_zero_iff _).mpr hβm))]
      at hβP
  refine ⟨hPα, ?_⟩
  set q := Fintype.card k
  have hq_pos : 0 < q := Fintype.card_pos
  let p := ringChar k
  have hp : p.Prime := CharP.char_is_prime k p
  have _ : CharP k p := ringChar.charP k
  have _ : CharP O p := charP_of_injective_algebraMap (algebraMap k O).injective p
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hqr⟩ := FiniteField.card k p
  have hfrob : ∀ x y : O, (x + y) ^ q = x ^ q + y ^ q := fun x y => by
    change (x + y) ^ Fintype.card k = x ^ Fintype.card k + y ^ Fintype.card k
    rw [hqr.2]; exact add_pow_char_pow x y p r
  have h0 := hPα
  rw [Polynomial.aeval_eq_sum_range] at h0 ⊢
  have hv := (congrArg (· ^ q) h0).trans (zero_pow hq_pos.ne')
  have hsum : ∀ s : Finset ℕ, (∑ i ∈ s, P.coeff i • α ^ i) ^ q =
      ∑ i ∈ s, P.coeff i • (α ^ q) ^ i := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow hq_pos.ne']
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, hfrob, ih, Finset.sum_insert hi, Algebra.smul_def, mul_pow,
        ← map_pow, FiniteField.pow_card, ← pow_mul, mul_comm i q, pow_mul, ← Algebra.smul_def]
  rwa [hsum] at hv

private lemma frob_aut_quot_card {k E : Type*} [Field k] [Fintype k] [Field E]
    [Algebra (LaurentSeries k) E] [FiniteDimensional (LaurentSeries k) E]
    [Normal (LaurentSeries k) E]
    {O : Type*} [CommRing O] [IsDomain O] [HenselianLocalRing O] [Algebra k O]
    [FiniteDimensional k (IsLocalRing.ResidueField O)]
    (valE : O →+* E) (hval_inj : Function.Injective valE)
    (hval_alg : ∀ a : k, (valE (algebraMap k O a) : E) =
      algebraMap (LaurentSeries k) E (algebraMap k (LaurentSeries k) a))
    (actO : (E ≃ₐ[LaurentSeries k] E) → O →+* O)
    (hact_val : ∀ σ x, valE (actO σ x) = σ (valE x))
    (resAut : (E ≃ₐ[LaurentSeries k] E) →*
      (IsLocalRing.ResidueField O ≃ₐ[k] IsLocalRing.ResidueField O))
    (hres_app : ∀ σ x, resAut σ (IsLocalRing.residue O x) = IsLocalRing.residue O (actO σ x))
    (I₀ : Subgroup (E ≃ₐ[LaurentSeries k] E)) [I₀.Normal] [DecidablePred (· ∈ I₀)]
    (hres_ker : resAut.ker = I₀)
    {M : ℕ} (hM_def : Module.finrank k (IsLocalRing.ResidueField O) = M) :
    Fintype.card ((E ≃ₐ[LaurentSeries k] E) ⧸ I₀) = M := by
  let K := LaurentSeries k
  let Γ := E ≃ₐ[K] E
  let κ := IsLocalRing.ResidueField O
  set q := Fintype.card k
  have hq_gt : 1 < q := Fintype.one_lt_card
  let p := ringChar k
  have hp : p.Prime := CharP.char_is_prime k p
  have _ : CharP k p := ringChar.charP k
  let fκ : Fintype κ := Module.fintypeOfFintype (Module.Free.chooseBasis k κ)
  let _ : Fintype κ := fκ
  obtain ⟨hcardκ, hteich_ex, hteich_uniq⟩ := teichmuller_lift (k := k) (O := O)
  rw [hM_def] at hcardκ hteich_ex hteich_uniq
  obtain ⟨gκ, hgκ⟩ := IsCyclic.exists_generator (α := κˣ)
  obtain ⟨α, hα1, hαr⟩ := hteich_ex (gκ : κ) gκ.ne_zero
  let P : k[X] := minpoly k (gκ : κ)
  have hPm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hPirr : Irreducible P := minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  have hle : Fintype.card (Γ ⧸ I₀) ≤ M := by
    let _ : DecidableEq κ := Classical.decEq κ
    have hPdeg : P.natDegree = M := by
      have htop : IntermediateField.adjoin k ({(gκ : κ)} : Set κ) = ⊤ :=
        eq_top_iff.mpr fun z _ => by
          by_cases hz : z = 0
          · subst hz; exact IntermediateField.zero_mem _
          · obtain ⟨t, ht⟩ := (isOfFinOrder_of_finite gκ).mem_powers_iff_mem_zpowers.mpr
              (hgκ (Units.mk0 z hz))
            have hzt : z = (gκ : κ) ^ t := (congrArg Units.val (ht : gκ ^ t = _)).symm
            rw [hzt]; exact pow_mem (IntermediateField.subset_adjoin k _ (Set.mem_singleton _)) t
      rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := k) (gκ : κ)),
        htop, IntermediateField.finrank_top', hM_def]
    let _ : DecidablePred (· ∈ resAut.ker) := Classical.decPred _
    let _ : Fintype (Γ ⧸ resAut.ker) := Fintype.ofFinite _
    let Pκ : κ[X] := P.map (algebraMap k κ)
    have hPκ0 : Pκ ≠ 0 := (hPm.map _).ne_zero
    let evQ : (Γ ⧸ resAut.ker) → Pκ.roots.toFinset := fun x =>
      let σ := QuotientGroup.kerLift resAut x
      ⟨σ (gκ : κ), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPκ0).mpr (by
        rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def,
          Polynomial.aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]))⟩
    have hev_inj : Function.Injective evQ := fun x₁ x₂ h =>
      QuotientGroup.kerLift_injective resAut (AlgEquiv.ext fun z => by
        have hg : QuotientGroup.kerLift resAut x₁ (gκ : κ) =
          QuotientGroup.kerLift resAut x₂ (gκ : κ) := congrArg Subtype.val h
        by_cases hz : z = 0
        · subst hz; simp
        · obtain ⟨m, hm⟩ := hgκ (Units.mk0 z hz)
          have hzm : z = ((gκ ^ m : κˣ) : κ) := congrArg Units.val hm.symm
          rw [hzm, Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀, hg])
    have hcQ : Fintype.card (Γ ⧸ I₀) = Fintype.card (Γ ⧸ resAut.ker) :=
      Fintype.card_congr (QuotientGroup.quotientMulEquivOfEq hres_ker.symm).toEquiv
    calc Fintype.card (Γ ⧸ I₀) = Fintype.card (Γ ⧸ resAut.ker) := hcQ
      _ ≤ Fintype.card Pκ.roots.toFinset := Fintype.card_le_of_injective evQ hev_inj
      _ = Pκ.roots.toFinset.card := Fintype.card_coe _
      _ ≤ Pκ.roots.card := Multiset.toFinset_card_le _
      _ ≤ Pκ.natDegree := Polynomial.card_roots' Pκ
      _ = M := (hPm.natDegree_map _).trans hPdeg
  obtain ⟨hP_eval_α, hPaq⟩ := teichmuller_minpoly_frob_roots (k := k) (O := O)
    (N := q ^ M) fκ hcardκ hteich_uniq gκ hα1 hαr
  have hPK_irr : Irreducible (P.map (algebraMap k K)) := irred_map_laurentSeries hPm hPirr
  have hevE : ∀ z : O, Polynomial.aeval z P = 0 →
      Polynomial.aeval (valE z) (P.map (algebraMap k K)) = 0 := fun z hz => by
    have h0 := (congrArg valE hz).trans (map_zero valE)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum] at h0
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h0
    rw [map_mul, map_pow, RingHom.comp_apply, hval_alg]
  obtain ⟨γ, hγ⟩ : ∃ γ : Γ, γ (valE α) = valE (α ^ q) := by
    have hm1 : minpoly K (valE (α ^ q)) = P.map (algebraMap k K) :=
      (minpoly.eq_of_irreducible_of_monic hPK_irr (hevE (α ^ q) hPaq) (hPm.map _)).symm
    have hm2 : minpoly K (valE α) = P.map (algebraMap k K) :=
      (minpoly.eq_of_irreducible_of_monic hPK_irr (hevE α hP_eval_α) (hPm.map _)).symm
    have haev : Polynomial.aeval (valE (α ^ q)) (minpoly K (valE α)) = 0 := by
      rw [hm2, ← hm1]; exact minpoly.aeval K (valE (α ^ q))
    obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
      (fun x => ⟨Algebra.IsIntegral.isIntegral x, Normal.splits' x⟩) haev
    exact ⟨AlgEquiv.ofBijective φ
      ⟨φ.toRingHom.injective,
       LinearMap.surjective_of_injective (f := φ.toLinearMap) φ.toRingHom.injective⟩, hφ⟩
  have hγ_res : resAut γ (gκ : κ) = (gκ : κ) ^ q := by
    have hact : actO γ α = α ^ q := hval_inj ((hact_val γ α).trans hγ)
    rw [← hαr, hres_app, hact, map_pow]
  have hγ_pow : ∀ t : ℕ, (resAut γ ^ t) (gκ : κ) = (gκ : κ) ^ (q ^ t) := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hγ_res, ← pow_mul, ← pow_succ']
  have hinj : Function.Injective (fun t : Fin M => (QuotientGroup.mk (γ ^ t.1) : Γ ⧸ I₀)) := by
    intro t₁ t₂ ht
    wlog hlt : t₁.1 ≤ t₂.1 generalizing t₁ t₂
    · exact (this ht.symm (by omega)).symm
    rcases eq_or_lt_of_le hlt with heq | hst
    · exact Fin.ext heq
    have hmem : (γ ^ t₁.1)⁻¹ * γ ^ t₂.1 ∈ resAut.ker := hres_ker.symm ▸ QuotientGroup.eq.mp ht
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_pow, map_pow] at hmem
    have h1 : (resAut γ ^ (t₂.1 - t₁.1)) (gκ : κ) = (gκ : κ) := by
      have hv := AlgEquiv.congr_fun hmem.symm (gκ : κ)
      rw [show resAut γ ^ t₂.1 = resAut γ ^ t₁.1 * resAut γ ^ (t₂.1 - t₁.1) by
        rw [← pow_add, show t₁.1 + (t₂.1 - t₁.1) = t₂.1 by omega], AlgEquiv.mul_apply] at hv
      exact (resAut γ ^ t₁.1).injective hv
    have hsub : resAut γ ^ (t₂.1 - t₁.1) = 1 := by
      ext z
      by_cases hz : z = 0
      · subst hz; simp
      · obtain ⟨m, hm⟩ := hgκ (Units.mk0 z hz)
        have hzm : z = ((gκ ^ m : κˣ) : κ) := congrArg Units.val hm.symm
        rw [hzm, Units.val_zpow_eq_zpow_val, map_zpow₀, h1, AlgEquiv.one_apply]
    have hev2 : (gκ : κ) ^ (q ^ (t₂.1 - t₁.1)) = (gκ : κ) := by
      rw [← hγ_pow, hsub, AlgEquiv.one_apply]
    have hu_pow : gκ ^ (q ^ (t₂.1 - t₁.1) - 1) = 1 := Units.ext (mul_right_cancel₀ gκ.ne_zero (by
      rw [Units.val_pow_eq_pow_val, ← pow_succ,
        show q ^ (t₂.1 - t₁.1) - 1 + 1 = q ^ (t₂.1 - t₁.1) by
          have := Nat.one_le_pow (t₂.1 - t₁.1) q (by omega); omega,
        Units.val_one, one_mul, hev2]))
    have hord : orderOf gκ = q ^ M - 1 := by
      let _ : DecidableEq κ := Classical.decEq κ
      rw [orderOf_eq_card_of_forall_mem_zpowers hgκ, Nat.card_eq_fintype_card,
        Fintype.card_units κ, hcardκ]
    have hdvd := hord ▸ orderOf_dvd_of_pow_eq_one hu_pow
    have hgt1 : 1 < q ^ (t₂.1 - t₁.1) := one_lt_pow₀ hq_gt (by omega)
    have hlt1 : q ^ (t₂.1 - t₁.1) < q ^ M := Nat.pow_lt_pow_right hq_gt (by omega)
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd).elim
  exact le_antisymm hle (by simpa using Fintype.card_le_of_injective _ hinj)

private lemma higher_ram_p_group {Γ O : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    [CommRing O] [IsDomain O] [IsLocalRing O] {p : ℕ} (hp : p.Prime)
    [CharP (IsLocalRing.ResidueField O) p]
    (actO : Γ → O →+* O) (hact_id : ∀ x, actO 1 x = x)
    (hact_mul : ∀ σ τ x, actO (σ * τ) x = actO σ (actO τ x))
    {ϖ : O} (hϖ : Irreducible ϖ) (hmO : IsLocalRing.maximalIdeal O = Ideal.span {ϖ})
    (ramSub : ℕ → Subgroup Γ)
    (hram_mem : ∀ r σ, σ ∈ ramSub r ↔ ∀ x : O, actO σ x - x ∈ IsLocalRing.maximalIdeal O ^ (r + 1))
    (hram_iff : ∀ r, ∀ σ ∈ ramSub 0,
      σ ∈ ramSub r ↔ actO σ ϖ - ϖ ∈ IsLocalRing.maximalIdeal O ^ (r + 1))
    (hram_anti : ∀ {r s : ℕ}, r ≤ s → ramSub s ≤ ramSub r)
    {R₀ : ℕ} (hR₀_bot : ramSub R₀ = ⊥)
    (hf1 : Fintype (ramSub 1)) :
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ @Fintype.card (ramSub 1) hf1 → ℓ = p := by
  let mO := IsLocalRing.maximalIdeal O
  let κ := IsLocalRing.ResidueField O
  let _ : ∀ r, DecidablePred (· ∈ ramSub r) := fun _ => Classical.decPred _
  have hdiv_coef : ∀ r : ℕ, ∀ σ ∈ ramSub r, ∃ c : O, actO σ ϖ - ϖ = c * ϖ ^ (r + 1) :=
    fun r σ hσ => by
      have hm := (hram_mem r σ).mp hσ ϖ
      rw [hmO, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
      obtain ⟨c, hc⟩ := hm; exact ⟨c, by rw [hc, mul_comm]⟩
  have hstep : ∀ k₀ r : ℕ, 1 ≤ r → R₀ - r = k₀ → ∀ (hfr : Fintype (ramSub r)) (ℓ : ℕ),
      ℓ.Prime → ℓ ∣ @Fintype.card (ramSub r) hfr → ℓ = p := by
    intro k₀
    induction k₀ with
    | zero =>
      intro r _ hk hfr ℓ hℓ hdvd
      let _ : Fintype (ramSub r) := hfr
      have hbot : ramSub r = ⊥ := le_bot_iff.mp ((hram_anti (by omega : R₀ ≤ r)).trans hR₀_bot.le)
      have hc1 : Fintype.card (ramSub r) = 1 := by
        rw [← Nat.card_eq_fintype_card, hbot, Subgroup.card_bot]
      rw [hc1] at hdvd; exact (hℓ.not_dvd_one hdvd).elim
    | succ k₀ ih =>
      intro r hr hk hfr ℓ hℓ hdvd
      let _ : Fintype (ramSub r) := hfr
      let hfr1 : Fintype (ramSub (r + 1)) := Subtype.fintype _
      have hle : ramSub (r + 1) ≤ ramSub r := hram_anti (Nat.le_succ r)
      let H : Subgroup (ramSub r) := (ramSub (r + 1)).comap (ramSub r).subtype
      let _ : Fintype H := Fintype.ofFinite H
      have hHcard : Fintype.card H = @Fintype.card (ramSub (r + 1)) hfr1 :=
        @Fintype.card_congr _ _ _ hfr1
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hdvdH : Fintype.card H ∣ Fintype.card (ramSub r) := by
        simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H
      rw [(Nat.div_mul_cancel hdvdH).symm] at hdvd
      rcases hℓ.dvd_mul.mp hdvd with hq_dvd | hH_dvd
      · let cFn : ramSub r → O := fun σ => (hdiv_coef r σ.1 σ.2).choose
        have hcFn : ∀ σ : ramSub r, actO σ.1 ϖ - ϖ = cFn σ * ϖ ^ (r + 1) :=
          fun σ => (hdiv_coef r σ.1 σ.2).choose_spec
        let φ : ramSub r →* Multiplicative κ :=
          { toFun := fun σ => Multiplicative.ofAdd (IsLocalRing.residue O (cFn σ))
            map_one' := by
              have h0 : cFn 1 * ϖ ^ (r + 1) = 0 := by
                rw [← hcFn 1, Submonoid.coe_one, hact_id, sub_self]
              simp [(mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hϖ.ne_zero)]
            map_mul' := fun σ τ => by
              change Multiplicative.ofAdd _ =
                Multiplicative.ofAdd (IsLocalRing.residue O (cFn σ) + IsLocalRing.residue O (cFn τ))
              congr 1
              rw [← map_add, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
                hmO, Ideal.mem_span_singleton]
              have hτ : actO τ.1 ϖ = ϖ + cFn τ * ϖ ^ (r + 1) := eq_add_of_sub_eq' (hcFn τ)
              have hσ : actO σ.1 ϖ = ϖ + cFn σ * ϖ ^ (r + 1) := eq_add_of_sub_eq' (hcFn σ)
              have hστ : cFn (σ * τ) * ϖ ^ (r + 1) =
                  cFn σ * ϖ ^ (r + 1) + actO σ.1 (cFn τ) * (ϖ + cFn σ * ϖ ^ (r + 1)) ^ (r + 1) := by
                rw [← hcFn (σ * τ), Submonoid.coe_mul, hact_mul, hτ, map_add, map_mul, map_pow, hσ]
                ring
              have hpow_exp : ∃ z : O,
                  (ϖ + cFn σ * ϖ ^ (r + 1)) ^ (r + 1) = ϖ ^ (r + 1) * (1 + ϖ * z) := by
                rw [show ϖ + cFn σ * ϖ ^ (r + 1) = ϖ * (1 + cFn σ * ϖ ^ r) by rw [pow_succ']; ring,
                  mul_pow]
                let w : O := cFn σ * ϖ ^ (r - 1)
                have hw : cFn σ * ϖ ^ r = ϖ * w := by
                  dsimp only [w]
                  conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
                  ring
                rw [hw]
                have hex : ∀ t : ℕ, ∃ z : O, (1 + ϖ * w) ^ t = 1 + ϖ * z := fun t => by
                  induction t with
                  | zero => exact ⟨0, by simp⟩
                  | succ t iht =>
                    obtain ⟨z, hz⟩ := iht
                    exact ⟨z + w + ϖ * z * w, by rw [pow_succ, hz]; ring⟩
                obtain ⟨z, hz⟩ := hex (r + 1); exact ⟨z, by rw [hz]⟩
              obtain ⟨z, hz⟩ := hpow_exp
              rw [hz] at hστ
              have hcanc : cFn (σ * τ) = cFn σ + actO σ.1 (cFn τ) * (1 + ϖ * z) :=
                mul_right_cancel₀ (pow_ne_zero (r + 1) hϖ.ne_zero) (by linear_combination hστ)
              have hσc : actO σ.1 (cFn τ) - cFn τ ∈ IsLocalRing.maximalIdeal O := by
                simpa only [zero_add, pow_one] using
                  (hram_mem 0 σ.1).mp (hram_anti (Nat.zero_le r) σ.2) (cFn τ)
              rw [hmO, Ideal.mem_span_singleton] at hσc
              obtain ⟨w, hw⟩ := hσc
              exact ⟨w + actO σ.1 (cFn τ) * z, by rw [hcanc]; linear_combination hw⟩ }
        have hker : ∀ σ : ramSub r, σ ∈ H ↔ φ σ = 1 := fun σ => by
          change σ.1 ∈ ramSub (r + 1) ↔ IsLocalRing.residue O (cFn σ) = 0
          rw [hram_iff (r + 1) σ.1 (hram_anti (Nat.zero_le r) σ.2), hcFn σ,
            IsLocalRing.residue_eq_zero_iff, hmO, Ideal.span_singleton_pow,
            Ideal.mem_span_singleton, Ideal.mem_span_singleton]
          exact ⟨fun ⟨w, hw⟩ => ⟨w, mul_right_cancel₀ (pow_ne_zero (r + 1) hϖ.ne_zero)
            (by rw [pow_succ'] at hw; linear_combination hw)⟩,
            fun ⟨w, hw⟩ => ⟨w, by rw [hw, pow_succ']; ring⟩⟩
        exact prime_dvd_card_quot_add_char hp H φ hker hℓ hq_dvd
      · rw [hHcard] at hH_dvd
        exact ih (r + 1) (by omega) (by omega) hfr1 ℓ hℓ hH_dvd
  exact hstep (R₀ - 1) 1 le_rfl rfl hf1

private lemma tame_inertia_quot_dvd {Γ O : Type*} [Group Γ]
    [CommRing O] [IsDomain O] [IsLocalRing O]
    (actO : Γ → O →+* O) (hact_id : ∀ x, actO 1 x = x)
    (hact_mul : ∀ σ τ x, actO (σ * τ) x = actO σ (actO τ x))
    (hact_pow : ∀ (σ : Γ) (r : ℕ) {x : O},
      x ∈ IsLocalRing.maximalIdeal O ^ r → actO σ x ∈ IsLocalRing.maximalIdeal O ^ r)
    {ϖ : O} (hϖ : Irreducible ϖ) (hmO : IsLocalRing.maximalIdeal O = Ideal.span {ϖ})
    (I₀ I₁ : Subgroup Γ) (h10 : I₁ ≤ I₀)
    (hI₀_mem : ∀ σ ∈ I₀, ∀ x : O, actO σ x - x ∈ IsLocalRing.maximalIdeal O)
    (hI₁_iff : ∀ σ ∈ I₀, σ ∈ I₁ ↔ actO σ ϖ - ϖ ∈ IsLocalRing.maximalIdeal O ^ 2)
    (hf0 : Fintype I₀) (hf1 : Fintype I₁)
    (hfκ : Fintype (IsLocalRing.ResidueField O))
    {N : ℕ} (hcardκ : @Fintype.card _ hfκ = N) :
    ∃ d : ℕ, 0 < d ∧ d ∣ N - 1 ∧
      @Fintype.card I₀ hf0 = d * @Fintype.card I₁ hf1 := by
  let mO := IsLocalRing.maximalIdeal O
  let κ := IsLocalRing.ResidueField O
  let _ : Fintype I₀ := hf0
  let _ : Fintype I₁ := hf1
  let _ : Fintype κ := hfκ
  let _ : DecidableEq κ := Classical.decEq κ
  have huFn_ex : ∀ σ : I₀, ∃ u : O, actO σ.1 ϖ = ϖ * u := fun σ => by
    have hmem : actO σ.1 ϖ ∈ Ideal.span {ϖ} := by
      rw [← hmO, show actO σ.1 ϖ = (actO σ.1 ϖ - ϖ) + ϖ by ring]
      exact Ideal.add_mem _ (hI₀_mem σ.1 σ.2 ϖ) (hmO ▸ Ideal.subset_span (Set.mem_singleton ϖ))
    exact Ideal.mem_span_singleton.mp hmem
  let uFn : I₀ → O := fun σ => (huFn_ex σ).choose
  have huFn : ∀ σ : I₀, actO σ.1 ϖ = ϖ * uFn σ := fun σ => (huFn_ex σ).choose_spec
  have huFn_ne : ∀ σ : I₀, IsLocalRing.residue O (uFn σ) ≠ 0 := fun σ h0 => by
    rw [IsLocalRing.residue_eq_zero_iff, hmO, Ideal.mem_span_singleton] at h0
    obtain ⟨w, hw⟩ := h0
    have h2 : ϖ = actO σ.1⁻¹ (ϖ ^ 2 * w) := by
      rw [show ϖ ^ 2 * w = actO σ.1 ϖ by rw [huFn σ, hw]; ring,
        ← hact_mul, inv_mul_cancel, hact_id]
    have hmem : ϖ ∈ IsLocalRing.maximalIdeal O ^ 2 := h2 ▸ hact_pow σ.1⁻¹ 2
      (by rw [hmO, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact ⟨w, rfl⟩)
    rw [hmO, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact hϖ.not_isUnit (IsUnit.of_mul_eq_one c
      (mul_left_cancel₀ hϖ.ne_zero (by rw [mul_one, sq] at *; linear_combination hc)).symm)
  let θ : I₀ →* κˣ :=
    { toFun := fun σ => Units.mk0 (IsLocalRing.residue O (uFn σ)) (huFn_ne σ)
      map_one' := Units.ext (by
        have : ϖ * uFn 1 = ϖ * 1 := by rw [← huFn 1, Submonoid.coe_one, hact_id, mul_one]
        change IsLocalRing.residue O (uFn 1) = 1
        rw [mul_left_cancel₀ hϖ.ne_zero this, map_one])
      map_mul' := fun σ τ => Units.ext (by
        have h2 : uFn (σ * τ) = uFn σ * actO σ.1 (uFn τ) := mul_left_cancel₀ hϖ.ne_zero (by
          calc ϖ * uFn (σ * τ) = actO σ.1 (actO τ.1 ϖ) := by
                rw [← huFn, Submonoid.coe_mul, hact_mul]
            _ = _ := by rw [huFn τ, map_mul, huFn σ, mul_assoc])
        have hσu : IsLocalRing.residue O (actO σ.1 (uFn τ)) = IsLocalRing.residue O (uFn τ) :=
          sub_eq_zero.mp ((IsLocalRing.residue_eq_zero_iff _).mpr (hI₀_mem σ.1 σ.2 (uFn τ)))
        change IsLocalRing.residue O (uFn (σ * τ)) =
          IsLocalRing.residue O (uFn σ) * IsLocalRing.residue O (uFn τ)
        rw [h2, map_mul, hσu]) }
  let H₁ : Subgroup I₀ := I₁.comap I₀.subtype
  have hθ_ker : H₁ = θ.ker := Subgroup.ext fun σ => by
    change σ.1 ∈ I₁ ↔ θ σ = 1
    rw [hI₁_iff σ.1 σ.2, Units.ext_iff]
    change actO σ.1 ϖ - ϖ ∈ IsLocalRing.maximalIdeal O ^ 2 ↔ IsLocalRing.residue O (uFn σ) = 1
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue O), ← map_sub,
      IsLocalRing.residue_eq_zero_iff, hmO, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton,
      show actO σ.1 ϖ - ϖ = ϖ * (uFn σ - 1) by rw [huFn σ]; ring, sq]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, mul_left_cancel₀ hϖ.ne_zero (by linear_combination hc)⟩,
      fun ⟨c, hc⟩ => ⟨c, by rw [hc, mul_assoc]⟩⟩
  have _ : H₁.Normal := hθ_ker ▸ θ.normal_ker
  let _ : DecidablePred (· ∈ H₁) := Classical.decPred _
  let _ : Fintype H₁ := Fintype.ofFinite _
  let _ : DecidablePred (· ∈ θ.ker) := Classical.decPred _
  let _ : Fintype θ.range := Fintype.ofFinite _
  refine ⟨Fintype.card (I₀ ⧸ H₁), Fintype.card_pos, ?_, ?_⟩
  · rw [← hcardκ, ← Fintype.card_units κ,
      Fintype.card_congr (QuotientGroup.quotientMulEquivOfEq hθ_ker).toEquiv]
    have hcd : Fintype.card θ.range ∣ Fintype.card κˣ := by
      simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card θ.range
    have heq : Fintype.card (I₀ ⧸ θ.ker) = Fintype.card θ.range :=
      Fintype.card_congr (Equiv.ofBijective (QuotientGroup.rangeKerLift θ)
        ⟨QuotientGroup.rangeKerLift_injective θ, QuotientGroup.rangeKerLift_surjective θ⟩)
    rwa [heq]
  · have hH₁ : Fintype.card H₁ = Fintype.card I₁ := Fintype.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, h10 y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup H₁
    simp only [Nat.card_eq_fintype_card] at hc
    rwa [← hH₁]

private lemma mk_residue_aut_hom {k Γ O : Type*} [Field k] [Group Γ]
    [CommRing O] [IsLocalRing O] [Algebra k O]
    (actO : Γ → O →+* O) (hact_id : ∀ x, actO 1 x = x)
    (hact_mul : ∀ σ τ x, actO (σ * τ) x = actO σ (actO τ x))
    (hact_mem : ∀ (σ : Γ) {x : O},
      x ∈ IsLocalRing.maximalIdeal O → actO σ x ∈ IsLocalRing.maximalIdeal O)
    (hact_k : ∀ (σ : Γ) (a : k), actO σ (algebraMap k O a) = algebraMap k O a)
    (I₀ : Subgroup Γ)
    (hI₀ : ∀ σ, σ ∈ I₀ ↔ ∀ x : O, actO σ x - x ∈ IsLocalRing.maximalIdeal O) :
    ∃ resAut : Γ →* (IsLocalRing.ResidueField O ≃ₐ[k] IsLocalRing.ResidueField O),
      (∀ σ x, resAut σ (IsLocalRing.residue O x) = IsLocalRing.residue O (actO σ x)) ∧
      resAut.ker = I₀ := by
  let mO := IsLocalRing.maximalIdeal O
  let κ := IsLocalRing.ResidueField O
  let resAut : Γ →* (κ ≃ₐ[k] κ) :=
    { toFun := fun σ =>
        { (Ideal.Quotient.lift mO ((IsLocalRing.residue O).comp (actO σ))
            fun x hx => (IsLocalRing.residue_eq_zero_iff _).mpr (hact_mem σ hx)) with
          invFun := Ideal.Quotient.lift mO ((IsLocalRing.residue O).comp (actO σ⁻¹))
            fun x hx => (IsLocalRing.residue_eq_zero_iff _).mpr (hact_mem σ⁻¹ hx)
          left_inv := fun z => by
            obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
            change IsLocalRing.residue O (actO σ⁻¹ (actO σ x)) = IsLocalRing.residue O x
            rw [← hact_mul, inv_mul_cancel, hact_id]
          right_inv := fun z => by
            obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
            change IsLocalRing.residue O (actO σ (actO σ⁻¹ x)) = IsLocalRing.residue O x
            rw [← hact_mul, mul_inv_cancel, hact_id]
          commutes' := fun a => by
            change IsLocalRing.residue O (actO σ (algebraMap k O a)) = algebraMap k κ a
            rw [hact_k σ a]; rfl }
      map_one' := AlgEquiv.ext fun z => by
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
        change IsLocalRing.residue O (actO 1 x) = IsLocalRing.residue O x; rw [hact_id]
      map_mul' := fun σ τ => AlgEquiv.ext fun z => by
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
        change IsLocalRing.residue O (actO (σ * τ) x) = IsLocalRing.residue O (actO σ (actO τ x))
        rw [hact_mul] }
  refine ⟨resAut, fun _ _ => rfl, Subgroup.ext fun σ => ?_⟩
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff, hI₀]
  refine ⟨fun h x => ?_, fun h z => ?_⟩
  · have hz : IsLocalRing.residue O (actO σ x) = IsLocalRing.residue O x :=
      h (IsLocalRing.residue O x)
    exact (IsLocalRing.residue_eq_zero_iff _).mp (by rw [RingHom.map_sub, hz, sub_self])
  · obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    exact sub_eq_zero.mp ((IsLocalRing.residue_eq_zero_iff _).mpr (h x))

private lemma higher_ram_eventually_bot {k E : Type*} [Field k] [Field E]
    [Algebra (PowerSeries k) E] [Algebra (LaurentSeries k) E]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) E]
    [FiniteDimensional (LaurentSeries k) E]
    [IsDiscreteValuationRing (integralClosure (PowerSeries k) E)]
    (actO : (E ≃ₐ[LaurentSeries k] E) →
      integralClosure (PowerSeries k) E →+* integralClosure (PowerSeries k) E)
    (hact_val : ∀ σ x, (actO σ x : E) = σ x.1)
    (ramSub : ℕ → Subgroup (E ≃ₐ[LaurentSeries k] E))
    (hram_mem : ∀ r σ, σ ∈ ramSub r ↔ ∀ x : integralClosure (PowerSeries k) E,
      actO σ x - x ∈ IsLocalRing.maximalIdeal (integralClosure (PowerSeries k) E) ^ (r + 1))
    (hram_anti : ∀ {r s : ℕ}, r ≤ s → ramSub s ≤ ramSub r) :
    ∃ R₀ : ℕ, ramSub R₀ = ⊥ := by
  let R := PowerSeries k
  let K := LaurentSeries k
  let O := integralClosure R E
  let mO := IsLocalRing.maximalIdeal O
  have hbot : ∀ σ : E ≃ₐ[K] E, σ ≠ 1 → ∃ r : ℕ, σ ∉ ramSub r := fun σ hne => by
    have hex : ∃ x : O, actO σ x ≠ x := by
      by_contra hall; push Not at hall; apply hne
      have _ : IsLocalization (Algebra.algebraMapSubmonoid O (nonZeroDivisors R)) E :=
        IsIntegralClosure.isLocalization R K E O
      refine AlgEquiv.ext fun z => ?_
      simp only [AlgEquiv.one_apply]
      obtain ⟨⟨y, s⟩, hys⟩ :=
        IsLocalization.surj (Algebra.algebraMapSubmonoid O (nonZeroDivisors R)) z
      have hs0 : (s.1 : E) ≠ 0 := by
        obtain ⟨r, hr, hrs⟩ := s.2
        have hse : (s.1 : E) = algebraMap K E (algebraMap R K r) := by
          rw [← IsScalarTower.algebraMap_apply R K E, ← hrs]; rfl
        rw [hse]
        exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr
          (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr)
      have hsf : σ s.1.1 = s.1.1 := (hact_val σ s.1).symm.trans (congrArg Subtype.val (hall s.1))
      have hyf : σ y.1 = y.1 := (hact_val σ y).symm.trans (congrArg Subtype.val (hall y))
      exact mul_right_cancel₀ hs0
        (calc σ z * s.1.1 = σ (z * s.1.1) := by rw [map_mul, hsf]
          _ = y.1 := (congrArg σ hys).trans hyf
          _ = z * s.1.1 := hys.symm)
    obtain ⟨x, hx⟩ := hex
    by_contra hall; push Not at hall
    have hmem : actO σ x - x ∈ ⨅ r : ℕ, mO ^ r := Ideal.mem_iInf.mpr fun r => by
      rcases r with _ | r
      · simp
      · exact (hram_mem r σ).mp (hall r) x
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing mO (IsLocalRing.maximalIdeal.isMaximal O).ne_top]
      at hmem
    exact hx (sub_eq_zero.mp hmem)
  let _ : Fintype {σ : E ≃ₐ[K] E // σ ≠ 1} := Fintype.ofFinite _
  choose rOf hrOf using fun σ : {σ : E ≃ₐ[K] E // σ ≠ 1} => hbot σ.1 σ.2
  let R₀ := 1 + Finset.univ.sup rOf
  refine ⟨R₀, (Subgroup.eq_bot_iff_forall _).mpr fun σ hσ => ?_⟩
  by_contra hne
  exact hrOf ⟨σ, hne⟩ (hram_anti (le_add_of_le_right (Finset.le_sup (Finset.mem_univ ⟨σ, hne⟩))) hσ)

private lemma higher_ram_iff_uniformizer {Γ O : Type*} [Group Γ] [CommRing O] [IsLocalRing O]
    (actO : Γ → O →+* O) {ϖ : O} (hmO : IsLocalRing.maximalIdeal O = Ideal.span {ϖ})
    {N : ℕ} (hteich_ex : ∀ u : IsLocalRing.ResidueField O, u ≠ 0 →
      ∃ ζ : O, ζ ^ N = 1 ∧ IsLocalRing.residue O ζ = u)
    (ramSub : ℕ → Subgroup Γ)
    (hram_mem : ∀ r σ, σ ∈ ramSub r ↔ ∀ x : O, actO σ x - x ∈ IsLocalRing.maximalIdeal O ^ (r + 1))
    (hteich_fix : ∀ σ ∈ ramSub 0, ∀ ζ : O, ζ ^ N = 1 → actO σ ζ = ζ)
    (r : ℕ) (σ : Γ) (hσ0 : σ ∈ ramSub 0) :
    σ ∈ ramSub r ↔ actO σ ϖ - ϖ ∈ IsLocalRing.maximalIdeal O ^ (r + 1) := by
  let mO := IsLocalRing.maximalIdeal O
  refine ⟨fun h => (hram_mem r σ).mp h ϖ, fun hϖr => (hram_mem r σ).mpr ?_⟩
  have hdecomp : ∀ x : O, ∃ t y : O, (t = 0 ∨ t ^ N = 1) ∧ x = t + ϖ * y := fun x => by
    by_cases hx : IsLocalRing.residue O x = 0
    · rw [IsLocalRing.residue_eq_zero_iff, hmO, Ideal.mem_span_singleton] at hx
      obtain ⟨y, rfl⟩ := hx; exact ⟨0, y, Or.inl rfl, (zero_add _).symm⟩
    · obtain ⟨ζ, hζ1, hζr⟩ := hteich_ex _ hx
      have hm : x - ζ ∈ IsLocalRing.maximalIdeal O :=
        (IsLocalRing.residue_eq_zero_iff _).mp (by rw [RingHom.map_sub, hζr, sub_self])
      rw [hmO, Ideal.mem_span_singleton] at hm
      obtain ⟨y, hy⟩ := hm; exact ⟨ζ, y, Or.inr hζ1, eq_add_of_sub_eq' hy⟩
  have hϖm : ϖ ∈ mO := by
    change ϖ ∈ IsLocalRing.maximalIdeal O; rw [hmO]; exact Ideal.subset_span (Set.mem_singleton ϖ)
  have hind : ∀ j ≤ r, ∀ x : O, actO σ x - x ∈ mO ^ (j + 1) := fun j => by
    induction j with
    | zero => intro _ x; exact (hram_mem 0 σ).mp hσ0 x
    | succ j ih =>
      intro hjr x
      obtain ⟨t, y, ht, rfl⟩ := hdecomp x
      have htf : actO σ t = t := ht.elim (fun h => h ▸ map_zero _) (hteich_fix σ hσ0 t)
      rw [show actO σ (t + ϖ * y) - (t + ϖ * y) =
        (actO σ ϖ - ϖ) * actO σ y + ϖ * (actO σ y - y) by rw [map_add, map_mul, htf]; ring]
      refine Ideal.add_mem _
        (Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) hϖr)) ?_
      rw [show j + 1 + 1 = 1 + (j + 1) by omega, pow_add, pow_one]
      exact Ideal.mul_mem_mul hϖm (ih (by omega) y)
  exact hind r le_rfl

private lemma tame_subext_fixed_field {k L : Type*} [Field k] [Fintype k] [Field L]
    [Algebra (PowerSeries k) L] [Algebra (LaurentSeries k) L]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) L]
    [Algebra.IsSeparable (LaurentSeries k) L]
    (E : IntermediateField (LaurentSeries k) L)
    [FiniteDimensional (LaurentSeries k) E] [Normal (LaurentSeries k) E]
    [IsLocalRing (integralClosure (PowerSeries k) E)]
    (I₁ : Subgroup (E ≃ₐ[LaurentSeries k] E)) [I₁.Normal] (hf1 : Fintype I₁)
    {M d : ℕ} (hM_pos : 0 < M) (hd_pos : 0 < d) (hd_cop_p : Nat.Coprime d (ringChar k))
    (hΓ_card : Fintype.card (E ≃ₐ[LaurentSeries k] E) = M * d * @Fintype.card I₁ hf1)
    (fκ : Fintype (IsLocalRing.ResidueField (integralClosure (PowerSeries k) E)))
    (hcardκ : @Fintype.card _ fκ = Fintype.card k ^ M)
    (hfix_teich : ∀ z : IsLocalRing.ResidueField (integralClosure (PowerSeries k) E), z ≠ 0 →
      ∃ ζ : integralClosure (PowerSeries k) E,
        (∀ σ ∈ I₁, σ ζ.1 = ζ.1) ∧
        IsLocalRing.residue (integralClosure (PowerSeries k) E) ζ = z) :
    ∃ (EtK : IntermediateField (LaurentSeries k) L)
      (_ : FiniteDimensional (LaurentSeries k) EtK) (_ : Normal (LaurentSeries k) EtK)
      (eqv : IntermediateField.fixedField I₁ ≃ₐ[LaurentSeries k] EtK)
      (ζ₀ π₁ : integralClosure (PowerSeries k) EtK),
      (∀ x : IntermediateField.fixedField I₁, (eqv x : L) = (x.1 : L)) ∧
      Module.finrank (LaurentSeries k) EtK = M * d ∧
      ζ₀ ^ (Fintype.card k ^ M - 1) = 1 ∧ Irreducible π₁ ∧
      ζ₀ * π₁ ^ d =
        algebraMap (PowerSeries k) (integralClosure (PowerSeries k) EtK) PowerSeries.X := by
  let R := PowerSeries k
  let K := LaurentSeries k
  let O := integralClosure R E
  let _ : Fintype I₁ := hf1
  have _ : IsGalois K E := IsGalois.mk
  let Et := IntermediateField.fixedField I₁
  have hEt_dim : Module.finrank K Et = M * d := Nat.eq_of_mul_eq_mul_right Fintype.card_pos (by
    have hmul := Module.finrank_mul_finrank K Et E
    rw [IntermediateField.finrank_fixedField_eq_card I₁, ← IsGalois.card_aut_eq_finrank K E,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hΓ_card] at hmul
    exact hmul)
  let EtK : IntermediateField K L := Et.map E.val
  let eqvEt : Et ≃ₐ[K] EtK := IntermediateField.equivMap Et E.val
  have _ : FiniteDimensional K EtK := Module.Finite.equiv eqvEt.toLinearEquiv
  have _ : Normal K EtK := Normal.of_algEquiv eqvEt
  have hEtK_le : EtK ≤ E := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hEtK_mem : ∀ y : E, (y : L) ∈ EtK ↔ ∀ σ ∈ I₁, σ y = y := fun y =>
    ⟨fun ⟨z, hz, hzy⟩ σ hσ => (Subtype.ext hzy : z = y) ▸ hz ⟨σ, hσ⟩,
     fun hy => ⟨y, fun ⟨σ, hσ⟩ => hy σ hσ, rfl⟩⟩
  have hEtK_dim : Module.finrank K EtK = M * d :=
    eqvEt.symm.toLinearEquiv.finrank_eq.trans hEt_dim
  have hinv_mem : ∀ (x : integralClosure R EtK) (u : Oˣ),
      (u : O) = intClosureIncl hEtK_le x → (((u⁻¹ : Oˣ) : O).1 : L) ∈ EtK :=
    fun x u hu => (hEtK_mem _).mpr fun σ hσ => by
      let yE : E := ⟨x.1.1, hEtK_le x.1.2⟩
      let wE : E := ((u⁻¹ : Oˣ) : O).1
      have h1 : σ yE = yE := (hEtK_mem yE).mp x.1.2 σ hσ
      have h3 : yE * wE = 1 := by
        have hmul : (u : O) * ((u⁻¹ : Oˣ) : O) = 1 := Units.mul_inv u
        rw [hu] at hmul; exact congrArg (fun z : O => z.1) hmul
      have h2 : yE * σ wE = 1 := by
        have hv := congrArg σ h3; rwa [map_mul, h1, map_one] at hv
      exact mul_left_cancel₀ (fun h0 => zero_ne_one (by rw [h0, zero_mul] at h3; exact h3))
        (h2.trans h3.symm)
  obtain ⟨ζ₀, π₁, hζ₀1, hπ₁_irr, hπ₁_eq⟩ :=
    tame_uniformizer hEtK_le hM_pos hd_pos hd_cop_p fκ hcardκ hinv_mem
      (fun z hz => let ⟨ζ, hζf, hζr⟩ := hfix_teich z hz; ⟨ζ, (hEtK_mem ζ.1).mpr hζf, hζr⟩)
      hEtK_dim
  exact ⟨EtK, inferInstance, inferInstance, eqvEt, ζ₀, π₁, fun _ => rfl, hEtK_dim,
    hζ₀1, hπ₁_irr, hπ₁_eq⟩

private lemma mk_higher_ram_filtration {Γ O : Type*} [Group Γ] [CommRing O] [IsLocalRing O]
    (actO : Γ → O →+* O) (hact_id : ∀ x, actO 1 x = x)
    (hact_mul : ∀ σ τ x, actO (σ * τ) x = actO σ (actO τ x))
    {ϖ : O} (hmO : IsLocalRing.maximalIdeal O = Ideal.span {ϖ}) :
    (∀ (σ : Γ) (r : ℕ) {x : O},
      x ∈ IsLocalRing.maximalIdeal O ^ r → actO σ x ∈ IsLocalRing.maximalIdeal O ^ r) ∧
    ∃ ramSub : ℕ → Subgroup Γ,
      (∀ r σ, σ ∈ ramSub r ↔ ∀ x : O, actO σ x - x ∈ IsLocalRing.maximalIdeal O ^ (r + 1)) ∧
      (∀ r, (ramSub r).Normal) ∧
      (∀ {r s : ℕ}, r ≤ s → ramSub s ≤ ramSub r) := by
  let mO := IsLocalRing.maximalIdeal O
  have hmem : ∀ (σ : Γ) {x : O}, x ∈ mO → actO σ x ∈ mO := fun σ {x} hx => by
    by_contra hnm
    obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hnm
    have h1 : x * actO σ⁻¹ ((u⁻¹ : Oˣ) : O) = 1 := by
      have hv : actO σ⁻¹ (actO σ x * ((u⁻¹ : Oˣ) : O)) = 1 := by
        rw [← hu, Units.mul_inv, map_one]
      rwa [map_mul, ← hact_mul, inv_mul_cancel, hact_id] at hv
    exact IsLocalRing.notMem_maximalIdeal.mpr (IsUnit.of_mul_eq_one _ h1) hx
  have hpow : ∀ (σ : Γ) (r : ℕ) {x : O}, x ∈ mO ^ r → actO σ x ∈ mO ^ r := fun σ r {x} hx => by
    change x ∈ IsLocalRing.maximalIdeal O ^ r at hx
    change actO σ x ∈ IsLocalRing.maximalIdeal O ^ r
    rw [hmO, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx ⊢
    obtain ⟨c, rfl⟩ := hx; rw [map_mul, map_pow]
    have hϖm : actO σ ϖ ∈ IsLocalRing.maximalIdeal O :=
      hmem σ (by change ϖ ∈ IsLocalRing.maximalIdeal O; rw [hmO]; exact Ideal.subset_span rfl)
    rw [hmO, Ideal.mem_span_singleton] at hϖm
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hϖm r) _
  let ramSub : ℕ → Subgroup Γ := fun r =>
    { carrier := {σ : Γ | ∀ x : O, actO σ x - x ∈ mO ^ (r + 1)}
      one_mem' := fun x => by rw [hact_id, sub_self]; exact Ideal.zero_mem _
      mul_mem' := fun {σ τ} hσ hτ x => by
        rw [show actO (σ * τ) x - x = actO σ (actO τ x - x) + (actO σ x - x) by
          rw [hact_mul, map_sub]; ring]
        exact Ideal.add_mem _ (hpow σ (r + 1) (hτ x)) (hσ x)
      inv_mem' := fun {σ} hσ x => by
        rw [show actO σ⁻¹ x - x = -(actO σ⁻¹ (actO σ x - x)) by
          rw [map_sub, ← hact_mul, inv_mul_cancel, hact_id]; ring]
        exact (mO ^ (r + 1)).neg_mem (hpow σ⁻¹ (r + 1) (hσ x)) }
  refine ⟨hpow, ramSub, fun _ _ => Iff.rfl, fun r => ⟨fun σ hσ τ x => ?_⟩,
    fun hrs _ hσ x => Ideal.pow_le_pow_right (Nat.succ_le_succ hrs) (hσ x)⟩
  rw [show actO (τ * σ * τ⁻¹) x - x = actO τ (actO σ (actO τ⁻¹ x) - actO τ⁻¹ x) by
    rw [hact_mul, hact_mul, map_sub, ← hact_mul τ τ⁻¹, mul_inv_cancel, hact_id]]
  exact hpow τ (r + 1) (hσ (actO τ⁻¹ x))

private lemma tame_subextension {k L : Type*} [Field k] [Fintype k] [Field L]
    [Algebra (PowerSeries k) L] [Algebra (LaurentSeries k) L]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) L]
    [Algebra.IsSeparable (LaurentSeries k) L]
    (E : IntermediateField (LaurentSeries k) L)
    [FiniteDimensional (LaurentSeries k) E] [Normal (LaurentSeries k) E] :
    let R := PowerSeries k
    let K := LaurentSeries k
    let q := Fintype.card k
    let n := q - 1
    let p := ringChar k
    ∃ (I₁ : Subgroup (E ≃ₐ[K] E)) (_ : I₁.Normal) (hI₁f : Fintype I₁),
      Nat.Coprime (@Fintype.card I₁ hI₁f) n ∧
      ∃ (M d : ℕ) (EtK : IntermediateField K L)
        (_ : FiniteDimensional K EtK) (_ : Normal K EtK)
        (eqv : IntermediateField.fixedField I₁ ≃ₐ[K] EtK)
        (ζ₀ π₁ : integralClosure R EtK),
        (∀ x : IntermediateField.fixedField I₁, (eqv x : L) = (x.1 : L)) ∧
        0 < M ∧ 0 < d ∧ Nat.Coprime d p ∧ Nat.Coprime q d ∧
        Module.finrank K EtK = M * d ∧
        ζ₀ ^ (q ^ M - 1) = 1 ∧ Irreducible π₁ ∧
        ζ₀ * π₁ ^ d = algebraMap R (integralClosure R EtK) PowerSeries.X := by
  intro R K _ _ _
  set q := Fintype.card k
  set n := q - 1
  let p := ringChar k
  have hp : p.Prime := CharP.char_is_prime k p
  have hq_gt : 1 < q := Fintype.one_lt_card
  have _ : CharP k p := ringChar.charP k
  let Γ := E ≃ₐ[K] E
  have _ : IsGalois K E := IsGalois.mk
  let O := integralClosure R E
  have _ : IsDiscreteValuationRing O := (intClosure_isDVR (k := k) (E := E)).1
  have _ : HenselianLocalRing O := (intClosure_isDVR (k := k) (E := E)).2.2
  let _ : Algebra k O := ((algebraMap R O).comp PowerSeries.C).toAlgebra
  let mO := IsLocalRing.maximalIdeal O
  let κ := IsLocalRing.ResidueField O
  obtain ⟨_, M, _, hM_pos, _, hfdκ, _, hM_def⟩ := intClosure_ram_inertia (k := k) (E := E)
  have _ : FiniteDimensional k κ := hfdκ
  have _ : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  let _ : Fintype κ := Module.fintypeOfFintype (Module.Free.chooseBasis k κ)
  obtain ⟨hcardκ, hteich_ex, hteich_uniq⟩ := teichmuller_lift (k := k) (O := O)
  rw [hM_def] at hcardκ hteich_ex hteich_uniq
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hmO_span : mO = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  let actO : Γ → O →+* O := fun σ =>
    { toFun := fun x => ⟨σ x.1, x.2.map (σ.toAlgHom.restrictScalars R)⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun x y => Subtype.ext (map_mul σ x.1 y.1)
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun x y => Subtype.ext (map_add σ x.1 y.1) }
  have hact_id : ∀ x, actO 1 x = x := fun x => Subtype.ext rfl
  have hact_mul : ∀ σ τ x, actO (σ * τ) x = actO σ (actO τ x) := fun _ _ _ => Subtype.ext rfl
  obtain ⟨hact_pow, ramSub, hram_mem, hram_norm, hram_anti⟩ :=
    mk_higher_ram_filtration actO hact_id hact_mul hmO_span
  have hact_mem : ∀ (σ : Γ) {x : O}, x ∈ mO → actO σ x ∈ mO := fun σ {_} hx => by
    simpa only [pow_one] using hact_pow σ 1 (by rwa [pow_one])
  have hI₀_m : ∀ σ ∈ ramSub 0, ∀ x : O, actO σ x - x ∈ mO := fun σ hσ x => by
    simpa only [zero_add, pow_one] using (hram_mem 0 σ).mp hσ x
  let I₀ := ramSub 0
  let I₁ := ramSub 1
  have _ : I₀.Normal := hram_norm 0
  have _ : I₁.Normal := hram_norm 1
  let _ : DecidableEq Γ := Classical.decEq Γ
  let _ : ∀ r, DecidablePred (· ∈ ramSub r) := fun _ => Classical.decPred _
  let _ : ∀ r, Fintype (ramSub r) := fun _ => Subtype.fintype _
  let _ : DecidablePred (· ∈ I₀) := Classical.decPred _
  let _ : DecidablePred (· ∈ I₁) := Classical.decPred _
  let _ : Fintype I₀ := Subtype.fintype _
  let _ : Fintype I₁ := Subtype.fintype _
  have hteich_fix : ∀ σ ∈ I₀, ∀ ζ : O, ζ ^ (q ^ M - 1) = 1 → actO σ ζ = ζ :=
    fun σ hσ ζ hζ =>
      hteich_uniq (actO σ ζ) ζ (by rw [← map_pow, hζ, map_one]) hζ
        (sub_eq_zero.mp ((IsLocalRing.residue_eq_zero_iff _).mpr (hI₀_m σ hσ ζ)))
  have hram_iff : ∀ r : ℕ, ∀ σ ∈ I₀, σ ∈ ramSub r ↔ actO σ ϖ - ϖ ∈ mO ^ (r + 1) :=
    higher_ram_iff_uniformizer actO hmO_span hteich_ex ramSub hram_mem hteich_fix
  obtain ⟨R₀, hR₀_bot⟩ := higher_ram_eventually_bot actO (fun _ _ => rfl) ramSub
    hram_mem (fun hrs => hram_anti hrs)
  have hI₁_p : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Fintype.card I₁ → ℓ = p :=
    higher_ram_p_group hp actO hact_id hact_mul hϖ hmO_span ramSub
      hram_mem hram_iff (fun hrs => hram_anti hrs) hR₀_bot inferInstance
  have hcop_I₁_n : Nat.Coprime (Fintype.card I₁) n :=
    Nat.coprime_of_dvd' fun ℓ hℓ h1 h2 => by
      have hℓp : ℓ = p := hI₁_p ℓ hℓ h1
      subst hℓp
      obtain ⟨r, hqr⟩ := FiniteField.card k p
      have hpq : p ∣ q := by change p ∣ Fintype.card k; rw [hqr.2]; exact dvd_pow_self p r.ne_zero
      rw [show q = n + 1 by omega] at hpq
      exact (Nat.dvd_add_right h2).mp hpq
  obtain ⟨d, hd_pos, hd_dvd, hI₀_card⟩ :=
    tame_inertia_quot_dvd actO hact_id hact_mul (fun σ r {_} hx => hact_pow σ r hx) hϖ hmO_span
      I₀ I₁ (hram_anti (by omega)) hI₀_m (hram_iff 1)
      inferInstance inferInstance inferInstance hcardκ
  have hd_cop_p : Nat.Coprime d p := by
    refine ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun hpd => ?_).symm
    have hp1 : p ∣ q ^ M - 1 := dvd_trans hpd hd_dvd
    have hpq : p ∣ q ^ M := by
      obtain ⟨r, hqr⟩ := FiniteField.card k p
      change p ∣ Fintype.card k ^ M; rw [hqr.2, ← pow_mul]
      exact dvd_pow_self p (Nat.mul_ne_zero r.ne_zero hM_pos.ne')
    have hqM_pos : 1 ≤ q ^ M := Nat.one_le_pow M q (by omega)
    have : p ∣ 1 := by
      have : q ^ M = (q ^ M - 1) + 1 := by omega
      rw [this] at hpq; exact (Nat.dvd_add_right hp1).mp hpq
    exact hp.not_dvd_one this
  have hcop_qd : Nat.Coprime q d := by
    obtain ⟨r, hqr⟩ := FiniteField.card k p
    change (Fintype.card k).Coprime d; rw [hqr.2]; exact (hd_cop_p.symm).pow_left r

  obtain ⟨resAut, hres_app, hres_ker⟩ := mk_residue_aut_hom actO hact_id hact_mul
    (fun σ {_} hx => hact_mem σ hx)
    (fun σ a => Subtype.ext (by
      change σ (algebraMap R E (PowerSeries.C a)) = algebraMap R E (PowerSeries.C a)
      rw [IsScalarTower.algebraMap_apply R K E, AlgEquiv.commutes]))
    I₀ (fun σ => by simpa only [zero_add, pow_one] using hram_mem 0 σ)
  have hΓ_I₀_card : Fintype.card (Γ ⧸ I₀) = M :=
    frob_aut_quot_card O.val.toRingHom Subtype.val_injective
      (fun a => by
        change algebraMap R E (PowerSeries.C a) = algebraMap K E (algebraMap k K a)
        rw [IsScalarTower.algebraMap_apply R K E]; rfl)
      actO (fun _ _ => rfl) resAut hres_app I₀ hres_ker hM_def
  have hΓ_card : Fintype.card Γ = M * d * Fintype.card I₁ := by
    have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup I₀
    simp only [Nat.card_eq_fintype_card] at hc
    rw [hc, hΓ_I₀_card, hI₀_card, mul_assoc]
  obtain ⟨EtK, hEtKfd, hEtKn, eqvEt, ζ₀, π₁, heqv_val, hEtK_dim, hζ₀1, hπ₁_irr, hπ₁_eq⟩ :=
    tame_subext_fixed_field E I₁ inferInstance hM_pos hd_pos hd_cop_p hΓ_card inferInstance hcardκ
      fun z hz => let ⟨ζ, hζ1, hζr⟩ := hteich_ex z hz
        ⟨ζ, fun σ hσ => congrArg Subtype.val (hteich_fix σ (hram_anti (by omega) hσ) ζ hζ1), hζr⟩
  exact ⟨I₁, inferInstance, inferInstance, hcop_I₁_n, M, d, EtK, hEtKfd, hEtKn,
    eqvEt, ζ₀, π₁, heqv_val, hM_pos, hd_pos, hd_cop_p, hcop_qd, hEtK_dim, hζ₀1, hπ₁_irr, hπ₁_eq⟩

private lemma const_subfield_ksep {k Ksep : Type*} [Field k] [Fintype k] [Field Ksep]
    [Algebra (LaurentSeries k) Ksep] [IsSepClosed Ksep] {L : ℕ} (hL : 0 < L) :
    let q := Fintype.card k
    let K := LaurentSeries k
    ∃ (F : Subfield Ksep) (hfin : Fintype F),
      (∀ x : Ksep, x ∈ F ↔ x ^ (q ^ L) = x) ∧
      @Fintype.card F hfin = q ^ L ∧
      (∀ a : k, algebraMap K Ksep (algebraMap k K a) ∈ F) := by
  intro _ K
  set q := Fintype.card k
  let p := ringChar k
  have hp : p.Prime := CharP.char_is_prime k p
  have _ : CharP k p := ringChar.charP k
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have _ : CharP Ksep p := charP_of_injective_algebraMap (algebraMap K Ksep).injective p
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hqL_gt : 1 < q ^ L := one_lt_pow₀ hq_gt hL.ne'
  obtain ⟨rk, hqr⟩ := FiniteField.card k p
  have hfrob : ∀ x y : Ksep, (x + y) ^ (q ^ L) = x ^ (q ^ L) + y ^ (q ^ L) := fun x y => by
    change (x + y) ^ (Fintype.card k ^ L) = x ^ (Fintype.card k ^ L) + y ^ (Fintype.card k ^ L)
    rw [hqr.2, ← pow_mul]; have _ : Fact p.Prime := ⟨hp⟩; exact add_pow_char_pow x y p _
  let F : Subfield Ksep :=
    { carrier := {x : Ksep | x ^ (q ^ L) = x}
      mul_mem' := fun {x y} hx hy => by change (x * y) ^ _ = _; rw [mul_pow, hx, hy]
      one_mem' := one_pow _
      add_mem' := fun {x y} hx hy => by change (x + y) ^ _ = _; rw [hfrob, hx, hy]
      zero_mem' := zero_pow (by positivity)
      neg_mem' := fun {x} hx => by
        change (-x) ^ (q ^ L) = -x
        rcases eq_or_ne p 2 with hp2 | hp2
        · have : (-x) = x := by
            have _ : CharP Ksep 2 := hp2 ▸ ‹CharP Ksep p›
            exact CharTwo.neg_eq x
          rw [this, hx]
        · have hodd : Odd (q ^ L) := by
            change Odd (Fintype.card k ^ L); rw [hqr.2, ← pow_mul]
            exact (hp.odd_of_ne_two hp2).pow
          rw [hodd.neg_pow, hx]
      inv_mem' := fun {x} hx => by change x⁻¹ ^ _ = _; rw [inv_pow, hx] }
  let poly : Ksep[X] := Polynomial.X ^ (q ^ L) - Polynomial.X
  have hpoly_ne : poly ≠ 0 := (Polynomial.monic_X_pow_sub (by
    rw [Polynomial.degree_X]; exact WithBot.coe_lt_coe.mpr hqL_gt)).ne_zero
  have hderiv : poly.derivative = -1 := by
    have hqz : ((q ^ L : ℕ) : Ksep) = 0 := by
      change ((Fintype.card k ^ L : ℕ) : Ksep) = 0
      rw [hqr.2, ← pow_mul, Nat.cast_pow, CharP.cast_eq_zero,
        zero_pow (Nat.mul_ne_zero rk.ne_zero hL.ne')]
    simp [poly, Polynomial.derivative_X_pow, hqz]
  have hsep : poly.Separable := by
    refine ⟨0, -1, ?_⟩
    rw [hderiv]; ring
  have hsp : poly.Splits := IsSepClosed.splits_of_separable poly hsep
  let _ : DecidableEq Ksep := Classical.decEq Ksep
  let S : Finset Ksep := poly.roots.toFinset
  have hS_mem : ∀ x : Ksep, x ∈ S ↔ x ^ (q ^ L) = x := fun x => by
    simp [S, Polynomial.mem_roots hpoly_ne, poly, sub_eq_zero]
  have hnd : poly.roots.Nodup := Polynomial.nodup_roots hsep
  have hS_card : S.card = q ^ L := by
    rw [Multiset.toFinset_card_of_nodup hnd, ← Polynomial.Splits.natDegree_eq_card_roots hsp,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; exact hqL_gt),
      Polynomial.natDegree_X_pow]
  let eqvSF : S ≃ F :=
    { toFun := fun x => ⟨x.1, (hS_mem x.1).mp x.2⟩
      invFun := fun y => ⟨y.1, (hS_mem y.1).mpr y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let hfin : Fintype F := Fintype.ofEquiv S eqvSF
  have hcardF : @Fintype.card F hfin = q ^ L := by
    convert (Fintype.card_congr eqvSF.symm).trans (Fintype.card_coe S) |>.trans hS_card
  have hk_mem : ∀ a : k, algebraMap K Ksep (algebraMap k K a) ∈ F := fun a => by
    change (algebraMap K Ksep (algebraMap k K a)) ^ (q ^ L) = algebraMap K Ksep (algebraMap k K a)
    rw [← map_pow, ← map_pow]
    congr 2
    have hpow : ∀ m : ℕ, a ^ (q ^ m) = a := fun m => by
      induction m with
      | zero => simp
      | succ t ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]
    exact hpow L
  exact ⟨F, hfin, fun _ => Iff.rfl, hcardF, hk_mem⟩

private lemma sep_X_pow_sub_C {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    (hmc : (m : F) ≠ 0) {c : F} (hc : c ≠ 0) :
    (Polynomial.X ^ m - Polynomial.C c : F[X]).Separable := by
  let P : F[X] := Polynomial.X ^ m - Polynomial.C c
  have hder : P.derivative = Polynomial.C (m : F) * Polynomial.X ^ (m - 1) := by
    simp [P, Polynomial.derivative_X_pow]
  refine ⟨-Polynomial.C c⁻¹, Polynomial.C ((c * (m : F))⁻¹) * Polynomial.X, ?_⟩
  rw [hder]
  have hXm : Polynomial.X * Polynomial.X ^ (m - 1) = (Polynomial.X ^ m : F[X]) := by
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  have h1 : -Polynomial.C c⁻¹ * (Polynomial.X ^ m - Polynomial.C c) =
      Polynomial.C (c⁻¹ * c) - Polynomial.C c⁻¹ * Polynomial.X ^ m := by
    rw [mul_sub, neg_mul, neg_mul, sub_neg_eq_add, ← Polynomial.C_mul, add_comm, sub_eq_add_neg]
  have h2 : Polynomial.C (c * (m : F))⁻¹ * Polynomial.X *
        (Polynomial.C (m : F) * Polynomial.X ^ (m - 1)) =
      Polynomial.C ((c * (m : F))⁻¹ * (m : F)) * Polynomial.X ^ m := by
    calc Polynomial.C (c * (m : F))⁻¹ * Polynomial.X *
          (Polynomial.C (m : F) * Polynomial.X ^ (m - 1))
        = (Polynomial.C (c * (m : F))⁻¹ * Polynomial.C (m : F)) *
            (Polynomial.X * Polynomial.X ^ (m - 1)) := by ring
      _ = Polynomial.C ((c * (m : F))⁻¹ * (m : F)) * Polynomial.X ^ m := by
          rw [← Polynomial.C_mul, hXm]
  have hcm : (c * (m : F))⁻¹ * (m : F) = c⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hmc, mul_one]
  rw [h1, h2, hcm, inv_mul_cancel₀ hc, map_one, sub_add_cancel]

private lemma normal_of_const_kummer {k Ksep : Type*} [Field k] [Fintype k] [Field Ksep]
    [Algebra (LaurentSeries k) Ksep] [IsSepClosed Ksep]
    {L m : ℕ} (hL : 0 < L) (hm : 0 < m)
    {F : IntermediateField (LaurentSeries k) (Ksep)}
    [FiniteDimensional (LaurentSeries k) F]
    (hconst : ∀ r : Ksep, r ^ (Fintype.card k ^ L) = r → r ∈ F)
    {ζ π : Ksep} (hζF : ζ ∈ F) (hπF : π ∈ F)
    (hζ_ord : ∀ t : ℕ, ζ ^ t = 1 ↔ m ∣ t)
    (hπ_pow : π ^ m =
      algebraMap (LaurentSeries k) (Ksep)
        (algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X))
    (hgen : F ≤ IntermediateField.adjoin (LaurentSeries k)
      ({r : Ksep | r ^ (Fintype.card k ^ L) = r} ∪ {π})) :
    Normal (LaurentSeries k) F := by
  let K := LaurentSeries k
  set q := Fintype.card k
  let p := ringChar k
  have _ : CharP k p := ringChar.charP k
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have _ : CharP Ksep p := charP_of_injective_algebraMap (algebraMap K Ksep).injective p
  have hqL_gt : 1 < q ^ L := one_lt_pow₀ Fintype.one_lt_card hL.ne'
  let XK : K := algebraMap (PowerSeries k) K PowerSeries.X
  have hXK_ne : XK ≠ 0 := fun h =>
    PowerSeries.X_ne_zero ((IsFractionRing.injective (PowerSeries k) K) (h.trans (map_zero _).symm))
  let XKsep : Ksep := algebraMap K Ksep XK
  have hπ_ne : π ≠ 0 := fun h0 =>
    ((map_ne_zero_iff _ (algebraMap K Ksep).injective).mpr hXK_ne)
      (by rw [← hπ_pow, h0, zero_pow hm.ne'])
  have hζ_m : ζ ^ m = 1 := (hζ_ord m).mpr dvd_rfl
  let P₁ : K[X] := Polynomial.X ^ (q ^ L) - Polynomial.X
  let P₂ : K[X] := Polynomial.X ^ m - Polynomial.C XK
  have hP₁m : P₁.Monic := Polynomial.monic_X_pow_sub
    (by rw [Polynomial.degree_X]; exact WithBot.coe_lt_coe.mpr hqL_gt)
  have hP₂m : P₂.Monic := Polynomial.monic_X_pow_sub_C XK hm.ne'
  have hsp1 : (P₁.map (algebraMap K F)).Splits := by
    have hsp_sep : (Polynomial.X ^ (q ^ L) - Polynomial.X : Ksep[X]).Splits := by
      refine IsSepClosed.splits_of_separable _ ⟨0, -1, ?_⟩
      obtain ⟨rk, hqr⟩ := FiniteField.card k p
      have hqz : ((q ^ L : ℕ) : Ksep) = 0 := by
        change ((Fintype.card k ^ L : ℕ) : Ksep) = 0
        rw [hqr.2, ← pow_mul, Nat.cast_pow, CharP.cast_eq_zero,
          zero_pow (Nat.mul_ne_zero rk.ne_zero hL.ne')]
      simp [Polynomial.derivative_X_pow, hqz]
    obtain ⟨s, hs⟩ := Polynomial.splits_iff_exists_multiset.mp hsp_sep
    have hs_in : ∀ r ∈ s, r ∈ F := fun r hr => by
      have hroot : r ^ (q ^ L) - r = 0 := by
        have hv := congrArg (Polynomial.eval r) hs
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
          Multiset.map_map, Function.comp_apply] at hv
        rw [hv, Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r, hr, sub_self r⟩), mul_zero]
      exact hconst r (sub_eq_zero.mp hroot)
    refine Polynomial.splits_iff_exists_multiset.mpr ⟨s.pmap (fun r hr => (⟨r, hr⟩ : F)) hs_in, ?_⟩
    rw [(hP₁m.map (algebraMap K F)).leadingCoeff, map_one, one_mul]
    have hlc' : (Polynomial.X ^ (q ^ L) - Polynomial.X : Ksep[X]).leadingCoeff = 1 :=
      (Polynomial.monic_X_pow_sub
        (by rw [Polynomial.degree_X]; exact WithBot.coe_lt_coe.mpr hqL_gt)).leadingCoeff
    rw [hlc', map_one, one_mul] at hs
    apply Polynomial.map_injective (algebraMap F Ksep) (algebraMap F Ksep).injective
    simp only [P₁, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_multiset_prod, Polynomial.map_C, Multiset.map_map, Function.comp_apply]
    rw [hs]
    have hpm : Multiset.map (algebraMap F Ksep)
        (Multiset.pmap (fun r hr => (⟨r, hr⟩ : F)) s hs_in) = s := by
      rw [Multiset.map_pmap]
      exact (Multiset.pmap_eq_map (fun r => r ∈ F) (fun r : Ksep => r) s hs_in).trans
        (Multiset.map_id' s)
    conv_lhs => rw [← hpm, Multiset.map_map]
    rfl
  have hsp2 : (P₂.map (algebraMap K F)).Splits := by
    let rootsF : Multiset F := (Finset.range m).val.map fun i =>
      ⟨ζ ^ i * π, F.mul_mem (pow_mem hζF i) hπF⟩
    refine Polynomial.splits_iff_exists_multiset.mpr ⟨rootsF, ?_⟩
    rw [(hP₂m.map (algebraMap K F)).leadingCoeff, map_one, one_mul]
    apply Polynomial.map_injective (algebraMap F Ksep) (algebraMap F Ksep).injective
    simp only [P₂, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      ← IsScalarTower.algebraMap_apply K F Ksep, Polynomial.map_multiset_prod,
      Multiset.map_map, Function.comp_apply, rootsF]
    let _ : DecidableEq Ksep := Classical.decEq Ksep
    let Sm : Finset Ksep := (Finset.range m).image fun i => ζ ^ i * π
    have hinj_m : Set.InjOn (fun i => ζ ^ i * π) (Finset.range m) := by
      intro i hi j hj hij
      have he := mul_right_cancel₀ hπ_ne hij
      simp only [Finset.mem_coe, Finset.mem_range] at hi hj
      wlog hle : i ≤ j generalizing i j
      · exact (this hij.symm he.symm hj hi (by omega)).symm
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      have h1 : ζ ^ (j - i) = 1 := by
        have hne : ζ ^ i ≠ 0 := pow_ne_zero i fun h0 =>
          zero_ne_one (by rw [h0, zero_pow hm.ne'] at hζ_m; exact hζ_m)
        apply mul_left_cancel₀ hne
        rw [← pow_add, show i + (j - i) = j by omega, mul_one, he]
      exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((hζ_ord _).mp h1)).elim
    have hdvd : (∏ x ∈ Sm, (Polynomial.X - Polynomial.C x)) ∣
        (Polynomial.X ^ m - Polynomial.C XKsep) :=
      Finset.prod_dvd_of_coprime (fun x _ y _ hxy =>
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 (x - y) (sub_ne_zero.mpr hxy)))
        fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, mul_pow,
            ← pow_mul, mul_comm i, pow_mul, hζ_m, one_pow, one_mul, hπ_pow, sub_self]
    obtain ⟨Q, hQ⟩ := hdvd
    have hmL : (∏ x ∈ Sm, (Polynomial.X - Polynomial.C x)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x
    have hQm : Q.Monic := Polynomial.Monic.of_mul_monic_left hmL
      (hQ ▸ Polynomial.monic_X_pow_sub_C XKsep hm.ne')
    have hdL : (∏ x ∈ Sm, (Polynomial.X - Polynomial.C x)).natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x]
      simp [Sm, Finset.card_image_of_injOn hinj_m]
    have hQd : Q.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hQ
      rw [hmL.natDegree_mul hQm, hdL, Polynomial.natDegree_X_pow_sub_C] at this; omega
    rw [Polynomial.eq_one_of_monic_natDegree_zero hQm hQd, mul_one] at hQ
    rw [hQ, Finset.prod_image hinj_m]; rfl
  let P : K[X] := P₁ * P₂
  have hPne : P ≠ 0 := mul_ne_zero hP₁m.ne_zero hP₂m.ne_zero
  have hsp : (P.map (algebraMap K F)).Splits := by
    rw [Polynomial.map_mul]; exact Polynomial.Splits.mul hsp1 hsp2
  have hadj : Algebra.adjoin K (P.rootSet F : Set F) = ⊤ := by
    have hsub : F ≤ (IntermediateField.adjoin K (P.rootSet F : Set F)).map F.val := by
      refine hgen.trans ?_
      rw [IntermediateField.adjoin_le_iff]
      rintro z (hz | hzeq)
      · refine ⟨⟨z, hconst z hz⟩, IntermediateField.subset_adjoin K _ ?_, rfl⟩
        rw [Polynomial.mem_rootSet_of_ne hPne, Polynomial.aeval_mul]
        exact mul_eq_zero_of_left
          (by simp only [P₁, map_sub, map_pow, Polynomial.aeval_X]
              exact Subtype.ext (sub_eq_zero.mpr hz)) _
      · rw [Set.mem_singleton_iff.mp hzeq]
        refine ⟨⟨π, hπF⟩, IntermediateField.subset_adjoin K _ ?_, rfl⟩
        rw [Polynomial.mem_rootSet_of_ne hPne, Polynomial.aeval_mul]
        refine mul_eq_zero_of_right _ ?_
        simp only [P₂, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        exact Subtype.ext (sub_eq_zero.mpr hπ_pow)
    have hle : IntermediateField.adjoin K (P.rootSet F : Set F) ≤
        (Algebra.adjoin K (P.rootSet F : Set F)).toIntermediateField
          (fun z hz => by
            by_cases hz0 : z = 0
            · rw [hz0, inv_zero]; exact zero_mem _
            · have hzI : IsIntegral K z := Algebra.IsIntegral.isIntegral z
              let Mz := minpoly K z
              have hc0 : Mz.coeff 0 ≠ 0 := fun h0 => by
                obtain ⟨R, hR⟩ := Polynomial.X_dvd_iff.mpr h0
                rcases (minpoly.irreducible hzI).isUnit_or_isUnit hR with hu | hu
                · exact Polynomial.not_isUnit_X hu
                · have h1 : Mz.natDegree = 1 := by
                    rw [hR, Polynomial.natDegree_mul Polynomial.X_ne_zero hu.ne_zero,
                      Polynomial.natDegree_X, Polynomial.natDegree_eq_zero_of_isUnit hu]
                  have hlc : Mz.coeff 1 = 1 := by rw [← h1]; exact (minpoly.monic hzI).leadingCoeff
                  have ha := minpoly.aeval K z
                  rw [Polynomial.aeval_eq_sum_range, h1, Finset.sum_range_succ, Finset.range_one,
                    Finset.sum_singleton, pow_zero, pow_one, h0, hlc, zero_smul, one_smul,
                    zero_add] at ha
                  exact hz0 ha
              have ha := minpoly.aeval K z
              rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ', pow_zero, add_comm] at ha
              have hmul : ∀ t : ℕ, z ^ (t + 1) * z⁻¹ = z ^ t := fun t => by
                rw [pow_succ, mul_inv_cancel_right₀ hz0]
              have heq := congrArg (· * z⁻¹) (eq_neg_of_add_eq_zero_right ha)
              simp only [Finset.sum_mul, smul_mul_assoc, hmul, one_mul, neg_mul] at heq
              have hinv : z⁻¹ = (Mz.coeff 0)⁻¹ •
                  (-(∑ i ∈ Finset.range Mz.natDegree, Mz.coeff (i + 1) • z ^ i)) := by
                have h1 : Mz.coeff 0 • z⁻¹ =
                    -(∑ i ∈ Finset.range Mz.natDegree, Mz.coeff (i + 1) • z ^ i) :=
                  neg_eq_iff_eq_neg.mp heq.symm
                rw [← h1, smul_smul, inv_mul_cancel₀ hc0, one_smul]
              rw [hinv]
              exact Subalgebra.smul_mem _
                (neg_mem (sum_mem fun i _ => Subalgebra.smul_mem _ (pow_mem hz i) _)) _) := by
      rw [IntermediateField.adjoin_le_iff]; exact Algebra.subset_adjoin
    rw [eq_top_iff]; intro y _
    obtain ⟨y', hy', hyeq⟩ := hsub y.2
    have : y' = y := Subtype.ext hyeq
    exact hle (this ▸ hy')
  have _ : Polynomial.IsSplittingField K F P := ⟨hsp, hadj⟩
  exact Normal.of_isSplittingField P

private lemma finDim_of_le {K L : Type*} [Field K] [Field L] [Algebra K L]
    {E₁ E₂ : IntermediateField K L} (h : E₁ ≤ E₂) [FiniteDimensional K E₂] :
    FiniteDimensional K E₁ :=
  Module.Finite.equiv
    { toFun := fun x : LinearMap.range (IntermediateField.inclusion h).toLinearMap =>
        ⟨x.1.1, by obtain ⟨y, hy⟩ := x.2; rw [← hy]; exact y.2⟩
      invFun := fun y => ⟨⟨y.1, h y.2⟩, y, rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun y => Subtype.ext rfl }

private noncomputable def restrictAutOfLeFun {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {E₁ E₂ : IntermediateField K L} (_ : E₁ ≤ E₂) [Normal K E₁] [Normal K E₂]
    (σ : E₂ ≃ₐ[K] E₂) : E₁ ≃ₐ[K] E₁ :=
  AlgEquiv.restrictNormalHom E₁ (AlgEquiv.restrictNormalHom_surjective L σ).choose

private lemma restrictAutOfLeFun_val {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {E₁ E₂ : IntermediateField K L} (h : E₁ ≤ E₂) [Normal K E₁] [Normal K E₂]
    (σ : E₂ ≃ₐ[K] E₂) (x : E₁) :
    (restrictAutOfLeFun h σ x).1 = (σ ⟨x.1, h x.2⟩).1 := by
  set τ := (AlgEquiv.restrictNormalHom_surjective L σ).choose
  have hτ : AlgEquiv.restrictNormalHom E₂ τ = σ :=
    (AlgEquiv.restrictNormalHom_surjective L σ).choose_spec
  exact ((AlgEquiv.restrictNormal_commutes τ E₁ x).trans
    (AlgEquiv.restrictNormal_commutes τ E₂ ⟨x.1, h x.2⟩).symm).trans
    (congrArg (fun g : E₂ ≃ₐ[K] E₂ => (g ⟨x.1, h x.2⟩).1) hτ)

private lemma restrictAutOfLeFun_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {E₁ E₂ : IntermediateField K L} (h : E₁ ≤ E₂) [Normal K E₁] [Normal K E₂] :
    restrictAutOfLeFun h 1 = 1 :=
  AlgEquiv.ext fun x => Subtype.ext (restrictAutOfLeFun_val h 1 x)

private lemma restrictAutOfLeFun_mul {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {E₁ E₂ : IntermediateField K L} (h : E₁ ≤ E₂) [Normal K E₁] [Normal K E₂]
    (σ₁ σ₂ : E₂ ≃ₐ[K] E₂) :
    restrictAutOfLeFun h (σ₁ * σ₂) = restrictAutOfLeFun h σ₁ * restrictAutOfLeFun h σ₂ :=
  AlgEquiv.ext fun x => Subtype.ext ((restrictAutOfLeFun_val h (σ₁ * σ₂) x).trans
    ((restrictAutOfLeFun_val h σ₁ (restrictAutOfLeFun h σ₂ x)).trans
      (congrArg (fun z : E₂ => (σ₁ z).1)
        (Subtype.ext (restrictAutOfLeFun_val h σ₂ x)))).symm)

private noncomputable def restrictAutOfLe {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {E₁ E₂ : IntermediateField K L} (h : E₁ ≤ E₂) [Normal K E₁] [Normal K E₂] :
    (E₂ ≃ₐ[K] E₂) →* (E₁ ≃ₐ[K] E₁) where
  toFun := restrictAutOfLeFun h
  map_one' := restrictAutOfLeFun_one h
  map_mul' := restrictAutOfLeFun_mul h

private lemma restrictAutOfLe_apply_val {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {E₁ E₂ : IntermediateField K L} (h : E₁ ≤ E₂) [Normal K E₁] [Normal K E₂]
    (σ : E₂ ≃ₐ[K] E₂) (x : E₁) :
    (restrictAutOfLe h σ x).1 = (σ ⟨x.1, h x.2⟩).1 := by
  exact restrictAutOfLeFun_val h σ x

private lemma restrictAutOfLe_comp {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {E₁ E₂ : IntermediateField K L} (h : E₁ ≤ E₂) [Normal K E₁] [Normal K E₂]
    (τ : L ≃ₐ[K] L) :
    restrictAutOfLe h (AlgEquiv.restrictNormalHom E₂ τ) = AlgEquiv.restrictNormalHom E₁ τ := by
  ext x
  rw [restrictAutOfLe_apply_val]
  have c1 := AlgEquiv.restrictNormal_commutes τ E₂ ⟨x.1, h x.2⟩
  have c2 := AlgEquiv.restrictNormal_commutes τ E₁ x
  exact c1.trans c2.symm

private lemma dvr_ram_eq_of_unit_pow {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {x ζ π : O} {d e : ℕ}
    (hζ : IsUnit ζ) (hπ : Irreducible π) (hx : ζ * π ^ d = x)
    (he : ∃ u : Oˣ, x = (u : O) * π ^ e) : e = d := by
  obtain ⟨uζ, huζ⟩ := hζ
  obtain ⟨ux, hux⟩ := he
  rw [← hx, ← huζ] at hux
  have hav := congrArg (IsDiscreteValuationRing.addVal O) hux
  rw [IsDiscreteValuationRing.addVal_def _ uζ hπ d rfl,
    IsDiscreteValuationRing.addVal_def _ ux hπ e rfl] at hav
  exact_mod_cast hav.symm

private lemma dvr_ram_le_of_incl {O' O : Type*} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (incl : O' →+* O) (hinj : ∀ z : O', incl z = 0 → z = 0)
    {x' ϖ' π' : O'} {x ζ π : O} {d e' : ℕ}
    (hϖ' : Irreducible ϖ') (hπ'0 : π' ≠ 0) (hπ_map : incl π' = π)
    (hx_map : incl x' = x) (hζ : IsUnit ζ) (hπ : Irreducible π)
    (hx : ζ * π ^ d = x) (hx' : ∃ u : O'ˣ, x' = (u : O') * ϖ' ^ e') :
    d ≤ e' ∧ (∀ z ∈ IsLocalRing.maximalIdeal O', incl z ∈ IsLocalRing.maximalIdeal O) := by
  have hϖ'0 : incl ϖ' ≠ 0 := fun h0 => hϖ'.ne_zero (hinj ϖ' h0)
  obtain ⟨kϖ, uϖ, hkϖ⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hϖ'0 hπ
  obtain ⟨kπ, uπ, hkπ⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hπ'0 hϖ'
  have hkϖ1 : kϖ = 1 := by
    obtain ⟨u1, hu1⟩ : IsUnit (incl (uπ : O') * (uϖ : O) ^ kπ) :=
      (uπ.isUnit.map incl).mul (uϖ.isUnit.pow kπ)
    have hm : π = (u1 : O) * π ^ (kϖ * kπ) := by
      have h0 := congrArg incl hkπ
      rwa [hπ_map, map_mul, map_pow, hkϖ, mul_pow, ← pow_mul, ← mul_assoc, ← hu1] at h0
    exact Nat.eq_one_of_mul_eq_one_right
      (dvr_ram_eq_of_unit_pow isUnit_one hπ (by rw [one_mul, pow_one]) ⟨u1, hm⟩)
  have hkϖ_pos : 0 < kϖ := by omega
  refine ⟨?_, fun z hz => ?_⟩
  · obtain ⟨ux', hux'⟩ := hx'
    obtain ⟨uR, huR⟩ : IsUnit (incl (ux' : O') * (uϖ : O) ^ e') :=
      (ux'.isUnit.map incl).mul (uϖ.isUnit.pow e')
    have hmap : x = (uR : O) * π ^ (kϖ * e') := by
      have hm := congrArg incl hux'
      rwa [hx_map, map_mul, map_pow, hkϖ, mul_pow, ← pow_mul, ← mul_assoc, ← huR] at hm
    have hdeq : kϖ * e' = d := dvr_ram_eq_of_unit_pow hζ hπ hx ⟨uR, hmap⟩
    rw [← hdeq, hkϖ1, one_mul]
  · rw [hϖ'.maximalIdeal_eq, Ideal.mem_span_singleton] at hz
    obtain ⟨c, rfl⟩ := hz
    rw [map_mul, hkϖ, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self π hkϖ_pos.ne') _) _

private lemma tame_le_const_kummer {k Ksep : Type*} [Field k] [Fintype k] [Field Ksep]
    [Algebra (PowerSeries k) Ksep] [Algebra (LaurentSeries k) Ksep]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) Ksep]
    [Algebra.IsSeparable (LaurentSeries k) Ksep]
    (Et F₀ : IntermediateField (LaurentSeries k) Ksep)
    [FiniteDimensional (LaurentSeries k) Et] [FiniteDimensional (LaurentSeries k) F₀]
    {M d M' : ℕ} (hM : 0 < M) (hd : 0 < d)
    (hqM_dvd : Fintype.card k ^ M - 1 ∣ Fintype.card k ^ M' - 1)
    (hEt_dim : Module.finrank (LaurentSeries k) Et = M * d)
    (ζ₀ π₁ : integralClosure (PowerSeries k) Et)
    (hζ₀1 : ζ₀ ^ (Fintype.card k ^ M - 1) = 1)
    (hπ₁_irr : Irreducible π₁)
    (hπ₁_eq : ζ₀ * π₁ ^ d =
      algebraMap (PowerSeries k) (integralClosure (PowerSeries k) Et) PowerSeries.X)
    (hπ₁_F₀ : ((π₁ : Et) : Ksep) ∈ F₀)
    (hconst_F₀ : ∀ r : Ksep, r ^ (Fintype.card k ^ M') = r → r ∈ F₀) :
    Et ≤ F₀ := by
  let R := PowerSeries k
  let K := LaurentSeries k
  set q := Fintype.card k
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hqM_gt : 1 < q ^ M := one_lt_pow₀ hq_gt hM.ne'
  let E' : IntermediateField K Ksep := Et ⊓ F₀
  have hE'le : E' ≤ Et := inf_le_left
  have _ : FiniteDimensional K E' := finDim_of_le hE'le
  let Ot := integralClosure R Et
  have _ : IsDiscreteValuationRing Ot := (intClosure_isDVR (k := k) (E := Et)).1
  have _ : HenselianLocalRing Ot := (intClosure_isDVR (k := k) (E := Et)).2.2
  let _ : Algebra k Ot := ((algebraMap R Ot).comp PowerSeries.C).toAlgebra
  obtain ⟨et, Mt, _, _, hetMt, hfd_t, hX_t, hMt_def⟩ := intClosure_ram_inertia (k := k) (E := Et)
  have _ : FiniteDimensional k (IsLocalRing.ResidueField Ot) := hfd_t
  obtain ⟨_, hteich_t, _⟩ := teichmuller_lift (k := k) (O := Ot)
  let OE' := integralClosure R E'
  have _ : IsDiscreteValuationRing OE' := (intClosure_isDVR (k := k) (E := E')).1
  let _ : Algebra k OE' := ((algebraMap R OE').comp PowerSeries.C).toAlgebra
  obtain ⟨e', M2, _, _, he'M2, hfd', hX', hM2_def⟩ := intClosure_ram_inertia (k := k) (E := E')
  let π₁' : OE' := mkIntClosureOfMem π₁ ⟨(π₁ : Et).2, hπ₁_F₀⟩
  have hπ₁'_ne : π₁' ≠ 0 := fun h0 =>
    hπ₁_irr.ne_zero (Subtype.ext (Subtype.ext (congrArg (fun z : OE' => z.1.1) h0)))
  let inclE' : OE' →+* Ot := intClosureIncl hE'le
  obtain ⟨ϖ', hϖ'⟩ := IsDiscreteValuationRing.exists_irreducible OE'
  have huζ : IsUnit ζ₀ := IsUnit.of_mul_eq_one (ζ₀ ^ (q ^ M - 1 - 1))
    (by rw [← pow_succ', show q ^ M - 1 - 1 + 1 = q ^ M - 1 by omega, hζ₀1])
  have hXi : inclE' (algebraMap R OE' PowerSeries.X) = algebraMap R Ot PowerSeries.X := by
    refine Subtype.ext (Subtype.ext ?_)
    change ((algebraMap R E' PowerSeries.X : E') : Ksep) =
      ((algebraMap R Et PowerSeries.X : Et) : Ksep)
    rw [IsScalarTower.algebraMap_apply R K E', IsScalarTower.algebraMap_apply R K Et]; rfl
  obtain ⟨he'_ge, hincl_max'⟩ := dvr_ram_le_of_incl inclE'
    (fun _ h0 => Subtype.ext (Subtype.ext (congrArg (fun w : Ot => w.1.1) h0)))
    hϖ' hπ₁'_ne rfl hXi huζ hπ₁_irr hπ₁_eq (hX' ϖ' hϖ')
  have het_d : et = d := dvr_ram_eq_of_unit_pow huζ hπ₁_irr hπ₁_eq (hX_t π₁ hπ₁_irr)
  have hMt_M : Mt = M := by
    rw [het_d, hEt_dim, mul_comm M d] at hetMt
    exact Nat.eq_of_mul_eq_mul_left hd hetMt
  rw [hMt_def, hMt_M] at hteich_t
  have _ : FiniteDimensional k (IsLocalRing.ResidueField OE') := hfd'
  let _ : Fintype (IsLocalRing.ResidueField Ot) :=
    Module.fintypeOfFintype (Module.Free.chooseBasis k _)
  let _ : Fintype (IsLocalRing.ResidueField OE') :=
    Module.fintypeOfFintype (Module.Free.chooseBasis k _)
  let embRes : IsLocalRing.ResidueField OE' →+* IsLocalRing.ResidueField Ot :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal OE') ((IsLocalRing.residue Ot).comp inclE')
      fun z hz => (IsLocalRing.residue_eq_zero_iff _).mpr (hincl_max' z hz)
  have hsurj : Function.Surjective embRes := fun z => by
    by_cases hz : z = 0
    · exact ⟨0, by rw [map_zero, hz]⟩
    · obtain ⟨ζ, hζ1, hζr⟩ := hteich_t z hz
      have hζ_F₀ : ((ζ : Et) : Ksep) ∈ F₀ := hconst_F₀ _ (by
        obtain ⟨t, ht⟩ := hqM_dvd
        have h0 : ((ζ : Et) : Ksep) ^ (q ^ M - 1) = 1 := by
          change (((ζ ^ (q ^ M - 1) : Ot) : Et) : Ksep) = 1; rw [hζ1]; rfl
        have h1 : ((ζ : Et) : Ksep) ^ (q ^ M' - 1) = 1 := by
          rw [ht, pow_mul, h0, one_pow]
        calc ((ζ : Et) : Ksep) ^ (q ^ M') = ((ζ : Et) : Ksep) ^ (q ^ M' - 1 + 1) := by
              congr 1; have := Nat.one_le_pow M' q (by omega); omega
          _ = ((ζ : Et) : Ksep) := by rw [pow_succ, h1, one_mul])
      let w : OE' := mkIntClosureOfMem ζ ⟨(ζ : Et).2, hζ_F₀⟩
      exact ⟨IsLocalRing.residue OE' w, hζr⟩
  have hM2_ge : M ≤ M2 := (Nat.pow_le_pow_iff_right hq_gt).mp (by
    have hc1 : Fintype.card (IsLocalRing.ResidueField Ot) = q ^ M := by
      rw [Module.card_eq_pow_finrank (K := k), hMt_def, hMt_M]
    have hc2 : Fintype.card (IsLocalRing.ResidueField OE') = q ^ M2 := by
      rw [Module.card_eq_pow_finrank (K := k), hM2_def]
    rw [← hc1, ← hc2]; exact Fintype.card_le_of_surjective embRes hsurj)
  have hdim_ge : Module.finrank K Et ≤ Module.finrank K E' := by
    rw [hEt_dim, ← he'M2, mul_comm M d]; exact Nat.mul_le_mul he'_ge hM2_ge
  have hE'_eq : E' = Et := IntermediateField.eq_of_le_of_finrank_le hE'le hdim_ge
  exact hE'_eq ▸ inf_le_right

private lemma const_kummer_finrank_le {K Ksep : Type*} [Field K] [Field Ksep] [Algebra K Ksep]
    {L m : ℕ} (hm : 0 < m) {XK : K} {α π' : Ksep}
    (hπ'_pow : π' ^ m = algebraMap K Ksep XK)
    (hU₁_dim : Module.finrank K (IntermediateField.adjoin K ({α} : Set Ksep)) = L)
    [FiniteDimensional K (IntermediateField.adjoin K ({α} : Set Ksep))] :
    Module.finrank K (IntermediateField.adjoin K ({α, π'} : Set Ksep)) ≤ L * m := by
  let U₁ : IntermediateField K Ksep := IntermediateField.adjoin K ({α} : Set Ksep)
  let F₁ : IntermediateField K Ksep := IntermediateField.adjoin K ({α, π'} : Set Ksep)
  have hU₁_le : U₁ ≤ F₁ := IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr
      (IntermediateField.subset_adjoin K ({α, π'} : Set Ksep) (Or.inl rfl)))
  have hπ'_intK : IsIntegral K π' :=
    ⟨Polynomial.X ^ m - Polynomial.C XK, Polynomial.monic_X_pow_sub_C XK hm.ne', by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        hπ'_pow, sub_self]⟩
  have hπ'_intU : IsIntegral U₁ π' := IsIntegral.tower_top hπ'_intK
  let F₁U : IntermediateField U₁ Ksep := IntermediateField.adjoin U₁ ({π'} : Set Ksep)
  have hrootU : Polynomial.aeval π' (Polynomial.X ^ m - Polynomial.C (algebraMap K U₁ XK)) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      ← IsScalarTower.algebraMap_apply K U₁ Ksep, hπ'_pow, sub_self]
  have hle_m : Module.finrank U₁ F₁U ≤ m := by
    rw [IntermediateField.adjoin.finrank hπ'_intU]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd U₁ π' hrootU)
      (Polynomial.monic_X_pow_sub_C _ hm.ne').ne_zero).trans_eq Polynomial.natDegree_X_pow_sub_C
  have hF₁_eq : F₁ = F₁U.restrictScalars K := le_antisymm
    (IntermediateField.adjoin_le_iff.mpr fun x hx => by
      rcases hx with rfl | rfl
      · exact F₁U.algebraMap_mem ⟨x, IntermediateField.subset_adjoin K ({x} : Set Ksep) rfl⟩
      · exact IntermediateField.subset_adjoin U₁ ({x} : Set Ksep) rfl)
    (fun _ hx =>
      (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (IntermediateField.subset_adjoin K ({α, π'} : Set Ksep) (Or.inr rfl))) :
        F₁U ≤ F₁.toSubfield.toIntermediateField fun u => hU₁_le u.2) hx)
  have _ : FiniteDimensional U₁ F₁U := IntermediateField.adjoin.finiteDimensional hπ'_intU
  have hsame : Module.finrank K F₁ = Module.finrank K F₁U := by rw [hF₁_eq]; rfl
  rw [hsame, ← Module.finrank_mul_finrank K U₁ F₁U, hU₁_dim]
  exact Nat.mul_le_mul_left L hle_m

private lemma const_kummer_finrank {k Ksep : Type*} [Field k] [Fintype k] [Field Ksep]
    [Algebra (PowerSeries k) Ksep] [Algebra (LaurentSeries k) Ksep]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) Ksep]
    [Algebra.IsSeparable (LaurentSeries k) Ksep]
    {L m : ℕ} (hL : 0 < L) (hm : 0 < m)
    {kbig : Subfield (Ksep)} (hfbig : Fintype kbig)
    (hkbig_mem : ∀ x, x ∈ kbig ↔ x ^ (Fintype.card k ^ L) = x)
    (hkbig_card : @Fintype.card kbig hfbig = Fintype.card k ^ L)
    {α π' : Ksep}
    (hπ'_pow : π' ^ m =
      algebraMap (LaurentSeries k) (Ksep)
        (algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X))
    (hU₁_dim : Module.finrank (LaurentSeries k)
      (IntermediateField.adjoin (LaurentSeries k) ({α} : Set _)) = L)
    [FiniteDimensional (LaurentSeries k)
      (IntermediateField.adjoin (LaurentSeries k) ({α} : Set _))]
    [FiniteDimensional (LaurentSeries k)
      (IntermediateField.adjoin (LaurentSeries k) ({α, π'} : Set _))]
    (hkbig_le : ∀ x ∈ kbig,
      x ∈ IntermediateField.adjoin (LaurentSeries k) ({α, π'} : Set _)) :
    Module.finrank (LaurentSeries k)
      (IntermediateField.adjoin (LaurentSeries k) ({α, π'} : Set _)) = L * m := by
  let R := PowerSeries k
  let K := LaurentSeries k
  set q := Fintype.card k
  have hq_gt : 1 < q := Fintype.one_lt_card
  let _ : Fintype kbig := hfbig
  let XK : K := algebraMap R K PowerSeries.X
  have hXK_ne : XK ≠ 0 := fun h =>
    PowerSeries.X_ne_zero ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
  have hπ'_ne : π' ≠ 0 := fun h0 =>
    ((map_ne_zero_iff _ (algebraMap K Ksep).injective).mpr hXK_ne)
      (by rw [← hπ'_pow, h0, zero_pow hm.ne'])
  let F₁ : IntermediateField K Ksep := IntermediateField.adjoin K ({α, π'} : Set Ksep)
  have hdim_le : Module.finrank K F₁ ≤ L * m := const_kummer_finrank_le hm hπ'_pow hU₁_dim
  let OF₁ := integralClosure R F₁
  have _ : IsDiscreteValuationRing OF₁ := (intClosure_isDVR (k := k) (E := F₁)).1
  let _ : Algebra k OF₁ := ((algebraMap R OF₁).comp PowerSeries.C).toAlgebra
  obtain ⟨e1, M1, _, _, he1M1, hfd1, hX1, hM1_def⟩ := intClosure_ram_inertia (k := k) (E := F₁)
  have _ : FiniteDimensional k (IsLocalRing.ResidueField OF₁) := hfd1
  let _ : Fintype (IsLocalRing.ResidueField OF₁) :=
    Module.fintypeOfFintype (Module.Free.chooseBasis k _)
  let toOF₁ : kbig →+* OF₁ :=
    { toFun := fun x => ⟨⟨x.1, hkbig_le x.1 x.2⟩,
        ⟨Polynomial.X ^ (q ^ L) - Polynomial.X,
         Polynomial.monic_X_pow_sub (by
           rw [Polynomial.degree_X]; exact WithBot.coe_lt_coe.mpr (one_lt_pow₀ hq_gt hL.ne')),
         by
           rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X]
           exact Subtype.ext (sub_eq_zero.mpr ((hkbig_mem x.1).mp x.2))⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hM1_ge : L ≤ M1 := (Nat.pow_le_pow_iff_right hq_gt).mp (by
    rw [← hkbig_card, ← hM1_def,
      ← Module.card_eq_pow_finrank (K := k) (V := IsLocalRing.ResidueField OF₁)]
    exact Fintype.card_le_of_injective _ ((IsLocalRing.residue OF₁).comp toOF₁).injective)
  let π'O : OF₁ := ⟨⟨π', IntermediateField.subset_adjoin K ({α, π'} : Set Ksep) (Or.inr rfl)⟩,
    ⟨Polynomial.X ^ m - Polynomial.C PowerSeries.X,
     Polynomial.monic_X_pow_sub_C _ hm.ne',
     by
       rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
       refine Subtype.ext (sub_eq_zero.mpr ?_)
       change π' ^ m = ((algebraMap R F₁ PowerSeries.X : F₁) : Ksep)
       rw [IsScalarTower.algebraMap_apply R K F₁]; exact hπ'_pow⟩⟩
  have hπ'O_pow : π'O ^ m = algebraMap R OF₁ PowerSeries.X := Subtype.ext (Subtype.ext (by
    change π' ^ m = ((algebraMap R F₁ PowerSeries.X : F₁) : Ksep)
    rw [IsScalarTower.algebraMap_apply R K F₁]; exact hπ'_pow))
  have hπ'O_ne : π'O ≠ 0 := fun h => hπ'_ne (congrArg (fun z : OF₁ => z.1.1) h)
  obtain ⟨ϖ1, hϖ1⟩ := IsDiscreteValuationRing.exists_irreducible OF₁
  obtain ⟨u1, hu1⟩ := hX1 ϖ1 hϖ1
  obtain ⟨k1, v1, hkv1⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hπ'O_ne hϖ1
  have hk1_eq : k1 * m = e1 := by
    have h1 := congrArg (IsDiscreteValuationRing.addVal OF₁) hπ'O_pow
    rw [hu1, hkv1, mul_pow, ← pow_mul,
      IsDiscreteValuationRing.addVal_def _ (v1 ^ m) hϖ1 (k1 * m) (by rw [Units.val_pow_eq_pow_val]),
      IsDiscreteValuationRing.addVal_def _ u1 hϖ1 e1 rfl] at h1
    exact_mod_cast h1
  have hk1_pos : 0 < k1 := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hk1_eq; subst hk1_eq
    rw [pow_zero, mul_one] at hu1
    exact (ps_X_ne_and_not_unit (k := k) (E := F₁)).2 (hu1 ▸ u1.isUnit)
  have he1_ge : m ≤ e1 := by rw [← hk1_eq]; exact Nat.le_mul_of_pos_left m hk1_pos
  exact le_antisymm hdim_le (by rw [← he1M1, mul_comm L m]; exact Nat.mul_le_mul he1_ge hM1_ge)

private lemma metacyclic_auts_rels_and_bij {k K Ksep : Type*} [Field k] [Fintype k]
    [Field K] [Field Ksep] [Algebra K Ksep] [Algebra.IsSeparable K Ksep]
    {L m : ℕ} (hL : 0 < L) (hm : 0 < m)
    {kbig : Subfield Ksep}
    (hkbig_mem : ∀ x, x ∈ kbig ↔ x ^ (Fintype.card k ^ L) = x)
    (gb : kbigˣ) (hord_gb : orderOf gb = Fintype.card k ^ L - 1)
    {ζnd π' : Ksep}
    (hζnd_big : ζnd ∈ kbig) (hζnd_ord : ∀ t : ℕ, ζnd ^ t = 1 ↔ m ∣ t) (hπ'_ne : π' ≠ 0)
    (F₁ : IntermediateField K Ksep)
    (hF₁_def : F₁ = IntermediateField.adjoin K ({(gb : kbig).1, π'} : Set Ksep))
    [FiniteDimensional K F₁] [Normal K F₁]
    (hF₁_dim : Module.finrank K F₁ = L * m)
    (hkbig_F₁ : ∀ x ∈ kbig, x ∈ F₁) (hπ'_F₁ : π' ∈ F₁)
    (φ₁ τ₁ : F₁ ≃ₐ[K] F₁)
    (hφ₁_pow_big : ∀ (t : ℕ) (x : Ksep) (hx : x ∈ kbig),
      (φ₁ ^ t) ⟨x, hkbig_F₁ x hx⟩ = ⟨x, hkbig_F₁ x hx⟩ ^ (Fintype.card k ^ t))
    (hφ₁_pow_π : ∀ t : ℕ, (φ₁ ^ t) ⟨π', hπ'_F₁⟩ = ⟨π', hπ'_F₁⟩)
    (hτ₁_pow_big : ∀ (t : ℕ) (x : Ksep) (hx : x ∈ kbig),
      (τ₁ ^ t) ⟨x, hkbig_F₁ x hx⟩ = ⟨x, hkbig_F₁ x hx⟩)
    (hτ₁_pow_π : ∀ t : ℕ,
      (τ₁ ^ t) ⟨π', hπ'_F₁⟩ = ⟨ζnd, hkbig_F₁ ζnd hζnd_big⟩ ^ t * ⟨π', hπ'_F₁⟩) :
    φ₁ ^ L = 1 ∧ τ₁ ^ m = 1 ∧ φ₁ * τ₁ * φ₁⁻¹ = τ₁ ^ Fintype.card k ∧
    Function.Bijective (fun pt : Fin L × Fin m => φ₁ ^ pt.1.1 * τ₁ ^ pt.2.1) := by
  set q := Fintype.card k
  have hq_gt : 1 < q := Fintype.one_lt_card
  have _ : IsGalois K F₁ := IsGalois.mk
  let α := (gb : kbig).1
  have hα_big : α ∈ kbig := (gb : kbig).2
  let αF : F₁ := ⟨α, hkbig_F₁ α hα_big⟩
  let π'F : F₁ := ⟨π', hπ'_F₁⟩
  let ζndF : F₁ := ⟨ζnd, hkbig_F₁ ζnd hζnd_big⟩
  have hζnd_m : ζnd ^ m = 1 := (hζnd_ord m).mpr dvd_rfl
  have aut_ext : ∀ σ₁ σ₂ : F₁ ≃ₐ[K] F₁, σ₁ αF = σ₂ αF → σ₁ π'F = σ₂ π'F → σ₁ = σ₂ :=
    fun σ₁ σ₂ h1 h2 => by
      let Eeq : IntermediateField K F₁ :=
        { AlgHom.equalizer σ₁.toAlgHom σ₂.toAlgHom with
          inv_mem' := fun {z} (hz : σ₁ z = σ₂ z) => by
            change σ₁ z⁻¹ = σ₂ z⁻¹; rw [map_inv₀, map_inv₀, hz] }
      have hsub : F₁ ≤ Eeq.map F₁.val := by
        conv_lhs => rw [hF₁_def]
        rw [IntermediateField.adjoin_le_iff]
        rintro x (rfl | rfl)
        · exact ⟨αF, h1, rfl⟩
        · exact ⟨π'F, h2, rfl⟩
      ext y; obtain ⟨y', hy', hyeq⟩ := hsub y.2
      have hy1 : σ₁ y' = σ₂ y' := hy'
      rw [← (Subtype.ext hyeq : y' = y), hy1]
  refine ⟨aut_ext _ _ ((hφ₁_pow_big L α hα_big).trans (Subtype.ext ((hkbig_mem α).mp hα_big)))
      (hφ₁_pow_π L),
    aut_ext _ _ (hτ₁_pow_big m α hα_big)
      ((hτ₁_pow_π m).trans (by rw [show ζndF ^ m = 1 from Subtype.ext hζnd_m, one_mul]; rfl)),
    ?_, (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩⟩
  · have hφ1a : φ₁ αF = αF ^ q := by simpa only [pow_one] using hφ₁_pow_big 1 α hα_big
    have hφ1z : φ₁ ζndF = ζndF ^ q := by simpa only [pow_one] using hφ₁_pow_big 1 ζnd hζnd_big
    have hφ1p : φ₁ π'F = π'F := by simpa only [pow_one] using hφ₁_pow_π 1
    have hτ1a : τ₁ αF = αF := by simpa only [pow_one] using hτ₁_pow_big 1 α hα_big
    have hτ1p : τ₁ π'F = ζndF * π'F := by simpa only [pow_one] using hτ₁_pow_π 1
    have hτqa : (τ₁ ^ q) αF = αF := hτ₁_pow_big q α hα_big
    have hτqp : (τ₁ ^ q) π'F = ζndF ^ q * π'F := hτ₁_pow_π q
    have heq : φ₁ * τ₁ = τ₁ ^ q * φ₁ := aut_ext _ _
      (by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hτ1a, hφ1a, map_pow, hτqa])
      (by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hτ1p, map_mul, hφ1z, hφ1p, hτqp])
    rw [heq, mul_inv_cancel_right]
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    have hα_eq : α ^ (q ^ a₁.1) = α ^ (q ^ a₂.1) := by
      have hv : ((φ₁ ^ a₁.1) ((τ₁ ^ b₁.1) αF)).1 = ((φ₁ ^ a₂.1) ((τ₁ ^ b₂.1) αF)).1 :=
        congrArg (fun σ : F₁ ≃ₐ[K] F₁ => (σ αF).1) heq
      rw [hτ₁_pow_big b₁.1 α hα_big, hτ₁_pow_big b₂.1 α hα_big,
        hφ₁_pow_big a₁.1 α hα_big, hφ₁_pow_big a₂.1 α hα_big] at hv
      exact hv
    have ha_lt_false : ∀ u v : Fin L, u.1 < v.1 → α ^ (q ^ u.1) = α ^ (q ^ v.1) → False :=
      fun u v hlt huv => by
        have hgb_sub : gb ^ (q ^ v.1 - q ^ u.1) = 1 :=
          mul_left_cancel (a := gb ^ (q ^ u.1)) (by
            rw [← pow_add, show q ^ u.1 + (q ^ v.1 - q ^ u.1) = q ^ v.1 by
              have := Nat.pow_le_pow_right (by omega : 0 < q) hlt.le; omega, mul_one]
            exact Units.ext (Subtype.ext huv.symm))
        have hdvd := hord_gb ▸ orderOf_dvd_of_pow_eq_one hgb_sub
        rw [show q ^ v.1 - q ^ u.1 = q ^ u.1 * (q ^ (v.1 - u.1) - 1) by
          rw [mul_tsub, mul_one, ← pow_add, show u.1 + (v.1 - u.1) = v.1 by omega]] at hdvd
        have hcop_qa : Nat.Coprime (q ^ L - 1) (q ^ u.1) :=
          Nat.coprime_of_dvd' fun ℓ hℓ h1 h2 => by
            have hℓbig : ℓ ∣ q ^ L := dvd_pow (hℓ.dvd_of_dvd_pow h2) hL.ne'
            rw [show q ^ L = (q ^ L - 1) + 1 by have := Nat.one_le_pow L q (by omega); omega]
              at hℓbig
            exact (Nat.dvd_add_right h1).mp hℓbig
        have hdvd2 := hcop_qa.dvd_of_dvd_mul_left hdvd
        have hgt2 : 1 < q ^ (v.1 - u.1) := one_lt_pow₀ hq_gt (by omega)
        have hlt2 : q ^ (v.1 - u.1) < q ^ L := Nat.pow_lt_pow_right hq_gt (by omega)
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd2
    have ha_eq : a₁ = a₂ := by
      rcases lt_trichotomy a₁.1 a₂.1 with hlt | h | hgt
      · exact (ha_lt_false a₁ a₂ hlt hα_eq).elim
      · exact Fin.ext h
      · exact (ha_lt_false a₂ a₁ hgt hα_eq.symm).elim
    subst ha_eq
    have hπ_eq : ((τ₁ ^ b₁.1) π'F).1 = ((τ₁ ^ b₂.1) π'F).1 :=
      congrArg (fun σ : F₁ ≃ₐ[K] F₁ => (σ π'F).1) (mul_left_cancel heq)
    rw [hτ₁_pow_π b₁.1, hτ₁_pow_π b₂.1] at hπ_eq
    have hζ_eq : ζnd ^ b₁.1 = ζnd ^ b₂.1 := mul_right_cancel₀ hπ'_ne hπ_eq
    have hζ0 : ζnd ≠ 0 := fun h0 =>
      zero_ne_one (by rw [h0, zero_pow hm.ne'] at hζnd_m; exact hζnd_m)
    have hb_lt_false : ∀ u v : Fin m, u.1 < v.1 → ζnd ^ u.1 = ζnd ^ v.1 → False :=
      fun u v hlt huv => by
        have h1 : ζnd ^ (v.1 - u.1) = 1 := mul_left_cancel₀ (pow_ne_zero u.1 hζ0)
          (by rw [← pow_add, show u.1 + (v.1 - u.1) = v.1 by omega, mul_one, huv])
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((hζnd_ord _).mp h1)
    rcases lt_trichotomy b₁.1 b₂.1 with hlt | h | hgt
    · exact (hb_lt_false b₁ b₂ hlt hζ_eq).elim
    · rw [Fin.ext h]
    · exact (hb_lt_false b₂ b₁ hgt hζ_eq.symm).elim
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank K F₁, hF₁_dim]

private lemma adjoin_kummer_lift_aut {K Ksep : Type*} [Field K] [Field Ksep] [Algebra K Ksep]
    {U₁ F₁ : IntermediateField K Ksep} [FiniteDimensional K F₁] (hU₁_le : U₁ ≤ F₁)
    {m : ℕ} {XK : K} {π' : Ksep} (hπ'_F₁ : π' ∈ F₁) (hπ'_intU : IsIntegral U₁ π')
    (hmin_π'U : minpoly U₁ π' = Polynomial.X ^ m - Polynomial.C (algebraMap K U₁ XK))
    (eqvF₁ : IntermediateField.adjoin U₁ ({π'} : Set Ksep) ≃ₐ[K] F₁)
    (heqv_u : ∀ u : U₁, eqvF₁ (algebraMap U₁ _ u) = ⟨u.1, hU₁_le u.2⟩)
    (heqv_π : eqvF₁ ⟨π', IntermediateField.subset_adjoin U₁ ({π'} : Set Ksep) rfl⟩ = ⟨π', hπ'_F₁⟩)
    (ψ : U₁ →ₐ[K] F₁) (y : F₁) (hy : y ^ m = algebraMap K F₁ XK) :
    ∃ σ : F₁ ≃ₐ[K] F₁, (∀ u : U₁, σ ⟨u.1, hU₁_le u.2⟩ = ψ u) ∧ σ ⟨π', hπ'_F₁⟩ = y := by
  let F₁U : IntermediateField U₁ Ksep := IntermediateField.adjoin U₁ ({π'} : Set Ksep)
  let pbπ : PowerBasis U₁ F₁U := IntermediateField.adjoin.powerBasis hπ'_intU
  obtain ⟨liftR, hlift_u, hlift_π⟩ : ∃ liftR : F₁U →+* F₁,
      (∀ u : U₁, liftR (algebraMap U₁ F₁U u) = ψ u) ∧ liftR pbπ.gen = y := by
    let _ : Algebra U₁ F₁ := ψ.toRingHom.toAlgebra
    have hroot : Polynomial.aeval y (minpoly U₁ pbπ.gen) = 0 := by
      rw [← minpoly.algebraMap_eq (algebraMap F₁U Ksep).injective pbπ.gen]
      change Polynomial.aeval y (minpoly U₁ π') = 0
      rw [hmin_π'U, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change y ^ m - ψ (algebraMap K U₁ XK) = 0
      rw [AlgHom.commutes, hy, sub_self]
    exact ⟨(pbπ.lift y hroot).toRingHom, (pbπ.lift y hroot).commutes, pbπ.lift_gen y hroot⟩
  let liftK : F₁ →ₐ[K] F₁ :=
    { liftR.comp eqvF₁.symm.toAlgHom.toRingHom with
      commutes' := fun c => by
        change liftR (eqvF₁.symm (algebraMap K F₁ c)) = algebraMap K F₁ c
        rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply K U₁ F₁U, hlift_u, ψ.commutes] }
  refine ⟨AlgEquiv.ofBijective liftK
      ⟨liftK.toRingHom.injective,
       LinearMap.surjective_of_injective (f := liftK.toLinearMap) liftK.toRingHom.injective⟩,
    fun u => ?_, ?_⟩
  · change liftR (eqvF₁.symm ⟨u.1, hU₁_le u.2⟩) = ψ u
    rw [← heqv_u u, eqvF₁.symm_apply_apply, hlift_u]
  · change liftR (eqvF₁.symm ⟨π', hπ'_F₁⟩) = y
    rw [← heqv_π, eqvF₁.symm_apply_apply]; exact hlift_π

private lemma aeval_frob_map_eq_zero {k K Ksep : Type*} [Field k] [Fintype k]
    [Field K] [Field Ksep] [Algebra k K] [Algebra K Ksep]
    {Pα : k[X]} {α : Ksep}
    (hPα_eval : Polynomial.aeval α (Pα.map (algebraMap k K)) = 0) :
    Polynomial.aeval (α ^ Fintype.card k) (Pα.map (algebraMap k K)) = 0 := by
  set q := Fintype.card k
  have hq_pos : 0 < q := Fintype.card_pos
  let p := ringChar k
  have _ : CharP k p := ringChar.charP k
  have _ : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have _ : CharP Ksep p := charP_of_injective_algebraMap (algebraMap K Ksep).injective p
  let fk : k →+* Ksep := (algebraMap K Ksep).comp (algebraMap k K)
  have h0 : ∑ i ∈ Finset.range (Pα.natDegree + 1), fk (Pα.coeff i) * α ^ i = 0 := by
    have hv := hPα_eval
    rwa [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range] at hv
  have hq0 := (congrArg (· ^ q) h0).trans (zero_pow hq_pos.ne')
  obtain ⟨rk, hqr⟩ := FiniteField.card k p
  have hfrob1 : ∀ x y : Ksep, (x + y) ^ q = x ^ q + y ^ q := fun x y => by
    change (x + y) ^ Fintype.card k = x ^ Fintype.card k + y ^ Fintype.card k
    rw [hqr.2]; exact add_pow_char_pow x y p rk
  have hsum : ∀ s : Finset ℕ, (∑ i ∈ s, fk (Pα.coeff i) * α ^ i) ^ q =
      ∑ i ∈ s, fk (Pα.coeff i) * (α ^ q) ^ i := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow hq_pos.ne']
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, hfrob1, ih, Finset.sum_insert hi, mul_pow,
        ← map_pow fk, FiniteField.pow_card, ← pow_mul, mul_comm i q, pow_mul]
  rw [hsum] at hq0
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
  exact hq0

private lemma const_kummer_metacyclic_auts {k K Ksep : Type*} [Field k] [Fintype k]
    [Field K] [Field Ksep] [Algebra k K] [Algebra K Ksep] [Algebra.IsSeparable K Ksep]
    {L m : ℕ} (hL : 0 < L) (hm : 0 < m)
    {kbig : Subfield Ksep} (hfbig : Fintype kbig)
    (hkbig_mem : ∀ x, x ∈ kbig ↔ x ^ (Fintype.card k ^ L) = x)
    (gb : kbigˣ) (hgb : ∀ u : kbigˣ, u ∈ Subgroup.zpowers gb)
    (hord_gb : orderOf gb = Fintype.card k ^ L - 1)
    {Pα : k[X]} (hPα_m : Pα.Monic)
    (hPα_eval : Polynomial.aeval (gb : kbig).1 (Pα.map (algebraMap k K)) = 0)
    (hmin_αK : minpoly K (gb : kbig).1 = Pα.map (algebraMap k K))
    {XK : K} (hXK0 : XK ≠ 0) {ζnd π' : Ksep}
    (hζnd_big : ζnd ∈ kbig) (hζnd_ord : ∀ t : ℕ, ζnd ^ t = 1 ↔ m ∣ t)
    (hπ'_pow : π' ^ m = algebraMap K Ksep XK)
    (F₁ : IntermediateField K Ksep)
    (hF₁_def : F₁ = IntermediateField.adjoin K ({(gb : kbig).1, π'} : Set Ksep))
    [FiniteDimensional K F₁] [Normal K F₁]
    (hU₁_dim : Module.finrank K (IntermediateField.adjoin K ({(gb : kbig).1} : Set Ksep)) = L)
    (hF₁_dim : Module.finrank K F₁ = L * m)
    (hkbig_F₁ : ∀ x ∈ kbig, x ∈ F₁) (hπ'_F₁ : π' ∈ F₁) :
    ∃ φ₁ τ₁ : F₁ ≃ₐ[K] F₁,
      (∀ (t : ℕ) (x : Ksep) (hx : x ∈ kbig),
        ((φ₁ ^ t) ⟨x, hkbig_F₁ x hx⟩).1 = x ^ (Fintype.card k ^ t)) ∧
      (∀ t : ℕ, ((φ₁ ^ t) ⟨π', hπ'_F₁⟩).1 = π') ∧
      (∀ (t : ℕ) (x : Ksep) (hx : x ∈ kbig),
        ((τ₁ ^ t) ⟨x, hkbig_F₁ x hx⟩).1 = x) ∧
      (∀ t : ℕ, ((τ₁ ^ t) ⟨π', hπ'_F₁⟩).1 = ζnd ^ t * π') ∧
      φ₁ ^ L = 1 ∧ τ₁ ^ m = 1 ∧ φ₁ * τ₁ * φ₁⁻¹ = τ₁ ^ Fintype.card k ∧
      Function.Bijective (fun pt : Fin L × Fin m => φ₁ ^ pt.1.1 * τ₁ ^ pt.2.1) := by
  set q := Fintype.card k
  have hq_pos : 0 < q := Fintype.card_pos
  let _ : Fintype kbig := hfbig
  let α : Ksep := (gb : kbig).1
  have hα_big : α ∈ kbig := (gb : kbig).2
  have hζnd_m : ζnd ^ m = 1 := (hζnd_ord m).mpr dvd_rfl
  have hπ'_ne : π' ≠ 0 := fun h0 =>
    ((map_ne_zero_iff _ (algebraMap K Ksep).injective).mpr hXK0)
      (by rw [← hπ'_pow, h0, zero_pow hm.ne'])
  have hbig_pow : ∀ x ∈ kbig, x = 0 ∨ ∃ t : ℕ, x = α ^ t := fun x hx => by
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · let ux : kbigˣ := Units.mk0 ⟨x, hx⟩ fun h => hx0 (congrArg Subtype.val h)
      obtain ⟨t, ht⟩ := (isOfFinOrder_of_finite gb).mem_powers_iff_mem_zpowers.mpr (hgb ux)
      exact Or.inr ⟨t, (congrArg (fun u : kbigˣ => (u : kbig).1) (ht : gb ^ t = ux)).symm⟩
  let U₁ : IntermediateField K Ksep := IntermediateField.adjoin K ({α} : Set Ksep)
  have hU₁_le : U₁ ≤ F₁ := by
    rw [hF₁_def, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin K ({(gb : kbig).1, π'} : Set Ksep) (Or.inl rfl)
  have hα_int : IsIntegral K α := ⟨Pα.map (algebraMap k K), hPα_m.map _, hPα_eval⟩
  let αF : F₁ := ⟨α, hkbig_F₁ α hα_big⟩
  let π'F : F₁ := ⟨π', hπ'_F₁⟩
  let ζndF : F₁ := ⟨ζnd, hkbig_F₁ ζnd hζnd_big⟩
  have hPα_aq := aeval_frob_map_eq_zero hPα_eval
  let pbα := IntermediateField.adjoin.powerBasis hα_int
  let φU : U₁ →ₐ[K] F₁ := pbα.lift (αF ^ q) (by
    rw [← minpoly.algebraMap_eq (algebraMap U₁ Ksep).injective pbα.gen]
    change Polynomial.aeval (αF ^ q) (minpoly K α) = 0
    rw [hmin_αK]
    apply (algebraMap F₁ Ksep).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact hPα_aq)
  have hφU_α : φU ⟨α, IntermediateField.subset_adjoin K ({α} : Set Ksep) rfl⟩ = αF ^ q :=
    pbα.lift_gen _ _
  let F₁U : IntermediateField U₁ Ksep := IntermediateField.adjoin U₁ ({π'} : Set Ksep)
  have hπ'_intK : IsIntegral K π' :=
    ⟨Polynomial.X ^ m - Polynomial.C XK, Polynomial.monic_X_pow_sub_C XK hm.ne', by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        hπ'_pow, sub_self]⟩
  have hπ'_intU : IsIntegral U₁ π' := IsIntegral.tower_top hπ'_intK
  have _ : FiniteDimensional K U₁ := IntermediateField.adjoin.finiteDimensional hα_int
  have _ : FiniteDimensional U₁ F₁U := IntermediateField.adjoin.finiteDimensional hπ'_intU
  have hF₁U_eq : F₁U.restrictScalars K = F₁ := le_antisymm
    (fun _ hx =>
      (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hπ'_F₁) :
        F₁U ≤ F₁.toSubfield.toIntermediateField fun u => hU₁_le u.2) hx)
    (by
      rw [hF₁_def, IntermediateField.adjoin_le_iff]
      intro x hx; rcases hx with hxa | hxp
      · rw [hxa]
        exact F₁U.algebraMap_mem ⟨α, IntermediateField.subset_adjoin K ({α} : Set Ksep) rfl⟩
      · rw [hxp]; exact IntermediateField.subset_adjoin U₁ ({π'} : Set Ksep) rfl)
  have hF₁U_dim : Module.finrank U₁ F₁U = m := Nat.eq_of_mul_eq_mul_left hL (by
    have hmul := Module.finrank_mul_finrank K U₁ F₁U
    have hsame : Module.finrank K F₁U = Module.finrank K F₁ := by rw [← hF₁U_eq]; rfl
    rwa [hsame, hF₁_dim, hU₁_dim] at hmul)
  have hmin_π'U : minpoly U₁ π' = Polynomial.X ^ m - Polynomial.C (algebraMap K U₁ XK) := by
    have hrt : Polynomial.aeval π'
        (Polynomial.X ^ m - Polynomial.C (algebraMap K U₁ XK)) = 0 := by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        ← IsScalarTower.algebraMap_apply K U₁ Ksep, hπ'_pow, sub_self]
    obtain ⟨Q, hQ⟩ := minpoly.dvd U₁ π' hrt
    have hm1 := minpoly.monic hπ'_intU
    have hQm : Q.Monic := Polynomial.Monic.of_mul_monic_left hm1
      (hQ ▸ Polynomial.monic_X_pow_sub_C _ hm.ne')
    have hQd : Q.natDegree = 0 := by
      have hv := congrArg Polynomial.natDegree hQ
      rw [hm1.natDegree_mul hQm, ← IntermediateField.adjoin.finrank hπ'_intU, hF₁U_dim,
        Polynomial.natDegree_X_pow_sub_C] at hv; omega
    rw [Polynomial.eq_one_of_monic_natDegree_zero hQm hQd, mul_one] at hQ
    exact hQ.symm
  let embF₁ : F₁U →ₐ[K] F₁ :=
    { toFun := fun x => ⟨x.1, hF₁U_eq ▸ x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let eqvF₁ : F₁U ≃ₐ[K] F₁ := AlgEquiv.ofBijective embF₁
    ⟨embF₁.toRingHom.injective, fun y => ⟨⟨y.1, hF₁U_eq.symm ▸ y.2⟩, rfl⟩⟩
  have hπ'F_m : π'F ^ m = algebraMap K F₁ XK := Subtype.ext hπ'_pow
  obtain ⟨φ₁, hφ₁_U, hφ₁_π⟩ := adjoin_kummer_lift_aut hU₁_le hπ'_F₁ hπ'_intU hmin_π'U eqvF₁
    (fun _ => rfl) rfl φU π'F hπ'F_m
  let idU : U₁ →ₐ[K] F₁ :=
    { toFun := fun u => ⟨u.1, hU₁_le u.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  obtain ⟨τ₁, hτ₁_U, hτ₁_π⟩ := adjoin_kummer_lift_aut hU₁_le hπ'_F₁ hπ'_intU hmin_π'U eqvF₁
    (fun _ => rfl) rfl idU (ζndF * π'F)
    (by rw [mul_pow, show ζndF ^ m = 1 from Subtype.ext hζnd_m, one_mul, hπ'F_m])
  have hφ₁_α : φ₁ αF = αF ^ q := (hφ₁_U ⟨α, IntermediateField.subset_adjoin K {α} rfl⟩).trans hφU_α
  have hτ₁_α : τ₁ αF = αF := hτ₁_U ⟨α, IntermediateField.subset_adjoin K {α} rfl⟩
  have hφ₁_big : ∀ (x : Ksep) (hx : x ∈ kbig),
      φ₁ ⟨x, hkbig_F₁ x hx⟩ = ⟨x, hkbig_F₁ x hx⟩ ^ q := fun x hx => by
    rcases hbig_pow x hx with rfl | ⟨t, rfl⟩
    · change φ₁ 0 = 0 ^ q; rw [map_zero, zero_pow hq_pos.ne']
    · change φ₁ (αF ^ t) = (αF ^ t) ^ q; rw [map_pow, hφ₁_α, ← pow_mul, mul_comm q t, pow_mul]
  have hτ₁_big : ∀ (x : Ksep) (hx : x ∈ kbig),
      τ₁ ⟨x, hkbig_F₁ x hx⟩ = ⟨x, hkbig_F₁ x hx⟩ := fun x hx => by
    rcases hbig_pow x hx with rfl | ⟨t, rfl⟩
    · exact map_zero τ₁
    · change τ₁ (αF ^ t) = αF ^ t; rw [map_pow, hτ₁_α]
  have hφ₁_pow_big : ∀ (t : ℕ) (x : Ksep) (hx : x ∈ kbig),
      (φ₁ ^ t) ⟨x, hkbig_F₁ x hx⟩ = ⟨x, hkbig_F₁ x hx⟩ ^ (q ^ t) := fun t => by
    induction t with
    | zero => intro _ _; simp
    | succ t ih =>
      intro x hx
      rw [pow_succ', AlgEquiv.mul_apply, ih x hx, map_pow, hφ₁_big x hx, ← pow_mul, ← pow_succ']
  have hφ₁_pow_π : ∀ t : ℕ, (φ₁ ^ t) π'F = π'F := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hφ₁_π]
  have hτ₁_pow_big : ∀ (t : ℕ) (x : Ksep) (hx : x ∈ kbig),
      (τ₁ ^ t) ⟨x, hkbig_F₁ x hx⟩ = ⟨x, hkbig_F₁ x hx⟩ := fun t => by
    induction t with
    | zero => intro _ _; rfl
    | succ t ih => intro x hx; rw [pow_succ', AlgEquiv.mul_apply, ih x hx, hτ₁_big x hx]
  have hτ₁_pow_π : ∀ t : ℕ, (τ₁ ^ t) π'F = ζndF ^ t * π'F := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hτ₁_big ζnd hζnd_big,
        hτ₁_π, ← mul_assoc, ← pow_succ]
  obtain ⟨hφ₁_ord, hτ₁_ord, hconj₁, hbij₁⟩ :=
    metacyclic_auts_rels_and_bij hL hm hkbig_mem gb hord_gb hζnd_big hζnd_ord hπ'_ne F₁ hF₁_def
      hF₁_dim hkbig_F₁ hπ'_F₁ φ₁ τ₁ hφ₁_pow_big hφ₁_pow_π hτ₁_pow_big hτ₁_pow_π
  exact ⟨φ₁, τ₁,
    fun t x hx => congrArg Subtype.val (hφ₁_pow_big t x hx),
    fun t => congrArg Subtype.val (hφ₁_pow_π t),
    fun t x hx => congrArg Subtype.val (hτ₁_pow_big t x hx),
    fun t => congrArg Subtype.val (hτ₁_pow_π t),
    hφ₁_ord, hτ₁_ord, hconj₁, hbij₁⟩

private lemma embed_metacyclic_arith {q M d : ℕ} (hq3 : 3 ≤ q) (hM : 0 < M) (hd : 0 < d)
    (hcop_qd : Nat.Coprime q d) :
    ∃ M' : ℕ, 0 < M' ∧
      q ^ M - 1 ∣ q ^ M' - 1 ∧
      (q - 1) * d ∣ q ^ M' - 1 ∧
      (q - 1) * d ∣ q ^ ((q - 1) * M') - 1 ∧
      d * (q ^ M - 1) ∣ q ^ M' - 1 := by
  let n := q - 1
  have hn_pos : 0 < n := by omega
  have hqM_gt : 1 < q ^ M := one_lt_pow₀ (by omega) hM.ne'
  let N₀ : ℕ := n * d * (q ^ M - 1)
  have hN₀_pos : 0 < N₀ := Nat.mul_pos (Nat.mul_pos hn_pos hd) (by omega)
  have hcop_qN₀ : Nat.Coprime q N₀ :=
    (Nat.Coprime.mul_right
      (by rw [show q = n + 1 by omega]
          exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left n))
      hcop_qd).mul_right
      (Nat.coprime_of_dvd' fun ℓ hℓ h1 h2 => by
        have h1' : ℓ ∣ q ^ M := dvd_pow h1 hM.ne'
        rw [show q ^ M = (q ^ M - 1) + 1 by omega] at h1'
        exact (Nat.dvd_add_right h2).mp h1')
  let M' : ℕ := M * Nat.totient N₀
  have hM'_pos : 0 < M' := Nat.mul_pos hM (Nat.totient_pos.mpr hN₀_pos)
  have hN₀_dvd : N₀ ∣ q ^ M' - 1 := by
    have hmod : q ^ M' ≡ 1 [MOD N₀] := by
      rw [show M' = Nat.totient N₀ * M from mul_comm _ _, pow_mul]
      simpa using (Nat.ModEq.pow_totient hcop_qN₀).pow M
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow M' q (by omega))).mp hmod.symm
  have hqM'_dvd_big : q ^ M' - 1 ∣ q ^ (n * M') - 1 := by
    have hA : 1 ≤ q ^ M' := Nat.one_le_pow M' q (by omega)
    have hdvd : ∀ t : ℕ, q ^ M' - 1 ∣ (q ^ M') ^ t - 1 := fun t => by
      induction t with
      | zero => simp
      | succ t ih =>
        have hAt : 1 ≤ (q ^ M') ^ t := Nat.one_le_pow t _ hA
        have hle1 : (q ^ M') ^ t ≤ q ^ M' * (q ^ M') ^ t := Nat.le_mul_of_pos_left _ hA
        rw [show (q ^ M') ^ (t + 1) - 1 = (q ^ M' - 1) * (q ^ M') ^ t + ((q ^ M') ^ t - 1) by
          rw [pow_succ', tsub_mul, one_mul]; omega]
        exact dvd_add (dvd_mul_right _ _) ih
    have hpm : q ^ (n * M') = (q ^ M') ^ n := by rw [mul_comm n M', pow_mul]
    rw [hpm]; exact hdvd n
  have hnd_dvd : n * d ∣ q ^ M' - 1 := dvd_trans (dvd_mul_right (n * d) _) hN₀_dvd
  exact ⟨M', hM'_pos, dvd_trans (dvd_mul_left (q ^ M - 1) (n * d)) hN₀_dvd, hnd_dvd,
    dvd_trans hnd_dvd hqM'_dvd_big, dvd_trans ⟨n, by ring⟩ hN₀_dvd⟩

private lemma kummer_root_and_gen {k Ksep : Type*} [Field k] [Fintype k] [Field Ksep]
    [Algebra (LaurentSeries k) Ksep] [IsSepClosed Ksep]
    {M d M' : ℕ} (hq3 : 3 ≤ Fintype.card k) (hM : 0 < M) (hd : 0 < d) (hM' : 0 < M')
    (hqM_dvd_M' : Fintype.card k ^ M - 1 ∣ Fintype.card k ^ M' - 1)
    (hd_qM_dvd : d * (Fintype.card k ^ M - 1) ∣ Fintype.card k ^ M' - 1)
    (hnd_dvd_big : (Fintype.card k - 1) * d ∣ Fintype.card k ^ ((Fintype.card k - 1) * M') - 1)
    {kmid kbig : Subfield (Ksep)}
    (hfmid : Fintype kmid) (hfbig : Fintype kbig)
    (hkmid_mem : ∀ x, x ∈ kmid ↔ x ^ (Fintype.card k ^ M') = x)
    (hkmid_card : @Fintype.card kmid hfmid = Fintype.card k ^ M')
    (hkbig_card : @Fintype.card kbig hfbig = Fintype.card k ^ ((Fintype.card k - 1) * M'))
    (hkbig_k : ∀ a : k, algebraMap (LaurentSeries k) (Ksep)
      (algebraMap k (LaurentSeries k) a) ∈ kbig)
    {ζs π1s : Ksep} (hζs_pow : ζs ^ (Fintype.card k ^ M - 1) = 1)
    (hπ1_eq : ζs * π1s ^ d =
      algebraMap (LaurentSeries k) (Ksep)
        (algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X)) :
    let q := Fintype.card k
    let n := q - 1
    ∃ (w₀ πs π' ζnd : Ksep) (gb : kbigˣ) (Pα : k[X]),
      w₀ ∈ kmid ∧ w₀ ≠ 0 ∧ πs = w₀ * π1s ∧
      πs ^ d = algebraMap (LaurentSeries k) (Ksep)
        (algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X) ∧
      π' ^ n = πs ∧
      π' ^ (n * d) = algebraMap (LaurentSeries k) (Ksep)
        (algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X) ∧
      (∀ u : kbigˣ, u ∈ Subgroup.zpowers gb) ∧
      orderOf gb = q ^ (n * M') - 1 ∧
      ζnd ∈ kbig ∧ (∀ m : ℕ, ζnd ^ m = 1 ↔ n * d ∣ m) ∧
      Pα.Monic ∧ Pα.natDegree = n * M' ∧
      Polynomial.aeval (gb : kbig).1 (Pα.map (algebraMap k (LaurentSeries k))) = 0 ∧
      minpoly (LaurentSeries k) (gb : kbig).1 = Pα.map (algebraMap k (LaurentSeries k)) := by
  intro _ _
  set q := Fintype.card k
  set n := q - 1
  let R := PowerSeries k
  let K := LaurentSeries k
  let p := ringChar k
  have hp : p.Prime := CharP.char_is_prime k p
  have _ : CharP k p := ringChar.charP k
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have _ : CharP Ksep p := charP_of_injective_algebraMap (algebraMap K Ksep).injective p
  have hn_pos : 0 < n := by omega
  have hqM1_pos : 0 < q ^ M - 1 := by
    have : 1 < q ^ M := one_lt_pow₀ (by omega) hM.ne'; omega
  have hnM'_pos : 0 < n * M' := Nat.mul_pos hn_pos hM'
  have hnd_pos : 0 < n * d := Nat.mul_pos hn_pos hd
  let _ : Fintype kmid := hfmid
  let _ : Fintype kbig := hfbig
  let XKsep : Ksep := algebraMap K Ksep (algebraMap R K PowerSeries.X)
  have hXKs_ne : XKsep ≠ 0 := (map_ne_zero_iff _ (algebraMap K Ksep).injective).mpr fun h =>
    PowerSeries.X_ne_zero ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
  have hζs_ne : ζs ≠ 0 := fun h0 =>
    zero_ne_one (by rw [h0, zero_pow hqM1_pos.ne'] at hζs_pow; exact hζs_pow)
  have hζs_mid : ζs ∈ kmid := (hkmid_mem ζs).mpr (by
    obtain ⟨t, ht⟩ := hqM_dvd_M'
    calc ζs ^ (q ^ M') = ζs ^ (q ^ M' - 1 + 1) := by
          congr 1; have := Nat.one_le_pow M' q (by omega); omega
      _ = ζs := by rw [pow_succ, ht, pow_mul, hζs_pow, one_pow, one_mul])
  obtain ⟨w₀, hw₀_mid, hw₀_ne, hw₀_d⟩ : ∃ w₀ : Ksep, w₀ ∈ kmid ∧ w₀ ≠ 0 ∧ w₀ ^ d = ζs := by
    let _ : DecidableEq kmid := Classical.decEq kmid
    obtain ⟨gm, hgm⟩ := IsCyclic.exists_generator (α := kmidˣ)
    have hord_gm : orderOf gm = q ^ M' - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hgm, Nat.card_eq_fintype_card,
        Fintype.card_units kmid, hkmid_card]
    let uζm : kmidˣ := Units.mk0 ⟨ζs, hζs_mid⟩ fun h => hζs_ne (congrArg Subtype.val h)
    obtain ⟨s, hs⟩ := (isOfFinOrder_of_finite gm).mem_powers_iff_mem_zpowers.mpr (hgm uζm)
    have hs' : gm ^ s = uζm := hs
    have hdvd1 : q ^ M' - 1 ∣ s * (q ^ M - 1) := hord_gm ▸ orderOf_dvd_of_pow_eq_one
      (by rw [pow_mul, hs']; exact Units.ext (Subtype.ext hζs_pow))
    obtain ⟨s', rfl⟩ := (Nat.mul_dvd_mul_iff_right hqM1_pos).mp (dvd_trans hd_qM_dvd hdvd1)
    let wm : kmidˣ := gm ^ s'
    refine ⟨(wm : kmid).1, (wm : kmid).2, fun h => wm.ne_zero (Subtype.ext h), ?_⟩
    exact congrArg (fun u : kmidˣ => (u : kmid).1)
      (by rw [← pow_mul, mul_comm s' d, hs'] : wm ^ d = uζm)
  let πs : Ksep := w₀ * π1s
  have hπs_d : πs ^ d = XKsep := by dsimp only [πs]; rw [mul_pow, hw₀_d, hπ1_eq]
  have hπs_ne : πs ≠ 0 := fun h0 => hXKs_ne (by rw [← hπs_d, h0, zero_pow hd.ne'])
  have hn_cast_ne : ((n : ℕ) : Ksep) ≠ 0 := fun h0 => by
    have hpn : p ∣ n := (CharP.cast_eq_zero_iff Ksep p n).mp h0
    obtain ⟨rk, hqr⟩ := FiniteField.card k p
    have hpq : p ∣ q := by change p ∣ Fintype.card k; rw [hqr.2]; exact dvd_pow_self p rk.ne_zero
    rw [show q = n + 1 by omega] at hpq
    exact hp.not_dvd_one ((Nat.dvd_add_right hpn).mp hpq)
  obtain ⟨π', hπ'_n⟩ : ∃ π' : Ksep, π' ^ n = πs := by
    let Q : Ksep[X] := Polynomial.X ^ n - Polynomial.C πs
    have hQdeg : Q.natDegree = n := Polynomial.natDegree_X_pow_sub_C
    have hQ0 : Q ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hQdeg; omega
    obtain ⟨r, hr⟩ := (IsSepClosed.splits_of_separable Q
      (sep_X_pow_sub_C hn_pos hn_cast_ne hπs_ne)).exists_eval_eq_zero
      (by rw [Polynomial.degree_eq_natDegree hQ0, hQdeg]; exact_mod_cast hn_pos.ne')
    exact ⟨r, sub_eq_zero.mp (by simpa [Q] using hr)⟩
  have hπ'_nd : π' ^ (n * d) = XKsep := by rw [pow_mul, hπ'_n, hπs_d]
  let _ : DecidableEq kbig := Classical.decEq kbig
  obtain ⟨gb, hgb⟩ := IsCyclic.exists_generator (α := kbigˣ)
  have hord_gb : orderOf gb = q ^ (n * M') - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgb, Nat.card_eq_fintype_card,
      Fintype.card_units kbig, hkbig_card]
  have hqbig : 1 < q ^ (n * M') := one_lt_pow₀ (by omega) hnM'_pos.ne'
  let uζnd : kbigˣ := gb ^ ((q ^ (n * M') - 1) / (n * d))
  have hord_ζnd : orderOf uζnd = n * d := by
    rw [orderOf_pow' gb (Nat.div_pos (Nat.le_of_dvd (by omega) hnd_dvd_big) hnd_pos).ne',
      hord_gb, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hnd_dvd_big),
      Nat.div_div_self hnd_dvd_big (by omega)]
  have hζnd_ord : ∀ m : ℕ, (uζnd : kbig).1 ^ m = 1 ↔ n * d ∣ m := fun m => by
    have hu : (uζnd : kbig).1 ^ m = 1 ↔ uζnd ^ m = 1 :=
      ⟨fun h => Units.ext (Subtype.ext h), fun h => congrArg (fun u : kbigˣ => (u : kbig).1) h⟩
    rw [hu, ← orderOf_dvd_iff_pow_eq_one, hord_ζnd]
  let _ : Algebra k kbig :=
    (RingHom.codRestrict ((algebraMap K Ksep).comp (algebraMap k K))
      kbig.toSubring hkbig_k).toAlgebra
  have _ : FiniteDimensional k kbig := ⟨⟨Finset.univ, by simp⟩⟩
  have hdim_kbig : Module.finrank k kbig = n * M' := (Nat.pow_right_injective (by omega : 2 ≤ q))
    ((Module.card_eq_pow_finrank (K := k) (V := kbig)).symm.trans hkbig_card)
  let Pα : k[X] := minpoly k (gb : kbig)
  have hPα_m : Pα.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hPα_irr : Irreducible Pα := minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  have hPα_deg : Pα.natDegree = n * M' := by
    have hgen : IntermediateField.adjoin k ({(gb : kbig)} : Set kbig) = ⊤ :=
      eq_top_iff.mpr fun x _ => by
        by_cases hx0 : x = 0
        · subst hx0; exact IntermediateField.zero_mem _
        · obtain ⟨m, hm⟩ := (isOfFinOrder_of_finite gb).mem_powers_iff_mem_zpowers.mpr
            (hgb (Units.mk0 x hx0))
          have hxm : x = (gb : kbig) ^ m := (congrArg Units.val (hm : gb ^ m = _)).symm
          rw [hxm]; exact pow_mem (IntermediateField.subset_adjoin k _ (Set.mem_singleton _)) m
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := k) (gb : kbig)),
      hgen, IntermediateField.finrank_top', hdim_kbig]
  have hPα_eval : Polynomial.aeval (gb : kbig).1 (Pα.map (algebraMap k K)) = 0 := by
    have h0 := congrArg (Subtype.val : kbig → Ksep) (minpoly.aeval k (gb : kbig))
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, AddSubmonoidClass.coe_finsetSum] at h0
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
    exact (Finset.sum_congr rfl fun _ _ => rfl).trans h0
  exact ⟨w₀, πs, π', (uζnd : kbig).1, gb, Pα, hw₀_mid, hw₀_ne, rfl, hπs_d, hπ'_n, hπ'_nd,
    hgb, hord_gb, (uζnd : kbig).2, hζnd_ord, hPα_m, hPα_deg, hPα_eval,
    (minpoly.eq_of_irreducible_of_monic (irred_map_laurentSeries hPα_m hPα_irr)
      hPα_eval (hPα_m.map _)).symm⟩

private lemma restrict_metacyclic_orders {K Ksep : Type*} [Field K] [Field Ksep]
    [Algebra K Ksep] [IsGalois K Ksep]
    {q n M' d : ℕ} {kmid kbig : Subfield Ksep} (hmid_sub : kmid ≤ kbig)
    (hkmid_mem : ∀ x, x ∈ kmid ↔ x ^ (q ^ M') = x)
    {πs π' ζnd : Ksep} (hπ'_n : π' ^ n = πs) (hζnd_nd : ζnd ^ (n * d) = 1)
    {F₁ : IntermediateField K Ksep} [Normal K F₁]
    (hkbig_F₁ : ∀ x ∈ kbig, x ∈ F₁) (hπ'_F₁ : π' ∈ F₁)
    (F₀ : IntermediateField K Ksep) [Normal K F₀]
    (hF₀_def : F₀ = IntermediateField.adjoin K ((kmid : Set Ksep) ∪ {πs}))
    (h01 : F₀ ≤ F₁)
    (φ₁ τ₁ : F₁ ≃ₐ[K] F₁)
    (hφ₁_pow_big : ∀ (t : ℕ) (x : Ksep) (hx : x ∈ kbig),
      ((φ₁ ^ t) ⟨x, hkbig_F₁ x hx⟩).1 = x ^ (q ^ t))
    (hφ₁_pow_π : ∀ t : ℕ, ((φ₁ ^ t) ⟨π', hπ'_F₁⟩).1 = π')
    (hτ₁_pow_big : ∀ (t : ℕ) (x : Ksep) (hx : x ∈ kbig),
      ((τ₁ ^ t) ⟨x, hkbig_F₁ x hx⟩).1 = x)
    (hτ₁_pow_π : ∀ t : ℕ, ((τ₁ ^ t) ⟨π', hπ'_F₁⟩).1 = ζnd ^ t * π') :
    (restrictAutOfLe h01 φ₁) ^ M' = 1 ∧ (restrictAutOfLe h01 τ₁) ^ d = 1 := by
  let res₀ := restrictAutOfLe h01
  have hpv : ∀ (σ : F₁ ≃ₐ[K] F₁) (t : ℕ) (x : F₀),
      ((res₀ σ ^ t) x).1 = ((σ ^ t) ⟨x.1, h01 x.2⟩).1 := fun σ t x => by
    rw [← map_pow]; exact restrictAutOfLe_apply_val h01 (σ ^ t) x
  have hmem_m : ∀ x ∈ kmid, x ∈ F₀ := fun x hx =>
    hF₀_def ▸ IntermediateField.subset_adjoin K ((kmid : Set Ksep) ∪ {πs}) (Or.inl hx)
  have hmem_p : πs ∈ F₀ :=
    hF₀_def ▸ IntermediateField.subset_adjoin K ((kmid : Set Ksep) ∪ {πs}) (Or.inr rfl)
  have aut0_ext : ∀ σ : F₀ ≃ₐ[K] F₀,
      (∀ (x : Ksep) (hx : x ∈ kmid), σ ⟨x, hmem_m x hx⟩ = ⟨x, hmem_m x hx⟩) →
      σ ⟨πs, hmem_p⟩ = ⟨πs, hmem_p⟩ → σ = 1 := fun σ h1 h2 => by
    let Eeq : IntermediateField K F₀ :=
      { AlgHom.equalizer σ.toAlgHom (AlgHom.id K F₀) with
        inv_mem' := fun {z} (hz : σ z = z) => by change σ z⁻¹ = z⁻¹; rw [map_inv₀, hz] }
    have hsub : F₀ ≤ Eeq.map F₀.val := by
      conv_lhs => rw [hF₀_def]
      rw [IntermediateField.adjoin_le_iff]
      intro x hx; rcases hx with hx | hxp
      · exact ⟨⟨x, hmem_m x hx⟩, h1 x hx, rfl⟩
      · rw [hxp]; exact ⟨⟨πs, hmem_p⟩, h2, rfl⟩
    ext y; obtain ⟨y', hy', hyeq⟩ := hsub y.2
    have hy1 : σ y' = y' := hy'
    rw [← (Subtype.ext hyeq : y' = y), hy1]; rfl
  have hπeq : (⟨πs, h01 hmem_p⟩ : F₁) = ⟨π', hπ'_F₁⟩ ^ n := Subtype.ext hπ'_n.symm
  refine ⟨aut0_ext _
    (fun x hx => Subtype.ext ((hpv φ₁ M' _).trans
      ((hφ₁_pow_big M' x (hmid_sub hx)).trans ((hkmid_mem x).mp hx))))
    (Subtype.ext (by
      rw [hpv, hπeq, map_pow]
      change (((φ₁ ^ M') ⟨π', hπ'_F₁⟩).1) ^ n = πs
      rw [hφ₁_pow_π M', hπ'_n])),
    aut0_ext _
    (fun x hx => Subtype.ext ((hpv τ₁ d _).trans (hτ₁_pow_big d x (hmid_sub hx))))
    (Subtype.ext (by
      rw [hpv, hπeq, map_pow]
      change (((τ₁ ^ d) ⟨π', hπ'_F₁⟩).1) ^ n = πs
      rw [hτ₁_pow_π d, mul_pow, ← pow_mul, mul_comm d n, hζnd_nd, one_mul, hπ'_n]))⟩

private lemma subext_const_kummer_normal {k Ksep : Type*} [Field k] [Fintype k] [Field Ksep]
    [Algebra (LaurentSeries k) Ksep] [IsSepClosed Ksep]
    {n d M' : ℕ} (hn : 0 < n) (hd : 0 < d) (hM' : 0 < M')
    (hnd_dvd_M' : n * d ∣ Fintype.card k ^ M' - 1)
    {kmid : Subfield (Ksep)}
    (hkmid_mem : ∀ x, x ∈ kmid ↔ x ^ (Fintype.card k ^ M') = x)
    {ζnd πs : Ksep}
    (hζnd_ord : ∀ t : ℕ, ζnd ^ t = 1 ↔ n * d ∣ t)
    (hπs_d : πs ^ d = algebraMap (LaurentSeries k) (Ksep)
      (algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X))
    [FiniteDimensional (LaurentSeries k)
      (IntermediateField.adjoin (LaurentSeries k) ((kmid : Set _) ∪ {πs}))] :
    Normal (LaurentSeries k)
      (IntermediateField.adjoin (LaurentSeries k) ((kmid : Set _) ∪ {πs})) := by
  let q := Fintype.card k
  have hq : 1 < q := Fintype.one_lt_card
  let ζd := ζnd ^ n
  have hζd_d : ζd ^ d = 1 := by dsimp only [ζd]; rw [← pow_mul, (hζnd_ord (n * d)).mpr dvd_rfl]
  have hζd_mid : ζd ∈ kmid := (hkmid_mem ζd).mpr (by
    obtain ⟨t, ht⟩ := dvd_trans (dvd_mul_left d n) hnd_dvd_M'
    calc ζd ^ (q ^ M') = ζd ^ (q ^ M' - 1 + 1) := by
          congr 1; have := Nat.one_le_pow M' q (by omega); omega
      _ = ζd := by rw [pow_succ, ht, pow_mul, hζd_d, one_pow, one_mul])
  exact normal_of_const_kummer hM' hd
    (fun r hr => IntermediateField.subset_adjoin _ _ (Or.inl ((hkmid_mem r).mpr hr)))
    (IntermediateField.subset_adjoin _ _ (Or.inl hζd_mid))
    (IntermediateField.subset_adjoin _ _ (Or.inr rfl))
    (fun t => by dsimp only [ζd]; rw [← pow_mul, hζnd_ord, Nat.mul_dvd_mul_iff_left hn])
    hπs_d (IntermediateField.adjoin_le_iff.mpr fun x hx => by
      rcases hx with hx | hxp
      · exact IntermediateField.subset_adjoin _ _ (Or.inl ((hkmid_mem x).mp hx))
      · rw [hxp]; exact IntermediateField.subset_adjoin _ _ (Or.inr rfl))

private lemma top_const_kummer_ext {k Ksep : Type*} [Field k] [Fintype k] [Field Ksep]
    [Algebra (PowerSeries k) Ksep] [Algebra (LaurentSeries k) Ksep]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) Ksep]
    [IsSepClosed Ksep] [Algebra.IsSeparable (LaurentSeries k) Ksep]
    {L m : ℕ} (hL : 0 < L) (hm : 0 < m)
    {kbig : Subfield (Ksep)} (hfbig : Fintype kbig)
    (hkbig_mem : ∀ x, x ∈ kbig ↔ x ^ (Fintype.card k ^ L) = x)
    (hkbig_card : @Fintype.card kbig hfbig = Fintype.card k ^ L)
    (gb : kbigˣ) (hgb : ∀ u : kbigˣ, u ∈ Subgroup.zpowers gb)
    (hord_gb : orderOf gb = Fintype.card k ^ L - 1)
    {Pα : k[X]} (hPα_m : Pα.Monic) (hPα_deg : Pα.natDegree = L)
    (hPα_eval : Polynomial.aeval (gb : kbig).1 (Pα.map (algebraMap k (LaurentSeries k))) = 0)
    (hmin_αK : minpoly (LaurentSeries k) (gb : kbig).1 = Pα.map (algebraMap k (LaurentSeries k)))
    {ζnd π' : Ksep}
    (hζnd_big : ζnd ∈ kbig) (hζnd_ord : ∀ t : ℕ, ζnd ^ t = 1 ↔ m ∣ t)
    (hπ'_nd : π' ^ m = algebraMap (LaurentSeries k) (Ksep)
      (algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X)) :
    ∃ (F₁ : IntermediateField (LaurentSeries k) (Ksep))
      (_ : FiniteDimensional (LaurentSeries k) F₁) (_ : Normal (LaurentSeries k) F₁)
      (hkbig_F₁ : ∀ x ∈ kbig, x ∈ F₁) (hπ'_F₁ : π' ∈ F₁)
      (φ₁ τ₁ : F₁ ≃ₐ[LaurentSeries k] F₁),
      (∀ (t : ℕ) (x : Ksep) (hx : x ∈ kbig),
        ((φ₁ ^ t) ⟨x, hkbig_F₁ x hx⟩).1 = x ^ (Fintype.card k ^ t)) ∧
      (∀ t : ℕ, ((φ₁ ^ t) ⟨π', hπ'_F₁⟩).1 = π') ∧
      (∀ (t : ℕ) (x : Ksep) (hx : x ∈ kbig),
        ((τ₁ ^ t) ⟨x, hkbig_F₁ x hx⟩).1 = x) ∧
      (∀ t : ℕ, ((τ₁ ^ t) ⟨π', hπ'_F₁⟩).1 = ζnd ^ t * π') ∧
      φ₁ ^ L = 1 ∧ τ₁ ^ m = 1 ∧ φ₁ * τ₁ * φ₁⁻¹ = τ₁ ^ Fintype.card k ∧
      Function.Bijective (fun pt : Fin L × Fin m => φ₁ ^ pt.1.1 * τ₁ ^ pt.2.1) := by
  let K := LaurentSeries k
  let _ : Fintype kbig := hfbig
  let _ : DecidableEq kbig := Classical.decEq kbig
  let α : Ksep := (gb : kbig).1
  let U₁ : IntermediateField K Ksep := IntermediateField.adjoin K ({α} : Set Ksep)
  have hkbig_U₁ : ∀ x ∈ kbig, x ∈ U₁ := fun x hx => by
    by_cases hx0 : x = 0
    · rw [hx0]; exact U₁.zero_mem
    · obtain ⟨t, ht⟩ := (isOfFinOrder_of_finite gb).mem_powers_iff_mem_zpowers.mpr
        (hgb (Units.mk0 ⟨x, hx⟩ fun h => hx0 (congrArg Subtype.val h)))
      have hxt : x = α ^ t := (congrArg (fun u : kbigˣ => (u : kbig).1) (ht : gb ^ t = _)).symm
      rw [hxt]; exact pow_mem (IntermediateField.subset_adjoin K ({α} : Set Ksep) rfl) t
  have hα_int : IsIntegral K α := ⟨Pα.map (algebraMap k K), hPα_m.map _, hPα_eval⟩
  have hU₁_dim : Module.finrank K U₁ = L := by
    rw [IntermediateField.adjoin.finrank hα_int, hmin_αK, hPα_m.natDegree_map, hPα_deg]
  have _ : FiniteDimensional K U₁ := IntermediateField.adjoin.finiteDimensional hα_int
  let F₁ : IntermediateField K Ksep := IntermediateField.adjoin K ({α, π'} : Set Ksep)
  have hπ'_F₁ : π' ∈ F₁ := IntermediateField.subset_adjoin K ({α, π'} : Set Ksep) (Or.inr rfl)
  have hU₁_F₁ : U₁ ≤ F₁ := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
    (IntermediateField.subset_adjoin K ({α, π'} : Set Ksep) (Or.inl rfl)))
  have hkbig_F₁ : ∀ x ∈ kbig, x ∈ F₁ := fun x hx => hU₁_F₁ (hkbig_U₁ x hx)
  let XK : K := algebraMap (PowerSeries k) K PowerSeries.X
  have hπ'_intK : IsIntegral K π' :=
    ⟨Polynomial.X ^ m - Polynomial.C XK, Polynomial.monic_X_pow_sub_C XK hm.ne', by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        hπ'_nd, sub_self]⟩
  have _ : FiniteDimensional K F₁ := IntermediateField.finiteDimensional_adjoin fun x hx => by
    rcases hx with hxa | hxp
    · rw [hxa]; exact hα_int
    · rw [hxp]; exact hπ'_intK
  have hF₁_dim : Module.finrank K F₁ = L * m :=
    const_kummer_finrank hL hm hfbig hkbig_mem hkbig_card hπ'_nd hU₁_dim hkbig_F₁
  have _ : Normal K F₁ := normal_of_const_kummer hL hm
    (fun r hr => hkbig_F₁ r ((hkbig_mem r).mpr hr)) (hkbig_F₁ ζnd hζnd_big) hπ'_F₁
    hζnd_ord hπ'_nd (IntermediateField.adjoin_le_iff.mpr fun z hz => by
      rcases hz with hza | hzp
      · rw [hza]
        exact IntermediateField.subset_adjoin K _ (Or.inl ((hkbig_mem α).mp (gb : kbig).2))
      · rw [hzp]; exact IntermediateField.subset_adjoin K _ (Or.inr rfl))
  obtain ⟨φ₁, τ₁, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    const_kummer_metacyclic_auts hL hm hfbig hkbig_mem gb hgb hord_gb hPα_m hPα_eval hmin_αK
      (fun h => PowerSeries.X_ne_zero
        ((IsFractionRing.injective (PowerSeries k) K) (h.trans (map_zero _).symm)))
      hζnd_big hζnd_ord hπ'_nd F₁ rfl hU₁_dim hF₁_dim hkbig_F₁ hπ'_F₁
  exact ⟨F₁, inferInstance, inferInstance, hkbig_F₁, hπ'_F₁, φ₁, τ₁,
    h1, h2, h3, h4, h5, h6, h7, h8⟩

private lemma pow_fix_of_mul {R : Type*} [Monoid R] {x : R} {q M' : ℕ}
    (hx : x ^ (q ^ M') = x) (n : ℕ) : x ^ (q ^ (n * M')) = x := by
  rw [mul_comm n M', pow_mul]
  induction n with
  | zero => rw [pow_zero, pow_one]
  | succ n ih => rw [pow_succ, pow_mul, ih, hx]

private lemma mid_const_kummer_ext {k Ksep : Type*} [Field k] [Fintype k] [Field Ksep]
    [Algebra (PowerSeries k) Ksep] [Algebra (LaurentSeries k) Ksep]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) Ksep]
    [IsSepClosed Ksep] [Algebra.IsSeparable (LaurentSeries k) Ksep] [Normal (LaurentSeries k) Ksep]
    (Et : IntermediateField (LaurentSeries k) (Ksep))
    [FiniteDimensional (LaurentSeries k) Et]
    {M d M' n : ℕ} (hM : 0 < M) (hd : 0 < d) (hM' : 0 < M') (hn : 0 < n)
    (hqM_dvd_M' : Fintype.card k ^ M - 1 ∣ Fintype.card k ^ M' - 1)
    (hnd_dvd_M' : n * d ∣ Fintype.card k ^ M' - 1)
    (hEt_dim : Module.finrank (LaurentSeries k) Et = M * d)
    (ζ₀ π₁ : integralClosure (PowerSeries k) Et)
    (hζ₀1 : ζ₀ ^ (Fintype.card k ^ M - 1) = 1) (hπ₁_irr : Irreducible π₁)
    (hπ₁_eq : ζ₀ * π₁ ^ d =
      algebraMap (PowerSeries k) (integralClosure (PowerSeries k) Et) PowerSeries.X)
    {kmid kbig : Subfield (Ksep)}
    (hmid_sub : kmid ≤ kbig)
    (hkmid_mem : ∀ x, x ∈ kmid ↔ x ^ (Fintype.card k ^ M') = x)
    {w₀ πs π' ζnd : Ksep}
    (hw₀_mid : w₀ ∈ kmid) (hw₀_ne : w₀ ≠ 0) (hπs_def : πs = w₀ * ((π₁ : Et) : _))
    (hπs_d : πs ^ d = algebraMap (LaurentSeries k) (Ksep)
      (algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X))
    (hπ'_n : π' ^ n = πs)
    (hζnd_ord : ∀ t : ℕ, ζnd ^ t = 1 ↔ n * d ∣ t) (hζnd_nd : ζnd ^ (n * d) = 1)
    (F₁ : IntermediateField (LaurentSeries k) (Ksep))
    [FiniteDimensional (LaurentSeries k) F₁] [Normal (LaurentSeries k) F₁]
    (hkbig_F₁ : ∀ x ∈ kbig, x ∈ F₁) (hπ'_F₁ : π' ∈ F₁)
    (φ₁ τ₁ : F₁ ≃ₐ[LaurentSeries k] F₁)
    (hφ₁_pow_big : ∀ (t : ℕ) (x : _) (hx : x ∈ kbig),
      ((φ₁ ^ t) ⟨x, hkbig_F₁ x hx⟩).1 = x ^ (Fintype.card k ^ t))
    (hφ₁_pow_π : ∀ t : ℕ, ((φ₁ ^ t) ⟨π', hπ'_F₁⟩).1 = π')
    (hτ₁_pow_big : ∀ (t : ℕ) (x : _) (hx : x ∈ kbig),
      ((τ₁ ^ t) ⟨x, hkbig_F₁ x hx⟩).1 = x)
    (hτ₁_pow_π : ∀ t : ℕ, ((τ₁ ^ t) ⟨π', hπ'_F₁⟩).1 = ζnd ^ t * π') :
    let K := LaurentSeries k
    ∃ (F₀ : IntermediateField K Ksep) (_ : FiniteDimensional K F₀) (_ : Normal K F₀),
      Et ≤ F₀ ∧ F₀ ≤ F₁ ∧
      ∃ res₀ : (F₁ ≃ₐ[K] F₁) →* (F₀ ≃ₐ[K] F₀),
        (∀ σ : Ksep ≃ₐ[K] Ksep,
          res₀ (AlgEquiv.restrictNormalHom F₁ σ) = AlgEquiv.restrictNormalHom F₀ σ) ∧
        (res₀ φ₁) ^ M' = 1 ∧ (res₀ τ₁) ^ d = 1 := by
  intro K
  let F₀ : IntermediateField K Ksep := IntermediateField.adjoin K ((kmid : Set Ksep) ∪ {πs})
  have h01 : F₀ ≤ F₁ := IntermediateField.adjoin_le_iff.mpr fun x hx => by
    rcases hx with hx | hxp
    · exact hkbig_F₁ x (hmid_sub hx)
    · rw [hxp, ← hπ'_n]; exact pow_mem hπ'_F₁ n
  have _ : FiniteDimensional K F₀ := finDim_of_le h01
  have _ : Normal K F₀ :=
    subext_const_kummer_normal hn hd hM' hnd_dvd_M' hkmid_mem hζnd_ord hπs_d
  have hπ₁_F₀ : ((π₁ : Et) : Ksep) ∈ F₀ := by
    rw [show ((π₁ : Et) : Ksep) = w₀⁻¹ * πs by rw [hπs_def, inv_mul_cancel_left₀ hw₀_ne]]
    exact F₀.mul_mem (F₀.inv_mem (IntermediateField.subset_adjoin K _ (Or.inl hw₀_mid)))
      (IntermediateField.subset_adjoin K _ (Or.inr rfl))
  have hEt0 : Et ≤ F₀ := tame_le_const_kummer Et F₀ hM hd hqM_dvd_M' hEt_dim
    ζ₀ π₁ hζ₀1 hπ₁_irr hπ₁_eq hπ₁_F₀
    (fun r hr => IntermediateField.subset_adjoin K _ (Or.inl ((hkmid_mem r).mpr hr)))
  have _ : IsGalois K Ksep := IsGalois.mk
  obtain ⟨hφ₀, hτ₀⟩ := restrict_metacyclic_orders hmid_sub hkmid_mem hπ'_n hζnd_nd
    hkbig_F₁ hπ'_F₁ F₀ rfl h01 φ₁ τ₁ hφ₁_pow_big hφ₁_pow_π hτ₁_pow_big hτ₁_pow_π
  exact ⟨F₀, inferInstance, inferInstance, hEt0, h01, restrictAutOfLe h01,
    restrictAutOfLe_comp h01, hφ₀, hτ₀⟩

private lemma embed_split_metacyclic {k Ksep : Type*} [Field k] [Fintype k] [Field Ksep]
    [Algebra (PowerSeries k) Ksep] [Algebra (LaurentSeries k) Ksep]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) Ksep]
    [IsSepClosed Ksep] [Algebra.IsSeparable (LaurentSeries k) Ksep] [Normal (LaurentSeries k) Ksep]
    (hq3 : 3 ≤ Fintype.card k)
    (Et : IntermediateField (LaurentSeries k) (Ksep))
    [FiniteDimensional (LaurentSeries k) Et] [Normal (LaurentSeries k) Et]
    {M d : ℕ} (hM : 0 < M) (hd : 0 < d)
    (hcop_qd : Nat.Coprime (Fintype.card k) d)
    (hEt_dim : Module.finrank (LaurentSeries k) Et = M * d)
    (ζ₀ π₁ : integralClosure (PowerSeries k) Et)
    (hζ₀1 : ζ₀ ^ (Fintype.card k ^ M - 1) = 1)
    (hπ₁_irr : Irreducible (π₁ : integralClosure (PowerSeries k) Et))
    (hπ₁_eq : ζ₀ * π₁ ^ d =
      algebraMap (PowerSeries k) (integralClosure (PowerSeries k) Et) PowerSeries.X) :
    let K := LaurentSeries k
    let q := Fintype.card k
    let n := q - 1
    ∃ (F₀ F₁ : IntermediateField K Ksep)
      (_ : FiniteDimensional K F₀) (_ : Normal K F₀)
      (_ : FiniteDimensional K F₁) (_ : Normal K F₁)
      (_ : Et ≤ F₀) (_ : F₀ ≤ F₁)
      (M' : ℕ) (_ : 0 < M')
      (φ₁ τ₁ : F₁ ≃ₐ[K] F₁)
      (res₀ : (F₁ ≃ₐ[K] F₁) →* (F₀ ≃ₐ[K] F₀)),
      (∀ σ : Ksep ≃ₐ[K] Ksep,
        res₀ (AlgEquiv.restrictNormalHom F₁ σ) = AlgEquiv.restrictNormalHom F₀ σ) ∧
      φ₁ ^ (n * M') = 1 ∧ τ₁ ^ (n * d) = 1 ∧ φ₁ * τ₁ * φ₁⁻¹ = τ₁ ^ q ∧
      Function.Bijective (fun p : Fin (n * M') × Fin (n * d) => φ₁ ^ p.1.1 * τ₁ ^ p.2.1) ∧
      (res₀ φ₁) ^ M' = 1 ∧ (res₀ τ₁) ^ d = 1 := by
  intro K _ _
  set q := Fintype.card k
  set n := q - 1
  let R := PowerSeries k
  have hn_pos : 0 < n := by omega
  obtain ⟨M', hM'_pos, hqM_dvd_M', hnd_dvd_M', hnd_dvd_big, hd_qM_dvd⟩ :=
    embed_metacyclic_arith hq3 hM hd hcop_qd
  have hnM'_pos : 0 < n * M' := Nat.mul_pos hn_pos hM'_pos
  have hnd_pos : 0 < n * d := Nat.mul_pos hn_pos hd
  obtain ⟨kmid, hfmid, hkmid_mem, hkmid_card, _⟩ :=
    const_subfield_ksep (k := k) (Ksep := Ksep) hM'_pos
  obtain ⟨kbig, hfbig, hkbig_mem, hkbig_card, hkbig_k⟩ :=
    const_subfield_ksep (k := k) (Ksep := Ksep) hnM'_pos
  let _ : Fintype kbig := hfbig
  have hmid_sub : kmid ≤ kbig := fun x hx =>
    (hkbig_mem x).mpr (pow_fix_of_mul ((hkmid_mem x).mp hx) n)

  obtain ⟨w₀, πs, π', ζnd, gb, Pα, hw₀_mid, hw₀_ne, hπs_def, hπs_d, hπ'_n, hπ'_nd,
      hgb, hord_gb, hζnd_big, hζnd_pow_eq_one, hPα_m, hPα_deg, hPα_eval, hmin_αK⟩ :=
    kummer_root_and_gen hq3 hM hd hM'_pos hqM_dvd_M' hd_qM_dvd hnd_dvd_big
      hfmid hfbig hkmid_mem hkmid_card hkbig_card hkbig_k
      (ζs := ((ζ₀ : Et) : Ksep)) (π1s := ((π₁ : Et) : Ksep))
      (by
        change (((ζ₀ ^ (q ^ M - 1) : integralClosure R Et) : Et) : Ksep) = 1
        rw [hζ₀1]; rfl)
      (by
        have h := congrArg (fun z : integralClosure R Et => ((z : Et) : Ksep)) hπ₁_eq
        change ((ζ₀ : Et) : Ksep) * ((π₁ : Et) : Ksep) ^ d =
          ((algebraMap R Et PowerSeries.X : Et) : Ksep) at h
        rw [h, IsScalarTower.algebraMap_apply R K Et]; rfl)
  have hζnd_nd : ζnd ^ (n * d) = 1 := (hζnd_pow_eq_one (n * d)).mpr dvd_rfl
  obtain ⟨F₁, hF₁_fd, hF₁_norm, hkbig_F₁, hπ'_F₁, φ₁, τ₁, hφ₁_pow_big, hφ₁_pow_π,
      hτ₁_pow_big, hτ₁_pow_π, hφ₁_ord, hτ₁_ord, hconj₁, hbij₁⟩ :=
    top_const_kummer_ext hnM'_pos hnd_pos hfbig hkbig_mem hkbig_card gb hgb hord_gb
      hPα_m hPα_deg hPα_eval hmin_αK hζnd_big hζnd_pow_eq_one hπ'_nd
  have _ : FiniteDimensional K F₁ := hF₁_fd
  have _ : Normal K F₁ := hF₁_norm
  obtain ⟨F₀, hF₀_fd, hF₀_norm, hEt0, h01, res₀, hres₀_comp, hφ₀_ord, hτ₀_ord⟩ :=
    mid_const_kummer_ext Et hM hd hM'_pos hn_pos hqM_dvd_M' hnd_dvd_M' hEt_dim
      ζ₀ π₁ hζ₀1 hπ₁_irr hπ₁_eq hmid_sub hkmid_mem hw₀_mid hw₀_ne hπs_def hπs_d
      hπ'_n hζnd_pow_eq_one hζnd_nd F₁ hkbig_F₁ hπ'_F₁ φ₁ τ₁
      hφ₁_pow_big hφ₁_pow_π hτ₁_pow_big hτ₁_pow_π
  exact ⟨F₀, F₁, hF₀_fd, hF₀_norm, hF₁_fd, hF₁_norm, hEt0, h01, M', hM'_pos,
    φ₁, τ₁, res₀, hres₀_comp, hφ₁_ord, hτ₁_ord, hconj₁, hbij₁, hφ₀_ord, hτ₀_ord⟩

private lemma restrictNormalHom_locallyConstant {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] (E : IntermediateField K L)
    [FiniteDimensional K E] [Normal K E] :
    IsLocallyConstant (AlgEquiv.restrictNormalHom E : (L ≃ₐ[K] L) → (E ≃ₐ[K] E)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  have hopen : IsOpen (E.fixingSubgroup : Set (L ≃ₐ[K] L)) := E.fixingSubgroup_isOpen
  have hnhd : (fun τ => σ⁻¹ * τ) ⁻¹' (E.fixingSubgroup : Set (L ≃ₐ[K] L)) ∈ nhds σ :=
    (continuous_const_mul σ⁻¹).continuousAt (by simp [hopen.mem_nhds E.fixingSubgroup.one_mem])
  filter_upwards [hnhd] with τ hτ
  change σ⁻¹ * τ ∈ E.fixingSubgroup at hτ
  rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv] at hτ
  exact (inv_mul_eq_one.mp hτ).symm

private lemma fin_cob_mul_assoc {A : Type*} [CommGroup A] (x a₁ a₂ a₃ b₁ b₂ b₃ : A) :
    x * (a₁ * a₂ * a₃⁻¹) * (b₁ * b₂ * b₃⁻¹) =
      x * ((a₁ * b₁) * (a₂ * b₂) * (a₃ * b₃)⁻¹) := by
  rw [mul_inv_rev, mul_assoc]; congr 1
  calc a₁ * a₂ * a₃⁻¹ * (b₁ * b₂ * b₃⁻¹)
      = a₁ * (a₂ * (a₃⁻¹ * (b₁ * (b₂ * b₃⁻¹)))) := by simp only [mul_assoc]
    _ = a₁ * (b₁ * (a₂ * (b₂ * (b₃⁻¹ * a₃⁻¹)))) := by
        rw [mul_left_comm a₃⁻¹ b₁, mul_left_comm a₂ b₁, mul_left_comm a₃⁻¹ b₂, mul_comm a₃⁻¹ b₃⁻¹]
    _ = a₁ * b₁ * (a₂ * b₂) * (b₃⁻¹ * a₃⁻¹) := by simp only [mul_assoc]

private lemma scalarHom_inj {k : Type*} [Field k] {n : ℕ} (hn : 0 < n) :
    Function.Injective (OMA.S_mo_317033.scalarHom k n) := fun a b hab => by
  let i₀ : Fin n := ⟨0, hn⟩
  exact Units.ext ((Matrix.diagonal_apply_eq (fun _ : Fin n => (a : k)) i₀).symm.trans
    ((congrArg (fun M : Matrix (Fin n) (Fin n) k => M i₀ i₀) (congrArg Units.val hab)).trans
      (Matrix.diagonal_apply_eq (fun _ : Fin n => (b : k)) i₀)))

private lemma connectingMap_mk_of_fin_lift {k Γ₁ : Type*} [Field k] [Fintype k] [Group Γ₁]
    {n : ℕ} (hn : 0 < n)
    (rF₁ : OMA.S_mo_317033.AbsGal k →* Γ₁) (hrF₁_lc : IsLocallyConstant rF₁)
    (s₁ : Γ₁ → Matrix.GeneralLinearGroup (Fin n) k) (fρ : Γ₁ → Γ₁ → kˣ)
    (hs₁_mul : ∀ g₁ g₂ : Γ₁, s₁ g₁ * s₁ g₂ =
      OMA.S_mo_317033.scalarHom k n (fρ g₁ g₂) * s₁ (g₁ * g₂))
    (f : OMA.S_mo_317033.Z2Units k)
    (b_rem : OMA.S_mo_317033.AbsGal k → kˣ) (hb_rem_lc : IsLocallyConstant b_rem)
    (hrem : ∀ σ τ : OMA.S_mo_317033.AbsGal k,
      f.1 σ τ = fρ (rF₁ σ) (rF₁ τ) * OMA.S_mo_317033.coboundary2 b_rem σ τ) :
    ∃ c : OMA.S_mo_317033.H1PGL k n,
      OMA.S_mo_317033.connectingMap k n hn c = Quot.mk _ f := by
  let πPGL := QuotientGroup.mk' (OMA.S_mo_317033.scalarSubgroup k n)
  let c : OMA.S_mo_317033.Z1PGL k n :=
    ⟨fun σ => πPGL (s₁ (rF₁ σ)), hrF₁_lc.comp fun g => πPGL (s₁ g), fun σ τ => by
      dsimp only; rw [map_mul rF₁]
      have hm := congrArg πPGL (hs₁_mul (rF₁ σ) (rF₁ τ))
      have hsc : πPGL (OMA.S_mo_317033.scalarHom k n (fρ (rF₁ σ) (rF₁ τ))) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨fρ (rF₁ σ) (rF₁ τ), rfl⟩
      rw [map_mul, map_mul, hsc, one_mul] at hm
      exact hm.symm⟩
  refine ⟨Quot.mk _ c, Quot.sound ?_⟩
  let sec := fun x => (OMA.S_mo_317033.pglSection k n x).1
  have hsec : ∀ x, πPGL (sec x) = x := fun x => (OMA.S_mo_317033.pglSection k n x).2
  have hdisc : ∀ g : Γ₁,
      s₁ g * (sec (πPGL (s₁ g)))⁻¹ ∈ OMA.S_mo_317033.scalarSubgroup k n := fun g =>
    (QuotientGroup.eq_one_iff _).mp (by
      change πPGL (s₁ g * (sec (πPGL (s₁ g)))⁻¹) = 1
      rw [map_mul, map_inv, hsec, mul_inv_cancel])
  let bsec : Γ₁ → kˣ := fun g => (hdisc g).choose
  have hbsec : ∀ g : Γ₁, s₁ g = OMA.S_mo_317033.scalarHom k n (bsec g) * sec (πPGL (s₁ g)) :=
    fun g => eq_mul_of_mul_inv_eq (hdisc g).choose_spec.symm
  have hinj_sc : Function.Injective (OMA.S_mo_317033.scalarHom k n) :=
    scalarHom_inj hn
  have hcomm_sc : ∀ (a : kˣ) (g : Matrix.GeneralLinearGroup (Fin n) k),
      OMA.S_mo_317033.scalarHom k n a * g = g * OMA.S_mo_317033.scalarHom k n a :=
    fun a g => Units.ext (Matrix.scalar_commute (a : k) (fun b => mul_comm _ b) g.1).eq
  have hfρ_conn : ∀ σ τ : OMA.S_mo_317033.AbsGal k,
      fρ (rF₁ σ) (rF₁ τ) =
        (OMA.S_mo_317033.connectingCocycle k n hn c).1 σ τ *
          OMA.S_mo_317033.coboundary2 (fun ρ => bsec (rF₁ ρ)) σ τ := fun σ τ => by
    set fcc := (OMA.S_mo_317033.connectingCocycle k n hn c).1 σ τ
    have hfcc : sec (c.1 σ) * sec (c.1 τ) =
        OMA.S_mo_317033.scalarHom k n fcc * sec (c.1 (σ * τ)) :=
      eq_mul_of_mul_inv_eq (OMA.S_mo_317033.factorSet k n c σ τ).2.symm
    have hs1 : s₁ (rF₁ σ) * s₁ (rF₁ τ) =
        OMA.S_mo_317033.scalarHom k n (fρ (rF₁ σ) (rF₁ τ)) * s₁ (rF₁ (σ * τ)) := by
      rw [map_mul rF₁]; exact hs₁_mul (rF₁ σ) (rF₁ τ)
    rw [hbsec (rF₁ σ), hbsec (rF₁ τ), hbsec (rF₁ (σ * τ))] at hs1
    change OMA.S_mo_317033.scalarHom k n (bsec (rF₁ σ)) * sec (c.1 σ) *
        (OMA.S_mo_317033.scalarHom k n (bsec (rF₁ τ)) * sec (c.1 τ)) =
      OMA.S_mo_317033.scalarHom k n (fρ (rF₁ σ) (rF₁ τ)) *
        (OMA.S_mo_317033.scalarHom k n (bsec (rF₁ (σ * τ))) * sec (c.1 (σ * τ))) at hs1
    have hL : OMA.S_mo_317033.scalarHom k n (bsec (rF₁ σ)) * sec (c.1 σ) *
        (OMA.S_mo_317033.scalarHom k n (bsec (rF₁ τ)) * sec (c.1 τ)) =
        OMA.S_mo_317033.scalarHom k n (bsec (rF₁ σ) * bsec (rF₁ τ) * fcc) *
          sec (c.1 (σ * τ)) := by
      calc OMA.S_mo_317033.scalarHom k n (bsec (rF₁ σ)) * sec (c.1 σ) *
            (OMA.S_mo_317033.scalarHom k n (bsec (rF₁ τ)) * sec (c.1 τ))
          = OMA.S_mo_317033.scalarHom k n (bsec (rF₁ σ)) *
              (sec (c.1 σ) * OMA.S_mo_317033.scalarHom k n (bsec (rF₁ τ))) * sec (c.1 τ) := by
            simp only [mul_assoc]
        _ = OMA.S_mo_317033.scalarHom k n (bsec (rF₁ σ)) *
              OMA.S_mo_317033.scalarHom k n (bsec (rF₁ τ)) * (sec (c.1 σ) * sec (c.1 τ)) := by
            rw [← hcomm_sc]; simp only [mul_assoc]
        _ = OMA.S_mo_317033.scalarHom k n (bsec (rF₁ σ) * bsec (rF₁ τ) * fcc) *
              sec (c.1 (σ * τ)) := by
            rw [hfcc, map_mul, map_mul]; simp only [mul_assoc]
    rw [hL, ← mul_assoc, ← map_mul] at hs1
    have heq : fρ (rF₁ σ) (rF₁ τ) = bsec (rF₁ σ) * bsec (rF₁ τ) * fcc * (bsec (rF₁ (σ * τ)))⁻¹ :=
      eq_mul_inv_iff_mul_eq.mpr (hinj_sc (mul_right_cancel hs1)).symm
    rw [heq]; dsimp only [OMA.S_mo_317033.coboundary2]
    calc bsec (rF₁ σ) * bsec (rF₁ τ) * fcc * (bsec (rF₁ (σ * τ)))⁻¹
        = fcc * (bsec (rF₁ σ) * bsec (rF₁ τ)) * (bsec (rF₁ (σ * τ)))⁻¹ := by
          rw [mul_comm _ fcc]
      _ = fcc * (bsec (rF₁ σ) * bsec (rF₁ τ) * (bsec (rF₁ (σ * τ)))⁻¹) := by
          rw [mul_assoc]
  let btot : OMA.S_mo_317033.AbsGal k → kˣ := fun σ => bsec (rF₁ σ) * b_rem σ
  have hbtot_lc : IsLocallyConstant btot := (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => by
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (hrF₁_lc.comp bsec) σ,
      (IsLocallyConstant.iff_eventually_eq _).mp hb_rem_lc σ] with τ h1 h2
    exact congrArg₂ (· * ·) h1 h2
  refine ⟨btot, hbtot_lc, fun σ τ => ?_⟩
  rw [hrem σ τ, hfρ_conn σ τ]
  exact fin_cob_mul_assoc _ _ _ _ _ _ _

private lemma deflate_transport_to_EtK {k : Type*} [Field k]
    (E EtK : IntermediateField (LaurentSeries k) (SeparableClosure (LaurentSeries k)))
    [FiniteDimensional (LaurentSeries k) E] [Normal (LaurentSeries k) E]
    [Normal (LaurentSeries k) EtK]
    (I₁ : Subgroup (E ≃ₐ[LaurentSeries k] E)) [I₁.Normal]
    (eqvEt : IntermediateField.fixedField I₁ ≃ₐ[LaurentSeries k] EtK)
    (heqvEt_val : ∀ x : IntermediateField.fixedField I₁,
      (eqvEt x : SeparableClosure (LaurentSeries k)) = (x.1 : SeparableClosure (LaurentSeries k)))
    (fbar : ((E ≃ₐ[LaurentSeries k] E) ⧸ I₁) → ((E ≃ₐ[LaurentSeries k] E) ⧸ I₁) → kˣ)
    (hfbar_coc : FinCocycle2 fbar) :
    ∃ ftK : (EtK ≃ₐ[LaurentSeries k] EtK) → (EtK ≃ₐ[LaurentSeries k] EtK) → kˣ,
      FinCocycle2 ftK ∧
      ∀ σ τ : OMA.S_mo_317033.AbsGal k,
        ftK (AlgEquiv.restrictNormalHom EtK σ) (AlgEquiv.restrictNormalHom EtK τ) =
          fbar (QuotientGroup.mk (AlgEquiv.restrictNormalHom E σ))
            (QuotientGroup.mk (AlgEquiv.restrictNormalHom E τ)) := by
  let K := LaurentSeries k
  let Ksep := SeparableClosure K
  let Et := IntermediateField.fixedField I₁
  have _ : IsGalois K E := IsGalois.mk
  let rEEt : (E ≃ₐ[K] E) →* (Et ≃ₐ[K] Et) := AlgEquiv.restrictNormalHom Et
  have hrEEt_ker : rEEt.ker = I₁ :=
    Et.restrictNormalHom_ker.trans (IntermediateField.fixingSubgroup_fixedField I₁)
  let eqvQt : ((E ≃ₐ[K] E) ⧸ I₁) ≃* (Et ≃ₐ[K] Et) :=
    (QuotientGroup.quotientMulEquivOfEq hrEEt_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective rEEt (AlgEquiv.restrictNormalHom_surjective E))
  have hft_mk : ∀ g : E ≃ₐ[K] E, eqvQt.symm (rEEt g) = QuotientGroup.mk g := fun g =>
    eqvQt.injective (by rw [MulEquiv.apply_symm_apply]; rfl)
  let autHom : (EtK ≃ₐ[K] EtK) →* (Et ≃ₐ[K] Et) :=
    { toFun := fun g => (eqvEt.trans g).trans eqvEt.symm
      map_one' := AlgEquiv.ext fun x => eqvEt.symm_apply_apply x
      map_mul' := fun g₁ g₂ => AlgEquiv.ext fun x => by
        change eqvEt.symm (g₁ (g₂ (eqvEt x))) = eqvEt.symm (g₁ (eqvEt (eqvEt.symm (g₂ (eqvEt x)))))
        rw [eqvEt.apply_symm_apply] }
  have hcomp : ∀ σ : OMA.S_mo_317033.AbsGal k,
      autHom (AlgEquiv.restrictNormalHom EtK σ) = rEEt (AlgEquiv.restrictNormalHom E σ) :=
    fun σ => AlgEquiv.ext fun x => by
      let y : EtK := AlgEquiv.restrictNormalHom EtK σ (eqvEt x)
      have hL1 : ((eqvEt.symm y).1 : Ksep) = (y : Ksep) :=
        (heqvEt_val (eqvEt.symm y)).symm.trans
          (congrArg (fun z : EtK => (z : Ksep)) (eqvEt.apply_symm_apply y))
      have hL2 : (y : Ksep) = σ (x.1 : Ksep) :=
        (AlgEquiv.restrictNormal_commutes σ EtK (eqvEt x)).trans (congrArg σ (heqvEt_val x))
      have hR1 : ((rEEt (AlgEquiv.restrictNormalHom E σ) x).1 : Ksep) =
          ((AlgEquiv.restrictNormalHom E σ x.1) : Ksep) :=
        congrArg (fun z : E => (z : Ksep))
          (AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictNormalHom E σ) Et x)
      have hR2 : ((AlgEquiv.restrictNormalHom E σ x.1) : Ksep) = σ (x.1 : Ksep) :=
        AlgEquiv.restrictNormal_commutes σ E x.1
      exact Subtype.ext (Subtype.ext ((hL1.trans hL2).trans (hR1.trans hR2).symm))
  let tr : (EtK ≃ₐ[K] EtK) →* ((E ≃ₐ[K] E) ⧸ I₁) := eqvQt.symm.toMonoidHom.comp autHom
  refine ⟨fun g₁ g₂ => fbar (tr g₁) (tr g₂),
    fun g₁ g₂ g₃ => by simpa only [map_mul] using hfbar_coc (tr g₁) (tr g₂) (tr g₃),
    fun σ τ => ?_⟩
  simp only [tr, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hcomp, hft_mk]

private lemma combine_defl_ext_rem {G ΓE Q Γt Γ₀ Γ₁ : Type*} [Group G] [Group ΓE] [Group Γ₁]
    {k : Type*} [Field k] [TopologicalSpace G]
    (rE : G →* ΓE) (hrE_lc : IsLocallyConstant rE)
    (rF₁ : G →* Γ₁) (hrF₁_lc : IsLocallyConstant rF₁)
    (fval : G → G → kˣ) (fE : ΓE → ΓE → kˣ)
    (hfE_eq : ∀ σ τ, fval σ τ = fE (rE σ) (rE τ))
    (qmk : ΓE → Q) (fbar : Q → Q → kˣ)
    (hcoh_defl : FinCohom2 fE (fun g₁ g₂ => fbar (qmk g₁) (qmk g₂)))
    (ftK : Γt → Γt → kˣ) (rt : G → Γt)
    (hftK_eq : ∀ σ τ, ftK (rt σ) (rt τ) = fbar (qmk (rE σ)) (qmk (rE τ)))
    (r0 : G → Γ₀) (r0t : Γ₀ → Γt) (hr0t : ∀ σ, r0t (r0 σ) = rt σ)
    (res₀ : Γ₁ → Γ₀) (hres₀ : ∀ σ, res₀ (rF₁ σ) = r0 σ)
    (fρ : Γ₁ → Γ₁ → kˣ)
    (hcoh_ext : FinCohom2 fρ (fun g₁ g₂ => ftK (r0t (res₀ g₁)) (r0t (res₀ g₂)))) :
    ∃ b_rem : G → kˣ, IsLocallyConstant b_rem ∧
      ∀ σ τ : G, fval σ τ = fρ (rF₁ σ) (rF₁ τ) *
        (b_rem σ * b_rem τ * (b_rem (σ * τ))⁻¹) := by
  obtain ⟨bext, hbext⟩ := hcoh_ext
  obtain ⟨bdefl, hbdefl⟩ := finCohom2_symm hcoh_defl
  refine ⟨fun σ => bext (rF₁ σ) * bdefl (rE σ),
    (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_, fun σ τ => ?_⟩
  · filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (hrF₁_lc.comp bext) σ,
      (IsLocallyConstant.iff_eventually_eq _).mp (hrE_lc.comp bdefl) σ] with τ h1 h2
    exact congrArg₂ (· * ·) h1 h2
  · have h1 : fE (rE σ) (rE τ) = fbar (qmk (rE σ)) (qmk (rE τ)) *
        (bdefl (rE σ) * bdefl (rE τ) * (bdefl (rE (σ * τ)))⁻¹) := by
      simpa only [finCob2, map_mul rE] using hbdefl (rE σ) (rE τ)
    have h2 : fbar (qmk (rE σ)) (qmk (rE τ)) = ftK (r0t (res₀ (rF₁ σ))) (r0t (res₀ (rF₁ τ))) := by
      rw [hres₀, hres₀, hr0t, hr0t, hftK_eq]
    have h3 : ftK (r0t (res₀ (rF₁ σ))) (r0t (res₀ (rF₁ τ))) = fρ (rF₁ σ) (rF₁ τ) *
        (bext (rF₁ σ) * bext (rF₁ τ) * (bext (rF₁ (σ * τ)))⁻¹) := by
      have hbe : ftK (r0t (res₀ (rF₁ σ))) (r0t (res₀ (rF₁ τ))) =
        fρ (rF₁ σ) (rF₁ τ) * finCob2 bext (rF₁ σ) (rF₁ τ) := hbext (rF₁ σ) (rF₁ τ)
      dsimp only [finCob2] at hbe; rw [map_mul rF₁]; exact hbe
    rw [hfE_eq, h1, h2, h3]
    exact fin_cob_mul_assoc _ _ _ _ _ _ _

theorem OMA.solution : type_of% @OMA.S_mo_317033.main := by
  intro k _ _ ξ
  obtain ⟨f, rfl⟩ := Quot.exists_rep ξ
  let _ : DecidableEq k := Classical.decEq k
  let K := LaurentSeries k
  let Ksep := SeparableClosure K
  set q := Fintype.card k
  set n := q - 1
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hn : 0 < n := Nat.sub_pos_of_lt hq_gt
  rcases eq_or_lt_of_le (show 2 ≤ q by omega) with hq2 | hq3'
  · have hcu : Fintype.card kˣ = 1 := by rw [Fintype.card_units k]; omega
    have _ : Subsingleton kˣ := Fintype.card_le_one_iff_subsingleton.mp hcu.le
    let c₀ : OMA.S_mo_317033.Z1PGL k n :=
      ⟨fun _ => 1, IsLocallyConstant.const 1, fun _ _ => (one_mul 1).symm⟩
    refine ⟨Quot.mk _ c₀, Quot.sound ⟨fun _ => 1, IsLocallyConstant.const 1,
      fun _ _ => Subsingleton.elim _ _⟩⟩
  have hq3 : 3 ≤ q := by omega
  obtain ⟨E, hEfd, hEnorm, hEfac⟩ := krull_z2_factors f.2.1
  have _ : FiniteDimensional K E := hEfd
  have _ : Normal K E := hEnorm
  let rE : OMA.S_mo_317033.AbsGal k →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
  have hrE_surj : Function.Surjective rE := AlgEquiv.restrictNormalHom_surjective Ksep
  let liftE : (E ≃ₐ[K] E) → OMA.S_mo_317033.AbsGal k := fun g => (hrE_surj g).choose
  have hliftE : ∀ g, rE (liftE g) = g := fun g => (hrE_surj g).choose_spec
  let fE : (E ≃ₐ[K] E) → (E ≃ₐ[K] E) → kˣ := fun g₁ g₂ => f.1 (liftE g₁) (liftE g₂)
  have hfE_eq : ∀ σ τ, f.1 σ τ = fE (rE σ) (rE τ) := fun σ τ =>
    hEfac σ (liftE (rE σ)) τ (liftE (rE τ)) (hliftE _).symm (hliftE _).symm
  have hfE_coc : FinCocycle2 fE := fun g₁ g₂ g₃ => by
    have := f.2.2 (liftE g₁) (liftE g₂) (liftE g₃)
    simpa only [hfE_eq, map_mul, hliftE] using this
  have _ : IsGalois K E := IsGalois.mk
  obtain ⟨I₁, hI₁n, hI₁f, hcop_I₁, M, d, EtK, hEtKfd, hEtKn, eqvEt, ζ₀K, π₁K, heqvEt_val,
    hM, hd, hd_cop_p, hcop_qd, hEtK_dim, hζ₀K1, hπ₁K_irr, hπ₁K_eq⟩ := tame_subextension E
  have _ : FiniteDimensional K EtK := hEtKfd
  have _ : Normal K EtK := hEtKn
  have _ : I₁.Normal := hI₁n
  let _ : DecidableEq (E ≃ₐ[K] E) := Classical.decEq _
  let _ : DecidablePred (· ∈ I₁) := Classical.decPred _
  obtain ⟨fbar, hfbar_coc, hcoh_defl⟩ := h2_deflate_coprime I₁
    (by rw [Fintype.card_units k]; convert hcop_I₁) hfE_coc
  obtain ⟨ftK, hftK_coc, hftK_eq⟩ :=
    deflate_transport_to_EtK E EtK I₁ eqvEt heqvEt_val fbar hfbar_coc
  obtain ⟨F₀, F₁, hfd0, hn0, hfd1, hn1, hEt0, _, M', hM', φ₁, τ₁, res₀, hres₀_comp,
    hφ₁, hτ₁, hconj₁, hbij₁, hφ₀, hτ₀⟩ :=
    embed_split_metacyclic hq3 EtK hM hd hcop_qd hEtK_dim ζ₀K π₁K hζ₀K1 hπ₁K_irr hπ₁K_eq
  have _ : FiniteDimensional K F₀ := hfd0
  have _ : Normal K F₀ := hn0
  have _ : FiniteDimensional K F₁ := hfd1
  have _ : Normal K F₁ := hn1
  let r0t : (F₀ ≃ₐ[K] F₀) →* (EtK ≃ₐ[K] EtK) := restrictAutOfLe hEt0
  let f₀ : (F₀ ≃ₐ[K] F₀) → (F₀ ≃ₐ[K] F₀) → kˣ := fun g₁ g₂ => ftK (r0t g₁) (r0t g₂)
  have hf₀_coc : FinCocycle2 f₀ := fun g₁ g₂ g₃ => by
    simpa only [f₀, map_mul] using hftK_coc (r0t g₁) (r0t g₂) (r0t g₃)
  obtain ⟨s₁, fρ, hs₁_mul, hcoh_ext⟩ :=
    central_ext_surj res₀ hf₀_coc hM' hd hcop_qd hφ₁ hτ₁ hconj₁ hbij₁ hφ₀ hτ₀
  let rF₁ : OMA.S_mo_317033.AbsGal k →* (F₁ ≃ₐ[K] F₁) := AlgEquiv.restrictNormalHom F₁
  have hrF₁_lc : IsLocallyConstant rF₁ := restrictNormalHom_locallyConstant F₁
  have hrE_lc : IsLocallyConstant rE := restrictNormalHom_locallyConstant E
  obtain ⟨b_rem, hbrem_lc, hrem⟩ := combine_defl_ext_rem rE hrE_lc rF₁ hrF₁_lc f.1 fE hfE_eq
    QuotientGroup.mk fbar hcoh_defl ftK (AlgEquiv.restrictNormalHom EtK) hftK_eq
    (AlgEquiv.restrictNormalHom F₀) (fun g => r0t g) (restrictAutOfLe_comp hEt0)
    (fun g => res₀ g) hres₀_comp fρ hcoh_ext
  exact connectingMap_mk_of_fin_lift hn rF₁ hrF₁_lc s₁ fρ hs₁_mul f b_rem hbrem_lc hrem
