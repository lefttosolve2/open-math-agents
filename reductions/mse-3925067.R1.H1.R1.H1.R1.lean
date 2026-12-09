import OMAReductions.R_mse_3925067_R1_H1_R1
import Mathlib

/-!
For a torsion-free class-two group G with Aut(G) isomorphic to (R, +) whose center Z(G)
is 2-divisible, every automorphism is central (phi(g) * g^-1 lies in Z(G)). If the
restriction image of Aut(G) in Aut(Z(G)) had no odd-prime torsion, then every odd-order
root of an inner automorphism would fix Z(G) pointwise, making every commutator m-divisible
in Z(G) for every odd m; combined with 2-divisibility of Z(G) and torsion-freeness, the
divisible part of Z(G) would form a divisible central subgroup containing all commutators,
contradicting the no-container hypothesis. Hence there exists an odd prime p and an
automorphism phi acting with order p on Z(G). Moreover, G/Z(G) cannot be p-divisible,
since otherwise every central automorphism fixing Z(G) would possess a p-th root fixing Z(G).
The two subgoals split on whether Z(G) is p-divisible.
-/

namespace OMA.R_mse_3925067_R1_H1_R1_H1_R1

section Helpers

private lemma aut_central {G : Type} [Group G] (e : MulAut G ≃* Multiplicative ℝ)
    (φ : MulAut G) (g : G) : φ g * g⁻¹ ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro x
  have hcomm : φ * MulAut.conj g = MulAut.conj g * φ :=
    OMA.R_mse_3925067_R1.aut_comm e φ (MulAut.conj g)
  have hconj : ∀ u : G, φ g * u * (φ g)⁻¹ = g * u * g⁻¹ := by
    intro u
    obtain ⟨y, rfl⟩ := φ.surjective u
    have h := congrArg (fun f : MulAut G => f y) hcomm
    simpa [MulAut.conj_apply, map_mul, map_inv] using h
  have h1 := hconj (g⁻¹ * x * g)
  have h2 : φ g * g⁻¹ * x * g * (φ g)⁻¹ = x := by
    calc
      φ g * g⁻¹ * x * g * (φ g)⁻¹ = φ g * (g⁻¹ * x * g) * (φ g)⁻¹ := by group
      _ = g * (g⁻¹ * x * g) * g⁻¹ := h1
      _ = x := by group
  calc
    x * (φ g * g⁻¹) = (φ g * g⁻¹ * x * g * (φ g)⁻¹) * (φ g * g⁻¹) := by rw [h2]
    _ = φ g * g⁻¹ * x := by group

private lemma aut_root {G : Type} [Group G] (e : MulAut G ≃* Multiplicative ℝ)
    (φ : MulAut G) (n : ℕ) (hn : 0 < n) : ∃ ψ : MulAut G, ψ ^ n = φ := by
  refine ⟨e.symm (Multiplicative.ofAdd (Multiplicative.toAdd (e φ) / (n : ℝ))), ?_⟩
  apply e.injective
  rw [map_pow, MulEquiv.apply_symm_apply]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp [hn0]

private lemma pow_apply_of_fix_center {G : Type} [Group G]
    (e : MulAut G ≃* Multiplicative ℝ) (φ : MulAut G)
    (hfix : ∀ z ∈ Subgroup.center G, φ z = z) (n : ℕ) (g : G) :
    (φ ^ n) g = (φ g * g⁻¹) ^ n * g := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : (φ g * g⁻¹) ^ n ∈ Subgroup.center G :=
      (Subgroup.center G).pow_mem (aut_central e φ g) n
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, hfix _ hmem, pow_succ]
    group

private lemma factor_two_pow_mul_odd :
    ∀ n : ℕ, 0 < n → ∃ k r : ℕ, r % 2 = 1 ∧ n = 2 ^ k * r := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hpos
    by_cases heven : n % 2 = 0
    · have hhalf_pos : 0 < n / 2 := by omega
      have hhalf_lt : n / 2 < n := by omega
      obtain ⟨k, r, hrodd, hreq⟩ := ih (n / 2) hhalf_lt hhalf_pos
      refine ⟨k + 1, r, hrodd, ?_⟩
      have hn2 : n = 2 * (n / 2) := by omega
      rw [hn2, hreq, pow_succ']
      ring
    · exact ⟨0, n, by omega, by simp⟩

private lemma center_two_pow_roots {G : Type} [Group G]
    (squares : ∀ z ∈ Subgroup.center G, ∃ w : G, w ∈ Subgroup.center G ∧ w ^ 2 = z)
    (a : ℕ) : ∀ z ∈ Subgroup.center G, ∃ w ∈ Subgroup.center G, w ^ (2 ^ a) = z := by
  induction a with
  | zero => intro z hz; exact ⟨z, hz, by simp⟩
  | succ a ih =>
    intro z hz
    obtain ⟨u, hu, hu2⟩ := squares z hz
    obtain ⟨w, hw, hwa⟩ := ih u hu
    refine ⟨w, hw, ?_⟩
    rw [pow_succ, pow_mul, hwa, hu2]

private lemma exists_odd_prime_restriction_torsion {G : Type} [Group G]
    (e : MulAut G ≃* Multiplicative ℝ)
    (central : ∀ a b c : G, a * b * a⁻¹ * b⁻¹ * c = c * (a * b * a⁻¹ * b⁻¹))
    (torsionfree : ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    (no_container : ¬ ∃ D : Subgroup G, D ≤ Subgroup.center G ∧
      (∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ D) ∧
      ∀ (z : D) (n : ℕ), 0 < n → ∃ w : D, w ^ n = z)
    (squares : ∀ z ∈ Subgroup.center G, ∃ w : G, w ∈ Subgroup.center G ∧ w ^ 2 = z) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ∃ φ : MulAut G,
      (∀ z ∈ Subgroup.center G, (φ ^ p) z = z) ∧ (∃ z ∈ Subgroup.center G, φ z ≠ z) := by
  by_contra hno
  push Not at hno
  have hodd_fix : ∀ r : ℕ, r % 2 = 1 → ∀ φ : MulAut G,
      (∀ z ∈ Subgroup.center G, (φ ^ r) z = z) → ∀ z ∈ Subgroup.center G, φ z = z := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hrodd φ hfix
      by_cases hr1 : r = 1
      · simpa [hr1] using hfix
      · obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr1
        have hp2 : p ≠ 2 := by
          intro h2; subst h2
          rcases hpr with ⟨m, hm⟩
          omega
        rcases hpr with ⟨m, rfl⟩
        have hmodd : m % 2 = 1 := by
          have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
          have hmul : (p * m) % 2 = (p % 2 * (m % 2)) % 2 := Nat.mul_mod p m 2
          rw [hp_odd, one_mul, Nat.mod_mod] at hmul
          omega
        have hm_lt : m < p * m := lt_mul_of_one_lt_left (by omega) hp.one_lt
        have hφm_p : ∀ z ∈ Subgroup.center G, ((φ ^ m) ^ p) z = z := by
          intro z hz
          rw [← pow_mul, mul_comm]
          exact hfix z hz
        have hφm : ∀ z ∈ Subgroup.center G, (φ ^ m) z = z := hno p hp hp2 (φ ^ m) hφm_p
        exact ih m hm_lt hmodd φ hφm
  let D : Subgroup G :=
    { carrier := {z | z ∈ Subgroup.center G ∧ ∀ n : ℕ, 0 < n → ∃ w ∈ Subgroup.center G, w ^ n = z}
      one_mem' := ⟨(Subgroup.center G).one_mem, fun n _ =>
        ⟨1, (Subgroup.center G).one_mem, one_pow n⟩⟩
      mul_mem' := fun {x y} hx hy =>
        ⟨(Subgroup.center G).mul_mem hx.1 hy.1, fun n hn => by
          obtain ⟨u, hu, rfl⟩ := hx.2 n hn
          obtain ⟨v, hv, rfl⟩ := hy.2 n hn
          refine ⟨u * v, (Subgroup.center G).mul_mem hu hv, ?_⟩
          have hcomm : Commute u v := Subgroup.mem_center_iff.mp hv u
          exact hcomm.mul_pow n⟩
      inv_mem' := fun {x} hx =>
        ⟨(Subgroup.center G).inv_mem hx.1, fun n hn => by
          obtain ⟨u, hu, rfl⟩ := hx.2 n hn
          exact ⟨u⁻¹, (Subgroup.center G).inv_mem hu, inv_pow u n⟩⟩ }
  apply no_container
  refine ⟨D, fun _ hz => hz.1, ?_, ?_⟩
  · intro a b
    refine ⟨Subgroup.mem_center_iff.mpr (fun c => (central a b c).symm), fun n hn => ?_⟩
    obtain ⟨k, r, hrodd, rfl⟩ := factor_two_pow_mul_odd n hn
    obtain ⟨ψ, hψ⟩ := aut_root e (MulAut.conj a) r (by omega)
    have hψ_fix : ∀ z ∈ Subgroup.center G, ψ z = z := by
      refine hodd_fix r hrodd ψ fun z hz => ?_
      rw [hψ, MulAut.conj_apply]
      have hcomm := Subgroup.mem_center_iff.mp hz a
      calc a * z * a⁻¹ = z * a * a⁻¹ := by rw [hcomm]
        _ = z := by group
    have hpow := pow_apply_of_fix_center e ψ hψ_fix r b
    rw [hψ, MulAut.conj_apply] at hpow
    have hv_pow : (ψ b * b⁻¹) ^ r = a * b * a⁻¹ * b⁻¹ := by
      calc (ψ b * b⁻¹) ^ r = ((ψ b * b⁻¹) ^ r * b) * b⁻¹ := by group
        _ = a * b * a⁻¹ * b⁻¹ := by rw [← hpow]
    obtain ⟨w, hw, hwk⟩ := center_two_pow_roots squares k (ψ b * b⁻¹) (aut_central e ψ b)
    refine ⟨w, hw, ?_⟩
    rw [pow_mul, hwk, hv_pow]
  · intro z n hn
    obtain ⟨w, hw, hwn⟩ := z.2.2 n hn
    have hwD : w ∈ D := ⟨hw, fun m hm => by
      obtain ⟨u, hu, hunm⟩ := z.2.2 (n * m) (Nat.mul_pos hn hm)
      refine ⟨u, hu, ?_⟩
      have hcomm : Commute (u ^ m) w⁻¹ :=
        Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem hw) (u ^ m)
      have hpow1 : (u ^ m * w⁻¹) ^ n = 1 := by
        rw [hcomm.mul_pow n, ← pow_mul, mul_comm m n, hunm, inv_pow, hwn, mul_inv_cancel]
      have heq1 : u ^ m * w⁻¹ = 1 := torsionfree _ n hn hpow1
      exact mul_inv_eq_one.mp heq1⟩
    exact ⟨⟨w, hwD⟩, Subtype.ext hwn⟩

private lemma pow_mul_mem_center_of_class_two {G : Type} [Group G]
    (central : ∀ a b c : G, a * b * a⁻¹ * b⁻¹ * c = c * (a * b * a⁻¹ * b⁻¹))
    (x y : G) (n : ℕ) : (x * y) ^ n * (x ^ n * y ^ n)⁻¹ ∈ Subgroup.center G := by
  have hcomm : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center G := fun a b =>
    Subgroup.mem_center_iff.mpr fun c => (central a b c).symm
  induction n with
  | zero => simp
  | succ n ih =>
    have hc1 : x ^ n * y * (x ^ n)⁻¹ * y⁻¹ ∈ Subgroup.center G := hcomm (x ^ n) y
    have hmul : (x * y) ^ (n + 1) * (x ^ (n + 1) * y ^ (n + 1))⁻¹ =
        ((x * y) ^ n * (x ^ n * y ^ n)⁻¹) * (x ^ n * y * (x ^ n)⁻¹ * y⁻¹)⁻¹ := by
      have hswap1 : x * (x ^ n * y * (x ^ n)⁻¹ * y⁻¹)⁻¹ = (x ^ n * y * (x ^ n)⁻¹ * y⁻¹)⁻¹ * x :=
        Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem hc1) x
      have hswap2 : ∀ u : G, u * ((x * y) ^ n * (x ^ n * y ^ n)⁻¹) =
          ((x * y) ^ n * (x ^ n * y ^ n)⁻¹) * u :=
        fun u => Subgroup.mem_center_iff.mp ih u
      have hxy : (x * y) ^ n = ((x * y) ^ n * (x ^ n * y ^ n)⁻¹) * (x ^ n * y ^ n) := by group
      have hcomm_xy : y * x ^ n = (x ^ n * y * (x ^ n)⁻¹ * y⁻¹)⁻¹ * (x ^ n * y) := by group
      rw [pow_succ', pow_succ', pow_succ']
      calc
        x * y * (x * y) ^ n * (x * x ^ n * (y * y ^ n))⁻¹
            = x * y * (((x * y) ^ n * (x ^ n * y ^ n)⁻¹) * (x ^ n * y ^ n)) *
                (x * x ^ n * (y * y ^ n))⁻¹ := by rw [← hxy]
        _ = ((x * y) ^ n * (x ^ n * y ^ n)⁻¹) *
              (x * (y * x ^ n) * y ^ n * (x * x ^ n * (y * y ^ n))⁻¹) := by
              rw [← mul_assoc (x * y), hswap2 (x * y)]; group
        _ = ((x * y) ^ n * (x ^ n * y ^ n)⁻¹) *
              ((x * (x ^ n * y * (x ^ n)⁻¹ * y⁻¹)⁻¹) * (x ^ n * y) * y ^ n *
                (x * x ^ n * (y * y ^ n))⁻¹) := by rw [hcomm_xy]; group
        _ = ((x * y) ^ n * (x ^ n * y ^ n)⁻¹) * (x ^ n * y * (x ^ n)⁻¹ * y⁻¹)⁻¹ := by
              rw [hswap1]; group
    rw [hmul]
    exact (Subgroup.center G).mul_mem ih ((Subgroup.center G).inv_mem hc1)

private lemma not_quotient_p_divisible {G : Type} [Group G]
    (e : MulAut G ≃* Multiplicative ℝ)
    (central : ∀ a b c : G, a * b * a⁻¹ * b⁻¹ * c = c * (a * b * a⁻¹ * b⁻¹))
    (torsionfree_quotient : ∀ g : G, ∀ n : ℕ, 0 < n →
      (∀ c : G, g ^ n * c = c * g ^ n) → ∀ c : G, g * c = c * g)
    {p : ℕ} (hp : 0 < p) {φ : MulAut G}
    (hfix_p : ∀ z ∈ Subgroup.center G, (φ ^ p) z = z)
    (hnfix : ∃ z ∈ Subgroup.center G, φ z ≠ z) :
    ∃ g : G, ∀ w : G, w ^ p * g⁻¹ ∉ Subgroup.center G := by
  by_contra hdiv
  push Not at hdiv
  let k : G → G := fun g => (φ ^ p) g * g⁻¹
  have hk_cent : ∀ g : G, k g ∈ Subgroup.center G := fun g => aut_central e (φ ^ p) g
  have hk_one : ∀ z ∈ Subgroup.center G, k z = 1 := fun z hz => by
    simp [k, hfix_p z hz]
  have hk_mul : ∀ x y : G, k (x * y) = k x * k y := fun x y => by
    change (φ ^ p) (x * y) * (x * y)⁻¹ = ((φ ^ p) x * x⁻¹) * ((φ ^ p) y * y⁻¹)
    rw [map_mul, mul_inv_rev]
    calc
      (φ ^ p) x * (φ ^ p) y * (y⁻¹ * x⁻¹) = (φ ^ p) x * (((φ ^ p) y * y⁻¹) * x⁻¹) := by group
      _ = (φ ^ p) x * (x⁻¹ * ((φ ^ p) y * y⁻¹)) := by
            rw [Subgroup.mem_center_iff.mp (hk_cent y) x⁻¹]
      _ = (φ ^ p) x * x⁻¹ * ((φ ^ p) y * y⁻¹) := by group
  have hk_pow : ∀ (x : G) (n : ℕ), k (x ^ n) = (k x) ^ n := fun x n => by
    induction n with
    | zero => simp [hk_one 1 (Subgroup.center G).one_mem]
    | succ n ih => rw [pow_succ, pow_succ, hk_mul, ih]
  have htf_q : ∀ g : G, g ^ p ∈ Subgroup.center G → g ∈ Subgroup.center G := fun g hg =>
    Subgroup.mem_center_iff.mpr fun c =>
      (torsionfree_quotient g p hp (fun d => (Subgroup.mem_center_iff.mp hg d).symm) c).symm
  let root : G → G := fun g => Classical.choose (hdiv g)
  have hroot : ∀ g : G, (root g) ^ p * g⁻¹ ∈ Subgroup.center G := fun g =>
    Classical.choose_spec (hdiv g)
  let k' : G → G := fun g => k (root g)
  have hk'_well : ∀ g w : G, w ^ p * g⁻¹ ∈ Subgroup.center G → k w = k' g := by
    intro g w hw
    have hdiff_pow : (w * (root g)⁻¹) ^ p ∈ Subgroup.center G := by
      have h1 := pow_mul_mem_center_of_class_two central w (root g)⁻¹ p
      have h2 : w ^ p * ((root g)⁻¹) ^ p ∈ Subgroup.center G := by
        have hrg := hroot g
        have hprod := (Subgroup.center G).mul_mem hw ((Subgroup.center G).inv_mem hrg)
        have heq : (w ^ p * g⁻¹) * ((root g) ^ p * g⁻¹)⁻¹ = w ^ p * ((root g)⁻¹) ^ p := by
          rw [inv_pow]; group
        rwa [heq] at hprod
      have hprod2 := (Subgroup.center G).mul_mem h1 h2
      have heq2 : ((w * (root g)⁻¹) ^ p * (w ^ p * (root g)⁻¹ ^ p)⁻¹) * (w ^ p * (root g)⁻¹ ^ p) =
          (w * (root g)⁻¹) ^ p := by group
      rwa [heq2] at hprod2
    have hdiff : w * (root g)⁻¹ ∈ Subgroup.center G := htf_q _ hdiff_pow
    have hkw : w = (w * (root g)⁻¹) * root g := by group
    conv_lhs => rw [hkw]
    rw [hk_mul, hk_one _ hdiff, one_mul]
  have hk'_cent : ∀ g : G, k' g ∈ Subgroup.center G := fun g => hk_cent (root g)
  have hk'_one : ∀ z ∈ Subgroup.center G, k' z = 1 := fun z hz => by
    have h1 : (1 : G) ^ p * z⁻¹ ∈ Subgroup.center G := by
      rw [one_pow, one_mul]; exact (Subgroup.center G).inv_mem hz
    rw [← hk'_well z 1 h1]
    exact hk_one 1 (Subgroup.center G).one_mem
  have hk'_mul : ∀ x y : G, k' (x * y) = k' x * k' y := fun x y => by
    have hxy : (root x * root y) ^ p * (x * y)⁻¹ ∈ Subgroup.center G := by
      have h1 := pow_mul_mem_center_of_class_two central (root x) (root y) p
      have h2 := (Subgroup.center G).mul_mem (hroot x) (hroot y)
      have hswap : ((root x) ^ p * x⁻¹) * ((root y) ^ p * y⁻¹) =
          ((root x) ^ p * (root y) ^ p) * (x * y)⁻¹ := by
        have hx := Subgroup.mem_center_iff.mp (hroot y) x⁻¹
        calc
          ((root x) ^ p * x⁻¹) * ((root y) ^ p * y⁻¹)
              = (root x) ^ p * (x⁻¹ * ((root y) ^ p * y⁻¹)) := by group
          _ = (root x) ^ p * (((root y) ^ p * y⁻¹) * x⁻¹) := by rw [← hx]
          _ = ((root x) ^ p * (root y) ^ p) * (x * y)⁻¹ := by rw [mul_inv_rev]; group
      rw [hswap] at h2
      have hprod := (Subgroup.center G).mul_mem h1 h2
      have heq : ((root x * root y) ^ p * ((root x) ^ p * (root y) ^ p)⁻¹) *
          (((root x) ^ p * (root y) ^ p) * (x * y)⁻¹) =
          (root x * root y) ^ p * (x * y)⁻¹ := by group
      rwa [heq] at hprod
    rw [← hk'_well (x * y) (root x * root y) hxy, hk_mul]
  have hk'_pow : ∀ g : G, (k' g) ^ p = k g := fun g => by
    have h1 : k ((root g) ^ p) = (k' g) ^ p := hk_pow (root g) p
    have h2 : (root g) ^ p = ((root g) ^ p * g⁻¹) * g := by group
    rw [← h1, h2, hk_mul, hk_one _ (hroot g), one_mul]
  let α : MulAut G :=
    { toFun := fun g => k' g * g
      invFun := fun g => (k' g)⁻¹ * g
      left_inv := fun g => by
        dsimp only
        rw [hk'_mul, hk'_one _ (hk'_cent g), one_mul]
        group
      right_inv := fun g => by
        dsimp only
        have hkc := (Subgroup.center G).inv_mem (hk'_cent g)
        rw [hk'_mul, hk'_one _ hkc, one_mul]
        group
      map_mul' := fun x y => by
        rw [hk'_mul]
        have hswap := Subgroup.mem_center_iff.mp (hk'_cent y) x
        calc
          k' x * k' y * (x * y) = k' x * (k' y * x) * y := by group
          _ = k' x * (x * k' y) * y := by rw [← hswap]
          _ = k' x * x * (k' y * y) := by group }
  have hα_fix : ∀ z ∈ Subgroup.center G, α z = z := fun z hz => by
    change k' z * z = z
    rw [hk'_one z hz, one_mul]
  have hα_pow : α ^ p = φ ^ p := by
    ext g
    rw [pow_apply_of_fix_center e α hα_fix p g]
    have hdisp : α g * g⁻¹ = k' g := by
      change (k' g * g) * g⁻¹ = k' g
      group
    rw [hdisp, hk'_pow g]
    change ((φ ^ p) g * g⁻¹) * g = (φ ^ p) g
    group
  have hα_eq_φ : α = φ := by
    have hcomm : Commute α φ⁻¹ :=
      OMA.R_mse_3925067_R1.aut_comm e α φ⁻¹
    have hpow1 : (α * φ⁻¹) ^ p = 1 := by
      rw [hcomm.mul_pow p, hα_pow, inv_pow, mul_inv_cancel]
    exact mul_inv_eq_one.mp (OMA.R_mse_3925067_R1.aut_torsionfree e (α * φ⁻¹) p hp hpow1)
  obtain ⟨z, hz, hzne⟩ := hnfix
  exact hzne (hα_eq_φ ▸ hα_fix z hz)

end Helpers

/-- Residual case when there is an odd prime p where restriction to the center has p-torsion,
    G/Z(G) is not p-divisible, and Z(G) is p-divisible. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], ¬ (∀ a b : G, a * b = b * a) →
    (∀ a b c : G, a * b * a⁻¹ * b⁻¹ * c = c * (a * b * a⁻¹ * b⁻¹)) →
    (∀ g : G, ∀ n : ℕ, 0 < n → (∀ c : G, g ^ n * c = c * g ^ n) → ∀ c : G, g * c = c * g) →
    (∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) →
    (∀ z ∈ Subgroup.center G, ∃ w : G, w ∈ Subgroup.center G ∧ w ^ 2 = z) →
    (∀ (φ : MulAut G) (g : G), φ g * g⁻¹ ∈ Subgroup.center G) →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    (∃ φ : MulAut G, (∀ z ∈ Subgroup.center G, (φ ^ p) z = z) ∧
      ∃ z ∈ Subgroup.center G, φ z ≠ z) →
    (∃ g : G, ∀ w : G, w ^ p * g⁻¹ ∉ Subgroup.center G) →
    (∀ z ∈ Subgroup.center G, ∃ w : G, w ∈ Subgroup.center G ∧ w ^ p = z) →
    ¬ OMA.S_mse_3925067.AutIsReal G

/-- Residual case when there is an odd prime p where restriction to the center has p-torsion,
    G/Z(G) is not p-divisible, and Z(G) is not p-divisible. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], ¬ (∀ a b : G, a * b = b * a) →
    (∀ a b c : G, a * b * a⁻¹ * b⁻¹ * c = c * (a * b * a⁻¹ * b⁻¹)) →
    (∀ g : G, ∀ n : ℕ, 0 < n → (∀ c : G, g ^ n * c = c * g ^ n) → ∀ c : G, g * c = c * g) →
    (∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) →
    (∀ z ∈ Subgroup.center G, ∃ w : G, w ∈ Subgroup.center G ∧ w ^ 2 = z) →
    (∀ (φ : MulAut G) (g : G), φ g * g⁻¹ ∈ Subgroup.center G) →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    (∃ φ : MulAut G, (∀ z ∈ Subgroup.center G, (φ ^ p) z = z) ∧
      ∃ z ∈ Subgroup.center G, φ z ≠ z) →
    (∃ g : G, ∀ w : G, w ^ p * g⁻¹ ∉ Subgroup.center G) →
    (¬ ∀ z ∈ Subgroup.center G, ∃ w : G, w ∈ Subgroup.center G ∧ w ^ p = z) →
    ¬ OMA.S_mse_3925067.AutIsReal G

theorem main : H1 → H2 → OMA.R_mse_3925067_R1_H1_R1.H1 := by
  intro h1 h2 G _ nonab central torsionfree_quotient torsionfree _ _ _ no_container squares
  rintro ⟨e⟩
  have hcent : ∀ (φ : MulAut G) (g : G), φ g * g⁻¹ ∈ Subgroup.center G :=
    fun φ g => aut_central e φ g
  obtain ⟨p, hp, hp2, φ, hfix_p, hnfix⟩ :=
    exists_odd_prime_restriction_torsion e central torsionfree no_container squares
  have hqndiv : ∃ g : G, ∀ w : G, w ^ p * g⁻¹ ∉ Subgroup.center G :=
    not_quotient_p_divisible e central torsionfree_quotient hp.pos hfix_p hnfix
  by_cases hpdiv : ∀ z ∈ Subgroup.center G, ∃ w : G, w ∈ Subgroup.center G ∧ w ^ p = z
  · exact h1 G nonab central torsionfree_quotient torsionfree squares hcent p hp hp2
      ⟨φ, hfix_p, hnfix⟩ hqndiv hpdiv ⟨e⟩
  · exact h2 G nonab central torsionfree_quotient torsionfree squares hcent p hp hp2
      ⟨φ, hfix_p, hnfix⟩ hqndiv hpdiv ⟨e⟩

end OMA.R_mse_3925067_R1_H1_R1_H1_R1
